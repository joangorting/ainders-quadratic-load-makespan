"""Exact-integer verification of homogeneous quadratic cone identities in Lean sources."""
import ast
import re
from pathlib import Path


_THEOREM_RE = re.compile(
    r"^theorem\s+(\w+)\s+\(([^)]+):\s*Int\)\s*:(.*?):=\s*by",
    re.MULTILINE | re.DOTALL,
)
_CERT_RE = re.compile(
    r"cone_certificate\s+(\d+)\s+\[([^\]]+)\]\s+(\[\[.*?\]\])"
)


def _check(condition, message):
    if not condition:
        raise ValueError(message)


def _homogeneous_degree(node, allowed_vars):
    """Return the exact homogeneous degree of an integer polynomial AST node.

    Raises ValueError if the expression uses disallowed syntax, unknown
    variables, or mixes terms of different degrees.
    """
    if isinstance(node, ast.Expression):
        return _homogeneous_degree(node.body, allowed_vars)
    if isinstance(node, ast.Constant):
        _check(type(node.value) is int, f"non-integer constant: {node.value!r}")
        return None if node.value == 0 else 0
    if isinstance(node, ast.Name):
        _check(node.id in allowed_vars, f"unexpected variable: {node.id!r}")
        return 1
    if isinstance(node, ast.UnaryOp) and isinstance(node.op, (ast.UAdd, ast.USub)):
        return _homogeneous_degree(node.operand, allowed_vars)
    if isinstance(node, ast.BinOp):
        left = _homogeneous_degree(node.left, allowed_vars)
        right = _homogeneous_degree(node.right, allowed_vars)
        if isinstance(node.op, (ast.Add, ast.Sub)):
            if left is None:
                return right
            if right is None:
                return left
            _check(left == right, f"non-homogeneous sum of degrees {left} and {right}")
            return left
        if isinstance(node.op, ast.Mult):
            if left is None or right is None:
                return None
            return left + right
    raise ValueError(f"unsupported AST node: {ast.dump(node)}")


def _eval_int_ast(node, env):
    """Evaluate a validated integer polynomial AST node in exact Python ints."""
    if isinstance(node, ast.Expression):
        return _eval_int_ast(node.body, env)
    if isinstance(node, ast.Constant):
        return node.value
    if isinstance(node, ast.Name):
        return env[node.id]
    if isinstance(node, ast.UnaryOp):
        val = _eval_int_ast(node.operand, env)
        return val if isinstance(node.op, ast.UAdd) else -val
    if isinstance(node, ast.BinOp):
        left = _eval_int_ast(node.left, env)
        right = _eval_int_ast(node.right, env)
        if isinstance(node.op, ast.Add):
            return left + right
        if isinstance(node.op, ast.Sub):
            return left - right
        if isinstance(node.op, ast.Mult):
            return left * right
    raise ValueError(f"unsupported AST node during evaluation: {ast.dump(node)}")


def _parse_expr(expr_str, allowed_vars, expected_degree):
    tree = ast.parse(expr_str.strip(), mode="eval")
    deg = _homogeneous_degree(tree, allowed_vars)
    if expected_degree == 1:
        _check(deg in (None, 1), f"expected homogeneous linear form, got degree {deg}: {expr_str}")
    else:
        _check(deg == expected_degree, f"expected homogeneous degree {expected_degree}, got {deg}: {expr_str}")
    return tree


def _parse_matrix(mat_str):
    tree = ast.parse(mat_str.strip(), mode="eval")
    _check(isinstance(tree.body, ast.List), "matrix must be a list of lists")
    rows = []
    for row_node in tree.body.elts:
        _check(isinstance(row_node, ast.List), "matrix row must be a list")
        row = []
        for elem in row_node.elts:
            if isinstance(elem, ast.Constant) and type(elem.value) is int:
                row.append(elem.value)
            elif (
                isinstance(elem, ast.UnaryOp)
                and isinstance(elem.op, ast.USub)
                and isinstance(elem.operand, ast.Constant)
                and type(elem.operand.value) is int
            ):
                row.append(-elem.operand.value)
            else:
                raise ValueError(f"non-integer matrix entry: {ast.dump(elem)}")
        rows.append(row)
    return rows


def _check_identity(name, var_names, poly_ast, multiplier, form_asts, matrix):
    """Verify d * P(x) == z(x)^T M z(x) on all basis vectors and pairwise sums.

    Since P is homogeneous of degree 2 and every z_i is homogeneous of degree 1,
    both sides are homogeneous quadratics in n = len(var_names) variables.
    Evaluating on all n unit vectors e_r and all n*(n-1)/2 pairwise sums
    e_r + e_s uniquely determines all n*(n+1)/2 quadratic coefficients.
    """
    _check(multiplier > 0, f"{name}: multiplier must be positive, got {multiplier}")
    k = len(form_asts)
    _check(k > 0 and len(matrix) == k, f"{name}: matrix row count mismatch")
    for row in matrix:
        _check(len(row) == k, f"{name}: matrix column count mismatch")

    n = len(var_names)
    points = []
    for i in range(n):
        vec = [0] * n
        vec[i] = 1
        points.append(vec)
    for i in range(n):
        for j in range(i + 1, n):
            vec = [0] * n
            vec[i] = 1
            vec[j] = 1
            points.append(vec)

    for vec in points:
        env = dict(zip(var_names, vec))
        lhs = multiplier * _eval_int_ast(poly_ast, env)
        z = [_eval_int_ast(f, env) for f in form_asts]
        rhs = 0
        for row_idx, row in enumerate(matrix):
            zi = z[row_idx]
            for col_idx, coeff in enumerate(row):
                if coeff:
                    rhs += coeff * zi * z[col_idx]
        if lhs != rhs:
            raise ValueError(
                f"{name}: quadratic identity mismatch at {env}: lhs={lhs} != rhs={rhs}"
            )
    return len(points)


def _resolve_sources(cone_source):
    path = Path(cone_source)
    if path.is_dir():
        files = sorted(path.glob("L2CertM*.lean"))
        _check(bool(files), f"no L2CertM*.lean files found in {path}")
        return files
    _check(path.is_file(), f"cone source not found: {path}")
    return [path]


def verify_cones(cone_source, self_test=False):
    """Parse and verify all homogeneous quadratic cone identities in Lean certificate files.

    This checks the algebraic identity d * P(x) = z(x)^T M z(x) in exact
    integer arithmetic across all n*(n+1)/2 basis and pairwise-sum points.
    Branch-condition nonnegativity of z(x) and degenerate-face zero-form
    obligations (L2Core.gram_rule / rowOK) are verified by the Lean 4.33.1 kernel.
    """
    files = _resolve_sources(cone_source)
    total_theorems = 0
    total_certs = 0
    total_coeffs = 0
    sample_for_self_test = None

    for path in files:
        text = path.read_text(encoding="utf-8")
        raw_cert_count = len(_CERT_RE.findall(text))
        matches = list(_THEOREM_RE.finditer(text))
        file_certs = 0

        for idx, match in enumerate(matches):
            name = match.group(1)
            var_names = match.group(2).split()
            allowed_vars = set(var_names)
            sig = match.group(3)
            _check("0 ≤ " in sig, f"{path.name}:{name}: missing '0 ≤ ' conclusion")
            poly_str = sig.rsplit("0 ≤ ", 1)[1].strip()
            poly_ast = _parse_expr(poly_str, allowed_vars, expected_degree=2)

            body_start = match.end()
            body_end = matches[idx + 1].start() if idx + 1 < len(matches) else len(text)
            body = text[body_start:body_end]
            certs = list(_CERT_RE.finditer(body))
            total_theorems += 1

            for cert in certs:
                multiplier = int(cert.group(1))
                form_strs = [s.strip() for s in cert.group(2).split(",")]
                form_asts = [_parse_expr(s, allowed_vars, expected_degree=1) for s in form_strs]
                matrix = _parse_matrix(cert.group(3))
                coeffs = _check_identity(
                    f"{path.name}:{name}", var_names, poly_ast, multiplier, form_asts, matrix
                )
                file_certs += 1
                total_certs += 1
                total_coeffs += coeffs
                if sample_for_self_test is None:
                    sample_for_self_test = (
                        f"{path.name}:{name}", var_names, poly_ast, multiplier, form_asts, matrix
                    )

        _check(
            file_certs == raw_cert_count,
            f"{path.name}: parsed {file_certs} cone_certificate entries, expected {raw_cert_count}",
        )

    _check(total_certs > 0, "no cone_certificate entries verified")

    if self_test:
        # Negative control 1: flip the sign of a nonzero cone coefficient and
        # require that the quadratic identity check fails.
        name, var_names, poly_ast, multiplier, form_asts, matrix = sample_for_self_test
        tampered = [list(row) for row in matrix]
        flipped = False
        for i, row in enumerate(tampered):
            for j, val in enumerate(row):
                if val != 0:
                    tampered[i][j] = -val
                    flipped = True
                    break
            if flipped:
                break
        _check(flipped, "negative control could not find a nonzero cone coefficient")
        rejected = False
        try:
            _check_identity(name + " [sign-flip control]", var_names, poly_ast, multiplier, form_asts, tampered)
        except ValueError:
            rejected = True
        _check(rejected, "sign-flip negative control unexpectedly passed")

        # Negative control 2: reject nonpositive multiplier.
        rejected_mult = False
        try:
            _check_identity(name + " [zero-multiplier control]", var_names, poly_ast, 0, form_asts, matrix)
        except ValueError:
            rejected_mult = True
        _check(rejected_mult, "zero-multiplier negative control unexpectedly passed")

    print(
        f"Cone identity replay passed: {total_certs} identities across {total_theorems} theorems "
        f"in {len(files)} Lean certificate files ({total_coeffs} independent quadratic coefficients verified)."
    )
    if self_test:
        print("Cone negative controls passed: sign-flip coefficient and zero-multiplier mutations rejected.")
    return total_theorems, total_certs, total_coeffs
