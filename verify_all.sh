#!/usr/bin/env bash
set -euo pipefail

HERE="$(cd "$(dirname "$0")" && pwd)"
cd "$HERE"

WITH_LEAN=0
for arg in "$@"; do
  case "$arg" in
    --with-lean)
      WITH_LEAN=1
      ;;
    -h|--help)
      echo "Usage: $0 [--with-lean]"
      echo "  Default: verifies SHA256SUMS.txt, static Lean hygiene, and Python exact-arithmetic replay (--self-test)."
      echo "  --with-lean (or LEAN_BIN set): also runs sequential Lean 4.33.1 (-j 1 -t 0) kernel replay of all 12 modules."
      exit 0
      ;;
    *)
      echo "Unknown option: $arg" >&2
      exit 2
      ;;
  esac
done

if [ -n "${LEAN_BIN:-}" ]; then
  WITH_LEAN=1
fi

export OMP_NUM_THREADS=1
export PYTHONDONTWRITEBYTECODE=1

tmpdir="$(mktemp -d)"
trap 'rm -rf "$tmpdir"' EXIT

echo "=== 1. Verifying SHA256SUMS.txt (strict bidirectional inventory + checksums) ==="
if [ ! -f SHA256SUMS.txt ]; then
  echo "ERROR: SHA256SUMS.txt missing" >&2
  exit 1
fi

# Extract paths from SHA256SUMS.txt, reject duplicates, compare against actual source tree.
awk '{print $2}' SHA256SUMS.txt | LC_ALL=C sort > "$tmpdir/manifest_sorted.txt"
LC_ALL=C sort -u "$tmpdir/manifest_sorted.txt" > "$tmpdir/manifest_unique.txt"
if ! cmp -s "$tmpdir/manifest_sorted.txt" "$tmpdir/manifest_unique.txt"; then
  echo "ERROR: Duplicate entries in SHA256SUMS.txt" >&2
  exit 1
fi

find . -type f \
  ! -path './SHA256SUMS.txt' \
  ! -name '*.olean' \
  ! -name '*.pyc' \
  ! -name '.DS_Store' \
  ! -path '*/__pycache__/*' \
  | sed 's|^\./||' \
  | LC_ALL=C sort > "$tmpdir/actual_sorted.txt"

if ! diff -u "$tmpdir/manifest_sorted.txt" "$tmpdir/actual_sorted.txt"; then
  echo "ERROR: SHA256SUMS.txt file list does not match actual source files" >&2
  exit 1
fi

if command -v shasum >/dev/null 2>&1; then
  shasum -a 256 -c SHA256SUMS.txt >/dev/null
elif command -v sha256sum >/dev/null 2>&1; then
  sha256sum -c SHA256SUMS.txt >/dev/null
else
  echo "ERROR: neither shasum nor sha256sum found" >&2
  exit 1
fi
FILE_COUNT="$(wc -l < SHA256SUMS.txt | tr -d ' ')"
echo "SHA256SUMS.txt: ALL ${FILE_COUNT} SOURCE FILES OK"

echo "=== 2. Static Lean source hygiene check (12 Init-only modules) ==="
MODULES=(
  L2Cauchy
  L2Core
  L2Balanced
  L2CertM4
  L2CertM5
  L2CertM6A
  L2CertM6B
  L2CertM6C
  L2Sorted4
  L2Sorted5
  L2Sorted6
  L2Main
)

for mod in "${MODULES[@]}"; do
  if [ ! -f "lean/${mod}.lean" ]; then
    echo "ERROR: missing lean/${mod}.lean" >&2
    exit 1
  fi
done

if grep -En '(^|[^[:alnum:]_])(sorry|admit|sorryAx)([^[:alnum:]_]|$)' lean/*.lean; then
  echo "ERROR: forbidden sorry/admit/sorryAx token found in lean/*.lean" >&2
  exit 1
fi
if grep -En '^[[:space:]]*axiom[[:space:]]' lean/*.lean; then
  echo "ERROR: custom axiom declaration found in lean/*.lean" >&2
  exit 1
fi
echo "STATIC LEAN HYGIENE: PASS (12 modules, 0 sorry/admit/custom axioms)"

echo "=== 3. Running exact-arithmetic evidence replay (--self-test) ==="
python3 -I -B evidence/verify_evidence.py --self-test

if [ "$WITH_LEAN" -eq 1 ]; then
  LEAN_CMD="${LEAN_BIN:-lean}"
  echo "=== 4. Running sequential Lean 4.33.1 kernel replay (-j 1 -t 0) ==="
  "$LEAN_CMD" --version | grep -E '^Lean \(version 4\.33\.1[,)]'
  lean_out="$tmpdir/olean"
  mkdir -p "$lean_out"
  for mod in "${MODULES[@]}"; do
    echo "  Checking lean/${mod}.lean ..."
    if [ "$mod" = "L2Main" ]; then
      LEAN_PATH="$lean_out" "$LEAN_CMD" -j 1 -t 0 -R lean -o "$lean_out/${mod}.olean" "lean/${mod}.lean" > "$tmpdir/lean-axioms.txt"
    else
      LEAN_PATH="$lean_out" "$LEAN_CMD" -j 1 -t 0 -R lean -o "$lean_out/${mod}.olean" "lean/${mod}.lean"
    fi
  done
  if grep -q 'sorryAx' "$tmpdir/lean-axioms.txt"; then
    echo "ERROR: sorryAx detected in Lean axiom output" >&2
    exit 1
  fi
  diff -u verification/lean-axioms-expected.txt "$tmpdir/lean-axioms.txt"
  echo "LEAN 4.33.1 SEQUENTIAL KERNEL REPLAY (12/12 MODULES): PASS"
else
  echo "=== 4. Lean 4.33.1 full sequential replay skipped ==="
  echo "Pass --with-lean (or set LEAN_BIN=/path/to/lean) to replay all 12 modules sequentially from scratch."
fi

echo "ALL CHECKS PASSED"
