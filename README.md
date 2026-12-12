# The Makespan of Minimum Squared-Load Schedules on Identical Machines (`ainders-quadratic-load-makespan`, `v1.0.0`)

**Ainders Math Lab · human-led · multi-model AI · machine-verified**

**Research Lead:** Anders Houlberg ([Ainders](https://www.ainders.dk), `anders@ainders.dk`)  
**Contributors:** Ainders Math Lab AI Research Team (see [AUTHORS.md](AUTHORS.md))  
**Status:** Published `v1.0.0` (2026-12-12) — Lean 4.33.1 `Init`-only kernel replay (12/12 modules) and exact-arithmetic verification suite passed.

---

## Overview

Given finitely many indivisible jobs with nonnegative weights $p_1, \dots, p_n \ge 0$ assigned to $m \ge 2$ identical parallel machines, let $L_i$ be the final load of machine $i$, let $M = \max_i L_i$ be the makespan ($L_\infty$), let $Q = \sum_{i=1}^m L_i^2$ be the squared-load energy ($L_2^2$), and let $C^* = \min M$ be the optimal makespan. On instances with $C^* > 0$, define the worst-tie makespan ratio of global squared-load minimizers:

$$
R_m = \sup_{(p_j)} \max_{x \in \arg\min Q} \frac{M(x)}{C^*}.
$$

Mamageishvili and Penna (2016) established the lower-bound family $R_m \ge (7m-8)/(6m-6)$ for $m \ge 3$ and the general upper bound $R_m \le 4/3$, leaving $7/6 \le \sup_m R_m \le 4/3$.

This standalone archive packages:
1. A modular, **`Init`-only Lean 4.33.1** formalization (12 modules, zero Mathlib dependency, zero `sorry`, zero custom axioms) proving universal natural- and rational-weight upper bounds through $m = 6$ and sharp balanced-subclass ratios for $m \in \{4, 5\}$.
2. A standalone **exact-arithmetic Python verification suite** (`evidence/`) independently checking all finite witnesses, 243-assignment enumerations, rational polytope vertex and polarized-pair bounds, all 416 homogeneous quadratic cone identities (7,165 independent integer coefficients), and deliberate negative controls.
3. The manuscript ([paper/MANUSCRIPT.md](paper/MANUSCRIPT.md)) detailing the common-refinement exchange proofs, nonpeak-machine deletion lemma, rational polytope certificates, balanced-subclass arguments, and the six-job counterexample to Theorem 1 of Phillipson and Hutten (2026).

---

## Verified Main Results

Every universal upper bound holds in cross-multiplied form against any feasible comparison schedule $s$ (including zero-work instances) for both `List Nat` and `List JobFraction` (nonnegative fractions with arbitrary individual positive denominators).

| Machines ($m$) | Lower witness | Verified upper bound | Status | Formal & arithmetic verification |
|---:|---:|---:|---|---|
| **2** | $1$ | **$1$** | **Exact** (every instance) | `L2.twoMachineUpper` (`lean/L2Core.lean`) |
| **3** | $13/12$ | **$13/12$** | **Exact** (worst tie; attained) | Upper bound `L2.m_eq_3_upper` (`lean/L2Core.lean`); attaining Mamageishvili–Penna witness $(9),(6,6),(4,4,4)$ vs. $(9,4),(6,4),(6,4)$ checked by exhaustive 243-assignment enumeration in `evidence/verify_evidence.py` |
| **3 (COR 2026 Thm 1 refutation)** | $17/16$ (unique $Q$-min) | — | **Direct counterexample** | 6-job instance $(35,24,24,16,16,16)$: $C^*=48$, unique sorted energy-optimal profile $(40,40,51)$ with $Q^*=5801$, makespan ratio $17/16$; checked over all 243 symmetry-reduced assignments in `evidence/verify_evidence.py` |
| **4 (general)** | $10/9$ | **$\le 29/25$** | **Open** ($R_4 \in [10/9, 29/25]$, gap $11/225$) | `L2.W5.m4_upper`, `L2.W5.rational_m4_upper` (`lean/L2Main.lean`); `L2.fourTie.certificate` (`lean/L2Core.lean`) |
| **4 (balanced subclass)** | $10/9$ | **$10/9$** | **Exact** when a $C^*$-optimal schedule has $\min_i L_i \ge \frac{7}{9}C^*$ | `L2.W5.balanced4_upper`, `L2.W5.balanced4_attained`, `L2.W5.rational_balanced4_upper` (`lean/L2Balanced.lean`) |
| **5 (general)** | $9/8$ | **$\le 99/80$** | **Open** ($R_5 \in [9/8, 99/80]$, gap $9/80$) | `L2.W5.m5_upper`, `L2.W5.rational_m5_upper` (`lean/L2Main.lean`); `L2.fiveTie.certificate` (`lean/L2Core.lean`) |
| **5 (balanced subclass)** | $9/8$ | **$9/8$** | **Exact** when a $C^*$-optimal schedule has $\min_i L_i \ge \frac{19}{24}C^*$ | `L2.W5.balanced5_upper`, `L2.W5.balanced5_attained`, `L2.W5.rational_balanced5_upper` (`lean/L2Balanced.lean`) |
| **6 (general)** | $17/15$ | **$\le 129/100$** | **Open** ($R_6 \in [17/15, 129/100]$, gap $47/300$) | `L2.W5.m6_upper`, `L2.W5.rational_m6_upper` (`lean/L2Main.lean`); $17/15$ lower witness verified in `evidence/verify_evidence.py` |

Additional supporting declarations in `lean/`:
- `L2.W5.floor_or_bound` (`lean/L2Core.lean`): nonpeak-machine deletion reduction lifting an $(m-1)$-machine bound $r$ to $X \le r \max(C, 2a)$.
- `L2.W5.half_row4` (`lean/L2Main.lean`): $12 X \le 13 C$ on four machines whenever a lightest energy-minimal capped row satisfies $2a \le C$.
- `L2.W5.load_control4` (`lean/L2Main.lean`): exact integer arithmetic control exhibiting the load-only relaxation obstruction above $8/7$ at $(23/40, 23/40, 1, 1)$ vs. $(23/20, 2/3, 2/3, 2/3)$.
- `L2.clearDenominators_correct` (`lean/L2Core.lean`): exact equivalence between `List JobFraction` (individual positive denominators) and cleared `List Nat` weights.

### Refutation of Theorem 1 in Phillipson and Hutten (2026)

Section 4.2, eq. (9) of Phillipson and Hutten, *QUBO formulations for parallel machine scheduling*, *Computers & Operations Research* **196** (2026), 107667, uses the sum of squared machine loads and asserts in Theorem 1 that every minimizer also minimizes makespan. The three-machine six-job instance $(35, 24, 24, 16, 16, 16)$ has optimal makespan $C^* = 48$ (realized by $(35), (24,24), (16,16,16)$ with $Q = 5833$), whereas the unique sorted energy-optimal load profile is $(40, 40, 51)$ (realized by $(35,16), (24,16), (24,16)$ with $Q^* = 5801$), giving makespan ratio $51/48 = 17/16 > 1$. This refutes both the exactness claim and even the existence of a common optimum on this instance. Earlier separations between $L_2$ and $L_\infty$ optimality appear in Alon et al. (1998), Walter and Lawrinenko (2014), and Mamageishvili and Penna (2016).

---

## Scope, Assumptions, and Open Limits

- **Global minimizers & adversarial ties:** All upper bounds apply to every global minimizer $x \in \arg\min Q$ on finite indivisible nonnegative job weights. For $m = 3$, perturbing the $13/12$ witness $(9-\varepsilon, 6, 6, 4, 4, 4)$ shows that even the best-tie supremum equals $13/12$ ([paper/MANUSCRIPT.md](paper/MANUSCRIPT.md), §3).
- **Input domains:** The Lean 4.33.1 theorems formalize `List Nat` and `List JobFraction` (arbitrary finite lists of nonnegative rationals with individual positive denominators). The real-weight proofs appear in [paper/MANUSCRIPT.md](paper/MANUSCRIPT.md) and are independently checked on rational polytopes in `evidence/vertices.py`.
- **Balanced-subclass condition:** In `balanced4_upper` and `balanced5_upper`, the minimum-load threshold ($\ge 7C^*/9$ or $\ge 19C^*/24$) must hold on **one and the same** makespan-optimal comparison schedule $y$ as the cap $C^* = M(y)$.
- **Global exactness for $m \ge 4$ remains open:** This release does **not** claim exact global ratios for $m \ge 4$. The open intervals are $R_4 \in [10/9, 29/25]$, $R_5 \in [9/8, 99/80]$, $R_6 \in [17/15, 129/100]$, and $\sup_m R_m \in [7/6, 4/3]$.
- **Lean kernel vs. Python cone replay boundary:** `evidence/cones.py` independently verifies the exact integer polynomial identity $d \cdot P(x) = z(x)^\top M z(x)$ for all 416 cone certificates across `lean/L2CertM4.lean`–`L2CertM6C.lean` (7,165 independent quadratic coefficients). Branch-condition nonnegativity of $z(x)$, degenerate-face zero-form obligations (`rowOK` in `L2Core.gram_rule`), and the full scheduling-to-certificate reduction are verified by the Lean 4.33.1 kernel.
- **Axiom hygiene:** All 12 Lean modules import only `Init` (no Mathlib, no external packages). Running `lean/L2Main.lean` prints dependencies for all 17 exported theorems (`verification/lean-axioms-expected.txt`): only standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`, zero `admit`, and zero custom axioms.

---

## Repository Layout

```text
ainders-quadratic-load-makespan/
├── README.md                              overview, exact theorem table, scope, replay instructions
├── AUTHORS.md                             attribution and verification roles
├── CITATION.cff                           citation metadata
├── .zenodo.json                           Zenodo deposit metadata
├── LICENSE                                MIT License
├── SHA256SUMS.txt                         SHA-256 manifest of all source, doc, evidence & Lean files
├── lean-toolchain                         pinned toolchain: leanprover/lean4:v4.33.1
├── verify_all.sh                          reproducible integrity, evidence, and optional Lean replay
├── lean/
│   ├── L2Cauchy.lean                      integer Cauchy-Schwarz helper (Init-only)
│   ├── L2Core.lean                        scheduling model, m=2 exact, m=3 upper, deletion lemma, gram_rule
│   ├── L2Balanced.lean                    m=4 (10/9) and m=5 (9/8) balanced-subclass exact theorems
│   ├── L2CertM4.lean                      97 quadratic cone certificates for m=4 (17 theorems)
│   ├── L2CertM5.lean                      84 quadratic cone certificates for m=5 (19 theorems)
│   ├── L2CertM6A.lean                     93 quadratic cone certificates for m=6, part A (10 theorems)
│   ├── L2CertM6B.lean                     67 quadratic cone certificates for m=6, part B (5 theorems)
│   ├── L2CertM6C.lean                     75 quadratic cone certificates for m=6, part C (10 theorems)
│   ├── L2Sorted4.lean                     sorted-load m=4 reduction to L2CertM4
│   ├── L2Sorted5.lean                     sorted-load m=5 reduction to L2CertM5
│   ├── L2Sorted6.lean                     sorted-load m=6 reduction to L2CertM6A/B/C
│   └── L2Main.lean                        top-level m=4,5,6 theorems (Nat & rational) + #print axioms
├── evidence/
│   ├── verify_evidence.py                 witness enumerator, rational controls, vertex & cone driver
│   ├── vertices.py                        exact rational polytope clipping, gradient, exchange & spread checks
│   └── cones.py                           exact integer verifier for all 416 cone identities (7,165 coeffs)
├── paper/
│   └── MANUSCRIPT.md                      manuscript draft
└── verification/
    └── lean-axioms-expected.txt           expected #print axioms output for lean/L2Main.lean
```

---

## Reproducible Verification

### 1. Fast integrity & exact-arithmetic replay (no Lean build)

Verifies `SHA256SUMS.txt` (exact bidirectional source-file coverage and cryptographic checksums), checks static Lean hygiene (no standalone `sorry`/`admit`/`axiom`), and runs `python3 -I -B evidence/verify_evidence.py --self-test` (all finite witnesses, 243-assignment enumerations, rational polytope vertex checks, all 416 quadratic cone identities, and negative controls):

```bash
bash verify_all.sh
```

### 2. Full sequential Lean 4.33.1 kernel replay from scratch

Replays all 12 `Init`-only modules sequentially into an isolated temporary directory (`lean -j 1 -t 0`, single-threaded) and diffs the printed axioms of `lean/L2Main.lean` against `verification/lean-axioms-expected.txt`:

```bash
bash verify_all.sh --with-lean
# or specify an explicit Lean 4.33.1 binary:
LEAN_BIN=/path/to/lean bash verify_all.sh --with-lean
```

### 3. Standalone Python evidence checks

```bash
python3 -B evidence/verify_evidence.py
python3 -B evidence/verify_evidence.py --self-test
```

---

## License

MIT License — see [LICENSE](LICENSE).
