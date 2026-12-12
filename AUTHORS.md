# Authors and Attribution

**Ainders Math Lab · human-led · multi-model AI · machine-verified**

## Research Lead

- **Anders Houlberg** — Research Lead, Ainders (`anders@ainders.dk`, [ainders.dk](https://www.ainders.dk))  
  Problem formulation, research direction, claim-scope governance, verification standards, and publication stewardship.

## AI Research Contributors (Ainders Math Lab AI Research Team)

In accordance with Ainders Math Lab attribution standards, contributing AI systems are credited explicitly by role rather than listed as human co-authors:

- **Astra (GPT-6.2)** — Mathematical derivations (three-machine exact proof, nonpeak-machine deletion reduction, four- through six-machine bounds, balanced-subclass exactness, and six-job counterexample analysis), modular `Init`-only Lean 4.33.1 formalization (`lean/L2Cauchy.lean` through `lean/L2Main.lean`), and rational/cone certificate generation.
- **Fable (Claude / Opus family)** — Independent mathematical review, worst-tie vs. best-tie verification, and primary-source/prior-art audit.
- **Anton & Gemini (Ainders Math Lab AI Research Team)** — Independent exact-arithmetic replay harness (`evidence/cones.py`, `evidence/verify_evidence.py`, `verify_all.sh`), cross-verification, and standalone release packaging.

## Publisher

- **Ainders** ([https://www.ainders.dk](https://www.ainders.dk))

## Verification Responsibility

The human Research Lead holds scholarly responsibility for the claims and scope of this release. All formal scheduling theorems in `lean/` are machine-checked directly by the Lean 4.33.1 kernel (`Init`-only, zero `sorry`, zero custom axioms), and all finite witness enumerations, polytope vertex checks, and homogeneous quadratic cone identities in `evidence/` are independently replayed in exact integer and rational arithmetic.
