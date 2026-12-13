# Lean 4 formalization: status and reproducibility

This directory contains Lean proof source for the elementary deductions used in Parts V–VIII. It is **not yet a kernel-verified release**: the authoring environment had no Lean, Lake, or elan executable, and an attempted toolchain download failed. A GitHub Actions workflow has been committed; until a successful run is recorded against the relevant commit, treat every theorem below as an uncompiled formalization draft. No placeholders or custom axioms are deliberately introduced.

## Build

Install [elan](https://github.com/leanprover/elan), then from the repository root:

```sh
cd lean
lake update
lake exe cache get
lake build
lake env lean Erdos686.lean
```

The project pins Lean and mathlib to v4.19.0. Commit the generated lake-manifest.json after a successful dependency resolution for transitive dependency reproducibility. The final command prints proof dependencies for representative core lemmas. The CI workflow runs the project build and checks the printed dependencies for `sorryAx`. Standard foundational Lean/mathlib axioms (such as classical choice, propositional extensionality and quotient soundness) are distinct from unproved theorem placeholders.

## Coverage in Erdos686.lean

| Statement | Manuscript connection | Scope |
|---|---|---|
| block_eq_prod | Problem statement | Recursive block definition equals finite product |
| block_sub_dvd, diagonal_congruence, main_diagonal | Part V | Full congruence family and main diagonal |
| matching_power_dvd_difference | Part V | Given divisibility of both matching terms, their difference is divisible by the same power |
| residual_plus_square, residual_minus_square | Part V | Completion of the square; discriminant 16k²+9 |
| residual_plus_nonroot, residual_minus_nonroot | Part V | Nonresidue implication, expressed as absence of a modular square root |
| taylor_monomial_dvd, taylor_sum_dvd | Part VI | Local Taylor divisibility, given degree and local-coordinate divisibility hypotheses |
| energy_cauchy, light_energy | Parts V–VIII | Finite-sum inequalities |
| energy_gap_contradiction, energy_gap_example | Energy criterion | Conditional algebraic contradiction once numerical mass, density and energy hypotheses hold |

The proposition RatioFourImpossible is a definition of the full conjecture, not a proof or an axiom. The current code does not assert an unconditional exclusion for any new length. The finite illustrative energy criterion assumes mass at least 0.99 kL, edge count at most 0.13 k², and energy at most 7.5 L²; these hypotheses are not proved for the actual gcd matrix by this file.

## Remaining formalization

1. Prove unique matching of primes greater than k and factorization of the rough part of the products, then pairwise coprimality and the simultaneous product divisibility from Part VI.
2. Define the actual gcd weight matrix and connect it to the finite-sum lemmas, including the small-prime deletion and edge count estimates.
3. Formalize the interpolation dimension/height arguments and resultant estimates.
4. Audit and formalize the imported analytic results or keep their exact statements as explicit theorem parameters (not untracked axioms): Matveev, Binyamini–Cluckers–Novikov, and the sharper Runge cap. Parts VII–VIII are not yet formalized.

No computational search ranges were expanded. Do not mark manuscript theorems Lean-verified until the matching statement, proof and dependency audit are accepted by the kernel.