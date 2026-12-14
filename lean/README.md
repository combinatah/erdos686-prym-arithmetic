# Lean 4 formalization: status and reproducibility

The initial Parts V–VIII Lean source passed [GitHub Actions run 49165118822](https://github.com/combinatah/erdos686-prym-arithmetic/actions/runs/49165118822) on 13 December 2026. The five printed dependency audits contain only standard Lean axioms, not `sorryAx`. Part IX adds elementary formal proof source for the second-order tangent divisibility and the conditional integer gap argument; the new source requires its own successful run. The full analytic Part IX proof is not formalized.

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

## Part IX additional source

`block_taylor_two`, `tangent_square_dvd`, `block_zero_at_neg`, `grid_tangent_square_dvd`, and `matching_grid_tangent` address the second-order matching result. `runge_positive_integer_gap` treats only the integer inequality once positivity and monotonicity of the tail have been supplied. The derivative's closed factorial formula, valuation consequences, integral representation, uniform height bound and Matveev obstruction are not established by these Lean declarations.

## Remaining formalization

1. Prove unique matching of primes greater than k and factorization of the rough part of the products, then pairwise coprimality and the simultaneous product divisibility from Part VI.
2. Define the actual gcd weight matrix and connect it to the finite-sum lemmas, including the small-prime deletion and edge count estimates.
3. Formalize the interpolation dimension/height arguments and resultant estimates.
4. Audit and formalize the imported analytic results or keep their exact statements as explicit theorem parameters (not untracked axioms): Matveev, Binyamini–Cluckers–Novikov, and the sharper Runge cap. Parts VII–VIII are not yet formalized.

No computational search ranges were expanded. Do not mark manuscript theorems Lean-verified until the matching statement, proof and dependency audit are accepted by the kernel.

## Parts X–XI source (historical pre-repair status)

The new source adds contact_cancel_unit, contact_transport, large_divisor_unique_index, private_prime_unique, centered_five_eq_block, centered_cube_dvd, centered_fifth_dvd, partX_large_gcd and partXI_large_center_gcd. The transport lemma assumes the two polynomial difference identities, the jet divisibilities and the unit form explicitly. The private-prime lemma proves uniqueness of already-supplied powers, not their existence. The two numerical implications assume the contact-derived power bounds. These do not constitute a complete formal proof of Part X or XI. The local runtime has no Lean binary and cannot resolve github.com to install one. Use the existing GitHub Actions build and dependency audit before marking the additions kernel-accepted. The previous successful run 49166959028 pertains to earlier source only.


## Parts XII–XIII and build repair

Run 49182349728 failed on the private-prime declaration syntax and large integer normalization. Run 49183248087 failed by stack overflow. The specialized huge-number lemmas have been replaced by power_threshold, which proves the generic implication given the constant comparison as a hypothesis; the actual numerical comparisons are independently checked in the Python certificates. No untracked axiom is introduced. The new source includes center_determinant_dvd, center_gap_integer (conditional on the determinant bound), center_primitive_identity, center_primitive_square_dvd, center_contact_identity, center_contact_eleven_dvd, and split_field_torsion_prime_excluded (finite integer arithmetic given prime-to-characteristic reduction divisibilities). The geometric, analytic, and valuation arguments remain outside Lean. Check the latest Actions build and axiom audit.


### Verified Lean build (Parts X–XIII)

[GitHub Actions run 49183950767](https://github.com/combinatah/erdos686-prym-arithmetic/actions/runs/49183950767) completed successfully at commit `ba0bdde1bf4e74e1195c141e4cff94dc1e4c6bc8`. All twenty printed dependency audits contain only standard foundational axioms and no `sorryAx`. In particular the exact central contact identity and eleventh-power divisibility, primitive identity, determinant divisibility, conditional gap implication, and finite torsion-prime exclusion are kernel-accepted. The analytic bounds, coefficient certificate transport at actual solution points, and geometric arguments are not all formalized. The earlier failure reports above are historical. No Lean source was changed by the documentation update.


### Part XV: verified local contact framework and saved order-69 certificates

The [integer denominator-clearing proof](lengths/part15/Integral-Denominator-Transport.tex) replaces the local valuation argument by a gcd quotient and modular inverse, preserving the exact multiplier \(A^{2a}\). The [saved exact vectors](lengths/part11/contact69-certificates.json), [stdlib integer replay](lengths/part11/verify_saved_contact69.py), [Lean data](lean/Contact69Data.lean), and [concrete Lean certificate module](lean/Contact69.lean) record the two degree-15 certificates. Both contact matrices were independently reconstructed with rank 69 and checked in exact integer arithmetic. The saved-vector replay passed the new CI replay step. The generic truncated-polynomial soundness and modular uniqueness theorem, as well as the full 25-prime selection implication, passed [run 49185523352](https://github.com/combinatah/erdos686-prym-arithmetic/actions/runs/49185523352), with 38 audited declarations and no sorryAx. The four large finite checks in Contact69 use native_decide and explicitly depend on Lean.ofReduceBool; they are not claimed to be kernel-only computations. The initial concrete build failed on two symbolic proof scripts; a repaired concrete build and the central lower-bound assembly have been submitted. The final full-gcd lower bound still needs formalized archimedean nonvanishing and evaluation estimates. No new exclusion range or impossibility claim.

