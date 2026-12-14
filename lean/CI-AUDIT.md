# Lean CI incident audit

The following historical runs were inspected from their job logs. A failed run
is tied to its original commit; rerunning it would not build corrected main.
The records are retained for reproducibility, not deleted or rewritten.

| Failed run | Root cause | Repair / verification |
|---|---|---|
| [49165005434](https://github.com/combinatah/erdos686-prym-arithmetic/actions/runs/49165005434) | lean-action required a missing lake-manifest.json | Explicit lake update before cache/build; [49165118822](https://github.com/combinatah/erdos686-prym-arithmetic/actions/runs/49165118822) passed |
| [49165053932](https://github.com/combinatah/erdos686-prym-arithmetic/actions/runs/49165053932) | Same missing manifest | Same repair |
| [49182349728](https://github.com/combinatah/erdos686-prym-arithmetic/actions/runs/49182349728) | Private-prime declaration parse error and huge-numeral recursion depth | Corrected syntax and replaced huge normalization with the generic power_threshold lemma, whose constant comparison is an explicit hypothesis checked externally; [49183950767](https://github.com/combinatah/erdos686-prym-arithmetic/actions/runs/49183950767) passed |
| [49183248087](https://github.com/combinatah/erdos686-prym-arithmetic/actions/runs/49183248087) | Stack overflow from huge numeral normalization | Same generic monotone-power repair |
| [49185007520](https://github.com/combinatah/erdos686-prym-arithmetic/actions/runs/49185007520) | Factorization proof: misapplied negated existential, non-reducing decide, implicit exponent bounds | Explicit contradiction, factorization divisibility witnesses and exponent inequalities; [49185523352](https://github.com/combinatah/erdos686-prym-arithmetic/actions/runs/49185523352) passed |
| [49185981906](https://github.com/combinatah/erdos686-prym-arithmetic/actions/runs/49185981906) | Modular polynomial associativity and cast of positive gcd | Ring conversion and explicit cast unfolding; [49186301611](https://github.com/combinatah/erdos686-prym-arithmetic/actions/runs/49186301611) passed |
| [49186487450](https://github.com/combinatah/erdos686-prym-arithmetic/actions/runs/49186487450) | center_column_gcd_coverage: left-associated offsets (n+2+1 etc.) do not definitionally equal n+3 etc. | Explicit ring identities for the offsets; current repair submitted |
| [49186608761](https://github.com/combinatah/erdos686-prym-arithmetic/actions/runs/49186608761) | Same center-column coverage proof error on documentation commit | Same repair |

The four noncentral coefficient certificates retain their disclosed
Lean.ofReduceBool dependency. The analytic upper estimates remain explicit
hypotheses of the lower-bound assembly. No theorem statement or audit is
removed by the offset-normalization fix. No global impossibility is claimed.


Verified resolution: run [49186985377](https://github.com/combinatah/erdos686-prym-arithmetic/actions/runs/49186985377) passed at commit 3d4e2463bd4c52057e9e0302781c564b84bc8a11. All eight historical root causes are resolved on that source; 55 dependency audits, no sorryAx, 12 disclosed Lean.ofReduceBool dependencies.
