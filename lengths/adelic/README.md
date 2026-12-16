# Adelic grid research — index and verification scope

**Current objective:** prove that no positive disjoint blocks of equal length \(k\ge2\) have quotient four. Uniform impossibility is open.

## Research notes

| Note | Principal result and scope |
|---|---|
| [Congruence-Lattice](Congruence-Lattice.tex) | Local matching normal form, CRT lattice and real window. |
| [Heavy-Cells-Secants](Heavy-Cells-Secants.tex) | Heavy-cell and common-signature separation. |
| [Symmetric-Powers-Sparse-Jets](Symmetric-Powers-Sparse-Jets.tex) | Symmetric-power invariant factors and finite-precision barriers. |
| [Positive-Certificates](Positive-Certificates.tex) | Positive auxiliary polynomials and grid-contact restrictions. |
| [Prouhet-Matching-Infinity](Prouhet-Matching-Infinity.tex) | Full-prime matching and an independent length-eight proof. |
| [Post-Contact-Smith](Post-Contact-Smith.tex) | Post-contact largest Smith factor obstruction. |
| [Rank-Free-Smith](Rank-Free-Smith.tex) | Rank-free refinement and abstract saturation countermodel. |
| [Jet-Ideal-Spectra](Jet-Ideal-Spectra.tex) | Exact local ideals and reciprocal-series spectra. |
| [Scaled-Jet-Saturation](Scaled-Jet-Saturation.tex) | All-prime enlarged jet lattice and denominator comparison. |
| [Optimal-Grid-Degree](Optimal-Grid-Degree.tex) | Exact full-grid degree threshold; exclusions 16386–16404. |
| [Partial-Grid-Integral-Duality](Partial-Grid-Integral-Duality.tex) | Integral filtered duality and degree-one residual saturation; 16406 replay. |
| [Orthogonal-Grid-Irreducibility](Orthogonal-Grid-Irreducibility.tex) | Absolute irreducibility above \(k\), forcing-degree rough-prime saturation; 16408 replay. |
| [Spectral-Classification-Ramified-Norm](Spectral-Classification-Ramified-Norm.tex) | Real-root spectral criterion, multiplier-four classification, odd-length 2-adic norm bound. |
| [Quantitative-Prime-Power-Irreducibility](Quantitative-Prime-Power-Irreducibility.tex) | Factor-precision theorem, conditional resultant-content bound. |
| [Even-Ramified-Norm](Even-Ramified-Norm.tex) | Explicit valuation basis for \(k\equiv2\bmod4\), extending the general 2-adic jet bound to \(4\nmid k\). |
| [Quartic-Ramified-Norm](Quartic-Ramified-Norm.tex) | Mixed ramification and Artin–Schreier residue degree at \(k\equiv4\bmod8\); unrestricted 2-adic norm bound for \(8\nmid k\). |
| [Odd-Prime-Norm-and-Split-Barrier](Odd-Prime-Norm-and-Split-Barrier.tex) | Weighted odd-prime valuation bases and aggregate Smith bound for covered primes; exact two-factor obstruction in the negative-coordinate 2-adic region at \(8\mid k\); restricted 2-adic spectrum. |
| [Dense-Grid-and-Universal-Local-Splitting](Dense-Grid-and-Universal-Local-Splitting.tex) | Giant-component and affine factor classification over arbitrary finite fields; all-rank-one-completion splitting at two for \(8\mid k\), and at covered odd primes. |
| [Finite-Degree-Split-Approximation](Finite-Degree-Split-Approximation.tex) | Integral truncation matrices for the two infinity factors; polynomial bound for arbitrary two-adic Smith witnesses at every even length; sharp-scale bound for monic half-degree witnesses. |
| [Row-Hermite-Spectrum](Row-Hermite-Spectrum.tex) | Explicit factorial divisor for a margin-dependent initial segment of the all-prime Smith spectrum; sharp largest-factor bound for complete-row masks; improved coarse all-prime largest-factor bound using short truncation. |
| [ATG-Spectral-Comparison](ATG-Spectral-Comparison.tex) | Direct application of the December 14 simultaneous adelic comparison to jet matrices; near-full-spectrum bound; exact matrix and multiway block-diagonal singleton countermodels; conditional fixed-length decision via claimed effective Vojta. |
| [Multiplication-Amplification](Multiplication-Amplification.tex) | Multiplication couples the original Smith witness to many higher-degree directions; all-prime largest-factor and real conditioning bounds \(O_\delta(ke)\) on a logarithmic scale, and \(O_{\delta,\eta}(e\log k)\) arithmetic bound on primes with reduction rank at least \(\eta k\). |

| [Residual-Multiplicity-Certificates](Residual-Multiplicity-Certificates.tex) | Tangent derivative forcing against isolated residual roots; generic transverse sections; sharp single-section height target for eventual even-length impossibility. |
| [Normal-Derivative-Lifts](Normal-Derivative-Lifts.tex) | Lift sections by powers of the curve equation so ordinary partial derivatives retain grid contacts and decrease degree; alternative one-section certificate with contact order four for even lengths. |
| [Multiplicity-Transfer](Multiplicity-Transfer.tex) | Transfer a forced multiple zero at the hypothetical point into divisibility of first nonzero grid jets; explicit subset-mass certificate and concentration-sensitive height bound without transversality. |
| [All-Prime-Diagonal-Covers](All-Prime-Diagonal-Covers.tex) | Retain the full binomial prime mass; assignment-independent lcm leakage, exact run corrections, and a uniform second-moment sieve loss for arbitrary displacement selections. |
| [Directional-Contact-Leakage](Directional-Contact-Leakage.tex) | Exact weighted transverse-degree inequalities for ambient and curve contact; conditional Runge-scale degree lower bounds and fixed-direction near-minimal line-cover obstruction. |
| [Balanced-Transport-Expansion](Balanced-Transport-Expansion.tex) | Arbitrary half-product ratio-two separation via bounded signed moments and Matveev; quantitative crossing-product lower bounds and strict Hall expansion for exact all-prime transport at high height. |
| [Bounded-Relation-Rigidity](Bounded-Relation-Rigidity.tex) | Balanced bounded-exponent multiplicative relations, odd-prime valuation rank, and simultaneous separation and counting of low-mass cuts. |
| [Transport-Fragmentation-Entropy](Transport-Fragmentation-Entropy.tex) | Common-denominator entropy bound for arbitrary vertex partitions and factorial-lcm capacity of selected displacement edges in exact prime transports. |
| [Localized-Fragmentation](Localized-Fragmentation.tex) | Local cheap-part moment collisions improve the fragmentation cost to nearly linear; a second bound above the square-root component scale and exact clipped-prime remainder budget. |
| [Vertex-Tangent-Quadratics](Vertex-Tangent-Quadratics.tex) | All-prime clipped tangent congruence, nonzero second coefficient at exact tangent equality, square-root full gcd bound, and single-vertex quadratic obstruction. |
| [Simultaneous-Star-Contact](Simultaneous-Star-Contact.tex) | One short polynomial with simultaneous high-order contact on arbitrary small cell subsets; degree-r vertex obstruction with polynomial height threshold and elementary length constraint. |

All of these are research notes, not independently refereed or fully formalized proofs. Literature priority is not established. Classical techniques and earlier literature are distinguished within the manuscripts. The ATG-Spectral-Comparison note explicitly applies the December 14 comparison in its matrix and shared-label cases, which also have elementary proofs. No general higher-order coupled tensor contradiction is claimed.

## Reproduction

- [Even-length extension certificates](even-extension/README.md): raw lower/upper streams for all thirteen even lengths 16386–16410, exact replayers, original adapted generators, SHA-256 hashes and coverage table. All 26 raw certificate blobs were compared with the local originals and match; the upper streams were also independently regenerated and exactly replayed in the connector runtime. Combined, the extension comprises 215 windows. The exclusion uses the earlier written Part IX and LXIV analytic estimates, which were not independently re-established in this synchronization.
- [Quantitative tests](quantitative): the two exact scripts and their recorded outputs.
- Other supporting tests are the `check_*.py` files here. Most require Python 3.10+ and SymPy 1.14; the exploratory component-peeling script also uses NetworkX. Do not run with Python assertions disabled.
- The Lean files here are candidate supporting declarations. Lean/Lake were unavailable in the local environment; do not describe them as kernel-verified. Older repository parts have their own separate verification records.

The 54 local source and raw-certificate files synchronized from the recent research sessions were compared by Git blob hash to the remote copies. ZIP archives are packaging of these files, not separate mathematical data.

## Open gaps

The complete complementary projection has no torsion above \(k\) in the indicated degree range, and its two-part has a quantitative bound for \(8\nmid k\). A class of odd primes now has an aggregate \(O(e\log k)\) bound. The unrestricted odd-prime bounds and a sharp-scale bound for the largest 2-adic factor at \(8\mid k\) remain open. The finite-degree approximation theorem now gives an explicit polynomial upper bound \(O_\delta(k^2e^2\log(2k))\) for that factor at every even length, improving to \(O_\delta(e)\) for integral monic half-degree witnesses (using the written prime-power factor theorem). For \(8\mid k\) there is now a proven two-factor splitting at every rank-one completion extending the two-adic valuation, not just the negative-coordinate Gauss region. At even lengths the same local-field irreducibility approach is also obstructed at every odd prime dividing the length. The row-Hermite argument bypasses local splitting: for positive omitted-grid margin it bounds a fixed fraction of the ordered Smith spectrum by a common integer of logarithmic size \(O_\delta((e+k)\log(2k))\); it bounds the largest factor at that scale for sufficiently many complete rows. For arbitrary masks the short-truncation argument gives the coarse all-prime bound \(\log\tau=O_\delta(k^3)\) when \(e=O(k)\). The simultaneous comparison now bounds all but an O(1/log k) fraction of the Smith factors at the desired logarithmic scale when e is proportional to k. Explicit abstract matrices and shared-label tensors show why ordinary tensor powers and uncoupled block encodings cannot resolve the singleton. Multiplication amplification now improves the unrestricted all-prime largest-factor bound from cubic to quadratic at complementary degree proportional to k, and gives the same quadratic scale for the inverse least real singular value. The sharp arithmetic bound holds for the prime part admitting maximizing witnesses of reduction rank at least a fixed fraction of k. The remaining low-rank case and the short-section spanning problem are open. The short-section coefficient-height theorem and elimination of a singleton residual rational point also remain unresolved. Neither the new finite exclusions nor the exact lattice saturation results imply uniform ratio-four impossibility.

### Latest certificate extension

Ten additional even lengths 16412–16430 passed exact local lower/upper replay (165 windows). The coverage record is [here](even-extension/coverage_16412_16430.txt). Raw streams and hashes were packaged in the separately supplied local archive, not uploaded to this repository in this update. The all-height interpretation still uses Parts IX and LXIV.

The residual multiplicity note reduces the eventual even-length exclusion, conditional on the stated prior height and gap inputs, to one squarefree-residual integral section of degree at most 5k/2, contact order five, and logarithmic coefficient height O(k log k) for each mask of size at most 0.3k². Generic existence is proved; the sharp coefficient bound is not. The unrestricted odd-length problem remains open.

The normal-derivative lift gives an alternative sharp target: a squarefree-residual ambient representative of degree at most floor(2.9k), contact order four on each assigned cell, and contact order three for both ordinary first partial derivatives. Its logarithmic coefficient height would need to be O(k log k). Generic existence and a coarse O(sk + k log k) coefficient estimate are proved; the sharp estimate remains open. Five exact masks and 216 local divisibility checks passed. No new finite length is claimed in this round.

Multiplicity transfer gives an alternative to squarefree residual sections: for a subset T of assigned cells carrying fraction alpha of log R_* with alpha at least |T|/k² + delta, the necessary height bound is O_delta(|T| + log k), with no transversality assumption. This restricts concentrated mass, not arbitrary dense masks or the entire unbounded length problem. No new length was excluded.

The all-prime diagonal-cover theorem proves that for sufficiently large k every k displacement offsets miss a product of eligible prime powers exceeding k^(k/100), even when small-prime assignments may be chosen freely. Any complete k-line cover from the displacement, reflected, row and column families must have more than k/200 non-displacement lines. The asymptotic sieve threshold is not evaluated; these constraints do not exclude general supports. No new length exclusion is claimed.

Directional contact leakage couples the preceding diagonal lcm obstruction with polynomial fiber multiplicity. Under the written Part LXVII and VIII estimates, degree D<=ak forces transverse degree r>>a k^(1/4) for ambient contacts, or r>>(t+1)k^(1/4) for curve contacts and t controlled directional derivatives. Any complete k+o(k)-line cover from a fixed finite family of directions must use only o(k) nonaxis lines. These are necessary restrictions, not a construction of a prohibited cover or new length exclusion.

Balanced transport expansion excludes mixed exact k-vertex row/column covers at log n > C sqrt(k) log²(2k) for sufficiently large k. Every proper balanced cut has two nontrivial crossing products, and arbitrary half-cuts obey the stronger signed-moment lower bound. This uses published Littlewood multiplicity and logarithmic-form estimates; it does not establish expansion for the rough-prime support, force a prohibited mixed cover, or exclude a new length.

Bounded-relation rigidity proves that, under the stated logarithmic height and exponent thresholds, every balanced relation to a power of two is a multiple of the original ratio-four relation. At log n comparable to k log k it yields odd-prime valuation rank at least 2k-O(log³ k); distinct balanced cuts in a common moment class obey joint rational spacing and counting bounds. These do not force rank deficiency or low crossing mass, and no new length is excluded.

Transport fragmentation entropy: at the preceding rigidity heights, deleting logarithmic mass W leaves at most O(log(2k)(1+(W/log n)^2)) components. Exact transport on selected displacement diagonals has product dividing ((k-1)!)^2 times their lcm (one factorial for canonical maximum-first transport). At Runge-scale heights deleting u diagonals leaves O((u+1)^2 log k) components. These do not force a low-mass separator, rank deficiency, or any new length exclusion.

Localized fragmentation strengthens the preceding estimate to c << (1+W/L) log(2+k/c) and c <= floor((sqrt(8k+1)-1)/2)+4W/(L-log(16k²)), at the preceding rigidity heights. For the clipped graph the canonical exact transport loses at most (k-1)! lcm(1,...,k), so at Runge-scale heights removing u diagonals leaves O((u+1)log k) components, rather than the previous quadratic dependence. No forced separator or new length exclusion is proved.

Vertex tangent quadratics: every full gcd satisfies g² <= M C_k (n+k-1), with log(M C_k)=O(k), including exact first-tangent cancellation. Each clipped vertex residual divides 4M² (later) or M² (earlier), yielding minimum degree two above an explicit exp(O(k)) height. A degree-two vertex gives an exact nonzero quadratic of log coefficient height O(k); Part VII excludes it above C k log(2k) in log n for k>=5. The constant is not shown compatible with the even Runge cap; earlier Part XXXI has stronger fragmentation at enormous length thresholds. No new individual length or uniform impossibility is proved.

Simultaneous star contact: with k>8r and log n>C k r^4 log(2r) log(2k), any r cells have total clipped logarithmic mass at most (2/3) log n+O(k), and every vertex has degree greater than r. The proof uses twice-clipped precision and the Part VII separation lemma. This avoids the very large length threshold of Part XXXI at the expense of a log k height factor; the constant is not shown compatible with the even Runge cap. No new length exclusion is claimed.
