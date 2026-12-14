# Arithmetic of a Prym variety associated with Erdős problem 686

This repository records reproducible arithmetic calculations for the smooth projective plane curve defined by \(P(x)=4P(y)\), with \(P(t)=t(t^2-1)(t^2-4)\).

## Variable block lengths

The [ratio-four note](lengths/EvenLengths.pdf) ([LaTeX](lengths/EvenLengths.tex), [verifier and counts](lengths/)) treats the product equation with disjoint blocks. It excludes all even lengths from 2 through 1024 for arbitrary starting points. At odd lengths from 3 through 1023 it excludes doubled earlier centers below \(2^{1024}\) and higher length-dependent bounds, and excludes all heights when the product of the doubled centers is a square. The general ratio-four problem remains unresolved by this work.

From `lengths/`, run `bash run.sh > replay.txt` and `diff counts.txt replay.txt` with GMP, g++, and Python with python-flint 0.9.0. Section 6 explains the checks. This proof is separate from the length-five Jacobian work.

The [squarefree parts theorem](lengths/SquareClasses.pdf) ([LaTeX](lengths/SquareClasses.tex), [coefficient verifier](lengths/offsets.cpp), [cross-check](lengths/check_offsets.py)) extends the odd-length result to every pair of positions. At odd lengths 3 through 1023, any representation of four must have distinct squarefree parts across all factors. For arbitrary odd lengths the note gives an explicit bound on the earlier center if a squarefree part repeats. Section 5 gives the reproduction commands.

## Results included

- The curve \(X\) has genus 6; its quotient \(C\) by simultaneous sign change has genus 2.
- The associated Prym \(A\) has dimension 4, and \(J(X)\) is isogenous over the rationals to \(J(C)\times A\).
- Exact finite-field computations give \(\#A(\mathbb F_7)=10942\) and \(\#A(\mathbb F_{11})=31455\).
- These coprime orders give trivial rational torsion on \(A\).
- A nonzero rational anti-invariant divisor class gives Mordell–Weil rank at least 1.

See [mathematical notes](notes.md), [exact verification code](verify.js), and [computed Frobenius data](data/frobenius.json). Run `node verify.js` with Node.js; no external dependencies are required.

## Geometric endomorphisms of the Prym

The two existing Frobenius polynomials certify that the Prym is absolutely simple and its geometric endomorphism ring is Z. See the [LaTeX proof](prym-endomorphisms/Prym-Endomorphisms.tex) and [field certificate](prym-endomorphisms/verify.py).

## Exact subgroup index on the genus-two quotient

The [saturation note](ratio4/index/Saturation.pdf) ([LaTeX](ratio4/index/Saturation.tex), [verification code](ratio4/index/)) gives an index-one certificate for Julsgaard's enlarged subgroup and an index-two calculation for the alternative generators based at (4, −300). It lists the correction to the latter basis and classifies the 19 rational Jacobian classes of canonical Kummer height at most two in the stated normalization. The full-basis conclusion uses Julsgaard's rank upper bound. The separate application to the product equation retains his logarithmic estimate and period relation.

## Ratio-four reduction

The [LaTeX note](ratio4/Erdos686-Ratio4.tex) and [PDF](ratio4/Erdos686-Ratio4.pdf) give a weighted Kummer height estimate and a second reduction for the ratio-four equation, using Julsgaard's original cutoff and arithmetic data. The [verification directory](ratio4/) contains the integer certificates, interval computation and a separate exhaustive search through the original cutoff. The earlier [288-bit note](ratio4/archive/Erdos686-288.tex) is archived in LaTeX.

## Scope and prior work

No new impossibility proof for the original integer equation is claimed. For related work, see T. Julsgaard, *Erdős’s least common multiple problem for block lengths five and six*, [aiXiv:2612.03214](https://aixiv.online/abs/2612.03214), as identified in correspondence, and [Erdős problem 686](https://www.erdosproblems.com/686). This repository does not independently certify that preprint or claim priority.

## Verification and provenance

The finite-field computations were executed and checked before upload. The geometric arguments are provided for scrutiny; this work has not undergone independent peer review. AI-assisted research and computation used OpenAI ChatGPT, with earlier investigations also involving Anthropic Claude.

No unverified higher rank bound, complete rational-point classification is asserted here.

## Integer-only length-five extension

[Exact bounded exclusion (LaTeX)](lengths/exact-lift/Exact-Lift.tex) and [standalone Python verifier](lengths/exact-lift/verify.py): no disjoint length-five blocks with ratio four for earlier starting index \(n\le 10^{2000}\). This extends the bounded search using exact quadratic lifting, not a global height bound. See the [addendum review](lengths/exact-lift/REVIEW.md) for scope and provenance.

## Structural restrictions and length three

[LaTeX review](lengths/structure/Structure.tex) proves carry and gcd constraints, including the strengthened even-length divisibility, and an unconditional asymptotic lower bound on the earlier starting index via the prime number theorem. It records the externally reported length-three exclusion and a separate Thue reduction, with a [PARI/GP reproduction script](lengths/structure/check_thue.gp) that has not been executed in our environment. The supplied Part II's explicit all-length lower bound is not certified here. No new claim of an unrestricted impossibility proof or priority is made.

## Length-seven starting point and HPC work plan

The [length-seven geometry note](length7/Geometry.tex) establishes smoothness of the plane septic in characteristic zero, gives an explicit set of possible bad primes, and proves that its sign quotient has genus six and its Prym dimension nine. The [exact verifier](length7/verify.py) replays the critical-value resultant and ten prime-field trace calculations. No rank or impossibility conclusion is claimed for length seven.

The [HPC work plan](hpc/README.md) distinguishes existing certificates from proposed parallel extensions, independent descents and extension-field counts. The older eight-page manuscript predates several results recorded here; consult the current sources and certificates instead.

## Part IV: faster quadratic-band method (intake)

A [reported-results and verification checklist](lengths/part4/REVIEW.md) records the supplied claims of an even-length extension through 4096 and an odd-length search through a center cutoff of 10^10000. The underlying files and logs are not yet available for independent verification. The [LaTeX band note](lengths/part4/Band.tex) independently proves an explicit necessary band and the discriminant-one identity. The certified ranges stated above are unchanged.

## Odd-length structural restrictions (manuscript intake, 12 December 2026)

The supplied eight-page draft *Multiplicative independence and square products in Erdős problem 686* reports three necessary conditions for any ratio-four solution at odd lengths \(3\le k\le127\), without a height restriction: multiplicative independence of all \(2k\) factors, strict bipartite expansion with pairwise coprime edge labels greater than \(k\), and exclusion of nonempty proper even-cardinality square-product subsets (square-class rank at least \(2k-2\)). The Runge-inspired auxiliary polynomial gives a reported explicit height cutoff for the latter configurations at every odd length.

See the [LaTeX intake and audit note](lengths/odd-structure/Intake.tex) and [exact cutoff checks](lengths/odd-structure/check_cutoffs.py). The seven published cutoff values, all 63 cutoff dominance inequalities, and the 8,190 even-subset count at length seven were independently checked. The supplied PDF reports 69,143,847 continued-fraction digits, 48,709 direct comparisons, 5,675 positive controls and zero unresolved cases. The original source archive, filters and logs have not been supplied or independently replayed here; the two reported filters share some routines. The prior certified ranges are unchanged. This is not a full odd-length exclusion or a priority claim.

The [literature register](literature/README.md) and [published-input gap deduction](literature/Vinogradov-Korobov-Gap.tex) record complementary analytic work; the structural argument is independent of those asymptotic prime estimates.

## Part V: prime support and diagonal congruences (12 December 2026)

The [LaTeX Part V intake and independent reductions](lengths/part5/Intake.tex) establishes equal prime support, prime-power confinement to the diagonal differences \(d+i-j\), the \(2k-1\) congruences modulo \(d+u\), and the precise divisibility \(d/\gcd(d,3)\mid\prod_j\gcd(m+j,n+j)\), using positive starting indices. The [exact critical-value script](lengths/part5/check_critical_values.py) verifies smooth reduction of the length-five plane model outside \(2,3,5,139,349\), including at 7, 11 and 13.

**Literature correction:** the broader Lebowitz-Lockard Conjecture 11 on equal radicals is false as literally stated, by explicit unequal-length identities; those examples do not resolve the equal-length ratio-four problem. The Part V note records the identities and references, as well as the van Doorn–Tang result on the different problem #451.

The supplied summary also reports cross-block gcd height balance, an effective gcd bound, conditional Cramér/abc consequences, a sharper even-length Runge cutoff, and simplicity of both length-five Jacobian factors. At the initial intake the Part V PDF and source archive were not attached; see the follow-up below for the subsequent manuscript audit. No new global impossibility theorem, rank upper bound, or extension of certified computational ranges is asserted.

### Part V follow-up: manuscript audited

The original four-page Part V PDF has now been supplied and reviewed. The [LaTeX addendum](lengths/part5/Addendum.tex) fills the geometric irreducibility hypothesis for the height-balance theorem with a proof for every \(k\ge2\), using Eisenstein, bounds on real critical-value multiplicities, and Bézout. It also repairs the numerical argument in the effective gcd lemma and gives a new exact diagonal budget:
\[
(d+u)/C_u\mid H_u(n),\qquad C_u\mid G_u,\qquad G_u/C_u\mid(k-|u|-1)!.
\]
Here the definitions are as in the addendum, using the Part V convention \(f_k(t)=\prod_{j=1}^k(t+j)\). In particular \(d/\gcd(d,3)\mid G_0\mid d(k-1)!\). The degree-two residual polynomials at \(u=\pm2\) have discriminant \(16k^2+9\); primes \(p>\max(k,3)\) at which it is a quadratic nonresidue must have their full prime power in \(d\pm2\) assigned to a unique matching pair on that diagonal.

The [exact addendum checks](lengths/part5/check_addendum.py) and [independent Frobenius verifier](lengths/part5/check_frobenius.py) were executed successfully. The latter reproduces all four displayed polynomials (including the Prym at 13) and their irreducibility over \(\mathbb Q\), using point counts for both curves over the first four extension degrees at 7, 11 and 13. This certifies rational simplicity of the two factors given the established decomposition; it does not give a rank upper bound.

The fixed-\(k\) height-balance estimate is justified using standard height theory, not with constants uniform in \(k\). The abc discussion is conditional; the Runge cutoff imported from Part IV still requires its proof. No new global impossibility theorem or larger certified search range follows. The original PDF is identified by its SHA-256 in the addendum; this repository update contains the audit and verification code, not a binary copy of the PDF or the unavailable original ZIP.

### Uniform prime-edge energy criterion (research target)

The [energy criterion note](lengths/part5/Energy-Criterion.tex) gives a new elementary reduction. Set \(L=\log(n+k)\) and \(w_{ij}=\log r_{ij}\), where \(r_{ij}\) is the part of \(\gcd(m+i,n+j)\) supported on primes greater than \(k\). If a sequence of solutions with \(k\to\infty\) satisfies \(\sum_{ij}w_{ij}^2\le B L^2\) for fixed \(B>0\), then \(L\ge(2/B-o(1))k\log k\). Hence a uniform estimate with \(B<8\), combined with the **reported but still unaudited** sharper even-length Runge cap, would exclude sufficiently large even lengths. The note proves the implication, not the energy upper bound. It also constructs an abstract cycle of prime labels satisfying ratio four, strict Hall expansion, multiplicative independence and the square-class restriction, demonstrating why these constraints alone do not suffice without consecutive-integer arithmetic. No extension of certified ranges or full impossibility is asserted.

### Part VI: weighted interpolation (theoretical research only)

The [Part VI manuscript](lengths/part6/Weighted-Interpolation.tex) uses integer polynomials vanishing at the grid points \((-i,-j)\) with prescribed multiplicities \(a_{ij}\). Pairwise coprimality of the rough gcd factors yields \(\prod_{ij}r_{ij}^{a_{ij}}\mid A(m,n)\). Choosing multiplicities in proportion to the logarithmic gcd weights gives an explicit uniform implication: for \(k\ge200\), \(E\ge(15/2)L^2\) forces \(\sqrt E\le34k^2\log(2k)\). In particular \(E<(15/2)L^2\) above \(L\ge13k^2\log(2k)\). This does **not** establish the energy bound in the much smaller reported even-length Runge window.

Assuming that Runge cap and \(L/\log k\to\infty\), every hypothetical solution must additionally satisfy a nonzero integer polynomial of degree at most \(\lceil(1/2+\eta)k\rceil\) for every fixed \(0<\eta<1/2\), with logarithmic coefficient bound \(O_\eta(k\log k)\). One-dimensional contact along the original curve reduces the number of interpolation constraints, and a function-field genus inequality gives a related quadratic energy estimate. No arithmetic analogue sufficient to close the window has been proved. The sharper Runge cap remains an unaudited dependency. No computational search ranges have been extended.

### Part VII: Matveev separation and concentrated energy

The [Part VII theoretical note](lengths/part7/Matveev-Energy.tex) imports Matveev's published linear-forms-in-logarithms bound and proves an effective separation lemma for low-degree auxiliary polynomials. For \(20\le D<k/2\) and \(L>C D^4\log(2D)\log^2(2k)\), with an effective absolute constant \(C\), it gives \(\sum_{w_{ij}\ge20L/D}w_{ij}^2<4L^2\) and \(E<(4+20k/D)L^2\). The result is uniform in the block length and does not use the sharper reported Runge cap. In the regime \(L\ge c k\log k\) it yields \(E=O_c(k^{3/4}\sqrt{\log k}\,L^2)\) and a superlinear occupied-edge bound \(T\gg_c k^{5/4}/\sqrt{\log k}\). More generally bounded-average-degree rough-prime graphs are excluded along sequences with \(L/\log^2 k\to\infty\). This is a theoretical improvement, but the energy bound is not constant in \(k\), the lower-height regime remains uncontrolled, and the target \(E<(8-\varepsilon)L^2\) throughout the even-length Runge window is still open. No computational exclusions were expanded. The deduction is an unrefereed proof draft, not a formal verification or priority claim.

### Part VIII: common auxiliary components and a square-root energy bound

The [Part VIII proof draft](lengths/part8/Common-Component-Energy.tex) improves the Part VII bound at \(L\ge c k\log k\) (fixed \(c>0\)) to \(E=O_c(k^{1/2}L^2)\) and \(T\gg_c k^{3/2}\). It uses a coprime resultant separation lemma to localize exceptional heavy edges to at most one low-height irreducible auxiliary curve, then applies Part VII's Matveev separation and the published [Binyamini–Cluckers–Novikov uniform rational-point theorem](https://doi.org/10.1093/imrn/rnae034), whose quadratic dependence on curve degree controls the number of grid positions on the exceptional curve. More generally, for sufficiently large \(k\) and \(L\ge(\log(2k))^{11}\), with \(D=\min(\lfloor k/3\rfloor,\lfloor\sqrt{L/(200\log(2k))}\rfloor)\), the note proves \(E\ll(1+k/D+(\log k)^\kappa)L^2\) for an absolute \(\kappa\). The argument bypasses prescribed factorization of leading homogeneous forms rather than claiming such a construction exists. It applies to either parity and does not use the reported sharper Runge bound. The constant-energy target and complete impossibility remain open; no computational exclusions were expanded. This deduction is an unrefereed proof draft, not a formal verification or priority claim.

### Lean 4 formalization (initial proof source, 13 December 2026)

The [Lean project](lean/README.md) pins Lean and mathlib v4.19.0 and contains [formal proof source](lean/Erdos686.lean) for the block product, diagonal congruences, matching-power differences, quadratic residual identities and nonroot tests, local Taylor divisibility, finite energy inequalities and an explicitly conditional energy contradiction. The full ratio-four impossibility proposition is defined but not proved. The [CI workflow](.github/workflows/lean.yml) is configured to build the project and inspect representative theorem dependencies for unproved placeholders. The initial source passed [GitHub Actions run 49165118822](https://github.com/combinatah/erdos686-prym-arithmetic/actions/runs/49165118822); the five printed dependency audits contain only standard Lean axioms. Part IX adds further elementary proof source; consult its separate build status before claiming kernel acceptance. The deeper interpolation, height, resultant and analytic estimates in Parts V–VIII remain to be formalized. No computational range is extended.


### Part IX: positive Runge tails and second-order matching (13 December 2026)

The [proof draft](lengths/part9/Positive-Runge-Tails.tex) proves a positive, decreasing square-root truncation error for every even length via cut-integral moments. For a square ratio \(s^2\), doubled earlier center \(Y=2n+k+1\), and \(\nu=2\) when \(4\mid k\), \(\nu=1\) when \(k\equiv2\pmod4\), it gives
\[
Y^\nu<s\,2^k k^{\nu-1}\sqrt{(k-1)!}.
\]
In particular the leading height coefficient is \(1/4\) in the first congruence class and \(1/2\) in the second. This is an independent explicit refinement of the known fixed-length Runge approach, not a priority claim. The stronger reported Part IV cutoff for all even lengths remains unaudited. Combining the proved cutoff with Part V yields sufficient uniform energy constants \(B<8\) and \(B<4\), respectively; neither bound has been proved in the required height range.

For all lengths, the same note proves the second-order divisibility
\[
\gcd(m+i,n+j)^2\mid f_k'(-i)(m+i)-4f_k'(-j)(n+j).
\]
At the main diagonal, for \(k\ge3\), every prime power \(p^e\Vert d\) with \(p>k\) must have a unique \(j\) satisfying \(3(n+j)\equiv d\pmod{p^{2e}}\). Thus the rough gap part has a squared congruence modulus. An application of the Part VII Matveev separation lemma also gives an effective obstruction to a saturated diagonal with at most two occupied rough-prime edges: writing \(q_u=(d+u)/\prod_{i-j=u}r_{ij}\), such a diagonal at \(k\ge5\) forces \(L\ll \log(2k)((|u|+1)\log(2k)+\log q_u)\), with an absolute effective constant. These are theoretical restrictions, not a full impossibility proof. Part IX's analytic and transcendence arguments have not been formally verified or independently refereed.

The [external GitHub audit](literature/External-GitHub-2026-12-13.md) records inspected PR source and merge status, including the December 13 fixed-gap reduction and the December 11 fixed-even-length finiteness proof. No computational ranges are extended.


### Part X: effective local contact and private prime support (13 December 2026)

The [LaTeX proof draft](lengths/part10/Private-Prime-Support.tex) and [exact coefficient verifier](lengths/part10/check_contact.py) specialize the Part VI local contact construction to length five. Degree-seven polynomials with 29-fold contact at each of the 25 matching points yield explicit two-sided full-gcd bounds for \(n>10^{1945}\), without Jacobian arithmetic or logarithmic forms. For \(n>10^{2000}\), every cross-block gcd exceeds 6000. Each of the 25 cells therefore has its own distinct prime with a power greater than four dividing the matching terms; at least 22 of these primes exceed five. Every block term has at least five distinct prime factors, and every diagonal difference \(d+s\) has at least \(5-|s|\). All 25 contact coefficient identities and constant inequalities were checked in SymPy 1.14.0. This is an effective structural restriction beyond the existing bounded exclusion, not an enlargement of that search, a Lean verification, or a global impossibility proof. No priority or independent peer-review claim is made.


### Part XI: center-gcd separation and exceptional approximants (13 December 2026)

The [proof draft](lengths/part11/Center-Separation.tex) and [exact checker](lengths/part11/check_center.py) use degree-15 local contact polynomials with 69-fold contact, and an exact rational interval around \(4^{1/5}\) rather than the coarse norm-based nonvanishing bound. They give \(g_{33}^{69}>N^9/(2^{69}10^{5454})\) for \(n>10^{10}\), hence \(g_{33}>10^{181}\) beyond the existing \(10^{2000}\) exclusion, with a next continued-fraction partial quotient satisfying \(a_{\rm next}+2>10^{362}\). The general construction shows an effective irrationality measure of exponent strictly below \(5/2\) for \(4^{1/5}\) would give an independent effective height bound, not automatically an exclusion. No such measure is established. The degree-15 coefficient vectors were computed and kernel identities checked; the new checker records all exact threshold tests and requires a clean replay. The 25 Part X identities were independently replayed. See the note for Bennett, arithmetic holonomy and external GitHub review, cubic central congruence and limitations. No search ranges extended.

Parts X–XI add Lean proof source for modular unit cancellation, contact transport given identities, matching-power uniqueness, central cubic and fifth-power divisibility, and the conditional numerical implications. Full formalization and new CI acceptance are not claimed. 


### Part XII: infinity-divisor independence and Baker–Bilu obstruction

The [proof draft](ratio4/infinity/Infinity-Divisors.tex) and [independent exact verifier](ratio4/infinity/verify.py) prove that the genus-two quotient Jacobian is torsion-free over the splitting field \(K\) of \(T^5-4\). The four differences of its five points above infinity, and their counterparts on the original quintic, are independent by the irreducible rational cyclic-five augmentation representation. In particular the geometric affine unit group of the original curve is constant, ruling out the direct Baker–Bilu two-unit criterion on that curve, not its application after finite covers. The rank over \(K\) is at least four more than the rank over \(\mathbb Q\). All finite-field counts, good-reduction checks and resultant group orders were independently executed. The arithmetic torsion exclusion is supplied in Lean, not the geometric proof. No new integral-point exclusion follows.

### Part XIII: explicit central contact and inter-solution gap

The [proof draft](lengths/part13/Contact-and-Gap.tex) gives the explicit bound \(g^{11}<43818432y^3\) for the center gcd \(g=\gcd(x,y)\), from an integral polynomial identity with homogeneous remainder of degrees 11 and 13. It also gives \(y_2>g_1g_2y_1\) for two hypothetical solutions above the previous cutoff, hence \(2^{23}10^{1818}y_2^{10}>y_1^{13}\) and \(y_2>y_1^{6/5}\). The general family approaches the exponent \(3/2\). The primitive equation gives \(v_\ell(4q-p)=2v_\ell(g)\) for each prime \(\ell>5\) dividing \(g\). The Part XI contact certificates and thresholds were independently replayed, and the new [integer identity checker](lengths/part13/check_contact_identity.py) verifies the small central certificate. The gap cannot exclude an isolated solution. No new numerical search ranges or global impossibility claim.

The previous Part XI Lean build (49182349728) failed from syntax and large integer normalization; the first repair (49183248087) stack-overflowed. The new source replaces the latter numeric computations with a parameterized monotone-power proof and external exact constant checks, and adds the determinant, primitive and explicit polynomial lemmas. See the live CI status before claiming kernel verification.


### Verified Lean build (Parts X–XIII)

[GitHub Actions run 49183950767](https://github.com/combinatah/erdos686-prym-arithmetic/actions/runs/49183950767) completed successfully at commit `ba0bdde1bf4e74e1195c141e4cff94dc1e4c6bc8`. All twenty printed dependency audits contain only standard foundational axioms and no `sorryAx`. In particular the exact central contact identity and eleventh-power divisibility, primitive identity, determinant divisibility, conditional gap implication, and finite torsion-prime exclusion are kernel-accepted. The analytic bounds, coefficient certificate transport at actual solution points, and geometric arguments are not all formalized. The earlier failure reports above are historical. No Lean source was changed by the documentation update.

### Part XIV: genus-two endomorphisms and a quotient Chabauty target

The [proof draft](ratio4/genus2-endomorphisms/Genus2-Endomorphisms.tex) and [exact numerical checks](ratio4/genus2-endomorphisms/verify.py) establish \(\operatorname{End}_{\overline{\mathbb Q}}J(C)=\mathbb Z\) by comparing the ordinary dihedral quartic Frobenius fields at 11 and 19 (distinct unique quadratic subfields). Combining with the earlier Prym theorem gives geometric endomorphism algebra \(\mathbb Q\times\mathbb Q\) for \(J(X)\), Neron--Severi rank two, and automorphism group of order two. Standard direct Runge and geometrically Galois maps to the projective line are also obstructed; these obstructions do not exclude methods on covers. A certified Prym rank upper bound of three would enable Chabauty using the anti-invariant differentials, conditionally yielding at most 40 rational points at 13 before residue-disk analysis. The rank bound and classification remain unresolved. Numerical constituents checked; new geometry not Lean-formalized. No new search range or impossibility result.


### Part XV: verified local contact framework and saved order-69 certificates

The [integer denominator-clearing proof](lengths/part15/Integral-Denominator-Transport.tex) replaces the local valuation argument by a gcd quotient and modular inverse, preserving the exact multiplier \(A^{2a}\). The [saved exact vectors](lengths/part11/contact69-certificates.json), [stdlib integer replay](lengths/part11/verify_saved_contact69.py), [Lean data](lean/Contact69Data.lean), and [concrete Lean certificate module](lean/Contact69.lean) record the two degree-15 certificates. Both contact matrices were independently reconstructed with rank 69 and checked in exact integer arithmetic. The saved-vector replay passed the new CI replay step. The generic truncated-polynomial soundness and modular uniqueness theorem, as well as the full 25-prime selection implication, passed [run 49185523352](https://github.com/combinatah/erdos686-prym-arithmetic/actions/runs/49185523352), with 38 audited declarations and no sorryAx. The four large finite checks in Contact69 use native_decide and explicitly depend on Lean.ofReduceBool; they are not claimed to be kernel-only computations. The initial concrete build failed on two symbolic proof scripts; a repaired concrete build and the central lower-bound assembly have been submitted. The final full-gcd lower bound still needs formalized archimedean nonvanishing and evaluation estimates. No new exclusion range or impossibility claim.



### Part XVI: Prym rank lower bound four and the affine Chabauty threshold

The [proof](ratio4/prym-rank/Prym-Rank-Lower.tex) uses four explicit line sections at seven, whose reductions are degree-five divisors on the rational grid. Hensel factor coefficients and tiny-integral Newton sums produce a nonsingular four-dimensional anti-invariant logarithm matrix, with determinant -24 modulo 7; two invariant coordinates also give determinant -24. Thus the Prym rank is at least four, and the full rational Jacobian logarithm spans its Lie algebra at seven. The prior rank-at-most-three Chabauty target is impossible. With the earlier quotient rank lower bound, total rank is at least nine. The [independent exact checker](ratio4/prym-rank/verify.py) reconstructs the local coefficients; no integral-point search is expanded. Lean finite checks and the local Taylor identity are submitted to CI, not the abelian integration proof. No rank upper bound is proved.

Using the actual rational/geometric Neron-Severi rank two and one closed degree-five boundary point with two complex pairs, Leonhardt–Lüdtke–Müller's affine quadratic Chabauty sufficient criterion (Theorem A(2), Remark 1.4) is \(10-r>0\). Thus if the total rank can be certified to be nine, the modified affine depth-two locus is finite. This changes the upper-bound objective to Prym rank exactly four (using the external quotient rank-five result). The criterion alone is not a computed exclusion.

The [repair run 49186985377](https://github.com/combinatah/erdos686-prym-arithmetic/actions/runs/49186985377) passed the complete Lean build, including the conditional center-column lower-bound assembly: 55 audited declarations, 12 with the disclosed native-evaluator dependency and none with sorryAx. All eight historical incidents are documented in [CI-AUDIT.md](lean/CI-AUDIT.md).


### Part XVII: complementary Prym Selmer bound

The [new proof draft](ratio4/prym-descent/Complementary-Selmer.tex) establishes a dimension bound of two for the complementary degree-16 isogeny Selmer group. The kernel is the norm-one square-class module of the pure quintic field \(\mathbb Q(2^{1/5})\). Its class number is one by the Minkowski bound and explicit principal prime norms. The Prym has connected Neron special fibers at 139 and 349, by the two-node/one-node regular semistable models and connected norm kernel. Consequently the global norm-square space is three-dimensional (two norm-positive unit classes and the degree-four prime above 3). Its restriction to \(H^1(\mathbb Q_3,V)\) is surjective by the explicit norm-one unit and prime generator. The self-dual local Kummer image is one-dimensional, yielding the Selmer bound. The other degree-16 polarization Selmer group remains uncomputed: rank four would follow from a dimension upper bound of two for it. The [finite checks](ratio4/prym-descent/verify.py) and Lean arithmetic are independent of the geometric/cohomological proof. No rank upper bound of four or impossibility theorem is claimed.

[Part XVI repaired CI run 49188582601](https://github.com/combinatah/erdos686-prym-arithmetic/actions/runs/49188582601) passed with 60 audited declarations, 12 disclosed native evaluator dependencies, and no sorryAx. The new finite descent checks are submitted to CI separately.


### Part XVIII: complementary descent completed; Prym rank at least five

**Supersedes the rank-four target in Parts XVI–XVII.** The [proof](ratio4/prym-descent/Exact-Complementary-Selmer.tex) gives four independent rational polarization Kummer classes via genus-two norm characters at 13, 17, 19 and 37. It derives an explicit complementary Kummer evaluation formula at the six ramification points and constructs a nonzero rational class supported on the fibers \(t=\pm1\). At 2, a second local class comes from \(t=-1/2\). Exact square-class arithmetic in the quotient by \(\theta^{11}\) proves that the global candidate space intersects the local Kummer image in just two elements. Thus the complementary Selmer group equals the rational Kummer quotient and has dimension exactly one; the corresponding isogeny-primary Sha subgroup vanishes. This proves \(\operatorname{rank}A(\mathbb Q)\ge5\) and total rank at least ten, ruling out the prior sufficient affine depth-two rank criterion. The full polarization Selmer upper bound and the independent impossibility proof are not established. The [finite verifier](ratio4/prym-descent/verify_exact.py) and new Lean checks contain the explicit arithmetic, not a formalization of the geometric proof.

Part XVII's [CI run 49189663543](https://github.com/combinatah/erdos686-prym-arithmetic/actions/runs/49189663543) passed the finite certificate replay and Lean audit. Part XVIII checks are submitted separately.


### Parts XIX–XX: optimality of the rational-function approximation method; integer contact intervals

[Part XIX](ratio4/cusp-pencils/Approximation-Optimality.tex) proves that for every fixed rational function on the genus-six curve, the ramification-degree ratio \(5e/d\) at its five infinity points is at most \(5/2\). Any potential improvement factors through the genus-two quotient by comparing the divisor of \(f-f\circ\iota\) with its pole bound. Riemann–Hurwitz then leaves degrees 2, 3, 4, 5, 7, 9. Degree 2 is hyperelliptic and degree 9 would produce a forbidden rational theta characteristic. The [exact verifier](ratio4/cusp-pencils/verify.py) enumerates all 197 line bundles of the good reduction at 11 and computes the cusp Wronskian kernels for the other four degrees. The 208 nonzero projective kernel vectors for degree seven all violate a Pluecker equation. This excludes fixed single-function improvements of the approximation exponent, not all effective approaches. The finite-field arithmetic is computer-assisted, and the geometric/height arguments are not Lean-formalized.

[Part XX](lengths/part20/Integer-Contact-Intervals.tex) replaces the analytic nonvanishing argument of Part XI with an elementary integer box. The [checker](lengths/part20/verify.py) certifies positive and negative interval endpoints, respectively, for the two saved contact polynomials, including reflection. The previous central-gcd bound follows from the existing divisibilities and coverage; this is not a new exclusion range. Lean checks the finite interval endpoints via the explicitly disclosed native evaluator; the point-to-box and termwise implications remain written proofs.

The [Part XVIII repair run 49191136359](https://github.com/combinatah/erdos686-prym-arithmetic/actions/runs/49191136359) passed: 71 audited declarations, 12 with native evaluator dependency and none with sorryAx. The new arithmetic checks are submitted to CI.


### Part XXI: primitive cofactor norm reduction

[Part XXI](lengths/part21/Primitive-Cofactor-Norm.tex) proves \(h\mid240(17y^2-5)\), \(g^2\mid64(h+300q^3)\), and \(\gcd(h,g^2)\mid300\) for \(h=4(4q-p)/g^2\). A fixed quadratic field of discriminant 85, with class number two, yields a norm factorization with bounded determinant \(ad+bc=4\cdot3^e\) and \(a,b=O(\sqrt h)\); the central gcd and these two small coefficients have limiting exponent \(1/5\) in the solution height. The note gives a mixed determinant gap and a counterexample to sufficiency of the elementary congruences alone. The [finite verifier](lengths/part21/verify.py) checks identities and constant arithmetic, not the ideal-theoretic argument. Lean source includes the primitive cofactor divisibility and cubic congruence and a common-divisor bound of 1200 (the sharper dyadic refinement to 300 is proved in the manuscript). No new exclusion range or impossibility is asserted. The Part XIX and XX exact Python checks passed in run 49192664207; the Lean syntax errors are repaired in the subsequent commits.


### Part XXII: saturated contact lattices and exceptional abc triples

[Part XXII](lengths/part22/Saturated-Contact-ABC.tex) constructs two order-110, degree-24 contact certificates using a five-dimensional saturated kernel and exact GMP lattice reduction. Direct homogeneous identities and integer interval evaluation give (y^{14}<10^{2634}g^{110}) for (y\ge10^{100}), hence (g>10^{230}) above the previous (10^{2000}) exclusion. A hypothetical remaining solution gives a primitive abc triple with (c/\operatorname{rad}(abc)^{21/20}>10^{40}). The imported effective abc inequality yields a finite height cap for each fixed odd length, not a uniform length cap or a new exclusion. The OpenAI constant is far too large for the existing search threshold. [Verifier and generator](lengths/part22/verify.py) reproduce exact certificate vectors in CI; the arithmetic was independently checked locally, while the mathematical reduction is a written proof, not Lean-formalized.


### Part XXIII: all-prime transport and high-order Prouhet cuts

[Part XXIII](lengths/part23/Prime-Transport-Prouhet.tex) replaces the rough-prime matching graph by an exact prime-valuation transport matrix: column products equal the earlier factors, row products divide the later factors with total quotient four. This avoids losing the small-prime contribution and does not assume pairwise coprimality. Prouhet–Thue–Morse/Walsh half-partitions of any even length divisible by \(2^a\) produce explicit nonzero half-product differences with order-\(r\) cancellation for masks of weight \(r\). All four quadrant products divide those differences. Both orientations of every admissible same-order Walsh cut therefore carry at least \((2r-o(r))\log(n+1)\) transport mass in the specified high-height regime; the same-mask cross bound is sharper and unconditional. A local version works for arbitrary affine cubes of indices in both parities; at four-term cubes the two integer divisors are explicit quadratic expressions. The note also proves a sparse weighted countermodel to the Walsh-cut and entry-cap constraints alone, so it does not misrepresent them as a constant-energy theorem. [Exact constituent checker](lengths/part23/verify.py) and Lean algebraic/divisibility lemmas are submitted to CI. No search range is expanded and no impossibility claim is made.

External review: Tao's 2026 anti-sieve paper, classical Prouhet moment identities, the December 12 OpenAI release (including the actual source statement of Vojta Theorem A, with data-dependent exceptional loci/constants), Anthropic's formalization report, and the current open-math-agents title search. No new external theorem is imported into the Prouhet proof. The existing Part XXII use of effective abc is not a uniform length bound. The failed Part XXII Lean run 49196255929 was traced to expansive ring normalization at exponents up to 5170. The repair uses factored power identities instead; no theorem statement is removed. New CI results are to be checked before describing the repair as accepted.


### Part XXIV: cyclotomic multiplicity, bounded multiplicative rigidity and adaptive cuts

[Proof](lengths/part24/Multiplicative-Rigidity.tex) bounds the first nonzero moment of any nonzero bounded coefficient vector by norms at prime-order roots of unity, then applies Matveev to the first nonzero Taylor coefficients. Equal-sum relations with coefficient bound polynomial in k are excluded above log(n) of order sqrt(k)(log k)^(5/2); the cited Borwein--Erdelyi--Kos bound improves the ternary threshold to order sqrt(k)(log k)^2 and excludes unequal sums there as well. A box-pigeonhole argument gives multiplicative rank at least 2k-O_c(sqrt(k)(log k)^(3/2)) when c k log k <= log n <= k log k. The all-prime graph is connected in the ternary regime; arbitrary cuts have explicit minimum weights, and an adaptive component-labelling moment collision gives a fragmentation bound. These do not imply constant energy: the Part XXIII weighted cycle is an explicit obstruction. [Exact constituent verifier](lengths/part24/verify.py), not a solution search. Analytic and cyclotomic proof not yet Lean-formalized. Two earlier high-exponent Lean association steps have been rewritten with explicit equalities.

External review: Matveev's published estimate is used, not the recent effective abc announcement. The Claude-assisted [lean-matveev-theorem repository](https://github.com/jcobosmeta/lean-matveev-theorem/tree/4ecdc9f1dc6bac40a7f61ca41f620b176704e550) was inspected at the statement and axiom-audit level; it targets Lean 4.36.0 versus this repository's 4.19.0. No external formal proof is imported or claimed locally replayed. Tao's anti-sieve estimates concern density rather than the pointwise ratio-four exclusion. OpenAI's December 12 Vojta source statement allows constants and exceptional loci depending on all fixed data; it supplies no uniform-in-k effective bound here. No new finite search range or impossibility theorem.


### Part XXV: almost-geometric chains and local rigidity

[Part XXV](lengths/part25/Almost-Geometric-Chains.tex) proves a new local obstruction with effective absolute constant: every simple eight-edge path (or eight-cycle), with internal residual product \(B\) after dividing the original factors by its two incident labels, satisfies \(\log n\le C\log(2k)(\log(2k)+\log B)\). Four alternate labels can be corrected by residual factors to give integer approximants to a geometric progression of ratio \(4^{\pm1/k}\). A small integer cross product yields a quadratic polynomial of coefficient height \(O(kB^2)\) nearly vanishing at the limiting ratio, contradicted by Part VII's Matveev separation. A zero cross product instead yields an exactly vanishing nonzero linear polynomial in \(m,n\). Five- and six-edge paths also give a near-square lower bound for labels. After arbitrary edge deletion of logarithmic mass \(W\), good vertices of degree two form paths of at most six vertices. This gives the explicit edge-count and residual-mass inequalities in the note. These exclude the Part XXIII abstract degree-two cycle as an actual high-height consecutive-factor realization, but do not improve the older global energy bound or prove impossibility. [Exact constituent tests](lengths/part25/verify.py) and five Lean algebraic/degree-sum lemmas are submitted to CI.

The [Part XXIV repaired CI run 49199727940](https://github.com/combinatah/erdos686-prym-arithmetic/actions/runs/49199727940) succeeded, with 97 axiom-audit declarations, 15 with the disclosed native evaluator dependency, and none with sorryAx. All finite Part XXIII and XXIV tests passed, including 49,032 coefficient-vector checks. The new Part XXV mathematical proof uses the published Matveev theorem, not the new OpenAI effective abc or Vojta claims; full analytic formalization is still outstanding.


### Part XXVI: higher Hankel obstructions on moment-balanced packets

[Part XXVI](lengths/part26/Moment-Packet-Hankel.tex) proves a packet-chain theorem for fixed size h, moment order r>h/2 and determinant order d with r(d-1)>=hd/2. For k>4hd(d-1), any simple 4d-edge chain of disjoint balanced packets satisfies log(n)<=C_{h,r,d} log(2k)(log(2k)+log B), with B the internal residual product. The packet ratios approximate 4^(h/k) with relative order n^(-r), so signed d-by-d Hankel minors have coefficient height polynomial in k and B. The rank-deficient case is also proved: specializing the numerator variable at a unique packet root makes the formal Hankel matrix anti-triangular, certifying a nonzero polynomial of bounded degree. Symmetric pairs (h=r=2) give a folded-graph obstruction for all even k>16. Four-factor order-three packets give cubic minors; eight explicit disjoint packets at k=376 make the twelve-edge theorem nonvacuous. The graph may have degree four or more at individual vertices. The result does not show the existence of such a chain in every hypothetical solution or improve the global energy bound. [Exact packet checker](lengths/part26/verify.py) and two Lean arithmetic constituents submitted to CI.

The [Part XXV CI run 49200893888](https://github.com/combinatah/erdos686-prym-arithmetic/actions/runs/49200893888) passed all finite checks (2401 cross products, 300 corrected sequences, 16770 graph implications) and the full Lean audit (102 declarations, 15 native evaluator dependencies, zero sorryAx). The new higher Hankel argument uses the published Matveev input and remains a written mathematical proof, not a complete Lean formalization or global impossibility claim.


### Part XXVII: projection-line trades and a low-degree capacity barrier

[Part XXVII](lengths/part27/Projection-Trade-Barrier.tex) proves an exact arithmetic trade obstruction for arbitrary rational projection lines: any bounded-degree signed incidence trade among occupied rough-prime cells with residual product B forces log(n)<=C_D log(2k)(log(2k)+log B). This uses pairwise coprime rough labels and the Part VII published Matveev separation, not all-prime products without coprimality.

The attempted unavoidable-packet-chain implication has a rigorous barrier in a numerical relaxation. For large k divisible by four, a mixture of uniform permutations and sign-class-exchanging permutations yields an abstract weighted matrix with exact row/column totals L, O(k^(3/2)) occupied cells, max weight O(L/sqrt(k)), and energy Theta(sqrt(k) L^2). Its mass on every non-axis real irreducible curve of degree <=k^(1/8), counted with ambient multiplicity, is strictly below degree times L by a fixed relative margin. An elementary convex-arc grid bound and a uniform exponential-moment/finite jet-pattern argument prove the simultaneous assertion. Using Part VII's leading-form lower bound, the model satisfies all numerical size inequalities from low-degree polynomial divisibility for the stated coefficient budget and high-height window. Any fixed-size packet has almost all of its incident mass outside two chosen neighboring packets. Thus local packet obstructions and these numerical capacities alone cannot force constant energy. The model does NOT satisfy exact prime divisibility or claim all previous arithmetic conditions; it is not a solution or a counterexample to Erdos 686. It does not cover the higher-degree interpolation range of Part VIII. [Finite exact constituent checks](lengths/part27/verify.py) and four Lean arithmetic lemmas submitted to CI. The probabilistic existence and real-curve argument remain written proofs.

[Part XXVI CI run 49201522327](https://github.com/combinatah/erdos686-prym-arithmetic/actions/runs/49201522327) passed all finite checks and 104 Lean axiom audits, 15 disclosed native evaluator dependencies, zero sorryAx. The new line-trade and barrier manuscript is separate. No search range expanded and no impossibility theorem established.


### Part XXVIII: nonalgebraic symmetric limits and all-prime gap fragmentation

[Part XXVIII](lengths/part28/Symmetric-Contact-Fragmentation.tex) establishes an actual uniform arithmetic obstruction. For each fixed epsilon>0 and sufficiently large k, log(n)>C_epsilon*k implies every main-diagonal and reflected-diagonal gcd is <n^epsilon, including all small-prime contributions. Consequently every exact prime power dividing either m-n or m+n+k+1 is <n^epsilon (after enlarging the constants). Along hypothetical solutions with k and log(n)/k tending to infinity, both gaps have an unbounded number of distinct prime divisors. Bounded prime support forces log(n)=O_T(k). The thresholds are effective in principle, not numerically optimized.

The contact construction scales by the lcm of 1,...,k and a binomial-ratio denominator, both of logarithmic size O(k). It transfers arbitrary fixed jet orders at all cells to divisibility by powers of g/gcd(g,MQ), keeping small primes except for an O(k) logarithmic loss. The key new ingredient is a uniform bounded-degree contact-order bound on the symmetric diagonals: normalized local polynomials have the compact limiting family e^(az) sin(pi*b*z)/(pi*b), including z*e^(az) at b=0, with |a|+b=1. For quotient +4 or -4 every limiting branch is nonalgebraic by elementary exponential independence on a compact algebraic curve. Effective finite-jet rank certificates follow by compactness, interval arithmetic and uniform Taylor coefficient estimates. Two successive fixed-degree contact polynomials, plus resultant uniqueness, then remove the exceptional factor and force a contradiction for each macroscopic symmetric gcd. No Matveev or new effective abc/Vojta theorem is needed for this two-gap result. An additional general-cell localization theorem (using Part VII) shows all macroscopic gcds are supported on one auxiliary curve of degree at most floor(1/epsilon) with at most its degree squared grid points.

[Exact verifier](lengths/part28/verify.py) reconstructs the quadratic limiting minors for both signs and a nonzero resultant, and checks 910 actual finite rational jet matrices. These passed independently in local exact arithmetic. Lean reflection/congruence constituents are submitted to CI, not the analytic proof. The [Part XXVII CI run 49202825702](https://github.com/combinatah/erdos686-prym-arithmetic/actions/runs/49202825702) succeeded with 108 axiom audits, 15 disclosed native dependencies, zero sorryAx. No new solution-search range or full impossibility theorem. The off-diagonal derivative ratios can degenerate to algebraic limiting branches, so the symmetric proof is not automatically uniform over all grid cells.


### Part XXIX: integral grid quotients and simultaneous divisibility

[Part XXIX](lengths/part29/Integral-Grid-Quotients.tex) proves the full order-r grid ideal statement over Z: ambient vanishing at all k^2 grid points implies membership in (F(X),F(Y))^r, hence division by the entire common product F(n)^r yields an integer polynomial of degree reduced by kr. The two diagonal quotients have degree at most k-1. Their tangent congruences give exact extra-prime valuations truncated at the matched-cell valuation; no prime >2k dividing F(n) can divide both. Every rough common prime outside F(n) is localized to a half-integer intersection and divides an explicit residual value of size at most 5(3k)^|v|. The two quotients have no simultaneous affine zero on the characteristic-zero curve.

A fixed family of seven degree-at-most-(k-1) quotients (two diagonal and five mixed row/column covers) admits a constructive integral Bezout identity modulo the original equation, with explicit constant C_k=2^(2k+2)((2k-2)!)^3 lcm(1,...,10k)^(2k-1). At actual solutions the common gcd divides the much sharper 2(2k-2)! lcm(1,...,10k)^2. In particular its logarithm is O(k log k), independent of height. An exact fixed-divisor formula for the shifted row quotient family also gives a universal small-prime bound for each row. The [verifier](lengths/part29/verify.py) constructs the integral identities at k=2..5, checks quotient and intersection formulas through k=8 and fixed divisors in 3946 ordinary examples; all passed in an independent local Python run. The new six Lean algebraic constituents are submitted to CI. The general algebraic and valuation proofs are not fully Lean-formalized. No argument yet forces a prohibited common prime from the original matching; no impossibility or new search range is claimed.

[Part XXVII CI run 49202825702](https://github.com/combinatah/erdos686-prym-arithmetic/actions/runs/49202825702) passed all finite checks and 108 axiom audits, 15 disclosed native evaluator dependencies, zero sorryAx. The current limited external search found the same open ratio-four status, with no independently validated full proof located.


### Part XXX: all-grid resonance resolution and fragmentation of every factor

[Part XXX](lengths/part30/All-Grid-Contact-Fragmentation.tex) removes Part XXVIII's restriction to the two symmetric diagonals. Arbitrary local derivative ratios are reduced by reflection, interchange and rescaling to a compact sine-exponential family with normalized ratio C in [0,1]. Exponential independence proves that its only algebraic limiting branches occur at C=1 and matching parameters. An exact binomial-times-harmonic adjacent ratio excludes that near-resonance at the block endpoints. In the interior a transverse change u=v+tau*w, tau=max(|log c|,|H_j-H_i|), resolves the degeneration: the effective finite-jet limit is (A_0+A_1*v)/(H_i+pi*cot(pi*v)), with max(|A_0|,|A_1|)=1. This is nonalgebraic by the infinitely many cotangent poles. Exact reciprocal-sum differences bound the divided higher-order errors without losing a factor 1/tau. Compact finite-jet rank certificates on the resolved and nonresonant families give a computable uniform bounded-degree contact cutoff at every grid point. Applying Part XXVIII's all-prime jet transport and bounded-degree resultant argument then proves max_{i,j} gcd(m+i,n+j)<n^epsilon for every fixed epsilon>0 at sufficiently large k and log(n)>C_epsilon*k. Every exact prime power of every individual factor in both blocks is also <n^epsilon after enlarging the constants. Thus even one factor of bounded prime support forces log(n)=O_T(k). No Matveev or new effective abc/Vojta theorem is required. Constants are effective in principle but not quantified sufficiently for a length-uniform impossibility result. No new bounded search range.

[Exact constituent checks](lengths/part30/verify.py) independently verify the first-order inverse-jet formula and 11,452 reciprocal-sum/edge-ratio identities; four elementary Lean lemmas are submitted to CI. Full analytic proof and effective compactness termination remain written mathematics. Part XXVIII's [CI run 49247270661](https://github.com/combinatah/erdos686-prym-arithmetic/actions/runs/49247270661) passed with 112 audits, 15 disclosed native dependencies and zero sorryAx, including the 910 finite quadratic jets. Part XXIX is preserved as a concurrent independent contribution. No full impossibility or priority claim.
