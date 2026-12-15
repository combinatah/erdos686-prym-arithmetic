# Arithmetic of a Prym variety associated with Erdős problem 686

This repository records reproducible arithmetic calculations for the smooth projective plane curve defined by \(P(x)=4P(y)\), with \(P(t)=t(t^2-1)(t^2-4)\).

## Current status of quotient four

**Part LVII.** [Full dual quartic obstruction](lengths/part57/Full-Dual-Obstruction.tex) treats the entire eight-dimensional witness body for the direct inequality. For k≥1024, N≥k^14 and U≤N^(3/2), all augmented integer witnesses span dimension at most five; for ln N>C*(ln(2k))^3 and ln(U/N)≤ln N/[C*(ln(2k))^2] with an effective absolute C*, their span has dimension at most four. The proof uses small five-row minors and a leading-column rank lemma followed by fixed-degree Matveev separation. In these thinner windows every solution satisfies at least five independent quartic-or-lower equations; their only possible common curves are lines through the origin. A degree-at-most-four rational slope gcd yields at most four possible slopes, with at most one actual centre per slope. The witness span is effectively constructible by exact fixed-dimensional integer programming, but no implementation benchmark or uniform emptiness proof is claimed. [Exact checks](lengths/part57/check.mjs): 14,373 constituent arithmetic and linear algebra checks passed. No new individual exclusion, full impossibility proof, or Lean verification of the analytic deductions is claimed.

**Part LVI.** [Effective exceptional windows and odd-length height cap](lengths/part56/Effective-Exceptions.tex) imports the December 2026 machine-checked effective Subspace and Roth statements. It proves existence of a direct quartic certificate for either parity, k≥1024, U≤N^(3/2), once ln N>k^7·2^((128k)^104), without assuming a solution. All exceptional power windows are now effectively enumerable for each fixed k; the candidate list has O(log k log log k) entries over all heights. For odd k≥3 every genuine solution has ln Y<2^(A_k+4), A_k=2^64 k^6(floor(log₂(k²))+2)^5. These bounds are enormous, and no new individual length or unrestricted ratio-four impossibility is claimed. [Constituent checks](lengths/part56/check.mjs): 17,315 exact integer checks passed; the analytic deductions are not Lean-formalized here.

**Part LV.** [Exact certificate decision and saturated windows](lengths/part55/Certificate-Decision.tex) reduces existence of any direct Part LIV quartic certificate to rational integer programming in nine variables. On certified all-vector failure, the Part LIV bounded candidate list remains available. Four independent short rows are guaranteed for exponent 4/3 and N ≥ k^9; inconsistent rounded constants yield a certificate by Smith normal form without a lattice-index loss. The list has at most three entries for N ≥ k^(21/10), and at most one beyond C k^21 (effective constant not evaluated). The exceptional-window count from Part XLIII extends to the direct quartic test. This is a theoretical, unrefereed manuscript using prior analytic inputs; the new solver and proof have not been executed or formalized. No new exclusions or uniform impossibility are claimed.

**Part LIV.** [Quartic windows and explicit candidate lists](lengths/part54/Quartic-Windows.tex) constructs \(O(\log k)\) candidate pairs covering all heights at each even \(k\ge1024\). [Exact certificates](lengths/part54/check.mjs) exclude \(k=4102,4104\) at all heights and \(k=4103\) through doubled earlier centre \(2^{131072}\). These are individual lengths.

**Length five is excluded by an external result.** In [Thomas Julsgaard's preprint](https://aixiv.online/pdf/2612.03214), Proposition 7.5 and Table 6 imply \(y<2^{6138}\) for every \(P(x)=4P(y)\) with \(x>y\ge3\). Proposition 3.2(a) gives an empty list through \(2^{23479}\). The argument requires no equality of least common multiples. The [Kummer note](ratio4/Erdos686-Ratio4.tex) already recorded this. The later references to a remaining length-five point in Parts XLIII and XLIV describe a limitation of those methods. We rely on the preprint's upper bound as an external input.

**The general problem remains open in this project.** [Part XLV](lengths/part45/Height-Separation.tex) excludes ratio four at length seven for \(0\le n\le2^{134217728}\), \(m\ge n+7\), directly for the product equation. [Part XLVI](lengths/part46/Grid-Variance.tex) bounds the mean-square deviation of all cross-block log gcds for every length and height. [Part XLVII](lengths/part47/Newton-Moments.tex) removes a logarithmic loss at large heights. Its error is too large to imply nonexistence in the even-length Runge range.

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


### Part XXXI: quantitative contact and polynomial fragmentation height

[Part XXXI](lengths/part31/Quantitative-Contact-Fragmentation.tex) proves an explicit cubic zero estimate (order <40D^3) for all nonresonant implicit limiting branches, using a Wronskian on the normalization of an auxiliary algebraic curve of degree <=D. For the resolved cotangent family, multiplying by the denominator to degree D gives a constant-coefficient exponential polynomial, with order <=(D+1)^2-1. Introducing beta in [3,4] as a real variable and applying Jeronimo--Perrucci--Tsigaridas's published polynomial minimum theorem to the rational Gram determinant yields a conservative effective threshold k>=exp(exp(C(D+1)^120)) for the same cubic cutoff on every actual grid branch. Quantitative analytic disk bounds control the perturbations, including the transverse blow-up. Lagrange inversion and Cauchy estimates control integer contact polynomial logarithmic norms by O(k(D+1)^4), and coprime resultant separation by O(k(D+1)^5). Together they prove that for every integer t>=2, k>=exp(exp(C t^120)) and log(n)>=C k t^15 force all common divisors <n^(1/(2t)) and every exact prime power of each original factor <n^(1/t). In particular every factor has more than t distinct prime divisors. The absolute effective constant is not numerically optimized; the length threshold remains extremely large. The immediate energy bound is not an improvement over Part VIII. No new bounded solution search or impossibility theorem.

[Finite constituent checker](lengths/part31/verify.py) passed independently: 22 exact rational-parameter full-rank matrices, 2359 differential-operator/degree-budget checks. Two elementary Lean lemmas are submitted to CI; the written analytic and arithmetic-geometric proof is not fully Lean-formalized. [Part XXX CI run 49248442079](https://github.com/combinatah/erdos686-prym-arithmetic/actions/runs/49248442079) passed all finite checks, 122 axiom audits, 15 disclosed native evaluator dependencies and no sorryAx. Part XXIX's independent contribution is retained. The constant-energy bound and an unavoidable contradiction from the exact grid quotients remain outstanding.


### Part XXXII: modular short-block contact and exact contact quotients

[Part XXXII](lengths/part32/Modular-Short-Block-Contact.tex) reduces local grid branches modulo primes p with p^2>k, scaling each coordinate by p and retaining only factors in its index residue class. For degree D, primes between k/(4(D+1)) and k/(2(D+1)) give short blocks of length <=4(D+1). Unequal residue-class sizes reduce to a polynomial graph after another scaling; equal sizes yield a short ratio equation with a scalar given by partial factorial products. At scalars +/-4 a leading-form norm argument excludes any rational factor of degree <=D; Bezout gives the contact bound and an explicit integer jet minor certifies rank modulo sufficiently large p. Thus contact order <=4D(D+1) holds with singly exponential length threshold exp(O(D^5 log(2D))) on both symmetric diagonals, all cells when an eligible p divides k, and outside a finite determinant-exception set in each row/column otherwise. Partial-factorial fibers have size O(p^(2/3)) by the exact gap-polynomial collision argument, bounding the exceptional set by 4 H M J p^(2/3) per row/column (H=4(D+1), M=binomial(D+2,2), J=HD+1).

The arithmetic consequence is log k>=C t^5 log(2t), log n>=C k t^10 => all certified gcds <n^(1/(2t)), both gap prime powers <n^(1/t), and every gap has at least t distinct primes. In the even-length Runge-scale window the gap fragmentation grows at least as (log k)^(1/10), rather than the iterated log of Part XXXI. At eligible prime-divisible lengths all factor prime powers satisfy the same bound, and every individual factor needs >t primes. At arbitrary lengths the exceptional set has O(t^5 k^(2/3)) cells per row/column; this is not an all-cell theorem with the improved threshold.

The exact column-contact quotient extends Part XXIX to one-dimensional contact: uniform order r on the full grid forces P congruent to F_k(Y)^r Q modulo the defining equation, with degree Q<=degree P-kr. Column minima can be stripped integrally, and row minima with a factor 4 per extracted row factor. Thus the uniform contact baseline alone pays exactly its degree cost; weighted residual constraints require a new argument. The result does not rule out every simultaneous interpolation approach. No global energy bound or impossibility is claimed.

[Finite checks](lengths/part32/verify.py) independently passed 560 short-block rank checks, 462 scaled local products, 1606 matching checks, 11016 partial-factorial fibers and 15 monic quotient checks. Four elementary Lean algebraic constituents submitted to CI, not the entire proof. [Part XXXI CI run 49250303707](https://github.com/combinatah/erdos686-prym-arithmetic/actions/runs/49250303707) completed successfully with 124 axiom audits, 15 disclosed native evaluator dependencies and no sorryAx. No search range expanded. The overlap of exception sets for different primes is a new concrete research target; independence is not assumed.


### Part XXXIII: elimination of modular exceptions and quadratic interpolation budget

[Part XXXIII](lengths/part33/All-Grid-Modular-Contact.tex) resolves Part XXXII's exceptional-set issue without an independence assumption. For short lengths b, the critical-value resultant has simple nonzero roots and nonzero sum of squares (even lengths pass to the centered square-variable polynomial, whose critical set is disjoint from its negative). These survive for p>exp(O(H^3 log H)) at b<=H+1. Bezout at ordinary nodes classifies the only low-degree components of short scalar-ratio curves as symmetry lines; for even lengths other components have degree at least (b-2)/4 by the finite squaring map. A failure is possible only on a cell within p of the corresponding symmetric diagonal and with derivative ratio c congruent to +/-1. Choose primes k/H<p<k/A, A=16(D+1), H=O(A log A). Far cells use a small-range prime; near cells use a prime in (k/(2A),k/A) avoiding a bounded binomial-ratio numerator. Exact resonance c=+/-1 is handled after orientation by the p-adic transverse graph U=V+pW, W=(H_j-H_i)V S(V)/S'(V) modulo p, where S is the short consecutive-block polynomial. A harmonic numerator bound and the same prime-product argument ensure nonzero coefficient, and S' is coprime to V S. This gives all-cell contact order O(D^2 log(2D)) at log k>=C D^3 log^4(2D), no exceptional cells or special length factorization.

Pigeonhole interpolation with at most half the available monomial count improves logarithmic coefficient norm to O(k(D+1)^2). Using the asymmetric resultant of degrees O(t) and O(t^2 log t) yields all-cell gcd bound <n^(1/(2t)) and every factor prime power <n^(1/t) at log k>=C t^3 log^4(2t), log n>=C k t^5 log^2(2t). Thus every factor has >t distinct primes, growing at least as (log k)^(1/5)/(log log k)^(2/5) in the Runge-scale height window. This still does not contradict the global energy or prime-count restrictions. No bounded search extension, new abc/Vojta input, or full impossibility claim.

[Exact constituent verifier](lengths/part33/verify.py) replayed independently: 10 critical polynomial certificates, 10660 harmonic/binomial identities, 1255 transverse congruences, 187 denominator coprimality checks, 98 interpolation budgets. Four elementary Lean lemmas submitted to CI; complete geometric and arithmetic proof not Lean-formalized. [Part XXXII CI run 49252631105](https://github.com/combinatah/erdos686-prym-arithmetic/actions/runs/49252631105) passed all finite checks and 128 axiom audits, 15 disclosed native dependencies, zero sorryAx. The original public problem remains open.


### Part XXXIV: fifth polarization class, local norm comparison and rank six

[Part XXXIV](ratio4/prym-descent/Polarization-Rank-Six.tex) proves an additional independent rational polarization class using the quotient's infinity difference. Both infinities lift rationally to (1,0) and (2,0) on X. The sextic's transitive Galois action and a five-cycle exclude an invariant odd subset modulo complement, proving its infinity difference is not twice a rational class. The earlier four independent norm characters vanish on this class. Consequently the independent lower bounds are now rank A>=6 and rank J>=11, and six explicit Prym divisor classes are independent. A local Tate duality comparison shows the polarization Selmer condition equals the genus-two doubling condition whenever the norm J(K)->B(K) is onto. At the three small bad primes this follows from the complete local-image certificate in the externally attributed rank.gp and explicit lifts of all its witnesses: two Hensel lifts at 2, grid points at 3, and the infinity difference for the possible fake-descent kernel. Good primes and 139,349 use connected smooth norm models. The written argument explains why the external fake candidate computation bounds the true 2-Selmer dimension by five (Brauer local-global comparison and the parity sequence). Using that certificate gives Sel^phi dimension exactly five, rank A=6, rank J=11 and Sha(A)[phi]=0; six Prym and eleven full Jacobian classes generate finite odd-index subgroups, without odd saturation. The independent lower bound does not rely on the external number-field computation. [Exact finite checks](ratio4/prym-descent/verify_polarization.py); the independent [PARI/GP replay run 49264385644](https://github.com/combinatah/erdos686-prym-arithmetic/actions/runs/49264385644) passed, including the local lift tests and the class-group and complete local-image computation (PARI/GP 2.19.1, release hash checked). This closes both isogeny descents. As a further consequence, Sha(A)[2]=Sha(A^vee)[2]=Sha(B)[2]=Sha(J)[2]=0, and the full true 2-Selmer dimensions of A and J are 6 and 11. The norm on J is onto globally and at every completion; the exact norm cohomology sequence transfers vanishing to J. No conjectural finiteness or odd saturation is required. Full cohomological arguments remain written proofs. Part XXXIII finite checks passed but its Lean build had a parser error on line 1988; spacing repaired and re-submitted here. No new length exclusion or global energy bound. The length-seven lower-bound and finite exclusion claims in the pinned external Julsgaard manuscript are identified for later audit.


### Part XXXV: polynomial contact threshold, cubic height and Runge-tail scale

[Part XXXV](lengths/part35/Polynomial-Contact-Runge.tex) sharpens Part XXXIII by avoiding the prime divisors of the product of critical-value certificates, rather than requiring the auxiliary prime to exceed each certificate. Its log size is O(H^4 log H), so the same two prime windows and near-resonance argument work at k>=C(D+1)^5 log^6(2D), with unchanged O(D^2 log D) all-cell contact order. Tracking the actual degree d of the first irreducible vanishing factor and the bound e*d<=D1 for its removed exponent reduces the second interpolation degree to O(t log t). The resulting height threshold is L>=C k t^3 log^2(2t), not O(k t^5 log^2(2t)). Thus in the Runge-scale window the required minimum factor fragmentation is Omega((log k)^(1/3)/(log log k)^(2/3)). This does not improve the O(sqrt(k)) normalized energy bound. A separate Runge calculation proves that the first positive Laurent coefficient for k=2 mod 4 is at least 2^(k/2-2) sqrt((k-2)!)/pi, of genuine logarithmic scale (1/2) k log k. A better estimate of this coefficient alone cannot justify the claimed 1/4 cap in this congruence class; further arithmetic is required. No new search range or impossibility claim.

[Independent dyadic certificate](ratio4/prym-descent/Independent-Dyadic-Norm.tex) corroborates the now-completed Part XXXIV local norm result without relying on its GP image routine: a fixed integral basis, 63 half-basis maximality checks, 4096 residue squares and 24 nonsquare tests prove independence of two grid norm classes over Q_2. The parallel rank-six work and independent successful GP replay are preserved; this is a separate cross-check, not a new rank claim. [Checker](ratio4/prym-descent/verify_dyadic_independent.py). New [degree/Runge checks](lengths/part35/verify.py) and two elementary Lean declarations submitted to CI. Literature updated for the December abc independent verification, the limits of Tao's anti-sieve, and the recent unequal-length equal-radical Pell preprint. The unrestricted problem, constant-energy target, odd saturation and external larger range audit remain unresolved.


### Part XXXVI: conditional small-arrangement Vojta reduction

[Part XXXVI](lengths/part36/Rectangular-Vojta-Target.tex) gives an exact bridge from the transport energy to a uniform truncated-height target. For independently uniform s-subsets I,J of the k indices and normalized rough weights z, the rectangle mass W has mean (s/k)^2 sum z and variance <=(s/k)^2 E_0+5(s/k)^3 k. Part VIII's E_0=O(sqrt k) implies W tends to 4 for almost all pairs at s=ceil(2 sqrt k) in the Runge window. With trivial E_0<=k, s=ceil(k^(3/5)) gives W>=s^2/(2k) for almost all pairs at every growing logarithmic height L/log k->infinity, including the existing VK gap regime. Blow up the two infinity pencils of the selected 2s lines and include their strict transforms, infinity, and both exceptional curves. The exact log canonical height at [m:n:1] with the specified pencil presentations is (s-1)(log m+log n), while the truncated count saves at least L W from the sum of selected factor logarithms. Thus the height-count discrepancy is >= L W-log m-log n-2sk/n. A uniform Vojta inequality with epsilon=1/2, C<=L and nonexceptionality on a fixed positive fraction of these subarrangements would imply global exclusion for sufficiently large lengths at s=k^(3/5), or exclusion of the Runge window at s=2 sqrt k. This is a conditional criterion only: the available effective Vojta statement allows data-dependent constants and exceptional loci, and neither required uniformity nor avoidance has been proved. [Exact variance constituent checks](lengths/part36/verify.py). No new search range or impossibility claim.

### Part XXXVII: energy-free square-root rectangles and fixed-direction radical saturation

[Part XXXVII](lengths/part37/Square-Root-Rectangles.tex) proves an unconditional lower-tail estimate for the matching rectangle mass. Normalize the rough transport matrix to a substochastic matrix with mass defect \(D=o(k)\); complete it to a doubly stochastic matrix. Birkhoff--von Neumann decomposition, Jensen's inequality and the hypergeometric Laplace transform give
\[
\Pr(W<s^2/(4k))\le \exp(-s^2/(8k))+4D/k.
\]
Thus \(s=\lceil C\sqrt{k}\rceil\) suffices in the full growing-height regime for any prescribed positive fraction of good subarrangements, with \(C\) depending on that fraction and the hypothesized uniform Vojta error coefficient. This removes Part XXXVI's separate energy hypothesis for the square-root scale and improves its general-height \(k^{3/5}\) scale. The uniform truncated-height bound and exceptional-set avoidance remain unproved. Two abstract matrices show that the square-root scale is optimal given only the mass and row/column bounds and that a fixed \(C\) cannot in general make the failure probability vanish. [Exact constituent checker](lengths/part37/verify.py) passed 644 matrix/subset tests independently in Python; this is not a formal proof or new solution search.

Using the classical fixed-polynomial radical inequality from abc (explicitly retained as an external input), the same note proves that repeated rough prime powers carry \(o(kL)\) matching mass, via fixed-size consecutive chunks. The [projection addendum](lengths/part37/Projection-Radical-Saturation.tex) strengthens this: for any fixed finite set of nonzero integer directions \((a,b)\), the rough matching primes with \(p^2\mid a(m+i)+b(n+j)\) carry only \(o(kL)\) mass. The second-order matching congruence then excludes positive mass on tangent directions \(bF_k'(-i)+4aF_k'(-j)\equiv0\pmod p\) from any fixed finite family. This gives a new precise target: force a positive fraction of matching mass into a bounded family of directions. No such covering lemma is claimed. No uniform/effective constant in the fixed polynomial degree is assumed; the abc input is cited, not locally formalized. No new Lean acceptance, exclusion range, or impossibility theorem.

### Part XXXVIII: simultaneous weighted interpolation and mixed-tensor Chabauty target

[Part XXXVIII](lengths/part38/Simultaneous-Interpolation.tex) uses fractional-knapsack rounding to force an entire family of short polynomials to vanish at a high-energy solution, not merely a single auxiliary polynomial. For \(k\ge600\), \(L\ge30000\log(2k)\), the thresholds are \(E/L^2\ge15/2\) at \(4\mid k\) and \(E/L^2\ge39/10\) at \(k\equiv2\pmod4\), with degrees \(\lceil k/3\rceil\) and \(\lceil3k/4\rceil\) respectively. At least \(\lfloor\binom{d+2}{2}/100\rfloor\) independent short integer Taylor polynomials then vanish at the solution. The proposed finite-field covering criterion is explicit: after certified saturation, reductions of the simultaneous base locus on the original curve must force \(F_k(n)\equiv0\) at primes with product exceeding the proved Runge height cap to the \(k\)-th power. Existence of these certificates uniformly in \(k\) is not established; the per-length pattern space can be enormous. A smaller-support unconditional reduction improves the earlier all-support interpolation. Exact rational cost and rounding checks passed (190 feasible test cases); no Lean replay or new search range.

[Mixed-tensor depth-two companion](ratio4/prym-descent/Depth-Two-Selmer-Criterion.tex) retains the full abelianization \(V_A\oplus V_{J(C)}\) and uses the central quotient \(V_A\otimes V_{J(C)}\oplus\mathbb Q_7(1)\). Given the rank-eleven result of Part XXXIV, the refined global Selmer dimension is at most \(19+h\) and local dimension is \(31\), where \(h=\dim H^1_f(\mathbb Q,\operatorname{Hom}(V_A,V_{J(C)}))\). Thus \(h\le11\) would certify finiteness of a depth-two locus at 7. A residual Fontaine--Laffaille upper-bound test is specified but not computed. The full depth-two alternative requires dual central Selmer dimension at most 25. Neither result computes the finite locus or proves a new length-five exclusion. No global impossibility or constant-energy bound is asserted.

### Part XXXIX: Runge fixed divisors and integer-valued Newton interpolation

[Part XXXIX](lengths/part39/Fixed-Divisors-Newton.tex) explicitly integrates the accessible indexed March forum discussion (vilc, Sothanaphan and the square-root expansion approach) and the December preprint index (Yu and Julsgaard). The full forum page was blocked; no independent audit of all outside claims is asserted.

For \(k=2h\), the minimal coefficient denominator of the centered Runge polynomial \(P_h\) is exactly \(D_h=1\) for even \(h\), and \(2^{2a-s_2(a)}\) for odd \(h\), where \(a=\lfloor h/2\rfloor\). Its normalized fixed divisor \(g_h\) on odd arguments is computed by only \(h+1\) evaluations. The proved improved cap for \(Y\ge2k\) is \(Y^\nu<2^{h+1}D_h k^{\nu-1}\sqrt{(k-1)!}/g_h\). For even \(h\), \(v_2(g_h)\ge h/2+s_2(h/2)\), strengthened to \(3h/2\) when \(8\mid h\). For odd primes not dividing \(h\), the fixed-divisor valuation is at most \(v_p(\lfloor(h-\nu)/2\rfloor!)\), by finite differences and a square-remainder degree obstruction. These bounds do not establish the reported quarter-scale cap in the \(k\equiv2\bmod4\) case.

The integer-valued Newton basis gives at least \(\lfloor M/20\rfloor\) independent simple-support auxiliary polynomials of degree \(r\le\lceil4ck/3\rceil\), \(c=1/4\) or \(1/2\) according to the even length class, with coefficient bounds \(2^{63k}k^{r-i-j}\). This improves the leading-form height and archimedean budget to exponential coefficients and \(rL+O(k)\). A pigeonhole construction explains why a universal slope-separation claim based only on degree and coefficient size is false. The unrestricted-prime saturation/covering criterion in Part XXXVIII is equivalent to excluding the integer points of the zero-dimensional base locus; resultants suffice to decide each fixed array but do not provide a uniform structural proof. This is an explicit limitation of the previous proposal, not a new exclusion.

[Exact verifier](lengths/part39/verify.py) independently passed 128 half-length denominator/fixed-divisor tests and 177,075 Newton coefficient checks, plus finite-difference identities. No new solution-search range, Lean acceptance, mixed-tensor Selmer computation, constant-energy bound, or impossibility theorem is claimed.

### Part XL: supercritical energy, sub-half-degree interpolation and local Runge barrier

[Part XL](lengths/part40/Supercritical-Energy.tex) strengthens Part V's necessary normalized transport energy lower bound to
\[
 E/L^2\ge (2/c)\bigl(1+\log\log k/(2\log k)-O(1/\log k)\bigr),
\]
where \(c=1/4\) for \(4\mid k\) and \(c=1/2\) for \(k\equiv2\bmod4\). This follows from Rosser's published \(p_j>j\log j\) inequality, the proved Part IX cap, and the small-prime deletion estimate, treating the low-height regime separately without a Vinogradov--Korobov gap assumption. Thus upper bounds at the critical constants 8 and 4, not necessarily strictly below them, would suffice for asymptotic even-length exclusion. No such upper bound is proved.

Writing \(\eta=\log\log k/\log k\), the high-height construction uses degree \(d=\lfloor ck(1-\eta/8)\rfloor<k/2\), gives at least \(\lfloor\eta\binom{d+2}{2}/16\rfloor\) independent integer Newton-interpolation polynomials vanishing at a hypothetical solution, and bounds coefficients by \(2^{\lceil64k/\eta\rceil+3k}k^{r-i-j}\) for actual degree \(r\le d\). The low-height construction uses degree \(\lfloor ck/2\rfloor\) and exponential normalized coefficient height. In both even congruence classes the leading forms now have degree strictly below the degree of \(2^{1/h}\), \(h=k/2\), so cannot vanish at the slope. The quantitative separation problem remains: the norm bound is still too weak and simultaneous vanishing does not by itself exclude an integer base point.

The exact local Runge barrier shows that at every prime the minimum valuation of the normalized discrepancy \(2G_h(Y)-G_h(X)\) on the local curve is precisely \(v_p(g_h)\), even away from the grid points. Arbitrarily large disjoint integer pairs satisfying any prescribed finite collection of congruence precisions can realize these minimal valuations simultaneously; they need not satisfy the integer equation itself. Thus local solvability alone cannot supply a universal extra prime-power divisor. This does not rule out global discrepancy or prescribed-small-discrepancy arguments.

[Exact verifier](lengths/part40/verify.py) independently passed 576 high-height budget tests, 8 low-height budget tests, 776 energy comparisons, and 64 grid fixed-divisor checks. The written proof is not Lean-formalized. No new length exclusion, mixed-tensor Selmer calculation, or impossibility claim.

### Part XLI: simultaneous-dimension barrier and projected Newton lattices

[Part XLI](lengths/part41/Projected-Newton-Lattices.tex) proves that Part XL's dimension, degree and small leading-form conclusions alone cannot separate hypothetical solutions from arbitrary near-slope nonsolutions: the same grid constraints and coefficient budgets admit the same number of short independent polynomials even after imposing vanishing at \(o(k/\log k)\) arbitrary integer pairs of Runge-scale height. Abstract distinct-prime matching models with asymptotic normalized energy 11 or 5 satisfy the numerical row/column/diagonal capacities and selected-support mass while obeying those simultaneous interpolation conclusions. The primes in these models are not asserted to divide the corresponding block terms.

Using the exact matching congruences instead, for any selected grid set \(S\) and its Newton evaluation row space, let \(\pi_S\) project orthogonally off that row space and \(\Gamma_S=\pi_S(\mathbb Z^M)\). Writing \(a(m,n)\) for the Newton evaluation vector, \(R_S=\prod_S r_{ij}\), \(W_S=\log R_S\), and \(C_d=\sqrt M\,4^d/d!\), we prove
\[
\pi_Sa(m,n)/R_S\in\Gamma_S,\qquad
\|\pi_Sa(m,n)/R_S\|\le C_d\exp(dL-W_S).
\]
The primitive Pluecker wedge \(\omega_S\wedge a(m,n)\) is divisible coordinatewise by \(R_S\). The span of projected lattice vectors of norm at most \(\delta<1\) has dimension at most \(\log\|\omega_S\|/\log(1/\delta)\); Part XL's high-height regime makes this \(O(k/\log\log k)\), with bounded integer lifts. For an independent set \(I\), at least one single deletion satisfies
\[
\lambda_1(\Gamma_{I\setminus\{i\}})\le C_d e^{dL-W_I+w_i}.
\]
Consequently sufficiently heavy independent sets with uniform deletion-lattice separation would exclude solutions without separate base-locus classification. More general intersections of enlarged row spaces also give an exact finite certificate. Heavy independent sets are not guaranteed by Part XL, and neither the uniform shortest-vector bound nor the enlarged-space intersection obstruction has been proved. No constant-energy upper bound, new numerical exclusion or impossibility result is claimed.

[Exact verifier](lengths/part41/verify.py) passed 36 planted-congruence lattice cases, 2,776 primitive wedge coordinate divisibilities, 132 deletions, 72 projection identities, 32 dimension budgets, and 7 capacity models in a local Python/SymPy run. The planted congruences are not solutions of the global equation; no Lean formalization is claimed.

### Part XLII. Four-point spacing, a line at infinity and two all-height exclusions

[The LaTeX proof](lengths/part42/Four-Point-Gap.tex) excludes ratio four at **\(k=4098\) and \(k=4100\)** for every earlier start, using an analytic upper-range test and a computer-assisted finite argument. These are two individual lengths. The previously reported intervening sweep remains unaudited here.

For \(k\ge7\), four solutions at a fixed length with ordered doubled earlier centres \(1024k\le Y_1<Y_2<Y_3<Y_4\) would satisfy
\[
Y_4>128Y_1^2Y_2/k^{7/2}.
\]
A divided-difference calculation keeps the four-row determinant nonzero. Together with Part IX this gives at most \((\log k)/\log\rho+O(1)\) representations per even length, where \(\rho>1\) solves \(\rho^3=\rho+2\). A single isolated point is unaffected.

For even \(k=2h\ge1024\), let \(C\) be \(2^h\) times the first positive Laurent coefficient of the Part IX error. Above \(Y\ge16k\lceil C^{1/3}\rceil\), of logarithmic size \((k/6)\log k+O(k)\), every solution maps to one computable integer line and there can be at most two. At \(k\equiv2\bmod4\), the range \(Y\ge16k\sqrt C\) has at most one explicitly recoverable candidate. The proof gives a distance-to-integers test, congruence and divisor restrictions, and a necessary normalized energy of at least \(12(1+\log\log k/(2\log k)-O(1/\log k))\) below the line-test threshold along growing lengths. Uniform exclusion of the upper range, an energy upper bound of 12, and an unrestricted impossibility theorem remain open.

[Verification sources](lengths/part42/) and [local outputs](lengths/part42/checks.txt) include two different lower-range checks sharing a certified root bracket, and exact upper-range distances of at least 0.450870 and 0.473260 respectively against a required distance below 1/16. [Twelve supporting lemmas](lengths/part42/Gap.lean) passed locally with Lean and mathlib v4.36.0 using only standard foundational axioms, separately from the older project toolchain. The full analytic argument and executable certificates have not been formalized or independently refereed. The manuscript distinguishes the determinant method of Bombieri–Pila (via Bloom–Lichtman), Yu's square-quotient work, and Julsgaard's separate LCM problem from the deductions here.

### Part XLIII. Quadratic certificates, exceptional intervals and two-point spacing

[The LaTeX manuscript](lengths/part43/Quadratic-Separation.tex) addresses an isolated solution at either parity. Put \(\lambda=4^{1/k}\), \(C=(k^2-1)(\lambda-\lambda^{-1})/6\), and \(Y=2n+k+1\). One integer polynomial \(P(t)=at^2+bt+c\) excludes the entire interval \(2k\le N\le Y\le U\) if
\[
\operatorname{dist}(C P'(\lambda),\mathbb Z)>U^2|P(\lambda)|+50k^3\max(|a|,|b|)/N^2.
\]
For every fixed \(1<\beta<2\), at most \(O_\beta(\log(2k)\log\log(3k))\) intervals \([N_j,N_{j+1}]\), with \(N_j=k^{2\beta^j}\) and \(j\ge0\), can lack a certificate. This uses lattice duality, Part VII's Matveev estimate and the interval theorem of Evertse and Ferretti. The resulting all-height bound on the number of representations covers odd lengths too. Part XLII retains the stronger even-length count. Independently, two representations at any one \(k\ge5\) satisfy
\[
Y_2\gg Y_1^{3/2}/k^{7/2}\qquad(Y_2>Y_1).
\]

At **length five** ten triples and the existing [initial range](lengths/exact-lift/Exact-Lift.tex) exclude \(0\le n\le10^{1\,000\,000}\). With Part XXII this forces \(\gcd(m+3,n+3)>10^{127248}\) and a primitive triple satisfying \(c/\operatorname{rad}(abc)^{21/20}>10^{49032}\) for any remaining solution. The method of this section leaves exceptional intervals. Julsgaard's Proposition 7.5 independently places all length-five solutions inside the excluded range. See the correction in Part XLV.

Run [verify_five.py](lengths/part43/verify_five.py) without flags for all ten intervals. The two tests share the triples and the fifth-root bracket. [verify_chord.py](lengths/part43/verify_chord.py) checks the gap identity by rational interpolation. Both use standard Python. [Eleven Lean lemmas](lengths/part43/Quadratics.lean) cover selected algebra and inequalities in a local Lean and mathlib 4.36.0 environment, separately from the older project toolchain. See [local results](lengths/part43/checks.txt). The full proof is unrefereed and only partly formalized.

### Part XLIV, corrected. Recovering the length-five candidate

**Correction to 86869ab.** The estimate on \(b\) lost a factor of \(q\). The earlier exclusion of all nonzero homogeneous dual vectors and the guarantee of three short rows are withdrawn. This does not affect Part XLIII.

[Revised proof](lengths/part44/Isolation.tex). For any specified integer \(N\ge10^{1\,000\,000}\), put \(Q=\lfloor N^{1.1271}\rfloor\). Every solution with ordinary earlier centre \(N\le y\le N^{1.291}\) has \(x/y=a/b\) for **any** Dirichlet approximation \(1\le b\le Q,\ |b4^{1/5}-a|\le1/Q\). The resulting quadratic in the squared gcd leaves at most one candidate. In the shorter lattice interval a long basis row determines the slope by the smaller root of a quadratic. It need not exclude the interval. This method alone does not locate the last possible interval. See Part XLV for the external length-five exclusion. [Nine supporting identities and inequalities](lengths/part44/Isolation.lean) were checked separately in Lean and mathlib 4.36.0. The full proof remains unrefereed and only partly formalized.

### Part XLV. Shifted denominators at length seven

[Manuscript](lengths/part45/Height-Separation.tex) · [Small heights](lengths/part45/prefix.py) · [Large heights](lengths/part45/windows.c) · [Lean lemmas](lengths/part45/HeightWindows.lean) · [Local output](lengths/part45/checks.txt)

Let \(U=(n+4)^2-4\), \(V=(m+4)^2-4\), \(p/q=V/U\) in lowest terms. Applying [Habegger's Theorem 1](https://arxiv.org/abs/1608.04206) to a polynomial of partial degrees \(7,5\) bounds the denominator of [Julsgaard's shifted ratio](https://aixiv.online/pdf/2612.03214). The test applies to the product equation alone. The preprint's Theorem 10.4 concerns equal least common multiples. Twenty exact integer tests, eleven quadratic intervals and 4,071 small pairs rule out \(U\le2^{268435458}\). The local run used GMP 6.3.0. The candidate generator requires compatible private GMP half-gcd symbols. See the manuscript for reproduction.

Every remaining length-seven solution must have \(\gcd(U,V)>U^{707/2500}\). With \(\Delta=16q^7-p^7\), the primitive reduction of \((p^7,\Delta,16q^7)\) satisfies \(c/\operatorname{rad}(abc)^{9/8}>2^{2348791}\). A single Dirichlet approximation determines the only possible candidate for \(N\le U\le N^{1.788}\) above \(N=2^{268435456}\). The manuscript gives explicit formulas at all odd lengths and a stronger shifted-square exponent when \(k^2-12a^2=1\). Its separate upper bound importing effective abc is far larger than the verified range. Twelve Lean lemmas passed locally with mathlib 4.36.0. The full proof and the large-integer runs remain outside Lean.

### Part XLVI. Mean-square deviation of the full gcd grid

[Manuscript](lengths/part46/Grid-Variance.tex) · [Exact constituent tests](lengths/part46/check_contact.py) · [Lean lemmas](lengths/part46/GridVariance.lean) · [Local output](lengths/part46/checks.txt)

For any disjoint ratio-four solution put \(L=\log_2(n+k)\), \(g_{ij}=\gcd(m+i,n+j)\). We obtain
\[
\sum_{i,j=1}^k(\log_2 g_{ij}-L/k)^2\le2400 k^2 L\log_2(2k),\qquad
\sum_{i,j=1}^k(\log_2 g_{ij})^2\le L^2+2400 k^2 L\log_2(2k).
\]
Vanishing along the curve controls large gcds. For small gcds, a divided difference gives rational functions whose values have denominators dividing a power of one specified cell gcd. A field norm controls nonvanishing. At lower heights ordinary interpolation and fractional rounding suffice for the stated constants. The normalized full energy tends to one when \(L/(k^2\log(2k))\to\infty\). The error does not give the required constant at \(L=O(k\log k)\).

The local tests checked 649 cells, 6,083 branch evaluations and 1,620 evaluations on deliberately overlapping pairs. Eight supporting lemmas passed locally in Lean and mathlib 4.36.0. The manuscripts are unrefereed and only partly formalized.

### Part XLVII. Newton products and the first surviving moment

[LaTeX proof](lengths/part47/Newton-Moments.tex) · [Exact checks](lengths/part47/check.py) · [Lean lemmas](lengths/part47/Layer.lean) · [Local output](lengths/part47/checks.txt)

With \(L=\log_2(n+k)\), \(g_{ij}=\gcd(m+i,n+j)\) and \(x=k^2/L\), the full-grid estimate of Part XLVI improves to
\[
\sum_{i,j=1}^k (\log_2 g_{ij}-L/k)^2\ll k^2 L\log_2(2+x),\qquad
\sum_{i,j=1}^k(\log_2 g_{ij})^2\le L^2+O(k^2 L\log_2(2+x)).
\]
When \(L\ge100000k^2\), either error is at most \(300000 k^2L\). Thus the normalized full energy tends to one already for \(L/k^2\to\infty\). The large-height proof uses Part IX to dispose of even lengths. At \(L\asymp k\log k\), Part VIII still gives the stronger upper bound.

The proof scales local coordinates by the lcm of \(1,\ldots,k\), uses products of binomial polynomials of order at most \(k\), and expresses cancellation at infinity as polynomial moment conditions. The two directions of the factorial conversion use divisibility related to [Farhi's binomial lcm identity](https://arxiv.org/abs/0906.2295). The first surviving moment gives an integer polynomial of degree below \(k\) after a common scaling. Its algebraic norm still costs a factor of order \(k\) in the logarithm. The error is too large to exclude an isolated solution in the even-length Runge range.

Run `python3 -B lengths/part47/check.py` from the project root. It imports the Part XLVI test helper. Eight supporting lemmas passed with Lean and mathlib 4.36.0. The written argument remains unrefereed and only partly formalized.

### Part XLVIII. A test for the factor of k in norm separation

[Manuscript](lengths/part48/Grid-Separation.tex) · [Exact tests](lengths/part48/check.py) · [Lean lemmas](lengths/part48/Pivot.lean) · [Local output](lengths/part48/checks.txt)

For fixed positive slack and degree proportional to \(k\) below the degree of \(4^{1/k}\), even prescribed simple grid equations admit a large independent family with simultaneous factorial-normalized values below \(2^{-kd}\) on every homogeneous layer in the slope direction. This rules out a uniform \(2^{-o(k^2)}\) lower bound for all the short leading forms in that family.

Prescribing the top monomial instead gives a sufficient exclusion test using rational interpolation with no field norm. For even lengths and \(L=\log_2(n+k)\) with \(L/k\to\infty\), take the full support of primes above \(k\). Either the matrix through degree \(\lfloor4k/5\rfloor\) fails to have full row rank, or for all but \(O(k/\log k)\) degrees through \(\lfloor9k/10\rfloor\) above that threshold, the least Euclidean norm real lift has 1-norm at least \(2^{L-d-2}/d\) or the integer kernel has 1-norm covering radius at least \(2^{kL/12}\). The proof budgets denominators across the whole interval by lattice indices. The rank and metric obstructions remain unresolved. This is a necessary condition, with no new length exclusion.

The checks use synthetic grids. Four constituent Lean lemmas passed locally with mathlib 4.36.0. The proof is unrefereed and only partially formalized.

### Part XLIX. A covering radius or a curve through the solution

[Manuscript](lengths/part49/Circuits.tex) · [Exact tests](lengths/part49/check.py) · [Lean lemmas](lengths/part49/Circuit.lean) · [Local output](lengths/part49/checks.txt)

For even lengths tending to infinity with \(L=\log_2(n+k)\) and \(L/k\to\infty\), put \(\eta=\log\log k/\log k\) and \(d=\lfloor(1-\eta/8)k\rfloor\). Use the binomial evaluation matrix in degree at most \(d\) on the cells occupied by primes above \(k\). No row rank hypothesis is needed. If evaluation at the solution is outside the row span, the integer kernel has 1-norm covering radius at least \(2^{\eta kL/16}\).

If evaluation is in the span, a minimal dependence forces an absolutely irreducible curve of degree \(g<k/2\) through the solution and more than \(gk/2\) occupied cells. Its primitive leading form has nonzero absolute value at most \(2^{-L+o(L)}\) at \((4^{1/k},1)\). The degree lower bound \(g\gg k/(\log k)^\kappa\) uses [Binyamini, Cluckers and Novikov](https://arxiv.org/abs/2302.04209).

Both alternatives remain open. This is a necessary condition with no new excluded length. The unrefereed proof is accompanied by 30 synthetic circuit tests and seven constituent Lean lemmas.

### Part L. A lattice witness and simultaneous local tests

[Manuscript](lengths/part50/Midpoint.tex) · [Lean proof](lengths/part50/Midpoint.lean) · [Exact controls](lengths/part50/check.py) · [Local output](lengths/part50/checks.txt)

When the evaluation row \(p\) lies outside the grid row span, scaling a real kernel vector to evaluation \(R/2\) witnesses covering radius at least \(R/(2\operatorname{dist}_\infty(p,\operatorname{row}A))\). This sharpens the metric step in Part XLIX.

In either branch, restrict auxiliary polynomials vanishing at the hypothetical solution to the local graph at each grid cell. After removing each series' initial power, let its first two coefficients be \(a_H,b_H\) with denominators cleared away from primes above \(k\). The cell label \(r\) satisfies \(r^2\mid a_H b_J-b_H a_J\) for every pair. Form the gcd of these determinants and all \(a_H^2\) at each cell. The lcm over cells must be divisible by \(R^2\). A sufficiently small positive lcm would exclude a solution. No uniform upper bound or new length exclusion is claimed.

Lean 4.36.0 checked 13 theorems, including the matrix obstruction and the gcd/lcm contradiction from supplied congruences and bounds. The implicit series construction and derivation of the bounds remain written arguments. The 5,139 exact local controls use varying ratios with known points. They are not a search for ratio-four solutions.

### Part LI. Double contact and a short list from the occupied grid

[LaTeX manuscript](lengths/part51/Residual.tex) · [Lean lemmas](lengths/part51/Growth.lean) · [Exact controls](lengths/part51/check.py) · [Local output](lengths/part51/checks.txt)

For all sufficiently large \(k\), fix a set \(S\) of at most \(k^2/3\) grid cells. From \(k,S\) alone the manuscript constructs a nonzero rational polynomial of degree \(O(k/\log k)\) containing every possible earlier start of exact support \(S\) at any height. The support bound holds eventually for even lengths by Part IX. This gives a list per support. It does not reduce the previous upper bound on the number of actual solutions per even length.

We impose order two along the curve at each cell and use sections of degree \(\lfloor7k/4\rfloor\). The factorials in the binomial basis let the small-value argument use the normalized height \(\log_2((n+k)/k)\). [Stacks, Lemma 53.22.1](https://stacks.math.columbia.edu/tag/0E3A) gives independent conditions at additional points, so the codimension lost by using short vectors bounds the number of remaining common zeros. A joint resultant projects them to the earlier start. Every genuine candidate must also survive the deletion of any \(\lfloor k/96\rfloor\) or fewer occupied cells.

The all-height construction can require very large enumeration. An LLL variant is given for \(\log_2(n+k)\ge128k\). No proof of uniform emptiness or new length exclusion is claimed. The paper is unrefereed. Lean checks constituent results, and the finite controls test the matrices, congruences and projection on synthetic configurations.

### Part LII. Polynomial tests from two prescribed column intervals

[LaTeX manuscript](lengths/part52/Windows.tex) · [Lean lemmas](lengths/part52/Windows.lean) · [Exact controls](lengths/part52/check.py) · [Local output](lengths/part52/checks.txt)

For sufficiently large even lengths, Part LII constructs polynomials from \(k\) alone. The unknown occupied grid from Part LI is no longer an input. Every disjoint ratio-four solution forces the same earlier start \(n\) to be a root in at least one fifth of every interval of \(32\pi(k)\) columns. At \(L=\log_2(n+k)\ge200k\) every column must have the root. A gcd of one for the products in the first and last such intervals suffices for exclusion. The degree bound \(2^{O(k/\log k)}\) concerns the projections, with no comparable total runtime claim.

A second construction assigns unequal orders within each block. For each fixed \(0<\varepsilon<1\) it gives the interval test at both parities up to \(L\le(2-\varepsilon)k\log_2 k\) for sufficiently large \(k\). With slowly varying parameters, any sequence escaping the repeated-root test must eventually have odd lengths, \(L\ge(2-o(1))k\log_2 k\), and almost uniform normalized log labels on average. If in addition \(L/(k\log_2 k)\to c<4\), all but \(o(k^2)\) cells have exactly one shared prime above \(k\), to exponent one on both sides. These primes are distinct.

Part LIII below shows why the first family’s two interval gcd tests fail for almost all lengths. The question of excluding disjoint solutions remains open. The finite-field version retains the same pair of coordinates across columns. No additional length is excluded. Lean 4.36.0 checked 22 constituent lemmas. The full proof is unrefereed and only partially formalized. The local controls include deliberately overlapping blocks and do not certify the asymptotic threshold.

### Part LIII. Forced common factors and an integral projection

[LaTeX manuscript](lengths/part53/FalseFactors.tex) · [Lean norm argument](lengths/part53/Overlap.lean) · [Lean projection lemmas](lengths/part53/Projection.lean) · [Exact controls](lengths/part53/check.py) · [Local output](lengths/part53/checks.txt)

**The proposed uniform coprimality of the first Part LII family is false.** Apart from \(O(K^{4/5})\) integers \(k\in[K,2K)\), both the ordinary and derivative interval gcds contain \(G(Y)=3Y^2+(9-2k)Y+6-3k-k^2\) and \(G(-k-1-Y)\). The roots arise from overlapping blocks at gap two. They are forced by the singleton contact systems for every admissible choice of the short vectors. The large-sieve estimate is uniform in the column interval. These factors can also survive the simultaneous finite-field count when \(16k^2+9\) is a square modulo the test prime. The result concerns the first common-order construction.

The replacement keeps both coordinates together, removes the grid and two families of forbidden gaps, and separates the remaining points using \(T=X+Y^2+bY\). For sufficiently large even \(k\) the resulting primitive squarefree polynomial \(E_k\) has exactly four distinct monic integral linear factors per disjoint solution and no others. Hence a prime with \(\deg\gcd(\overline E_k,(T^p-T)^4)<4\) suffices for exclusion. Existence of such a prime uniformly remains open.

The proof is unrefereed. Lean 4.36.0 checked 22 constituent lemmas. Exact controls include 3,200 quadratic divisibility checks, 6,076 finite-field counts, false matches in separate projections, and a disjoint positive control with multiplier 495. No new length is excluded and the full asymptotic construction has not been executed.

### Part LIV. Constructing at most five integer candidates in a power interval

[LaTeX proof](lengths/part54/Quartic-Windows.tex) · [Verifier and candidate listing](lengths/part54/check.mjs) · [Exact run](lengths/part54/checks.txt) · [Lean audit](https://github.com/combinatah/erdos686-prym-arithmetic/actions/runs/49428000276)

**For either parity, \(k\ge1024\), \(N\ge k^2\), the interval \(N\le Y\le N^{4/3}\) can be reduced to at most five explicit pairs in bit complexity polynomial in \(\log N\)** before checking the original products. Here \(X=2m+k+1\) and \(Y=2n+k+1\). The exponent is \(3/2\) for \(k\ge4096\). With Part IX this constructs \(O(\log k)\) actual candidate positions covering every height at each even length. Part XLII already bounded the count of solutions. Part LIV constructs the list without the unknown prime matching.

The lattice has rank eight. A quartic is almost constant on the real branch, so its integer value is forced. An exact polynomial calculation in two parameters bounds a Taylor determinant uniformly. A rational inequality of degree at most 224 leaves at most 25 earlier centres. Applying Part XLII's determinant with a perturbation bound to approximate pairs leaves at most five. This avoids the algebraic norm separation step for constructing candidates. No uniform argument excludes all of them.

The direct distance inequalities give computer-assisted exclusions at **4102 and 4104 for all starts**, and at **4103 through \(Y=2^{131072}\)**. The two low intervals at each length use quartics. The upper intervals use Part XLIII. The three proofs require no scan of candidate pairs. The general list routine also has controls for an inconclusive distance test and a planted zero of an auxiliary equation.

Run `node lengths/part54/check.mjs` for all checks. Nine new arithmetic lemmas passed the Lean 4.19 build with only the standard foundational axioms. The analytic arguments, interpolation, lattice construction and certificate computations are outside Lean. This work is unrefereed and leaves the unrestricted problem open.


### Part LV. Exact certificate decision and saturated exceptional windows

[LaTeX manuscript](lengths/part55/Certificate-Decision.tex). An exact rational integer feasibility problem in nine variables decides whether **any** integer quartic coefficient vector passes the Part LIV distance inequality. The bit complexity is polynomial in log U by the effective fixed-degree Matveev estimate from Part VII; a simpler algebraic-norm implementation is polynomial in k and log U. The fixed dimension and strict-sign gap establish theoretical complexity, not a practical runtime benchmark. If no vector passes, the constructive five-pair fallback is still valid. The direct failures are confined to O(log k log log k) power windows by the Part XLIII interval argument, but their last index is not effectively located. A Smith normal form saturation criterion and four-row existence theorem constrain every exceptional high window. Stability of the Part XLIII two-point invariant improves the high-window candidate count to one for exponent 4/3 and N > C k^21 (C not numerically evaluated), or two for exponent 3/2 and N > C k^(35/3). The proof uses the previous analytic estimates and standard external theorems. No new solver, Lean build, finite exclusion, or full impossibility result is claimed.
