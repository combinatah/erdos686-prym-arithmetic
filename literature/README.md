# Literature dependency register

The target is the fixed ratio 4, arbitrary disjoint block length k >= 2. Distinguish source claims, imported lemmas, independent checks and new proof drafts. Do not claim priority or use an abstract as a verified theorem.

| Source | Status as of 2026-12-12 | Application |
| --- | --- | --- |
| Yi Yu, [Superpolynomial gap bounds](https://doi.org/10.5281/zenodo.24803097), 2026-12-03 | Complete [TeX source](https://zenodo.org/records/24803097/files/ext_erdosproblems_686_four_sc_ext1.tex?download=1) accessed; no human peer review or Lean proof. | Prime-factor count, explicit derivative recurrence, Vaughan Type I/II and separating-prime argument. The [growing-order refinement](Growing-Order-Gap.tex) is a new proof draft derived from this argument, awaiting independent review. |
| Yi Yu, [quadratic gap](https://aixiv.online/abs/2612.01012) and [superquadratic gap](https://aixiv.online/abs/2612.01336) | Abstracts indexed; not independently audited here. | Earlier versions; compare constants and possible effective thresholds. |
| Yi Yu, [square quotients at lengths 4, 6, 8](https://aixiv.online/abs/2612.02121) | Indexed claims only in this review. | Prime-power restrictions; compare our even-length polynomial argument. |
| T. Julsgaard, [block lengths five and six](https://aixiv.online/abs/2612.03214) | Used in repository ratio4 notes; rank, period relation, and initial height estimate remain external inputs. | Independent audit of those dependencies; no priority claim for length five. |
| N. Saradha and T. N. Shorey, [On the ratio of two blocks of consecutive integers](https://doi.org/10.1007/BF02880956), 1990 | Bibliographic record and abstract located, theorem hypotheses not yet checked. | Highest-priority classical paper to retrieve; determine if its finiteness results cover equal-length, fixed square ratios or imply useful uniform restrictions. |
| F. Beukers, T. N. Shorey and R. Tijdeman, [Irreducibility of polynomials and arithmetic progressions with equal products of terms](https://doi.org/10.1515/9783110285581.11), 1999 | Bibliographic record located, not imported. | Compare polynomial decompositions and exceptional pairs. |
| M. A. Bennett, [Products of consecutive integers](https://doi.org/10.1112/S0024609304003480), 2004 | Abstract inspected, not imported. | Binomial Thue equations and modular methods; first establish an applicable reduction. |
| L. Hajdu and A. Papp, [Polynomial values of products of terms from an arithmetic progression](https://doi.org/10.1007/s00605-020-01422-7), 2020 | Introduction and bibliography inspected; not imported. A correction exists. | Related perfect-power methods; verify both the hypotheses and correction before applying. |
| [Problem 686](https://www.erdosproblems.com/686), [aiXiv index](https://aixiv.online/problems/erdos-686), [formal statements](https://google-deepmind.github.io/formal-conjectures/src/FormalConjectures/ErdosProblems/%C2%AB686%C2%BB/) | Discovery and status references, not proof certificates. | Track direct results and check exact problem domains. |

## Workflow

1. Retrieve the full text, pin version and theorem/lemma numbers; record any unavailable source.
2. Restate hypotheses and conclusions using P_k(n), d=m-n. Identify assumptions about disjointness, fixed parameters, constants and effectivity.
3. Verify the proof or use an established theorem with its hypotheses explicitly checked. Test boundary cases and counterexamples to proposed transfers.
4. Record the precise improvement, dependencies, proof and any computation separately from source results. Mark review status.
5. Compare lower and upper bounds on the same parameter in the same domain. In particular a growing superpolynomial lower bound does not yet contradict exp(O(k log k)).

The immediate analytical target is reciprocal prime sums with much larger frequency ranges, or a stronger upper bound for even lengths. Neither is established by the current refinement. For odd lengths, a separate structural reduction is still needed.

## Stronger published input (12 December 2026)

[Vinogradov–Korobov gap note](Vinogradov-Korobov-Gap.tex): for every fixed integer ratio N >= 2 and 0 < epsilon < 1/2, sufficiently large disjoint block lengths require d > exp((log k)^(3/2-epsilon)). This is a deduction from Matomäki, Radziwiłł, Shao, Tao and Teräväinen, [Quart. J. Math. 73 (2022), 1137–1177](https://doi.org/10.1093/qmath/haac006), specifically [arXiv:2106.03335v1, Proposition 1.12(i)](https://arxiv.org/abs/2106.03335v1), with the second phase coefficient zero. The source statement and its hypotheses were inspected; the note proves the preliminary gap and Fourier transfer. This supersedes the growing-order draft, which is retained for provenance. No independent review or formal verification of our deduction yet; no explicit threshold or priority claim.

Saradha–Shorey (1990): Springer full text is subscription-only and the alternate academy URL was inaccessible. The zbMATH review reproduced at [MaRDI](https://portal.mardi4nfdi.de/wiki/Item:Q752740) indicates that a general effective bound depends on greatest prime factors of starting indices; this does not directly give the uniform bound we need. Do not apply without obtaining full hypotheses.

The new analytic range still falls short of the even-length upper bound exp(O(k log k)). The source paper itself discusses the limitation of the reciprocal-prime method (arXiv v1, footnote 2). A CRT example in our note shows that simply dropping the height condition in the separating-prime assertion is false.

## External research audit (13 December 2026)

[External GitHub and literature register](External-GitHub-2026-12-13.md): inspected recent reductions, proofs and open hypotheses, checked merge status, and recorded how the paper results transfer to Part IX. Future research passes should check both papers and active formal-proof repositories.
