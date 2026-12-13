# Part IV intake — reported, not yet independently certified

Date: 12 December 2026.

Source: progress report supplied by Elijah Jasper in conversation. The Part IV PDF, LaTeX, implementation and full run logs have not been supplied or located. The figures below are attributed to that report, not to a computation replayed by this repository. No author/model attribution beyond the supplied report is assumed.

## Reported results

- All 2,047 even lengths from 4 through 4096 excluded at all heights; length 2 is elementary. The reported run used about 1.7 CPU-hours.
- All 511 odd lengths from 3 through 1023 searched without a solution through the reported center cutoff y <= 10^10000. The exact center convention must be checked against the code. This is a finite search, not an all-height exclusion.
- Reported runtime at k=1024: 0.2 seconds versus 104 seconds in the comparison implementation. Benchmarks have not been independently reproduced.
- Reported validation: 800/800 even and 600/600 odd planted solutions recovered; 50 random lattice-point-list comparisons; 514 height-bound comparisons; recovery of the known square-ratio example f_4(1679)=2378^2 f_4(32).
- Reported near-misses: 1628 observed versus 1690 expected; a roughly 14% deficit in k divisible by four. No significance claim is independently certified; the sampling model, multiple comparisons and correlations must be inspected.
- Reported square-ratio survey: even k<=120, t<=200, and even k<=10, t<=30000 for ratio t^2. The report proposes that no disjoint blocks of even length k>=6 have ratio an integer square. This is a conjecture, not a theorem; the survey limits and novelty remain to be verified.

## Independently established mathematics

[Band.tex](Band.tex) gives a proof of the discriminant-one quadratic-form identity and an explicit narrow necessary band in the doubled-center convention, using the existing elementary estimates of EvenLengths.tex. The proof does not use the missing Part IV implementation. This is not a certification of its particular band constants or algorithm.

## Certification checklist

1. Obtain the complete PDF/TeX, source, README, logs, version information and checksums. Record provenance. Compare the reported center/cutoff conventions and the range of k.
2. Audit the uniform band inequality, including exact constants and boundary inclusion, and its relation to the all-height Runge bound for even k.
3. Prove exhaustive coverage by the chosen adjacent convergents, coefficient ranges and quadratic-root intervals, including zero coefficients, repeated boundary points and unreduced pairs. Make every rejection exact or rigorously outward-rounded; all uncertain cases must use an exhaustive exact fallback.
4. Verify exact integral lifts and parity, disjointness and positivity, including nonprimitive centers. Check any common-factor limits are justified. Check the final integer product comparison.
5. Replay planted and randomized controls and compare complete candidate sets in manageable ranges against the existing exact verifier. Repeat the complete even sweep and the odd finite search, storing one completion record per length and rejecting incomplete or failed jobs. Independent reproduction is necessary before upgrading theorem bounds.
6. Only after certification, extend the HPC campaign to even k<=10000 with pinned source, per-length exit statuses and reproducible logs. The reported CPU-hour projection is not a validated benchmark.

## Repository status

The existing all-height even-length bound remains k<=1024. The existing independently documented length-five finite search remains n<=10^2000; the length-dependent odd search and squarefree-parts results in EvenLengths.tex and SquareClasses.tex are unchanged. The reported 4096 and 10^10000 ranges must not be used as established theorems in manuscripts or submissions yet.
