# HPC work plan (proposed, not completed)

Use the current repository, not the earlier eight-page manuscript. The latter reports older length bounds and an earlier state of the length-five rank work. No proposed calculation here is a certified new result.

## Replay first

Use a pinned checkout and record its commit, software versions, scheduler job IDs, resource usage and complete stdout/stderr. Do not disable assertions.

From the root:

```sh
node verify.js
python3 prym-endomorphisms/verify.py
python3 length7/verify.py
(cd lengths && bash run.sh > replay.txt && diff counts.txt replay.txt)
(cd lengths && g++ -O3 -std=c++17 offsets.cpp -lgmpxx -lgmp -o offsets && ./offsets > offsets_replay.txt && diff offsets.txt offsets_replay.txt && python3 check_offsets.py)
(cd lengths/exact-lift && python3 verify.py 2000)
(cd lengths/structure && gp -q check_thue.gp)
```

The last PARI command is particularly useful: its independent replay was outstanding at the previous review. The original length-three exclusion is already known; credit the prior Lean proof. For the genus-two rank and saturation replays, follow [ratio4/index/README.md](../ratio4/index/README.md), including the exact version requirements. The rank certificate adapts Julsgaard's work, and the full length-five reduction retains external analytic inputs.

## Parallel length campaign

First aim at even lengths through 2048 and odd squarefree-parts restrictions through 2047, then consider 4096/4095. These are targets, not established extensions. The existing search.cpp partitions by k modulo stride. Every partition must ingest the full root table and update modular tables at *every* k, including skipped lengths. Compile once and run one partition per CPU task. Use shared read-only root data and distinct per-partition output files; retain exit statuses. The existing command interface is:

```sh
./check_hpc PART STRIDE < roots_hpc.txt > part_PART.txt
```

Here check_hpc and roots_hpc.txt refer to proposed extended versions, not files shipped in the repository. Parameterizing the current 1024 cutoff in roots.py and search.cpp is only a starting point. Audit the proof of the finite-height bound, fixed-point root enclosures, the 24-bit coefficient-window estimate, integer widths, and the explicit bound on multiples. Check the original range agrees exactly with counts.txt. Validate that every requested length has exactly one complete row and all partitions exit successfully. A failed assertion is a blocker, not a license to weaken the check.

For offsets.cpp, audit the coefficient-degree and separation conditions in SquareClasses.tex and verify the corresponding bounded search too. Extending a loop limit does not by itself prove an all-height exclusion. Preserve original certificates unchanged.

## Arithmetic geometry

1. Independently reproduce the genus-two rank-five upper bound using an unconditional descent in Magma or PARI. If the computation uses GRH or other conjectures, label this explicitly. See the rank certificate and dependencies in ratio4/index.
2. For length seven, start from the [geometry and count formulas](../length7/Geometry.tex). Compute extension-field counts at good primes through degree six for the quotient and degree nine for the Prym. Use frequency tables rather than enumerating all coordinate pairs. Work at one prime first; the degree-nine field can be very large even at the smallest good prime (11^9). Develop and benchmark a memory-conscious exact algorithm before committing resources. Derive reciprocal Frobenius polynomials by Newton identities, check Weil bounds, and independently cross-check smaller fields. Investigate endomorphisms, isogeny factors and applicable descents; no rank conclusion from a few traces.
3. For the length-five four-dimensional Prym, investigate a certified descent or other valid rank-upper-bound method. A bound <=3 would give the rank inequality for a possible Prym-based Chabauty approach, but is not itself a point classification. No generic genus-two routine should be assumed to apply.

Do not prioritize larger length-five finite searches over resolving mathematical dependencies or additional lengths. Obtain authorization to use the cluster, confirm available CPU-hours, RAM, scheduler limits and Magma licensing, and preserve all intermediate certificates.
