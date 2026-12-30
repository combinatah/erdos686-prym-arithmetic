# Part LXXI. At most one disjoint quotient-four pair at length nine

[Research draft (PDF)](Erdos686-Nonic.pdf) · [LaTeX source](Erdos686-Nonic.tex) · [Audit results](audit.txt) · [Checksums](SHA256SUMS)

29 December 2026. AI-assisted research draft for Elijah Jasper. The proofs await independent review and have not been formalized.

## Result and limits

Take positive disjoint blocks starting at $n+1$ and $m+1$, with $m\ge n+9$. Write $y=n+5$ and $x=m+5$ for the centres. For $P(T)=\prod_{i=-4}^4(T-i)$ the draft proposes that $P(x)=4P(y)$ has **at most one** such pair over all heights. The finite calculation excludes every pair with $y\le 2^{16\,777\,216}$. A single larger pair remains possible. Erdős problem 686 remains open.

Theorem 2 shows that one hypothetical solution would give explicit bounds on rational approximations to $4^{1/9}$ beyond denominators depending on $y$. Section 7 proves a sharp restriction on reusing one point through several rational functions, including all 81 projections from grid points.

## Proof dependencies

The denominator bound uses [Habegger, Theorem 1](https://arxiv.org/abs/1608.04206). The initial range uses the analytic bounds in [Part LXIV, Sections 2–3](../part64/Quadratic-Recovery.tex) and the interval software bundled in [Part LXX](../part70/verify686.py). The length-seven uniqueness claim plays no role in the length-nine proof. The paper gives the analytic and geometric arguments. The programs check the finite parts.

## Reproducing the calculations

Run the commands from this directory in a checkout of the project. Keep assertions enabled. The recorded runs used Python 3.12.16, NumPy 2.3.5, Node.js 24.24.0, GCC 14.2.0 and GMP 6.3.0 on x86-64 Linux.

### Checksums and arithmetic audit

```sh
sha256sum -c SHA256SUMS
python3 audit.py
```

The audit checks the transcript endpoints, the change of variable $V=2y$, the inequalities on each interval and selected constants. The following commands regenerate the numerical witnesses and ranks.

### Initial height range

```sh
bash run-prefix.sh > fresh-prefix.txt
diff -u prefix.txt fresh-prefix.txt
```

The script extracts the [previous source bundle](../part70/verify686.py) into a temporary directory and changes the odd endpoint of the upper generator to 1,048,577. The lower and upper checkers replay five and seventeen closed intervals in $V=2y$, respectively. The first three lines in the log are startup checks of the older bundle at seven. They have no bearing on the length-nine result.

### Twenty-one large height intervals

Use Bash, a static GMP 6.x library with 64-bit limbs and a matching private half-gcd ABI for the generator. A full run can take several minutes. The separate verifier uses only public GMP calls.

```sh
set -eo pipefail
gcc -O3 -std=c11 windows9.c "$(gcc -print-file-name=libgmp.a)" -o windows9
gcc -O3 -std=c11 recheck.c "$(gcc -print-file-name=libgmp.a)" -o recheck
./windows9 --emit 2> fresh-windows.txt | ./recheck > fresh-powers.txt
diff -u windows9.txt fresh-windows.txt
diff -u ninth-powers.txt fresh-powers.txt
```

The generator checks a root interval, a determinant and approximation bounds. In `--emit` mode it also streams the band parameters and raw GMP numerator and denominator to the second process. That process recomputes coprimality and checks $|a^9-4b^9|<b^8 2^{256-m_0}$ by full integer powers. The short text logs contain diagnostics only. Other GMP versions may propose different valid fractions. Running `./windows9 --quick` alone tests only a short prefix.

### The 37 interpolation intervals

```sh
python3 contacts.py 397 > fresh397.txt
python3 contacts.py 1657 > fresh1657.txt
diff -u contacts397.txt fresh397.txt
diff -u contacts1657.txt fresh1657.txt
g++ -O3 -std=c++17 cross.cpp -o cross
./cross < fresh397.txt > fresh-cross.txt
diff -u cross.txt fresh-cross.txt
```

The Python code computes the first three unaugmented ranks over the rationals with integer row operations, then checks all rank increases over a split prime. For the other 34 systems the augmented matrices have full row rank. The C++ implementation uses the interval parameters from the first log, a different recursion in the power basis modulo 1009, a different column order and a separate elimination algorithm. Either successful split-prime calculation together with the rational ranks suffices. The extra runs test implementation consistency.

### Typesetting

Run pdfLaTeX twice on `Erdos686-Nonic.tex` with the Latin Modern, AMS, mathtools, geometry, booktabs, xcolor, fancyhdr and hyperref packages installed.
