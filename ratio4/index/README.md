# Exact saturation of the genus-two subgroup

[LaTeX](Saturation.tex) · [PDF](Saturation.pdf) · [Prerequisite quartic certificates](../)

The five enlarged generators of Julsgaard span a saturated rank-five subgroup. Combined with his rank upper bound, they form a basis of the full rational Mordell–Weil group. The alternative five classes relative to (4, −300) listed on page 1 have index two. Halving the first one corrects the basis. The height argument also classifies the 19 Jacobian classes of base-two canonical Kummer height at most two.

## Ratio-four impossibility

[Directional bound (LaTeX)](GlobalBound.tex) · [PDF](GlobalBound.pdf) · [Verifier](global_bound.py) · [Integer row](directional.txt)

The follow-up derives log(y) < 2^5120 from Vogler’s Theorem 1.6 with eight separate parameters and uses one projection to obtain y < 2^2156. It reuses the two smaller projections and the direct check. Julsgaard already excluded the equation. His rank, height, growth and period inputs remain dependencies.

## Run from the parent ratio4 directory

Use Python 3.10 or later with assertions enabled, a C++17 compiler that supports signed 128-bit integers, and PARI/GP 2.17.4. The last two commands need python-flint 0.9.0.

```sh
python duplication.py
python index/check.py
gp -fq -s 512M index/rank.gp < /dev/null
python index/projection.py
python index/global_bound.py
```

- **duplication.py** checks the quartics used by all subsequent height calculations. The printed 2^75 bound belongs to the earlier companion note.
- **index/check.py** runs local.py, witnesses.gp and box.cpp. The local trees should have 175687, 1444 and 4031 nodes. The box has 537 primitive tuples up to sign. The four filters leave 56, 22, 15 and 10, including the origin. The verification uses integer and rational arithmetic. The rank upper bound is unnecessary for saturation in the rational span and for the small-height count.
- **index/rank.gp** replays the ratio-four rank certificate from Julsgaard. The descent argument in his section 5 supplies the interpretation of this computation.
- **index/projection.py** checks the three integer rows of section 5 and the range below 32. The large row is stored as two signed decimal integers in large.txt. The optional flag `--small` skips that row and assumes the intermediate bound y < 2^3556. To find the large row, the first five normalized logarithms were truncated at 9900 binary places. LLL was applied to the two coordinate rows with an identity block appended, together with five diagonal rows of scale 2^9900. Only the resulting inequalities matter for verification. The smaller rows were found by weighting the value and the vanishing differential separately. The proof still uses the global logarithm estimate and the period relation of Julsgaard.

- **index/global_bound.py** checks the alternative calculation in GlobalBound.tex. It runs independently of large.txt and requires the same interval routines as projection.py.

## Dependencies and attribution

Read the [companion note](../Erdos686-Ratio4.pdf) for the Kummer embedding and the four weighted polynomial identities. The local argument at 139 and 349 uses Müller and Stoll, *Canonical Heights on Genus Two Jacobians*, proposition 9.1, in the [August 2016 version](https://www.mathe2.uni-bayreuth.de/stoll/papers/g2heights-revision2.pdf).

The files witnesses.gp and rank.gp adapt MIT-licensed code from [Thomas Julsgaard](https://github.com/T-Julsgaard/Erdos677/tree/a81ae3e2cba9c05200dad6be2e576f235a57fd03/src/verification). See [license](../LICENSE-Julsgaard). The change of basis U is from his height verifier. The new certificate builds on that basis and the existing period routines. This AI-assisted work has not undergone independent peer review. No claim of priority is made.
