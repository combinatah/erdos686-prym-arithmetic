# Ratio four and five consecutive factors

**Follow-up.** The [saturation calculation](index/) sharpens the index bound below to equality, identifies a second generating set of index two, and gives three direct projection tests for the product equation.

[LaTeX source](Erdos686-Ratio4.tex) · [Compiled paper](Erdos686-Ratio4.pdf) · [Earlier 288-bit note in LaTeX](archive/Erdos686-288.tex)

The preprint by [Thomas Julsgaard](https://aixiv.online/abs/2612.03214) already excludes this case. This note uses his bound of 2^6138, rank, generator heights and period data as inputs. It derives a weighted Kummer height estimate, an index below 2^75 and a 128-bit reduction. No statement about all of Erdős #686 or the priority of these refinements is intended. The earlier note is an archival transcription. Its former certificate files are superseded here.

## Verification

Use Python 3.10 or later, with assertions enabled. Run these commands inside this directory.

```sh
python duplication.py
python audit.py
python sieve.py
python finite.py
```

These checks need only the standard library.

- **duplication.py** imports **height.py**, which checks all 660 coefficients of the four identities in quartics.json and the weighted inequalities. The duplication test computes 270 exact doubles by cubic interpolation. Modular evaluation ranks 34 and 130 certify the characteristic-zero interpolation argument on page 2. The classical Kummer embedding and degree of the duplication forms are mathematical inputs.
- **audit.py** checks the supplied 8-by-8 row matrix and change of basis in certificate.json using only integer arithmetic. It does not check the real integrals.
- **sieve.py** checks the 128-bit range with five residue tables. It visits 526 mediants and eliminates all 309 lower ones.
- **finite.py** is a separate check through 2^6138, with a 288-bit checkpoint. It requires only the original cutoff and the elementary argument on page 5. It is slower than the short sieve and should find 20,697 lower fractions and no square discriminant at the larger bound.

To regenerate the rounded matrix from interval integrals and compare it to certificate.json, install python-flint 0.9.0 and run the following command.

```sh
python tangent.py
```

This step uses Julsgaard's integration routines. Numerical enclosure checks alone cannot establish the geometric identification of periods or the global logarithm bound. Both remain external. To compile the paper, run `tectonic Erdos686-Ratio4.tex`.

## Data and attribution

The quartic coefficients in quartics.json are from the [ratio-four height verifier](https://github.com/T-Julsgaard/Erdos677/blob/a81ae3e2cba9c05200dad6be2e576f235a57fd03/src/verification/cusp_bounds/verify_677_ratio_four_height.gp). To obtain W, form the 165-by-175 matrix of products of each quartic with each quartic monomial. Solve against the four pure eighth powers over the rationals. Project away an integral kernel basis using an integral left inverse, clear denominators, then subtract integral kernel combinations close to the least-squares fit on rows 36 through 175. The checker uses just the final identities, so it does not depend on these choices.

The Python file in cusp_bounds and the two search_677 modules are unmodified MIT-licensed copies from [Julsgaard's verification directory](https://github.com/T-Julsgaard/Erdos677/tree/a81ae3e2cba9c05200dad6be2e576f235a57fd03/src/verification). See LICENSE-Julsgaard. The paper and upstream data are [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). This repository adds new coefficient witnesses, a second lattice, a separate search and exact interpolation checks. The work is AI-assisted and has not been independently peer reviewed.
