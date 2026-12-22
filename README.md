# Nine atoms are needed to violate the weighted Sendov conjecture

Shrish Premkrishna · [Paper](nine-threshold.pdf) · [LaTeX source](nine-threshold.tex)

For a probability measure on two to eight distinct points in the plane, every atom of least mass lies within the covering radius of a zero of the Cauchy transform. Equality forces equal masses on a regular polygon, including the antipodal pair. Nine points suffice for a violation.

## Check the files

Run all commands from this directory. The checksums cover the distribution except the checksum list itself.

~~~sh
sha256sum -c SHA256SUMS
~~~

## Exact arithmetic

The checks were tested with Python 3.12.3 and SymPy 1.12. The first two use only the standard library. Each command exits with an error on a failed check. Run without Python optimization so assertions execute.

~~~sh
python3 -I check_eight.py
python3 -I weighted_nine.py
python3 -m venv .venv
.venv/bin/python -m pip install sympy==1.12 mpmath==1.3.0
.venv/bin/python -I check_nine.py
.venv/bin/python -I check_eight_sturm.py
.venv/bin/python -I check_mean_mass.py
~~~

| File | What it checks |
| --- | --- |
| [check_eight.py](check_eight.py) | Theorem 1. Rational Bernstein coefficients and interval bisection verify the scalar inequalities in Sections 3–7, including all five separation bounds. |
| [check_eight_sturm.py](check_eight_sturm.py) | A separate derivation with symbolic integration and exact root counts. The analytic argument is in the paper. |
| [check_nine.py](check_nine.py) | Theorem 2. Reads the printed table, checks the masses and strict cover, expands the numerator over individual sites, verifies the kernel identity and computes the eight positive leading minors. |
| [weighted_nine.py](weighted_nine.py) | A separate integer check of the witness using conjugate factors and Schur recursion. Each step replaces the polynomial by its constant coefficient times itself minus its leading coefficient times its reversal, then removes a common factor. |
| [check_mean_mass.py](check_mean_mass.py) | Section 9. Exact signs for the mean-mass comparison through six points and rational inequalities for the eleven-point consequence of Tomov’s formula. |

The minimum squared slack in the cover test is 660797505285872 in integer units. The leading minors have 169, 336, 500, 662, 822, 979, 1133 and 1285 decimal digits.

## Lean verification

With [Elan](https://github.com/leanprover/elan) on the path, the [toolchain](lean-toolchain) selects Lean 4.37.0-rc2. The [Lake configuration](lakefile.toml) pins Mathlib to commit `0c200c9b54fe785fbaeea52be8f47c60245788bc`. The first build needs network access for the toolchain, dependencies and compiled Mathlib cache.

~~~sh
lake update
lake exe cache get
lake build
~~~

[Weighted.lean](Weighted.lean) proves the numerator identity for finite lists of atoms. [WeightedComplex.lean](WeightedComplex.lean) specializes it to the complex numbers. [WeightedNine.lean](WeightedNine.lean) verifies the explicit witness by Schur recursion, including a cover of radius at most 0.9999 about 0.97774 and strict distance greater than one for all off-support zeros. The integer check gives the strict cover bound. The final axiom report for `Weighted.Nine.counterexample` lists only `propext`, `Classical.choice` and `Quot.sound`.

With a prebuilt Mathlib checkout at the pinned revision, the following Bash commands also work offline. Set PACKAGES to the absolute path of the directory containing Mathlib and its sibling packages.

~~~bash
export LEAN_PATH=.
for lib in "$PACKAGES"/*/.lake/build/lib/lean; do
  LEAN_PATH="$LEAN_PATH:$lib"
done
for name in Weighted WeightedComplex WeightedNine; do
  lean -o "$name.olean" "$name.lean" || exit 1
done
~~~

## Rebuild the paper

Use pdfLaTeX with Latin Modern, AMS packages, geometry, booktabs, microtype and hyperref. The distributed PDF was built with pdfTeX 1.40.25. The fixed timestamp makes repeated builds with the same TeX installation comparable.

~~~sh
export TZ=UTC SOURCE_DATE_EPOCH=1797811200 FORCE_SOURCE_DATE=1
pdflatex -interaction=nonstopmode -halt-on-error nine-threshold.tex
pdflatex -interaction=nonstopmode -halt-on-error nine-threshold.tex
~~~

## Licenses

Copyright © 2026 Shrish Premkrishna.

- The paper, including [the PDF](nine-threshold.pdf) and [its LaTeX source](nine-threshold.tex), is licensed under [Creative Commons Attribution 4.0 International](LICENSE-CC-BY-4.0.txt). Please credit Shrish Premkrishna, link to [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/) and indicate any changes.
- The Lean proofs in `Weighted.lean`, `WeightedComplex.lean` and `WeightedNine.lean`, together with `lakefile.toml` and `lean-toolchain`, are licensed under the [MIT License](LICENSE-MIT.txt).

These grants apply only to the named files. They exclude the Python verification scripts. External dependencies retain their own licenses.
