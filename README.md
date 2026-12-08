# A dimension-free bound for powers of the projective angle

**Daniel Duncan** · Independent Researcher · ORCID [0009-0007-4983-5980](https://orcid.org/0009-0007-4983-5980) · [Research website](https://danielduncanresearch.com/)

[![Zenodo DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.24961769.svg)](https://doi.org/10.5281/zenodo.24961769) · [CC BY 4.0](LICENSE)

**Keywords** · Fejes Tóth conjecture, projective space, acute angles, energy maximization, tight frames, orthonormal frames, projective geometry, Cayley plane, octonionic projective plane, Riesz energy, potential theory, discrete geometry

[Paper (PDF)](projective-angle-powers.pdf) · [LaTeX source](projective-angle-powers.tex) · [Verification files](anc/README.txt)

## Abstract

For λ ≥ 1.590, the only measures maximizing the mean λ-th power of the projective angle are uniform measures on orthonormal frames. This holds on real, complex and quaternionic projective spaces of projective dimension at least two, and on the Cayley plane. In projective dimension two, 1.320 suffices. The proof uses a third point to control the contribution of short angles in terms of how far the second moment is from a scalar. The resulting inequalities in one angle are checked by interval arithmetic.

## Main results

**Theorem 1.** Uniform orthonormal frame measures are the only maximizers for λ ≥ 1.590 on real, complex and quaternionic projective spaces of projective dimension at least two and on the Cayley plane. The table gives lower verified sufficient exponents in eleven dimensions, including 1.320 in dimension two.

**Proposition 1.** For 0 < λ < 1, every Borel probability measure maximizing the λ-th power of distance on a nonempty compact metric space without isolated points is atomless.

| Projective dimension d | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 50 | 100 |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| Sufficient λ | 1.320 | 1.327 | 1.333 | 1.339 | 1.345 | 1.350 | 1.355 | 1.359 | 1.363 | 1.464 | 1.516 |

## Reproducing the verification

The release checks ran with Python 3.14.2 and assertions enabled.

~~~sh
python -m pip install sympy==1.14.0 numpy==2.5.5 python-flint==0.9.0
cd anc
python angle_identity.py
python angle_bounds.py
~~~

The recorded run reports 3,676 intervals for the uniform exponent 1.590, then checks the eleven listed dimensions. The separate symbolic script certifies the square-root three-point boundary polynomial.

## Building the paper

Run pdfLaTeX twice from the repository root. The release build used TeX Live 2025.

~~~sh
pdflatex -no-shell-escape -halt-on-error projective-angle-powers.tex
pdflatex -no-shell-escape -halt-on-error projective-angle-powers.tex
~~~

## Repository contents

| File | Contents |
| --- | --- |
| [projective-angle-powers.pdf](projective-angle-powers.pdf) · [projective-angle-powers.tex](projective-angle-powers.tex) | Deposited manuscript and complete LaTeX source |
| [anc/README.txt](anc/README.txt) | Verification commands and coverage |
| [angle_identity.py](anc/angle_identity.py) | Exact polynomial signs in the three-point inequality. |
| [angle_bounds.py](anc/angle_bounds.py) | Interval checks for the uniform exponent and eleven fixed-dimensional bounds. |

## Citation

Cite the [Zenodo version of the manuscript](https://doi.org/10.5281/zenodo.24961769).

~~~bibtex
@misc{duncan_2026_24961769,
  author       = {Duncan, Daniel},
  title        = {A dimension-free bound for powers of the
                   projective angle
                  },
  month        = dec,
  year         = 2026,
  publisher    = {Zenodo},
  doi          = {10.5281/zenodo.24961769},
  url          = {https://doi.org/10.5281/zenodo.24961769},
}
~~~

## Related work by the author

[Geodesic Riesz and logarithmic energies on compact symmetric spaces](https://github.com/Vexpatrix/geodesic-energies)
