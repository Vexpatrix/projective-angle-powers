# A dimension-free bound for powers of the projective angle

**Daniel Duncan** · [ORCID 0009-0007-4983-5980](https://orcid.org/0009-0007-4983-5980) · [Research website](https://danielduncanresearch.com/papers/projective-angle-powers/)

[![Zenodo DOI for all versions](https://zenodo.org/badge/DOI/10.5281/zenodo.24961768.svg)](https://doi.org/10.5281/zenodo.24961768)
[![Lean 4.36.0](https://img.shields.io/badge/Lean-4.36.0-285179)](ProjectiveAngle/lean-toolchain)
[![Mathlib 4.36.0](https://img.shields.io/badge/Mathlib-4.36.0-385d45)](ProjectiveAngle/lakefile.toml)
[![CC BY 4.0](https://img.shields.io/badge/license-CC%20BY%204.0-555555)](LICENSE)

[Paper (PDF)](projective-angle-powers.pdf) · [LaTeX source](projective-angle-powers.tex) · [Lean formalization](ProjectiveAngle/) · [Verification scripts](anc/) · [Complete download](https://github.com/Vexpatrix/projective-angle-powers/releases/download/v2/projective-angle-powers-complete.zip)

**Version 2** · Revised 29 December 2026 · [Archived on Zenodo, 30 December 2026](https://doi.org/10.5281/zenodo.25775635)

## Abstract

Which probability measures maximize the mean power of the angle between two independent projective points? I prove that for every exponent at least 13/10 the maximizers are exactly the uniform measures on orthonormal frames. The bound holds on real, complex and quaternionic projective spaces of projective dimension at least two, and on the Cayley plane. I use the complement of the normalized angle power twice. Its potential bounds the contribution of a third point, and its use as a weight on pairs makes the same potential appear on both sides of an inequality. I verify the two resulting inequalities in one angle by analytic estimates and a finite rational calculation.

**Keywords** · Fejes Tóth conjecture, projective space, acute angles, energy maximization, tight frames, orthonormal frames, projective geometry, Cayley plane, octonionic projective plane, Riesz energy, potential theory, discrete geometry, Lean 4, formal verification

## Main results

**Theorem 1.** For λ ≥ 13/10, the uniform measures on orthonormal frames are exactly the maximizers on real, complex and quaternionic projective spaces of projective dimension d ≥ 2 and on the Cayley plane (d = 2). The maximum is 1 − 1/(d + 1).

Two independent draws from a uniform frame coincide with probability 1/(d + 1). Otherwise they meet at a right angle. The theorem shows that a maximizing distribution must have exactly these d + 1 atoms, with equal weights. The proof gives more weight to close pairs while preserving the distribution of each point.

**Proposition 1.** On a nonempty compact metric space without isolated points, every Borel probability measure maximizing the mean λ-th power of distance is atomless for 0 < λ < 1.

For 1 < λ < 13/10 the paper leaves open whether the uniform frame measures are exactly the maximizers. At λ = 1 it remains open whether they maximize at all.

## Lean formalization

The [Lean project](ProjectiveAngle/README.md) follows the revised manuscript. Start with the [definitions](ProjectiveAngle/ProjectiveAngle/Defs.lean), the [seven statements](ProjectiveAngle/ProjectiveAngle/Statements.lean) or the [section-by-section correspondence](ProjectiveAngle/CORRESPONDENCE.md). Each link in the right column opens the proof.

| Manuscript result | Lean declaration |
| --- | --- |
| Theorem 1 · Maximizers for λ ≥ 13/10 | [`theorem1_thm`](ProjectiveAngle/ProjectiveAngle/Theorem1/Main.lean#L71) |
| Energy of a uniform frame | [`frameEnergy_thm`](ProjectiveAngle/ProjectiveAngle/Theorem1/TextClaims.lean#L78) |
| Number of atoms of a maximizer | [`maximizerAtoms_thm`](ProjectiveAngle/ProjectiveAngle/Theorem1/Main.lean#L79) |
| Lemma 1 · Three-point estimates | [`lemma1_thm`](ProjectiveAngle/ProjectiveAngle/Lemma1.lean#L15) |
| Lemma 2 · Scalar comparisons | [`lemma2_thm`](ProjectiveAngle/ProjectiveAngle/Lemma2.lean#L108) |
| Proposition 1 · Atomlessness on compact metric spaces without isolated points | [`proposition1_thm`](ProjectiveAngle/ProjectiveAngle/Proposition1/Main.lean#L98) |
| Projective spaces below exponent one | [`belowOne_thm`](ProjectiveAngle/ProjectiveAngle/Proposition1/BelowOne.lean#L410) |

### Build and check

With elan installed, run these commands from the repository root.

```sh
cd ProjectiveAngle
lake exe cache get
lake build ProjectiveAngle --wfail
```

The project pins Lean and Mathlib to 4.36.0. The seven proofs depend only on `propext`, `Classical.choice` and `Quot.sound`. Lean checks the interval certificate in the kernel. The build requires no Python installation. The [project README](ProjectiveAngle/README.md) gives commands for inspecting the axioms.

## Computational verification

Section 4 treats the ends of the interval analytically. To reproduce the rational calculation on the middle interval and compare it with the Lean data, run this command from the repository root with Python 3.10 or later. Only the standard library is required.

```sh
python anc/angle_bounds.py --compare ProjectiveAngle/ProjectiveAngle/Interval/Data.lean
```

Expected output

```text
Both strict comparisons passed on 329 closed intervals in [1/100,99/100].
Lean certificate reproduced.
```

The [ancillary instructions](anc/README.txt) also describe the optional [numerical exploration](anc/explore.py) used to choose the constants. The proof uses the exact certificate independently of that search.

## Repository contents

| Path | Contents |
| --- | --- |
| [PDF](projective-angle-powers.pdf) and [TeX](projective-angle-powers.tex) | The eight-page manuscript and self-contained source. Compile twice with pdfLaTeX. |
| [anc/](anc/) | Python programs for Sections 3 and 4 and reproduction instructions |
| [ProjectiveAngle/](ProjectiveAngle/) | Lean sources, pinned dependencies, certificate and proof guide |
| [Version 2 downloads](https://github.com/Vexpatrix/projective-angle-powers/releases/tag/v2) | PDF, source archive, standalone Lean ZIP, complete package and SHA-256 checksums |

## Version history

| Version | Changes | Archive |
| --- | --- | --- |
| [v2](https://github.com/Vexpatrix/projective-angle-powers/releases/tag/v2) · 30 December 2026 | A single argument gives 13/10 in all four families. Expanded exposition and Lean formalization. | [Zenodo v2](https://doi.org/10.5281/zenodo.25775635) |
| [v1](https://github.com/Vexpatrix/projective-angle-powers/releases/tag/v1) · 8 December 2026 | Original sufficient bounds of 1.590 in every dimension and 1.320 in dimension two. | [Zenodo v1](https://doi.org/10.5281/zenodo.24961769) |

## Citation

Please cite [version 2](https://doi.org/10.5281/zenodo.25775635) for the 13/10 bound and its formalization. The [all-versions DOI](https://doi.org/10.5281/zenodo.24961768) follows the latest deposit.

```bibtex
@misc{duncan2026projectiveanglepowers,
  author    = {Duncan, Daniel},
  title     = {A dimension-free bound for powers of the projective angle},
  year      = {2026},
  month     = dec,
  publisher = {Zenodo},
  version   = {2},
  doi       = {10.5281/zenodo.25775635},
  url       = {https://doi.org/10.5281/zenodo.25775635}
}
```

## Related work by the author

[Geodesic Riesz and logarithmic energies on compact symmetric spaces](https://github.com/Vexpatrix/geodesic-energies)
