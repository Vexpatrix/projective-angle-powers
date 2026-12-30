# ProjectiveAngle

Lean 4 formalization of Daniel Duncan, *A dimension-free bound for powers of the projective angle*, revision dated 29 December 2026. Version identifier `10.5281/zenodo.25775635`. All versions `10.5281/zenodo.24961768`.

For λ ≥ 13/10 the maximizers of the normalized angle energy are precisely the uniform frame measures on real, complex and quaternionic projective spaces of projective dimension at least two and on the Cayley plane. For 0 < λ < 1 every maximizer is atomless. The latter conclusion holds for a distance power on any nonempty compact metric space without isolated points.

## Build

Install Lean via elan. Run these commands from the directory containing this README. The toolchain and the Mathlib release are both pinned to 4.36.0. Use the supplied manifest. Initial dependency and cache retrieval require network access on a fresh installation.

```sh
lake exe cache get
lake build ProjectiveAngle --wfail
```

The first command retrieves Mathlib build products. With matching local dependencies in place only the second command is needed. For a memory-constrained machine set `LEAN_NUM_THREADS=2` in the environment before building. The project has no additional library dependency beyond Mathlib and its dependencies. It needs neither a numerical package nor an external certificate generator.

## Read and check

* [Definitions](ProjectiveAngle/Defs.lean) and [weights](ProjectiveAngle/Defs/Weights.lean) give the input language. [Statements](ProjectiveAngle/Statements.lean) imports only this layer. Its seven assertions follow the order of the manuscript.
* [Correspondence](CORRESPONDENCE.md) maps manuscript sections, equations, conventions, proof steps and certificate checks to declarations. The trace pairing of two Hermitian matrices always means the **real part** of the trace of their product, including when a proof comment abbreviates the pairing as tr.
* [Cayley-plane orthogonality](ProjectiveAngle/Theorem1/OctInst.lean) gives `oct_overlap_eq_zero_iff` for two arbitrary points in §2. The equivalence uses the disjoint blocks and preservation of the Jordan square. The separate sum-to-identity argument uses three points.
* [Main theorem](ProjectiveAngle/Theorem1/Main.lean) applies the first variation and the weighted pair inequality. [Integration in the pair](ProjectiveAngle/Theorem1/Integrate.lean) constructs the joint law and proves that both coordinate projections have the original distribution before using these identities in the proof. [Lemma 1](ProjectiveAngle/Lemma1.lean) specializes the geometric estimates. [Lemma 2](ProjectiveAngle/Lemma2.lean) combines two analytic estimates with the exact certificate.
* [Sanity checks](ProjectiveAngle/Sanity.lean) include an angle of π/4 between two lines, octonion nonassociativity, existence of frames, and examples for the hypotheses of Proposition 1.
* [Root import](ProjectiveAngle.lean) loads the full development. To inspect dependencies, save the following as `Check.lean` beside it and run `lake env lean Check.lean`.

```lean
import ProjectiveAngle
open ProjectiveAngle
#print axioms theorem1_thm
#print axioms frameEnergy_thm
#print axioms maximizerAtoms_thm
#print axioms oct_overlap_eq_zero_iff
#print axioms lemma1_thm
#print axioms lemma2_thm
#print axioms proposition1_thm
#print axioms belowOne_thm
```

The permitted axioms are `propext`, `Classical.choice` and `Quot.sound`. The three finite checks in [Interval/Data.lean](ProjectiveAngle/Interval/Data.lean) use `decide +kernel`. The paper’s `anc/angle_bounds.py` reproduces the data. The optional numerical search in `anc/explore.py` has no role in certification. The proofs check every witness and the full cover independently of the script.
