import Mathlib

/-!
# Definitions

Paper: Daniel Duncan, *A dimension-free bound for powers of the projective angle*
(revision, 29 December 2026), §1 The bound.

* `Octonion` is the octonion algebra `𝕆`, built as the Cayley–Dickson double of Mathlib's
  quaternions `ℍ[ℝ]`: pairs `(a, b)` of quaternions with
  `(a, b)(c, d) = (ac - d̄b, da + bc̄)` and conjugation `(a, b)* = (ā, -b)`.
* `ProjectiveSpace F m` is the projective space of projective dimension `d = m - 1` over
  `F = ℝ, ℂ, ℍ`, and for `F = 𝕆`, `m = 3`, the Cayley plane `𝕆P²`. Its points are the
  paper's trace-one projections `Π_x`: self-adjoint `m × m` matrices `P` over `F` with
  `P P = P` and real trace `1`. For `𝕆` these are the primitive idempotents of the exceptional
  Euclidean Jordan algebra `h₃(𝕆)` of Hermitian octonionic `3 × 3` matrices (Baez,
  *The octonions*, §4.2: `𝕆P² = {x ∈ h₃(𝕆) : x² = x, tr x = 1}`); for a Hermitian matrix the
  matrix square is the Jordan square.
* `angle x y` is the projective angle `θ(x, y) ∈ [0, π/2]`, defined by
  `cos² θ(x, y) = tr(Π_x Π_y)` with the real trace inner product.
* `energy lam μ` is `I_λ(μ) = ∬ (2θ(x, y)/π)^λ dμ(x) dμ(y)`; the exponent `λ` is called
  `lam`, because `λ` is reserved in Lean.
* `IsFrame` and `IsUniformFrameMeasure`: A frame consists of `m` mutually orthogonal
  projections summing to the identity; the uniform frame measure gives weight `1/m` to each.
* `FrameMaximizers F m lam`: the maximizers of `I_λ` over Borel probability measures on the
  space are exactly the uniform frame measures.
-/

open MeasureTheory Quaternion

namespace ProjectiveAngle

/-! ## Octonions -/

/-- The octonions: the Cayley–Dickson double of the quaternions, a pair `(fst, snd)` of
quaternions. -/
@[ext] structure Octonion where
  /-- The first quaternion of the pair. -/
  fst : ℍ[ℝ]
  /-- The second quaternion of the pair. -/
  snd : ℍ[ℝ]

namespace Octonion

/-- The pair of quaternions of an octonion. -/
def toProd (x : Octonion) : ℍ[ℝ] × ℍ[ℝ] := (x.fst, x.snd)

theorem toProd_injective : Function.Injective toProd := by
  rintro ⟨a, b⟩ ⟨c, d⟩ h
  simp only [toProd, Prod.mk.injEq] at h
  rw [h.1, h.2]

instance : Zero Octonion := ⟨⟨0, 0⟩⟩
instance : Add Octonion := ⟨fun x y => ⟨x.fst + y.fst, x.snd + y.snd⟩⟩
instance : Neg Octonion := ⟨fun x => ⟨-x.fst, -x.snd⟩⟩
instance : Sub Octonion := ⟨fun x y => ⟨x.fst - y.fst, x.snd - y.snd⟩⟩
instance : SMul ℕ Octonion := ⟨fun k x => ⟨k • x.fst, k • x.snd⟩⟩
instance : SMul ℤ Octonion := ⟨fun k x => ⟨k • x.fst, k • x.snd⟩⟩

/-- Componentwise addition. -/
instance : AddCommGroup Octonion :=
  toProd_injective.addCommGroup _ rfl (fun _ _ => rfl) (fun _ => rfl) (fun _ _ => rfl)
    (fun _ _ => rfl) (fun _ _ => rfl)

/-- The unit `(1, 0)`. -/
instance : One Octonion := ⟨⟨1, 0⟩⟩

/-- Cayley–Dickson multiplication `(a, b)(c, d) = (ac - d̄b, da + bc̄)`. -/
noncomputable instance : Mul Octonion :=
  ⟨fun x y => ⟨x.fst * y.fst - star y.snd * x.snd, y.snd * x.fst + x.snd * star y.fst⟩⟩

/-- Real scalar multiplication, componentwise. -/
instance : SMul ℝ Octonion := ⟨fun r x => ⟨r • x.fst, r • x.snd⟩⟩

/-- Conjugation `(a, b)* = (ā, -b)`. -/
instance : Star Octonion := ⟨fun x => ⟨star x.fst, -x.snd⟩⟩

/-- The Euclidean topology, from the pair of quaternions. -/
noncomputable instance : TopologicalSpace Octonion := TopologicalSpace.induced toProd inferInstance

end Octonion

/-! ## Real parts -/

/-- The real part of a scalar in `ℝ`, `ℂ`, `ℍ` or `𝕆`. -/
class RealPart (F : Type*) where
  /-- The real part. -/
  re : F → ℝ

instance : RealPart ℝ := ⟨id⟩
instance : RealPart ℂ := ⟨Complex.re⟩
instance : RealPart ℍ[ℝ] := ⟨fun q => q.re⟩
/-- The real part of `(a, b)` is the real part of `a`. -/
instance : RealPart Octonion := ⟨fun x => x.fst.re⟩

/-! ## Projective spaces -/

section ProjectiveSpace

variable (F : Type*) [AddCommMonoid F] [Mul F] [One F] [Star F] [RealPart F]

/-- The trace-one projections in `m × m` matrices over `F`: self-adjoint `P` with `P P = P`
and real trace `1`. They are the points of the projective space of projective dimension
`m - 1` over `F` (the Cayley plane for `F = 𝕆`, `m = 3`). -/
def ProjectiveSpace (m : ℕ) : Type _ :=
  {P : Matrix (Fin m) (Fin m) F // P.IsHermitian ∧ P * P = P ∧ RealPart.re P.trace = 1}

variable {F} {m : ℕ}

/-- The trace-one projection `Π_x` representing the point `x`. -/
def ProjectiveSpace.proj (x : ProjectiveSpace F m) : Matrix (Fin m) (Fin m) F := x.1

/-- The topology of the projective space, as a subspace of the matrices. -/
instance [TopologicalSpace F] : TopologicalSpace (ProjectiveSpace F m) :=
  inferInstanceAs (TopologicalSpace
    {P : Matrix (Fin m) (Fin m) F // P.IsHermitian ∧ P * P = P ∧ RealPart.re P.trace = 1})

/-- The Borel σ-algebra. -/
instance [TopologicalSpace F] : MeasurableSpace (ProjectiveSpace F m) := borel _

instance [TopologicalSpace F] : BorelSpace (ProjectiveSpace F m) := ⟨rfl⟩

/-- The projective angle `θ(x, y) ∈ [0, π/2]`, with `cos² θ(x, y) = tr(Π_x Π_y)`. -/
noncomputable def angle (x y : ProjectiveSpace F m) : ℝ :=
  Real.arccos (Real.sqrt (RealPart.re (x.proj * y.proj).trace))

/-- The energy `I_λ(μ) = ∬ (2θ(x, y)/π)^λ dμ(x) dμ(y)`. -/
noncomputable def energy [TopologicalSpace F] (lam : ℝ) (μ : Measure (ProjectiveSpace F m)) :
    ℝ :=
  ∫ x, ∫ y, (2 * angle x y / Real.pi) ^ lam ∂μ ∂μ

/-- A frame: `m` mutually orthogonal projections summing to the identity. Orthogonality of
idempotents `P`, `Q` is `P ∘ Q = 0` for the Jordan product, i.e. `P Q + Q P = 0`; for
associative `F` this is equivalent to `P Q = 0`. -/
def IsFrame (x : Fin m → ProjectiveSpace F m) : Prop :=
  (∀ i j, i ≠ j → (x i).proj * (x j).proj + (x j).proj * (x i).proj = 0) ∧
    ∑ i, (x i).proj = 1

/-- The uniform measure on a frame, with weight `1/m` at each of its points. -/
def IsUniformFrameMeasure [TopologicalSpace F] (μ : Measure (ProjectiveSpace F m)) : Prop :=
  ∃ x : Fin m → ProjectiveSpace F m, IsFrame x ∧
    μ = ∑ i, ((m : ENNReal)⁻¹) • Measure.dirac (x i)

/-- `μ` maximizes `I_λ` among Borel probability measures. -/
def IsMaximizer [TopologicalSpace F] (lam : ℝ) (μ : Measure (ProjectiveSpace F m)) : Prop :=
  IsProbabilityMeasure μ ∧
    ∀ ν : Measure (ProjectiveSpace F m), IsProbabilityMeasure ν → energy lam ν ≤ energy lam μ

variable (F m)

/-- The maximizers of `I_λ` are exactly the uniform frame measures. -/
def FrameMaximizers [TopologicalSpace F] (lam : ℝ) : Prop :=
  ∀ μ : Measure (ProjectiveSpace F m), IsMaximizer lam μ ↔ IsUniformFrameMeasure μ

end ProjectiveSpace

section ThreePoint

variable {F : Type*} [AddCommGroup F] [Mul F] [One F] [Star F] [RealPart F] [SMul ℝ F]
  {m : ℕ}

/-- The paper's `g(t) = cos t (1 - cos t)`. -/
noncomputable def g (t : ℝ) : ℝ := Real.cos t * (1 - Real.cos t)

/-- For points `x`, `y` at angle `t`, `0 < t < π/2`, the projection `Π_{e₋}`: the spectral
projection of `A = Π_x + Π_y` for its eigenvalue `1 - cos t`. Polynomial interpolation at the
eigenvalues `1 + cos t`, `1 - cos t`, `0` gives it as `A (A - (1 + cos t)) / ((1 - cos t)(-2 cos t))`
as in §2. Only used under the strict angle restrictions. -/
noncomputable def eMinus (x y : ProjectiveSpace F m) : Matrix (Fin m) (Fin m) F :=
  ((-2 * Real.cos (angle x y) * (1 - Real.cos (angle x y)))⁻¹ : ℝ) •
    ((x.proj + y.proj) * (x.proj + y.proj) - (1 + Real.cos (angle x y)) • (x.proj + y.proj))

end ThreePoint

end ProjectiveAngle
