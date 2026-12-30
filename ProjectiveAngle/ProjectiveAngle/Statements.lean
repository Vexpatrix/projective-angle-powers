import ProjectiveAngle.Defs.Weights

/-!
# Statements

The results of *A dimension-free bound for powers of the projective angle* (Daniel Duncan,
revision, 29 December 2026), stated using only the definitions in Defs and Defs.Weights.
-/

open MeasureTheory Quaternion Filter Topology

namespace ProjectiveAngle.Statements

universe u

/-- **Theorem 1** (thm:main). “For λ ≥ 13/10 the maximizers of I_λ among Borel probability measures on M are exactly the uniform frame measures.”
The two conjuncts cover the three associative fields for every d ≥ 2 and the Cayley plane. -/
def theorem1 : Prop :=
  (∀ d : ℕ, 2 ≤ d → ∀ lam : ℝ, 13 / 10 ≤ lam →
      FrameMaximizers ℝ (d + 1) lam ∧ FrameMaximizers ℂ (d + 1) lam ∧
        FrameMaximizers ℍ[ℝ] (d + 1) lam) ∧
    (∀ lam : ℝ, 13 / 10 ≤ lam → FrameMaximizers Octonion 3 lam)

/-- Every uniform frame measure on `ProjectiveSpace F m` has energy `I_λ = 1 - 1/m`. -/
def UniformFrameEnergy (F : Type*) [AddCommMonoid F] [Mul F] [One F] [Star F] [RealPart F]
    [TopologicalSpace F] (m : ℕ) (lam : ℝ) : Prop :=
  ∀ μ : Measure (ProjectiveSpace F m), IsUniformFrameMeasure μ → energy lam μ = 1 - 1 / (m : ℝ)

/-- §1. “For every λ > 0 a uniform frame measure has energy 1 − 1/m.” -/
def frameEnergy : Prop :=
  (∀ d : ℕ, 2 ≤ d → ∀ lam : ℝ, 0 < lam →
      UniformFrameEnergy ℝ (d + 1) lam ∧ UniformFrameEnergy ℂ (d + 1) lam ∧
        UniformFrameEnergy ℍ[ℝ] (d + 1) lam) ∧
    ∀ lam : ℝ, 0 < lam → UniformFrameEnergy Octonion 3 lam

/-- Every maximizer of `I_λ` on `ProjectiveSpace F m` has exactly `n` atoms: the points of
positive mass form a set of `n` elements. -/
def MaximizerAtoms (F : Type*) [AddCommMonoid F] [Mul F] [One F] [Star F] [RealPart F]
    [TopologicalSpace F] (m : ℕ) (lam : ℝ) (n : ℕ) : Prop :=
  ∀ μ : Measure (ProjectiveSpace F m), IsMaximizer lam μ →
    ∃ s : Finset (ProjectiveSpace F m), s.card = n ∧ ∀ x, μ {x} ≠ 0 ↔ x ∈ s

/-- §1. “In this range every maximizer has exactly d + 1 atoms.”
The two conjuncts cover the three associative fields for every d ≥ 2 and the Cayley plane. -/
def maximizerAtoms : Prop :=
  (∀ d : ℕ, 2 ≤ d → ∀ lam : ℝ, 13 / 10 ≤ lam →
      MaximizerAtoms ℝ (d + 1) lam (d + 1) ∧ MaximizerAtoms ℂ (d + 1) lam (d + 1) ∧
        MaximizerAtoms ℍ[ℝ] (d + 1) lam (d + 1)) ∧
    (∀ lam : ℝ, 13 / 10 ≤ lam → MaximizerAtoms Octonion 3 lam 3)

/-- The two three-point estimates of Lemma 1 on the space `ProjectiveSpace F m`. -/
def ThreePointEstimates (F : Type*) [AddCommGroup F] [Mul F] [One F] [Star F] [RealPart F]
    [SMul ℝ F] (m : ℕ) : Prop :=
  ∀ x y z : ProjectiveSpace F m, 0 < angle x y → angle x y < Real.pi / 2 →
    2 * Real.tan (angle x y / 2) * (1 - Real.sin (angle x y)) *
        Real.sqrt (RealPart.re (eMinus x y * z.proj).trace) ^ 2 ≤
      g (angle x z) + g (angle y z) ∧
    2 * Real.sin (angle x y / 2) * (1 - Real.sin (angle x y)) *
        Real.sqrt (RealPart.re (eMinus x y * z.proj).trace) ≤
      g (angle x z) + g (angle y z)

/-- **Lemma 1** (lem:3). “Let x,y,z ∈ M with 0 < t = θ(x,y) < π/2 and put
b = √⟨Π₋,Π_z⟩. Then
g(θ(x,z)) + g(θ(y,z)) ≥ 2 tan(t/2)(1 − sin t)b²,
g(θ(x,z)) + g(θ(y,z)) ≥ 2 sin(t/2)(1 − sin t)b.”
The smaller spectral projection Π₋ is eMinus x y. -/
def lemma1 : Prop :=
  (∀ d : ℕ, 2 ≤ d → ThreePointEstimates ℝ (d + 1) ∧ ThreePointEstimates ℂ (d + 1) ∧
      ThreePointEstimates ℍ[ℝ] (d + 1)) ∧
    ThreePointEstimates Octonion 3

/-- **Lemma 2** (lem:scalar). “For 0 < t < π/2,
W(t) < max{cos² t, 0.95 cos t},
cos² t + 0.63 g(t) < W(t)(1 + 0.63 F(t)).”
Here F is gain. Both inequalities are strict on the open interval. -/
def lemma2 : Prop :=
  ∀ t : ℝ, 0 < t → t < Real.pi / 2 →
    W t < max (Real.cos t ^ 2) (0.95 * Real.cos t) ∧
    Real.cos t ^ 2 + 0.63 * g t < W t * (1 + 0.63 * gain t)

/-- **Proposition 1**, verbatim: “Let `(X, d)` be a nonempty compact metric space without
isolated points and `0 < λ < 1`. Every Borel probability measure maximizing
`∬ d(x,y)^λ dμ(x) dμ(y)` is atomless.”

“Without isolated points”: every punctured neighbourhood filter is nontrivial. “Maximizing”
is among Borel probability measures; “atomless”: every point has measure zero. -/
def proposition1 : Prop :=
  ∀ (X : Type u) [MetricSpace X] [CompactSpace X] [Nonempty X] [MeasurableSpace X]
    [BorelSpace X], (∀ x : X, (𝓝[≠] x).NeBot) → ∀ lam : ℝ, 0 < lam → lam < 1 →
    ∀ μ : Measure X, IsProbabilityMeasure μ →
      (∀ ν : Measure X, IsProbabilityMeasure ν →
        ∫ x, ∫ y, dist x y ^ lam ∂ν ∂ν ≤ ∫ x, ∫ y, dist x y ^ lam ∂μ ∂μ) →
      ∀ x : X, μ {x} = 0

/-- A pole–equator mixture: an atom at a pole `p` with the remaining mass carried by
the orthogonal hyperplane `{y : θ(p, y) = π/2}`. -/
def IsPoleEquatorMixture {F : Type*} [AddCommMonoid F] [Mul F] [One F] [Star F] [RealPart F]
    [TopologicalSpace F] {m : ℕ} (μ : Measure (ProjectiveSpace F m)) : Prop :=
  ∃ p : ProjectiveSpace F m, μ {p} ≠ 0 ∧ ∀ᵐ y ∂μ, y = p ∨ angle p y = Real.pi / 2

/-- A frame measure: a measure carried by the points of a frame, with any weights. The uniform
frame measures of Theorem 1 are the case of equal weights. -/
def IsFrameMeasure {F : Type*} [AddCommMonoid F] [Mul F] [One F] [Star F] [RealPart F]
    [TopologicalSpace F] {m : ℕ} (μ : Measure (ProjectiveSpace F m)) : Prop :=
  ∃ x : Fin m → ProjectiveSpace F m, IsFrame x ∧ ∀ᵐ y ∂μ, y ∈ Set.range x

/-- On `ProjectiveSpace F m` at exponent `λ`, every maximizer of `I_λ` is atomless, and no
pole–equator mixture, frame measure or uniform frame measure is a maximizer. -/
def AtomlessMaximizers (F : Type*) [AddCommMonoid F] [Mul F] [One F] [Star F] [RealPart F]
    [TopologicalSpace F] (m : ℕ) (lam : ℝ) : Prop :=
  (∀ μ : Measure (ProjectiveSpace F m), IsMaximizer lam μ → ∀ x, μ {x} = 0) ∧
    (∀ μ : Measure (ProjectiveSpace F m), IsPoleEquatorMixture μ → ¬IsMaximizer lam μ) ∧
    (∀ μ : Measure (ProjectiveSpace F m), IsFrameMeasure μ → ¬IsMaximizer lam μ) ∧
    ∀ μ : Measure (ProjectiveSpace F m), IsUniformFrameMeasure μ → ¬IsMaximizer lam μ

/-- §5. “For 0 < λ < 1 every maximizer on M is atomless. This excludes a pole–equator mixture and any measure carried by a frame, whatever the weights.” -/
def belowOne : Prop :=
  ∀ lam : ℝ, 0 < lam → lam < 1 →
    (∀ d : ℕ, 2 ≤ d → AtomlessMaximizers ℝ (d + 1) lam ∧ AtomlessMaximizers ℂ (d + 1) lam ∧
      AtomlessMaximizers ℍ[ℝ] (d + 1) lam) ∧
    AtomlessMaximizers Octonion 3 lam

end ProjectiveAngle.Statements
