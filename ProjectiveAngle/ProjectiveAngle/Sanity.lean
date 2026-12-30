import ProjectiveAngle.Theorem1.TextClaims
import ProjectiveAngle.Proposition1.BelowOne

/-!
# Sanity checks on the definitions

These checks test the statement layer against the paper's conventions, so that a misreading
of a definition would show up as a failed check, and they show that no statement holds
vacuously:

* the octonion product is not associative (so `ProjectiveSpace Octonion 3` really is built on
  `𝕆`, not on an associative algebra): `(i j) ℓ = -(i (j ℓ))`; `ℓ² = -1`, `ℓ* = -ℓ`;
* coordinate projections are points of the projective spaces;
* `θ(x, x) = 0`, and the angle between `E₀₀` and the line through `(1, 1, 0)` in `ℝP²` is `π/4`
  (so `cos² θ = tr(Π_x Π_y)` with `θ ∈ [0, π/2]`, in radians); this pair satisfies the hypothesis
  `0 < θ < π/2` of Lemma 1;
* frames, hence uniform frame measures, exist on every space of Theorem 1, so `FrameMaximizers`
  is not satisfied by an empty set of maximizers;
* a Dirac mass has energy `0` for `λ > 0`;
* the hypotheses of Proposition 1 can be met (`[0, 1]`);
* pole–equator mixtures and frame measures exist on the spaces of §5, so the remarks after
  Proposition 1 exclude something; a uniform frame measure is a frame measure;
* the exponent is the exact rational used by the certificate.
-/

open Quaternion MeasureTheory Filter Topology

namespace ProjectiveAngle.Sanity

/-! ## Octonions -/

/-- The quaternion units `i`, `j` as octonions, and the new unit `ℓ = (0, 1)`. -/
def oi : Octonion := ⟨⟨0, 1, 0, 0⟩, 0⟩
/-- The quaternion unit `j` as an octonion. -/
def oj : Octonion := ⟨⟨0, 0, 1, 0⟩, 0⟩
/-- The Cayley–Dickson unit `ℓ = (0, 1)`. -/
def ol : Octonion := ⟨0, 1⟩

/-- The octonions are not associative: `(i j) ℓ = -(i (j ℓ)) ≠ i (j ℓ)`. -/
example : (oi * oj) * ol = -(oi * (oj * ol)) ∧ (oi * oj) * ol ≠ oi * (oj * ol) := by
  have e1 : (oi * oj) * ol = ⟨0, ⟨0, 0, 0, 1⟩⟩ := by
    apply Octonion.ext_coords <;> simp [oi, oj, ol]
  have e2 : oi * (oj * ol) = ⟨0, ⟨0, 0, 0, -1⟩⟩ := by
    apply Octonion.ext_coords <;> simp [oi, oj, ol]
  refine ⟨?_, ?_⟩
  · rw [e1, e2]; apply Octonion.ext_coords <;> simp
  · rw [e1, e2]; intro h
    have := congrArg (fun x : Octonion => x.snd.imK) h
    norm_num at this

/-- `ℓ² = -1` and `ℓ* = -ℓ`. -/
example : ol * ol = -1 ∧ star ol = -ol := by
  constructor <;> apply Octonion.ext_coords <;> simp [ol]

/-! ## Points and angles -/

/-- The coordinate projection `E₀₀` is a point of `ℝP²`. -/
example : (Matrix.diagonal ![(1 : ℝ), 0, 0]).IsHermitian ∧
    Matrix.diagonal ![(1 : ℝ), 0, 0] * Matrix.diagonal ![(1 : ℝ), 0, 0] =
      Matrix.diagonal ![(1 : ℝ), 0, 0] ∧
    RealPart.re (Matrix.diagonal ![(1 : ℝ), 0, 0]).trace = 1 := by
  refine ⟨?_, ?_, ?_⟩
  · exact Matrix.isHermitian_diagonal_of_self_adjoint _ (by ext i; fin_cases i <;> simp)
  · rw [Matrix.diagonal_mul_diagonal]; congr 1; ext i; fin_cases i <;> simp
  · simp [RealPart.re, Matrix.trace, Fin.sum_univ_three]

/-- `θ(x, x) = 0` on every space. -/
example {F : Type*} [AddCommMonoid F] [Mul F] [One F] [Star F] [RealPart F] {m : ℕ}
    (x : ProjectiveSpace F m) : angle x x = 0 := by
  have h1 : x.proj * x.proj = x.proj := x.2.2.1
  have h2 : RealPart.re x.proj.trace = 1 := x.2.2.2
  simp [angle, h1, h2]

/-- The point `E₀₀` of `ℝP²`. -/
def p0 : ProjectiveSpace ℝ 3 :=
  ⟨!![1, 0, 0; 0, 0, 0; 0, 0, 0], by
    refine ⟨?_, ?_, ?_⟩
    · ext i j; fin_cases i <;> fin_cases j <;> simp
    · ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_three]
    · simp [RealPart.re, Matrix.trace, Fin.sum_univ_three]⟩

/-- The line through `(1, 1, 0)` in `ℝP²`. -/
noncomputable def p45 : ProjectiveSpace ℝ 3 :=
  ⟨!![1 / 2, 1 / 2, 0; 1 / 2, 1 / 2, 0; 0, 0, 0], by
    refine ⟨?_, ?_, ?_⟩
    · ext i j; fin_cases i <;> fin_cases j <;> simp
    · ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_three] <;>
        norm_num
    · simp [RealPart.re, Matrix.trace, Fin.sum_univ_three]; norm_num⟩

/-- `tr(Π_x Π_y) = 1/2` for this pair. -/
theorem trace_p0_p45 : RealPart.re (p0.proj * p45.proj).trace = 1 / 2 := by
  simp [p0, p45, ProjectiveSpace.proj, RealPart.re, Matrix.trace, Fin.sum_univ_three]

/-- The angle between `E₀₀` and the line through `(1, 1, 0)` is `π/4`. -/
theorem angle_p0_p45 : angle p0 p45 = Real.pi / 4 := by
  have hs : Real.sqrt (1 / 2) = Real.cos (Real.pi / 4) := by
    rw [Real.cos_pi_div_four]
    rw [show (1 / 2 : ℝ) = (Real.sqrt 2 / 2) ^ 2 by
      rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num]
    exact Real.sqrt_sq (by positivity)
  rw [angle, trace_p0_p45, hs, Real.arccos_cos (by positivity) (by linarith [Real.pi_pos])]

/-- The hypothesis `0 < θ(x, y) < π/2` of Lemma 1 is met. -/
example : 0 < angle p0 p45 ∧ angle p0 p45 < Real.pi / 2 := by
  rw [angle_p0_p45]; constructor <;> linarith [Real.pi_pos]

/-! ## Frames and energies -/

/-- Uniform frame measures exist on `𝔽P^d` (here for `𝔽 = ℝ, ℂ, ℍ` and every `m`). -/
example (m : ℕ) : (∃ μ : Measure (ProjectiveSpace ℝ m), IsUniformFrameMeasure μ) ∧
    (∃ μ : Measure (ProjectiveSpace ℂ m), IsUniformFrameMeasure μ) ∧
    ∃ μ : Measure (ProjectiveSpace ℍ[ℝ] m), IsUniformFrameMeasure μ := by
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨q, hq⟩ := vec_exists_frame (F := ℝ) (m := m)
    exact ⟨_, q, (vec_isFrame_iff q).mpr hq, rfl⟩
  · obtain ⟨q, hq⟩ := vec_exists_frame (F := ℂ) (m := m)
    exact ⟨_, q, (vec_isFrame_iff q).mpr hq, rfl⟩
  · obtain ⟨q, hq⟩ := vec_exists_frame (F := ℍ[ℝ]) (m := m)
    exact ⟨_, q, (vec_isFrame_iff q).mpr hq, rfl⟩

/-- Uniform frame measures exist on `𝕆P²`. -/
example : ∃ μ : Measure (ProjectiveSpace Octonion 3), IsUniformFrameMeasure μ := by
  obtain ⟨q, hq⟩ := oct_exists_frame
  exact ⟨_, q, (oct_isFrame_iff q).mpr hq, rfl⟩

/-- A Dirac mass has energy `0` for `λ > 0`: the kernel `(2θ/π)^λ` vanishes on the diagonal. -/
example {lam : ℝ} (hlam : 0 < lam) (x : ProjectiveSpace Octonion 3) :
    energy lam (Measure.dirac x) = 0 := by
  have h : angle x x = 0 := by
    have h1 : x.proj * x.proj = x.proj := x.2.2.1
    have h2 : RealPart.re x.proj.trace = 1 := x.2.2.2
    simp [angle, h1, h2]
  simp [energy, h, Real.zero_rpow hlam.ne']

/-! ## Proposition 1 -/

/-- The hypotheses of Proposition 1 can be met: `[0, 1]` is a nonempty compact metric space
without isolated points. -/
example : CompactSpace unitInterval ∧ Nonempty unitInterval ∧
    ∀ x : unitInterval, (𝓝[≠] x).NeBot := by
  have : Nontrivial unitInterval := ⟨⟨0, 1, fun h => by
    have := congrArg Subtype.val h; norm_num at this⟩⟩
  exact ⟨inferInstance, inferInstance, fun x => inferInstance⟩

/-! ## The remarks after Proposition 1 -/

/-- Equal masses at two orthogonal points form a pole–equator mixture. -/
theorem mixture_of_orth {F : Type*} [AddCommMonoid F] [Mul F] [One F] [Star F] [RealPart F]
    [TopologicalSpace F] {m : ℕ} [MeasurableSingletonClass (ProjectiveSpace F m)]
    {p q : ProjectiveSpace F m} (h : angle p q = Real.pi / 2) :
    Statements.IsPoleEquatorMixture
      ((2 : ENNReal)⁻¹ • Measure.dirac p + (2 : ENNReal)⁻¹ • Measure.dirac q) := by
  refine ⟨p, ?_, ?_⟩
  · simp
  · rw [ae_add_measure_iff]
    constructor
    · refine Measure.ae_smul_measure ?_ _
      rw [ae_dirac_eq]; exact Or.inl rfl
    · refine Measure.ae_smul_measure ?_ _
      rw [ae_dirac_eq]; exact Or.inr h

/-- Pole–equator mixtures exist on `𝕆P²` and on `ℝP^d`, `d ≥ 2`. -/
example : (∃ μ : Measure (ProjectiveSpace Octonion 3), IsProbabilityMeasure μ ∧
      Statements.IsPoleEquatorMixture μ) ∧
    ∀ d : ℕ, 2 ≤ d → ∃ μ : Measure (ProjectiveSpace ℝ (d + 1)), IsProbabilityMeasure μ ∧
      Statements.IsPoleEquatorMixture μ := by
  have hprob : ∀ {X : Type} [MeasurableSpace X] (p q : X), IsProbabilityMeasure
      ((2 : ENNReal)⁻¹ • Measure.dirac p + (2 : ENNReal)⁻¹ • Measure.dirac q) := by
    intro X _ p q
    constructor
    simp [ENNReal.inv_two_add_inv_two]
  refine ⟨?_, fun d hd => ?_⟩
  · obtain ⟨q, hq⟩ := oct_exists_frame
    exact ⟨_, hprob _ _, mixture_of_orth
      ((octOverlap.ang_eq_pi_div_two_iff _ _).mpr (hq 0 1 (by decide)))⟩
  · obtain ⟨q, hq⟩ := vec_exists_frame (F := ℝ) (m := d + 1)
    exact ⟨_, hprob _ _, mixture_of_orth (p := q ⟨0, by omega⟩) (q := q ⟨1, by omega⟩)
      (((vecOverlap ℝ (d + 1)).ang_eq_pi_div_two_iff _ _).mpr (hq _ _ (by simp)))⟩

/-- A uniform frame measure is a frame measure. -/
example (μ : Measure (ProjectiveSpace Octonion 3)) (h : IsUniformFrameMeasure μ) :
    Statements.IsFrameMeasure μ := by
  obtain ⟨x, hx, rfl⟩ := h
  refine ⟨x, hx, ?_⟩
  rw [ae_finsetSum_measure_iff]
  intro i _
  refine Measure.ae_smul_measure ?_ _
  rw [ae_dirac_eq]
  exact Set.mem_range_self i

example : (1.30 : ℝ) = 13 / 10 := by norm_num

end ProjectiveAngle.Sanity
