import ProjectiveAngle.Proposition1.Energy

/-!
# §3. Existence and the first variation

Use the same bilinear integral B and potential U as in Proposition 1. This part works
for any positive exponent and compact metric space. The measure μ itself is a witness
that the space of competitors is nonempty.
-/

open MeasureTheory
open scoped ENNReal

namespace ProjectiveAngle.Prop1

variable {X : Type*} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
  {lam : ℝ}

theorem exists_max (hl : 0 < lam) (μ : Measure X) [IsProbabilityMeasure μ] :
    ∃ ν : Measure X, IsProbabilityMeasure ν ∧
      ∀ σ : Measure X, IsProbabilityMeasure σ → B lam σ σ ≤ B lam ν ν := by
  let f : C(X × X, ℝ) := ⟨_, K_continuous hl⟩
  have h : Continuous (fun m : ProbabilityMeasure X => B lam (m : Measure X) (m : Measure X)) := by
    have hprod : Continuous (fun m : ProbabilityMeasure X => m.prod m) :=
      ProbabilityMeasure.continuous_prod.comp (continuous_id.prodMk continuous_id)
    refine ((ProbabilityMeasure.continuous_integral_continuousMap f).comp hprod).congr ?_
    intro m
    change (∫ p, f p ∂(m : Measure X).prod (m : Measure X)) = _
    exact integral_prod _ (f.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f))
  obtain ⟨ν, -, hν⟩ := (isCompact_univ (X := ProbabilityMeasure X)).exists_isMaxOn
    ⟨(⟨μ, inferInstance⟩ : ProbabilityMeasure X), Set.mem_univ _⟩ h.continuousOn
  exact ⟨(ν : Measure X), inferInstance, fun σ hs => hν (Set.mem_univ (⟨σ,hs⟩ : ProbabilityMeasure X))⟩

/-- Add point mass t and scale the original probability by 1 − t. -/
theorem potential_le (hl : 0 < lam) (μ : Measure X) [IsProbabilityMeasure μ]
    (hmax : ∀ ν : Measure X, IsProbabilityMeasure ν → B lam ν ν ≤ B lam μ μ) (x : X) :
    U lam μ x ≤ B lam μ μ := by
  by_contra! h
  have hi : 0 ≤ B lam μ μ :=
    integral_nonneg fun a => integral_nonneg fun b => K_nonneg a b
  have hu : 0 < U lam μ x := hi.trans_lt h
  let t := (U lam μ x - B lam μ μ) / (2 * U lam μ x)
  have ht : 0 < t := div_pos (by linarith) (by positivity)
  have ht1 : t ≤ 1 := (div_le_iff₀ (by positivity)).mpr (by linarith)
  have he : t * (2 * U lam μ x) = U lam μ x - B lam μ μ :=
    div_mul_cancel₀ _ (by positivity)
  let a := ENNReal.ofReal (1-t)
  let b := ENNReal.ofReal t
  have : IsFiniteMeasure (a • μ) := Measure.smul_finite _ ENNReal.ofReal_ne_top
  have : IsFiniteMeasure (b • Measure.dirac x) := Measure.smul_finite _ ENNReal.ofReal_ne_top
  have hprob : IsProbabilityMeasure (a • μ + b • Measure.dirac x) := by
    constructor
    simp only [add_apply, smul_apply, smul_eq_mul, measure_univ, mul_one,
      a, b, ← ENNReal.ofReal_add (by linarith : 0 ≤ 1-t) ht.le, sub_add_cancel, ENNReal.ofReal_one]
  have hm := hmax _ hprob
  have ha : a.toReal = 1-t := ENNReal.toReal_ofReal (by linarith)
  have hb : b.toReal = t := ENNReal.toReal_ofReal ht.le
  rw [B_add_left hl, B_smul_left, B_smul_left, B_add_right hl, B_add_right hl,
      B_smul_right, B_smul_right, B_smul_right, B_smul_right, B_dirac_right,
      B_dirac_left, B_dirac_left, U_dirac, K_self hl, ha, hb] at hm
  linarith only [hm, congrArg (fun z => t*z) he, mul_pos ht (sub_pos.mpr h),
    mul_nonneg (sq_nonneg t) hi]

end ProjectiveAngle.Prop1
