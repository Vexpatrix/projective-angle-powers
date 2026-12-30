import ProjectiveAngle.Theorem1.Support

/-!
# Theorem 1: from the bound to the maximizers

* `Key K m λ`: every probability measure with `I_λ(μ) ≥ 1 - 1/m` is the uniform measure on `m`
  pairwise orthogonal points. §3 proves it at 13/10.
* `Key.mono` (§1) uses the monotonicity in the exponent on the normalized interval.
* `maximizers_iff`: given `Key` and one frame, the maximizers of `I_λ` are exactly the uniform
  frame measures.
-/

open MeasureTheory Real
open scoped ENNReal

set_option linter.unusedSectionVars false

namespace ProjectiveAngle.Theorem1

theorem g_mem {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ π / 2) : 0 ≤ g t ∧ g t ≤ 1 := by
  have c0 : 0 ≤ cos t := cos_nonneg_of_mem_Icc ⟨by linarith [pi_pos], h1⟩
  have c1 : cos t ≤ 1 := cos_le_one t
  refine ⟨mul_nonneg c0 (by linarith), ?_⟩
  unfold g; nlinarith

theorem measurable_g : Measurable g :=
  continuous_cos.measurable.mul (measurable_const.sub continuous_cos.measurable)

theorem measurable_kern (lam : ℝ) : Measurable fun t : ℝ => (2 * t / π) ^ lam :=
  ((measurable_id.const_mul 2).div_const π).pow_const lam

namespace Overlap

variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
  [SecondCountableTopology X] [T2Space X] {K : Overlap X}

/-- A function of the angle, bounded on `[0, π/2]`, is integrable over pairs. -/
theorem integrable_ang (μ : Measure X) [IsFiniteMeasure μ] {f : ℝ → ℝ} (hf : Measurable f)
    (C : ℝ) (hC : ∀ t, 0 ≤ t → t ≤ π / 2 → |f t| ≤ C) :
    Integrable (fun p : X × X => f (K.ang p.1 p.2)) (μ.prod μ) :=
  integrable_of_bdd (hf.comp K.measurable_ang) C
    (fun _ => hC _ (K.ang_nonneg _ _) (K.ang_le _ _)) _

theorem integrable_ang_left (μ : Measure X) [IsFiniteMeasure μ] {f : ℝ → ℝ} (hf : Measurable f)
    (C : ℝ) (hC : ∀ t, 0 ≤ t → t ≤ π / 2 → |f t| ≤ C) (x : X) :
    Integrable (fun z => f (K.ang x z)) μ :=
  integrable_of_bdd (hf.comp (K.measurable_ang.comp (measurable_const.prodMk measurable_id))) C
    (fun _ => hC _ (K.ang_nonneg _ _) (K.ang_le _ _)) _

theorem abs_cos_sq_le (t : ℝ) : |cos t ^ 2| ≤ 1 := by
  rw [abs_of_nonneg (sq_nonneg _)]; nlinarith [cos_sq_le_one t]

theorem abs_g_le {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ π / 2) : |g t| ≤ 1 := by
  obtain ⟨a, b⟩ := g_mem h0 h1; rw [abs_of_nonneg a]; exact b

theorem abs_kern_le {lam : ℝ} (hlam : 0 ≤ lam) {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ π / 2) :
    |(2 * t / π) ^ lam| ≤ 1 := by
  have b0 : 0 ≤ 2 * t / π := by positivity
  rw [abs_of_nonneg (rpow_nonneg b0 _)]
  exact rpow_le_one b0 (by rw [div_le_one pi_pos]; linarith) hlam

variable (K)

/-- The conclusion of §3 at the exponent `λ`. -/
def Key (m : ℕ) (lam : ℝ) : Prop :=
  ∀ μ : Measure X, IsProbabilityMeasure μ → 1 - 1 / (m : ℝ) ≤ K.energy lam μ →
    ∃ q : Fin m → X, (∀ i j, i ≠ j → K.κ (q i) (q j) = 0) ∧
      μ = ∑ i, (m : ℝ≥0∞)⁻¹ • Measure.dirac (q i)

variable {K}

/-- **Every intermediate angle contributes less** as the exponent rises. -/
theorem energy_anti {lam₀ lam : ℝ} (h0 : 0 < lam₀) (hle : lam₀ ≤ lam) (μ : Measure X)
    [IsProbabilityMeasure μ] : K.energy lam μ ≤ K.energy lam₀ μ := by
  have hb : ∀ l : ℝ, 0 ≤ l → ∀ p : X × X, |(2 * K.ang p.1 p.2 / π) ^ l| ≤ 1 := fun l hl p =>
    abs_kern_le hl (K.ang_nonneg _ _) (K.ang_le _ _)
  unfold energy
  rw [iint_eq (f := fun p : X × X => (2 * K.ang p.1 p.2 / π) ^ lam) μ
      ((measurable_kern lam).comp K.measurable_ang) 1 (hb lam (h0.le.trans hle)),
    iint_eq (f := fun p : X × X => (2 * K.ang p.1 p.2 / π) ^ lam₀) μ
      ((measurable_kern lam₀).comp K.measurable_ang) 1 (hb lam₀ h0.le)]
  refine integral_mono (integrable_ang (K := K) (f := fun t => (2 * t / π) ^ lam) μ
    (measurable_kern lam) 1 fun t a b => abs_kern_le (h0.le.trans hle) a b)
    (integrable_ang (K := K) (f := fun t => (2 * t / π) ^ lam₀) μ (measurable_kern lam₀) 1
      fun t a b => abs_kern_le h0.le a b) fun p => ?_
  obtain ⟨b0, b1⟩ := K.base_mem p.1 p.2
  exact rpow_le_rpow_of_exponent_ge' b0 b1 h0.le hle

/-- §1. It suffices to prove Theorem 1 at the exponent `13/10`. -/
theorem Key.mono {m : ℕ} {lam₀ lam : ℝ} (h : K.Key m lam₀) (h0 : 0 < lam₀) (hle : lam₀ ≤ lam) :
    K.Key m lam := fun μ hμ hE => h μ hμ (hE.trans (energy_anti h0 hle μ))

/-- **The maximizers are exactly the uniform frame measures**, given the key property and the
existence of one frame. -/
theorem maximizers_iff {m : ℕ} (hm : 0 < m) {lam : ℝ} (hlam : 0 < lam) (hkey : K.Key m lam)
    (hex : ∃ q : Fin m → X, ∀ i j, i ≠ j → K.κ (q i) (q j) = 0) (μ : Measure X) :
    (IsProbabilityMeasure μ ∧
        ∀ ν : Measure X, IsProbabilityMeasure ν → K.energy lam ν ≤ K.energy lam μ) ↔
      ∃ q : Fin m → X, (∀ i j, i ≠ j → K.κ (q i) (q j) = 0) ∧
        μ = ∑ i, (m : ℝ≥0∞)⁻¹ • Measure.dirac (q i) := by
  constructor
  · rintro ⟨hμ, hmax⟩
    obtain ⟨q₀, hq₀⟩ := hex
    have h1 := isProb_uniform (X := X) hm q₀
    have := hmax _ h1
    rw [energy_uniform hm q₀ hq₀ hlam] at this
    exact hkey μ hμ this
  · rintro ⟨q, hq, rfl⟩
    refine ⟨isProb_uniform hm q, fun ν hν => ?_⟩
    rw [energy_uniform hm q hq hlam]
    by_contra hlt
    push Not at hlt
    obtain ⟨q', hq', rfl⟩ := hkey ν hν hlt.le
    rw [energy_uniform hm q' hq' hlam] at hlt
    exact lt_irrefl _ hlt

end Overlap

end ProjectiveAngle.Theorem1
