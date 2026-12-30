import ProjectiveAngle.Theorem1.Assembly
import ProjectiveAngle.Lemma2

/-!
# §3. Weighting the three-point estimate by the complementary kernel

First integrate at a fixed pair. The potential is bounded below at the difference
projection, even if that point is outside the support. Only continuous functions
of the angle and the g-potential remain when the pair is integrated.
-/

open MeasureTheory Real Filter
set_option linter.unusedSectionVars false

namespace ProjectiveAngle.Theorem1.Overlap

variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
  [SecondCountableTopology X] [T2Space X] [CompactSpace X] (K : Overlap X)

def Pair : Prop :=
  ∀ x y, 0 < K.ang x y → K.ang x y < π/2 → ∃ e : X, ∀ z,
    2 * tan (K.ang x y / 2) * (1 - sin (K.ang x y)) * √(K.κ e z) ^ 2 ≤
      g (K.ang x z) + g (K.ang y z) ∧
    2 * sin (K.ang x y / 2) * (1 - sin (K.ang x y)) * √(K.κ e z) ≤
      g (K.ang x z) + g (K.ang y z)

noncomputable def row (f : ℝ → ℝ) (μ : Measure X) (x : X) :=
  ∫ y, f (K.ang x y) ∂μ

noncomputable def pairFn (f : ℝ → ℝ) (p : X × X) := f (K.ang p.1 p.2)

variable {K} {μ : Measure X} [IsProbabilityMeasure μ]

theorem contW : Continuous W :=
  continuous_const.sub (((continuous_const.mul continuous_id').div_const π).rpow_const
    fun _ => Or.inr (by norm_num : (0:ℝ) ≤ 13/10))

theorem contG : Continuous g := continuous_cos.mul (continuous_const.sub continuous_cos)

theorem contF : Continuous gain := by
  unfold gain
  exact ((continuous_sin.comp (continuous_id'.div_const 2)).mul
    (continuous_const.sub continuous_sin)).div
      (continuous_const.max (continuous_cos.comp (continuous_id'.div_const 2)))
      fun _ => (lt_max_of_lt_left (by norm_num : (0 : ℝ) < 0.95)).ne'

theorem intC {Y : Type*} [TopologicalSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    [CompactSpace Y] {ν : Measure Y} [IsFiniteMeasure ν] {f : Y → ℝ} (h : Continuous f) :
    Integrable f ν := h.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

theorem cont_left {f : ℝ → ℝ} (hf : Continuous f) (x : X) :
    Continuous (fun y : X => f (K.ang x y)) := by
  have h : Continuous (fun p : X × X => f (K.ang p.1 p.2)) := hf.comp K.continuous_ang
  exact h.comp (f := fun y : X => (x,y)) (continuous_const.prodMk continuous_id')

theorem cont_row {f : ℝ → ℝ} (hf : Continuous f) : Continuous (K.row f μ) := by
  unfold row
  have hc : Continuous (fun p : X × X => f (K.ang p.1 p.2)) := hf.comp K.continuous_ang
  obtain ⟨M, hM⟩ := (isCompact_univ (X := X × X)).exists_bound_of_continuousOn hc.continuousOn
  refine continuous_of_dominated (bound := fun _ => M) ?_ ?_ (integrable_const _) ?_
  · exact fun x => (cont_left (K := K) hf x).aestronglyMeasurable
  · exact fun x => Eventually.of_forall fun y => hM (x,y) (Set.mem_univ _)
  · refine Eventually.of_forall fun y => ?_
    exact hc.comp (f := fun x : X => (x,y)) (continuous_id'.prodMk continuous_const)

theorem W_mem (x y : X) : 0 ≤ W (K.ang x y) ∧ W (K.ang x y) ≤ 1 := by
  obtain ⟨h,h'⟩ := K.base_mem x y
  exact ⟨sub_nonneg.mpr (rpow_le_one h h' (by norm_num)), sub_le_self _ (rpow_nonneg h _)⟩

theorem W_zero : W 0 = 1 := by simp [W, Real.zero_rpow (by norm_num : (13/10 : ℝ) ≠ 0)]
theorem W_end : W (π/2) = 0 := by
  unfold W
  rw [show 2*(π/2)/π = 1 by field_simp, one_rpow, sub_self]

theorem W_bound {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ π/2) :
    W t ≤ max (cos t ^ 2) (0.95*cos t) := by
  rcases ht.eq_or_lt with h|h
  · rw [← h, W_zero, cos_zero, one_pow]; exact le_max_left .. 
  rcases ht'.eq_or_lt with k|k
  · rw [k, W_end, cos_pi_div_two]; norm_num
  exact (lemma2_thm t h k).1.le

theorem scalar {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ π/2) :
    cos t ^ 2 + 0.63*g t ≤ W t * (1+0.63*gain t) := by
  rcases ht.eq_or_lt with h|h
  · rw [← h, W_zero]; simp [g,gain]
  rcases ht'.eq_or_lt with k|k
  · rw [k, W_end]; simp [g]
  exact (lemma2_thm t h k).2.le

/-- The two branches of the maximum use the quadratic and linear estimates respectively. -/
theorem factor_W {t u R : ℝ} (ht : 0 < t) (ht' : t < π/2) (hu : 0 ≤ u) (hu' : u ≤ π/2)
    (hq : 2*tan (t/2)*(1-sin t)*cos u ^ 2 ≤ R)
    (hl : 2*sin (t/2)*(1-sin t)*cos u ≤ R) :
    2*gain t*W u ≤ R := by
  have hc : 0 < cos (t/2) := cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have hd : 0 < max 0.95 (cos (t/2)) := lt_max_of_lt_right hc
  have hb : 0 ≤ cos u := cos_nonneg_of_mem_Icc ⟨by linarith [pi_pos], hu'⟩
  have hs : 0 ≤ sin (t/2) := sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
  have hp := sub_nonneg.mpr (sin_le_one t)
  have hn : 0 ≤ 2*gain t := mul_nonneg (by norm_num) (gain_nonneg ht.le ht'.le)
  refine le_trans (mul_le_mul_of_nonneg_left (W_bound hu hu') hn) ?_
  rw [mul_max_of_nonneg _ _ hn]
  apply max_le
  · refine le_trans ?_ hq
    rw [tan_eq_sin_div_cos, gain]
    have H := div_le_div_of_nonneg_left (mul_nonneg hs hp) hc (le_max_right 0.95 (cos (t/2)))
    calc
      _ ≤ 2*(sin (t/2)*(1-sin t)/cos (t/2))*cos u ^ 2 :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left H (by norm_num)) (sq_nonneg _)
      _ = _ := by ring
  · refine le_trans ?_ hl
    have H := (le_div_iff₀ hd).mp (le_refl (gain t) :
      gain t ≤ sin (t/2)*(1-sin t)/max 0.95 (cos (t/2)))
    have H' := mul_le_mul_of_nonneg_left (le_max_left 0.95 (cos (t/2))) (gain_nonneg ht.le ht'.le)
    linarith only [mul_le_mul_of_nonneg_right (H'.trans H) hb]

set_option maxHeartbeats 900000 in
theorem pair_bound (hpair : K.Pair) {L : ℝ} (hL : ∀ x, L ≤ K.row W μ x) (x y : X) :
    2 * gain (K.ang x y) * L ≤ K.row g μ x + K.row g μ y := by
  have hg : ∀ x, 0 ≤ K.row g μ x := fun a =>
    integral_nonneg fun z => (g_mem (K.ang_nonneg a z) (K.ang_le a z)).1
  rcases (K.ang_nonneg x y).eq_or_lt with ht|ht
  · rw [← ht]; simpa [gain] using add_nonneg (hg x) (hg y)
  rcases (K.ang_le x y).eq_or_lt with h'|h'
  · rw [h']; simpa [gain] using add_nonneg (hg x) (hg y)
  obtain ⟨e, he⟩ := hpair x y ht h'
  have hi : ∀ (f : ℝ → ℝ), Continuous f → ∀ a : X, Integrable (fun z => f (K.ang a z)) μ :=
    fun _ hf a => intC (cont_left (K := K) hf a)
  refine le_trans (mul_le_mul_of_nonneg_left (hL e)
    (mul_nonneg (by norm_num) (gain_nonneg ht.le h'.le))) ?_
  unfold row
  rw [← integral_const_mul, ← integral_add (hi g contG x) (hi g contG y)]
  refine integral_mono ((hi W contW e).const_mul _) ((hi g contG x).add (hi g contG y)) fun z => ?_
  apply factor_W ht h' (K.ang_nonneg e z) (K.ang_le e z)
  · rw [K.cos_ang]; exact (he z).1
  · rw [K.cos_ang]; exact (he z).2

end ProjectiveAngle.Theorem1.Overlap
