import ProjectiveAngle.Statements
import ProjectiveAngle.Interval.Data

/-!
# §4. Two comparisons at 13/10

Treat y ≤ 1/100 and y ≥ 99/100 analytically. The closed grid fills the middle,
including both seams. No step divides by y or 1-y at an endpoint.
-/

open Real

namespace ProjectiveAngle

theorem gain_nonneg {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ π/2) : 0 ≤ gain t :=
  div_nonneg (mul_nonneg (sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith))
    (sub_nonneg.mpr (sin_le_one _))) (le_max_of_le_left (by norm_num))

namespace Interval

theorem small {y t : ℝ} (hy : 0 < y) (hy' : y ≤ 1/100) (he : t = π/2*y) :
    1 - y ^ (13/10 : ℝ) < max (cos t ^ 2) (0.95*cos t) ∧
    cos t ^ 2 + 0.63*g t < (1-y ^ (13/10 : ℝ))*(1+0.63*gain t) := by
  have ht : 1.5*y ≤ t := by rw [he]; nlinarith [pi_gt_three]
  have ht' : t ≤ 1.6*y := by rw [he]; nlinarith [pi_lt_d2]
  have h0 : 0 ≤ t := by linarith
  have h2 : t^2 ≤ 0.03*y := by nlinarith [pow_le_pow_left₀ h0 ht' 2]
  have hpow : y ^ (13/10 : ℝ) ≤ 0.26*y := by
    have H := (rpowOK_sound (p := 3) (q := 10) (y := 1/100) (YL := 0) (YU := 26/100)
      (by decide) (by decide +kernel)).2
    norm_num at H
    have h3 : y ^ (3/10 : ℝ) ≤ 0.26 :=
      (rpow_le_rpow hy.le hy' (by norm_num : (0 : ℝ) ≤ 3/10)).trans (by linarith)
    rw [show (13/10 : ℝ) = 3/10+1 by norm_num, rpow_add_one hy.ne']
    exact mul_le_mul_of_nonneg_right h3 hy.le
  have hlo : t^2 < y ^ (13/10 : ℝ) := by
    have hs : y^(1/2 : ℝ) ≤ 1/10 := by
      rw [← sqrt_eq_rpow]
      exact (sqrt_le_iff.mpr ⟨by norm_num, by linarith⟩)
    have h4 : (3 : ℝ)*y^2 < y ^ (3/2 : ℝ) := by
      have h5 : y^2 = y^(3/2 : ℝ)*y^(1/2 : ℝ) := by
        rw [← rpow_add hy, show (3/2 : ℝ)+1/2 = (2 : ℕ) by norm_num, rpow_natCast]
      rw [h5]
      nlinarith [rpow_pos_of_pos hy (3/2 : ℝ)]
    exact lt_of_le_of_lt (by nlinarith [pow_le_pow_left₀ h0 ht' 2] : t^2 ≤ 3*y^2)
      (h4.trans_le (rpow_le_rpow_of_exponent_ge hy (by linarith) (by norm_num)))
  have hg : 0.68*y ≤ gain t := by
    have hs : 0.7*y ≤ sin (t/2) := by
      have hu : (t/2)^3 ≤ t/2 * 0.01 := by
        nlinarith [mul_nonneg h0 (show 0 ≤ 0.01 - (t/2)^2 by nlinarith)]
      linarith [sin_ge_sub_cube (x := t/2) (by linarith)]
    have hd : 0 < max 0.95 (cos (t/2)) := lt_max_of_lt_left (by norm_num)
    rw [gain, le_div_iff₀ hd]
    have hbound : max 0.95 (cos (t/2)) ≤ 1 := max_le (by norm_num) (cos_le_one _)
    have hs' : (0.98 : ℝ) ≤ 1 - sin t := by linarith [sin_le h0]
    linarith [mul_le_mul hs hs' (by norm_num) (by linarith),
      mul_le_mul_of_nonneg_left hbound hy.le]
  constructor
  · apply lt_of_lt_of_le _ (le_max_left ..)
    nlinarith [sin_sq_add_cos_sq t, sin_le h0, sin_nonneg_of_nonneg_of_le_pi h0
      (by linarith [pi_gt_three])]
  · have hC : cos t ^ 2 + 0.63*g t ≤ 1 := by
      unfold g
      linarith [cos_sq_le_one t, cos_le_one t]
    have hw : 0.99 ≤ 1-y ^ (13/10 : ℝ) := by linarith
    linarith [mul_le_mul hw hg (by positivity) (by linarith)]

theorem large {y t : ℝ} (hy : 99/100 ≤ y) (hy' : y < 1) (he : t = π/2*y) :
    1 - y ^ (13/10 : ℝ) < max (cos t ^ 2) (0.95*cos t) ∧
    cos t ^ 2 + 0.63*g t < (1-y ^ (13/10 : ℝ))*(1+0.63*gain t) := by
  have h0 : 0 < y := by linarith
  have h1 : 1 ≤ (13/10 : ℝ) := by norm_num
  have hl : 1.28*(1-y) ≤ 1-y ^ (13/10 : ℝ) := by
    have hd : HasDerivAt (fun x : ℝ => x ^ (13/10 : ℝ))
        ((13/10 : ℝ) * y ^ ((13/10 : ℝ)-1)) y := hasDerivAt_rpow_const (Or.inl h0.ne')
    have hs := (convexOn_rpow h1).le_slope_of_hasDerivAt (Set.mem_Ici.mpr h0.le)
      (Set.mem_Ici.mpr zero_le_one) hy' hd
    rw [slope_def_field, one_rpow, le_div_iff₀ (by linarith)] at hs
    have hm : y ≤ y ^ ((13/10 : ℝ)-1) := by
      simpa using rpow_le_rpow_of_exponent_ge h0 hy'.le (by norm_num : (13/10 : ℝ)-1 ≤ 1)
    linarith [mul_le_mul_of_nonneg_right (hy.trans hm) (sub_nonneg.mpr hy'.le)]
  have hu : 1-y ^ (13/10 : ℝ) ≤ 1.3*(1-y) := by
    have hd : HasDerivAt (fun x : ℝ => x ^ (13/10 : ℝ))
        ((13/10 : ℝ) * (1:ℝ) ^ ((13/10 : ℝ)-1)) 1 := hasDerivAt_rpow_const (Or.inl one_ne_zero)
    have hs := (convexOn_rpow h1).slope_le_of_hasDerivAt (Set.mem_Ici.mpr h0.le)
      (Set.mem_Ici.mpr zero_le_one) hy' hd
    rw [slope_def_field, one_rpow, one_rpow, div_le_iff₀ (by linarith)] at hs
    linarith
  let z := π/2-t
  have hz : 1.5*(1-y) ≤ z := by unfold z; rw [he]; nlinarith [pi_gt_three]
  have hz' : z ≤ 1.6*(1-y) := by unfold z; rw [he]; nlinarith [pi_lt_d2]
  have hz0 : 0 ≤ z := by linarith
  have hcos : cos t = sin z := (sin_pi_div_two_sub t).symm
  have hc : 1.4*(1-y) ≤ cos t := by
    have h3 : z^3 ≤ 0.01*z := by
      nlinarith [mul_nonneg hz0 (show 0 ≤ 0.01-z^2 by nlinarith)]
    rw [hcos]; linarith [sin_ge_sub_cube hz0]
  have hc' : cos t ≤ 1.6*(1-y) := by rw [hcos]; linarith [sin_le hz0]
  constructor
  · exact lt_of_lt_of_le (by linarith : 1-y ^ (13/10 : ℝ) < 0.95*cos t) (le_max_right ..)
  · have hsq : cos t ^ 2 ≤ 0.03*(1-y) := by nlinarith [pow_le_pow_left₀ (by linarith : 0 ≤ cos t) hc' 2]
    have hg := gain_nonneg (show 0 ≤ t by rw [he]; positivity) (show t ≤ π/2 by unfold z at hz0; linarith)
    unfold g
    linarith [mul_nonneg (show 0 ≤ 1-y ^ (13/10 : ℝ) by linarith) hg]

end Interval

theorem lemma2_thm : Statements.lemma2 := by
  intro t ht ht'
  let y := 2*t/π
  have hy : 0 < y := by unfold y; positivity
  have hy' : y < 1 := (div_lt_one pi_pos).mpr (by linarith)
  have he : t = π/2*y := by unfold y; field_simp
  by_cases h : y ≤ 1/100
  · exact Interval.small hy h he
  by_cases h' : 99/100 ≤ y
  · exact Interval.large h' hy' he
  have hm := Interval.middle y (by push_cast; linarith) (by push_cast; linarith)
  have hs : 1 - 2 * sin (t/2)^2 = cos t := by
    rw [← cos_two_mul_eq_one_sub (t/2), show 2*(t/2)=t by ring]
  have hc : 2*sin (t/2)*cos (t/2) = sin t := by rw [← sin_two_mul]; ring_nf
  change 0 < Interval.margin _ _ (min _ 1) at hm
  push_cast at hm
  rw [min_eq_left (rpow_le_one hy.le hy'.le (by norm_num : (0:ℝ) ≤ 13/10)),
      show π*y/4 = t/2 by linarith, Interval.margin] at hm
  rw [hs, hc, lt_min_iff, sub_pos, sub_pos] at hm
  refine ⟨hm.1, ?_⟩
  unfold W gain g
  change _ < (1-y ^ (13/10 : ℝ))*_
  linarith only [hm.2]

end ProjectiveAngle
