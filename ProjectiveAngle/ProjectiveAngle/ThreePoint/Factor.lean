import ProjectiveAngle.ThreePoint.Concave

/-!
# §2. The two estimates meet at b = c

Below c the linear bound is stronger. Above c the quadratic bound is stronger.
The two factorizations avoid both differentiation and a polynomial sign test.
-/

namespace ProjectiveAngle.ThreePoint

theorem factor_step {s c a b : ℝ} (hs : 0 < s) (hsc : s < c) (hcs : c ^ 2 + s ^ 2 = 1)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a ^ 2 + b ^ 2 ≤ 1) :
    2 * (s / c) * (1 - 2 * s * c) * b ^ 2 ≤
      2 * max (c * a) (s * b) - 2 * (c ^ 2 * a ^ 2 + s ^ 2 * b ^ 2) ∧
    2 * s * (1 - 2 * s * c) * b ≤
      2 * max (c * a) (s * b) - 2 * (c ^ 2 * a ^ 2 + s ^ 2 * b ^ 2) := by
  have hc := hs.trans hsc
  have hp : 0 ≤ 2 * s * (1 - 2 * s * c) * b :=
    mul_nonneg (mul_nonneg (by positivity) (by nlinarith [sq_nonneg (c-s)])) hb
  have he : 2 * (s / c) * (1 - 2 * s * c) * b ^ 2 =
      2 * s * (1 - 2 * s * c) * b * b / c := by ring
  rw [he]
  rcases le_total b c with h | h
  · suffices hlin : 2 * s * (1 - 2 * s * c) * b ≤
        2 * max (c * a) (s * b) - 2 * (c ^ 2 * a ^ 2 + s ^ 2 * b ^ 2) from
      ⟨((div_le_iff₀ hc).mpr (mul_le_mul_of_nonneg_left h hp)).trans hlin, hlin⟩
    have hvc : s * b ≤ s * c := mul_le_mul_of_nonneg_left h hs.le
    have hrest := mul_nonneg (show 0 ≤ s * b by positivity) (sub_nonneg.mpr hvc)
    rcases le_total (c*a) (s*b) with hu | hu
    · rw [max_eq_right hu]
      linarith only [hrest, pow_le_pow_left₀ (show 0 ≤ c*a by positivity) hu 2]
    · rw [max_eq_left hu]
      have hsum : c*a + s*b ≤ 1 := by
        nlinarith [sq_nonneg (a-c), sq_nonneg (b-s)]
      linarith only [hrest, mul_nonneg (sub_nonneg.mpr hu) (sub_nonneg.mpr hsum)]
  · suffices hquad : 2 * s * (1 - 2 * s * c) * b * b / c ≤
        2 * max (c * a) (s * b) - 2 * (c ^ 2 * a ^ 2 + s ^ 2 * b ^ 2) from
      ⟨hquad, ((le_div_iff₀ hc).mpr (mul_le_mul_of_nonneg_left h hp)).trans hquad⟩
    rw [div_le_iff₀ hc]
    have hfac := mul_nonneg (sub_nonneg.mpr h)
      (add_nonneg (mul_nonneg (sub_nonneg.mpr hsc.le) hb) (sq_nonneg c))
    have hrem := mul_le_mul_of_nonneg_left hab (show 0 ≤ c ^ 3 by positivity)
    have hmax := mul_le_mul_of_nonneg_left (le_max_right (c*a) (s*b)) hc.le
    linarith only [hfac, hrem, hmax, congrArg (fun x : ℝ => c*b^2*x) hcs]

end ProjectiveAngle.ThreePoint

