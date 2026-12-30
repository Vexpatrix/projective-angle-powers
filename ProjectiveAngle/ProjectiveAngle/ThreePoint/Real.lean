import ProjectiveAngle.ThreePoint.Factor

/-!
# Lemma 1 in real variables

With `t = θ(x, y) ∈ (0, π/2)`, `c = cos(t/2)`, `s = sin(t/2)`, and the overlaps
`v± = c²a² + s²b² ± 2cs h` of the third point (`a, b ≥ 0`, `a² + b² ≤ 1`, `|h| ≤ ab`), the sum
`g(θ(x, z)) + g(θ(y, z)) = (√v₊ - v₊) + (√v₋ - v₋)` satisfies both estimates of Lemma 1. The
geometric input (the existence of `a, b, h`) is supplied separately for each projective space.
-/

namespace ProjectiveAngle.ThreePoint

/-- The half-angle facts for `0 < t < π/2`. -/
theorem half_angle_facts {t : ℝ} (ht0 : 0 < t) (ht1 : t < Real.pi / 2) :
    0 < Real.sin (t / 2) ∧ Real.sin (t / 2) < Real.cos (t / 2) ∧
      Real.cos (t / 2) ^ 2 + Real.sin (t / 2) ^ 2 = 1 ∧
      Real.tan (t / 2) = Real.sin (t / 2) / Real.cos (t / 2) ∧
      Real.sin t = 2 * Real.sin (t / 2) * Real.cos (t / 2) := by
  have hs : 0 < Real.sin (t / 2) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hc : 0 < Real.cos (t / 2) := Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have hcs : Real.cos (t / 2) ^ 2 + Real.sin (t / 2) ^ 2 = 1 := by
    rw [add_comm]; exact Real.sin_sq_add_cos_sq _
  have hct : 0 < Real.cos t := Real.cos_pos_of_mem_Ioo ⟨by linarith, ht1⟩
  have hc2 : Real.cos t = Real.cos (t / 2) ^ 2 - Real.sin (t / 2) ^ 2 := by
    have := Real.cos_two_mul (t / 2)
    rw [show 2 * (t / 2) = t by ring] at this
    rw [this]; linarith
  have hlt : Real.sin (t / 2) < Real.cos (t / 2) := by nlinarith
  refine ⟨hs, hlt, hcs, Real.tan_eq_sin_div_cos _, ?_⟩
  rw [← Real.sin_two_mul]; congr 1; ring

/-- **Lemma 1** (real-variable form). -/
theorem three_point_real {t a b h : ℝ} (ht0 : 0 < t) (ht1 : t < Real.pi / 2) (ha : 0 ≤ a)
    (hb : 0 ≤ b) (hab : a ^ 2 + b ^ 2 ≤ 1) (hh : |h| ≤ a * b) :
    2 * Real.tan (t / 2) * (1 - Real.sin t) * b ^ 2 ≤
        (Real.sqrt (Real.cos (t / 2) ^ 2 * a ^ 2 + Real.sin (t / 2) ^ 2 * b ^ 2 +
            2 * Real.cos (t / 2) * Real.sin (t / 2) * h) -
          (Real.cos (t / 2) ^ 2 * a ^ 2 + Real.sin (t / 2) ^ 2 * b ^ 2 +
            2 * Real.cos (t / 2) * Real.sin (t / 2) * h)) +
        (Real.sqrt (Real.cos (t / 2) ^ 2 * a ^ 2 + Real.sin (t / 2) ^ 2 * b ^ 2 -
            2 * Real.cos (t / 2) * Real.sin (t / 2) * h) -
          (Real.cos (t / 2) ^ 2 * a ^ 2 + Real.sin (t / 2) ^ 2 * b ^ 2 -
            2 * Real.cos (t / 2) * Real.sin (t / 2) * h)) ∧
    2 * Real.sin (t / 2) * (1 - Real.sin t) * b ≤
        (Real.sqrt (Real.cos (t / 2) ^ 2 * a ^ 2 + Real.sin (t / 2) ^ 2 * b ^ 2 +
            2 * Real.cos (t / 2) * Real.sin (t / 2) * h) -
          (Real.cos (t / 2) ^ 2 * a ^ 2 + Real.sin (t / 2) ^ 2 * b ^ 2 +
            2 * Real.cos (t / 2) * Real.sin (t / 2) * h)) +
        (Real.sqrt (Real.cos (t / 2) ^ 2 * a ^ 2 + Real.sin (t / 2) ^ 2 * b ^ 2 -
            2 * Real.cos (t / 2) * Real.sin (t / 2) * h) -
          (Real.cos (t / 2) ^ 2 * a ^ 2 + Real.sin (t / 2) ^ 2 * b ^ 2 -
            2 * Real.cos (t / 2) * Real.sin (t / 2) * h)) := by
  obtain ⟨hs0, hsc, hcs, htan, hsin⟩ := half_angle_facts ht0 ht1
  have hconc := concave_step (c := Real.cos (t / 2)) (s := Real.sin (t / 2)) (hs0.trans hsc).le
    hs0.le ha hb hh
  rw [htan, hsin]
  obtain ⟨h2, h1⟩ := factor_step hs0 hsc hcs ha hb hab
  exact ⟨h2.trans hconc, h1.trans hconc⟩

end ProjectiveAngle.ThreePoint
