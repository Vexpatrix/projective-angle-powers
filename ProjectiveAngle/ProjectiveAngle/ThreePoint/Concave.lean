import Mathlib

/-!
# Lemma 1, first step: concavity

§2, proof of Lemma 1: The function `v ↦ √v - v` is concave, so the left side is bounded below
by `2 max(ca, sb) - 2(c²a² + s²b²)`.

The two squared overlaps are `v± = c²a² + s²b² ± 2cs h` with `|h| ≤ ab`. Both lie between
`L = (ca - sb)²` and `U = (ca + sb)²` and add up to `L + U`, so concavity bounds the sum of
`√v - v` below by its value at the two extremes.
-/

namespace ProjectiveAngle.ThreePoint

/-- The concavity bound for `√v - v` at two points with the sum of two extremes. -/
theorem sqrt_add_sqrt_ge {L U p q : ℝ} (hL : 0 ≤ L) (hLU : L ≤ U) (hp1 : L ≤ p) (hp2 : p ≤ U)
    (hsum : p + q = L + U) : Real.sqrt L + Real.sqrt U ≤ Real.sqrt p + Real.sqrt q := by
  rcases hLU.lt_or_eq with hlt | heq
  · set lam := (U - p) / (U - L)
    have hd : 0 < U - L := by linarith
    have hl0 : 0 ≤ lam := div_nonneg (by linarith) hd.le
    have hl1 : lam ≤ 1 := (div_le_one hd).mpr (by linarith)
    have hpe : p = lam * L + (1 - lam) * U := by
      simp only [lam]; field_simp; ring
    have hqe : q = (1 - lam) * L + lam * U := by
      have : q = L + U - p := by linarith
      rw [this, hpe]; ring
    have hcon := Real.strictConcaveOn_sqrt.concaveOn
    have hL' : L ∈ Set.Ici (0 : ℝ) := hL
    have hU' : U ∈ Set.Ici (0 : ℝ) := le_trans hL hlt.le
    have h1 := hcon.2 hL' hU' hl0 (by linarith : 0 ≤ 1 - lam) (by ring)
    have h2 := hcon.2 hL' hU' (by linarith : 0 ≤ 1 - lam) hl0 (by ring)
    simp only [smul_eq_mul] at h1 h2
    rw [hpe, hqe]
    linarith
  · have hp : p = L := le_antisymm (heq ▸ hp2) hp1
    have hq : q = L := by rw [← heq] at hsum; linarith
    rw [hp, hq, ← heq]

/-- **Lemma 1, concavity step.** -/
theorem concave_step {c s a b h : ℝ} (hc : 0 ≤ c) (hs : 0 ≤ s) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hh : |h| ≤ a * b) :
    2 * max (c * a) (s * b) - 2 * (c ^ 2 * a ^ 2 + s ^ 2 * b ^ 2) ≤
      (Real.sqrt (c ^ 2 * a ^ 2 + s ^ 2 * b ^ 2 + 2 * c * s * h) -
          (c ^ 2 * a ^ 2 + s ^ 2 * b ^ 2 + 2 * c * s * h)) +
        (Real.sqrt (c ^ 2 * a ^ 2 + s ^ 2 * b ^ 2 - 2 * c * s * h) -
          (c ^ 2 * a ^ 2 + s ^ 2 * b ^ 2 - 2 * c * s * h)) := by
  have hcs : 0 ≤ c * s := mul_nonneg hc hs
  have hh1 := abs_le.mp hh
  have hk : c * s * |h| ≤ c * s * (a * b) := mul_le_mul_of_nonneg_left hh hcs
  have hk1 : -(c * s * (a * b)) ≤ c * s * h := by
    have := neg_abs_le h; nlinarith
  have hk2 : c * s * h ≤ c * s * (a * b) := by
    have := le_abs_self h; nlinarith
  have hroot := sqrt_add_sqrt_ge (L := (c * a - s * b) ^ 2) (U := (c * a + s * b) ^ 2)
    (p := c ^ 2 * a ^ 2 + s ^ 2 * b ^ 2 + 2 * c * s * h)
    (q := c ^ 2 * a ^ 2 + s ^ 2 * b ^ 2 - 2 * c * s * h) (sq_nonneg _)
    (by nlinarith [mul_nonneg (mul_nonneg hc ha) (mul_nonneg hs hb)]) (by nlinarith) (by nlinarith)
    (by ring)
  rw [Real.sqrt_sq_eq_abs, Real.sqrt_sq (by positivity)] at hroot
  have hmax : |c * a - s * b| + (c * a + s * b) = 2 * max (c * a) (s * b) := by
    rcases le_total (c * a) (s * b) with h' | h'
    · rw [abs_of_nonpos (by linarith), max_eq_right h']; ring
    · rw [abs_of_nonneg (by linarith), max_eq_left h']; ring
  linarith

end ProjectiveAngle.ThreePoint
