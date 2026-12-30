import Mathlib

/-!
# Proposition 1: the kernel estimates

§5, proof of Proposition 1: For `x → p`, `x ≠ p`, the quotient
`(d(x,y)^λ - d(p,y)^λ)/d(x,p)^λ` is bounded in absolute value by one, by the triangle inequality
and subadditivity of `t^λ`. It tends to zero for every `y ≠ p`, since the numerator is
`O_y(d(x,p))`.
-/

open Filter Topology

namespace ProjectiveAngle.Prop1

variable {X : Type*} [MetricSpace X] {lam : ℝ}

/-- `|d(x,y)^λ - d(p,y)^λ| ≤ d(x,p)^λ`: triangle inequality and subadditivity of `t^λ`. -/
theorem abs_rpow_dist_sub_le (hl0 : 0 < lam) (hl1 : lam ≤ 1) (x y p : X) :
    |dist x y ^ lam - dist p y ^ lam| ≤ dist x p ^ lam := by
  have sub : ∀ a b c : X, dist a b ^ lam ≤ dist a c ^ lam + dist c b ^ lam := fun a b c =>
    (Real.rpow_le_rpow dist_nonneg (dist_triangle a c b) hl0.le).trans
      (Real.rpow_add_le_add_rpow dist_nonneg dist_nonneg hl0.le hl1)
  rw [abs_le]
  constructor
  · have := sub p y x; rw [dist_comm p x] at this; linarith
  · have := sub x y p; linarith

/-- The tangent-line bound of the concave `t^λ` (Bernoulli): `a^λ - b^λ ≤ λ b^(λ-1) (a - b)`. -/
theorem rpow_sub_rpow_le (hl0 : 0 ≤ lam) (hl1 : lam ≤ 1) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 < b) :
    a ^ lam - b ^ lam ≤ lam * b ^ (lam - 1) * (a - b) := by
  have hs : -1 ≤ (a - b) / b := by rw [le_div_iff₀ hb]; linarith
  have hB := rpow_one_add_le_one_add_mul_self hs hl0 hl1
  have e : 1 + (a - b) / b = a / b := by field_simp; ring
  rw [e, Real.div_rpow ha hb.le, div_le_iff₀ (Real.rpow_pos_of_pos hb _)] at hB
  have e2 : b ^ (lam - 1) * b = b ^ lam := by
    rw [Real.rpow_sub_one hb.ne']; field_simp
  calc a ^ lam - b ^ lam ≤ (1 + lam * ((a - b) / b)) * b ^ lam - b ^ lam := by linarith
    _ = lam * (b ^ (lam - 1) * b) * ((a - b) / b) := by rw [e2]; ring
    _ = lam * b ^ (lam - 1) * (a - b) := by field_simp

/-- It tends to zero for every `y ≠ p`, since the numerator is `O_y(d(x,p))`. -/
theorem tendsto_quotient (hl0 : 0 < lam) (hl1 : lam < 1) {p y : X} (hy : y ≠ p) :
    Tendsto (fun x => (dist x y ^ lam - dist p y ^ lam) / dist x p ^ lam) (𝓝[≠] p) (𝓝 0) := by
  set b := dist p y
  have hb : 0 < b := dist_pos.mpr (Ne.symm hy)
  set C := lam * (b / 2) ^ (lam - 1)
  -- `|quotient| ≤ C d(x,p)^(1-λ)` once `d(x,p) < b/2`
  have hbound : ∀ᶠ x in 𝓝[≠] p,
      |(dist x y ^ lam - dist p y ^ lam) / dist x p ^ lam| ≤ C * dist x p ^ (1 - lam) := by
    have hnear : ∀ᶠ x in 𝓝[≠] p, dist x p < b / 2 :=
      nhdsWithin_le_nhds (Metric.ball_mem_nhds p (by linarith))
    filter_upwards [hnear, self_mem_nhdsWithin] with x hx hxp
    have hd : 0 < dist x p := dist_pos.mpr hxp
    set a := dist x y
    have ha : b / 2 ≤ a := by
      have := dist_triangle p x y; rw [dist_comm p x] at this; linarith
    have hab : |a - b| ≤ dist x p := by
      rw [abs_le]; constructor
      · have := dist_triangle p x y; rw [dist_comm p x] at this; linarith
      · have := dist_triangle x p y; linarith
    have hmono : ∀ z : ℝ, b / 2 ≤ z → z ^ (lam - 1) ≤ (b / 2) ^ (lam - 1) := fun z hz =>
      Real.rpow_le_rpow_of_nonpos (by linarith) hz (by linarith)
    have h1 := rpow_sub_rpow_le hl0.le hl1.le (le_trans (by linarith) ha) hb
    have h2 := rpow_sub_rpow_le hl0.le hl1.le hb.le (lt_of_lt_of_le (by linarith) ha)
    have hC0 : 0 ≤ C := by positivity
    have hnum : |a ^ lam - b ^ lam| ≤ C * dist x p := by
      rw [abs_le]; constructor
      · -- `b^λ - a^λ ≤ C d(x,p)`
        rcases le_total b a with hba | hba
        · have : b ^ lam ≤ a ^ lam := Real.rpow_le_rpow hb.le hba hl0.le
          nlinarith [mul_nonneg hC0 hd.le]
        · have h3 : lam * a ^ (lam - 1) * (b - a) ≤ C * dist x p := by
            calc lam * a ^ (lam - 1) * (b - a) ≤ lam * (b / 2) ^ (lam - 1) * (b - a) :=
                  mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hmono a ha) hl0.le)
                    (by linarith)
              _ ≤ C * dist x p := mul_le_mul_of_nonneg_left (by linarith [abs_le.mp hab]) hC0
          linarith
      · -- `a^λ - b^λ ≤ C d(x,p)`
        rcases le_total a b with hab' | hab'
        · have : a ^ lam ≤ b ^ lam := Real.rpow_le_rpow (by linarith) hab' hl0.le
          nlinarith [mul_nonneg hC0 hd.le]
        · calc a ^ lam - b ^ lam ≤ lam * b ^ (lam - 1) * (a - b) := h1
            _ ≤ lam * (b / 2) ^ (lam - 1) * (a - b) :=
                mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hmono b (by linarith))
                  hl0.le) (by linarith)
            _ ≤ C * dist x p := mul_le_mul_of_nonneg_left (by linarith [abs_le.mp hab]) hC0
    rw [abs_div, abs_of_pos (Real.rpow_pos_of_pos hd _), div_le_iff₀ (Real.rpow_pos_of_pos hd _),
      mul_assoc, ← Real.rpow_add hd, show 1 - lam + lam = 1 by ring, Real.rpow_one]
    exact hnum
  have hlim : Tendsto (fun x => C * dist x p ^ (1 - lam)) (𝓝[≠] p) (𝓝 0) := by
    have : Tendsto (fun x => dist x p ^ (1 - lam)) (𝓝 p) (𝓝 (dist p p ^ (1 - lam))) :=
      ((continuous_id.dist continuous_const).rpow_const fun _ => Or.inr (by linarith)).tendsto p
    rw [dist_self, Real.zero_rpow (by linarith)] at this
    simpa using (this.mono_left nhdsWithin_le_nhds).const_mul C
  exact squeeze_zero_norm' (hbound.mono fun x hx => by rwa [Real.norm_eq_abs]) hlim

end ProjectiveAngle.Prop1
