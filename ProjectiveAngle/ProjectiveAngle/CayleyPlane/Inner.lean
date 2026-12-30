import ProjectiveAngle.CayleyPlane.Link

/-!
# The trace inner product of `h₃(𝕆)` in real coordinates

`h₃(𝕆)` has `27` real coordinates (`toVec`), and the trace inner product is the weighted dot
product `inner X Y = Σₖ wₖ Xₖ Yₖ` with weights `1` on the diagonal and `2` off it. Hence `inner`
is symmetric, bilinear and positive definite; `inner 1 X = tr X`; every automorphism fixes `1`.
-/

open Quaternion

namespace ProjectiveAngle

open Octonion

namespace H3

/-- The `27` real coordinates. -/
def toVec (X : H3) : Fin 27 → ℝ :=
  ![X.a1, X.a2, X.a3,
    X.x1.fst.re, X.x1.fst.imI, X.x1.fst.imJ, X.x1.fst.imK,
    X.x1.snd.re, X.x1.snd.imI, X.x1.snd.imJ, X.x1.snd.imK,
    X.x2.fst.re, X.x2.fst.imI, X.x2.fst.imJ, X.x2.fst.imK,
    X.x2.snd.re, X.x2.snd.imI, X.x2.snd.imJ, X.x2.snd.imK,
    X.x3.fst.re, X.x3.fst.imI, X.x3.fst.imJ, X.x3.fst.imK,
    X.x3.snd.re, X.x3.snd.imI, X.x3.snd.imJ, X.x3.snd.imK]

/-- The element with given coordinates. -/
def ofVec (v : Fin 27 → ℝ) : H3 :=
  ⟨v 0, v 1, v 2, ⟨⟨v 3, v 4, v 5, v 6⟩, ⟨v 7, v 8, v 9, v 10⟩⟩,
    ⟨⟨v 11, v 12, v 13, v 14⟩, ⟨v 15, v 16, v 17, v 18⟩⟩,
    ⟨⟨v 19, v 20, v 21, v 22⟩, ⟨v 23, v 24, v 25, v 26⟩⟩⟩

theorem toVec_ofVec (v : Fin 27 → ℝ) : toVec (ofVec v) = v := by
  funext k; fin_cases k <;> rfl

theorem ofVec_toVec (X : H3) : ofVec (toVec X) = X := rfl

theorem toVec_injective : Function.Injective toVec := fun X Y h => by
  rw [← ofVec_toVec X, ← ofVec_toVec Y, h]

/-- The weights `1` (diagonal) and `2` (off-diagonal). -/
def wt : Fin 27 → ℝ := fun k => if k.val < 3 then 1 else 2

theorem wt_pos (k : Fin 27) : 0 < wt k := by unfold wt; split_ifs <;> norm_num

/-- **`inner X Y = Σₖ wₖ Xₖ Yₖ`.** -/
theorem inner_eq_sum (X Y : H3) : inner X Y = ∑ k, wt k * toVec X k * toVec Y k := by
  simp only [inner, oinner, Octonion.re, Fin.sum_univ_succ, Fin.sum_univ_zero, toVec, wt]
  octo_simp
  simp
  ring

theorem toVec_add (X Y : H3) : toVec (X + Y) = toVec X + toVec Y := by
  funext k; fin_cases k <;> simp [toVec]

theorem toVec_smul (r : ℝ) (X : H3) : toVec (r • X) = r • toVec X := by
  funext k; fin_cases k <;> simp [toVec, Octonion.smul_fst, Octonion.smul_snd]

theorem toVec_sub (X Y : H3) : toVec (X - Y) = toVec X - toVec Y := by
  funext k; fin_cases k <;> simp [toVec]

theorem inner_comm (X Y : H3) : inner X Y = inner Y X := by
  rw [inner_eq_sum, inner_eq_sum]
  exact Finset.sum_congr rfl fun k _ => by ring

theorem inner_add_left (X Y Z : H3) : inner (X + Y) Z = inner X Z + inner Y Z := by
  simp only [inner_eq_sum, toVec_add, Pi.add_apply, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun k _ => by ring

theorem inner_sub_left (X Y Z : H3) : inner (X - Y) Z = inner X Z - inner Y Z := by
  simp only [inner_eq_sum, toVec_sub, Pi.sub_apply, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun k _ => by ring

theorem inner_smul_left (r : ℝ) (X Z : H3) : inner (r • X) Z = r * inner X Z := by
  simp only [inner_eq_sum, toVec_smul, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ => by ring

theorem inner_self_nonneg (X : H3) : 0 ≤ inner X X := by
  rw [inner_eq_sum]
  exact Finset.sum_nonneg fun k _ => by
    have := wt_pos k; nlinarith [sq_nonneg (toVec X k)]

theorem eq_zero_of_inner_self {X : H3} (h : inner X X = 0) : X = 0 := by
  rw [inner_eq_sum] at h
  have hk : ∀ k, toVec X k = 0 := by
    intro k
    have h0 := (Finset.sum_eq_zero_iff_of_nonneg fun k _ => by
      have := wt_pos k; nlinarith [sq_nonneg (toVec X k)]).mp h k (Finset.mem_univ k)
    have := wt_pos k
    have : toVec X k * toVec X k = 0 := by
      rcases mul_eq_zero.mp (by linarith [h0] : wt k * (toVec X k * toVec X k) = 0) with h | h
      · linarith
      · exact h
    exact mul_self_eq_zero.mp this
  apply toVec_injective
  funext k
  rw [hk k]
  fin_cases k <;> rfl

theorem inner_one (X : H3) : inner one X = tr X := by
  simp only [inner, oinner, one, tr, Octonion.re]
  octo_simp
  ring

/-- **Two points with `tr(XY) = 1` are equal**: `|X - Y|² = 1 - 2 + 1 = 0`. -/
theorem eq_of_inner_one {X Y : H3} (hX : IsPoint X) (hY : IsPoint Y) (h : inner X Y = 1) :
    X = Y := by
  have hXX : inner X X = 1 := by
    rw [← re_trace_toMatrix_mul, toMatrix_mul_self, hX.1, re_trace_toMatrix, hX.2]
  have hYY : inner Y Y = 1 := by
    rw [← re_trace_toMatrix_mul, toMatrix_mul_self, hY.1, re_trace_toMatrix, hY.2]
  have : inner (X - Y) (X - Y) = 0 := by
    rw [inner_sub_left, inner_comm X (X - Y), inner_comm Y (X - Y), inner_sub_left,
      inner_sub_left, hXX, hYY, inner_comm Y X, h]
    ring
  exact sub_eq_zero.mp (eq_zero_of_inner_self this)

/-- **Every automorphism fixes `1`**: `inner (g 1) (g X) = tr X = tr (g X) = inner 1 (g X)`. -/
theorem Aut.map_one (g : Aut) : g one = one := by
  have h : ∀ Z, inner (g one - one) Z = 0 := by
    intro Z
    have := g.map_inner one (g.symm Z)
    rw [Aut.apply_symm_apply, inner_one] at this
    rw [inner_sub_left, this, inner_one]
    have := g.map_tr (g.symm Z)
    rw [Aut.apply_symm_apply] at this
    rw [this]; ring
  exact sub_eq_zero.mp (eq_zero_of_inner_self (h _))

end H3

end ProjectiveAngle
