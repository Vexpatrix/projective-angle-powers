import ProjectiveAngle.Vectors.Basic

/-!
# Trace-one projections are rank one

Every trace-one projection `P` over `ℝ`, `ℂ`, `ℍ` is `v v*` for a unit vector `v`: the paper's
unit representatives of points. Take `v = P eⱼ / √Pⱼⱼ` with `Pⱼⱼ > 0`; then `P - v v*` is a
Hermitian idempotent of trace zero, hence zero.
-/

open Matrix

namespace ProjectiveAngle

open Scal

variable {F : Type*} [DivisionRing F] [StarRing F] [Algebra ℝ F] [RealPart F] [ProjScalar F]
  {m : ℕ}

local notation "re" => RealPart.re

/-- For a Hermitian idempotent `Q`, `Qⱼⱼ = Σₖ |Qⱼₖ|²`. -/
theorem diag_eq_of_idem {Q : Matrix (Fin m) (Fin m) F} (hH : Q.IsHermitian) (h2 : Q * Q = Q)
    (j : Fin m) : Q j j = algebraMap ℝ F (∑ k, nsq (Q j k)) := by
  have hs : ∀ a b, Q b a = star (Q a b) := fun a b => by
    have := congrFun (congrFun hH a) b
    rw [Matrix.conjTranspose_apply] at this; rw [← this, star_star]
  conv_lhs => rw [← h2]
  rw [Matrix.mul_apply, map_sum]
  exact Finset.sum_congr rfl fun k _ => by rw [hs j k]; exact mul_star (Q j k)

/-- For a Hermitian idempotent `Q`, `Re tr Q = Σⱼₖ |Qⱼₖ|²`. -/
theorem re_trace_eq_of_idem {Q : Matrix (Fin m) (Fin m) F} (hH : Q.IsHermitian)
    (h2 : Q * Q = Q) : re Q.trace = ∑ j, ∑ k, nsq (Q j k) := by
  simp only [Matrix.trace, Matrix.diag, re_sum, diag_eq_of_idem hH h2, ProjScalar.re_algebraMap]

/-- **Unit representatives**: every point of the projective space is `v v*` for a unit `v`. -/
theorem exists_unit_vproj {P : Matrix (Fin m) (Fin m) F} (hH : P.IsHermitian) (h2 : P * P = P)
    (h1 : re P.trace = 1) : ∃ v : Fin m → F, ip v v = 1 ∧ vproj v = P := by
  have hs : ∀ a b, P b a = star (P a b) := fun a b => by
    have := congrFun (congrFun hH a) b
    rw [Matrix.conjTranspose_apply] at this; rw [← this, star_star]
  -- a diagonal entry with `Pⱼⱼ > 0`
  rw [re_trace_eq_of_idem hH h2] at h1
  obtain ⟨j, hj⟩ : ∃ j, 0 < ∑ k, nsq (P j k) := by
    by_contra hcon; push Not at hcon
    have : ∑ j, ∑ k, nsq (P j k) ≤ 0 := Finset.sum_nonpos fun j _ => hcon j
    linarith
  set d := ∑ k, nsq (P j k)
  set r := 1 / Real.sqrt d
  have hr2 : r ^ 2 * d = 1 := by
    simp only [r]; rw [div_pow, Real.sq_sqrt hj.le]; field_simp
  set v : Fin m → F := fun i => P i j * algebraMap ℝ F r
  have hcol : ∑ i, nsq (P i j) = d := Finset.sum_congr rfl fun i _ => by rw [hs, nsq_star]
  have hv : ip v v = 1 := by
    have : ∀ i, star (v i) * v i = algebraMap ℝ F (r ^ 2 * nsq (P i j)) := fun i => by
      simp only [v, StarMul.star_mul, ProjScalar.star_algebraMap]
      rw [show algebraMap ℝ F r * star (P i j) * (P i j * algebraMap ℝ F r) =
          algebraMap ℝ F r * (star (P i j) * P i j) * algebraMap ℝ F r by simp only [mul_assoc],
        star_mul_self', ← map_mul, ← map_mul]
      congr 1; ring
    unfold ip
    simp only [this, ← map_sum, ← Finset.mul_sum, hcol, hr2, map_one]
  refine ⟨v, hv, ?_⟩
  -- `Q = P - v v*` is a Hermitian idempotent of trace zero
  set V := vproj v
  have hPV : P * V = V := by
    ext i k
    simp only [V, vproj, Matrix.mul_apply, Matrix.of_apply, v]
    calc ∑ l, P i l * (P l j * algebraMap ℝ F r * star (P k j * algebraMap ℝ F r))
        = (∑ l, P i l * P l j) * (algebraMap ℝ F r * star (P k j * algebraMap ℝ F r)) := by
          rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun l _ => by simp only [mul_assoc]
      _ = P i j * algebraMap ℝ F r * star (P k j * algebraMap ℝ F r) := by
          rw [← Matrix.mul_apply, h2, mul_assoc]
  have hVP : V * P = V := by
    have := congrArg Matrix.conjTranspose hPV
    rwa [Matrix.conjTranspose_mul, hH, (vproj_isHermitian v)] at this
  have hVV : V * V = V := vproj_mul_self hv
  set Q := P - V
  have hQH : Q.IsHermitian := hH.sub (vproj_isHermitian v)
  have hQ2 : Q * Q = Q := by
    simp only [Q, sub_mul, mul_sub, h2, hPV, hVP, hVV]; abel
  have htrV : re V.trace = 1 := (vproj_mem hv).2.2
  have htrQ : re Q.trace = 0 := by
    have hP1 : re P.trace = 1 := by rw [re_trace_eq_of_idem hH h2]; exact h1
    rw [Matrix.trace_sub, re_sub, hP1, htrV, sub_self]
  rw [re_trace_eq_of_idem hQH hQ2] at htrQ
  have hzero : ∀ a b, Q a b = 0 := by
    intro a b
    have hall := (Finset.sum_eq_zero_iff_of_nonneg fun j _ =>
      Finset.sum_nonneg fun k _ => nsq_nonneg (Q j k)).mp htrQ a (Finset.mem_univ a)
    have := (Finset.sum_eq_zero_iff_of_nonneg fun k _ => nsq_nonneg (Q a k)).mp hall b
      (Finset.mem_univ b)
    exact nsq_eq_zero this
  have : Q = 0 := by ext a b; exact hzero a b
  exact (sub_eq_zero.mp this).symm

end ProjectiveAngle
