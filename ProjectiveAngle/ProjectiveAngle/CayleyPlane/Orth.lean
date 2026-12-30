import ProjectiveAngle.CayleyPlane.Auto

/-!
# Conjugation by real orthogonal matrices

For a real orthogonal `3 × 3` matrix `R`, the map `X ↦ R X Rᵀ` is an automorphism of `h₃(𝕆)`.
Real scalars pass through octonion products, `(r a)(s b) = (r s)(a b)`, so
`(R P Rᵀ)(R Q Rᵀ) = R (P Q) Rᵀ` follows from `Rᵀ R = 1` without any associativity of octonion
matrices.
-/

open Quaternion Finset

namespace ProjectiveAngle

open Octonion

namespace H3

noncomputable section

/-- `R P Rᵀ` for a real matrix `R` and an octonion matrix `P`. -/
def rconj (R : Matrix (Fin 3) (Fin 3) ℝ) (P : Matrix (Fin 3) (Fin 3) Octonion) :
    Matrix (Fin 3) (Fin 3) Octonion :=
  fun i j => ∑ a, ∑ b, (R i a * R j b) • P a b

/-- Reorder five sums over `Fin 3`. -/
theorem sum_reorder {M : Type*} [AddCommMonoid M] (f : Fin 3 → Fin 3 → Fin 3 → Fin 3 → Fin 3 → M) :
    ∑ j, ∑ c, ∑ d, ∑ a, ∑ b, f j c d a b = ∑ a, ∑ d, ∑ b, ∑ c, ∑ j, f j c d a b := by
  simp only [Fin.sum_univ_three]
  abel

theorem rconj_mul {R : Matrix (Fin 3) (Fin 3) ℝ} (hR : R.transpose * R = 1)
    (P Q : Matrix (Fin 3) (Fin 3) Octonion) : rconj R P * rconj R Q = rconj R (P * Q) := by
  have hδ : ∀ b c, ∑ j, R j b * R j c = if b = c then 1 else 0 := by
    intro b c
    have := congrFun (congrFun hR b) c
    simpa [Matrix.mul_apply, Matrix.one_apply] using this
  apply Matrix.ext
  intro i k
  simp only [rconj, Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum, smul_mul', mul_smul',
    smul_smul]
  rw [sum_reorder (fun j c d a b => (R j c * R k d * (R i a * R j b)) • (P a b * Q c d))]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun d _ => ?_
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  have e : ∀ c, ∑ j, (R j c * R k d * (R i a * R j b)) • (P a b * Q c d) =
      (∑ j, R j b * R j c) • ((R i a * R k d) • (P a b * Q c d)) := by
    intro c
    rw [Finset.sum_smul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [smul_smul]
    congr 1
    ring
  simp only [e, hδ, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]

theorem star_sum' {ι : Type*} (s : Finset ι) (f : ι → Octonion) :
    star (∑ i ∈ s, f i) = ∑ i ∈ s, star (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; octo_ring
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, star_add', ih]

theorem rconj_isHermitian (R : Matrix (Fin 3) (Fin 3) ℝ) {P : Matrix (Fin 3) (Fin 3) Octonion}
    (hP : P.IsHermitian) : (rconj R P).IsHermitian := by
  have hs : ∀ a b, star (P b a) = P a b := fun a b => by
    have := congrFun (congrFun hP a) b
    simpa [Matrix.conjTranspose_apply] using this
  apply Matrix.ext
  intro i j
  rw [Matrix.conjTranspose_apply]
  simp only [rconj, star_sum', star_smul', hs]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  rw [mul_comm]

theorem re_trace_rconj {R : Matrix (Fin 3) (Fin 3) ℝ} (hR : R.transpose * R = 1)
    (P : Matrix (Fin 3) (Fin 3) Octonion) :
    RealPart.re (rconj R P).trace = RealPart.re P.trace := by
  have hδ : ∀ b c, ∑ j, R j b * R j c = if b = c then 1 else 0 := by
    intro b c
    have := congrFun (congrFun hR b) c
    simpa [Matrix.mul_apply, Matrix.one_apply] using this
  have hre : ∀ (r : ℝ) (p : Octonion), RealPart.re (r • p) = r * RealPart.re p := by
    intro r p; simp [RealPart.re]
  have hsum : ∀ (s : Finset (Fin 3)) (f : Fin 3 → Octonion),
      RealPart.re (∑ i ∈ s, f i) = ∑ i ∈ s, RealPart.re (f i) := by
    intro s f
    induction s using Finset.induction_on with
    | empty => simp [RealPart.re]
    | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, ← ih]; simp [RealPart.re]
  simp only [Matrix.trace, Matrix.diag, rconj, hsum, hre]
  calc ∑ i, ∑ a, ∑ b, R i a * R i b * RealPart.re (P a b)
      = ∑ a, ∑ b, (∑ i, R i a * R i b) * RealPart.re (P a b) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [Finset.sum_mul]
    _ = ∑ a, RealPart.re (P a a) := by
        simp only [hδ, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]

theorem rconj_add (R : Matrix (Fin 3) (Fin 3) ℝ) (P Q : Matrix (Fin 3) (Fin 3) Octonion) :
    rconj R (P + Q) = rconj R P + rconj R Q := by
  apply Matrix.ext; intro i j
  simp only [rconj, Matrix.add_apply, smul_add, Finset.sum_add_distrib]

theorem rconj_smul (R : Matrix (Fin 3) (Fin 3) ℝ) (r : ℝ) (P : Matrix (Fin 3) (Fin 3) Octonion) :
    rconj R (r • P) = r • rconj R P := by
  apply Matrix.ext; intro i j
  simp only [rconj, Matrix.smul_apply, Finset.smul_sum, smul_smul]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  congr 1; ring

/-- Reorder four sums over `Fin 3`. -/
theorem sum_reorder4 {M : Type*} [AddCommMonoid M] (f : Fin 3 → Fin 3 → Fin 3 → Fin 3 → M) :
    ∑ x, ∑ y, ∑ a, ∑ b, f x y a b = ∑ a, ∑ b, ∑ x, ∑ y, f x y a b := by
  simp only [Fin.sum_univ_three]
  abel

theorem rconj_rconj {R : Matrix (Fin 3) (Fin 3) ℝ} (hR : R.transpose * R = 1)
    (P : Matrix (Fin 3) (Fin 3) Octonion) : rconj R.transpose (rconj R P) = P := by
  have hδ : ∀ b c, ∑ j, R j b * R j c = if b = c then 1 else 0 := by
    intro b c
    have := congrFun (congrFun hR b) c
    simpa [Matrix.mul_apply, Matrix.one_apply] using this
  apply Matrix.ext; intro i k
  simp only [rconj, Matrix.transpose_apply, Finset.smul_sum, smul_smul]
  rw [sum_reorder4 (fun x y a b => (R x i * R y k * (R x a * R y b)) • P a b)]
  have e : ∀ a b, ∑ x, ∑ y, (R x i * R y k * (R x a * R y b)) • P a b =
      ((∑ x, R x i * R x a) * (∑ y, R y k * R y b)) • P a b := by
    intro a b
    rw [Finset.sum_mul, Finset.sum_smul]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.mul_sum, Finset.sum_smul]
    refine Finset.sum_congr rfl fun y _ => ?_
    congr 1; ring
  simp only [e, hδ]
  fin_cases i <;> fin_cases k <;> simp

theorem toMatrix_add (X Y : H3) : toMatrix (X + Y) = toMatrix X + toMatrix Y := by
  apply Matrix.ext; intro i j
  fin_cases i <;> fin_cases j <;> simp [ofReal, star_add'] <;> octo_ring

theorem toMatrix_smul (r : ℝ) (X : H3) : toMatrix (r • X) = r • toMatrix X := by
  apply Matrix.ext; intro i j
  fin_cases i <;> fin_cases j <;> simp [ofReal, star_smul'] <;> octo_ring

theorem toMatrix_injective : Function.Injective toMatrix := fun X Y h => by
  rw [← ofMatrix_toMatrix X, h, ofMatrix_toMatrix]

/-- Conjugation by a real orthogonal matrix, as an automorphism of `h₃(𝕆)`. -/
def orthAut (R : Matrix (Fin 3) (Fin 3) ℝ) (hR : R.transpose * R = 1) : Aut :=
  have hR' : R.transpose.transpose * R.transpose = 1 := by
    rw [Matrix.transpose_transpose]; exact mul_eq_one_comm.mp hR
  { toLinearEquiv :=
      { toFun := fun X => ofMatrix (rconj R (toMatrix X))
        invFun := fun X => ofMatrix (rconj R.transpose (toMatrix X))
        map_add' := fun X Y => by
          apply toMatrix_injective
          rw [toMatrix_ofMatrix (rconj_isHermitian _ (toMatrix_isHermitian (X + Y))),
            toMatrix_add (ofMatrix _) (ofMatrix _),
            toMatrix_ofMatrix (rconj_isHermitian _ (toMatrix_isHermitian X)),
            toMatrix_ofMatrix (rconj_isHermitian _ (toMatrix_isHermitian Y)), toMatrix_add,
            rconj_add]
        map_smul' := fun r X => by
          apply toMatrix_injective
          rw [RingHom.id_apply, toMatrix_ofMatrix (rconj_isHermitian _ (toMatrix_isHermitian (r • X))),
            toMatrix_smul r (ofMatrix _),
            toMatrix_ofMatrix (rconj_isHermitian _ (toMatrix_isHermitian X)), toMatrix_smul,
            rconj_smul]
        left_inv := fun X => by
          apply toMatrix_injective
          rw [toMatrix_ofMatrix (rconj_isHermitian _ (toMatrix_isHermitian _)),
            toMatrix_ofMatrix (rconj_isHermitian _ (toMatrix_isHermitian _)), rconj_rconj hR]
        right_inv := fun X => by
          apply toMatrix_injective
          rw [toMatrix_ofMatrix (rconj_isHermitian _ (toMatrix_isHermitian _)),
            toMatrix_ofMatrix (rconj_isHermitian _ (toMatrix_isHermitian _))]
          have := rconj_rconj hR' (toMatrix X)
          rwa [Matrix.transpose_transpose] at this }
    map_jsq := fun X => by
      apply toMatrix_injective
      show toMatrix (ofMatrix (rconj R (toMatrix (jsq X)))) =
        toMatrix (jsq (ofMatrix (rconj R (toMatrix X))))
      rw [toMatrix_ofMatrix (rconj_isHermitian _ (toMatrix_isHermitian _)),
        ← toMatrix_mul_self (ofMatrix _),
        toMatrix_ofMatrix (rconj_isHermitian _ (toMatrix_isHermitian _)), rconj_mul hR,
        toMatrix_mul_self]
    map_tr := fun X => by
      show tr (ofMatrix (rconj R (toMatrix X))) = tr X
      rw [← re_trace_toMatrix, ← re_trace_toMatrix,
        toMatrix_ofMatrix (rconj_isHermitian _ (toMatrix_isHermitian _)), re_trace_rconj hR]
    map_inner := fun X Y => by
      show inner (ofMatrix (rconj R (toMatrix X))) (ofMatrix (rconj R (toMatrix Y))) = inner X Y
      rw [← re_trace_toMatrix_mul, ← re_trace_toMatrix_mul,
        toMatrix_ofMatrix (rconj_isHermitian _ (toMatrix_isHermitian _)),
        toMatrix_ofMatrix (rconj_isHermitian _ (toMatrix_isHermitian _)), rconj_mul hR,
        re_trace_rconj hR] }

end

end H3

end ProjectiveAngle
