import ProjectiveAngle.CayleyPlane.Orth

/-!
# Coordinate formulas for block orthogonal automorphisms

Conjugation by a real orthogonal matrix acting on the `(1, 2)` or the `(2, 3)` coordinate
plane (a rotation or a reflection), and by the cyclic permutation of the coordinates.
-/

open Quaternion

namespace ProjectiveAngle

open Octonion

namespace H3

noncomputable section

/-- The matrix `[[p, q, 0], [r, s, 0], [0, 0, 1]]`. -/
def mat12 (p q r s : ℝ) : Matrix (Fin 3) (Fin 3) ℝ := !![p, q, 0; r, s, 0; 0, 0, 1]

/-- The matrix `[[1, 0, 0], [0, p, q], [0, r, s]]`. -/
def mat23 (p q r s : ℝ) : Matrix (Fin 3) (Fin 3) ℝ := !![1, 0, 0; 0, p, q; 0, r, s]

/-- The cyclic permutation matrix with `(P X Pᵀ)ᵢⱼ = X_{σ(i) σ(j)}`, `σ = (0 1 2)`. -/
def matCyc : Matrix (Fin 3) (Fin 3) ℝ := !![0, 1, 0; 0, 0, 1; 1, 0, 0]

theorem mat12_orth {p q r s : ℝ} (h1 : p ^ 2 + r ^ 2 = 1) (h2 : q ^ 2 + s ^ 2 = 1)
    (h3 : p * q + r * s = 0) : (mat12 p q r s).transpose * mat12 p q r s = 1 := by
  apply Matrix.ext; intro i j
  fin_cases i <;> fin_cases j <;>
    simp [mat12, Matrix.mul_apply, Fin.sum_univ_three] <;> nlinarith

theorem mat23_orth {p q r s : ℝ} (h1 : p ^ 2 + r ^ 2 = 1) (h2 : q ^ 2 + s ^ 2 = 1)
    (h3 : p * q + r * s = 0) : (mat23 p q r s).transpose * mat23 p q r s = 1 := by
  apply Matrix.ext; intro i j
  fin_cases i <;> fin_cases j <;>
    simp [mat23, Matrix.mul_apply, Fin.sum_univ_three] <;> nlinarith

theorem matCyc_orth : matCyc.transpose * matCyc = 1 := by
  apply Matrix.ext; intro i j
  fin_cases i <;> fin_cases j <;> simp [matCyc, Matrix.mul_apply, Fin.sum_univ_three]

theorem orthAut_apply (R : Matrix (Fin 3) (Fin 3) ℝ) (hR : R.transpose * R = 1) (X : H3) :
    orthAut R hR X = ofMatrix (rconj R (toMatrix X)) := rfl

/-- The block automorphism in the `(1, 2)` plane, in coordinates. -/
theorem orthAut_mat12 {p q r s : ℝ} (h : (mat12 p q r s).transpose * mat12 p q r s = 1)
    (X : H3) : orthAut (mat12 p q r s) h X =
      ⟨p ^ 2 * X.a1 + q ^ 2 * X.a2 + 2 * p * q * re X.x3,
        r ^ 2 * X.a1 + s ^ 2 * X.a2 + 2 * r * s * re X.x3, X.a3,
        r • star X.x2 + s • X.x1, p • X.x2 + q • star X.x1,
        ofReal (p * r * X.a1 + q * s * X.a2) + (p * s) • X.x3 + (q * r) • star X.x3⟩ := by
  rw [orthAut_apply]
  ext <;> simp [ofMatrix, rconj, mat12, Fin.sum_univ_three, re, ofReal] <;> ring

/-- The block automorphism in the `(2, 3)` plane, in coordinates. -/
theorem orthAut_mat23 {p q r s : ℝ} (h : (mat23 p q r s).transpose * mat23 p q r s = 1)
    (X : H3) : orthAut (mat23 p q r s) h X =
      ⟨X.a1, p ^ 2 * X.a2 + q ^ 2 * X.a3 + 2 * p * q * re X.x1,
        r ^ 2 * X.a2 + s ^ 2 * X.a3 + 2 * r * s * re X.x1,
        ofReal (p * r * X.a2 + q * s * X.a3) + (p * s) • X.x1 + (q * r) • star X.x1,
        r • star X.x3 + s • X.x2, p • X.x3 + q • star X.x2⟩ := by
  rw [orthAut_apply]
  ext <;> simp [ofMatrix, rconj, mat23, Fin.sum_univ_three, re, ofReal] <;> ring

/-- The cyclic permutation, in coordinates. -/
theorem orthAut_matCyc (X : H3) :
    orthAut matCyc matCyc_orth X = ⟨X.a2, X.a3, X.a1, X.x2, X.x3, X.x1⟩ := by
  rw [orthAut_apply]
  ext <;> simp [ofMatrix, rconj, matCyc, Fin.sum_univ_three, re, ofReal]

end

end H3

end ProjectiveAngle
