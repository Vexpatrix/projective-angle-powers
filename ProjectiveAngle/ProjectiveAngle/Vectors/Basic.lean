import ProjectiveAngle.Vectors.Scalar

/-!
# Vectors over `ℝ`, `ℂ`, `ℍ`

§2. Right vector spaces with inner product `⟨u, v⟩ = u*v` and unit representatives.
-/

open Matrix

namespace ProjectiveAngle

variable {F : Type*} [DivisionRing F] [StarRing F] [Algebra ℝ F] [RealPart F] [ProjScalar F]

local notation "re" => RealPart.re

namespace Scal

theorem re_zero : re (0 : F) = 0 := by
  have := ProjScalar.re_add (0 : F) 0; simp at this; linarith

theorem re_sum {ι : Type*} (s : Finset ι) (f : ι → F) : re (∑ i ∈ s, f i) = ∑ i ∈ s, re (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [re_zero]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, ProjScalar.re_add, ih]

theorem re_neg (a : F) : re (-a) = -re a := by
  have := ProjScalar.re_add a (-a); rw [add_neg_cancel, re_zero] at this; linarith

theorem re_sub (a b : F) : re (a - b) = re a - re b := by
  rw [sub_eq_add_neg, ProjScalar.re_add, re_neg]; ring

/-- `|a|² = Re(a ā)`. -/
def nsq (a : F) : ℝ := re (a * star a)

theorem nsq_nonneg (a : F) : 0 ≤ nsq a := le_trans (sq_nonneg _) (ProjScalar.re_sq_le a)

theorem mul_star (a : F) : a * star a = algebraMap ℝ F (nsq a) := ProjScalar.mul_star_self a

theorem star_mul_self' (a : F) : star a * a = algebraMap ℝ F (nsq a) := by
  have := ProjScalar.mul_star_self (star a)
  rw [star_star] at this
  rw [this, nsq, ProjScalar.re_mul_comm]

theorem nsq_mul (a b : F) : nsq (a * b) = nsq a * nsq b := by
  unfold nsq
  rw [StarMul.star_mul, show a * b * (star b * star a) = a * (b * star b) * star a by
      simp only [mul_assoc], mul_star b, ← Algebra.commutes, mul_assoc, ← Algebra.smul_def,
    ProjScalar.re_smul, mul_comm, ProjScalar.re_algebraMap]

/-- `|Re(āb)| ≤ |a||b|`. -/
theorem re_sq_star_mul_le (a b : F) : re (star a * b) ^ 2 ≤ nsq a * nsq b := by
  have h := ProjScalar.re_sq_le (star a * b)
  have : re (star a * b * star (star a * b)) = nsq (star a * b) := rfl
  rw [this, nsq_mul] at h
  have hs : nsq (star a) = nsq a := by
    unfold nsq; rw [star_star, ProjScalar.re_mul_comm]
  rwa [hs] at h

theorem nsq_star (a : F) : nsq (star a) = nsq a := by
  unfold nsq; rw [star_star, ProjScalar.re_mul_comm]

theorem nsq_eq_zero {a : F} (h : nsq a = 0) : a = 0 := ProjScalar.eq_zero_of_re_mul_star a h

theorem re_mul_algebraMap (r : ℝ) (a : F) : re (a * algebraMap ℝ F r) = r * re a := by
  rw [← Algebra.commutes, ← Algebra.smul_def, ProjScalar.re_smul]

end Scal

open Scal

section Vec

variable {m : ℕ}

/-- `⟨u, v⟩ = u* v = Σᵢ ūᵢ vᵢ`. -/
def ip (u v : Fin m → F) : F := ∑ i, star (u i) * v i

/-- The projection `v v*`. -/
def vproj (v : Fin m → F) : Matrix (Fin m) (Fin m) F := Matrix.of fun i j => v i * star (v j)

theorem ip_self (v : Fin m → F) : ip v v = algebraMap ℝ F (∑ i, nsq (v i)) := by
  unfold ip; rw [map_sum]; exact Finset.sum_congr rfl fun i _ => star_mul_self' (v i)

omit [Algebra ℝ F] [RealPart F] [ProjScalar F] in
theorem star_ip (u v : Fin m → F) : star (ip u v) = ip v u := by
  unfold ip; rw [star_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [StarMul.star_mul, star_star]

omit [Algebra ℝ F] [RealPart F] [ProjScalar F] in
theorem vproj_isHermitian (v : Fin m → F) : (vproj v).IsHermitian := by
  ext i j; simp [vproj, Matrix.conjTranspose_apply, StarMul.star_mul]

omit [Algebra ℝ F] [RealPart F] [ProjScalar F] in
theorem vproj_mul (u v : Fin m → F) :
    vproj u * vproj v = Matrix.of fun i j => u i * ip u v * star (v j) := by
  ext i j
  simp only [vproj, Matrix.mul_apply, Matrix.of_apply, ip, Finset.mul_sum, Finset.sum_mul]
  exact Finset.sum_congr rfl fun k _ => by simp only [mul_assoc]

omit [Algebra ℝ F] [RealPart F] [ProjScalar F] in
theorem vproj_mul_self {v : Fin m → F} (hv : ip v v = 1) : vproj v * vproj v = vproj v := by
  rw [vproj_mul, hv]; ext i j; simp [vproj]

theorem re_trace_vproj (v : Fin m → F) : re (vproj v).trace = ∑ i, nsq (v i) := by
  simp only [Matrix.trace, Matrix.diag, vproj, Matrix.of_apply, re_sum]; rfl

/-- `tr(Π_u Π_v) = |⟨u, v⟩|²`. -/
theorem re_trace_vproj_mul (u v : Fin m → F) :
    re (vproj u * vproj v).trace = nsq (ip u v) := by
  rw [vproj_mul]
  simp only [Matrix.trace, Matrix.diag, Matrix.of_apply, re_sum]
  have : ∀ i, re (u i * ip u v * star (v i)) = re (star (v i) * u i * ip u v) := fun i => by
    rw [ProjScalar.re_mul_comm, ← mul_assoc]
  simp only [this, ← re_sum, ← Finset.sum_mul]
  have e : ∑ i, star (v i) * u i = star (ip u v) := by rw [star_ip]; rfl
  rw [e, nsq, ProjScalar.re_mul_comm]

/-- A unit vector gives a point of the projective space. -/
theorem vproj_mem {v : Fin m → F} (hv : ip v v = 1) :
    (vproj v).IsHermitian ∧ vproj v * vproj v = vproj v ∧ re (vproj v).trace = 1 := by
  refine ⟨vproj_isHermitian v, vproj_mul_self hv, ?_⟩
  rw [re_trace_vproj]
  have := congrArg re hv
  rw [ip_self, ProjScalar.re_algebraMap] at this
  rw [this, ← map_one (algebraMap ℝ F), ProjScalar.re_algebraMap]

end Vec

end ProjectiveAngle
