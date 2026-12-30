import ProjectiveAngle.Vectors.RankOne

/-!
# Vector algebra in the right `𝔽`-module `𝔽^m`

Right scalar multiplication `v q`, sesquilinearity of `⟨u, v⟩ = u* v`, the norm, the
Cauchy–Schwarz inequality and Bessel's inequality for two orthonormal vectors.
-/

open Matrix

namespace ProjectiveAngle

open Scal

variable {F : Type*} [DivisionRing F] [StarRing F] [Algebra ℝ F] [RealPart F] [ProjScalar F]
  {m : ℕ}

local notation "re" => RealPart.re

/-- Right scalar multiplication `v q`. -/
def rsmul (v : Fin m → F) (q : F) : Fin m → F := fun i => v i * q

/-- The squared norm `|v|² = Re⟨v, v⟩`. -/
def nrm (v : Fin m → F) : ℝ := re (ip v v)

omit [Algebra ℝ F] [RealPart F] [ProjScalar F] in
theorem ip_add_right (u v w : Fin m → F) : ip u (v + w) = ip u v + ip u w := by
  simp only [ip, Pi.add_apply, mul_add, Finset.sum_add_distrib]

omit [Algebra ℝ F] [RealPart F] [ProjScalar F] in
theorem ip_add_left (u v w : Fin m → F) : ip (u + v) w = ip u w + ip v w := by
  simp only [ip, Pi.add_apply, star_add, add_mul, Finset.sum_add_distrib]

omit [Algebra ℝ F] [RealPart F] [ProjScalar F] in
theorem ip_sub_right (u v w : Fin m → F) : ip u (v - w) = ip u v - ip u w := by
  simp only [ip, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]

omit [Algebra ℝ F] [RealPart F] [ProjScalar F] in
theorem ip_sub_left (u v w : Fin m → F) : ip (u - v) w = ip u w - ip v w := by
  simp only [ip, Pi.sub_apply, star_sub, sub_mul, Finset.sum_sub_distrib]

omit [Algebra ℝ F] [RealPart F] [ProjScalar F] in
theorem ip_rsmul_right (u v : Fin m → F) (q : F) : ip u (rsmul v q) = ip u v * q := by
  simp only [ip, rsmul, Finset.sum_mul, mul_assoc]

omit [Algebra ℝ F] [RealPart F] [ProjScalar F] in
theorem ip_rsmul_left (u v : Fin m → F) (q : F) : ip (rsmul u q) v = star q * ip u v := by
  simp only [ip, rsmul, StarMul.star_mul, Finset.mul_sum, mul_assoc]

theorem nrm_eq (v : Fin m → F) : nrm v = ∑ i, nsq (v i) := by
  rw [nrm, ip_self, ProjScalar.re_algebraMap]

theorem nrm_nonneg (v : Fin m → F) : 0 ≤ nrm v := by
  rw [nrm_eq]; exact Finset.sum_nonneg fun i _ => nsq_nonneg _

theorem ip_self_eq (v : Fin m → F) : ip v v = algebraMap ℝ F (nrm v) := by
  rw [nrm_eq, ip_self]

/-- `|u + v|² = |u|² + |v|² + 2 Re⟨u, v⟩`. -/
theorem nrm_add (u v : Fin m → F) : nrm (u + v) = nrm u + nrm v + 2 * re (ip u v) := by
  simp only [nrm, ip_add_left, ip_add_right, ProjScalar.re_add]
  have : re (ip v u) = re (ip u v) := by rw [← star_ip, ProjScalar.re_star]
  linarith

theorem nrm_sub (u v : Fin m → F) : nrm (u - v) = nrm u + nrm v - 2 * re (ip u v) := by
  simp only [nrm, ip_sub_left, ip_sub_right, re_sub]
  have : re (ip v u) = re (ip u v) := by rw [← star_ip, ProjScalar.re_star]
  linarith

theorem nrm_rsmul (v : Fin m → F) (q : F) : nrm (rsmul v q) = nrm v * nsq q := by
  rw [nrm_eq, nrm_eq, Finset.sum_mul]
  exact Finset.sum_congr rfl fun i _ => by simp only [rsmul, nsq_mul]

/-- Cauchy–Schwarz for a unit vector: `|⟨u, v⟩|² ≤ |v|²` when `|u| = 1`. -/
theorem nsq_ip_le {u v : Fin m → F} (hu : ip u u = 1) : nsq (ip u v) ≤ nrm v := by
  set q := ip u v
  set r := v - rsmul u q
  have hur : ip u r = 0 := by
    simp only [r, ip_sub_right, ip_rsmul_right, hu, one_mul]; exact sub_self _
  have hv : v = rsmul u q + r := by simp only [r]; abel
  have hnu : nrm u = 1 := by rw [nrm, hu, ← map_one (algebraMap ℝ F), ProjScalar.re_algebraMap]
  have : nrm v = nsq q + nrm r := by
    rw [hv, nrm_add, nrm_rsmul, hnu, one_mul, ip_rsmul_left, hur, mul_zero, re_zero, mul_zero,
      add_zero]
  rw [this]; linarith [nrm_nonneg r]

/-- Bessel's inequality for two orthonormal vectors. -/
theorem bessel {e f w : Fin m → F} (he : ip e e = 1) (hf : ip f f = 1) (hef : ip e f = 0) :
    nsq (ip e w) + nsq (ip f w) ≤ nrm w := by
  set r := w - rsmul e (ip e w) - rsmul f (ip f w)
  have hfe : ip f e = 0 := by rw [← star_ip, hef, star_zero]
  have her : ip e r = 0 := by
    simp only [r, ip_sub_right, ip_rsmul_right, he, hef, one_mul, zero_mul, sub_self]
  have hfr : ip f r = 0 := by
    simp only [r, ip_sub_right, ip_rsmul_right, hf, hfe, one_mul, zero_mul, sub_zero, sub_self]
  have hw : w = rsmul e (ip e w) + rsmul f (ip f w) + r := by simp only [r]; abel
  have hne : nrm e = 1 := by rw [nrm, he, ← map_one (algebraMap ℝ F), ProjScalar.re_algebraMap]
  have hnf : nrm f = 1 := by rw [nrm, hf, ← map_one (algebraMap ℝ F), ProjScalar.re_algebraMap]
  have h1 : ip (rsmul e (ip e w)) (rsmul f (ip f w)) = 0 := by
    rw [ip_rsmul_left, ip_rsmul_right, hef, zero_mul, mul_zero]
  have h2 : ip (rsmul e (ip e w) + rsmul f (ip f w)) r = 0 := by
    rw [ip_add_left, ip_rsmul_left, ip_rsmul_left, her, hfr, mul_zero, mul_zero, add_zero]
  have : nrm w = nsq (ip e w) + nsq (ip f w) + nrm r := by
    conv_lhs => rw [hw]
    rw [nrm_add, nrm_add, nrm_rsmul, nrm_rsmul, hne, hnf, h1, h2, re_zero]; ring
  rw [this]; linarith [nrm_nonneg r]

end ProjectiveAngle
