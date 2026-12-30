import ProjectiveAngle.Vectors.Algebra

/-!
# The real two-plane of two points (`𝔽 = ℝ, ℂ, ℍ`)

§2: Take `x, y` at angle `0 < t < π/2`. Put `c = cos(t/2)` and `s = sin(t/2)`. In their real
two-plane write `x = c e₊ + s e₋` and `y = c e₊ - s e₋` for orthogonal unit directions `e₊, e₋`.

Projection identities: with `x = c e₊ + s e₋`, `y = c e₊ - s e₋` (real `c, s`, orthonormal `e±`),
`Π_x + Π_y = 2c² Π_{e₊} + 2s² Π_{e₋}`, and the interpolation polynomial `eMinus` is `Π_{e₋}`.
-/

open Matrix

namespace ProjectiveAngle

open Scal

variable {F : Type*} [DivisionRing F] [StarRing F] [Algebra ℝ F] [RealPart F] [ProjScalar F]
  {m : ℕ}

local notation "re" => RealPart.re

theorem star_real_smul (r : ℝ) (a : F) : star (r • a) = r • star a := by
  rw [Algebra.smul_def, StarMul.star_mul, ProjScalar.star_algebraMap, ← Algebra.commutes,
    ← Algebra.smul_def]

/-- The cross term `a b*`. -/
def xproj (a b : Fin m → F) : Matrix (Fin m) (Fin m) F := Matrix.of fun i j => a i * star (b j)

omit [Algebra ℝ F] [RealPart F] [ProjScalar F] in
theorem vproj_eq_xproj (a : Fin m → F) : vproj a = xproj a a := rfl

omit [Algebra ℝ F] [RealPart F] [ProjScalar F] in
theorem xproj_add_left (a b c : Fin m → F) : xproj (a + b) c = xproj a c + xproj b c := by
  ext i j; simp [xproj, add_mul]

omit [Algebra ℝ F] [RealPart F] [ProjScalar F] in
theorem xproj_add_right (a b c : Fin m → F) : xproj a (b + c) = xproj a b + xproj a c := by
  ext i j; simp [xproj, star_add, mul_add]

omit [Algebra ℝ F] [RealPart F] [ProjScalar F] in
theorem xproj_sub_right (a b c : Fin m → F) : xproj a (b - c) = xproj a b - xproj a c := by
  ext i j; simp [xproj, star_sub, mul_sub]

omit [Algebra ℝ F] [RealPart F] [ProjScalar F] in
theorem xproj_sub_left (a b c : Fin m → F) : xproj (a - b) c = xproj a c - xproj b c := by
  ext i j; simp [xproj, sub_mul]

omit [RealPart F] [ProjScalar F] in
theorem xproj_smul_left (r : ℝ) (a b : Fin m → F) : xproj (r • a) b = r • xproj a b := by
  ext i j; simp [xproj]

theorem xproj_smul_right (r : ℝ) (a b : Fin m → F) : xproj a (r • b) = r • xproj a b := by
  ext i j; simp [xproj, star_real_smul]

omit [Algebra ℝ F] [RealPart F] [ProjScalar F] in
theorem xproj_mul_xproj (a b c d : Fin m → F) :
    xproj a b * xproj c d = Matrix.of fun i j => a i * ip b c * star (d j) := by
  ext i j
  simp only [xproj, Matrix.mul_apply, Matrix.of_apply, ip, Finset.mul_sum, Finset.sum_mul]
  exact Finset.sum_congr rfl fun k _ => by simp only [mul_assoc]

omit [Algebra ℝ F] [RealPart F] [ProjScalar F] in
theorem xproj_mul_xproj_one {a b c d : Fin m → F} (h : ip b c = 1) :
    xproj a b * xproj c d = xproj a d := by
  rw [xproj_mul_xproj, h]; ext i j; simp [xproj]

omit [Algebra ℝ F] [RealPart F] [ProjScalar F] in
theorem xproj_mul_xproj_zero {a b c d : Fin m → F} (h : ip b c = 0) :
    xproj a b * xproj c d = 0 := by
  rw [xproj_mul_xproj, h]; ext i j; simp

/-- `Π_x + Π_y = 2c² Π_{e₊} + 2s² Π_{e₋}` for `x = c e₊ + s e₋`, `y = c e₊ - s e₋`. -/
theorem vproj_add_two_plane (c s : ℝ) (e f : Fin m → F) :
    vproj (c • e + s • f) + vproj (c • e - s • f) = (2 * c ^ 2) • vproj e + (2 * s ^ 2) • vproj f := by
  simp only [vproj_eq_xproj, xproj_add_left, xproj_add_right, xproj_sub_left, xproj_sub_right,
    xproj_smul_left, xproj_smul_right]
  module

/-- The interpolation polynomial of `eMinus` gives `Π_{e₋}`. -/
theorem eMinus_two_plane {c s : ℝ} (hcs : c ^ 2 + s ^ 2 = 1) (hc : c ^ 2 - s ^ 2 ≠ 0)
    (hs : s ≠ 0) {e f : Fin m → F} (he : ip e e = 1) (hf : ip f f = 1) (hef : ip e f = 0) :
    ((-2 * (c ^ 2 - s ^ 2) * (1 - (c ^ 2 - s ^ 2)))⁻¹ : ℝ) •
      ((vproj (c • e + s • f) + vproj (c • e - s • f)) *
          (vproj (c • e + s • f) + vproj (c • e - s • f)) -
        (1 + (c ^ 2 - s ^ 2)) • (vproj (c • e + s • f) + vproj (c • e - s • f))) = vproj f := by
  have hfe : ip f e = 0 := by rw [← star_ip, hef, star_zero]
  set κ := c ^ 2 - s ^ 2
  rw [vproj_add_two_plane]
  have hA2 : ((2 * c ^ 2) • vproj e + (2 * s ^ 2) • vproj f) *
        ((2 * c ^ 2) • vproj e + (2 * s ^ 2) • vproj f) -
      (1 + κ) • ((2 * c ^ 2) • vproj e + (2 * s ^ 2) • vproj f) =
      (4 * c ^ 4 - (1 + κ) * (2 * c ^ 2)) • vproj e +
        (4 * s ^ 4 - (1 + κ) * (2 * s ^ 2)) • vproj f := by
    simp only [vproj_eq_xproj, add_mul, mul_add, smul_mul_assoc, mul_smul_comm,
      xproj_mul_xproj_one he, xproj_mul_xproj_one hf, xproj_mul_xproj_zero hef,
      xproj_mul_xproj_zero hfe, smul_zero, add_zero, zero_add]
    module
  have h1 : (1 : ℝ) - κ ≠ 0 := by intro h; apply hs; simp only [κ] at h; nlinarith
  have k1 : 4 * c ^ 4 - (1 + κ) * (2 * c ^ 2) = 0 := by
    simp only [κ]; have : s ^ 2 = 1 - c ^ 2 := by linarith
    rw [this]; ring
  have k2 : (-2 * κ * (1 - κ))⁻¹ * (4 * s ^ 4 - (1 + κ) * (2 * s ^ 2)) = 1 := by
    have hk : (-2 * κ * (1 - κ)) ≠ 0 := by
      apply mul_ne_zero (mul_ne_zero (by norm_num) hc) h1
    field_simp
    simp only [κ]; have : c ^ 2 = 1 - s ^ 2 := by linarith
    rw [this]; ring
  rw [hA2, k1, zero_smul, zero_add, smul_smul, k2, one_smul]

end ProjectiveAngle
