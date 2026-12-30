import ProjectiveAngle.Defs

/-!
# The scalars `ℝ`, `ℂ`, `ℍ`

The vector arguments of the paper for `𝔽 = ℝ, ℂ, ℍ` use only that `𝔽` is a division `ℝ`-algebra
with an involution `a ↦ ā`, a real part with `Re(ab) = Re(ba)`, and `a ā = |a|²` real. This
class records these facts; the three instances are proved from Mathlib.
-/

open Quaternion

namespace ProjectiveAngle

/-- The properties of `ℝ`, `ℂ`, `ℍ` used by the vector arguments. -/
class ProjScalar (F : Type*) [DivisionRing F] [StarRing F] [Algebra ℝ F] [RealPart F] : Prop where
  re_add (a b : F) : RealPart.re (a + b) = RealPart.re a + RealPart.re b
  re_smul (r : ℝ) (a : F) : RealPart.re (r • a) = r * RealPart.re a
  re_mul_comm (a b : F) : RealPart.re (a * b) = RealPart.re (b * a)
  re_star (a : F) : RealPart.re (star a) = RealPart.re a
  re_algebraMap (r : ℝ) : RealPart.re (algebraMap ℝ F r) = r
  mul_star_self (a : F) : a * star a = algebraMap ℝ F (RealPart.re (a * star a))
  star_algebraMap (r : ℝ) : star (algebraMap ℝ F r) = algebraMap ℝ F r
  re_sq_le (a : F) : RealPart.re a ^ 2 ≤ RealPart.re (a * star a)
  eq_zero_of_re_mul_star (a : F) : RealPart.re (a * star a) = 0 → a = 0

instance : ProjScalar ℝ where
  re_add _ _ := rfl
  re_smul _ _ := rfl
  re_mul_comm a b := by simp [RealPart.re, mul_comm]
  re_star _ := rfl
  re_algebraMap _ := rfl
  mul_star_self a := by simp [RealPart.re]
  star_algebraMap _ := rfl
  re_sq_le a := by simp [RealPart.re, sq]
  eq_zero_of_re_mul_star a h := by simpa [RealPart.re] using h

instance : ProjScalar ℂ where
  re_add _ _ := rfl
  re_smul _ _ := by simp [RealPart.re]
  re_mul_comm a b := by simp [RealPart.re, mul_comm]
  re_star _ := rfl
  re_algebraMap _ := by simp [RealPart.re]
  mul_star_self a := by
    simp only [RealPart.re, Complex.star_def, Complex.mul_conj, Complex.ofReal_re,
      Complex.coe_algebraMap]
  star_algebraMap r := by simp
  re_sq_le a := by
    simp only [RealPart.re, Complex.star_def, Complex.mul_conj, Complex.ofReal_re,
      Complex.normSq_apply]
    nlinarith [sq_nonneg a.im]
  eq_zero_of_re_mul_star a h := by
    simp only [RealPart.re, Complex.star_def, Complex.mul_conj, Complex.ofReal_re] at h
    exact Complex.normSq_eq_zero.mp h

instance : ProjScalar ℍ[ℝ] where
  re_add _ _ := rfl
  re_smul _ _ := rfl
  re_mul_comm a b := by
    simp only [RealPart.re, Quaternion.re_mul]; ring
  re_star a := by simp [RealPart.re]
  re_algebraMap r := by simp [RealPart.re]
  mul_star_self a := by
    simp only [RealPart.re, Quaternion.self_mul_star, Quaternion.algebraMap_def,
      Quaternion.re_coe]
  star_algebraMap r := by simp
  re_sq_le a := by
    simp only [RealPart.re, Quaternion.self_mul_star, Quaternion.re_coe, Quaternion.normSq_def']
    nlinarith [sq_nonneg a.imI, sq_nonneg a.imJ, sq_nonneg a.imK]
  eq_zero_of_re_mul_star a h := by
    simp only [RealPart.re, Quaternion.self_mul_star, Quaternion.re_coe] at h
    exact Quaternion.normSq_eq_zero.mp h

end ProjectiveAngle
