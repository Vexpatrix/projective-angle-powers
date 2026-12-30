import Mathlib

/-!
# Rigorous Taylor enclosures of `sin` and `cos`

`sinT n x = Σ_{k<n} (-1)^k x^(2k+1)/(2k+1)!` and `cosT n x = Σ_{k<n} (-1)^k x^(2k)/(2k)!` are the
real and imaginary parts of the partial sum `Σ_{m<2n} (ix)^m/m!` of `exp(ix)`, so
`Complex.exp_bound'` gives `|sin x - sinT n x|, |cos x - cosT n x| ≤ 2|x|^(2n)/(2n)!` when
`|x|/(2n+1) ≤ 1/2`. Both are defined over any field, so that the kernel can evaluate them over
`ℚ` exactly.
-/

open Finset Complex

namespace ProjectiveAngle.Interval

/-- The Taylor polynomial of `sin` with `n` terms. -/
def sinT {K : Type*} [Field K] (n : ℕ) (x : K) : K :=
  ∑ k ∈ range n, (-1) ^ k * x ^ (2 * k + 1) / ((2 * k + 1).factorial : K)

/-- The Taylor polynomial of `cos` with `n` terms. -/
def cosT {K : Type*} [Field K] (n : ℕ) (x : K) : K :=
  ∑ k ∈ range n, (-1) ^ k * x ^ (2 * k) / ((2 * k).factorial : K)

/-- The remainder bound `2|x|^(2n)/(2n)!`. -/
def errT {K : Type*} [Field K] (n : ℕ) (x : K) : K := 2 * x ^ (2 * n) / ((2 * n).factorial : K)

theorem cast_sinT (n : ℕ) (x : ℚ) : ((sinT n x : ℚ) : ℝ) = sinT n (x : ℝ) := by
  simp [sinT]

theorem cast_cosT (n : ℕ) (x : ℚ) : ((cosT n x : ℚ) : ℝ) = cosT n (x : ℝ) := by
  simp [cosT]

theorem cast_errT (n : ℕ) (x : ℚ) : ((errT n x : ℚ) : ℝ) = errT n (x : ℝ) := by
  simp [errT]

/-- The partial sum of `exp(ix)` splits into `cosT` and `sinT`. -/
theorem partial_exp_I (n : ℕ) (x : ℝ) :
    ∑ m ∈ range (2 * n), ((x : ℂ) * I) ^ m / (m.factorial : ℂ) =
      ((cosT n x : ℝ) : ℂ) + ((sinT n x : ℝ) : ℂ) * I := by
  induction n with
  | zero => simp [cosT, sinT]
  | succ n ih =>
    rw [show 2 * (n + 1) = 2 * n + 1 + 1 by ring, sum_range_succ, sum_range_succ, ih]
    simp only [cosT, sinT, sum_range_succ]
    push_cast
    have h1 : ((x : ℂ) * I) ^ (2 * n) = (-1) ^ n * (x : ℂ) ^ (2 * n) := by
      rw [mul_pow, pow_mul I 2 n, I_sq]; ring
    have h2 : ((x : ℂ) * I) ^ (2 * n + 1) = (-1) ^ n * (x : ℂ) ^ (2 * n + 1) * I := by
      rw [pow_succ, h1]; ring
    rw [h1, h2]
    ring

/-- **Taylor enclosure of `sin` and `cos`.** -/
theorem sin_cos_taylor (n : ℕ) (x : ℝ) (hx : |x| / ((2 * n).succ : ℝ) ≤ 1 / 2) :
    |Real.sin x - sinT n x| ≤ errT n |x| ∧ |Real.cos x - cosT n x| ≤ errT n |x| := by
  have hb := Complex.exp_bound' (x := (x : ℂ) * I) (n := 2 * n) (by
    rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
    exact_mod_cast hx)
  rw [partial_exp_I, Complex.exp_mul_I] at hb
  rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs] at hb
  have hz : Complex.cos x + Complex.sin x * I - (((cosT n x : ℝ) : ℂ) + ((sinT n x : ℝ) : ℂ) * I) =
      ((Real.cos x - cosT n x : ℝ) : ℂ) + ((Real.sin x - sinT n x : ℝ) : ℂ) * I := by
    push_cast [← Complex.ofReal_cos, ← Complex.ofReal_sin]; ring
  rw [hz] at hb
  have hre := (Complex.abs_re_le_norm _).trans hb
  have him := (Complex.abs_im_le_norm _).trans hb
  simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
    Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero, Complex.add_im,
    Complex.mul_im, zero_add] at hre him
  have e : errT n |x| = |x| ^ (2 * n) / ((2 * n).factorial : ℝ) * 2 := by rw [errT]; ring
  exact ⟨e ▸ him, e ▸ hre⟩

end ProjectiveAngle.Interval
