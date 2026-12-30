import Mathlib

/-!
# Enclosures of `y^(p/q)` by integer arithmetic

For rationals `y, Y ≥ 0` and naturals `p, q > 0`, `Y ≤ y^(p/q)` iff `Y^q ≤ y^p`; written with
numerators and denominators, this is an inequality between natural numbers, which the kernel
decides by big-number arithmetic.
-/

namespace ProjectiveAngle.Interval

/-- `a^q ≤ b^p` for nonnegative rationals, cross-multiplied in `ℕ`. -/
def powLe (a : ℚ) (q : ℕ) (b : ℚ) (p : ℕ) : Bool :=
  a.num.natAbs ^ q * b.den ^ p ≤ b.num.natAbs ^ p * a.den ^ q

theorem powLe_sound {a b : ℚ} {p q : ℕ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : powLe a q b p = true) :
    a ^ q ≤ b ^ p := by
  unfold powLe at h
  have h' := of_decide_eq_true h
  rw [← Rat.num_div_den a, ← Rat.num_div_den b, div_pow, div_pow,
    div_le_div_iff₀ (by positivity) (by positivity)]
  have ha' : (a.num : ℚ) = (a.num.natAbs : ℚ) := by
    rw [Nat.cast_natAbs, Int.cast_abs, abs_of_nonneg (by exact_mod_cast Rat.num_nonneg.mpr ha)]
  have hb' : (b.num : ℚ) = (b.num.natAbs : ℚ) := by
    rw [Nat.cast_natAbs, Int.cast_abs, abs_of_nonneg (by exact_mod_cast Rat.num_nonneg.mpr hb)]
  rw [ha', hb']
  exact_mod_cast h'

/-- The enclosure check for `y^(p/q) ∈ [YL, YU]`. -/
def rpowOK (p q : ℕ) (y YL YU : ℚ) : Bool :=
  decide (0 ≤ YL) && decide (0 ≤ y) && decide (0 ≤ YU) && powLe YL q y p && powLe y p YU q

theorem rpowOK_sound {p q : ℕ} (hq : 0 < q) {y YL YU : ℚ} (h : rpowOK p q y YL YU = true) :
    (YL : ℝ) ≤ (y : ℝ) ^ ((p : ℝ) / q) ∧ (y : ℝ) ^ ((p : ℝ) / q) ≤ YU := by
  simp only [rpowOK, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨hYL, hy⟩, hYU⟩, h1⟩, h2⟩ := h
  have e1 := powLe_sound hYL hy h1
  have e2 := powLe_sound hy hYU h2
  have hy' : (0 : ℝ) ≤ y := by exact_mod_cast hy
  have hqr : (q : ℝ) ≠ 0 := by exact_mod_cast hq.ne'
  have key : ∀ z : ℝ, 0 ≤ z → z = (z ^ q) ^ ((1 : ℝ) / q) := fun z hz => by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hz, mul_one_div_cancel hqr, Real.rpow_one]
  have hyp : (y : ℝ) ^ ((p : ℝ) / q) = ((y : ℝ) ^ p) ^ ((1 : ℝ) / q) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hy', mul_one_div]
  rw [hyp]
  constructor
  · rw [key YL (by exact_mod_cast hYL)]
    apply Real.rpow_le_rpow (by positivity) _ (by positivity)
    exact_mod_cast e1
  · conv_rhs => rw [key YU (by exact_mod_cast hYU)]
    apply Real.rpow_le_rpow (by positivity) _ (by positivity)
    exact_mod_cast e2

end ProjectiveAngle.Interval
