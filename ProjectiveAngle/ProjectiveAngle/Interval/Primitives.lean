import ProjectiveAngle.Interval.Trig

/-!
# Enclosures of the primitives at a grid point

For a rational `0 ≤ y ≤ 1` and `h = π y/4 ∈ [0, π/4]`: rational enclosures
`sL y ≤ sin h ≤ sU y` and `cL y ≤ cos h ≤ cU y`.

Round π_lo y/4 down once to a multiple of 2⁻⁶⁴. At this single point use NT = 11
nonzero terms of each Taylor series in Horner form. Monotonicity supplies the lower
sine and upper cosine bounds. For the opposite bounds allow 2⁻⁶² for the argument
error. Round the enclosures outward to multiples of 2⁻⁶⁴.
-/

namespace ProjectiveAngle.Interval

/-- The number of Taylor terms. -/
def NT : ℕ := 11

/-- `π_lo = 3.14159265358979323846`. -/
def piLo : ℚ := 314159265358979323846 / 100000000000000000000

/-- `π_hi = 3.14159265358979323847`. -/
def piHi : ℚ := 314159265358979323847 / 100000000000000000000

theorem piLo_lt : (piLo : ℝ) < Real.pi := by
  have := Real.pi_gt_d20; unfold piLo; push_cast; linarith

theorem pi_lt_piHi : Real.pi < (piHi : ℝ) := by
  have := Real.pi_lt_d20; unfold piHi; push_cast; linarith

/-! ## Outward rounding to multiples of `2⁻⁶⁴` -/

/-- The rounding scale `2⁶⁴`. -/
def SC : ℚ := 18446744073709551616

theorem SC_pos : (0 : ℚ) < SC := by unfold SC; norm_num

/-- Rounding down to a multiple of `2⁻⁶⁴`. -/
def rdn (q : ℚ) : ℚ := (⌊q * SC⌋ : ℚ) / SC

/-- Rounding up to a multiple of `2⁻⁶⁴`. -/
def rup (q : ℚ) : ℚ := (⌈q * SC⌉ : ℚ) / SC

theorem rdn_le (q : ℚ) : rdn q ≤ q := by
  rw [rdn, div_le_iff₀ SC_pos]; exact Int.floor_le _

theorem le_rup (q : ℚ) : q ≤ rup q := by
  rw [rup, le_div_iff₀ SC_pos]; exact Int.le_ceil _

theorem rdn_nonneg {q : ℚ} (hq : 0 ≤ q) : 0 ≤ rdn q := by
  rw [rdn]
  have : (0 : ℚ) ≤ (⌊q * SC⌋ : ℚ) := by
    exact_mod_cast Int.floor_nonneg.mpr (mul_nonneg hq SC_pos.le : (0 : ℚ) ≤ q * SC)
  exact div_nonneg this SC_pos.le

theorem rup_lt (q : ℚ) : rup q < q + 1 / SC := by
  rw [rup, div_lt_iff₀ SC_pos, add_mul, one_div, inv_mul_cancel₀ SC_pos.ne']
  exact Int.ceil_lt_add_one _

/-! ## Horner forms of the Taylor polynomials -/

/-- `sinT NT x` in Horner form. -/
def sinH (x : ℚ) : ℚ :=
  let z := x * x
  x * (1 - z / 6 * (1 - z / 20 * (1 - z / 42 * (1 - z / 72 * (1 - z / 110 * (1 - z / 156 *
    (1 - z / 210 * (1 - z / 272 * (1 - z / 342 * (1 - z / 420))))))))))

/-- `cosT NT x` in Horner form. -/
def cosH (x : ℚ) : ℚ :=
  let z := x * x
  1 - z / 2 * (1 - z / 12 * (1 - z / 30 * (1 - z / 56 * (1 - z / 90 * (1 - z / 132 *
    (1 - z / 182 * (1 - z / 240 * (1 - z / 306 * (1 - z / 380)))))))))

/-- `errT NT x = 2 x²²/22!`. -/
def errH (x : ℚ) : ℚ :=
  let z := x * x
  let z2 := z * z
  let z4 := z2 * z2
  let z8 := z4 * z4
  2 * (z8 * z2 * z) / 1124000727777607680000

theorem sinH_eq (x : ℚ) : sinH x = sinT NT x := by
  simp only [sinH, sinT, NT, Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]
  push_cast; ring

theorem cosH_eq (x : ℚ) : cosH x = cosT NT x := by
  simp only [cosH, cosT, NT, Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]
  push_cast; ring

theorem errH_eq (x : ℚ) : errH x = errT NT x := by
  simp only [errH, errT, NT, Nat.factorial]
  push_cast; ring

/-! ## The enclosures -/

/-- The rounded-down argument `π_lo y/4`. -/
def hLo (y : ℚ) : ℚ := rdn (piLo * y / 4)

/-- `2⁻⁶²`, a bound for `π y/4 - hLo y`. -/
def dlt : ℚ := 1 / 4611686018427387904

/-- Lower enclosure of `sin(π y/4)`: the Taylor bound at `hLo y ≤ π y/4`. -/
def sL (y : ℚ) : ℚ := rdn (max 0 (sinH (hLo y) - errH (hLo y)))

/-- Upper enclosure of `sin(π y/4)`: the Taylor bound at `hLo y`, plus `dlt` (`sin` is
`1`-Lipschitz). -/
def sU (y : ℚ) : ℚ := rup (sinH (hLo y) + errH (hLo y) + dlt)

/-- Lower enclosure of `cos(π y/4)`: the Taylor bound at `hLo y`, minus `dlt`. -/
def cL (y : ℚ) : ℚ := rdn (max 0 (cosH (hLo y) - errH (hLo y) - dlt))

/-- Upper enclosure of `cos(π y/4)`: the Taylor bound at `hLo y ≤ π y/4`. -/
def cU (y : ℚ) : ℚ := rup (min 1 (cosH (hLo y) + errH (hLo y)))

theorem sL_nonneg (y : ℚ) : 0 ≤ sL y := rdn_nonneg (le_max_left _ _)

theorem taylor_cond {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    |x| / ((2 * NT).succ : ℝ) ≤ 1 / 2 := by
  rw [abs_of_nonneg hx0, div_le_iff₀ (by positivity)]
  simp only [NT]; push_cast; linarith

/-- The Taylor bounds at a rational point of `[0, 1]`, in Horner form. -/
theorem horner_bounds {x : ℚ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    ((sinH x - errH x : ℚ) : ℝ) ≤ Real.sin x ∧ Real.sin x ≤ ((sinH x + errH x : ℚ) : ℝ) ∧
      ((cosH x - errH x : ℚ) : ℝ) ≤ Real.cos x ∧ Real.cos x ≤ ((cosH x + errH x : ℚ) : ℝ) := by
  have hx0' : (0 : ℝ) ≤ x := by exact_mod_cast hx0
  have hx1' : (x : ℝ) ≤ 1 := by exact_mod_cast hx1
  obtain ⟨hs, hc⟩ := sin_cos_taylor NT x (taylor_cond hx0' hx1')
  rw [abs_of_nonneg hx0'] at hs hc
  have e1 : ((sinH x : ℚ) : ℝ) = sinT NT (x : ℝ) := by rw [sinH_eq, cast_sinT]
  have e2 : ((cosH x : ℚ) : ℝ) = cosT NT (x : ℝ) := by rw [cosH_eq, cast_cosT]
  have e3 : ((errH x : ℚ) : ℝ) = errT NT (x : ℝ) := by rw [errH_eq, cast_errT]
  push_cast
  rw [e1, e2, e3]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith [abs_le.mp hs, abs_le.mp hc]

/-- **Enclosures at a grid point.** -/
theorem enclose (y : ℚ) (hy0 : 0 ≤ y) (hy1 : y ≤ 1) :
    (sL y : ℝ) ≤ Real.sin (Real.pi * y / 4) ∧ Real.sin (Real.pi * y / 4) ≤ (sU y : ℝ) ∧
      (cL y : ℝ) ≤ Real.cos (Real.pi * y / 4) ∧ Real.cos (Real.pi * y / 4) ≤ (cU y : ℝ) := by
  have hy0' : (0 : ℝ) ≤ y := by exact_mod_cast hy0
  have hy1' : (y : ℝ) ≤ 1 := by exact_mod_cast hy1
  have hpL := piLo_lt
  have hpH := pi_lt_piHi
  have hpL0 : (0 : ℚ) < piLo := by unfold piLo; norm_num
  -- the rounded argument and its distance to `h = π y/4`
  have hlo0 : 0 ≤ hLo y := rdn_nonneg (by positivity)
  have hlo1 : ((hLo y : ℚ) : ℝ) ≤ Real.pi * y / 4 := by
    have h1 : hLo y ≤ piLo * y / 4 := rdn_le _
    have h1' : ((hLo y : ℚ) : ℝ) ≤ (piLo : ℝ) * y / 4 := by exact_mod_cast h1
    nlinarith
  have hdist : Real.pi * y / 4 - ((hLo y : ℚ) : ℝ) ≤ (dlt : ℝ) := by
    have h1 : piLo * y / 4 - 1 / SC < hLo y := by
      have := rup_lt (piLo * y / 4)
      unfold hLo rdn
      have hS := SC_pos
      rw [lt_div_iff₀ hS, sub_mul, one_div, inv_mul_cancel₀ hS.ne']
      exact Int.sub_one_lt_floor _
    have h1' : ((piLo * y / 4 - 1 / SC : ℚ) : ℝ) ≤ ((hLo y : ℚ) : ℝ) := by exact_mod_cast h1.le
    have h2 : (piHi - piLo) / 4 + 1 / SC ≤ dlt := by unfold piHi piLo SC dlt; norm_num
    have h2' : (((piHi - piLo) / 4 + 1 / SC : ℚ) : ℝ) ≤ (dlt : ℝ) := by exact_mod_cast h2
    push_cast at h1' h2'
    have h3 : (piHi - piLo : ℝ) * y ≤ (piHi - piLo : ℝ) := by
      have : (0 : ℝ) ≤ piHi - piLo := by linarith
      nlinarith
    nlinarith
  have hlo1q : hLo y ≤ 1 := by
    have : ((hLo y : ℚ) : ℝ) ≤ 1 := hlo1.trans (by nlinarith [Real.pi_lt_four])
    exact_mod_cast this
  obtain ⟨sl1, su1, cl1, cu1⟩ := horner_bounds hlo0 hlo1q
  have hlo0' : (0 : ℝ) ≤ ((hLo y : ℚ) : ℝ) := by exact_mod_cast hlo0
  have hh : Real.pi * y / 4 ≤ Real.pi / 2 := by
    have : Real.pi * y ≤ Real.pi := by nlinarith [Real.pi_pos]
    linarith [Real.pi_pos]
  set h := Real.pi * y / 4
  set hL : ℝ := ((hLo y : ℚ) : ℝ)
  -- `sin` and `cos` on `[hL, h]`: monotone, and `1`-Lipschitz
  have hsmono : Real.sin hL ≤ Real.sin h :=
    Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos]) hh hlo1
  have hcmono : Real.cos h ≤ Real.cos hL :=
    Real.cos_le_cos_of_nonneg_of_le_pi hlo0' (by linarith [Real.pi_pos]) hlo1
  have hslip : Real.sin h ≤ Real.sin hL + (h - hL) := by
    have := Real.abs_sin_sub_sin_le h hL
    rw [abs_of_nonneg (by linarith : (0 : ℝ) ≤ h - hL)] at this
    linarith [le_abs_self (Real.sin h - Real.sin hL)]
  have hclip : Real.cos hL - (h - hL) ≤ Real.cos h := by
    have := Real.abs_cos_sub_cos_le hL h
    rw [abs_of_nonpos (by linarith : hL - h ≤ 0)] at this
    linarith [le_abs_self (Real.cos hL - Real.cos h)]
  have hs0 : 0 ≤ Real.sin h := Real.sin_nonneg_of_nonneg_of_le_pi (hlo0'.trans hlo1) (by linarith)
  have hc0 : 0 ≤ Real.cos h := Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], hh⟩
  push_cast at sl1 su1 cl1 cu1
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- `sL`
    have e := rdn_le (max 0 (sinH (hLo y) - errH (hLo y)))
    have e' : ((sL y : ℚ) : ℝ) ≤ ((max 0 (sinH (hLo y) - errH (hLo y)) : ℚ) : ℝ) := by
      exact_mod_cast e
    refine e'.trans ?_
    rw [Rat.cast_max, Rat.cast_zero, Rat.cast_sub]
    exact max_le hs0 (by linarith)
  · -- `sU`
    have e := le_rup (sinH (hLo y) + errH (hLo y) + dlt)
    have e' : ((sinH (hLo y) + errH (hLo y) + dlt : ℚ) : ℝ) ≤ ((sU y : ℚ) : ℝ) := by
      exact_mod_cast e
    push_cast at e'
    linarith
  · -- `cL`
    have e := rdn_le (max 0 (cosH (hLo y) - errH (hLo y) - dlt))
    have e' : ((cL y : ℚ) : ℝ) ≤ ((max 0 (cosH (hLo y) - errH (hLo y) - dlt) : ℚ) : ℝ) := by
      exact_mod_cast e
    refine e'.trans ?_
    rw [Rat.cast_max, Rat.cast_zero, Rat.cast_sub, Rat.cast_sub]
    exact max_le hc0 (by linarith)
  · -- `cU`
    have e := le_rup (min 1 (cosH (hLo y) + errH (hLo y)))
    have e' : ((min 1 (cosH (hLo y) + errH (hLo y)) : ℚ) : ℝ) ≤ ((cU y : ℚ) : ℝ) := by
      exact_mod_cast e
    refine le_trans ?_ e'
    rw [Rat.cast_min, Rat.cast_one, Rat.cast_add]
    exact le_min (Real.cos_le_one _) (by linarith)

end ProjectiveAngle.Interval
