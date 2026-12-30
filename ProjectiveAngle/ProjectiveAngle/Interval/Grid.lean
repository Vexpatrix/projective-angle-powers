import ProjectiveAngle.Interval.Primitives
import ProjectiveAngle.Interval.Rpow

/-!
# The grid checker

An inequality `E(sin(πy/4), cos(πy/4), y^λ) > 0` on `[y₀, y_N] ⊆ [0, 1]` is certified by a sorted
grid `y₀ < y₁ < … < y_N` with enclosures of `y_k^λ`: on each `[y_k, y_{k+1}]` the primitives are
enclosed by their endpoint values (`sin` increases, `cos` decreases, `y^λ` increases), and a
rational lower bound `L` of `E` from these enclosures is checked to be positive.
-/

namespace ProjectiveAngle.Interval

/-- An inequality with a rational lower bound from primitive enclosures. -/
structure Ineq where
  /-- The real expression `E(s, c, Y)` with `s = sin(t/2)`, `c = cos(t/2)`, `Y = (2t/π)^λ`. -/
  E : ℝ → ℝ → ℝ → ℝ
  /-- A lower bound from `s ∈ [sl, su]`, `c ∈ [cl, cu]`, `Y ∈ [yl, yu]`. -/
  L : ℚ → ℚ → ℚ → ℚ → ℚ → ℚ → ℚ
  sound : ∀ (sl su cl cu yl yu : ℚ) (s c Y : ℝ), 0 ≤ sl → (sl : ℝ) ≤ s → s ≤ su →
    (cl : ℝ) ≤ c → c ≤ cu → (yl : ℝ) ≤ Y → Y ≤ yu → s ^ 2 + c ^ 2 = 1 → 0 ≤ s → s ≤ c →
    (L sl su cl cu yl yu : ℝ) ≤ E s c Y

/-- The data carried from one grid point to the next: `(y, sL y, cU y, YL)`. -/
structure Acc where
  y : ℚ
  sl : ℚ
  cu : ℚ
  yl : ℚ

/-- Check the intervals from the accumulator to the remaining points. -/
def checkAux (I : Ineq) (p q : ℕ) : Acc → List (ℚ × ℚ × ℚ) → Bool
  | _, [] => true
  | a, (y1, yl1, yu1) :: rest =>
    rpowOK p q y1 yl1 yu1 && decide (a.y ≤ y1) && decide (y1 ≤ 1) &&
      decide (0 < I.L a.sl (sU y1) (cL y1) a.cu a.yl yu1) &&
      checkAux I p q ⟨y1, sL y1, cU y1, yl1⟩ rest

/-- Check a whole grid, given as `(y, YL, YU)` triples. -/
def check (I : Ineq) (p q : ℕ) : List (ℚ × ℚ × ℚ) → Bool
  | [] => false
  | (y0, yl0, yu0) :: rest =>
    decide (0 ≤ y0) && rpowOK p q y0 yl0 yu0 && checkAux I p q ⟨y0, sL y0, cU y0, yl0⟩ rest

/-- The last grid point. -/
def lastY : List (ℚ × ℚ × ℚ) → ℚ → ℚ
  | [], y => y
  | (y1, _, _) :: rest, _ => lastY rest y1

/-- The primitive values at a real point. -/
noncomputable def prim (p q : ℕ) (y : ℝ) : ℝ × ℝ × ℝ :=
  (Real.sin (Real.pi * y / 4), Real.cos (Real.pi * y / 4), y ^ ((p : ℝ) / q))

theorem sin_mono {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    Real.sin (Real.pi * a / 4) ≤ Real.sin (Real.pi * b / 4) := by
  apply Real.sin_le_sin_of_le_of_le_pi_div_two <;> nlinarith [Real.pi_pos]

theorem cos_anti {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    Real.cos (Real.pi * b / 4) ≤ Real.cos (Real.pi * a / 4) := by
  apply Real.cos_le_cos_of_nonneg_of_le_pi <;> nlinarith [Real.pi_pos]

/-- The real facts at a point `y ∈ [0, 1]`. -/
theorem prim_facts {y : ℝ} (hy0 : 0 ≤ y) (hy1 : y ≤ 1) :
    Real.sin (Real.pi * y / 4) ^ 2 + Real.cos (Real.pi * y / 4) ^ 2 = 1 ∧
      0 ≤ Real.sin (Real.pi * y / 4) ∧
      Real.sin (Real.pi * y / 4) ≤ Real.cos (Real.pi * y / 4) := by
  refine ⟨Real.sin_sq_add_cos_sq _, Real.sin_nonneg_of_nonneg_of_le_pi (by positivity)
    (by nlinarith [Real.pi_pos]), ?_⟩
  rw [← Real.cos_pi_div_two_sub]
  apply Real.cos_le_cos_of_nonneg_of_le_pi <;> nlinarith [Real.pi_pos]

/-- Soundness of `checkAux`. -/
theorem checkAux_sound (I : Ineq) {p q : ℕ} (hq : 0 < q) :
    ∀ (rest : List (ℚ × ℚ × ℚ)) (a : Acc), rest ≠ [] → 0 ≤ a.y → 0 ≤ a.sl →
      (a.sl : ℝ) ≤ Real.sin (Real.pi * a.y / 4) → Real.cos (Real.pi * a.y / 4) ≤ a.cu →
      (a.yl : ℝ) ≤ (a.y : ℝ) ^ ((p : ℝ) / q) → checkAux I p q a rest = true →
      ∀ y : ℝ, (a.y : ℝ) ≤ y → y ≤ lastY rest a.y →
        0 < I.E (Real.sin (Real.pi * y / 4)) (Real.cos (Real.pi * y / 4)) (y ^ ((p : ℝ) / q)) := by
  intro rest
  induction rest with
  | nil => intro a hne; exact absurd rfl hne
  | cons pt rest ih =>
    intro a _ ha0 hsl0 hsl hcu hyl hchk y hy1 hy2
    obtain ⟨y1, yl1, yu1⟩ := pt
    simp only [checkAux, Bool.and_eq_true, decide_eq_true_eq] at hchk
    obtain ⟨⟨⟨⟨hr1, hle⟩, hy1le⟩, hL⟩, hrest⟩ := hchk
    have ha0' : (0 : ℝ) ≤ a.y := by exact_mod_cast ha0
    have hle' : (a.y : ℝ) ≤ y1 := by exact_mod_cast hle
    have hy1le' : (y1 : ℝ) ≤ 1 := by exact_mod_cast hy1le
    have hy10 : (0 : ℚ) ≤ y1 := ha0.trans hle
    obtain ⟨e1, e2, e3, e4⟩ := enclose y1 hy10 hy1le
    obtain ⟨r1, r2⟩ := rpowOK_sound hq hr1
    have hpq : (0 : ℝ) ≤ (p : ℝ) / q := by positivity
    by_cases hy : y ≤ y1
    · -- the interval `[a.y, y1]`
      have hy0 : 0 ≤ y := ha0'.trans hy1
      have hyle1 : y ≤ 1 := hy.trans hy1le'
      obtain ⟨hsc, hs0, hsc'⟩ := prim_facts hy0 hyle1
      have := I.sound a.sl (sU y1) (cL y1) a.cu a.yl yu1 _ _ _ hsl0
        (hsl.trans (sin_mono ha0' hy1 hyle1)) ((sin_mono hy0 hy hy1le').trans e2)
        (e3.trans (cos_anti hy0 hy hy1le')) ((cos_anti ha0' hy1 hyle1).trans hcu)
        (hyl.trans (Real.rpow_le_rpow ha0' hy1 hpq))
        ((Real.rpow_le_rpow hy0 hy hpq).trans r2) hsc hs0 hsc'
      have hL' : (0 : ℝ) < I.L a.sl (sU y1) (cL y1) a.cu a.yl yu1 := by exact_mod_cast hL
      linarith
    · -- the remaining points
      push Not at hy
      have hne : rest ≠ [] := by
        intro h; subst h; simp only [lastY] at hy2; linarith
      have hsl1 : (0 : ℚ) ≤ sL y1 := sL_nonneg y1
      have := ih ⟨y1, sL y1, cU y1, yl1⟩ hne hy10 hsl1 e1 e4 r1 hrest y hy.le
      simp only [lastY] at hy2
      exact this hy2

/-- **Soundness of the grid checker.** -/
theorem check_sound (I : Ineq) {p q : ℕ} (hq : 0 < q) {y0 yl0 yu0 : ℚ}
    {rest : List (ℚ × ℚ × ℚ)} (hne : rest ≠ []) (h : check I p q ((y0, yl0, yu0) :: rest) = true) :
    ∀ y : ℝ, (y0 : ℝ) ≤ y → y ≤ lastY rest y0 →
      0 < I.E (Real.sin (Real.pi * y / 4)) (Real.cos (Real.pi * y / 4)) (y ^ ((p : ℝ) / q)) := by
  simp only [check, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨h0, hr⟩, haux⟩ := h
  have hy1 : y0 ≤ 1 := by
    cases rest with
    | nil => exact absurd rfl hne
    | cons pt rest' =>
      obtain ⟨y1, yl1, yu1⟩ := pt
      simp only [checkAux, Bool.and_eq_true, decide_eq_true_eq] at haux
      exact haux.1.1.1.2.trans haux.1.1.2
  obtain ⟨e1, -, -, e4⟩ := enclose y0 h0 hy1
  exact checkAux_sound I hq rest ⟨y0, sL y0, cU y0, yl0⟩ hne h0 (sL_nonneg y0) e1 e4
    (rpowOK_sound hq hr).1 haux

end ProjectiveAngle.Interval
