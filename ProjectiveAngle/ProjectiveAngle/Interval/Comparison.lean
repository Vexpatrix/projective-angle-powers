import ProjectiveAngle.Interval.Grid

/-!
# §4. Rational lower bounds for both margins on one closed interval

We use the same split at 19/20 and the same multiplier 63/100 in both implementations.
The two minima in the real and rational definitions encode simultaneous tests.
-/

open Real

namespace ProjectiveAngle.Interval

noncomputable def margin (s c Y : ℝ) : ℝ :=
  let u := 1-2*s^2
  min (max (u^2) (0.95*u) - (1-Y))
    ((1-Y)*(1+0.63*(s*(1-2*s*c)/max 0.95 c)) - (0.63*u+0.37*u^2))

def lower (sl su _cl cu yl yu : ℚ) : ℚ :=
  let d := max 0 (1-2*su^2)
  let u := 1-2*sl^2
  let f := sl*max 0 (1-2*su*cu)/max (95/100) cu
  min (max (d^2) (95/100*d) - (1-min yl 1))
    (max 0 (1-yu)*(1+63/100*f) - (63/100*u+37/100*u^2))

-- The interval interface does not assume Y ≤ 1. Use its positive part here too.
noncomputable def comparison : Ineq where
  E s c Y := margin s c (min Y 1)
  L := lower
  sound := by
    intro sl su cl cu yl yu s c Y hsl hls hsu _ hcu hly hyu hsc hs hle
    have hc := hs.trans hle
    have h0 : 0 ≤ (sl : ℝ) := by exact_mod_cast hsl
    have hp : 0 ≤ 1-2*s^2 := by nlinarith
    have ht : 0 ≤ 1-2*s*c := by nlinarith [sq_nonneg (c-s)]
    have hu := hs.trans hsu
    have hd : max 0 (1-2*(su : ℝ)^2) ≤ 1-2*s^2 :=
      max_le hp (by nlinarith)
    have he : 1-2*s^2 ≤ 1-2*(sl : ℝ)^2 := by nlinarith
    have hf : (sl : ℝ)*max 0 (1-2*(su : ℝ)*cu)/max (95/100) (cu : ℝ) ≤
        s*(1-2*s*c)/max (95/100) c := by
      have hmul := mul_le_mul hsu hcu hc hu
      exact div_le_div₀ (mul_nonneg hs ht) (mul_le_mul hls (max_le ht (by linarith)) (le_max_left ..) hs)
        (lt_max_of_lt_left (by norm_num)) (max_le_max le_rfl hcu)
    have hff : 0 ≤ s*(1-2*s*c)/max (95/100) c :=
      div_nonneg (mul_nonneg hs ht) (le_max_of_le_left (by norm_num))
    unfold lower margin
    dsimp only
    push_cast
    norm_num only [show (0.95 : ℝ) = 95/100 by norm_num,
      show (0.63 : ℝ) = 63/100 by norm_num, show (0.37 : ℝ) = 37/100 by norm_num]
    apply min_le_min
    · apply sub_le_sub
      · exact max_le_max (pow_le_pow_left₀ (le_max_left ..) hd 2)
          (mul_le_mul_of_nonneg_left hd (by norm_num))
      · exact sub_le_sub_left (min_le_min hly le_rfl) _
    · apply sub_le_sub
      · have hx : 0 ≤ (sl : ℝ)*max 0 (1-2*(su : ℝ)*cu)/max (95/100) (cu : ℝ) :=
          div_nonneg (mul_nonneg h0 (le_max_left ..)) (le_max_of_le_left (by norm_num))
        apply mul_le_mul _ (by linarith only [hf]) (by positivity)
        · exact sub_nonneg.mpr (min_le_right ..)
        · exact max_le (sub_nonneg.mpr (min_le_right ..))
            (sub_le_sub_left ((min_le_left Y 1).trans hyu) _)
      · linarith only [he, pow_le_pow_left₀ hp he 2]

/-- A grid chunk starting at `a` and ending at `b`. -/
def checkFT (I : Ineq) (p q : ℕ) (a b : ℚ) : List (ℚ × ℚ × ℚ) → Bool
  | [] => false
  | (y0, yl0, yu0) :: rest =>
    decide (y0 = a) && decide (lastY rest y0 = b) && !rest.isEmpty &&
      check I p q ((y0, yl0, yu0) :: rest)

theorem checkFT_sound (I : Ineq) {p q : ℕ} (hq : 0 < q) {a b : ℚ} {data : List (ℚ × ℚ × ℚ)}
    (h : checkFT I p q a b data = true) :
    ∀ y : ℝ, (a : ℝ) ≤ y → y ≤ b →
      0 < I.E (sin (π * y / 4)) (cos (π * y / 4)) (y ^ ((p : ℝ) / q)) := by
  cases data with
  | nil => simp [checkFT] at h
  | cons x rest =>
    obtain ⟨y0, yl0, yu0⟩ := x
    simp only [checkFT, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true',
      List.isEmpty_eq_false_iff] at h
    obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
    intro y hy1 hy2
    subst h1
    rw [← h2] at hy2
    exact check_sound I hq h3 h4 y hy1 hy2

/-- Gluing two consecutive ranges. -/
theorem glue {P : ℝ → Prop} {a b c : ℚ} (h1 : ∀ y : ℝ, (a : ℝ) ≤ y → y ≤ b → P y)
    (h2 : ∀ y : ℝ, (b : ℝ) ≤ y → y ≤ c → P y) : ∀ y : ℝ, (a : ℝ) ≤ y → y ≤ c → P y := by
  intro y ha hc
  rcases le_total y b with h | h
  · exact h1 y ha h
  · exact h2 y h hc

end ProjectiveAngle.Interval
