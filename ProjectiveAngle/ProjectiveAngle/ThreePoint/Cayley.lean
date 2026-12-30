import ProjectiveAngle.ThreePoint.Real
import ProjectiveAngle.CayleyPlane.Link
import ProjectiveAngle.Statements

/-!
# Lemma 1 on the Cayley plane

§2. Real compression in the standard block.

After the automorphism `g` of two-point homogeneity, `Π_x`, `Π_y` are the projections onto
`(c, ±s, 0)` and `Z = g(Π_z)` has `a² = Z₁₁`, `b² = Z₂₂`, `h = Re Z₁₂`; the squared overlaps are
`c²a² + s²b² ± 2cs h` (`inner_rproj`), and `Π_{e₋} = g⁻¹(E₂₂)` (`emH_block`).
-/

open Quaternion

namespace ProjectiveAngle

open H3

namespace ThreePoint

/-- A `2 × 2` real quadratic form that is nonnegative on unit vectors has `h² ≤ AB`. -/
theorem sq_le_of_unit_nonneg {A B h : ℝ}
    (hq : ∀ p q : ℝ, p ^ 2 + q ^ 2 = 1 → 0 ≤ p ^ 2 * A + q ^ 2 * B + 2 * (p * q) * h) :
    h ^ 2 ≤ A * B := by
  -- extend to all vectors by homogeneity
  have hall : ∀ p q : ℝ, 0 ≤ p ^ 2 * A + q ^ 2 * B + 2 * (p * q) * h := by
    intro p q
    by_cases h0 : p ^ 2 + q ^ 2 = 0
    · have hp : p = 0 := by nlinarith [sq_nonneg p, sq_nonneg q]
      have hq' : q = 0 := by nlinarith [sq_nonneg p, sq_nonneg q]
      subst hp hq'; simp
    · have hr : 0 < p ^ 2 + q ^ 2 := lt_of_le_of_ne (by positivity) (Ne.symm h0)
      set r := Real.sqrt (p ^ 2 + q ^ 2)
      have hr2 : r ^ 2 = p ^ 2 + q ^ 2 := Real.sq_sqrt hr.le
      have hr0 : 0 < r := Real.sqrt_pos.mpr hr
      have := hq (p / r) (q / r) (by field_simp; linarith)
      have e : (p / r) ^ 2 * A + (q / r) ^ 2 * B + 2 * (p / r * (q / r)) * h =
          (p ^ 2 * A + q ^ 2 * B + 2 * (p * q) * h) / r ^ 2 := by field_simp
      rw [e] at this
      exact (div_nonneg_iff.mp this).elim (fun h' => h'.1) (fun h' => by nlinarith [h'.2])
  have hA : 0 ≤ A := by simpa using hall 1 0
  rcases hA.lt_or_eq with hA0 | hA0
  · have := hall h (-A)
    nlinarith
  · -- `A = 0` forces `h = 0`
    subst hA0
    by_contra hneg
    have hh : h ≠ 0 := by intro h0; apply hneg; rw [h0]; simp
    have := hall (-(B + 1) / (2 * h)) 1
    have e : (-(B + 1) / (2 * h)) ^ 2 * 0 + 1 ^ 2 * B + 2 * (-(B + 1) / (2 * h) * 1) * h = -1 := by
      field_simp; ring
    linarith

/-- `g(θ) = √v - v` when `cos θ = √v`. -/
theorem g_eq_of_cos {θ v : ℝ} (hv : 0 ≤ v) (hc : Real.cos θ = Real.sqrt v) :
    g θ = Real.sqrt v - v := by
  rw [g, hc, mul_sub, mul_one, Real.mul_self_sqrt hv]

end ThreePoint

open ThreePoint

/-- **Lemma 1 on the Cayley plane.** -/
theorem threePoint_cayley : Statements.ThreePointEstimates Octonion 3 := by
  intro x y z ht0 ht1
  set t := angle x y
  have hX := isPoint_pt x
  have hY := isPoint_pt y
  have hZ := isPoint_pt z
  have hxy : H3.inner (pt x) (pt y) = Real.cos t ^ 2 := (cos_angle_sq x y).symm
  obtain ⟨g0, hgx, hgy⟩ := two_point_homogeneity hX hY ht0 ht1 hxy
  set c := Real.cos (t / 2)
  set s := Real.sin (t / 2)
  obtain ⟨hs0, hsc, hcs, -, -⟩ := half_angle_facts ht0 ht1
  have hc2 : Real.cos t = c ^ 2 - s ^ 2 := by
    have := Real.cos_two_mul (t / 2)
    rw [show 2 * (t / 2) = t by ring] at this
    rw [this]; simp only [c, s]; linarith
  set Z := g0 (pt z)
  have hZ' := g0.isPoint hZ
  obtain ⟨nA, nB, nC⟩ := hZ'.a_nonneg
  have htr := hZ'.2
  unfold H3.tr at htr
  -- `a² = Z₁₁`, `b² = Z₂₂`, `h = Re Z₁₂`
  set a := Real.sqrt Z.a1
  set b := Real.sqrt Z.a2
  set h := Octonion.re Z.x3
  have ha2 : a ^ 2 = Z.a1 := Real.sq_sqrt nA
  have hb2 : b ^ 2 = Z.a2 := Real.sq_sqrt nB
  have hab : a ^ 2 + b ^ 2 ≤ 1 := by rw [ha2, hb2]; linarith
  -- positivity of the real compression of `Π_z`
  have hcomp : ∀ p q : ℝ, p ^ 2 + q ^ 2 = 1 → 0 ≤ p ^ 2 * Z.a1 + q ^ 2 * Z.a2 + 2 * (p * q) * h := by
    intro p q hpq
    have hR := mat12_orth (p := p) (q := q) (r := -q) (s := p) (by linarith) (by linarith) (by ring)
    have := (a1_mem_Icc ((orthAut _ hR).isPoint hZ').1).1
    rw [orthAut_mat12] at this
    simp only at this
    linarith
  have hh : |h| ≤ a * b := by
    have hsq := sq_le_of_unit_nonneg hcomp
    rw [← ha2, ← hb2, ← mul_pow] at hsq
    exact abs_le_of_sq_le_sq' hsq (by positivity) |> fun h' => abs_le.mpr h'
  -- the overlaps
  have hvx : H3.inner (pt x) (pt z) = c ^ 2 * a ^ 2 + s ^ 2 * b ^ 2 + 2 * c * s * h := by
    rw [← g0.map_inner, hgx, inner_rproj, ha2, hb2]; ring
  have hvy : H3.inner (pt y) (pt z) = c ^ 2 * a ^ 2 + s ^ 2 * b ^ 2 - 2 * c * s * h := by
    rw [← g0.map_inner, hgy, inner_rproj, ha2, hb2]; ring
  -- `b² = tr(Π_{e₋} Π_z)`
  have hbe : RealPart.re (eMinus x y * z.proj).trace = b ^ 2 := by
    rw [eMinus_eq, ← toMatrix_pt z, re_trace_toMatrix_mul, ← g0.map_inner, Aut.map_emH, hgx, hgy,
      hc2, emH_block hcs (by nlinarith) (by nlinarith), inner_E22, hb2]
  have hgx' : g (angle x z) = Real.sqrt (c ^ 2 * a ^ 2 + s ^ 2 * b ^ 2 + 2 * c * s * h) -
      (c ^ 2 * a ^ 2 + s ^ 2 * b ^ 2 + 2 * c * s * h) := by
    rw [← hvx]
    exact g_eq_of_cos (inner_mem_Icc hX hZ).1 (cos_angle x z)
  have hgy' : g (angle y z) = Real.sqrt (c ^ 2 * a ^ 2 + s ^ 2 * b ^ 2 - 2 * c * s * h) -
      (c ^ 2 * a ^ 2 + s ^ 2 * b ^ 2 - 2 * c * s * h) := by
    rw [← hvy]
    exact g_eq_of_cos (inner_mem_Icc hY hZ).1 (cos_angle y z)
  rw [hbe, Real.sqrt_sq (Real.sqrt_nonneg _), hgx', hgy']
  exact three_point_real ht0 ht1 (Real.sqrt_nonneg _) (Real.sqrt_nonneg _) hab hh

end ProjectiveAngle
