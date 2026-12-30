import ProjectiveAngle.CayleyPlane.Blocks

/-!
# Two-point homogeneity of the Cayley plane

Points of `𝕆P²` are the trace-one idempotents of `h₃(𝕆)`. Automorphisms map points to points.
This file proves the normal form for a pair in a real two by two block used in §2.
-/

open Quaternion

namespace ProjectiveAngle

open Octonion

namespace H3

noncomputable section

/-- A point of the Cayley plane: a trace-one idempotent. -/
def IsPoint (X : H3) : Prop := jsq X = X ∧ tr X = 1

theorem Aut.isPoint (g : Aut) {X : H3} (h : IsPoint X) : IsPoint (g X) :=
  ⟨by rw [← g.map_jsq, h.1], by rw [g.map_tr, h.2]⟩

/-- The rank-one relations of a point, from `y^# = 0`. -/
theorem IsPoint.rank_one {y : H3} (hy : IsPoint y) :
    y.a2 * y.a3 = normSq y.x1 ∧ y.a3 * y.a1 = normSq y.x2 ∧ y.a1 * y.a2 = normSq y.x3 := by
  have h := sharp_eq_zero hy.1 hy.2
  have e1 := congrArg H3.a1 h
  have e2 := congrArg H3.a2 h
  have e3 := congrArg H3.a3 h
  simp only [sharp] at e1 e2 e3
  exact ⟨by linarith [show (0 : H3).a1 = 0 from rfl], by linarith [show (0 : H3).a2 = 0 from rfl],
    by linarith [show (0 : H3).a3 = 0 from rfl]⟩

theorem normSq_eq_zero_iff {a : Octonion} : normSq a = 0 ↔ a = 0 :=
  ⟨eq_zero_of_normSq_eq_zero, fun h => by rw [h]; simp [Octonion.normSq]⟩

/-- Triple automorphisms fix `E₁₁`. -/
theorem Triple.toAut_E11 (T : Triple) : T.toAut E11 = E11 := by
  rw [Triple.toAut_apply]; simp [E11, map_zero]

/-- Automorphisms in the `(2, 3)` plane fix `E₁₁`. -/
theorem orthAut_mat23_E11 {p q r s : ℝ} (h : (mat23 p q r s).transpose * mat23 p q r s = 1) :
    orthAut (mat23 p q r s) h E11 = E11 := by
  rw [orthAut_mat23]; ext <;> simp [E11, re, ofReal]

theorem star_zero' : star (0 : Octonion) = 0 := by octo_ring

/-- The key alignment: for a unit `u` with `u² = (n₃ n₂)⁻¹ x̄₃ x̄₂`, the conjugate of `x₃ u` is
`(n₃/n₂) (u x₂)`, where `n₃ = |x₃|` and `n₂ > 0`. -/
theorem align_entries {x2 x3 u : Octonion} {n2 n3 : ℝ} (hn3 : n3 ^ 2 = normSq x3) (h2 : 0 < n2) (h3 : 0 < n3) (hu : normSq u = 1)
    (huu : u * u = (n3 * n2)⁻¹ • (star x3 * star x2)) :
    star (x3 * u) = (n3 / n2) • (u * x2) := by
  have hw : (x3 * u) * u = ((n3 / n2) • (star x2 * star u)) * u := by
    rw [mul_mul_self, huu, mul_smul', mul_star_mul, smul_smul, smul_mul', mul_star_mul', hu,
      one_smul, ← hn3]
    congr 1
    field_simp
  have hcancel : ∀ w : Octonion, w * u * star u = w := fun w => by rw [mul_mul_star, hu, one_smul]
  have : x3 * u = (n3 / n2) • (star x2 * star u) := by
    rw [← hcancel (x3 * u), hw, hcancel]
  rw [this, star_smul', star_mul', star_star', star_star']

/-- An automorphism fixing `E₁₁` clears the `(3, 1)` entry `x₂`. -/
theorem exists_aut_kill_x2 (y : H3) :
    ∃ g : Aut, g E11 = E11 ∧ (g y).x2 = 0 ∧ (g y).a1 = y.a1 := by
  by_cases h2 : y.x2 = 0
  · exact ⟨Aut.refl, rfl, h2, rfl⟩
  by_cases h3 : y.x3 = 0
  · -- swap the coordinates `2` and `3`
    have hR := mat23_orth (p := 0) (q := 1) (r := 1) (s := 0) (by norm_num) (by norm_num)
      (by norm_num)
    refine ⟨orthAut _ hR, orthAut_mat23_E11 hR, ?_, ?_⟩
    · rw [orthAut_mat23]; simp [h3, star_zero']
    · rw [orthAut_mat23]
  -- the general case: a Moufang triple aligns `x₃` with `x̄₂`, then a reflection
  have hp2 : 0 < normSq y.x2 := lt_of_le_of_ne (normSq_nonneg _)
    (fun h => h2 (normSq_eq_zero_iff.mp h.symm))
  have hp3 : 0 < normSq y.x3 := lt_of_le_of_ne (normSq_nonneg _)
    (fun h => h3 (normSq_eq_zero_iff.mp h.symm))
  set n2 := Real.sqrt (normSq y.x2)
  set n3 := Real.sqrt (normSq y.x3)
  have hn2 : n2 ^ 2 = normSq y.x2 := Real.sq_sqrt (normSq_nonneg _)
  have hn3 : n3 ^ 2 = normSq y.x3 := Real.sq_sqrt (normSq_nonneg _)
  have h2pos : 0 < n2 := Real.sqrt_pos.mpr hp2
  have h3pos : 0 < n3 := Real.sqrt_pos.mpr hp3
  have he : normSq ((n3 * n2)⁻¹ • (star y.x3 * star y.x2)) = 1 := by
    rw [normSq_smul, normSq_mul, normSq_star, normSq_star, ← hn2, ← hn3]
    field_simp
  obtain ⟨u, hu, huu⟩ := exists_sqrt he
  have hal := align_entries hn3 h2pos h3pos hu huu
  set T := moufang u hu
  set lam := n3 / n2
  set k := Real.sqrt (1 + lam ^ 2)
  have hk2 : k ^ 2 = 1 + lam ^ 2 := Real.sq_sqrt (by positivity)
  have hkpos : 0 < k := Real.sqrt_pos.mpr (by positivity)
  have hR := mat23_orth (p := lam / k) (q := 1 / k) (r := 1 / k) (s := -lam / k)
    (by field_simp; linarith) (by field_simp; linarith) (by field_simp; ring)
  refine ⟨Aut.comp (orthAut _ hR) T.toAut, ?_, ?_, ?_⟩
  · rw [Aut.comp_apply, Triple.toAut_E11, orthAut_mat23_E11]
  · rw [Aut.comp_apply, orthAut_mat23, Triple.toAut_apply]
    show (1 / k) • star (y.x3 * u) + (-lam / k) • (u * y.x2) = 0
    rw [hal, smul_smul, ← add_smul]
    have : 1 / k * lam + -lam / k = 0 := by ring
    rw [this, zero_smul]
  · rw [Aut.comp_apply, orthAut_mat23, Triple.toAut_apply]

theorem smul_ofReal (r t : ℝ) : r • ofReal t = ofReal (r * t) := by unfold ofReal; octo_ring

/-- The point of the real `(1, 2)` block with diagonal `(a, 1 - a)`. -/
def blockPoint (a : ℝ) : H3 := ⟨a, 1 - a, 0, 0, 0, ofReal (Real.sqrt (a * (1 - a)))⟩

/-- An automorphism fixing `E₁₁` moves a point `y` with `y₁₁ > 0` into the real
`2 × 2` block. -/
theorem exists_aut_block {y : H3} (hy : IsPoint y) (h1 : 0 < y.a1) :
    ∃ g : Aut, g E11 = E11 ∧ g y = blockPoint y.a1 := by
  obtain ⟨g1, hg1E, hx2, ha1⟩ := exists_aut_kill_x2 y
  have hy1 := g1.isPoint hy
  obtain ⟨r1, r2, r3⟩ := hy1.rank_one
  rw [hx2, show normSq (0 : Octonion) = 0 by simp [Octonion.normSq]] at r2
  have h1' : 0 < (g1 y).a1 := ha1 ▸ h1
  have ha3 : (g1 y).a3 = 0 := by
    rcases mul_eq_zero.mp r2 with h | h
    · exact h
    · linarith
  rw [ha3, mul_zero] at r1
  have hx1 : (g1 y).x1 = 0 := normSq_eq_zero_iff.mp r1.symm
  have htr := hy1.2
  unfold tr at htr
  have ha2 : (g1 y).a2 = 1 - y.a1 := by rw [← ha1]; linarith
  by_cases h3 : (g1 y).x3 = 0
  · -- already `E₁₁`
    refine ⟨g1, hg1E, ?_⟩
    rw [h3, show normSq (0 : Octonion) = 0 by simp [Octonion.normSq], ha1, ha2] at r3
    have hy1' : y.a1 = 1 := by
      rcases mul_eq_zero.mp r3 with h | h <;> linarith
    ext1
    · exact ha1
    · rw [ha2]; rfl
    · exact ha3
    · exact hx1
    · exact hx2
    · rw [h3, blockPoint, hy1', sub_self, mul_zero, Real.sqrt_zero]
      unfold ofReal; simp; rfl
  · -- make the `(1, 2)` entry real and nonnegative
    have hp3 : 0 < normSq (g1 y).x3 := lt_of_le_of_ne (normSq_nonneg _)
      (fun h => h3 (normSq_eq_zero_iff.mp h.symm))
    set n3 := Real.sqrt (normSq (g1 y).x3)
    have hn3 : n3 ^ 2 = normSq (g1 y).x3 := Real.sq_sqrt (normSq_nonneg _)
    have h3pos : 0 < n3 := Real.sqrt_pos.mpr hp3
    have hu : normSq (n3⁻¹ • star (g1 y).x3) = 1 := by
      rw [Octonion.normSq_smul, normSq_star, ← hn3]; field_simp
    refine ⟨Aut.comp (moufang _ hu).toAut g1, ?_, ?_⟩
    · rw [Aut.comp_apply, hg1E, Triple.toAut_E11]
    · rw [Aut.comp_apply, Triple.toAut_apply]
      ext1
      · exact ha1
      · show (g1 y).a2 = 1 - y.a1; exact ha2
      · show (g1 y).a3 = 0; exact ha3
      · show star (n3⁻¹ • star (g1 y).x3) * (g1 y).x1 * star (n3⁻¹ • star (g1 y).x3) = 0
        rw [hx1, mul_zero, zero_mul]
      · show (n3⁻¹ • star (g1 y).x3) * (g1 y).x2 = 0
        rw [hx2, mul_zero]
      · show (g1 y).x3 * (n3⁻¹ • star (g1 y).x3) = ofReal (Real.sqrt (y.a1 * (1 - y.a1)))
        have hn : n3 = Real.sqrt (y.a1 * (1 - y.a1)) := by
          show Real.sqrt (Octonion.normSq _) = _
          rw [← r3, ha1, ha2]
        rw [mul_smul', mul_star_self, smul_ofReal, ← hn3]
        congr 1
        rw [← hn]
        field_simp

/-- The cyclic permutation automorphism. -/
def cycAut : Aut := orthAut matCyc matCyc_orth

@[simp] theorem cycAut_apply (X : H3) : cycAut X = ⟨X.a2, X.a3, X.a1, X.x2, X.x3, X.x1⟩ :=
  orthAut_matCyc X

theorem IsPoint.a_nonneg {y : H3} (hy : IsPoint y) : 0 ≤ y.a1 ∧ 0 ≤ y.a2 ∧ 0 ≤ y.a3 := by
  have h2 := a1_mem_Icc (cycAut.isPoint hy).1
  have h3 := a1_mem_Icc ((cycAut.comp cycAut).isPoint hy).1
  simp only [Aut.comp_apply, cycAut_apply] at h2 h3
  exact ⟨(a1_mem_Icc hy.1).1, h2.1, h3.1⟩

/-- The rotation in the `(1, 2)` plane taking `blockPoint a` to `E₁₁`. -/
theorem exists_aut_blockPoint_E11 {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) :
    ∃ g : Aut, g (blockPoint a) = E11 := by
  set p := Real.sqrt a
  set q := Real.sqrt (1 - a)
  have hp : p ^ 2 = a := Real.sq_sqrt ha0
  have hq : q ^ 2 = 1 - a := Real.sq_sqrt (by linarith)
  have hpq : Real.sqrt (a * (1 - a)) = p * q := Real.sqrt_mul ha0 _
  have hR := mat12_orth (p := p) (q := q) (r := -q) (s := p) (by nlinarith) (by nlinarith)
    (by ring)
  refine ⟨orthAut _ hR, ?_⟩
  rw [orthAut_mat12]
  simp only [blockPoint, hpq, re_ofReal]
  ext1
  · show p ^ 2 * a + q ^ 2 * (1 - a) + 2 * p * q * (p * q) = 1
    have : p ^ 2 * a + q ^ 2 * (1 - a) + 2 * p * q * (p * q) =
        p ^ 2 * a + q ^ 2 * (1 - a) + 2 * p ^ 2 * q ^ 2 := by ring
    rw [this, hp, hq]; ring
  · show (-q) ^ 2 * a + p ^ 2 * (1 - a) + 2 * -q * p * (p * q) = 0
    have : (-q) ^ 2 * a + p ^ 2 * (1 - a) + 2 * -q * p * (p * q) =
        q ^ 2 * a + p ^ 2 * (1 - a) - 2 * p ^ 2 * q ^ 2 := by ring
    rw [this, hp, hq]; ring
  · rfl
  · show -q • star 0 + p • (0 : Octonion) = 0
    rw [star_zero', smul_zero, smul_zero, add_zero]
  · show p • (0 : Octonion) + q • star 0 = 0
    rw [star_zero', smul_zero, smul_zero, add_zero]
  · show ofReal (p * -q * a + q * p * (1 - a)) + (p * p) • ofReal (p * q) +
        (q * -q) • star (ofReal (p * q)) = 0
    have hs : star (ofReal (p * q)) = ofReal (p * q) := by unfold ofReal; octo_ring
    rw [hs, smul_ofReal, smul_ofReal]
    have h0 : ∀ t : ℝ, ofReal t + ofReal (-t) = 0 := fun t => by unfold ofReal; octo_ring
    have : ofReal (p * -q * a + q * p * (1 - a)) + ofReal (p * p * (p * q)) +
        ofReal (q * -q * (p * q)) = ofReal (p * q * (1 - 2 * a) + p * q * (p ^ 2 - q ^ 2)) := by
      unfold ofReal; octo_ring
    rw [this, hp, hq]
    have : p * q * (1 - 2 * a) + p * q * (a - (1 - a)) = 0 := by ring
    rw [this]; unfold ofReal; simp; rfl

/-- The automorphism group acts transitively on the Cayley plane. -/
theorem exists_aut_E11 {x : H3} (hx : IsPoint x) : ∃ g : Aut, g x = E11 := by
  obtain ⟨n1, n2, n3⟩ := hx.a_nonneg
  have htr := hx.2
  unfold tr at htr
  -- a cyclic permutation makes the first diagonal entry positive
  obtain ⟨g0, hg0, hpos⟩ : ∃ g0 : Aut, IsPoint (g0 x) ∧ 0 < (g0 x).a1 := by
    rcases n1.lt_or_eq with h1 | h1
    · exact ⟨Aut.refl, hx, h1⟩
    rcases n2.lt_or_eq with h2 | h2
    · exact ⟨cycAut, cycAut.isPoint hx, by simpa using h2⟩
    · refine ⟨cycAut.comp cycAut, (cycAut.comp cycAut).isPoint hx, ?_⟩
      simp only [Aut.comp_apply, cycAut_apply]
      linarith
  obtain ⟨g1, -, hg1⟩ := exists_aut_block hg0 hpos
  obtain ⟨m0, m1⟩ := a1_mem_Icc hg0.1
  obtain ⟨g2, hg2⟩ := exists_aut_blockPoint_E11 m0 m1
  exact ⟨(g2.comp g1).comp g0, by simp only [Aut.comp_apply, hg1, hg2]⟩

/-- The projection onto the real vector `(v₁, v₂, 0)`: `[[v₁², v₁v₂, 0], [v₁v₂, v₂², 0], [0, 0, 0]]`. -/
def rproj (v1 v2 : ℝ) : H3 := ⟨v1 ^ 2, v2 ^ 2, 0, 0, 0, ofReal (v1 * v2)⟩

/-- An orthogonal map of the `(1, 2)` plane maps the projection onto `v` to the projection onto
`R v`. -/
theorem orthAut_mat12_rproj {p q r s : ℝ} (h : (mat12 p q r s).transpose * mat12 p q r s = 1)
    (v1 v2 : ℝ) :
    orthAut (mat12 p q r s) h (rproj v1 v2) = rproj (p * v1 + q * v2) (r * v1 + s * v2) := by
  rw [orthAut_mat12]
  have hs : star (ofReal (v1 * v2)) = ofReal (v1 * v2) := by unfold ofReal; octo_ring
  simp only [rproj, re_ofReal, hs, star_zero', smul_zero, add_zero, smul_ofReal]
  ext1
  · ring
  · ring
  · rfl
  · rfl
  · rfl
  · show ofReal (p * r * v1 ^ 2 + q * s * v2 ^ 2) + ofReal (p * s * (v1 * v2)) +
        ofReal (q * r * (v1 * v2)) = ofReal ((p * v1 + q * v2) * (r * v1 + s * v2))
    unfold ofReal; octo_ring

theorem rproj_one_zero : rproj 1 0 = E11 := by
  have h : ofReal (1 * 0) = 0 := by unfold ofReal; octo_ring
  show (⟨1 ^ 2, 0 ^ 2, 0, 0, 0, ofReal (1 * 0)⟩ : H3) = ⟨1, 0, 0, 0, 0, 0⟩
  rw [h]; norm_num

theorem inner_E11 (Y : H3) : inner E11 Y = Y.a1 := by
  simp [inner, E11, oinner, Octonion.re]

/-- **Two-point homogeneity** (§2): two points at angle `t`, `0 < t < π/2`, are moved by one
automorphism to the projections onto `(cos(t/2), sin(t/2), 0)` and `(cos(t/2), -sin(t/2), 0)`
in the standard real `2 × 2` block. -/
theorem two_point_homogeneity {x y : H3} (hx : IsPoint x) (hy : IsPoint y) {t : ℝ}
    (ht0 : 0 < t) (ht1 : t < Real.pi / 2) (hxy : inner x y = Real.cos t ^ 2) :
    ∃ g : Aut, g x = rproj (Real.cos (t / 2)) (Real.sin (t / 2)) ∧
      g y = rproj (Real.cos (t / 2)) (-Real.sin (t / 2)) := by
  obtain ⟨g1, hg1⟩ := exists_aut_E11 hx
  have hy1 := g1.isPoint hy
  have ha1 : (g1 y).a1 = Real.cos t ^ 2 := by
    rw [← inner_E11, ← hg1, g1.map_inner, hxy]
  have hcos : 0 < Real.cos t := Real.cos_pos_of_mem_Ioo ⟨by linarith, ht1⟩
  have hsin : 0 < Real.sin t := Real.sin_pos_of_pos_of_lt_pi ht0 (by linarith)
  obtain ⟨g2, hg2E, hg2⟩ := exists_aut_block hy1 (by rw [ha1]; positivity)
  have hblock : blockPoint (g1 y).a1 = rproj (Real.cos t) (Real.sin t) := by
    rw [ha1, blockPoint, rproj]
    have h1 : 1 - Real.cos t ^ 2 = Real.sin t ^ 2 := by rw [← Real.sin_sq_add_cos_sq t]; ring
    have h2 : Real.sqrt (Real.cos t ^ 2 * Real.sin t ^ 2) = Real.cos t * Real.sin t := by
      rw [← mul_pow, Real.sqrt_sq (by positivity)]
    rw [h1, h2]
  have hR := mat12_orth (p := Real.cos (t / 2)) (q := Real.sin (t / 2)) (r := Real.sin (t / 2))
    (s := -Real.cos (t / 2)) (by rw [add_comm]; exact Real.sin_sq_add_cos_sq _)
    (by rw [neg_sq]; exact Real.sin_sq_add_cos_sq _) (by ring)
  refine ⟨(orthAut _ hR).comp (g2.comp g1), ?_, ?_⟩
  · rw [Aut.comp_apply, Aut.comp_apply, hg1, hg2E, ← rproj_one_zero, orthAut_mat12_rproj]
    congr 1 <;> ring
  · rw [Aut.comp_apply, Aut.comp_apply, hg2, hblock, orthAut_mat12_rproj]
    have hc2 : Real.cos t = 2 * Real.cos (t / 2) ^ 2 - 1 := by
      rw [← Real.cos_two_mul]; congr 1; ring
    have hs2 : Real.sin t = 2 * Real.sin (t / 2) * Real.cos (t / 2) := by
      rw [← Real.sin_two_mul]; congr 1; ring
    have hsc := Real.sin_sq_add_cos_sq (t / 2)
    have e1 : Real.cos (t / 2) * Real.cos t + Real.sin (t / 2) * Real.sin t =
        Real.cos (t / 2) := by
      rw [hc2, hs2]
      linear_combination (2 * Real.cos (t / 2)) * hsc
    have e2 : Real.sin (t / 2) * Real.cos t + -Real.cos (t / 2) * Real.sin t =
        -Real.sin (t / 2) := by
      rw [hc2, hs2]
      ring
    rw [e1, e2]

end

end H3

end ProjectiveAngle
