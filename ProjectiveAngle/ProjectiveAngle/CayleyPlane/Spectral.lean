import ProjectiveAngle.CayleyPlane.Topology

/-!
# Diagonalization in `h₃(𝕆)`

Every element `S` of `h₃(𝕆)` is moved by an automorphism to a real diagonal matrix: this gives
the eigenvalues of `S` used in §3. A point `p₀` maximizing `⟨p, S⟩` over the compact Cayley
plane is moved to `E₁₁`; the first-order condition clears the first row; the lower `2 × 2`
block is made real by a Moufang triple and diagonalized by a reflection.
-/

open Quaternion

namespace ProjectiveAngle

open Octonion

namespace H3

noncomputable section

/-- The diagonal element `diag(l₁, l₂, l₃)`. -/
def diag3 (l1 l2 l3 : ℝ) : H3 := ⟨l1, l2, l3, 0, 0, 0⟩

/-- Some point maximizes `⟨p, S⟩` over the Cayley plane. -/
theorem exists_max_point (S : H3) :
    ∃ p, IsPoint p ∧ ∀ q, IsPoint q → inner q S ≤ inner p S := by
  have hne : (cayleySet).Nonempty := by
    refine ⟨toMatrix E11, toMatrix_isHermitian _, ?_, ?_⟩
    · rw [toMatrix_mul_self]; congr 1; ext <;> simp [jsq, E11, Octonion.normSq]
    · rw [re_trace_toMatrix]; simp [tr, E11]
  have hc : Continuous (fun P : Matrix (Fin 3) (Fin 3) Octonion =>
      RealPart.re (P * toMatrix S).trace) :=
    continuous_re.comp (continuous_id.matrix_mul continuous_const).matrix_trace
  obtain ⟨P0, hP0, hmax⟩ := isCompact_cayleySet.exists_isMaxOn hne hc.continuousOn
  obtain ⟨hH, h2, h1⟩ := hP0
  refine ⟨ofMatrix P0, isPoint_ofMatrix hH h2 h1, fun q hq => ?_⟩
  have hq' : toMatrix q ∈ cayleySet := by
    refine ⟨toMatrix_isHermitian q, by rw [toMatrix_mul_self, hq.1], ?_⟩
    rw [re_trace_toMatrix, hq.2]
  have := hmax hq'
  simp only [Set.mem_ofPred_eq] at this
  rw [← re_trace_toMatrix_mul, ← re_trace_toMatrix_mul, toMatrix_ofMatrix hH]
  exact this

theorem isPoint_E11 : IsPoint E11 := by
  refine ⟨?_, by simp [tr, E11]⟩
  ext <;> simp [jsq, E11, Octonion.normSq]

theorem isPoint_rproj {c s : ℝ} (h : c ^ 2 + s ^ 2 = 1) : IsPoint (rproj c s) := by
  have hR := mat12_orth (p := c) (q := -s) (r := s) (s := c) (by linarith) (by rw [neg_sq]; linarith)
    (by ring)
  have := (orthAut _ hR).isPoint isPoint_E11
  rw [← rproj_one_zero, orthAut_mat12_rproj] at this
  simpa using this

theorem inner_rproj (c s : ℝ) (X : H3) :
    inner (rproj c s) X = c ^ 2 * X.a1 + s ^ 2 * X.a2 + 2 * (c * s) * re X.x3 := by
  simp only [inner, rproj, oinner, Octonion.re]
  unfold ofReal
  octo_simp
  ring

/-- Maximality is preserved by automorphisms fixing `E₁₁`. -/
theorem max_E11_aut {S : H3} (hmax : ∀ q, IsPoint q → inner q S ≤ inner E11 S) (g : Aut)
    (hg : g E11 = E11) : ∀ q, IsPoint q → inner q (g S) ≤ inner E11 (g S) := by
  intro q hq
  have h1 : inner q (g S) = inner (g.symm q) S := by
    calc inner q (g S) = inner (g (g.symm q)) (g S) := by rw [Aut.apply_symm_apply]
      _ = inner (g.symm q) S := g.map_inner _ _
  have h2 : inner E11 (g S) = inner E11 S := by rw [← hg, g.map_inner, hg]
  rw [h1, h2]
  exact hmax _ (g.symm.isPoint hq)

/-- First-order condition: if `E₁₁` maximizes `⟨q, S⟩`, the `(1, 2)` entry of `S` vanishes. -/
theorem x3_eq_zero_of_max {S : H3} (hmax : ∀ q, IsPoint q → inner q S ≤ inner E11 S) :
    S.x3 = 0 := by
  by_contra hx
  have hp3 : 0 < normSq S.x3 := lt_of_le_of_ne (normSq_nonneg _)
    (fun h => hx (normSq_eq_zero_iff.mp h.symm))
  set n3 := Real.sqrt (normSq S.x3)
  have hn3 : n3 ^ 2 = normSq S.x3 := Real.sq_sqrt (normSq_nonneg _)
  have h3pos : 0 < n3 := Real.sqrt_pos.mpr hp3
  have hu : normSq (n3⁻¹ • star S.x3) = 1 := by
    rw [Octonion.normSq_smul, normSq_star, ← hn3]; field_simp
  set T := (moufang _ hu).toAut
  have hmax' := max_E11_aut hmax T (Triple.toAut_E11 _)
  have hTx3 : (T S).x3 = ofReal n3 := by
    show S.x3 * (n3⁻¹ • star S.x3) = ofReal n3
    rw [mul_smul', mul_star_self, smul_ofReal, ← hn3]
    congr 1; field_simp
  have ha1 : (T S).a1 = S.a1 := rfl
  have ha2 : (T S).a2 = S.a2 := rfl
  -- a slightly rotated point does better
  set d := S.a2 - S.a1
  set δ := n3 / (|d| + 1)
  have hδ : 0 < δ := div_pos h3pos (by positivity)
  set k := Real.sqrt (1 + δ ^ 2)
  have hk2 : k ^ 2 = 1 + δ ^ 2 := Real.sq_sqrt (by positivity)
  have hkpos : 0 < k := Real.sqrt_pos.mpr (by positivity)
  have hcs : (1 / k) ^ 2 + (δ / k) ^ 2 = 1 := by field_simp; linarith
  have hle := hmax' _ (isPoint_rproj hcs)
  rw [inner_rproj, inner_E11, hTx3, re_ofReal, ha1, ha2] at hle
  have hdδ : -n3 < δ * d := by
    have h1 : δ * |d| < n3 := by
      rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
      nlinarith [abs_nonneg d]
    nlinarith [neg_abs_le d]
  have key : 0 < δ * (δ * d + 2 * n3) := mul_pos hδ (by linarith)
  have : (1 / k) ^ 2 * S.a1 + (δ / k) ^ 2 * S.a2 + 2 * (1 / k * (δ / k)) * n3 - S.a1 =
      δ * (δ * d + 2 * n3) / k ^ 2 := by
    have hd : d = S.a2 - S.a1 := rfl
    rw [hd]
    field_simp
    rw [hk2]
    ring
  have hpos : 0 < δ * (δ * d + 2 * n3) / k ^ 2 := div_pos key (by positivity)
  linarith

theorem star_ofReal (r : ℝ) : star (ofReal r) = ofReal r := by unfold ofReal; octo_ring

theorem ofReal_add (r t : ℝ) : ofReal r + ofReal t = ofReal (r + t) := by unfold ofReal; octo_ring

theorem ofReal_zero : ofReal 0 = 0 := by unfold ofReal; octo_ring

theorem smul_one_eq (r : ℝ) : r • (1 : Octonion) = ofReal r := by unfold ofReal; octo_ring

/-- The swap of the coordinates `2` and `3`. -/
theorem swap23_orth : (mat23 0 1 1 0).transpose * mat23 0 1 1 0 = 1 :=
  mat23_orth (by norm_num) (by norm_num) (by norm_num)

/-- Every element of `h₃(𝕆)` is moved by an automorphism to a real diagonal matrix. -/
theorem exists_aut_diag (S : H3) : ∃ g : Aut, ∃ l1 l2 l3 : ℝ, g S = diag3 l1 l2 l3 := by
  obtain ⟨p0, hp0, hmax⟩ := exists_max_point S
  obtain ⟨g0, hg0⟩ := exists_aut_E11 hp0
  set S1 := g0 S
  have hmax1 : ∀ q, IsPoint q → inner q S1 ≤ inner E11 S1 := by
    intro q hq
    have h1 : inner q S1 = inner (g0.symm q) S := by
      calc inner q S1 = inner (g0 (g0.symm q)) (g0 S) := by rw [Aut.apply_symm_apply]
        _ = inner (g0.symm q) S := g0.map_inner _ _
    rw [h1, ← hg0, g0.map_inner]
    exact hmax _ (g0.symm.isPoint hq)
  have hx3 : S1.x3 = 0 := x3_eq_zero_of_max hmax1
  have hx2 : S1.x2 = 0 := by
    have := x3_eq_zero_of_max (max_E11_aut hmax1 _ (orthAut_mat23_E11 swap23_orth))
    rw [orthAut_mat23] at this
    simp only [zero_smul, zero_add, one_smul] at this
    simpa [star_star', star_zero'] using congrArg star this
  by_cases hx1 : S1.x1 = 0
  · exact ⟨g0, S1.a1, S1.a2, S1.a3, by
      show S1 = _; ext1 <;> simp [diag3, hx1, hx2, hx3]⟩
  -- make `x₁` real and positive
  have hp1 : 0 < normSq S1.x1 := lt_of_le_of_ne (normSq_nonneg _)
    (fun h => hx1 (normSq_eq_zero_iff.mp h.symm))
  set n1 := Real.sqrt (normSq S1.x1)
  have hn1 : n1 ^ 2 = normSq S1.x1 := Real.sq_sqrt (normSq_nonneg _)
  have h1pos : 0 < n1 := Real.sqrt_pos.mpr hp1
  have he : normSq (n1⁻¹ • S1.x1) = 1 := by
    rw [Octonion.normSq_smul, ← hn1]; field_simp
  obtain ⟨u, hu, huu⟩ := exists_sqrt he
  set T := (moufang u hu).toAut
  have hT1 : (T S1).x1 = ofReal n1 := by
    show star u * S1.x1 * star u = ofReal n1
    have hx : S1.x1 = n1 • (u * u) := by
      rw [huu, smul_smul, mul_inv_cancel₀ h1pos.ne', one_smul]
    rw [hx, Octonion.mul_smul', Octonion.smul_mul', ← smul_one_eq]
    congr 1
    have h1 : star u * (u * u) = u := by
      have := mul_star_mul (star u) u
      rwa [star_star', normSq_star, hu, one_smul] at this
    rw [h1, mul_star_self, hu]; unfold ofReal; octo_ring
  have hT2 : (T S1).x2 = 0 := by show u * S1.x2 = 0; rw [hx2, mul_zero]
  have hT3 : (T S1).x3 = 0 := by show S1.x3 * u = 0; rw [hx3, zero_mul]
  -- diagonalize the real block `[[α, n₁], [n₁, β]]` by a reflection
  set α := (T S1).a2
  set β := (T S1).a3
  set μ := ((β - α) + Real.sqrt ((β - α) ^ 2 + 4 * n1 ^ 2)) / 2
  have hμ : μ ^ 2 - (β - α) * μ - n1 ^ 2 = 0 := by
    have hsq := Real.sq_sqrt (show (0 : ℝ) ≤ (β - α) ^ 2 + 4 * n1 ^ 2 by positivity)
    simp only [μ]; nlinarith [hsq]
  set N := Real.sqrt (n1 ^ 2 + μ ^ 2)
  have hN2 : N ^ 2 = n1 ^ 2 + μ ^ 2 := Real.sq_sqrt (by positivity)
  have hNpos : 0 < N := Real.sqrt_pos.mpr (by positivity)
  have hR := mat23_orth (p := n1 / N) (q := μ / N) (r := -μ / N) (s := n1 / N)
    (by field_simp; linarith) (by field_simp; linarith) (by field_simp; ring)
  refine ⟨(orthAut _ hR).comp (T.comp g0), (T S1).a1,
    (n1 / N) ^ 2 * α + (μ / N) ^ 2 * β + 2 * (n1 / N) * (μ / N) * re (T S1).x1,
    (-μ / N) ^ 2 * α + (n1 / N) ^ 2 * β + 2 * (-μ / N) * (n1 / N) * re (T S1).x1, ?_⟩
  rw [Aut.comp_apply, Aut.comp_apply, orthAut_mat23]
  ext1
  · rfl
  · rfl
  · rfl
  · show ofReal _ + _ • (T S1).x1 + _ • star (T S1).x1 = 0
    rw [hT1, star_ofReal, smul_ofReal, smul_ofReal, ofReal_add, ofReal_add]
    have : n1 / N * (-μ / N) * α + μ / N * (n1 / N) * β + n1 / N * (n1 / N) * n1 +
        μ / N * (-μ / N) * n1 = n1 * (n1 ^ 2 - μ ^ 2 + μ * (β - α)) / N ^ 2 := by
      field_simp; ring
    rw [this, show n1 ^ 2 - μ ^ 2 + μ * (β - α) = 0 by linarith, mul_zero, zero_div, ofReal_zero]
  · show _ • star (T S1).x3 + _ • (T S1).x2 = 0
    rw [hT2, hT3, star_zero', smul_zero, smul_zero, add_zero]
  · show _ • (T S1).x3 + _ • star (T S1).x2 = 0
    rw [hT2, hT3, star_zero', smul_zero, smul_zero, add_zero]

end

end H3

end ProjectiveAngle
