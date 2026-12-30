import ProjectiveAngle.CayleyPlane.Spectral

/-!
# The statement-level Cayley plane in coordinates

A point `x` of `ProjectiveSpace Octonion 3` (a trace-one projection `Π_x`) has coordinates
`pt x : H3`, a point of `h₃(𝕆)`. The angle satisfies `cos² θ(x, y) = ⟨pt x, pt y⟩`, and the
statement's `eMinus x y` is the matrix of the coordinate expression `emH`, which automorphisms
respect and which is `E₂₂` in the standard block.
-/

open Quaternion

namespace ProjectiveAngle

open Octonion

namespace H3

noncomputable section

/-- The trace inner product of two points lies in `[0, 1]`. -/
theorem inner_mem_Icc {X Y : H3} (hX : IsPoint X) (hY : IsPoint Y) :
    0 ≤ inner X Y ∧ inner X Y ≤ 1 := by
  obtain ⟨g, hg⟩ := exists_aut_E11 hX
  rw [← g.map_inner, hg, inner_E11]
  exact a1_mem_Icc (g.isPoint hY).1

theorem toMatrix_neg (X : H3) : toMatrix (-X) = -toMatrix X := by
  rw [← neg_one_smul ℝ X, toMatrix_smul, neg_one_smul]

theorem toMatrix_sub (X Y : H3) : toMatrix (X - Y) = toMatrix X - toMatrix Y := by
  rw [sub_eq_add_neg, toMatrix_add, toMatrix_neg, ← sub_eq_add_neg]

/-- The coordinate form of the paper's `Π_{e₋}`: the interpolation polynomial
`A (A - (1 + c)) / ((1 - c)(-2c))` in `A = X + Y`, with `c = cos θ`. -/
def emH (X Y : H3) (c : ℝ) : H3 :=
  ((-2 * c * (1 - c))⁻¹ : ℝ) • (jsq (X + Y) - (1 + c) • (X + Y))

theorem Aut.map_emH (g : Aut) (X Y : H3) (c : ℝ) : g (emH X Y c) = emH (g X) (g Y) c := by
  rw [emH, emH, g.map_smul,
    show g (jsq (X + Y) - (1 + c) • (X + Y)) = g (jsq (X + Y)) - g ((1 + c) • (X + Y)) from
      map_sub g.toLinearEquiv _ _, g.map_jsq, g.map_smul, g.map_add]

@[simp] theorem neg_a1 (X : H3) : (-X).a1 = -X.a1 := rfl
@[simp] theorem neg_a2 (X : H3) : (-X).a2 = -X.a2 := rfl
@[simp] theorem neg_a3 (X : H3) : (-X).a3 = -X.a3 := rfl
@[simp] theorem neg_x1 (X : H3) : (-X).x1 = -X.x1 := rfl
@[simp] theorem neg_x2 (X : H3) : (-X).x2 = -X.x2 := rfl
@[simp] theorem neg_x3 (X : H3) : (-X).x3 = -X.x3 := rfl

/-- The diagonal unit `E₂₂`. -/
def E22 : H3 := ⟨0, 1, 0, 0, 0, 0⟩

theorem inner_E22 (Y : H3) : inner E22 Y = Y.a2 := by
  simp [inner, E22, oinner, Octonion.re]

/-- In the standard block, `Π_{e₋} = E₂₂`. -/
theorem emH_block {c s : ℝ} (hcs : c ^ 2 + s ^ 2 = 1)
    (hne : c ^ 2 - s ^ 2 ≠ 0) (hlt : c ^ 2 - s ^ 2 < 1) :
    emH (rproj c s) (rproj c (-s)) (c ^ 2 - s ^ 2) = E22 := by
  have h1 : 1 - (c ^ 2 - s ^ 2) ≠ 0 := by linarith
  have hsum : rproj c s + rproj c (-s) = ⟨2 * c ^ 2, 2 * s ^ 2, 0, 0, 0, 0⟩ := by
    ext1
    · simp only [rproj, add_a1]; ring
    · simp only [rproj, add_a2]; ring
    · simp [rproj]
    · simp [rproj]
    · simp [rproj]
    · simp only [rproj, add_x3]; unfold ofReal; octo_ring
  have hs2 : s ^ 2 = 1 - c ^ 2 := by linarith
  have hc' : c ^ 2 - s ^ 2 = 2 * c ^ 2 - 1 := by linarith
  have hd1 : 2 * c ^ 2 - 1 ≠ 0 := by rw [← hc']; exact hne
  have hd2 : 1 - (2 * c ^ 2 - 1) ≠ 0 := by rw [← hc']; exact h1
  have hjsq : jsq (⟨2 * c ^ 2, 2 * (1 - c ^ 2), 0, 0, 0, 0⟩ : H3) =
      ⟨4 * c ^ 4, 4 * (1 - c ^ 2) ^ 2, 0, 0, 0, 0⟩ := by
    ext1 <;> simp [jsq, Octonion.normSq] <;> first | ring | (simp [star_zero'])
  rw [emH, hsum, hc', hs2, hjsq]
  ext1 <;> simp only [smul_a1, smul_a2, smul_a3, smul_x1, smul_x2, smul_x3, sub_a1, sub_a2,
    sub_a3, sub_x1, sub_x2, sub_x3, E22, sub_zero, smul_zero]
  · field_simp; ring
  · field_simp; ring
  · ring

end

end H3

open H3

section Statement

/-- The coordinates of a point of the statement-level Cayley plane. -/
noncomputable def pt (x : ProjectiveSpace Octonion 3) : H3 := ofMatrix x.proj

theorem toMatrix_pt (x : ProjectiveSpace Octonion 3) : toMatrix (pt x) = x.proj :=
  toMatrix_ofMatrix x.2.1

theorem isPoint_pt (x : ProjectiveSpace Octonion 3) : IsPoint (pt x) :=
  isPoint_ofMatrix x.2.1 x.2.2.1 x.2.2.2

theorem re_trace_proj_mul (x y : ProjectiveSpace Octonion 3) :
    RealPart.re (x.proj * y.proj).trace = H3.inner (pt x) (pt y) := by
  rw [← toMatrix_pt x, ← toMatrix_pt y, re_trace_toMatrix_mul]

/-- `cos² θ(x, y) = ⟨Π_x, Π_y⟩` on the Cayley plane, and `θ ∈ [0, π/2]`. -/
theorem cos_angle (x y : ProjectiveSpace Octonion 3) :
    Real.cos (angle x y) = Real.sqrt (H3.inner (pt x) (pt y)) := by
  obtain ⟨h0, h1⟩ := inner_mem_Icc (isPoint_pt x) (isPoint_pt y)
  have hs0 : -1 ≤ Real.sqrt (H3.inner (pt x) (pt y)) :=
    le_trans (by norm_num) (Real.sqrt_nonneg _)
  have hs1 : Real.sqrt (H3.inner (pt x) (pt y)) ≤ 1 := Real.sqrt_le_one.mpr h1
  rw [angle, re_trace_proj_mul, Real.cos_arccos hs0 hs1]

/-- `cos² θ(x, y) = ⟨Π_x, Π_y⟩` on the Cayley plane. -/
theorem cos_angle_sq (x y : ProjectiveSpace Octonion 3) :
    Real.cos (angle x y) ^ 2 = H3.inner (pt x) (pt y) := by
  rw [cos_angle, Real.sq_sqrt (inner_mem_Icc (isPoint_pt x) (isPoint_pt y)).1]

theorem angle_mem_Icc (x y : ProjectiveSpace Octonion 3) :
    0 ≤ angle x y ∧ angle x y ≤ Real.pi / 2 := by
  refine ⟨Real.arccos_nonneg _, ?_⟩
  rw [angle, Real.arccos_le_pi_div_two]
  exact Real.sqrt_nonneg _

/-- The statement's `eMinus` is the matrix of `emH`. -/
theorem eMinus_eq (x y : ProjectiveSpace Octonion 3) :
    eMinus x y = toMatrix (emH (pt x) (pt y) (Real.cos (angle x y))) := by
  rw [eMinus, emH, toMatrix_smul, toMatrix_sub, ← toMatrix_mul_self, toMatrix_smul, toMatrix_add,
    toMatrix_pt, toMatrix_pt]

end Statement

end ProjectiveAngle
