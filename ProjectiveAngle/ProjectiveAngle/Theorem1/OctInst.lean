import ProjectiveAngle.CayleyPlane.Inner
import ProjectiveAngle.ThreePoint.Cayley
import ProjectiveAngle.Theorem1.Assembly

/-!
# Theorem 1 on the Cayley plane: the overlap kernel, Lemma 1 and frames

* `octOverlap`: `κ(x, y) = Re tr(Π_x Π_y)` on `𝕆P²`.
* `oct_pair`: both estimates of Lemma 1 with `e₋` a point — via two-point homogeneity, as in §2.
* `oct_overlap_eq_zero_iff`: two points have zero overlap exactly when their Jordan product
  vanishes. After moving the first to `E₁₁`, the second lies in the complementary block.
* `oct_isFrame_iff`: for three pairwise orthogonal points, the two lower blocks are
  complementary, so the three projections sum to the identity.
-/

open MeasureTheory Quaternion
open scoped ENNReal

set_option linter.unusedSectionVars false

namespace ProjectiveAngle

open Octonion H3 Theorem1

/-! ## Topology -/

instance : SecondCountableTopology Octonion := Octonion.homeomorphProd.secondCountableTopology

instance : SecondCountableTopology (Matrix (Fin 3) (Fin 3) Octonion) :=
  inferInstanceAs (SecondCountableTopology (Fin 3 → Fin 3 → Octonion))

instance : T2Space (Matrix (Fin 3) (Fin 3) Octonion) :=
  inferInstanceAs (T2Space (Fin 3 → Fin 3 → Octonion))

instance : SecondCountableTopology (ProjectiveSpace Octonion 3) :=
  inferInstanceAs (SecondCountableTopology
    ({P : Matrix (Fin 3) (Fin 3) Octonion |
      P.IsHermitian ∧ P * P = P ∧ RealPart.re P.trace = 1} : Set _))

instance : T2Space (ProjectiveSpace Octonion 3) :=
  inferInstanceAs (T2Space
    {P : Matrix (Fin 3) (Fin 3) Octonion // P.IsHermitian ∧ P * P = P ∧ RealPart.re P.trace = 1})

/-! ## Points of `h₃(𝕆)` as points of the statement's Cayley plane -/

/-- The point of the Cayley plane with coordinates `X`. -/
noncomputable def pointOf {X : H3} (hX : IsPoint X) : ProjectiveSpace Octonion 3 :=
  ⟨toMatrix X, toMatrix_isHermitian X, by rw [toMatrix_mul_self, hX.1],
    by rw [re_trace_toMatrix, hX.2]⟩

theorem pt_pointOf {X : H3} (hX : IsPoint X) : pt (pointOf hX) = X := ofMatrix_toMatrix X

theorem pointOf_proj {X : H3} (hX : IsPoint X) : (pointOf hX).proj = toMatrix X := rfl

/-! ## The overlap kernel -/

/-- **The overlap `κ(x, y) = Re tr(Π_x Π_y)` on `𝕆P²`.** -/
noncomputable def octOverlap : Overlap (ProjectiveSpace Octonion 3) where
  κ x y := RealPart.re (x.proj * y.proj).trace
  cont := by
    refine continuous_re.comp (Continuous.matrix_trace ?_)
    exact (continuous_subtype_val.comp continuous_fst).matrix_mul
      (continuous_subtype_val.comp continuous_snd)
  symm x y := by rw [re_trace_proj_mul, re_trace_proj_mul, inner_comm]
  nonneg x y := by rw [re_trace_proj_mul]; exact (inner_mem_Icc (isPoint_pt x) (isPoint_pt y)).1
  le_one x y := by rw [re_trace_proj_mul]; exact (inner_mem_Icc (isPoint_pt x) (isPoint_pt y)).2
  self x := by
    have h2 : x.proj * x.proj = x.proj := x.2.2.1
    rw [h2]; exact x.2.2.2
  eq_of_one x y h := by
    rw [re_trace_proj_mul] at h
    have := eq_of_inner_one (isPoint_pt x) (isPoint_pt y) h
    apply Subtype.ext
    change x.proj = y.proj
    rw [← toMatrix_pt x, ← toMatrix_pt y, this]

theorem octOverlap_κ (x y : ProjectiveSpace Octonion 3) :
    octOverlap.κ x y = inner (pt x) (pt y) := re_trace_proj_mul x y

theorem octOverlap_ang (x y : ProjectiveSpace Octonion 3) : octOverlap.ang x y = angle x y := rfl

theorem octOverlap_energy (lam : ℝ) (μ : Measure (ProjectiveSpace Octonion 3)) :
    octOverlap.energy lam μ = energy lam μ := rfl

/-! ## Lemma 1 and the difference projection -/

theorem isPoint_E22 : IsPoint E22 := by
  have h := isPoint_rproj (c := 0) (s := 1) (by norm_num)
  have e : rproj 0 1 = E22 := by
    ext <;> simp [rproj, E22, ofReal_zero]
  rwa [e] at h

/-- `Π_{e₋}` is a point of the Cayley plane: two-point homogeneity moves the pair to the standard
block, where the interpolation polynomial gives `E₂₂`. -/
theorem oct_eMinus_point (x y : ProjectiveSpace Octonion 3) (ht0 : 0 < angle x y)
    (ht1 : angle x y < Real.pi / 2) : ∃ X : H3, IsPoint X ∧ eMinus x y = toMatrix X := by
  set t := angle x y
  obtain ⟨g0, hgx, hgy⟩ := two_point_homogeneity (isPoint_pt x) (isPoint_pt y) ht0 ht1
    (cos_angle_sq x y).symm
  obtain ⟨hs0, hsc, hcs, -, -⟩ := ThreePoint.half_angle_facts ht0 ht1
  set c := Real.cos (t / 2)
  set s := Real.sin (t / 2)
  have hc2 : Real.cos t = c ^ 2 - s ^ 2 := by
    have := Real.cos_two_mul (t / 2)
    rw [show 2 * (t / 2) = t by ring] at this
    rw [this]; simp only [c, s]; linarith
  have hg : g0 (emH (pt x) (pt y) (Real.cos t)) = E22 := by
    rw [Aut.map_emH, hgx, hgy, hc2, emH_block hcs (by nlinarith) (by nlinarith)]
  refine ⟨g0.symm E22, g0.symm.isPoint isPoint_E22, ?_⟩
  rw [eMinus_eq, ← hg, Aut.symm_apply_apply]

/-- both estimates of Lemma 1 on `𝕆P²`. -/
theorem oct_pair (x y : ProjectiveSpace Octonion 3) (ht0 : 0 < octOverlap.ang x y)
    (ht1 : octOverlap.ang x y < Real.pi / 2) :
    ∃ e : ProjectiveSpace Octonion 3, ∀ z, 2 * Real.tan (octOverlap.ang x y / 2) *
        (1 - Real.sin (octOverlap.ang x y)) * Real.sqrt (octOverlap.κ e z) ^ 2 ≤
      g (octOverlap.ang x z) + g (octOverlap.ang y z) ∧
      2 * Real.sin (octOverlap.ang x y / 2) *
        (1 - Real.sin (octOverlap.ang x y)) * Real.sqrt (octOverlap.κ e z) ≤
      g (octOverlap.ang x z) + g (octOverlap.ang y z) := by
  obtain ⟨X, hX, hEM⟩ := oct_eMinus_point x y ht0 ht1
  refine ⟨pointOf hX, fun z => ?_⟩
  have h := (threePoint_cayley x y z ht0 ht1)
  rw [hEM] at h
  have hk : RealPart.re (toMatrix X * z.proj).trace = octOverlap.κ (pointOf hX) z := rfl
  rw [hk] at h
  exact h

/-! ## Frames -/

/-- `E₃₃`. -/
def E33 : H3 := ⟨0, 0, 1, 0, 0, 0⟩

theorem isPoint_E33 : IsPoint E33 := by
  have h := cycAut.isPoint isPoint_E11
  have e : cycAut E11 = E33 := by simp [E11, E33]
  rwa [e] at h

theorem toMatrix_one : toMatrix one = 1 := by
  apply Matrix.ext; intro i j
  fin_cases i <;> fin_cases j <;> simp [one, ofReal, star_zero'] <;> rfl

/-- §2. When the first diagonal entry of a point vanishes, the whole first row
and column vanish. The two disjoint blocks then square separately. -/
theorem jsq_E11_add_of_a1_eq_zero {Y : H3} (hY : IsPoint Y) (h1 : Y.a1 = 0) :
    jsq (E11 + Y) = E11 + Y := by
  obtain ⟨-, r2, r3⟩ := hY.rank_one
  rw [h1, mul_zero] at r2
  rw [h1, zero_mul] at r3
  have hx2 : Y.x2 = 0 := normSq_eq_zero_iff.mp r2.symm
  have hx3 : Y.x3 = 0 := normSq_eq_zero_iff.mp r3.symm
  have hsq : jsq (E11 + Y) = E11 + jsq Y := by
    apply H3.ext <;> simp [jsq, E11, h1, hx2, hx3, normSq_eq_zero_iff.mpr rfl]
  rw [hsq, hY.1]

theorem re_trace_add_oct (A B : Matrix (Fin 3) (Fin 3) Octonion) :
    RealPart.re (A + B).trace = RealPart.re A.trace + RealPart.re B.trace := by
  rw [Matrix.trace_add]; rfl

/-- §2. For any two points of the Cayley plane, zero real trace overlap is
equivalent to vanishing of their Jordan product. The automorphism preserves
squares, so we transport the idempotence of the sum and then expand it. -/
theorem oct_overlap_eq_zero_iff (x y : ProjectiveSpace Octonion 3) :
    octOverlap.κ x y = 0 ↔ x.proj * y.proj + y.proj * x.proj = 0 := by
  constructor
  · intro h
    obtain ⟨g, hg⟩ := exists_aut_E11 (isPoint_pt x)
    have h1 : (g (pt y)).a1 = 0 := by
      rw [← inner_E11, ← hg, g.map_inner, ← octOverlap_κ, h]
    have hsq : jsq (pt x + pt y) = pt x + pt y := by
      apply g.toLinearEquiv.injective
      rw [g.map_jsq, g.map_add, hg]
      exact jsq_E11_add_of_a1_eq_zero (g.isPoint (isPoint_pt y)) h1
    have hsum : (x.proj + y.proj) * (x.proj + y.proj) = x.proj + y.proj := by
      rw [← toMatrix_pt x, ← toMatrix_pt y, ← toMatrix_add, toMatrix_mul_self, hsq]
    have hx : x.proj * x.proj = x.proj := x.2.2.1
    have hy : y.proj * y.proj = y.proj := y.2.2.1
    rw [Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, hx, hy] at hsum
    calc
      _ = (x.proj + x.proj * y.proj + (y.proj * x.proj + y.proj)) - (x.proj + y.proj) := by abel
      _ = 0 := by rw [hsum, sub_self]
  · intro h
    have ht := congrArg (fun M => RealPart.re (Matrix.trace M)) h
    rw [re_trace_add_oct, Matrix.trace_zero] at ht
    change octOverlap.κ x y + octOverlap.κ y x = 0 at ht
    rw [octOverlap.symm y x] at ht
    linarith

/-- The complement of the two disjoint blocks is a trace-one idempotent. -/
theorem isPoint_compl {Y : H3} (hY : IsPoint Y) (h1 : Y.a1 = 0) : IsPoint (one - E11 - Y) := by
  rw [sub_sub]
  constructor
  · have hs := jsq_E11_add_of_a1_eq_zero hY h1
    apply toMatrix_injective
    rw [← toMatrix_mul_self, toMatrix_sub, toMatrix_one, Matrix.sub_mul, Matrix.one_mul,
      Matrix.mul_sub, Matrix.mul_one, toMatrix_mul_self, hs, sub_self, sub_zero]
  · have ht := hY.2
    simp only [tr, one, E11, sub_a1, sub_a2, sub_a3, add_a1, add_a2, add_a3] at ht ⊢
    linarith

/-- **Three pairwise orthogonal points sum to `1`.** -/
theorem oct_sum_eq_one {X Y Z : H3} (hX : IsPoint X) (hY : IsPoint Y) (hZ : IsPoint Z)
    (hXY : inner X Y = 0) (hXZ : inner X Z = 0) (hYZ : inner Y Z = 0) : X + Y + Z = one := by
  obtain ⟨g, hg⟩ := exists_aut_E11 hX
  have hY1 : (g Y).a1 = 0 := by rw [← inner_E11, ← hg, g.map_inner, hXY]
  have hZ1 : (g Z).a1 = 0 := by rw [← inner_E11, ← hg, g.map_inner, hXZ]
  have hYZ' : inner (g Y) (g Z) = 0 := by rw [g.map_inner, hYZ]
  have hW := isPoint_compl (g.isPoint hY) hY1
  have hZW : inner (g Z) (one - E11 - g Y) = 1 := by
    rw [inner_comm, inner_sub_left, inner_sub_left, inner_one, inner_E11,
      hYZ', hZ1, (g.isPoint hZ).2]
    ring
  have hZ' := eq_of_inner_one (g.isPoint hZ) hW hZW
  have hsum : g (X + Y + Z) = one := by rw [g.map_add, g.map_add, hg, hZ']; abel
  rw [← Aut.symm_apply_apply g (X + Y + Z), hsum, Aut.map_one]

/-- **A frame of `𝕆P²` is three pairwise orthogonal points.** -/
theorem oct_isFrame_iff (q : Fin 3 → ProjectiveSpace Octonion 3) :
    IsFrame q ↔ ∀ i j, i ≠ j → octOverlap.κ (q i) (q j) = 0 := by
  constructor
  · exact fun h i j hij => (oct_overlap_eq_zero_iff _ _).mpr (h.1 i j hij)
  · intro horth
    refine ⟨fun i j hij => (oct_overlap_eq_zero_iff _ _).mp (horth i j hij), ?_⟩
    have hin : ∀ i j, i ≠ j → inner (pt (q i)) (pt (q j)) = 0 := fun i j h => by
      rw [← octOverlap_κ]; exact horth i j h
    have hsum := oct_sum_eq_one (isPoint_pt _) (isPoint_pt _) (isPoint_pt _)
      (hin 0 1 (by decide)) (hin 0 2 (by decide)) (hin 1 2 (by decide))
    rw [Fin.sum_univ_three, ← toMatrix_pt (q 0), ← toMatrix_pt (q 1), ← toMatrix_pt (q 2),
      ← toMatrix_add, ← toMatrix_add, hsum, toMatrix_one]

/-- The standard frame `E₁₁, E₂₂, E₃₃`. -/
theorem oct_exists_frame : ∃ q : Fin 3 → ProjectiveSpace Octonion 3,
    ∀ i j, i ≠ j → octOverlap.κ (q i) (q j) = 0 := by
  refine ⟨![pointOf isPoint_E11, pointOf isPoint_E22, pointOf isPoint_E33], fun i j hij => ?_⟩
  rw [octOverlap_κ]
  fin_cases i <;> fin_cases j <;>
    first
    | exact absurd rfl hij
    | simp [pt_pointOf, H3.inner, E11, E22, E33, oinner, Octonion.re]

/-- On `𝕆P²`, the key property at `λ > 0` gives Theorem 1's conclusion. -/
theorem oct_frameMaximizers {lam : ℝ} (hlam : 0 < lam) (hkey : octOverlap.Key 3 lam) :
    FrameMaximizers Octonion 3 lam := by
  intro μ
  have h := octOverlap.maximizers_iff (by norm_num) hlam hkey oct_exists_frame μ
  unfold IsMaximizer IsUniformFrameMeasure
  simp only [octOverlap_energy] at h
  rw [h]
  simp only [oct_isFrame_iff]

/-! ## The spectral data of `S = ∫ Π dμ` -/

theorem cont_entry_fst (i j : Fin 3) :
    Continuous fun x : ProjectiveSpace Octonion 3 => (x.proj i j).fst :=
  continuous_fstQ.comp ((continuous_apply j).comp ((continuous_apply i).comp continuous_subtype_val))

theorem cont_entry_snd (i j : Fin 3) :
    Continuous fun x : ProjectiveSpace Octonion 3 => (x.proj i j).snd :=
  continuous_sndQ.comp ((continuous_apply j).comp ((continuous_apply i).comp continuous_subtype_val))

theorem continuous_toVec_pt (k : Fin 27) :
    Continuous fun x : ProjectiveSpace Octonion 3 => toVec (pt x) k := by
  fin_cases k
  exacts [Quaternion.continuous_re.comp (cont_entry_fst 0 0),
    Quaternion.continuous_re.comp (cont_entry_fst 1 1),
    Quaternion.continuous_re.comp (cont_entry_fst 2 2),
    Quaternion.continuous_re.comp (cont_entry_fst 1 2),
    Quaternion.continuous_imI.comp (cont_entry_fst 1 2),
    Quaternion.continuous_imJ.comp (cont_entry_fst 1 2),
    Quaternion.continuous_imK.comp (cont_entry_fst 1 2),
    Quaternion.continuous_re.comp (cont_entry_snd 1 2),
    Quaternion.continuous_imI.comp (cont_entry_snd 1 2),
    Quaternion.continuous_imJ.comp (cont_entry_snd 1 2),
    Quaternion.continuous_imK.comp (cont_entry_snd 1 2),
    Quaternion.continuous_re.comp (cont_entry_fst 2 0),
    Quaternion.continuous_imI.comp (cont_entry_fst 2 0),
    Quaternion.continuous_imJ.comp (cont_entry_fst 2 0),
    Quaternion.continuous_imK.comp (cont_entry_fst 2 0),
    Quaternion.continuous_re.comp (cont_entry_snd 2 0),
    Quaternion.continuous_imI.comp (cont_entry_snd 2 0),
    Quaternion.continuous_imJ.comp (cont_entry_snd 2 0),
    Quaternion.continuous_imK.comp (cont_entry_snd 2 0),
    Quaternion.continuous_re.comp (cont_entry_fst 0 1),
    Quaternion.continuous_imI.comp (cont_entry_fst 0 1),
    Quaternion.continuous_imJ.comp (cont_entry_fst 0 1),
    Quaternion.continuous_imK.comp (cont_entry_fst 0 1),
    Quaternion.continuous_re.comp (cont_entry_snd 0 1),
    Quaternion.continuous_imI.comp (cont_entry_snd 0 1),
    Quaternion.continuous_imJ.comp (cont_entry_snd 0 1),
    Quaternion.continuous_imK.comp (cont_entry_snd 0 1)]

theorem sq_le_normSq_coord (a : Octonion) :
    a.fst.re ^ 2 ≤ Octonion.normSq a ∧ a.fst.imI ^ 2 ≤ Octonion.normSq a ∧
      a.fst.imJ ^ 2 ≤ Octonion.normSq a ∧ a.fst.imK ^ 2 ≤ Octonion.normSq a ∧
      a.snd.re ^ 2 ≤ Octonion.normSq a ∧ a.snd.imI ^ 2 ≤ Octonion.normSq a ∧
      a.snd.imJ ^ 2 ≤ Octonion.normSq a ∧ a.snd.imK ^ 2 ≤ Octonion.normSq a := by
  unfold Octonion.normSq
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> nlinarith [sq_nonneg a.fst.re, sq_nonneg a.fst.imI,
    sq_nonneg a.fst.imJ, sq_nonneg a.fst.imK, sq_nonneg a.snd.re, sq_nonneg a.snd.imI,
    sq_nonneg a.snd.imJ, sq_nonneg a.snd.imK]

theorem inner_self_point {X : H3} (hX : IsPoint X) : inner X X = 1 := by
  rw [← re_trace_toMatrix_mul, toMatrix_mul_self, hX.1, re_trace_toMatrix, hX.2]

/-- Every coordinate of a point lies in `[-1, 1]`: `Σₖ wₖ Xₖ² = tr(X²) = 1` and `wₖ ≥ 1`. -/
theorem abs_toVec_le {X : H3} (hX : IsPoint X) (k : Fin 27) : |toVec X k| ≤ 1 := by
  have h := inner_self_point hX
  rw [inner_eq_sum] at h
  have hw1 : 1 ≤ wt k := by unfold wt; split_ifs <;> norm_num
  have hle : wt k * toVec X k * toVec X k ≤ ∑ j, wt j * toVec X j * toVec X j :=
    Finset.single_le_sum (f := fun j => wt j * toVec X j * toVec X j)
      (fun j _ => by have := wt_pos j; nlinarith [sq_nonneg (toVec X j)]) (Finset.mem_univ k)
  rw [h] at hle
  rw [← sq_le_one_iff_abs_le_one]
  nlinarith [sq_nonneg (toVec X k)]

/-- **`S = ∫ Π_x dμ(x)`** in `h₃(𝕆)`, coordinatewise. -/
noncomputable def octS (μ : Measure (ProjectiveSpace Octonion 3)) : H3 :=
  ofVec fun k => ∫ x, toVec (pt x) k ∂μ

/-- `tr(P S) = ∫ tr(P Π_x) dμ(x)`. -/
theorem inner_octS (P : H3) (μ : Measure (ProjectiveSpace Octonion 3)) [IsFiniteMeasure μ] :
    inner P (octS μ) = ∫ x, inner P (pt x) ∂μ := by
  have hint : ∀ k, Integrable (fun x : ProjectiveSpace Octonion 3 => toVec (pt x) k) μ :=
    fun k => Integrable.of_bound (continuous_toVec_pt k).aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun x => by
        rw [Real.norm_eq_abs]; exact abs_toVec_le (isPoint_pt x) k)
  rw [inner_eq_sum, octS, toVec_ofVec]
  simp_rw [inner_eq_sum]
  rw [integral_finsetSum _ fun k _ => (hint k).const_mul _]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [integral_const_mul]

theorem inner_E33 (Y : H3) : inner E33 Y = Y.a3 := by
  simp [H3.inner, E33, oinner, Octonion.re]

theorem inner_diag3 (X : H3) (l1 l2 l3 : ℝ) :
    inner X (diag3 l1 l2 l3) = l1 * X.a1 + l2 * X.a2 + l3 * X.a3 := by
  simp [H3.inner, diag3, oinner, Octonion.re]; ring

/-- §3. An automorphism diagonalizes `S = ∫ Π_x dμ(x)` on `𝕆P²`. -/
theorem oct_spectral (μ : Measure (ProjectiveSpace Octonion 3)) [IsProbabilityMeasure μ] :
    ∃ q : Fin 3 → ProjectiveSpace Octonion 3, ∃ l, octOverlap.Spectral μ q l := by
  obtain ⟨g, l1, l2, l3, hg⟩ := exists_aut_diag (octS μ)
  set E : Fin 3 → H3 := ![E11, E22, E33] with hEdef
  have hE : ∀ i, IsPoint (E i) := fun i => by
    fin_cases i
    · exact isPoint_E11
    · exact isPoint_E22
    · exact isPoint_E33
  have hq : ∀ i, IsPoint (g.symm (E i)) := fun i => g.symm.isPoint (hE i)
  have hk : ∀ (p : ProjectiveSpace Octonion 3) i,
      octOverlap.κ p (pointOf (hq i)) = inner (g (pt p)) (E i) := fun p i => by
    rw [octOverlap_κ, pt_pointOf, ← g.map_inner, Aut.apply_symm_apply]
  have hcoord : ∀ X : H3, inner X (E 0) = X.a1 ∧ inner X (E 1) = X.a2 ∧ inner X (E 2) = X.a3 :=
    fun X => ⟨by rw [inner_comm]; exact inner_E11 X, by rw [inner_comm]; exact inner_E22 X,
      by rw [inner_comm]; exact inner_E33 X⟩
  refine ⟨fun i => pointOf (hq i), ![l1, l2, l3], ?_, ?_, ?_⟩
  · intro i j hij
    rw [octOverlap_κ, pt_pointOf, pt_pointOf, g.symm.map_inner]
    fin_cases i <;> fin_cases j <;>
      first
      | exact absurd rfl hij
      | simp [hEdef, H3.inner, E11, E22, E33, oinner, Octonion.re]
  · intro p
    simp only [Fin.sum_univ_three, hk, (hcoord _).1, (hcoord _).2.1, (hcoord _).2.2]
    exact (g.isPoint (isPoint_pt p)).2
  · intro p
    simp only [octOverlap_κ]
    rw [← inner_octS, ← g.map_inner, hg, inner_diag3, Fin.sum_univ_three]
    have hk' : ∀ i, inner (pt p) (pt (pointOf (hq i))) = inner (g (pt p)) (E i) := fun i => by
      rw [← octOverlap_κ]; exact hk p i
    simp only [hk', (hcoord _).1, (hcoord _).2.1, (hcoord _).2.2]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons]

end ProjectiveAngle
