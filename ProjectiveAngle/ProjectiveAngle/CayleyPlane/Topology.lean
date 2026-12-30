import ProjectiveAngle.CayleyPlane.Homogeneity

/-!
# Topology of the octonions and of the Cayley plane

The topology of `Octonion` is induced by the bijection `toProd : 𝕆 → ℍ × ℍ`, so it is a
homeomorphism and the algebraic operations are continuous.
-/

open Quaternion Topology

namespace ProjectiveAngle

namespace Octonion

theorem isInducing_toProd : Topology.IsInducing toProd := ⟨rfl⟩

/-- The pair of quaternions, as an equivalence. -/
def equivProd : Octonion ≃ ℍ[ℝ] × ℍ[ℝ] where
  toFun := toProd
  invFun p := ⟨p.1, p.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- `𝕆 ≃ₜ ℍ × ℍ`. -/
noncomputable def homeomorphProd : Octonion ≃ₜ ℍ[ℝ] × ℍ[ℝ] :=
  equivProd.toHomeomorphOfIsInducing isInducing_toProd

theorem continuous_toProd : Continuous toProd := isInducing_toProd.continuous

theorem continuous_fstQ : Continuous Octonion.fst :=
  _root_.continuous_fst.comp continuous_toProd

theorem continuous_sndQ : Continuous Octonion.snd :=
  _root_.continuous_snd.comp continuous_toProd

theorem continuous_iff {X : Type*} [TopologicalSpace X] {f : X → Octonion} :
    Continuous f ↔ Continuous (fun x => (f x).fst) ∧ Continuous (fun x => (f x).snd) := by
  rw [isInducing_toProd.continuous_iff]
  exact continuous_prodMk

theorem continuous_mk {X : Type*} [TopologicalSpace X] {f g : X → ℍ[ℝ]} (hf : Continuous f)
    (hg : Continuous g) : Continuous (fun x => (⟨f x, g x⟩ : Octonion)) :=
  continuous_iff.mpr ⟨hf, hg⟩

theorem continuous_mul : Continuous (fun p : Octonion × Octonion => p.1 * p.2) := by
  apply continuous_iff.mpr
  have h1 : Continuous (fun p : Octonion × Octonion => p.1.fst) :=
    continuous_fstQ.comp _root_.continuous_fst
  have h2 : Continuous (fun p : Octonion × Octonion => p.1.snd) :=
    continuous_sndQ.comp _root_.continuous_fst
  have h3 : Continuous (fun p : Octonion × Octonion => p.2.fst) :=
    continuous_fstQ.comp _root_.continuous_snd
  have h4 : Continuous (fun p : Octonion × Octonion => p.2.snd) :=
    continuous_sndQ.comp _root_.continuous_snd
  constructor
  · exact (h1.mul h3).sub (h4.star.mul h2)
  · exact (h4.mul h1).add (h2.mul h3.star)

theorem continuous_star : Continuous (star : Octonion → Octonion) :=
  continuous_mk continuous_fstQ.star continuous_sndQ.neg

theorem continuous_add : Continuous (fun p : Octonion × Octonion => p.1 + p.2) := by
  have h1 : Continuous (fun p : Octonion × Octonion => p.1.fst) :=
    continuous_fstQ.comp _root_.continuous_fst
  have h2 : Continuous (fun p : Octonion × Octonion => p.1.snd) :=
    continuous_sndQ.comp _root_.continuous_fst
  have h3 : Continuous (fun p : Octonion × Octonion => p.2.fst) :=
    continuous_fstQ.comp _root_.continuous_snd
  have h4 : Continuous (fun p : Octonion × Octonion => p.2.snd) :=
    continuous_sndQ.comp _root_.continuous_snd
  exact continuous_mk (h1.add h3) (h2.add h4)

theorem continuous_re : Continuous Octonion.re :=
  (Quaternion.continuous_re).comp continuous_fstQ

theorem isEmbedding_toProd : Topology.IsEmbedding toProd := ⟨isInducing_toProd, toProd_injective⟩

instance : T2Space Octonion := isEmbedding_toProd.t2Space

instance : ContinuousAdd Octonion := ⟨continuous_add⟩
instance : ContinuousMul Octonion := ⟨continuous_mul⟩
instance : ContinuousStar Octonion := ⟨continuous_star⟩

theorem normSq_eq_norm (a : Octonion) : normSq a = ‖a.fst‖ ^ 2 + ‖a.snd‖ ^ 2 := by
  simp only [sq, ← Quaternion.normSq_eq_norm_mul_self, Quaternion.normSq_def']
  unfold Octonion.normSq; ring

theorem continuous_normSq : Continuous Octonion.normSq := by
  have : Octonion.normSq = fun a => ‖a.fst‖ ^ 2 + ‖a.snd‖ ^ 2 := funext normSq_eq_norm
  rw [this]
  exact ((continuous_norm.comp continuous_fstQ).pow 2).add ((continuous_norm.comp continuous_sndQ).pow 2)

/-- The closed unit ball of `𝕆` (for `normSq`) is compact. -/
theorem isCompact_normSq_le_one : IsCompact {a : Octonion | normSq a ≤ 1} := by
  set K := {p : ℍ[ℝ] × ℍ[ℝ] | ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 ≤ 1}
  have hK : IsCompact K := by
    refine (isCompact_closedBall (0 : ℍ[ℝ] × ℍ[ℝ]) 1).of_isClosed_subset
      (isClosed_le (((continuous_norm.comp _root_.continuous_fst).pow 2).add
        ((continuous_norm.comp _root_.continuous_snd).pow 2)) continuous_const) ?_
    intro p hp
    simp only [K, Set.mem_ofPred_eq] at hp
    simp only [Metric.mem_closedBall, dist_zero_right, Prod.norm_def, max_le_iff]
    constructor <;> nlinarith [norm_nonneg p.1, norm_nonneg p.2, sq_nonneg (‖p.1‖ - 1),
      sq_nonneg (‖p.2‖ - 1)]
  have : {a : Octonion | normSq a ≤ 1} = homeomorphProd ⁻¹' K := by
    ext a
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, K, normSq_eq_norm]
    rfl
  rw [this]
  exact homeomorphProd.isCompact_preimage.mpr hK

end Octonion

open Octonion

namespace H3

/-- The coordinates of a point of the statement-level Cayley plane form a point of `h₃(𝕆)`. -/
theorem isPoint_ofMatrix {P : Matrix (Fin 3) (Fin 3) Octonion} (hP : P.IsHermitian)
    (h2 : P * P = P) (h1 : RealPart.re P.trace = 1) : IsPoint (ofMatrix P) := by
  have hX := toMatrix_ofMatrix hP
  refine ⟨toMatrix_injective ?_, ?_⟩
  · rw [← toMatrix_mul_self, hX, h2]
  · rw [← re_trace_toMatrix, hX, h1]

/-- Every entry of a point lies in the closed unit ball. -/
theorem normSq_entry_le_one {X : H3} (hX : IsPoint X) (i j : Fin 3) :
    normSq (toMatrix X i j) ≤ 1 := by
  obtain ⟨n1, n2, n3⟩ := hX.a_nonneg
  obtain ⟨r1, r2, r3⟩ := hX.rank_one
  have htr := hX.2
  unfold tr at htr
  have hs : ∀ a : Octonion, normSq (star a) = normSq a := normSq_star
  fin_cases i <;> fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, toMatrix_00, toMatrix_01,
      toMatrix_02, toMatrix_10, toMatrix_11, toMatrix_12, toMatrix_20, toMatrix_21, toMatrix_22,
      normSq_ofReal, hs, ← r1, ← r2, ← r3] <;> nlinarith

end H3

/-- The trace-one projections in `3 × 3` octonion matrices: the Cayley plane. -/
def cayleySet : Set (Matrix (Fin 3) (Fin 3) Octonion) :=
  {P | P.IsHermitian ∧ P * P = P ∧ RealPart.re P.trace = 1}

theorem isCompact_cayleySet : IsCompact cayleySet := by
  have hB : IsCompact (Set.pi Set.univ fun _ : Fin 3 =>
      Set.pi Set.univ fun _ : Fin 3 => {a : Octonion | normSq a ≤ 1}) :=
    isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_normSq_le_one
  refine hB.of_isClosed_subset ?_ ?_
  · have c1 : Continuous (fun P : Matrix (Fin 3) (Fin 3) Octonion => P.conjTranspose) :=
      continuous_id.matrix_conjTranspose
    have c2 : Continuous (fun P : Matrix (Fin 3) (Fin 3) Octonion => P * P) :=
      continuous_id.matrix_mul continuous_id
    have c3 : Continuous (fun P : Matrix (Fin 3) (Fin 3) Octonion => RealPart.re P.trace) :=
      continuous_re.comp continuous_id.matrix_trace
    exact (isClosed_eq c1 continuous_id).inter
      ((isClosed_eq c2 continuous_id).inter (isClosed_eq c3 continuous_const))
  · rintro P ⟨hH, h2, h1⟩
    simp only [Set.mem_pi, Set.mem_univ, true_implies, Set.mem_ofPred_eq]
    intro i j
    rw [← H3.toMatrix_ofMatrix hH]
    exact H3.normSq_entry_le_one (H3.isPoint_ofMatrix hH h2 h1) i j

instance : CompactSpace (ProjectiveSpace Octonion 3) :=
  isCompact_iff_compactSpace.mp isCompact_cayleySet

end ProjectiveAngle
