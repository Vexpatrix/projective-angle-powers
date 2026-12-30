import ProjectiveAngle.Theorem1.OctInst
import ProjectiveAngle.Theorem1.VecInst

/-!
# §1. Frame energy and atom count

Orthogonal frame points are distinct since the diagonal overlap is one.
-/

open MeasureTheory Quaternion
open scoped ENNReal

namespace ProjectiveAngle

open Theorem1

instance : StarModule ℝ ℍ[ℝ] := ⟨fun r a => by ext <;> simp⟩

/-- The uniform measure on `m` distinct points has exactly these `m` points as atoms. -/
theorem atoms_uniform {X : Type*} [MeasurableSpace X] [MeasurableSingletonClass X] {m : ℕ}
    (q : Fin m → X) (hq : Function.Injective q) :
    ∃ s : Finset X, s.card = m ∧
      ∀ y, (∑ i, (m : ℝ≥0∞)⁻¹ • Measure.dirac (q i)) {y} ≠ 0 ↔ y ∈ s := by
  classical
  refine ⟨Finset.univ.image q, by
    rw [Finset.card_image_of_injective _ hq, Finset.card_univ, Fintype.card_fin], fun y => ?_⟩
  have hm : (m : ℝ≥0∞)⁻¹ ≠ 0 := ENNReal.inv_ne_zero.mpr (ENNReal.natCast_ne_top m)
  simp only [FunLike.coe_sum, Finset.sum_apply, smul_apply,
    Measure.dirac_apply, smul_eq_mul, Finset.mem_image, Finset.mem_univ, true_and]
  rw [Ne, Finset.sum_eq_zero_iff]
  simp only [Finset.mem_univ, true_implies, mul_eq_zero, hm, false_or, not_forall,
    Set.indicator_apply, Set.mem_singleton_iff, Pi.one_apply]
  constructor
  · rintro ⟨i, hi⟩
    refine ⟨i, ?_⟩
    by_contra h
    simp [h] at hi
  · rintro ⟨i, rfl⟩
    exact ⟨i, by simp⟩

/-- In a frame the `m` points are distinct, on `𝔽P^{m-1}`. -/
theorem vec_frame_injective {F : Type*} [NormedDivisionRing F] [NormedAlgebra ℝ F] [StarRing F]
    [ContinuousStar F] [StarModule ℝ F] [ProperSpace F] [RealPart F] [ProjScalar F]
    [ProjScalarNorm F] {m : ℕ} (x : Fin m → ProjectiveSpace F m) (hx : IsFrame x) :
    Function.Injective x := by
  intro i j hij
  by_contra hne
  have h := (vec_isFrame_iff x).mp hx i j hne
  rw [hij, (vecOverlap F m).self] at h
  exact one_ne_zero h

/-- In a frame the three points are distinct, on `𝕆P²`. -/
theorem oct_frame_injective (x : Fin 3 → ProjectiveSpace Octonion 3) (hx : IsFrame x) :
    Function.Injective x := by
  intro i j hij
  by_contra hne
  have h := (oct_isFrame_iff x).mp hx i j hne
  rw [hij, octOverlap.self] at h
  exact one_ne_zero h

/-- The uniform frame measure has energy `1 - 1/m`, on `𝔽P^{m-1}`. -/
theorem vec_frameEnergy {F : Type*} [NormedDivisionRing F] [NormedAlgebra ℝ F] [StarRing F]
    [ContinuousStar F] [StarModule ℝ F] [ProperSpace F] [RealPart F] [ProjScalar F]
    [ProjScalarNorm F] {m : ℕ} (hm : 0 < m) {lam : ℝ} (hlam : 0 < lam) :
    Statements.UniformFrameEnergy F m lam := by
  rintro μ ⟨x, hx, rfl⟩
  rw [← vecOverlap_energy]
  exact Overlap.energy_uniform (K := vecOverlap F m) hm x ((vec_isFrame_iff x).mp hx) hlam

/-- The uniform frame measure has energy `1 - 1/3`, on `𝕆P²`. -/
theorem oct_frameEnergy {lam : ℝ} (hlam : 0 < lam) :
    Statements.UniformFrameEnergy Octonion 3 lam := by
  rintro μ ⟨x, hx, rfl⟩
  rw [← octOverlap_energy]
  exact Overlap.energy_uniform (K := octOverlap) (by norm_num) x ((oct_isFrame_iff x).mp hx) hlam

/-- **§1: the energy of the uniform frame measure is `1 - 1/m`.** -/
theorem frameEnergy_thm : Statements.frameEnergy :=
  ⟨fun _ _ _ hlam => ⟨vec_frameEnergy (by omega) hlam, vec_frameEnergy (by omega) hlam,
    vec_frameEnergy (by omega) hlam⟩, fun _ hlam => oct_frameEnergy hlam⟩

/-- If the maximizers are the uniform frame measures and frame points are distinct, every
maximizer has exactly `m` atoms. -/
theorem maximizerAtoms_of {F : Type*} [AddCommMonoid F] [Mul F] [One F] [Star F] [RealPart F]
    [TopologicalSpace F] {m : ℕ} [MeasurableSingletonClass (ProjectiveSpace F m)]
    (hinj : ∀ x : Fin m → ProjectiveSpace F m, IsFrame x → Function.Injective x) {lam : ℝ}
    (h : FrameMaximizers F m lam) : Statements.MaximizerAtoms F m lam m := by
  intro μ hμ
  obtain ⟨x, hx, rfl⟩ := (h μ).mp hμ
  exact atoms_uniform x (hinj x hx)

/-- §1. For `λ ≥ 13/10`, every maximizer has exactly `d + 1` atoms. -/
theorem maximizerAtoms_of_theorem1 (h : Statements.theorem1) : Statements.maximizerAtoms := by
  obtain ⟨h1, h2⟩ := h
  refine ⟨fun d hd lam hlam => ?_, fun lam hlam => ?_⟩
  · obtain ⟨a, b, c⟩ := h1 d hd lam hlam
    exact ⟨maximizerAtoms_of vec_frame_injective a, maximizerAtoms_of vec_frame_injective b,
      maximizerAtoms_of vec_frame_injective c⟩
  · exact maximizerAtoms_of oct_frame_injective (h2 lam hlam)

end ProjectiveAngle
