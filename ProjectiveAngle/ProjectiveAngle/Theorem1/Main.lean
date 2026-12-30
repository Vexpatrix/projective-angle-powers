import ProjectiveAngle.Theorem1.Integrate
import ProjectiveAngle.Theorem1.Variation
import ProjectiveAngle.Proposition1.BelowOne

/-!
# Theorem 1. One threshold on all four projective spaces

Use the metric constructed for Proposition 1 to apply existence and the first variation.
Only the geometric inputs to the argument depend on the space.
-/

open MeasureTheory Real Quaternion
open scoped ENNReal

namespace ProjectiveAngle

open Theorem1

namespace Theorem1.Overlap

variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
  [SecondCountableTopology X] [T2Space X] [CompactSpace X] (K : Overlap X)

theorem threshold {m : ℕ} (hm : 0 < m) (hgeom : K.TwoOverlaps) (hpair : K.Pair)
    (hspec : ∀ μ : Measure X, IsProbabilityMeasure μ → ∃ q : Fin m → X, ∃ l, K.Spectral μ q l) :
    K.Key m (13/10) := by
  intro μ hμ hE
  have hd : ∀ x : X, Continuous fun y : X => 2 * K.ang y x / Real.pi := fun x =>
    ((K.continuous_ang.comp (continuous_id.prodMk continuous_const)).const_mul 2).div_const _
  have htop := topology_eq_of_continuous_dist (X := X) inferInstance inferInstance (K.metric hgeom) hd
  let M : MetricSpace X := (K.metric hgeom).replaceTopology htop
  have hp : (0:ℝ) < 13/10 := by norm_num
  have step : ∀ ν : Measure X, IsProbabilityMeasure ν →
      (∀ σ : Measure X, IsProbabilityMeasure σ → K.energy (13/10) σ ≤ K.energy (13/10) ν) →
      ∃ q : Fin m → X, (∀ i j, i ≠ j → K.κ (q i) (q j) = 0) ∧
        ν = ∑ i, (m : ℝ≥0∞)⁻¹ • Measure.dirac (q i) := by
    intro ν hν hmax
    have hpot : ∀ x, 1 - K.energy (13/10) ν ≤ K.row W ν x := by
      intro x
      have h := @Prop1.potential_le X M ‹_› ‹_› ‹_› _ hp ν hν hmax x
      change (∫ y, (2*K.ang x y/π) ^ (13/10 : ℝ) ∂ν) ≤ K.energy (13/10) ν at h
      have hi : Integrable (fun y => (2*K.ang x y/π) ^ (13/10 : ℝ)) ν :=
        integrable_ang_left ν (measurable_kern _) 1 (fun t a b => abs_kern_le (by norm_num) a b) x
      unfold row W
      rw [integral_sub (integrable_const _) hi]
      simpa using sub_le_sub_left h 1
    have hb := hE.trans (hmax μ hμ)
    obtain ⟨q, l, hq⟩ := hspec ν hν
    have hd' := hq.delta_nonneg hm
    rw [iint_eq (f := fun p : X × X => K.κ p.1 p.2) ν K.measurable_κ 1
      (fun p => by rw [abs_of_nonneg (K.nonneg ..)]; exact K.le_one ..)] at hd'
    exact uniform_of_ae hm hspec hp ν
      (rigid hpair (lt_of_lt_of_le (by positivity) hd') (mean_W K ν) hpot (by linarith)) hb
  obtain ⟨ν, hν, hmax⟩ := @Prop1.exists_max X M ‹_› ‹_› ‹_› _ hp μ hμ
  change ∀ σ : Measure X, IsProbabilityMeasure σ → K.energy (13/10) σ ≤ K.energy (13/10) ν at hmax
  obtain ⟨q, hq, he⟩ := step ν hν hmax
  have hv : K.energy (13/10) ν = 1-1/(m:ℝ) := by rw [he, energy_uniform hm q hq hp]
  exact step μ hμ fun σ hσ => (hmax σ hσ).trans (hv.trans_le hE)

end Theorem1.Overlap

theorem vec_threshold {F : Type*} [NormedDivisionRing F] [NormedAlgebra ℝ F] [StarRing F]
    [ContinuousStar F] [StarModule ℝ F] [ProperSpace F] [RealPart F] [ProjScalar F]
    [ProjScalarNorm F] {m : ℕ} (hm : 0 < m) {lam : ℝ} (hl : 13/10 ≤ lam) :
    FrameMaximizers F m lam :=
  vec_frameMaximizers hm (by linarith)
    (((vecOverlap F m).threshold hm vec_twoOverlaps vec_pair (fun μ _ => vec_spectral μ)).mono
      (by norm_num) hl)

/-- Theorem 1 (thm:main). -/
theorem theorem1_thm : Statements.theorem1 :=
  ⟨fun _ _ _ hl => ⟨vec_threshold (by omega) hl, vec_threshold (by omega) hl,
      vec_threshold (by omega) hl⟩,
    fun _ hl => oct_frameMaximizers (by linarith)
      ((octOverlap.threshold (by norm_num : 0 < 3) oct_twoOverlaps oct_pair
        (fun μ _ => oct_spectral μ)).mono (by norm_num) hl)⟩

/-- §1. Number of atoms of a maximizer in Theorem 1. -/
theorem maximizerAtoms_thm : Statements.maximizerAtoms :=
  maximizerAtoms_of_theorem1 theorem1_thm

end ProjectiveAngle
