import ProjectiveAngle.Defs

/-!
# Theorem 1: the overlap kernel and the spectral data of `S`

The proof of Theorem 1 uses the points of `M` through `κ(x, y) = cos² θ(x, y) = Re tr(Π_x Π_y)`,
through the spectral data of `S = ∫ Π_x dμ(x)`, and through Lemma 1. This file records the
properties of `κ` that are used (`Overlap`), the projective angle `θ = arccos √κ`, the energy, and
the consequences of a spectral decomposition `S = Σ lᵢ Π_{qᵢ}` over a frame `q`, stated through
`Re tr(Π_p S) = ∫ κ(p, x) dμ(x) = Σ lᵢ κ(p, qᵢ)`:
`lᵢ ≥ 0`, `Σ lᵢ = 1` and `λ_min ≤ Re tr(Π_p S) ≤ λ_max`. The second moment in (5) satisfies
`𝔼(cos² θ) = ∬ κ = Σ lᵢ² ≥ 1/m` by Cauchy–Schwarz.
-/

open MeasureTheory Real Finset
open scoped ENNReal

set_option linter.unusedSectionVars false

namespace ProjectiveAngle.Theorem1

/-- The properties of the overlap `κ(x, y) = tr(Π_x Π_y) = cos² θ(x, y)` used in Theorem 1. -/
structure Overlap (X : Type*) [TopologicalSpace X] where
  /-- The overlap `κ(x, y) = tr(Π_x Π_y)`. -/
  κ : X → X → ℝ
  cont : Continuous fun p : X × X => κ p.1 p.2
  symm : ∀ x y, κ x y = κ y x
  nonneg : ∀ x y, 0 ≤ κ x y
  le_one : ∀ x y, κ x y ≤ 1
  self : ∀ x, κ x x = 1
  eq_of_one : ∀ x y, κ x y = 1 → x = y

namespace Overlap

variable {X : Type*} [TopologicalSpace X] (K : Overlap X)

/-! ## The projective angle -/

/-- The projective angle `θ(x, y) = arccos √κ(x, y) ∈ [0, π/2]`. -/
noncomputable def ang (x y : X) : ℝ := arccos (√(K.κ x y))

theorem cos_ang (x y : X) : cos (K.ang x y) = √(K.κ x y) :=
  cos_arccos (by linarith [sqrt_nonneg (K.κ x y)]) (sqrt_le_one.mpr (K.le_one x y))

theorem cos_ang_sq (x y : X) : cos (K.ang x y) ^ 2 = K.κ x y := by
  rw [K.cos_ang, sq_sqrt (K.nonneg x y)]

theorem sin_ang_sq (x y : X) : sin (K.ang x y) ^ 2 = 1 - K.κ x y := by
  rw [sin_sq, K.cos_ang_sq]

theorem ang_nonneg (x y : X) : 0 ≤ K.ang x y := arccos_nonneg _

theorem ang_le (x y : X) : K.ang x y ≤ π / 2 := arccos_le_pi_div_two.mpr (sqrt_nonneg _)

theorem ang_symm (x y : X) : K.ang x y = K.ang y x := by rw [ang, ang, K.symm]

theorem ang_eq_zero_iff (x y : X) : K.ang x y = 0 ↔ K.κ x y = 1 := by
  rw [ang, arccos_eq_zero, one_le_sqrt]
  exact ⟨fun h => le_antisymm (K.le_one x y) h, fun h => h.ge⟩

theorem ang_eq_pi_div_two_iff (x y : X) : K.ang x y = π / 2 ↔ K.κ x y = 0 := by
  rw [ang, arccos_eq_pi_div_two, sqrt_eq_zero (K.nonneg x y)]

theorem ang_self (x : X) : K.ang x x = 0 := (K.ang_eq_zero_iff x x).mpr (K.self x)

theorem continuous_ang : Continuous fun p : X × X => K.ang p.1 p.2 :=
  continuous_arccos.comp (continuous_sqrt.comp K.cont)

/-- The energy `I_λ(μ) = ∬ (2θ/π)^λ dμ dμ`. -/
noncomputable def energy [MeasurableSpace X] (lam : ℝ) (μ : Measure X) : ℝ :=
  ∫ x, ∫ y, (2 * K.ang x y / π) ^ lam ∂μ ∂μ

theorem base_mem (x y : X) : 0 ≤ 2 * K.ang x y / π ∧ 2 * K.ang x y / π ≤ 1 := by
  have h0 := K.ang_nonneg x y
  have h1 := K.ang_le x y
  constructor
  · positivity
  · rw [div_le_one pi_pos]; linarith

/-! ## Integrals over `μ ⊗ μ` -/

variable [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]

/-- A bounded measurable function on pairs is integrable for any finite measure. -/
theorem integrable_of_bdd {Y : Type*} [MeasurableSpace Y] {f : Y → ℝ} (hf : Measurable f) (C : ℝ)
    (hC : ∀ p, |f p| ≤ C) (ν : Measure Y) [IsFiniteMeasure ν] : Integrable f ν :=
  Integrable.of_bound hf.aestronglyMeasurable C (Filter.Eventually.of_forall fun p => by
    rw [Real.norm_eq_abs]; exact hC p)

theorem measurable_κ : Measurable fun p : X × X => K.κ p.1 p.2 := K.cont.measurable

theorem measurable_ang : Measurable fun p : X × X => K.ang p.1 p.2 := K.continuous_ang.measurable

theorem measurable_κ_left (x : X) : Measurable fun y => K.κ x y :=
  K.measurable_κ.comp (measurable_const.prodMk measurable_id)

/-- An iterated integral of a bounded measurable function is the integral over `μ ⊗ μ`. -/
theorem iint_eq (μ : Measure X) [IsFiniteMeasure μ] {f : X × X → ℝ} (hf : Measurable f) (C : ℝ)
    (hC : ∀ p, |f p| ≤ C) : ∫ x, ∫ y, f (x, y) ∂μ ∂μ = ∫ p, f p ∂μ.prod μ :=
  (integral_prod f (integrable_of_bdd hf C hC _)).symm

/-! ## Spectral data of `S = ∫ Π dμ` -/

/-- `S = Σ lᵢ Π_{qᵢ}` over a frame `q`, tested against the points: `q` is a frame
(pairwise orthogonal, `Σ κ(p, qᵢ) = tr Π_p = 1`), and `tr(Π_p S) = ∫ κ(p, x) dμ(x) = Σ lᵢ κ(p, qᵢ)`. -/
def Spectral {m : ℕ} (μ : Measure X) (q : Fin m → X) (l : Fin m → ℝ) : Prop :=
  (∀ i j, i ≠ j → K.κ (q i) (q j) = 0) ∧ (∀ p, ∑ i, K.κ p (q i) = 1) ∧
    ∀ p, ∫ x, K.κ p x ∂μ = ∑ i, l i * K.κ p (q i)

variable {K}

theorem integrable_κ_left (μ : Measure X) [IsFiniteMeasure μ] (p : X) :
    Integrable (fun x => K.κ p x) μ :=
  integrable_of_bdd (K.measurable_κ_left p) 1
    (fun x => by rw [abs_of_nonneg (K.nonneg p x)]; exact K.le_one p x) μ

section Spectral

variable {m : ℕ} {μ : Measure X} {q : Fin m → X} {l : Fin m → ℝ}

theorem Spectral.kron (h : K.Spectral μ q l) (i j : Fin m) :
    K.κ (q i) (q j) = if i = j then 1 else 0 := by
  split_ifs with hij
  · rw [hij, K.self]
  · exact h.1 i j hij

/-- `lᵢ = tr(Π_{qᵢ} S)`. -/
theorem Spectral.l_eq (h : K.Spectral μ q l) (i : Fin m) : l i = ∫ x, K.κ (q i) x ∂μ := by
  rw [h.2.2 (q i)]
  simp only [h.kron, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_ite_eq]
  simp

theorem Spectral.l_nonneg (h : K.Spectral μ q l) (i : Fin m) : 0 ≤ l i := by
  rw [h.l_eq i]; exact integral_nonneg fun x => K.nonneg _ _

variable [IsProbabilityMeasure μ]

/-- `tr S = Σ lᵢ = 1`. -/
theorem Spectral.sum_l (h : K.Spectral μ q l) : ∑ i, l i = 1 := by
  simp_rw [h.l_eq]
  rw [← integral_finsetSum _ fun i _ => integrable_κ_left (K := K) μ (q i)]
  simp_rw [K.symm (q _)]
  simp [h.2.1]

/-- `tr(S²) = ∬ κ = Σ lᵢ²`. -/
theorem Spectral.iint_κ (h : K.Spectral μ q l) :
    ∫ x, ∫ y, K.κ x y ∂μ ∂μ = ∑ i, l i ^ 2 := by
  have hint : ∀ i, Integrable (fun x => l i * K.κ x (q i)) μ := fun i =>
    ((integrable_κ_left (K := K) μ (q i)).const_mul (l i)).congr
      (Filter.Eventually.of_forall fun x => by simp only [K.symm (q i) x])
  calc ∫ x, ∫ y, K.κ x y ∂μ ∂μ = ∫ x, ∑ i, l i * K.κ x (q i) ∂μ :=
        integral_congr_ae (Filter.Eventually.of_forall fun x => h.2.2 x)
    _ = ∑ i, ∫ x, l i * K.κ x (q i) ∂μ := integral_finsetSum _ fun i _ => hint i
    _ = ∑ i, l i ^ 2 := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [integral_const_mul, sq]
        congr 1
        rw [h.l_eq i]
        exact integral_congr_ae (Filter.Eventually.of_forall fun x => K.symm x (q i))

/-- `tr(Π_p S) ≤ λ_max`. -/
theorem Spectral.marg_le (h : K.Spectral μ q l) {L : ℝ} (hL : ∀ i, l i ≤ L) (p : X) :
    ∫ x, K.κ p x ∂μ ≤ L := by
  rw [h.2.2 p]
  calc ∑ i, l i * K.κ p (q i) ≤ ∑ i, L * K.κ p (q i) :=
        Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hL i) (K.nonneg _ _)
    _ = L := by rw [← Finset.mul_sum, h.2.1 p, mul_one]

/-- `λ_min ≤ tr(Π_p S)`. -/
theorem Spectral.le_marg (h : K.Spectral μ q l) {a : ℝ} (ha : ∀ i, a ≤ l i) (p : X) :
    a ≤ ∫ x, K.κ p x ∂μ := by
  rw [h.2.2 p]
  calc a = ∑ i, a * K.κ p (q i) := by rw [← Finset.mul_sum, h.2.1 p, mul_one]
    _ ≤ ∑ i, l i * K.κ p (q i) :=
        Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (ha i) (K.nonneg _ _)

/-- §3, (5). The second moment satisfies `𝔼(cos² θ) ≥ 1/m`. -/
theorem Spectral.delta_nonneg (h : K.Spectral μ q l) (hm : 0 < m) :
    1 / (m : ℝ) ≤ ∫ x, ∫ y, K.κ x y ∂μ ∂μ := by
  rw [h.iint_κ]
  have hcs := sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := l)
  rw [h.sum_l, Finset.card_univ, Fintype.card_fin, one_pow] at hcs
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  rw [div_le_iff₀ hm']
  linarith

end Spectral

end Overlap

end ProjectiveAngle.Theorem1
