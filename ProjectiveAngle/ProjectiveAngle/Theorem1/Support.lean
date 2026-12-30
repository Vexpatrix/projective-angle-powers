import ProjectiveAngle.Theorem1.Overlap

/-!
# Theorem 1: measures supported on orthogonal points

§3. Extend the almost sure restriction on angles to the support and identify the weights.

* `integral_sum_dirac`: integrals against `Σ cᵢ δ_{xᵢ}`.
* `energy_uniform`: the uniform measure on `m` pairwise orthogonal points has energy `1 - 1/m`
  (§1: The energy of the uniform frame measure is `1 - 1/m`).
* `card_le_of_orth`: for the uniform measure on `n > 0` pairwise orthogonal points,
  (5) gives `1/n = 𝔼(cos² θ) ≥ 1/m`, so `n ≤ m`.
* `uniform_of_ae`: if `μ ⊗ μ`-almost every pair has angle `0` or `π/2` and `I_λ(μ) ≥ 1 - 1/m`,
  then `μ` is the uniform measure on `m` pairwise orthogonal points.
-/

open MeasureTheory Real Finset Topology
open scoped ENNReal

set_option linter.unusedSectionVars false

namespace ProjectiveAngle.Theorem1

namespace Overlap

variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
  [SecondCountableTopology X] [T2Space X] {K : Overlap X}

/-- Integrals against a finite combination of Dirac masses. -/
theorem integral_sum_dirac {ι : Type*} (s : Finset ι) (c : ι → ℝ≥0∞) (hc : ∀ i, c i ≠ ∞)
    (x : ι → X) (f : X → ℝ) :
    ∫ z, f z ∂(∑ i ∈ s, c i • Measure.dirac (x i)) = ∑ i ∈ s, (c i).toReal * f (x i) := by
  rw [integral_finsetSum_measure fun i _ => (integrable_dirac (by simp)).smul_measure (hc i)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_smul_measure, integral_dirac, smul_eq_mul]

/-- Integrals against a finite combination of Dirac masses at the points of a finite set. -/
theorem integral_sum_dirac_self (s : Finset X) (c : X → ℝ≥0∞) (hc : ∀ x, c x ≠ ∞) (f : X → ℝ) :
    ∫ z, f z ∂(∑ x ∈ s, c x • Measure.dirac x) = ∑ x ∈ s, (c x).toReal * f x :=
  integral_sum_dirac s c hc id f

/-- The kernel `(2θ/π)^λ` vanishes on the diagonal. -/
theorem kern_self {lam : ℝ} (hlam : 0 < lam) (x : X) : (2 * K.ang x x / π) ^ lam = 0 := by
  rw [K.ang_self, mul_zero, zero_div, zero_rpow hlam.ne']

/-- The kernel `(2θ/π)^λ` is `1` on orthogonal points. -/
theorem kern_orth (lam : ℝ) {x y : X} (h : K.κ x y = 0) : (2 * K.ang x y / π) ^ lam = 1 := by
  rw [(K.ang_eq_pi_div_two_iff x y).mpr h, mul_div_cancel₀ _ (two_ne_zero), div_self pi_ne_zero,
    one_rpow]

/-- The uniform measure on `m` points is a probability measure. -/
theorem isProb_uniform {m : ℕ} (hm : 0 < m) (q : Fin m → X) :
    IsProbabilityMeasure (∑ i, (m : ℝ≥0∞)⁻¹ • Measure.dirac (q i)) := by
  constructor
  simp only [FunLike.coe_sum, Finset.sum_apply, smul_apply, measure_univ, smul_eq_mul,
    mul_one, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  exact ENNReal.mul_inv_cancel (by exact_mod_cast hm.ne') (ENNReal.natCast_ne_top m)

/-- **The energy of a uniform frame measure is `1 - 1/m`.** -/
theorem energy_uniform {m : ℕ} (hm : 0 < m) (q : Fin m → X)
    (hq : ∀ i j, i ≠ j → K.κ (q i) (q j) = 0) {lam : ℝ} (hlam : 0 < lam) :
    K.energy lam (∑ i, (m : ℝ≥0∞)⁻¹ • Measure.dirac (q i)) = 1 - 1 / m := by
  have hinj : Function.Injective q := by
    intro i j hij
    by_contra hne
    have := hq i j hne
    rw [hij, K.self] at this
    exact one_ne_zero this
  have hc : ∀ i : Fin m, (m : ℝ≥0∞)⁻¹ ≠ ∞ := fun _ => ENNReal.inv_ne_top.mpr (by exact_mod_cast hm.ne')
  have hw : ((m : ℝ≥0∞)⁻¹).toReal = 1 / m := by
    rw [ENNReal.toReal_inv, ENNReal.toReal_natCast, one_div]
  unfold energy
  rw [integral_sum_dirac _ _ hc]
  simp_rw [integral_sum_dirac _ _ hc]
  have hk : ∀ i j, (2 * K.ang (q i) (q j) / π) ^ lam = if i = j then 0 else 1 := by
    intro i j
    split_ifs with hij
    · rw [hij]; exact kern_self hlam _
    · exact kern_orth lam (hq i j hij)
  simp only [hk, hw, mul_ite, mul_zero, mul_one]
  have hm' : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  have : ∀ i : Fin m, ∑ j : Fin m, (if i = j then (0 : ℝ) else 1 / m) = (m - 1) / m := by
    intro i
    rw [Finset.sum_ite, Finset.sum_const_zero, zero_add, Finset.sum_const, nsmul_eq_mul]
    have hc : (Finset.univ.filter fun j : Fin m => ¬i = j).card = m - 1 := by
      rw [Finset.filter_ne, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
        Fintype.card_fin]
    rw [hc, Nat.cast_sub (by omega), Nat.cast_one]
    field_simp
  simp only [this, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp

/-- The uniform measure on a finite set. -/
noncomputable def unifSet (s : Finset X) : Measure X :=
  ∑ x ∈ s, ((s.card : ℝ≥0∞)⁻¹) • Measure.dirac x

theorem isProb_unifSet {s : Finset X} (hs : s.Nonempty) : IsProbabilityMeasure (unifSet s) := by
  constructor
  rw [unifSet]
  simp only [FunLike.coe_sum, Finset.sum_apply, smul_apply, measure_univ, smul_eq_mul,
    mul_one, Finset.sum_const, nsmul_eq_mul]
  exact ENNReal.mul_inv_cancel (by exact_mod_cast hs.card_pos.ne') (ENNReal.natCast_ne_top _)

/-- §3. At most `m` points can be pairwise orthogonal. For a nonempty set of
`n` such points, apply (5) to its uniform measure. -/
theorem card_le_of_orth {m : ℕ} (hm : 0 < m)
    (hspec : ∀ μ : Measure X, IsProbabilityMeasure μ → ∃ q : Fin m → X, ∃ l, K.Spectral μ q l)
    (s : Finset X) (hs : ∀ x ∈ s, ∀ y ∈ s, x ≠ y → K.κ x y = 0) : s.card ≤ m := by
  rcases s.eq_empty_or_nonempty with h | hne
  · simp [h]
  have := isProb_unifSet hne
  obtain ⟨q, l, hql⟩ := hspec _ this
  have hd := hql.delta_nonneg hm
  have hn : (0 : ℝ) < s.card := by exact_mod_cast hne.card_pos
  have hc : ∀ x : X, ((s.card : ℝ≥0∞)⁻¹) ≠ ∞ := fun _ =>
    ENNReal.inv_ne_top.mpr (by exact_mod_cast hne.card_pos.ne')
  have hw : ((s.card : ℝ≥0∞)⁻¹).toReal = 1 / s.card := by
    rw [ENNReal.toReal_inv, ENNReal.toReal_natCast, one_div]
  have hint : ∫ x, ∫ y, K.κ x y ∂unifSet s ∂unifSet s = 1 / s.card := by
    unfold unifSet
    rw [integral_sum_dirac_self s _ hc]
    simp_rw [integral_sum_dirac_self s _ hc]
    simp only [hw]
    have : ∀ x ∈ s, ∑ y ∈ s, 1 / (s.card : ℝ) * K.κ x y = 1 / s.card := by
      classical
      intro x hx
      rw [← Finset.sum_erase_add _ _ hx, K.self, Finset.sum_eq_zero fun y hy => by
        rw [hs x hx y (Finset.mem_of_mem_erase hy) (Finset.ne_of_mem_erase hy).symm, mul_zero]]
      ring
    rw [Finset.sum_congr rfl fun x hx => by rw [this x hx], Finset.sum_const, nsmul_eq_mul]
    field_simp
  rw [hint, div_le_div_iff₀ (by exact_mod_cast hm) hn] at hd
  exact_mod_cast (by linarith : (s.card : ℝ) ≤ m)

/-- **A measure on pairwise orthogonal points.** If `μ ⊗ μ`-almost every pair has angle `0` or
`π/2`, then every pair of points of the support does (the set of pairs with `0 < κ < 1` is open
and null), so the support consists of at most `m` pairwise orthogonal points; the energy is
`1 - Σ wₓ²`, and `I_λ(μ) ≥ 1 - 1/m` forces `m` points with equal weights. -/
theorem uniform_of_ae {m : ℕ} (hm : 0 < m)
    (hspec : ∀ μ : Measure X, IsProbabilityMeasure μ → ∃ q : Fin m → X, ∃ l, K.Spectral μ q l)
    {lam : ℝ} (hlam : 0 < lam) (μ : Measure X) [IsProbabilityMeasure μ]
    (hae : ∀ᵐ p ∂(μ.prod μ), K.κ p.1 p.2 = 0 ∨ K.κ p.1 p.2 = 1)
    (hE : 1 - 1 / (m : ℝ) ≤ K.energy lam μ) :
    ∃ q : Fin m → X, (∀ i j, i ≠ j → K.κ (q i) (q j) = 0) ∧
      μ = ∑ i, (m : ℝ≥0∞)⁻¹ • Measure.dirac (q i) := by
  classical
  set S := μ.support with hSdef
  have hS : μ Sᶜ = 0 := Measure.measure_compl_support
  -- all pairs of points of the support have angle `0` or `π/2`
  have hpair : ∀ x ∈ S, ∀ y ∈ S, K.κ x y = 0 ∨ K.κ x y = 1 := by
    intro x hx y hy
    by_contra hcon
    push Not at hcon
    set U := {p : X × X | 0 < K.κ p.1 p.2 ∧ K.κ p.1 p.2 < 1}
    have hUo : IsOpen U := by
      show IsOpen ({p : X × X | 0 < K.κ p.1 p.2} ∩ {p : X × X | K.κ p.1 p.2 < 1})
      exact (isOpen_lt continuous_const K.cont).inter (isOpen_lt K.cont continuous_const)
    have hxyU : (x, y) ∈ U :=
      ⟨lt_of_le_of_ne (K.nonneg x y) (Ne.symm hcon.1), lt_of_le_of_ne (K.le_one x y) hcon.2⟩
    have hU0 : μ.prod μ U = 0 := by
      rw [ae_iff] at hae
      refine measure_mono_null (fun p hp => ?_) hae
      simp only [Set.mem_ofPred_eq, not_or]
      exact ⟨hp.1.ne', hp.2.ne⟩
    obtain ⟨u, hu, v, hv, huv⟩ := mem_nhds_prod_iff.mp (hUo.mem_nhds hxyU)
    have hu0 := (Measure.mem_support_iff_forall x).mp hx u hu
    have hv0 := (Measure.mem_support_iff_forall y).mp hy v hv
    have h0 : μ.prod μ (u ×ˢ v) = 0 := measure_mono_null huv hU0
    rw [Measure.prod_prod] at h0
    exact (ENNReal.mul_pos hu0.ne' hv0.ne').ne' h0
  have horth : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → K.κ x y = 0 := fun x hx y hy hxy =>
    (hpair x hx y hy).resolve_right fun h => hxy (K.eq_of_one x y h)
  -- the support is finite
  have hfin : S.Finite := by
    by_contra hinf
    obtain ⟨t, ht, htc⟩ := Set.Infinite.exists_subset_card_eq hinf (m + 1)
    have := card_le_of_orth hm hspec t fun x hx y hy hxy => horth x (ht hx) y (ht hy) hxy
    omega
  set s := hfin.toFinset
  have hsS : ∀ x, x ∈ s ↔ x ∈ S := fun x => hfin.mem_toFinset
  have hsS' : (s : Set X) = S := by ext x; simp [hsS]
  have hfinite : ∀ x, μ {x} ≠ ∞ := fun x => measure_ne_top μ _
  -- `μ` is the sum of its atoms on `s`
  have hμ : μ = ∑ x ∈ s, μ {x} • Measure.dirac x := by
    ext A hA
    simp only [FunLike.coe_sum, Finset.sum_apply, smul_apply, smul_eq_mul,
      Measure.dirac_apply' _ hA]
    rw [show μ A = μ (A ∩ S) from (measure_inter_conull hS).symm]
    have : A ∩ S = ↑(s.filter (· ∈ A)) := by ext x; simp [hsS, and_comm]
    rw [this, ← sum_measure_singleton, Finset.sum_filter]
    refine Finset.sum_congr rfl fun x _ => ?_
    by_cases hxA : x ∈ A <;> simp [hxA]
  -- the weights
  obtain ⟨w, hw⟩ : ∃ w : X → ℝ, ∀ x, (μ {x}).toReal = w x := ⟨_, fun _ => rfl⟩
  have hS1 : μ S = 1 := by
    rw [← Set.univ_inter S, measure_inter_conull hS, measure_univ]
  have hsum : ∑ x ∈ s, w x = 1 := by
    simp_rw [← hw]
    rw [← ENNReal.toReal_sum fun x _ => hfinite x, sum_measure_singleton, hsS', hS1,
      ENNReal.toReal_one]
  -- the energy is `1 - Σ wₓ²`
  have hEs : K.energy lam μ = 1 - ∑ x ∈ s, w x ^ 2 := by
    have hk : ∀ x ∈ s, ∀ y ∈ s, (2 * K.ang x y / π) ^ lam = if x = y then 0 else 1 := by
      intro x hx y hy
      split_ifs with hxy
      · rw [hxy]; exact kern_self hlam _
      · exact kern_orth lam (horth x ((hsS x).mp hx) y ((hsS y).mp hy) hxy)
    have hinner : ∀ x ∈ s,
        ∑ y ∈ s, w y * (2 * K.ang x y / π) ^ lam = 1 - w x := by
      intro x hx
      rw [Finset.sum_congr rfl fun y hy => by rw [hk x hx y hy], ← Finset.sum_erase_add _ _ hx,
        Finset.sum_congr rfl fun y hy => by
          rw [ite_eq_right (Finset.ne_of_mem_erase hy).symm, mul_one],
        Finset.sum_erase_eq_sub hx, hsum, ite_eq_left rfl, mul_zero, add_zero]
    unfold energy
    rw [hμ]
    rw [integral_sum_dirac_self s _ hfinite]
    simp_rw [integral_sum_dirac_self s _ hfinite, hw]
    rw [Finset.sum_congr rfl fun x hx => by rw [hinner x hx]]
    simp only [mul_sub, mul_one, Finset.sum_sub_distrib, hsum, sq]
  -- equality forces `m` points of weight `1/m`
  have hcard_le : s.card ≤ m :=
    card_le_of_orth hm hspec s fun x hx y hy hxy => horth x ((hsS x).mp hx) y ((hsS y).mp hy) hxy
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hsq : ∑ x ∈ s, w x ^ 2 ≤ 1 / m := by linarith
  have hcs := sq_sum_le_card_mul_sum_sq (s := s) (f := w)
  rw [hsum, one_pow] at hcs
  have hcard : s.card = m := by
    have h1 : (1 : ℝ) ≤ s.card / m := by
      calc (1 : ℝ) ≤ s.card * ∑ x ∈ s, w x ^ 2 := hcs
        _ ≤ s.card * (1 / m) := mul_le_mul_of_nonneg_left hsq (Nat.cast_nonneg _)
        _ = s.card / m := by ring
    rw [le_div_iff₀ hm', one_mul] at h1
    have : m ≤ s.card := by exact_mod_cast h1
    omega
  have hweq : ∀ x ∈ s, w x = 1 / m := by
    have hvar : ∑ x ∈ s, (w x - 1 / m) ^ 2 = ∑ x ∈ s, w x ^ 2 - 1 / m := by
      have e : ∀ x ∈ s, (w x - 1 / m) ^ 2 = w x ^ 2 - (2 / m) * w x + 1 / (m : ℝ) ^ 2 :=
        fun x _ => by ring
      rw [Finset.sum_congr rfl e, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
        hsum, Finset.sum_const, hcard, nsmul_eq_mul]
      field_simp
      ring
    have h0 : ∑ x ∈ s, (w x - 1 / m) ^ 2 = 0 :=
      le_antisymm (by rw [hvar]; linarith) (Finset.sum_nonneg fun x _ => sq_nonneg _)
    intro x hx
    have := (Finset.sum_eq_zero_iff_of_nonneg fun x _ => sq_nonneg (w x - 1 / m)).mp h0 x hx
    have := pow_eq_zero_iff (n := 2) (by norm_num) |>.mp this
    linarith
  have hatom : ∀ x ∈ s, μ {x} = (m : ℝ≥0∞)⁻¹ := by
    intro x hx
    rw [← ENNReal.ofReal_toReal (hfinite x), hw, hweq x hx, one_div,
      ENNReal.ofReal_inv_of_pos hm', ENNReal.ofReal_natCast]
  -- enumerate the support
  let e : Fin m ≃ s := (finCongr hcard.symm).trans s.equivFin.symm
  refine ⟨fun i => (e i).1, ?_, ?_⟩
  · intro i j hij
    refine horth _ ((hsS _).mp (e i).2) _ ((hsS _).mp (e j).2) ?_
    intro h
    exact hij (e.injective (Subtype.ext h))
  · rw [hμ, Finset.sum_congr rfl fun x hx => by rw [hatom x hx]]
    rw [← Finset.sum_coe_sort s (fun x => (m : ℝ≥0∞)⁻¹ • Measure.dirac x)]
    exact (Equiv.sum_comp e (fun x : s => (m : ℝ≥0∞)⁻¹ • Measure.dirac x.1)).symm

end Overlap

end ProjectiveAngle.Theorem1
