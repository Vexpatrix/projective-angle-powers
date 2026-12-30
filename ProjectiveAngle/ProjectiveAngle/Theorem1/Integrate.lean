import ProjectiveAngle.Theorem1.Weight

/-!
# §3. Cancellation and rigidity

L is the mean of W. The row condition comes from the first variation.
The normalized pair law has both marginals μ. Equality after integrating the scalar
comparison forces the two frame angles almost surely.
-/

open MeasureTheory Real Filter

namespace ProjectiveAngle.Theorem1.Overlap

variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
  [SecondCountableTopology X] [T2Space X] [CompactSpace X] {K : Overlap X}
  {μ : Measure X} [IsProbabilityMeasure μ]

theorem mean_W (K : Overlap X) (μ : Measure X) [IsProbabilityMeasure μ] :
    ∫ p, K.pairFn W p ∂μ.prod μ = 1 - K.energy (13/10) μ := by
  have ha : Integrable (K.pairFn W) (μ.prod μ) := intC (contW.comp K.continuous_ang)
  rw [integral_prod _ ha]
  have hi : Integrable (fun p : X × X => (2*K.ang p.1 p.2/π) ^ (13/10 : ℝ)) (μ.prod μ) :=
    integrable_ang μ (measurable_kern _) 1 fun t a b => abs_kern_le (by norm_num) a b
  have hlu (x : X) : K.row W μ x = 1 - ∫ y, (2*K.ang x y/π) ^ (13/10 : ℝ) ∂μ := by
    unfold row W
    rw [integral_sub (integrable_const _) (integrable_ang_left μ (measurable_kern _) 1
      (fun t a b => abs_kern_le (by norm_num) a b) x)]
    simp
  change ∫ x, K.row W μ x ∂μ = _
  simp_rw [hlu]
  rw [integral_sub (integrable_const _) hi.integral_prod_left]
  simp [energy]

/-- §3. The joint law ν has density W(θ(x,y))/L with respect to μ ⊗ μ.
All uses below have L positive. -/
noncomputable def coupling (K : Overlap X) (μ : Measure X) (L : ℝ) : Measure (X × X) :=
  (μ.prod μ).withDensity fun p => ENNReal.ofReal (K.pairFn W p / L)

omit [IsProbabilityMeasure μ] in
theorem integral_coupling {L : ℝ} (hp : 0 < L) (f : X × X → ℝ) :
    ∫ p, f p ∂K.coupling μ L = (∫ p, K.pairFn W p * f p ∂μ.prod μ) / L := by
  have ca : Continuous (K.pairFn W) := contW.comp K.continuous_ang
  unfold coupling
  rw [integral_withDensity_eq_integral_toReal_smul
    (ca.div_const L).measurable.ennreal_ofReal
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top) f, ← integral_div]
  refine integral_congr_ae (Eventually.of_forall fun p => ?_)
  have hn : 0 ≤ K.pairFn W p := (W_mem (K := K) p.1 p.2).1
  simp only [ENNReal.toReal_ofReal (div_nonneg hn hp.le), smul_eq_mul, div_mul_eq_mul_div]

/-- Both coordinate laws are μ. Test against bounded continuous functions,
using the two orders of integration and the almost everywhere identity V = L. -/
theorem coupling_marginals {L : ℝ} (hp : 0 < L) (he : ∀ᵐ x ∂μ, K.row W μ x = L) :
    IsProbabilityMeasure (K.coupling μ L) ∧ (K.coupling μ L).map Prod.fst = μ ∧
      (K.coupling μ L).map Prod.snd = μ := by
  have ca : Continuous (K.pairFn W) := contW.comp K.continuous_ang
  have : IsFiniteMeasure (K.coupling μ L) :=
    isFiniteMeasure_withDensity_ofReal (intC (ν := μ.prod μ) (ca.div_const L)).2
  have h₁ : (K.coupling μ L).map Prod.fst = μ := by
    apply ext_of_forall_integral_eq_of_IsFiniteMeasure
    intro f
    have hi : Integrable (fun p => K.pairFn W p * f p.1) (μ.prod μ) :=
      intC (ca.mul (f.continuous.comp continuous_fst))
    rw [integral_map measurable_fst.aemeasurable f.continuous.aestronglyMeasurable,
      integral_coupling hp, integral_prod _ hi, div_eq_iff hp.ne', mul_comm,
      ← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [he] with x hx
    rw [integral_mul_const, ← hx]; rfl
  have h₂ : (K.coupling μ L).map Prod.snd = μ := by
    apply ext_of_forall_integral_eq_of_IsFiniteMeasure
    intro f
    have hi : Integrable (fun p => K.pairFn W p * f p.2) (μ.prod μ) :=
      intC (ca.mul (f.continuous.comp continuous_snd))
    rw [integral_map measurable_snd.aemeasurable f.continuous.aestronglyMeasurable,
      integral_coupling hp, integral_prod_symm _ hi, div_eq_iff hp.ne', mul_comm,
      ← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [he] with y hy
    rw [integral_mul_const, ← hy]
    exact congrArg (fun z => z * f y) (integral_congr_ae (Eventually.of_forall fun x =>
      congrArg W (K.ang_symm x y)))
  refine ⟨(Measure.isProbabilityMeasure_map_iff measurable_fst.aemeasurable).mp ?_, h₁, h₂⟩
  rw [h₁]
  infer_instance

/-- Average (7) against ν. The marginals preserve the two row means,
and the normalizing factor cancels the factor L in (7). -/
theorem weighted (hpair : K.Pair) {L : ℝ} (hp : 0 < L)
    (hl : ∀ x, L ≤ K.row W μ x) (he : ∀ᵐ x ∂μ, K.row W μ x = L) :
    ∫ p, K.pairFn W p * K.pairFn gain p ∂μ.prod μ ≤ ∫ p, K.pairFn g p ∂μ.prod μ := by
  let ν := K.coupling μ L
  let G := K.row g μ
  have cg : Continuous G := cont_row contG
  have cf : Continuous (K.pairFn gain) := contF.comp K.continuous_ang
  obtain ⟨hν, h₁, h₂⟩ := coupling_marginals hp he
  have i₁ : Integrable (fun p => G p.1) ν := intC (cg.comp continuous_fst)
  have i₂ : Integrable (fun p => G p.2) ν := intC (cg.comp continuous_snd)
  have hG : ∫ x, G x ∂μ = ∫ p, K.pairFn g p ∂μ.prod μ :=
    (integral_prod _ (intC (contG.comp K.continuous_ang))).symm
  have g₁ : ∫ p, G p.1 ∂ν = ∫ x, G x ∂μ := by
    rw [← integral_map (μ := ν) measurable_fst.aemeasurable cg.aestronglyMeasurable, h₁]
  have g₂ : ∫ p, G p.2 ∂ν = ∫ x, G x ∂μ := by
    rw [← integral_map (μ := ν) measurable_snd.aemeasurable cg.aestronglyMeasurable, h₂]
  have hb : ∫ p, 2*L*K.pairFn gain p ∂ν ≤ ∫ p, G p.1 + G p.2 ∂ν := by
    refine integral_mono ((intC cf).const_mul _) (i₁.add i₂) fun p => ?_
    rw [mul_right_comm]
    exact pair_bound hpair hl p.1 p.2
  rw [integral_const_mul, integral_add i₁ i₂, g₁, g₂, hG, integral_coupling hp,
      mul_assoc, mul_div_cancel₀ _ hp.ne'] at hb
  linarith only [hb]

theorem rigid (hpair : K.Pair) {L : ℝ} (hm : 0 < ∫ p, K.κ p.1 p.2 ∂μ.prod μ)
    (hmean : ∫ p, K.pairFn W p ∂μ.prod μ = L)
    (hl : ∀ x, L ≤ K.row W μ x) (hκ : L ≤ ∫ p, K.κ p.1 p.2 ∂μ.prod μ) :
    ∀ᵐ p ∂μ.prod μ, K.κ p.1 p.2 = 0 ∨ K.κ p.1 p.2 = 1 := by
  let A := K.pairFn W
  let F := K.pairFn gain
  let B := K.pairFn g
  let D := fun p : X × X => K.κ p.1 p.2
  have ca : Continuous A := contW.comp K.continuous_ang
  have cf : Continuous F := contF.comp K.continuous_ang
  have cb : Continuous B := contG.comp K.continuous_ang
  have cd : Continuous D := K.cont
  have hle (p : X × X) : D p + 0.63*B p ≤ A p + 0.63*(A p * F p) := by
    have h := scalar (K.ang_nonneg p.1 p.2) (K.ang_le p.1 p.2)
    rw [K.cos_ang_sq] at h
    change D p + 0.63*B p ≤ A p*(1+0.63*F p) at h
    linarith only [h]
  have hi : Integrable A (μ.prod μ) := intC ca
  have hp : 0 < L := by
    have hn : 0 ≤ A := fun p => (W_mem (K := K) p.1 p.2).1
    by_contra! h0
    have hz := (integral_eq_zero_iff_of_nonneg hn hi).mp
      (le_antisymm (hmean.trans_le h0) (integral_nonneg hn))
    have hd : ∫ p, D p ∂μ.prod μ ≤ ∫ _p, (0:ℝ) ∂μ.prod μ := by
      refine integral_mono_ae (intC cd) (integrable_const _) ?_
      filter_upwards [hz] with p hZ
      have he : A p = 0 := hZ
      have ht := hle p
      rw [he] at ht
      have hg : 0 ≤ B p := (g_mem (K.ang_nonneg _ _) (K.ang_le _ _)).1
      linarith
    rw [integral_zero] at hd
    exact hm.not_ge hd
  have he : ∀ᵐ x ∂μ, K.row W μ x = L := by
    have hi' : Integrable (K.row W μ) μ := intC (cont_row contW)
    rw [integral_prod _ hi] at hmean
    have eq : (fun _ : X => L) =ᵐ[μ] K.row W μ :=
      (integral_eq_iff_of_ae_le (integrable_const _) hi' (Eventually.of_forall hl)).mp
        (by rw [integral_const]; simpa [A, pairFn, row] using hmean.symm)
    exact eq.symm
  have hw : ∫ p, A p * F p ∂μ.prod μ ≤ ∫ p, B p ∂μ.prod μ := weighted hpair hp hl he
  have il : Integrable (fun p => D p + 0.63 * B p) (μ.prod μ) :=
    (intC cd).add ((intC cb).const_mul _)
  have ir : Integrable (fun p => A p + 0.63 * (A p * F p)) (μ.prod μ) :=
    hi.add ((intC (ca.mul cf)).const_mul _)
  have eq : (fun p => D p + 0.63 * B p) =ᵐ[μ.prod μ] fun p => A p + 0.63 * (A p * F p) := by
    refine (integral_eq_iff_of_ae_le il ir (Eventually.of_forall hle)).mp
      (le_antisymm (integral_mono il ir hle) ?_)
    have hif : Integrable (fun p => A p * F p) (μ.prod μ) := intC (ca.mul cf)
    rw [integral_add hi (hif.const_mul _),
      integral_add (intC cd) ((intC cb).const_mul _), integral_const_mul, integral_const_mul]
    exact add_le_add (hmean.trans_le hκ) (mul_le_mul_of_nonneg_left hw (by norm_num))
  filter_upwards [eq] with p heq
  rcases (K.ang_nonneg p.1 p.2).eq_or_lt with h|h
  · exact Or.inr ((K.ang_eq_zero_iff ..).mp h.symm)
  rcases (K.ang_le p.1 p.2).eq_or_lt with k|k
  · exact Or.inl ((K.ang_eq_pi_div_two_iff ..).mp k)
  have hs := (lemma2_thm _ h k).2
  rw [K.cos_ang_sq] at hs
  change D p + 0.63*B p < A p*(1+0.63*F p) at hs
  change D p + 0.63*B p = A p + 0.63*(A p * F p) at heq
  linarith only [hs, heq]

end ProjectiveAngle.Theorem1.Overlap
