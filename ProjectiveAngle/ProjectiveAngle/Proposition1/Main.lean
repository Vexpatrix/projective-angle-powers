import ProjectiveAngle.Theorem1.Variation
import ProjectiveAngle.Statements

/-!
# Proposition 1

§5. Use dominated convergence on the part of the measure off the atom.
A positive atom must attain the maximum potential by the first variation of §3.
The punctured limit gives a strictly larger potential nearby.
-/

open MeasureTheory Filter Topology ENNReal

namespace ProjectiveAngle.Prop1

variable {X : Type*} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
  {lam : ℝ}

/-- Dominated convergence gives `U_μ(x) - U_μ(p) = w d(x,p)^λ + o(d(x,p)^λ)`: the quotient
`(U_ν(x) - U_ν(p))/d(x,p)^λ` tends to zero when `ν({p}) = 0`. -/
theorem tendsto_potential_quotient (hl0 : 0 < lam) (hl1 : lam < 1) (ν : Measure X)
    [IsFiniteMeasure ν] {p : X} (hνp : ν {p} = 0) :
    Tendsto (fun x => (U lam ν x - U lam ν p) / K lam x p) (𝓝[≠] p) (𝓝 0) := by
  have hint : ∀ x, (U lam ν x - U lam ν p) / K lam x p =
      ∫ y, (K lam x y - K lam p y) / K lam x p ∂ν := fun x => by
    rw [integral_div, integral_sub (K_integrable hl0 ν x) (K_integrable hl0 ν p)]; rfl
  simp only [hint]
  have h0 : (0 : ℝ) = ∫ _y, (0 : ℝ) ∂ν := by simp
  rw [h0]
  refine tendsto_integral_filter_of_dominated_convergence (fun _ => 1) ?_ ?_
    (integrable_const 1) ?_
  · exact Eventually.of_forall fun x => (((K_continuous hl0).comp
      (continuous_const.prodMk continuous_id)).sub ((K_continuous hl0).comp
      (continuous_const.prodMk continuous_id))).div_const _ |>.aestronglyMeasurable
  · filter_upwards [self_mem_nhdsWithin] with x hx
    refine Eventually.of_forall fun y => ?_
    have hK : 0 < K lam x p := Real.rpow_pos_of_pos (dist_pos.mpr hx) _
    rw [Real.norm_eq_abs, abs_div, abs_of_pos hK, div_le_one hK]
    exact abs_rpow_dist_sub_le hl0 hl1.le x y p
  · have hae : ∀ᵐ y ∂ν, y ≠ p := by
      rw [ae_iff]; simpa using hνp
    filter_upwards [hae] with y hy
    exact tendsto_quotient hl0 hl1 hy

/-- **Proposition 1.** -/
theorem atomless (hperf : ∀ x : X, (𝓝[≠] x).NeBot) (hl0 : 0 < lam) (hl1 : lam < 1)
    (μ : Measure X) [IsProbabilityMeasure μ]
    (hmax : ∀ ν : Measure X, IsProbabilityMeasure ν → B lam ν ν ≤ B lam μ μ) (p : X) :
    μ {p} = 0 := by
  by_contra hne
  set W := μ {p}
  have hWtop : W ≠ ⊤ := measure_ne_top μ _
  set w := W.toReal
  have hw : 0 < w := ENNReal.toReal_pos hne hWtop
  -- `μ = ν + w δ_p` with `ν({p}) = 0`
  set ν := μ.restrict {p}ᶜ
  have hdec : μ = ν + W • Measure.dirac p := by
    rw [add_comm, ← Measure.restrict_singleton, Measure.restrict_add_restrict_compl
      (measurableSet_singleton p)]
  have hνp : ν {p} = 0 := by
    rw [Measure.restrict_apply (measurableSet_singleton p)]; simp
  have : IsFiniteMeasure (W • Measure.dirac p) := Measure.smul_finite _ hWtop
  -- the potential of `μ`
  have hU : ∀ x, U lam μ x = U lam ν x + w * K lam x p := fun x => by
    conv_lhs => rw [hdec]
    rw [U_add hl0, U_smul, U_dirac]
  -- a nearby point `x ≠ p` with `U_μ(x) > U_μ(p)`
  have hlim := tendsto_potential_quotient hl0 hl1 ν hνp
  have hev : ∀ᶠ x in 𝓝[≠] p, -(w / 2) < (U lam ν x - U lam ν p) / K lam x p ∧ x ≠ p :=
    (hlim.eventually (lt_mem_nhds (by linarith))).and self_mem_nhdsWithin
  obtain ⟨x, hxF, hxp⟩ := hev.exists
  have hK : 0 < K lam x p := Real.rpow_pos_of_pos (dist_pos.mpr hxp) _
  set δU := U lam μ x - U lam μ p
  have hδ : w / 2 * K lam x p < δU := by
    have e : δU = w * K lam x p + (U lam ν x - U lam ν p) := by
      simp only [δU, hU, K_self hl0]; ring
    rw [lt_div_iff₀ hK] at hxF
    rw [e]; nlinarith
  have hδ0 : 0 < δU := lt_trans (by positivity) hδ
  -- Equality almost everywhere includes the atom p.
  have hub := potential_le hl0 μ hmax
  have hae : ∀ᵐ y ∂μ, U lam μ y = B lam μ μ :=
    (integral_eq_iff_of_ae_le (U_integrable hl0 μ μ)
      (integrable_const (B lam μ μ)) (Eventually.of_forall hub)).mp
        (by rw [integral_const]; simp [B])
  have heq : U lam μ p = B lam μ μ := by
    by_contra h
    rw [ae_iff] at hae
    exact hne (measure_mono_null (Set.singleton_subset_iff.mpr h) hae)
  exact (sub_pos.mp hδ0).not_ge ((hub x).trans heq.ge)

end ProjectiveAngle.Prop1

universe u

open ProjectiveAngle.Prop1 in
/-- **Proposition 1** as stated. The energy `∬ d(x,y)^λ dμ dμ` is `B λ μ μ` by definition. -/
theorem ProjectiveAngle.proposition1_thm : ProjectiveAngle.Statements.proposition1.{u} := by
  intro X _ _ _ _ _ hperf lam hl0 hl1 μ hμ hmax x
  exact atomless hperf hl0 hl1 μ (fun ν hν => hmax ν hν) x

