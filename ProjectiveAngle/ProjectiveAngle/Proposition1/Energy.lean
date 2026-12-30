import ProjectiveAngle.Proposition1.Kernel

/-!
# Proposition 1: the energy form

For a nonempty compact metric space `X`, the kernel `K(x, y) = d(x, y)^λ` (`λ > 0`) is continuous
and bounded, so the potential `U_β(x) = ∫ K(x, y) dβ(y)` and the bilinear form
`B(α, β) = ∫ U_β dα` are defined for finite Borel measures, and `I(μ) = B(μ, μ)`. Bilinearity over
sums, scalar multiples and Dirac masses gives the mass-moving formula of the paper.
-/

open MeasureTheory Filter Topology

namespace ProjectiveAngle.Prop1

variable {X : Type*} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
  {lam : ℝ}

/-- The kernel `d(x, y)^λ`. -/
noncomputable def K (lam : ℝ) (x y : X) : ℝ := dist x y ^ lam

/-- The potential `U_β(x) = ∫ d(x, y)^λ dβ(y)`. -/
noncomputable def U (lam : ℝ) (β : Measure X) (x : X) : ℝ := ∫ y, K lam x y ∂β

/-- The bilinear form `B(α, β) = ∫ U_β dα`. -/
noncomputable def B (lam : ℝ) (α β : Measure X) : ℝ := ∫ x, U lam β x ∂α

omit [CompactSpace X] [MeasurableSpace X] [BorelSpace X] in
theorem K_continuous (hl : 0 < lam) : Continuous (fun q : X × X => K lam q.1 q.2) :=
  (continuous_fst.dist continuous_snd).rpow_const fun _ => Or.inr hl.le

omit [CompactSpace X] [MeasurableSpace X] [BorelSpace X] in
theorem K_nonneg (x y : X) : 0 ≤ K lam x y := Real.rpow_nonneg dist_nonneg _

omit [CompactSpace X] [MeasurableSpace X] [BorelSpace X] in
theorem K_comm (x y : X) : K lam x y = K lam y x := by rw [K, K, dist_comm]

omit [CompactSpace X] [MeasurableSpace X] [BorelSpace X] in
theorem K_self (hl : 0 < lam) (x : X) : K lam x x = 0 := by
  rw [K, dist_self, Real.zero_rpow hl.ne']

omit [MeasurableSpace X] [BorelSpace X] in
/-- The kernel is bounded. -/
theorem exists_K_bound (hl : 0 < lam) : ∃ M, ∀ x y : X, K lam x y ≤ M := by
  obtain ⟨M, hM⟩ := (isCompact_univ (X := X × X)).exists_bound_of_continuousOn
    (K_continuous hl).continuousOn
  exact ⟨M, fun x y => le_trans (le_abs_self _) (by simpa using hM (x, y) (Set.mem_univ _))⟩

theorem K_integrable (hl : 0 < lam) (β : Measure X) [IsFiniteMeasure β] (x : X) :
    Integrable (K lam x) β := by
  obtain ⟨M, hM⟩ := exists_K_bound (X := X) hl
  refine Integrable.mono' (integrable_const M) ?_ (Eventually.of_forall fun y => ?_)
  · exact ((K_continuous hl).comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
  · rw [Real.norm_eq_abs, abs_of_nonneg (K_nonneg x y)]; exact hM x y

theorem U_continuous (hl : 0 < lam) (β : Measure X) [IsFiniteMeasure β] :
    Continuous (U lam β) := by
  obtain ⟨M, hM⟩ := exists_K_bound (X := X) hl
  refine continuous_of_dominated (bound := fun _ => M) ?_ ?_ (integrable_const M) ?_
  · exact fun x => ((K_continuous hl).comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
  · exact fun x => Eventually.of_forall fun y => by
      rw [Real.norm_eq_abs, abs_of_nonneg (K_nonneg x y)]; exact hM x y
  · exact Eventually.of_forall fun y => (K_continuous hl).comp (continuous_id.prodMk continuous_const)

theorem U_integrable (hl : 0 < lam) (α β : Measure X) [IsFiniteMeasure α] [IsFiniteMeasure β] :
    Integrable (U lam β) α := by
  obtain ⟨M, hM⟩ := (isCompact_univ (X := X)).exists_bound_of_continuousOn
    (U_continuous hl β).continuousOn
  exact Integrable.mono' (integrable_const M) (U_continuous hl β).aestronglyMeasurable
    (Eventually.of_forall fun x => hM x (Set.mem_univ x))

section Bilinear

theorem U_add (hl : 0 < lam) (α β : Measure X) [IsFiniteMeasure α] [IsFiniteMeasure β] (x : X) :
    U lam (α + β) x = U lam α x + U lam β x :=
  integral_add_measure (K_integrable hl α x) (K_integrable hl β x)

omit [CompactSpace X] [BorelSpace X] in
theorem U_smul (c : ENNReal) (β : Measure X) (x : X) :
    U lam (c • β) x = c.toReal * U lam β x := by
  rw [U, integral_smul_measure, smul_eq_mul]; rfl

theorem U_dirac (a x : X) : U lam (Measure.dirac a) x = K lam x a := by
  rw [U, integral_dirac]

theorem B_add_left (hl : 0 < lam) (α₁ α₂ β : Measure X) [IsFiniteMeasure α₁]
    [IsFiniteMeasure α₂] [IsFiniteMeasure β] : B lam (α₁ + α₂) β = B lam α₁ β + B lam α₂ β :=
  integral_add_measure (U_integrable hl α₁ β) (U_integrable hl α₂ β)

omit [CompactSpace X] [BorelSpace X] in
theorem B_smul_left (c : ENNReal) (α β : Measure X) :
    B lam (c • α) β = c.toReal * B lam α β := by
  rw [B, integral_smul_measure, smul_eq_mul]; rfl

theorem B_dirac_left (a : X) (β : Measure X) : B lam (Measure.dirac a) β = U lam β a := by
  rw [B, integral_dirac]

theorem B_add_right (hl : 0 < lam) (α β₁ β₂ : Measure X) [IsFiniteMeasure α]
    [IsFiniteMeasure β₁] [IsFiniteMeasure β₂] :
    B lam α (β₁ + β₂) = B lam α β₁ + B lam α β₂ := by
  simp only [B, U_add hl]
  exact integral_add (U_integrable hl α β₁) (U_integrable hl α β₂)

omit [CompactSpace X] [BorelSpace X] in
theorem B_smul_right (c : ENNReal) (α β : Measure X) :
    B lam α (c • β) = c.toReal * B lam α β := by
  simp only [B, U_smul c]
  exact integral_const_mul _ _

theorem B_dirac_right (α : Measure X) (b : X) : B lam α (Measure.dirac b) = U lam α b := by
  unfold B
  have : (fun x => U lam (Measure.dirac b) x) = fun x => K lam b x :=
    funext fun x => by rw [U_dirac, K_comm]
  rw [this]; rfl

end Bilinear

end ProjectiveAngle.Prop1
