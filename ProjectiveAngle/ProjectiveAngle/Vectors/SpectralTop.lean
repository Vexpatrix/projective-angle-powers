import ProjectiveAngle.Vectors.Spectral

/-!
# The spectral theorem over `ℝ`, `ℂ`, `ℍ`

`exists_eigenbasis`: every Hermitian `m × m` matrix over `𝔽 = ℝ, ℂ, ℍ` has an orthonormal basis of
eigenvectors with real eigenvalues. By induction: the unit vectors orthogonal to the eigenvectors
found so far form a nonempty compact set (`exists_orth_unit`), `Re⟨u, S u⟩` attains its maximum
there, and the maximizer is an eigenvector (`eig_of_max`).

The scalars enter through `ProjScalarNorm`: `Re` is continuous and `‖a‖² = Re(a ā)`.
-/

open Matrix Finset Quaternion

namespace ProjectiveAngle

/-- The norm of `ℝ`, `ℂ`, `ℍ` is the one of the involution, and the real part is continuous. -/
class ProjScalarNorm (F : Type*) [NormedDivisionRing F] [NormedAlgebra ℝ F] [StarRing F]
    [RealPart F] : Prop where
  continuous_re : Continuous (RealPart.re : F → ℝ)
  norm_sq (a : F) : ‖a‖ ^ 2 = RealPart.re (a * star a)

instance : ProjScalarNorm ℝ where
  continuous_re := continuous_id
  norm_sq a := by simp [RealPart.re, sq]

instance : ProjScalarNorm ℂ where
  continuous_re := Complex.continuous_re
  norm_sq a := by
    simp only [RealPart.re, Complex.star_def, Complex.mul_conj, Complex.ofReal_re,
      Complex.sq_norm]

instance : ProjScalarNorm ℍ[ℝ] where
  continuous_re := Quaternion.continuous_re
  norm_sq a := by
    simp only [RealPart.re, Quaternion.self_mul_star, Quaternion.re_coe, sq,
      Quaternion.normSq_eq_norm_mul_self]

variable {F : Type*} [NormedDivisionRing F] [NormedAlgebra ℝ F] [StarRing F] [ContinuousStar F]
  [ProperSpace F] [RealPart F] [ProjScalar F] [ProjScalarNorm F] {m : ℕ}

local notation "re" => RealPart.re

open Scal

omit [NormedAlgebra ℝ F] [ContinuousStar F] [ProperSpace F] [RealPart F] [ProjScalar F]
  [ProjScalarNorm F] in
theorem continuous_ip_left (a : Fin m → F) : Continuous fun u : Fin m → F => ip a u := by
  unfold ip
  exact continuous_finsetSum _ fun i _ => continuous_const.mul (continuous_apply i)

omit [NormedAlgebra ℝ F] [ProperSpace F] [RealPart F] [ProjScalar F] [ProjScalarNorm F] in
theorem continuous_ip_self : Continuous fun u : Fin m → F => ip u u := by
  unfold ip
  exact continuous_finsetSum _ fun i _ =>
    ((continuous_apply i).star).mul (continuous_apply i)

omit [ProperSpace F] [ProjScalar F] in
theorem continuous_quad (S : Matrix (Fin m) (Fin m) F) :
    Continuous fun u : Fin m → F => re (ip u (S *ᵥ u)) := by
  refine ProjScalarNorm.continuous_re.comp ?_
  unfold ip
  refine continuous_finsetSum _ fun i _ => ((continuous_apply i).star).mul ?_
  simp only [mulVec_apply]
  exact continuous_finsetSum _ fun j _ => continuous_const.mul (continuous_apply j)

/-- The unit vectors orthogonal to a family: a compact set. -/
theorem isCompact_orth {n : ℕ} (w : Fin n → Fin m → F) :
    IsCompact {u : Fin m → F | ip u u = 1 ∧ ∀ i, ip (w i) u = 0} := by
  have hB : IsCompact (Set.pi Set.univ fun _ : Fin m => Metric.closedBall (0 : F) 1) :=
    isCompact_univ_pi fun _ => isCompact_closedBall (0 : F) 1
  refine hB.of_isClosed_subset ?_ ?_
  · show IsClosed ({u : Fin m → F | ip u u = 1} ∩ {u | ∀ i, ip (w i) u = 0})
    refine (isClosed_eq (continuous_ip_self (F := F) (m := m)) continuous_const).inter ?_
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun i => isClosed_eq (continuous_ip_left (w i)) continuous_const
  · rintro u ⟨hu, -⟩
    simp only [Set.mem_pi, Set.mem_univ, true_implies, Metric.mem_closedBall, dist_zero_right]
    intro i
    have h1 : nsq (u i) ≤ nrm u := by
      rw [nrm_eq]
      exact Finset.single_le_sum (f := fun j => nsq (u j)) (fun j _ => nsq_nonneg _)
        (Finset.mem_univ i)
    rw [nrm_of_unit hu] at h1
    have h2 : ‖u i‖ ^ 2 ≤ 1 := by rw [ProjScalarNorm.norm_sq]; exact h1
    nlinarith [norm_nonneg (u i)]

/-- **The spectral theorem over `𝔽 = ℝ, ℂ, ℍ`**: an orthonormal basis of eigenvectors with real
eigenvalues. -/
theorem exists_eigenbasis {S : Matrix (Fin m) (Fin m) F} (hS : S.IsHermitian) :
    ∃ v : Fin m → Fin m → F, ∃ l : Fin m → ℝ, Orthonormal' v ∧
      ∀ i, S *ᵥ v i = rsmul (v i) (algebraMap ℝ F (l i)) := by
  -- build `k` orthonormal eigenvectors for every `k ≤ m`
  have key : ∀ k, k ≤ m → ∃ v : Fin k → Fin m → F, ∃ l : Fin k → ℝ, Orthonormal' v ∧
      ∀ i, S *ᵥ v i = rsmul (v i) (algebraMap ℝ F (l i)) := by
    intro k
    induction k with
    | zero => intro _; exact ⟨fun i => i.elim0, fun i => i.elim0, fun i => i.elim0,
        fun i => i.elim0⟩
    | succ k ih =>
      intro hk
      obtain ⟨v, l, hv, hl⟩ := ih (by omega)
      obtain ⟨u1, hu1, hu1o⟩ := exists_orth_unit (by omega) hv
      obtain ⟨u₀, ⟨hu₀, hu₀o⟩, hmax⟩ := (isCompact_orth v).exists_isMaxOn ⟨u1, hu1, hu1o⟩
        (continuous_quad S).continuousOn
      have heig := eig_of_max hS (fun i => ⟨l i, hl i⟩) hu₀ hu₀o fun u hu huo =>
        hmax ⟨hu, huo⟩
      refine ⟨Fin.snoc v u₀, Fin.snoc l (re (ip u₀ (S *ᵥ u₀))), ?_, ?_⟩
      · intro i j
        refine Fin.lastCases ?_ (fun i => ?_) i <;> refine Fin.lastCases ?_ (fun j => ?_) j
        · simp [hu₀]
        · simp only [Fin.snoc_last, Fin.snoc_castSucc]
          rw [← star_ip, hu₀o j, star_zero, ite_eq_right_iff.mpr (fun h => absurd h (Fin.castSucc_lt_last j).ne')]
        · simp only [Fin.snoc_last, Fin.snoc_castSucc]
          rw [hu₀o i, ite_eq_right (Fin.castSucc_lt_last i).ne]
        · simp only [Fin.snoc_castSucc, Fin.castSucc_inj]
          exact hv i j
      · intro i
        refine Fin.lastCases ?_ (fun i => ?_) i
        · simp only [Fin.snoc_last]; exact heig
        · simp only [Fin.snoc_castSucc]; exact hl i
  exact key m le_rfl

end ProjectiveAngle
