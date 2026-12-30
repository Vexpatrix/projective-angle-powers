import ProjectiveAngle.Vectors.SpectralTop
import ProjectiveAngle.Theorem1.Assembly

/-!
# Theorem 1 on `𝔽P^d`, `𝔽 = ℝ, ℂ, ℍ`: the overlap kernel and the spectral data

* `vecOverlap F m`: `κ(x, y) = tr(Π_x Π_y)` on `ProjectiveSpace F m`, with `θ = angle` and
  `I_λ = energy` (definitionally).
* `matS μ`: `S = ∫ Π_x dμ(x)`, entrywise Bochner integrals; `tr(A S) = ∫ tr(A Π_x) dμ(x)`.
* `vec_spectral`: the spectral data of `S` (§3: Diagonalize), from `exists_eigenbasis`.
-/

open MeasureTheory Matrix Finset Quaternion
open scoped ENNReal

set_option linter.unusedSectionVars false

namespace ProjectiveAngle

open Scal Theorem1

variable {F : Type*} [NormedDivisionRing F] [NormedAlgebra ℝ F] [StarRing F] [ContinuousStar F]
  [StarModule ℝ F] [ProperSpace F] [RealPart F] [ProjScalar F] [ProjScalarNorm F] {m : ℕ}

local notation "re" => RealPart.re

/-! ## Topology -/

instance : SecondCountableTopology (Matrix (Fin m) (Fin m) F) :=
  inferInstanceAs (SecondCountableTopology (Fin m → Fin m → F))

instance : SecondCountableTopology (ProjectiveSpace F m) :=
  inferInstanceAs (SecondCountableTopology
    ({P : Matrix (Fin m) (Fin m) F | P.IsHermitian ∧ P * P = P ∧ RealPart.re P.trace = 1} : Set _))

instance : T2Space (ProjectiveSpace F m) :=
  inferInstanceAs (T2Space
    {P : Matrix (Fin m) (Fin m) F // P.IsHermitian ∧ P * P = P ∧ RealPart.re P.trace = 1})

theorem continuous_proj : Continuous fun x : ProjectiveSpace F m => x.proj := continuous_subtype_val

theorem continuous_proj_apply (i j : Fin m) :
    Continuous fun x : ProjectiveSpace F m => x.proj i j :=
  (continuous_apply j).comp ((continuous_apply i).comp continuous_proj)

/-- The real part as a continuous `ℝ`-linear map. -/
def reCLM : F →L[ℝ] ℝ where
  toFun := re
  map_add' := ProjScalar.re_add
  map_smul' := ProjScalar.re_smul
  cont := ProjScalarNorm.continuous_re

/-! ## Unit representatives -/

theorem unit_rep (x : ProjectiveSpace F m) : ∃ a : Fin m → F, ip a a = 1 ∧ x.proj = vproj a := by
  obtain ⟨a, ha, h⟩ := exists_unit_vproj x.2.1 x.2.2.1 x.2.2.2
  exact ⟨a, ha, h.symm⟩

/-- The point of a unit vector. -/
def ptOf {a : Fin m → F} (ha : ip a a = 1) : ProjectiveSpace F m := ⟨vproj a, vproj_mem ha⟩

theorem nsq_one : nsq (1 : F) = 1 := by
  rw [nsq, star_one, one_mul, ← map_one (algebraMap ℝ F), ProjScalar.re_algebraMap]

theorem nsq_ip_comm (a b : Fin m → F) : nsq (ip a b) = nsq (ip b a) := by
  rw [← star_ip, nsq_star]

/-- If `|⟨a, b⟩|² = 1` for unit `a`, `b`, then `b b* = a a*`. -/
theorem vproj_eq_of_nsq_one {a b : Fin m → F} (ha : ip a a = 1) (hb : ip b b = 1)
    (h : nsq (ip a b) = 1) : vproj b = vproj a := by
  set w : Fin 1 → Fin m → F := fun _ => a
  have hw : Orthonormal' w := fun i j => by rw [Subsingleton.elim i j]; simp [w, ha]
  have hr := nrm_resid hw b
  simp only [w, Finset.univ_unique, Finset.sum_singleton, nrm_of_unit hb, h] at hr
  have hres : resid w b = 0 := by
    by_contra hne
    obtain ⟨r, _, hu⟩ := exists_unit_of_ne hne
    have : nrm (resid w b) = 0 := by linarith
    have h1 := nrm_rsmul (resid w b) (algebraMap ℝ F r)
    rw [this, zero_mul, nrm_of_unit hu] at h1
    exact one_ne_zero h1
  have hbq : b = rsmul a (ip a b) := by
    rw [resid, sub_eq_zero] at hres
    simpa [w] using hres
  set q := ip a b
  have hq : q * star q = 1 := by rw [mul_star, h, map_one]
  rw [hbq]
  ext i j
  simp only [vproj, rsmul, Matrix.of_apply, StarMul.star_mul]
  rw [show a i * q * (star q * star (a j)) = a i * (q * star q) * star (a j) by
    simp only [mul_assoc], hq, mul_one]

/-! ## The overlap kernel -/

theorem kappa_vec {x y : ProjectiveSpace F m} {a b : Fin m → F} (hx : x.proj = vproj a)
    (hy : y.proj = vproj b) : re (x.proj * y.proj).trace = nsq (ip a b) := by
  rw [hx, hy, re_trace_vproj_mul]

/-- **The overlap `κ(x, y) = tr(Π_x Π_y)` on `𝔽P^{m-1}`.** -/
def vecOverlap (F : Type*) [NormedDivisionRing F] [NormedAlgebra ℝ F] [StarRing F]
    [ContinuousStar F] [StarModule ℝ F] [ProperSpace F] [RealPart F] [ProjScalar F]
    [ProjScalarNorm F] (m : ℕ) : Overlap (ProjectiveSpace F m) where
  κ x y := re (x.proj * y.proj).trace
  cont := by
    refine ProjScalarNorm.continuous_re.comp (Continuous.matrix_trace ?_)
    exact (continuous_proj.comp continuous_fst).matrix_mul (continuous_proj.comp continuous_snd)
  symm x y := by
    obtain ⟨a, ha, hx⟩ := unit_rep x
    obtain ⟨b, hb, hy⟩ := unit_rep y
    rw [kappa_vec hx hy, kappa_vec hy hx, nsq_ip_comm]
  nonneg x y := by
    obtain ⟨a, ha, hx⟩ := unit_rep x
    obtain ⟨b, hb, hy⟩ := unit_rep y
    rw [kappa_vec hx hy]; exact nsq_nonneg _
  le_one x y := by
    obtain ⟨a, ha, hx⟩ := unit_rep x
    obtain ⟨b, hb, hy⟩ := unit_rep y
    rw [kappa_vec hx hy]
    have := nsq_ip_le (v := b) ha
    rwa [nrm_of_unit hb] at this
  self x := by
    obtain ⟨a, ha, hx⟩ := unit_rep x
    rw [kappa_vec hx hx, ha, nsq_one]
  eq_of_one x y h := by
    obtain ⟨a, ha, hx⟩ := unit_rep x
    obtain ⟨b, hb, hy⟩ := unit_rep y
    rw [kappa_vec hx hy] at h
    apply Subtype.ext
    change x.proj = y.proj
    rw [hx, hy, vproj_eq_of_nsq_one ha hb h]

theorem vecOverlap_ang (x y : ProjectiveSpace F m) : (vecOverlap F m).ang x y = angle x y := rfl

theorem vecOverlap_energy (lam : ℝ) (μ : Measure (ProjectiveSpace F m)) :
    (vecOverlap F m).energy lam μ = energy lam μ := rfl

/-! ## `S = ∫ Π_x dμ(x)` -/

theorem nsq_le_norm_sq (a : F) : nsq a = ‖a‖ ^ 2 := (ProjScalarNorm.norm_sq a).symm

theorem norm_proj_le (x : ProjectiveSpace F m) (i j : Fin m) : ‖x.proj i j‖ ≤ 1 := by
  have h : re x.proj.trace = ∑ j, ∑ k, nsq (x.proj j k) := re_trace_eq_of_idem x.2.1 x.2.2.1
  have htr : re x.proj.trace = 1 := x.2.2.2
  rw [htr] at h
  have h1 : nsq (x.proj i j) ≤ ∑ j, ∑ k, nsq (x.proj j k) :=
    (Finset.single_le_sum (f := fun k => nsq (x.proj i k)) (fun k _ => nsq_nonneg _)
      (Finset.mem_univ j)).trans
      (Finset.single_le_sum (f := fun j => ∑ k, nsq (x.proj j k))
        (fun j _ => Finset.sum_nonneg fun k _ => nsq_nonneg _) (Finset.mem_univ i))
  rw [← h, nsq_le_norm_sq] at h1
  nlinarith [norm_nonneg (x.proj i j)]

theorem integrable_proj (μ : Measure (ProjectiveSpace F m)) [IsFiniteMeasure μ] (i j : Fin m) :
    Integrable (fun x : ProjectiveSpace F m => x.proj i j) μ :=
  Integrable.of_bound (continuous_proj_apply i j).aestronglyMeasurable 1
    (Filter.Eventually.of_forall fun x => norm_proj_le x i j)

/-- **`S = ∫ Π_x dμ(x)`**, entrywise. -/
noncomputable def matS (μ : Measure (ProjectiveSpace F m)) : Matrix (Fin m) (Fin m) F :=
  Matrix.of fun i j => ∫ x, x.proj i j ∂μ

theorem matS_isHermitian (μ : Measure (ProjectiveSpace F m)) : (matS μ).IsHermitian := by
  ext i j
  simp only [Matrix.conjTranspose_apply, matS, Matrix.of_apply]
  have h := (starL' ℝ : F ≃L[ℝ] F).integral_comp_comm (μ := μ) (fun x => x.proj j i)
  simp only [starL'_apply] at h
  rw [← h]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  have := congrFun (congrFun x.2.1 i) j
  rw [Matrix.conjTranspose_apply] at this
  exact this

/-- `tr(A S) = ∫ tr(A Π_x) dμ(x)`. -/
theorem re_trace_mul_matS (A : Matrix (Fin m) (Fin m) F) (μ : Measure (ProjectiveSpace F m))
    [IsFiniteMeasure μ] : re (A * matS μ).trace = ∫ x, re (A * x.proj).trace ∂μ := by
  have hL : ∀ i j, re (A i j * ∫ x, x.proj j i ∂μ) = ∫ x, re (A i j * x.proj j i) ∂μ := by
    intro i j
    have := (reCLM.comp (ContinuousLinearMap.mul ℝ F (A i j))).integral_comp_comm
      (integrable_proj μ j i)
    simpa [reCLM] using this.symm
  have hint : ∀ i j, Integrable (fun x : ProjectiveSpace F m => re (A i j * x.proj j i)) μ :=
    fun i j => (reCLM.comp (ContinuousLinearMap.mul ℝ F (A i j))).integrable_comp
      (integrable_proj μ j i)
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, matS, Matrix.of_apply, re_sum, hL]
  symm
  rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hint i j]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ fun j _ => hint i j]

theorem nsq_zero' : nsq (0 : F) = 0 := by rw [nsq, zero_mul, Scal.re_zero]

/-- `tr(Π_u S) = Re⟨u, S u⟩`. -/
theorem re_trace_vproj_mul_mat (u : Fin m → F) (S : Matrix (Fin m) (Fin m) F) :
    re (vproj u * S).trace = re (ip u (S *ᵥ u)) := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, vproj, Matrix.of_apply, re_sum, ip,
    mulVec_apply, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
  rw [mul_assoc, ProjScalar.re_mul_comm, mul_assoc]

/-- `Re⟨u, S u⟩ = Σᵢ lᵢ |⟨vᵢ, u⟩|²` in an orthonormal eigenbasis. -/
theorem quad_eig {S : Matrix (Fin m) (Fin m) F} {v : Fin m → Fin m → F} {l : Fin m → ℝ}
    (hv : Orthonormal' v) (hl : ∀ i, S *ᵥ v i = rsmul (v i) (algebraMap ℝ F (l i)))
    (u : Fin m → F) : re (ip u (S *ᵥ u)) = ∑ i, l i * nsq (ip (v i) u) := by
  have hSu : S *ᵥ u = ∑ i, rsmul (v i) (algebraMap ℝ F (l i) * ip (v i) u) := by
    conv_lhs => rw [expand hv u]
    rw [mulVec_sum']
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mulVec_rsmul, hl i]
    ext k; simp only [rsmul, mul_assoc]
  rw [hSu, ip_sum_right, re_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [ip_rsmul_right, ← star_ip, ← mul_assoc, ← alg_comm, mul_assoc, star_mul_self', ← map_mul,
    ProjScalar.re_algebraMap]

/-- **The spectral data of `S = ∫ Π dμ`** on `𝔽P^{m-1}` (Diagonalize `S`). -/
theorem vec_spectral (μ : Measure (ProjectiveSpace F m)) [IsProbabilityMeasure μ] :
    ∃ q : Fin m → ProjectiveSpace F m, ∃ l, (vecOverlap F m).Spectral μ q l := by
  obtain ⟨v, l, hv, hl⟩ := exists_eigenbasis (matS_isHermitian μ)
  have hvu : ∀ i, ip (v i) (v i) = 1 := fun i => by rw [hv i i, ite_eq_left rfl]
  refine ⟨fun i => ptOf (hvu i), l, ?_, ?_, ?_⟩
  · intro i j hij
    change re ((vproj (v i)) * (vproj (v j))).trace = 0
    rw [re_trace_vproj_mul, hv i j, ite_eq_right hij, nsq_zero']
  · intro p
    obtain ⟨u, hu, hp⟩ := unit_rep p
    change ∑ i, re (p.proj * vproj (v i)).trace = 1
    simp_rw [hp, re_trace_vproj_mul, nsq_ip_comm u]
    rw [← parseval hv u, nrm_of_unit hu]
  · intro p
    obtain ⟨u, hu, hp⟩ := unit_rep p
    change ∫ x, re (p.proj * x.proj).trace ∂μ = ∑ i, l i * re (p.proj * vproj (v i)).trace
    rw [← re_trace_mul_matS, hp, re_trace_vproj_mul_mat, quad_eig hv hl]
    simp_rw [re_trace_vproj_mul, nsq_ip_comm u]

/-! ## Lemma 1 and the difference projection -/

/-- both estimates of Lemma 1 on `𝔽P^{m-1}`: `Π_{e₋}` is the point of the unit vector `e₋`. -/
theorem vec_pair (x y : ProjectiveSpace F m) (ht0 : 0 < (vecOverlap F m).ang x y)
    (ht1 : (vecOverlap F m).ang x y < Real.pi / 2) :
    ∃ e : ProjectiveSpace F m, ∀ z, 2 * Real.tan ((vecOverlap F m).ang x y / 2) *
        (1 - Real.sin ((vecOverlap F m).ang x y)) * Real.sqrt ((vecOverlap F m).κ e z) ^ 2 ≤
      g ((vecOverlap F m).ang x z) + g ((vecOverlap F m).ang y z) ∧
      2 * Real.sin ((vecOverlap F m).ang x y / 2) *
        (1 - Real.sin ((vecOverlap F m).ang x y)) * Real.sqrt ((vecOverlap F m).κ e z) ≤
      g ((vecOverlap F m).ang x z) + g ((vecOverlap F m).ang y z) := by
  obtain ⟨u, v, e, f, -, -, -, -, -, hf, -, -, -, hEM⟩ := two_plane_vec x y ht0 ht1
  refine ⟨ptOf hf, fun z => ?_⟩
  have h := (threePoint_vec m x y z ht0 ht1)
  rw [hEM] at h
  have hk : re (vproj f * z.proj).trace = (vecOverlap F m).κ (ptOf hf) z := rfl
  rw [hk] at h
  exact h

/-! ## Frames -/

/-- **A frame is `m` pairwise orthogonal points.** -/
theorem vec_isFrame_iff (q : Fin m → ProjectiveSpace F m) :
    IsFrame q ↔ ∀ i j, i ≠ j → (vecOverlap F m).κ (q i) (q j) = 0 := by
  constructor
  · rintro ⟨hq, -⟩ i j hij
    have h := congrArg (fun M => re (Matrix.trace M)) (hq i j hij)
    simp only [Matrix.trace_add, ProjScalar.re_add, Matrix.trace_zero, Scal.re_zero] at h
    have hs := (vecOverlap F m).symm (q i) (q j)
    change re ((q i).proj * (q j).proj).trace = re ((q j).proj * (q i).proj).trace at hs
    change re ((q i).proj * (q j).proj).trace = 0
    linarith
  · intro horth
    choose a ha hp using fun i => unit_rep (q i)
    have hip : ∀ i j, i ≠ j → ip (a i) (a j) = 0 := fun i j hij => by
      have := horth i j hij
      change re ((q i).proj * (q j).proj).trace = 0 at this
      rw [kappa_vec (hp i) (hp j)] at this
      exact nsq_eq_zero this
    have hon : Orthonormal' a := fun i j => by
      split_ifs with hij
      · rw [hij, ha j]
      · exact hip i j hij
    refine ⟨fun i j hij => ?_, ?_⟩
    · rw [hp i, hp j, vproj_mul, vproj_mul, hip i j hij, hip j i (Ne.symm hij)]
      ext k l; simp
    · ext k l
      have e := congrFun (expand hon (ebas l)) k
      simp only [Finset.sum_apply, rsmul, ip_ebas] at e
      simp only [Matrix.sum_apply, hp, vproj, Matrix.of_apply, Matrix.one_apply]
      rw [← e]; simp [ebas]

/-- The standard frame `E₁₁, …, E_mm`. -/
theorem vec_exists_frame : ∃ q : Fin m → ProjectiveSpace F m,
    ∀ i j, i ≠ j → (vecOverlap F m).κ (q i) (q j) = 0 := by
  have hu : ∀ j, ip (ebas (F := F) (m := m) j) (ebas j) = 1 := fun j => by
    rw [ip_ebas]; simp [ebas]
  refine ⟨fun j => ptOf (hu j), fun i j hij => ?_⟩
  change re ((vproj (F := F) (ebas i)) * (vproj (ebas j))).trace = 0
  rw [re_trace_vproj_mul, ip_ebas]
  simp [ebas, Ne.symm hij, nsq_zero']

/-! ## From the key property to the maximizers -/

/-- On `𝔽P^{m-1}`, the key property at `λ > 0` gives Theorem 1's conclusion. -/
theorem vec_frameMaximizers (hm : 0 < m) {lam : ℝ} (hlam : 0 < lam)
    (hkey : (vecOverlap F m).Key m lam) : FrameMaximizers F m lam := by
  intro μ
  have h := (vecOverlap F m).maximizers_iff hm hlam hkey vec_exists_frame μ
  unfold IsMaximizer IsUniformFrameMeasure
  simp only [vecOverlap_energy] at h
  rw [h]
  simp only [vec_isFrame_iff]

end ProjectiveAngle
