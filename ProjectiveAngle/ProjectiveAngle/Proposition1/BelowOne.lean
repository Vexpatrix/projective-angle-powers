import ProjectiveAngle.Proposition1.Main
import ProjectiveAngle.Theorem1.TextClaims

/-!
# §5: the remarks after Proposition 1

For exponents below one, a pole of positive mass or a finite frame support rules out maximality.

Proposition 1 is about a compact metric space without isolated points. To apply it to the
projective spaces this file proves that they are such spaces for the metric `2θ/π`:

* the triangle inequality for the projective angle (`Overlap.ang_triangle`), from the two overlaps
  of §2, `c²a² + s²b² ± 2cs h` with `a² + b² ≤ 1` and `|h| ≤ ab`. They are established for
  `𝔽 = ℝ, ℂ, ℍ` in `vec_twoOverlaps` and for the Cayley plane, by two-point homogeneity, in
  `oct_twoOverlaps`;
* the metric induces the given topology, by compactness (`topology_eq_of_continuous_dist`);
* no point is isolated (`Overlap.neBot_of_near`): a rotation in a real two-plane moves a point by an
  arbitrarily small angle (`vec_near`, `oct_near`).
-/

open MeasureTheory Filter Topology Quaternion

universe u

namespace ProjectiveAngle

open Scal Theorem1

/-! ## The triangle inequality -/

namespace Theorem1.Overlap

variable {X : Type u} [TopologicalSpace X] (K : Overlap X)

/-- The two squared overlaps of §2: for a pair at angle `0 < t < π/2` and any third point `z`, they
are `c²a² + s²b² ± 2cs h` with `c = cos(t/2)`, `s = sin(t/2)`, `a² + b² ≤ 1` and `|h| ≤ ab`. -/
def TwoOverlaps : Prop :=
  ∀ x y z : X, 0 < K.ang x y → K.ang x y < Real.pi / 2 →
    ∃ a b h : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ a ^ 2 + b ^ 2 ≤ 1 ∧ |h| ≤ a * b ∧
      K.κ x z = Real.cos (K.ang x y / 2) ^ 2 * a ^ 2 + Real.sin (K.ang x y / 2) ^ 2 * b ^ 2 +
        2 * Real.cos (K.ang x y / 2) * Real.sin (K.ang x y / 2) * h ∧
      K.κ y z = Real.cos (K.ang x y / 2) ^ 2 * a ^ 2 + Real.sin (K.ang x y / 2) ^ 2 * b ^ 2 -
        2 * Real.cos (K.ang x y / 2) * Real.sin (K.ang x y / 2) * h

/-- The real inequality behind the triangle inequality: `1 - C² - P² - Q² + 2CPQ ≥ 0` for the
cosines `C = cos t`, `P = √u`, `Q = √v` of the three angles. -/
theorem gram_nonneg {c s a b h : ℝ} (hcs : c ^ 2 + s ^ 2 = 1) (hC : 0 ≤ c ^ 2 - s ^ 2)
    (hab : a ^ 2 + b ^ 2 ≤ 1) (hh : |h| ≤ a * b)
    (hu : 0 ≤ c ^ 2 * a ^ 2 + s ^ 2 * b ^ 2 + 2 * c * s * h) :
    (c ^ 2 * a ^ 2 + s ^ 2 * b ^ 2 + 2 * c * s * h) +
        (c ^ 2 * a ^ 2 + s ^ 2 * b ^ 2 - 2 * c * s * h) + (c ^ 2 - s ^ 2) ^ 2 -
        2 * (c ^ 2 - s ^ 2) * (Real.sqrt (c ^ 2 * a ^ 2 + s ^ 2 * b ^ 2 + 2 * c * s * h) *
          Real.sqrt (c ^ 2 * a ^ 2 + s ^ 2 * b ^ 2 - 2 * c * s * h)) ≤ 1 := by
  have hh2 : h ^ 2 ≤ a ^ 2 * b ^ 2 := by
    rw [← sq_abs, ← mul_pow]
    exact pow_le_pow_left₀ (abs_nonneg h) hh 2
  have hprod : c ^ 2 * a ^ 2 - s ^ 2 * b ^ 2 ≤
      Real.sqrt (c ^ 2 * a ^ 2 + s ^ 2 * b ^ 2 + 2 * c * s * h) *
        Real.sqrt (c ^ 2 * a ^ 2 + s ^ 2 * b ^ 2 - 2 * c * s * h) := by
    rw [← Real.sqrt_mul hu]
    apply Real.le_sqrt_of_sq_le
    have : 0 ≤ 4 * (c ^ 2 * s ^ 2) * (a ^ 2 * b ^ 2 - h ^ 2) :=
      mul_nonneg (by positivity) (by linarith)
    nlinarith [this]
  have h1 := mul_le_mul_of_nonneg_left hprod (by linarith : 0 ≤ 2 * (c ^ 2 - s ^ 2))
  have h2 : 0 ≤ 4 * (c ^ 2 * s ^ 2) * (1 - (a ^ 2 + b ^ 2)) :=
    mul_nonneg (by positivity) (by linarith)
  have hc : c ^ 2 = 1 - s ^ 2 := by linarith
  have key : 2 * (c ^ 2 * a ^ 2 + s ^ 2 * b ^ 2) + (c ^ 2 - s ^ 2) ^ 2 -
      2 * (c ^ 2 - s ^ 2) * (c ^ 2 * a ^ 2 - s ^ 2 * b ^ 2) =
      1 - 4 * (c ^ 2 * s ^ 2) * (1 - (a ^ 2 + b ^ 2)) := by
    rw [hc]; ring
  linarith

/-- **The triangle inequality for the projective angle.** -/
theorem ang_triangle (hK : K.TwoOverlaps) (x y z : X) : K.ang x z ≤ K.ang x y + K.ang y z := by
  rcases (K.ang_nonneg x y).eq_or_lt with h0 | h0
  · have hxy : x = y := K.eq_of_one x y ((K.ang_eq_zero_iff x y).mp h0.symm)
    rw [← h0, zero_add, hxy]
  rcases (K.ang_le x y).eq_or_lt with h1 | h1
  · rw [h1]; linarith [K.ang_le x z, K.ang_nonneg y z]
  by_cases hbig : Real.pi / 2 ≤ K.ang x y + K.ang y z
  · exact (K.ang_le x z).trans hbig
  push Not at hbig
  obtain ⟨a, b, h, -, -, hab, hh, hx, hy⟩ := hK x y z h0 h1
  set t := K.ang x y
  set φ := K.ang y z
  have hφ0 : 0 ≤ φ := K.ang_nonneg y z
  set c := Real.cos (t / 2)
  set s := Real.sin (t / 2)
  have hcs : c ^ 2 + s ^ 2 = 1 := Real.cos_sq_add_sin_sq _
  have hC : Real.cos t = c ^ 2 - s ^ 2 := by
    have := Real.cos_two_mul (t / 2)
    rw [show 2 * (t / 2) = t by ring] at this
    rw [this]; linarith
  have hCpos : 0 < Real.cos t := Real.cos_pos_of_mem_Ioo ⟨by linarith, h1⟩
  have hP : Real.cos (K.ang x z) = Real.sqrt (K.κ x z) := K.cos_ang x z
  have hQ : Real.cos φ = Real.sqrt (K.κ y z) := K.cos_ang y z
  have hP2 : Real.cos (K.ang x z) ^ 2 = K.κ x z := K.cos_ang_sq x z
  have hQ2 : Real.cos φ ^ 2 = K.κ y z := K.cos_ang_sq y z
  have hgram := gram_nonneg hcs (by rw [← hC]; exact hCpos.le) hab hh
    (hx ▸ K.nonneg x z)
  rw [← hx, ← hy, ← hC, ← hP, ← hQ, ← hP2, ← hQ2] at hgram
  have hs1 : 0 ≤ Real.sin t := (Real.sin_pos_of_pos_of_lt_pi h0 (by linarith [Real.pi_pos])).le
  have hs2 : 0 ≤ Real.sin φ :=
    Real.sin_nonneg_of_nonneg_of_le_pi hφ0 (by linarith [K.ang_le y z, Real.pi_pos])
  have hsq : (Real.cos (K.ang x z) - Real.cos t * Real.cos φ) ^ 2 ≤
      (Real.sin t * Real.sin φ) ^ 2 := by
    have e1 := Real.sin_sq_add_cos_sq t
    have e2 := Real.sin_sq_add_cos_sq φ
    have e3 : (Real.sin t * Real.sin φ) ^ 2 =
        (1 - Real.cos t ^ 2) * (1 - Real.cos φ ^ 2) := by
      rw [mul_pow, show Real.sin t ^ 2 = 1 - Real.cos t ^ 2 by linarith,
        show Real.sin φ ^ 2 = 1 - Real.cos φ ^ 2 by linarith]
    rw [e3]; nlinarith [hgram]
  have hlow := (abs_le.mp (abs_le_of_sq_le_sq hsq (mul_nonneg hs1 hs2))).1
  have hcos : Real.cos (t + φ) ≤ Real.cos (K.ang x z) := by
    rw [Real.cos_add]; linarith
  by_contra hcon
  push Not at hcon
  have := Real.cos_lt_cos_of_nonneg_of_le_pi (by linarith : 0 ≤ t + φ)
    (by linarith [K.ang_le x z, Real.pi_pos]) hcon
  linarith

/-! ## The metric `2θ/π` -/

/-- If some points different from `x` have overlap with `x` arbitrarily close to one, then `x` is
not isolated. -/
theorem neBot_of_near [CompactSpace X] (x : X)
    (h : ∀ ε : ℝ, 0 < ε → ∃ y, y ≠ x ∧ 1 - ε < K.κ x y) : (𝓝[≠] x).NeBot := by
  by_contra hbot
  rw [not_neBot] at hbot
  have hopen : IsOpen ({x} : Set X) := isOpen_singleton_iff_punctured_nhds x |>.mpr hbot
  have hcomp : IsCompact ({x}ᶜ : Set X) := hopen.isClosed_compl.isCompact
  obtain ⟨y₀, hy₀, -⟩ := h 1 one_pos
  have hcont : Continuous fun y => K.κ x y := K.cont.comp (by fun_prop : Continuous fun y => (x, y))
  obtain ⟨y₁, hy₁, hmax⟩ := hcomp.exists_isMaxOn ⟨y₀, hy₀⟩ hcont.continuousOn
  have hlt : K.κ x y₁ < 1 := lt_of_le_of_ne (K.le_one x y₁) fun h' => hy₁ (K.eq_of_one x y₁ h').symm
  obtain ⟨y, hy, hyε⟩ := h (1 - K.κ x y₁) (by linarith)
  have : K.κ x y ≤ K.κ x y₁ := hmax hy
  linarith

end Theorem1.Overlap

/-- On a compact space, a metric whose distance functions are continuous induces the given
topology. -/
theorem topology_eq_of_continuous_dist {X : Type u} (U : TopologicalSpace X)
    (hU : @CompactSpace X U) (M : MetricSpace X)
    (h : ∀ x, @Continuous X ℝ U _ fun y => @dist X M.toDist y x) :
    U = M.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace := by
  set T : TopologicalSpace X := M.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace with hT
  have hle : U ≤ T := by
    intro s hs
    rw [@isOpen_iff_forall_mem_open X U]
    intro x hx
    obtain ⟨ε, hε, hball⟩ := (@Metric.isOpen_iff X _ s).mp hs x hx
    refine ⟨@Metric.ball X _ x ε, hball, ?_, @Metric.mem_ball_self X _ x ε hε⟩
    exact @IsOpen.preimage X ℝ U _ _ (h x) _ isOpen_Iio
  refine le_antisymm hle ?_
  intro s hs
  have hclosed : @IsClosed X U sᶜ := @IsOpen.isClosed_compl X U s hs
  have hcomp : @IsCompact X U sᶜ := @IsClosed.isCompact X U _ hU hclosed
  have hcomp' : @IsCompact X T sᶜ := by
    have hid : @Continuous X X U T id := continuous_id_iff_le.mpr hle
    have := @IsCompact.image X X U T _ _ hcomp hid
    rwa [Set.image_id] at this
  have := @IsCompact.isClosed X T _ _ hcomp'
  rw [← compl_compl s]
  exact @IsClosed.isOpen_compl X T _ this

namespace Theorem1.Overlap

variable {X : Type u} [TopologicalSpace X] (K : Overlap X)

/-- The metric `2θ/π`. -/
@[reducible] noncomputable def metric (hK : K.TwoOverlaps) : MetricSpace X where
  dist x y := 2 * K.ang x y / Real.pi
  dist_self x := by rw [K.ang_self]; simp
  dist_comm x y := by rw [K.ang_symm]
  dist_triangle x y z := by
    rw [← add_div, div_le_div_iff_of_pos_right Real.pi_pos]
    linarith [K.ang_triangle hK x y z]
  eq_of_dist_eq_zero {x y} h := by
    have h1 : K.ang x y = 0 := by
      have h2 : 2 * K.ang x y / Real.pi = 0 := h
      rcases div_eq_zero_iff.mp h2 with h3 | h3
      · linarith
      · exact absurd h3 Real.pi_ne_zero
    exact K.eq_of_one x y ((K.ang_eq_zero_iff x y).mp h1)

/-- **Proposition 1 for the projective angle**: below exponent one a maximizer has no atoms. -/
theorem atomless_of_maximizer [CompactSpace X] [Nonempty X] [MeasurableSpace X] [BorelSpace X]
    (hK : K.TwoOverlaps) (hnear : ∀ (x : X) (ε : ℝ), 0 < ε → ∃ y, y ≠ x ∧ 1 - ε < K.κ x y)
    {lam : ℝ} (h0 : 0 < lam) (h1 : lam < 1) (μ : Measure X) [IsProbabilityMeasure μ]
    (hmax : ∀ ν : Measure X, IsProbabilityMeasure ν → K.energy lam ν ≤ K.energy lam μ) (x : X) :
    μ {x} = 0 := by
  have hd : ∀ x : X, Continuous fun y : X => 2 * K.ang y x / Real.pi := fun x =>
    ((K.continuous_ang.comp (continuous_id.prodMk continuous_const)).const_mul 2).div_const _
  have htop := topology_eq_of_continuous_dist (X := X) inferInstance inferInstance (K.metric hK) hd
  let M : MetricSpace X := (K.metric hK).replaceTopology htop
  refine @proposition1_thm X M ‹_› ‹_› ‹_› ‹_› (fun y => K.neBot_of_near y (hnear y)) lam h0 h1 μ
    ‹_› ?_ x
  intro ν hν
  exact hmax ν hν

end Theorem1.Overlap

/-! ## `𝔽 = ℝ, ℂ, ℍ` -/

section Vectors

variable {F : Type u} [NormedDivisionRing F] [NormedAlgebra ℝ F] [StarRing F] [ContinuousStar F]
  [StarModule ℝ F] [ProperSpace F] [RealPart F] [ProjScalar F] [ProjScalarNorm F] {m : ℕ}

local notation "re" => RealPart.re

/-- The projective spaces over `ℝ`, `ℂ`, `ℍ` are compact. -/
instance vec_compactSpace : CompactSpace (ProjectiveSpace F m) := by
  have hB : IsCompact (Set.pi Set.univ fun _ : Fin m => Set.pi Set.univ fun _ : Fin m =>
      Metric.closedBall (0 : F) 1) :=
    isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_closedBall (0 : F) 1
  have hC : IsClosed {P : Matrix (Fin m) (Fin m) F | P.IsHermitian ∧ P * P = P ∧
      RealPart.re P.trace = 1} := by
    have c1 : Continuous fun P : Matrix (Fin m) (Fin m) F => P := continuous_id
    refine (isClosed_eq c1.matrix_conjTranspose c1).inter
      ((isClosed_eq (c1.matrix_mul c1) c1).inter (isClosed_eq ?_ continuous_const))
    exact ProjScalarNorm.continuous_re.comp c1.matrix_trace
  have hS : IsCompact {P : Matrix (Fin m) (Fin m) F | P.IsHermitian ∧ P * P = P ∧
      RealPart.re P.trace = 1} := by
    refine hB.of_isClosed_subset hC fun P hP => ?_
    refine Set.mem_univ_pi.mpr fun i => Set.mem_univ_pi.mpr fun j => ?_
    rw [mem_closedBall_zero_iff]
    exact norm_proj_le (⟨P, hP⟩ : ProjectiveSpace F m) i j
  exact isCompact_iff_compactSpace.mp hS

/-- The two overlaps of §2 for `𝔽 = ℝ, ℂ, ℍ`. -/
theorem vec_twoOverlaps : (vecOverlap F m).TwoOverlaps := by
  intro x y z ht0 ht1
  obtain ⟨u, v, e, f, hu, hvv, hpx, hpy', he, hf, hef, hue, hve, -⟩ := two_plane_vec x y ht0 ht1
  obtain ⟨w, hw, hwz⟩ := exists_unit_vproj z.2.1 z.2.2.1 z.2.2.2
  have hpz : z.proj = vproj w := hwz.symm
  rw [vecOverlap_ang]
  set c := Real.cos (angle x y / 2)
  set s := Real.sin (angle x y / 2)
  set α := ip e w
  set β := ip f w
  have hxw : ip u w = c • α + s • β := by
    rw [hue, ip_add_left, ip_real_smul_left c e w, ip_real_smul_left s f w]
  have hyw : ip v w = c • α - s • β := by
    rw [hve, ip_sub_left, ip_real_smul_left c e w, ip_real_smul_left s f w]
  have ha2 : Real.sqrt (nsq α) ^ 2 = nsq α := Real.sq_sqrt (nsq_nonneg _)
  have hb2 : Real.sqrt (nsq β) ^ 2 = nsq β := Real.sq_sqrt (nsq_nonneg _)
  refine ⟨Real.sqrt (nsq α), Real.sqrt (nsq β), re (α * star β), Real.sqrt_nonneg _,
    Real.sqrt_nonneg _, ?_, ?_, ?_, ?_⟩
  · rw [ha2, hb2]
    have := bessel he hf hef (w := w)
    rwa [nrm, hw, ← map_one (algebraMap ℝ F), ProjScalar.re_algebraMap] at this
  · have hsq : (re (α * star β)) ^ 2 ≤ nsq α * nsq β := by
      have := re_sq_star_mul_le (star α) (star β)
      rwa [star_star, nsq_star, nsq_star] at this
    rw [← ha2, ← hb2, ← mul_pow] at hsq
    exact abs_le.mpr (abs_le_of_sq_le_sq' hsq (by positivity))
  · show re (x.proj * z.proj).trace = _
    rw [kappa_vec hpx hpz, hxw, nsq_add, nsq_real_smul, nsq_real_smul, re_real_smul_mul, ha2, hb2]
    ring
  · show re (y.proj * z.proj).trace = _
    rw [kappa_vec hpy' hpz, hyw, nsq_sub, nsq_real_smul, nsq_real_smul, re_real_smul_mul, ha2, hb2]
    ring

/-- Points of `𝔽P^{m-1}` arbitrarily close to a given point. -/
theorem vec_near (hm : 2 ≤ m) (x : ProjectiveSpace F m) (ε : ℝ) (hε : 0 < ε) :
    ∃ y, y ≠ x ∧ 1 - ε < (vecOverlap F m).κ x y := by
  obtain ⟨a, ha, hx⟩ := unit_rep x
  have hw : Orthonormal' (fun _ : Fin 1 => a) := fun i j => by
    rw [Subsingleton.elim i j]; simp [ha]
  obtain ⟨b, hb, hab'⟩ := exists_orth_unit (show 1 < m by omega) hw
  have hab : ip a b = 0 := hab' 0
  have hba : ip b a = 0 := by rw [← star_ip, hab, star_zero]
  have hcont : Continuous fun r : ℝ => Real.cos r ^ 2 := by fun_prop
  have hev : ∀ᶠ r in 𝓝 (0 : ℝ), 1 - ε < Real.cos r ^ 2 :=
    continuousAt_const.eventually_lt hcont.continuousAt (by simpa using hε)
  obtain ⟨r, hr, hr0, hr1⟩ := ((hev.filter_mono nhdsWithin_le_nhds).and
    (Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num))).exists
  have hunit : ip (Real.cos r • a + Real.sin r • b) (Real.cos r • a + Real.sin r • b) = 1 := by
    simp only [ip_add_left, ip_add_right, ip_real_smul_left, ip_real_smul_right, ha, hb, hab, hba,
      smul_zero, add_zero, zero_add, smul_smul]
    rw [← add_smul, ← pow_two, ← pow_two, Real.cos_sq_add_sin_sq, one_smul]
  have hκ : (vecOverlap F m).κ x (ptOf hunit) = Real.cos r ^ 2 := by
    show re (x.proj * (ptOf hunit).proj).trace = _
    rw [kappa_vec hx rfl, ip_add_right, ip_real_smul_right, ip_real_smul_right, ha, hab, smul_zero,
      add_zero, nsq_real_smul, nsq_one, mul_one]
  refine ⟨ptOf hunit, fun h => ?_, by rw [hκ]; exact hr⟩
  have h1 : Real.cos r ^ 2 = 1 := by rw [← hκ, h, (vecOverlap F m).self]
  have h2 := Real.sin_sq_add_cos_sq r
  have h3 : 0 < Real.sin r := Real.sin_pos_of_pos_of_lt_pi hr0 (by linarith [Real.pi_gt_three])
  nlinarith

end Vectors

/-! ## The Cayley plane -/

section Cayley

open H3 ThreePoint

/-- The two overlaps of §2 on `𝕆P²`. -/
theorem oct_twoOverlaps : octOverlap.TwoOverlaps := by
  intro x y z ht0 ht1
  rw [octOverlap_ang] at ht0 ht1 ⊢
  have hZ := isPoint_pt z
  obtain ⟨g0, hgx, hgy⟩ := two_point_homogeneity (isPoint_pt x) (isPoint_pt y) ht0 ht1
    (cos_angle_sq x y).symm
  set c := Real.cos (angle x y / 2)
  set s := Real.sin (angle x y / 2)
  set Z := g0 (pt z)
  have hZ' := g0.isPoint hZ
  obtain ⟨nA, nB, nC⟩ := hZ'.a_nonneg
  have htr := hZ'.2
  unfold H3.tr at htr
  have ha2 : Real.sqrt Z.a1 ^ 2 = Z.a1 := Real.sq_sqrt nA
  have hb2 : Real.sqrt Z.a2 ^ 2 = Z.a2 := Real.sq_sqrt nB
  have hcomp : ∀ p q : ℝ, p ^ 2 + q ^ 2 = 1 →
      0 ≤ p ^ 2 * Z.a1 + q ^ 2 * Z.a2 + 2 * (p * q) * Octonion.re Z.x3 := by
    intro p q hpq
    have hR := mat12_orth (p := p) (q := q) (r := -q) (s := p) (by linarith) (by linarith) (by ring)
    have := (a1_mem_Icc ((orthAut _ hR).isPoint hZ').1).1
    rw [orthAut_mat12] at this
    simp only at this
    linarith
  refine ⟨Real.sqrt Z.a1, Real.sqrt Z.a2, Octonion.re Z.x3, Real.sqrt_nonneg _,
    Real.sqrt_nonneg _, by rw [ha2, hb2]; linarith, ?_, ?_, ?_⟩
  · have hsq := sq_le_of_unit_nonneg hcomp
    rw [← ha2, ← hb2, ← mul_pow] at hsq
    exact abs_le.mpr (abs_le_of_sq_le_sq' hsq (by positivity))
  · rw [octOverlap_κ, ← g0.map_inner, hgx, inner_rproj, ha2, hb2]; ring
  · rw [octOverlap_κ, ← g0.map_inner, hgy, inner_rproj, ha2, hb2]; ring

/-- Points of `𝕆P²` arbitrarily close to a given point. -/
theorem oct_near (x : ProjectiveSpace Octonion 3) (ε : ℝ) (hε : 0 < ε) :
    ∃ y, y ≠ x ∧ 1 - ε < octOverlap.κ x y := by
  obtain ⟨g, hg⟩ := exists_aut_E11 (isPoint_pt x)
  have hcont : Continuous fun r : ℝ => Real.cos r ^ 2 := by fun_prop
  have hev : ∀ᶠ r in 𝓝 (0 : ℝ), 1 - ε < Real.cos r ^ 2 :=
    continuousAt_const.eventually_lt hcont.continuousAt (by simpa using hε)
  obtain ⟨r, hr, hr0, hr1⟩ := ((hev.filter_mono nhdsWithin_le_nhds).and
    (Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num))).exists
  have hP : IsPoint (g.symm (rproj (Real.cos r) (Real.sin r))) :=
    g.symm.isPoint (isPoint_rproj (Real.cos_sq_add_sin_sq r))
  have hκ : octOverlap.κ x (pointOf hP) = Real.cos r ^ 2 := by
    rw [octOverlap_κ, pt_pointOf, ← g.map_inner, Aut.apply_symm_apply, hg, inner_E11]
    rfl
  refine ⟨pointOf hP, fun h => ?_, by rw [hκ]; exact hr⟩
  have h1 : Real.cos r ^ 2 = 1 := by rw [← hκ, h, octOverlap.self]
  have h2 := Real.sin_sq_add_cos_sq r
  have h3 : 0 < Real.sin r := Real.sin_pos_of_pos_of_lt_pi hr0 (by linarith [Real.pi_gt_three])
  nlinarith

end Cayley

/-! ## The remarks -/

/-- If no maximizer has an atom, then pole–equator mixtures and frame measures are not
maximizers. -/
theorem atomlessMaximizers_of {F : Type*} [AddCommMonoid F] [Mul F] [One F] [Star F] [RealPart F]
    [TopologicalSpace F] {m : ℕ} [MeasurableSingletonClass (ProjectiveSpace F m)] {lam : ℝ}
    (h : ∀ μ : Measure (ProjectiveSpace F m), IsMaximizer lam μ → ∀ x, μ {x} = 0) :
    Statements.AtomlessMaximizers F m lam := by
  have hframe : ∀ μ : Measure (ProjectiveSpace F m), Statements.IsFrameMeasure μ →
      ¬IsMaximizer lam μ := by
    rintro μ ⟨x, -, hx⟩ hμ
    have := hμ.1
    have h0 : μ (Set.range x) = 0 :=
      (measure_null_iff_singleton (Set.countable_range x)).mpr fun y _ => h μ hμ y
    have h1 : μ Set.univ = 0 := by
      have h2 : μ (Set.range x)ᶜ = 0 := hx
      rw [← Set.union_compl_self (Set.range x)]
      exact measure_union_null h0 h2
    rw [measure_univ] at h1
    exact one_ne_zero h1
  refine ⟨h, ?_, hframe, ?_⟩
  · rintro μ ⟨p, hp, -⟩ hμ
    exact hp (h μ hμ p)
  · rintro μ ⟨x, hx, rfl⟩
    refine hframe _ ⟨x, hx, ?_⟩
    rw [ae_finsetSum_measure_iff]
    intro i _
    refine Measure.ae_smul_measure ?_ _
    rw [ae_dirac_eq]
    exact Set.mem_range_self i

theorem vec_belowOne {F : Type u} [NormedDivisionRing F] [NormedAlgebra ℝ F] [StarRing F]
    [ContinuousStar F] [StarModule ℝ F] [ProperSpace F] [RealPart F] [ProjScalar F]
    [ProjScalarNorm F] {m : ℕ} (hm : 2 ≤ m) {lam : ℝ} (h0 : 0 < lam) (h1 : lam < 1) :
    Statements.AtomlessMaximizers F m lam := by
  refine atomlessMaximizers_of fun μ hμ x => ?_
  have := hμ.1
  have : Nonempty (ProjectiveSpace F m) := ⟨x⟩
  exact (vecOverlap F m).atomless_of_maximizer vec_twoOverlaps (vec_near hm) h0 h1 μ
    (fun ν hν => hμ.2 ν hν) x

theorem oct_belowOne {lam : ℝ} (h0 : 0 < lam) (h1 : lam < 1) :
    Statements.AtomlessMaximizers Octonion 3 lam := by
  refine atomlessMaximizers_of fun μ hμ x => ?_
  have := hμ.1
  have : Nonempty (ProjectiveSpace Octonion 3) := ⟨x⟩
  exact octOverlap.atomless_of_maximizer oct_twoOverlaps oct_near h0 h1 μ
    (fun ν hν => hμ.2 ν hν) x

/-- **§5: below exponent one, no pole–equator mixture and no frame measure is a maximizer.** -/
theorem belowOne_thm : Statements.belowOne := fun _ h0 h1 =>
  ⟨fun _ hd => ⟨vec_belowOne (by omega) h0 h1, vec_belowOne (by omega) h0 h1,
    vec_belowOne (by omega) h0 h1⟩, oct_belowOne h0 h1⟩

end ProjectiveAngle
