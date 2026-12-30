import ProjectiveAngle.Vectors.ThreePoint

/-!
# The spectral theorem over `ℝ`, `ℂ`, `ℍ`: the algebraic part

§3 diagonalizes `S = ∫ Π_x dμ(x)`. Over `ℍ` there is no spectral theorem
in Mathlib; we prove it for all three scalars by the variational argument. This file has the
algebra:

* `mulVec` with right scalars, `ip_mulVec`: `⟨u, S w⟩ = ⟨S u, w⟩` for Hermitian `S`;
* `eq_algebraMap_of_star_eq`: a self-adjoint scalar is real;
* Bessel's inequality for an orthonormal family, the residual `x - Σ wₗ⟨wₗ, x⟩`, and the
  dimension count: fewer than `m` orthonormal vectors leave a unit vector orthogonal to all of
  them, and `m` orthonormal vectors are complete;
* `eig_of_max`: a maximizer of `Re⟨u, S u⟩` over unit vectors orthogonal to some eigenvectors is
  an eigenvector (first-order condition).
-/

open Matrix Finset

set_option linter.unusedSectionVars false

namespace ProjectiveAngle

open Scal

variable {F : Type*} [DivisionRing F] [StarRing F] [Algebra ℝ F] [RealPart F] [ProjScalar F]
  {m : ℕ}

local notation "re" => RealPart.re

/-! ## Scalars -/

omit [RealPart F] [ProjScalar F] in
theorem alg_comm (r : ℝ) (a : F) : algebraMap ℝ F r * a = a * algebraMap ℝ F r :=
  Algebra.commutes r a

/-- A self-adjoint scalar is real: `c² = |c|²` and `(c + 1)² = |c + 1|²` give `2c + 1` real. -/
theorem eq_algebraMap_of_star_eq {c : F} (h : star c = c) : c = algebraMap ℝ F (re c) := by
  have h1 : c * c = algebraMap ℝ F (nsq c) := by
    have := mul_star c; rwa [h] at this
  have h2 : (c + 1) * (c + 1) = algebraMap ℝ F (nsq (c + 1)) := by
    have := mul_star (c + 1); rwa [star_add, star_one, h] at this
  have e : (c + 1) * (c + 1) = c * c + 2 * c + 1 := by noncomm_ring
  rw [e, h1] at h2
  have h3 : (2 : F) * c = algebraMap ℝ F (nsq (c + 1) - nsq c - 1) := by
    rw [map_sub, map_sub, ← h2, map_one]; abel
  have h4 : c = algebraMap ℝ F (1 / 2) * (2 * c) := by
    rw [← mul_assoc, ← map_ofNat (algebraMap ℝ F) 2, ← map_mul]; norm_num
  obtain ⟨t, ht⟩ : ∃ t : ℝ, c = algebraMap ℝ F t :=
    ⟨(1 / 2) * (nsq (c + 1) - nsq c - 1), by rw [map_mul, ← h3]; exact h4⟩
  have hre : re c = t := by rw [ht, ProjScalar.re_algebraMap]
  rw [hre]; exact ht

/-! ## Matrices acting on vectors -/

omit [Algebra ℝ F] [RealPart F] [ProjScalar F] in
theorem mulVec_apply (S : Matrix (Fin m) (Fin m) F) (u : Fin m → F) (i : Fin m) :
    (S *ᵥ u) i = ∑ j, S i j * u j := rfl

omit [Algebra ℝ F] [RealPart F] [ProjScalar F] in
/-- `⟨u, S w⟩ = ⟨S u, w⟩` for Hermitian `S`. -/
theorem ip_mulVec {S : Matrix (Fin m) (Fin m) F} (hS : S.IsHermitian) (u w : Fin m → F) :
    ip u (S *ᵥ w) = ip (S *ᵥ u) w := by
  have hs : ∀ i j, star (S i j) = S j i := fun i j => by
    have := congrFun (congrFun hS j) i
    rw [Matrix.conjTranspose_apply] at this; exact this
  simp only [ip, mulVec_apply, Finset.mul_sum, Finset.sum_mul, star_sum, StarMul.star_mul, hs]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  simp only [mul_assoc]

omit [Algebra ℝ F] [RealPart F] [ProjScalar F] in
theorem mulVec_rsmul (S : Matrix (Fin m) (Fin m) F) (u : Fin m → F) (q : F) :
    S *ᵥ rsmul u q = rsmul (S *ᵥ u) q := by
  ext i; simp only [mulVec_apply, rsmul, Finset.sum_mul, mul_assoc]

omit [Algebra ℝ F] [RealPart F] [ProjScalar F] in
theorem mulVec_add' (S : Matrix (Fin m) (Fin m) F) (u w : Fin m → F) :
    S *ᵥ (u + w) = S *ᵥ u + S *ᵥ w := by
  ext i; simp only [mulVec_apply, Pi.add_apply, mul_add, Finset.sum_add_distrib]

omit [Algebra ℝ F] [RealPart F] [ProjScalar F] in
theorem mulVec_sub' (S : Matrix (Fin m) (Fin m) F) (u w : Fin m → F) :
    S *ᵥ (u - w) = S *ᵥ u - S *ᵥ w := by
  ext i; simp only [mulVec_apply, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]

omit [Algebra ℝ F] [RealPart F] [ProjScalar F] in
theorem mulVec_sum' {ι : Type*} (S : Matrix (Fin m) (Fin m) F) (s : Finset ι)
    (u : ι → Fin m → F) : S *ᵥ (∑ k ∈ s, u k) = ∑ k ∈ s, S *ᵥ u k := by
  ext i; simp only [mulVec_apply, Finset.sum_apply, Finset.mul_sum]; rw [Finset.sum_comm]

/-! ## Inner products of sums -/

omit [Algebra ℝ F] [RealPart F] [ProjScalar F] in
theorem ip_sum_right {ι : Type*} (s : Finset ι) (u : Fin m → F) (w : ι → Fin m → F) :
    ip u (∑ k ∈ s, w k) = ∑ k ∈ s, ip u (w k) := by
  simp only [ip, Finset.sum_apply, Finset.mul_sum]; rw [Finset.sum_comm]

omit [Algebra ℝ F] [RealPart F] [ProjScalar F] in
theorem ip_sum_left {ι : Type*} (s : Finset ι) (u : ι → Fin m → F) (w : Fin m → F) :
    ip (∑ k ∈ s, u k) w = ∑ k ∈ s, ip (u k) w := by
  simp only [ip, Finset.sum_apply, star_sum, Finset.sum_mul]; rw [Finset.sum_comm]

/-! ## Orthonormal families -/

/-- An orthonormal family of vectors. -/
def Orthonormal' {n : ℕ} (w : Fin n → Fin m → F) : Prop :=
  ∀ i j, ip (w i) (w j) = if i = j then 1 else 0

/-- The residual `x - Σ wₗ ⟨wₗ, x⟩` of `x` against the family. -/
def resid {n : ℕ} (w : Fin n → Fin m → F) (x : Fin m → F) : Fin m → F :=
  x - ∑ l, rsmul (w l) (ip (w l) x)

theorem ip_resid {n : ℕ} {w : Fin n → Fin m → F} (hw : Orthonormal' w) (x : Fin m → F)
    (i : Fin n) : ip (w i) (resid w x) = 0 := by
  classical
  have hw' : ∀ i j, ip (w i) (w j) = if i = j then 1 else 0 := hw
  rw [resid, ip_sub_right, ip_sum_right]
  simp only [ip_rsmul_right, hw', ite_mul, one_mul, zero_mul]
  rw [Finset.sum_ite_eq]; simp

/-- `|x|² = |resid|² + Σ |⟨wₗ, x⟩|²` (Bessel). -/
theorem nrm_resid {n : ℕ} {w : Fin n → Fin m → F} (hw : Orthonormal' w) (x : Fin m → F) :
    nrm x = nrm (resid w x) + ∑ l, nsq (ip (w l) x) := by
  classical
  have hw' : ∀ i j, ip (w i) (w j) = if i = j then 1 else 0 := hw
  have hx : x = resid w x + ∑ l, rsmul (w l) (ip (w l) x) := by rw [resid]; abel
  have hcross : ip (resid w x) (∑ l, rsmul (w l) (ip (w l) x)) = 0 := by
    rw [ip_sum_right]
    refine Finset.sum_eq_zero fun l _ => ?_
    rw [ip_rsmul_right, ← star_ip, ip_resid hw, star_zero, zero_mul]
  have hsum : nrm (∑ l, rsmul (w l) (ip (w l) x)) = ∑ l, nsq (ip (w l) x) := by
    rw [nrm, ip_sum_left]
    simp_rw [ip_sum_right, ip_rsmul_left, ip_rsmul_right, hw']
    simp only [mul_ite, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
      ite_true]
    rw [re_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [nsq, ProjScalar.re_mul_comm]
    simp only [one_mul]
  conv_lhs => rw [hx]
  rw [nrm_add, hcross, re_zero, hsum]; ring

theorem bessel_fam {n : ℕ} {w : Fin n → Fin m → F} (hw : Orthonormal' w) (x : Fin m → F) :
    ∑ l, nsq (ip (w l) x) ≤ nrm x := by
  rw [nrm_resid hw x]; linarith [nrm_nonneg (resid w x)]

/-- The standard basis vector `e_j`. -/
def ebas (j : Fin m) : Fin m → F := fun i => if i = j then 1 else 0

theorem ip_ebas (w : Fin m → F) (j : Fin m) : ip w (ebas j) = star (w j) := by
  classical
  simp [ip, ebas]

theorem nrm_ebas (j : Fin m) : nrm (ebas (F := F) j) = 1 := by
  classical
  rw [nrm_eq]
  simp only [ebas]
  rw [Finset.sum_eq_single j (fun b _ hb => by rw [ite_eq_right hb, nsq, zero_mul, re_zero])
    (by simp)]
  rw [ite_eq_left rfl, nsq, star_one, one_mul, ← map_one (algebraMap ℝ F), ProjScalar.re_algebraMap]

/-- `Σⱼ |⟨w, eⱼ⟩|² = |w|²`. -/
theorem sum_nsq_ebas (w : Fin m → F) : ∑ j, nsq (ip w (ebas j)) = nrm w := by
  rw [nrm_eq]; simp only [ip_ebas, nsq_star]

/-- Normalizing a nonzero vector. -/
theorem exists_unit_of_ne {x : Fin m → F} (hx : x ≠ 0) :
    ∃ r : ℝ, 0 < r ∧ ip (rsmul x (algebraMap ℝ F r)) (rsmul x (algebraMap ℝ F r)) = 1 := by
  have hpos : 0 < nrm x := by
    rcases (nrm_nonneg x).lt_or_eq with h | h
    · exact h
    exfalso; apply hx
    ext i
    have : nsq (x i) = 0 := by
      rw [nrm_eq] at h
      exact (Finset.sum_eq_zero_iff_of_nonneg fun j _ => nsq_nonneg (x j)).mp h.symm i
        (Finset.mem_univ _)
    exact nsq_eq_zero this
  refine ⟨1 / Real.sqrt (nrm x), by positivity, ?_⟩
  rw [ip_rsmul_left, ip_rsmul_right, ip_self_eq, ProjScalar.star_algebraMap, ← map_mul, ← map_mul,
    ← map_one (algebraMap ℝ F)]
  congr 1
  have hs := Real.sq_sqrt hpos.le
  have hs0 : 0 < Real.sqrt (nrm x) := Real.sqrt_pos.mpr hpos
  field_simp
  linarith

theorem nrm_zero' : nrm (0 : Fin m → F) = 0 := by
  rw [nrm_eq]; simp [nsq, re_zero]

theorem nrm_of_unit {u : Fin m → F} (hu : ip u u = 1) : nrm u = 1 := by
  rw [nrm, hu, ← map_one (algebraMap ℝ F), ProjScalar.re_algebraMap]

theorem nrm_fam {n : ℕ} {w : Fin n → Fin m → F} (hw : Orthonormal' w) (l : Fin n) :
    nrm (w l) = 1 := nrm_of_unit (by rw [hw l l, ite_eq_left rfl])

omit [Algebra ℝ F] [RealPart F] [ProjScalar F] in
/-- A vector orthogonal to the family sees the residual as the vector itself. -/
theorem ip_resid_of_orth {n : ℕ} {w : Fin n → Fin m → F} {u : Fin m → F}
    (hu : ∀ l, ip (w l) u = 0) (x : Fin m → F) : ip u (resid w x) = ip u x := by
  rw [resid, ip_sub_right, ip_sum_right]
  simp only [ip_rsmul_right]
  rw [Finset.sum_eq_zero fun l _ => by rw [← star_ip, hu l, star_zero, zero_mul], sub_zero]

/-- **Fewer than `m` orthonormal vectors leave a unit vector orthogonal to all of them.** If every
basis vector had zero residual, `m = Σⱼ |eⱼ|² = Σₗ |wₗ|² = n`. -/
theorem exists_orth_unit {n : ℕ} (hn : n < m) {w : Fin n → Fin m → F} (hw : Orthonormal' w) :
    ∃ u : Fin m → F, ip u u = 1 ∧ ∀ i, ip (w i) u = 0 := by
  by_contra hcon
  push Not at hcon
  have hres : ∀ j, resid w (ebas j) = 0 := by
    intro j
    by_contra hne
    obtain ⟨r, _, hu⟩ := exists_unit_of_ne hne
    obtain ⟨i, hi⟩ := hcon _ hu
    apply hi
    rw [ip_rsmul_right, ip_resid hw, zero_mul]
  have h1 : ∀ j, nrm (ebas (F := F) j) = ∑ l, nsq (ip (w l) (ebas j)) := fun j => by
    rw [nrm_resid hw (ebas j), hres j, nrm_zero', zero_add]
  have : (m : ℝ) = n := by
    calc (m : ℝ) = ∑ j : Fin m, nrm (ebas (F := F) j) := by simp [nrm_ebas]
      _ = ∑ j, ∑ l, nsq (ip (w l) (ebas j)) := Finset.sum_congr rfl fun j _ => h1 j
      _ = ∑ l, ∑ j, nsq (ip (w l) (ebas j)) := Finset.sum_comm
      _ = ∑ l, nrm (w l) := Finset.sum_congr rfl fun l _ => sum_nsq_ebas (w l)
      _ = n := by simp [nrm_fam hw]
  have : m = n := by exact_mod_cast this
  omega

/-- **`m` orthonormal vectors are complete**: otherwise a normalized residual would give
`m + 1 = Σₗ |wₗ|² + |ŵ|² ≤ Σⱼ |eⱼ|² = m`. -/
theorem resid_eq_zero {w : Fin m → Fin m → F} (hw : Orthonormal' w) (x : Fin m → F) :
    resid w x = 0 := by
  by_contra hne
  obtain ⟨r, hr, hu⟩ := exists_unit_of_ne hne
  set u := rsmul (resid w x) (algebraMap ℝ F r)
  have huw : ∀ l, ip (w l) u = 0 := fun l => by
    rw [ip_rsmul_right, ip_resid hw, zero_mul]
  have hj : ∀ j, ∑ l, nsq (ip (w l) (ebas j)) + nsq (ip u (ebas j)) ≤ 1 := by
    intro j
    have h1 := nrm_resid hw (ebas (F := F) j)
    have h2 := nsq_ip_le (v := resid w (ebas j)) hu
    rw [ip_resid_of_orth huw] at h2
    rw [nrm_ebas] at h1
    linarith
  have hsum := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) => hj j
  rw [Finset.sum_add_distrib, Finset.sum_comm] at hsum
  simp only [sum_nsq_ebas, nrm_fam hw, nrm_of_unit hu, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, mul_one] at hsum
  linarith

/-- Parseval: `|x|² = Σₗ |⟨wₗ, x⟩|²` and `x = Σₗ wₗ⟨wₗ, x⟩` for a complete orthonormal family. -/
theorem parseval {w : Fin m → Fin m → F} (hw : Orthonormal' w) (x : Fin m → F) :
    nrm x = ∑ l, nsq (ip (w l) x) := by
  rw [nrm_resid hw x, resid_eq_zero hw x, nrm_zero', zero_add]

theorem expand {w : Fin m → Fin m → F} (hw : Orthonormal' w) (x : Fin m → F) :
    x = ∑ l, rsmul (w l) (ip (w l) x) := by
  have := resid_eq_zero hw x
  rw [resid, sub_eq_zero] at this
  exact this

/-! ## The first-order condition -/

omit [StarRing F] [RealPart F] [ProjScalar F] in
theorem mulVec_real_smul (S : Matrix (Fin m) (Fin m) F) (r : ℝ) (u : Fin m → F) :
    S *ᵥ (r • u) = r • (S *ᵥ u) := by
  ext i
  simp only [mulVec_apply, Pi.smul_apply, Finset.smul_sum, mul_smul_comm]

/-- The quadratic form on `αx + βy`. -/
theorem quad_form {S : Matrix (Fin m) (Fin m) F} (hS : S.IsHermitian) (x y : Fin m → F)
    (α β : ℝ) :
    re (ip (α • x + β • y) (S *ᵥ (α • x + β • y))) =
      α ^ 2 * re (ip x (S *ᵥ x)) + 2 * α * β * re (ip y (S *ᵥ x)) +
        β ^ 2 * re (ip y (S *ᵥ y)) := by
  have hxy : re (ip x (S *ᵥ y)) = re (ip y (S *ᵥ x)) := by
    rw [ip_mulVec hS, ← star_ip, ProjScalar.re_star]
  simp only [mulVec_add', mulVec_real_smul, ip_add_left, ip_add_right, ip_real_smul_left,
    ip_real_smul_right, ProjScalar.re_add, ProjScalar.re_smul]
  rw [hxy]; ring

/-- **A maximizer is an eigenvector.** If a unit vector `u₀`, orthogonal to eigenvectors `wᵢ`,
maximizes `Re⟨u, S u⟩` among such unit vectors, then `S u₀ = u₀ c` with `c = ⟨u₀, S u₀⟩` real:
otherwise the residual `r = S u₀ - u₀ c` gives `u₀ + εr̂` with a larger value. -/
theorem eig_of_max {S : Matrix (Fin m) (Fin m) F} (hS : S.IsHermitian) {n : ℕ}
    {w : Fin n → Fin m → F} (heig : ∀ i, ∃ l : ℝ, S *ᵥ w i = rsmul (w i) (algebraMap ℝ F l))
    {u₀ : Fin m → F} (hu₀ : ip u₀ u₀ = 1) (horth : ∀ i, ip (w i) u₀ = 0)
    (hmax : ∀ u, ip u u = 1 → (∀ i, ip (w i) u = 0) →
      re (ip u (S *ᵥ u)) ≤ re (ip u₀ (S *ᵥ u₀))) :
    S *ᵥ u₀ = rsmul u₀ (algebraMap ℝ F (re (ip u₀ (S *ᵥ u₀)))) := by
  set c := ip u₀ (S *ᵥ u₀) with hc
  set r := S *ᵥ u₀ - rsmul u₀ c with hr
  have hu₀r : ip u₀ r = 0 := by rw [hr, ip_sub_right, ip_rsmul_right, hu₀, one_mul, sub_self]
  have hwr : ∀ i, ip (w i) r = 0 := by
    intro i
    obtain ⟨l, hl⟩ := heig i
    rw [hr, ip_sub_right, ip_rsmul_right, horth i, zero_mul, sub_zero, ip_mulVec hS, hl,
      ip_rsmul_left, horth i, mul_zero]
  have hcstar : star c = c := by rw [hc, star_ip, ← ip_mulVec hS]
  have hreal := eq_algebraMap_of_star_eq hcstar
  suffices h0 : r = 0 by
    rw [hr, sub_eq_zero] at h0
    rw [h0, ← hreal]
  by_contra hne
  obtain ⟨ρ, hρ, hŵ⟩ := exists_unit_of_ne hne
  set ŵ := rsmul r (algebraMap ℝ F ρ) with hŵdef
  have hwŵ : ∀ i, ip (w i) ŵ = 0 := fun i => by rw [hŵdef, ip_rsmul_right, hwr i, zero_mul]
  have hu₀ŵ : ip u₀ ŵ = 0 := by rw [hŵdef, ip_rsmul_right, hu₀r, zero_mul]
  have hŵu₀ : ip ŵ u₀ = 0 := by rw [← star_ip, hu₀ŵ, star_zero]
  -- `Re⟨ŵ, S u₀⟩ = ρ |r|² > 0`
  have hN : 0 < nrm r := by
    rcases (nrm_nonneg r).lt_or_eq with h | h
    · exact h
    exfalso; apply hne; ext i
    have : nsq (r i) = 0 := by
      rw [nrm_eq] at h
      exact (Finset.sum_eq_zero_iff_of_nonneg fun j _ => nsq_nonneg (r j)).mp h.symm i
        (Finset.mem_univ _)
    exact nsq_eq_zero this
  have hcross : re (ip ŵ (S *ᵥ u₀)) = ρ * nrm r := by
    have e : S *ᵥ u₀ = r + rsmul u₀ c := by rw [hr]; abel
    rw [e, ip_add_right, ip_rsmul_right, hŵu₀, zero_mul, add_zero, hŵdef, ip_rsmul_left,
      ProjScalar.star_algebraMap, ip_self_eq, ← map_mul, ProjScalar.re_algebraMap]
  set A := re (ip ŵ (S *ᵥ ŵ)) - re c with hA
  set ε := ρ * nrm r / (|A| + 1) with hε
  have hε0 : 0 < ε := by positivity
  -- the perturbed unit vector
  set k := 1 / Real.sqrt (1 + ε ^ 2) with hk
  have hk2 : k ^ 2 * (1 + ε ^ 2) = 1 := by
    rw [hk, div_pow, Real.sq_sqrt (by positivity)]; field_simp
  set u := k • u₀ + (k * ε) • ŵ with hu
  have huu : ip u u = 1 := by
    rw [hu]
    simp only [ip_add_left, ip_add_right, ip_real_smul_left, ip_real_smul_right, hu₀, hŵ,
      hu₀ŵ, hŵu₀, smul_zero, add_zero, zero_add]
    rw [smul_smul, smul_smul, Algebra.smul_def, Algebra.smul_def, mul_one, mul_one, ← map_add,
      ← map_one (algebraMap ℝ F)]
    congr 1; linear_combination hk2
  have huw : ∀ i, ip (w i) u = 0 := fun i => by
    rw [hu, ip_add_right, ip_real_smul_right, ip_real_smul_right, horth i, hwŵ i]; simp
  have hval := hmax u huu huw
  rw [hu, quad_form hS, hcross] at hval
  -- `k²(Re c + 2ε ρ|r|² + ε² Re⟨ŵ,Sŵ⟩) ≤ Re c` is false for this `ε`
  have hk0 : 0 < k := by positivity
  have hmain : 0 < 2 * ε * (ρ * nrm r) + ε ^ 2 * A := by
    have hA' : -|A| ≤ A := neg_abs_le A
    have h1 : ε * (|A| + 1) = ρ * nrm r := by rw [hε]; field_simp
    nlinarith [abs_nonneg A]
  have : re c < k ^ 2 * re c + 2 * k * (k * ε) * (ρ * nrm r) + (k * ε) ^ 2 *
      re (ip ŵ (S *ᵥ ŵ)) := by
    have e : k ^ 2 * re c + 2 * k * (k * ε) * (ρ * nrm r) + (k * ε) ^ 2 * re (ip ŵ (S *ᵥ ŵ)) =
        re c + k ^ 2 * (2 * ε * (ρ * nrm r) + ε ^ 2 * A) := by
      rw [hA]; linear_combination (re c) * hk2
    rw [e]; have := mul_pos (pow_pos hk0 2) hmain; linarith
  linarith

end ProjectiveAngle
