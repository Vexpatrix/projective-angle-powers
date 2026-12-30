import ProjectiveAngle.Vectors.TwoPlane
import ProjectiveAngle.ThreePoint.Cayley

/-!
# Lemma 1 for `𝔽 = ℝ, ℂ, ℍ`

§2: Take `x, y` at angle `0 < t < π/2`. Put `c = cos(t/2)` and `s = sin(t/2)`. In their real
two-plane write `x = c e₊ + s e₋` and `y = c e₊ - s e₋` for orthogonal unit directions `e₊, e₋`.
Write `a² = tr(Π_{e₊}Π_z)`, `b² = tr(Π_{e₋}Π_z)`. The two squared overlaps with `z` are
`c²a² + s²b² ± 2cs h`, where `a² + b² ≤ 1` and `|h| ≤ ab`.

Unit representatives are aligned so that `⟨x, y⟩ = cos t ≥ 0`; then `e₊ = (x + y)/(2c)`,
`e₋ = (x - y)/(2s)`. With `α = ⟨e₊, z⟩`, `β = ⟨e₋, z⟩`: `a = |α|`, `b = |β|`, `h = Re(α β̄)`;
`a² + b² ≤ 1` is Bessel's inequality and `|h| ≤ ab` is `|Re(α β̄)| ≤ |α||β|`.
-/

open Matrix

namespace ProjectiveAngle

open Scal ThreePoint

variable {F : Type*} [DivisionRing F] [StarRing F] [Algebra ℝ F] [RealPart F] [ProjScalar F]
  {m : ℕ}

local notation "re" => RealPart.re

theorem nsq_add (a b : F) : nsq (a + b) = nsq a + nsq b + 2 * re (a * star b) := by
  unfold nsq
  have : re (b * star a) = re (a * star b) := by
    rw [← ProjScalar.re_star, StarMul.star_mul, star_star]
  simp only [star_add, mul_add, add_mul, ProjScalar.re_add]; linarith

theorem nsq_sub (a b : F) : nsq (a - b) = nsq a + nsq b - 2 * re (a * star b) := by
  have h := nsq_add a (-b)
  have e1 : nsq (-b) = nsq b := by unfold nsq; rw [star_neg, neg_mul_neg]
  have e2 : re (a * star (-b)) = -re (a * star b) := by rw [star_neg, mul_neg, re_neg]
  rw [← sub_eq_add_neg] at h; rw [h, e1, e2]; ring

theorem nsq_real_smul (r : ℝ) (a : F) : nsq (r • a) = r ^ 2 * nsq a := by
  unfold nsq
  rw [star_real_smul, smul_mul_assoc, mul_smul_comm, smul_smul, ProjScalar.re_smul]; ring

theorem re_real_smul_mul (r r' : ℝ) (a b : F) :
    re (r • a * star (r' • b)) = r * r' * re (a * star b) := by
  rw [star_real_smul, smul_mul_assoc, mul_smul_comm, smul_smul, ProjScalar.re_smul]

theorem ip_real_smul_left (r : ℝ) (a b : Fin m → F) : ip (r • a) b = r • ip a b := by
  simp only [ip, Pi.smul_apply, star_real_smul, smul_mul_assoc, Finset.smul_sum]

omit [RealPart F] [ProjScalar F] in
theorem ip_real_smul_right (r : ℝ) (a b : Fin m → F) : ip a (r • b) = r • ip a b := by
  simp only [ip, Pi.smul_apply, mul_smul_comm, Finset.smul_sum]

/-- `cos θ(p, q) = |⟨a, b⟩|` for unit representatives. -/
theorem cos_angle_vec {p q : ProjectiveSpace F m} {a b : Fin m → F} (ha : ip a a = 1)
    (hb : ip b b = 1) (hpa : p.proj = vproj a) (hqb : q.proj = vproj b) :
    Real.cos (angle p q) = Real.sqrt (nsq (ip a b)) := by
  have hle : nsq (ip a b) ≤ 1 := by
    have := nsq_ip_le (v := b) ha
    rwa [nrm, hb, ← map_one (algebraMap ℝ F), ProjScalar.re_algebraMap] at this
  have hs1 : Real.sqrt (nsq (ip a b)) ≤ 1 := Real.sqrt_le_one.mpr hle
  rw [angle, hpa, hqb, re_trace_vproj_mul,
    Real.cos_arccos (le_trans (by norm_num) (Real.sqrt_nonneg _)) hs1]

omit [StarRing F] [RealPart F] [ProjScalar F] in
theorem algebraMap_mul_comm (r : ℝ) (a : F) : algebraMap ℝ F r * a = a * algebraMap ℝ F r :=
  Algebra.commutes r a

omit [StarRing F] [RealPart F] [ProjScalar F] in
theorem smul_alg (r x : ℝ) : r • algebraMap ℝ F x = algebraMap ℝ F (r * x) := by
  rw [Algebra.smul_def, ← map_mul]

/-- **The real two-plane of two points** at angle `0 < t < π/2` (§2): aligned unit
representatives `u = c e₊ + s e₋` of `x` and `v = c e₊ - s e₋` of `y` (`c = cos(t/2)`,
`s = sin(t/2)`), orthonormal `e₊, e₋`, and `Π_{e₋}` is the statement's `eMinus x y`. -/
theorem two_plane_vec (x y : ProjectiveSpace F m) (ht0 : 0 < angle x y)
    (ht1 : angle x y < Real.pi / 2) :
    ∃ u v e f : Fin m → F, ip u u = 1 ∧ ip v v = 1 ∧ x.proj = vproj u ∧ y.proj = vproj v ∧
      ip e e = 1 ∧ ip f f = 1 ∧ ip e f = 0 ∧
      u = Real.cos (angle x y / 2) • e + Real.sin (angle x y / 2) • f ∧
      v = Real.cos (angle x y / 2) • e - Real.sin (angle x y / 2) • f ∧ eMinus x y = vproj f := by
  set t := angle x y
  obtain ⟨u, hu, hux⟩ := exists_unit_vproj x.2.1 x.2.2.1 x.2.2.2
  obtain ⟨v0, hv0, hvy⟩ := exists_unit_vproj y.2.1 y.2.2.1 y.2.2.2
  have hpx : x.proj = vproj u := hux.symm
  have hpy : y.proj = vproj v0 := hvy.symm
  obtain ⟨hs0, hsc, hcs, -, -⟩ := half_angle_facts ht0 ht1
  set c := Real.cos (t / 2)
  set s := Real.sin (t / 2)
  have hc0 : 0 < c := hs0.trans hsc
  have hκ : Real.cos t = c ^ 2 - s ^ 2 := by
    have := Real.cos_two_mul (t / 2)
    rw [show 2 * (t / 2) = t by ring] at this
    rw [this]; simp only [c, s]; linarith
  set q := ip u v0
  have hcos : Real.cos t = Real.sqrt (nsq q) := cos_angle_vec hu hv0 hpx hpy
  set κ := Real.cos t
  have hκpos : 0 < κ := Real.cos_pos_of_mem_Ioo ⟨by linarith, ht1⟩
  have hnq : nsq q = κ ^ 2 := by rw [hcos, Real.sq_sqrt (nsq_nonneg _)]
  -- align the representative of `y` so that `⟨x, y⟩ = cos t`
  set ω := star q * algebraMap ℝ F (1 / κ)
  have hωs : star ω * ω = 1 := by
    have hst : star ω = algebraMap ℝ F (1 / κ) * q := by
      simp only [ω, StarMul.star_mul, star_star, ProjScalar.star_algebraMap]
    rw [hst, show algebraMap ℝ F (1 / κ) * q * (star q * algebraMap ℝ F (1 / κ)) =
        algebraMap ℝ F (1 / κ) * (q * star q) * algebraMap ℝ F (1 / κ) by simp only [mul_assoc],
      mul_star, ← map_mul, ← map_mul, hnq, ← map_one (algebraMap ℝ F)]
    congr 1; field_simp
  set v := rsmul v0 ω
  have hvv : ip v v = 1 := by
    simp only [v, ip_rsmul_left, ip_rsmul_right, hv0, mul_one, hωs]
  have hvproj : vproj v = vproj v0 := by
    ext i j
    simp only [vproj, rsmul, v, Matrix.of_apply, StarMul.star_mul]
    rw [show v0 i * ω * (star ω * star (v0 j)) = v0 i * (ω * star ω) * star (v0 j) by
      simp only [mul_assoc]]
    have : ω * star ω = 1 := by rw [mul_star, ← star_mul_self' ω, hωs]
    rw [this, mul_one]
  have huv : ip u v = algebraMap ℝ F κ := by
    simp only [v, ip_rsmul_right, ω]
    rw [← mul_assoc, mul_star, ← map_mul, hnq]; congr 1; field_simp
  have hvu : ip v u = algebraMap ℝ F κ := by
    rw [← star_ip, huv, ProjScalar.star_algebraMap]
  have hpy' : y.proj = vproj v := by rw [hpy, hvproj]
  -- the orthonormal directions `e₊, e₋`
  set e := (1 / (2 * c)) • (u + v)
  set f := (1 / (2 * s)) • (u - v)
  have hone : (1 : F) = algebraMap ℝ F 1 := (map_one _).symm
  have h2c : κ + 1 = 2 * c ^ 2 := by rw [hκ]; linarith
  have h2s : 1 - κ = 2 * s ^ 2 := by rw [hκ]; linarith
  have he : ip e e = 1 := by
    simp only [e, ip_real_smul_left, ip_real_smul_right, ip_add_left, ip_add_right, hu, hvv, huv,
      hvu]
    rw [hone, ← map_add, ← map_add, smul_alg, smul_alg, ← map_add, smul_alg]
    congr 1; field_simp; linarith
  have hf : ip f f = 1 := by
    simp only [f, ip_real_smul_left, ip_real_smul_right, ip_sub_left, ip_sub_right, hu, hvv, huv,
      hvu]
    rw [hone, ← map_sub, ← map_sub, smul_alg, smul_alg, ← map_sub, smul_alg]
    congr 1; field_simp; linarith
  have hef : ip e f = 0 := by
    simp only [e, f, ip_real_smul_left, ip_real_smul_right, ip_add_left, ip_sub_right, hu, hvv,
      huv, hvu]
    rw [add_comm (algebraMap ℝ F κ), sub_self, smul_zero]
  have hue : u = c • e + s • f := by
    simp only [e, f, smul_smul]
    rw [show c * (1 / (2 * c)) = 1 / 2 by field_simp, show s * (1 / (2 * s)) = 1 / 2 by field_simp]
    module
  have hve : v = c • e - s • f := by
    simp only [e, f, smul_smul]
    rw [show c * (1 / (2 * c)) = 1 / 2 by field_simp, show s * (1 / (2 * s)) = 1 / 2 by field_simp]
    module
  -- `Π_{e₋}` is the statement's `eMinus`
  have hEM : eMinus x y = vproj f := by
    have hκ' : Real.cos (angle x y) = c ^ 2 - s ^ 2 := hκ
    unfold eMinus
    rw [hpx, hpy', hue, hve, hκ']
    exact eMinus_two_plane hcs (by rw [← hκ]; exact hκpos.ne') hs0.ne' he hf hef
  exact ⟨u, v, e, f, hu, hvv, hpx, hpy', he, hf, hef, hue, hve, hEM⟩

/-- **Lemma 1 for `𝔽 = ℝ, ℂ, ℍ`.** -/
theorem threePoint_vec (m : ℕ) : Statements.ThreePointEstimates F m := by
  intro x y z ht0 ht1
  set t := angle x y
  obtain ⟨u, v, e, f, hu, hvv, hpx, hpy', he, hf, hef, hue, hve, hEM⟩ := two_plane_vec x y ht0 ht1
  obtain ⟨w, hw, hwz⟩ := exists_unit_vproj z.2.1 z.2.2.1 z.2.2.2
  have hpz : z.proj = vproj w := hwz.symm
  obtain ⟨hs0, hsc, hcs, -, -⟩ := half_angle_facts ht0 ht1
  set c := Real.cos (t / 2)
  set s := Real.sin (t / 2)
  set α := ip e w
  set β := ip f w
  have hb2 : RealPart.re (eMinus x y * z.proj).trace = nsq β := by
    rw [hEM, hpz, re_trace_vproj_mul]
  have hxw : ip u w = c • α + s • β := by
    rw [hue, ip_add_left, ip_real_smul_left c e w, ip_real_smul_left s f w]
  have hyw : ip v w = c • α - s • β := by
    rw [hve, ip_sub_left, ip_real_smul_left c e w, ip_real_smul_left s f w]
  set h := re (α * star β)
  have hxo : nsq (ip u w) = c ^ 2 * nsq α + s ^ 2 * nsq β + 2 * c * s * h := by
    rw [hxw, nsq_add, nsq_real_smul, nsq_real_smul, re_real_smul_mul]; ring
  have hyo : nsq (ip v w) = c ^ 2 * nsq α + s ^ 2 * nsq β - 2 * c * s * h := by
    rw [hyw, nsq_sub, nsq_real_smul, nsq_real_smul, re_real_smul_mul]; ring
  -- `a² + b² ≤ 1` and `|h| ≤ ab`
  set a := Real.sqrt (nsq α)
  set b := Real.sqrt (nsq β)
  have ha2 : a ^ 2 = nsq α := Real.sq_sqrt (nsq_nonneg _)
  have hb2' : b ^ 2 = nsq β := Real.sq_sqrt (nsq_nonneg _)
  have hab : a ^ 2 + b ^ 2 ≤ 1 := by
    rw [ha2, hb2']
    have := bessel he hf hef (w := w)
    rwa [nrm, hw, ← map_one (algebraMap ℝ F), ProjScalar.re_algebraMap] at this
  have hh : |h| ≤ a * b := by
    have hsq : h ^ 2 ≤ nsq α * nsq β := by
      have := re_sq_star_mul_le (star α) (star β)
      rwa [star_star, nsq_star, nsq_star] at this
    rw [← ha2, ← hb2', ← mul_pow] at hsq
    exact abs_le_of_sq_le_sq' hsq (by positivity) |> fun h' => abs_le.mpr h'
  -- the values of `g`
  have hgx : g (angle x z) = Real.sqrt (c ^ 2 * a ^ 2 + s ^ 2 * b ^ 2 + 2 * c * s * h) -
      (c ^ 2 * a ^ 2 + s ^ 2 * b ^ 2 + 2 * c * s * h) := by
    rw [ha2, hb2', ← hxo]
    exact g_eq_of_cos (nsq_nonneg _) (cos_angle_vec hu hw hpx hpz)
  have hgy : g (angle y z) = Real.sqrt (c ^ 2 * a ^ 2 + s ^ 2 * b ^ 2 - 2 * c * s * h) -
      (c ^ 2 * a ^ 2 + s ^ 2 * b ^ 2 - 2 * c * s * h) := by
    rw [ha2, hb2', ← hyo]
    exact g_eq_of_cos (nsq_nonneg _) (cos_angle_vec hvv hw hpy' hpz)
  rw [hb2, ← hb2', Real.sqrt_sq (Real.sqrt_nonneg _), hgx, hgy]
  exact three_point_real ht0 ht1 (Real.sqrt_nonneg _) (Real.sqrt_nonneg _) hab hh

end ProjectiveAngle
