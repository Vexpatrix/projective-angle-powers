import ProjectiveAngle.Defs

/-!
# The octonion algebra

Algebraic structure of `Octonion` (the Cayley–Dickson double of `ℍ[ℝ]`): a non-associative
ring with an involution, real scalars, the real part, and the alternative laws. Identities are
proved by expanding into the eight real coordinates.
-/

open Quaternion

namespace ProjectiveAngle

namespace Octonion

@[simp] theorem zero_fst : (0 : Octonion).fst = 0 := rfl
@[simp] theorem zero_snd : (0 : Octonion).snd = 0 := rfl
@[simp] theorem one_fst : (1 : Octonion).fst = 1 := rfl
@[simp] theorem one_snd : (1 : Octonion).snd = 0 := rfl
@[simp] theorem add_fst (x y : Octonion) : (x + y).fst = x.fst + y.fst := rfl
@[simp] theorem add_snd (x y : Octonion) : (x + y).snd = x.snd + y.snd := rfl
@[simp] theorem neg_fst (x : Octonion) : (-x).fst = -x.fst := rfl
@[simp] theorem neg_snd (x : Octonion) : (-x).snd = -x.snd := rfl
@[simp] theorem sub_fst (x y : Octonion) : (x - y).fst = x.fst - y.fst := rfl
@[simp] theorem sub_snd (x y : Octonion) : (x - y).snd = x.snd - y.snd := rfl
@[simp] theorem mul_fst (x y : Octonion) :
    (x * y).fst = x.fst * y.fst - star y.snd * x.snd := rfl
@[simp] theorem mul_snd (x y : Octonion) :
    (x * y).snd = y.snd * x.fst + x.snd * star y.fst := rfl
@[simp] theorem star_fst (x : Octonion) : (star x).fst = star x.fst := rfl
@[simp] theorem star_snd (x : Octonion) : (star x).snd = -x.snd := rfl
@[simp] theorem smul_fst (r : ℝ) (x : Octonion) : (r • x).fst = r • x.fst := rfl
@[simp] theorem smul_snd (r : ℝ) (x : Octonion) : (r • x).snd = r • x.snd := rfl
@[simp] theorem nsmul_fst (k : ℕ) (x : Octonion) : (k • x).fst = k • x.fst := rfl
@[simp] theorem nsmul_snd (k : ℕ) (x : Octonion) : (k • x).snd = k • x.snd := rfl
@[simp] theorem zsmul_fst (k : ℤ) (x : Octonion) : (k • x).fst = k • x.fst := rfl
@[simp] theorem zsmul_snd (k : ℤ) (x : Octonion) : (k • x).snd = k • x.snd := rfl

/-- Equality of octonions by their eight real coordinates. -/
theorem ext_coords {x y : Octonion}
    (h1 : x.fst.re = y.fst.re) (h2 : x.fst.imI = y.fst.imI) (h3 : x.fst.imJ = y.fst.imJ)
    (h4 : x.fst.imK = y.fst.imK) (h5 : x.snd.re = y.snd.re) (h6 : x.snd.imI = y.snd.imI)
    (h7 : x.snd.imJ = y.snd.imJ) (h8 : x.snd.imK = y.snd.imK) : x = y :=
  Octonion.ext (QuaternionAlgebra.ext h1 h2 h3 h4) (QuaternionAlgebra.ext h5 h6 h7 h8)

instance : Module ℝ Octonion :=
  toProd_injective.module ℝ ⟨⟨toProd, rfl⟩, fun _ _ => rfl⟩ fun _ _ => rfl

/-- The non-associative ring structure. -/
noncomputable instance : NonAssocRing Octonion where
  left_distrib x y z := by ext <;> simp <;> noncomm_ring
  right_distrib x y z := by ext <;> simp <;> noncomm_ring
  zero_mul x := by ext <;> simp
  mul_zero x := by ext <;> simp
  one_mul x := by ext <;> simp
  mul_one x := by ext <;> simp
  natCast k := ⟨k, 0⟩
  natCast_zero := by
    show (⟨((0 : ℕ) : ℍ[ℝ]), 0⟩ : Octonion) = ⟨0, 0⟩
    simp
  natCast_succ k := by
    show (⟨((k + 1 : ℕ) : ℍ[ℝ]), 0⟩ : Octonion) = ⟨(k : ℍ[ℝ]) + 1, 0 + 0⟩
    simp
  intCast k := ⟨k, 0⟩
  intCast_ofNat k := by
    show (⟨(((k : ℤ)) : ℍ[ℝ]), 0⟩ : Octonion) = ⟨(k : ℍ[ℝ]), 0⟩
    simp
  intCast_negSucc k := by
    show (⟨((Int.negSucc k : ℤ) : ℍ[ℝ]), 0⟩ : Octonion) = ⟨-((k + 1 : ℕ) : ℍ[ℝ]), -0⟩
    simp [Int.cast_negSucc]

/-- Expand octonion expressions into the real coordinates of the quaternion pairs. -/
macro "octo_simp" : tactic => `(tactic| simp only [Octonion.mul_fst, Octonion.mul_snd,
  Octonion.add_fst, Octonion.add_snd, Octonion.sub_fst, Octonion.sub_snd, Octonion.neg_fst,
  Octonion.neg_snd, Octonion.star_fst, Octonion.star_snd, Octonion.smul_fst, Octonion.smul_snd,
  Octonion.zero_fst, Octonion.zero_snd, Octonion.one_fst, Octonion.one_snd,
  Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul,
  Quaternion.re_sub, Quaternion.imI_sub, Quaternion.imJ_sub, Quaternion.imK_sub,
  Quaternion.re_add, Quaternion.imI_add, Quaternion.imJ_add, Quaternion.imK_add,
  Quaternion.re_star, Quaternion.imI_star, Quaternion.imJ_star, Quaternion.imK_star,
  Quaternion.re_neg, Quaternion.imI_neg, Quaternion.imJ_neg, Quaternion.imK_neg,
  Quaternion.re_smul, Quaternion.imI_smul, Quaternion.imJ_smul, Quaternion.imK_smul,
  Quaternion.re_zero, Quaternion.imI_zero, Quaternion.imJ_zero, Quaternion.imK_zero,
  Quaternion.re_one, Quaternion.imI_one, Quaternion.imJ_one, Quaternion.imK_one,
  Quaternion.re_coe, Quaternion.imI_coe, Quaternion.imJ_coe, Quaternion.imK_coe, smul_eq_mul])

/-- Prove an octonion identity coordinatewise. -/
macro "octo_ring" : tactic => `(tactic| (apply Octonion.ext_coords <;> octo_simp <;> ring))

/-- The real octonion `r`. -/
def ofReal (r : ℝ) : Octonion := ⟨(r : ℍ[ℝ]), 0⟩

@[simp] theorem ofReal_fst (r : ℝ) : (ofReal r).fst = (r : ℍ[ℝ]) := rfl
@[simp] theorem ofReal_snd (r : ℝ) : (ofReal r).snd = 0 := rfl

/-- The real part `Re a`. -/
def re (a : Octonion) : ℝ := a.fst.re

/-- The squared norm: the sum of the squares of the eight coordinates. -/
def normSq (a : Octonion) : ℝ :=
  a.fst.re ^ 2 + a.fst.imI ^ 2 + a.fst.imJ ^ 2 + a.fst.imK ^ 2 +
    a.snd.re ^ 2 + a.snd.imI ^ 2 + a.snd.imJ ^ 2 + a.snd.imK ^ 2

theorem normSq_nonneg (a : Octonion) : 0 ≤ normSq a := by unfold normSq; positivity

theorem star_star' (a : Octonion) : star (star a) = a := by octo_ring

theorem star_add' (a b : Octonion) : star (a + b) = star a + star b := by octo_ring

/-- Conjugation reverses products: `conj(ab) = b̄ ā`. -/
theorem star_mul' (a b : Octonion) : star (a * b) = star b * star a := by octo_ring

theorem mul_star_self (a : Octonion) : a * star a = ofReal (normSq a) := by
  unfold ofReal normSq; octo_ring

theorem star_mul_self (a : Octonion) : star a * a = ofReal (normSq a) := by
  unfold ofReal normSq; octo_ring

/-- The norm is multiplicative: `|ab|² = |a|²|b|²`. -/
theorem normSq_mul (a b : Octonion) : normSq (a * b) = normSq a * normSq b := by
  unfold normSq; octo_simp; ring

/-- `Re(ab) = Re(ba)`. -/
theorem re_mul_comm (a b : Octonion) : re (a * b) = re (b * a) := by
  unfold re; octo_simp; ring

theorem ofReal_mul (r : ℝ) (a : Octonion) : ofReal r * a = r • a := by unfold ofReal; octo_ring

theorem mul_ofReal (r : ℝ) (a : Octonion) : a * ofReal r = r • a := by unfold ofReal; octo_ring

/-- The left alternative law `a (a b) = (a a) b`. -/
theorem mul_self_mul (a b : Octonion) : a * (a * b) = a * a * b := by octo_ring

/-- The right alternative law `(b a) a = b (a a)`. -/
theorem mul_mul_self (a b : Octonion) : b * a * a = b * (a * a) := by octo_ring

/-- The flexible law `a (b a) = (a b) a`. -/
theorem flexible (a b : Octonion) : a * (b * a) = a * b * a := by octo_ring

/-- The middle Moufang identity `u (a b) u = (u a)(b u)`. -/
theorem moufang_middle (u a b : Octonion) : u * (a * b) * u = (u * a) * (b * u) := by
  octo_ring

/-- The left Moufang identity `(u a u) b = u (a (u b))`. -/
theorem moufang_left (u a b : Octonion) : u * a * u * b = u * (a * (u * b)) := by octo_ring

/-- The right Moufang identity `((a u) b) u = a (u b u)`. -/
theorem moufang_right (u a b : Octonion) : a * u * b * u = a * (u * b * u) := by octo_ring

theorem smul_mul' (r : ℝ) (a b : Octonion) : (r • a) * b = r • (a * b) := by octo_ring

theorem mul_smul' (r : ℝ) (a b : Octonion) : a * (r • b) = r • (a * b) := by octo_ring

theorem star_smul' (r : ℝ) (a : Octonion) : star (r • a) = r • star a := by octo_ring

theorem normSq_star (a : Octonion) : normSq (star a) = normSq a := by
  unfold normSq; octo_simp; ring

theorem normSq_smul (r : ℝ) (a : Octonion) : normSq (r • a) = r ^ 2 * normSq a := by
  unfold normSq; octo_simp; ring

theorem normSq_add (a b : Octonion) :
    normSq (a + b) = normSq a + normSq b + 2 * re (a * star b) := by
  unfold normSq re; octo_simp; ring

theorem eq_zero_of_normSq_eq_zero {a : Octonion} (h : normSq a = 0) : a = 0 := by
  unfold normSq at h
  have := normSq_nonneg a
  apply ext_coords <;> simp only [zero_fst, zero_snd, Quaternion.re_zero, Quaternion.imI_zero,
    Quaternion.imJ_zero, Quaternion.imK_zero] <;> nlinarith [sq_nonneg a.fst.re,
    sq_nonneg a.fst.imI, sq_nonneg a.fst.imJ, sq_nonneg a.fst.imK, sq_nonneg a.snd.re,
    sq_nonneg a.snd.imI, sq_nonneg a.snd.imJ, sq_nonneg a.snd.imK]

instance : FiniteDimensional ℝ Octonion :=
  Module.Finite.of_injective (⟨⟨toProd, fun _ _ => rfl⟩, fun _ _ => rfl⟩ :
    Octonion →ₗ[ℝ] ℍ[ℝ] × ℍ[ℝ]) toProd_injective

/-- Every octonion satisfies `e² = 2 Re(e) e - |e|²`. -/
theorem mul_self_eq (e : Octonion) : e * e = (2 * re e) • e - ofReal (normSq e) := by
  unfold re normSq ofReal; octo_ring

/-- `a (ā z) = |a|² z`. -/
theorem mul_star_mul (a z : Octonion) : a * (star a * z) = normSq a • z := by
  unfold normSq; octo_ring

/-- `(z ā) a = |a|² z`. -/
theorem mul_star_mul' (a z : Octonion) : z * star a * a = normSq a • z := by
  unfold normSq; octo_ring

/-- `(z a) ā = |a|² z`. -/
theorem mul_mul_star (a z : Octonion) : z * a * star a = normSq a • z := by
  unfold normSq; octo_ring

theorem re_ofReal (r : ℝ) : re (ofReal r) = r := by simp [re, ofReal]

theorem normSq_ofReal (r : ℝ) : normSq (ofReal r) = r ^ 2 := by
  unfold normSq ofReal; simp

theorem normSq_one : normSq 1 = 1 := by unfold normSq; simp

theorem one_add_mul_self (e : Octonion) :
    (1 + e) * (1 + e) = (2 + 2 * re e) • e + ofReal (1 - normSq e) := by
  unfold re normSq ofReal; octo_ring

theorem normSq_one_add (e : Octonion) : normSq (1 + e) = 1 + 2 * re e + normSq e := by
  unfold normSq re; octo_simp; ring

theorem re_sq_le_normSq (e : Octonion) : re e ^ 2 ≤ normSq e := by
  unfold re normSq
  nlinarith [sq_nonneg e.fst.imI, sq_nonneg e.fst.imJ, sq_nonneg e.fst.imK, sq_nonneg e.snd.re,
    sq_nonneg e.snd.imI, sq_nonneg e.snd.imJ, sq_nonneg e.snd.imK]

/-- Every unit octonion has a unit square root. -/
theorem exists_sqrt {e : Octonion} (he : normSq e = 1) : ∃ u, normSq u = 1 ∧ u * u = e := by
  have hre : -1 ≤ re e := by
    have := re_sq_le_normSq e
    rw [he] at this
    nlinarith
  rcases hre.lt_or_eq with hlt | heq
  · -- `u = (1 + e)/√(2 + 2 Re e)`
    set k := Real.sqrt (2 + 2 * re e) with hk
    have hkpos : 0 < k := Real.sqrt_pos.mpr (by linarith)
    have hk2 : k ^ 2 = 2 + 2 * re e := Real.sq_sqrt (by linarith)
    have hne : 2 + 2 * re e ≠ 0 := by linarith
    have hne' : 1 + re e ≠ 0 := by linarith
    have hc : k⁻¹ * k⁻¹ * (2 + 2 * re e) = 1 := by rw [← hk2]; field_simp
    refine ⟨k⁻¹ • (1 + e), ?_, ?_⟩
    · rw [normSq_smul, normSq_one_add, he, inv_pow, hk2]
      field_simp
      ring
    · have h0 : ofReal 0 = 0 := by unfold ofReal; simp; rfl
      rw [smul_mul', mul_smul', smul_smul, one_add_mul_self, he, sub_self, smul_add,
        smul_smul, hc, one_smul, h0, smul_zero, add_zero]
  · -- `e = -1`, and `i² = -1`
    have h0 : ∀ x : ℝ, x ^ 2 = 0 → x = 0 := fun x hx => pow_eq_zero_iff (n := 2) (by norm_num) |>.mp hx
    unfold re at heq
    unfold normSq at he
    have hrest : e.fst.imI ^ 2 + e.fst.imJ ^ 2 + e.fst.imK ^ 2 + e.snd.re ^ 2 + e.snd.imI ^ 2 +
        e.snd.imJ ^ 2 + e.snd.imK ^ 2 = 0 := by rw [← heq] at he; nlinarith
    refine ⟨⟨⟨0, 1, 0, 0⟩, 0⟩, by unfold normSq; simp, ?_⟩
    apply ext_coords <;> octo_simp <;> simp <;>
      nlinarith [sq_nonneg e.fst.imI, sq_nonneg e.fst.imJ, sq_nonneg e.fst.imK,
        sq_nonneg e.snd.re, sq_nonneg e.snd.imI, sq_nonneg e.snd.imJ, sq_nonneg e.snd.imK]

/-! ### The Moufang triple of an octonion `u`

`(c ↦ ū c ū, a ↦ u a, b ↦ b u)` satisfies the three cyclic relations
`g₁(conj(ab)) = conj(g₂(a) g₃(b))`, `g₂(conj(ab)) = conj(g₃(a) g₁(b))`,
`g₃(conj(ab)) = conj(g₁(a) g₂(b))`, the last two up to the factor `|u|²`. -/

theorem moufang_rel₁ (u a b : Octonion) :
    star u * star (a * b) * star u = star ((u * a) * (b * u)) := by octo_ring

theorem moufang_rel₂ (u a b : Octonion) :
    star ((a * u) * (star u * b * star u)) = normSq u • (u * star (a * b)) := by
  unfold normSq; octo_ring

theorem moufang_rel₃ (u a b : Octonion) :
    star ((star u * a * star u) * (u * b)) = normSq u • (star (a * b) * u) := by
  unfold normSq; octo_ring

end Octonion

end ProjectiveAngle
