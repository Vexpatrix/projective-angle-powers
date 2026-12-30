import ProjectiveAngle.CayleyPlane.Coords

/-!
# Automorphisms of `h₃(𝕆)`

An automorphism is a linear bijection of `h₃(𝕆)` that preserves the Jordan square, the trace
and the trace inner product. It maps points of the Cayley plane to points and preserves
angles. This file constructs the automorphisms that act on the off-diagonal entries through a
*related triple* `(g₁, g₂, g₃)` of norm-preserving linear maps, and in particular the Moufang
triple `(c ↦ ū c ū, a ↦ u a, b ↦ b u)` of a unit octonion `u`.
-/

open Quaternion

namespace ProjectiveAngle

open Octonion

namespace H3

noncomputable section

/-- An automorphism of `h₃(𝕆)`. -/
structure Aut where
  /-- The underlying linear bijection. -/
  toLinearEquiv : H3 ≃ₗ[ℝ] H3
  map_jsq : ∀ X, toLinearEquiv (jsq X) = jsq (toLinearEquiv X)
  map_tr : ∀ X, tr (toLinearEquiv X) = tr X
  map_inner : ∀ X Y, inner (toLinearEquiv X) (toLinearEquiv Y) = inner X Y

namespace Aut

instance : CoeFun Aut (fun _ => H3 → H3) := ⟨fun g => g.toLinearEquiv⟩

/-- The identity automorphism. -/
def refl : Aut := ⟨LinearEquiv.refl ℝ H3, fun _ => rfl, fun _ => rfl, fun _ _ => rfl⟩

/-- Composition `g ∘ h`. -/
def comp (g h : Aut) : Aut where
  toLinearEquiv := h.toLinearEquiv.trans g.toLinearEquiv
  map_jsq X := by
    simp only [LinearEquiv.trans_apply]
    rw [h.map_jsq, g.map_jsq]
  map_tr X := by simp only [LinearEquiv.trans_apply]; rw [g.map_tr, h.map_tr]
  map_inner X Y := by simp only [LinearEquiv.trans_apply]; rw [g.map_inner, h.map_inner]

/-- The inverse automorphism. -/
def symm (g : Aut) : Aut where
  toLinearEquiv := g.toLinearEquiv.symm
  map_jsq X := by
    apply g.toLinearEquiv.injective
    rw [g.map_jsq]
    simp
  map_tr X := by
    conv_rhs => rw [← g.toLinearEquiv.apply_symm_apply X]
    exact (g.map_tr _).symm
  map_inner X Y := by
    conv_rhs => rw [← g.toLinearEquiv.apply_symm_apply X, ← g.toLinearEquiv.apply_symm_apply Y]
    exact (g.map_inner _ _).symm

@[simp] theorem comp_apply (g h : Aut) (X : H3) : comp g h X = g (h X) := rfl

@[simp] theorem symm_apply_apply (g : Aut) (X : H3) : g.symm (g X) = X :=
  g.toLinearEquiv.symm_apply_apply X

@[simp] theorem apply_symm_apply (g : Aut) (X : H3) : g (g.symm X) = X :=
  g.toLinearEquiv.apply_symm_apply X

theorem map_add (g : Aut) (X Y : H3) : g (X + Y) = g X + g Y := g.toLinearEquiv.map_add X Y

theorem map_smul (g : Aut) (r : ℝ) (X : H3) : g (r • X) = r • g X :=
  g.toLinearEquiv.map_smul r X

end Aut

instance : FiniteDimensional ℝ H3 :=
  Module.Finite.of_injective (⟨⟨toProd, fun _ _ => rfl⟩, fun _ _ => rfl⟩ :
    H3 →ₗ[ℝ] ℝ × ℝ × ℝ × Octonion × Octonion × Octonion) toProd_injective

/-- The octonion inner product is determined by the norm. -/
theorem oinner_eq (a b : Octonion) :
    oinner a b = (normSq (a + b) - normSq a - normSq b) / 2 := by
  rw [normSq_add]; unfold oinner; ring

/-- A related triple: norm-preserving linear maps `g₁, g₂, g₃` of `𝕆` with
`gᵢ(conj(ab)) = conj(gᵢ₊₁(a) gᵢ₊₂(b))` (indices mod 3). -/
structure Triple where
  /-- The map on `x₁`. -/
  g1 : Octonion →ₗ[ℝ] Octonion
  /-- The map on `x₂`. -/
  g2 : Octonion →ₗ[ℝ] Octonion
  /-- The map on `x₃`. -/
  g3 : Octonion →ₗ[ℝ] Octonion
  rel1 : ∀ a b, g1 (star (a * b)) = star (g2 a * g3 b)
  rel2 : ∀ a b, g2 (star (a * b)) = star (g3 a * g1 b)
  rel3 : ∀ a b, g3 (star (a * b)) = star (g1 a * g2 b)
  norm1 : ∀ a, normSq (g1 a) = normSq a
  norm2 : ∀ a, normSq (g2 a) = normSq a
  norm3 : ∀ a, normSq (g3 a) = normSq a

namespace Triple

theorem injective_of_norm {g : Octonion →ₗ[ℝ] Octonion} (h : ∀ a, normSq (g a) = normSq a) :
    Function.Injective g := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro a ha
  apply eq_zero_of_normSq_eq_zero
  rw [← h a, ha]
  simp [Octonion.normSq]

theorem oinner_map {g : Octonion →ₗ[ℝ] Octonion} (h : ∀ a, normSq (g a) = normSq a)
    (a b : Octonion) : oinner (g a) (g b) = oinner a b := by
  rw [oinner_eq, oinner_eq, ← map_add, h, h, h]

/-- The linear map of `h₃(𝕆)` of a related triple. -/
def toLinearMap (T : Triple) : H3 →ₗ[ℝ] H3 where
  toFun X := ⟨X.a1, X.a2, X.a3, T.g1 X.x1, T.g2 X.x2, T.g3 X.x3⟩
  map_add' X Y := by ext <;> simp
  map_smul' r X := by ext <;> simp

theorem toLinearMap_apply (T : Triple) (X : H3) :
    T.toLinearMap X = ⟨X.a1, X.a2, X.a3, T.g1 X.x1, T.g2 X.x2, T.g3 X.x3⟩ := rfl

theorem toLinearMap_injective (T : Triple) : Function.Injective T.toLinearMap := by
  intro X Y h
  rw [toLinearMap_apply, toLinearMap_apply] at h
  simp only [H3.mk.injEq] at h
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  exact H3.ext h1 h2 h3 (injective_of_norm T.norm1 h4) (injective_of_norm T.norm2 h5)
    (injective_of_norm T.norm3 h6)

/-- The automorphism of a related triple. -/
def toAut (T : Triple) : Aut where
  toLinearEquiv := LinearEquiv.ofInjectiveEndo T.toLinearMap T.toLinearMap_injective
  map_jsq X := by
    simp only [LinearEquiv.coe_ofInjectiveEndo, toLinearMap_apply]
    ext <;> simp [jsq, T.norm1, T.norm2, T.norm3, map_add, map_smul, T.rel1, T.rel2, T.rel3]
  map_tr X := by simp only [LinearEquiv.coe_ofInjectiveEndo, toLinearMap_apply]; rfl
  map_inner X Y := by
    simp only [LinearEquiv.coe_ofInjectiveEndo, toLinearMap_apply]
    simp [inner, oinner_map T.norm1, oinner_map T.norm2, oinner_map T.norm3]

@[simp] theorem toAut_apply (T : Triple) (X : H3) :
    T.toAut X = ⟨X.a1, X.a2, X.a3, T.g1 X.x1, T.g2 X.x2, T.g3 X.x3⟩ := by
  show (LinearEquiv.ofInjectiveEndo T.toLinearMap T.toLinearMap_injective) X = _
  rw [LinearEquiv.coe_ofInjectiveEndo, toLinearMap_apply]

end Triple

/-- Left multiplication `a ↦ u a` as a linear map. -/
def lmul (u : Octonion) : Octonion →ₗ[ℝ] Octonion where
  toFun a := u * a
  map_add' a b := mul_add u a b
  map_smul' r a := mul_smul' r u a

/-- Right multiplication `a ↦ a u` as a linear map. -/
def rmul (u : Octonion) : Octonion →ₗ[ℝ] Octonion where
  toFun a := a * u
  map_add' a b := add_mul a b u
  map_smul' r a := smul_mul' r a u

/-- The map `c ↦ ū c ū`. -/
def sandwich (u : Octonion) : Octonion →ₗ[ℝ] Octonion where
  toFun c := star u * c * star u
  map_add' a b := by rw [mul_add, add_mul]
  map_smul' r a := by simp only [mul_smul', smul_mul', RingHom.id_apply]

/-- The Moufang triple `(c ↦ ū c ū, a ↦ u a, b ↦ b u)` of a unit octonion `u`. -/
def moufang (u : Octonion) (hu : normSq u = 1) : Triple where
  g1 := sandwich u
  g2 := lmul u
  g3 := rmul u
  rel1 a b := moufang_rel₁ u a b
  rel2 a b := by
    show u * star (a * b) = star ((a * u) * (star u * b * star u))
    rw [moufang_rel₂, hu, one_smul]
  rel3 a b := by
    show star (a * b) * u = star ((star u * a * star u) * (u * b))
    rw [moufang_rel₃, hu, one_smul]
  norm1 a := by
    show normSq (star u * a * star u) = normSq a
    rw [normSq_mul, normSq_mul, normSq_star, hu, one_mul, mul_one]
  norm2 a := by show normSq (u * a) = normSq a; rw [normSq_mul, hu, one_mul]
  norm3 a := by show normSq (a * u) = normSq a; rw [normSq_mul, hu, mul_one]

end

end H3

end ProjectiveAngle
