import ProjectiveAngle.Octonion

/-!
# The exceptional Jordan algebra `h₃(𝕆)` in coordinates

A Hermitian octonionic `3 × 3` matrix is determined by three real diagonal entries and three
octonions, in Freudenthal's layout `[[ξ₁, x₃, x̄₂], [x̄₃, ξ₂, x₁], [x₂, x̄₁, ξ₃]]`. This file
links the coordinates to the matrix model of `ProjectiveSpace Octonion 3`: the matrix square,
the trace and the trace inner product `Re tr(P Q)`.
-/

open Quaternion

namespace ProjectiveAngle

open Octonion

/-- An element of `h₃(𝕆)` in Freudenthal coordinates. -/
@[ext] structure H3 where
  /-- `ξ₁` -/
  a1 : ℝ
  /-- `ξ₂` -/
  a2 : ℝ
  /-- `ξ₃` -/
  a3 : ℝ
  /-- the `(2, 3)` entry -/
  x1 : Octonion
  /-- the `(3, 1)` entry -/
  x2 : Octonion
  /-- the `(1, 2)` entry -/
  x3 : Octonion

namespace H3

noncomputable section

/-- The coordinates as a tuple. -/
def toProd (X : H3) : ℝ × ℝ × ℝ × Octonion × Octonion × Octonion :=
  (X.a1, X.a2, X.a3, X.x1, X.x2, X.x3)

theorem toProd_injective : Function.Injective toProd := by
  rintro ⟨_, _, _, _, _, _⟩ ⟨_, _, _, _, _, _⟩ h
  simp only [toProd, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := h
  rfl

instance : Zero H3 := ⟨⟨0, 0, 0, 0, 0, 0⟩⟩
instance : Add H3 := ⟨fun X Y => ⟨X.a1 + Y.a1, X.a2 + Y.a2, X.a3 + Y.a3, X.x1 + Y.x1,
  X.x2 + Y.x2, X.x3 + Y.x3⟩⟩
instance : Neg H3 := ⟨fun X => ⟨-X.a1, -X.a2, -X.a3, -X.x1, -X.x2, -X.x3⟩⟩
instance : Sub H3 := ⟨fun X Y => ⟨X.a1 - Y.a1, X.a2 - Y.a2, X.a3 - Y.a3, X.x1 - Y.x1,
  X.x2 - Y.x2, X.x3 - Y.x3⟩⟩
instance : SMul ℕ H3 := ⟨fun k X => ⟨k • X.a1, k • X.a2, k • X.a3, k • X.x1, k • X.x2, k • X.x3⟩⟩
instance : SMul ℤ H3 := ⟨fun k X => ⟨k • X.a1, k • X.a2, k • X.a3, k • X.x1, k • X.x2, k • X.x3⟩⟩
instance : SMul ℝ H3 := ⟨fun r X => ⟨r * X.a1, r * X.a2, r * X.a3, r • X.x1, r • X.x2, r • X.x3⟩⟩

instance : AddCommGroup H3 :=
  toProd_injective.addCommGroup _ rfl (fun _ _ => rfl) (fun _ => rfl) (fun _ _ => rfl)
    (fun _ _ => rfl) (fun _ _ => rfl)

instance : Module ℝ H3 :=
  toProd_injective.module ℝ ⟨⟨toProd, rfl⟩, fun _ _ => rfl⟩ fun _ _ => rfl

@[simp] theorem add_a1 (X Y : H3) : (X + Y).a1 = X.a1 + Y.a1 := rfl
@[simp] theorem add_a2 (X Y : H3) : (X + Y).a2 = X.a2 + Y.a2 := rfl
@[simp] theorem add_a3 (X Y : H3) : (X + Y).a3 = X.a3 + Y.a3 := rfl
@[simp] theorem add_x1 (X Y : H3) : (X + Y).x1 = X.x1 + Y.x1 := rfl
@[simp] theorem add_x2 (X Y : H3) : (X + Y).x2 = X.x2 + Y.x2 := rfl
@[simp] theorem add_x3 (X Y : H3) : (X + Y).x3 = X.x3 + Y.x3 := rfl
@[simp] theorem smul_a1 (r : ℝ) (X : H3) : (r • X).a1 = r * X.a1 := rfl
@[simp] theorem smul_a2 (r : ℝ) (X : H3) : (r • X).a2 = r * X.a2 := rfl
@[simp] theorem smul_a3 (r : ℝ) (X : H3) : (r • X).a3 = r * X.a3 := rfl
@[simp] theorem smul_x1 (r : ℝ) (X : H3) : (r • X).x1 = r • X.x1 := rfl
@[simp] theorem smul_x2 (r : ℝ) (X : H3) : (r • X).x2 = r • X.x2 := rfl
@[simp] theorem smul_x3 (r : ℝ) (X : H3) : (r • X).x3 = r • X.x3 := rfl
@[simp] theorem sub_a1 (X Y : H3) : (X - Y).a1 = X.a1 - Y.a1 := rfl
@[simp] theorem sub_a2 (X Y : H3) : (X - Y).a2 = X.a2 - Y.a2 := rfl
@[simp] theorem sub_a3 (X Y : H3) : (X - Y).a3 = X.a3 - Y.a3 := rfl
@[simp] theorem sub_x1 (X Y : H3) : (X - Y).x1 = X.x1 - Y.x1 := rfl
@[simp] theorem sub_x2 (X Y : H3) : (X - Y).x2 = X.x2 - Y.x2 := rfl
@[simp] theorem sub_x3 (X Y : H3) : (X - Y).x3 = X.x3 - Y.x3 := rfl

/-- The identity `diag(1, 1, 1)`. -/
def one : H3 := ⟨1, 1, 1, 0, 0, 0⟩

/-- The diagonal unit `E₁₁`. -/
def E11 : H3 := ⟨1, 0, 0, 0, 0, 0⟩

/-- The octonion inner product `⟨a, b⟩ = Re(a b̄)`. -/
noncomputable def oinner (a b : Octonion) : ℝ := Octonion.re (a * star b)

/-- The Hermitian matrix with these coordinates. -/
noncomputable def toMatrix (X : H3) : Matrix (Fin 3) (Fin 3) Octonion :=
  !![ofReal X.a1, X.x3, star X.x2; star X.x3, ofReal X.a2, X.x1; X.x2, star X.x1, ofReal X.a3]

@[simp] theorem toMatrix_00 (X : H3) : toMatrix X 0 0 = ofReal X.a1 := rfl
@[simp] theorem toMatrix_01 (X : H3) : toMatrix X 0 1 = X.x3 := rfl
@[simp] theorem toMatrix_02 (X : H3) : toMatrix X 0 2 = star X.x2 := rfl
@[simp] theorem toMatrix_10 (X : H3) : toMatrix X 1 0 = star X.x3 := rfl
@[simp] theorem toMatrix_11 (X : H3) : toMatrix X 1 1 = ofReal X.a2 := rfl
@[simp] theorem toMatrix_12 (X : H3) : toMatrix X 1 2 = X.x1 := rfl
@[simp] theorem toMatrix_20 (X : H3) : toMatrix X 2 0 = X.x2 := rfl
@[simp] theorem toMatrix_21 (X : H3) : toMatrix X 2 1 = star X.x1 := rfl
@[simp] theorem toMatrix_22 (X : H3) : toMatrix X 2 2 = ofReal X.a3 := rfl

/-- The coordinates of a matrix (meaningful for Hermitian matrices). -/
noncomputable def ofMatrix (P : Matrix (Fin 3) (Fin 3) Octonion) : H3 :=
  ⟨Octonion.re (P 0 0), Octonion.re (P 1 1), Octonion.re (P 2 2), P 1 2, P 2 0, P 0 1⟩

/-- The Jordan square `X ∘ X`, which is the matrix square. -/
noncomputable def jsq (X : H3) : H3 where
  a1 := X.a1 ^ 2 + normSq X.x3 + normSq X.x2
  a2 := X.a2 ^ 2 + normSq X.x3 + normSq X.x1
  a3 := X.a3 ^ 2 + normSq X.x1 + normSq X.x2
  x1 := (X.a2 + X.a3) • X.x1 + star (X.x2 * X.x3)
  x2 := (X.a3 + X.a1) • X.x2 + star (X.x3 * X.x1)
  x3 := (X.a1 + X.a2) • X.x3 + star (X.x1 * X.x2)

/-- The trace `ξ₁ + ξ₂ + ξ₃`. -/
def tr (X : H3) : ℝ := X.a1 + X.a2 + X.a3

/-- The trace inner product `tr(X ∘ Y)`. -/
noncomputable def inner (X Y : H3) : ℝ :=
  X.a1 * Y.a1 + X.a2 * Y.a2 + X.a3 * Y.a3 +
    2 * (oinner X.x1 Y.x1 + oinner X.x2 Y.x2 + oinner X.x3 Y.x3)

theorem toMatrix_isHermitian (X : H3) : (toMatrix X).IsHermitian := by
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp [toMatrix, Matrix.conjTranspose_apply, star_star', ofReal] <;> octo_ring

/-- A self-adjoint octonion is real. -/
theorem eq_ofReal_of_star_eq {p : Octonion} (h : star p = p) : p = ofReal (Octonion.re p) := by
  have h2 := congrArg (fun q : Octonion => q.fst.imI) h
  have h3 := congrArg (fun q : Octonion => q.fst.imJ) h
  have h4 := congrArg (fun q : Octonion => q.fst.imK) h
  have h5 := congrArg (fun q : Octonion => q.snd.re) h
  have h6 := congrArg (fun q : Octonion => q.snd.imI) h
  have h7 := congrArg (fun q : Octonion => q.snd.imJ) h
  have h8 := congrArg (fun q : Octonion => q.snd.imK) h
  simp only [star_fst, star_snd, Quaternion.imI_star, Quaternion.imJ_star, Quaternion.imK_star,
    Quaternion.re_neg, Quaternion.imI_neg, Quaternion.imJ_neg,
    Quaternion.imK_neg] at h2 h3 h4 h5 h6 h7 h8
  apply ext_coords <;> simp [ofReal, Octonion.re] <;> linarith

/-- A Hermitian matrix is the matrix of its coordinates. -/
theorem toMatrix_ofMatrix {P : Matrix (Fin 3) (Fin 3) Octonion} (hP : P.IsHermitian) :
    toMatrix (ofMatrix P) = P := by
  have hs : ∀ i j, star (P j i) = P i j := fun i j => by
    have := congrFun (congrFun hP i) j
    simpa [Matrix.conjTranspose_apply] using this
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;> simp [toMatrix, ofMatrix]
  · exact (eq_ofReal_of_star_eq (hs 0 0)).symm
  · exact hs 0 2
  · exact hs 1 0
  · exact (eq_ofReal_of_star_eq (hs 1 1)).symm
  · exact hs 2 1
  · exact (eq_ofReal_of_star_eq (hs 2 2)).symm

theorem ofMatrix_toMatrix (X : H3) : ofMatrix (toMatrix X) = X := by
  ext <;> simp [toMatrix, ofMatrix, Octonion.re]

set_option maxHeartbeats 2000000 in
/-- The matrix square of a Hermitian matrix is its Jordan square. -/
theorem toMatrix_mul_self (X : H3) : toMatrix X * toMatrix X = toMatrix (jsq X) := by
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp only [jsq, Octonion.normSq, Matrix.mul_apply, Fin.sum_univ_three, Fin.isValue,
      Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, toMatrix_00, toMatrix_01, toMatrix_02,
      toMatrix_10, toMatrix_11, toMatrix_12, toMatrix_20, toMatrix_21, toMatrix_22, ofReal] <;>
    octo_ring

/-- The real trace of the matrix is `ξ₁ + ξ₂ + ξ₃`. -/
theorem re_trace_toMatrix (X : H3) : RealPart.re (toMatrix X).trace = tr X := by
  simp [RealPart.re, Matrix.trace, Fin.sum_univ_three, toMatrix, tr, ofReal]

/-- The real trace of a product of two Hermitian matrices is the trace inner product. -/
theorem re_trace_toMatrix_mul (X Y : H3) :
    RealPart.re (toMatrix X * toMatrix Y).trace = inner X Y := by
  simp only [RealPart.re, Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_three,
    Fin.isValue, inner, oinner, Octonion.re, toMatrix_00, toMatrix_01, toMatrix_02, toMatrix_10,
    toMatrix_11, toMatrix_12, toMatrix_20, toMatrix_21, toMatrix_22, ofReal]
  octo_simp
  ring

/-- The quadratic trace `S(X) = ξ₁ξ₂ + ξ₂ξ₃ + ξ₃ξ₁ - |x₁|² - |x₂|² - |x₃|²`. -/
noncomputable def qtr (X : H3) : ℝ :=
  X.a1 * X.a2 + X.a2 * X.a3 + X.a3 * X.a1 - normSq X.x1 - normSq X.x2 - normSq X.x3

/-- Freudenthal's sharp map (the adjugate). -/
noncomputable def sharp (X : H3) : H3 where
  a1 := X.a2 * X.a3 - normSq X.x1
  a2 := X.a3 * X.a1 - normSq X.x2
  a3 := X.a1 * X.a2 - normSq X.x3
  x1 := star (X.x2 * X.x3) - X.a1 • X.x1
  x2 := star (X.x3 * X.x1) - X.a2 • X.x2
  x3 := star (X.x1 * X.x2) - X.a3 • X.x3

/-- `X² = T(X) X - S(X) 1 + X^#`. -/
theorem jsq_eq (X : H3) : jsq X = tr X • X - qtr X • one + sharp X := by
  ext <;> simp [jsq, tr, qtr, sharp, one] <;> ring

/-- A point (trace-one idempotent) has vanishing sharp: it has rank one. -/
theorem sharp_eq_zero {y : H3} (hy : jsq y = y) (ht : tr y = 1) : sharp y = 0 := by
  have h := jsq_eq y
  rw [hy, ht, one_smul] at h
  have hs : sharp y = qtr y • one := by
    calc sharp y = (y - qtr y • one + sharp y) - y + qtr y • one := by abel
      _ = qtr y • one := by rw [← h]; abel
  have hq : qtr y = 0 := by
    have e1 := congrArg H3.a1 hs
    have e2 := congrArg H3.a2 hs
    have e3 := congrArg H3.a3 hs
    simp only [sharp, smul_a1, smul_a2, smul_a3, one, mul_one] at e1 e2 e3
    unfold qtr at *
    linarith
  rw [hs, hq, zero_smul]

/-- The diagonal entries of a point lie in `[0, 1]`. -/
theorem a1_mem_Icc {y : H3} (hy : jsq y = y) : 0 ≤ y.a1 ∧ y.a1 ≤ 1 := by
  have h := congrArg H3.a1 hy
  simp only [jsq] at h
  have h2 := normSq_nonneg y.x2
  have h3 := normSq_nonneg y.x3
  constructor <;> nlinarith

end

end H3

end ProjectiveAngle
