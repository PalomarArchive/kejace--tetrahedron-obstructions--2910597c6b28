module

public import IntegrableSystems.Simplex.SGaugeN4.ShapeAStructure
public import IntegrableSystems.Simplex.FourSimplex
public import IntegrableSystems.Simplex.RefactorizationPrinciple

/-!
# Exact `ShapeA` Conserved-`e` Cocycle Equivalence at `N = 4`

Over **any** field `K` (no characteristic or algebraic-closure assumption), this file proves the
exact structural reduction for every `ShapeA` family whose `(2, 2)` scalar `e` is conserved on all
four slots:

1. **Diagonal conjugation (`conjDiag`) and cocycle invariance of `LocalEquation`
   (`localEquation_conjDiag_iff`):**
   defining `conjDiag l M = !![M 0 0, l * M 0 1; l⁻¹ * M 1 0, M 1 1]`, conjugation of the `3 × 3`
   triple products by `diag(1, l₁, l₂)` shows that for every `l₁ ≠ 0, l₂ ≠ 0`,
   `LocalEquation` on `(conjDiag l₁ x, conjDiag l₂ y, conjDiag (l₂ / l₁) z)` and
   `(conjDiag l₁ u, conjDiag l₂ v, conjDiag (l₂ / l₁) w)` is **equivalent** to `LocalEquation`
   on `(x, y, z)` and `(u, v, w)`.
2. **Exact Cocycle Equivalence Theorem (`conservedE_fourSimplex_iff_tetrahedron`):**
   for **any** commutative group `G` acting on a type `X`, any map `e : X → G`, and any triple map
   `R_B : Triple X → Triple X` such that:
   - `e` is conserved on all three slots by `R_B`,
   - `e` is invariant under the `G`-action (`e (g • x) = e x`), and
   - `R_B` is cocycle-equivariant:
     `R_B (g₁ • x, g₂ • y, (g₂ / g₁) • z) = (g₁ • u, g₂ • v, (g₂ / g₁) • w)`,
   the `ShapeA` lift `shapeALift R_B e (x, y, z, t) = (R_B (x, y, z), (e y / e x) • t)` satisfies
   the functional 4-simplex equation on `s : Fin 10 → X` **if and only if** `R_B` satisfies the
   functional tetrahedron equation on `baseState s := s ∘ ![0, 1, 2, 4, 5, 7]`.
   - Field specialization (`conservedE_fourSimplex_iff_tetrahedron_field`) for `e : X → K`
     nonvanishing on `s` and `act : K → X → X` (in particular `conjDiag`).
   - Exact bridge to `LocalEquation4` (`shapeA_conservedE_lift_localEquation4`).
3. **Complete lower-triangular conserved-`a` instantiation (`lowerTriLift_fourSimplex`):**
   for **arbitrary** functions `g, h : K → K`, the `ShapeA` family
   `A(a, c) = [[a, 0, 0], [c, g a, 0], [0, 0, h a]]` has an explicit rational local map
   (`lowerTriLift`), solves `LocalEquation4` whenever `a, g a, h a ≠ 0`, and **automatically
   satisfies the functional 4-simplex equation** via the cocycle theorem.
-/

@[expose] public section

namespace IntegrableSystems.Simplex.OP6HigherN.ShapeACocycle

open Matrix
open IntegrableSystems.Simplex
open IntegrableSystems.Simplex.TrackT.LaxEmbeddingBridge (LocalEquation)
open IntegrableSystems.Simplex.GroupTetrahedronMaps (emb12 emb13 emb23)
open IntegrableSystems.Simplex.GaugeFourSimplex (LocalEquation4)
open IntegrableSystems.Simplex.SGaugeN4.Obstruction (IsShapeA topLeft)
open IntegrableSystems.Simplex.SGaugeN4.ShapeAStructure (shapeA_localEquation4_iff)

/-! ### Part 1: Diagonal conjugation `conjDiag` and cocycle invariance of `LocalEquation` -/

section ConjDiag

variable {K : Type*} [Field K]

/-- Diagonal conjugation `diag(1, l)⁻¹ * M * diag(1, l)` sending
`[[a, b], [c, d]] ↦ [[a, l * b], [l⁻¹ * c, d]]`. -/
def conjDiag (l : K) (M : Matrix (Fin 2) (Fin 2) K) : Matrix (Fin 2) (Fin 2) K :=
  !![M 0 0, l * M 0 1; l⁻¹ * M 1 0, M 1 1]

@[simp] theorem conjDiag_apply_00 (l : K) (M : Matrix (Fin 2) (Fin 2) K) :
    conjDiag l M 0 0 = M 0 0 := rfl

@[simp] theorem conjDiag_apply_01 (l : K) (M : Matrix (Fin 2) (Fin 2) K) :
    conjDiag l M 0 1 = l * M 0 1 := rfl

@[simp] theorem conjDiag_apply_10 (l : K) (M : Matrix (Fin 2) (Fin 2) K) :
    conjDiag l M 1 0 = l⁻¹ * M 1 0 := rfl

@[simp] theorem conjDiag_apply_11 (l : K) (M : Matrix (Fin 2) (Fin 2) K) :
    conjDiag l M 1 1 = M 1 1 := rfl

theorem conjDiag_one (M : Matrix (Fin 2) (Fin 2) K) : conjDiag (1 : K) M = M := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [conjDiag]

theorem conjDiag_mul (l₁ l₂ : K) (M : Matrix (Fin 2) (Fin 2) K) :
    conjDiag (l₁ * l₂) M = conjDiag l₁ (conjDiag l₂ M) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [conjDiag] <;> ring

theorem conjDiag_det {l : K} (hl : l ≠ 0) (M : Matrix (Fin 2) (Fin 2) K) :
    (conjDiag l M).det = M.det := by
  simp only [Matrix.det_fin_two, conjDiag_apply_00, conjDiag_apply_01, conjDiag_apply_10,
    conjDiag_apply_11]
  have : l * M 0 1 * (l⁻¹ * M 1 0) = (l * l⁻¹) * (M 0 1 * M 1 0) := by ring
  rw [this, mul_inv_cancel₀ hl, one_mul]

/-- The `3 × 3` diagonal matrix `diag(1, l₁, l₂)`. -/
def diag3 (l₁ l₂ : K) : Matrix (Fin 3) (Fin 3) K :=
  !![1, 0, 0; 0, l₁, 0; 0, 0, l₂]

theorem diag3_mul_inv {l₁ l₂ : K} (hl₁ : l₁ ≠ 0) (hl₂ : l₂ ≠ 0) :
    diag3 l₁ l₂ * diag3 l₁⁻¹ l₂⁻¹ = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [diag3, Matrix.mul_apply, Fin.sum_univ_three, hl₁, hl₂]

theorem diag3_inv_mul {l₁ l₂ : K} (hl₁ : l₁ ≠ 0) (hl₂ : l₂ ≠ 0) :
    diag3 l₁⁻¹ l₂⁻¹ * diag3 l₁ l₂ = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [diag3, Matrix.mul_apply, Fin.sum_univ_three, hl₁, hl₂]

theorem emb12_conjDiag {l₁ l₂ : K} (hl₁ : l₁ ≠ 0) (hl₂ : l₂ ≠ 0) (M : Matrix (Fin 2) (Fin 2) K) :
    emb12 (conjDiag l₁ M) = diag3 l₁⁻¹ l₂⁻¹ * emb12 M * diag3 l₁ l₂ := by
  ext i j; fin_cases i <;> fin_cases j <;>
    (simp [emb12, conjDiag, diag3, Matrix.mul_apply, Fin.sum_univ_three]; try field_simp [hl₁, hl₂])

theorem emb13_conjDiag {l₁ l₂ : K} (hl₁ : l₁ ≠ 0) (hl₂ : l₂ ≠ 0) (M : Matrix (Fin 2) (Fin 2) K) :
    emb13 (conjDiag l₂ M) = diag3 l₁⁻¹ l₂⁻¹ * emb13 M * diag3 l₁ l₂ := by
  ext i j; fin_cases i <;> fin_cases j <;>
    (simp [emb13, conjDiag, diag3, Matrix.mul_apply, Fin.sum_univ_three]; try field_simp [hl₁, hl₂])

theorem emb23_conjDiag {l₁ l₂ : K} (hl₁ : l₁ ≠ 0) (hl₂ : l₂ ≠ 0) (M : Matrix (Fin 2) (Fin 2) K) :
    emb23 (conjDiag (l₂ / l₁) M) = diag3 l₁⁻¹ l₂⁻¹ * emb23 M * diag3 l₁ l₂ := by
  ext i j; fin_cases i <;> fin_cases j <;>
    (simp [emb23, conjDiag, diag3, Matrix.mul_apply, Fin.sum_univ_three];
     try (field_simp [hl₁, hl₂]; try ring))

theorem fwdProd_conjDiag {l₁ l₂ : K} (hl₁ : l₁ ≠ 0) (hl₂ : l₂ ≠ 0)
    (U V W : Matrix (Fin 2) (Fin 2) K) :
    emb12 (conjDiag l₁ U) * emb13 (conjDiag l₂ V) * emb23 (conjDiag (l₂ / l₁) W) =
      diag3 l₁⁻¹ l₂⁻¹ * (emb12 U * emb13 V * emb23 W) * diag3 l₁ l₂ := by
  rw [emb12_conjDiag hl₁ hl₂, emb13_conjDiag hl₁ hl₂, emb23_conjDiag hl₁ hl₂]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (diag3 l₁ l₂) (diag3 l₁⁻¹ l₂⁻¹), diag3_mul_inv hl₁ hl₂, Matrix.one_mul]
  rw [← Matrix.mul_assoc (diag3 l₁ l₂) (diag3 l₁⁻¹ l₂⁻¹), diag3_mul_inv hl₁ hl₂, Matrix.one_mul]

theorem revProd_conjDiag {l₁ l₂ : K} (hl₁ : l₁ ≠ 0) (hl₂ : l₂ ≠ 0)
    (X Y Z : Matrix (Fin 2) (Fin 2) K) :
    emb23 (conjDiag (l₂ / l₁) Z) * emb13 (conjDiag l₂ Y) * emb12 (conjDiag l₁ X) =
      diag3 l₁⁻¹ l₂⁻¹ * (emb23 Z * emb13 Y * emb12 X) * diag3 l₁ l₂ := by
  rw [emb23_conjDiag hl₁ hl₂, emb13_conjDiag hl₁ hl₂, emb12_conjDiag hl₁ hl₂]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (diag3 l₁ l₂) (diag3 l₁⁻¹ l₂⁻¹), diag3_mul_inv hl₁ hl₂, Matrix.one_mul]
  rw [← Matrix.mul_assoc (diag3 l₁ l₂) (diag3 l₁⁻¹ l₂⁻¹), diag3_mul_inv hl₁ hl₂, Matrix.one_mul]

/-- **Cocycle invariance of `LocalEquation`:** over every field `K` and for all `l₁ ≠ 0, l₂ ≠ 0`,
conjugating `(x, y, z)` and `(u, v, w)` by the cocycle `(l₁, l₂, l₂ / l₁)` via `conjDiag`
preserves `LocalEquation` identically. -/
theorem localEquation_conjDiag_iff {l₁ l₂ : K} (hl₁ : l₁ ≠ 0) (hl₂ : l₂ ≠ 0)
    (X Y Z U V W : Matrix (Fin 2) (Fin 2) K) :
    LocalEquation id (conjDiag l₁ X, conjDiag l₂ Y, conjDiag (l₂ / l₁) Z)
        (conjDiag l₁ U, conjDiag l₂ V, conjDiag (l₂ / l₁) W) ↔
      LocalEquation id (X, Y, Z) (U, V, W) := by
  simp only [LocalEquation, id_eq, fwdProd_conjDiag hl₁ hl₂, revProd_conjDiag hl₁ hl₂]
  constructor
  · intro h
    have h' := congrArg (fun M ↦ diag3 l₁ l₂ * M * diag3 l₁⁻¹ l₂⁻¹) h
    simp only [← Matrix.mul_assoc, diag3_mul_inv hl₁ hl₂, Matrix.one_mul] at h'
    simpa only [Matrix.mul_assoc, diag3_mul_inv hl₁ hl₂, Matrix.mul_one] using h'
  · intro h; rw [h]

/-- `Kˣ` acts on `Matrix (Fin 2) (Fin 2) K` via `conjDiag`. -/
@[reducible] def conjDiagAction (K : Type*) [Field K] : MulAction Kˣ (Matrix (Fin 2) (Fin 2) K) where
  smul l M := conjDiag (l : K) M
  one_smul M := conjDiag_one M
  mul_smul l₁ l₂ M := conjDiag_mul (l₁ : K) (l₂ : K) M

end ConjDiag

/-! ### Part 2: Exact Cocycle Equivalence Theorem (4-Simplex ↔ Tetrahedron) -/

section AbstractCocycle

variable {G X : Type*} [CommGroup G] [MulAction G X]

/-- The six base indices `![0, 1, 2, 4, 5, 7]` in `Fin 10` corresponding to the six faces of the
tetrahedron `(12, 13, 23, 14, 24, 34)` inside the 4-simplex `(0..9)`. -/
def baseIdx : Fin 6 → Fin 10 := ![0, 1, 2, 4, 5, 7]

/-- Restrict a 4-simplex 10-state to its 6-state base on slots `(0, 1, 2, 4, 5, 7)`. -/
def baseState (s : FourSimplex.State X) : RefactorizationPrinciple.State X :=
  s ∘ baseIdx

/-- The conserved-`e` `ShapeA` lift of a triple map `R_B` using `e : X → G`:
`R₄(x, y, z, t) = (R_B(x, y, z), (e y / e x) • t)`. -/
def shapeALift (R_B : Triple X → Triple X) (e : X → G) : Quadruple X → Quadruple X :=
  fun q ↦
    let out := R_B (q.1, q.2.1, q.2.2.1)
    (out.1, out.2.1, out.2.2, (e q.2.1 / e q.1) • q.2.2.2)

/-- Hypotheses for a conserved-`e` cocycle-equivariant base triple map `R_B`. -/
structure ConservedECocycle (R_B : Triple X → Triple X) (e : X → G) : Prop where
  e_conserved_1 : ∀ x y z, e (R_B (x, y, z)).1 = e x
  e_conserved_2 : ∀ x y z, e (R_B (x, y, z)).2.1 = e y
  e_conserved_3 : ∀ x y z, e (R_B (x, y, z)).2.2 = e z
  e_smul : ∀ (g : G) (x : X), e (g • x) = e x
  equivariant : ∀ (g₁ g₂ : G) (x y z : X),
    R_B (g₁ • x, g₂ • y, (g₂ / g₁) • z) =
      (g₁ • (R_B (x, y, z)).1, g₂ • (R_B (x, y, z)).2.1, (g₂ / g₁) • (R_B (x, y, z)).2.2)

/-- Helper: componentwise evaluation of `onTriple` without building large `![...]` literals. -/
private theorem onTriple_eval {Y : Type*} (R : Triple Y → Triple Y)
    (i j k : Fin 6) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) (x : Fin 6 → Y) :
    onTriple R i j k x i = (R (x i, x j, x k)).1 ∧
    onTriple R i j k x j = (R (x i, x j, x k)).2.1 ∧
    onTriple R i j k x k = (R (x i, x j, x k)).2.2 ∧
    ∀ m, m ≠ i → m ≠ j → m ≠ k → onTriple R i j k x m = x m := by
  refine ⟨?_, ?_, ?_, fun m hi hj hk ↦ onTriple_of_ne R i j k m x hi hj hk⟩
  · simp [onTriple, readTriple, hij, hik]
  · simp [onTriple, readTriple, hjk]
  · simp [onTriple, readTriple]

/-- Helper: componentwise evaluation of `onQuadruple` without building large `![...]` literals. -/
private theorem onQuadruple_eval {Y : Type*} (R : Quadruple Y → Quadruple Y)
    (i j k l : Fin 10) (hij : i ≠ j) (hik : i ≠ k) (hil : i ≠ l)
    (hjk : j ≠ k) (hjl : j ≠ l) (hkl : k ≠ l) (x : Fin 10 → Y) :
    onQuadruple R i j k l x i = (R (x i, x j, x k, x l)).1 ∧
    onQuadruple R i j k l x j = (R (x i, x j, x k, x l)).2.1 ∧
    onQuadruple R i j k l x k = (R (x i, x j, x k, x l)).2.2.1 ∧
    onQuadruple R i j k l x l = (R (x i, x j, x k, x l)).2.2.2 ∧
    ∀ m, m ≠ i → m ≠ j → m ≠ k → m ≠ l → onQuadruple R i j k l x m = x m := by
  refine ⟨?_, ?_, ?_, ?_, fun m hi hj hk hl ↦ onQuadruple_of_ne R i j k l m x hi hj hk hl⟩
  · simp [onQuadruple, readQuadruple, hij, hik, hil]
  · simp [onQuadruple, readQuadruple, hjk, hjl]
  · simp [onQuadruple, readQuadruple, hkl]
  · simp [onQuadruple, readQuadruple]

/-- Explicit 6-slot coordinates of `RefactorizationPrinciple.leftPath`. -/
private theorem tetra_left_coords {Y : Type*} (R : Triple Y → Triple Y) (b : Fin 6 → Y) :
    let tA := R (b 0, b 1, b 2)
    let tB := R (tA.1, b 3, b 4)
    let tC := R (tA.2.1, tB.2.1, b 5)
    let tD := R (tA.2.2, tB.2.2, tC.2.2)
    let f := RefactorizationPrinciple.leftPath R b
    f 0 = tB.1 ∧ f 1 = tC.1 ∧ f 2 = tD.1 ∧ f 3 = tC.2.1 ∧ f 4 = tD.2.1 ∧ f 5 = tD.2.2 := by
  intro tA tB tC tD f
  set b1 := RefactorizationPrinciple.step₁₂₃ R b
  set b2 := RefactorizationPrinciple.step₁₂₄ R b1
  set b3 := RefactorizationPrinciple.step₁₃₄ R b2
  obtain ⟨h10, h11, h12, h1o⟩ := onTriple_eval R 0 1 2 (by decide) (by decide) (by decide) b
  obtain ⟨h20, h23, h24, h2o⟩ := onTriple_eval R 0 3 4 (by decide) (by decide) (by decide) b1
  obtain ⟨h31, h33, h35, h3o⟩ := onTriple_eval R 1 3 5 (by decide) (by decide) (by decide) b2
  obtain ⟨h42, h44, h45, h4o⟩ := onTriple_eval R 2 4 5 (by decide) (by decide) (by decide) b3
  have hb13 : b1 3 = b 3 := h1o 3 (by decide) (by decide) (by decide)
  have hb14 : b1 4 = b 4 := h1o 4 (by decide) (by decide) (by decide)
  have hb15 : b1 5 = b 5 := h1o 5 (by decide) (by decide) (by decide)
  have hb21 : b2 1 = tA.2.1 := (h2o 1 (by decide) (by decide) (by decide)).trans h11
  have hb22 : b2 2 = tA.2.2 := (h2o 2 (by decide) (by decide) (by decide)).trans h12
  have hb25 : b2 5 = b 5 := (h2o 5 (by decide) (by decide) (by decide)).trans hb15
  have hb20 : b2 0 = tB.1 := by rw [show b2 0 = _ from h20, show b1 0 = tA.1 from h10, hb13, hb14]
  have hb23 : b2 3 = tB.2.1 := by rw [show b2 3 = _ from h23, show b1 0 = tA.1 from h10, hb13, hb14]
  have hb24 : b2 4 = tB.2.2 := by rw [show b2 4 = _ from h24, show b1 0 = tA.1 from h10, hb13, hb14]
  have hb30 : b3 0 = tB.1 := (h3o 0 (by decide) (by decide) (by decide)).trans hb20
  have hb32 : b3 2 = tA.2.2 := (h3o 2 (by decide) (by decide) (by decide)).trans hb22
  have hb34 : b3 4 = tB.2.2 := (h3o 4 (by decide) (by decide) (by decide)).trans hb24
  have hb31 : b3 1 = tC.1 := by rw [show b3 1 = _ from h31, hb21, hb23, hb25]
  have hb33 : b3 3 = tC.2.1 := by rw [show b3 3 = _ from h33, hb21, hb23, hb25]
  have hb35 : b3 5 = tC.2.2 := by rw [show b3 5 = _ from h35, hb21, hb23, hb25]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact (h4o 0 (by decide) (by decide) (by decide)).trans hb30
  · exact (h4o 1 (by decide) (by decide) (by decide)).trans hb31
  · change onTriple R 2 4 5 b3 2 = tD.1; rw [h42, hb32, hb34, hb35]
  · exact (h4o 3 (by decide) (by decide) (by decide)).trans hb33
  · change onTriple R 2 4 5 b3 4 = tD.2.1; rw [h44, hb32, hb34, hb35]
  · change onTriple R 2 4 5 b3 5 = tD.2.2; rw [h45, hb32, hb34, hb35]

/-- Explicit 6-slot coordinates of `RefactorizationPrinciple.rightPath`. -/
private theorem tetra_right_coords {Y : Type*} (R : Triple Y → Triple Y) (b : Fin 6 → Y) :
    let rD := R (b 2, b 4, b 5)
    let rC := R (b 1, b 3, rD.2.2)
    let rB := R (b 0, rC.2.1, rD.2.1)
    let rA := R (rB.1, rC.1, rD.1)
    let f := RefactorizationPrinciple.rightPath R b
    f 0 = rA.1 ∧ f 1 = rA.2.1 ∧ f 2 = rA.2.2 ∧ f 3 = rB.2.1 ∧ f 4 = rB.2.2 ∧ f 5 = rC.2.2 := by
  intro rD rC rB rA f
  set b1 := RefactorizationPrinciple.step₂₃₄ R b
  set b2 := RefactorizationPrinciple.step₁₃₄ R b1
  set b3 := RefactorizationPrinciple.step₁₂₄ R b2
  obtain ⟨h12, h14, h15, h1o⟩ := onTriple_eval R 2 4 5 (by decide) (by decide) (by decide) b
  obtain ⟨h21, h23, h25, h2o⟩ := onTriple_eval R 1 3 5 (by decide) (by decide) (by decide) b1
  obtain ⟨h30, h33, h34, h3o⟩ := onTriple_eval R 0 3 4 (by decide) (by decide) (by decide) b2
  obtain ⟨h40, h41, h42, h4o⟩ := onTriple_eval R 0 1 2 (by decide) (by decide) (by decide) b3
  have hb10 : b1 0 = b 0 := h1o 0 (by decide) (by decide) (by decide)
  have hb11 : b1 1 = b 1 := h1o 1 (by decide) (by decide) (by decide)
  have hb13 : b1 3 = b 3 := h1o 3 (by decide) (by decide) (by decide)
  have hb20 : b2 0 = b 0 := (h2o 0 (by decide) (by decide) (by decide)).trans hb10
  have hb22 : b2 2 = rD.1 := (h2o 2 (by decide) (by decide) (by decide)).trans h12
  have hb24 : b2 4 = rD.2.1 := (h2o 4 (by decide) (by decide) (by decide)).trans h14
  have hb21 : b2 1 = rC.1 := by rw [show b2 1 = _ from h21, hb11, hb13, show b1 5 = rD.2.2 from h15]
  have hb23 : b2 3 = rC.2.1 := by rw [show b2 3 = _ from h23, hb11, hb13, show b1 5 = rD.2.2 from h15]
  have hb25 : b2 5 = rC.2.2 := by rw [show b2 5 = _ from h25, hb11, hb13, show b1 5 = rD.2.2 from h15]
  have hb31 : b3 1 = rC.1 := (h3o 1 (by decide) (by decide) (by decide)).trans hb21
  have hb32 : b3 2 = rD.1 := (h3o 2 (by decide) (by decide) (by decide)).trans hb22
  have hb35 : b3 5 = rC.2.2 := (h3o 5 (by decide) (by decide) (by decide)).trans hb25
  have hb30 : b3 0 = rB.1 := by rw [show b3 0 = _ from h30, hb20, hb23, hb24]
  have hb33 : b3 3 = rB.2.1 := by rw [show b3 3 = _ from h33, hb20, hb23, hb24]
  have hb34 : b3 4 = rB.2.2 := by rw [show b3 4 = _ from h34, hb20, hb23, hb24]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · change onTriple R 0 1 2 b3 0 = rA.1; rw [h40, hb30, hb31, hb32]
  · change onTriple R 0 1 2 b3 1 = rA.2.1; rw [h41, hb30, hb31, hb32]
  · change onTriple R 0 1 2 b3 2 = rA.2.2; rw [h42, hb30, hb31, hb32]
  · exact (h4o 3 (by decide) (by decide) (by decide)).trans hb33
  · exact (h4o 4 (by decide) (by decide) (by decide)).trans hb34
  · exact (h4o 5 (by decide) (by decide) (by decide)).trans hb35

/-- **Exact Cocycle Equivalence Theorem (abstract commutative-group form):**
for any conserved-`e`, cocycle-equivariant base map `R_B`, the 4-simplex equation for the `ShapeA`
lift `shapeALift R_B e` at a 10-state `s` holds **if and only if** the tetrahedron equation for
`R_B` holds at `baseState s`! In particular, slots `3, 6, 8, 9` agree identically on both paths. -/
theorem conservedE_fourSimplex_iff_tetrahedron
    {R_B : Triple X → Triple X} {e : X → G} (hC : ConservedECocycle R_B e)
    (s : FourSimplex.State X) :
    FourSimplex.leftPath (shapeALift R_B e) s = FourSimplex.rightPath (shapeALift R_B e) s ↔
      RefactorizationPrinciple.leftPath R_B (baseState s) =
        RefactorizationPrinciple.rightPath R_B (baseState s) := by
  let R4 := shapeALift R_B e
  let tA := R_B (s 0, s 1, s 2)
  let tB := R_B (tA.1, s 4, s 5)
  let tC := R_B (tA.2.1, tB.2.1, s 7)
  let tD := R_B (tA.2.2, tB.2.2, tC.2.2)
  let rD := R_B (s 2, s 5, s 7)
  let rC := R_B (s 1, s 4, rD.2.2)
  let rB := R_B (s 0, rC.2.1, rD.2.1)
  let rA := R_B (rB.1, rC.1, rD.1)
  let tE := R_B (s 3, s 6, s 8)
  have he_tA1 : e tA.1 = e (s 0) := hC.e_conserved_1 _ _ _
  have he_tA2 : e tA.2.1 = e (s 1) := hC.e_conserved_2 _ _ _
  have he_tA3 : e tA.2.2 = e (s 2) := hC.e_conserved_3 _ _ _
  have he_tB2 : e tB.2.1 = e (s 4) := hC.e_conserved_2 _ _ _
  have he_tB3 : e tB.2.2 = e (s 5) := hC.e_conserved_3 _ _ _
  have he_rD2 : e rD.2.1 = e (s 5) := hC.e_conserved_2 _ _ _
  have he_rC1 : e rC.1 = e (s 1) := hC.e_conserved_1 _ _ _
  have he_rC2 : e rC.2.1 = e (s 4) := hC.e_conserved_2 _ _ _
  have he_rB1 : e rB.1 = e (s 0) := hC.e_conserved_1 _ _ _
  let g₁ : G := e (s 1) / e (s 0)
  let g₂ : G := e (s 4) / e (s 0)
  have hg12 : g₂ / g₁ = e (s 4) / e (s 1) := div_div_div_cancel_right (e (s 4)) (e (s 1)) (e (s 0))
  -- Evaluate leftPath coordinates of R4 on s
  set s1 := onQuadruple R4 0 1 2 3 s
  set s2 := onQuadruple R4 0 4 5 6 s1
  set s3 := onQuadruple R4 1 4 7 8 s2
  set s4 := onQuadruple R4 2 5 7 9 s3
  set s5 := onQuadruple R4 3 6 8 9 s4
  obtain ⟨a0, a1, a2, a3, ao⟩ := onQuadruple_eval R4 0 1 2 3 (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) s
  obtain ⟨b0, b4, b5, b6, bo⟩ := onQuadruple_eval R4 0 4 5 6 (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) s1
  obtain ⟨c1, c4, c7, c8, co⟩ := onQuadruple_eval R4 1 4 7 8 (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) s2
  obtain ⟨d2, d5, d7, d9, dO⟩ := onQuadruple_eval R4 2 5 7 9 (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) s3
  obtain ⟨e3, e6, e8, e9, eo⟩ := onQuadruple_eval R4 3 6 8 9 (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) s4
  have hs10 : s1 0 = tA.1 := a0; have hs11 : s1 1 = tA.2.1 := a1
  have hs12 : s1 2 = tA.2.2 := a2; have hs13 : s1 3 = g₁ • s 3 := a3
  have hs14 : s1 4 = s 4 := ao 4 (by decide) (by decide) (by decide) (by decide)
  have hs15 : s1 5 = s 5 := ao 5 (by decide) (by decide) (by decide) (by decide)
  have hs16 : s1 6 = s 6 := ao 6 (by decide) (by decide) (by decide) (by decide)
  have hs17 : s1 7 = s 7 := ao 7 (by decide) (by decide) (by decide) (by decide)
  have hs18 : s1 8 = s 8 := ao 8 (by decide) (by decide) (by decide) (by decide)
  have hs19 : s1 9 = s 9 := ao 9 (by decide) (by decide) (by decide) (by decide)
  have hs20 : s2 0 = tB.1 := by simpa [R4, shapeALift, hs10, hs14, hs15] using b0
  have hs21 : s2 1 = tA.2.1 := (bo 1 (by decide) (by decide) (by decide) (by decide)).trans hs11
  have hs22 : s2 2 = tA.2.2 := (bo 2 (by decide) (by decide) (by decide) (by decide)).trans hs12
  have hs23 : s2 3 = g₁ • s 3 := (bo 3 (by decide) (by decide) (by decide) (by decide)).trans hs13
  have hs24 : s2 4 = tB.2.1 := by simpa [R4, shapeALift, hs10, hs14, hs15] using b4
  have hs25 : s2 5 = tB.2.2 := by simpa [R4, shapeALift, hs10, hs14, hs15] using b5
  have hs26 : s2 6 = g₂ • s 6 := by simpa [R4, shapeALift, hs10, hs14, hs16, he_tA1, g₂] using b6
  have hs27 : s2 7 = s 7 := (bo 7 (by decide) (by decide) (by decide) (by decide)).trans hs17
  have hs28 : s2 8 = s 8 := (bo 8 (by decide) (by decide) (by decide) (by decide)).trans hs18
  have hs29 : s2 9 = s 9 := (bo 9 (by decide) (by decide) (by decide) (by decide)).trans hs19
  have hs30 : s3 0 = tB.1 := (co 0 (by decide) (by decide) (by decide) (by decide)).trans hs20
  have hs31 : s3 1 = tC.1 := by simpa [R4, shapeALift, hs21, hs24, hs27] using c1
  have hs32 : s3 2 = tA.2.2 := (co 2 (by decide) (by decide) (by decide) (by decide)).trans hs22
  have hs33 : s3 3 = g₁ • s 3 := (co 3 (by decide) (by decide) (by decide) (by decide)).trans hs23
  have hs34 : s3 4 = tC.2.1 := by simpa [R4, shapeALift, hs21, hs24, hs27] using c4
  have hs35 : s3 5 = tB.2.2 := (co 5 (by decide) (by decide) (by decide) (by decide)).trans hs25
  have hs36 : s3 6 = g₂ • s 6 := (co 6 (by decide) (by decide) (by decide) (by decide)).trans hs26
  have hs37 : s3 7 = tC.2.2 := by simpa [R4, shapeALift, hs21, hs24, hs27] using c7
  have hs38 : s3 8 = (g₂ / g₁) • s 8 := by
    simpa [R4, shapeALift, hs21, hs24, hs28, he_tA2, he_tB2, hg12] using c8
  have hs39 : s3 9 = s 9 := (co 9 (by decide) (by decide) (by decide) (by decide)).trans hs29
  have hs40 : s4 0 = tB.1 := (dO 0 (by decide) (by decide) (by decide) (by decide)).trans hs30
  have hs41 : s4 1 = tC.1 := (dO 1 (by decide) (by decide) (by decide) (by decide)).trans hs31
  have hs42 : s4 2 = tD.1 := by simpa [R4, shapeALift, hs32, hs35, hs37] using d2
  have hs43 : s4 3 = g₁ • s 3 := (dO 3 (by decide) (by decide) (by decide) (by decide)).trans hs33
  have hs44 : s4 4 = tC.2.1 := (dO 4 (by decide) (by decide) (by decide) (by decide)).trans hs34
  have hs45 : s4 5 = tD.2.1 := by simpa [R4, shapeALift, hs32, hs35, hs37] using d5
  have hs46 : s4 6 = g₂ • s 6 := (dO 6 (by decide) (by decide) (by decide) (by decide)).trans hs36
  have hs47 : s4 7 = tD.2.2 := by simpa [R4, shapeALift, hs32, hs35, hs37] using d7
  have hs48 : s4 8 = (g₂ / g₁) • s 8 := (dO 8 (by decide) (by decide) (by decide) (by decide)).trans hs38
  have hs49 : s4 9 = (e (s 5) / e (s 2)) • s 9 := by
    simpa [R4, shapeALift, hs32, hs35, hs39, he_tA3, he_tB3] using d9
  have hE_eq : R_B (g₁ • s 3, g₂ • s 6, (g₂ / g₁) • s 8) =
      (g₁ • tE.1, g₂ • tE.2.1, (g₂ / g₁) • tE.2.2) := hC.equivariant g₁ g₂ (s 3) (s 6) (s 8)
  have hL0 : s5 0 = tB.1 := (eo 0 (by decide) (by decide) (by decide) (by decide)).trans hs40
  have hL1 : s5 1 = tC.1 := (eo 1 (by decide) (by decide) (by decide) (by decide)).trans hs41
  have hL2 : s5 2 = tD.1 := (eo 2 (by decide) (by decide) (by decide) (by decide)).trans hs42
  have hL3 : s5 3 = g₁ • tE.1 := by simpa [R4, shapeALift, hs43, hs46, hs48, hE_eq] using e3
  have hL4 : s5 4 = tC.2.1 := (eo 4 (by decide) (by decide) (by decide) (by decide)).trans hs44
  have hL5 : s5 5 = tD.2.1 := (eo 5 (by decide) (by decide) (by decide) (by decide)).trans hs45
  have hL6 : s5 6 = g₂ • tE.2.1 := by simpa [R4, shapeALift, hs43, hs46, hs48, hE_eq] using e6
  have hL7 : s5 7 = tD.2.2 := (eo 7 (by decide) (by decide) (by decide) (by decide)).trans hs47
  have hL8 : s5 8 = (g₂ / g₁) • tE.2.2 := by simpa [R4, shapeALift, hs43, hs46, hs48, hE_eq] using e8
  have hL9 : s5 9 = (e (s 6) / e (s 3) * (e (s 5) / e (s 2))) • s 9 := by
    simpa [R4, shapeALift, hs43, hs46, hs49, hC.e_smul, mul_smul] using e9
  -- Evaluate rightPath coordinates of R4 on s
  set u1 := onQuadruple R4 3 6 8 9 s
  set u2 := onQuadruple R4 2 5 7 9 u1
  set u3 := onQuadruple R4 1 4 7 8 u2
  set u4 := onQuadruple R4 0 4 5 6 u3
  set u5 := onQuadruple R4 0 1 2 3 u4
  obtain ⟨re3, re6, re8, re9, reo⟩ := onQuadruple_eval R4 3 6 8 9 (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) s
  obtain ⟨rd2, rd5, rd7, rd9, rdo⟩ := onQuadruple_eval R4 2 5 7 9 (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) u1
  obtain ⟨rc1, rc4, rc7, rc8, rco⟩ := onQuadruple_eval R4 1 4 7 8 (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) u2
  obtain ⟨rb0, rb4, rb5, rb6, rbo⟩ := onQuadruple_eval R4 0 4 5 6 (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) u3
  obtain ⟨ra0, ra1, ra2, ra3, rao⟩ := onQuadruple_eval R4 0 1 2 3 (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) u4
  have hu10 : u1 0 = s 0 := reo 0 (by decide) (by decide) (by decide) (by decide)
  have hu11 : u1 1 = s 1 := reo 1 (by decide) (by decide) (by decide) (by decide)
  have hu12 : u1 2 = s 2 := reo 2 (by decide) (by decide) (by decide) (by decide)
  have hu13 : u1 3 = tE.1 := re3
  have hu14 : u1 4 = s 4 := reo 4 (by decide) (by decide) (by decide) (by decide)
  have hu15 : u1 5 = s 5 := reo 5 (by decide) (by decide) (by decide) (by decide)
  have hu16 : u1 6 = tE.2.1 := re6
  have hu17 : u1 7 = s 7 := reo 7 (by decide) (by decide) (by decide) (by decide)
  have hu18 : u1 8 = tE.2.2 := re8
  have hu19 : u1 9 = (e (s 6) / e (s 3)) • s 9 := re9
  have hu20 : u2 0 = s 0 := (rdo 0 (by decide) (by decide) (by decide) (by decide)).trans hu10
  have hu21 : u2 1 = s 1 := (rdo 1 (by decide) (by decide) (by decide) (by decide)).trans hu11
  have hu22 : u2 2 = rD.1 := by simpa [R4, shapeALift, hu12, hu15, hu17] using rd2
  have hu23 : u2 3 = tE.1 := (rdo 3 (by decide) (by decide) (by decide) (by decide)).trans hu13
  have hu24 : u2 4 = s 4 := (rdo 4 (by decide) (by decide) (by decide) (by decide)).trans hu14
  have hu25 : u2 5 = rD.2.1 := by simpa [R4, shapeALift, hu12, hu15, hu17] using rd5
  have hu26 : u2 6 = tE.2.1 := (rdo 6 (by decide) (by decide) (by decide) (by decide)).trans hu16
  have hu27 : u2 7 = rD.2.2 := by simpa [R4, shapeALift, hu12, hu15, hu17] using rd7
  have hu28 : u2 8 = tE.2.2 := (rdo 8 (by decide) (by decide) (by decide) (by decide)).trans hu18
  have hu29 : u2 9 = (e (s 5) / e (s 2) * (e (s 6) / e (s 3))) • s 9 := by
    simpa [R4, shapeALift, hu12, hu15, hu19, mul_smul] using rd9
  have hu30 : u3 0 = s 0 := (rco 0 (by decide) (by decide) (by decide) (by decide)).trans hu20
  have hu31 : u3 1 = rC.1 := by simpa [R4, shapeALift, hu21, hu24, hu27] using rc1
  have hu32 : u3 2 = rD.1 := (rco 2 (by decide) (by decide) (by decide) (by decide)).trans hu22
  have hu33 : u3 3 = tE.1 := (rco 3 (by decide) (by decide) (by decide) (by decide)).trans hu23
  have hu34 : u3 4 = rC.2.1 := by simpa [R4, shapeALift, hu21, hu24, hu27] using rc4
  have hu35 : u3 5 = rD.2.1 := (rco 5 (by decide) (by decide) (by decide) (by decide)).trans hu25
  have hu36 : u3 6 = tE.2.1 := (rco 6 (by decide) (by decide) (by decide) (by decide)).trans hu26
  have hu37 : u3 7 = rC.2.2 := by simpa [R4, shapeALift, hu21, hu24, hu27] using rc7
  have hu38 : u3 8 = (g₂ / g₁) • tE.2.2 := by
    simpa [R4, shapeALift, hu21, hu24, hu28, hg12] using rc8
  have hu39 : u3 9 = (e (s 5) / e (s 2) * (e (s 6) / e (s 3))) • s 9 :=
    (rco 9 (by decide) (by decide) (by decide) (by decide)).trans hu29
  have hu40 : u4 0 = rB.1 := by simpa [R4, shapeALift, hu30, hu34, hu35] using rb0
  have hu41 : u4 1 = rC.1 := (rbo 1 (by decide) (by decide) (by decide) (by decide)).trans hu31
  have hu42 : u4 2 = rD.1 := (rbo 2 (by decide) (by decide) (by decide) (by decide)).trans hu32
  have hu43 : u4 3 = tE.1 := (rbo 3 (by decide) (by decide) (by decide) (by decide)).trans hu33
  have hu44 : u4 4 = rB.2.1 := by simpa [R4, shapeALift, hu30, hu34, hu35] using rb4
  have hu45 : u4 5 = rB.2.2 := by simpa [R4, shapeALift, hu30, hu34, hu35] using rb5
  have hu46 : u4 6 = g₂ • tE.2.1 := by
    simpa [R4, shapeALift, hu30, hu34, hu36, he_rC2, g₂] using rb6
  have hu47 : u4 7 = rC.2.2 := (rbo 7 (by decide) (by decide) (by decide) (by decide)).trans hu37
  have hu48 : u4 8 = (g₂ / g₁) • tE.2.2 :=
    (rbo 8 (by decide) (by decide) (by decide) (by decide)).trans hu38
  have hu49 : u4 9 = (e (s 5) / e (s 2) * (e (s 6) / e (s 3))) • s 9 :=
    (rbo 9 (by decide) (by decide) (by decide) (by decide)).trans hu39
  have hR0 : u5 0 = rA.1 := by simpa [R4, shapeALift, hu40, hu41, hu42] using ra0
  have hR1 : u5 1 = rA.2.1 := by simpa [R4, shapeALift, hu40, hu41, hu42] using ra1
  have hR2 : u5 2 = rA.2.2 := by simpa [R4, shapeALift, hu40, hu41, hu42] using ra2
  have hR3 : u5 3 = g₁ • tE.1 := by
    simpa [R4, shapeALift, hu40, hu41, hu43, he_rB1, he_rC1, g₁] using ra3
  have hR4 : u5 4 = rB.2.1 := (rao 4 (by decide) (by decide) (by decide) (by decide)).trans hu44
  have hR5 : u5 5 = rB.2.2 := (rao 5 (by decide) (by decide) (by decide) (by decide)).trans hu45
  have hR6 : u5 6 = g₂ • tE.2.1 := (rao 6 (by decide) (by decide) (by decide) (by decide)).trans hu46
  have hR7 : u5 7 = rC.2.2 := (rao 7 (by decide) (by decide) (by decide) (by decide)).trans hu47
  have hR8 : u5 8 = (g₂ / g₁) • tE.2.2 :=
    (rao 8 (by decide) (by decide) (by decide) (by decide)).trans hu48
  have hR9 : u5 9 = (e (s 5) / e (s 2) * (e (s 6) / e (s 3))) • s 9 :=
    (rao 9 (by decide) (by decide) (by decide) (by decide)).trans hu49
  obtain ⟨hbL0, hbL1, hbL2, hbL3, hbL4, hbL5⟩ := tetra_left_coords R_B (baseState s)
  obtain ⟨hbR0, hbR1, hbR2, hbR3, hbR4, hbR5⟩ := tetra_right_coords R_B (baseState s)
  have hbL0' : RefactorizationPrinciple.leftPath R_B (baseState s) 0 = tB.1 := hbL0
  have hbL1' : RefactorizationPrinciple.leftPath R_B (baseState s) 1 = tC.1 := hbL1
  have hbL2' : RefactorizationPrinciple.leftPath R_B (baseState s) 2 = tD.1 := hbL2
  have hbL3' : RefactorizationPrinciple.leftPath R_B (baseState s) 3 = tC.2.1 := hbL3
  have hbL4' : RefactorizationPrinciple.leftPath R_B (baseState s) 4 = tD.2.1 := hbL4
  have hbL5' : RefactorizationPrinciple.leftPath R_B (baseState s) 5 = tD.2.2 := hbL5
  have hbR0' : RefactorizationPrinciple.rightPath R_B (baseState s) 0 = rA.1 := hbR0
  have hbR1' : RefactorizationPrinciple.rightPath R_B (baseState s) 1 = rA.2.1 := hbR1
  have hbR2' : RefactorizationPrinciple.rightPath R_B (baseState s) 2 = rA.2.2 := hbR2
  have hbR3' : RefactorizationPrinciple.rightPath R_B (baseState s) 3 = rB.2.1 := hbR3
  have hbR4' : RefactorizationPrinciple.rightPath R_B (baseState s) 4 = rB.2.2 := hbR4
  have hbR5' : RefactorizationPrinciple.rightPath R_B (baseState s) 5 = rC.2.2 := hbR5
  have hcomm : e (s 6) / e (s 3) * (e (s 5) / e (s 2)) = e (s 5) / e (s 2) * (e (s 6) / e (s 3)) :=
    mul_comm _ _
  constructor
  · intro h
    funext i; fin_cases i
    · change RefactorizationPrinciple.leftPath R_B (baseState s) 0 =
        RefactorizationPrinciple.rightPath R_B (baseState s) 0
      rw [hbL0', hbR0']; exact hL0.symm.trans ((congrFun h 0).trans hR0)
    · change RefactorizationPrinciple.leftPath R_B (baseState s) 1 =
        RefactorizationPrinciple.rightPath R_B (baseState s) 1
      rw [hbL1', hbR1']; exact hL1.symm.trans ((congrFun h 1).trans hR1)
    · change RefactorizationPrinciple.leftPath R_B (baseState s) 2 =
        RefactorizationPrinciple.rightPath R_B (baseState s) 2
      rw [hbL2', hbR2']; exact hL2.symm.trans ((congrFun h 2).trans hR2)
    · change RefactorizationPrinciple.leftPath R_B (baseState s) 3 =
        RefactorizationPrinciple.rightPath R_B (baseState s) 3
      rw [hbL3', hbR3']; exact hL4.symm.trans ((congrFun h 4).trans hR4)
    · change RefactorizationPrinciple.leftPath R_B (baseState s) 4 =
        RefactorizationPrinciple.rightPath R_B (baseState s) 4
      rw [hbL4', hbR4']; exact hL5.symm.trans ((congrFun h 5).trans hR5)
    · change RefactorizationPrinciple.leftPath R_B (baseState s) 5 =
        RefactorizationPrinciple.rightPath R_B (baseState s) 5
      rw [hbL5', hbR5']; exact hL7.symm.trans ((congrFun h 7).trans hR7)
  · intro h
    funext i; fin_cases i
    · change s5 0 = u5 0; rw [hL0, hR0, ← hbL0', ← hbR0']; exact congrFun h 0
    · change s5 1 = u5 1; rw [hL1, hR1, ← hbL1', ← hbR1']; exact congrFun h 1
    · change s5 2 = u5 2; rw [hL2, hR2, ← hbL2', ← hbR2']; exact congrFun h 2
    · change s5 3 = u5 3; rw [hL3, hR3]
    · change s5 4 = u5 4; rw [hL4, hR4, ← hbL3', ← hbR3']; exact congrFun h 3
    · change s5 5 = u5 5; rw [hL5, hR5, ← hbL4', ← hbR4']; exact congrFun h 4
    · change s5 6 = u5 6; rw [hL6, hR6]
    · change s5 7 = u5 7; rw [hL7, hR7, ← hbL5', ← hbR5']; exact congrFun h 5
    · change s5 8 = u5 8; rw [hL8, hR8]
    · change s5 9 = u5 9; rw [hL9, hR9, hcomm]

end AbstractCocycle

/-! ### Part 3: Field Specialization and `LocalEquation4` Bridge -/

section FieldSpecialization

variable {K X : Type*} [Field K]

/-- Field-level `ShapeA` conserved-`e` lift using an action `act : K → X → X` (e.g. `conjDiag`). -/
def shapeALiftField (R_B : Triple X → Triple X) (e : X → K) (act : K → X → X) :
    Quadruple X → Quadruple X :=
  fun q ↦
    let out := R_B (q.1, q.2.1, q.2.2.1)
    (out.1, out.2.1, out.2.2, act (e q.2.1 / e q.1) q.2.2.2)

/-- **Exact bridge from conserved-`e` `LocalEquation B` to `LocalEquation4`:**
for any `ShapeA` family `L(p) = [[B(p), 0], [0, e(p)]]`, if `R_B` solves `LocalEquation B` and
conserves `e` on `(x, y, z)` (with `e x ≠ 0, e y ≠ 0`), and `act` acts on `B` by `conjDiag` while
preserving `e`, then `shapeALiftField R_B e act` solves `LocalEquation4 L`. -/
theorem shapeA_conservedE_lift_localEquation4
    (L : X → Matrix (Fin 3) (Fin 3) K) (hA : ∀ p, IsShapeA (L p))
    (R_B : Triple X → Triple X) (act : K → X → X)
    (hB_act : ∀ l p, l ≠ 0 → topLeft (L (act l p)) = conjDiag l (topLeft (L p)))
    (he_act : ∀ l p, l ≠ 0 → L (act l p) 2 2 = L p 2 2)
    (q : Quadruple X)
    (hx : L q.1 2 2 ≠ 0) (hy : L q.2.1 2 2 ≠ 0)
    (h3 : LocalEquation (fun p ↦ topLeft (L p)) (q.1, q.2.1, q.2.2.1) (R_B (q.1, q.2.1, q.2.2.1)))
    (he1 : L (R_B (q.1, q.2.1, q.2.2.1)).1 2 2 = L q.1 2 2)
    (he2 : L (R_B (q.1, q.2.1, q.2.2.1)).2.1 2 2 = L q.2.1 2 2)
    (he3 : L (R_B (q.1, q.2.1, q.2.2.1)).2.2 2 2 = L q.2.2.1 2 2) :
    LocalEquation4 L q (shapeALiftField R_B (fun p ↦ L p 2 2) act q) := by
  rw [shapeA_localEquation4_iff _ hA]
  have hlam : L q.2.1 2 2 / L q.1 2 2 ≠ 0 := div_ne_zero hy hx
  have htop := hB_act (L q.2.1 2 2 / L q.1 2 2) q.2.2.2 hlam
  have h00 := congrFun (congrFun htop 0) 0
  have h01 := congrFun (congrFun htop 0) 1
  have h10 := congrFun (congrFun htop 1) 0
  have h11 := congrFun (congrFun htop 1) 1
  simp only [topLeft, conjDiag, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val,
    Matrix.empty_val', Matrix.cons_val_fin_one] at h00 h01 h10 h11
  refine ⟨h3, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [shapeALiftField, he1, h00]
  · simp only [shapeALiftField, he1, h01]
    field_simp [hx]
  · simp only [shapeALiftField, he2, h10]
    field_simp [hx, hy]
  · simp only [shapeALiftField, he2, h11]
  · simp only [shapeALiftField, he3, he_act _ _ hlam]

/-- **Field-level Exact Cocycle Equivalence Theorem:**
over any field `K`, for any `act : K → X → X` forming a multiplicative action of `Kˣ` on `X`,
any `e : X → K` nonvanishing on `s : Fin 10 → X`, and any conserved-`e` cocycle-equivariant `R_B`,
`FourSimplex.leftPath (shapeALiftField R_B e act) s = FourSimplex.rightPath (shapeALiftField R_B e act) s`
**if and only if** `RefactorizationPrinciple.leftPath R_B (baseState s) = RefactorizationPrinciple.rightPath R_B (baseState s)`. -/
theorem conservedE_fourSimplex_iff_tetrahedron_field
    {R_B : Triple X → Triple X} {e : X → K} {act : K → X → X}
    (hact_one : ∀ x, act 1 x = x)
    (hact_mul : ∀ l₁ l₂ x, l₁ ≠ 0 → l₂ ≠ 0 → act (l₁ * l₂) x = act l₁ (act l₂ x))
    (he_con1 : ∀ x y z, e (R_B (x, y, z)).1 = e x)
    (he_con2 : ∀ x y z, e (R_B (x, y, z)).2.1 = e y)
    (he_con3 : ∀ x y z, e (R_B (x, y, z)).2.2 = e z)
    (he_act : ∀ l x, l ≠ 0 → e (act l x) = e x)
    (heq : ∀ l₁ l₂ x y z, l₁ ≠ 0 → l₂ ≠ 0 →
      R_B (act l₁ x, act l₂ y, act (l₂ / l₁) z) =
        (act l₁ (R_B (x, y, z)).1, act l₂ (R_B (x, y, z)).2.1, act (l₂ / l₁) (R_B (x, y, z)).2.2))
    (s : FourSimplex.State X) (hs : ∀ i : Fin 10, e (s i) ≠ 0) :
    FourSimplex.leftPath (shapeALiftField R_B e act) s =
        FourSimplex.rightPath (shapeALiftField R_B e act) s ↔
      RefactorizationPrinciple.leftPath R_B (baseState s) =
        RefactorizationPrinciple.rightPath R_B (baseState s) := by
  let instAct : MulAction Kˣ X :=
    { smul := fun l x ↦ act (l : K) x
      one_smul := hact_one
      mul_smul := fun l₁ l₂ x ↦ hact_mul l₁ l₂ x l₁.ne_zero l₂.ne_zero }
  classical
  let eU : X → Kˣ := fun x ↦ if h : e x ≠ 0 then Units.mk0 (e x) h else 1
  have heU_val : ∀ x, e x ≠ 0 → (eU x : K) = e x := fun x hx ↦ by simp [eU, hx]
  have hC : @ConservedECocycle Kˣ X _ instAct R_B eU :=
    { e_conserved_1 := fun x y z ↦ by simp [eU, he_con1]
      e_conserved_2 := fun x y z ↦ by simp [eU, he_con2]
      e_conserved_3 := fun x y z ↦ by simp [eU, he_con3]
      e_smul := fun g x ↦ by
        change eU (act (g : K) x) = eU x
        simp [eU, he_act _ _ g.ne_zero]
      equivariant := fun g₁ g₂ x y z ↦ by
        change R_B (act (g₁ : K) x, act (g₂ : K) y, act ((g₂ / g₁ : Kˣ) : K) z) =
          (act (g₁ : K) (R_B (x, y, z)).1, act (g₂ : K) (R_B (x, y, z)).2.1,
            act ((g₂ / g₁ : Kˣ) : K) (R_B (x, y, z)).2.2)
        rw [Units.val_div_eq_div_val]
        exact heq g₁ g₂ x y z g₁.ne_zero g₂.ne_zero }
  let liftU := @shapeALift Kˣ X _ instAct R_B eU
  have hstep_agree : ∀ (st : FourSimplex.State X) (i j k l : Fin 10),
      (∀ m, e (st m) ≠ 0) →
      onQuadruple (shapeALiftField R_B e act) i j k l st =
        onQuadruple liftU i j k l st ∧
      (∀ m, e (onQuadruple liftU i j k l st m) ≠ 0) := by
    intro st i j k l hst
    have hdiv : ((eU (st j) / eU (st i) : Kˣ) : K) = e (st j) / e (st i) := by
      rw [Units.val_div_eq_div_val, heU_val _ (hst j), heU_val _ (hst i)]
    have hqeq : shapeALiftField R_B e act (readQuadruple st i j k l) =
        liftU (readQuadruple st i j k l) := by
      change (let out := R_B (st i, st j, st k)
              (out.1, out.2.1, out.2.2, act (e (st j) / e (st i)) (st l))) =
             (let out := R_B (st i, st j, st k)
              (out.1, out.2.1, out.2.2, act ((eU (st j) / eU (st i) : Kˣ) : K) (st l)))
      rw [hdiv]
    refine ⟨by simp only [onQuadruple, hqeq], fun m ↦ ?_⟩
    simp only [onQuadruple]
    by_cases hml : m = l
    · subst hml; simp only [Function.update_self]
      change e (act ((eU (st j) / eU (st i) : Kˣ) : K) (st m)) ≠ 0
      rw [he_act _ _ (Units.ne_zero _)]; exact hst m
    · rw [Function.update_of_ne hml]
      by_cases hmk : m = k
      · subst hmk; simp only [Function.update_self]
        change e (R_B (st i, st j, st m)).2.2 ≠ 0
        rw [he_con3]; exact hst m
      · rw [Function.update_of_ne hmk]
        by_cases hmj : m = j
        · subst hmj; simp only [Function.update_self]
          change e (R_B (st i, st m, st k)).2.1 ≠ 0
          rw [he_con2]; exact hst m
        · rw [Function.update_of_ne hmj]
          by_cases hmi : m = i
          · subst hmi; simp only [Function.update_self]
            change e (R_B (st m, st j, st k)).1 ≠ 0
            rw [he_con1]; exact hst m
          · rw [Function.update_of_ne hmi]; exact hst m
  have hL_eq : FourSimplex.leftPath (shapeALiftField R_B e act) s =
      FourSimplex.leftPath liftU s := by
    simp only [FourSimplex.leftPath, FourSimplex.stepA, FourSimplex.stepB, FourSimplex.stepC,
      FourSimplex.stepD, FourSimplex.stepE]
    obtain ⟨h1, hs1⟩ := hstep_agree s 0 1 2 3 hs
    rw [h1]
    obtain ⟨h2, hs2⟩ := hstep_agree _ 0 4 5 6 hs1
    rw [h2]
    obtain ⟨h3, hs3⟩ := hstep_agree _ 1 4 7 8 hs2
    rw [h3]
    obtain ⟨h4, hs4⟩ := hstep_agree _ 2 5 7 9 hs3
    rw [h4]
    exact (hstep_agree _ 3 6 8 9 hs4).1
  have hR_eq : FourSimplex.rightPath (shapeALiftField R_B e act) s =
      FourSimplex.rightPath liftU s := by
    simp only [FourSimplex.rightPath, FourSimplex.stepA, FourSimplex.stepB, FourSimplex.stepC,
      FourSimplex.stepD, FourSimplex.stepE]
    obtain ⟨h1, hs1⟩ := hstep_agree s 3 6 8 9 hs
    rw [h1]
    obtain ⟨h2, hs2⟩ := hstep_agree _ 2 5 7 9 hs1
    rw [h2]
    obtain ⟨h3, hs3⟩ := hstep_agree _ 1 4 7 8 hs2
    rw [h3]
    obtain ⟨h4, hs4⟩ := hstep_agree _ 0 4 5 6 hs3
    rw [h4]
    exact (hstep_agree _ 0 1 2 3 hs4).1
  rw [hL_eq, hR_eq]
  exact @conservedE_fourSimplex_iff_tetrahedron Kˣ X _ instAct R_B eU hC s

end FieldSpecialization

/-! ### Part 4: Universal Instantiation on `[[a, 0, 0], [c, g(a), 0], [0, 0, h(a)]]` -/

section LowerTriConserved

variable {K : Type*} [Field K]

/-- The lower-triangular `ShapeA` block `[[a, 0, 0], [c, g(a), 0], [0, 0, h(a)]]` for arbitrary
functions `g, h : K → K`. -/
def lowerTriBlock (g h : K → K) (p : K × K) : Matrix (Fin 3) (Fin 3) K :=
  !![p.1, 0, 0; p.2, g p.1, 0; 0, 0, h p.1]

theorem lowerTriBlock_isShapeA (g h : K → K) (p : K × K) : IsShapeA (lowerTriBlock g h p) := by
  simp [IsShapeA, lowerTriBlock]

/-- Base `2 × 2` triple map for `B(a, c) = [[a, 0], [c, g(a)]]`:
- `u = (x.1, x.2 * z.1 / y.1)`
- `v = (y.1, z.2 * x.2 + g z.1 * y.2 * x.1)`
- `w = (z.1, z.2 * g x.1 / g y.1)`. -/
def lowerTriBase (g : K → K) : Triple (K × K) → Triple (K × K) :=
  fun q ↦
    let x := q.1; let y := q.2.1; let z := q.2.2
    ((x.1, x.2 * z.1 / y.1),
     (y.1, z.2 * x.2 + g z.1 * y.2 * x.1),
     (z.1, z.2 * g x.1 / g y.1))

/-- Action of `l : K` on `(a, c)` matching `conjDiag l [[a, 0], [c, g(a)]] = [[a, 0], [l⁻¹ c, g(a)]]`. -/
def lowerTriAct (l : K) (p : K × K) : K × K := (p.1, l⁻¹ * p.2)

/-- The conserved-`a` `ShapeA` lift for `[[a, 0, 0], [c, g(a), 0], [0, 0, h(a)]]`. -/
def lowerTriLift (g h : K → K) : Quadruple (K × K) → Quadruple (K × K) :=
  shapeALiftField (lowerTriBase g) (fun p ↦ h p.1) lowerTriAct

theorem lowerTriBase_localEquation (g : K → K) {x y z : K × K}
    (hy : y.1 ≠ 0) (hgy : g y.1 ≠ 0) :
    LocalEquation (fun p ↦ topLeft (lowerTriBlock g (fun _ ↦ 1) p)) (x, y, z)
      (lowerTriBase g (x, y, z)) := by
  simp only [LocalEquation]
  ext i j
  fin_cases i <;> fin_cases j <;>
    (simp [emb12, emb13, emb23, topLeft, lowerTriBlock, lowerTriBase, Matrix.mul_apply,
      Fin.sum_univ_three]; try (field_simp [hy, hgy]; try ring))

/-- `lowerTriBase g` is cocycle-equivariant under `lowerTriAct` for every `g : K → K`. -/
theorem lowerTriBase_equivariant (g : K → K) {l₁ l₂ : K} (hl₁ : l₁ ≠ 0) (hl₂ : l₂ ≠ 0)
    (x y z : K × K) :
    lowerTriBase g (lowerTriAct l₁ x, lowerTriAct l₂ y, lowerTriAct (l₂ / l₁) z) =
      (lowerTriAct l₁ (lowerTriBase g (x, y, z)).1,
       lowerTriAct l₂ (lowerTriBase g (x, y, z)).2.1,
       lowerTriAct (l₂ / l₁) (lowerTriBase g (x, y, z)).2.2) := by
  simp only [lowerTriBase, lowerTriAct, Prod.mk.injEq, true_and]
  refine ⟨?_, ?_, ?_⟩ <;> (field_simp [hl₁, hl₂]; try ring)

/-- `lowerTriBase g` satisfies the functional tetrahedron equation whenever all `a` and `g a`
values are nonzero! -/
theorem lowerTriBase_tetrahedron (g : K → K) (b : RefactorizationPrinciple.State (K × K))
    (ha : ∀ i : Fin 6, (b i).1 ≠ 0) (hg : ∀ i : Fin 6, g (b i).1 ≠ 0) :
    RefactorizationPrinciple.leftPath (lowerTriBase g) b =
      RefactorizationPrinciple.rightPath (lowerTriBase g) b := by
  have ha1 := ha 1; have ha3 := ha 3; have ha4 := ha 4
  have hg1 := hg 1; have hg3 := hg 3; have hg4 := hg 4
  obtain ⟨hL0, hL1, hL2, hL3, hL4, hL5⟩ := tetra_left_coords (lowerTriBase g) b
  obtain ⟨hR0, hR1, hR2, hR3, hR4, hR5⟩ := tetra_right_coords (lowerTriBase g) b
  funext i; fin_cases i
  · change RefactorizationPrinciple.leftPath (lowerTriBase g) b 0 =
      RefactorizationPrinciple.rightPath (lowerTriBase g) b 0
    rw [hL0, hR0]; simp only [lowerTriBase, Prod.mk.injEq, true_and]; field_simp [ha1, ha3]
  · change RefactorizationPrinciple.leftPath (lowerTriBase g) b 1 =
      RefactorizationPrinciple.rightPath (lowerTriBase g) b 1
    rw [hL1, hR1]; simp only [lowerTriBase, Prod.mk.injEq, true_and]; field_simp [ha3, ha4]
  · change RefactorizationPrinciple.leftPath (lowerTriBase g) b 2 =
      RefactorizationPrinciple.rightPath (lowerTriBase g) b 2
    rw [hL2, hR2]; simp only [lowerTriBase, Prod.mk.injEq, true_and]; field_simp [ha4, hg1]
  · change RefactorizationPrinciple.leftPath (lowerTriBase g) b 3 =
      RefactorizationPrinciple.rightPath (lowerTriBase g) b 3
    rw [hL3, hR3]; simp only [lowerTriBase, Prod.mk.injEq, true_and]; field_simp [ha1, hg4]; ring
  · change RefactorizationPrinciple.leftPath (lowerTriBase g) b 4 =
      RefactorizationPrinciple.rightPath (lowerTriBase g) b 4
    rw [hL4, hR4]; simp only [lowerTriBase, Prod.mk.injEq, true_and]; field_simp [hg1, hg3]
  · change RefactorizationPrinciple.leftPath (lowerTriBase g) b 5 =
      RefactorizationPrinciple.rightPath (lowerTriBase g) b 5
    rw [hL5, hR5]; simp only [lowerTriBase, Prod.mk.injEq, true_and]; field_simp [hg3, hg4]

/-- `lowerTriLift g h` solves `LocalEquation4` for `[[a, 0, 0], [c, g(a), 0], [0, 0, h(a)]]`
whenever `y.1, g y.1, h x.1, h y.1 ≠ 0`. -/
theorem lowerTriLift_localEquation4 (g h : K → K) (q : Quadruple (K × K))
    (hy : q.2.1.1 ≠ 0) (hgy : g q.2.1.1 ≠ 0) (hhx : h q.1.1 ≠ 0) (hhy : h q.2.1.1 ≠ 0) :
    LocalEquation4 (lowerTriBlock g h) q (lowerTriLift g h q) := by
  have htop_eq : (fun p ↦ topLeft (lowerTriBlock g h p)) =
      (fun p ↦ topLeft (lowerTriBlock g (fun _ ↦ 1) p)) := by
    funext p; ext i j; fin_cases i <;> fin_cases j <;> simp [topLeft, lowerTriBlock]
  have h3 : LocalEquation (fun p ↦ topLeft (lowerTriBlock g h p))
      (q.1, q.2.1, q.2.2.1) (lowerTriBase g (q.1, q.2.1, q.2.2.1)) := by
    rw [htop_eq]; exact lowerTriBase_localEquation g hy hgy
  have he_eq : (fun p ↦ lowerTriBlock g h p 2 2) = fun p ↦ h p.1 := funext fun p ↦ by
    simp [lowerTriBlock]
  have hmain := shapeA_conservedE_lift_localEquation4 (lowerTriBlock g h)
    (lowerTriBlock_isShapeA g h) (lowerTriBase g) lowerTriAct
    (fun l p _ ↦ by ext i j; fin_cases i <;> fin_cases j <;> simp [topLeft, lowerTriBlock, lowerTriAct, conjDiag])
    (fun l p _ ↦ by simp [lowerTriBlock, lowerTriAct])
    q (by simpa [lowerTriBlock] using hhx) (by simpa [lowerTriBlock] using hhy) h3
    (by simp [lowerTriBlock, lowerTriBase])
    (by simp [lowerTriBlock, lowerTriBase])
    (by simp [lowerTriBlock, lowerTriBase])
  simpa [lowerTriLift, he_eq] using hmain

/-- **Every conserved-`a` lower-triangular `ShapeA` lift satisfies the 4-simplex equation:**
for **arbitrary** functions `g, h : K → K` over **any** field `K`, on every 10-state `s` with
all `a_i ≠ 0`, `g a_i ≠ 0`, `h a_i ≠ 0`, `lowerTriLift g h` automatically satisfies the functional
4-simplex equation (an immediate corollary of `conservedE_fourSimplex_iff_tetrahedron_field`)! -/
theorem lowerTriLift_fourSimplex (g h : K → K) (s : FourSimplex.State (K × K))
    (ha : ∀ i : Fin 10, (s i).1 ≠ 0) (hg : ∀ i : Fin 10, g (s i).1 ≠ 0)
    (hh : ∀ i : Fin 10, h (s i).1 ≠ 0) :
    FourSimplex.leftPath (lowerTriLift g h) s = FourSimplex.rightPath (lowerTriLift g h) s := by
  have hiff := conservedE_fourSimplex_iff_tetrahedron_field
    (R_B := lowerTriBase g) (e := fun p ↦ h p.1) (act := lowerTriAct)
    (hact_one := fun p ↦ by simp [lowerTriAct])
    (hact_mul := fun l₁ l₂ p _ _ ↦ by simp [lowerTriAct]; ring)
    (he_con1 := fun _ _ _ ↦ rfl)
    (he_con2 := fun _ _ _ ↦ rfl)
    (he_con3 := fun _ _ _ ↦ rfl)
    (he_act := fun _ _ _ ↦ rfl)
    (heq := fun l₁ l₂ x y z hl₁ hl₂ ↦ lowerTriBase_equivariant g hl₁ hl₂ x y z)
    s hh
  exact hiff.mpr (lowerTriBase_tetrahedron g (baseState s) (fun i ↦ ha (baseIdx i))
    (fun i ↦ hg (baseIdx i)))

end LowerTriConserved

end IntegrableSystems.Simplex.OP6HigherN.ShapeACocycle
