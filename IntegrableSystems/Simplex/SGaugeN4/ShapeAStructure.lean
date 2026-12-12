module

public import IntegrableSystems.Simplex.SGaugeN4.ZeroPatternClassification
public import IntegrableSystems.Simplex.TGL2Birational.Generic
public import Mathlib.FieldTheory.IsAlgClosed.Basic

/-!
# Structural analysis and obstructions inside `ShapeA` and `ShapeA'` at `N = 4`

Combined with `ZeroPatternClassification.lean` (which proves that every non-constant invertible
polynomial family with generically existing outputs and inputs lies in `ShapeA` or `ShapeA'`),
this file establishes the exact block decomposition and structural obstructions inside `ShapeA`:

1. **Exact block decomposition (`shapeA_localEquation4_iff`, `shapeA'_localEquation4_iff`):**
   for any `ShapeA` family `L = [[B, 0], [0, e]]`, `LocalEquation4 L (x, y, z, t) (u, v, w, r)`
   holds **if and only if**:
   - **(Block `{0, 1, 3}`):** `LocalEquation B (x, y, z) (u, v, w)` (the `3 × 3` local Yang–Baxter
     equation on the upper-left `2 × 2` blocks, completely independent of `t` and `r`); AND
   - **(Block `{2, 4, 5}`):**
     `e u * a r = e x * a t`, `e u * b r = e y * b t`, `e v * c r = e x * c t`,
     `e v * d r = e y * d t`, and `e w * e r = e z * e t`.
   The mirror `shapeA'_localEquation4_iff` decomposes `ShapeA'` into blocks `{3, 4, 5}` and
   `{0, 1, 2}`.
2. **No independent `(2, 2)` coordinate (`shapeA_independent_e_scaling`,
   `shapeA_independent_e_not_unique`):** if `e` is an independent coordinate (`L(p, e) = [[B(p), 0], [0, e]]`),
   scaling `(e_w, e_r) ↦ (λ e_w, λ⁻¹ e_r)` for every `λ ≠ 0` preserves `LocalEquation4`, so generic
   uniqueness of outputs fails over every field with `∃ λ ≠ 0, λ ≠ 1` (in particular every field of
   characteristic zero).
3. **Linear birational `2 × 2` rigidity (`shapeA_tgl2_forces_const_e`):**
   extending the `TGL2Birational` family `[[b + c, b], [c, d]]` to
   `A(b, c, d) = [[b + c, b, 0], [c, d, 0], [0, 0, e(b, c, d)]]` with ANY nonzero polynomial
   `e ∈ K[b, c, d]` over a field of characteristic zero, generic existence of outputs forces `e` to
   be a constant polynomial (so the 4th slot is necessarily inert).
4. **Complete obstruction for the `CoupledOneSided` ansatz
   `A(c, d) = [[1, 0, 0], [c, d, 0], [0, 0, e(c, d)]]`:**
   - **Arbitrary `d`-independent polynomial `e(c, d) = f(c)` (`a1LowerTri_indep_d_not_two_sided`):**
     for EVERY polynomial `f ∈ K[T]` over an infinite field `K`:
     * if `f` is constant, outputs are never generically unique (1-parameter scaling fibre);
     * if `f` is non-constant, every solution satisfies an explicit nonzero polynomial image
       constraint on output space `𝔸⁸`, so generic outputs have no input (`not_generically_surjective`).
   - **Arbitrary affine-linear `e(c, d) = α c + β d + γ` with `β ≠ 0`
     (`a1LowerTri_affine_d_not_generically_unique`):** over every algebraically closed field of
     characteristic zero, generic inputs admit **two distinct outputs** (roots of a non-degenerate
     quadratic in `v.2`), refuting generic uniqueness.
   - **Combined no-go (`a1LowerTri_affine_not_birational`):** NO affine-linear family
     `[[1, 0, 0], [c, d, 0], [0, 0, α c + β d + γ]]` is two-sided birational over any algebraically
     closed field of characteristic zero.
5. **`SL₂` lower-triangular obstruction (`sl2LowerTri_e_prod_eq`) and the 2-to-2 full-`2 × 2`
   correspondence `[[1, b, 0], [c, d, 0], [0, 0, d - b c + 1]]`:**
   - In `B(b, c, d) = [[1, b], [c, d]]`, EVERY solution of `LocalEquation B (x, y, z) (u, v, w)`
     conserves the first determinant: `(B u).det = (B x).det` (`a1Full_det_conserved`, proved over
     every commutative ring via the leading `2 × 2` minor).
   - For `A(b, c, d) = [[1, b, 0], [c, d, 0], [0, 0, d - b c + 1]]`, `a1Full_det_plus_one_two_outputs`
     exhibits an explicit rational 2-output witness (`det(V) = 2` decoupled vs `det(V) = -7 / 4`
     coupled) over every field of characteristic zero, demonstrating the 2-to-2 correspondence.
-/

@[expose] public section

namespace IntegrableSystems.Simplex.SGaugeN4.ShapeAStructure

open Matrix MvPolynomial
open IntegrableSystems.Simplex.TrackT.LocalTetrahedron3x3 (emb123 emb145 emb246 emb356)
open IntegrableSystems.Simplex.TrackT.LaxEmbeddingBridge (LocalEquation)
open IntegrableSystems.Simplex.GroupTetrahedronMaps (emb12 emb13 emb23)
open IntegrableSystems.Simplex.GaugeFourSimplex (LocalEquation4 evalBlock3 quadOf mapQuad)
open IntegrableSystems.Simplex.TGL2Algebraic (Generically)
open IntegrableSystems.Simplex.SGaugeN4.Obstruction (inSlot eval_inSlot inSlot_eq_zero_iff
  eq_zero_of_generically_eval_eq_zero IsShapeA IsShapeA' topLeft botRight
  shapeA_implies_localEquation3 shapeA'_implies_localEquation3)
open IntegrableSystems.Simplex.SGaugeN4.ZeroPatternClassification (poly_eq_zero_of_output_implies
  isConst_of_inSlot_eq_inSlot poly_eq_zero_of_eval_eq_zero pack4 eval_inSlot_pack4_0
  eval_inSlot_pack4_1 eval_inSlot_pack4_2 eval_inSlot_pack4_3 antiTranspose revQuad
  localEquation4_antiTranspose_iff)

/-! ### Exact block decomposition of `ShapeA` and `ShapeA'` -/

section BlockDecomposition

variable {K X : Type*} [Field K]

private def BlockDiag (p : Fin 6 → Bool) (M : Matrix (Fin 6) (Fin 6) K) : Prop :=
  ∀ i j : Fin 6, p i ≠ p j → M i j = 0

private theorem blockDiag_mul {p : Fin 6 → Bool} {M N : Matrix (Fin 6) (Fin 6) K}
    (hM : BlockDiag p M) (hN : BlockDiag p N) : BlockDiag p (M * N) := by
  intro i j hij
  rw [Matrix.mul_apply]
  refine Finset.sum_eq_zero fun k _ ↦ ?_
  by_cases hik : p i = p k
  · rw [hN k j (hik ▸ hij), mul_zero]
  · rw [hM i k hik, zero_mul]

private theorem submatrix_mul_of_blockDiag {p : Fin 6 → Bool} {idx : Fin 3 → Fin 6}
    (hinj : Function.Injective idx)
    (hiff : ∀ k : Fin 6, p k = true ↔ k ∈ Finset.univ.image idx)
    {M N : Matrix (Fin 6) (Fin 6) K} (hM : BlockDiag p M) :
    (M * N).submatrix idx idx = M.submatrix idx idx * N.submatrix idx idx := by
  ext i j
  simp only [Matrix.submatrix_apply, Matrix.mul_apply]
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image idx)),
    Finset.sum_image (fun _ _ _ _ h ↦ hinj h)]
  intro k _ hk
  have hp : p (idx i) ≠ p k := by
    have hi : p (idx i) = true := (hiff _).mpr (Finset.mem_image_of_mem idx (Finset.mem_univ i))
    intro heq
    exact hk ((hiff k).mp (heq.symm.trans hi))
  rw [hM (idx i) k hp, zero_mul]

private def idx013 : Fin 3 → Fin 6 := ![0, 1, 3]
private def p013 : Fin 6 → Bool := ![true, true, false, true, false, false]
private def idx245 : Fin 3 → Fin 6 := ![2, 4, 5]
private def p245 : Fin 6 → Bool := ![false, false, true, false, true, true]

private theorem idx013_inj : Function.Injective idx013 := by
  intro a b h; fin_cases a <;> fin_cases b <;> simp_all [idx013]

private theorem idx245_inj : Function.Injective idx245 := by
  intro a b h; fin_cases a <;> fin_cases b <;> simp_all [idx245]

private theorem p013_iff (k : Fin 6) : p013 k = true ↔ k ∈ Finset.univ.image idx013 := by
  simp only [Finset.mem_image, Finset.mem_univ, true_and]; revert k; decide

private theorem p245_iff (k : Fin 6) : p245 k = true ↔ k ∈ Finset.univ.image idx245 := by
  simp only [Finset.mem_image, Finset.mem_univ, true_and]; revert k; decide

private theorem blockDiag_p013_emb123 {M : Matrix (Fin 3) (Fin 3) K} (h : IsShapeA M) :
    BlockDiag p013 (emb123 M) := by
  intro i j hij; fin_cases i <;> fin_cases j <;> simp_all [p013, emb123, h.1, h.2.1, h.2.2.1, h.2.2.2]

private theorem blockDiag_p013_emb145 {M : Matrix (Fin 3) (Fin 3) K} (h : IsShapeA M) :
    BlockDiag p013 (emb145 M) := by
  intro i j hij; fin_cases i <;> fin_cases j <;> simp_all [p013, emb145, h.1, h.2.1, h.2.2.1, h.2.2.2]

private theorem blockDiag_p013_emb246 {M : Matrix (Fin 3) (Fin 3) K} (h : IsShapeA M) :
    BlockDiag p013 (emb246 M) := by
  intro i j hij; fin_cases i <;> fin_cases j <;> simp_all [p013, emb246, h.1, h.2.1, h.2.2.1, h.2.2.2]

private theorem blockDiag_p013_emb356 (M : Matrix (Fin 3) (Fin 3) K) :
    BlockDiag p013 (emb356 M) := by
  intro i j hij; fin_cases i <;> fin_cases j <;> simp_all [p013, emb356]

private theorem blockDiag_p245_of_p013 {M : Matrix (Fin 6) (Fin 6) K} (h : BlockDiag p013 M) :
    BlockDiag p245 M := by
  intro i j hij
  apply h
  fin_cases i <;> fin_cases j <;> simp_all [p013, p245]

private theorem sub013_emb123 (M : Matrix (Fin 3) (Fin 3) K) :
    (emb123 M).submatrix idx013 idx013 = emb12 (topLeft M) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [idx013, emb123, emb12, topLeft]

private theorem sub013_emb145 (M : Matrix (Fin 3) (Fin 3) K) :
    (emb145 M).submatrix idx013 idx013 = emb13 (topLeft M) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [idx013, emb145, emb13, topLeft]

private theorem sub013_emb246 (M : Matrix (Fin 3) (Fin 3) K) :
    (emb246 M).submatrix idx013 idx013 = emb23 (topLeft M) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [idx013, emb246, emb23, topLeft]

private theorem sub013_emb356 (M : Matrix (Fin 3) (Fin 3) K) :
    (emb356 M).submatrix idx013 idx013 = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [idx013, emb356]

private theorem sub245_emb123 (M : Matrix (Fin 3) (Fin 3) K) :
    (emb123 M).submatrix idx245 idx245 = !![M 2 2, 0, 0; 0, 1, 0; 0, 0, 1] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [idx245, emb123]

private theorem sub245_emb145 (M : Matrix (Fin 3) (Fin 3) K) :
    (emb145 M).submatrix idx245 idx245 = !![1, 0, 0; 0, M 2 2, 0; 0, 0, 1] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [idx245, emb145]

private theorem sub245_emb246 (M : Matrix (Fin 3) (Fin 3) K) :
    (emb246 M).submatrix idx245 idx245 = !![1, 0, 0; 0, 1, 0; 0, 0, M 2 2] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [idx245, emb246]

private theorem sub245_emb356 (M : Matrix (Fin 3) (Fin 3) K) :
    (emb356 M).submatrix idx245 idx245 = M := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [idx245, emb356]

private theorem shapeA_sub013_out {U V W R : Matrix (Fin 3) (Fin 3) K}
    (hU : IsShapeA U) (hV : IsShapeA V) (hW : IsShapeA W) :
    (emb123 U * emb145 V * emb246 W * emb356 R).submatrix idx013 idx013 =
      emb12 (topLeft U) * emb13 (topLeft V) * emb23 (topLeft W) := by
  have bU := blockDiag_p013_emb123 hU
  have bV := blockDiag_p013_emb145 hV
  have bW := blockDiag_p013_emb246 hW
  rw [submatrix_mul_of_blockDiag idx013_inj p013_iff (blockDiag_mul (blockDiag_mul bU bV) bW),
    submatrix_mul_of_blockDiag idx013_inj p013_iff (blockDiag_mul bU bV),
    submatrix_mul_of_blockDiag idx013_inj p013_iff bU,
    sub013_emb123, sub013_emb145, sub013_emb246, sub013_emb356, mul_one]

private theorem shapeA_sub013_in {X Y Z T : Matrix (Fin 3) (Fin 3) K}
    (hY : IsShapeA Y) (hZ : IsShapeA Z) :
    (emb356 T * emb246 Z * emb145 Y * emb123 X).submatrix idx013 idx013 =
      emb23 (topLeft Z) * emb13 (topLeft Y) * emb12 (topLeft X) := by
  have bT := blockDiag_p013_emb356 T
  have bZ := blockDiag_p013_emb246 hZ
  have bY := blockDiag_p013_emb145 hY
  rw [submatrix_mul_of_blockDiag idx013_inj p013_iff (blockDiag_mul (blockDiag_mul bT bZ) bY),
    submatrix_mul_of_blockDiag idx013_inj p013_iff (blockDiag_mul bT bZ),
    submatrix_mul_of_blockDiag idx013_inj p013_iff bT,
    sub013_emb356, sub013_emb246, sub013_emb145, sub013_emb123, one_mul]

private theorem shapeA_sub245_out {U V W R : Matrix (Fin 3) (Fin 3) K}
    (hU : IsShapeA U) (hV : IsShapeA V) (hW : IsShapeA W) (hR : IsShapeA R) :
    (emb123 U * emb145 V * emb246 W * emb356 R).submatrix idx245 idx245 =
      !![U 2 2 * R 0 0, U 2 2 * R 0 1, 0;
         V 2 2 * R 1 0, V 2 2 * R 1 1, 0;
         0, 0, W 2 2 * R 2 2] := by
  have bU := blockDiag_p245_of_p013 (blockDiag_p013_emb123 hU)
  have bV := blockDiag_p245_of_p013 (blockDiag_p013_emb145 hV)
  have bW := blockDiag_p245_of_p013 (blockDiag_p013_emb246 hW)
  rw [submatrix_mul_of_blockDiag idx245_inj p245_iff (blockDiag_mul (blockDiag_mul bU bV) bW),
    submatrix_mul_of_blockDiag idx245_inj p245_iff (blockDiag_mul bU bV),
    submatrix_mul_of_blockDiag idx245_inj p245_iff bU,
    sub245_emb123, sub245_emb145, sub245_emb246, sub245_emb356]
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_three, hR.1, hR.2.1, hR.2.2.1, hR.2.2.2]

private theorem shapeA_sub245_in {X Y Z T : Matrix (Fin 3) (Fin 3) K}
    (hY : IsShapeA Y) (hZ : IsShapeA Z) (hT : IsShapeA T) :
    (emb356 T * emb246 Z * emb145 Y * emb123 X).submatrix idx245 idx245 =
      !![X 2 2 * T 0 0, Y 2 2 * T 0 1, 0;
         X 2 2 * T 1 0, Y 2 2 * T 1 1, 0;
         0, 0, Z 2 2 * T 2 2] := by
  have bT := blockDiag_p245_of_p013 (blockDiag_p013_emb356 T)
  have bZ := blockDiag_p245_of_p013 (blockDiag_p013_emb246 hZ)
  have bY := blockDiag_p245_of_p013 (blockDiag_p013_emb145 hY)
  rw [submatrix_mul_of_blockDiag idx245_inj p245_iff (blockDiag_mul (blockDiag_mul bT bZ) bY),
    submatrix_mul_of_blockDiag idx245_inj p245_iff (blockDiag_mul bT bZ),
    submatrix_mul_of_blockDiag idx245_inj p245_iff bT,
    sub245_emb356, sub245_emb246, sub245_emb145, sub245_emb123]
  ext i j; fin_cases i <;> fin_cases j <;>
    (simp [Matrix.mul_apply, Fin.sum_univ_three, hT.1, hT.2.1, hT.2.2.1, hT.2.2.2]; try ring)

/-- **Exact block decomposition of `ShapeA`:** in `ShapeA`, the `6 × 6` local tetrahedron equation
is equivalent to the `3 × 3` local Yang–Baxter equation on the upper-left `2 × 2` blocks of
`(x, y, z) ↦ (u, v, w)` together with the five scalar diagonal-scaling equations
`diag(e_u, e_v) B_r = B_t diag(e_x, e_y)` and `e_w e_r = e_z e_t`. -/
theorem shapeA_localEquation4_iff (L : X → Matrix (Fin 3) (Fin 3) K)
    (hA : ∀ p, IsShapeA (L p)) (q q' : Quadruple X) :
    LocalEquation4 L q q' ↔
      LocalEquation (fun p ↦ topLeft (L p)) (q.1, q.2.1, q.2.2.1) (q'.1, q'.2.1, q'.2.2.1) ∧
      L q'.1 2 2 * L q'.2.2.2 0 0 = L q.1 2 2 * L q.2.2.2 0 0 ∧
      L q'.1 2 2 * L q'.2.2.2 0 1 = L q.2.1 2 2 * L q.2.2.2 0 1 ∧
      L q'.2.1 2 2 * L q'.2.2.2 1 0 = L q.1 2 2 * L q.2.2.2 1 0 ∧
      L q'.2.1 2 2 * L q'.2.2.2 1 1 = L q.2.1 2 2 * L q.2.2.2 1 1 ∧
      L q'.2.2.1 2 2 * L q'.2.2.2 2 2 = L q.2.2.1 2 2 * L q.2.2.2 2 2 := by
  let M_out := emb123 (L q'.1) * emb145 (L q'.2.1) * emb246 (L q'.2.2.1) * emb356 (L q'.2.2.2)
  let M_in := emb356 (L q.2.2.2) * emb246 (L q.2.2.1) * emb145 (L q.2.1) * emb123 (L q.1)
  have hbd_out : BlockDiag p013 M_out :=
    blockDiag_mul (blockDiag_mul (blockDiag_mul (blockDiag_p013_emb123 (hA q'.1))
      (blockDiag_p013_emb145 (hA q'.2.1))) (blockDiag_p013_emb246 (hA q'.2.2.1)))
      (blockDiag_p013_emb356 (L q'.2.2.2))
  have hbd_in : BlockDiag p013 M_in :=
    blockDiag_mul (blockDiag_mul (blockDiag_mul (blockDiag_p013_emb356 (L q.2.2.2))
      (blockDiag_p013_emb246 (hA q.2.2.1))) (blockDiag_p013_emb145 (hA q.2.1)))
      (blockDiag_p013_emb123 (hA q.1))
  have h013_out : M_out.submatrix idx013 idx013 =
      emb12 (topLeft (L q'.1)) * emb13 (topLeft (L q'.2.1)) * emb23 (topLeft (L q'.2.2.1)) :=
    shapeA_sub013_out (hA q'.1) (hA q'.2.1) (hA q'.2.2.1)
  have h013_in : M_in.submatrix idx013 idx013 =
      emb23 (topLeft (L q.2.2.1)) * emb13 (topLeft (L q.2.1)) * emb12 (topLeft (L q.1)) :=
    shapeA_sub013_in (hA q.2.1) (hA q.2.2.1)
  have h245_out := shapeA_sub245_out (hA q'.1) (hA q'.2.1) (hA q'.2.2.1) (hA q'.2.2.2)
  have h245_in := shapeA_sub245_in (hA q.2.1) (hA q.2.2.1) (hA q.2.2.2) (X := L q.1)
  constructor
  · intro h
    have hsub := congrArg (fun M : Matrix (Fin 6) (Fin 6) K ↦ M.submatrix idx245 idx245) h
    rw [h245_out, h245_in] at hsub
    have e := fun i j ↦ congrFun (congrFun hsub i) j
    refine ⟨shapeA_implies_localEquation3 L hA h, ?_, ?_, ?_, ?_, ?_⟩
    · simpa using e 0 0
    · simpa using e 0 1
    · simpa using e 1 0
    · simpa using e 1 1
    · simpa using e 2 2
  · rintro ⟨h3, h22, h24, h42, h44, h55⟩
    have h013 : M_out.submatrix idx013 idx013 = M_in.submatrix idx013 idx013 := by
      rw [h013_out, h013_in]; exact h3
    have h245 : M_out.submatrix idx245 idx245 = M_in.submatrix idx245 idx245 := by
      change (emb123 (L q'.1) * emb145 (L q'.2.1) * emb246 (L q'.2.2.1) * emb356 (L q'.2.2.2)).submatrix
          idx245 idx245 =
        (emb356 (L q.2.2.2) * emb246 (L q.2.2.1) * emb145 (L q.2.1) * emb123 (L q.1)).submatrix
          idx245 idx245
      rw [h245_out, h245_in, h22, h24, h42, h44, h55]
    change M_out = M_in
    ext i j
    by_cases hij : p013 i = p013 j
    · by_cases hi : p013 i = true
      · obtain ⟨a, -, rfl⟩ := Finset.mem_image.mp ((p013_iff i).mp hi)
        obtain ⟨b, -, rfl⟩ := Finset.mem_image.mp ((p013_iff j).mp (hij.symm.trans hi))
        exact congrFun (congrFun h013 a) b
      · have hi2 : p245 i = true := by fin_cases i <;> simp_all [p013, p245]
        have hj2 : p245 j = true := by fin_cases i <;> fin_cases j <;> simp_all [p013, p245]
        obtain ⟨a, -, rfl⟩ := Finset.mem_image.mp ((p245_iff i).mp hi2)
        obtain ⟨b, -, rfl⟩ := Finset.mem_image.mp ((p245_iff j).mp hj2)
        exact congrFun (congrFun h245 a) b
    · rw [hbd_out i j hij, hbd_in i j hij]

private def perm3 : Equiv.Perm (Fin 3) where
  toFun := ![2, 1, 0]
  invFun := ![2, 1, 0]
  left_inv i := by fin_cases i <;> rfl
  right_inv i := by fin_cases i <;> rfl

private theorem submatrix_perm3_mul (A B : Matrix (Fin 3) (Fin 3) K) :
    (A * B).submatrix perm3 perm3 = A.submatrix perm3 perm3 * B.submatrix perm3 perm3 := by
  ext i j
  simp only [Matrix.submatrix_apply, Matrix.mul_apply]
  exact (Equiv.sum_comp perm3 fun k ↦ A (perm3 i) k * B k (perm3 j)).symm

private theorem antiTranspose_emb12_botRight (M : Matrix (Fin 3) (Fin 3) K) :
    ((emb12 (botRight M)).submatrix perm3 perm3)ᵀ = emb23 (topLeft (antiTranspose M)) := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

private theorem antiTranspose_emb13_botRight (M : Matrix (Fin 3) (Fin 3) K) :
    ((emb13 (botRight M)).submatrix perm3 perm3)ᵀ = emb13 (topLeft (antiTranspose M)) := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

private theorem antiTranspose_emb23_botRight (M : Matrix (Fin 3) (Fin 3) K) :
    ((emb23 (botRight M)).submatrix perm3 perm3)ᵀ = emb12 (topLeft (antiTranspose M)) := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

private theorem localEquation_botRight_iff_antiTranspose (L : X → Matrix (Fin 3) (Fin 3) K)
    (y z t v w r : X) :
    LocalEquation (fun p ↦ topLeft (antiTranspose (L p))) (t, z, y) (r, w, v) ↔
      LocalEquation (fun p ↦ botRight (L p)) (y, z, t) (v, w, r) := by
  simp only [LocalEquation]
  have h1 : ∀ A B : Matrix (Fin 3) (Fin 3) K,
      ((A.submatrix perm3 perm3)ᵀ = (B.submatrix perm3 perm3)ᵀ) ↔ A = B := fun A B ↦ by
    constructor
    · intro h
      have h' := congrArg (fun M : Matrix (Fin 3) (Fin 3) K ↦ Mᵀ.submatrix perm3 perm3) h
      ext i j
      have hij := congrFun (congrFun h' i) j
      simpa only [Matrix.submatrix_apply, Matrix.transpose_apply,
        show ∀ k : Fin 3, perm3 (perm3 k) = k from fun k ↦ by fin_cases k <;> rfl] using hij
    · intro h; rw [h]
  rw [← h1 (emb12 (botRight (L v)) * emb13 (botRight (L w)) * emb23 (botRight (L r)))]
  simp only [submatrix_perm3_mul, Matrix.transpose_mul, antiTranspose_emb12_botRight,
    antiTranspose_emb13_botRight, antiTranspose_emb23_botRight, Matrix.mul_assoc]

/-- **Exact block decomposition of `ShapeA'`:** mirror of `shapeA_localEquation4_iff`, obtained
via `localEquation4_antiTranspose_iff`. In `ShapeA'`, the `6 × 6` local tetrahedron equation is
equivalent to the `3 × 3` local Yang–Baxter equation on the lower-right `2 × 2` blocks of
`(y, z, t) ↦ (v, w, r)` together with the five scalar diagonal-scaling equations on the first
block `u` vs `x`. -/
theorem shapeA'_localEquation4_iff (L : X → Matrix (Fin 3) (Fin 3) K)
    (hA' : ∀ p, IsShapeA' (L p)) (q q' : Quadruple X) :
    LocalEquation4 L q q' ↔
      LocalEquation (fun p ↦ botRight (L p)) (q.2.1, q.2.2.1, q.2.2.2) (q'.2.1, q'.2.2.1, q'.2.2.2) ∧
      L q'.2.2.2 0 0 * L q'.1 2 2 = L q.2.2.2 0 0 * L q.1 2 2 ∧
      L q'.2.2.2 0 0 * L q'.1 1 2 = L q.2.2.1 0 0 * L q.1 1 2 ∧
      L q'.2.2.1 0 0 * L q'.1 2 1 = L q.2.2.2 0 0 * L q.1 2 1 ∧
      L q'.2.2.1 0 0 * L q'.1 1 1 = L q.2.2.1 0 0 * L q.1 1 1 ∧
      L q'.2.1 0 0 * L q'.1 0 0 = L q.2.1 0 0 * L q.1 0 0 := by
  have hA : ∀ p, IsShapeA (antiTranspose (L p)) := fun p ↦ by
    obtain ⟨h01, h02, h10, h20⟩ := hA' p
    exact ⟨h02, h01, h20, h10⟩
  rw [localEquation4_antiTranspose_iff, shapeA_localEquation4_iff _ hA]
  exact and_congr_left' (localEquation_botRight_iff_antiTranspose L _ _ _ _ _ _)

end BlockDecomposition

/-! ### No independent `(2, 2)` coordinate in `ShapeA` -/

section IndependentE

variable {K P : Type*} [Field K]

/-- A `ShapeA` block whose `(2, 2)` entry is an independent coordinate `e : K`. -/
def indepEBlock (B : P → Matrix (Fin 2) (Fin 2) K) (l : P × K) : Matrix (Fin 3) (Fin 3) K :=
  !![B l.1 0 0, B l.1 0 1, 0; B l.1 1 0, B l.1 1 1, 0; 0, 0, l.2]

theorem indepEBlock_isShapeA (B : P → Matrix (Fin 2) (Fin 2) K) (l : P × K) :
    IsShapeA (indepEBlock B l) := by
  simp [IsShapeA, indepEBlock]

/-- **1-parameter gauge fibre for an independent `(2, 2)` coordinate:**
scaling `(e_w, e_r) ↦ (λ e_w, λ⁻¹ e_r)` preserves `LocalEquation4` for every `λ ≠ 0`. -/
theorem shapeA_independent_e_scaling (B : P → Matrix (Fin 2) (Fin 2) K)
    {q : Quadruple (P × K)} {u v w r : P × K}
    (h : LocalEquation4 (indepEBlock B) q (u, v, w, r)) {lam : K} (hlam : lam ≠ 0) :
    LocalEquation4 (indepEBlock B) q (u, v, (w.1, lam * w.2), (r.1, lam⁻¹ * r.2)) := by
  rw [shapeA_localEquation4_iff _ (indepEBlock_isShapeA B)] at h ⊢
  obtain ⟨h3, h22, h24, h42, h44, h55⟩ := h
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · have htop : ∀ p : P × K, topLeft (indepEBlock B p) = B p.1 := fun p ↦ by
      ext i j; fin_cases i <;> fin_cases j <;> simp [topLeft, indepEBlock]
    simpa only [LocalEquation, htop] using h3
  · simpa [indepEBlock] using h22
  · simpa [indepEBlock] using h24
  · simpa [indepEBlock] using h42
  · simpa [indepEBlock] using h44
  · simp only [indepEBlock, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val,
      Matrix.empty_val', Matrix.cons_val_fin_one] at h55 ⊢
    calc
      lam * w.2 * (lam⁻¹ * r.2) = (lam * lam⁻¹) * (w.2 * r.2) := by ring
      _ = 1 * (w.2 * r.2) := by rw [mul_inv_cancel₀ hlam]
      _ = q.2.2.1.2 * q.2.2.2.2 := by rw [one_mul, h55]

/-- Whenever a solution has `w.2 ≠ 0` and `∃ λ ≠ 0, λ ≠ 1`, `LocalEquation4` admits a second
distinct output, so an independent `(2, 2)` coordinate in `ShapeA` can never be unique. -/
theorem shapeA_independent_e_not_unique (B : P → Matrix (Fin 2) (Fin 2) K)
    {q : Quadruple (P × K)} {u v w r : P × K}
    (h : LocalEquation4 (indepEBlock B) q (u, v, w, r)) (hw : w.2 ≠ 0)
    {lam : K} (hlam0 : lam ≠ 0) (hlam1 : lam ≠ 1) :
    ∃ q' : Quadruple (P × K), q' ≠ (u, v, w, r) ∧ LocalEquation4 (indepEBlock B) q q' := by
  refine ⟨(u, v, (w.1, lam * w.2), (r.1, lam⁻¹ * r.2)), ?_,
    shapeA_independent_e_scaling B h hlam0⟩
  intro heq
  have hw2 : lam * w.2 = w.2 := congrArg (fun t : Quadruple (P × K) ↦ t.2.2.1.2) heq
  have : (lam - 1) * w.2 = 0 := by linear_combination hw2
  exact hlam1 (sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_right hw))

end IndependentE

/-! ### Rigidity of `TGL2Birational` inside `ShapeA`: `e(b, c, d)` must be constant -/

section TGL2Rigidity

variable {K : Type*} [Field K]

/-- Extending `TGL2Birational`'s `2 × 2` block `[[b + c, b], [c, d]]` to `ShapeA` with an
arbitrary polynomial `e : MvPolynomial (Fin 3) K`. -/
noncomputable def tgl2ShapeA (e : MvPolynomial (Fin 3) K) :
    Matrix (Fin 3) (Fin 3) (MvPolynomial (Fin 3) K) :=
  !![X 0 + X 1, X 0, 0; X 1, X 2, 0; 0, 0, e]

/-- **Rigidity of `TGL2Birational` in `ShapeA`:**
over every field of characteristic zero, if `A(b, c, d) = [[b + c, b, 0], [c, d, 0], [0, 0, e(b, c, d)]]`
has `e ≠ 0` and generic inputs admit at least one output in `LocalEquation4`, then `e` is a
constant polynomial (`∃ c₀, e = C c₀`). Hence `TGL2Birational` admits no non-inert `ShapeA`
extension at all. -/
theorem shapeA_tgl2_forces_const_e [CharZero K]
    (e : MvPolynomial (Fin 3) K) (he : e ≠ 0)
    (hout : Generically fun x : Fin 4 × Fin 3 → K ↦
      ∃ q' : Quadruple (Fin 3 → K), LocalEquation4 (evalBlock3 (tgl2ShapeA e)) (quadOf x) q') :
    ∃ c₀ : K, e = C c₀ := by
  have hA : ∀ p : Fin 3 → K, IsShapeA (evalBlock3 (tgl2ShapeA e) p) := fun p ↦ by
    simp [IsShapeA, evalBlock3, tgl2ShapeA]
  -- Lift TGL2Birational.generically_local_iff from Fin 3 × Fin 3 to Fin 4 × Fin 3
  obtain ⟨Dg, hDg, Hg⟩ := IntegrableSystems.Simplex.TGL2Birational.generically_local_iff (K := K)
  let lift : Fin 3 × Fin 3 → Fin 4 × Fin 3 := fun p ↦ (Fin.castSucc p.1, p.2)
  have hlift_inj : Function.Injective lift := by
    intro a b h
    rcases a with ⟨a1, a2⟩; rcases b with ⟨b1, b2⟩
    have h1 : Fin.castSucc a1 = Fin.castSucc b1 := congrArg Prod.fst h
    have h2 : a2 = b2 := congrArg Prod.snd h
    exact Prod.ext (Fin.castSucc_injective 3 h1) h2
  have hDg_lift : rename lift Dg ≠ 0 := by
    intro h0; exact hDg (rename_injective lift hlift_inj (by rw [h0, map_zero]))
  have hgen3 : Generically fun x : Fin 4 × Fin 3 → K ↦
      ∀ q' : Triple (TGL2Birational.Label K),
        LocalEquation TGL2Birational.block
          (TGL2Birational.coordTriple (fun p ↦ x (lift p))) q' ↔
            q' = TGL2Birational.localMap (TGL2Birational.coordTriple (fun p ↦ x (lift p))) :=
    ⟨rename lift Dg, hDg_lift, fun x hx ↦ by
      rw [eval_rename] at hx
      exact (Hg (fun p ↦ x (lift p)) hx).2.1⟩
  -- Also require e(y) ≠ 0 and d(t) ≠ 0 so that e(v) ≠ 0 automatically!
  have hgen_ey : Generically fun x : Fin 4 × Fin 3 → K ↦ eval (quadOf x).2.1 e ≠ 0 :=
    ⟨inSlot 1 e, mt (inSlot_eq_zero_iff 1 _).mp he, fun x hx ↦ by simpa [eval_inSlot, quadOf] using hx⟩
  have hgen_dt : Generically fun x : Fin 4 × Fin 3 → K ↦ x (3, 2) ≠ 0 :=
    ⟨X (3, 2), X_ne_zero _, fun x hx ↦ by simpa using hx⟩
  -- Intersect all generic conditions!
  have hcomb := (hout.and hgen3).and (hgen_ey.and hgen_dt)
  obtain ⟨D, hD, H⟩ := hcomb
  -- Key: for every x with eval x D ≠ 0, we get e_v * (e_x - e_y) * b_t = (e_u - e_v) * e_x * c_t
  -- where u, v depend ONLY on (x₀, x₁, x₂) via TGL2Birational.localMap!
  -- Show inSlot 0 e = inSlot 1 e by proving eval (pack4 x0 x1 x2 t) (inSlot 0 e - inSlot 1 e) = 0
  -- whenever (x0, x1, x2) avoids the projection of D = 0, i.e., directly via polynomial vanishing:
  -- Actually even simpler: for fixed (x0, x1, x2), the polynomial
  --   f(b_t, c_t, d_t) := eval (pack4 x0 x1 x2 ![b_t, c_t, d_t]) D
  -- is nonzero for generic (x0, x1, x2), and on its nonvanishing locus
  --   e_v * (e_x - e_y) * b_t - (e_u - e_v) * e_x * c_t = 0!
  -- So D * (inSlot 0 e - inSlot 1 e) = 0? Wait: we evaluate at two t's differing in b_t!
  -- Even cleaner: let P(x0, x1, x2, t) = D(x0, x1, x2, t) * D(x0, x1, x2, t') where t' shifts b_t by 1!
  let shiftB : Fin 4 × Fin 3 → MvPolynomial (Fin 4 × Fin 3) K :=
    fun p ↦ if p = (3, 0) then X (3, 0) + 1 else X p
  have hshiftB_ne : aeval shiftB D ≠ 0 := by
    let unshiftB : Fin 4 × Fin 3 → MvPolynomial (Fin 4 × Fin 3) K :=
      fun p ↦ if p = (3, 0) then X (3, 0) - 1 else X p
    intro h0
    have hcomp : aeval unshiftB (aeval shiftB D) = D := by
      have hid : (aeval unshiftB).comp (aeval shiftB) = AlgHom.id K _ := by
        ext p
        by_cases hp : p = (3, 0)
        · subst hp; simp [shiftB, unshiftB]
        · simp [shiftB, unshiftB, hp]
      exact AlgHom.congr_fun hid D
    rw [h0, map_zero] at hcomp
    exact hD hcomp.symm
  have h01 : inSlot 0 e - inSlot 1 e = 0 := by
    refine eq_zero_of_generically_eval_eq_zero
      ⟨D * aeval shiftB D, mul_ne_zero hD hshiftB_ne, fun x hx ↦ ?_⟩
    rw [map_mul] at hx
    have hx1 : eval x D ≠ 0 := left_ne_zero_of_mul hx
    have hx2_raw : eval x (aeval shiftB D) ≠ 0 := right_ne_zero_of_mul hx
    let x' : Fin 4 × Fin 3 → K := fun p ↦ if p = (3, 0) then x (3, 0) + 1 else x p
    have hx2 : eval x' D ≠ 0 := by
      have heval : ∀ P : MvPolynomial (Fin 4 × Fin 3) K, eval x (aeval shiftB P) = eval x' P := by
        intro P
        induction P using MvPolynomial.induction_on with
        | C c => simp
        | add p q hp hq => simp only [map_add, hp, hq]
        | mul_X p i hp =>
            simp only [map_mul, hp, aeval_X, eval_X]
            congr 1
            by_cases hi : i = (3, 0) <;> simp [shiftB, x', hi]
      rwa [← heval D]
    obtain ⟨⟨⟨q1, hq1⟩, h3_1⟩, hey1, hdt1⟩ := H x hx1
    obtain ⟨⟨⟨q2, hq2⟩, h3_2⟩, -, -⟩ := H x' hx2
    -- Note x and x' agree on slots 0, 1, 2!
    have hagree : ∀ p : Fin 3 × Fin 3, x' (lift p) = x (lift p) := fun ⟨k, i⟩ ↦ by
      have hne : (Fin.castSucc k, i) ≠ ((3 : Fin 4), (0 : Fin 3)) := by
        intro h; exact Fin.castSucc_ne_last k (congrArg Prod.fst h)
      simp [x', lift, hne]
    -- Helper: extract the linear relation from any solution q'
    have hrel : ∀ (y : Fin 4 × Fin 3 → K) (q' : Quadruple (Fin 3 → K)),
        LocalEquation4 (evalBlock3 (tgl2ShapeA e)) (quadOf y) q' →
        (∀ t3, LocalEquation TGL2Birational.block
          (TGL2Birational.coordTriple (fun p ↦ y (lift p))) t3 ↔
            t3 = TGL2Birational.localMap (TGL2Birational.coordTriple (fun p ↦ y (lift p)))) →
        let u := (TGL2Algebraic.tripleEquiv K).symm
          (TGL2Birational.localMap (TGL2Birational.coordTriple (fun p ↦ y (lift p)))).1
        let v := (TGL2Algebraic.tripleEquiv K).symm
          (TGL2Birational.localMap (TGL2Birational.coordTriple (fun p ↦ y (lift p)))).2.1
        eval v e * (eval (quadOf y).1 e - eval (quadOf y).2.1 e) * y (3, 0) =
          (eval u e - eval v e) * eval (quadOf y).1 e * y (3, 1) ∧
        eval v e * q'.2.2.2 2 = eval (quadOf y).2.1 e * y (3, 2) := by
      intro y q' hq h3y
      rw [shapeA_localEquation4_iff _ hA] at hq
      obtain ⟨h3q, h22, h24, h42, h44, -⟩ := hq
      have htop : ∀ p : Fin 3 → K,
          topLeft (evalBlock3 (tgl2ShapeA e) p) =
            TGL2Birational.block (TGL2Algebraic.tripleEquiv K p) := fun p ↦ by
        ext i j; fin_cases i <;> fin_cases j <;>
          simp [topLeft, evalBlock3, tgl2ShapeA, TGL2Birational.block,
            TGL2Algebraic.tripleEquiv_apply]
      have h3q' : LocalEquation TGL2Birational.block
          (TGL2Birational.coordTriple (fun p ↦ y (lift p)))
          (TGL2Algebraic.tripleEquiv K q'.1, TGL2Algebraic.tripleEquiv K q'.2.1,
            TGL2Algebraic.tripleEquiv K q'.2.2.1) := by
        simp only [LocalEquation, htop] at h3q
        exact h3q
      have huniq := (h3y _).mp h3q'
      have hu_eq : q'.1 = (TGL2Algebraic.tripleEquiv K).symm
          (TGL2Birational.localMap (TGL2Birational.coordTriple (fun p ↦ y (lift p)))).1 := by
        rw [← congrArg Prod.fst huniq, Equiv.symm_apply_apply]
      have hv_eq : q'.2.1 = (TGL2Algebraic.tripleEquiv K).symm
          (TGL2Birational.localMap (TGL2Birational.coordTriple (fun p ↦ y (lift p)))).2.1 := by
        rw [← congrArg (fun t ↦ t.2.1) huniq, Equiv.symm_apply_apply]
      simp only [evalBlock3, tgl2ShapeA, Matrix.map_apply, Matrix.of_apply, Matrix.cons_val',
        Matrix.cons_val, Matrix.empty_val', Matrix.cons_val_fin_one, map_add, eval_X] at h22 h24 h42 h44
      rw [hu_eq] at h22 h24
      rw [hv_eq] at h42 h44
      refine ⟨?_, ?_⟩
      · simp only [quadOf] at h22 h24 h42 ⊢
        linear_combination eval ((TGL2Algebraic.tripleEquiv K).symm
            (TGL2Birational.localMap (TGL2Birational.coordTriple (fun p ↦ y (lift p)))).1) e *
            h42 -
          eval ((TGL2Algebraic.tripleEquiv K).symm
            (TGL2Birational.localMap (TGL2Birational.coordTriple (fun p ↦ y (lift p)))).2.1) e *
            (h22 - h24)
      · simpa only [quadOf] using h44
    obtain ⟨hr1, hd1⟩ := hrel x q1 hq1 h3_1
    obtain ⟨hr2, -⟩ := hrel x' q2 hq2 h3_2
    have hq0 : (quadOf x').1 = (quadOf x).1 := funext fun i ↦ hagree (0, i)
    have hq1_ : (quadOf x').2.1 = (quadOf x).2.1 := funext fun i ↦ hagree (1, i)
    have hct : x' (3, 1) = x (3, 1) := by simp [x']
    have hbt : x' (3, 0) = x (3, 0) + 1 := by simp [x']
    have hlift_eq : (fun p ↦ x' (lift p)) = (fun p ↦ x (lift p)) := funext hagree
    rw [hlift_eq, hq0, hq1_, hct, hbt] at hr2
    have hdiff :
        eval ((TGL2Algebraic.tripleEquiv K).symm
          (TGL2Birational.localMap (TGL2Birational.coordTriple (fun p ↦ x (lift p)))).2.1) e *
          (eval (quadOf x).1 e - eval (quadOf x).2.1 e) = 0 := by
      linear_combination hr2 - hr1
    have hev_ne :
        eval ((TGL2Algebraic.tripleEquiv K).symm
          (TGL2Birational.localMap (TGL2Birational.coordTriple (fun p ↦ x (lift p)))).2.1) e ≠ 0 := by
      intro h0
      rw [h0, zero_mul] at hd1
      exact mul_ne_zero hey1 hdt1 hd1.symm
    have heq0 := (mul_eq_zero.mp hdiff).resolve_left hev_ne
    simpa [eval_inSlot, quadOf] using heq0
  exact isConst_of_inSlot_eq_inSlot (by decide : (0 : Fin 4) ≠ 1) (sub_eq_zero.mp h01)

end TGL2Rigidity

/-! ### Complete obstruction for `A(c, d) = [[1, 0, 0], [c, d, 0], [0, 0, e(c, d)]]` -/

section A1LowerTri

variable {K : Type*} [Field K]

/-- The `CoupledOneSided` ansatz `[[1, 0, 0], [c, d, 0], [0, 0, e(c, d)]]` for an arbitrary
function `e : K × K → K`. -/
def a1LowerTriBlock (e : K × K → K) (l : K × K) : Matrix (Fin 3) (Fin 3) K :=
  !![1, 0, 0; l.1, l.2, 0; 0, 0, e l]

theorem a1LowerTriBlock_isShapeA (e : K × K → K) (l : K × K) :
    IsShapeA (a1LowerTriBlock e l) := by
  simp [IsShapeA, a1LowerTriBlock]

/-- Exact scalar form of `LocalEquation4` for `a1LowerTriBlock e`. -/
theorem a1LowerTri_localEquation4_iff (e : K × K → K) (q q' : Quadruple (K × K)) :
    LocalEquation4 (a1LowerTriBlock e) q q' ↔
      q'.1 = q.1 ∧
      q'.2.1.1 = q.1.1 * q.2.2.1.1 + q.2.1.1 * q.2.2.1.2 ∧
      q'.2.1.2 * q'.2.2.1.1 = q.1.2 * q.2.2.1.1 ∧
      q'.2.1.2 * q'.2.2.1.2 = q.2.1.2 * q.2.2.1.2 ∧
      e q'.2.1 * q'.2.2.2.1 = e q.1 * q.2.2.2.1 ∧
      e q'.2.1 * q'.2.2.2.2 = e q.2.1 * q.2.2.2.2 ∧
      e q'.2.2.1 * e q'.2.2.2 = e q.2.2.1 * e q.2.2.2 := by
  rw [shapeA_localEquation4_iff _ (a1LowerTriBlock_isShapeA e)]
  have h3_iff :
      LocalEquation (fun p ↦ topLeft (a1LowerTriBlock e p))
        (q.1, q.2.1, q.2.2.1) (q'.1, q'.2.1, q'.2.2.1) ↔
        q'.1 = q.1 ∧
        q'.2.1.1 = q.1.1 * q.2.2.1.1 + q.2.1.1 * q.2.2.1.2 ∧
        q'.2.1.2 * q'.2.2.1.1 = q.1.2 * q.2.2.1.1 ∧
        q'.2.1.2 * q'.2.2.1.2 = q.2.1.2 * q.2.2.1.2 := by
    simp only [LocalEquation]
    constructor
    · intro h
      have eij := fun i j ↦ congrFun (congrFun h i) j
      have h10 := eij 1 0; have h11 := eij 1 1; have h20 := eij 2 0
      have h21 := eij 2 1; have h22 := eij 2 2
      simp [emb12, emb13, emb23, topLeft, a1LowerTriBlock] at h10 h11 h20 h21 h22
      refine ⟨Prod.ext h10 h11, ?_, ?_, ?_⟩
      · linear_combination h20
      · linear_combination h21
      · linear_combination h22
    · rintro ⟨hu, hv1, hvw1, hvw2⟩
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [emb12, emb13, emb23, topLeft, a1LowerTriBlock, hu, hv1, hvw1, hvw2] <;> ring
  rw [h3_iff]
  simp only [a1LowerTriBlock, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val,
    Matrix.empty_val', Matrix.cons_val_fin_one, mul_zero, mul_one]
  constructor
  · rintro ⟨⟨hu, hv1, hvw1, hvw2⟩, -, -, hr1, hr2, hwr⟩
    exact ⟨hu, hv1, hvw1, hvw2, hr1, hr2, hwr⟩
  · rintro ⟨hu, hv1, hvw1, hvw2, hr1, hr2, hwr⟩
    exact ⟨⟨hu, hv1, hvw1, hvw2⟩, by rw [hu], trivial, hr1, hr2, hwr⟩

/-- For any constant `e(c, d) = c₀`, scaling `(v.2, w.1, w.2) ↦ (λ v.2, λ⁻¹ w.1, λ⁻¹ w.2)`
preserves `LocalEquation4`, so generic uniqueness of outputs fails whenever `∃ λ ≠ 0, λ ≠ 1`. -/
theorem a1LowerTri_const_e_scaling (c₀ : K) {q : Quadruple (K × K)} {u v w r : K × K}
    (h : LocalEquation4 (a1LowerTriBlock (fun _ ↦ c₀)) q (u, v, w, r))
    {lam : K} (hlam : lam ≠ 0) :
    LocalEquation4 (a1LowerTriBlock (fun _ ↦ c₀)) q
      (u, (v.1, lam * v.2), (lam⁻¹ * w.1, lam⁻¹ * w.2), r) := by
  rw [a1LowerTri_localEquation4_iff] at h ⊢
  obtain ⟨hu, hv1, hvw1, hvw2, hr1, hr2, hwr⟩ := h
  refine ⟨hu, hv1, ?_, ?_, hr1, hr2, hwr⟩
  · calc lam * v.2 * (lam⁻¹ * w.1) = (lam * lam⁻¹) * (v.2 * w.1) := by ring
      _ = q.1.2 * q.2.2.1.1 := by rw [mul_inv_cancel₀ hlam, one_mul, hvw1]
  · calc lam * v.2 * (lam⁻¹ * w.2) = (lam * lam⁻¹) * (v.2 * w.2) := by ring
      _ = q.2.1.2 * q.2.2.1.2 := by rw [mul_inv_cancel₀ hlam, one_mul, hvw2]

/-- Homogenized polynomial evaluation `d ^ n * f(a / d)` in `MvPolynomial σ K`. -/
private noncomputable def evalHomog {σ : Type*} (f : Polynomial K)
    (a d : MvPolynomial σ K) : MvPolynomial σ K :=
  ∑ i ∈ Finset.range (f.natDegree + 1),
    C (f.coeff i) * a ^ i * d ^ (f.natDegree - i)

private theorem eval_evalHomog {σ : Type*} (f : Polynomial K) (a d : MvPolynomial σ K)
    (x : σ → K) (hd : eval x d ≠ 0) :
    eval x (evalHomog f a d) = eval x d ^ f.natDegree * f.eval (eval x a / eval x d) := by
  rw [evalHomog, map_sum, Polynomial.eval_eq_sum_range, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hle : i ≤ f.natDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  simp only [map_mul, map_pow, eval_C, div_pow]
  have hsplit : eval x d ^ f.natDegree = eval x d ^ i * eval x d ^ (f.natDegree - i) := by
    rw [← pow_add, Nat.add_sub_of_le hle]
  rw [hsplit]
  have hdi : eval x d ^ i ≠ 0 := pow_ne_zero i hd
  field_simp [hdi]

/-- Lift a univariate polynomial `f : Polynomial K` to `MvPolynomial σ K` at argument `p`. -/
private noncomputable def evalPolyAt {σ : Type*} (f : Polynomial K)
    (p : MvPolynomial σ K) : MvPolynomial σ K :=
  Polynomial.aeval p f

private theorem eval_evalPolyAt {σ : Type*} (f : Polynomial K) (p : MvPolynomial σ K)
    (x : σ → K) : eval x (evalPolyAt f p) = f.eval (eval x p) := by
  rw [evalPolyAt, Polynomial.aeval_def, Polynomial.eval₂_eq_sum_range, Polynomial.eval_eq_sum_range,
    map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ by simp

/-- **Exact image constraint for EVERY non-constant `d`-independent polynomial `e(c, d) = f(c)`:**
every solution of `LocalEquation4` for `[[1, 0, 0], [c, d, 0], [0, 0, f(c)]]` satisfies a nonzero
polynomial constraint on output space `𝔸⁸`, so generic outputs admit NO input! -/
theorem a1LowerTri_indep_d_not_surjective [Infinite K] (f : Polynomial K)
    (hnc : ¬ ∃ c₀ : K, f = Polynomial.C c₀) :
    ¬ Generically fun x : Fin 4 × Fin 2 → K ↦
      ∃ q : Quadruple (K × K),
        LocalEquation4 (a1LowerTriBlock (fun l ↦ f.eval l.1)) q
          ((x (0, 0), x (0, 1)), (x (1, 0), x (1, 1)), (x (2, 0), x (2, 1)), (x (3, 0), x (3, 1))) := by
  -- Build the cleared-denominator image constraint polynomial on 𝔸⁸:
  --   u_d^deg * f(u_c)^deg * f(w_c) * f(r_c) -
  --     evalHomog f (v_d * w_c) u_d * evalHomog f (f(v_c) * r_c) f(u_c)
  let fu : MvPolynomial (Fin 4 × Fin 2) K := evalPolyAt f (X (0, 0))
  let fv : MvPolynomial (Fin 4 × Fin 2) K := evalPolyAt f (X (1, 0))
  let fw : MvPolynomial (Fin 4 × Fin 2) K := evalPolyAt f (X (2, 0))
  let fr : MvPolynomial (Fin 4 × Fin 2) K := evalPolyAt f (X (3, 0))
  let ud : MvPolynomial (Fin 4 × Fin 2) K := X (0, 1)
  let Cpoly : MvPolynomial (Fin 4 × Fin 2) K :=
    ud ^ f.natDegree * fu ^ f.natDegree * fw * fr -
      evalHomog f (X (1, 1) * X (2, 0)) ud * evalHomog f (fv * X (3, 0)) fu
  -- Show Cpoly ≠ 0 by evaluating at a point where u_c = v_c = r_c = a (with f(a) ≠ 0),
  -- u_d = 1, v_d = 0, and w_c = w₁ (with f(w₁) ≠ f(0))!
  have hf_ne : f ≠ 0 := fun h0 ↦ hnc ⟨0, by simpa using h0⟩
  have hex_a : ∃ a : K, f.eval a ≠ 0 := by
    by_contra hno
    push Not at hno
    exact hf_ne (Polynomial.funext fun a ↦ by simp [hno a])
  obtain ⟨a, ha⟩ := hex_a
  have hex_w : ∃ w₁ : K, f.eval w₁ ≠ f.eval 0 := by
    by_contra hno
    push Not at hno
    exact hnc ⟨f.eval 0, Polynomial.funext fun t ↦ by simp [hno t]⟩
  obtain ⟨w₁, hw₁⟩ := hex_w
  have hCne : Cpoly ≠ 0 := by
    intro h0
    let pt : Fin 4 × Fin 2 → K := fun p ↦ ![![a, 1], ![a, 0], ![w₁, 1], ![a, 1]] p.1 p.2
    have he := congrArg (eval pt) h0
    have hud : eval pt ud = 1 := by simp [ud, pt]
    have hfu : eval pt fu = f.eval a := by simp [fu, eval_evalPolyAt, pt]
    have hfv : eval pt fv = f.eval a := by simp [fv, eval_evalPolyAt, pt]
    have hfw : eval pt fw = f.eval w₁ := by simp [fw, eval_evalPolyAt, pt]
    have hfr : eval pt fr = f.eval a := by simp [fr, eval_evalPolyAt, pt]
    have h1 := eval_evalHomog f (X (1, 1) * X (2, 0)) ud pt (by rw [hud]; exact one_ne_zero)
    have h2 := eval_evalHomog f (fv * X (3, 0)) fu pt (by rw [hfu]; exact ha)
    simp only [Cpoly, map_sub, map_mul, map_pow, map_zero, h1, h2, hud, hfu, hfw, hfr] at he
    have harg1 : eval pt (X (1, 1)) * eval pt (X (2, 0)) / 1 = 0 := by simp [pt]
    have harg2 : eval pt fv * eval pt (X (3, 0)) / f.eval a = a := by
      simp only [eval_X, hfv, pt, Matrix.cons_val]
      exact mul_div_cancel_left₀ a ha
    rw [harg1, harg2, one_pow, one_mul] at he
    have hfac : f.eval a ^ f.natDegree * f.eval a * (f.eval w₁ - f.eval 0) = 0 := by
      linear_combination he
    exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ ha) ha) (sub_ne_zero.mpr hw₁) hfac
  -- Restrict to the principal open set Cpoly * ud * fu ≠ 0
  have hDne : Cpoly * ud * fu ≠ 0 := by
    refine mul_ne_zero (mul_ne_zero hCne (X_ne_zero _)) ?_
    intro hfu0
    have := congrArg (eval (fun _ : Fin 4 × Fin 2 ↦ a)) hfu0
    simp [fu, eval_evalPolyAt] at this
    exact ha this
  refine Generically.not_of_not ⟨Cpoly * ud * fu, hDne, fun x hx ↦ ?_⟩
  simp only [map_mul, mul_ne_zero_iff] at hx
  obtain ⟨⟨hCx, hudx⟩, hfux⟩ := hx
  rintro ⟨q, hq⟩
  rw [a1LowerTri_localEquation4_iff] at hq
  obtain ⟨hu, -, hvw1, -, hr1, -, hwr⟩ := hq
  have hzc : q.2.2.1.1 = x (1, 1) * x (2, 0) / x (0, 1) := by
    have : q.1.2 = x (0, 1) := (congrArg Prod.snd hu).symm
    rw [this] at hvw1
    exact eq_div_of_mul_eq (by simpa [ud] using hudx) (by linear_combination -hvw1)
  have htc : q.2.2.2.1 = f.eval (x (1, 0)) * x (3, 0) / f.eval (x (0, 0)) := by
    have : q.1.1 = x (0, 0) := (congrArg Prod.fst hu).symm
    rw [this] at hr1
    exact eq_div_of_mul_eq (by simpa [fu, eval_evalPolyAt] using hfux) (by linear_combination -hr1)
  apply hCx
  have h1 := eval_evalHomog f (X (1, 1) * X (2, 0)) ud x hudx
  have h2 := eval_evalHomog f (fv * X (3, 0)) fu x hfux
  simp only [Cpoly, map_sub, map_mul, map_pow, h1, h2]
  simp only [ud, fu, fv, fw, fr, eval_X, eval_evalPolyAt] at hwr ⊢
  rw [← hzc, ← htc]
  linear_combination (x (0, 1) ^ f.natDegree * f.eval (x (0, 0)) ^ f.natDegree) * hwr

/-- The affine-linear function `e(c, d) = α c + β d + γ`. -/
def affineE (α β γ : K) (l : K × K) : K := α * l.1 + β * l.2 + γ

/-- **Quadratic obstruction for affine-linear `e(c, d) = α c + β d + γ` with `β ≠ 0`:**
over every algebraically closed field of characteristic zero, generic inputs admit **two distinct
outputs** for `A(c, d) = [[1, 0, 0], [c, d, 0], [0, 0, α c + β d + γ]]`, refuting generic
uniqueness of outputs! -/
theorem a1LowerTri_affine_d_not_generically_unique [IsAlgClosed K] [CharZero K]
    (α β γ : K) (hβ : β ≠ 0) (R : Quadruple (K × K) → Quadruple (K × K)) :
    ¬ Generically fun x : Fin 4 × Fin 2 → K ↦
      ∀ q' : Quadruple (K × K),
        LocalEquation4 (a1LowerTriBlock (affineE α β γ))
          ((x (0, 0), x (0, 1)), (x (1, 0), x (1, 1)), (x (2, 0), x (2, 1)), (x (3, 0), x (3, 1))) q' ↔
          q' = R ((x (0, 0), x (0, 1)), (x (1, 0), x (1, 1)), (x (2, 0), x (2, 1)), (x (3, 0), x (3, 1))) := by
  -- Define the quadratic coefficients A2, A1, A0 in 𝔸⁸ (in terms of x = (xc,xd,yc,yd,zc,zd,tc,td))
  let xc : MvPolynomial (Fin 4 × Fin 2) K := X (0, 0)
  let xd : MvPolynomial (Fin 4 × Fin 2) K := X (0, 1)
  let yc : MvPolynomial (Fin 4 × Fin 2) K := X (1, 0)
  let yd : MvPolynomial (Fin 4 × Fin 2) K := X (1, 1)
  let zc : MvPolynomial (Fin 4 × Fin 2) K := X (2, 0)
  let zd : MvPolynomial (Fin 4 × Fin 2) K := X (2, 1)
  let tc : MvPolynomial (Fin 4 × Fin 2) K := X (3, 0)
  let td : MvPolynomial (Fin 4 × Fin 2) K := X (3, 1)
  let ex : MvPolynomial (Fin 4 × Fin 2) K := C α * xc + C β * xd + C γ
  let ey : MvPolynomial (Fin 4 × Fin 2) K := C α * yc + C β * yd + C γ
  let ez : MvPolynomial (Fin 4 × Fin 2) K := C α * zc + C β * zd + C γ
  let et : MvPolynomial (Fin 4 × Fin 2) K := C α * tc + C β * td + C γ
  let vc : MvPolynomial (Fin 4 × Fin 2) K := xc * zc + yc * zd
  let P_ : MvPolynomial (Fin 4 × Fin 2) K := xd * zc
  let Q_ : MvPolynomial (Fin 4 × Fin 2) K := yd * zd
  let S1 : MvPolynomial (Fin 4 × Fin 2) K := C α * (ex * tc) + C β * (ey * td)
  let S2 : MvPolynomial (Fin 4 × Fin 2) K := C α * P_ + C β * Q_
  let A2 : MvPolynomial (Fin 4 × Fin 2) K := -C β * (ez * et - C γ * C γ)
  let A1 : MvPolynomial (Fin 4 × Fin 2) K :=
    C γ * S1 + C β * C γ * S2 - (C α * vc + C γ) * (ez * et - C γ * C γ)
  let A0 : MvPolynomial (Fin 4 × Fin 2) K := S2 * (S1 + C γ * (C α * vc + C γ))
  let disc : MvPolynomial (Fin 4 × Fin 2) K := A1 * A1 - 4 * A2 * A0
  let evRes : MvPolynomial (Fin 4 × Fin 2) K := C β * S2 - C γ * (C α * vc + C γ)
  let D : MvPolynomial (Fin 4 × Fin 2) K := A2 * A0 * disc * S1 * evRes
  -- Prove D ≠ 0 using our explicit witness: s = 1 if γ = 0, else s = 2 * γ / β!
  have hD_ne : D ≠ 0 := by
    intro h0
    have heval_s : ∀ s : K,
        let pt : Fin 4 × Fin 2 → K := fun p ↦ ![![0, s], ![0, s], ![0, s], ![0, s]] p.1 p.2
        eval pt A2 = -β * ((β * s + γ) * (β * s + γ) - γ * γ) ∧
        eval pt A1 = γ * (β * ((β * s + γ) * s)) + β * γ * (β * (s * s)) -
          γ * ((β * s + γ) * (β * s + γ) - γ * γ) ∧
        eval pt A0 = (β * (s * s)) * (β * ((β * s + γ) * s) + γ * γ) ∧
        eval pt S1 = β * ((β * s + γ) * s) ∧
        eval pt evRes = β * (β * (s * s)) - γ * γ := by
      intro s pt
      have hx0 : eval pt xc = 0 := by simp [xc, pt]
      have hx1 : eval pt xd = s := by simp [xd, pt]
      have hy0 : eval pt yc = 0 := by simp [yc, pt]
      have hy1 : eval pt yd = s := by simp [yd, pt]
      have hz0 : eval pt zc = 0 := by simp [zc, pt]
      have hz1 : eval pt zd = s := by simp [zd, pt]
      have ht0 : eval pt tc = 0 := by simp [tc, pt]
      have ht1 : eval pt td = s := by simp [td, pt]
      have hex : eval pt ex = β * s + γ := by simp [ex, hx0, hx1]
      have hey : eval pt ey = β * s + γ := by simp [ey, hy0, hy1]
      have hez : eval pt ez = β * s + γ := by simp [ez, hz0, hz1]
      have het : eval pt et = β * s + γ := by simp [et, ht0, ht1]
      have hvc : eval pt vc = 0 := by simp [vc, hx0, hy0]
      have hP : eval pt P_ = 0 := by simp [P_, hz0]
      have hQ : eval pt Q_ = s * s := by simp [Q_, hy1, hz1]
      have hS1 : eval pt S1 = β * ((β * s + γ) * s) := by simp [S1, hey, ht0, ht1]
      have hS2 : eval pt S2 = β * (s * s) := by simp [S2, hP, hQ]
      refine ⟨?_, ?_, ?_, hS1, ?_⟩
      · simp [A2, hez, het]
      · simp [A1, hS1, hS2, hvc, hez, het]
      · simp [A0, hS1, hS2, hvc]
      · simp [evRes, hS2, hvc]
    by_cases hγ : γ = 0
    · obtain ⟨h1, h2, h3, h4, h5⟩ := heval_s 1
      have he := congrArg (eval (fun p : Fin 4 × Fin 2 ↦ ![![0, (1 : K)], ![0, 1], ![0, 1], ![0, 1]] p.1 p.2)) h0
      simp only [D, disc, map_mul, map_sub, map_ofNat, map_zero] at he
      rw [h1, h2, h3, h4, h5, hγ] at he
      have hfac : -(4 * β ^ 16) = 0 := by linear_combination he
      have h4' : (4 : K) ≠ 0 := by norm_num
      exact neg_ne_zero.mpr (mul_ne_zero h4' (pow_ne_zero 16 hβ)) hfac
    · let s : K := 2 * γ / β
      obtain ⟨h1, h2, h3, h4, h5⟩ := heval_s s
      have he := congrArg (eval (fun p : Fin 4 × Fin 2 ↦ ![![0, s], ![0, s], ![0, s], ![0, s]] p.1 p.2)) h0
      simp only [D, disc, map_mul, map_sub, map_ofNat, map_zero] at he
      rw [h1, h2, h3, h4, h5] at he
      have hfac : -(3628800 * γ ^ 16) = 0 := by
        dsimp only [s] at he
        field_simp [hβ] at he
        linear_combination he
      have hc : (3628800 : K) ≠ 0 := by norm_num
      exact neg_ne_zero.mpr (mul_ne_zero hc (pow_ne_zero 16 hγ)) hfac
  -- Now on the principal open set D ≠ 0, exhibit two distinct solutions!
  refine Generically.not_of_not ⟨D, hD_ne, fun x hx huniq ↦ ?_⟩
  simp only [D, map_mul, mul_ne_zero_iff] at hx
  obtain ⟨⟨⟨⟨hA2, hA0⟩, hdisc⟩, hS1⟩, hevRes⟩ := hx
  let a2 := eval x A2; let a1 := eval x A1; let a0 := eval x A0
  have ha2 : a2 ≠ 0 := hA2
  -- Degree-2 polynomial a2 * T^2 + a1 * T + a0 over algebraically closed K
  let Qp : Polynomial K := Polynomial.C a2 * Polynomial.X ^ 2 + Polynomial.C a1 * Polynomial.X + Polynomial.C a0
  have hQp_deg : Qp.degree ≠ 0 := by
    have hnat : Qp.natDegree = 2 := by
      have hdeg2 : (Polynomial.C a2 * Polynomial.X ^ 2).natDegree = 2 := by
        rw [Polynomial.natDegree_C_mul_X_pow 2 a2 ha2]
      have hdeg1 : (Polynomial.C a1 * Polynomial.X + Polynomial.C a0).natDegree < 2 := by
        calc (Polynomial.C a1 * Polynomial.X + Polynomial.C a0).natDegree
            ≤ max (Polynomial.C a1 * Polynomial.X).natDegree (Polynomial.C a0).natDegree :=
              Polynomial.natDegree_add_le _ _
          _ ≤ max 1 0 := by
              gcongr
              · exact (Polynomial.natDegree_mul_le).trans (by simp)
              · simp
          _ < 2 := by norm_num
      have hadd : Qp = Polynomial.C a2 * Polynomial.X ^ 2 + (Polynomial.C a1 * Polynomial.X + Polynomial.C a0) := by
        simp only [Qp]; ring
      rw [hadd, Polynomial.natDegree_add_eq_left_of_natDegree_lt (by omega), hdeg2]
    intro h0
    have := Polynomial.natDegree_eq_zero_iff_degree_le_zero.mpr (le_of_eq h0)
    omega
  obtain ⟨r1, hr1⟩ := IsAlgClosed.exists_root Qp hQp_deg
  have hr1_eq : a2 * r1 * r1 + a1 * r1 + a0 = 0 := by
    have : Qp.eval r1 = 0 := hr1
    simp only [Qp, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
      Polynomial.eval_C, Polynomial.eval_X] at this
    linear_combination this
  let r2 : K := -a1 / a2 - r1
  have hr2_eq : a2 * r2 * r2 + a1 * r2 + a0 = 0 := by
    have : a2 * r2 * r2 + a1 * r2 + a0 = a2 * r1 * r1 + a1 * r1 + a0 := by
      simp only [r2]; field_simp [ha2]; ring
    rw [this, hr1_eq]
  have hr12_ne : r1 ≠ r2 := by
    intro heq
    have h2 : 2 * a2 * r1 + a1 = 0 := by
      simp only [r2] at heq
      have hsum : (2 : K) * r1 = -a1 / a2 := by linear_combination heq
      have hmul := congrArg (· * a2) hsum
      rw [div_mul_cancel₀ _ ha2] at hmul
      linear_combination hmul
    have hdisc0 : a1 * a1 - 4 * a2 * a0 = 0 := by
      linear_combination (2 * a2 * r1 + a1) * h2 - 4 * a2 * hr1_eq
    exact hdisc (by simpa [disc, a1, a2, a0] using hdisc0)
  -- Helper: any root r of a2 * r^2 + a1 * r + a0 = 0 yields a valid solution of LocalEquation4!
  have mk_sol : ∀ r : K, a2 * r * r + a1 * r + a0 = 0 →
      ∃ q' : Quadruple (K × K), q'.2.1.2 = r ∧
        LocalEquation4 (a1LowerTriBlock (affineE α β γ))
          ((x (0, 0), x (0, 1)), (x (1, 0), x (1, 1)), (x (2, 0), x (2, 1)), (x (3, 0), x (3, 1))) q' := by
    intro r hr
    have hr0 : r ≠ 0 := by
      intro h0; subst h0; simp at hr; exact hA0 hr
    have hev0 : α * eval x vc + β * r + γ ≠ 0 := by
      intro hev
      have hbr : β * r = -(α * eval x vc + γ) := by linear_combination hev
      -- Substitute β * r = -(α * vc + γ) into β * (a2 * r^2 + a1 * r + a0) = 0
      have hnum :
          (eval x S1 + γ * (α * eval x vc + β * r + γ)) * (eval x S2 + γ * r) -
            eval x ez * eval x et * r * (α * eval x vc + β * r + γ) =
              a2 * r * r + a1 * r + a0 := by
        simp only [a2, a1, a0, A2, A1, A0, map_mul, map_add, map_sub, map_neg, eval_C]
        ring
      rw [hev, mul_zero, add_zero, mul_zero, sub_zero] at hnum
      have hprod0 : eval x S1 * (β * (eval x S2 + γ * r)) = 0 := by
        linear_combination β * (hnum.trans hr)
      have h2 : β * (eval x S2 + γ * r) = eval x evRes := by
        simp only [evRes, map_sub, map_mul, map_add, eval_C]
        linear_combination γ * hbr
      rw [h2] at hprod0
      exact mul_ne_zero hS1 hevRes hprod0
    let v : K × K := (eval x vc, r)
    let w : K × K := (eval x P_ / r, eval x Q_ / r)
    let rc : K := eval x ex * x (3, 0) / affineE α β γ v
    let rd : K := eval x ey * x (3, 1) / affineE α β γ v
    refine ⟨((x (0, 0), x (0, 1)), v, w, (rc, rd)), rfl, ?_⟩
    rw [a1LowerTri_localEquation4_iff]
    have hev_eq : affineE α β γ v = α * eval x vc + β * r + γ := rfl
    have hev_ne : affineE α β γ v ≠ 0 := by rwa [hev_eq]
    refine ⟨rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp [v, vc, xc, zc, yc, zd]
    · simp only [v, w, P_, xd, zc, map_mul, eval_X]
      exact mul_div_cancel₀ _ hr0
    · simp only [v, w, Q_, yd, zd, map_mul, eval_X]
      exact mul_div_cancel₀ _ hr0
    · simp only [rc, ex, xc, xd, affineE, map_add, map_mul, eval_C, eval_X]
      exact mul_div_cancel₀ _ hev_ne
    · simp only [rd, ey, yc, yd, affineE, map_add, map_mul, eval_C, eval_X]
      exact mul_div_cancel₀ _ hev_ne
    · -- Verify e(w) * e(r) = e(z) * e(t) directly from a2 * r^2 + a1 * r + a0 = 0!
      have hew : affineE α β γ w = (eval x S2 + γ * r) / r := by
        simp only [affineE, w, S2, map_add, map_mul, eval_C]
        field_simp [hr0]
      have her : affineE α β γ (rc, rd) = (eval x S1 + γ * affineE α β γ v) / affineE α β γ v := by
        have hden : α * v.1 + β * v.2 + γ ≠ 0 := hev_ne
        simp only [affineE, rc, rd, S1, tc, td, map_add, map_mul, eval_C, eval_X]
        field_simp [hden]
      rw [hew, her]
      have hez : affineE α β γ (x (2, 0), x (2, 1)) = eval x ez := by
        simp [affineE, ez, zc, zd]
      have het : affineE α β γ (x (3, 0), x (3, 1)) = eval x et := by
        simp [affineE, et, tc, td]
      rw [hez, het]
      field_simp [hr0, hev_ne]
      have hnum :
          (eval x S2 + γ * r) * (eval x S1 + γ * (α * eval x vc + β * r + γ)) -
            eval x ez * eval x et * r * (α * eval x vc + β * r + γ) =
              a2 * r * r + a1 * r + a0 := by
        simp only [a2, a1, a0, A2, A1, A0, map_mul, map_add, map_sub, map_neg, eval_C]
        ring
      rw [hev_eq]
      linear_combination hnum.trans hr
  obtain ⟨q1, hq1v, hq1⟩ := mk_sol r1 hr1_eq
  obtain ⟨q2, hq2v, hq2⟩ := mk_sol r2 hr2_eq
  have heq1 := (huniq q1).mp hq1
  have heq2 := (huniq q2).mp hq2
  exact hr12_ne (hq1v.symm.trans (congrArg (fun t : Quadruple (K × K) ↦ t.2.1.2) (heq1.trans heq2.symm))
    |>.trans hq2v)

/-- **Complete no-go for the entire `CoupledOneSided` affine-linear class:**
over every algebraically closed field of characteristic zero, NO family of the form
`A(c, d) = [[1, 0, 0], [c, d, 0], [0, 0, α c + β d + γ]]` is two-sided birational! -/
theorem a1LowerTri_affine_not_birational [IsAlgClosed K] [CharZero K]
    (α β γ : K) (R R' : Quadruple (K × K) → Quadruple (K × K))
    (huniq : Generically fun x : Fin 4 × Fin 2 → K ↦
      ∀ q' : Quadruple (K × K),
        LocalEquation4 (a1LowerTriBlock (affineE α β γ))
          ((x (0, 0), x (0, 1)), (x (1, 0), x (1, 1)), (x (2, 0), x (2, 1)), (x (3, 0), x (3, 1))) q' ↔
          q' = R ((x (0, 0), x (0, 1)), (x (1, 0), x (1, 1)), (x (2, 0), x (2, 1)), (x (3, 0), x (3, 1))))
    (hinv : Generically fun x : Fin 4 × Fin 2 → K ↦
      ∀ q : Quadruple (K × K),
        LocalEquation4 (a1LowerTriBlock (affineE α β γ)) q
          ((x (0, 0), x (0, 1)), (x (1, 0), x (1, 1)), (x (2, 0), x (2, 1)), (x (3, 0), x (3, 1))) ↔
          q = R' ((x (0, 0), x (0, 1)), (x (1, 0), x (1, 1)), (x (2, 0), x (2, 1)), (x (3, 0), x (3, 1)))) :
    False := by
  by_cases hβ : β = 0
  · subst hβ
    by_cases hα : α = 0
    · -- Constant e = γ: scaling (v.2, w.1, w.2) by λ = 2 refutes huniq!
      subst hα
      have haff : affineE (0 : K) 0 γ = fun _ ↦ γ := by funext l; simp [affineE]
      rw [haff] at huniq
      -- Pick a point in the generic open set where x(1,1) * x(2,1) ≠ 0 (so v.2 ≠ 0!)
      have hne0 : (X (1, 1) * X (2, 1) : MvPolynomial (Fin 4 × Fin 2) K) ≠ 0 :=
        mul_ne_zero (X_ne_zero _) (X_ne_zero _)
      have hboth := huniq.and ⟨X (1, 1) * X (2, 1), hne0, fun x hx ↦ hx⟩
      obtain ⟨D, hD, H⟩ := hboth
      have hex : ∃ x : Fin 4 × Fin 2 → K, eval x D ≠ 0 := by
        by_contra hno; push Not at hno
        exact hD (MvPolynomial.funext fun x ↦ by rw [hno x, map_zero])
      obtain ⟨x, hx⟩ := hex
      obtain ⟨hux, hyz⟩ := H x hx
      let q := ((x (0, 0), x (0, 1)), (x (1, 0), x (1, 1)), (x (2, 0), x (2, 1)), (x (3, 0), x (3, 1)))
      have hsol : LocalEquation4 (a1LowerTriBlock (fun _ ↦ γ)) q (R q) := (hux (R q)).mpr rfl
      have hv2_ne : (R q).2.1.2 ≠ 0 := by
        rw [a1LowerTri_localEquation4_iff] at hsol
        intro h0
        have hmul := hsol.2.2.2.1
        rw [h0, zero_mul] at hmul
        exact hyz (by simpa [q] using hmul.symm)
      have hsol2 := a1LowerTri_const_e_scaling γ hsol (lam := (2 : K)) (by norm_num)
      have heq := (hux _).mp hsol2
      have hv2_eq : 2 * (R q).2.1.2 = (R q).2.1.2 :=
        congrArg (fun t : Quadruple (K × K) ↦ t.2.1.2) heq
      have : (R q).2.1.2 = 0 := by linear_combination hv2_eq
      exact hv2_ne this
    · -- Non-constant e(c) = α c + γ: refute hinv using a1LowerTri_indep_d_not_surjective!
      let f : Polynomial K := Polynomial.C α * Polynomial.X + Polynomial.C γ
      have hfeq : affineE α 0 γ = fun l ↦ f.eval l.1 := by
        funext l; simp [affineE, f]
      have hnc : ¬ ∃ c₀ : K, f = Polynomial.C c₀ := by
        rintro ⟨c₀, hc₀⟩
        have h1 := congrArg (Polynomial.eval 1) hc₀
        have h0 := congrArg (Polynomial.eval 0) hc₀
        simp only [f, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
          Polynomial.eval_X, mul_one, mul_zero, zero_add] at h1 h0
        exact hα (by linear_combination h1 - h0)
      rw [hfeq] at hinv
      exact a1LowerTri_indep_d_not_surjective f hnc (hinv.mono fun x hx ↦ ⟨R' _, (hx _).mpr rfl⟩)
  · exact a1LowerTri_affine_d_not_generically_unique α β γ hβ R huniq

end A1LowerTri

/-! ### `SL₂` lower-triangular obstruction and the 2-to-2 full-`2 × 2` correspondence -/

section SL2AndA1Full

variable {K : Type*} [Field K]

/-- In the `SL₂` lower-triangular family `A(a, c) = [[a, 0, 0], [c, a⁻¹, 0], [0, 0, e(a, c)]]`
(with `a ≠ 0`), every solution of `LocalEquation4` satisfies `e u * e v = e x * e y`, completely
independent of `t`! -/
theorem sl2LowerTri_e_prod_eq (e : K × K → K)
    (q q' : Quadruple (K × K))
    (ha_t : q.2.2.2.1 ≠ 0) (ha_r : q'.2.2.2.1 ≠ 0)
    (h : LocalEquation4
      (fun l : K × K ↦ !![l.1, 0, 0; l.2, l.1⁻¹, 0; 0, 0, e l]) q q') :
    e q'.1 * e q'.2.1 = e q.1 * e q.2.1 := by
  have hA : ∀ l : K × K, IsShapeA !![l.1, 0, 0; l.2, l.1⁻¹, 0; 0, 0, e l] := fun l ↦ by
    simp [IsShapeA]
  rw [shapeA_localEquation4_iff _ hA] at h
  obtain ⟨-, h22, -, -, h44, -⟩ := h
  simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val, Matrix.empty_val',
    Matrix.cons_val_fin_one] at h22 h44
  have hmul : (e q'.1 * q'.2.2.2.1) * (e q'.2.1 * (q'.2.2.2.1)⁻¹) =
      (e q.1 * q.2.2.2.1) * (e q.2.1 * (q.2.2.2.1)⁻¹) := by rw [h22, h44]
  calc e q'.1 * e q'.2.1
      = (e q'.1 * e q'.2.1) * (q'.2.2.2.1 * (q'.2.2.2.1)⁻¹) := by rw [mul_inv_cancel₀ ha_r, mul_one]
    _ = (e q'.1 * q'.2.2.2.1) * (e q'.2.1 * (q'.2.2.2.1)⁻¹) := by ring
    _ = (e q.1 * q.2.2.2.1) * (e q.2.1 * (q.2.2.2.1)⁻¹) := hmul
    _ = (e q.1 * e q.2.1) * (q.2.2.2.1 * (q.2.2.2.1)⁻¹) := by ring
    _ = e q.1 * e q.2.1 := by rw [mul_inv_cancel₀ ha_t, mul_one]

/-- The 3-parameter `a = 1` block `[[1, b], [c, d]]`. -/
def a1Full2 {R : Type*} [CommRing R] (l : R × R × R) : Matrix (Fin 2) (Fin 2) R :=
  !![1, l.1; l.2.1, l.2.2]

/-- **Exact determinant conservation for `B(b, c, d) = [[1, b], [c, d]]`:**
over EVERY commutative ring `R`, the leading `2 × 2` minor of `emb12(U) emb13(V) emb23(W)` is
`det(U)` while that of `emb23(Z) emb13(Y) emb12(X)` is `det(X)`. Hence every solution of the
`3 × 3` local Yang–Baxter equation satisfies `det(U) = det(X)` unconditionally! -/
theorem a1Full_det_conserved {R : Type*} [CommRing R] {x y z u v w : R × R × R}
    (h : emb12 (a1Full2 u) * emb13 (a1Full2 v) * emb23 (a1Full2 w) =
      emb23 (a1Full2 z) * emb13 (a1Full2 y) * emb12 (a1Full2 x)) :
    (a1Full2 u).det = (a1Full2 x).det := by
  have h01 := congrFun (congrFun h 0) 1
  have h10 := congrFun (congrFun h 1) 0
  have h11 := congrFun (congrFun h 1) 1
  simp [emb12, emb13, emb23, a1Full2] at h01 h10 h11
  simp only [a1Full2, Matrix.det_fin_two_of]
  linear_combination h11 - u.2.1 * h01 - x.1 * h10

/-- The 3-parameter `ShapeA` block `[[1, b, 0], [c, d, 0], [0, 0, d - b c + 1]]`. -/
def a1FullDetBlock (l : K × K × K) : Matrix (Fin 3) (Fin 3) K :=
  !![1, l.1, 0; l.2.1, l.2.2, 0; 0, 0, l.2.2 - l.1 * l.2.1 + 1]

/-- **Explicit 2-output rational witness for `[[1, b, 0], [c, d, 0], [0, 0, d - b c + 1]]`:**
at the all-equal invertible input `X = Y = Z = T = (1, 1, 3)` (`det = 2`, `e = 3`), there are
**two distinct explicit rational outputs** over every field of characteristic zero:
- `q₁'` (decoupled branch, `det V = 2`), and
- `q₂'` (coupled branch, `det V = -7 / 4`). -/
theorem a1Full_det_plus_one_two_outputs [CharZero K] :
    let p : K × K × K := (1, 1, 3)
    let q : Quadruple (K × K × K) := (p, p, p, p)
    let u : K × K × K := (1 / 2, 2, 3)
    let q₁' : Quadruple (K × K × K) := (u, (1 / 4, 4, 3), (1 / 2, 2, 3), (1, 1, 3))
    let q₂' : Quadruple (K × K × K) := (u, (-7 / 32, 4, -21 / 8), (1 / 2, -16 / 7, -24 / 7), (1, -4, -12))
    q₁' ≠ q₂' ∧
    LocalEquation4 a1FullDetBlock q q₁' ∧
    LocalEquation4 a1FullDetBlock q q₂' := by
  intro p q u q₁' q₂'
  have hA : ∀ l : K × K × K, IsShapeA (a1FullDetBlock l) := fun l ↦ by
    simp [IsShapeA, a1FullDetBlock]
  refine ⟨?_, ?_, ?_⟩
  · intro h
    have h1 := congrArg (fun t : Quadruple (K × K × K) ↦ t.2.1.1) h
    simp only [q₁', q₂'] at h1
    norm_num at h1
  · rw [shapeA_localEquation4_iff _ hA]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · ext i j; fin_cases i <;> fin_cases j <;>
        (simp [emb12, emb13, emb23, topLeft, a1FullDetBlock, p, q, u, q₁']; try norm_num)
    · simp [a1FullDetBlock, p, q, u, q₁']
    · simp [a1FullDetBlock, p, q, u, q₁']
    · simp [a1FullDetBlock, p, q, q₁']
    · simp [a1FullDetBlock, p, q, q₁']
    · simp [a1FullDetBlock, p, q, q₁']
  · rw [shapeA_localEquation4_iff _ hA]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · ext i j; fin_cases i <;> fin_cases j <;>
        (simp [emb12, emb13, emb23, topLeft, a1FullDetBlock, p, q, u, q₂']; try norm_num)
    · simp [a1FullDetBlock, p, q, u, q₂']
    · simp [a1FullDetBlock, p, q, u, q₂']
    · simp [a1FullDetBlock, p, q, q₂']; norm_num
    · simp [a1FullDetBlock, p, q, q₂']; norm_num
    · simp [a1FullDetBlock, p, q, q₂']; norm_num

end SL2AndA1Full

end IntegrableSystems.Simplex.SGaugeN4.ShapeAStructure
