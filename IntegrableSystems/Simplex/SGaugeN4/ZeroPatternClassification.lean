module

public import IntegrableSystems.Simplex.SGaugeN4.Obstruction

/-!
# Complete zero-pattern classification for `LocalEquation4` at `N = 4`

This file removes the `{A₂₀ = 0}` and `{A₀₂ = 0}` assumptions of `SGaugeN4/Obstruction.lean` and
completes the classification of invertible polynomial `3 × 3` families `A : 𝔸ⁿ → GL₃(K)` over any
infinite field `K` (arbitrary dimension `n`, arbitrary polynomial degree, no characteristic-zero
assumption required):

1. **Exact symmetries of `LocalEquation4` (`localEquation4_transpose_iff`,
   `localEquation4_antiTranspose_iff`):**
   - Matrix transpose `M ↦ Mᵀ` swaps inputs and outputs:
     `LocalEquation4 L (x, y, z, t) (u, v, w, r) ↔ LocalEquation4 (transpose ∘ L) (u, v, w, r) (x, y, z, t)`.
   - Anti-transpose `M ↦ (J₃ M J₃)ᵀ` (conjugation by `(0 5)(1 4)` on `Fin 6` followed by transpose)
     preserves the direction while reversing quadruple order:
     `LocalEquation4 L (x, y, z, t) (u, v, w, r) ↔ LocalEquation4 (antiTranspose ∘ L) (t, z, y, x) (r, w, v, u)`.
2. **Unconditional separation-of-variables classification (`rhs50_zero_iff_branches`,
   `lhs05_zero_iff_branches`):** for ANY family `L : X → Matrix (Fin 3) (Fin 3) K` over ANY field
   `K` (not even polynomial), `∀ x y z t, rhs50 L x y z t = 0` holds iff `L` lies in one of three
   exact branches: `(R0)` with `L 2 0 = 0`, or the two exceptional constant-entry branches `(R1)`
   and `(R2)` with `L 2 0 = c ≠ 0`. Symmetrically for `lhs05 = 0` by transpose.
3. **Elimination of `(R1)`, `(R2)`, `R0_22`, `R0_00` (`r1_collapses_to_const`,
   `r2_collapses_to_const`, `r0_22_forces_a10_zero`, `r0_00_forces_a21_zero`):**
   for any invertible polynomial family `A` (`A.det ≠ 0`) with generically existing outputs:
   - both `A₂₀ ≠ 0` branches `(R1)` and `(R2)` force `A` to be a constant matrix (`IsConstPoly A`);
   - `(A₂₀ = 0, A₂₂ = 0)` forces `A₁₀ = 0`; and `(A₂₀ = 0, A₀₀ = 0)` forces `A₂₁ = 0`.
4. **Complete one-sided classification (`classify_one_sided_output`, `classify_one_sided_input`):**
   - Generic existence of outputs alone forces `IsConstPoly A ∨ (A 2 0 = 0 ∧ (A 1 0 = 0 ∨ A 2 1 = 0))`.
   - Generic existence of inputs alone forces `IsConstPoly A ∨ (A 0 2 = 0 ∧ (A 0 1 = 0 ∨ A 1 2 = 0))`.
5. **Complete `row2` and `col2` syzygy collapse (`row2_collapses`, `col2_collapses`):**
   in `row2 = [[a, 0, 0], [b, c, d], [0, 0, e]]` (resp. `col2 = [[a, b, 0], [0, c, 0], [0, d, e]]`),
   generic existence of outputs (resp. inputs) forces `IsConstPoly A ∨ IsShapeA A ∨ IsShapeA' A`.
6. **Grand two-sided zero-pattern classification (`classify_two_sided_zero_pattern`):**
   over ANY infinite field `K`, every polynomial family `A : Matrix (Fin 3) (Fin 3) (MvPolynomial (Fin n) K)`
   with `A.det ≠ 0` such that generically every input has at least one output AND generically every
   output has at least one input satisfies **`IsConstPoly A ∨ IsShapeA A ∨ IsShapeA' A`**.
-/

@[expose] public section

namespace IntegrableSystems.Simplex.SGaugeN4.ZeroPatternClassification

open Matrix MvPolynomial
open IntegrableSystems.Simplex.TrackT.LocalTetrahedron3x3 (emb123 emb145 emb246 emb356)
open IntegrableSystems.Simplex.GaugeFourSimplex (LocalEquation4 evalBlock3 quadOf input_entry
  output_entry)
open IntegrableSystems.Simplex.TGL2Algebraic (Generically)
open IntegrableSystems.Simplex.SGaugeN4.Obstruction (inSlot eval_inSlot inSlot_eq_zero_iff
  rhs50Poly lhs05Poly eval_rhs50Poly eval_lhs05Poly eq_zero_of_generically_eval_eq_zero
  rhs50_eq_zero_of_generically_has_output lhs05_eq_zero_of_generically_has_input
  row2_output_syzygy row2_input_syzygy_val IsShapeA IsShapeA')

/-! ### Exact symmetries of `LocalEquation4`: transpose and anti-transpose -/

section Symmetries

/-- Reverse order on `Fin 3`: `0 ↔ 2`, `1 ↔ 1`. -/
def rev3 : Fin 3 → Fin 3 := ![2, 1, 0]

theorem rev3_rev3 (i : Fin 3) : rev3 (rev3 i) = i := by
  fin_cases i <;> rfl

/-- Anti-transpose of a `3 × 3` matrix: `(i, j) ↦ (2 - j, 2 - i)`. -/
def antiTranspose {R : Type*} (M : Matrix (Fin 3) (Fin 3) R) : Matrix (Fin 3) (Fin 3) R :=
  of fun i j ↦ M (rev3 j) (rev3 i)

@[simp] theorem antiTranspose_apply {R : Type*} (M : Matrix (Fin 3) (Fin 3) R) (i j : Fin 3) :
    antiTranspose M i j = M (rev3 j) (rev3 i) := rfl

theorem antiTranspose_antiTranspose {R : Type*} (M : Matrix (Fin 3) (Fin 3) R) :
    antiTranspose (antiTranspose M) = M := by
  ext i j; simp [rev3_rev3]

section RingSymmetries

variable {R : Type*} [CommRing R]

theorem antiTranspose_det (M : Matrix (Fin 3) (Fin 3) R) :
    (antiTranspose M).det = M.det := by
  simp only [Matrix.det_fin_three, antiTranspose_apply, rev3, Matrix.cons_val]
  ring

theorem emb123_transpose (M : Matrix (Fin 3) (Fin 3) R) :
    (emb123 M)ᵀ = emb123 Mᵀ := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [emb123]

theorem emb145_transpose (M : Matrix (Fin 3) (Fin 3) R) :
    (emb145 M)ᵀ = emb145 Mᵀ := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [emb145]

theorem emb246_transpose (M : Matrix (Fin 3) (Fin 3) R) :
    (emb246 M)ᵀ = emb246 Mᵀ := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [emb246]

theorem emb356_transpose (M : Matrix (Fin 3) (Fin 3) R) :
    (emb356 M)ᵀ = emb356 Mᵀ := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [emb356]

/-- The involution `(0 5)(1 4)` on `Fin 6` induced by reversing the four tetrahedron vertices. -/
private def perm6 : Equiv.Perm (Fin 6) where
  toFun := ![5, 4, 2, 3, 1, 0]
  invFun := ![5, 4, 2, 3, 1, 0]
  left_inv i := by fin_cases i <;> rfl
  right_inv i := by fin_cases i <;> rfl

private theorem submatrix_perm6_mul (A B : Matrix (Fin 6) (Fin 6) R) :
    (A * B).submatrix perm6 perm6 = A.submatrix perm6 perm6 * B.submatrix perm6 perm6 := by
  ext i j
  simp only [Matrix.submatrix_apply, Matrix.mul_apply]
  exact (Equiv.sum_comp perm6 fun k ↦ A (perm6 i) k * B k (perm6 j)).symm

private theorem emb123_submatrix_perm6 (M : Matrix (Fin 3) (Fin 3) R) :
    (emb123 M).submatrix perm6 perm6 = emb356 (antiTranspose M)ᵀ := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [emb123, emb356, perm6, antiTranspose, rev3]

private theorem emb145_submatrix_perm6 (M : Matrix (Fin 3) (Fin 3) R) :
    (emb145 M).submatrix perm6 perm6 = emb246 (antiTranspose M)ᵀ := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [emb145, emb246, perm6, antiTranspose, rev3]

private theorem emb246_submatrix_perm6 (M : Matrix (Fin 3) (Fin 3) R) :
    (emb246 M).submatrix perm6 perm6 = emb145 (antiTranspose M)ᵀ := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [emb246, emb145, perm6, antiTranspose, rev3]

private theorem emb356_submatrix_perm6 (M : Matrix (Fin 3) (Fin 3) R) :
    (emb356 M).submatrix perm6 perm6 = emb123 (antiTranspose M)ᵀ := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [emb356, emb123, perm6, antiTranspose, rev3]

end RingSymmetries

/-- Reverse a quadruple `(x, y, z, t) ↦ (t, z, y, x)`. -/
def revQuad {X : Type*} (q : Quadruple X) : Quadruple X :=
  (q.2.2.2, q.2.2.1, q.2.1, q.1)

@[simp] theorem revQuad_revQuad {X : Type*} (q : Quadruple X) : revQuad (revQuad q) = q := by
  rcases q with ⟨x, y, z, t⟩; rfl

section FieldSymmetries

variable {K : Type*} [Field K]

/-- **Transpose symmetry of `LocalEquation4`:** transposing every block swaps inputs and outputs. -/
theorem localEquation4_transpose_iff {X : Type*} (L : X → Matrix (Fin 3) (Fin 3) K)
    (q q' : Quadruple X) :
    LocalEquation4 L q q' ↔ LocalEquation4 (fun p ↦ (L p)ᵀ) q' q := by
  simp only [LocalEquation4, TrackT.LocalTetrahedron3x3.LocalEquation]
  constructor <;> intro h
  · have ht := congrArg Matrix.transpose h
    simp only [Matrix.transpose_mul, emb123_transpose, emb145_transpose, emb246_transpose,
      emb356_transpose, Matrix.mul_assoc] at ht
    simpa only [Matrix.mul_assoc] using ht.symm
  · have ht := congrArg Matrix.transpose h
    simp only [Matrix.transpose_mul, emb123_transpose, emb145_transpose, emb246_transpose,
      emb356_transpose, Matrix.transpose_transpose, Matrix.mul_assoc] at ht
    simpa only [Matrix.mul_assoc] using ht.symm

/-- **Anti-transpose symmetry of `LocalEquation4`:** applying `antiTranspose` to every block
preserves `LocalEquation4` while reversing the order of both the input and output quadruples. -/
theorem localEquation4_antiTranspose_iff {X : Type*} (L : X → Matrix (Fin 3) (Fin 3) K)
    (q q' : Quadruple X) :
    LocalEquation4 L q q' ↔ LocalEquation4 (fun p ↦ antiTranspose (L p)) (revQuad q) (revQuad q') := by
  have hdir : ∀ (L' : X → Matrix (Fin 3) (Fin 3) K) (a b : Quadruple X),
      LocalEquation4 L' a b →
        LocalEquation4 (fun p ↦ antiTranspose (L' p)) (revQuad a) (revQuad b) := by
    intro L' a b h
    simp only [LocalEquation4, TrackT.LocalTetrahedron3x3.LocalEquation] at h ⊢
    have hs := congrArg (fun M : Matrix (Fin 6) (Fin 6) K ↦ (M.submatrix perm6 perm6)ᵀ) h
    simp only [submatrix_perm6_mul, emb123_submatrix_perm6, emb145_submatrix_perm6,
      emb246_submatrix_perm6, emb356_submatrix_perm6, Matrix.transpose_mul, emb123_transpose,
      emb145_transpose, emb246_transpose, emb356_transpose, Matrix.transpose_transpose,
      Matrix.mul_assoc] at hs
    simpa only [revQuad, Matrix.mul_assoc] using hs
  constructor
  · exact hdir L q q'
  · intro h
    have h' := hdir (fun p ↦ antiTranspose (L p)) (revQuad q) (revQuad q') h
    simpa only [antiTranspose_antiTranspose, revQuad_revQuad] using h'

end FieldSymmetries

end Symmetries

/-! ### Unconditional separation-of-variables classification of `rhs50 = 0` and `lhs05 = 0` -/

section SeparationOfVariables

variable {K X : Type*} [Field K]

/-- Pointwise `(6, 1)` entry of the input product `emb356(t) emb246(z) emb145(y) emb123(x)`. -/
def rhs50Val (L : X → Matrix (Fin 3) (Fin 3) K) (x y z t : X) : K :=
  L t 2 0 * L x 2 0 + L t 2 1 * L x 0 0 * L y 2 0 +
    L t 2 2 * (L x 0 0 * L y 1 0 * L z 2 1 + L x 1 0 * L z 2 0)

/-- Pointwise `(1, 6)` entry of the output product `emb123(u) emb145(v) emb246(w) emb356(r)`. -/
def lhs05Val (L : X → Matrix (Fin 3) (Fin 3) K) (u v w r : X) : K :=
  L u 0 2 * L r 0 2 + L u 0 0 * L v 0 2 * L r 1 2 +
    L r 2 2 * (L u 0 0 * L v 0 1 * L w 1 2 + L u 0 1 * L w 0 2)

theorem lhs05Val_eq_rhs50Val_transpose (L : X → Matrix (Fin 3) (Fin 3) K) (u v w r : X) :
    lhs05Val L u v w r = rhs50Val (fun p ↦ (L p)ᵀ) u v w r := by
  simp only [lhs05Val, rhs50Val, Matrix.transpose_apply]
  ring

/-- The three exact branches of `rhs50 = 0` for an arbitrary family `L : X → M₃(K)`. -/
def Rhs50Branches (L : X → Matrix (Fin 3) (Fin 3) K) : Prop :=
  -- (R0): L₂₀ ≡ 0 and one of L₂₂, L₀₀, L₁₀, L₂₁ vanishes identically
  ((∀ p, L p 2 0 = 0) ∧
    ((∀ p, L p 2 2 = 0) ∨ (∀ p, L p 0 0 = 0) ∨ (∀ p, L p 1 0 = 0) ∨ (∀ p, L p 2 1 = 0))) ∨
  -- (R1): L₂₀ ≡ c ≠ 0, L₂₁ ≡ α, L₀₀ ≡ β with α β + c = 0, and (L₂₂ ≡ 0 or L₁₀ constant)
  (∃ c α β : K, c ≠ 0 ∧ α * β + c = 0 ∧
    (∀ p, L p 2 0 = c ∧ L p 2 1 = α ∧ L p 0 0 = β) ∧
    ((∀ p, L p 2 2 = 0) ∨ ∃ γ : K, ∀ p, L p 1 0 = γ)) ∨
  -- (R2): L₂₀ ≡ c ≠ 0, L₁₀ ≡ γ, L₂₂ ≡ δ with γ δ + c = 0, and (L₀₀ ≡ 0 or L₂₁ constant)
  (∃ c γ δ : K, c ≠ 0 ∧ γ * δ + c = 0 ∧
    (∀ p, L p 2 0 = c ∧ L p 1 0 = γ ∧ L p 2 2 = δ) ∧
    ((∀ p, L p 0 0 = 0) ∨ ∃ α : K, ∀ p, L p 2 1 = α))

/-- Helper for the reduced equation `L₂₀(t) L₂₀(x) + L₂₁(t) L₀₀(x) L₂₀(y) = 0` when `L₂₀ ≢ 0`. -/
private theorem solve_reduced_r1 {L : X → Matrix (Fin 3) (Fin 3) K}
    {p₀ : X} (hp₀ : L p₀ 2 0 ≠ 0)
    (hred : ∀ x y t : X, L t 2 0 * L x 2 0 + L t 2 1 * L x 0 0 * L y 2 0 = 0) :
    ∃ c α β : K, c ≠ 0 ∧ α * β + c = 0 ∧
      ∀ p, L p 2 0 = c ∧ L p 2 1 = α ∧ L p 0 0 = β := by
  have h1 : ∀ y : X, L p₀ 2 0 * L p₀ 2 0 + L p₀ 2 1 * L p₀ 0 0 * L y 2 0 = 0 :=
    fun y ↦ hred p₀ y p₀
  have h21_00 : L p₀ 2 1 * L p₀ 0 0 ≠ 0 := by
    intro h0
    have := h1 p₀
    rw [h0, zero_mul, add_zero] at this
    exact mul_ne_zero hp₀ hp₀ this
  have h20_const : ∀ y : X, L y 2 0 = L p₀ 2 0 := by
    intro y
    have hy := h1 y
    have hp := h1 p₀
    have hdiff : L p₀ 2 1 * L p₀ 0 0 * (L y 2 0 - L p₀ 2 0) = 0 := by linear_combination hy - hp
    exact sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_left h21_00)
  have hprod : ∀ x t : X, L t 2 1 * L x 0 0 = -L p₀ 2 0 := by
    intro x t
    have hxt := hred x p₀ t
    rw [h20_const t, h20_const x] at hxt
    have hfac : L p₀ 2 0 * (L t 2 1 * L x 0 0 + L p₀ 2 0) = 0 := by linear_combination hxt
    exact eq_neg_of_add_eq_zero_left ((mul_eq_zero.mp hfac).resolve_left hp₀)
  have h21_ne : L p₀ 2 1 ≠ 0 := left_ne_zero_of_mul h21_00
  have h00_ne : L p₀ 0 0 ≠ 0 := right_ne_zero_of_mul h21_00
  have h00_const : ∀ x : X, L x 0 0 = L p₀ 0 0 := by
    intro x
    have hdiff : L p₀ 2 1 * (L x 0 0 - L p₀ 0 0) = 0 := by
      linear_combination hprod x p₀ - hprod p₀ p₀
    exact sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_left h21_ne)
  have h21_const : ∀ t : X, L t 2 1 = L p₀ 2 1 := by
    intro t
    have hdiff : L p₀ 0 0 * (L t 2 1 - L p₀ 2 1) = 0 := by
      linear_combination hprod p₀ t - hprod p₀ p₀
    exact sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_left h00_ne)
  refine ⟨L p₀ 2 0, L p₀ 2 1, L p₀ 0 0, hp₀, ?_,
    fun p ↦ ⟨h20_const p, h21_const p, h00_const p⟩⟩
  linear_combination hprod p₀ p₀

/-- **Unconditional separation-of-variables classification of `rhs50 = 0`** over any field `K` and
any type `X` (without assuming `L 2 0 = 0` or polynomiality). -/
theorem rhs50_zero_iff_branches (L : X → Matrix (Fin 3) (Fin 3) K) :
    (∀ x y z t : X, rhs50Val L x y z t = 0) ↔ Rhs50Branches L := by
  constructor
  · intro h
    by_cases h20 : ∀ p, L p 2 0 = 0
    · -- Branch (R0)
      left
      refine ⟨h20, ?_⟩
      by_contra hnone
      push Not at hnone
      obtain ⟨⟨t, ht⟩, ⟨x, hx⟩, ⟨y, hy⟩, ⟨z, hz⟩⟩ := hnone
      have hev := h x y z t
      simp only [rhs50Val, h20, mul_zero, add_zero, zero_add] at hev
      exact mul_ne_zero ht (mul_ne_zero (mul_ne_zero hx hy) hz) hev
    · -- Branch with L 2 0 ≢ 0
      push Not at h20
      obtain ⟨p₀, hp₀⟩ := h20
      by_cases h22 : ∀ p, L p 2 2 = 0
      · -- Subcase 1a: L 2 2 ≡ 0 → (R1)
        have hred : ∀ x y t, L t 2 0 * L x 2 0 + L t 2 1 * L x 0 0 * L y 2 0 = 0 := by
          intro x y t
          have := h x y p₀ t
          simpa only [rhs50Val, h22 t, zero_mul, add_zero] using this
        obtain ⟨c, α, β, hc, hrel, hall⟩ := solve_reduced_r1 hp₀ hred
        exact Or.inr (Or.inl ⟨c, α, β, hc, hrel, hall, Or.inl h22⟩)
      · push Not at h22
        obtain ⟨t₂, ht₂⟩ := h22
        -- Since L t₂ 2 2 ≠ 0, g(x,y,z) = L x 0 0 * L y 1 0 * L z 2 1 + L x 1 0 * L z 2 0
        -- is independent of z.
        have hg_indep : ∀ x y z₁ z₂ : X,
            L x 0 0 * L y 1 0 * (L z₁ 2 1 - L z₂ 2 1) + L x 1 0 * (L z₁ 2 0 - L z₂ 2 0) = 0 := by
          intro x y z₁ z₂
          have h1 := h x y z₁ t₂
          have h2 := h x y z₂ t₂
          simp only [rhs50Val] at h1 h2
          have hdiff : L t₂ 2 2 *
              (L x 0 0 * L y 1 0 * (L z₁ 2 1 - L z₂ 2 1) + L x 1 0 * (L z₁ 2 0 - L z₂ 2 0)) = 0 := by
            linear_combination h1 - h2
          exact (mul_eq_zero.mp hdiff).resolve_left ht₂
        by_cases h10 : ∀ p, L p 1 0 = 0
        · -- Subcase 1b(i): L 1 0 ≡ 0 → (R1)
          have hred : ∀ x y t, L t 2 0 * L x 2 0 + L t 2 1 * L x 0 0 * L y 2 0 = 0 := by
            intro x y t
            have := h x y p₀ t
            simpa only [rhs50Val, h10, mul_zero, zero_mul, add_zero] using this
          obtain ⟨c, α, β, hc, hrel, hall⟩ := solve_reduced_r1 hp₀ hred
          exact Or.inr (Or.inl ⟨c, α, β, hc, hrel, hall, Or.inr ⟨0, h10⟩⟩)
        · push Not at h10
          obtain ⟨x₁, hx₁⟩ := h10
          by_cases h00 : ∀ p, L p 0 0 = 0
          · -- Subcase 1b(ii) with L 0 0 ≡ 0 → (R2)
            have h20_const : ∀ z : X, L z 2 0 = L p₀ 2 0 := by
              intro z
              have hz := hg_indep x₁ p₀ z p₀
              simp only [h00, zero_mul, zero_add] at hz
              exact sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left hx₁)
            have hprod : ∀ x t : X, L t 2 2 * L x 1 0 = -L p₀ 2 0 := by
              intro x t
              have hxt := h x p₀ p₀ t
              simp only [rhs50Val, h00, mul_zero, zero_mul, add_zero, zero_add, h20_const] at hxt
              have hfac : L p₀ 2 0 * (L t 2 2 * L x 1 0 + L p₀ 2 0) = 0 := by linear_combination hxt
              exact eq_neg_of_add_eq_zero_left ((mul_eq_zero.mp hfac).resolve_left hp₀)
            have h10_const : ∀ x : X, L x 1 0 = L x₁ 1 0 := by
              intro x
              have hdiff : L t₂ 2 2 * (L x 1 0 - L x₁ 1 0) = 0 := by
                linear_combination hprod x t₂ - hprod x₁ t₂
              exact sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_left ht₂)
            have h22_const : ∀ t : X, L t 2 2 = L t₂ 2 2 := by
              intro t
              have hdiff : L x₁ 1 0 * (L t 2 2 - L t₂ 2 2) = 0 := by
                linear_combination hprod x₁ t - hprod x₁ t₂
              exact sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_left hx₁)
            refine Or.inr (Or.inr ⟨L p₀ 2 0, L x₁ 1 0, L t₂ 2 2, hp₀, ?_,
              fun p ↦ ⟨h20_const p, h10_const p, h22_const p⟩, Or.inl h00⟩)
            linear_combination hprod x₁ t₂
          · -- Subcase 1b(ii) with L 0 0 ≢ 0, L 1 0 ≢ 0, L 2 0 ≢ 0, L 2 2 ≢ 0
            push Not at h00
            obtain ⟨x₀, hx₀⟩ := h00
            -- First prove L 2 1 is constant
            have h21_const : ∀ z : X, L z 2 1 = L p₀ 2 1 := by
              by_contra hnc
              push Not at hnc
              obtain ⟨z₁, hz₁⟩ := hnc
              have hz_ne : L z₁ 2 1 - L p₀ 2 1 ≠ 0 := sub_ne_zero.mpr hz₁
              have h10_const : ∀ y : X, L y 1 0 = L x₁ 1 0 := by
                intro y
                have hdiff : L x₀ 0 0 * (L y 1 0 - L x₁ 1 0) * (L z₁ 2 1 - L p₀ 2 1) = 0 := by
                  linear_combination hg_indep x₀ y z₁ p₀ - hg_indep x₀ x₁ z₁ p₀
                have h1 := (mul_eq_zero.mp hdiff).resolve_right hz_ne
                exact sub_eq_zero.mp ((mul_eq_zero.mp h1).resolve_left hx₀)
              have h00_const : ∀ x : X, L x 0 0 = L x₀ 0 0 := by
                intro x
                have hdiff : (L x 0 0 - L x₀ 0 0) * L x₁ 1 0 * (L z₁ 2 1 - L p₀ 2 1) = 0 := by
                  have h1 := hg_indep x x₁ z₁ p₀
                  have h2 := hg_indep x₀ x₁ z₁ p₀
                  rw [h10_const x] at h1
                  rw [h10_const x₀] at h2
                  linear_combination h1 - h2
                have h1 := (mul_eq_zero.mp hdiff).resolve_right hz_ne
                exact sub_eq_zero.mp ((mul_eq_zero.mp h1).resolve_right hx₁)
              -- Then L z 2 0 - L p₀ 2 0 = - L x₀ 0 0 * (L z 2 1 - L p₀ 2 1), so L z₁ 2 0 ≠ L p₀ 2 0
              have h20_ne : L z₁ 2 0 - L p₀ 2 0 ≠ 0 := by
                intro heq
                have hg := hg_indep x₀ x₁ z₁ p₀
                rw [heq, mul_zero, add_zero] at hg
                exact mul_ne_zero (mul_ne_zero hx₀ hx₁) hz_ne hg
              -- Now vary x between z₁ and p₀ in h(x, p₀, p₀, p₀)
              have hdiff : L p₀ 2 0 * (L z₁ 2 0 - L p₀ 2 0) = 0 := by
                have h1 := h z₁ p₀ p₀ p₀
                have h2 := h p₀ p₀ p₀ p₀
                simp only [rhs50Val, h00_const, h10_const] at h1 h2
                linear_combination h1 - h2
              exact mul_ne_zero hp₀ h20_ne hdiff
            -- Since L 2 1 is constant, hg_indep gives L 2 0 constant!
            have h20_const : ∀ z : X, L z 2 0 = L p₀ 2 0 := by
              intro z
              have hg := hg_indep x₁ p₀ z p₀
              rw [h21_const z, sub_self, mul_zero, zero_add] at hg
              exact sub_eq_zero.mp ((mul_eq_zero.mp hg).resolve_left hx₁)
            -- Split on L p₀ 2 1 = 0 vs ≠ 0
            by_cases hα : L p₀ 2 1 = 0
            · have hprod : ∀ x t : X, L t 2 2 * L x 1 0 = -L p₀ 2 0 := by
                intro x t
                have hxt := h x p₀ p₀ t
                simp only [rhs50Val, h21_const, hα, h20_const, zero_mul, mul_zero, add_zero,
                  zero_add] at hxt
                have hfac : L p₀ 2 0 * (L t 2 2 * L x 1 0 + L p₀ 2 0) = 0 := by
                  linear_combination hxt
                exact eq_neg_of_add_eq_zero_left ((mul_eq_zero.mp hfac).resolve_left hp₀)
              have h10_const : ∀ x : X, L x 1 0 = L x₁ 1 0 := by
                intro x
                have hdiff : L t₂ 2 2 * (L x 1 0 - L x₁ 1 0) = 0 := by
                  linear_combination hprod x t₂ - hprod x₁ t₂
                exact sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_left ht₂)
              have h22_const : ∀ t : X, L t 2 2 = L t₂ 2 2 := by
                intro t
                have hdiff : L x₁ 1 0 * (L t 2 2 - L t₂ 2 2) = 0 := by
                  linear_combination hprod x₁ t - hprod x₁ t₂
                exact sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_left hx₁)
              refine Or.inr (Or.inr ⟨L p₀ 2 0, L x₁ 1 0, L t₂ 2 2, hp₀, ?_,
                fun p ↦ ⟨h20_const p, h10_const p, h22_const p⟩, Or.inr ⟨0, fun p ↦ (h21_const p).trans hα⟩⟩)
              linear_combination hprod x₁ t₂
            · -- L p₀ 2 1 ≠ 0: varying y forces L 1 0 constant, then equation factors!
              have h10_const : ∀ y : X, L y 1 0 = L x₁ 1 0 := by
                intro y
                have hdiff : L t₂ 2 2 * L x₀ 0 0 * (L y 1 0 - L x₁ 1 0) * L p₀ 2 1 = 0 := by
                  have h1 := h x₀ y p₀ t₂
                  have h2 := h x₀ x₁ p₀ t₂
                  simp only [rhs50Val, h21_const, h20_const] at h1 h2
                  linear_combination h1 - h2
                have h1 := (mul_eq_zero.mp hdiff).resolve_right hα
                exact sub_eq_zero.mp ((mul_eq_zero.mp h1).resolve_left (mul_ne_zero ht₂ hx₀))
              -- Now for all x, t: (c + γ * L t 2 2) * (c + α * L x 0 0) = 0
              have hfac : ∀ x t : X,
                  (L p₀ 2 0 + L x₁ 1 0 * L t 2 2) * (L p₀ 2 0 + L p₀ 2 1 * L x 0 0) = 0 := by
                intro x t
                have hxt := h x p₀ p₀ t
                simp only [rhs50Val, h21_const, h20_const, h10_const] at hxt
                linear_combination hxt
              by_cases hall_x : ∀ x : X, L p₀ 2 0 + L p₀ 2 1 * L x 0 0 = 0
              · -- (R1) with L 1 0 constant
                have h00_const : ∀ x : X, L x 0 0 = -L p₀ 2 0 / L p₀ 2 1 := by
                  intro x
                  exact eq_div_of_mul_eq hα (by rw [mul_comm]; linear_combination hall_x x)
                refine Or.inr (Or.inl ⟨L p₀ 2 0, L p₀ 2 1, -L p₀ 2 0 / L p₀ 2 1, hp₀, ?_,
                  fun p ↦ ⟨h20_const p, h21_const p, h00_const p⟩, Or.inr ⟨L x₁ 1 0, h10_const⟩⟩)
                field_simp; ring
              · -- (R2) with L 2 1 constant
                push Not at hall_x
                obtain ⟨x₂, hx₂⟩ := hall_x
                have hall_t : ∀ t : X, L p₀ 2 0 + L x₁ 1 0 * L t 2 2 = 0 :=
                  fun t ↦ (mul_eq_zero.mp (hfac x₂ t)).resolve_right hx₂
                have h22_const : ∀ t : X, L t 2 2 = -L p₀ 2 0 / L x₁ 1 0 := by
                  intro t
                  exact eq_div_of_mul_eq hx₁ (by rw [mul_comm]; linear_combination hall_t t)
                refine Or.inr (Or.inr ⟨L p₀ 2 0, L x₁ 1 0, -L p₀ 2 0 / L x₁ 1 0, hp₀, ?_,
                  fun p ↦ ⟨h20_const p, h10_const p, h22_const p⟩, Or.inr ⟨L p₀ 2 1, h21_const⟩⟩)
                field_simp; ring
  · -- Sufficiency (←)
    rintro (⟨h20, h22 | h00 | h10 | h21⟩ | ⟨c, α, β, _, hrel, hall, h22 | ⟨γ, h10⟩⟩ |
      ⟨c, γ, δ, _, hrel, hall, h00 | ⟨α, h21⟩⟩) x y z t
    · simp [rhs50Val, h20, h22]
    · simp [rhs50Val, h20, h00]
    · simp [rhs50Val, h20, h10]
    · simp [rhs50Val, h20, h21]
    · simp only [rhs50Val, (hall _).1, (hall _).2.1, (hall _).2.2, h22, zero_mul, add_zero]
      linear_combination c * hrel
    · simp only [rhs50Val, (hall _).1, (hall _).2.1, (hall _).2.2, h10]
      linear_combination (c + L t 2 2 * γ) * hrel
    · simp only [rhs50Val, (hall _).1, (hall _).2.1, (hall _).2.2, h00, mul_zero, zero_mul,
        add_zero, zero_add]
      linear_combination c * hrel
    · simp only [rhs50Val, (hall _).1, (hall _).2.1, (hall _).2.2, h21]
      linear_combination (c + α * L x 0 0) * hrel

/-- **Unconditional separation-of-variables classification of `lhs05 = 0`** (immediate corollary of
`rhs50_zero_iff_branches` via matrix transpose). -/
theorem lhs05_zero_iff_branches (L : X → Matrix (Fin 3) (Fin 3) K) :
    (∀ u v w r : X, lhs05Val L u v w r = 0) ↔ Rhs50Branches (fun p ↦ (L p)ᵀ) := by
  simp only [lhs05Val_eq_rhs50Val_transpose]
  exact rhs50_zero_iff_branches (fun p ↦ (L p)ᵀ)

end SeparationOfVariables

/-! ### Polynomial infrastructure: constant matrices, generic output extraction, and symmetries -/

section PolyHelpers

variable {K : Type*} [Field K] {n : ℕ}

/-- A polynomial `3 × 3` matrix is constant if every entry is a constant polynomial `C (c i j)`. -/
def IsConstPoly (A : Matrix (Fin 3) (Fin 3) (MvPolynomial (Fin n) K)) : Prop :=
  ∃ c : Matrix (Fin 3) (Fin 3) K, ∀ i j, A i j = C (c i j)

theorem isConstPoly_iff (A : Matrix (Fin 3) (Fin 3) (MvPolynomial (Fin n) K)) :
    IsConstPoly A ↔ ∀ i j, ∃ c : K, A i j = C c := by
  constructor
  · rintro ⟨c, hc⟩ i j; exact ⟨c i j, hc i j⟩
  · intro h
    choose c hc using h
    exact ⟨of c, hc⟩

theorem isConstPoly_transpose {A : Matrix (Fin 3) (Fin 3) (MvPolynomial (Fin n) K)}
    (h : IsConstPoly Aᵀ) : IsConstPoly A := by
  obtain ⟨c, hc⟩ := h
  refine ⟨cᵀ, fun i j ↦ ?_⟩
  simpa using hc j i

theorem isConstPoly_antiTranspose {A : Matrix (Fin 3) (Fin 3) (MvPolynomial (Fin n) K)}
    (h : IsConstPoly (antiTranspose A)) : IsConstPoly A := by
  obtain ⟨c, hc⟩ := h
  refine ⟨antiTranspose c, fun i j ↦ ?_⟩
  have hij := hc (rev3 j) (rev3 i)
  simpa [antiTranspose, rev3_rev3] using hij

theorem evalBlock3_transpose (A : Matrix (Fin 3) (Fin 3) (MvPolynomial (Fin n) K))
    (p : Fin n → K) : evalBlock3 Aᵀ p = (evalBlock3 A p)ᵀ := by
  ext i j; rfl

theorem evalBlock3_antiTranspose (A : Matrix (Fin 3) (Fin 3) (MvPolynomial (Fin n) K))
    (p : Fin n → K) : evalBlock3 (antiTranspose A) p = antiTranspose (evalBlock3 A p) := by
  ext i j; rfl

/-- Reindexing slots `0, 1, 2, 3` in reverse order on `Fin 4 × Fin n`. -/
private def revSlots (n : ℕ) : Equiv.Perm (Fin 4 × Fin n) where
  toFun p := (![3, 2, 1, 0] p.1, p.2)
  invFun p := (![3, 2, 1, 0] p.1, p.2)
  left_inv p := by rcases p with ⟨k, i⟩; fin_cases k <;> rfl
  right_inv p := by rcases p with ⟨k, i⟩; fin_cases k <;> rfl

omit [Field K] in
private theorem quadOf_comp_revSlots (x : Fin 4 × Fin n → K) :
    quadOf (x ∘ revSlots n) = revQuad (quadOf x) := by
  rfl

private theorem generically_comp_equiv {σ : Type*} (e : Equiv.Perm σ) {P : (σ → K) → Prop}
    (h : Generically P) : Generically (fun x ↦ P (x ∘ e)) := by
  obtain ⟨D, hD, H⟩ := h
  refine ⟨rename e D, ?_, fun x hx ↦ H (x ∘ e) ?_⟩
  · intro h0
    exact hD (rename_injective e e.injective (by rw [h0, map_zero]))
  · rwa [eval_rename] at hx

/-- Generic output existence is preserved by `antiTranspose`. -/
theorem generically_has_output_antiTranspose
    {A : Matrix (Fin 3) (Fin 3) (MvPolynomial (Fin n) K)}
    (hout : Generically fun x : Fin 4 × Fin n → K ↦
      ∃ q' : Quadruple (Fin n → K), LocalEquation4 (evalBlock3 A) (quadOf x) q') :
    Generically fun x : Fin 4 × Fin n → K ↦
      ∃ q' : Quadruple (Fin n → K), LocalEquation4 (evalBlock3 (antiTranspose A)) (quadOf x) q' := by
  refine (generically_comp_equiv (revSlots n) hout).mono fun x ⟨q', hq'⟩ ↦ ?_
  refine ⟨revQuad q', ?_⟩
  have h1 := (localEquation4_antiTranspose_iff (evalBlock3 A) (quadOf (x ∘ revSlots n)) q').mp hq'
  rw [quadOf_comp_revSlots, revQuad_revQuad] at h1
  have hfun : evalBlock3 (antiTranspose A) = fun p ↦ antiTranspose (evalBlock3 A p) :=
    funext (evalBlock3_antiTranspose A)
  rwa [hfun]

/-- Generic input existence for `A` is equivalent to generic output existence for `Aᵀ`. -/
theorem generically_has_output_transpose_of_input
    {A : Matrix (Fin 3) (Fin 3) (MvPolynomial (Fin n) K)}
    (hin : Generically fun x : Fin 4 × Fin n → K ↦
      ∃ q : Quadruple (Fin n → K), LocalEquation4 (evalBlock3 A) q (quadOf x)) :
    Generically fun x : Fin 4 × Fin n → K ↦
      ∃ q' : Quadruple (Fin n → K), LocalEquation4 (evalBlock3 Aᵀ) (quadOf x) q' := by
  refine hin.mono fun x ⟨q, hq⟩ ↦ ⟨q, ?_⟩
  have h1 := (localEquation4_transpose_iff (evalBlock3 A) q (quadOf x)).mp hq
  have hfun : evalBlock3 Aᵀ = fun p ↦ (evalBlock3 A p)ᵀ :=
    funext (evalBlock3_transpose A)
  rwa [hfun]

/-- If `eval x P = 0` whenever `(quadOf x)` admits a local output, then `P = 0`. -/
theorem poly_eq_zero_of_output_implies [Infinite K]
    {A : Matrix (Fin 3) (Fin 3) (MvPolynomial (Fin n) K)}
    (hout : Generically fun x : Fin 4 × Fin n → K ↦
      ∃ q' : Quadruple (Fin n → K), LocalEquation4 (evalBlock3 A) (quadOf x) q')
    (P : MvPolynomial (Fin 4 × Fin n) K)
    (hP : ∀ (x : Fin 4 × Fin n → K) (q' : Quadruple (Fin n → K)),
      LocalEquation4 (evalBlock3 A) (quadOf x) q' → eval x P = 0) :
    P = 0 :=
  eq_zero_of_generically_eval_eq_zero (hout.mono fun x ⟨q', hq'⟩ ↦ hP x q' hq')

theorem poly_eq_C_of_eval_eq [Infinite K] {p : MvPolynomial (Fin n) K} {c : K}
    (h : ∀ v : Fin n → K, eval v p = c) : p = C c :=
  MvPolynomial.funext fun v ↦ by rw [h v, eval_C]

theorem poly_eq_zero_of_eval_eq_zero [Infinite K] {p : MvPolynomial (Fin n) K}
    (h : ∀ v : Fin n → K, eval v p = 0) : p = 0 :=
  MvPolynomial.funext fun v ↦ by rw [h v, map_zero]

/-- If `inSlot k₁ p = inSlot k₂ p` for distinct slots `k₁ ≠ k₂`, then `p` is constant. -/
theorem isConst_of_inSlot_eq_inSlot [Infinite K] {p : MvPolynomial (Fin n) K}
    {k₁ k₂ : Fin 4} (hne : k₁ ≠ k₂) (h : inSlot k₁ p = inSlot k₂ p) :
    ∃ c : K, p = C c := by
  refine ⟨eval (fun _ ↦ 0) p, poly_eq_C_of_eval_eq fun v ↦ ?_⟩
  let x : Fin 4 × Fin n → K := fun s ↦ if s.1 = k₁ then v s.2 else 0
  have he := congrArg (eval x) h
  simp only [eval_inSlot, x, ↓reduceIte, hne.symm] at he
  exact he

/-- If `inSlot k p = C c`, then `p = C c`. -/
theorem eq_C_of_inSlot_eq_C {p : MvPolynomial (Fin n) K} {k : Fin 4} {c : K}
    (h : inSlot k p = C c) : p = C c := by
  have h' : inSlot k (p - C c) = 0 := by
    simp only [inSlot, map_sub, rename_C]
    exact sub_eq_zero.mpr h
  exact sub_eq_zero.mp ((inSlot_eq_zero_iff k _).mp h')

/-- If `eval v p` is constant across all `v`, then `p = C c`. -/
theorem exists_const_of_eval_eq [Infinite K] {p : MvPolynomial (Fin n) K}
    (h : ∀ v₁ v₂ : Fin n → K, eval v₁ p = eval v₂ p) : ∃ c : K, p = C c :=
  ⟨eval (fun _ ↦ 0) p, poly_eq_C_of_eval_eq fun v ↦ h v (fun _ ↦ 0)⟩

/-- Helper: build a `Fin 4 × Fin n → K` from four label vectors. -/
def pack4 (x y z t : Fin n → K) : Fin 4 × Fin n → K
  | (0, i) => x i
  | (1, i) => y i
  | (2, i) => z i
  | (3, i) => t i

@[simp] theorem eval_inSlot_pack4_0 (p : MvPolynomial (Fin n) K) (x y z t : Fin n → K) :
    eval (pack4 x y z t) (inSlot 0 p) = eval x p := by simp [eval_inSlot, pack4]

@[simp] theorem eval_inSlot_pack4_1 (p : MvPolynomial (Fin n) K) (x y z t : Fin n → K) :
    eval (pack4 x y z t) (inSlot 1 p) = eval y p := by simp [eval_inSlot, pack4]

@[simp] theorem eval_inSlot_pack4_2 (p : MvPolynomial (Fin n) K) (x y z t : Fin n → K) :
    eval (pack4 x y z t) (inSlot 2 p) = eval z p := by simp [eval_inSlot, pack4]

@[simp] theorem eval_inSlot_pack4_3 (p : MvPolynomial (Fin n) K) (x y z t : Fin n → K) :
    eval (pack4 x y z t) (inSlot 3 p) = eval t p := by simp [eval_inSlot, pack4]

end PolyHelpers

/-! ### Elimination of `R0_22` and `R0_00` -/

section R0Elimination

variable {K : Type*} [Field K] {n : ℕ}

private theorem r0_22_entries {U V W R X Y Z T : Matrix (Fin 3) (Fin 3) K}
    (hU : U 2 0 = 0 ∧ U 2 2 = 0) (hV : V 2 0 = 0 ∧ V 2 2 = 0)
    (hW : W 2 0 = 0 ∧ W 2 2 = 0) (hR : R 2 0 = 0 ∧ R 2 2 = 0)
    (hX : X 2 0 = 0 ∧ X 2 2 = 0) (hY : Y 2 0 = 0 ∧ Y 2 2 = 0)
    (hZ : Z 2 0 = 0 ∧ Z 2 2 = 0) (hT : T 2 0 = 0 ∧ T 2 2 = 0)
    (heq : emb123 U * emb145 V * emb246 W * emb356 R =
      emb356 T * emb246 Z * emb145 Y * emb123 X) :
    T 0 2 * X 0 0 * Y 1 0 * Z 2 1 = 0 ∧
    T 0 2 * X 0 2 * Y 1 0 * Z 2 1 = 0 ∧
    T 1 2 * X 0 0 * Y 1 0 * Z 2 1 = 0 ∧
    T 1 2 * X 0 2 * Y 1 0 * Z 2 1 = 0 := by
  have e := fun i j ↦ congrFun (congrFun heq i) j
  refine ⟨?_, ?_, ?_, ?_⟩
  · have h := e 2 0
    simp [emb123, emb145, emb246, emb356, hU.1, hU.2, hV.1, hV.2, hW.1, hW.2, hR.1, hR.2,
      hX.1, hX.2, hY.1, hY.2, hZ.1, hZ.2, hT.1, hT.2] at h
    rcases h with ((h | h) | h) | h <;> simp [h]
  · have h := e 2 2
    simp [emb123, emb145, emb246, emb356, hU.1, hU.2, hV.1, hV.2, hW.1, hW.2, hR.1, hR.2,
      hX.1, hX.2, hY.1, hY.2, hZ.1, hZ.2, hT.1, hT.2] at h
    rcases h with ((h | h) | h) | h <;> simp [h]
  · have h := e 4 0
    simp [emb123, emb145, emb246, emb356, hU.1, hU.2, hV.1, hV.2, hW.1, hW.2, hR.1, hR.2,
      hX.1, hX.2, hY.1, hY.2, hZ.1, hZ.2, hT.1, hT.2] at h
    rcases h with ((h | h) | h) | h <;> simp [h]
  · have h := e 4 2
    simp [emb123, emb145, emb246, emb356, hU.1, hU.2, hV.1, hV.2, hW.1, hW.2, hR.1, hR.2,
      hX.1, hX.2, hY.1, hY.2, hZ.1, hZ.2, hT.1, hT.2] at h
    rcases h with ((h | h) | h) | h <;> simp [h]

/-- **Elimination of `R0_22`:** if `A 2 0 = 0`, `A 2 2 = 0`, `A.det ≠ 0`, and generically every
input has an output, then `A 1 0 = 0`. -/
theorem r0_22_forces_a10_zero [Infinite K]
    (A : Matrix (Fin 3) (Fin 3) (MvPolynomial (Fin n) K))
    (hdet : A.det ≠ 0) (h20 : A 2 0 = 0) (h22 : A 2 2 = 0)
    (hout : Generically fun x : Fin 4 × Fin n → K ↦
      ∃ q' : Quadruple (Fin n → K), LocalEquation4 (evalBlock3 A) (quadOf x) q') :
    A 1 0 = 0 := by
  have hzero : ∀ p : Fin n → K, evalBlock3 A p 2 0 = 0 ∧ evalBlock3 A p 2 2 = 0 := fun p ↦ by
    simp [evalBlock3, h20, h22]
  have hprod : ∀ i j : Fin 3, (i = 0 ∨ i = 1) → (j = 0 ∨ j = 2) →
      inSlot 3 (A i 2) * inSlot 0 (A 0 j) * inSlot 1 (A 1 0) * inSlot 2 (A 2 1) = 0 := by
    intro i j hi hj
    refine poly_eq_zero_of_output_implies hout _ fun x q' hq' ↦ ?_
    have h4 := r0_22_entries (hzero q'.1) (hzero q'.2.1) (hzero q'.2.2.1) (hzero q'.2.2.2)
      (hzero (quadOf x).1) (hzero (quadOf x).2.1) (hzero (quadOf x).2.2.1)
      (hzero (quadOf x).2.2.2) hq'
    simp only [map_mul, eval_inSlot]
    rcases hi with rfl | rfl <;> rcases hj with rfl | rfl
    · exact h4.1
    · exact h4.2.1
    · exact h4.2.2.1
    · exact h4.2.2.2
  by_contra h10
  have h21 : A 2 1 ≠ 0 := by
    intro h21
    apply hdet
    simp [Matrix.det_fin_three, h20, h21, h22]
  have h10_21 : inSlot 1 (A 1 0) * inSlot 2 (A 2 1) ≠ 0 :=
    mul_ne_zero (mt (inSlot_eq_zero_iff 1 _).mp h10) (mt (inSlot_eq_zero_iff 2 _).mp h21)
  have hpair : ∀ i j : Fin 3, (i = 0 ∨ i = 1) → (j = 0 ∨ j = 2) → A i 2 = 0 ∨ A 0 j = 0 := by
    intro i j hi hj
    have hp := hprod i j hi hj
    have hp' : (inSlot 3 (A i 2) * inSlot 0 (A 0 j)) * (inSlot 1 (A 1 0) * inSlot 2 (A 2 1)) = 0 := by
      linear_combination hp
    rcases mul_eq_zero.mp ((mul_eq_zero.mp hp').resolve_right h10_21) with hL | hR
    · exact Or.inl ((inSlot_eq_zero_iff 3 _).mp hL)
    · exact Or.inr ((inSlot_eq_zero_iff 0 _).mp hR)
  rcases hpair 0 0 (Or.inl rfl) (Or.inl rfl) with h02 | h00
  · rcases hpair 1 0 (Or.inr rfl) (Or.inl rfl) with h12 | h00
    · exact hdet (by simp [Matrix.det_fin_three, h02, h12, h22])
    · exact hdet (by simp [Matrix.det_fin_three, h00, h02, h20, h22])
  · rcases hpair 0 2 (Or.inl rfl) (Or.inr rfl) with h02 | h02
    · exact hdet (by simp [Matrix.det_fin_three, h00, h02, h20, h22])
    · exact hdet (by simp [Matrix.det_fin_three, h00, h02, h20, h22])

/-- **Elimination of `R0_00`** (immediate corollary of `r0_22_forces_a10_zero` by `antiTranspose`). -/
theorem r0_00_forces_a21_zero [Infinite K]
    (A : Matrix (Fin 3) (Fin 3) (MvPolynomial (Fin n) K))
    (hdet : A.det ≠ 0) (h20 : A 2 0 = 0) (h00 : A 0 0 = 0)
    (hout : Generically fun x : Fin 4 × Fin n → K ↦
      ∃ q' : Quadruple (Fin n → K), LocalEquation4 (evalBlock3 A) (quadOf x) q') :
    A 2 1 = 0 := by
  have h := r0_22_forces_a10_zero (antiTranspose A)
    (by rwa [antiTranspose_det])
    (by simp [antiTranspose, rev3, h20])
    (by simp [antiTranspose, rev3, h00])
    (generically_has_output_antiTranspose hout)
  simpa [antiTranspose, rev3] using h

end R0Elimination

/-! ### Collapse of the exceptional `A₂₀ ≠ 0` branches `(R1)` and `(R2)` -/

section R1R2Collapse

variable {K : Type*} [Field K] {n : ℕ}

private theorem r1a_entries {U V W R X Y Z T : Matrix (Fin 3) (Fin 3) K} {α β : K}
    (hU : U 2 0 = -(α * β) ∧ U 2 1 = α ∧ U 0 0 = β ∧ U 2 2 = 0)
    (hV : V 2 0 = -(α * β) ∧ V 2 1 = α ∧ V 0 0 = β ∧ V 2 2 = 0)
    (hW : W 2 0 = -(α * β) ∧ W 2 1 = α ∧ W 0 0 = β ∧ W 2 2 = 0)
    (hR : R 2 0 = -(α * β) ∧ R 2 1 = α ∧ R 0 0 = β ∧ R 2 2 = 0)
    (hX : X 2 0 = -(α * β) ∧ X 2 1 = α ∧ X 0 0 = β ∧ X 2 2 = 0)
    (hY : Y 2 0 = -(α * β) ∧ Y 2 1 = α ∧ Y 0 0 = β ∧ Y 2 2 = 0)
    (hZ : Z 2 0 = -(α * β) ∧ Z 2 1 = α ∧ Z 0 0 = β ∧ Z 2 2 = 0)
    (hT : T 2 0 = -(α * β) ∧ T 2 1 = α ∧ T 0 0 = β ∧ T 2 2 = 0)
    (heq : emb123 U * emb145 V * emb246 W * emb356 R =
      emb356 T * emb246 Z * emb145 Y * emb123 X) :
    α * α - α = 0 ∧
    X 0 2 * α * α * β = 0 ∧
    α * β * (α * (X 0 1 + 1) - 1) = 0 ∧
    α * β * (T 1 0 + T 1 1 * β + T 1 2 * (X 1 0 - Y 1 0) - 1) = 0 := by
  have e := fun i j ↦ congrFun (congrFun heq i) j
  refine ⟨?_, ?_, ?_, ?_⟩
  · have h := e 5 3
    simp [emb123, emb145, emb246, emb356,
      hU.1, hU.2.1, hU.2.2.1, hU.2.2.2, hV.1, hV.2.1, hV.2.2.1, hV.2.2.2,
      hW.1, hW.2.1, hW.2.2.1, hW.2.2.2, hR.1, hR.2.1, hR.2.2.1, hR.2.2.2,
      hX.1, hX.2.1, hX.2.2.1, hX.2.2.2, hY.1, hY.2.1, hY.2.2.1, hY.2.2.2,
      hZ.1, hZ.2.1, hZ.2.2.1, hZ.2.2.2, hT.1, hT.2.1, hT.2.2.1, hT.2.2.2] at h
    linear_combination -h
  · have h := e 5 2
    simp [emb123, emb145, emb246, emb356,
      hU.1, hU.2.1, hU.2.2.1, hU.2.2.2, hV.1, hV.2.1, hV.2.2.1, hV.2.2.2,
      hW.1, hW.2.1, hW.2.2.1, hW.2.2.2, hR.1, hR.2.1, hR.2.2.1, hR.2.2.2,
      hX.1, hX.2.1, hX.2.2.1, hX.2.2.2, hY.1, hY.2.1, hY.2.2.1, hY.2.2.2,
      hZ.1, hZ.2.1, hZ.2.2.1, hZ.2.2.2, hT.1, hT.2.1, hT.2.2.1, hT.2.2.2] at h
    rcases h with (h | h) | h <;> simp [h]
  · have h := e 5 1
    simp [emb123, emb145, emb246, emb356,
      hU.1, hU.2.1, hU.2.2.1, hU.2.2.2, hV.1, hV.2.1, hV.2.2.1, hV.2.2.2,
      hW.1, hW.2.1, hW.2.2.1, hW.2.2.2, hR.1, hR.2.1, hR.2.2.1, hR.2.2.2,
      hX.1, hX.2.1, hX.2.2.1, hX.2.2.2, hY.1, hY.2.1, hY.2.2.1, hY.2.2.2,
      hZ.1, hZ.2.1, hZ.2.2.1, hZ.2.2.2, hT.1, hT.2.1, hT.2.2.1, hT.2.2.2] at h
    linear_combination h
  · have h := e 4 0
    simp [emb123, emb145, emb246, emb356,
      hU.1, hU.2.1, hU.2.2.1, hU.2.2.2, hV.1, hV.2.1, hV.2.2.1, hV.2.2.2,
      hW.1, hW.2.1, hW.2.2.1, hW.2.2.2, hR.1, hR.2.1, hR.2.2.1, hR.2.2.2,
      hX.1, hX.2.1, hX.2.2.1, hX.2.2.2, hY.1, hY.2.1, hY.2.2.1, hY.2.2.2,
      hZ.1, hZ.2.1, hZ.2.2.1, hZ.2.2.2, hT.1, hT.2.1, hT.2.2.1, hT.2.2.2] at h
    linear_combination h

private theorem r1a_step2_entries {U V W R X Y Z T : Matrix (Fin 3) (Fin 3) K} {β γ : K}
    (hU : U 0 0 = β ∧ U 0 1 = 0 ∧ U 0 2 = 0 ∧ U 1 0 = γ ∧ U 1 1 = (1 - γ) / β ∧
      U 2 0 = -β ∧ U 2 1 = 1 ∧ U 2 2 = 0)
    (hV : V 0 0 = β ∧ V 0 1 = 0 ∧ V 0 2 = 0 ∧ V 1 0 = γ ∧ V 1 1 = (1 - γ) / β ∧
      V 2 0 = -β ∧ V 2 1 = 1 ∧ V 2 2 = 0)
    (hW : W 0 0 = β ∧ W 0 1 = 0 ∧ W 0 2 = 0 ∧ W 1 0 = γ ∧ W 1 1 = (1 - γ) / β ∧
      W 2 0 = -β ∧ W 2 1 = 1 ∧ W 2 2 = 0)
    (hR : R 0 0 = β ∧ R 0 1 = 0 ∧ R 0 2 = 0 ∧ R 1 0 = γ ∧ R 1 1 = (1 - γ) / β ∧
      R 2 0 = -β ∧ R 2 1 = 1 ∧ R 2 2 = 0)
    (hX : X 0 0 = β ∧ X 0 1 = 0 ∧ X 0 2 = 0 ∧ X 1 0 = γ ∧ X 1 1 = (1 - γ) / β ∧
      X 2 0 = -β ∧ X 2 1 = 1 ∧ X 2 2 = 0)
    (hY : Y 0 0 = β ∧ Y 0 1 = 0 ∧ Y 0 2 = 0 ∧ Y 1 0 = γ ∧ Y 1 1 = (1 - γ) / β ∧
      Y 2 0 = -β ∧ Y 2 1 = 1 ∧ Y 2 2 = 0)
    (hZ : Z 0 0 = β ∧ Z 0 1 = 0 ∧ Z 0 2 = 0 ∧ Z 1 0 = γ ∧ Z 1 1 = (1 - γ) / β ∧
      Z 2 0 = -β ∧ Z 2 1 = 1 ∧ Z 2 2 = 0)
    (hT : T 0 0 = β ∧ T 0 1 = 0 ∧ T 0 2 = 0 ∧ T 1 0 = γ ∧ T 1 1 = (1 - γ) / β ∧
      T 2 0 = -β ∧ T 2 1 = 1 ∧ T 2 2 = 0)
    (heq : emb123 U * emb145 V * emb246 W * emb356 R =
      emb356 T * emb246 Z * emb145 Y * emb123 X) :
    T 1 2 * ((1 - γ) / β) = 0 ∧
    β * T 1 2 * (Y 1 2 - X 1 2) = 0 := by
  have e := fun i j ↦ congrFun (congrFun heq i) j
  refine ⟨?_, ?_⟩
  · have h := e 4 3
    simp [emb123, emb145, emb246, emb356,
      hU.1, hU.2.1, hU.2.2.1, hU.2.2.2.1, hU.2.2.2.2.1, hU.2.2.2.2.2.1, hU.2.2.2.2.2.2.1,
      hU.2.2.2.2.2.2.2,
      hV.1, hV.2.1, hV.2.2.1, hV.2.2.2.1, hV.2.2.2.2.1, hV.2.2.2.2.2.1, hV.2.2.2.2.2.2.1,
      hV.2.2.2.2.2.2.2,
      hW.1, hW.2.1, hW.2.2.1, hW.2.2.2.1, hW.2.2.2.2.1, hW.2.2.2.2.2.1, hW.2.2.2.2.2.2.1,
      hW.2.2.2.2.2.2.2,
      hR.1, hR.2.1, hR.2.2.1, hR.2.2.2.1, hR.2.2.2.2.1, hR.2.2.2.2.2.1, hR.2.2.2.2.2.2.1,
      hR.2.2.2.2.2.2.2,
      hX.1, hX.2.1, hX.2.2.1, hX.2.2.2.1, hX.2.2.2.2.1, hX.2.2.2.2.2.1, hX.2.2.2.2.2.2.1,
      hX.2.2.2.2.2.2.2,
      hY.1, hY.2.1, hY.2.2.1, hY.2.2.2.1, hY.2.2.2.2.1, hY.2.2.2.2.2.1, hY.2.2.2.2.2.2.1,
      hY.2.2.2.2.2.2.2,
      hZ.1, hZ.2.1, hZ.2.2.1, hZ.2.2.2.1, hZ.2.2.2.2.1, hZ.2.2.2.2.2.1, hZ.2.2.2.2.2.2.1,
      hZ.2.2.2.2.2.2.2,
      hT.1, hT.2.1, hT.2.2.1, hT.2.2.2.1, hT.2.2.2.2.1, hT.2.2.2.2.2.1, hT.2.2.2.2.2.2.1,
      hT.2.2.2.2.2.2.2] at h
    rcases h with h | h | h <;> simp [h]
  · have h42 := e 4 2
    have h44 := e 4 4
    simp [emb123, emb145, emb246, emb356,
      hU.1, hU.2.1, hU.2.2.1, hU.2.2.2.1, hU.2.2.2.2.1, hU.2.2.2.2.2.1, hU.2.2.2.2.2.2.1,
      hU.2.2.2.2.2.2.2,
      hV.1, hV.2.1, hV.2.2.1, hV.2.2.2.1, hV.2.2.2.2.1, hV.2.2.2.2.2.1, hV.2.2.2.2.2.2.1,
      hV.2.2.2.2.2.2.2,
      hW.1, hW.2.1, hW.2.2.1, hW.2.2.2.1, hW.2.2.2.2.1, hW.2.2.2.2.2.1, hW.2.2.2.2.2.2.1,
      hW.2.2.2.2.2.2.2,
      hR.1, hR.2.1, hR.2.2.1, hR.2.2.2.1, hR.2.2.2.2.1, hR.2.2.2.2.2.1, hR.2.2.2.2.2.2.1,
      hR.2.2.2.2.2.2.2,
      hX.1, hX.2.1, hX.2.2.1, hX.2.2.2.1, hX.2.2.2.2.1, hX.2.2.2.2.2.1, hX.2.2.2.2.2.2.1,
      hX.2.2.2.2.2.2.2,
      hY.1, hY.2.1, hY.2.2.1, hY.2.2.2.1, hY.2.2.2.2.1, hY.2.2.2.2.2.1, hY.2.2.2.2.2.2.1,
      hY.2.2.2.2.2.2.2,
      hZ.1, hZ.2.1, hZ.2.2.1, hZ.2.2.2.1, hZ.2.2.2.2.1, hZ.2.2.2.2.2.1, hZ.2.2.2.2.2.2.1,
      hZ.2.2.2.2.2.2.2,
      hT.1, hT.2.1, hT.2.2.1, hT.2.2.2.1, hT.2.2.2.2.1, hT.2.2.2.2.2.1, hT.2.2.2.2.2.2.1,
      hT.2.2.2.2.2.2.2] at h42 h44
    linear_combination h42 - β * h44

private theorem r1a_collapses_to_const [Infinite K]
    (A : Matrix (Fin 3) (Fin 3) (MvPolynomial (Fin n) K))
    (hdet : A.det ≠ 0) {α β : K} (hα : α ≠ 0) (hβ : β ≠ 0)
    (h20 : A 2 0 = C (-(α * β))) (h21 : A 2 1 = C α) (h00 : A 0 0 = C β) (h22 : A 2 2 = 0)
    (hout : Generically fun x : Fin 4 × Fin n → K ↦
      ∃ q' : Quadruple (Fin n → K), LocalEquation4 (evalBlock3 A) (quadOf x) q') :
    IsConstPoly A := by
  have hall : ∀ p, evalBlock3 A p 2 0 = -(α * β) ∧ evalBlock3 A p 2 1 = α ∧
      evalBlock3 A p 0 0 = β ∧ evalBlock3 A p 2 2 = 0 := fun p ↦ by
    simp [evalBlock3, h20, h21, h00, h22]
  -- Step 1: α = 1 from (5,3)
  have hα1 : α = 1 := by
    have hP : C (α * α - α) = (0 : MvPolynomial (Fin 4 × Fin n) K) :=
      poly_eq_zero_of_output_implies hout _ fun x q' hq' ↦ by
        simpa using (r1a_entries (hall q'.1) (hall q'.2.1) (hall q'.2.2.1) (hall q'.2.2.2)
          (hall (quadOf x).1) (hall (quadOf x).2.1) (hall (quadOf x).2.2.1)
          (hall (quadOf x).2.2.2) hq').1
    have h0 : α * α - α = 0 := C_injective _ _ (by simpa using hP)
    exact sub_eq_zero.mp ((mul_eq_zero.mp (show α * (α - 1) = 0 by linear_combination h0)).resolve_left hα)
  subst hα1
  -- Step 2: A 0 2 = 0 from (5,2)
  have h02 : A 0 2 = 0 := by
    have hP : inSlot 0 (A 0 2) * C β = 0 :=
      poly_eq_zero_of_output_implies hout _ fun x q' hq' ↦ by
        have h := (r1a_entries (hall q'.1) (hall q'.2.1) (hall q'.2.2.1) (hall q'.2.2.2)
          (hall (quadOf x).1) (hall (quadOf x).2.1) (hall (quadOf x).2.2.1)
          (hall (quadOf x).2.2.2) hq').2.1
        simpa [eval_inSlot, evalBlock3, quadOf] using h
    exact (inSlot_eq_zero_iff 0 _).mp
      ((mul_eq_zero.mp hP).resolve_right (by simpa using hβ))
  -- Step 3: A 0 1 = 0 from (5,1)
  have h01 : A 0 1 = 0 := by
    have hP : C β * inSlot 0 (A 0 1) = 0 :=
      poly_eq_zero_of_output_implies hout _ fun x q' hq' ↦ by
        have h := (r1a_entries (hall q'.1) (hall q'.2.1) (hall q'.2.2.1) (hall q'.2.2.2)
          (hall (quadOf x).1) (hall (quadOf x).2.1) (hall (quadOf x).2.2.1)
          (hall (quadOf x).2.2.2) hq').2.2.1
        simp only [one_mul, add_sub_cancel_right] at h
        simpa [eval_inSlot, evalBlock3, quadOf] using h
    exact (inSlot_eq_zero_iff 0 _).mp
      ((mul_eq_zero.mp hP).resolve_left (by simpa using hβ))
  -- Step 4: A 1 2 ≠ 0 from det ≠ 0
  have h12_ne : A 1 2 ≠ 0 := by
    intro h12
    apply hdet
    simp [Matrix.det_fin_three, h01, h02, h12, h22]
  -- Step 5: entry (4,0) forces A 1 0 constant and A 1 1 constant
  have h40 : inSlot 3 (A 1 0) + inSlot 3 (A 1 1) * C β +
      inSlot 3 (A 1 2) * (inSlot 0 (A 1 0) - inSlot 1 (A 1 0)) - 1 = 0 := by
    have hP : C β * (inSlot 3 (A 1 0) + inSlot 3 (A 1 1) * C β +
        inSlot 3 (A 1 2) * (inSlot 0 (A 1 0) - inSlot 1 (A 1 0)) - 1) = 0 :=
      poly_eq_zero_of_output_implies hout _ fun x q' hq' ↦ by
        have h := (r1a_entries (hall q'.1) (hall q'.2.1) (hall q'.2.2.1) (hall q'.2.2.2)
          (hall (quadOf x).1) (hall (quadOf x).2.1) (hall (quadOf x).2.2.1)
          (hall (quadOf x).2.2.2) hq').2.2.2
        simp only [one_mul] at h
        simpa [eval_inSlot, evalBlock3, quadOf] using h
    exact (mul_eq_zero.mp hP).resolve_left (by simpa using hβ)
  -- Find a point t₀ where A 1 2 ≠ 0
  have ht₀ : ∃ t₀ : Fin n → K, eval t₀ (A 1 2) ≠ 0 := by
    by_contra hno
    push Not at hno
    exact h12_ne (poly_eq_zero_of_eval_eq_zero hno)
  obtain ⟨t₀, ht₀⟩ := ht₀
  obtain ⟨γ, h10⟩ : ∃ γ : K, A 1 0 = C γ := exists_const_of_eval_eq fun v₁ v₂ ↦ by
    have e1 := congrArg (eval (pack4 v₁ v₂ v₂ t₀)) h40
    have e2 := congrArg (eval (pack4 v₂ v₂ v₂ t₀)) h40
    simp only [map_sub, map_add, map_mul, map_one, map_zero, eval_C,
      eval_inSlot_pack4_0, eval_inSlot_pack4_1, eval_inSlot_pack4_3, sub_self, mul_zero,
      add_zero] at e1 e2
    have hdiff : eval t₀ (A 1 2) * (eval v₁ (A 1 0) - eval v₂ (A 1 0)) = 0 := by
      linear_combination e1 - e2
    exact sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_left ht₀)
  have h11 : A 1 1 = C ((1 - γ) / β) := by
    rw [h10] at h40
    have h40' : inSlot 3 (A 1 1) * C β = C (1 - γ) := by
      simp only [inSlot, rename_C, sub_self, mul_zero, add_zero, map_sub, map_one] at h40 ⊢
      linear_combination h40
    have h40'' : inSlot 3 (A 1 1) = C ((1 - γ) / β) := by
      have hsub : (inSlot 3 (A 1 1) - C ((1 - γ) / β)) * C β = 0 := by
        rw [sub_mul, h40', ← map_mul, div_mul_cancel₀ _ hβ, sub_self]
      exact sub_eq_zero.mp ((mul_eq_zero.mp hsub).resolve_right (by simpa using hβ))
    exact eq_C_of_inSlot_eq_C h40''
  -- Step 6: Now use r1a_step2_entries to force A 1 2 constant!
  simp only [one_mul] at h20
  have hall2 : ∀ p, evalBlock3 A p 0 0 = β ∧ evalBlock3 A p 0 1 = 0 ∧ evalBlock3 A p 0 2 = 0 ∧
      evalBlock3 A p 1 0 = γ ∧ evalBlock3 A p 1 1 = (1 - γ) / β ∧ evalBlock3 A p 2 0 = -β ∧
      evalBlock3 A p 2 1 = 1 ∧ evalBlock3 A p 2 2 = 0 := fun p ↦ by
    simp [evalBlock3, h00, h01, h02, h10, h11, h20, h21, h22]
  have hsyz : C β * inSlot 3 (A 1 2) * (inSlot 1 (A 1 2) - inSlot 0 (A 1 2)) = 0 :=
    poly_eq_zero_of_output_implies hout _ fun x q' hq' ↦ by
      have h := (r1a_step2_entries (hall2 q'.1) (hall2 q'.2.1) (hall2 q'.2.2.1) (hall2 q'.2.2.2)
        (hall2 (quadOf x).1) (hall2 (quadOf x).2.1) (hall2 (quadOf x).2.2.1)
        (hall2 (quadOf x).2.2.2) hq').2
      simpa [eval_inSlot, evalBlock3, quadOf] using h
  have h12_eq : inSlot 1 (A 1 2) = inSlot 0 (A 1 2) := by
    have h1 := (mul_eq_zero.mp hsyz).resolve_left
      (mul_ne_zero (by simpa using hβ) (mt (inSlot_eq_zero_iff 3 _).mp h12_ne))
    exact sub_eq_zero.mp h1
  obtain ⟨c12, h12⟩ := isConst_of_inSlot_eq_inSlot (by decide : (1 : Fin 4) ≠ 0) h12_eq
  rw [isConstPoly_iff]
  intro i j
  fin_cases i <;> fin_cases j
  · exact ⟨β, h00⟩
  · exact ⟨0, by simpa using h01⟩
  · exact ⟨0, by simpa using h02⟩
  · exact ⟨γ, h10⟩
  · exact ⟨(1 - γ) / β, h11⟩
  · exact ⟨c12, h12⟩
  · exact ⟨-β, h20⟩
  · exact ⟨1, h21⟩
  · exact ⟨0, by simpa using h22⟩

private theorem r1b_step1_entries {U V W R X Y Z T : Matrix (Fin 3) (Fin 3) K} {α β γ : K}
    (hU : U 2 0 = -(α * β) ∧ U 2 1 = α ∧ U 0 0 = β ∧ U 1 0 = γ)
    (hV : V 2 0 = -(α * β) ∧ V 2 1 = α ∧ V 0 0 = β ∧ V 1 0 = γ)
    (hW : W 2 0 = -(α * β) ∧ W 2 1 = α ∧ W 0 0 = β ∧ W 1 0 = γ)
    (hR : R 2 0 = -(α * β) ∧ R 2 1 = α ∧ R 0 0 = β ∧ R 1 0 = γ)
    (hX : X 2 0 = -(α * β) ∧ X 2 1 = α ∧ X 0 0 = β ∧ X 1 0 = γ)
    (hY : Y 2 0 = -(α * β) ∧ Y 2 1 = α ∧ Y 0 0 = β ∧ Y 1 0 = γ)
    (hZ : Z 2 0 = -(α * β) ∧ Z 2 1 = α ∧ Z 0 0 = β ∧ Z 1 0 = γ)
    (hT : T 2 0 = -(α * β) ∧ T 2 1 = α ∧ T 0 0 = β ∧ T 1 0 = γ)
    (heq : emb123 U * emb145 V * emb246 W * emb356 R =
      emb356 T * emb246 Z * emb145 Y * emb123 X) :
    α * β * β * T 0 1 = 0 ∧
    α * β * (T 1 1 * β + γ - 1) = 0 := by
  have e := fun i j ↦ congrFun (congrFun heq i) j
  refine ⟨?_, ?_⟩
  · have h := e 2 0
    simp [emb123, emb145, emb246, emb356,
      hU.1, hU.2.1, hU.2.2.1, hU.2.2.2, hV.1, hV.2.1, hV.2.2.1, hV.2.2.2,
      hW.1, hW.2.1, hW.2.2.1, hW.2.2.2, hR.1, hR.2.1, hR.2.2.1, hR.2.2.2,
      hX.1, hX.2.1, hX.2.2.1, hX.2.2.2, hY.1, hY.2.1, hY.2.2.1, hY.2.2.2,
      hZ.1, hZ.2.1, hZ.2.2.1, hZ.2.2.2, hT.1, hT.2.1, hT.2.2.1, hT.2.2.2] at h
    linear_combination h
  · have h := e 4 0
    simp [emb123, emb145, emb246, emb356,
      hU.1, hU.2.1, hU.2.2.1, hU.2.2.2, hV.1, hV.2.1, hV.2.2.1, hV.2.2.2,
      hW.1, hW.2.1, hW.2.2.1, hW.2.2.2, hR.1, hR.2.1, hR.2.2.1, hR.2.2.2,
      hX.1, hX.2.1, hX.2.2.1, hX.2.2.2, hY.1, hY.2.1, hY.2.2.1, hY.2.2.2,
      hZ.1, hZ.2.1, hZ.2.2.1, hZ.2.2.2, hT.1, hT.2.1, hT.2.2.1, hT.2.2.2] at h
    linear_combination h

private theorem r1b_step2_entries {U V W R X Y Z T : Matrix (Fin 3) (Fin 3) K} {α β γ : K}
    (hU : U 0 0 = β ∧ U 0 1 = 0 ∧ U 1 0 = γ ∧ U 1 1 = (1 - γ) / β ∧ U 2 0 = -(α * β) ∧ U 2 1 = α)
    (hV : V 0 0 = β ∧ V 0 1 = 0 ∧ V 1 0 = γ ∧ V 1 1 = (1 - γ) / β ∧ V 2 0 = -(α * β) ∧ V 2 1 = α)
    (hW : W 0 0 = β ∧ W 0 1 = 0 ∧ W 1 0 = γ ∧ W 1 1 = (1 - γ) / β ∧ W 2 0 = -(α * β) ∧ W 2 1 = α)
    (hR : R 0 0 = β ∧ R 0 1 = 0 ∧ R 1 0 = γ ∧ R 1 1 = (1 - γ) / β ∧ R 2 0 = -(α * β) ∧ R 2 1 = α)
    (hX : X 0 0 = β ∧ X 0 1 = 0 ∧ X 1 0 = γ ∧ X 1 1 = (1 - γ) / β ∧ X 2 0 = -(α * β) ∧ X 2 1 = α)
    (hY : Y 0 0 = β ∧ Y 0 1 = 0 ∧ Y 1 0 = γ ∧ Y 1 1 = (1 - γ) / β ∧ Y 2 0 = -(α * β) ∧ Y 2 1 = α)
    (hZ : Z 0 0 = β ∧ Z 0 1 = 0 ∧ Z 1 0 = γ ∧ Z 1 1 = (1 - γ) / β ∧ Z 2 0 = -(α * β) ∧ Z 2 1 = α)
    (hT : T 0 0 = β ∧ T 0 1 = 0 ∧ T 1 0 = γ ∧ T 1 1 = (1 - γ) / β ∧ T 2 0 = -(α * β) ∧ T 2 1 = α)
    (heq : emb123 U * emb145 V * emb246 W * emb356 R =
      emb356 T * emb246 Z * emb145 Y * emb123 X) :
    α * (T 2 2 * ((1 - γ) / β) + α - 1) = 0 ∧
    T 0 2 * α * ((1 - γ) / β) = 0 ∧
    T 1 2 * α * ((1 - γ) / β) = 0 := by
  have e := fun i j ↦ congrFun (congrFun heq i) j
  refine ⟨?_, ?_, ?_⟩
  · have h := e 5 3
    simp [emb123, emb145, emb246, emb356,
      hU.1, hU.2.1, hU.2.2.1, hU.2.2.2.1, hU.2.2.2.2.1, hU.2.2.2.2.2,
      hV.1, hV.2.1, hV.2.2.1, hV.2.2.2.1, hV.2.2.2.2.1, hV.2.2.2.2.2,
      hW.1, hW.2.1, hW.2.2.1, hW.2.2.2.1, hW.2.2.2.2.1, hW.2.2.2.2.2,
      hR.1, hR.2.1, hR.2.2.1, hR.2.2.2.1, hR.2.2.2.2.1, hR.2.2.2.2.2,
      hX.1, hX.2.1, hX.2.2.1, hX.2.2.2.1, hX.2.2.2.2.1, hX.2.2.2.2.2,
      hY.1, hY.2.1, hY.2.2.1, hY.2.2.2.1, hY.2.2.2.2.1, hY.2.2.2.2.2,
      hZ.1, hZ.2.1, hZ.2.2.1, hZ.2.2.2.1, hZ.2.2.2.2.1, hZ.2.2.2.2.2,
      hT.1, hT.2.1, hT.2.2.1, hT.2.2.2.1, hT.2.2.2.2.1, hT.2.2.2.2.2] at h
    linear_combination -h
  · have h := e 2 3
    simp [emb123, emb145, emb246, emb356,
      hU.1, hU.2.1, hU.2.2.1, hU.2.2.2.1, hU.2.2.2.2.1, hU.2.2.2.2.2,
      hV.1, hV.2.1, hV.2.2.1, hV.2.2.2.1, hV.2.2.2.2.1, hV.2.2.2.2.2,
      hW.1, hW.2.1, hW.2.2.1, hW.2.2.2.1, hW.2.2.2.2.1, hW.2.2.2.2.2,
      hR.1, hR.2.1, hR.2.2.1, hR.2.2.2.1, hR.2.2.2.2.1, hR.2.2.2.2.2,
      hX.1, hX.2.1, hX.2.2.1, hX.2.2.2.1, hX.2.2.2.2.1, hX.2.2.2.2.2,
      hY.1, hY.2.1, hY.2.2.1, hY.2.2.2.1, hY.2.2.2.2.1, hY.2.2.2.2.2,
      hZ.1, hZ.2.1, hZ.2.2.1, hZ.2.2.2.1, hZ.2.2.2.2.1, hZ.2.2.2.2.2,
      hT.1, hT.2.1, hT.2.2.1, hT.2.2.2.1, hT.2.2.2.2.1, hT.2.2.2.2.2] at h
    rcases h with (h | h) | h | h <;> simp [h]
  · have h := e 4 3
    simp [emb123, emb145, emb246, emb356,
      hU.1, hU.2.1, hU.2.2.1, hU.2.2.2.1, hU.2.2.2.2.1, hU.2.2.2.2.2,
      hV.1, hV.2.1, hV.2.2.1, hV.2.2.2.1, hV.2.2.2.2.1, hV.2.2.2.2.2,
      hW.1, hW.2.1, hW.2.2.1, hW.2.2.2.1, hW.2.2.2.2.1, hW.2.2.2.2.2,
      hR.1, hR.2.1, hR.2.2.1, hR.2.2.2.1, hR.2.2.2.2.1, hR.2.2.2.2.2,
      hX.1, hX.2.1, hX.2.2.1, hX.2.2.2.1, hX.2.2.2.2.1, hX.2.2.2.2.2,
      hY.1, hY.2.1, hY.2.2.1, hY.2.2.2.1, hY.2.2.2.2.1, hY.2.2.2.2.2,
      hZ.1, hZ.2.1, hZ.2.2.1, hZ.2.2.2.1, hZ.2.2.2.2.1, hZ.2.2.2.2.2,
      hT.1, hT.2.1, hT.2.2.1, hT.2.2.2.1, hT.2.2.2.2.1, hT.2.2.2.2.2] at h
    linear_combination -h

private theorem r1b_gamma1_entries {U V W R X Y Z T : Matrix (Fin 3) (Fin 3) K} {β : K}
    (hU : U 0 0 = β ∧ U 0 1 = 0 ∧ U 1 0 = 1 ∧ U 1 1 = 0 ∧ U 2 0 = -β ∧ U 2 1 = 1)
    (hV : V 0 0 = β ∧ V 0 1 = 0 ∧ V 1 0 = 1 ∧ V 1 1 = 0 ∧ V 2 0 = -β ∧ V 2 1 = 1)
    (hW : W 0 0 = β ∧ W 0 1 = 0 ∧ W 1 0 = 1 ∧ W 1 1 = 0 ∧ W 2 0 = -β ∧ W 2 1 = 1)
    (hR : R 0 0 = β ∧ R 0 1 = 0 ∧ R 1 0 = 1 ∧ R 1 1 = 0 ∧ R 2 0 = -β ∧ R 2 1 = 1)
    (hX : X 0 0 = β ∧ X 0 1 = 0 ∧ X 1 0 = 1 ∧ X 1 1 = 0 ∧ X 2 0 = -β ∧ X 2 1 = 1)
    (hY : Y 0 0 = β ∧ Y 0 1 = 0 ∧ Y 1 0 = 1 ∧ Y 1 1 = 0 ∧ Y 2 0 = -β ∧ Y 2 1 = 1)
    (hZ : Z 0 0 = β ∧ Z 0 1 = 0 ∧ Z 1 0 = 1 ∧ Z 1 1 = 0 ∧ Z 2 0 = -β ∧ Z 2 1 = 1)
    (hT : T 0 0 = β ∧ T 0 1 = 0 ∧ T 1 0 = 1 ∧ T 1 1 = 0 ∧ T 2 0 = -β ∧ T 2 1 = 1)
    (heq : emb123 U * emb145 V * emb246 W * emb356 R =
      emb356 T * emb246 Z * emb145 Y * emb123 X) :
    Y 0 2 = 0 ∧
    (X 0 2 = 0 → β * (T 2 2 * (Y 1 2 - X 1 2) + (Y 2 2 - X 2 2)) = 0) := by
  have e := fun i j ↦ congrFun (congrFun heq i) j
  refine ⟨?_, fun hx02 ↦ ?_⟩
  · have h := e 0 4
    simp [emb123, emb145, emb246, emb356,
      hU.1, hU.2.1, hU.2.2.1, hU.2.2.2.1, hU.2.2.2.2.1, hU.2.2.2.2.2,
      hV.1, hV.2.1, hV.2.2.1, hV.2.2.2.1, hV.2.2.2.2.1, hV.2.2.2.2.2,
      hW.1, hW.2.1, hW.2.2.1, hW.2.2.2.1, hW.2.2.2.2.1, hW.2.2.2.2.2,
      hR.1, hR.2.1, hR.2.2.1, hR.2.2.2.1, hR.2.2.2.2.1, hR.2.2.2.2.2,
      hX.1, hX.2.1, hX.2.2.1, hX.2.2.2.1, hX.2.2.2.2.1, hX.2.2.2.2.2,
      hY.1, hY.2.1, hY.2.2.1, hY.2.2.2.1, hY.2.2.2.2.1, hY.2.2.2.2.2,
      hZ.1, hZ.2.1, hZ.2.2.1, hZ.2.2.2.1, hZ.2.2.2.2.1, hZ.2.2.2.2.2,
      hT.1, hT.2.1, hT.2.2.1, hT.2.2.2.1, hT.2.2.2.2.1, hT.2.2.2.2.2] at h
    linear_combination -h
  · have h52 := e 5 2
    have h54 := e 5 4
    simp [emb123, emb145, emb246, emb356,
      hU.1, hU.2.1, hU.2.2.1, hU.2.2.2.1, hU.2.2.2.2.1, hU.2.2.2.2.2,
      hV.1, hV.2.1, hV.2.2.1, hV.2.2.2.1, hV.2.2.2.2.1, hV.2.2.2.2.2,
      hW.1, hW.2.1, hW.2.2.1, hW.2.2.2.1, hW.2.2.2.2.1, hW.2.2.2.2.2,
      hR.1, hR.2.1, hR.2.2.1, hR.2.2.2.1, hR.2.2.2.2.1, hR.2.2.2.2.2,
      hX.1, hX.2.1, hX.2.2.1, hX.2.2.2.1, hX.2.2.2.2.1, hX.2.2.2.2.2, hx02,
      hY.1, hY.2.1, hY.2.2.1, hY.2.2.2.1, hY.2.2.2.2.1, hY.2.2.2.2.2,
      hZ.1, hZ.2.1, hZ.2.2.1, hZ.2.2.2.1, hZ.2.2.2.2.1, hZ.2.2.2.2.2,
      hT.1, hT.2.1, hT.2.2.1, hT.2.2.2.1, hT.2.2.2.2.1, hT.2.2.2.2.2] at h52 h54
    linear_combination -(h52 + β * h54)

private theorem r1b_collapses_to_const [Infinite K]
    (A : Matrix (Fin 3) (Fin 3) (MvPolynomial (Fin n) K))
    (hdet : A.det ≠ 0) {α β γ : K} (hα : α ≠ 0) (hβ : β ≠ 0)
    (h20 : A 2 0 = C (-(α * β))) (h21 : A 2 1 = C α) (h00 : A 0 0 = C β) (h10 : A 1 0 = C γ)
    (hout : Generically fun x : Fin 4 × Fin n → K ↦
      ∃ q' : Quadruple (Fin n → K), LocalEquation4 (evalBlock3 A) (quadOf x) q') :
    IsConstPoly A := by
  have hall1 : ∀ p, evalBlock3 A p 2 0 = -(α * β) ∧ evalBlock3 A p 2 1 = α ∧
      evalBlock3 A p 0 0 = β ∧ evalBlock3 A p 1 0 = γ := fun p ↦ by
    simp [evalBlock3, h20, h21, h00, h10]
  -- Step 1: A 0 1 = 0 and A 1 1 = C ((1 - γ) / β)
  have h01 : A 0 1 = 0 := by
    have hP : C (α * β * β) * inSlot 3 (A 0 1) = 0 :=
      poly_eq_zero_of_output_implies hout _ fun x q' hq' ↦ by
        have h := (r1b_step1_entries (hall1 q'.1) (hall1 q'.2.1) (hall1 q'.2.2.1) (hall1 q'.2.2.2)
          (hall1 (quadOf x).1) (hall1 (quadOf x).2.1) (hall1 (quadOf x).2.2.1)
          (hall1 (quadOf x).2.2.2) hq').1
        simpa [eval_inSlot, evalBlock3, quadOf] using h
    exact (inSlot_eq_zero_iff 3 _).mp
      ((mul_eq_zero.mp hP).resolve_left (by simpa using mul_ne_zero (mul_ne_zero hα hβ) hβ))
  have h11 : A 1 1 = C ((1 - γ) / β) := by
    have hP : C (α * β) * (inSlot 3 (A 1 1) * C β + C γ - 1) = 0 :=
      poly_eq_zero_of_output_implies hout _ fun x q' hq' ↦ by
        have h := (r1b_step1_entries (hall1 q'.1) (hall1 q'.2.1) (hall1 q'.2.2.1) (hall1 q'.2.2.2)
          (hall1 (quadOf x).1) (hall1 (quadOf x).2.1) (hall1 (quadOf x).2.2.1)
          (hall1 (quadOf x).2.2.2) hq').2
        simpa [eval_inSlot, evalBlock3, quadOf] using h
    have hlin := (mul_eq_zero.mp hP).resolve_left (by simpa using mul_ne_zero hα hβ)
    have hsub : (inSlot 3 (A 1 1) - C ((1 - γ) / β)) * C β = 0 := by
      rw [sub_mul, ← map_mul, div_mul_cancel₀ _ hβ, map_sub, map_one]
      linear_combination hlin
    exact eq_C_of_inSlot_eq_C (sub_eq_zero.mp ((mul_eq_zero.mp hsub).resolve_right (by simpa using hβ)))
  have hall2 : ∀ p, evalBlock3 A p 0 0 = β ∧ evalBlock3 A p 0 1 = 0 ∧ evalBlock3 A p 1 0 = γ ∧
      evalBlock3 A p 1 1 = (1 - γ) / β ∧ evalBlock3 A p 2 0 = -(α * β) ∧
      evalBlock3 A p 2 1 = α := fun p ↦ by
    simp [evalBlock3, h00, h01, h10, h11, h20, h21]
  by_cases hγ1 : γ = 1
  · -- Subcase γ = 1: A 1 1 = 0, then (5,3) forces α = 1, (0,4) forces A 0 2 = 0,
    -- and (5,2) + β * (5,4) forces A 2 2 constant and A 1 2 constant!
    subst hγ1
    have hα1 : α = 1 := by
      have hP : C (α * (α - 1)) = (0 : MvPolynomial (Fin 4 × Fin n) K) :=
        poly_eq_zero_of_output_implies hout _ fun x q' hq' ↦ by
          have h := (r1b_step2_entries (hall2 q'.1) (hall2 q'.2.1) (hall2 q'.2.2.1) (hall2 q'.2.2.2)
            (hall2 (quadOf x).1) (hall2 (quadOf x).2.1) (hall2 (quadOf x).2.2.1)
            (hall2 (quadOf x).2.2.2) hq').1
          simpa using h
      have h0 : α * (α - 1) = 0 := C_injective _ _ (by simpa using hP)
      exact sub_eq_zero.mp ((mul_eq_zero.mp h0).resolve_left hα)
    subst hα1
    simp only [sub_self, zero_div, map_zero, one_mul] at h11 h20 hall2
    have h02 : A 0 2 = 0 := by
      have hP : inSlot 1 (A 0 2) = 0 :=
        poly_eq_zero_of_output_implies hout _ fun x q' hq' ↦ by
          have h := (r1b_gamma1_entries (hall2 q'.1) (hall2 q'.2.1) (hall2 q'.2.2.1)
            (hall2 q'.2.2.2) (hall2 (quadOf x).1) (hall2 (quadOf x).2.1) (hall2 (quadOf x).2.2.1)
            (hall2 (quadOf x).2.2.2) hq').1
          simpa [eval_inSlot, evalBlock3, quadOf] using h
      exact (inSlot_eq_zero_iff 1 _).mp hP
    have hsyz : inSlot 3 (A 2 2) * (inSlot 1 (A 1 2) - inSlot 0 (A 1 2)) +
        (inSlot 1 (A 2 2) - inSlot 0 (A 2 2)) = 0 := by
      have hP : C β * (inSlot 3 (A 2 2) * (inSlot 1 (A 1 2) - inSlot 0 (A 1 2)) +
          (inSlot 1 (A 2 2) - inSlot 0 (A 2 2))) = 0 :=
        poly_eq_zero_of_output_implies hout _ fun x q' hq' ↦ by
          have h := (r1b_gamma1_entries (hall2 q'.1) (hall2 q'.2.1) (hall2 q'.2.2.1)
            (hall2 q'.2.2.2) (hall2 (quadOf x).1) (hall2 (quadOf x).2.1) (hall2 (quadOf x).2.2.1)
            (hall2 (quadOf x).2.2.2) hq').2 (by simp [evalBlock3, h02])
          simpa [eval_inSlot, evalBlock3, quadOf] using h
      exact (mul_eq_zero.mp hP).resolve_left (by simpa using hβ)
    -- Show A 2 2 is constant by varying slot 3
    obtain ⟨δ, h22⟩ : ∃ δ : K, A 2 2 = C δ := by
      by_contra hnc
      have hne : ∃ t₁ t₂ : Fin n → K, eval t₁ (A 2 2) ≠ eval t₂ (A 2 2) := by
        by_contra hall_eq
        push Not at hall_eq
        exact hnc (exists_const_of_eval_eq hall_eq)
      obtain ⟨t₁, t₂, ht12⟩ := hne
      have h12_const : ∀ v₁ v₂ : Fin n → K, eval v₁ (A 1 2) = eval v₂ (A 1 2) := by
        intro v₁ v₂
        have e1 := congrArg (eval (pack4 v₂ v₁ v₁ t₁)) hsyz
        have e2 := congrArg (eval (pack4 v₂ v₁ v₁ t₂)) hsyz
        simp only [map_add, map_sub, map_mul, map_zero, eval_inSlot_pack4_0, eval_inSlot_pack4_1,
          eval_inSlot_pack4_3] at e1 e2
        have hdiff : (eval t₁ (A 2 2) - eval t₂ (A 2 2)) * (eval v₁ (A 1 2) - eval v₂ (A 1 2)) = 0 := by
          linear_combination e1 - e2
        exact sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_left (sub_ne_zero.mpr ht12))
      have e1 := congrArg (eval (pack4 t₂ t₁ t₁ t₁)) hsyz
      simp only [map_add, map_sub, map_mul, map_zero, eval_inSlot_pack4_0, eval_inSlot_pack4_1,
        eval_inSlot_pack4_3, h12_const t₁ t₂, sub_self, mul_zero, zero_add] at e1
      exact ht12 (sub_eq_zero.mp e1)
    by_cases hδ : δ = 0
    · subst hδ
      exact r1a_collapses_to_const A hdet one_ne_zero hβ (by simpa using h20) h21 h00
        (by simpa using h22) hout
    · rw [h22] at hsyz
      simp only [inSlot, rename_C, sub_self, add_zero] at hsyz
      have h12_eq : inSlot 1 (A 1 2) = inSlot 0 (A 1 2) :=
        sub_eq_zero.mp ((mul_eq_zero.mp hsyz).resolve_left (by simpa using hδ))
      obtain ⟨c12, h12⟩ := isConst_of_inSlot_eq_inSlot (by decide : (1 : Fin 4) ≠ 0) h12_eq
      rw [isConstPoly_iff]
      intro i j
      fin_cases i <;> fin_cases j
      · exact ⟨β, h00⟩
      · exact ⟨0, by simpa using h01⟩
      · exact ⟨0, by simpa using h02⟩
      · exact ⟨1, h10⟩
      · exact ⟨0, by simpa using h11⟩
      · exact ⟨c12, h12⟩
      · exact ⟨-β, h20⟩
      · exact ⟨1, h21⟩
      · exact ⟨δ, h22⟩
  · -- Subcase γ ≠ 1: (1 - γ) / β ≠ 0, so (5,3), (2,3), (4,3) force A 2 2, A 0 2, A 1 2 constant!
    have hγne : (1 - γ) / β ≠ 0 := div_ne_zero (sub_ne_zero.mpr (Ne.symm hγ1)) hβ
    have h22 : A 2 2 = C ((1 - α) / ((1 - γ) / β)) := by
      have hP : C α * (inSlot 3 (A 2 2) * C ((1 - γ) / β) + C α - 1) = 0 :=
        poly_eq_zero_of_output_implies hout _ fun x q' hq' ↦ by
          have h := (r1b_step2_entries (hall2 q'.1) (hall2 q'.2.1) (hall2 q'.2.2.1) (hall2 q'.2.2.2)
            (hall2 (quadOf x).1) (hall2 (quadOf x).2.1) (hall2 (quadOf x).2.2.1)
            (hall2 (quadOf x).2.2.2) hq').1
          simpa [eval_inSlot, evalBlock3, quadOf] using h
      have hlin := (mul_eq_zero.mp hP).resolve_left (by simpa using hα)
      have hsub : (inSlot 3 (A 2 2) - C ((1 - α) / ((1 - γ) / β))) * C ((1 - γ) / β) = 0 := by
        rw [sub_mul, ← map_mul, div_mul_cancel₀ _ hγne, map_sub, map_one]
        linear_combination hlin
      exact eq_C_of_inSlot_eq_C
        (sub_eq_zero.mp ((mul_eq_zero.mp hsub).resolve_right (by simpa using hγne)))
    have h02 : A 0 2 = 0 := by
      have hP : inSlot 3 (A 0 2) * C (α * ((1 - γ) / β)) = 0 :=
        poly_eq_zero_of_output_implies hout _ fun x q' hq' ↦ by
          have h := (r1b_step2_entries (hall2 q'.1) (hall2 q'.2.1) (hall2 q'.2.2.1) (hall2 q'.2.2.2)
            (hall2 (quadOf x).1) (hall2 (quadOf x).2.1) (hall2 (quadOf x).2.2.1)
            (hall2 (quadOf x).2.2.2) hq').2.1
          simpa [eval_inSlot, evalBlock3, quadOf, mul_assoc] using h
      exact (inSlot_eq_zero_iff 3 _).mp
        ((mul_eq_zero.mp hP).resolve_right (by simpa using mul_ne_zero hα hγne))
    have h12 : A 1 2 = 0 := by
      have hP : inSlot 3 (A 1 2) * C (α * ((1 - γ) / β)) = 0 :=
        poly_eq_zero_of_output_implies hout _ fun x q' hq' ↦ by
          have h := (r1b_step2_entries (hall2 q'.1) (hall2 q'.2.1) (hall2 q'.2.2.1) (hall2 q'.2.2.2)
            (hall2 (quadOf x).1) (hall2 (quadOf x).2.1) (hall2 (quadOf x).2.2.1)
            (hall2 (quadOf x).2.2.2) hq').2.2
          simpa [eval_inSlot, evalBlock3, quadOf, mul_assoc] using h
      exact (inSlot_eq_zero_iff 3 _).mp
        ((mul_eq_zero.mp hP).resolve_right (by simpa using mul_ne_zero hα hγne))
    rw [isConstPoly_iff]
    intro i j
    fin_cases i <;> fin_cases j
    · exact ⟨β, h00⟩
    · exact ⟨0, by simpa using h01⟩
    · exact ⟨0, by simpa using h02⟩
    · exact ⟨γ, h10⟩
    · exact ⟨(1 - γ) / β, h11⟩
    · exact ⟨0, by simpa using h12⟩
    · exact ⟨-(α * β), h20⟩
    · exact ⟨α, h21⟩
    · exact ⟨(1 - α) / ((1 - γ) / β), h22⟩

/-- **Collapse of `(R1)`:** every invertible polynomial family in branch `(R1)` with generically
existing outputs is a constant matrix. -/
theorem r1_collapses_to_const [Infinite K]
    (A : Matrix (Fin 3) (Fin 3) (MvPolynomial (Fin n) K))
    (hdet : A.det ≠ 0) {c α β : K} (hc : c ≠ 0) (hrel : α * β + c = 0)
    (h20 : A 2 0 = C c) (h21 : A 2 1 = C α) (h00 : A 0 0 = C β)
    (hbr : A 2 2 = 0 ∨ ∃ γ : K, A 1 0 = C γ)
    (hout : Generically fun x : Fin 4 × Fin n → K ↦
      ∃ q' : Quadruple (Fin n → K), LocalEquation4 (evalBlock3 A) (quadOf x) q') :
    IsConstPoly A := by
  have hc_eq : c = -(α * β) := eq_neg_of_add_eq_zero_right hrel
  have hαβ : α * β ≠ 0 := by intro h0; apply hc; rw [hc_eq, h0, neg_zero]
  have hα : α ≠ 0 := left_ne_zero_of_mul hαβ
  have hβ : β ≠ 0 := right_ne_zero_of_mul hαβ
  rw [hc_eq] at h20
  rcases hbr with h22 | ⟨γ, h10⟩
  · exact r1a_collapses_to_const A hdet hα hβ h20 h21 h00 h22 hout
  · exact r1b_collapses_to_const A hdet hα hβ h20 h21 h00 h10 hout

/-- **Collapse of `(R2)`** (immediate corollary of `r1_collapses_to_const` by `antiTranspose`). -/
theorem r2_collapses_to_const [Infinite K]
    (A : Matrix (Fin 3) (Fin 3) (MvPolynomial (Fin n) K))
    (hdet : A.det ≠ 0) {c γ δ : K} (hc : c ≠ 0) (hrel : γ * δ + c = 0)
    (h20 : A 2 0 = C c) (h10 : A 1 0 = C γ) (h22 : A 2 2 = C δ)
    (hbr : A 0 0 = 0 ∨ ∃ α : K, A 2 1 = C α)
    (hout : Generically fun x : Fin 4 × Fin n → K ↦
      ∃ q' : Quadruple (Fin n → K), LocalEquation4 (evalBlock3 A) (quadOf x) q') :
    IsConstPoly A := by
  refine isConstPoly_antiTranspose (r1_collapses_to_const (antiTranspose A)
    (by rwa [antiTranspose_det]) hc hrel
    (by simp [antiTranspose, rev3, h20])
    (by simp [antiTranspose, rev3, h10])
    (by simp [antiTranspose, rev3, h22])
    ?_ (generically_has_output_antiTranspose hout))
  rcases hbr with h00 | ⟨α, h21⟩
  · exact Or.inl (by simp [antiTranspose, rev3, h00])
  · exact Or.inr ⟨α, by simp [antiTranspose, rev3, h21]⟩

end R1R2Collapse

/-! ### Complete one-sided classification -/

section OneSidedClassification

variable {K : Type*} [Field K] {n : ℕ}

/-- **Complete one-sided output classification (without assuming `A 2 0 = 0`):**
over any infinite field `K`, every invertible polynomial family `A` (`A.det ≠ 0`) for which generic
inputs admit at least one output is either constant or satisfies `A 2 0 = 0 ∧ (A 1 0 = 0 ∨ A 2 1 = 0)`. -/
theorem classify_one_sided_output [Infinite K]
    (A : Matrix (Fin 3) (Fin 3) (MvPolynomial (Fin n) K))
    (hdet : A.det ≠ 0)
    (hout : Generically fun x : Fin 4 × Fin n → K ↦
      ∃ q' : Quadruple (Fin n → K), LocalEquation4 (evalBlock3 A) (quadOf x) q') :
    IsConstPoly A ∨ (A 2 0 = 0 ∧ (A 1 0 = 0 ∨ A 2 1 = 0)) := by
  have h50 : rhs50Poly A = 0 := rhs50_eq_zero_of_generically_has_output A hout
  have hpt : ∀ x y z t : Fin n → K, rhs50Val (evalBlock3 A) x y z t = 0 := by
    intro x y z t
    have he := congrArg (eval (pack4 x y z t)) h50
    rw [eval_rhs50Poly, map_zero, input_entry] at he
    simpa [rhs50Val, quadOf, pack4] using he
  rcases (rhs50_zero_iff_branches (evalBlock3 A)).mp hpt with
    ⟨h20, h22 | h00 | h10 | h21⟩ |
    ⟨c, α, β, hc, hrel, hall, h22 | ⟨γ, h10⟩⟩ |
    ⟨c, γ, δ, hc, hrel, hall, h00 | ⟨α, h21⟩⟩
  · have h20p : A 2 0 = 0 := poly_eq_zero_of_eval_eq_zero h20
    have h22p : A 2 2 = 0 := poly_eq_zero_of_eval_eq_zero h22
    exact Or.inr ⟨h20p, Or.inl (r0_22_forces_a10_zero A hdet h20p h22p hout)⟩
  · have h20p : A 2 0 = 0 := poly_eq_zero_of_eval_eq_zero h20
    have h00p : A 0 0 = 0 := poly_eq_zero_of_eval_eq_zero h00
    exact Or.inr ⟨h20p, Or.inr (r0_00_forces_a21_zero A hdet h20p h00p hout)⟩
  · exact Or.inr ⟨poly_eq_zero_of_eval_eq_zero h20, Or.inl (poly_eq_zero_of_eval_eq_zero h10)⟩
  · exact Or.inr ⟨poly_eq_zero_of_eval_eq_zero h20, Or.inr (poly_eq_zero_of_eval_eq_zero h21)⟩
  · exact Or.inl (r1_collapses_to_const A hdet hc hrel
      (poly_eq_C_of_eval_eq fun p ↦ (hall p).1)
      (poly_eq_C_of_eval_eq fun p ↦ (hall p).2.1)
      (poly_eq_C_of_eval_eq fun p ↦ (hall p).2.2)
      (Or.inl (poly_eq_zero_of_eval_eq_zero h22)) hout)
  · exact Or.inl (r1_collapses_to_const A hdet hc hrel
      (poly_eq_C_of_eval_eq fun p ↦ (hall p).1)
      (poly_eq_C_of_eval_eq fun p ↦ (hall p).2.1)
      (poly_eq_C_of_eval_eq fun p ↦ (hall p).2.2)
      (Or.inr ⟨γ, poly_eq_C_of_eval_eq h10⟩) hout)
  · exact Or.inl (r2_collapses_to_const A hdet hc hrel
      (poly_eq_C_of_eval_eq fun p ↦ (hall p).1)
      (poly_eq_C_of_eval_eq fun p ↦ (hall p).2.1)
      (poly_eq_C_of_eval_eq fun p ↦ (hall p).2.2)
      (Or.inl (poly_eq_zero_of_eval_eq_zero h00)) hout)
  · exact Or.inl (r2_collapses_to_const A hdet hc hrel
      (poly_eq_C_of_eval_eq fun p ↦ (hall p).1)
      (poly_eq_C_of_eval_eq fun p ↦ (hall p).2.1)
      (poly_eq_C_of_eval_eq fun p ↦ (hall p).2.2)
      (Or.inr ⟨α, poly_eq_C_of_eval_eq h21⟩) hout)

/-- **Complete one-sided input classification (without assuming `A 0 2 = 0`):**
immediate corollary of `classify_one_sided_output` via matrix transpose. -/
theorem classify_one_sided_input [Infinite K]
    (A : Matrix (Fin 3) (Fin 3) (MvPolynomial (Fin n) K))
    (hdet : A.det ≠ 0)
    (hin : Generically fun x : Fin 4 × Fin n → K ↦
      ∃ q : Quadruple (Fin n → K), LocalEquation4 (evalBlock3 A) q (quadOf x)) :
    IsConstPoly A ∨ (A 0 2 = 0 ∧ (A 0 1 = 0 ∨ A 1 2 = 0)) := by
  have h := classify_one_sided_output Aᵀ (by rwa [Matrix.det_transpose])
    (generically_has_output_transpose_of_input hin)
  rcases h with hconst | ⟨h02, h01 | h12⟩
  · exact Or.inl (isConstPoly_transpose hconst)
  · exact Or.inr ⟨h02, Or.inl h01⟩
  · exact Or.inr ⟨h02, Or.inr h12⟩

end OneSidedClassification

/-! ### Complete `row2` and `col2` syzygy collapse -/

section Row2Col2Collapse

variable {K : Type*} [Field K] {n : ℕ}

/-- A polynomial matrix lies in `row2` (`[[a, 0, 0], [b, c, d], [0, 0, e]]`). -/
def IsRow2 (A : Matrix (Fin 3) (Fin 3) (MvPolynomial (Fin n) K)) : Prop :=
  A 0 1 = 0 ∧ A 0 2 = 0 ∧ A 2 0 = 0 ∧ A 2 1 = 0

/-- A polynomial matrix lies in `col2` (`[[a, b, 0], [0, c, 0], [0, d, e]]`). -/
def IsCol2 (A : Matrix (Fin 3) (Fin 3) (MvPolynomial (Fin n) K)) : Prop :=
  A 0 2 = 0 ∧ A 1 0 = 0 ∧ A 1 2 = 0 ∧ A 2 0 = 0

/-- A polynomial matrix lies in `ShapeA` (`[[a, b, 0], [c, d, 0], [0, 0, e]]`). -/
def IsShapeAPoly (A : Matrix (Fin 3) (Fin 3) (MvPolynomial (Fin n) K)) : Prop :=
  A 0 2 = 0 ∧ A 1 2 = 0 ∧ A 2 0 = 0 ∧ A 2 1 = 0

/-- A polynomial matrix lies in `ShapeA'` (`[[a, 0, 0], [0, b, c], [0, d, e]]`). -/
def IsShapeA'Poly (A : Matrix (Fin 3) (Fin 3) (MvPolynomial (Fin n) K)) : Prop :=
  A 0 1 = 0 ∧ A 0 2 = 0 ∧ A 1 0 = 0 ∧ A 2 0 = 0

private theorem row2_const_ratio_entries {U V W R X Y Z T : Matrix (Fin 3) (Fin 3) K} {lam mu : K}
    (hU : U 0 1 = 0 ∧ U 0 2 = 0 ∧ U 2 0 = 0 ∧ U 2 1 = 0 ∧ U 1 2 = lam * U 2 2 ∧ U 1 0 = mu * U 1 1)
    (hV : V 0 1 = 0 ∧ V 0 2 = 0 ∧ V 2 0 = 0 ∧ V 2 1 = 0 ∧ V 1 2 = lam * V 2 2 ∧ V 1 0 = mu * V 1 1)
    (hW : W 0 1 = 0 ∧ W 0 2 = 0 ∧ W 2 0 = 0 ∧ W 2 1 = 0 ∧ W 1 2 = lam * W 2 2 ∧ W 1 0 = mu * W 1 1)
    (hR : R 0 1 = 0 ∧ R 0 2 = 0 ∧ R 2 0 = 0 ∧ R 2 1 = 0 ∧ R 1 2 = lam * R 2 2 ∧ R 1 0 = mu * R 1 1)
    (hX : X 0 1 = 0 ∧ X 0 2 = 0 ∧ X 2 0 = 0 ∧ X 2 1 = 0 ∧ X 1 2 = lam * X 2 2 ∧ X 1 0 = mu * X 1 1)
    (hY : Y 0 1 = 0 ∧ Y 0 2 = 0 ∧ Y 2 0 = 0 ∧ Y 2 1 = 0 ∧ Y 1 2 = lam * Y 2 2 ∧ Y 1 0 = mu * Y 1 1)
    (hZ : Z 0 1 = 0 ∧ Z 0 2 = 0 ∧ Z 2 0 = 0 ∧ Z 2 1 = 0 ∧ Z 1 2 = lam * Z 2 2 ∧ Z 1 0 = mu * Z 1 1)
    (hT : T 0 1 = 0 ∧ T 0 2 = 0 ∧ T 2 0 = 0 ∧ T 2 1 = 0 ∧ T 1 2 = lam * T 2 2 ∧ T 1 0 = mu * T 1 1)
    (heq : emb123 U * emb145 V * emb246 W * emb356 R =
      emb356 T * emb246 Z * emb145 Y * emb123 X) :
    lam * X 2 2 * (Z 0 0 - T 0 0) = 0 ∧
    mu * Z 1 1 * (X 1 1 - Y 1 1) = 0 ∧
    lam * mu * Z 1 1 * (X 2 2 - Y 2 2) = 0 := by
  have e := fun i j ↦ congrFun (congrFun heq i) j
  refine ⟨?_, ?_, ?_⟩
  · have h12 := e 1 2; have h22 := e 2 2
    simp [emb123, emb145, emb246, emb356,
      hU.1, hU.2.1, hU.2.2.1, hU.2.2.2.1, hU.2.2.2.2.1, hU.2.2.2.2.2,
      hV.1, hV.2.1, hV.2.2.1, hV.2.2.2.1, hV.2.2.2.2.1, hV.2.2.2.2.2,
      hW.1, hW.2.1, hW.2.2.1, hW.2.2.2.1, hW.2.2.2.2.1, hW.2.2.2.2.2,
      hR.1, hR.2.1, hR.2.2.1, hR.2.2.2.1, hR.2.2.2.2.1, hR.2.2.2.2.2,
      hX.1, hX.2.1, hX.2.2.1, hX.2.2.2.1, hX.2.2.2.2.1, hX.2.2.2.2.2,
      hY.1, hY.2.1, hY.2.2.1, hY.2.2.2.1, hY.2.2.2.2.1, hY.2.2.2.2.2,
      hZ.1, hZ.2.1, hZ.2.2.1, hZ.2.2.2.1, hZ.2.2.2.2.1, hZ.2.2.2.2.2,
      hT.1, hT.2.1, hT.2.2.1, hT.2.2.2.1, hT.2.2.2.2.1, hT.2.2.2.2.2] at h12 h22
    linear_combination -(h12 - lam * h22)
  · have h31 := e 3 1; have h33 := e 3 3
    simp [emb123, emb145, emb246, emb356,
      hU.1, hU.2.1, hU.2.2.1, hU.2.2.2.1, hU.2.2.2.2.1, hU.2.2.2.2.2,
      hV.1, hV.2.1, hV.2.2.1, hV.2.2.2.1, hV.2.2.2.2.1, hV.2.2.2.2.2,
      hW.1, hW.2.1, hW.2.2.1, hW.2.2.2.1, hW.2.2.2.2.1, hW.2.2.2.2.2,
      hR.1, hR.2.1, hR.2.2.1, hR.2.2.2.1, hR.2.2.2.2.1, hR.2.2.2.2.2,
      hX.1, hX.2.1, hX.2.2.1, hX.2.2.2.1, hX.2.2.2.2.1, hX.2.2.2.2.2,
      hY.1, hY.2.1, hY.2.2.1, hY.2.2.2.1, hY.2.2.2.2.1, hY.2.2.2.2.2,
      hZ.1, hZ.2.1, hZ.2.2.1, hZ.2.2.2.1, hZ.2.2.2.2.1, hZ.2.2.2.2.2,
      hT.1, hT.2.1, hT.2.2.1, hT.2.2.2.1, hT.2.2.2.2.1, hT.2.2.2.2.2] at h31 h33
    linear_combination -(h31 - mu * h33)
  · have h32 := e 3 2; have h34 := e 3 4
    simp [emb123, emb145, emb246, emb356,
      hU.1, hU.2.1, hU.2.2.1, hU.2.2.2.1, hU.2.2.2.2.1, hU.2.2.2.2.2,
      hV.1, hV.2.1, hV.2.2.1, hV.2.2.2.1, hV.2.2.2.2.1, hV.2.2.2.2.2,
      hW.1, hW.2.1, hW.2.2.1, hW.2.2.2.1, hW.2.2.2.2.1, hW.2.2.2.2.2,
      hR.1, hR.2.1, hR.2.2.1, hR.2.2.2.1, hR.2.2.2.2.1, hR.2.2.2.2.2,
      hX.1, hX.2.1, hX.2.2.1, hX.2.2.2.1, hX.2.2.2.2.1, hX.2.2.2.2.2,
      hY.1, hY.2.1, hY.2.2.1, hY.2.2.2.1, hY.2.2.2.2.1, hY.2.2.2.2.2,
      hZ.1, hZ.2.1, hZ.2.2.1, hZ.2.2.2.1, hZ.2.2.2.2.1, hZ.2.2.2.2.2,
      hT.1, hT.2.1, hT.2.2.1, hT.2.2.2.1, hT.2.2.2.2.1, hT.2.2.2.2.2] at h32 h34
    linear_combination -(h32 - mu * h34)

/-- **Complete collapse of `row2`:** an invertible polynomial family in `row2` with generically
existing outputs is either constant, `ShapeA`, or `ShapeA'`. -/
theorem row2_collapses [Infinite K]
    (A : Matrix (Fin 3) (Fin 3) (MvPolynomial (Fin n) K))
    (hdet : A.det ≠ 0) (hr : IsRow2 A)
    (hout : Generically fun x : Fin 4 × Fin n → K ↦
      ∃ q' : Quadruple (Fin n → K), LocalEquation4 (evalBlock3 A) (quadOf x) q') :
    IsConstPoly A ∨ IsShapeAPoly A ∨ IsShapeA'Poly A := by
  by_cases h12 : A 1 2 = 0
  · exact Or.inr (Or.inl ⟨hr.2.1, h12, hr.2.2.1, hr.2.2.2⟩)
  by_cases h10 : A 1 0 = 0
  · exact Or.inr (Or.inr ⟨hr.1, hr.2.1, h10, hr.2.2.1⟩)
  -- Both A 1 2 ≠ 0 and A 1 0 ≠ 0. Also A 1 1 ≠ 0 and A 2 2 ≠ 0 from det ≠ 0.
  have h11 : A 1 1 ≠ 0 := by
    intro h0; exact hdet (by simp [Matrix.det_fin_three, hr.1, hr.2.1, hr.2.2.1, hr.2.2.2, h0])
  have h22 : A 2 2 ≠ 0 := by
    intro h0; exact hdet (by simp [Matrix.det_fin_three, hr.1, hr.2.1, hr.2.2.1, hr.2.2.2, h0])
  -- The row2 syzygy vanishes identically in 4n variables
  have hrow_pt : ∀ p, evalBlock3 A p 0 1 = 0 ∧ evalBlock3 A p 0 2 = 0 ∧
      evalBlock3 A p 2 0 = 0 ∧ evalBlock3 A p 2 1 = 0 := fun p ↦ by
    simp [evalBlock3, hr.1, hr.2.1, hr.2.2.1, hr.2.2.2]
  have hsyz :
      inSlot 0 (A 1 2) * inSlot 2 (A 1 0) * inSlot 3 (A 1 1) * inSlot 1 (A 2 2) -
      inSlot 1 (A 1 2) * inSlot 2 (A 1 1) * inSlot 3 (A 1 0) * inSlot 0 (A 2 2) = 0 :=
    poly_eq_zero_of_output_implies hout _ fun x q' hq' ↦ by
      have hL := row2_output_syzygy (hrow_pt q'.1) (hrow_pt q'.2.1) (hrow_pt q'.2.2.1)
        (hrow_pt q'.2.2.2)
      have hR := row2_input_syzygy_val (hrow_pt (quadOf x).1) (hrow_pt (quadOf x).2.1)
        (hrow_pt (quadOf x).2.2.1) (hrow_pt (quadOf x).2.2.2)
      simp only [LocalEquation4, TrackT.LocalTetrahedron3x3.LocalEquation] at hq'
      rw [hq'] at hL
      have h0 := hR.symm.trans (sub_eq_zero.mpr hL)
      simpa [eval_inSlot, evalBlock3, quadOf] using h0
  -- Find points where A 1 2 * A 2 2 ≠ 0 and A 1 0 * A 1 1 ≠ 0
  have hp1 : ∃ p₁ : Fin n → K, eval p₁ (A 1 2 * A 2 2) ≠ 0 := by
    by_contra hno; push Not at hno
    exact mul_ne_zero h12 h22 (poly_eq_zero_of_eval_eq_zero hno)
  have hp2 : ∃ p₂ : Fin n → K, eval p₂ (A 1 0 * A 1 1) ≠ 0 := by
    by_contra hno; push Not at hno
    exact mul_ne_zero h10 h11 (poly_eq_zero_of_eval_eq_zero hno)
  obtain ⟨p₁, hp₁⟩ := hp1
  obtain ⟨p₂, hp₂⟩ := hp2
  rw [map_mul] at hp₁ hp₂
  have hp₁_12 : eval p₁ (A 1 2) ≠ 0 := left_ne_zero_of_mul hp₁
  have hp₁_22 : eval p₁ (A 2 2) ≠ 0 := right_ne_zero_of_mul hp₁
  have hp₂_10 : eval p₂ (A 1 0) ≠ 0 := left_ne_zero_of_mul hp₂
  have hp₂_11 : eval p₂ (A 1 1) ≠ 0 := right_ne_zero_of_mul hp₂
  -- Set lam = A₁₂(p₁)/A₂₂(p₁) ≠ 0 and mu = A₁₀(p₂)/A₁₁(p₂) ≠ 0
  let lam : K := eval p₁ (A 1 2) / eval p₁ (A 2 2)
  let mu : K := eval p₂ (A 1 0) / eval p₂ (A 1 1)
  have hlam : lam ≠ 0 := div_ne_zero hp₁_12 hp₁_22
  have hmu : mu ≠ 0 := div_ne_zero hp₂_10 hp₂_11
  have h12_eq : A 1 2 = C lam * A 2 2 := by
    refine MvPolynomial.funext fun v ↦ ?_
    have he := congrArg (eval (pack4 v p₁ p₂ p₂)) hsyz
    simp only [map_sub, map_mul, map_zero, eval_inSlot_pack4_0, eval_inSlot_pack4_1,
      eval_inSlot_pack4_2, eval_inSlot_pack4_3] at he
    have hfac : (eval p₂ (A 1 0) * eval p₂ (A 1 1)) *
        (eval v (A 1 2) * eval p₁ (A 2 2) - eval p₁ (A 1 2) * eval v (A 2 2)) = 0 := by
      linear_combination he
    have hcr := sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_left (mul_ne_zero hp₂_10 hp₂_11))
    rw [map_mul, eval_C]
    exact eq_div_of_mul_eq hp₁_22 hcr |>.trans (by ring)
  have h10_eq : A 1 0 = C mu * A 1 1 := by
    refine MvPolynomial.funext fun v ↦ ?_
    have he := congrArg (eval (pack4 p₁ p₁ v p₂)) hsyz
    simp only [map_sub, map_mul, map_zero, eval_inSlot_pack4_0, eval_inSlot_pack4_1,
      eval_inSlot_pack4_2, eval_inSlot_pack4_3] at he
    have hfac : (eval p₁ (A 1 2) * eval p₁ (A 2 2)) *
        (eval v (A 1 0) * eval p₂ (A 1 1) - eval p₂ (A 1 0) * eval v (A 1 1)) = 0 := by
      linear_combination he
    have hcr := sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_left (mul_ne_zero hp₁_12 hp₁_22))
    rw [map_mul, eval_C]
    exact eq_div_of_mul_eq hp₂_11 hcr |>.trans (by ring)
  -- Now use the 3 constant-ratio syzygies to prove A 0 0, A 1 1, A 2 2 are constant!
  have hall : ∀ p, evalBlock3 A p 0 1 = 0 ∧ evalBlock3 A p 0 2 = 0 ∧ evalBlock3 A p 2 0 = 0 ∧
      evalBlock3 A p 2 1 = 0 ∧ evalBlock3 A p 1 2 = lam * evalBlock3 A p 2 2 ∧
      evalBlock3 A p 1 0 = mu * evalBlock3 A p 1 1 := fun p ↦ by
    simp [evalBlock3, hr.1, hr.2.1, hr.2.2.1, hr.2.2.2, h12_eq, h10_eq]
  have h00_eq : inSlot 2 (A 0 0) = inSlot 3 (A 0 0) := by
    have hP : C lam * inSlot 0 (A 2 2) * (inSlot 2 (A 0 0) - inSlot 3 (A 0 0)) = 0 :=
      poly_eq_zero_of_output_implies hout _ fun x q' hq' ↦ by
        have h := (row2_const_ratio_entries (hall q'.1) (hall q'.2.1) (hall q'.2.2.1)
          (hall q'.2.2.2) (hall (quadOf x).1) (hall (quadOf x).2.1) (hall (quadOf x).2.2.1)
          (hall (quadOf x).2.2.2) hq').1
        simpa [eval_inSlot, evalBlock3, quadOf] using h
    exact sub_eq_zero.mp ((mul_eq_zero.mp hP).resolve_left
      (mul_ne_zero (by simpa using hlam) (mt (inSlot_eq_zero_iff 0 _).mp h22)))
  have h11_eq : inSlot 0 (A 1 1) = inSlot 1 (A 1 1) := by
    have hP : C mu * inSlot 2 (A 1 1) * (inSlot 0 (A 1 1) - inSlot 1 (A 1 1)) = 0 :=
      poly_eq_zero_of_output_implies hout _ fun x q' hq' ↦ by
        have h := (row2_const_ratio_entries (hall q'.1) (hall q'.2.1) (hall q'.2.2.1)
          (hall q'.2.2.2) (hall (quadOf x).1) (hall (quadOf x).2.1) (hall (quadOf x).2.2.1)
          (hall (quadOf x).2.2.2) hq').2.1
        simpa [eval_inSlot, evalBlock3, quadOf] using h
    exact sub_eq_zero.mp ((mul_eq_zero.mp hP).resolve_left
      (mul_ne_zero (by simpa using hmu) (mt (inSlot_eq_zero_iff 2 _).mp h11)))
  have h22_eq : inSlot 0 (A 2 2) = inSlot 1 (A 2 2) := by
    have hP : C (lam * mu) * inSlot 2 (A 1 1) * (inSlot 0 (A 2 2) - inSlot 1 (A 2 2)) = 0 :=
      poly_eq_zero_of_output_implies hout _ fun x q' hq' ↦ by
        have h := (row2_const_ratio_entries (hall q'.1) (hall q'.2.1) (hall q'.2.2.1)
          (hall q'.2.2.2) (hall (quadOf x).1) (hall (quadOf x).2.1) (hall (quadOf x).2.2.1)
          (hall (quadOf x).2.2.2) hq').2.2
        simpa [eval_inSlot, evalBlock3, quadOf, mul_assoc] using h
    exact sub_eq_zero.mp ((mul_eq_zero.mp hP).resolve_left
      (mul_ne_zero (by simpa using mul_ne_zero hlam hmu) (mt (inSlot_eq_zero_iff 2 _).mp h11)))
  obtain ⟨c00, hc00⟩ := isConst_of_inSlot_eq_inSlot (by decide : (2 : Fin 4) ≠ 3) h00_eq
  obtain ⟨c11, hc11⟩ := isConst_of_inSlot_eq_inSlot (by decide : (0 : Fin 4) ≠ 1) h11_eq
  obtain ⟨c22, hc22⟩ := isConst_of_inSlot_eq_inSlot (by decide : (0 : Fin 4) ≠ 1) h22_eq
  left
  rw [isConstPoly_iff]
  intro i j
  fin_cases i <;> fin_cases j
  · exact ⟨c00, hc00⟩
  · exact ⟨0, by simpa using hr.1⟩
  · exact ⟨0, by simpa using hr.2.1⟩
  · exact ⟨mu * c11, by simp [h10_eq, hc11]⟩
  · exact ⟨c11, hc11⟩
  · exact ⟨lam * c22, by simp [h12_eq, hc22]⟩
  · exact ⟨0, by simpa using hr.2.2.1⟩
  · exact ⟨0, by simpa using hr.2.2.2⟩
  · exact ⟨c22, hc22⟩

/-- **Complete collapse of `col2`** (immediate corollary of `row2_collapses` via transpose). -/
theorem col2_collapses [Infinite K]
    (A : Matrix (Fin 3) (Fin 3) (MvPolynomial (Fin n) K))
    (hdet : A.det ≠ 0) (hc : IsCol2 A)
    (hin : Generically fun x : Fin 4 × Fin n → K ↦
      ∃ q : Quadruple (Fin n → K), LocalEquation4 (evalBlock3 A) q (quadOf x)) :
    IsConstPoly A ∨ IsShapeAPoly A ∨ IsShapeA'Poly A := by
  have h := row2_collapses Aᵀ (by rwa [Matrix.det_transpose])
    ⟨hc.2.1, hc.2.2.2, hc.1, hc.2.2.1⟩ (generically_has_output_transpose_of_input hin)
  rcases h with hconst | hA | hA'
  · exact Or.inl (isConstPoly_transpose hconst)
  · exact Or.inr (Or.inl ⟨hA.2.2.1, hA.2.2.2, hA.1, hA.2.1⟩)
  · exact Or.inr (Or.inr ⟨hA'.2.2.1, hA'.2.2.2, hA'.1, hA'.2.1⟩)

end Row2Col2Collapse

/-! ### Grand two-sided zero-pattern classification theorem -/

section GrandClassification

variable {K : Type*} [Field K] {n : ℕ}

/-- **Grand two-sided zero-pattern classification at `N = 4`:**
over ANY infinite field `K` and in ANY dimension `n`, every invertible polynomial family
`A : Matrix (Fin 3) (Fin 3) (MvPolynomial (Fin n) K)` (`A.det ≠ 0`) for which generic inputs admit
at least one output AND generic outputs admit at least one input is either:
1. a **constant matrix** (`IsConstPoly A`),
2. **`ShapeA`** (`[[a, b, 0], [c, d, 0], [0, 0, e]]`), or
3. **`ShapeA'`** (`[[a, 0, 0], [0, b, c], [0, d, e]]`).

No assumption on `A 2 0 = 0`, `A 0 2 = 0`, characteristic zero, linearity, or uniqueness is needed. -/
theorem classify_two_sided_zero_pattern [Infinite K]
    (A : Matrix (Fin 3) (Fin 3) (MvPolynomial (Fin n) K))
    (hdet : A.det ≠ 0)
    (hout : Generically fun x : Fin 4 × Fin n → K ↦
      ∃ q' : Quadruple (Fin n → K), LocalEquation4 (evalBlock3 A) (quadOf x) q')
    (hin : Generically fun x : Fin 4 × Fin n → K ↦
      ∃ q : Quadruple (Fin n → K), LocalEquation4 (evalBlock3 A) q (quadOf x)) :
    IsConstPoly A ∨ IsShapeAPoly A ∨ IsShapeA'Poly A := by
  rcases classify_one_sided_output A hdet hout with hconst | ⟨h20, h10 | h21⟩
  · exact Or.inl hconst
  · rcases classify_one_sided_input A hdet hin with hconst | ⟨h02, h01 | h12⟩
    · exact Or.inl hconst
    · exact Or.inr (Or.inr ⟨h01, h02, h10, h20⟩)
    · exact col2_collapses A hdet ⟨h02, h10, h12, h20⟩ hin
  · rcases classify_one_sided_input A hdet hin with hconst | ⟨h02, h01 | h12⟩
    · exact Or.inl hconst
    · exact row2_collapses A hdet ⟨h01, h02, h20, h21⟩ hout
    · exact Or.inr (Or.inl ⟨h02, h12, h20, h21⟩)

end GrandClassification

end IntegrableSystems.Simplex.SGaugeN4.ZeroPatternClassification
