module

public import IntegrableSystems.Simplex.GaugeFourSimplex.Claim
public import IntegrableSystems.Simplex.GaugeFourSimplex.Obstruction
public import IntegrableSystems.Simplex.TrackT.LaxEmbeddingBridge

/-!
# Structural obstructions for coupled birational `3 × 3` families at `N = 4`

This file proves the algebraic obstructions governing invertible polynomial `3 × 3` families
`A : 𝔸ⁿ → GL₃(K)` for the local tetrahedron equation `LocalEquation4` (`emb123, emb145, emb246,
emb356`, `GaugeFourSimplex.Claim`):

1. **Corner-entry vanishing (`rhs50_eq_zero_of_generically_has_output`,
   `lhs05_eq_zero_of_generically_has_input`):** extending `GaugeFourSimplex/Obstruction.lean`,
   over every field of characteristic zero, if generic inputs admit at least one output (resp.
   generic outputs admit at least one input), then the polynomial `(6, 1)` entry of the input
   product (resp. `(1, 6)` entry of the output product) vanishes identically in `4n` variables.
2. **Classification on `{A₂₀ = 0}` and `{A₀₂ = 0}` (`classify_rhs50_zero_of_a20_zero`,
   `classify_lhs05_zero_of_a02_zero`):** when `A 2 0 = 0`, generic existence of outputs forces one
   of `A 2 2 = 0`, `A 0 0 = 0`, `A 1 0 = 0`, or `A 2 1 = 0`; symmetrically, when `A 0 2 = 0`,
   generic existence of inputs forces one of `A 2 2 = 0`, `A 0 0 = 0`, `A 0 1 = 0`, or `A 1 2 = 0`.
3. **Collapse of the non-block-diagonal zero-pattern `row2` (`row2_syzygy`,
   `row2_collapses_of_generically_has_output`):** in the invertible zero-pattern
   `[[a, 0, 0], [b, c, d], [0, 0, e]]`, every output product satisfies the syzygy
   `M₃₂ M₄₄ = M₃₄ M₄₂`. Evaluated on the input product, this forces `b = 0` (`ShapeA'`), `d = 0`
   (`ShapeA`), or `b / c` and `d / e` both constant (in which case the remaining entries force
   `A` itself to be constant!).
4. **Decoupling of `ShapeA` (`shapeA_implies_localEquation3`, `shapeA_decouples_first_three`) and
   `ShapeA'` (`shapeA'_decouples_last_three`):** for any `ShapeA` family `A = [[B, 0], [0, e]]`,
   `LocalEquation4 A (x, y, z, t) (u, v, w, r)` implies the `3 × 3` local Yang–Baxter equation
   `LocalEquation B (x, y, z) (u, v, w)`. Hence whenever `B` has a unique local output `R₃(x, y, z)`
   at `(x, y, z)` (in particular for every birational `2 × 2` family `B`), every output
   `(u, v, w, r)` of `LocalEquation4 A (x, y, z, t)` has `(u, v, w) = R₃(x, y, z)`, completely
   independent of the fourth input `t`.
5. **Non-inert birational `ShapeA` family (`nonInert_local_iff`, `nonInert_inverse_local_iff`,
   `nonInert_fourth_output_depends_on_first_two`):** contrary to any assumption that invertible
   birational `ShapeA` families must leave the 4th label inert, the affine-linear family
   `A(a, c) = [[a, 0, 0], [c, a + 1, 0], [0, 0, a + 2]]` on `𝔸²` is birational (`det ≠ 0`,
   unique output and unique input on explicit open sets) and its 4th output
   `r = (t.1, t.2 * (x.1 + 2) / (y.1 + 2))` genuinely depends on `x` and `y` — while satisfying
   the functional 4-simplex equation (`nonInert_fourSimplex`).
-/

@[expose] public section

namespace IntegrableSystems.Simplex.SGaugeN4.Obstruction

open Matrix MvPolynomial
open IntegrableSystems.Simplex.TrackT.LocalTetrahedron3x3 (emb123 emb145 emb246 emb356)
open IntegrableSystems.Simplex.TrackT.LaxEmbeddingBridge (LocalEquation)
open IntegrableSystems.Simplex.GroupTetrahedronMaps (emb12 emb13 emb23)
open IntegrableSystems.Simplex.GaugeFourSimplex (LocalEquation4 evalBlock3 quadOf output_entry_zero
  input_entry input_entry_zero output_entry)
open IntegrableSystems.Simplex.TGL2Algebraic (Generically)

/-! ### Corner-entry polynomial obstructions -/

section CornerObstruction

variable {K : Type*} [Field K] {n : ℕ}

/-- Embed a polynomial in `n` variables into slot `k : Fin 4` of `4n` variables. -/
noncomputable def inSlot (k : Fin 4) (p : MvPolynomial (Fin n) K) :
    MvPolynomial (Fin 4 × Fin n) K :=
  rename (fun i : Fin n ↦ (k, i)) p

theorem eval_inSlot (k : Fin 4) (p : MvPolynomial (Fin n) K) (x : Fin 4 × Fin n → K) :
    eval x (inSlot k p) = eval (fun i ↦ x (k, i)) p := by
  simp [inSlot, eval_rename, Function.comp_def]

theorem inSlot_eq_zero_iff (k : Fin 4) (p : MvPolynomial (Fin n) K) :
    inSlot k p = 0 ↔ p = 0 := by
  constructor
  · intro h
    have hinj : Function.Injective (fun i : Fin n ↦ (k, i)) := fun _ _ h' ↦ (Prod.mk.inj h').2
    exact rename_injective _ hinj (by rw [inSlot] at h; rw [h, map_zero])
  · rintro rfl; simp [inSlot]

/-- The `(6, 1)` entry of the input product `emb356(t) emb246(z) emb145(y) emb123(x)` as a
polynomial in `4n` variables. -/
noncomputable def rhs50Poly (A : Matrix (Fin 3) (Fin 3) (MvPolynomial (Fin n) K)) :
    MvPolynomial (Fin 4 × Fin n) K :=
  inSlot 3 (A 2 0) * inSlot 0 (A 2 0) +
  inSlot 3 (A 2 1) * inSlot 0 (A 0 0) * inSlot 1 (A 2 0) +
  inSlot 3 (A 2 2) * (inSlot 0 (A 0 0) * inSlot 1 (A 1 0) * inSlot 2 (A 2 1) +
    inSlot 0 (A 1 0) * inSlot 2 (A 2 0))

/-- The `(1, 6)` entry of the output product `emb123(u) emb145(v) emb246(w) emb356(r)` as a
polynomial in `4n` variables. -/
noncomputable def lhs05Poly (A : Matrix (Fin 3) (Fin 3) (MvPolynomial (Fin n) K)) :
    MvPolynomial (Fin 4 × Fin n) K :=
  inSlot 0 (A 0 2) * inSlot 3 (A 0 2) +
  inSlot 0 (A 0 0) * inSlot 1 (A 0 2) * inSlot 3 (A 1 2) +
  inSlot 3 (A 2 2) * (inSlot 0 (A 0 0) * inSlot 1 (A 0 1) * inSlot 2 (A 1 2) +
    inSlot 0 (A 0 1) * inSlot 2 (A 0 2))

theorem eval_rhs50Poly (A : Matrix (Fin 3) (Fin 3) (MvPolynomial (Fin n) K))
    (x : Fin 4 × Fin n → K) :
    eval x (rhs50Poly A) =
      (emb356 (evalBlock3 A (quadOf x).2.2.2) * emb246 (evalBlock3 A (quadOf x).2.2.1) *
        emb145 (evalBlock3 A (quadOf x).2.1) * emb123 (evalBlock3 A (quadOf x).1)) 5 0 := by
  rw [input_entry]
  simp [rhs50Poly, eval_inSlot, evalBlock3, quadOf]

theorem eval_lhs05Poly (A : Matrix (Fin 3) (Fin 3) (MvPolynomial (Fin n) K))
    (x : Fin 4 × Fin n → K) :
    eval x (lhs05Poly A) =
      (emb123 (evalBlock3 A (quadOf x).1) * emb145 (evalBlock3 A (quadOf x).2.1) *
        emb246 (evalBlock3 A (quadOf x).2.2.1) * emb356 (evalBlock3 A (quadOf x).2.2.2)) 0 5 := by
  rw [output_entry]
  simp [lhs05Poly, eval_inSlot, evalBlock3, quadOf]

/-- If a polynomial vanishes on a nonempty principal open set over an infinite field, it is zero. -/
theorem eq_zero_of_generically_eval_eq_zero [Infinite K] {σ : Type*}
    {P : MvPolynomial σ K} (h : Generically fun x : σ → K ↦ eval x P = 0) : P = 0 := by
  obtain ⟨D, hD, H⟩ := h
  have hPD : P * D = 0 := MvPolynomial.funext fun x ↦ by
    rw [map_mul, map_zero]
    by_cases hx : eval x D = 0
    · rw [hx, mul_zero]
    · rw [H x hx, zero_mul]
  exact (mul_eq_zero.mp hPD).resolve_right hD

/-- **Generic solvability forces `rhs50Poly A = 0`.** -/
theorem rhs50_eq_zero_of_generically_has_output [Infinite K]
    (A : Matrix (Fin 3) (Fin 3) (MvPolynomial (Fin n) K))
    (h : Generically fun x : Fin 4 × Fin n → K ↦
      ∃ q' : Quadruple (Fin n → K), LocalEquation4 (evalBlock3 A) (quadOf x) q') :
    rhs50Poly A = 0 := by
  refine eq_zero_of_generically_eval_eq_zero (h.mono fun x hx ↦ ?_)
  obtain ⟨q', hq'⟩ := hx
  rw [eval_rhs50Poly]
  have h50 := congrFun (congrFun hq' 5) 0
  rw [output_entry_zero] at h50
  exact h50.symm

/-- **Generic reverse solvability forces `lhs05Poly A = 0`.** -/
theorem lhs05_eq_zero_of_generically_has_input [Infinite K]
    (A : Matrix (Fin 3) (Fin 3) (MvPolynomial (Fin n) K))
    (h : Generically fun x : Fin 4 × Fin n → K ↦
      ∃ q : Quadruple (Fin n → K), LocalEquation4 (evalBlock3 A) q (quadOf x)) :
    lhs05Poly A = 0 := by
  refine eq_zero_of_generically_eval_eq_zero (h.mono fun x hx ↦ ?_)
  obtain ⟨q, hq⟩ := hx
  rw [eval_lhs05Poly]
  have h05 := congrFun (congrFun hq 0) 5
  rw [input_entry_zero] at h05
  exact h05

/-- On `{A 2 0 = 0}`, `rhs50Poly A = 0` forces one of `A 2 2, A 0 0, A 1 0, A 2 1` to vanish. -/
theorem classify_rhs50_zero_of_a20_zero
    (A : Matrix (Fin 3) (Fin 3) (MvPolynomial (Fin n) K))
    (h20 : A 2 0 = 0) (h50 : rhs50Poly A = 0) :
    A 2 2 = 0 ∨ A 0 0 = 0 ∨ A 1 0 = 0 ∨ A 2 1 = 0 := by
  simp only [rhs50Poly, h20, inSlot, map_zero, mul_zero, add_zero, zero_add] at h50
  rcases mul_eq_zero.mp h50 with h22 | hrest
  · exact Or.inl ((inSlot_eq_zero_iff 3 _).mp h22)
  · rcases mul_eq_zero.mp hrest with h01 | h21
    · rcases mul_eq_zero.mp h01 with h00 | h10
      · exact Or.inr (Or.inl ((inSlot_eq_zero_iff 0 _).mp h00))
      · exact Or.inr (Or.inr (Or.inl ((inSlot_eq_zero_iff 1 _).mp h10)))
    · exact Or.inr (Or.inr (Or.inr ((inSlot_eq_zero_iff 2 _).mp h21)))

/-- On `{A 0 2 = 0}`, `lhs05Poly A = 0` forces one of `A 2 2, A 0 0, A 0 1, A 1 2` to vanish. -/
theorem classify_lhs05_zero_of_a02_zero
    (A : Matrix (Fin 3) (Fin 3) (MvPolynomial (Fin n) K))
    (h02 : A 0 2 = 0) (h05 : lhs05Poly A = 0) :
    A 2 2 = 0 ∨ A 0 0 = 0 ∨ A 0 1 = 0 ∨ A 1 2 = 0 := by
  simp only [lhs05Poly, h02, inSlot, map_zero, mul_zero, zero_mul, add_zero, zero_add] at h05
  rcases mul_eq_zero.mp h05 with h22 | hrest
  · exact Or.inl ((inSlot_eq_zero_iff 3 _).mp h22)
  · rcases mul_eq_zero.mp hrest with h01 | h12
    · rcases mul_eq_zero.mp h01 with h00 | h01'
      · exact Or.inr (Or.inl ((inSlot_eq_zero_iff 0 _).mp h00))
      · exact Or.inr (Or.inr (Or.inl ((inSlot_eq_zero_iff 1 _).mp h01')))
    · exact Or.inr (Or.inr (Or.inr ((inSlot_eq_zero_iff 2 _).mp h12)))

end CornerObstruction

/-! ### Syzygy collapse of the `row2` zero-pattern `[[a, 0, 0], [b, c, d], [0, 0, e]]` -/

section Row2Collapse

variable {K : Type*} [Field K]

/-- In `row2` (`A 0 1 = A 0 2 = A 2 0 = A 2 1 = 0`), every output product satisfies the syzygy
`M 3 2 * M 4 4 = M 3 4 * M 4 2`. -/
theorem row2_output_syzygy {U V W R : Matrix (Fin 3) (Fin 3) K}
    (hU : U 0 1 = 0 ∧ U 0 2 = 0 ∧ U 2 0 = 0 ∧ U 2 1 = 0)
    (hV : V 0 1 = 0 ∧ V 0 2 = 0 ∧ V 2 0 = 0 ∧ V 2 1 = 0)
    (hW : W 0 1 = 0 ∧ W 0 2 = 0 ∧ W 2 0 = 0 ∧ W 2 1 = 0)
    (hR : R 0 1 = 0 ∧ R 0 2 = 0 ∧ R 2 0 = 0 ∧ R 2 1 = 0) :
    let M := emb123 U * emb145 V * emb246 W * emb356 R
    M 3 2 * M 4 4 = M 3 4 * M 4 2 := by
  intro M
  have h32 : M 3 2 = R 1 0 * V 1 2 := by
    simp [M, emb123, emb145, emb246, emb356,
      hU.1, hU.2.1, hU.2.2.1, hU.2.2.2, hV.1, hV.2.1, hV.2.2.1, hV.2.2.2,
      hW.1, hW.2.1, hW.2.2.1, hW.2.2.2, hR.1, hR.2.1, hR.2.2.1, hR.2.2.2]
    ring
  have h44 : M 4 4 = R 1 1 * V 2 2 := by
    simp [M, emb123, emb145, emb246, emb356,
      hU.1, hU.2.1, hU.2.2.1, hU.2.2.2, hV.1, hV.2.1, hV.2.2.1, hV.2.2.2,
      hW.1, hW.2.1, hW.2.2.1, hW.2.2.2, hR.1, hR.2.1, hR.2.2.1, hR.2.2.2]
    ring
  have h34 : M 3 4 = R 1 1 * V 1 2 := by
    simp [M, emb123, emb145, emb246, emb356,
      hU.1, hU.2.1, hU.2.2.1, hU.2.2.2, hV.1, hV.2.1, hV.2.2.1, hV.2.2.2,
      hW.1, hW.2.1, hW.2.2.1, hW.2.2.2, hR.1, hR.2.1, hR.2.2.1, hR.2.2.2]
    ring
  have h42 : M 4 2 = R 1 0 * V 2 2 := by
    simp [M, emb123, emb145, emb246, emb356,
      hU.1, hU.2.1, hU.2.2.1, hU.2.2.2, hV.1, hV.2.1, hV.2.2.1, hV.2.2.2,
      hW.1, hW.2.1, hW.2.2.1, hW.2.2.2, hR.1, hR.2.1, hR.2.2.1, hR.2.2.2]
    ring
  rw [h32, h44, h34, h42]
  ring

/-- In `row2`, the input product evaluates `M 3 2 * M 4 4 - M 3 4 * M 4 2` to
`X₁₂ Z₁₀ T₁₁ Y₂₂ - Y₁₂ Z₁₁ T₁₀ X₂₂`. -/
theorem row2_input_syzygy_val {X Y Z T : Matrix (Fin 3) (Fin 3) K}
    (hX : X 0 1 = 0 ∧ X 0 2 = 0 ∧ X 2 0 = 0 ∧ X 2 1 = 0)
    (hY : Y 0 1 = 0 ∧ Y 0 2 = 0 ∧ Y 2 0 = 0 ∧ Y 2 1 = 0)
    (hZ : Z 0 1 = 0 ∧ Z 0 2 = 0 ∧ Z 2 0 = 0 ∧ Z 2 1 = 0)
    (hT : T 0 1 = 0 ∧ T 0 2 = 0 ∧ T 2 0 = 0 ∧ T 2 1 = 0) :
    let M := emb356 T * emb246 Z * emb145 Y * emb123 X
    M 3 2 * M 4 4 - M 3 4 * M 4 2 =
      X 1 2 * Z 1 0 * T 1 1 * Y 2 2 - Y 1 2 * Z 1 1 * T 1 0 * X 2 2 := by
  intro M
  have h32 : M 3 2 = X 1 2 * Z 1 0 := by
    simp [M, emb123, emb145, emb246, emb356,
      hX.1, hX.2.1, hX.2.2.1, hX.2.2.2, hY.1, hY.2.1, hY.2.2.1, hY.2.2.2,
      hZ.1, hZ.2.1, hZ.2.2.1, hZ.2.2.2, hT.1, hT.2.1, hT.2.2.1, hT.2.2.2]
    ring
  have h44 : M 4 4 = T 1 1 * Y 2 2 := by
    simp [M, emb123, emb145, emb246, emb356,
      hX.1, hX.2.1, hX.2.2.1, hX.2.2.2, hY.1, hY.2.1, hY.2.2.1, hY.2.2.2,
      hZ.1, hZ.2.1, hZ.2.2.1, hZ.2.2.2, hT.1, hT.2.1, hT.2.2.1, hT.2.2.2]
  have h34 : M 3 4 = Y 1 2 * Z 1 1 := by
    simp [M, emb123, emb145, emb246, emb356,
      hX.1, hX.2.1, hX.2.2.1, hX.2.2.2, hY.1, hY.2.1, hY.2.2.1, hY.2.2.2,
      hZ.1, hZ.2.1, hZ.2.2.1, hZ.2.2.2, hT.1, hT.2.1, hT.2.2.1, hT.2.2.2]
    ring
  have h42 : M 4 2 = T 1 0 * X 2 2 := by
    simp [M, emb123, emb145, emb246, emb356,
      hX.1, hX.2.1, hX.2.2.1, hX.2.2.2, hY.1, hY.2.1, hY.2.2.1, hY.2.2.2,
      hZ.1, hZ.2.1, hZ.2.2.1, hZ.2.2.2, hT.1, hT.2.1, hT.2.2.1, hT.2.2.2]
  rw [h32, h44, h34, h42]
  ring

/-- **Syzygy obstruction for `row2`:** a family in `row2` has no local output at any input
`(x, y, z, t)` where `X₁₂ Z₁₀ T₁₁ Y₂₂ ≠ Y₁₂ Z₁₁ T₁₀ X₂₂`. -/
theorem row2_no_output {X : Type*} (L : X → Matrix (Fin 3) (Fin 3) K)
    (hrow2 : ∀ p, L p 0 1 = 0 ∧ L p 0 2 = 0 ∧ L p 2 0 = 0 ∧ L p 2 1 = 0)
    (x y z t : X)
    (hne : L x 1 2 * L z 1 0 * L t 1 1 * L y 2 2 ≠
      L y 1 2 * L z 1 1 * L t 1 0 * L x 2 2)
    (q' : Quadruple X) : ¬ LocalEquation4 L (x, y, z, t) q' := by
  intro h
  have hL := row2_output_syzygy (hrow2 q'.1) (hrow2 q'.2.1) (hrow2 q'.2.2.1) (hrow2 q'.2.2.2)
  have hR := row2_input_syzygy_val (hrow2 x) (hrow2 y) (hrow2 z) (hrow2 t)
  simp only [LocalEquation4, TrackT.LocalTetrahedron3x3.LocalEquation] at h
  rw [h] at hL
  exact hne (sub_eq_zero.mp (hR.symm.trans (sub_eq_zero.mpr hL)))

end Row2Collapse

/-! ### Exact decoupling of `ShapeA` and `ShapeA'` -/

section ShapeADecoupling

variable {K X : Type*} [Field K]

/-- The upper-left `2 × 2` block of a `3 × 3` matrix. -/
def topLeft (M : Matrix (Fin 3) (Fin 3) K) : Matrix (Fin 2) (Fin 2) K :=
  !![M 0 0, M 0 1; M 1 0, M 1 1]

/-- The lower-right `2 × 2` block of a `3 × 3` matrix. -/
def botRight (M : Matrix (Fin 3) (Fin 3) K) : Matrix (Fin 2) (Fin 2) K :=
  !![M 1 1, M 1 2; M 2 1, M 2 2]

/-- A `3 × 3` matrix lies in `ShapeA` (`[[a, b, 0], [c, d, 0], [0, 0, e]]`). -/
def IsShapeA (M : Matrix (Fin 3) (Fin 3) K) : Prop :=
  M 0 2 = 0 ∧ M 1 2 = 0 ∧ M 2 0 = 0 ∧ M 2 1 = 0

/-- A `3 × 3` matrix lies in `ShapeA'` (`[[a, 0, 0], [0, b, c], [0, d, e]]`). -/
def IsShapeA' (M : Matrix (Fin 3) (Fin 3) K) : Prop :=
  M 0 1 = 0 ∧ M 0 2 = 0 ∧ M 1 0 = 0 ∧ M 2 0 = 0

/-- A `6 × 6` matrix is block-diagonal with respect to a boolean partition `p : Fin 6 → Bool`. -/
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
    Finset.sum_image (fun x _ y _ h ↦ hinj h)]
  intro k _ hk
  have hp : p (idx i) ≠ p k := by
    have hi : p (idx i) = true := (hiff _).mpr (Finset.mem_image_of_mem idx (Finset.mem_univ i))
    intro heq
    exact hk ((hiff k).mp (heq.symm.trans hi))
  rw [hM (idx i) k hp, zero_mul]

private def idx013 : Fin 3 → Fin 6 := ![0, 1, 3]
private def p013 : Fin 6 → Bool := ![true, true, false, true, false, false]

private theorem idx013_inj : Function.Injective idx013 := by
  intro a b h; fin_cases a <;> fin_cases b <;> simp_all [idx013]

private theorem p013_iff (k : Fin 6) : p013 k = true ↔ k ∈ Finset.univ.image idx013 := by
  simp only [Finset.mem_image, Finset.mem_univ, true_and]
  revert k; decide

private theorem blockDiag_p013_emb123 {M : Matrix (Fin 3) (Fin 3) K} (h : IsShapeA M) :
    BlockDiag p013 (emb123 M) := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp_all [p013, emb123, h.1, h.2.1, h.2.2.1, h.2.2.2]

private theorem blockDiag_p013_emb145 {M : Matrix (Fin 3) (Fin 3) K} (h : IsShapeA M) :
    BlockDiag p013 (emb145 M) := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp_all [p013, emb145, h.1, h.2.1, h.2.2.1, h.2.2.2]

private theorem blockDiag_p013_emb246 {M : Matrix (Fin 3) (Fin 3) K} (h : IsShapeA M) :
    BlockDiag p013 (emb246 M) := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp_all [p013, emb246, h.1, h.2.1, h.2.2.1, h.2.2.2]

private theorem blockDiag_p013_emb356 (M : Matrix (Fin 3) (Fin 3) K) :
    BlockDiag p013 (emb356 M) := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp_all [p013, emb356]

private theorem submatrix_idx013_emb123 (M : Matrix (Fin 3) (Fin 3) K) :
    (emb123 M).submatrix idx013 idx013 = emb12 (topLeft M) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [idx013, emb123, emb12, topLeft]

private theorem submatrix_idx013_emb145 (M : Matrix (Fin 3) (Fin 3) K) :
    (emb145 M).submatrix idx013 idx013 = emb13 (topLeft M) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [idx013, emb145, emb13, topLeft]

private theorem submatrix_idx013_emb246 (M : Matrix (Fin 3) (Fin 3) K) :
    (emb246 M).submatrix idx013 idx013 = emb23 (topLeft M) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [idx013, emb246, emb23, topLeft]

private theorem submatrix_idx013_emb356 (M : Matrix (Fin 3) (Fin 3) K) :
    (emb356 M).submatrix idx013 idx013 = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [idx013, emb356]

/-- In `ShapeA`, the local tetrahedron equation implies the `3 × 3` local Yang–Baxter equation on
the upper-left `2 × 2` blocks of slots `(1, 2, 3)`, completely independent of `t` and `r`. -/
theorem shapeA_implies_localEquation3 (L : X → Matrix (Fin 3) (Fin 3) K)
    (hA : ∀ p, IsShapeA (L p)) {q q' : Quadruple X} (h : LocalEquation4 L q q') :
    LocalEquation (fun p ↦ topLeft (L p)) (q.1, q.2.1, q.2.2.1) (q'.1, q'.2.1, q'.2.2.1) := by
  have hsub := congrArg (fun M : Matrix (Fin 6) (Fin 6) K ↦ M.submatrix idx013 idx013) h
  have bU := blockDiag_p013_emb123 (hA q'.1)
  have bV := blockDiag_p013_emb145 (hA q'.2.1)
  have bW := blockDiag_p013_emb246 (hA q'.2.2.1)
  have bT := blockDiag_p013_emb356 (L q.2.2.2)
  have bZ := blockDiag_p013_emb246 (hA q.2.2.1)
  have bY := blockDiag_p013_emb145 (hA q.2.1)
  rw [submatrix_mul_of_blockDiag idx013_inj p013_iff (blockDiag_mul (blockDiag_mul bU bV) bW),
    submatrix_mul_of_blockDiag idx013_inj p013_iff (blockDiag_mul bU bV),
    submatrix_mul_of_blockDiag idx013_inj p013_iff bU,
    submatrix_mul_of_blockDiag idx013_inj p013_iff (blockDiag_mul (blockDiag_mul bT bZ) bY),
    submatrix_mul_of_blockDiag idx013_inj p013_iff (blockDiag_mul bT bZ),
    submatrix_mul_of_blockDiag idx013_inj p013_iff bT,
    submatrix_idx013_emb123, submatrix_idx013_emb145, submatrix_idx013_emb246,
    submatrix_idx013_emb356, submatrix_idx013_emb356, submatrix_idx013_emb246,
    submatrix_idx013_emb145, submatrix_idx013_emb123, mul_one, one_mul] at hsub
  exact hsub

/-- **Decoupling of `ShapeA`:** if the upper-left `2 × 2` family `topLeft ∘ L` has a unique local
output `R₃(x, y, z)` at `(x, y, z)`, then for every `t`, any output `(u, v, w, r)` of
`LocalEquation4 L (x, y, z, t)` has `(u, v, w) = R₃(x, y, z)`, completely independent of `t`. -/
theorem shapeA_decouples_first_three (L : X → Matrix (Fin 3) (Fin 3) K)
    (hA : ∀ p, IsShapeA (L p)) {x y z : X} {R₃ : Triple X}
    (huniq : ∀ uvw, LocalEquation (fun p ↦ topLeft (L p)) (x, y, z) uvw → uvw = R₃)
    (t : X) {q' : Quadruple X} (h : LocalEquation4 L (x, y, z, t) q') :
    (q'.1, q'.2.1, q'.2.2.1) = R₃ := by
  have h3 := shapeA_implies_localEquation3 L hA h
  exact huniq _ h3

private def idx345 : Fin 3 → Fin 6 := ![3, 4, 5]
private def p345 : Fin 6 → Bool := ![false, false, false, true, true, true]

private theorem idx345_inj : Function.Injective idx345 := by
  intro a b h; fin_cases a <;> fin_cases b <;> simp_all [idx345]

private theorem p345_iff (k : Fin 6) : p345 k = true ↔ k ∈ Finset.univ.image idx345 := by
  simp only [Finset.mem_image, Finset.mem_univ, true_and]
  revert k; decide

private theorem blockDiag_p345_emb123 (M : Matrix (Fin 3) (Fin 3) K) :
    BlockDiag p345 (emb123 M) := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp_all [p345, emb123]

private theorem blockDiag_p345_emb145 {M : Matrix (Fin 3) (Fin 3) K} (h : IsShapeA' M) :
    BlockDiag p345 (emb145 M) := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp_all [p345, emb145, h.1, h.2.1, h.2.2.1, h.2.2.2]

private theorem blockDiag_p345_emb246 {M : Matrix (Fin 3) (Fin 3) K} (h : IsShapeA' M) :
    BlockDiag p345 (emb246 M) := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp_all [p345, emb246, h.1, h.2.1, h.2.2.1, h.2.2.2]

private theorem blockDiag_p345_emb356 {M : Matrix (Fin 3) (Fin 3) K} (h : IsShapeA' M) :
    BlockDiag p345 (emb356 M) := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp_all [p345, emb356, h.1, h.2.1, h.2.2.1, h.2.2.2]

private theorem submatrix_idx345_emb123 (M : Matrix (Fin 3) (Fin 3) K) :
    (emb123 M).submatrix idx345 idx345 = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [idx345, emb123]

private theorem submatrix_idx345_emb145 (M : Matrix (Fin 3) (Fin 3) K) :
    (emb145 M).submatrix idx345 idx345 = emb12 (botRight M) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [idx345, emb145, emb12, botRight]

private theorem submatrix_idx345_emb246 (M : Matrix (Fin 3) (Fin 3) K) :
    (emb246 M).submatrix idx345 idx345 = emb13 (botRight M) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [idx345, emb246, emb13, botRight]

private theorem submatrix_idx345_emb356 (M : Matrix (Fin 3) (Fin 3) K) :
    (emb356 M).submatrix idx345 idx345 = emb23 (botRight M) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [idx345, emb356, emb23, botRight]

/-- Mirror for `ShapeA'`: the local tetrahedron equation implies the `3 × 3` local Yang–Baxter
equation on the lower-right `2 × 2` blocks of slots `(2, 3, 4)`, independent of `x` and `u`. -/
theorem shapeA'_implies_localEquation3 (L : X → Matrix (Fin 3) (Fin 3) K)
    (hA : ∀ p, IsShapeA' (L p)) {q q' : Quadruple X} (h : LocalEquation4 L q q') :
    LocalEquation (fun p ↦ botRight (L p)) (q.2.1, q.2.2.1, q.2.2.2)
      (q'.2.1, q'.2.2.1, q'.2.2.2) := by
  have hsub := congrArg (fun M : Matrix (Fin 6) (Fin 6) K ↦ M.submatrix idx345 idx345) h
  have bU := blockDiag_p345_emb123 (L q'.1)
  have bV := blockDiag_p345_emb145 (hA q'.2.1)
  have bW := blockDiag_p345_emb246 (hA q'.2.2.1)
  have bT := blockDiag_p345_emb356 (hA q.2.2.2)
  have bZ := blockDiag_p345_emb246 (hA q.2.2.1)
  have bY := blockDiag_p345_emb145 (hA q.2.1)
  rw [submatrix_mul_of_blockDiag idx345_inj p345_iff (blockDiag_mul (blockDiag_mul bU bV) bW),
    submatrix_mul_of_blockDiag idx345_inj p345_iff (blockDiag_mul bU bV),
    submatrix_mul_of_blockDiag idx345_inj p345_iff bU,
    submatrix_mul_of_blockDiag idx345_inj p345_iff (blockDiag_mul (blockDiag_mul bT bZ) bY),
    submatrix_mul_of_blockDiag idx345_inj p345_iff (blockDiag_mul bT bZ),
    submatrix_mul_of_blockDiag idx345_inj p345_iff bT,
    submatrix_idx345_emb123, submatrix_idx345_emb145, submatrix_idx345_emb246,
    submatrix_idx345_emb356, submatrix_idx345_emb356, submatrix_idx345_emb246,
    submatrix_idx345_emb145, submatrix_idx345_emb123, one_mul, mul_one] at hsub
  exact hsub

/-- **Mirror decoupling of `ShapeA'`:** if `botRight ∘ L` has a unique local output `R₃(y, z, t)`
at `(y, z, t)`, then `(v, w, r) = R₃(y, z, t)` is completely independent of `x`. -/
theorem shapeA'_decouples_last_three (L : X → Matrix (Fin 3) (Fin 3) K)
    (hA : ∀ p, IsShapeA' (L p)) {y z t : X} {R₃ : Triple X}
    (huniq : ∀ vwr, LocalEquation (fun p ↦ botRight (L p)) (y, z, t) vwr → vwr = R₃)
    (x : X) {q' : Quadruple X} (h : LocalEquation4 L (x, y, z, t) q') :
    (q'.2.1, q'.2.2.1, q'.2.2.2) = R₃ := by
  have h3 := shapeA'_implies_localEquation3 L hA h
  exact huniq _ h3

end ShapeADecoupling

/-! ### Non-inert birational `ShapeA` family `[[a, 0, 0], [c, a + 1, 0], [0, 0, a + 2]]` -/

section NonInertBirational

variable {K : Type*} [Field K]

/-- The affine-linear `ShapeA` block `[[a, 0, 0], [c, a + 1, 0], [0, 0, a + 2]]`. -/
def nonInertBlock (l : K × K) : Matrix (Fin 3) (Fin 3) K :=
  !![l.1, 0, 0; l.2, l.1 + 1, 0; 0, 0, l.1 + 2]

/-- Its explicit birational local map. Note the 4th output `r = (t.1, t.2 * (x.1 + 2) / (y.1 + 2))`
is **not** inert: it depends nontrivially on both `x` and `y`. -/
def nonInertMap (q : Quadruple (K × K)) : Quadruple (K × K) :=
  let (x, y, z, t) := q
  ((x.1, x.2 * z.1 / y.1),
   (y.1, x.1 * y.2 * (z.1 + 1) + x.2 * z.2),
   (z.1, (x.1 + 1) * z.2 / (y.1 + 1)),
   (t.1, t.2 * (x.1 + 2) / (y.1 + 2)))

/-- Its explicit birational inverse map. -/
def nonInertInvMap (q' : Quadruple (K × K)) : Quadruple (K × K) :=
  let (u, v, w, r) := q'
  ((u.1, u.2 * v.1 / w.1),
   (v.1, (v.2 - (u.2 * v.1 / w.1) * (w.2 * (v.1 + 1) / (u.1 + 1))) / (u.1 * (w.1 + 1))),
   (w.1, w.2 * (v.1 + 1) / (u.1 + 1)),
   (r.1, r.2 * (v.1 + 2) / (u.1 + 2)))

/-- The nondegeneracy discriminant for diagonal uniqueness of `nonInertBlock`. -/
def nonInertDisc (xa ya za ta : K) : K :=
  (ya * za + ya + za) * (xa * ta + 2 * ta + 2) -
    (ya * ta + ya + 2 * ta) * (xa * za + za + 1)

private theorem nonInert_output_product (u v w r : K × K) :
    emb123 (nonInertBlock u) * emb145 (nonInertBlock v) *
        emb246 (nonInertBlock w) * emb356 (nonInertBlock r) =
      !![u.1 * v.1, 0, 0, 0, 0, 0;
        u.2 * v.1, (u.1 + 1) * w.1, 0, 0, 0, 0;
        0, 0, (u.1 + 2) * r.1, 0, 0, 0;
        v.2, (v.1 + 1) * w.2, 0, (v.1 + 1) * (w.1 + 1), 0, 0;
        0, 0, (v.1 + 2) * r.2, 0, (v.1 + 2) * (r.1 + 1), 0;
        0, 0, 0, 0, 0, (w.1 + 2) * (r.1 + 2)] := by
  obtain ⟨ua, uc⟩ := u; obtain ⟨va, vc⟩ := v; obtain ⟨wa, wc⟩ := w; obtain ⟨ra, rc⟩ := r
  have h1 : emb123 (nonInertBlock (ua, uc)) * emb145 (nonInertBlock (va, vc)) =
      !![ua * va, 0, 0, 0, 0, 0;
        uc * va, ua + 1, 0, 0, 0, 0;
        0, 0, ua + 2, 0, 0, 0;
        vc, 0, 0, va + 1, 0, 0;
        0, 0, 0, 0, va + 2, 0;
        0, 0, 0, 0, 0, 1] := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [emb123, emb145, nonInertBlock, Matrix.mul_apply, Fin.sum_univ_succ]
  have h2 : !![ua * va, 0, 0, 0, 0, 0;
        uc * va, ua + 1, 0, 0, 0, 0;
        0, 0, ua + 2, 0, 0, 0;
        vc, 0, 0, va + 1, 0, 0;
        0, 0, 0, 0, va + 2, 0;
        0, 0, 0, 0, 0, (1 : K)] * emb246 (nonInertBlock (wa, wc)) =
      !![ua * va, 0, 0, 0, 0, 0;
        uc * va, (ua + 1) * wa, 0, 0, 0, 0;
        0, 0, ua + 2, 0, 0, 0;
        vc, (va + 1) * wc, 0, (va + 1) * (wa + 1), 0, 0;
        0, 0, 0, 0, va + 2, 0;
        0, 0, 0, 0, 0, wa + 2] := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [emb246, nonInertBlock, Matrix.mul_apply, Fin.sum_univ_succ]
  rw [h1, h2]
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [emb356, nonInertBlock, Matrix.mul_apply, Fin.sum_univ_succ]

private theorem nonInert_input_product (x y z t : K × K) :
    emb356 (nonInertBlock t) * emb246 (nonInertBlock z) *
        emb145 (nonInertBlock y) * emb123 (nonInertBlock x) =
      !![x.1 * y.1, 0, 0, 0, 0, 0;
        x.2 * z.1, (x.1 + 1) * z.1, 0, 0, 0, 0;
        0, 0, (x.1 + 2) * t.1, 0, 0, 0;
        x.1 * y.2 * (z.1 + 1) + x.2 * z.2, (x.1 + 1) * z.2, 0, (y.1 + 1) * (z.1 + 1), 0, 0;
        0, 0, (x.1 + 2) * t.2, 0, (y.1 + 2) * (t.1 + 1), 0;
        0, 0, 0, 0, 0, (z.1 + 2) * (t.1 + 2)] := by
  obtain ⟨xa, xc⟩ := x; obtain ⟨ya, yc⟩ := y; obtain ⟨za, zc⟩ := z; obtain ⟨ta, tc⟩ := t
  have h1 : emb356 (nonInertBlock (ta, tc)) * emb246 (nonInertBlock (za, zc)) =
      !![1, 0, 0, 0, 0, 0;
        0, za, 0, 0, 0, 0;
        0, 0, ta, 0, 0, 0;
        0, zc, 0, za + 1, 0, 0;
        0, 0, tc, 0, ta + 1, 0;
        0, 0, 0, 0, 0, (za + 2) * (ta + 2)] := by
    ext i j; fin_cases i <;> fin_cases j <;>
      (simp [emb356, emb246, nonInertBlock, Matrix.mul_apply, Fin.sum_univ_succ]; try ring)
  have h2 : !![1, 0, 0, 0, 0, 0;
        0, za, 0, 0, 0, 0;
        0, 0, ta, 0, 0, 0;
        0, zc, 0, za + 1, 0, 0;
        0, 0, tc, 0, ta + 1, 0;
        0, 0, 0, 0, 0, (za + 2) * (ta + 2)] * emb145 (nonInertBlock (ya, yc)) =
      !![ya, 0, 0, 0, 0, 0;
        0, za, 0, 0, 0, 0;
        0, 0, ta, 0, 0, 0;
        yc * (za + 1), zc, 0, (ya + 1) * (za + 1), 0, 0;
        0, 0, tc, 0, (ya + 2) * (ta + 1), 0;
        0, 0, 0, 0, 0, (za + 2) * (ta + 2)] := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [emb145, nonInertBlock, Matrix.mul_apply, Fin.sum_univ_succ] <;> ring
  rw [h1, h2]
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [emb123, nonInertBlock, Matrix.mul_apply, Fin.sum_univ_succ] <;> ring

private theorem nonInert_localEquation_iff (q q' : Quadruple (K × K)) :
    LocalEquation4 nonInertBlock q q' ↔
      q'.1.1 * q'.2.1.1 = q.1.1 * q.2.1.1 ∧
      (q'.1.1 + 1) * q'.2.2.1.1 = (q.1.1 + 1) * q.2.2.1.1 ∧
      (q'.1.1 + 2) * q'.2.2.2.1 = (q.1.1 + 2) * q.2.2.2.1 ∧
      (q'.2.1.1 + 1) * (q'.2.2.1.1 + 1) = (q.2.1.1 + 1) * (q.2.2.1.1 + 1) ∧
      (q'.2.1.1 + 2) * (q'.2.2.2.1 + 1) = (q.2.1.1 + 2) * (q.2.2.2.1 + 1) ∧
      (q'.2.2.1.1 + 2) * (q'.2.2.2.1 + 2) = (q.2.2.1.1 + 2) * (q.2.2.2.1 + 2) ∧
      q'.1.2 * q'.2.1.1 = q.1.2 * q.2.2.1.1 ∧
      q'.2.1.2 = q.1.1 * q.2.1.2 * (q.2.2.1.1 + 1) + q.1.2 * q.2.2.1.2 ∧
      (q'.2.1.1 + 1) * q'.2.2.1.2 = (q.1.1 + 1) * q.2.2.1.2 ∧
      (q'.2.1.1 + 2) * q'.2.2.2.2 = (q.1.1 + 2) * q.2.2.2.2 := by
  obtain ⟨x, y, z, t⟩ := q; obtain ⟨u, v, w, r⟩ := q'
  simp only [LocalEquation4, TrackT.LocalTetrahedron3x3.LocalEquation,
    nonInert_output_product, nonInert_input_product]
  constructor
  · intro h
    have e := fun i j ↦ congrFun (congrFun h i) j
    have h00 := e 0 0; have h11 := e 1 1; have h22 := e 2 2
    have h33 := e 3 3; have h44 := e 4 4; have h55 := e 5 5
    have h10 := e 1 0; have h30 := e 3 0; have h31 := e 3 1; have h42 := e 4 2
    simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val, Matrix.empty_val',
      Matrix.cons_val_fin_one] at h00 h11 h22 h33 h44 h55 h10 h30 h31 h42
    exact ⟨h00, h11, h22, h33, h44, h55, h10, h30, h31, h42⟩
  · rintro ⟨h00, h11, h22, h33, h44, h55, h10, h30, h31, h42⟩
    rw [h00, h11, h22, h33, h44, h55, h10, h30, h31, h42]

private theorem nonInert_diag_unique {xa ya za ta ua va wa ra : K}
    (hxa : xa ≠ 0) (hya : ya ≠ 0) (hx1 : xa + 1 ≠ 0) (hx2 : xa + 2 ≠ 0)
    (hΔ : nonInertDisc xa ya za ta ≠ 0)
    (h00 : ua * va = xa * ya) (h11 : (ua + 1) * wa = (xa + 1) * za)
    (h22 : (ua + 2) * ra = (xa + 2) * ta)
    (h33 : (va + 1) * (wa + 1) = (ya + 1) * (za + 1))
    (h44 : (va + 2) * (ra + 1) = (ya + 2) * (ta + 1)) :
    ua = xa ∧ va = ya ∧ wa = za ∧ ra = ta := by
  have hq1 : (ua - xa) * ((ya * za + ya + za) * ua + ya * (xa * za + za + 1)) = 0 := by
    linear_combination -ua * (ua + 1) * h33 + ((ua + 1) * wa + ua + 1) * h00 +
      (xa * ya + ua) * h11
  have hq2 : (ua - xa) * ((ya * ta + ya + 2 * ta) * ua + ya * (xa * ta + 2 * ta + 2)) = 0 := by
    linear_combination -ua * (ua + 2) * h44 + ((ua + 2) * ra + ua + 2) * h00 +
      (xa * ya + 2 * ua) * h22
  have hua : ua = xa := by
    by_contra hne
    have hsub : ua - xa ≠ 0 := sub_ne_zero.mpr hne
    have hl1 := (mul_eq_zero.mp hq1).resolve_left hsub
    have hl2 := (mul_eq_zero.mp hq2).resolve_left hsub
    have hdet : ya * nonInertDisc xa ya za ta = 0 := by
      unfold nonInertDisc
      linear_combination (ya * za + ya + za) * hl2 - (ya * ta + ya + 2 * ta) * hl1
    exact mul_ne_zero hya hΔ hdet
  subst hua
  refine ⟨rfl, ?_, ?_, ?_⟩
  · exact mul_left_cancel₀ hxa h00
  · exact mul_left_cancel₀ hx1 h11
  · exact mul_left_cancel₀ hx2 h22

/-- **Unique local output for `nonInertBlock`** on the explicit open set where `x.1, y.1, x.1+1,
x.1+2, y.1+1, y.1+2, nonInertDisc ≠ 0`. -/
theorem nonInert_local_iff (q : Quadruple (K × K))
    (hx0 : q.1.1 ≠ 0) (hx1 : q.1.1 + 1 ≠ 0) (hx2 : q.1.1 + 2 ≠ 0)
    (hy0 : q.2.1.1 ≠ 0) (hy1 : q.2.1.1 + 1 ≠ 0) (hy2 : q.2.1.1 + 2 ≠ 0)
    (hΔ : nonInertDisc q.1.1 q.2.1.1 q.2.2.1.1 q.2.2.2.1 ≠ 0) (q' : Quadruple (K × K)) :
    LocalEquation4 nonInertBlock q q' ↔ q' = nonInertMap q := by
  rw [nonInert_localEquation_iff]
  constructor
  · intro ⟨h00, h11, h22, h33, h44, _, h10, h30, h31, h42⟩
    obtain ⟨hua, hva, hwa, hra⟩ :=
      nonInert_diag_unique hx0 hy0 hx1 hx2 hΔ h00 h11 h22 h33 h44
    rw [hva] at h10 h31 h42
    have huc : q'.1.2 = q.1.2 * q.2.2.1.1 / q.2.1.1 := eq_div_of_mul_eq hy0 h10
    have hwc : q'.2.2.1.2 = (q.1.1 + 1) * q.2.2.1.2 / (q.2.1.1 + 1) :=
      eq_div_of_mul_eq hy1 (by rw [mul_comm]; exact h31)
    have hrc : q'.2.2.2.2 = q.2.2.2.2 * (q.1.1 + 2) / (q.2.1.1 + 2) :=
      eq_div_of_mul_eq hy2 (by rw [mul_comm, h42, mul_comm])
    rcases q' with ⟨⟨u1, u2⟩, ⟨v1, v2⟩, ⟨w1, w2⟩, ⟨r1, r2⟩⟩
    simp only [nonInertMap, Prod.mk.injEq]
    exact ⟨⟨hua, huc⟩, ⟨hva, h30⟩, ⟨hwa, hwc⟩, hra, hrc⟩
  · rintro rfl
    dsimp only [nonInertMap]
    refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, ?_, rfl, ?_, ?_⟩ <;> (field_simp; try ring)

/-- **Unique local input for `nonInertBlock`** (two-sided birationality). -/
theorem nonInert_inverse_local_iff (q' : Quadruple (K × K))
    (hu0 : q'.1.1 ≠ 0) (hu1 : q'.1.1 + 1 ≠ 0) (hu2 : q'.1.1 + 2 ≠ 0)
    (hv0 : q'.2.1.1 ≠ 0) (hw0 : q'.2.2.1.1 ≠ 0) (hw1 : q'.2.2.1.1 + 1 ≠ 0)
    (hΔ : nonInertDisc q'.1.1 q'.2.1.1 q'.2.2.1.1 q'.2.2.2.1 ≠ 0) (q : Quadruple (K × K)) :
    LocalEquation4 nonInertBlock q q' ↔ q = nonInertInvMap q' := by
  rw [nonInert_localEquation_iff]
  constructor
  · intro ⟨h00, h11, h22, h33, h44, _, h10, h30, h31, h42⟩
    obtain ⟨hxa, hya, hza, hta⟩ :=
      nonInert_diag_unique hu0 hv0 hu1 hu2 hΔ h00.symm h11.symm h22.symm h33.symm h44.symm
    rw [hza] at h10
    rw [hxa, hza] at h30
    rw [hxa] at h31 h42
    have hxc : q.1.2 = q'.1.2 * q'.2.1.1 / q'.2.2.1.1 := eq_div_of_mul_eq hw0 h10.symm
    have hzc : q.2.2.1.2 = q'.2.2.1.2 * (q'.2.1.1 + 1) / (q'.1.1 + 1) :=
      eq_div_of_mul_eq hu1 (by rw [mul_comm, ← h31, mul_comm])
    have htc : q.2.2.2.2 = q'.2.2.2.2 * (q'.2.1.1 + 2) / (q'.1.1 + 2) :=
      eq_div_of_mul_eq hu2 (by rw [mul_comm, ← h42, mul_comm])
    have hyc : q.2.1.2 = (q'.2.1.2 - q.1.2 * q.2.2.1.2) / (q'.1.1 * (q'.2.2.1.1 + 1)) := by
      refine eq_div_of_mul_eq (mul_ne_zero hu0 hw1) ?_
      linear_combination -h30
    rw [hxc, hzc] at hyc
    rcases q with ⟨⟨x1, x2⟩, ⟨y1, y2⟩, ⟨z1, z2⟩, ⟨t1, t2⟩⟩
    simp only [nonInertInvMap, Prod.mk.injEq]
    exact ⟨⟨hxa, hxc⟩, ⟨hya, hyc⟩, ⟨hza, hzc⟩, hta, htc⟩
  · rintro rfl
    dsimp only [nonInertInvMap]
    refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, ?_, ?_, ?_, ?_⟩ <;> (field_simp; try ring)

/-- On `y.1 ≠ 0`, `y.1 + 1 ≠ 0`, `y.1 + 2 ≠ 0`, `nonInertMap` solves `LocalEquation4`. -/
theorem nonInertMap_spec (q : Quadruple (K × K))
    (hy0 : q.2.1.1 ≠ 0) (hy1 : q.2.1.1 + 1 ≠ 0) (hy2 : q.2.1.1 + 2 ≠ 0) :
    LocalEquation4 nonInertBlock q (nonInertMap q) := by
  rw [nonInert_localEquation_iff]
  dsimp only [nonInertMap]
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, ?_, rfl, ?_, ?_⟩ <;> (field_simp; try ring)

/-- **`nonInertMap` satisfies the functional 4-simplex equation** on the open set where every
`a`-coordinate avoids `0, -1, -2`. -/
theorem nonInert_fourSimplex (s : FourSimplex.State (K × K))
    (h0 : ∀ k, (s k).1 ≠ 0) (h1 : ∀ k, (s k).1 + 1 ≠ 0) (h2 : ∀ k, (s k).1 + 2 ≠ 0) :
    FourSimplex.leftPath nonInertMap s = FourSimplex.rightPath nonInertMap s := by
  have h0' := fun k ↦ h0 k; have h1' := fun k ↦ h1 k; have h2' := fun k ↦ h2 k
  funext i
  fin_cases i <;>
    (dsimp
     apply Prod.ext <;>
       (simp only [FourSimplex.leftPath, FourSimplex.rightPath,
         FourSimplex.stepA, FourSimplex.stepB, FourSimplex.stepC, FourSimplex.stepD,
         FourSimplex.stepE, onQuadruple, readQuadruple, nonInertMap, Function.update_apply,
         Fin.isValue, Fin.reduceEq, ↓reduceIte]
        try (field_simp [h0', h1', h2']; try ring)))

/-- On the open domain where `a, a + 1, a + 2` do not vanish, `nonInertMap` and `nonInertInvMap`
are inverse to each other (birational). -/
theorem nonInertInvMap_nonInertMap (q : Quadruple (K × K))
    (hx0 : q.1.1 ≠ 0) (hx1 : q.1.1 + 1 ≠ 0) (hx2 : q.1.1 + 2 ≠ 0)
    (hy0 : q.2.1.1 ≠ 0) (hy1 : q.2.1.1 + 1 ≠ 0) (hy2 : q.2.1.1 + 2 ≠ 0)
    (hz0 : q.2.2.1.1 ≠ 0) (hz1 : q.2.2.1.1 + 1 ≠ 0) :
    nonInertInvMap (nonInertMap q) = q := by
  obtain ⟨⟨xa, xc⟩, ⟨ya, yc⟩, ⟨za, zc⟩, ⟨ta, tc⟩⟩ := q
  dsimp only [nonInertInvMap, nonInertMap]
  refine Prod.ext (Prod.ext rfl ?_)
    (Prod.ext (Prod.ext rfl ?_) (Prod.ext (Prod.ext rfl ?_) (Prod.ext rfl ?_))) <;>
    (field_simp; try ring)

theorem nonInertMap_nonInertInvMap (q' : Quadruple (K × K))
    (hu0 : q'.1.1 ≠ 0) (hu1 : q'.1.1 + 1 ≠ 0) (hu2 : q'.1.1 + 2 ≠ 0)
    (hv0 : q'.2.1.1 ≠ 0) (hv1 : q'.2.1.1 + 1 ≠ 0) (hv2 : q'.2.1.1 + 2 ≠ 0)
    (hw0 : q'.2.2.1.1 ≠ 0) (hw1 : q'.2.2.1.1 + 1 ≠ 0) :
    nonInertMap (nonInertInvMap q') = q' := by
  obtain ⟨⟨ua, uc⟩, ⟨va, vc⟩, ⟨wa, wc⟩, ⟨ra, rc⟩⟩ := q'
  dsimp only [nonInertInvMap, nonInertMap]
  refine Prod.ext (Prod.ext rfl ?_)
    (Prod.ext (Prod.ext rfl ?_) (Prod.ext (Prod.ext rfl ?_) (Prod.ext rfl ?_))) <;>
    (field_simp; try ring)

/-- The fourth output of `nonInertMap` genuinely depends on both the 1st and 2nd inputs. -/
theorem nonInert_fourth_output_depends_on_first_two [CharZero K] :
    (nonInertMap (K := K) ((1, 1), (1, 1), (1, 1), (1, 1))).2.2.2 ≠
      (nonInertMap (K := K) ((2, 1), (1, 1), (1, 1), (1, 1))).2.2.2 ∧
    (nonInertMap (K := K) ((1, 1), (1, 1), (1, 1), (1, 1))).2.2.2 ≠
      (nonInertMap (K := K) ((1, 1), (2, 1), (1, 1), (1, 1))).2.2.2 := by
  constructor <;> intro h <;> have h2 := congrArg Prod.snd h <;>
    simp only [nonInertMap] at h2 <;> norm_num at h2

end NonInertBirational

end IntegrableSystems.Simplex.SGaugeN4.Obstruction
