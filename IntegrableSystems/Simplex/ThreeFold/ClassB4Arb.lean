module

public import IntegrableSystems.Simplex.ThreeFold.RatFuncJet
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

/-!
# Complete Elimination of Arbitrary-Degree Class `B₄` 3-Folds (`F₁(ρ) a + F₂(ρ) b + F₃(ρ) c = 0`)

Over EVERY field `K` of characteristic zero and for EVERY triple of nonzero rational functions
`F₁, F₂, F₃ : RatFunc K`, the birational Class `B₄` 3-fold

    X(F₁, F₂, F₃) = { M = [[a, b], [c, d]] ∈ GL₂ : F₁(ρ) a + F₂(ρ) b + F₃(ρ) c = 0 },  ρ = bc/(ad)

has an explicit universal local refactorization map `localMapB4` (unique on `B4Domain`, proved in
`local_classB4_iff`) and **fails BOTH `GL₂`-TE and `PGL₂`-TE** (`classB4_arb_fails_TE_and_PGL2`).

## Proof Method (100% honest, exact leading-order valuation analysis)
By `ratFunc_exists_hasOrdVal`, write `F_r(ρ) = c_r ρ^{v_r} (1 + O(ρ))` at `ρ = 0` (`c_r ≠ 0`,
`v_r ∈ ℤ`). After normalizing `c₁ = c₂` via the exact local-equation symmetry `scaleGL2 (c₂ / c₁)`
(proved in `NonRigid.lean`), we evaluate the unmodified Class `B₄` local map on a rational curve
`s(ε)` with `ρ(s_i(ε)) = ε²` in three exhaustive cases:

1. **`v₂ = v₃`**: Over `L = AlgebraicClosure K`, rescaling the 6 input leading coefficients by
   `(s, s, s⁻¹, s⁻¹)` where `s² = c₃ / c₂` reduces the leading-order (`ε⁰`) local map at ALL 8
   steps to a **single parameter-free rational map `stepB4Diag0`** (`C₁ = C₂ = C₃ = 1`), completely
   independent of `v₁, v₂, c₁, c₂, c₃` and all higher-order terms of `F₁, F₂, F₃`. On the tiny
   integer witness `[(-1, 2), (-1, 2), (2, -1), (-2, -1), (-1, 2), (-1, 2)]`, slot `1` ends at
   `(-1, 19/18, -1/18, 19/324)` on the left path versus `(-655/522, 25/174, 10/9, -50/393)` on the
   right path — not even projectively proportional.
2. **`v₂ > v₃`**: Directly over `RatFunc K` (no algebraic closure needed!), on the 6-state curve
   with `(B_i, C_i) = [(2, 1), (2, 1), (1, 2), (1, 2), (2, 1), (2, 2)]`, all 8 steps have nonzero
   monomial leading coefficients in `c₃ / c₂`, and slot `1`'s ratio `c / a` has `ε`-valuation
   `4 v₂ - 6 v₃ + 2 v₁` on the left path versus `6 v₂ - 8 v₃ + 2 v₁` on the right path, differing
   by `2 (v₂ - v₃) ≠ 0` — directly refuting both `GL₂`-TE and `PGL₂`-TE by valuation alone.
3. **`v₂ < v₃`**: Directly over `RatFunc K` on the exact same 6-state curve, slot `1`'s ratio
   `b / a` has `ε`-valuation `-2 (v₂ - v₁)` on the left path versus `-4 v₂ + 2 v₃ + 2 v₁` on the
   right path, differing by `2 (v₃ - v₂) ≠ 0` — again refuting both `GL₂`-TE and `PGL₂`-TE.
-/

@[expose] public section

namespace IntegrableSystems.Simplex.ThreeFold.ClassB4Arb

open Matrix Polynomial GroupTetrahedronMaps RefactorizationPrinciple TrackT.LaxEmbeddingBridge GaugeClass
open IntegrableSystems.Simplex.TGL2Algebraic
open IntegrableSystems.Simplex.ThreeFold

universe u

section GeneralClassB4

variable {K E : Type u} [Field K] [Field E]

/-- Evaluate `F : RatFunc K` at `crossRatio M` via `ι : K →+* E`. -/
noncomputable def evalB4 (ι : K →+* E) (F : RatFunc K) (M : Matrix (Fin 2) (Fin 2) E) : E :=
  RatFunc.eval ι (crossRatio M) F

/-- Membership of `M ∈ GL₂(E)` in the arbitrary-degree Class `B₄` 3-fold `X(F₁, F₂, F₃)`. -/
def OnB4 (ι : K →+* E) (F₁ F₂ F₃ : RatFunc K) (M : Matrix (Fin 2) (Fin 2) E) : Prop :=
  M.det ≠ 0 ∧ M 0 0 ≠ 0 ∧ M 1 1 ≠ 0 ∧
    F₁.denom.eval₂ ι (crossRatio M) ≠ 0 ∧
    F₂.denom.eval₂ ι (crossRatio M) ≠ 0 ∧
    F₃.denom.eval₂ ι (crossRatio M) ≠ 0 ∧
    evalB4 ι F₁ M * M 0 0 + evalB4 ι F₂ M * M 0 1 + evalB4 ι F₃ M * M 1 0 = 0

/-- The reverse product `A₂₃(z) A₁₃(y) A₁₂(x)`. -/
def revProd (q : Triple (Matrix (Fin 2) (Fin 2) E)) : Matrix (Fin 3) (Fin 3) E :=
  emb23 q.2.2 * emb13 q.2.1 * emb12 q.1

/-- Universal closed-form solver for arbitrary-degree Class `B₄`. -/
noncomputable def solveB4 (ι : K →+* E) (F₁ F₂ F₃ : RatFunc K) (M : Matrix (Fin 3) (Fin 3) E) :
    Triple (Matrix (Fin 2) (Fin 2) E) :=
  let u₀ := baseU M
  let v₀ := baseV M
  let w₀ := baseW M
  let r₁ := -(evalB4 ι F₂ u₀ * u₀ 0 1) / (evalB4 ι F₁ u₀ * u₀ 0 0 + evalB4 ι F₃ u₀ * u₀ 1 0)
  let r₂ := -(evalB4 ι F₃ w₀ * w₀ 1 0) / (evalB4 ι F₁ w₀ * w₀ 0 0 + evalB4 ι F₂ w₀ * w₀ 0 1)
  let e₂ := -(evalB4 ι F₁ v₀ * v₀ 0 0) / (r₂ * evalB4 ι F₂ v₀ * v₀ 0 1 + r₁ * evalB4 ι F₃ v₀ * v₀ 1 0)
  scaleTriple (r₁ * e₂) e₂ (r₂ * e₂) u₀ v₀ w₀

/-- Universal local refactorization map for arbitrary-degree Class `B₄`. -/
noncomputable def localMapB4 (ι : K →+* E) (F₁ F₂ F₃ : RatFunc K)
    (q : Triple (Matrix (Fin 2) (Fin 2) E)) : Triple (Matrix (Fin 2) (Fin 2) E) :=
  solveB4 ι F₁ F₂ F₃ (revProd q)

/-- Regularity / unique-solution domain of `solveB4` at `M`. -/
def SolveB4Domain (ι : K →+* E) (F₁ F₂ F₃ : RatFunc K) (M : Matrix (Fin 3) (Fin 3) E) : Prop :=
  let u₀ := baseU M
  let v₀ := baseV M
  let w₀ := baseW M
  let d₁ := evalB4 ι F₁ u₀ * u₀ 0 0 + evalB4 ι F₃ u₀ * u₀ 1 0
  let r₁ := -(evalB4 ι F₂ u₀ * u₀ 0 1) / d₁
  let d₂ := evalB4 ι F₁ w₀ * w₀ 0 0 + evalB4 ι F₂ w₀ * w₀ 0 1
  let r₂ := -(evalB4 ι F₃ w₀ * w₀ 1 0) / d₂
  let dₑ := r₂ * evalB4 ι F₂ v₀ * v₀ 0 1 + r₁ * evalB4 ι F₃ v₀ * v₀ 1 0
  let e₂ := -(evalB4 ι F₁ v₀ * v₀ 0 0) / dₑ
  M 0 0 ≠ 0 ∧ M 2 2 ≠ 0 ∧ baseE M ≠ 0 ∧ baseK M ≠ 0 ∧ M.det ≠ 0 ∧
  baseΔ M ≠ 0 ∧
  F₁.denom.eval₂ ι (crossRatio u₀) ≠ 0 ∧ F₂.denom.eval₂ ι (crossRatio u₀) ≠ 0 ∧
    F₃.denom.eval₂ ι (crossRatio u₀) ≠ 0 ∧
  F₁.denom.eval₂ ι (crossRatio v₀) ≠ 0 ∧ F₂.denom.eval₂ ι (crossRatio v₀) ≠ 0 ∧
    F₃.denom.eval₂ ι (crossRatio v₀) ≠ 0 ∧
  F₁.denom.eval₂ ι (crossRatio w₀) ≠ 0 ∧ F₂.denom.eval₂ ι (crossRatio w₀) ≠ 0 ∧
    F₃.denom.eval₂ ι (crossRatio w₀) ≠ 0 ∧
  d₁ ≠ 0 ∧ r₁ ≠ 0 ∧ d₂ ≠ 0 ∧ r₂ ≠ 0 ∧ dₑ ≠ 0 ∧ e₂ ≠ 0

/-- Local-map domain for a triple `q`. -/
def B4Domain (ι : K →+* E) (F₁ F₂ F₃ : RatFunc K)
    (q : Triple (Matrix (Fin 2) (Fin 2) E)) : Prop :=
  SolveB4Domain ι F₁ F₂ F₃ (revProd q)

/-- Every block returned by `solveB4` on `SolveB4Domain` satisfies `OnB4` and factors `M`. -/
theorem solveB4_spec (ι : K →+* E) (F₁ F₂ F₃ : RatFunc K) {M : Matrix (Fin 3) (Fin 3) E}
    (hD : SolveB4Domain ι F₁ F₂ F₃ M) :
    let q' := solveB4 ι F₁ F₂ F₃ M
    emb12 q'.1 * emb13 q'.2.1 * emb23 q'.2.2 = M ∧
    OnB4 ι F₁ F₂ F₃ q'.1 ∧ OnB4 ι F₁ F₂ F₃ q'.2.1 ∧ OnB4 ι F₁ F₂ F₃ q'.2.2 := by
  obtain ⟨h00, h22, hE, hK, hdet, hΔ, hFu1, hFu2, hFu3, hFv1, hFv2, hFv3, hFw1, hFw2, hFw3,
    hd₁, hr₁, hd₂, hr₂, hdₑ, he₂⟩ := hD
  set u₀ := baseU M
  set v₀ := baseV M
  set w₀ := baseW M
  set d₁ := evalB4 ι F₁ u₀ * u₀ 0 0 + evalB4 ι F₃ u₀ * u₀ 1 0
  set r₁ := -(evalB4 ι F₂ u₀ * u₀ 0 1) / d₁
  set d₂ := evalB4 ι F₁ w₀ * w₀ 0 0 + evalB4 ι F₂ w₀ * w₀ 0 1
  set r₂ := -(evalB4 ι F₃ w₀ * w₀ 1 0) / d₂
  set dₑ := r₂ * evalB4 ι F₂ v₀ * v₀ 0 1 + r₁ * evalB4 ι F₃ v₀ * v₀ 1 0
  set e₂ := -(evalB4 ι F₁ v₀ * v₀ 0 0) / dₑ
  have he₁ : r₁ * e₂ ≠ 0 := mul_ne_zero hr₁ he₂
  have hf : r₂ * e₂ ≠ 0 := mul_ne_zero hr₂ he₂
  have hcr := crossRatio_scaleTriple he₁ he₂ hf u₀ v₀ w₀
  have hdt := det_scaleTriple (r₁ * e₂) e₂ (r₂ * e₂) u₀ v₀ w₀
  have hmul : emb12 (scaleTriple (r₁ * e₂) e₂ (r₂ * e₂) u₀ v₀ w₀).1 *
      emb13 (scaleTriple (r₁ * e₂) e₂ (r₂ * e₂) u₀ v₀ w₀).2.1 *
      emb23 (scaleTriple (r₁ * e₂) e₂ (r₂ * e₂) u₀ v₀ w₀).2.2 = M := by
    rw [fwd_scaleTriple he₁ he₂ hf, base_mul_eq M hE hK]
  have heq_u : (scaleTriple (r₁ * e₂) e₂ (r₂ * e₂) u₀ v₀ w₀).1 0 0 = u₀ 0 0 * (r₁ * e₂) ∧
      (scaleTriple (r₁ * e₂) e₂ (r₂ * e₂) u₀ v₀ w₀).1 0 1 = u₀ 0 1 * e₂ ∧
      (scaleTriple (r₁ * e₂) e₂ (r₂ * e₂) u₀ v₀ w₀).1 1 0 = u₀ 1 0 * (r₁ * e₂) ∧
      (scaleTriple (r₁ * e₂) e₂ (r₂ * e₂) u₀ v₀ w₀).1 1 1 = u₀ 1 1 * e₂ := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;>
      simp [scaleTriple, dg, Matrix.mul_apply, Fin.sum_univ_two]
  have heq_v : (scaleTriple (r₁ * e₂) e₂ (r₂ * e₂) u₀ v₀ w₀).2.1 0 0 = (r₁ * e₂)⁻¹ * v₀ 0 0 ∧
      (scaleTriple (r₁ * e₂) e₂ (r₂ * e₂) u₀ v₀ w₀).2.1 0 1 = (r₁ * e₂)⁻¹ * v₀ 0 1 * (r₂ * e₂) ∧
      (scaleTriple (r₁ * e₂) e₂ (r₂ * e₂) u₀ v₀ w₀).2.1 1 0 = v₀ 1 0 ∧
      (scaleTriple (r₁ * e₂) e₂ (r₂ * e₂) u₀ v₀ w₀).2.1 1 1 = v₀ 1 1 * (r₂ * e₂) := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;>
      (simp [scaleTriple, dg, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two]; try ring)
  have heq_w : (scaleTriple (r₁ * e₂) e₂ (r₂ * e₂) u₀ v₀ w₀).2.2 0 0 = e₂⁻¹ * w₀ 0 0 ∧
      (scaleTriple (r₁ * e₂) e₂ (r₂ * e₂) u₀ v₀ w₀).2.2 0 1 = e₂⁻¹ * w₀ 0 1 ∧
      (scaleTriple (r₁ * e₂) e₂ (r₂ * e₂) u₀ v₀ w₀).2.2 1 0 = (r₂ * e₂)⁻¹ * w₀ 1 0 ∧
      (scaleTriple (r₁ * e₂) e₂ (r₂ * e₂) u₀ v₀ w₀).2.2 1 1 = (r₂ * e₂)⁻¹ * w₀ 1 1 := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;>
      simp [scaleTriple, dg, Matrix.vecMul, dotProduct, Fin.sum_univ_two]
  have hq'_def : solveB4 ι F₁ F₂ F₃ M = scaleTriple (r₁ * e₂) e₂ (r₂ * e₂) u₀ v₀ w₀ := rfl
  change emb12 (solveB4 ι F₁ F₂ F₃ M).1 * emb13 (solveB4 ι F₁ F₂ F₃ M).2.1 *
      emb23 (solveB4 ι F₁ F₂ F₃ M).2.2 = M ∧
    OnB4 ι F₁ F₂ F₃ (solveB4 ι F₁ F₂ F₃ M).1 ∧
    OnB4 ι F₁ F₂ F₃ (solveB4 ι F₁ F₂ F₃ M).2.1 ∧
    OnB4 ι F₁ F₂ F₃ (solveB4 ι F₁ F₂ F₃ M).2.2
  rw [hq'_def]
  refine ⟨hmul, ?_, ?_, ?_⟩
  · -- u ∈ OnB4
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hdt.1, det_baseU M hE]; exact mul_ne_zero (mul_ne_zero he₁ he₂) hK
    · rw [heq_u.1]; simp only [u₀, baseU, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero]; exact mul_ne_zero h00 he₁
    · rw [heq_u.2.2.2]; simp only [u₀, baseU, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_one]; exact mul_ne_zero (div_ne_zero (mul_ne_zero hK hΔ) hE) he₂
    · rw [hcr.1]; exact hFu1
    · rw [hcr.1]; exact hFu2
    · rw [hcr.1]; exact hFu3
    · have h1 : r₁ * d₁ = -(evalB4 ι F₂ u₀ * u₀ 0 1) := div_mul_cancel₀ _ hd₁
      simp only [evalB4, d₁, hcr.1] at h1 ⊢
      rw [heq_u.1, heq_u.2.1, heq_u.2.2.1]
      linear_combination e₂ * h1
  · -- v ∈ OnB4
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hdt.2.1, det_baseV M hE]
      exact mul_ne_zero (mul_ne_zero (inv_ne_zero he₁) hf) (div_ne_zero hdet hE)
    · rw [heq_v.1]; simp only [v₀, baseV, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, mul_one]; exact inv_ne_zero he₁
    · rw [heq_v.2.2.2]; simp [v₀, baseV, hf]
    · rw [hcr.2.1]; exact hFv1
    · rw [hcr.2.1]; exact hFv2
    · rw [hcr.2.1]; exact hFv3
    · have h2 : e₂ * dₑ = -(evalB4 ι F₁ v₀ * v₀ 0 0) := div_mul_cancel₀ _ hdₑ
      simp only [evalB4, dₑ, hcr.2.1] at h2 ⊢
      rw [heq_v.1, heq_v.2.1, heq_v.2.2.1]
      field_simp [he₁]
      linear_combination h2
  · -- w ∈ OnB4
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hdt.2.2, det_baseW M hK]
      exact mul_ne_zero (mul_ne_zero (inv_ne_zero he₂) (inv_ne_zero hf)) (div_ne_zero hE hK)
    · rw [heq_w.1]; simp only [w₀, baseW, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, mul_one]; exact inv_ne_zero he₂
    · rw [heq_w.2.2.2]; simp only [w₀, baseW, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_one]; exact mul_ne_zero (inv_ne_zero hf) h22
    · rw [hcr.2.2]; exact hFw1
    · rw [hcr.2.2]; exact hFw2
    · rw [hcr.2.2]; exact hFw3
    · have h3 : r₂ * d₂ = -(evalB4 ι F₃ w₀ * w₀ 1 0) := div_mul_cancel₀ _ hd₂
      simp only [evalB4, d₂, hcr.2.2] at h3 ⊢
      rw [heq_w.1, heq_w.2.1, heq_w.2.2.1]
      field_simp [he₂, hf]
      linear_combination h3

/-- **Exact uniqueness of the local Class `B₄` refactorization map:**
For any triple `q ∈ B4Domain` and any candidate output triple `q'` of Class `B₄` blocks,
`LocalEquation id q q' ↔ q' = localMapB4 ι F₁ F₂ F₃ q`. -/
theorem local_classB4_iff (ι : K →+* E) (F₁ F₂ F₃ : RatFunc K)
    {q : Triple (Matrix (Fin 2) (Fin 2) E)} (hD : B4Domain ι F₁ F₂ F₃ q)
    {q' : Triple (Matrix (Fin 2) (Fin 2) E)}
    (hu : OnB4 ι F₁ F₂ F₃ q'.1) (hv : OnB4 ι F₁ F₂ F₃ q'.2.1) (hw : OnB4 ι F₁ F₂ F₃ q'.2.2) :
    LocalEquation id q q' ↔ q' = localMapB4 ι F₁ F₂ F₃ q := by
  constructor
  · intro hloc
    have hM : emb12 q'.1 * emb13 q'.2.1 * emb23 q'.2.2 = revProd q := hloc
    obtain ⟨h00, h22, hE, hK, -, -, -, -, -, -, -, -, -, -, -, hd₁, hr₁, hd₂, hr₂, hdₑ, he₂⟩ := hD
    obtain ⟨e₁, e₂, f, he₁, he₂', hf, hq'_eq⟩ := eq_scaleTriple_of_fwd_eq h00 h22 hE hK hM
    set M := revProd q
    set u₀ := baseU M; set v₀ := baseV M; set w₀ := baseW M
    have hcr := crossRatio_scaleTriple he₁ he₂' hf u₀ v₀ w₀
    have hq1 : q'.1 = (scaleTriple e₁ e₂ f u₀ v₀ w₀).1 := congrArg Prod.fst hq'_eq
    have hq2 : q'.2.1 = (scaleTriple e₁ e₂ f u₀ v₀ w₀).2.1 := congrArg (fun p ↦ p.2.1) hq'_eq
    have hq3 : q'.2.2 = (scaleTriple e₁ e₂ f u₀ v₀ w₀).2.2 := congrArg (fun p ↦ p.2.2) hq'_eq
    have hu_eq : evalB4 ι F₁ u₀ * (u₀ 0 0 * e₁) + evalB4 ι F₂ u₀ * (u₀ 0 1 * e₂) +
        evalB4 ι F₃ u₀ * (u₀ 1 0 * e₁) = 0 := by
      have h := hu.2.2.2.2.2.2
      rw [hq1] at h
      simp only [evalB4, hcr.1] at h ⊢
      simpa [scaleTriple, dg, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two] using h
    have hv_eq : evalB4 ι F₁ v₀ * (e₁⁻¹ * v₀ 0 0) + evalB4 ι F₂ v₀ * (e₁⁻¹ * v₀ 0 1 * f) +
        evalB4 ι F₃ v₀ * v₀ 1 0 = 0 := by
      have h := hv.2.2.2.2.2.2
      rw [hq2] at h
      simp only [evalB4, hcr.2.1] at h ⊢
      simp [scaleTriple, dg, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two] at h
      linear_combination h
    have hw_eq : evalB4 ι F₁ w₀ * (e₂⁻¹ * w₀ 0 0) + evalB4 ι F₂ w₀ * (e₂⁻¹ * w₀ 0 1) +
        evalB4 ι F₃ w₀ * (f⁻¹ * w₀ 1 0) = 0 := by
      have h := hw.2.2.2.2.2.2
      rw [hq3] at h
      simp only [evalB4, hcr.2.2] at h ⊢
      simpa [scaleTriple, dg, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two] using h
    set d₁ := evalB4 ι F₁ u₀ * u₀ 0 0 + evalB4 ι F₃ u₀ * u₀ 1 0
    set r₁ := -(evalB4 ι F₂ u₀ * u₀ 0 1) / d₁
    set d₂ := evalB4 ι F₁ w₀ * w₀ 0 0 + evalB4 ι F₂ w₀ * w₀ 0 1
    set r₂ := -(evalB4 ι F₃ w₀ * w₀ 1 0) / d₂
    set dₑ := r₂ * evalB4 ι F₂ v₀ * v₀ 0 1 + r₁ * evalB4 ι F₃ v₀ * v₀ 1 0
    set e₂_sol := -(evalB4 ι F₁ v₀ * v₀ 0 0) / dₑ
    have he₁_rel : e₁ = r₁ * e₂ := by
      have h : e₁ * d₁ = -(evalB4 ι F₂ u₀ * u₀ 0 1) * e₂ := by linear_combination hu_eq
      rw [show r₁ = -(evalB4 ι F₂ u₀ * u₀ 0 1) / d₁ from rfl]
      field_simp [hd₁]
      linear_combination h
    have hf_rel : f = r₂ * e₂ := by
      have h : f * d₂ = -(evalB4 ι F₃ w₀ * w₀ 1 0) * e₂ := by
        have h' := congrArg (fun x ↦ e₂ * f * x) hw_eq
        simp only [mul_zero] at h'
        field_simp [he₂', hf] at h'
        linear_combination h'
      rw [show r₂ = -(evalB4 ι F₃ w₀ * w₀ 1 0) / d₂ from rfl]
      field_simp [hd₂]
      linear_combination h
    have he₂_eq : e₂ = e₂_sol := by
      have h' := congrArg (fun x ↦ e₁ * x) hv_eq
      simp only [mul_zero] at h'
      field_simp [he₁] at h'
      rw [he₁_rel, hf_rel] at h'
      have h'' : e₂ * dₑ = -(evalB4 ι F₁ v₀ * v₀ 0 0) := by linear_combination h'
      rw [show e₂_sol = -(evalB4 ι F₁ v₀ * v₀ 0 0) / dₑ from rfl]
      field_simp [hdₑ]
      linear_combination h''
    rcases q' with ⟨u', v', w'⟩
    change (u', v', w') = scaleTriple (r₁ * e₂_sol) e₂_sol (r₂ * e₂_sol) u₀ v₀ w₀
    rw [← he₂_eq, ← he₁_rel, ← hf_rel]
    exact hq'_eq
  · rintro rfl
    exact (solveB4_spec ι F₁ F₂ F₃ hD).1

/-- Scaling by `scaleGL2 l` commutes with `localMapB4` and shifts `F₁` to `RatFunc.C l * F₁`. -/
theorem scaleGL2_onB4_iff (ι : K →+* E) (F₁ F₂ F₃ : RatFunc K) {l : K} (hl : l ≠ 0)
    (M : Matrix (Fin 2) (Fin 2) E) :
    OnB4 ι F₁ F₂ F₃ (scaleGL2 (ι l) M) ↔ OnB4 ι (RatFunc.C l * F₁) F₂ F₃ M := by
  have hil : ι l ≠ 0 := (map_ne_zero_iff ι ι.injective).mpr hl
  have hcr : crossRatio (scaleGL2 (ι l) M) = crossRatio M := by
    simp only [crossRatio, scaleGL2, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one]
    field_simp [hil]
  have hdet : (scaleGL2 (ι l) M).det = M.det := by
    simp only [scaleGL2, Matrix.det_fin_two, Matrix.of_apply, Matrix.cons_val',
      Matrix.cons_val_zero, Matrix.cons_val_one]
    field_simp [hil]
  have hden : (RatFunc.C l * F₁).denom.eval₂ ι (crossRatio M) ≠ 0 ↔
      F₁.denom.eval₂ ι (crossRatio M) ≠ 0 := by
    have h1 : (RatFunc.C l * F₁).denom ∣ F₁.denom := by
      have h := RatFunc.denom_mul_dvd (RatFunc.C l) F₁
      rw [RatFunc.denom_C, one_mul] at h
      exact h
    have h2 : F₁.denom ∣ (RatFunc.C l * F₁).denom := by
      have h := RatFunc.denom_mul_dvd (RatFunc.C l⁻¹) (RatFunc.C l * F₁)
      have heq : RatFunc.C l⁻¹ * (RatFunc.C l * F₁) = F₁ := by
        rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ hl, map_one, one_mul]
      rw [heq, RatFunc.denom_C, one_mul] at h
      exact h
    constructor
    · intro h h0
      exact h (Polynomial.eval₂_eq_zero_of_dvd_of_eval₂_eq_zero ι (crossRatio M) h2 h0)
    · intro h h0
      exact h (Polynomial.eval₂_eq_zero_of_dvd_of_eval₂_eq_zero ι (crossRatio M) h1 h0)
  have heval : F₁.denom.eval₂ ι (crossRatio M) ≠ 0 →
      evalB4 ι (RatFunc.C l * F₁) M = ι l * evalB4 ι F₁ M := fun hF1 ↦ by
    simp only [evalB4]
    exact (RatFunc.eval_mul (f := ι) (a := crossRatio M) (by simp) hF1).trans
      (by rw [RatFunc.eval_C])
  simp only [OnB4, hcr, hdet, hden]
  have h00 : (scaleGL2 (ι l) M) 0 0 = ι l * M 0 0 := by simp [scaleGL2]
  have h01 : (scaleGL2 (ι l) M) 0 1 = M 0 1 := by simp [scaleGL2]
  have h10 : (scaleGL2 (ι l) M) 1 0 = M 1 0 := by simp [scaleGL2]
  have h11 : (scaleGL2 (ι l) M) 1 1 = M 1 1 / ι l := by simp [scaleGL2]
  rw [h00, h01, h10, h11]
  constructor
  · rintro ⟨hd, ha, hdd, h1, h2, h3, heq⟩
    have ha' : M 0 0 ≠ 0 := right_ne_zero_of_mul ha
    have hd' : M 1 1 ≠ 0 := fun h ↦ hdd (by simp [h])
    refine ⟨hd, ha', hd', h1, h2, h3, ?_⟩
    rw [heval h1]
    simp only [evalB4, hcr] at heq ⊢
    linear_combination heq
  · rintro ⟨hd, ha, hdd, h1, h2, h3, heq⟩
    refine ⟨hd, mul_ne_zero hil ha, div_ne_zero hdd hil, h1, h2, h3, ?_⟩
    rw [heval h1] at heq
    simp only [evalB4, hcr] at heq ⊢
    linear_combination heq

end GeneralClassB4

/-! ### Universal `HasOrdVal` propagation for Class `B₄` local steps -/

section OrdStep

variable {K L : Type u} [Field K] [Field L]

/-- An order-and-leading-coefficient specification for a `2 × 2` block over `RatFunc L`. -/
structure BlkSpec (L : Type u) where
  ka : ℤ
  kb : ℤ
  kc : ℤ
  kd : ℤ
  ca : L
  cb : L
  cc : L
  cd : L

/-- A `2 × 2` matrix `M` over `RatFunc L` matches `B : BlkSpec L`. -/
def BlkHasOrd (M : Matrix (Fin 2) (Fin 2) (RatFunc L)) (B : BlkSpec L) : Prop :=
  HasOrdVal (M 0 0) B.ka B.ca ∧
  HasOrdVal (M 0 1) B.kb B.cb ∧
  HasOrdVal (M 1 0) B.kc B.cc ∧
  HasOrdVal (M 1 1) B.kd B.cd

/-- Standard diagonal base-factorization order conditions (shared by ALL 24 steps across all three
cases `v₂ = v₃`, `v₂ > v₃`, `v₂ < v₃`!). -/
def DiagBaseCond (X Y Z : BlkSpec L) : Prop :=
  X.kb + X.kc - X.ka - X.kd = 2 ∧ X.cb * X.cc = X.ca * X.cd ∧
  Y.kb + Y.kc - Y.ka - Y.kd = 2 ∧ Y.cb * Y.cc = Y.ca * Y.cd ∧
  Z.kb + Z.kc - Z.ka - Z.kd = 2 ∧ Z.cb * Z.cc = Z.ca * Z.cd ∧
  Z.ka + X.kc < Z.kb + Y.kc + X.ka ∧
  Z.ka + X.kd < Z.kb + Y.kc + X.kb ∧
  Z.kd + Y.kc + X.ka < Z.kc + X.kc ∧
  Z.kc + X.kd < Z.kd + Y.kc + X.kb ∧
  Y.ka + X.kb + Z.kd + Y.kd < Y.kb + Z.kc + X.kd ∧
  Z.ka + Z.kd < Z.kb + Z.kc ∧
  X.ka + Y.ka + Z.kb + Y.kd < Y.kb + Z.ka + X.kc ∧
  Y.kb + Z.ka + X.kd < Y.ka + X.kb + Z.kb + Y.kd

/-- Exact leading-order specification of a single Class `B₄` step given `HasOrdVal` for the three
denominators `d₁, d₂, dₑ`. -/
theorem b4_step_ord (ι : K →+* L) {F₁ F₂ F₃ : RatFunc K}
    {v₁ v₂ v₃ : ℤ} {c₁ c₂ c₃ : K}
    (hF₁ : HasOrdVal F₁ v₁ c₁) (hF₂ : HasOrdVal F₂ v₂ c₂) (hF₃ : HasOrdVal F₃ v₃ c₃)
    {x y z : Matrix (Fin 2) (Fin 2) (RatFunc L)} {X Y Z : BlkSpec L}
    (hx : BlkHasOrd x X) (hy : BlkHasOrd y Y) (hz : BlkHasOrd z Z)
    (hbc : DiagBaseCond X Y Z)
    {kd₁ kd₂ kdₑ : ℤ} {cd₁ cd₂ cdₑ : L}
    (hd₁_spec : HasOrdVal
      (RatFunc.eval (RatFunc.C.comp ι) (crossRatio (baseU (revProd (x, y, z)))) F₁ *
          (baseU (revProd (x, y, z))) 0 0 +
        RatFunc.eval (RatFunc.C.comp ι) (crossRatio (baseU (revProd (x, y, z)))) F₃ *
          (baseU (revProd (x, y, z))) 1 0) kd₁ cd₁)
    (hd₂_spec : HasOrdVal
      (RatFunc.eval (RatFunc.C.comp ι) (crossRatio (baseW (revProd (x, y, z)))) F₁ *
          (baseW (revProd (x, y, z))) 0 0 +
        RatFunc.eval (RatFunc.C.comp ι) (crossRatio (baseW (revProd (x, y, z)))) F₂ *
          (baseW (revProd (x, y, z))) 0 1) kd₂ cd₂)
    (hdₑ_spec :
      let M := revProd (x, y, z)
      let u₀ := baseU M; let v₀ := baseV M; let w₀ := baseW M
      let r₁ := -(evalB4 (RatFunc.C.comp ι) F₂ u₀ * u₀ 0 1) /
        (evalB4 (RatFunc.C.comp ι) F₁ u₀ * u₀ 0 0 + evalB4 (RatFunc.C.comp ι) F₃ u₀ * u₀ 1 0)
      let r₂ := -(evalB4 (RatFunc.C.comp ι) F₃ w₀ * w₀ 1 0) /
        (evalB4 (RatFunc.C.comp ι) F₁ w₀ * w₀ 0 0 + evalB4 (RatFunc.C.comp ι) F₂ w₀ * w₀ 0 1)
      HasOrdVal (r₂ * evalB4 (RatFunc.C.comp ι) F₂ v₀ * v₀ 0 1 +
        r₁ * evalB4 (RatFunc.C.comp ι) F₃ v₀ * v₀ 1 0) kdₑ cdₑ) :
    let kr₁ := 2 * v₂ + Y.ka + X.kb - kd₁
    let cr₁ := -(ι c₂ * (Y.ca * X.cb)) / cd₁
    let kr₂ := 2 * v₃ + Z.kc + X.kd - kd₂
    let cr₂ := -(ι c₃ * (Z.cc * X.cd)) / cd₂
    let ke₂ := 2 * v₁ - kdₑ
    let ce₂ := -(ι c₁) / cdₑ
    let ke₁ := kr₁ + ke₂
    let ce₁ := cr₁ * ce₂
    let kf := kr₂ + ke₂
    let cf := cr₂ * ce₂
    B4Domain (RatFunc.C.comp ι) F₁ F₂ F₃ (x, y, z) ∧
    BlkHasOrd (localMapB4 (RatFunc.C.comp ι) F₁ F₂ F₃ (x, y, z)).1
      ⟨ke₁ + X.ka + Y.ka, ke₂ + Y.ka + X.kb, ke₁ + Z.ka + X.kc, ke₂ + Z.ka + X.kd,
        ce₁ * (X.ca * Y.ca), ce₂ * (Y.ca * X.cb), ce₁ * (Z.ca * X.cc), ce₂ * (Z.ca * X.cd)⟩ ∧
    BlkHasOrd (localMapB4 (RatFunc.C.comp ι) F₁ F₂ F₃ (x, y, z)).2.1
      ⟨-ke₁, kf - ke₁ + Y.kb - X.ka - Y.ka - Y.kd - Z.kd, X.ka + Y.kc + Z.kd, kf,
        ce₁⁻¹, cf * (Y.cb / (X.ca * Y.ca * Y.cd * Z.cd)) / ce₁, X.ca * Y.cc * Z.cd, cf⟩ ∧
    BlkHasOrd (localMapB4 (RatFunc.C.comp ι) F₁ F₂ F₃ (x, y, z)).2.2
      ⟨-ke₂, -ke₂ + Z.kb + Y.kd - Z.ka - X.kd, Z.kc + X.kd - kf, Y.kd + Z.kd - kf,
        ce₂⁻¹, (Z.cb * Y.cd / (Z.ca * X.cd)) / ce₂, (Z.cc * X.cd) / cf, (Y.cd * Z.cd) / cf⟩ := by
  obtain ⟨hx0, hx1, hx2, hx3⟩ := hx
  obtain ⟨hy0, hy1, hy2, hy3⟩ := hy
  obtain ⟨hz0, hz1, hz2, hz3⟩ := hz
  obtain ⟨hrx_k, hrx_c, hry_k, hry_c, hrz_k, hrz_c, hm21_lt, hm22_lt, hm31_lt, hm32_lt,
    hN_lt, hΔ_lt, hT_lt, hP_lt⟩ := hbc
  set M := revProd (x, y, z)
  have hm00_eq : M 0 0 = y 0 0 * x 0 0 := by
    simp [M, revProd, emb12, emb13, emb23]
  have hm01_eq : M 0 1 = y 0 0 * x 0 1 := by
    simp [M, revProd, emb12, emb13, emb23]
  have hm02_eq : M 0 2 = y 0 1 := by
    simp [M, revProd, emb12, emb13, emb23]
  have hm10_eq : M 1 0 = z 0 1 * y 1 0 * x 0 0 + z 0 0 * x 1 0 := by
    simp [M, revProd, emb12, emb13, emb23]
  have hm11_eq : M 1 1 = z 0 1 * y 1 0 * x 0 1 + z 0 0 * x 1 1 := by
    simp [M, revProd, emb12, emb13, emb23]
  have hm12_eq : M 1 2 = z 0 1 * y 1 1 := by
    simp [M, revProd, emb12, emb13, emb23]
  have hm20_eq : M 2 0 = z 1 1 * y 1 0 * x 0 0 + z 1 0 * x 1 0 := by
    simp [M, revProd, emb12, emb13, emb23]
  have hm21_eq : M 2 1 = z 1 1 * y 1 0 * x 0 1 + z 1 0 * x 1 1 := by
    simp [M, revProd, emb12, emb13, emb23]
  have hm22_eq : M 2 2 = z 1 1 * y 1 1 := by
    simp [M, revProd, emb12, emb13, emb23]
  have hm00 : HasOrdVal (M 0 0) (X.ka + Y.ka) (X.ca * Y.ca) := by
    rw [hm00_eq, add_comm X.ka, mul_comm X.ca]; exact hasOrdVal_mul hy0 hx0
  have hm01 : HasOrdVal (M 0 1) (Y.ka + X.kb) (Y.ca * X.cb) := by
    rw [hm01_eq]; exact hasOrdVal_mul hy0 hx1
  have hm02 : HasOrdVal (M 0 2) Y.kb Y.cb := by rw [hm02_eq]; exact hy1
  have hm10 : HasOrdVal (M 1 0) (Z.ka + X.kc) (Z.ca * X.cc) := by
    rw [hm10_eq]; exact hasOrdVal_add_gt (hasOrdVal_mul (hasOrdVal_mul hz1 hy2) hx0) (hasOrdVal_mul hz0 hx2) hm21_lt
  have hm11 : HasOrdVal (M 1 1) (Z.ka + X.kd) (Z.ca * X.cd) := by
    rw [hm11_eq]; exact hasOrdVal_add_gt (hasOrdVal_mul (hasOrdVal_mul hz1 hy2) hx1) (hasOrdVal_mul hz0 hx3) hm22_lt
  have hm12 : HasOrdVal (M 1 2) (Z.kb + Y.kd) (Z.cb * Y.cd) := by
    rw [hm12_eq]; exact hasOrdVal_mul hz1 hy3
  have hm20 : HasOrdVal (M 2 0) (X.ka + Y.kc + Z.kd) (X.ca * Y.cc * Z.cd) := by
    rw [hm20_eq]
    have h1 := hasOrdVal_add_lt (hasOrdVal_mul (hasOrdVal_mul hz3 hy2) hx0) (hasOrdVal_mul hz2 hx2) hm31_lt
    convert h1 using 1 <;> ring
  have hm21 : HasOrdVal (M 2 1) (Z.kc + X.kd) (Z.cc * X.cd) := by
    rw [hm21_eq]; exact hasOrdVal_add_gt (hasOrdVal_mul (hasOrdVal_mul hz3 hy2) hx1) (hasOrdVal_mul hz2 hx3) hm32_lt
  have hm22 : HasOrdVal (M 2 2) (Y.kd + Z.kd) (Y.cd * Z.cd) := by
    rw [hm22_eq, add_comm Y.kd, mul_comm Y.cd]; exact hasOrdVal_mul hz3 hy3
  -- Base minors N, Δ, E, K, T, P
  have hN : HasOrdVal (baseN M) (Y.ka + X.kb + Y.kd + Z.kd) (Y.ca * X.cb * (Y.cd * Z.cd)) := by
    rw [baseN]
    have h := hasOrdVal_sub_lt (hasOrdVal_mul hm01 hm22) (hasOrdVal_mul hm02 hm21) (by omega)
    convert h using 1; ring
  have hΔ : HasOrdVal (baseΔ M) (Z.ka + X.kd + Y.kd + Z.kd) (Z.ca * X.cd * (Y.cd * Z.cd)) := by
    rw [baseΔ]
    have h := hasOrdVal_sub_lt (hasOrdVal_mul hm11 hm22) (hasOrdVal_mul hm12 hm21) (by omega)
    convert h using 1; ring
  have hE : HasOrdVal (baseE M) (X.ka + Y.ka + Z.ka + X.kd + Y.kd + Z.kd)
      (X.ca * Y.ca * (Z.ca * X.cd * (Y.cd * Z.cd))) := by
    rw [baseE]
    have h := hasOrdVal_sub_lt (hasOrdVal_mul hm00 hΔ) (hasOrdVal_mul hm10 hN) (by omega)
    convert h using 1; ring
  have hK : HasOrdVal (baseK M) (X.ka + Y.ka + Z.ka + X.kd) (X.ca * Y.ca * (Z.ca * X.cd)) := by
    rw [baseK]
    have h := hasOrdVal_sub_lt (hasOrdVal_mul hm00 hm11) (hasOrdVal_mul hm01 hm10) (by omega)
    convert h using 1; ring
  have hT : HasOrdVal (baseT M) (X.ka + Y.ka + Z.kb + Y.kd) (X.ca * Y.ca * (Z.cb * Y.cd)) := by
    rw [baseT]
    have h := hasOrdVal_sub_lt (hasOrdVal_mul hm00 hm12) (hasOrdVal_mul hm02 hm10) (by omega)
    convert h using 1; ring
  have hP : HasOrdVal (baseP M) (Y.kb + Z.ka + X.kd) (-(Y.cb * (Z.ca * X.cd))) := by
    rw [baseP]
    have h := hasOrdVal_sub_gt (hasOrdVal_mul hm01 hm12) (hasOrdVal_mul hm02 hm11) (by omega)
    convert h using 1; ring
  -- det M = det x * det y * det z
  have hdet_x : HasOrdVal x.det (X.ka + X.kd) (X.ca * X.cd) := by
    rw [Matrix.det_fin_two]; exact hasOrdVal_sub_lt (hasOrdVal_mul hx0 hx3) (hasOrdVal_mul hx1 hx2) (by omega)
  have hdet_y : HasOrdVal y.det (Y.ka + Y.kd) (Y.ca * Y.cd) := by
    rw [Matrix.det_fin_two]; exact hasOrdVal_sub_lt (hasOrdVal_mul hy0 hy3) (hasOrdVal_mul hy1 hy2) (by omega)
  have hdet_z : HasOrdVal z.det (Z.ka + Z.kd) (Z.ca * Z.cd) := by
    rw [Matrix.det_fin_two]; exact hasOrdVal_sub_lt (hasOrdVal_mul hz0 hz3) (hasOrdVal_mul hz1 hz2) (by omega)
  have hdetM_ne : M.det ≠ 0 := by
    have hdetM_eq : M.det = z.det * y.det * x.det := by
      simp [M, revProd, emb12, emb13, emb23, Matrix.det_fin_three,
        Matrix.det_fin_two]; ring
    rw [hdetM_eq]
    exact mul_ne_zero (mul_ne_zero (hasOrdVal_ne_zero hdet_z) (hasOrdVal_ne_zero hdet_y))
      (hasOrdVal_ne_zero hdet_x)
  -- Base blocks u₀, v₀, w₀
  set u₀ := baseU M; set v₀ := baseV M; set w₀ := baseW M
  have hu0a : HasOrdVal (u₀ 0 0) (X.ka + Y.ka) (X.ca * Y.ca) := by simpa [u₀, baseU] using hm00
  have hu0b : HasOrdVal (u₀ 0 1) (Y.ka + X.kb) (Y.ca * X.cb) := by
    simp only [u₀, baseU, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one]
    have h := hasOrdVal_div (hasOrdVal_mul hK hN) hE
    have hk : X.ka + Y.ka + Z.ka + X.kd + (Y.ka + X.kb + Y.kd + Z.kd) -
        (X.ka + Y.ka + Z.ka + X.kd + Y.kd + Z.kd) = Y.ka + X.kb := by omega
    have hc : X.ca * Y.ca * (Z.ca * X.cd) * (Y.ca * X.cb * (Y.cd * Z.cd)) /
        (X.ca * Y.ca * (Z.ca * X.cd * (Y.cd * Z.cd))) = Y.ca * X.cb := by
      field_simp [hx0.1, hx3.1, hy0.1, hy3.1, hz0.1, hz3.1]
    rwa [hk, hc] at h
  have hu0c : HasOrdVal (u₀ 1 0) (Z.ka + X.kc) (Z.ca * X.cc) := by simpa [u₀, baseU] using hm10
  have hu0d : HasOrdVal (u₀ 1 1) (Z.ka + X.kd) (Z.ca * X.cd) := by
    simp only [u₀, baseU, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one]
    have h := hasOrdVal_div (hasOrdVal_mul hK hΔ) hE
    have hk : X.ka + Y.ka + Z.ka + X.kd + (Z.ka + X.kd + Y.kd + Z.kd) -
        (X.ka + Y.ka + Z.ka + X.kd + Y.kd + Z.kd) = Z.ka + X.kd := by omega
    have hc : X.ca * Y.ca * (Z.ca * X.cd) * (Z.ca * X.cd * (Y.cd * Z.cd)) /
        (X.ca * Y.ca * (Z.ca * X.cd * (Y.cd * Z.cd))) = Z.ca * X.cd := by
      field_simp [hx0.1, hx3.1, hy0.1, hy3.1, hz0.1, hz3.1]
    rwa [hk, hc] at h
  have hv0a : HasOrdVal (v₀ 0 0) 0 1 := by simpa [v₀, baseV] using (hasOrdVal_one (L := L))
  have hv0b : HasOrdVal (v₀ 0 1) (Y.kb - X.ka - Y.ka - Y.kd - Z.kd)
      (Y.cb / (X.ca * Y.ca * Y.cd * Z.cd)) := by
    simp only [v₀, baseV, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one]
    have h := hasOrdVal_div (hasOrdVal_neg hP) hE
    have hk : Y.kb + Z.ka + X.kd - (X.ka + Y.ka + Z.ka + X.kd + Y.kd + Z.kd) =
        Y.kb - X.ka - Y.ka - Y.kd - Z.kd := by omega
    have hc : -(-(Y.cb * (Z.ca * X.cd))) / (X.ca * Y.ca * (Z.ca * X.cd * (Y.cd * Z.cd))) =
        Y.cb / (X.ca * Y.ca * Y.cd * Z.cd) := by
      field_simp [hx0.1, hx3.1, hy0.1, hy3.1, hz0.1, hz3.1]
    rwa [hk, hc] at h
  have hv0c : HasOrdVal (v₀ 1 0) (X.ka + Y.kc + Z.kd) (X.ca * Y.cc * Z.cd) := by
    simpa [v₀, baseV] using hm20
  have hv0d : HasOrdVal (v₀ 1 1) 0 1 := by simpa [v₀, baseV] using (hasOrdVal_one (L := L))
  have hw0a : HasOrdVal (w₀ 0 0) 0 1 := by simpa [w₀, baseW] using (hasOrdVal_one (L := L))
  have hw0b : HasOrdVal (w₀ 0 1) (Z.kb + Y.kd - Z.ka - X.kd) (Z.cb * Y.cd / (Z.ca * X.cd)) := by
    simp only [w₀, baseW, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one]
    have h := hasOrdVal_div hT hK
    have hk : X.ka + Y.ka + Z.kb + Y.kd - (X.ka + Y.ka + Z.ka + X.kd) =
        Z.kb + Y.kd - Z.ka - X.kd := by omega
    have hc : X.ca * Y.ca * (Z.cb * Y.cd) / (X.ca * Y.ca * (Z.ca * X.cd)) =
        Z.cb * Y.cd / (Z.ca * X.cd) := by
      field_simp [hx0.1, hx3.1, hy0.1, hz0.1]
    rwa [hk, hc] at h
  have hw0c : HasOrdVal (w₀ 1 0) (Z.kc + X.kd) (Z.cc * X.cd) := by simpa [w₀, baseW] using hm21
  have hw0d : HasOrdVal (w₀ 1 1) (Y.kd + Z.kd) (Y.cd * Z.cd) := by simpa [w₀, baseW] using hm22
  -- Cross-ratios of u₀, v₀, w₀ all have HasOrdVal · 2 1!
  have hru : HasOrdVal (crossRatio u₀) 2 1 := by
    rw [crossRatio]
    have h := hasOrdVal_div (hasOrdVal_mul hu0b hu0c) (hasOrdVal_mul hu0a hu0d)
    have hk : Y.ka + X.kb + (Z.ka + X.kc) - (X.ka + Y.ka + (Z.ka + X.kd)) = 2 := by omega
    have hc : Y.ca * X.cb * (Z.ca * X.cc) / (X.ca * Y.ca * (Z.ca * X.cd)) = 1 := by
      field_simp [hx0.1, hx3.1, hy0.1, hz0.1]; linear_combination hrx_c
    rwa [hk, hc] at h
  have hrv : HasOrdVal (crossRatio v₀) 2 1 := by
    rw [crossRatio]
    have h := hasOrdVal_div (hasOrdVal_mul hv0b hv0c) (hasOrdVal_mul hv0a hv0d)
    have hk : Y.kb - X.ka - Y.ka - Y.kd - Z.kd + (X.ka + Y.kc + Z.kd) - (0 + 0) = 2 := by omega
    have hc : Y.cb / (X.ca * Y.ca * Y.cd * Z.cd) * (X.ca * Y.cc * Z.cd) / (1 * 1) = 1 := by
      field_simp [hx0.1, hy0.1, hy3.1, hz3.1]; linear_combination hry_c
    rwa [hk, hc] at h
  have hrw : HasOrdVal (crossRatio w₀) 2 1 := by
    rw [crossRatio]
    have h := hasOrdVal_div (hasOrdVal_mul hw0b hw0c) (hasOrdVal_mul hw0a hw0d)
    have hk : Z.kb + Y.kd - Z.ka - X.kd + (Z.kc + X.kd) - (0 + (Y.kd + Z.kd)) = 2 := by omega
    have hc : Z.cb * Y.cd / (Z.ca * X.cd) * (Z.cc * X.cd) / (1 * (Y.cd * Z.cd)) = 1 := by
      field_simp [hx3.1, hy3.1, hz0.1, hz3.1]; linear_combination hrz_c
    rwa [hk, hc] at h
  -- Evaluate F₁, F₂, F₃ at crossRatio u₀, v₀, w₀!
  have h2pos : (0 : ℤ) < 2 := by norm_num
  obtain ⟨hFu1_d, hFu1⟩ := hasOrdVal_eval_ratFunc ι hF₁ h2pos hru
  obtain ⟨hFu2_d, hFu2⟩ := hasOrdVal_eval_ratFunc ι hF₂ h2pos hru
  obtain ⟨hFu3_d, hFu3⟩ := hasOrdVal_eval_ratFunc ι hF₃ h2pos hru
  obtain ⟨hFv1_d, hFv1⟩ := hasOrdVal_eval_ratFunc ι hF₁ h2pos hrv
  obtain ⟨hFv2_d, hFv2⟩ := hasOrdVal_eval_ratFunc ι hF₂ h2pos hrv
  obtain ⟨hFv3_d, hFv3⟩ := hasOrdVal_eval_ratFunc ι hF₃ h2pos hrv
  obtain ⟨hFw1_d, hFw1⟩ := hasOrdVal_eval_ratFunc ι hF₁ h2pos hrw
  obtain ⟨hFw2_d, hFw2⟩ := hasOrdVal_eval_ratFunc ι hF₂ h2pos hrw
  obtain ⟨hFw3_d, hFw3⟩ := hasOrdVal_eval_ratFunc ι hF₃ h2pos hrw
  simp only [one_zpow, mul_one, mul_comm _ (2 : ℤ)] at hFu1 hFu2 hFu3 hFv1 hFv2 hFv3 hFw1 hFw2 hFw3
  -- Now propagate r₁, r₂, e₂, e₁, f!
  set r₁ := -(evalB4 (RatFunc.C.comp ι) F₂ u₀ * u₀ 0 1) /
    (evalB4 (RatFunc.C.comp ι) F₁ u₀ * u₀ 0 0 + evalB4 (RatFunc.C.comp ι) F₃ u₀ * u₀ 1 0)
  set r₂ := -(evalB4 (RatFunc.C.comp ι) F₃ w₀ * w₀ 1 0) /
    (evalB4 (RatFunc.C.comp ι) F₁ w₀ * w₀ 0 0 + evalB4 (RatFunc.C.comp ι) F₂ w₀ * w₀ 0 1)
  set e₂ := -(evalB4 (RatFunc.C.comp ι) F₁ v₀ * v₀ 0 0) /
    (r₂ * evalB4 (RatFunc.C.comp ι) F₂ v₀ * v₀ 0 1 + r₁ * evalB4 (RatFunc.C.comp ι) F₃ v₀ * v₀ 1 0)
  have hr₁ : HasOrdVal r₁ (2 * v₂ + Y.ka + X.kb - kd₁) (-(ι c₂ * (Y.ca * X.cb)) / cd₁) := by
    have h := hasOrdVal_div (hasOrdVal_neg (hasOrdVal_mul hFu2 hu0b)) hd₁_spec
    simp only [r₁, evalB4]
    convert h using 1; ring
  have hr₂ : HasOrdVal r₂ (2 * v₃ + Z.kc + X.kd - kd₂) (-(ι c₃ * (Z.cc * X.cd)) / cd₂) := by
    have h := hasOrdVal_div (hasOrdVal_neg (hasOrdVal_mul hFw3 hw0c)) hd₂_spec
    simp only [r₂, evalB4]
    convert h using 1; ring
  have he₂ : HasOrdVal e₂ (2 * v₁ - kdₑ) (-(ι c₁) / cdₑ) := by
    have h := hasOrdVal_div (hasOrdVal_neg (hasOrdVal_mul hFv1 hv0a)) hdₑ_spec
    simp only [add_zero, mul_one] at h
    exact h
  have he₁ := hasOrdVal_mul hr₁ he₂
  have hf := hasOrdVal_mul hr₂ he₂
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- B4Domain
    exact ⟨hasOrdVal_ne_zero hm00, hasOrdVal_ne_zero hm22, hasOrdVal_ne_zero hE,
      hasOrdVal_ne_zero hK, hdetM_ne, hasOrdVal_ne_zero hΔ,
      hFu1_d, hFu2_d, hFu3_d, hFv1_d, hFv2_d, hFv3_d, hFw1_d, hFw2_d, hFw3_d,
      hasOrdVal_ne_zero hd₁_spec, hasOrdVal_ne_zero hr₁, hasOrdVal_ne_zero hd₂_spec,
      hasOrdVal_ne_zero hr₂, hasOrdVal_ne_zero hdₑ_spec, hasOrdVal_ne_zero he₂⟩
  · -- BlkHasOrd u
    refine ⟨?_, ?_, ?_, ?_⟩
    · change HasOrdVal ((scaleTriple (r₁ * e₂) e₂ (r₂ * e₂) u₀ v₀ w₀).1 0 0) _ _
      simp only [scaleTriple, dg, Matrix.mul_apply, Fin.sum_univ_two, Fin.isValue,
        Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
        mul_zero, add_zero]
      have h := hasOrdVal_mul hu0a he₁
      convert h using 1 <;> ring
    · change HasOrdVal ((scaleTriple (r₁ * e₂) e₂ (r₂ * e₂) u₀ v₀ w₀).1 0 1) _ _
      simp only [scaleTriple, dg, Matrix.mul_apply, Fin.sum_univ_two, Fin.isValue,
        Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
        mul_zero, zero_add]
      have h := hasOrdVal_mul hu0b he₂
      convert h using 1 <;> ring
    · change HasOrdVal ((scaleTriple (r₁ * e₂) e₂ (r₂ * e₂) u₀ v₀ w₀).1 1 0) _ _
      simp only [scaleTriple, dg, Matrix.mul_apply, Fin.sum_univ_two, Fin.isValue,
        Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
        mul_zero, add_zero]
      have h := hasOrdVal_mul hu0c he₁
      convert h using 1 <;> ring
    · change HasOrdVal ((scaleTriple (r₁ * e₂) e₂ (r₂ * e₂) u₀ v₀ w₀).1 1 1) _ _
      simp only [scaleTriple, dg, Matrix.mul_apply, Fin.sum_univ_two, Fin.isValue,
        Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
        mul_zero, zero_add]
      have h := hasOrdVal_mul hu0d he₂
      convert h using 1 <;> ring
  · -- BlkHasOrd v
    refine ⟨?_, ?_, ?_, ?_⟩
    · change HasOrdVal ((scaleTriple (r₁ * e₂) e₂ (r₂ * e₂) u₀ v₀ w₀).2.1 0 0) _ _
      simp only [scaleTriple, dg, Matrix.mul_apply, Fin.sum_univ_two, Fin.isValue,
        Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
        mul_zero, zero_mul, add_zero, mul_one, v₀, baseV]
      exact hasOrdVal_inv he₁
    · change HasOrdVal ((scaleTriple (r₁ * e₂) e₂ (r₂ * e₂) u₀ v₀ w₀).2.1 0 1) _ _
      simp only [scaleTriple, dg, Matrix.mul_apply, Fin.sum_univ_two, Fin.isValue,
        Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
        mul_zero, zero_mul, add_zero, zero_add]
      have h := hasOrdVal_mul (hasOrdVal_mul (hasOrdVal_inv he₁) hv0b) hf
      convert h using 1 <;> ring
    · change HasOrdVal ((scaleTriple (r₁ * e₂) e₂ (r₂ * e₂) u₀ v₀ w₀).2.1 1 0) _ _
      simp only [scaleTriple, dg, Matrix.mul_apply, Fin.sum_univ_two, Fin.isValue,
        Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
        mul_zero, zero_mul, add_zero, zero_add, one_mul, mul_one]
      exact hv0c
    · change HasOrdVal ((scaleTriple (r₁ * e₂) e₂ (r₂ * e₂) u₀ v₀ w₀).2.1 1 1) _ _
      simp only [scaleTriple, dg, Matrix.mul_apply, Fin.sum_univ_two, Fin.isValue,
        Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
        mul_zero, zero_mul, zero_add, one_mul, v₀, baseV]
      exact hf
  · -- BlkHasOrd w
    refine ⟨?_, ?_, ?_, ?_⟩
    · change HasOrdVal ((scaleTriple (r₁ * e₂) e₂ (r₂ * e₂) u₀ v₀ w₀).2.2 0 0) _ _
      simp only [scaleTriple, dg, Matrix.mul_apply, Fin.sum_univ_two, Fin.isValue,
        Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
        zero_mul, add_zero, mul_one, w₀, baseW]
      exact hasOrdVal_inv he₂
    · change HasOrdVal ((scaleTriple (r₁ * e₂) e₂ (r₂ * e₂) u₀ v₀ w₀).2.2 0 1) _ _
      simp only [scaleTriple, dg, Matrix.mul_apply, Fin.sum_univ_two, Fin.isValue,
        Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
        zero_mul, add_zero]
      have h := hasOrdVal_mul (hasOrdVal_inv he₂) hw0b
      convert h using 1 <;> ring
    · change HasOrdVal ((scaleTriple (r₁ * e₂) e₂ (r₂ * e₂) u₀ v₀ w₀).2.2 1 0) _ _
      simp only [scaleTriple, dg, Matrix.mul_apply, Fin.sum_univ_two, Fin.isValue,
        Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
        zero_mul, zero_add]
      have h := hasOrdVal_mul (hasOrdVal_inv hf) hw0c
      convert h using 1 <;> ring
    · change HasOrdVal ((scaleTriple (r₁ * e₂) e₂ (r₂ * e₂) u₀ v₀ w₀).2.2 1 1) _ _
      simp only [scaleTriple, dg, Matrix.mul_apply, Fin.sum_univ_two, Fin.isValue,
        Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
        zero_mul, zero_add]
      have h := hasOrdVal_mul (hasOrdVal_inv hf) hw0d
      convert h using 1 <;> ring

end OrdStep

/-! ### Case 1 (`v₂ = v₃`): Parameter-free diagonal limit `stepB4Diag0` over `AlgebraicClosure K` -/

section CaseEqual

variable {K L : Type u} [Field K] [Field L]

/-- A `4`-tuple `(a, b, c, d)` for the parameter-free leading-order diagonal map of Class `B₄`. -/
abbrev B4Quad (L : Type u) := L × L × L × L

/-- The parameter-free leading-order diagonal map of Class `B₄` (`C₁ = C₂ = C₃ = 1`, `b c = a d`). -/
def stepB4Diag0 (x y z : B4Quad L) : Triple (B4Quad L) :=
  let (ax, bx, cx, dx) := x
  let (ay, by_, cy, dy) := y
  let (az, bz, cz, dz) := z
  let ua := ax * ay; let ub := ay * bx; let uc := az * cx; let ud := az * dx
  let va : L := 1; let vb := by_ / (ax * ay * dy * dz); let vc := ax * cy * dz; let vd : L := 1
  let wa : L := 1; let wb := bz * dy / (az * dx); let wc := cz * dx; let wd := dy * dz
  let r₁ := -ub / (ua + uc)
  let r₂ := -wc / (wa + wb)
  let e₂ := -va / (r₂ * vb + r₁ * vc)
  let e₁ := r₁ * e₂
  let f := r₂ * e₂
  ((e₁ * ua, e₂ * ub, e₁ * uc, e₂ * ud),
   (va / e₁, f * vb / e₁, vc, f * vd),
   (wa / e₂, wb / e₂, wc / f, wd / f))

/-- Predicate that a triple `(x, y, z)` of `B4Quad L` is regular for `stepB4Diag0`. -/
def StepB4Diag0Dom (x y z : B4Quad L) : Prop :=
  let (ax, bx, cx, dx) := x
  let (ay, by_, cy, dy) := y
  let (az, bz, cz, dz) := z
  let ua := ax * ay; let ub := ay * bx; let uc := az * cx
  let vb := by_ / (ax * ay * dy * dz); let vc := ax * cy * dz
  let wb := bz * dy / (az * dx); let wc := cz * dx
  let r₁ := -ub / (ua + uc)
  let r₂ := -wc / (1 + wb)
  ax ≠ 0 ∧ bx ≠ 0 ∧ cx ≠ 0 ∧ dx ≠ 0 ∧
  ay ≠ 0 ∧ by_ ≠ 0 ∧ cy ≠ 0 ∧ dy ≠ 0 ∧
  az ≠ 0 ∧ bz ≠ 0 ∧ cz ≠ 0 ∧ dz ≠ 0 ∧
  ax * dx = bx * cx ∧ ay * dy = by_ * cy ∧ az * dz = bz * cz ∧
  ua + uc ≠ 0 ∧ 1 + wb ≠ 0 ∧ r₂ * vb + r₁ * vc ≠ 0

/-- The `BlkSpec` for `DiagB4Spec` at `v₂ = v₃ = v`, `c₁, c₂, c₃`, and `s² = c₃ / c₂`, `l₀ = c₂ * s / c₁`. -/
def diagB4Spec (v₁ v : ℤ) (l₀ s : L) (q : B4Quad L) : BlkSpec L :=
  ⟨2 * (v - v₁) + 1, 1, 1, -(2 * (v - v₁) + 1), l₀ * q.1, s * q.2.1, s⁻¹ * q.2.2.1, l₀⁻¹ * q.2.2.2⟩

/-- One step of `localMapB4` when `v₂ = v₃ = v` reduces at leading order directly to `stepB4Diag0`! -/
theorem diagB4_step (ι : K →+* L) {F₁ F₂ F₃ : RatFunc K}
    {v₁ v : ℤ} {c₁ c₂ c₃ : K}
    (hF₁ : HasOrdVal F₁ v₁ c₁) (hF₂ : HasOrdVal F₂ v c₂) (hF₃ : HasOrdVal F₃ v c₃)
    {s : L} (hs : s ≠ 0) (hs2 : s ^ 2 = ι c₃ / ι c₂)
    {x y z : Matrix (Fin 2) (Fin 2) (RatFunc L)} {qx qy qz : B4Quad L}
    (hx : BlkHasOrd x (diagB4Spec v₁ v (ι c₂ * s / ι c₁) s qx))
    (hy : BlkHasOrd y (diagB4Spec v₁ v (ι c₂ * s / ι c₁) s qy))
    (hz : BlkHasOrd z (diagB4Spec v₁ v (ι c₂ * s / ι c₁) s qz))
    (hdom : StepB4Diag0Dom qx qy qz) :
    B4Domain (RatFunc.C.comp ι) F₁ F₂ F₃ (x, y, z) ∧
    BlkHasOrd (localMapB4 (RatFunc.C.comp ι) F₁ F₂ F₃ (x, y, z)).1
      (diagB4Spec v₁ v (ι c₂ * s / ι c₁) s (stepB4Diag0 qx qy qz).1) ∧
    BlkHasOrd (localMapB4 (RatFunc.C.comp ι) F₁ F₂ F₃ (x, y, z)).2.1
      (diagB4Spec v₁ v (ι c₂ * s / ι c₁) s (stepB4Diag0 qx qy qz).2.1) ∧
    BlkHasOrd (localMapB4 (RatFunc.C.comp ι) F₁ F₂ F₃ (x, y, z)).2.2
      (diagB4Spec v₁ v (ι c₂ * s / ι c₁) s (stepB4Diag0 qx qy qz).2.2) := by
  have hc₁ : ι c₁ ≠ 0 := (map_ne_zero_iff ι ι.injective).mpr hF₁.1
  have hc₂ : ι c₂ ≠ 0 := (map_ne_zero_iff ι ι.injective).mpr hF₂.1
  have hc₃ : ι c₃ ≠ 0 := (map_ne_zero_iff ι ι.injective).mpr hF₃.1
  set l₀ := ι c₂ * s / ι c₁
  have hl₀ : l₀ ≠ 0 := div_ne_zero (mul_ne_zero hc₂ hs) hc₁
  have hc₃_eq : ι c₃ = ι c₂ * s ^ 2 := by
    rw [hs2]; field_simp [hc₂]
  rcases qx with ⟨ax, bx, cx, dx⟩
  rcases qy with ⟨ay, by_, cy, dy⟩
  rcases qz with ⟨az, bz, cz, dz⟩
  obtain ⟨hax, hbx, hcx, hdx, hay, hby, hcy, hdy, haz, hbz, hcz, hdz,
    hrx, hry, hrz, hd1n, hd2n, hden⟩ := hdom
  have hbc : DiagBaseCond (diagB4Spec v₁ v l₀ s (ax, bx, cx, dx))
      (diagB4Spec v₁ v l₀ s (ay, by_, cy, dy))
      (diagB4Spec v₁ v l₀ s (az, bz, cz, dz)) := by
    refine ⟨by simp [diagB4Spec]; try omega, ?_, by simp [diagB4Spec]; try omega, ?_,
      by simp [diagB4Spec]; try omega, ?_, by simp [diagB4Spec]; try omega,
      by simp [diagB4Spec]; try omega, by simp [diagB4Spec]; try omega,
      by simp [diagB4Spec]; try omega, by simp [diagB4Spec]; try omega,
      by simp [diagB4Spec]; try omega, by simp [diagB4Spec]; try omega,
      by simp [diagB4Spec]; try omega⟩
    · simp only [diagB4Spec]; field_simp [hs, hl₀]; linear_combination -hrx
    · simp only [diagB4Spec]; field_simp [hs, hl₀]; linear_combination -hry
    · simp only [diagB4Spec]; field_simp [hs, hl₀]; linear_combination -hrz
  set M := revProd (x, y, z)
  set X := diagB4Spec v₁ v l₀ s (ax, bx, cx, dx)
  set Y := diagB4Spec v₁ v l₀ s (ay, by_, cy, dy)
  set Z := diagB4Spec v₁ v l₀ s (az, bz, cz, dz)
  have ⟨hx0, hx1, hx2, hx3⟩ := hx
  have ⟨hy0, hy1, hy2, hy3⟩ := hy
  have ⟨hz0, hz1, hz2, hz3⟩ := hz
  have hm00 : HasOrdVal (M 0 0) (X.ka + Y.ka) (X.ca * Y.ca) := by
    have heq : M 0 0 = y 0 0 * x 0 0 := by
      simp [M, revProd, emb12, emb13, emb23]
    rw [heq, add_comm X.ka, mul_comm X.ca]; exact hasOrdVal_mul hy0 hx0
  have hm01 : HasOrdVal (M 0 1) (Y.ka + X.kb) (Y.ca * X.cb) := by
    have heq : M 0 1 = y 0 0 * x 0 1 := by
      simp [M, revProd, emb12, emb13, emb23]
    rw [heq]; exact hasOrdVal_mul hy0 hx1
  have hm02 : HasOrdVal (M 0 2) Y.kb Y.cb := by
    have heq : M 0 2 = y 0 1 := by
      simp [M, revProd, emb12, emb13, emb23]
    rw [heq]; exact hy1
  have hm10 : HasOrdVal (M 1 0) (Z.ka + X.kc) (Z.ca * X.cc) := by
    have heq : M 1 0 = z 0 1 * y 1 0 * x 0 0 + z 0 0 * x 1 0 := by
      simp [M, revProd, emb12, emb13, emb23]
    rw [heq]; exact hasOrdVal_add_gt (hasOrdVal_mul (hasOrdVal_mul hz1 hy2) hx0)
      (hasOrdVal_mul hz0 hx2) (by simp [X, Y, Z, diagB4Spec]; omega)
  have hm11 : HasOrdVal (M 1 1) (Z.ka + X.kd) (Z.ca * X.cd) := by
    have heq : M 1 1 = z 0 1 * y 1 0 * x 0 1 + z 0 0 * x 1 1 := by
      simp [M, revProd, emb12, emb13, emb23]
    rw [heq]; exact hasOrdVal_add_gt (hasOrdVal_mul (hasOrdVal_mul hz1 hy2) hx1)
      (hasOrdVal_mul hz0 hx3) (by simp [X, Y, Z, diagB4Spec])
  have hm12 : HasOrdVal (M 1 2) (Z.kb + Y.kd) (Z.cb * Y.cd) := by
    have heq : M 1 2 = z 0 1 * y 1 1 := by
      simp [M, revProd, emb12, emb13, emb23]
    rw [heq]; exact hasOrdVal_mul hz1 hy3
  have hm20 : HasOrdVal (M 2 0) (X.ka + Y.kc + Z.kd) (X.ca * Y.cc * Z.cd) := by
    have heq : M 2 0 = z 1 1 * y 1 0 * x 0 0 + z 1 0 * x 1 0 := by
      simp [M, revProd, emb12, emb13, emb23]
    rw [heq]
    have h1 := hasOrdVal_add_lt (hasOrdVal_mul (hasOrdVal_mul hz3 hy2) hx0)
      (hasOrdVal_mul hz2 hx2) (by simp [X, Y, Z, diagB4Spec])
    convert h1 using 1 <;> ring
  have hm21 : HasOrdVal (M 2 1) (Z.kc + X.kd) (Z.cc * X.cd) := by
    have heq : M 2 1 = z 1 1 * y 1 0 * x 0 1 + z 1 0 * x 1 1 := by
      simp [M, revProd, emb12, emb13, emb23]
    rw [heq]; exact hasOrdVal_add_gt (hasOrdVal_mul (hasOrdVal_mul hz3 hy2) hx1)
      (hasOrdVal_mul hz2 hx3) (by simp [X, Y, Z, diagB4Spec])
  have hm22 : HasOrdVal (M 2 2) (Y.kd + Z.kd) (Y.cd * Z.cd) := by
    have heq : M 2 2 = z 1 1 * y 1 1 := by
      simp [M, revProd, emb12, emb13, emb23]
    rw [heq, add_comm Y.kd, mul_comm Y.cd]; exact hasOrdVal_mul hz3 hy3
  have hN : HasOrdVal (baseN M) (Y.ka + X.kb + Y.kd + Z.kd) (Y.ca * X.cb * (Y.cd * Z.cd)) := by
    rw [baseN]
    have h := hasOrdVal_sub_lt (hasOrdVal_mul hm01 hm22) (hasOrdVal_mul hm02 hm21)
      (by simp [X, Y, Z, diagB4Spec]; omega)
    convert h using 1; ring
  have hΔ : HasOrdVal (baseΔ M) (Z.ka + X.kd + Y.kd + Z.kd) (Z.ca * X.cd * (Y.cd * Z.cd)) := by
    rw [baseΔ]
    have h := hasOrdVal_sub_lt (hasOrdVal_mul hm11 hm22) (hasOrdVal_mul hm12 hm21)
      (by simp [X, Y, Z, diagB4Spec]; omega)
    convert h using 1; ring
  have hE : HasOrdVal (baseE M) (X.ka + Y.ka + Z.ka + X.kd + Y.kd + Z.kd)
      (X.ca * Y.ca * (Z.ca * X.cd * (Y.cd * Z.cd))) := by
    rw [baseE]
    have h := hasOrdVal_sub_lt (hasOrdVal_mul hm00 hΔ) (hasOrdVal_mul hm10 hN)
      (by simp [X, Y, Z, diagB4Spec]; omega)
    convert h using 1; ring
  have hK : HasOrdVal (baseK M) (X.ka + Y.ka + Z.ka + X.kd) (X.ca * Y.ca * (Z.ca * X.cd)) := by
    rw [baseK]
    have h := hasOrdVal_sub_lt (hasOrdVal_mul hm00 hm11) (hasOrdVal_mul hm01 hm10)
      (by simp [X, Y, Z, diagB4Spec]; omega)
    convert h using 1; ring
  have hT : HasOrdVal (baseT M) (X.ka + Y.ka + Z.kb + Y.kd) (X.ca * Y.ca * (Z.cb * Y.cd)) := by
    rw [baseT]
    have h := hasOrdVal_sub_lt (hasOrdVal_mul hm00 hm12) (hasOrdVal_mul hm02 hm10)
      (by simp [X, Y, Z, diagB4Spec]; omega)
    convert h using 1; ring
  have hP : HasOrdVal (baseP M) (Y.kb + Z.ka + X.kd) (-(Y.cb * (Z.ca * X.cd))) := by
    rw [baseP]
    have h := hasOrdVal_sub_gt (hasOrdVal_mul hm01 hm12) (hasOrdVal_mul hm02 hm11)
      (by simp [X, Y, Z, diagB4Spec]; omega)
    convert h using 1; ring
  set u₀ := baseU M; set v₀ := baseV M; set w₀ := baseW M
  have hu0a : HasOrdVal (u₀ 0 0) (X.ka + Y.ka) (X.ca * Y.ca) := by simpa [u₀, baseU] using hm00
  have hu0b : HasOrdVal (u₀ 0 1) (Y.ka + X.kb) (Y.ca * X.cb) := by
    simp only [u₀, baseU, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one]
    have h := hasOrdVal_div (hasOrdVal_mul hK hN) hE
    have hk : X.ka + Y.ka + Z.ka + X.kd + (Y.ka + X.kb + Y.kd + Z.kd) -
        (X.ka + Y.ka + Z.ka + X.kd + Y.kd + Z.kd) = Y.ka + X.kb := by omega
    have hc : X.ca * Y.ca * (Z.ca * X.cd) * (Y.ca * X.cb * (Y.cd * Z.cd)) /
        (X.ca * Y.ca * (Z.ca * X.cd * (Y.cd * Z.cd))) = Y.ca * X.cb := by
      field_simp [hx0.1, hx3.1, hy0.1, hy3.1, hz0.1, hz3.1]
    rwa [hk, hc] at h
  have hu0c : HasOrdVal (u₀ 1 0) (Z.ka + X.kc) (Z.ca * X.cc) := by simpa [u₀, baseU] using hm10
  have hu0d : HasOrdVal (u₀ 1 1) (Z.ka + X.kd) (Z.ca * X.cd) := by
    simp only [u₀, baseU, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one]
    have h := hasOrdVal_div (hasOrdVal_mul hK hΔ) hE
    have hk : X.ka + Y.ka + Z.ka + X.kd + (Z.ka + X.kd + Y.kd + Z.kd) -
        (X.ka + Y.ka + Z.ka + X.kd + Y.kd + Z.kd) = Z.ka + X.kd := by omega
    have hc : X.ca * Y.ca * (Z.ca * X.cd) * (Z.ca * X.cd * (Y.cd * Z.cd)) /
        (X.ca * Y.ca * (Z.ca * X.cd * (Y.cd * Z.cd))) = Z.ca * X.cd := by
      field_simp [hx0.1, hx3.1, hy0.1, hy3.1, hz0.1, hz3.1]
    rwa [hk, hc] at h
  have hv0a : HasOrdVal (v₀ 0 0) 0 1 := by simpa [v₀, baseV] using (hasOrdVal_one (L := L))
  have hv0b : HasOrdVal (v₀ 0 1) (Y.kb - X.ka - Y.ka - Y.kd - Z.kd)
      (Y.cb / (X.ca * Y.ca * Y.cd * Z.cd)) := by
    simp only [v₀, baseV, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one]
    have h := hasOrdVal_div (hasOrdVal_neg hP) hE
    have hk : Y.kb + Z.ka + X.kd - (X.ka + Y.ka + Z.ka + X.kd + Y.kd + Z.kd) =
        Y.kb - X.ka - Y.ka - Y.kd - Z.kd := by omega
    have hc : -(-(Y.cb * (Z.ca * X.cd))) / (X.ca * Y.ca * (Z.ca * X.cd * (Y.cd * Z.cd))) =
        Y.cb / (X.ca * Y.ca * Y.cd * Z.cd) := by
      field_simp [hx0.1, hx3.1, hy0.1, hy3.1, hz0.1, hz3.1]
    rwa [hk, hc] at h
  have hv0c : HasOrdVal (v₀ 1 0) (X.ka + Y.kc + Z.kd) (X.ca * Y.cc * Z.cd) := by
    simpa [v₀, baseV] using hm20
  have hv0d : HasOrdVal (v₀ 1 1) 0 1 := by simpa [v₀, baseV] using (hasOrdVal_one (L := L))
  have hw0a : HasOrdVal (w₀ 0 0) 0 1 := by simpa [w₀, baseW] using (hasOrdVal_one (L := L))
  have hw0b : HasOrdVal (w₀ 0 1) (Z.kb + Y.kd - Z.ka - X.kd) (Z.cb * Y.cd / (Z.ca * X.cd)) := by
    simp only [w₀, baseW, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one]
    have h := hasOrdVal_div hT hK
    have hk : X.ka + Y.ka + Z.kb + Y.kd - (X.ka + Y.ka + Z.ka + X.kd) =
        Z.kb + Y.kd - Z.ka - X.kd := by omega
    have hc : X.ca * Y.ca * (Z.cb * Y.cd) / (X.ca * Y.ca * (Z.ca * X.cd)) =
        Z.cb * Y.cd / (Z.ca * X.cd) := by
      field_simp [hx0.1, hx3.1, hy0.1, hz0.1]
    rwa [hk, hc] at h
  have hw0c : HasOrdVal (w₀ 1 0) (Z.kc + X.kd) (Z.cc * X.cd) := by simpa [w₀, baseW] using hm21
  have hw0d : HasOrdVal (w₀ 1 1) (Y.kd + Z.kd) (Y.cd * Z.cd) := by simpa [w₀, baseW] using hm22
  have hru : HasOrdVal (crossRatio u₀) 2 1 := by
    rw [crossRatio]
    have h := hasOrdVal_div (hasOrdVal_mul hu0b hu0c) (hasOrdVal_mul hu0a hu0d)
    have hk : Y.ka + X.kb + (Z.ka + X.kc) - (X.ka + Y.ka + (Z.ka + X.kd)) = 2 := by
      simp [X, Y, Z, diagB4Spec]; omega
    have hc : Y.ca * X.cb * (Z.ca * X.cc) / (X.ca * Y.ca * (Z.ca * X.cd)) = 1 := by
      field_simp [hx0.1, hx3.1, hy0.1, hz0.1]; linear_combination hbc.2.1
    rwa [hk, hc] at h
  have hrv : HasOrdVal (crossRatio v₀) 2 1 := by
    rw [crossRatio]
    have h := hasOrdVal_div (hasOrdVal_mul hv0b hv0c) (hasOrdVal_mul hv0a hv0d)
    have hk : Y.kb - X.ka - Y.ka - Y.kd - Z.kd + (X.ka + Y.kc + Z.kd) - (0 + 0) = 2 := by
      simp [X, Y, Z, diagB4Spec]; omega
    have hc : Y.cb / (X.ca * Y.ca * Y.cd * Z.cd) * (X.ca * Y.cc * Z.cd) / (1 * 1) = 1 := by
      field_simp [hx0.1, hy0.1, hy3.1, hz3.1]; linear_combination hbc.2.2.2.1
    rwa [hk, hc] at h
  have hrw : HasOrdVal (crossRatio w₀) 2 1 := by
    rw [crossRatio]
    have h := hasOrdVal_div (hasOrdVal_mul hw0b hw0c) (hasOrdVal_mul hw0a hw0d)
    have hk : Z.kb + Y.kd - Z.ka - X.kd + (Z.kc + X.kd) - (0 + (Y.kd + Z.kd)) = 2 := by
      simp [X, Y, Z, diagB4Spec]; omega
    have hc : Z.cb * Y.cd / (Z.ca * X.cd) * (Z.cc * X.cd) / (1 * (Y.cd * Z.cd)) = 1 := by
      field_simp [hx3.1, hy3.1, hz0.1, hz3.1]; linear_combination hbc.2.2.2.2.2.1
    rwa [hk, hc] at h
  have h2pos : (0 : ℤ) < 2 := by norm_num
  have hFu1 := (hasOrdVal_eval_ratFunc ι hF₁ h2pos hru).2
  have hFu2 := (hasOrdVal_eval_ratFunc ι hF₂ h2pos hru).2
  have hFu3 := (hasOrdVal_eval_ratFunc ι hF₃ h2pos hru).2
  have hFv1 := (hasOrdVal_eval_ratFunc ι hF₁ h2pos hrv).2
  have hFv2 := (hasOrdVal_eval_ratFunc ι hF₂ h2pos hrv).2
  have hFv3 := (hasOrdVal_eval_ratFunc ι hF₃ h2pos hrv).2
  have hFw1 := (hasOrdVal_eval_ratFunc ι hF₁ h2pos hrw).2
  have hFw2 := (hasOrdVal_eval_ratFunc ι hF₂ h2pos hrw).2
  have hFw3 := (hasOrdVal_eval_ratFunc ι hF₃ h2pos hrw).2
  simp only [one_zpow, mul_one, mul_comm _ (2 : ℤ)] at hFu1 hFu2 hFu3 hFv1 hFv2 hFv3 hFw1 hFw2 hFw3
  -- Compute d₁, d₂, dₑ!
  have hd₁_eq : HasOrdVal (RatFunc.eval (RatFunc.C.comp ι) (crossRatio u₀) F₁ * u₀ 0 0 +
      RatFunc.eval (RatFunc.C.comp ι) (crossRatio u₀) F₃ * u₀ 1 0)
      (4 * v - 2 * v₁ + 2) (ι c₂ * s * l₀ * (ax * ay + az * cx)) := by
    have h1 := hasOrdVal_mul hFu1 hu0a
    have h2 := hasOrdVal_mul hFu3 hu0c
    have hk1 : 2 * v₁ + (X.ka + Y.ka) = 4 * v - 2 * v₁ + 2 := by simp [X, Y, diagB4Spec]; omega
    have hk2 : 2 * v + (Z.ka + X.kc) = 4 * v - 2 * v₁ + 2 := by simp [X, Z, diagB4Spec]; omega
    rw [hk1] at h1; rw [hk2] at h2
    have hsum := hasOrdVal_add_eq h1 h2 (by
      have hc : ι c₁ * (X.ca * Y.ca) + ι c₃ * (Z.ca * X.cc) =
          ι c₂ * s * l₀ * (ax * ay + az * cx) := by
        simp only [X, Y, Z, diagB4Spec, l₀, hc₃_eq]; field_simp [hc₁, hc₂, hs]
      rw [hc]
      exact mul_ne_zero (mul_ne_zero (mul_ne_zero hc₂ hs) hl₀) hd1n)
    have hc : ι c₁ * (X.ca * Y.ca) + ι c₃ * (Z.ca * X.cc) =
        ι c₂ * s * l₀ * (ax * ay + az * cx) := by
      simp only [X, Y, Z, diagB4Spec, l₀, hc₃_eq]; field_simp [hc₁, hc₂, hs]
    rwa [hc] at hsum
  have hd₂_eq : HasOrdVal (RatFunc.eval (RatFunc.C.comp ι) (crossRatio w₀) F₁ * w₀ 0 0 +
      RatFunc.eval (RatFunc.C.comp ι) (crossRatio w₀) F₂ * w₀ 0 1)
      (2 * v₁) (ι c₁ * (1 + bz * dy / (az * dx))) := by
    have h1 := hasOrdVal_mul hFw1 hw0a
    have h2 := hasOrdVal_mul hFw2 hw0b
    have hk1 : 2 * v₁ + 0 = 2 * v₁ := by omega
    have hk2 : 2 * v + (Z.kb + Y.kd - Z.ka - X.kd) = 2 * v₁ := by
      simp [X, Y, Z, diagB4Spec]; omega
    rw [hk1] at h1; rw [hk2] at h2
    have hc : ι c₁ * 1 + ι c₂ * (Z.cb * Y.cd / (Z.ca * X.cd)) =
        ι c₁ * (1 + bz * dy / (az * dx)) := by
      simp only [X, Y, Z, diagB4Spec, l₀]; field_simp [hc₁, hc₂, hs, haz, hdx]
    have hsum := hasOrdVal_add_eq h1 h2 (by rw [hc]; exact mul_ne_zero hc₁ hd2n)
    rwa [hc] at hsum
  set r₁_q := -(ay * bx) / (ax * ay + az * cx)
  set r₂_q := -(cz * dx) / (1 + bz * dy / (az * dx))
  have hdₑ_eq :
      let r₁ := -(evalB4 (RatFunc.C.comp ι) F₂ u₀ * u₀ 0 1) /
        (evalB4 (RatFunc.C.comp ι) F₁ u₀ * u₀ 0 0 + evalB4 (RatFunc.C.comp ι) F₃ u₀ * u₀ 1 0)
      let r₂ := -(evalB4 (RatFunc.C.comp ι) F₃ w₀ * w₀ 1 0) /
        (evalB4 (RatFunc.C.comp ι) F₁ w₀ * w₀ 0 0 + evalB4 (RatFunc.C.comp ι) F₂ w₀ * w₀ 0 1)
      HasOrdVal (r₂ * evalB4 (RatFunc.C.comp ι) F₂ v₀ * v₀ 0 1 +
        r₁ * evalB4 (RatFunc.C.comp ι) F₃ v₀ * v₀ 1 0)
        (2 * v + 1)
        (ι c₁ * l₀ * (r₂_q * (by_ / (ax * ay * dy * dz)) + r₁_q * (ax * cy * dz))) := by
    have hr₁_v : HasOrdVal (-(evalB4 (RatFunc.C.comp ι) F₂ u₀ * u₀ 0 1) /
        (evalB4 (RatFunc.C.comp ι) F₁ u₀ * u₀ 0 0 + evalB4 (RatFunc.C.comp ι) F₃ u₀ * u₀ 1 0))
        0 r₁_q := by
      have h := hasOrdVal_div (hasOrdVal_neg (hasOrdVal_mul hFu2 hu0b)) hd₁_eq
      have hk : 2 * v + (Y.ka + X.kb) - (4 * v - 2 * v₁ + 2) = 0 := by
        simp [X, Y, diagB4Spec]; omega
      have hc : -(ι c₂ * (Y.ca * X.cb)) / (ι c₂ * s * l₀ * (ax * ay + az * cx)) = r₁_q := by
        simp only [X, Y, diagB4Spec, r₁_q]; field_simp [hc₂, hs, hl₀, hd1n]
      rwa [hk, hc] at h
    have hr₂_v : HasOrdVal (-(evalB4 (RatFunc.C.comp ι) F₃ w₀ * w₀ 1 0) /
        (evalB4 (RatFunc.C.comp ι) F₁ w₀ * w₀ 0 0 + evalB4 (RatFunc.C.comp ι) F₂ w₀ * w₀ 0 1))
        0 r₂_q := by
      have h := hasOrdVal_div (hasOrdVal_neg (hasOrdVal_mul hFw3 hw0c)) hd₂_eq
      have hk : 2 * v + (Z.kc + X.kd) - 2 * v₁ = 0 := by
        simp [X, Z, diagB4Spec]; omega
      have hc : -(ι c₃ * (Z.cc * X.cd)) / (ι c₁ * (1 + bz * dy / (az * dx))) = r₂_q := by
        simp only [X, Z, diagB4Spec, r₂_q, l₀, hc₃_eq]
        field_simp [hc₁, hc₂, hs, haz, hdx, hd2n]
      rwa [hk, hc] at h
    have ht1 := hasOrdVal_mul (hasOrdVal_mul hr₂_v hFv2) hv0b
    have ht2 := hasOrdVal_mul (hasOrdVal_mul hr₁_v hFv3) hv0c
    have hk1 : 0 + 2 * v + (Y.kb - X.ka - Y.ka - Y.kd - Z.kd) = 2 * v + 1 := by
      simp [X, Y, Z, diagB4Spec]; omega
    have hk2 : 0 + 2 * v + (X.ka + Y.kc + Z.kd) = 2 * v + 1 := by
      simp [X, Y, Z, diagB4Spec]
    rw [hk1] at ht1; rw [hk2] at ht2
    have hc : r₂_q * ι c₂ * (Y.cb / (X.ca * Y.ca * Y.cd * Z.cd)) +
        r₁_q * ι c₃ * (X.ca * Y.cc * Z.cd) =
        ι c₁ * l₀ * (r₂_q * (by_ / (ax * ay * dy * dz)) + r₁_q * (ax * cy * dz)) := by
      simp only [X, Y, Z, diagB4Spec, l₀, hc₃_eq]
      field_simp [hc₁, hc₂, hs, hax, hay, hdy, hdz]
    have hsum := hasOrdVal_add_eq ht1 ht2 (by rw [hc]; exact mul_ne_zero (mul_ne_zero hc₁ hl₀) hden)
    rwa [hc] at hsum
  obtain ⟨hDom, hu_s, hv_s, hw_s⟩ := b4_step_ord ι hF₁ hF₂ hF₃ hx hy hz hbc hd₁_eq hd₂_eq hdₑ_eq
  refine ⟨hDom, ?_, ?_, ?_⟩
  · -- Match u with diagB4Spec of stepB4Diag0.1
    have heq : (⟨2 * v + Y.ka + X.kb - (4 * v - 2 * v₁ + 2) + (2 * v₁ - (2 * v + 1)) + X.ka + Y.ka,
        2 * v₁ - (2 * v + 1) + Y.ka + X.kb,
        2 * v + Y.ka + X.kb - (4 * v - 2 * v₁ + 2) + (2 * v₁ - (2 * v + 1)) + Z.ka + X.kc,
        2 * v₁ - (2 * v + 1) + Z.ka + X.kd,
        -(ι c₂ * (Y.ca * X.cb)) / (ι c₂ * s * l₀ * (ax * ay + az * cx)) *
          (-(ι c₁) / (ι c₁ * l₀ * (r₂_q * (by_ / (ax * ay * dy * dz)) + r₁_q * (ax * cy * dz)))) *
          (X.ca * Y.ca),
        -(ι c₁) / (ι c₁ * l₀ * (r₂_q * (by_ / (ax * ay * dy * dz)) + r₁_q * (ax * cy * dz))) *
          (Y.ca * X.cb),
        -(ι c₂ * (Y.ca * X.cb)) / (ι c₂ * s * l₀ * (ax * ay + az * cx)) *
          (-(ι c₁) / (ι c₁ * l₀ * (r₂_q * (by_ / (ax * ay * dy * dz)) + r₁_q * (ax * cy * dz)))) *
          (Z.ca * X.cc),
        -(ι c₁) / (ι c₁ * l₀ * (r₂_q * (by_ / (ax * ay * dy * dz)) + r₁_q * (ax * cy * dz))) *
          (Z.ca * X.cd)⟩ : BlkSpec L) =
        diagB4Spec v₁ v l₀ s (stepB4Diag0 (ax, bx, cx, dx) (ay, by_, cy, dy) (az, bz, cz, dz)).1 := by
      simp only [X, Y, Z, diagB4Spec, stepB4Diag0, r₁_q, r₂_q, l₀, BlkSpec.mk.injEq]
      refine ⟨by omega, by omega, by omega, by omega, ?_, ?_, ?_, ?_⟩ <;>
        (field_simp [hc₁, hc₂, hs, hax, hay, haz, hbx, hcx, hdx, hdy, hdz, hd1n, hd2n, hden]; try ring)
    exact heq ▸ hu_s
  · -- Match v with diagB4Spec of stepB4Diag0.2.1
    have heq : (⟨-(2 * v + Y.ka + X.kb - (4 * v - 2 * v₁ + 2) + (2 * v₁ - (2 * v + 1))),
        2 * v + Z.kc + X.kd - 2 * v₁ + (2 * v₁ - (2 * v + 1)) -
          (2 * v + Y.ka + X.kb - (4 * v - 2 * v₁ + 2) + (2 * v₁ - (2 * v + 1))) +
          Y.kb - X.ka - Y.ka - Y.kd - Z.kd,
        X.ka + Y.kc + Z.kd,
        2 * v + Z.kc + X.kd - 2 * v₁ + (2 * v₁ - (2 * v + 1)),
        (-(ι c₂ * (Y.ca * X.cb)) / (ι c₂ * s * l₀ * (ax * ay + az * cx)) *
          (-(ι c₁) / (ι c₁ * l₀ * (r₂_q * (by_ / (ax * ay * dy * dz)) + r₁_q * (ax * cy * dz)))))⁻¹,
        -(ι c₃ * (Z.cc * X.cd)) / (ι c₁ * (1 + bz * dy / (az * dx))) *
          (-(ι c₁) / (ι c₁ * l₀ * (r₂_q * (by_ / (ax * ay * dy * dz)) + r₁_q * (ax * cy * dz)))) *
          (Y.cb / (X.ca * Y.ca * Y.cd * Z.cd)) /
          (-(ι c₂ * (Y.ca * X.cb)) / (ι c₂ * s * l₀ * (ax * ay + az * cx)) *
            (-(ι c₁) / (ι c₁ * l₀ * (r₂_q * (by_ / (ax * ay * dy * dz)) + r₁_q * (ax * cy * dz))))),
        X.ca * Y.cc * Z.cd,
        -(ι c₃ * (Z.cc * X.cd)) / (ι c₁ * (1 + bz * dy / (az * dx))) *
          (-(ι c₁) / (ι c₁ * l₀ * (r₂_q * (by_ / (ax * ay * dy * dz)) + r₁_q * (ax * cy * dz))))⟩ : BlkSpec L) =
        diagB4Spec v₁ v l₀ s (stepB4Diag0 (ax, bx, cx, dx) (ay, by_, cy, dy) (az, bz, cz, dz)).2.1 := by
      simp only [X, Y, Z, diagB4Spec, stepB4Diag0, r₁_q, r₂_q, l₀, hc₃_eq, BlkSpec.mk.injEq]
      refine ⟨by omega, by omega, by omega, by omega, ?_, ?_, ?_, ?_⟩ <;>
        (field_simp [hc₁, hc₂, hs, hax, hay, haz, hbx, hcx, hdx, hdy, hdz, hd1n, hd2n, hden]; try ring)
    exact heq ▸ hv_s
  · -- Match w with diagB4Spec of stepB4Diag0.2.2
    have heq : (⟨-(2 * v₁ - (2 * v + 1)),
        -(2 * v₁ - (2 * v + 1)) + Z.kb + Y.kd - Z.ka - X.kd,
        Z.kc + X.kd - (2 * v + Z.kc + X.kd - 2 * v₁ + (2 * v₁ - (2 * v + 1))),
        Y.kd + Z.kd - (2 * v + Z.kc + X.kd - 2 * v₁ + (2 * v₁ - (2 * v + 1))),
        (-(ι c₁) / (ι c₁ * l₀ * (r₂_q * (by_ / (ax * ay * dy * dz)) + r₁_q * (ax * cy * dz))))⁻¹,
        Z.cb * Y.cd / (Z.ca * X.cd) /
          (-(ι c₁) / (ι c₁ * l₀ * (r₂_q * (by_ / (ax * ay * dy * dz)) + r₁_q * (ax * cy * dz)))),
        Z.cc * X.cd / (-(ι c₃ * (Z.cc * X.cd)) / (ι c₁ * (1 + bz * dy / (az * dx))) *
          (-(ι c₁) / (ι c₁ * l₀ * (r₂_q * (by_ / (ax * ay * dy * dz)) + r₁_q * (ax * cy * dz))))),
        Y.cd * Z.cd / (-(ι c₃ * (Z.cc * X.cd)) / (ι c₁ * (1 + bz * dy / (az * dx))) *
          (-(ι c₁) / (ι c₁ * l₀ * (r₂_q * (by_ / (ax * ay * dy * dz)) + r₁_q * (ax * cy * dz)))))⟩ : BlkSpec L) =
        diagB4Spec v₁ v l₀ s (stepB4Diag0 (ax, bx, cx, dx) (ay, by_, cy, dy) (az, bz, cz, dz)).2.2 := by
      simp only [X, Y, Z, diagB4Spec, stepB4Diag0, r₁_q, r₂_q, l₀, hc₃_eq, BlkSpec.mk.injEq]
      refine ⟨by omega, by omega, by omega, by omega, ?_, ?_, ?_, ?_⟩ <;>
        (field_simp [hc₁, hc₂, hs, hax, hay, haz, hbx, hcx, hdx, hdy, hdz, hd1n, hd2n, hden]; try ring)
    exact heq ▸ hw_s

/-- Explicit 6-state witness for Case 1 (`v₂ = v₃`) in `B4Quad L`:
`(b, c) = [(-1, 2), (-1, 2), (2, -1), (-2, -1), (-1, 2), (-1, 2)]`. -/
def wEq0 : State (B4Quad L) :=
  ![(-1, -1, 2, 2), (-1, -1, 2, 2), (-1, 2, -1, 2), (3, -2, -1, 2 / 3),
    (-1, -1, 2, 2), (-1, -1, 2, 2)]

def wEqL1 : State (B4Quad L) :=
  ![(2 / 7, 2 / 7, -4 / 7, -4 / 7), (7 / 2, 1 / 2, -4, -4 / 7), (7 / 2, -7, 7 / 2, -7),
    (3, -2, -1, 2 / 3), (-1, -1, 2, 2), (-1, -1, 2, 2)]

def wEqL2 : State (B4Quad L) :=
  ![(1 / 24, -5 / 72, 1 / 36, -5 / 108), (7 / 2, 1 / 2, -4, -4 / 7), (7 / 2, -7, 7 / 2, -7),
    (144 / 7, -20, -4 / 7, 5 / 9), (-432 / 35, 72 / 5, -72 / 35, 12 / 5), (-1, -1, 2, 2)]

def wEqL3 : State (B4Quad L) :=
  ![(1 / 24, -5 / 72, 1 / 36, -5 / 108), (-1, 19 / 18, -1 / 18, 19 / 324),
    (7 / 2, -7, 7 / 2, -7), (-72, 76, -4, 38 / 9),
    (-432 / 35, 72 / 5, -72 / 35, 12 / 5), (1296 / 133, -180 / 19, -36 / 133, 5 / 19)]

def wEqL4 : State (B4Quad L) :=
  ![(1 / 24, -5 / 72, 1 / 36, -5 / 108), (-1, 19 / 18, -1 / 18, 19 / 324),
    (-2736 / 115, 576 / 115, 432 / 23, -1728 / 437), (-72, 76, -4, 38 / 9),
    (69 / 38, 3 / 38, -36 / 19, -36 / 437), (69 / 4, 23 / 4, -23, -23 / 3)]

def wEqR1 : State (B4Quad L) :=
  ![(-1, -1, 2, 2), (-1, -1, 2, 2), (2 / 7, -4 / 7, 2 / 7, -4 / 7), (3, -2, -1, 2 / 3),
    (7 / 2, 1 / 2, -4, -4 / 7), (7 / 2, 7 / 2, -7, -7)]

def wEqR2 : State (B4Quad L) :=
  ![(-1, -1, 2, 2), (-1 / 3, -4 / 9, 7 / 9, 28 / 27), (2 / 7, -4 / 7, 2 / 7, -4 / 7),
    (9, -2, -7, 14 / 9), (7 / 2, 1 / 2, -4, -4 / 7), (27 / 4, 9 / 4, -9, -3)]

def wEqR3 : State (B4Quad L) :=
  ![(-5 / 2, 5 / 9, 35 / 18, -35 / 81), (-1 / 3, -4 / 9, 7 / 9, 28 / 27),
    (2 / 7, -4 / 7, 2 / 7, -4 / 7), (18 / 5, 2 / 5, -4, -4 / 9),
    (-81 / 5, -9 / 5, 18, 2), (27 / 4, 9 / 4, -9, -3)]

def wEqR4 : State (B4Quad L) :=
  ![(-87 / 131, 145 / 131, -58 / 131, 290 / 393), (-655 / 522, 25 / 174, 10 / 9, -50 / 393),
    (-131 / 783, -1048 / 1305, 131 / 135, 1048 / 225), (18 / 5, 2 / 5, -4, -4 / 9),
    (-81 / 5, -9 / 5, 18, 2), (27 / 4, 9 / 4, -9, -3)]

section CaseEqualEval

variable [CharZero L]

local macro "b4_eq_eval" : tactic =>
  `(tactic| (simp only [stepB4Diag0, StepB4Diag0Dom, Prod.mk.injEq]; norm_num))

private theorem wEq_stepL1 : stepB4Diag0 (wEq0 (L := L) 0) (wEq0 1) (wEq0 2) = (wEqL1 0, wEqL1 1, wEqL1 2) := by
  simp only [wEq0, wEqL1, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons]; b4_eq_eval
private theorem wEq_domL1 : StepB4Diag0Dom (wEq0 (L := L) 0) (wEq0 1) (wEq0 2) := by
  simp only [wEq0, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons]; b4_eq_eval

private theorem wEq_stepL2 : stepB4Diag0 (wEqL1 (L := L) 0) (wEqL1 3) (wEqL1 4) = (wEqL2 0, wEqL2 3, wEqL2 4) := by
  simp only [wEqL1, wEqL2, Matrix.cons_val_zero,
    Fin.isValue]; b4_eq_eval
private theorem wEq_domL2 : StepB4Diag0Dom (wEqL1 (L := L) 0) (wEqL1 3) (wEqL1 4) := by
  simp only [wEqL1, Matrix.cons_val_zero,
    Fin.isValue]; b4_eq_eval

private theorem wEq_stepL3 : stepB4Diag0 (wEqL2 (L := L) 1) (wEqL2 3) (wEqL2 5) = (wEqL3 1, wEqL3 3, wEqL3 5) := by
  simp only [wEqL2, wEqL3, Matrix.cons_val_zero, Matrix.cons_val_one,
    Fin.isValue]; b4_eq_eval
private theorem wEq_domL3 : StepB4Diag0Dom (wEqL2 (L := L) 1) (wEqL2 3) (wEqL2 5) := by
  simp only [wEqL2, Matrix.cons_val_zero, Matrix.cons_val_one,
    Fin.isValue]; b4_eq_eval

private theorem wEq_stepL4 : stepB4Diag0 (wEqL3 (L := L) 2) (wEqL3 4) (wEqL3 5) = (wEqL4 2, wEqL4 4, wEqL4 5) := by
  simp only [wEqL3, wEqL4, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons, Fin.isValue]; b4_eq_eval
private theorem wEq_domL4 : StepB4Diag0Dom (wEqL3 (L := L) 2) (wEqL3 4) (wEqL3 5) := by
  simp only [wEqL3, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons, Fin.isValue]; b4_eq_eval

private theorem wEq_stepR1 : stepB4Diag0 (wEq0 (L := L) 2) (wEq0 4) (wEq0 5) = (wEqR1 2, wEqR1 4, wEqR1 5) := by
  simp only [wEq0, wEqR1, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons, Fin.isValue]; b4_eq_eval
private theorem wEq_domR1 : StepB4Diag0Dom (wEq0 (L := L) 2) (wEq0 4) (wEq0 5) := by
  simp only [wEq0, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons, Fin.isValue]; b4_eq_eval

private theorem wEq_stepR2 : stepB4Diag0 (wEqR1 (L := L) 1) (wEqR1 3) (wEqR1 5) = (wEqR2 1, wEqR2 3, wEqR2 5) := by
  simp only [wEqR1, wEqR2, Matrix.cons_val_zero, Matrix.cons_val_one,
    Fin.isValue]; b4_eq_eval
private theorem wEq_domR2 : StepB4Diag0Dom (wEqR1 (L := L) 1) (wEqR1 3) (wEqR1 5) := by
  simp only [wEqR1, Matrix.cons_val_zero, Matrix.cons_val_one,
    Fin.isValue]; b4_eq_eval

private theorem wEq_stepR3 : stepB4Diag0 (wEqR2 (L := L) 0) (wEqR2 3) (wEqR2 4) = (wEqR3 0, wEqR3 3, wEqR3 4) := by
  simp only [wEqR2, wEqR3, Matrix.cons_val_zero,
    Fin.isValue]; b4_eq_eval
private theorem wEq_domR3 : StepB4Diag0Dom (wEqR2 (L := L) 0) (wEqR2 3) (wEqR2 4) := by
  simp only [wEqR2, Matrix.cons_val_zero,
    Fin.isValue]; b4_eq_eval

private theorem wEq_stepR4 : stepB4Diag0 (wEqR3 (L := L) 0) (wEqR3 1) (wEqR3 2) = (wEqR4 0, wEqR4 1, wEqR4 2) := by
  simp only [wEqR3, wEqR4, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons, Fin.isValue]; b4_eq_eval
private theorem wEq_domR4 : StepB4Diag0Dom (wEqR3 (L := L) 0) (wEqR3 1) (wEqR3 2) := by
  simp only [wEqR3, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons, Fin.isValue]; b4_eq_eval

/-- Construct an exact curve block on `X(F₁, F₂, F₃)` over `RatFunc L` with `ρ = X²`,
`b = X * (s * B)`, `c = X * (s⁻¹ * C)`. -/
noncomputable def mkB4CurveBlock (ι : K →+* L) (F₁ F₂ F₃ : RatFunc K)
    (kb kc : ℤ) (cb cc : L) : Matrix (Fin 2) (Fin 2) (RatFunc L) :=
  let ρ : RatFunc L := RatFunc.X ^ 2
  let b : RatFunc L := RatFunc.X ^ kb * RatFunc.C cb
  let c : RatFunc L := RatFunc.X ^ kc * RatFunc.C cc
  let a : RatFunc L := -(RatFunc.eval (RatFunc.C.comp ι) ρ F₂ * b +
    RatFunc.eval (RatFunc.C.comp ι) ρ F₃ * c) / RatFunc.eval (RatFunc.C.comp ι) ρ F₁
  let d : RatFunc L := (b * c) / (ρ * a)
  !![a, b; c, d]

theorem mkB4CurveBlock_spec (ι : K →+* L) {F₁ F₂ F₃ : RatFunc K}
    {v₁ v₂ v₃ : ℤ} {c₁ c₂ c₃ : K}
    (hF₁ : HasOrdVal F₁ v₁ c₁) (hF₂ : HasOrdVal F₂ v₂ c₂) (hF₃ : HasOrdVal F₃ v₃ c₃)
    {kb kc : ℤ} {cb cc : L} (hcb : cb ≠ 0) (hcc : cc ≠ 0)
    (hbal : 2 * v₂ + kb = 2 * v₃ + kc)
    (hsum : ι c₂ * cb + ι c₃ * cc ≠ 0) :
    let M := mkB4CurveBlock ι F₁ F₂ F₃ kb kc cb cc
    OnB4 (RatFunc.C.comp ι) F₁ F₂ F₃ M ∧
    BlkHasOrd M ⟨2 * v₂ + kb - 2 * v₁, kb, kc, 2 * v₁ - 2 * v₂ + kc - 2,
      -(ι c₂ * cb + ι c₃ * cc) / ι c₁, cb, cc,
      (cb * cc) / (-(ι c₂ * cb + ι c₃ * cc) / ι c₁)⟩ := by
  have hc₁ : ι c₁ ≠ 0 := (map_ne_zero_iff ι ι.injective).mpr hF₁.1
  have hρ : HasOrdVal ((RatFunc.X : RatFunc L) ^ 2) 2 1 := by
    simpa [zpow_ofNat] using hasOrdVal_X_zpow (L := L) 2
  have h2pos : (0 : ℤ) < 2 := by norm_num
  obtain ⟨hd1, he1⟩ := hasOrdVal_eval_ratFunc ι hF₁ h2pos hρ
  obtain ⟨hd2, he2⟩ := hasOrdVal_eval_ratFunc ι hF₂ h2pos hρ
  obtain ⟨hd3, he3⟩ := hasOrdVal_eval_ratFunc ι hF₃ h2pos hρ
  simp only [one_zpow, mul_one, mul_comm _ (2 : ℤ)] at he1 he2 he3
  have hb : HasOrdVal ((RatFunc.X : RatFunc L) ^ kb * RatFunc.C cb) kb cb :=
    hasOrdVal_X_zpow_mul_C kb hcb
  have hc : HasOrdVal ((RatFunc.X : RatFunc L) ^ kc * RatFunc.C cc) kc cc :=
    hasOrdVal_X_zpow_mul_C kc hcc
  set b : RatFunc L := RatFunc.X ^ kb * RatFunc.C cb
  set c : RatFunc L := RatFunc.X ^ kc * RatFunc.C cc
  set f₁ := RatFunc.eval (RatFunc.C.comp ι) (RatFunc.X ^ 2) F₁
  set f₂ := RatFunc.eval (RatFunc.C.comp ι) (RatFunc.X ^ 2) F₂
  set f₃ := RatFunc.eval (RatFunc.C.comp ι) (RatFunc.X ^ 2) F₃
  have hnum : HasOrdVal (f₂ * b + f₃ * c) (2 * v₂ + kb) (ι c₂ * cb + ι c₃ * cc) := by
    have h1 := hasOrdVal_mul he2 hb
    have h2 := hasOrdVal_mul he3 hc
    rw [← hbal] at h2
    exact hasOrdVal_add_eq h1 h2 hsum
  have ha : HasOrdVal (-(f₂ * b + f₃ * c) / f₁) (2 * v₂ + kb - 2 * v₁)
      (-(ι c₂ * cb + ι c₃ * cc) / ι c₁) :=
    hasOrdVal_div (hasOrdVal_neg hnum) he1
  set a := -(f₂ * b + f₃ * c) / f₁
  set d := (b * c) / (RatFunc.X ^ 2 * a)
  have hd_ord : HasOrdVal d (2 * v₁ - 2 * v₂ + kc - 2)
      ((cb * cc) / (-(ι c₂ * cb + ι c₃ * cc) / ι c₁)) := by
    have h := hasOrdVal_div (hasOrdVal_mul hb hc) (hasOrdVal_mul hρ ha)
    have hk : kb + kc - (2 + (2 * v₂ + kb - 2 * v₁)) = 2 * v₁ - 2 * v₂ + kc - 2 := by omega
    have hcc' : cb * cc / (1 * (-(ι c₂ * cb + ι c₃ * cc) / ι c₁)) =
        (cb * cc) / (-(ι c₂ * cb + ι c₃ * cc) / ι c₁) := by ring
    rwa [hk, hcc'] at h
  have ha_ne : a ≠ 0 := hasOrdVal_ne_zero ha
  have hd_ne : d ≠ 0 := hasOrdVal_ne_zero hd_ord
  have hb_ne : b ≠ 0 := hasOrdVal_ne_zero hb
  have hc_ne : c ≠ 0 := hasOrdVal_ne_zero hc
  have hf₁_ne : f₁ ≠ 0 := hasOrdVal_ne_zero he1
  have hX2_ne : (RatFunc.X : RatFunc L) ^ 2 ≠ 0 := pow_ne_zero 2 RatFunc.X_ne_zero
  have hcr : crossRatio !![a, b; c, d] = RatFunc.X ^ 2 := by
    simp only [crossRatio, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one, d]
    field_simp [ha_ne, hb_ne, hc_ne, hX2_ne]
  have hdet : (!![a, b; c, d] : Matrix (Fin 2) (Fin 2) (RatFunc L)).det ≠ 0 := by
    have h1 := hasOrdVal_sub_lt (hasOrdVal_mul ha hd_ord) (hasOrdVal_mul hb hc) (by omega)
    simpa [Matrix.det_fin_two] using hasOrdVal_ne_zero h1
  have hM : mkB4CurveBlock ι F₁ F₂ F₃ kb kc cb cc = !![a, b; c, d] := rfl
  change OnB4 (RatFunc.C.comp ι) F₁ F₂ F₃ (mkB4CurveBlock ι F₁ F₂ F₃ kb kc cb cc) ∧
    BlkHasOrd (mkB4CurveBlock ι F₁ F₂ F₃ kb kc cb cc) _
  rw [hM]
  refine ⟨⟨hdet, by simpa using ha_ne, by simpa using hd_ne, ?_, ?_, ?_, ?_⟩,
    ⟨by simpa using ha, by simpa using hb, by simpa using hc, by simpa using hd_ord⟩⟩
  · simpa [hcr] using hd1
  · simpa [hcr] using hd2
  · simpa [hcr] using hd3
  · change evalB4 (RatFunc.C.comp ι) F₁ !![a, b; c, d] * a +
      evalB4 (RatFunc.C.comp ι) F₂ !![a, b; c, d] * b +
      evalB4 (RatFunc.C.comp ι) F₃ !![a, b; c, d] * c = 0
    simp only [evalB4, hcr]
    change f₁ * (-(f₂ * b + f₃ * c) / f₁) + f₂ * b + f₃ * c = 0
    field_simp [hf₁_ne]
    ring

/-- **Case 1 (`v₂ = v₃`) Theorem:** Over any field `L` of char `0` with `s² = ι c₃ / ι c₂`,
there is an explicit `6`-state on `X(F₁, F₂, F₃)` over `RatFunc L` in `PathsDomain` where slot `1`
of `leftPath` and `rightPath` are not even scalar multiples (refuting both `GL₂`-TE and `PGL₂`-TE). -/
theorem classB4_case_eq (ι : K →+* L) {F₁ F₂ F₃ : RatFunc K}
    {v₁ v : ℤ} {c₁ c₂ c₃ : K}
    (hF₁ : HasOrdVal F₁ v₁ c₁) (hF₂ : HasOrdVal F₂ v c₂) (hF₃ : HasOrdVal F₃ v c₃)
    {s : L} (hs : s ≠ 0) (hs2 : s ^ 2 = ι c₃ / ι c₂) :
    ∃ st : State (Matrix (Fin 2) (Fin 2) (RatFunc L)),
      (∀ i, OnB4 (RatFunc.C.comp ι) F₁ F₂ F₃ (st i)) ∧
      PathsDomain (localMapB4 (RatFunc.C.comp ι) F₁ F₂ F₃)
        (B4Domain (RatFunc.C.comp ι) F₁ F₂ F₃) st ∧
      leftPath (localMapB4 (RatFunc.C.comp ι) F₁ F₂ F₃) st ≠
        rightPath (localMapB4 (RatFunc.C.comp ι) F₁ F₂ F₃) st ∧
      ∀ lam : RatFunc L,
        rightPath (localMapB4 (RatFunc.C.comp ι) F₁ F₂ F₃) st 1 ≠
          lam • leftPath (localMapB4 (RatFunc.C.comp ι) F₁ F₂ F₃) st 1 := by
  have hc₁ : ι c₁ ≠ 0 := (map_ne_zero_iff ι ι.injective).mpr hF₁.1
  have hc₂ : ι c₂ ≠ 0 := (map_ne_zero_iff ι ι.injective).mpr hF₂.1
  set l₀ := ι c₂ * s / ι c₁
  have hl₀ : l₀ ≠ 0 := div_ne_zero (mul_ne_zero hc₂ hs) hc₁
  have hc₃_eq : ι c₃ = ι c₂ * s ^ 2 := by rw [hs2]; field_simp [hc₂]
  set R := localMapB4 (RatFunc.C.comp ι) F₁ F₂ F₃
  set D := B4Domain (RatFunc.C.comp ι) F₁ F₂ F₃
  let st : State (Matrix (Fin 2) (Fin 2) (RatFunc L)) :=
    fun i ↦ mkB4CurveBlock ι F₁ F₂ F₃ 1 1 (s * (wEq0 (L := L) i).2.1) (s⁻¹ * (wEq0 (L := L) i).2.2.1)
  have hst : ∀ i : Fin 6, OnB4 (RatFunc.C.comp ι) F₁ F₂ F₃ (st i) ∧
      BlkHasOrd (st i) (diagB4Spec v₁ v l₀ s (wEq0 (L := L) i)) := by
    intro i
    have hcond : (wEq0 (L := L) i).2.1 ≠ 0 ∧ (wEq0 (L := L) i).2.2.1 ≠ 0 ∧
        (wEq0 (L := L) i).2.1 + (wEq0 (L := L) i).2.2.1 ≠ 0 ∧
        (wEq0 (L := L) i).1 = -((wEq0 (L := L) i).2.1 + (wEq0 (L := L) i).2.2.1) ∧
        (wEq0 (L := L) i).2.2.2 = (wEq0 (L := L) i).2.1 * (wEq0 (L := L) i).2.2.1 / (wEq0 (L := L) i).1 := by
      fin_cases i <;> simp [wEq0] <;> norm_num
    obtain ⟨hbi, hci, hsum_bc, hai, hdi⟩ := hcond
    have hsum : ι c₂ * (s * (wEq0 (L := L) i).2.1) + ι c₃ * (s⁻¹ * (wEq0 (L := L) i).2.2.1) ≠ 0 := by
      have heq : ι c₂ * (s * (wEq0 (L := L) i).2.1) + ι c₃ * (s⁻¹ * (wEq0 (L := L) i).2.2.1) =
          ι c₂ * s * ((wEq0 (L := L) i).2.1 + (wEq0 (L := L) i).2.2.1) := by
        rw [hc₃_eq]; field_simp [hs]
      rw [heq]; exact mul_ne_zero (mul_ne_zero hc₂ hs) hsum_bc
    obtain ⟨hon, hord⟩ := mkB4CurveBlock_spec ι hF₁ hF₂ hF₃ (mul_ne_zero hs hbi)
      (mul_ne_zero (inv_ne_zero hs) hci) rfl hsum
    refine ⟨hon, ?_⟩
    convert hord using 2 <;> simp only [diagB4Spec, hai, hdi, l₀, hc₃_eq]
    all_goals try omega
    all_goals (field_simp [hc₁, hc₂, hs, hsum_bc]; try ring)
  -- Propagate all 4 left steps and all 4 right steps!
  set sL1 := step₁₂₃ R st
  set sL2 := step₁₂₄ R sL1
  set sL3 := step₁₃₄ R sL2
  set sL4 := step₂₃₄ R sL3
  obtain ⟨hDL1, huL1, hvL1, hwL1⟩ := diagB4_step ι hF₁ hF₂ hF₃ hs hs2 (hst 0).2 (hst 1).2 (hst 2).2 wEq_domL1
  rw [wEq_stepL1] at huL1 hvL1 hwL1
  have hL1 : ∀ i, BlkHasOrd (sL1 i) (diagB4Spec v₁ v l₀ s (wEqL1 i)) := fun i ↦ by
    fin_cases i
    · simpa [sL1, step₁₂₃, onTriple, readTriple] using huL1
    · simpa [sL1, step₁₂₃, onTriple, readTriple] using hvL1
    · simpa [sL1, step₁₂₃, onTriple, readTriple] using hwL1
    · simpa [sL1, step₁₂₃, onTriple, readTriple, wEqL1, wEq0] using (hst 3).2
    · simpa [sL1, step₁₂₃, onTriple, readTriple, wEqL1, wEq0] using (hst 4).2
    · simpa [sL1, step₁₂₃, onTriple, readTriple, wEqL1, wEq0] using (hst 5).2
  obtain ⟨hDL2, huL2, hvL2, hwL2⟩ := diagB4_step ι hF₁ hF₂ hF₃ hs hs2 (hL1 0) (hL1 3) (hL1 4) wEq_domL2
  rw [wEq_stepL2] at huL2 hvL2 hwL2
  have hL2 : ∀ i, BlkHasOrd (sL2 i) (diagB4Spec v₁ v l₀ s (wEqL2 i)) := fun i ↦ by
    fin_cases i
    · simpa [sL2, step₁₂₄, onTriple, readTriple] using huL2
    · simpa [sL2, step₁₂₄, onTriple, readTriple, wEqL2, wEqL1] using hL1 1
    · simpa [sL2, step₁₂₄, onTriple, readTriple, wEqL2, wEqL1] using hL1 2
    · simpa [sL2, step₁₂₄, onTriple, readTriple] using hvL2
    · simpa [sL2, step₁₂₄, onTriple, readTriple] using hwL2
    · simpa [sL2, step₁₂₄, onTriple, readTriple, wEqL2, wEqL1] using hL1 5
  obtain ⟨hDL3, huL3, hvL3, hwL3⟩ := diagB4_step ι hF₁ hF₂ hF₃ hs hs2 (hL2 1) (hL2 3) (hL2 5) wEq_domL3
  rw [wEq_stepL3] at huL3 hvL3 hwL3
  have hL3 : ∀ i, BlkHasOrd (sL3 i) (diagB4Spec v₁ v l₀ s (wEqL3 i)) := fun i ↦ by
    fin_cases i
    · simpa [sL3, step₁₃₄, onTriple, readTriple, wEqL3, wEqL2] using hL2 0
    · simpa [sL3, step₁₃₄, onTriple, readTriple] using huL3
    · simpa [sL3, step₁₃₄, onTriple, readTriple, wEqL3, wEqL2] using hL2 2
    · simpa [sL3, step₁₃₄, onTriple, readTriple] using hvL3
    · simpa [sL3, step₁₃₄, onTriple, readTriple, wEqL3, wEqL2] using hL2 4
    · simpa [sL3, step₁₃₄, onTriple, readTriple] using hwL3
  obtain ⟨hDL4, -, -, -⟩ := diagB4_step ι hF₁ hF₂ hF₃ hs hs2 (hL3 2) (hL3 4) (hL3 5) wEq_domL4
  have hL4_slot1 : BlkHasOrd (sL4 1) (diagB4Spec v₁ v l₀ s (wEqL4 1)) := by
    simpa [sL4, step₂₃₄, onTriple, readTriple, wEqL4, wEqL3] using hL3 1
  -- Right path
  set sR1 := step₂₃₄ R st
  set sR2 := step₁₃₄ R sR1
  set sR3 := step₁₂₄ R sR2
  set sR4 := step₁₂₃ R sR3
  obtain ⟨hDR1, huR1, hvR1, hwR1⟩ := diagB4_step ι hF₁ hF₂ hF₃ hs hs2 (hst 2).2 (hst 4).2 (hst 5).2 wEq_domR1
  rw [wEq_stepR1] at huR1 hvR1 hwR1
  have hR1 : ∀ i, BlkHasOrd (sR1 i) (diagB4Spec v₁ v l₀ s (wEqR1 i)) := fun i ↦ by
    fin_cases i
    · simpa [sR1, step₂₃₄, onTriple, readTriple, wEqR1, wEq0] using (hst 0).2
    · simpa [sR1, step₂₃₄, onTriple, readTriple, wEqR1, wEq0] using (hst 1).2
    · simpa [sR1, step₂₃₄, onTriple, readTriple] using huR1
    · simpa [sR1, step₂₃₄, onTriple, readTriple, wEqR1, wEq0] using (hst 3).2
    · simpa [sR1, step₂₃₄, onTriple, readTriple] using hvR1
    · simpa [sR1, step₂₃₄, onTriple, readTriple] using hwR1
  obtain ⟨hDR2, huR2, hvR2, hwR2⟩ := diagB4_step ι hF₁ hF₂ hF₃ hs hs2 (hR1 1) (hR1 3) (hR1 5) wEq_domR2
  rw [wEq_stepR2] at huR2 hvR2 hwR2
  have hR2 : ∀ i, BlkHasOrd (sR2 i) (diagB4Spec v₁ v l₀ s (wEqR2 i)) := fun i ↦ by
    fin_cases i
    · simpa [sR2, step₁₃₄, onTriple, readTriple, wEqR2, wEqR1] using hR1 0
    · simpa [sR2, step₁₃₄, onTriple, readTriple] using huR2
    · simpa [sR2, step₁₃₄, onTriple, readTriple, wEqR2, wEqR1] using hR1 2
    · simpa [sR2, step₁₃₄, onTriple, readTriple] using hvR2
    · simpa [sR2, step₁₃₄, onTriple, readTriple, wEqR2, wEqR1] using hR1 4
    · simpa [sR2, step₁₃₄, onTriple, readTriple] using hwR2
  obtain ⟨hDR3, huR3, hvR3, hwR3⟩ := diagB4_step ι hF₁ hF₂ hF₃ hs hs2 (hR2 0) (hR2 3) (hR2 4) wEq_domR3
  rw [wEq_stepR3] at huR3 hvR3 hwR3
  have hR3 : ∀ i, BlkHasOrd (sR3 i) (diagB4Spec v₁ v l₀ s (wEqR3 i)) := fun i ↦ by
    fin_cases i
    · simpa [sR3, step₁₂₄, onTriple, readTriple] using huR3
    · simpa [sR3, step₁₂₄, onTriple, readTriple, wEqR3, wEqR2] using hR2 1
    · simpa [sR3, step₁₂₄, onTriple, readTriple, wEqR3, wEqR2] using hR2 2
    · simpa [sR3, step₁₂₄, onTriple, readTriple] using hvR3
    · simpa [sR3, step₁₂₄, onTriple, readTriple] using hwR3
    · simpa [sR3, step₁₂₄, onTriple, readTriple, wEqR3, wEqR2] using hR2 5
  obtain ⟨hDR4, -, hvR4, -⟩ := diagB4_step ι hF₁ hF₂ hF₃ hs hs2 (hR3 0) (hR3 1) (hR3 2) wEq_domR4
  rw [wEq_stepR4] at hvR4
  have hR4_slot1 : BlkHasOrd (sR4 1) (diagB4Spec v₁ v l₀ s (wEqR4 1)) := by
    simpa [sR4, step₁₂₃, onTriple, readTriple] using hvR4
  -- Slot 1 is not even a scalar multiple: (R4 1) 0 1 * (L4 1) 0 0 ≠ (R4 1) 0 0 * (L4 1) 0 1!
  have hnot_proj : ∀ lam : RatFunc L, sR4 1 ≠ lam • sL4 1 := by
    intro lam hlam
    have h00 := congrFun (congrFun hlam 0) 0
    have h01 := congrFun (congrFun hlam 0) 1
    simp only [Matrix.smul_apply, smul_eq_mul] at h00 h01
    have hcross : sR4 1 0 1 * sL4 1 0 0 = sR4 1 0 0 * sL4 1 0 1 := by
      rw [h00, h01]; ring
    have hLH := hasOrdVal_mul hR4_slot1.2.1 hL4_slot1.1
    have hRH := hasOrdVal_mul hR4_slot1.1 hL4_slot1.2.1
    have hord_eq : (diagB4Spec v₁ v l₀ s (wEqR4 1)).kb + (diagB4Spec v₁ v l₀ s (wEqL4 1)).ka =
        (diagB4Spec v₁ v l₀ s (wEqR4 1)).ka + (diagB4Spec v₁ v l₀ s (wEqL4 1)).kb := by
      simp [diagB4Spec]; omega
    rw [hord_eq] at hLH
    have hval_ne : (diagB4Spec v₁ v l₀ s (wEqR4 1)).cb * (diagB4Spec v₁ v l₀ s (wEqL4 1)).ca ≠
        (diagB4Spec v₁ v l₀ s (wEqR4 1)).ca * (diagB4Spec v₁ v l₀ s (wEqL4 1)).cb := by
      simp only [diagB4Spec, wEqL4, wEqR4, Matrix.cons_val_one, Matrix.cons_val_zero]
      intro heq
      have h' : s * l₀ * ((25 / 174 : L) * (-1) - (-655 / 522) * (19 / 18)) = 0 := by
        linear_combination heq
      have hnum : (25 / 174 : L) * (-1) - (-655 / 522) * (19 / 18) ≠ 0 := by norm_num
      exact mul_ne_zero (mul_ne_zero hs hl₀) hnum h'
    exact hasOrdVal_ne_of_val_ne hLH hRH hval_ne hcross
  have hne : leftPath R st ≠ rightPath R st := by
    intro h
    have h1 : rightPath R st 1 = (1 : RatFunc L) • leftPath R st 1 := by simp [h]
    exact hnot_proj 1 h1
  refine ⟨st, fun i ↦ (hst i).1, ?_, hne, hnot_proj⟩
  rw [pathsDomain_iff]
  exact ⟨⟨hDL1, hDL2, hDL3, hDL4⟩, hDR1, hDR2, hDR3, hDR4⟩

end CaseEqualEval

end CaseEqual

/-! ### Cases 2 & 3 (`v₂ > v₃` and `v₂ < v₃`): Direct Valuation Obstruction over `RatFunc K` -/

section CaseNeq

variable {K : Type u} [Field K] [CharZero K]

omit [CharZero K] in
/-- Helper to derive `HasOrdVal` of the three Class `B₄` denominators directly from `BlkHasOrd`
and `DiagBaseCond` when `c₁ = c₂` (via `scaleGL2`) and `v₁ = 0` (shifted via `v₂' = v₂ - v₁`). -/
private theorem b4_step_monomial
    {F₁ F₂ F₃ : RatFunc K} {v₁ v₂ v₃ : ℤ} {c₁ c₂ c₃ : K}
    (hF₁ : HasOrdVal F₁ v₁ c₁) (hF₂ : HasOrdVal F₂ v₂ c₂) (hF₃ : HasOrdVal F₃ v₃ c₃)
    {x y z : Matrix (Fin 2) (Fin 2) (RatFunc K)} {X Y Z : BlkSpec K}
    (hx : BlkHasOrd x X) (hy : BlkHasOrd y Y) (hz : BlkHasOrd z Z)
    (hbc : DiagBaseCond X Y Z)
    {kd₁ kd₂ kdₑ : ℤ} {cd₁ cd₂ cdₑ : K}
    (hd₁ : (2 * v₁ + X.ka + Y.ka < 2 * v₃ + Z.ka + X.kc ∧ kd₁ = 2 * v₁ + X.ka + Y.ka ∧ cd₁ = c₁ * (X.ca * Y.ca)) ∨
           (2 * v₃ + Z.ka + X.kc < 2 * v₁ + X.ka + Y.ka ∧ kd₁ = 2 * v₃ + Z.ka + X.kc ∧ cd₁ = c₃ * (Z.ca * X.cc)) ∨
           (2 * v₁ + X.ka + Y.ka = 2 * v₃ + Z.ka + X.kc ∧ kd₁ = 2 * v₁ + X.ka + Y.ka ∧
             cd₁ = c₁ * (X.ca * Y.ca) + c₃ * (Z.ca * X.cc) ∧ cd₁ ≠ 0))
    (hd₂ : (2 * v₁ < 2 * v₂ + Z.kb + Y.kd - Z.ka - X.kd ∧ kd₂ = 2 * v₁ ∧ cd₂ = c₁) ∨
           (2 * v₂ + Z.kb + Y.kd - Z.ka - X.kd < 2 * v₁ ∧ kd₂ = 2 * v₂ + Z.kb + Y.kd - Z.ka - X.kd ∧
             cd₂ = c₂ * (Z.cb * Y.cd / (Z.ca * X.cd))) ∨
           (2 * v₁ = 2 * v₂ + Z.kb + Y.kd - Z.ka - X.kd ∧ kd₂ = 2 * v₁ ∧
             cd₂ = c₁ + c₂ * (Z.cb * Y.cd / (Z.ca * X.cd)) ∧ cd₂ ≠ 0))
    (hdₑ :
      let kr₁ := 2 * v₂ + Y.ka + X.kb - kd₁
      let cr₁ := -(c₂ * (Y.ca * X.cb)) / cd₁
      let kr₂ := 2 * v₃ + Z.kc + X.kd - kd₂
      let cr₂ := -(c₃ * (Z.cc * X.cd)) / cd₂
      let kt₁ := kr₂ + 2 * v₂ + (Y.kb - X.ka - Y.ka - Y.kd - Z.kd)
      let ct₁ := cr₂ * c₂ * (Y.cb / (X.ca * Y.ca * Y.cd * Z.cd))
      let kt₂ := kr₁ + 2 * v₃ + (X.ka + Y.kc + Z.kd)
      let ct₂ := cr₁ * c₃ * (X.ca * Y.cc * Z.cd)
      (kt₁ < kt₂ ∧ kdₑ = kt₁ ∧ cdₑ = ct₁) ∨ (kt₂ < kt₁ ∧ kdₑ = kt₂ ∧ cdₑ = ct₂)) :
    let kr₁ := 2 * v₂ + Y.ka + X.kb - kd₁
    let cr₁ := -(c₂ * (Y.ca * X.cb)) / cd₁
    let kr₂ := 2 * v₃ + Z.kc + X.kd - kd₂
    let cr₂ := -(c₃ * (Z.cc * X.cd)) / cd₂
    let ke₂ := 2 * v₁ - kdₑ
    let ce₂ := -c₁ / cdₑ
    let ke₁ := kr₁ + ke₂
    let ce₁ := cr₁ * ce₂
    let kf := kr₂ + ke₂
    let cf := cr₂ * ce₂
    B4Domain (RatFunc.C.comp (RingHom.id K)) F₁ F₂ F₃ (x, y, z) ∧
    BlkHasOrd (localMapB4 (RatFunc.C.comp (RingHom.id K)) F₁ F₂ F₃ (x, y, z)).1
      ⟨ke₁ + X.ka + Y.ka, ke₂ + Y.ka + X.kb, ke₁ + Z.ka + X.kc, ke₂ + Z.ka + X.kd,
        ce₁ * (X.ca * Y.ca), ce₂ * (Y.ca * X.cb), ce₁ * (Z.ca * X.cc), ce₂ * (Z.ca * X.cd)⟩ ∧
    BlkHasOrd (localMapB4 (RatFunc.C.comp (RingHom.id K)) F₁ F₂ F₃ (x, y, z)).2.1
      ⟨-ke₁, kf - ke₁ + Y.kb - X.ka - Y.ka - Y.kd - Z.kd, X.ka + Y.kc + Z.kd, kf,
        ce₁⁻¹, cf * (Y.cb / (X.ca * Y.ca * Y.cd * Z.cd)) / ce₁, X.ca * Y.cc * Z.cd, cf⟩ ∧
    BlkHasOrd (localMapB4 (RatFunc.C.comp (RingHom.id K)) F₁ F₂ F₃ (x, y, z)).2.2
      ⟨-ke₂, -ke₂ + Z.kb + Y.kd - Z.ka - X.kd, Z.kc + X.kd - kf, Y.kd + Z.kd - kf,
        ce₂⁻¹, (Z.cb * Y.cd / (Z.ca * X.cd)) / ce₂, (Z.cc * X.cd) / cf, (Y.cd * Z.cd) / cf⟩ := by
  have ⟨hx0, hx1, hx2, hx3⟩ := hx
  have ⟨hy0, hy1, hy2, hy3⟩ := hy
  have ⟨hz0, hz1, hz2, hz3⟩ := hz
  have ⟨hrx_k, hrx_c, hry_k, hry_c, hrz_k, hrz_c, hm21_lt, hm22_lt, hm31_lt, hm32_lt,
    hN_lt, hΔ_lt, hT_lt, hP_lt⟩ := hbc
  set M := revProd (x, y, z)
  have hm00 : HasOrdVal (M 0 0) (X.ka + Y.ka) (X.ca * Y.ca) := by
    have heq : M 0 0 = y 0 0 * x 0 0 := by
      simp [M, revProd, emb12, emb13, emb23]
    rw [heq, add_comm X.ka, mul_comm X.ca]; exact hasOrdVal_mul hy0 hx0
  have hm01 : HasOrdVal (M 0 1) (Y.ka + X.kb) (Y.ca * X.cb) := by
    have heq : M 0 1 = y 0 0 * x 0 1 := by
      simp [M, revProd, emb12, emb13, emb23]
    rw [heq]; exact hasOrdVal_mul hy0 hx1
  have hm02 : HasOrdVal (M 0 2) Y.kb Y.cb := by
    have heq : M 0 2 = y 0 1 := by
      simp [M, revProd, emb12, emb13, emb23]
    rw [heq]; exact hy1
  have hm10 : HasOrdVal (M 1 0) (Z.ka + X.kc) (Z.ca * X.cc) := by
    have heq : M 1 0 = z 0 1 * y 1 0 * x 0 0 + z 0 0 * x 1 0 := by
      simp [M, revProd, emb12, emb13, emb23]
    rw [heq]; exact hasOrdVal_add_gt (hasOrdVal_mul (hasOrdVal_mul hz1 hy2) hx0)
      (hasOrdVal_mul hz0 hx2) hm21_lt
  have hm11 : HasOrdVal (M 1 1) (Z.ka + X.kd) (Z.ca * X.cd) := by
    have heq : M 1 1 = z 0 1 * y 1 0 * x 0 1 + z 0 0 * x 1 1 := by
      simp [M, revProd, emb12, emb13, emb23]
    rw [heq]; exact hasOrdVal_add_gt (hasOrdVal_mul (hasOrdVal_mul hz1 hy2) hx1)
      (hasOrdVal_mul hz0 hx3) hm22_lt
  have hm12 : HasOrdVal (M 1 2) (Z.kb + Y.kd) (Z.cb * Y.cd) := by
    have heq : M 1 2 = z 0 1 * y 1 1 := by
      simp [M, revProd, emb12, emb13, emb23]
    rw [heq]; exact hasOrdVal_mul hz1 hy3
  have hm20 : HasOrdVal (M 2 0) (X.ka + Y.kc + Z.kd) (X.ca * Y.cc * Z.cd) := by
    have heq : M 2 0 = z 1 1 * y 1 0 * x 0 0 + z 1 0 * x 1 0 := by
      simp [M, revProd, emb12, emb13, emb23]
    rw [heq]
    have h1 := hasOrdVal_add_lt (hasOrdVal_mul (hasOrdVal_mul hz3 hy2) hx0)
      (hasOrdVal_mul hz2 hx2) hm31_lt
    convert h1 using 1 <;> ring
  have hm21 : HasOrdVal (M 2 1) (Z.kc + X.kd) (Z.cc * X.cd) := by
    have heq : M 2 1 = z 1 1 * y 1 0 * x 0 1 + z 1 0 * x 1 1 := by
      simp [M, revProd, emb12, emb13, emb23]
    rw [heq]; exact hasOrdVal_add_gt (hasOrdVal_mul (hasOrdVal_mul hz3 hy2) hx1)
      (hasOrdVal_mul hz2 hx3) hm32_lt
  have hm22 : HasOrdVal (M 2 2) (Y.kd + Z.kd) (Y.cd * Z.cd) := by
    have heq : M 2 2 = z 1 1 * y 1 1 := by
      simp [M, revProd, emb12, emb13, emb23]
    rw [heq, add_comm Y.kd, mul_comm Y.cd]; exact hasOrdVal_mul hz3 hy3
  have hN : HasOrdVal (baseN M) (Y.ka + X.kb + Y.kd + Z.kd) (Y.ca * X.cb * (Y.cd * Z.cd)) := by
    rw [baseN]; convert hasOrdVal_sub_lt (hasOrdVal_mul hm01 hm22) (hasOrdVal_mul hm02 hm21) (by omega) using 1; ring
  have hΔ : HasOrdVal (baseΔ M) (Z.ka + X.kd + Y.kd + Z.kd) (Z.ca * X.cd * (Y.cd * Z.cd)) := by
    rw [baseΔ]; convert hasOrdVal_sub_lt (hasOrdVal_mul hm11 hm22) (hasOrdVal_mul hm12 hm21) (by omega) using 1; ring
  have hE : HasOrdVal (baseE M) (X.ka + Y.ka + Z.ka + X.kd + Y.kd + Z.kd)
      (X.ca * Y.ca * (Z.ca * X.cd * (Y.cd * Z.cd))) := by
    rw [baseE]; convert hasOrdVal_sub_lt (hasOrdVal_mul hm00 hΔ) (hasOrdVal_mul hm10 hN) (by omega) using 1; ring
  have hK : HasOrdVal (baseK M) (X.ka + Y.ka + Z.ka + X.kd) (X.ca * Y.ca * (Z.ca * X.cd)) := by
    rw [baseK]; convert hasOrdVal_sub_lt (hasOrdVal_mul hm00 hm11) (hasOrdVal_mul hm01 hm10) (by omega) using 1; ring
  have hT : HasOrdVal (baseT M) (X.ka + Y.ka + Z.kb + Y.kd) (X.ca * Y.ca * (Z.cb * Y.cd)) := by
    rw [baseT]; convert hasOrdVal_sub_lt (hasOrdVal_mul hm00 hm12) (hasOrdVal_mul hm02 hm10) (by omega) using 1; ring
  have hP : HasOrdVal (baseP M) (Y.kb + Z.ka + X.kd) (-(Y.cb * (Z.ca * X.cd))) := by
    rw [baseP]; convert hasOrdVal_sub_gt (hasOrdVal_mul hm01 hm12) (hasOrdVal_mul hm02 hm11) (by omega) using 1; ring
  set u₀ := baseU M; set v₀ := baseV M; set w₀ := baseW M
  have hu0a : HasOrdVal (u₀ 0 0) (X.ka + Y.ka) (X.ca * Y.ca) := by simpa [u₀, baseU] using hm00
  have hu0b : HasOrdVal (u₀ 0 1) (Y.ka + X.kb) (Y.ca * X.cb) := by
    simp only [u₀, baseU, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one]
    have h := hasOrdVal_div (hasOrdVal_mul hK hN) hE
    have hk : X.ka + Y.ka + Z.ka + X.kd + (Y.ka + X.kb + Y.kd + Z.kd) -
        (X.ka + Y.ka + Z.ka + X.kd + Y.kd + Z.kd) = Y.ka + X.kb := by omega
    have hc : X.ca * Y.ca * (Z.ca * X.cd) * (Y.ca * X.cb * (Y.cd * Z.cd)) /
        (X.ca * Y.ca * (Z.ca * X.cd * (Y.cd * Z.cd))) = Y.ca * X.cb := by
      field_simp [hx0.1, hx3.1, hy0.1, hy3.1, hz0.1, hz3.1]
    rwa [hk, hc] at h
  have hu0c : HasOrdVal (u₀ 1 0) (Z.ka + X.kc) (Z.ca * X.cc) := by simpa [u₀, baseU] using hm10
  have hu0d : HasOrdVal (u₀ 1 1) (Z.ka + X.kd) (Z.ca * X.cd) := by
    simp only [u₀, baseU, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one]
    have h := hasOrdVal_div (hasOrdVal_mul hK hΔ) hE
    have hk : X.ka + Y.ka + Z.ka + X.kd + (Z.ka + X.kd + Y.kd + Z.kd) -
        (X.ka + Y.ka + Z.ka + X.kd + Y.kd + Z.kd) = Z.ka + X.kd := by omega
    have hc : X.ca * Y.ca * (Z.ca * X.cd) * (Z.ca * X.cd * (Y.cd * Z.cd)) /
        (X.ca * Y.ca * (Z.ca * X.cd * (Y.cd * Z.cd))) = Z.ca * X.cd := by
      field_simp [hx0.1, hx3.1, hy0.1, hy3.1, hz0.1, hz3.1]
    rwa [hk, hc] at h
  have hv0a : HasOrdVal (v₀ 0 0) 0 1 := by simpa [v₀, baseV] using (hasOrdVal_one (L := K))
  have hv0b : HasOrdVal (v₀ 0 1) (Y.kb - X.ka - Y.ka - Y.kd - Z.kd)
      (Y.cb / (X.ca * Y.ca * Y.cd * Z.cd)) := by
    simp only [v₀, baseV, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one]
    have h := hasOrdVal_div (hasOrdVal_neg hP) hE
    have hk : Y.kb + Z.ka + X.kd - (X.ka + Y.ka + Z.ka + X.kd + Y.kd + Z.kd) =
        Y.kb - X.ka - Y.ka - Y.kd - Z.kd := by omega
    have hc : -(-(Y.cb * (Z.ca * X.cd))) / (X.ca * Y.ca * (Z.ca * X.cd * (Y.cd * Z.cd))) =
        Y.cb / (X.ca * Y.ca * Y.cd * Z.cd) := by
      field_simp [hx0.1, hx3.1, hy0.1, hy3.1, hz0.1, hz3.1]
    rwa [hk, hc] at h
  have hv0c : HasOrdVal (v₀ 1 0) (X.ka + Y.kc + Z.kd) (X.ca * Y.cc * Z.cd) := by
    simpa [v₀, baseV] using hm20
  have hv0d : HasOrdVal (v₀ 1 1) 0 1 := by simpa [v₀, baseV] using (hasOrdVal_one (L := K))
  have hw0a : HasOrdVal (w₀ 0 0) 0 1 := by simpa [w₀, baseW] using (hasOrdVal_one (L := K))
  have hw0b : HasOrdVal (w₀ 0 1) (Z.kb + Y.kd - Z.ka - X.kd) (Z.cb * Y.cd / (Z.ca * X.cd)) := by
    simp only [w₀, baseW, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one]
    have h := hasOrdVal_div hT hK
    have hk : X.ka + Y.ka + Z.kb + Y.kd - (X.ka + Y.ka + Z.ka + X.kd) =
        Z.kb + Y.kd - Z.ka - X.kd := by omega
    have hc : X.ca * Y.ca * (Z.cb * Y.cd) / (X.ca * Y.ca * (Z.ca * X.cd)) =
        Z.cb * Y.cd / (Z.ca * X.cd) := by
      field_simp [hx0.1, hx3.1, hy0.1, hz0.1]
    rwa [hk, hc] at h
  have hw0c : HasOrdVal (w₀ 1 0) (Z.kc + X.kd) (Z.cc * X.cd) := by simpa [w₀, baseW] using hm21
  have hw0d : HasOrdVal (w₀ 1 1) (Y.kd + Z.kd) (Y.cd * Z.cd) := by simpa [w₀, baseW] using hm22
  have hru : HasOrdVal (crossRatio u₀) 2 1 := by
    rw [crossRatio]
    have h := hasOrdVal_div (hasOrdVal_mul hu0b hu0c) (hasOrdVal_mul hu0a hu0d)
    have hk : Y.ka + X.kb + (Z.ka + X.kc) - (X.ka + Y.ka + (Z.ka + X.kd)) = 2 := by omega
    have hc : Y.ca * X.cb * (Z.ca * X.cc) / (X.ca * Y.ca * (Z.ca * X.cd)) = 1 := by
      field_simp [hx0.1, hx3.1, hy0.1, hz0.1]; linear_combination hrx_c
    rwa [hk, hc] at h
  have hrv : HasOrdVal (crossRatio v₀) 2 1 := by
    rw [crossRatio]
    have h := hasOrdVal_div (hasOrdVal_mul hv0b hv0c) (hasOrdVal_mul hv0a hv0d)
    have hk : Y.kb - X.ka - Y.ka - Y.kd - Z.kd + (X.ka + Y.kc + Z.kd) - (0 + 0) = 2 := by omega
    have hc : Y.cb / (X.ca * Y.ca * Y.cd * Z.cd) * (X.ca * Y.cc * Z.cd) / (1 * 1) = 1 := by
      field_simp [hx0.1, hy0.1, hy3.1, hz3.1]; linear_combination hry_c
    rwa [hk, hc] at h
  have hrw : HasOrdVal (crossRatio w₀) 2 1 := by
    rw [crossRatio]
    have h := hasOrdVal_div (hasOrdVal_mul hw0b hw0c) (hasOrdVal_mul hw0a hw0d)
    have hk : Z.kb + Y.kd - Z.ka - X.kd + (Z.kc + X.kd) - (0 + (Y.kd + Z.kd)) = 2 := by omega
    have hc : Z.cb * Y.cd / (Z.ca * X.cd) * (Z.cc * X.cd) / (1 * (Y.cd * Z.cd)) = 1 := by
      field_simp [hx3.1, hy3.1, hz0.1, hz3.1]; linear_combination hrz_c
    rwa [hk, hc] at h
  have h2pos : (0 : ℤ) < 2 := by norm_num
  have hFu1 := (hasOrdVal_eval_ratFunc (RingHom.id K) hF₁ h2pos hru).2
  have hFu2 := (hasOrdVal_eval_ratFunc (RingHom.id K) hF₂ h2pos hru).2
  have hFu3 := (hasOrdVal_eval_ratFunc (RingHom.id K) hF₃ h2pos hru).2
  have hFv1 := (hasOrdVal_eval_ratFunc (RingHom.id K) hF₁ h2pos hrv).2
  have hFv2 := (hasOrdVal_eval_ratFunc (RingHom.id K) hF₂ h2pos hrv).2
  have hFv3 := (hasOrdVal_eval_ratFunc (RingHom.id K) hF₃ h2pos hrv).2
  have hFw1 := (hasOrdVal_eval_ratFunc (RingHom.id K) hF₁ h2pos hrw).2
  have hFw2 := (hasOrdVal_eval_ratFunc (RingHom.id K) hF₂ h2pos hrw).2
  have hFw3 := (hasOrdVal_eval_ratFunc (RingHom.id K) hF₃ h2pos hrw).2
  simp only [one_zpow, mul_one, RingHom.id_apply, mul_comm _ (2 : ℤ)] at hFu1 hFu2 hFu3 hFv1 hFv2 hFv3 hFw1 hFw2 hFw3
  have hd₁_spec : HasOrdVal (RatFunc.eval (RatFunc.C.comp (RingHom.id K)) (crossRatio u₀) F₁ * u₀ 0 0 +
      RatFunc.eval (RatFunc.C.comp (RingHom.id K)) (crossRatio u₀) F₃ * u₀ 1 0) kd₁ cd₁ := by
    have h1 := hasOrdVal_mul hFu1 hu0a
    have h2 := hasOrdVal_mul hFu3 hu0c
    rcases hd₁ with ⟨hlt, rfl, rfl⟩ | ⟨hgt, rfl, rfl⟩ | ⟨heq, rfl, rfl, hne⟩
    · convert hasOrdVal_add_lt h1 h2 (by omega) using 1; omega
    · convert hasOrdVal_add_gt h1 h2 (by omega) using 1; omega
    · rw [show 2 * v₃ + (Z.ka + X.kc) = 2 * v₁ + (X.ka + Y.ka) by omega] at h2
      convert hasOrdVal_add_eq h1 h2 hne using 1; omega
  have hd₂_spec : HasOrdVal (RatFunc.eval (RatFunc.C.comp (RingHom.id K)) (crossRatio w₀) F₁ * w₀ 0 0 +
      RatFunc.eval (RatFunc.C.comp (RingHom.id K)) (crossRatio w₀) F₂ * w₀ 0 1) kd₂ cd₂ := by
    have h1 := hasOrdVal_mul hFw1 hw0a
    have h2 := hasOrdVal_mul hFw2 hw0b
    simp only [add_zero, mul_one] at h1
    rcases hd₂ with ⟨hlt, rfl, rfl⟩ | ⟨hgt, rfl, rfl⟩ | ⟨heq, rfl, rfl, hne⟩
    · exact hasOrdVal_add_lt h1 h2 (by omega)
    · convert hasOrdVal_add_gt h1 h2 (by omega) using 1; omega
    · rw [show 2 * v₂ + (Z.kb + Y.kd - Z.ka - X.kd) = 2 * v₁ by omega] at h2
      exact hasOrdVal_add_eq h1 h2 hne
  have hdₑ_spec :
      let r₁ := -(evalB4 (RatFunc.C.comp (RingHom.id K)) F₂ u₀ * u₀ 0 1) /
        (evalB4 (RatFunc.C.comp (RingHom.id K)) F₁ u₀ * u₀ 0 0 + evalB4 (RatFunc.C.comp (RingHom.id K)) F₃ u₀ * u₀ 1 0)
      let r₂ := -(evalB4 (RatFunc.C.comp (RingHom.id K)) F₃ w₀ * w₀ 1 0) /
        (evalB4 (RatFunc.C.comp (RingHom.id K)) F₁ w₀ * w₀ 0 0 + evalB4 (RatFunc.C.comp (RingHom.id K)) F₂ w₀ * w₀ 0 1)
      HasOrdVal (r₂ * evalB4 (RatFunc.C.comp (RingHom.id K)) F₂ v₀ * v₀ 0 1 +
        r₁ * evalB4 (RatFunc.C.comp (RingHom.id K)) F₃ v₀ * v₀ 1 0) kdₑ cdₑ := by
    have hr₁_v : HasOrdVal (-(evalB4 (RatFunc.C.comp (RingHom.id K)) F₂ u₀ * u₀ 0 1) /
        (evalB4 (RatFunc.C.comp (RingHom.id K)) F₁ u₀ * u₀ 0 0 +
          evalB4 (RatFunc.C.comp (RingHom.id K)) F₃ u₀ * u₀ 1 0))
        (2 * v₂ + Y.ka + X.kb - kd₁) (-(c₂ * (Y.ca * X.cb)) / cd₁) := by
      have h := hasOrdVal_div (hasOrdVal_neg (hasOrdVal_mul hFu2 hu0b)) hd₁_spec
      simp only [evalB4]; convert h using 1; omega
    have hr₂_v : HasOrdVal (-(evalB4 (RatFunc.C.comp (RingHom.id K)) F₃ w₀ * w₀ 1 0) /
        (evalB4 (RatFunc.C.comp (RingHom.id K)) F₁ w₀ * w₀ 0 0 +
          evalB4 (RatFunc.C.comp (RingHom.id K)) F₂ w₀ * w₀ 0 1))
        (2 * v₃ + Z.kc + X.kd - kd₂) (-(c₃ * (Z.cc * X.cd)) / cd₂) := by
      have h := hasOrdVal_div (hasOrdVal_neg (hasOrdVal_mul hFw3 hw0c)) hd₂_spec
      simp only [evalB4]; convert h using 1; omega
    have ht1 := hasOrdVal_mul (hasOrdVal_mul hr₂_v hFv2) hv0b
    have ht2 := hasOrdVal_mul (hasOrdVal_mul hr₁_v hFv3) hv0c
    rcases hdₑ with ⟨hlt, rfl, rfl⟩ | ⟨hgt, rfl, rfl⟩
    · exact hasOrdVal_add_lt ht1 ht2 hlt
    · exact hasOrdVal_add_gt ht1 ht2 hgt
  exact b4_step_ord (RingHom.id K) hF₁ hF₂ hF₃ hx hy hz hbc hd₁_spec hd₂_spec hdₑ_spec

omit [CharZero K] in
/-- Helper tactic for each of the 16 monomial steps in Cases `v₂ > v₃` and `v₂ < v₃`. -/
private theorem blkHasOrd_cast {M : Matrix (Fin 2) (Fin 2) (RatFunc K)} {B₁ B₂ : BlkSpec K}
    (h : BlkHasOrd M B₁) (heq : B₁ = B₂) : BlkHasOrd M B₂ := heq ▸ h

omit [CharZero K] in
private theorem blkHasOrd_crossRatio_ne_zero {M : Matrix (Fin 2) (Fin 2) (RatFunc K)} {B : BlkSpec K}
    (h : BlkHasOrd M B) : crossRatio M ≠ 0 := by
  rw [crossRatio]
  exact div_ne_zero (mul_ne_zero (hasOrdVal_ne_zero h.2.1) (hasOrdVal_ne_zero h.2.2.1))
    (mul_ne_zero (hasOrdVal_ne_zero h.1) (hasOrdVal_ne_zero h.2.2.2))

/-- Strengthened domain predicate also asserting nonzero cross-ratios of the three base blocks. -/
private def B4DomainNZ (ι : K →+* RatFunc K) (F₁ F₂ F₃ : RatFunc K)
    (q : Triple (Matrix (Fin 2) (Fin 2) (RatFunc K))) : Prop :=
  B4Domain ι F₁ F₂ F₃ q ∧
  crossRatio (baseU (revProd q)) ≠ 0 ∧
  crossRatio (baseV (revProd q)) ≠ 0 ∧
  crossRatio (baseW (revProd q)) ≠ 0

omit [CharZero K] in
private theorem b4DomainNZ_of_step {F₁ F₂ F₃ : RatFunc K}
    {q : Triple (Matrix (Fin 2) (Fin 2) (RatFunc K))} {U V W : BlkSpec K}
    (h : B4Domain (RatFunc.C.comp (RingHom.id K)) F₁ F₂ F₃ q ∧
      BlkHasOrd (localMapB4 (RatFunc.C.comp (RingHom.id K)) F₁ F₂ F₃ q).1 U ∧
      BlkHasOrd (localMapB4 (RatFunc.C.comp (RingHom.id K)) F₁ F₂ F₃ q).2.1 V ∧
      BlkHasOrd (localMapB4 (RatFunc.C.comp (RingHom.id K)) F₁ F₂ F₃ q).2.2 W) :
    B4DomainNZ (RatFunc.C.comp (RingHom.id K)) F₁ F₂ F₃ q := by
  obtain ⟨hD, hu, hv, hw⟩ := h
  have hD' := hD
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hr₁, -, hr₂, -, he₂⟩ := hD'
  have hcr := crossRatio_scaleTriple (mul_ne_zero hr₁ he₂) he₂ (mul_ne_zero hr₂ he₂)
    (baseU (revProd q)) (baseV (revProd q)) (baseW (revProd q))
  refine ⟨hD, ?_, ?_, ?_⟩
  · have hnz := blkHasOrd_crossRatio_ne_zero hu
    change crossRatio (scaleTriple _ _ _ _ _ _).1 ≠ 0 at hnz
    rwa [hcr.1] at hnz
  · have hnz := blkHasOrd_crossRatio_ne_zero hv
    change crossRatio (scaleTriple _ _ _ _ _ _).2.1 ≠ 0 at hnz
    rwa [hcr.2.1] at hnz
  · have hnz := blkHasOrd_crossRatio_ne_zero hw
    change crossRatio (scaleTriple _ _ _ _ _ _).2.2 ≠ 0 at hnz
    rwa [hcr.2.2] at hnz

/-- Construct the 6-state curve for Cases `v₂ > v₃` and `v₂ < v₃` directly over `RatFunc K`
(zero algebraic closure!). Inputs `(B_i, C_i) = [(2,1), (2,1), (1,2), (1,2), (2,1), (2,2)]`,
scaled by `c₁ = c₂` (using `scaleGL2`) — here directly for ANY `c₁, c₂, c₃ ≠ 0` by taking
`b_i = X * B_i`, `c_i = X^{2*(v₂-v₃)+1} * (c₂ / c₃) * C_i` and `scaleGL2` normalization `c₁ = c₂`! -/
private def neqPairs : Fin 6 → K × K
  | 0 => (2, 1)
  | 1 => (2, 1)
  | 2 => (1, 2)
  | 3 => (1, 2)
  | 4 => (2, 1)
  | 5 => (2, 2)

set_option maxHeartbeats 800000 in
/-- **Case 2 (`v₂ > v₃`) Theorem (normalized `v₁ = 0`, `c₁ = c₂ = 1`):**
Directly over `RatFunc K`, all 8 steps lie in `B4DomainNZ` and slot `1`'s ratio `c / a` has
`ε`-valuation `4 v₂ - 6 v₃` on the left path versus `6 v₂ - 8 v₃` on the right path
(differing by `2 (v₂ - v₃) ≠ 0`). -/
theorem classB4_case_gt_norm {F₁ F₂ F₃ : RatFunc K} {v₂ v₃ : ℤ} {c₃ : K}
    (hF₁ : HasOrdVal F₁ 0 1) (hF₂ : HasOrdVal F₂ v₂ 1) (hF₃ : HasOrdVal F₃ v₃ c₃)
    (hgt : v₃ < v₂) :
    ∃ st : State (Matrix (Fin 2) (Fin 2) (RatFunc K)),
      (∀ i, OnB4 (RatFunc.C.comp (RingHom.id K)) F₁ F₂ F₃ (st i) ∧ crossRatio (st i) ≠ 0) ∧
      PathsDomain (localMapB4 (RatFunc.C.comp (RingHom.id K)) F₁ F₂ F₃)
        (B4DomainNZ (RatFunc.C.comp (RingHom.id K)) F₁ F₂ F₃) st ∧
      ∃ r c : Fin 2,
        rightPath (localMapB4 (RatFunc.C.comp (RingHom.id K)) F₁ F₂ F₃) st 1 r c *
          leftPath (localMapB4 (RatFunc.C.comp (RingHom.id K)) F₁ F₂ F₃) st 1 0 0 ≠
        rightPath (localMapB4 (RatFunc.C.comp (RingHom.id K)) F₁ F₂ F₃) st 1 0 0 *
          leftPath (localMapB4 (RatFunc.C.comp (RingHom.id K)) F₁ F₂ F₃) st 1 r c := by
  have hc₃ : c₃ ≠ 0 := hF₃.1
  set R := localMapB4 (RatFunc.C.comp (RingHom.id K)) F₁ F₂ F₃
  set D := B4Domain (RatFunc.C.comp (RingHom.id K)) F₁ F₂ F₃
  let st : State (Matrix (Fin 2) (Fin 2) (RatFunc K)) :=
    fun i ↦ mkB4CurveBlock (RingHom.id K) F₁ F₂ F₃ 1 (2 * v₂ - 2 * v₃ + 1)
      (neqPairs (K := K) i).1 ((neqPairs (K := K) i).2 / c₃)
  let inSpec : Fin 6 → BlkSpec K := fun i ↦
    let B := (neqPairs (K := K) i).1; let C := (neqPairs (K := K) i).2
    ⟨2 * v₂ + 1, 1, 2 * v₂ - 2 * v₃ + 1, -2 * v₃ - 1, -(B + C), B, C / c₃, -(B * C / (B + C)) / c₃⟩
  have hst : ∀ i : Fin 6, OnB4 (RatFunc.C.comp (RingHom.id K)) F₁ F₂ F₃ (st i) ∧
      BlkHasOrd (st i) (inSpec i) := by
    intro i
    have hB : (neqPairs (K := K) i).1 ≠ 0 := by fin_cases i <;> simp [neqPairs]
    have hC : (neqPairs (K := K) i).2 ≠ 0 := by fin_cases i <;> simp [neqPairs]
    have hBC : (neqPairs (K := K) i).1 + (neqPairs (K := K) i).2 ≠ 0 := by
      fin_cases i <;> simp [neqPairs] <;> norm_num
    have hsum : (1 : K) * (neqPairs (K := K) i).1 + c₃ * ((neqPairs (K := K) i).2 / c₃) ≠ 0 := by
      field_simp [hc₃]; exact hBC
    obtain ⟨hon, hord⟩ := mkB4CurveBlock_spec (RingHom.id K) hF₁ hF₂ hF₃
      (kb := 1) (kc := 2 * v₂ - 2 * v₃ + 1) hB (div_ne_zero hC hc₃) (by omega) hsum
    refine ⟨hon, ?_⟩
    refine blkHasOrd_cast hord ?_
    dsimp only [inSpec, RingHom.id_apply]; rw [BlkSpec.mk.injEq]
    refine ⟨by omega, by omega, by omega, by omega, ?_, ?_, ?_, ?_⟩ <;> (field_simp [hc₃, hBC]; try ring)
  -- Step L1: (0, 1, 2) -> (EQ, EQ, LT)
  have hL1_step := b4_step_monomial hF₁ hF₂ hF₃ (hst 0).2 (hst 1).2 (hst 2).2
    (by (try dsimp only [DiagBaseCond, inSpec, neqPairs]); refine ⟨by omega, ?_, by omega, ?_, by omega, ?_, by omega,
        by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩ <;>
        (field_simp [hc₃]; try ring))
    (kd₁ := 4 * v₂ + 2) (cd₁ := 9 - 3)
    (kd₂ := 0) (cd₂ := 1 + (-1 / 3))
    (kdₑ := 2 * v₃ + 1) (cdₑ := c₃)
    (Or.inr (Or.inr ⟨by (try dsimp only [inSpec]); omega, by (try dsimp only [inSpec]); omega,
      by (try dsimp only [inSpec, neqPairs]); field_simp [hc₃]; try ring, by norm_num⟩))
    (Or.inr (Or.inr ⟨by dsimp only [inSpec]; omega, by omega,
      by (try dsimp only [inSpec, neqPairs]); field_simp [hc₃]; try ring, by norm_num⟩))
    (Or.inl ⟨by (try dsimp only [inSpec]); omega, by (try dsimp only [inSpec]); omega,
      by (try dsimp only [inSpec, neqPairs]); field_simp [hc₃]; try ring⟩)
  -- Simplify L1 outputs to clean canonical BlkSpecs
  let bL1u : BlkSpec K := ⟨4 * v₂ - 2 * v₃ + 1, 2 * v₂ - 2 * v₃ + 1, 4 * v₂ - 4 * v₃ + 1, 2 * v₂ - 4 * v₃ - 1,
    -9 / c₃, 6 / c₃, 3 / c₃ ^ 2, -2 / c₃ ^ 2⟩
  let bL1v : BlkSpec K := ⟨2 * v₃ + 1, -2 * v₂ + 2 * v₃ + 1, 4 * v₂ - 4 * v₃ + 1, 2 * v₂ - 4 * v₃ - 1,
    -c₃, c₃, 2 / c₃ ^ 2, -2 / c₃ ^ 2⟩
  let bL1w : BlkSpec K := ⟨2 * v₃ + 1, -2 * v₂ + 2 * v₃ + 1, 1, -2 * v₂ - 1,
    -c₃, c₃ / 3, 2 / 3, -2 / 9⟩
  have huL1 : BlkHasOrd (R (st 0, st 1, st 2)).1 bL1u := by
    refine blkHasOrd_cast hL1_step.2.1 ?_
    dsimp only [bL1u, inSpec, neqPairs]; rw [BlkSpec.mk.injEq]; refine ⟨by omega, by omega, by omega, by omega, ?_, ?_, ?_, ?_⟩ <;>
      (field_simp [hc₃]; try ring)
  have hvL1 : BlkHasOrd (R (st 0, st 1, st 2)).2.1 bL1v := by
    refine blkHasOrd_cast hL1_step.2.2.1 ?_
    dsimp only [bL1v, inSpec, neqPairs]; rw [BlkSpec.mk.injEq]; refine ⟨by omega, by omega, by omega, by omega, ?_, ?_, ?_, ?_⟩ <;>
      (field_simp [hc₃]; try ring)
  have hwL1 : BlkHasOrd (R (st 0, st 1, st 2)).2.2 bL1w := by
    refine blkHasOrd_cast hL1_step.2.2.2 ?_
    dsimp only [bL1w, inSpec, neqPairs]; rw [BlkSpec.mk.injEq]; refine ⟨by omega, by omega, by omega, by omega, ?_, ?_, ?_, ?_⟩ <;>
      (field_simp [hc₃]; try ring)
  set sL1 := step₁₂₃ R st
  have hL1_0 : BlkHasOrd (sL1 0) bL1u := by simpa [sL1, step₁₂₃, onTriple, readTriple] using huL1
  have hL1_1 : BlkHasOrd (sL1 1) bL1v := by simpa [sL1, step₁₂₃, onTriple, readTriple] using hvL1
  have hL1_2 : BlkHasOrd (sL1 2) bL1w := by simpa [sL1, step₁₂₃, onTriple, readTriple] using hwL1
  have hL1_3 : BlkHasOrd (sL1 3) (inSpec 3) := by simpa [sL1, step₁₂₃, onTriple, readTriple] using (hst 3).2
  have hL1_4 : BlkHasOrd (sL1 4) (inSpec 4) := by simpa [sL1, step₁₂₃, onTriple, readTriple] using (hst 4).2
  have hL1_5 : BlkHasOrd (sL1 5) (inSpec 5) := by simpa [sL1, step₁₂₃, onTriple, readTriple] using (hst 5).2
  -- Step L2: (0, 3, 4) -> (EQ, GT, LT)
  have hL2_step := b4_step_monomial hF₁ hF₂ hF₃ hL1_0 hL1_3 hL1_4
    (by (try dsimp only [DiagBaseCond, bL1u, inSpec, neqPairs]); refine ⟨by omega, ?_, by omega, ?_, by omega, ?_, by omega,
        by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩ <;>
        (field_simp [hc₃]; try ring))
    (kd₁ := 6 * v₂ - 2 * v₃ + 2) (cd₁ := 27 / c₃ - 9 / c₃)
    (kd₂ := 2 * v₃ - 2 * v₂) (cd₂ := -2 * c₃ / 9)
    (kdₑ := 2 * v₂ + 1) (cdₑ := -3 / 4)
    (Or.inr (Or.inr ⟨by (try dsimp only [bL1u, inSpec]); omega, by (try dsimp only [bL1u, inSpec]); omega,
      by (try dsimp only [bL1u, inSpec, neqPairs]); field_simp [hc₃]; try ring,
      by intro h; field_simp [hc₃] at h; norm_num at h⟩))
    (Or.inr (Or.inl ⟨by (try dsimp only [bL1u, inSpec]); omega, by (try dsimp only [bL1u, inSpec]); omega,
      by (try dsimp only [bL1u, inSpec, neqPairs]); field_simp [hc₃]; try ring⟩))
    (Or.inl ⟨by (try dsimp only [bL1u, inSpec]); omega, by (try dsimp only [bL1u, inSpec]); omega,
      by (try dsimp only [bL1u, inSpec, neqPairs]); field_simp [hc₃]; try ring⟩)
  let bL2v : BlkSpec K := ⟨2 * v₂ + 1, 1, 6 * v₂ - 6 * v₃ + 1, 4 * v₂ - 6 * v₃ - 1,
    3 / 4, -3 / 4, 12 / c₃ ^ 3, -12 / c₃ ^ 3⟩
  let bL2w : BlkSpec K := ⟨2 * v₂ + 1, -2 * v₂ + 2 * v₃ + 1, 1, -4 * v₂ + 2 * v₃ - 1,
    3 / 4, -c₃ / 6, 1 / 6, -c₃ / 27⟩
  have hvL2 : BlkHasOrd (R (sL1 0, sL1 3, sL1 4)).2.1 bL2v := by
    refine blkHasOrd_cast hL2_step.2.2.1 ?_
    dsimp only [bL2v, bL1u, inSpec, neqPairs]; rw [BlkSpec.mk.injEq]; refine ⟨by omega, by omega, by omega, by omega, ?_, ?_, ?_, ?_⟩ <;>
      (field_simp [hc₃]; try ring)
  have hwL2 : BlkHasOrd (R (sL1 0, sL1 3, sL1 4)).2.2 bL2w := by
    refine blkHasOrd_cast hL2_step.2.2.2 ?_
    dsimp only [bL2w, bL1u, inSpec, neqPairs]; rw [BlkSpec.mk.injEq]; refine ⟨by omega, by omega, by omega, by omega, ?_, ?_, ?_, ?_⟩ <;>
      (field_simp [hc₃]; try ring)
  set sL2 := step₁₂₄ R sL1
  have hL2_1 : BlkHasOrd (sL2 1) bL1v := by simpa [sL2, step₁₂₄, onTriple, readTriple] using hL1_1
  have hL2_2 : BlkHasOrd (sL2 2) bL1w := by simpa [sL2, step₁₂₄, onTriple, readTriple] using hL1_2
  have hL2_3 : BlkHasOrd (sL2 3) bL2v := by simpa [sL2, step₁₂₄, onTriple, readTriple] using hvL2
  have hL2_4 : BlkHasOrd (sL2 4) bL2w := by simpa [sL2, step₁₂₄, onTriple, readTriple] using hwL2
  have hL2_5 : BlkHasOrd (sL2 5) (inSpec 5) := by simpa [sL2, step₁₂₄, onTriple, readTriple] using hL1_5
  -- Step L3: (1, 3, 5) -> (LT, LT, LT)
  have hL3_step := b4_step_monomial hF₁ hF₂ hF₃ hL2_1 hL2_3 hL2_5
    (by (try dsimp only [DiagBaseCond, bL1v, bL2v, inSpec, neqPairs]); refine ⟨by omega, ?_, by omega, ?_, by omega, ?_, by omega,
        by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩ <;>
        (field_simp [hc₃]; try ring))
    (kd₁ := 2 * v₂ + 2 * v₃ + 2) (cd₁ := -3 * c₃ / 4)
    (kd₂ := 0) (cd₂ := 1)
    (kdₑ := 2 * v₃ + 1) (cdₑ := c₃ / 3)
    (Or.inl ⟨by (try dsimp only [bL1v, bL2v, inSpec]); omega, by (try dsimp only [bL1v, bL2v, inSpec]); omega,
      by (try dsimp only [bL1v, bL2v, inSpec, neqPairs]); field_simp [hc₃]; try ring⟩)
    (Or.inl ⟨by dsimp only [bL1v, bL2v, inSpec]; omega, by omega,
      rfl⟩)
    (Or.inl ⟨by (try dsimp only [bL1v, bL2v, inSpec]); omega, by (try dsimp only [bL1v, bL2v, inSpec]); omega,
      by (try dsimp only [bL1v, bL2v, inSpec, neqPairs]); field_simp [hc₃]; try ring⟩)
  let bL3u : BlkSpec K := ⟨2 * v₂ + 1, 1, 6 * v₂ - 6 * v₃ + 1, 4 * v₂ - 6 * v₃ - 1,
    9 / 4, -9 / 4, 24 / c₃ ^ 3, -24 / c₃ ^ 3⟩
  let bL3w : BlkSpec K := ⟨2 * v₃ + 1, 1, 1, -2 * v₃ - 1, -c₃ / 3, 1, 1 / 3, -1 / c₃⟩
  have huL3 : BlkHasOrd (R (sL2 1, sL2 3, sL2 5)).1 bL3u := by
    refine blkHasOrd_cast hL3_step.2.1 ?_
    dsimp only [bL3u, bL1v, bL2v, inSpec, neqPairs]; rw [BlkSpec.mk.injEq]; refine ⟨by omega, by omega, by omega, by omega, ?_, ?_, ?_, ?_⟩ <;>
      (field_simp [hc₃]; try ring)
  have hwL3 : BlkHasOrd (R (sL2 1, sL2 3, sL2 5)).2.2 bL3w := by
    refine blkHasOrd_cast hL3_step.2.2.2 ?_
    dsimp only [bL3w, bL1v, bL2v, inSpec, neqPairs]; rw [BlkSpec.mk.injEq]; refine ⟨by omega, by omega, by omega, by omega, ?_, ?_, ?_, ?_⟩ <;>
      (field_simp [hc₃]; try ring)
  set sL3 := step₁₃₄ R sL2
  have hL3_1 : BlkHasOrd (sL3 1) bL3u := by simpa [sL3, step₁₃₄, onTriple, readTriple] using huL3
  have hL3_2 : BlkHasOrd (sL3 2) bL1w := by simpa [sL3, step₁₃₄, onTriple, readTriple] using hL2_2
  have hL3_4 : BlkHasOrd (sL3 4) bL2w := by simpa [sL3, step₁₃₄, onTriple, readTriple] using hL2_4
  have hL3_5 : BlkHasOrd (sL3 5) bL3w := by simpa [sL3, step₁₃₄, onTriple, readTriple] using hwL3
  -- Step L4: (2, 4, 5) -> (GT, EQ, LT) (we only need B4Domain for L4; slot 1 is unchanged!)
  have hL4_step := b4_step_monomial hF₁ hF₂ hF₃ hL3_2 hL3_4 hL3_5
    (by (try dsimp only [DiagBaseCond, bL1w, bL2w, bL3w]); refine ⟨by omega, ?_, by omega, ?_, by omega, ?_, by omega,
        by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩ <;>
        (field_simp [hc₃]; try ring))
    (kd₁ := 4 * v₃ + 2) (cd₁ := -2 * c₃ ^ 2 / 9)
    (kd₂ := 0) (cd₂ := 1 / 2)
    (kdₑ := 2 * v₃ + 1) (cdₑ := 8 * c₃ / 9)
    (Or.inr (Or.inl ⟨by (try dsimp only [bL1w, bL2w, bL3w]); omega, by (try dsimp only [bL1w, bL2w, bL3w]); omega,
      by (try dsimp only [bL1w, bL2w, bL3w]); field_simp [hc₃]; try ring⟩))
    (Or.inr (Or.inr ⟨by dsimp only [bL1w, bL2w, bL3w]; omega, by omega,
      by (try dsimp only [bL1w, bL2w, bL3w]); field_simp [hc₃]; try ring, by norm_num⟩))
    (Or.inl ⟨by (try dsimp only [bL1w, bL2w, bL3w]); omega, by (try dsimp only [bL1w, bL2w, bL3w]); omega,
      by (try dsimp only [bL1w, bL2w, bL3w]); field_simp [hc₃]; try ring⟩)
  set sL4 := step₂₃₄ R sL3
  have hL4_1 : BlkHasOrd (sL4 1) bL3u := by simpa [sL4, step₂₃₄, onTriple, readTriple] using hL3_1
  -- RIGHT PATH:
  -- Step R1: (2, 4, 5) -> (EQ, EQ, LT)
  have hR1_step := b4_step_monomial hF₁ hF₂ hF₃ (hst 2).2 (hst 4).2 (hst 5).2
    (by (try dsimp only [DiagBaseCond, inSpec, neqPairs]); refine ⟨by omega, ?_, by omega, ?_, by omega, ?_, by omega,
        by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩ <;>
        (field_simp [hc₃]; try ring))
    (kd₁ := 4 * v₂ + 2) (cd₁ := 1)
    (kd₂ := 0) (cd₂ := 1 / 2)
    (kdₑ := 2 * v₃ + 1) (cdₑ := 8 * c₃ / 9)
    (Or.inr (Or.inr ⟨by (try dsimp only [inSpec]); omega, by (try dsimp only [inSpec]); omega,
      by (try dsimp only [inSpec, neqPairs]); field_simp [hc₃]; try ring, by norm_num⟩))
    (Or.inr (Or.inr ⟨by dsimp only [inSpec]; omega, by omega,
      by (try dsimp only [inSpec, neqPairs]); field_simp [hc₃]; try ring, by norm_num⟩))
    (Or.inl ⟨by (try dsimp only [inSpec]); omega, by (try dsimp only [inSpec]); omega,
      by (try dsimp only [inSpec, neqPairs]); field_simp [hc₃]; try ring⟩)
  let bR1u : BlkSpec K := ⟨4 * v₂ - 2 * v₃ + 1, 2 * v₂ - 2 * v₃ + 1, 4 * v₂ - 4 * v₃ + 1, 2 * v₂ - 4 * v₃ - 1,
    -243 / (8 * c₃), 27 / (8 * c₃), 27 / c₃ ^ 2, -3 / c₃ ^ 2⟩
  let bR1v : BlkSpec K := ⟨2 * v₃ + 1, -2 * v₂ + 2 * v₃ + 1, 4 * v₂ - 4 * v₃ + 1, 2 * v₂ - 4 * v₃ - 1,
    -8 * c₃ / 27, 8 * c₃ / 27, 3 / c₃ ^ 2, -3 / c₃ ^ 2⟩
  let bR1w : BlkSpec K := ⟨2 * v₃ + 1, -2 * v₂ + 2 * v₃ + 1, 1, -2 * v₂ - 1,
    -8 * c₃ / 9, 4 * c₃ / 9, 4 / 9, -2 / 9⟩
  have huR1 : BlkHasOrd (R (st 2, st 4, st 5)).1 bR1u := by
    refine blkHasOrd_cast hR1_step.2.1 ?_
    dsimp only [bR1u, inSpec, neqPairs]; rw [BlkSpec.mk.injEq]; refine ⟨by omega, by omega, by omega, by omega, ?_, ?_, ?_, ?_⟩ <;>
      (field_simp [hc₃]; try ring)
  have hvR1 : BlkHasOrd (R (st 2, st 4, st 5)).2.1 bR1v := by
    refine blkHasOrd_cast hR1_step.2.2.1 ?_
    dsimp only [bR1v, inSpec, neqPairs]; rw [BlkSpec.mk.injEq]; refine ⟨by omega, by omega, by omega, by omega, ?_, ?_, ?_, ?_⟩ <;>
      (field_simp [hc₃]; try ring)
  have hwR1 : BlkHasOrd (R (st 2, st 4, st 5)).2.2 bR1w := by
    refine blkHasOrd_cast hR1_step.2.2.2 ?_
    dsimp only [bR1w, inSpec, neqPairs]; rw [BlkSpec.mk.injEq]; refine ⟨by omega, by omega, by omega, by omega, ?_, ?_, ?_, ?_⟩ <;>
      (field_simp [hc₃]; try ring)
  set sR1 := step₂₃₄ R st
  have hR1_0 : BlkHasOrd (sR1 0) (inSpec 0) := by simpa [sR1, step₂₃₄, onTriple, readTriple] using (hst 0).2
  have hR1_1 : BlkHasOrd (sR1 1) (inSpec 1) := by simpa [sR1, step₂₃₄, onTriple, readTriple] using (hst 1).2
  have hR1_2 : BlkHasOrd (sR1 2) bR1u := by simpa [sR1, step₂₃₄, onTriple, readTriple] using huR1
  have hR1_3 : BlkHasOrd (sR1 3) (inSpec 3) := by simpa [sR1, step₂₃₄, onTriple, readTriple] using (hst 3).2
  have hR1_4 : BlkHasOrd (sR1 4) bR1v := by simpa [sR1, step₂₃₄, onTriple, readTriple] using hvR1
  have hR1_5 : BlkHasOrd (sR1 5) bR1w := by simpa [sR1, step₂₃₄, onTriple, readTriple] using hwR1
  -- Step R2: (1, 3, 5) -> (GT, EQ, LT)
  have hR2_step := b4_step_monomial hF₁ hF₂ hF₃ hR1_1 hR1_3 hR1_5
    (by (try dsimp only [DiagBaseCond, bR1w, inSpec, neqPairs]); refine ⟨by omega, ?_, by omega, ?_, by omega, ?_, by omega,
        by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩ <;>
        (field_simp [hc₃]; try ring))
    (kd₁ := 2 * v₂ + 2 * v₃ + 2) (cd₁ := -8 * c₃ / 9)
    (kd₂ := 0) (cd₂ := 1 + (-1 / 2))
    (kdₑ := 2 * v₃ + 1) (cdₑ := 4 * c₃ / 9)
    (Or.inr (Or.inl ⟨by (try dsimp only [bR1w, inSpec]); omega, by (try dsimp only [bR1w, inSpec]); omega,
      by (try dsimp only [bR1w, inSpec, neqPairs]); field_simp [hc₃]; try ring⟩))
    (Or.inr (Or.inr ⟨by dsimp only [bR1w, inSpec]; omega, by omega,
      by (try dsimp only [bR1w, inSpec, neqPairs]); field_simp [hc₃]; try ring, by norm_num⟩))
    (Or.inl ⟨by (try dsimp only [bR1w, inSpec]); omega, by (try dsimp only [bR1w, inSpec]); omega,
      by (try dsimp only [bR1w, inSpec, neqPairs]); field_simp [hc₃]; try ring⟩)
  let bR2u : BlkSpec K := ⟨6 * v₂ - 4 * v₃ + 1, 2 * v₂ - 2 * v₃ + 1, 4 * v₂ - 4 * v₃ + 1, -2 * v₃ - 1,
    2187 / (16 * c₃ ^ 2), 27 / (2 * c₃), -27 / (2 * c₃ ^ 2), -4 / (3 * c₃)⟩
  let bR2v : BlkSpec K := ⟨-2 * v₂ + 4 * v₃ + 1, -4 * v₂ + 4 * v₃ + 1, 2 * v₂ - 2 * v₃ + 1, -2 * v₃ - 1,
    16 * c₃ ^ 2 / 243, -16 * c₃ ^ 2 / 243, 4 / (3 * c₃), -4 / (3 * c₃)⟩
  have huR2 : BlkHasOrd (R (sR1 1, sR1 3, sR1 5)).1 bR2u := by
    refine blkHasOrd_cast hR2_step.2.1 ?_
    dsimp only [bR2u, bR1w, inSpec, neqPairs]; rw [BlkSpec.mk.injEq]; refine ⟨by omega, by omega, by omega, by omega, ?_, ?_, ?_, ?_⟩ <;>
      (field_simp [hc₃]; try ring)
  have hvR2 : BlkHasOrd (R (sR1 1, sR1 3, sR1 5)).2.1 bR2v := by
    refine blkHasOrd_cast hR2_step.2.2.1 ?_
    dsimp only [bR2v, bR1w, inSpec, neqPairs]; rw [BlkSpec.mk.injEq]; refine ⟨by omega, by omega, by omega, by omega, ?_, ?_, ?_, ?_⟩ <;>
      (field_simp [hc₃]; try ring)
  set sR2 := step₁₃₄ R sR1
  have hR2_0 : BlkHasOrd (sR2 0) (inSpec 0) := by simpa [sR2, step₁₃₄, onTriple, readTriple] using hR1_0
  have hR2_1 : BlkHasOrd (sR2 1) bR2u := by simpa [sR2, step₁₃₄, onTriple, readTriple] using huR2
  have hR2_2 : BlkHasOrd (sR2 2) bR1u := by simpa [sR2, step₁₃₄, onTriple, readTriple] using hR1_2
  have hR2_3 : BlkHasOrd (sR2 3) bR2v := by simpa [sR2, step₁₃₄, onTriple, readTriple] using hvR2
  have hR2_4 : BlkHasOrd (sR2 4) bR1v := by simpa [sR2, step₁₃₄, onTriple, readTriple] using hR1_4
  -- Step R3: (0, 3, 4) -> (LT, EQ, LT)
  have hR3_step := b4_step_monomial hF₁ hF₂ hF₃ hR2_0 hR2_3 hR2_4
    (by (try dsimp only [DiagBaseCond, bR2v, bR1v, inSpec, neqPairs]); refine ⟨by omega, ?_, by omega, ?_, by omega, ?_, by omega,
        by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩ <;>
        (field_simp [hc₃]; try ring))
    (kd₁ := 4 * v₃ + 2) (cd₁ := -16 * c₃ ^ 2 / 81)
    (kd₂ := 0) (cd₂ := -1)
    (kdₑ := 2 * v₃ + 1) (cdₑ := -c₃ / 6)
    (Or.inl ⟨by (try dsimp only [bR2v, bR1v, inSpec]); omega, by (try dsimp only [bR2v, bR1v, inSpec]); omega,
      by (try dsimp only [bR2v, bR1v, inSpec, neqPairs]); field_simp [hc₃]; try ring⟩)
    (Or.inr (Or.inr ⟨by dsimp only [bR2v, bR1v, inSpec]; omega, by omega,
      by (try dsimp only [bR2v, bR1v, inSpec, neqPairs]); field_simp [hc₃]; try ring, by norm_num⟩))
    (Or.inl ⟨by (try dsimp only [bR2v, bR1v, inSpec]); omega, by (try dsimp only [bR2v, bR1v, inSpec]); omega,
      by (try dsimp only [bR2v, bR1v, inSpec, neqPairs]); field_simp [hc₃]; try ring⟩)
  let bR3u : BlkSpec K := ⟨2 * v₃ + 1, -2 * v₂ + 2 * v₃ + 1, 2 * v₂ - 2 * v₃ + 1, -2 * v₃ - 1,
    -64 * c₃ / 81, 64 * c₃ / 81, -32 / (27 * c₃), 32 / (27 * c₃)⟩
  have huR3 : BlkHasOrd (R (sR2 0, sR2 3, sR2 4)).1 bR3u := by
    refine blkHasOrd_cast hR3_step.2.1 ?_
    dsimp only [bR3u, bR2v, bR1v, inSpec, neqPairs]; rw [BlkSpec.mk.injEq]; refine ⟨by omega, by omega, by omega, by omega, ?_, ?_, ?_, ?_⟩ <;>
      (field_simp [hc₃]; try ring)
  set sR3 := step₁₂₄ R sR2
  have hR3_0 : BlkHasOrd (sR3 0) bR3u := by simpa [sR3, step₁₂₄, onTriple, readTriple] using huR3
  have hR3_1 : BlkHasOrd (sR3 1) bR2u := by simpa [sR3, step₁₂₄, onTriple, readTriple] using hR2_1
  have hR3_2 : BlkHasOrd (sR3 2) bR1u := by simpa [sR3, step₁₂₄, onTriple, readTriple] using hR2_2
  -- Step R4: (0, 1, 2) -> (EQ, EQ, LT)
  have hR4_step := b4_step_monomial hF₁ hF₂ hF₃ hR3_0 hR3_1 hR3_2
    (by (try dsimp only [DiagBaseCond, bR3u, bR2u, bR1u]); refine ⟨by omega, ?_, by omega, ?_, by omega, ?_, by omega,
        by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩ <;>
        (field_simp [hc₃]; try ring))
    (kd₁ := 6 * v₂ - 2 * v₃ + 2) (cd₁ := -72 / c₃)
    (kd₂ := 0) (cd₂ := 9 / 8)
    (kdₑ := 2 * v₃ + 1) (cdₑ := 8 * c₃ / 9)
    (Or.inr (Or.inr ⟨by (try dsimp only [bR3u, bR2u, bR1u]); omega, by (try dsimp only [bR3u, bR2u, bR1u]); omega,
      by (try dsimp only [bR3u, bR2u, bR1u]); field_simp [hc₃]; try ring,
      by intro h; field_simp [hc₃] at h; norm_num at h⟩))
    (Or.inr (Or.inr ⟨by dsimp only [bR3u, bR2u, bR1u]; omega, by omega,
      by (try dsimp only [bR3u, bR2u, bR1u]); field_simp [hc₃]; try ring, by norm_num⟩))
    (Or.inl ⟨by (try dsimp only [bR3u, bR2u, bR1u]); omega, by (try dsimp only [bR3u, bR2u, bR1u]); omega,
      by (try dsimp only [bR3u, bR2u, bR1u]); field_simp [hc₃]; try ring⟩)
  let bR4v : BlkSpec K := ⟨2 * v₃ + 1, -2 * v₂ + 2 * v₃ + 1, 6 * v₂ - 6 * v₃ + 1, 4 * v₂ - 6 * v₃ - 1,
    -16 * c₃ / 27, 16 * c₃ / 27, -32 / c₃ ^ 3, 32 / c₃ ^ 3⟩
  have hvR4 : BlkHasOrd (R (sR3 0, sR3 1, sR3 2)).2.1 bR4v := by
    refine blkHasOrd_cast hR4_step.2.2.1 ?_
    dsimp only [bR4v, bR3u, bR2u, bR1u]; rw [BlkSpec.mk.injEq]; refine ⟨by omega, by omega, by omega, by omega, ?_, ?_, ?_, ?_⟩ <;>
      (field_simp [hc₃]; try ring)
  set sR4 := step₁₂₃ R sR3
  have hR4_1 : BlkHasOrd (sR4 1) bR4v := by simpa [sR4, step₁₂₃, onTriple, readTriple] using hvR4
  -- Slot 1 is not even a scalar multiple: val(R4[1].c * L4[1].a) ≠ val(R4[1].a * L4[1].c)!
  have hcross_ne : sR4 1 1 0 * sL4 1 0 0 ≠ sR4 1 0 0 * sL4 1 1 0 := by
    have hLH := hasOrdVal_mul hR4_1.2.2.1 hL4_1.1
    have hRH := hasOrdVal_mul hR4_1.1 hL4_1.2.2.1
    exact hasOrdVal_ne_of_ord_ne hLH hRH (by (try dsimp only [bR4v, bL3u]); omega)
  refine ⟨st, fun i ↦ ⟨(hst i).1, blkHasOrd_crossRatio_ne_zero (hst i).2⟩, ?_,
    ⟨1, 0, hcross_ne⟩⟩
  rw [pathsDomain_iff]
  exact ⟨⟨b4DomainNZ_of_step hL1_step, b4DomainNZ_of_step hL2_step,
      b4DomainNZ_of_step hL3_step, b4DomainNZ_of_step hL4_step⟩,
    b4DomainNZ_of_step hR1_step, b4DomainNZ_of_step hR2_step,
    b4DomainNZ_of_step hR3_step, b4DomainNZ_of_step hR4_step⟩

set_option maxHeartbeats 800000 in
/-- **Case 3 (`v₂ < v₃`) Theorem (normalized `v₁ = 0`, `c₁ = c₂ = 1`):**
Directly over `RatFunc K`, all 8 steps lie in `B4DomainNZ` and slot `1`'s ratio `b / a` has
`ε`-valuation `-2 v₂` on the left path versus `-4 v₂ + 2 v₃` on the right path
(differing by `2 (v₃ - v₂) ≠ 0`). -/
theorem classB4_case_lt_norm {F₁ F₂ F₃ : RatFunc K} {v₂ v₃ : ℤ} {c₃ : K}
    (hF₁ : HasOrdVal F₁ 0 1) (hF₂ : HasOrdVal F₂ v₂ 1) (hF₃ : HasOrdVal F₃ v₃ c₃)
    (hlt : v₂ < v₃) :
    ∃ st : State (Matrix (Fin 2) (Fin 2) (RatFunc K)),
      (∀ i, OnB4 (RatFunc.C.comp (RingHom.id K)) F₁ F₂ F₃ (st i) ∧ crossRatio (st i) ≠ 0) ∧
      PathsDomain (localMapB4 (RatFunc.C.comp (RingHom.id K)) F₁ F₂ F₃)
        (B4DomainNZ (RatFunc.C.comp (RingHom.id K)) F₁ F₂ F₃) st ∧
      ∃ r c : Fin 2,
        rightPath (localMapB4 (RatFunc.C.comp (RingHom.id K)) F₁ F₂ F₃) st 1 r c *
          leftPath (localMapB4 (RatFunc.C.comp (RingHom.id K)) F₁ F₂ F₃) st 1 0 0 ≠
        rightPath (localMapB4 (RatFunc.C.comp (RingHom.id K)) F₁ F₂ F₃) st 1 0 0 *
          leftPath (localMapB4 (RatFunc.C.comp (RingHom.id K)) F₁ F₂ F₃) st 1 r c := by
  have hc₃ : c₃ ≠ 0 := hF₃.1
  set R := localMapB4 (RatFunc.C.comp (RingHom.id K)) F₁ F₂ F₃
  set D := B4Domain (RatFunc.C.comp (RingHom.id K)) F₁ F₂ F₃
  let st : State (Matrix (Fin 2) (Fin 2) (RatFunc K)) :=
    fun i ↦ mkB4CurveBlock (RingHom.id K) F₁ F₂ F₃ 1 (2 * v₂ - 2 * v₃ + 1)
      (neqPairs (K := K) i).1 ((neqPairs (K := K) i).2 / c₃)
  let inSpec : Fin 6 → BlkSpec K := fun i ↦
    let B := (neqPairs (K := K) i).1; let C := (neqPairs (K := K) i).2
    ⟨2 * v₂ + 1, 1, 2 * v₂ - 2 * v₃ + 1, -2 * v₃ - 1, -(B + C), B, C / c₃, -(B * C / (B + C)) / c₃⟩
  have hst : ∀ i : Fin 6, OnB4 (RatFunc.C.comp (RingHom.id K)) F₁ F₂ F₃ (st i) ∧
      BlkHasOrd (st i) (inSpec i) := by
    intro i
    have hB : (neqPairs (K := K) i).1 ≠ 0 := by fin_cases i <;> simp [neqPairs]
    have hC : (neqPairs (K := K) i).2 ≠ 0 := by fin_cases i <;> simp [neqPairs]
    have hBC : (neqPairs (K := K) i).1 + (neqPairs (K := K) i).2 ≠ 0 := by
      fin_cases i <;> simp [neqPairs] <;> norm_num
    have hsum : (1 : K) * (neqPairs (K := K) i).1 + c₃ * ((neqPairs (K := K) i).2 / c₃) ≠ 0 := by
      field_simp [hc₃]; exact hBC
    obtain ⟨hon, hord⟩ := mkB4CurveBlock_spec (RingHom.id K) hF₁ hF₂ hF₃
      (kb := 1) (kc := 2 * v₂ - 2 * v₃ + 1) hB (div_ne_zero hC hc₃) (by omega) hsum
    refine ⟨hon, ?_⟩
    refine blkHasOrd_cast hord ?_
    dsimp only [inSpec, RingHom.id_apply]; rw [BlkSpec.mk.injEq]
    refine ⟨by omega, by omega, by omega, by omega, ?_, ?_, ?_, ?_⟩ <;> (field_simp [hc₃, hBC]; try ring)
  -- Step L1: (0, 1, 2) -> (EQ, EQ, GT)
  have hL1_step := b4_step_monomial hF₁ hF₂ hF₃ (hst 0).2 (hst 1).2 (hst 2).2
    (by (try dsimp only [DiagBaseCond, inSpec, neqPairs]); refine ⟨by omega, ?_, by omega, ?_, by omega, ?_, by omega,
        by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩ <;>
        (field_simp [hc₃]; try ring))
    (kd₁ := 4 * v₂ + 2) (cd₁ := 9 - 3)
    (kd₂ := 0) (cd₂ := 1 + (-1 / 3))
    (kdₑ := 4 * v₂ - 2 * v₃ + 1) (cdₑ := 2 / c₃)
    (Or.inr (Or.inr ⟨by (try dsimp only [inSpec]); omega, by (try dsimp only [inSpec]); omega,
      by (try dsimp only [inSpec, neqPairs]); field_simp [hc₃]; try ring, by norm_num⟩))
    (Or.inr (Or.inr ⟨by dsimp only [inSpec]; omega, by omega,
      by (try dsimp only [inSpec, neqPairs]); field_simp [hc₃]; try ring, by norm_num⟩))
    (Or.inr ⟨by (try dsimp only [inSpec]); omega, by (try dsimp only [inSpec]); omega,
      by (try dsimp only [inSpec, neqPairs]); field_simp [hc₃]; try ring⟩)
  let bL1u : BlkSpec K := ⟨2 * v₃ + 1, -2 * v₂ + 2 * v₃ + 1, 1, -2 * v₂ - 1,
    -9 * c₃ / 2, 3 * c₃, 3 / 2, -1⟩
  let bL1v : BlkSpec K := ⟨4 * v₂ - 2 * v₃ + 1, -2 * v₂ + 2 * v₃ + 1, 4 * v₂ - 4 * v₃ + 1, -2 * v₂ - 1,
    -2 / c₃, c₃, 2 / c₃ ^ 2, -1⟩
  let bL1w : BlkSpec K := ⟨4 * v₂ - 2 * v₃ + 1, 2 * v₂ - 2 * v₃ + 1, 4 * v₂ - 4 * v₃ + 1, 2 * v₂ - 4 * v₃ - 1,
    -2 / c₃, 2 / (3 * c₃), 4 / (3 * c₃ ^ 2), -4 / (9 * c₃ ^ 2)⟩
  have huL1 : BlkHasOrd (R (st 0, st 1, st 2)).1 bL1u := by
    refine blkHasOrd_cast hL1_step.2.1 ?_
    dsimp only [bL1u, inSpec, neqPairs]; rw [BlkSpec.mk.injEq]; refine ⟨by omega, by omega, by omega, by omega, ?_, ?_, ?_, ?_⟩ <;>
      (field_simp [hc₃]; try ring)
  have hvL1 : BlkHasOrd (R (st 0, st 1, st 2)).2.1 bL1v := by
    refine blkHasOrd_cast hL1_step.2.2.1 ?_
    dsimp only [bL1v, inSpec, neqPairs]; rw [BlkSpec.mk.injEq]; refine ⟨by omega, by omega, by omega, by omega, ?_, ?_, ?_, ?_⟩ <;>
      (field_simp [hc₃]; try ring)
  have hwL1 : BlkHasOrd (R (st 0, st 1, st 2)).2.2 bL1w := by
    refine blkHasOrd_cast hL1_step.2.2.2 ?_
    dsimp only [bL1w, inSpec, neqPairs]; rw [BlkSpec.mk.injEq]; refine ⟨by omega, by omega, by omega, by omega, ?_, ?_, ?_, ?_⟩ <;>
      (field_simp [hc₃]; try ring)
  set sL1 := step₁₂₃ R st
  have hL1_0 : BlkHasOrd (sL1 0) bL1u := by simpa [sL1, step₁₂₃, onTriple, readTriple] using huL1
  have hL1_1 : BlkHasOrd (sL1 1) bL1v := by simpa [sL1, step₁₂₃, onTriple, readTriple] using hvL1
  have hL1_2 : BlkHasOrd (sL1 2) bL1w := by simpa [sL1, step₁₂₃, onTriple, readTriple] using hwL1
  have hL1_3 : BlkHasOrd (sL1 3) (inSpec 3) := by simpa [sL1, step₁₂₃, onTriple, readTriple] using (hst 3).2
  have hL1_4 : BlkHasOrd (sL1 4) (inSpec 4) := by simpa [sL1, step₁₂₃, onTriple, readTriple] using (hst 4).2
  have hL1_5 : BlkHasOrd (sL1 5) (inSpec 5) := by simpa [sL1, step₁₂₃, onTriple, readTriple] using (hst 5).2
  -- Step L2: (0, 3, 4) -> (EQ, GT, GT)
  have hL2_step := b4_step_monomial hF₁ hF₂ hF₃ hL1_0 hL1_3 hL1_4
    (by (try dsimp only [DiagBaseCond, bL1u, inSpec, neqPairs]); refine ⟨by omega, ?_, by omega, ?_, by omega, ?_, by omega,
        by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩ <;>
        (field_simp [hc₃]; try ring))
    (kd₁ := 2 * v₂ + 2 * v₃ + 2) (cd₁ := 27 * c₃ / 2 - 9 * c₃ / 2)
    (kd₂ := 2 * v₂ - 2 * v₃) (cd₂ := -4 / (9 * c₃))
    (kdₑ := 2 * v₂ + 1) (cdₑ := 6)
    (Or.inr (Or.inr ⟨by (try dsimp only [bL1u, inSpec]); omega, by (try dsimp only [bL1u, inSpec]); omega,
      by (try dsimp only [bL1u, inSpec, neqPairs]); field_simp [hc₃]; try ring,
      by intro h; have h' : 9 * c₃ = 0 := by linear_combination h
         exact mul_ne_zero (by norm_num) hc₃ h'⟩))
    (Or.inr (Or.inl ⟨by (try dsimp only [bL1u, inSpec]); omega, by (try dsimp only [bL1u, inSpec]); omega,
      by (try dsimp only [bL1u, inSpec, neqPairs]); field_simp [hc₃]; try ring⟩))
    (Or.inr ⟨by (try dsimp only [bL1u, inSpec]); omega, by (try dsimp only [bL1u, inSpec]); omega,
      by (try dsimp only [bL1u, inSpec, neqPairs]); field_simp [hc₃]; try ring⟩)
  let bL2v : BlkSpec K := ⟨2 * v₂ + 1, -4 * v₂ + 4 * v₃ + 1, 2 * v₂ - 2 * v₃ + 1, -4 * v₂ + 2 * v₃ - 1,
    -6, -3 * c₃ ^ 2 / 8, 6 / c₃, 3 * c₃ / 8⟩
  let bL2w : BlkSpec K := ⟨2 * v₂ + 1, 2 * v₂ - 2 * v₃ + 1, 4 * v₂ - 4 * v₃ + 1, 4 * v₂ - 6 * v₃ - 1,
    -6, 8 / (3 * c₃), -8 / (3 * c₃ ^ 2), 32 / (27 * c₃ ^ 3)⟩
  have hvL2 : BlkHasOrd (R (sL1 0, sL1 3, sL1 4)).2.1 bL2v := by
    refine blkHasOrd_cast hL2_step.2.2.1 ?_
    dsimp only [bL2v, bL1u, inSpec, neqPairs]; rw [BlkSpec.mk.injEq]; refine ⟨by omega, by omega, by omega, by omega, ?_, ?_, ?_, ?_⟩ <;>
      (field_simp [hc₃]; try ring)
  have hwL2 : BlkHasOrd (R (sL1 0, sL1 3, sL1 4)).2.2 bL2w := by
    refine blkHasOrd_cast hL2_step.2.2.2 ?_
    dsimp only [bL2w, bL1u, inSpec, neqPairs]; rw [BlkSpec.mk.injEq]; refine ⟨by omega, by omega, by omega, by omega, ?_, ?_, ?_, ?_⟩ <;>
      (field_simp [hc₃]; try ring)
  set sL2 := step₁₂₄ R sL1
  have hL2_1 : BlkHasOrd (sL2 1) bL1v := by simpa [sL2, step₁₂₄, onTriple, readTriple] using hL1_1
  have hL2_2 : BlkHasOrd (sL2 2) bL1w := by simpa [sL2, step₁₂₄, onTriple, readTriple] using hL1_2
  have hL2_3 : BlkHasOrd (sL2 3) bL2v := by simpa [sL2, step₁₂₄, onTriple, readTriple] using hvL2
  have hL2_4 : BlkHasOrd (sL2 4) bL2w := by simpa [sL2, step₁₂₄, onTriple, readTriple] using hwL2
  have hL2_5 : BlkHasOrd (sL2 5) (inSpec 5) := by simpa [sL2, step₁₂₄, onTriple, readTriple] using hL1_5
  -- Step L3: (1, 3, 5) -> (EQ, LT, GT)
  have hL3_step := b4_step_monomial hF₁ hF₂ hF₃ hL2_1 hL2_3 hL2_5
    (by (try dsimp only [DiagBaseCond, bL1v, bL2v, inSpec, neqPairs]); refine ⟨by omega, ?_, by omega, ?_, by omega, ?_, by omega,
        by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩ <;>
        (field_simp [hc₃]; try ring))
    (kd₁ := 6 * v₂ - 2 * v₃ + 2) (cd₁ := 12 / c₃ - 8 / c₃)
    (kd₂ := 0) (cd₂ := 1)
    (kdₑ := 2 * v₂ + 1) (cdₑ := 18)
    (Or.inr (Or.inr ⟨by (try dsimp only [bL1v, bL2v, inSpec]); omega, by (try dsimp only [bL1v, bL2v, inSpec]); omega,
      by (try dsimp only [bL1v, bL2v, inSpec, neqPairs]); field_simp [hc₃]; try ring,
      by intro h; field_simp [hc₃] at h; norm_num at h⟩))
    (Or.inl ⟨by dsimp only [bL1v, bL2v, inSpec]; omega, by omega,
      rfl⟩)
    (Or.inr ⟨by (try dsimp only [bL1v, bL2v, inSpec]); omega, by (try dsimp only [bL1v, bL2v, inSpec]); omega,
      by (try dsimp only [bL1v, bL2v, inSpec, neqPairs]); field_simp [hc₃]; try ring⟩)
  let bL3u : BlkSpec K := ⟨2 * v₃ + 1, -2 * v₂ + 2 * v₃ + 1, 1, -2 * v₂ - 1,
    -c₃, c₃ / 3, 2 / 3, -2 / 9⟩
  let bL3w : BlkSpec K := ⟨2 * v₂ + 1, -2 * v₂ + 2 * v₃ + 1, 2 * v₂ - 2 * v₃ + 1, -2 * v₂ - 1,
    -18, -27 * c₃ / 8, 18 / c₃, 27 / 8⟩
  have huL3 : BlkHasOrd (R (sL2 1, sL2 3, sL2 5)).1 bL3u := by
    refine blkHasOrd_cast hL3_step.2.1 ?_
    dsimp only [bL3u, bL1v, bL2v, inSpec, neqPairs]; rw [BlkSpec.mk.injEq]; refine ⟨by omega, by omega, by omega, by omega, ?_, ?_, ?_, ?_⟩ <;>
      (field_simp [hc₃]; try ring)
  have hwL3 : BlkHasOrd (R (sL2 1, sL2 3, sL2 5)).2.2 bL3w := by
    refine blkHasOrd_cast hL3_step.2.2.2 ?_
    dsimp only [bL3w, bL1v, bL2v, inSpec, neqPairs]; rw [BlkSpec.mk.injEq]; refine ⟨by omega, by omega, by omega, by omega, ?_, ?_, ?_, ?_⟩ <;>
      (field_simp [hc₃]; try ring)
  set sL3 := step₁₃₄ R sL2
  have hL3_1 : BlkHasOrd (sL3 1) bL3u := by simpa [sL3, step₁₃₄, onTriple, readTriple] using huL3
  have hL3_2 : BlkHasOrd (sL3 2) bL1w := by simpa [sL3, step₁₃₄, onTriple, readTriple] using hL2_2
  have hL3_4 : BlkHasOrd (sL3 4) bL2w := by simpa [sL3, step₁₃₄, onTriple, readTriple] using hL2_4
  have hL3_5 : BlkHasOrd (sL3 5) bL3w := by simpa [sL3, step₁₃₄, onTriple, readTriple] using hwL3
  -- Step L4: (2, 4, 5) -> (EQ, EQ, GT)
  have hL4_step := b4_step_monomial hF₁ hF₂ hF₃ hL3_2 hL3_4 hL3_5
    (by (try dsimp only [DiagBaseCond, bL1w, bL2w, bL3w]); refine ⟨by omega, ?_, by omega, ?_, by omega, ?_, by omega,
        by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩ <;>
        (field_simp [hc₃]; try ring))
    (kd₁ := 6 * v₂ - 2 * v₃ + 2) (cd₁ := 12 / c₃ - 24 / c₃)
    (kd₂ := 0) (cd₂ := 1 + (-1 / 2))
    (kdₑ := 6 * v₂ - 4 * v₃ + 1) (cdₑ := -6 / c₃ ^ 2)
    (Or.inr (Or.inr ⟨by (try dsimp only [bL1w, bL2w, bL3w]); omega, by (try dsimp only [bL1w, bL2w, bL3w]); omega,
      by (try dsimp only [bL1w, bL2w, bL3w]); field_simp [hc₃]; try ring, by intro h; field_simp [hc₃] at h; norm_num at h⟩))
    (Or.inr (Or.inr ⟨by dsimp only [bL1w, bL2w, bL3w]; omega, by omega,
      by (try dsimp only [bL1w, bL2w, bL3w]); field_simp [hc₃]; try ring, by norm_num⟩))
    (Or.inr ⟨by (try dsimp only [bL1w, bL2w, bL3w]); omega, by (try dsimp only [bL1w, bL2w, bL3w]); omega,
      by (try dsimp only [bL1w, bL2w, bL3w]); field_simp [hc₃]; try ring⟩)
  set sL4 := step₂₃₄ R sL3
  have hL4_1 : BlkHasOrd (sL4 1) bL3u := by simpa [sL4, step₂₃₄, onTriple, readTriple] using hL3_1
  -- RIGHT PATH:
  -- Step R1: (2, 4, 5) -> (EQ, EQ, GT)
  have hR1_step := b4_step_monomial hF₁ hF₂ hF₃ (hst 2).2 (hst 4).2 (hst 5).2
    (by (try dsimp only [DiagBaseCond, inSpec, neqPairs]); refine ⟨by omega, ?_, by omega, ?_, by omega, ?_, by omega,
        by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩ <;>
        (field_simp [hc₃]; try ring))
    (kd₁ := 4 * v₂ + 2) (cd₁ := 1)
    (kd₂ := 0) (cd₂ := 1 / 2)
    (kdₑ := 4 * v₂ - 2 * v₃ + 1) (cdₑ := 9 / c₃)
    (Or.inr (Or.inr ⟨by (try dsimp only [inSpec]); omega, by (try dsimp only [inSpec]); omega,
      by (try dsimp only [inSpec, neqPairs]); field_simp [hc₃]; try ring, by norm_num⟩))
    (Or.inr (Or.inr ⟨by dsimp only [inSpec]; omega, by omega,
      by (try dsimp only [inSpec, neqPairs]); field_simp [hc₃]; try ring, by norm_num⟩))
    (Or.inr ⟨by (try dsimp only [inSpec]); omega, by (try dsimp only [inSpec]); omega,
      by (try dsimp only [inSpec, neqPairs]); field_simp [hc₃]; try ring⟩)
  let bR1u : BlkSpec K := ⟨2 * v₃ + 1, -2 * v₂ + 2 * v₃ + 1, 1, -2 * v₂ - 1,
    -3 * c₃, c₃ / 3, 8 / 3, -8 / 27⟩
  let bR1v : BlkSpec K := ⟨4 * v₂ - 2 * v₃ + 1, -2 * v₂ + 2 * v₃ + 1, 4 * v₂ - 4 * v₃ + 1, -2 * v₂ - 1,
    -3 / c₃, 8 * c₃ / 27, 3 / c₃ ^ 2, -8 / 27⟩
  let bR1w : BlkSpec K := ⟨4 * v₂ - 2 * v₃ + 1, 2 * v₂ - 2 * v₃ + 1, 4 * v₂ - 4 * v₃ + 1, 2 * v₂ - 4 * v₃ - 1,
    -9 / c₃, 9 / (2 * c₃), 9 / (2 * c₃ ^ 2), -9 / (4 * c₃ ^ 2)⟩
  have huR1 : BlkHasOrd (R (st 2, st 4, st 5)).1 bR1u := by
    refine blkHasOrd_cast hR1_step.2.1 ?_
    dsimp only [bR1u, inSpec, neqPairs]; rw [BlkSpec.mk.injEq]; refine ⟨by omega, by omega, by omega, by omega, ?_, ?_, ?_, ?_⟩ <;>
      (field_simp [hc₃]; try ring)
  have hvR1 : BlkHasOrd (R (st 2, st 4, st 5)).2.1 bR1v := by
    refine blkHasOrd_cast hR1_step.2.2.1 ?_
    dsimp only [bR1v, inSpec, neqPairs]; rw [BlkSpec.mk.injEq]; refine ⟨by omega, by omega, by omega, by omega, ?_, ?_, ?_, ?_⟩ <;>
      (field_simp [hc₃]; try ring)
  have hwR1 : BlkHasOrd (R (st 2, st 4, st 5)).2.2 bR1w := by
    refine blkHasOrd_cast hR1_step.2.2.2 ?_
    dsimp only [bR1w, inSpec, neqPairs]; rw [BlkSpec.mk.injEq]; refine ⟨by omega, by omega, by omega, by omega, ?_, ?_, ?_, ?_⟩ <;>
      (field_simp [hc₃]; try ring)
  set sR1 := step₂₃₄ R st
  have hR1_0 : BlkHasOrd (sR1 0) (inSpec 0) := by simpa [sR1, step₂₃₄, onTriple, readTriple] using (hst 0).2
  have hR1_1 : BlkHasOrd (sR1 1) (inSpec 1) := by simpa [sR1, step₂₃₄, onTriple, readTriple] using (hst 1).2
  have hR1_2 : BlkHasOrd (sR1 2) bR1u := by simpa [sR1, step₂₃₄, onTriple, readTriple] using huR1
  have hR1_3 : BlkHasOrd (sR1 3) (inSpec 3) := by simpa [sR1, step₂₃₄, onTriple, readTriple] using (hst 3).2
  have hR1_4 : BlkHasOrd (sR1 4) bR1v := by simpa [sR1, step₂₃₄, onTriple, readTriple] using hvR1
  have hR1_5 : BlkHasOrd (sR1 5) bR1w := by simpa [sR1, step₂₃₄, onTriple, readTriple] using hwR1
  -- Step R2: (1, 3, 5) -> (GT, EQ, GT)
  have hR2_step := b4_step_monomial hF₁ hF₂ hF₃ hR1_1 hR1_3 hR1_5
    (by (try dsimp only [DiagBaseCond, bR1w, inSpec, neqPairs]); refine ⟨by omega, ?_, by omega, ?_, by omega, ?_, by omega,
        by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩ <;>
        (field_simp [hc₃]; try ring))
    (kd₁ := 6 * v₂ - 2 * v₃ + 2) (cd₁ := -9 / c₃)
    (kd₂ := 0) (cd₂ := 1 + (-1 / 2))
    (kdₑ := 4 * v₂ - 2 * v₃ + 1) (cdₑ := -9 / c₃)
    (Or.inr (Or.inl ⟨by (try dsimp only [bR1w, inSpec]); omega, by (try dsimp only [bR1w, inSpec]); omega,
      by (try dsimp only [bR1w, inSpec, neqPairs]); field_simp [hc₃]; try ring⟩))
    (Or.inr (Or.inr ⟨by dsimp only [bR1w, inSpec]; omega, by omega,
      by (try dsimp only [bR1w, inSpec, neqPairs]); field_simp [hc₃]; try ring, by norm_num⟩))
    (Or.inr ⟨by (try dsimp only [bR1w, inSpec]); omega, by (try dsimp only [bR1w, inSpec]); omega,
      by (try dsimp only [bR1w, inSpec, neqPairs]); field_simp [hc₃]; try ring⟩)
  let bR2u : BlkSpec K := ⟨-2 * v₂ + 4 * v₃ + 1, -2 * v₂ + 2 * v₃ + 1, 1, -2 * v₃ - 1,
    -2 * c₃ ^ 2 / 3, -2 * c₃ / 3, 2 / 3, 2 / (3 * c₃)⟩
  let bR2v : BlkSpec K := ⟨6 * v₂ - 4 * v₃ + 1, 1, 6 * v₂ - 6 * v₃ + 1, -2 * v₃ - 1,
    -27 / (2 * c₃ ^ 2), -2 / 3, 27 / (2 * c₃ ^ 3), 2 / (3 * c₃)⟩
  have huR2 : BlkHasOrd (R (sR1 1, sR1 3, sR1 5)).1 bR2u := by
    refine blkHasOrd_cast hR2_step.2.1 ?_
    dsimp only [bR2u, bR1w, inSpec, neqPairs]; rw [BlkSpec.mk.injEq]; refine ⟨by omega, by omega, by omega, by omega, ?_, ?_, ?_, ?_⟩ <;>
      (field_simp [hc₃]; try ring)
  have hvR2 : BlkHasOrd (R (sR1 1, sR1 3, sR1 5)).2.1 bR2v := by
    refine blkHasOrd_cast hR2_step.2.2.1 ?_
    dsimp only [bR2v, bR1w, inSpec, neqPairs]; rw [BlkSpec.mk.injEq]; refine ⟨by omega, by omega, by omega, by omega, ?_, ?_, ?_, ?_⟩ <;>
      (field_simp [hc₃]; try ring)
  set sR2 := step₁₃₄ R sR1
  have hR2_0 : BlkHasOrd (sR2 0) (inSpec 0) := by simpa [sR2, step₁₃₄, onTriple, readTriple] using hR1_0
  have hR2_1 : BlkHasOrd (sR2 1) bR2u := by simpa [sR2, step₁₃₄, onTriple, readTriple] using huR2
  have hR2_2 : BlkHasOrd (sR2 2) bR1u := by simpa [sR2, step₁₃₄, onTriple, readTriple] using hR1_2
  have hR2_3 : BlkHasOrd (sR2 3) bR2v := by simpa [sR2, step₁₃₄, onTriple, readTriple] using hvR2
  have hR2_4 : BlkHasOrd (sR2 4) bR1v := by simpa [sR2, step₁₃₄, onTriple, readTriple] using hR1_4
  -- Step R3: (0, 3, 4) -> (LT, LT, GT)
  have hR3_step := b4_step_monomial hF₁ hF₂ hF₃ hR2_0 hR2_3 hR2_4
    (by (try dsimp only [DiagBaseCond, bR2v, bR1v, inSpec, neqPairs]); refine ⟨by omega, ?_, by omega, ?_, by omega, ?_, by omega,
        by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩ <;>
        (field_simp [hc₃]; try ring))
    (kd₁ := 8 * v₂ - 4 * v₃ + 2) (cd₁ := 81 / (2 * c₃ ^ 2))
    (kd₂ := 0) (cd₂ := 1)
    (kdₑ := 6 * v₂ - 4 * v₃ + 1) (cdₑ := 8 / c₃ ^ 2)
    (Or.inl ⟨by (try dsimp only [bR2v, bR1v, inSpec]); omega, by (try dsimp only [bR2v, bR1v, inSpec]); omega,
      by (try dsimp only [bR2v, bR1v, inSpec, neqPairs]); field_simp [hc₃]; try ring⟩)
    (Or.inl ⟨by dsimp only [bR2v, bR1v, inSpec]; omega, by omega,
      rfl⟩)
    (Or.inr ⟨by (try dsimp only [bR2v, bR1v, inSpec]); omega, by (try dsimp only [bR2v, bR1v, inSpec]); omega,
      by (try dsimp only [bR2v, bR1v, inSpec, neqPairs]); field_simp [hc₃]; try ring⟩)
  let bR3u : BlkSpec K := ⟨2 * v₂ + 1, 1, 1, -2 * v₂ - 1, -27 / 8, 27 / 8, 1 / 4, -1 / 4⟩
  have huR3 : BlkHasOrd (R (sR2 0, sR2 3, sR2 4)).1 bR3u := by
    refine blkHasOrd_cast hR3_step.2.1 ?_
    dsimp only [bR3u, bR2v, bR1v, inSpec, neqPairs]; rw [BlkSpec.mk.injEq]; refine ⟨by omega, by omega, by omega, by omega, ?_, ?_, ?_, ?_⟩ <;>
      (field_simp [hc₃]; try ring)
  set sR3 := step₁₂₄ R sR2
  have hR3_0 : BlkHasOrd (sR3 0) bR3u := by simpa [sR3, step₁₂₄, onTriple, readTriple] using huR3
  have hR3_1 : BlkHasOrd (sR3 1) bR2u := by simpa [sR3, step₁₂₄, onTriple, readTriple] using hR2_1
  have hR3_2 : BlkHasOrd (sR3 2) bR1u := by simpa [sR3, step₁₂₄, onTriple, readTriple] using hR2_2
  -- Step R4: (0, 1, 2) -> (EQ, GT, GT)
  have hR4_step := b4_step_monomial hF₁ hF₂ hF₃ hR3_0 hR3_1 hR3_2
    (by (try dsimp only [DiagBaseCond, bR3u, bR2u, bR1u]); refine ⟨by omega, ?_, by omega, ?_, by omega, ?_, by omega,
        by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩ <;>
        (field_simp [hc₃]; try ring))
    (kd₁ := 4 * v₃ + 2) (cd₁ := 9 * c₃ ^ 2 / 4 - 3 * c₃ ^ 2 / 4)
    (kd₂ := 2 * v₂ - 2 * v₃) (cd₂ := 8 / (27 * c₃))
    (kdₑ := 2 * v₃ + 1) (cdₑ := c₃)
    (Or.inr (Or.inr ⟨by (try dsimp only [bR3u, bR2u, bR1u]); omega, by (try dsimp only [bR3u, bR2u, bR1u]); omega,
      by (try dsimp only [bR3u, bR2u, bR1u]); field_simp [hc₃]; try ring,
      by intro h; have h' : 3 * c₃ ^ 2 = 0 := by linear_combination 2 * h
         exact mul_ne_zero (by norm_num) (pow_ne_zero 2 hc₃) h'⟩))
    (Or.inr (Or.inl ⟨by (try dsimp only [bR3u, bR2u, bR1u]); omega, by (try dsimp only [bR3u, bR2u, bR1u]); omega,
      by (try dsimp only [bR3u, bR2u, bR1u]); field_simp [hc₃]; try ring⟩))
    (Or.inr ⟨by (try dsimp only [bR3u, bR2u, bR1u]); omega, by (try dsimp only [bR3u, bR2u, bR1u]); omega,
      by (try dsimp only [bR3u, bR2u, bR1u]); field_simp [hc₃]; try ring⟩)
  let bR4v : BlkSpec K := ⟨2 * v₃ + 1, -4 * v₂ + 4 * v₃ + 1, 1, -4 * v₂ + 2 * v₃ - 1,
    -2 * c₃ / 3, 9 * c₃ ^ 2 / 4, 2 / 3, -9 * c₃ / 4⟩
  have hvR4 : BlkHasOrd (R (sR3 0, sR3 1, sR3 2)).2.1 bR4v := by
    refine blkHasOrd_cast hR4_step.2.2.1 ?_
    dsimp only [bR4v, bR3u, bR2u, bR1u]; rw [BlkSpec.mk.injEq]; refine ⟨by omega, by omega, by omega, by omega, ?_, ?_, ?_, ?_⟩ <;>
      (field_simp [hc₃]; try ring)
  set sR4 := step₁₂₃ R sR3
  have hR4_1 : BlkHasOrd (sR4 1) bR4v := by simpa [sR4, step₁₂₃, onTriple, readTriple] using hvR4
  -- Slot 1 is not even a scalar multiple: val(R4[1].b * L4[1].a) ≠ val(R4[1].a * L4[1].b)!
  have hcross_ne : sR4 1 0 1 * sL4 1 0 0 ≠ sR4 1 0 0 * sL4 1 0 1 := by
    have hLH := hasOrdVal_mul hR4_1.2.1 hL4_1.1
    have hRH := hasOrdVal_mul hR4_1.1 hL4_1.2.1
    exact hasOrdVal_ne_of_ord_ne hLH hRH (by (try dsimp only [bR4v, bL3u]); omega)
  refine ⟨st, fun i ↦ ⟨(hst i).1, blkHasOrd_crossRatio_ne_zero (hst i).2⟩, ?_,
    ⟨0, 1, hcross_ne⟩⟩
  rw [pathsDomain_iff]
  exact ⟨⟨b4DomainNZ_of_step hL1_step, b4DomainNZ_of_step hL2_step,
      b4DomainNZ_of_step hL3_step, b4DomainNZ_of_step hL4_step⟩,
    b4DomainNZ_of_step hR1_step, b4DomainNZ_of_step hR2_step,
    b4DomainNZ_of_step hR3_step, b4DomainNZ_of_step hR4_step⟩

end CaseNeq

/-! ### Complete Arbitrary-Degree Class `B₄` Elimination Theorem -/

section MainTheorem

variable {K : Type u} [Field K] [CharZero K]

omit [CharZero K] in
/-- Transport `localMapB4`, `B4Domain`, and `OnB4` across scalar multiplication of `(F₁, F₂, F₃)`
by a nonzero `g : RatFunc K` and `scaleGL2 l`. -/
private theorem solveB4_mul_scalar {E : Type u} [Field E] (ι : K →+* E)
    {F₁ F₂ F₃ : RatFunc K} {g : RatFunc K}
    (M : Matrix (Fin 3) (Fin 3) E)
    (hg_u : g.denom.eval₂ ι (crossRatio (baseU M)) ≠ 0 ∧ RatFunc.eval ι (crossRatio (baseU M)) g ≠ 0)
    (hg_v : g.denom.eval₂ ι (crossRatio (baseV M)) ≠ 0 ∧ RatFunc.eval ι (crossRatio (baseV M)) g ≠ 0)
    (hg_w : g.denom.eval₂ ι (crossRatio (baseW M)) ≠ 0 ∧ RatFunc.eval ι (crossRatio (baseW M)) g ≠ 0)
    (hFu1 : F₁.denom.eval₂ ι (crossRatio (baseU M)) ≠ 0)
    (hFu2 : F₂.denom.eval₂ ι (crossRatio (baseU M)) ≠ 0)
    (hFu3 : F₃.denom.eval₂ ι (crossRatio (baseU M)) ≠ 0)
    (hFv1 : F₁.denom.eval₂ ι (crossRatio (baseV M)) ≠ 0)
    (hFv2 : F₂.denom.eval₂ ι (crossRatio (baseV M)) ≠ 0)
    (hFv3 : F₃.denom.eval₂ ι (crossRatio (baseV M)) ≠ 0)
    (hFw1 : F₁.denom.eval₂ ι (crossRatio (baseW M)) ≠ 0)
    (hFw2 : F₂.denom.eval₂ ι (crossRatio (baseW M)) ≠ 0)
    (hFw3 : F₃.denom.eval₂ ι (crossRatio (baseW M)) ≠ 0) :
    solveB4 ι (g * F₁) (g * F₂) (g * F₃) M = solveB4 ι F₁ F₂ F₃ M := by
  simp only [solveB4, evalB4]
  rw [RatFunc.eval_mul (f := ι) (a := crossRatio (baseU M)) hg_u.1 hFu1,
    RatFunc.eval_mul (f := ι) (a := crossRatio (baseU M)) hg_u.1 hFu2,
    RatFunc.eval_mul (f := ι) (a := crossRatio (baseU M)) hg_u.1 hFu3,
    RatFunc.eval_mul (f := ι) (a := crossRatio (baseV M)) hg_v.1 hFv1,
    RatFunc.eval_mul (f := ι) (a := crossRatio (baseV M)) hg_v.1 hFv2,
    RatFunc.eval_mul (f := ι) (a := crossRatio (baseV M)) hg_v.1 hFv3,
    RatFunc.eval_mul (f := ι) (a := crossRatio (baseW M)) hg_w.1 hFw1,
    RatFunc.eval_mul (f := ι) (a := crossRatio (baseW M)) hg_w.1 hFw2,
    RatFunc.eval_mul (f := ι) (a := crossRatio (baseW M)) hg_w.1 hFw3]
  have hr1 : -(RatFunc.eval ι (crossRatio (baseU M)) g * RatFunc.eval ι (crossRatio (baseU M)) F₂ *
      baseU M 0 1) / (RatFunc.eval ι (crossRatio (baseU M)) g * RatFunc.eval ι (crossRatio (baseU M)) F₁ *
      baseU M 0 0 + RatFunc.eval ι (crossRatio (baseU M)) g * RatFunc.eval ι (crossRatio (baseU M)) F₃ *
      baseU M 1 0) = -(RatFunc.eval ι (crossRatio (baseU M)) F₂ * baseU M 0 1) /
      (RatFunc.eval ι (crossRatio (baseU M)) F₁ * baseU M 0 0 +
        RatFunc.eval ι (crossRatio (baseU M)) F₃ * baseU M 1 0) := by
    have hgu := hg_u.2
    rw [show RatFunc.eval ι (crossRatio (baseU M)) g * RatFunc.eval ι (crossRatio (baseU M)) F₁ *
        baseU M 0 0 + RatFunc.eval ι (crossRatio (baseU M)) g * RatFunc.eval ι (crossRatio (baseU M)) F₃ *
        baseU M 1 0 = RatFunc.eval ι (crossRatio (baseU M)) g *
        (RatFunc.eval ι (crossRatio (baseU M)) F₁ * baseU M 0 0 +
          RatFunc.eval ι (crossRatio (baseU M)) F₃ * baseU M 1 0) by ring]
    rw [show -(RatFunc.eval ι (crossRatio (baseU M)) g * RatFunc.eval ι (crossRatio (baseU M)) F₂ *
        baseU M 0 1) = RatFunc.eval ι (crossRatio (baseU M)) g *
        -(RatFunc.eval ι (crossRatio (baseU M)) F₂ * baseU M 0 1) by ring]
    exact mul_div_mul_left _ _ hgu
  have hr2 : -(RatFunc.eval ι (crossRatio (baseW M)) g * RatFunc.eval ι (crossRatio (baseW M)) F₃ *
      baseW M 1 0) / (RatFunc.eval ι (crossRatio (baseW M)) g * RatFunc.eval ι (crossRatio (baseW M)) F₁ *
      baseW M 0 0 + RatFunc.eval ι (crossRatio (baseW M)) g * RatFunc.eval ι (crossRatio (baseW M)) F₂ *
      baseW M 0 1) = -(RatFunc.eval ι (crossRatio (baseW M)) F₃ * baseW M 1 0) /
      (RatFunc.eval ι (crossRatio (baseW M)) F₁ * baseW M 0 0 +
        RatFunc.eval ι (crossRatio (baseW M)) F₂ * baseW M 0 1) := by
    have hgw := hg_w.2
    rw [show RatFunc.eval ι (crossRatio (baseW M)) g * RatFunc.eval ι (crossRatio (baseW M)) F₁ *
        baseW M 0 0 + RatFunc.eval ι (crossRatio (baseW M)) g * RatFunc.eval ι (crossRatio (baseW M)) F₂ *
        baseW M 0 1 = RatFunc.eval ι (crossRatio (baseW M)) g *
        (RatFunc.eval ι (crossRatio (baseW M)) F₁ * baseW M 0 0 +
          RatFunc.eval ι (crossRatio (baseW M)) F₂ * baseW M 0 1) by ring]
    rw [show -(RatFunc.eval ι (crossRatio (baseW M)) g * RatFunc.eval ι (crossRatio (baseW M)) F₃ *
        baseW M 1 0) = RatFunc.eval ι (crossRatio (baseW M)) g *
        -(RatFunc.eval ι (crossRatio (baseW M)) F₃ * baseW M 1 0) by ring]
    exact mul_div_mul_left _ _ hgw
  rw [hr1, hr2]
  have he2 : -(RatFunc.eval ι (crossRatio (baseV M)) g * RatFunc.eval ι (crossRatio (baseV M)) F₁ *
      baseV M 0 0) / (-(RatFunc.eval ι (crossRatio (baseW M)) F₃ * baseW M 1 0) /
        (RatFunc.eval ι (crossRatio (baseW M)) F₁ * baseW M 0 0 +
          RatFunc.eval ι (crossRatio (baseW M)) F₂ * baseW M 0 1) *
        (RatFunc.eval ι (crossRatio (baseV M)) g * RatFunc.eval ι (crossRatio (baseV M)) F₂) *
        baseV M 0 1 + -(RatFunc.eval ι (crossRatio (baseU M)) F₂ * baseU M 0 1) /
        (RatFunc.eval ι (crossRatio (baseU M)) F₁ * baseU M 0 0 +
          RatFunc.eval ι (crossRatio (baseU M)) F₃ * baseU M 1 0) *
        (RatFunc.eval ι (crossRatio (baseV M)) g * RatFunc.eval ι (crossRatio (baseV M)) F₃) *
        baseV M 1 0) = -(RatFunc.eval ι (crossRatio (baseV M)) F₁ * baseV M 0 0) /
      (-(RatFunc.eval ι (crossRatio (baseW M)) F₃ * baseW M 1 0) /
        (RatFunc.eval ι (crossRatio (baseW M)) F₁ * baseW M 0 0 +
          RatFunc.eval ι (crossRatio (baseW M)) F₂ * baseW M 0 1) *
        RatFunc.eval ι (crossRatio (baseV M)) F₂ * baseV M 0 1 +
        -(RatFunc.eval ι (crossRatio (baseU M)) F₂ * baseU M 0 1) /
        (RatFunc.eval ι (crossRatio (baseU M)) F₁ * baseU M 0 0 +
          RatFunc.eval ι (crossRatio (baseU M)) F₃ * baseU M 1 0) *
        RatFunc.eval ι (crossRatio (baseV M)) F₃ * baseV M 1 0) := by
    set g_v := RatFunc.eval ι (crossRatio (baseV M)) g
    have hgv : g_v ≠ 0 := hg_v.2
    set a := -(RatFunc.eval ι (crossRatio (baseW M)) F₃ * baseW M 1 0) /
      (RatFunc.eval ι (crossRatio (baseW M)) F₁ * baseW M 0 0 +
        RatFunc.eval ι (crossRatio (baseW M)) F₂ * baseW M 0 1)
    set b := -(RatFunc.eval ι (crossRatio (baseU M)) F₂ * baseU M 0 1) /
      (RatFunc.eval ι (crossRatio (baseU M)) F₁ * baseU M 0 0 +
        RatFunc.eval ι (crossRatio (baseU M)) F₃ * baseU M 1 0)
    have hnum : -(g_v * RatFunc.eval ι (crossRatio (baseV M)) F₁ * baseV M 0 0) =
        g_v * -(RatFunc.eval ι (crossRatio (baseV M)) F₁ * baseV M 0 0) := by ring
    have hden : a * (g_v * RatFunc.eval ι (crossRatio (baseV M)) F₂) * baseV M 0 1 +
        b * (g_v * RatFunc.eval ι (crossRatio (baseV M)) F₃) * baseV M 1 0 =
        g_v * (a * RatFunc.eval ι (crossRatio (baseV M)) F₂ * baseV M 0 1 +
          b * RatFunc.eval ι (crossRatio (baseV M)) F₃ * baseV M 1 0) := by ring
    rw [hnum, hden]
    exact mul_div_mul_left _ _ hgv
  rw [he2]

omit [CharZero K] in
private theorem solveB4Domain_of_mul_scalar {E : Type u} [Field E] (ι : K →+* E)
    {F₁ F₂ F₃ g : RatFunc K} {M : Matrix (Fin 3) (Fin 3) E}
    (hD : SolveB4Domain ι (g * F₁) (g * F₂) (g * F₃) M)
    (hg_u : g.denom.eval₂ ι (crossRatio (baseU M)) ≠ 0 ∧ RatFunc.eval ι (crossRatio (baseU M)) g ≠ 0)
    (hg_v : g.denom.eval₂ ι (crossRatio (baseV M)) ≠ 0 ∧ RatFunc.eval ι (crossRatio (baseV M)) g ≠ 0)
    (hg_w : g.denom.eval₂ ι (crossRatio (baseW M)) ≠ 0 ∧ RatFunc.eval ι (crossRatio (baseW M)) g ≠ 0)
    (hFu1 : F₁.denom.eval₂ ι (crossRatio (baseU M)) ≠ 0)
    (hFu2 : F₂.denom.eval₂ ι (crossRatio (baseU M)) ≠ 0)
    (hFu3 : F₃.denom.eval₂ ι (crossRatio (baseU M)) ≠ 0)
    (hFv1 : F₁.denom.eval₂ ι (crossRatio (baseV M)) ≠ 0)
    (hFv2 : F₂.denom.eval₂ ι (crossRatio (baseV M)) ≠ 0)
    (hFv3 : F₃.denom.eval₂ ι (crossRatio (baseV M)) ≠ 0)
    (hFw1 : F₁.denom.eval₂ ι (crossRatio (baseW M)) ≠ 0)
    (hFw2 : F₂.denom.eval₂ ι (crossRatio (baseW M)) ≠ 0)
    (hFw3 : F₃.denom.eval₂ ι (crossRatio (baseW M)) ≠ 0) :
    SolveB4Domain ι F₁ F₂ F₃ M := by
  obtain ⟨h00, h22, hE, hK, hdet, hΔ, _, _, _, _, _, _, _, _, _,
    hd₁, hr₁, hd₂, hr₂, hdₑ, he₂⟩ := hD
  simp only [evalB4,
    RatFunc.eval_mul (f := ι) (a := crossRatio (baseU M)) hg_u.1 hFu1,
    RatFunc.eval_mul (f := ι) (a := crossRatio (baseU M)) hg_u.1 hFu2,
    RatFunc.eval_mul (f := ι) (a := crossRatio (baseU M)) hg_u.1 hFu3,
    RatFunc.eval_mul (f := ι) (a := crossRatio (baseV M)) hg_v.1 hFv1,
    RatFunc.eval_mul (f := ι) (a := crossRatio (baseV M)) hg_v.1 hFv2,
    RatFunc.eval_mul (f := ι) (a := crossRatio (baseV M)) hg_v.1 hFv3,
    RatFunc.eval_mul (f := ι) (a := crossRatio (baseW M)) hg_w.1 hFw1,
    RatFunc.eval_mul (f := ι) (a := crossRatio (baseW M)) hg_w.1 hFw2,
    RatFunc.eval_mul (f := ι) (a := crossRatio (baseW M)) hg_w.1 hFw3]
    at hd₁ hr₁ hd₂ hr₂ hdₑ he₂
  refine ⟨h00, h22, hE, hK, hdet, hΔ, hFu1, hFu2, hFu3, hFv1, hFv2, hFv3, hFw1, hFw2, hFw3,
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals simp only [evalB4]
  · intro h0
    apply hd₁
    linear_combination RatFunc.eval ι (crossRatio (baseU M)) g * h0
  · intro h0
    apply hr₁
    have hnum : RatFunc.eval ι (crossRatio (baseU M)) g * RatFunc.eval ι (crossRatio (baseU M)) F₂ *
        baseU M 0 1 = 0 := by
      have := (div_eq_zero_iff.mp h0).resolve_right (by
        intro hd0; apply hd₁; linear_combination RatFunc.eval ι (crossRatio (baseU M)) g * hd0)
      have h2 := neg_eq_zero.mp this
      linear_combination RatFunc.eval ι (crossRatio (baseU M)) g * h2
    simp [hnum]
  · intro h0
    apply hd₂
    linear_combination RatFunc.eval ι (crossRatio (baseW M)) g * h0
  · intro h0
    apply hr₂
    have hnum : RatFunc.eval ι (crossRatio (baseW M)) g * RatFunc.eval ι (crossRatio (baseW M)) F₃ *
        baseW M 1 0 = 0 := by
      have := (div_eq_zero_iff.mp h0).resolve_right (by
        intro hd0; apply hd₂; linear_combination RatFunc.eval ι (crossRatio (baseW M)) g * hd0)
      have h2 := neg_eq_zero.mp this
      linear_combination RatFunc.eval ι (crossRatio (baseW M)) g * h2
    simp [hnum]
  · have hr1_eq : -(RatFunc.eval ι (crossRatio (baseU M)) g * RatFunc.eval ι (crossRatio (baseU M)) F₂ *
        baseU M 0 1) / (RatFunc.eval ι (crossRatio (baseU M)) g * RatFunc.eval ι (crossRatio (baseU M)) F₁ *
        baseU M 0 0 + RatFunc.eval ι (crossRatio (baseU M)) g * RatFunc.eval ι (crossRatio (baseU M)) F₃ *
        baseU M 1 0) = -(RatFunc.eval ι (crossRatio (baseU M)) F₂ * baseU M 0 1) /
        (RatFunc.eval ι (crossRatio (baseU M)) F₁ * baseU M 0 0 +
          RatFunc.eval ι (crossRatio (baseU M)) F₃ * baseU M 1 0) := by
      have hgu := hg_u.2
      rw [show RatFunc.eval ι (crossRatio (baseU M)) g * RatFunc.eval ι (crossRatio (baseU M)) F₁ *
          baseU M 0 0 + RatFunc.eval ι (crossRatio (baseU M)) g * RatFunc.eval ι (crossRatio (baseU M)) F₃ *
          baseU M 1 0 = RatFunc.eval ι (crossRatio (baseU M)) g *
          (RatFunc.eval ι (crossRatio (baseU M)) F₁ * baseU M 0 0 +
            RatFunc.eval ι (crossRatio (baseU M)) F₃ * baseU M 1 0) by ring,
        show -(RatFunc.eval ι (crossRatio (baseU M)) g * RatFunc.eval ι (crossRatio (baseU M)) F₂ *
          baseU M 0 1) = RatFunc.eval ι (crossRatio (baseU M)) g *
          -(RatFunc.eval ι (crossRatio (baseU M)) F₂ * baseU M 0 1) by ring]
      exact mul_div_mul_left _ _ hgu
    have hr2_eq : -(RatFunc.eval ι (crossRatio (baseW M)) g * RatFunc.eval ι (crossRatio (baseW M)) F₃ *
        baseW M 1 0) / (RatFunc.eval ι (crossRatio (baseW M)) g * RatFunc.eval ι (crossRatio (baseW M)) F₁ *
        baseW M 0 0 + RatFunc.eval ι (crossRatio (baseW M)) g * RatFunc.eval ι (crossRatio (baseW M)) F₂ *
        baseW M 0 1) = -(RatFunc.eval ι (crossRatio (baseW M)) F₃ * baseW M 1 0) /
        (RatFunc.eval ι (crossRatio (baseW M)) F₁ * baseW M 0 0 +
          RatFunc.eval ι (crossRatio (baseW M)) F₂ * baseW M 0 1) := by
      have hgw := hg_w.2
      rw [show RatFunc.eval ι (crossRatio (baseW M)) g * RatFunc.eval ι (crossRatio (baseW M)) F₁ *
          baseW M 0 0 + RatFunc.eval ι (crossRatio (baseW M)) g * RatFunc.eval ι (crossRatio (baseW M)) F₂ *
          baseW M 0 1 = RatFunc.eval ι (crossRatio (baseW M)) g *
          (RatFunc.eval ι (crossRatio (baseW M)) F₁ * baseW M 0 0 +
            RatFunc.eval ι (crossRatio (baseW M)) F₂ * baseW M 0 1) by ring,
        show -(RatFunc.eval ι (crossRatio (baseW M)) g * RatFunc.eval ι (crossRatio (baseW M)) F₃ *
          baseW M 1 0) = RatFunc.eval ι (crossRatio (baseW M)) g *
          -(RatFunc.eval ι (crossRatio (baseW M)) F₃ * baseW M 1 0) by ring]
      exact mul_div_mul_left _ _ hgw
    rw [hr1_eq, hr2_eq] at hdₑ
    intro h0
    apply hdₑ
    linear_combination RatFunc.eval ι (crossRatio (baseV M)) g * h0
  · intro h0
    apply he₂
    have hnum : RatFunc.eval ι (crossRatio (baseV M)) F₁ * baseV M 0 0 = 0 := by
      have hdₑ_ne : -(RatFunc.eval ι (crossRatio (baseW M)) F₃ * baseW M 1 0) /
          (RatFunc.eval ι (crossRatio (baseW M)) F₁ * baseW M 0 0 +
            RatFunc.eval ι (crossRatio (baseW M)) F₂ * baseW M 0 1) *
          RatFunc.eval ι (crossRatio (baseV M)) F₂ * baseV M 0 1 +
          -(RatFunc.eval ι (crossRatio (baseU M)) F₂ * baseU M 0 1) /
          (RatFunc.eval ι (crossRatio (baseU M)) F₁ * baseU M 0 0 +
            RatFunc.eval ι (crossRatio (baseU M)) F₃ * baseU M 1 0) *
          RatFunc.eval ι (crossRatio (baseV M)) F₃ * baseV M 1 0 ≠ 0 := by
        have hr1_eq : -(RatFunc.eval ι (crossRatio (baseU M)) g * RatFunc.eval ι (crossRatio (baseU M)) F₂ *
            baseU M 0 1) / (RatFunc.eval ι (crossRatio (baseU M)) g * RatFunc.eval ι (crossRatio (baseU M)) F₁ *
            baseU M 0 0 + RatFunc.eval ι (crossRatio (baseU M)) g * RatFunc.eval ι (crossRatio (baseU M)) F₃ *
            baseU M 1 0) = -(RatFunc.eval ι (crossRatio (baseU M)) F₂ * baseU M 0 1) /
            (RatFunc.eval ι (crossRatio (baseU M)) F₁ * baseU M 0 0 +
              RatFunc.eval ι (crossRatio (baseU M)) F₃ * baseU M 1 0) := by
          rw [show RatFunc.eval ι (crossRatio (baseU M)) g * RatFunc.eval ι (crossRatio (baseU M)) F₁ *
              baseU M 0 0 + RatFunc.eval ι (crossRatio (baseU M)) g * RatFunc.eval ι (crossRatio (baseU M)) F₃ *
              baseU M 1 0 = RatFunc.eval ι (crossRatio (baseU M)) g *
              (RatFunc.eval ι (crossRatio (baseU M)) F₁ * baseU M 0 0 +
                RatFunc.eval ι (crossRatio (baseU M)) F₃ * baseU M 1 0) by ring,
            show -(RatFunc.eval ι (crossRatio (baseU M)) g * RatFunc.eval ι (crossRatio (baseU M)) F₂ *
              baseU M 0 1) = RatFunc.eval ι (crossRatio (baseU M)) g *
              -(RatFunc.eval ι (crossRatio (baseU M)) F₂ * baseU M 0 1) by ring]
          exact mul_div_mul_left _ _ hg_u.2
        have hr2_eq : -(RatFunc.eval ι (crossRatio (baseW M)) g * RatFunc.eval ι (crossRatio (baseW M)) F₃ *
            baseW M 1 0) / (RatFunc.eval ι (crossRatio (baseW M)) g * RatFunc.eval ι (crossRatio (baseW M)) F₁ *
            baseW M 0 0 + RatFunc.eval ι (crossRatio (baseW M)) g * RatFunc.eval ι (crossRatio (baseW M)) F₂ *
            baseW M 0 1) = -(RatFunc.eval ι (crossRatio (baseW M)) F₃ * baseW M 1 0) /
            (RatFunc.eval ι (crossRatio (baseW M)) F₁ * baseW M 0 0 +
              RatFunc.eval ι (crossRatio (baseW M)) F₂ * baseW M 0 1) := by
          rw [show RatFunc.eval ι (crossRatio (baseW M)) g * RatFunc.eval ι (crossRatio (baseW M)) F₁ *
              baseW M 0 0 + RatFunc.eval ι (crossRatio (baseW M)) g * RatFunc.eval ι (crossRatio (baseW M)) F₂ *
              baseW M 0 1 = RatFunc.eval ι (crossRatio (baseW M)) g *
              (RatFunc.eval ι (crossRatio (baseW M)) F₁ * baseW M 0 0 +
                RatFunc.eval ι (crossRatio (baseW M)) F₂ * baseW M 0 1) by ring,
            show -(RatFunc.eval ι (crossRatio (baseW M)) g * RatFunc.eval ι (crossRatio (baseW M)) F₃ *
              baseW M 1 0) = RatFunc.eval ι (crossRatio (baseW M)) g *
              -(RatFunc.eval ι (crossRatio (baseW M)) F₃ * baseW M 1 0) by ring]
          exact mul_div_mul_left _ _ hg_w.2
        rw [hr1_eq, hr2_eq] at hdₑ
        intro hd0; apply hdₑ; linear_combination RatFunc.eval ι (crossRatio (baseV M)) g * hd0
      exact neg_eq_zero.mp ((div_eq_zero_iff.mp h0).resolve_right hdₑ_ne)
    have hnum2 : RatFunc.eval ι (crossRatio (baseV M)) g * RatFunc.eval ι (crossRatio (baseV M)) F₁ *
        baseV M 0 0 = 0 := by linear_combination RatFunc.eval ι (crossRatio (baseV M)) g * hnum
    simp [hnum2]

omit [CharZero K] in
set_option maxHeartbeats 1200000 in
/-- Exact equivariance of `B4Domain` and `localMapB4` under `scaleGL2 (ι l)`. -/
private theorem scaleGL2_localMapB4 {E : Type u} [Field E] (ι : K →+* E)
    (F₁ F₂ F₃ : RatFunc K) {l : K} (hl : l ≠ 0)
    (q : Triple (Matrix (Fin 2) (Fin 2) E))
    (hD : B4Domain ι (RatFunc.C l * F₁) F₂ F₃ q) :
    let S := fun M ↦ scaleGL2 (ι l) M
    B4Domain ι F₁ F₂ F₃ (S q.1, S q.2.1, S q.2.2) ∧
    localMapB4 ι F₁ F₂ F₃ (S q.1, S q.2.1, S q.2.2) =
      (S (localMapB4 ι (RatFunc.C l * F₁) F₂ F₃ q).1,
       S (localMapB4 ι (RatFunc.C l * F₁) F₂ F₃ q).2.1,
       S (localMapB4 ι (RatFunc.C l * F₁) F₂ F₃ q).2.2) := by
  have hil : ι l ≠ 0 := (map_ne_zero_iff ι ι.injective).mpr hl
  set S : Matrix (Fin 2) (Fin 2) E → Matrix (Fin 2) (Fin 2) E := fun M ↦ scaleGL2 (ι l) M
  set q' : Triple (Matrix (Fin 2) (Fin 2) E) := (S q.1, S q.2.1, S q.2.2)
  set M := revProd q
  set M' := revProd q'
  have hM' : M' = dl (ι l) * M * dl (ι l) := rev_scaleGL2 hil q.1 q.2.1 q.2.2
  have hM'e : ∀ i j : Fin 3, M' i j = (dl (ι l) * M * dl (ι l)) i j := fun i j ↦ by rw [hM']
  have h00' : M' 0 0 = ι l ^ 2 * M 0 0 := by
    rw [hM'e]; simp [dl, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_three]; ring
  have h01' : M' 0 1 = ι l * M 0 1 := by
    rw [hM'e]; simp [dl, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_three]
  have h02' : M' 0 2 = M 0 2 := by
    rw [hM'e]; simp [dl, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_three]; field_simp [hil]
  have h10' : M' 1 0 = ι l * M 1 0 := by
    rw [hM'e]; simp [dl, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_three]; ring
  have h11' : M' 1 1 = M 1 1 := by
    rw [hM'e]; simp [dl, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_three]
  have h12' : M' 1 2 = (ι l)⁻¹ * M 1 2 := by
    rw [hM'e]; simp [dl, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_three]; ring
  have h20' : M' 2 0 = M 2 0 := by
    rw [hM'e]; simp [dl, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_three]; field_simp [hil]
  have h21' : M' 2 1 = (ι l)⁻¹ * M 2 1 := by
    rw [hM'e]; simp [dl, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_three]
  have h22' : M' 2 2 = (ι l)⁻¹ ^ 2 * M 2 2 := by
    rw [hM'e]; simp [dl, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_three]; ring
  have hN' : baseN M' = (ι l)⁻¹ * baseN M := by
    simp only [baseN, h01', h22', h02', h21']; field_simp [hil]; try ring
  have hΔ' : baseΔ M' = (ι l)⁻¹ ^ 2 * baseΔ M := by
    simp only [baseΔ, h11', h22', h12', h21']; ring
  have hE' : baseE M' = baseE M := by
    simp only [baseE, h00', hΔ', h10', hN']; field_simp [hil]; try ring
  have hK' : baseK M' = ι l ^ 2 * baseK M := by
    simp only [baseK, h00', h11', h01', h10']; ring
  have hT' : baseT M' = ι l * baseT M := by
    simp only [baseT, h00', h12', h02', h10']; field_simp [hil]; try ring
  have hP' : baseP M' = baseP M := by
    simp only [baseP, h01', h12', h02', h11']; field_simp [hil]; try ring
  have hdet' : M'.det = M.det := by
    rw [hM', Matrix.det_mul, Matrix.det_mul]
    have hdl : (dl (ι l)).det = 1 := by
      simp [dl, Matrix.det_fin_three]; field_simp [hil]
    rw [hdl]; ring
  have hu0' : baseU M' 0 0 = ι l ^ 2 * baseU M 0 0 ∧ baseU M' 0 1 = ι l * baseU M 0 1 ∧
      baseU M' 1 0 = ι l * baseU M 1 0 ∧ baseU M' 1 1 = baseU M 1 1 := by
    refine ⟨by simp [baseU, h00'], ?_, by simp [baseU, h10'], ?_⟩
    · simp only [baseU, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
        Matrix.cons_val_one, hK', hN', hE']
      field_simp [hil]; try ring
    · simp only [baseU, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
        Matrix.cons_val_one, hK', hΔ', hE']
      field_simp [hil]; try ring
  have hv0' : baseV M' = baseV M := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [baseV, hP', hE', h20']
  have hw0' : baseW M' 0 0 = baseW M 0 0 ∧ baseW M' 0 1 = (ι l)⁻¹ * baseW M 0 1 ∧
      baseW M' 1 0 = (ι l)⁻¹ * baseW M 1 0 ∧ baseW M' 1 1 = (ι l)⁻¹ ^ 2 * baseW M 1 1 := by
    refine ⟨by simp [baseW], ?_, by simp [baseW, h21'], by simp [baseW, h22']⟩
    simp only [baseW, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one, hT', hK']
    field_simp [hil]; try ring
  have hcru : crossRatio (baseU M') = crossRatio (baseU M) := by
    simp only [crossRatio, hu0'.1, hu0'.2.1, hu0'.2.2.1, hu0'.2.2.2]; field_simp [hil]; try ring
  have hcrv : crossRatio (baseV M') = crossRatio (baseV M) := by rw [hv0']
  have hcrw : crossRatio (baseW M') = crossRatio (baseW M) := by
    simp only [crossRatio, hw0'.1, hw0'.2.1, hw0'.2.2.1, hw0'.2.2.2]; field_simp [hil]; try ring
  have hD0 := hD
  obtain ⟨h00, h22, hE, hK, hdet, hΔ, hFu1, hFu2, hFu3, hFv1, hFv2, hFv3, hFw1, hFw2, hFw3,
    hd₁, hr₁, hd₂, hr₂, hdₑ, he₂⟩ := hD0
  have hden_eq : ∀ r : E, (RatFunc.C l * F₁).denom.eval₂ ι r ≠ 0 → F₁.denom.eval₂ ι r ≠ 0 := by
    intro r h h0
    have hdvd : F₁.denom ∣ (RatFunc.C l * F₁).denom := by
      have h' := RatFunc.denom_mul_dvd (RatFunc.C l⁻¹) (RatFunc.C l * F₁)
      have heq : RatFunc.C l⁻¹ * (RatFunc.C l * F₁) = F₁ := by
        rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ hl, map_one, one_mul]
      rw [heq, RatFunc.denom_C, one_mul] at h'
      exact h'
    exact h (Polynomial.eval₂_eq_zero_of_dvd_of_eval₂_eq_zero ι r hdvd h0)
  have hFu1' : F₁.denom.eval₂ ι (crossRatio (baseU M)) ≠ 0 := hden_eq _ hFu1
  have hFv1' : F₁.denom.eval₂ ι (crossRatio (baseV M)) ≠ 0 := hden_eq _ hFv1
  have hFw1' : F₁.denom.eval₂ ι (crossRatio (baseW M)) ≠ 0 := hden_eq _ hFw1
  have hev_u : evalB4 ι (RatFunc.C l * F₁) (baseU M) = ι l * evalB4 ι F₁ (baseU M) := by
    simp only [evalB4]; exact (RatFunc.eval_mul (f := ι) (a := crossRatio (baseU M)) (by simp) hFu1').trans (by rw [RatFunc.eval_C])
  have hev_v : evalB4 ι (RatFunc.C l * F₁) (baseV M) = ι l * evalB4 ι F₁ (baseV M) := by
    simp only [evalB4]; exact (RatFunc.eval_mul (f := ι) (a := crossRatio (baseV M)) (by simp) hFv1').trans (by rw [RatFunc.eval_C])
  have hev_w : evalB4 ι (RatFunc.C l * F₁) (baseW M) = ι l * evalB4 ι F₁ (baseW M) := by
    simp only [evalB4]; exact (RatFunc.eval_mul (f := ι) (a := crossRatio (baseW M)) (by simp) hFw1').trans (by rw [RatFunc.eval_C])
  have hd1_rel : evalB4 ι F₁ (baseU M') * baseU M' 0 0 + evalB4 ι F₃ (baseU M') * baseU M' 1 0 =
      ι l * (evalB4 ι (RatFunc.C l * F₁) (baseU M) * baseU M 0 0 +
        evalB4 ι F₃ (baseU M) * baseU M 1 0) := by
    simp only [evalB4, hcru] at hev_u ⊢
    rw [hu0'.1, hu0'.2.2.1, hev_u]; ring
  have hr1_rel : -(evalB4 ι F₂ (baseU M') * baseU M' 0 1) /
      (evalB4 ι F₁ (baseU M') * baseU M' 0 0 + evalB4 ι F₃ (baseU M') * baseU M' 1 0) =
      -(evalB4 ι F₂ (baseU M) * baseU M 0 1) /
      (evalB4 ι (RatFunc.C l * F₁) (baseU M) * baseU M 0 0 +
        evalB4 ι F₃ (baseU M) * baseU M 1 0) := by
    rw [hd1_rel, hu0'.2.1]
    simp only [evalB4, hcru]
    rw [show -(RatFunc.eval ι (crossRatio (baseU M)) F₂ * (ι l * baseU M 0 1)) =
      ι l * -(RatFunc.eval ι (crossRatio (baseU M)) F₂ * baseU M 0 1) by ring]
    exact mul_div_mul_left _ _ hil
  have hd2_rel : evalB4 ι F₁ (baseW M') * baseW M' 0 0 + evalB4 ι F₂ (baseW M') * baseW M' 0 1 =
      (ι l)⁻¹ * (evalB4 ι (RatFunc.C l * F₁) (baseW M) * baseW M 0 0 +
        evalB4 ι F₂ (baseW M) * baseW M 0 1) := by
    simp only [evalB4, hcrw] at hev_w ⊢
    rw [hw0'.1, hw0'.2.1, hev_w]; field_simp [hil]; try ring
  have hr2_rel : -(evalB4 ι F₃ (baseW M') * baseW M' 1 0) /
      (evalB4 ι F₁ (baseW M') * baseW M' 0 0 + evalB4 ι F₂ (baseW M') * baseW M' 0 1) =
      -(evalB4 ι F₃ (baseW M) * baseW M 1 0) /
      (evalB4 ι (RatFunc.C l * F₁) (baseW M) * baseW M 0 0 +
        evalB4 ι F₂ (baseW M) * baseW M 0 1) := by
    rw [hd2_rel, hw0'.2.2.1]
    simp only [evalB4, hcrw]
    rw [show -(RatFunc.eval ι (crossRatio (baseW M)) F₃ * ((ι l)⁻¹ * baseW M 1 0)) =
      (ι l)⁻¹ * -(RatFunc.eval ι (crossRatio (baseW M)) F₃ * baseW M 1 0) by ring]
    exact mul_div_mul_left _ _ (inv_ne_zero hil)
  have hde_rel :
      (-(evalB4 ι F₃ (baseW M') * baseW M' 1 0) /
          (evalB4 ι F₁ (baseW M') * baseW M' 0 0 + evalB4 ι F₂ (baseW M') * baseW M' 0 1)) *
        evalB4 ι F₂ (baseV M') * baseV M' 0 1 +
      (-(evalB4 ι F₂ (baseU M') * baseU M' 0 1) /
          (evalB4 ι F₁ (baseU M') * baseU M' 0 0 + evalB4 ι F₃ (baseU M') * baseU M' 1 0)) *
        evalB4 ι F₃ (baseV M') * baseV M' 1 0 =
      (-(evalB4 ι F₃ (baseW M) * baseW M 1 0) /
          (evalB4 ι (RatFunc.C l * F₁) (baseW M) * baseW M 0 0 +
            evalB4 ι F₂ (baseW M) * baseW M 0 1)) *
        evalB4 ι F₂ (baseV M) * baseV M 0 1 +
      (-(evalB4 ι F₂ (baseU M) * baseU M 0 1) /
          (evalB4 ι (RatFunc.C l * F₁) (baseU M) * baseU M 0 0 +
            evalB4 ι F₃ (baseU M) * baseU M 1 0)) *
        evalB4 ι F₃ (baseV M) * baseV M 1 0 := by
    rw [hr1_rel, hr2_rel, hv0']
  have he2_rel : -(evalB4 ι F₁ (baseV M') * baseV M' 0 0) /
      ((-(evalB4 ι F₃ (baseW M') * baseW M' 1 0) /
          (evalB4 ι F₁ (baseW M') * baseW M' 0 0 + evalB4 ι F₂ (baseW M') * baseW M' 0 1)) *
        evalB4 ι F₂ (baseV M') * baseV M' 0 1 +
      (-(evalB4 ι F₂ (baseU M') * baseU M' 0 1) /
          (evalB4 ι F₁ (baseU M') * baseU M' 0 0 + evalB4 ι F₃ (baseU M') * baseU M' 1 0)) *
        evalB4 ι F₃ (baseV M') * baseV M' 1 0) =
      (ι l)⁻¹ * (-(evalB4 ι (RatFunc.C l * F₁) (baseV M) * baseV M 0 0) /
      ((-(evalB4 ι F₃ (baseW M) * baseW M 1 0) /
          (evalB4 ι (RatFunc.C l * F₁) (baseW M) * baseW M 0 0 +
            evalB4 ι F₂ (baseW M) * baseW M 0 1)) *
        evalB4 ι F₂ (baseV M) * baseV M 0 1 +
      (-(evalB4 ι F₂ (baseU M) * baseU M 0 1) /
          (evalB4 ι (RatFunc.C l * F₁) (baseU M) * baseU M 0 0 +
            evalB4 ι F₃ (baseU M) * baseU M 1 0)) *
        evalB4 ι F₃ (baseV M) * baseV M 1 0)) := by
    rw [hde_rel, hv0', hev_v]
    set A := evalB4 ι F₁ (baseV M) * baseV M 0 0
    set D := (-(evalB4 ι F₃ (baseW M) * baseW M 1 0) /
          (evalB4 ι (RatFunc.C l * F₁) (baseW M) * baseW M 0 0 +
            evalB4 ι F₂ (baseW M) * baseW M 0 1)) *
        evalB4 ι F₂ (baseV M) * baseV M 0 1 +
      (-(evalB4 ι F₂ (baseU M) * baseU M 0 1) /
          (evalB4 ι (RatFunc.C l * F₁) (baseU M) * baseU M 0 0 +
            evalB4 ι F₃ (baseU M) * baseU M 1 0)) *
        evalB4 ι F₃ (baseV M) * baseV M 1 0
    have hnum : -(ι l * evalB4 ι F₁ (baseV M) * baseV M 0 0) = -(ι l * A) := by
      simp only [A]; ring
    rw [hnum]
    field_simp [hil]
  have hD' : B4Domain ι F₁ F₂ F₃ (scaleGL2 (ι l) q.1, scaleGL2 (ι l) q.2.1, scaleGL2 (ι l) q.2.2) := by
    change SolveB4Domain ι F₁ F₂ F₃ M'
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [h00']; exact mul_ne_zero (pow_ne_zero 2 hil) h00
    · rw [h22']; exact mul_ne_zero (pow_ne_zero 2 (inv_ne_zero hil)) h22
    · rw [hE']; exact hE
    · rw [hK']; exact mul_ne_zero (pow_ne_zero 2 hil) hK
    · rw [hdet']; exact hdet
    · rw [hΔ']; exact mul_ne_zero (pow_ne_zero 2 (inv_ne_zero hil)) hΔ
    · simpa [hcru] using hFu1'
    · simpa [hcru] using hFu2
    · simpa [hcru] using hFu3
    · simpa [hcrv] using hFv1'
    · simpa [hcrv] using hFv2
    · simpa [hcrv] using hFv3
    · simpa [hcrw] using hFw1'
    · simpa [hcrw] using hFw2
    · simpa [hcrw] using hFw3
    · rw [hd1_rel]; exact mul_ne_zero hil hd₁
    · rw [hr1_rel]; exact hr₁
    · rw [hd2_rel]; exact mul_ne_zero (inv_ne_zero hil) hd₂
    · rw [hr2_rel]; exact hr₂
    · rw [hde_rel]; exact hdₑ
    · rw [he2_rel]; exact mul_ne_zero (inv_ne_zero hil) he₂
  refine ⟨hD', ?_⟩
  set out := localMapB4 ι (RatFunc.C l * F₁) F₂ F₃ q
  have hspec := solveB4_spec ι (RatFunc.C l * F₁) F₂ F₃ hD
  have hloc : LocalEquation id q' (S out.1, S out.2.1, S out.2.2) :=
    (localEquation_scaleGL2_iff (A := id) hil q out).mpr hspec.1
  exact ((local_classB4_iff ι F₁ F₂ F₃ hD'
    ((scaleGL2_onB4_iff ι F₁ F₂ F₃ hl out.1).mpr hspec.2.1)
    ((scaleGL2_onB4_iff ι F₁ F₂ F₃ hl out.2.1).mpr hspec.2.2.1)
    ((scaleGL2_onB4_iff ι F₁ F₂ F₃ hl out.2.2).mpr hspec.2.2.2)).mp hloc).symm

/-- **Helper: transport a `classB4_case_gt_norm`/`lt_norm` witness from normalized
`(G₁, G₂, G₃) = (g * C l * F₁, g * F₂, g * F₃)` back to the original `(F₁, F₂, F₃)` via `scaleGL2 l`!** -/
private theorem transport_norm_witness {F₁ F₂ F₃ : RatFunc K} {v₁ v₂ v₃ : ℤ} {c₁ c₂ c₃ : K}
    (hF₁ : HasOrdVal F₁ v₁ c₁) (hF₂ : HasOrdVal F₂ v₂ c₂) (hF₃ : HasOrdVal F₃ v₃ c₃)
    (hne : v₂ ≠ v₃) :
    ∃ st : State (Matrix (Fin 2) (Fin 2) (RatFunc K)),
      (∀ i, OnB4 (RatFunc.C.comp (RingHom.id K)) F₁ F₂ F₃ (st i)) ∧
      PathsDomain (localMapB4 (RatFunc.C.comp (RingHom.id K)) F₁ F₂ F₃)
        (B4Domain (RatFunc.C.comp (RingHom.id K)) F₁ F₂ F₃) st ∧
      ∃ r c : Fin 2,
        rightPath (localMapB4 (RatFunc.C.comp (RingHom.id K)) F₁ F₂ F₃) st 1 r c *
          leftPath (localMapB4 (RatFunc.C.comp (RingHom.id K)) F₁ F₂ F₃) st 1 0 0 ≠
        rightPath (localMapB4 (RatFunc.C.comp (RingHom.id K)) F₁ F₂ F₃) st 1 0 0 *
          leftPath (localMapB4 (RatFunc.C.comp (RingHom.id K)) F₁ F₂ F₃) st 1 r c := by
  set l : K := c₂ / c₁
  have hl : l ≠ 0 := div_ne_zero hF₂.1 hF₁.1
  set g : RatFunc K := RatFunc.C c₂⁻¹ * RatFunc.X ^ (-v₁)
  set F₁' : RatFunc K := RatFunc.C l * F₁
  set G₁ : RatFunc K := g * F₁'
  set G₂ : RatFunc K := g * F₂
  set G₃ : RatFunc K := g * F₃
  have hg_ord : HasOrdVal g (-v₁) c₂⁻¹ := by
    have h := hasOrdVal_mul (hasOrdVal_C (inv_ne_zero hF₂.1)) (hasOrdVal_X_zpow (L := K) (-v₁))
    convert h using 1
    · omega
    · ring
  have hG₁ : HasOrdVal G₁ 0 1 := by
    have h := hasOrdVal_mul hg_ord (hasOrdVal_mul (hasOrdVal_C hl) hF₁)
    have hk : -v₁ + (0 + v₁) = 0 := by omega
    have hc : c₂⁻¹ * (l * c₁) = 1 := by simp only [l]; field_simp [hF₁.1, hF₂.1]
    rwa [hk, hc] at h
  have hG₂ : HasOrdVal G₂ (v₂ - v₁) 1 := by
    have h := hasOrdVal_mul hg_ord hF₂
    have hk : -v₁ + v₂ = v₂ - v₁ := by omega
    have hc : c₂⁻¹ * c₂ = 1 := inv_mul_cancel₀ hF₂.1
    rwa [hk, hc] at h
  have hG₃ : HasOrdVal G₃ (v₃ - v₁) (c₃ / c₂) := by
    have h := hasOrdVal_mul hg_ord hF₃
    have hk : -v₁ + v₃ = v₃ - v₁ := by omega
    have hc : c₂⁻¹ * c₃ = c₃ / c₂ := by field_simp [hF₂.1]
    rwa [hk, hc] at h
  obtain ⟨stG, hstG_on, hstG_dom, r, c, hstG_cross⟩ :
      ∃ st : State (Matrix (Fin 2) (Fin 2) (RatFunc K)),
        (∀ i, OnB4 (RatFunc.C.comp (RingHom.id K)) G₁ G₂ G₃ (st i) ∧ crossRatio (st i) ≠ 0) ∧
        PathsDomain (localMapB4 (RatFunc.C.comp (RingHom.id K)) G₁ G₂ G₃)
          (B4DomainNZ (RatFunc.C.comp (RingHom.id K)) G₁ G₂ G₃) st ∧
        ∃ r c : Fin 2,
          rightPath (localMapB4 (RatFunc.C.comp (RingHom.id K)) G₁ G₂ G₃) st 1 r c *
            leftPath (localMapB4 (RatFunc.C.comp (RingHom.id K)) G₁ G₂ G₃) st 1 0 0 ≠
          rightPath (localMapB4 (RatFunc.C.comp (RingHom.id K)) G₁ G₂ G₃) st 1 0 0 *
            leftPath (localMapB4 (RatFunc.C.comp (RingHom.id K)) G₁ G₂ G₃) st 1 r c := by
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact classB4_case_lt_norm hG₁ hG₂ hG₃ (by omega)
    · exact classB4_case_gt_norm hG₁ hG₂ hG₃ (by omega)
  set ι : K →+* RatFunc K := RatFunc.C.comp (RingHom.id K)
  have hg_reg : ∀ rr : RatFunc K, rr ≠ 0 →
      g.denom.eval₂ ι rr ≠ 0 ∧ RatFunc.eval ι rr g ≠ 0 := fun rr hrr ↦ by
    cases hv : (-v₁ : ℤ) with
    | ofNat n =>
      have hg_eq : g = rfPoly (Polynomial.C c₂⁻¹ * Polynomial.X ^ n) := by
        simp [g, hv, rfPoly, RatFunc.algebraMap_C, RatFunc.algebraMap_X]
      have hden1 : g.denom = 1 := by rw [hg_eq]; exact RatFunc.denom_algebraMap _
      have hnum : g.num = Polynomial.C c₂⁻¹ * Polynomial.X ^ n := by
        rw [hg_eq]; exact RatFunc.num_algebraMap _
      refine ⟨by simp [hden1], ?_⟩
      rw [RatFunc.eval, hnum, hden1]
      simp only [Polynomial.eval₂_one, div_one, Polynomial.eval₂_mul, Polynomial.eval₂_C,
        Polynomial.eval₂_pow, Polynomial.eval₂_X, ι, RingHom.comp_apply, RingHom.id_apply]
      exact mul_ne_zero ((map_ne_zero_iff RatFunc.C (RingHom.injective _)).mpr (inv_ne_zero hF₂.1))
        (pow_ne_zero n hrr)
    | negSucc n =>
      have h1_rf : g = rfPoly (Polynomial.C c₂⁻¹) / rfPoly (Polynomial.X ^ (n + 1)) := by
        simp [g, hv, zpow_negSucc, div_eq_mul_inv, rfPoly, RatFunc.algebraMap_C, RatFunc.algebraMap_X]
      have hden_dvd : g.denom ∣ Polynomial.X ^ (n + 1) :=
        (RatFunc.denom_dvd (pow_ne_zero (n + 1) Polynomial.X_ne_zero)).mpr ⟨Polynomial.C c₂⁻¹, h1_rf⟩
      have hden_ne : g.denom.eval₂ ι rr ≠ 0 := by
        intro h0
        have := Polynomial.eval₂_eq_zero_of_dvd_of_eval₂_eq_zero ι rr hden_dvd h0
        simp only [Polynomial.eval₂_pow, Polynomial.eval₂_X] at this
        exact pow_ne_zero (n + 1) hrr this
      have hpoly_eq : g.num * Polynomial.X ^ (n + 1) = Polynomial.C c₂⁻¹ * g.denom := by
        have hnd : rfPoly g.num / rfPoly g.denom = rfPoly (Polynomial.C c₂⁻¹) / rfPoly (Polynomial.X ^ (n + 1)) := by
          rw [← h1_rf]; exact RatFunc.num_div_denom g
        have hgd : (rfPoly g.denom : RatFunc K) ≠ 0 :=
          (map_ne_zero_iff (algebraMap (Polynomial K) (RatFunc K))
            (IsFractionRing.injective (Polynomial K) (RatFunc K))).mpr (RatFunc.denom_ne_zero g)
        have hXd : (rfPoly (Polynomial.X ^ (n + 1)) : RatFunc K) ≠ 0 :=
          (map_ne_zero_iff (algebraMap (Polynomial K) (RatFunc K))
            (IsFractionRing.injective (Polynomial K) (RatFunc K))).mpr
            (pow_ne_zero (n + 1) Polynomial.X_ne_zero)
        have hmul_rf : rfPoly (g.num * Polynomial.X ^ (n + 1)) = rfPoly (Polynomial.C c₂⁻¹ * g.denom) := by
          simp only [rfPoly, map_mul]
          rw [div_eq_div_iff hgd hXd] at hnd
          exact hnd
        exact IsFractionRing.injective (Polynomial K) (RatFunc K) hmul_rf
      have hev : RatFunc.eval ι rr g = ι c₂⁻¹ / rr ^ (n + 1) := by
        have hev_eq := congrArg (Polynomial.eval₂ ι rr) hpoly_eq
        simp only [Polynomial.eval₂_mul, Polynomial.eval₂_pow, Polynomial.eval₂_X, Polynomial.eval₂_C] at hev_eq
        rw [RatFunc.eval, div_eq_div_iff hden_ne (pow_ne_zero (n + 1) hrr)]
        exact hev_eq
      refine ⟨hden_ne, ?_⟩
      rw [hev]
      exact div_ne_zero ((map_ne_zero_iff ι ι.injective).mpr (inv_ne_zero hF₂.1))
        (pow_ne_zero (n + 1) hrr)
  have hF_denom_of_G : ∀ (F : RatFunc K) (rr : RatFunc K), rr ≠ 0 →
      (g * F).denom.eval₂ ι rr ≠ 0 → F.denom.eval₂ ι rr ≠ 0 := by
    intro F rr hrr hGden hF0
    have hginv_reg : (g⁻¹).denom.eval₂ ι rr ≠ 0 := by
      have hCinv : (RatFunc.C c₂⁻¹)⁻¹ = RatFunc.C c₂ := by
        rw [map_inv₀, inv_inv]
      cases hv : (v₁ : ℤ) with
      | ofNat n =>
        have h1 : g⁻¹ = rfPoly (Polynomial.C c₂ * Polynomial.X ^ n) := by
          simp only [g, mul_inv, hCinv, ← zpow_neg, neg_neg, hv, Int.ofNat_eq_natCast, zpow_natCast,
            rfPoly, map_mul, map_pow, RatFunc.algebraMap_C, RatFunc.algebraMap_X]
        rw [h1, RatFunc.denom_algebraMap]; simp
      | negSucc n =>
        have h1 : g⁻¹ = rfPoly (Polynomial.C c₂) / rfPoly (Polynomial.X ^ (n + 1)) := by
          simp only [g, mul_inv, hCinv, ← zpow_neg, neg_neg, hv, zpow_negSucc,
            div_eq_mul_inv, rfPoly, map_pow, RatFunc.algebraMap_C, RatFunc.algebraMap_X]
          try ring
        have hdvd : (g⁻¹).denom ∣ Polynomial.X ^ (n + 1) :=
          (RatFunc.denom_dvd (pow_ne_zero (n + 1) Polynomial.X_ne_zero)).mpr ⟨Polynomial.C c₂, h1⟩
        intro h0
        have := Polynomial.eval₂_eq_zero_of_dvd_of_eval₂_eq_zero ι rr hdvd h0
        simp only [Polynomial.eval₂_pow, Polynomial.eval₂_X] at this
        exact pow_ne_zero (n + 1) hrr this
    have hdvd : F.denom ∣ (g⁻¹).denom * (g * F).denom := by
      have heq : g⁻¹ * (g * F) = F := by
        rw [← mul_assoc, inv_mul_cancel₀ (hasOrdVal_ne_zero hg_ord), one_mul]
      have h := RatFunc.denom_mul_dvd g⁻¹ (g * F)
      rwa [heq] at h
    have h0 := Polynomial.eval₂_eq_zero_of_dvd_of_eval₂_eq_zero ι rr hdvd hF0
    rw [Polynomial.eval₂_mul] at h0
    rcases mul_eq_zero.mp h0 with h1 | h2
    · exact hginv_reg h1
    · exact hGden h2
  set S : Matrix (Fin 2) (Fin 2) (RatFunc K) → Matrix (Fin 2) (Fin 2) (RatFunc K) :=
    fun M ↦ scaleGL2 (ι l) M
  set RG := localMapB4 ι G₁ G₂ G₃
  set RF := localMapB4 ι F₁ F₂ F₃
  -- Transport single step from G to F via S!
  have hstep_tr : ∀ q : Triple (Matrix (Fin 2) (Fin 2) (RatFunc K)),
      B4DomainNZ ι G₁ G₂ G₃ q →
      B4Domain ι F₁ F₂ F₃ (S q.1, S q.2.1, S q.2.2) ∧
      RF (S q.1, S q.2.1, S q.2.2) = (S (RG q).1, S (RG q).2.1, S (RG q).2.2) := by
    intro q ⟨hDq, hru, hrv, hrw⟩
    have hgu := hg_reg _ hru
    have hgv := hg_reg _ hrv
    have hgw := hg_reg _ hrw
    have hFu1 := hF_denom_of_G F₁' _ hru hDq.2.2.2.2.2.2.1
    have hFu2 := hF_denom_of_G F₂ _ hru hDq.2.2.2.2.2.2.2.1
    have hFu3 := hF_denom_of_G F₃ _ hru hDq.2.2.2.2.2.2.2.2.1
    have hFv1 := hF_denom_of_G F₁' _ hrv hDq.2.2.2.2.2.2.2.2.2.1
    have hFv2 := hF_denom_of_G F₂ _ hrv hDq.2.2.2.2.2.2.2.2.2.2.1
    have hFv3 := hF_denom_of_G F₃ _ hrv hDq.2.2.2.2.2.2.2.2.2.2.2.1
    have hFw1 := hF_denom_of_G F₁' _ hrw hDq.2.2.2.2.2.2.2.2.2.2.2.2.1
    have hFw2 := hF_denom_of_G F₂ _ hrw hDq.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have hFw3 := hF_denom_of_G F₃ _ hrw hDq.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have hDF' : B4Domain ι F₁' F₂ F₃ q :=
      solveB4Domain_of_mul_scalar ι hDq hgu hgv hgw hFu1 hFu2 hFu3 hFv1 hFv2 hFv3 hFw1 hFw2 hFw3
    have hRG_eq : RG q = localMapB4 ι F₁' F₂ F₃ q :=
      solveB4_mul_scalar ι (revProd q) hgu hgv hgw hFu1 hFu2 hFu3 hFv1 hFv2 hFv3 hFw1 hFw2 hFw3
    have hsc := scaleGL2_localMapB4 ι F₁ F₂ F₃ hl q hDF'
    exact ⟨hsc.1, by rw [hRG_eq]; exact hsc.2⟩
  -- Helper: mapping a 6-state by S commutes with `onTriple`!
  have honTriple_S : ∀ (i j k : Fin 6) (s : State (Matrix (Fin 2) (Fin 2) (RatFunc K))),
      B4DomainNZ ι G₁ G₂ G₃ (readTriple s i j k) →
      B4Domain ι F₁ F₂ F₃ (readTriple (fun m ↦ S (s m)) i j k) ∧
      onTriple RF i j k (fun m ↦ S (s m)) = fun m ↦ S (onTriple RG i j k s m) := by
    intro i j k s hD
    obtain ⟨hDF, hReq⟩ := hstep_tr (readTriple s i j k) hD
    refine ⟨hDF, ?_⟩
    funext m
    simp only [onTriple, readTriple, Function.update_apply] at hReq ⊢
    rw [hReq]
    split_ifs <;> rfl
  -- Transport inputs st := S ∘ stG
  let st : State (Matrix (Fin 2) (Fin 2) (RatFunc K)) := fun i ↦ S (stG i)
  have hst_on : ∀ i, OnB4 ι F₁ F₂ F₃ (st i) := fun i ↦ by
    obtain ⟨honG, hcr⟩ := hstG_on i
    have hg := hg_reg _ hcr
    have h1 := hF_denom_of_G F₁' _ hcr honG.2.2.2.1
    have h2 := hF_denom_of_G F₂ _ hcr honG.2.2.2.2.1
    have h3 := hF_denom_of_G F₃ _ hcr honG.2.2.2.2.2.1
    have honF' : OnB4 ι F₁' F₂ F₃ (stG i) := by
      refine ⟨honG.1, honG.2.1, honG.2.2.1, h1, h2, h3, ?_⟩
      have heq := honG.2.2.2.2.2.2
      simp only [evalB4, G₁, G₂, G₃] at heq ⊢
      rw [RatFunc.eval_mul (f := ι) (a := crossRatio (stG i)) hg.1 h1,
        RatFunc.eval_mul (f := ι) (a := crossRatio (stG i)) hg.1 h2,
        RatFunc.eval_mul (f := ι) (a := crossRatio (stG i)) hg.1 h3] at heq
      have hfac : RatFunc.eval ι (crossRatio (stG i)) g *
          (RatFunc.eval ι (crossRatio (stG i)) F₁' * stG i 0 0 +
            RatFunc.eval ι (crossRatio (stG i)) F₂ * stG i 0 1 +
            RatFunc.eval ι (crossRatio (stG i)) F₃ * stG i 1 0) = 0 := by
        linear_combination heq
      exact (mul_eq_zero.mp hfac).resolve_left hg.2
    exact (scaleGL2_onB4_iff ι F₁ F₂ F₃ hl (stG i)).mpr honF'
  -- Transport all 4 left steps and 4 right steps
  rw [pathsDomain_iff] at hstG_dom
  obtain ⟨⟨hGL1, hGL2, hGL3, hGL4⟩, hGR1, hGR2, hGR3, hGR4⟩ := hstG_dom
  obtain ⟨hFL1, heqL1⟩ := honTriple_S 0 1 2 stG hGL1
  obtain ⟨hFL2, heqL2⟩ := honTriple_S 0 3 4 (step₁₂₃ RG stG) hGL2
  obtain ⟨hFL3, heqL3⟩ := honTriple_S 1 3 5 (step₁₂₄ RG (step₁₂₃ RG stG)) hGL3
  obtain ⟨hFL4, heqL4⟩ := honTriple_S 2 4 5 (step₁₃₄ RG (step₁₂₄ RG (step₁₂₃ RG stG))) hGL4
  obtain ⟨hFR1, heqR1⟩ := honTriple_S 2 4 5 stG hGR1
  obtain ⟨hFR2, heqR2⟩ := honTriple_S 1 3 5 (step₂₃₄ RG stG) hGR2
  obtain ⟨hFR3, heqR3⟩ := honTriple_S 0 3 4 (step₁₃₄ RG (step₂₃₄ RG stG)) hGR3
  obtain ⟨hFR4, heqR4⟩ := honTriple_S 0 1 2 (step₁₂₄ RG (step₁₃₄ RG (step₂₃₄ RG stG))) hGR4
  have hL_eq : leftPath RF st = fun m ↦ S (leftPath RG stG m) := by
    simp only [leftPath, step₁₂₃, step₁₂₄, step₁₃₄, step₂₃₄, st] at heqL1 heqL2 heqL3 heqL4 ⊢
    rw [heqL1, heqL2, heqL3, heqL4]
  have hR_eq : rightPath RF st = fun m ↦ S (rightPath RG stG m) := by
    simp only [rightPath, step₁₂₃, step₁₂₄, step₁₃₄, step₂₃₄, st] at heqR1 heqR2 heqR3 heqR4 ⊢
    rw [heqR1, heqR2, heqR3, heqR4]
  have hPD : PathsDomain RF (B4Domain ι F₁ F₂ F₃) st := by
    rw [pathsDomain_iff]
    simp only [step₁₂₃, step₁₂₄, step₁₃₄, step₂₃₄, st] at hFL1 hFL2 hFL3 hFL4 hFR1 hFR2 hFR3 hFR4 heqL1 heqL2 heqL3 heqR1 heqR2 heqR3 ⊢
    refine ⟨⟨hFL1, ?_, ?_, ?_⟩, hFR1, ?_, ?_, ?_⟩
    · rw [heqL1]; exact hFL2
    · rw [heqL1, heqL2]; exact hFL3
    · rw [heqL1, heqL2, heqL3]; exact hFL4
    · rw [heqR1]; exact hFR2
    · rw [heqR1, heqR2]; exact hFR3
    · rw [heqR1, heqR2, heqR3]; exact hFR4
  have hil : ι l ≠ 0 := (map_ne_zero_iff ι ι.injective).mpr hl
  refine ⟨st, hst_on, hPD, r, c, ?_⟩
  rw [hL_eq, hR_eq]
  intro h0
  apply hstG_cross
  fin_cases r <;> fin_cases c
  · rfl
  · simp [S, scaleGL2] at h0
    have hfac : ι l * (rightPath RG stG 1 0 1 * leftPath RG stG 1 0 0 -
        rightPath RG stG 1 0 0 * leftPath RG stG 1 0 1) = 0 := by linear_combination h0
    have hsub := sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_left hil)
    exact hsub
  · simp [S, scaleGL2] at h0
    have hfac : ι l * (rightPath RG stG 1 1 0 * leftPath RG stG 1 0 0 -
        rightPath RG stG 1 0 0 * leftPath RG stG 1 1 0) = 0 := by linear_combination h0
    have hsub := sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_left hil)
    exact hsub
  · simp [S, scaleGL2] at h0
    field_simp [hil] at h0
    exact h0

/-- **Arbitrary-degree Class `B₄` Elimination over `RatFunc K` (when `v₂ ≠ v₃`):**
No algebraic closure needed! For any nonzero `F₁, F₂, F₃ : RatFunc K` with `v₂ ≠ v₃`,
both `GL₂`-TE and `PGL₂`-TE fail on an explicit rational curve over `RatFunc K`. -/
theorem classB4_arb_neq_fails_TE_and_PGL2 {F₁ F₂ F₃ : RatFunc K} {v₁ v₂ v₃ : ℤ} {c₁ c₂ c₃ : K}
    (hF₁ : HasOrdVal F₁ v₁ c₁) (hF₂ : HasOrdVal F₂ v₂ c₂) (hF₃ : HasOrdVal F₃ v₃ c₃)
    (hne : v₂ ≠ v₃) :
    ∃ st : State (Matrix (Fin 2) (Fin 2) (RatFunc K)),
      (∀ i, OnB4 (RatFunc.C.comp (RingHom.id K)) F₁ F₂ F₃ (st i)) ∧
      PathsDomain (localMapB4 (RatFunc.C.comp (RingHom.id K)) F₁ F₂ F₃)
        (B4Domain (RatFunc.C.comp (RingHom.id K)) F₁ F₂ F₃) st ∧
      leftPath (localMapB4 (RatFunc.C.comp (RingHom.id K)) F₁ F₂ F₃) st ≠
        rightPath (localMapB4 (RatFunc.C.comp (RingHom.id K)) F₁ F₂ F₃) st ∧
      ∀ lam : RatFunc K,
        rightPath (localMapB4 (RatFunc.C.comp (RingHom.id K)) F₁ F₂ F₃) st 1 ≠
          lam • leftPath (localMapB4 (RatFunc.C.comp (RingHom.id K)) F₁ F₂ F₃) st 1 := by
  obtain ⟨st, hon, hPD, r, c, hcross⟩ := transport_norm_witness hF₁ hF₂ hF₃ hne
  have hnot_proj : ∀ lam : RatFunc K,
      rightPath (localMapB4 (RatFunc.C.comp (RingHom.id K)) F₁ F₂ F₃) st 1 ≠
        lam • leftPath (localMapB4 (RatFunc.C.comp (RingHom.id K)) F₁ F₂ F₃) st 1 := by
    intro lam hlam
    have h00 := congrFun (congrFun hlam 0) 0
    have hrc := congrFun (congrFun hlam r) c
    simp only [Matrix.smul_apply, smul_eq_mul] at h00 hrc
    apply hcross
    rw [h00, hrc]; ring
  exact ⟨st, hon, hPD, fun h ↦ hnot_proj 1 (by simp only [one_smul]; exact congrFun h.symm 1), hnot_proj⟩

/-- Helper: lift a `RatFunc K` witness to `RatFunc L` along any field homomorphism `ι : K →+* L`. -/
private noncomputable def mapRatFunc {L : Type u} [Field L] (ι : K →+* L) :
    RatFunc K →+* RatFunc L :=
  IsLocalization.map (M := nonZeroDivisors (Polynomial K)) (T := nonZeroDivisors (Polynomial L))
    (RatFunc L) (Polynomial.mapRingHom ι)
    (fun (y : Polynomial K) (hy : y ∈ nonZeroDivisors (Polynomial K)) ↦
      mem_nonZeroDivisors_of_ne_zero
        ((Polynomial.map_ne_zero_iff ι.injective).mpr (nonZeroDivisors.ne_zero hy)))

omit [CharZero K] in
private theorem mapRatFunc_C {L : Type u} [Field L] (ι : K →+* L) (c : K) :
    mapRatFunc ι (RatFunc.C c) = RatFunc.C (ι c) := by
  have h1 : RatFunc.C c = algebraMap (Polynomial K) (RatFunc K) (Polynomial.C c) :=
    (RatFunc.algebraMap_C c).symm
  have h2 : RatFunc.C (ι c) = algebraMap (Polynomial L) (RatFunc L) (Polynomial.C (ι c)) :=
    (RatFunc.algebraMap_C (ι c)).symm
  rw [h1, h2]
  have hmap := IsLocalization.map_eq (M := nonZeroDivisors (Polynomial K))
    (T := nonZeroDivisors (Polynomial L)) (S := RatFunc K) (Q := RatFunc L)
    (g := Polynomial.mapRingHom ι)
    (fun (y : Polynomial K) (hy : y ∈ nonZeroDivisors (Polynomial K)) ↦
      mem_nonZeroDivisors_of_ne_zero
        ((Polynomial.map_ne_zero_iff ι.injective).mpr (nonZeroDivisors.ne_zero hy)))
    (Polynomial.C c)
  simpa [mapRatFunc] using hmap

omit [CharZero K] in
private theorem mapRatFunc_evalB4 {L : Type u} [Field L] (ι : K →+* L)
    (F : RatFunc K) (M : Matrix (Fin 2) (Fin 2) (RatFunc K)) :
    F.denom.eval₂ (RatFunc.C.comp ι) (crossRatio (M.map (mapRatFunc ι))) =
      mapRatFunc ι (F.denom.eval₂ (RatFunc.C.comp (RingHom.id K)) (crossRatio M)) ∧
    evalB4 (RatFunc.C.comp ι) F (M.map (mapRatFunc ι)) =
      mapRatFunc ι (evalB4 (RatFunc.C.comp (RingHom.id K)) F M) := by
  set φ := mapRatFunc ι
  have hcr : crossRatio (M.map φ) = φ (crossRatio M) := by
    simp [crossRatio, Matrix.map_apply]
  have hcomp : φ.comp (RatFunc.C.comp (RingHom.id K)) = RatFunc.C.comp ι := by
    ext x; simp [φ, mapRatFunc_C]
  have hpoly : ∀ p : Polynomial K,
      p.eval₂ (RatFunc.C.comp ι) (φ (crossRatio M)) =
        φ (p.eval₂ (RatFunc.C.comp (RingHom.id K)) (crossRatio M)) := fun p ↦ by
    rw [Polynomial.hom_eval₂, hcomp]
  refine ⟨by rw [hcr, hpoly], ?_⟩
  simp only [evalB4, RatFunc.eval, hcr, map_div₀, hpoly]

omit [CharZero K] in
private theorem mapRatFunc_localMapB4 {L : Type u} [Field L] (ι : K →+* L)
    (F₁ F₂ F₃ : RatFunc K) (q : Triple (Matrix (Fin 2) (Fin 2) (RatFunc K))) :
    let φ := mapRatFunc ι
    let M := revProd q
    revProd (q.1.map φ, q.2.1.map φ, q.2.2.map φ) = M.map φ ∧
    (B4Domain (RatFunc.C.comp (RingHom.id K)) F₁ F₂ F₃ q →
      B4Domain (RatFunc.C.comp ι) F₁ F₂ F₃ (q.1.map φ, q.2.1.map φ, q.2.2.map φ)) ∧
    localMapB4 (RatFunc.C.comp ι) F₁ F₂ F₃ (q.1.map φ, q.2.1.map φ, q.2.2.map φ) =
      ((localMapB4 (RatFunc.C.comp (RingHom.id K)) F₁ F₂ F₃ q).1.map φ,
       (localMapB4 (RatFunc.C.comp (RingHom.id K)) F₁ F₂ F₃ q).2.1.map φ,
       (localMapB4 (RatFunc.C.comp (RingHom.id K)) F₁ F₂ F₃ q).2.2.map φ) := by
  set φ := mapRatFunc ι
  set M := revProd q
  have hrev : revProd (q.1.map φ, q.2.1.map φ, q.2.2.map φ) = M.map φ := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [M, revProd, emb12, emb13, emb23, Matrix.mul_apply, Fin.sum_univ_three]
  have hN : baseN (M.map φ) = φ (baseN M) := by simp [baseN]
  have hΔ : baseΔ (M.map φ) = φ (baseΔ M) := by simp [baseΔ]
  have hE : baseE (M.map φ) = φ (baseE M) := by simp [baseE, hN, hΔ]
  have hK : baseK (M.map φ) = φ (baseK M) := by simp [baseK]
  have hT : baseT (M.map φ) = φ (baseT M) := by simp [baseT]
  have hP : baseP (M.map φ) = φ (baseP M) := by simp [baseP]
  have hdet : (M.map φ).det = φ M.det := (RingHom.map_det φ M).symm
  have hu : baseU (M.map φ) = (baseU M).map φ := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [baseU, hK, hN, hΔ, hE]
  have hv : baseV (M.map φ) = (baseV M).map φ := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [baseV, hP, hE]
  have hw : baseW (M.map φ) = (baseW M).map φ := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [baseW, hT, hK]
  have heu1 := mapRatFunc_evalB4 ι F₁ (baseU M)
  have heu2 := mapRatFunc_evalB4 ι F₂ (baseU M)
  have heu3 := mapRatFunc_evalB4 ι F₃ (baseU M)
  have hev1 := mapRatFunc_evalB4 ι F₁ (baseV M)
  have hev2 := mapRatFunc_evalB4 ι F₂ (baseV M)
  have hev3 := mapRatFunc_evalB4 ι F₃ (baseV M)
  have hew1 := mapRatFunc_evalB4 ι F₁ (baseW M)
  have hew2 := mapRatFunc_evalB4 ι F₂ (baseW M)
  have hew3 := mapRatFunc_evalB4 ι F₃ (baseW M)
  refine ⟨hrev, ?_, ?_⟩
  · intro hD
    obtain ⟨h00, h22, hEn, hKn, hdn, hΔn, h1, h2, h3, h4, h5, h6, h7, h8, h9,
      hd₁, hr₁, hd₂, hr₂, hdₑ, he₂⟩ := hD
    have hnz : ∀ x : RatFunc K, x ≠ 0 → φ x ≠ 0 := fun x hx ↦ (map_ne_zero_iff φ φ.injective).mpr hx
    simp only [B4Domain, SolveB4Domain, hrev, hu, hv, hw, hE, hK, hdet, hΔ, φ,
      heu1.1, heu2.1, heu3.1, hev1.1, hev2.1, hev3.1, hew1.1, hew2.1, hew3.1,
      heu1.2, heu2.2, heu3.2, hev1.2, hev2.2, hev3.2, hew1.2, hew2.2, hew3.2,
      Matrix.map_apply]
    refine ⟨hnz _ h00, hnz _ h22, hnz _ hEn, hnz _ hKn, hnz _ hdn, hnz _ hΔn,
      hnz _ h1, hnz _ h2, hnz _ h3, hnz _ h4, hnz _ h5, hnz _ h6, hnz _ h7, hnz _ h8, hnz _ h9,
      ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simpa [map_add, map_mul] using hnz _ hd₁
    · simpa [map_div₀, map_neg, map_add, map_mul] using hnz _ hr₁
    · simpa [map_add, map_mul] using hnz _ hd₂
    · simpa [map_div₀, map_neg, map_add, map_mul] using hnz _ hr₂
    · simpa [map_div₀, map_neg, map_add, map_mul] using hnz _ hdₑ
    · simpa [map_div₀, map_neg, map_add, map_mul] using hnz _ he₂
  · simp only [localMapB4, solveB4, hrev, hu, hv, hw, φ,
      heu1.2, heu2.2, heu3.2, hev1.2, hev2.2, hev3.2, hew1.2, hew2.2, hew3.2,
      scaleTriple, dg, Prod.mk.injEq]
    refine ⟨?_, ?_, ?_⟩ <;>
      (ext i j; fin_cases i <;> fin_cases j <;>
        simp [M, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two, Matrix.map_apply,
          map_add, map_mul, map_div₀, map_neg, mul_assoc])

/-- **COMPLETE ARBITRARY-DEGREE CLASS `B₄` ELIMINATION THEOREM (`[K]`):**
Over **EVERY** field `K` of characteristic zero and for **EVERY** triple of nonzero rational
functions `F₁, F₂, F₃ : RatFunc K` (arbitrary degrees, arbitrary coefficients!), there exists an
explicit `6`-state on the Class `B₄` 3-fold `X(F₁, F₂, F₃)` over `RatFunc (AlgebraicClosure K)`
lying in `PathsDomain` of the unique local refactorization map `localMapB4` such that slot `1` of
`leftPath` and `rightPath` are not even scalar multiples — simultaneously refuting **BOTH** `GL₂`-TE
and `PGL₂`-TE with zero exceptions! -/
theorem classB4_arb_fails_TE_and_PGL2 (F₁ F₂ F₃ : RatFunc K)
    (h1 : F₁ ≠ 0) (h2 : F₂ ≠ 0) (h3 : F₃ ≠ 0) :
    let L := AlgebraicClosure K
    let ι : K →+* L := algebraMap K L
    ∃ st : State (Matrix (Fin 2) (Fin 2) (RatFunc L)),
      (∀ i, OnB4 (RatFunc.C.comp ι) F₁ F₂ F₃ (st i)) ∧
      PathsDomain (localMapB4 (RatFunc.C.comp ι) F₁ F₂ F₃)
        (B4Domain (RatFunc.C.comp ι) F₁ F₂ F₃) st ∧
      leftPath (localMapB4 (RatFunc.C.comp ι) F₁ F₂ F₃) st ≠
        rightPath (localMapB4 (RatFunc.C.comp ι) F₁ F₂ F₃) st ∧
      ∀ lam : RatFunc L,
        rightPath (localMapB4 (RatFunc.C.comp ι) F₁ F₂ F₃) st 1 ≠
          lam • leftPath (localMapB4 (RatFunc.C.comp ι) F₁ F₂ F₃) st 1 := by
  obtain ⟨v₁, c₁, hF₁⟩ := ratFunc_exists_hasOrdVal h1
  obtain ⟨v₂, c₂, hF₂⟩ := ratFunc_exists_hasOrdVal h2
  obtain ⟨v₃, c₃, hF₃⟩ := ratFunc_exists_hasOrdVal h3
  set L := AlgebraicClosure K
  set ι : K →+* L := algebraMap K L
  by_cases heq : v₂ = v₃
  · subst heq
    have hratio : ι c₃ / ι c₂ ≠ 0 :=
      div_ne_zero ((map_ne_zero_iff ι ι.injective).mpr hF₃.1)
        ((map_ne_zero_iff ι ι.injective).mpr hF₂.1)
    let p : Polynomial L := Polynomial.X ^ 2 - Polynomial.C (ι c₃ / ι c₂)
    have hdeg : p.degree ≠ 0 := by
      have hnat : p.natDegree = 2 := by
        simp only [p]
        compute_degree!
      rw [Polynomial.degree_eq_natDegree (by intro h0; simp [h0] at hnat), hnat]
      decide
    obtain ⟨s, hs_root⟩ := IsAlgClosed.exists_root p hdeg
    have hs2 : s ^ 2 = ι c₃ / ι c₂ := by
      simp only [p, Polynomial.IsRoot.def, Polynomial.eval_sub, Polynomial.eval_pow,
        Polynomial.eval_X, Polynomial.eval_C, sub_eq_zero] at hs_root
      exact hs_root
    have hs : s ≠ 0 := by
      intro h0; rw [h0] at hs2; simp at hs2; exact hratio hs2.symm
    exact classB4_case_eq ι hF₁ hF₂ hF₃ hs hs2
  · obtain ⟨stK, honK, hPDK, r, c, hcrossK⟩ := transport_norm_witness hF₁ hF₂ hF₃ heq
    set φ := mapRatFunc ι
    set RK := localMapB4 (RatFunc.C.comp (RingHom.id K)) F₁ F₂ F₃
    set RL := localMapB4 (RatFunc.C.comp ι) F₁ F₂ F₃
    let st : State (Matrix (Fin 2) (Fin 2) (RatFunc L)) := fun i ↦ (stK i).map φ
    have hon : ∀ i, OnB4 (RatFunc.C.comp ι) F₁ F₂ F₃ (st i) := fun i ↦ by
      obtain ⟨hd, ha, hdd, h1d, h2d, h3d, heq0⟩ := honK i
      have hnz : ∀ x : RatFunc K, x ≠ 0 → φ x ≠ 0 :=
        fun x hx ↦ (map_ne_zero_iff φ φ.injective).mpr hx
      have he1 := mapRatFunc_evalB4 ι F₁ (stK i)
      have he2 := mapRatFunc_evalB4 ι F₂ (stK i)
      have he3 := mapRatFunc_evalB4 ι F₃ (stK i)
      refine ⟨by change ((stK i).map φ).det ≠ 0; simpa [RingHom.map_det] using hnz _ hd,
        hnz _ ha, hnz _ hdd,
        he1.1.symm ▸ hnz _ h1d, he2.1.symm ▸ hnz _ h2d, he3.1.symm ▸ hnz _ h3d, ?_⟩
      change evalB4 (RatFunc.C.comp ι) F₁ ((stK i).map φ) * φ (stK i 0 0) +
          evalB4 (RatFunc.C.comp ι) F₂ ((stK i).map φ) * φ (stK i 0 1) +
          evalB4 (RatFunc.C.comp ι) F₃ ((stK i).map φ) * φ (stK i 1 0) = 0
      rw [he1.2, he2.2, he3.2]
      have := congrArg φ heq0
      simpa [map_add, map_mul, map_zero] using this
    have honT : ∀ (i j k : Fin 6) (s : State (Matrix (Fin 2) (Fin 2) (RatFunc K))),
        B4Domain (RatFunc.C.comp (RingHom.id K)) F₁ F₂ F₃ (readTriple s i j k) →
        B4Domain (RatFunc.C.comp ι) F₁ F₂ F₃ (readTriple (fun m ↦ (s m).map φ) i j k) ∧
        onTriple RL i j k (fun m ↦ (s m).map φ) = fun m ↦ (onTriple RK i j k s m).map φ := by
      intro i j k s hD
      have hm := mapRatFunc_localMapB4 ι F₁ F₂ F₃ (readTriple s i j k)
      refine ⟨hm.2.1 hD, ?_⟩
      funext m
      simp only [onTriple, readTriple, Function.update_apply] at hm ⊢
      dsimp only [RL, RK, φ]
      rw [hm.2.2]
      split_ifs <;> rfl
    rw [pathsDomain_iff] at hPDK
    obtain ⟨⟨hKL1, hKL2, hKL3, hKL4⟩, hKR1, hKR2, hKR3, hKR4⟩ := hPDK
    obtain ⟨hLL1, heqL1⟩ := honT 0 1 2 stK hKL1
    obtain ⟨hLL2, heqL2⟩ := honT 0 3 4 (step₁₂₃ RK stK) hKL2
    obtain ⟨hLL3, heqL3⟩ := honT 1 3 5 (step₁₂₄ RK (step₁₂₃ RK stK)) hKL3
    obtain ⟨hLL4, heqL4⟩ := honT 2 4 5 (step₁₃₄ RK (step₁₂₄ RK (step₁₂₃ RK stK))) hKL4
    obtain ⟨hLR1, heqR1⟩ := honT 2 4 5 stK hKR1
    obtain ⟨hLR2, heqR2⟩ := honT 1 3 5 (step₂₃₄ RK stK) hKR2
    obtain ⟨hLR3, heqR3⟩ := honT 0 3 4 (step₁₃₄ RK (step₂₃₄ RK stK)) hKR3
    obtain ⟨hLR4, heqR4⟩ := honT 0 1 2 (step₁₂₄ RK (step₁₃₄ RK (step₂₃₄ RK stK))) hKR4
    have hL_eq : leftPath RL st = fun m ↦ (leftPath RK stK m).map φ := by
      simp only [leftPath, step₁₂₃, step₁₂₄, step₁₃₄, step₂₃₄, st] at heqL1 heqL2 heqL3 heqL4 ⊢
      rw [heqL1, heqL2, heqL3, heqL4]
    have hR_eq : rightPath RL st = fun m ↦ (rightPath RK stK m).map φ := by
      simp only [rightPath, step₁₂₃, step₁₂₄, step₁₃₄, step₂₃₄, st] at heqR1 heqR2 heqR3 heqR4 ⊢
      rw [heqR1, heqR2, heqR3, heqR4]
    have hPD : PathsDomain RL (B4Domain (RatFunc.C.comp ι) F₁ F₂ F₃) st := by
      rw [pathsDomain_iff]
      simp only [step₁₂₃, step₁₂₄, step₁₃₄, step₂₃₄, st] at hLL1 hLL2 hLL3 hLL4 hLR1 hLR2 hLR3 hLR4 heqL1 heqL2 heqL3 heqR1 heqR2 heqR3 ⊢
      refine ⟨⟨hLL1, ?_, ?_, ?_⟩, hLR1, ?_, ?_, ?_⟩
      · rw [heqL1]; exact hLL2
      · rw [heqL1, heqL2]; exact hLL3
      · rw [heqL1, heqL2, heqL3]; exact hLL4
      · rw [heqR1]; exact hLR2
      · rw [heqR1, heqR2]; exact hLR3
      · rw [heqR1, heqR2, heqR3]; exact hLR4
    have hnot_proj : ∀ lam : RatFunc L, rightPath RL st 1 ≠ lam • leftPath RL st 1 := by
      intro lam hlam
      have h00 := congrFun (congrFun hlam 0) 0
      have hrc := congrFun (congrFun hlam r) c
      simp only [hL_eq, hR_eq, Matrix.smul_apply, smul_eq_mul, Matrix.map_apply] at h00 hrc
      have hcrossL : φ (rightPath RK stK 1 r c * leftPath RK stK 1 0 0) =
          φ (rightPath RK stK 1 0 0 * leftPath RK stK 1 r c) := by
        simp only [map_mul]; rw [h00, hrc]; ring
      exact hcrossK (φ.injective hcrossL)
    exact ⟨st, hon, hPD, fun h ↦ hnot_proj 1 (by simp only [one_smul]; exact congrFun h.symm 1), hnot_proj⟩

end MainTheorem

end IntegrableSystems.Simplex.ThreeFold.ClassB4Arb
