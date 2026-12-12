module

public import IntegrableSystems.Simplex.ThreeFold.RatFuncJet

/-!
# Arbitrary-Degree Class `B₁` Elimination (Equal-Valuation Master Theorem)

For **arbitrary** nonzero rational functions `F₀, F₁, F₂, F₃ ∈ K(ρ)ˣ` (of any degree), the
Class `B₁` hypersurface is
`F₀(ρ) d + F₁(ρ) c + F₂(ρ) c d + F₃(ρ) a d = 0`, where `ρ = b c / (a d)`.

This file establishes (`[K]`):
1. **Universal arbitrary-degree local map & exact uniqueness (`solveB1_spec`, `local_classB1_iff`):**
   Using the minor-based base factorization (`baseU, baseV, baseW`) from `RatFuncJet.lean`, the
   three Class `B₁` equations on `scaleTriple e₁ e₂ f (baseU M) (baseV M) (baseW M)` reduce to a
   `3 × 3` linear system in `(e₁⁻¹, e₂⁻¹, f⁻¹)` solved explicitly in closed form by Cramer's rule
   (`solveB1`). On `B1Domain`, `LocalEquation id q q'` holds for `q'` on `B₁` if and only if
   `q' = localMapB1 ι F₀ F₁ F₂ F₃ q`.
2. **Exact `scaleGL2` and common-factor symmetries (`scaleGL2_onB1_iff`, `scaleGL2_localMapB1`,
   `solveB1_mul_scalar`, `solveB1Domain_of_mul_scalar`):**
   `scaleGL2 l` transports `(F₀, F₁, F₂, F₃)` to `(F₀, C l * F₁, F₂, C l * F₃)`, and common
   nonzero scalar factors `g(ρ)` cancel identically.
3. **Complete Equal-Valuation Arbitrary-Degree Class `B₁` Elimination
   (`classB1_eqVal_arb_fails_TE_and_PGL2`):**
   For **every** field `K` of characteristic zero and **every** quadruple of nonzero rational
   functions `F₀, F₁, F₂, F₃ ∈ RatFunc K` sharing a common order `v ∈ ℤ` at `ρ = 0`
   (in particular **every** regular/polynomial quadruple with `F_r(0) ≠ 0`, covering **both** the
   `X_g` locus `c₁/c₀ - c₂/c₃ = 1` and its complement, and **both** `μ = 1` and `μ ≠ 1`), there
   exists an explicit rational curve `st` on Class `B₁` directly over `RatFunc K` (with **no
   algebraic closure needed**) on which **both** `GL₂`-TE and `PGL₂`-TE fail!
-/

@[expose] public section

namespace IntegrableSystems.Simplex.ThreeFold.ClassB1Arb

open Matrix Polynomial GroupTetrahedronMaps RefactorizationPrinciple TrackT.LaxEmbeddingBridge GaugeClass
open IntegrableSystems.Simplex.ThreeFold

universe u

/-! ## Section 1: Universal Arbitrary-Degree Class `B₁` Local Map and Symmetries -/

section LocalMap

variable {K E : Type u} [Field K] [Field E]

/-- The reverse `3 × 3` matrix product `emb23 w * emb13 v * emb12 u` of a triple `(u, v, w)`. -/
def revProd (q : Triple (Matrix (Fin 2) (Fin 2) E)) : Matrix (Fin 3) (Fin 3) E :=
  emb23 q.2.2 * emb13 q.2.1 * emb12 q.1

/-- The forward `3 × 3` matrix product `emb12 u * emb13 v * emb23 w` of a triple `(u, v, w)`. -/
def fwdProd (q : Triple (Matrix (Fin 2) (Fin 2) E)) : Matrix (Fin 3) (Fin 3) E :=
  emb12 q.1 * emb13 q.2.1 * emb23 q.2.2

/-- Evaluate `F : RatFunc K` at `crossRatio M` via `ι : K →+* E`. -/
noncomputable def evalB1 (ι : K →+* E) (F : RatFunc K) (M : Matrix (Fin 2) (Fin 2) E) : E :=
  RatFunc.eval ι (crossRatio M) F

/-- The arbitrary-degree Class `B₁` hypersurface condition on a `GL₂(E)` block `M`:
`F₀(ρ) d + F₁(ρ) c + F₂(ρ) c d + F₃(ρ) a d = 0`. -/
def OnB1 (ι : K →+* E) (F₀ F₁ F₂ F₃ : RatFunc K) (M : Matrix (Fin 2) (Fin 2) E) : Prop :=
  M.det ≠ 0 ∧ M 0 0 ≠ 0 ∧ M 1 1 ≠ 0 ∧
  F₀.denom.eval₂ ι (crossRatio M) ≠ 0 ∧
  F₁.denom.eval₂ ι (crossRatio M) ≠ 0 ∧
  F₂.denom.eval₂ ι (crossRatio M) ≠ 0 ∧
  F₃.denom.eval₂ ι (crossRatio M) ≠ 0 ∧
  evalB1 ι F₀ M * M 1 1 + evalB1 ι F₁ M * M 1 0 +
    evalB1 ι F₂ M * M 1 0 * M 1 1 + evalB1 ι F₃ M * M 0 0 * M 1 1 = 0

/-- Closed-form Cramer solver for the `3 × 3` Class `B₁` scaling system on `(baseU M, baseV M, baseW M)`. -/
noncomputable def solveB1 (ι : K →+* E) (F₀ F₁ F₂ F₃ : RatFunc K)
    (M : Matrix (Fin 3) (Fin 3) E) : Triple (Matrix (Fin 2) (Fin 2) E) :=
  let u₀ := baseU M
  let v₀ := baseV M
  let w₀ := baseW M
  let a11 := evalB1 ι F₀ u₀ * u₀ 1 1
  let a12 := evalB1 ι F₁ u₀ * u₀ 1 0
  let b1  := -(evalB1 ι F₂ u₀ * u₀ 1 0 + evalB1 ι F₃ u₀ * u₀ 0 0) * u₀ 1 1
  let a21 := evalB1 ι F₃ v₀
  let a23 := evalB1 ι F₁ v₀ * v₀ 1 0
  let b2  := -(evalB1 ι F₀ v₀ + evalB1 ι F₂ v₀ * v₀ 1 0)
  let a32 := evalB1 ι F₃ w₀ * w₀ 1 1
  let a33 := evalB1 ι F₂ w₀ * w₀ 1 0 * w₀ 1 1
  let b3  := -(evalB1 ι F₀ w₀ * w₀ 1 1 + evalB1 ι F₁ w₀ * w₀ 1 0)
  let t23 := b2 * a33 - a23 * b3
  let det := -(a11 * a23 * a32 + a12 * a21 * a33)
  let x1  := (-b1 * a23 * a32 - a12 * t23) / det
  let x2  := (a11 * t23 - b1 * a21 * a33) / det
  let x3  := (-a11 * b2 * a32 - a12 * a21 * b3 + b1 * a21 * a32) / det
  scaleTriple x1⁻¹ x2⁻¹ x3⁻¹ u₀ v₀ w₀

/-- The arbitrary-degree Class `B₁` local refactorization map. -/
noncomputable def localMapB1 (ι : K →+* E) (F₀ F₁ F₂ F₃ : RatFunc K)
    (q : Triple (Matrix (Fin 2) (Fin 2) E)) : Triple (Matrix (Fin 2) (Fin 2) E) :=
  solveB1 ι F₀ F₁ F₂ F₃ (revProd q)

/-- Exact regularity & nondegeneracy domain of `solveB1` on `M`. -/
def SolveB1Domain (ι : K →+* E) (F₀ F₁ F₂ F₃ : RatFunc K)
    (M : Matrix (Fin 3) (Fin 3) E) : Prop :=
  let u₀ := baseU M
  let v₀ := baseV M
  let w₀ := baseW M
  let a11 := evalB1 ι F₀ u₀ * u₀ 1 1
  let a12 := evalB1 ι F₁ u₀ * u₀ 1 0
  let b1  := -(evalB1 ι F₂ u₀ * u₀ 1 0 + evalB1 ι F₃ u₀ * u₀ 0 0) * u₀ 1 1
  let a21 := evalB1 ι F₃ v₀
  let a23 := evalB1 ι F₁ v₀ * v₀ 1 0
  let b2  := -(evalB1 ι F₀ v₀ + evalB1 ι F₂ v₀ * v₀ 1 0)
  let a32 := evalB1 ι F₃ w₀ * w₀ 1 1
  let a33 := evalB1 ι F₂ w₀ * w₀ 1 0 * w₀ 1 1
  let b3  := -(evalB1 ι F₀ w₀ * w₀ 1 1 + evalB1 ι F₁ w₀ * w₀ 1 0)
  let t23 := b2 * a33 - a23 * b3
  let det := -(a11 * a23 * a32 + a12 * a21 * a33)
  let x1n := -b1 * a23 * a32 - a12 * t23
  let x2n := a11 * t23 - b1 * a21 * a33
  let x3n := -a11 * b2 * a32 - a12 * a21 * b3 + b1 * a21 * a32
  M 0 0 ≠ 0 ∧ M 2 2 ≠ 0 ∧ baseE M ≠ 0 ∧ baseK M ≠ 0 ∧ M.det ≠ 0 ∧ baseΔ M ≠ 0 ∧
  F₀.denom.eval₂ ι (crossRatio u₀) ≠ 0 ∧ F₁.denom.eval₂ ι (crossRatio u₀) ≠ 0 ∧
  F₂.denom.eval₂ ι (crossRatio u₀) ≠ 0 ∧ F₃.denom.eval₂ ι (crossRatio u₀) ≠ 0 ∧
  F₀.denom.eval₂ ι (crossRatio v₀) ≠ 0 ∧ F₁.denom.eval₂ ι (crossRatio v₀) ≠ 0 ∧
  F₂.denom.eval₂ ι (crossRatio v₀) ≠ 0 ∧ F₃.denom.eval₂ ι (crossRatio v₀) ≠ 0 ∧
  F₀.denom.eval₂ ι (crossRatio w₀) ≠ 0 ∧ F₁.denom.eval₂ ι (crossRatio w₀) ≠ 0 ∧
  F₂.denom.eval₂ ι (crossRatio w₀) ≠ 0 ∧ F₃.denom.eval₂ ι (crossRatio w₀) ≠ 0 ∧
  det ≠ 0 ∧ x1n ≠ 0 ∧ x2n ≠ 0 ∧ x3n ≠ 0

/-- Domain of `localMapB1` on a triple `q`. -/
def B1Domain (ι : K →+* E) (F₀ F₁ F₂ F₃ : RatFunc K)
    (q : Triple (Matrix (Fin 2) (Fin 2) E)) : Prop :=
  SolveB1Domain ι F₀ F₁ F₂ F₃ (revProd q)

theorem solveB1_spec (ι : K →+* E) (F₀ F₁ F₂ F₃ : RatFunc K)
    {q : Triple (Matrix (Fin 2) (Fin 2) E)}
    (hD : B1Domain ι F₀ F₁ F₂ F₃ q) :
    let out := localMapB1 ι F₀ F₁ F₂ F₃ q
    LocalEquation id q out ∧
    OnB1 ι F₀ F₁ F₂ F₃ out.1 ∧
    OnB1 ι F₀ F₁ F₂ F₃ out.2.1 ∧
    OnB1 ι F₀ F₁ F₂ F₃ out.2.2 := by
  set M := revProd q
  obtain ⟨h00, h22, hE, hK, hdet, hΔ,
    hFu0, hFu1, hFu2, hFu3, hFv0, hFv1, hFv2, hFv3, hFw0, hFw1, hFw2, hFw3,
    hcram, hx1n, hx2n, hx3n⟩ := hD
  set u₀ := baseU M
  set v₀ := baseV M
  set w₀ := baseW M
  set a11 := evalB1 ι F₀ u₀ * u₀ 1 1
  set a12 := evalB1 ι F₁ u₀ * u₀ 1 0
  set b1  := -(evalB1 ι F₂ u₀ * u₀ 1 0 + evalB1 ι F₃ u₀ * u₀ 0 0) * u₀ 1 1
  set a21 := evalB1 ι F₃ v₀
  set a23 := evalB1 ι F₁ v₀ * v₀ 1 0
  set b2  := -(evalB1 ι F₀ v₀ + evalB1 ι F₂ v₀ * v₀ 1 0)
  set a32 := evalB1 ι F₃ w₀ * w₀ 1 1
  set a33 := evalB1 ι F₂ w₀ * w₀ 1 0 * w₀ 1 1
  set b3  := -(evalB1 ι F₀ w₀ * w₀ 1 1 + evalB1 ι F₁ w₀ * w₀ 1 0)
  set t23 := b2 * a33 - a23 * b3
  set det := -(a11 * a23 * a32 + a12 * a21 * a33)
  set x1  := (-b1 * a23 * a32 - a12 * t23) / det
  set x2  := (a11 * t23 - b1 * a21 * a33) / det
  set x3  := (-a11 * b2 * a32 - a12 * a21 * b3 + b1 * a21 * a32) / det
  have hx1 : x1 ≠ 0 := div_ne_zero hx1n hcram
  have hx2 : x2 ≠ 0 := div_ne_zero hx2n hcram
  have hx3 : x3 ≠ 0 := div_ne_zero hx3n hcram
  have he1 : x1⁻¹ ≠ 0 := inv_ne_zero hx1
  have he2 : x2⁻¹ ≠ 0 := inv_ne_zero hx2
  have hf  : x3⁻¹ ≠ 0 := inv_ne_zero hx3
  have hcr := crossRatio_scaleTriple he1 he2 hf u₀ v₀ w₀
  have hdt := det_scaleTriple x1⁻¹ x2⁻¹ x3⁻¹ u₀ v₀ w₀
  have hmul : fwdProd (scaleTriple x1⁻¹ x2⁻¹ x3⁻¹ u₀ v₀ w₀) = M := by
    change emb12 (scaleTriple x1⁻¹ x2⁻¹ x3⁻¹ u₀ v₀ w₀).1 *
      emb13 (scaleTriple x1⁻¹ x2⁻¹ x3⁻¹ u₀ v₀ w₀).2.1 *
      emb23 (scaleTriple x1⁻¹ x2⁻¹ x3⁻¹ u₀ v₀ w₀).2.2 = M
    rw [fwd_scaleTriple he1 he2 hf, base_mul_eq M hE hK]
  have hdet_ne : det ≠ 0 := hcram
  have hlin1 : a11 * x1 + a12 * x2 = b1 := by
    dsimp only [x1, x2]; field_simp [hdet_ne]; dsimp only [det, t23]; ring
  have hlin2 : a21 * x1 + a23 * x3 = b2 := by
    dsimp only [x1, x3]; field_simp [hdet_ne]; dsimp only [det, t23]; ring
  have hlin3 : a32 * x2 + a33 * x3 = b3 := by
    dsimp only [x2, x3]; field_simp [hdet_ne]; dsimp only [det, t23]; ring
  have hu11 : u₀ 1 1 ≠ 0 := by
    simp only [u₀, baseU, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one]
    exact div_ne_zero (mul_ne_zero hK hΔ) hE
  change LocalEquation id q (scaleTriple x1⁻¹ x2⁻¹ x3⁻¹ u₀ v₀ w₀) ∧
    OnB1 ι F₀ F₁ F₂ F₃ (scaleTriple x1⁻¹ x2⁻¹ x3⁻¹ u₀ v₀ w₀).1 ∧
    OnB1 ι F₀ F₁ F₂ F₃ (scaleTriple x1⁻¹ x2⁻¹ x3⁻¹ u₀ v₀ w₀).2.1 ∧
    OnB1 ι F₀ F₁ F₂ F₃ (scaleTriple x1⁻¹ x2⁻¹ x3⁻¹ u₀ v₀ w₀).2.2
  refine ⟨?_, ?_, ?_, ?_⟩
  · change fwdProd (scaleTriple x1⁻¹ x2⁻¹ x3⁻¹ u₀ v₀ w₀) = revProd q
    exact hmul
  · -- OnB1 on u'
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hdt.1, det_baseU M hE]; exact mul_ne_zero (mul_ne_zero he1 he2) hK
    · change (u₀ * dg x1⁻¹ x2⁻¹) 0 0 ≠ 0
      simp only [dg, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val',
        Matrix.cons_val_zero, Matrix.cons_val_one, mul_zero, add_zero]
      exact mul_ne_zero (by simpa [u₀, baseU] using h00) he1
    · change (u₀ * dg x1⁻¹ x2⁻¹) 1 1 ≠ 0
      simp only [dg, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val',
        Matrix.cons_val_zero, Matrix.cons_val_one, mul_zero, zero_add]
      exact mul_ne_zero hu11 he2
    · simpa only [hcr.1] using hFu0
    · simpa only [hcr.1] using hFu1
    · simpa only [hcr.1] using hFu2
    · simpa only [hcr.1] using hFu3
    · change evalB1 ι F₀ (scaleTriple x1⁻¹ x2⁻¹ x3⁻¹ u₀ v₀ w₀).1 * (u₀ * dg x1⁻¹ x2⁻¹) 1 1 +
          evalB1 ι F₁ (scaleTriple x1⁻¹ x2⁻¹ x3⁻¹ u₀ v₀ w₀).1 * (u₀ * dg x1⁻¹ x2⁻¹) 1 0 +
          evalB1 ι F₂ (scaleTriple x1⁻¹ x2⁻¹ x3⁻¹ u₀ v₀ w₀).1 * (u₀ * dg x1⁻¹ x2⁻¹) 1 0 *
            (u₀ * dg x1⁻¹ x2⁻¹) 1 1 +
          evalB1 ι F₃ (scaleTriple x1⁻¹ x2⁻¹ x3⁻¹ u₀ v₀ w₀).1 * (u₀ * dg x1⁻¹ x2⁻¹) 0 0 *
            (u₀ * dg x1⁻¹ x2⁻¹) 1 1 = 0
      simp only [evalB1, hcr.1, dg, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
        Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, mul_zero, add_zero, zero_add]
      dsimp only [a11, a12, b1, evalB1] at hlin1
      field_simp [hx1, hx2]
      linear_combination hlin1
  · -- OnB1 on v'
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hdt.2.1, det_baseV M hE]
      exact mul_ne_zero (mul_ne_zero (inv_ne_zero he1) hf) (div_ne_zero hdet hE)
    · change (dg x1⁻¹⁻¹ 1 * v₀ * dg 1 x3⁻¹) 0 0 ≠ 0
      simp [dg, v₀, baseV, Matrix.mul_apply, Fin.sum_univ_two, hx1]
    · change (dg x1⁻¹⁻¹ 1 * v₀ * dg 1 x3⁻¹) 1 1 ≠ 0
      simp [dg, v₀, baseV, Matrix.mul_apply, Fin.sum_univ_two, hf]
    · simpa only [hcr.2.1] using hFv0
    · simpa only [hcr.2.1] using hFv1
    · simpa only [hcr.2.1] using hFv2
    · simpa only [hcr.2.1] using hFv3
    · change evalB1 ι F₀ (scaleTriple x1⁻¹ x2⁻¹ x3⁻¹ u₀ v₀ w₀).2.1 *
            (dg x1⁻¹⁻¹ 1 * v₀ * dg 1 x3⁻¹) 1 1 +
          evalB1 ι F₁ (scaleTriple x1⁻¹ x2⁻¹ x3⁻¹ u₀ v₀ w₀).2.1 *
            (dg x1⁻¹⁻¹ 1 * v₀ * dg 1 x3⁻¹) 1 0 +
          evalB1 ι F₂ (scaleTriple x1⁻¹ x2⁻¹ x3⁻¹ u₀ v₀ w₀).2.1 *
            (dg x1⁻¹⁻¹ 1 * v₀ * dg 1 x3⁻¹) 1 0 * (dg x1⁻¹⁻¹ 1 * v₀ * dg 1 x3⁻¹) 1 1 +
          evalB1 ι F₃ (scaleTriple x1⁻¹ x2⁻¹ x3⁻¹ u₀ v₀ w₀).2.1 *
            (dg x1⁻¹⁻¹ 1 * v₀ * dg 1 x3⁻¹) 0 0 * (dg x1⁻¹⁻¹ 1 * v₀ * dg 1 x3⁻¹) 1 1 = 0
      simp only [evalB1, hcr.2.1, dg, inv_inv, Matrix.mul_apply, Fin.sum_univ_two,
        Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
        mul_zero, zero_mul, add_zero, zero_add, one_mul, mul_one]
      have hv00 : v₀ 0 0 = 1 := by simp [v₀, baseV]
      have hv11 : v₀ 1 1 = 1 := by simp [v₀, baseV]
      rw [hv00, hv11]
      dsimp only [a21, a23, b2, evalB1] at hlin2
      field_simp [hx3]
      linear_combination hlin2
  · -- OnB1 on w'
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hdt.2.2, det_baseW M hK]
      exact mul_ne_zero (mul_ne_zero (inv_ne_zero he2) (inv_ne_zero hf)) (div_ne_zero hE hK)
    · change (dg x2⁻¹⁻¹ x3⁻¹⁻¹ * w₀) 0 0 ≠ 0
      simp [dg, w₀, baseW, Matrix.mul_apply, Fin.sum_univ_two, hx2]
    · change (dg x2⁻¹⁻¹ x3⁻¹⁻¹ * w₀) 1 1 ≠ 0
      have hw11 : w₀ 1 1 = M 2 2 := by simp [w₀, baseW]
      simp only [dg, inv_inv, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
        Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, zero_mul, zero_add, hw11]
      exact mul_ne_zero hx3 h22
    · simpa only [hcr.2.2] using hFw0
    · simpa only [hcr.2.2] using hFw1
    · simpa only [hcr.2.2] using hFw2
    · simpa only [hcr.2.2] using hFw3
    · change evalB1 ι F₀ (scaleTriple x1⁻¹ x2⁻¹ x3⁻¹ u₀ v₀ w₀).2.2 *
            (dg x2⁻¹⁻¹ x3⁻¹⁻¹ * w₀) 1 1 +
          evalB1 ι F₁ (scaleTriple x1⁻¹ x2⁻¹ x3⁻¹ u₀ v₀ w₀).2.2 *
            (dg x2⁻¹⁻¹ x3⁻¹⁻¹ * w₀) 1 0 +
          evalB1 ι F₂ (scaleTriple x1⁻¹ x2⁻¹ x3⁻¹ u₀ v₀ w₀).2.2 *
            (dg x2⁻¹⁻¹ x3⁻¹⁻¹ * w₀) 1 0 * (dg x2⁻¹⁻¹ x3⁻¹⁻¹ * w₀) 1 1 +
          evalB1 ι F₃ (scaleTriple x1⁻¹ x2⁻¹ x3⁻¹ u₀ v₀ w₀).2.2 *
            (dg x2⁻¹⁻¹ x3⁻¹⁻¹ * w₀) 0 0 * (dg x2⁻¹⁻¹ x3⁻¹⁻¹ * w₀) 1 1 = 0
      simp only [evalB1, hcr.2.2, dg, inv_inv, Matrix.mul_apply, Fin.sum_univ_two,
        Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
        zero_mul, add_zero, zero_add]
      have hw00 : w₀ 0 0 = 1 := by simp [w₀, baseW]
      rw [hw00]
      dsimp only [a32, a33, b3, evalB1] at hlin3
      linear_combination x3 * hlin3

/-- **Exact Uniqueness of the Arbitrary-Degree Class `B₁` Local Map (`[K]`):**
On `B1Domain`, a triple `q'` on Class `B₁` solves `LocalEquation id q q'` if and only if
`q' = localMapB1 ι F₀ F₁ F₂ F₃ q`. -/
theorem local_classB1_iff (ι : K →+* E) (F₀ F₁ F₂ F₃ : RatFunc K)
    {q q' : Triple (Matrix (Fin 2) (Fin 2) E)}
    (hD : B1Domain ι F₀ F₁ F₂ F₃ q)
    (hu' : OnB1 ι F₀ F₁ F₂ F₃ q'.1)
    (hv' : OnB1 ι F₀ F₁ F₂ F₃ q'.2.1)
    (hw' : OnB1 ι F₀ F₁ F₂ F₃ q'.2.2) :
    LocalEquation id q q' ↔ q' = localMapB1 ι F₀ F₁ F₂ F₃ q := by
  constructor
  · intro hloc
    set M := revProd q
    have hD0 := hD
    obtain ⟨h00, h22, hE, hK, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hcram, _, _, _⟩ := hD0
    have hfwd : emb12 q'.1 * emb13 q'.2.1 * emb23 q'.2.2 = M := hloc
    obtain ⟨e₁, e₂, f, he₁, he₂, hf, hq'⟩ :=
      eq_scaleTriple_of_fwd_eq h00 h22 hE hK hfwd
    set u₀ := baseU M
    set v₀ := baseV M
    set w₀ := baseW M
    have hq1 : q'.1 = u₀ * dg e₁ e₂ := congrArg Prod.fst hq'
    have hq2 : q'.2.1 = dg e₁⁻¹ 1 * v₀ * dg 1 f := congrArg (fun p ↦ p.2.1) hq'
    have hq3 : q'.2.2 = dg e₂⁻¹ f⁻¹ * w₀ := congrArg (fun p ↦ p.2.2) hq'
    have hcr := crossRatio_scaleTriple he₁ he₂ hf u₀ v₀ w₀
    set a11 := evalB1 ι F₀ u₀ * u₀ 1 1
    set a12 := evalB1 ι F₁ u₀ * u₀ 1 0
    set b1  := -(evalB1 ι F₂ u₀ * u₀ 1 0 + evalB1 ι F₃ u₀ * u₀ 0 0) * u₀ 1 1
    set a21 := evalB1 ι F₃ v₀
    set a23 := evalB1 ι F₁ v₀ * v₀ 1 0
    set b2  := -(evalB1 ι F₀ v₀ + evalB1 ι F₂ v₀ * v₀ 1 0)
    set a32 := evalB1 ι F₃ w₀ * w₀ 1 1
    set a33 := evalB1 ι F₂ w₀ * w₀ 1 0 * w₀ 1 1
    set b3  := -(evalB1 ι F₀ w₀ * w₀ 1 1 + evalB1 ι F₁ w₀ * w₀ 1 0)
    set t23 := b2 * a33 - a23 * b3
    set det := -(a11 * a23 * a32 + a12 * a21 * a33)
    have hdet_ne : det ≠ 0 := hcram
    have h1 : a11 * e₁⁻¹ + a12 * e₂⁻¹ = b1 := by
      have h := hu'.2.2.2.2.2.2.2
      rw [hq1] at h
      have hcr1 : crossRatio (u₀ * dg e₁ e₂) = crossRatio u₀ := hcr.1
      simp only [evalB1, hcr1] at h
      simp only [dg, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
        Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, mul_zero, add_zero,
        zero_add] at h
      dsimp only [a11, a12, b1, evalB1]
      field_simp [he₁, he₂]
      linear_combination h
    have h2 : a21 * e₁⁻¹ + a23 * f⁻¹ = b2 := by
      have h := hv'.2.2.2.2.2.2.2
      rw [hq2] at h
      have hcr2 : crossRatio (dg e₁⁻¹ 1 * v₀ * dg 1 f) = crossRatio v₀ := hcr.2.1
      simp only [evalB1, hcr2] at h
      simp only [dg, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
        Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, mul_zero, zero_mul,
        add_zero, zero_add, one_mul, mul_one] at h
      have hv00 : v₀ 0 0 = 1 := by simp [v₀, baseV]
      have hv11 : v₀ 1 1 = 1 := by simp [v₀, baseV]
      rw [hv00, hv11] at h
      dsimp only [a21, a23, b2, evalB1]
      field_simp [he₁, hf] at h ⊢
      linear_combination h
    have h3 : a32 * e₂⁻¹ + a33 * f⁻¹ = b3 := by
      have h := hw'.2.2.2.2.2.2.2
      rw [hq3] at h
      have hcr3 : crossRatio (dg e₂⁻¹ f⁻¹ * w₀) = crossRatio w₀ := hcr.2.2
      simp only [evalB1, hcr3] at h
      simp only [dg, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
        Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, zero_mul, add_zero,
        zero_add] at h
      have hw00 : w₀ 0 0 = 1 := by simp [w₀, baseW]
      rw [hw00] at h
      dsimp only [a32, a33, b3, evalB1]
      field_simp [he₂, hf] at h ⊢
      linear_combination h
    have hx1_eq : e₁⁻¹ = (-b1 * a23 * a32 - a12 * t23) / det := by
      rw [eq_div_iff hdet_ne]
      dsimp only [det, t23]
      linear_combination -(a23 * a32) * h1 - (a12 * a33) * h2 + (a12 * a23) * h3
    have hx2_eq : e₂⁻¹ = (a11 * t23 - b1 * a21 * a33) / det := by
      rw [eq_div_iff hdet_ne]
      dsimp only [det, t23]
      linear_combination -(a21 * a33) * h1 + (a11 * a33) * h2 - (a11 * a23) * h3
    have hx3_eq : f⁻¹ = (-a11 * b2 * a32 - a12 * a21 * b3 + b1 * a21 * a32) / det := by
      rw [eq_div_iff hdet_ne]
      dsimp only [det]
      linear_combination (a21 * a32) * h1 - (a11 * a32) * h2 - (a12 * a21) * h3
    have he1_eq : e₁ = ((-b1 * a23 * a32 - a12 * t23) / det)⁻¹ := by
      rw [← hx1_eq, inv_inv]
    have he2_eq : e₂ = ((a11 * t23 - b1 * a21 * a33) / det)⁻¹ := by
      rw [← hx2_eq, inv_inv]
    have hf_eq : f = ((-a11 * b2 * a32 - a12 * a21 * b3 + b1 * a21 * a32) / det)⁻¹ := by
      rw [← hx3_eq, inv_inv]
    have hq'_eta : q' = (q'.1, q'.2.1, q'.2.2) := rfl
    rw [hq'_eta, hq', he1_eq, he2_eq, hf_eq]
    rfl
  · intro hq'
    rw [hq']
    exact (solveB1_spec ι F₀ F₁ F₂ F₃ hD).1

/-- Exact `scaleGL2 (ι l)` symmetry of Class `B₁`: scaling `a ↦ l a, d ↦ l⁻¹ d` transports
`(F₀, F₁, F₂, F₃)` to `(F₀, C l * F₁, F₂, C l * F₃)`. -/
theorem scaleGL2_onB1_iff (ι : K →+* E) (F₀ F₁ F₂ F₃ : RatFunc K)
    {l : K} (hl : l ≠ 0) (M : Matrix (Fin 2) (Fin 2) E) :
    OnB1 ι F₀ F₁ F₂ F₃ (scaleGL2 (ι l) M) ↔
    OnB1 ι F₀ (RatFunc.C l * F₁) F₂ (RatFunc.C l * F₃) M := by
  have hil : ι l ≠ 0 := (map_ne_zero_iff ι ι.injective).mpr hl
  have hcr : crossRatio (scaleGL2 (ι l) M) = crossRatio M := by
    simp only [crossRatio, scaleGL2, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one]
    field_simp [hil]
  have hdet : (scaleGL2 (ι l) M).det = M.det := by
    simp only [scaleGL2, Matrix.det_fin_two, Matrix.of_apply, Matrix.cons_val',
      Matrix.cons_val_zero, Matrix.cons_val_one]
    field_simp [hil]
  have hden_iff : ∀ (F : RatFunc K),
      F.denom.eval₂ ι (crossRatio M) ≠ 0 ↔ (RatFunc.C l * F).denom.eval₂ ι (crossRatio M) ≠ 0 := by
    intro F
    constructor
    · intro h h0
      have hdvd : (RatFunc.C l * F).denom ∣ F.denom := by
        simpa [RatFunc.denom_C] using RatFunc.denom_mul_dvd (RatFunc.C l) F
      exact h (Polynomial.eval₂_eq_zero_of_dvd_of_eval₂_eq_zero ι (crossRatio M) hdvd h0)
    · intro h h0
      have hdvd : F.denom ∣ (RatFunc.C l * F).denom := by
        have h' := RatFunc.denom_mul_dvd (RatFunc.C l⁻¹) (RatFunc.C l * F)
        have heq : RatFunc.C l⁻¹ * (RatFunc.C l * F) = F := by
          rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ hl, map_one, one_mul]
        rw [heq, RatFunc.denom_C, one_mul] at h'
        exact h'
      exact h (Polynomial.eval₂_eq_zero_of_dvd_of_eval₂_eq_zero ι (crossRatio M) hdvd h0)
  constructor
  · intro ⟨hd, ha, hdd, h0d, h1d, h2d, h3d, heq⟩
    rw [hcr] at h0d h1d h2d h3d
    have h00 : M 0 0 ≠ 0 := by simp [scaleGL2] at ha; exact ha.2
    have h11 : M 1 1 ≠ 0 := by simp [scaleGL2] at hdd; exact hdd.1
    refine ⟨hdet ▸ hd, h00, h11, h0d, (hden_iff F₁).mp h1d, h2d, (hden_iff F₃).mp h3d, ?_⟩
    simp only [evalB1, hcr] at heq ⊢
    simp only [scaleGL2, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one] at heq
    rw [RatFunc.eval_mul (f := ι) (a := crossRatio M) (by simp) h1d, RatFunc.eval_C,
      RatFunc.eval_mul (f := ι) (a := crossRatio M) (by simp) h3d, RatFunc.eval_C]
    have h1 : RatFunc.eval ι (crossRatio M) F₀ * M 1 1 +
        ι l * RatFunc.eval ι (crossRatio M) F₁ * M 1 0 +
        RatFunc.eval ι (crossRatio M) F₂ * M 1 0 * M 1 1 +
        ι l * RatFunc.eval ι (crossRatio M) F₃ * M 0 0 * M 1 1 =
        ι l * (RatFunc.eval ι (crossRatio M) F₀ * (M 1 1 / ι l) +
          RatFunc.eval ι (crossRatio M) F₁ * M 1 0 +
          RatFunc.eval ι (crossRatio M) F₂ * M 1 0 * (M 1 1 / ι l) +
          RatFunc.eval ι (crossRatio M) F₃ * (ι l * M 0 0) * (M 1 1 / ι l)) := by
      field_simp [hil]
    rw [h1, heq, mul_zero]
  · intro ⟨hd, ha, hdd, h0d, h1d, h2d, h3d, heq⟩
    have h1d' : F₁.denom.eval₂ ι (crossRatio M) ≠ 0 := (hden_iff F₁).mpr h1d
    have h3d' : F₃.denom.eval₂ ι (crossRatio M) ≠ 0 := (hden_iff F₃).mpr h3d
    refine ⟨hdet.symm ▸ hd, ?_, ?_, hcr.symm ▸ h0d, hcr.symm ▸ h1d', hcr.symm ▸ h2d,
      hcr.symm ▸ h3d', ?_⟩
    · simp [scaleGL2, hil, ha]
    · simp [scaleGL2, hil, hdd]
    · simp only [evalB1, hcr] at heq ⊢
      simp only [scaleGL2, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
        Matrix.cons_val_one]
      rw [RatFunc.eval_mul (f := ι) (a := crossRatio M) (by simp) h1d', RatFunc.eval_C,
        RatFunc.eval_mul (f := ι) (a := crossRatio M) (by simp) h3d', RatFunc.eval_C] at heq
      have h1 : RatFunc.eval ι (crossRatio M) F₀ * (M 1 1 / ι l) +
          RatFunc.eval ι (crossRatio M) F₁ * M 1 0 +
          RatFunc.eval ι (crossRatio M) F₂ * M 1 0 * (M 1 1 / ι l) +
          RatFunc.eval ι (crossRatio M) F₃ * (ι l * M 0 0) * (M 1 1 / ι l) =
          (ι l)⁻¹ * (RatFunc.eval ι (crossRatio M) F₀ * M 1 1 +
            ι l * RatFunc.eval ι (crossRatio M) F₁ * M 1 0 +
            RatFunc.eval ι (crossRatio M) F₂ * M 1 0 * M 1 1 +
            ι l * RatFunc.eval ι (crossRatio M) F₃ * M 0 0 * M 1 1) := by
        field_simp [hil]
      rw [h1, heq, mul_zero]

/-- Multiplying all four `F_r` by a common nonzero rational function `g` leaves `solveB1` unchanged. -/
theorem solveB1_mul_scalar (ι : K →+* E) {F₀ F₁ F₂ F₃ g : RatFunc K}
    (M : Matrix (Fin 3) (Fin 3) E)
    (hg_u : g.denom.eval₂ ι (crossRatio (baseU M)) ≠ 0 ∧ evalB1 ι g (baseU M) ≠ 0)
    (hg_v : g.denom.eval₂ ι (crossRatio (baseV M)) ≠ 0 ∧ evalB1 ι g (baseV M) ≠ 0)
    (hg_w : g.denom.eval₂ ι (crossRatio (baseW M)) ≠ 0 ∧ evalB1 ι g (baseW M) ≠ 0)
    (hFu0 : F₀.denom.eval₂ ι (crossRatio (baseU M)) ≠ 0)
    (hFu1 : F₁.denom.eval₂ ι (crossRatio (baseU M)) ≠ 0)
    (hFu2 : F₂.denom.eval₂ ι (crossRatio (baseU M)) ≠ 0)
    (hFu3 : F₃.denom.eval₂ ι (crossRatio (baseU M)) ≠ 0)
    (hFv0 : F₀.denom.eval₂ ι (crossRatio (baseV M)) ≠ 0)
    (hFv1 : F₁.denom.eval₂ ι (crossRatio (baseV M)) ≠ 0)
    (hFv2 : F₂.denom.eval₂ ι (crossRatio (baseV M)) ≠ 0)
    (hFv3 : F₃.denom.eval₂ ι (crossRatio (baseV M)) ≠ 0)
    (hFw0 : F₀.denom.eval₂ ι (crossRatio (baseW M)) ≠ 0)
    (hFw1 : F₁.denom.eval₂ ι (crossRatio (baseW M)) ≠ 0)
    (hFw2 : F₂.denom.eval₂ ι (crossRatio (baseW M)) ≠ 0)
    (hFw3 : F₃.denom.eval₂ ι (crossRatio (baseW M)) ≠ 0) :
    solveB1 ι (g * F₀) (g * F₁) (g * F₂) (g * F₃) M = solveB1 ι F₀ F₁ F₂ F₃ M := by
  have hev : ∀ (X : Matrix (Fin 2) (Fin 2) E) (F : RatFunc K),
      g.denom.eval₂ ι (crossRatio X) ≠ 0 → F.denom.eval₂ ι (crossRatio X) ≠ 0 →
      evalB1 ι (g * F) X = evalB1 ι g X * evalB1 ι F X := fun X F hg hF ↦ by
    simp only [evalB1]
    exact RatFunc.eval_mul (f := ι) (a := crossRatio X) hg hF
  set u₀ := baseU M
  set v₀ := baseV M
  set w₀ := baseW M
  set gu := evalB1 ι g u₀
  set gv := evalB1 ι g v₀
  set gw := evalB1 ι g w₀
  have hgu : gu ≠ 0 := hg_u.2
  have hgv : gv ≠ 0 := hg_v.2
  have hgw : gw ≠ 0 := hg_w.2
  have hguvw : gu * gv * gw ≠ 0 := mul_ne_zero (mul_ne_zero hgu hgv) hgw
  dsimp only [solveB1]
  rw [hev u₀ F₀ hg_u.1 hFu0, hev u₀ F₁ hg_u.1 hFu1, hev u₀ F₂ hg_u.1 hFu2, hev u₀ F₃ hg_u.1 hFu3,
    hev v₀ F₀ hg_v.1 hFv0, hev v₀ F₁ hg_v.1 hFv1, hev v₀ F₂ hg_v.1 hFv2, hev v₀ F₃ hg_v.1 hFv3,
    hev w₀ F₀ hg_w.1 hFw0, hev w₀ F₁ hg_w.1 hFw1, hev w₀ F₂ hg_w.1 hFw2, hev w₀ F₃ hg_w.1 hFw3]
  set a11 := evalB1 ι F₀ u₀ * u₀ 1 1
  set a12 := evalB1 ι F₁ u₀ * u₀ 1 0
  set b1  := -(evalB1 ι F₂ u₀ * u₀ 1 0 + evalB1 ι F₃ u₀ * u₀ 0 0) * u₀ 1 1
  set a21 := evalB1 ι F₃ v₀
  set a23 := evalB1 ι F₁ v₀ * v₀ 1 0
  set b2  := -(evalB1 ι F₀ v₀ + evalB1 ι F₂ v₀ * v₀ 1 0)
  set a32 := evalB1 ι F₃ w₀ * w₀ 1 1
  set a33 := evalB1 ι F₂ w₀ * w₀ 1 0 * w₀ 1 1
  set b3  := -(evalB1 ι F₀ w₀ * w₀ 1 1 + evalB1 ι F₁ w₀ * w₀ 1 0)
  set t23 := b2 * a33 - a23 * b3
  set det := -(a11 * a23 * a32 + a12 * a21 * a33)
  have hdet_eq : -((gu * evalB1 ι F₀ u₀ * u₀ 1 1) * (gv * evalB1 ι F₁ v₀ * v₀ 1 0) *
        (gw * evalB1 ι F₃ w₀ * w₀ 1 1) +
      (gu * evalB1 ι F₁ u₀ * u₀ 1 0) * (gv * evalB1 ι F₃ v₀) *
        (gw * evalB1 ι F₂ w₀ * w₀ 1 0 * w₀ 1 1)) = (gu * gv * gw) * det := by
    dsimp only [det, a11, a12, a21, a23, a32, a33]; ring
  have hx1_eq : (-(-(gu * evalB1 ι F₂ u₀ * u₀ 1 0 + gu * evalB1 ι F₃ u₀ * u₀ 0 0) * u₀ 1 1) *
        (gv * evalB1 ι F₁ v₀ * v₀ 1 0) * (gw * evalB1 ι F₃ w₀ * w₀ 1 1) -
      (gu * evalB1 ι F₁ u₀ * u₀ 1 0) *
        (-(gv * evalB1 ι F₀ v₀ + gv * evalB1 ι F₂ v₀ * v₀ 1 0) *
          (gw * evalB1 ι F₂ w₀ * w₀ 1 0 * w₀ 1 1) -
        (gv * evalB1 ι F₁ v₀ * v₀ 1 0) *
          -(gw * evalB1 ι F₀ w₀ * w₀ 1 1 + gw * evalB1 ι F₁ w₀ * w₀ 1 0))) =
      (gu * gv * gw) * (-b1 * a23 * a32 - a12 * t23) := by
    dsimp only [t23, a12, b1, a23, b2, a32, a33, b3]; ring
  have hx2_eq : ((gu * evalB1 ι F₀ u₀ * u₀ 1 1) *
        (-(gv * evalB1 ι F₀ v₀ + gv * evalB1 ι F₂ v₀ * v₀ 1 0) *
          (gw * evalB1 ι F₂ w₀ * w₀ 1 0 * w₀ 1 1) -
        (gv * evalB1 ι F₁ v₀ * v₀ 1 0) *
          -(gw * evalB1 ι F₀ w₀ * w₀ 1 1 + gw * evalB1 ι F₁ w₀ * w₀ 1 0)) -
      (-(gu * evalB1 ι F₂ u₀ * u₀ 1 0 + gu * evalB1 ι F₃ u₀ * u₀ 0 0) * u₀ 1 1) *
        (gv * evalB1 ι F₃ v₀) * (gw * evalB1 ι F₂ w₀ * w₀ 1 0 * w₀ 1 1)) =
      (gu * gv * gw) * (a11 * t23 - b1 * a21 * a33) := by
    dsimp only [t23, a11, b1, a21, a23, b2, a33, b3]; ring
  have hx3_eq : (-(gu * evalB1 ι F₀ u₀ * u₀ 1 1) *
        -(gv * evalB1 ι F₀ v₀ + gv * evalB1 ι F₂ v₀ * v₀ 1 0) * (gw * evalB1 ι F₃ w₀ * w₀ 1 1) -
      (gu * evalB1 ι F₁ u₀ * u₀ 1 0) * (gv * evalB1 ι F₃ v₀) *
        -(gw * evalB1 ι F₀ w₀ * w₀ 1 1 + gw * evalB1 ι F₁ w₀ * w₀ 1 0) +
      (-(gu * evalB1 ι F₂ u₀ * u₀ 1 0 + gu * evalB1 ι F₃ u₀ * u₀ 0 0) * u₀ 1 1) *
        (gv * evalB1 ι F₃ v₀) * (gw * evalB1 ι F₃ w₀ * w₀ 1 1)) =
      (gu * gv * gw) * (-a11 * b2 * a32 - a12 * a21 * b3 + b1 * a21 * a32) := by
    dsimp only [a11, a12, b1, a21, b2, a32, b3]; ring
  rw [hdet_eq, hx1_eq, hx2_eq, hx3_eq,
    mul_div_mul_left _ _ hguvw, mul_div_mul_left _ _ hguvw, mul_div_mul_left _ _ hguvw]

/-- `SolveB1Domain` descends from `(g*F₀, g*F₁, g*F₂, g*F₃)` to `(F₀, F₁, F₂, F₃)`. -/
theorem solveB1Domain_of_mul_scalar (ι : K →+* E) {F₀ F₁ F₂ F₃ g : RatFunc K}
    {M : Matrix (Fin 3) (Fin 3) E}
    (hD : SolveB1Domain ι (g * F₀) (g * F₁) (g * F₂) (g * F₃) M)
    (hg_u : g.denom.eval₂ ι (crossRatio (baseU M)) ≠ 0 ∧ evalB1 ι g (baseU M) ≠ 0)
    (hg_v : g.denom.eval₂ ι (crossRatio (baseV M)) ≠ 0 ∧ evalB1 ι g (baseV M) ≠ 0)
    (hg_w : g.denom.eval₂ ι (crossRatio (baseW M)) ≠ 0 ∧ evalB1 ι g (baseW M) ≠ 0)
    (hFu0 : F₀.denom.eval₂ ι (crossRatio (baseU M)) ≠ 0)
    (hFu1 : F₁.denom.eval₂ ι (crossRatio (baseU M)) ≠ 0)
    (hFu2 : F₂.denom.eval₂ ι (crossRatio (baseU M)) ≠ 0)
    (hFu3 : F₃.denom.eval₂ ι (crossRatio (baseU M)) ≠ 0)
    (hFv0 : F₀.denom.eval₂ ι (crossRatio (baseV M)) ≠ 0)
    (hFv1 : F₁.denom.eval₂ ι (crossRatio (baseV M)) ≠ 0)
    (hFv2 : F₂.denom.eval₂ ι (crossRatio (baseV M)) ≠ 0)
    (hFv3 : F₃.denom.eval₂ ι (crossRatio (baseV M)) ≠ 0)
    (hFw0 : F₀.denom.eval₂ ι (crossRatio (baseW M)) ≠ 0)
    (hFw1 : F₁.denom.eval₂ ι (crossRatio (baseW M)) ≠ 0)
    (hFw2 : F₂.denom.eval₂ ι (crossRatio (baseW M)) ≠ 0)
    (hFw3 : F₃.denom.eval₂ ι (crossRatio (baseW M)) ≠ 0) :
    SolveB1Domain ι F₀ F₁ F₂ F₃ M := by
  obtain ⟨h00, h22, hE, hK, hdet, hΔ, _, _, _, _, _, _, _, _, _, _, _, _,
    hcram, hx1n, hx2n, hx3n⟩ := hD
  have hev : ∀ (X : Matrix (Fin 2) (Fin 2) E) (F : RatFunc K),
      g.denom.eval₂ ι (crossRatio X) ≠ 0 → F.denom.eval₂ ι (crossRatio X) ≠ 0 →
      evalB1 ι (g * F) X = evalB1 ι g X * evalB1 ι F X := fun X F hg hF ↦ by
    simp only [evalB1]
    exact RatFunc.eval_mul (f := ι) (a := crossRatio X) hg hF
  set u₀ := baseU M
  set v₀ := baseV M
  set w₀ := baseW M
  set gu := evalB1 ι g u₀
  set gv := evalB1 ι g v₀
  set gw := evalB1 ι g w₀
  simp only [hev u₀ F₀ hg_u.1 hFu0, hev u₀ F₁ hg_u.1 hFu1, hev u₀ F₂ hg_u.1 hFu2,
    hev u₀ F₃ hg_u.1 hFu3, hev v₀ F₀ hg_v.1 hFv0, hev v₀ F₁ hg_v.1 hFv1, hev v₀ F₂ hg_v.1 hFv2,
    hev v₀ F₃ hg_v.1 hFv3, hev w₀ F₀ hg_w.1 hFw0, hev w₀ F₁ hg_w.1 hFw1, hev w₀ F₂ hg_w.1 hFw2,
    hev w₀ F₃ hg_w.1 hFw3] at hcram hx1n hx2n hx3n
  refine ⟨h00, h22, hE, hK, hdet, hΔ, hFu0, hFu1, hFu2, hFu3, hFv0, hFv1, hFv2, hFv3,
    hFw0, hFw1, hFw2, hFw3, ?_, ?_, ?_, ?_⟩
  · intro h0; apply hcram; linear_combination (gu * gv * gw) * h0
  · intro h0; apply hx1n; linear_combination (gu * gv * gw) * h0
  · intro h0; apply hx2n; linear_combination (gu * gv * gw) * h0
  · intro h0; apply hx3n; linear_combination (gu * gv * gw) * h0

set_option maxHeartbeats 1200000 in
/-- Exact equivariance of `B1Domain` and `localMapB1` under `scaleGL2 (ι l)`. -/
theorem scaleGL2_localMapB1 (ι : K →+* E)
    (F₀ F₁ F₂ F₃ : RatFunc K) {l : K} (hl : l ≠ 0)
    (q : Triple (Matrix (Fin 2) (Fin 2) E))
    (hD : B1Domain ι F₀ (RatFunc.C l * F₁) F₂ (RatFunc.C l * F₃) q) :
    let S := fun M ↦ scaleGL2 (ι l) M
    B1Domain ι F₀ F₁ F₂ F₃ (S q.1, S q.2.1, S q.2.2) ∧
    localMapB1 ι F₀ F₁ F₂ F₃ (S q.1, S q.2.1, S q.2.2) =
      (S (localMapB1 ι F₀ (RatFunc.C l * F₁) F₂ (RatFunc.C l * F₃) q).1,
       S (localMapB1 ι F₀ (RatFunc.C l * F₁) F₂ (RatFunc.C l * F₃) q).2.1,
       S (localMapB1 ι F₀ (RatFunc.C l * F₁) F₂ (RatFunc.C l * F₃) q).2.2) := by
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
    simp only [baseN, h01', h22', h02', h21']; field_simp [hil]
  have hΔ' : baseΔ M' = (ι l)⁻¹ ^ 2 * baseΔ M := by
    simp only [baseΔ, h11', h22', h12', h21']; ring
  have hE' : baseE M' = baseE M := by
    simp only [baseE, h00', hΔ', h10', hN']; field_simp [hil]
  have hK' : baseK M' = ι l ^ 2 * baseK M := by
    simp only [baseK, h00', h11', h01', h10']; ring
  have hT' : baseT M' = ι l * baseT M := by
    simp only [baseT, h00', h12', h02', h10']; field_simp [hil]
  have hP' : baseP M' = baseP M := by
    simp only [baseP, h01', h12', h02', h11']; field_simp [hil]
  have hdet' : M'.det = M.det := by
    rw [hM', Matrix.det_mul, Matrix.det_mul]
    have hdl : (dl (ι l)).det = 1 := by simp [dl, Matrix.det_fin_three]; field_simp [hil]
    rw [hdl]; ring
  have hu0' : baseU M' 0 0 = ι l ^ 2 * baseU M 0 0 ∧ baseU M' 0 1 = ι l * baseU M 0 1 ∧
      baseU M' 1 0 = ι l * baseU M 1 0 ∧ baseU M' 1 1 = baseU M 1 1 := by
    refine ⟨by simp [baseU, h00'], ?_, by simp [baseU, h10'], ?_⟩
    · simp only [baseU, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
        Matrix.cons_val_one, hK', hN', hE']; field_simp [hil]
    · simp only [baseU, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
        Matrix.cons_val_one, hK', hΔ', hE']; field_simp [hil]
  have hv0' : baseV M' = baseV M := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [baseV, hP', hE', h20']
  have hw0' : baseW M' 0 0 = baseW M 0 0 ∧ baseW M' 0 1 = (ι l)⁻¹ * baseW M 0 1 ∧
      baseW M' 1 0 = (ι l)⁻¹ * baseW M 1 0 ∧ baseW M' 1 1 = (ι l)⁻¹ ^ 2 * baseW M 1 1 := by
    refine ⟨by simp [baseW], ?_, by simp [baseW, h21'], by simp [baseW, h22']⟩
    simp only [baseW, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one, hT', hK']; field_simp [hil]
  have hcru : crossRatio (baseU M') = crossRatio (baseU M) := by
    simp only [crossRatio, hu0'.1, hu0'.2.1, hu0'.2.2.1, hu0'.2.2.2]; field_simp [hil]
  have hcrv : crossRatio (baseV M') = crossRatio (baseV M) := by rw [hv0']
  have hcrw : crossRatio (baseW M') = crossRatio (baseW M) := by
    simp only [crossRatio, hw0'.1, hw0'.2.1, hw0'.2.2.1, hw0'.2.2.2]; field_simp [hil]
  have hD0 := hD
  obtain ⟨h00, h22, hE, hK, hdet, hΔ,
    hFu0, hFu1, hFu2, hFu3, hFv0, hFv1, hFv2, hFv3, hFw0, hFw1, hFw2, hFw3,
    hcram, hx1n, hx2n, hx3n⟩ := hD0
  have hden_eq : ∀ (F : RatFunc K) (r : E),
      (RatFunc.C l * F).denom.eval₂ ι r ≠ 0 → F.denom.eval₂ ι r ≠ 0 := by
    intro F r h h0
    have hdvd : F.denom ∣ (RatFunc.C l * F).denom := by
      have h' := RatFunc.denom_mul_dvd (RatFunc.C l⁻¹) (RatFunc.C l * F)
      have heq : RatFunc.C l⁻¹ * (RatFunc.C l * F) = F := by
        rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ hl, map_one, one_mul]
      rw [heq, RatFunc.denom_C, one_mul] at h'
      exact h'
    exact h (Polynomial.eval₂_eq_zero_of_dvd_of_eval₂_eq_zero ι r hdvd h0)
  have hFu1' := hden_eq F₁ _ hFu1; have hFu3' := hden_eq F₃ _ hFu3
  have hFv1' := hden_eq F₁ _ hFv1; have hFv3' := hden_eq F₃ _ hFv3
  have hFw1' := hden_eq F₁ _ hFw1; have hFw3' := hden_eq F₃ _ hFw3
  have hev_c : ∀ (F : RatFunc K) (X : Matrix (Fin 2) (Fin 2) E),
      F.denom.eval₂ ι (crossRatio X) ≠ 0 →
      evalB1 ι (RatFunc.C l * F) X = ι l * evalB1 ι F X := fun F X hF ↦ by
    simp only [evalB1]
    exact (RatFunc.eval_mul (f := ι) (a := crossRatio X) (by simp) hF).trans (by rw [RatFunc.eval_C])
  have hev_u0 : evalB1 ι F₀ (baseU M') = evalB1 ι F₀ (baseU M) := by simp only [evalB1, hcru]
  have hev_u1 : evalB1 ι F₁ (baseU M') = evalB1 ι F₁ (baseU M) := by simp only [evalB1, hcru]
  have hev_u2 : evalB1 ι F₂ (baseU M') = evalB1 ι F₂ (baseU M) := by simp only [evalB1, hcru]
  have hev_u3 : evalB1 ι F₃ (baseU M') = evalB1 ι F₃ (baseU M) := by simp only [evalB1, hcru]
  have hev_v0 : evalB1 ι F₀ (baseV M') = evalB1 ι F₀ (baseV M) := by simp only [evalB1, hcrv]
  have hev_v1 : evalB1 ι F₁ (baseV M') = evalB1 ι F₁ (baseV M) := by simp only [evalB1, hcrv]
  have hev_v2 : evalB1 ι F₂ (baseV M') = evalB1 ι F₂ (baseV M) := by simp only [evalB1, hcrv]
  have hev_v3 : evalB1 ι F₃ (baseV M') = evalB1 ι F₃ (baseV M) := by simp only [evalB1, hcrv]
  have hev_w0 : evalB1 ι F₀ (baseW M') = evalB1 ι F₀ (baseW M) := by simp only [evalB1, hcrw]
  have hev_w1 : evalB1 ι F₁ (baseW M') = evalB1 ι F₁ (baseW M) := by simp only [evalB1, hcrw]
  have hev_w2 : evalB1 ι F₂ (baseW M') = evalB1 ι F₂ (baseW M) := by simp only [evalB1, hcrw]
  have hev_w3 : evalB1 ι F₃ (baseW M') = evalB1 ι F₃ (baseW M) := by simp only [evalB1, hcrw]
  set f0u := evalB1 ι F₀ (baseU M); set f1u := evalB1 ι F₁ (baseU M)
  set f2u := evalB1 ι F₂ (baseU M); set f3u := evalB1 ι F₃ (baseU M)
  set f0v := evalB1 ι F₀ (baseV M); set f1v := evalB1 ι F₁ (baseV M)
  set f2v := evalB1 ι F₂ (baseV M); set f3v := evalB1 ι F₃ (baseV M)
  set f0w := evalB1 ι F₀ (baseW M); set f1w := evalB1 ι F₁ (baseW M)
  set f2w := evalB1 ι F₂ (baseW M); set f3w := evalB1 ι F₃ (baseW M)
  simp only [hev_c F₁ _ hFu1', hev_c F₃ _ hFu3', hev_c F₁ _ hFv1', hev_c F₃ _ hFv3',
    hev_c F₁ _ hFw1', hev_c F₃ _ hFw3'] at hcram hx1n hx2n hx3n
  have hD' : B1Domain ι F₀ F₁ F₂ F₃ q' := by
    change SolveB1Domain ι F₀ F₁ F₂ F₃ M'
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_,
      by simpa [hcru] using hFu0, by simpa [hcru] using hFu1',
      by simpa [hcru] using hFu2, by simpa [hcru] using hFu3',
      by simpa [hcrv] using hFv0, by simpa [hcrv] using hFv1',
      by simpa [hcrv] using hFv2, by simpa [hcrv] using hFv3',
      by simpa [hcrw] using hFw0, by simpa [hcrw] using hFw1',
      by simpa [hcrw] using hFw2, by simpa [hcrw] using hFw3', ?_, ?_, ?_, ?_⟩
    · rw [h00']; exact mul_ne_zero (pow_ne_zero 2 hil) h00
    · rw [h22']; exact mul_ne_zero (pow_ne_zero 2 (inv_ne_zero hil)) h22
    · rw [hE']; exact hE
    · rw [hK']; exact mul_ne_zero (pow_ne_zero 2 hil) hK
    · rw [hdet']; exact hdet
    · rw [hΔ']; exact mul_ne_zero (pow_ne_zero 2 (inv_ne_zero hil)) hΔ
    · intro h0; apply hcram
      simp only [hev_u0, hev_u1, hev_w2, hev_w3,
        hu0'.2.2.1, hu0'.2.2.2, hv0', hw0'.2.2.1, hw0'.2.2.2] at h0
      have hsc : ι l ^ 4 * (-(f0u * baseU M 1 1 * (f1v * baseV M 1 0) * (f3w * ((ι l)⁻¹ ^ 2 * baseW M 1 1)) +
          f1u * (ι l * baseU M 1 0) * f3v * (f2w * ((ι l)⁻¹ * baseW M 1 0) * ((ι l)⁻¹ ^ 2 * baseW M 1 1)))) =
          -(f0u * baseU M 1 1 * (ι l * f1v * baseV M 1 0) * (ι l * f3w * baseW M 1 1) +
            ι l * f1u * baseU M 1 0 * (ι l * f3v) * (f2w * baseW M 1 0 * baseW M 1 1)) := by
        field_simp [hil]
      rw [← hsc, h0, mul_zero]
    · intro h0; apply hx1n
      simp only [hev_u1, hev_u2, hev_u3, hev_w0, hev_w1, hev_w2, hev_w3,
        hu0'.1, hu0'.2.2.1, hu0'.2.2.2, hv0', hw0'.2.2.1, hw0'.2.2.2] at h0
      have hsc : ι l ^ 3 * (-(-(f2u * (ι l * baseU M 1 0) + f3u * (ι l ^ 2 * baseU M 0 0)) * baseU M 1 1) *
            (f1v * baseV M 1 0) * (f3w * ((ι l)⁻¹ ^ 2 * baseW M 1 1)) -
          f1u * (ι l * baseU M 1 0) *
            (-(f0v + f2v * baseV M 1 0) * (f2w * ((ι l)⁻¹ * baseW M 1 0) * ((ι l)⁻¹ ^ 2 * baseW M 1 1)) -
              f1v * baseV M 1 0 * -(f0w * ((ι l)⁻¹ ^ 2 * baseW M 1 1) + f1w * ((ι l)⁻¹ * baseW M 1 0)))) =
          -(-(f2u * baseU M 1 0 + ι l * f3u * baseU M 0 0) * baseU M 1 1) *
            (ι l * f1v * baseV M 1 0) * (ι l * f3w * baseW M 1 1) -
          ι l * f1u * baseU M 1 0 *
            (-(f0v + f2v * baseV M 1 0) * (f2w * baseW M 1 0 * baseW M 1 1) -
              ι l * f1v * baseV M 1 0 * -(f0w * baseW M 1 1 + ι l * f1w * baseW M 1 0)) := by
        field_simp [hil]
      rw [← hsc, h0, mul_zero]
    · intro h0; apply hx2n
      simp only [hev_u0, hev_u2, hev_u3, hev_w0, hev_w1, hev_w2,
        hu0'.1, hu0'.2.2.1, hu0'.2.2.2, hv0', hw0'.2.2.1, hw0'.2.2.2] at h0
      have hsc : ι l ^ 3 * (f0u * baseU M 1 1 *
            (-(f0v + f2v * baseV M 1 0) * (f2w * ((ι l)⁻¹ * baseW M 1 0) * ((ι l)⁻¹ ^ 2 * baseW M 1 1)) -
              f1v * baseV M 1 0 * -(f0w * ((ι l)⁻¹ ^ 2 * baseW M 1 1) + f1w * ((ι l)⁻¹ * baseW M 1 0))) -
          (-(f2u * (ι l * baseU M 1 0) + f3u * (ι l ^ 2 * baseU M 0 0)) * baseU M 1 1) *
            f3v * (f2w * ((ι l)⁻¹ * baseW M 1 0) * ((ι l)⁻¹ ^ 2 * baseW M 1 1))) =
          f0u * baseU M 1 1 *
            (-(f0v + f2v * baseV M 1 0) * (f2w * baseW M 1 0 * baseW M 1 1) -
              ι l * f1v * baseV M 1 0 * -(f0w * baseW M 1 1 + ι l * f1w * baseW M 1 0)) -
          (-(f2u * baseU M 1 0 + ι l * f3u * baseU M 0 0) * baseU M 1 1) *
            (ι l * f3v) * (f2w * baseW M 1 0 * baseW M 1 1) := by
        field_simp [hil]
      rw [← hsc, h0, mul_zero]
    · intro h0; apply hx3n
      simp only [hev_u0, hev_u1, hev_u2, hev_u3, hev_w0, hev_w1, hev_w3,
        hu0'.1, hu0'.2.2.1, hu0'.2.2.2, hv0', hw0'.2.2.1, hw0'.2.2.2] at h0
      have hsc : ι l ^ 3 * (-(f0u * baseU M 1 1) * -(f0v + f2v * baseV M 1 0) *
              (f3w * ((ι l)⁻¹ ^ 2 * baseW M 1 1)) -
            f1u * (ι l * baseU M 1 0) * f3v *
              -(f0w * ((ι l)⁻¹ ^ 2 * baseW M 1 1) + f1w * ((ι l)⁻¹ * baseW M 1 0)) +
            -(f2u * (ι l * baseU M 1 0) + f3u * (ι l ^ 2 * baseU M 0 0)) * baseU M 1 1 *
              f3v * (f3w * ((ι l)⁻¹ ^ 2 * baseW M 1 1))) =
          -(f0u * baseU M 1 1) * -(f0v + f2v * baseV M 1 0) * (ι l * f3w * baseW M 1 1) -
            ι l * f1u * baseU M 1 0 * (ι l * f3v) * -(f0w * baseW M 1 1 + ι l * f1w * baseW M 1 0) +
            -(f2u * baseU M 1 0 + ι l * f3u * baseU M 0 0) * baseU M 1 1 *
              (ι l * f3v) * (ι l * f3w * baseW M 1 1) := by
        field_simp [hil]
      rw [← hsc, h0, mul_zero]
  refine ⟨hD', ?_⟩
  set out := localMapB1 ι F₀ (RatFunc.C l * F₁) F₂ (RatFunc.C l * F₃) q
  have hspec := solveB1_spec ι F₀ (RatFunc.C l * F₁) F₂ (RatFunc.C l * F₃) hD
  have hloc : LocalEquation id q' (S out.1, S out.2.1, S out.2.2) :=
    (localEquation_scaleGL2_iff (A := id) hil q out).mpr hspec.1
  exact ((local_classB1_iff ι F₀ F₁ F₂ F₃ hD'
    ((scaleGL2_onB1_iff ι F₀ F₁ F₂ F₃ hl out.1).mpr hspec.2.1)
    ((scaleGL2_onB1_iff ι F₀ F₁ F₂ F₃ hl out.2.1).mpr hspec.2.2.1)
    ((scaleGL2_onB1_iff ι F₀ F₁ F₂ F₃ hl out.2.2).mpr hspec.2.2.2)).mp hloc).symm

end LocalMap

/-! ## Section 2: General `OrdPair` / `SumMode` Valuation Step Engine for Class `B₁` -/

section OrdEngine

variable {K : Type u} [Field K]

/-- Exact leading-order Laurent datum `(k, c)` standing for `c * X^k + O(X^{k+1})`. -/
@[ext]
structure OrdPair (K : Type u) where
  k : ℤ
  c : K

def opMul (x y : OrdPair K) : OrdPair K := ⟨x.k + y.k, x.c * y.c⟩
def opDiv (x y : OrdPair K) : OrdPair K := ⟨x.k - y.k, x.c / y.c⟩
def opNeg (x : OrdPair K) : OrdPair K := ⟨x.k, -x.c⟩
def opInv (x : OrdPair K) : OrdPair K := ⟨-x.k, x.c⁻¹⟩

/-- Which branch dominates a binary sum `f + g`: left (`L`), right (`R`), or equal orders (`E`). -/
inductive SumMode where
  | L | R | E
deriving DecidableEq

def opAdd (m : SumMode) (x y : OrdPair K) : OrdPair K :=
  match m with
  | .L => x
  | .R => y
  | .E => ⟨x.k, x.c + y.c⟩

def SumCond (m : SumMode) (x y : OrdPair K) : Prop :=
  match m with
  | .L => x.k < y.k
  | .R => y.k < x.k
  | .E => x.k = y.k ∧ x.c + y.c ≠ 0

private theorem hasOrdVal_opMul {f g : RatFunc K} {x y : OrdPair K}
    (hf : HasOrdVal f x.k x.c) (hg : HasOrdVal g y.k y.c) :
    HasOrdVal (f * g) (opMul x y).k (opMul x y).c :=
  hasOrdVal_mul hf hg

private theorem hasOrdVal_opDiv {f g : RatFunc K} {x y : OrdPair K}
    (hf : HasOrdVal f x.k x.c) (hg : HasOrdVal g y.k y.c) :
    HasOrdVal (f / g) (opDiv x y).k (opDiv x y).c :=
  hasOrdVal_div hf hg

private theorem hasOrdVal_opNeg {f : RatFunc K} {x : OrdPair K}
    (hf : HasOrdVal f x.k x.c) :
    HasOrdVal (-f) (opNeg x).k (opNeg x).c :=
  hasOrdVal_neg hf

private theorem hasOrdVal_opInv {f : RatFunc K} {x : OrdPair K}
    (hf : HasOrdVal f x.k x.c) :
    HasOrdVal f⁻¹ (opInv x).k (opInv x).c :=
  hasOrdVal_inv hf

private theorem hasOrdVal_opAdd {f g : RatFunc K} {x y : OrdPair K} {m : SumMode}
    (hf : HasOrdVal f x.k x.c) (hg : HasOrdVal g y.k y.c) (h : SumCond m x y) :
    HasOrdVal (f + g) (opAdd m x y).k (opAdd m x y).c := by
  cases m with
  | L => exact hasOrdVal_add_lt hf hg h
  | R => exact hasOrdVal_add_gt hf hg h
  | E =>
    obtain ⟨hk, hc⟩ := h
    rw [← hk] at hg
    exact hasOrdVal_add_eq hf hg hc

private theorem hasOrdVal_opSub {f g : RatFunc K} {x y : OrdPair K} {m : SumMode}
    (hf : HasOrdVal f x.k x.c) (hg : HasOrdVal g y.k y.c) (h : SumCond m x (opNeg y)) :
    HasOrdVal (f - g) (opAdd m x (opNeg y)).k (opAdd m x (opNeg y)).c := by
  rw [sub_eq_add_neg]
  exact hasOrdVal_opAdd hf (hasOrdVal_opNeg hg) h

/-- Leading-order specification of a `2 × 2` block over `RatFunc K`. -/
structure BlkSpec (K : Type u) where
  a : OrdPair K
  b : OrdPair K
  c : OrdPair K
  d : OrdPair K

/-- A `2 × 2` block `M` over `RatFunc K` realizes `s : BlkSpec K`. -/
def BlkHasOrd (M : Matrix (Fin 2) (Fin 2) (RatFunc K)) (s : BlkSpec K) : Prop :=
  HasOrdVal (M 0 0) s.a.k s.a.c ∧ HasOrdVal (M 0 1) s.b.k s.b.c ∧
  HasOrdVal (M 1 0) s.c.k s.c.c ∧ HasOrdVal (M 1 1) s.d.k s.d.c

private theorem blkHasOrd_cast {M : Matrix (Fin 2) (Fin 2) (RatFunc K)} {s s' : BlkSpec K}
    (h : BlkHasOrd M s) (ha : s.a = s'.a) (hb : s.b = s'.b)
    (hc : s.c = s'.c) (hd : s.d = s'.d) : BlkHasOrd M s' := by
  refine ⟨ha ▸ h.1, hb ▸ h.2.1, hc ▸ h.2.2.1, hd ▸ h.2.2.2⟩

private theorem blkHasOrd_det_ne_zero {M : Matrix (Fin 2) (Fin 2) (RatFunc K)} {s : BlkSpec K}
    (h : BlkHasOrd M s) (hrho : s.a.k + s.d.k < s.b.k + s.c.k) : M.det ≠ 0 := by
  have h1 : HasOrdVal (M 0 0 * M 1 1) (s.a.k + s.d.k) (s.a.c * s.d.c) :=
    hasOrdVal_mul h.1 h.2.2.2
  have h2 : HasOrdVal (M 0 1 * M 1 0) (s.b.k + s.c.k) (s.b.c * s.c.c) :=
    hasOrdVal_mul h.2.1 h.2.2.1
  have hdet : HasOrdVal M.det (s.a.k + s.d.k) (s.a.c * s.d.c) := by
    rw [Matrix.det_fin_two]
    exact hasOrdVal_sub_lt h1 h2 hrho
  exact hasOrdVal_ne_zero hdet

/-- The 19 binary sum modes governing one `solveB1` step. -/
structure B1StepModes where
  m10 : SumMode
  m11 : SumMode
  m20 : SumMode
  m21 : SumMode
  N   : SumMode
  D   : SumMode
  E   : SumMode
  K_  : SumMode
  T   : SumMode
  P   : SumMode
  b1  : SumMode
  b2  : SumMode
  b3  : SumMode
  t23 : SumMode
  det : SumMode
  x1n : SumMode
  x2n : SumMode
  x3a : SumMode
  x3b : SumMode

/-- Compute the leading-order output specs for one equal-valuation `solveB1` step
(with `F_r` having order `0` and values `(1, c₁, c₂, 1)`). -/
def b1StepSpec (md : B1StepModes) (c₁ c₂ : K) (su sv sw : BlkSpec K) :
    BlkSpec K × BlkSpec K × BlkSpec K :=
  let m00 := opMul sv.a su.a
  let m01 := opMul sv.a su.b
  let m02 := sv.b
  let m10 := opAdd md.m10 (opMul sw.a su.c) (opMul (opMul sw.b sv.c) su.a)
  let m11 := opAdd md.m11 (opMul sw.a su.d) (opMul (opMul sw.b sv.c) su.b)
  let m12 := opMul sw.b sv.d
  let m20 := opAdd md.m20 (opMul sw.c su.c) (opMul (opMul sw.d sv.c) su.a)
  let m21 := opAdd md.m21 (opMul sw.c su.d) (opMul (opMul sw.d sv.c) su.b)
  let m22 := opMul sw.d sv.d
  let N   := opAdd md.N (opMul m01 m22) (opNeg (opMul m02 m21))
  let D   := opAdd md.D (opMul m11 m22) (opNeg (opMul m12 m21))
  let E   := opAdd md.E (opMul m00 D) (opNeg (opMul m10 N))
  let Km  := opAdd md.K_ (opMul m00 m11) (opNeg (opMul m01 m10))
  let T   := opAdd md.T (opMul m00 m12) (opNeg (opMul m02 m10))
  let P   := opAdd md.P (opMul m01 m12) (opNeg (opMul m02 m11))
  let ua  := m00; let ub := opDiv (opMul Km N) E; let uc := m10; let ud := opDiv (opMul Km D) E
  let vb  := opDiv (opNeg P) E; let vc := m20
  let wb  := opDiv T Km; let wc := m21; let wd := m22
  let f0 : OrdPair K := ⟨0, 1⟩
  let f1 : OrdPair K := ⟨0, c₁⟩
  let f2 : OrdPair K := ⟨0, c₂⟩
  let f3 : OrdPair K := ⟨0, 1⟩
  let a11 := opMul f0 ud
  let a12 := opMul f1 uc
  let b1  := opMul (opNeg (opAdd md.b1 (opMul f2 uc) (opMul f3 ua))) ud
  let a21 := f3
  let a23 := opMul f1 vc
  let b2  := opNeg (opAdd md.b2 f0 (opMul f2 vc))
  let a32 := opMul f3 wd
  let a33 := opMul (opMul f2 wc) wd
  let b3  := opNeg (opAdd md.b3 (opMul f0 wd) (opMul f1 wc))
  let t23 := opAdd md.t23 (opMul b2 a33) (opNeg (opMul a23 b3))
  let det := opNeg (opAdd md.det (opMul (opMul a11 a23) a32) (opMul (opMul a12 a21) a33))
  let x1n := opAdd md.x1n (opMul (opMul (opNeg b1) a23) a32) (opNeg (opMul a12 t23))
  let x2n := opAdd md.x2n (opMul a11 t23) (opNeg (opMul (opMul b1 a21) a33))
  let x3_1 := opMul (opMul (opNeg a11) b2) a32
  let x3_2 := opNeg (opMul (opMul a12 a21) b3)
  let x3_3 := opMul (opMul b1 a21) a32
  let x3a := opAdd md.x3a x3_1 x3_2
  let x3n := opAdd md.x3b x3a x3_3
  let x1  := opDiv x1n det; let x2 := opDiv x2n det; let x3 := opDiv x3n det
  let e1  := opInv x1; let e2 := opInv x2; let f := opInv x3
  (⟨opMul ua e1, opMul ub e2, opMul uc e1, opMul ud e2⟩,
   ⟨x1, opMul (opMul x1 vb) f, vc, f⟩,
   ⟨x2, opMul x2 wb, opMul x3 wc, opMul x3 wd⟩)

/-- Exact side conditions certifying one equal-valuation `solveB1` step. -/
def B1StepCond (md : B1StepModes) (c₁ c₂ : K) (su sv sw : BlkSpec K) : Prop :=
  let m00 := opMul sv.a su.a
  let m01 := opMul sv.a su.b
  let m02 := sv.b
  let m10 := opAdd md.m10 (opMul sw.a su.c) (opMul (opMul sw.b sv.c) su.a)
  let m11 := opAdd md.m11 (opMul sw.a su.d) (opMul (opMul sw.b sv.c) su.b)
  let m12 := opMul sw.b sv.d
  let m20 := opAdd md.m20 (opMul sw.c su.c) (opMul (opMul sw.d sv.c) su.a)
  let m21 := opAdd md.m21 (opMul sw.c su.d) (opMul (opMul sw.d sv.c) su.b)
  let m22 := opMul sw.d sv.d
  let N   := opAdd md.N (opMul m01 m22) (opNeg (opMul m02 m21))
  let D   := opAdd md.D (opMul m11 m22) (opNeg (opMul m12 m21))
  let E   := opAdd md.E (opMul m00 D) (opNeg (opMul m10 N))
  let Km  := opAdd md.K_ (opMul m00 m11) (opNeg (opMul m01 m10))
  let T   := opAdd md.T (opMul m00 m12) (opNeg (opMul m02 m10))
  let P   := opAdd md.P (opMul m01 m12) (opNeg (opMul m02 m11))
  let ua  := m00; let ub := opDiv (opMul Km N) E; let uc := m10; let ud := opDiv (opMul Km D) E
  let vb  := opDiv (opNeg P) E; let vc := m20
  let wb  := opDiv T Km; let wc := m21; let wd := m22
  let f0 : OrdPair K := ⟨0, 1⟩
  let f1 : OrdPair K := ⟨0, c₁⟩
  let f2 : OrdPair K := ⟨0, c₂⟩
  let f3 : OrdPair K := ⟨0, 1⟩
  let a11 := opMul f0 ud
  let a12 := opMul f1 uc
  let b1  := opMul (opNeg (opAdd md.b1 (opMul f2 uc) (opMul f3 ua))) ud
  let a21 := f3
  let a23 := opMul f1 vc
  let b2  := opNeg (opAdd md.b2 f0 (opMul f2 vc))
  let a32 := opMul f3 wd
  let a33 := opMul (opMul f2 wc) wd
  let b3  := opNeg (opAdd md.b3 (opMul f0 wd) (opMul f1 wc))
  let t23 := opAdd md.t23 (opMul b2 a33) (opNeg (opMul a23 b3))
  let x3_1 := opMul (opMul (opNeg a11) b2) a32
  let x3_2 := opNeg (opMul (opMul a12 a21) b3)
  let x3_3 := opMul (opMul b1 a21) a32
  let x3a := opAdd md.x3a x3_1 x3_2
  SumCond md.m10 (opMul sw.a su.c) (opMul (opMul sw.b sv.c) su.a) ∧
  SumCond md.m11 (opMul sw.a su.d) (opMul (opMul sw.b sv.c) su.b) ∧
  SumCond md.m20 (opMul sw.c su.c) (opMul (opMul sw.d sv.c) su.a) ∧
  SumCond md.m21 (opMul sw.c su.d) (opMul (opMul sw.d sv.c) su.b) ∧
  SumCond md.N (opMul m01 m22) (opNeg (opMul m02 m21)) ∧
  SumCond md.D (opMul m11 m22) (opNeg (opMul m12 m21)) ∧
  SumCond md.E (opMul m00 D) (opNeg (opMul m10 N)) ∧
  SumCond md.K_ (opMul m00 m11) (opNeg (opMul m01 m10)) ∧
  SumCond md.T (opMul m00 m12) (opNeg (opMul m02 m10)) ∧
  SumCond md.P (opMul m01 m12) (opNeg (opMul m02 m11)) ∧
  0 < ub.k + uc.k - (ua.k + ud.k) ∧
  0 < vb.k + vc.k ∧
  0 < wb.k + wc.k - wd.k ∧
  SumCond md.b1 (opMul f2 uc) (opMul f3 ua) ∧
  SumCond md.b2 f0 (opMul f2 vc) ∧
  SumCond md.b3 (opMul f0 wd) (opMul f1 wc) ∧
  SumCond md.t23 (opMul b2 a33) (opNeg (opMul a23 b3)) ∧
  SumCond md.det (opMul (opMul a11 a23) a32) (opMul (opMul a12 a21) a33) ∧
  SumCond md.x1n (opMul (opMul (opNeg b1) a23) a32) (opNeg (opMul a12 t23)) ∧
  SumCond md.x2n (opMul a11 t23) (opNeg (opMul (opMul b1 a21) a33)) ∧
  SumCond md.x3a x3_1 x3_2 ∧
  SumCond md.x3b x3a x3_3

/-- Domain condition plus nonzero cross-ratios (needed to descend through common-factor scaling `g`). -/
def B1DomainNZ (F₀ F₁ F₂ F₃ : RatFunc K) (q : Triple (Matrix (Fin 2) (Fin 2) (RatFunc K))) : Prop :=
  B1Domain (RatFunc.C.comp (RingHom.id K)) F₀ F₁ F₂ F₃ q ∧
  crossRatio (baseU (revProd q)) ≠ 0 ∧
  crossRatio (baseV (revProd q)) ≠ 0 ∧
  crossRatio (baseW (revProd q)) ≠ 0

set_option maxHeartbeats 600000 in
/-- **Universal `HasOrdVal` step theorem for equal-valuation Class `B₁`:**
If `F₀, F₁, F₂, F₃` have order `0` with leading values `(1, c₁, c₂, 1)` and `u, v, w` realize
`su, sv, sw` with positive cross-ratio orders, then `B1StepCond` certifies `B1DomainNZ` and
computes the exact leading-order specs `b1StepSpec` of the three output blocks! -/
private theorem b1_step_ord {F₀ F₁ F₂ F₃ : RatFunc K} {c₁ c₂ : K}
    (hF₀ : HasOrdVal F₀ 0 1) (hF₁ : HasOrdVal F₁ 0 c₁)
    (hF₂ : HasOrdVal F₂ 0 c₂) (hF₃ : HasOrdVal F₃ 0 1)
    {u v w : Matrix (Fin 2) (Fin 2) (RatFunc K)} {su sv sw : BlkSpec K}
    (hu : BlkHasOrd u su) (hv : BlkHasOrd v sv) (hw : BlkHasOrd w sw)
    (hdet_u : u.det ≠ 0) (hdet_v : v.det ≠ 0) (hdet_w : w.det ≠ 0)
    (md : B1StepModes) (hC : B1StepCond md c₁ c₂ su sv sw) :
    let ι := RatFunc.C.comp (RingHom.id K)
    let out := localMapB1 ι F₀ F₁ F₂ F₃ (u, v, w)
    let sp := b1StepSpec md c₁ c₂ su sv sw
    B1DomainNZ F₀ F₁ F₂ F₃ (u, v, w) ∧
    BlkHasOrd out.1 sp.1 ∧ BlkHasOrd out.2.1 sp.2.1 ∧ BlkHasOrd out.2.2 sp.2.2 := by
  let ι := RatFunc.C.comp (RingHom.id K)
  set M := revProd (u, v, w)
  have hM_entries :
      M 0 0 = v 0 0 * u 0 0 ∧
      M 0 1 = v 0 0 * u 0 1 ∧
      M 0 2 = v 0 1 ∧
      M 1 0 = w 0 0 * u 1 0 + w 0 1 * v 1 0 * u 0 0 ∧
      M 1 1 = w 0 0 * u 1 1 + w 0 1 * v 1 0 * u 0 1 ∧
      M 1 2 = w 0 1 * v 1 1 ∧
      M 2 0 = w 1 0 * u 1 0 + w 1 1 * v 1 0 * u 0 0 ∧
      M 2 1 = w 1 0 * u 1 1 + w 1 1 * v 1 0 * u 0 1 ∧
      M 2 2 = w 1 1 * v 1 1 := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      (simp only [M, revProd, emb12, emb13, emb23, Matrix.mul_apply, Fin.sum_univ_three,
        Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]; ring)
  have hMdet : M.det ≠ 0 := by
    have hdet_eq : M.det = w.det * v.det * u.det := by
      simp only [M, revProd, Matrix.det_mul]
      have h1 : (emb12 u).det = u.det := by simp [emb12, Matrix.det_fin_three, Matrix.det_fin_two]
      have h2 : (emb13 v).det = v.det := by simp [emb13, Matrix.det_fin_three, Matrix.det_fin_two]
      have h3 : (emb23 w).det = w.det := by simp [emb23, Matrix.det_fin_three, Matrix.det_fin_two]
      rw [h1, h2, h3]
    rw [hdet_eq]
    exact mul_ne_zero (mul_ne_zero hdet_w hdet_v) hdet_u
  obtain ⟨cm10, cm11, cm20, cm21, cN, cD, cE, cK, cT, cP,
    hru_pos, hrv_pos, hrw_pos, cb1, cb2, cb3, ct23, cdet, cx1n, cx2n, cx3a, cx3b⟩ := hC
  have hm00 := hM_entries.1 ▸ hasOrdVal_opMul hv.1 hu.1
  have hm01 := hM_entries.2.1 ▸ hasOrdVal_opMul hv.1 hu.2.1
  have hm02 := hM_entries.2.2.1 ▸ hv.2.1
  have hm10 := hM_entries.2.2.2.1 ▸
    hasOrdVal_opAdd (hasOrdVal_opMul hw.1 hu.2.2.1)
      (hasOrdVal_opMul (hasOrdVal_opMul hw.2.1 hv.2.2.1) hu.1) cm10
  have hm11 := hM_entries.2.2.2.2.1 ▸
    hasOrdVal_opAdd (hasOrdVal_opMul hw.1 hu.2.2.2)
      (hasOrdVal_opMul (hasOrdVal_opMul hw.2.1 hv.2.2.1) hu.2.1) cm11
  have hm12 := hM_entries.2.2.2.2.2.1 ▸ hasOrdVal_opMul hw.2.1 hv.2.2.2
  have hm20 := hM_entries.2.2.2.2.2.2.1 ▸
    hasOrdVal_opAdd (hasOrdVal_opMul hw.2.2.1 hu.2.2.1)
      (hasOrdVal_opMul (hasOrdVal_opMul hw.2.2.2 hv.2.2.1) hu.1) cm20
  have hm21 := hM_entries.2.2.2.2.2.2.2.1 ▸
    hasOrdVal_opAdd (hasOrdVal_opMul hw.2.2.1 hu.2.2.2)
      (hasOrdVal_opMul (hasOrdVal_opMul hw.2.2.2 hv.2.2.1) hu.2.1) cm21
  have hm22 := hM_entries.2.2.2.2.2.2.2.2 ▸ hasOrdVal_opMul hw.2.2.2 hv.2.2.2
  have hN := hasOrdVal_opSub (hasOrdVal_opMul hm01 hm22) (hasOrdVal_opMul hm02 hm21) cN
  have hD := hasOrdVal_opSub (hasOrdVal_opMul hm11 hm22) (hasOrdVal_opMul hm12 hm21) cD
  have hE := hasOrdVal_opSub (hasOrdVal_opMul hm00 hD) (hasOrdVal_opMul hm10 hN) cE
  have hK := hasOrdVal_opSub (hasOrdVal_opMul hm00 hm11) (hasOrdVal_opMul hm01 hm10) cK
  have hT := hasOrdVal_opSub (hasOrdVal_opMul hm00 hm12) (hasOrdVal_opMul hm02 hm10) cT
  have hP := hasOrdVal_opSub (hasOrdVal_opMul hm01 hm12) (hasOrdVal_opMul hm02 hm11) cP
  have hua := (show M 0 0 = baseU M 0 0 by simp [baseU]) ▸ hm00
  have hub := (show baseK M * baseN M / baseE M = baseU M 0 1 by simp [baseU]) ▸
    hasOrdVal_opDiv (hasOrdVal_opMul hK hN) hE
  have huc := (show M 1 0 = baseU M 1 0 by simp [baseU]) ▸ hm10
  have hud := (show baseK M * baseΔ M / baseE M = baseU M 1 1 by simp [baseU]) ▸
    hasOrdVal_opDiv (hasOrdVal_opMul hK hD) hE
  have hvb := (show -baseP M / baseE M = baseV M 0 1 by simp [baseV]) ▸
    hasOrdVal_opDiv (hasOrdVal_opNeg hP) hE
  have hvc := (show M 2 0 = baseV M 1 0 by simp [baseV]) ▸ hm20
  have hwb := (show baseT M / baseK M = baseW M 0 1 by simp [baseW]) ▸ hasOrdVal_opDiv hT hK
  have hwc := (show M 2 1 = baseW M 1 0 by simp [baseW]) ▸ hm21
  have hwd := (show M 2 2 = baseW M 1 1 by simp [baseW]) ▸ hm22
  have hru := (show baseU M 0 1 * baseU M 1 0 / (baseU M 0 0 * baseU M 1 1) =
      crossRatio (baseU M) by simp [crossRatio]) ▸
    hasOrdVal_opDiv (hasOrdVal_opMul hub huc) (hasOrdVal_opMul hua hud)
  have hrv := (show baseV M 0 1 * baseV M 1 0 = crossRatio (baseV M) by
      simp [crossRatio, baseV]) ▸ hasOrdVal_opMul hvb hvc
  have hrw := (show baseW M 0 1 * baseW M 1 0 / baseW M 1 1 = crossRatio (baseW M) by
      simp [crossRatio, baseW]) ▸ hasOrdVal_opDiv (hasOrdVal_opMul hwb hwc) hwd
  have hFu0 := hasOrdVal_eval_ratFunc (RingHom.id K) hF₀ hru_pos hru
  have hFu1 := hasOrdVal_eval_ratFunc (RingHom.id K) hF₁ hru_pos hru
  have hFu2 := hasOrdVal_eval_ratFunc (RingHom.id K) hF₂ hru_pos hru
  have hFu3 := hasOrdVal_eval_ratFunc (RingHom.id K) hF₃ hru_pos hru
  have hFv0 := hasOrdVal_eval_ratFunc (RingHom.id K) hF₀ hrv_pos hrv
  have hFv1 := hasOrdVal_eval_ratFunc (RingHom.id K) hF₁ hrv_pos hrv
  have hFv2 := hasOrdVal_eval_ratFunc (RingHom.id K) hF₂ hrv_pos hrv
  have hFv3 := hasOrdVal_eval_ratFunc (RingHom.id K) hF₃ hrv_pos hrv
  have hFw0 := hasOrdVal_eval_ratFunc (RingHom.id K) hF₀ hrw_pos hrw
  have hFw1 := hasOrdVal_eval_ratFunc (RingHom.id K) hF₁ hrw_pos hrw
  have hFw2 := hasOrdVal_eval_ratFunc (RingHom.id K) hF₂ hrw_pos hrw
  have hFw3 := hasOrdVal_eval_ratFunc (RingHom.id K) hF₃ hrw_pos hrw
  simp only [zero_mul, zpow_zero, mul_one, RingHom.id_apply] at hFu0 hFu1 hFu2 hFu3 hFv0 hFv1 hFv2 hFv3 hFw0 hFw1 hFw2 hFw3
  let f0 : OrdPair K := ⟨0, 1⟩
  let f1 : OrdPair K := ⟨0, c₁⟩
  let f2 : OrdPair K := ⟨0, c₂⟩
  let f3 : OrdPair K := ⟨0, 1⟩
  have hFu0' : HasOrdVal _ f0.k f0.c := hFu0.2
  have hFu1' : HasOrdVal _ f1.k f1.c := hFu1.2
  have hFu2' : HasOrdVal _ f2.k f2.c := hFu2.2
  have hFu3' : HasOrdVal _ f3.k f3.c := hFu3.2
  have hFv0' : HasOrdVal _ f0.k f0.c := hFv0.2
  have hFv1' : HasOrdVal _ f1.k f1.c := hFv1.2
  have hFv2' : HasOrdVal _ f2.k f2.c := hFv2.2
  have hFv3' : HasOrdVal _ f3.k f3.c := hFv3.2
  have hFw0' : HasOrdVal _ f0.k f0.c := hFw0.2
  have hFw1' : HasOrdVal _ f1.k f1.c := hFw1.2
  have hFw2' : HasOrdVal _ f2.k f2.c := hFw2.2
  have hFw3' : HasOrdVal _ f3.k f3.c := hFw3.2
  have ha11 := hasOrdVal_opMul hFu0' hud
  have ha12 := hasOrdVal_opMul hFu1' huc
  have hb1  := hasOrdVal_opMul (hasOrdVal_opNeg
    (hasOrdVal_opAdd (hasOrdVal_opMul hFu2' huc) (hasOrdVal_opMul hFu3' hua) cb1)) hud
  have ha21 := hFv3'
  have ha23 := hasOrdVal_opMul hFv1' hvc
  have hb2  := hasOrdVal_opNeg (hasOrdVal_opAdd hFv0' (hasOrdVal_opMul hFv2' hvc) cb2)
  have ha32 := hasOrdVal_opMul hFw3' hwd
  have ha33 := hasOrdVal_opMul (hasOrdVal_opMul hFw2' hwc) hwd
  have hb3  := hasOrdVal_opNeg
    (hasOrdVal_opAdd (hasOrdVal_opMul hFw0' hwd) (hasOrdVal_opMul hFw1' hwc) cb3)
  have ht23 := hasOrdVal_opSub (hasOrdVal_opMul hb2 ha33) (hasOrdVal_opMul ha23 hb3) ct23
  have hdet_c := hasOrdVal_opNeg (hasOrdVal_opAdd
    (hasOrdVal_opMul (hasOrdVal_opMul ha11 ha23) ha32)
    (hasOrdVal_opMul (hasOrdVal_opMul ha12 ha21) ha33) cdet)
  have hx1n := hasOrdVal_opSub
    (hasOrdVal_opMul (hasOrdVal_opMul (hasOrdVal_opNeg hb1) ha23) ha32)
    (hasOrdVal_opMul ha12 ht23) cx1n
  have hx2n := hasOrdVal_opSub
    (hasOrdVal_opMul ha11 ht23)
    (hasOrdVal_opMul (hasOrdVal_opMul hb1 ha21) ha33) cx2n
  have hx3a := hasOrdVal_opSub
    (hasOrdVal_opMul (hasOrdVal_opMul (hasOrdVal_opNeg ha11) hb2) ha32)
    (hasOrdVal_opMul (hasOrdVal_opMul ha12 ha21) hb3) cx3a
  have hx3n := hasOrdVal_opAdd hx3a (hasOrdVal_opMul (hasOrdVal_opMul hb1 ha21) ha32) cx3b
  have hx1 := hasOrdVal_opDiv hx1n hdet_c
  have hx2 := hasOrdVal_opDiv hx2n hdet_c
  have hx3 := hasOrdVal_opDiv hx3n hdet_c
  have he1 := hasOrdVal_opInv hx1
  have he2 := hasOrdVal_opInv hx2
  have hf  := hasOrdVal_opInv hx3
  refine ⟨⟨⟨hasOrdVal_ne_zero hm00, hasOrdVal_ne_zero hm22, hasOrdVal_ne_zero hE,
      hasOrdVal_ne_zero hK, hMdet, hasOrdVal_ne_zero hD,
      hFu0.1, hFu1.1, hFu2.1, hFu3.1, hFv0.1, hFv1.1, hFv2.1, hFv3.1,
      hFw0.1, hFw1.1, hFw2.1, hFw3.1,
      hasOrdVal_ne_zero hdet_c, hasOrdVal_ne_zero hx1n, hasOrdVal_ne_zero hx2n,
      hasOrdVal_ne_zero hx3n⟩,
    hasOrdVal_ne_zero hru, hasOrdVal_ne_zero hrv, hasOrdVal_ne_zero hrw⟩, ?_, ?_, ?_⟩
  · -- Output u' = baseU M * dg e1 e2
    refine ⟨?_, ?_, ?_, ?_⟩
    · simpa [localMapB1, solveB1, scaleTriple, dg, Matrix.mul_apply, Fin.sum_univ_two,
        evalB1, b1StepSpec, ι, M] using hasOrdVal_opMul hua he1
    · simpa [localMapB1, solveB1, scaleTriple, dg, Matrix.mul_apply, Fin.sum_univ_two,
        evalB1, b1StepSpec, ι, M] using hasOrdVal_opMul hub he2
    · simpa [localMapB1, solveB1, scaleTriple, dg, Matrix.mul_apply, Fin.sum_univ_two,
        evalB1, b1StepSpec, ι, M] using hasOrdVal_opMul huc he1
    · simpa [localMapB1, solveB1, scaleTriple, dg, Matrix.mul_apply, Fin.sum_univ_two,
        evalB1, b1StepSpec, ι, M] using hasOrdVal_opMul hud he2
  · -- Output v' = dg x1 1 * baseV M * dg 1 f
    refine ⟨?_, ?_, ?_, ?_⟩
    · simpa [localMapB1, solveB1, scaleTriple, dg, Matrix.mul_apply, Fin.sum_univ_two,
        baseV, evalB1, b1StepSpec, ι, M] using hx1
    · simpa [localMapB1, solveB1, scaleTriple, dg, Matrix.mul_apply, Fin.sum_univ_two,
        baseV, evalB1, b1StepSpec, ι, M, mul_assoc] using hasOrdVal_opMul (hasOrdVal_opMul hx1 hvb) hf
    · simpa [localMapB1, solveB1, scaleTriple, dg, Matrix.mul_apply, Fin.sum_univ_two,
        baseV, evalB1, b1StepSpec, ι, M] using hvc
    · simpa [localMapB1, solveB1, scaleTriple, dg, Matrix.mul_apply, Fin.sum_univ_two,
        baseV, evalB1, b1StepSpec, ι, M] using hf
  · -- Output w' = dg x2 x3 * baseW M
    refine ⟨?_, ?_, ?_, ?_⟩
    · simpa [localMapB1, solveB1, scaleTriple, dg, Matrix.mul_apply, Fin.sum_univ_two,
        baseW, evalB1, b1StepSpec, ι, M] using hx2
    · simpa [localMapB1, solveB1, scaleTriple, dg, Matrix.mul_apply, Fin.sum_univ_two,
        baseW, evalB1, b1StepSpec, ι, M] using hasOrdVal_opMul hx2 hwb
    · simpa [localMapB1, solveB1, scaleTriple, dg, Matrix.mul_apply, Fin.sum_univ_two,
        baseW, evalB1, b1StepSpec, ι, M] using hasOrdVal_opMul hx3 hwc
    · simpa [localMapB1, solveB1, scaleTriple, dg, Matrix.mul_apply, Fin.sum_univ_two,
        baseW, evalB1, b1StepSpec, ι, M] using hasOrdVal_opMul hx3 hwd

/-- Construct a rational curve block on Class `B₁` from `(ga, de, m, D_c)` with `c = X^ga`,
`d = C D_c * X^de`, `ρ = X^m`, solving `a` from Class `B₁` and setting `b = ρ a d / c`. -/
noncomputable def mkB1CurveBlock (F₀ F₁ F₂ F₃ : RatFunc K) (ga de m : ℤ) (D_c : K) :
    Matrix (Fin 2) (Fin 2) (RatFunc K) :=
  let ι := RatFunc.C.comp (RingHom.id K)
  let r : RatFunc K := RatFunc.X ^ m
  let c : RatFunc K := RatFunc.X ^ ga
  let d : RatFunc K := RatFunc.C D_c * RatFunc.X ^ de
  let a : RatFunc K := -(RatFunc.eval ι r F₀ * d + RatFunc.eval ι r F₁ * c +
      RatFunc.eval ι r F₂ * c * d) / (RatFunc.eval ι r F₃ * d)
  let b : RatFunc K := r * a * d / c
  !![a, b; c, d]

/-- Exact `OnB1`, nonzero cross-ratio, and `BlkHasOrd` certification for `mkB1CurveBlock`
in the three strict 1-dominant-term regimes (`de`, `ga`, or `ga + de` strictly minimal). -/
private theorem mkB1CurveBlock_spec {F₀ F₁ F₂ F₃ : RatFunc K} {c₁ c₂ D_c : K}
    (hF₀ : HasOrdVal F₀ 0 1) (hF₁ : HasOrdVal F₁ 0 c₁)
    (hF₂ : HasOrdVal F₂ 0 c₂) (hF₃ : HasOrdVal F₃ 0 1)
    (hDc : D_c ≠ 0) (ga de m : ℤ) (hm : 0 < m)
    (ka : ℤ) (ca : K)
    (ha_dom : (de < ga ∧ de < ga + de ∧ ka = 0 ∧ ca = -1) ∨
              (ga < de ∧ ga < ga + de ∧ ka = ga - de ∧ ca = -c₁ / D_c) ∨
              (ga + de < de ∧ ga + de < ga ∧ ka = ga ∧ ca = -c₂)) :
    let ι := RatFunc.C.comp (RingHom.id K)
    let M := mkB1CurveBlock F₀ F₁ F₂ F₃ ga de m D_c
    OnB1 ι F₀ F₁ F₂ F₃ M ∧ crossRatio M ≠ 0 ∧
    BlkHasOrd M ⟨⟨ka, ca⟩, ⟨m + ka + de - ga, ca * D_c⟩, ⟨ga, 1⟩, ⟨de, D_c⟩⟩ := by
  let ι := RatFunc.C.comp (RingHom.id K)
  set r : RatFunc K := RatFunc.X ^ m
  set c : RatFunc K := RatFunc.X ^ ga
  set d : RatFunc K := RatFunc.C D_c * RatFunc.X ^ de
  have hr : HasOrdVal r m 1 := hasOrdVal_X_zpow m
  have hc : HasOrdVal c ga 1 := hasOrdVal_X_zpow ga
  have hd : HasOrdVal d de D_c := by
    simpa only [d, mul_comm] using hasOrdVal_X_zpow_mul_C de hDc
  have he0 := hasOrdVal_eval_ratFunc (RingHom.id K) hF₀ hm hr
  have he1 := hasOrdVal_eval_ratFunc (RingHom.id K) hF₁ hm hr
  have he2 := hasOrdVal_eval_ratFunc (RingHom.id K) hF₂ hm hr
  have he3 := hasOrdVal_eval_ratFunc (RingHom.id K) hF₃ hm hr
  simp only [zero_mul, zpow_zero, mul_one, RingHom.id_apply] at he0 he1 he2 he3
  have ht0 : HasOrdVal (RatFunc.eval ι r F₀ * d) de D_c := by
    simpa only [zero_add, one_mul] using hasOrdVal_mul he0.2 hd
  have ht1 : HasOrdVal (RatFunc.eval ι r F₁ * c) ga c₁ := by
    simpa only [zero_add, mul_one] using hasOrdVal_mul he1.2 hc
  have ht2 : HasOrdVal (RatFunc.eval ι r F₂ * c * d) (ga + de) (c₂ * D_c) := by
    simpa only [zero_add, mul_one] using hasOrdVal_mul (hasOrdVal_mul he2.2 hc) hd
  have hden : HasOrdVal (RatFunc.eval ι r F₃ * d) de D_c := by
    simpa only [zero_add, one_mul] using hasOrdVal_mul he3.2 hd
  have ha : HasOrdVal (-(RatFunc.eval ι r F₀ * d + RatFunc.eval ι r F₁ * c +
      RatFunc.eval ι r F₂ * c * d) / (RatFunc.eval ι r F₃ * d)) ka ca := by
    rcases ha_dom with ⟨h1, h2, hka, hca⟩ | ⟨h1, h2, hka, hca⟩ | ⟨h1, h2, hka, hca⟩
    · rw [hka, hca]
      have hsum := hasOrdVal_add_lt (hasOrdVal_add_lt ht0 ht1 h1) ht2 h2
      have hq := hasOrdVal_div (hasOrdVal_neg hsum) hden
      simpa [sub_self, neg_div, div_self hDc] using hq
    · rw [hka, hca]
      have hsum := hasOrdVal_add_lt (hasOrdVal_add_gt ht0 ht1 h1) ht2 h2
      have hq := hasOrdVal_div (hasOrdVal_neg hsum) hden
      simpa [neg_div] using hq
    · rw [hka, hca]
      have hsum : HasOrdVal (RatFunc.eval ι r F₀ * d + RatFunc.eval ι r F₁ * c +
          RatFunc.eval ι r F₂ * c * d) (ga + de) (c₂ * D_c) := by
        by_cases hdg : de < ga
        · exact hasOrdVal_add_gt (hasOrdVal_add_lt ht0 ht1 hdg) ht2 h1
        · by_cases hgd : ga < de
          · exact hasOrdVal_add_gt (hasOrdVal_add_gt ht0 ht1 hgd) ht2 h2
          · have hge : de = ga := by omega
            have hlt : ga + de < de := h1
            -- Even if `de = ga` (e.g. `ga = -2, de = -2`), rewrite as `(t0 + t2) + t1`!
            have hrew : RatFunc.eval ι r F₀ * d + RatFunc.eval ι r F₁ * c +
                RatFunc.eval ι r F₂ * c * d =
                (RatFunc.eval ι r F₀ * d + RatFunc.eval ι r F₂ * c * d) +
                  RatFunc.eval ι r F₁ * c := by ring
            rw [hrew]
            exact hasOrdVal_add_lt (hasOrdVal_add_gt ht0 ht2 h1) ht1 h2
      have hq := hasOrdVal_div (hasOrdVal_neg hsum) hden
      simpa [add_sub_cancel_right, neg_div, mul_div_cancel_right₀ _ hDc] using hq
  set a := -(RatFunc.eval ι r F₀ * d + RatFunc.eval ι r F₁ * c +
      RatFunc.eval ι r F₂ * c * d) / (RatFunc.eval ι r F₃ * d)
  set b := r * a * d / c
  have hb : HasOrdVal b (m + ka + de - ga) (ca * D_c) := by
    simpa [b, mul_assoc, one_mul, div_one] using
      hasOrdVal_div (hasOrdVal_mul (hasOrdVal_mul hr ha) hd) hc
  have ha_ne : a ≠ 0 := hasOrdVal_ne_zero ha
  have hc_ne : c ≠ 0 := hasOrdVal_ne_zero hc
  have hd_ne : d ≠ 0 := hasOrdVal_ne_zero hd
  have hF3_ne : RatFunc.eval ι r F₃ ≠ 0 := hasOrdVal_ne_zero he3.2
  have hMcr : crossRatio (mkB1CurveBlock F₀ F₁ F₂ F₃ ga de m D_c) = r := by
    simp only [mkB1CurveBlock, crossRatio, Matrix.of_apply, Matrix.cons_val',
      Matrix.cons_val_zero, Matrix.cons_val_one]
    change b * c / (a * d) = r
    dsimp only [b]
    field_simp [ha_ne, hc_ne, hd_ne]
  have hblk : BlkHasOrd (mkB1CurveBlock F₀ F₁ F₂ F₃ ga de m D_c)
      ⟨⟨ka, ca⟩, ⟨m + ka + de - ga, ca * D_c⟩, ⟨ga, 1⟩, ⟨de, D_c⟩⟩ := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · exact ha
    · exact hb
    · exact hc
    · exact hd
  refine ⟨⟨blkHasOrd_det_ne_zero hblk (by dsimp only; omega), ?_, ?_,
      hMcr.symm ▸ he0.1, hMcr.symm ▸ he1.1, hMcr.symm ▸ he2.1, hMcr.symm ▸ he3.1, ?_⟩,
    hMcr.symm ▸ hasOrdVal_ne_zero hr, hblk⟩
  · exact ha_ne
  · exact hd_ne
  · simp only [evalB1, hMcr]
    simp only [mkB1CurveBlock, Matrix.of_apply, Matrix.cons_val',
      Matrix.cons_val_zero, Matrix.cons_val_one]
    change RatFunc.eval ι r F₀ * d + RatFunc.eval ι r F₁ * c +
      RatFunc.eval ι r F₂ * c * d + RatFunc.eval ι r F₃ * a * d = 0
    dsimp only [a]
    field_simp [hF3_ne, hd_ne]
    ring

end OrdEngine

/-! ## Section 3: Complete Arbitrary-Degree Equal-Valuation Class `B₁` Elimination (`[K]`) -/

section EqualValuation

variable {K : Type u} [Field K] [CharZero K]

/-- Over any `CharZero` field `K`, any finite list of nonzero polynomials in `K[X]` has a common
nonzero non-root `t : K`. -/
theorem exists_ne_zero_eval_ne_zero (ps : List (Polynomial K))
    (hne : ∀ p ∈ ps, p ≠ 0) :
    ∃ t : K, t ≠ 0 ∧ ∀ p ∈ ps, p.eval t ≠ 0 := by
  classical
  let bad : Finset K := insert 0 (ps.foldr (fun p acc ↦ p.roots.toFinset ∪ acc) ∅)
  obtain ⟨t, ht⟩ := Infinite.exists_notMem_finset bad
  have ht0 : t ≠ 0 := fun h ↦ ht (by rw [h]; exact Finset.mem_insert_self 0 _)
  refine ⟨t, ht0, ?_⟩
  have hmem : ∀ (qs : List (Polynomial K)),
      t ∉ qs.foldr (fun p acc ↦ p.roots.toFinset ∪ acc) ∅ →
      ∀ p ∈ qs, t ∉ p.roots.toFinset := by
    intro qs hnot p hp
    induction qs with
    | nil => cases hp
    | cons q qs ih =>
      simp only [List.foldr_cons, Finset.mem_union, not_or] at hnot
      rcases List.mem_cons.mp hp with rfl | hp'
      · exact hnot.1
      · exact ih hnot.2 hp'
  have hnot_fold : t ∉ ps.foldr (fun p acc ↦ p.roots.toFinset ∪ acc) ∅ := fun h ↦
    ht (Finset.mem_insert_of_mem h)
  intro p hp hev
  have hroot : t ∈ p.roots.toFinset := by
    rw [Multiset.mem_toFinset, Polynomial.mem_roots (hne p hp), Polynomial.IsRoot.def]
    exact hev
  exact hmem ps hnot_fold p hp hroot

omit [CharZero K] in
private theorem poly_ne_zero_of_coeff {p : Polynomial K} (n : ℕ) (h : p.coeff n ≠ 0) : p ≠ 0 :=
  fun h0 ↦ h (by rw [h0, Polynomial.coeff_zero])

omit [CharZero K] in
/-- Helper: extract `PathsDomain` and `BlkHasOrd` for the final states from 8 `b1_step_ord` calls. -/
theorem pathsDomain_b1_of_steps {F₀ F₁ F₂ F₃ : RatFunc K}
    {st : State (Matrix (Fin 2) (Fin 2) (RatFunc K))}
    (hL1 : B1DomainNZ F₀ F₁ F₂ F₃ (readTriple st 0 1 2))
    (hL2 : B1DomainNZ F₀ F₁ F₂ F₃ (readTriple (step₁₂₃ (localMapB1 (RatFunc.C.comp (RingHom.id K)) F₀ F₁ F₂ F₃) st) 0 3 4))
    (hL3 : B1DomainNZ F₀ F₁ F₂ F₃ (readTriple (step₁₂₄ (localMapB1 (RatFunc.C.comp (RingHom.id K)) F₀ F₁ F₂ F₃) (step₁₂₃ (localMapB1 (RatFunc.C.comp (RingHom.id K)) F₀ F₁ F₂ F₃) st)) 1 3 5))
    (hL4 : B1DomainNZ F₀ F₁ F₂ F₃ (readTriple (step₁₃₄ (localMapB1 (RatFunc.C.comp (RingHom.id K)) F₀ F₁ F₂ F₃) (step₁₂₄ (localMapB1 (RatFunc.C.comp (RingHom.id K)) F₀ F₁ F₂ F₃) (step₁₂₃ (localMapB1 (RatFunc.C.comp (RingHom.id K)) F₀ F₁ F₂ F₃) st))) 2 4 5))
    (hR1 : B1DomainNZ F₀ F₁ F₂ F₃ (readTriple st 2 4 5))
    (hR2 : B1DomainNZ F₀ F₁ F₂ F₃ (readTriple (step₂₃₄ (localMapB1 (RatFunc.C.comp (RingHom.id K)) F₀ F₁ F₂ F₃) st) 1 3 5))
    (hR3 : B1DomainNZ F₀ F₁ F₂ F₃ (readTriple (step₁₃₄ (localMapB1 (RatFunc.C.comp (RingHom.id K)) F₀ F₁ F₂ F₃) (step₂₃₄ (localMapB1 (RatFunc.C.comp (RingHom.id K)) F₀ F₁ F₂ F₃) st)) 0 3 4))
    (hR4 : B1DomainNZ F₀ F₁ F₂ F₃ (readTriple (step₁₂₄ (localMapB1 (RatFunc.C.comp (RingHom.id K)) F₀ F₁ F₂ F₃) (step₁₃₄ (localMapB1 (RatFunc.C.comp (RingHom.id K)) F₀ F₁ F₂ F₃) (step₂₃₄ (localMapB1 (RatFunc.C.comp (RingHom.id K)) F₀ F₁ F₂ F₃) st))) 0 1 2)) :
    PathsDomain (localMapB1 (RatFunc.C.comp (RingHom.id K)) F₀ F₁ F₂ F₃)
      (B1DomainNZ F₀ F₁ F₂ F₃) st := by
  intro i
  fin_cases i
  · exact ⟨hL1, hR1⟩
  · exact ⟨hL2, hR2⟩
  · exact ⟨hL3, hR3⟩
  · exact ⟨hL4, hR4⟩

set_option maxHeartbeats 1200000 in
/-- **Equal-Valuation Case A (`c₁ + c₂ ≠ 0`, normalized `v = 0, c₀ = c₃ = 1`):**
Using profile `[(-2,-2),(1,-2),(2,-1),(-1,1),(-1,-2),(-1,1)]`, `ms = [1,3,2,1,3,2]`, `D = [t]*6`
for a generic `t ∈ Kˣ` avoiding 17 explicit polynomials of degree ≤ 3, slot 1 fails `PGL₂`-TE! -/
private theorem classB1_eqVal_caseA_norm {F₀ F₁ F₂ F₃ : RatFunc K} {c₁ c₂ : K}
    (hF₀ : HasOrdVal F₀ 0 1) (hF₁ : HasOrdVal F₁ 0 c₁)
    (hF₂ : HasOrdVal F₂ 0 c₂) (hF₃ : HasOrdVal F₃ 0 1)
    (hsum : c₁ + c₂ ≠ 0) :
    let ι := RatFunc.C.comp (RingHom.id K)
    let R := localMapB1 ι F₀ F₁ F₂ F₃
    ∃ st : State (Matrix (Fin 2) (Fin 2) (RatFunc K)),
      (∀ i, OnB1 ι F₀ F₁ F₂ F₃ (st i) ∧ crossRatio (st i) ≠ 0) ∧
      PathsDomain R (B1DomainNZ F₀ F₁ F₂ F₃) st ∧
      ∃ (slot : Fin 6) (r c : Fin 2),
        rightPath R st slot r c * leftPath R st slot 0 0 ≠
        rightPath R st slot 0 0 * leftPath R st slot r c := by
  have hc1 : c₁ ≠ 0 := hF₁.1
  have hc2 : c₂ ≠ 0 := hF₂.1
  -- The 17 bad polynomials in `t` (every one has a pure-monomial nonzero coefficient!)
  let p1  : Polynomial K := Polynomial.X + 1
  let p2  : Polynomial K := Polynomial.X + Polynomial.C c₂
  let p3  : Polynomial K := Polynomial.C c₂ * Polynomial.X - 1
  let p4  : Polynomial K := Polynomial.C (c₂ ^ 3) * Polynomial.X + Polynomial.C (c₁ ^ 2)
  let p5  : Polynomial K := Polynomial.C c₂ * Polynomial.X ^ 2 - 1
  let p6  : Polynomial K := Polynomial.C (c₂ ^ 2) * Polynomial.X ^ 2 + Polynomial.C c₁
  let p7  : Polynomial K := Polynomial.C (c₂ ^ 2) * Polynomial.X ^ 2 - Polynomial.C c₁
  let p8  : Polynomial K := Polynomial.C c₂ * Polynomial.X ^ 2 + Polynomial.C c₂ * Polynomial.X + 1
  let p9  : Polynomial K := Polynomial.C (c₁ * c₂ - 1) * Polynomial.X ^ 2 - Polynomial.C c₁
  let p10 : Polynomial K := Polynomial.C (c₂ ^ 2) * Polynomial.X ^ 2 +
      Polynomial.C (c₁ * c₂) * Polynomial.X - Polynomial.C c₁
  let p11 : Polynomial K := Polynomial.C (c₂ ^ 3) * Polynomial.X ^ 3 +
      Polynomial.C (c₁ * c₂) * Polynomial.X - Polynomial.C c₁
  let p12 : Polynomial K := Polynomial.C c₂ * Polynomial.X ^ 3 +
      Polynomial.C (c₂ ^ 2) * Polynomial.X ^ 2 - Polynomial.C c₁
  let p13 : Polynomial K := Polynomial.C (c₂ ^ 3) * Polynomial.X ^ 3 -
      Polynomial.C (c₂ ^ 2) * Polynomial.X ^ 2 + Polynomial.C c₁
  let p14 : Polynomial K := Polynomial.C (c₂ ^ 3) * Polynomial.X ^ 3 -
      Polynomial.C (c₂ ^ 2) * Polynomial.X ^ 2 + Polynomial.C (c₁ * c₂) * Polynomial.X + Polynomial.C c₁
  let p15 : Polynomial K := Polynomial.C (c₁ * c₂ ^ 2 + c₂ ^ 3) * Polynomial.X ^ 3 -
      Polynomial.C (c₂ ^ 2) * Polynomial.X ^ 2 + Polynomial.C c₁
  let p16 : Polynomial K := Polynomial.C (c₁ * c₂ ^ 2 + c₂ ^ 3 - c₂) * Polynomial.X ^ 3 -
      Polynomial.C (c₂ ^ 2) * Polynomial.X ^ 2 + Polynomial.C c₁
  let p17 : Polynomial K := Polynomial.C (c₁ * c₂ ^ 4 + c₂ ^ 5 - c₂ ^ 3) * Polynomial.X ^ 3 -
      Polynomial.C (c₂ ^ 4) * Polynomial.X ^ 2 + Polynomial.C (c₁ * c₂ ^ 2 - c₁ ^ 3)
  let ps : List (Polynomial K) :=
    [p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, p11, p12, p13, p14, p15, p16, p17]
  have hps : ∀ p ∈ ps, p ≠ 0 := by
    intro p hp
    simp only [ps, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact poly_ne_zero_of_coeff 0 (by simp [p1])
    · exact poly_ne_zero_of_coeff 0 (by simp [p2, hc2])
    · exact poly_ne_zero_of_coeff 0 (by simp [p3])
    · exact poly_ne_zero_of_coeff 0 (by
        simp only [p4, Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_zero,
          Polynomial.coeff_C_zero, mul_zero, zero_add]
        exact pow_ne_zero 2 hc1)
    · exact poly_ne_zero_of_coeff 0 (by simp [p5])
    · exact poly_ne_zero_of_coeff 0 (by simp [p6, hc1])
    · exact poly_ne_zero_of_coeff 0 (by simp [p7, hc1])
    · exact poly_ne_zero_of_coeff 0 (by simp [p8])
    · exact poly_ne_zero_of_coeff 0 (by simp [p9, hc1])
    · exact poly_ne_zero_of_coeff 0 (by simp [p10, hc1])
    · exact poly_ne_zero_of_coeff 0 (by simp [p11, hc1])
    · exact poly_ne_zero_of_coeff 0 (by simp [p12, hc1])
    · exact poly_ne_zero_of_coeff 0 (by simp [p13, hc1])
    · exact poly_ne_zero_of_coeff 0 (by simp [p14, hc1])
    · exact poly_ne_zero_of_coeff 0 (by simp [p15, hc1])
    · exact poly_ne_zero_of_coeff 0 (by simp [p16, hc1])
    · exact poly_ne_zero_of_coeff 2 (by
        simp only [p17, Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_C_mul,
          Polynomial.coeff_X_pow, Polynomial.coeff_C]
        norm_num [hc2])
  obtain ⟨t, ht0, hte⟩ := exists_ne_zero_eval_ne_zero ps hps
  have hp1  : t + 1 ≠ 0 := by simpa [p1] using hte p1 (by simp [ps])
  have hp2  : t + c₂ ≠ 0 := by simpa [p2] using hte p2 (by simp [ps])
  have hp3  : c₂ * t - 1 ≠ 0 := by simpa [p3] using hte p3 (by simp [ps])
  have hp4  : c₂ ^ 3 * t + c₁ ^ 2 ≠ 0 := by simpa [p4] using hte p4 (by simp [ps])
  have hp5  : c₂ * t ^ 2 - 1 ≠ 0 := by simpa [p5] using hte p5 (by simp [ps])
  have hp6  : c₂ ^ 2 * t ^ 2 + c₁ ≠ 0 := by simpa [p6] using hte p6 (by simp [ps])
  have hp7  : c₂ ^ 2 * t ^ 2 - c₁ ≠ 0 := by simpa [p7] using hte p7 (by simp [ps])
  have hp8  : c₂ * t ^ 2 + c₂ * t + 1 ≠ 0 := by simpa [p8] using hte p8 (by simp [ps])
  have hp9  : (c₁ * c₂ - 1) * t ^ 2 - c₁ ≠ 0 := by simpa [p9] using hte p9 (by simp [ps])
  have hp10 : c₂ ^ 2 * t ^ 2 + c₁ * c₂ * t - c₁ ≠ 0 := by simpa [p10] using hte p10 (by simp [ps])
  have hp11 : c₂ ^ 3 * t ^ 3 + c₁ * c₂ * t - c₁ ≠ 0 := by simpa [p11] using hte p11 (by simp [ps])
  have hp12 : c₂ * t ^ 3 + c₂ ^ 2 * t ^ 2 - c₁ ≠ 0 := by simpa [p12] using hte p12 (by simp [ps])
  have hp13 : c₂ ^ 3 * t ^ 3 - c₂ ^ 2 * t ^ 2 + c₁ ≠ 0 := by
    simpa [p13] using hte p13 (by simp [ps])
  have hp14 : c₂ ^ 3 * t ^ 3 - c₂ ^ 2 * t ^ 2 + c₁ * c₂ * t + c₁ ≠ 0 := by
    simpa [p14] using hte p14 (by simp [ps])
  have hp15 : (c₁ * c₂ ^ 2 + c₂ ^ 3) * t ^ 3 - c₂ ^ 2 * t ^ 2 + c₁ ≠ 0 := by
    simpa [p15] using hte p15 (by simp [ps])
  have hp16 : (c₁ * c₂ ^ 2 + c₂ ^ 3 - c₂) * t ^ 3 - c₂ ^ 2 * t ^ 2 + c₁ ≠ 0 := by
    simpa [p16] using hte p16 (by simp [ps])
  have hp17 : (c₁ * c₂ ^ 4 + c₂ ^ 5 - c₂ ^ 3) * t ^ 3 - c₂ ^ 4 * t ^ 2 + (c₁ * c₂ ^ 2 - c₁ ^ 3) ≠ 0 := by
    simpa [p17] using hte p17 (by simp [ps])
  have h2 : (2 : K) ≠ 0 := two_ne_zero
  -- Short aliases for all 17 polynomial values at `t`
  set q1  := t + 1
  set q2  := t + c₂
  set q3  := c₂ * t - 1
  set q4  := c₂ ^ 3 * t + c₁ ^ 2
  set q5  := c₂ * t ^ 2 - 1
  set q6  := c₁ + c₂ ^ 2 * t ^ 2
  set q7  := -c₁ + c₂ ^ 2 * t ^ 2
  set q8  := c₂ * t ^ 2 + c₂ * t + 1
  set q9  := (c₁ * c₂ - 1) * t ^ 2 - c₁
  set q10 := c₂ ^ 2 * t ^ 2 + c₁ * c₂ * t - c₁
  set q11 := c₂ ^ 3 * t ^ 3 + c₁ * c₂ * t - c₁
  set q12 := -c₁ + c₂ ^ 2 * t ^ 2 + c₂ * t ^ 3
  set q13 := c₁ + c₂ ^ 3 * t ^ 3 - c₂ ^ 2 * t ^ 2
  set q14 := c₁ + c₂ ^ 3 * t ^ 3 - c₂ ^ 2 * t ^ 2 + c₁ * c₂ * t
  set q15 := c₁ * c₂ ^ 2 * t ^ 3 + c₁ + c₂ ^ 3 * t ^ 3 - c₂ ^ 2 * t ^ 2
  set q16 := c₁ * c₂ ^ 2 * t ^ 3 + c₁ + c₂ ^ 3 * t ^ 3 - c₂ ^ 2 * t ^ 2 - c₂ * t ^ 3
  set q17 := (c₁ * c₂ ^ 4 + c₂ ^ 5 - c₂ ^ 3) * t ^ 3 - c₂ ^ 4 * t ^ 2 + c₁ * c₂ ^ 2 - c₁ ^ 3
  have hq1  : q1 ≠ 0 := hp1
  have hq2  : q2 ≠ 0 := hp2
  have hq3  : q3 ≠ 0 := hp3
  have hq4  : q4 ≠ 0 := hp4
  have hq5  : q5 ≠ 0 := hp5
  have hq6  : q6 ≠ 0 := by convert hp6 using 1; dsimp only [q6]; ring
  have hq7  : q7 ≠ 0 := by convert hp7 using 1; dsimp only [q7]; ring
  have hq8  : q8 ≠ 0 := hp8
  have hq9  : q9 ≠ 0 := hp9
  have hq10 : q10 ≠ 0 := hp10
  have hq11 : q11 ≠ 0 := hp11
  have hq12 : q12 ≠ 0 := by convert hp12 using 1; dsimp only [q12]; ring
  have hq13 : q13 ≠ 0 := by convert hp13 using 1; dsimp only [q13]; ring
  have hq14 : q14 ≠ 0 := by convert hp14 using 1; dsimp only [q14]; ring
  have hq15 : q15 ≠ 0 := by convert hp15 using 1; dsimp only [q15]; ring
  have hq16 : q16 ≠ 0 := by convert hp16 using 1; dsimp only [q16]; ring
  have hq17 : q17 ≠ 0 := by convert hp17 using 1; dsimp only [q17]; ring
  -- Construct the 6 input blocks on Class B₁
  set ι := RatFunc.C.comp (RingHom.id K)
  set R := localMapB1 ι F₀ F₁ F₂ F₃
  let st : State (Matrix (Fin 2) (Fin 2) (RatFunc K)) := fun i ↦
    match i with
    | 0 => mkB1CurveBlock F₀ F₁ F₂ F₃ (-2) (-2) 1 t
    | 1 => mkB1CurveBlock F₀ F₁ F₂ F₃ 1 (-2) 3 t
    | 2 => mkB1CurveBlock F₀ F₁ F₂ F₃ 2 (-1) 2 t
    | 3 => mkB1CurveBlock F₀ F₁ F₂ F₃ (-1) 1 1 t
    | 4 => mkB1CurveBlock F₀ F₁ F₂ F₃ (-1) (-2) 3 t
    | 5 => mkB1CurveBlock F₀ F₁ F₂ F₃ (-1) 1 2 t
  have hs0 := mkB1CurveBlock_spec hF₀ hF₁ hF₂ hF₃ ht0 (-2) (-2) 1 (by omega) (-2) (-c₂)
    (Or.inr (Or.inr ⟨by omega, by omega, rfl, rfl⟩))
  have hs1 := mkB1CurveBlock_spec hF₀ hF₁ hF₂ hF₃ ht0 1 (-2) 3 (by omega) 0 (-1)
    (Or.inl ⟨by omega, by omega, rfl, rfl⟩)
  have hs2 := mkB1CurveBlock_spec hF₀ hF₁ hF₂ hF₃ ht0 2 (-1) 2 (by omega) 0 (-1)
    (Or.inl ⟨by omega, by omega, rfl, rfl⟩)
  have hs3 := mkB1CurveBlock_spec hF₀ hF₁ hF₂ hF₃ ht0 (-1) 1 1 (by omega) (-2) (-c₁ / t)
    (Or.inr (Or.inl ⟨by omega, by omega, rfl, rfl⟩))
  have hs4 := mkB1CurveBlock_spec hF₀ hF₁ hF₂ hF₃ ht0 (-1) (-2) 3 (by omega) (-1) (-c₂)
    (Or.inr (Or.inr ⟨by omega, by omega, rfl, rfl⟩))
  have hs5 := mkB1CurveBlock_spec hF₀ hF₁ hF₂ hF₃ ht0 (-1) 1 2 (by omega) (-2) (-c₁ / t)
    (Or.inr (Or.inl ⟨by omega, by omega, rfl, rfl⟩))
  have hon : ∀ i, OnB1 ι F₀ F₁ F₂ F₃ (st i) ∧ crossRatio (st i) ≠ 0 := fun i ↦ by
    fin_cases i
    · exact ⟨hs0.1, hs0.2.1⟩
    · exact ⟨hs1.1, hs1.2.1⟩
    · exact ⟨hs2.1, hs2.2.1⟩
    · exact ⟨hs3.1, hs3.2.1⟩
    · exact ⟨hs4.1, hs4.2.1⟩
    · exact ⟨hs5.1, hs5.2.1⟩
  let b0 : BlkSpec K := ⟨⟨-2, -c₂⟩, ⟨-1, -c₂ * t⟩, ⟨-2, 1⟩, ⟨-2, t⟩⟩
  let b1 : BlkSpec K := ⟨⟨0, -1⟩, ⟨0, -t⟩, ⟨1, 1⟩, ⟨-2, t⟩⟩
  let b2 : BlkSpec K := ⟨⟨0, -1⟩, ⟨-1, -t⟩, ⟨2, 1⟩, ⟨-1, t⟩⟩
  let b3 : BlkSpec K := ⟨⟨-2, -c₁ / t⟩, ⟨1, -c₁⟩, ⟨-1, 1⟩, ⟨1, t⟩⟩
  let b4 : BlkSpec K := ⟨⟨-1, -c₂⟩, ⟨1, -c₂ * t⟩, ⟨-1, 1⟩, ⟨-2, t⟩⟩
  let b5 : BlkSpec K := ⟨⟨-2, -c₁ / t⟩, ⟨2, -c₁⟩, ⟨-1, 1⟩, ⟨1, t⟩⟩
  have hb0 : BlkHasOrd (st 0) b0 := hs0.2.2
  have hb1 : BlkHasOrd (st 1) b1 := by
    refine blkHasOrd_cast hs1.2.2 rfl ?_ rfl rfl
    ext <;> simp [b1]
  have hb2 : BlkHasOrd (st 2) b2 := by
    refine blkHasOrd_cast hs2.2.2 rfl ?_ rfl rfl
    ext <;> simp [b2]
  have hb3 : BlkHasOrd (st 3) b3 := by
    refine blkHasOrd_cast hs3.2.2 rfl ?_ rfl rfl
    ext; · simp [b3]
    · simp only [b3]; field_simp [ht0]
  have hb4 : BlkHasOrd (st 4) b4 := hs4.2.2
  have hb5 : BlkHasOrd (st 5) b5 := by
    refine blkHasOrd_cast hs5.2.2 rfl ?_ rfl rfl
    ext; · simp [b5]
    · simp only [b5]; field_simp [ht0]
  have mkP : ∀ {k₁ k₂ : ℤ} {a b : K}, k₁ = k₂ → a = b → (⟨k₁, a⟩ : OrdPair K) = ⟨k₂, b⟩ := by
    rintro _ _ _ _ rfl rfl; rfl
  -- Step L0 on (0, 1, 2)
  let mdL0 : B1StepModes := ⟨.E, .L, .R, .R, .L, .L, .L, .L, .L, .L, .E, .R, .L, .L, .L, .L, .E, .L, .E⟩
  have hL0 := b1_step_ord hF₀ hF₁ hF₂ hF₃ hb0 hb1 hb2 (hon 0).1.1 (hon 1).1.1 (hon 2).1.1 mdL0
    (by
      dsimp only [B1StepCond, SumCond, opMul, opDiv, opNeg, opAdd, mdL0, b0, b1, b2]
      refine ⟨⟨rfl, ?_⟩, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, ⟨rfl, ?_⟩, by omega, by omega, by omega, by omega, by omega, ⟨rfl, ?_⟩, by omega, ⟨rfl, ?_⟩⟩
      · convert (hq3) using 1
        field_simp [hc1, hc2, ht0, h2, hq1, hq2, hq3, hq4, hq5, hq6, hq7, hq8, hq9, hq10, hq11, hq12, hq13, hq14, hq15, hq16, hq17]; all_goals (try dsimp only [q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, q15, q16, q17]); all_goals ring
      · convert (mul_ne_zero (ht0) (pow_ne_zero 2 hc2)) using 1
        field_simp [hc1, hc2, ht0, h2, hq3]; all_goals ring
      · convert (mul_ne_zero (mul_ne_zero (h2) (pow_ne_zero 4 hc2)) (pow_ne_zero 6 ht0)) using 1
        field_simp [hc1, hc2, ht0, h2, hq3]; all_goals ring
      · convert (mul_ne_zero (mul_ne_zero (h2) (pow_ne_zero 2 hc2)) (pow_ne_zero 4 ht0)) using 1
        field_simp [hc1, hc2, ht0, h2, hq3]; all_goals ring
    )
  let bL0u : BlkSpec K := ⟨⟨0, (-1) / (c₂ * t)⟩, ⟨0, (-c₁) / (2 * t * c₂ ^ 2)⟩, ⟨0, (-q3) / (t * c₂ ^ 2)⟩, ⟨-1, (c₁) / (2 * t * c₂ ^ 3)⟩⟩
  have hbL0u := by
    refine blkHasOrd_cast (s' := bL0u) hL0.2.1 ?_ ?_ ?_ ?_ <;>
      (dsimp only [b1StepSpec, opMul, opDiv, opNeg, opInv, opAdd, mdL0, b0, b1, b2, bL0u];
       refine mkP rfl ?_;
       field_simp [hc1, hc2, ht0, h2, hq1, hq2, hq3, hq4, hq5, hq6, hq7, hq8, hq9, hq10, hq11, hq12, hq13, hq14, hq15, hq16, hq17]; all_goals (try dsimp only [q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, q15, q16, q17]); all_goals ring)
  have hdL0u := blkHasOrd_det_ne_zero hbL0u (by dsimp only [bL0u]; omega)
  let bL0v : BlkSpec K := ⟨⟨-2, -(t * c₂ ^ 2)⟩, ⟨1, (-(c₁ * c₂ * t)) / 2⟩, ⟨-2, -(c₂ * t)⟩, ⟨0, (-c₁) / (2 * c₂)⟩⟩
  have hbL0v := by
    refine blkHasOrd_cast (s' := bL0v) hL0.2.2.1 ?_ ?_ ?_ ?_ <;>
      (dsimp only [b1StepSpec, opMul, opDiv, opNeg, opInv, opAdd, mdL0, b0, b1, b2, bL0v];
       refine mkP rfl ?_;
       field_simp [hc1, hc2, ht0, h2, hq1, hq2, hq3, hq4, hq5, hq6, hq7, hq8, hq9, hq10, hq11, hq12, hq13, hq14, hq15, hq16, hq17]; all_goals ring)
  have hdL0v := blkHasOrd_det_ne_zero hbL0v (by dsimp only [bL0v]; omega)
  let bL0w : BlkSpec K := ⟨⟨-1, (-(2 * t ^ 2 * c₂ ^ 3)) / c₁⟩, ⟨-2, (-(2 * c₂ ^ 3 * t ^ 3)) / c₁⟩, ⟨-1, (2 * c₂ ^ 2 * t ^ 2) / c₁⟩, ⟨-3, (-(2 * c₂ * t ^ 2)) / c₁⟩⟩
  have hbL0w := by
    refine blkHasOrd_cast (s' := bL0w) hL0.2.2.2 ?_ ?_ ?_ ?_ <;>
      (dsimp only [b1StepSpec, opMul, opDiv, opNeg, opInv, opAdd, mdL0, b0, b1, b2, bL0w];
       refine mkP rfl ?_;
       field_simp [hc1, hc2, ht0, h2, hq1, hq2, hq3, hq4, hq5, hq6, hq7, hq8, hq9, hq10, hq11, hq12, hq13, hq14, hq15, hq16, hq17]; all_goals ring)
  have hdL0w := blkHasOrd_det_ne_zero hbL0w (by dsimp only [bL0w]; omega)
  -- Step L1 on (0, 3, 4)
  let mdL1 : B1StepModes := ⟨.L, .L, .R, .R, .L, .L, .L, .L, .E, .R, .R, .R, .R, .L, .L, .E, .L, .L, .L⟩
  have hL1 := b1_step_ord hF₀ hF₁ hF₂ hF₃ hbL0u hb3 hb4 hdL0u (hon 3).1.1 (hon 4).1.1 mdL1
    (by
      dsimp only [B1StepCond, SumCond, opMul, opDiv, opNeg, opAdd, mdL1, bL0u, b3, b4]
      refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, ⟨rfl, ?_⟩, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, ⟨rfl, ?_⟩, by omega, by omega, by omega⟩
      · convert (div_ne_zero (neg_ne_zero.mpr (hc1)) (mul_ne_zero (hc2) (ht0))) using 1
        field_simp [hc1, hc2, ht0, h2, hq1, hq2, hq3, hq4, hq5, hq6, hq7, hq8, hq9, hq10, hq11, hq12, hq13, hq14, hq15, hq16, hq17]; all_goals (try dsimp only [q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, q15, q16, q17]); all_goals ring
      · convert (div_ne_zero (mul_ne_zero (pow_ne_zero 2 hc1) (hq13)) (mul_ne_zero (mul_ne_zero (h2) (ht0)) (pow_ne_zero 4 hc2))) using 1
        field_simp [hc1, hc2, ht0, h2, hq1, hq2, hq3, hq4, hq5, hq6, hq7, hq8, hq9, hq10, hq11, hq12, hq13, hq14, hq15, hq16, hq17]; all_goals (try dsimp only [q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, q15, q16, q17]); all_goals ring
    )
  let bL1u : BlkSpec K := ⟨⟨0, (-c₁) / q13⟩, ⟨1, (-c₁ ^ 2) / (c₂ ^ 2 * t ^ 2)⟩, ⟨1, (-(t * q3)) / q13⟩, ⟨1, (c₁) / (t * c₂ ^ 2)⟩⟩
  have hbL1u := by
    refine blkHasOrd_cast (s' := bL1u) hL1.2.1 ?_ ?_ ?_ ?_ <;>
      (dsimp only [b1StepSpec, opMul, opDiv, opNeg, opInv, opAdd, mdL1, bL0u, b3, b4, bL1u];
       refine mkP rfl ?_;
       field_simp [hc1, hc2, ht0, h2, hq1, hq2, hq3, hq4, hq5, hq6, hq7, hq8, hq9, hq10, hq11, hq12, hq13, hq14, hq15, hq16, hq17]; all_goals (try dsimp only [q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, q15, q16, q17]); all_goals (first | ring1 | (field_simp; rw [← neg_div, div_eq_iff (by convert hp13 using 1; ring)]; ring)))
  have hdL1u := blkHasOrd_det_ne_zero hbL1u (by dsimp only [bL1u]; omega)
  let bL1v : BlkSpec K := ⟨⟨-2, (-q13) / (c₂ * t ^ 2)⟩, ⟨2, (-(c₁ * q13)) / (c₂ * t ^ 2)⟩, ⟨-3, (-1) / c₂⟩, ⟨0, (-c₁) / c₂⟩⟩
  have hbL1v := by
    refine blkHasOrd_cast (s' := bL1v) hL1.2.2.1 ?_ ?_ ?_ ?_ <;>
      (dsimp only [b1StepSpec, opMul, opDiv, opNeg, opInv, opAdd, mdL1, bL0u, b3, b4, bL1v];
       refine mkP rfl ?_;
       field_simp [hc1, hc2, ht0, h2, hq1, hq2, hq3, hq4, hq5, hq6, hq7, hq8, hq9, hq10, hq11, hq12, hq13, hq14, hq15, hq16, hq17]; all_goals (try dsimp only [q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, q15, q16, q17]); all_goals ring)
  have hdL1v := blkHasOrd_det_ne_zero hbL1v (by dsimp only [bL1v]; omega)
  let bL1w : BlkSpec K := ⟨⟨-3, (-1) / 2⟩, ⟨1, (-(c₂ ^ 2 * t ^ 2)) / c₁⟩, ⟨-3, (1) / (2 * c₂)⟩, ⟨-1, (-(c₂ * t ^ 2)) / c₁⟩⟩
  have hbL1w := by
    refine blkHasOrd_cast (s' := bL1w) hL1.2.2.2 ?_ ?_ ?_ ?_ <;>
      (dsimp only [b1StepSpec, opMul, opDiv, opNeg, opInv, opAdd, mdL1, bL0u, b3, b4, bL1w];
       refine mkP rfl ?_;
       field_simp [hc1, hc2, ht0, h2, hq1, hq2, hq3, hq4, hq5, hq6, hq7, hq8, hq9, hq10, hq11, hq12, hq13, hq14, hq15, hq16, hq17]; all_goals (try dsimp only [q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, q15, q16, q17]); all_goals ring)
  have hdL1w := blkHasOrd_det_ne_zero hbL1w (by dsimp only [bL1w]; omega)
  -- Step L2 on (1, 3, 5)
  let mdL2 : B1StepModes := ⟨.L, .L, .R, .E, .L, .L, .L, .L, .E, .R, .E, .R, .R, .R, .L, .E, .L, .E, .E⟩
  have hL2 := b1_step_ord hF₀ hF₁ hF₂ hF₃ hbL0v hbL1v hb5 hdL0v hdL1v (hon 5).1.1 mdL2
    (by
      dsimp only [B1StepCond, SumCond, opMul, opDiv, opNeg, opAdd, mdL2, bL0v, bL1v, b5]
      refine ⟨by omega, by omega, by omega, ⟨rfl, ?_⟩, by omega, by omega, by omega, by omega, ⟨rfl, ?_⟩, by omega, by omega, by omega, by omega, ⟨rfl, ?_⟩, by omega, by omega, by omega, by omega, ⟨rfl, ?_⟩, by omega, ⟨rfl, ?_⟩, ⟨rfl, ?_⟩⟩
      · convert (div_ne_zero (mul_ne_zero (hc1) (hq5)) (mul_ne_zero (h2) (hc2))) using 1
        field_simp [hc1, hc2, ht0, h2, hq1, hq2, hq3, hq4, hq5, hq6, hq7, hq8, hq9, hq10, hq11, hq12, hq13, hq14, hq15, hq16, hq17]; all_goals (try dsimp only [q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, q15, q16, q17]); all_goals ring
      · convert (div_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero 2 hc1) (hq1)) (hq13)) (pow_ne_zero 2 ht0)) using 1
        field_simp [hc1, hc2, ht0, h2, hq1, hq2, hq3, hq4, hq5, hq6, hq7, hq8, hq9, hq10, hq11, hq12, hq13, hq14, hq15, hq16, hq17]; all_goals (try dsimp only [q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, q15, q16, q17])
      · convert (div_ne_zero (mul_ne_zero (hc2) (hq14)) (ht0)) using 1
        field_simp [hc1, hc2, ht0, h2, hq1, hq2, hq3, hq4, hq5, hq6, hq7, hq8, hq9, hq10, hq11, hq12, hq13, hq14, hq15, hq16, hq17]; all_goals (try dsimp only [q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, q15, q16, q17]); all_goals ring
      · convert (neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (1/2 : K) ≠ 0)) (ht0)) (pow_ne_zero 4 hc1)) (hq15))) using 1
        field_simp [hc1, hc2, ht0, h2, hq1, hq2, hq3, hq4, hq5, hq6, hq7, hq8, hq9, hq10, hq11, hq12, hq13, hq14, hq15, hq16, hq17]; all_goals (try dsimp only [q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, q15, q16, q17]); all_goals ring
      · convert (mul_ne_zero (mul_ne_zero ((by norm_num : (1/2 : K) ≠ 0)) (pow_ne_zero 3 hc1)) (hq9)) using 1
        field_simp [hc1, hc2, ht0, h2, hq1, hq2, hq3, hq4, hq5, hq6, hq7, hq8, hq9, hq10, hq11, hq12, hq13, hq14, hq15, hq16, hq17]; all_goals (try dsimp only [q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, q15, q16, q17]); all_goals ring
      · convert (div_ne_zero (mul_ne_zero (pow_ne_zero 3 hc1) (hq16)) (mul_ne_zero (mul_ne_zero (h2) (hc2)) (ht0))) using 1
        field_simp [hc1, hc2, ht0, h2, hq1, hq2, hq3, hq4, hq5, hq6, hq7, hq8, hq9, hq10, hq11, hq12, hq13, hq14, hq15, hq16, hq17]; all_goals (try dsimp only [q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, q15, q16, q17]); all_goals ring
    )
  let bL2u : BlkSpec K := ⟨⟨0, (-q13) / q15⟩, ⟨1, (q13) / q5⟩, ⟨0, (-(c₁ * t)) / q15⟩, ⟨0, (c₁) / (c₂ * q5)⟩⟩
  have hbL2u := by
    refine blkHasOrd_cast (s' := bL2u) hL2.2.1 ?_ ?_ ?_ ?_ <;>
      (dsimp only [b1StepSpec, opMul, opDiv, opNeg, opInv, opAdd, mdL2, bL0v, bL1v, b5, bL2u];
       refine mkP rfl ?_;
       field_simp [hc1, hc2, ht0, h2, hq1, hq2, hq3, hq4, hq5, hq6, hq7, hq8, hq9, hq10, hq11, hq12, hq13, hq14, hq15, hq16, hq17]; all_goals (try dsimp only [q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, q15, q16, q17]); all_goals (first | ring1 | (field_simp; rw [div_eq_iff] <;> (first | ring1 | (convert neg_ne_zero.mpr hp15 using 1; ring1) | (convert hp5 using 1; ring1)))))
  have hdL2u := blkHasOrd_det_ne_zero hbL2u (by dsimp only [bL2u]; omega)
  let bL2v : BlkSpec K := ⟨⟨-4, (-(c₂ * q15)) / t⟩, ⟨1, (-(c₁ * q15)) / q16⟩, ⟨-4, c₂ * t ^ 2⟩, ⟨0, (c₁ * t ^ 3) / q16⟩⟩
  have hbL2v := by
    refine blkHasOrd_cast (s' := bL2v) hL2.2.2.1 ?_ ?_ ?_ ?_ <;>
      (dsimp only [b1StepSpec, opMul, opDiv, opNeg, opInv, opAdd, mdL2, bL0v, bL1v, b5, bL2v];
       refine mkP rfl ?_;
       field_simp [hc1, hc2, ht0, h2, hq1, hq2, hq3, hq4, hq5, hq6, hq7, hq8, hq9, hq10, hq11, hq12, hq13, hq14, hq15, hq16, hq17]; all_goals (try dsimp only [q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, q15, q16, q17]); all_goals (first | ring1 | (field_simp; rw [div_eq_iff (by convert hp16 using 1; ring)]; ring)))
  have hdL2v := blkHasOrd_det_ne_zero hbL2v (by dsimp only [bL2v]; omega)
  let bL2w : BlkSpec K := ⟨⟨-2, (c₁ * q5) / (2 * t)⟩, ⟨2, (c₁ * q1 * q5) / t⟩, ⟨-1, (q5 * q16) / (2 * c₂ * t ^ 3)⟩, ⟨1, (-q16) / (c₂ * t ^ 2)⟩⟩
  have hbL2w := by
    refine blkHasOrd_cast (s' := bL2w) hL2.2.2.2 ?_ ?_ ?_ ?_ <;>
      (dsimp only [b1StepSpec, opMul, opDiv, opNeg, opInv, opAdd, mdL2, bL0v, bL1v, b5, bL2w];
       refine mkP rfl ?_;
       field_simp [hc1, hc2, ht0, h2, hq1, hq2, hq3, hq4, hq5, hq6, hq7, hq8, hq9, hq10, hq11, hq12, hq13, hq14, hq15, hq16, hq17]; all_goals (try dsimp only [q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, q15, q16, q17]); all_goals ring)
  have hdL2w := blkHasOrd_det_ne_zero hbL2w (by dsimp only [bL2w]; omega)
  -- Step L3 on (2, 4, 5)
  let mdL3 : B1StepModes := ⟨.L, .L, .R, .E, .L, .L, .L, .L, .L, .E, .R, .R, .R, .E, .L, .L, .R, .L, .R⟩
  have hL3 := b1_step_ord hF₀ hF₁ hF₂ hF₃ hbL0w hbL1w hbL2w hdL0w hdL1w hdL2w mdL3
    (by
      dsimp only [B1StepCond, SumCond, opMul, opDiv, opNeg, opAdd, mdL3, bL0w, bL1w, bL2w]
      refine ⟨by omega, by omega, by omega, ⟨rfl, ?_⟩, by omega, by omega, by omega, by omega, by omega, ⟨rfl, ?_⟩, by omega, by omega, by omega, by omega, by omega, by omega, ⟨rfl, ?_⟩, by omega, by omega, by omega, by omega, by omega⟩
      · convert (div_ne_zero (hq16) (mul_ne_zero (hc1) (ht0))) using 1
        field_simp [hc1, hc2, ht0, h2, hq1, hq2, hq3, hq4, hq5, hq6, hq7, hq8, hq9, hq10, hq11, hq12, hq13, hq14, hq15, hq16, hq17]; all_goals (try dsimp only [q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, q15, q16, q17]); all_goals ring
      · convert (div_ne_zero (neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero 3 hc2) (pow_ne_zero 3 ht0)) (hq5)) (hq8))) (hc1)) using 1
        field_simp [hc1, hc2, ht0, h2, hq1, hq2, hq3, hq4, hq5, hq6, hq7, hq8, hq9, hq10, hq11, hq12, hq13, hq14, hq15, hq16, hq17]; all_goals (try dsimp only [q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, q15, q16, q17]); all_goals ring
      · convert (div_ne_zero (neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero (hc2) (hq17)) (pow_ne_zero 2 hq16))) (mul_ne_zero (ht0) (pow_ne_zero 3 hc1))) using 1
        field_simp [hc1, hc2, ht0, h2, hq1, hq2, hq3, hq4, hq5, hq6, hq7, hq8, hq9, hq10, hq11, hq12, hq13, hq14, hq15, hq16, hq17]; all_goals (try dsimp only [q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, q15, q16, q17]); all_goals ring
    )
  let bL3u : BlkSpec K := ⟨⟨0, -1⟩, ⟨0, -(c₁ * t ^ 2)⟩, ⟨1, (-(c₁ * q5)) / (c₂ * t)⟩, ⟨0, (c₁ ^ 2 * q5) / c₂ ^ 2⟩⟩
  have hbL3u := by
    refine blkHasOrd_cast (s' := bL3u) hL3.2.1 ?_ ?_ ?_ ?_ <;>
      (dsimp only [b1StepSpec, opMul, opDiv, opNeg, opInv, opAdd, mdL3, bL0w, bL1w, bL2w, bL3u];
       refine mkP rfl ?_;
       field_simp [hc1, hc2, ht0, h2, hq1, hq2, hq3, hq4, hq5, hq6, hq7, hq8, hq9, hq10, hq11, hq12, hq13, hq14, hq15, hq16, hq17]; all_goals (try dsimp only [q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, q15, q16, q17]); all_goals ring)
  have hdL3u := blkHasOrd_det_ne_zero hbL3u (by dsimp only [bL3u]; omega)
  let bL3v : BlkSpec K := ⟨⟨-4, (-(t ^ 2 * c₂ ^ 3)) / c₁⟩, ⟨2, c₁ * q8⟩, ⟨-3, (c₂ * q16) / c₁⟩, ⟨1, (c₁ * q16) / (c₂ ^ 2 * t ^ 2)⟩⟩
  have hbL3v := by
    refine blkHasOrd_cast (s' := bL3v) hL3.2.2.1 ?_ ?_ ?_ ?_ <;>
      (dsimp only [b1StepSpec, opMul, opDiv, opNeg, opInv, opAdd, mdL3, bL0w, bL1w, bL2w, bL3v];
       refine mkP rfl ?_;
       field_simp [hc1, hc2, ht0, h2, hq1, hq2, hq3, hq4, hq5, hq6, hq7, hq8, hq9, hq10, hq11, hq12, hq13, hq14, hq15, hq16, hq17]; all_goals (try dsimp only [q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, q15, q16, q17]); all_goals ring)
  have hdL3v := blkHasOrd_det_ne_zero hbL3v (by dsimp only [bL3v]; omega)
  let bL3w : BlkSpec K := ⟨⟨-5, (-(t * c₂ ^ 3)) / c₁ ^ 2⟩, ⟨1, (-(t * q1 * c₂ ^ 3)) / c₁ ^ 2⟩, ⟨-5, (t * c₂ ^ 2) / c₁ ^ 2⟩, ⟨-1, (c₂ ^ 2 * t ^ 2) / c₁ ^ 2⟩⟩
  have hbL3w := by
    refine blkHasOrd_cast (s' := bL3w) hL3.2.2.2 ?_ ?_ ?_ ?_ <;>
      (dsimp only [b1StepSpec, opMul, opDiv, opNeg, opInv, opAdd, mdL3, bL0w, bL1w, bL2w, bL3w];
       refine mkP rfl ?_;
       field_simp [hc1, hc2, ht0, h2, hq1, hq2, hq3, hq4, hq5, hq6, hq7, hq8, hq9, hq10, hq11, hq12, hq13, hq14, hq15, hq16, hq17]; all_goals (try dsimp only [q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, q15, q16, q17]); all_goals ring)
  have hdL3w := blkHasOrd_det_ne_zero hbL3w (by dsimp only [bL3w]; omega)
  -- Step R0 on (2, 4, 5)
  let mdR0 : B1StepModes := ⟨.L, .L, .R, .L, .L, .L, .L, .L, .L, .E, .R, .E, .R, .L, .L, .L, .R, .L, .R⟩
  have hR0 := b1_step_ord hF₀ hF₁ hF₂ hF₃ hb2 hb4 hb5 (hon 2).1.1 (hon 4).1.1 (hon 5).1.1 mdR0
    (by
      dsimp only [B1StepCond, SumCond, opMul, opDiv, opNeg, opAdd, mdR0, b2, b4, b5]
      refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, ⟨rfl, ?_⟩, by omega, by omega, by omega, by omega, ⟨rfl, ?_⟩, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩
      · convert (neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero (mul_ne_zero (hc1) (hc2)) (ht0)) (hq1))) using 1
        field_simp [hc1, hc2, ht0, h2, hq1, hq2, hq3, hq4, hq5, hq6, hq7, hq8, hq9, hq10, hq11, hq12, hq13, hq14, hq15, hq16, hq17]; all_goals (try dsimp only [q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, q15, q16, q17]); all_goals ring
      · convert (neg_ne_zero.mpr (hq3)) using 1
        field_simp [hc1, hc2, ht0, h2, hq1, hq2, hq3, hq4, hq5, hq6, hq7, hq8, hq9, hq10, hq11, hq12, hq13, hq14, hq15, hq16, hq17]; all_goals (try dsimp only [q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, q15, q16, q17]); all_goals ring
    )
  let bR0u : BlkSpec K := ⟨⟨0, -1⟩, ⟨1, (c₁ * t) / c₂⟩, ⟨1, (c₁) / (c₂ * t)⟩, ⟨0, (-c₁ ^ 2) / c₂ ^ 2⟩⟩
  have hbR0u := by
    refine blkHasOrd_cast (s' := bR0u) hR0.2.1 ?_ ?_ ?_ ?_ <;>
      (dsimp only [b1StepSpec, opMul, opDiv, opNeg, opInv, opAdd, mdR0, b2, b4, b5, bR0u];
       refine mkP rfl ?_;
       field_simp [hc1, hc2, ht0, h2, hq1, hq2, hq3, hq4, hq5, hq6, hq7, hq8, hq9, hq10, hq11, hq12, hq13, hq14, hq15, hq16, hq17])
  have hdR0u := blkHasOrd_det_ne_zero hbR0u (by dsimp only [bR0u]; omega)
  let bR0v : BlkSpec K := ⟨⟨-1, -c₂⟩, ⟨3, -(c₁ * q1)⟩, ⟨0, -t⟩, ⟨1, (-(c₁ * t)) / c₂⟩⟩
  have hbR0v := by
    refine blkHasOrd_cast (s' := bR0v) hR0.2.2.1 ?_ ?_ ?_ ?_ <;>
      (dsimp only [b1StepSpec, opMul, opDiv, opNeg, opInv, opAdd, mdR0, b2, b4, b5, bR0v];
       refine mkP rfl ?_;
       field_simp [hc1, hc2, ht0, h2, hq1, hq2, hq3, hq4, hq5, hq6, hq7, hq8, hq9, hq10, hq11, hq12, hq13, hq14, hq15, hq16, hq17]; all_goals (try dsimp only [q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, q15, q16, q17]); all_goals ring)
  have hdR0v := blkHasOrd_det_ne_zero hbR0v (by dsimp only [bR0v]; omega)
  let bR0w : BlkSpec K := ⟨⟨-3, (c₂ ^ 2) / c₁⟩, ⟨0, (t * c₂ ^ 2) / c₁⟩, ⟨-3, (-c₂) / c₁⟩, ⟨-2, (-(c₂ * t)) / c₁⟩⟩
  have hbR0w := by
    refine blkHasOrd_cast (s' := bR0w) hR0.2.2.2 ?_ ?_ ?_ ?_ <;>
      (dsimp only [b1StepSpec, opMul, opDiv, opNeg, opInv, opAdd, mdR0, b2, b4, b5, bR0w];
       refine mkP rfl ?_;
       field_simp [hc1, hc2, ht0, h2, hq1, hq2, hq3, hq4, hq5, hq6, hq7, hq8, hq9, hq10, hq11, hq12, hq13, hq14, hq15, hq16, hq17])
  have hdR0w := blkHasOrd_det_ne_zero hbR0w (by dsimp only [bR0w]; omega)
  -- Step R1 on (1, 3, 5)
  let mdR1 : B1StepModes := ⟨.L, .L, .R, .L, .R, .L, .L, .L, .E, .R, .E, .R, .R, .L, .L, .E, .L, .L, .L⟩
  have hR1 := b1_step_ord hF₀ hF₁ hF₂ hF₃ hb1 hb3 hbR0w (hon 1).1.1 (hon 3).1.1 hdR0w mdR1
    (by
      dsimp only [B1StepCond, SumCond, opMul, opDiv, opNeg, opAdd, mdR1, b1, b3, bR0w]
      refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, ⟨rfl, ?_⟩, by omega, by omega, by omega, by omega, ⟨rfl, ?_⟩, by omega, by omega, by omega, by omega, ⟨rfl, ?_⟩, by omega, by omega, by omega⟩
      · convert (mul_ne_zero (hq1) (pow_ne_zero 2 hc2)) using 1
        field_simp [hc1, hc2, ht0, h2, hq1, hq2, hq3, hq4, hq5, hq6, hq7, hq8, hq9, hq10, hq11, hq12, hq13, hq14, hq15, hq16, hq17]; all_goals (try dsimp only [q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, q15, q16, q17])
      · convert (div_ne_zero (hq4) (mul_ne_zero (hc1) (ht0))) using 1
        field_simp [hc1, hc2, ht0, h2, hq1, hq2, hq3, hq4, hq5, hq6, hq7, hq8, hq9, hq10, hq11, hq12, hq13, hq14, hq15, hq16, hq17]; all_goals (try dsimp only [q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, q15, q16, q17])
      · convert (div_ne_zero (neg_ne_zero.mpr (mul_ne_zero (pow_ne_zero 3 ht0) (pow_ne_zero 4 hc2))) (hc1)) using 1
        field_simp [hc1, hc2, ht0, h2, hq1, hq2, hq3, hq4, hq5, hq6, hq7, hq8, hq9, hq10, hq11, hq12, hq13, hq14, hq15, hq16, hq17]; all_goals ring
    )
  let bR1u : BlkSpec K := ⟨⟨0, -1⟩, ⟨2, (-c₁ ^ 3) / (t ^ 2 * c₂ ^ 3)⟩, ⟨0, (-(t * c₂ ^ 2)) / c₁ ^ 2⟩, ⟨0, (-c₁) / c₂⟩⟩
  have hbR1u := by
    refine blkHasOrd_cast (s' := bR1u) hR1.2.1 ?_ ?_ ?_ ?_ <;>
      (dsimp only [b1StepSpec, opMul, opDiv, opNeg, opInv, opAdd, mdR1, b1, b3, bR0w, bR1u];
       refine mkP rfl ?_;
       field_simp [hc1, hc2, ht0, h2, hq1, hq2, hq3, hq4, hq5, hq6, hq7, hq8, hq9, hq10, hq11, hq12, hq13, hq14, hq15, hq16, hq17]; all_goals ring)
  have hdR1u := blkHasOrd_det_ne_zero hbR1u (by dsimp only [bR1u]; omega)
  let bR1v : BlkSpec K := ⟨⟨-2, (-c₁) / t⟩, ⟨2, (c₁ ^ 3) / (c₂ ^ 2 * t ^ 2)⟩, ⟨-3, (c₂ * t) / c₁⟩, ⟨0, (-c₁) / c₂⟩⟩
  have hbR1v := by
    refine blkHasOrd_cast (s' := bR1v) hR1.2.2.1 ?_ ?_ ?_ ?_ <;>
      (dsimp only [b1StepSpec, opMul, opDiv, opNeg, opInv, opAdd, mdR1, b1, b3, bR0w, bR1v];
       refine mkP rfl ?_;
       field_simp [hc1, hc2, ht0, h2, hq1, hq2, hq3, hq4, hq5, hq6, hq7, hq8, hq9, hq10, hq11, hq12, hq13, hq14, hq15, hq16, hq17]; all_goals ring)
  have hdR1v := blkHasOrd_det_ne_zero hbR1v (by dsimp only [bR1v]; omega)
  let bR1w : BlkSpec K := ⟨⟨-5, (-(t * c₂ ^ 3)) / c₁ ^ 2⟩, ⟨1, (-(t * q1 * c₂ ^ 3)) / c₁ ^ 2⟩, ⟨-5, (t * c₂ ^ 2) / c₁ ^ 2⟩, ⟨-1, (c₂ ^ 2 * t ^ 2) / c₁ ^ 2⟩⟩
  have hbR1w := by
    refine blkHasOrd_cast (s' := bR1w) hR1.2.2.2 ?_ ?_ ?_ ?_ <;>
      (dsimp only [b1StepSpec, opMul, opDiv, opNeg, opInv, opAdd, mdR1, b1, b3, bR0w, bR1w];
       refine mkP rfl ?_;
       field_simp [hc1, hc2, ht0, h2, hq1, hq2, hq3, hq4, hq5, hq6, hq7, hq8, hq9, hq10, hq11, hq12, hq13, hq14, hq15, hq16, hq17]; all_goals (try dsimp only [q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, q15, q16, q17]))
  have hdR1w := blkHasOrd_det_ne_zero hbR1w (by dsimp only [bR1w]; omega)
  -- Step R2 on (0, 3, 4)
  let mdR2 : B1StepModes := ⟨.L, .L, .R, .R, .L, .L, .L, .L, .E, .R, .R, .R, .R, .R, .L, .E, .L, .E, .E⟩
  have hR2 := b1_step_ord hF₀ hF₁ hF₂ hF₃ hb0 hbR1v hbR0v (hon 0).1.1 hdR1v hdR0v mdR2
    (by
      dsimp only [B1StepCond, SumCond, opMul, opDiv, opNeg, opAdd, mdR2, b0, bR1v, bR0v]
      refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, ⟨rfl, ?_⟩, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, ⟨rfl, ?_⟩, by omega, ⟨rfl, ?_⟩, ⟨rfl, ?_⟩⟩
      · convert (div_ne_zero (mul_ne_zero (pow_ne_zero 3 hc1) (hq8)) (mul_ne_zero (hc2) (pow_ne_zero 2 ht0))) using 1
        field_simp [hc1, hc2, ht0, h2, hq1, hq2, hq3, hq4, hq5, hq6, hq7, hq8, hq9, hq10, hq11, hq12, hq13, hq14, hq15, hq16, hq17]; all_goals (try dsimp only [q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, q15, q16, q17]); all_goals ring
      · convert (mul_ne_zero (mul_ne_zero (mul_ne_zero (hc2) (pow_ne_zero 3 hc1)) (pow_ne_zero 3 ht0)) (hq7)) using 1
        field_simp [hc1, hc2, ht0, h2, hq1, hq2, hq3, hq4, hq5, hq6, hq7, hq8, hq9, hq10, hq11, hq12, hq13, hq14, hq15, hq16, hq17]; all_goals (try dsimp only [q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, q15, q16, q17]); all_goals ring
      · convert (neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero (mul_ne_zero (hc2) (pow_ne_zero 2 hc1)) (pow_ne_zero 3 ht0)) (hq2))) using 1
        field_simp [hc1, hc2, ht0, h2, hq1, hq2, hq3, hq4, hq5, hq6, hq7, hq8, hq9, hq10, hq11, hq12, hq13, hq14, hq15, hq16, hq17]; all_goals (try dsimp only [q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, q15, q16, q17]); all_goals ring
      · convert (neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero (ht0) (pow_ne_zero 2 hc1)) (hq12))) using 1
        field_simp [hc1, hc2, ht0, h2, hq1, hq2, hq3, hq4, hq5, hq6, hq7, hq8, hq9, hq10, hq11, hq12, hq13, hq14, hq15, hq16, hq17]; all_goals (try dsimp only [q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, q15, q16, q17]); all_goals ring
    )
  let bR2u : BlkSpec K := ⟨⟨0, (c₁) / q7⟩, ⟨1, (-c₁ ^ 2) / (c₂ ^ 2 * t ^ 2)⟩, ⟨1, (-t) / q7⟩, ⟨1, (c₁) / (t * c₂ ^ 2)⟩⟩
  have hbR2u := by
    refine blkHasOrd_cast (s' := bR2u) hR2.2.1 ?_ ?_ ?_ ?_ <;>
      (dsimp only [b1StepSpec, opMul, opDiv, opNeg, opInv, opAdd, mdR2, b0, bR1v, bR0v, bR2u];
       refine mkP rfl ?_;
       field_simp [hc1, hc2, ht0, h2, hq1, hq2, hq3, hq4, hq5, hq6, hq7, hq8, hq9, hq10, hq11, hq12, hq13, hq14, hq15, hq16, hq17]; all_goals (try dsimp only [q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, q15, q16, q17]); all_goals (first | ring1 | (field_simp; (try rw [← neg_div]); rw [div_eq_iff (by convert hp7 using 1; ring)]; ring)))
  have hdR2u := blkHasOrd_det_ne_zero hbR2u (by dsimp only [bR2u]; omega)
  let bR2v : BlkSpec K := ⟨⟨-4, (c₂ * q7) / t⟩, ⟨1, (-(c₁ * q7)) / q12⟩, ⟨-4, c₂ * t ^ 2⟩, ⟨0, (-(c₁ * t ^ 3)) / q12⟩⟩
  have hbR2v := by
    refine blkHasOrd_cast (s' := bR2v) hR2.2.2.1 ?_ ?_ ?_ ?_ <;>
      (dsimp only [b1StepSpec, opMul, opDiv, opNeg, opInv, opAdd, mdR2, b0, bR1v, bR0v, bR2v];
       refine mkP rfl ?_;
       field_simp [hc1, hc2, ht0, h2, hq1, hq2, hq3, hq4, hq5, hq6, hq7, hq8, hq9, hq10, hq11, hq12, hq13, hq14, hq15, hq16, hq17]; all_goals (try dsimp only [q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, q15, q16, q17]); all_goals (first | ring1 | (field_simp; rw [div_eq_iff (by convert neg_ne_zero.mpr hp12 using 1; ring)]; ring)))
  have hdR2v := blkHasOrd_det_ne_zero hbR2v (by dsimp only [bR2v]; omega)
  let bR2w : BlkSpec K := ⟨⟨-4, (-(t ^ 2 * c₂ ^ 3)) / c₁⟩, ⟨2, c₁ * q8⟩, ⟨-3, (-(c₂ * q12)) / c₁⟩, ⟨1, (-(c₁ * q12)) / (c₂ ^ 2 * t ^ 2)⟩⟩
  have hbR2w := by
    refine blkHasOrd_cast (s' := bR2w) hR2.2.2.2 ?_ ?_ ?_ ?_ <;>
      (dsimp only [b1StepSpec, opMul, opDiv, opNeg, opInv, opAdd, mdR2, b0, bR1v, bR0v, bR2w];
       refine mkP rfl ?_;
       field_simp [hc1, hc2, ht0, h2, hq1, hq2, hq3, hq4, hq5, hq6, hq7, hq8, hq9, hq10, hq11, hq12, hq13, hq14, hq15, hq16, hq17]; all_goals (try dsimp only [q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, q15, q16, q17]); all_goals ring)
  have hdR2w := blkHasOrd_det_ne_zero hbR2w (by dsimp only [bR2w]; omega)
  -- Step R3 on (0, 1, 2)
  let mdR3 : B1StepModes := ⟨.E, .L, .R, .R, .L, .L, .L, .L, .L, .L, .R, .E, .L, .R, .L, .E, .L, .E, .E⟩
  have hR3 := b1_step_ord hF₀ hF₁ hF₂ hF₃ hbR2u hbR1u hbR0u hdR2u hdR1u hdR0u mdR3
    (by
      dsimp only [B1StepCond, SumCond, opMul, opDiv, opNeg, opAdd, mdR3, bR2u, bR1u, bR0u]
      refine ⟨⟨rfl, ?_⟩, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, ⟨rfl, ?_⟩, by omega, by omega, by omega, ⟨rfl, ?_⟩, by omega, ⟨rfl, ?_⟩, ⟨rfl, ?_⟩⟩
      · convert (div_ne_zero (neg_ne_zero.mpr (mul_ne_zero (ht0) (hq3))) (hq7)) using 1
        field_simp [hc1, hc2, ht0, h2, hq1, hq2, hq3, hq4, hq5, hq6, hq7, hq8, hq9, hq10, hq11, hq12, hq13, hq14, hq15, hq16, hq17]; all_goals (try dsimp only [q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, q15, q16, q17]); all_goals ring
      · convert (div_ne_zero (hq10) (hq7)) using 1
        field_simp [hc1, hc2, ht0, h2, hq1, hq2, hq3, hq4, hq5, hq6, hq7, hq8, hq9, hq10, hq11, hq12, hq13, hq14, hq15, hq16, hq17]; all_goals (try dsimp only [q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, q15, q16, q17]); all_goals ring
      · convert (div_ne_zero (mul_ne_zero (pow_ne_zero 6 hc1) (hq13)) (mul_ne_zero (pow_ne_zero 5 hc2) (pow_ne_zero 2 hq7))) using 1
        field_simp [hc1, hc2, ht0, h2, hq1, hq2, hq3, hq4, hq5, hq6, hq7, hq8, hq9, hq10, hq11, hq12, hq13, hq14, hq15, hq16, hq17]; all_goals (try dsimp only [q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, q15, q16, q17]); all_goals ring
      · convert (div_ne_zero (neg_ne_zero.mpr (mul_ne_zero (pow_ne_zero 4 hc1) (hq11))) (mul_ne_zero (mul_ne_zero (ht0) (pow_ne_zero 5 hc2)) (hq7))) using 1
        field_simp [hc1, hc2, ht0, h2, hq1, hq2, hq3, hq4, hq5, hq6, hq7, hq8, hq9, hq10, hq11, hq12, hq13, hq14, hq15, hq16, hq17]; all_goals (try dsimp only [q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, q15, q16, q17]); all_goals ring
      · convert (div_ne_zero (neg_ne_zero.mpr (mul_ne_zero (pow_ne_zero 4 hc1) (hq6))) (mul_ne_zero (pow_ne_zero 4 hc2) (hq7))) using 1
        field_simp [hc1, hc2, ht0, h2, hq1, hq2, hq3, hq4, hq5, hq6, hq7, hq8, hq9, hq10, hq11, hq12, hq13, hq14, hq15, hq16, hq17]; all_goals (try dsimp only [q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, q15, q16, q17]); all_goals ring
    )
  let bR3u : BlkSpec K := ⟨⟨0, (-c₁) / q13⟩, ⟨1, (-c₁ ^ 2) / (c₂ ^ 2 * t ^ 2)⟩, ⟨1, (-(t * q3)) / q13⟩, ⟨1, (c₁) / (t * c₂ ^ 2)⟩⟩
  have hbR3u := by
    refine blkHasOrd_cast (s' := bR3u) hR3.2.1 ?_ ?_ ?_ ?_ <;>
      (dsimp only [b1StepSpec, opMul, opDiv, opNeg, opInv, opAdd, mdR3, bR2u, bR1u, bR0u, bR3u];
       refine mkP rfl ?_;
       field_simp [hc1, hc2, ht0, h2, hq1, hq2, hq3, hq4, hq5, hq6, hq7, hq8, hq9, hq10, hq11, hq12, hq13, hq14, hq15, hq16, hq17]; all_goals (try dsimp only [q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, q15, q16, q17]); all_goals (first | ring1 | (field_simp; (try rw [← neg_div]); rw [div_eq_iff (by convert hp13 using 1; ring)]; ring)))
  have hdR3u := blkHasOrd_det_ne_zero hbR3u (by dsimp only [bR3u]; omega)
  let bR3v : BlkSpec K := ⟨⟨0, (q13) / q7⟩, ⟨1, (-(c₁ * q13)) / q6⟩, ⟨0, (c₁ * t) / q7⟩, ⟨0, (-c₁ ^ 2) / (c₂ * q6)⟩⟩
  have hbR3v := by
    refine blkHasOrd_cast (s' := bR3v) hR3.2.2.1 ?_ ?_ ?_ ?_ <;>
      (dsimp only [b1StepSpec, opMul, opDiv, opNeg, opInv, opAdd, mdR3, bR2u, bR1u, bR0u, bR3v];
       refine mkP rfl ?_;
       field_simp [hc1, hc2, ht0, h2, hq1, hq2, hq3, hq4, hq5, hq6, hq7, hq8, hq9, hq10, hq11, hq12, hq13, hq14, hq15, hq16, hq17]; all_goals (try dsimp only [q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, q15, q16, q17]); all_goals (first | ring1 | (field_simp; rw [div_eq_iff (by convert neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero ht0 hc2) hp6) using 1; ring)]; ring)))
  have hdR3v := blkHasOrd_det_ne_zero hbR3v (by dsimp only [bR3v]; omega)
  let bR3w : BlkSpec K := ⟨⟨0, -1⟩, ⟨0, -(c₁ * t ^ 2)⟩, ⟨1, (q6) / (c₂ * t)⟩, ⟨0, (-(c₁ * q6)) / c₂ ^ 2⟩⟩
  have hbR3w := by
    refine blkHasOrd_cast (s' := bR3w) hR3.2.2.2 ?_ ?_ ?_ ?_ <;>
      (dsimp only [b1StepSpec, opMul, opDiv, opNeg, opInv, opAdd, mdR3, bR2u, bR1u, bR0u, bR3w];
       refine mkP rfl ?_;
       field_simp [hc1, hc2, ht0, h2, hq1, hq2, hq3, hq4, hq5, hq6, hq7, hq8, hq9, hq10, hq11, hq12, hq13, hq14, hq15, hq16, hq17]; all_goals (try dsimp only [q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, q15, q16, q17]); all_goals ring)
  have hdR3w := blkHasOrd_det_ne_zero hbR3w (by dsimp only [bR3w]; omega)
  have hPD : PathsDomain R (B1DomainNZ F₀ F₁ F₂ F₃) st :=
    pathsDomain_b1_of_steps
      (by simpa [readTriple] using hL0.1)
      (by simpa [step₁₂₃, onTriple, readTriple, Function.update_apply] using hL1.1)
      (by simpa [step₁₂₃, step₁₂₄, onTriple, readTriple, Function.update_apply] using hL2.1)
      (by simpa [step₁₂₃, step₁₂₄, step₁₃₄, onTriple, readTriple, Function.update_apply] using hL3.1)
      (by simpa [readTriple] using hR0.1)
      (by simpa [step₂₃₄, onTriple, readTriple, Function.update_apply] using hR1.1)
      (by simpa [step₂₃₄, step₁₃₄, onTriple, readTriple, Function.update_apply] using hR2.1)
      (by simpa [step₂₃₄, step₁₃₄, step₁₂₄, onTriple, readTriple, Function.update_apply] using hR3.1)
  refine ⟨st, hon, hPD, 1, 0, 1, ?_⟩
  -- Compare slot 1: leftPath R st 1 = outL2.1 (bL2u), rightPath R st 1 = outR3.2.1 (bR3v)
  have hL1_blk : BlkHasOrd (leftPath R st 1) bL2u := by
    simpa [R, ι, leftPath, step₁₂₃, step₁₂₄, step₁₃₄, step₂₃₄, onTriple, readTriple,
      Function.update_apply] using hbL2u
  have hR1_blk : BlkHasOrd (rightPath R st 1) bR3v := by
    simpa [R, ι, rightPath, step₁₂₃, step₁₂₄, step₁₃₄, step₂₃₄, onTriple, readTriple,
      Function.update_apply] using hbR3v
  have h1 := hasOrdVal_mul hR1_blk.2.1 hL1_blk.1
  have h2_ := hasOrdVal_mul hR1_blk.1 hL1_blk.2.1
  dsimp only [bL2u, bR3v] at h1 h2_
  refine hasOrdVal_ne_of_val_ne h1 h2_ ?_
  intro heq
  have hdiff : ((-(c₁ * q13)) / q6) * ((-q13) / q15) - ((q13) / q7) * ((q13) / q5) =
      (-(c₂ * t ^ 2 * (c₁ + c₂) * q13 ^ 2 * q14)) / (q7 * q6 * q5 * q15) := by
    field_simp [hq5, hq6, hq7, hq15]
    dsimp only [q5, q6, q7, q13, q14, q15]
    ring
  have hnz : (-(c₂ * t ^ 2 * (c₁ + c₂) * q13 ^ 2 * q14)) / (q7 * q6 * q5 * q15) ≠ 0 :=
    div_ne_zero
      (neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero hc2 (pow_ne_zero 2 ht0)) hsum)
        (pow_ne_zero 2 hq13)) hq14))
      (mul_ne_zero (mul_ne_zero (mul_ne_zero hq7 hq6) hq5) hq15)
  rw [← hdiff, sub_eq_zero.mpr heq] at hnz
  exact hnz rfl

set_option maxHeartbeats 1200000 in
/-- **Equal-Valuation Case B (`c₁ + c₂ = 0`, normalized `v = 0, c₀ = c₃ = 1`, so `c₂ = -c₁`):**
Using profile `[(-1,1),(2,1),(2,-2),(-1,-2),(1,-1),(-1,-1)]`, `ms = [3,1,2,3,3,3]`,
`D = [s*t, s*t, t, s*t, s*t, t]` with `s = if c₁ = 1 then 2 else 1` and generic `t ∈ Kˣ`
avoiding 7 tiny polynomials of degree ≤ 2, slot 2 fails `PGL₂`-TE (`1 + 1 = 2 ≠ 0`)! -/
private theorem classB1_eqVal_caseB_norm {F₀ F₁ F₂ F₃ : RatFunc K} {c₁ : K}
    (hF₀ : HasOrdVal F₀ 0 1) (hF₁ : HasOrdVal F₁ 0 c₁)
    (hF₂ : HasOrdVal F₂ 0 (-c₁)) (hF₃ : HasOrdVal F₃ 0 1) :
    let ι := RatFunc.C.comp (RingHom.id K)
    let R := localMapB1 ι F₀ F₁ F₂ F₃
    ∃ st : State (Matrix (Fin 2) (Fin 2) (RatFunc K)),
      (∀ i, OnB1 ι F₀ F₁ F₂ F₃ (st i) ∧ crossRatio (st i) ≠ 0) ∧
      PathsDomain R (B1DomainNZ F₀ F₁ F₂ F₃) st ∧
      ∃ (slot : Fin 6) (r c : Fin 2),
        rightPath R st slot r c * leftPath R st slot 0 0 ≠
        rightPath R st slot 0 0 * leftPath R st slot r c := by
  classical
  have hc1 : c₁ ≠ 0 := hF₁.1
  have h2 : (2 : K) ≠ 0 := two_ne_zero
  set s : K := if c₁ = 1 then 2 else 1
  have hs0 : s ≠ 0 := by dsimp [s]; split_ifs <;> norm_num
  have hr1 : s + 1 ≠ 0 := by dsimp [s]; split_ifs <;> norm_num
  have hr2 : c₁ - s ≠ 0 := by
    dsimp [s]; split_ifs with h
    · rw [h]; norm_num
    · exact sub_ne_zero.mpr h
  -- The 7 bad polynomials in `t` (degree ≤ 2, every one has constant term ±1 or c₁!)
  let p3 : Polynomial K := Polynomial.C c₁ * Polynomial.X - 1
  let p4 : Polynomial K := Polynomial.C c₁ * Polynomial.X + 1
  let p5 : Polynomial K := Polynomial.C s * Polynomial.X + Polynomial.C c₁
  let p6 : Polynomial K := Polynomial.C (c₁ * s) * Polynomial.X + 1
  let p7 : Polynomial K := Polynomial.C (c₁ * s ^ 2) * Polynomial.X + 1
  let p8 : Polynomial K := Polynomial.C (c₁ ^ 2 * s) * Polynomial.X ^ 2 + 1
  let p9 : Polynomial K := Polynomial.C (c₁ ^ 2 * s) * Polynomial.X ^ 2 - 1
  let ps : List (Polynomial K) := [p3, p4, p5, p6, p7, p8, p9]
  have hps : ∀ p ∈ ps, p ≠ 0 := by
    intro p hp
    simp only [ps, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact poly_ne_zero_of_coeff 0 (by simp [p3])
    · exact poly_ne_zero_of_coeff 0 (by simp [p4])
    · exact poly_ne_zero_of_coeff 0 (by simp [p5, hc1])
    · exact poly_ne_zero_of_coeff 0 (by simp [p6])
    · exact poly_ne_zero_of_coeff 0 (by simp [p7])
    · exact poly_ne_zero_of_coeff 0 (by simp [p8])
    · exact poly_ne_zero_of_coeff 0 (by simp [p9])
  obtain ⟨t, ht0, hte⟩ := exists_ne_zero_eval_ne_zero ps hps
  set r1 := s + 1
  set r2 := c₁ - s
  set r3 := c₁ * t - 1
  set r4 := c₁ * t + 1
  set r5 := c₁ + s * t
  set r6 := c₁ * s * t + 1
  set r7 := c₁ * s ^ 2 * t + 1
  set r8 := c₁ ^ 2 * s * t ^ 2 + 1
  set r9 := c₁ ^ 2 * s * t ^ 2 - 1
  have hr3 : r3 ≠ 0 := by simpa [p3, r3] using hte p3 (by simp [ps])
  have hr4 : r4 ≠ 0 := by simpa [p4, r4] using hte p4 (by simp [ps])
  have hr5 : r5 ≠ 0 := by
    have h := hte p5 (by simp [ps]); simp [p5] at h; convert h using 1; dsimp [r5]; ring
  have hr6 : r6 ≠ 0 := by simpa [p6, r6] using hte p6 (by simp [ps])
  have hr7 : r7 ≠ 0 := by simpa [p7, r7] using hte p7 (by simp [ps])
  have hr8 : r8 ≠ 0 := by simpa [p8, r8] using hte p8 (by simp [ps])
  have hr9 : r9 ≠ 0 := by simpa [p9, r9] using hte p9 (by simp [ps])
  have hst0 : s * t ≠ 0 := mul_ne_zero hs0 ht0
  set ι := RatFunc.C.comp (RingHom.id K)
  set R := localMapB1 ι F₀ F₁ F₂ F₃
  let st : State (Matrix (Fin 2) (Fin 2) (RatFunc K)) := fun i ↦
    match i with
    | 0 => mkB1CurveBlock F₀ F₁ F₂ F₃ (-1) 1 3 (s * t)
    | 1 => mkB1CurveBlock F₀ F₁ F₂ F₃ 2 1 1 (s * t)
    | 2 => mkB1CurveBlock F₀ F₁ F₂ F₃ 2 (-2) 2 t
    | 3 => mkB1CurveBlock F₀ F₁ F₂ F₃ (-1) (-2) 3 (s * t)
    | 4 => mkB1CurveBlock F₀ F₁ F₂ F₃ 1 (-1) 3 (s * t)
    | 5 => mkB1CurveBlock F₀ F₁ F₂ F₃ (-1) (-1) 3 t
  have hs0_ := mkB1CurveBlock_spec hF₀ hF₁ hF₂ hF₃ hst0 (-1) 1 3 (by omega) (-2) (-c₁ / (s * t))
    (Or.inr (Or.inl ⟨by omega, by omega, rfl, rfl⟩))
  have hs1_ := mkB1CurveBlock_spec hF₀ hF₁ hF₂ hF₃ hst0 2 1 1 (by omega) 0 (-1)
    (Or.inl ⟨by omega, by omega, rfl, rfl⟩)
  have hs2_ := mkB1CurveBlock_spec hF₀ hF₁ hF₂ hF₃ ht0 2 (-2) 2 (by omega) 0 (-1)
    (Or.inl ⟨by omega, by omega, rfl, rfl⟩)
  have hs3_ := mkB1CurveBlock_spec hF₀ hF₁ hF₂ hF₃ hst0 (-1) (-2) 3 (by omega) (-1) c₁
    (Or.inr (Or.inr ⟨by omega, by omega, rfl, by ring⟩))
  have hs4_ := mkB1CurveBlock_spec hF₀ hF₁ hF₂ hF₃ hst0 1 (-1) 3 (by omega) 0 (-1)
    (Or.inl ⟨by omega, by omega, rfl, rfl⟩)
  have hs5_ := mkB1CurveBlock_spec hF₀ hF₁ hF₂ hF₃ ht0 (-1) (-1) 3 (by omega) (-1) c₁
    (Or.inr (Or.inr ⟨by omega, by omega, rfl, by ring⟩))
  have hon : ∀ i, OnB1 ι F₀ F₁ F₂ F₃ (st i) ∧ crossRatio (st i) ≠ 0 := fun i ↦ by
    fin_cases i
    · exact ⟨hs0_.1, hs0_.2.1⟩
    · exact ⟨hs1_.1, hs1_.2.1⟩
    · exact ⟨hs2_.1, hs2_.2.1⟩
    · exact ⟨hs3_.1, hs3_.2.1⟩
    · exact ⟨hs4_.1, hs4_.2.1⟩
    · exact ⟨hs5_.1, hs5_.2.1⟩
  let b0 : BlkSpec K := ⟨⟨-2, -c₁ / (s * t)⟩, ⟨3, -c₁⟩, ⟨-1, 1⟩, ⟨1, s * t⟩⟩
  let b1 : BlkSpec K := ⟨⟨0, -1⟩, ⟨0, -(s * t)⟩, ⟨2, 1⟩, ⟨1, s * t⟩⟩
  let b2 : BlkSpec K := ⟨⟨0, -1⟩, ⟨-2, -t⟩, ⟨2, 1⟩, ⟨-2, t⟩⟩
  let b3 : BlkSpec K := ⟨⟨-1, c₁⟩, ⟨1, c₁ * s * t⟩, ⟨-1, 1⟩, ⟨-2, s * t⟩⟩
  let b4 : BlkSpec K := ⟨⟨0, -1⟩, ⟨1, -(s * t)⟩, ⟨1, 1⟩, ⟨-1, s * t⟩⟩
  let b5 : BlkSpec K := ⟨⟨-1, c₁⟩, ⟨2, c₁ * t⟩, ⟨-1, 1⟩, ⟨-1, t⟩⟩
  have hb0 : BlkHasOrd (st 0) b0 := by
    refine blkHasOrd_cast hs0_.2.2 rfl ?_ rfl rfl
    ext; · simp [b0]
    · simp only [b0]; field_simp [hs0, ht0]
  have hb1 : BlkHasOrd (st 1) b1 := by
    refine blkHasOrd_cast hs1_.2.2 rfl ?_ rfl rfl
    ext <;> simp [b1]
  have hb2 : BlkHasOrd (st 2) b2 := by
    refine blkHasOrd_cast hs2_.2.2 rfl ?_ rfl rfl
    ext <;> simp [b2]
  have hb3 : BlkHasOrd (st 3) b3 := by
    refine blkHasOrd_cast hs3_.2.2 rfl ?_ rfl rfl
    ext
    · simp [b3]
    · simp [b3]; ring
  have hb4 : BlkHasOrd (st 4) b4 := by
    refine blkHasOrd_cast hs4_.2.2 rfl ?_ rfl rfl
    ext <;> simp [b4]
  have hb5 : BlkHasOrd (st 5) b5 := by
    refine blkHasOrd_cast hs5_.2.2 rfl ?_ rfl rfl
    ext <;> simp [b5]
  have mkP : ∀ {k₁ k₂ : ℤ} {a b : K}, k₁ = k₂ → a = b → (⟨k₁, a⟩ : OrdPair K) = ⟨k₂, b⟩ := by
    rintro _ _ _ _ rfl rfl; rfl
  -- Step L0 on (0, 1, 2)
  let mdL0 : B1StepModes := ⟨.R, .L, .R, .E, .L, .L, .L, .L, .L, .R, .E, .R, .L, .R, .L, .R, .L, .R, .L⟩
  have hL0 := b1_step_ord hF₀ hF₁ hF₂ hF₃ hb0 hb1 hb2 (hon 0).1.1 (hon 1).1.1 (hon 2).1.1 mdL0
    (by
      dsimp only [B1StepCond, SumCond, opMul, opDiv, opNeg, opAdd, mdL0, b0, b1, b2]
      refine ⟨by omega, by omega, by omega, ⟨rfl, ?_⟩, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, ⟨rfl, ?_⟩, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩
      · convert (neg_ne_zero.mpr (mul_ne_zero (ht0) (hr2))) using 1
        field_simp [hc1, hs0, ht0, h2, hr1, hr2, hr3, hr4, hr5, hr6, hr7, hr8, hr9]; all_goals (try dsimp only [r1, r2, r3, r4, r5, r6, r7, r8, r9]); all_goals ring
      · convert (div_ne_zero (neg_ne_zero.mpr (mul_ne_zero (hc1) (hr3))) (mul_ne_zero (hs0) (ht0))) using 1
        field_simp [hc1, hs0, ht0, h2, hr1, hr2, hr3, hr4, hr5, hr6, hr7, hr8, hr9]; all_goals (try dsimp only [r1, r2, r3, r4, r5, r6, r7, r8, r9]); all_goals ring
    )
  let bL0u : BlkSpec K := ⟨⟨1, (-s) / c₁⟩, ⟨3, -c₁⟩, ⟨1, (-(s * t)) / c₁⟩, ⟨1, s * t⟩⟩
  have hbL0u := by
    refine blkHasOrd_cast (s' := bL0u) hL0.2.1 ?_ ?_ ?_ ?_ <;>
      (dsimp only [b1StepSpec, opMul, opDiv, opNeg, opInv, opAdd, mdL0, b0, b1, b2, bL0u];
       refine mkP rfl ?_;
       field_simp [hc1, hs0, ht0, h2, hr1, hr2, hr3, hr4, hr5, hr6, hr7, hr8, hr9])
  have hdL0u := blkHasOrd_det_ne_zero hbL0u (by dsimp only [bL0u]; omega)
  let bL0v : BlkSpec K := ⟨⟨-3, (-c₁ ^ 2) / (t * s ^ 2)⟩, ⟨1, -c₁⟩, ⟨-2, (-c₁) / s⟩, ⟨1, -(s * t)⟩⟩
  have hbL0v := by
    refine blkHasOrd_cast (s' := bL0v) hL0.2.2.1 ?_ ?_ ?_ ?_ <;>
      (dsimp only [b1StepSpec, opMul, opDiv, opNeg, opInv, opAdd, mdL0, b0, b1, b2, bL0v];
       refine mkP rfl ?_;
       field_simp [hc1, hs0, ht0, h2, hr1, hr2, hr3, hr4, hr5, hr6, hr7, hr8, hr9])
  have hdL0v := blkHasOrd_det_ne_zero hbL0v (by dsimp only [bL0v]; omega)
  let bL0w : BlkSpec K := ⟨⟨0, -1⟩, ⟨-2, -t⟩, ⟨2, (r2) / s⟩, ⟨-2, -t⟩⟩
  have hbL0w := by
    refine blkHasOrd_cast (s' := bL0w) hL0.2.2.2 ?_ ?_ ?_ ?_ <;>
      (dsimp only [b1StepSpec, opMul, opDiv, opNeg, opInv, opAdd, mdL0, b0, b1, b2, bL0w];
       refine mkP rfl ?_;
       field_simp [hc1, hs0, ht0, h2, hr1, hr2, hr3, hr4, hr5, hr6, hr7, hr8, hr9]; all_goals (try dsimp only [r1, r2, r3, r4, r5, r6, r7, r8, r9]); all_goals ring)
  have hdL0w := blkHasOrd_det_ne_zero hbL0w (by dsimp only [bL0w]; omega)
  -- Step L1 on (0, 3, 4)
  let mdL1 : B1StepModes := ⟨.E, .L, .R, .R, .L, .L, .L, .L, .L, .L, .R, .R, .L, .R, .L, .E, .L, .L, .L⟩
  have hL1 := b1_step_ord hF₀ hF₁ hF₂ hF₃ hbL0u hb3 hb4 hdL0u (hon 3).1.1 (hon 4).1.1 mdL1
    (by
      dsimp only [B1StepCond, SumCond, opMul, opDiv, opNeg, opAdd, mdL1, bL0u, b3, b4]
      refine ⟨⟨rfl, ?_⟩, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, ⟨rfl, ?_⟩, by omega, by omega, by omega⟩
      · convert (div_ne_zero (mul_ne_zero (mul_ne_zero (hs0) (ht0)) (hr1)) (hc1)) using 1
        field_simp [hc1, hs0, ht0, h2, hr1, hr2, hr3, hr4, hr5, hr6, hr7, hr8, hr9]; all_goals (try dsimp only [r1, r2, r3, r4, r5, r6, r7, r8, r9]); all_goals ring
      · convert (mul_ne_zero (pow_ne_zero 4 ht0) (pow_ne_zero 5 hs0)) using 1
        field_simp [hc1, hs0, ht0, h2, hr1, hr2, hr3, hr4, hr5, hr6, hr7, hr8, hr9]; all_goals ring
    )
  let bL1u : BlkSpec K := ⟨⟨0, s⟩, ⟨2, c₁ ^ 2⟩, ⟨1, (-(s * t * r1)) / c₁⟩, ⟨1, s * t⟩⟩
  have hbL1u := by
    refine blkHasOrd_cast (s' := bL1u) hL1.2.1 ?_ ?_ ?_ ?_ <;>
      (dsimp only [b1StepSpec, opMul, opDiv, opNeg, opInv, opAdd, mdL1, bL0u, b3, b4, bL1u];
       refine mkP rfl ?_;
       field_simp [hc1, hs0, ht0, h2, hr1, hr2, hr3, hr4, hr5, hr6, hr7, hr8, hr9]; all_goals (try dsimp only [r1, r2, r3, r4, r5, r6, r7, r8, r9]); all_goals ring)
  have hdL1u := blkHasOrd_det_ne_zero hbL1u (by dsimp only [bL1u]; omega)
  let bL1v : BlkSpec K := ⟨⟨0, -1⟩, ⟨3, (c₁ ^ 2) / (t * s ^ 2)⟩, ⟨-1, (-(t * s ^ 2)) / c₁⟩, ⟨0, 1⟩⟩
  have hbL1v := by
    refine blkHasOrd_cast (s' := bL1v) hL1.2.2.1 ?_ ?_ ?_ ?_ <;>
      (dsimp only [b1StepSpec, opMul, opDiv, opNeg, opInv, opAdd, mdL1, bL0u, b3, b4, bL1v];
       refine mkP rfl ?_;
       field_simp [hc1, hs0, ht0, h2, hr1, hr2, hr3, hr4, hr5, hr6, hr7, hr8, hr9]; all_goals ring)
  have hdL1v := blkHasOrd_det_ne_zero hbL1v (by dsimp only [bL1v]; omega)
  let bL1w : BlkSpec K := ⟨⟨0, -1⟩, ⟨-2, -(s * t)⟩, ⟨1, -(c₁ * s * t)⟩, ⟨-3, s ^ 2 * t ^ 2⟩⟩
  have hbL1w := by
    refine blkHasOrd_cast (s' := bL1w) hL1.2.2.2 ?_ ?_ ?_ ?_ <;>
      (dsimp only [b1StepSpec, opMul, opDiv, opNeg, opInv, opAdd, mdL1, bL0u, b3, b4, bL1w];
       refine mkP rfl ?_;
       field_simp [hc1, hs0, ht0, h2, hr1, hr2, hr3, hr4, hr5, hr6, hr7, hr8, hr9])
  have hdL1w := blkHasOrd_det_ne_zero hbL1w (by dsimp only [bL1w]; omega)
  -- Step L2 on (1, 3, 5)
  let mdL2 : B1StepModes := ⟨.L, .L, .R, .R, .L, .L, .L, .L, .L, .E, .E, .R, .E, .L, .L, .R, .L, .L, .L⟩
  have hL2 := b1_step_ord hF₀ hF₁ hF₂ hF₃ hbL0v hbL1v hb5 hdL0v hdL1v (hon 5).1.1 mdL2
    (by
      dsimp only [B1StepCond, SumCond, opMul, opDiv, opNeg, opAdd, mdL2, bL0v, bL1v, b5]
      refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, ⟨rfl, ?_⟩, by omega, by omega, by omega, ⟨rfl, ?_⟩, by omega, ⟨rfl, ?_⟩, by omega, by omega, by omega, by omega, by omega, by omega⟩
      · convert (div_ne_zero (mul_ne_zero (pow_ne_zero 2 hc1) (hr5)) (hs0)) using 1
        field_simp [hc1, hs0, ht0, h2, hr1, hr2, hr3, hr4, hr5, hr6, hr7, hr8, hr9]; all_goals (try dsimp only [r1, r2, r3, r4, r5, r6, r7, r8, r9]); all_goals ring
      · convert (div_ne_zero (mul_ne_zero (pow_ne_zero 2 hc1) (hr6)) (mul_ne_zero (ht0) (pow_ne_zero 2 hs0))) using 1
        field_simp [hc1, hs0, ht0, h2, hr1, hr2, hr3, hr4, hr5, hr6, hr7, hr8, hr9]; all_goals (try dsimp only [r1, r2, r3, r4, r5, r6, r7, r8, r9])
      · convert (mul_ne_zero (ht0) (hr7)) using 1
        field_simp [hc1, hs0, ht0, h2, hr1, hr2, hr3, hr4, hr5, hr6, hr7, hr8, hr9]; all_goals (try dsimp only [r1, r2, r3, r4, r5, r6, r7, r8, r9]); all_goals ring
    )
  let bL2u : BlkSpec K := ⟨⟨1, (-1) / (c₁ * s ^ 2 * t ^ 2)⟩, ⟨2, (1) / (s ^ 2 * t ^ 2)⟩, ⟨1, (1) / (c₁ * s * t)⟩, ⟨1, (-1) / (s * t)⟩⟩
  have hbL2u := by
    refine blkHasOrd_cast (s' := bL2u) hL2.2.1 ?_ ?_ ?_ ?_ <;>
      (dsimp only [b1StepSpec, opMul, opDiv, opNeg, opInv, opAdd, mdL2, bL0v, bL1v, b5, bL2u];
       refine mkP rfl ?_;
       field_simp [hc1, hs0, ht0, h2, hr1, hr2, hr3, hr4, hr5, hr6, hr7, hr8, hr9])
  have hdL2u := blkHasOrd_det_ne_zero hbL2u (by dsimp only [bL2u]; omega)
  let bL2v : BlkSpec K := ⟨⟨-4, -(t * c₁ ^ 3)⟩, ⟨3, -(c₁ ^ 2 * r5)⟩, ⟨-5, c₁ * t⟩, ⟨0, 1⟩⟩
  have hbL2v := by
    refine blkHasOrd_cast (s' := bL2v) hL2.2.2.1 ?_ ?_ ?_ ?_ <;>
      (dsimp only [b1StepSpec, opMul, opDiv, opNeg, opInv, opAdd, mdL2, bL0v, bL1v, b5, bL2v];
       refine mkP rfl ?_;
       field_simp [hc1, hs0, ht0, h2, hr1, hr2, hr3, hr4, hr5, hr6, hr7, hr8, hr9]; all_goals (try dsimp only [r1, r2, r3, r4, r5, r6, r7, r8, r9]); all_goals ring)
  have hdL2v := blkHasOrd_det_ne_zero hbL2v (by dsimp only [bL2v]; omega)
  let bL2w : BlkSpec K := ⟨⟨-1, c₁ * s ^ 2 * t ^ 2⟩, ⟨1, -(c₁ * s * t ^ 2)⟩, ⟨-1, s ^ 2 * t ^ 2⟩, ⟨-1, t⟩⟩
  have hbL2w := by
    refine blkHasOrd_cast (s' := bL2w) hL2.2.2.2 ?_ ?_ ?_ ?_ <;>
      (dsimp only [b1StepSpec, opMul, opDiv, opNeg, opInv, opAdd, mdL2, bL0v, bL1v, b5, bL2w];
       refine mkP rfl ?_;
       field_simp [hc1, hs0, ht0, h2, hr1, hr2, hr3, hr4, hr5, hr6, hr7, hr8, hr9])
  have hdL2w := blkHasOrd_det_ne_zero hbL2w (by dsimp only [bL2w]; omega)
  -- Step L3 on (2, 4, 5)
  let mdL3 : B1StepModes := ⟨.L, .L, .R, .L, .L, .L, .L, .L, .L, .R, .R, .E, .L, .L, .L, .L, .E, .L, .E⟩
  have hL3 := b1_step_ord hF₀ hF₁ hF₂ hF₃ hbL0w hbL1w hbL2w hdL0w hdL1w hdL2w mdL3
    (by
      dsimp only [B1StepCond, SumCond, opMul, opDiv, opNeg, opAdd, mdL3, bL0w, bL1w, bL2w]
      refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, ⟨rfl, ?_⟩, by omega, by omega, by omega, by omega, ⟨rfl, ?_⟩, by omega, ⟨rfl, ?_⟩⟩
      · convert (neg_ne_zero.mpr (hr9)) using 1
        field_simp [hc1, hs0, ht0, h2, hr1, hr2, hr3, hr4, hr5, hr6, hr7, hr8, hr9]; all_goals (try dsimp only [r1, r2, r3, r4, r5, r6, r7, r8, r9]); all_goals ring
      · convert (neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero (pow_ne_zero 4 hc1) (pow_ne_zero 7 hs0)) (pow_ne_zero 11 ht0))) using 1
        field_simp [hc1, hs0, ht0, h2, hr1, hr2, hr3, hr4, hr5, hr6, hr7, hr8, hr9]; all_goals ring
      · convert (mul_ne_zero (mul_ne_zero (pow_ne_zero 3 hc1) (pow_ne_zero 5 hs0)) (pow_ne_zero 8 ht0)) using 1
        field_simp [hc1, hs0, ht0, h2, hr1, hr2, hr3, hr4, hr5, hr6, hr7, hr8, hr9]; all_goals ring
    )
  let bL3u : BlkSpec K := ⟨⟨0, -1⟩, ⟨1, (-1) / (c₁ * s ^ 2 * t ^ 2)⟩, ⟨1, -(c₁ * s * t ^ 2 * r2)⟩, ⟨0, 1⟩⟩
  have hbL3u := by
    refine blkHasOrd_cast (s' := bL3u) hL3.2.1 ?_ ?_ ?_ ?_ <;>
      (dsimp only [b1StepSpec, opMul, opDiv, opNeg, opInv, opAdd, mdL3, bL0w, bL1w, bL2w, bL3u];
       refine mkP rfl ?_;
       field_simp [hc1, hs0, ht0, h2, hr1, hr2, hr3, hr4, hr5, hr6, hr7, hr8, hr9]; all_goals ring)
  have hdL3u := blkHasOrd_det_ne_zero hbL3u (by dsimp only [bL3u]; omega)
  let bL3v : BlkSpec K := ⟨⟨0, -1⟩, ⟨2, (1) / (s * t ^ 2)⟩, ⟨0, c₁ * s * t ^ 2⟩, ⟨0, 1⟩⟩
  have hbL3v := by
    refine blkHasOrd_cast (s' := bL3v) hL3.2.2.1 ?_ ?_ ?_ ?_ <;>
      (dsimp only [b1StepSpec, opMul, opDiv, opNeg, opInv, opAdd, mdL3, bL0w, bL1w, bL2w, bL3v];
       refine mkP rfl ?_;
       field_simp [hc1, hs0, ht0, h2, hr1, hr2, hr3, hr4, hr5, hr6, hr7, hr8, hr9]; all_goals ring)
  have hdL3v := blkHasOrd_det_ne_zero hbL3v (by dsimp only [bL3v]; omega)
  let bL3w : BlkSpec K := ⟨⟨-3, -(c₁ * s ^ 2 * t ^ 3)⟩, ⟨-2, -(c₁ * s ^ 3 * t ^ 4)⟩, ⟨-3, -(s ^ 2 * t ^ 3)⟩, ⟨-4, s ^ 2 * t ^ 3⟩⟩
  have hbL3w := by
    refine blkHasOrd_cast (s' := bL3w) hL3.2.2.2 ?_ ?_ ?_ ?_ <;>
      (dsimp only [b1StepSpec, opMul, opDiv, opNeg, opInv, opAdd, mdL3, bL0w, bL1w, bL2w, bL3w];
       refine mkP rfl ?_;
       field_simp [hc1, hs0, ht0, h2, hr1, hr2, hr3, hr4, hr5, hr6, hr7, hr8, hr9]; all_goals ring)
  have hdL3w := blkHasOrd_det_ne_zero hbL3w (by dsimp only [bL3w]; omega)
  -- Step R0 on (2, 4, 5)
  let mdR0 : B1StepModes := ⟨.L, .L, .R, .L, .L, .L, .L, .L, .L, .R, .R, .E, .R, .L, .L, .L, .E, .L, .E⟩
  have hR0 := b1_step_ord hF₀ hF₁ hF₂ hF₃ hb2 hb4 hb5 (hon 2).1.1 (hon 4).1.1 (hon 5).1.1 mdR0
    (by
      dsimp only [B1StepCond, SumCond, opMul, opDiv, opNeg, opAdd, mdR0, b2, b4, b5]
      refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, ⟨rfl, ?_⟩, by omega, by omega, by omega, by omega, ⟨rfl, ?_⟩, by omega, ⟨rfl, ?_⟩⟩
      · convert (hr4) using 1
        field_simp [hc1, hs0, ht0, h2, hr1, hr2, hr3, hr4, hr5, hr6, hr7, hr8, hr9]; all_goals (try dsimp only [r1, r2, r3, r4, r5, r6, r7, r8, r9]); all_goals ring
      · convert (mul_ne_zero (mul_ne_zero (hs0) (pow_ne_zero 3 hc1)) (pow_ne_zero 5 ht0)) using 1
        field_simp [hc1, hs0, ht0, h2]; ring
      · convert (mul_ne_zero (mul_ne_zero (hs0) (pow_ne_zero 2 hc1)) (pow_ne_zero 4 ht0)) using 1
        field_simp [hc1, hs0, ht0, h2]; ring
    )
  let bR0u : BlkSpec K := ⟨⟨0, -1⟩, ⟨1, (1) / c₁⟩, ⟨1, -c₁⟩, ⟨0, 1⟩⟩
  have hbR0u := by
    refine blkHasOrd_cast (s' := bR0u) hR0.2.1 ?_ ?_ ?_ ?_ <;>
      (dsimp only [b1StepSpec, opMul, opDiv, opNeg, opInv, opAdd, mdR0, b2, b4, b5, bR0u];
       refine mkP rfl ?_;
       field_simp [hc1, hs0, ht0, h2, hr1, hr2, hr3, hr4, hr5, hr6, hr7, hr8, hr9]; all_goals ring)
  have hdR0u := blkHasOrd_det_ne_zero hbR0u (by dsimp only [bR0u]; omega)
  let bR0v : BlkSpec K := ⟨⟨0, -1⟩, ⟨3, (1) / t⟩, ⟨0, -t⟩, ⟨0, 1⟩⟩
  have hbR0v := by
    refine blkHasOrd_cast (s' := bR0v) hR0.2.2.1 ?_ ?_ ?_ ?_ <;>
      (dsimp only [b1StepSpec, opMul, opDiv, opNeg, opInv, opAdd, mdR0, b2, b4, b5, bR0v];
       refine mkP rfl ?_;
       field_simp [hc1, hs0, ht0, h2, hr1, hr2, hr3, hr4, hr5, hr6, hr7, hr8, hr9]; all_goals ring)
  have hdR0v := blkHasOrd_det_ne_zero hbR0v (by dsimp only [bR0v]; omega)
  let bR0w : BlkSpec K := ⟨⟨-3, c₁ * t⟩, ⟨1, c₁ * s * t ^ 2⟩, ⟨-3, t⟩, ⟨-2, s * t ^ 2⟩⟩
  have hbR0w := by
    refine blkHasOrd_cast (s' := bR0w) hR0.2.2.2 ?_ ?_ ?_ ?_ <;>
      (dsimp only [b1StepSpec, opMul, opDiv, opNeg, opInv, opAdd, mdR0, b2, b4, b5, bR0w];
       refine mkP rfl ?_;
       field_simp [hc1, hs0, ht0, h2, hr1, hr2, hr3, hr4, hr5, hr6, hr7, hr8, hr9]; all_goals ring)
  have hdR0w := blkHasOrd_det_ne_zero hbR0w (by dsimp only [bR0w]; omega)
  -- Step R1 on (1, 3, 5)
  let mdR1 : B1StepModes := ⟨.L, .L, .R, .R, .L, .L, .L, .L, .L, .L, .E, .R, .L, .L, .L, .R, .L, .L, .L⟩
  have hR1 := b1_step_ord hF₀ hF₁ hF₂ hF₃ hb1 hb3 hbR0w (hon 1).1.1 (hon 3).1.1 hdR0w mdR1
    (by
      dsimp only [B1StepCond, SumCond, opMul, opDiv, opNeg, opAdd, mdR1, b1, b3, bR0w]
      refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, ⟨rfl, ?_⟩, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩
      · convert (neg_ne_zero.mpr (mul_ne_zero (hc1) (hr4))) using 1
        field_simp [hc1, hs0, ht0, h2, hr1, hr2, hr3, hr4, hr5, hr6, hr7, hr8, hr9]; all_goals (try dsimp only [r1, r2, r3, r4, r5, r6, r7, r8, r9]); all_goals ring
    )
  let bR1u : BlkSpec K := ⟨⟨1, (-1) / (c₁ * s * t ^ 2)⟩, ⟨2, (1) / (s * t ^ 2)⟩, ⟨1, (1) / (c₁ * s * t)⟩, ⟨1, (-1) / (s * t)⟩⟩
  have hbR1u := by
    refine blkHasOrd_cast (s' := bR1u) hR1.2.1 ?_ ?_ ?_ ?_ <;>
      (dsimp only [b1StepSpec, opMul, opDiv, opNeg, opInv, opAdd, mdR1, b1, b3, bR0w, bR1u];
       refine mkP rfl ?_;
       field_simp [hc1, hs0, ht0, h2, hr1, hr2, hr3, hr4, hr5, hr6, hr7, hr8, hr9])
  have hdR1u := blkHasOrd_det_ne_zero hbR1u (by dsimp only [bR1u]; omega)
  let bR1v : BlkSpec K := ⟨⟨-2, s * c₁ ^ 2 * t ^ 2⟩, ⟨3, -(s * t * c₁ ^ 2)⟩, ⟨-3, -(s * t ^ 2)⟩, ⟨0, 1⟩⟩
  have hbR1v := by
    refine blkHasOrd_cast (s' := bR1v) hR1.2.2.1 ?_ ?_ ?_ ?_ <;>
      (dsimp only [b1StepSpec, opMul, opDiv, opNeg, opInv, opAdd, mdR1, b1, b3, bR0w, bR1v];
       refine mkP rfl ?_;
       field_simp [hc1, hs0, ht0, h2, hr1, hr2, hr3, hr4, hr5, hr6, hr7, hr8, hr9])
  have hdR1v := blkHasOrd_det_ne_zero hbR1v (by dsimp only [bR1v]; omega)
  let bR1w : BlkSpec K := ⟨⟨-3, -(c₁ * s ^ 2 * t ^ 3)⟩, ⟨-2, -(c₁ * s ^ 3 * t ^ 4)⟩, ⟨-3, -(s ^ 2 * t ^ 3)⟩, ⟨-4, s ^ 2 * t ^ 3⟩⟩
  have hbR1w := by
    refine blkHasOrd_cast (s' := bR1w) hR1.2.2.2 ?_ ?_ ?_ ?_ <;>
      (dsimp only [b1StepSpec, opMul, opDiv, opNeg, opInv, opAdd, mdR1, b1, b3, bR0w, bR1w];
       refine mkP rfl ?_;
       field_simp [hc1, hs0, ht0, h2, hr1, hr2, hr3, hr4, hr5, hr6, hr7, hr8, hr9])
  have hdR1w := blkHasOrd_det_ne_zero hbR1w (by dsimp only [bR1w]; omega)
  -- Step R2 on (0, 3, 4)
  let mdR2 : B1StepModes := ⟨.R, .L, .R, .R, .L, .L, .L, .L, .L, .E, .R, .R, .E, .E, .L, .L, .L, .L, .L⟩
  have hR2 := b1_step_ord hF₀ hF₁ hF₂ hF₃ hb0 hbR1v hbR0v (hon 0).1.1 hdR1v hdR0v mdR2
    (by
      dsimp only [B1StepCond, SumCond, opMul, opDiv, opNeg, opAdd, mdR2, b0, bR1v, bR0v]
      refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, ⟨rfl, ?_⟩, by omega, by omega, by omega, by omega, by omega, ⟨rfl, ?_⟩, ⟨rfl, ?_⟩, by omega, by omega, by omega, by omega, by omega⟩
      · convert (neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero (mul_ne_zero (hs0) (ht0)) (pow_ne_zero 2 hc1)) (hr5))) using 1
        field_simp [hc1, hs0, ht0, h2, hr1, hr2, hr3, hr4, hr5, hr6, hr7, hr8, hr9]; all_goals (try dsimp only [r1, r2, r3, r4, r5, r6, r7, r8, r9]); all_goals ring
      · convert (hr8) using 1
        field_simp [hc1, hs0, ht0, h2, hr1, hr2, hr3, hr4, hr5, hr6, hr7, hr8, hr9]; all_goals (try dsimp only [r1, r2, r3, r4, r5, r6, r7, r8, r9]); all_goals ring
      · convert (mul_ne_zero (ht0) (pow_ne_zero 2 hc1)) using 1
        field_simp [hc1, hs0, ht0, h2, hr1, hr2, hr3, hr4, hr5, hr6, hr7, hr8, hr9]; all_goals ring
    )
  let bR2u : BlkSpec K := ⟨⟨0, -1⟩, ⟨1, s * t ^ 2 * c₁ ^ 3⟩, ⟨2, (1) / (t * c₁ ^ 2)⟩, ⟨1, s * t⟩⟩
  have hbR2u := by
    refine blkHasOrd_cast (s' := bR2u) hR2.2.1 ?_ ?_ ?_ ?_ <;>
      (dsimp only [b1StepSpec, opMul, opDiv, opNeg, opInv, opAdd, mdR2, b0, bR1v, bR0v, bR2u];
       refine mkP rfl ?_;
       field_simp [hc1, hs0, ht0, h2, hr1, hr2, hr3, hr4, hr5, hr6, hr7, hr8, hr9]; all_goals ring)
  have hdR2u := blkHasOrd_det_ne_zero hbR2u (by dsimp only [bR2u]; omega)
  let bR2v : BlkSpec K := ⟨⟨-4, t * c₁ ^ 3⟩, ⟨3, c₁ ^ 2 * r5⟩, ⟨-5, c₁ * t⟩, ⟨0, 1⟩⟩
  have hbR2v := by
    refine blkHasOrd_cast (s' := bR2v) hR2.2.2.1 ?_ ?_ ?_ ?_ <;>
      (dsimp only [b1StepSpec, opMul, opDiv, opNeg, opInv, opAdd, mdR2, b0, bR1v, bR0v, bR2v];
       refine mkP rfl ?_;
       field_simp [hc1, hs0, ht0, h2, hr1, hr2, hr3, hr4, hr5, hr6, hr7, hr8, hr9]; all_goals (try dsimp only [r1, r2, r3, r4, r5, r6, r7, r8, r9]); all_goals ring)
  have hdR2v := blkHasOrd_det_ne_zero hbR2v (by dsimp only [bR2v]; omega)
  let bR2w : BlkSpec K := ⟨⟨0, -1⟩, ⟨2, (1) / (s * t ^ 2)⟩, ⟨0, c₁ * s * t ^ 2⟩, ⟨0, 1⟩⟩
  have hbR2w := by
    refine blkHasOrd_cast (s' := bR2w) hR2.2.2.2 ?_ ?_ ?_ ?_ <;>
      (dsimp only [b1StepSpec, opMul, opDiv, opNeg, opInv, opAdd, mdR2, b0, bR1v, bR0v, bR2w];
       refine mkP rfl ?_;
       field_simp [hc1, hs0, ht0, h2, hr1, hr2, hr3, hr4, hr5, hr6, hr7, hr8, hr9]; all_goals ring)
  have hdR2w := blkHasOrd_det_ne_zero hbR2w (by dsimp only [bR2w]; omega)
  -- Step R3 on (0, 1, 2)
  let mdR3 : B1StepModes := ⟨.E, .L, .R, .E, .L, .L, .L, .L, .L, .R, .R, .L, .L, .R, .L, .E, .L, .L, .L⟩
  have hR3 := b1_step_ord hF₀ hF₁ hF₂ hF₃ hbR2u hbR1u hbR0u hdR2u hdR1u hdR0u mdR3
    (by
      dsimp only [B1StepCond, SumCond, opMul, opDiv, opNeg, opAdd, mdR3, bR2u, bR1u, bR0u]
      refine ⟨⟨rfl, ?_⟩, by omega, by omega, ⟨rfl, ?_⟩, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, ⟨rfl, ?_⟩, by omega, by omega, by omega⟩
      · convert (div_ne_zero (neg_ne_zero.mpr (hr1)) (mul_ne_zero (mul_ne_zero (hs0) (ht0)) (pow_ne_zero 2 hc1))) using 1
        field_simp [hc1, hs0, ht0, h2, hr1, hr2, hr3, hr4, hr5, hr6, hr7, hr8, hr9]; all_goals (try dsimp only [r1, r2, r3, r4, r5, r6, r7, r8, r9]); all_goals ring
      · convert (mul_ne_zero (mul_ne_zero (hc1) (ht0)) (hr2)) using 1
        field_simp [hc1, hs0, ht0, h2, hr1, hr2, hr3, hr4, hr5, hr6, hr7, hr8, hr9]; all_goals (try dsimp only [r1, r2, r3, r4, r5, r6, r7, r8, r9]); all_goals ring
      · convert (div_ne_zero (one_ne_zero) (mul_ne_zero (mul_ne_zero (hc1) (pow_ne_zero 3 hs0)) (pow_ne_zero 3 ht0))) using 1
        field_simp [hc1, hs0, ht0, h2, hr1, hr2, hr3, hr4, hr5, hr6, hr7, hr8, hr9]; all_goals ring
    )
  let bR3u : BlkSpec K := ⟨⟨0, s⟩, ⟨2, c₁ ^ 2⟩, ⟨1, (-(s * t * r1)) / c₁⟩, ⟨1, s * t⟩⟩
  have hbR3u := by
    refine blkHasOrd_cast (s' := bR3u) hR3.2.1 ?_ ?_ ?_ ?_ <;>
      (dsimp only [b1StepSpec, opMul, opDiv, opNeg, opInv, opAdd, mdR3, bR2u, bR1u, bR0u, bR3u];
       refine mkP rfl ?_;
       field_simp [hc1, hs0, ht0, h2, hr1, hr2, hr3, hr4, hr5, hr6, hr7, hr8, hr9]; all_goals (try dsimp only [r1, r2, r3, r4, r5, r6, r7, r8, r9]); all_goals ring)
  have hdR3u := blkHasOrd_det_ne_zero hbR3u (by dsimp only [bR3u]; omega)
  let bR3v : BlkSpec K := ⟨⟨1, (1) / (c₁ * s ^ 2 * t ^ 2)⟩, ⟨2, (-1) / (s ^ 2 * t ^ 2)⟩, ⟨1, (-1) / (c₁ * s * t)⟩, ⟨1, (1) / (s * t)⟩⟩
  have hbR3v := by
    refine blkHasOrd_cast (s' := bR3v) hR3.2.2.1 ?_ ?_ ?_ ?_ <;>
      (dsimp only [b1StepSpec, opMul, opDiv, opNeg, opInv, opAdd, mdR3, bR2u, bR1u, bR0u, bR3v];
       refine mkP rfl ?_;
       field_simp [hc1, hs0, ht0, h2, hr1, hr2, hr3, hr4, hr5, hr6, hr7, hr8, hr9]; all_goals ring)
  have hdR3v := blkHasOrd_det_ne_zero hbR3v (by dsimp only [bR3v]; omega)
  let bR3w : BlkSpec K := ⟨⟨0, -1⟩, ⟨1, (-1) / (c₁ * s ^ 2 * t ^ 2)⟩, ⟨1, c₁ * s * t ^ 2 * r2⟩, ⟨0, -1⟩⟩
  have hbR3w := by
    refine blkHasOrd_cast (s' := bR3w) hR3.2.2.2 ?_ ?_ ?_ ?_ <;>
      (dsimp only [b1StepSpec, opMul, opDiv, opNeg, opInv, opAdd, mdR3, bR2u, bR1u, bR0u, bR3w];
       refine mkP rfl ?_;
       field_simp [hc1, hs0, ht0, h2, hr1, hr2, hr3, hr4, hr5, hr6, hr7, hr8, hr9]; all_goals (try dsimp only [r1, r2, r3, r4, r5, r6, r7, r8, r9]); all_goals ring)
  have hdR3w := blkHasOrd_det_ne_zero hbR3w (by dsimp only [bR3w]; omega)
  have hPD : PathsDomain R (B1DomainNZ F₀ F₁ F₂ F₃) st :=
    pathsDomain_b1_of_steps
      (by simpa [readTriple] using hL0.1)
      (by simpa [step₁₂₃, onTriple, readTriple, Function.update_apply] using hL1.1)
      (by simpa [step₁₂₃, step₁₂₄, onTriple, readTriple, Function.update_apply] using hL2.1)
      (by simpa [step₁₂₃, step₁₂₄, step₁₃₄, onTriple, readTriple, Function.update_apply] using hL3.1)
      (by simpa [readTriple] using hR0.1)
      (by simpa [step₂₃₄, onTriple, readTriple, Function.update_apply] using hR1.1)
      (by simpa [step₂₃₄, step₁₃₄, onTriple, readTriple, Function.update_apply] using hR2.1)
      (by simpa [step₂₃₄, step₁₃₄, step₁₂₄, onTriple, readTriple, Function.update_apply] using hR3.1)
  refine ⟨st, hon, hPD, 2, 1, 1, ?_⟩
  -- Compare slot 2: leftPath R st 2 = outL3.1 (bL3u: a=-1, d=+1), rightPath R st 2 = outR3.2.2 (bR3w: a=-1, d=-1)!
  have hL2_blk : BlkHasOrd (leftPath R st 2) bL3u := by
    simpa [R, ι, leftPath, step₁₂₃, step₁₂₄, step₁₃₄, step₂₃₄, onTriple, readTriple,
      Function.update_apply] using hbL3u
  have hR2_blk : BlkHasOrd (rightPath R st 2) bR3w := by
    simpa [R, ι, rightPath, step₁₂₃, step₁₂₄, step₁₃₄, step₂₃₄, onTriple, readTriple,
      Function.update_apply] using hbR3w
  have h1 := hasOrdVal_mul hR2_blk.2.2.2 hL2_blk.1
  have h2_ := hasOrdVal_mul hR2_blk.1 hL2_blk.2.2.2
  dsimp only [bL3u, bR3w] at h1 h2_
  refine hasOrdVal_ne_of_val_ne h1 h2_ ?_
  norm_num

/-- **COMPLETE ARBITRARY-DEGREE EQUAL-VALUATION CLASS `B₁` ELIMINATION THEOREM (`[K]`):**
Over **EVERY** field `K` of characteristic zero and for **EVERY** quadruple of nonzero rational
functions `F₀, F₁, F₂, F₃ ∈ RatFunc K` sharing a common order `v ∈ ℤ` at `ρ = 0` (covering 100%
of regular/polynomial quadruples with `F_r(0) ≠ 0`, **both** on and off the `X_g` locus
`c₁/c₀ - c₂/c₃ = 1` and **both** `μ = 1` and `μ ≠ 1`), there exists an explicit rational curve
`st` on Class `B₁` **directly over `RatFunc K`** (zero algebraic closure needed!) on which
**BOTH** `GL₂`-TE and `PGL₂`-TE fail! -/
theorem classB1_eqVal_arb_fails_TE_and_PGL2 {F₀ F₁ F₂ F₃ : RatFunc K} {v : ℤ} {c₀ c₁ c₂ c₃ : K}
    (hF₀ : HasOrdVal F₀ v c₀) (hF₁ : HasOrdVal F₁ v c₁)
    (hF₂ : HasOrdVal F₂ v c₂) (hF₃ : HasOrdVal F₃ v c₃) :
    let ι := RatFunc.C.comp (RingHom.id K)
    let R := localMapB1 ι F₀ F₁ F₂ F₃
    ∃ st : State (Matrix (Fin 2) (Fin 2) (RatFunc K)),
      (∀ i, OnB1 ι F₀ F₁ F₂ F₃ (st i)) ∧
      PathsDomain R (B1Domain ι F₀ F₁ F₂ F₃) st ∧
      leftPath R st ≠ rightPath R st ∧
      ∃ slot : Fin 6, ∀ lam : RatFunc K, rightPath R st slot ≠ lam • leftPath R st slot := by
  set ι := RatFunc.C.comp (RingHom.id K)
  set l : K := c₀ / c₃
  have hl : l ≠ 0 := div_ne_zero hF₀.1 hF₃.1
  set g : RatFunc K := RatFunc.C c₀⁻¹ * RatFunc.X ^ (-v)
  have hg_ord : HasOrdVal g (-v) c₀⁻¹ := by
    simpa only [g, mul_comm] using hasOrdVal_X_zpow_mul_C (-v) (inv_ne_zero hF₀.1)
  set F₁' : RatFunc K := RatFunc.C l * F₁
  set F₃' : RatFunc K := RatFunc.C l * F₃
  set G₀ : RatFunc K := g * F₀
  set G₁ : RatFunc K := g * F₁'
  set G₂ : RatFunc K := g * F₂
  set G₃ : RatFunc K := g * F₃'
  have hG₀ : HasOrdVal G₀ 0 1 := by
    have h := hasOrdVal_mul hg_ord hF₀
    simpa [G₀, inv_mul_cancel₀ hF₀.1] using h
  have hG₁ : HasOrdVal G₁ 0 (c₁ / c₃) := by
    have h := hasOrdVal_mul hg_ord (hasOrdVal_mul (hasOrdVal_C hl) hF₁)
    have hc : c₀⁻¹ * (l * c₁) = c₁ / c₃ := by dsimp [l]; field_simp [hF₀.1, hF₃.1]
    simpa [G₁, F₁', hc] using h
  have hG₂ : HasOrdVal G₂ 0 (c₂ / c₀) := by
    have h := hasOrdVal_mul hg_ord hF₂
    have hc : c₀⁻¹ * c₂ = c₂ / c₀ := by field_simp [hF₀.1]
    simpa [G₂, hc] using h
  have hG₃ : HasOrdVal G₃ 0 1 := by
    have h := hasOrdVal_mul hg_ord (hasOrdVal_mul (hasOrdVal_C hl) hF₃)
    have hc : c₀⁻¹ * (l * c₃) = 1 := by dsimp [l]; field_simp [hF₀.1, hF₃.1]
    simpa [G₃, F₃', hc] using h
  -- Obtain normalized witness on `(G₀, G₁, G₂, G₃)` from Case A or Case B
  have hnorm :
      ∃ stG : State (Matrix (Fin 2) (Fin 2) (RatFunc K)),
        (∀ i, OnB1 ι G₀ G₁ G₂ G₃ (stG i) ∧ crossRatio (stG i) ≠ 0) ∧
        PathsDomain (localMapB1 ι G₀ G₁ G₂ G₃) (B1DomainNZ G₀ G₁ G₂ G₃) stG ∧
        ∃ (slot : Fin 6) (r c : Fin 2),
          rightPath (localMapB1 ι G₀ G₁ G₂ G₃) stG slot r c *
            leftPath (localMapB1 ι G₀ G₁ G₂ G₃) stG slot 0 0 ≠
          rightPath (localMapB1 ι G₀ G₁ G₂ G₃) stG slot 0 0 *
            leftPath (localMapB1 ι G₀ G₁ G₂ G₃) stG slot r c := by
    by_cases hsum : c₁ / c₃ + c₂ / c₀ ≠ 0
    · exact classB1_eqVal_caseA_norm hG₀ hG₁ hG₂ hG₃ hsum
    · push Not at hsum
      have hG₂' : HasOrdVal G₂ 0 (-(c₁ / c₃)) := by
        have : c₂ / c₀ = -(c₁ / c₃) := eq_neg_of_add_eq_zero_right hsum
        rwa [← this]
      exact classB1_eqVal_caseB_norm hG₀ hG₁ hG₂' hG₃
  obtain ⟨stG, hstG_on, hstG_dom, slot, r, c, hstG_cross⟩ := hnorm
  -- Regularity and nonvanishing of `g` and `g⁻¹` at any nonzero `rr : RatFunc K`
  have hg_reg : ∀ (rr : RatFunc K), rr ≠ 0 →
      g.denom.eval₂ ι rr ≠ 0 ∧ RatFunc.eval ι rr g ≠ 0 := by
    intro rr hrr
    have hden : g.denom.eval₂ ι rr ≠ 0 := by
      cases hv : (-v : ℤ) with
      | ofNat n =>
        have h1 : g = rfPoly (Polynomial.C c₀⁻¹ * Polynomial.X ^ n) := by
          simp only [g, hv, Int.ofNat_eq_natCast, zpow_natCast, rfPoly, map_mul, map_pow,
            RatFunc.algebraMap_C, RatFunc.algebraMap_X]
        rw [h1, RatFunc.denom_algebraMap]; simp only [Polynomial.eval₂_one]; exact one_ne_zero
      | negSucc n =>
        have h1 : g = rfPoly (Polynomial.C c₀⁻¹) / rfPoly (Polynomial.X ^ (n + 1)) := by
          simp only [g, hv, zpow_negSucc, div_eq_mul_inv, rfPoly, map_pow,
            RatFunc.algebraMap_C, RatFunc.algebraMap_X]
        have hdvd : g.denom ∣ Polynomial.X ^ (n + 1) :=
          (RatFunc.denom_dvd (pow_ne_zero (n + 1) Polynomial.X_ne_zero)).mpr
            ⟨Polynomial.C c₀⁻¹, h1⟩
        intro h0
        have := Polynomial.eval₂_eq_zero_of_dvd_of_eval₂_eq_zero ι rr hdvd h0
        simp only [Polynomial.eval₂_pow, Polynomial.eval₂_X] at this
        exact pow_ne_zero (n + 1) hrr this
    refine ⟨hden, ?_⟩
    cases hv : (-v : ℤ) with
    | ofNat n =>
      have h1 : g = rfPoly (Polynomial.C c₀⁻¹ * Polynomial.X ^ n) := by
        simp only [g, hv, Int.ofNat_eq_natCast, zpow_natCast, rfPoly, map_mul, map_pow,
          RatFunc.algebraMap_C, RatFunc.algebraMap_X]
      have h2 : RatFunc.eval ι rr g = ι c₀⁻¹ * rr ^ n := by
        rw [h1, RatFunc.eval, RatFunc.num_algebraMap, RatFunc.denom_algebraMap]
        simp only [Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_pow,
          Polynomial.eval₂_X, Polynomial.eval₂_one, div_one]
      rw [h2]
      exact mul_ne_zero ((map_ne_zero_iff ι ι.injective).mpr (inv_ne_zero hF₀.1))
        (pow_ne_zero n hrr)
    | negSucc n =>
      have h1 : g = rfPoly (Polynomial.C c₀⁻¹) / rfPoly (Polynomial.X ^ (n + 1)) := by
        simp only [g, hv, zpow_negSucc, div_eq_mul_inv, rfPoly, map_pow,
          RatFunc.algebraMap_C, RatFunc.algebraMap_X]
      have hmul : g.num * Polynomial.X ^ (n + 1) = Polynomial.C c₀⁻¹ * g.denom := by
        have hnd : rfPoly g.num / rfPoly g.denom =
            rfPoly (Polynomial.C c₀⁻¹) / rfPoly (Polynomial.X ^ (n + 1)) := by
          rw [RatFunc.num_div_denom, h1]
        have hXne : rfPoly (Polynomial.X ^ (n + 1) : Polynomial K) ≠ 0 :=
          rfPoly_ne_zero (pow_ne_zero (n + 1) Polynomial.X_ne_zero)
        have hdne : rfPoly g.denom ≠ 0 := rfPoly_ne_zero (RatFunc.denom_ne_zero g)
        have hcross : rfPoly g.num * rfPoly (Polynomial.X ^ (n + 1)) =
            rfPoly (Polynomial.C c₀⁻¹) * rfPoly g.denom := by
          field_simp [hdne, hXne] at hnd
          simpa only [one_div, mul_comm] using hnd
        exact IsFractionRing.injective (Polynomial K) (RatFunc K)
          (by simpa only [rfPoly, map_mul] using hcross)
      have hev := congrArg (Polynomial.eval₂ ι rr) hmul
      simp only [Polynomial.eval₂_mul, Polynomial.eval₂_pow, Polynomial.eval₂_X,
        Polynomial.eval₂_C] at hev
      have hnum_ne : g.num.eval₂ ι rr ≠ 0 := by
        intro h0; rw [h0, zero_mul] at hev
        exact mul_ne_zero ((map_ne_zero_iff ι ι.injective).mpr (inv_ne_zero hF₀.1)) hden hev.symm
      exact div_ne_zero hnum_ne hden
  have hF_denom_of_G : ∀ (F : RatFunc K) (rr : RatFunc K), rr ≠ 0 →
      (g * F).denom.eval₂ ι rr ≠ 0 → F.denom.eval₂ ι rr ≠ 0 := by
    intro F rr hrr hGden hF0
    have hginv_reg : (g⁻¹).denom.eval₂ ι rr ≠ 0 := by
      have hCinv : (RatFunc.C c₀⁻¹)⁻¹ = RatFunc.C c₀ := by rw [map_inv₀, inv_inv]
      cases hv : (v : ℤ) with
      | ofNat n =>
        have h1 : g⁻¹ = rfPoly (Polynomial.C c₀ * Polynomial.X ^ n) := by
          simp only [g, mul_inv, hCinv, ← zpow_neg, neg_neg, hv, Int.ofNat_eq_natCast,
            zpow_natCast, rfPoly, map_mul, map_pow, RatFunc.algebraMap_C, RatFunc.algebraMap_X]
        rw [h1, RatFunc.denom_algebraMap]; simp
      | negSucc n =>
        have h1 : g⁻¹ = rfPoly (Polynomial.C c₀) / rfPoly (Polynomial.X ^ (n + 1)) := by
          simp only [g, mul_inv, hCinv, ← zpow_neg, neg_neg, hv, zpow_negSucc,
            div_eq_mul_inv, rfPoly, map_pow, RatFunc.algebraMap_C, RatFunc.algebraMap_X]
        have hdvd : (g⁻¹).denom ∣ Polynomial.X ^ (n + 1) :=
          (RatFunc.denom_dvd (pow_ne_zero (n + 1) Polynomial.X_ne_zero)).mpr ⟨Polynomial.C c₀, h1⟩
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
  set RG := localMapB1 ι G₀ G₁ G₂ G₃
  set RF := localMapB1 ι F₀ F₁ F₂ F₃
  have hstep_tr : ∀ q : Triple (Matrix (Fin 2) (Fin 2) (RatFunc K)),
      B1DomainNZ G₀ G₁ G₂ G₃ q →
      B1Domain ι F₀ F₁ F₂ F₃ (S q.1, S q.2.1, S q.2.2) ∧
      RF (S q.1, S q.2.1, S q.2.2) = (S (RG q).1, S (RG q).2.1, S (RG q).2.2) := by
    intro q ⟨hDq, hru, hrv, hrw⟩
    have hgu := hg_reg _ hru
    have hgv := hg_reg _ hrv
    have hgw := hg_reg _ hrw
    have hDq0 := hDq
    obtain ⟨_, _, _, _, _, _,
      hu0, hu1, hu2, hu3, hv0, hv1, hv2, hv3, hw0, hw1, hw2, hw3, _, _, _, _⟩ := hDq0
    have hFu0 := hF_denom_of_G F₀ _ hru hu0
    have hFu1 := hF_denom_of_G F₁' _ hru hu1
    have hFu2 := hF_denom_of_G F₂ _ hru hu2
    have hFu3 := hF_denom_of_G F₃' _ hru hu3
    have hFv0 := hF_denom_of_G F₀ _ hrv hv0
    have hFv1 := hF_denom_of_G F₁' _ hrv hv1
    have hFv2 := hF_denom_of_G F₂ _ hrv hv2
    have hFv3 := hF_denom_of_G F₃' _ hrv hv3
    have hFw0 := hF_denom_of_G F₀ _ hrw hw0
    have hFw1 := hF_denom_of_G F₁' _ hrw hw1
    have hFw2 := hF_denom_of_G F₂ _ hrw hw2
    have hFw3 := hF_denom_of_G F₃' _ hrw hw3
    have hDF' : B1Domain ι F₀ F₁' F₂ F₃' q :=
      solveB1Domain_of_mul_scalar ι hDq hgu hgv hgw
        hFu0 hFu1 hFu2 hFu3 hFv0 hFv1 hFv2 hFv3 hFw0 hFw1 hFw2 hFw3
    have hRG_eq : RG q = localMapB1 ι F₀ F₁' F₂ F₃' q :=
      solveB1_mul_scalar ι (revProd q) hgu hgv hgw
        hFu0 hFu1 hFu2 hFu3 hFv0 hFv1 hFv2 hFv3 hFw0 hFw1 hFw2 hFw3
    have hsc := scaleGL2_localMapB1 ι F₀ F₁ F₂ F₃ hl q hDF'
    exact ⟨hsc.1, by rw [hRG_eq]; exact hsc.2⟩
  have honTriple_S : ∀ (i j k : Fin 6) (s : State (Matrix (Fin 2) (Fin 2) (RatFunc K))),
      B1DomainNZ G₀ G₁ G₂ G₃ (readTriple s i j k) →
      B1Domain ι F₀ F₁ F₂ F₃ (readTriple (fun m ↦ S (s m)) i j k) ∧
      onTriple RF i j k (fun m ↦ S (s m)) = fun m ↦ S (onTriple RG i j k s m) := by
    intro i j k s hD
    obtain ⟨hDF, hReq⟩ := hstep_tr (readTriple s i j k) hD
    refine ⟨hDF, ?_⟩
    funext m
    simp only [onTriple, readTriple, Function.update_apply] at hReq ⊢
    rw [hReq]
    split_ifs <;> rfl
  let st : State (Matrix (Fin 2) (Fin 2) (RatFunc K)) := fun i ↦ S (stG i)
  have hst_on : ∀ i, OnB1 ι F₀ F₁ F₂ F₃ (st i) := fun i ↦ by
    obtain ⟨honG, hcr⟩ := hstG_on i
    have hg := hg_reg _ hcr
    obtain ⟨hdet, ha, hd, h0d, h1d, h2d, h3d, heq⟩ := honG
    have h0' := hF_denom_of_G F₀ _ hcr h0d
    have h1' := hF_denom_of_G F₁' _ hcr h1d
    have h2' := hF_denom_of_G F₂ _ hcr h2d
    have h3' := hF_denom_of_G F₃' _ hcr h3d
    have honF' : OnB1 ι F₀ F₁' F₂ F₃' (stG i) := by
      refine ⟨hdet, ha, hd, h0', h1', h2', h3', ?_⟩
      simp only [evalB1, G₀, G₁, G₂, G₃] at heq ⊢
      rw [RatFunc.eval_mul (f := ι) (a := crossRatio (stG i)) hg.1 h0',
        RatFunc.eval_mul (f := ι) (a := crossRatio (stG i)) hg.1 h1',
        RatFunc.eval_mul (f := ι) (a := crossRatio (stG i)) hg.1 h2',
        RatFunc.eval_mul (f := ι) (a := crossRatio (stG i)) hg.1 h3'] at heq
      have hfac : RatFunc.eval ι (crossRatio (stG i)) g *
          (RatFunc.eval ι (crossRatio (stG i)) F₀ * stG i 1 1 +
            RatFunc.eval ι (crossRatio (stG i)) F₁' * stG i 1 0 +
            RatFunc.eval ι (crossRatio (stG i)) F₂ * stG i 1 0 * stG i 1 1 +
            RatFunc.eval ι (crossRatio (stG i)) F₃' * stG i 0 0 * stG i 1 1) = 0 := by
        linear_combination heq
      exact (mul_eq_zero.mp hfac).resolve_left hg.2
    exact (scaleGL2_onB1_iff ι F₀ F₁ F₂ F₃ hl (stG i)).mpr honF'
  obtain ⟨hGL1, hGR1⟩ := hstG_dom 0
  obtain ⟨hGL2, hGR2⟩ := hstG_dom 1
  obtain ⟨hGL3, hGR3⟩ := hstG_dom 2
  obtain ⟨hGL4, hGR4⟩ := hstG_dom 3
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
  have hPD : PathsDomain RF (B1Domain ι F₀ F₁ F₂ F₃) st := by
    intro i
    simp only [step₁₂₃, step₁₂₄, step₁₃₄, step₂₃₄] at hFL1 hFL2 hFL3 hFL4 hFR1 hFR2 hFR3 hFR4 heqL1 heqL2 heqL3 heqR1 heqR2 heqR3
    fin_cases i
    · exact ⟨hFL1, hFR1⟩
    · refine ⟨?_, ?_⟩
      · simpa [leftInputs, step₁₂₃, st, heqL1] using hFL2
      · simpa [rightInputs, step₂₃₄, st, heqR1] using hFR2
    · refine ⟨?_, ?_⟩
      · simpa [leftInputs, step₁₂₃, step₁₂₄, st, heqL1, heqL2] using hFL3
      · simpa [rightInputs, step₂₃₄, step₁₃₄, st, heqR1, heqR2] using hFR3
    · refine ⟨?_, ?_⟩
      · simpa [leftInputs, step₁₂₃, step₁₂₄, step₁₃₄, st, heqL1, heqL2, heqL3] using hFL4
      · simpa [rightInputs, step₂₃₄, step₁₃₄, step₁₂₄, st, heqR1, heqR2, heqR3] using hFR4
  have hil : ι l ≠ 0 := (map_ne_zero_iff ι ι.injective).mpr hl
  have hcross : rightPath RF st slot r c * leftPath RF st slot 0 0 ≠
      rightPath RF st slot 0 0 * leftPath RF st slot r c := by
    rw [hL_eq, hR_eq]
    intro h0
    apply hstG_cross
    fin_cases r <;> fin_cases c
    · rfl
    · simp [S, scaleGL2] at h0
      have hfac : ι l * (rightPath RG stG slot 0 1 * leftPath RG stG slot 0 0 -
          rightPath RG stG slot 0 0 * leftPath RG stG slot 0 1) = 0 := by linear_combination h0
      exact sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_left hil)
    · simp [S, scaleGL2] at h0
      have hfac : ι l * (rightPath RG stG slot 1 0 * leftPath RG stG slot 0 0 -
          rightPath RG stG slot 0 0 * leftPath RG stG slot 1 0) = 0 := by linear_combination h0
      exact sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_left hil)
    · simp [S, scaleGL2] at h0
      field_simp [hil] at h0
      exact h0
  have hnot_proj : ∀ lam : RatFunc K, rightPath RF st slot ≠ lam • leftPath RF st slot := by
    intro lam hlam
    have h00 := congrFun (congrFun hlam 0) 0
    have hrc := congrFun (congrFun hlam r) c
    simp only [Matrix.smul_apply, smul_eq_mul] at h00 hrc
    apply hcross
    rw [h00, hrc]; ring
  exact ⟨st, hst_on, hPD,
    fun h ↦ hnot_proj 1 (by simp only [one_smul]; exact congrFun h.symm slot),
    slot, hnot_proj⟩

end EqualValuation

end IntegrableSystems.Simplex.ThreeFold.ClassB1Arb
