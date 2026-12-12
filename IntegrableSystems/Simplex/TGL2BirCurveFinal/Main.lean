module

public import IntegrableSystems.Simplex.TGL2BirCurveFinal.Hirota
public import IntegrableSystems.Simplex.TGL2BirCurveClass.BirationalForm

/-!
# T-GL2-BIR holds on the affine line over algebraically closed fields of characteristic zero

`birationalClaim_one`: over every algebraically closed field `K` of characteristic zero,
`TGL2Birational.BirationalClaim K 1` holds. Let `A = [[a, b], [c, d]]` be a polynomial matrix on
`𝔸¹` with `det A ≠ 0`, with generically unique output `R` and generically unique input `R'`.
By `TGL2BirCurveClass.birationalClaim_hyp_natDegree_le_one`, `b` and `c` have degree at most
one, and `a ≡ d ≡ 0` is impossible (`TGL2BirCurveClass.not_generically_unique_of_zero_diag`).

* `c` of degree one: `a, d ≠ 0` is `TGL2BirCurveGeneric2.birationalClaim_lowerLeft`; one
  diagonal entry zero is `zeroCorner_lowerLeft`.
* `c` constant, `b` of degree one: `birationalClaim_upperRight` and `zeroCorner_upperRight`.
* `b = b₀`, `c = c₀` constant (`constant_case`). Entry `(2,0)` at generic input reads
  `c₀ = c₀ a(x) d(z) + c₀²` and entry `(0,2)` at generic output `b₀ = b₀ a(u) d(w) + b₀²`.
  - `b₀ = c₀ = 0`: the blocks are diagonal, every input solves its own equation, so `R` is
    generically the identity (`generically_tetrahedron_of_id`).
  - `c₀ ≠ 0` (or `b₀ ≠ 0`) with `a, d ≠ 0`: `a(x) d(z)` is constant, so `a` and `d` are constant,
    the family is constant, and no output is unique (`false_of_prod`).
  - `c₀ ≠ 0` and `a = 0`: then `c₀ = 1`, `b₀ ≠ 0` (determinant), hence `b₀ = 1`: the family is
    `[[0, 1], [1, d]]`; `deg d = 1` (`natDegree_le_one_hirota_lower`, constant `d` gives a constant
    family) and `hirota_lower` applies. `d = 0` gives `[[a, 1], [1, 0]]` and `hirota_upper`.
  - `c₀ = 0`, `b₀ ≠ 0`: the determinant is `a d`, so `a, d ≠ 0`, and entry `(0,2)` makes the
    family constant.

So T-GL2-BIR holds for label curves `X = 𝔸¹` and polynomial families, in contrast to
`TGL2Birational.not_birationalClaim_three` for `X = 𝔸³`.
-/

@[expose] public section

namespace IntegrableSystems.Simplex.TGL2BirCurveFinal

open MvPolynomial Matrix
open IntegrableSystems.Simplex.GroupTetrahedronMaps
open IntegrableSystems.Simplex.RefactorizationPrinciple
open IntegrableSystems.Simplex.TrackT.LaxEmbeddingBridge
open IntegrableSystems.Simplex.TGL2Algebraic (Generically stateOf tripleOf evalBlock mapTriple)
open IntegrableSystems.Simplex.TGL2BirCurveGeneric.Classification (curveBlock)
open IntegrableSystems.Simplex.TGL2BirCurveClass (toPoly toPoly_injective unlbl
  tripleOf_comp_fst localEquation_lbl mapTriple_lbl_unlbl UniqueAt)

variable {K : Type*} [Field K]

section Transfer

theorem toPoly_zero : toPoly (0 : MvPolynomial (Fin 1) K) = 0 := by simp [toPoly]

theorem toPoly_one : toPoly (1 : MvPolynomial (Fin 1) K) = 1 := by simp [toPoly]

theorem toPoly_ne_zero [Infinite K] {p : MvPolynomial (Fin 1) K} (hp : p ≠ 0) : toPoly p ≠ 0 :=
  fun h0 ↦ hp (toPoly_injective (h0.trans toPoly_zero.symm))

/-- A polynomial on the line of degree at most one is affine. -/
theorem linear_of_natDegree_le_one [Infinite K] {p : MvPolynomial (Fin 1) K}
    (h : (toPoly p).natDegree ≤ 1) : ∃ c₁ c₀ : K, p = C c₁ * X 0 + C c₀ := by
  refine ⟨(toPoly p).coeff 1, (toPoly p).coeff 0, toPoly_injective ?_⟩
  conv_lhs => rw [Polynomial.eq_X_add_C_of_natDegree_le_one h]
  simp [toPoly]

/-- The hypothesis `hloc` of `BirationalClaim K 1` as generic uniqueness for `curveBlock`. -/
theorem generically_uniqueAt (A : Matrix (Fin 2) (Fin 2) (MvPolynomial (Fin 1) K))
    (R : Triple (Fin 1 → K) → Triple (Fin 1 → K))
    (hloc : Generically fun x : Fin 3 × Fin 1 → K ↦
      ∀ q' : Triple (Fin 1 → K),
        LocalEquation (evalBlock A) (tripleOf x) q' ↔ q' = R (tripleOf x)) :
    Generically fun q : Fin 3 → K ↦
      UniqueAt (curveBlock (toPoly (A 0 0)) (toPoly (A 0 1)) (toPoly (A 1 0)) (toPoly (A 1 1)))
        (fun q ↦ unlbl (R (mapTriple TGL2BirCurveClass.lbl q))) (q 0, q 1, q 2) := by
  have hf : Function.Injective (Prod.fst : Fin 3 × Fin 1 → Fin 3) := by
    intro p p' h
    exact Prod.ext h (Subsingleton.elim _ _)
  refine (TGL2BirCurveGeneric.generically_comp_injective _ hf hloc).mono fun x hx q' ↦ ?_
  rw [tripleOf_comp_fst] at hx
  show _ ↔ q' = unlbl (R (mapTriple TGL2BirCurveClass.lbl (x 0, x 1, x 2)))
  rw [← localEquation_lbl, hx]
  constructor
  · intro e
    rw [← e]
    rfl
  · intro e
    rw [e, mapTriple_lbl_unlbl]

/-- `a ≡ d ≡ 0` is impossible under generic uniqueness. -/
theorem false_of_zero_diag [IsAlgClosed K] [CharZero K]
    (A : Matrix (Fin 2) (Fin 2) (MvPolynomial (Fin 1) K)) (hdet : A.det ≠ 0)
    (ha : A 0 0 = 0) (hd : A 1 1 = 0) (R : Triple (Fin 1 → K) → Triple (Fin 1 → K))
    (hloc : Generically fun x : Fin 3 × Fin 1 → K ↦
      ∀ q' : Triple (Fin 1 → K),
        LocalEquation (evalBlock A) (tripleOf x) q' ↔ q' = R (tripleOf x)) : False := by
  have hU := generically_uniqueAt A R hloc
  rw [ha, hd, toPoly_zero] at hU
  have hb : A 0 1 ≠ 0 := fun h0 ↦ hdet (by rw [Matrix.det_fin_two, h0, ha]; ring)
  have hc : A 1 0 ≠ 0 := fun h0 ↦ hdet (by rw [Matrix.det_fin_two, h0, ha]; ring)
  exact TGL2BirCurveClass.not_generically_unique_of_zero_diag _ _ (toPoly_ne_zero hb)
    (toPoly_ne_zero hc) _ hU

end Transfer

section Constant

/-- Entry `(2,0)`: `c(v) = a(x) c(y) d(z) + c(x) c(z)`. -/
theorem entry20 (A : Matrix (Fin 2) (Fin 2) (MvPolynomial (Fin 1) K)) {q q' : Triple (Fin 1 → K)}
    (h : LocalEquation (evalBlock A) q q') :
    eval q'.2.1 (A 1 0) =
      eval q.1 (A 0 0) * eval q.2.1 (A 1 0) * eval q.2.2 (A 1 1) +
        eval q.1 (A 1 0) * eval q.2.2 (A 1 0) := by
  have e := congrFun (congrFun h 2) 0
  simp [emb12, emb13, emb23, evalBlock, Matrix.mul_apply, Fin.sum_univ_succ] at e
  linear_combination e

/-- Entry `(0,2)`: `b(y) = a(u) d(w) b(v) + b(u) b(w)`. -/
theorem entry02 (A : Matrix (Fin 2) (Fin 2) (MvPolynomial (Fin 1) K)) {q q' : Triple (Fin 1 → K)}
    (h : LocalEquation (evalBlock A) q q') :
    eval q.2.1 (A 0 1) =
      eval q'.1 (A 0 0) * eval q'.2.2 (A 1 1) * eval q'.2.1 (A 0 1) +
        eval q'.1 (A 0 1) * eval q'.2.2 (A 0 1) := by
  have e := congrFun (congrFun h 0) 2
  simp [emb12, emb13, emb23, evalBlock, Matrix.mul_apply, Fin.sum_univ_succ] at e
  linear_combination -e

/-- Entries that do not depend on the label give a constant family. -/
theorem const_of_eval (A : Matrix (Fin 2) (Fin 2) (MvPolynomial (Fin 1) K))
    (h00 : ∀ p p' : Fin 1 → K, eval p (A 0 0) = eval p' (A 0 0))
    (h01 : ∀ p p' : Fin 1 → K, eval p (A 0 1) = eval p' (A 0 1))
    (h10 : ∀ p p' : Fin 1 → K, eval p (A 1 0) = eval p' (A 1 0))
    (h11 : ∀ p p' : Fin 1 → K, eval p (A 1 1) = eval p' (A 1 1)) :
    ∀ p p', evalBlock A p = evalBlock A p' := by
  intro p p'
  ext i j
  fin_cases i <;> fin_cases j
  exacts [h00 p p', h01 p p', h10 p p', h11 p p']

theorem eval_const_of_eq {P : MvPolynomial (Fin 1) K} {r : K} (h : P = C r) :
    ∀ p p' : Fin 1 → K, eval p P = eval p' P := fun p p' ↦ by rw [h, eval_C, eval_C]

variable [Infinite K]

/-- **`a(x) d(z)` constant forces a constant family.** -/
theorem false_of_prod (A : Matrix (Fin 2) (Fin 2) (MvPolynomial (Fin 1) K))
    (hb : ∀ p p' : Fin 1 → K, eval p (A 0 1) = eval p' (A 0 1))
    (hc : ∀ p p' : Fin 1 → K, eval p (A 1 0) = eval p' (A 1 0))
    (ha : A 0 0 ≠ 0) (hd : A 1 1 ≠ 0) {κ : K}
    (hprod : Generically fun y : Fin 3 × Fin 1 → K ↦
      eval (tripleOf y).1 (A 0 0) * eval (tripleOf y).2.2 (A 1 1) = κ)
    {R : Triple (Fin 1 → K) → Triple (Fin 1 → K)}
    (hloc : Generically fun y : Fin 3 × Fin 1 → K ↦
      ∀ q', LocalEquation (evalBlock A) (tripleOf y) q' ↔ q' = R (tripleOf y)) : False := by
  set P : MvPolynomial (Fin 3 × Fin 1) K :=
    rename (fun l ↦ ((0 : Fin 3), l)) (A 0 0) * rename (fun l ↦ ((2 : Fin 3), l)) (A 1 1) - C κ
  have hP : P = 0 := eq_zero_of_generically (hprod.mono fun y hy ↦ by
    simp only [P, map_sub, map_mul, eval_rename, eval_C, sub_eq_zero]
    exact hy)
  have hall : ∀ p p' : Fin 1 → K, eval p (A 0 0) * eval p' (A 1 1) = κ := by
    intro p p'
    set y : Fin 3 × Fin 1 → K := fun m ↦ if m.1 = 2 then p' m.2 else p m.2
    have e := congrArg (eval y) hP
    simp only [P, map_sub, map_mul, eval_rename, eval_C, map_zero, sub_eq_zero] at e
    have h1 : (y ∘ fun l ↦ ((0 : Fin 3), l)) = p := funext fun l ↦ by simp [y]
    have h2 : (y ∘ fun l ↦ ((2 : Fin 3), l)) = p' := funext fun l ↦ by simp [y]
    rwa [h1, h2] at e
  obtain ⟨ρ, hρ⟩ := (TGL2BirCurveGeneric.generically_eval_ne_zero hd).exists_point
  obtain ⟨ρ', hρ'⟩ := (TGL2BirCurveGeneric.generically_eval_ne_zero ha).exists_point
  have h00 : ∀ p p' : Fin 1 → K, eval p (A 0 0) = eval p' (A 0 0) := fun p p' ↦
    mul_right_cancel₀ hρ ((hall p ρ).trans (hall p' ρ).symm)
  have h11 : ∀ p p' : Fin 1 → K, eval p (A 1 1) = eval p' (A 1 1) := fun p p' ↦
    mul_left_cancel₀ hρ' ((hall ρ' p).trans (hall ρ' p').symm)
  exact false_of_const _ (const_of_eval A h00 hb hc h11) hloc

omit [Infinite K] in
/-- With both off-diagonal entries zero, every input solves its own local equation. -/
theorem localEquation_self_of_diag (A : Matrix (Fin 2) (Fin 2) (MvPolynomial (Fin 1) K))
    (hb : A 0 1 = 0) (hc : A 1 0 = 0) (q : Triple (Fin 1 → K)) :
    LocalEquation (evalBlock A) q q := by
  unfold LocalEquation
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [emb12, emb13, emb23, evalBlock, Matrix.mul_apply, Fin.sum_univ_succ, hb, hc] <;> ring

variable [IsAlgClosed K] [CharZero K]

/-- `[[0, 1], [1, d]]`, `d ≠ 0`. -/
theorem lower_hirota_case (A : Matrix (Fin 2) (Fin 2) (MvPolynomial (Fin 1) K))
    (ha : A 0 0 = 0) (hb : A 0 1 = 1) (hc : A 1 0 = 1) (hd : A 1 1 ≠ 0)
    (R R' : Triple (Fin 1 → K) → Triple (Fin 1 → K))
    (hloc : Generically fun y : Fin 3 × Fin 1 → K ↦
      ∀ q', LocalEquation (evalBlock A) (tripleOf y) q' ↔ q' = R (tripleOf y))
    (hinv : Generically fun y : Fin 3 × Fin 1 → K ↦
      ∀ q, LocalEquation (evalBlock A) q (tripleOf y) ↔ q = R' (tripleOf y)) :
    Generically fun x : Fin 6 × Fin 1 → K ↦ leftPath R (stateOf x) = rightPath R (stateOf x) := by
  have hU := generically_uniqueAt A R hloc
  rw [ha, hb, hc, toPoly_zero, toPoly_one] at hU
  obtain ⟨δ₁, δ₀, hδ⟩ := linear_of_natDegree_le_one
    (natDegree_le_one_hirota_lower _ (toPoly_ne_zero hd) _ hU)
  by_cases hδ₁ : δ₁ = 0
  · rw [hδ₁, C_0, zero_mul, zero_add] at hδ
    exact (false_of_const _ (const_of_eval A (eval_const_of_eq (ha.trans C_0.symm))
      (eval_const_of_eq (hb.trans C_1.symm)) (eval_const_of_eq (hc.trans C_1.symm))
      (eval_const_of_eq hδ)) hloc).elim
  · exact hirota_lower A hδ₁ ha hb hc hδ R R' hloc hinv

/-- `[[a, 1], [1, 0]]`, `a ≠ 0`. -/
theorem upper_hirota_case (A : Matrix (Fin 2) (Fin 2) (MvPolynomial (Fin 1) K))
    (ha : A 0 0 ≠ 0) (hb : A 0 1 = 1) (hc : A 1 0 = 1) (hd : A 1 1 = 0)
    (R R' : Triple (Fin 1 → K) → Triple (Fin 1 → K))
    (hloc : Generically fun y : Fin 3 × Fin 1 → K ↦
      ∀ q', LocalEquation (evalBlock A) (tripleOf y) q' ↔ q' = R (tripleOf y))
    (hinv : Generically fun y : Fin 3 × Fin 1 → K ↦
      ∀ q, LocalEquation (evalBlock A) q (tripleOf y) ↔ q = R' (tripleOf y)) :
    Generically fun x : Fin 6 × Fin 1 → K ↦ leftPath R (stateOf x) = rightPath R (stateOf x) := by
  have hU := generically_uniqueAt A R hloc
  rw [hd, hb, hc, toPoly_zero, toPoly_one] at hU
  obtain ⟨α, β, hα⟩ := linear_of_natDegree_le_one
    (natDegree_le_one_hirota_upper _ (toPoly_ne_zero ha) _ hU)
  by_cases hα₁ : α = 0
  · rw [hα₁, C_0, zero_mul, zero_add] at hα
    exact (false_of_const _ (const_of_eval A (eval_const_of_eq hα)
      (eval_const_of_eq (hb.trans C_1.symm)) (eval_const_of_eq (hc.trans C_1.symm))
      (eval_const_of_eq (hd.trans C_0.symm))) hloc).elim
  · exact hirota_upper A hα₁ hα hb hc hd R R' hloc hinv

/-- **Both off-diagonal entries constant.** -/
theorem constant_case (A : Matrix (Fin 2) (Fin 2) (MvPolynomial (Fin 1) K)) {b₀ c₀ : K}
    (hb : A 0 1 = C b₀) (hc : A 1 0 = C c₀) (hdet : A.det ≠ 0)
    (R R' : Triple (Fin 1 → K) → Triple (Fin 1 → K))
    (hloc : Generically fun y : Fin 3 × Fin 1 → K ↦
      ∀ q', LocalEquation (evalBlock A) (tripleOf y) q' ↔ q' = R (tripleOf y))
    (hinv : Generically fun y : Fin 3 × Fin 1 → K ↦
      ∀ q, LocalEquation (evalBlock A) q (tripleOf y) ↔ q = R' (tripleOf y)) :
    Generically fun x : Fin 6 × Fin 1 → K ↦ leftPath R (stateOf x) = rightPath R (stateOf x) := by
  -- entry `(0,2)` at generic output
  have hprodB : b₀ ≠ 0 → Generically fun y : Fin 3 × Fin 1 → K ↦
      eval (tripleOf y).1 (A 0 0) * eval (tripleOf y).2.2 (A 1 1) = 1 - b₀ := fun hb0 ↦
    hinv.mono fun y hy ↦ by
      have e := entry02 A ((hy _).mpr rfl)
      rw [hb] at e
      simp only [eval_C] at e
      have e' : b₀ * (eval (tripleOf y).1 (A 0 0) * eval (tripleOf y).2.2 (A 1 1) - (1 - b₀)) =
          0 := by linear_combination -e
      exact sub_eq_zero.mp ((mul_eq_zero.mp e').resolve_left hb0)
  -- entry `(2,0)` at generic input
  have hprodC : c₀ ≠ 0 → Generically fun y : Fin 3 × Fin 1 → K ↦
      eval (tripleOf y).1 (A 0 0) * eval (tripleOf y).2.2 (A 1 1) = 1 - c₀ := fun hc0 ↦
    hloc.mono fun y hy ↦ by
      have e := entry20 A ((hy _).mpr rfl)
      rw [hc] at e
      simp only [eval_C] at e
      have e' : c₀ * (eval (tripleOf y).1 (A 0 0) * eval (tripleOf y).2.2 (A 1 1) - (1 - c₀)) =
          0 := by linear_combination -e
      exact sub_eq_zero.mp ((mul_eq_zero.mp e').resolve_left hc0)
  have hbc := eval_const_of_eq hb
  have hcc := eval_const_of_eq hc
  have hzero : (A 0 0 = 0 ∨ A 1 1 = 0) → b₀ ≠ 0 ∧ c₀ ≠ 0 := by
    intro h
    have hm : A.det = -(C b₀ * C c₀) := by
      rw [Matrix.det_fin_two, hb, hc]
      rcases h with h | h <;> rw [h] <;> ring
    refine ⟨fun h0 ↦ hdet ?_, fun h0 ↦ hdet ?_⟩ <;> rw [hm, h0] <;> simp
  -- the value `1` of a constant from `x ↦ 0 = 1 - x`
  have one_of : ∀ {r : K}, (Generically fun y : Fin 3 × Fin 1 → K ↦
      eval (tripleOf y).1 (A 0 0) * eval (tripleOf y).2.2 (A 1 1) = 1 - r) →
      (A 0 0 = 0 ∨ A 1 1 = 0) → r = 1 := by
    intro r h hz
    obtain ⟨y, hy⟩ := h.exists_point
    rcases hz with hz | hz <;> rw [hz, map_zero] at hy <;> simp only [zero_mul, mul_zero] at hy <;>
      linear_combination hy
  by_cases hc0 : c₀ = 0
  · by_cases hb0 : b₀ = 0
    · -- diagonal blocks
      have hb' : A 0 1 = 0 := by rw [hb, hb0, C_0]
      have hc' : A 1 0 = 0 := by rw [hc, hc0, C_0]
      exact generically_tetrahedron_of_id
        (hloc.mono fun y hy ↦ ((hy _).mp (localEquation_self_of_diag A hb' hc' _)).symm)
    · exfalso
      have ha : A 0 0 ≠ 0 := fun h ↦ (hzero (Or.inl h)).2 hc0
      have hd : A 1 1 ≠ 0 := fun h ↦ (hzero (Or.inr h)).2 hc0
      exact false_of_prod A hbc hcc ha hd (hprodB hb0) hloc
  · have hP := hprodC hc0
    by_cases ha : A 0 0 = 0
    · have hd : A 1 1 ≠ 0 := fun hd ↦ false_of_zero_diag A hdet ha hd R hloc
      have hc1 : c₀ = 1 := one_of hP (Or.inl ha)
      have hb1 : b₀ = 1 := one_of (hprodB (hzero (Or.inl ha)).1) (Or.inl ha)
      exact lower_hirota_case A ha (by rw [hb, hb1, C_1]) (by rw [hc, hc1, C_1]) hd R R' hloc hinv
    · by_cases hd : A 1 1 = 0
      · have hc1 : c₀ = 1 := one_of hP (Or.inr hd)
        have hb1 : b₀ = 1 := one_of (hprodB (hzero (Or.inr hd)).1) (Or.inr hd)
        exact upper_hirota_case A ha (by rw [hb, hb1, C_1]) (by rw [hc, hc1, C_1]) hd R R'
          hloc hinv
      · exact (false_of_prod A hbc hcc ha hd hP hloc).elim

end Constant

section Main

variable [IsAlgClosed K] [CharZero K]

/-- **T-GL2-BIR on the affine line.** Over every algebraically closed field of characteristic
zero, for every polynomial `2 × 2` family `A` on `𝔸¹` with `det A ≠ 0` whose original local
equation has generically exactly one output `R` and generically exactly one input `R'`, the
local map `R` satisfies the tetrahedron equation at a generic state. -/
theorem birationalClaim_one : TGL2Birational.BirationalClaim K 1 := by
  intro A R R' hdet hloc hinv
  obtain ⟨hc1, hb1⟩ :=
    TGL2BirCurveClass.birationalClaim_hyp_natDegree_le_one A R R' hdet hloc hinv
  obtain ⟨c₁, c₀, hc⟩ := linear_of_natDegree_le_one hc1
  obtain ⟨b₁, b₀, hb⟩ := linear_of_natDegree_le_one hb1
  by_cases hc₁ : c₁ = 0
  · by_cases hb₁ : b₁ = 0
    · rw [hc₁, C_0, zero_mul, zero_add] at hc
      rw [hb₁, C_0, zero_mul, zero_add] at hb
      exact constant_case A hb hc hdet R R' hloc hinv
    · by_cases ha : A 0 0 = 0
      · exact zeroCorner_upperRight A hb₁ hb
          (Or.inl ⟨ha, fun hd ↦ false_of_zero_diag A hdet ha hd R hloc⟩) hdet R R' hloc hinv
      · by_cases hd : A 1 1 = 0
        · exact zeroCorner_upperRight A hb₁ hb (Or.inr ⟨hd, ha⟩) hdet R R' hloc hinv
        · exact TGL2BirCurveGeneric2.birationalClaim_upperRight A hb₁ hb ha hd R R' hdet hloc hinv
  · by_cases ha : A 0 0 = 0
    · exact (zeroCorner_lowerLeft A hc₁ hc
        (Or.inl ⟨ha, fun hd ↦ false_of_zero_diag A hdet ha hd R hloc⟩) hdet R R' hloc hinv).2.2
    · by_cases hd : A 1 1 = 0
      · exact (zeroCorner_lowerLeft A hc₁ hc (Or.inr ⟨hd, ha⟩) hdet R R' hloc hinv).2.2
      · exact TGL2BirCurveGeneric2.birationalClaim_lowerLeft A hc₁ hc ha hd R R' hdet hloc hinv

end Main

end IntegrableSystems.Simplex.TGL2BirCurveFinal
