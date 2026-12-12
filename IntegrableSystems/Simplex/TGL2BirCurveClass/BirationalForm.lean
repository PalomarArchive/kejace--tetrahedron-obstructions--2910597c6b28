module

public import IntegrableSystems.Simplex.TGL2BirCurveClass.Degree
public import IntegrableSystems.Simplex.TGL2Birational.Claim
public import IntegrableSystems.Simplex.TGL2BirCurveGeneric.Dominance

/-!
# The degree bounds in the exact form of `TGL2Birational.BirationalClaim K 1`

`BirationalClaim K 1` takes a `2 × 2` matrix `A` of polynomials on `𝔸¹ = K^{Fin 1}`, labels
`Fin 1 → K`, maps `R, R'` on triples of such labels, `det A ≠ 0`, and generic uniqueness of the
output (`hloc`) and of the input (`hinv`) on the coordinate spaces `Fin 3 × Fin 1 → K`.

`birationalClaim_hyp_natDegree_le_one`: over an algebraically closed field of characteristic
zero these hypotheses force the off-diagonal entries of `A` to have degree at most one, as
polynomials in the one coordinate (`toPoly`, the identification `K[t₀] ≅ K[t]`). This transfers
`natDegree_lowerLeft_le_one_of_generic` and `natDegree_upperRight_le_one_of_generic`
(`Degree.lean`) along the bijection `lbl : K → (Fin 1 → K)`.
-/

@[expose] public section

namespace IntegrableSystems.Simplex.TGL2BirCurveClass

open Polynomial
open IntegrableSystems.Simplex.TrackT.LaxEmbeddingBridge
open IntegrableSystems.Simplex.TGL2Algebraic (Generically evalBlock tripleOf mapTriple)
open IntegrableSystems.Simplex.TGL2BirCurveGeneric.Classification (curveBlock)

variable {K : Type*} [Field K]

/-- A polynomial on `K^{Fin 1}` as a polynomial in one variable. -/
noncomputable def toPoly (p : MvPolynomial (Fin 1) K) : K[X] :=
  MvPolynomial.aeval (fun _ ↦ Polynomial.X) p

theorem eval_toPoly (p : MvPolynomial (Fin 1) K) (t : K) :
    (toPoly p).eval t = MvPolynomial.eval (fun _ ↦ t) p := by
  have h : (Polynomial.evalRingHom t).comp
      (MvPolynomial.aeval (R := K) (fun _ : Fin 1 ↦ (Polynomial.X : K[X]))).toRingHom =
      MvPolynomial.eval (fun _ ↦ t) :=
    MvPolynomial.ringHom_ext (fun r ↦ by simp) (fun i ↦ by simp)
  exact RingHom.congr_fun h p

/-- The label with coordinate `t`. -/
def lbl (t : K) : Fin 1 → K := fun _ ↦ t

omit [Field K] in
theorem lbl_zero (p : Fin 1 → K) : lbl (p 0) = p := funext fun l ↦ by fin_cases l; rfl

theorem toPoly_injective [Infinite K] : Function.Injective (toPoly (K := K)) := by
  intro p q hpq
  refine MvPolynomial.funext fun v ↦ ?_
  rw [← lbl_zero v]
  have e := congrArg (fun r ↦ r.eval (v 0)) hpq
  simp only [eval_toPoly] at e
  exact e

theorem evalBlock_lbl (A : Matrix (Fin 2) (Fin 2) (MvPolynomial (Fin 1) K)) (t : K) :
    evalBlock A (lbl t) =
      curveBlock (toPoly (A 0 0)) (toPoly (A 0 1)) (toPoly (A 1 0)) (toPoly (A 1 1)) t := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [evalBlock, curveBlock, eval_toPoly] <;> rfl

theorem localEquation_lbl (A : Matrix (Fin 2) (Fin 2) (MvPolynomial (Fin 1) K)) (q q' : Triple K) :
    LocalEquation (evalBlock A) (mapTriple lbl q) (mapTriple lbl q') ↔
      LocalEquation
        (curveBlock (toPoly (A 0 0)) (toPoly (A 0 1)) (toPoly (A 1 0)) (toPoly (A 1 1))) q q' := by
  simp only [LocalEquation, mapTriple, evalBlock_lbl]

/-- Labels of a triple, read off at the coordinate `0`. -/
def unlbl (q : Triple (Fin 1 → K)) : Triple K := mapTriple (fun p ↦ p 0) q

omit [Field K] in
theorem mapTriple_lbl_unlbl (q : Triple (Fin 1 → K)) : mapTriple lbl (unlbl q) = q := by
  obtain ⟨x, y, z⟩ := q
  simp [mapTriple, unlbl, lbl_zero]

omit [Field K] in
theorem unlbl_mapTriple_lbl (q : Triple K) : unlbl (mapTriple lbl q) = q := rfl

omit [Field K] in
theorem tripleOf_comp_fst (x : Fin 3 → K) :
    tripleOf (x ∘ Prod.fst : Fin 3 × Fin 1 → K) = mapTriple lbl (x 0, x 1, x 2) := rfl

/-- **Degree bounds from the hypotheses of `BirationalClaim K 1`.** Over an algebraically
closed field of characteristic zero, every polynomial family `A` on the affine line with
`det A ≠ 0`, a generically unique output `R` and a generically unique input `R'` has
off-diagonal entries of degree at most one. -/
theorem birationalClaim_hyp_natDegree_le_one [IsAlgClosed K] [CharZero K]
    (A : Matrix (Fin 2) (Fin 2) (MvPolynomial (Fin 1) K))
    (R R' : Triple (Fin 1 → K) → Triple (Fin 1 → K)) (hA : A.det ≠ 0)
    (hloc : Generically fun x : Fin 3 × Fin 1 → K ↦
      ∀ q' : Triple (Fin 1 → K),
        LocalEquation (evalBlock A) (tripleOf x) q' ↔ q' = R (tripleOf x))
    (hinv : Generically fun x : Fin 3 × Fin 1 → K ↦
      ∀ q : Triple (Fin 1 → K),
        LocalEquation (evalBlock A) q (tripleOf x) ↔ q = R' (tripleOf x)) :
    (toPoly (A 1 0)).natDegree ≤ 1 ∧ (toPoly (A 0 1)).natDegree ≤ 1 := by
  set a := toPoly (A 0 0)
  set b := toPoly (A 0 1)
  set c := toPoly (A 1 0)
  set d := toPoly (A 1 1)
  have hdet : a * d - b * c ≠ 0 := by
    intro h0
    apply hA
    apply toPoly_injective
    rw [Matrix.det_fin_two]
    simp only [toPoly, map_sub, map_mul, map_zero]
    exact h0
  have hf : Function.Injective (Prod.fst : Fin 3 × Fin 1 → Fin 3) := by
    intro p p' h
    exact Prod.ext h (Subsingleton.elim _ _)
  constructor
  · refine natDegree_lowerLeft_le_one_of_generic a b c d hdet (fun q ↦ unlbl (R (mapTriple lbl q)))
      ((TGL2BirCurveGeneric.generically_comp_injective _ hf hloc).mono fun x hx q' ↦ ?_)
    rw [tripleOf_comp_fst] at hx
    show _ ↔ q' = unlbl (R (mapTriple lbl (x 0, x 1, x 2)))
    rw [← localEquation_lbl, hx]
    constructor
    · intro e
      rw [← e]
      rfl
    · intro e
      rw [e, mapTriple_lbl_unlbl]
  · refine natDegree_upperRight_le_one_of_generic a b c d hdet
      (fun q ↦ unlbl (R' (mapTriple lbl q)))
      ((TGL2BirCurveGeneric.generically_comp_injective _ hf hinv).mono fun x hx q₀ ↦ ?_)
    rw [tripleOf_comp_fst] at hx
    show _ ↔ q₀ = unlbl (R' (mapTriple lbl (x 0, x 1, x 2)))
    rw [← localEquation_lbl, hx]
    constructor
    · intro e
      rw [← e]
      rfl
    · intro e
      rw [e, mapTriple_lbl_unlbl]

end IntegrableSystems.Simplex.TGL2BirCurveClass
