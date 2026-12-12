module

public import IntegrableSystems.Simplex.TrackT.FiniteRankOneLaxCounterexample
public import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar

/-!
# The rank-one Lax counterexample over character-valued fields

The finite label map does not depend on the characteristic of the matrix field.
An injective additive character of `ZMod 7` realizes its exact local relation
over any commutative ring. The standard complex character therefore gives a
characteristic-zero counterexample to the literal original Lax implication.
-/

@[expose] public section

noncomputable section

namespace IntegrableSystems.Simplex.TrackT.CharacterRankOneLaxCounterexample

open GroupTetrahedronMaps RefactorizationPrinciple

variable {K : Type*} [CommRing K]

/-- The original two-by-two matrix family, realized by an additive character. -/
def matrix (χ : AddChar (ZMod 7) K) (x : ZMod 7) : Matrix (Fin 2) (Fin 2) K :=
  !![χ (FiniteRankOneLaxCounterexample.perm x), χ x; 0, 0]

/-- Every member is singular, over every matrix coefficient ring. -/
theorem matrix_det (χ : AddChar (ZMod 7) K) (x : ZMod 7) :
    (matrix χ x).det = 0 := by
  simp [matrix, Matrix.det_fin_two]

/-- Injective character labels give injective matrix labels. -/
theorem matrix_injective (χ : AddChar (ZMod 7) K) (hχ : Function.Injective χ) :
    Function.Injective (matrix χ) := by
  intro x y h
  exact hχ (congrArg (fun M ↦ M 0 1) h)

/-- The literal original matrix equation has exactly the same exponent equations
for every injective character realization. -/
theorem local_iff_exponents (χ : AddChar (ZMod 7) K) (hχ : Function.Injective χ)
    (q q' : Triple (ZMod 7)) :
    (emb12 (matrix χ q'.1) * emb13 (matrix χ q'.2.1) * emb23 (matrix χ q'.2.2) =
      emb23 (matrix χ q.2.2) * emb13 (matrix χ q.2.1) * emb12 (matrix χ q.1)) ↔
      FiniteRankOneLaxCounterexample.perm q'.1 + FiniteRankOneLaxCounterexample.perm q'.2.1 =
        FiniteRankOneLaxCounterexample.perm q.1 + FiniteRankOneLaxCounterexample.perm q.2.1 ∧
      q'.1 + FiniteRankOneLaxCounterexample.perm q'.2.2 =
        q.1 + FiniteRankOneLaxCounterexample.perm q.2.1 ∧ q'.1 + q'.2.2 = q.2.1 := by
  simp [matrix, emb12, emb13, emb23, ← AddChar.map_add_eq_mul,
    hχ.eq_iff, add_comm, and_assoc]
  intro _ _ _
  ext i
  fin_cases i <;> rfl

/-- The original global local iff holds for every input and every candidate output. -/
theorem local_iff_map (χ : AddChar (ZMod 7) K) (hχ : Function.Injective χ)
    (q q' : Triple (ZMod 7)) :
    (emb12 (matrix χ q'.1) * emb13 (matrix χ q'.2.1) * emb23 (matrix χ q'.2.2) =
      emb23 (matrix χ q.2.2) * emb13 (matrix χ q.2.1) * emb12 (matrix χ q.1)) ↔
      q' = FiniteRankOneLaxCounterexample.map q :=
  (local_iff_exponents χ hχ q q').trans (FiniteRankOneLaxCounterexample.exponent_relation_iff q q')

/-- Any injective additive-character realization refutes the exact original predicate. -/
theorem not_folkloreClaimLax (χ : AddChar (ZMod 7) K) (hχ : Function.Injective χ) :
    ¬ LocalUniqueness.FolkloreClaimLax K (ZMod 7) := by
  intro h
  exact FiniteRankOneLaxCounterexample.not_isTetrahedronMap
    (h (matrix χ) FiniteRankOneLaxCounterexample.map (local_iff_map χ hχ))

/-- The complex family uses the standard seventh-root character. -/
def complexMatrix : ZMod 7 → Matrix (Fin 2) (Fin 2) ℂ := matrix ZMod.stdAddChar

/-- Its literal local relation has a unique output everywhere, over characteristic zero. -/
theorem complex_local_iff_map (q q' : Triple (ZMod 7)) :
    (emb12 (complexMatrix q'.1) * emb13 (complexMatrix q'.2.1) * emb23 (complexMatrix q'.2.2) =
      emb23 (complexMatrix q.2.2) * emb13 (complexMatrix q.2.1) * emb12 (complexMatrix q.1)) ↔
      q' = FiniteRankOneLaxCounterexample.map q :=
  local_iff_map ZMod.stdAddChar ZMod.injective_stdAddChar q q'

/-- The complex matrix labels are distinct, even though every matrix is singular. -/
theorem complexMatrix_injective : Function.Injective complexMatrix :=
  matrix_injective ZMod.stdAddChar ZMod.injective_stdAddChar

/-- The original Lax folklore implication already fails over the complex field. -/
theorem not_complex_folkloreClaimLax : ¬ LocalUniqueness.FolkloreClaimLax ℂ (ZMod 7) :=
  not_folkloreClaimLax ZMod.stdAddChar ZMod.injective_stdAddChar

end IntegrableSystems.Simplex.TrackT.CharacterRankOneLaxCounterexample
