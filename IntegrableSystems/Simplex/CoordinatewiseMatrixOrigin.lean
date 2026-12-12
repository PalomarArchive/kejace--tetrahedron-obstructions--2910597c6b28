module

public import IntegrableSystems.Simplex.CoordinatewiseMatrixRigidity

/-!
# Strongly slaved maps without any faithful shared three-by-three origin

Coordinatewise translations have the full four-simplex identity and the accepted strong
slaving predicate. On the full original local domain they admit no faithful shared
three-by-three generator in the prescribed embeddings, even with arbitrary nonrational
matrix entries and arbitrary singular support. The coefficient field need not be the
label ring. Negation is a faithful control for the necessary period-two condition.
-/

@[expose] public section

namespace IntegrableSystems.Simplex.CoordinatewiseMatrixOrigin

open TrackT LocalTetrahedron3x3 CoordinatewiseFourSimplex CoordinatewiseMatrixRigidity

variable {K E : Type*}

/-- A translation with nonzero doubled increment has no faithful shared three-by-three
generator on the full local chart, irrespective of regularity or matrix support. -/
theorem translation_not_faithful [CommRing K] [Field E] (c : K) (hc : c + c ≠ 0)
    (L : K → Matrix (Fin 3) (Fin 3) E) (h : Obeys (shift c) L) :
    ¬ Function.Injective L :=
  CoordinatewiseMatrixRigidity.not_faithful (shift c) (shift_not_involutive c hc) L h

/-- The vector presentation used by the accepted slaving predicate has the same obstruction. -/
theorem vector_not_faithful [Field E] (f : K ≃ K) (hf : ¬ Function.Involutive f)
    (L : (Fin 1 → K) → Matrix (Fin 3) (Fin 3) E) (h : Obeys (vectorEquiv f) L) :
    ¬ Function.Injective L :=
  CoordinatewiseMatrixRigidity.not_faithful (vectorEquiv f)
    (fun hi ↦ hf (involutive_of_vector f hi)) L h

/-- Strong slaving and the full four-simplex identity do not force any faithful shared
three-by-three origin on the full chart. No shape or rationality hypothesis is used. -/
theorem strong_counterexample [CommRing K] [Nontrivial K] [Field E]
    (c : K) (hc : c + c ≠ 0) :
    Slaving.StronglySlavedFourth (vectorMap (shift c)) Set.univ ∧
    (∀ q, FourSimplex.leftPath (vectorMap (shift c)) q =
      FourSimplex.rightPath (vectorMap (shift c)) q) ∧
    ¬ ∃ L : (Fin 1 → K) → Matrix (Fin 3) (Fin 3) E,
      Function.Injective L ∧ Obeys (vectorEquiv (shift c)) L := by
  refine ⟨stronglySlavedFourth _ (shift c).injective, vector_fourSimplex _, ?_⟩
  rintro ⟨L, hL, h⟩
  exact vector_not_faithful (shift c) (shift_not_involutive c hc) L h hL

/-- A characteristic-zero label example; the matrix coefficient field remains arbitrary. -/
theorem rational_strong_counterexample [Field E] :
    Slaving.StronglySlavedFourth (vectorMap (shift (1 : ℚ))) Set.univ ∧
    (∀ q, FourSimplex.leftPath (vectorMap (shift (1 : ℚ))) q =
      FourSimplex.rightPath (vectorMap (shift (1 : ℚ))) q) ∧
    ¬ ∃ L : (Fin 1 → ℚ) → Matrix (Fin 3) (Fin 3) E,
      Function.Injective L ∧ Obeys (vectorEquiv (shift 1)) L :=
  strong_counterexample 1 (by norm_num)

/-- The two-step bound is sharp: over the rationals, negation is nonidentity and has
a faithful singular generator satisfying the literal local equation everywhere. -/
theorem negation_control :
    Function.Injective (fun x : ℚ ↦ shapeA ![x, 0, 0, 0, 0]) ∧
      Obeys (fun x : ℚ ↦ -x) (fun x ↦ shapeA ![x, 0, 0, 0, 0]) ∧
      ∃ x : ℚ, -x ≠ x :=
  ⟨CoordinatewiseFourSimplex.negation_faithful.1,
    CoordinatewiseFourSimplex.negation_faithful.2, 1, by norm_num⟩

end IntegrableSystems.Simplex.CoordinatewiseMatrixOrigin
