module

public import IntegrableSystems.Simplex.LocalUniqueness

/-!
# Commuting-factor control for the group folklore obligation

If the three factors of the first local face commute at every input, the input
itself solves the reversed local relation. Original local uniqueness therefore
forces the map to be the identity. This settles the commutative-monoid subcase
of the original folklore predicate, without any product-injectivity assumption.
The arbitrary noncommutative group and field-valued Lax obligations remain open.
-/

@[expose] public section

namespace IntegrableSystems.Simplex.TrackT.CommutingLocalControl

open RefactorizationPrinciple LocalUniqueness GroupTetrahedronMaps

variable {X M : Type*} [Monoid M]

/-- Pairwise commuting factors satisfy the original local relation with unchanged output. -/
theorem localRelation_self_of_commute (L : Fin 6 → X → M) (i j k : Fin 6)
    (q : Triple X) (hij : Commute (L i q.1) (L j q.2.1))
    (hik : Commute (L i q.1) (L k q.2.2))
    (hjk : Commute (L j q.2.1) (L k q.2.2)) : LocalRelation L i j k q q := by
  unfold LocalRelation
  calc
    L k q.2.2 * L j q.2.1 * L i q.1 = L j q.2.1 * L k q.2.2 * L i q.1 := by rw [hjk.eq]
    _ = L j q.2.1 * (L k q.2.2 * L i q.1) := mul_assoc _ _ _
    _ = L j q.2.1 * (L i q.1 * L k q.2.2) := by rw [hik.eq]
    _ = (L j q.2.1 * L i q.1) * L k q.2.2 := (mul_assoc _ _ _).symm
    _ = L i q.1 * L j q.2.1 * L k q.2.2 := by rw [hij.eq]

/-- Commutation on just the first face, together with the original uniqueness predicate,
forces the common local map to be the identity. No cancellation or disjoint commutation is needed. -/
theorem eq_id_of_first_face_commute (L : Fin 6 → X → M) (R : Triple X → Triple X)
    (hu : UniqueLocalSolution L R)
    (hc : ∀ q : Triple X, Commute (L 0 q.1) (L 1 q.2.1) ∧
      Commute (L 0 q.1) (L 2 q.2.2) ∧ Commute (L 1 q.2.1) (L 2 q.2.2)) : R = id := by
  funext q
  exact (hu.unique123 q q (localRelation_self_of_commute L 0 1 2 q
    (hc q).1 (hc q).2.1 (hc q).2.2)).symm

/-- The identity map satisfies the literal four-update tetrahedron equation on every set. -/
theorem isTetrahedronMap_id : IsTetrahedronMap (id : Triple X → Triple X) := by
  have hs (i j k : Fin 6) (x : State X) : onTriple id i j k x = x := by
    simp [onTriple, readTriple]
  intro x
  simp [leftPath, rightPath, step₁₂₃, step₁₂₄, step₁₃₄, step₂₃₄, hs]

/-- The original global folklore implication holds when first-face factors commute. -/
theorem tetrahedron_of_first_face_commute (L : Fin 6 → X → M) (R : Triple X → Triple X)
    (hu : UniqueLocalSolution L R)
    (hc : ∀ q : Triple X, Commute (L 0 q.1) (L 1 q.2.1) ∧
      Commute (L 0 q.1) (L 2 q.2.2) ∧ Commute (L 1 q.2.1) (L 2 q.2.2)) :
    IsTetrahedronMap R := by
  rw [eq_id_of_first_face_commute L R hu hc]
  exact isTetrahedronMap_id

/-- The original folklore predicate is true for every commutative monoid, hence every
abelian group. Noncommutative groups are not covered by this control. -/
theorem folkloreClaim_commMonoid (X M : Type*) [CommMonoid M] : FolkloreClaim X M := by
  intro L R _ hu
  exact tetrahedron_of_first_face_commute L R hu fun q ↦
    ⟨Commute.all _ _, Commute.all _ _, Commute.all _ _⟩

end IntegrableSystems.Simplex.TrackT.CommutingLocalControl
