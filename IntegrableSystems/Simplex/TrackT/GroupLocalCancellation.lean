module

public import IntegrableSystems.Simplex.LocalUniqueness
public import IntegrableSystems.Simplex.TrackT.FiniteRankOneLaxCounterexample

/-!
# Cancellation constraints on globally unique local refactorizations

The hypotheses are the literal local relation on one face, for every input and
candidate output. Cancellation constrains collisions of the local map and excludes
the seven-label singular Lax map from any group-valued realization. No general
tetrahedron conclusion or reverse-uniqueness hypothesis is asserted here.
-/

@[expose] public section

namespace IntegrableSystems.Simplex.TrackT.GroupLocalCancellation

open GroupTetrahedronMaps RefactorizationPrinciple LocalUniqueness

variable {X M : Type*} [Monoid M]
variable {L : Fin 6 → X → M} {R : Triple X → Triple X} {i j k : Fin 6}

/-- Under the original local iff, equal outputs mean exactly equal reversed input products. -/
theorem map_eq_iff_input_product_eq
    (h : ∀ q q', LocalRelation L i j k q q' ↔ q' = R q) (q r : Triple X) :
    R q = R r ↔
      L k q.2.2 * L j q.2.1 * L i q.1 = L k r.2.2 * L j r.2.1 * L i r.1 := by
  have hq : L k q.2.2 * L j q.2.1 * L i q.1 =
      L i (R q).1 * L j (R q).2.1 * L k (R q).2.2 := (h q (R q)).mpr rfl
  simpa only [← hq] using (h r (R q)).symm.trans eq_comm

/-- Cancellation identifies collisions on a third-coordinate input section exactly. -/
theorem third_section_eq_iff [IsRightCancelMul M]
    (h : ∀ q q', LocalRelation L i j k q q' ↔ q' = R q) (x y z z' : X) :
    R (x, y, z) = R (x, y, z') ↔ L k z = L k z' := by
  simpa only [mul_right_cancel_iff] using
    map_eq_iff_input_product_eq h (x, y, z) (x, y, z')

/-- A constant third output factor contradicts global uniqueness on a nontrivial carrier. -/
theorem subsingleton_of_third_factor_constant
    (h : ∀ q q', LocalRelation L i j k q q' ↔ q' = R q)
    (hc : ∀ a b, L k a = L k b) : Subsingleton X := by
  refine ⟨fun a b ↦ ?_⟩
  have hout (z : X) : ((R (a, a, a)).1, (R (a, a, a)).2.1, z) = R (a, a, a) :=
    (h (a, a, a) _).mp (by
      simpa only [LocalRelation, hc z (R (a, a, a)).2.2] using
        (h (a, a, a) (R (a, a, a))).mpr rfl)
  exact congrArg (fun q : Triple X ↦ q.2.2) ((hout a).trans (hout b).symm)

/-- One constant third-coordinate input section already forces carrier collapse. -/
theorem subsingleton_of_third_section_constant [IsRightCancelMul M]
    (h : ∀ q q', LocalRelation L i j k q q' ↔ q' = R q) (x y : X)
    (hc : ∀ z z', R (x, y, z) = R (x, y, z')) : Subsingleton X :=
  subsingleton_of_third_factor_constant h fun z z' ↦
    (third_section_eq_iff h x y z z').mp (hc z z')

/-- The seven-label map cannot have even one globally unique face in a cancellative monoid. -/
theorem finite_map_not_local_iff [IsRightCancelMul M]
    (L : Fin 6 → ZMod 7 → M) (i j k : Fin 6) :
    ¬ ∀ q q', LocalRelation L i j k q q' ↔ q' = FiniteRankOneLaxCounterexample.map q := by
  intro h
  exact (by decide : (0 : ZMod 7) ≠ 1)
    ((subsingleton_of_third_section_constant h 0 0 (fun _ _ ↦ rfl)).elim 0 1)

/-- Cancellation identifies collisions on a first-coordinate input section exactly. -/
theorem first_section_eq_iff [IsLeftCancelMul M]
    (h : ∀ q q', LocalRelation L i j k q q' ↔ q' = R q) (x x' y z : X) :
    R (x, y, z) = R (x', y, z) ↔ L i x = L i x' := by
  simpa only [mul_left_cancel_iff] using
    map_eq_iff_input_product_eq h (x, y, z) (x', y, z)

/-- Two-sided cancellation identifies collisions on a middle-coordinate section exactly. -/
theorem second_section_eq_iff [IsLeftCancelMul M] [IsRightCancelMul M]
    (h : ∀ q q', LocalRelation L i j k q q' ↔ q' = R q) (x y y' z : X) :
    R (x, y, z) = R (x, y', z) ↔ L j y = L j y' := by
  simpa only [mul_right_cancel_iff, mul_left_cancel_iff] using
    map_eq_iff_input_product_eq h (x, y, z) (x, y', z)

/-- The original four-face structure supplies the literal iff on its first face. -/
theorem first_face_iff (hu : UniqueLocalSolution L R) (q q' : Triple X) :
    LocalRelation L 0 1 2 q q' ↔ q' = R q :=
  ⟨hu.unique123 q q', fun hq ↦ hq.symm ▸ hu.refactorizes.face123 q trivial⟩

/-- The singular seven-label counterexample cannot satisfy the original four-face group premise. -/
theorem finite_map_not_uniqueLocalSolution [IsRightCancelMul M]
    (L : Fin 6 → ZMod 7 → M) :
    ¬ UniqueLocalSolution L FiniteRankOneLaxCounterexample.map :=
  fun hu ↦ finite_map_not_local_iff L 0 1 2 (first_face_iff hu)

private theorem second_face_iff (hu : UniqueLocalSolution L R) (q q' : Triple X) :
    LocalRelation L 0 3 4 q q' ↔ q' = R q :=
  ⟨hu.unique124 q q', fun hq ↦ hq.symm ▸ hu.refactorizes.face124 q trivial⟩

private theorem third_face_iff (hu : UniqueLocalSolution L R) (q q' : Triple X) :
    LocalRelation L 1 3 5 q q' ↔ q' = R q :=
  ⟨hu.unique134 q q', fun hq ↦ hq.symm ▸ hu.refactorizes.face134 q trivial⟩

private theorem fourth_face_iff (hu : UniqueLocalSolution L R) (q q' : Triple X) :
    LocalRelation L 2 4 5 q q' ↔ q' = R q :=
  ⟨hu.unique234 q q', fun hq ↦ hq.symm ▸ hu.refactorizes.face234 q trivial⟩

/-- All six factor label maps have the same equality relation, derived from the original
four-face uniqueness and cancellation. No disjoint commutation or label injectivity is assumed. -/
theorem factor_eq_iff_first [IsLeftCancelMul M] [IsRightCancelMul M]
    (hu : UniqueLocalSolution L R) (p : Fin 6) (a b : X) :
    L p a = L p b ↔ L 0 a = L 0 b := by
  have h01 : L 1 a = L 1 b ↔ L 0 a = L 0 b :=
    (first_section_eq_iff (third_face_iff hu) a b a a).symm.trans
      (first_section_eq_iff (first_face_iff hu) a b a a)
  have h02 : L 2 a = L 2 b ↔ L 0 a = L 0 b :=
    (first_section_eq_iff (fourth_face_iff hu) a b a a).symm.trans
      (first_section_eq_iff (first_face_iff hu) a b a a)
  fin_cases p
  · exact Iff.rfl
  · exact h01
  · exact h02
  · exact ((second_section_eq_iff (second_face_iff hu) a a b a).symm.trans
      (second_section_eq_iff (first_face_iff hu) a a b a)).trans h01
  · exact ((third_section_eq_iff (second_face_iff hu) a a a b).symm.trans
      (third_section_eq_iff (first_face_iff hu) a a a b)).trans h02
  · exact ((third_section_eq_iff (third_face_iff hu) a a a b).symm.trans
      (third_section_eq_iff (first_face_iff hu) a a a b)).trans h02

/-- The equality relation on labels is independent of the chosen factor. -/
theorem factor_eq_iff [IsLeftCancelMul M] [IsRightCancelMul M]
    (hu : UniqueLocalSolution L R) (p q : Fin 6) (a b : X) :
    L p a = L p b ↔ L q a = L q b :=
  (factor_eq_iff_first hu p a b).trans (factor_eq_iff_first hu q a b).symm

/-- Every actual third output has a singleton fibre for its output factor. -/
theorem third_output_separated
    (h : ∀ q q', LocalRelation L i j k q q' ↔ q' = R q) (q : Triple X) (a : X)
    (ha : L k a = L k (R q).2.2) : a = (R q).2.2 := by
  have hout : ((R q).1, (R q).2.1, a) = R q := (h q _).mp (by
    simpa only [LocalRelation, ha] using (h q (R q)).mpr rfl)
  exact congrArg (fun t : Triple X ↦ t.2.2) hout

/-- Every actual first output has a singleton fibre for its output factor. -/
theorem first_output_separated
    (h : ∀ q q', LocalRelation L i j k q q' ↔ q' = R q) (q : Triple X) (a : X)
    (ha : L i a = L i (R q).1) : a = (R q).1 := by
  have hout : (a, (R q).2.1, (R q).2.2) = R q := (h q _).mp (by
    simpa only [LocalRelation, ha] using (h q (R q)).mpr rfl)
  exact congrArg (fun t : Triple X ↦ t.1) hout

/-- Every actual middle output has a singleton fibre for its output factor. -/
theorem second_output_separated
    (h : ∀ q q', LocalRelation L i j k q q' ↔ q' = R q) (q : Triple X) (a : X)
    (ha : L j a = L j (R q).2.1) : a = (R q).2.1 := by
  have hout : ((R q).1, a, (R q).2.2) = R q := (h q _).mp (by
    simpa only [LocalRelation, ha] using (h q (R q)).mpr rfl)
  exact congrArg (fun t : Triple X ↦ t.2.1) hout

/-- The common label equivalence separates actual first outputs in every factor. -/
theorem first_output_separated_all [IsLeftCancelMul M] [IsRightCancelMul M]
    (hu : UniqueLocalSolution L R) (p : Fin 6) (q : Triple X) (a : X)
    (ha : L p a = L p (R q).1) : a = (R q).1 :=
  first_output_separated (first_face_iff hu) q a ((factor_eq_iff hu p 0 _ _).mp ha)

/-- The common label equivalence separates actual middle outputs in every factor. -/
theorem second_output_separated_all [IsLeftCancelMul M] [IsRightCancelMul M]
    (hu : UniqueLocalSolution L R) (p : Fin 6) (q : Triple X) (a : X)
    (ha : L p a = L p (R q).2.1) : a = (R q).2.1 :=
  second_output_separated (first_face_iff hu) q a ((factor_eq_iff hu p 1 _ _).mp ha)

/-- The common label equivalence separates actual third outputs in every factor. -/
theorem third_output_separated_all [IsLeftCancelMul M] [IsRightCancelMul M]
    (hu : UniqueLocalSolution L R) (p : Fin 6) (q : Triple X) (a : X)
    (ha : L p a = L p (R q).2.2) : a = (R q).2.2 :=
  third_output_separated (first_face_iff hu) q a ((factor_eq_iff hu p 2 _ _).mp ha)

/-- On two labels, the original four-face premise forces each factor to be injective. -/
theorem bool_factor_injective [IsLeftCancelMul M] [IsRightCancelMul M]
    {L : Fin 6 → Bool → M} {R : Triple Bool → Triple Bool}
    (hu : UniqueLocalSolution L R) (p : Fin 6) : Function.Injective (L p) := by
  intro a b hab
  by_contra hn
  have hc : ∀ x y, L 2 x = L 2 y := by
    intro x y
    have h2 : L 2 a = L 2 b := (factor_eq_iff hu p 2 a b).mp hab
    cases a <;> cases b <;> cases x <;> cases y <;> simp_all
  have hs := subsingleton_of_third_factor_constant (first_face_iff hu) hc
  exact hn (hs.elim a b)

/-- Every final coordinate on the left path is separated by every individual factor map.
This is coordinatewise separation, not injectivity of the six-factor product. -/
theorem leftPath_output_separated [IsLeftCancelMul M] [IsRightCancelMul M]
    (hu : UniqueLocalSolution L R) (p i : Fin 6) (x : State X) (a : X)
    (ha : L p a = L p (leftPath R x i)) : a = leftPath R x i := by
  fin_cases i <;>
    simp only [leftPath, step₁₂₃, step₁₂₄, step₁₃₄, step₂₃₄, onTriple, readTriple,
      Function.update_apply, Fin.reduceEq, ite_true, ite_false] at ha ⊢
  all_goals first
    | exact first_output_separated_all hu p _ _ ha
    | exact second_output_separated_all hu p _ _ ha
    | exact third_output_separated_all hu p _ _ ha

end IntegrableSystems.Simplex.TrackT.GroupLocalCancellation
