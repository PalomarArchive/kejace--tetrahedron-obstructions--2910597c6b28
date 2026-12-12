module

public import IntegrableSystems.Simplex.TrackT.GroupLocalCancellation

/-!
# Removing duplicate labels from the group refactorization problem

The common factor equality relation defines an image carrier. The original local
map descends to this carrier with injective factors, and tetrahedron consistency
on the image recovers the original endpoints using actual-output separation.
-/

@[expose] public section

noncomputable section

namespace IntegrableSystems.Simplex.TrackT.GroupLabelReduction

open RefactorizationPrinciple LocalUniqueness GroupTetrahedronMaps GroupLocalCancellation

variable {X M : Type*}
variable (L : Fin 6 → X → M)

/-- The image of the first factor, used as the carrier of distinct labels. -/
abbrev Labels := Set.range (L 0)

/-- Send a label to its first-factor value. -/
def project (x : X) : Labels L := ⟨L 0 x, x, rfl⟩

/-- Choose one representative of an image label. -/
def representative (a : Labels L) : X := a.property.choose

theorem representative_value (a : Labels L) :
    L 0 (representative L a) = a.val := a.property.choose_spec

@[simp] theorem project_representative (a : Labels L) :
    project L (representative L a) = a := Subtype.ext (representative_value L a)

/-- Apply a carrier map to the three coordinates. -/
def mapTriple {A B : Type*} (f : A → B) (q : Triple A) : Triple B :=
  (f q.1, f q.2.1, f q.2.2)

/-- The factor family on distinct labels. -/
def reducedFactors (p : Fin 6) (a : Labels L) : M := L p (representative L a)

/-- The local map on distinct labels. -/
def reducedMap (R : Triple X → Triple X) (q : Triple (Labels L)) : Triple (Labels L) :=
  mapTriple (project L) (R (mapTriple (representative L) q))

variable {L} {R : Triple X → Triple X}
variable [Monoid M] [IsLeftCancelMul M] [IsRightCancelMul M]

/-- Choosing representatives preserves every factor, not just the first one. -/
theorem factor_representative_project (hu : UniqueLocalSolution L R) (p : Fin 6) (a : X) :
    L p (representative L (project L a)) = L p a :=
  (factor_eq_iff_first hu p _ _).mpr (representative_value L (project L a))

/-- All six factors on the image carrier are injective. -/
theorem reducedFactors_injective (hu : UniqueLocalSolution L R) (p : Fin 6) :
    Function.Injective (reducedFactors L p) := by
  intro a b hab
  apply Subtype.ext
  have h := (factor_eq_iff_first hu p _ _).mp hab
  simpa only [representative_value] using h

/-- The original local output depends only on the image labels, as an exact X-valued triple. -/
theorem map_representative_project (hu : UniqueLocalSolution L R) (q : Triple X) :
    R (mapTriple (representative L) (mapTriple (project L) q)) = R q := by
  apply (map_eq_iff_input_product_eq (first_face_iff hu) _ _).mpr
  simp only [mapTriple, factor_representative_project hu]

/-- Projection commutes with the local update. -/
theorem project_map (hu : UniqueLocalSolution L R) (q : Triple X) :
    mapTriple (project L) (R q) = reducedMap L R (mapTriple (project L) q) := by
  simp only [reducedMap, map_representative_project hu]

/-- Each original output is the chosen representative of its image label. -/
theorem representative_project_map (hu : UniqueLocalSolution L R) (q : Triple X) :
    mapTriple (representative L) (mapTriple (project L) (R q)) = R q := by
  apply Prod.ext
  · exact first_output_separated_all hu 0 q _ (representative_value L _)
  · apply Prod.ext
    · exact second_output_separated_all hu 0 q _ (representative_value L _)
    · exact third_output_separated_all hu 0 q _ (representative_value L _)

private theorem reduced_local_iff (hu : UniqueLocalSolution L R) (i j k : Fin 6)
    (h : ∀ q q', LocalRelation L i j k q q' ↔ q' = R q)
    (q q' : Triple (Labels L)) :
    LocalRelation (reducedFactors L) i j k q q' ↔ q' = reducedMap L R q := by
  change LocalRelation L i j k (mapTriple (representative L) q)
    (mapTriple (representative L) q') ↔ _
  rw [h]
  constructor
  · intro he
    have hp := congrArg (mapTriple (project L)) he
    simpa only [mapTriple, project_representative, reducedMap] using hp
  · intro he
    rw [he]
    exact representative_project_map hu _

omit [IsLeftCancelMul M] [IsRightCancelMul M] in
/-- All three disjoint commutations descend to the image carrier. -/
theorem reduced_disjointCommute (hc : DisjointCommute L) :
    DisjointCommute (reducedFactors L) :=
  ⟨fun a b ↦ hc.plane12_34 (representative L a) (representative L b),
    fun a b ↦ hc.plane13_24 (representative L a) (representative L b),
    fun a b ↦ hc.plane23_14 (representative L a) (representative L b)⟩

/-- The image carrier satisfies every original local existence and uniqueness clause. -/
theorem reduced_uniqueLocalSolution (hu : UniqueLocalSolution L R) :
    UniqueLocalSolution (reducedFactors L) (reducedMap L R) := by
  have h₁ := reduced_local_iff hu 0 1 2 (first_face_iff hu)
  have h₂ := reduced_local_iff hu 0 3 4 (fun q q' ↦
    ⟨hu.unique124 q q', fun hq ↦ hq.symm ▸ hu.refactorizes.face124 q trivial⟩)
  have h₃ := reduced_local_iff hu 1 3 5 (fun q q' ↦
    ⟨hu.unique134 q q', fun hq ↦ hq.symm ▸ hu.refactorizes.face134 q trivial⟩)
  have h₄ := reduced_local_iff hu 2 4 5 (fun q q' ↦
    ⟨hu.unique234 q q', fun hq ↦ hq.symm ▸ hu.refactorizes.face234 q trivial⟩)
  exact ⟨⟨fun q _ ↦ (h₁ q _).mpr rfl, fun q _ ↦ (h₂ q _).mpr rfl,
    fun q _ ↦ (h₃ q _).mpr rfl, fun q _ ↦ (h₄ q _).mpr rfl⟩,
    fun q q' ↦ (h₁ q q').mp, fun q q' ↦ (h₂ q q').mp,
    fun q q' ↦ (h₃ q q').mp, fun q q' ↦ (h₄ q q').mp⟩

private theorem project_onTriple (hu : UniqueLocalSolution L R) (s : State X)
    (i j k : Fin 6) :
    project L ∘ onTriple R i j k s =
      onTriple (reducedMap L R) i j k (project L ∘ s) := by
  have he := project_map hu (readTriple s i j k)
  have h0 := congrArg Prod.fst he
  have h1 := congrArg (fun q ↦ q.2.1) he
  have h2 := congrArg (fun q ↦ q.2.2) he
  simp only [mapTriple, readTriple] at h0 h1 h2
  simp only [onTriple, Function.comp_update, readTriple, Function.comp_apply, h0, h1, h2]

/-- Projection intertwines both actual four-step paths. -/
theorem project_paths (hu : UniqueLocalSolution L R) (s : State X) :
    project L ∘ leftPath R s = leftPath (reducedMap L R) (project L ∘ s) ∧
      project L ∘ rightPath R s = rightPath (reducedMap L R) (project L ∘ s) := by
  constructor <;> simp only [leftPath, rightPath, step₁₂₃, step₁₂₄, step₁₃₄, step₂₃₄,
    project_onTriple hu]

/-- Tetrahedron consistency on the image carrier is equivalent to consistency on
the original carrier. Recovery uses separated actual outputs, not product injectivity. -/
theorem reduced_isTetrahedronMap_iff (hu : UniqueLocalSolution L R) :
    IsTetrahedronMap (reducedMap L R) ↔ IsTetrahedronMap R := by
  constructor
  · intro ht s
    have hp := project_paths hu s
    have he := hp.1.trans ((ht _).trans hp.2.symm)
    funext i
    have hi := congrArg (fun f ↦ (f i).val) he
    exact (leftPath_output_separated hu 0 i s _ hi.symm).symm
  · intro ht s
    have hp := project_paths hu (representative L ∘ s)
    have hs : project L ∘ (representative L ∘ s) = s := by
      funext i
      exact project_representative L _
    rw [hs] at hp
    exact hp.1.symm.trans ((congrArg (fun t ↦ project L ∘ t) (ht _)).trans hp.2)

/-- It suffices to prove the injectively labelled case on the canonical image carrier.
No injectivity assumption on the original factor family is added. -/
theorem tetrahedron_of_injective_label_case (hc : DisjointCommute L)
    (hu : UniqueLocalSolution L R)
    (h : ∀ (F : Fin 6 → Labels L → M) (T : Triple (Labels L) → Triple (Labels L)),
      (∀ p, Function.Injective (F p)) → DisjointCommute F →
        UniqueLocalSolution F T → IsTetrahedronMap T) : IsTetrahedronMap R :=
  (reduced_isTetrahedronMap_iff hu).mp
    (h _ _ (reducedFactors_injective hu) (reduced_disjointCommute hc)
      (reduced_uniqueLocalSolution hu))

/-- The injectively labelled version of the original arbitrary-group obligation. -/
def InjectiveGroupFolkloreObligation : Prop :=
  ∀ (X G : Type) [Group G] (L : Fin 6 → X → G) (R : Triple X → Triple X),
    (∀ p, Function.Injective (L p)) → DisjointCommute L →
      UniqueLocalSolution L R → IsTetrahedronMap R

/-- The original T-GROUP target is equivalent to its injectively labelled version.
The equivalence does not assert either of these still-open obligations. -/
theorem groupFolkloreObligation_iff_injective :
    LaxFamilyObstruction.GroupFolkloreObligation ↔ InjectiveGroupFolkloreObligation := by
  constructor
  · intro h X G _ L R _ hc hu
    exact h X G L R hc hu
  · intro h X G _ L R hc hu
    exact tetrahedron_of_injective_label_case hc hu (h (Labels L) G)

end IntegrableSystems.Simplex.TrackT.GroupLabelReduction
