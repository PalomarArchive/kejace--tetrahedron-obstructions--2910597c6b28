module

public import IntegrableSystems.Cube.CountingCompletion
public import IntegrableSystems.Simplex.MailletNijhoffCounting

/-!
# From the source indicator identity to canonical cube completion

Reflecting the first four coordinates sends the separately bound source centers
`11110` and `00001` to the canonical bottom and top. Each ordered weight is decoded
using its actual reflected placement, including all coordinate permutations and
reflections. The paired right weight has the same local decoding as its left partner.
Thus no symmetry assumption on the scalar cube relation is needed.

The result remains conditional: an indicator partition identity for these transported
relations, together with unrestricted local unique solvability, implies the canonical
twenty-six-input four-dimensional consistency theorem. General statistical weights
and operator identities do not supply these hypotheses automatically.
-/

@[expose] public section

namespace IntegrableSystems.Simplex.MailletNijhoffCubeBridge

open Cube MailletNijhoffCells
open scoped BigOperators

noncomputable section

variable {P K : Type*}

/-- Reflect precisely the first four bits, leaving the fifth coordinate fixed. -/
def reflect (v : Vertex 5) : Vertex 5 := fun i ↦ if i = 4 then v i else !(v i)

theorem reflect_involutive : Function.Involutive reflect := by
  intro v
  funext i
  by_cases h : i = 4 <;> simp [reflect, h]

/-- The actual source labels in the canonical bottom/top coordinate convention. -/
def canonicalVertex (s : GlobalSite) : Vertex 5 := reflect (globalVertex s)

theorem canonicalVertex_bijective : Function.Bijective canonicalVertex :=
  reflect_involutive.bijective.comp globalVertex_bijective

@[simp] theorem canonicalVertex_left :
    canonicalVertex leftCenter = CountingCompletion.corner false 5 := by decide

@[simp] theorem canonicalVertex_right :
    canonicalVertex rightCenter = CountingCompletion.corner true 5 := by decide

/-- Canonical direction of a left weight; the source order is `4,0,1,2,3`. -/
def direction (w : Fin 5) : Fin 5 := placementDirection (w.castAdd 5)

theorem direction_bijective : Function.Bijective direction := by decide

theorem reverse_direction_bijective :
    Function.Bijective (fun w : Fin 5 ↦ direction w.rev) := by decide

/-- Read the four unfixed coordinates of each actual ordered left weight after reflection. -/
def localVertex (w : Fin 5) (k : Fin 16) : Vertex 4 :=
  Fin.removeNth (direction w) (canonicalVertex (weightSites (w.castAdd 5) k))

theorem localVertex_bijective : ∀ w, Function.Bijective (localVertex w) := by decide

/-- Every source left weight is exactly its corresponding canonical lower face. -/
theorem left_incidence : ∀ w k,
    canonicalVertex (weightSites (w.castAdd 5) k) =
      Fin.insertNth (direction w) false (localVertex w k) := by decide

/-- Reversing the five right weight labels gives the same local order as each left partner,
on the opposite canonical face. This verifies the source permutations and reflections. -/
theorem right_incidence : ∀ w k,
    canonicalVertex (weightSites (Fin.natAdd 5 w) k) =
      Fin.insertNth (direction w.rev) true (localVertex w.rev k) := by decide

/-- The ordered sixteen arguments are equivalent to the full local four-cube. -/
def localEquiv (w : Fin 5) : Fin 16 ≃ Vertex 4 :=
  Equiv.ofBijective (localVertex w) (localVertex_bijective w)

@[simp] theorem localVertex_symm (w : Fin 5) (v : Vertex 4) :
    localVertex w ((localEquiv w).symm v) = v := (localEquiv w).apply_symm_apply v

/-- Transport a source external label to its actual canonical boundary site. -/
def boundaryMap (s : MailletNijhoffCounting.ExternalSite) : CountingCompletion.BoundarySite 4 :=
  ⟨canonicalVertex s.val,
    (fun h ↦ s.property.1 (canonicalVertex_bijective.injective
      (h.trans canonicalVertex_left.symm))),
    (fun h ↦ s.property.2 (canonicalVertex_bijective.injective
      (h.trans canonicalVertex_right.symm)))⟩

theorem boundaryMap_bijective : Function.Bijective boundaryMap := by
  constructor
  · intro s t h
    apply Subtype.ext
    exact canonicalVertex_bijective.injective (congrArg Subtype.val h)
  · intro v
    obtain ⟨s, hs⟩ := canonicalVertex_bijective.surjective v.val
    have hl : s ≠ leftCenter := by
      rintro rfl
      exact v.property.1 (hs.symm.trans canonicalVertex_left)
    have hr : s ≠ rightCenter := by
      rintro rfl
      exact v.property.2 (hs.symm.trans canonicalVertex_right)
    exact ⟨⟨s, hl, hr⟩, Subtype.ext hs⟩

/-- The thirty source labels and thirty canonical boundary vertices are the same data. -/
def boundaryEquiv : MailletNijhoffCounting.ExternalSite ≃ CountingCompletion.BoundarySite 4 :=
  Equiv.ofBijective boundaryMap boundaryMap_bijective

/-- Pull canonical boundary data back to the printed source labels. -/
def transportBoundary (b : CountingCompletion.BoundaryData 4 K) :
    MailletNijhoffCounting.BoundaryData K :=
  fun s ↦ b (boundaryMap s)

/-- Transport covers every source boundary assignment, not only a special class of fields. -/
theorem transportBoundary_surjective :
    Function.Surjective (transportBoundary (K := K)) := by
  intro a
  refine ⟨fun v ↦ a (boundaryEquiv.symm v), ?_⟩
  funext s
  exact congrArg a (boundaryEquiv.symm_apply_apply s)

/-- Filling the source centers commutes with the verified coordinate transport. -/
theorem fill_transport (b : CountingCompletion.BoundaryData 4 K) (l r : K) (s : GlobalSite) :
    MailletNijhoffCounting.fill (transportBoundary b) l r s =
      CountingCompletion.fill b l r (canonicalVertex s) := by
  by_cases hl : s = leftCenter
  · subst s
    simp
  · by_cases hr : s = rightCenter
    · subst s
      simp
    · have hcl : canonicalVertex s ≠ CountingCompletion.corner false 5 := fun h ↦
        hl (canonicalVertex_bijective.injective (h.trans canonicalVertex_left.symm))
      have hcr : canonicalVertex s ≠ CountingCompletion.corner true 5 := fun h ↦
        hr (canonicalVertex_bijective.injective (h.trans canonicalVertex_right.symm))
      simp [MailletNijhoffCounting.fill, CountingCompletion.fill, hl, hr, hcl, hcr,
        transportBoundary, boundaryMap]

/-- Each weight uses the original equation with the actual omitted-direction parameters
and its verified ordered coordinate decoding. No invariance of `Q` is assumed. -/
def transportedRelations (Q : Equation 4 P K) (p : Fin 5 → P) :
    MailletNijhoffCounting.Relations K :=
  fun w a ↦ Q (fun j ↦ p ((direction w).succAbove j))
    (fun v ↦ a ((localEquiv w).symm v))

/-- Decoding a left weight recovers the original equation on its actual lower face. -/
theorem left_relation_iff (Q : Equation 4 P K) (p : Fin 5 → P)
    (f : Vertex 5 → K) (w : Fin 5) :
    transportedRelations Q p w
      (fun k ↦ f (canonicalVertex (weightSites (w.castAdd 5) k))) ↔
      Q (fun j ↦ p ((direction w).succAbove j))
        (fun v ↦ f (Fin.insertNth (direction w) false v)) := by
  unfold transportedRelations
  simp only [left_incidence, localVertex_symm]

/-- The reversed source right label recovers the same equation on the opposite upper face. -/
theorem right_relation_iff (Q : Equation 4 P K) (p : Fin 5 → P)
    (f : Vertex 5 → K) (w : Fin 5) :
    transportedRelations Q p w.rev
      (fun k ↦ f (canonicalVertex (weightSites (Fin.natAdd 5 w) k))) ↔
      Q (fun j ↦ p ((direction w.rev).succAbove j))
        (fun v ↦ f (Fin.insertNth (direction w.rev) true v)) := by
  unfold transportedRelations
  simp only [right_incidence, localVertex_symm]

/-- All source lower relations are exactly all five canonical lower face equations. -/
theorem left_compatible_iff (Q : Equation 4 P K) (p : Fin 5 → P)
    (b : CountingCompletion.BoundaryData 4 K) (c : K) :
    MailletNijhoffCounting.LeftCompatible (transportedRelations Q p) (transportBoundary b) c ↔
      CountingCompletion.HalfCompatible Q p b false c := by
  simp only [MailletNijhoffCounting.LeftCompatible, fill_transport, left_relation_iff,
    CountingCompletion.HalfCompatible]
  constructor
  · intro h i
    obtain ⟨w, rfl⟩ := direction_bijective.surjective i
    exact h w
  · intro h w
    exact h (direction w)

/-- All reversed source upper relations are exactly all five canonical upper face equations. -/
theorem right_compatible_iff (Q : Equation 4 P K) (p : Fin 5 → P)
    (b : CountingCompletion.BoundaryData 4 K) (c : K) :
    MailletNijhoffCounting.RightCompatible (transportedRelations Q p) (transportBoundary b) c ↔
      CountingCompletion.HalfCompatible Q p b true c := by
  simp only [MailletNijhoffCounting.RightCompatible, fill_transport, right_relation_iff,
    CountingCompletion.HalfCompatible]
  constructor
  · intro h i
    obtain ⟨w, rfl⟩ := reverse_direction_bijective.surjective i
    exact h w
  · intro h w
    exact h (direction w.rev)

section Finite

variable [Fintype K]

/-- Reindexing the five actual left weights gives the canonical lower partition sum. -/
theorem leftPartition_eq (Q : Equation 4 P K) (p : Fin 5 → P)
    (b : CountingCompletion.BoundaryData 4 K) :
    MailletNijhoffCounting.leftPartition (transportedRelations Q p) (transportBoundary b) =
      CountingCompletion.partition Q p b false := by
  classical
  unfold MailletNijhoffCounting.leftPartition CountingCompletion.partition
  apply Finset.sum_congr rfl
  intro c _
  refine Fintype.prod_equiv (Equiv.ofBijective direction direction_bijective) _ _ ?_
  intro w
  simp only [MailletNijhoffCounting.indicator, fill_transport, left_relation_iff]
  congr 1

/-- Reindexing the reversed right labels gives the canonical upper partition sum. -/
theorem rightPartition_eq (Q : Equation 4 P K) (p : Fin 5 → P)
    (b : CountingCompletion.BoundaryData 4 K) :
    MailletNijhoffCounting.rightPartition (transportedRelations Q p) (transportBoundary b) =
      CountingCompletion.partition Q p b true := by
  classical
  unfold MailletNijhoffCounting.rightPartition CountingCompletion.partition
  apply Finset.sum_congr rfl
  intro c _
  refine Fintype.prod_equiv
    (Equiv.ofBijective (fun w : Fin 5 ↦ direction w.rev) reverse_direction_bijective) _ _ ?_
  intro w
  simp only [MailletNijhoffCounting.indicator, fill_transport, right_relation_iff]
  congr 1

/-- The source identity is assumed for the actual transported relation family at every
parameter assignment and every thirty-site source boundary. -/
def TransportedPartitionIdentity (Q : Equation 4 P K) : Prop :=
  ∀ (p : Fin 5 → P) (b : MailletNijhoffCounting.BoundaryData K),
    MailletNijhoffCounting.leftPartition (transportedRelations Q p) b =
      MailletNijhoffCounting.rightPartition (transportedRelations Q p) b

/-- The source indicator identity implies exactly the canonical partition hypothesis. -/
theorem partitionIdentity_of_source (Q : Equation 4 P K) (h : TransportedPartitionIdentity Q) :
    CountingCompletion.PartitionIdentity Q := by
  intro p b
  rw [← leftPartition_eq, ← rightPartition_eq]
  exact h p (transportBoundary b)

/-- The two indicator-identity hypotheses are equivalent under the complete boundary
transport; neither side imposes an unmentioned symmetry or boundary restriction. -/
theorem partitionIdentity_iff_source (Q : Equation 4 P K) :
    CountingCompletion.PartitionIdentity Q ↔ TransportedPartitionIdentity Q := by
  constructor
  · intro h p a
    obtain ⟨b, rfl⟩ := transportBoundary_surjective a
    rw [leftPartition_eq, rightPartition_eq]
    exact h p b
  · exact partitionIdentity_of_source Q

/-- With local unique solvability, the source indicator identity for the transported family
gives unique completion from all twenty-six initial values, satisfying all ten actual faces. -/
theorem consistent_of_source_partition (Q : Equation 4 P K)
    (hQ : CountingCompletion.EverySiteSolvable Q) (h : TransportedPartitionIdentity Q) :
    Cube.ConsistentOn Q (fun _ _ ↦ True) :=
  CountingCompletion.consistent_four_of_partition Q hQ (partitionIdentity_of_source Q h)

end Finite

end

end IntegrableSystems.Simplex.MailletNijhoffCubeBridge
