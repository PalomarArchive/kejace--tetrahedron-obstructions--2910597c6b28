module

public import IntegrableSystems.Simplex.MailletNijhoffCells
public import Mathlib.Algebra.BigOperators.GroupWithZero.Finset
public import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
public import Mathlib.Algebra.GroupWithZero.Nat

/-!
# Counting completions on the actual Maillet--Nijhoff weight cells

The source's five weights on each side of equation (10) are specialized to natural-number
indicators of five relations. The right side uses those relations in reverse order.
The partition sums count precisely the compatible values of the separately bound center.
An assumed partition identity therefore transfers uniqueness between the two halves.

The thirty external spin values are fixed. This conditional theorem does not produce
a partition identity, a deterministic weight family, or the twenty-six-input BHCC
initial-value theorem. The cell placements are the literal ones verified separately.
-/

@[expose] public section

namespace IntegrableSystems.Simplex.MailletNijhoffCounting

open MailletNijhoffCells
open scoped BigOperators

noncomputable section

variable {X : Type*}

/-- All source labels except the two independently bound central spins. -/
abbrev ExternalSite := {s : GlobalSite // s ≠ leftCenter ∧ s ≠ rightCenter}

/-- The common boundary data of the two five-weight expressions. -/
abbrev BoundaryData (X : Type*) := ExternalSite → X

/-- The source identity has exactly thirty independent external spin positions. -/
theorem externalSite_card : Fintype.card ExternalSite = 30 := by decide

/-- The two distinct bindings of the printed central symbol are distinct labels. -/
theorem center_labels_ne : leftCenter ≠ rightCenter := by decide

/-- Fill both centers while retaining the common external data. -/
def fill (b : BoundaryData X) (l r : X) (s : GlobalSite) : X :=
  if hl : s = leftCenter then l
  else if hr : s = rightCenter then r else b ⟨s, hl, hr⟩

@[simp] theorem fill_left (b : BoundaryData X) (l r : X) :
    fill b l r leftCenter = l := by simp [fill]

@[simp] theorem fill_right (b : BoundaryData X) (l r : X) :
    fill b l r rightCenter = r := by simp [fill, center_labels_ne.symm]

@[simp] theorem fill_external (b : BoundaryData X) (l r : X) (s : ExternalSite) :
    fill b l r s.val = b s := by simp [fill, s.property.1, s.property.2]

/-- Recover a full labelled field from its boundary and its two center values. -/
theorem eq_fill (b : BoundaryData X) (f : GlobalSite → X)
    (h : ∀ s : ExternalSite, f s.val = b s) :
    f = fill b (f leftCenter) (f rightCenter) := by
  funext s
  by_cases hl : s = leftCenter
  · subst s; simp
  · by_cases hr : s = rightCenter
    · subst s; simp
    · simpa [fill, hl, hr] using h ⟨s, hl, hr⟩

/-- No argument on the left contains the independently bound right center. -/
theorem left_site_ne_right (w : Fin 5) (k : Fin 16) :
    weightSites (w.castAdd 5) k ≠ rightCenter :=
  (left_weightSites_cover _).mp ⟨w, k, rfl⟩

/-- No argument on the right contains the independently bound left center. -/
theorem right_site_ne_left (w : Fin 5) (k : Fin 16) :
    weightSites (Fin.natAdd 5 w) k ≠ leftCenter :=
  (right_weightSites_cover _).mp ⟨w, k, rfl⟩

/-- Changing the right center leaves every left weight argument unchanged. -/
theorem fill_left_site (b : BoundaryData X) (l r : X) (w : Fin 5) (k : Fin 16) :
    fill b l r (weightSites (w.castAdd 5) k) =
      fill b l l (weightSites (w.castAdd 5) k) := by
  simp [fill, left_site_ne_right]

/-- Changing the left center leaves every right weight argument unchanged. -/
theorem fill_right_site (b : BoundaryData X) (l r : X) (w : Fin 5) (k : Fin 16) :
    fill b l r (weightSites (Fin.natAdd 5 w) k) =
      fill b r r (weightSites (Fin.natAdd 5 w) k) := by
  simp only [fill, dite_eq_right (right_site_ne_left w k)]

/-- Five possibly different relations, each with the source's ordered sixteen inputs. -/
abbrev Relations (X : Type*) := Fin 5 → (Fin 16 → X) → Prop

/-- All five left relations, at the actual source argument lists. -/
def LeftCompatible (R : Relations X) (b : BoundaryData X) (l : X) : Prop :=
  ∀ w : Fin 5, R w (fun k ↦ fill b l l (weightSites (w.castAdd 5) k))

/-- The five right relations appear in reverse weight order in the printed identity. -/
def RightCompatible (R : Relations X) (b : BoundaryData X) (r : X) : Prop :=
  ∀ w : Fin 5, R w.rev (fun k ↦ fill b r r (weightSites (Fin.natAdd 5 w) k))

/-- All ten placed relations on a single globally labelled five-cube field. -/
def AllRelations (R : Relations X) (f : GlobalSite → X) : Prop :=
  (∀ w : Fin 5, R w (fun k ↦ f (weightSites (w.castAdd 5) k))) ∧
    (∀ w : Fin 5, R w.rev (fun k ↦ f (weightSites (Fin.natAdd 5 w) k)))

/-- The two center equations separate because their opposite centers do not occur. -/
theorem allRelations_fill_iff (R : Relations X) (b : BoundaryData X) (l r : X) :
    AllRelations R (fill b l r) ↔ LeftCompatible R b l ∧ RightCompatible R b r := by
  exact and_congr
    (forall_congr' fun w ↦ iff_of_eq (congrArg (R w) (funext (fill_left_site b l r w))))
    (forall_congr' fun w ↦ iff_of_eq (congrArg (R w.rev) (funext (fill_right_site b l r w))))

/-- A source weight specialized to the natural-number indicator of a sixteen-site relation. -/
def indicator (Q : (Fin 16 → X) → Prop) (v : Fin 16 → X) : ℕ := by
  classical
  exact if Q v then 1 else 0

section Finite

variable [Fintype X]

/-- The left five-weight sum, with its single bound center and thirty boundary arguments. -/
def leftPartition (R : Relations X) (b : BoundaryData X) : ℕ :=
  ∑ l : X, ∏ w : Fin 5,
    indicator (R w) (fun k ↦ fill b l l (weightSites (w.castAdd 5) k))

/-- The right sum uses the same five weights in reverse order, at their actual source sites. -/
def rightPartition (R : Relations X) (b : BoundaryData X) : ℕ :=
  ∑ r : X, ∏ w : Fin 5,
    indicator (R w.rev) (fun k ↦ fill b r r (weightSites (Fin.natAdd 5 w) k))

open scoped Classical in
/-- The left partition sum counts exactly the center values satisfying all five left relations. -/
theorem leftPartition_eq_card (R : Relations X) (b : BoundaryData X) :
    leftPartition R b = (Finset.univ.filter (LeftCompatible R b)).card := by
  classical
  rw [Finset.card_filter]
  apply Finset.sum_congr rfl
  intro l _
  have hp := Fintype.prod_boole (M₀ := ℕ)
    (p := fun w : Fin 5 ↦ R w (fun k ↦ fill b l l (weightSites (w.castAdd 5) k)))
  by_cases h : LeftCompatible R b l
  · simp only [LeftCompatible] at h
    simp [indicator, LeftCompatible, h]
  · simp only [LeftCompatible] at h
    simpa [indicator, LeftCompatible, h] using hp

open scoped Classical in
/-- The right partition sum counts all five right relations, including their reversed labels. -/
theorem rightPartition_eq_card (R : Relations X) (b : BoundaryData X) :
    rightPartition R b = (Finset.univ.filter (RightCompatible R b)).card := by
  classical
  rw [Finset.card_filter]
  apply Finset.sum_congr rfl
  intro r _
  have hp := Fintype.prod_boole (M₀ := ℕ)
    (p := fun w : Fin 5 ↦ R w.rev (fun k ↦ fill b r r (weightSites (Fin.natAdd 5 w) k)))
  by_cases h : RightCompatible R b r
  all_goals simp only [RightCompatible] at h
  all_goals simpa [indicator, RightCompatible, h] using hp

/-- Count one is precisely unique left-center completion, with no cancellation of multiplicities. -/
theorem leftPartition_eq_one_iff (R : Relations X) (b : BoundaryData X) :
    leftPartition R b = 1 ↔ ∃! l, LeftCompatible R b l := by
  classical
  rw [leftPartition_eq_card, Finset.card_eq_one_iff_existsUnique]
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]

/-- Count one is precisely unique right-center completion. -/
theorem rightPartition_eq_one_iff (R : Relations X) (b : BoundaryData X) :
    rightPartition R b = 1 ↔ ∃! r, RightCompatible R b r := by
  classical
  rw [rightPartition_eq_card, Finset.card_eq_one_iff_existsUnique]
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]

/-- An assumed indicator-weight identity transfers unique completion in either direction. -/
theorem unique_centers_iff_of_partition (R : Relations X) (b : BoundaryData X)
    (h : leftPartition R b = rightPartition R b) :
    (∃! l, LeftCompatible R b l) ↔ ∃! r, RightCompatible R b r := by
  rw [← leftPartition_eq_one_iff, ← rightPartition_eq_one_iff, h]

/-- The always-true relation gives equal partition sums of size `card X`. -/
theorem unrestricted_partitions (b : BoundaryData X) :
    leftPartition (fun _ _ ↦ True) b = Fintype.card X ∧
      rightPartition (fun _ _ ↦ True) b = Fintype.card X := by
  classical
  simp [leftPartition, rightPartition, indicator]

/-- A partition identity alone does not imply unique evolution. This counterexample uses
the actual ten placements and works for every finite state set with at least two values. -/
theorem partition_identity_without_uniqueness [Nontrivial X] (b : BoundaryData X) :
    leftPartition (fun _ _ ↦ True) b = rightPartition (fun _ _ ↦ True) b ∧
      ¬ ∃! r, RightCompatible (fun _ _ ↦ True) b r := by
  refine ⟨(unrestricted_partitions b).1.trans (unrestricted_partitions b).2.symm, ?_⟩
  rintro ⟨r, _, hu⟩
  obtain ⟨s, hs⟩ := exists_ne r
  exact hs (hu s (fun _ ↦ trivial))

end Finite

/-- A labelled field extends the thirty boundary values and satisfies all ten weight relations. -/
def Completion (R : Relations X) (b : BoundaryData X) (f : GlobalSite → X) : Prop :=
  (∀ s : ExternalSite, f s.val = b s) ∧ AllRelations R f

/-- Filling the two centers satisfies the full problem exactly when each half is compatible. -/
theorem completion_fill_iff (R : Relations X) (b : BoundaryData X) (l r : X) :
    Completion R b (fill b l r) ↔ LeftCompatible R b l ∧ RightCompatible R b r := by
  simp only [Completion, fill_external, implies_true, true_and, allRelations_fill_iff]

/-- Unique centers give a unique full labelled five-cube satisfying all ten relations. -/
theorem unique_completion_of_centers (R : Relations X) (b : BoundaryData X)
    (hl : ∃! l, LeftCompatible R b l) (hr : ∃! r, RightCompatible R b r) :
    ∃! f : GlobalSite → X, Completion R b f := by
  obtain ⟨l, hl, hlu⟩ := hl
  obtain ⟨r, hr, hru⟩ := hr
  refine ⟨fill b l r, (completion_fill_iff R b l r).mpr ⟨hl, hr⟩, ?_⟩
  intro f hf
  have he := eq_fill b f hf.1
  have hc : LeftCompatible R b (f leftCenter) ∧ RightCompatible R b (f rightCenter) :=
    (allRelations_fill_iff R b _ _).mp (he ▸ hf.2)
  rw [he, hlu _ hc.1, hru _ hc.2]

/-- For finite spins an indicator partition identity and unique left completion determine
the complete field, including all five right-hand relations, without cancelling counts. -/
theorem unique_completion_of_partition [Fintype X] (R : Relations X) (b : BoundaryData X)
    (h : leftPartition R b = rightPartition R b) (hl : ∃! l, LeftCompatible R b l) :
    ∃! f : GlobalSite → X, Completion R b f :=
  unique_completion_of_centers R b hl ((unique_centers_iff_of_partition R b h).mp hl)

/-- The geometric field corresponding to a full source-labelled spin field. -/
def geometricField (f : GlobalSite → X) : Cube.Vertex 5 → X :=
  f ∘ (Equiv.ofBijective globalVertex globalVertex_bijective).symm

@[simp] theorem geometricField_at (f : GlobalSite → X) (s : GlobalSite) :
    geometricField f (globalVertex s) = f s := by
  exact congrArg f ((Equiv.ofBijective globalVertex globalVertex_bijective).symm_apply_apply s)

/-- The ten actual oriented coordinate-face relations, with the source order retained. -/
def CubeRelations (R : Relations X) (f : Cube.Vertex 5 → X) : Prop :=
  (∀ w : Fin 5, R w (fun k ↦ f (placement (w.castAdd 5) (siteVertex (orderedSites k))))) ∧
    (∀ w : Fin 5, R w.rev
      (fun k ↦ f (placement (Fin.natAdd 5 w) (siteVertex (orderedSites k)))))

/-- Source relations are the actual geometric face restrictions, not unrelated copies of cells. -/
theorem cubeRelations_iff (R : Relations X) (f : Cube.Vertex 5 → X) :
    CubeRelations R f ↔ AllRelations R (fun s ↦ f (globalVertex s)) := by
  simp only [CubeRelations, AllRelations, weightSites_incidence]

/-- Completion stated directly for the vertices and ten four-faces of the five-cube. -/
def CubeCompletion (R : Relations X) (b : BoundaryData X) (f : Cube.Vertex 5 → X) : Prop :=
  (∀ s : ExternalSite, f (globalVertex s.val) = b s) ∧ CubeRelations R f

/-- The labelled completion predicate is exactly the geometric one after the verified bijection. -/
theorem cubeCompletion_iff (R : Relations X) (b : BoundaryData X) (f : Cube.Vertex 5 → X) :
    CubeCompletion R b f ↔ Completion R b (fun s ↦ f (globalVertex s)) := by
  exact and_congr Iff.rfl (cubeRelations_iff R f)

/-- The conditional counting bridge yields a unique actual five-cube field from thirty
external values. It is not the twenty-six-input `Cube.ConsistentOn` theorem. -/
theorem unique_cube_of_partition [Fintype X] (R : Relations X) (b : BoundaryData X)
    (h : leftPartition R b = rightPartition R b) (hl : ∃! l, LeftCompatible R b l) :
    ∃! f : Cube.Vertex 5 → X, CubeCompletion R b f := by
  obtain ⟨f, hf, hu⟩ := unique_completion_of_partition R b h hl
  refine ⟨geometricField f, ?_, ?_⟩
  · apply (cubeCompletion_iff R b (geometricField f)).mpr
    simpa only [geometricField_at] using hf
  · intro g hg
    have he := hu (fun s ↦ g (globalVertex s)) ((cubeCompletion_iff R b g).mp hg)
    funext v
    obtain ⟨s, rfl⟩ := globalVertex_bijective.surjective v
    simpa only [geometricField_at] using congrFun he s

end

end IntegrableSystems.Simplex.MailletNijhoffCounting
