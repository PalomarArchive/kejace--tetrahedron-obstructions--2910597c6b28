module

public import IntegrableSystems.Geometry.CubeFacets
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Prod

/-!
# The ordered spin cells in Maillet--Nijhoff's four-simplex weight identity

Maillet--Nijhoff, Physics Letters A 134 (1989), p. 225, equation (10).
The sixteen spin roles and all eight facet encodings are kept in their printed order.
The two independently summed central spins are different vertices of a five-cube.
This is a cell-incidence and reconstruction theorem, not a proof that arbitrary
weights satisfy the identity or that one missing scalar spin is determined uniquely.
-/

@[expose] public section

namespace IntegrableSystems.Simplex.MailletNijhoffCells

open Cube

/-- The sixteen named spin roles of one four-cube weight. -/
inductive Site
  | a | b₁ | b₂ | b₃ | b₄ | c₁ | c₂ | c₃ | c₄ | c₅ | c₆ | d₁ | d₂ | d₃ | d₄ | e
  deriving DecidableEq

instance : Fintype Site where
  elems := {.a, .b₁, .b₂, .b₃, .b₄, .c₁, .c₂, .c₃, .c₄, .c₅, .c₆, .d₁, .d₂, .d₃, .d₄, .e}
  complete s := by cases s <;> simp

/-- The printed argument order reverses the four `d` labels. -/
def orderedSites : Fin 16 → Site :=
  ![.a, .b₁, .b₂, .b₃, .b₄, .c₁, .c₂, .c₃, .c₄, .c₅, .c₆, .d₄, .d₃, .d₂, .d₁, .e]

/-- Actual coordinates of the sixteen source spin roles. -/
def siteVertex : Site → Vertex 4
  | .a => ![false, false, false, false]
  | .b₁ => ![true, false, false, false]
  | .b₂ => ![false, true, false, false]
  | .b₃ => ![false, false, true, false]
  | .b₄ => ![false, false, false, true]
  | .c₁ => ![false, false, true, true]
  | .c₂ => ![false, true, false, true]
  | .c₃ => ![false, true, true, false]
  | .c₄ => ![true, false, false, true]
  | .c₅ => ![true, false, true, false]
  | .c₆ => ![true, true, false, false]
  | .d₁ => ![false, true, true, true]
  | .d₂ => ![true, false, true, true]
  | .d₃ => ![true, true, false, true]
  | .d₄ => ![true, true, true, false]
  | .e => ![true, true, true, true]

/-- The printed sixteen roles enumerate exactly one whole four-cube. -/
theorem siteVertex_bijective : Function.Bijective siteVertex := by decide

/-- The source's argument order includes every role exactly once. -/
theorem orderedSites_bijective : Function.Bijective orderedSites := by decide

/-- The eight printed facet lists, with `true` for `i_k` and `false` for `j_k`. -/
def facetSites (i : Fin 4) (b : Bool) : Fin 8 → Site :=
  if b then
    ![![.b₁, .c₄, .c₅, .c₆, .d₂, .d₃, .d₄, .e],
      ![.b₂, .c₂, .c₃, .c₆, .d₁, .d₃, .d₄, .e],
      ![.b₃, .c₁, .c₃, .c₅, .d₁, .d₂, .d₄, .e],
      ![.b₄, .c₁, .c₂, .c₄, .d₁, .d₂, .d₃, .e]] i
  else
    ![![.a, .b₂, .b₃, .b₄, .c₁, .c₂, .c₃, .d₁],
      ![.a, .b₁, .b₃, .b₄, .c₁, .c₄, .c₅, .d₂],
      ![.a, .b₁, .b₂, .b₄, .c₂, .c₄, .c₆, .d₃],
      ![.a, .b₁, .b₂, .b₃, .c₃, .c₅, .c₆, .d₄]] i

/-- The printed lower/upper lists use different orderings of the single-shift vertices. -/
def facetLocalVertex (b : Bool) : Fin 8 → Vertex 3 :=
  if b then
    ![![false, false, false], ![false, false, true], ![false, true, false],
      ![true, false, false], ![false, true, true], ![true, false, true],
      ![true, true, false], ![true, true, true]]
  else
    ![![false, false, false], ![true, false, false], ![false, true, false],
      ![false, false, true], ![false, true, true], ![true, false, true],
      ![true, true, false], ![true, true, true]]

/-- Every printed facet list is exactly an actual facet, in its stated order. -/
theorem facetSites_incidence : ∀ i b k,
    siteVertex (facetSites i b k) = Fin.insertNth i b (facetLocalVertex b k) := by decide

/-- Both local orders enumerate each vertex of the facet exactly once. -/
theorem facetLocalVertex_bijective : ∀ b, Function.Bijective (facetLocalVertex b) := by decide

/-- Eight spin values on each facet, in the exact order printed in the source. -/
abbrev OrderedFacetData (X : Type*) := Fin 4 → Bool → Fin 8 → X

/-- Decode either printed order as an equivalence with actual three-cube vertices. -/
noncomputable def facetOrderEquiv (b : Bool) : Fin 8 ≃ Vertex 3 :=
  Equiv.ofBijective (facetLocalVertex b) (facetLocalVertex_bijective b)

/-- Interpret ordered source data as the shared geometric family of all eight facets. -/
noncomputable def decodeFacets {X : Type*} (F : OrderedFacetData X) : CubeFacets.Family 3 X :=
  fun i b v ↦ F i b ((facetOrderEquiv b).symm v)

/-- Read a geometric facet family back in the source's exact argument order. -/
def encodeFacets {X : Type*} (F : CubeFacets.Family 3 X) : OrderedFacetData X :=
  fun i b k ↦ F i b (facetLocalVertex b k)

/-- Decoding recovers each value at its actual source vertex. -/
@[simp] theorem decodeFacets_at_local {X : Type*} (F : OrderedFacetData X)
    (i : Fin 4) (b : Bool) (k : Fin 8) :
    decodeFacets F i b (facetLocalVertex b k) = F i b k := by
  simp [decodeFacets, facetOrderEquiv]

/-- The ordered encoding loses none of the eight values on any facet. -/
theorem encode_decodeFacets {X : Type*} (F : OrderedFacetData X) :
    encodeFacets (decodeFacets F) = F := by
  funext i b k
  exact decodeFacets_at_local F i b k

/-- The inverse ordered decoding loses no geometric facet data. -/
theorem decode_encodeFacets {X : Type*} (F : CubeFacets.Family 3 X) :
    decodeFacets (encodeFacets F) = F := by
  funext i b v
  obtain ⟨k, rfl⟩ := (facetLocalVertex_bijective b).surjective v
  exact decodeFacets_at_local (encodeFacets F) i b k

/-- Source compatibility compares the named spin shared by any two printed lists. -/
def OrderedCompatible {X : Type*} (F : OrderedFacetData X) : Prop :=
  ∀ i b k j c l, facetSites i b k = facetSites j c l → F i b k = F j c l

/-- A four-cube field matches every value at its actual source-encoded facet vertex. -/
def MatchesOrderedFacets {X : Type*} (f : Configuration (Vertex 4) X)
    (F : OrderedFacetData X) : Prop :=
  ∀ i b k, f (siteVertex (facetSites i b k)) = F i b k

/-- The source matching condition is precisely equality with the decoded full facet family. -/
theorem restrict_eq_decode_iff {X : Type*} (f : Configuration (Vertex 4) X)
    (F : OrderedFacetData X) :
    CubeFacets.restrict f = decodeFacets F ↔ MatchesOrderedFacets f F := by
  constructor
  · intro h i b k
    have he := congrFun (congrFun (congrFun h i) b) (facetLocalVertex b k)
    simpa only [CubeFacets.restrict, decodeFacets_at_local, ← facetSites_incidence] using he
  · intro h
    funext i b v
    obtain ⟨k, rfl⟩ := (facetLocalVertex_bijective b).surjective v
    simpa only [CubeFacets.restrict, decodeFacets_at_local, ← facetSites_incidence] using h i b k

/-- Equality at shared source labels is equivalent to actual geometric overlap compatibility. -/
theorem orderedCompatible_iff_decoded {X : Type*} (F : OrderedFacetData X) :
    OrderedCompatible F ↔ CubeFacets.Compatible (decodeFacets F) := by
  constructor
  · intro h i j v
    obtain ⟨k, hk⟩ := (facetLocalVertex_bijective (v i)).surjective (Fin.removeNth i v)
    obtain ⟨l, hl⟩ := (facetLocalVertex_bijective (v j)).surjective (Fin.removeNth j v)
    have hi : siteVertex (facetSites i (v i) k) = v := by
      rw [facetSites_incidence, hk]
      simp
    have hj : siteVertex (facetSites j (v j) l) = v := by
      rw [facetSites_incidence, hl]
      simp
    change decodeFacets F i (v i) (Fin.removeNth i v) =
      decodeFacets F j (v j) (Fin.removeNth j v)
    rw [← hk, ← hl, decodeFacets_at_local, decodeFacets_at_local]
    exact h i (v i) k j (v j) l (siteVertex_bijective.injective (hi.trans hj.symm))
  · intro h
    obtain ⟨f, hf, _⟩ := (CubeFacets.compatible_iff_existsUnique (decodeFacets F)).mp h
    have hm := (restrict_eq_decode_iff f F).mp hf
    intro i b k j c l he
    rw [← hm i b k, ← hm j c l, he]

/-- Compatible ordered source facets reconstruct exactly one full four-cube field.
No equation or scalar-solvability hypothesis enters this geometric reconstruction. -/
theorem orderedCompatible_iff_existsUnique {X : Type*} (F : OrderedFacetData X) :
    OrderedCompatible F ↔ ∃! f : Configuration (Vertex 4) X, MatchesOrderedFacets f F := by
  rw [orderedCompatible_iff_decoded]
  simpa only [restrict_eq_decode_iff] using
    CubeFacets.compatible_iff_existsUnique (decodeFacets F)

/-- Thirty external labels and the two independently summed centers. The Boolean tag is a prime. -/
abbrev GlobalSite := Site × Bool

private def u (s : Site) : GlobalSite := (s, false)
private def p (s : Site) : GlobalSite := (s, true)

/-- Unprimed roles are in the lower facet in the fifth coordinate;
primes are their five-cube antipodes. -/
def globalVertex (s : GlobalSite) : Vertex 5 :=
  fun i ↦ if s.2 then !(Fin.snoc (α := fun _ ↦ Bool) (siteVertex s.1) false i)
    else Fin.snoc (α := fun _ ↦ Bool) (siteVertex s.1) false i

/-- The thirty-two labels enumerate exactly the five-cube, with distinct central vertices. -/
theorem globalVertex_bijective : Function.Bijective globalVertex := by decide

/-- Literal ordered arguments of the five left weights, then the five right weights in (10).
The two sums use separate central labels `(e,false)` and `(e,true)`. -/
def weightSites : Fin 10 → Fin 16 → GlobalSite :=
  ![
    ![u .a, u .b₁, u .b₂, u .b₃, u .b₄, u .c₁, u .c₂, u .c₃,
      u .c₄, u .c₅, u .c₆, u .d₄, u .d₃, u .d₂, u .d₁, u .e],
    ![u .b₁, p .d₁, u .c₆, u .c₅, u .c₄, u .d₂, u .d₃, u .d₄,
      p .c₃, p .c₂, p .c₁, p .b₄, p .b₃, p .b₂, u .e, p .a],
    ![u .c₆, p .c₁, u .b₂, u .d₄, u .d₃, u .e, u .c₂, u .c₃,
      p .b₃, p .b₄, p .d₂, p .c₄, p .c₅, p .a, u .d₁, p .b₁],
    ![u .d₄, p .b₄, u .c₃, u .c₅, u .e, u .d₂, u .d₁, u .b₃,
      p .a, p .c₂, p .c₄, p .d₃, p .b₁, p .b₂, u .c₁, p .c₆],
    ![u .e, p .a, u .d₁, u .d₂, u .d₃, u .c₄, u .c₂, u .c₁,
      p .b₃, p .b₂, p .b₁, p .c₆, p .c₅, p .c₃, u .b₄, p .d₄],
    ![u .d₄, p .b₄, u .c₃, u .c₅, u .c₆, u .b₁, u .b₂, u .b₃,
      p .c₁, p .c₂, p .c₄, p .d₃, p .d₂, p .d₁, u .a, p .e],
    ![u .c₆, p .c₁, u .b₂, u .b₁, u .d₃, u .c₄, u .c₂, u .a,
      p .b₃, p .d₁, p .d₂, p .e, p .c₅, p .c₃, u .b₄, p .d₄],
    ![u .b₁, p .d₁, u .a, u .c₅, u .c₄, u .d₂, u .b₄, u .b₃,
      p .c₃, p .c₂, p .e, p .d₃, p .d₄, p .b₂, u .c₁, p .c₆],
    ![u .a, p .e, u .b₂, u .b₃, u .b₄, u .c₁, u .c₂, u .c₃,
      p .d₄, p .d₃, p .d₂, p .c₄, p .c₅, p .c₆, u .d₁, p .b₁],
    ![p .e, p .d₁, p .d₂, p .d₃, p .d₄, p .c₆, p .c₅, p .c₄,
      p .c₃, p .c₂, p .c₁, p .b₄, p .b₃, p .b₂, p .b₁, p .a]]

/-- Fixed coordinate of each of the ten weight cells. -/
def placementDirection : Fin 10 → Fin 5 := ![4, 0, 1, 2, 3, 3, 2, 1, 0, 4]

/-- Fixed bit of each cell in the same left-then-right order. -/
def placementSide : Fin 10 → Bool :=
  ![false, true, true, true, true, false, false, false, false, true]

/-- Local coordinate permutations and reflections required by the printed weight order. -/
def orientation (w : Fin 10) (v : Vertex 4) : Vertex 4 :=
  ![v, ![v 1, v 2, v 3, v 0], ![!v 1, v 2, v 3, v 0],
    ![!v 1, !v 2, v 3, v 0], ![!v 1, !v 2, !v 3, v 0],
    ![!v 1, !v 2, !v 3, v 0], ![!v 1, !v 2, v 3, v 0],
    ![!v 1, v 2, v 3, v 0], ![v 1, v 2, v 3, v 0], v] w

/-- The actual oriented four-face of the five-cube occupied by a weight. -/
def placement (w : Fin 10) (v : Vertex 4) : Vertex 5 :=
  Fin.insertNth (placementDirection w) (placementSide w) (orientation w v)

/-- The source's ten ordered argument lists are actual cubical face placements. -/
theorem weightSites_incidence : ∀ w k,
    globalVertex (weightSites w k) = placement w (siteVertex (orderedSites k)) := by decide

/-- Every listed local orientation is a cube-coordinate permutation and reflection. -/
theorem orientation_bijective : ∀ w, Function.Bijective (orientation w) := by decide

/-- The ten weights use each of the ten four-faces exactly once. -/
theorem placement_faces_bijective :
    Function.Bijective (fun w ↦ (placementDirection w, placementSide w)) := by decide

/-- Every weight placement embeds all sixteen local cube vertices without identifications. -/
theorem placement_injective (w : Fin 10) : Function.Injective (placement w) := by
  intro v z h
  exact (orientation_bijective w).injective (Fin.insertNth_inj.mp h).2

/-- The image is exactly the whole four-face with the indicated fixed coordinate and bit. -/
theorem mem_range_placement_iff (w : Fin 10) (v : Vertex 5) :
    v ∈ Set.range (placement w) ↔ v (placementDirection w) = placementSide w := by
  constructor
  · rintro ⟨z, rfl⟩
    simp [placement]
  · intro h
    obtain ⟨z, hz⟩ := (orientation_bijective w).surjective
      (Fin.removeNth (placementDirection w) v)
    refine ⟨z, ?_⟩
    rw [placement, hz]
    exact (Fin.eq_insertNth_iff.mpr ⟨h, rfl⟩).symm

/-- Set-level statement of the exact geometric face occupied by each weight. -/
theorem placement_range (w : Fin 10) :
    Set.range (placement w) = {v | v (placementDirection w) = placementSide w} :=
  Set.ext (mem_range_placement_iff w)

/-- Each ordered source weight contains sixteen distinct global labels. -/
theorem weightSites_injective (w : Fin 10) : Function.Injective (weightSites w) := by
  intro k l h
  have he := congrArg globalVertex h
  rw [weightSites_incidence, weightSites_incidence] at he
  exact orderedSites_bijective.injective
    (siteVertex_bijective.injective (placement_injective w he))

/-- The ordered source arguments exhaust the full image of their cubical placement. -/
theorem weightSites_range (w : Fin 10) :
    Set.range (fun k ↦ globalVertex (weightSites w k)) = Set.range (placement w) := by
  ext v
  constructor
  · rintro ⟨k, hk⟩
    exact ⟨siteVertex (orderedSites k), (weightSites_incidence w k).symm.trans hk⟩
  · rintro ⟨z, hz⟩
    obtain ⟨s, hs⟩ := siteVertex_bijective.surjective z
    obtain ⟨k, hk⟩ := orderedSites_bijective.surjective s
    refine ⟨k, ?_⟩
    change globalVertex (weightSites w k) = v
    rw [weightSites_incidence, hk, hs]
    exact hz

/-- Thus each actual source weight uses exactly the sixteen vertices of its four-face. -/
theorem weightSites_exact_face (w : Fin 10) :
    Set.range (fun k ↦ globalVertex (weightSites w k)) =
      {v | v (placementDirection w) = placementSide w} := by
  rw [weightSites_range, placement_range]

/-- Every coordinate four-face of the five-cube occurs as exactly one of the ten weights. -/
theorem existsUnique_weight_face (i : Fin 5) (b : Bool) :
    ∃! w : Fin 10, placementDirection w = i ∧ placementSide w = b := by
  obtain ⟨w, hw⟩ := placement_faces_bijective.surjective (i, b)
  refine ⟨w, Prod.mk.inj hw, ?_⟩
  intro z hz
  apply placement_faces_bijective.injective
  exact (Prod.ext hz.1 hz.2).trans hw.symm

/-- The center summed on the left side of source (10). -/
def leftCenter : GlobalSite := (.e, false)

/-- The independently summed center on the right. The source prints `e` again;
its separate binding is represented here by the otherwise primed Boolean tag. -/
def rightCenter : GlobalSite := (.e, true)

/-- The separately bound central spins are distinct vertices, not one common missing spin. -/
theorem centers_distinct : globalVertex leftCenter ≠ globalVertex rightCenter := by decide

/-- The five left source weights contain every global label except the right-hand center. -/
theorem left_weightSites_cover : ∀ s : GlobalSite,
    (∃ w : Fin 5, ∃ k : Fin 16, weightSites (w.castAdd 5) k = s) ↔ s ≠ rightCenter := by
  decide

/-- The five right source weights contain every global label except the left-hand center. -/
theorem right_weightSites_cover : ∀ s : GlobalSite,
    (∃ w : Fin 5, ∃ k : Fin 16, weightSites (Fin.natAdd 5 w) k = s) ↔ s ≠ leftCenter := by
  decide

/-- Geometrically, the left five four-faces cover the five-cube minus the right center. -/
theorem left_placements_cover : ∀ v : Vertex 5,
    (∃ w : Fin 5, ∃ z : Vertex 4, placement (w.castAdd 5) z = v) ↔
      v ≠ globalVertex rightCenter := by decide

/-- Geometrically, the right five four-faces cover the five-cube minus the left center. -/
theorem right_placements_cover : ∀ v : Vertex 5,
    (∃ w : Fin 5, ∃ z : Vertex 4, placement (Fin.natAdd 5 w) z = v) ↔
      v ≠ globalVertex leftCenter := by decide

end IntegrableSystems.Simplex.MailletNijhoffCells
