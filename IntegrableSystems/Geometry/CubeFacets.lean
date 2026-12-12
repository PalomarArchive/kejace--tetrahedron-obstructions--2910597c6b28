module

public import IntegrableSystems.Cube.Basic

/-!
# Reconstructing a cube from compatible facet configurations

Every facet carries a whole field, with the same coordinate convention as
`Cube.SatisfiesFaces`. Agreement on actual overlaps is exactly the condition for
unique reconstruction of the cube field. No equation, scalar structure or
nondegeneracy assumption is involved.
-/

@[expose] public section

namespace IntegrableSystems.CubeFacets

open Cube

variable {n : ℕ} {X : Type*}

/-- A field on each lower and upper facet of an `(n+1)`-cube. -/
abbrev Family (n : ℕ) (X : Type*) := Fin (n + 1) → Bool → Configuration (Vertex n) X

/-- Restrict a single cube field to all its actual facets. -/
def restrict (f : Configuration (Vertex (n + 1)) X) : Family n X :=
  fun i b v ↦ f (Fin.insertNth i b v)

/-- Read a facet value at a vertex on that facet. -/
def atVertex (F : Family n X) (i : Fin (n + 1)) (v : Vertex (n + 1)) : X :=
  F i (v i) (Fin.removeNth i v)

/-- Every pair of incident facets gives the same value on their common vertices. -/
def Compatible (F : Family n X) : Prop :=
  ∀ i j v, atVertex F i v = atVertex F j v

/-- Assemble a cube by reading the unique incident lower or upper facet in direction zero. -/
def assemble (F : Family n X) : Configuration (Vertex (n + 1)) X := atVertex F 0

/-- Restriction followed by reading an incident facet recovers the original field. -/
theorem atVertex_restrict (f : Configuration (Vertex (n + 1)) X)
    (i : Fin (n + 1)) (v : Vertex (n + 1)) : atVertex (restrict f) i v = f v := by
  simp [atVertex, restrict]

/-- A cube is recovered from its complete facet family. -/
theorem assemble_restrict (f : Configuration (Vertex (n + 1)) X) :
    assemble (restrict f) = f := by
  exact funext (atVertex_restrict f 0)

/-- Genuine restrictions agree at every actual overlap. -/
theorem compatible_restrict (f : Configuration (Vertex (n + 1)) X) :
    Compatible (restrict f) := by
  intro i j v
  rw [atVertex_restrict, atVertex_restrict]

/-- A compatible facet family is exactly recovered by assembly. -/
theorem restrict_assemble (F : Family n X) (hF : Compatible F) :
    restrict (assemble F) = F := by
  funext i b v
  simpa [restrict, assemble, atVertex] using hF 0 i (Fin.insertNth i b v)

/-- The full facet encoding never loses a cube vertex. -/
theorem restrict_injective : Function.Injective (@restrict n X) := by
  exact (show Function.LeftInverse assemble restrict from assemble_restrict).injective

/-- Compatible complete facets are precisely the data of one uniquely reconstructed cube. -/
theorem compatible_iff_existsUnique (F : Family n X) :
    Compatible F ↔ ∃! f : Configuration (Vertex (n + 1)) X, restrict f = F := by
  constructor
  · intro hF
    exact ⟨assemble F, restrict_assemble F hF,
      fun f hf ↦ restrict_injective (hf.trans (restrict_assemble F hF).symm)⟩
  · rintro ⟨f, rfl, _⟩
    exact compatible_restrict f

end IntegrableSystems.CubeFacets
