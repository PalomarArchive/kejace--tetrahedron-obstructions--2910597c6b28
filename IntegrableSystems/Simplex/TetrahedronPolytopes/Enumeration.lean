module

public import IntegrableSystems.Simplex.TetrahedronPolytopes.CharMatrices

/-! Finite signed-generator enumeration. The geometric theorem that lattice
supports with unit mixed volumes are covered by this construction is separate. -/

@[expose] public section

namespace IntegrableSystems.Simplex.TetrahedronPolytopes

set_option maxRecDepth 20000

/-- Translate each coordinate minimum to zero. -/
def normalizeSupport (A : Finset Z3) : Finset Z3 :=
  if h : A.Nonempty then
    A.image (fun p i => p i - A.inf' h (fun q => q i))
  else ∅

/-- Both signs of all four primitive line generators. -/
def signedLineGenerators (G : Fin 4 → Z3) : List Z3 :=
  [G 0, G 1, G 2, G 3, -G 0, -G 1, -G 2, -G 3]

/-- Check every shape in the finite overgeneration against the support list.
Using bounded lists avoids constructing a large nested union during reduction. -/
def EnumerationChecked (G : Fin 4 → Z3) (candidates : List (Finset Z3)) : Prop :=
  (signedLineGenerators G).Forall fun z =>
    (signedLineGenerators G).Forall fun z' =>
      z ≠ z' ∧ z ≠ -z' →
        normalizeSupport {0, z, z'} ∈ candidates ∧
        (signedLineGenerators G).Forall (fun s =>
          ({0, z, z', z + s} : Finset Z3).card = 4 →
            normalizeSupport {0, z, z', z + s} ∈ candidates)

instance (G : Fin 4 → Z3) (candidates : List (Finset Z3)) :
    Decidable (EnumerationChecked G candidates) :=
  inferInstanceAs (Decidable (List.Forall _ _))

theorem triangle_mem_of_enumerationChecked {G : Fin 4 → Z3}
    {candidates : List (Finset Z3)} (h : EnumerationChecked G candidates)
    {z z' : Z3} (hz : z ∈ signedLineGenerators G) (hz' : z' ∈ signedLineGenerators G)
    (hne : z ≠ z' ∧ z ≠ -z') : normalizeSupport {0, z, z'} ∈ candidates := by
  unfold EnumerationChecked at h
  have hz0 := List.forall_iff_forall_mem.mp h z hz
  exact (List.forall_iff_forall_mem.mp hz0 z' hz' hne).1

theorem four_point_mem_of_enumerationChecked {G : Fin 4 → Z3}
    {candidates : List (Finset Z3)} (h : EnumerationChecked G candidates)
    {z z' s : Z3} (hz : z ∈ signedLineGenerators G) (hz' : z' ∈ signedLineGenerators G)
    (hs : s ∈ signedLineGenerators G) (hne : z ≠ z' ∧ z ≠ -z')
    (hcard : ({0, z, z', z + s} : Finset Z3).card = 4) :
    normalizeSupport {0, z, z', z + s} ∈ candidates := by
  unfold EnumerationChecked at h
  have hz0 := List.forall_iff_forall_mem.mp h z hz
  exact List.forall_iff_forall_mem.mp (List.forall_iff_forall_mem.mp hz0 z' hz' hne).2 s hs hcard

end IntegrableSystems.Simplex.TetrahedronPolytopes
