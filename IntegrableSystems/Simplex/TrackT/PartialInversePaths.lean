module

public import IntegrableSystems.Simplex.TrackT.PartialCompanionSeven

/-!
# Exact reversal of charted supported updates and actual four-call paths

Partial inverse graphs retain separate input and inverse-input charts.
The supported-update equivalence requires three distinct coordinates.
The path equivalences reverse actual chronological calls and transport
their domain to the forward endpoint, not back to the original input.
-/

@[expose] public section

namespace IntegrableSystems.Simplex.TrackT.PartialInversePaths

open RefactorizationPrinciple PartialThirdCompanionEntwining PartialCompanionSeven

variable {X : Type*} {F I : Triple X → Triple X} {DF DI : Triple X → Prop}

/-- Reversing an exact partial inverse graph exchanges its two input charts. -/
theorem inverse_symm (h : PartialInverse F I DF DI) : PartialInverse I F DI DF :=
  fun q o ↦ (h o q).symm

/-- A forward input in its chart yields an inverse input in its chart and a round trip. -/
theorem local_forward (h : PartialInverse F I DF DI) (q : Triple X) (hq : DF q) :
    DI (F q) ∧ I (F q) = q := (h q (F q)).mp ⟨hq, rfl⟩

/-- A supported local graph includes the input chart at the actual supported coordinates. -/
def SupportedGraph {ι : Type*} [DecidableEq ι]
    (F : Triple X → Triple X) (D : Triple X → Prop)
    (i j k : ι) (s t : ι → X) : Prop :=
  D (readTriple s i j k) ∧ onTriple F i j k s = t

/-- Reversing a supported update recovers the state and the actual inverse-input chart. -/
theorem supported_forward {ι : Type*} [DecidableEq ι]
    (h : PartialInverse F I DF DI) (i j k : ι)
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (s : ι → X) (hs : DF (readTriple s i j k)) :
    DI (readTriple (onTriple F i j k s) i j k) ∧
      onTriple I i j k (onTriple F i j k s) = s := by
  have hq := local_forward h _ hs
  constructor
  · rw [onTriple_read F i j k s hij hik hjk]
    exact hq.1
  · rw [← onTriple_comp I F i j k s hij hik hjk]
    unfold onTriple
    dsimp only [Function.comp_apply]
    rw [hq.2]
    simp [readTriple]

/-- The supported forward and reverse charted graphs are exactly equivalent. -/
theorem supported_graph_iff {ι : Type*} [DecidableEq ι]
    (h : PartialInverse F I DF DI) (i j k : ι)
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) (s t : ι → X) :
    SupportedGraph F DF i j k s t ↔ SupportedGraph I DI i j k t s := by
  constructor
  · rintro ⟨hs, rfl⟩
    exact supported_forward h i j k hij hik hjk s hs
  · rintro ⟨ht, rfl⟩
    exact supported_forward (inverse_symm h) i j k hij hik hjk t ht

/-- Four maps are indexed by their fixed placements, not by chronological right-call order. -/
abbrev Maps (X : Type*) := Fin 4 → Triple X → Triple X

/-- The input chart belonging to each fixed placement. -/
abbrev Charts (X : Type*) := Fin 4 → Triple X → Prop

/-- Actual left-path local inputs in chronological order. -/
def leftInputs (F : Maps X) (s : State X) : Fin 4 → Triple X :=
  ![readTriple s 0 1 2,
    readTriple (step₁₂₃ (F 0) s) 0 3 4,
    readTriple (step₁₂₄ (F 1) (step₁₂₃ (F 0) s)) 1 3 5,
    readTriple (step₁₃₄ (F 2) (step₁₂₄ (F 1) (step₁₂₃ (F 0) s))) 2 4 5]

/-- Actual right-path local inputs in chronological order, with map indices `3,2,1,0`. -/
def rightInputs (F : Maps X) (s : State X) : Fin 4 → Triple X :=
  ![readTriple s 2 4 5,
    readTriple (step₂₃₄ (F 3) s) 1 3 5,
    readTriple (step₁₃₄ (F 2) (step₂₃₄ (F 3) s)) 0 3 4,
    readTriple (step₁₂₄ (F 1) (step₁₃₄ (F 2) (step₂₃₄ (F 3) s))) 0 1 2]

/-- Each of the four actual left calls lies in its placement's input chart. -/
def LeftDomain (F : Maps X) (D : Charts X) (s : State X) : Prop :=
  D 0 (leftInputs F s 0) ∧ D 1 (leftInputs F s 1) ∧
    D 2 (leftInputs F s 2) ∧ D 3 (leftInputs F s 3)

/-- Each actual right call uses the chart for the map evaluated at that call. -/
def RightDomain (F : Maps X) (D : Charts X) (s : State X) : Prop :=
  D 3 (rightInputs F s 0) ∧ D 2 (rightInputs F s 1) ∧
    D 1 (rightInputs F s 2) ∧ D 0 (rightInputs F s 3)

private theorem left_graph_steps (F : Maps X) (D : Charts X) (s t : State X) :
    (LeftDomain F D s ∧ EntwiningTetrahedron.leftPath (F 0) (F 1) (F 2) (F 3) s = t) ↔
      ∃ a b c : State X,
        SupportedGraph (F 0) (D 0) 0 1 2 s a ∧
        SupportedGraph (F 1) (D 1) 0 3 4 a b ∧
        SupportedGraph (F 2) (D 2) 1 3 5 b c ∧
        SupportedGraph (F 3) (D 3) 2 4 5 c t := by
  constructor
  · rintro ⟨h, rfl⟩
    exact ⟨step₁₂₃ (F 0) s, step₁₂₄ (F 1) (step₁₂₃ (F 0) s),
      step₁₃₄ (F 2) (step₁₂₄ (F 1) (step₁₂₃ (F 0) s)),
      ⟨h.1, rfl⟩, ⟨h.2.1, rfl⟩, ⟨h.2.2.1, rfl⟩, ⟨h.2.2.2, rfl⟩⟩
  · rintro ⟨a, b, c, ⟨h0, rfl⟩, ⟨h1, rfl⟩, ⟨h2, rfl⟩, ⟨h3, ht⟩⟩
    exact ⟨⟨h0, h1, h2, h3⟩, ht⟩

private theorem right_graph_steps (F : Maps X) (D : Charts X) (s t : State X) :
    (RightDomain F D s ∧ EntwiningTetrahedron.rightPath (F 0) (F 1) (F 2) (F 3) s = t) ↔
      ∃ c b a : State X,
        SupportedGraph (F 3) (D 3) 2 4 5 s c ∧
        SupportedGraph (F 2) (D 2) 1 3 5 c b ∧
        SupportedGraph (F 1) (D 1) 0 3 4 b a ∧
        SupportedGraph (F 0) (D 0) 0 1 2 a t := by
  constructor
  · rintro ⟨h, rfl⟩
    exact ⟨step₂₃₄ (F 3) s, step₁₃₄ (F 2) (step₂₃₄ (F 3) s),
      step₁₂₄ (F 1) (step₁₃₄ (F 2) (step₂₃₄ (F 3) s)),
      ⟨h.1, rfl⟩, ⟨h.2.1, rfl⟩, ⟨h.2.2.1, rfl⟩, ⟨h.2.2.2, rfl⟩⟩
  · rintro ⟨c, b, a, ⟨h3, rfl⟩, ⟨h2, rfl⟩, ⟨h1, rfl⟩, ⟨h0, ht⟩⟩
    exact ⟨⟨h3, h2, h1, h0⟩, ht⟩

/-- A charted forward left path is exactly the reversed inverse right path at its endpoint. -/
theorem left_graph_inverse_iff (F I : Maps X) (D E : Charts X)
    (hI : ∀ n, PartialInverse (F n) (I n) (D n) (E n)) (s t : State X) :
    (LeftDomain F D s ∧ EntwiningTetrahedron.leftPath (F 0) (F 1) (F 2) (F 3) s = t) ↔
      (RightDomain I E t ∧ EntwiningTetrahedron.rightPath (I 0) (I 1) (I 2) (I 3) t = s) := by
  rw [left_graph_steps, right_graph_steps]
  constructor
  · rintro ⟨a, b, c, h0, h1, h2, h3⟩
    exact ⟨c, b, a,
      (supported_graph_iff (hI 3) 2 4 5 (by decide) (by decide) (by decide) c t).mp h3,
      (supported_graph_iff (hI 2) 1 3 5 (by decide) (by decide) (by decide) b c).mp h2,
      (supported_graph_iff (hI 1) 0 3 4 (by decide) (by decide) (by decide) a b).mp h1,
      (supported_graph_iff (hI 0) 0 1 2 (by decide) (by decide) (by decide) s a).mp h0⟩
  · rintro ⟨c, b, a, h3, h2, h1, h0⟩
    exact ⟨a, b, c,
      (supported_graph_iff (hI 0) 0 1 2 (by decide) (by decide) (by decide) s a).mpr h0,
      (supported_graph_iff (hI 1) 0 3 4 (by decide) (by decide) (by decide) a b).mpr h1,
      (supported_graph_iff (hI 2) 1 3 5 (by decide) (by decide) (by decide) b c).mpr h2,
      (supported_graph_iff (hI 3) 2 4 5 (by decide) (by decide) (by decide) c t).mpr h3⟩

/-- A charted forward right path is exactly the reversed inverse left path at its endpoint. -/
theorem right_graph_inverse_iff (F I : Maps X) (D E : Charts X)
    (hI : ∀ n, PartialInverse (F n) (I n) (D n) (E n)) (s t : State X) :
    (RightDomain F D s ∧ EntwiningTetrahedron.rightPath (F 0) (F 1) (F 2) (F 3) s = t) ↔
      (LeftDomain I E t ∧ EntwiningTetrahedron.leftPath (I 0) (I 1) (I 2) (I 3) t = s) :=
  (left_graph_inverse_iff I F E D (fun n ↦ inverse_symm (hI n)) t s).symm

end IntegrableSystems.Simplex.TrackT.PartialInversePaths
