module

public import IntegrableSystems.Simplex.TetrahedronPolytopes.LatticeCompletion

/-! Set-valued lattice polytopes and their actual volume polarization.
The agreement theorem connects these definitions to the finite-support
invariant without choosing a presentation of the polytope. -/

@[expose] public section

noncomputable section
open scoped Pointwise
open MeasureTheory
namespace IntegrableSystems.Simplex.TetrahedronPolytopes

/-- A lattice polytope in the actual real ambient space. -/
def IsLatticePolytope (N : Set R3) : Prop := ∃ A : Finset Z3, N = hull A

/-- Volume polarization for three real sets, with the empty-set convention. -/
def setMixedVolume (P Q R : Set R3) : ℝ :=
  if P = ∅ ∨ Q = ∅ ∨ R = ∅ then 0 else
    (volume (P + Q + R)).toReal - (volume (P + Q)).toReal -
      (volume (P + R)).toReal - (volume (Q + R)).toReal +
      (volume P).toReal + (volume Q).toReal + (volume R).toReal

/-- Pull back the real polytope by each character map and polarize volume. -/
def polytopeCharacteristicMV (B : Fin 3 → Mat3) (N : Set R3) : ℝ :=
  setMixedVolume (realRowImage (B 0) '' N) (realRowImage (B 1) '' N)
    (realRowImage (B 2) '' N)

theorem setMixedVolume_hulls (A B C : Finset Z3) :
    setMixedVolume (hull A) (hull B) (hull C) = MV A B C := by
  simp [setMixedVolume, MV, supportVolume, hull_add]

theorem polytopeCharacteristicMV_hull (B : Fin 3 → Mat3) (A : Finset Z3) :
    polytopeCharacteristicMV B (hull A) = characteristicMV B A := by
  unfold polytopeCharacteristicMV characteristicMV
  rw [← hull_image_rowImage, ← hull_image_rowImage, ← hull_image_rowImage, setMixedVolume_hulls]

theorem latticePolytope_isCompact {N : Set R3} (hN : IsLatticePolytope N) : IsCompact N := by
  obtain ⟨A, rfl⟩ := hN
  exact hull_isCompact A

theorem hull_translate (A : Finset Z3) (t : Z3) :
    hull ({t} + A) = {embed t} + hull A := by
  rw [hull_add]
  simp [hull]

theorem latticePolytope_has_saturated_support {N : Set R3} (hN : IsLatticePolytope N) :
    ∃ A : Finset Z3, LatticeSaturated A ∧ N = hull A := by
  obtain ⟨A, rfl⟩ := hN
  exact ⟨latticeCompletion A, latticeCompletion_saturated A, (hull_latticeCompletion A).symm⟩

end IntegrableSystems.Simplex.TetrahedronPolytopes
