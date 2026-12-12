module

public import IntegrableSystems.Simplex.TetrahedronPolytopes.LatticeSaturation
public import Mathlib.Data.Set.Finite.Powerset

/-! A finite lattice polytope has finitely many lattice points. Completing a
support by those points preserves its real hull and its characteristic mixed
volumes, and supplies the saturation hypothesis of the support reduction. -/

@[expose] public section

noncomputable section
namespace IntegrableSystems.Simplex.TetrahedronPolytopes

theorem finite_lattice_points_hull (A : Finset Z3) : {p : Z3 | embed p ∈ hull A}.Finite := by
  classical
  rcases A.eq_empty_or_nonempty with rfl | hA
  · simp [hull]
  · let lo : Z3 := fun i => A.inf' hA (fun p => p i)
    let hi : Z3 := fun i => A.sup' hA (fun p => p i)
    have hbound : hull A ⊆ Set.Icc (embed lo) (embed hi) := by
      apply convexHull_min _ (convex_Icc _ _)
      rintro _ ⟨p, hp, rfl⟩
      constructor
      · intro i
        change (lo i : ℝ) ≤ (p i : ℝ)
        exact_mod_cast (Finset.inf'_le (fun p => p i) hp)
      · intro i
        change (p i : ℝ) ≤ (hi i : ℝ)
        exact_mod_cast (Finset.le_sup' (fun p => p i) hp)
    apply (Set.Finite.pi (fun i : Fin 3 => Set.finite_Icc (lo i) (hi i))).subset
    intro p hp i _
    have hb := hbound hp
    constructor
    · have hbi : (lo i : ℝ) ≤ (p i : ℝ) := hb.1 i
      exact_mod_cast hbi
    · have hbi : (p i : ℝ) ≤ (hi i : ℝ) := hb.2 i
      exact_mod_cast hbi

/-- All lattice points of the real convex hull of the given support. -/
def latticeCompletion (A : Finset Z3) : Finset Z3 := (finite_lattice_points_hull A).toFinset

@[simp] theorem mem_latticeCompletion (A : Finset Z3) (p : Z3) :
    p ∈ latticeCompletion A ↔ embed p ∈ hull A := Set.Finite.mem_toFinset _

theorem subset_latticeCompletion (A : Finset Z3) : A ⊆ latticeCompletion A := by
  intro p hp
  exact (mem_latticeCompletion A p).mpr (subset_convexHull ℝ _ ⟨p, hp, rfl⟩)

theorem hull_latticeCompletion (A : Finset Z3) : hull (latticeCompletion A) = hull A := by
  apply Set.Subset.antisymm
  · apply convexHull_min _ (convex_convexHull ℝ (embed '' (A : Set Z3)))
    rintro _ ⟨p, hp, rfl⟩
    exact (mem_latticeCompletion A p).mp hp
  · apply convexHull_mono
    exact Set.image_mono (subset_latticeCompletion A)

theorem latticeCompletion_saturated (A : Finset Z3) : LatticeSaturated (latticeCompletion A) := by
  intro p hp
  apply (mem_latticeCompletion A p).mpr
  rwa [hull_latticeCompletion] at hp

theorem characteristicMV_latticeCompletion (B : Fin 3 → Mat3) (A : Finset Z3) :
    characteristicMV B (latticeCompletion A) = characteristicMV B A :=
  characteristicMV_hull_congr B (hull_latticeCompletion A)

theorem latticeCompletion_eq_self_iff (A : Finset Z3) :
    latticeCompletion A = A ↔ LatticeSaturated A := by
  constructor
  · intro heq p hp
    rw [← heq]
    exact (mem_latticeCompletion A p).mpr hp
  · intro hsat
    apply Finset.Subset.antisymm _ (subset_latticeCompletion A)
    intro p hp
    exact hsat p ((mem_latticeCompletion A p).mp hp)

end IntegrableSystems.Simplex.TetrahedronPolytopes
