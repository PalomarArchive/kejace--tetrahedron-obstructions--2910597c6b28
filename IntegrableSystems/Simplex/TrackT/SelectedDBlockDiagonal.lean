module

public import IntegrableSystems.Simplex.TrackT.SelectedDRealization
public import IntegrableSystems.Simplex.TrackT.SelectedDBlockDiagonalAlgebra
public import IntegrableSystems.Simplex.TrackT.SelectedDFourSimplex

/-!
# A three-label obstruction to shape-A realizations of the selected D map

The regular interactions of `(0,0,1)`, `(0,1,1)` and `(1,1,1)` close inside
those three labels. We retain the actual local relation, including singular
blocks, when extracting their scalar constraints. This rules out faithful
shape-A realizations on the entire original chart. A rational generator
undefined at a witness, or a different matrix embedding, is not covered.
-/

@[expose] public section

namespace IntegrableSystems.Simplex.TrackT.SelectedDBlockDiagonal

open LocalTetrahedron3x3 SelectedDSlaving SelectedDRealization

variable {K E : Type*} [Field K] [Field E]

/-- Three distinct labels with unit third coordinate. -/
def point (i : Fin 3) : Fin 3 → K :=
  ![![0, 0, 1], ![0, 1, 1], ![1, 1, 1]] i

/-- Every original-chart shape-A realization satisfies the finite restriction. -/
theorem obeys_of_realizes (f : (Fin 3 → K) → Fin 5 → E)
    (h : Realizes (fun p ↦ shapeA (f p))) : Obeys (fun i ↦ f (point i)) := by
  intro x y z t hy
  have hq : Regular (point (K := K) x, point y, point z, point t) := by
    fin_cases y <;> fin_cases z <;> simp_all [Regular, point]
  have hc := (localEquation_shapeA_iff _ _ _ _ _ _ _ _).mp (h _ hq)
  fin_cases y
  · exact (hy rfl).elim
  all_goals
    fin_cases x <;> fin_cases z <;> fin_cases t <;> simpa [point, map] using hc

/-- One of two explicit pairs has equal generator parameters in every shape-A realization. -/
theorem collision_of_realizes (f : (Fin 3 → K) → Fin 5 → E)
    (h : Realizes (fun p ↦ shapeA (f p))) :
    f (point 1) = f (point 2) ∨ f (point 0) = f (point 1) :=
  collision _ (obeys_of_realizes f h)

/-- The collision occurs in the actual shared matrices, not just a chosen parameter name. -/
theorem matrix_collision (f : (Fin 3 → K) → Fin 5 → E)
    (h : Realizes (fun p ↦ shapeA (f p))) :
    shapeA (f (point 1)) = shapeA (f (point 2)) ∨
      shapeA (f (point 0)) = shapeA (f (point 1)) :=
  (collision_of_realizes f h).imp (congrArg shapeA) (congrArg shapeA)

/-- No faithful shared shape-A generator realizes selected D, including singular generators. -/
theorem not_faithful (f : (Fin 3 → K) → Fin 5 → E) :
    ¬ (Realizes (fun p ↦ shapeA (f p)) ∧ Function.Injective (fun p ↦ shapeA (f p))) := by
  rintro ⟨h, hi⟩
  rcases matrix_collision f h with he | he
  · have hc := congrFun (hi he) 0
    simp [point] at hc
  · have hc := congrFun (hi he) 1
    simp [point] at hc

/-- Raw local uniqueness is impossible even without any determinant assumption. -/
theorem not_unique (f : (Fin 3 → K) → Fin 5 → E) :
    ¬ UniqueRealizes (fun p ↦ shapeA (f p)) :=
  fun h ↦ not_faithful f ⟨h.realizes, h.injective⟩

/-- The existential faithful shape-A formulation fails over every pair of fields. -/
theorem not_exists_faithful : ¬ ∃ f : (Fin 3 → K) → Fin 5 → E,
    Realizes (fun p ↦ shapeA (f p)) ∧ Function.Injective (fun p ↦ shapeA (f p)) := by
  rintro ⟨f, h⟩
  exact not_faithful f h

/-- Shared injective relabeling cannot repair the obstruction on the transported original chart. -/
theorem no_faithful_relabeling {X : Type*} (e : (Fin 3 → K) ↪ X) (f : X → Fin 5 → E)
    (h : Realizes (fun p ↦ shapeA (f (e p))))
    (hi : Function.Injective (fun x ↦ shapeA (f x))) : False :=
  not_faithful (fun p ↦ f (e p)) ⟨h, hi.comp e.injective⟩

/-- A weakly slaved four-simplex map with nonempty path charts and no faithful shape-A origin
on its full original chart. The strong-slaving reading is not refuted by this map. -/
theorem weak_counterexample :
    Slaving.SlavedFourth (map (K := K)) domain ∧
    (∀ s : FourSimplex.State (Fin 3 → K), FourSimplex.PathsRegular map Regular s →
      FourSimplex.leftPath map s = FourSimplex.rightPath map s) ∧
    (∃ s, FourSimplex.PathsRegular (map (K := K)) Regular s) ∧
    ¬ ∃ f : (Fin 3 → K) → Fin 5 → E,
      Realizes (fun p ↦ shapeA (f p)) ∧ Function.Injective (fun p ↦ shapeA (f p)) :=
  ⟨slavedFourth, fourSimplex, ⟨_, pathsRegular_control⟩, not_exists_faithful⟩

end IntegrableSystems.Simplex.TrackT.SelectedDBlockDiagonal
