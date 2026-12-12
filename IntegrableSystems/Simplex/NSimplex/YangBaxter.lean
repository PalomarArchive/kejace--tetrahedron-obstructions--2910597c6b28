module

public import IntegrableSystems.Simplex.NSimplex.Relabel
public import IntegrableSystems.Simplex.PairMap
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Tactic.FinCases

/-!
# The case `N = 2`: the set-theoretic Yang–Baxter equation

The three edges `(0,1)`, `(0,2)`, `(1,2)` of the triangle are the three tensor factors, and the
three vertex stars are the pairs `(0,1)`, `(0,2)`, `(1,2)` (`rk2`). The left N-simplex path is
`R₂₃ ∘ R₁₃ ∘ R₁₂` and the right one `R₁₂ ∘ R₁₃ ∘ R₂₃`, so the N-simplex equation at `N = 2` is
the Yang–Baxter equation `R₁₂ R₁₃ R₂₃ = R₂₃ R₁₃ R₁₂` (`isNSimplexMap_lift2_iff`), with
`PairMap.onPair` as the supported map.
-/

@[expose] public section

namespace IntegrableSystems.Simplex.NSimplex

variable {X : Type*}

/-- The set-theoretic Yang–Baxter equation on `X³`, in the coordinates `0, 1, 2`. -/
def IsYangBaxterMap (R : X × X → X × X) : Prop :=
  ∀ x : Fin 3 → X, onPair R 1 2 (onPair R 0 2 (onPair R 0 1 x)) =
    onPair R 0 1 (onPair R 0 2 (onPair R 1 2 x))

/-- Lexicographic rank of an edge of the triangle. -/
def rk2 (e : Edge 2) : Fin 3 :=
  (![![0, 0, 1], ![0, 0, 2], ![0, 0, 0]] : Fin 3 → Fin 3 → Fin 3) e.1.1 e.1.2

/-- The edge of the triangle with a given lexicographic rank. -/
def unrk2 : Fin 3 → Edge 2 := ![⟨(0, 1), by decide⟩, ⟨(0, 2), by decide⟩, ⟨(1, 2), by decide⟩]

/-- The ranks of the vertex stars. -/
def star2 : Fin 3 → Fin 2 → Fin 3 := ![![0, 1], ![0, 2], ![1, 2]]

theorem rk2_unrk2 : ∀ i, rk2 (unrk2 i) = i := by decide

theorem unrk2_rk2 : ∀ e, unrk2 (rk2 e) = e := by decide

theorem rk2_starEdge : ∀ v m, rk2 (starEdge v m) = star2 v m := by decide

theorem rk2_ne_of_not_incident : ∀ v e, ¬ Incident v e → ∀ m, rk2 e ≠ star2 v m := by decide

/-- A pair map as a map of `Fin 2`-tuples. -/
def lift2 (R : X × X → X × X) (q : Fin 2 → X) : Fin 2 → X :=
  ![(R (q 0, q 1)).1, (R (q 0, q 1)).2]

theorem step_lift2 (R : X × X → X × X) (v : Fin 3) (i j : Fin 3)
    (hi : star2 v 0 = i) (hj : star2 v 1 = j) (hij : i ≠ j) (y : Fin 3 → X) :
    step (lift2 R) v (y ∘ rk2) = onPair R i j y ∘ rk2 := by
  have hr := onPair_read R i j y hij
  have c₀ : onPair R i j y i = (R (y i, y j)).1 := congrArg Prod.fst hr
  have c₁ : onPair R i j y j = (R (y i, y j)).2 := congrArg Prod.snd hr
  refine step_comp rk2 (lift2 R) v (onPair R i j) y (fun m ↦ ?_) (fun e he ↦ ?_)
  · simp only [rk2_starEdge]
    fin_cases m <;> simp [lift2, hi, hj, c₀, c₁]
  · have h := rk2_ne_of_not_incident v e he
    exact onPair_of_ne R i j (rk2 e) y (hi ▸ h 0) (hj ▸ h 1)

theorem leftPath_lift2 (R : X × X → X × X) (y : Fin 3 → X) :
    leftPath (lift2 R) (y ∘ rk2) = onPair R 1 2 (onPair R 0 2 (onPair R 0 1 y)) ∘ rk2 := by
  have h₀ : ∀ z : Fin 3 → X, step (lift2 R) 0 (z ∘ rk2) = onPair R 0 1 z ∘ rk2 :=
    fun z ↦ step_lift2 R 0 0 1 rfl rfl (by decide) z
  have h₁ : ∀ z : Fin 3 → X, step (lift2 R) 1 (z ∘ rk2) = onPair R 0 2 z ∘ rk2 :=
    fun z ↦ step_lift2 R 1 0 2 rfl rfl (by decide) z
  have h₂ : ∀ z : Fin 3 → X, step (lift2 R) 2 (z ∘ rk2) = onPair R 1 2 z ∘ rk2 :=
    fun z ↦ step_lift2 R 2 1 2 rfl rfl (by decide) z
  have hl : List.finRange (2 + 1) = [0, 1, 2] := by decide
  simp only [NSimplex.leftPath, run, hl, List.foldl, h₀, h₁, h₂]

theorem rightPath_lift2 (R : X × X → X × X) (y : Fin 3 → X) :
    rightPath (lift2 R) (y ∘ rk2) = onPair R 0 1 (onPair R 0 2 (onPair R 1 2 y)) ∘ rk2 := by
  have h₀ : ∀ z : Fin 3 → X, step (lift2 R) 0 (z ∘ rk2) = onPair R 0 1 z ∘ rk2 :=
    fun z ↦ step_lift2 R 0 0 1 rfl rfl (by decide) z
  have h₁ : ∀ z : Fin 3 → X, step (lift2 R) 1 (z ∘ rk2) = onPair R 0 2 z ∘ rk2 :=
    fun z ↦ step_lift2 R 1 0 2 rfl rfl (by decide) z
  have h₂ : ∀ z : Fin 3 → X, step (lift2 R) 2 (z ∘ rk2) = onPair R 1 2 z ∘ rk2 :=
    fun z ↦ step_lift2 R 2 1 2 rfl rfl (by decide) z
  have hl : (List.finRange (2 + 1)).reverse = [2, 1, 0] := by decide
  simp only [NSimplex.rightPath, run, hl, List.foldl, h₀, h₁, h₂]

/-- At `N = 2` the functional N-simplex equation is the Yang–Baxter equation. -/
theorem isNSimplexMap_lift2_iff (R : X × X → X × X) :
    IsNSimplexMap (lift2 R) ↔ IsYangBaxterMap R :=
  isNSimplexMap_iff_of_relabel rk2_unrk2 unrk2_rk2 (lift2 R) _ _ (leftPath_lift2 R)
    (rightPath_lift2 R)

end IntegrableSystems.Simplex.NSimplex
