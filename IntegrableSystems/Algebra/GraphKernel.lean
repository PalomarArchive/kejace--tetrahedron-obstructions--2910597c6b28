module

public import Mathlib.Data.Matrix.Mul

/-!
# Natural-number kernels of functions

The graph kernel has outputs as rows and inputs as columns. Thus `kernel g * kernel f`
represents first applying `f`, then `g`. Finite summation introduces no multiplicity:
each input has exactly one intermediate output. Equality of these deterministic kernels
is faithful, including columnwise equality on a specified domain. No reconstruction claim
for arbitrary weights is made.
-/

@[expose] public section

namespace IntegrableSystems.GraphKernel

variable {X Y Z : Type*}

/-- The natural-number indicator of a function's graph, with output first. -/
def kernel [DecidableEq Y] (f : X → Y) : Matrix Y X ℕ :=
  fun y x ↦ if y = f x then 1 else 0

@[simp]
theorem kernel_apply_self [DecidableEq Y] (f : X → Y) (x : X) :
    kernel f (f x) x = 1 := by
  simp [kernel]

/-- The matrix product has the same order as function composition. Only the intermediate
state space needs to be finite. -/
theorem kernel_comp [Fintype Y] [DecidableEq Y] [DecidableEq Z]
    (g : Y → Z) (f : X → Y) :
    kernel g * kernel f = kernel (g ∘ f) := by
  ext z x
  simp [Matrix.mul_apply, kernel, mul_ite]

@[simp]
theorem kernel_id [DecidableEq X] : kernel (id : X → X) = 1 := by
  ext y x
  simp [kernel, Matrix.one_apply]

/-- A single deterministic kernel column determines the corresponding function value. -/
theorem column_eq_iff [DecidableEq Y] (f g : X → Y) (x : X) :
    (fun y ↦ kernel f y x) = (fun y ↦ kernel g y x) ↔ f x = g x := by
  constructor
  · intro h
    have he := congrFun h (f x)
    by_contra hne
    simp [kernel, hne] at he
  · intro h
    funext y
    simp [kernel, h]

/-- Graph kernels faithfully represent functions. -/
theorem kernel_injective [DecidableEq Y] :
    Function.Injective (kernel : (X → Y) → Matrix Y X ℕ) := by
  intro f g h
  funext x
  apply (column_eq_iff f g x).mp
  exact congrArg (fun M : Matrix Y X ℕ ↦ fun y ↦ M y x) h

@[simp]
theorem kernel_eq_iff [DecidableEq Y] (f g : X → Y) :
    kernel f = kernel g ↔ f = g := kernel_injective.eq_iff

/-- Restricted equality identifies precisely the admitted columns, without asserting
equality of the whole matrix. -/
theorem columns_eqOn_iff [DecidableEq Y] (f g : X → Y) (D : Set X) :
    (∀ x ∈ D, (fun y ↦ kernel f y x) = (fun y ↦ kernel g y x)) ↔ Set.EqOn f g D := by
  simp only [column_eq_iff, Set.EqOn]

end IntegrableSystems.GraphKernel
