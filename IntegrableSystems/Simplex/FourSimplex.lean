module

public import IntegrableSystems.Simplex.SupportedMap
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Fintype.Fin
public import Mathlib.Tactic.FinCases

/-!
# Supported maps and the functional 4-simplex equation

The ordered supports are `(1234)`, `(1567)`, `(2589)`, `(368,10)`, and `(479,10)`,
as in Konstantinou-Rizos, arXiv:2303.13333v2, equation (3). Coordinates below are
zero-based. This is a map identity on ten factors, distinct from cube completion.
-/

@[expose] public section

namespace IntegrableSystems.Simplex

/-- Four ordered inputs, using right-associated products. -/
abbrev Quadruple (X : Type*) := X × X × X × X

variable {ι X : Type*} [DecidableEq ι]

/-- Read four coordinates in the specified order. -/
def readQuadruple (x : ι → X) (i j k l : ι) : Quadruple X := (x i, x j, x k, x l)

/-- Apply a quadruple map on four specified coordinates. -/
def onQuadruple (R : Quadruple X → Quadruple X) (i j k l : ι) (x : ι → X) : ι → X :=
  let y := R (readQuadruple x i j k l)
  Function.update (Function.update (Function.update (Function.update x i y.1)
    j y.2.1) k y.2.2.1) l y.2.2.2

/-- Coordinates outside the declared support remain unchanged. -/
theorem onQuadruple_of_ne (R : Quadruple X → Quadruple X) (i j k l m : ι) (x : ι → X)
    (hmi : m ≠ i) (hmj : m ≠ j) (hmk : m ≠ k) (hml : m ≠ l) :
    onQuadruple R i j k l x m = x m := by
  simp [onQuadruple, hmi, hmj, hmk, hml]

/-- Distinct support sites recover the four components of the original map. -/
theorem onQuadruple_read (R : Quadruple X → Quadruple X) (i j k l : ι) (x : ι → X)
    (hij : i ≠ j) (hik : i ≠ k) (hil : i ≠ l) (hjk : j ≠ k) (hjl : j ≠ l)
    (hkl : k ≠ l) :
    readQuadruple (onQuadruple R i j k l x) i j k l = R (readQuadruple x i j k l) := by
  simp [readQuadruple, onQuadruple, hij, hik, hil, hjk, hjl, hkl]

namespace FourSimplex

/-- The ten factors of the functional 4-simplex equation. -/
abbrev State (X : Type*) := Fin 10 → X

variable (R : Quadruple X → Quadruple X)

/-- Support `(1234)` in the source's one-based numbering. -/
def stepA : State X → State X := onQuadruple R 0 1 2 3
/-- Support `(1567)`. -/
def stepB : State X → State X := onQuadruple R 0 4 5 6
/-- Support `(2589)`. -/
def stepC : State X → State X := onQuadruple R 1 4 7 8
/-- Support `(368,10)`. -/
def stepD : State X → State X := onQuadruple R 2 5 7 9
/-- Support `(479,10)`. -/
def stepE : State X → State X := onQuadruple R 3 6 8 9

/-- Apply the five supports in the order A, B, C, D, E. -/
def leftPath (x : State X) : State X :=
  stepE R (stepD R (stepC R (stepB R (stepA R x))))

/-- Apply the same five supports in reverse order. -/
def rightPath (x : State X) : State X :=
  stepA R (stepB R (stepC R (stepD R (stepE R x))))

/-- Every local map on both actual computation paths is in its declared domain. -/
def PathsRegular (domain : Quadruple X → Prop) (x : State X) : Prop :=
  domain (readQuadruple x 0 1 2 3) ∧
  domain (readQuadruple (stepA R x) 0 4 5 6) ∧
  domain (readQuadruple (stepB R (stepA R x)) 1 4 7 8) ∧
  domain (readQuadruple (stepC R (stepB R (stepA R x))) 2 5 7 9) ∧
  domain (readQuadruple (stepD R (stepC R (stepB R (stepA R x)))) 3 6 8 9) ∧
  domain (readQuadruple x 3 6 8 9) ∧
  domain (readQuadruple (stepE R x) 2 5 7 9) ∧
  domain (readQuadruple (stepD R (stepE R x)) 1 4 7 8) ∧
  domain (readQuadruple (stepC R (stepD R (stepE R x))) 0 4 5 6) ∧
  domain (readQuadruple (stepB R (stepC R (stepD R (stepE R x)))) 0 1 2 3)

end FourSimplex
end IntegrableSystems.Simplex
