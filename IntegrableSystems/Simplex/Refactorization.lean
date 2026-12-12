module

public import IntegrableSystems.Simplex.TetrahedronMap
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.LinearCombination

/-!
# Unique matrix refactorization for the tetrahedron map

Bobenko–Suris, *Discrete Differential Geometry*, Exercise 6.27 and Appendix p. 384.
The three matrices act on the indicated coordinate planes. On `a+c-abc ≠ 0`,
`L₂₃(c) L₁₃(b) L₁₂(a)` has exactly one factorization in the opposite order with factors
from these one-parameter families, and its parameters are the tetrahedron-map output.

Uniqueness is proved from three matrix entries, not assumed from the product identity.
-/

@[expose] public section

namespace IntegrableSystems.Simplex.Tetrahedron

variable {K : Type*} [Field K]

/-- The book's local linear operator on coordinate plane `12`. -/
def L₁₂ (a : K) : Matrix (Fin 3) (Fin 3) K := !![-a, 1 - a, 0; 1 + a, a, 0; 0, 0, 1]

/-- The local linear operator on coordinate plane `13`. -/
def L₁₃ (b : K) : Matrix (Fin 3) (Fin 3) K := !![-b, 0, 1 - b; 0, 1, 0; 1 + b, 0, b]

/-- The local linear operator on coordinate plane `23`. -/
def L₂₃ (c : K) : Matrix (Fin 3) (Fin 3) K := !![1, 0, 0; 0, -c, 1 - c; 0, 1 + c, c]

/-- Three entries of a refactorization determine the middle parameter and the two products. -/
theorem refactorization_coefficients (a b c u v w : K)
    (h : L₂₃ c * L₁₃ b * L₁₂ a = L₁₂ u * L₁₃ v * L₂₃ w) :
    v = denominator a b c ∧ u * v = a * b ∧ v * w = b * c := by
  have hs := And.intro (congrArg (fun M : Matrix (Fin 3) (Fin 3) K ↦ M 2 0) h)
    (And.intro (congrArg (fun M : Matrix (Fin 3) (Fin 3) K ↦ M 0 0) h)
      (congrArg (fun M : Matrix (Fin 3) (Fin 3) K ↦ M 2 2) h))
  simp [L₁₂, L₁₃, L₂₃, Matrix.mul_apply, Fin.sum_univ_succ] at hs
  refine ⟨?_, ?_, ?_⟩
  · unfold denominator
    linear_combination -hs.1
  · linear_combination -hs.2.1
  · linear_combination -hs.2.2

/-- The matrix refactorization has at most one output triple on the regular domain. -/
theorem eq_map_of_refactorization (a b c u v w : K) (hD : denominator a b c ≠ 0)
    (h : L₂₃ c * L₁₃ b * L₁₂ a = L₁₂ u * L₁₃ v * L₂₃ w) :
    (u, v, w) = map (a, b, c) := by
  rcases refactorization_coefficients a b c u v w h with ⟨hv, hu, hw⟩
  simpa only [map, Prod.mk.injEq, hv, eq_div_iff_mul_eq hD, true_and, mul_comm] using
    And.intro hu hw

/-- Existence: the tetrahedron-map output gives the book's opposite-order factorization. -/
theorem refactorization_map (a b c : K) (hD : denominator a b c ≠ 0) :
    L₂₃ c * L₁₃ b * L₁₂ a =
      L₁₂ (map (a, b, c)).1 * L₁₃ (map (a, b, c)).2.1 * L₂₃ (map (a, b, c)).2.2 := by
  ext i j
  fin_cases i <;> fin_cases j
  all_goals simp [L₁₂, L₁₃, L₂₃, Matrix.mul_apply, Fin.sum_univ_succ, map]
  all_goals field_simp
  all_goals dsimp [denominator]
  all_goals ring

/-- Existence and uniqueness together identify refactorization with the rational map. -/
theorem refactorization_iff (a b c u v w : K) (hD : denominator a b c ≠ 0) :
    L₂₃ c * L₁₃ b * L₁₂ a = L₁₂ u * L₁₃ v * L₂₃ w ↔
      (u, v, w) = map (a, b, c) := by
  constructor
  · exact eq_map_of_refactorization a b c u v w hD
  · intro h
    simpa only [← h] using refactorization_map a b c hD

/-- Every regular input has exactly one opposite-order factorization in these families. -/
theorem unique_refactorization (a b c : K) (hD : denominator a b c ≠ 0) :
    ∃! t : Triple K, L₂₃ c * L₁₃ b * L₁₂ a = L₁₂ t.1 * L₁₃ t.2.1 * L₂₃ t.2.2 :=
  ⟨map (a, b, c), refactorization_map a b c hD,
    fun t ht ↦ eq_map_of_refactorization a b c t.1 t.2.1 t.2.2 hD ht⟩

end IntegrableSystems.Simplex.Tetrahedron
