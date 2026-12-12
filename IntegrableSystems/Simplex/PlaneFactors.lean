module

public import IntegrableSystems.Simplex.RefactorizationPrinciple
public import IntegrableSystems.Simplex.Refactorization

/-!
# Four-dimensional plane factors for the book's tetrahedron map

The two-coordinate family of Bobenko--Suris, Exercise 6.27, acts on the six
specified coordinate planes. This file verifies its involutions, disjoint-plane
commutation and all four local refactorization relations entry by entry.
-/

@[expose] public section

namespace IntegrableSystems.Simplex.Tetrahedron.Concrete

variable {K : Type*} [Field K]

/-- Embed the book's two-coordinate operator in distinct coordinate positions `p,q`. -/
def planeFactor (p q : Fin 4) (a : K) : Matrix (Fin 4) (Fin 4) K :=
  fun i j ↦ if i = p then
      if j = p then -a else if j = q then 1 - a else 0
    else if i = q then
      if j = p then 1 + a else if j = q then a else 0
    else if i = j then 1 else 0

/-- The six actual plane factors, in canonical plane order. -/
def factor : Fin 6 → K → Matrix (Fin 4) (Fin 4) K :=
  ![planeFactor 0 1, planeFactor 0 2, planeFactor 1 2,
    planeFactor 0 3, planeFactor 1 3, planeFactor 2 3]

/-- Every one-parameter plane factor is its own inverse. -/
theorem factor_involutive (i : Fin 6) (a : K) : factor i a * factor i a = 1 := by
  ext r s
  fin_cases i <;> fin_cases r <;> fin_cases s
  all_goals simp [factor, planeFactor, Matrix.mul_apply, Fin.sum_univ_succ]
  all_goals ring

/-- Factors on all three pairs of disjoint coordinate planes commute. -/
theorem disjointCommute : RefactorizationPrinciple.DisjointCommute (factor (K := K)) := by
  constructor <;> intro a b
  all_goals change _ * _ = _ * _
  all_goals ext r s
  all_goals fin_cases r <;> fin_cases s
  all_goals simp [factor, planeFactor, Matrix.mul_apply, Fin.sum_univ_succ]

/-- The original local denominator chart. -/
def LocalDomain (q : Triple K) : Prop := denominator q.1 q.2.1 q.2.2 ≠ 0

set_option maxHeartbeats 800000 in
/-- The same rational triple map refactorizes each of the four actual coordinate triangles. -/
theorem refactorizes : RefactorizationPrinciple.Refactorizes (factor (K := K)) map LocalDomain := by
  constructor <;> rintro ⟨a, b, c⟩ h
  all_goals change denominator a b c ≠ 0 at h
  all_goals unfold RefactorizationPrinciple.LocalRefactorization
  all_goals ext r s
  all_goals fin_cases r <;> fin_cases s
  all_goals simp [factor, planeFactor, Matrix.mul_apply, Fin.sum_univ_succ, map]
  all_goals field_simp
  all_goals dsimp [denominator]
  all_goals ring

end IntegrableSystems.Simplex.Tetrahedron.Concrete
