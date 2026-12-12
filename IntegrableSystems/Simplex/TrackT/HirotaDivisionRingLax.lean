module

public import IntegrableSystems.Simplex.TrackT.HirotaDivisionRingLocal
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.Tactic.FinCases

/-!
# The ordered Hirota local matrix refactorization

Doliwa--Kashaev, arXiv:2005.11840, §2.2, Proposition 2.2 and equation (2.8).
The source's multiplication order is retained over a division ring. This is
three-factor uniqueness under the single sum guard, not six-factor uniqueness
or the tetrahedron identity.
-/

@[expose] public section

namespace IntegrableSystems.Simplex.TrackT.HirotaDivisionRingLax

open RefactorizationPrinciple HirotaCompanionCharts

section Ring

variable {K : Type*} [Ring K]

/-- The source matrix `L(y)` on the first two coordinate lines. -/
def factor12 (y : K) : Matrix (Fin 3) (Fin 3) K :=
  !![y, 1, 0; 1, 0, 0; 0, 0, 1]

/-- The source matrix `L(y)` on the first and third coordinate lines. -/
def factor13 (y : K) : Matrix (Fin 3) (Fin 3) K :=
  !![y, 0, 1; 0, 1, 0; 1, 0, 0]

/-- The source matrix `L(y)` on the last two coordinate lines. -/
def factor23 (y : K) : Matrix (Fin 3) (Fin 3) K :=
  !![1, 0, 0; 0, y, 1; 0, 1, 0]

/-- Exactly the three nonconstant equations in the source matrix equality. -/
def LocalRelation (q o : Triple K) : Prop :=
  o.2.1 * o.1 = q.1 * q.2.1 ∧ o.2.1 = q.1 + q.2.2 ∧ o.1 + o.2.2 = q.2.1

/-- The forward three-factor product, preserving the input order. -/
theorem forward_product (q : Triple K) :
    factor12 q.1 * factor13 q.2.1 * factor23 q.2.2 =
      !![q.1 * q.2.1, q.1 + q.2.2, 1; q.2.1, 1, 0; 1, 0, 0] := by
  ext i j
  fin_cases i <;> fin_cases j
  all_goals simp [factor12, factor13, factor23, Matrix.mul_apply, Fin.sum_univ_succ,
    add_comm]

/-- The reverse three-factor product, with every ordered product unchanged. -/
theorem reverse_product (o : Triple K) :
    factor23 o.2.2 * factor13 o.2.1 * factor12 o.1 =
      !![o.2.1 * o.1, o.2.1, 1; o.1 + o.2.2, 1, 0; 1, 0, 0] := by
  ext i j
  fin_cases i <;> fin_cases j
  all_goals simp [factor12, factor13, factor23, Matrix.mul_apply, Fin.sum_univ_succ,
    add_comm]

/-- Matrix equality is exactly the three scalar equations printed after source (2.8). -/
theorem matrix_relation_iff (q o : Triple K) :
    factor12 q.1 * factor13 q.2.1 * factor23 q.2.2 =
      factor23 o.2.2 * factor13 o.2.1 * factor12 o.1 ↔ LocalRelation q o := by
  rw [forward_product, reverse_product]
  constructor
  · intro h
    exact ⟨(congrArg (fun m ↦ m 0 0) h).symm,
      (congrArg (fun m ↦ m 0 1) h).symm, (congrArg (fun m ↦ m 1 0) h).symm⟩
  · rintro ⟨h1, h2, h3⟩
    ext i j
    fin_cases i <;> fin_cases j
    all_goals first | exact h1.symm | exact h2.symm | exact h3.symm | rfl

end Ring

section DivisionRing

variable {K : Type*} [DivisionRing K]

/-- The literal map satisfies the ordered relation under only its actual sum denominator. -/
theorem local_relation (q : Triple K) (h : q.1 + q.2.2 ≠ 0) :
    LocalRelation q (original q) :=
  ⟨HirotaDivisionRingLocal.original_left_product q h, rfl,
    HirotaDivisionRingLocal.original_sum q h⟩

/-- The three ordered scalar equations determine the literal map under its single pivot. -/
theorem relation_iff (q o : Triple K) (h : q.1 + q.2.2 ≠ 0) :
    LocalRelation q o ↔ original q = o := by
  constructor
  · rintro ⟨h1, h2, h3⟩
    have hu : (original q).1 = o.1 := by
      apply mul_left_cancel₀ h
      exact (HirotaDivisionRingLocal.original_left_product q h).trans
        (by simpa only [h2] using h1.symm)
    have hw : (original q).2.2 = o.2.2 := by
      apply add_left_cancel (a := o.1)
      simpa only [hu] using (HirotaDivisionRingLocal.original_sum q h).trans h3.symm
    exact Prod.ext hu (Prod.ext h2.symm hw)
  · intro ho
    rw [← ho]
    exact local_relation q h

/-- The source three-factor matrix equation is equivalent to the literal ordered formula. -/
theorem matrix_iff (q o : Triple K) (h : q.1 + q.2.2 ≠ 0) :
    factor12 q.1 * factor13 q.2.1 * factor23 q.2.2 =
      factor23 o.2.2 * factor13 o.2.1 * factor12 o.1 ↔ original q = o :=
  (matrix_relation_iff q o).trans (relation_iff q o h)

/-- The literal Hirota map satisfies source equation (2.8) on its sum denominator chart. -/
theorem matrix_original (q : Triple K) (h : q.1 + q.2.2 ≠ 0) :
    factor12 q.1 * factor13 q.2.1 * factor23 q.2.2 =
      factor23 (original q).2.2 * factor13 (original q).2.1 *
        factor12 (original q).1 :=
  (matrix_iff q (original q) h).mpr rfl

end DivisionRing

end IntegrableSystems.Simplex.TrackT.HirotaDivisionRingLax
