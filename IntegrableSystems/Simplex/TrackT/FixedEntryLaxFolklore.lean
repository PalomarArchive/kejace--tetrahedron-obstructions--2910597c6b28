module

public import IntegrableSystems.Simplex.TrackT.TriangularLaxFolklore
public import Mathlib.Tactic

/-!
# The literal Lax folklore claim on the entire fixed-entry slice

For `A(x) = [[a,b(x)],[c,d]]`, the original global local equation with a
unique output forces the carrier to be subsingleton whenever `c ≠ 0`.
No invertibility or injectivity assumption is added. The antidiagonal
boundary is handled using existence-generated product closure and two
literal solutions, rather than an assumed factorization uniqueness.
Together with the proved triangular case, this discharges the original
folklore implication for the full three-fixed-entry slice.
-/

@[expose] public section

namespace IntegrableSystems.Simplex.TrackT.FixedEntryLaxFolklore

open GroupTetrahedronMaps RefactorizationPrinciple

variable {K X : Type*} [Field K]

/-- A two-by-two affine slice with three fixed entries and an arbitrary upper label. -/
def matrix (a c d t : K) : Matrix (Fin 2) (Fin 2) K := !![a, t; c, d]

/-- The literal original local equation for the fixed-entry family. -/
def LocalEquation (a c d : K) (b : X → K) (q q' : Triple X) : Prop :=
  LaxEmbeddingBridge.LocalEquation (fun x ↦ matrix a c d (b x)) q q'

private theorem forward_product (a c d u v w : K) :
    emb12 (matrix a c d u) * emb13 (matrix a c d v) * emb23 (matrix a c d w) =
      !![a ^ 2, a * u + a * c * v, u * w + a * d * v;
        a * c, a * d + c ^ 2 * v, d * w + c * d * v;
        c, c * d, d ^ 2] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [matrix, emb12, emb13, emb23, Matrix.mul_apply, Fin.sum_univ_succ] <;> ring

private theorem reverse_product (a c d x y z : K) :
    emb23 (matrix a c d z) * emb13 (matrix a c d y) * emb12 (matrix a c d x) =
      !![a ^ 2, a * x, y;
        a * c * (1 + z), a * d + c * x * z, d * z;
        c * (a * d + c), c * d * (1 + x), d ^ 2] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [matrix, emb12, emb13, emb23, Matrix.mul_apply, Fin.sum_univ_succ] <;> ring

/-- All seven nonconstant entry equations, with no discarded singular or diagonal case. -/
theorem local_iff (a c d : K) (b : X → K) (q q' : Triple X) :
    LocalEquation a c d b q q' ↔
      a * b q'.1 + a * c * b q'.2.1 = a * b q.1 ∧
      b q'.1 * b q'.2.2 + a * d * b q'.2.1 = b q.2.1 ∧
      a * c = a * c * (1 + b q.2.2) ∧
      a * d + c ^ 2 * b q'.2.1 = a * d + c * b q.1 * b q.2.2 ∧
      d * b q'.2.2 + c * d * b q'.2.1 = d * b q.2.2 ∧
      c = c * (a * d + c) ∧
      c * d = c * d * (1 + b q.1) := by
  rw [LocalEquation, LaxEmbeddingBridge.LocalEquation, forward_product, reverse_product]
  constructor
  · intro h
    exact ⟨congrArg (fun M ↦ M 0 1) h, congrArg (fun M ↦ M 0 2) h,
      congrArg (fun M ↦ M 1 0) h, congrArg (fun M ↦ M 1 1) h,
      congrArg (fun M ↦ M 1 2) h, congrArg (fun M ↦ M 2 0) h,
      congrArg (fun M ↦ M 2 1) h⟩
  · rintro ⟨h01, h02, h10, h11, h12, h20, h21⟩
    ext i j
    fin_cases i <;> fin_cases j <;>
      first | exact h01 | exact h02 | exact h10 | exact h11 | exact h12 |
        exact h20 | exact h21 | rfl

private theorem subsingleton_of_label_zero (a c d : K) (b : X → K)
    (R : Triple X → Triple X) (hb : ∀ x, b x = 0)
    (h : ∀ q q', LocalEquation a c d b q q' ↔ q' = R q) : Subsingleton X := by
  constructor
  intro x y
  let q : Triple X := (x, x, x)
  have he := (h q (R q)).mpr rfl
  have hx : LocalEquation a c d b q (x, x, x) := by
    simpa only [LocalEquation, LaxEmbeddingBridge.LocalEquation, hb] using he
  have hy : LocalEquation a c d b q (y, x, x) := by
    simpa only [LocalEquation, LaxEmbeddingBridge.LocalEquation, hb] using he
  exact congrArg (fun t : Triple X ↦ t.1)
    (((h q _).mp hx).trans ((h q _).mp hy).symm)

/-- The antidiagonal boundary has exactly a middle product and an outer factorization
equation. Their output orientation is the original folklore orientation. -/
theorem antidiagonal_local_iff (b : X → K) (q q' : Triple X) :
    LocalEquation 0 1 0 b q q' ↔
      b q'.1 * b q'.2.2 = b q.2.1 ∧ b q'.2.1 = b q.1 * b q.2.2 := by
  simp [local_iff]

/-- On the antidiagonal boundary, original existence supplies a product label, after
which the two outer-swapped outputs force equality of any two carrier points. -/
theorem subsingleton_of_antidiagonal (b : X → K) (R : Triple X → Triple X)
    (h : ∀ q q', LocalEquation 0 1 0 b q q' ↔ q' = R q) : Subsingleton X := by
  constructor
  intro x z
  let m := (R (x, x, z)).2.1
  have hm : b m = b x * b z :=
    ((antidiagonal_local_iff b (x, x, z) (R (x, x, z))).mp
      ((h _ _).mpr rfl)).2
  have hx : LocalEquation 0 1 0 b (x, m, z) (x, m, z) :=
    (antidiagonal_local_iff b _ _).mpr ⟨hm.symm, hm⟩
  have hz : LocalEquation 0 1 0 b (x, m, z) (z, m, x) :=
    (antidiagonal_local_iff b _ _).mpr ⟨by simpa only [mul_comm] using hm.symm, hm⟩
  exact congrArg (fun t : Triple X ↦ t.1)
    (((h _ _).mp hx).trans ((h _ _).mp hz).symm)

/-- Sharp nontriangular rigidity: with the lower-left entry nonzero, the original
global local iff forces the carrier to be subsingleton, even with duplicate labels.
The statement includes empty carriers and assumes no nonzero diagonal entries. -/
theorem subsingleton_of_lower_ne_zero (a c d : K) (b : X → K)
    (R : Triple X → Triple X) (hc : c ≠ 0)
    (h : ∀ q q', LocalEquation a c d b q q' ↔ q' = R q) : Subsingleton X := by
  by_cases ha : a = 0
  · by_cases hd : d = 0
    · constructor
      intro x y
      have he := (local_iff a c d b (x, x, x) (R (x, x, x))).mp
        ((h _ _).mpr rfl)
      have hc1 : c = 1 := by
        apply mul_left_cancel₀ hc
        simpa only [ha, hd, zero_mul, zero_add, mul_one] using he.2.2.2.2.2.1.symm
      have hs := subsingleton_of_antidiagonal b R (by simpa only [ha, hd, hc1] using h)
      exact hs.elim x y
    · apply subsingleton_of_label_zero a c d b R ?_ h
      intro x
      have he := (local_iff a c d b (x, x, x) (R (x, x, x))).mp
        ((h _ _).mpr rfl)
      have hz : (c * d) * b x = 0 := by linear_combination -he.2.2.2.2.2.2
      exact (mul_eq_zero.mp hz).resolve_left (mul_ne_zero hc hd)
  · apply subsingleton_of_label_zero a c d b R ?_ h
    intro x
    have he := (local_iff a c d b (x, x, x) (R (x, x, x))).mp
      ((h _ _).mpr rfl)
    have hz : (a * c) * b x = 0 := by linear_combination -he.2.2.1
    exact (mul_eq_zero.mp hz).resolve_left (mul_ne_zero ha hc)

/-- A nontrivial carrier with the original global local iff forces this fixed-entry
family to be upper triangular. This is a consequence, not an extra family premise. -/
theorem lower_eq_zero_of_nontrivial [Nontrivial X] (a c d : K) (b : X → K)
    (R : Triple X → Triple X)
    (h : ∀ q q', LocalEquation a c d b q q' ↔ q' = R q) : c = 0 := by
  by_contra hc
  have hs := subsingleton_of_lower_ne_zero a c d b R hc h
  obtain ⟨x, y, hxy⟩ := exists_pair_ne X
  exact hxy (hs.elim x y)

/-- The complete original Lax folklore implication for every family with three fixed
entries. Neither invertibility, label injectivity, nonzero diagonals nor a nonempty carrier
is assumed. The nontriangular stratum collapses by original uniqueness; the triangular
stratum uses its proved actual six-factor recovery. -/
theorem fixedThreeEntry (a c d : K) (b : X → K) (R : Triple X → Triple X)
    (h : ∀ q q' : Triple X,
      emb12 (matrix a c d (b q'.1)) * emb13 (matrix a c d (b q'.2.1)) *
          emb23 (matrix a c d (b q'.2.2)) =
        emb23 (matrix a c d (b q.2.2)) * emb13 (matrix a c d (b q.2.1)) *
          emb12 (matrix a c d (b q.1)) ↔ q' = R q) : IsTetrahedronMap R := by
  by_cases hc : c = 0
  · subst c
    exact TriangularLaxFolklore.fixedDiagonalTriangular a d b R h
  · have hs := subsingleton_of_lower_ne_zero a c d b R hc h
    intro s
    funext i
    exact hs.elim _ _

end IntegrableSystems.Simplex.TrackT.FixedEntryLaxFolklore
