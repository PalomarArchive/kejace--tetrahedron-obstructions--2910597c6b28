module

public import IntegrableSystems.Simplex.TGL2Finite.DiagonalPreserving
public import IntegrableSystems.Simplex.TGL2Finite.CommonOrientation

/-!
# The tetrahedron equation for small families with rigid diagonals

This file combines the two positive results. For an arbitrary family of two-by-two matrices
with nonzero diagonal entries on a finite carrier, where the integers `1, …, |X|` are nonzero
in the field (characteristic zero, or fewer than `p` elements in characteristic `p`), the
original local iff forces a common triangular orientation. If in addition the local map
preserves the diagonal entries, or the diagonal pairs are rigid, the map is a tetrahedron
map. The twisted triangular families show that the hypothesis on the diagonal entries cannot
be dropped: over the field with seven elements they have twenty-one matrices.
-/

@[expose] public section

namespace IntegrableSystems.Simplex.TGL2Finite

open GroupTetrahedronMaps RefactorizationPrinciple
open TrackT TrackT.LaxEmbeddingBridge

variable {K X : Type*} [Field K]

/-- A matrix with vanishing lower-left entry is an upper-triangular block. -/
theorem eq_tri_of_lower_left (M : Matrix (Fin 2) (Fin 2) K) (h : M 1 0 = 0) :
    M = tri (M 0 0) (M 0 1) (M 1 1) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [tri, h]

/-- A matrix with vanishing upper-right entry is a lower-triangular block. -/
theorem eq_ltri_of_upper_right (M : Matrix (Fin 2) (Fin 2) K) (h : M 0 1 = 0) :
    M = ltri (M 0 0) (M 1 0) (M 1 1) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [ltri, h]

/-- A family with one common triangular orientation, nonzero diagonal entries and the
original local iff is a tetrahedron map when its local map preserves the diagonal entries. -/
theorem tetrahedron_of_triangular_diagonal_preserving (A : X → Matrix (Fin 2) (Fin 2) K)
    (htri : (∀ x, A x 1 0 = 0) ∨ (∀ x, A x 0 1 = 0)) (ha : ∀ x, A x 0 0 ≠ 0)
    (hd : ∀ x, A x 1 1 ≠ 0) (R : Triple X → Triple X)
    (h : ∀ q q', LocalEquation A q q' ↔ q' = R q)
    (hdiag : ∀ q, (A (R q).1 0 0, A (R q).1 1 1) = (A q.1 0 0, A q.1 1 1) ∧
      (A (R q).2.1 0 0, A (R q).2.1 1 1) = (A q.2.1 0 0, A q.2.1 1 1) ∧
      (A (R q).2.2 0 0, A (R q).2.2 1 1) = (A q.2.2 0 0, A q.2.2 1 1)) :
    IsTetrahedronMap R := by
  rcases htri with hc | hb
  · have hA : A = fun x ↦ tri (A x 0 0) (A x 0 1) (A x 1 1) :=
      funext fun x ↦ eq_tri_of_lower_left _ (hc x)
    refine tetrahedron_of_diagonal_preserving (fun x ↦ A x 0 0) (fun x ↦ A x 0 1)
      (fun x ↦ A x 1 1) ha hd R (fun q q' ↦ ?_) hdiag
    have h' := h q q'
    rw [hA] at h'
    exact h'
  · have hA : A = fun x ↦ ltri (A x 0 0) (A x 1 0) (A x 1 1) :=
      funext fun x ↦ eq_ltri_of_upper_right _ (hb x)
    refine tetrahedron_of_diagonal_preserving_lower (fun x ↦ A x 0 0) (fun x ↦ A x 1 0)
      (fun x ↦ A x 1 1) ha hd R (fun q q' ↦ ?_) hdiag
    have h' := h q q'
    rw [hA] at h'
    exact h'

/-- The three diagonal equations of the literal local relation hold in either triangular
orientation. -/
theorem diagonal_equations_of_triangular (A : X → Matrix (Fin 2) (Fin 2) K)
    (htri : (∀ x, A x 1 0 = 0) ∨ (∀ x, A x 0 1 = 0)) (q q' : Triple X)
    (h : LocalEquation A q q') :
    A q'.1 0 0 * A q'.2.1 0 0 = A q.1 0 0 * A q.2.1 0 0 ∧
      A q'.1 1 1 * A q'.2.2 0 0 = A q.2.2 0 0 * A q.1 1 1 ∧
      A q'.2.1 1 1 * A q'.2.2 1 1 = A q.2.1 1 1 * A q.2.2 1 1 := by
  rcases htri with hc | hb
  · have hA : A = fun x ↦ tri (A x 0 0) (A x 0 1) (A x 1 1) :=
      funext fun x ↦ eq_tri_of_lower_left _ (hc x)
    rw [hA] at h
    obtain ⟨e1, -, -, e4, -, e6⟩ := (tri_local_iff _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).mp h
    exact ⟨e1, e4, e6⟩
  · have hA : A = fun x ↦ ltri (A x 0 0) (A x 1 0) (A x 1 1) :=
      funext fun x ↦ eq_ltri_of_upper_right _ (hb x)
    rw [hA] at h
    obtain ⟨e1, -, e3, -, -, e6⟩ := (ltri_local_iff _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).mp h
    exact ⟨e1, e3, e6⟩

/-- A triangular family over rigid diagonal pairs, in either orientation, with the original
local iff, is a tetrahedron map. -/
theorem tetrahedron_of_triangular_rigid (A : X → Matrix (Fin 2) (Fin 2) K)
    (htri : (∀ x, A x 1 0 = 0) ∨ (∀ x, A x 0 1 = 0)) (ha : ∀ x, A x 0 0 ≠ 0)
    (hd : ∀ x, A x 1 1 ≠ 0) (R : Triple X → Triple X)
    (h : ∀ q q', LocalEquation A q q' ↔ q' = R q)
    (hrigid : RigidDiagonal (fun x ↦ A x 0 0) (fun x ↦ A x 1 1)) : IsTetrahedronMap R := by
  refine tetrahedron_of_triangular_diagonal_preserving A htri ha hd R h (fun q ↦ ?_)
  obtain ⟨e1, e2, e3⟩ := diagonal_equations_of_triangular A htri q (R q) ((h q (R q)).mpr rfl)
  exact hrigid q.1 q.2.1 q.2.2 (R q).1 (R q).2.1 (R q).2.2 e1 e2 e3

/-- Small families: on a finite carrier where the integers `1, …, |X|` are nonzero in the
field, a family with nonzero diagonal entries, the original local iff and rigid diagonal pairs
is a tetrahedron map. No triangular shape is assumed; it is derived. -/
theorem tetrahedron_of_small_rigid [Finite X] (A : X → Matrix (Fin 2) (Fin 2) K)
    (hchar : ∀ n : ℕ, 0 < n → n ≤ Nat.card X → (n : K) ≠ 0)
    (ha : ∀ x, A x 0 0 ≠ 0) (hd : ∀ x, A x 1 1 ≠ 0) (R : Triple X → Triple X)
    (h : ∀ q q', LocalEquation A q q' ↔ q' = R q)
    (hrigid : RigidDiagonal (fun x ↦ A x 0 0) (fun x ↦ A x 1 1)) : IsTetrahedronMap R :=
  tetrahedron_of_triangular_rigid A
    (common_orientation_of_small A hchar (Or.inl ha)
      (fun q ↦ ⟨R q, (h q (R q)).mpr rfl⟩)).symm ha hd R h hrigid

/-- Finite families in characteristic zero with nonzero diagonal entries, the original local
iff and rigid diagonal pairs are tetrahedron maps. -/
theorem tetrahedron_of_charZero_rigid [CharZero K] [Finite X]
    (A : X → Matrix (Fin 2) (Fin 2) K) (ha : ∀ x, A x 0 0 ≠ 0) (hd : ∀ x, A x 1 1 ≠ 0)
    (R : Triple X → Triple X) (h : ∀ q q', LocalEquation A q q' ↔ q' = R q)
    (hrigid : RigidDiagonal (fun x ↦ A x 0 0) (fun x ↦ A x 1 1)) : IsTetrahedronMap R :=
  tetrahedron_of_small_rigid A (fun _ h0 _ ↦ Nat.cast_ne_zero.mpr h0.ne') ha hd R h hrigid

end IntegrableSystems.Simplex.TGL2Finite
