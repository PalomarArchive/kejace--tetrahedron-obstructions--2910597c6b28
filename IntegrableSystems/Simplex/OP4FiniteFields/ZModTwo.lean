module

public import IntegrableSystems.Simplex.TGL2Finite.FiniteField
public import IntegrableSystems.Simplex.TGL2Finite.TwoGroup

/-!
# T-GL2-FIN holds over the field with two elements

This file proves `FiniteInclusionClaim (ZMod 2)`: every subset `S ⊆ GL₂(ZMod 2)` whose inclusion
family satisfies the original all-input/all-output local Lax iff yields a tetrahedron map.

The six invertible matrices over `ZMod 2` are `I`, `U`, `L`, `J`, `C1`, `C2`.
1. `rev(U, L, U)` has no forward factorization in `GL₂(ZMod 2)`, so `U` and `L` cannot both lie
   in `S`.
2. Any solution of `rev(C1, C1, C1)` uses `U` or `L`, while `rev(U, C1, U)` forces `L ∈ S` and
   `rev(L, C1, L)` forces `U ∈ S`; hence `C1 ∉ S`, and symmetrically `C2 ∉ S`.
3. If `J ∈ S`, then uniqueness on `(J, J, J)`, `(J, U, J)`, and `(J, L, J)` rules out `I, U, L`,
   leaving `S = {J}`, which is a subsingleton and trivially a tetrahedron map.
4. Otherwise `S ⊆ {I, U}` or `S ⊆ {I, L}`, which is triangular and settled by
   `triangular_inclusion_zmod_two`.
-/

@[expose] public section

namespace IntegrableSystems.Simplex.OP4FiniteFields

open GroupTetrahedronMaps RefactorizationPrinciple
open TrackT TrackT.LaxEmbeddingBridge TGL2Finite

/-- Every map on triples of a subsingleton carrier is a tetrahedron map. -/
theorem isTetrahedronMap_of_subsingleton {X : Type*} [Subsingleton X]
    (R : Triple X → Triple X) : IsTetrahedronMap R := fun s ↦ by
  funext i
  exact Subsingleton.elim _ _

namespace ZModTwo

private abbrev M2 := Matrix (Fin 2) (Fin 2) (ZMod 2)

private def matI : M2 := !![1, 0; 0, 1]
private def matU : M2 := !![1, 1; 0, 1]
private def matL : M2 := !![1, 0; 1, 1]
private def matJ : M2 := !![0, 1; 1, 0]
private def matC1 : M2 := !![0, 1; 1, 1]
private def matC2 : M2 := !![1, 1; 1, 0]

private def gl2 : Fin 6 → M2
  | 0 => matI
  | 1 => matU
  | 2 => matL
  | 3 => matJ
  | 4 => matC1
  | 5 => matC2

private theorem exists_gl2_eq (M : M2) (hdet : M.det ≠ 0) : ∃ i : Fin 6, M = gl2 i := by
  have h : ∀ A : M2, A.det ≠ 0 → ∃ i : Fin 6, A = gl2 i := by decide
  exact h M hdet

private abbrev fwd (A B C : M2) : Matrix (Fin 3) (Fin 3) (ZMod 2) :=
  emb12 A * emb13 B * emb23 C

private abbrev rev (A B C : M2) : Matrix (Fin 3) (Fin 3) (ZMod 2) :=
  emb23 C * emb13 B * emb12 A

private theorem not_fwd_eq_rev_ULU (i j k : Fin 6) :
    fwd (gl2 i) (gl2 j) (gl2 k) ≠ rev matU matL matU := by
  have h : ∀ a b c : Fin 6, fwd (gl2 a) (gl2 b) (gl2 c) ≠ rev matU matL matU := by decide
  exact h i j k

private theorem fwd_eq_rev_C1C1C1 (i j k : Fin 6)
    (heq : fwd (gl2 i) (gl2 j) (gl2 k) = rev matC1 matC1 matC1) :
    k = 1 ∨ i = 2 := by
  have h : ∀ a b c : Fin 6, fwd (gl2 a) (gl2 b) (gl2 c) = rev matC1 matC1 matC1 →
      c = 1 ∨ a = 2 := by decide
  exact h i j k heq

private theorem fwd_eq_rev_UC1U (i j k : Fin 6)
    (heq : fwd (gl2 i) (gl2 j) (gl2 k) = rev matU matC1 matU) : j = 2 := by
  have h : ∀ a b c : Fin 6, fwd (gl2 a) (gl2 b) (gl2 c) = rev matU matC1 matU → b = 2 := by
    decide
  exact h i j k heq

private theorem fwd_eq_rev_LC1L (i j k : Fin 6)
    (heq : fwd (gl2 i) (gl2 j) (gl2 k) = rev matL matC1 matL) : j = 1 := by
  have h : ∀ a b c : Fin 6, fwd (gl2 a) (gl2 b) (gl2 c) = rev matL matC1 matL → b = 1 := by
    decide
  exact h i j k heq

private theorem fwd_eq_rev_C2C2C2 (i j k : Fin 6)
    (heq : fwd (gl2 i) (gl2 j) (gl2 k) = rev matC2 matC2 matC2) :
    k = 2 ∨ i = 1 := by
  have h : ∀ a b c : Fin 6, fwd (gl2 a) (gl2 b) (gl2 c) = rev matC2 matC2 matC2 →
      c = 2 ∨ a = 1 := by decide
  exact h i j k heq

private theorem fwd_eq_rev_UC2U (i j k : Fin 6)
    (heq : fwd (gl2 i) (gl2 j) (gl2 k) = rev matU matC2 matU) : j = 2 := by
  have h : ∀ a b c : Fin 6, fwd (gl2 a) (gl2 b) (gl2 c) = rev matU matC2 matU → b = 2 := by
    decide
  exact h i j k heq

private theorem fwd_eq_rev_LC2L (i j k : Fin 6)
    (heq : fwd (gl2 i) (gl2 j) (gl2 k) = rev matL matC2 matL) : j = 1 := by
  have h : ∀ a b c : Fin 6, fwd (gl2 a) (gl2 b) (gl2 c) = rev matL matC2 matL → b = 1 := by
    decide
  exact h i j k heq

private theorem eq_fwd_rev_JJJ_self : fwd matJ matJ matJ = rev matJ matJ matJ := by decide
private theorem eq_fwd_rev_JJJ_IJI : fwd matI matJ matI = rev matJ matJ matJ := by decide
private theorem eq_fwd_rev_JUJ_UJJ : fwd matU matJ matJ = rev matJ matU matJ := by decide
private theorem eq_fwd_rev_JUJ_JJU : fwd matJ matJ matU = rev matJ matU matJ := by decide
private theorem eq_fwd_rev_JLJ_LJJ : fwd matL matJ matJ = rev matJ matL matJ := by decide
private theorem eq_fwd_rev_JLJ_JJL : fwd matJ matJ matL = rev matJ matL matJ := by decide

private theorem matI_ne_matJ : matI ≠ matJ := by decide
private theorem matU_ne_matJ : matU ≠ matJ := by decide
private theorem matL_ne_matJ : matL ≠ matJ := by decide

end ZModTwo

open ZModTwo in
/-- T-GL2-FIN holds over the field with two elements: every subset of `GL₂(ZMod 2)` whose
inclusion family satisfies the original all-input/all-output local Lax iff is a tetrahedron
map. -/
theorem finiteInclusionClaim_zmod_two : FiniteInclusionClaim (ZMod 2) := by
  intro S _ hdet R hloc
  have hex : ∀ x y z : S, ∃ i j k : Fin 6,
      gl2 i ∈ S ∧ gl2 j ∈ S ∧ gl2 k ∈ S ∧
      fwd (gl2 i) (gl2 j) (gl2 k) = rev x.1 y.1 z.1 := fun x y z ↦ by
    rcases hR : R (x, y, z) with ⟨u, v, w⟩
    have heq : fwd u.1 v.1 w.1 = rev x.1 y.1 z.1 := (hloc (x, y, z) (u, v, w)).mpr hR.symm
    obtain ⟨i, hi⟩ := exists_gl2_eq u.1 (hdet u.1 u.2)
    obtain ⟨j, hj⟩ := exists_gl2_eq v.1 (hdet v.1 v.2)
    obtain ⟨k, hk⟩ := exists_gl2_eq w.1 (hdet w.1 w.2)
    exact ⟨i, j, k, hi ▸ u.2, hj ▸ v.2, hk ▸ w.2, by rw [← hi, ← hj, ← hk]; exact heq⟩
  have huniq : ∀ x y z u₁ v₁ w₁ u₂ v₂ w₂ : S,
      fwd u₁.1 v₁.1 w₁.1 = rev x.1 y.1 z.1 →
      fwd u₂.1 v₂.1 w₂.1 = rev x.1 y.1 z.1 →
      u₁.1 = u₂.1 := fun x y z u₁ v₁ w₁ u₂ v₂ w₂ h₁ h₂ ↦ by
    have e1 : (u₁, v₁, w₁) = R (x, y, z) := (hloc (x, y, z) (u₁, v₁, w₁)).mp h₁
    have e2 : (u₂, v₂, w₂) = R (x, y, z) := (hloc (x, y, z) (u₂, v₂, w₂)).mp h₂
    exact congrArg (fun q : Triple S ↦ q.1.1) (e1.trans e2.symm)
  have hUL : ¬ (matU ∈ S ∧ matL ∈ S) := by
    rintro ⟨hU, hL⟩
    obtain ⟨i, j, k, -, -, -, heq⟩ := hex ⟨matU, hU⟩ ⟨matL, hL⟩ ⟨matU, hU⟩
    exact not_fwd_eq_rev_ULU i j k heq
  have hC1 : matC1 ∉ S := by
    intro hC
    obtain ⟨i, j, k, hi, -, hk, heq⟩ := hex ⟨matC1, hC⟩ ⟨matC1, hC⟩ ⟨matC1, hC⟩
    rcases fwd_eq_rev_C1C1C1 i j k heq with rfl | rfl
    · obtain ⟨i', j', k', -, hj', -, heq'⟩ := hex ⟨matU, hk⟩ ⟨matC1, hC⟩ ⟨matU, hk⟩
      rw [fwd_eq_rev_UC1U i' j' k' heq'] at hj'
      exact hUL ⟨hk, hj'⟩
    · obtain ⟨i', j', k', -, hj', -, heq'⟩ := hex ⟨matL, hi⟩ ⟨matC1, hC⟩ ⟨matL, hi⟩
      rw [fwd_eq_rev_LC1L i' j' k' heq'] at hj'
      exact hUL ⟨hj', hi⟩
  have hC2 : matC2 ∉ S := by
    intro hC
    obtain ⟨i, j, k, hi, -, hk, heq⟩ := hex ⟨matC2, hC⟩ ⟨matC2, hC⟩ ⟨matC2, hC⟩
    rcases fwd_eq_rev_C2C2C2 i j k heq with rfl | rfl
    · obtain ⟨i', j', k', -, hj', -, heq'⟩ := hex ⟨matL, hk⟩ ⟨matC2, hC⟩ ⟨matL, hk⟩
      rw [fwd_eq_rev_LC2L i' j' k' heq'] at hj'
      exact hUL ⟨hj', hk⟩
    · obtain ⟨i', j', k', -, hj', -, heq'⟩ := hex ⟨matU, hi⟩ ⟨matC2, hC⟩ ⟨matU, hi⟩
      rw [fwd_eq_rev_UC2U i' j' k' heq'] at hj'
      exact hUL ⟨hi, hj'⟩
  by_cases hJ : matJ ∈ S
  · have hI : matI ∉ S := fun hIm ↦ matI_ne_matJ <|
      huniq ⟨matJ, hJ⟩ ⟨matJ, hJ⟩ ⟨matJ, hJ⟩ ⟨matI, hIm⟩ ⟨matJ, hJ⟩ ⟨matI, hIm⟩
        ⟨matJ, hJ⟩ ⟨matJ, hJ⟩ ⟨matJ, hJ⟩ eq_fwd_rev_JJJ_IJI eq_fwd_rev_JJJ_self
    have hU : matU ∉ S := fun hUm ↦ matU_ne_matJ <|
      huniq ⟨matJ, hJ⟩ ⟨matU, hUm⟩ ⟨matJ, hJ⟩ ⟨matU, hUm⟩ ⟨matJ, hJ⟩ ⟨matJ, hJ⟩
        ⟨matJ, hJ⟩ ⟨matJ, hJ⟩ ⟨matU, hUm⟩ eq_fwd_rev_JUJ_UJJ eq_fwd_rev_JUJ_JJU
    have hL : matL ∉ S := fun hLm ↦ matL_ne_matJ <|
      huniq ⟨matJ, hJ⟩ ⟨matL, hLm⟩ ⟨matJ, hJ⟩ ⟨matL, hLm⟩ ⟨matJ, hJ⟩ ⟨matJ, hJ⟩
        ⟨matJ, hJ⟩ ⟨matJ, hJ⟩ ⟨matL, hLm⟩ eq_fwd_rev_JLJ_LJJ eq_fwd_rev_JLJ_JJL
    have hEqJ : ∀ a : S, a.1 = matJ := fun a ↦ by
      obtain ⟨i, hi⟩ := exists_gl2_eq a.1 (hdet a.1 a.2)
      fin_cases i
      · exact (hI (by simpa [gl2, hi] using a.2)).elim
      · exact (hU (by simpa [gl2, hi] using a.2)).elim
      · exact (hL (by simpa [gl2, hi] using a.2)).elim
      · simpa [gl2] using hi
      · exact (hC1 (by simpa [gl2, hi] using a.2)).elim
      · exact (hC2 (by simpa [gl2, hi] using a.2)).elim
    have : Subsingleton S := ⟨fun a b ↦ Subtype.ext ((hEqJ a).trans (hEqJ b).symm)⟩
    exact isTetrahedronMap_of_subsingleton R
  · refine triangular_inclusion_zmod_two S hdet ?_ R hloc
    by_cases hL : matL ∈ S
    · right
      intro M hM
      obtain ⟨i, hi⟩ := exists_gl2_eq M (hdet M hM)
      fin_cases i
      · rw [hi]; rfl
      · exact (hUL ⟨by simpa [gl2, hi] using hM, hL⟩).elim
      · rw [hi]; rfl
      · exact (hJ (by simpa [gl2, hi] using hM)).elim
      · exact (hC1 (by simpa [gl2, hi] using hM)).elim
      · exact (hC2 (by simpa [gl2, hi] using hM)).elim
    · left
      intro M hM
      obtain ⟨i, hi⟩ := exists_gl2_eq M (hdet M hM)
      fin_cases i
      · rw [hi]; rfl
      · rw [hi]; rfl
      · exact (hL (by simpa [gl2, hi] using hM)).elim
      · exact (hJ (by simpa [gl2, hi] using hM)).elim
      · exact (hC1 (by simpa [gl2, hi] using hM)).elim
      · exact (hC2 (by simpa [gl2, hi] using hM)).elim

end IntegrableSystems.Simplex.OP4FiniteFields
