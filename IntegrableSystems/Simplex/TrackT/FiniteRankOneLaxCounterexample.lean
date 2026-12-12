module

public import IntegrableSystems.Simplex.TrackT.LaxFamilyObstruction
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Tactic

/-!
# A finite singular counterexample for the literal field-Lax claim

The carrier is the additive cyclic group of order seven. Two explicit permutations
select a unique local solution for a rank-one matrix family over the field of order 29.
The actual tetrahedron paths are checked on the constant-one exponent state.
-/

@[expose] public section

namespace IntegrableSystems.Simplex.TrackT.FiniteRankOneLaxCounterexample

open GroupTetrahedronMaps RefactorizationPrinciple

/-- The exponent permutation used in the upper-left matrix entry. -/
def perm : ZMod 7 → ZMod 7 := ![0, 2, 5, 1, 6, 4, 3]

/-- Its explicit inverse table. -/
def permInv : ZMod 7 → ZMod 7 := ![0, 3, 1, 6, 5, 2, 4]

/-- The difference of the exponent permutation and the identity. -/
def difference (x : ZMod 7) : ZMod 7 := perm x - x

/-- The inverse of the difference permutation. -/
def differenceInv : ZMod 7 → ZMod 7 := ![0, 1, 4, 2, 6, 3, 5]

/-- The unique local-output formula in exponent coordinates. -/
def map (q : Triple (ZMod 7)) : Triple (ZMod 7) :=
  let w := differenceInv (q.1 + difference q.2.1)
  let u := q.2.1 - w
  (u, permInv (perm q.1 + perm q.2.1 - perm u), w)

/-- The actual left tetrahedron path on the all-one exponent state. -/
theorem left_path_control : leftPath map (fun _ ↦ 1) = ![5, 4, 6, 6, 5, 4] := by decide

/-- The actual right tetrahedron path on the same state. -/
theorem right_path_control : rightPath map (fun _ ↦ 1) = ![1, 2, 3, 4, 6, 4] := by decide

/-- The displayed finite map fails the actual tetrahedron equation. -/
theorem not_isTetrahedronMap : ¬ IsTetrahedronMap map := by
  intro h
  have he := congrFun (h (fun _ ↦ 1)) 0
  rw [left_path_control, right_path_control] at he
  exact (by decide : (5 : ZMod 7) ≠ 1) he

/-- The seven powers of sixteen in the field of order 29, indexed modulo seven. -/
def exponent : ZMod 7 → ZMod 29 := ![1, 16, 24, 7, 25, 23, 20]

/-- Addition of exponents is exactly multiplication of the actual field labels. -/
theorem exponent_add : ∀ x y, exponent (x + y) = exponent x * exponent y := by decide

/-- The seven field labels are pairwise distinct. -/
theorem exponent_injective : Function.Injective exponent := by decide

/-- Every label is nonzero, despite every displayed two-by-two matrix being singular. -/
theorem exponent_ne_zero : ∀ x, exponent x ≠ 0 := by decide

/-- The recorded inverse table is a left inverse of the exponent permutation. -/
theorem permInv_perm : ∀ x, permInv (perm x) = x := by decide

/-- The same inverse table is also a right inverse. -/
theorem perm_permInv : ∀ x, perm (permInv x) = x := by decide

/-- The recorded inverse table is a left inverse of the difference permutation. -/
theorem differenceInv_difference : ∀ x, differenceInv (difference x) = x := by decide

/-- The difference inverse is also a right inverse. -/
theorem difference_differenceInv : ∀ x, difference (differenceInv x) = x := by decide

/-- The actual field-valued two-by-two family in the original Lax predicate. -/
def matrix (x : ZMod 7) : Matrix (Fin 2) (Fin 2) (ZMod 29) :=
  !![exponent (perm x), exponent x; 0, 0]

/-- The original local equation, with no restricted input or output domain. -/
def LocalEquation (q q' : Triple (ZMod 7)) : Prop :=
  emb12 (matrix q'.1) * emb13 (matrix q'.2.1) * emb23 (matrix q'.2.2) =
    emb23 (matrix q.2.2) * emb13 (matrix q.2.1) * emb12 (matrix q.1)

/-- All entries of the actual matrix relation reduce to these three exponent equations. -/
theorem local_iff_exponents (q q' : Triple (ZMod 7)) :
    LocalEquation q q' ↔
      perm q'.1 + perm q'.2.1 = perm q.1 + perm q.2.1 ∧
      q'.1 + perm q'.2.2 = q.1 + perm q.2.1 ∧ q'.1 + q'.2.2 = q.2.1 := by
  simp [LocalEquation, matrix, emb12, emb13, emb23, ← exponent_add,
    exponent_injective.eq_iff, add_comm, and_assoc]
  intro _ _ _
  ext i
  fin_cases i <;> rfl

/-- The two finite permutations give exactly one output of the three exponent equations. -/
theorem exponent_relation_iff (q q' : Triple (ZMod 7)) :
    (perm q'.1 + perm q'.2.1 = perm q.1 + perm q.2.1 ∧
      q'.1 + perm q'.2.2 = q.1 + perm q.2.1 ∧ q'.1 + q'.2.2 = q.2.1) ↔
      q' = map q := by
  constructor
  · rintro ⟨h1, h2, h3⟩
    have hd : difference q'.2.2 = q.1 + difference q.2.1 := by
      dsimp only [difference]
      linear_combination h2 - h3
    have hw : q'.2.2 = differenceInv (q.1 + difference q.2.1) := by
      rw [← hd, differenceInv_difference]
    have hu : q'.1 = q.2.1 - differenceInv (q.1 + difference q.2.1) := by
      rw [hw] at h3
      linear_combination h3
    have hv : q'.2.1 = permInv (perm q.1 + perm q.2.1 - perm q'.1) := by
      rw [← permInv_perm q'.2.1]
      congr 1
      linear_combination h1
    refine Prod.ext hu (Prod.ext ?_ hw)
    simpa only [map, ← hu] using hv
  · rintro rfl
    dsimp only [map]
    refine ⟨?_, ?_, ?_⟩
    · rw [perm_permInv]
      abel
    · have hd := difference_differenceInv (q.1 + difference q.2.1)
      dsimp only [difference] at hd ⊢
      linear_combination hd
    · abel

/-- The literal original global local iff, for every input and every candidate output.
All finite certificates above are kernel reduction, not native evaluation. -/
theorem local_iff_map (q q' : Triple (ZMod 7)) : LocalEquation q q' ↔ q' = map q :=
  (local_iff_exponents q q').trans (exponent_relation_iff q q')

/-- Every matrix in the counterexample is singular. -/
theorem matrix_det (x : ZMod 7) : (matrix x).det = 0 := by
  simp [matrix, Matrix.det_fin_two]

/-- Matrix labels themselves are injective; duplicated matrix labels do not cause the failure. -/
theorem matrix_injective : Function.Injective matrix := by
  intro x y h
  exact exponent_injective (congrArg (fun M ↦ M 0 1) h)

/-- The exact original fixed-field Lax folklore predicate is false. -/
theorem not_folkloreClaimLax : ¬ LocalUniqueness.FolkloreClaimLax (ZMod 29) (ZMod 7) := by
  intro h
  exact not_isTetrahedronMap (h matrix map local_iff_map)

/-- The exact named universal field-valued Lax obligation is false. The counterexample
uses a field, but singular matrices; it does not refute the separate group obligation. -/
theorem not_fieldLaxFolkloreObligation : ¬ LaxFamilyObstruction.FieldLaxFolkloreObligation := by
  intro h
  have : Fact (Nat.Prime 29) := ⟨by decide⟩
  exact not_folkloreClaimLax (h (ZMod 29) (ZMod 7))

end IntegrableSystems.Simplex.TrackT.FiniteRankOneLaxCounterexample
