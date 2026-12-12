module

public import IntegrableSystems.Simplex.TrackT.FixedOffDiagonalLaxLocal
public import IntegrableSystems.Simplex.TrackT.VaryingDiagonalLaxFolklore
public import IntegrableSystems.Simplex.TrackT.CommutingLocalControl

/-!
# The literal Lax implication with both diagonal entries varying

Both off-diagonal constants are arbitrary. The original global local iff gives an identity
map in the diagonal case, carrier collapse for constant matrix labels, or the already
verified one-varying-diagonal implication after an exact local reflection when needed.
-/

@[expose] public section

namespace IntegrableSystems.Simplex.TrackT.FixedOffDiagonalLaxFolklore

open GroupTetrahedronMaps RefactorizationPrinciple FixedOffDiagonalLaxLocal

variable {K X : Type*} [Field K]

/-- For diagonal matrices, the unchanged input itself solves the original local equation.
Original uniqueness therefore forces the map to be the identity. -/
theorem diagonal_map_eq_id (a d : X → K) (R : Triple X → Triple X)
    (h : ∀ q q', LocalEquation 0 0 a d q q' ↔ q' = R q) : R = id := by
  funext q
  apply ((h q q).mp ?_).symm
  rw [local_iff]
  simp [mul_comm]

private theorem subsingleton_of_constant_diagonals (b c : K) (a d : X → K)
    (R : Triple X → Triple X) (ha : ∀ x y, a x = a y) (hd : ∀ x y, d x = d y)
    (h : ∀ q q', LocalEquation b c a d q q' ↔ q' = R q) : Subsingleton X := by
  have hm (x y : X) : matrix b c (a x) (d x) = matrix b c (a y) (d y) := by
    rw [ha x y, hd x y]
  refine ⟨fun x y ↦ ?_⟩
  let q : Triple X := (x, x, x)
  have ho : LaxOutputSeparation.OutputLabel R (R q).1 := ⟨q, Or.inl rfl⟩
  have hx := LaxOutputSeparation.eq_of_output_of_matrix_eq
    (fun t ↦ matrix b c (a t) (d t)) R h _ x ho (hm _ x)
  have hy := LaxOutputSeparation.eq_of_output_of_matrix_eq
    (fun t ↦ matrix b c (a t) (d t)) R h _ y ho (hm _ y)
  exact hx.symm.trans hy

private theorem zero_second_tetrahedron (b c : K) (a : X → K) (R : Triple X → Triple X)
    (h : ∀ q q', LocalEquation b c a (fun _ ↦ 0) q q' ↔ q' = R q) :
    IsTetrahedronMap R := by
  apply VaryingDiagonalLaxFolklore.varyingFirstDiagonal b c 0 a R
  intro q q'
  simpa only [LocalEquation, LaxEmbeddingBridge.LocalEquation, matrix,
    VaryingDiagonalLaxLocal.matrix] using h q q'

private theorem zero_first_tetrahedron (b c : K) (d : X → K) (R : Triple X → Triple X)
    (h : ∀ q q', LocalEquation b c (fun _ ↦ 0) d q q' ↔ q' = R q) :
    IsTetrahedronMap R := by
  have hr : ∀ q q', LocalEquation b c d (fun _ ↦ 0) q q' ↔
      q' = FirstCompanionEntwining.reflect R q := by
    intro q q'
    rw [local_reflection_iff, h]
    constructor <;> intro he
    all_goals
      simpa only [FirstCompanionEntwining.reverseTriple, FirstCompanionEntwining.reflect,
        Function.comp_apply] using congrArg FirstCompanionEntwining.reverseTriple he
  have ht := zero_second_tetrahedron b c d (FirstCompanionEntwining.reflect R) hr
  simpa only [FirstCompanionEntwining.reflect_reflect] using
    FirstCompanionEntwining.reflect_tetrahedron (FirstCompanionEntwining.reflect R) ht

/-- The original literal Lax implication for arbitrary fixed off-diagonal constants and
two arbitrary varying diagonal labels. Every field characteristic and empty carrier is
included, with no extra invertibility, regularity or injective-label hypothesis. -/
theorem fixedOffDiagonal (b c : K) (a d : X → K) (R : Triple X → Triple X)
    (h : ∀ q q' : Triple X,
      emb12 (matrix b c (a q'.1) (d q'.1)) * emb13 (matrix b c (a q'.2.1) (d q'.2.1)) *
          emb23 (matrix b c (a q'.2.2) (d q'.2.2)) =
        emb23 (matrix b c (a q.2.2) (d q.2.2)) * emb13 (matrix b c (a q.2.1) (d q.2.1)) *
          emb12 (matrix b c (a q.1) (d q.1)) ↔ q' = R q) : IsTetrahedronMap R := by
  have hl : ∀ q q', LocalEquation b c a d q q' ↔ q' = R q := h
  have hs : ∀ q : Triple X, ∃ q', LocalEquation b c a d q q' :=
    fun q ↦ ⟨R q, (hl q (R q)).mpr rfl⟩
  rcases structure_of_solvable b c a d hs with ⟨hb, hc⟩ | ⟨ha, hd⟩ | ha | hd
  · subst b
    subst c
    rw [diagonal_map_eq_id a d R hl]
    exact CommutingLocalControl.isTetrahedronMap_id
  · let := subsingleton_of_constant_diagonals b c a d R ha hd hl
    intro s
    exact Subsingleton.elim _ _
  · have he : a = fun _ ↦ 0 := funext ha
    rw [he] at hl
    exact zero_first_tetrahedron b c d R hl
  · have he : d = fun _ ↦ 0 := funext hd
    rw [he] at hl
    exact zero_second_tetrahedron b c a R hl

/-- First diagonal of a two-point rational diagonal-matrix control. -/
def diagonalBoolUpper (x : Bool) : ℚ := if x then 2 else 1

/-- Second diagonal of the control, using a different prime to separate the coordinates. -/
def diagonalBoolLower (x : Bool) : ℚ := if x then 3 else 1

/-- A nontrivial two-point carrier of diagonal matrices has exactly the identity as its
original local output. Thus the commuting branch need not collapse the carrier. -/
theorem diagonal_bool_control (q q' : Triple Bool) :
    LocalEquation 0 0 diagonalBoolUpper diagonalBoolLower q q' ↔ q' = q := by
  rcases q with ⟨x, y, z⟩
  rcases q' with ⟨u, v, w⟩
  cases x <;> cases y <;> cases z <;> cases u <;> cases v <;> cases w <;>
    norm_num [local_iff, diagonalBoolUpper, diagonalBoolLower]

/-- The positive real Hirota realization gives a second, nonidentity control for the full
fixed-off-diagonal family, with exact original local uniqueness and a moved input. -/
theorem positive_hirota_control :
    (∀ q q' : Triple (HirotaPositive.Positive ℝ),
      LocalEquation 1 1 Subtype.val (fun _ ↦ 0) q q' ↔ q' = HirotaPositive.map q) ∧
      IsTetrahedronMap (HirotaPositive.map (K := ℝ)) ∧
      HirotaPositive.map HirotaPositive.control ≠ HirotaPositive.control := by
  simpa only [LocalEquation, matrix, VaryingDiagonalLaxLocal.LocalEquation,
    VaryingDiagonalLaxLocal.matrix] using VaryingDiagonalLaxFolklore.positive_hirota_control

end IntegrableSystems.Simplex.TrackT.FixedOffDiagonalLaxFolklore
