module

public import IntegrableSystems.Simplex.RefactorizationPrinciple
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Tactic

/-!
# Normalized six-block factorization, including a singular middle block

Blocks have row-major coordinates (a,b,c,d), on planes (12,13,23,14,24,34).
The proof uses signed minors and row peeling. It never assumes the middle
determinant δ14 is nonzero and never divides by an arbitrary first entry.
-/

@[expose] public section

namespace IntegrableSystems.Simplex.TrackT.NormalizedSixBlockFactorization

/-- Row-major two-by-two block coordinates. -/
abbrev Block (K : Type*) := Fin 4 → K

variable {K : Type*} [Field K]

/-- The actual two-by-two determinant. -/
def det (x : Block K) : K := x 0 * x 3 - x 1 * x 2

/-- Embed the block on a specified ordered pair of distinct coordinate lines. -/
def planeFactor (p q : Fin 4) (x : Block K) : Matrix (Fin 4) (Fin 4) K :=
  fun i j ↦ if i = p then
      if j = p then x 0 else if j = q then x 1 else 0
    else if i = q then
      if j = p then x 2 else if j = q then x 3 else 0
    else if i = j then 1 else 0

/-- Six factors in the canonical order used by RefactorizationPrinciple. -/
def factor : Fin 6 → Block K → Matrix (Fin 4) (Fin 4) K :=
  ![planeFactor 0 1, planeFactor 0 2, planeFactor 1 2,
    planeFactor 0 3, planeFactor 1 3, planeFactor 2 3]

/-- The three middle first entries fixed by both four-step core paths. -/
def Normalized (x : RefactorizationPrinciple.State (Block K)) : Prop :=
  x 1 0 = 1 ∧ x 3 0 = 1 ∧ x 4 0 = 1

/-- Exactly the determinant and lower-right pivots used by the recovery argument.
The determinant of slot 3 (edge14) is deliberately unrestricted. -/
def Regular (x : RefactorizationPrinciple.State (Block K)) : Prop :=
  det (x 0) ≠ 0 ∧ det (x 1) ≠ 0 ∧ det (x 2) ≠ 0 ∧
  det (x 4) ≠ 0 ∧ det (x 5) ≠ 0 ∧
  x 1 3 ≠ 0 ∧ x 3 3 ≠ 0 ∧ x 4 3 ≠ 0

/-- The normalized endpoint chart with a fixed six-determinant profile. -/
def FactorChart (δ : Fin 6 → K) (x : RefactorizationPrinciple.State (Block K)) : Prop :=
  Normalized x ∧ Regular x ∧ ∀ i, det (x i) = δ i

/-- The block on coordinates 1,2 in the three-dimensional recursive problem. -/
def tri12 (x : Block K) : Matrix (Fin 3) (Fin 3) K :=
  !![x 0, x 1, 0; x 2, x 3, 0; 0, 0, 1]

/-- The block on coordinates 1,3 in the three-dimensional recursive problem. -/
def tri13 (x : Block K) : Matrix (Fin 3) (Fin 3) K :=
  !![x 0, 0, x 1; 0, 1, 0; x 2, 0, x 3]

/-- The block on coordinates 2,3 in the three-dimensional recursive problem. -/
def tri23 (x : Block K) : Matrix (Fin 3) (Fin 3) K :=
  !![1, 0, 0; 0, x 0, x 1; 0, x 2, x 3]

/-- The reversed three-block word. -/
def smallReverse (x y z : Block K) : Matrix (Fin 3) (Fin 3) K :=
  tri23 z * (tri13 y * tri12 x)

/-- Signed two-by-two minors along the last column, i.e. the last row of the adjugate. -/
def cofactor3 (M : Matrix (Fin 3) (Fin 3) K) : Fin 3 → K :=
  ![M 1 0 * M 2 1 - M 1 1 * M 2 0,
    -(M 0 0 * M 2 1 - M 0 1 * M 2 0),
    M 0 0 * M 1 1 - M 0 1 * M 1 0]

/-- The last column of the recursive word exposes the upper-right and lower-right products. -/
theorem small_last_column (x y z : Block K) :
    smallReverse x y z 0 2 = y 1 ∧
    smallReverse x y z 1 2 = z 1 * y 3 ∧
    smallReverse x y z 2 2 = z 3 * y 3 := by
  simp [smallReverse, tri12, tri13, tri23, Matrix.mul_apply, Fin.sum_univ_succ]

/-- The determinant labels multiply exactly, before any inverse or division is used. -/
theorem small_det (x y z : Block K) :
    Matrix.det (smallReverse x y z) = det x * det y * det z := by
  simp only [smallReverse, Matrix.det_mul]
  simp [tri12, tri13, tri23, Matrix.det_fin_three, det]
  ring

/-- The recursive cofactor identities remain polynomial even when the normalized middle block is singular. -/
theorem small_cofactors (x y z : Block K) (hy : y 0 = 1) :
    cofactor3 (smallReverse x y z) =
      ![-y 2 * det z * det x, -z 2 * det x, z 0 * det x] := by
  funext i
  fin_cases i
  all_goals simp [cofactor3, smallReverse, tri12, tri13, tri23, Matrix.mul_apply,
    Fin.sum_univ_succ, det, hy]
  all_goals ring

/-- Row peeling recovers the first factor without inverting the middle factor. -/
theorem small_peeling (x y z : Block K) (hy : y 0 = 1) (j : Fin 2) :
    smallReverse x y z 0 j.castSucc = tri12 x 0 j.castSucc ∧
    z 3 * smallReverse x y z 1 j.castSucc -
      z 1 * smallReverse x y z 2 j.castSucc = det z * tri12 x 1 j.castSucc := by
  fin_cases j
  all_goals simp [smallReverse, tri12, tri13, tri23, Matrix.mul_apply,
    Fin.sum_univ_succ, det, hy]
  all_goals ring


/-- Embed a three-by-three block while fixing the fourth coordinate. -/
def lift3 (B : Matrix (Fin 3) (Fin 3) K) : Matrix (Fin 4) (Fin 4) K :=
  !![B 0 0, B 0 1, B 0 2, 0;
     B 1 0, B 1 1, B 1 2, 0;
     B 2 0, B 2 1, B 2 2, 0;
     0, 0, 0, 1]

/-- The explicit tail with the first entries of edges14 and24 normalized to one. -/
def tailMatrix (x y z : Block K) : Matrix (Fin 4) (Fin 4) K :=
  !![1, 0, 0, x 1;
     y 1 * x 2, 1, 0, y 1 * x 3;
     z 1 * y 3 * x 2, z 1 * y 2, z 0, z 1 * y 3 * x 3;
     z 3 * y 3 * x 2, z 3 * y 2, z 2, z 3 * y 3 * x 3]

/-- The first three reversed four-dimensional factors are the embedded recursive word. -/
theorem first_triangle_lift (x y z : Block K) :
    factor 2 z * (factor 1 y * factor 0 x) = lift3 (smallReverse x y z) := by
  ext i j
  fin_cases i <;> fin_cases j
  all_goals simp [factor, planeFactor, lift3, smallReverse, tri12, tri13, tri23,
    Matrix.mul_apply, Fin.sum_univ_succ]

/-- Normalization gives the actual last-three-factor matrix, including singular edge14. -/
theorem tail_factors (x y z : Block K) (hx : x 0 = 1) (hy : y 0 = 1) :
    factor 5 z * (factor 4 y * factor 3 x) = tailMatrix x y z := by
  ext i j
  fin_cases i <;> fin_cases j
  all_goals simp [factor, planeFactor, tailMatrix, Matrix.mul_apply, Fin.sum_univ_succ, hx, hy]
  all_goals ring

/-- Group the actual reverse word without changing any factor order. -/
theorem reverse_split (x : RefactorizationPrinciple.State (Block K)) (hx : Normalized x) :
    RefactorizationPrinciple.reverseProduct factor x =
      tailMatrix (x 3) (x 4) (x 5) * lift3 (smallReverse (x 0) (x 1) (x 2)) := by
  calc
    RefactorizationPrinciple.reverseProduct factor x =
        (factor 5 (x 5) * (factor 4 (x 4) * factor 3 (x 3))) *
          (factor 2 (x 2) * (factor 1 (x 1) * factor 0 (x 0))) := by
      simp [RefactorizationPrinciple.reverseProduct, RefactorizationPrinciple.word, mul_assoc]
    _ = _ := by rw [tail_factors _ _ _ hx.2.1 hx.2.2, first_triangle_lift]

/-- The row list deleting a specified row from a four-by-four matrix. -/
def omitRow : Fin 4 → Fin 3 → Fin 4 :=
  ![![1, 2, 3], ![0, 2, 3], ![0, 1, 3], ![0, 1, 2]]

/-- The three-by-three minor in the first three columns after deleting one row. -/
def minor4 (M : Matrix (Fin 4) (Fin 4) K) (i : Fin 4) : Matrix (Fin 3) (Fin 3) K :=
  M.submatrix (omitRow i) Fin.castSucc

/-- Signed minors along the last column, i.e. the last row of the adjugate; no inverse is taken. -/
def cofactor4 (M : Matrix (Fin 4) (Fin 4) K) : Fin 4 → K :=
  ![-Matrix.det (minor4 M 0), Matrix.det (minor4 M 1),
    -Matrix.det (minor4 M 2), Matrix.det (minor4 M 3)]

/-- Restricting the first three columns of a block-embedded product commutes with multiplication. -/
theorem minor4_mul_lift3 (A : Matrix (Fin 4) (Fin 4) K)
    (B : Matrix (Fin 3) (Fin 3) K) (i : Fin 4) :
    minor4 (A * lift3 B) i = minor4 A i * B := by
  ext r s
  fin_cases s
  all_goals simp [minor4, lift3, Matrix.mul_apply, Fin.sum_univ_succ]

/-- Every signed minor of the product acquires the determinant of the first-three-line block. -/
theorem cofactor4_mul_lift3 (A : Matrix (Fin 4) (Fin 4) K)
    (B : Matrix (Fin 3) (Fin 3) K) (i : Fin 4) :
    cofactor4 (A * lift3 B) i = cofactor4 A i * Matrix.det B := by
  fin_cases i <;> simp [cofactor4, minor4_mul_lift3, Matrix.det_mul]

/-- The tail minors require no assumption on the determinant of edge14. -/
theorem tail_cofactors (x y z : Block K) (hy : y 0 = 1) :
    cofactor4 (tailMatrix x y z) =
      ![-x 2 * det y * det z, -y 2 * det z, -z 2, z 0] := by
  funext i
  fin_cases i
  all_goals simp [cofactor4]
  all_goals rw [Matrix.det_fin_three]
  all_goals simp [minor4, omitRow, tailMatrix, det, hy]
  all_goals ring

/-- The last column is unaffected by the first-three-line factor. -/
theorem tail_last_column (x y z : Block K) (B : Matrix (Fin 3) (Fin 3) K) :
    (tailMatrix x y z * lift3 B) 0 3 = x 1 ∧
    (tailMatrix x y z * lift3 B) 1 3 = y 1 * x 3 ∧
    (tailMatrix x y z * lift3 B) 2 3 = z 1 * y 3 * x 3 ∧
    (tailMatrix x y z * lift3 B) 3 3 = z 3 * y 3 * x 3 := by
  simp [tailMatrix, lift3, Matrix.mul_apply, Fin.sum_univ_succ]

/-- Row peeling recovers the leading three-by-three block without inverting the tail. -/
theorem tail_peeling (x y z : Block K) (B : Matrix (Fin 3) (Fin 3) K) (j : Fin 3) :
    (tailMatrix x y z * lift3 B) 0 j.castSucc = B 0 j ∧
    (tailMatrix x y z * lift3 B) 1 j.castSucc -
      y 1 * x 2 * (tailMatrix x y z * lift3 B) 0 j.castSucc = B 1 j ∧
    z 3 * (tailMatrix x y z * lift3 B) 2 j.castSucc -
      z 1 * (tailMatrix x y z * lift3 B) 3 j.castSucc = det z * B 2 j := by
  fin_cases j
  all_goals simp [tailMatrix, lift3, Matrix.mul_apply, Fin.sum_univ_succ, det]
  all_goals ring


/-- The normalized recursive factorization is unique on its actual scalar pivots.
No nonzero determinant hypothesis is imposed on the middle block. -/
theorem small_unique (x y z x' y' z' : Block K)
    (hy : y 0 = 1) (hy' : y' 0 = 1)
    (hxdet : det x ≠ 0) (hzdet : det z ≠ 0) (hyd : y 3 ≠ 0)
    (hdx : det x' = det x) (hdy : det y' = det y) (hdz : det z' = det z)
    (hp : smallReverse x y z = smallReverse x' y' z') :
    x = x' ∧ y = y' ∧ z = z' := by
  have hc := congrArg cofactor3 hp
  rw [small_cofactors x y z hy, small_cofactors x' y' z' hy'] at hc
  have hc0 := congrFun hc 0
  have hc1 := congrFun hc 1
  have hc2 := congrFun hc 2
  dsimp at hc0 hc1 hc2
  simp only [hdx, hdz] at hc0 hc1 hc2
  have hy2 : y 2 = y' 2 :=
    neg_injective (mul_right_cancel₀ hzdet (mul_right_cancel₀ hxdet hc0))
  have hz2 : z 2 = z' 2 := neg_injective (mul_right_cancel₀ hxdet hc1)
  have hz0 : z 0 = z' 0 := mul_right_cancel₀ hxdet hc2
  have hy1 := congrArg (fun M : Matrix (Fin 3) (Fin 3) K ↦ M 0 2) hp
  rw [(small_last_column x y z).1, (small_last_column x' y' z').1] at hy1
  have hdye : y' 3 - y' 1 * y' 2 = y 3 - y 1 * y 2 := by
    simpa only [det, hy, hy', one_mul] using hdy
  rw [← hy1, ← hy2] at hdye
  have hy3 : y 3 = y' 3 := by
    have hh := congrArg (fun t : K ↦ t + y 1 * y 2) hdye
    simpa only [sub_add_cancel] using hh.symm
  have hz1 := congrArg (fun M : Matrix (Fin 3) (Fin 3) K ↦ M 1 2) hp
  rw [(small_last_column x y z).2.1, (small_last_column x' y' z').2.1, ← hy3] at hz1
  have hz1' : z 1 = z' 1 := mul_right_cancel₀ hyd hz1
  have hz3 := congrArg (fun M : Matrix (Fin 3) (Fin 3) K ↦ M 2 2) hp
  rw [(small_last_column x y z).2.2, (small_last_column x' y' z').2.2, ← hy3] at hz3
  have hz3' : z 3 = z' 3 := mul_right_cancel₀ hyd hz3
  have hey : y = y' := by
    funext i
    fin_cases i
    · exact hy.trans hy'.symm
    · exact hy1
    · exact hy2
    · exact hy3
  have hez : z = z' := by
    funext i
    fin_cases i
    · exact hz0
    · exact hz1'
    · exact hz2
    · exact hz3'
  subst y'
  subst z'
  have hfirst (j : Fin 2) : tri12 x 0 j.castSucc = tri12 x' 0 j.castSucc := by
    rw [← (small_peeling x y z hy j).1, ← (small_peeling x' y z hy j).1, hp]
  have hsecond (j : Fin 2) : tri12 x 1 j.castSucc = tri12 x' 1 j.castSucc := by
    apply mul_left_cancel₀ hzdet
    rw [← (small_peeling x y z hy j).2, ← (small_peeling x' y z hy j).2, hp]
  have hex : x = x' := by
    funext i
    fin_cases i
    · exact hfirst 0
    · exact hfirst 1
    · exact hsecond 0
    · exact hsecond 1
  exact ⟨hex, rfl, rfl⟩

/-- The four actual cofactors of the reversed six-factor product, with no singular-middle assumption. -/
theorem reverse_cofactors (x : RefactorizationPrinciple.State (Block K)) (hx : Normalized x) :
    cofactor4 (RefactorizationPrinciple.reverseProduct factor x) =
      ![-x 3 2 * det (x 4) * det (x 5) * (det (x 0) * det (x 1) * det (x 2)),
        -x 4 2 * det (x 5) * (det (x 0) * det (x 1) * det (x 2)),
        -x 5 2 * (det (x 0) * det (x 1) * det (x 2)),
        x 5 0 * (det (x 0) * det (x 1) * det (x 2))] := by
  funext i
  rw [reverse_split x hx, cofactor4_mul_lift3, small_det,
    tail_cofactors _ _ _ hx.2.2]
  fin_cases i <;> rfl

/-- The four last-column entries of the actual normalized reversed word. -/
theorem reverse_last_column (x : RefactorizationPrinciple.State (Block K)) (hx : Normalized x) :
    RefactorizationPrinciple.reverseProduct factor x 0 3 = x 3 1 ∧
    RefactorizationPrinciple.reverseProduct factor x 1 3 = x 4 1 * x 3 3 ∧
    RefactorizationPrinciple.reverseProduct factor x 2 3 = x 5 1 * x 4 3 * x 3 3 ∧
    RefactorizationPrinciple.reverseProduct factor x 3 3 = x 5 3 * x 4 3 * x 3 3 := by
  rw [reverse_split x hx]
  exact tail_last_column _ _ _ _


/-- The actual reversed six-factor product uniquely determines normalized blocks with fixed
determinants. Only the first factorization needs the recovery pivots, and δ14 may vanish. -/
theorem reverse_parameters_eq (x y : RefactorizationPrinciple.State (Block K))
    (hx : Normalized x) (hy : Normalized y) (hr : Regular x)
    (hdet : ∀ i, det (y i) = det (x i))
    (hp : RefactorizationPrinciple.reverseProduct factor x =
      RefactorizationPrinciple.reverseProduct factor y) : x = y := by
  obtain ⟨hd0, hd1, hd2, hd4, hd5, hv1, hv3, hv4⟩ := hr
  have hΔ : det (x 0) * det (x 1) * det (x 2) ≠ 0 :=
    mul_ne_zero (mul_ne_zero hd0 hd1) hd2
  have hc := congrArg cofactor4 hp
  rw [reverse_cofactors x hx, reverse_cofactors y hy] at hc
  have hc0 := congrFun hc 0
  have hc1 := congrFun hc 1
  have hc2 := congrFun hc 2
  have hc3 := congrFun hc 3
  dsimp at hc0 hc1 hc2 hc3
  simp only [hdet] at hc0 hc1 hc2 hc3
  have h32 : x 3 2 = y 3 2 :=
    neg_injective (mul_right_cancel₀ hd4 (mul_right_cancel₀ hd5 (mul_right_cancel₀ hΔ hc0)))
  have h42 : x 4 2 = y 4 2 :=
    neg_injective (mul_right_cancel₀ hd5 (mul_right_cancel₀ hΔ hc1))
  have h52 : x 5 2 = y 5 2 := neg_injective (mul_right_cancel₀ hΔ hc2)
  have h50 : x 5 0 = y 5 0 := mul_right_cancel₀ hΔ hc3
  have h31 := congrArg (fun M : Matrix (Fin 4) (Fin 4) K ↦ M 0 3) hp
  rw [(reverse_last_column x hx).1, (reverse_last_column y hy).1] at h31
  have h33 : x 3 3 = y 3 3 := by
    have he : y 3 3 - y 3 1 * y 3 2 = x 3 3 - x 3 1 * x 3 2 := by
      simpa only [det, hx.2.1, hy.2.1, one_mul] using hdet 3
    rw [← h31, ← h32] at he
    have hh := congrArg (fun t : K ↦ t + x 3 1 * x 3 2) he
    simpa only [sub_add_cancel] using hh.symm
  have h41 := congrArg (fun M : Matrix (Fin 4) (Fin 4) K ↦ M 1 3) hp
  rw [(reverse_last_column x hx).2.1, (reverse_last_column y hy).2.1, ← h33] at h41
  have h41' : x 4 1 = y 4 1 := mul_right_cancel₀ hv3 h41
  have h43 : x 4 3 = y 4 3 := by
    have he : y 4 3 - y 4 1 * y 4 2 = x 4 3 - x 4 1 * x 4 2 := by
      simpa only [det, hx.2.2, hy.2.2, one_mul] using hdet 4
    rw [← h41', ← h42] at he
    have hh := congrArg (fun t : K ↦ t + x 4 1 * x 4 2) he
    simpa only [sub_add_cancel] using hh.symm
  have h51 := congrArg (fun M : Matrix (Fin 4) (Fin 4) K ↦ M 2 3) hp
  rw [(reverse_last_column x hx).2.2.1, (reverse_last_column y hy).2.2.1,
    ← h33, ← h43] at h51
  have h51' : x 5 1 = y 5 1 := mul_right_cancel₀ hv4 (mul_right_cancel₀ hv3 h51)
  have h53 := congrArg (fun M : Matrix (Fin 4) (Fin 4) K ↦ M 3 3) hp
  rw [(reverse_last_column x hx).2.2.2, (reverse_last_column y hy).2.2.2,
    ← h33, ← h43] at h53
  have h53' : x 5 3 = y 5 3 := mul_right_cancel₀ hv4 (mul_right_cancel₀ hv3 h53)
  have he3 : x 3 = y 3 := by
    funext i
    fin_cases i
    · exact hx.2.1.trans hy.2.1.symm
    · exact h31
    · exact h32
    · exact h33
  have he4 : x 4 = y 4 := by
    funext i
    fin_cases i
    · exact hx.2.2.trans hy.2.2.symm
    · exact h41'
    · exact h42
    · exact h43
  have he5 : x 5 = y 5 := by
    funext i
    fin_cases i
    · exact h50
    · exact h51'
    · exact h52
    · exact h53'
  rw [reverse_split x hx, reverse_split y hy, ← he3, ← he4, ← he5] at hp
  have hs : smallReverse (x 0) (x 1) (x 2) = smallReverse (y 0) (y 1) (y 2) := by
    ext i j
    fin_cases i
    · change smallReverse (x 0) (x 1) (x 2) 0 j = smallReverse (y 0) (y 1) (y 2) 0 j
      rw [← (tail_peeling (x 3) (x 4) (x 5) (smallReverse (x 0) (x 1) (x 2)) j).1,
        ← (tail_peeling (x 3) (x 4) (x 5) (smallReverse (y 0) (y 1) (y 2)) j).1, hp]
    · change smallReverse (x 0) (x 1) (x 2) 1 j = smallReverse (y 0) (y 1) (y 2) 1 j
      rw [← (tail_peeling (x 3) (x 4) (x 5) (smallReverse (x 0) (x 1) (x 2)) j).2.1,
        ← (tail_peeling (x 3) (x 4) (x 5) (smallReverse (y 0) (y 1) (y 2)) j).2.1, hp]
    · change smallReverse (x 0) (x 1) (x 2) 2 j = smallReverse (y 0) (y 1) (y 2) 2 j
      apply mul_left_cancel₀ hd5
      rw [← (tail_peeling (x 3) (x 4) (x 5) (smallReverse (x 0) (x 1) (x 2)) j).2.2,
        ← (tail_peeling (x 3) (x 4) (x 5) (smallReverse (y 0) (y 1) (y 2)) j).2.2, hp]
  obtain ⟨he0, he1, he2⟩ :=
    small_unique (x 0) (x 1) (x 2) (y 0) (y 1) (y 2)
      hx.1 hy.1 hd0 hd2 hv1 (hdet 0) (hdet 1) (hdet 2) hs
  funext i
  fin_cases i <;> assumption


/-- Transpose the row-major block while preserving its two diagonal coordinates. -/
def transposeBlock (x : Block K) : Block K := ![x 0, x 2, x 1, x 3]

/-- Transpose all six blocks without changing their plane labels. -/
def transposeState (x : RefactorizationPrinciple.State (Block K)) :
    RefactorizationPrinciple.State (Block K) := fun i ↦ transposeBlock (x i)

/-- Block transposition preserves every determinant label. -/
theorem det_transposeBlock (x : Block K) : det (transposeBlock x) = det x := by
  simp [det, transposeBlock, mul_comm]

omit [Field K] in
/-- The state transposition is an involution. -/
theorem transposeState_involutive (x : RefactorizationPrinciple.State (Block K)) :
    transposeState (transposeState x) = x := by
  funext i j
  fin_cases j <;> rfl

/-- Transposition preserves precisely the normalization used by the actual endpoints. -/
theorem normalized_transposeState (x : RefactorizationPrinciple.State (Block K)) :
    Normalized (transposeState x) ↔ Normalized x := Iff.rfl

/-- Transposition preserves the full recovery chart, including its singular-middle allowance. -/
theorem regular_transposeState (x : RefactorizationPrinciple.State (Block K)) :
    Regular (transposeState x) ↔ Regular x := by
  simp only [Regular, transposeState, det_transposeBlock]
  rfl

/-- The plane factor commutes with the specified block transposition. -/
theorem factor_transpose (i : Fin 6) (x : Block K) :
    factor i (transposeBlock x) = (factor i x).transpose := by
  ext r s
  fin_cases i <;> fin_cases r <;> fin_cases s
  all_goals simp [factor, planeFactor, transposeBlock, Matrix.transpose_apply]

/-- Transposition converts the actual canonical word to the proved reversed word. -/
theorem canonical_transpose (x : RefactorizationPrinciple.State (Block K)) :
    (RefactorizationPrinciple.canonicalProduct factor x).transpose =
      RefactorizationPrinciple.reverseProduct factor (transposeState x) := by
  simp [RefactorizationPrinciple.canonicalProduct, RefactorizationPrinciple.reverseProduct,
    RefactorizationPrinciple.word, transposeState, Matrix.transpose_mul, factor_transpose, mul_assoc]

/-- Uniqueness in the source's actual forward product orientation, with all original boundary cases retained. -/
theorem canonical_parameters_eq (x y : RefactorizationPrinciple.State (Block K))
    (hx : Normalized x) (hy : Normalized y) (hr : Regular x)
    (hdet : ∀ i, det (y i) = det (x i))
    (hp : RefactorizationPrinciple.canonicalProduct factor x =
      RefactorizationPrinciple.canonicalProduct factor y) : x = y := by
  have ht := congrArg Matrix.transpose hp
  rw [canonical_transpose x, canonical_transpose y] at ht
  have he := reverse_parameters_eq (transposeState x) (transposeState y)
    ((normalized_transposeState x).2 hx) ((normalized_transposeState y).2 hy)
    ((regular_transposeState x).2 hr)
    (fun i ↦ by simpa only [transposeState, det_transposeBlock] using hdet i) ht
  have hh := congrArg transposeState he
  simpa only [transposeState_involutive] using hh

/-- The exact injectivity premise consumed by the existing tetrahedron refactorization principle. -/
theorem canonical_injOn (δ : Fin 6 → K) :
    Set.InjOn (RefactorizationPrinciple.canonicalProduct (factor (K := K)))
      {x | FactorChart δ x} := by
  intro x hx y hy hp
  exact canonical_parameters_eq x y hx.1 hy.1 hx.2.1
    (fun i ↦ (hy.2.2 i).trans (hx.2.2 i).symm) hp

end IntegrableSystems.Simplex.TrackT.NormalizedSixBlockFactorization
