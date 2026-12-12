module

public import IntegrableSystems.Simplex.TGL2CharZero.Jets

/-!
# Integral finite jets of the two tetrahedron paths

The six input labels are the constants `(0,0,0)`, `(0,0,3)`, `(0,3,0)`, `(0,3,0)`,
`(0,0,3)`, `(3,0,0)`. With the factor three, all eight input and output jets
through degree four, and all eight cofactors, have integer coefficients, so each
certificate is a polynomial identity valid over every field:

    forward (output) - backward (input) = t^6 * cofactor.

It states that the actual three-factor products agree modulo `t^6`. Steps 0 to 3
are the left path on the faces `(0,1,2)`, `(0,3,4)`, `(1,3,5)`, `(2,4,5)`; steps
4 to 7 are the right path on the same faces in the opposite order. The jets were
found with FLINT over `ℚ`; every identity is checked here by `ring`, and no
external calculation is used as a proof oracle.
-/

@[expose] public section

noncomputable section

namespace IntegrableSystems.Simplex.TGL2CharZero

open Matrix PowerSeries
open IntegrableSystems.Simplex.TrackT.FormalSeriesFixedPoint

variable (k : Type*) [Field k]

/-- Input jet of step 0, on the face with slots `(0, 1, 2)`. -/
def jetInput0 : Parameters k :=
  ![0,
    0,
    0,
    0,
    0,
    3,
    0,
    3,
    0]

/-- Output jet of step 0. -/
def jetOutput0 : Parameters k :=
  ![0,
    0,
    9 * X,
    0,
    0,
    3,
    0,
    3,
    0]

/-- Cofactor of `t^6` in the difference of the two products of step 0. -/
def jetCofactor0 : Matrix3 k :=
  !![0,
     0,
     0;
     0,
     0,
     0;
     0,
     0,
     0]

theorem jetProducts0 : forward (jetOutput0 k) - backward (jetInput0 k) =
    (X : Series k) ^ 6 • jetCofactor0 k := by
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp [forward, backward, first, second, third, jetInput0, jetOutput0, jetCofactor0,
      Matrix.mul_apply, Matrix.one_apply, Fin.sum_univ_succ]
  ring

theorem jetPrefix0 [NeZero (6 : k)] :
    PrefixEq 5 (step (jetInput0 k) (jetOutput0 k)) (jetOutput0 k) :=
  prefix_of_products (jetInput0 k) (jetOutput0 k) (jetCofactor0 k) (jetProducts0 k)

/-- Input jet of step 1, on the face with slots `(0, 3, 4)`. -/
def jetInput1 : Parameters k :=
  ![0,
    0,
    9 * X,
    0,
    3,
    0,
    0,
    0,
    3]

/-- Output jet of step 1. -/
def jetOutput1 : Parameters k :=
  ![-(27 * X ^ 3),
    -(9 * X),
    9 * X,
    27 * X ^ 3,
    3,
    27 * X ^ 2,
    -(27 * X ^ 3),
    -(27 * X ^ 2),
    3 - 162 * X ^ 4]

/-- Cofactor of `t^6` in the difference of the two products of step 1. -/
def jetCofactor1 : Matrix3 k :=
  !![-(729 * X ^ 2),
     -486 + 13122 * X ^ 4,
     4374 * X ^ 3;
     243,
     -(2916 * X ^ 2),
     0;
     0,
     -(8748 * X ^ 3),
     -(2916 * X ^ 2)]

theorem jetProducts1 : forward (jetOutput1 k) - backward (jetInput1 k) =
    (X : Series k) ^ 6 • jetCofactor1 k := by
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp [forward, backward, first, second, third, jetInput1, jetOutput1, jetCofactor1,
      Matrix.mul_apply, Matrix.one_apply, Fin.sum_univ_succ] <;> ring

theorem jetPrefix1 [NeZero (6 : k)] :
    PrefixEq 5 (step (jetInput1 k) (jetOutput1 k)) (jetOutput1 k) :=
  prefix_of_products (jetInput1 k) (jetOutput1 k) (jetCofactor1 k) (jetProducts1 k)

/-- Input jet of step 2, on the face with slots `(1, 3, 5)`. -/
def jetInput2 : Parameters k :=
  ![0,
    0,
    3,
    27 * X ^ 3,
    3,
    27 * X ^ 2,
    3,
    0,
    0]

/-- Output jet of step 2. -/
def jetOutput2 : Parameters k :=
  ![0,
    0,
    3 + 9 * X - 81 * X ^ 4,
    27 * X ^ 3,
    3 - 18 * X + 108 * X ^ 2 - 648 * X ^ 3 + 3888 * X ^ 4,
    27 * X ^ 2 + 162 * X ^ 3,
    3,
    -(9 * X) - 27 * X ^ 2,
    0]

/-- Cofactor of `t^6` in the difference of the two products of step 2. -/
def jetCofactor2 : Matrix3 k :=
  !![0,
     0,
     23328;
     243 - 2187 * X ^ 3,
     0,
     -243 + 69984 * X + 209952 * X ^ 2 - 1889568 * X ^ 5;
     0,
     0,
     0]

theorem jetProducts2 : forward (jetOutput2 k) - backward (jetInput2 k) =
    (X : Series k) ^ 6 • jetCofactor2 k := by
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp [forward, backward, first, second, third, jetInput2, jetOutput2, jetCofactor2,
      Matrix.mul_apply, Matrix.one_apply, Fin.sum_univ_succ] <;> ring

theorem jetPrefix2 [NeZero (6 : k)] :
    PrefixEq 5 (step (jetInput2 k) (jetOutput2 k)) (jetOutput2 k) :=
  prefix_of_products (jetInput2 k) (jetOutput2 k) (jetCofactor2 k) (jetProducts2 k)

/-- Input jet of step 3, on the face with slots `(2, 4, 5)`. -/
def jetInput3 : Parameters k :=
  ![0,
    3,
    0,
    -(27 * X ^ 3),
    -(27 * X ^ 2),
    3 - 162 * X ^ 4,
    3,
    -(9 * X) - 27 * X ^ 2,
    0]

/-- Output jet of step 3. -/
def jetOutput3 : Parameters k :=
  ![-(27 * X ^ 3) + 27 * X ^ 4,
    3 - 9 * X + 27 * X ^ 2 - 81 * X ^ 3 + 243 * X ^ 4,
    -(27 * X ^ 2) - 81 * X ^ 3,
    -(27 * X ^ 4),
    0,
    3 + 18 * X - 162 * X ^ 4,
    3 - 27 * X ^ 3 - 135 * X ^ 4,
    -(9 * X) - 27 * X ^ 2,
    9 * X + 54 * X ^ 2]

/-- Cofactor of `t^6` in the difference of the two products of step 3. -/
def jetCofactor3 : Matrix3 k :=
  !![729 * X ^ 3 - 729 * X ^ 4,
     567 + 486 * X - 1458 * X ^ 2 + 4374 * X ^ 3 - 32805 * X ^ 4,
     -(6561 * X ^ 2);
     -(1458 * X) - 3645 * X ^ 2 + 2187 * X ^ 3,
     162 - 2916 * X ^ 2 - 7290 * X ^ 3 - 7290 * X ^ 4,
     -(486 * X) - 1458 * X ^ 2;
     972,
     486 + 2430 * X - 2916 * X ^ 2,
     -324 + 2916 * X ^ 3 + 14580 * X ^ 4]

theorem jetProducts3 : forward (jetOutput3 k) - backward (jetInput3 k) =
    (X : Series k) ^ 6 • jetCofactor3 k := by
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp [forward, backward, first, second, third, jetInput3, jetOutput3, jetCofactor3,
      Matrix.mul_apply, Matrix.one_apply, Fin.sum_univ_succ] <;> ring

theorem jetPrefix3 [NeZero (6 : k)] :
    PrefixEq 5 (step (jetInput3 k) (jetOutput3 k)) (jetOutput3 k) :=
  prefix_of_products (jetInput3 k) (jetOutput3 k) (jetCofactor3 k) (jetProducts3 k)

/-- Input jet of step 4, on the face with slots `(2, 4, 5)`. -/
def jetInput4 : Parameters k :=
  ![0,
    3,
    0,
    0,
    0,
    3,
    3,
    0,
    0]

/-- Output jet of step 4. -/
def jetOutput4 : Parameters k :=
  ![0,
    3 - 9 * X + 27 * X ^ 2 - 81 * X ^ 3 + 243 * X ^ 4,
    0,
    0,
    0,
    3 + 18 * X,
    3,
    0,
    9 * X + 54 * X ^ 2]

/-- Cofactor of `t^6` in the difference of the two products of step 4. -/
def jetCofactor4 : Matrix3 k :=
  !![0,
     729,
     0;
     0,
     0,
     0;
     0,
     0,
     0]

theorem jetProducts4 : forward (jetOutput4 k) - backward (jetInput4 k) =
    (X : Series k) ^ 6 • jetCofactor4 k := by
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp [forward, backward, first, second, third, jetInput4, jetOutput4, jetCofactor4,
      Matrix.mul_apply, Matrix.one_apply, Fin.sum_univ_succ] <;> ring

theorem jetPrefix4 [NeZero (6 : k)] :
    PrefixEq 5 (step (jetInput4 k) (jetOutput4 k)) (jetOutput4 k) :=
  prefix_of_products (jetInput4 k) (jetOutput4 k) (jetCofactor4 k) (jetProducts4 k)

/-- Input jet of step 5, on the face with slots `(1, 3, 5)`. -/
def jetInput5 : Parameters k :=
  ![0,
    0,
    3,
    0,
    3,
    0,
    3,
    0,
    9 * X + 54 * X ^ 2]

/-- Output jet of step 5. -/
def jetOutput5 : Parameters k :=
  ![-(27 * X ^ 3) + 27 * X ^ 4,
    -(27 * X ^ 2) + 81 * X ^ 3 - 243 * X ^ 4,
    3 + 9 * X - 81 * X ^ 4,
    27 * X ^ 3 - 27 * X ^ 4,
    3 - 18 * X + 108 * X ^ 2 - 648 * X ^ 3 + 3888 * X ^ 4,
    27 * X ^ 2 + 162 * X ^ 3,
    3 - 27 * X ^ 3 - 135 * X ^ 4,
    -(9 * X) - 27 * X ^ 2,
    9 * X + 54 * X ^ 2]

/-- Cofactor of `t^6` in the difference of the two products of step 5. -/
def jetCofactor5 : Matrix3 k :=
  !![-(729 * X ^ 2) + 1458 * X ^ 3 - 729 * X ^ 4,
     -729 + 212139 * X ^ 2 - 4374 * X ^ 3 + 32805 * X ^ 4 - 5668704 * X ^ 6 + 5668704 * X ^ 7,
     23571 - 972 * X + 12393 * X ^ 2 - 30618 * X ^ 3 - 1688364 * X ^ 4 + 660474 * X ^ 5
       - 183708 * X ^ 6 + 1102248 * X ^ 7 + 27398736 * X ^ 8 - 28343520 * X ^ 9;
     162 - 243 * X - 2187 * X ^ 3 + 2187 * X ^ 4,
     162 - 729 * X ^ 2 + 635688 * X ^ 3 + 1882278 * X ^ 4 - 17006112 * X ^ 7,
     -243 + 69984 * X + 207036 * X ^ 2 + 8748 * X ^ 3 - 39366 * X ^ 4 - 5366898 * X ^ 5
       - 9369108 * X ^ 6 - 472392 * X ^ 7 + 2834352 * X ^ 8 + 85030560 * X ^ 9;
     0,
     486 + 2430 * X - 2916 * X ^ 2,
     -324 - 2916 * X ^ 2 - 11664 * X ^ 3 + 14580 * X ^ 4]

theorem jetProducts5 : forward (jetOutput5 k) - backward (jetInput5 k) =
    (X : Series k) ^ 6 • jetCofactor5 k := by
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp [forward, backward, first, second, third, jetInput5, jetOutput5, jetCofactor5,
      Matrix.mul_apply, Matrix.one_apply, Fin.sum_univ_succ] <;> ring

theorem jetPrefix5 [NeZero (6 : k)] :
    PrefixEq 5 (step (jetInput5 k) (jetOutput5 k)) (jetOutput5 k) :=
  prefix_of_products (jetInput5 k) (jetOutput5 k) (jetCofactor5 k) (jetProducts5 k)

/-- Input jet of step 6, on the face with slots `(0, 3, 4)`. -/
def jetInput6 : Parameters k :=
  ![0,
    0,
    0,
    27 * X ^ 3 - 27 * X ^ 4,
    3 - 18 * X + 108 * X ^ 2 - 648 * X ^ 3 + 3888 * X ^ 4,
    27 * X ^ 2 + 162 * X ^ 3,
    0,
    0,
    3 + 18 * X]

/-- Output jet of step 6. -/
def jetOutput6 : Parameters k :=
  ![0,
    -(9 * X),
    0,
    27 * X ^ 3 - 27 * X ^ 4,
    3 - 18 * X + 108 * X ^ 2 - 648 * X ^ 3 + 3888 * X ^ 4,
    27 * X ^ 2 + 162 * X ^ 3,
    0,
    0,
    3 + 18 * X - 162 * X ^ 4]

/-- Cofactor of `t^6` in the difference of the two products of step 6. -/
def jetCofactor6 : Matrix3 k :=
  !![0,
     -486 + 72900 * X - 17496 * X ^ 2 + 104976 * X ^ 3 - 629856 * X ^ 4,
     0;
     0,
     0,
     0;
     0,
     810 - 972 * X - 8748 * X ^ 3 + 8748 * X ^ 4,
     0]

theorem jetProducts6 : forward (jetOutput6 k) - backward (jetInput6 k) =
    (X : Series k) ^ 6 • jetCofactor6 k := by
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp [forward, backward, first, second, third, jetInput6, jetOutput6, jetCofactor6,
      Matrix.mul_apply, Matrix.one_apply, Fin.sum_univ_succ] <;> ring

theorem jetPrefix6 [NeZero (6 : k)] :
    PrefixEq 5 (step (jetInput6 k) (jetOutput6 k)) (jetOutput6 k) :=
  prefix_of_products (jetInput6 k) (jetOutput6 k) (jetCofactor6 k) (jetProducts6 k)

/-- Input jet of step 7, on the face with slots `(0, 1, 2)`. -/
def jetInput7 : Parameters k :=
  ![0,
    -(9 * X),
    0,
    -(27 * X ^ 3) + 27 * X ^ 4,
    -(27 * X ^ 2) + 81 * X ^ 3 - 243 * X ^ 4,
    3 + 9 * X - 81 * X ^ 4,
    0,
    3 - 9 * X + 27 * X ^ 2 - 81 * X ^ 3 + 243 * X ^ 4,
    0]

/-- Output jet of step 7. -/
def jetOutput7 : Parameters k :=
  ![-(27 * X ^ 3),
    -(9 * X),
    9 * X,
    27 * X ^ 4,
    0,
    3 + 9 * X - 81 * X ^ 4,
    -(27 * X ^ 3),
    3 - 9 * X + 27 * X ^ 2 - 81 * X ^ 3 + 243 * X ^ 4,
    -(27 * X ^ 2) - 81 * X ^ 3]

/-- Cofactor of `t^6` in the difference of the two products of step 7. -/
def jetCofactor7 : Matrix3 k :=
  !![-(729 * X ^ 3),
     243 * X,
     729 - 2187 * X;
     243 - 2673 * X + 2187 * X ^ 2 - 6561 * X ^ 3 + 19683 * X ^ 4,
     -(729 * X ^ 2) + 26244 * X ^ 3 - 19683 * X ^ 4 + 59049 * X ^ 5 - 177147 * X ^ 6,
     -162 + 486 * X - 1458 * X ^ 2 + 4374 * X ^ 3 - 13122 * X ^ 4;
     0,
     -(729 * X) - 1458 * X ^ 2 - 4374 * X ^ 3,
     -(2916 * X ^ 3)]

theorem jetProducts7 : forward (jetOutput7 k) - backward (jetInput7 k) =
    (X : Series k) ^ 6 • jetCofactor7 k := by
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp [forward, backward, first, second, third, jetInput7, jetOutput7, jetCofactor7,
      Matrix.mul_apply, Matrix.one_apply, Fin.sum_univ_succ] <;> ring

theorem jetPrefix7 [NeZero (6 : k)] :
    PrefixEq 5 (step (jetInput7 k) (jetOutput7 k)) (jetOutput7 k) :=
  prefix_of_products (jetInput7 k) (jetOutput7 k) (jetCofactor7 k) (jetProducts7 k)

end IntegrableSystems.Simplex.TGL2CharZero
