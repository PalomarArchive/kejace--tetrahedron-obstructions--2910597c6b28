module

public import IntegrableSystems.Simplex.TrackT.FormalNeighborhoodJets

/-!
# Exact finite jets for the formal-neighborhood candidate

The listed coefficients and residual cofactors are checked by ring proofs.
No external calculation is used as a proof oracle.
-/

@[expose] public section

noncomputable section

namespace IntegrableSystems.Simplex.TrackT.FormalNeighborhoodLax

open Matrix PowerSeries FormalSeriesFixedPoint

local instance : CharP Series 5 := charP_of_injective_ringHom PowerSeries.C_injective 5

def jetInput0 : Parameters :=
  ![0,
    0,
    0,
    0,
    0,
    1,
    0,
    1,
    0]

def jetOutput0 : Parameters :=
  ![0,
    0,
    X,
    0,
    0,
    1,
    0,
    1,
    0]

def jetCofactor0 : Parameters :=
  ![0,
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    0]

def jetInput1 : Parameters :=
  ![0,
    0,
    X,
    0,
    1,
    0,
    0,
    0,
    1]

def jetOutput1 : Parameters :=
  ![3 * X ^ 3,
    4 * X,
    X,
    2 * X ^ 3,
    1,
    X ^ 2,
    3 * X ^ 3,
    4 * X ^ 2,
    1 + X ^ 4]

def jetCofactor1 : Parameters :=
  ![4 * X ^ 2,
    4 + 2 * X ^ 4,
    3,
    0,
    2 * X ^ 3,
    0,
    3 * X ^ 2,
    0,
    X ^ 3]

def jetInput2 : Parameters :=
  ![0,
    0,
    1,
    2 * X ^ 3,
    1,
    X ^ 2,
    1,
    0,
    0]

def jetOutput2 : Parameters :=
  ![0,
    0,
    1 + X + 3 * X ^ 4,
    2 * X ^ 3,
    1 + 3 * X + 4 * X ^ 2 + 2 * X ^ 3 + X ^ 4,
    X ^ 2 + 2 * X ^ 3,
    1,
    4 * X + 4 * X ^ 2,
    0]

def jetCofactor2 : Parameters :=
  ![0,
    0,
    3 + 4 * X ^ 3,
    0,
    3,
    0,
    0,
    2 + 3 * X + 3 * X ^ 2 + 4 * X ^ 5,
    0]

def jetInput3 : Parameters :=
  ![0,
    1,
    0,
    3 * X ^ 3,
    4 * X ^ 2,
    1 + X ^ 4,
    1,
    4 * X + 4 * X ^ 2,
    0]

def jetOutput3 : Parameters :=
  ![3 * X ^ 3 + 4 * X ^ 4,
    1 + 4 * X + X ^ 2 + 4 * X ^ 3 + X ^ 4,
    4 * X ^ 2 + 4 * X ^ 3,
    X ^ 4,
    0,
    1 + 2 * X + X ^ 4,
    1 + 3 * X ^ 3,
    4 * X + 4 * X ^ 2,
    X + 2 * X ^ 2]

def jetCofactor3 : Parameters :=
  ![3 + 2 * X ^ 2 + X ^ 3 + 2 * X ^ 4,
    2 + 2 * X + 3 * X ^ 2 + 2 * X ^ 3,
    4 * X + X ^ 3,
    2 + 3 * X ^ 2 + X ^ 3 + 4 * X ^ 4,
    X ^ 2,
    2,
    1 + 2 * X ^ 2 + 3 * X ^ 3 + X ^ 4,
    3 * X + 3 * X ^ 2,
    1 + X ^ 2]

def jetInput4 : Parameters :=
  ![0,
    1,
    0,
    0,
    0,
    1,
    1,
    0,
    0]

def jetOutput4 : Parameters :=
  ![0,
    1 + 4 * X + X ^ 2 + 4 * X ^ 3 + X ^ 4,
    0,
    0,
    0,
    1 + 2 * X,
    1,
    0,
    X + 2 * X ^ 2]

def jetCofactor4 : Parameters :=
  ![0,
    4,
    0,
    0,
    0,
    0,
    0,
    0,
    0]

def jetInput5 : Parameters :=
  ![0,
    0,
    1,
    0,
    1,
    0,
    1,
    0,
    X + 2 * X ^ 2]

def jetOutput5 : Parameters :=
  ![3 * X ^ 3 + 4 * X ^ 4,
    4 * X ^ 2 + X ^ 3 + 4 * X ^ 4,
    1 + X + 3 * X ^ 4,
    2 * X ^ 3 + X ^ 4,
    1 + 3 * X + 4 * X ^ 2 + 2 * X ^ 3 + X ^ 4,
    X ^ 2 + 2 * X ^ 3,
    1 + 3 * X ^ 3,
    4 * X + 4 * X ^ 2,
    X + 2 * X ^ 2]

def jetCofactor5 : Parameters :=
  ![3 + 3 * X ^ 3 + 3 * X ^ 4 + 3 * X ^ 7,
    1 + X ^ 2 + 3 * X ^ 3 + 4 * X ^ 6 + 2 * X ^ 7,
    2 + 4 * X + 4 * X ^ 3 + 2 * X ^ 4,
    2 + 4 * X ^ 2 + X ^ 3 + 3 * X ^ 4 + 2 * X ^ 7,
    1 + X + 2 * X ^ 2 + X ^ 3 + X ^ 4 + 3 * X ^ 5 + 3 * X ^ 6 + 4 * X ^ 7 + X ^ 8,
    0,
    1 + 4 * X ^ 2 + 3 * X ^ 3 + 2 * X ^ 4 + 3 * X ^ 7,
    2 + 3 * X + 4 * X ^ 2 + 4 * X ^ 3 + 4 * X ^ 4 + 4 * X ^ 5 + 3 * X ^ 6 + 4 * X ^ 7 + 2 * X ^ 8,
    1 + X ^ 2]

def jetInput6 : Parameters :=
  ![0,
    0,
    0,
    2 * X ^ 3 + X ^ 4,
    1 + 3 * X + 4 * X ^ 2 + 2 * X ^ 3 + X ^ 4,
    X ^ 2 + 2 * X ^ 3,
    0,
    0,
    1 + 2 * X]

def jetOutput6 : Parameters :=
  ![0,
    4 * X,
    0,
    2 * X ^ 3 + X ^ 4,
    1 + 3 * X + 4 * X ^ 2 + 2 * X ^ 3 + X ^ 4,
    X ^ 2 + 2 * X ^ 3,
    0,
    0,
    1 + 2 * X + X ^ 4]

def jetCofactor6 : Parameters :=
  ![0,
    4 + X ^ 2 + 3 * X ^ 3 + 4 * X ^ 4,
    0,
    0,
    0,
    0,
    0,
    0,
    X + X ^ 3 + 3 * X ^ 4]

def jetInput7 : Parameters :=
  ![0,
    4 * X,
    0,
    3 * X ^ 3 + 4 * X ^ 4,
    4 * X ^ 2 + X ^ 3 + 4 * X ^ 4,
    1 + X + 3 * X ^ 4,
    0,
    1 + 4 * X + X ^ 2 + 4 * X ^ 3 + X ^ 4,
    0]

def jetOutput7 : Parameters :=
  ![3 * X ^ 3,
    4 * X,
    X,
    4 * X ^ 4,
    0,
    1 + X + 3 * X ^ 4,
    3 * X ^ 3,
    1 + 4 * X + X ^ 2 + 4 * X ^ 3 + X ^ 4,
    4 * X ^ 2 + 4 * X ^ 3]

def jetCofactor7 : Parameters :=
  ![3 * X ^ 2 + 3 * X ^ 3 + 4 * X ^ 4 + X ^ 5 + 4 * X ^ 6,
    X,
    3 + 4 * X + 3 * X ^ 2 + 2 * X ^ 3 + 3 * X ^ 4,
    2 * X ^ 2 + X ^ 4 + 4 * X ^ 5 + X ^ 6,
    4 + X,
    0,
    3 * X ^ 2 + X ^ 3 + 4 * X ^ 4 + X ^ 5 + 4 * X ^ 6,
    3 + 2 * X + 3 * X ^ 2 + 2 * X ^ 3 + 3 * X ^ 4,
    2 * X + 3 * X ^ 2 + 3 * X ^ 3]

theorem jetResidual0 : step jetInput0 jetOutput0 - jetOutput0 =
    (X : Series) ^ 5 • jetCofactor0 := by
  funext i
  fin_cases i <;>
    simp [step, nonlinear, inverseLinear, quadraticForward, quadraticReverse, cubicForward,
      cubicReverse, first, second, third, jetInput0, jetOutput0, jetCofactor0]

theorem jetPrefix0 : PrefixEq 5 (step jetInput0 jetOutput0) jetOutput0 :=
  prefix_of_residual jetInput0 jetOutput0 jetCofactor0 jetResidual0

theorem jetResidual1 : step jetInput1 jetOutput1 - jetOutput1 =
    (X : Series) ^ 5 • jetCofactor1 := by
  have : CharP Series 5 := inferInstance
  funext i
  fin_cases i <;>
    simp [step, nonlinear, inverseLinear, quadraticForward, quadraticReverse, cubicForward,
      cubicReverse, first, second, third, jetInput1, jetOutput1, jetCofactor1] <;> ring_nf
  all_goals reduce_mod_char!
  all_goals ring_nf
  all_goals reduce_mod_char!

theorem jetPrefix1 : PrefixEq 5 (step jetInput1 jetOutput1) jetOutput1 :=
  prefix_of_residual jetInput1 jetOutput1 jetCofactor1 jetResidual1

theorem jetResidual2 : step jetInput2 jetOutput2 - jetOutput2 =
    (X : Series) ^ 5 • jetCofactor2 := by
  have : CharP Series 5 := inferInstance
  funext i
  fin_cases i <;>
    simp [step, nonlinear, inverseLinear, quadraticForward, quadraticReverse, cubicForward,
      cubicReverse, first, second, third, jetInput2, jetOutput2, jetCofactor2] <;> ring_nf
  all_goals reduce_mod_char!
  all_goals ring_nf
  all_goals reduce_mod_char!

theorem jetPrefix2 : PrefixEq 5 (step jetInput2 jetOutput2) jetOutput2 :=
  prefix_of_residual jetInput2 jetOutput2 jetCofactor2 jetResidual2

theorem jetResidual3 : step jetInput3 jetOutput3 - jetOutput3 =
    (X : Series) ^ 5 • jetCofactor3 := by
  have : CharP Series 5 := inferInstance
  funext i
  fin_cases i <;>
    simp [step, nonlinear, inverseLinear, quadraticForward, quadraticReverse, cubicForward,
      cubicReverse, first, second, third, jetInput3, jetOutput3, jetCofactor3] <;> ring_nf
  all_goals reduce_mod_char!
  all_goals ring_nf
  all_goals reduce_mod_char!

theorem jetPrefix3 : PrefixEq 5 (step jetInput3 jetOutput3) jetOutput3 :=
  prefix_of_residual jetInput3 jetOutput3 jetCofactor3 jetResidual3

theorem jetResidual4 : step jetInput4 jetOutput4 - jetOutput4 =
    (X : Series) ^ 5 • jetCofactor4 := by
  have : CharP Series 5 := inferInstance
  funext i
  fin_cases i <;>
    simp [step, nonlinear, inverseLinear, quadraticForward, quadraticReverse, cubicForward,
      cubicReverse, first, second, third, jetInput4, jetOutput4, jetCofactor4] <;> ring_nf
  all_goals reduce_mod_char!
  all_goals ring_nf

theorem jetPrefix4 : PrefixEq 5 (step jetInput4 jetOutput4) jetOutput4 :=
  prefix_of_residual jetInput4 jetOutput4 jetCofactor4 jetResidual4

theorem jetResidual5 : step jetInput5 jetOutput5 - jetOutput5 =
    (X : Series) ^ 5 • jetCofactor5 := by
  have : CharP Series 5 := inferInstance
  funext i
  fin_cases i <;>
    simp [step, nonlinear, inverseLinear, quadraticForward, quadraticReverse, cubicForward,
      cubicReverse, first, second, third, jetInput5, jetOutput5, jetCofactor5] <;> ring_nf
  all_goals reduce_mod_char!
  all_goals ring_nf
  all_goals reduce_mod_char!

theorem jetPrefix5 : PrefixEq 5 (step jetInput5 jetOutput5) jetOutput5 :=
  prefix_of_residual jetInput5 jetOutput5 jetCofactor5 jetResidual5

theorem jetResidual6 : step jetInput6 jetOutput6 - jetOutput6 =
    (X : Series) ^ 5 • jetCofactor6 := by
  have : CharP Series 5 := inferInstance
  funext i
  fin_cases i <;>
    simp [step, nonlinear, inverseLinear, quadraticForward, quadraticReverse, cubicForward,
      cubicReverse, first, second, third, jetInput6, jetOutput6, jetCofactor6] <;> ring_nf
  all_goals reduce_mod_char!
  all_goals ring_nf
  all_goals reduce_mod_char!

theorem jetPrefix6 : PrefixEq 5 (step jetInput6 jetOutput6) jetOutput6 :=
  prefix_of_residual jetInput6 jetOutput6 jetCofactor6 jetResidual6

theorem jetResidual7 : step jetInput7 jetOutput7 - jetOutput7 =
    (X : Series) ^ 5 • jetCofactor7 := by
  have : CharP Series 5 := inferInstance
  funext i
  fin_cases i <;>
    simp [step, nonlinear, inverseLinear, quadraticForward, quadraticReverse, cubicForward,
      cubicReverse, first, second, third, jetInput7, jetOutput7, jetCofactor7] <;> ring_nf
  all_goals reduce_mod_char!
  all_goals ring_nf
  all_goals reduce_mod_char!

theorem jetPrefix7 : PrefixEq 5 (step jetInput7 jetOutput7) jetOutput7 :=
  prefix_of_residual jetInput7 jetOutput7 jetCofactor7 jetResidual7

end IntegrableSystems.Simplex.TrackT.FormalNeighborhoodLax
