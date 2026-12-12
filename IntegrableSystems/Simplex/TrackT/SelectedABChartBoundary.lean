module

public import IntegrableSystems.Simplex.TrackT.LocalTetrahedronSelectedAB

/-!
# A singular middle block belongs to the actual selected A/B path charts

The common six-block core places one block only in middle positions. Its
determinant need not be nonzero. This exact boundary witness prevents replacing
the original path domain by a global matrix-invertibility assumption.
-/

@[expose] public section

namespace IntegrableSystems.Simplex.TrackT.LocalTetrahedron3x3.Selected

variable {K : Type*} [Field K]

/-- Identity blocks and unit scalars, except the fifth block is the all-ones matrix. -/
def singularMiddleState : FourSimplex.State (Fin 5 → K) :=
  fun i ↦ if i = 4 then ![1, 1, 1, 1, 1] else ![1, 0, 0, 1, 1]

/-- The distinguished middle block is singular over every field. -/
theorem singularMiddle_det : abDet (singularMiddleState (K := K) 4) = 0 := by
  simp [singularMiddleState, abDet]

set_option maxHeartbeats 1000000 in
/-- Both actual selected-A paths are regular despite the singular middle block. -/
theorem singularMiddle_A_regular :
    FourSimplex.PathsRegular selectedA (fun q ↦ ABRegular q.1 q.2.1 q.2.2.1)
      (singularMiddleState (K := K)) := by
  norm_num [FourSimplex.PathsRegular, FourSimplex.stepA, FourSimplex.stepB,
    FourSimplex.stepC, FourSimplex.stepD, FourSimplex.stepE, onQuadruple,
    readQuadruple, singularMiddleState, selectedA, abU, abV, abW, aFourth,
    ABRegular, abDet, abDenom, Function.update]

set_option maxHeartbeats 1000000 in
/-- Both actual selected-B paths likewise admit this singular middle block. -/
theorem singularMiddle_B_regular :
    FourSimplex.PathsRegular selectedB (fun q ↦ ABRegular q.1 q.2.1 q.2.2.1)
      (singularMiddleState (K := K)) := by
  norm_num [FourSimplex.PathsRegular, FourSimplex.stepA, FourSimplex.stepB,
    FourSimplex.stepC, FourSimplex.stepD, FourSimplex.stepE, onQuadruple,
    readQuadruple, singularMiddleState, selectedB, abU, abV, abW, bFourth,
    ABRegular, abDet, abDenom, Function.update]

end IntegrableSystems.Simplex.TrackT.LocalTetrahedron3x3.Selected
