module

public import IntegrableSystems.Simplex.TrackT.SelectedCPathChart

/-!
# Explicit intermediate states for the selected C composition

These expressions are algebraic data; their equality to the actual path states
is proved in `SelectedCFourSimplex`.
-/

@[expose] public section

namespace IntegrableSystems.Simplex.TrackT.LocalTetrahedron3x3.Selected

variable {K : Type*} [Field K]

/-- Explicit coordinate data for `cLeft1`. -/
def cLeft1 (s : FourSimplex.State (Fin 4 → K)) : FourSimplex.State (Fin 4 → K) :=
  ![![s 1 0 / s 3 0, s 1 1, s 1 2, s 1 3],
    ![s 0 0 * s 2 0, s 0 1 * s 2 1, s 0 2, cPathP0 s],
    ![s 3 0, 1, s 3 2 * s 1 2, s 3 3 * s 1 3],
    ![s 3 1 * s 0 3 * s 2 0 / cPathP0 s, s 2 1, s 2 2 / s 0 2, s 2 3 / cPathP0 s],
    s 4,
    s 5,
    s 6,
    s 7,
    s 8,
    s 9]

/-- Explicit coordinate data for `cLeft2`. -/
def cLeft2 (s : FourSimplex.State (Fin 4 → K)) : FourSimplex.State (Fin 4 → K) :=
  ![![s 4 0 / s 6 0, s 4 1, s 4 2, s 4 3],
    ![s 0 0 * s 2 0, s 0 1 * s 2 1, s 0 2, cPathP0 s],
    ![s 3 0, 1, s 3 2 * s 1 2, s 3 3 * s 1 3],
    ![s 3 1 * s 0 3 * s 2 0 / cPathP0 s, s 2 1, s 2 2 / s 0 2, s 2 3 / cPathP0 s],
    ![s 1 0 * s 5 0 / s 3 0, s 1 1 * s 5 1, s 1 2, cPathP1 s / s 3 0],
    ![s 6 0, 1, s 6 2 * s 4 2, s 6 3 * s 4 3],
    ![s 3 0 * s 6 1 * s 1 3 * s 5 0 / cPathP1 s, s 5 1, s 5 2 / s 1 2, s 3 0 * s 5 3 / cPathP1 s],
    s 7,
    s 8,
    s 9]

/-- Explicit coordinate data for `cLeft3`. -/
def cLeft3 (s : FourSimplex.State (Fin 4 → K)) : FourSimplex.State (Fin 4 → K) :=
  ![![s 4 0 / s 6 0, s 4 1, s 4 2, s 4 3],
    ![s 1 0 * s 5 0 / (s 3 0 * s 8 0), s 1 1 * s 5 1, s 1 2, cPathP1 s / s 3 0],
    ![s 3 0, 1, s 3 2 * s 1 2, s 3 3 * s 1 3],
    ![s 3 1 * s 0 3 * s 2 0 / cPathP0 s, s 2 1, s 2 2 / s 0 2, s 2 3 / cPathP0 s],
    ![s 0 0 * s 2 0 * s 7 0, s 0 1 * s 2 1 * s 7 1, s 0 2, cPathP2 s],
    ![s 6 0, 1, s 6 2 * s 4 2, s 6 3 * s 4 3],
    ![s 3 0 * s 6 1 * s 1 3 * s 5 0 / cPathP1 s, s 5 1, s 5 2 / s 1 2, s 3 0 * s 5 3 / cPathP1 s],
    ![s 8 0, 1, s 8 2 * s 1 2, s 8 3 * cPathP1 s / s 3 0],
    ![s 8 1 * cPathP0 s * s 7 0 / cPathP2 s, s 7 1, s 7 2 / s 0 2, s 7 3 / cPathP2 s],
    s 9]

/-- Explicit coordinate data for `cLeft4`. -/
def cLeft4 (s : FourSimplex.State (Fin 4 → K)) : FourSimplex.State (Fin 4 → K) :=
  ![![s 4 0 / s 6 0, s 4 1, s 4 2, s 4 3],
    ![s 1 0 * s 5 0 / (s 3 0 * s 8 0), s 1 1 * s 5 1, s 1 2, cPathP1 s / s 3 0],
    ![s 6 0 / s 9 0, 1, s 6 2 * s 4 2, s 6 3 * s 4 3],
    ![s 3 1 * s 0 3 * s 2 0 / cPathP0 s, s 2 1, s 2 2 / s 0 2, s 2 3 / cPathP0 s],
    ![s 0 0 * s 2 0 * s 7 0, s 0 1 * s 2 1 * s 7 1, s 0 2, cPathP2 s],
    ![s 3 0 * s 8 0, 1, s 3 2 * s 1 2, cPathP3 s],
    ![s 3 0 * s 6 1 * s 1 3 * s 5 0 / cPathP1 s, s 5 1, s 5 2 / s 1 2, s 3 0 * s 5 3 / cPathP1 s],
    ![s 9 0, 1, s 9 2 * s 6 2 * s 4 2, s 9 3 * s 6 3 * s 4 3],
    ![s 8 1 * cPathP0 s * s 7 0 / cPathP2 s, s 7 1, s 7 2 / s 0 2, s 7 3 / cPathP2 s],
    ![s 9 1 * s 3 3 * s 1 3 * s 8 0 / cPathP3 s,
      1,
      s 8 2 / s 3 2,
      s 8 3 * cPathP1 s / (s 3 0 * cPathP3 s)]]

/-- Explicit coordinate data for `cNormalState`. -/
def cNormalState (s : FourSimplex.State (Fin 4 → K)) : FourSimplex.State (Fin 4 → K) :=
  ![![s 4 0 / s 6 0, s 4 1, s 4 2, s 4 3],
    ![s 1 0 * s 5 0 / (s 3 0 * s 8 0), s 1 1 * s 5 1, s 1 2, cPathP1 s / s 3 0],
    ![s 6 0 / s 9 0, 1, s 6 2 * s 4 2, s 6 3 * s 4 3],
    ![s 3 0 * s 6 1 * s 5 0 * cPathP3 s / (s 3 3 * s 8 0 * s 9 1 * cPathP1 s),
      s 5 1,
      s 5 2 / s 1 2,
      s 3 0 * s 5 3 / cPathP1 s],
    ![s 0 0 * s 2 0 * s 7 0, s 0 1 * s 2 1 * s 7 1, s 0 2, cPathP2 s],
    ![s 3 0 * s 8 0, 1, s 3 2 * s 1 2, cPathP3 s],
    ![s 0 3 * s 2 0 * s 3 1 * s 7 0 * s 8 1 / cPathP2 s,
      s 2 1 * s 7 1,
      s 2 2 / s 0 2,
      cPathP5 s / (s 3 2 * cPathP2 s)],
    ![s 9 0, 1, s 9 2 * s 6 2 * s 4 2, s 9 3 * s 6 3 * s 4 3],
    ![s 1 3 * s 3 3 * s 8 0 * s 9 1 / cPathP3 s,
      1,
      s 5 2 * s 8 2 / (s 1 2 * s 3 2),
      s 5 3 * s 8 3 / cPathP3 s],
    ![s 2 3 * s 3 2 * s 7 0 * s 8 1 / cPathP5 s, s 7 1, s 7 2 / s 2 2, s 3 2 * s 7 3 / cPathP5 s]]

/-- Explicit coordinate data for `cRight1`. -/
def cRight1 (s : FourSimplex.State (Fin 4 → K)) : FourSimplex.State (Fin 4 → K) :=
  ![s 0,
    s 1,
    s 2,
    ![s 6 0 / s 9 0, s 6 1, s 6 2, s 6 3],
    s 4,
    s 5,
    ![s 3 0 * s 8 0, s 3 1 * s 8 1, s 3 2, cPathP4 s],
    s 7,
    ![s 9 0, 1, s 9 2 * s 6 2, s 9 3 * s 6 3],
    ![s 9 1 * s 3 3 * s 8 0 / cPathP4 s, s 8 1, s 8 2 / s 3 2, s 8 3 / cPathP4 s]]

/-- Explicit coordinate data for `cRight2`. -/
def cRight2 (s : FourSimplex.State (Fin 4 → K)) : FourSimplex.State (Fin 4 → K) :=
  ![s 0,
    s 1,
    ![cPathP4 s * s 5 0 / (s 9 1 * s 3 3 * s 8 0), s 5 1, s 5 2, s 5 3],
    ![s 6 0 / s 9 0, s 6 1, s 6 2, s 6 3],
    s 4,
    ![s 2 0 * s 7 0, s 2 1 * s 7 1, s 2 2, cPathP5 s / s 3 2],
    ![s 3 0 * s 8 0, s 3 1 * s 8 1, s 3 2, cPathP4 s],
    ![s 9 1 * s 3 3 * s 8 0 / cPathP4 s, 1, s 8 2 * s 5 2 / s 3 2, s 8 3 * s 5 3 / cPathP4 s],
    ![s 9 0, 1, s 9 2 * s 6 2, s 9 3 * s 6 3],
    ![s 2 3 * s 3 2 * s 7 0 * s 8 1 / cPathP5 s, s 7 1, s 7 2 / s 2 2, s 3 2 * s 7 3 / cPathP5 s]]

/-- Explicit coordinate data for `cRight3`. -/
def cRight3 (s : FourSimplex.State (Fin 4 → K)) : FourSimplex.State (Fin 4 → K) :=
  ![s 0,
    ![s 4 0 / s 9 0, s 4 1, s 4 2, s 4 3],
    ![cPathP4 s * s 5 0 / (s 9 1 * s 3 3 * s 8 0), s 5 1, s 5 2, s 5 3],
    ![s 6 0 / s 9 0, s 6 1, s 6 2, s 6 3],
    ![s 1 0 * s 9 1 * s 3 3 * s 8 0 / cPathP4 s, s 1 1, s 1 2, cPathP3 s / cPathP4 s],
    ![s 2 0 * s 7 0, s 2 1 * s 7 1, s 2 2, cPathP5 s / s 3 2],
    ![s 3 0 * s 8 0, s 3 1 * s 8 1, s 3 2, cPathP4 s],
    ![s 9 0, 1, s 9 2 * s 6 2 * s 4 2, s 9 3 * s 6 3 * s 4 3],
    ![s 1 3 * s 3 3 * s 8 0 * s 9 1 / cPathP3 s,
      1,
      s 5 2 * s 8 2 / (s 1 2 * s 3 2),
      s 5 3 * s 8 3 / cPathP3 s],
    ![s 2 3 * s 3 2 * s 7 0 * s 8 1 / cPathP5 s, s 7 1, s 7 2 / s 2 2, s 3 2 * s 7 3 / cPathP5 s]]

/-- Explicit coordinate data for `cRight4`. -/
def cRight4 (s : FourSimplex.State (Fin 4 → K)) : FourSimplex.State (Fin 4 → K) :=
  ![![s 1 0 * s 9 1 * s 3 3 / (cPathP4 s * s 3 0), s 1 1, s 1 2, cPathP3 s / cPathP4 s],
    ![s 4 0 / s 9 0, s 4 1, s 4 2, s 4 3],
    ![cPathP4 s * s 5 0 / (s 9 1 * s 3 3 * s 8 0), s 5 1, s 5 2, s 5 3],
    ![s 6 0 / s 9 0, s 6 1, s 6 2, s 6 3],
    ![s 0 0 * s 2 0 * s 7 0, s 0 1 * s 2 1 * s 7 1, s 0 2, cPathP2 s],
    ![s 3 0 * s 8 0, 1, s 3 2 * s 1 2, cPathP3 s],
    ![s 0 3 * s 2 0 * s 3 1 * s 7 0 * s 8 1 / cPathP2 s,
      s 2 1 * s 7 1,
      s 2 2 / s 0 2,
      cPathP5 s / (s 3 2 * cPathP2 s)],
    ![s 9 0, 1, s 9 2 * s 6 2 * s 4 2, s 9 3 * s 6 3 * s 4 3],
    ![s 1 3 * s 3 3 * s 8 0 * s 9 1 / cPathP3 s,
      1,
      s 5 2 * s 8 2 / (s 1 2 * s 3 2),
      s 5 3 * s 8 3 / cPathP3 s],
    ![s 2 3 * s 3 2 * s 7 0 * s 8 1 / cPathP5 s, s 7 1, s 7 2 / s 2 2, s 3 2 * s 7 3 / cPathP5 s]]

end IntegrableSystems.Simplex.TrackT.LocalTetrahedron3x3.Selected
