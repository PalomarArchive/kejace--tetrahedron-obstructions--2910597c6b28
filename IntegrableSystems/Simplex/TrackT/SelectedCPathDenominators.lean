module

public import IntegrableSystems.Simplex.TrackT.SelectedCPathData

/-!
# Intermediate denominator identities for the selected C composition

The explicit intermediate-state denominators are expressed in the six named
polynomial pivots before any local-step coordinate identities are proved.
-/

@[expose] public section

namespace IntegrableSystems.Simplex.TrackT.LocalTetrahedron3x3.Selected

variable {K : Type*} [Field K]

/-- The final forward local denominator in the named polynomial chart. -/
theorem cLeftE_denom (s : FourSimplex.State (Fin 4 → K)) (h : CPathChart s) :
    cDenom (cLeft4 s 3) (cLeft4 s 6) (cLeft4 s 8) (cLeft4 s 9) =
      cPathP5 s / (s 3 2 * cPathP2 s) := by
  simp [cDenom, cLeft4]
  field_simp [h.hp0, h.hp2, h.h32]
  simp only [cPathP0, cPathP2, cPathP5]
  ring

/-- The remaining nontrivial intermediate local denominators, in path order. -/
theorem cIntermediate_denoms (s : FourSimplex.State (Fin 4 → K)) (h : CPathChart s) :
    cDenom (cLeft1 s 0) (cLeft1 s 4) (cLeft1 s 5) (cLeft1 s 6) =
        cPathP1 s / s 3 0 ∧
    cDenom (cLeft2 s 1) (cLeft2 s 4) (cLeft2 s 7) (cLeft2 s 8) = cPathP2 s ∧
    cDenom (cLeft3 s 2) (cLeft3 s 5) (cLeft3 s 7) (cLeft3 s 9) = cPathP3 s ∧
    cDenom (cRight1 s 2) (cRight1 s 5) (cRight1 s 7) (cRight1 s 9) =
        cPathP5 s / s 3 2 ∧
    cDenom (cRight2 s 1) (cRight2 s 4) (cRight2 s 7) (cRight2 s 8) =
        cPathP3 s / cPathP4 s ∧
    cDenom (cRight3 s 0) (cRight3 s 4) (cRight3 s 5) (cRight3 s 6) = cPathP2 s ∧
    cDenom (cRight4 s 0) (cRight4 s 1) (cRight4 s 2) (cRight4 s 3) =
        cPathP1 s / s 3 0 := by
  simp [cDenom, cLeft1, cLeft2, cLeft3, cRight1, cRight2, cRight3, cRight4]
  field_simp [h.hp4, h.h30, h.h32]
  simp only [cPathP0, cPathP1, cPathP2, cPathP3, cPathP4, cPathP5]
  ring_nf
  trivial

end IntegrableSystems.Simplex.TrackT.LocalTetrahedron3x3.Selected
