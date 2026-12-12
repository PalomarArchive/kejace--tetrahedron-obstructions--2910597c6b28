module

public import IntegrableSystems.Simplex.TrackT.LocalTetrahedronTauObligation
public import Mathlib.Tactic.CasesM

/-!
# Polynomial chart facts for the selected C composition

The six named polynomial pivots and eleven coordinate units are derived from
both actual paths of the selected C map in arXiv:2403.17070, Proposition 4.5.
These facts are used in the separate proof of the charted 4-simplex identity.
-/

@[expose] public section

namespace IntegrableSystems.Simplex.TrackT.LocalTetrahedron3x3.Selected

variable {K : Type*} [Field K]

/-- First forward-path denominator. -/
def cPathP0 (s : FourSimplex.State (Fin 4 → K)) : K :=
  s 3 1 * s 0 3 + s 3 2 * s 0 0 * s 1 1 * s 2 3

/-- Second forward denominator multiplied by the nonzero coordinate `s 3 0`. -/
def cPathP1 (s : FourSimplex.State (Fin 4 → K)) : K :=
  s 3 0 * s 6 1 * s 1 3 + s 6 2 * s 1 0 * s 4 1 * s 5 3

/-- Third forward-path denominator. -/
def cPathP2 (s : FourSimplex.State (Fin 4 → K)) : K :=
  s 8 1 * cPathP0 s + s 8 2 * s 0 0 * s 2 0 * s 1 1 * s 5 1 * s 7 3

/-- Fourth forward-path denominator. -/
def cPathP3 (s : FourSimplex.State (Fin 4 → K)) : K :=
  s 9 1 * s 3 3 * s 1 3 + s 9 2 * s 8 3 * cPathP1 s

/-- First reverse-path denominator. -/
def cPathP4 (s : FourSimplex.State (Fin 4 → K)) : K :=
  s 9 1 * s 3 3 + s 9 2 * s 3 0 * s 6 1 * s 8 3

/-- Second reverse denominator multiplied by the nonzero coordinate `s 3 2`. -/
def cPathP5 (s : FourSimplex.State (Fin 4 → K)) : K :=
  s 3 2 * s 8 1 * s 2 3 + s 8 2 * s 2 0 * s 5 1 * s 7 3

/-- Polynomial nonvanishing facts extracted from the actual ten local charts. -/
structure CPathChart (s : FourSimplex.State (Fin 4 → K)) : Prop where
  h30 : s 3 0 ≠ 0
  h02 : s 0 2 ≠ 0
  h60 : s 6 0 ≠ 0
  h12 : s 1 2 ≠ 0
  h80 : s 8 0 ≠ 0
  h90 : s 9 0 ≠ 0
  h32 : s 3 2 ≠ 0
  h22 : s 2 2 ≠ 0
  h91 : s 9 1 ≠ 0
  h33 : s 3 3 ≠ 0
  h13 : s 1 3 ≠ 0
  hp0 : cPathP0 s ≠ 0
  hp1 : cPathP1 s ≠ 0
  hp2 : cPathP2 s ≠ 0
  hp3 : cPathP3 s ≠ 0
  hp4 : cPathP4 s ≠ 0
  hp5 : cPathP5 s ≠ 0

/-- The actual selected-C path domain supplies the polynomial chart facts. -/
theorem cPathChart_of_pathsRegular (s : FourSimplex.State (Fin 4 → K))
    (h : FourSimplex.PathsRegular selectedC
      (fun q ↦ CRegular q.1 q.2.1 q.2.2.1 q.2.2.2) s) : CPathChart s := by
  simp [FourSimplex.PathsRegular, FourSimplex.stepA, FourSimplex.stepB,
    FourSimplex.stepC, FourSimplex.stepD, FourSimplex.stepE, onQuadruple, readQuadruple,
    selectedC, CRegular, cU, cV, cW, cR, cDenom, Function.update] at h
  rcases h with ⟨hA, hB, hC, hD, hE, hE', hD', hC', hB', hA'⟩
  refine ⟨hA.1, hA.2.1, hB.1, hB.2.1, hC.1, hD.1, hD.2.1.1, hE.2.1.1,
    hE.1.1.1.1, hE.1.1.1.2.1, hE.1.1.1.2.2, hA.2.2, ?_, ?_, ?_, hE'.2.2, ?_⟩
  · have hp := hB.2.2
    field_simp [hA.1] at hp
    simpa [cPathP1, mul_assoc, mul_comm, mul_left_comm] using hp
  · simpa [cPathP2, cPathP0, mul_assoc] using hC.2.2
  · have hp := hD.2.2
    field_simp [hA.1] at hp
    simpa [cPathP3, cPathP1, mul_add, add_mul, add_assoc, add_comm, add_left_comm,
      mul_assoc, mul_comm, mul_left_comm] using hp
  · have hp := hD'.2.2
    field_simp [hD.2.1.1] at hp
    simpa [cPathP5, mul_assoc, mul_comm, mul_left_comm] using hp

end IntegrableSystems.Simplex.TrackT.LocalTetrahedron3x3.Selected
