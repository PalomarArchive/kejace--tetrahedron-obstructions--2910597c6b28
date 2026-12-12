module

public import IntegrableSystems.Simplex.TrackT.HirotaInverseEquations
public import IntegrableSystems.Simplex.TrackT.HirotaGuardCharacterization
public import IntegrableSystems.Simplex.TrackT.HirotaSevenGuardCharacterization

/-!
# Literal inverse Hirota equations on their actual call charts

These final field-specialized wrappers combine the exact seed-guard
characterizations with the already proved inverse prefix/chart transport.
They use only the eight actual local-call charts of each inverse equation.
-/

@[expose] public section

namespace IntegrableSystems.Simplex.TrackT.HirotaInverseActualDomains

open RefactorizationPrinciple HirotaCompanionCharts HirotaInverseEquations

variable {K : Type*} [Field K]

/-- The first inverse equation's eight actual charts are exactly its former seed guard. -/
theorem enn1_guard_iff (s : State K) :
    HirotaFirstCompanionEntwining.Guard s ↔ Enn1Charts s :=
  (HirotaGuardCharacterization.first_guard_iff_actualCharts s).trans
    (enn1_charts_iff s).symm

/-- The second inverse equation's eight actual charts are exactly its former seed guard. -/
theorem enn2_guard_iff (s : State K) :
    HirotaThirdCompanionEntwining.Guard s ↔ Enn2Charts s :=
  (HirotaGuardCharacterization.third_guard_iff_actualCharts s).trans
    (enn2_charts_iff s).symm

/-- The seventh inverse equation's eight actual charts are exactly its former seed guard. -/
theorem enn7_guard_iff (s : State K) :
    HirotaCompanionSeven.Guard s ↔ Enn7Charts s :=
  (HirotaSevenGuardCharacterization.guard_iff_actualCharts s).trans
    (enn7_charts_iff s).symm

/-- Source `enn1` holds under only its eight actual local-call chart memberships. -/
theorem enn1_of_actualCharts (s : State K) (h : Enn1Charts s) :
    EntwiningTetrahedron.leftPath originalInverse firstInverse firstInverse firstInverse s =
      EntwiningTetrahedron.rightPath originalInverse firstInverse firstInverse firstInverse s :=
  enn1 s ((enn1_guard_iff s).mpr h)

/-- Source `enn2` holds under only its eight actual local-call chart memberships. -/
theorem enn2_of_actualCharts (s : State K) (h : Enn2Charts s) :
    EntwiningTetrahedron.leftPath thirdInverse thirdInverse thirdInverse originalInverse s =
      EntwiningTetrahedron.rightPath thirdInverse thirdInverse thirdInverse originalInverse s :=
  enn2 s ((enn2_guard_iff s).mpr h)

/-- Source `enn7` holds under only its eight actual local-call chart memberships. -/
theorem enn7_of_actualCharts (s : State K) (h : Enn7Charts s) :
    EntwiningTetrahedron.leftPath firstInverse firstInverse third third s =
      EntwiningTetrahedron.rightPath firstInverse firstInverse third third s :=
  enn7 s ((enn7_guard_iff s).mpr h)

end IntegrableSystems.Simplex.TrackT.HirotaInverseActualDomains
