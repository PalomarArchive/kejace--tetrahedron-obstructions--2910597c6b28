module

public import IntegrableSystems.Simplex.TrackT.CompanionTransport
public import IntegrableSystems.Simplex.TrackT.CompanionSeven

/-!
# The remaining companion equations and the full fourteen-equation theorem

Kassotakis, arXiv:2410.06888, §4, Theorem 4.1 and Appendix A.
The carrier is arbitrary, and all companion and inverse availability
hypotheses are exact total graph equivalences. No rational extension
or existence of an unstated map is inferred.
-/

@[expose] public section

namespace IntegrableSystems.Simplex.TrackT.RemainingCompanionEquations

open GroupTetrahedronMaps EntwiningTetrahedron EntwiningCompanions

variable {X : Type*}

/-- The inverse of the second companion is a third companion of the first companion. -/
theorem third_of_first_inverse_second (T A B J : Triple X → Triple X)
    (hA : Companion1 T A) (hB : Companion2 T B) (hJ : Inverse B J) : Companion3 A J := by
  intro x y z u v w
  exact ((hA u y z x v w).symm.trans (hB u y z x v w)).trans
    (hJ (u, v, z) (x, y, w))

/-- The inverse of the third companion is a second companion of the first companion. -/
theorem second_of_first_inverse_third (T A C D : Triple X → Triple X)
    (hA : Companion1 T A) (hC : Companion3 T C) (hD : Inverse C D) : Companion2 A D := by
  intro x y z u v w
  exact ((hA u y z x v w).symm.trans (hC u y z x v w)).trans
    (hD (u, y, w) (x, v, z))

/-- Source `en5`, with the three companions and only the second companion's inverse. -/
theorem en5 (T A B C J : Triple X → Triple X) (hT : IsTetrahedronMap T)
    (hA : Companion1 T A) (hB : Companion2 T B) (hC : Companion3 T C)
    (hJ : Inverse B J) : Entwining C J J A :=
  CompanionTransport.third_transport T A A A C J J
    (FirstCompanionEntwining.entwining T A hT hA) hC
    (third_of_first_inverse_second T A B J hA hB hJ)
    (third_of_first_inverse_second T A B J hA hB hJ)

/-- Source `en6`, with the three companions and the second/third companion inverses. -/
theorem en6 (T A B C J D : Triple X → Triple X) (hT : IsTetrahedronMap T)
    (hA : Companion1 T A) (hB : Companion2 T B) (hC : Companion3 T C)
    (hJ : Inverse B J) (hD : Inverse C D) : Entwining B D A J :=
  CompanionTransport.second_transport T A A A B D J
    (FirstCompanionEntwining.entwining T A hT hA) hB
    (second_of_first_inverse_third T A C D hA hC hD)
    (third_of_first_inverse_second T A B J hA hB hJ)

/-- The inverse of `en5` is source Appendix A `enn3`; no inverse of `T` is used. -/
theorem en5_inverse_enn3 (T A B C I J D : Triple X → Triple X)
    (hT : IsTetrahedronMap T) (hA : Companion1 T A) (hB : Companion2 T B)
    (hC : Companion3 T C) (hI : Inverse A I) (hJ : Inverse B J) (hD : Inverse C D) :
    Entwining D B B I :=
  EntwiningInverse.entwining_inverse C J J A D B B I hD
    (EntwiningInverse.inverse_symm B J hJ) (EntwiningInverse.inverse_symm B J hJ) hI
    (en5 T A B C J hT hA hB hC hJ)

/-- The inverse of `en6` is source Appendix A `enn4`; no inverse of `T` is used. -/
theorem en6_inverse_enn4 (T A B C I J D : Triple X → Triple X)
    (hT : IsTetrahedronMap T) (hA : Companion1 T A) (hB : Companion2 T B)
    (hC : Companion3 T C) (hI : Inverse A I) (hJ : Inverse B J) (hD : Inverse C D) :
    Entwining J C I B :=
  EntwiningInverse.entwining_inverse B D A J J C I B hJ
    (EntwiningInverse.inverse_symm C D hD) hI (EntwiningInverse.inverse_symm B J hJ)
    (en6 T A B C J D hT hA hB hC hJ hD)

/-- All fourteen source equations; the appendix labels are retained literally. -/
structure Fourteen (T A B C I J K L : Triple X → Triple X) : Prop where
  en1 : Entwining T A A A
  en2 : Entwining C C C T
  en3 : Entwining B B T C
  en4 : Entwining A T B B
  en5 : Entwining C K K A
  en6 : Entwining B L A K
  en7 : Entwining A A L L
  enn1 : Entwining I J J J
  enn2 : Entwining L L L I
  enn3 : Entwining L B B J
  enn4 : Entwining K C J B
  enn5 : Entwining K K I L
  enn6 : Entwining J I K K
  enn7 : Entwining J J C C

/-- The full arbitrary-set form of source Theorem 4.1 with explicit total-map hypotheses. -/
theorem all_fourteen (T A B C I J K L : Triple X → Triple X)
    (hT : IsTetrahedronMap T) (hA : Companion1 T A) (hB : Companion2 T B)
    (hC : Companion3 T C) (hI : Inverse T I) (hJ : Inverse A J)
    (hK : Inverse B K) (hL : Inverse C L) : Fourteen T A B C I J K L where
  en1 := FirstCompanionEntwining.entwining T A hT hA
  en2 := ThirdCompanionEntwining.entwining T C hT hC
  en3 := SecondCompanionEntwining.en3 T B C hT hB hC
  en4 := SecondCompanionEntwining.en4 T A B hT hA hB
  en5 := en5 T A B C K hT hA hB hC hK
  en6 := en6 T A B C K L hT hA hB hC hK hL
  en7 := CompanionSeven.en7 T A C L hT hA hC hL
  enn1 := FirstCompanionEntwining.inverse_entwining T A I J hT hA hI hJ
  enn2 := EntwiningInverse.third_companion_enn2 T C I L hT hC hI hL
  enn3 := en5_inverse_enn3 T A B C J K L hT hA hB hC hJ hK hL
  enn4 := en6_inverse_enn4 T A B C J K L hT hA hB hC hJ hK hL
  enn5 := SecondCompanionEntwining.en3_inverse_enn5 T B C I K L hT hB hC hI hK hL
  enn6 := SecondCompanionEntwining.en4_inverse_enn6 T A B I J K hT hA hB hI hJ hK
  enn7 := CompanionSeven.en7_inverse_enn7 T A C L J hT hA hC hL hJ

end IntegrableSystems.Simplex.TrackT.RemainingCompanionEquations
