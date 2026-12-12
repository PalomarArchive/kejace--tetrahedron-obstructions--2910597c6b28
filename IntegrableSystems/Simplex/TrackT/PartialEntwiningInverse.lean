module

public import IntegrableSystems.Simplex.TrackT.PartialInversePaths

/-!
# Partial inverse entwining at the common forward endpoint

The exact path-domain bridge transports both charts and endpoints.
Inverse equations are stated at the common forward endpoint, not at the
original guarded input. The final specialization retains Appendix A's
literal `enn7` quadruple `(J,J,C,C)` inverse to `(A,A,L,L)`.
-/

@[expose] public section

namespace IntegrableSystems.Simplex.TrackT.PartialEntwiningInverse

open RefactorizationPrinciple PartialCompanionSeven PartialInversePaths

variable {X : Type*}

/-- Two charted forward paths have a common endpoint exactly when both inverse paths return. -/
theorem common_endpoint_iff (F I : Maps X) (D E : Charts X)
    (hI : ∀ n, PartialInverse (F n) (I n) (D n) (E n)) (s t : State X) :
    ((LeftDomain F D s ∧ EntwiningTetrahedron.leftPath (F 0) (F 1) (F 2) (F 3) s = t) ∧
      (RightDomain F D s ∧ EntwiningTetrahedron.rightPath (F 0) (F 1) (F 2) (F 3) s = t)) ↔
    ((LeftDomain I E t ∧ EntwiningTetrahedron.leftPath (I 0) (I 1) (I 2) (I 3) t = s) ∧
      (RightDomain I E t ∧ EntwiningTetrahedron.rightPath (I 0) (I 1) (I 2) (I 3) t = s)) := by
  rw [left_graph_inverse_iff F I D E hI s t, right_graph_inverse_iff F I D E hI s t]
  exact and_comm

/-- Charted inverse entwining holds at a specified common forward endpoint. -/
theorem entwining_at_endpoint (F I : Maps X) (D E : Charts X)
    (hI : ∀ n, PartialInverse (F n) (I n) (D n) (E n)) (s t : State X)
    (hL : LeftDomain F D s) (hR : RightDomain F D s)
    (hLt : EntwiningTetrahedron.leftPath (F 0) (F 1) (F 2) (F 3) s = t)
    (hRt : EntwiningTetrahedron.rightPath (F 0) (F 1) (F 2) (F 3) s = t) :
    EntwiningTetrahedron.leftPath (I 0) (I 1) (I 2) (I 3) t =
      EntwiningTetrahedron.rightPath (I 0) (I 1) (I 2) (I 3) t ∧
      LeftDomain I E t ∧ RightDomain I E t := by
  obtain ⟨hl, hr⟩ := (common_endpoint_iff F I D E hI s t).mp ⟨⟨hL, hLt⟩, ⟨hR, hRt⟩⟩
  exact ⟨hl.2.trans hr.2.symm, hl.1, hr.1⟩

/-- The general pair of actual path domains is exactly the mixed en7 chronological chart predicate. -/
theorem seven_domains_iff (A L : Triple X → Triple X) (DA DL : Triple X → Prop)
    (s : State X) :
    (LeftDomain ![A, A, L, L] ![DA, DA, DL, DL] s ∧
      RightDomain ![A, A, L, L] ![DA, DA, DL, DL] s) ↔
      PartialCompanionSeven.ActualCharts A L DA DL s := by
  constructor
  · rintro ⟨hl, hr⟩ i
    fin_cases i
    · exact ⟨hl.1, hr.1⟩
    · exact ⟨hl.2.1, hr.2.1⟩
    · exact ⟨hl.2.2.1, hr.2.2.1⟩
    · exact ⟨hl.2.2.2, hr.2.2.2⟩
  · intro h
    exact ⟨⟨(h 0).1, (h 1).1, (h 2).1, (h 3).1⟩,
      ⟨(h 0).2, (h 1).2, (h 2).2, (h 3).2⟩⟩

variable {T A L J C : Triple X → Triple X} {DT DA DL DJ DC : Triple X → Prop}

/-- Both literal enn7 paths at the forward en7 endpoint return to its guarded input, in charts. -/
theorem enn7_endpoint_certificate
    (hA : PartialCompanion1 T A DT DA) (hL : PartialInverseThird T L DT DL)
    (hJ : PartialInverse A J DA DJ) (hC : PartialInverse L C DL DC)
    (s : State X) (hGuard : PartialCompanionSeven.Guard T A L DT DA DL s)
    (hTE : RefactorizationPrinciple.leftPath T (PartialCompanionSeven.seed A L s) =
      RefactorizationPrinciple.rightPath T (PartialCompanionSeven.seed A L s)) :
    let t := EntwiningTetrahedron.leftPath A A L L s
    EntwiningTetrahedron.leftPath J J C C t = s ∧
      EntwiningTetrahedron.rightPath J J C C t = s ∧
      PartialCompanionSeven.ActualCharts J C DJ DC t := by
  let t := EntwiningTetrahedron.leftPath A A L L s
  have hDom := (seven_domains_iff A L DA DL s).mpr
    (PartialCompanionSeven.actualCharts hA hL s hGuard hTE)
  have he := PartialCompanionSeven.entwining hA hL s hGuard hTE
  have hInv : ∀ n : Fin 4,
      PartialInverse (![A, A, L, L] n) (![J, J, C, C] n)
        (![DA, DA, DL, DL] n) (![DJ, DJ, DC, DC] n) := by
    intro n
    fin_cases n
    · exact hJ
    · exact hJ
    · exact hC
    · exact hC
  have h := (common_endpoint_iff ![A, A, L, L] ![J, J, C, C]
    ![DA, DA, DL, DL] ![DJ, DJ, DC, DC] hInv s t).mp
      ⟨⟨hDom.1, rfl⟩, ⟨hDom.2, he.symm⟩⟩
  exact ⟨h.1.2, h.2.2, (seven_domains_iff J C DJ DC t).mp ⟨h.1.1, h.2.1⟩⟩

/-- Source Appendix A enn7 holds with all eight actual charts at the common forward endpoint. -/
theorem enn7_at_endpoint
    (hA : PartialCompanion1 T A DT DA) (hL : PartialInverseThird T L DT DL)
    (hJ : PartialInverse A J DA DJ) (hC : PartialInverse L C DL DC)
    (s : State X) (hGuard : PartialCompanionSeven.Guard T A L DT DA DL s)
    (hTE : RefactorizationPrinciple.leftPath T (PartialCompanionSeven.seed A L s) =
      RefactorizationPrinciple.rightPath T (PartialCompanionSeven.seed A L s)) :
    let t := EntwiningTetrahedron.leftPath A A L L s
    EntwiningTetrahedron.leftPath J J C C t = EntwiningTetrahedron.rightPath J J C C t ∧
      PartialCompanionSeven.ActualCharts J C DJ DC t := by
  obtain ⟨hl, hr, hDom⟩ := enn7_endpoint_certificate hA hL hJ hC s hGuard hTE
  exact ⟨hl.trans hr.symm, hDom⟩

end IntegrableSystems.Simplex.TrackT.PartialEntwiningInverse
