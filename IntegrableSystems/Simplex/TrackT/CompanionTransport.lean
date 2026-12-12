module

public import IntegrableSystems.Simplex.TrackT.SecondCompanionEntwining

/-!
# Companion transport of nonconstant entwining quadruples

Each of the four base maps is explicit. The two transports assume only
exact total companion relations at the positions actually changed.
-/

@[expose] public section

namespace IntegrableSystems.Simplex.TrackT.CompanionTransport

open RefactorizationPrinciple EntwiningTetrahedron EntwiningCompanions

variable {X : Type*}

/-- Transport the first three entries of any entwining quadruple to third companions. -/
theorem third_transport (T₁ T₂ T₃ T₄ C₁ C₂ C₃ : Triple X → Triple X)
    (he : Entwining T₁ T₂ T₃ T₄) (h₁ : Companion3 T₁ C₁)
    (h₂ : Companion3 T₂ C₂) (h₃ : Companion3 T₃ C₃) : Entwining C₁ C₂ C₃ T₄ := by
  intro s
  let a := C₁ (s 0, s 1, s 2)
  let b := C₂ (a.1, s 3, s 4)
  let c := C₃ (a.2.1, b.2.1, s 5)
  let d := T₄ (a.2.2, b.2.2, c.2.2)
  let e := T₄ (s 2, s 4, s 5)
  let f := T₃ (s 1, s 3, d.2.2)
  let g := T₂ (s 0, f.2.1, d.2.1)
  let h := T₁ (g.1, f.1, d.1)
  have ha : T₁ (s 0, s 1, a.2.2) = (a.1, a.2.1, s 2) :=
    ThirdCompanionEntwining.recover T₁ C₁ h₁ _ _ _
  have hb : T₂ (a.1, s 3, b.2.2) = (b.1, b.2.1, s 4) :=
    ThirdCompanionEntwining.recover T₂ C₂ h₂ _ _ _
  have hc : T₃ (a.2.1, b.2.1, c.2.2) = (c.1, c.2.1, s 5) :=
    ThirdCompanionEntwining.recover T₃ C₃ h₃ _ _ _
  have hs := he ![s 0, s 1, a.2.2, s 3, b.2.2, c.2.2]
  have hcoords : ![b.1, c.1, e.1, c.2.1, e.2.1, e.2.2] =
      ![h.1, h.2.1, h.2.2, g.2.1, g.2.2, f.2.2] := by
    funext i
    have hsi := congrArg (fun q : State X ↦ q i) hs
    fin_cases i <;>
      simpa [EntwiningTetrahedron.leftPath, EntwiningTetrahedron.rightPath,
        step₁₂₃, step₁₂₄, step₁₃₄, step₂₃₄, onTriple, readTriple, Function.update,
        ha, hb, hc, d, e, f, g, h] using hsi
  have he0 : b.1 = h.1 := congrArg (fun q : State X ↦ q 0) hcoords
  have he1 : c.1 = h.2.1 := congrArg (fun q : State X ↦ q 1) hcoords
  have he2 : e.1 = h.2.2 := congrArg (fun q : State X ↦ q 2) hcoords
  have he3 : c.2.1 = g.2.1 := congrArg (fun q : State X ↦ q 3) hcoords
  have he4 : e.2.1 = g.2.2 := congrArg (fun q : State X ↦ q 4) hcoords
  have he5 : e.2.2 = f.2.2 := congrArg (fun q : State X ↦ q 5) hcoords
  have hf : C₃ (s 1, s 3, e.2.2) = (f.1, f.2.1, d.2.2) := by
    rw [he5]
    exact ThirdCompanionEntwining.evaluate T₃ C₃ h₃ _ _ _
  have hg : C₂ (s 0, f.2.1, e.2.1) = (g.1, g.2.1, d.2.1) := by
    rw [he4]
    exact ThirdCompanionEntwining.evaluate T₂ C₂ h₂ _ _ _
  have hh : C₁ (g.1, f.1, e.1) = (h.1, h.2.1, d.1) := by
    rw [he2]
    exact ThirdCompanionEntwining.evaluate T₁ C₁ h₁ _ _ _
  funext i
  fin_cases i <;>
    simp [EntwiningTetrahedron.leftPath, EntwiningTetrahedron.rightPath,
      step₁₂₃, step₁₂₄, step₁₃₄, step₂₃₄, onTriple, readTriple, Function.update,
      show C₁ (s 0, s 1, s 2) = a from rfl,
      show C₂ (a.1, s 3, s 4) = b from rfl,
      show C₃ (a.2.1, b.2.1, s 5) = c from rfl,
      show T₄ (a.2.2, b.2.2, c.2.2) = d from rfl,
      show T₄ (s 2, s 4, s 5) = e from rfl,
      hf, hg, hh, he0, he1, he3]

/-- Transport positions one/two to second companions and position four to a third companion. -/
theorem second_transport (T₁ T₂ T₃ T₄ B₁ B₂ C₄ : Triple X → Triple X)
    (he : Entwining T₁ T₂ T₃ T₄) (h₁ : Companion2 T₁ B₁)
    (h₂ : Companion2 T₂ B₂) (h₄ : Companion3 T₄ C₄) : Entwining B₁ B₂ T₃ C₄ := by
  intro s
  let a := B₁ (s 0, s 1, s 2)
  let b := B₂ (a.1, s 3, s 4)
  let c := C₄ (s 2, s 4, s 5)
  let d := T₃ (s 1, s 3, c.2.2)
  let e := T₃ (a.2.1, b.2.1, s 5)
  let f := T₄ (a.2.2, b.2.2, d.2.2)
  let g := T₂ (s 0, e.2.1, c.2.1)
  let h := T₁ (g.1, e.1, c.1)
  have ha : T₁ (s 0, a.2.1, s 2) = (a.1, s 1, a.2.2) :=
    SecondCompanionEntwining.recover T₁ B₁ h₁ _ _ _
  have hb : T₂ (a.1, b.2.1, s 4) = (b.1, s 3, b.2.2) :=
    SecondCompanionEntwining.recover T₂ B₂ h₂ _ _ _
  have hc : T₄ (s 2, s 4, c.2.2) = (c.1, c.2.1, s 5) :=
    ThirdCompanionEntwining.recover T₄ C₄ h₄ _ _ _
  have hs := he ![s 0, a.2.1, s 2, b.2.1, s 4, c.2.2]
  have hcoords : ![b.1, d.1, f.1, d.2.1, f.2.1, f.2.2] =
      ![h.1, h.2.1, h.2.2, g.2.1, g.2.2, e.2.2] := by
    funext i
    have hsi := congrArg (fun q : State X ↦ q i) hs
    fin_cases i <;>
      simpa [EntwiningTetrahedron.leftPath, EntwiningTetrahedron.rightPath,
        step₁₂₃, step₁₂₄, step₁₃₄, step₂₃₄, onTriple, readTriple, Function.update,
        ha, hb, hc, d, e, f, g, h] using hsi
  have he0 : b.1 = h.1 := congrArg (fun q : State X ↦ q 0) hcoords
  have he1 : d.1 = h.2.1 := congrArg (fun q : State X ↦ q 1) hcoords
  have he2 : f.1 = h.2.2 := congrArg (fun q : State X ↦ q 2) hcoords
  have he3 : d.2.1 = g.2.1 := congrArg (fun q : State X ↦ q 3) hcoords
  have he4 : f.2.1 = g.2.2 := congrArg (fun q : State X ↦ q 4) hcoords
  have he5 : f.2.2 = e.2.2 := congrArg (fun q : State X ↦ q 5) hcoords
  have hf : C₄ (a.2.2, b.2.2, e.2.2) = (f.1, f.2.1, d.2.2) := by
    rw [← he5]
    exact ThirdCompanionEntwining.evaluate T₄ C₄ h₄ _ _ _
  have hg : B₂ (s 0, d.2.1, c.2.1) = (g.1, e.2.1, g.2.2) := by
    rw [he3]
    exact SecondCompanionEntwining.evaluate T₂ B₂ h₂ _ _ _
  have hh : B₁ (g.1, d.1, c.1) = (h.1, e.1, h.2.2) := by
    rw [he1]
    exact SecondCompanionEntwining.evaluate T₁ B₁ h₁ _ _ _
  funext i
  fin_cases i <;>
    simp [EntwiningTetrahedron.leftPath, EntwiningTetrahedron.rightPath,
      step₁₂₃, step₁₂₄, step₁₃₄, step₂₃₄, onTriple, readTriple, Function.update,
      show B₁ (s 0, s 1, s 2) = a from rfl,
      show B₂ (a.1, s 3, s 4) = b from rfl,
      show C₄ (s 2, s 4, s 5) = c from rfl,
      show T₃ (s 1, s 3, c.2.2) = d from rfl,
      show T₃ (a.2.1, b.2.1, s 5) = e from rfl,
      hf, hg, hh, he0, he2, he4]

end IntegrableSystems.Simplex.TrackT.CompanionTransport
