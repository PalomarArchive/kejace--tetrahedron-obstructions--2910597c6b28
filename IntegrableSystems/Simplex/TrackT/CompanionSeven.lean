module

public import IntegrableSystems.Simplex.TrackT.SecondCompanionEntwining

/-!
# The seventh companion entwining equation

Kassotakis, arXiv:2410.06888, §4 `en7`, uses the first companion and
the inverse of the third companion. The proof below needs only their
two exact graph relations, over an arbitrary carrier.
-/

@[expose] public section

namespace IntegrableSystems.Simplex.TrackT.CompanionSeven

open RefactorizationPrinciple GroupTetrahedronMaps EntwiningTetrahedron EntwiningCompanions

variable {X : Type*}

/-- The graph obtained by exchanging the first two input/output coordinates. -/
def InverseThird (T D : Triple X → Triple X) : Prop :=
  ∀ x y z u v w, T (x, y, z) = (u, v, w) ↔ D (u, v, z) = (x, y, w)

/-- A total inverse of a third companion supplies this complementary graph relation. -/
theorem inverseThird_of_companion (T C D : Triple X → Triple X)
    (hC : Companion3 T C) (hD : Inverse C D) : InverseThird T D := by
  intro x y z u v w
  exact (hC x y z u v w).trans (hD (x, y, w) (u, v, z))

/-- Recover the first two original inputs from an inverse-third-companion output. -/
theorem recover (T D : Triple X → Triple X) (hD : InverseThird T D) (u v z : X) :
    T ((D (u, v, z)).1, (D (u, v, z)).2.1, z) = (u, v, (D (u, v, z)).2.2) :=
  (hD _ _ _ _ _ _).mpr rfl

/-- Evaluate an inverse-third companion at the corresponding first two outputs. -/
theorem evaluate (T D : Triple X → Triple X) (hD : InverseThird T D) (x y z : X) :
    D ((T (x, y, z)).1, (T (x, y, z)).2.1, z) = (x, y, (T (x, y, z)).2.2) :=
  (hD _ _ _ _ _ _).mp rfl

private theorem first_recover (T A : Triple X → Triple X)
    (hA : Companion1 T A) (u y z : X) :
    T ((A (u, y, z)).1, y, z) = (u, (A (u, y, z)).2.1, (A (u, y, z)).2.2) :=
  (hA _ _ _ _ _ _).mpr rfl

private theorem first_evaluate (T A : Triple X → Triple X)
    (hA : Companion1 T A) (x y z : X) :
    A ((T (x, y, z)).1, y, z) = (x, (T (x, y, z)).2.1, (T (x, y, z)).2.2) :=
  (hA _ _ _ _ _ _).mp rfl

/-- The seventh equation follows from the two graph relations it actually uses. -/
theorem entwining (T A D : Triple X → Triple X) (hT : IsTetrahedronMap T)
    (hA : Companion1 T A) (hD : InverseThird T D) : Entwining A A D D := by
  intro s
  let a := D (s 2, s 4, s 5)
  let b := D (s 1, s 3, a.2.2)
  let c := A (s 0, b.2.1, a.2.1)
  let d := A (c.1, b.1, a.1)
  let e := T (d.2.1, c.2.1, s 5)
  let f := T (d.2.2, c.2.2, e.2.2)
  let g := T (d.1, s 3, s 4)
  let h := T (g.1, s 1, s 2)
  have ha : T (a.1, a.2.1, s 5) = (s 2, s 4, a.2.2) := recover T D hD _ _ _
  have hb : T (b.1, b.2.1, a.2.2) = (s 1, s 3, b.2.2) := recover T D hD _ _ _
  have hc : T (c.1, b.2.1, a.2.1) = (s 0, c.2.1, c.2.2) := first_recover T A hA _ _ _
  have hd : T (d.1, b.1, a.1) = (c.1, d.2.1, d.2.2) := first_recover T A hA _ _ _
  have hs := hT ![d.1, b.1, a.1, b.2.1, a.2.1, s 5]
  have he : ![s 0, e.1, f.1, e.2.1, f.2.1, f.2.2] =
      ![h.1, h.2.1, h.2.2, g.2.1, g.2.2, b.2.2] := by
    funext i
    have hsi := congrArg (fun q : State X ↦ q i) hs
    fin_cases i <;>
      simpa [RefactorizationPrinciple.leftPath, RefactorizationPrinciple.rightPath,
        step₁₂₃, step₁₂₄, step₁₃₄, step₂₃₄, onTriple, readTriple, Function.update,
        ha, hb, hc, hd, e, f, g, h] using hsi
  have he0 : s 0 = h.1 := congrArg (fun q : State X ↦ q 0) he
  have he1 : e.1 = h.2.1 := congrArg (fun q : State X ↦ q 1) he
  have he2 : f.1 = h.2.2 := congrArg (fun q : State X ↦ q 2) he
  have he3 : e.2.1 = g.2.1 := congrArg (fun q : State X ↦ q 3) he
  have he4 : f.2.1 = g.2.2 := congrArg (fun q : State X ↦ q 4) he
  have he5 : f.2.2 = b.2.2 := congrArg (fun q : State X ↦ q 5) he
  have hA1 : A (s 0, s 1, s 2) = (g.1, h.2.1, h.2.2) := by
    rw [he0]
    exact first_evaluate T A hA _ _ _
  have hA2 : A (g.1, s 3, s 4) = (d.1, g.2.1, g.2.2) := first_evaluate T A hA _ _ _
  have hD1 : D (h.2.1, g.2.1, s 5) = (d.2.1, c.2.1, e.2.2) := by
    rw [← he1, ← he3]
    exact evaluate T D hD _ _ _
  have hD2 : D (h.2.2, g.2.2, e.2.2) = (d.2.2, c.2.2, f.2.2) := by
    rw [← he2, ← he4]
    exact evaluate T D hD _ _ _
  funext i
  fin_cases i <;>
    simp [EntwiningTetrahedron.leftPath, EntwiningTetrahedron.rightPath,
      step₁₂₃, step₁₂₄, step₁₃₄, step₂₃₄, onTriple, readTriple, Function.update,
      show D (s 2, s 4, s 5) = a from rfl,
      show D (s 1, s 3, a.2.2) = b from rfl,
      show A (s 0, b.2.1, a.2.1) = c from rfl,
      show A (c.1, b.1, a.1) = d from rfl,
      hA1, hA2, hD1, hD2, he5]

/-- Source `en7` under only first/third companion availability and the third inverse. -/
theorem en7 (T A C D : Triple X → Triple X) (hT : IsTetrahedronMap T)
    (hA : Companion1 T A) (hC : Companion3 T C) (hD : Inverse C D) : Entwining A A D D :=
  entwining T A D hT hA (inverseThird_of_companion T C D hC hD)

/-- Source Appendix A `enn7`, additionally assuming the first companion's total inverse. -/
theorem en7_inverse_enn7 (T A C D J : Triple X → Triple X) (hT : IsTetrahedronMap T)
    (hA : Companion1 T A) (hC : Companion3 T C) (hD : Inverse C D)
    (hJ : Inverse A J) : Entwining J J C C :=
  EntwiningInverse.entwining_inverse A A D D J J C C hJ hJ
    (EntwiningInverse.inverse_symm C D hD) (EntwiningInverse.inverse_symm C D hD)
    (en7 T A C D hT hA hC hD)

end IntegrableSystems.Simplex.TrackT.CompanionSeven
