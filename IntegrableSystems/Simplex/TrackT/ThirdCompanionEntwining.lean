module

public import IntegrableSystems.Simplex.TrackT.EntwiningCompanions

/-!
# A third companion suffices for one entwining tetrahedron equation

This proves the arbitrary-set version of Kassotakis, arXiv:2410.06888,
§4, equation `en2`, using only the exact total third-companion relation.
No inverse map or first/second companion is assumed.
-/

@[expose] public section

namespace IntegrableSystems.Simplex.TrackT.ThirdCompanionEntwining

open RefactorizationPrinciple GroupTetrahedronMaps EntwiningTetrahedron EntwiningCompanions

variable {X : Type*}

/-- Recover the third input from the third output using the exact companion graph. -/
theorem recover (T C : Triple X → Triple X) (hC : Companion3 T C) (x y w : X) :
    T (x, y, (C (x, y, w)).2.2) = ((C (x, y, w)).1, (C (x, y, w)).2.1, w) :=
  (hC _ _ _ _ _ _).mpr rfl

/-- Feed the third output to the companion and recover the original third input. -/
theorem evaluate (T C : Triple X → Triple X) (hC : Companion3 T C) (x y z : X) :
    C (x, y, (T (x, y, z)).2.2) = ((T (x, y, z)).1, (T (x, y, z)).2.1, z) :=
  (hC _ _ _ _ _ _).mp rfl

/-- Source `en2` follows from a tetrahedron map and its total third companion alone. -/
theorem entwining (T C : Triple X → Triple X)
    (hT : IsTetrahedronMap T) (hC : Companion3 T C) : Entwining C C C T := by
  intro s
  let a := C (s 0, s 1, s 2)
  let b := C (a.1, s 3, s 4)
  let c := C (a.2.1, b.2.1, s 5)
  let d := T (a.2.2, b.2.2, c.2.2)
  let e := T (s 2, s 4, s 5)
  let f := T (s 1, s 3, d.2.2)
  let g := T (s 0, f.2.1, d.2.1)
  let h := T (g.1, f.1, d.1)
  have ha : T (s 0, s 1, a.2.2) = (a.1, a.2.1, s 2) := recover T C hC _ _ _
  have hb : T (a.1, s 3, b.2.2) = (b.1, b.2.1, s 4) := recover T C hC _ _ _
  have hc : T (a.2.1, b.2.1, c.2.2) = (c.1, c.2.1, s 5) := recover T C hC _ _ _
  have hs := hT ![s 0, s 1, a.2.2, s 3, b.2.2, c.2.2]
  have he : ![b.1, c.1, e.1, c.2.1, e.2.1, e.2.2] =
      ![h.1, h.2.1, h.2.2, g.2.1, g.2.2, f.2.2] := by
    funext i
    have hsi := congrArg (fun q : State X ↦ q i) hs
    fin_cases i <;>
      simpa [RefactorizationPrinciple.leftPath, RefactorizationPrinciple.rightPath,
        step₁₂₃, step₁₂₄, step₁₃₄, step₂₃₄, onTriple, readTriple, Function.update,
        ha, hb, hc, d, e, f, g, h] using hsi
  have he0 : b.1 = h.1 := congrArg (fun q : State X ↦ q 0) he
  have he1 : c.1 = h.2.1 := congrArg (fun q : State X ↦ q 1) he
  have he2 : e.1 = h.2.2 := congrArg (fun q : State X ↦ q 2) he
  have he3 : c.2.1 = g.2.1 := congrArg (fun q : State X ↦ q 3) he
  have he4 : e.2.1 = g.2.2 := congrArg (fun q : State X ↦ q 4) he
  have he5 : e.2.2 = f.2.2 := congrArg (fun q : State X ↦ q 5) he
  have hf : C (s 1, s 3, e.2.2) = (f.1, f.2.1, d.2.2) := by
    rw [he5]
    exact evaluate T C hC _ _ _
  have hg : C (s 0, f.2.1, e.2.1) = (g.1, g.2.1, d.2.1) := by
    rw [he4]
    exact evaluate T C hC _ _ _
  have hh : C (g.1, f.1, e.1) = (h.1, h.2.1, d.1) := by
    rw [he2]
    exact evaluate T C hC _ _ _
  funext i
  fin_cases i <;>
    simp [EntwiningTetrahedron.leftPath, EntwiningTetrahedron.rightPath,
      step₁₂₃, step₁₂₄, step₁₃₄, step₂₃₄, onTriple, readTriple, Function.update,
      show C (s 0, s 1, s 2) = a from rfl,
      show C (a.1, s 3, s 4) = b from rfl,
      show C (a.2.1, b.2.1, s 5) = c from rfl,
      show T (a.2.2, b.2.2, c.2.2) = d from rfl,
      show T (s 2, s 4, s 5) = e from rfl,
      hf, hg, hh, he0, he1, he3]

end IntegrableSystems.Simplex.TrackT.ThirdCompanionEntwining
