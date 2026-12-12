module

public import IntegrableSystems.Simplex.TrackT.FirstCompanionEntwining

/-!
# Mixed equations involving the second companion

The carrier is arbitrary. Source §4 `en3` uses only total second and
third companions; reflection gives `en4` with first and second companions.
All graph equivalences and inverses used in a statement are explicit.
-/

@[expose] public section

namespace IntegrableSystems.Simplex.TrackT.SecondCompanionEntwining

open RefactorizationPrinciple GroupTetrahedronMaps EntwiningTetrahedron EntwiningCompanions

variable {X : Type*}

/-- Recover the second input from the second output using a total second companion. -/
theorem recover (T C : Triple X → Triple X) (hC : Companion2 T C) (x v z : X) :
    T (x, (C (x, v, z)).2.1, z) = ((C (x, v, z)).1, v, (C (x, v, z)).2.2) :=
  (hC _ _ _ _ _ _).mpr rfl

/-- Feed the second output to the companion and recover the original second input. -/
theorem evaluate (T C : Triple X → Triple X) (hC : Companion2 T C) (x y z : X) :
    C (x, (T (x, y, z)).2.1, z) = ((T (x, y, z)).1, y, (T (x, y, z)).2.2) :=
  (hC _ _ _ _ _ _).mp rfl

/-- Source `en3`, with exactly a total second and third companion. -/
theorem en3 (T B C : Triple X → Triple X) (hT : IsTetrahedronMap T)
    (hB : Companion2 T B) (hC : Companion3 T C) : Entwining B B T C := by
  intro s
  let a := B (s 0, s 1, s 2)
  let b := B (a.1, s 3, s 4)
  let c := C (s 2, s 4, s 5)
  let d := T (s 1, s 3, c.2.2)
  let e := T (a.2.1, b.2.1, s 5)
  let f := T (a.2.2, b.2.2, d.2.2)
  let g := T (s 0, e.2.1, c.2.1)
  let h := T (g.1, e.1, c.1)
  have ha : T (s 0, a.2.1, s 2) = (a.1, s 1, a.2.2) := recover T B hB _ _ _
  have hb : T (a.1, b.2.1, s 4) = (b.1, s 3, b.2.2) := recover T B hB _ _ _
  have hc : T (s 2, s 4, c.2.2) = (c.1, c.2.1, s 5) :=
    ThirdCompanionEntwining.recover T C hC _ _ _
  have hs := hT ![s 0, a.2.1, s 2, b.2.1, s 4, c.2.2]
  have he : ![b.1, d.1, f.1, d.2.1, f.2.1, f.2.2] =
      ![h.1, h.2.1, h.2.2, g.2.1, g.2.2, e.2.2] := by
    funext i
    have hsi := congrArg (fun q : State X ↦ q i) hs
    fin_cases i <;>
      simpa [RefactorizationPrinciple.leftPath, RefactorizationPrinciple.rightPath,
        step₁₂₃, step₁₂₄, step₁₃₄, step₂₃₄, onTriple, readTriple, Function.update,
        ha, hb, hc, d, e, f, g, h] using hsi
  have he0 : b.1 = h.1 := congrArg (fun q : State X ↦ q 0) he
  have he1 : d.1 = h.2.1 := congrArg (fun q : State X ↦ q 1) he
  have he2 : f.1 = h.2.2 := congrArg (fun q : State X ↦ q 2) he
  have he3 : d.2.1 = g.2.1 := congrArg (fun q : State X ↦ q 3) he
  have he4 : f.2.1 = g.2.2 := congrArg (fun q : State X ↦ q 4) he
  have he5 : f.2.2 = e.2.2 := congrArg (fun q : State X ↦ q 5) he
  have hf : C (a.2.2, b.2.2, e.2.2) = (f.1, f.2.1, d.2.2) := by
    rw [← he5]
    exact ThirdCompanionEntwining.evaluate T C hC _ _ _
  have hg : B (s 0, d.2.1, c.2.1) = (g.1, e.2.1, g.2.2) := by
    rw [he3]
    exact evaluate T B hB _ _ _
  have hh : B (g.1, d.1, c.1) = (h.1, e.1, h.2.2) := by
    rw [he1]
    exact evaluate T B hB _ _ _
  funext i
  fin_cases i <;>
    simp [EntwiningTetrahedron.leftPath, EntwiningTetrahedron.rightPath,
      step₁₂₃, step₁₂₄, step₁₃₄, step₂₃₄, onTriple, readTriple, Function.update,
      show B (s 0, s 1, s 2) = a from rfl,
      show B (a.1, s 3, s 4) = b from rfl,
      show C (s 2, s 4, s 5) = c from rfl,
      show T (s 1, s 3, c.2.2) = d from rfl,
      show T (a.2.1, b.2.1, s 5) = e from rfl,
      hf, hg, hh, he0, he2, he4]

private theorem reverseTriple_eq_iff (q : Triple X) (x y z : X) :
    FirstCompanionEntwining.reverseTriple q = (x, y, z) ↔ q = (z, y, x) := by
  rcases q with ⟨a, b, c⟩
  simp only [FirstCompanionEntwining.reverseTriple, Prod.mk.injEq]
  constructor <;> rintro ⟨hc, hb, ha⟩ <;> exact ⟨ha, hb, hc⟩

/-- Local coordinate reversal preserves the second-companion graph relation. -/
theorem second_reflect (T B : Triple X → Triple X) (hB : Companion2 T B) :
    Companion2 (FirstCompanionEntwining.reflect T) (FirstCompanionEntwining.reflect B) := by
  intro x y z u v w
  change FirstCompanionEntwining.reverseTriple (T (z, y, x)) = (u, v, w) ↔
    FirstCompanionEntwining.reverseTriple (B (z, v, x)) = (u, y, w)
  rw [reverseTriple_eq_iff, reverseTriple_eq_iff]
  exact hB z y x w v u

/-- Source `en4`, with exactly a total first and second companion. -/
theorem en4 (T A B : Triple X → Triple X) (hT : IsTetrahedronMap T)
    (hA : Companion1 T A) (hB : Companion2 T B) : Entwining A T B B := by
  have he := en3 (FirstCompanionEntwining.reflect T) (FirstCompanionEntwining.reflect B)
    (FirstCompanionEntwining.reflect A) (FirstCompanionEntwining.reflect_tetrahedron T hT)
    (second_reflect T B hB) (FirstCompanionEntwining.third_of_first T A hA)
  simpa only [FirstCompanionEntwining.reflect_reflect] using
    FirstCompanionEntwining.reflect_entwining _ _ _ _ he

/-- The inverse of source `en3` is labelled `enn5` in its Appendix A. -/
theorem en3_inverse_enn5 (T B C I J K : Triple X → Triple X)
    (hT : IsTetrahedronMap T) (hB : Companion2 T B) (hC : Companion3 T C)
    (hi : Inverse T I) (hj : Inverse B J) (hk : Inverse C K) : Entwining J J I K :=
  EntwiningInverse.entwining_inverse B B T C J J I K hj hj hi hk (en3 T B C hT hB hC)

/-- The inverse of source `en4` is labelled `enn6` in its Appendix A. -/
theorem en4_inverse_enn6 (T A B I J K : Triple X → Triple X)
    (hT : IsTetrahedronMap T) (hA : Companion1 T A) (hB : Companion2 T B)
    (hi : Inverse T I) (hj : Inverse A J) (hk : Inverse B K) : Entwining J I K K :=
  EntwiningInverse.entwining_inverse A T B B J I K K hj hi hk hk (en4 T A B hT hA hB)

end IntegrableSystems.Simplex.TrackT.SecondCompanionEntwining
