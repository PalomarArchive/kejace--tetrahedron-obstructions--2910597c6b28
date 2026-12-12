module

public import IntegrableSystems.Simplex.TrackT.EntwiningInverse

/-!
# A first companion suffices for one entwining tetrahedron equation

Reflecting the tetrahedron wiring exchanges the first and third local
coordinates and reverses the four placements. This transports the proved
third-companion theorem to source §4 `en1`, with only a total first companion.
-/

@[expose] public section

namespace IntegrableSystems.Simplex.TrackT.FirstCompanionEntwining

open RefactorizationPrinciple GroupTetrahedronMaps EntwiningTetrahedron EntwiningCompanions

variable {X : Type*}

/-- Reverse the local triple coordinates. -/
def reverseTriple (q : Triple X) : Triple X := (q.2.2, q.2.1, q.1)

/-- Conjugate a triple map by local coordinate reversal. -/
def reflect (T : Triple X → Triple X) : Triple X → Triple X :=
  reverseTriple ∘ T ∘ reverseTriple

private def reflectState (s : State X) : State X := ![s 5, s 4, s 2, s 3, s 1, s 0]

/-- Reflecting a triple map twice gives the original map. -/
theorem reflect_reflect (T : Triple X → Triple X) : reflect (reflect T) = T := by
  funext q
  rcases q with ⟨x, y, z⟩
  rfl

/-- Reflect all maps and reverse their placement order in an entwining equation. -/
theorem reflect_entwining (A B C D : Triple X → Triple X) (he : Entwining A B C D) :
    Entwining (reflect D) (reflect C) (reflect B) (reflect A) := by
  intro s
  have hl : EntwiningTetrahedron.leftPath (reflect D) (reflect C) (reflect B) (reflect A) s =
      reflectState (EntwiningTetrahedron.rightPath A B C D (reflectState s)) := by
    funext i
    fin_cases i <;>
      simp [EntwiningTetrahedron.leftPath, EntwiningTetrahedron.rightPath,
        step₁₂₃, step₁₂₄, step₁₃₄, step₂₃₄, onTriple, readTriple, Function.update,
        reflect, reverseTriple, reflectState]
  have hr : EntwiningTetrahedron.rightPath (reflect D) (reflect C) (reflect B) (reflect A) s =
      reflectState (EntwiningTetrahedron.leftPath A B C D (reflectState s)) := by
    funext i
    fin_cases i <;>
      simp [EntwiningTetrahedron.leftPath, EntwiningTetrahedron.rightPath,
        step₁₂₃, step₁₂₄, step₁₃₄, step₂₃₄, onTriple, readTriple, Function.update,
        reflect, reverseTriple, reflectState]
  rw [hl, hr, he (reflectState s)]

/-- Local coordinate reversal preserves the tetrahedron equation. -/
theorem reflect_tetrahedron (T : Triple X → Triple X) (hT : IsTetrahedronMap T) :
    IsTetrahedronMap (reflect T) :=
  (constant_iff _).mp (reflect_entwining T T T T ((constant_iff _).mpr hT))

private theorem reverseTriple_eq_iff (q : Triple X) (x y z : X) :
    reverseTriple q = (x, y, z) ↔ q = (z, y, x) := by
  rcases q with ⟨a, b, c⟩
  simp only [reverseTriple, Prod.mk.injEq]
  constructor <;> rintro ⟨hc, hb, ha⟩ <;> exact ⟨ha, hb, hc⟩

/-- A first companion becomes a third companion under coordinate reflection. -/
theorem third_of_first (T C : Triple X → Triple X) (hC : Companion1 T C) :
    Companion3 (reflect T) (reflect C) := by
  intro x y z u v w
  change reverseTriple (T (z, y, x)) = (u, v, w) ↔
    reverseTriple (C (w, y, x)) = (u, v, z)
  rw [reverseTriple_eq_iff, reverseTriple_eq_iff]
  exact hC z y x w v u

/-- Source §4 `en1` requires only a tetrahedron map and its total first companion. -/
theorem entwining (T C : Triple X → Triple X)
    (hT : IsTetrahedronMap T) (hC : Companion1 T C) : Entwining T C C C := by
  have he := ThirdCompanionEntwining.entwining (reflect T) (reflect C)
    (reflect_tetrahedron T hT) (third_of_first T C hC)
  simpa only [reflect_reflect] using
    reflect_entwining (reflect C) (reflect C) (reflect C) (reflect T) he

/-- Source Appendix A `enn1`, assuming only the first companion and the indicated inverses. -/
theorem inverse_entwining (T C I J : Triple X → Triple X)
    (hT : IsTetrahedronMap T) (hC : Companion1 T C)
    (hi : Inverse T I) (hj : Inverse C J) : Entwining I J J J :=
  EntwiningInverse.entwining_inverse T C C C I J J J hi hj hj hj (entwining T C hT hC)

end IntegrableSystems.Simplex.TrackT.FirstCompanionEntwining
