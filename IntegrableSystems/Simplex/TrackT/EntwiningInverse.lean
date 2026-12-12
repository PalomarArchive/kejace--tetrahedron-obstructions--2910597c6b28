module

public import IntegrableSystems.Simplex.TrackT.ThirdCompanionEntwining

/-!
# Inverse transport for total entwining maps

The carrier is arbitrary. Every inverse used below is a total map
with its exact graph equivalence. Inverting all four entries transports
any proved entwining equation to the corresponding inverse equation.
-/

@[expose] public section

namespace IntegrableSystems.Simplex.TrackT.EntwiningInverse

open RefactorizationPrinciple GroupTetrahedronMaps EntwiningTetrahedron EntwiningCompanions

variable {X : Type*}

/-- The exact inverse graph relation is symmetric. -/
theorem inverse_symm (T I : Triple X → Triple X) (h : Inverse T I) : Inverse I T := by
  intro p q
  exact (h q p).symm

/-- A total inverse cancels a supported update at three distinct coordinates. -/
theorem onTriple_inverse {ι : Type*} [DecidableEq ι]
    (T I : Triple X → Triple X) (h : Inverse T I) (i j k : ι)
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) (s : ι → X) :
    onTriple I i j k (onTriple T i j k s) = s := by
  have hi : I ∘ T = id := funext fun q ↦ (h q (T q)).mp rfl
  rw [← onTriple_comp I T i j k s hij hik hjk, hi]
  simp [onTriple, readTriple]

private theorem cancel_path (A B C D I J K L : Triple X → Triple X)
    (ha : Inverse A I) (hb : Inverse B J) (hc : Inverse C K) (hd : Inverse D L)
    (s : State X) :
    EntwiningTetrahedron.rightPath I J K L (EntwiningTetrahedron.leftPath A B C D s) = s := by
  unfold EntwiningTetrahedron.rightPath EntwiningTetrahedron.leftPath
  unfold step₁₂₃ step₁₂₄ step₁₃₄ step₂₃₄
  rw [onTriple_inverse D L hd 2 4 5 (by decide) (by decide) (by decide),
    onTriple_inverse C K hc 1 3 5 (by decide) (by decide) (by decide),
    onTriple_inverse B J hb 0 3 4 (by decide) (by decide) (by decide),
    onTriple_inverse A I ha 0 1 2 (by decide) (by decide) (by decide)]

/-- Invert all four entries of an entwining equation, assuming exactly those total inverses. -/
theorem entwining_inverse (A B C D I J K L : Triple X → Triple X)
    (ha : Inverse A I) (hb : Inverse B J) (hc : Inverse C K) (hd : Inverse D L)
    (he : Entwining A B C D) : Entwining I J K L := by
  intro s
  calc
    EntwiningTetrahedron.leftPath I J K L s = EntwiningTetrahedron.rightPath I J K L
        (EntwiningTetrahedron.leftPath A B C D (EntwiningTetrahedron.leftPath I J K L s)) :=
      (cancel_path A B C D I J K L ha hb hc hd _).symm
    _ = EntwiningTetrahedron.rightPath I J K L
        (EntwiningTetrahedron.rightPath A B C D (EntwiningTetrahedron.leftPath I J K L s)) :=
      congrArg (EntwiningTetrahedron.rightPath I J K L) (he _)
    _ = EntwiningTetrahedron.rightPath I J K L s :=
      congrArg (EntwiningTetrahedron.rightPath I J K L)
        (cancel_path I J K L A B C D (inverse_symm _ _ ha) (inverse_symm _ _ hb)
          (inverse_symm _ _ hc) (inverse_symm _ _ hd) s)

/-- The inverse of a total tetrahedron map is a tetrahedron map. -/
theorem tetrahedron_inverse (T I : Triple X → Triple X)
    (h : Inverse T I) (hT : IsTetrahedronMap T) : IsTetrahedronMap I :=
  (constant_iff I).mp (entwining_inverse T T T T I I I I h h h h ((constant_iff T).mpr hT))

/-- Inverting the original map and its third companion preserves the third-companion relation. -/
theorem companion3_inverse (T C I J : Triple X → Triple X)
    (hC : Companion3 T C) (hT : Inverse T I) (hJ : Inverse C J) : Companion3 I J := by
  intro x y z u v w
  exact ((hT (u, v, w) (x, y, z)).symm.trans (hC u v w x y z)).trans
    (hJ (u, v, z) (x, y, w))

/-- Source Appendix A `enn2`, with only the third companion and the two displayed inverses. -/
theorem third_companion_enn2 (T C I J : Triple X → Triple X)
    (hT : IsTetrahedronMap T) (hC : Companion3 T C)
    (hi : Inverse T I) (hj : Inverse C J) : Entwining J J J I :=
  entwining_inverse C C C T J J J I hj hj hj hi
    (ThirdCompanionEntwining.entwining T C hT hC)

end IntegrableSystems.Simplex.TrackT.EntwiningInverse
