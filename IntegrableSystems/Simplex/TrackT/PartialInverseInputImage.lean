module

public import IntegrableSystems.Simplex.TrackT.PartialEntwiningInverse

/-!
# A reconstructed inverse-input guard is exactly the forward endpoint image

Exact partial inverse graphs let one actual inverse path recover a source
state. Its complementary forward domain and pointwise equality give an
explicit guard at the inverse input. That guard is exactly membership in
the forward common-endpoint image, with a unique charted compatible
preimage. No equality of forward and inverse input charts is assumed.
-/

@[expose] public section

namespace IntegrableSystems.Simplex.TrackT.PartialInverseInputImage

open RefactorizationPrinciple PartialCompanionSeven PartialInversePaths

variable {X : Type*}

/-- Both actual domains and the pointwise equality at a specified input. -/
def CompatibleAt (F : Maps X) (D : Charts X) (s : State X) : Prop :=
  LeftDomain F D s ∧ RightDomain F D s ∧
    EntwiningTetrahedron.leftPath (F 0) (F 1) (F 2) (F 3) s =
      EntwiningTetrahedron.rightPath (F 0) (F 1) (F 2) (F 3) s

/-- The common forward endpoint image of the charted pointwise compatibility locus. -/
def ForwardImage (F : Maps X) (D : Charts X) (t : State X) : Prop :=
  ∃ s, CompatibleAt F D s ∧
    EntwiningTetrahedron.leftPath (F 0) (F 1) (F 2) (F 3) s = t

/-- The source candidate recovered by the actual inverse left path. -/
def recovered (I : Maps X) (t : State X) : State X :=
  EntwiningTetrahedron.leftPath (I 0) (I 1) (I 2) (I 3) t

/-- A guard at the inverse input, using the complementary forward path at its recovered source. -/
def InverseInputGuard (F I : Maps X) (D E : Charts X) (t : State X) : Prop :=
  LeftDomain I E t ∧ LeftDomain F D (recovered I t) ∧
    EntwiningTetrahedron.leftPath (F 0) (F 1) (F 2) (F 3) (recovered I t) =
      EntwiningTetrahedron.rightPath (F 0) (F 1) (F 2) (F 3) (recovered I t)

/-- The inverse-input guard recovers both forward domains and the exact forward endpoint. -/
theorem recovered_forward_certificate (F I : Maps X) (D E : Charts X)
    (hI : ∀ n, PartialInverse (F n) (I n) (D n) (E n)) (t : State X)
    (h : InverseInputGuard F I D E t) :
    CompatibleAt F D (recovered I t) ∧
      EntwiningTetrahedron.leftPath (F 0) (F 1) (F 2) (F 3) (recovered I t) = t := by
  have hr := (right_graph_inverse_iff F I D E hI (recovered I t) t).mpr ⟨h.1, rfl⟩
  exact ⟨⟨h.2.1, hr.1, h.2.2⟩, h.2.2.trans hr.2⟩

/-- Exact partial inverse graphs force every compatible forward preimage to be the recovered one. -/
theorem recovered_eq_of_forwardWitness (F I : Maps X) (D E : Charts X)
    (hI : ∀ n, PartialInverse (F n) (I n) (D n) (E n)) (s t : State X)
    (hs : CompatibleAt F D s)
    (ht : EntwiningTetrahedron.leftPath (F 0) (F 1) (F 2) (F 3) s = t) :
    recovered I t = s :=
  ((right_graph_inverse_iff F I D E hI s t).mp ⟨hs.2.1, hs.2.2.symm.trans ht⟩).2

/-- The explicit reconstructed guard is exactly membership in the common forward endpoint image. -/
theorem guard_iff_forwardImage (F I : Maps X) (D E : Charts X)
    (hI : ∀ n, PartialInverse (F n) (I n) (D n) (E n)) (t : State X) :
    InverseInputGuard F I D E t ↔ ForwardImage F D t := by
  constructor
  · intro h
    exact ⟨recovered I t, recovered_forward_certificate F I D E hI t h⟩
  · rintro ⟨s, hs, ht⟩
    have hr := (right_graph_inverse_iff F I D E hI s t).mp
      ⟨hs.2.1, hs.2.2.symm.trans ht⟩
    refine ⟨hr.1, ?_, ?_⟩
    · simpa only [recovered, hr.2] using hs.1
    · simpa only [recovered, hr.2] using hs.2.2

/-- Membership has one unique charted compatible preimage; no extra injectivity premise is needed. -/
theorem forwardImage_iff_existsUnique (F I : Maps X) (D E : Charts X)
    (hI : ∀ n, PartialInverse (F n) (I n) (D n) (E n)) (t : State X) :
    ForwardImage F D t ↔ ∃! s, CompatibleAt F D s ∧
      EntwiningTetrahedron.leftPath (F 0) (F 1) (F 2) (F 3) s = t := by
  constructor
  · rintro ⟨s, hs, ht⟩
    refine ⟨s, ⟨hs, ht⟩, ?_⟩
    intro z hz
    exact (recovered_eq_of_forwardWitness F I D E hI z t hz.1 hz.2).symm.trans
      (recovered_eq_of_forwardWitness F I D E hI s t hs ht)
  · rintro ⟨s, hs, _⟩
    exact ⟨s, hs⟩

/-- The reconstructed guard is also exactly inverse compatibility, including both domains and equality. -/
theorem guard_iff_inverseCompatible (F I : Maps X) (D E : Charts X)
    (hI : ∀ n, PartialInverse (F n) (I n) (D n) (E n)) (t : State X) :
    InverseInputGuard F I D E t ↔ CompatibleAt I E t := by
  constructor
  · intro h
    obtain ⟨hs, ht⟩ := recovered_forward_certificate F I D E hI t h
    have hi := PartialEntwiningInverse.entwining_at_endpoint F I D E hI
      (recovered I t) t hs.1 hs.2.1 ht (hs.2.2.symm.trans ht)
    exact ⟨hi.2.1, hi.2.2, hi.1⟩
  · intro h
    have hf := (PartialEntwiningInverse.common_endpoint_iff F I D E hI
      (recovered I t) t).mpr ⟨⟨h.1, rfl⟩, ⟨h.2.1, h.2.2.symm⟩⟩
    exact ⟨h.1, hf.1.1, hf.1.2.trans hf.2.2.symm⟩

/-- The guard stated at an inverse input gives inverse entwining and every actual inverse chart there. -/
theorem inverse_entwining (F I : Maps X) (D E : Charts X)
    (hI : ∀ n, PartialInverse (F n) (I n) (D n) (E n)) (t : State X)
    (h : InverseInputGuard F I D E t) :
    EntwiningTetrahedron.leftPath (I 0) (I 1) (I 2) (I 3) t =
      EntwiningTetrahedron.rightPath (I 0) (I 1) (I 2) (I 3) t ∧
      LeftDomain I E t ∧ RightDomain I E t := by
  have hi := (guard_iff_inverseCompatible F I D E hI t).mp h
  exact ⟨hi.2.2, hi.1, hi.2.1⟩

end IntegrableSystems.Simplex.TrackT.PartialInverseInputImage
