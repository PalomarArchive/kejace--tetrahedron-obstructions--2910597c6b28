module

public import IntegrableSystems.Simplex.QuickOpen.TwoLeafSixFactor

/-!
# Irreducibility is needed in Question S-RIGID

Question S-RIGID (paper, Section "Rigidity and the birational question"): for an *irreducible*
variety `X` and a family `A : X ⇢ GL₂` whose local map `R` is birational, does `R` satisfy the
tetrahedron equation generically if and only if `A` is generically one-sidedly rigid?

This file collects the results of `TwoLeaf`, `TwoLeafRigid`, `TwoLeafTE`, `TwoLeafGeneric` and
`TwoLeafSixFactor` for the reducible family

    X = {M = [[a, b], [c, d]] | (d - 1) (d - 2) = 0, det M = d + 1} ⊂ GL₂,   A = the inclusion,

and states them for the subtype `X K` itself (`incl K : X K → M₂(K)`), not only for the labels
`Lab K = Bool × (K × K)` of `TwoLeaf`. The transport uses the bijection `labEquiv : Lab K ≃ X K`.

**Main theorem** (`twoLeaf_srigid_needs_irreducible`, structure `TwoLeafClaim`). Let `K` be an
infinite field with `2 ≠ 0` and `3 ≠ 0` (for example a field of characteristic zero,
`twoLeaf_srigid_needs_irreducible_charZero`). Then:

1. *Reducible.* `X` is the union of the two disjoint nonempty sets `{d = 1, det = 2}` and
   `{d = 2, det = 3}`, and the polynomials `d - 1`, `d - 2` have product zero on `X` but neither is
   zero on `X` (the vanishing ideal of `X` is not prime).
2. *Birational.* There are explicit maps `mapX`, `invMapX` on `X³` and conditions `DomainX`,
   `InvDomainX` (one guard polynomial ≠ 0 in the coordinates of each leaf triple) such that for
   every input in `DomainX` the local equation has the unique output `mapX`, and for every output
   in `InvDomainX` it has the unique input `invMapX`. For every leaf triple, generic coordinates
   `(b, c) ∈ K⁶` satisfy `DomainX`, and generic coordinates satisfy `InvDomainX`. Every solution of
   the local equation keeps the entry `d` of each slot (the leaf).
3. *Tetrahedron.* At every state of `X⁶` whose eight local moves lie in `DomainX` and whose left
   endpoint has `a ≠ 0` in the slots `1, 3, 4`, the two paths of `mapX` agree. For each of the
   `64` leaf patterns, at generic coordinates `(b, c) ∈ K¹²` the eight local moves lie in `DomainX`
   and the two paths agree.
4. *Rigid on neither side.* No point of `X` is right rigid and no point is left rigid. On each
   leaf, right or left rigidity is not generic. The right and left relation sets of a point are
   both `{(1, 1), jump}` with `jump = (3/4, 2)` on the leaf `d = 1` and `(4/3, 1/2)` on the leaf
   `d = 2`: finite, constant on each leaf, with two elements, and not a subgroup of `Kˣ × Kˣ`.
5. *Six-factor product.* The six-factor product is not injective on `X⁶`: every state with leaves
   `d = (·, 2, 1, 1, 2, ·)` in the slots `1, 2, 3, 4` has the same product as a state with leaves
   `(·, 1, 2, 2, 1, ·)` (`TwoLeafSixFactor`: `prod6_partner`, `prod6_partner'`,
   `not_generically_prod6_injective`). It is injective on each component of `X⁶` inside `Omega6`,
   hence at a generic point of each component among the states of that component
   (`eq_of_prod6_eq_of_leaves`, `generically_prod6_injective_on_component`).

So the two-leaf family is birational, satisfies the tetrahedron equation generically, and is not
generically one-sidedly rigid: the "only if" direction of S-RIGID is false without irreducibility.

Not formalized: that the two leaves (each the image of `𝔸²` under `labEquiv`) are the irreducible
components of `X` in the sense of algebraic geometry; and which pairs of different components of
`X⁶` share six-factor products, other than the pairs in item 5.
-/

@[expose] public section

namespace IntegrableSystems.Simplex.QuickOpen.TwoLeaf

open Matrix
open IntegrableSystems.Simplex.RefactorizationPrinciple
open IntegrableSystems.Simplex.GroupTetrahedronMaps
open IntegrableSystems.Simplex.TrackT.LaxEmbeddingBridge
open IntegrableSystems.Simplex.GaugeClass (dg prod6 labels)
open IntegrableSystems.Simplex.GaugeClass3 (RightRigidAt LeftRigidAt)
open IntegrableSystems.Simplex.TGL2Algebraic (Generically conjMap eq_conjMap_iff mapTriple
  paths_conjMap_iff leftPath_conjMap)

variable {K : Type*} [Field K]

/-! ### `X` is reducible -/

/-- The leaf `{d = δ, det = δ + 1}`. -/
def leafSet (δ : K) : Set (Matrix (Fin 2) (Fin 2) K) := {M | M 1 1 = δ ∧ M.det = δ + 1}

theorem X_eq_union : X K = leafSet 1 ∪ leafSet 2 := by
  ext M
  constructor
  · rintro ⟨hd, hdet⟩
    rcases mul_eq_zero.mp hd with h | h
    · have h11 : M 1 1 = 1 := sub_eq_zero.mp h
      exact Or.inl ⟨h11, by rw [hdet, h11]⟩
    · have h11 : M 1 1 = 2 := sub_eq_zero.mp h
      exact Or.inr ⟨h11, by rw [hdet, h11]⟩
  · rintro (⟨h11, hdet⟩ | ⟨h11, hdet⟩)
    · exact ⟨by rw [h11]; ring, by rw [hdet, h11]⟩
    · exact ⟨by rw [h11]; ring, by rw [hdet, h11]⟩

theorem leafSet_disjoint : Disjoint (leafSet (1 : K)) (leafSet 2) := by
  refine Set.disjoint_left.mpr fun M h1 h2 ↦ ?_
  have h : (1 : K) = 2 := h1.1.symm.trans h2.1
  exact one_ne_zero (by linear_combination -h : (1 : K) = 0)

theorem leafSet_one_nonempty (h2 : (2 : K) ≠ 0) : (leafSet (1 : K)).Nonempty :=
  ⟨blk (false, (0, 0)), blk_one_one _, blk_det h2 _⟩

theorem leafSet_two_nonempty (h2 : (2 : K) ≠ 0) : (leafSet (2 : K)).Nonempty :=
  ⟨blk (true, (0, 0)), blk_one_one _, blk_det h2 _⟩

/-- `X` is not irreducible: the product of `d - 1` and `d - 2` is zero on `X`, and neither factor
is zero on `X`. -/
theorem X_reducible (h2 : (2 : K) ≠ 0) :
    ∃ f g : MvPolynomial (Fin 2 × Fin 2) K,
      (∀ M ∈ X K, MvPolynomial.eval (fun p ↦ M p.1 p.2) (f * g) = 0) ∧
      (∃ M ∈ X K, MvPolynomial.eval (fun p ↦ M p.1 p.2) f ≠ 0) ∧
      (∃ M ∈ X K, MvPolynomial.eval (fun p ↦ M p.1 p.2) g ≠ 0) := by
  refine ⟨MvPolynomial.X (1, 1) - 1, MvPolynomial.X (1, 1) - MvPolynomial.C 2, fun M hM ↦ ?_,
    ⟨blk (true, (0, 0)), blk_mem_X h2 _, ?_⟩, ⟨blk (false, (0, 0)), blk_mem_X h2 _, ?_⟩⟩
  · simpa using hM.1
  · simp only [map_sub, MvPolynomial.eval_X, map_one, blk_one_one, del_true]
    intro h
    exact one_ne_zero (by linear_combination h : (1 : K) = 0)
  · simp only [map_sub, MvPolynomial.eval_X, MvPolynomial.eval_C, blk_one_one, del_false]
    intro h
    exact one_ne_zero (by linear_combination -h : (1 : K) = 0)

/-! ### The family on the subtype `X` -/

variable (K) in
/-- The family of the paper: the inclusion of `X` in the `2 × 2` matrices. -/
abbrev incl : X K → Matrix (Fin 2) (Fin 2) K := Subtype.val

section Transport

variable (h2 : (2 : K) ≠ 0)

/-- The local map on `X³`. -/
noncomputable def mapX : Triple (X K) → Triple (X K) := conjMap (labEquiv h2).symm localMap

/-- The inverse local map on `X³`. -/
noncomputable def invMapX : Triple (X K) → Triple (X K) := conjMap (labEquiv h2).symm invMap

/-- The domain of the local map on `X³`. -/
def DomainX (q : Triple (X K)) : Prop := Domain (mapTriple (labEquiv h2).symm q)

/-- The domain of the inverse local map on `X³`. -/
def InvDomainX (q' : Triple (X K)) : Prop := InvDomain (mapTriple (labEquiv h2).symm q')

/-- The triple of points of `X` with leaves `σ` and coordinates `y`. -/
noncomputable def xTriple (σ : Triple Bool) (y : Fin 3 × Fin 2 → K) : Triple (X K) :=
  mapTriple (labEquiv h2) (labTriple σ y)

/-- The state of six points of `X` with leaves `σ` and coordinates `x`. -/
noncomputable def xState (σ : Fin 6 → Bool) (x : Fin 6 × Fin 2 → K) : State (X K) :=
  (labEquiv h2).symm.symm ∘ labState σ x

theorem mapTriple_symm_xTriple (σ : Triple Bool) (y : Fin 3 × Fin 2 → K) :
    mapTriple (labEquiv h2).symm (xTriple h2 σ y) = labTriple σ y := by
  simp [xTriple, mapTriple]

theorem localEquation_X (q q' : Triple (X K)) :
    LocalEquation (incl K) q q' ↔
      LocalEquation blk (mapTriple (labEquiv h2).symm q) (mapTriple (labEquiv h2).symm q') := by
  simp only [LocalEquation, mapTriple, blk_labEquiv_symm]

variable (h3 : (3 : K) ≠ 0)
include h2 h3

/-- **Unique output on `X`.** -/
theorem local_iff_X (q : Triple (X K)) (hq : DomainX h2 q) (q' : Triple (X K)) :
    LocalEquation (incl K) q q' ↔ q' = mapX h2 q := by
  rw [localEquation_X h2, mapX, eq_conjMap_iff]
  exact local_iff h2 h3 _ hq _

/-- **Unique input on `X`.** -/
theorem inverse_local_iff_X (q' : Triple (X K)) (hq' : InvDomainX h2 q') (q : Triple (X K)) :
    LocalEquation (incl K) q q' ↔ q = invMapX h2 q' := by
  rw [localEquation_X h2, invMapX, eq_conjMap_iff]
  exact inverse_local_iff h2 h3 _ hq' _

/-- **Leaf preservation on `X`.** Every solution of the local equation keeps the entry `d` of each
slot. -/
theorem d_eq_of_localEquation_X {q q' : Triple (X K)} (h : LocalEquation (incl K) q q') :
    incl K q'.1 1 1 = incl K q.1 1 1 ∧ incl K q'.2.1 1 1 = incl K q.2.1 1 1 ∧
      incl K q'.2.2 1 1 = incl K q.2.2 1 1 := by
  have hl := leaves_eq_of_localEquation h2 h3 ((localEquation_X h2 q q').mp h)
  have key : ∀ M : X K, incl K M 1 1 = del K ((labEquiv h2).symm M).1 := fun M ↦ by
    rw [← blk_one_one, blk_labEquiv_symm]
  simp only [leaves, mapTriple, Prod.mk.injEq] at hl
  obtain ⟨e1, e2, e3⟩ := hl
  exact ⟨by rw [key, key, e1], by rw [key, key, e2], by rw [key, key, e3]⟩

/-- **The tetrahedron equation at one state of `X⁶`.** -/
theorem tetrahedron_X (t : State (X K)) (ht : PathsDomain (mapX h2) (DomainX h2) t)
    (ha : incl K (leftPath (mapX h2) t 1) 0 0 ≠ 0 ∧ incl K (leftPath (mapX h2) t 3) 0 0 ≠ 0 ∧
      incl K (leftPath (mapX h2) t 4) 0 0 ≠ 0) :
    leftPath (mapX h2) t = rightPath (mapX h2) t := by
  obtain ⟨t', rfl⟩ : ∃ t' : State (Lab K), t = (labEquiv h2).symm.symm ∘ t' :=
    ⟨(labEquiv h2).symm ∘ t, by funext m; simp⟩
  have ht' : PathsDomain localMap Domain t' :=
    (pathsDomain_conjMap (labEquiv h2).symm localMap Domain t').mp ht
  rw [mapX, leftPath_conjMap] at ha
  rw [mapX, paths_conjMap_iff]
  exact tetrahedron_of_pathsDomain h2 h3 t' ht' ha

/-- **Generic unique output on `X`**, for every leaf triple. -/
theorem generically_local_iff_X [Infinite K] (σ : Triple Bool) :
    Generically fun y : Fin 3 × Fin 2 → K ↦
      ∀ q', LocalEquation (incl K) (xTriple h2 σ y) q' ↔ q' = mapX h2 (xTriple h2 σ y) :=
  (generically_domain h2 h3 σ).mono fun y hy q' ↦
    local_iff_X h2 h3 _ (by rw [DomainX, mapTriple_symm_xTriple]; exact hy) q'

/-- **Generic unique input on `X`**, for every leaf triple. -/
theorem generically_inverse_local_iff_X [Infinite K] (σ : Triple Bool) :
    Generically fun y : Fin 3 × Fin 2 → K ↦
      ∀ q, LocalEquation (incl K) q (xTriple h2 σ y) ↔ q = invMapX h2 (xTriple h2 σ y) :=
  (generically_invDomain h2 h3 σ).mono fun y hy q ↦
    inverse_local_iff_X h2 h3 _ (by rw [InvDomainX, mapTriple_symm_xTriple]; exact hy) q

/-- **The tetrahedron equation at a generic state of `X⁶`**, for every leaf pattern: the eight
local moves lie in the domain and the two paths agree. -/
theorem generically_tetrahedron_X [Infinite K] (σ : Fin 6 → Bool) :
    Generically fun x : Fin 6 × Fin 2 → K ↦
      PathsDomain (mapX h2) (DomainX h2) (xState h2 σ x) ∧
        leftPath (mapX h2) (xState h2 σ x) = rightPath (mapX h2) (xState h2 σ x) :=
  ((generically_pathsDomain h2 h3 σ).and (generically_tetrahedron h2 h3 σ)).mono fun x hx ↦
    ⟨(pathsDomain_conjMap (labEquiv h2).symm localMap Domain (labState σ x)).mpr hx.1,
      (paths_conjMap_iff (labEquiv h2).symm localMap (labState σ x)).mpr hx.2⟩

/-- The right relation set of a point of `X`. -/
theorem rightRel_X (M : X K) :
    {g : Kˣ × Kˣ | incl K M * dg (g.1 : K) (g.2 : K) ∈ X K} =
      {1, jump h2 h3 ((labEquiv h2).symm M).1} := by
  rw [← rightRel_eq h2 h3]
  ext g
  rw [mem_rightRel_iff_mem_X h2, blk_labEquiv_symm]
  rfl

/-- The left relation set of a point of `X`. -/
theorem leftRel_X (M : X K) :
    {g : Kˣ × Kˣ | dg (g.1 : K) (g.2 : K) * incl K M ∈ X K} =
      {1, jump h2 h3 ((labEquiv h2).symm M).1} := by
  rw [← leftRel_eq h2 h3]
  ext g
  rw [mem_leftRel_iff_mem_X h2, blk_labEquiv_symm]
  rfl

/-- On each leaf, right or left rigidity is not generic. -/
theorem not_generically_rigid [Infinite K] (ℓ : Bool) :
    ¬ Generically fun v : Fin 2 → K ↦
      RightRigidAt (incl K) (labEquiv h2 (ℓ, (v 0, v 1))) ∨
        LeftRigidAt (incl K) (labEquiv h2 (ℓ, (v 0, v 1))) := fun h ↦ by
  obtain ⟨v, hv⟩ := h.exists_point
  exact hv.elim (not_rightRigidAt_X h2 h3 _) (not_leftRigidAt_X h2 h3 _)

/-- The six-factor product is not injective on `X⁶`. -/
theorem prod6_not_injective_X :
    ¬ Function.Injective fun t : State (X K) ↦ prod6 (labels (incl K) t) := by
  intro hinj
  refine prod6_not_injective h2 h3 fun s s' h ↦ ?_
  have hX : (fun m ↦ labEquiv h2 (s m)) = fun m ↦ labEquiv h2 (s' m) := hinj h
  funext m
  exact (labEquiv h2).injective (congrFun hX m)

end Transport

/-! ### The main theorem -/

/-- The statements about the two-leaf family `X = {(d - 1) (d - 2) = 0, det = d + 1}` with the
inclusion `incl K : X K → M₂(K)`. -/
structure TwoLeafClaim (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0) : Prop where
  /-- `X` is the union of the two leaves. -/
  union : X K = leafSet 1 ∪ leafSet 2
  /-- The two leaves are disjoint. -/
  disjoint : Disjoint (leafSet (1 : K)) (leafSet 2)
  /-- The leaf `d = 1` is not empty. -/
  nonempty_one : (leafSet (1 : K)).Nonempty
  /-- The leaf `d = 2` is not empty. -/
  nonempty_two : (leafSet (2 : K)).Nonempty
  /-- `X` is not irreducible: two polynomials with product zero on `X`, neither zero on `X`. -/
  reducible : ∃ f g : MvPolynomial (Fin 2 × Fin 2) K,
    (∀ M ∈ X K, MvPolynomial.eval (fun p ↦ M p.1 p.2) (f * g) = 0) ∧
    (∃ M ∈ X K, MvPolynomial.eval (fun p ↦ M p.1 p.2) f ≠ 0) ∧
    (∃ M ∈ X K, MvPolynomial.eval (fun p ↦ M p.1 p.2) g ≠ 0)
  /-- Unique output for every input in the domain. -/
  local_iff : ∀ q, DomainX h2 q → ∀ q', LocalEquation (incl K) q q' ↔ q' = mapX h2 q
  /-- Unique input for every output in the domain of the inverse. -/
  inverse_local_iff : ∀ q', InvDomainX h2 q' →
    ∀ q, LocalEquation (incl K) q q' ↔ q = invMapX h2 q'
  /-- Every solution of the local equation keeps the leaf of each slot. -/
  leaf_preserved : ∀ q q' : Triple (X K), LocalEquation (incl K) q q' →
    incl K q'.1 1 1 = incl K q.1 1 1 ∧ incl K q'.2.1 1 1 = incl K q.2.1 1 1 ∧
      incl K q'.2.2 1 1 = incl K q.2.2 1 1
  /-- Generic unique output, for every leaf triple. -/
  generically_local_iff : ∀ σ : Triple Bool, Generically fun y : Fin 3 × Fin 2 → K ↦
    ∀ q', LocalEquation (incl K) (xTriple h2 σ y) q' ↔ q' = mapX h2 (xTriple h2 σ y)
  /-- Generic unique input, for every leaf triple. -/
  generically_inverse_local_iff : ∀ σ : Triple Bool, Generically fun y : Fin 3 × Fin 2 → K ↦
    ∀ q, LocalEquation (incl K) q (xTriple h2 σ y) ↔ q = invMapX h2 (xTriple h2 σ y)
  /-- The tetrahedron equation at every state whose eight local moves lie in the domain and whose
  left endpoint has `a ≠ 0` in the slots `1, 3, 4`. -/
  tetrahedron : ∀ t : State (X K), PathsDomain (mapX h2) (DomainX h2) t →
    (incl K (leftPath (mapX h2) t 1) 0 0 ≠ 0 ∧ incl K (leftPath (mapX h2) t 3) 0 0 ≠ 0 ∧
      incl K (leftPath (mapX h2) t 4) 0 0 ≠ 0) →
    leftPath (mapX h2) t = rightPath (mapX h2) t
  /-- The tetrahedron equation at a generic state, for every leaf pattern. -/
  generically_tetrahedron : ∀ σ : Fin 6 → Bool, Generically fun x : Fin 6 × Fin 2 → K ↦
    PathsDomain (mapX h2) (DomainX h2) (xState h2 σ x) ∧
      leftPath (mapX h2) (xState h2 σ x) = rightPath (mapX h2) (xState h2 σ x)
  /-- No point of `X` is right rigid or left rigid. -/
  not_rigid : ∀ M : X K, ¬ RightRigidAt (incl K) M ∧ ¬ LeftRigidAt (incl K) M
  /-- On each leaf, right or left rigidity is not generic. -/
  not_generically_rigid : ∀ ℓ : Bool, ¬ Generically fun v : Fin 2 → K ↦
    RightRigidAt (incl K) (labEquiv h2 (ℓ, (v 0, v 1))) ∨
      LeftRigidAt (incl K) (labEquiv h2 (ℓ, (v 0, v 1)))
  /-- The right relation set of a point is `{(1, 1), jump}`, with `jump` of its leaf. -/
  rightRel : ∀ M : X K, {g : Kˣ × Kˣ | incl K M * dg (g.1 : K) (g.2 : K) ∈ X K} =
    {1, jump h2 h3 ((labEquiv h2).symm M).1}
  /-- The left relation set of a point is `{(1, 1), jump}`, with `jump` of its leaf. -/
  leftRel : ∀ M : X K, {g : Kˣ × Kˣ | dg (g.1 : K) (g.2 : K) * incl K M ∈ X K} =
    {1, jump h2 h3 ((labEquiv h2).symm M).1}
  /-- The relation set has two elements. -/
  jump_ne_one : ∀ ℓ : Bool, jump h2 h3 ℓ ≠ 1
  /-- The relation set is not a subgroup of `Kˣ × Kˣ`. -/
  rel_not_subgroup : ∀ ℓ : Bool,
    ¬ ∃ H : Subgroup (Kˣ × Kˣ), (H : Set (Kˣ × Kˣ)) = {1, jump h2 h3 ℓ}
  /-- The six-factor product is not injective on `X⁶`. -/
  prod6_not_injective : ¬ Function.Injective fun t : State (X K) ↦ prod6 (labels (incl K) t)

/-- **Irreducibility is needed in Question S-RIGID.** Over an infinite field with `2 ≠ 0` and
`3 ≠ 0`, the reducible family `X = {(d - 1) (d - 2) = 0, det = d + 1}` with the inclusion into
`M₂(K)` is birational, satisfies the tetrahedron equation (at every state in the domain with
`Omega6` at the left endpoint, and at a generic state of each of the `64` components of `X⁶`), and
is rigid on neither side at every point. -/
theorem twoLeaf_srigid_needs_irreducible [Infinite K] (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0) :
    TwoLeafClaim h2 h3 where
  union := X_eq_union
  disjoint := leafSet_disjoint
  nonempty_one := leafSet_one_nonempty h2
  nonempty_two := leafSet_two_nonempty h2
  reducible := X_reducible h2
  local_iff := local_iff_X h2 h3
  inverse_local_iff := inverse_local_iff_X h2 h3
  leaf_preserved := fun _ _ h ↦ d_eq_of_localEquation_X h2 h3 h
  generically_local_iff := generically_local_iff_X h2 h3
  generically_inverse_local_iff := generically_inverse_local_iff_X h2 h3
  tetrahedron := tetrahedron_X h2 h3
  generically_tetrahedron := generically_tetrahedron_X h2 h3
  not_rigid := fun M ↦ ⟨not_rightRigidAt_X h2 h3 M, not_leftRigidAt_X h2 h3 M⟩
  not_generically_rigid := not_generically_rigid h2 h3
  rightRel := rightRel_X h2 h3
  leftRel := leftRel_X h2 h3
  jump_ne_one := jump_ne_one h2 h3
  rel_not_subgroup := pair_not_subgroup h2 h3
  prod6_not_injective := prod6_not_injective_X h2 h3

/-- The main theorem over a field of characteristic zero. -/
theorem twoLeaf_srigid_needs_irreducible_charZero [CharZero K] :
    TwoLeafClaim (K := K) two_ne_zero three_ne_zero :=
  twoLeaf_srigid_needs_irreducible two_ne_zero three_ne_zero

end IntegrableSystems.Simplex.QuickOpen.TwoLeaf

#print axioms IntegrableSystems.Simplex.QuickOpen.TwoLeaf.local_iff_X
#print axioms IntegrableSystems.Simplex.QuickOpen.TwoLeaf.inverse_local_iff_X
#print axioms IntegrableSystems.Simplex.QuickOpen.TwoLeaf.tetrahedron_X
#print axioms IntegrableSystems.Simplex.QuickOpen.TwoLeaf.generically_tetrahedron_X
#print axioms IntegrableSystems.Simplex.QuickOpen.TwoLeaf.twoLeaf_srigid_needs_irreducible
#print axioms IntegrableSystems.Simplex.QuickOpen.TwoLeaf.twoLeaf_srigid_needs_irreducible_charZero
