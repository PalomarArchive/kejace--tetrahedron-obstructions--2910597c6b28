module

public import IntegrableSystems.Simplex.TGL2Finite.FiniteField

/-!
# T-REV is false: two-sided local uniqueness does not give the tetrahedron equation

The registered question T-REV asks whether the tetrahedron implication for a shared family of
invertible two-by-two matrices holds when the local equation is uniquely solvable in both
directions: every input has exactly one output (the original local iff), and every output has
exactly one input.

The twisted triangular families of `TwistedTriangular.lean` answer it negatively. Besides the
forward map `map G τ`, they have an explicit reverse map `invMap G τ`, and
`local_iff_invMap` proves `LocalEquation (block G τ) q q' ↔ q = invMap G τ q'` under the same
hypothesis as `local_iff_map`: the subgroup `G` has no element of order two. The two maps are
inverse bijections of the triple carrier. Since `map G τ` is not a tetrahedron map for
`τ ≠ 1`, the two-sided claim fails on the carrier `G × K`.

The failure holds on every field with a unit `g ≠ 1` that has odd or infinite order: every
field of characteristic zero (for example `ℚ`, with `g = 2`), and every finite field whose
order is not of the form `2 ^ k + 1` (for example the fields with four and seven elements).
The finite-field form uses finite sets of invertible upper-triangular matrices with the
inclusion family. Reverse uniqueness descends to the distinct matrices of any family, so the
labelled and inclusion formulations are equivalent, as for the one-sided claim.
-/

@[expose] public section

noncomputable section

namespace IntegrableSystems.Simplex.TGL2Finite

open GroupTetrahedronMaps RefactorizationPrinciple
open TrackT TrackT.LaxEmbeddingBridge TrackT.LaxLabelReduction

/-! ### The two-sided formulations -/

/-- T-REV for one field and carrier: invertible blocks, the original all-input/all-output local
iff, and reverse uniqueness (every output has exactly one input) imply the tetrahedron
equation. -/
def TwoSidedClaim (K X : Type*) [Field K] : Prop :=
  ∀ (A : X → Matrix (Fin 2) (Fin 2) K) (R : Triple X → Triple X),
    (∀ x, (A x).det ≠ 0) →
    (∀ q q', LocalEquation A q q' ↔ q' = R q) →
    (∀ q', ∃! q, LocalEquation A q q') → IsTetrahedronMap R

/-- The registered question T-REV: the two-sided claim for every field and carrier. -/
def TwoSidedObligation : Prop := ∀ (K X : Type) [Field K], TwoSidedClaim K X

/-- The two-sided claim on sets of invertible matrices with the inclusion family. -/
def TwoSidedInclusionClaim (K : Type*) [Field K] : Prop :=
  ∀ S : Set (Matrix (Fin 2) (Fin 2) K), (∀ M ∈ S, M.det ≠ 0) →
    ∀ R : Triple S → Triple S,
      (∀ q q', LocalEquation Subtype.val q q' ↔ q' = R q) →
      (∀ q' : Triple S, ∃! q : Triple S, LocalEquation Subtype.val q q') → IsTetrahedronMap R

/-- The two-sided claim on finite sets of invertible matrices. -/
def TwoSidedFiniteInclusionClaim (K : Type*) [Field K] : Prop :=
  ∀ S : Set (Matrix (Fin 2) (Fin 2) K), S.Finite → (∀ M ∈ S, M.det ≠ 0) →
    ∀ R : Triple S → Triple S,
      (∀ q q', LocalEquation Subtype.val q q' ↔ q' = R q) →
      (∀ q' : Triple S, ∃! q : Triple S, LocalEquation Subtype.val q q') → IsTetrahedronMap R

/-- The finite-field form of T-REV. -/
def TwoSidedFiniteConjecture : Prop :=
  ∀ (K : Type) [Field K] [Finite K], TwoSidedFiniteInclusionClaim K

/-! ### Reverse uniqueness descends to distinct matrices -/

section Reduction

variable {K X : Type*} [Ring K]

/-- If every output of a family has exactly one input, the same holds for the inclusion family
on its distinct matrices. No forward hypothesis is used. -/
theorem reduced_existsUnique_input (A : X → Matrix (Fin 2) (Fin 2) K)
    (hrev : ∀ q', ∃! q, LocalEquation A q q') (q' : Triple (Labels A)) :
    ∃! q, LocalEquation Subtype.val q q' := by
  have he : ∀ q : Triple (Labels A), LocalEquation Subtype.val q q' ↔
      LocalEquation A (mapTriple (representative A) q) (mapTriple (representative A) q') := by
    intro q
    simp only [LocalEquation, mapTriple, representative_value]
  obtain ⟨p, hp, hu⟩ := hrev (mapTriple (representative A) q')
  refine ⟨mapTriple (project A) p, (he _).mpr ?_, fun q hq ↦ ?_⟩
  · simpa only [LocalEquation, mapTriple, representative_value, project] using hp
  · have e := hu _ ((he q).mp hq)
    have e' := congrArg (mapTriple (project A)) e
    simpa only [mapTriple, project_representative] using e'

end Reduction

section Formulations

variable {K : Type*} [Field K]

/-- Solving the two-sided inclusion problem solves the two-sided claim on every carrier. -/
theorem twoSidedClaim_of_inclusion (hi : TwoSidedInclusionClaim K) (X : Type*) :
    TwoSidedClaim K X := fun A R ha h hrev ↦
  (reduced_isTetrahedronMap_iff A R h).mp
    (hi (Set.range A) (fun _ ⟨x, hx⟩ ↦ hx ▸ ha x)
      (reducedMap A R) (reduced_local_iff A R h) (reduced_existsUnique_input A hrev))

/-- T-REV is equivalent to its inclusion-family formulation. -/
theorem twoSidedObligation_iff_inclusion :
    TwoSidedObligation ↔ ∀ (K : Type) [Field K], TwoSidedInclusionClaim K :=
  ⟨fun h K _ S hS R hR hrev ↦ h K S Subtype.val R (fun M ↦ hS M.1 M.2) hR hrev,
    fun h K X _ ↦ twoSidedClaim_of_inclusion (h K) X⟩

/-- Over a finite field every set of matrices is finite. -/
theorem twoSidedFiniteInclusionClaim_iff [Finite K] :
    TwoSidedFiniteInclusionClaim K ↔ TwoSidedInclusionClaim K :=
  ⟨fun h S hS R hR hrev ↦ h S S.toFinite hS R hR hrev,
    fun h S _ hS R hR hrev ↦ h S hS R hR hrev⟩

end Formulations

/-! ### The reverse map of the twisted family -/

section Reverse

variable {K : Type*} [Field K] (G : Subgroup Kˣ) (τ : G)

/-- The middle input off-diagonal entry, read from the output. -/
def rawInvOf (x y z : G × K) : K := x.2 * z.2 + cf (x.1 * z.1 * sigma G τ z.2 ^ 2) * y.2

/-- The reverse rescaling of the diagonal parts: the square root in `G` of the quotient of the
input and output middle twists. -/
def scaleInvOf (x y z : G × K) : G := sigma G τ (rawInvOf G τ x y z) / sigma G τ y.2

/-- The explicit reverse local map of the twisted family: the unique input of each output. -/
def invMap (q' : Triple (G × K)) : Triple (G × K) :=
  ((q'.1.1 * scaleInvOf G τ q'.1 q'.2.1 q'.2.2,
      cf (q'.2.2.1 * scaleInvOf G τ q'.1 q'.2.1 q'.2.2 / q'.2.1.1) * q'.1.2),
    (q'.2.1.1 / scaleInvOf G τ q'.1 q'.2.1 q'.2.2, rawInvOf G τ q'.1 q'.2.1 q'.2.2),
    (q'.2.2.1 / scaleInvOf G τ q'.1 q'.2.1 q'.2.2,
      cf (q'.1.1 * sigma G τ q'.1.2 ^ 2 * scaleInvOf G τ q'.1 q'.2.1 q'.2.2 /
        (q'.2.1.1 * sigma G τ (rawInvOf G τ q'.1 q'.2.1 q'.2.2) ^ 2)) * q'.2.2.2))

private theorem eq_zero_iff_of_mul_eq' {B b p r : K} (hp : p ≠ 0) (hr : r ≠ 0)
    (h : B * p = r * b) : B = 0 ↔ b = 0 := by
  constructor
  · rintro rfl
    rw [zero_mul] at h
    exact (mul_eq_zero.mp h.symm).resolve_left hr
  · rintro rfl
    rw [mul_zero] at h
    exact (mul_eq_zero.mp h).resolve_right hp

/-- The explicit reverse map gives an input for every output. -/
theorem local_invMap (q' : Triple (G × K)) : LocalEquation (block G τ) (invMap G τ q') q' := by
  obtain ⟨⟨lu, B1⟩, ⟨lv, B2⟩, ⟨lw, B3⟩⟩ := q'
  rw [local_iff_scalar]
  have hu := cf_ne_zero lu
  have hv := cf_ne_zero lv
  have hw := cf_ne_zero lw
  have h1 := cf_ne_zero (sigma G τ B1)
  have h2 := cf_ne_zero (sigma G τ B2)
  have h3 := cf_ne_zero (sigma G τ B3)
  have hr := cf_ne_zero (sigma G τ (rawInvOf G τ (lu, B1) (lv, B2) (lw, B3)))
  have ht := cf_ne_zero (scaleInvOf G τ (lu, B1) (lv, B2) (lw, B3))
  have s1 : sigma G τ (cf (lw * scaleInvOf G τ (lu, B1) (lv, B2) (lw, B3) / lv) * B1) =
      sigma G τ B1 := sigma_congr G τ (by simp [cf_ne_zero])
  have s3 : sigma G τ (cf (lu * sigma G τ B1 ^ 2 * scaleInvOf G τ (lu, B1) (lv, B2) (lw, B3) /
      (lv * sigma G τ (rawInvOf G τ (lu, B1) (lv, B2) (lw, B3)) ^ 2)) * B3) = sigma G τ B3 :=
    sigma_congr G τ (by simp [cf_ne_zero])
  have hscale : cf (scaleInvOf G τ (lu, B1) (lv, B2) (lw, B3)) =
      cf (sigma G τ (rawInvOf G τ (lu, B1) (lv, B2) (lw, B3))) / cf (sigma G τ B2) := by
    rw [scaleInvOf, cf_div]
  have hraw : rawInvOf G τ (lu, B1) (lv, B2) (lw, B3) =
      B1 * B3 + cf lu * cf lw * cf (sigma G τ B3) ^ 2 * B2 := by
    simp [rawInvOf]
  dsimp only [invMap]
  rw [s1, s3]
  simp only [cf_mul, cf_div, cf_pow]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · field_simp
  · field_simp
  · rw [hraw]
    ring
  · field_simp
  · field_simp
  · rw [hscale]
    field_simp

/-- Reverse uniqueness of the twisted family, with the same hypothesis as `local_iff_map`:
every output has exactly the input given by the explicit reverse map. -/
theorem local_iff_invMap (hsq : ∀ g : G, g ^ 2 = 1 → g = 1) (q q' : Triple (G × K)) :
    LocalEquation (block G τ) q q' ↔ q = invMap G τ q' := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ local_invMap G τ q'⟩
  obtain ⟨⟨lx, b1⟩, ⟨ly, b2⟩, ⟨lz, b3⟩⟩ := q
  obtain ⟨⟨lu, B1⟩, ⟨lv, B2⟩, ⟨lw, B3⟩⟩ := q'
  obtain ⟨e1, e2, e3, e4, e5, e6⟩ := (local_iff_scalar G τ _ _).mp h
  dsimp only at e1 e2 e3 e4 e5 e6
  have hx := cf_ne_zero lx
  have hy := cf_ne_zero ly
  have hz := cf_ne_zero lz
  have hu := cf_ne_zero lu
  have hv := cf_ne_zero lv
  have hw := cf_ne_zero lw
  have h1 := cf_ne_zero (sigma G τ B1)
  have h2 := cf_ne_zero (sigma G τ B2)
  have h3 := cf_ne_zero (sigma G τ B3)
  -- the outer input entries vanish exactly when the outer output entries do
  have t1 : sigma G τ b1 = sigma G τ B1 :=
    (sigma_congr G τ (eq_zero_iff_of_mul_eq' hw hy e2)).symm
  rw [t1] at e4
  have t3 : sigma G τ b3 = sigma G τ B3 := by
    refine (sigma_congr G τ (eq_zero_iff_of_mul_eq' (p := cf lu * cf (sigma G τ B1) ^ 2)
      (r := cf ly * cf (sigma G τ b2) ^ 2) (mul_ne_zero hu (pow_ne_zero 2 h1))
      (mul_ne_zero hy (pow_ne_zero 2 (cf_ne_zero _))) ?_)).symm
    linear_combination e5
  rw [t3] at e6
  have e4' : cf lu * cf lw = cf lx * cf lz := by
    apply mul_right_cancel₀ (pow_ne_zero 2 h1)
    linear_combination e4
  -- the middle input entry is the output quantity `rawInvOf`
  have hb2 : b2 = rawInvOf G τ (lu, B1) (lv, B2) (lw, B3) := by
    simp only [rawInvOf, cf_mul, cf_pow]
    linear_combination -e3
  subst hb2
  set r := rawInvOf G τ (lu, B1) (lv, B2) (lw, B3) with hr
  have hsr := cf_ne_zero (sigma G τ r)
  have e6' : cf lv * cf (sigma G τ B2) ^ 2 * cf lw = cf ly * cf (sigma G τ r) ^ 2 * cf lz := by
    apply mul_right_cancel₀ (pow_ne_zero 2 h3)
    linear_combination e6
  -- the squares of the diagonal rescalings agree, hence the rescalings agree
  have e7 : cf lx ^ 2 * cf (sigma G τ B2) ^ 2 = cf lu ^ 2 * cf (sigma G τ r) ^ 2 := by
    apply mul_right_cancel₀ (mul_ne_zero hv hw)
    linear_combination cf lx ^ 2 * e6' -
      cf (sigma G τ r) ^ 2 * (cf lx * cf lz) * e1 -
      cf (sigma G τ r) ^ 2 * (cf lu * cf lv) * e4'
  have hg : (lx * sigma G τ B2 / (lu * sigma G τ r)) ^ 2 = 1 := by
    apply cf_injective
    simp only [cf_mul, cf_div, cf_pow, cf_one]
    field_simp
    linear_combination e7
  have hscale : scaleInvOf G τ (lu, B1) (lv, B2) (lw, B3) = sigma G τ r / sigma G τ B2 := rfl
  have hlx : cf lx = cf lu * cf (scaleInvOf G τ (lu, B1) (lv, B2) (lw, B3)) := by
    have hone := congrArg cf (hsq _ hg)
    simp only [cf_mul, cf_div, cf_one] at hone
    rw [hscale, cf_div]
    field_simp at hone ⊢
    linear_combination hone
  have ht := cf_ne_zero (scaleInvOf G τ (lu, B1) (lv, B2) (lw, B3))
  have hly : cf ly = cf lv / cf (scaleInvOf G τ (lu, B1) (lv, B2) (lw, B3)) := by
    rw [hlx] at e1
    field_simp
    apply mul_left_cancel₀ hu
    linear_combination -e1
  have hlz : cf lz = cf lw / cf (scaleInvOf G τ (lu, B1) (lv, B2) (lw, B3)) := by
    rw [hlx] at e4'
    field_simp
    apply mul_left_cancel₀ hu
    linear_combination -e4'
  have hb1 : b1 = cf (lw * scaleInvOf G τ (lu, B1) (lv, B2) (lw, B3) / lv) * B1 := by
    rw [hly] at e2
    simp only [cf_mul, cf_div]
    field_simp at e2 ⊢
    linear_combination -e2
  have hb3 : b3 = cf (lu * sigma G τ B1 ^ 2 * scaleInvOf G τ (lu, B1) (lv, B2) (lw, B3) /
      (lv * sigma G τ r ^ 2)) * B3 := by
    rw [hly] at e5
    simp only [cf_mul, cf_div, cf_pow]
    field_simp at e5 ⊢
    linear_combination -e5
  refine Prod.ext (Prod.ext (cf_injective ?_) hb1)
    (Prod.ext (Prod.ext (cf_injective ?_) rfl) (Prod.ext (cf_injective ?_) hb3))
  · simpa only [invMap, cf_mul] using hlx
  · simpa only [invMap, cf_div] using hly
  · simpa only [invMap, cf_div] using hlz

/-- Every output of the twisted family has exactly one input. -/
theorem existsUnique_input (hsq : ∀ g : G, g ^ 2 = 1 → g = 1) (q' : Triple (G × K)) :
    ∃! q, LocalEquation (block G τ) q q' :=
  ⟨invMap G τ q', local_invMap G τ q', fun q h ↦ (local_iff_invMap G τ hsq q q').mp h⟩

/-- The forward map undoes the reverse map. -/
theorem map_invMap (hsq : ∀ g : G, g ^ 2 = 1 → g = 1) (q' : Triple (G × K)) :
    map G τ (invMap G τ q') = q' :=
  ((local_iff_map G τ hsq _ _).mp (local_invMap G τ q')).symm

/-- The reverse map undoes the forward map. -/
theorem invMap_map (hsq : ∀ g : G, g ^ 2 = 1 → g = 1) (q : Triple (G × K)) :
    invMap G τ (map G τ q) = q :=
  ((local_iff_invMap G τ hsq _ _).mp (local_map G τ q)).symm

/-- The forward local map of the twisted family is a bijection of triples. -/
theorem map_bijective (hsq : ∀ g : G, g ^ 2 = 1 → g = 1) : Function.Bijective (map G τ) :=
  Function.bijective_iff_has_inverse.mpr
    ⟨invMap G τ, invMap_map G τ hsq, map_invMap G τ hsq⟩

/-! ### Refutations -/

/-- The two-sided claim fails on the twisted carrier: invertible blocks, the original local
iff, reverse uniqueness, and differing tetrahedron paths. -/
theorem not_twoSidedClaim (hsq : ∀ g : G, g ^ 2 = 1 → g = 1) (hτ : τ ≠ 1) :
    ¬ TwoSidedClaim K (G × K) := fun h ↦
  not_isTetrahedronMap G τ hτ
    (h (block G τ) (map G τ) (block_det_ne_zero G τ) (local_iff_map G τ hsq)
      (existsUnique_input G τ hsq))

/-- The inclusion-family form of the same failure. -/
theorem not_twoSidedInclusionClaim (hsq : ∀ g : G, g ^ 2 = 1 → g = 1) (hτ : τ ≠ 1) :
    ¬ TwoSidedInclusionClaim K := fun h ↦
  not_twoSidedClaim G τ hsq hτ (twoSidedClaim_of_inclusion h (G × K))

/-- Over a finite field, the twisted family gives a finite set of invertible upper-triangular
matrices whose inclusion family is uniquely solvable in both directions and whose local map is
not a tetrahedron map. -/
theorem exists_twoSided_finite_failure [Finite K] (hsq : ∀ g : G, g ^ 2 = 1 → g = 1)
    (hτ : τ ≠ 1) :
    ∃ S : Set (Matrix (Fin 2) (Fin 2) K), S.Finite ∧ Nat.card S = Nat.card G * Nat.card K ∧
      (∀ M ∈ S, M.det ≠ 0) ∧ (∀ M ∈ S, M 1 0 = 0) ∧
      ∃ R : Triple S → Triple S,
        (∀ q q', LocalEquation Subtype.val q q' ↔ q' = R q) ∧
        (∀ q' : Triple S, ∃! q : Triple S, LocalEquation Subtype.val q q') ∧
        ¬ IsTetrahedronMap R := by
  refine ⟨Set.range (block G τ), Set.finite_range _, card_blocks G τ, ?_, ?_,
    reducedMap (block G τ) (map G τ),
    reduced_local_iff (block G τ) (map G τ) (local_iff_map G τ hsq),
    reduced_existsUnique_input (block G τ) (existsUnique_input G τ hsq),
    fun h ↦ not_isTetrahedronMap G τ hτ
      ((reduced_isTetrahedronMap_iff (block G τ) (map G τ) (local_iff_map G τ hsq)).mp h)⟩
  · rintro _ ⟨x, rfl⟩
    exact block_det_ne_zero G τ x
  · rintro _ ⟨x, rfl⟩
    rfl

/-- The finite two-sided claim fails for a finite field with a nontrivial subgroup of units
without elements of order two. -/
theorem not_twoSidedFiniteInclusionClaim [Finite K] (hsq : ∀ g : G, g ^ 2 = 1 → g = 1)
    (hτ : τ ≠ 1) : ¬ TwoSidedFiniteInclusionClaim K := by
  intro h
  obtain ⟨S, hfin, -, hdet, -, R, hloc, hrev, hte⟩ := exists_twoSided_finite_failure G τ hsq hτ
  exact hte (h S hfin hdet R hloc hrev)

end Reverse

/-! ### Fields with a suitable unit -/

section Fields

variable {K : Type*} [Field K]

/-- A cyclic group with a generator of infinite order has no element of order two. -/
theorem zpowers_sq_eq_one_of_not_isOfFinOrder {M : Type*} [Group M] (g : M)
    (hg : ¬ IsOfFinOrder g) (h : Subgroup.zpowers g) (h2 : h ^ 2 = 1) : h = 1 := by
  obtain ⟨n, hn⟩ := Subgroup.mem_zpowers_iff.mp h.2
  have hinj := injective_zpow_iff_not_isOfFinOrder.mpr hg
  have e : g ^ (2 * n) = g ^ (0 : ℤ) := by
    rw [zpow_zero, mul_comm, zpow_mul, hn]
    exact_mod_cast congrArg Subtype.val h2
  have hn0 : n = 0 := by
    have := hinj e
    omega
  apply Subtype.ext
  rw [← hn, hn0, zpow_zero]
  rfl

/-- A unit `g ≠ 1` of odd order refutes the two-sided claim on the carrier `⟨g⟩ × K`. -/
theorem not_twoSidedClaim_of_odd_orderOf (g : Kˣ) (hg : g ≠ 1) (hodd : Odd (orderOf g)) :
    ¬ TwoSidedClaim K (Subgroup.zpowers g × K) :=
  not_twoSidedClaim (Subgroup.zpowers g) ⟨g, Subgroup.mem_zpowers g⟩
    (zpowers_sq_eq_one g hodd) (fun h ↦ hg (congrArg Subtype.val h))

/-- A unit of infinite order refutes the two-sided claim on the carrier `⟨g⟩ × K`. -/
theorem not_twoSidedClaim_of_not_isOfFinOrder (g : Kˣ) (hg : ¬ IsOfFinOrder g) :
    ¬ TwoSidedClaim K (Subgroup.zpowers g × K) :=
  not_twoSidedClaim (Subgroup.zpowers g) ⟨g, Subgroup.mem_zpowers g⟩
    (zpowers_sq_eq_one_of_not_isOfFinOrder g hg)
    (fun h ↦ hg (by
      have : g = 1 := congrArg Subtype.val h
      rw [this]
      exact IsOfFinOrder.one))

/-- In characteristic zero the unit `2` has infinite order. -/
theorem two_not_isOfFinOrder [CharZero K] :
    ¬ IsOfFinOrder (Units.mk0 (2 : K) two_ne_zero) := by
  rw [isOfFinOrder_iff_pow_eq_one]
  rintro ⟨n, hn, h⟩
  have h' : ((2 ^ n : ℕ) : K) = 1 := by
    have := congrArg Units.val h
    simpa using this
  have h'' : 2 ^ n = 1 := by exact_mod_cast h'
  rw [Nat.pow_eq_one] at h''
  omega

/-- T-REV fails over every field of characteristic zero, on the carrier `⟨2⟩ × K`. -/
theorem not_twoSidedClaim_of_charZero [CharZero K] :
    ¬ TwoSidedClaim K (Subgroup.zpowers (Units.mk0 (2 : K) two_ne_zero) × K) :=
  not_twoSidedClaim_of_not_isOfFinOrder _ two_not_isOfFinOrder

/-- T-REV fails over the rationals. -/
theorem not_twoSidedClaim_rat :
    ¬ TwoSidedClaim ℚ (Subgroup.zpowers (Units.mk0 (2 : ℚ) two_ne_zero) × ℚ) :=
  not_twoSidedClaim_of_charZero

/-- A unit of odd order other than one refutes the finite two-sided claim. -/
theorem not_twoSidedFiniteInclusionClaim_of_odd_orderOf [Finite K] (g : Kˣ) (hg : g ≠ 1)
    (hodd : Odd (orderOf g)) : ¬ TwoSidedFiniteInclusionClaim K :=
  not_twoSidedFiniteInclusionClaim (Subgroup.zpowers g) ⟨g, Subgroup.mem_zpowers g⟩
    (zpowers_sq_eq_one g hodd) (fun h ↦ hg (congrArg Subtype.val h))

/-- An odd prime divisor of `|K| - 1` refutes the finite two-sided claim. -/
theorem not_twoSidedFiniteInclusionClaim_of_prime_dvd [Finite K] {ℓ : ℕ} (hℓ : ℓ.Prime)
    (hodd : Odd ℓ) (hdvd : ℓ ∣ Nat.card K - 1) : ¬ TwoSidedFiniteInclusionClaim K := by
  have := Fact.mk hℓ
  obtain ⟨g, hg⟩ := exists_prime_orderOf_dvd_card' (G := Kˣ) ℓ (by rwa [Nat.card_units])
  have hg1 : g ≠ 1 := by
    rintro rfl
    rw [orderOf_one] at hg
    exact hℓ.ne_one hg.symm
  exact not_twoSidedFiniteInclusionClaim_of_odd_orderOf g hg1 (hg ▸ hodd)

/-- The finite two-sided claim fails for every finite field whose order is not `2 ^ k + 1`. -/
theorem not_twoSidedFiniteInclusionClaim_of_card [Finite K]
    (h : ¬ ∃ k, Nat.card K = 2 ^ k + 1) : ¬ TwoSidedFiniteInclusionClaim K := by
  obtain ⟨k, hk⟩ | ⟨p, hp, hdvd, hodd⟩ := (Nat.card K - 1).eq_two_pow_or_exists_odd_prime_and_dvd
  · have hpos : 0 < Nat.card K := Nat.card_pos
    exact absurd ⟨k, by omega⟩ h
  · exact not_twoSidedFiniteInclusionClaim_of_prime_dvd hp hodd hdvd

/-- The finite two-sided claim fails over the field with four elements. -/
theorem not_twoSidedFiniteInclusionClaim_galoisField_four :
    ¬ TwoSidedFiniteInclusionClaim (GaloisField 2 2) :=
  not_twoSidedFiniteInclusionClaim_of_prime_dvd Nat.prime_three (by decide)
    (by rw [GaloisField.card 2 2 (by norm_num)]; norm_num)

end Fields

section ZModSeven

local instance : Fact (Nat.Prime 7) := ⟨by norm_num⟩

/-- The finite two-sided claim fails over the prime field with seven elements. -/
theorem not_twoSidedFiniteInclusionClaim_zmod_seven :
    ¬ TwoSidedFiniteInclusionClaim (ZMod 7) :=
  not_twoSidedFiniteInclusionClaim_of_prime_dvd Nat.prime_three (by decide)
    (by rw [Nat.card_zmod]; norm_num)

/-- The finite-field form of T-REV is false. -/
theorem not_twoSidedFiniteConjecture : ¬ TwoSidedFiniteConjecture := fun h ↦
  not_twoSidedFiniteInclusionClaim_zmod_seven (h (ZMod 7))

end ZModSeven

/-- The registered question T-REV has a negative answer. -/
theorem not_twoSidedObligation : ¬ TwoSidedObligation := fun h ↦
  not_twoSidedClaim_rat (h ℚ _)

end IntegrableSystems.Simplex.TGL2Finite
