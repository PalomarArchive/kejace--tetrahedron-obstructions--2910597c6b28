module

public import IntegrableSystems.Simplex.GaugeClass2.Rigid

/-!
# One-sided rigidity: the six-factor product is injective and `R` is a tetrahedron map

A test of S-CLASS-DIM (`atlas/data/conjectures.json`) on families where the tetrahedron equation
holds. A shared family `A : X → M₂(K)` is *right rigid* if right multiplication by an invertible
diagonal matrix maps a block of the family into the family only when that matrix is the identity,
and *left rigid* in the same way for left multiplication.

The gauge torus `Gauge6` acts on slot `0` by right multiplication only and on slot `5` by left
multiplication only (`GaugeClass.act6`). Once the scalars of one slot are trivial, the next slot
is again acted on from one side only. So for a right-rigid (or left-rigid) family every gauge
element relating two label tuples of the family is trivial, with no condition on the tuples:

* `eq_one_of_rightRigid`, `eq_one_of_leftRigid`;
* `injOn_of_rightRigid`, `injOn_of_leftRigid`: for an injective family with invertible blocks the
  canonical six-factor product is injective on the states whose labels lie in `Omega6`;
* `tetrahedron_of_rightRigid`, `tetrahedron_of_leftRigid`: with the original local iff and
  `Omega6` at every left endpoint, `R` is a tetrahedron map
  (`GaugeClass.isTetrahedronMap_iff_gauge_trivial`).

Instance: the constant-determinant monomial surfaces `{det = κ, a^(n+1) d^n = γ}` and
`{det = κ, a^n d^(n+1) = γ}` (`κ, γ ≠ 0`), which satisfied the tetrahedron equation at all 478
tested states (`scripts/cas/tgl2_bir_surface2/te_sk.py`), are right rigid
(`rightRigid_of_det_monomial`, `rightRigid_of_det_monomial'`). For `n ≥ 1` both diagonal entries
are nonzero, so every state lies in `Omega6`; the product is injective on all of `X⁶`
(`injective_of_det_monomial`) and `R` is a tetrahedron map (`tetrahedron_of_det_monomial`,
`tetrahedron_of_det_monomial'`). For these families the residual group of S-CLASS-DIM is trivial
and its prediction holds.

The local iff is assumed for every input, as in `TGL2BirCurve` (the pointwise form of
birationality); the theorems hold over every field.
-/

@[expose] public section

namespace IntegrableSystems.Simplex.SClassDimTest

open Matrix GroupTetrahedronMaps RefactorizationPrinciple TrackT.LaxEmbeddingBridge
open TrackT.LaxOutputSeparation GaugeClass GaugeClass2

variable {K X : Type*} [Field K]

/-- Right rigidity: `A y = A x · diag(α, β)` forces `α = β = 1`. -/
def RightRigid (A : X → Matrix (Fin 2) (Fin 2) K) : Prop :=
  ∀ (x y : X) (α β : Kˣ), A y = A x * dg (α : K) (β : K) → α = 1 ∧ β = 1

/-- Left rigidity: `A y = diag(α, β) · A x` forces `α = β = 1`. -/
def LeftRigid (A : X → Matrix (Fin 2) (Fin 2) K) : Prop :=
  ∀ (x y : X) (α β : Kˣ), A y = dg (α : K) (β : K) * A x → α = 1 ∧ β = 1

variable {A : X → Matrix (Fin 2) (Fin 2) K}

private theorem gauge_eq_one {p q : Fin 4 → Kˣ} (hp : ∀ r, p r = 1) (hq : ∀ r, q r = 1) :
    ((p, q) : Gauge6 K) = 1 := by
  have h1 : p = 1 := funext hp
  have h2 : q = 1 := funext hq
  rw [h1, h2]
  rfl

/-- For a right-rigid family, a gauge element relating two label tuples is trivial. -/
theorem eq_one_of_rightRigid (hR : RightRigid A) {s t : State X} {g : Gauge6 K}
    (hg : labels A t = act6 g (labels A s)) : g = 1 := by
  obtain ⟨p, q⟩ := g
  have h0 : A (t 0) = A (s 0) * dg (p 0 : K) (p 1 : K) := congrFun hg 0
  obtain ⟨e0, e1⟩ := hR _ _ _ _ h0
  have h1 : A (t 1) = dg (((p 0)⁻¹ : Kˣ) : K) 1 * A (s 1) * dg (q 0 : K) (p 2 : K) :=
    congrFun hg 1
  rw [e0, inv_one, Units.val_one, dg_one_one, one_mul] at h1
  obtain ⟨f0, e2⟩ := hR _ _ _ _ h1
  have h2 : A (t 2) = dg (((p 1)⁻¹ : Kˣ) : K) (((p 2)⁻¹ : Kˣ) : K) * A (s 2) *
      dg (q 1 : K) (q 2 : K) := congrFun hg 2
  rw [e1, e2, inv_one, Units.val_one, dg_one_one, one_mul] at h2
  obtain ⟨f1, f2⟩ := hR _ _ _ _ h2
  have h3 : A (t 3) = dg (((q 0)⁻¹ : Kˣ) : K) 1 * A (s 3) * dg 1 (p 3 : K) := congrFun hg 3
  rw [f0, inv_one, Units.val_one, dg_one_one, one_mul] at h3
  obtain ⟨-, e3⟩ := hR (s 3) (t 3) 1 (p 3) (by rw [Units.val_one]; exact h3)
  have h4 : A (t 4) = dg (((q 1)⁻¹ : Kˣ) : K) (((p 3)⁻¹ : Kˣ) : K) * A (s 4) *
      dg 1 (q 3 : K) := congrFun hg 4
  rw [f1, e3, inv_one, Units.val_one, dg_one_one, one_mul] at h4
  obtain ⟨-, f3⟩ := hR (s 4) (t 4) 1 (q 3) (by rw [Units.val_one]; exact h4)
  refine gauge_eq_one (fun r ↦ ?_) (fun r ↦ ?_) <;> fin_cases r
  exacts [e0, e1, e2, e3, f0, f1, f2, f3]

/-- For a left-rigid family, a gauge element relating two label tuples is trivial. -/
theorem eq_one_of_leftRigid (hL : LeftRigid A) {s t : State X} {g : Gauge6 K}
    (hg : labels A t = act6 g (labels A s)) : g = 1 := by
  obtain ⟨p, q⟩ := g
  have h5 : A (t 5) = dg (((q 2)⁻¹ : Kˣ) : K) (((q 3)⁻¹ : Kˣ) : K) * A (s 5) := congrFun hg 5
  obtain ⟨a2, a3⟩ := hL _ _ _ _ h5
  have f2 : q 2 = 1 := inv_eq_one.mp a2
  have f3 : q 3 = 1 := inv_eq_one.mp a3
  have h4 : A (t 4) = dg (((q 1)⁻¹ : Kˣ) : K) (((p 3)⁻¹ : Kˣ) : K) * A (s 4) *
      dg 1 (q 3 : K) := congrFun hg 4
  rw [f3, Units.val_one, dg_one_one, mul_one] at h4
  obtain ⟨a1, b3⟩ := hL _ _ _ _ h4
  have f1 : q 1 = 1 := inv_eq_one.mp a1
  have e3 : p 3 = 1 := inv_eq_one.mp b3
  have h3 : A (t 3) = dg (((q 0)⁻¹ : Kˣ) : K) 1 * A (s 3) * dg 1 (p 3 : K) := congrFun hg 3
  rw [e3, Units.val_one, dg_one_one, mul_one] at h3
  obtain ⟨a0, -⟩ := hL (s 3) (t 3) (q 0)⁻¹ 1 (by rw [Units.val_one]; exact h3)
  have f0 : q 0 = 1 := inv_eq_one.mp a0
  have h2 : A (t 2) = dg (((p 1)⁻¹ : Kˣ) : K) (((p 2)⁻¹ : Kˣ) : K) * A (s 2) *
      dg (q 1 : K) (q 2 : K) := congrFun hg 2
  rw [f1, f2, Units.val_one, dg_one_one, mul_one] at h2
  obtain ⟨b1, b2⟩ := hL _ _ _ _ h2
  have e1 : p 1 = 1 := inv_eq_one.mp b1
  have e2 : p 2 = 1 := inv_eq_one.mp b2
  have h1 : A (t 1) = dg (((p 0)⁻¹ : Kˣ) : K) 1 * A (s 1) * dg (q 0 : K) (p 2 : K) :=
    congrFun hg 1
  rw [f0, e2, Units.val_one, dg_one_one, mul_one] at h1
  obtain ⟨b0, -⟩ := hL (s 1) (t 1) (p 0)⁻¹ 1 (by rw [Units.val_one]; exact h1)
  have e0 : p 0 = 1 := inv_eq_one.mp b0
  refine gauge_eq_one (fun r ↦ ?_) (fun r ↦ ?_) <;> fin_cases r
  exacts [e0, e1, e2, e3, f0, f1, f2, f3]

/-! ### Injective products and the tetrahedron equation -/

section Consequences

variable (hdet : ∀ x, (A x).det ≠ 0)
include hdet

private theorem injOn_of_eq_one (hinj : Function.Injective A)
    (h1 : ∀ {s t : State X} {g : Gauge6 K}, labels A t = act6 g (labels A s) → g = 1) :
    Set.InjOn (canonicalProduct (factor A)) {t : State X | Omega6 (labels A t)} :=
  (injOn_iff_meets_orbits_once A hdet _ fun _ h ↦ h).mpr fun t _ t' _ g hg ↦ by
    have hg1 := h1 hg
    subst hg1
    rw [act6_one] at hg
    funext i
    exact hinj (congrFun hg i)

/-- A right-rigid injective family has an injective six-factor product on the states with labels
in `Omega6`. -/
theorem injOn_of_rightRigid (hinj : Function.Injective A) (hR : RightRigid A) :
    Set.InjOn (canonicalProduct (factor A)) {t : State X | Omega6 (labels A t)} :=
  injOn_of_eq_one hdet hinj fun hg ↦ eq_one_of_rightRigid hR hg

/-- A left-rigid injective family has an injective six-factor product on the states with labels
in `Omega6`. -/
theorem injOn_of_leftRigid (hinj : Function.Injective A) (hL : LeftRigid A) :
    Set.InjOn (canonicalProduct (factor A)) {t : State X | Omega6 (labels A t)} :=
  injOn_of_eq_one hdet hinj fun hg ↦ eq_one_of_leftRigid hL hg

variable (R : Triple X → Triple X) (h : ∀ q q', LocalEquation A q q' ↔ q' = R q)
  (hΩ : ∀ s, Omega6 (labels A (leftPath R s)))
include h hΩ

/-- A right-rigid family whose left endpoints lie in `Omega6` has a tetrahedron map. -/
theorem tetrahedron_of_rightRigid (hR : RightRigid A) : IsTetrahedronMap R :=
  (isTetrahedronMap_iff_gauge_trivial A R h hdet hΩ).mpr fun _ _ hg ↦ eq_one_of_rightRigid hR hg

/-- A left-rigid family whose left endpoints lie in `Omega6` has a tetrahedron map. -/
theorem tetrahedron_of_leftRigid (hL : LeftRigid A) : IsTetrahedronMap R :=
  (isTetrahedronMap_iff_gauge_trivial A R h hdet hΩ).mpr fun _ _ hg ↦ eq_one_of_leftRigid hL hg

end Consequences

/-! ### Constant-determinant monomial surfaces -/

section Monomial

private theorem prod_eq_one_of_det {κ : K} (hκ : κ ≠ 0) (hdetA : ∀ x, (A x).det = κ)
    {x y : X} {α β : Kˣ} (hxy : A y = A x * dg (α : K) (β : K)) : (α : K) * β = 1 := by
  have hd : κ * 1 = κ * ((α : K) * β) := by
    rw [mul_one]
    calc κ = (A y).det := (hdetA y).symm
      _ = κ * ((α : K) * β) := by rw [hxy, det_mul, det_dg, hdetA x]
  exact (mul_left_cancel₀ hκ hd).symm

/-- `{det = κ, a^(n+1) d^n = γ}` is right rigid. -/
theorem rightRigid_of_det_monomial {κ γ : K} (hκ : κ ≠ 0) (hγ : γ ≠ 0) (n : ℕ)
    (hdetA : ∀ x, (A x).det = κ) (hm : ∀ x, A x 0 0 ^ (n + 1) * A x 1 1 ^ n = γ) :
    RightRigid A := by
  intro x y α β hxy
  have hab := prod_eq_one_of_det hκ hdetA hxy
  have h00 : A y 0 0 = A x 0 0 * α := by rw [hxy]; simp
  have h11 : A y 1 1 = A x 1 1 * β := by rw [hxy]; simp
  have hm' : γ * 1 = γ * (α : K) :=
    calc γ * 1 = A y 0 0 ^ (n + 1) * A y 1 1 ^ n := by rw [mul_one, hm y]
      _ = (A x 0 0 ^ (n + 1) * A x 1 1 ^ n) * ((α : K) * ((α : K) * β) ^ n) := by
        rw [h00, h11]; ring
      _ = γ * (α : K) := by rw [hm x, hab, one_pow, mul_one]
  have ha : (α : K) = 1 := (mul_left_cancel₀ hγ hm').symm
  have hb : (β : K) = 1 := by rw [ha, one_mul] at hab; exact hab
  exact ⟨Units.ext ha, Units.ext hb⟩

/-- `{det = κ, a^n d^(n+1) = γ}` is right rigid. -/
theorem rightRigid_of_det_monomial' {κ γ : K} (hκ : κ ≠ 0) (hγ : γ ≠ 0) (n : ℕ)
    (hdetA : ∀ x, (A x).det = κ) (hm : ∀ x, A x 0 0 ^ n * A x 1 1 ^ (n + 1) = γ) :
    RightRigid A := by
  intro x y α β hxy
  have hab := prod_eq_one_of_det hκ hdetA hxy
  have h00 : A y 0 0 = A x 0 0 * α := by rw [hxy]; simp
  have h11 : A y 1 1 = A x 1 1 * β := by rw [hxy]; simp
  have hm' : γ * 1 = γ * (β : K) :=
    calc γ * 1 = A y 0 0 ^ n * A y 1 1 ^ (n + 1) := by rw [mul_one, hm y]
      _ = (A x 0 0 ^ n * A x 1 1 ^ (n + 1)) * ((β : K) * ((α : K) * β) ^ n) := by
        rw [h00, h11]; ring
      _ = γ * (β : K) := by rw [hm x, hab, one_pow, mul_one]
  have hb : (β : K) = 1 := (mul_left_cancel₀ hγ hm').symm
  have ha : (α : K) = 1 := by rw [hb, mul_one] at hab; exact hab
  exact ⟨Units.ext ha, Units.ext hb⟩

private theorem omega6_of_diag {κ : K} (hκ : κ ≠ 0) (hdetA : ∀ x, (A x).det = κ)
    (ha : ∀ x, A x 0 0 ≠ 0) (hd : ∀ x, A x 1 1 ≠ 0) (s : State X) : Omega6 (labels A s) :=
  ⟨fun _ ↦ (hdetA _).trans_ne hκ, ha _, hd _, ha _, hd _, ha _, hd _⟩

/-- On `{det = κ, a^(n+1) d^n = γ}` with `n ≥ 1` every state lies in `Omega6`. -/
theorem omega6_of_det_monomial {κ γ : K} (hκ : κ ≠ 0) (hγ : γ ≠ 0) {n : ℕ} (hn : 0 < n)
    (hdetA : ∀ x, (A x).det = κ) (hm : ∀ x, A x 0 0 ^ (n + 1) * A x 1 1 ^ n = γ)
    (s : State X) : Omega6 (labels A s) :=
  omega6_of_diag hκ hdetA (fun x h0 ↦ hγ (by rw [← hm x, h0]; simp))
    (fun x h0 ↦ hγ (by rw [← hm x, h0, zero_pow hn.ne', mul_zero])) s

/-- On `{det = κ, a^n d^(n+1) = γ}` with `n ≥ 1` every state lies in `Omega6`. -/
theorem omega6_of_det_monomial' {κ γ : K} (hκ : κ ≠ 0) (hγ : γ ≠ 0) {n : ℕ} (hn : 0 < n)
    (hdetA : ∀ x, (A x).det = κ) (hm : ∀ x, A x 0 0 ^ n * A x 1 1 ^ (n + 1) = γ)
    (s : State X) : Omega6 (labels A s) :=
  omega6_of_diag hκ hdetA (fun x h0 ↦ hγ (by rw [← hm x, h0, zero_pow hn.ne', zero_mul]))
    (fun x h0 ↦ hγ (by rw [← hm x, h0]; simp)) s

/-- **S-CLASS-DIM holds on the monomial surfaces.** For an injective family on
`{det = κ, a^(n+1) d^n = γ}`, `n ≥ 1`, the six-factor product is injective on all of `X⁶`. -/
theorem injective_of_det_monomial {κ γ : K} (hκ : κ ≠ 0) (hγ : γ ≠ 0) {n : ℕ} (hn : 0 < n)
    (hdetA : ∀ x, (A x).det = κ) (hm : ∀ x, A x 0 0 ^ (n + 1) * A x 1 1 ^ n = γ)
    (hinj : Function.Injective A) : Function.Injective (canonicalProduct (factor A)) :=
  fun s t hst ↦ injOn_of_rightRigid (fun x ↦ (hdetA x).trans_ne hκ) hinj
    (rightRigid_of_det_monomial hκ hγ n hdetA hm)
    (omega6_of_det_monomial hκ hγ hn hdetA hm s) (omega6_of_det_monomial hκ hγ hn hdetA hm t) hst

/-- **The monomial surfaces `{det = κ, a^(n+1) d^n = γ}`, `n ≥ 1`, have tetrahedron maps**
(original local iff). -/
theorem tetrahedron_of_det_monomial {κ γ : K} (hκ : κ ≠ 0) (hγ : γ ≠ 0) {n : ℕ} (hn : 0 < n)
    (hdetA : ∀ x, (A x).det = κ) (hm : ∀ x, A x 0 0 ^ (n + 1) * A x 1 1 ^ n = γ)
    (R : Triple X → Triple X) (h : ∀ q q', LocalEquation A q q' ↔ q' = R q) :
    IsTetrahedronMap R :=
  tetrahedron_of_rightRigid (fun x ↦ (hdetA x).trans_ne hκ) R h
    (fun _ ↦ omega6_of_det_monomial hκ hγ hn hdetA hm _)
    (rightRigid_of_det_monomial hκ hγ n hdetA hm)

/-- **The monomial surfaces `{det = κ, a^n d^(n+1) = γ}`, `n ≥ 1`, have tetrahedron maps**
(original local iff). -/
theorem tetrahedron_of_det_monomial' {κ γ : K} (hκ : κ ≠ 0) (hγ : γ ≠ 0) {n : ℕ} (hn : 0 < n)
    (hdetA : ∀ x, (A x).det = κ) (hm : ∀ x, A x 0 0 ^ n * A x 1 1 ^ (n + 1) = γ)
    (R : Triple X → Triple X) (h : ∀ q q', LocalEquation A q q' ↔ q' = R q) :
    IsTetrahedronMap R :=
  tetrahedron_of_rightRigid (fun x ↦ (hdetA x).trans_ne hκ) R h
    (fun _ ↦ omega6_of_det_monomial' hκ hγ hn hdetA hm _)
    (rightRigid_of_det_monomial' hκ hγ n hdetA hm)

end Monomial

end IntegrableSystems.Simplex.SClassDimTest
