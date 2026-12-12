module

public import IntegrableSystems.Simplex.GaugeClass.Tetrahedron

/-!
# A tetrahedron map whose six-factor product is not injective on reachable states

This file tests the "only if" half of the sharpened form S-CLASS-DIM ("a shared family with
birational local map gives a tetrahedron map iff the canonical six-factor product is injective
on reachable states"). It does so in the set-theoretic, all-input form used throughout the
repository, where the labels form an arbitrary carrier.

Let `H` be a subgroup of `Kˣ` without elements of order two: for instance `H = Kˣ` when `K` has
characteristic two (`noTwoTorsion_of_charTwo`), or the positive rationals inside `ℚˣ`. The
shared family is the scalar family `A(x) = x · 1 = [[x, 0], [0, x]]` on `X = H`. Then:

* `scalar_local_iff`: the original local iff holds with `R = id` (unique output and unique input
  for every triple). The three local equations are `uv = xy`, `uw = xz`, `vw = yz`, so
  `(u/x)² = 1` and `u = x`.
* `scalar_isTetrahedronMap`: `R = id` is a tetrahedron map, and every state is reachable
  (`leftPath_id`).
* `scalar_prod_not_injective`: for every `c ∈ H` with `c ≠ 1`, the states `(1, …, 1)` and
  `(c, c⁻¹, 1, 1, c⁻¹, c)` are distinct and have the same canonical six-factor product. The
  second is the image of the first under a nontrivial element of `Gauge6`
  (`scalar_gauge_witness`): the family is preserved by a two-dimensional subtorus of the gauge
  that commutes with the local map.

So in this form "only if" fails, also in characteristic zero. Over an algebraically closed field
of characteristic zero this family is excluded from the algebraic form of S-CLASS-DIM, because
`(-x, -y, -z)` is a second local output. In characteristic two the family is algebraic
(`X = 𝔾ₘ`), its local map is the identity, and the product map `X⁶ → GL₄` has two-dimensional
fibres. Any algebraic form of the conjecture must therefore exclude this case, for example by
excluding a positive-dimensional part of the gauge that preserves the family and commutes with
the local map, or by requiring separable local fibres.
-/

@[expose] public section

namespace IntegrableSystems.Simplex.GaugeClass

open Matrix GroupTetrahedronMaps RefactorizationPrinciple TrackT.LaxEmbeddingBridge

variable {K : Type*} [Field K]

/-- The scalar block `x · 1` of a unit `x` in a subgroup `H ≤ Kˣ`. -/
def scalarBlock (H : Subgroup Kˣ) (x : H) : Matrix (Fin 2) (Fin 2) K :=
  TGL2Finite.tri ((x : Kˣ) : K) 0 ((x : Kˣ) : K)

/-- A subgroup with no element of order two. -/
def NoTwoTorsion (H : Subgroup Kˣ) : Prop := ∀ h : H, h ^ 2 = 1 → h = 1

/-- In characteristic two, the whole unit group has no element of order two. -/
theorem noTwoTorsion_of_charTwo [CharP K 2] : NoTwoTorsion (⊤ : Subgroup Kˣ) := by
  intro h hh
  have e : ((h : Kˣ) : K) ^ 2 = 1 := by
    have := congrArg (fun u : (⊤ : Subgroup Kˣ) ↦ (((u : Kˣ) : K))) hh
    simpa using this
  have e' : (((h : Kˣ) : K) - 1) ^ 2 = 0 := by
    have h2 : (2 : K) = 0 := CharP.cast_eq_zero K 2
    linear_combination e - (((h : Kˣ) : K) - 1) * h2
  have e'' : ((h : Kˣ) : K) = 1 := by
    have := pow_eq_zero_iff (n := 2) (by norm_num) |>.mp e'
    exact sub_eq_zero.mp this
  exact Subtype.ext (Units.ext e'')

/-- In an ordered field, the positive units have no element of order two. -/
theorem noTwoTorsion_posSubgroup (F : Type*) [Field F] [LinearOrder F] [IsStrictOrderedRing F] :
    NoTwoTorsion (Units.posSubgroup F) := by
  intro h hh
  have e : ((h : Fˣ) : F) ^ 2 = 1 := by
    have := congrArg (fun u : Units.posSubgroup F ↦ (((u : Fˣ) : F))) hh
    simpa using this
  have hpos : (0 : F) < ((h : Fˣ) : F) := (Units.mem_posSubgroup _).mp h.2
  have e' : (((h : Fˣ) : F) - 1) * (((h : Fˣ) : F) + 1) = 0 := by linear_combination e
  have e'' : ((h : Fˣ) : F) = 1 :=
    sub_eq_zero.mp ((mul_eq_zero.mp e').resolve_right (by positivity))
  exact Subtype.ext (Units.ext e'')

private theorem scalar_local_entries (H : Subgroup Kˣ) (q q' : Triple H) :
    LocalEquation (scalarBlock H) q q' ↔
      ((q'.1 : Kˣ) : K) * ((q'.2.1 : Kˣ) : K) = ((q.1 : Kˣ) : K) * ((q.2.1 : Kˣ) : K) ∧
      ((q'.1 : Kˣ) : K) * ((q'.2.2 : Kˣ) : K) = ((q.2.2 : Kˣ) : K) * ((q.1 : Kˣ) : K) ∧
      ((q'.2.1 : Kˣ) : K) * ((q'.2.2 : Kˣ) : K) = ((q.2.1 : Kˣ) : K) * ((q.2.2 : Kˣ) : K) := by
  rw [LocalEquation, scalarBlock, scalarBlock, scalarBlock, scalarBlock, scalarBlock,
    scalarBlock, TGL2Finite.tri_local_iff]
  constructor
  · rintro ⟨e1, -, -, e4, -, e6⟩
    exact ⟨e1, e4, e6⟩
  · rintro ⟨e1, e4, e6⟩
    refine ⟨e1, by ring, by ring, e4, by ring, e6⟩

/-- The original local iff for the scalar family, with the identity as local map. -/
theorem scalar_local_iff (H : Subgroup Kˣ) (hH : NoTwoTorsion H) (q q' : Triple H) :
    LocalEquation (scalarBlock H) q q' ↔ q' = id q := by
  rw [scalar_local_entries]
  obtain ⟨x, y, z⟩ := q
  obtain ⟨u, v, w⟩ := q'
  simp only [id]
  constructor
  · rintro ⟨e1, e2, e3⟩
    have hx := (x : Kˣ).ne_zero
    have hy := (y : Kˣ).ne_zero
    have hz := (z : Kˣ).ne_zero
    have hv := (v : Kˣ).ne_zero
    have hw := (w : Kˣ).ne_zero
    have hsq : (((u : Kˣ) : K) ^ 2 - ((x : Kˣ) : K) ^ 2) * (((v : Kˣ) : K) * ((w : Kˣ) : K)) = 0 := by
      linear_combination ((u : Kˣ) : K) * ((w : Kˣ) : K) * e1 +
        ((y : Kˣ) : K) * ((x : Kˣ) : K) * e2 - ((x : Kˣ) : K) ^ 2 * e3
    have hsq' : ((u : Kˣ) : K) ^ 2 = ((x : Kˣ) : K) ^ 2 := by
      have := (mul_eq_zero.mp hsq).resolve_right (mul_ne_zero hv hw)
      exact sub_eq_zero.mp this
    have hux : u = x := by
      have h1 : (u / x) ^ 2 = 1 := by
        apply Subtype.ext
        apply Units.ext
        simp only [Subgroup.coe_pow, Subgroup.coe_div, Units.val_pow_eq_pow_val,
          Units.val_div_eq_div_val, Subgroup.coe_one, Units.val_one, div_pow]
        rw [hsq', div_self (pow_ne_zero 2 hx)]
      exact div_eq_one.mp (hH _ h1)
    subst hux
    have hvy : ((v : Kˣ) : K) = ((y : Kˣ) : K) := by
      apply mul_left_cancel₀ hx
      linear_combination e1
    have hwz : ((w : Kˣ) : K) = ((z : Kˣ) : K) := by
      apply mul_left_cancel₀ hx
      linear_combination e2
    rw [Subtype.ext (Units.ext hvy), Subtype.ext (Units.ext hwz)]
  · rintro h
    simp only [Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    refine ⟨by ring, by ring, by ring⟩

/-- The identity is a tetrahedron map (here via the diagonal theorem of `TGL2Finite`). -/
theorem scalar_isTetrahedronMap (H : Subgroup Kˣ) (hH : NoTwoTorsion H) :
    IsTetrahedronMap (id : Triple H → Triple H) :=
  TGL2Finite.tetrahedron_of_diagonal (fun x : H ↦ ((x : Kˣ) : K)) (fun x ↦ ((x : Kˣ) : K)) id
    (scalar_local_iff H hH)

/-- Every state is reachable: the left path of the identity is the identity. -/
theorem leftPath_id {Y : Type*} (s : State Y) : leftPath (id : Triple Y → Triple Y) s = s := by
  have hstep (i j k : Fin 6) (t : State Y) : onTriple id i j k t = t := by
    funext l
    simp only [onTriple, readTriple, id, Function.update_apply]
    split_ifs with h1 h2 h3 <;> simp_all
  simp only [leftPath, step₁₂₃, step₁₂₄, step₁₃₄, step₂₃₄, hstep]

/-- The two states of the counterexample. -/
def scalarState₁ (H : Subgroup Kˣ) : State H := fun _ ↦ 1

/-- The second state `(c, c⁻¹, 1, 1, c⁻¹, c)`. -/
def scalarState₂ (H : Subgroup Kˣ) (c : H) : State H := ![c, c⁻¹, 1, 1, c⁻¹, c]

/-- Two distinct reachable states with the same six-factor product. -/
theorem scalar_prod_not_injective (H : Subgroup Kˣ) (c : H) (hc : c ≠ 1) :
    leftPath id (scalarState₁ H) ≠ leftPath id (scalarState₂ H c) ∧
      canonicalProduct (factor (scalarBlock H)) (leftPath id (scalarState₁ H)) =
        canonicalProduct (factor (scalarBlock H)) (leftPath id (scalarState₂ H c)) := by
  rw [leftPath_id, leftPath_id]
  refine ⟨fun h ↦ hc (congrFun h 0).symm, ?_⟩
  unfold scalarBlock
  rw [TGL2Finite.tri_canonicalProduct, TGL2Finite.tri_canonicalProduct]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [scalarState₁, scalarState₂]

/-- The second state is a nontrivial gauge transform of the first. -/
theorem scalar_gauge_witness (H : Subgroup Kˣ) (c : H) (hc : c ≠ 1) :
    ∃ g : Gauge6 K, g ≠ 1 ∧
      labels (scalarBlock H) (scalarState₂ H c) = act6 g (labels (scalarBlock H) (scalarState₁ H)) := by
  refine ⟨(![(c : Kˣ), (c : Kˣ), (c : Kˣ)⁻¹, 1], ![1, (c : Kˣ), (c : Kˣ)⁻¹, (c : Kˣ)⁻¹]),
    ?_, ?_⟩
  · intro h
    apply hc
    have := congrArg (fun g : Gauge6 K ↦ g.1 0) h
    exact Subtype.ext (by simpa using this)
  · funext k
    fin_cases k <;> ext i j <;> fin_cases i <;> fin_cases j <;>
      simp [labels, scalarBlock, TGL2Finite.tri, scalarState₁, scalarState₂, act6, dg]

/-- The characteristic-two instance: labels all of `Kˣ` (the algebraic group `𝔾ₘ`), any unit
`c ≠ 1`. -/
theorem scalar_charTwo_counterexample [CharP K 2] (c : Kˣ) (hc : c ≠ 1) :
    (∀ q q', LocalEquation (scalarBlock (⊤ : Subgroup Kˣ)) q q' ↔ q' = id q) ∧
      IsTetrahedronMap (id : Triple (⊤ : Subgroup Kˣ) → Triple (⊤ : Subgroup Kˣ)) ∧
      ∃ s t : State (⊤ : Subgroup Kˣ), leftPath id s ≠ leftPath id t ∧
        canonicalProduct (factor (scalarBlock (⊤ : Subgroup Kˣ))) (leftPath id s) =
          canonicalProduct (factor (scalarBlock (⊤ : Subgroup Kˣ))) (leftPath id t) :=
  ⟨scalar_local_iff _ noTwoTorsion_of_charTwo, scalar_isTetrahedronMap _ noTwoTorsion_of_charTwo,
    _, _, scalar_prod_not_injective _ ⟨c, Subgroup.mem_top c⟩
      (fun h ↦ hc (congrArg Subtype.val h))⟩

/-- The characteristic-zero instance over `ℚ`, labels the positive rationals, `c = 2`: the
original local iff holds with the identity, the identity is a tetrahedron map, and two distinct
reachable states have the same six-factor product. -/
theorem scalar_rat_counterexample :
    (∀ q q', LocalEquation (scalarBlock (Units.posSubgroup ℚ)) q q' ↔ q' = id q) ∧
      IsTetrahedronMap (id : Triple (Units.posSubgroup ℚ) → Triple (Units.posSubgroup ℚ)) ∧
      ∃ s t : State (Units.posSubgroup ℚ), leftPath id s ≠ leftPath id t ∧
        canonicalProduct (factor (scalarBlock (Units.posSubgroup ℚ))) (leftPath id s) =
          canonicalProduct (factor (scalarBlock (Units.posSubgroup ℚ))) (leftPath id t) := by
  have hH := noTwoTorsion_posSubgroup ℚ
  let c : Units.posSubgroup ℚ :=
    ⟨Units.mk0 2 (by norm_num), (Units.mem_posSubgroup _).mpr (by norm_num)⟩
  have hc : c ≠ 1 := by
    intro h
    have := congrArg (fun u : Units.posSubgroup ℚ ↦ (((u : ℚˣ) : ℚ))) h
    norm_num [c] at this
  exact ⟨scalar_local_iff _ hH, scalar_isTetrahedronMap _ hH,
    _, _, scalar_prod_not_injective _ c hc⟩

end IntegrableSystems.Simplex.GaugeClass
