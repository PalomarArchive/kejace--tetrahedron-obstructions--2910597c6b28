module

public import IntegrableSystems.Simplex.TropicalHirota
public import IntegrableSystems.Simplex.TrackT.HirotaPositive
public import Mathlib.Algebra.Order.Positive.Field
public import Mathlib.RingTheory.HahnSeries.Lex
public import Mathlib.RingTheory.HahnSeries.Summable

/-!
# The tropical Hirota map over every ordered group, by tropicalization

Statements 2, 4 and 5 of the TROP-HIROTA card (`docs/conjectures/sweep-targets.md`), over every
linearly ordered additive commutative group `G`. The library's conventions
(`GroupTetrahedronMaps.IsTetrahedronMap`, the path convention of `TropicalHirota.yang_baxter_int`)
are used throughout.

* Statement 4, the bridge (`tropTriple_map`, `trop_leftPath`, `trop_rightPath`). Let `K` be a
  linearly ordered field and `v : Positive K → G` a map on the positive cone (with its
  multiplication and addition, `Mathlib.Algebra.Order.Positive`) such that
  `v (a * b) = v a + v b` and `v (a + b) = min (v a) (v b)`. Then `v (a⁻¹) = - v a`
  (`val_inv`), and applying `v` coordinatewise to `HirotaPositive.map q` gives
  `TropicalHirota.map` of the image of `q`; the same holds for both four-flip paths.
* `isTetrahedronMap_of_valuation`: if moreover `v` is surjective, `TropicalHirota.map` over `G`
  is a tetrahedron map, as the image of `HirotaPositive.isTetrahedronMap`.
* `hahnVal`: the order of a positive element of `Lex (HahnSeries G ℚ)` (Hahn series ordered by the
  sign of the leading coefficient) is such a surjective valuation.
* `isTetrahedronMap`: statement 2 over every linearly ordered additive commutative group. This
  extends `TropicalHirota.isTetrahedronMap_int` and `isTetrahedronMap_field` with no case split.
* `ybPos`, `ybPos_yang_baxter`: the positive map
  `(u, v) ↦ (v (uv+μ)/(uv+κ), u (uv+κ)/(uv+μ))` is a Yang–Baxter map on the positive cone of
  every linearly ordered field, in the parameter convention of `TropicalHirota.ybStep`.
  `val_ybPos`: a valuation sends it to `ybMap (v κ) (v μ)`.
* `yang_baxter`: statement 5 (Kakei–Nimmo–Willox's ultradiscrete map `ybMap`) is a Yang–Baxter
  map over every linearly ordered additive commutative group, for all parameters and data.

Not proved here: that `ybPos` is the Kakei–Nimmo–Willox H_III^B map in their normalisation (it is
only used as a positive lift of `ybMap`); the identification with the combinatorial R of A₁⁽¹⁾;
any statement about lattice equations or BHCC.
-/

@[expose] public section

namespace IntegrableSystems.Simplex.TropicalHirota

open RefactorizationPrinciple GroupTetrahedronMaps TrackT

variable {G : Type*} [AddCommGroup G] [LinearOrder G] [IsOrderedAddMonoid G]

/-! ## Coordinate maps and supported updates -/

/-- Applying a coordinate map commutes with supported updates when it intertwines the maps. -/
theorem comp_onTriple {X Y : Type*} (f : X → Y) (R : Triple X → Triple X)
    (S : Triple Y → Triple Y) (h : ∀ q : Triple X, (f (R q).1, f (R q).2.1, f (R q).2.2) =
      S (f q.1, f q.2.1, f q.2.2)) (i j k : Fin 6) (s : State X) :
    (fun l ↦ f (onTriple R i j k s l)) = onTriple S i j k (fun l ↦ f (s l)) := by
  funext l
  have hq := h (s i, s j, s k)
  simp only [onTriple, readTriple, ← hq]
  simp only [Function.update_apply]
  split_ifs <;> rfl

/-- An intertwining coordinate map carries the left four-flip path to the left path. -/
theorem comp_leftPath {X Y : Type*} (f : X → Y) (R : Triple X → Triple X)
    (S : Triple Y → Triple Y) (h : ∀ q : Triple X, (f (R q).1, f (R q).2.1, f (R q).2.2) =
      S (f q.1, f q.2.1, f q.2.2)) (s : State X) :
    (fun l ↦ f (leftPath R s l)) = leftPath S (fun l ↦ f (s l)) := by
  simp only [leftPath, step₁₂₃, step₁₂₄, step₁₃₄, step₂₃₄, comp_onTriple f R S h]

/-- An intertwining coordinate map carries the right four-flip path to the right path. -/
theorem comp_rightPath {X Y : Type*} (f : X → Y) (R : Triple X → Triple X)
    (S : Triple Y → Triple Y) (h : ∀ q : Triple X, (f (R q).1, f (R q).2.1, f (R q).2.2) =
      S (f q.1, f q.2.1, f q.2.2)) (s : State X) :
    (fun l ↦ f (rightPath R s l)) = rightPath S (fun l ↦ f (s l)) := by
  simp only [rightPath, step₁₂₃, step₁₂₄, step₁₃₄, step₂₃₄, comp_onTriple f R S h]

/-- Applying a coordinate map commutes with pair updates when it intertwines the maps. -/
theorem comp_onPair {X Y : Type*} (f : X → Y) (R : X × X → X × X) (S : Y × Y → Y × Y)
    (h : ∀ t : X × X, (f (R t).1, f (R t).2) = S (f t.1, f t.2)) (i j : Fin 3)
    (s : Fin 3 → X) : (fun l ↦ f (onPair R i j s l)) = onPair S i j (fun l ↦ f (s l)) := by
  funext l
  have ht := h (s i, s j)
  simp only [onPair, readPair, ← ht]
  simp only [Function.update_apply]
  split_ifs <;> rfl

/-! ## Statement 4: the bridge from the positive Hirota map -/

section Bridge

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- Apply `v` to each coordinate of a triple. -/
def tropTriple (v : HirotaPositive.Positive K → G) (q : Triple (HirotaPositive.Positive K)) :
    Triple G :=
  (v q.1, v q.2.1, v q.2.2)

/-- The positive Hirota map, written with the operations of the positive cone. -/
theorem positive_map_eq (q : Triple (HirotaPositive.Positive K)) :
    HirotaPositive.map q =
      ((q.1 + q.2.2)⁻¹ * q.1 * q.2.1, q.1 + q.2.2, (q.1 + q.2.2)⁻¹ * q.2.2 * q.2.1) :=
  rfl

/-- A multiplicative-to-additive map sends `1` to `0`. -/
theorem val_one_eq_zero (v : HirotaPositive.Positive K → G)
    (hmul : ∀ a b, v (a * b) = v a + v b) : v 1 = 0 := by
  have h := hmul 1 1
  rw [mul_one] at h
  exact left_eq_add.mp h

/-- A multiplicative-to-additive map sends inverses to negatives. -/
theorem val_inv (v : HirotaPositive.Positive K → G)
    (hmul : ∀ a b, v (a * b) = v a + v b) (a : HirotaPositive.Positive K) :
    v a⁻¹ = -v a := by
  have h := hmul a⁻¹ a
  rw [inv_mul_cancel, val_one_eq_zero v hmul] at h
  exact eq_neg_of_add_eq_zero_left h.symm

/-- Statement 4 on one triple: a valuation-like map turns the positive Hirota map into the
tropical Hirota map. -/
theorem tropTriple_map (v : HirotaPositive.Positive K → G)
    (hmul : ∀ a b, v (a * b) = v a + v b) (hadd : ∀ a b, v (a + b) = min (v a) (v b))
    (q : Triple (HirotaPositive.Positive K)) :
    tropTriple v (HirotaPositive.map q) = map (tropTriple v q) := by
  rw [positive_map_eq]
  simp only [tropTriple, map, hmul, hadd, val_inv v hmul]
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> dsimp only <;> abel

/-- Statement 4 on the left path: the coordinatewise image of the positive left path is the
tropical left path of the image. -/
theorem trop_leftPath (v : HirotaPositive.Positive K → G)
    (hmul : ∀ a b, v (a * b) = v a + v b) (hadd : ∀ a b, v (a + b) = min (v a) (v b))
    (s : State (HirotaPositive.Positive K)) :
    (fun l ↦ v (leftPath HirotaPositive.map s l)) = leftPath map (fun l ↦ v (s l)) :=
  comp_leftPath v _ _ (tropTriple_map v hmul hadd) s

/-- Statement 4 on the right path. -/
theorem trop_rightPath (v : HirotaPositive.Positive K → G)
    (hmul : ∀ a b, v (a * b) = v a + v b) (hadd : ∀ a b, v (a + b) = min (v a) (v b))
    (s : State (HirotaPositive.Positive K)) :
    (fun l ↦ v (rightPath HirotaPositive.map s l)) = rightPath map (fun l ↦ v (s l)) :=
  comp_rightPath v _ _ (tropTriple_map v hmul hadd) s

/-- The tetrahedron property transfers from the positive Hirota map along every surjective
valuation-like map. -/
theorem isTetrahedronMap_of_valuation (v : HirotaPositive.Positive K → G)
    (hmul : ∀ a b, v (a * b) = v a + v b) (hadd : ∀ a b, v (a + b) = min (v a) (v b))
    (hsurj : Function.Surjective v) : IsTetrahedronMap (map (G := G)) := by
  intro x
  choose p hp using hsurj
  have hx : x = fun l ↦ v (p (x l)) := funext fun l ↦ (hp (x l)).symm
  rw [hx, ← trop_leftPath v hmul hadd, ← trop_rightPath v hmul hadd,
    HirotaPositive.isTetrahedronMap]

end Bridge

/-! ## Hahn series: a surjective valuation onto every ordered group -/

section Hahn

open HahnSeries

/-- The order of a positive Hahn series, ordered lexicographically (by its leading
coefficient). -/
noncomputable def hahnVal (p : HirotaPositive.Positive (Lex (HahnSeries G ℚ))) : G :=
  (ofLex p.val).order

omit [AddCommGroup G] [IsOrderedAddMonoid G] in
theorem hahn_ne_zero (p : HirotaPositive.Positive (Lex (HahnSeries G ℚ))) : ofLex p.val ≠ 0 :=
  fun h ↦ p.property.ne' (by simpa using congrArg toLex h)

omit [AddCommGroup G] [IsOrderedAddMonoid G] in
theorem hahn_leadingCoeff_pos (p : HirotaPositive.Positive (Lex (HahnSeries G ℚ))) :
    0 < (ofLex p.val).leadingCoeff :=
  leadingCoeff_pos_iff.mpr p.property

/-- The order is additive on products of positive Hahn series. -/
theorem hahnVal_mul (a b : HirotaPositive.Positive (Lex (HahnSeries G ℚ))) :
    hahnVal (a * b) = hahnVal a + hahnVal b := by
  unfold hahnVal
  exact order_mul_of_ne_zero (mul_pos (hahn_leadingCoeff_pos a) (hahn_leadingCoeff_pos b)).ne'

omit [IsOrderedAddMonoid G] in
/-- On positive Hahn series the leading terms cannot cancel, so the order of a sum is the
minimum of the orders. -/
theorem hahnVal_add (a b : HirotaPositive.Positive (Lex (HahnSeries G ℚ))) :
    hahnVal (a + b) = min (hahnVal a) (hahnVal b) := by
  have key : ∀ a b : HirotaPositive.Positive (Lex (HahnSeries G ℚ)),
      hahnVal a ≤ hahnVal b → hahnVal (a + b) ≤ hahnVal a := by
    intro a b hab
    unfold hahnVal at *
    apply order_le_of_coeff_ne_zero
    have ha : 0 < (ofLex a.val).coeff (ofLex a.val).order := by
      rw [← leadingCoeff_eq]; exact hahn_leadingCoeff_pos a
    have hb : 0 ≤ (ofLex b.val).coeff (ofLex a.val).order := by
      rcases hab.lt_or_eq with h | h
      · rw [coeff_eq_zero_of_lt_order h]
      · rw [h, ← leadingCoeff_eq]; exact (hahn_leadingCoeff_pos b).le
    change (ofLex a.val + ofLex b.val).coeff (ofLex a.val).order ≠ 0
    rw [coeff_add]
    exact (add_pos_of_pos_of_nonneg ha hb).ne'
  apply le_antisymm
  · rcases le_total (hahnVal a) (hahnVal b) with h | h
    · rw [min_eq_left h]; exact key a b h
    · rw [min_eq_right h, add_comm]; exact key b a h
  · exact min_order_le_order_add (hahn_ne_zero (a + b))

omit [IsOrderedAddMonoid G] in
/-- Every element of `G` is the order of the positive monomial `single g 1`. -/
theorem hahnVal_surjective : Function.Surjective (hahnVal (G := G)) := by
  intro g
  refine ⟨⟨toLex (single g (1 : ℚ)), ?_⟩, ?_⟩
  · rw [← leadingCoeff_pos_iff]
    simp [leadingCoeff_of_single]
  · simp [hahnVal]

end Hahn

/-- Statement 2 over every linearly ordered additive commutative group: the tropical Hirota map
is a tetrahedron map. -/
theorem isTetrahedronMap : IsTetrahedronMap (map (G := G)) :=
  isTetrahedronMap_of_valuation (hahnVal (G := G)) hahnVal_mul hahnVal_add hahnVal_surjective

/-! ## Statement 5 over every ordered group -/

section PositiveYB

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- A positive lift of `ybMap`: `(u, v) ↦ (v (uv+μ)/(uv+κ), u (uv+κ)/(uv+μ))`. -/
def ybPos (κ μ : HirotaPositive.Positive K)
    (t : HirotaPositive.Positive K × HirotaPositive.Positive K) :
    HirotaPositive.Positive K × HirotaPositive.Positive K :=
  (t.2 * ((t.1 * t.2 + μ) * (t.1 * t.2 + κ)⁻¹), t.1 * ((t.1 * t.2 + κ) * (t.1 * t.2 + μ)⁻¹))

/-- The pair update of `ybPos` at sites `(i, j)`, with the parameters in the order
`(q j, q i)`, as in `ybStep`. -/
def ybPosStep (q : Fin 3 → HirotaPositive.Positive K) (i j : Fin 3) :
    (Fin 3 → HirotaPositive.Positive K) → Fin 3 → HirotaPositive.Positive K :=
  onPair (ybPos (q j) (q i)) i j

/-- The positive lift is a Yang–Baxter map on the positive cone of a linearly ordered field,
in the path convention of `yang_baxter_int`. -/
theorem ybPos_yang_baxter (q x : Fin 3 → HirotaPositive.Positive K) :
    ybPosStep q 1 2 (ybPosStep q 0 2 (ybPosStep q 0 1 x)) =
      ybPosStep q 0 1 (ybPosStep q 0 2 (ybPosStep q 1 2 x)) := by
  have h0 := (x 0).2; have h1 := (x 1).2; have h2 := (x 2).2
  have k0 := (q 0).2; have k1 := (q 1).2; have k2 := (q 2).2
  funext i
  apply Subtype.ext
  fin_cases i <;>
  simp [ybPosStep, onPair, readPair, Function.update, ybPos, Positive.val_mul,
    Positive.coe_add, Positive.coe_inv] <;>
  field_simp <;> ring

/-- `min s m = s − max 0 (s − m)`. -/
theorem min_eq_sub_max (s m : G) : min s m = s - max 0 (s - m) := by
  rcases le_total s m with h | h
  · rw [min_eq_left h, max_eq_left (sub_nonpos.2 h), sub_zero]
  · rw [min_eq_right h, max_eq_right (sub_nonneg.2 h), sub_sub_cancel]

/-- A valuation-like map turns `ybPos κ μ` into `ybMap (v κ) (v μ)`. -/
theorem val_ybPos (v : HirotaPositive.Positive K → G)
    (hmul : ∀ a b, v (a * b) = v a + v b) (hadd : ∀ a b, v (a + b) = min (v a) (v b))
    (κ μ : HirotaPositive.Positive K)
    (t : HirotaPositive.Positive K × HirotaPositive.Positive K) :
    (v (ybPos κ μ t).1, v (ybPos κ μ t).2) = ybMap (v κ) (v μ) (v t.1, v t.2) := by
  simp only [ybPos, ybMap, hmul, hadd, val_inv v hmul, min_eq_sub_max]
  refine Prod.ext ?_ ?_ <;> dsimp only <;> abel

end PositiveYB

/-- Statement 5 over every linearly ordered additive commutative group: `ybMap` is a
Yang–Baxter map in the convention of `yang_baxter_int`, for all parameters and all data. -/
theorem yang_baxter (p x : Fin 3 → G) :
    ybStep p 1 2 (ybStep p 0 2 (ybStep p 0 1 x)) =
      ybStep p 0 1 (ybStep p 0 2 (ybStep p 1 2 x)) := by
  choose P hP using hahnVal_surjective (G := G)
  have key : ∀ (i j : Fin 3) (z : Fin 3 → HirotaPositive.Positive (Lex (HahnSeries G ℚ))),
      ybStep p i j (fun l ↦ hahnVal (z l)) =
        fun l ↦ hahnVal (ybPosStep (fun l ↦ P (p l)) i j z l) := by
    intro i j z
    refine (comp_onPair hahnVal _ _ (fun t ↦ ?_) i j z).symm
    have h := val_ybPos (K := Lex (HahnSeries G ℚ)) hahnVal hahnVal_mul hahnVal_add
      (P (p j)) (P (p i)) t
    rwa [hP, hP] at h
  have hx : x = fun l ↦ hahnVal (P (x l)) := funext fun l ↦ (hP (x l)).symm
  rw [hx]
  simp only [key]
  rw [ybPos_yang_baxter]

end IntegrableSystems.Simplex.TropicalHirota
