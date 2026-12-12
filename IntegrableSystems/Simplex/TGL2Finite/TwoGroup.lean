module

public import IntegrableSystems.Simplex.TGL2Finite.TwoSided
public import IntegrableSystems.Simplex.TGL2Finite.SmallFamilies
public import Mathlib.NumberTheory.Fermat
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic

/-!
# The fields the twisted triangular counterexample does not reach

The twisted triangular families of `TwistedTriangular.lean` refute the shared-family claims
(T-GL2-FIN, T-REV, the invertible inclusion claim) over a field `K` as soon as `K` has a unit
`g ≠ 1` of odd or infinite order. This file identifies exactly the fields without such a unit.

* `exists_unit_iff`: a field has a unit `g ≠ 1` of odd or infinite order if and only if it is
  not a finite field whose order is `2 ^ k + 1`.
* `units_two_group_iff`: for a finite field, every unit has order a power of two exactly when
  the order of the field is `2 ^ k + 1`.
* `card_eq_two_or_nine_or_prime`: such an order is `2`, `9`, or a prime, and in the prime case
  `k = 0` or `k` is a power of two (so the prime is `3` or a Fermat prime `2 ^ 2 ^ m + 1`).
* `exists_unit_of_infinite`: an infinite field always has a unit `g ≠ 1` of odd or infinite
  order (a field whose units all have two-power order has at most `8 (p - 1) + 1` elements).
* `not_twoSidedClaim_of_infinite`, `not_claim_of_infinite`, `not_inclusionClaim_of_infinite`:
  so T-REV and the invertible shared-family claims fail over every infinite field.

So the fields left open by the twisted families are the finite fields of order `2`, `9`, and
the Fermat primes (`3, 5, 17, 257, 65537` are the known ones; whether there are more is open).

Two small positive facts for these fields are also proved. `RigidDiagonal.pair_eq_of_d_eq` and
`RigidDiagonal.pair_eq_of_a_eq`: in a rigid set of diagonal pairs, the pairs are determined by
either entry. `triangular_inclusion_zmod_two`: over the field with two elements every invertible
triangular set with the original local iff is a tetrahedron map (all diagonal entries are `1`).
Non-triangular sets over `ZMod 2`, and all other fields of the list, are not decided here.
-/

@[expose] public section

namespace IntegrableSystems.Simplex.TGL2Finite

open GroupTetrahedronMaps RefactorizationPrinciple
open TrackT TrackT.LaxEmbeddingBridge

/-! ### Prime powers of the form `2 ^ k + 1` -/

private theorem sum_range_pow_mod_two {p : ℕ} (hp : p % 2 = 1) (n : ℕ) :
    (∑ i ∈ Finset.range n, p ^ i) % 2 = n % 2 := by
  rw [Finset.sum_nat_mod]
  have h1 : ∀ i ∈ Finset.range n, p ^ i % 2 = 1 := fun i _ ↦ by
    simp [Nat.pow_mod, hp]
  rw [Finset.sum_congr rfl h1]
  simp

/-- A prime power `p ^ n` (with `n > 0`) of the form `2 ^ k + 1` is `2`, `9`, or the prime
itself. -/
theorem prime_pow_eq_two_pow_add_one {p n k : ℕ} (hp : p.Prime) (hn : 0 < n)
    (h : p ^ n = 2 ^ k + 1) : p ^ n = 2 ∨ p ^ n = 9 ∨ n = 1 := by
  rcases Nat.lt_or_ge n 2 with hn1 | hn2
  · exact Or.inr (Or.inr (by omega))
  rcases hp.eq_two_or_odd' with rfl | hodd
  · left
    rcases k with _ | k
    · simpa using h
    · have h1 : 2 ∣ 2 ^ n := dvd_pow_self 2 (by omega)
      have h2 : 2 ∣ 2 ^ (k + 1) := dvd_pow_self 2 (by omega)
      omega
  have hp3 : 3 ≤ p := by
    rcases hodd with ⟨r, hr⟩
    have := hp.two_le
    omega
  have hp2 : p % 2 = 1 := Nat.odd_iff.mp hodd
  rcases Nat.even_or_odd n with ⟨j, hj⟩ | ⟨j, hj⟩
  · -- `n = 2 j`: `(p ^ j - 1) (p ^ j + 1) = 2 ^ k` forces `p ^ j = 3`
    right; left
    have hj0 : j ≠ 0 := by omega
    have hx3 : 3 ≤ p ^ j := hp3.trans (Nat.le_self_pow hj0 p)
    obtain ⟨y, hy⟩ : ∃ y, p ^ j = y + 1 := ⟨p ^ j - 1, by omega⟩
    have hsq : p ^ n = (y + 1) * (y + 1) := by rw [hj, pow_add, hy]
    have e : y * (y + 2) = 2 ^ k := by
      rw [hsq] at h
      nlinarith
    obtain ⟨r, -, hr⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp (Dvd.intro _ e)
    obtain ⟨s, -, hs⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp (Dvd.intro_left _ e)
    rcases r with _ | _ | r
    · simp at hr; omega
    · rw [hsq]
      simp at hr
      subst hr
      norm_num
    · exfalso
      rw [pow_add] at hr
      rcases s with _ | _ | s
      · simp at hs
      · simp at hs; omega
      · rw [pow_add] at hs
        generalize 2 ^ r = A at hr
        generalize 2 ^ s = B at hs
        omega
  · -- `n` odd: `p ^ n - 1 = (p - 1) (1 + p + ⋯ + p ^ (n - 1))` with an odd factor `> 1`
    exfalso
    set G := ∑ i ∈ Finset.range n, p ^ i with hG
    have hgeom := geom_sum_mul_add (p - 1) n
    rw [Nat.sub_add_cancel hp.one_le] at hgeom
    have e : G * (p - 1) = 2 ^ k := by
      rw [hG]
      omega
    obtain ⟨s, -, hs⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp (Dvd.intro _ e)
    have hodd2 : G % 2 = 1 := by
      rw [hG, sum_range_pow_mod_two hp2]
      omega
    have hG2 : 1 + p ≤ G := by
      have hsub : Finset.range 2 ⊆ Finset.range n := Finset.range_subset_range.mpr hn2
      have := Finset.sum_le_sum_of_subset (f := fun i ↦ p ^ i) hsub
      simpa [Finset.sum_range_succ, add_comm] using this
    rcases s with _ | s
    · simp at hs
      omega
    · rw [pow_succ] at hs
      omega

variable {K : Type*} [Field K]

/-- The order of a finite field of the form `2 ^ k + 1` is `2`, `9` or a prime. -/
theorem card_eq_two_or_nine_or_prime [Finite K] {k : ℕ} (h : Nat.card K = 2 ^ k + 1) :
    Nat.card K = 2 ∨ Nat.card K = 9 ∨ (Nat.card K).Prime := by
  have := Fintype.ofFinite K
  obtain ⟨p, -, n, hp, hcard⟩ := FiniteField.card' K
  rw [Nat.card_eq_fintype_card] at h ⊢
  rw [hcard] at h ⊢
  rcases prime_pow_eq_two_pow_add_one hp n.pos h with h2 | h9 | h1
  · exact Or.inl h2
  · exact Or.inr (Or.inl h9)
  · rw [h1, pow_one]
    exact Or.inr (Or.inr hp)

/-- A prime of the form `2 ^ k + 1` has `k = 0` or `k` a power of two (a Fermat prime). -/
theorem exponent_of_prime_two_pow_add_one {k : ℕ} (h : (2 ^ k + 1).Prime) :
    k = 0 ∨ ∃ m, k = 2 ^ m := by
  rcases Nat.eq_zero_or_pos k with hk | hk
  · exact Or.inl hk
  · exact Or.inr (Nat.pow_of_pow_add_prime (by norm_num) hk.ne' h)

/-- The unit group of a finite field is a `2`-group exactly when the order is `2 ^ k + 1`. -/
theorem units_two_group_iff [Finite K] :
    (∀ g : Kˣ, ∃ j, orderOf g = 2 ^ j) ↔ ∃ k, Nat.card K = 2 ^ k + 1 := by
  have hu : Nat.card Kˣ = Nat.card K - 1 := Nat.card_units K
  have hpos : 0 < Nat.card K := Nat.card_pos
  constructor
  · intro h
    obtain ⟨g, hg⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := Kˣ)
    obtain ⟨j, hj⟩ := h g
    exact ⟨j, by omega⟩
  · rintro ⟨k, hk⟩ g
    have hd : orderOf g ∣ 2 ^ k := by
      have := orderOf_dvd_natCard g
      rwa [hu, hk, Nat.add_sub_cancel] at this
    obtain ⟨j, -, hj⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hd
    exact ⟨j, hj⟩

/-- A unit whose order has an odd prime factor has a power `≠ 1` of odd order. -/
private theorem exists_odd_of_not_two_pow (g : Kˣ) (hfin : IsOfFinOrder g)
    (h : ¬ ∃ j, orderOf g = 2 ^ j) : ∃ g' : Kˣ, g' ≠ 1 ∧ Odd (orderOf g') := by
  rcases (orderOf g).eq_two_pow_or_exists_odd_prime_and_dvd with hj | ⟨ℓ, hℓ, hdvd, hodd⟩
  · exact absurd hj h
  · have hord := orderOf_pow_orderOf_div hfin.orderOf_pos.ne' hdvd
    refine ⟨g ^ (orderOf g / ℓ), fun h1 ↦ ?_, by rw [hord]; exact hodd⟩
    rw [h1, orderOf_one] at hord
    exact hℓ.one_lt.ne hord

/-- A field whose units all have two-power order is finite. In characteristic `p` every unit
lies in a finite subfield whose order is `2 ^ k + 1`, hence `2`, `9` or `p`, so every unit is a
root of `X ^ (8 (p - 1)) - 1`. In characteristic zero the unit `2` has infinite order. -/
theorem finite_of_units_two_group (h : ∀ g : Kˣ, ∃ j, orderOf g = 2 ^ j) : Finite K := by
  classical
  obtain ⟨p, hchar⟩ := CharP.exists K
  rcases CharP.char_is_prime_or_zero K p with hp | hp0
  · have := Fact.mk hp
    let _ : Algebra (ZMod p) K := ZMod.algebra K p
    set N := 8 * (p - 1) with hN
    have hNpos : 0 < N := by have := hp.two_le; omega
    have hroot : ∀ g : Kˣ, (g : K) ^ N = 1 := by
      intro g
      obtain ⟨j, hj⟩ := h g
      have hg1 : (g : K) ^ (2 ^ j) = 1 := by
        have := pow_orderOf_eq_one g
        rw [hj] at this
        have h' := congrArg Units.val this
        simpa using h'
      have hint : IsIntegral (ZMod p) (g : K) :=
        IsIntegral.of_pow (Nat.two_pow_pos j) (by rw [hg1]; exact isIntegral_one)
      let L := IntermediateField.adjoin (ZMod p) {(g : K)}
      have : FiniteDimensional (ZMod p) L := IntermediateField.adjoin.finiteDimensional hint
      have : Finite L := Module.finite_of_finite (ZMod p)
      let _ : Fintype L := Fintype.ofFinite L
      -- every unit of `L` has two-power order
      have hL : ∀ u : Lˣ, ∃ j, orderOf u = 2 ^ j := by
        intro u
        let f : Lˣ →* Kˣ := Units.map (L.val : L →+* K).toMonoidHom
        have hf : Function.Injective f := by
          intro a b hab
          apply Units.ext
          have := congrArg Units.val hab
          exact Subtype.ext this
        rw [← orderOf_injective f hf u]
        exact h (f u)
      obtain ⟨k, hk⟩ := (units_two_group_iff (K := L)).mp hL
      have hcardL : Fintype.card L = p ^ Module.finrank (ZMod p) L := by
        rw [Module.card_eq_pow_finrank (K := ZMod p) (V := L), ZMod.card]
      have hfr : 0 < Module.finrank (ZMod p) L := Module.finrank_pos
      rw [Nat.card_eq_fintype_card, hcardL] at hk
      have hdvd : Fintype.card L - 1 ∣ N := by
        rw [hcardL, hN]
        rcases prime_pow_eq_two_pow_add_one hp hfr hk with h2 | h9 | h1
        · rw [h2]; exact one_dvd _
        · rw [h9]; exact Dvd.intro _ rfl
        · rw [h1, pow_one]; exact Dvd.intro_left _ rfl
      have hgL : (⟨(g : K), IntermediateField.subset_adjoin _ _ rfl⟩ : L) ≠ 0 := by
        intro h0
        exact g.ne_zero (congrArg Subtype.val h0)
      have hpow := FiniteField.pow_card_sub_one_eq_one _ hgL
      obtain ⟨c, hc⟩ := hdvd
      have : ((⟨(g : K), IntermediateField.subset_adjoin _ _ rfl⟩ : L) ^ N) = 1 := by
        rw [hc, pow_mul, hpow, one_pow]
      exact congrArg Subtype.val this
    refine Set.finite_univ_iff.mp ?_
    refine ((Polynomial.nthRoots N (1 : K)).toFinset.finite_toSet.insert 0).subset ?_
    intro x _
    by_cases hx : x = 0
    · exact Or.inl hx
    · right
      rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_nthRoots hNpos]
      exact hroot (Units.mk0 x hx)
  · subst hp0
    have := CharP.charP_to_charZero K
    exfalso
    obtain ⟨j, hj⟩ := h (Units.mk0 (2 : K) two_ne_zero)
    exact two_not_isOfFinOrder (isOfFinOrder_iff_pow_eq_one.mpr
      ⟨2 ^ j, Nat.two_pow_pos j, by rw [← hj]; exact pow_orderOf_eq_one _⟩)

/-- Every infinite field has a unit `g ≠ 1` of odd or infinite order. -/
theorem exists_unit_of_infinite [Infinite K] :
    ∃ g : Kˣ, g ≠ 1 ∧ (¬ IsOfFinOrder g ∨ Odd (orderOf g)) := by
  by_contra hcon
  push Not at hcon
  have h2 : ∀ g : Kˣ, ∃ j, orderOf g = 2 ^ j := by
    intro g
    by_cases hg1 : g = 1
    · exact ⟨0, by simp [hg1]⟩
    by_contra hj
    obtain ⟨g', hg', hodd⟩ := exists_odd_of_not_two_pow g (hcon g hg1).1 hj
    exact Nat.not_even_iff_odd.mpr hodd (hcon g' hg').2
  exact not_finite_iff_infinite.mpr ‹Infinite K› (finite_of_units_two_group h2)

/-- The exact gap: a field has a unit `g ≠ 1` of odd or infinite order if and only if it is not
a finite field of order `2 ^ k + 1`. -/
theorem exists_unit_iff :
    (∃ g : Kˣ, g ≠ 1 ∧ (¬ IsOfFinOrder g ∨ Odd (orderOf g))) ↔
      ¬ (Finite K ∧ ∃ k, Nat.card K = 2 ^ k + 1) := by
  constructor
  · rintro ⟨g, hg, hor⟩ ⟨hfin, hk⟩
    obtain ⟨j, hj⟩ := (units_two_group_iff (K := K)).mpr hk g
    rcases hor with hinf | hodd
    · exact hinf (isOfFinOrder_of_finite g)
    · rw [hj] at hodd
      rcases j with _ | j
      · exact hg (orderOf_eq_one_iff.mp (by simpa using hj))
      · exact Nat.not_even_iff_odd.mpr hodd (Nat.even_pow.mpr ⟨even_two, by omega⟩)
  · intro h
    rcases finite_or_infinite K with hfin | hinf
    · have hk : ¬ ∃ k, Nat.card K = 2 ^ k + 1 := fun hk ↦ h ⟨hfin, hk⟩
      obtain ⟨g, hfo, hj⟩ : ∃ g : Kˣ, IsOfFinOrder g ∧ ¬ ∃ j, orderOf g = 2 ^ j := by
        by_contra hc
        push Not at hc
        exact hk ((units_two_group_iff (K := K)).mp fun g ↦ hc g (isOfFinOrder_of_finite g))
      obtain ⟨g', hg', hodd⟩ := exists_odd_of_not_two_pow g hfo hj
      exact ⟨g', hg', Or.inr hodd⟩
    · exact exists_unit_of_infinite

/-! ### The claims fail over every infinite field -/

/-- A unit `g ≠ 1` of odd or infinite order generates a subgroup without elements of order
two. -/
theorem zpowers_sq_eq_one_of_odd_or_infinite (g : Kˣ)
    (hor : ¬ IsOfFinOrder g ∨ Odd (orderOf g)) (h : Subgroup.zpowers g) (h2 : h ^ 2 = 1) :
    h = 1 := by
  rcases hor with hinf | hodd
  · exact zpowers_sq_eq_one_of_not_isOfFinOrder g hinf h h2
  · exact zpowers_sq_eq_one g hodd h h2

/-- T-REV fails over every field that is not a finite field of order `2 ^ k + 1`, on the
carrier `⟨g⟩ × K` of a twisted triangular family. -/
theorem not_twoSidedClaim_of_not_gap (h : ¬ (Finite K ∧ ∃ k, Nat.card K = 2 ^ k + 1)) :
    ∃ G : Subgroup Kˣ, ¬ TwoSidedClaim K (G × K) := by
  obtain ⟨g, hg, hor⟩ := exists_unit_iff.mpr h
  exact ⟨Subgroup.zpowers g, not_twoSidedClaim (Subgroup.zpowers g) ⟨g, Subgroup.mem_zpowers g⟩
    (zpowers_sq_eq_one_of_odd_or_infinite g hor) (fun h1 ↦ hg (congrArg Subtype.val h1))⟩

/-- The invertible shared-family claim fails over every field that is not a finite field of
order `2 ^ k + 1`. -/
theorem not_claim_of_not_gap (h : ¬ (Finite K ∧ ∃ k, Nat.card K = 2 ^ k + 1)) :
    ∃ G : Subgroup Kˣ, ¬ InvertibleLax.Claim K (G × K) := by
  obtain ⟨g, hg, hor⟩ := exists_unit_iff.mpr h
  exact ⟨Subgroup.zpowers g, not_claim (Subgroup.zpowers g) ⟨g, Subgroup.mem_zpowers g⟩
    (zpowers_sq_eq_one_of_odd_or_infinite g hor) (fun h1 ↦ hg (congrArg Subtype.val h1))⟩

/-- The inclusion-family claim fails over every field that is not a finite field of order
`2 ^ k + 1`. -/
theorem not_inclusionClaim_of_not_gap (h : ¬ (Finite K ∧ ∃ k, Nat.card K = 2 ^ k + 1)) :
    ¬ InvertibleLax.InclusionClaim K := by
  obtain ⟨g, hg, hor⟩ := exists_unit_iff.mpr h
  exact not_inclusionClaim (Subgroup.zpowers g) ⟨g, Subgroup.mem_zpowers g⟩
    (zpowers_sq_eq_one_of_odd_or_infinite g hor) (fun h1 ↦ hg (congrArg Subtype.val h1))

/-- T-REV fails over every infinite field. -/
theorem not_twoSidedClaim_of_infinite [Infinite K] :
    ∃ G : Subgroup Kˣ, ¬ TwoSidedClaim K (G × K) :=
  not_twoSidedClaim_of_not_gap fun h ↦ not_finite_iff_infinite.mpr ‹Infinite K› h.1

/-- The invertible shared-family claim fails over every infinite field. -/
theorem not_claim_of_infinite [Infinite K] :
    ∃ G : Subgroup Kˣ, ¬ InvertibleLax.Claim K (G × K) :=
  not_claim_of_not_gap fun h ↦ not_finite_iff_infinite.mpr ‹Infinite K› h.1

/-- The inclusion-family claim fails over every infinite field. -/
theorem not_inclusionClaim_of_infinite [Infinite K] : ¬ InvertibleLax.InclusionClaim K :=
  not_inclusionClaim_of_not_gap fun h ↦ not_finite_iff_infinite.mpr ‹Infinite K› h.1

/-! ### Rigid diagonal pairs are graphs -/

/-- In a rigid set of diagonal pairs two pairs with the same lower-right entry are equal: the
input `(y, x, z)` would otherwise have the second solution `(x, y, z)`. -/
theorem RigidDiagonal.pair_eq_of_d_eq {X : Type*} {a d : X → K} (h : RigidDiagonal a d)
    {x y : X} (hd : d x = d y) : (a x, d x) = (a y, d y) := by
  have := h y x x x y x (by ring) (by rw [hd]; ring) (by rw [hd])
  exact this.1

/-- In a rigid set of diagonal pairs two pairs with the same upper-left entry are equal: the
input `(x, y, x)` would otherwise have the second solution `(x, x, y)`. -/
theorem RigidDiagonal.pair_eq_of_a_eq {X : Type*} {a d : X → K} (h : RigidDiagonal a d)
    {x y : X} (ha : a x = a y) : (a x, d x) = (a y, d y) := by
  have := h x y x x x y (by rw [ha]) (by rw [ha]; ring) (by ring)
  exact this.2.1

/-! ### Triangular families when the unit group is trivial (the field with two elements) -/

/-- If every unit is `1`, an invertible triangular family (in either orientation) with the
original local iff is a tetrahedron map: its diagonal entries are all `1`, hence rigid. -/
theorem tetrahedron_of_triangular_of_units_trivial {X : Type*} (hK : ∀ g : Kˣ, g = 1)
    (A : X → Matrix (Fin 2) (Fin 2) K) (htri : (∀ x, A x 1 0 = 0) ∨ (∀ x, A x 0 1 = 0))
    (hdet : ∀ x, (A x).det ≠ 0) (R : Triple X → Triple X)
    (h : ∀ q q', LocalEquation A q q' ↔ q' = R q) : IsTetrahedronMap R := by
  have hdiag : ∀ x, A x 0 0 ≠ 0 ∧ A x 1 1 ≠ 0 := by
    intro x
    have hd := hdet x
    rw [Matrix.det_fin_two] at hd
    rcases htri with hc | hb
    · rw [hc x, mul_zero, sub_zero] at hd
      exact ⟨left_ne_zero_of_mul hd, right_ne_zero_of_mul hd⟩
    · rw [hb x, zero_mul, sub_zero] at hd
      exact ⟨left_ne_zero_of_mul hd, right_ne_zero_of_mul hd⟩
  have hone : ∀ c : K, c ≠ 0 → c = 1 := fun c hc ↦ by
    have := congrArg Units.val (hK (Units.mk0 c hc))
    simpa using this
  have ha : ∀ x, A x 0 0 = 1 := fun x ↦ hone _ (hdiag x).1
  have hd : ∀ x, A x 1 1 = 1 := fun x ↦ hone _ (hdiag x).2
  refine tetrahedron_of_triangular_rigid A htri (fun x ↦ (hdiag x).1) (fun x ↦ (hdiag x).2) R h ?_
  intro x y z u v w _ _ _
  simp [ha, hd]

/-- Every unit of the field with two elements is `1`. -/
theorem zmod_two_units_eq_one (g : (ZMod 2)ˣ) : g = 1 := by
  have h : ∀ c : ZMod 2, c ≠ 0 → c = 1 := by decide
  exact Units.ext (h _ g.ne_zero)

/-- T-GL2-FIN for triangular sets over the field with two elements: a set of invertible
upper-triangular (or lower-triangular) matrices over `ZMod 2` whose inclusion family has the
original local iff is a tetrahedron map. -/
theorem triangular_inclusion_zmod_two (S : Set (Matrix (Fin 2) (Fin 2) (ZMod 2)))
    (hdet : ∀ M ∈ S, M.det ≠ 0) (htri : (∀ M ∈ S, M 1 0 = 0) ∨ (∀ M ∈ S, M 0 1 = 0))
    (R : Triple S → Triple S) (h : ∀ q q', LocalEquation Subtype.val q q' ↔ q' = R q) :
    IsTetrahedronMap R :=
  tetrahedron_of_triangular_of_units_trivial zmod_two_units_eq_one Subtype.val
    (htri.imp (fun hc x ↦ hc x.1 x.2) (fun hb x ↦ hb x.1 x.2)) (fun x ↦ hdet x.1 x.2) R h

end IntegrableSystems.Simplex.TGL2Finite
