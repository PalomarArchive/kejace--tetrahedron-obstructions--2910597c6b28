module

public import IntegrableSystems.Simplex.ThreeFold.ClassB1Arb

/-!
# Truncated Laurent Jets (`HasJet`), Factored Arbitrary-Valuation `B₁` Step Engine,
and `RatFunc (RatFunc K) → RatFunc K` Specialization

This module provides the shared infrastructure for eliminating ALL unequal-valuation
arbitrary-degree Class `B₁` three-folds in `GL₂`:

1. **Truncated Laurent Jets (`HasJet`):**
   `HasJet p f k a` asserts `f / X^k = polyOfList a + X^p * r` with `r` regular at `X = 0`.
   Proves full closure under `C`, `X^k`, `neg`, `add`, `sub`, `shift`, `drop`, `mul`, `inv`,
   `div`, `zpow` for ALL `v : ℤ` (`hasJet_zpow_one` via Pascal's identity on `zchoose`),
   exact evaluation of arbitrary `F : RatFunc K` up to precision `p ≤ m` (`hasJet_eval_ratFunc`),
   and perturbation-difference cancellation (`hasVal0_poly_eval₂_sub`).
2. **Six Factored Minor Identities (`baseK_revProd` .. `baseE_revProd`):**
   Exact algebraic identities for the six `3 × 3` minors of `revProd (u, v, w)` in terms of
   `u.det`, `v.det`, `w.det`.
3. **Field-Polymorphic Arbitrary-Valuation `HasOrdVal` Step Engine (`b1_step_ord_arb`):**
   Works over ANY field `L` with `ι : K →+* L` (in particular BOTH `L = K` and `L = RatFunc K`)
   and arbitrary `(v₁, v₂, v₃) : ℤ³`, using only 16 factored binary sum modes (`B1StepModesFac`).
4. **Curve Block Constructors (`mkB1CurveBlockA`, `mkB1CurveBlockD`):**
   Construct rational curves on Class `B₁` over `RatFunc L` solving for either `a` or `d`.
5. **General Normalization Transport (`transport_b1_arb`) & Specialization
   (`specialize_ratFunc_ratFunc`):**
   - `transport_b1_arb` reduces arbitrary nonzero `F₀, F₁, F₂, F₃ : RatFunc K` to normalized
     `(0, 1), (v₁, c₁), (v₂, c₂), (v₃, 1)` via common factor `c₀⁻¹ X^(-v₀)` and `scaleGL2 (c₀/c₃)`.
   - `specialize_ratFunc_ratFunc` lowers any Class `B₁` witness over `RatFunc (RatFunc K)` to a
     witness directly over `RatFunc K` using existential `HasSpecAt` closure!
-/

@[expose] public section

namespace IntegrableSystems.Simplex.ThreeFold.ClassB1Jet

open Matrix Polynomial GroupTetrahedronMaps RefactorizationPrinciple TrackT.LaxEmbeddingBridge GaugeClass
open IntegrableSystems.Simplex.ThreeFold
open IntegrableSystems.Simplex.ThreeFold.ClassB1Arb

universe u

/-! ## Section 1: Truncated Laurent Jets (`HasJet`) -/

section HasJet

variable {K L : Type u} [Field K] [Field L]

/-- Polynomial associated to a list of coefficients `[c₀, c₁, ...] = c₀ + c₁ X + c₂ X² + ...`. -/
noncomputable def polyOfList : List L → Polynomial L
  | [] => 0
  | c :: cs => Polynomial.C c + Polynomial.X * polyOfList cs

/-- `n`-th coefficient of a list (default `0`). -/
def listCoeff (a : List L) (n : ℕ) : L := a.getD n 0

/-- Negation of a coefficient list. -/
def listNeg (a : List L) : List L := a.map (-·)

/-- Addition of two coefficient lists. -/
def listAdd : List L → List L → List L
  | [], b => b
  | a, [] => a
  | x :: xs, y :: ys => (x + y) :: listAdd xs ys

/-- Subtraction of two coefficient lists. -/
def listSub (a b : List L) : List L := listAdd a (listNeg b)

/-- Scalar multiplication of a coefficient list. -/
def listScale (c : L) (a : List L) : List L := a.map (c * ·)

/-- Prepend `d` leading zeros (`X^d * polyOfList a`). -/
def listShift : ℕ → List L → List L
  | 0, a => a
  | d + 1, a => 0 :: listShift d a

/-- Truncated Cauchy product of two coefficient lists modulo `X^p`. -/
def listMulTrunc : ℕ → List L → List L → List L
  | 0, _, _ => []
  | _, [], _ => []
  | p + 1, x :: xs, b => listAdd (listScale x (b.take (p + 1))) (0 :: listMulTrunc p xs b)

/-- Truncated power-series inverse of `a` modulo `X^p` (assuming `listCoeff a 0 ≠ 0`). -/
def listInv (a : List L) : ℕ → List L
  | 0 => []
  | 1 => [(listCoeff a 0)⁻¹]
  | p + 1 =>
    let b := listInv a p
    let prod := listMulTrunc (p + 1) b a
    b ++ [-(listCoeff prod p) * (listCoeff a 0)⁻¹]

/-- Generalized binomial coefficient `v (v-1) ... (v-k+1) / k!` in any field `L`. -/
def zchoose (v : ℤ) : ℕ → L
  | 0 => 1
  | k + 1 => zchoose v k * ((v : L) - (k : L)) / ((k + 1 : ℕ) : L)

/-- Truncated `j`-th power of `d` modulo `X^p`. -/
def listPowTrunc (p : ℕ) (d : List L) : ℕ → List L
  | 0 => if p = 0 then [] else [1]
  | j + 1 => listMulTrunc p (listPowTrunc p d j) d

/-- Truncated `v`-th power (`v : ℤ`) of `a = 1 :: rest` modulo `X^p`. -/
def listZpowAux (p : ℕ) (v : ℤ) (d : List L) : ℕ → List L
  | 0 => []
  | n + 1 => listAdd (listZpowAux p v d n) (listScale (zchoose v n) (listPowTrunc p d n))

/-- Truncated `v`-th power (`v : ℤ`) of `a` (with constant term `1`) modulo `X^p`. -/
def listZpow (p : ℕ) (v : ℤ) (a : List L) : List L :=
  listZpowAux p v (0 :: a.tail) p

theorem polyOfList_nil : polyOfList ([] : List L) = 0 := rfl

theorem polyOfList_cons (c : L) (cs : List L) :
    polyOfList (c :: cs) = Polynomial.C c + Polynomial.X * polyOfList cs := rfl

theorem polyOfList_singleton (c : L) : polyOfList [c] = Polynomial.C c := by
  simp [polyOfList]

theorem polyOfList_eval_zero (a : List L) : (polyOfList a).eval 0 = listCoeff a 0 := by
  cases a with
  | nil => simp [polyOfList, listCoeff]
  | cons c cs => simp [polyOfList, listCoeff]

theorem polyOfList_coeff (a : List L) (n : ℕ) : (polyOfList a).coeff n = listCoeff a n := by
  induction a generalizing n with
  | nil => simp [polyOfList, listCoeff]
  | cons c cs ih =>
    cases n with
    | zero => simp [polyOfList, listCoeff]
    | succ n => simp [polyOfList, listCoeff, ih]

theorem polyOfList_neg (a : List L) : polyOfList (listNeg a) = -polyOfList a := by
  induction a with
  | nil => simp [listNeg, polyOfList]
  | cons c cs ih =>
    simp only [listNeg, List.map_cons, polyOfList_cons, map_neg]
    change -Polynomial.C c + Polynomial.X * polyOfList (listNeg cs) = _
    rw [ih]; ring

theorem polyOfList_add (a b : List L) : polyOfList (listAdd a b) = polyOfList a + polyOfList b := by
  induction a generalizing b with
  | nil => simp [listAdd, polyOfList]
  | cons x xs ih =>
    cases b with
    | nil => simp [listAdd, polyOfList]
    | cons y ys => simp [listAdd, polyOfList, ih]; ring

theorem polyOfList_sub (a b : List L) : polyOfList (listSub a b) = polyOfList a - polyOfList b := by
  rw [listSub, polyOfList_add, polyOfList_neg, sub_eq_add_neg]

theorem polyOfList_scale (c : L) (a : List L) :
    polyOfList (listScale c a) = Polynomial.C c * polyOfList a := by
  induction a with
  | nil => simp [listScale, polyOfList]
  | cons x xs ih =>
    simp only [listScale, List.map_cons, polyOfList_cons, map_mul]
    change Polynomial.C c * Polynomial.C x + Polynomial.X * polyOfList (listScale c xs) = _
    rw [ih]; ring

theorem polyOfList_shift (d : ℕ) (a : List L) :
    polyOfList (listShift d a) = Polynomial.X ^ d * polyOfList a := by
  induction d with
  | zero => simp [listShift]
  | succ d ih => simp [listShift, polyOfList, ih, pow_succ']; ring

theorem polyOfList_append (a b : List L) :
    polyOfList (a ++ b) = polyOfList a + Polynomial.X ^ a.length * polyOfList b := by
  induction a with
  | nil => simp [polyOfList]
  | cons c cs ih => simp [polyOfList, ih, pow_succ']; ring

theorem polyOfList_take_add_drop (p : ℕ) (a : List L) :
    polyOfList a = polyOfList (a.take p) + Polynomial.X ^ p * polyOfList (a.drop p) := by
  induction p generalizing a with
  | zero => simp [polyOfList]
  | succ p ih =>
    cases a with
    | nil => simp [polyOfList]
    | cons c cs =>
      simp only [List.take_succ_cons, List.drop_succ_cons, polyOfList_cons]
      rw [ih cs, pow_succ']
      ring

theorem polyOfList_mulTrunc_mod (p : ℕ) (a b : List L) :
    ∃ q : Polynomial L, polyOfList a * polyOfList b = polyOfList (listMulTrunc p a b) + Polynomial.X ^ p * q := by
  induction p generalizing a with
  | zero => exact ⟨polyOfList a * polyOfList b, by simp [listMulTrunc, polyOfList]⟩
  | succ p ih =>
    cases a with
    | nil => exact ⟨0, by simp [listMulTrunc, polyOfList]⟩
    | cons x xs =>
      obtain ⟨q, hq⟩ := ih xs
      refine ⟨Polynomial.C x * polyOfList (b.drop (p + 1)) + q, ?_⟩
      simp only [listMulTrunc, polyOfList_add, polyOfList_scale, polyOfList_cons,
        map_zero, zero_add]
      have htb := polyOfList_take_add_drop (p + 1) b
      calc (Polynomial.C x + Polynomial.X * polyOfList xs) * polyOfList b
          = Polynomial.C x * polyOfList b + Polynomial.X * (polyOfList xs * polyOfList b) := by ring
        _ = Polynomial.C x * (polyOfList (b.take (p + 1)) + Polynomial.X ^ (p + 1) * polyOfList (b.drop (p + 1))) +
            Polynomial.X * (polyOfList (listMulTrunc p xs b) + Polynomial.X ^ p * q) := by rw [← htb, hq]
        _ = Polynomial.C x * polyOfList (b.take (p + 1)) + Polynomial.X * polyOfList (listMulTrunc p xs b) +
            Polynomial.X ^ (p + 1) * (Polynomial.C x * polyOfList (b.drop (p + 1)) + q) := by
            rw [pow_succ']; ring

theorem listInv_length (a : List L) (p : ℕ) : (listInv a p).length = p := by
  induction p with
  | zero => rfl
  | succ p ih =>
    cases p with
    | zero => rfl
    | succ p => simp [listInv, ih]

theorem polyOfList_inv_mul_mod (a : List L) (ha0 : listCoeff a 0 ≠ 0) (p : ℕ) :
    ∃ q : Polynomial L, polyOfList (listInv a p) * polyOfList a = 1 + Polynomial.X ^ p * q := by
  induction p with
  | zero => exact ⟨-1, by simp [listInv, polyOfList]⟩
  | succ p ih =>
    cases p with
    | zero =>
      cases a with
      | nil => simp [listCoeff] at ha0
      | cons c cs =>
        refine ⟨Polynomial.C c⁻¹ * polyOfList cs, ?_⟩
        have hc : c ≠ 0 := ha0
        change polyOfList [c⁻¹] * polyOfList (c :: cs) =
          1 + Polynomial.X ^ 1 * (Polynomial.C c⁻¹ * polyOfList cs)
        rw [polyOfList_singleton, polyOfList_cons, pow_one]
        calc Polynomial.C c⁻¹ * (Polynomial.C c + Polynomial.X * polyOfList cs)
            = Polynomial.C (c⁻¹ * c) + Polynomial.X * (Polynomial.C c⁻¹ * polyOfList cs) := by
              rw [mul_add, ← map_mul]; ring
          _ = 1 + Polynomial.X * (Polynomial.C c⁻¹ * polyOfList cs) := by
              rw [inv_mul_cancel₀ hc, map_one]
    | succ p =>
      obtain ⟨q, hq⟩ := ih
      set b := listInv a (p + 1)
      set prod := listMulTrunc (p + 2) b a
      obtain ⟨qm, hqm⟩ := polyOfList_mulTrunc_mod (p + 2) b a
      have hlen : b.length = p + 1 := listInv_length a (p + 1)
      have hcoeff_prod : listCoeff prod (p + 1) = q.coeff 0 := by
        have h1 : (polyOfList prod).coeff (p + 1) = (polyOfList b * polyOfList a).coeff (p + 1) := by
          dsimp only [prod]
          rw [hqm, Polynomial.coeff_add, Polynomial.coeff_X_pow_mul']
          have hlt : ¬ (p + 2 ≤ p + 1) := by omega
          simp [hlt]
        rw [← polyOfList_coeff, h1, hq, Polynomial.coeff_add, Polynomial.coeff_one]
        have hxp : (Polynomial.X ^ (p + 1) * q).coeff (p + 1) = q.coeff 0 := by
          simpa using Polynomial.coeff_X_pow_mul q (p + 1) 0
        simp [hxp]
      have hq_split : q = Polynomial.C (q.coeff 0) + Polynomial.X * q.divX := by
        simp [add_comm]
      cases a with
      | nil => simp [listCoeff] at ha0
      | cons c cs =>
        have hc : c ≠ 0 := ha0
        refine ⟨q.divX + Polynomial.C (-(q.coeff 0) * c⁻¹) * polyOfList cs, ?_⟩
        change polyOfList (b ++ [-(listCoeff prod (p + 1)) * c⁻¹]) * polyOfList (c :: cs) = _
        rw [polyOfList_append, hlen, polyOfList_singleton, add_mul, hq, hcoeff_prod]
        have hcancel : Polynomial.C (q.coeff 0) + Polynomial.C (-(q.coeff 0) * c⁻¹) * Polynomial.C c = 0 := by
          rw [← map_mul, ← map_add]
          have : q.coeff 0 + -(q.coeff 0) * c⁻¹ * c = 0 := by field_simp [hc]; ring
          rw [this, map_zero]
        have hpow : (Polynomial.X : Polynomial L) ^ (p + 2) = Polynomial.X ^ (p + 1) * Polynomial.X := by
          rw [pow_succ]
        rw [hpow]
        calc 1 + Polynomial.X ^ (p + 1) * q +
              Polynomial.X ^ (p + 1) * Polynomial.C (-(q.coeff 0) * c⁻¹) * polyOfList (c :: cs)
            = 1 + Polynomial.X ^ (p + 1) * (Polynomial.C (q.coeff 0) + Polynomial.X * q.divX) +
              Polynomial.X ^ (p + 1) * Polynomial.C (-(q.coeff 0) * c⁻¹) *
                (Polynomial.C c + Polynomial.X * polyOfList cs) := by
              nth_rw 1 [hq_split]; rfl
          _ = 1 + Polynomial.X ^ (p + 1) * (Polynomial.C (q.coeff 0) +
                Polynomial.C (-(q.coeff 0) * c⁻¹) * Polynomial.C c) +
              Polynomial.X ^ (p + 1) * Polynomial.X *
                (q.divX + Polynomial.C (-(q.coeff 0) * c⁻¹) * polyOfList cs) := by ring
          _ = 1 + Polynomial.X ^ (p + 1) * Polynomial.X *
                (q.divX + Polynomial.C (-(q.coeff 0) * c⁻¹) * polyOfList cs) := by
              rw [hcancel, mul_zero, add_zero]

theorem zchoose_pascal [CharZero L] (v : ℤ) (k : ℕ) :
    zchoose (L := L) (v + 1) (k + 1) = zchoose (L := L) v (k + 1) + zchoose (L := L) v k := by
  induction k with
  | zero =>
    simp [zchoose]
  | succ k ih =>
    have h1 : zchoose (L := L) (v + 1) (k + 2) =
        zchoose (L := L) (v + 1) (k + 1) * (((v + 1 : ℤ) : L) - ((k + 1 : ℕ) : L)) / ((k + 2 : ℕ) : L) := rfl
    have h2 : zchoose (L := L) v (k + 2) =
        zchoose (L := L) v (k + 1) * ((v : L) - ((k + 1 : ℕ) : L)) / ((k + 2 : ℕ) : L) := rfl
    have h3 : zchoose (L := L) v (k + 1) =
        zchoose (L := L) v k * ((v : L) - (k : L)) / ((k + 1 : ℕ) : L) := rfl
    rw [h1, ih, h2]
    have hk1 : ((k + 1 : ℕ) : L) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
    have hk2 : ((k + 2 : ℕ) : L) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero (k + 1))
    have hmul : zchoose (L := L) v k * ((v : L) - (k : L)) =
        zchoose (L := L) v (k + 1) * ((k + 1 : ℕ) : L) := by
      rw [h3]; field_simp [hk1]
    push_cast at hk1 hk2 hmul ⊢
    field_simp [hk2]
    linear_combination hmul

theorem polyOfList_powTrunc_mod (p : ℕ) (d : List L) (j : ℕ) :
    ∃ q : Polynomial L, (polyOfList d) ^ j = polyOfList (listPowTrunc p d j) + Polynomial.X ^ p * q := by
  induction j with
  | zero =>
    cases p with
    | zero => exact ⟨1, by simp [listPowTrunc, polyOfList]⟩
    | succ p => exact ⟨0, by simp [listPowTrunc, polyOfList]⟩
  | succ j ih =>
    obtain ⟨q1, hq1⟩ := ih
    obtain ⟨q2, hq2⟩ := polyOfList_mulTrunc_mod p (listPowTrunc p d j) d
    refine ⟨q1 * polyOfList d + q2, ?_⟩
    simp only [listPowTrunc, pow_succ]
    rw [hq1, add_mul, hq2]
    ring

theorem polyOfList_zpowAux_mod (p : ℕ) (v : ℤ) (d : List L) (n : ℕ) :
    ∃ q : Polynomial L,
      (Finset.range n).sum (fun j ↦ Polynomial.C (zchoose v j) * (polyOfList d) ^ j) =
      polyOfList (listZpowAux p v d n) + Polynomial.X ^ p * q := by
  induction n with
  | zero => exact ⟨0, by simp [listZpowAux, polyOfList]⟩
  | succ n ih =>
    obtain ⟨q1, hq1⟩ := ih
    obtain ⟨q2, hq2⟩ := polyOfList_powTrunc_mod p d n
    refine ⟨q1 + Polynomial.C (zchoose v n) * q2, ?_⟩
    rw [Finset.sum_range_succ, hq1, hq2]
    simp only [listZpowAux, polyOfList_add, polyOfList_scale]
    ring

theorem polyOfList_zpow_succ_mod [CharZero L] (p : ℕ) (v : ℤ) (rest : List L) :
    ∃ q : Polynomial L,
      polyOfList (listZpow p v (1 :: rest)) * polyOfList (1 :: rest) =
      polyOfList (listZpow p (v + 1) (1 :: rest)) + Polynomial.X ^ p * q := by
  set d := (0 : L) :: rest
  have h1 : polyOfList (1 :: rest) = 1 + polyOfList d := by
    simp [d, polyOfList]
  have hd_dvd : polyOfList d = Polynomial.X * polyOfList rest := by
    simp [d, polyOfList]
  obtain ⟨q1, hq1⟩ := polyOfList_zpowAux_mod p v d p
  obtain ⟨q2, hq2⟩ := polyOfList_zpowAux_mod p (v + 1) d p
  have hsum :
      (Finset.range p).sum (fun j ↦ Polynomial.C (zchoose v j) * (polyOfList d) ^ j) * (1 + polyOfList d) =
      (Finset.range p).sum (fun j ↦ Polynomial.C (zchoose (v + 1) j) * (polyOfList d) ^ j) +
      (if p = 0 then 0 else Polynomial.C (zchoose v (p - 1)) * (polyOfList d) ^ p) := by
    cases p with
    | zero => simp
    | succ n =>
      simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
      have hmul :
          (Finset.range (n + 1)).sum (fun j ↦ Polynomial.C (zchoose v j) * (polyOfList d) ^ j) * (1 + polyOfList d) =
          (Finset.range (n + 1)).sum (fun j ↦ Polynomial.C (zchoose v j) * (polyOfList d) ^ j) +
          (Finset.range (n + 1)).sum (fun j ↦ Polynomial.C (zchoose v j) * (polyOfList d) ^ (j + 1)) := by
        rw [mul_add, mul_one, Finset.sum_mul]
        congr 1
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [pow_succ]; ring
      rw [hmul, Finset.sum_range_succ' (fun j ↦ Polynomial.C (zchoose v j) * (polyOfList d) ^ j),
        Finset.sum_range_succ (fun j ↦ Polynomial.C (zchoose v j) * (polyOfList d) ^ (j + 1)),
        Finset.sum_range_succ' (fun j ↦ Polynomial.C (zchoose (v + 1) j) * (polyOfList d) ^ j)]
      have h0 : zchoose (L := L) (v + 1) 0 = zchoose (L := L) v 0 := rfl
      have hcomb :
          (Finset.range n).sum (fun j ↦ Polynomial.C (zchoose v (j + 1)) * (polyOfList d) ^ (j + 1)) +
          (Finset.range n).sum (fun j ↦ Polynomial.C (zchoose v j) * (polyOfList d) ^ (j + 1)) =
          (Finset.range n).sum (fun j ↦ Polynomial.C (zchoose (v + 1) (j + 1)) * (polyOfList d) ^ (j + 1)) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [zchoose_pascal v j, map_add]; ring
      rw [h0]
      linear_combination hcomb
  have hdp : ∃ r : Polynomial L,
      (if p = 0 then (0 : Polynomial L) else Polynomial.C (zchoose v (p - 1)) * (polyOfList d) ^ p) =
      Polynomial.X ^ p * r := by
    split_ifs with hp
    · exact ⟨0, by simp⟩
    · refine ⟨Polynomial.C (zchoose v (p - 1)) * (polyOfList rest) ^ p, ?_⟩
      rw [hd_dvd, mul_pow]; ring
  obtain ⟨r, hr⟩ := hdp
  refine ⟨q2 - q1 * (1 + polyOfList d) + r, ?_⟩
  change polyOfList (listZpowAux p v d p) * polyOfList (1 :: rest) =
    polyOfList (listZpowAux p (v + 1) d p) + _
  rw [h1]
  have hq1' : polyOfList (listZpowAux p v d p) =
      (Finset.range p).sum (fun j ↦ Polynomial.C (zchoose v j) * (polyOfList d) ^ j) - Polynomial.X ^ p * q1 := by
    linear_combination -hq1
  have hq2' : polyOfList (listZpowAux p (v + 1) d p) =
      (Finset.range p).sum (fun j ↦ Polynomial.C (zchoose (v + 1) j) * (polyOfList d) ^ j) - Polynomial.X ^ p * q2 := by
    linear_combination -hq2
  rw [hq1', hq2', sub_mul, hsum, hr]
  ring

/-- `HasJet p f k a` means `f / X^k = polyOfList a + X^p * r` for some `r : RatFunc L`
regular at `X = 0`. -/
def HasJet (p : ℕ) (f : RatFunc L) (k : ℤ) (a : List L) : Prop :=
  ∃ r : RatFunc L, (∃ c : L, HasVal0 r c) ∧
    f / (RatFunc.X : RatFunc L) ^ k = rfPoly (polyOfList a) + (RatFunc.X : RatFunc L) ^ p * r

theorem hasVal0_rfPoly (q : Polynomial L) : HasVal0 (rfPoly q) (q.eval 0) :=
  ⟨q, 1, by simp, by simp, by simp⟩

theorem hasJet_of_mod {p : ℕ} {f : RatFunc L} {k : ℤ} {a b : List L}
    (h : HasJet p f k a)
    (hmod : ∃ q : Polynomial L, polyOfList a = polyOfList b + Polynomial.X ^ p * q) :
    HasJet p f k b := by
  obtain ⟨r, ⟨cr, hcr⟩, heq⟩ := h
  obtain ⟨q, hq⟩ := hmod
  refine ⟨rfPoly q + r, ⟨q.eval 0 + cr, hasVal0_add (hasVal0_rfPoly q) hcr⟩, ?_⟩
  rw [heq, hq]
  simp only [rfPoly, map_add, map_mul, map_pow, RatFunc.algebraMap_X]
  ring

theorem hasJet_weaken {p q : ℕ} {f : RatFunc L} {k : ℤ} {a : List L}
    (hq : q ≤ p) (h : HasJet p f k a) : HasJet q f k a := by
  obtain ⟨r, ⟨cr, hcr⟩, heq⟩ := h
  refine ⟨(RatFunc.X : RatFunc L) ^ (p - q) * r, ?_, ?_⟩
  · cases hdiff : p - q with
    | zero => exact ⟨cr, by simpa using hcr⟩
    | succ d => exact ⟨0, by simpa using hasVal0_mul (hasVal0_X_pow (Nat.succ_pos d)) hcr⟩
  · rw [heq, ← mul_assoc, ← pow_add, Nat.add_sub_of_le hq]

theorem hasJet_trunc {p : ℕ} {f : RatFunc L} {k : ℤ} {a : List L}
    (h : HasJet p f k a) : HasJet p f k (a.take p) :=
  hasJet_of_mod h ⟨polyOfList (a.drop p), polyOfList_take_add_drop p a⟩

theorem hasJet_C (p : ℕ) (c : L) : HasJet p (RatFunc.C c) 0 [c] :=
  ⟨0, ⟨0, hasVal0_zero⟩, by simp [polyOfList]⟩

theorem hasJet_one (p : ℕ) : HasJet p (1 : RatFunc L) 0 [1] := by
  simpa using hasJet_C (L := L) p 1

theorem hasJet_X_zpow_mul_C (p : ℕ) (k : ℤ) (c : L) :
    HasJet p ((RatFunc.X : RatFunc L) ^ k * RatFunc.C c) k [c] :=
  ⟨0, ⟨0, hasVal0_zero⟩, by
    rw [mul_div_cancel_left₀ _ (zpow_ne_zero k (RatFunc.X_ne_zero (K := L)))]
    simp [polyOfList]⟩

theorem hasJet_neg {p : ℕ} {f : RatFunc L} {k : ℤ} {a : List L}
    (h : HasJet p f k a) : HasJet p (-f) k (listNeg a) := by
  obtain ⟨r, ⟨cr, hcr⟩, heq⟩ := h
  refine ⟨-r, ⟨-cr, hasVal0_neg hcr⟩, ?_⟩
  rw [neg_div, heq, polyOfList_neg]
  simp only [rfPoly, map_neg]
  ring

theorem hasJet_shift {p d : ℕ} {f : RatFunc L} {k : ℤ} {a : List L}
    (h : HasJet p f k a) : HasJet (p + d) f (k - (d : ℤ)) (listShift d a) := by
  obtain ⟨r, ⟨cr, hcr⟩, heq⟩ := h
  refine ⟨r, ⟨cr, hcr⟩, ?_⟩
  have hXne : (RatFunc.X : RatFunc L) ≠ 0 := RatFunc.X_ne_zero
  have h1 : f / (RatFunc.X : RatFunc L) ^ (k - (d : ℤ)) =
      (RatFunc.X : RatFunc L) ^ d * (f / (RatFunc.X : RatFunc L) ^ k) := by
    rw [zpow_sub₀ hXne, zpow_natCast]
    have hXk : (RatFunc.X : RatFunc L) ^ k ≠ 0 := zpow_ne_zero k hXne
    have hXd : (RatFunc.X : RatFunc L) ^ d ≠ 0 := pow_ne_zero d hXne
    field_simp [hXk, hXd]
  rw [h1, heq, polyOfList_shift]
  simp only [rfPoly, map_mul, map_pow, RatFunc.algebraMap_X, pow_add]
  ring

theorem hasJet_drop {p : ℕ} {f : RatFunc L} {k : ℤ} {rest : List L}
    (h : HasJet (p + 1) f k (0 :: rest)) : HasJet p f (k + 1) rest := by
  obtain ⟨r, ⟨cr, hcr⟩, heq⟩ := h
  refine ⟨r, ⟨cr, hcr⟩, ?_⟩
  have hXne : (RatFunc.X : RatFunc L) ≠ 0 := RatFunc.X_ne_zero
  have h1 : f / (RatFunc.X : RatFunc L) ^ (k + 1) =
      (f / (RatFunc.X : RatFunc L) ^ k) / (RatFunc.X : RatFunc L) := by
    rw [zpow_add₀ hXne, zpow_one, div_div]
  rw [h1, heq]
  simp only [polyOfList_cons, map_zero, zero_add, rfPoly, map_mul, RatFunc.algebraMap_X, pow_succ']
  field_simp [hXne]

theorem hasJet_add_same {p : ℕ} {f g : RatFunc L} {k : ℤ} {a b : List L}
    (hf : HasJet p f k a) (hg : HasJet p g k b) : HasJet p (f + g) k (listAdd a b) := by
  obtain ⟨r₁, ⟨c₁, hc₁⟩, heq₁⟩ := hf
  obtain ⟨r₂, ⟨c₂, hc₂⟩, heq₂⟩ := hg
  refine ⟨r₁ + r₂, ⟨c₁ + c₂, hasVal0_add hc₁ hc₂⟩, ?_⟩
  rw [add_div, heq₁, heq₂, polyOfList_add]
  simp only [rfPoly, map_add]
  ring

theorem hasJet_sub_same {p : ℕ} {f g : RatFunc L} {k : ℤ} {a b : List L}
    (hf : HasJet p f k a) (hg : HasJet p g k b) : HasJet p (f - g) k (listSub a b) := by
  rw [sub_eq_add_neg, listSub]
  exact hasJet_add_same hf (hasJet_neg hg)

theorem hasJet_add_le {p₁ p₂ : ℕ} {f g : RatFunc L} {k₁ k₂ : ℤ} {a b : List L}
    (hf : HasJet p₁ f k₁ a) (hg : HasJet p₂ g k₂ b) (hle : k₁ ≤ k₂) :
    let d := (k₂ - k₁).toNat
    HasJet (min p₁ (p₂ + d)) (f + g) k₁ (listAdd a (listShift d b)) := by
  set d := (k₂ - k₁).toNat
  have hk : k₂ - (d : ℤ) = k₁ := by omega
  have hg' : HasJet (p₂ + d) g k₁ (listShift d b) := hk ▸ hasJet_shift hg
  exact hasJet_add_same (hasJet_weaken (Nat.min_le_left _ _) hf)
    (hasJet_weaken (Nat.min_le_right _ _) hg')

theorem hasJet_add_ge {p₁ p₂ : ℕ} {f g : RatFunc L} {k₁ k₂ : ℤ} {a b : List L}
    (hf : HasJet p₁ f k₁ a) (hg : HasJet p₂ g k₂ b) (hge : k₂ ≤ k₁) :
    let d := (k₁ - k₂).toNat
    HasJet (min (p₁ + d) p₂) (f + g) k₂ (listAdd (listShift d a) b) := by
  set d := (k₁ - k₂).toNat
  have hk : k₁ - (d : ℤ) = k₂ := by omega
  have hf' : HasJet (p₁ + d) f k₂ (listShift d a) := hk ▸ hasJet_shift hf
  exact hasJet_add_same (hasJet_weaken (Nat.min_le_left _ _) hf')
    (hasJet_weaken (Nat.min_le_right _ _) hg)

theorem hasJet_mul {p : ℕ} {f g : RatFunc L} {k₁ k₂ : ℤ} {a b : List L}
    (hf : HasJet p f k₁ a) (hg : HasJet p g k₂ b) :
    HasJet p (f * g) (k₁ + k₂) (listMulTrunc p a b) := by
  obtain ⟨r₁, ⟨c₁, hc₁⟩, heq₁⟩ := hf
  obtain ⟨r₂, ⟨c₂, hc₂⟩, heq₂⟩ := hg
  obtain ⟨q, hq⟩ := polyOfList_mulTrunc_mod p a b
  have hval_r : ∃ c : L, HasVal0
      (rfPoly q + rfPoly (polyOfList a) * r₂ + r₁ * rfPoly (polyOfList b) +
        (RatFunc.X : RatFunc L) ^ p * r₁ * r₂) c := by
    have hXp : ∃ cx : L, HasVal0 ((RatFunc.X : RatFunc L) ^ p) cx := by
      cases p with
      | zero => exact ⟨1, by simpa using hasVal0_one⟩
      | succ p => exact ⟨0, hasVal0_X_pow (Nat.succ_pos p)⟩
    obtain ⟨cx, hcx⟩ := hXp
    exact ⟨_, hasVal0_add (hasVal0_add (hasVal0_add (hasVal0_rfPoly q)
      (hasVal0_mul (hasVal0_rfPoly _) hc₂)) (hasVal0_mul hc₁ (hasVal0_rfPoly _)))
      (hasVal0_mul (hasVal0_mul hcx hc₁) hc₂)⟩
  refine ⟨_, hval_r, ?_⟩
  have hdiv : (f * g) / (RatFunc.X : RatFunc L) ^ (k₁ + k₂) =
      (f / (RatFunc.X : RatFunc L) ^ k₁) * (g / (RatFunc.X : RatFunc L) ^ k₂) := by
    rw [zpow_add₀ (RatFunc.X_ne_zero (K := L)), div_mul_div_comm]
  rw [hdiv, heq₁, heq₂]
  have hq' : rfPoly (polyOfList a) * rfPoly (polyOfList b) =
      rfPoly (polyOfList (listMulTrunc p a b)) + (RatFunc.X : RatFunc L) ^ p * rfPoly q := by
    rw [← map_mul, hq]
    simp only [rfPoly, map_add, map_mul, map_pow, RatFunc.algebraMap_X]
  calc (rfPoly (polyOfList a) + RatFunc.X ^ p * r₁) * (rfPoly (polyOfList b) + RatFunc.X ^ p * r₂)
      = rfPoly (polyOfList a) * rfPoly (polyOfList b) +
        RatFunc.X ^ p * (rfPoly (polyOfList a) * r₂ + r₁ * rfPoly (polyOfList b) +
          RatFunc.X ^ p * r₁ * r₂) := by ring
    _ = rfPoly (polyOfList (listMulTrunc p a b)) +
        RatFunc.X ^ p * (rfPoly q + rfPoly (polyOfList a) * r₂ + r₁ * rfPoly (polyOfList b) +
          RatFunc.X ^ p * r₁ * r₂) := by rw [hq']; ring

theorem hasJet_to_hasVal0 {p : ℕ} (hp : 1 ≤ p) {f : RatFunc L} {k : ℤ} {a : List L}
    (h : HasJet p f k a) : HasVal0 (f / (RatFunc.X : RatFunc L) ^ k) (listCoeff a 0) := by
  obtain ⟨r, ⟨cr, hcr⟩, heq⟩ := h
  rw [heq]
  have h1 := hasVal0_add (hasVal0_rfPoly (polyOfList a)) (hasVal0_mul (hasVal0_X_pow hp) hcr)
  simpa [polyOfList_eval_zero] using h1

theorem hasJet_to_hasOrdVal {p : ℕ} (hp : 1 ≤ p) {f : RatFunc L} {k : ℤ} {a : List L}
    (h : HasJet p f k a) (ha0 : listCoeff a 0 ≠ 0) : HasOrdVal f k (listCoeff a 0) :=
  ⟨ha0, hasJet_to_hasVal0 hp h⟩

theorem hasJet_ne_zero {p : ℕ} (hp : 1 ≤ p) {f : RatFunc L} {k : ℤ} {a : List L}
    (h : HasJet p f k a) (ha0 : listCoeff a 0 ≠ 0) : f ≠ 0 :=
  hasOrdVal_ne_zero (hasJet_to_hasOrdVal hp h ha0)

theorem hasJet_inv {p : ℕ} (hp : 1 ≤ p) {f : RatFunc L} {k : ℤ} {a : List L}
    (hf : HasJet p f k a) (ha0 : listCoeff a 0 ≠ 0) :
    HasJet p f⁻¹ (-k) (listInv a p) := by
  obtain ⟨r, ⟨cr, hcr⟩, heq⟩ := hf
  have hord : HasOrdVal f k (listCoeff a 0) := hasJet_to_hasOrdVal hp ⟨r, ⟨cr, hcr⟩, heq⟩ ha0
  have hinv_val : HasVal0 (f⁻¹ / (RatFunc.X : RatFunc L) ^ (-k)) (listCoeff a 0)⁻¹ :=
    (hasOrdVal_inv hord).2
  obtain ⟨q, hq⟩ := polyOfList_inv_mul_mod a ha0 p
  set b := listInv a p
  have hq' : rfPoly (polyOfList b) * rfPoly (polyOfList a) =
      1 + (RatFunc.X : RatFunc L) ^ p * rfPoly q := by
    rw [← map_mul, hq]
    simp only [rfPoly, map_add, map_one, map_mul, map_pow, RatFunc.algebraMap_X]
  have hmul1 : (f⁻¹ / (RatFunc.X : RatFunc L) ^ (-k)) * (f / (RatFunc.X : RatFunc L) ^ k) = 1 := by
    have hfne : f ≠ 0 := hasOrdVal_ne_zero hord
    have hXk : (RatFunc.X : RatFunc L) ^ k ≠ 0 := zpow_ne_zero k (RatFunc.X_ne_zero (K := L))
    rw [zpow_neg]
    field_simp [hfne, hXk]
  have hrem : f⁻¹ / (RatFunc.X : RatFunc L) ^ (-k) =
      rfPoly (polyOfList b) + (RatFunc.X : RatFunc L) ^ p *
        (-((f⁻¹ / (RatFunc.X : RatFunc L) ^ (-k)) * (rfPoly q + rfPoly (polyOfList b) * r))) := by
    have hcalc : rfPoly (polyOfList b) =
        (f⁻¹ / (RatFunc.X : RatFunc L) ^ (-k)) *
          (rfPoly (polyOfList b) * (f / (RatFunc.X : RatFunc L) ^ k)) := by
      calc rfPoly (polyOfList b)
          = rfPoly (polyOfList b) * 1 := (mul_one _).symm
        _ = rfPoly (polyOfList b) * ((f⁻¹ / (RatFunc.X : RatFunc L) ^ (-k)) *
              (f / (RatFunc.X : RatFunc L) ^ k)) := by rw [hmul1]
        _ = _ := by ring
    rw [heq, mul_add, hq'] at hcalc
    linear_combination -hcalc
  refine ⟨_, ⟨_, hasVal0_neg (hasVal0_mul hinv_val
    (hasVal0_add (hasVal0_rfPoly q) (hasVal0_mul (hasVal0_rfPoly _) hcr)))⟩, hrem⟩

theorem hasJet_div {p : ℕ} (hp : 1 ≤ p) {f g : RatFunc L} {k₁ k₂ : ℤ} {a b : List L}
    (hf : HasJet p f k₁ a) (hg : HasJet p g k₂ b) (hb0 : listCoeff b 0 ≠ 0) :
    HasJet p (f / g) (k₁ - k₂) (listMulTrunc p a (listInv b p)) := by
  simpa [div_eq_mul_inv, sub_eq_add_neg] using hasJet_mul hf (hasJet_inv hp hg hb0)

theorem hasJet_zpow_one [CharZero L] {p : ℕ} (hp : 1 ≤ p) {r : RatFunc L} {rest : List L}
    (hr : HasJet p r 0 (1 :: rest)) (v : ℤ) :
    HasJet p (r ^ v) 0 (listZpow p v (1 :: rest)) := by
  have hr_ord : HasOrdVal r 0 1 := by
    simpa [listCoeff] using hasJet_to_hasOrdVal hp hr (by simp [listCoeff])
  have hr_ne : r ≠ 0 := hasOrdVal_ne_zero hr_ord
  induction v using Int.induction_on with
  | zero =>
    rw [zpow_zero]
    refine hasJet_of_mod (hasJet_one p) ?_
    obtain ⟨q, hq⟩ := polyOfList_zpowAux_mod p 0 (0 :: rest) p
    cases p with
    | zero => omega
    | succ n =>
      have hsum_eq : (Finset.range (n + 1)).sum
          (fun j ↦ Polynomial.C (zchoose (L := L) 0 j) * (polyOfList (0 :: rest)) ^ j) = 1 := by
        rw [Finset.sum_range_succ']
        have hrest : ∀ j ∈ Finset.range n,
            Polynomial.C (zchoose (L := L) 0 (j + 1)) * (polyOfList (0 :: rest)) ^ (j + 1) = 0 := by
          intro j hj
          clear hj
          have hz : zchoose (L := L) 0 (j + 1) = 0 := by
            induction j with
            | zero => simp [zchoose]
            | succ j ihj => rw [zchoose, ihj]; simp
          simp [hz]
        rw [Finset.sum_eq_zero hrest, zero_add]
        simp [zchoose]
      exact ⟨q, by simpa only [listZpow, List.tail_cons, polyOfList_singleton, map_one, hsum_eq] using hq⟩
  | succ n ih =>
    have hmul := hasJet_mul ih hr
    have hrpow : r ^ ((n : ℤ) + 1) = r ^ (n : ℤ) * r := zpow_add_one₀ hr_ne (n : ℤ)
    rw [add_zero, ← hrpow] at hmul
    obtain ⟨qm, hqm⟩ := polyOfList_mulTrunc_mod p (listZpow p n (1 :: rest)) (1 :: rest)
    obtain ⟨qp, hqp⟩ := polyOfList_zpow_succ_mod p n rest
    exact hasJet_of_mod hmul ⟨qp - qm, by linear_combination hqp - hqm⟩
  | pred n ih =>
    set w : ℤ := -(n : ℤ) - 1
    have hw1 : w + 1 = -(n : ℤ) := by omega
    obtain ⟨rv, ⟨cv, hcv⟩, hrv⟩ := ih
    obtain ⟨rr, ⟨cr, hcr⟩, hrr⟩ := hr
    obtain ⟨qp, hqp⟩ := polyOfList_zpow_succ_mod p w rest
    rw [hw1] at hqp
    have hinv_val : HasVal0 r⁻¹ 1 := by
      simpa using (hasOrdVal_inv hr_ord).2
    have hrel : r ^ w * r = r ^ (-(n : ℤ)) := by
      rw [← zpow_add_one₀ hr_ne, hw1]
    have hdiff : (r ^ w - rfPoly (polyOfList (listZpow p w (1 :: rest)))) * r =
        (RatFunc.X : RatFunc L) ^ p *
          (rv - rfPoly qp - rfPoly (polyOfList (listZpow p w (1 :: rest))) * rr) := by
      rw [sub_mul, hrel]
      simp only [zpow_zero, div_one] at hrv hrr
      rw [hrv, hrr, mul_add]
      have hqp' : rfPoly (polyOfList (listZpow p w (1 :: rest))) * rfPoly (polyOfList (1 :: rest)) =
          rfPoly (polyOfList (listZpow p (-(n : ℤ)) (1 :: rest))) +
          (RatFunc.X : RatFunc L) ^ p * rfPoly qp := by
        rw [← map_mul, hqp]
        simp only [rfPoly, map_add, map_mul, map_pow, RatFunc.algebraMap_X]
      rw [hqp']
      ring
    refine ⟨r⁻¹ * (rv - rfPoly qp - rfPoly (polyOfList (listZpow p w (1 :: rest))) * rr),
      ⟨_, hasVal0_mul hinv_val (hasVal0_sub (hasVal0_sub hcv (hasVal0_rfPoly qp))
        (hasVal0_mul (hasVal0_rfPoly _) hcr))⟩, ?_⟩
    simp only [zpow_zero, div_one]
    have hdiv := congrArg (· * r⁻¹) hdiff
    simp only [mul_assoc, mul_inv_cancel₀ hr_ne, mul_one] at hdiv
    linear_combination hdiv

/-- For any polynomial `P : Polynomial K` and `r : RatFunc L` with `HasOrdVal r m a` (`0 < m`),
`P(r) = ι (P.eval 0) + X^m * s` for some `s` regular at `0`! -/
theorem hasJet_poly_eval₂ (ι : K →+* L) (P : Polynomial K) {r : RatFunc L}
    {m : ℕ} {a : L} (hm : 0 < m) (hr : HasOrdVal r (m : ℤ) a) :
    HasJet m (P.eval₂ (RatFunc.C.comp ι) r) 0 [ι (P.eval 0)] := by
  set u : RatFunc L := r / (RatFunc.X : RatFunc L) ^ (m : ℤ)
  have hu : HasVal0 u a := hr.2
  have hreq : r = (RatFunc.X : RatFunc L) ^ m * u := by
    simp only [u, zpow_natCast]
    rw [mul_div_cancel₀ _ (pow_ne_zero m (RatFunc.X_ne_zero (K := L)))]
  have hPsplit : P = Polynomial.C (P.eval 0) + Polynomial.X * P.divX := by
    rw [← Polynomial.coeff_zero_eq_eval_zero, add_comm]
    exact (Polynomial.X_mul_divX_add P).symm
  have hdivX_val : HasVal0 (P.divX.eval₂ (RatFunc.C.comp ι) r) (ι (P.divX.eval 0)) :=
    hasVal0_eval₂_poly ι P.divX (by exact_mod_cast hm) hr
  refine ⟨u * P.divX.eval₂ (RatFunc.C.comp ι) r, ⟨_, hasVal0_mul hu hdivX_val⟩, ?_⟩
  conv_lhs => rw [hPsplit]
  simp only [Polynomial.eval₂_add, Polynomial.eval₂_C, Polynomial.eval₂_mul, Polynomial.eval₂_X,
    RingHom.comp_apply, zpow_zero, div_one, polyOfList_singleton, rfPoly_C]
  rw [hreq, mul_assoc]

/-- **Exact `HasJet` substitution into ANY nonzero `F : RatFunc K` up to precision `p ≤ m`:**
If `HasOrdVal F v c` and `HasJet p r m (1 :: rest)` with `1 ≤ p ≤ m`, then:
1. `F.denom.eval₂ (RatFunc.C.comp ι) r ≠ 0`, and
2. `HasJet p (RatFunc.eval (RatFunc.C.comp ι) r F) (v * m) (listScale (ι c) (listZpow p v (1 :: rest)))`! -/
theorem hasJet_eval_ratFunc [CharZero L] (ι : K →+* L) {F : RatFunc K} {v : ℤ} {c : K}
    (hF : HasOrdVal F v c) {r : RatFunc L} {p m : ℕ} {rest : List L}
    (hp : 1 ≤ p) (hpm : p ≤ m) (hr : HasJet p r (m : ℤ) (1 :: rest)) :
    (F.denom).eval₂ (RatFunc.C.comp ι) r ≠ 0 ∧
    HasJet p (RatFunc.eval (RatFunc.C.comp ι) r F) (v * (m : ℤ))
      (listScale (ι c) (listZpow p v (1 :: rest))) := by
  have hm : 0 < m := by omega
  have hr_ord : HasOrdVal r (m : ℤ) 1 := by
    simpa [listCoeff] using hasJet_to_hasOrdVal hp hr (by simp [listCoeff])
  have hev := hasOrdVal_eval_ratFunc ι hF (by exact_mod_cast hm) hr_ord
  refine ⟨hev.1, ?_⟩
  have hF_ne : F ≠ 0 := hasOrdVal_ne_zero hF
  have hnum : F.num ≠ 0 := fun h ↦ hF_ne (by rw [← RatFunc.num_div_denom F, h, map_zero, zero_div])
  have hden : F.denom ≠ 0 := RatFunc.denom_ne_zero F
  obtain ⟨m₁, r₁, hr₁, hnum_eq⟩ := poly_factor_X_pow hnum
  obtain ⟨m₂, r₂, hr₂, hden_eq⟩ := poly_factor_X_pow hden
  have hF_ord : HasOrdVal F ((m₁ : ℤ) - (m₂ : ℤ)) (r₁.eval 0 / r₂.eval 0) := by
    refine ⟨div_ne_zero hr₁ hr₂, r₁, r₂, hr₂, ?_, by field_simp [hr₂]⟩
    have hF_eq : F = rfPoly F.num / rfPoly F.denom := (RatFunc.num_div_denom F).symm
    rw [hF_eq, hnum_eq, hden_eq]
    simp only [rfPoly, map_mul, map_pow, RatFunc.algebraMap_X]
    have hXne : (RatFunc.X : RatFunc K) ≠ 0 := RatFunc.X_ne_zero
    rw [zpow_sub₀ hXne, zpow_natCast, zpow_natCast]
    have hXm₁ : (RatFunc.X : RatFunc K) ^ m₁ ≠ 0 := pow_ne_zero m₁ hXne
    have hXm₂ : (RatFunc.X : RatFunc K) ^ m₂ ≠ 0 := pow_ne_zero m₂ hXne
    have hr₂_ne : rfPoly r₂ ≠ 0 := rfPoly_ne_zero (fun h ↦ hr₂ (by simp [h]))
    field_simp [hXm₁, hXm₂, hr₂_ne]
  obtain ⟨hv_eq, hc_eq⟩ := hasOrdVal_unique hF hF_ord
  set u : RatFunc L := r / (RatFunc.X : RatFunc L) ^ (m : ℤ)
  have hu_jet : HasJet p u 0 (1 :: rest) := by
    obtain ⟨rx, hrx, heq⟩ := hr
    exact ⟨rx, hrx, by simpa [u] using heq⟩
  have huv := hasJet_zpow_one hp hu_jet v
  have hr1_jet : HasJet p (r₁.eval₂ (RatFunc.C.comp ι) r) 0 [ι (r₁.eval 0)] :=
    hasJet_weaken hpm (hasJet_poly_eval₂ ι r₁ hm hr_ord)
  have hr2_jet : HasJet p (r₂.eval₂ (RatFunc.C.comp ι) r) 0 [ι (r₂.eval 0)] :=
    hasJet_weaken hpm (hasJet_poly_eval₂ ι r₂ hm hr_ord)
  have hir2 : ι (r₂.eval 0) ≠ 0 := (map_ne_zero_iff ι ι.injective).mpr hr₂
  have hrat_jet : HasJet p (r₁.eval₂ (RatFunc.C.comp ι) r / r₂.eval₂ (RatFunc.C.comp ι) r) 0 [ι c] := by
    have hd := hasJet_div hp hr1_jet hr2_jet (by simpa [listCoeff] using hir2)
    simp only [sub_self] at hd
    refine hasJet_of_mod hd ?_
    obtain ⟨qm, hqm⟩ := polyOfList_mulTrunc_mod p [ι (r₁.eval 0)] (listInv [ι (r₂.eval 0)] p)
    obtain ⟨qi, hqi⟩ := polyOfList_inv_mul_mod [ι (r₂.eval 0)] (by simpa [listCoeff] using hir2) p
    have hinv_const : ∃ q' : Polynomial L,
        polyOfList (listInv [ι (r₂.eval 0)] p) = Polynomial.C (ι (r₂.eval 0))⁻¹ + Polynomial.X ^ p * q' := by
      refine ⟨Polynomial.C (ι (r₂.eval 0))⁻¹ * qi, ?_⟩
      simp only [polyOfList_singleton] at hqi
      have hcc : Polynomial.C (ι (r₂.eval 0))⁻¹ * Polynomial.C (ι (r₂.eval 0)) = 1 := by
        rw [← map_mul, inv_mul_cancel₀ hir2, map_one]
      calc polyOfList (listInv [ι (r₂.eval 0)] p)
          = polyOfList (listInv [ι (r₂.eval 0)] p) *
              (Polynomial.C (ι (r₂.eval 0))⁻¹ * Polynomial.C (ι (r₂.eval 0))) := by rw [hcc, mul_one]
        _ = Polynomial.C (ι (r₂.eval 0))⁻¹ *
              (polyOfList (listInv [ι (r₂.eval 0)] p) * Polynomial.C (ι (r₂.eval 0))) := by ring
        _ = Polynomial.C (ι (r₂.eval 0))⁻¹ * (1 + Polynomial.X ^ p * qi) := by rw [hqi]
        _ = Polynomial.C (ι (r₂.eval 0))⁻¹ + Polynomial.X ^ p * (Polynomial.C (ι (r₂.eval 0))⁻¹ * qi) := by ring
    obtain ⟨q', hq'⟩ := hinv_const
    refine ⟨Polynomial.C (ι (r₁.eval 0)) * q' - qm, ?_⟩
    rw [polyOfList_singleton, hc_eq, map_div₀]
    have h1 : polyOfList [ι (r₁.eval 0)] * polyOfList (listInv [ι (r₂.eval 0)] p) =
        Polynomial.C (ι (r₁.eval 0) / ι (r₂.eval 0)) +
          Polynomial.X ^ p * (Polynomial.C (ι (r₁.eval 0)) * q') := by
      rw [polyOfList_singleton, hq', mul_add, ← map_mul, div_eq_mul_inv]; ring
    linear_combination h1 - hqm
  have hF_eq_eval : RatFunc.eval (RatFunc.C.comp ι) r F =
      (RatFunc.X : RatFunc L) ^ (v * (m : ℤ)) *
        (u ^ v * (r₁.eval₂ (RatFunc.C.comp ι) r / r₂.eval₂ (RatFunc.C.comp ι) r)) := by
    rw [RatFunc.eval, hnum_eq, hden_eq]
    simp only [Polynomial.eval₂_mul, Polynomial.eval₂_pow, Polynomial.eval₂_X]
    have hXne : (RatFunc.X : RatFunc L) ≠ 0 := RatFunc.X_ne_zero
    have hrne : r ≠ 0 := hasOrdVal_ne_zero hr_ord
    have hXm : (RatFunc.X : RatFunc L) ^ (m : ℤ) ≠ 0 := zpow_ne_zero _ hXne
    have hruv : r ^ v = (RatFunc.X : RatFunc L) ^ (v * (m : ℤ)) * u ^ v := by
      have : r = (RatFunc.X : RatFunc L) ^ (m : ℤ) * u := by
        simp only [u]; rw [mul_div_cancel₀ _ hXm]
      conv_lhs => rw [this]
      rw [mul_zpow, ← zpow_mul, mul_comm (m : ℤ) v]
    have hrpow : r ^ m₁ / r ^ m₂ = r ^ v := by
      rw [hv_eq, zpow_sub₀ hrne, zpow_natCast, zpow_natCast]
    have hr2_ord : HasOrdVal (r₂.eval₂ (RatFunc.C.comp ι) r) 0 (ι (r₂.eval 0)) :=
      ⟨hir2, by simpa using hasVal0_eval₂_poly ι r₂ (by exact_mod_cast hm) hr_ord⟩
    have hr2_ev : r₂.eval₂ (RatFunc.C.comp ι) r ≠ 0 := hasOrdVal_ne_zero hr2_ord
    have hrm2 : r ^ m₂ ≠ 0 := pow_ne_zero m₂ hrne
    have hsplit : r ^ m₁ * r₁.eval₂ (RatFunc.C.comp ι) r / (r ^ m₂ * r₂.eval₂ (RatFunc.C.comp ι) r) =
        (r ^ m₁ / r ^ m₂) * (r₁.eval₂ (RatFunc.C.comp ι) r / r₂.eval₂ (RatFunc.C.comp ι) r) := by
      field_simp [hrm2, hr2_ev]
    rw [hsplit, hrpow, hruv, mul_assoc]
  have hprod := hasJet_mul hrat_jet huv
  simp only [add_zero] at hprod
  have hprod_simp : HasJet p (u ^ v * (r₁.eval₂ (RatFunc.C.comp ι) r / r₂.eval₂ (RatFunc.C.comp ι) r))
      0 (listScale (ι c) (listZpow p v (1 :: rest))) := by
    rw [mul_comm]
    refine hasJet_of_mod hprod ?_
    obtain ⟨qm, hqm⟩ := polyOfList_mulTrunc_mod p [ι c] (listZpow p v (1 :: rest))
    refine ⟨-qm, ?_⟩
    rw [polyOfList_scale]
    have h1 : polyOfList [ι c] * polyOfList (listZpow p v (1 :: rest)) =
        Polynomial.C (ι c) * polyOfList (listZpow p v (1 :: rest)) := by rw [polyOfList_singleton]
    linear_combination h1 - hqm
  obtain ⟨rx, hrx, heq⟩ := hprod_simp
  refine ⟨rx, hrx, ?_⟩
  rw [hF_eq_eval, mul_div_cancel_left₀ _ (zpow_ne_zero _ (RatFunc.X_ne_zero (K := L)))]
  simpa using heq

/-- Difference of polynomial evaluations: `P(r₂) - P(r₁) = (r₂ - r₁) * s` where `s` is regular at `0`
whenever `r₁, r₂` have positive valuation `m > 0`. -/
theorem hasVal0_poly_eval₂_sub (ι : K →+* L) (P : Polynomial K) {r₁ r₂ : RatFunc L}
    {m : ℤ} {a₁ a₂ : L} (hm : 0 < m) (hr₁ : HasOrdVal r₁ m a₁) (hr₂ : HasOrdVal r₂ m a₂) :
    ∃ s : RatFunc L, (∃ c : L, HasVal0 s c) ∧
      P.eval₂ (RatFunc.C.comp ι) r₂ - P.eval₂ (RatFunc.C.comp ι) r₁ = (r₂ - r₁) * s := by
  have hr₁0 : HasVal0 r₁ 0 := by
    simpa using hasVal0_eval₂_poly ι Polynomial.X hm hr₁
  have hr₂0 : HasVal0 r₂ 0 := by
    simpa using hasVal0_eval₂_poly ι Polynomial.X hm hr₂
  induction P using Polynomial.induction_on' with
  | add p₁ p₂ ih₁ ih₂ =>
    obtain ⟨s₁, ⟨c₁, hc₁⟩, h₁⟩ := ih₁
    obtain ⟨s₂, ⟨c₂, hc₂⟩, h₂⟩ := ih₂
    refine ⟨s₁ + s₂, ⟨c₁ + c₂, hasVal0_add hc₁ hc₂⟩, ?_⟩
    simp only [Polynomial.eval₂_add]
    linear_combination h₁ + h₂
  | monomial n c =>
    simp only [Polynomial.eval₂_monomial, RingHom.comp_apply]
    have hpow : ∃ t : RatFunc L, (∃ ct : L, HasVal0 t ct) ∧
        r₂ ^ n - r₁ ^ n = (r₂ - r₁) * t := by
      induction n with
      | zero => exact ⟨0, ⟨0, hasVal0_zero⟩, by ring⟩
      | succ n ihn =>
        obtain ⟨t, ⟨ct, hct⟩, ht⟩ := ihn
        refine ⟨r₂ ^ n + r₁ * t, ⟨_, hasVal0_add (hasVal0_pow hr₂0 n) (hasVal0_mul hr₁0 hct)⟩, ?_⟩
        linear_combination r₁ * ht
    obtain ⟨t, ⟨ct, hct⟩, ht⟩ := hpow
    refine ⟨RatFunc.C (ι c) * t, ⟨_, hasVal0_mul (hasVal0_C _) hct⟩, ?_⟩
    linear_combination RatFunc.C (ι c) * ht

end HasJet

/-! ## Section 2: Six Factored Minor Identities for `revProd (u, v, w)` -/

section FactoredMinors

variable {E : Type u} [Field E]

theorem baseK_revProd (u v w : Matrix (Fin 2) (Fin 2) E) :
    baseK (revProd (u, v, w)) = v 0 0 * w 0 0 * u.det := by
  simp only [baseK, revProd, emb12, emb13, emb23, Matrix.mul_apply, Fin.sum_univ_three,
    Matrix.det_fin_two, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  ring

theorem baseΔ_revProd (u v w : Matrix (Fin 2) (Fin 2) E) :
    baseΔ (revProd (u, v, w)) = v 1 1 * u 1 1 * w.det := by
  simp only [baseΔ, revProd, emb12, emb13, emb23, Matrix.mul_apply, Fin.sum_univ_three,
    Matrix.det_fin_two, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  ring

theorem baseN_revProd (u v w : Matrix (Fin 2) (Fin 2) E) :
    baseN (revProd (u, v, w)) = u 0 1 * w 1 1 * v.det - v 0 1 * w 1 0 * u 1 1 := by
  simp only [baseN, revProd, emb12, emb13, emb23, Matrix.mul_apply, Fin.sum_univ_three,
    Matrix.det_fin_two, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  ring

theorem baseT_revProd (u v w : Matrix (Fin 2) (Fin 2) E) :
    baseT (revProd (u, v, w)) = u 0 0 * w 0 1 * v.det - v 0 1 * w 0 0 * u 1 0 := by
  simp only [baseT, revProd, emb12, emb13, emb23, Matrix.mul_apply, Fin.sum_univ_three,
    Matrix.det_fin_two, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  ring

theorem baseP_revProd (u v w : Matrix (Fin 2) (Fin 2) E) :
    baseP (revProd (u, v, w)) = u 0 1 * w 0 1 * v.det - v 0 1 * w 0 0 * u 1 1 := by
  simp only [baseP, revProd, emb12, emb13, emb23, Matrix.mul_apply, Fin.sum_univ_three,
    Matrix.det_fin_two, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  ring

theorem baseE_revProd (u v w : Matrix (Fin 2) (Fin 2) E) :
    baseE (revProd (u, v, w)) =
      u.det * v.det * w.det - (revProd (u, v, w)) 2 0 * baseP (revProd (u, v, w)) := by
  simp only [baseE, baseΔ, baseN, baseP, revProd, emb12, emb13, emb23, Matrix.mul_apply,
    Fin.sum_univ_three, Matrix.det_fin_two, Matrix.of_apply, Matrix.cons_val',
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons]
  ring

end FactoredMinors

/-! ## Section 3: Field-Polymorphic Arbitrary-Valuation `B₁` Step Engine (`b1_step_ord_arb`) -/

section ArbOrdEngine

variable {K L : Type u} [Field K] [Field L]

/-- Evaluate `HasOrdVal` leading term of `F(r)` when `F` has `(v, c)` and `r` has `op`. -/
def opEvalF (v : ℤ) (c : L) (r : OrdPair L) : OrdPair L :=
  ⟨v * r.k, c * r.c ^ v⟩

/-- The 16 binary sum modes for the factored `solveB1` step (`K` and `Δ` are exact monomials!). -/
structure B1StepModesFac where
  m10 : SumMode
  m20 : SumMode
  m21 : SumMode
  N   : SumMode
  T   : SumMode
  P   : SumMode
  E   : SumMode
  b1  : SumMode
  b2  : SumMode
  b3  : SumMode
  t23 : SumMode
  det : SumMode
  x1n : SumMode
  x2n : SumMode
  x3a : SumMode
  x3b : SumMode

/-- Compute the leading-order output specs for one arbitrary-valuation `solveB1` step
using the 6 factored minor identities. -/
def b1StepSpecFac (md : B1StepModesFac) (v₁ v₂ v₃ : ℤ) (c₁ c₂ : L)
    (su sv sw : BlkSpec L) : BlkSpec L × BlkSpec L × BlkSpec L :=
  let du  := opMul su.a su.d
  let dv  := opMul sv.a sv.d
  let dw  := opMul sw.a sw.d
  let m00 := opMul sv.a su.a
  let m10 := opAdd md.m10 (opMul sw.a su.c) (opMul (opMul sw.b sv.c) su.a)
  let m20 := opAdd md.m20 (opMul sw.c su.c) (opMul (opMul sw.d sv.c) su.a)
  let m21 := opAdd md.m21 (opMul sw.c su.d) (opMul (opMul sw.d sv.c) su.b)
  let m22 := opMul sw.d sv.d
  let Km  := opMul (opMul sv.a sw.a) du
  let D   := opMul (opMul sv.d su.d) dw
  let N   := opAdd md.N (opMul (opMul su.b sw.d) dv) (opNeg (opMul (opMul sv.b sw.c) su.d))
  let T   := opAdd md.T (opMul (opMul su.a sw.b) dv) (opNeg (opMul (opMul sv.b sw.a) su.c))
  let P   := opAdd md.P (opMul (opMul su.b sw.b) dv) (opNeg (opMul (opMul sv.b sw.a) su.d))
  let E   := opAdd md.E (opMul (opMul du dv) dw) (opNeg (opMul m20 P))
  let ua  := m00; let ub := opDiv (opMul Km N) E; let uc := m10; let ud := opDiv (opMul Km D) E
  let vb  := opDiv (opNeg P) E; let vc := m20
  let wb  := opDiv T Km; let wc := m21; let wd := m22
  let ru  := opDiv (opMul ub uc) (opMul ua ud)
  let rv  := opMul vb vc
  let rw  := opDiv (opMul wb wc) wd
  let f0u := opEvalF 0 1 ru; let f1u := opEvalF v₁ c₁ ru; let f2u := opEvalF v₂ c₂ ru; let f3u := opEvalF v₃ 1 ru
  let f0v := opEvalF 0 1 rv; let f1v := opEvalF v₁ c₁ rv; let f2v := opEvalF v₂ c₂ rv; let f3v := opEvalF v₃ 1 rv
  let f0w := opEvalF 0 1 rw; let f1w := opEvalF v₁ c₁ rw; let f2w := opEvalF v₂ c₂ rw; let f3w := opEvalF v₃ 1 rw
  let a11 := opMul f0u ud
  let a12 := opMul f1u uc
  let b1  := opMul (opNeg (opAdd md.b1 (opMul f2u uc) (opMul f3u ua))) ud
  let a21 := f3v
  let a23 := opMul f1v vc
  let b2  := opNeg (opAdd md.b2 f0v (opMul f2v vc))
  let a32 := opMul f3w wd
  let a33 := opMul (opMul f2w wc) wd
  let b3  := opNeg (opAdd md.b3 (opMul f0w wd) (opMul f1w wc))
  let t23 := opAdd md.t23 (opMul b2 a33) (opNeg (opMul a23 b3))
  let det := opNeg (opAdd md.det (opMul (opMul a11 a23) a32) (opMul (opMul a12 a21) a33))
  let x1n := opAdd md.x1n (opMul (opMul (opNeg b1) a23) a32) (opNeg (opMul a12 t23))
  let x2n := opAdd md.x2n (opMul a11 t23) (opNeg (opMul (opMul b1 a21) a33))
  let x3_1 := opMul (opMul (opNeg a11) b2) a32
  let x3_2 := opNeg (opMul (opMul a12 a21) b3)
  let x3_3 := opMul (opMul b1 a21) a32
  let x3a := opAdd md.x3a x3_1 x3_2
  let x3n := opAdd md.x3b x3a x3_3
  let x1  := opDiv x1n det; let x2 := opDiv x2n det; let x3 := opDiv x3n det
  let e1  := opInv x1; let e2 := opInv x2; let f := opInv x3
  (⟨opMul ua e1, opMul ub e2, opMul uc e1, opMul ud e2⟩,
   ⟨x1, opMul (opMul x1 vb) f, vc, f⟩,
   ⟨x2, opMul x2 wb, opMul x3 wc, opMul x3 wd⟩)

/-- Exact side conditions certifying one arbitrary-valuation `solveB1` step. -/
def B1StepCondFac (md : B1StepModesFac) (v₁ v₂ v₃ : ℤ) (c₁ c₂ : L)
    (su sv sw : BlkSpec L) : Prop :=
  let du  := opMul su.a su.d
  let dv  := opMul sv.a sv.d
  let dw  := opMul sw.a sw.d
  let m00 := opMul sv.a su.a
  let m10 := opAdd md.m10 (opMul sw.a su.c) (opMul (opMul sw.b sv.c) su.a)
  let m20 := opAdd md.m20 (opMul sw.c su.c) (opMul (opMul sw.d sv.c) su.a)
  let m21 := opAdd md.m21 (opMul sw.c su.d) (opMul (opMul sw.d sv.c) su.b)
  let m22 := opMul sw.d sv.d
  let Km  := opMul (opMul sv.a sw.a) du
  let D   := opMul (opMul sv.d su.d) dw
  let N   := opAdd md.N (opMul (opMul su.b sw.d) dv) (opNeg (opMul (opMul sv.b sw.c) su.d))
  let T   := opAdd md.T (opMul (opMul su.a sw.b) dv) (opNeg (opMul (opMul sv.b sw.a) su.c))
  let P   := opAdd md.P (opMul (opMul su.b sw.b) dv) (opNeg (opMul (opMul sv.b sw.a) su.d))
  let E   := opAdd md.E (opMul (opMul du dv) dw) (opNeg (opMul m20 P))
  let ua  := m00; let ub := opDiv (opMul Km N) E; let uc := m10; let ud := opDiv (opMul Km D) E
  let vb  := opDiv (opNeg P) E; let vc := m20
  let wb  := opDiv T Km; let wc := m21; let wd := m22
  let ru  := opDiv (opMul ub uc) (opMul ua ud)
  let rv  := opMul vb vc
  let rw  := opDiv (opMul wb wc) wd
  let f0u := opEvalF 0 1 ru; let f1u := opEvalF v₁ c₁ ru; let f2u := opEvalF v₂ c₂ ru; let f3u := opEvalF v₃ 1 ru
  let f0v := opEvalF 0 1 rv; let f1v := opEvalF v₁ c₁ rv; let f2v := opEvalF v₂ c₂ rv; let f3v := opEvalF v₃ 1 rv
  let f0w := opEvalF 0 1 rw; let f1w := opEvalF v₁ c₁ rw; let f2w := opEvalF v₂ c₂ rw; let f3w := opEvalF v₃ 1 rw
  let a11 := opMul f0u ud
  let a12 := opMul f1u uc
  let b1  := opMul (opNeg (opAdd md.b1 (opMul f2u uc) (opMul f3u ua))) ud
  let a21 := f3v
  let a23 := opMul f1v vc
  let b2  := opNeg (opAdd md.b2 f0v (opMul f2v vc))
  let a32 := opMul f3w wd
  let a33 := opMul (opMul f2w wc) wd
  let b3  := opNeg (opAdd md.b3 (opMul f0w wd) (opMul f1w wc))
  let t23 := opAdd md.t23 (opMul b2 a33) (opNeg (opMul a23 b3))
  let x3_1 := opMul (opMul (opNeg a11) b2) a32
  let x3_2 := opNeg (opMul (opMul a12 a21) b3)
  let x3_3 := opMul (opMul b1 a21) a32
  let x3a := opAdd md.x3a x3_1 x3_2
  su.a.k + su.d.k < su.b.k + su.c.k ∧
  sv.a.k + sv.d.k < sv.b.k + sv.c.k ∧
  sw.a.k + sw.d.k < sw.b.k + sw.c.k ∧
  SumCond md.m10 (opMul sw.a su.c) (opMul (opMul sw.b sv.c) su.a) ∧
  SumCond md.m20 (opMul sw.c su.c) (opMul (opMul sw.d sv.c) su.a) ∧
  SumCond md.m21 (opMul sw.c su.d) (opMul (opMul sw.d sv.c) su.b) ∧
  SumCond md.N (opMul (opMul su.b sw.d) dv) (opNeg (opMul (opMul sv.b sw.c) su.d)) ∧
  SumCond md.T (opMul (opMul su.a sw.b) dv) (opNeg (opMul (opMul sv.b sw.a) su.c)) ∧
  SumCond md.P (opMul (opMul su.b sw.b) dv) (opNeg (opMul (opMul sv.b sw.a) su.d)) ∧
  SumCond md.E (opMul (opMul du dv) dw) (opNeg (opMul m20 P)) ∧
  0 < ru.k ∧ 0 < rv.k ∧ 0 < rw.k ∧
  SumCond md.b1 (opMul f2u uc) (opMul f3u ua) ∧
  SumCond md.b2 f0v (opMul f2v vc) ∧
  SumCond md.b3 (opMul f0w wd) (opMul f1w wc) ∧
  SumCond md.t23 (opMul b2 a33) (opNeg (opMul a23 b3)) ∧
  SumCond md.det (opMul (opMul a11 a23) a32) (opMul (opMul a12 a21) a33) ∧
  SumCond md.x1n (opMul (opMul (opNeg b1) a23) a32) (opNeg (opMul a12 t23)) ∧
  SumCond md.x2n (opMul a11 t23) (opNeg (opMul (opMul b1 a21) a33)) ∧
  SumCond md.x3a x3_1 x3_2 ∧
  SumCond md.x3b x3a x3_3

/-- Field-polymorphic domain condition plus nonzero base cross-ratios. -/
def B1DomainNZL (ι : K →+* L) (F₀ F₁ F₂ F₃ : RatFunc K)
    (q : Triple (Matrix (Fin 2) (Fin 2) (RatFunc L))) : Prop :=
  B1Domain (RatFunc.C.comp ι) F₀ F₁ F₂ F₃ q ∧
  crossRatio (baseU (revProd q)) ≠ 0 ∧
  crossRatio (baseV (revProd q)) ≠ 0 ∧
  crossRatio (baseW (revProd q)) ≠ 0

theorem blkHasOrd_castL {M : Matrix (Fin 2) (Fin 2) (RatFunc L)} {s s' : BlkSpec L}
    (h : BlkHasOrd M s) (ha : s.a = s'.a) (hb : s.b = s'.b)
    (hc : s.c = s'.c) (hd : s.d = s'.d) : BlkHasOrd M s' :=
  ⟨ha ▸ h.1, hb ▸ h.2.1, hc ▸ h.2.2.1, hd ▸ h.2.2.2⟩

theorem blkHasOrd_det {M : Matrix (Fin 2) (Fin 2) (RatFunc L)} {s : BlkSpec L}
    (h : BlkHasOrd M s) (hrho : s.a.k + s.d.k < s.b.k + s.c.k) :
    HasOrdVal M.det (opMul s.a s.d).k (opMul s.a s.d).c := by
  rw [Matrix.det_fin_two]
  exact hasOrdVal_sub_lt (hasOrdVal_mul h.1 h.2.2.2) (hasOrdVal_mul h.2.1 h.2.2.1) hrho

private theorem hasOrdVal_opAdd' {f g : RatFunc L} {x y : OrdPair L} {m : SumMode}
    (hf : HasOrdVal f x.k x.c) (hg : HasOrdVal g y.k y.c) (h : SumCond m x y) :
    HasOrdVal (f + g) (opAdd m x y).k (opAdd m x y).c := by
  cases m with
  | L => exact hasOrdVal_add_lt hf hg h
  | R => exact hasOrdVal_add_gt hf hg h
  | E =>
    obtain ⟨hk, hc⟩ := h
    rw [← hk] at hg
    exact hasOrdVal_add_eq hf hg hc

private theorem hasOrdVal_opSub' {f g : RatFunc L} {x y : OrdPair L} {m : SumMode}
    (hf : HasOrdVal f x.k x.c) (hg : HasOrdVal g y.k y.c) (h : SumCond m x (opNeg y)) :
    HasOrdVal (f - g) (opAdd m x (opNeg y)).k (opAdd m x (opNeg y)).c := by
  rw [sub_eq_add_neg]
  exact hasOrdVal_opAdd' hf (hasOrdVal_neg hg) h

set_option maxHeartbeats 600000 in
/-- **Universal Field-Polymorphic Arbitrary-Valuation `HasOrdVal` Step Theorem:**
Works for ANY field `L` with `ι : K →+* L` and ANY `(v₁, v₂, v₃) : ℤ³`! -/
theorem b1_step_ord_arb (ι : K →+* L) {F₀ F₁ F₂ F₃ : RatFunc K} {v₁ v₂ v₃ : ℤ} {c₁ c₂ : K}
    (hF₀ : HasOrdVal F₀ 0 1) (hF₁ : HasOrdVal F₁ v₁ c₁)
    (hF₂ : HasOrdVal F₂ v₂ c₂) (hF₃ : HasOrdVal F₃ v₃ 1)
    {u v w : Matrix (Fin 2) (Fin 2) (RatFunc L)} {su sv sw : BlkSpec L}
    (hu : BlkHasOrd u su) (hv : BlkHasOrd v sv) (hw : BlkHasOrd w sw)
    (md : B1StepModesFac) (hC : B1StepCondFac md v₁ v₂ v₃ (ι c₁) (ι c₂) su sv sw) :
    let out := localMapB1 (RatFunc.C.comp ι) F₀ F₁ F₂ F₃ (u, v, w)
    let sp := b1StepSpecFac md v₁ v₂ v₃ (ι c₁) (ι c₂) su sv sw
    B1DomainNZL ι F₀ F₁ F₂ F₃ (u, v, w) ∧
    BlkHasOrd out.1 sp.1 ∧ BlkHasOrd out.2.1 sp.2.1 ∧ BlkHasOrd out.2.2 sp.2.2 := by
  set M := revProd (u, v, w)
  have hM_entries :
      M 0 0 = v 0 0 * u 0 0 ∧
      M 1 0 = w 0 0 * u 1 0 + w 0 1 * v 1 0 * u 0 0 ∧
      M 2 0 = w 1 0 * u 1 0 + w 1 1 * v 1 0 * u 0 0 ∧
      M 2 1 = w 1 0 * u 1 1 + w 1 1 * v 1 0 * u 0 1 ∧
      M 2 2 = w 1 1 * v 1 1 := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
      (simp only [M, revProd, emb12, emb13, emb23, Matrix.mul_apply, Fin.sum_univ_three,
        Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]; ring)
  obtain ⟨hdu_lt, hdv_lt, hdw_lt, cm10, cm20, cm21, cN, cT, cP, cE,
    hru_pos, hrv_pos, hrw_pos, cb1, cb2, cb3, ct23, cdet, cx1n, cx2n, cx3a, cx3b⟩ := hC
  have hdu := blkHasOrd_det hu hdu_lt
  have hdv := blkHasOrd_det hv hdv_lt
  have hdw := blkHasOrd_det hw hdw_lt
  have hMdet : M.det ≠ 0 := by
    have hdet_eq : M.det = w.det * v.det * u.det := by
      simp only [M, revProd, Matrix.det_mul]
      have h1 : (emb12 u).det = u.det := by simp [emb12, Matrix.det_fin_three, Matrix.det_fin_two]
      have h2 : (emb13 v).det = v.det := by simp [emb13, Matrix.det_fin_three, Matrix.det_fin_two]
      have h3 : (emb23 w).det = w.det := by simp [emb23, Matrix.det_fin_three, Matrix.det_fin_two]
      rw [h1, h2, h3]
    rw [hdet_eq]
    exact mul_ne_zero (mul_ne_zero (hasOrdVal_ne_zero hdw) (hasOrdVal_ne_zero hdv))
      (hasOrdVal_ne_zero hdu)
  have hm00 := hM_entries.1 ▸ hasOrdVal_mul hv.1 hu.1
  have hm10 := hM_entries.2.1 ▸
    hasOrdVal_opAdd' (hasOrdVal_mul hw.1 hu.2.2.1)
      (hasOrdVal_mul (hasOrdVal_mul hw.2.1 hv.2.2.1) hu.1) cm10
  have hm20 := hM_entries.2.2.1 ▸
    hasOrdVal_opAdd' (hasOrdVal_mul hw.2.2.1 hu.2.2.1)
      (hasOrdVal_mul (hasOrdVal_mul hw.2.2.2 hv.2.2.1) hu.1) cm20
  have hm21 := hM_entries.2.2.2.1 ▸
    hasOrdVal_opAdd' (hasOrdVal_mul hw.2.2.1 hu.2.2.2)
      (hasOrdVal_mul (hasOrdVal_mul hw.2.2.2 hv.2.2.1) hu.2.1) cm21
  have hm22 := hM_entries.2.2.2.2 ▸ hasOrdVal_mul hw.2.2.2 hv.2.2.2
  have hK := (baseK_revProd u v w).symm ▸ hasOrdVal_mul (hasOrdVal_mul hv.1 hw.1) hdu
  have hD := (baseΔ_revProd u v w).symm ▸ hasOrdVal_mul (hasOrdVal_mul hv.2.2.2 hu.2.2.2) hdw
  have hN := (baseN_revProd u v w).symm ▸
    hasOrdVal_opSub' (hasOrdVal_mul (hasOrdVal_mul hu.2.1 hw.2.2.2) hdv)
      (hasOrdVal_mul (hasOrdVal_mul hv.2.1 hw.2.2.1) hu.2.2.2) cN
  have hT := (baseT_revProd u v w).symm ▸
    hasOrdVal_opSub' (hasOrdVal_mul (hasOrdVal_mul hu.1 hw.2.1) hdv)
      (hasOrdVal_mul (hasOrdVal_mul hv.2.1 hw.1) hu.2.2.1) cT
  have hP := (baseP_revProd u v w).symm ▸
    hasOrdVal_opSub' (hasOrdVal_mul (hasOrdVal_mul hu.2.1 hw.2.1) hdv)
      (hasOrdVal_mul (hasOrdVal_mul hv.2.1 hw.1) hu.2.2.2) cP
  have hE := (baseE_revProd u v w).symm ▸
    hasOrdVal_opSub' (hasOrdVal_mul (hasOrdVal_mul hdu hdv) hdw) (hasOrdVal_mul hm20 hP) cE
  have hua := (show M 0 0 = baseU M 0 0 by simp [baseU]) ▸ hm00
  have hub := (show baseK M * baseN M / baseE M = baseU M 0 1 by simp [baseU]) ▸
    hasOrdVal_div (hasOrdVal_mul hK hN) hE
  have huc := (show M 1 0 = baseU M 1 0 by simp [baseU]) ▸ hm10
  have hud := (show baseK M * baseΔ M / baseE M = baseU M 1 1 by simp [baseU]) ▸
    hasOrdVal_div (hasOrdVal_mul hK hD) hE
  have hvb := (show -baseP M / baseE M = baseV M 0 1 by simp [baseV]) ▸
    hasOrdVal_div (hasOrdVal_neg hP) hE
  have hvc := (show M 2 0 = baseV M 1 0 by simp [baseV]) ▸ hm20
  have hwb := (show baseT M / baseK M = baseW M 0 1 by simp [baseW]) ▸ hasOrdVal_div hT hK
  have hwc := (show M 2 1 = baseW M 1 0 by simp [baseW]) ▸ hm21
  have hwd := (show M 2 2 = baseW M 1 1 by simp [baseW]) ▸ hm22
  have hru := (show baseU M 0 1 * baseU M 1 0 / (baseU M 0 0 * baseU M 1 1) =
      crossRatio (baseU M) by simp [crossRatio]) ▸
    hasOrdVal_div (hasOrdVal_mul hub huc) (hasOrdVal_mul hua hud)
  have hrv := (show baseV M 0 1 * baseV M 1 0 = crossRatio (baseV M) by
      simp [crossRatio, baseV]) ▸ hasOrdVal_mul hvb hvc
  have hrw := (show baseW M 0 1 * baseW M 1 0 / baseW M 1 1 = crossRatio (baseW M) by
      simp [crossRatio, baseW]) ▸ hasOrdVal_div (hasOrdVal_mul hwb hwc) hwd
  have hFu0 := hasOrdVal_eval_ratFunc ι hF₀ hru_pos hru
  have hFu1 := hasOrdVal_eval_ratFunc ι hF₁ hru_pos hru
  have hFu2 := hasOrdVal_eval_ratFunc ι hF₂ hru_pos hru
  have hFu3 := hasOrdVal_eval_ratFunc ι hF₃ hru_pos hru
  have hFv0 := hasOrdVal_eval_ratFunc ι hF₀ hrv_pos hrv
  have hFv1 := hasOrdVal_eval_ratFunc ι hF₁ hrv_pos hrv
  have hFv2 := hasOrdVal_eval_ratFunc ι hF₂ hrv_pos hrv
  have hFv3 := hasOrdVal_eval_ratFunc ι hF₃ hrv_pos hrv
  have hFw0 := hasOrdVal_eval_ratFunc ι hF₀ hrw_pos hrw
  have hFw1 := hasOrdVal_eval_ratFunc ι hF₁ hrw_pos hrw
  have hFw2 := hasOrdVal_eval_ratFunc ι hF₂ hrw_pos hrw
  have hFw3 := hasOrdVal_eval_ratFunc ι hF₃ hrw_pos hrw
  simp only [map_one] at hFu0 hFu3 hFv0 hFv3 hFw0 hFw3
  have ha11 := hasOrdVal_mul hFu0.2 hud
  have ha12 := hasOrdVal_mul hFu1.2 huc
  have hb1  := hasOrdVal_mul (hasOrdVal_neg
    (hasOrdVal_opAdd' (hasOrdVal_mul hFu2.2 huc) (hasOrdVal_mul hFu3.2 hua) cb1)) hud
  have ha21 := hFv3.2
  have ha23 := hasOrdVal_mul hFv1.2 hvc
  have hb2  := hasOrdVal_neg (hasOrdVal_opAdd' hFv0.2 (hasOrdVal_mul hFv2.2 hvc) cb2)
  have ha32 := hasOrdVal_mul hFw3.2 hwd
  have ha33 := hasOrdVal_mul (hasOrdVal_mul hFw2.2 hwc) hwd
  have hb3  := hasOrdVal_neg
    (hasOrdVal_opAdd' (hasOrdVal_mul hFw0.2 hwd) (hasOrdVal_mul hFw1.2 hwc) cb3)
  have ht23 := hasOrdVal_opSub' (hasOrdVal_mul hb2 ha33) (hasOrdVal_mul ha23 hb3) ct23
  have hdet_c := hasOrdVal_neg (hasOrdVal_opAdd'
    (hasOrdVal_mul (hasOrdVal_mul ha11 ha23) ha32)
    (hasOrdVal_mul (hasOrdVal_mul ha12 ha21) ha33) cdet)
  have hx1n := hasOrdVal_opSub'
    (hasOrdVal_mul (hasOrdVal_mul (hasOrdVal_neg hb1) ha23) ha32)
    (hasOrdVal_mul ha12 ht23) cx1n
  have hx2n := hasOrdVal_opSub'
    (hasOrdVal_mul ha11 ht23)
    (hasOrdVal_mul (hasOrdVal_mul hb1 ha21) ha33) cx2n
  have hx3a := hasOrdVal_opSub'
    (hasOrdVal_mul (hasOrdVal_mul (hasOrdVal_neg ha11) hb2) ha32)
    (hasOrdVal_mul (hasOrdVal_mul ha12 ha21) hb3) cx3a
  have hx3n := hasOrdVal_opAdd' hx3a (hasOrdVal_mul (hasOrdVal_mul hb1 ha21) ha32) cx3b
  have hx1 := hasOrdVal_div hx1n hdet_c
  have hx2 := hasOrdVal_div hx2n hdet_c
  have hx3 := hasOrdVal_div hx3n hdet_c
  have he1 := hasOrdVal_inv hx1
  have he2 := hasOrdVal_inv hx2
  have hf  := hasOrdVal_inv hx3
  refine ⟨⟨⟨hasOrdVal_ne_zero hm00, hasOrdVal_ne_zero hm22, hasOrdVal_ne_zero hE,
      hasOrdVal_ne_zero hK, hMdet, hasOrdVal_ne_zero hD,
      hFu0.1, hFu1.1, hFu2.1, hFu3.1, hFv0.1, hFv1.1, hFv2.1, hFv3.1,
      hFw0.1, hFw1.1, hFw2.1, hFw3.1,
      hasOrdVal_ne_zero hdet_c, hasOrdVal_ne_zero hx1n, hasOrdVal_ne_zero hx2n,
      hasOrdVal_ne_zero hx3n⟩,
    hasOrdVal_ne_zero hru, hasOrdVal_ne_zero hrv, hasOrdVal_ne_zero hrw⟩, ?_, ?_, ?_⟩
  · refine ⟨?_, ?_, ?_, ?_⟩
    · simpa [localMapB1, solveB1, scaleTriple, dg, Matrix.mul_apply, Fin.sum_univ_two,
        evalB1, b1StepSpecFac, opMul, opDiv, opNeg, opInv, opEvalF, M] using hasOrdVal_mul hua he1
    · simpa [localMapB1, solveB1, scaleTriple, dg, Matrix.mul_apply, Fin.sum_univ_two,
        evalB1, b1StepSpecFac, opMul, opDiv, opNeg, opInv, opEvalF, M] using hasOrdVal_mul hub he2
    · simpa [localMapB1, solveB1, scaleTriple, dg, Matrix.mul_apply, Fin.sum_univ_two,
        evalB1, b1StepSpecFac, opMul, opDiv, opNeg, opInv, opEvalF, M] using hasOrdVal_mul huc he1
    · simpa [localMapB1, solveB1, scaleTriple, dg, Matrix.mul_apply, Fin.sum_univ_two,
        evalB1, b1StepSpecFac, opMul, opDiv, opNeg, opInv, opEvalF, M] using hasOrdVal_mul hud he2
  · refine ⟨?_, ?_, ?_, ?_⟩
    · simpa [localMapB1, solveB1, scaleTriple, dg, Matrix.mul_apply, Fin.sum_univ_two,
        baseV, evalB1, b1StepSpecFac, opMul, opDiv, opNeg, opInv, opEvalF, M] using hx1
    · simpa [localMapB1, solveB1, scaleTriple, dg, Matrix.mul_apply, Fin.sum_univ_two,
        baseV, evalB1, b1StepSpecFac, opMul, opDiv, opNeg, opInv, opEvalF, M, mul_assoc] using
        hasOrdVal_mul (hasOrdVal_mul hx1 hvb) hf
    · simpa [localMapB1, solveB1, scaleTriple, dg, Matrix.mul_apply, Fin.sum_univ_two,
        baseV, evalB1, b1StepSpecFac, opMul, opDiv, opNeg, opInv, opEvalF, M] using hvc
    · simpa [localMapB1, solveB1, scaleTriple, dg, Matrix.mul_apply, Fin.sum_univ_two,
        baseV, evalB1, b1StepSpecFac, opMul, opDiv, opNeg, opInv, opEvalF, M] using hf
  · refine ⟨?_, ?_, ?_, ?_⟩
    · simpa [localMapB1, solveB1, scaleTriple, dg, Matrix.mul_apply, Fin.sum_univ_two,
        baseW, evalB1, b1StepSpecFac, opMul, opDiv, opNeg, opInv, opEvalF, M] using hx2
    · simpa [localMapB1, solveB1, scaleTriple, dg, Matrix.mul_apply, Fin.sum_univ_two,
        baseW, evalB1, b1StepSpecFac, opMul, opDiv, opNeg, opInv, opEvalF, M] using hasOrdVal_mul hx2 hwb
    · simpa [localMapB1, solveB1, scaleTriple, dg, Matrix.mul_apply, Fin.sum_univ_two,
        baseW, evalB1, b1StepSpecFac, opMul, opDiv, opNeg, opInv, opEvalF, M] using hasOrdVal_mul hx3 hwc
    · simpa [localMapB1, solveB1, scaleTriple, dg, Matrix.mul_apply, Fin.sum_univ_two,
        baseW, evalB1, b1StepSpecFac, opMul, opDiv, opNeg, opInv, opEvalF, M] using hasOrdVal_mul hx3 hwd

theorem pathsDomain_b1_of_stepsL (ι : K →+* L) {F₀ F₁ F₂ F₃ : RatFunc K}
    {st : State (Matrix (Fin 2) (Fin 2) (RatFunc L))}
    (hL1 : B1DomainNZL ι F₀ F₁ F₂ F₃ (readTriple st 0 1 2))
    (hL2 : B1DomainNZL ι F₀ F₁ F₂ F₃ (readTriple (step₁₂₃ (localMapB1 (RatFunc.C.comp ι) F₀ F₁ F₂ F₃) st) 0 3 4))
    (hL3 : B1DomainNZL ι F₀ F₁ F₂ F₃ (readTriple (step₁₂₄ (localMapB1 (RatFunc.C.comp ι) F₀ F₁ F₂ F₃) (step₁₂₃ (localMapB1 (RatFunc.C.comp ι) F₀ F₁ F₂ F₃) st)) 1 3 5))
    (hL4 : B1DomainNZL ι F₀ F₁ F₂ F₃ (readTriple (step₁₃₄ (localMapB1 (RatFunc.C.comp ι) F₀ F₁ F₂ F₃) (step₁₂₄ (localMapB1 (RatFunc.C.comp ι) F₀ F₁ F₂ F₃) (step₁₂₃ (localMapB1 (RatFunc.C.comp ι) F₀ F₁ F₂ F₃) st))) 2 4 5))
    (hR1 : B1DomainNZL ι F₀ F₁ F₂ F₃ (readTriple st 2 4 5))
    (hR2 : B1DomainNZL ι F₀ F₁ F₂ F₃ (readTriple (step₂₃₄ (localMapB1 (RatFunc.C.comp ι) F₀ F₁ F₂ F₃) st) 1 3 5))
    (hR3 : B1DomainNZL ι F₀ F₁ F₂ F₃ (readTriple (step₁₃₄ (localMapB1 (RatFunc.C.comp ι) F₀ F₁ F₂ F₃) (step₂₃₄ (localMapB1 (RatFunc.C.comp ι) F₀ F₁ F₂ F₃) st)) 0 3 4))
    (hR4 : B1DomainNZL ι F₀ F₁ F₂ F₃ (readTriple (step₁₂₄ (localMapB1 (RatFunc.C.comp ι) F₀ F₁ F₂ F₃) (step₁₃₄ (localMapB1 (RatFunc.C.comp ι) F₀ F₁ F₂ F₃) (step₂₃₄ (localMapB1 (RatFunc.C.comp ι) F₀ F₁ F₂ F₃) st))) 0 1 2)) :
    PathsDomain (localMapB1 (RatFunc.C.comp ι) F₀ F₁ F₂ F₃) (B1DomainNZL ι F₀ F₁ F₂ F₃) st := by
  intro i
  fin_cases i
  · exact ⟨hL1, hR1⟩
  · exact ⟨hL2, hR2⟩
  · exact ⟨hL3, hR3⟩
  · exact ⟨hL4, hR4⟩

end ArbOrdEngine

/-! ## Section 4: Curve Block Builders (`mkB1CurveBlockA`, `mkB1CurveBlockD`) -/

section CurveBuilders

variable {K L : Type u} [Field K] [Field L]

/-- Curve block on Class `B₁` solving for `a`: `c = C C_c * X^ga`, `d = C D_c * X^de`, `ρ = X^m`. -/
noncomputable def mkB1CurveBlockA (ι : K →+* L) (F₀ F₁ F₂ F₃ : RatFunc K)
    (ga de m : ℤ) (C_c D_c : L) : Matrix (Fin 2) (Fin 2) (RatFunc L) :=
  let ι' := RatFunc.C.comp ι
  let r : RatFunc L := RatFunc.X ^ m
  let c : RatFunc L := RatFunc.C C_c * RatFunc.X ^ ga
  let d : RatFunc L := RatFunc.C D_c * RatFunc.X ^ de
  let a : RatFunc L := -(RatFunc.eval ι' r F₀ * d + RatFunc.eval ι' r F₁ * c +
      RatFunc.eval ι' r F₂ * c * d) / (RatFunc.eval ι' r F₃ * d)
  let b : RatFunc L := r * a * d / c
  !![a, b; c, d]

/-- Curve block on Class `B₁` solving for `d`: `c = C C_c * X^ga`, `a = C A_c * X^al`, `ρ = X^m`. -/
noncomputable def mkB1CurveBlockD (ι : K →+* L) (F₀ F₁ F₂ F₃ : RatFunc K)
    (ga al m : ℤ) (C_c A_c : L) : Matrix (Fin 2) (Fin 2) (RatFunc L) :=
  let ι' := RatFunc.C.comp ι
  let r : RatFunc L := RatFunc.X ^ m
  let c : RatFunc L := RatFunc.C C_c * RatFunc.X ^ ga
  let a : RatFunc L := RatFunc.C A_c * RatFunc.X ^ al
  let d : RatFunc L := -(RatFunc.eval ι' r F₁ * c) /
      (RatFunc.eval ι' r F₀ + RatFunc.eval ι' r F₂ * c + RatFunc.eval ι' r F₃ * a)
  let b : RatFunc L := r * a * d / c
  !![a, b; c, d]

/-- Exact `OnB1`, nonzero cross-ratio, and `BlkHasOrd` certification for `mkB1CurveBlockA`. -/
theorem mkB1CurveBlockA_spec (ι : K →+* L) {F₀ F₁ F₂ F₃ : RatFunc K} {v₁ v₂ v₃ : ℤ} {c₁ c₂ : K}
    (hF₀ : HasOrdVal F₀ 0 1) (hF₁ : HasOrdVal F₁ v₁ c₁)
    (hF₂ : HasOrdVal F₂ v₂ c₂) (hF₃ : HasOrdVal F₃ v₃ 1)
    {C_c D_c : L} (hCc : C_c ≠ 0) (hDc : D_c ≠ 0) (ga de m : ℤ) (hm : 0 < m)
    (m01 m012 : SumMode)
    (h01 : SumCond m01 ⟨de, D_c⟩ ⟨v₁ * m + ga, ι c₁ * C_c⟩)
    (h012 : SumCond m012 (opAdd m01 ⟨de, D_c⟩ ⟨v₁ * m + ga, ι c₁ * C_c⟩)
      ⟨v₂ * m + ga + de, ι c₂ * C_c * D_c⟩) :
    let ι' := RatFunc.C.comp ι
    let M := mkB1CurveBlockA ι F₀ F₁ F₂ F₃ ga de m C_c D_c
    let snum := opAdd m012 (opAdd m01 ⟨de, D_c⟩ ⟨v₁ * m + ga, ι c₁ * C_c⟩)
      ⟨v₂ * m + ga + de, ι c₂ * C_c * D_c⟩
    let sa := opDiv (opNeg snum) ⟨v₃ * m + de, D_c⟩
    OnB1 ι' F₀ F₁ F₂ F₃ M ∧ crossRatio M ≠ 0 ∧
    BlkHasOrd M ⟨sa, ⟨m + sa.k + de - ga, sa.c * D_c / C_c⟩, ⟨ga, C_c⟩, ⟨de, D_c⟩⟩ := by
  set ι' := RatFunc.C.comp ι
  set r : RatFunc L := RatFunc.X ^ m
  set c : RatFunc L := RatFunc.C C_c * RatFunc.X ^ ga
  set d : RatFunc L := RatFunc.C D_c * RatFunc.X ^ de
  set snum := opAdd m012 (opAdd m01 ⟨de, D_c⟩ ⟨v₁ * m + ga, ι c₁ * C_c⟩)
    ⟨v₂ * m + ga + de, ι c₂ * C_c * D_c⟩
  set sa := opDiv (opNeg snum) ⟨v₃ * m + de, D_c⟩
  have hr : HasOrdVal r m 1 := hasOrdVal_X_zpow m
  have hc : HasOrdVal c ga C_c := by simpa only [c, mul_comm] using hasOrdVal_X_zpow_mul_C ga hCc
  have hd : HasOrdVal d de D_c := by simpa only [d, mul_comm] using hasOrdVal_X_zpow_mul_C de hDc
  have he0 := hasOrdVal_eval_ratFunc ι hF₀ hm hr
  have he1 := hasOrdVal_eval_ratFunc ι hF₁ hm hr
  have he2 := hasOrdVal_eval_ratFunc ι hF₂ hm hr
  have he3 := hasOrdVal_eval_ratFunc ι hF₃ hm hr
  simp only [zero_mul, one_zpow, map_one, mul_one] at he0 he1 he2 he3
  have ht0 : HasOrdVal (RatFunc.eval ι' r F₀ * d) de D_c := by
    simpa only [zero_add, one_mul] using hasOrdVal_mul he0.2 hd
  have ht1 : HasOrdVal (RatFunc.eval ι' r F₁ * c) (v₁ * m + ga) (ι c₁ * C_c) :=
    hasOrdVal_mul he1.2 hc
  have ht2 : HasOrdVal (RatFunc.eval ι' r F₂ * c * d) (v₂ * m + ga + de) (ι c₂ * C_c * D_c) :=
    hasOrdVal_mul (hasOrdVal_mul he2.2 hc) hd
  have hden : HasOrdVal (RatFunc.eval ι' r F₃ * d) (v₃ * m + de) D_c := by
    simpa only [one_mul] using hasOrdVal_mul he3.2 hd
  have hsum := hasOrdVal_opAdd' (hasOrdVal_opAdd' ht0 ht1 h01) ht2 h012
  have ha : HasOrdVal (-(RatFunc.eval ι' r F₀ * d + RatFunc.eval ι' r F₁ * c +
      RatFunc.eval ι' r F₂ * c * d) / (RatFunc.eval ι' r F₃ * d)) sa.k sa.c :=
    hasOrdVal_div (hasOrdVal_neg hsum) hden
  set a := -(RatFunc.eval ι' r F₀ * d + RatFunc.eval ι' r F₁ * c +
      RatFunc.eval ι' r F₂ * c * d) / (RatFunc.eval ι' r F₃ * d)
  set b := r * a * d / c
  have hb : HasOrdVal b (m + sa.k + de - ga) (sa.c * D_c / C_c) := by
    simpa only [b, one_mul] using hasOrdVal_div (hasOrdVal_mul (hasOrdVal_mul hr ha) hd) hc
  have ha_ne : a ≠ 0 := hasOrdVal_ne_zero ha
  have hc_ne : c ≠ 0 := hasOrdVal_ne_zero hc
  have hd_ne : d ≠ 0 := hasOrdVal_ne_zero hd
  have hF3_ne : RatFunc.eval ι' r F₃ ≠ 0 := hasOrdVal_ne_zero he3.2
  have hMcr : crossRatio (mkB1CurveBlockA ι F₀ F₁ F₂ F₃ ga de m C_c D_c) = r := by
    simp only [mkB1CurveBlockA, crossRatio, Matrix.of_apply, Matrix.cons_val',
      Matrix.cons_val_zero, Matrix.cons_val_one]
    change b * c / (a * d) = r
    dsimp only [b]; field_simp [ha_ne, hc_ne, hd_ne]
  have hblk : BlkHasOrd (mkB1CurveBlockA ι F₀ F₁ F₂ F₃ ga de m C_c D_c)
      ⟨sa, ⟨m + sa.k + de - ga, sa.c * D_c / C_c⟩, ⟨ga, C_c⟩, ⟨de, D_c⟩⟩ := ⟨ha, hb, hc, hd⟩
  refine ⟨⟨hasOrdVal_ne_zero (blkHasOrd_det hblk (by dsimp only; omega)), ha_ne, hd_ne,
      hMcr.symm ▸ he0.1, hMcr.symm ▸ he1.1, hMcr.symm ▸ he2.1, hMcr.symm ▸ he3.1, ?_⟩,
    hMcr.symm ▸ hasOrdVal_ne_zero hr, hblk⟩
  simp only [evalB1]
  rw [hMcr]
  simp only [mkB1CurveBlockA, Matrix.of_apply, Matrix.cons_val',
    Matrix.cons_val_zero, Matrix.cons_val_one]
  change RatFunc.eval ι' r F₀ * d + RatFunc.eval ι' r F₁ * c +
    RatFunc.eval ι' r F₂ * c * d + RatFunc.eval ι' r F₃ * a * d = 0
  dsimp only [a]; field_simp [hF3_ne, hd_ne]; ring

/-- Exact `OnB1`, nonzero cross-ratio, and `BlkHasOrd` certification for `mkB1CurveBlockD`. -/
theorem mkB1CurveBlockD_spec (ι : K →+* L) {F₀ F₁ F₂ F₃ : RatFunc K} {v₁ v₂ v₃ : ℤ} {c₁ c₂ : K}
    (hF₀ : HasOrdVal F₀ 0 1) (hF₁ : HasOrdVal F₁ v₁ c₁)
    (hF₂ : HasOrdVal F₂ v₂ c₂) (hF₃ : HasOrdVal F₃ v₃ 1)
    {C_c A_c : L} (hCc : C_c ≠ 0) (hAc : A_c ≠ 0) (ga al m : ℤ) (hm : 0 < m)
    (m02 m023 : SumMode)
    (h02 : SumCond m02 ⟨0, 1⟩ ⟨v₂ * m + ga, ι c₂ * C_c⟩)
    (h023 : SumCond m023 (opAdd m02 ⟨0, 1⟩ ⟨v₂ * m + ga, ι c₂ * C_c⟩) ⟨v₃ * m + al, A_c⟩) :
    let ι' := RatFunc.C.comp ι
    let M := mkB1CurveBlockD ι F₀ F₁ F₂ F₃ ga al m C_c A_c
    let sden := opAdd m023 (opAdd m02 ⟨0, 1⟩ ⟨v₂ * m + ga, ι c₂ * C_c⟩) ⟨v₃ * m + al, A_c⟩
    let sd := opDiv ⟨v₁ * m + ga, -(ι c₁ * C_c)⟩ sden
    OnB1 ι' F₀ F₁ F₂ F₃ M ∧ crossRatio M ≠ 0 ∧
    BlkHasOrd M ⟨⟨al, A_c⟩, ⟨m + al + sd.k - ga, A_c * sd.c / C_c⟩, ⟨ga, C_c⟩, sd⟩ := by
  set ι' := RatFunc.C.comp ι
  set r : RatFunc L := RatFunc.X ^ m
  set c : RatFunc L := RatFunc.C C_c * RatFunc.X ^ ga
  set a : RatFunc L := RatFunc.C A_c * RatFunc.X ^ al
  set sden := opAdd m023 (opAdd m02 ⟨0, 1⟩ ⟨v₂ * m + ga, ι c₂ * C_c⟩) ⟨v₃ * m + al, A_c⟩
  set sd := opDiv ⟨v₁ * m + ga, -(ι c₁ * C_c)⟩ sden
  have hr : HasOrdVal r m 1 := hasOrdVal_X_zpow m
  have hc : HasOrdVal c ga C_c := by simpa only [c, mul_comm] using hasOrdVal_X_zpow_mul_C ga hCc
  have ha : HasOrdVal a al A_c := by simpa only [a, mul_comm] using hasOrdVal_X_zpow_mul_C al hAc
  have he0 := hasOrdVal_eval_ratFunc ι hF₀ hm hr
  have he1 := hasOrdVal_eval_ratFunc ι hF₁ hm hr
  have he2 := hasOrdVal_eval_ratFunc ι hF₂ hm hr
  have he3 := hasOrdVal_eval_ratFunc ι hF₃ hm hr
  simp only [zero_mul, one_zpow, map_one, mul_one] at he0 he1 he2 he3
  have ht0 : HasOrdVal (RatFunc.eval ι' r F₀) 0 1 := he0.2
  have ht2 : HasOrdVal (RatFunc.eval ι' r F₂ * c) (v₂ * m + ga) (ι c₂ * C_c) :=
    hasOrdVal_mul he2.2 hc
  have ht3 : HasOrdVal (RatFunc.eval ι' r F₃ * a) (v₃ * m + al) A_c := by
    simpa only [one_mul] using hasOrdVal_mul he3.2 ha
  have hnum : HasOrdVal (-(RatFunc.eval ι' r F₁ * c)) (v₁ * m + ga) (-(ι c₁ * C_c)) :=
    hasOrdVal_neg (hasOrdVal_mul he1.2 hc)
  have hden := hasOrdVal_opAdd' (hasOrdVal_opAdd' ht0 ht2 h02) ht3 h023
  have hd : HasOrdVal (-(RatFunc.eval ι' r F₁ * c) /
      (RatFunc.eval ι' r F₀ + RatFunc.eval ι' r F₂ * c + RatFunc.eval ι' r F₃ * a)) sd.k sd.c :=
    hasOrdVal_div hnum hden
  set d := -(RatFunc.eval ι' r F₁ * c) /
      (RatFunc.eval ι' r F₀ + RatFunc.eval ι' r F₂ * c + RatFunc.eval ι' r F₃ * a)
  set b := r * a * d / c
  have hb : HasOrdVal b (m + al + sd.k - ga) (A_c * sd.c / C_c) := by
    simpa only [b, one_mul] using hasOrdVal_div (hasOrdVal_mul (hasOrdVal_mul hr ha) hd) hc
  have ha_ne : a ≠ 0 := hasOrdVal_ne_zero ha
  have hc_ne : c ≠ 0 := hasOrdVal_ne_zero hc
  have hd_ne : d ≠ 0 := hasOrdVal_ne_zero hd
  have hden_ne : RatFunc.eval ι' r F₀ + RatFunc.eval ι' r F₂ * c + RatFunc.eval ι' r F₃ * a ≠ 0 :=
    hasOrdVal_ne_zero hden
  have hMcr : crossRatio (mkB1CurveBlockD ι F₀ F₁ F₂ F₃ ga al m C_c A_c) = r := by
    simp only [mkB1CurveBlockD, crossRatio, Matrix.of_apply, Matrix.cons_val',
      Matrix.cons_val_zero, Matrix.cons_val_one]
    change b * c / (a * d) = r
    dsimp only [b]; field_simp [ha_ne, hc_ne, hd_ne]
  have hblk : BlkHasOrd (mkB1CurveBlockD ι F₀ F₁ F₂ F₃ ga al m C_c A_c)
      ⟨⟨al, A_c⟩, ⟨m + al + sd.k - ga, A_c * sd.c / C_c⟩, ⟨ga, C_c⟩, sd⟩ := ⟨ha, hb, hc, hd⟩
  refine ⟨⟨hasOrdVal_ne_zero (blkHasOrd_det hblk (by dsimp only; omega)), ha_ne, hd_ne,
      hMcr.symm ▸ he0.1, hMcr.symm ▸ he1.1, hMcr.symm ▸ he2.1, hMcr.symm ▸ he3.1, ?_⟩,
    hMcr.symm ▸ hasOrdVal_ne_zero hr, hblk⟩
  simp only [evalB1]
  rw [hMcr]
  simp only [mkB1CurveBlockD, Matrix.of_apply, Matrix.cons_val',
    Matrix.cons_val_zero, Matrix.cons_val_one]
  change RatFunc.eval ι' r F₀ * d + RatFunc.eval ι' r F₁ * c +
    RatFunc.eval ι' r F₂ * c * d + RatFunc.eval ι' r F₃ * a * d = 0
  have hmul : (RatFunc.eval ι' r F₀ + RatFunc.eval ι' r F₂ * c + RatFunc.eval ι' r F₃ * a) * d =
      -(RatFunc.eval ι' r F₁ * c) := mul_div_cancel₀ _ hden_ne
  linear_combination hmul

end CurveBuilders

/-! ## Section 5: General Normalization Transport (`transport_b1_arb`) &
    `RatFunc (RatFunc K) → RatFunc K` Specialization (`specialize_ratFunc_ratFunc`) -/

section TransportAndSpec

variable {K : Type u} [Field K]

/-- **Universal arbitrary-valuation normalization transport:**
Given arbitrary `F₀, F₁, F₂, F₃ : RatFunc K` with `HasOrdVal F_r v_r c_r`, if the normalized
quadruple `(G₀, G₁, G₂, G₃)` with orders `(0, v₁-v₀, v₂-v₀, v₃-v₀)` and leading values
`(1, c₁/c₃, c₂/c₀, 1)` admits a `B1DomainNZ` witness with a `PGL₂`-non-proportional slot,
then `(F₀, F₁, F₂, F₃)` fails both `GL₂`-TE and `PGL₂`-TE directly over `RatFunc K`! -/
theorem transport_b1_arb {F₀ F₁ F₂ F₃ : RatFunc K}
    {v₀ v₁ v₂ v₃ : ℤ} {c₀ c₁ c₂ c₃ : K}
    (hF₀ : HasOrdVal F₀ v₀ c₀) (hF₁ : HasOrdVal F₁ v₁ c₁)
    (hF₂ : HasOrdVal F₂ v₂ c₂) (hF₃ : HasOrdVal F₃ v₃ c₃)
    (hnorm : ∀ {G₀ G₁ G₂ G₃ : RatFunc K},
      HasOrdVal G₀ 0 1 → HasOrdVal G₁ (v₁ - v₀) (c₁ / c₃) →
      HasOrdVal G₂ (v₂ - v₀) (c₂ / c₀) → HasOrdVal G₃ (v₃ - v₀) 1 →
      let ι := RatFunc.C.comp (RingHom.id K)
      let R := localMapB1 ι G₀ G₁ G₂ G₃
      ∃ stG : State (Matrix (Fin 2) (Fin 2) (RatFunc K)),
        (∀ i, OnB1 ι G₀ G₁ G₂ G₃ (stG i) ∧ crossRatio (stG i) ≠ 0) ∧
        PathsDomain R (B1DomainNZ G₀ G₁ G₂ G₃) stG ∧
        ∃ (slot : Fin 6) (r c : Fin 2),
          rightPath R stG slot r c * leftPath R stG slot 0 0 ≠
          rightPath R stG slot 0 0 * leftPath R stG slot r c) :
    let ι := RatFunc.C.comp (RingHom.id K)
    let R := localMapB1 ι F₀ F₁ F₂ F₃
    ∃ st : State (Matrix (Fin 2) (Fin 2) (RatFunc K)),
      (∀ i, OnB1 ι F₀ F₁ F₂ F₃ (st i)) ∧
      PathsDomain R (B1Domain ι F₀ F₁ F₂ F₃) st ∧
      leftPath R st ≠ rightPath R st ∧
      ∃ slot : Fin 6, ∀ lam : RatFunc K, rightPath R st slot ≠ lam • leftPath R st slot := by
  set ι := RatFunc.C.comp (RingHom.id K)
  set l : K := c₀ / c₃
  have hl : l ≠ 0 := div_ne_zero hF₀.1 hF₃.1
  set g : RatFunc K := RatFunc.C c₀⁻¹ * RatFunc.X ^ (-v₀)
  have hg_ord : HasOrdVal g (-v₀) c₀⁻¹ := by
    simpa only [g, mul_comm] using hasOrdVal_X_zpow_mul_C (-v₀) (inv_ne_zero hF₀.1)
  set F₁' : RatFunc K := RatFunc.C l * F₁
  set F₃' : RatFunc K := RatFunc.C l * F₃
  set G₀ : RatFunc K := g * F₀
  set G₁ : RatFunc K := g * F₁'
  set G₂ : RatFunc K := g * F₂
  set G₃ : RatFunc K := g * F₃'
  have hG₀ : HasOrdVal G₀ 0 1 := by
    have h := hasOrdVal_mul hg_ord hF₀
    simpa [G₀, inv_mul_cancel₀ hF₀.1] using h
  have hG₁ : HasOrdVal G₁ (v₁ - v₀) (c₁ / c₃) := by
    have h := hasOrdVal_mul hg_ord (hasOrdVal_mul (hasOrdVal_C hl) hF₁)
    have hk : -v₀ + (0 + v₁) = v₁ - v₀ := by omega
    have hc : c₀⁻¹ * (l * c₁) = c₁ / c₃ := by dsimp [l]; field_simp [hF₀.1, hF₃.1]
    rw [hk, hc] at h; exact h
  have hG₂ : HasOrdVal G₂ (v₂ - v₀) (c₂ / c₀) := by
    have h := hasOrdVal_mul hg_ord hF₂
    have hk : -v₀ + v₂ = v₂ - v₀ := by omega
    have hc : c₀⁻¹ * c₂ = c₂ / c₀ := by field_simp [hF₀.1]
    rw [hk, hc] at h; exact h
  have hG₃ : HasOrdVal G₃ (v₃ - v₀) 1 := by
    have h := hasOrdVal_mul hg_ord (hasOrdVal_mul (hasOrdVal_C hl) hF₃)
    have hk : -v₀ + (0 + v₃) = v₃ - v₀ := by omega
    have hc : c₀⁻¹ * (l * c₃) = 1 := by dsimp [l]; field_simp [hF₀.1, hF₃.1]
    rw [hk, hc] at h; exact h
  obtain ⟨stG, hstG_on, hstG_dom, slot, r, c, hstG_cross⟩ := hnorm hG₀ hG₁ hG₂ hG₃
  have hg_reg : ∀ (rr : RatFunc K), rr ≠ 0 →
      g.denom.eval₂ ι rr ≠ 0 ∧ RatFunc.eval ι rr g ≠ 0 := by
    intro rr hrr
    have hden : g.denom.eval₂ ι rr ≠ 0 := by
      cases hv : (-v₀ : ℤ) with
      | ofNat n =>
        have h1 : g = rfPoly (Polynomial.C c₀⁻¹ * Polynomial.X ^ n) := by
          simp only [g, hv, Int.ofNat_eq_natCast, zpow_natCast, rfPoly, map_mul, map_pow,
            RatFunc.algebraMap_C, RatFunc.algebraMap_X]
        rw [h1, RatFunc.denom_algebraMap]; simp
      | negSucc n =>
        have h1 : g = rfPoly (Polynomial.C c₀⁻¹) / rfPoly (Polynomial.X ^ (n + 1)) := by
          simp only [g, hv, zpow_negSucc, div_eq_mul_inv, rfPoly, map_pow,
            RatFunc.algebraMap_C, RatFunc.algebraMap_X]
        have hdvd : g.denom ∣ Polynomial.X ^ (n + 1) :=
          (RatFunc.denom_dvd (pow_ne_zero (n + 1) Polynomial.X_ne_zero)).mpr
            ⟨Polynomial.C c₀⁻¹, h1⟩
        intro h0
        have := Polynomial.eval₂_eq_zero_of_dvd_of_eval₂_eq_zero ι rr hdvd h0
        simp only [Polynomial.eval₂_pow, Polynomial.eval₂_X] at this
        exact pow_ne_zero (n + 1) hrr this
    refine ⟨hden, ?_⟩
    cases hv : (-v₀ : ℤ) with
    | ofNat n =>
      have h1 : g = rfPoly (Polynomial.C c₀⁻¹ * Polynomial.X ^ n) := by
        simp only [g, hv, Int.ofNat_eq_natCast, zpow_natCast, rfPoly, map_mul, map_pow,
          RatFunc.algebraMap_C, RatFunc.algebraMap_X]
      have h2 : RatFunc.eval ι rr g = ι c₀⁻¹ * rr ^ n := by
        rw [h1, RatFunc.eval, RatFunc.num_algebraMap, RatFunc.denom_algebraMap]
        simp only [Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_pow,
          Polynomial.eval₂_X, Polynomial.eval₂_one, div_one]
      rw [h2]
      exact mul_ne_zero ((map_ne_zero_iff ι ι.injective).mpr (inv_ne_zero hF₀.1))
        (pow_ne_zero n hrr)
    | negSucc n =>
      have h1 : g = rfPoly (Polynomial.C c₀⁻¹) / rfPoly (Polynomial.X ^ (n + 1)) := by
        simp only [g, hv, zpow_negSucc, div_eq_mul_inv, rfPoly, map_pow,
          RatFunc.algebraMap_C, RatFunc.algebraMap_X]
      have hmul : g.num * Polynomial.X ^ (n + 1) = Polynomial.C c₀⁻¹ * g.denom := by
        have hnd : rfPoly g.num / rfPoly g.denom =
            rfPoly (Polynomial.C c₀⁻¹) / rfPoly (Polynomial.X ^ (n + 1)) := by
          rw [RatFunc.num_div_denom, h1]
        have hXne : rfPoly (Polynomial.X ^ (n + 1) : Polynomial K) ≠ 0 :=
          rfPoly_ne_zero (pow_ne_zero (n + 1) Polynomial.X_ne_zero)
        have hdne : rfPoly g.denom ≠ 0 := rfPoly_ne_zero (RatFunc.denom_ne_zero g)
        have hcross : rfPoly g.num * rfPoly (Polynomial.X ^ (n + 1)) =
            rfPoly (Polynomial.C c₀⁻¹) * rfPoly g.denom := by
          field_simp [hdne, hXne] at hnd
          simpa only [one_div, mul_comm] using hnd
        exact IsFractionRing.injective (Polynomial K) (RatFunc K)
          (by simpa only [rfPoly, map_mul] using hcross)
      have hev := congrArg (Polynomial.eval₂ ι rr) hmul
      simp only [Polynomial.eval₂_mul, Polynomial.eval₂_pow, Polynomial.eval₂_X,
        Polynomial.eval₂_C] at hev
      have hnum_ne : g.num.eval₂ ι rr ≠ 0 := by
        intro h0; rw [h0, zero_mul] at hev
        exact mul_ne_zero ((map_ne_zero_iff ι ι.injective).mpr (inv_ne_zero hF₀.1)) hden hev.symm
      exact div_ne_zero hnum_ne hden
  have hF_denom_of_G : ∀ (F : RatFunc K) (rr : RatFunc K), rr ≠ 0 →
      (g * F).denom.eval₂ ι rr ≠ 0 → F.denom.eval₂ ι rr ≠ 0 := by
    intro F rr hrr hGden hF0
    have hginv_reg : (g⁻¹).denom.eval₂ ι rr ≠ 0 := by
      have hCinv : (RatFunc.C c₀⁻¹)⁻¹ = RatFunc.C c₀ := by rw [map_inv₀, inv_inv]
      cases hv : (v₀ : ℤ) with
      | ofNat n =>
        have h1 : g⁻¹ = rfPoly (Polynomial.C c₀ * Polynomial.X ^ n) := by
          simp only [g, mul_inv, hCinv, ← zpow_neg, neg_neg, hv, Int.ofNat_eq_natCast,
            zpow_natCast, rfPoly, map_mul, map_pow, RatFunc.algebraMap_C, RatFunc.algebraMap_X]
        rw [h1, RatFunc.denom_algebraMap]; simp
      | negSucc n =>
        have h1 : g⁻¹ = rfPoly (Polynomial.C c₀) / rfPoly (Polynomial.X ^ (n + 1)) := by
          simp only [g, mul_inv, hCinv, ← zpow_neg, neg_neg, hv, zpow_negSucc,
            div_eq_mul_inv, rfPoly, map_pow, RatFunc.algebraMap_C, RatFunc.algebraMap_X]
        have hdvd : (g⁻¹).denom ∣ Polynomial.X ^ (n + 1) :=
          (RatFunc.denom_dvd (pow_ne_zero (n + 1) Polynomial.X_ne_zero)).mpr ⟨Polynomial.C c₀, h1⟩
        intro h0
        have := Polynomial.eval₂_eq_zero_of_dvd_of_eval₂_eq_zero ι rr hdvd h0
        simp only [Polynomial.eval₂_pow, Polynomial.eval₂_X] at this
        exact pow_ne_zero (n + 1) hrr this
    have hdvd : F.denom ∣ (g⁻¹).denom * (g * F).denom := by
      have heq : g⁻¹ * (g * F) = F := by
        rw [← mul_assoc, inv_mul_cancel₀ (hasOrdVal_ne_zero hg_ord), one_mul]
      have h := RatFunc.denom_mul_dvd g⁻¹ (g * F)
      rwa [heq] at h
    have h0 := Polynomial.eval₂_eq_zero_of_dvd_of_eval₂_eq_zero ι rr hdvd hF0
    rw [Polynomial.eval₂_mul] at h0
    rcases mul_eq_zero.mp h0 with h1 | h2
    · exact hginv_reg h1
    · exact hGden h2
  set S : Matrix (Fin 2) (Fin 2) (RatFunc K) → Matrix (Fin 2) (Fin 2) (RatFunc K) :=
    fun M ↦ scaleGL2 (ι l) M
  set RG := localMapB1 ι G₀ G₁ G₂ G₃
  set RF := localMapB1 ι F₀ F₁ F₂ F₃
  have hstep_tr : ∀ q : Triple (Matrix (Fin 2) (Fin 2) (RatFunc K)),
      B1DomainNZ G₀ G₁ G₂ G₃ q →
      B1Domain ι F₀ F₁ F₂ F₃ (S q.1, S q.2.1, S q.2.2) ∧
      RF (S q.1, S q.2.1, S q.2.2) = (S (RG q).1, S (RG q).2.1, S (RG q).2.2) := by
    intro q ⟨hDq, hru, hrv, hrw⟩
    have hgu := hg_reg _ hru; have hgv := hg_reg _ hrv; have hgw := hg_reg _ hrw
    have hDq0 := hDq
    obtain ⟨_, _, _, _, _, _,
      hu0, hu1, hu2, hu3, hv0, hv1, hv2, hv3, hw0, hw1, hw2, hw3, _, _, _, _⟩ := hDq0
    have hFu0 := hF_denom_of_G F₀ _ hru hu0; have hFu1 := hF_denom_of_G F₁' _ hru hu1
    have hFu2 := hF_denom_of_G F₂ _ hru hu2; have hFu3 := hF_denom_of_G F₃' _ hru hu3
    have hFv0 := hF_denom_of_G F₀ _ hrv hv0; have hFv1 := hF_denom_of_G F₁' _ hrv hv1
    have hFv2 := hF_denom_of_G F₂ _ hrv hv2; have hFv3 := hF_denom_of_G F₃' _ hrv hv3
    have hFw0 := hF_denom_of_G F₀ _ hrw hw0; have hFw1 := hF_denom_of_G F₁' _ hrw hw1
    have hFw2 := hF_denom_of_G F₂ _ hrw hw2; have hFw3 := hF_denom_of_G F₃' _ hrw hw3
    have hDF' : B1Domain ι F₀ F₁' F₂ F₃' q :=
      solveB1Domain_of_mul_scalar ι hDq hgu hgv hgw
        hFu0 hFu1 hFu2 hFu3 hFv0 hFv1 hFv2 hFv3 hFw0 hFw1 hFw2 hFw3
    have hRG_eq : RG q = localMapB1 ι F₀ F₁' F₂ F₃' q :=
      solveB1_mul_scalar ι (revProd q) hgu hgv hgw
        hFu0 hFu1 hFu2 hFu3 hFv0 hFv1 hFv2 hFv3 hFw0 hFw1 hFw2 hFw3
    have hsc := scaleGL2_localMapB1 ι F₀ F₁ F₂ F₃ hl q hDF'
    exact ⟨hsc.1, by rw [hRG_eq]; exact hsc.2⟩
  have honTriple_S : ∀ (i j k : Fin 6) (s : State (Matrix (Fin 2) (Fin 2) (RatFunc K))),
      B1DomainNZ G₀ G₁ G₂ G₃ (readTriple s i j k) →
      B1Domain ι F₀ F₁ F₂ F₃ (readTriple (fun m ↦ S (s m)) i j k) ∧
      onTriple RF i j k (fun m ↦ S (s m)) = fun m ↦ S (onTriple RG i j k s m) := by
    intro i j k s hD
    obtain ⟨hDF, hReq⟩ := hstep_tr (readTriple s i j k) hD
    refine ⟨hDF, ?_⟩
    funext m
    simp only [onTriple, readTriple, Function.update_apply] at hReq ⊢
    rw [hReq]; split_ifs <;> rfl
  let st : State (Matrix (Fin 2) (Fin 2) (RatFunc K)) := fun i ↦ S (stG i)
  have hst_on : ∀ i, OnB1 ι F₀ F₁ F₂ F₃ (st i) := fun i ↦ by
    obtain ⟨honG, hcr⟩ := hstG_on i
    have hg := hg_reg _ hcr
    obtain ⟨hdet, ha, hd, h0d, h1d, h2d, h3d, heq⟩ := honG
    have h0' := hF_denom_of_G F₀ _ hcr h0d; have h1' := hF_denom_of_G F₁' _ hcr h1d
    have h2' := hF_denom_of_G F₂ _ hcr h2d; have h3' := hF_denom_of_G F₃' _ hcr h3d
    have honF' : OnB1 ι F₀ F₁' F₂ F₃' (stG i) := by
      refine ⟨hdet, ha, hd, h0', h1', h2', h3', ?_⟩
      simp only [evalB1, G₀, G₁, G₂, G₃] at heq ⊢
      rw [RatFunc.eval_mul (f := ι) (a := crossRatio (stG i)) hg.1 h0',
        RatFunc.eval_mul (f := ι) (a := crossRatio (stG i)) hg.1 h1',
        RatFunc.eval_mul (f := ι) (a := crossRatio (stG i)) hg.1 h2',
        RatFunc.eval_mul (f := ι) (a := crossRatio (stG i)) hg.1 h3'] at heq
      have hfac : RatFunc.eval ι (crossRatio (stG i)) g *
          (RatFunc.eval ι (crossRatio (stG i)) F₀ * stG i 1 1 +
            RatFunc.eval ι (crossRatio (stG i)) F₁' * stG i 1 0 +
            RatFunc.eval ι (crossRatio (stG i)) F₂ * stG i 1 0 * stG i 1 1 +
            RatFunc.eval ι (crossRatio (stG i)) F₃' * stG i 0 0 * stG i 1 1) = 0 := by
        linear_combination heq
      exact (mul_eq_zero.mp hfac).resolve_left hg.2
    exact (scaleGL2_onB1_iff ι F₀ F₁ F₂ F₃ hl (stG i)).mpr honF'
  obtain ⟨hGL1, hGR1⟩ := hstG_dom 0; obtain ⟨hGL2, hGR2⟩ := hstG_dom 1
  obtain ⟨hGL3, hGR3⟩ := hstG_dom 2; obtain ⟨hGL4, hGR4⟩ := hstG_dom 3
  obtain ⟨hFL1, heqL1⟩ := honTriple_S 0 1 2 stG hGL1
  obtain ⟨hFL2, heqL2⟩ := honTriple_S 0 3 4 (step₁₂₃ RG stG) hGL2
  obtain ⟨hFL3, heqL3⟩ := honTriple_S 1 3 5 (step₁₂₄ RG (step₁₂₃ RG stG)) hGL3
  obtain ⟨hFL4, heqL4⟩ := honTriple_S 2 4 5 (step₁₃₄ RG (step₁₂₄ RG (step₁₂₃ RG stG))) hGL4
  obtain ⟨hFR1, heqR1⟩ := honTriple_S 2 4 5 stG hGR1
  obtain ⟨hFR2, heqR2⟩ := honTriple_S 1 3 5 (step₂₃₄ RG stG) hGR2
  obtain ⟨hFR3, heqR3⟩ := honTriple_S 0 3 4 (step₁₃₄ RG (step₂₃₄ RG stG)) hGR3
  obtain ⟨hFR4, heqR4⟩ := honTriple_S 0 1 2 (step₁₂₄ RG (step₁₃₄ RG (step₂₃₄ RG stG))) hGR4
  have hL_eq : leftPath RF st = fun m ↦ S (leftPath RG stG m) := by
    simp only [leftPath, step₁₂₃, step₁₂₄, step₁₃₄, step₂₃₄, st] at heqL1 heqL2 heqL3 heqL4 ⊢
    rw [heqL1, heqL2, heqL3, heqL4]
  have hR_eq : rightPath RF st = fun m ↦ S (rightPath RG stG m) := by
    simp only [rightPath, step₁₂₃, step₁₂₄, step₁₃₄, step₂₃₄, st] at heqR1 heqR2 heqR3 heqR4 ⊢
    rw [heqR1, heqR2, heqR3, heqR4]
  have hPD : PathsDomain RF (B1Domain ι F₀ F₁ F₂ F₃) st := by
    intro i
    simp only [step₁₂₃, step₁₂₄, step₁₃₄, step₂₃₄] at hFL1 hFL2 hFL3 hFL4 hFR1 hFR2 hFR3 hFR4 heqL1 heqL2 heqL3 heqR1 heqR2 heqR3
    fin_cases i
    · exact ⟨hFL1, hFR1⟩
    · exact ⟨by simpa [leftInputs, step₁₂₃, st, heqL1] using hFL2,
             by simpa [rightInputs, step₂₃₄, st, heqR1] using hFR2⟩
    · exact ⟨by simpa [leftInputs, step₁₂₃, step₁₂₄, st, heqL1, heqL2] using hFL3,
             by simpa [rightInputs, step₂₃₄, step₁₃₄, st, heqR1, heqR2] using hFR3⟩
    · exact ⟨by simpa [leftInputs, step₁₂₃, step₁₂₄, step₁₃₄, st, heqL1, heqL2, heqL3] using hFL4,
             by simpa [rightInputs, step₂₃₄, step₁₃₄, step₁₂₄, st, heqR1, heqR2, heqR3] using hFR4⟩
  have hil : ι l ≠ 0 := (map_ne_zero_iff ι ι.injective).mpr hl
  have hcross : rightPath RF st slot r c * leftPath RF st slot 0 0 ≠
      rightPath RF st slot 0 0 * leftPath RF st slot r c := by
    rw [hL_eq, hR_eq]
    intro h0; apply hstG_cross
    fin_cases r <;> fin_cases c
    · rfl
    · simp [S, scaleGL2] at h0
      have hfac : ι l * (rightPath RG stG slot 0 1 * leftPath RG stG slot 0 0 -
          rightPath RG stG slot 0 0 * leftPath RG stG slot 0 1) = 0 := by linear_combination h0
      exact sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_left hil)
    · simp [S, scaleGL2] at h0
      have hfac : ι l * (rightPath RG stG slot 1 0 * leftPath RG stG slot 0 0 -
          rightPath RG stG slot 0 0 * leftPath RG stG slot 1 0) = 0 := by linear_combination h0
      exact sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_left hil)
    · simp [S, scaleGL2] at h0; field_simp [hil] at h0; exact h0
  have hnot_proj : ∀ lam : RatFunc K, rightPath RF st slot ≠ lam • leftPath RF st slot := by
    intro lam hlam
    have h00 := congrFun (congrFun hlam 0) 0
    have hrc := congrFun (congrFun hlam r) c
    simp only [Matrix.smul_apply, smul_eq_mul] at h00 hrc
    apply hcross; rw [h00, hrc]; ring
  exact ⟨st, hst_on, hPD,
    fun h ↦ hnot_proj 1 (by simp only [one_smul]; exact congrFun h.symm slot),
    slot, hnot_proj⟩

/-! ### Clean Existential `HasSpecAt` Specialization (`RatFunc (RatFunc K) → RatFunc K`) -/

/-- A polynomial in `(RatFunc K)[X]` is regular at `t : K` if none of its coefficient
denominators vanish at `t`. -/
def PolyRegAt (t : K) (p : Polynomial (RatFunc K)) : Prop :=
  ∀ i : ℕ, (p.coeff i).denom.eval t ≠ 0

/-- Evaluate every coefficient of `p : Polynomial (RatFunc K)` at `t : K`. -/
noncomputable def polyEvalT (t : K) (p : Polynomial (RatFunc K)) : Polynomial K :=
  ∑ i ∈ p.support, Polynomial.monomial i (RatFunc.eval (RingHom.id K) t (p.coeff i))

theorem polyEvalT_coeff (t : K) (p : Polynomial (RatFunc K)) (i : ℕ) :
    (polyEvalT t p).coeff i = RatFunc.eval (RingHom.id K) t (p.coeff i) := by
  classical
  simp only [polyEvalT, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial]
  by_cases hi : i ∈ p.support
  · rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hji; simp [hji]
    · intro h; exact absurd hi h
  · rw [Finset.sum_eq_zero]
    · have hp0 : p.coeff i = 0 := by simpa [Polynomial.mem_support_iff] using hi
      simp [hp0]
    · intro j hj; have hji : j ≠ i := fun h ↦ hi (h ▸ hj); simp [hji]

private theorem eval_ratFunc_denom_neg (t : K) (c : RatFunc K) (h : c.denom.eval t ≠ 0) :
    (-c).denom.eval t ≠ 0 := by
  intro h0
  have hdvd : (-c).denom ∣ c.denom := by
    have h1 := RatFunc.denom_mul_dvd (-1 : RatFunc K) c
    have h1d : (-1 : RatFunc K).denom = 1 := by
      have : (-1 : RatFunc K) = RatFunc.C (-1) := by simp
      rw [this, RatFunc.denom_C]
    simpa [h1d] using h1
  exact h (Polynomial.eval_eq_zero_of_dvd_of_eval_eq_zero hdvd h0)

private theorem eval_ratFunc_denom_add (t : K) {a b : RatFunc K}
    (ha : a.denom.eval t ≠ 0) (hb : b.denom.eval t ≠ 0) :
    (a + b).denom.eval t ≠ 0 := by
  intro h0
  have h1 := Polynomial.eval_eq_zero_of_dvd_of_eval_eq_zero (RatFunc.denom_add_dvd a b) h0
  rw [Polynomial.eval_mul] at h1
  exact (mul_eq_zero.mp h1).elim ha hb

private theorem eval_ratFunc_denom_mul (t : K) {a b : RatFunc K}
    (ha : a.denom.eval t ≠ 0) (hb : b.denom.eval t ≠ 0) :
    (a * b).denom.eval t ≠ 0 := by
  intro h0
  have h1 := Polynomial.eval_eq_zero_of_dvd_of_eval_eq_zero (RatFunc.denom_mul_dvd a b) h0
  rw [Polynomial.eval_mul] at h1
  exact (mul_eq_zero.mp h1).elim ha hb

theorem polyRegAt_zero (t : K) : PolyRegAt t (0 : Polynomial (RatFunc K)) := fun i ↦ by simp

theorem polyRegAt_one (t : K) : PolyRegAt t (1 : Polynomial (RatFunc K)) := fun i ↦ by
  rw [Polynomial.coeff_one]; split_ifs <;> simp

theorem polyRegAt_C (t : K) {c : RatFunc K} (hc : c.denom.eval t ≠ 0) :
    PolyRegAt t (Polynomial.C c) := fun i ↦ by
  rw [Polynomial.coeff_C]; split_ifs <;> simp [hc]

theorem polyRegAt_neg {t : K} {p : Polynomial (RatFunc K)} (hp : PolyRegAt t p) :
    PolyRegAt t (-p) := fun i ↦ by
  rw [Polynomial.coeff_neg]; exact eval_ratFunc_denom_neg t _ (hp i)

theorem polyRegAt_add {t : K} {p q : Polynomial (RatFunc K)}
    (hp : PolyRegAt t p) (hq : PolyRegAt t q) : PolyRegAt t (p + q) := fun i ↦ by
  rw [Polynomial.coeff_add]; exact eval_ratFunc_denom_add t (hp i) (hq i)

theorem polyRegAt_mul {t : K} {p q : Polynomial (RatFunc K)}
    (hp : PolyRegAt t p) (hq : PolyRegAt t q) : PolyRegAt t (p * q) := fun i ↦ by
  rw [Polynomial.coeff_mul]
  have hsum : ∀ s : Finset (ℕ × ℕ),
      (∑ x ∈ s, p.coeff x.1 * q.coeff x.2).denom.eval t ≠ 0 := by
    intro s; classical
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.sum_insert ha]
      exact eval_ratFunc_denom_add t (eval_ratFunc_denom_mul t (hp a.1) (hq a.2)) ih
  exact hsum _

theorem polyEvalT_zero (t : K) : polyEvalT t (0 : Polynomial (RatFunc K)) = 0 := by
  ext i; simp [polyEvalT_coeff]

theorem polyEvalT_one (t : K) : polyEvalT t (1 : Polynomial (RatFunc K)) = 1 := by
  ext i; simp only [polyEvalT_coeff, Polynomial.coeff_one]; split_ifs <;> simp

theorem polyEvalT_C (t : K) (c : RatFunc K) :
    polyEvalT t (Polynomial.C c) = Polynomial.C (RatFunc.eval (RingHom.id K) t c) := by
  ext i; simp only [polyEvalT_coeff, Polynomial.coeff_C]; split_ifs <;> simp

theorem polyEvalT_add {t : K} {p q : Polynomial (RatFunc K)}
    (hp : PolyRegAt t p) (hq : PolyRegAt t q) :
    polyEvalT t (p + q) = polyEvalT t p + polyEvalT t q := by
  ext i; simp only [polyEvalT_coeff, Polynomial.coeff_add]
  exact RatFunc.eval_add (f := RingHom.id K) (a := t) (by simpa using hp i) (by simpa using hq i)

theorem polyEvalT_neg {t : K} {p : Polynomial (RatFunc K)} (hp : PolyRegAt t p) :
    polyEvalT t (-p) = -polyEvalT t p := by
  ext i; simp only [polyEvalT_coeff, Polynomial.coeff_neg]
  have h := RatFunc.eval_add (f := RingHom.id K) (a := t)
    (by simpa using hp i) (by simpa using polyRegAt_neg hp i)
  rw [add_neg_cancel, RatFunc.eval_zero] at h
  exact eq_neg_of_add_eq_zero_right h.symm

theorem polyEvalT_mul {t : K} {p q : Polynomial (RatFunc K)}
    (hp : PolyRegAt t p) (hq : PolyRegAt t q) :
    polyEvalT t (p * q) = polyEvalT t p * polyEvalT t q := by
  ext i; simp only [polyEvalT_coeff, Polynomial.coeff_mul]
  have hsum : ∀ s : Finset (ℕ × ℕ),
      (∑ x ∈ s, p.coeff x.1 * q.coeff x.2).denom.eval t ≠ 0 ∧
      RatFunc.eval (RingHom.id K) t (∑ x ∈ s, p.coeff x.1 * q.coeff x.2) =
      ∑ x ∈ s, RatFunc.eval (RingHom.id K) t (p.coeff x.1) *
        RatFunc.eval (RingHom.id K) t (q.coeff x.2) := by
    intro s; classical
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha]
      have ha_reg := eval_ratFunc_denom_mul t (hp a.1) (hq a.2)
      refine ⟨eval_ratFunc_denom_add t ha_reg ih.1, ?_⟩
      rw [RatFunc.eval_add (f := RingHom.id K) (a := t) (by simpa using ha_reg) (by simpa using ih.1),
        RatFunc.eval_mul (f := RingHom.id K) (a := t) (by simpa using hp a.1) (by simpa using hq a.2), ih.2]
  exact (hsum _).2

/-- Existential specialization relation `HasSpecAt t f g`: `f : RatFunc (RatFunc K)` is regular
at `T = t` with specialization `g : RatFunc K`. Closed under all field & polynomial operations! -/
def HasSpecAt (t : K) (f : RatFunc (RatFunc K)) (g : RatFunc K) : Prop :=
  ∃ P Q : Polynomial (RatFunc K),
    PolyRegAt t P ∧ PolyRegAt t Q ∧ polyEvalT t Q ≠ 0 ∧
    f = rfPoly P / rfPoly Q ∧ g = rfPoly (polyEvalT t P) / rfPoly (polyEvalT t Q)

theorem hasSpecAt_unique {t : K} {f : RatFunc (RatFunc K)} {g₁ g₂ : RatFunc K}
    (h₁ : HasSpecAt t f g₁) (h₂ : HasSpecAt t f g₂) : g₁ = g₂ := by
  obtain ⟨P₁, Q₁, hP₁, hQ₁, hQ₁ne, hf₁, hg₁⟩ := h₁
  obtain ⟨P₂, Q₂, hP₂, hQ₂, hQ₂ne, hf₂, hg₂⟩ := h₂
  have hQ₁0 : Q₁ ≠ 0 := fun h ↦ hQ₁ne (by simp [h, polyEvalT_zero])
  have hQ₂0 : Q₂ ≠ 0 := fun h ↦ hQ₂ne (by simp [h, polyEvalT_zero])
  have hcross : P₁ * Q₂ = P₂ * Q₁ := by
    have h := hf₁.symm.trans hf₂
    rw [div_eq_div_iff (rfPoly_ne_zero hQ₁0) (rfPoly_ne_zero hQ₂0)] at h
    exact IsFractionRing.injective (Polynomial (RatFunc K)) (RatFunc (RatFunc K))
      (by simpa only [rfPoly, map_mul] using h)
  have hev := congrArg (polyEvalT t) hcross
  rw [polyEvalT_mul hP₁ hQ₂, polyEvalT_mul hP₂ hQ₁] at hev
  rw [hg₁, hg₂, div_eq_div_iff (rfPoly_ne_zero hQ₁ne) (rfPoly_ne_zero hQ₂ne)]
  simpa only [rfPoly, map_mul] using congrArg rfPoly hev

theorem hasSpecAt_zero (t : K) : HasSpecAt t 0 0 :=
  ⟨0, 1, polyRegAt_zero t, polyRegAt_one t, by rw [polyEvalT_one]; exact one_ne_zero,
    by simp, by simp [polyEvalT_zero, polyEvalT_one]⟩

theorem hasSpecAt_one (t : K) : HasSpecAt t 1 1 :=
  ⟨1, 1, polyRegAt_one t, polyRegAt_one t, by rw [polyEvalT_one]; exact one_ne_zero,
    by simp, by simp [polyEvalT_one]⟩

theorem hasSpecAt_neg {t : K} {f : RatFunc (RatFunc K)} {g : RatFunc K}
    (hf : HasSpecAt t f g) : HasSpecAt t (-f) (-g) := by
  obtain ⟨P, Q, hP, hQ, hQne, rfl, rfl⟩ := hf
  refine ⟨-P, Q, polyRegAt_neg hP, hQ, hQne, ?_, ?_⟩
  · simp only [rfPoly, map_neg, neg_div]
  · rw [polyEvalT_neg hP]; simp only [rfPoly, map_neg, neg_div]

theorem hasSpecAt_add {t : K} {f₁ f₂ : RatFunc (RatFunc K)} {g₁ g₂ : RatFunc K}
    (h₁ : HasSpecAt t f₁ g₁) (h₂ : HasSpecAt t f₂ g₂) : HasSpecAt t (f₁ + f₂) (g₁ + g₂) := by
  obtain ⟨P₁, Q₁, hP₁, hQ₁, hQ₁ne, rfl, rfl⟩ := h₁
  obtain ⟨P₂, Q₂, hP₂, hQ₂, hQ₂ne, rfl, rfl⟩ := h₂
  have hQ₁0 : Q₁ ≠ 0 := fun h ↦ hQ₁ne (by simp [h, polyEvalT_zero])
  have hQ₂0 : Q₂ ≠ 0 := fun h ↦ hQ₂ne (by simp [h, polyEvalT_zero])
  refine ⟨P₁ * Q₂ + P₂ * Q₁, Q₁ * Q₂,
    polyRegAt_add (polyRegAt_mul hP₁ hQ₂) (polyRegAt_mul hP₂ hQ₁), polyRegAt_mul hQ₁ hQ₂,
    by rw [polyEvalT_mul hQ₁ hQ₂]; exact mul_ne_zero hQ₁ne hQ₂ne, ?_, ?_⟩
  · rw [div_add_div _ _ (rfPoly_ne_zero hQ₁0) (rfPoly_ne_zero hQ₂0)]
    simp only [rfPoly, map_add, map_mul]; ring
  · rw [polyEvalT_add (polyRegAt_mul hP₁ hQ₂) (polyRegAt_mul hP₂ hQ₁),
      polyEvalT_mul hP₁ hQ₂, polyEvalT_mul hP₂ hQ₁, polyEvalT_mul hQ₁ hQ₂]
    rw [div_add_div _ _ (rfPoly_ne_zero hQ₁ne) (rfPoly_ne_zero hQ₂ne)]
    simp only [rfPoly, map_add, map_mul]; ring

theorem hasSpecAt_sub {t : K} {f₁ f₂ : RatFunc (RatFunc K)} {g₁ g₂ : RatFunc K}
    (h₁ : HasSpecAt t f₁ g₁) (h₂ : HasSpecAt t f₂ g₂) : HasSpecAt t (f₁ - f₂) (g₁ - g₂) := by
  rw [sub_eq_add_neg, sub_eq_add_neg]; exact hasSpecAt_add h₁ (hasSpecAt_neg h₂)

theorem hasSpecAt_mul {t : K} {f₁ f₂ : RatFunc (RatFunc K)} {g₁ g₂ : RatFunc K}
    (h₁ : HasSpecAt t f₁ g₁) (h₂ : HasSpecAt t f₂ g₂) : HasSpecAt t (f₁ * f₂) (g₁ * g₂) := by
  obtain ⟨P₁, Q₁, hP₁, hQ₁, hQ₁ne, rfl, rfl⟩ := h₁
  obtain ⟨P₂, Q₂, hP₂, hQ₂, hQ₂ne, rfl, rfl⟩ := h₂
  refine ⟨P₁ * P₂, Q₁ * Q₂, polyRegAt_mul hP₁ hP₂, polyRegAt_mul hQ₁ hQ₂,
    by rw [polyEvalT_mul hQ₁ hQ₂]; exact mul_ne_zero hQ₁ne hQ₂ne, ?_, ?_⟩
  · rw [div_mul_div_comm]; simp only [rfPoly, map_mul]
  · rw [polyEvalT_mul hP₁ hP₂, polyEvalT_mul hQ₁ hQ₂, div_mul_div_comm]; simp only [rfPoly, map_mul]

theorem hasSpecAt_inv {t : K} {f : RatFunc (RatFunc K)} {g : RatFunc K}
    (hf : HasSpecAt t f g) (hg : g ≠ 0) : HasSpecAt t f⁻¹ g⁻¹ := by
  obtain ⟨P, Q, hP, hQ, hQne, rfl, hg_eq⟩ := hf
  have hPne : polyEvalT t P ≠ 0 := fun h ↦ hg (by simp [hg_eq, h])
  exact ⟨Q, P, hQ, hP, hPne, by rw [inv_div], by rw [hg_eq, inv_div]⟩

theorem hasSpecAt_div {t : K} {f₁ f₂ : RatFunc (RatFunc K)} {g₁ g₂ : RatFunc K}
    (h₁ : HasSpecAt t f₁ g₁) (h₂ : HasSpecAt t f₂ g₂) (hg₂ : g₂ ≠ 0) :
    HasSpecAt t (f₁ / f₂) (g₁ / g₂) := by
  rw [div_eq_mul_inv, div_eq_mul_inv]; exact hasSpecAt_mul h₁ (hasSpecAt_inv h₂ hg₂)

theorem hasSpecAt_poly_eval₂ {t : K} (P : Polynomial K)
    {r : RatFunc (RatFunc K)} {r' : RatFunc K} (hr : HasSpecAt t r r') :
    HasSpecAt t (P.eval₂ (RatFunc.C.comp (RatFunc.C.comp (RingHom.id K))) r)
      (P.eval₂ (RatFunc.C.comp (RingHom.id K)) r') := by
  induction P using Polynomial.induction_on' with
  | add p₁ p₂ ih₁ ih₂ =>
    simp only [Polynomial.eval₂_add]; exact hasSpecAt_add ih₁ ih₂
  | monomial n c =>
    simp only [Polynomial.eval₂_monomial, RingHom.comp_apply, RingHom.id_apply]
    have hC : HasSpecAt t (RatFunc.C (RatFunc.C c)) (RatFunc.C c) :=
      ⟨Polynomial.C (RatFunc.C c), 1, polyRegAt_C t (by simp), polyRegAt_one t,
        by rw [polyEvalT_one]; exact one_ne_zero,
        by simp,
        by rw [polyEvalT_C, polyEvalT_one, RatFunc.eval_C, RingHom.id_apply]; simp⟩
    have hpow : HasSpecAt t (r ^ n) (r' ^ n) := by
      induction n with
      | zero => simpa using hasSpecAt_one t
      | succ n ihn => rw [pow_succ, pow_succ]; exact hasSpecAt_mul ihn hr
    exact hasSpecAt_mul hC hpow

/-- Canonical specialization `specAt t f` using `f.num` and `f.denom`. -/
noncomputable def specAt (t : K) (f : RatFunc (RatFunc K)) : RatFunc K :=
  rfPoly (polyEvalT t f.num) / rfPoly (polyEvalT t f.denom)

/-- Every `f : RatFunc (RatFunc K)` has a finite list of nonzero bad polynomials in `K[T]` whose
avoidance guarantees `HasSpecAt t f (specAt t f)` AND `(f ≠ 0 → specAt t f ≠ 0)`. -/
theorem exists_badPolys_of_ratFunc (f : RatFunc (RatFunc K)) :
    ∃ ps : List (Polynomial K), (∀ p ∈ ps, p ≠ 0) ∧
      ∀ t : K, (∀ p ∈ ps, p.eval t ≠ 0) →
        HasSpecAt t f (specAt t f) ∧ (f ≠ 0 → specAt t f ≠ 0) := by
  classical
  have hden0 : f.denom ≠ 0 := RatFunc.denom_ne_zero f
  obtain ⟨id₀, hid₀⟩ : ∃ i, f.denom.coeff i ≠ 0 := by
    by_contra h; push Not at h; exact hden0 (Polynomial.ext fun i ↦ by simp [h i])
  have hdn_ne : (f.denom.coeff id₀).num ≠ 0 := fun h ↦
    hid₀ (by rw [← RatFunc.num_div_denom (f.denom.coeff id₀), h, map_zero, zero_div])
  let numDens : List (Polynomial K) := f.num.support.toList.map fun i ↦ (f.num.coeff i).denom
  let denDens : List (Polynomial K) := f.denom.support.toList.map fun i ↦ (f.denom.coeff i).denom
  by_cases hf0 : f = 0
  · refine ⟨(f.denom.coeff id₀).num :: (numDens ++ denDens), ?_, ?_⟩
    · intro p hp
      simp only [List.mem_cons, List.mem_append, numDens, denDens, List.mem_map] at hp
      rcases hp with rfl | ⟨i, _, rfl⟩ | ⟨i, _, rfl⟩
      · exact hdn_ne
      · exact RatFunc.denom_ne_zero _
      · exact RatFunc.denom_ne_zero _
    · intro t ht
      have hnum_reg : PolyRegAt t f.num := fun i ↦ by
        by_cases hi : i ∈ f.num.support
        · exact ht _ (List.mem_cons_of_mem _ (List.mem_append_left _
            (List.mem_map.mpr ⟨i, Finset.mem_toList.mpr hi, rfl⟩)))
        · have h0 : f.num.coeff i = 0 := by simpa [Polynomial.mem_support_iff] using hi
          simp [h0]
      have hden_reg : PolyRegAt t f.denom := fun i ↦ by
        by_cases hi : i ∈ f.denom.support
        · exact ht _ (List.mem_cons_of_mem _ (List.mem_append_right _
            (List.mem_map.mpr ⟨i, Finset.mem_toList.mpr hi, rfl⟩)))
        · have h0 : f.denom.coeff i = 0 := by simpa [Polynomial.mem_support_iff] using hi
          simp [h0]
      have hden_ev : polyEvalT t f.denom ≠ 0 := by
        intro h0
        have hc0 := congrArg (fun p : Polynomial K ↦ p.coeff id₀) h0
        simp only [polyEvalT_coeff, Polynomial.coeff_zero, RatFunc.eval, Polynomial.eval₂_id] at hc0
        have hnum_ev : (f.denom.coeff id₀).num.eval t ≠ 0 := ht _ (List.mem_cons_self ..)
        exact div_ne_zero hnum_ev (hden_reg id₀) hc0
      exact ⟨⟨f.num, f.denom, hnum_reg, hden_reg, hden_ev, (RatFunc.num_div_denom f).symm, rfl⟩,
        fun h ↦ absurd hf0 h⟩
  · have hfn0 : f.num ≠ 0 := fun h ↦
      hf0 (by rw [← RatFunc.num_div_denom f, h, map_zero, zero_div])
    obtain ⟨in₀, hin₀⟩ : ∃ i, f.num.coeff i ≠ 0 := by
      by_contra h; push Not at h; exact hfn0 (Polynomial.ext fun i ↦ by simp [h i])
    have hnn_ne : (f.num.coeff in₀).num ≠ 0 := fun h ↦
      hin₀ (by rw [← RatFunc.num_div_denom (f.num.coeff in₀), h, map_zero, zero_div])
    refine ⟨(f.num.coeff in₀).num :: (f.denom.coeff id₀).num :: (numDens ++ denDens), ?_, ?_⟩
    · intro p hp
      simp only [List.mem_cons, List.mem_append, numDens, denDens, List.mem_map] at hp
      rcases hp with rfl | rfl | ⟨i, _, rfl⟩ | ⟨i, _, rfl⟩
      · exact hnn_ne
      · exact hdn_ne
      · exact RatFunc.denom_ne_zero _
      · exact RatFunc.denom_ne_zero _
    · intro t ht
      have hnum_reg : PolyRegAt t f.num := fun i ↦ by
        by_cases hi : i ∈ f.num.support
        · exact ht _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_left _
            (List.mem_map.mpr ⟨i, Finset.mem_toList.mpr hi, rfl⟩))))
        · have h0 : f.num.coeff i = 0 := by simpa [Polynomial.mem_support_iff] using hi
          simp [h0]
      have hden_reg : PolyRegAt t f.denom := fun i ↦ by
        by_cases hi : i ∈ f.denom.support
        · exact ht _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_right _
            (List.mem_map.mpr ⟨i, Finset.mem_toList.mpr hi, rfl⟩))))
        · have h0 : f.denom.coeff i = 0 := by simpa [Polynomial.mem_support_iff] using hi
          simp [h0]
      have hden_ev : polyEvalT t f.denom ≠ 0 := by
        intro h0
        have hc0 := congrArg (fun p : Polynomial K ↦ p.coeff id₀) h0
        simp only [polyEvalT_coeff, Polynomial.coeff_zero, RatFunc.eval, Polynomial.eval₂_id] at hc0
        have hnum_ev : (f.denom.coeff id₀).num.eval t ≠ 0 :=
          ht _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
        exact div_ne_zero hnum_ev (hden_reg id₀) hc0
      have hnum_ev : polyEvalT t f.num ≠ 0 := by
        intro h0
        have hc0 := congrArg (fun p : Polynomial K ↦ p.coeff in₀) h0
        simp only [polyEvalT_coeff, Polynomial.coeff_zero, RatFunc.eval, Polynomial.eval₂_id] at hc0
        have hnum_ev : (f.num.coeff in₀).num.eval t ≠ 0 := ht _ (List.mem_cons_self ..)
        exact div_ne_zero hnum_ev (hnum_reg in₀) hc0
      exact ⟨⟨f.num, f.denom, hnum_reg, hden_reg, hden_ev, (RatFunc.num_div_denom f).symm, rfl⟩,
        fun _ ↦ div_ne_zero (rfPoly_ne_zero hnum_ev) (rfPoly_ne_zero hden_ev)⟩

/-- Given ANY finite list `fs : List (RatFunc (RatFunc K))`, there exists `t : K` such that every
`f ∈ fs` satisfies `HasSpecAt t f (specAt t f)` AND `(f ≠ 0 → specAt t f ≠ 0)`. -/
theorem exists_specAt_good [CharZero K] (fs : List (RatFunc (RatFunc K))) :
    ∃ t : K, ∀ f ∈ fs, HasSpecAt t f (specAt t f) ∧ (f ≠ 0 → specAt t f ≠ 0) := by
  classical
  have hbuild : ∀ gs : List (RatFunc (RatFunc K)),
      ∃ ps : List (Polynomial K), (∀ p ∈ ps, p ≠ 0) ∧
        ∀ t : K, (∀ p ∈ ps, p.eval t ≠ 0) →
          ∀ f ∈ gs, HasSpecAt t f (specAt t f) ∧ (f ≠ 0 → specAt t f ≠ 0) := by
    intro gs
    induction gs with
    | nil => exact ⟨[], by simp, by simp⟩
    | cons f gs ih =>
      obtain ⟨ps₁, hne₁, h₁⟩ := exists_badPolys_of_ratFunc f
      obtain ⟨ps₂, hne₂, h₂⟩ := ih
      refine ⟨ps₁ ++ ps₂, ?_, ?_⟩
      · intro p hp
        rcases List.mem_append.mp hp with h | h
        · exact hne₁ p h
        · exact hne₂ p h
      · intro t ht g hg
        rcases List.mem_cons.mp hg with rfl | hg'
        · exact h₁ t (fun p hp ↦ ht p (List.mem_append_left _ hp))
        · exact h₂ t (fun p hp ↦ ht p (List.mem_append_right _ hp)) g hg'
  obtain ⟨ps, hne, hgood⟩ := hbuild fs
  obtain ⟨t, _, ht⟩ := exists_ne_zero_eval_ne_zero ps hne
  exact ⟨t, hgood t ht⟩

/-- Matrix-level `HasSpecAt` relation. -/
def MatHasSpec (t : K) (M : Matrix (Fin 2) (Fin 2) (RatFunc (RatFunc K)))
    (M' : Matrix (Fin 2) (Fin 2) (RatFunc K)) : Prop :=
  ∀ i j, HasSpecAt t (M i j) (M' i j)

/-- Helper: if `HasSpecAt t f g`, `f ≠ 0`, and `t` is good for `f`, then `g ≠ 0`! -/
private theorem hasSpecAt_ne_zero {t : K} {f : RatFunc (RatFunc K)} {g : RatFunc K}
    (h : HasSpecAt t f g) (hf : f ≠ 0)
    (hgood : HasSpecAt t f (specAt t f) ∧ (f ≠ 0 → specAt t f ≠ 0)) : g ≠ 0 := by
  rw [hasSpecAt_unique h hgood.1]
  exact hgood.2 hf

/-- Only the 10 nonzero witness expressions needed for `OnB1` on a block `M`. -/
noncomputable def onB1NZ (F₀ F₁ F₂ F₃ : RatFunc K)
    (M : Matrix (Fin 2) (Fin 2) (RatFunc (RatFunc K))) : List (RatFunc (RatFunc K)) :=
  let ι₂ := RatFunc.C.comp (RatFunc.C.comp (RingHom.id K))
  let r := crossRatio M
  [M 0 0, M 0 1, M 1 0, M 1 1, M.det, r,
   F₀.denom.eval₂ ι₂ r, F₁.denom.eval₂ ι₂ r, F₂.denom.eval₂ ι₂ r, F₃.denom.eval₂ ι₂ r]

/-- Only the 25 nonzero domain expressions needed for one `solveB1` step on `q`. -/
noncomputable def stepNZ (F₀ F₁ F₂ F₃ : RatFunc K)
    (q : Triple (Matrix (Fin 2) (Fin 2) (RatFunc (RatFunc K)))) :
    List (RatFunc (RatFunc K)) :=
  let ι₂ := RatFunc.C.comp (RatFunc.C.comp (RingHom.id K))
  let M := revProd q
  let u₀ := baseU M; let v₀ := baseV M; let w₀ := baseW M
  let ru := crossRatio u₀; let rv := crossRatio v₀; let rw := crossRatio w₀
  let a11 := evalB1 ι₂ F₀ u₀ * u₀ 1 1; let a12 := evalB1 ι₂ F₁ u₀ * u₀ 1 0
  let b1  := -(evalB1 ι₂ F₂ u₀ * u₀ 1 0 + evalB1 ι₂ F₃ u₀ * u₀ 0 0) * u₀ 1 1
  let a21 := evalB1 ι₂ F₃ v₀; let a23 := evalB1 ι₂ F₁ v₀ * v₀ 1 0
  let b2  := -(evalB1 ι₂ F₀ v₀ + evalB1 ι₂ F₂ v₀ * v₀ 1 0)
  let a32 := evalB1 ι₂ F₃ w₀ * w₀ 1 1; let a33 := evalB1 ι₂ F₂ w₀ * w₀ 1 0 * w₀ 1 1
  let b3  := -(evalB1 ι₂ F₀ w₀ * w₀ 1 1 + evalB1 ι₂ F₁ w₀ * w₀ 1 0)
  let t23 := b2 * a33 - a23 * b3
  let det := -(a11 * a23 * a32 + a12 * a21 * a33)
  let x1n := -b1 * a23 * a32 - a12 * t23
  let x2n := a11 * t23 - b1 * a21 * a33
  let x3n := -a11 * b2 * a32 - a12 * a21 * b3 + b1 * a21 * a32
  [M 0 0, M 2 2, baseE M, baseK M, M.det, baseΔ M,
   F₀.denom.eval₂ ι₂ ru, F₁.denom.eval₂ ι₂ ru, F₂.denom.eval₂ ι₂ ru, F₃.denom.eval₂ ι₂ ru,
   F₀.denom.eval₂ ι₂ rv, F₁.denom.eval₂ ι₂ rv, F₂.denom.eval₂ ι₂ rv, F₃.denom.eval₂ ι₂ rv,
   F₀.denom.eval₂ ι₂ rw, F₁.denom.eval₂ ι₂ rw, F₂.denom.eval₂ ι₂ rw, F₃.denom.eval₂ ι₂ rw,
   det, x1n, x2n, x3n, ru, rv, rw]

private theorem hasSpecAt_onB1 {t : K} {F₀ F₁ F₂ F₃ : RatFunc K}
    {M : Matrix (Fin 2) (Fin 2) (RatFunc (RatFunc K))}
    {M' : Matrix (Fin 2) (Fin 2) (RatFunc K)}
    (hM : MatHasSpec t M M')
    (hon : OnB1 (RatFunc.C.comp (RatFunc.C.comp (RingHom.id K))) F₀ F₁ F₂ F₃ M)
    (hcr : crossRatio M ≠ 0)
    (hgood : ∀ f ∈ onB1NZ F₀ F₁ F₂ F₃ M, HasSpecAt t f (specAt t f) ∧ (f ≠ 0 → specAt t f ≠ 0)) :
    OnB1 (RatFunc.C.comp (RingHom.id K)) F₀ F₁ F₂ F₃ M' ∧ crossRatio M' ≠ 0 := by
  obtain ⟨hdet, ha, hd, h0d, h1d, h2d, h3d, heq⟩ := hon
  have hdet_sp : HasSpecAt t M.det M'.det := by
    rw [Matrix.det_fin_two, Matrix.det_fin_two]
    exact hasSpecAt_sub (hasSpecAt_mul (hM 0 0) (hM 1 1)) (hasSpecAt_mul (hM 0 1) (hM 1 0))
  have ha' : M' 0 0 ≠ 0 := hasSpecAt_ne_zero (hM 0 0) ha (hgood _ (by simp [onB1NZ]))
  have hd' : M' 1 1 ≠ 0 := hasSpecAt_ne_zero (hM 1 1) hd (hgood _ (by simp [onB1NZ]))
  have hdet' : M'.det ≠ 0 := hasSpecAt_ne_zero hdet_sp hdet (hgood _ (by simp [onB1NZ]))
  have hcr_sp : HasSpecAt t (crossRatio M) (crossRatio M') :=
    hasSpecAt_div (hasSpecAt_mul (hM 0 1) (hM 1 0)) (hasSpecAt_mul (hM 0 0) (hM 1 1))
      (mul_ne_zero ha' hd')
  have hcr' : crossRatio M' ≠ 0 := hasSpecAt_ne_zero hcr_sp hcr (hgood _ (by simp [onB1NZ]))
  have hF0d := hasSpecAt_poly_eval₂ F₀.denom hcr_sp
  have hF1d := hasSpecAt_poly_eval₂ F₁.denom hcr_sp
  have hF2d := hasSpecAt_poly_eval₂ F₂.denom hcr_sp
  have hF3d := hasSpecAt_poly_eval₂ F₃.denom hcr_sp
  have h0d' := hasSpecAt_ne_zero hF0d h0d (hgood _ (by simp [onB1NZ]))
  have h1d' := hasSpecAt_ne_zero hF1d h1d (hgood _ (by simp [onB1NZ]))
  have h2d' := hasSpecAt_ne_zero hF2d h2d (hgood _ (by simp [onB1NZ]))
  have h3d' := hasSpecAt_ne_zero hF3d h3d (hgood _ (by simp [onB1NZ]))
  have hf0 := hasSpecAt_div (hasSpecAt_poly_eval₂ F₀.num hcr_sp) hF0d h0d'
  have hf1 := hasSpecAt_div (hasSpecAt_poly_eval₂ F₁.num hcr_sp) hF1d h1d'
  have hf2 := hasSpecAt_div (hasSpecAt_poly_eval₂ F₂.num hcr_sp) hF2d h2d'
  have hf3 := hasSpecAt_div (hasSpecAt_poly_eval₂ F₃.num hcr_sp) hF3d h3d'
  have hsum := hasSpecAt_add (hasSpecAt_add (hasSpecAt_add (hasSpecAt_mul hf0 (hM 1 1))
    (hasSpecAt_mul hf1 (hM 1 0))) (hasSpecAt_mul (hasSpecAt_mul hf2 (hM 1 0)) (hM 1 1)))
    (hasSpecAt_mul (hasSpecAt_mul hf3 (hM 0 0)) (hM 1 1))
  refine ⟨⟨hdet', ha', hd', h0d', h1d', h2d', h3d', ?_⟩, hcr'⟩
  simp only [evalB1, RatFunc.eval] at heq ⊢
  have h0 : HasSpecAt t 0
      (F₀.num.eval₂ (RatFunc.C.comp (RingHom.id K)) (crossRatio M') /
          F₀.denom.eval₂ (RatFunc.C.comp (RingHom.id K)) (crossRatio M') * M' 1 1 +
        F₁.num.eval₂ (RatFunc.C.comp (RingHom.id K)) (crossRatio M') /
          F₁.denom.eval₂ (RatFunc.C.comp (RingHom.id K)) (crossRatio M') * M' 1 0 +
        F₂.num.eval₂ (RatFunc.C.comp (RingHom.id K)) (crossRatio M') /
          F₂.denom.eval₂ (RatFunc.C.comp (RingHom.id K)) (crossRatio M') * M' 1 0 * M' 1 1 +
        F₃.num.eval₂ (RatFunc.C.comp (RingHom.id K)) (crossRatio M') /
          F₃.denom.eval₂ (RatFunc.C.comp (RingHom.id K)) (crossRatio M') * M' 0 0 * M' 1 1) :=
    heq ▸ hsum
  exact hasSpecAt_unique h0 (hasSpecAt_zero t)

set_option maxHeartbeats 800000 in
private theorem hasSpecAt_step {t : K} {F₀ F₁ F₂ F₃ : RatFunc K}
    {q : Triple (Matrix (Fin 2) (Fin 2) (RatFunc (RatFunc K)))}
    {q' : Triple (Matrix (Fin 2) (Fin 2) (RatFunc K))}
    (hu : MatHasSpec t q.1 q'.1) (hv : MatHasSpec t q.2.1 q'.2.1) (hw : MatHasSpec t q.2.2 q'.2.2)
    (hD : B1DomainNZL (RatFunc.C.comp (RingHom.id K)) F₀ F₁ F₂ F₃ q)
    (hgood : ∀ f ∈ stepNZ F₀ F₁ F₂ F₃ q, HasSpecAt t f (specAt t f) ∧ (f ≠ 0 → specAt t f ≠ 0)) :
    let out  := localMapB1 (RatFunc.C.comp (RatFunc.C.comp (RingHom.id K))) F₀ F₁ F₂ F₃ q
    let out' := localMapB1 (RatFunc.C.comp (RingHom.id K)) F₀ F₁ F₂ F₃ q'
    B1DomainNZ F₀ F₁ F₂ F₃ q' ∧
    MatHasSpec t out.1 out'.1 ∧ MatHasSpec t out.2.1 out'.2.1 ∧ MatHasSpec t out.2.2 out'.2.2 := by
  set M := revProd q
  set M' := revProd q'
  have hM : ∀ i j, HasSpecAt t (M i j) (M' i j) := fun i j ↦ by
    have hre : ∀ {E : Type u} [Field E] (a b c : Matrix (Fin 2) (Fin 2) E),
        let X := revProd (a, b, c)
        X 0 0 = b 0 0 * a 0 0 ∧ X 0 1 = b 0 0 * a 0 1 ∧ X 0 2 = b 0 1 ∧
        X 1 0 = c 0 0 * a 1 0 + c 0 1 * b 1 0 * a 0 0 ∧
        X 1 1 = c 0 0 * a 1 1 + c 0 1 * b 1 0 * a 0 1 ∧
        X 1 2 = c 0 1 * b 1 1 ∧
        X 2 0 = c 1 0 * a 1 0 + c 1 1 * b 1 0 * a 0 0 ∧
        X 2 1 = c 1 0 * a 1 1 + c 1 1 * b 1 0 * a 0 1 ∧
        X 2 2 = c 1 1 * b 1 1 := fun a b c ↦ by
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
        (simp only [revProd, emb12, emb13, emb23, Matrix.mul_apply, Fin.sum_univ_three,
          Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]; ring)
    have h1 := hre q.1 q.2.1 q.2.2
    have h2 := hre q'.1 q'.2.1 q'.2.2
    fin_cases i <;> fin_cases j <;> dsimp only [M, M']
    · change HasSpecAt t (revProd (q.1, q.2.1, q.2.2) 0 0) (revProd (q'.1, q'.2.1, q'.2.2) 0 0)
      rw [h1.1, h2.1]; exact hasSpecAt_mul (hv 0 0) (hu 0 0)
    · change HasSpecAt t (revProd (q.1, q.2.1, q.2.2) 0 1) (revProd (q'.1, q'.2.1, q'.2.2) 0 1)
      rw [h1.2.1, h2.2.1]; exact hasSpecAt_mul (hv 0 0) (hu 0 1)
    · change HasSpecAt t (revProd (q.1, q.2.1, q.2.2) 0 2) (revProd (q'.1, q'.2.1, q'.2.2) 0 2)
      rw [h1.2.2.1, h2.2.2.1]; exact hv 0 1
    · change HasSpecAt t (revProd (q.1, q.2.1, q.2.2) 1 0) (revProd (q'.1, q'.2.1, q'.2.2) 1 0)
      rw [h1.2.2.2.1, h2.2.2.2.1]
      exact hasSpecAt_add (hasSpecAt_mul (hw 0 0) (hu 1 0))
        (hasSpecAt_mul (hasSpecAt_mul (hw 0 1) (hv 1 0)) (hu 0 0))
    · change HasSpecAt t (revProd (q.1, q.2.1, q.2.2) 1 1) (revProd (q'.1, q'.2.1, q'.2.2) 1 1)
      rw [h1.2.2.2.2.1, h2.2.2.2.2.1]
      exact hasSpecAt_add (hasSpecAt_mul (hw 0 0) (hu 1 1))
        (hasSpecAt_mul (hasSpecAt_mul (hw 0 1) (hv 1 0)) (hu 0 1))
    · change HasSpecAt t (revProd (q.1, q.2.1, q.2.2) 1 2) (revProd (q'.1, q'.2.1, q'.2.2) 1 2)
      rw [h1.2.2.2.2.2.1, h2.2.2.2.2.2.1]; exact hasSpecAt_mul (hw 0 1) (hv 1 1)
    · change HasSpecAt t (revProd (q.1, q.2.1, q.2.2) 2 0) (revProd (q'.1, q'.2.1, q'.2.2) 2 0)
      rw [h1.2.2.2.2.2.2.1, h2.2.2.2.2.2.2.1]
      exact hasSpecAt_add (hasSpecAt_mul (hw 1 0) (hu 1 0))
        (hasSpecAt_mul (hasSpecAt_mul (hw 1 1) (hv 1 0)) (hu 0 0))
    · change HasSpecAt t (revProd (q.1, q.2.1, q.2.2) 2 1) (revProd (q'.1, q'.2.1, q'.2.2) 2 1)
      rw [h1.2.2.2.2.2.2.2.1, h2.2.2.2.2.2.2.2.1]
      exact hasSpecAt_add (hasSpecAt_mul (hw 1 0) (hu 1 1))
        (hasSpecAt_mul (hasSpecAt_mul (hw 1 1) (hv 1 0)) (hu 0 1))
    · change HasSpecAt t (revProd (q.1, q.2.1, q.2.2) 2 2) (revProd (q'.1, q'.2.1, q'.2.2) 2 2)
      rw [h1.2.2.2.2.2.2.2.2, h2.2.2.2.2.2.2.2.2]; exact hasSpecAt_mul (hw 1 1) (hv 1 1)
  have hMdet_sp : HasSpecAt t M.det M'.det := by
    have hdet_rev : ∀ {E : Type u} [Field E] (a b c : Matrix (Fin 2) (Fin 2) E),
        (revProd (a, b, c)).det = c.det * b.det * a.det := fun a b c ↦ by
      simp only [revProd, Matrix.det_mul]
      have h1 : (emb12 a).det = a.det := by simp [emb12, Matrix.det_fin_three, Matrix.det_fin_two]
      have h2 : (emb13 b).det = b.det := by simp [emb13, Matrix.det_fin_three, Matrix.det_fin_two]
      have h3 : (emb23 c).det = c.det := by simp [emb23, Matrix.det_fin_three, Matrix.det_fin_two]
      rw [h1, h2, h3]
    have hdet2 : ∀ {A : Matrix (Fin 2) (Fin 2) (RatFunc (RatFunc K))}
        {B : Matrix (Fin 2) (Fin 2) (RatFunc K)}, MatHasSpec t A B → HasSpecAt t A.det B.det := by
      intro A B h
      rw [Matrix.det_fin_two, Matrix.det_fin_two]
      exact hasSpecAt_sub (hasSpecAt_mul (h 0 0) (h 1 1)) (hasSpecAt_mul (h 0 1) (h 1 0))
    rw [show M.det = q.2.2.det * q.2.1.det * q.1.det from hdet_rev _ _ _,
        show M'.det = q'.2.2.det * q'.2.1.det * q'.1.det from hdet_rev _ _ _]
    exact hasSpecAt_mul (hasSpecAt_mul (hdet2 hw) (hdet2 hv)) (hdet2 hu)
  obtain ⟨⟨h00, h22, hE, hK, hMdet, hΔ,
    hu0, hu1, hu2, hu3, hv0, hv1, hv2, hv3, hw0, hw1, hw2, hw3,
    hcram, hx1n, hx2n, hx3n⟩, hru_nz, hrv_nz, hrw_nz⟩ := hD
  have hN_sp : HasSpecAt t (baseN M) (baseN M') :=
    hasSpecAt_sub (hasSpecAt_mul (hM 0 1) (hM 2 2)) (hasSpecAt_mul (hM 0 2) (hM 2 1))
  have hΔ_sp : HasSpecAt t (baseΔ M) (baseΔ M') :=
    hasSpecAt_sub (hasSpecAt_mul (hM 1 1) (hM 2 2)) (hasSpecAt_mul (hM 1 2) (hM 2 1))
  have hE_sp : HasSpecAt t (baseE M) (baseE M') :=
    hasSpecAt_sub (hasSpecAt_mul (hM 0 0) hΔ_sp) (hasSpecAt_mul (hM 1 0) hN_sp)
  have hK_sp : HasSpecAt t (baseK M) (baseK M') :=
    hasSpecAt_sub (hasSpecAt_mul (hM 0 0) (hM 1 1)) (hasSpecAt_mul (hM 0 1) (hM 1 0))
  have hT_sp : HasSpecAt t (baseT M) (baseT M') :=
    hasSpecAt_sub (hasSpecAt_mul (hM 0 0) (hM 1 2)) (hasSpecAt_mul (hM 0 2) (hM 1 0))
  have hP_sp : HasSpecAt t (baseP M) (baseP M') :=
    hasSpecAt_sub (hasSpecAt_mul (hM 0 1) (hM 1 2)) (hasSpecAt_mul (hM 0 2) (hM 1 1))
  have h00' := hasSpecAt_ne_zero (hM 0 0) h00 (hgood _ (by simp [stepNZ, M]))
  have h22' := hasSpecAt_ne_zero (hM 2 2) h22 (hgood _ (by simp [stepNZ, M]))
  have hE'  := hasSpecAt_ne_zero hE_sp hE (hgood _ (by simp [stepNZ, M]))
  have hK'  := hasSpecAt_ne_zero hK_sp hK (hgood _ (by simp [stepNZ, M]))
  have hMdet' := hasSpecAt_ne_zero hMdet_sp hMdet (hgood _ (by simp [stepNZ, M]))
  have hΔ'  := hasSpecAt_ne_zero hΔ_sp hΔ (hgood _ (by simp [stepNZ, M]))
  have hu0_sp : MatHasSpec t (baseU M) (baseU M') := fun i j ↦ by
    fin_cases i <;> fin_cases j <;> simp [baseU]
    · exact hM 0 0
    · exact hasSpecAt_div (hasSpecAt_mul hK_sp hN_sp) hE_sp hE'
    · exact hM 1 0
    · exact hasSpecAt_div (hasSpecAt_mul hK_sp hΔ_sp) hE_sp hE'
  have hv0_sp : MatHasSpec t (baseV M) (baseV M') := fun i j ↦ by
    fin_cases i <;> fin_cases j <;> simp [baseV]
    · exact hasSpecAt_one t
    · exact hasSpecAt_div (hasSpecAt_neg hP_sp) hE_sp hE'
    · exact hM 2 0
    · exact hasSpecAt_one t
  have hw0_sp : MatHasSpec t (baseW M) (baseW M') := fun i j ↦ by
    fin_cases i <;> fin_cases j <;> simp [baseW]
    · exact hasSpecAt_one t
    · exact hasSpecAt_div hT_sp hK_sp hK'
    · exact hM 2 1
    · exact hM 2 2
  have hu0_11' : baseU M' 1 1 ≠ 0 := by
    simp only [baseU, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one]
    exact div_ne_zero (mul_ne_zero hK' hΔ') hE'
  have hru_sp : HasSpecAt t (crossRatio (baseU M)) (crossRatio (baseU M')) :=
    hasSpecAt_div (hasSpecAt_mul (hu0_sp 0 1) (hu0_sp 1 0))
      (hasSpecAt_mul (hu0_sp 0 0) (hu0_sp 1 1)) (mul_ne_zero h00' hu0_11')
  have hrv_sp : HasSpecAt t (crossRatio (baseV M)) (crossRatio (baseV M')) := by
    simpa only [crossRatio, baseV, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one, one_mul, div_one] using hasSpecAt_mul (hv0_sp 0 1) (hv0_sp 1 0)
  have hrw_sp : HasSpecAt t (crossRatio (baseW M)) (crossRatio (baseW M')) := by
    simpa only [crossRatio, baseW, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one, one_mul] using
      hasSpecAt_div (hasSpecAt_mul (hw0_sp 0 1) (hw0_sp 1 0)) (hw0_sp 1 1) h22'
  have hru' := hasSpecAt_ne_zero hru_sp hru_nz (hgood _ (by simp [stepNZ, M]))
  have hrv' := hasSpecAt_ne_zero hrv_sp hrv_nz (hgood _ (by simp [stepNZ, M]))
  have hrw' := hasSpecAt_ne_zero hrw_sp hrw_nz (hgood _ (by simp [stepNZ, M]))
  have hu0d := hasSpecAt_poly_eval₂ F₀.denom hru_sp; have hu0' := hasSpecAt_ne_zero hu0d hu0 (hgood _ (by simp [stepNZ, M]))
  have hu1d := hasSpecAt_poly_eval₂ F₁.denom hru_sp; have hu1' := hasSpecAt_ne_zero hu1d hu1 (hgood _ (by simp [stepNZ, M]))
  have hu2d := hasSpecAt_poly_eval₂ F₂.denom hru_sp; have hu2' := hasSpecAt_ne_zero hu2d hu2 (hgood _ (by simp [stepNZ, M]))
  have hu3d := hasSpecAt_poly_eval₂ F₃.denom hru_sp; have hu3' := hasSpecAt_ne_zero hu3d hu3 (hgood _ (by simp [stepNZ, M]))
  have hv0d := hasSpecAt_poly_eval₂ F₀.denom hrv_sp; have hv0' := hasSpecAt_ne_zero hv0d hv0 (hgood _ (by simp [stepNZ, M]))
  have hv1d := hasSpecAt_poly_eval₂ F₁.denom hrv_sp; have hv1' := hasSpecAt_ne_zero hv1d hv1 (hgood _ (by simp [stepNZ, M]))
  have hv2d := hasSpecAt_poly_eval₂ F₂.denom hrv_sp; have hv2' := hasSpecAt_ne_zero hv2d hv2 (hgood _ (by simp [stepNZ, M]))
  have hv3d := hasSpecAt_poly_eval₂ F₃.denom hrv_sp; have hv3' := hasSpecAt_ne_zero hv3d hv3 (hgood _ (by simp [stepNZ, M]))
  have hw0d := hasSpecAt_poly_eval₂ F₀.denom hrw_sp; have hw0' := hasSpecAt_ne_zero hw0d hw0 (hgood _ (by simp [stepNZ, M]))
  have hw1d := hasSpecAt_poly_eval₂ F₁.denom hrw_sp; have hw1' := hasSpecAt_ne_zero hw1d hw1 (hgood _ (by simp [stepNZ, M]))
  have hw2d := hasSpecAt_poly_eval₂ F₂.denom hrw_sp; have hw2' := hasSpecAt_ne_zero hw2d hw2 (hgood _ (by simp [stepNZ, M]))
  have hw3d := hasSpecAt_poly_eval₂ F₃.denom hrw_sp; have hw3' := hasSpecAt_ne_zero hw3d hw3 (hgood _ (by simp [stepNZ, M]))
  have efu0 := hasSpecAt_div (hasSpecAt_poly_eval₂ F₀.num hru_sp) hu0d hu0'
  have efu1 := hasSpecAt_div (hasSpecAt_poly_eval₂ F₁.num hru_sp) hu1d hu1'
  have efu2 := hasSpecAt_div (hasSpecAt_poly_eval₂ F₂.num hru_sp) hu2d hu2'
  have efu3 := hasSpecAt_div (hasSpecAt_poly_eval₂ F₃.num hru_sp) hu3d hu3'
  have efv0 := hasSpecAt_div (hasSpecAt_poly_eval₂ F₀.num hrv_sp) hv0d hv0'
  have efv1 := hasSpecAt_div (hasSpecAt_poly_eval₂ F₁.num hrv_sp) hv1d hv1'
  have efv2 := hasSpecAt_div (hasSpecAt_poly_eval₂ F₂.num hrv_sp) hv2d hv2'
  have efv3 := hasSpecAt_div (hasSpecAt_poly_eval₂ F₃.num hrv_sp) hv3d hv3'
  have efw0 := hasSpecAt_div (hasSpecAt_poly_eval₂ F₀.num hrw_sp) hw0d hw0'
  have efw1 := hasSpecAt_div (hasSpecAt_poly_eval₂ F₁.num hrw_sp) hw1d hw1'
  have efw2 := hasSpecAt_div (hasSpecAt_poly_eval₂ F₂.num hrw_sp) hw2d hw2'
  have efw3 := hasSpecAt_div (hasSpecAt_poly_eval₂ F₃.num hrw_sp) hw3d hw3'
  have ha11 := hasSpecAt_mul efu0 (hu0_sp 1 1)
  have ha12 := hasSpecAt_mul efu1 (hu0_sp 1 0)
  have hb1  := hasSpecAt_mul (hasSpecAt_neg (hasSpecAt_add (hasSpecAt_mul efu2 (hu0_sp 1 0))
    (hasSpecAt_mul efu3 (hu0_sp 0 0)))) (hu0_sp 1 1)
  have ha21 := efv3
  have ha23 := hasSpecAt_mul efv1 (hv0_sp 1 0)
  have hb2  := hasSpecAt_neg (hasSpecAt_add efv0 (hasSpecAt_mul efv2 (hv0_sp 1 0)))
  have ha32 := hasSpecAt_mul efw3 (hw0_sp 1 1)
  have ha33 := hasSpecAt_mul (hasSpecAt_mul efw2 (hw0_sp 1 0)) (hw0_sp 1 1)
  have hb3  := hasSpecAt_neg (hasSpecAt_add (hasSpecAt_mul efw0 (hw0_sp 1 1))
    (hasSpecAt_mul efw1 (hw0_sp 1 0)))
  have ht23 := hasSpecAt_sub (hasSpecAt_mul hb2 ha33) (hasSpecAt_mul ha23 hb3)
  have hdet_sp := hasSpecAt_neg (hasSpecAt_add (hasSpecAt_mul (hasSpecAt_mul ha11 ha23) ha32)
    (hasSpecAt_mul (hasSpecAt_mul ha12 ha21) ha33))
  have hx1n_sp := hasSpecAt_sub (hasSpecAt_mul (hasSpecAt_mul (hasSpecAt_neg hb1) ha23) ha32)
    (hasSpecAt_mul ha12 ht23)
  have hx2n_sp := hasSpecAt_sub (hasSpecAt_mul ha11 ht23)
    (hasSpecAt_mul (hasSpecAt_mul hb1 ha21) ha33)
  have hx3n_sp := hasSpecAt_add (hasSpecAt_sub (hasSpecAt_mul (hasSpecAt_mul (hasSpecAt_neg ha11) hb2) ha32)
    (hasSpecAt_mul (hasSpecAt_mul ha12 ha21) hb3)) (hasSpecAt_mul (hasSpecAt_mul hb1 ha21) ha32)
  have hdet' := hasSpecAt_ne_zero hdet_sp hcram (hgood _ (by simp [stepNZ, M, evalB1, RatFunc.eval]))
  have hx1n' := hasSpecAt_ne_zero hx1n_sp hx1n (hgood _ (by simp [stepNZ, M, evalB1, RatFunc.eval]))
  have hx2n' := hasSpecAt_ne_zero hx2n_sp hx2n (hgood _ (by simp [stepNZ, M, evalB1, RatFunc.eval]))
  have hx3n' := hasSpecAt_ne_zero hx3n_sp hx3n (hgood _ (by simp [stepNZ, M, evalB1, RatFunc.eval]))
  have hx1_sp := hasSpecAt_div hx1n_sp hdet_sp hdet'
  have hx2_sp := hasSpecAt_div hx2n_sp hdet_sp hdet'
  have hx3_sp := hasSpecAt_div hx3n_sp hdet_sp hdet'
  have he1_sp := hasSpecAt_inv hx1_sp (div_ne_zero hx1n' hdet')
  have he2_sp := hasSpecAt_inv hx2_sp (div_ne_zero hx2n' hdet')
  have hf_sp  := hasSpecAt_inv hx3_sp (div_ne_zero hx3n' hdet')
  have hsc_triple : ∀ {e₁ e₂ f : RatFunc (RatFunc K)} {e₁' e₂' f' : RatFunc K}
      {u v w : Matrix (Fin 2) (Fin 2) (RatFunc (RatFunc K))}
      {u' v' w' : Matrix (Fin 2) (Fin 2) (RatFunc K)},
      HasSpecAt t e₁ e₁' → HasSpecAt t e₂ e₂' → HasSpecAt t f f' →
      HasSpecAt t e₁⁻¹ e₁'⁻¹ → HasSpecAt t e₂⁻¹ e₂'⁻¹ → HasSpecAt t f⁻¹ f'⁻¹ →
      MatHasSpec t u u' → MatHasSpec t v v' → MatHasSpec t w w' →
      MatHasSpec t (scaleTriple e₁ e₂ f u v w).1 (scaleTriple e₁' e₂' f' u' v' w').1 ∧
      MatHasSpec t (scaleTriple e₁ e₂ f u v w).2.1 (scaleTriple e₁' e₂' f' u' v' w').2.1 ∧
      MatHasSpec t (scaleTriple e₁ e₂ f u v w).2.2 (scaleTriple e₁' e₂' f' u' v' w').2.2 := by
    intro e₁ e₂ f e₁' e₂' f' u v w u' v' w' he₁ he₂ hf he₁i he₂i hfi hu_s hv_s hw_s
    refine ⟨fun i j ↦ ?_, fun i j ↦ ?_, fun i j ↦ ?_⟩
    · fin_cases i <;> fin_cases j <;> simp [scaleTriple, dg, Matrix.mul_apply, Fin.sum_univ_two]
      · exact hasSpecAt_mul (hu_s 0 0) he₁
      · exact hasSpecAt_mul (hu_s 0 1) he₂
      · exact hasSpecAt_mul (hu_s 1 0) he₁
      · exact hasSpecAt_mul (hu_s 1 1) he₂
    · fin_cases i <;> fin_cases j <;> simp [scaleTriple, dg, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two]
      · exact hasSpecAt_mul he₁i (hv_s 0 0)
      · exact hasSpecAt_mul he₁i (hasSpecAt_mul (hv_s 0 1) hf)
      · exact hv_s 1 0
      · exact hasSpecAt_mul (hv_s 1 1) hf
    · fin_cases i <;> fin_cases j <;> simp [scaleTriple, dg, Matrix.vecMul, dotProduct, Fin.sum_univ_two]
      · exact hasSpecAt_mul he₂i (hw_s 0 0)
      · exact hasSpecAt_mul he₂i (hw_s 0 1)
      · exact hasSpecAt_mul hfi (hw_s 1 0)
      · exact hasSpecAt_mul hfi (hw_s 1 1)
  have hout_sp := hsc_triple he1_sp he2_sp hf_sp
    (by simpa [inv_inv] using hx1_sp) (by simpa [inv_inv] using hx2_sp)
    (by simpa [inv_inv] using hx3_sp) hu0_sp hv0_sp hw0_sp
  refine ⟨⟨⟨h00', h22', hE', hK', hMdet', hΔ',
      hu0', hu1', hu2', hu3', hv0', hv1', hv2', hv3', hw0', hw1', hw2', hw3',
      hdet', hx1n', hx2n', hx3n'⟩, hru', hrv', hrw'⟩, ?_, ?_, ?_⟩
  · simpa only [localMapB1, solveB1, evalB1, RatFunc.eval, M, M'] using hout_sp.1
  · simpa only [localMapB1, solveB1, evalB1, RatFunc.eval, M, M'] using hout_sp.2.1
  · simpa only [localMapB1, solveB1, evalB1, RatFunc.eval, M, M'] using hout_sp.2.2

/-- **Universal Specialization Theorem (`RatFunc (RatFunc K) → RatFunc K`):**
Any Class `B₁` witness over `RatFunc (RatFunc K)` specializes at a generic `t : K` to a Class `B₁`
witness directly over `RatFunc K`! -/
theorem specialize_ratFunc_ratFunc [CharZero K] {G₀ G₁ G₂ G₃ : RatFunc K}
    (st : State (Matrix (Fin 2) (Fin 2) (RatFunc (RatFunc K))))
    (hon : ∀ i, OnB1 (RatFunc.C.comp (RatFunc.C.comp (RingHom.id K))) G₀ G₁ G₂ G₃ (st i) ∧
      crossRatio (st i) ≠ 0)
    (hdom : PathsDomain (localMapB1 (RatFunc.C.comp (RatFunc.C.comp (RingHom.id K))) G₀ G₁ G₂ G₃)
      (B1DomainNZL (RatFunc.C.comp (RingHom.id K)) G₀ G₁ G₂ G₃) st)
    (slot : Fin 6) (r c : Fin 2)
    (hcross : rightPath (localMapB1 (RatFunc.C.comp (RatFunc.C.comp (RingHom.id K))) G₀ G₁ G₂ G₃) st slot r c *
        leftPath (localMapB1 (RatFunc.C.comp (RatFunc.C.comp (RingHom.id K))) G₀ G₁ G₂ G₃) st slot 0 0 ≠
      rightPath (localMapB1 (RatFunc.C.comp (RatFunc.C.comp (RingHom.id K))) G₀ G₁ G₂ G₃) st slot 0 0 *
        leftPath (localMapB1 (RatFunc.C.comp (RatFunc.C.comp (RingHom.id K))) G₀ G₁ G₂ G₃) st slot r c) :
    let ι₁ := RatFunc.C.comp (RingHom.id K)
    let R₁ := localMapB1 ι₁ G₀ G₁ G₂ G₃
    ∃ st' : State (Matrix (Fin 2) (Fin 2) (RatFunc K)),
      (∀ i, OnB1 ι₁ G₀ G₁ G₂ G₃ (st' i) ∧ crossRatio (st' i) ≠ 0) ∧
      PathsDomain R₁ (B1DomainNZ G₀ G₁ G₂ G₃) st' ∧
      ∃ (slot' : Fin 6) (r' c' : Fin 2),
        rightPath R₁ st' slot' r' c' * leftPath R₁ st' slot' 0 0 ≠
        rightPath R₁ st' slot' 0 0 * leftPath R₁ st' slot' r' c' := by
  set ι₂ := RatFunc.C.comp (RatFunc.C.comp (RingHom.id K))
  set ι₁ := RatFunc.C.comp (RingHom.id K)
  set R₂ := localMapB1 ι₂ G₀ G₁ G₂ G₃
  set R₁ := localMapB1 ι₁ G₀ G₁ G₂ G₃
  set sL1 := step₁₂₃ R₂ st
  set sL2 := step₁₂₄ R₂ sL1
  set sL3 := step₁₃₄ R₂ sL2
  set sR1 := step₂₃₄ R₂ st
  set sR2 := step₁₃₄ R₂ sR1
  set sR3 := step₁₂₄ R₂ sR2
  set Lf := leftPath R₂ st slot
  set Rf := rightPath R₂ st slot
  let diffVal : RatFunc (RatFunc K) := Rf r c * Lf 0 0 - Rf 0 0 * Lf r c
  let allVals : List (RatFunc (RatFunc K)) :=
    onB1NZ G₀ G₁ G₂ G₃ (st 0) ++ onB1NZ G₀ G₁ G₂ G₃ (st 1) ++
    onB1NZ G₀ G₁ G₂ G₃ (st 2) ++ onB1NZ G₀ G₁ G₂ G₃ (st 3) ++
    onB1NZ G₀ G₁ G₂ G₃ (st 4) ++ onB1NZ G₀ G₁ G₂ G₃ (st 5) ++
    stepNZ G₀ G₁ G₂ G₃ (readTriple st 0 1 2) ++
    stepNZ G₀ G₁ G₂ G₃ (readTriple sL1 0 3 4) ++
    stepNZ G₀ G₁ G₂ G₃ (readTriple sL2 1 3 5) ++
    stepNZ G₀ G₁ G₂ G₃ (readTriple sL3 2 4 5) ++
    stepNZ G₀ G₁ G₂ G₃ (readTriple st 2 4 5) ++
    stepNZ G₀ G₁ G₂ G₃ (readTriple sR1 1 3 5) ++
    stepNZ G₀ G₁ G₂ G₃ (readTriple sR2 0 3 4) ++
    stepNZ G₀ G₁ G₂ G₃ (readTriple sR3 0 1 2) ++
    [diffVal]
  obtain ⟨t, ht⟩ := exists_specAt_good allVals
  have hsub : ∀ {L : List (RatFunc (RatFunc K))}, (∀ f ∈ L, f ∈ allVals) →
      ∀ f ∈ L, HasSpecAt t f (specAt t f) ∧ (f ≠ 0 → specAt t f ≠ 0) :=
    fun hsub f hf ↦ ht f (hsub f hf)
  let st' : State (Matrix (Fin 2) (Fin 2) (RatFunc K)) := fun m i j ↦ specAt t (st m i j)
  have hst_sp : ∀ m, MatHasSpec t (st m) (st' m) := fun m i j ↦ by
    have hm : st m i j ∈ onB1NZ G₀ G₁ G₂ G₃ (st m) := by
      fin_cases i <;> fin_cases j <;> simp [onB1NZ]
    fin_cases m
    · exact (hsub (L := onB1NZ G₀ G₁ G₂ G₃ (st 0)) (fun f hf ↦ by simp [allVals, hf]) _ hm).1
    · exact (hsub (L := onB1NZ G₀ G₁ G₂ G₃ (st 1)) (fun f hf ↦ by simp [allVals, hf]) _ hm).1
    · exact (hsub (L := onB1NZ G₀ G₁ G₂ G₃ (st 2)) (fun f hf ↦ by simp [allVals, hf]) _ hm).1
    · exact (hsub (L := onB1NZ G₀ G₁ G₂ G₃ (st 3)) (fun f hf ↦ by simp [allVals, hf]) _ hm).1
    · exact (hsub (L := onB1NZ G₀ G₁ G₂ G₃ (st 4)) (fun f hf ↦ by simp [allVals, hf]) _ hm).1
    · exact (hsub (L := onB1NZ G₀ G₁ G₂ G₃ (st 5)) (fun f hf ↦ by simp [allVals, hf]) _ hm).1
  have hon' : ∀ i, OnB1 ι₁ G₀ G₁ G₂ G₃ (st' i) ∧ crossRatio (st' i) ≠ 0 := by
    intro i
    fin_cases i
    · exact hasSpecAt_onB1 (hst_sp 0) (hon 0).1 (hon 0).2 (hsub fun f hf ↦ by simp [allVals, hf])
    · exact hasSpecAt_onB1 (hst_sp 1) (hon 1).1 (hon 1).2 (hsub fun f hf ↦ by simp [allVals, hf])
    · exact hasSpecAt_onB1 (hst_sp 2) (hon 2).1 (hon 2).2 (hsub fun f hf ↦ by simp [allVals, hf])
    · exact hasSpecAt_onB1 (hst_sp 3) (hon 3).1 (hon 3).2 (hsub fun f hf ↦ by simp [allVals, hf])
    · exact hasSpecAt_onB1 (hst_sp 4) (hon 4).1 (hon 4).2 (hsub fun f hf ↦ by simp [allVals, hf])
    · exact hasSpecAt_onB1 (hst_sp 5) (hon 5).1 (hon 5).2 (hsub fun f hf ↦ by simp [allVals, hf])
  have honTriple_sp : ∀ (i j k : Fin 6)
      (s : State (Matrix (Fin 2) (Fin 2) (RatFunc (RatFunc K))))
      (s' : State (Matrix (Fin 2) (Fin 2) (RatFunc K))),
      (∀ m, MatHasSpec t (s m) (s' m)) →
      B1DomainNZL (RatFunc.C.comp (RingHom.id K)) G₀ G₁ G₂ G₃ (readTriple s i j k) →
      (∀ f ∈ stepNZ G₀ G₁ G₂ G₃ (readTriple s i j k),
        HasSpecAt t f (specAt t f) ∧ (f ≠ 0 → specAt t f ≠ 0)) →
      B1DomainNZ G₀ G₁ G₂ G₃ (readTriple s' i j k) ∧
      ∀ m, MatHasSpec t (onTriple R₂ i j k s m) (onTriple R₁ i j k s' m) := by
    intro i j k s s' hs hD hg
    obtain ⟨hD', hu', hv', hw'⟩ := hasSpecAt_step (q := readTriple s i j k) (q' := readTriple s' i j k)
      (hs i) (hs j) (hs k) hD hg
    refine ⟨hD', fun m ↦ ?_⟩
    simp only [onTriple, Function.update_apply]
    split_ifs
    · exact hw'
    · exact hv'
    · exact hu'
    · exact hs m
  obtain ⟨hGL1, hGR1⟩ := hdom 0; obtain ⟨hGL2, hGR2⟩ := hdom 1
  obtain ⟨hGL3, hGR3⟩ := hdom 2; obtain ⟨hGL4, hGR4⟩ := hdom 3
  obtain ⟨hFL1, hspL1⟩ := honTriple_sp 0 1 2 st st' hst_sp hGL1 (hsub fun f hf ↦ by simp [allVals, hf])
  obtain ⟨hFL2, hspL2⟩ := honTriple_sp 0 3 4 sL1 (step₁₂₃ R₁ st') hspL1 hGL2 (hsub fun f hf ↦ by simp [allVals, hf])
  obtain ⟨hFL3, hspL3⟩ := honTriple_sp 1 3 5 sL2 (step₁₂₄ R₁ (step₁₂₃ R₁ st')) hspL2 hGL3 (hsub fun f hf ↦ by simp [allVals, hf])
  obtain ⟨hFL4, hspL4⟩ := honTriple_sp 2 4 5 sL3 (step₁₃₄ R₁ (step₁₂₄ R₁ (step₁₂₃ R₁ st'))) hspL3 hGL4 (hsub fun f hf ↦ by simp [allVals, hf])
  obtain ⟨hFR1, hspR1⟩ := honTriple_sp 2 4 5 st st' hst_sp hGR1 (hsub fun f hf ↦ by simp [allVals, hf])
  obtain ⟨hFR2, hspR2⟩ := honTriple_sp 1 3 5 sR1 (step₂₃₄ R₁ st') hspR1 hGR2 (hsub fun f hf ↦ by simp [allVals, hf])
  obtain ⟨hFR3, hspR3⟩ := honTriple_sp 0 3 4 sR2 (step₁₃₄ R₁ (step₂₃₄ R₁ st')) hspR2 hGR3 (hsub fun f hf ↦ by simp [allVals, hf])
  obtain ⟨hFR4, hspR4⟩ := honTriple_sp 0 1 2 sR3 (step₁₂₄ R₁ (step₁₃₄ R₁ (step₂₃₄ R₁ st'))) hspR3 hGR4 (hsub fun f hf ↦ by simp [allVals, hf])
  have hPD : PathsDomain R₁ (B1DomainNZ G₀ G₁ G₂ G₃) st' :=
    pathsDomain_b1_of_steps hFL1 hFL2 hFL3 hFL4 hFR1 hFR2 hFR3 hFR4
  have hdiff_sp : HasSpecAt t diffVal
      (rightPath R₁ st' slot r c * leftPath R₁ st' slot 0 0 -
        rightPath R₁ st' slot 0 0 * leftPath R₁ st' slot r c) :=
    hasSpecAt_sub (hasSpecAt_mul (hspR4 slot r c) (hspL4 slot 0 0))
      (hasSpecAt_mul (hspR4 slot 0 0) (hspL4 slot r c))
  have hdiff_ne := hasSpecAt_ne_zero hdiff_sp (sub_ne_zero.mpr hcross)
    (ht diffVal (by simp [allVals]))
  exact ⟨st', hon', hPD, slot, r, c, sub_ne_zero.mp hdiff_ne⟩

end TransportAndSpec

end IntegrableSystems.Simplex.ThreeFold.ClassB1Jet
