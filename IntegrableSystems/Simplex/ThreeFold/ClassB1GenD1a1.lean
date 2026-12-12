module

public import IntegrableSystems.Simplex.ThreeFold.ClassB1Staged

@[expose] public section

namespace IntegrableSystems.Simplex.ThreeFold.ClassB1GenD1a1

open Matrix Polynomial GroupTetrahedronMaps RefactorizationPrinciple TrackT.LaxEmbeddingBridge GaugeClass
open IntegrableSystems.Simplex.ThreeFold
open IntegrableSystems.Simplex.ThreeFold.ClassB1Arb
open IntegrableSystems.Simplex.ThreeFold.ClassB1Jet
open IntegrableSystems.Simplex.ThreeFold.ClassB1OrdXT
open IntegrableSystems.Simplex.ThreeFold.ClassB1Staged

universe u

local macro "b1_om" : tactic => `(tactic| (
  try dsimp only [XTCondQ, TSumCondQ, xtAddJ, jpMul, jpNeg, jpOne, jpAdd]
  (try simp only [Nat.min_def, Nat.reduceAdd, Nat.reduceSub, Nat.reduceLeDiff, ↓reduceIte,
    Int.reduceSub, Int.reduceAdd, Int.reduceNeg, Int.reduceToNat, Int.toNat_zero, Int.toNat_one, Nat.cast_zero, add_zero, zero_add])
  all_goals omega))

local macro "b1_reduce" : tactic => `(tactic| (
  simp only [
    listEqTo, listZeroTo, listCoeff, listMulTrunc, listAdd, listNeg, listShift, listScale,
    listZpow, listZpowAux, listPowTrunc, jpMul, jpNeg, jpOne, jpAdd, xtAddJ,
    List.getD_cons_zero, List.getD_cons_succ, List.getD_nil,
    List.take, List.drop, List.map, List.tail,
    Nat.min_def, Nat.reduceAdd, Nat.reduceSub, Nat.reduceLeDiff, Nat.reduceEqDiff, ↓reduceIte,
    Int.reduceSub, Int.reduceNeg, Int.reduceAdd, Int.reduceToNat, Int.toNat_zero, Int.toNat_one, Nat.cast_zero, add_zero, zero_add, Int.toNat_zero, Int.toNat_one, Nat.cast_zero, add_zero, zero_add,
    zchoose_zero, zchoose_one, zchoose_two, zchoose_three, zchoose_four,
    zchoose_five, zchoose_six, zchoose_seven, zchoose_eight]))

local macro "b1_eq" : tactic => `(tactic| (
  b1_reduce
  all_goals repeat (first | exact trivial | constructor | ((try push_cast); (try field_simp) <;> (try subst_vars; ring)))))

local macro "b1_zto" : tactic => `(tactic| (
  b1_reduce
  all_goals repeat (first | exact trivial | constructor | ((try field_simp) <;> (try subst_vars; ring)))))

local macro "b1_jp" : tactic => `(tactic| (
  refine ⟨by b1_om, by b1_om, ?_⟩
  b1_eq))

local macro "b1_ev" : tactic => `(tactic| (
  refine ⟨by b1_om, by b1_om, ⟨_, rfl⟩, by b1_om, by b1_om, ?_⟩
  b1_eq))

local macro "b1_nz_goal" h:term : tactic => `(tactic| (
  have h__ := $h
  b1_reduce
  convert h__ using 1 <;> ((try field_simp) <;> (try subst_vars; ring))))

set_option linter.unusedVariables false in
private theorem c1b_D1_Bp_M0_cond {K : Type u} [Field K] [CharZero K]
    (v₁ v₂ v₃ : ℤ) {c₁ c₂ s : K}
    (hc1 : c₁ ≠ 0) (hc2 : c₂ ≠ 0) (hs : s ≠ 0)
    (hv2 : 0 ≤ v₂)
    (hv3 : v₃ = v₁ + 1)
    (hneq : v₁ ≠ v₂)
    (hv_nz1 : ((v₁ : K) - (v₂ : K)) ≠ 0)
    (hs_nz1 : (((12 : K) * c₁ * (v₁ : K)) + ((12 : K) * c₁) + ((7 : K) * s)) ≠ 0)
    (hs_nz2 : (((12 : K) * c₁ * (v₁ : K)) + ((12 : K) * c₁) + s) ≠ 0)
    (hs_nz3 : (((15 : K) * c₁ * s * (v₁ : K)) - ((6 : K) * c₁ * s * (v₂ : K)) + ((9 : K) * c₁ * s) - ((9 : K) * c₁ * (v₁ : K)) + ((9 : K) * c₁ * (v₂ : K)) + (s * s) + ((18 : K) * s)) ≠ 0)
    (hs_nz4 : (((2 : K) * s) + (3 : K)) ≠ 0)
    (hs_nz5 : (((4 : K) * c₁ * (v₁ : K)) + ((4 : K) * c₁) - ((3 : K) * s)) ≠ 0)
    (hs_nz6 : (((4 : K) * c₁ * (v₁ : K)) + ((4 : K) * c₁) - s) ≠ 0)
    (hs_nz7 : ((c₁ * s * (v₁ : K)) - ((2 : K) * c₁ * s * (v₂ : K)) - (c₁ * s) - ((3 : K) * c₁ * (v₁ : K)) + ((3 : K) * c₁ * (v₂ : K)) + ((6 : K) * s)) ≠ 0)
    (hs_nz8 : (s - (3 : K)) ≠ 0)
    (hs_nz9 : ((s * (v₁ : K)) - ((2 : K) * s * (v₂ : K)) - s - ((3 : K) * (v₁ : K)) + ((3 : K) * (v₂ : K))) ≠ 0) :
    XTCondQ (.XE (.TE 0)) 0 ((v₂) * 1 + (-v₂)) ⟨4, 0, [1]⟩ ⟨4, 0, [c₂ * ((((1 : K)) / (c₂)))]⟩ ∧
    XTCondQ (.XE (.TL)) (match (.XE (.TE 0) : XTMode) with | .XL => 0 | .XR => (v₂) * 1 + (-v₂) | .XE _ => 0) ((v₁ + 1) * 1 + (-v₁ - 1))
      (xtAddJ (.XE (.TE 0)) ⟨4, 0, [1]⟩ ⟨4, 0, [c₂ * ((((1 : K)) / (c₂)))]⟩) ⟨4, 1, [(1 : K)]⟩ ∧
    JPDivOK ⟨4, 0, [-((c₁) * ((((1 : K)) / (c₂))))]⟩ (xtAddJ (.XE (.TL)) (xtAddJ (.XE (.TE 0)) ⟨4, 0, [1]⟩ ⟨4, 0, [c₂ * ((((1 : K)) / (c₂)))]⟩) ⟨4, 1, [(1 : K)]⟩) ⟨3, 0, [(((-c₁)) / ((2 : K) * c₂)), ((c₁) / ((4 : K) * c₂)), (((-c₁)) / ((8 : K) * c₂))]⟩ ∧
    JPDivOK (jpMul ⟨4, 1, [(1 : K)]⟩ ⟨3, 0, [(((-c₁)) / ((2 : K) * c₂)), ((c₁) / ((4 : K) * c₂)), (((-c₁)) / ((8 : K) * c₂))]⟩) ⟨4, 0, [(((1 : K)) / (c₂))]⟩ ⟨2, 1, [(((-c₁)) / ((2 : K))), ((c₁) / ((4 : K)))]⟩ := by
  try generalize h__d4 : (((15 : K) * c₁ * s * (v₁ : K)) - ((6 : K) * c₁ * s * (v₂ : K)) + ((9 : K) * c₁ * s) - ((9 : K) * c₁ * (v₁ : K)) + ((9 : K) * c₁ * (v₂ : K)) + (s * s) + ((18 : K) * s)) = d__4 at *
  try generalize h__d8 : ((c₁ * s * (v₁ : K)) - ((2 : K) * c₁ * s * (v₂ : K)) - (c₁ * s) - ((3 : K) * c₁ * (v₁ : K)) + ((3 : K) * c₁ * (v₂ : K)) + ((6 : K) * s)) = d__8 at *
  try generalize h__d10 : ((s * (v₁ : K)) - ((2 : K) * s * (v₂ : K)) - s - ((3 : K) * (v₁ : K)) + ((3 : K) * (v₂ : K))) = d__10 at *
  try generalize h__d2 : (((12 : K) * c₁ * (v₁ : K)) + ((12 : K) * c₁) + ((7 : K) * s)) = d__2 at *
  try generalize h__d6 : (((4 : K) * c₁ * (v₁ : K)) + ((4 : K) * c₁) - ((3 : K) * s)) = d__6 at *
  try generalize h__d3 : (((12 : K) * c₁ * (v₁ : K)) + ((12 : K) * c₁) + s) = d__3 at *
  try generalize h__d7 : (((4 : K) * c₁ * (v₁ : K)) + ((4 : K) * c₁) - s) = d__7 at *
  try generalize h__d5 : (((2 : K) * s) + (3 : K)) = d__5 at *
  try generalize h__d1 : ((v₁ : K) - (v₂ : K)) = d__1 at *
  try generalize h__d9 : (s - (3 : K)) = d__9 at *
  refine ⟨⟨by b1_om, by b1_om, by b1_om, by b1_zto, by b1_nz_goal (by norm_num : (2 : K) ≠ 0)⟩, ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (by norm_num : (2 : K) ≠ 0)⟩,
    ⟨by b1_om, by b1_nz_goal (by norm_num : (2 : K) ≠ 0), by b1_om, by b1_om, by b1_eq⟩,
    ⟨by b1_om, by b1_nz_goal (div_ne_zero ((by norm_num : (1 : K) ≠ 0)) (hc2)), by b1_om, by b1_om, by b1_eq⟩⟩

set_option linter.unusedVariables false in
private theorem c1b_D1_Bp_M1_cond {K : Type u} [Field K] [CharZero K]
    (v₁ v₂ v₃ : ℤ) {c₁ c₂ s : K}
    (hc1 : c₁ ≠ 0) (hc2 : c₂ ≠ 0) (hs : s ≠ 0)
    (hv2 : 0 ≤ v₂)
    (hv3 : v₃ = v₁ + 1)
    (hneq : v₁ ≠ v₂)
    (hv_nz1 : ((v₁ : K) - (v₂ : K)) ≠ 0)
    (hs_nz1 : (((12 : K) * c₁ * (v₁ : K)) + ((12 : K) * c₁) + ((7 : K) * s)) ≠ 0)
    (hs_nz2 : (((12 : K) * c₁ * (v₁ : K)) + ((12 : K) * c₁) + s) ≠ 0)
    (hs_nz3 : (((15 : K) * c₁ * s * (v₁ : K)) - ((6 : K) * c₁ * s * (v₂ : K)) + ((9 : K) * c₁ * s) - ((9 : K) * c₁ * (v₁ : K)) + ((9 : K) * c₁ * (v₂ : K)) + (s * s) + ((18 : K) * s)) ≠ 0)
    (hs_nz4 : (((2 : K) * s) + (3 : K)) ≠ 0)
    (hs_nz5 : (((4 : K) * c₁ * (v₁ : K)) + ((4 : K) * c₁) - ((3 : K) * s)) ≠ 0)
    (hs_nz6 : (((4 : K) * c₁ * (v₁ : K)) + ((4 : K) * c₁) - s) ≠ 0)
    (hs_nz7 : ((c₁ * s * (v₁ : K)) - ((2 : K) * c₁ * s * (v₂ : K)) - (c₁ * s) - ((3 : K) * c₁ * (v₁ : K)) + ((3 : K) * c₁ * (v₂ : K)) + ((6 : K) * s)) ≠ 0)
    (hs_nz8 : (s - (3 : K)) ≠ 0)
    (hs_nz9 : ((s * (v₁ : K)) - ((2 : K) * s * (v₂ : K)) - s - ((3 : K) * (v₁ : K)) + ((3 : K) * (v₂ : K))) ≠ 0) :
    XTCondQ (.XE (.TE 0)) 0 ((v₂) * 1 + (-v₂)) ⟨4, 0, [1]⟩ ⟨4, 0, [c₂ * ((((2 : K)) / (c₂)))]⟩ ∧
    XTCondQ (.XE (.TL)) (match (.XE (.TE 0) : XTMode) with | .XL => 0 | .XR => (v₂) * 1 + (-v₂) | .XE _ => 0) ((v₁ + 1) * 1 + (-v₁ - 1))
      (xtAddJ (.XE (.TE 0)) ⟨4, 0, [1]⟩ ⟨4, 0, [c₂ * ((((2 : K)) / (c₂)))]⟩) ⟨4, 1, [(1 : K)]⟩ ∧
    JPDivOK ⟨4, 0, [-((c₁) * ((((2 : K)) / (c₂))))]⟩ (xtAddJ (.XE (.TL)) (xtAddJ (.XE (.TE 0)) ⟨4, 0, [1]⟩ ⟨4, 0, [c₂ * ((((2 : K)) / (c₂)))]⟩) ⟨4, 1, [(1 : K)]⟩) ⟨3, 0, [(((-(2 : K) * c₁)) / ((3 : K) * c₂)), ((((2 : K) * c₁)) / ((9 : K) * c₂)), (((-(2 : K) * c₁)) / ((27 : K) * c₂))]⟩ ∧
    JPDivOK (jpMul ⟨4, 1, [(1 : K)]⟩ ⟨3, 0, [(((-(2 : K) * c₁)) / ((3 : K) * c₂)), ((((2 : K) * c₁)) / ((9 : K) * c₂)), (((-(2 : K) * c₁)) / ((27 : K) * c₂))]⟩) ⟨4, 0, [(((2 : K)) / (c₂))]⟩ ⟨3, 1, [(((-c₁)) / ((3 : K))), ((c₁) / ((9 : K))), (((-c₁)) / ((27 : K)))]⟩ := by
  try generalize h__d4 : (((15 : K) * c₁ * s * (v₁ : K)) - ((6 : K) * c₁ * s * (v₂ : K)) + ((9 : K) * c₁ * s) - ((9 : K) * c₁ * (v₁ : K)) + ((9 : K) * c₁ * (v₂ : K)) + (s * s) + ((18 : K) * s)) = d__4 at *
  try generalize h__d8 : ((c₁ * s * (v₁ : K)) - ((2 : K) * c₁ * s * (v₂ : K)) - (c₁ * s) - ((3 : K) * c₁ * (v₁ : K)) + ((3 : K) * c₁ * (v₂ : K)) + ((6 : K) * s)) = d__8 at *
  try generalize h__d10 : ((s * (v₁ : K)) - ((2 : K) * s * (v₂ : K)) - s - ((3 : K) * (v₁ : K)) + ((3 : K) * (v₂ : K))) = d__10 at *
  try generalize h__d2 : (((12 : K) * c₁ * (v₁ : K)) + ((12 : K) * c₁) + ((7 : K) * s)) = d__2 at *
  try generalize h__d6 : (((4 : K) * c₁ * (v₁ : K)) + ((4 : K) * c₁) - ((3 : K) * s)) = d__6 at *
  try generalize h__d3 : (((12 : K) * c₁ * (v₁ : K)) + ((12 : K) * c₁) + s) = d__3 at *
  try generalize h__d7 : (((4 : K) * c₁ * (v₁ : K)) + ((4 : K) * c₁) - s) = d__7 at *
  try generalize h__d5 : (((2 : K) * s) + (3 : K)) = d__5 at *
  try generalize h__d1 : ((v₁ : K) - (v₂ : K)) = d__1 at *
  try generalize h__d9 : (s - (3 : K)) = d__9 at *
  refine ⟨⟨by b1_om, by b1_om, by b1_om, by b1_zto, by b1_nz_goal (by norm_num : (3 : K) ≠ 0)⟩, ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (by norm_num : (3 : K) ≠ 0)⟩,
    ⟨by b1_om, by b1_nz_goal (by norm_num : (3 : K) ≠ 0), by b1_om, by b1_om, by b1_eq⟩,
    ⟨by b1_om, by b1_nz_goal (div_ne_zero ((by norm_num : (2 : K) ≠ 0)) (hc2)), by b1_om, by b1_om, by b1_eq⟩⟩

set_option linter.unusedVariables false in
private theorem c1b_D1_Bp_M2_cond {K : Type u} [Field K] [CharZero K]
    (v₁ v₂ v₃ : ℤ) {c₁ c₂ s : K}
    (hc1 : c₁ ≠ 0) (hc2 : c₂ ≠ 0) (hs : s ≠ 0)
    (hv2 : 0 ≤ v₂)
    (hv3 : v₃ = v₁ + 1)
    (hneq : v₁ ≠ v₂)
    (hv_nz1 : ((v₁ : K) - (v₂ : K)) ≠ 0)
    (hs_nz1 : (((12 : K) * c₁ * (v₁ : K)) + ((12 : K) * c₁) + ((7 : K) * s)) ≠ 0)
    (hs_nz2 : (((12 : K) * c₁ * (v₁ : K)) + ((12 : K) * c₁) + s) ≠ 0)
    (hs_nz3 : (((15 : K) * c₁ * s * (v₁ : K)) - ((6 : K) * c₁ * s * (v₂ : K)) + ((9 : K) * c₁ * s) - ((9 : K) * c₁ * (v₁ : K)) + ((9 : K) * c₁ * (v₂ : K)) + (s * s) + ((18 : K) * s)) ≠ 0)
    (hs_nz4 : (((2 : K) * s) + (3 : K)) ≠ 0)
    (hs_nz5 : (((4 : K) * c₁ * (v₁ : K)) + ((4 : K) * c₁) - ((3 : K) * s)) ≠ 0)
    (hs_nz6 : (((4 : K) * c₁ * (v₁ : K)) + ((4 : K) * c₁) - s) ≠ 0)
    (hs_nz7 : ((c₁ * s * (v₁ : K)) - ((2 : K) * c₁ * s * (v₂ : K)) - (c₁ * s) - ((3 : K) * c₁ * (v₁ : K)) + ((3 : K) * c₁ * (v₂ : K)) + ((6 : K) * s)) ≠ 0)
    (hs_nz8 : (s - (3 : K)) ≠ 0)
    (hs_nz9 : ((s * (v₁ : K)) - ((2 : K) * s * (v₂ : K)) - s - ((3 : K) * (v₁ : K)) + ((3 : K) * (v₂ : K))) ≠ 0) :
    XTCondQ (.XE (.TE 0)) 0 ((v₂) * 1 + (-v₂)) ⟨4, 0, [1]⟩ ⟨4, 0, [c₂ * ((((1 : K)) / (c₂)))]⟩ ∧
    XTCondQ (.XE (.TL)) (match (.XE (.TE 0) : XTMode) with | .XL => 0 | .XR => (v₂) * 1 + (-v₂) | .XE _ => 0) ((v₁ + 1) * 1 + (-v₁ - 1))
      (xtAddJ (.XE (.TE 0)) ⟨4, 0, [1]⟩ ⟨4, 0, [c₂ * ((((1 : K)) / (c₂)))]⟩) ⟨4, 1, [s]⟩ ∧
    JPDivOK ⟨4, 0, [-((c₁) * ((((1 : K)) / (c₂))))]⟩ (xtAddJ (.XE (.TL)) (xtAddJ (.XE (.TE 0)) ⟨4, 0, [1]⟩ ⟨4, 0, [c₂ * ((((1 : K)) / (c₂)))]⟩) ⟨4, 1, [s]⟩) ⟨3, 0, [(((-c₁)) / ((2 : K) * c₂)), (((c₁ * s)) / ((4 : K) * c₂)), (((-c₁ * s * s)) / ((8 : K) * c₂))]⟩ ∧
    JPDivOK (jpMul ⟨4, 1, [s]⟩ ⟨3, 0, [(((-c₁)) / ((2 : K) * c₂)), (((c₁ * s)) / ((4 : K) * c₂)), (((-c₁ * s * s)) / ((8 : K) * c₂))]⟩) ⟨4, 0, [(((1 : K)) / (c₂))]⟩ ⟨3, 1, [(((-c₁ * s)) / ((2 : K))), (((c₁ * s * s)) / ((4 : K))), (((-c₁ * s * s * s)) / ((8 : K)))]⟩ := by
  try generalize h__d4 : (((15 : K) * c₁ * s * (v₁ : K)) - ((6 : K) * c₁ * s * (v₂ : K)) + ((9 : K) * c₁ * s) - ((9 : K) * c₁ * (v₁ : K)) + ((9 : K) * c₁ * (v₂ : K)) + (s * s) + ((18 : K) * s)) = d__4 at *
  try generalize h__d8 : ((c₁ * s * (v₁ : K)) - ((2 : K) * c₁ * s * (v₂ : K)) - (c₁ * s) - ((3 : K) * c₁ * (v₁ : K)) + ((3 : K) * c₁ * (v₂ : K)) + ((6 : K) * s)) = d__8 at *
  try generalize h__d10 : ((s * (v₁ : K)) - ((2 : K) * s * (v₂ : K)) - s - ((3 : K) * (v₁ : K)) + ((3 : K) * (v₂ : K))) = d__10 at *
  try generalize h__d2 : (((12 : K) * c₁ * (v₁ : K)) + ((12 : K) * c₁) + ((7 : K) * s)) = d__2 at *
  try generalize h__d6 : (((4 : K) * c₁ * (v₁ : K)) + ((4 : K) * c₁) - ((3 : K) * s)) = d__6 at *
  try generalize h__d3 : (((12 : K) * c₁ * (v₁ : K)) + ((12 : K) * c₁) + s) = d__3 at *
  try generalize h__d7 : (((4 : K) * c₁ * (v₁ : K)) + ((4 : K) * c₁) - s) = d__7 at *
  try generalize h__d5 : (((2 : K) * s) + (3 : K)) = d__5 at *
  try generalize h__d1 : ((v₁ : K) - (v₂ : K)) = d__1 at *
  try generalize h__d9 : (s - (3 : K)) = d__9 at *
  refine ⟨⟨by b1_om, by b1_om, by b1_om, by b1_zto, by b1_nz_goal (by norm_num : (2 : K) ≠ 0)⟩, ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (by norm_num : (2 : K) ≠ 0)⟩,
    ⟨by b1_om, by b1_nz_goal (by norm_num : (2 : K) ≠ 0), by b1_om, by b1_om, by b1_eq⟩,
    ⟨by b1_om, by b1_nz_goal (div_ne_zero ((by norm_num : (1 : K) ≠ 0)) (hc2)), by b1_om, by b1_om, by b1_eq⟩⟩

set_option linter.unusedVariables false in
private theorem c1b_D1_Bp_M3_cond {K : Type u} [Field K] [CharZero K]
    (v₁ v₂ v₃ : ℤ) {c₁ c₂ s : K}
    (hc1 : c₁ ≠ 0) (hc2 : c₂ ≠ 0) (hs : s ≠ 0)
    (hv2 : 0 ≤ v₂)
    (hv3 : v₃ = v₁ + 1)
    (hneq : v₁ ≠ v₂)
    (hv_nz1 : ((v₁ : K) - (v₂ : K)) ≠ 0)
    (hs_nz1 : (((12 : K) * c₁ * (v₁ : K)) + ((12 : K) * c₁) + ((7 : K) * s)) ≠ 0)
    (hs_nz2 : (((12 : K) * c₁ * (v₁ : K)) + ((12 : K) * c₁) + s) ≠ 0)
    (hs_nz3 : (((15 : K) * c₁ * s * (v₁ : K)) - ((6 : K) * c₁ * s * (v₂ : K)) + ((9 : K) * c₁ * s) - ((9 : K) * c₁ * (v₁ : K)) + ((9 : K) * c₁ * (v₂ : K)) + (s * s) + ((18 : K) * s)) ≠ 0)
    (hs_nz4 : (((2 : K) * s) + (3 : K)) ≠ 0)
    (hs_nz5 : (((4 : K) * c₁ * (v₁ : K)) + ((4 : K) * c₁) - ((3 : K) * s)) ≠ 0)
    (hs_nz6 : (((4 : K) * c₁ * (v₁ : K)) + ((4 : K) * c₁) - s) ≠ 0)
    (hs_nz7 : ((c₁ * s * (v₁ : K)) - ((2 : K) * c₁ * s * (v₂ : K)) - (c₁ * s) - ((3 : K) * c₁ * (v₁ : K)) + ((3 : K) * c₁ * (v₂ : K)) + ((6 : K) * s)) ≠ 0)
    (hs_nz8 : (s - (3 : K)) ≠ 0)
    (hs_nz9 : ((s * (v₁ : K)) - ((2 : K) * s * (v₂ : K)) - s - ((3 : K) * (v₁ : K)) + ((3 : K) * (v₂ : K))) ≠ 0) :
    XTCondQ (.XE (.TE 0)) 0 ((v₂) * 1 + (-v₂)) ⟨4, 0, [1]⟩ ⟨4, 0, [c₂ * ((((3 : K)) / (c₂)))]⟩ ∧
    XTCondQ (.XE (.TL)) (match (.XE (.TE 0) : XTMode) with | .XL => 0 | .XR => (v₂) * 1 + (-v₂) | .XE _ => 0) ((v₁ + 1) * 1 + (-v₁ - 1))
      (xtAddJ (.XE (.TE 0)) ⟨4, 0, [1]⟩ ⟨4, 0, [c₂ * ((((3 : K)) / (c₂)))]⟩) ⟨4, 1, [(1 : K)]⟩ ∧
    JPDivOK ⟨4, 0, [-((c₁) * ((((3 : K)) / (c₂))))]⟩ (xtAddJ (.XE (.TL)) (xtAddJ (.XE (.TE 0)) ⟨4, 0, [1]⟩ ⟨4, 0, [c₂ * ((((3 : K)) / (c₂)))]⟩) ⟨4, 1, [(1 : K)]⟩) ⟨3, 0, [(((-(3 : K) * c₁)) / ((4 : K) * c₂)), ((((3 : K) * c₁)) / ((16 : K) * c₂)), (((-(3 : K) * c₁)) / ((64 : K) * c₂))]⟩ ∧
    JPDivOK (jpMul ⟨4, 1, [(1 : K)]⟩ ⟨3, 0, [(((-(3 : K) * c₁)) / ((4 : K) * c₂)), ((((3 : K) * c₁)) / ((16 : K) * c₂)), (((-(3 : K) * c₁)) / ((64 : K) * c₂))]⟩) ⟨4, 0, [(((3 : K)) / (c₂))]⟩ ⟨3, 1, [(((-c₁)) / ((4 : K))), ((c₁) / ((16 : K))), (((-c₁)) / ((64 : K)))]⟩ := by
  try generalize h__d4 : (((15 : K) * c₁ * s * (v₁ : K)) - ((6 : K) * c₁ * s * (v₂ : K)) + ((9 : K) * c₁ * s) - ((9 : K) * c₁ * (v₁ : K)) + ((9 : K) * c₁ * (v₂ : K)) + (s * s) + ((18 : K) * s)) = d__4 at *
  try generalize h__d8 : ((c₁ * s * (v₁ : K)) - ((2 : K) * c₁ * s * (v₂ : K)) - (c₁ * s) - ((3 : K) * c₁ * (v₁ : K)) + ((3 : K) * c₁ * (v₂ : K)) + ((6 : K) * s)) = d__8 at *
  try generalize h__d10 : ((s * (v₁ : K)) - ((2 : K) * s * (v₂ : K)) - s - ((3 : K) * (v₁ : K)) + ((3 : K) * (v₂ : K))) = d__10 at *
  try generalize h__d2 : (((12 : K) * c₁ * (v₁ : K)) + ((12 : K) * c₁) + ((7 : K) * s)) = d__2 at *
  try generalize h__d6 : (((4 : K) * c₁ * (v₁ : K)) + ((4 : K) * c₁) - ((3 : K) * s)) = d__6 at *
  try generalize h__d3 : (((12 : K) * c₁ * (v₁ : K)) + ((12 : K) * c₁) + s) = d__3 at *
  try generalize h__d7 : (((4 : K) * c₁ * (v₁ : K)) + ((4 : K) * c₁) - s) = d__7 at *
  try generalize h__d5 : (((2 : K) * s) + (3 : K)) = d__5 at *
  try generalize h__d1 : ((v₁ : K) - (v₂ : K)) = d__1 at *
  try generalize h__d9 : (s - (3 : K)) = d__9 at *
  refine ⟨⟨by b1_om, by b1_om, by b1_om, by b1_zto, by b1_nz_goal (by norm_num : (4 : K) ≠ 0)⟩, ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (by norm_num : (4 : K) ≠ 0)⟩,
    ⟨by b1_om, by b1_nz_goal (by norm_num : (4 : K) ≠ 0), by b1_om, by b1_om, by b1_eq⟩,
    ⟨by b1_om, by b1_nz_goal (div_ne_zero ((by norm_num : (3 : K) ≠ 0)) (hc2)), by b1_om, by b1_om, by b1_eq⟩⟩

set_option linter.unusedVariables false in
private theorem c1b_D1_Bp_M4_cond {K : Type u} [Field K] [CharZero K]
    (v₁ v₂ v₃ : ℤ) {c₁ c₂ s : K}
    (hc1 : c₁ ≠ 0) (hc2 : c₂ ≠ 0) (hs : s ≠ 0)
    (hv2 : 0 ≤ v₂)
    (hv3 : v₃ = v₁ + 1)
    (hneq : v₁ ≠ v₂)
    (hv_nz1 : ((v₁ : K) - (v₂ : K)) ≠ 0)
    (hs_nz1 : (((12 : K) * c₁ * (v₁ : K)) + ((12 : K) * c₁) + ((7 : K) * s)) ≠ 0)
    (hs_nz2 : (((12 : K) * c₁ * (v₁ : K)) + ((12 : K) * c₁) + s) ≠ 0)
    (hs_nz3 : (((15 : K) * c₁ * s * (v₁ : K)) - ((6 : K) * c₁ * s * (v₂ : K)) + ((9 : K) * c₁ * s) - ((9 : K) * c₁ * (v₁ : K)) + ((9 : K) * c₁ * (v₂ : K)) + (s * s) + ((18 : K) * s)) ≠ 0)
    (hs_nz4 : (((2 : K) * s) + (3 : K)) ≠ 0)
    (hs_nz5 : (((4 : K) * c₁ * (v₁ : K)) + ((4 : K) * c₁) - ((3 : K) * s)) ≠ 0)
    (hs_nz6 : (((4 : K) * c₁ * (v₁ : K)) + ((4 : K) * c₁) - s) ≠ 0)
    (hs_nz7 : ((c₁ * s * (v₁ : K)) - ((2 : K) * c₁ * s * (v₂ : K)) - (c₁ * s) - ((3 : K) * c₁ * (v₁ : K)) + ((3 : K) * c₁ * (v₂ : K)) + ((6 : K) * s)) ≠ 0)
    (hs_nz8 : (s - (3 : K)) ≠ 0)
    (hs_nz9 : ((s * (v₁ : K)) - ((2 : K) * s * (v₂ : K)) - s - ((3 : K) * (v₁ : K)) + ((3 : K) * (v₂ : K))) ≠ 0) :
    XTCondQ (.XE (.TE 0)) 0 ((v₂) * 1 + (-v₂)) ⟨4, 0, [1]⟩ ⟨4, 0, [c₂ * ((((1 : K)) / (c₂)))]⟩ ∧
    XTCondQ (.XE (.TL)) (match (.XE (.TE 0) : XTMode) with | .XL => 0 | .XR => (v₂) * 1 + (-v₂) | .XE _ => 0) ((v₁ + 1) * 1 + (-v₁ - 1))
      (xtAddJ (.XE (.TE 0)) ⟨4, 0, [1]⟩ ⟨4, 0, [c₂ * ((((1 : K)) / (c₂)))]⟩) ⟨4, 1, [(3 : K)]⟩ ∧
    JPDivOK ⟨4, 0, [-((c₁) * ((((1 : K)) / (c₂))))]⟩ (xtAddJ (.XE (.TL)) (xtAddJ (.XE (.TE 0)) ⟨4, 0, [1]⟩ ⟨4, 0, [c₂ * ((((1 : K)) / (c₂)))]⟩) ⟨4, 1, [(3 : K)]⟩) ⟨3, 0, [(((-c₁)) / ((2 : K) * c₂)), ((((3 : K) * c₁)) / ((4 : K) * c₂)), (((-(9 : K) * c₁)) / ((8 : K) * c₂))]⟩ ∧
    JPDivOK (jpMul ⟨4, 1, [(3 : K)]⟩ ⟨3, 0, [(((-c₁)) / ((2 : K) * c₂)), ((((3 : K) * c₁)) / ((4 : K) * c₂)), (((-(9 : K) * c₁)) / ((8 : K) * c₂))]⟩) ⟨4, 0, [(((1 : K)) / (c₂))]⟩ ⟨3, 1, [(((-(3 : K) * c₁)) / ((2 : K))), ((((9 : K) * c₁)) / ((4 : K))), (((-(27 : K) * c₁)) / ((8 : K)))]⟩ := by
  try generalize h__d4 : (((15 : K) * c₁ * s * (v₁ : K)) - ((6 : K) * c₁ * s * (v₂ : K)) + ((9 : K) * c₁ * s) - ((9 : K) * c₁ * (v₁ : K)) + ((9 : K) * c₁ * (v₂ : K)) + (s * s) + ((18 : K) * s)) = d__4 at *
  try generalize h__d8 : ((c₁ * s * (v₁ : K)) - ((2 : K) * c₁ * s * (v₂ : K)) - (c₁ * s) - ((3 : K) * c₁ * (v₁ : K)) + ((3 : K) * c₁ * (v₂ : K)) + ((6 : K) * s)) = d__8 at *
  try generalize h__d10 : ((s * (v₁ : K)) - ((2 : K) * s * (v₂ : K)) - s - ((3 : K) * (v₁ : K)) + ((3 : K) * (v₂ : K))) = d__10 at *
  try generalize h__d2 : (((12 : K) * c₁ * (v₁ : K)) + ((12 : K) * c₁) + ((7 : K) * s)) = d__2 at *
  try generalize h__d6 : (((4 : K) * c₁ * (v₁ : K)) + ((4 : K) * c₁) - ((3 : K) * s)) = d__6 at *
  try generalize h__d3 : (((12 : K) * c₁ * (v₁ : K)) + ((12 : K) * c₁) + s) = d__3 at *
  try generalize h__d7 : (((4 : K) * c₁ * (v₁ : K)) + ((4 : K) * c₁) - s) = d__7 at *
  try generalize h__d5 : (((2 : K) * s) + (3 : K)) = d__5 at *
  try generalize h__d1 : ((v₁ : K) - (v₂ : K)) = d__1 at *
  try generalize h__d9 : (s - (3 : K)) = d__9 at *
  refine ⟨⟨by b1_om, by b1_om, by b1_om, by b1_zto, by b1_nz_goal (by norm_num : (2 : K) ≠ 0)⟩, ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (by norm_num : (2 : K) ≠ 0)⟩,
    ⟨by b1_om, by b1_nz_goal (by norm_num : (2 : K) ≠ 0), by b1_om, by b1_om, by b1_eq⟩,
    ⟨by b1_om, by b1_nz_goal (div_ne_zero ((by norm_num : (1 : K) ≠ 0)) (hc2)), by b1_om, by b1_om, by b1_eq⟩⟩

set_option linter.unusedVariables false in
private theorem c1b_D1_Bp_M5_cond {K : Type u} [Field K] [CharZero K]
    (v₁ v₂ v₃ : ℤ) {c₁ c₂ s : K}
    (hc1 : c₁ ≠ 0) (hc2 : c₂ ≠ 0) (hs : s ≠ 0)
    (hv2 : 0 ≤ v₂)
    (hv3 : v₃ = v₁ + 1)
    (hneq : v₁ ≠ v₂)
    (hv_nz1 : ((v₁ : K) - (v₂ : K)) ≠ 0)
    (hs_nz1 : (((12 : K) * c₁ * (v₁ : K)) + ((12 : K) * c₁) + ((7 : K) * s)) ≠ 0)
    (hs_nz2 : (((12 : K) * c₁ * (v₁ : K)) + ((12 : K) * c₁) + s) ≠ 0)
    (hs_nz3 : (((15 : K) * c₁ * s * (v₁ : K)) - ((6 : K) * c₁ * s * (v₂ : K)) + ((9 : K) * c₁ * s) - ((9 : K) * c₁ * (v₁ : K)) + ((9 : K) * c₁ * (v₂ : K)) + (s * s) + ((18 : K) * s)) ≠ 0)
    (hs_nz4 : (((2 : K) * s) + (3 : K)) ≠ 0)
    (hs_nz5 : (((4 : K) * c₁ * (v₁ : K)) + ((4 : K) * c₁) - ((3 : K) * s)) ≠ 0)
    (hs_nz6 : (((4 : K) * c₁ * (v₁ : K)) + ((4 : K) * c₁) - s) ≠ 0)
    (hs_nz7 : ((c₁ * s * (v₁ : K)) - ((2 : K) * c₁ * s * (v₂ : K)) - (c₁ * s) - ((3 : K) * c₁ * (v₁ : K)) + ((3 : K) * c₁ * (v₂ : K)) + ((6 : K) * s)) ≠ 0)
    (hs_nz8 : (s - (3 : K)) ≠ 0)
    (hs_nz9 : ((s * (v₁ : K)) - ((2 : K) * s * (v₂ : K)) - s - ((3 : K) * (v₁ : K)) + ((3 : K) * (v₂ : K))) ≠ 0) :
    XTCondQ (.XE (.TE 0)) 0 ((v₂) * 1 + (-v₂)) ⟨4, 0, [1]⟩ ⟨4, 0, [c₂ * ((((2 : K)) / (c₂)))]⟩ ∧
    XTCondQ (.XE (.TL)) (match (.XE (.TE 0) : XTMode) with | .XL => 0 | .XR => (v₂) * 1 + (-v₂) | .XE _ => 0) ((v₁ + 1) * 1 + (-v₁ - 1))
      (xtAddJ (.XE (.TE 0)) ⟨4, 0, [1]⟩ ⟨4, 0, [c₂ * ((((2 : K)) / (c₂)))]⟩) ⟨4, 1, [(3 : K)]⟩ ∧
    JPDivOK ⟨4, 0, [-((c₁) * ((((2 : K)) / (c₂))))]⟩ (xtAddJ (.XE (.TL)) (xtAddJ (.XE (.TE 0)) ⟨4, 0, [1]⟩ ⟨4, 0, [c₂ * ((((2 : K)) / (c₂)))]⟩) ⟨4, 1, [(3 : K)]⟩) ⟨3, 0, [(((-(2 : K) * c₁)) / ((3 : K) * c₂)), ((((2 : K) * c₁)) / ((3 : K) * c₂)), (((-(2 : K) * c₁)) / ((3 : K) * c₂))]⟩ ∧
    JPDivOK (jpMul ⟨4, 1, [(3 : K)]⟩ ⟨3, 0, [(((-(2 : K) * c₁)) / ((3 : K) * c₂)), ((((2 : K) * c₁)) / ((3 : K) * c₂)), (((-(2 : K) * c₁)) / ((3 : K) * c₂))]⟩) ⟨4, 0, [(((2 : K)) / (c₂))]⟩ ⟨3, 1, [(-c₁), c₁, (-c₁)]⟩ := by
  try generalize h__d4 : (((15 : K) * c₁ * s * (v₁ : K)) - ((6 : K) * c₁ * s * (v₂ : K)) + ((9 : K) * c₁ * s) - ((9 : K) * c₁ * (v₁ : K)) + ((9 : K) * c₁ * (v₂ : K)) + (s * s) + ((18 : K) * s)) = d__4 at *
  try generalize h__d8 : ((c₁ * s * (v₁ : K)) - ((2 : K) * c₁ * s * (v₂ : K)) - (c₁ * s) - ((3 : K) * c₁ * (v₁ : K)) + ((3 : K) * c₁ * (v₂ : K)) + ((6 : K) * s)) = d__8 at *
  try generalize h__d10 : ((s * (v₁ : K)) - ((2 : K) * s * (v₂ : K)) - s - ((3 : K) * (v₁ : K)) + ((3 : K) * (v₂ : K))) = d__10 at *
  try generalize h__d2 : (((12 : K) * c₁ * (v₁ : K)) + ((12 : K) * c₁) + ((7 : K) * s)) = d__2 at *
  try generalize h__d6 : (((4 : K) * c₁ * (v₁ : K)) + ((4 : K) * c₁) - ((3 : K) * s)) = d__6 at *
  try generalize h__d3 : (((12 : K) * c₁ * (v₁ : K)) + ((12 : K) * c₁) + s) = d__3 at *
  try generalize h__d7 : (((4 : K) * c₁ * (v₁ : K)) + ((4 : K) * c₁) - s) = d__7 at *
  try generalize h__d5 : (((2 : K) * s) + (3 : K)) = d__5 at *
  try generalize h__d1 : ((v₁ : K) - (v₂ : K)) = d__1 at *
  try generalize h__d9 : (s - (3 : K)) = d__9 at *
  refine ⟨⟨by b1_om, by b1_om, by b1_om, by b1_zto, by b1_nz_goal (by norm_num : (3 : K) ≠ 0)⟩, ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (by norm_num : (3 : K) ≠ 0)⟩,
    ⟨by b1_om, by b1_nz_goal (by norm_num : (3 : K) ≠ 0), by b1_om, by b1_om, by b1_eq⟩,
    ⟨by b1_om, by b1_nz_goal (div_ne_zero ((by norm_num : (2 : K) ≠ 0)) (hc2)), by b1_om, by b1_om, by b1_eq⟩⟩

set_option linter.unusedVariables false in
set_option maxHeartbeats 2400000 in
private theorem c1b_D1_Bp_L0_cond {K : Type u} [Field K] [CharZero K]
    (v₁ v₂ v₃ : ℤ) {c₁ c₂ s : K}
    (hc1 : c₁ ≠ 0) (hc2 : c₂ ≠ 0) (hs : s ≠ 0)
    (hv2 : 0 ≤ v₂)
    (hv3 : v₃ = v₁ + 1)
    (hneq : v₁ ≠ v₂)
    (hv_nz1 : ((v₁ : K) - (v₂ : K)) ≠ 0)
    (hs_nz1 : (((12 : K) * c₁ * (v₁ : K)) + ((12 : K) * c₁) + ((7 : K) * s)) ≠ 0)
    (hs_nz2 : (((12 : K) * c₁ * (v₁ : K)) + ((12 : K) * c₁) + s) ≠ 0)
    (hs_nz3 : (((15 : K) * c₁ * s * (v₁ : K)) - ((6 : K) * c₁ * s * (v₂ : K)) + ((9 : K) * c₁ * s) - ((9 : K) * c₁ * (v₁ : K)) + ((9 : K) * c₁ * (v₂ : K)) + (s * s) + ((18 : K) * s)) ≠ 0)
    (hs_nz4 : (((2 : K) * s) + (3 : K)) ≠ 0)
    (hs_nz5 : (((4 : K) * c₁ * (v₁ : K)) + ((4 : K) * c₁) - ((3 : K) * s)) ≠ 0)
    (hs_nz6 : (((4 : K) * c₁ * (v₁ : K)) + ((4 : K) * c₁) - s) ≠ 0)
    (hs_nz7 : ((c₁ * s * (v₁ : K)) - ((2 : K) * c₁ * s * (v₂ : K)) - (c₁ * s) - ((3 : K) * c₁ * (v₁ : K)) + ((3 : K) * c₁ * (v₂ : K)) + ((6 : K) * s)) ≠ 0)
    (hs_nz8 : (s - (3 : K)) ≠ 0)
    (hs_nz9 : ((s * (v₁ : K)) - ((2 : K) * s * (v₂ : K)) - s - ((3 : K) * (v₁ : K)) + ((3 : K) * (v₂ : K))) ≠ 0) :
    B1StepStgCond ⟨.XE (.TL), .XR, .XE (.TL), .XL, .XL, .XE (.TR), .XL, .XE (.TL), .XR, .XE (.TE 0), .XE (.TE 1), .XL, .XE (.TE 0), .XL, .XL, .XL⟩ (v₁) (v₂) (v₁ + 1) (c₁) c₂
      ⟨(-v₁ - 1), 0, (-v₂), (v₁ - v₂)⟩ ⟨(-v₁ - 1), 0, (-v₂), (v₁ - v₂)⟩ ⟨(-v₁ - 1), 0, (-v₂), (v₁ - v₂)⟩
      ⟨⟨4, 1, [(1 : K)]⟩, ⟨2, 1, [(((-c₁)) / ((2 : K))), ((c₁) / ((4 : K)))]⟩, ⟨4, 0, [(((1 : K)) / (c₂))]⟩, ⟨3, 0, [(((-c₁)) / ((2 : K) * c₂)), ((c₁) / ((4 : K) * c₂)), (((-c₁)) / ((8 : K) * c₂))]⟩⟩
      ⟨⟨4, 1, [(1 : K)]⟩, ⟨3, 1, [(((-c₁)) / ((3 : K))), ((c₁) / ((9 : K))), (((-c₁)) / ((27 : K)))]⟩, ⟨4, 0, [(((2 : K)) / (c₂))]⟩, ⟨3, 0, [(((-(2 : K) * c₁)) / ((3 : K) * c₂)), ((((2 : K) * c₁)) / ((9 : K) * c₂)), (((-(2 : K) * c₁)) / ((27 : K) * c₂))]⟩⟩
      ⟨⟨4, 1, [s]⟩, ⟨3, 1, [(((-c₁ * s)) / ((2 : K))), (((c₁ * s * s)) / ((4 : K))), (((-c₁ * s * s * s)) / ((8 : K)))]⟩, ⟨4, 0, [(((1 : K)) / (c₂))]⟩, ⟨3, 0, [(((-c₁)) / ((2 : K) * c₂)), (((c₁ * s)) / ((4 : K) * c₂)), (((-c₁ * s * s)) / ((8 : K) * c₂))]⟩⟩
      ⟨(-v₁ - 1), (-v₁ + v₃ - 1), (-v₂), (-v₂ + v₃ - 1)⟩ ⟨(-v₁ - 1), (v₂ + 1), (-2 * v₂ - 1), (v₁ - v₂)⟩ ⟨(-v₃), (v₁ - v₃ + 1), (-v₂), (v₁ - v₂)⟩
      ⟨⟨3, 1, [(((-c₁)) / ((2 : K) * c₂)), ((c₁) / ((4 : K) * c₂)), (((-c₁)) / ((8 : K) * c₂))]⟩,
       ⟨3, 1, [(((-(2 : K) * c₁)) / ((3 : K) * c₂)), ((((2 : K) * c₁)) / ((9 : K) * c₂)), (((-(2 : K) * c₁)) / ((27 : K) * c₂))]⟩,
       ⟨3, 1, [(((-c₁ * s)) / ((2 : K) * c₂)), (((c₁ * s * s)) / ((4 : K) * c₂)), (((-c₁ * s * s * s)) / ((8 : K) * c₂))]⟩,
       ⟨2, 2, [(1 : K)]⟩,
       ⟨2, 1, [((s) / (c₂)), (((-c₁ * s)) / (c₂))]⟩,
       ⟨3, 1, [(((-c₁)) / (c₂ * c₂)), (((c₁ * s)) / ((2 : K) * c₂ * c₂)), (((-c₁ * s * s)) / ((4 : K) * c₂ * c₂))]⟩,
       ⟨3, 0, [(((-c₁)) / ((2 : K) * c₂ * c₂)), ((((2 : K) * c₁ * c₁ + c₁)) / ((4 : K) * c₂ * c₂)), (((-(2 : K) * c₁ * c₁ * s - (2 : K) * c₁ * c₁ - c₁)) / ((8 : K) * c₂ * c₂))]⟩,
       ⟨3, 0, [(((c₁ * c₁)) / ((3 : K) * c₂ * c₂)), (((-(3 : K) * c₁ * c₁ * s - (2 : K) * c₁ * c₁)) / ((18 : K) * c₂ * c₂)), ((((9 : K) * c₁ * c₁ * s * s + (6 : K) * c₁ * c₁ * s + (4 : K) * c₁ * c₁)) / ((108 : K) * c₂ * c₂))]⟩,
       ⟨3, 3, [(((-c₁ * s)) / ((2 : K) * c₂)), (((c₁ * s)) / ((4 : K) * c₂)), (((-c₁ * s)) / ((8 : K) * c₂))]⟩,
       ⟨2, 1, [(((-c₁ * c₁ * c₁ * s)) / ((6 : K) * c₂ * c₂ * c₂)), ((((3 : K) * c₁ * c₁ * c₁ * s * s + (5 : K) * c₁ * c₁ * c₁ * s)) / ((36 : K) * c₂ * c₂ * c₂))]⟩,
       ⟨2, 2, [(((-c₁ * c₁ * c₁)) / ((6 : K) * c₂ * c₂)), ((((3 : K) * c₁ * c₁ * c₁ * s + (5 : K) * c₁ * c₁ * c₁)) / ((36 : K) * c₂ * c₂))]⟩,
       ⟨3, 3, [(((c₁ * c₁ * s)) / ((3 : K) * c₂)), (((-(3 : K) * c₁ * c₁ * s * s - (2 : K) * c₁ * c₁ * s)) / ((18 : K) * c₂)), ((((9 : K) * c₁ * c₁ * s * s * s + (6 : K) * c₁ * c₁ * s * s + (4 : K) * c₁ * c₁ * s)) / ((108 : K) * c₂))]⟩,
       ⟨3, 2, [(((-c₁ * c₁ * s)) / ((6 : K) * c₂)), (((-(6 : K) * c₁ * c₁ * c₁ * s + (5 : K) * c₁ * c₁ * s)) / ((36 : K) * c₂)), ((((18 : K) * c₁ * c₁ * c₁ * s * s + (30 : K) * c₁ * c₁ * c₁ * s - (19 : K) * c₁ * c₁ * s)) / ((216 : K) * c₂))]⟩,
       ⟨3, 3, [(((-c₁ * c₁ * c₁ * s)) / ((6 : K) * c₂ * c₂ * c₂)), ((((3 : K) * c₁ * c₁ * c₁ * s * s + (5 : K) * c₁ * c₁ * c₁ * s)) / ((36 : K) * c₂ * c₂ * c₂)), (((-(9 : K) * c₁ * c₁ * c₁ * s * s * s - (15 : K) * c₁ * c₁ * c₁ * s * s - (19 : K) * c₁ * c₁ * c₁ * s)) / ((216 : K) * c₂ * c₂ * c₂))]⟩,
       ⟨2, 2, [(((-c₁)) / ((2 : K))), ((c₁) / ((4 : K)))]⟩,
       ⟨2, 1, [(((-c₁ * s)) / ((2 : K) * c₂)), (((c₁ * s)) / ((4 : K) * c₂))]⟩,
       ⟨3, -1, [(((-c₂ * c₂)) / (c₁)), (((-(2 : K) * c₁ * c₂ * c₂ - c₂ * c₂ * s)) / ((2 : K) * c₁))]⟩,
       ⟨3, 0, [(((-(2 : K) * c₁)) / ((3 : K))), ((((3 : K) * c₁ * s - c₁)) / ((9 : K))), (((-(9 : K) * c₁ * s * s + (3 : K) * c₁ * s + (2 : K) * c₁)) / ((54 : K)))]⟩,
       ⟨2, 0, [(1 : K), (-c₁)]⟩,
       ⟨3, 0, [(1 : K), c₁, (((-c₁ * s)) / ((2 : K)))]⟩,
       ⟨3, 0, [(1 : K), (-c₁), (((c₁ * s)) / ((2 : K)))]⟩,
       ⟨2, 0, [c₁, (-(v₁ : K) * c₁ * c₁)]⟩,
       ⟨2, 0, [c₂, (-(v₂ : K) * c₁ * c₂)]⟩,
       ⟨1, 0, [(1 : K)]⟩,
       ⟨3, 0, [c₁, ((v₁ : K) * c₁ * c₁), ((((v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ - (v₁ : K) * c₁ * c₁ * c₁ - (v₁ : K) * c₁ * c₁ * s)) / ((2 : K)))]⟩,
       ⟨3, 0, [c₂, ((v₂ : K) * c₁ * c₂), ((((v₂ : K) * (v₂ : K) * c₁ * c₁ * c₂ - (v₂ : K) * c₁ * c₁ * c₂ - (v₂ : K) * c₁ * c₂ * s)) / ((2 : K)))]⟩,
       ⟨1, 0, [(1 : K)]⟩,
       ⟨3, 0, [c₁, (-(v₁ : K) * c₁ * c₁), ((((v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ - (v₁ : K) * c₁ * c₁ * c₁ + (v₁ : K) * c₁ * c₁ * s)) / ((2 : K)))]⟩,
       ⟨3, 0, [c₂, (-(v₂ : K) * c₁ * c₂), ((((v₂ : K) * (v₂ : K) * c₁ * c₁ * c₂ - (v₂ : K) * c₁ * c₁ * c₂ + (v₂ : K) * c₁ * c₂ * s)) / ((2 : K)))]⟩,
       ⟨2, 0, [(1 : K), (-(v₁ : K) * c₁ - c₁)]⟩,
       ⟨2, 1, [(((c₁ * s)) / (c₂)), (((-(v₁ : K) * c₁ * c₁ * s - c₁ * c₁ * s)) / (c₂))]⟩,
       ⟨2, 1, [s, (-(v₂ : K) * c₁ * s - c₁ * s + (1 : K))]⟩,
       ⟨2, 2, [(((c₁ * s * s)) / ((2 : K) * c₂)), (((-(2 : K) * (v₂ : K) * c₁ * c₁ * s * s - (2 : K) * c₁ * c₁ * s * s - c₁ * s * s + (2 : K) * c₁ * s)) / ((4 : K) * c₂))]⟩,
       ⟨3, 1, [(((-c₁ * c₁)) / (c₂ * c₂)), (((-(2 : K) * (v₁ : K) * c₁ * c₁ * c₁ + c₁ * c₁ * s)) / ((2 : K) * c₂ * c₂)), (((-(2 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ + (2 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ + (4 : K) * (v₁ : K) * c₁ * c₁ * c₁ * s - c₁ * c₁ * s * s)) / ((4 : K) * c₂ * c₂))]⟩,
       ⟨3, 1, [(((-c₁)) / (c₂)), (((-(2 : K) * (v₂ : K) * c₁ * c₁ + c₁ * s)) / ((2 : K) * c₂)), (((-(2 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ + (2 : K) * (v₂ : K) * c₁ * c₁ * c₁ + (4 : K) * (v₂ : K) * c₁ * c₁ * s - c₁ * s * s)) / ((4 : K) * c₂))]⟩,
       ⟨2, 0, [(((c₁ * c₁)) / ((3 : K) * c₂ * c₂)), (((-(6 : K) * (v₁ : K) * c₁ * c₁ * c₁ - (6 : K) * c₁ * c₁ * c₁ - (3 : K) * c₁ * c₁ * s - (2 : K) * c₁ * c₁)) / ((18 : K) * c₂ * c₂))]⟩,
       ⟨3, 0, [(((-c₁ * c₁ * c₁)) / ((6 : K) * c₂ * c₂ * c₂)), ((((6 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (6 : K) * c₁ * c₁ * c₁ * c₁ + (3 : K) * c₁ * c₁ * c₁ * s + (5 : K) * c₁ * c₁ * c₁)) / ((36 : K) * c₂ * c₂ * c₂)), (((-(18 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (18 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (36 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s - (30 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (36 : K) * c₁ * c₁ * c₁ * c₁ * s - (30 : K) * c₁ * c₁ * c₁ * c₁ - (9 : K) * c₁ * c₁ * c₁ * s * s - (15 : K) * c₁ * c₁ * c₁ * s - (19 : K) * c₁ * c₁ * c₁)) / ((216 : K) * c₂ * c₂ * c₂))]⟩,
       ⟨3, 0, [(((-c₁ * c₁)) / ((6 : K) * c₂ * c₂)), ((((18 : K) * (v₁ : K) * c₁ * c₁ * c₁ + (18 : K) * c₁ * c₁ * c₁ - (6 : K) * c₁ * c₁ * s + (5 : K) * c₁ * c₁)) / ((36 : K) * c₂ * c₂)), (((-(54 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ - (54 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ - (54 : K) * (v₁ : K) * c₁ * c₁ * c₁ * s - (54 : K) * (v₁ : K) * c₁ * c₁ * c₁ - (54 : K) * c₁ * c₁ * c₁ * s - (54 : K) * c₁ * c₁ * c₁ + (18 : K) * c₁ * c₁ * s * s + (12 : K) * c₁ * c₁ * s - (19 : K) * c₁ * c₁)) / ((216 : K) * c₂ * c₂))]⟩,
       ⟨2, 2, [(((-(4 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (4 : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (3 : K) * c₁ * c₁ * c₁ * c₁ * s)) / ((12 : K) * c₂ * c₂ * c₂ * c₂)), (((-(12 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (24 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (36 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s + (8 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (12 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (18 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s + (8 : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (18 : K) * c₁ * c₁ * c₁ * c₁ * s * s - (9 : K) * c₁ * c₁ * c₁ * c₁ * s)) / ((72 : K) * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨2, 2, [(((c₁ * c₁ * c₁ * c₁ * c₁ * s)) / ((6 : K) * c₂ * c₂ * c₂ * c₂ * c₂)), (((-(6 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s - (6 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (5 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s)) / ((36 : K) * c₂ * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨2, 3, [((((4 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s + (4 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s - c₁ * c₁ * c₁ * c₁ * c₁ * s * s)) / ((12 : K) * c₂ * c₂ * c₂ * c₂ * c₂)), (((-(12 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s - (24 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s - (18 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (8 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s - (12 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s - (12 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (24 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s - (24 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (8 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s + (6 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s - c₁ * c₁ * c₁ * c₁ * c₁ * s * s + (12 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s)) / ((72 : K) * c₂ * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨2, 3, [((((4 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s + (4 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s - (3 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s)) / ((24 : K) * c₂ * c₂ * c₂ * c₂ * c₂)), ((((6 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s + (12 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s - (18 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (10 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s - (6 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s - (9 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (10 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s + (9 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s + (9 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s)) / ((72 : K) * c₂ * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨2, 2, [(((c₁ * c₁ * c₁ * c₁ * s)) / ((6 : K) * c₂ * c₂ * c₂ * c₂)), (((-(6 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s + (6 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s - (6 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s - (6 : K) * c₁ * c₁ * c₁ * c₁ * s * s - (5 : K) * c₁ * c₁ * c₁ * c₁ * s)) / ((36 : K) * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨2, 2, [(((c₁ * c₁ * c₁ * c₁ * s)) / ((6 : K) * c₂ * c₂ * c₂ * c₂)), (((-(6 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s + (6 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s - (6 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s - (6 : K) * c₁ * c₁ * c₁ * c₁ * s * s - (5 : K) * c₁ * c₁ * c₁ * c₁ * s)) / ((36 : K) * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨2, 1, [(((-(4 : K) * (v₁ : K) * c₁ - (4 : K) * c₁ + s)) / ((2 : K))), ((((2 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ - (v₁ : K) * c₁ * s - (2 : K) * (v₁ : K) * c₁ + (2 : K) * (v₂ : K) * c₁ * c₁ + (2 : K) * (v₂ : K) * c₁ * s + c₁ * s - (2 : K) * c₁ + s - (2 : K))) / ((2 : K)))]⟩,
       ⟨2, 1, [(((-(4 : K) * (v₁ : K) * c₁ - (4 : K) * c₁ + (3 : K) * s)) / ((4 : K))), (((-(4 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ - (16 : K) * (v₁ : K) * c₁ * c₁ + (4 : K) * (v₁ : K) * c₁ * s + (4 : K) * (v₂ : K) * c₁ * c₁ - (8 : K) * c₁ * c₁ + (4 : K) * c₁ * s - s)) / ((8 : K)))]⟩,
       ⟨2, 0, [(((-c₂)) / (c₁)), ((v₁ : K) * c₂ - (v₂ : K) * c₂)]⟩,
       ⟨2, -1, [(((-(2 : K))) / ((((4 : K) * c₁ * (v₁ : K)) + ((4 : K) * c₁) - s))), (((-(4 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ + (2 : K) * (v₁ : K) * c₁ * s + (4 : K) * (v₁ : K) * c₁ - (4 : K) * (v₂ : K) * c₁ * c₁ - (4 : K) * (v₂ : K) * c₁ * s - (2 : K) * c₁ * s + (4 : K) * c₁ - (2 : K) * s + (4 : K))) / ((((4 : K) * c₁ * (v₁ : K)) + ((4 : K) * c₁) - s) * (((4 : K) * c₁ * (v₁ : K)) + ((4 : K) * c₁) - s)))]⟩,
       ⟨2, -1, [(((-(4 : K))) / ((((4 : K) * c₁ * (v₁ : K)) + ((4 : K) * c₁) - ((3 : K) * s)))), ((((8 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ + (32 : K) * (v₁ : K) * c₁ * c₁ - (8 : K) * (v₁ : K) * c₁ * s - (8 : K) * (v₂ : K) * c₁ * c₁ + (16 : K) * c₁ * c₁ - (8 : K) * c₁ * s + (2 : K) * s)) / ((((4 : K) * c₁ * (v₁ : K)) + ((4 : K) * c₁) - ((3 : K) * s)) * (((4 : K) * c₁ * (v₁ : K)) + ((4 : K) * c₁) - ((3 : K) * s))))]⟩,
       ⟨2, 0, [(((-c₁)) / (c₂)), (((-(v₁ : K) * c₁ * c₁ + (v₂ : K) * c₁ * c₁)) / (c₂))]⟩,
       ⟨⟨2, 1, [(((-(2 : K))) / ((((4 : K) * c₁ * (v₁ : K)) + ((4 : K) * c₁) - s))), (((-(4 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ + (2 : K) * (v₁ : K) * c₁ * s + (4 : K) * (v₁ : K) * c₁ - (4 : K) * (v₂ : K) * c₁ * c₁ - (4 : K) * (v₂ : K) * c₁ * s - (2 : K) * c₁ * s + (4 : K) * c₁ - (2 : K) * s + (4 : K))) / ((((4 : K) * c₁ * (v₁ : K)) + ((4 : K) * c₁) - s) * (((4 : K) * c₁ * (v₁ : K)) + ((4 : K) * c₁) - s)))]⟩, ⟨2, 1, [((((2 : K) * c₁)) / ((((4 : K) * c₁ * (v₁ : K)) + ((4 : K) * c₁) - ((3 : K) * s)))), (((-(4 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ - (16 : K) * (v₁ : K) * c₁ * c₁ * c₁ + (4 : K) * (v₁ : K) * c₁ * c₁ * s - (4 : K) * (v₁ : K) * c₁ * c₁ + (4 : K) * (v₂ : K) * c₁ * c₁ * c₁ - (8 : K) * c₁ * c₁ * c₁ + (4 : K) * c₁ * c₁ * s - (4 : K) * c₁ * c₁ + (2 : K) * c₁ * s)) / ((((4 : K) * c₁ * (v₁ : K)) + ((4 : K) * c₁) - ((3 : K) * s)) * (((4 : K) * c₁ * (v₁ : K)) + ((4 : K) * c₁) - ((3 : K) * s))))]⟩, ⟨2, 0, [(((-(2 : K) * s)) / (c₂ * (((4 : K) * c₁ * (v₁ : K)) + ((4 : K) * c₁) - s))), (((-(4 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * s + (8 : K) * (v₁ : K) * c₁ * c₁ * s + (2 : K) * (v₁ : K) * c₁ * s * s + (4 : K) * (v₁ : K) * c₁ * s - (4 : K) * (v₂ : K) * c₁ * c₁ * s - (4 : K) * (v₂ : K) * c₁ * s * s + (8 : K) * c₁ * c₁ * s - (4 : K) * c₁ * s * s + (4 : K) * c₁ * s - (2 : K) * s * s + (4 : K) * s)) / (c₂ * (((4 : K) * c₁ * (v₁ : K)) + ((4 : K) * c₁) - s) * (((4 : K) * c₁ * (v₁ : K)) + ((4 : K) * c₁) - s)))]⟩, ⟨2, 0, [((((2 : K) * c₁ * s)) / (c₂ * (((4 : K) * c₁ * (v₁ : K)) + ((4 : K) * c₁) - ((3 : K) * s)))), (((-(4 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * s - (16 : K) * (v₁ : K) * c₁ * c₁ * c₁ * s + (4 : K) * (v₁ : K) * c₁ * c₁ * s * s - (4 : K) * (v₁ : K) * c₁ * c₁ * s + (4 : K) * (v₂ : K) * c₁ * c₁ * c₁ * s - (8 : K) * c₁ * c₁ * c₁ * s + (4 : K) * c₁ * c₁ * s * s - (4 : K) * c₁ * c₁ * s + (2 : K) * c₁ * s * s)) / (c₂ * (((4 : K) * c₁ * (v₁ : K)) + ((4 : K) * c₁) - ((3 : K) * s)) * (((4 : K) * c₁ * (v₁ : K)) + ((4 : K) * c₁) - ((3 : K) * s))))]⟩⟩,
       ⟨⟨2, 1, [(((-(4 : K) * (v₁ : K) * c₁ - (4 : K) * c₁ + s)) / ((2 : K))), ((((2 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ - (v₁ : K) * c₁ * s - (2 : K) * (v₁ : K) * c₁ + (2 : K) * (v₂ : K) * c₁ * c₁ + (2 : K) * (v₂ : K) * c₁ * s + c₁ * s - (2 : K) * c₁ + s - (2 : K))) / ((2 : K)))]⟩, ⟨1, 0, [(((-(4 : K) * (v₁ : K) * c₁ * c₂ - (4 : K) * c₁ * c₂ + c₂ * s)) / ((2 : K)))]⟩, ⟨1, 1, [(((-c₁)) / (c₂ * c₂))]⟩, ⟨2, 0, [(((-c₁)) / (c₂)), (((-(v₁ : K) * c₁ * c₁ + (v₂ : K) * c₁ * c₁)) / (c₂))]⟩⟩,
       ⟨⟨1, 1, [(((-(4 : K) * (v₁ : K) * c₁ - (4 : K) * c₁ + (3 : K) * s)) / ((4 : K)))]⟩, ⟨1, 1, [((((4 : K) * (v₁ : K) * c₁ * c₁ + (4 : K) * c₁ * c₁ - (3 : K) * c₁ * s)) / ((6 : K)))]⟩, ⟨1, 0, [(((1 : K)) / ((2 : K) * c₂))]⟩, ⟨1, 0, [(((-c₁)) / ((3 : K) * c₂))]⟩⟩⟩ := by
  dsimp (config := { zeta := true, beta := true, iota := true, proj := true }) only [B1StepStgCond]
  try generalize h__d4 : (((15 : K) * c₁ * s * (v₁ : K)) - ((6 : K) * c₁ * s * (v₂ : K)) + ((9 : K) * c₁ * s) - ((9 : K) * c₁ * (v₁ : K)) + ((9 : K) * c₁ * (v₂ : K)) + (s * s) + ((18 : K) * s)) = d__4 at *
  try generalize h__d8 : ((c₁ * s * (v₁ : K)) - ((2 : K) * c₁ * s * (v₂ : K)) - (c₁ * s) - ((3 : K) * c₁ * (v₁ : K)) + ((3 : K) * c₁ * (v₂ : K)) + ((6 : K) * s)) = d__8 at *
  try generalize h__d10 : ((s * (v₁ : K)) - ((2 : K) * s * (v₂ : K)) - s - ((3 : K) * (v₁ : K)) + ((3 : K) * (v₂ : K))) = d__10 at *
  try generalize h__d2 : (((12 : K) * c₁ * (v₁ : K)) + ((12 : K) * c₁) + ((7 : K) * s)) = d__2 at *
  try generalize h__d6 : (((4 : K) * c₁ * (v₁ : K)) + ((4 : K) * c₁) - ((3 : K) * s)) = d__6 at *
  try generalize h__d3 : (((12 : K) * c₁ * (v₁ : K)) + ((12 : K) * c₁) + s) = d__3 at *
  try generalize h__d7 : (((4 : K) * c₁ * (v₁ : K)) + ((4 : K) * c₁) - s) = d__7 at *
  try generalize h__d5 : (((2 : K) * s) + (3 : K)) = d__5 at *
  try generalize h__d1 : ((v₁ : K) - (v₂ : K)) = d__1 at *
  try generalize h__d9 : (s - (3 : K)) = d__9 at *
  refine ⟨⟨by omega, by omega, by omega, by omega, by omega, by omega,
      by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
      by omega, by omega, by omega, by omega⟩,
     ⟨by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero (hs) (hc2))⟩, by b1_jp,
      (by b1_om), by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero ((by norm_num : (-1 : K) ≠ 0)) hc1) (mul_ne_zero (mul_ne_zero ((by norm_num : (2 : K) ≠ 0)) hc2) hc2))⟩, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-1 : K) ≠ 0)) hs) hc1) hc1) (mul_ne_zero ((by norm_num : (6 : K) ≠ 0)) hc2))⟩, by b1_jp,
      (by b1_om), by b1_jp⟩,
     ⟨⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-1 : K) ≠ 0)) hs) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (6 : K) ≠ 0)) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-1 : K) ≠ 0)) hs) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (6 : K) ≠ 0)) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-1 : K) ≠ 0)) hs) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (6 : K) ≠ 0)) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-1 : K) ≠ 0)) hc1) hs) (mul_ne_zero ((by norm_num : (2 : K) ≠ 0)) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-1 : K) ≠ 0)) hc1) hs) (mul_ne_zero ((by norm_num : (2 : K) ≠ 0)) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      by b1_jp,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (hc1) hc1) (mul_ne_zero (mul_ne_zero ((by norm_num : (3 : K) ≠ 0)) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩⟩,
     ⟨by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev⟩,
     ⟨by b1_jp, ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal hs⟩, by b1_jp, by b1_jp,
      by b1_jp, (by b1_om), by b1_jp,
      by b1_jp, by b1_jp, ⟨by b1_om, by b1_om, by b1_om, by b1_zto, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-1 : K) ≠ 0)) hc1) hc1) (mul_ne_zero (mul_ne_zero ((by norm_num : (6 : K) ≠ 0)) hc2) hc2))⟩, by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_zto, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-1 : K) ≠ 0)) hc1) hc1) hc1) hc1) hs_nz5) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (12 : K) ≠ 0)) hc2) hc2) hc2) hc2))⟩, by b1_jp,
      (by b1_om), by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_zto, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hs) hc1) hc1) hc1) hc1) hc1) hs_nz6) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (12 : K) ≠ 0)) hc2) hc2) hc2) hc2) hc2))⟩, by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp⟩,
     ⟨⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-1 : K) ≠ 0)) hs) hc1) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (6 : K) ≠ 0)) hc2) hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-1 : K) ≠ 0)) hs) hc1) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (6 : K) ≠ 0)) hc2) hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-1 : K) ≠ 0)) hs) hc1) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (6 : K) ≠ 0)) hc2) hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero ((by norm_num : (-1 : K) ≠ 0)) hs_nz6) ((by norm_num : (2 : K) ≠ 0))), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero ((by norm_num : (-1 : K) ≠ 0)) hs_nz5) ((by norm_num : (4 : K) ≠ 0))), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero ((by norm_num : (-1 : K) ≠ 0)) hc2) (hc1)), by b1_om, by b1_om, by b1_eq⟩,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp⟩⟩

set_option linter.unusedVariables false in
set_option maxHeartbeats 2400000 in
private theorem c1b_D1_Bp_L1_cond {K : Type u} [Field K] [CharZero K]
    (v₁ v₂ v₃ : ℤ) {c₁ c₂ s : K}
    (hc1 : c₁ ≠ 0) (hc2 : c₂ ≠ 0) (hs : s ≠ 0)
    (hv2 : 0 ≤ v₂)
    (hv3 : v₃ = v₁ + 1)
    (hneq : v₁ ≠ v₂)
    (hv_nz1 : ((v₁ : K) - (v₂ : K)) ≠ 0)
    (hs_nz1 : (((12 : K) * c₁ * (v₁ : K)) + ((12 : K) * c₁) + ((7 : K) * s)) ≠ 0)
    (hs_nz2 : (((12 : K) * c₁ * (v₁ : K)) + ((12 : K) * c₁) + s) ≠ 0)
    (hs_nz3 : (((15 : K) * c₁ * s * (v₁ : K)) - ((6 : K) * c₁ * s * (v₂ : K)) + ((9 : K) * c₁ * s) - ((9 : K) * c₁ * (v₁ : K)) + ((9 : K) * c₁ * (v₂ : K)) + (s * s) + ((18 : K) * s)) ≠ 0)
    (hs_nz4 : (((2 : K) * s) + (3 : K)) ≠ 0)
    (hs_nz5 : (((4 : K) * c₁ * (v₁ : K)) + ((4 : K) * c₁) - ((3 : K) * s)) ≠ 0)
    (hs_nz6 : (((4 : K) * c₁ * (v₁ : K)) + ((4 : K) * c₁) - s) ≠ 0)
    (hs_nz7 : ((c₁ * s * (v₁ : K)) - ((2 : K) * c₁ * s * (v₂ : K)) - (c₁ * s) - ((3 : K) * c₁ * (v₁ : K)) + ((3 : K) * c₁ * (v₂ : K)) + ((6 : K) * s)) ≠ 0)
    (hs_nz8 : (s - (3 : K)) ≠ 0)
    (hs_nz9 : ((s * (v₁ : K)) - ((2 : K) * s * (v₂ : K)) - s - ((3 : K) * (v₁ : K)) + ((3 : K) * (v₂ : K))) ≠ 0) :
    B1StepStgCond ⟨.XE (.TL), .XR, .XE (.TL), .XL, .XL, .XE (.TR), .XL, .XE (.TL), .XR, .XE (.TE 0), .XE (.TE 0), .XL, .XE (.TR), .XL, .XL, .XL⟩ (v₁) (v₂) (v₁ + 1) (c₁) c₂
      ⟨(-v₁ - 1), (-v₁ + v₃ - 1), (-v₂), (-v₂ + v₃ - 1)⟩ ⟨(-v₁ - 1), 0, (-v₂), (v₁ - v₂)⟩ ⟨(-v₁ - 1), 0, (-v₂), (v₁ - v₂)⟩
      ⟨⟨2, 1, [(((-(2 : K))) / ((((4 : K) * c₁ * (v₁ : K)) + ((4 : K) * c₁) - s))), (((-(4 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ + (2 : K) * (v₁ : K) * c₁ * s + (4 : K) * (v₁ : K) * c₁ - (4 : K) * (v₂ : K) * c₁ * c₁ - (4 : K) * (v₂ : K) * c₁ * s - (2 : K) * c₁ * s + (4 : K) * c₁ - (2 : K) * s + (4 : K))) / ((((4 : K) * c₁ * (v₁ : K)) + ((4 : K) * c₁) - s) * (((4 : K) * c₁ * (v₁ : K)) + ((4 : K) * c₁) - s)))]⟩, ⟨2, 1, [((((2 : K) * c₁)) / ((((4 : K) * c₁ * (v₁ : K)) + ((4 : K) * c₁) - ((3 : K) * s)))), (((-(4 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ - (16 : K) * (v₁ : K) * c₁ * c₁ * c₁ + (4 : K) * (v₁ : K) * c₁ * c₁ * s - (4 : K) * (v₁ : K) * c₁ * c₁ + (4 : K) * (v₂ : K) * c₁ * c₁ * c₁ - (8 : K) * c₁ * c₁ * c₁ + (4 : K) * c₁ * c₁ * s - (4 : K) * c₁ * c₁ + (2 : K) * c₁ * s)) / ((((4 : K) * c₁ * (v₁ : K)) + ((4 : K) * c₁) - ((3 : K) * s)) * (((4 : K) * c₁ * (v₁ : K)) + ((4 : K) * c₁) - ((3 : K) * s))))]⟩, ⟨2, 0, [(((-(2 : K) * s)) / (c₂ * (((4 : K) * c₁ * (v₁ : K)) + ((4 : K) * c₁) - s))), (((-(4 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * s + (8 : K) * (v₁ : K) * c₁ * c₁ * s + (2 : K) * (v₁ : K) * c₁ * s * s + (4 : K) * (v₁ : K) * c₁ * s - (4 : K) * (v₂ : K) * c₁ * c₁ * s - (4 : K) * (v₂ : K) * c₁ * s * s + (8 : K) * c₁ * c₁ * s - (4 : K) * c₁ * s * s + (4 : K) * c₁ * s - (2 : K) * s * s + (4 : K) * s)) / (c₂ * (((4 : K) * c₁ * (v₁ : K)) + ((4 : K) * c₁) - s) * (((4 : K) * c₁ * (v₁ : K)) + ((4 : K) * c₁) - s)))]⟩, ⟨2, 0, [((((2 : K) * c₁ * s)) / (c₂ * (((4 : K) * c₁ * (v₁ : K)) + ((4 : K) * c₁) - ((3 : K) * s)))), (((-(4 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * s - (16 : K) * (v₁ : K) * c₁ * c₁ * c₁ * s + (4 : K) * (v₁ : K) * c₁ * c₁ * s * s - (4 : K) * (v₁ : K) * c₁ * c₁ * s + (4 : K) * (v₂ : K) * c₁ * c₁ * c₁ * s - (8 : K) * c₁ * c₁ * c₁ * s + (4 : K) * c₁ * c₁ * s * s - (4 : K) * c₁ * c₁ * s + (2 : K) * c₁ * s * s)) / (c₂ * (((4 : K) * c₁ * (v₁ : K)) + ((4 : K) * c₁) - ((3 : K) * s)) * (((4 : K) * c₁ * (v₁ : K)) + ((4 : K) * c₁) - ((3 : K) * s))))]⟩⟩
      ⟨⟨4, 1, [(1 : K)]⟩, ⟨3, 1, [(((-c₁)) / ((4 : K))), ((c₁) / ((16 : K))), (((-c₁)) / ((64 : K)))]⟩, ⟨4, 0, [(((3 : K)) / (c₂))]⟩, ⟨3, 0, [(((-(3 : K) * c₁)) / ((4 : K) * c₂)), ((((3 : K) * c₁)) / ((16 : K) * c₂)), (((-(3 : K) * c₁)) / ((64 : K) * c₂))]⟩⟩
      ⟨⟨4, 1, [(3 : K)]⟩, ⟨3, 1, [(((-(3 : K) * c₁)) / ((2 : K))), ((((9 : K) * c₁)) / ((4 : K))), (((-(27 : K) * c₁)) / ((8 : K)))]⟩, ⟨4, 0, [(((1 : K)) / (c₂))]⟩, ⟨3, 0, [(((-c₁)) / ((2 : K) * c₂)), ((((3 : K) * c₁)) / ((4 : K) * c₂)), (((-(9 : K) * c₁)) / ((8 : K) * c₂))]⟩⟩
      ⟨(-v₁ - 1), (-v₁ + v₃ - 1), (-v₂), (-v₂ + v₃ - 1)⟩ ⟨(-v₁ - 1), (v₂ + 1), (-2 * v₂ - 1), (v₁ - v₂)⟩ ⟨(-v₁ - 1), (v₁ - v₃ + 1), (-v₁ - v₂ + v₃ - 1), (v₁ - v₂)⟩
      ⟨⟨2, 1, [(((-(4 : K) * c₁ * s)) / (c₂ * (((4 : K) * c₁ * (v₁ : K)) + ((4 : K) * c₁) - s) * (((4 : K) * c₁ * (v₁ : K)) + ((4 : K) * c₁) - ((3 : K) * s)))), ((((128 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * s + (64 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * s - (64 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s - (32 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * s * s + (192 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * s - (96 : K) * (v₁ : K) * c₁ * c₁ * c₁ * s * s + (128 : K) * (v₁ : K) * c₁ * c₁ * c₁ * s - (4 : K) * (v₁ : K) * c₁ * c₁ * s * s * s - (64 : K) * (v₁ : K) * c₁ * c₁ * s * s + (32 : K) * (v₁ : K) * c₁ * c₁ * s - (64 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s + (24 : K) * (v₂ : K) * c₁ * c₁ * s * s * s + (64 : K) * c₁ * c₁ * c₁ * c₁ * s - (64 : K) * c₁ * c₁ * c₁ * s * s + (64 : K) * c₁ * c₁ * c₁ * s + (20 : K) * c₁ * c₁ * s * s * s - (64 : K) * c₁ * c₁ * s * s + (32 : K) * c₁ * c₁ * s + (16 : K) * c₁ * s * s * s - (24 : K) * c₁ * s * s)) / (c₂ * (((4 : K) * c₁ * (v₁ : K)) + ((4 : K) * c₁) - s) * (((4 : K) * c₁ * (v₁ : K)) + ((4 : K) * c₁) - s) * (((4 : K) * c₁ * (v₁ : K)) + ((4 : K) * c₁) - ((3 : K) * s)) * (((4 : K) * c₁ * (v₁ : K)) + ((4 : K) * c₁) - ((3 : K) * s))))]⟩,
       ⟨2, 1, [(((-(3 : K) * c₁)) / ((4 : K) * c₂)), ((((3 : K) * c₁)) / ((16 : K) * c₂))]⟩,
       ⟨2, 1, [(((-(3 : K) * c₁)) / ((2 : K) * c₂)), ((((9 : K) * c₁)) / ((4 : K) * c₂))]⟩,
       ⟨2, 2, [(((-(2 : K))) / ((((4 : K) * c₁ * (v₁ : K)) + ((4 : K) * c₁) - s))), (((-(4 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ + (2 : K) * (v₁ : K) * c₁ * s + (4 : K) * (v₁ : K) * c₁ - (4 : K) * (v₂ : K) * c₁ * c₁ - (4 : K) * (v₂ : K) * c₁ * s - (2 : K) * c₁ * s + (4 : K) * c₁ - (2 : K) * s + (4 : K))) / ((((4 : K) * c₁ * (v₁ : K)) + ((4 : K) * c₁) - s) * (((4 : K) * c₁ * (v₁ : K)) + ((4 : K) * c₁) - s)))]⟩,
       ⟨2, 1, [(((-(6 : K) * s)) / (c₂ * (((4 : K) * c₁ * (v₁ : K)) + ((4 : K) * c₁) - s))), (((-(12 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * s + (24 : K) * (v₁ : K) * c₁ * c₁ * s + (36 : K) * (v₁ : K) * c₁ * c₁ + (6 : K) * (v₁ : K) * c₁ * s * s + (12 : K) * (v₁ : K) * c₁ * s - (12 : K) * (v₂ : K) * c₁ * c₁ * s - (12 : K) * (v₂ : K) * c₁ * s * s + (24 : K) * c₁ * c₁ * s + (36 : K) * c₁ * c₁ - (12 : K) * c₁ * s * s + (3 : K) * c₁ * s - (6 : K) * s * s + (12 : K) * s)) / (c₂ * (((4 : K) * c₁ * (v₁ : K)) + ((4 : K) * c₁) - s) * (((4 : K) * c₁ * (v₁ : K)) + ((4 : K) * c₁) - s)))]⟩,
       ⟨2, 1, [((((3 : K) * c₁)) / (c₂ * c₂ * (((4 : K) * c₁ * (v₁ : K)) + ((4 : K) * c₁) - s))), ((((12 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ - (6 : K) * (v₁ : K) * c₁ * c₁ * s - (48 : K) * (v₁ : K) * c₁ * c₁ + (12 : K) * (v₂ : K) * c₁ * c₁ * c₁ + (12 : K) * (v₂ : K) * c₁ * c₁ * s + (6 : K) * c₁ * c₁ * s - (48 : K) * c₁ * c₁ + (15 : K) * c₁ * s - (12 : K) * c₁)) / ((2 : K) * c₂ * c₂ * (((4 : K) * c₁ * (v₁ : K)) + ((4 : K) * c₁) - s) * (((4 : K) * c₁ * (v₁ : K)) + ((4 : K) * c₁) - s)))]⟩,
       ⟨2, 0, [((((2 : K) * c₁ * s)) / (c₂ * c₂ * (((4 : K) * c₁ * (v₁ : K)) + ((4 : K) * c₁) - ((3 : K) * s)))), (((-(4 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * s - (16 : K) * (v₁ : K) * c₁ * c₁ * c₁ * s - (12 : K) * (v₁ : K) * c₁ * c₁ * c₁ + (4 : K) * (v₁ : K) * c₁ * c₁ * s * s - (4 : K) * (v₁ : K) * c₁ * c₁ * s + (4 : K) * (v₂ : K) * c₁ * c₁ * c₁ * s - (8 : K) * c₁ * c₁ * c₁ * s - (12 : K) * c₁ * c₁ * c₁ + (4 : K) * c₁ * c₁ * s * s + (5 : K) * c₁ * c₁ * s + (2 : K) * c₁ * s * s)) / (c₂ * c₂ * (((4 : K) * c₁ * (v₁ : K)) + ((4 : K) * c₁) - ((3 : K) * s)) * (((4 : K) * c₁ * (v₁ : K)) + ((4 : K) * c₁) - ((3 : K) * s))))]⟩,
       ⟨2, 0, [((((3 : K) * c₁ * c₁)) / ((8 : K) * c₂ * c₂)), (((-(21 : K) * c₁ * c₁)) / ((32 : K) * c₂ * c₂))]⟩,
       ⟨2, 3, [(((-(12 : K) * c₁ * s)) / (c₂ * (((4 : K) * c₁ * (v₁ : K)) + ((4 : K) * c₁) - s) * (((4 : K) * c₁ * (v₁ : K)) + ((4 : K) * c₁) - ((3 : K) * s)))), ((((384 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * s + (192 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * s - (192 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s - (96 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * s * s + (576 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * s - (288 : K) * (v₁ : K) * c₁ * c₁ * c₁ * s * s + (384 : K) * (v₁ : K) * c₁ * c₁ * c₁ * s - (12 : K) * (v₁ : K) * c₁ * c₁ * s * s * s - (192 : K) * (v₁ : K) * c₁ * c₁ * s * s + (96 : K) * (v₁ : K) * c₁ * c₁ * s - (192 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s + (72 : K) * (v₂ : K) * c₁ * c₁ * s * s * s + (192 : K) * c₁ * c₁ * c₁ * c₁ * s - (192 : K) * c₁ * c₁ * c₁ * s * s + (192 : K) * c₁ * c₁ * c₁ * s + (60 : K) * c₁ * c₁ * s * s * s - (192 : K) * c₁ * c₁ * s * s + (96 : K) * c₁ * c₁ * s + (48 : K) * c₁ * s * s * s - (72 : K) * c₁ * s * s)) / (c₂ * (((4 : K) * c₁ * (v₁ : K)) + ((4 : K) * c₁) - s) * (((4 : K) * c₁ * (v₁ : K)) + ((4 : K) * c₁) - s) * (((4 : K) * c₁ * (v₁ : K)) + ((4 : K) * c₁) - ((3 : K) * s)) * (((4 : K) * c₁ * (v₁ : K)) + ((4 : K) * c₁) - ((3 : K) * s))))]⟩,
       ⟨2, 1, [((((9 : K) * c₁ * c₁ * c₁ * s)) / ((4 : K) * c₂ * c₂ * c₂ * (((4 : K) * c₁ * (v₁ : K)) + ((4 : K) * c₁) - ((3 : K) * s)))), (((-(72 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s - (288 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s + (72 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * s * s - (324 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * s + (72 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s - (144 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s + (72 : K) * c₁ * c₁ * c₁ * c₁ * s * s - (324 : K) * c₁ * c₁ * c₁ * c₁ * s + (225 : K) * c₁ * c₁ * c₁ * s * s)) / ((16 : K) * c₂ * c₂ * c₂ * (((4 : K) * c₁ * (v₁ : K)) + ((4 : K) * c₁) - ((3 : K) * s)) * (((4 : K) * c₁ * (v₁ : K)) + ((4 : K) * c₁) - ((3 : K) * s))))]⟩,
       ⟨2, 2, [((((3 : K) * c₁ * c₁ * c₁)) / ((4 : K) * c₂ * c₂ * (((4 : K) * c₁ * (v₁ : K)) + ((4 : K) * c₁) - ((3 : K) * s)))), (((-(24 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (96 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (24 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * s - (108 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ + (24 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (48 : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (24 : K) * c₁ * c₁ * c₁ * c₁ * s - (108 : K) * c₁ * c₁ * c₁ * c₁ + (75 : K) * c₁ * c₁ * c₁ * s)) / ((16 : K) * c₂ * c₂ * (((4 : K) * c₁ * (v₁ : K)) + ((4 : K) * c₁) - ((3 : K) * s)) * (((4 : K) * c₁ * (v₁ : K)) + ((4 : K) * c₁) - ((3 : K) * s))))]⟩,
       ⟨2, 3, [(((-(9 : K) * c₁ * c₁)) / ((4 : K) * c₂ * (((4 : K) * c₁ * (v₁ : K)) + ((4 : K) * c₁) - s))), (((-(72 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ + (36 : K) * (v₁ : K) * c₁ * c₁ * c₁ * s + (324 : K) * (v₁ : K) * c₁ * c₁ * c₁ - (72 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (72 : K) * (v₂ : K) * c₁ * c₁ * c₁ * s - (36 : K) * c₁ * c₁ * c₁ * s + (324 : K) * c₁ * c₁ * c₁ - (99 : K) * c₁ * c₁ * s + (72 : K) * c₁ * c₁)) / ((16 : K) * c₂ * (((4 : K) * c₁ * (v₁ : K)) + ((4 : K) * c₁) - s) * (((4 : K) * c₁ * (v₁ : K)) + ((4 : K) * c₁) - s)))]⟩,
       ⟨2, 2, [((((3 : K) * c₁ * c₁ * s)) / ((2 : K) * c₂ * (((4 : K) * c₁ * (v₁ : K)) + ((4 : K) * c₁) - ((3 : K) * s)))), (((-(24 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * s - (96 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * s + (72 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ + (24 : K) * (v₁ : K) * c₁ * c₁ * c₁ * s * s - (36 : K) * (v₁ : K) * c₁ * c₁ * c₁ * s + (24 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s - (48 : K) * c₁ * c₁ * c₁ * c₁ * s + (72 : K) * c₁ * c₁ * c₁ * c₁ + (24 : K) * c₁ * c₁ * c₁ * s * s - (90 : K) * c₁ * c₁ * c₁ * s + (21 : K) * c₁ * c₁ * s * s)) / ((8 : K) * c₂ * (((4 : K) * c₁ * (v₁ : K)) + ((4 : K) * c₁) - ((3 : K) * s)) * (((4 : K) * c₁ * (v₁ : K)) + ((4 : K) * c₁) - ((3 : K) * s))))]⟩,
       ⟨2, 3, [(((-(9 : K) * c₁ * c₁ * c₁ * s)) / ((2 : K) * c₂ * c₂ * c₂ * (((4 : K) * c₁ * (v₁ : K)) + ((4 : K) * c₁) - s) * (((4 : K) * c₁ * (v₁ : K)) + ((4 : K) * c₁) - ((3 : K) * s)))), ((((1152 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s + (1584 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s - (576 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s - (288 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s + (1728 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s - (864 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s + (3168 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s - (36 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * s * s * s - (1584 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * s * s + (288 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * s - (576 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s + (216 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s * s * s + (576 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s - (576 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s + (1584 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s + (180 : K) * c₁ * c₁ * c₁ * c₁ * s * s * s - (1584 : K) * c₁ * c₁ * c₁ * c₁ * s * s + (288 : K) * c₁ * c₁ * c₁ * c₁ * s + (333 : K) * c₁ * c₁ * c₁ * s * s * s - (216 : K) * c₁ * c₁ * c₁ * s * s)) / ((8 : K) * c₂ * c₂ * c₂ * (((4 : K) * c₁ * (v₁ : K)) + ((4 : K) * c₁) - s) * (((4 : K) * c₁ * (v₁ : K)) + ((4 : K) * c₁) - s) * (((4 : K) * c₁ * (v₁ : K)) + ((4 : K) * c₁) - ((3 : K) * s)) * (((4 : K) * c₁ * (v₁ : K)) + ((4 : K) * c₁) - ((3 : K) * s))))]⟩,
       ⟨2, 2, [((((2 : K) * c₁)) / ((((4 : K) * c₁ * (v₁ : K)) + ((4 : K) * c₁) - ((3 : K) * s)))), (((-(4 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ - (16 : K) * (v₁ : K) * c₁ * c₁ * c₁ + (4 : K) * (v₁ : K) * c₁ * c₁ * s - (4 : K) * (v₁ : K) * c₁ * c₁ + (4 : K) * (v₂ : K) * c₁ * c₁ * c₁ - (8 : K) * c₁ * c₁ * c₁ + (4 : K) * c₁ * c₁ * s - (4 : K) * c₁ * c₁ + (2 : K) * c₁ * s)) / ((((4 : K) * c₁ * (v₁ : K)) + ((4 : K) * c₁) - ((3 : K) * s)) * (((4 : K) * c₁ * (v₁ : K)) + ((4 : K) * c₁) - ((3 : K) * s))))]⟩,
       ⟨2, 1, [((((6 : K) * c₁ * s)) / (c₂ * (((4 : K) * c₁ * (v₁ : K)) + ((4 : K) * c₁) - ((3 : K) * s)))), (((-(12 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * s - (48 : K) * (v₁ : K) * c₁ * c₁ * c₁ * s + (12 : K) * (v₁ : K) * c₁ * c₁ * s * s - (12 : K) * (v₁ : K) * c₁ * c₁ * s + (12 : K) * (v₂ : K) * c₁ * c₁ * c₁ * s - (24 : K) * c₁ * c₁ * c₁ * s + (12 : K) * c₁ * c₁ * s * s - (12 : K) * c₁ * c₁ * s + (6 : K) * c₁ * s * s)) / (c₂ * (((4 : K) * c₁ * (v₁ : K)) + ((4 : K) * c₁) - ((3 : K) * s)) * (((4 : K) * c₁ * (v₁ : K)) + ((4 : K) * c₁) - ((3 : K) * s))))]⟩,
       ⟨2, -1, [((((4 : K) * (v₁ : K) * c₁ * c₂ * c₂ + (4 : K) * c₁ * c₂ * c₂ - c₂ * c₂ * s)) / ((3 : K) * c₁)), (((-(4 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₂ * c₂ * s + (12 : K) * (v₁ : K) * c₁ * c₁ * c₂ * c₂ + (2 : K) * (v₁ : K) * c₁ * c₂ * c₂ * s * s + (16 : K) * (v₁ : K) * c₁ * c₂ * c₂ * s - (4 : K) * (v₂ : K) * c₁ * c₁ * c₂ * c₂ * s - (4 : K) * (v₂ : K) * c₁ * c₂ * c₂ * s * s + (12 : K) * c₁ * c₁ * c₂ * c₂ - (2 : K) * c₁ * c₂ * c₂ * s * s + (13 : K) * c₁ * c₂ * c₂ * s - (5 : K) * c₂ * c₂ * s * s + (4 : K) * c₂ * c₂ * s)) / ((6 : K) * c₁ * s))]⟩,
       ⟨2, 0, [((((12 : K) * (v₁ : K) * c₁ * c₁ + (12 : K) * c₁ * c₁ - (9 : K) * c₁ * s)) / ((16 : K) * s)), ((((24 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ + (96 : K) * (v₁ : K) * c₁ * c₁ * c₁ - (24 : K) * (v₁ : K) * c₁ * c₁ * s - (60 : K) * (v₁ : K) * c₁ * c₁ - (24 : K) * (v₂ : K) * c₁ * c₁ * c₁ + (48 : K) * c₁ * c₁ * c₁ - (24 : K) * c₁ * c₁ * s - (60 : K) * c₁ * c₁ + (51 : K) * c₁ * s)) / ((64 : K) * s))]⟩,
       ⟨2, 0, [(1 : K), (((-(2 : K) * c₁ * s - (3 : K) * c₁)) / ((2 : K) * s))]⟩,
       ⟨2, 0, [(1 : K), ((((3 : K) * c₁)) / ((2 : K) * s))]⟩,
       ⟨2, 0, [(1 : K), (((-(3 : K) * c₁)) / ((2 : K) * s))]⟩,
       ⟨2, 0, [c₁, (((-(2 : K) * (v₁ : K) * c₁ * c₁ * s - (3 : K) * (v₁ : K) * c₁ * c₁)) / ((2 : K) * s))]⟩,
       ⟨1, 0, [c₂]⟩,
       ⟨1, 0, [(1 : K)]⟩,
       ⟨2, 0, [c₁, ((((3 : K) * (v₁ : K) * c₁ * c₁)) / ((2 : K) * s))]⟩,
       ⟨2, 0, [c₂, ((((3 : K) * (v₂ : K) * c₁ * c₂)) / ((2 : K) * s))]⟩,
       ⟨1, 0, [(1 : K)]⟩,
       ⟨2, 0, [c₁, (((-(3 : K) * (v₁ : K) * c₁ * c₁)) / ((2 : K) * s))]⟩,
       ⟨2, 0, [c₂, (((-(3 : K) * (v₂ : K) * c₁ * c₂)) / ((2 : K) * s))]⟩,
       ⟨2, 0, [(1 : K), (((-(3 : K) * (v₁ : K) * c₁ - (3 : K) * c₁)) / ((2 : K) * s))]⟩,
       ⟨2, 1, [(((-(6 : K) * c₁ * s)) / (c₂ * (((4 : K) * c₁ * (v₁ : K)) + ((4 : K) * c₁) - s))), ((((12 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * s + (36 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ + (48 : K) * (v₁ : K) * c₁ * c₁ * c₁ * s + (72 : K) * (v₁ : K) * c₁ * c₁ * c₁ + (3 : K) * (v₁ : K) * c₁ * c₁ * s - (12 : K) * (v₂ : K) * c₁ * c₁ * c₁ * s - (12 : K) * (v₂ : K) * c₁ * c₁ * s * s + (24 : K) * c₁ * c₁ * c₁ * s + (36 : K) * c₁ * c₁ * c₁ - (12 : K) * c₁ * c₁ * s * s + (3 : K) * c₁ * c₁ * s - (6 : K) * c₁ * s * s + (12 : K) * c₁ * s)) / (c₂ * (((4 : K) * c₁ * (v₁ : K)) + ((4 : K) * c₁) - s) * (((4 : K) * c₁ * (v₁ : K)) + ((4 : K) * c₁) - s)))]⟩,
       ⟨1, 1, [(((-(6 : K) * s)) / ((((4 : K) * c₁ * (v₁ : K)) + ((4 : K) * c₁) - s)))]⟩,
       ⟨1, 2, [((((36 : K) * c₁ * s * s)) / (c₂ * (((4 : K) * c₁ * (v₁ : K)) + ((4 : K) * c₁) - s) * (((4 : K) * c₁ * (v₁ : K)) + ((4 : K) * c₁) - ((3 : K) * s))))]⟩,
       ⟨2, 1, [((((3 : K) * c₁ * c₁)) / (c₂ * c₂ * (((4 : K) * c₁ * (v₁ : K)) + ((4 : K) * c₁) - s))), ((((12 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * s + (36 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ + (36 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ - (6 : K) * (v₁ : K) * c₁ * c₁ * c₁ * s * s - (57 : K) * (v₁ : K) * c₁ * c₁ * c₁ * s + (12 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s + (12 : K) * (v₂ : K) * c₁ * c₁ * c₁ * s * s + (6 : K) * c₁ * c₁ * c₁ * s * s - (48 : K) * c₁ * c₁ * c₁ * s + (15 : K) * c₁ * c₁ * s * s - (12 : K) * c₁ * c₁ * s)) / ((2 : K) * s * c₂ * c₂ * (((4 : K) * c₁ * (v₁ : K)) + ((4 : K) * c₁) - s) * (((4 : K) * c₁ * (v₁ : K)) + ((4 : K) * c₁) - s)))]⟩,
       ⟨2, 1, [((((3 : K) * c₁)) / (c₂ * (((4 : K) * c₁ * (v₁ : K)) + ((4 : K) * c₁) - s))), ((((12 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * s + (36 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ - (6 : K) * (v₁ : K) * c₁ * c₁ * s * s - (48 : K) * (v₁ : K) * c₁ * c₁ * s + (12 : K) * (v₂ : K) * c₁ * c₁ * c₁ * s + (36 : K) * (v₂ : K) * c₁ * c₁ * c₁ + (12 : K) * (v₂ : K) * c₁ * c₁ * s * s - (9 : K) * (v₂ : K) * c₁ * c₁ * s + (6 : K) * c₁ * c₁ * s * s - (48 : K) * c₁ * c₁ * s + (15 : K) * c₁ * s * s - (12 : K) * c₁ * s)) / ((2 : K) * c₂ * s * (((4 : K) * c₁ * (v₁ : K)) + ((4 : K) * c₁) - s) * (((4 : K) * c₁ * (v₁ : K)) + ((4 : K) * c₁) - s)))]⟩,
       ⟨2, 0, [((((3 : K) * c₁ * c₁)) / ((8 : K) * c₂ * c₂)), (((-(18 : K) * (v₁ : K) * c₁ * c₁ * c₁ - (18 : K) * c₁ * c₁ * c₁ - (21 : K) * c₁ * c₁ * s)) / ((32 : K) * s * c₂ * c₂))]⟩,
       ⟨2, 0, [((((3 : K) * c₁ * c₁ * c₁ * s)) / ((4 : K) * c₂ * c₂ * c₂ * (((4 : K) * c₁ * (v₁ : K)) + ((4 : K) * c₁) - ((3 : K) * s)))), (((-(24 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s - (72 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (96 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s - (72 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (24 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * s * s - (108 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * s + (24 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s - (72 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (54 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s - (48 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s - (72 : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (24 : K) * c₁ * c₁ * c₁ * c₁ * s * s - (54 : K) * c₁ * c₁ * c₁ * c₁ * s + (75 : K) * c₁ * c₁ * c₁ * s * s)) / ((16 : K) * c₂ * c₂ * c₂ * (((4 : K) * c₁ * (v₁ : K)) + ((4 : K) * c₁) - ((3 : K) * s)) * (((4 : K) * c₁ * (v₁ : K)) + ((4 : K) * c₁) - ((3 : K) * s))))]⟩,
       ⟨2, 0, [((((12 : K) * (v₁ : K) * c₁ * c₁ * c₁ + (12 : K) * c₁ * c₁ * c₁ + (7 : K) * c₁ * c₁ * s)) / ((8 : K) * c₂ * c₂ * (((4 : K) * c₁ * (v₁ : K)) + ((4 : K) * c₁) - ((3 : K) * s)))), (((-(128 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * s - (720 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ - (512 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * s - (1440 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ + (128 : K) * (v₁ : K) * c₁ * c₁ * c₁ * s * s + (664 : K) * (v₁ : K) * c₁ * c₁ * c₁ * s + (128 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s - (256 : K) * c₁ * c₁ * c₁ * c₁ * s - (720 : K) * c₁ * c₁ * c₁ * c₁ + (128 : K) * c₁ * c₁ * c₁ * s * s + (664 : K) * c₁ * c₁ * c₁ * s - (125 : K) * c₁ * c₁ * s * s)) / ((32 : K) * c₂ * c₂ * (((4 : K) * c₁ * (v₁ : K)) + ((4 : K) * c₁) - ((3 : K) * s)) * (((4 : K) * c₁ * (v₁ : K)) + ((4 : K) * c₁) - ((3 : K) * s))))]⟩,
       ⟨2, 1, [((((36 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (36 : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (3 : K) * c₁ * c₁ * c₁ * c₁ * s)) / ((8 : K) * c₂ * c₂ * c₂ * c₂ * (((4 : K) * c₁ * (v₁ : K)) + ((4 : K) * c₁) - s) * (((4 : K) * c₁ * (v₁ : K)) + ((4 : K) * c₁) - ((3 : K) * s)))), ((((1152 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s + (3456 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (2304 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s + (10368 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (2304 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (14688 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s + (1152 : K) * (v₁ : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s + (1152 : K) * (v₁ : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s + (1152 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s + (10368 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (6144 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (40896 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s + (1512 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s + (15864 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (1152 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s + (2304 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s + (2496 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (768 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s + (3456 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (5184 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (37728 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s + (2880 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s + (31368 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (2304 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s - (204 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s - (6234 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s + (768 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s + (1152 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s + (1344 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (1080 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s - (72 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s - (1344 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (11520 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s + (1056 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s + (15504 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (1152 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s - (276 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s - (6288 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s + (768 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s + (735 : K) * c₁ * c₁ * c₁ * c₁ * s * s * s * s + (72 : K) * c₁ * c₁ * c₁ * c₁ * s * s * s)) / ((32 : K) * s * c₂ * c₂ * c₂ * c₂ * (((4 : K) * c₁ * (v₁ : K)) + ((4 : K) * c₁) - s) * (((4 : K) * c₁ * (v₁ : K)) + ((4 : K) * c₁) - s) * (((4 : K) * c₁ * (v₁ : K)) + ((4 : K) * c₁) - ((3 : K) * s)) * (((4 : K) * c₁ * (v₁ : K)) + ((4 : K) * c₁) - ((3 : K) * s))))]⟩,
       ⟨2, 2, [((((27 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s)) / ((4 : K) * c₂ * c₂ * c₂ * c₂ * c₂ * (((4 : K) * c₁ * (v₁ : K)) + ((4 : K) * c₁) - s) * (((4 : K) * c₁ * (v₁ : K)) + ((4 : K) * c₁) - ((3 : K) * s)))), (((-(3456 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s - (2592 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (7344 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s + (1728 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s + (864 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (5184 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s - (5184 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (2592 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (12096 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s + (108 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s + (7344 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (864 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s + (1728 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s - (648 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s - (1728 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s - (2592 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (1728 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (4752 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s - (540 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s + (6858 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (864 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s - (1485 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s + (648 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s)) / ((16 : K) * c₂ * c₂ * c₂ * c₂ * c₂ * (((4 : K) * c₁ * (v₁ : K)) + ((4 : K) * c₁) - s) * (((4 : K) * c₁ * (v₁ : K)) + ((4 : K) * c₁) - s) * (((4 : K) * c₁ * (v₁ : K)) + ((4 : K) * c₁) - ((3 : K) * s)) * (((4 : K) * c₁ * (v₁ : K)) + ((4 : K) * c₁) - ((3 : K) * s))))]⟩,
       ⟨2, 2, [((((108 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s + (108 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s + (9 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s)) / ((4 : K) * c₂ * c₂ * c₂ * c₂ * c₂ * (((4 : K) * c₁ * (v₁ : K)) + ((4 : K) * c₁) - ((3 : K) * s)) * (((4 : K) * c₁ * (v₁ : K)) + ((4 : K) * c₁) - s) * (((4 : K) * c₁ * (v₁ : K)) + ((4 : K) * c₁) - s))), (((-(13824 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s - (10368 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (4608 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (38016 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s + (6912 : K) * (v₁ : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s + (6912 : K) * (v₁ : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (34560 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s - (31104 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (3456 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (104544 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s + (4752 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s + (40176 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (6912 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s + (13824 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s + (12096 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (4608 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s - (27648 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s - (31104 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (5184 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (95040 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s + (7200 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s + (79272 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (13824 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s - (612 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s - (9432 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s + (4608 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s + (6912 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s + (5184 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (5760 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s - (432 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s - (6912 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s - (10368 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (4032 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (28512 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s + (1296 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s + (39096 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (6912 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s - (1044 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s - (9594 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s + (4608 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s + (153 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s + (432 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s)) / ((16 : K) * c₂ * c₂ * c₂ * c₂ * c₂ * (((4 : K) * c₁ * (v₁ : K)) + ((4 : K) * c₁) - ((3 : K) * s)) * (((4 : K) * c₁ * (v₁ : K)) + ((4 : K) * c₁) - ((3 : K) * s)) * (((4 : K) * c₁ * (v₁ : K)) + ((4 : K) * c₁) - s) * (((4 : K) * c₁ * (v₁ : K)) + ((4 : K) * c₁) - s) * (((4 : K) * c₁ * (v₁ : K)) + ((4 : K) * c₁) - s)))]⟩,
       ⟨1, 2, [((((108 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s + (108 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s + (9 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s)) / ((4 : K) * c₂ * c₂ * c₂ * c₂ * c₂ * (((4 : K) * c₁ * (v₁ : K)) + ((4 : K) * c₁) - s) * (((4 : K) * c₁ * (v₁ : K)) + ((4 : K) * c₁) - ((3 : K) * s)) * (((4 : K) * c₁ * (v₁ : K)) + ((4 : K) * c₁) - ((3 : K) * s))))]⟩,
       ⟨2, 2, [((((27 : K) * c₁ * c₁ * c₁ * c₁ * s)) / ((4 : K) * c₂ * c₂ * c₂ * c₂ * (((4 : K) * c₁ * (v₁ : K)) + ((4 : K) * c₁) - s) * (((4 : K) * c₁ * (v₁ : K)) + ((4 : K) * c₁) - ((3 : K) * s)))), (((-(2592 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (2592 : K) * (v₁ : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (3456 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s - (7776 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (4752 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s + (1728 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s + (5184 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (864 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (2592 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s - (5184 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s - (7776 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (2592 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (9504 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s + (108 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s + (6858 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (864 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s + (1728 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s + (2592 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (2592 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s - (648 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s + (486 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (1728 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s - (2592 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (1728 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (4752 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s - (540 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s + (6858 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (864 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s - (1485 : K) * c₁ * c₁ * c₁ * c₁ * s * s * s + (648 : K) * c₁ * c₁ * c₁ * c₁ * s * s)) / ((16 : K) * c₂ * c₂ * c₂ * c₂ * (((4 : K) * c₁ * (v₁ : K)) + ((4 : K) * c₁) - s) * (((4 : K) * c₁ * (v₁ : K)) + ((4 : K) * c₁) - s) * (((4 : K) * c₁ * (v₁ : K)) + ((4 : K) * c₁) - ((3 : K) * s)) * (((4 : K) * c₁ * (v₁ : K)) + ((4 : K) * c₁) - ((3 : K) * s))))]⟩,
       ⟨2, 2, [((((27 : K) * c₁ * c₁ * c₁ * c₁ * s)) / ((4 : K) * c₂ * c₂ * c₂ * c₂ * (((4 : K) * c₁ * (v₁ : K)) + ((4 : K) * c₁) - s) * (((4 : K) * c₁ * (v₁ : K)) + ((4 : K) * c₁) - ((3 : K) * s)))), (((-(2592 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (2592 : K) * (v₁ : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (3456 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s - (7776 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (4752 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s + (1728 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s + (5184 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (864 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (2592 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s - (5184 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s - (7776 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (2592 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (9504 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s + (108 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s + (6858 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (864 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s + (1728 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s + (2592 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (2592 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s - (648 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s + (486 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (1728 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s - (2592 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (1728 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (4752 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s - (540 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s + (6858 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (864 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s - (1485 : K) * c₁ * c₁ * c₁ * c₁ * s * s * s + (648 : K) * c₁ * c₁ * c₁ * c₁ * s * s)) / ((16 : K) * c₂ * c₂ * c₂ * c₂ * (((4 : K) * c₁ * (v₁ : K)) + ((4 : K) * c₁) - s) * (((4 : K) * c₁ * (v₁ : K)) + ((4 : K) * c₁) - s) * (((4 : K) * c₁ * (v₁ : K)) + ((4 : K) * c₁) - ((3 : K) * s)) * (((4 : K) * c₁ * (v₁ : K)) + ((4 : K) * c₁) - ((3 : K) * s))))]⟩,
       ⟨2, 0, [(((-(12 : K) * (v₁ : K) * c₁ - (12 : K) * c₁ - s)) / ((3 : K) * (((4 : K) * c₁ * (v₁ : K)) + ((4 : K) * c₁) - s))), ((((32 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * s + (60 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ - (24 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * s + (56 : K) * (v₁ : K) * c₁ * c₁ * s + (120 : K) * (v₁ : K) * c₁ * c₁ - (6 : K) * (v₁ : K) * c₁ * s * s - (47 : K) * (v₁ : K) * c₁ * s + (24 : K) * (v₁ : K) * c₁ - (32 : K) * (v₂ : K) * c₁ * c₁ * s - (2 : K) * (v₂ : K) * c₁ * s * s + (16 : K) * c₁ * c₁ * s + (60 : K) * c₁ * c₁ - (8 : K) * c₁ * s * s - (47 : K) * c₁ * s + (24 : K) * c₁ + (6 : K) * s * s + (2 : K) * s)) / ((3 : K) * (((4 : K) * c₁ * (v₁ : K)) + ((4 : K) * c₁) - s) * (((4 : K) * c₁ * (v₁ : K)) + ((4 : K) * c₁) - s)))]⟩,
       ⟨1, 0, [(((-(12 : K) * (v₁ : K) * c₁ - (12 : K) * c₁ - s)) / ((3 : K) * (((4 : K) * c₁ * (v₁ : K)) + ((4 : K) * c₁) - ((3 : K) * s))))]⟩,
       ⟨2, 0, [(((-c₂)) / (c₁)), ((((3 : K) * (v₁ : K) * c₂ - (3 : K) * (v₂ : K) * c₂)) / ((2 : K) * s))]⟩,
       ⟨1, 0, [(((-(12 : K) * (v₁ : K) * c₁ - (12 : K) * c₁ + (3 : K) * s)) / ((((12 : K) * c₁ * (v₁ : K)) + ((12 : K) * c₁) + s)))]⟩,
       ⟨1, 0, [(((-(12 : K) * (v₁ : K) * c₁ - (12 : K) * c₁ + (9 : K) * s)) / ((((12 : K) * c₁ * (v₁ : K)) + ((12 : K) * c₁) + s)))]⟩,
       ⟨2, 0, [(((-c₁)) / (c₂)), (((-(3 : K) * (v₁ : K) * c₁ * c₁ + (3 : K) * (v₂ : K) * c₁ * c₁)) / ((2 : K) * c₂ * s))]⟩,
       ⟨⟨1, 2, [(((6 : K)) / ((((12 : K) * c₁ * (v₁ : K)) + ((12 : K) * c₁) + s)))]⟩, ⟨1, 2, [(((-(6 : K) * c₁)) / ((((12 : K) * c₁ * (v₁ : K)) + ((12 : K) * c₁) + s)))]⟩, ⟨1, 1, [((((18 : K) * s)) / (c₂ * (((12 : K) * c₁ * (v₁ : K)) + ((12 : K) * c₁) + s)))]⟩, ⟨1, 1, [(((-(18 : K) * c₁ * s)) / (c₂ * (((12 : K) * c₁ * (v₁ : K)) + ((12 : K) * c₁) + s)))]⟩⟩,
       ⟨⟨2, 0, [(((-(12 : K) * (v₁ : K) * c₁ - (12 : K) * c₁ - s)) / ((3 : K) * (((4 : K) * c₁ * (v₁ : K)) + ((4 : K) * c₁) - s))), ((((32 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * s + (60 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ - (24 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * s + (56 : K) * (v₁ : K) * c₁ * c₁ * s + (120 : K) * (v₁ : K) * c₁ * c₁ - (6 : K) * (v₁ : K) * c₁ * s * s - (47 : K) * (v₁ : K) * c₁ * s + (24 : K) * (v₁ : K) * c₁ - (32 : K) * (v₂ : K) * c₁ * c₁ * s - (2 : K) * (v₂ : K) * c₁ * s * s + (16 : K) * c₁ * c₁ * s + (60 : K) * c₁ * c₁ - (8 : K) * c₁ * s * s - (47 : K) * c₁ * s + (24 : K) * c₁ + (6 : K) * s * s + (2 : K) * s)) / ((3 : K) * (((4 : K) * c₁ * (v₁ : K)) + ((4 : K) * c₁) - s) * (((4 : K) * c₁ * (v₁ : K)) + ((4 : K) * c₁) - s)))]⟩, ⟨2, -1, [((((12 : K) * (v₁ : K) * c₁ * c₂ + (12 : K) * c₁ * c₂ + c₂ * s)) / ((9 : K))), (((-(12 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₂ * s + (36 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₂ - (36 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₂ + (72 : K) * (v₁ : K) * c₁ * c₁ * c₂ - (14 : K) * (v₁ : K) * c₁ * c₂ * s * s + (21 : K) * (v₁ : K) * c₁ * c₂ * s - (12 : K) * (v₂ : K) * c₁ * c₁ * c₂ * s - (36 : K) * (v₂ : K) * c₁ * c₁ * c₂ - (3 : K) * (v₂ : K) * c₁ * c₂ * s + (36 : K) * c₁ * c₁ * c₂ - (14 : K) * c₁ * c₂ * s * s + (21 : K) * c₁ * c₂ * s + (17 : K) * c₂ * s * s)) / ((18 : K) * s))]⟩, ⟨2, 1, [((((3 : K) * c₁)) / (c₂ * c₂ * (((4 : K) * c₁ * (v₁ : K)) + ((4 : K) * c₁) - s))), ((((12 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ - (6 : K) * (v₁ : K) * c₁ * c₁ * s - (48 : K) * (v₁ : K) * c₁ * c₁ + (12 : K) * (v₂ : K) * c₁ * c₁ * c₁ + (12 : K) * (v₂ : K) * c₁ * c₁ * s + (6 : K) * c₁ * c₁ * s - (48 : K) * c₁ * c₁ + (15 : K) * c₁ * s - (12 : K) * c₁)) / ((2 : K) * c₂ * c₂ * (((4 : K) * c₁ * (v₁ : K)) + ((4 : K) * c₁) - s) * (((4 : K) * c₁ * (v₁ : K)) + ((4 : K) * c₁) - s)))]⟩, ⟨2, 0, [(((-c₁)) / (c₂)), (((-(3 : K) * (v₁ : K) * c₁ * c₁ + (3 : K) * (v₂ : K) * c₁ * c₁)) / ((2 : K) * c₂ * s))]⟩⟩,
       ⟨⟨1, 0, [(((-(12 : K) * (v₁ : K) * c₁ - (12 : K) * c₁ - s)) / ((3 : K) * (((4 : K) * c₁ * (v₁ : K)) + ((4 : K) * c₁) - ((3 : K) * s))))]⟩, ⟨1, 0, [(((-(12 : K) * (v₁ : K) * c₁ * c₁ - (12 : K) * c₁ * c₁ - c₁ * s)) / ((16 : K) * s))]⟩, ⟨1, 0, [(((-(2 : K) * s)) / (c₂ * (((4 : K) * c₁ * (v₁ : K)) + ((4 : K) * c₁) - ((3 : K) * s))))]⟩, ⟨1, 0, [(((-(3 : K) * c₁)) / ((8 : K) * c₂))]⟩⟩⟩ := by
  dsimp (config := { zeta := true, beta := true, iota := true, proj := true }) only [B1StepStgCond]
  try generalize h__d4 : (((15 : K) * c₁ * s * (v₁ : K)) - ((6 : K) * c₁ * s * (v₂ : K)) + ((9 : K) * c₁ * s) - ((9 : K) * c₁ * (v₁ : K)) + ((9 : K) * c₁ * (v₂ : K)) + (s * s) + ((18 : K) * s)) = d__4 at *
  try generalize h__d8 : ((c₁ * s * (v₁ : K)) - ((2 : K) * c₁ * s * (v₂ : K)) - (c₁ * s) - ((3 : K) * c₁ * (v₁ : K)) + ((3 : K) * c₁ * (v₂ : K)) + ((6 : K) * s)) = d__8 at *
  try generalize h__d10 : ((s * (v₁ : K)) - ((2 : K) * s * (v₂ : K)) - s - ((3 : K) * (v₁ : K)) + ((3 : K) * (v₂ : K))) = d__10 at *
  try generalize h__d2 : (((12 : K) * c₁ * (v₁ : K)) + ((12 : K) * c₁) + ((7 : K) * s)) = d__2 at *
  try generalize h__d6 : (((4 : K) * c₁ * (v₁ : K)) + ((4 : K) * c₁) - ((3 : K) * s)) = d__6 at *
  try generalize h__d3 : (((12 : K) * c₁ * (v₁ : K)) + ((12 : K) * c₁) + s) = d__3 at *
  try generalize h__d7 : (((4 : K) * c₁ * (v₁ : K)) + ((4 : K) * c₁) - s) = d__7 at *
  try generalize h__d5 : (((2 : K) * s) + (3 : K)) = d__5 at *
  try generalize h__d1 : ((v₁ : K) - (v₂ : K)) = d__1 at *
  try generalize h__d9 : (s - (3 : K)) = d__9 at *
  refine ⟨⟨by omega, by omega, by omega, by omega, by omega, by omega,
      by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
      by omega, by omega, by omega, by omega⟩,
     ⟨by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero ((by norm_num : (-6 : K) ≠ 0)) hs) (mul_ne_zero (hc2) hs_nz6))⟩, by b1_jp,
      (by b1_om), by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (2 : K) ≠ 0)) hc1) hs) (mul_ne_zero (mul_ne_zero (hc2) hc2) hs_nz5))⟩, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (3 : K) ≠ 0)) hs) hc1) hc1) (mul_ne_zero (mul_ne_zero ((by norm_num : (2 : K) ≠ 0)) hc2) hs_nz5))⟩, by b1_jp,
      (by b1_om), by b1_jp⟩,
     ⟨⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-9 : K) ≠ 0)) hs) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (2 : K) ≠ 0)) hc2) hc2) hc2) hs_nz6) hs_nz5)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-9 : K) ≠ 0)) hs) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (2 : K) ≠ 0)) hc2) hc2) hc2) hs_nz6) hs_nz5)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-9 : K) ≠ 0)) hs) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (2 : K) ≠ 0)) hc2) hc2) hc2) hs_nz6) hs_nz5)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-12 : K) ≠ 0)) hc1) hs) (mul_ne_zero (mul_ne_zero (hc2) hs_nz6) hs_nz5)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-12 : K) ≠ 0)) hc1) hs) (mul_ne_zero (mul_ne_zero (hc2) hs_nz6) hs_nz5)), by b1_om, by b1_om, by b1_eq⟩,
      by b1_jp,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (3 : K) ≠ 0)) hc1) hc1) (mul_ne_zero (mul_ne_zero ((by norm_num : (8 : K) ≠ 0)) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩⟩,
     ⟨by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev⟩,
     ⟨by b1_jp, ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero ((by norm_num : (-6 : K) ≠ 0)) hs) (hs_nz6))⟩, by b1_jp, by b1_jp,
      by b1_jp, (by b1_om), by b1_jp,
      by b1_jp, by b1_jp, ⟨by b1_om, by b1_om, by b1_om, by b1_zto, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (hc1) hc1) hs_nz1) (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (8 : K) ≠ 0)) hc2) hc2) hs_nz5))⟩, by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_zto, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (3 : K) ≠ 0)) hc1) hc1) hc1) hc1) hs_nz2) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (8 : K) ≠ 0)) hc2) hc2) hc2) hc2) hs_nz6) hs_nz5))⟩, by b1_jp,
      (by b1_om), by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (9 : K) ≠ 0)) hs) hc1) hc1) hc1) hc1) hc1) hs_nz2) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (4 : K) ≠ 0)) hc2) hc2) hc2) hc2) hc2) hs_nz5) hs_nz6) hs_nz6))⟩, by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp⟩,
     ⟨⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-27 : K) ≠ 0)) hs) hc1) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (4 : K) ≠ 0)) hc2) hc2) hc2) hc2) hc2) hs_nz6) hs_nz5)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-27 : K) ≠ 0)) hs) hc1) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (4 : K) ≠ 0)) hc2) hc2) hc2) hc2) hc2) hs_nz6) hs_nz5)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-27 : K) ≠ 0)) hs) hc1) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (4 : K) ≠ 0)) hc2) hc2) hc2) hc2) hc2) hs_nz6) hs_nz5)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero ((by norm_num : (-1 : K) ≠ 0)) hs_nz2) (mul_ne_zero ((by norm_num : (3 : K) ≠ 0)) hs_nz6)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero ((by norm_num : (-1 : K) ≠ 0)) hs_nz2) (mul_ne_zero ((by norm_num : (3 : K) ≠ 0)) hs_nz5)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero ((by norm_num : (-1 : K) ≠ 0)) hc2) (hc1)), by b1_om, by b1_om, by b1_eq⟩,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp⟩⟩

set_option linter.unusedVariables false in
set_option maxHeartbeats 6000000 in
private theorem c1b_D1_Bp_L2_cond {K : Type u} [Field K] [CharZero K]
    (v₁ v₂ v₃ : ℤ) {c₁ c₂ s : K}
    (hc1 : c₁ ≠ 0) (hc2 : c₂ ≠ 0) (hs : s ≠ 0)
    (hv2 : 0 ≤ v₂)
    (hv3 : v₃ = v₁ + 1)
    (hneq : v₁ ≠ v₂)
    (hv_nz1 : ((v₁ : K) - (v₂ : K)) ≠ 0)
    (hs_nz1 : (((12 : K) * c₁ * (v₁ : K)) + ((12 : K) * c₁) + ((7 : K) * s)) ≠ 0)
    (hs_nz2 : (((12 : K) * c₁ * (v₁ : K)) + ((12 : K) * c₁) + s) ≠ 0)
    (hs_nz3 : (((15 : K) * c₁ * s * (v₁ : K)) - ((6 : K) * c₁ * s * (v₂ : K)) + ((9 : K) * c₁ * s) - ((9 : K) * c₁ * (v₁ : K)) + ((9 : K) * c₁ * (v₂ : K)) + (s * s) + ((18 : K) * s)) ≠ 0)
    (hs_nz4 : (((2 : K) * s) + (3 : K)) ≠ 0)
    (hs_nz5 : (((4 : K) * c₁ * (v₁ : K)) + ((4 : K) * c₁) - ((3 : K) * s)) ≠ 0)
    (hs_nz6 : (((4 : K) * c₁ * (v₁ : K)) + ((4 : K) * c₁) - s) ≠ 0)
    (hs_nz7 : ((c₁ * s * (v₁ : K)) - ((2 : K) * c₁ * s * (v₂ : K)) - (c₁ * s) - ((3 : K) * c₁ * (v₁ : K)) + ((3 : K) * c₁ * (v₂ : K)) + ((6 : K) * s)) ≠ 0)
    (hs_nz8 : (s - (3 : K)) ≠ 0)
    (hs_nz9 : ((s * (v₁ : K)) - ((2 : K) * s * (v₂ : K)) - s - ((3 : K) * (v₁ : K)) + ((3 : K) * (v₂ : K))) ≠ 0) :
    B1StepStgCond ⟨.XE (.TL), .XR, .XE (.TL), .XL, .XL, .XE (.TR), .XL, .XL, .XR, .XE (.TE 0), .XE (.TE 1), .XL, .XE (.TE 0), .XL, .XL, .XL⟩ (v₁) (v₂) (v₁ + 1) (c₁) c₂
      ⟨(-v₁ - 1), (v₂ + 1), (-2 * v₂ - 1), (v₁ - v₂)⟩ ⟨(-v₁ - 1), (v₂ + 1), (-2 * v₂ - 1), (v₁ - v₂)⟩ ⟨(-v₁ - 1), 0, (-v₂), (v₁ - v₂)⟩
      ⟨⟨2, 1, [(((-(4 : K) * (v₁ : K) * c₁ - (4 : K) * c₁ + s)) / ((2 : K))), ((((2 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ - (v₁ : K) * c₁ * s - (2 : K) * (v₁ : K) * c₁ + (2 : K) * (v₂ : K) * c₁ * c₁ + (2 : K) * (v₂ : K) * c₁ * s + c₁ * s - (2 : K) * c₁ + s - (2 : K))) / ((2 : K)))]⟩, ⟨1, 0, [(((-(4 : K) * (v₁ : K) * c₁ * c₂ - (4 : K) * c₁ * c₂ + c₂ * s)) / ((2 : K)))]⟩, ⟨1, 1, [(((-c₁)) / (c₂ * c₂))]⟩, ⟨2, 0, [(((-c₁)) / (c₂)), (((-(v₁ : K) * c₁ * c₁ + (v₂ : K) * c₁ * c₁)) / (c₂))]⟩⟩
      ⟨⟨2, 0, [(((-(12 : K) * (v₁ : K) * c₁ - (12 : K) * c₁ - s)) / ((3 : K) * (((4 : K) * c₁ * (v₁ : K)) + ((4 : K) * c₁) - s))), ((((32 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * s + (60 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ - (24 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * s + (56 : K) * (v₁ : K) * c₁ * c₁ * s + (120 : K) * (v₁ : K) * c₁ * c₁ - (6 : K) * (v₁ : K) * c₁ * s * s - (47 : K) * (v₁ : K) * c₁ * s + (24 : K) * (v₁ : K) * c₁ - (32 : K) * (v₂ : K) * c₁ * c₁ * s - (2 : K) * (v₂ : K) * c₁ * s * s + (16 : K) * c₁ * c₁ * s + (60 : K) * c₁ * c₁ - (8 : K) * c₁ * s * s - (47 : K) * c₁ * s + (24 : K) * c₁ + (6 : K) * s * s + (2 : K) * s)) / ((3 : K) * (((4 : K) * c₁ * (v₁ : K)) + ((4 : K) * c₁) - s) * (((4 : K) * c₁ * (v₁ : K)) + ((4 : K) * c₁) - s)))]⟩, ⟨2, -1, [((((12 : K) * (v₁ : K) * c₁ * c₂ + (12 : K) * c₁ * c₂ + c₂ * s)) / ((9 : K))), (((-(12 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₂ * s + (36 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₂ - (36 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₂ + (72 : K) * (v₁ : K) * c₁ * c₁ * c₂ - (14 : K) * (v₁ : K) * c₁ * c₂ * s * s + (21 : K) * (v₁ : K) * c₁ * c₂ * s - (12 : K) * (v₂ : K) * c₁ * c₁ * c₂ * s - (36 : K) * (v₂ : K) * c₁ * c₁ * c₂ - (3 : K) * (v₂ : K) * c₁ * c₂ * s + (36 : K) * c₁ * c₁ * c₂ - (14 : K) * c₁ * c₂ * s * s + (21 : K) * c₁ * c₂ * s + (17 : K) * c₂ * s * s)) / ((18 : K) * s))]⟩, ⟨2, 1, [((((3 : K) * c₁)) / (c₂ * c₂ * (((4 : K) * c₁ * (v₁ : K)) + ((4 : K) * c₁) - s))), ((((12 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ - (6 : K) * (v₁ : K) * c₁ * c₁ * s - (48 : K) * (v₁ : K) * c₁ * c₁ + (12 : K) * (v₂ : K) * c₁ * c₁ * c₁ + (12 : K) * (v₂ : K) * c₁ * c₁ * s + (6 : K) * c₁ * c₁ * s - (48 : K) * c₁ * c₁ + (15 : K) * c₁ * s - (12 : K) * c₁)) / ((2 : K) * c₂ * c₂ * (((4 : K) * c₁ * (v₁ : K)) + ((4 : K) * c₁) - s) * (((4 : K) * c₁ * (v₁ : K)) + ((4 : K) * c₁) - s)))]⟩, ⟨2, 0, [(((-c₁)) / (c₂)), (((-(3 : K) * (v₁ : K) * c₁ * c₁ + (3 : K) * (v₂ : K) * c₁ * c₁)) / ((2 : K) * c₂ * s))]⟩⟩
      ⟨⟨4, 1, [(3 : K)]⟩, ⟨3, 1, [(-c₁), c₁, (-c₁)]⟩, ⟨4, 0, [(((2 : K)) / (c₂))]⟩, ⟨3, 0, [(((-(2 : K) * c₁)) / ((3 : K) * c₂)), ((((2 : K) * c₁)) / ((3 : K) * c₂)), (((-(2 : K) * c₁)) / ((3 : K) * c₂))]⟩⟩
      ⟨(-v₁ + v₂), (-v₁ + v₂ + v₃), (-v₂), (-v₂ + v₃ - 1)⟩ ⟨(-v₁ - v₂ - 2), (v₂ + 1), (-3 * v₂ - 2), (v₁ - v₂)⟩ ⟨(-v₃), (v₁ - v₃ + 1), (-v₂), (v₁ - v₂)⟩
      ⟨⟨2, 1, [((((4 : K) * (v₁ : K) * c₁ * c₁ + (4 : K) * c₁ * c₁ - c₁ * s)) / ((2 : K) * c₂)), ((((2 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ - (4 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ + (4 : K) * (v₁ : K) * c₁ * c₁ * c₁ + (2 : K) * (v₁ : K) * c₁ * c₁ - (6 : K) * (v₂ : K) * c₁ * c₁ * c₁ - (v₂ : K) * c₁ * c₁ * s - c₁ * c₁ * s + (2 : K) * c₁ * c₁ - c₁ * s + (2 : K) * c₁)) / ((2 : K) * c₂))]⟩,
       ⟨2, 0, [((((12 : K) * (v₁ : K) * c₁ * c₁ + (12 : K) * c₁ * c₁ + c₁ * s)) / ((3 : K) * c₂ * (((4 : K) * c₁ * (v₁ : K)) + ((4 : K) * c₁) - s))), ((((144 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ - (144 : K) * (v₁ : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (288 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ - (64 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * s * s - (144 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * s - (288 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (48 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * s * s + (24 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * s + (144 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ - (112 : K) * (v₁ : K) * c₁ * c₁ * c₁ * s * s - (264 : K) * (v₁ : K) * c₁ * c₁ * c₁ * s + (12 : K) * (v₁ : K) * c₁ * c₁ * s * s * s + (91 : K) * (v₁ : K) * c₁ * c₁ * s * s - (48 : K) * (v₁ : K) * c₁ * c₁ * s - (144 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (64 : K) * (v₂ : K) * c₁ * c₁ * c₁ * s * s + (24 : K) * (v₂ : K) * c₁ * c₁ * c₁ * s + (4 : K) * (v₂ : K) * c₁ * c₁ * s * s * s + (3 : K) * (v₂ : K) * c₁ * c₁ * s * s - (32 : K) * c₁ * c₁ * c₁ * s * s - (120 : K) * c₁ * c₁ * c₁ * s + (16 : K) * c₁ * c₁ * s * s * s + (94 : K) * c₁ * c₁ * s * s - (48 : K) * c₁ * c₁ * s - (12 : K) * c₁ * s * s * s - (4 : K) * c₁ * s * s)) / ((6 : K) * c₂ * s * (((4 : K) * c₁ * (v₁ : K)) + ((4 : K) * c₁) - s) * (((4 : K) * c₁ * (v₁ : K)) + ((4 : K) * c₁) - s)))]⟩,
       ⟨2, 1, [(((-(2 : K) * c₁)) / (c₂)), ((((2 : K) * c₁)) / (c₂))]⟩,
       ⟨1, 1, [((((12 : K) * (v₁ : K) * c₁ + (12 : K) * c₁ + s)) / ((6 : K)))]⟩,
       ⟨1, 2, [(((-(3 : K) * c₁)) / (c₂ * c₂))]⟩,
       ⟨2, 2, [(((c₁ * c₁)) / (c₂ * c₂ * c₂)), (((-(5 : K) * c₁ * c₁)) / ((2 : K) * c₂ * c₂ * c₂))]⟩,
       ⟨2, 0, [(((-(2 : K) * c₁)) / (c₂ * c₂)), (((-(2 : K) * (v₁ : K) * c₁ * c₁ + (2 : K) * (v₂ : K) * c₁ * c₁ + c₁ * c₁)) / (c₂ * c₂))]⟩,
       ⟨2, 0, [((((2 : K) * c₁ * c₁)) / ((3 : K) * c₂ * c₂)), ((((3 : K) * (v₁ : K) * c₁ * c₁ * c₁ - (3 : K) * (v₂ : K) * c₁ * c₁ * c₁ - (2 : K) * c₁ * c₁ * s)) / ((3 : K) * s * c₂ * c₂))]⟩,
       ⟨2, 2, [(((-(12 : K) * (v₁ : K) * c₁ * c₁ - (12 : K) * c₁ * c₁ - c₁ * s)) / ((2 : K) * c₂)), (((-(6 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ + (12 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ - (12 : K) * (v₁ : K) * c₁ * c₁ * c₁ + (6 : K) * (v₁ : K) * c₁ * c₁ * s + (9 : K) * (v₁ : K) * c₁ * c₁ + (18 : K) * (v₂ : K) * c₁ * c₁ * c₁ + (v₂ : K) * c₁ * c₁ * s + (7 : K) * c₁ * c₁ * s + (9 : K) * c₁ * c₁ - (7 : K) * c₁ * s)) / ((2 : K) * c₂))]⟩,
       ⟨1, 1, [(((-(2 : K) * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂))]⟩,
       ⟨1, 0, [((((12 : K) * (v₁ : K) * c₁ * c₁ * c₁ + (12 : K) * c₁ * c₁ * c₁ + c₁ * c₁ * s)) / ((9 : K) * c₂))]⟩,
       ⟨2, 2, [((((12 : K) * (v₁ : K) * c₁ * c₁ * c₁ + (12 : K) * c₁ * c₁ * c₁ + c₁ * c₁ * s)) / ((6 : K) * c₂)), (((-(12 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * s + (36 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ - (36 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (36 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ - (14 : K) * (v₁ : K) * c₁ * c₁ * c₁ * s * s - (39 : K) * (v₁ : K) * c₁ * c₁ * c₁ * s - (12 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s - (36 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (3 : K) * (v₂ : K) * c₁ * c₁ * c₁ * s - (14 : K) * c₁ * c₁ * c₁ * s * s - (42 : K) * c₁ * c₁ * c₁ * s + (12 : K) * c₁ * c₁ * s * s)) / ((12 : K) * c₂ * s))]⟩,
       ⟨2, 0, [((((12 : K) * (v₁ : K) * c₁ * c₁ + (12 : K) * c₁ * c₁ + c₁ * s)) / ((3 : K))), ((((12 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * s + (36 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ - (24 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * s - (36 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ + (36 : K) * (v₁ : K) * c₁ * c₁ * c₁ * s + (72 : K) * (v₁ : K) * c₁ * c₁ * c₁ - (12 : K) * (v₁ : K) * c₁ * c₁ * s * s + (21 : K) * (v₁ : K) * c₁ * c₁ * s - (36 : K) * (v₂ : K) * c₁ * c₁ * c₁ * s - (36 : K) * (v₂ : K) * c₁ * c₁ * c₁ - (2 : K) * (v₂ : K) * c₁ * c₁ * s * s - (3 : K) * (v₂ : K) * c₁ * c₁ * s + (12 : K) * c₁ * c₁ * c₁ * s + (36 : K) * c₁ * c₁ * c₁ - (13 : K) * c₁ * c₁ * s * s + (21 : K) * c₁ * c₁ * s + (17 : K) * c₁ * s * s)) / ((6 : K) * s))]⟩,
       ⟨2, 2, [(((-(12 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ - (12 : K) * c₁ * c₁ * c₁ * c₁ - c₁ * c₁ * c₁ * s)) / ((3 : K) * c₂ * c₂ * c₂)), (((-(12 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s - (36 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (24 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s + (36 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (24 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s - (36 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (12 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * s * s + (39 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * s + (36 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s + (36 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (2 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s * s + (3 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s + (14 : K) * c₁ * c₁ * c₁ * c₁ * s * s + (42 : K) * c₁ * c₁ * c₁ * c₁ * s - (12 : K) * c₁ * c₁ * c₁ * s * s)) / ((6 : K) * s * c₂ * c₂ * c₂))]⟩,
       ⟨1, 0, [((((12 : K) * (v₁ : K) * c₁ * c₂ + (12 : K) * c₁ * c₂ + c₂ * s)) / ((6 : K)))]⟩,
       ⟨1, 1, [(((-(3 : K) * c₁)) / (c₂))]⟩,
       ⟨2, -2, [(((c₂ * c₂ * c₂)) / (c₁ * c₁)), (((c₁ * c₂ * c₂ * c₂ * s + (3 : K) * c₁ * c₂ * c₂ * c₂ + (5 : K) * c₂ * c₂ * c₂ * s)) / ((2 : K) * s * c₁ * c₁))]⟩,
       ⟨2, 0, [(((-c₁)) / ((3 : K))), ((((2 : K) * (v₁ : K) * c₁ * c₁ * s - (3 : K) * (v₁ : K) * c₁ * c₁ - (2 : K) * (v₂ : K) * c₁ * c₁ * s + (3 : K) * (v₂ : K) * c₁ * c₁ + (2 : K) * c₁ * s)) / ((6 : K) * s))]⟩,
       ⟨1, 0, [(1 : K)]⟩,
       ⟨2, 0, [(1 : K), (((c₁ * s + (3 : K) * c₁)) / ((2 : K) * s))]⟩,
       ⟨2, 0, [(1 : K), (((-c₁)) / ((2 : K)))]⟩,
       ⟨1, 0, [c₁]⟩,
       ⟨1, 0, [c₂]⟩,
       ⟨1, 0, [(1 : K)]⟩,
       ⟨2, 0, [c₁, ((((v₁ : K) * c₁ * c₁ * s + (3 : K) * (v₁ : K) * c₁ * c₁)) / ((2 : K) * s))]⟩,
       ⟨2, 0, [c₂, ((((v₂ : K) * c₁ * c₂ * s + (3 : K) * (v₂ : K) * c₁ * c₂)) / ((2 : K) * s))]⟩,
       ⟨1, 0, [(1 : K)]⟩,
       ⟨2, 0, [c₁, (((-(v₁ : K) * c₁ * c₁)) / ((2 : K)))]⟩,
       ⟨2, 0, [c₂, (((-(v₂ : K) * c₁ * c₂)) / ((2 : K)))]⟩,
       ⟨1, 0, [(1 : K)]⟩,
       ⟨1, 2, [(((-(3 : K) * c₁ * c₁)) / (c₂ * c₂))]⟩,
       ⟨1, 2, [(((-(3 : K) * c₁)) / (c₂))]⟩,
       ⟨1, 3, [(((-(9 : K) * c₁ * c₁)) / (c₂ * c₂))]⟩,
       ⟨2, 2, [(((c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂)), ((((v₁ : K) * c₁ * c₁ * c₁ * c₁ * s + (3 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ - (5 : K) * c₁ * c₁ * c₁ * s)) / ((2 : K) * s * c₂ * c₂ * c₂))]⟩,
       ⟨2, 2, [(((c₁ * c₁)) / (c₂ * c₂)), ((((v₂ : K) * c₁ * c₁ * c₁ * s + (3 : K) * (v₂ : K) * c₁ * c₁ * c₁ - (5 : K) * c₁ * c₁ * s)) / ((2 : K) * s * c₂ * c₂))]⟩,
       ⟨1, 0, [((((2 : K) * c₁ * c₁)) / ((3 : K) * c₂ * c₂))]⟩,
       ⟨2, 0, [(((-(4 : K) * c₁ * c₁ * c₁)) / ((3 : K) * c₂ * c₂ * c₂)), (((-(4 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * s - (6 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ + (6 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s + (6 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (2 : K) * c₁ * c₁ * c₁ * c₁ * s + (4 : K) * c₁ * c₁ * c₁ * s)) / ((3 : K) * s * c₂ * c₂ * c₂))]⟩,
       ⟨2, 0, [(((-(4 : K) * c₁ * c₁)) / ((3 : K) * c₂ * c₂)), (((-(3 : K) * (v₁ : K) * c₁ * c₁ * c₁ * s + (3 : K) * (v₁ : K) * c₁ * c₁ * c₁ + (6 : K) * (v₂ : K) * c₁ * c₁ * c₁ * s - (3 : K) * (v₂ : K) * c₁ * c₁ * c₁ + (3 : K) * c₁ * c₁ * c₁ * s - (2 : K) * c₁ * c₁ * s)) / ((3 : K) * s * c₂ * c₂))]⟩,
       ⟨1, 3, [(((-(v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s + (3 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (2 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s - (3 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s - (6 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s)) / ((3 : K) * s * c₂ * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 3, [(((-(2 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 5, [(((-(v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s + (3 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (2 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s - (3 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s)) / (s * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 4, [((((v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s - (3 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (2 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s + (3 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s + (6 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s)) / (s * c₂ * c₂ * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 3, [(((-(2 : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 3, [(((-(2 : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 2, [(((-(v₁ : K) * c₁ * c₁ * s + (3 : K) * (v₁ : K) * c₁ * c₁ + (2 : K) * (v₂ : K) * c₁ * c₁ * s - (3 : K) * (v₂ : K) * c₁ * c₁ + c₁ * c₁ * s)) / ((2 : K) * c₂ * s))]⟩,
       ⟨1, 1, [((((v₁ : K) * c₁ * s - (3 : K) * (v₁ : K) * c₁ - (2 : K) * (v₂ : K) * c₁ * s + (3 : K) * (v₂ : K) * c₁ - c₁ * s + (6 : K) * s)) / ((2 : K) * s))]⟩,
       ⟨1, 0, [(((-c₂)) / (c₁))]⟩,
       ⟨1, -2, [(((-(2 : K) * c₂ * s)) / (c₁ * c₁ * ((s * (v₁ : K)) - ((2 : K) * s * (v₂ : K)) - s - ((3 : K) * (v₁ : K)) + ((3 : K) * (v₂ : K)))))]⟩,
       ⟨1, -1, [((((2 : K) * s)) / (((c₁ * s * (v₁ : K)) - ((2 : K) * c₁ * s * (v₂ : K)) - (c₁ * s) - ((3 : K) * c₁ * (v₁ : K)) + ((3 : K) * c₁ * (v₂ : K)) + ((6 : K) * s))))]⟩,
       ⟨1, 0, [(((-c₁)) / (c₂))]⟩,
       ⟨⟨1, -1, [(((-(12 : K) * (v₁ : K) * c₁ * c₂ * s - (12 : K) * c₁ * c₂ * s - c₂ * s * s)) / ((3 : K) * c₁ * c₁ * ((s * (v₁ : K)) - ((2 : K) * s * (v₂ : K)) - s - ((3 : K) * (v₁ : K)) + ((3 : K) * (v₂ : K)))))]⟩, ⟨1, -1, [((((12 : K) * (v₁ : K) * c₁ * c₂ * s + (12 : K) * c₁ * c₂ * s + c₂ * s * s)) / ((3 : K) * ((c₁ * s * (v₁ : K)) - ((2 : K) * c₁ * s * (v₂ : K)) - (c₁ * s) - ((3 : K) * c₁ * (v₁ : K)) + ((3 : K) * c₁ * (v₂ : K)) + ((6 : K) * s))))]⟩, ⟨1, 0, [((((6 : K) * s)) / (c₁ * c₂ * ((s * (v₁ : K)) - ((2 : K) * s * (v₂ : K)) - s - ((3 : K) * (v₁ : K)) + ((3 : K) * (v₂ : K)))))]⟩, ⟨1, 0, [(((-(6 : K) * c₁ * s)) / (c₂ * ((c₁ * s * (v₁ : K)) - ((2 : K) * c₁ * s * (v₂ : K)) - (c₁ * s) - ((3 : K) * c₁ * (v₁ : K)) + ((3 : K) * c₁ * (v₂ : K)) + ((6 : K) * s))))]⟩⟩,
       ⟨⟨1, 2, [(((-(v₁ : K) * c₁ * c₁ * s + (3 : K) * (v₁ : K) * c₁ * c₁ + (2 : K) * (v₂ : K) * c₁ * c₁ * s - (3 : K) * (v₂ : K) * c₁ * c₁ + c₁ * c₁ * s)) / ((2 : K) * c₂ * s))]⟩, ⟨1, 0, [((((v₁ : K) * c₁ * c₂ * s - (3 : K) * (v₁ : K) * c₁ * c₂ - (2 : K) * (v₂ : K) * c₁ * c₂ * s + (3 : K) * (v₂ : K) * c₁ * c₂ - c₁ * c₂ * s)) / ((2 : K) * s))]⟩, ⟨1, 2, [(((c₁ * c₁)) / (c₂ * c₂ * c₂))]⟩, ⟨1, 0, [(((-c₁)) / (c₂))]⟩⟩,
       ⟨⟨1, 1, [((((v₁ : K) * c₁ * s - (3 : K) * (v₁ : K) * c₁ - (2 : K) * (v₂ : K) * c₁ * s + (3 : K) * (v₂ : K) * c₁ - c₁ * s + (6 : K) * s)) / ((2 : K) * s))]⟩, ⟨1, 1, [(((-(v₁ : K) * c₁ * c₁ * s + (3 : K) * (v₁ : K) * c₁ * c₁ + (2 : K) * (v₂ : K) * c₁ * c₁ * s - (3 : K) * (v₂ : K) * c₁ * c₁ + c₁ * c₁ * s - (6 : K) * c₁ * s)) / ((6 : K) * s))]⟩, ⟨1, 0, [(((2 : K)) / (c₂))]⟩, ⟨1, 0, [(((-(2 : K) * c₁)) / ((3 : K) * c₂))]⟩⟩⟩ := by
  dsimp (config := { zeta := true, beta := true, iota := true, proj := true }) only [B1StepStgCond]
  try generalize h__d4 : (((15 : K) * c₁ * s * (v₁ : K)) - ((6 : K) * c₁ * s * (v₂ : K)) + ((9 : K) * c₁ * s) - ((9 : K) * c₁ * (v₁ : K)) + ((9 : K) * c₁ * (v₂ : K)) + (s * s) + ((18 : K) * s)) = d__4 at *
  try generalize h__d8 : ((c₁ * s * (v₁ : K)) - ((2 : K) * c₁ * s * (v₂ : K)) - (c₁ * s) - ((3 : K) * c₁ * (v₁ : K)) + ((3 : K) * c₁ * (v₂ : K)) + ((6 : K) * s)) = d__8 at *
  try generalize h__d10 : ((s * (v₁ : K)) - ((2 : K) * s * (v₂ : K)) - s - ((3 : K) * (v₁ : K)) + ((3 : K) * (v₂ : K))) = d__10 at *
  try generalize h__d2 : (((12 : K) * c₁ * (v₁ : K)) + ((12 : K) * c₁) + ((7 : K) * s)) = d__2 at *
  try generalize h__d6 : (((4 : K) * c₁ * (v₁ : K)) + ((4 : K) * c₁) - ((3 : K) * s)) = d__6 at *
  try generalize h__d3 : (((12 : K) * c₁ * (v₁ : K)) + ((12 : K) * c₁) + s) = d__3 at *
  try generalize h__d7 : (((4 : K) * c₁ * (v₁ : K)) + ((4 : K) * c₁) - s) = d__7 at *
  try generalize h__d5 : (((2 : K) * s) + (3 : K)) = d__5 at *
  try generalize h__d1 : ((v₁ : K) - (v₂ : K)) = d__1 at *
  try generalize h__d9 : (s - (3 : K)) = d__9 at *
  refine ⟨⟨by omega, by omega, by omega, by omega, by omega, by omega,
      by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
      by omega, by omega, by omega, by omega⟩,
     ⟨by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero ((by norm_num : (-3 : K) ≠ 0)) hc1) (mul_ne_zero (hc2) hc2))⟩, by b1_jp,
      (by b1_om), by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero ((by norm_num : (-2 : K) ≠ 0)) hc1) (mul_ne_zero (hc2) hc2))⟩, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (hc1) hs_nz2) ((by norm_num : (3 : K) ≠ 0)))⟩, by b1_jp,
      (by b1_om), by b1_jp⟩,
     ⟨⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-1 : K) ≠ 0)) hc1) hc1) hc1) hs_nz2) (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (3 : K) ≠ 0)) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-1 : K) ≠ 0)) hc1) hc1) hc1) hs_nz2) (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (3 : K) ≠ 0)) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-1 : K) ≠ 0)) hc1) hc1) hc1) hs_nz2) (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (3 : K) ≠ 0)) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-1 : K) ≠ 0)) hc1) hs_nz2) (mul_ne_zero ((by norm_num : (2 : K) ≠ 0)) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-1 : K) ≠ 0)) hc1) hs_nz2) (mul_ne_zero ((by norm_num : (2 : K) ≠ 0)) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      by b1_jp,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (2 : K) ≠ 0)) hc1) hc1) (mul_ne_zero (mul_ne_zero ((by norm_num : (3 : K) ≠ 0)) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩⟩,
     ⟨by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev⟩,
     ⟨by b1_jp, (by b1_om), by b1_jp, by b1_jp,
      by b1_jp, (by b1_om), by b1_jp,
      by b1_jp, by b1_jp, ⟨by b1_om, by b1_om, by b1_om, by b1_zto, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-4 : K) ≠ 0)) hc1) hc1) (mul_ne_zero (mul_ne_zero ((by norm_num : (3 : K) ≠ 0)) hc2) hc2))⟩, by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_zto, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-1 : K) ≠ 0)) hc1) hc1) hc1) hc1) hc1) hs_nz7) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (3 : K) ≠ 0)) hs) hc2) hc2) hc2) hc2) hc2))⟩, by b1_jp,
      (by b1_om), by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_zto, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-1 : K) ≠ 0)) hc1) hc1) hc1) hc1) hc1) hc1) hc1) hc1) hs_nz9) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hs) hc2) hc2) hc2) hc2) hc2) hc2) hc2))⟩, by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp⟩,
     ⟨⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (2 : K) ≠ 0)) hc1) hc1) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (2 : K) ≠ 0)) hc1) hc1) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (2 : K) ≠ 0)) hc1) hc1) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-1 : K) ≠ 0)) hc1) hc1) hs_nz9) (mul_ne_zero (mul_ne_zero ((by norm_num : (2 : K) ≠ 0)) hc2) hs)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (hs_nz7) (mul_ne_zero ((by norm_num : (2 : K) ≠ 0)) hs)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero ((by norm_num : (-1 : K) ≠ 0)) hc2) (hc1)), by b1_om, by b1_om, by b1_eq⟩,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp⟩⟩

set_option linter.unusedVariables false in
set_option maxHeartbeats 2400000 in
private theorem c1b_D1_Bp_L3_cond {K : Type u} [Field K] [CharZero K]
    (v₁ v₂ v₃ : ℤ) {c₁ c₂ s : K}
    (hc1 : c₁ ≠ 0) (hc2 : c₂ ≠ 0) (hs : s ≠ 0)
    (hv2 : 0 ≤ v₂)
    (hv3 : v₃ = v₁ + 1)
    (hneq : v₁ ≠ v₂)
    (hv_nz1 : ((v₁ : K) - (v₂ : K)) ≠ 0)
    (hs_nz1 : (((12 : K) * c₁ * (v₁ : K)) + ((12 : K) * c₁) + ((7 : K) * s)) ≠ 0)
    (hs_nz2 : (((12 : K) * c₁ * (v₁ : K)) + ((12 : K) * c₁) + s) ≠ 0)
    (hs_nz3 : (((15 : K) * c₁ * s * (v₁ : K)) - ((6 : K) * c₁ * s * (v₂ : K)) + ((9 : K) * c₁ * s) - ((9 : K) * c₁ * (v₁ : K)) + ((9 : K) * c₁ * (v₂ : K)) + (s * s) + ((18 : K) * s)) ≠ 0)
    (hs_nz4 : (((2 : K) * s) + (3 : K)) ≠ 0)
    (hs_nz5 : (((4 : K) * c₁ * (v₁ : K)) + ((4 : K) * c₁) - ((3 : K) * s)) ≠ 0)
    (hs_nz6 : (((4 : K) * c₁ * (v₁ : K)) + ((4 : K) * c₁) - s) ≠ 0)
    (hs_nz7 : ((c₁ * s * (v₁ : K)) - ((2 : K) * c₁ * s * (v₂ : K)) - (c₁ * s) - ((3 : K) * c₁ * (v₁ : K)) + ((3 : K) * c₁ * (v₂ : K)) + ((6 : K) * s)) ≠ 0)
    (hs_nz8 : (s - (3 : K)) ≠ 0)
    (hs_nz9 : ((s * (v₁ : K)) - ((2 : K) * s * (v₂ : K)) - s - ((3 : K) * (v₁ : K)) + ((3 : K) * (v₂ : K))) ≠ 0) :
    B1StepStgCond ⟨.XE (.TL), .XR, .XE (.TL), .XL, .XL, .XE (.TR), .XL, .XE (.TE 0), .XR, .XE (.TE 0), .XE (.TE 0), .XL, .XE (.TR), .XL, .XL, .XL⟩ (v₁) (v₂) (v₁ + 1) (c₁) c₂
      ⟨(-v₃), (v₁ - v₃ + 1), (-v₂), (v₁ - v₂)⟩ ⟨(-v₁ - 1), (v₁ - v₃ + 1), (-v₁ - v₂ + v₃ - 1), (v₁ - v₂)⟩ ⟨(-v₃), (v₁ - v₃ + 1), (-v₂), (v₁ - v₂)⟩
      ⟨⟨1, 1, [(((-(4 : K) * (v₁ : K) * c₁ - (4 : K) * c₁ + (3 : K) * s)) / ((4 : K)))]⟩, ⟨1, 1, [((((4 : K) * (v₁ : K) * c₁ * c₁ + (4 : K) * c₁ * c₁ - (3 : K) * c₁ * s)) / ((6 : K)))]⟩, ⟨1, 0, [(((1 : K)) / ((2 : K) * c₂))]⟩, ⟨1, 0, [(((-c₁)) / ((3 : K) * c₂))]⟩⟩
      ⟨⟨1, 0, [(((-(12 : K) * (v₁ : K) * c₁ - (12 : K) * c₁ - s)) / ((3 : K) * (((4 : K) * c₁ * (v₁ : K)) + ((4 : K) * c₁) - ((3 : K) * s))))]⟩, ⟨1, 0, [(((-(12 : K) * (v₁ : K) * c₁ * c₁ - (12 : K) * c₁ * c₁ - c₁ * s)) / ((16 : K) * s))]⟩, ⟨1, 0, [(((-(2 : K) * s)) / (c₂ * (((4 : K) * c₁ * (v₁ : K)) + ((4 : K) * c₁) - ((3 : K) * s))))]⟩, ⟨1, 0, [(((-(3 : K) * c₁)) / ((8 : K) * c₂))]⟩⟩
      ⟨⟨1, 1, [((((v₁ : K) * c₁ * s - (3 : K) * (v₁ : K) * c₁ - (2 : K) * (v₂ : K) * c₁ * s + (3 : K) * (v₂ : K) * c₁ - c₁ * s + (6 : K) * s)) / ((2 : K) * s))]⟩, ⟨1, 1, [(((-(v₁ : K) * c₁ * c₁ * s + (3 : K) * (v₁ : K) * c₁ * c₁ + (2 : K) * (v₂ : K) * c₁ * c₁ * s - (3 : K) * (v₂ : K) * c₁ * c₁ + c₁ * c₁ * s - (6 : K) * c₁ * s)) / ((6 : K) * s))]⟩, ⟨1, 0, [(((2 : K)) / (c₂))]⟩, ⟨1, 0, [(((-(2 : K) * c₁)) / ((3 : K) * c₂))]⟩⟩
      ⟨(-v₁ - 1), 0, (-v₂), (v₁ - v₂)⟩ ⟨(-v₃), (v₁ + v₂ - v₃ + 2), (-2 * v₂ - 1), (v₁ - v₂)⟩ ⟨(-v₃), (v₁ - v₃ + 1), (-v₂), (v₁ - v₂)⟩
      ⟨⟨1, 1, [((((4 : K) * (v₁ : K) * c₁ * c₁ + (4 : K) * c₁ * c₁ - (3 : K) * c₁ * s)) / ((12 : K) * c₂))]⟩,
       ⟨1, 0, [((((12 : K) * (v₁ : K) * c₁ * c₁ + (12 : K) * c₁ * c₁ + c₁ * s)) / ((8 : K) * c₂ * (((4 : K) * c₁ * (v₁ : K)) + ((4 : K) * c₁) - ((3 : K) * s))))]⟩,
       ⟨1, 1, [(((-(v₁ : K) * c₁ * c₁ * s + (3 : K) * (v₁ : K) * c₁ * c₁ + (2 : K) * (v₂ : K) * c₁ * c₁ * s - (3 : K) * (v₂ : K) * c₁ * c₁ + c₁ * c₁ * s - (6 : K) * c₁ * s)) / ((3 : K) * c₂ * s))]⟩,
       ⟨1, 1, [((((12 : K) * (v₁ : K) * c₁ + (12 : K) * c₁ + s)) / ((12 : K)))]⟩,
       ⟨1, 1, [((((v₁ : K) * c₁ * s - (3 : K) * (v₁ : K) * c₁ - (2 : K) * (v₂ : K) * c₁ * s + (3 : K) * (v₂ : K) * c₁ - c₁ * s + (6 : K) * s)) / ((4 : K) * c₂ * s))]⟩,
       ⟨1, 1, [(((-c₁ * s)) / ((3 : K) * c₂ * c₂))]⟩,
       ⟨1, 0, [(((-(2 : K) * c₁)) / ((3 : K) * c₂ * c₂))]⟩,
       ⟨1, 0, [(((c₁ * c₁)) / ((4 : K) * c₂ * c₂))]⟩,
       ⟨1, 2, [(((-(12 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * s + (36 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ + (24 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * s - (36 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ + (36 : K) * (v₁ : K) * c₁ * c₁ * c₁ - (v₁ : K) * c₁ * c₁ * s * s - (69 : K) * (v₁ : K) * c₁ * c₁ * s + (24 : K) * (v₂ : K) * c₁ * c₁ * c₁ * s - (36 : K) * (v₂ : K) * c₁ * c₁ * c₁ + (2 : K) * (v₂ : K) * c₁ * c₁ * s * s - (3 : K) * (v₂ : K) * c₁ * c₁ * s + (12 : K) * c₁ * c₁ * c₁ * s + c₁ * c₁ * s * s - (72 : K) * c₁ * c₁ * s - (6 : K) * c₁ * s * s)) / ((72 : K) * c₂ * s))]⟩,
       ⟨1, 1, [(((-(v₁ : K) * c₁ * c₁ * c₁ * c₁ * s + (3 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ + (2 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s - (3 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + c₁ * c₁ * c₁ * c₁ * s - (6 : K) * c₁ * c₁ * c₁ * s)) / ((24 : K) * s * c₂ * c₂ * c₂))]⟩,
       ⟨1, 1, [(((-(12 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ - (12 : K) * c₁ * c₁ * c₁ * c₁ - c₁ * c₁ * c₁ * s)) / ((72 : K) * c₂ * c₂))]⟩,
       ⟨1, 2, [((((12 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * s - (36 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ - (24 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s + (36 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (36 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ + (v₁ : K) * c₁ * c₁ * c₁ * s * s + (69 : K) * (v₁ : K) * c₁ * c₁ * c₁ * s - (24 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s + (36 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (2 : K) * (v₂ : K) * c₁ * c₁ * c₁ * s * s + (3 : K) * (v₂ : K) * c₁ * c₁ * c₁ * s - (12 : K) * c₁ * c₁ * c₁ * c₁ * s - c₁ * c₁ * c₁ * s * s + (72 : K) * c₁ * c₁ * c₁ * s + (6 : K) * c₁ * c₁ * s * s)) / ((192 : K) * c₂ * s))]⟩,
       ⟨1, 1, [(((-(12 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * s + (36 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ + (24 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s - (36 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (36 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ - (v₁ : K) * c₁ * c₁ * c₁ * s * s - (69 : K) * (v₁ : K) * c₁ * c₁ * c₁ * s + (24 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s - (36 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (2 : K) * (v₂ : K) * c₁ * c₁ * c₁ * s * s - (3 : K) * (v₂ : K) * c₁ * c₁ * c₁ * s + (12 : K) * c₁ * c₁ * c₁ * c₁ * s + c₁ * c₁ * c₁ * s * s - (72 : K) * c₁ * c₁ * c₁ * s - (6 : K) * c₁ * c₁ * s * s)) / ((96 : K) * c₂ * s * s))]⟩,
       ⟨1, 2, [(((-(12 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s + (36 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (24 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s - (36 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (36 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (v₁ : K) * c₁ * c₁ * c₁ * c₁ * s * s - (69 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * s + (24 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s - (36 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (2 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s * s - (3 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s + (12 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s + c₁ * c₁ * c₁ * c₁ * s * s - (72 : K) * c₁ * c₁ * c₁ * c₁ * s - (6 : K) * c₁ * c₁ * c₁ * s * s)) / ((288 : K) * s * c₂ * c₂ * c₂))]⟩,
       ⟨1, 1, [(((-(12 : K) * (v₁ : K) * c₁ * c₁ - (12 : K) * c₁ * c₁ - c₁ * s)) / ((18 : K)))]⟩,
       ⟨1, 1, [(((-(v₁ : K) * c₁ * c₁ * s + (3 : K) * (v₁ : K) * c₁ * c₁ + (2 : K) * (v₂ : K) * c₁ * c₁ * s - (3 : K) * (v₂ : K) * c₁ * c₁ + c₁ * c₁ * s - (6 : K) * c₁ * s)) / ((6 : K) * c₂ * s))]⟩,
       ⟨1, -1, [(((-(3 : K) * c₂ * c₂)) / (c₁ * s))]⟩,
       ⟨1, 0, [(((-(3 : K) * c₁)) / ((8 : K)))]⟩,
       ⟨1, 0, [(1 : K)]⟩,
       ⟨1, 0, [(1 : K)]⟩,
       ⟨1, 0, [(1 : K)]⟩,
       ⟨1, 0, [c₁]⟩,
       ⟨1, 0, [c₂]⟩,
       ⟨1, 0, [(1 : K)]⟩,
       ⟨1, 0, [c₁]⟩,
       ⟨1, 0, [c₂]⟩,
       ⟨1, 0, [(1 : K)]⟩,
       ⟨1, 0, [c₁]⟩,
       ⟨1, 0, [c₂]⟩,
       ⟨1, 0, [(1 : K)]⟩,
       ⟨1, 1, [((((v₁ : K) * c₁ * c₁ * s - (3 : K) * (v₁ : K) * c₁ * c₁ - (2 : K) * (v₂ : K) * c₁ * c₁ * s + (3 : K) * (v₂ : K) * c₁ * c₁ - c₁ * c₁ * s + (6 : K) * c₁ * s)) / ((4 : K) * c₂ * s))]⟩,
       ⟨1, 1, [((((15 : K) * (v₁ : K) * c₁ * s - (9 : K) * (v₁ : K) * c₁ - (6 : K) * (v₂ : K) * c₁ * s + (9 : K) * (v₂ : K) * c₁ + (9 : K) * c₁ * s + s * s + (18 : K) * s)) / ((12 : K) * s))]⟩,
       ⟨1, 2, [((((15 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * s * s - (54 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * s + (27 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ - (36 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * s * s + (90 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * s - (54 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ - (6 : K) * (v₁ : K) * c₁ * c₁ * c₁ * s * s - (18 : K) * (v₁ : K) * c₁ * c₁ * c₁ * s + (v₁ : K) * c₁ * c₁ * s * s * s + (105 : K) * (v₁ : K) * c₁ * c₁ * s * s - (108 : K) * (v₁ : K) * c₁ * c₁ * s + (12 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * s * s - (36 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * s + (27 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ - (12 : K) * (v₂ : K) * c₁ * c₁ * c₁ * s * s + (18 : K) * (v₂ : K) * c₁ * c₁ * c₁ * s - (2 : K) * (v₂ : K) * c₁ * c₁ * s * s * s - (69 : K) * (v₂ : K) * c₁ * c₁ * s * s + (108 : K) * (v₂ : K) * c₁ * c₁ * s - (9 : K) * c₁ * c₁ * c₁ * s * s - c₁ * c₁ * s * s * s + (36 : K) * c₁ * c₁ * s * s + (6 : K) * c₁ * s * s * s + (108 : K) * c₁ * s * s)) / ((72 : K) * c₂ * s * s))]⟩,
       ⟨1, 1, [(((-c₁ * c₁ * s)) / ((3 : K) * c₂ * c₂))]⟩,
       ⟨1, 1, [(((-c₁ * s)) / ((3 : K) * c₂))]⟩,
       ⟨1, 0, [(((c₁ * c₁)) / ((4 : K) * c₂ * c₂))]⟩,
       ⟨1, 0, [(((-c₁ * c₁ * c₁)) / ((6 : K) * c₂ * c₂ * c₂))]⟩,
       ⟨1, 0, [(((-(5 : K) * c₁ * c₁)) / ((12 : K) * c₂ * c₂))]⟩,
       ⟨1, 1, [(((c₁ * c₁ * c₁ * c₁ * s)) / ((12 : K) * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 2, [((((v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s - (3 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (2 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s + (3 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s + (6 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s)) / ((72 : K) * c₂ * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 2, [(((-(v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s + (3 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (2 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s - (3 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s - (6 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s)) / ((48 : K) * c₂ * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 2, [(((-(v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s + (3 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (2 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s - (3 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s - (6 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s)) / ((72 : K) * c₂ * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 2, [((((v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s - (3 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (2 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s + (3 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - c₁ * c₁ * c₁ * c₁ * c₁ * s + (6 : K) * c₁ * c₁ * c₁ * c₁ * s)) / ((72 : K) * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 2, [((((v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s - (3 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (2 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s + (3 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - c₁ * c₁ * c₁ * c₁ * c₁ * s + (6 : K) * c₁ * c₁ * c₁ * c₁ * s)) / ((72 : K) * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 0, [(((3 : K)) / ((2 : K)))]⟩,
       ⟨1, 0, [(1 : K)]⟩,
       ⟨1, 0, [(((-c₂)) / (c₁))]⟩,
       ⟨1, 0, [(((2 : K)) / ((3 : K)))]⟩,
       ⟨1, 0, [(1 : K)]⟩,
       ⟨1, 0, [(((-c₁)) / (c₂))]⟩,
       ⟨⟨1, 1, [((((12 : K) * (v₁ : K) * c₁ + (12 : K) * c₁ + s)) / ((18 : K)))]⟩, ⟨1, 1, [(((-(12 : K) * (v₁ : K) * c₁ * c₁ - (12 : K) * c₁ * c₁ - c₁ * s)) / ((18 : K)))]⟩, ⟨1, 1, [((((v₁ : K) * c₁ * s - (3 : K) * (v₁ : K) * c₁ - (2 : K) * (v₂ : K) * c₁ * s + (3 : K) * (v₂ : K) * c₁ - c₁ * s + (6 : K) * s)) / ((6 : K) * c₂ * s))]⟩, ⟨1, 1, [(((-(v₁ : K) * c₁ * c₁ * s + (3 : K) * (v₁ : K) * c₁ * c₁ + (2 : K) * (v₂ : K) * c₁ * c₁ * s - (3 : K) * (v₂ : K) * c₁ * c₁ + c₁ * c₁ * s - (6 : K) * c₁ * s)) / ((6 : K) * c₂ * s))]⟩⟩,
       ⟨⟨1, 0, [(((3 : K)) / ((2 : K)))]⟩, ⟨1, -1, [((((9 : K) * c₂)) / ((2 : K) * s))]⟩, ⟨1, 1, [(((-c₁ * s)) / ((3 : K) * c₂ * c₂))]⟩, ⟨1, 0, [(((-c₁)) / (c₂))]⟩⟩,
       ⟨⟨1, 0, [(1 : K)]⟩, ⟨1, 0, [(((-(3 : K) * c₁)) / ((8 : K)))]⟩, ⟨1, 0, [(((2 : K)) / ((3 : K) * c₂))]⟩, ⟨1, 0, [(((-c₁)) / ((4 : K) * c₂))]⟩⟩⟩ := by
  dsimp (config := { zeta := true, beta := true, iota := true, proj := true }) only [B1StepStgCond]
  try generalize h__d4 : (((15 : K) * c₁ * s * (v₁ : K)) - ((6 : K) * c₁ * s * (v₂ : K)) + ((9 : K) * c₁ * s) - ((9 : K) * c₁ * (v₁ : K)) + ((9 : K) * c₁ * (v₂ : K)) + (s * s) + ((18 : K) * s)) = d__4 at *
  try generalize h__d8 : ((c₁ * s * (v₁ : K)) - ((2 : K) * c₁ * s * (v₂ : K)) - (c₁ * s) - ((3 : K) * c₁ * (v₁ : K)) + ((3 : K) * c₁ * (v₂ : K)) + ((6 : K) * s)) = d__8 at *
  try generalize h__d10 : ((s * (v₁ : K)) - ((2 : K) * s * (v₂ : K)) - s - ((3 : K) * (v₁ : K)) + ((3 : K) * (v₂ : K))) = d__10 at *
  try generalize h__d2 : (((12 : K) * c₁ * (v₁ : K)) + ((12 : K) * c₁) + ((7 : K) * s)) = d__2 at *
  try generalize h__d6 : (((4 : K) * c₁ * (v₁ : K)) + ((4 : K) * c₁) - ((3 : K) * s)) = d__6 at *
  try generalize h__d3 : (((12 : K) * c₁ * (v₁ : K)) + ((12 : K) * c₁) + s) = d__3 at *
  try generalize h__d7 : (((4 : K) * c₁ * (v₁ : K)) + ((4 : K) * c₁) - s) = d__7 at *
  try generalize h__d5 : (((2 : K) * s) + (3 : K)) = d__5 at *
  try generalize h__d1 : ((v₁ : K) - (v₂ : K)) = d__1 at *
  try generalize h__d9 : (s - (3 : K)) = d__9 at *
  refine ⟨⟨by omega, by omega, by omega, by omega, by omega, by omega,
      by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
      by omega, by omega, by omega, by omega⟩,
     ⟨by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero (hs_nz7) (mul_ne_zero (mul_ne_zero ((by norm_num : (4 : K) ≠ 0)) hc2) hs))⟩, by b1_jp,
      (by b1_om), by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero ((by norm_num : (-2 : K) ≠ 0)) hc1) (mul_ne_zero (mul_ne_zero ((by norm_num : (3 : K) ≠ 0)) hc2) hc2))⟩, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-1 : K) ≠ 0)) hc1) hc1) hs_nz2) hs_nz7) (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (96 : K) ≠ 0)) hc2) hs) hs))⟩, by b1_jp,
      (by b1_om), by b1_jp⟩,
     ⟨⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-1 : K) ≠ 0)) hc1) hc1) hc1) hs_nz2) hs_nz7) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (288 : K) ≠ 0)) hs) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-1 : K) ≠ 0)) hc1) hc1) hc1) hs_nz2) hs_nz7) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (288 : K) ≠ 0)) hs) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-1 : K) ≠ 0)) hc1) hc1) hc1) hs_nz2) hs_nz7) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (288 : K) ≠ 0)) hs) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-1 : K) ≠ 0)) hc1) hs_nz2) hs_nz7) (mul_ne_zero (mul_ne_zero ((by norm_num : (72 : K) ≠ 0)) hc2) hs)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-1 : K) ≠ 0)) hc1) hs_nz2) hs_nz7) (mul_ne_zero (mul_ne_zero ((by norm_num : (72 : K) ≠ 0)) hc2) hs)), by b1_om, by b1_om, by b1_eq⟩,
      by b1_jp,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (hc1) hc1) (mul_ne_zero (mul_ne_zero ((by norm_num : (4 : K) ≠ 0)) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩⟩,
     ⟨by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev⟩,
     ⟨by b1_jp, ⟨by b1_om, by b1_om, by b1_om, by b1_zto, by b1_nz_goal (div_ne_zero (hs_nz3) (mul_ne_zero ((by norm_num : (12 : K) ≠ 0)) hs))⟩, by b1_jp, by b1_jp,
      by b1_jp, (by b1_om), by b1_jp,
      by b1_jp, by b1_jp, ⟨by b1_om, by b1_om, by b1_om, by b1_zto, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-5 : K) ≠ 0)) hc1) hc1) (mul_ne_zero (mul_ne_zero ((by norm_num : (12 : K) ≠ 0)) hc2) hc2))⟩, by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_zto, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hs) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (12 : K) ≠ 0)) hc2) hc2) hc2) hc2))⟩, by b1_jp,
      (by b1_om), by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-1 : K) ≠ 0)) hc1) hc1) hc1) hc1) hc1) hs_nz7) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (48 : K) ≠ 0)) hc2) hc2) hc2) hc2) hc2))⟩, by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp⟩,
     ⟨⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-1 : K) ≠ 0)) hc1) hc1) hc1) hc1) hc1) hs_nz7) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (72 : K) ≠ 0)) hc2) hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-1 : K) ≠ 0)) hc1) hc1) hc1) hc1) hc1) hs_nz7) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (72 : K) ≠ 0)) hc2) hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-1 : K) ≠ 0)) hc1) hc1) hc1) hc1) hc1) hs_nz7) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (72 : K) ≠ 0)) hc2) hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero ((by norm_num : (3 : K) ≠ 0)) ((by norm_num : (2 : K) ≠ 0))), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (by norm_num : (1 : K) ≠ 0), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero ((by norm_num : (-1 : K) ≠ 0)) hc2) (hc1)), by b1_om, by b1_om, by b1_eq⟩,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp⟩⟩

set_option linter.unusedVariables false in
set_option maxHeartbeats 2400000 in
private theorem c1b_D1_Bp_R0_cond {K : Type u} [Field K] [CharZero K]
    (v₁ v₂ v₃ : ℤ) {c₁ c₂ s : K}
    (hc1 : c₁ ≠ 0) (hc2 : c₂ ≠ 0) (hs : s ≠ 0)
    (hv2 : 0 ≤ v₂)
    (hv3 : v₃ = v₁ + 1)
    (hneq : v₁ ≠ v₂)
    (hv_nz1 : ((v₁ : K) - (v₂ : K)) ≠ 0)
    (hs_nz1 : (((12 : K) * c₁ * (v₁ : K)) + ((12 : K) * c₁) + ((7 : K) * s)) ≠ 0)
    (hs_nz2 : (((12 : K) * c₁ * (v₁ : K)) + ((12 : K) * c₁) + s) ≠ 0)
    (hs_nz3 : (((15 : K) * c₁ * s * (v₁ : K)) - ((6 : K) * c₁ * s * (v₂ : K)) + ((9 : K) * c₁ * s) - ((9 : K) * c₁ * (v₁ : K)) + ((9 : K) * c₁ * (v₂ : K)) + (s * s) + ((18 : K) * s)) ≠ 0)
    (hs_nz4 : (((2 : K) * s) + (3 : K)) ≠ 0)
    (hs_nz5 : (((4 : K) * c₁ * (v₁ : K)) + ((4 : K) * c₁) - ((3 : K) * s)) ≠ 0)
    (hs_nz6 : (((4 : K) * c₁ * (v₁ : K)) + ((4 : K) * c₁) - s) ≠ 0)
    (hs_nz7 : ((c₁ * s * (v₁ : K)) - ((2 : K) * c₁ * s * (v₂ : K)) - (c₁ * s) - ((3 : K) * c₁ * (v₁ : K)) + ((3 : K) * c₁ * (v₂ : K)) + ((6 : K) * s)) ≠ 0)
    (hs_nz8 : (s - (3 : K)) ≠ 0)
    (hs_nz9 : ((s * (v₁ : K)) - ((2 : K) * s * (v₂ : K)) - s - ((3 : K) * (v₁ : K)) + ((3 : K) * (v₂ : K))) ≠ 0) :
    B1StepStgCond ⟨.XE (.TL), .XR, .XE (.TL), .XL, .XL, .XE (.TR), .XL, .XE (.TL), .XR, .XE (.TE 0), .XE (.TE 0), .XL, .XE (.TR), .XL, .XL, .XL⟩ (v₁) (v₂) (v₁ + 1) (c₁) c₂
      ⟨(-v₁ - 1), 0, (-v₂), (v₁ - v₂)⟩ ⟨(-v₁ - 1), 0, (-v₂), (v₁ - v₂)⟩ ⟨(-v₁ - 1), 0, (-v₂), (v₁ - v₂)⟩
      ⟨⟨4, 1, [s]⟩, ⟨3, 1, [(((-c₁ * s)) / ((2 : K))), (((c₁ * s * s)) / ((4 : K))), (((-c₁ * s * s * s)) / ((8 : K)))]⟩, ⟨4, 0, [(((1 : K)) / (c₂))]⟩, ⟨3, 0, [(((-c₁)) / ((2 : K) * c₂)), (((c₁ * s)) / ((4 : K) * c₂)), (((-c₁ * s * s)) / ((8 : K) * c₂))]⟩⟩
      ⟨⟨4, 1, [(3 : K)]⟩, ⟨3, 1, [(((-(3 : K) * c₁)) / ((2 : K))), ((((9 : K) * c₁)) / ((4 : K))), (((-(27 : K) * c₁)) / ((8 : K)))]⟩, ⟨4, 0, [(((1 : K)) / (c₂))]⟩, ⟨3, 0, [(((-c₁)) / ((2 : K) * c₂)), ((((3 : K) * c₁)) / ((4 : K) * c₂)), (((-(9 : K) * c₁)) / ((8 : K) * c₂))]⟩⟩
      ⟨⟨4, 1, [(3 : K)]⟩, ⟨3, 1, [(-c₁), c₁, (-c₁)]⟩, ⟨4, 0, [(((2 : K)) / (c₂))]⟩, ⟨3, 0, [(((-(2 : K) * c₁)) / ((3 : K) * c₂)), ((((2 : K) * c₁)) / ((3 : K) * c₂)), (((-(2 : K) * c₁)) / ((3 : K) * c₂))]⟩⟩
      ⟨(-v₁ - 1), (-v₁ + v₃ - 1), (-v₂), (-v₂ + v₃ - 1)⟩ ⟨(-v₁ - 1), (v₂ + 1), (-2 * v₂ - 1), (v₁ - v₂)⟩ ⟨(-v₃), (v₁ - v₃ + 1), (-v₂), (v₁ - v₂)⟩
      ⟨⟨3, 1, [(((-c₁ * s)) / ((2 : K) * c₂)), (((c₁ * s * s)) / ((4 : K) * c₂)), (((-c₁ * s * s * s)) / ((8 : K) * c₂))]⟩,
       ⟨3, 1, [(((-(3 : K) * c₁)) / ((2 : K) * c₂)), ((((9 : K) * c₁)) / ((4 : K) * c₂)), (((-(27 : K) * c₁)) / ((8 : K) * c₂))]⟩,
       ⟨3, 1, [(((-(2 : K) * c₁)) / (c₂)), ((((2 : K) * c₁)) / (c₂)), (((-(2 : K) * c₁)) / (c₂))]⟩,
       ⟨3, 2, [((3 : K) * s)]⟩,
       ⟨3, 1, [(((3 : K)) / (c₂)), (((-c₁ * s)) / (c₂)), (((c₁ * s)) / (c₂))]⟩,
       ⟨3, 1, [(((-(2 : K) * c₁ * s)) / ((3 : K) * c₂ * c₂)), ((((2 : K) * c₁ * s)) / ((3 : K) * c₂ * c₂)), (((-(2 : K) * c₁ * s)) / ((3 : K) * c₂ * c₂))]⟩,
       ⟨3, 0, [(((-c₁)) / (c₂ * c₂)), ((((2 : K) * c₁ * c₁ * s + (3 : K) * c₁ * s)) / ((6 : K) * c₂ * c₂)), (((-(2 : K) * c₁ * c₁ * s * s - (4 : K) * c₁ * c₁ * s - (3 : K) * c₁ * s * s)) / ((12 : K) * c₂ * c₂))]⟩,
       ⟨3, 0, [(((c₁ * c₁)) / ((3 : K) * c₂ * c₂)), (((-(5 : K) * c₁ * c₁)) / ((6 : K) * c₂ * c₂)), ((((19 : K) * c₁ * c₁)) / ((12 : K) * c₂ * c₂))]⟩,
       ⟨3, 3, [(((-(9 : K) * c₁ * s)) / ((2 : K) * c₂)), ((((9 : K) * c₁ * s * s)) / ((4 : K) * c₂)), (((-(9 : K) * c₁ * s * s * s)) / ((8 : K) * c₂))]⟩,
       ⟨3, 1, [(((-c₁ * c₁ * c₁)) / ((2 : K) * c₂ * c₂ * c₂)), (((c₁ * c₁ * c₁ * s + (5 : K) * c₁ * c₁ * c₁)) / ((4 : K) * c₂ * c₂ * c₂)), (((-c₁ * c₁ * c₁ * s * s - (5 : K) * c₁ * c₁ * c₁ * s - (19 : K) * c₁ * c₁ * c₁)) / ((8 : K) * c₂ * c₂ * c₂))]⟩,
       ⟨3, 2, [(((-c₁ * c₁ * c₁ * s)) / ((2 : K) * c₂ * c₂)), (((c₁ * c₁ * c₁ * s * s + (5 : K) * c₁ * c₁ * c₁ * s)) / ((4 : K) * c₂ * c₂)), (((-c₁ * c₁ * c₁ * s * s * s - (5 : K) * c₁ * c₁ * c₁ * s * s - (19 : K) * c₁ * c₁ * c₁ * s)) / ((8 : K) * c₂ * c₂))]⟩,
       ⟨3, 3, [((((3 : K) * c₁ * c₁ * s)) / ((2 : K) * c₂)), (((-(15 : K) * c₁ * c₁ * s)) / ((4 : K) * c₂)), ((((57 : K) * c₁ * c₁ * s)) / ((8 : K) * c₂))]⟩,
       ⟨3, 2, [(((-(9 : K) * c₁ * c₁)) / ((4 : K) * c₂)), (((-(6 : K) * c₁ * c₁ * c₁ * s + (9 : K) * c₁ * c₁ * s + (27 : K) * c₁ * c₁)) / ((8 : K) * c₂)), ((((6 : K) * c₁ * c₁ * c₁ * s * s + (30 : K) * c₁ * c₁ * c₁ * s - (9 : K) * c₁ * c₁ * s * s - (27 : K) * c₁ * c₁ * s - (81 : K) * c₁ * c₁)) / ((16 : K) * c₂))]⟩,
       ⟨3, 3, [(((-(3 : K) * c₁ * c₁ * c₁ * s)) / ((2 : K) * c₂ * c₂ * c₂)), ((((3 : K) * c₁ * c₁ * c₁ * s * s + (15 : K) * c₁ * c₁ * c₁ * s)) / ((4 : K) * c₂ * c₂ * c₂)), (((-(3 : K) * c₁ * c₁ * c₁ * s * s * s - (15 : K) * c₁ * c₁ * c₁ * s * s - (57 : K) * c₁ * c₁ * c₁ * s)) / ((8 : K) * c₂ * c₂ * c₂))]⟩,
       ⟨3, 2, [(((-(3 : K) * c₁ * s)) / ((2 : K))), ((((3 : K) * c₁ * s * s)) / ((4 : K))), (((-(3 : K) * c₁ * s * s * s)) / ((8 : K)))]⟩,
       ⟨3, 1, [(((-(3 : K) * c₁)) / ((2 : K) * c₂)), ((((3 : K) * c₁ * s)) / ((4 : K) * c₂)), (((-(3 : K) * c₁ * s * s)) / ((8 : K) * c₂))]⟩,
       ⟨3, -1, [(((-(3 : K) * c₂ * c₂)) / ((2 : K) * c₁ * s)), (((-c₁ * c₂ * c₂ * s - (3 : K) * c₂ * c₂)) / ((2 : K) * c₁ * s))]⟩,
       ⟨3, 0, [(((-c₁)) / ((3 : K))), (((-c₁ * s + (5 : K) * c₁)) / ((6 : K))), ((((5 : K) * c₁ * s - (19 : K) * c₁)) / ((12 : K)))]⟩,
       ⟨3, 0, [(1 : K), (((-c₁ * s)) / ((3 : K))), (((c₁ * s)) / ((3 : K)))]⟩,
       ⟨3, 0, [(1 : K), (((c₁ * s)) / ((3 : K))), (((-c₁ * s)) / ((3 : K)))]⟩,
       ⟨3, 0, [(1 : K), (((-c₁ * s)) / ((3 : K))), (((c₁ * s)) / ((3 : K)))]⟩,
       ⟨3, 0, [c₁, (((-(v₁ : K) * c₁ * c₁ * s)) / ((3 : K))), ((((v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * s * s - (v₁ : K) * c₁ * c₁ * c₁ * s * s + (6 : K) * (v₁ : K) * c₁ * c₁ * s)) / ((18 : K)))]⟩,
       ⟨2, 0, [c₂, (((-(v₂ : K) * c₁ * c₂ * s)) / ((3 : K)))]⟩,
       ⟨1, 0, [(1 : K)]⟩,
       ⟨3, 0, [c₁, ((((v₁ : K) * c₁ * c₁ * s)) / ((3 : K))), ((((v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * s * s - (v₁ : K) * c₁ * c₁ * c₁ * s * s - (6 : K) * (v₁ : K) * c₁ * c₁ * s)) / ((18 : K)))]⟩,
       ⟨3, 0, [c₂, ((((v₂ : K) * c₁ * c₂ * s)) / ((3 : K))), ((((v₂ : K) * (v₂ : K) * c₁ * c₁ * c₂ * s * s - (v₂ : K) * c₁ * c₁ * c₂ * s * s - (6 : K) * (v₂ : K) * c₁ * c₂ * s)) / ((18 : K)))]⟩,
       ⟨1, 0, [(1 : K)]⟩,
       ⟨3, 0, [c₁, (((-(v₁ : K) * c₁ * c₁ * s)) / ((3 : K))), ((((v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * s * s - (v₁ : K) * c₁ * c₁ * c₁ * s * s + (6 : K) * (v₁ : K) * c₁ * c₁ * s)) / ((18 : K)))]⟩,
       ⟨3, 0, [c₂, (((-(v₂ : K) * c₁ * c₂ * s)) / ((3 : K))), ((((v₂ : K) * (v₂ : K) * c₁ * c₁ * c₂ * s * s - (v₂ : K) * c₁ * c₁ * c₂ * s * s + (6 : K) * (v₂ : K) * c₁ * c₂ * s)) / ((18 : K)))]⟩,
       ⟨3, 0, [(1 : K), (((-(v₁ : K) * c₁ * s - c₁ * s)) / ((3 : K))), ((((v₁ : K) * (v₁ : K) * c₁ * c₁ * s * s + (v₁ : K) * c₁ * c₁ * s * s + (6 : K) * (v₁ : K) * c₁ * s + (6 : K) * c₁ * s)) / ((18 : K)))]⟩,
       ⟨3, 1, [((((3 : K) * c₁)) / (c₂)), (((-(v₁ : K) * c₁ * c₁ * s - c₁ * c₁ * s)) / (c₂)), ((((v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * s * s + (v₁ : K) * c₁ * c₁ * c₁ * s * s + (6 : K) * (v₁ : K) * c₁ * c₁ * s + (6 : K) * c₁ * c₁ * s)) / ((6 : K) * c₂))]⟩,
       ⟨2, 1, [(3 : K), (-(v₂ : K) * c₁ * s - c₁ * s + (3 : K) * s)]⟩,
       ⟨2, 2, [((((9 : K) * c₁)) / ((2 : K) * c₂)), (((-(6 : K) * (v₂ : K) * c₁ * c₁ * s - (6 : K) * c₁ * c₁ * s + (9 : K) * c₁ * s)) / ((4 : K) * c₂))]⟩,
       ⟨3, 1, [(((-(2 : K) * c₁ * c₁ * s)) / ((3 : K) * c₂ * c₂)), (((-(2 : K) * (v₁ : K) * c₁ * c₁ * c₁ * s * s + (6 : K) * c₁ * c₁ * s)) / ((9 : K) * c₂ * c₂)), (((-(v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * s * s * s + (v₁ : K) * c₁ * c₁ * c₁ * c₁ * s * s * s + (12 : K) * (v₁ : K) * c₁ * c₁ * c₁ * s * s - (18 : K) * c₁ * c₁ * s)) / ((27 : K) * c₂ * c₂))]⟩,
       ⟨3, 1, [(((-(2 : K) * c₁ * s)) / ((3 : K) * c₂)), (((-(2 : K) * (v₂ : K) * c₁ * c₁ * s * s + (6 : K) * c₁ * s)) / ((9 : K) * c₂)), (((-(v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * s * s * s + (v₂ : K) * c₁ * c₁ * c₁ * s * s * s + (12 : K) * (v₂ : K) * c₁ * c₁ * s * s - (18 : K) * c₁ * s)) / ((27 : K) * c₂))]⟩,
       ⟨3, 0, [(((c₁ * c₁)) / ((3 : K) * c₂ * c₂)), (((-(2 : K) * (v₁ : K) * c₁ * c₁ * c₁ * s - (2 : K) * c₁ * c₁ * c₁ * s - (15 : K) * c₁ * c₁)) / ((18 : K) * c₂ * c₂)), ((((2 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * s * s + (2 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * s * s + (42 : K) * (v₁ : K) * c₁ * c₁ * c₁ * s + (42 : K) * c₁ * c₁ * c₁ * s + (171 : K) * c₁ * c₁)) / ((108 : K) * c₂ * c₂))]⟩,
       ⟨3, 0, [(((-c₁ * c₁ * c₁)) / ((3 : K) * c₂ * c₂ * c₂)), ((((2 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s + (2 : K) * c₁ * c₁ * c₁ * c₁ * s + (3 : K) * c₁ * c₁ * c₁ * s + (15 : K) * c₁ * c₁ * c₁)) / ((18 : K) * c₂ * c₂ * c₂)), (((-(2 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (2 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (6 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s * s - (42 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s - (6 : K) * c₁ * c₁ * c₁ * c₁ * s * s - (42 : K) * c₁ * c₁ * c₁ * c₁ * s - (9 : K) * c₁ * c₁ * c₁ * s * s - (45 : K) * c₁ * c₁ * c₁ * s - (171 : K) * c₁ * c₁ * c₁)) / ((108 : K) * c₂ * c₂ * c₂))]⟩,
       ⟨3, 0, [(((-(2 : K) * c₁ * c₁)) / ((3 : K) * c₂ * c₂)), ((((2 : K) * (v₁ : K) * c₁ * c₁ * c₁ * s + (2 : K) * c₁ * c₁ * c₁ * s + (3 : K) * c₁ * c₁ * s - (5 : K) * c₁ * c₁)) / ((6 : K) * c₂ * c₂)), (((-(2 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * s * s - (2 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * s * s - (6 : K) * (v₁ : K) * c₁ * c₁ * c₁ * s * s - (12 : K) * (v₁ : K) * c₁ * c₁ * c₁ * s - (6 : K) * c₁ * c₁ * c₁ * s * s - (12 : K) * c₁ * c₁ * c₁ * s - (9 : K) * c₁ * c₁ * s * s + (57 : K) * c₁ * c₁)) / ((36 : K) * c₂ * c₂))]⟩,
       ⟨3, 1, [((((2 : K) * c₁ * c₁ * c₁ * c₁ * s)) / ((9 : K) * c₂ * c₂ * c₂ * c₂)), (((-(2 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (4 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (6 : K) * c₁ * c₁ * c₁ * c₁ * s * s + (24 : K) * c₁ * c₁ * c₁ * c₁ * s)) / ((27 : K) * c₂ * c₂ * c₂ * c₂)), (((-(2 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s - (10 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s + (54 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s + (4 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s + (12 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s + (18 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s + (18 : K) * c₁ * c₁ * c₁ * c₁ * s * s * s - (9 : K) * c₁ * c₁ * c₁ * c₁ * s * s - (486 : K) * c₁ * c₁ * c₁ * c₁ * s)) / ((162 : K) * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨3, 2, [(((c₁ * c₁ * c₁ * c₁ * c₁ * s)) / ((3 : K) * c₂ * c₂ * c₂ * c₂ * c₂)), (((-(2 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (3 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (21 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s)) / ((18 : K) * c₂ * c₂ * c₂ * c₂ * c₂)), (((-(4 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s + (6 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s + (54 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s + (9 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s + (63 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s + (297 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s)) / ((108 : K) * c₂ * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨3, 2, [(((-(2 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s)) / ((3 : K) * c₂ * c₂ * c₂ * c₂ * c₂)), ((((4 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s + (6 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s + (6 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (15 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s)) / ((9 : K) * c₂ * c₂ * c₂ * c₂ * c₂)), (((-(4 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s - (4 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s - (12 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s - (18 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (4 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s - (18 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (8 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s - (24 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s - (18 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (18 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s + (36 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s + (297 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s)) / ((54 : K) * c₂ * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨3, 2, [(((-c₁ * c₁ * c₁ * c₁ * c₁ * s)) / ((3 : K) * c₂ * c₂ * c₂ * c₂ * c₂)), ((((2 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s + (4 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s + (9 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (24 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s)) / ((18 : K) * c₂ * c₂ * c₂ * c₂ * c₂)), ((((2 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s + (10 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s - (6 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s - (54 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (4 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s - (24 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s - (18 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (45 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s + (81 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s + (486 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s)) / ((108 : K) * c₂ * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨3, 2, [(((c₁ * c₁ * c₁ * c₁ * s)) / ((3 : K) * c₂ * c₂ * c₂ * c₂)), (((-(2 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s + (2 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (2 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (3 : K) * c₁ * c₁ * c₁ * c₁ * s * s - (21 : K) * c₁ * c₁ * c₁ * c₁ * s)) / ((18 : K) * c₂ * c₂ * c₂ * c₂)), ((((2 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s - (4 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s + (2 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s + (6 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s + (54 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s + (2 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s - (6 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s - (6 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s - (54 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s + (6 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s + (54 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s + (9 : K) * c₁ * c₁ * c₁ * c₁ * s * s * s + (63 : K) * c₁ * c₁ * c₁ * c₁ * s * s + (297 : K) * c₁ * c₁ * c₁ * c₁ * s)) / ((108 : K) * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨3, 2, [(((c₁ * c₁ * c₁ * c₁ * s)) / ((3 : K) * c₂ * c₂ * c₂ * c₂)), (((-(2 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s + (2 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (2 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (3 : K) * c₁ * c₁ * c₁ * c₁ * s * s - (21 : K) * c₁ * c₁ * c₁ * c₁ * s)) / ((18 : K) * c₂ * c₂ * c₂ * c₂)), ((((2 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s - (4 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s + (2 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s + (6 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s + (54 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s + (2 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s - (6 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s - (6 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s - (54 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s + (6 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s + (54 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s + (9 : K) * c₁ * c₁ * c₁ * c₁ * s * s * s + (63 : K) * c₁ * c₁ * c₁ * c₁ * s * s + (297 : K) * c₁ * c₁ * c₁ * c₁ * s)) / ((108 : K) * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨3, 0, [(2 : K), (((-(4 : K) * (v₁ : K) * c₁ * s - (4 : K) * c₁ * s - (3 : K) * s + (36 : K))) / ((3 : K))), ((((2 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * s * s - (33 : K) * (v₁ : K) * c₁ * s + (2 : K) * (v₂ : K) * c₁ * c₁ * s * s + (9 : K) * (v₂ : K) * c₁ * s - (24 : K) * c₁ * s - (27 : K) * s + (81 : K))) / ((9 : K)))]⟩,
       ⟨3, 0, [(1 : K), (((-(2 : K) * (v₁ : K) * c₁ * s - (2 : K) * c₁ * s - (6 : K) * s + (45 : K))) / ((6 : K))), (((-(2 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * s * s - (10 : K) * (v₁ : K) * c₁ * c₁ * s * s + (12 : K) * (v₁ : K) * c₁ * s + (4 : K) * (v₂ : K) * c₁ * c₁ * s * s - (4 : K) * c₁ * c₁ * s * s + (12 : K) * c₁ * s + (18 : K) * s * s - (135 : K) * s + (162 : K))) / ((36 : K)))]⟩,
       ⟨3, 0, [(((-c₂)) / (c₁)), ((((v₁ : K) * c₂ * s - (v₂ : K) * c₂ * s)) / ((3 : K))), (((-(v₁ : K) * (v₁ : K) * c₁ * c₂ * s * s + (2 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₂ * s * s - (v₁ : K) * c₁ * c₂ * s * s - (6 : K) * (v₁ : K) * c₂ * s - (v₂ : K) * (v₂ : K) * c₁ * c₂ * s * s + (v₂ : K) * c₁ * c₂ * s * s + (6 : K) * (v₂ : K) * c₂ * s)) / ((18 : K)))]⟩,
       ⟨1, 0, [(((1 : K)) / ((2 : K)))]⟩,
       ⟨1, 0, [(1 : K)]⟩,
       ⟨3, 0, [(((-c₁)) / (c₂)), (((-(v₁ : K) * c₁ * c₁ * s + (v₂ : K) * c₁ * c₁ * s)) / ((3 : K) * c₂)), (((-(v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * s * s + (2 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * s * s + (v₁ : K) * c₁ * c₁ * c₁ * s * s + (6 : K) * (v₁ : K) * c₁ * c₁ * s - (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * s * s - (v₂ : K) * c₁ * c₁ * c₁ * s * s - (6 : K) * (v₂ : K) * c₁ * c₁ * s)) / ((18 : K) * c₂))]⟩,
       ⟨⟨1, 2, [((((3 : K) * s)) / ((2 : K)))]⟩, ⟨1, 2, [(((-(3 : K) * c₁ * s)) / ((2 : K)))]⟩, ⟨1, 1, [(((3 : K)) / ((2 : K) * c₂))]⟩, ⟨1, 1, [(((-(3 : K) * c₁)) / ((2 : K) * c₂))]⟩⟩,
       ⟨⟨3, 0, [(2 : K), (((-(4 : K) * (v₁ : K) * c₁ * s - (4 : K) * c₁ * s - (3 : K) * s + (36 : K))) / ((3 : K))), ((((2 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * s * s - (33 : K) * (v₁ : K) * c₁ * s + (2 : K) * (v₂ : K) * c₁ * c₁ * s * s + (9 : K) * (v₂ : K) * c₁ * s - (24 : K) * c₁ * s - (27 : K) * s + (81 : K))) / ((9 : K)))]⟩, ⟨3, -1, [((((3 : K) * c₂)) / (s)), (((-(2 : K) * (v₁ : K) * c₁ * c₂ * s - (2 : K) * (v₂ : K) * c₁ * c₂ * s - (2 : K) * c₁ * c₂ * s - (3 : K) * c₂ * s + (42 : K) * c₂)) / ((2 : K) * s)), (((-(v₁ : K) * (v₁ : K) * c₁ * c₁ * c₂ * s * s + (2 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₂ * s * s - (7 : K) * (v₁ : K) * c₁ * c₁ * c₂ * s * s - (3 : K) * (v₁ : K) * c₁ * c₂ * s * s - (9 : K) * (v₁ : K) * c₁ * c₂ * s + (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₂ * s * s + (5 : K) * (v₂ : K) * c₁ * c₁ * c₂ * s * s + (3 : K) * (v₂ : K) * c₁ * c₂ * s * s - (27 : K) * (v₂ : K) * c₁ * c₂ * s - (4 : K) * c₁ * c₁ * c₂ * s * s - (3 : K) * c₁ * c₂ * s * s - (36 : K) * c₂ * s + (189 : K) * c₂)) / ((6 : K) * s))]⟩, ⟨3, 1, [(((-(2 : K) * c₁ * s)) / ((3 : K) * c₂ * c₂)), ((((2 : K) * c₁ * s)) / ((3 : K) * c₂ * c₂)), (((-(2 : K) * c₁ * s)) / ((3 : K) * c₂ * c₂))]⟩, ⟨3, 0, [(((-c₁)) / (c₂)), (((-(v₁ : K) * c₁ * c₁ * s + (v₂ : K) * c₁ * c₁ * s)) / ((3 : K) * c₂)), (((-(v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * s * s + (2 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * s * s + (v₁ : K) * c₁ * c₁ * c₁ * s * s + (6 : K) * (v₁ : K) * c₁ * c₁ * s - (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * s * s - (v₂ : K) * c₁ * c₁ * c₁ * s * s - (6 : K) * (v₂ : K) * c₁ * c₁ * s)) / ((18 : K) * c₂))]⟩⟩,
       ⟨⟨3, 0, [(1 : K), (((-(2 : K) * (v₁ : K) * c₁ * s - (2 : K) * c₁ * s - (6 : K) * s + (45 : K))) / ((6 : K))), (((-(2 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * s * s - (10 : K) * (v₁ : K) * c₁ * c₁ * s * s + (12 : K) * (v₁ : K) * c₁ * s + (4 : K) * (v₂ : K) * c₁ * c₁ * s * s - (4 : K) * c₁ * c₁ * s * s + (12 : K) * c₁ * s + (18 : K) * s * s - (135 : K) * s + (162 : K))) / ((36 : K)))]⟩, ⟨3, 0, [(((-c₁)) / ((3 : K))), ((((2 : K) * (v₁ : K) * c₁ * c₁ * s + (2 : K) * c₁ * c₁ * s + (3 : K) * c₁ * s - (30 : K) * c₁)) / ((18 : K))), ((((2 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * s * s + (10 : K) * (v₁ : K) * c₁ * c₁ * c₁ * s * s + (6 : K) * (v₁ : K) * c₁ * c₁ * s * s - (42 : K) * (v₁ : K) * c₁ * c₁ * s - (4 : K) * (v₂ : K) * c₁ * c₁ * c₁ * s * s + (4 : K) * c₁ * c₁ * c₁ * s * s + (6 : K) * c₁ * c₁ * s * s - (42 : K) * c₁ * c₁ * s - (45 : K) * c₁ * s + (342 : K) * c₁)) / ((108 : K)))]⟩, ⟨3, 0, [(((1 : K)) / (c₂)), (((-(2 : K) * (v₁ : K) * c₁ * s + (2 : K) * (v₂ : K) * c₁ * s - (2 : K) * c₁ * s - (3 : K) * s)) / ((6 : K) * c₂)), ((((2 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * s * s - (4 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * s * s + (6 : K) * (v₁ : K) * c₁ * c₁ * s * s + (6 : K) * (v₁ : K) * c₁ * s * s + (12 : K) * (v₁ : K) * c₁ * s + (2 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * s * s - (6 : K) * (v₂ : K) * c₁ * c₁ * s * s - (6 : K) * (v₂ : K) * c₁ * s * s - (12 : K) * (v₂ : K) * c₁ * s + (6 : K) * c₁ * s * s + (12 : K) * c₁ * s + (9 : K) * s * s)) / ((36 : K) * c₂))]⟩, ⟨3, 0, [(((-c₁)) / ((3 : K) * c₂)), ((((2 : K) * (v₁ : K) * c₁ * c₁ * s - (2 : K) * (v₂ : K) * c₁ * c₁ * s + (15 : K) * c₁)) / ((18 : K) * c₂)), (((-(2 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * s * s + (4 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * s * s - (2 : K) * (v₁ : K) * c₁ * c₁ * c₁ * s * s - (42 : K) * (v₁ : K) * c₁ * c₁ * s - (2 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * s * s + (2 : K) * (v₂ : K) * c₁ * c₁ * c₁ * s * s + (42 : K) * (v₂ : K) * c₁ * c₁ * s - (171 : K) * c₁)) / ((108 : K) * c₂))]⟩⟩⟩ := by
  dsimp (config := { zeta := true, beta := true, iota := true, proj := true }) only [B1StepStgCond]
  try generalize h__d4 : (((15 : K) * c₁ * s * (v₁ : K)) - ((6 : K) * c₁ * s * (v₂ : K)) + ((9 : K) * c₁ * s) - ((9 : K) * c₁ * (v₁ : K)) + ((9 : K) * c₁ * (v₂ : K)) + (s * s) + ((18 : K) * s)) = d__4 at *
  try generalize h__d8 : ((c₁ * s * (v₁ : K)) - ((2 : K) * c₁ * s * (v₂ : K)) - (c₁ * s) - ((3 : K) * c₁ * (v₁ : K)) + ((3 : K) * c₁ * (v₂ : K)) + ((6 : K) * s)) = d__8 at *
  try generalize h__d10 : ((s * (v₁ : K)) - ((2 : K) * s * (v₂ : K)) - s - ((3 : K) * (v₁ : K)) + ((3 : K) * (v₂ : K))) = d__10 at *
  try generalize h__d2 : (((12 : K) * c₁ * (v₁ : K)) + ((12 : K) * c₁) + ((7 : K) * s)) = d__2 at *
  try generalize h__d6 : (((4 : K) * c₁ * (v₁ : K)) + ((4 : K) * c₁) - ((3 : K) * s)) = d__6 at *
  try generalize h__d3 : (((12 : K) * c₁ * (v₁ : K)) + ((12 : K) * c₁) + s) = d__3 at *
  try generalize h__d7 : (((4 : K) * c₁ * (v₁ : K)) + ((4 : K) * c₁) - s) = d__7 at *
  try generalize h__d5 : (((2 : K) * s) + (3 : K)) = d__5 at *
  try generalize h__d1 : ((v₁ : K) - (v₂ : K)) = d__1 at *
  try generalize h__d9 : (s - (3 : K)) = d__9 at *
  refine ⟨⟨by omega, by omega, by omega, by omega, by omega, by omega,
      by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
      by omega, by omega, by omega, by omega⟩,
     ⟨by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero ((by norm_num : (3 : K) ≠ 0)) (hc2))⟩, by b1_jp,
      (by b1_om), by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero ((by norm_num : (-1 : K) ≠ 0)) hc1) (mul_ne_zero (hc2) hc2))⟩, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-9 : K) ≠ 0)) hc1) hc1) (mul_ne_zero ((by norm_num : (4 : K) ≠ 0)) hc2))⟩, by b1_jp,
      (by b1_om), by b1_jp⟩,
     ⟨⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-3 : K) ≠ 0)) hs) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (2 : K) ≠ 0)) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-3 : K) ≠ 0)) hs) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (2 : K) ≠ 0)) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-3 : K) ≠ 0)) hs) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (2 : K) ≠ 0)) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-9 : K) ≠ 0)) hc1) hs) (mul_ne_zero ((by norm_num : (2 : K) ≠ 0)) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-9 : K) ≠ 0)) hc1) hs) (mul_ne_zero ((by norm_num : (2 : K) ≠ 0)) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      by b1_jp,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (hc1) hc1) (mul_ne_zero (mul_ne_zero ((by norm_num : (3 : K) ≠ 0)) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩⟩,
     ⟨by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev⟩,
     ⟨by b1_jp, ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (by norm_num : (3 : K) ≠ 0)⟩, by b1_jp, by b1_jp,
      by b1_jp, (by b1_om), by b1_jp,
      by b1_jp, by b1_jp, ⟨by b1_om, by b1_om, by b1_om, by b1_zto, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-2 : K) ≠ 0)) hc1) hc1) (mul_ne_zero (mul_ne_zero ((by norm_num : (3 : K) ≠ 0)) hc2) hc2))⟩, by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_zto, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (2 : K) ≠ 0)) hs) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (9 : K) ≠ 0)) hc2) hc2) hc2) hc2))⟩, by b1_jp,
      (by b1_om), by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-2 : K) ≠ 0)) hs) hc1) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (3 : K) ≠ 0)) hc2) hc2) hc2) hc2) hc2))⟩, by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp⟩,
     ⟨⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-1 : K) ≠ 0)) hs) hc1) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (3 : K) ≠ 0)) hc2) hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-1 : K) ≠ 0)) hs) hc1) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (3 : K) ≠ 0)) hc2) hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-1 : K) ≠ 0)) hs) hc1) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (3 : K) ≠ 0)) hc2) hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (by norm_num : (2 : K) ≠ 0), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (by norm_num : (1 : K) ≠ 0), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero ((by norm_num : (-1 : K) ≠ 0)) hc2) (hc1)), by b1_om, by b1_om, by b1_eq⟩,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp⟩⟩

set_option linter.unusedVariables false in
set_option maxHeartbeats 2400000 in
private theorem c1b_D1_Bp_R1_cond {K : Type u} [Field K] [CharZero K]
    (v₁ v₂ v₃ : ℤ) {c₁ c₂ s : K}
    (hc1 : c₁ ≠ 0) (hc2 : c₂ ≠ 0) (hs : s ≠ 0)
    (hv2 : 0 ≤ v₂)
    (hv3 : v₃ = v₁ + 1)
    (hneq : v₁ ≠ v₂)
    (hv_nz1 : ((v₁ : K) - (v₂ : K)) ≠ 0)
    (hs_nz1 : (((12 : K) * c₁ * (v₁ : K)) + ((12 : K) * c₁) + ((7 : K) * s)) ≠ 0)
    (hs_nz2 : (((12 : K) * c₁ * (v₁ : K)) + ((12 : K) * c₁) + s) ≠ 0)
    (hs_nz3 : (((15 : K) * c₁ * s * (v₁ : K)) - ((6 : K) * c₁ * s * (v₂ : K)) + ((9 : K) * c₁ * s) - ((9 : K) * c₁ * (v₁ : K)) + ((9 : K) * c₁ * (v₂ : K)) + (s * s) + ((18 : K) * s)) ≠ 0)
    (hs_nz4 : (((2 : K) * s) + (3 : K)) ≠ 0)
    (hs_nz5 : (((4 : K) * c₁ * (v₁ : K)) + ((4 : K) * c₁) - ((3 : K) * s)) ≠ 0)
    (hs_nz6 : (((4 : K) * c₁ * (v₁ : K)) + ((4 : K) * c₁) - s) ≠ 0)
    (hs_nz7 : ((c₁ * s * (v₁ : K)) - ((2 : K) * c₁ * s * (v₂ : K)) - (c₁ * s) - ((3 : K) * c₁ * (v₁ : K)) + ((3 : K) * c₁ * (v₂ : K)) + ((6 : K) * s)) ≠ 0)
    (hs_nz8 : (s - (3 : K)) ≠ 0)
    (hs_nz9 : ((s * (v₁ : K)) - ((2 : K) * s * (v₂ : K)) - s - ((3 : K) * (v₁ : K)) + ((3 : K) * (v₂ : K))) ≠ 0) :
    B1StepStgCond ⟨.XE (.TL), .XR, .XE (.TL), .XL, .XL, .XE (.TR), .XL, .XE (.TL), .XR, .XE (.TE 0), .XE (.TE 0), .XL, .XE (.TE 0), .XL, .XL, .XL⟩ (v₁) (v₂) (v₁ + 1) (c₁) c₂
      ⟨(-v₁ - 1), 0, (-v₂), (v₁ - v₂)⟩ ⟨(-v₁ - 1), 0, (-v₂), (v₁ - v₂)⟩ ⟨(-v₃), (v₁ - v₃ + 1), (-v₂), (v₁ - v₂)⟩
      ⟨⟨4, 1, [(1 : K)]⟩, ⟨3, 1, [(((-c₁)) / ((3 : K))), ((c₁) / ((9 : K))), (((-c₁)) / ((27 : K)))]⟩, ⟨4, 0, [(((2 : K)) / (c₂))]⟩, ⟨3, 0, [(((-(2 : K) * c₁)) / ((3 : K) * c₂)), ((((2 : K) * c₁)) / ((9 : K) * c₂)), (((-(2 : K) * c₁)) / ((27 : K) * c₂))]⟩⟩
      ⟨⟨4, 1, [(1 : K)]⟩, ⟨3, 1, [(((-c₁)) / ((4 : K))), ((c₁) / ((16 : K))), (((-c₁)) / ((64 : K)))]⟩, ⟨4, 0, [(((3 : K)) / (c₂))]⟩, ⟨3, 0, [(((-(3 : K) * c₁)) / ((4 : K) * c₂)), ((((3 : K) * c₁)) / ((16 : K) * c₂)), (((-(3 : K) * c₁)) / ((64 : K) * c₂))]⟩⟩
      ⟨⟨3, 0, [(1 : K), (((-(2 : K) * (v₁ : K) * c₁ * s - (2 : K) * c₁ * s - (6 : K) * s + (45 : K))) / ((6 : K))), (((-(2 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * s * s - (10 : K) * (v₁ : K) * c₁ * c₁ * s * s + (12 : K) * (v₁ : K) * c₁ * s + (4 : K) * (v₂ : K) * c₁ * c₁ * s * s - (4 : K) * c₁ * c₁ * s * s + (12 : K) * c₁ * s + (18 : K) * s * s - (135 : K) * s + (162 : K))) / ((36 : K)))]⟩, ⟨3, 0, [(((-c₁)) / ((3 : K))), ((((2 : K) * (v₁ : K) * c₁ * c₁ * s + (2 : K) * c₁ * c₁ * s + (3 : K) * c₁ * s - (30 : K) * c₁)) / ((18 : K))), ((((2 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * s * s + (10 : K) * (v₁ : K) * c₁ * c₁ * c₁ * s * s + (6 : K) * (v₁ : K) * c₁ * c₁ * s * s - (42 : K) * (v₁ : K) * c₁ * c₁ * s - (4 : K) * (v₂ : K) * c₁ * c₁ * c₁ * s * s + (4 : K) * c₁ * c₁ * c₁ * s * s + (6 : K) * c₁ * c₁ * s * s - (42 : K) * c₁ * c₁ * s - (45 : K) * c₁ * s + (342 : K) * c₁)) / ((108 : K)))]⟩, ⟨3, 0, [(((1 : K)) / (c₂)), (((-(2 : K) * (v₁ : K) * c₁ * s + (2 : K) * (v₂ : K) * c₁ * s - (2 : K) * c₁ * s - (3 : K) * s)) / ((6 : K) * c₂)), ((((2 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * s * s - (4 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * s * s + (6 : K) * (v₁ : K) * c₁ * c₁ * s * s + (6 : K) * (v₁ : K) * c₁ * s * s + (12 : K) * (v₁ : K) * c₁ * s + (2 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * s * s - (6 : K) * (v₂ : K) * c₁ * c₁ * s * s - (6 : K) * (v₂ : K) * c₁ * s * s - (12 : K) * (v₂ : K) * c₁ * s + (6 : K) * c₁ * s * s + (12 : K) * c₁ * s + (9 : K) * s * s)) / ((36 : K) * c₂))]⟩, ⟨3, 0, [(((-c₁)) / ((3 : K) * c₂)), ((((2 : K) * (v₁ : K) * c₁ * c₁ * s - (2 : K) * (v₂ : K) * c₁ * c₁ * s + (15 : K) * c₁)) / ((18 : K) * c₂)), (((-(2 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * s * s + (4 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * s * s - (2 : K) * (v₁ : K) * c₁ * c₁ * c₁ * s * s - (42 : K) * (v₁ : K) * c₁ * c₁ * s - (2 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * s * s + (2 : K) * (v₂ : K) * c₁ * c₁ * c₁ * s * s + (42 : K) * (v₂ : K) * c₁ * c₁ * s - (171 : K) * c₁)) / ((108 : K) * c₂))]⟩⟩
      ⟨(-2 * v₁ + v₃ - 2), (-v₁ + v₃ - 1), (-v₂), (v₁ - v₂)⟩ ⟨(-v₃), (v₁ + v₂ - v₃ + 2), (-2 * v₂ - 1), (v₁ - v₂)⟩ ⟨(-v₃), (v₁ - v₃ + 1), (-v₂), (v₁ - v₂)⟩
      ⟨⟨3, 1, [(((-(2 : K) * c₁)) / ((3 : K) * c₂)), ((((2 : K) * c₁)) / ((9 : K) * c₂)), (((-(2 : K) * c₁)) / ((27 : K) * c₂))]⟩,
       ⟨3, 1, [(((-(3 : K) * c₁)) / ((4 : K) * c₂)), ((((3 : K) * c₁)) / ((16 : K) * c₂)), (((-(3 : K) * c₁)) / ((64 : K) * c₂))]⟩,
       ⟨3, 0, [(((-c₁)) / ((3 : K) * c₂)), ((((2 : K) * (v₁ : K) * c₁ * c₁ * s - (v₂ : K) * c₁ * c₁ * s + c₁ * c₁ * s + (3 : K) * c₁ * s - (15 : K) * c₁)) / ((9 : K) * c₂)), (((-(4 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * s * s + (8 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * s * s + (4 : K) * (v₁ : K) * c₁ * c₁ * c₁ * s * s - (12 : K) * (v₁ : K) * c₁ * c₁ * s * s + (6 : K) * (v₁ : K) * c₁ * c₁ * s - (2 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * s * s + (2 : K) * (v₂ : K) * c₁ * c₁ * c₁ * s * s + (12 : K) * (v₂ : K) * c₁ * c₁ * s * s - (48 : K) * (v₂ : K) * c₁ * c₁ * s + (4 : K) * c₁ * c₁ * c₁ * s * s - (42 : K) * c₁ * c₁ * s - (18 : K) * c₁ * s * s + (45 : K) * c₁ * s + (342 : K) * c₁)) / ((108 : K) * c₂))]⟩,
       ⟨3, 2, [(1 : K)]⟩,
       ⟨3, 0, [(((2 : K)) / (c₂)), (((-(2 : K) * (v₁ : K) * c₁ * s - (2 : K) * c₁ * s - (3 : K) * c₁ - (6 : K) * s + (45 : K))) / ((3 : K) * c₂)), (((-(2 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * s * s - (10 : K) * (v₁ : K) * c₁ * c₁ * s * s + (6 : K) * (v₁ : K) * c₁ * c₁ * s + (12 : K) * (v₁ : K) * c₁ * s + (4 : K) * (v₂ : K) * c₁ * c₁ * s * s - (4 : K) * c₁ * c₁ * s * s + (6 : K) * c₁ * c₁ * s + (21 : K) * c₁ * s - (90 : K) * c₁ + (18 : K) * s * s - (135 : K) * s + (162 : K))) / ((18 : K) * c₂))]⟩,
       ⟨3, 1, [(((-c₁)) / (c₂ * c₂)), ((((2 : K) * (v₁ : K) * c₁ * c₁ * s - (2 : K) * (v₂ : K) * c₁ * c₁ * s + (15 : K) * c₁)) / ((6 : K) * c₂ * c₂)), (((-(2 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * s * s + (4 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * s * s - (2 : K) * (v₁ : K) * c₁ * c₁ * c₁ * s * s - (42 : K) * (v₁ : K) * c₁ * c₁ * s - (2 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * s * s + (2 : K) * (v₂ : K) * c₁ * c₁ * c₁ * s * s + (42 : K) * (v₂ : K) * c₁ * c₁ * s - (171 : K) * c₁)) / ((36 : K) * c₂ * c₂))]⟩,
       ⟨3, 0, [(((-(2 : K) * c₁)) / ((3 : K) * c₂ * c₂)), ((((2 : K) * (v₁ : K) * c₁ * c₁ * s - (2 : K) * (v₂ : K) * c₁ * c₁ * s + (2 : K) * c₁ * c₁ * s + (3 : K) * c₁ * c₁ + (3 : K) * c₁ * s + (2 : K) * c₁)) / ((9 : K) * c₂ * c₂)), (((-(2 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * s * s + (4 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * s * s - (6 : K) * (v₁ : K) * c₁ * c₁ * c₁ * s * s - (6 : K) * (v₁ : K) * c₁ * c₁ * c₁ * s - (6 : K) * (v₁ : K) * c₁ * c₁ * s * s - (16 : K) * (v₁ : K) * c₁ * c₁ * s - (2 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * s * s + (6 : K) * (v₂ : K) * c₁ * c₁ * c₁ * s * s + (6 : K) * (v₂ : K) * c₁ * c₁ * c₁ * s + (6 : K) * (v₂ : K) * c₁ * c₁ * s * s + (16 : K) * (v₂ : K) * c₁ * c₁ * s - (6 : K) * c₁ * c₁ * s * s - (16 : K) * c₁ * c₁ * s - (51 : K) * c₁ * c₁ - (9 : K) * c₁ * s * s - (6 : K) * c₁ * s - (4 : K) * c₁)) / ((54 : K) * c₂ * c₂))]⟩,
       ⟨3, 0, [(((c₁ * c₁)) / ((4 : K) * c₂ * c₂)), (((-(4 : K) * (v₁ : K) * c₁ * c₁ * c₁ * s + (4 : K) * (v₂ : K) * c₁ * c₁ * c₁ * s - (33 : K) * c₁ * c₁)) / ((48 : K) * c₂ * c₂)), ((((8 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * s * s - (16 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s * s + (8 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * s * s + (180 : K) * (v₁ : K) * c₁ * c₁ * c₁ * s + (8 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s * s - (8 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s * s - (180 : K) * (v₂ : K) * c₁ * c₁ * c₁ * s + (783 : K) * c₁ * c₁)) / ((576 : K) * c₂ * c₂))]⟩,
       ⟨3, 2, [(((-(2 : K) * c₁)) / ((3 : K) * c₂)), ((((2 : K) * (v₁ : K) * c₁ * c₁ * s + (2 : K) * c₁ * c₁ * s + (6 : K) * c₁ * s - (43 : K) * c₁)) / ((9 : K) * c₂)), ((((2 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * s * s + (10 : K) * (v₁ : K) * c₁ * c₁ * c₁ * s * s - (16 : K) * (v₁ : K) * c₁ * c₁ * s - (4 : K) * (v₂ : K) * c₁ * c₁ * c₁ * s * s + (4 : K) * c₁ * c₁ * c₁ * s * s - (16 : K) * c₁ * c₁ * s - (18 : K) * c₁ * s * s + (123 : K) * c₁ * s - (76 : K) * c₁)) / ((54 : K) * c₂))]⟩,
       ⟨3, 0, [(((-c₁ * c₁ * c₁)) / ((6 : K) * c₂ * c₂ * c₂)), ((((8 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * s - (4 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s + (4 : K) * c₁ * c₁ * c₁ * c₁ * s + (12 : K) * c₁ * c₁ * c₁ * s - (53 : K) * c₁ * c₁ * c₁)) / ((72 : K) * c₂ * c₂ * c₂)), (((-(16 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s + (32 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s + (16 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (48 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * s * s - (32 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * s - (8 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s + (8 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s + (48 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s * s - (164 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s + (16 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (196 : K) * c₁ * c₁ * c₁ * c₁ * s - (72 : K) * c₁ * c₁ * c₁ * s * s + (96 : K) * c₁ * c₁ * c₁ * s + (1751 : K) * c₁ * c₁ * c₁)) / ((864 : K) * c₂ * c₂ * c₂))]⟩,
       ⟨3, 2, [(((-c₁ * c₁ * c₁)) / ((12 : K) * c₂ * c₂)), ((((4 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * s - (4 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s + (37 : K) * c₁ * c₁ * c₁)) / ((144 : K) * c₂ * c₂)), (((-(8 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s + (16 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (8 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (196 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * s - (8 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s + (8 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s + (196 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s - (931 : K) * c₁ * c₁ * c₁)) / ((1728 : K) * c₂ * c₂))]⟩,
       ⟨3, 2, [(((c₁ * c₁)) / ((4 : K) * c₂)), (((-(4 : K) * (v₁ : K) * c₁ * c₁ * c₁ * s - (4 : K) * c₁ * c₁ * c₁ * s - (6 : K) * c₁ * c₁ * s + (57 : K) * c₁ * c₁)) / ((48 : K) * c₂)), (((-(8 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * s * s - (40 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * s * s - (24 : K) * (v₁ : K) * c₁ * c₁ * c₁ * s * s + (180 : K) * (v₁ : K) * c₁ * c₁ * c₁ * s + (16 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s * s - (16 : K) * c₁ * c₁ * c₁ * c₁ * s * s - (24 : K) * c₁ * c₁ * c₁ * s * s + (180 : K) * c₁ * c₁ * c₁ * s + (198 : K) * c₁ * c₁ * s - (1539 : K) * c₁ * c₁)) / ((576 : K) * c₂))]⟩,
       ⟨3, 1, [(((-c₁ * c₁)) / ((6 : K) * c₂)), ((((4 : K) * (v₁ : K) * c₁ * c₁ * c₁ * s + (4 : K) * c₁ * c₁ * c₁ * s - (6 : K) * c₁ * c₁ * c₁ + (12 : K) * c₁ * c₁ * s - (83 : K) * c₁ * c₁)) / ((72 : K) * c₂)), ((((8 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * s * s + (40 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * s * s + (24 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * s - (76 : K) * (v₁ : K) * c₁ * c₁ * c₁ * s - (16 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s * s + (16 : K) * c₁ * c₁ * c₁ * c₁ * s * s + (24 : K) * c₁ * c₁ * c₁ * c₁ * s - (40 : K) * c₁ * c₁ * c₁ * s - (318 : K) * c₁ * c₁ * c₁ - (72 : K) * c₁ * c₁ * s * s + (456 : K) * c₁ * c₁ * s - (55 : K) * c₁ * c₁)) / ((864 : K) * c₂))]⟩,
       ⟨3, 2, [(((-c₁ * c₁ * c₁)) / ((6 : K) * c₂ * c₂ * c₂)), ((((8 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * s - (4 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s + (4 : K) * c₁ * c₁ * c₁ * c₁ * s + (12 : K) * c₁ * c₁ * c₁ * s - (53 : K) * c₁ * c₁ * c₁)) / ((72 : K) * c₂ * c₂ * c₂)), (((-(16 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s + (32 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s + (16 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (48 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * s * s - (32 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * s - (8 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s + (8 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s + (48 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s * s - (164 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s + (16 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (196 : K) * c₁ * c₁ * c₁ * c₁ * s - (72 : K) * c₁ * c₁ * c₁ * s * s + (96 : K) * c₁ * c₁ * c₁ * s + (1751 : K) * c₁ * c₁ * c₁)) / ((864 : K) * c₂ * c₂ * c₂))]⟩,
       ⟨3, 2, [(((-c₁)) / ((3 : K))), ((c₁) / ((9 : K))), (((-c₁)) / ((27 : K)))]⟩,
       ⟨3, 0, [(((-(2 : K) * c₁)) / ((3 : K) * c₂)), ((((2 : K) * (v₁ : K) * c₁ * c₁ * s + (2 : K) * c₁ * c₁ * s + (6 : K) * c₁ * s - (43 : K) * c₁)) / ((9 : K) * c₂)), ((((2 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * s * s + (10 : K) * (v₁ : K) * c₁ * c₁ * c₁ * s * s - (16 : K) * (v₁ : K) * c₁ * c₁ * s - (4 : K) * (v₂ : K) * c₁ * c₁ * c₁ * s * s + (4 : K) * c₁ * c₁ * c₁ * s * s - (16 : K) * c₁ * c₁ * s - (18 : K) * c₁ * s * s + (123 : K) * c₁ * s - (76 : K) * c₁)) / ((54 : K) * c₂))]⟩,
       ⟨3, -1, [(((-c₂ * c₂)) / (c₁)), (((-(2 : K) * (v₁ : K) * c₁ * c₂ * c₂ * s + (2 : K) * (v₂ : K) * c₁ * c₂ * c₂ * s - (3 : K) * c₁ * c₂ * c₂ - (15 : K) * c₂ * c₂)) / ((6 : K) * c₁)), (((-(2 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₂ * c₂ * s * s + (4 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₂ * c₂ * s * s + (2 : K) * (v₁ : K) * c₁ * c₁ * c₂ * c₂ * s * s - (6 : K) * (v₁ : K) * c₁ * c₁ * c₂ * c₂ * s - (18 : K) * (v₁ : K) * c₁ * c₂ * c₂ * s - (2 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₂ * c₂ * s * s - (2 : K) * (v₂ : K) * c₁ * c₁ * c₂ * c₂ * s * s + (6 : K) * (v₂ : K) * c₁ * c₁ * c₂ * c₂ * s + (18 : K) * (v₂ : K) * c₁ * c₂ * c₂ * s - (9 : K) * c₁ * c₂ * c₂ * s - (54 : K) * c₂ * c₂)) / ((36 : K) * c₁))]⟩,
       ⟨3, 0, [(((-(3 : K) * c₁)) / ((8 : K))), (((-(6 : K) * c₁ * s + (29 : K) * c₁)) / ((32 : K))), ((((58 : K) * c₁ * s - (217 : K) * c₁)) / ((128 : K)))]⟩,
       ⟨3, 0, [(1 : K), (((-c₁)) / ((2 : K))), (((-c₁ * s + (5 : K) * c₁)) / ((4 : K)))]⟩,
       ⟨3, 0, [(1 : K), ((c₁) / ((2 : K))), (((c₁ * s - (5 : K) * c₁)) / ((4 : K)))]⟩,
       ⟨3, 0, [(1 : K), (((-(2 : K) * c₁ * s - (3 : K) * c₁)) / ((6 : K))), (((c₁ * s + (15 : K) * c₁)) / ((12 : K)))]⟩,
       ⟨3, 0, [c₁, (((-(v₁ : K) * c₁ * c₁)) / ((2 : K))), ((((v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ - (v₁ : K) * c₁ * c₁ * c₁ - (2 : K) * (v₁ : K) * c₁ * c₁ * s + (10 : K) * (v₁ : K) * c₁ * c₁)) / ((8 : K)))]⟩,
       ⟨3, 0, [c₂, (((-(v₂ : K) * c₁ * c₂)) / ((2 : K))), ((((v₂ : K) * (v₂ : K) * c₁ * c₁ * c₂ - (v₂ : K) * c₁ * c₁ * c₂ - (2 : K) * (v₂ : K) * c₁ * c₂ * s + (10 : K) * (v₂ : K) * c₁ * c₂)) / ((8 : K)))]⟩,
       ⟨1, 0, [(1 : K)]⟩,
       ⟨3, 0, [c₁, ((((v₁ : K) * c₁ * c₁)) / ((2 : K))), ((((v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ - (v₁ : K) * c₁ * c₁ * c₁ + (2 : K) * (v₁ : K) * c₁ * c₁ * s - (10 : K) * (v₁ : K) * c₁ * c₁)) / ((8 : K)))]⟩,
       ⟨3, 0, [c₂, ((((v₂ : K) * c₁ * c₂)) / ((2 : K))), ((((v₂ : K) * (v₂ : K) * c₁ * c₁ * c₂ - (v₂ : K) * c₁ * c₁ * c₂ + (2 : K) * (v₂ : K) * c₁ * c₂ * s - (10 : K) * (v₂ : K) * c₁ * c₂)) / ((8 : K)))]⟩,
       ⟨1, 0, [(1 : K)]⟩,
       ⟨3, 0, [c₁, (((-(2 : K) * (v₁ : K) * c₁ * c₁ * s - (3 : K) * (v₁ : K) * c₁ * c₁)) / ((6 : K))), ((((4 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * s * s + (12 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * s + (9 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ - (4 : K) * (v₁ : K) * c₁ * c₁ * c₁ * s * s - (12 : K) * (v₁ : K) * c₁ * c₁ * c₁ * s - (9 : K) * (v₁ : K) * c₁ * c₁ * c₁ + (6 : K) * (v₁ : K) * c₁ * c₁ * s + (90 : K) * (v₁ : K) * c₁ * c₁)) / ((72 : K)))]⟩,
       ⟨3, 0, [c₂, (((-(2 : K) * (v₂ : K) * c₁ * c₂ * s - (3 : K) * (v₂ : K) * c₁ * c₂)) / ((6 : K))), ((((4 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₂ * s * s + (12 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₂ * s + (9 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₂ - (4 : K) * (v₂ : K) * c₁ * c₁ * c₂ * s * s - (12 : K) * (v₂ : K) * c₁ * c₁ * c₂ * s - (9 : K) * (v₂ : K) * c₁ * c₁ * c₂ + (6 : K) * (v₂ : K) * c₁ * c₂ * s + (90 : K) * (v₂ : K) * c₁ * c₂)) / ((72 : K)))]⟩,
       ⟨3, 0, [(1 : K), (((-(2 : K) * (v₁ : K) * c₁ * s - (3 : K) * (v₁ : K) * c₁ - (2 : K) * c₁ * s - (3 : K) * c₁)) / ((6 : K))), ((((4 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * s * s + (12 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * s + (9 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ + (4 : K) * (v₁ : K) * c₁ * c₁ * s * s + (12 : K) * (v₁ : K) * c₁ * c₁ * s + (9 : K) * (v₁ : K) * c₁ * c₁ + (6 : K) * (v₁ : K) * c₁ * s + (90 : K) * (v₁ : K) * c₁ + (6 : K) * c₁ * s + (90 : K) * c₁)) / ((72 : K)))]⟩,
       ⟨3, 0, [((((2 : K) * c₁)) / (c₂)), (((-(2 : K) * (v₁ : K) * c₁ * c₁ * s - (3 : K) * (v₁ : K) * c₁ * c₁ - (2 : K) * c₁ * c₁ * s - (3 : K) * c₁ * c₁ - (6 : K) * c₁ * s + (45 : K) * c₁)) / ((3 : K) * c₂)), (((-(4 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * s * s + (12 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * s + (9 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ - (20 : K) * (v₁ : K) * c₁ * c₁ * c₁ * s * s + (24 : K) * (v₁ : K) * c₁ * c₁ * c₁ * s + (9 : K) * (v₁ : K) * c₁ * c₁ * c₁ + (42 : K) * (v₁ : K) * c₁ * c₁ * s - (180 : K) * (v₁ : K) * c₁ * c₁ + (8 : K) * (v₂ : K) * c₁ * c₁ * c₁ * s * s - (8 : K) * c₁ * c₁ * c₁ * s * s + (12 : K) * c₁ * c₁ * c₁ * s + (42 : K) * c₁ * c₁ * s - (180 : K) * c₁ * c₁ + (36 : K) * c₁ * s * s - (270 : K) * c₁ * s + (324 : K) * c₁)) / ((36 : K) * c₂))]⟩,
       ⟨3, 0, [(2 : K), (((-(2 : K) * (v₁ : K) * c₁ * s - (3 : K) * (v₂ : K) * c₁ - (2 : K) * c₁ * s - (3 : K) * c₁ - (6 : K) * s + (45 : K))) / ((3 : K))), (((-(4 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * s * s + (12 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * s - (20 : K) * (v₁ : K) * c₁ * c₁ * s * s + (12 : K) * (v₁ : K) * c₁ * c₁ * s + (24 : K) * (v₁ : K) * c₁ * s + (9 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ + (8 : K) * (v₂ : K) * c₁ * c₁ * s * s + (12 : K) * (v₂ : K) * c₁ * c₁ * s + (9 : K) * (v₂ : K) * c₁ * c₁ + (18 : K) * (v₂ : K) * c₁ * s - (180 : K) * (v₂ : K) * c₁ - (8 : K) * c₁ * c₁ * s * s + (12 : K) * c₁ * c₁ * s + (42 : K) * c₁ * s - (180 : K) * c₁ + (36 : K) * s * s - (270 : K) * s + (360 : K))) / ((36 : K)))]⟩,
       ⟨3, 0, [((((4 : K) * c₁)) / ((3 : K) * c₂)), (((-(8 : K) * (v₁ : K) * c₁ * c₁ * s - (6 : K) * (v₂ : K) * c₁ * c₁ - (8 : K) * c₁ * c₁ * s - (6 : K) * c₁ * c₁ - (24 : K) * c₁ * s + (176 : K) * c₁)) / ((9 : K) * c₂)), ((((24 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * s - (24 : K) * (v₁ : K) * c₁ * c₁ * c₁ * s * s + (24 : K) * (v₁ : K) * c₁ * c₁ * c₁ * s + (48 : K) * (v₁ : K) * c₁ * c₁ * s * s - (296 : K) * (v₁ : K) * c₁ * c₁ * s + (9 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ + (16 : K) * (v₂ : K) * c₁ * c₁ * c₁ * s * s + (24 : K) * (v₂ : K) * c₁ * c₁ * c₁ * s + (9 : K) * (v₂ : K) * c₁ * c₁ * c₁ + (54 : K) * (v₂ : K) * c₁ * c₁ * s - (438 : K) * (v₂ : K) * c₁ * c₁ - (8 : K) * c₁ * c₁ * c₁ * s * s + (24 : K) * c₁ * c₁ * c₁ * s + (48 : K) * c₁ * c₁ * s * s - (242 : K) * c₁ * c₁ * s - (438 : K) * c₁ * c₁ + (144 : K) * c₁ * s * s - (1572 : K) * c₁ * s + (4382 : K) * c₁)) / ((54 : K) * c₂))]⟩,
       ⟨3, 1, [(((-c₁ * c₁)) / (c₂ * c₂)), ((((2 : K) * (v₁ : K) * c₁ * c₁ * c₁ * s - (3 : K) * (v₁ : K) * c₁ * c₁ * c₁ - (2 : K) * (v₂ : K) * c₁ * c₁ * c₁ * s + (15 : K) * c₁ * c₁)) / ((6 : K) * c₂ * c₂)), (((-(4 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * s * s + (12 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * s - (9 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ + (8 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s * s - (12 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s - (4 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * s * s + (9 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ - (102 : K) * (v₁ : K) * c₁ * c₁ * c₁ * s + (180 : K) * (v₁ : K) * c₁ * c₁ * c₁ - (4 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s * s + (4 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s * s + (84 : K) * (v₂ : K) * c₁ * c₁ * c₁ * s - (342 : K) * c₁ * c₁)) / ((72 : K) * c₂ * c₂))]⟩,
       ⟨3, 1, [(((-c₁)) / (c₂)), ((((2 : K) * (v₁ : K) * c₁ * c₁ * s - (2 : K) * (v₂ : K) * c₁ * c₁ * s - (3 : K) * (v₂ : K) * c₁ * c₁ + (15 : K) * c₁)) / ((6 : K) * c₂)), (((-(4 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * s * s + (8 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * s * s + (12 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * s - (4 : K) * (v₁ : K) * c₁ * c₁ * c₁ * s * s - (84 : K) * (v₁ : K) * c₁ * c₁ * s - (4 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * s * s - (12 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * s - (9 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ + (4 : K) * (v₂ : K) * c₁ * c₁ * c₁ * s * s + (9 : K) * (v₂ : K) * c₁ * c₁ * c₁ + (66 : K) * (v₂ : K) * c₁ * c₁ * s + (180 : K) * (v₂ : K) * c₁ * c₁ - (342 : K) * c₁)) / ((72 : K) * c₂))]⟩,
       ⟨3, 0, [(((c₁ * c₁)) / ((4 : K) * c₂ * c₂)), (((-(8 : K) * (v₁ : K) * c₁ * c₁ * c₁ * s - (6 : K) * (v₁ : K) * c₁ * c₁ * c₁ + (4 : K) * (v₂ : K) * c₁ * c₁ * c₁ * s - (4 : K) * c₁ * c₁ * c₁ * s - (6 : K) * c₁ * c₁ * c₁ - (33 : K) * c₁ * c₁)) / ((48 : K) * c₂ * c₂)), ((((32 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * s * s + (48 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * s + (18 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ - (32 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s * s - (24 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s + (32 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * s * s + (48 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * s + (18 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ + (324 : K) * (v₁ : K) * c₁ * c₁ * c₁ * s + (378 : K) * (v₁ : K) * c₁ * c₁ * c₁ + (8 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s * s - (24 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s * s - (24 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s - (180 : K) * (v₂ : K) * c₁ * c₁ * c₁ * s + (144 : K) * c₁ * c₁ * c₁ * s + (378 : K) * c₁ * c₁ * c₁ + (783 : K) * c₁ * c₁)) / ((576 : K) * c₂ * c₂))]⟩,
       ⟨3, 0, [(((-c₁ * c₁ * c₁)) / ((6 : K) * c₂ * c₂ * c₂)), ((((8 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * s - (4 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s + (6 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (4 : K) * c₁ * c₁ * c₁ * c₁ * s + (6 : K) * c₁ * c₁ * c₁ * c₁ + (6 : K) * c₁ * c₁ * c₁ * s + (37 : K) * c₁ * c₁ * c₁)) / ((72 : K) * c₂ * c₂ * c₂)), (((-(32 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s + (32 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (48 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s - (48 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (48 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s - (48 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * s * s - (392 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * s - (8 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s + (24 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s - (18 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (40 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s + (24 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s - (18 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (24 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s * s + (196 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s - (402 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (24 : K) * c₁ * c₁ * c₁ * c₁ * s * s - (196 : K) * c₁ * c₁ * c₁ * c₁ * s - (402 : K) * c₁ * c₁ * c₁ * c₁ - (36 : K) * c₁ * c₁ * c₁ * s * s - (222 : K) * c₁ * c₁ * c₁ * s - (931 : K) * c₁ * c₁ * c₁)) / ((864 : K) * c₂ * c₂ * c₂))]⟩,
       ⟨3, 0, [(((-(5 : K) * c₁ * c₁)) / ((12 : K) * c₂ * c₂)), ((((52 : K) * (v₁ : K) * c₁ * c₁ * c₁ * s + (48 : K) * (v₁ : K) * c₁ * c₁ * c₁ - (20 : K) * (v₂ : K) * c₁ * c₁ * c₁ * s + (32 : K) * c₁ * c₁ * c₁ * s + (48 : K) * c₁ * c₁ * c₁ + (48 : K) * c₁ * c₁ * s - (67 : K) * c₁ * c₁)) / ((144 : K) * c₂ * c₂)), (((-(232 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * s * s - (384 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * s - (144 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ + (208 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s * s + (192 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s - (232 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * s * s - (384 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * s - (144 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ - (384 : K) * (v₁ : K) * c₁ * c₁ * c₁ * s * s - (484 : K) * (v₁ : K) * c₁ * c₁ * c₁ * s - (1632 : K) * (v₁ : K) * c₁ * c₁ * c₁ - (40 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s * s + (168 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s * s + (192 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s + (192 : K) * (v₂ : K) * c₁ * c₁ * c₁ * s * s - (28 : K) * (v₂ : K) * c₁ * c₁ * c₁ * s - (192 : K) * c₁ * c₁ * c₁ * s * s - (512 : K) * c₁ * c₁ * c₁ * s - (1632 : K) * c₁ * c₁ * c₁ - (288 : K) * c₁ * c₁ * s * s - (192 : K) * c₁ * c₁ * s + (2221 : K) * c₁ * c₁)) / ((1728 : K) * c₂ * c₂))]⟩,
       ⟨3, 1, [(((c₁ * c₁ * c₁ * c₁)) / ((4 : K) * c₂ * c₂ * c₂ * c₂)), (((-(16 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s - (6 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (8 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s - (8 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s - (12 : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (12 : K) * c₁ * c₁ * c₁ * c₁ * s + (17 : K) * c₁ * c₁ * c₁ * c₁)) / ((48 : K) * c₂ * c₂ * c₂ * c₂)), ((((336 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s + (144 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s - (54 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (384 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (144 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s + (256 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s + (240 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s - (234 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (432 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s + (612 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s + (1674 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (96 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (208 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (240 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s + (72 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (288 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s + (120 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s + (144 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s + (840 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s + (1908 : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (216 : K) * c₁ * c₁ * c₁ * c₁ * s * s + (828 : K) * c₁ * c₁ * c₁ * c₁ * s - (6261 : K) * c₁ * c₁ * c₁ * c₁)) / ((1728 : K) * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨3, 1, [(((c₁ * c₁ * c₁ * c₁ * c₁)) / ((6 : K) * c₂ * c₂ * c₂ * c₂ * c₂)), (((-(16 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s + (8 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s - (8 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s - (6 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (12 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s + (23 : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / ((72 : K) * c₂ * c₂ * c₂ * c₂ * c₂)), ((((112 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (128 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s + (80 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s + (72 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s - (36 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (144 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s + (184 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s + (32 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (64 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (48 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s - (96 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s + (88 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s + (24 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s + (48 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s + (308 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s + (42 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (72 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s + (264 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s - (2657 : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / ((864 : K) * c₂ * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨3, 1, [(((-c₁ * c₁ * c₁ * c₁ * c₁)) / ((6 : K) * c₂ * c₂ * c₂ * c₂ * c₂)), ((((20 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s + (36 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (8 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s - (12 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (12 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s + (30 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (24 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s - (95 : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / ((72 : K) * c₂ * c₂ * c₂ * c₂ * c₂)), (((-(168 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (576 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s - (108 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (160 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s + (528 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s - (152 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (600 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s - (216 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (384 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s + (628 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s + (1332 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (32 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (96 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s + (36 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (96 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s + (336 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s + (36 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (192 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (448 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s - (996 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (16 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (120 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s - (144 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (192 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s + (72 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s + (726 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (288 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s + (1380 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s - (7 : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / ((864 : K) * c₂ * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 1, [(((-c₁ * c₁ * c₁ * c₁ * c₁)) / ((6 : K) * c₂ * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨3, 1, [(((c₁ * c₁ * c₁ * c₁)) / ((6 : K) * c₂ * c₂ * c₂ * c₂)), (((-(16 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s - (6 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (8 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s + (6 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (8 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s - (6 : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (12 : K) * c₁ * c₁ * c₁ * c₁ * s + (23 : K) * c₁ * c₁ * c₁ * c₁)) / ((72 : K) * c₂ * c₂ * c₂ * c₂)), ((((112 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s + (96 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s + (18 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (128 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (144 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s - (36 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (80 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s + (120 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s + (18 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (144 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s + (220 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s + (42 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (32 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s + (48 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s + (18 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (64 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (96 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s - (54 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (96 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s + (52 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s - (42 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (24 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s + (48 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s + (308 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s + (42 : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (72 : K) * c₁ * c₁ * c₁ * c₁ * s * s + (264 : K) * c₁ * c₁ * c₁ * c₁ * s - (2657 : K) * c₁ * c₁ * c₁ * c₁)) / ((864 : K) * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨3, 1, [(((c₁ * c₁ * c₁ * c₁)) / ((6 : K) * c₂ * c₂ * c₂ * c₂)), (((-(16 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s - (6 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (8 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s + (6 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (8 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s - (6 : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (12 : K) * c₁ * c₁ * c₁ * c₁ * s + (23 : K) * c₁ * c₁ * c₁ * c₁)) / ((72 : K) * c₂ * c₂ * c₂ * c₂)), ((((112 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s + (96 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s + (18 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (128 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (144 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s - (36 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (80 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s + (120 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s + (18 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (144 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s + (220 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s + (42 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (32 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s + (48 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s + (18 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (64 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (96 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s - (54 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (96 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s + (52 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s - (42 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (24 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s + (48 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s + (308 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s + (42 : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (72 : K) * c₁ * c₁ * c₁ * c₁ * s * s + (264 : K) * c₁ * c₁ * c₁ * c₁ * s - (2657 : K) * c₁ * c₁ * c₁ * c₁)) / ((864 : K) * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨3, 0, [(1 : K), (((-(v₁ : K) * c₁ * s - (9 : K) * (v₁ : K) * c₁ + (3 : K) * (v₂ : K) * c₁ - c₁ * s - (6 : K) * c₁ - (3 : K) * s + (18 : K))) / ((3 : K))), (((-(2 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * s * s + (27 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ - (12 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * s - (6 : K) * (v₁ : K) * c₁ * c₁ * s * s - (42 : K) * (v₁ : K) * c₁ * c₁ * s + (9 : K) * (v₁ : K) * c₁ * c₁ - (126 : K) * (v₁ : K) * c₁ - (9 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ + (9 : K) * (v₂ : K) * c₁ * c₁ - (18 : K) * (v₂ : K) * c₁ * s + (180 : K) * (v₂ : K) * c₁ - (4 : K) * c₁ * c₁ * s * s - (30 : K) * c₁ * c₁ * s - (18 : K) * c₁ * s + (54 : K) * c₁ + (18 : K) * s * s - (126 : K) * s + (252 : K))) / ((36 : K)))]⟩,
       ⟨1, 0, [(1 : K)]⟩,
       ⟨3, 0, [(((-c₂)) / (c₁)), ((((v₁ : K) * c₂ - (v₂ : K) * c₂)) / ((2 : K))), (((-(v₁ : K) * (v₁ : K) * c₁ * c₂ + (2 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₂ - (v₁ : K) * c₁ * c₂ + (2 : K) * (v₁ : K) * c₂ * s - (10 : K) * (v₁ : K) * c₂ - (v₂ : K) * (v₂ : K) * c₁ * c₂ + (v₂ : K) * c₁ * c₂ - (2 : K) * (v₂ : K) * c₂ * s + (10 : K) * (v₂ : K) * c₂)) / ((8 : K)))]⟩,
       ⟨1, 0, [(1 : K)]⟩,
       ⟨1, 0, [(1 : K)]⟩,
       ⟨3, 0, [(((-c₁)) / (c₂)), (((-(v₁ : K) * c₁ * c₁ + (v₂ : K) * c₁ * c₁)) / ((2 : K) * c₂)), (((-(v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ + (2 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ + (v₁ : K) * c₁ * c₁ * c₁ - (2 : K) * (v₁ : K) * c₁ * c₁ * s + (10 : K) * (v₁ : K) * c₁ * c₁ - (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ - (v₂ : K) * c₁ * c₁ * c₁ + (2 : K) * (v₂ : K) * c₁ * c₁ * s - (10 : K) * (v₂ : K) * c₁ * c₁)) / ((8 : K) * c₂))]⟩,
       ⟨⟨1, 2, [(1 : K)]⟩, ⟨1, 2, [(((-c₁)) / ((3 : K)))]⟩, ⟨1, 0, [(((2 : K)) / (c₂))]⟩, ⟨1, 0, [(((-(2 : K) * c₁)) / ((3 : K) * c₂))]⟩⟩,
       ⟨⟨3, 0, [(1 : K), (((-(v₁ : K) * c₁ * s - (9 : K) * (v₁ : K) * c₁ + (3 : K) * (v₂ : K) * c₁ - c₁ * s - (6 : K) * c₁ - (3 : K) * s + (18 : K))) / ((3 : K))), (((-(2 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * s * s + (27 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ - (12 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * s - (6 : K) * (v₁ : K) * c₁ * c₁ * s * s - (42 : K) * (v₁ : K) * c₁ * c₁ * s + (9 : K) * (v₁ : K) * c₁ * c₁ - (126 : K) * (v₁ : K) * c₁ - (9 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ + (9 : K) * (v₂ : K) * c₁ * c₁ - (18 : K) * (v₂ : K) * c₁ * s + (180 : K) * (v₂ : K) * c₁ - (4 : K) * c₁ * c₁ * s * s - (30 : K) * c₁ * c₁ * s - (18 : K) * c₁ * s + (54 : K) * c₁ + (18 : K) * s * s - (126 : K) * s + (252 : K))) / ((36 : K)))]⟩, ⟨3, -1, [c₂, (((-(15 : K) * (v₁ : K) * c₁ * c₂ - (2 : K) * (v₂ : K) * c₁ * c₂ * s + (3 : K) * (v₂ : K) * c₁ * c₂ - (2 : K) * c₁ * c₂ * s - (9 : K) * c₁ * c₂ - (6 : K) * c₂ * s + (51 : K) * c₂)) / ((6 : K))), (((-(8 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₂ * s * s - (72 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₂ * s - (45 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₂ + (60 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₂ * s + (126 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₂ - (24 : K) * (v₁ : K) * c₁ * c₁ * c₂ * s * s - (144 : K) * (v₁ : K) * c₁ * c₁ * c₂ * s - (153 : K) * (v₁ : K) * c₁ * c₁ * c₂ - (24 : K) * (v₁ : K) * c₁ * c₂ * s * s + (102 : K) * (v₁ : K) * c₁ * c₂ * s - (576 : K) * (v₁ : K) * c₁ * c₂ + (4 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₂ * s * s - (12 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₂ * s - (45 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₂ + (12 : K) * (v₂ : K) * c₁ * c₁ * c₂ * s * s + (48 : K) * (v₂ : K) * c₁ * c₁ * c₂ * s + (117 : K) * (v₂ : K) * c₁ * c₁ * c₂ + (24 : K) * (v₂ : K) * c₁ * c₂ * s * s - (198 : K) * (v₂ : K) * c₁ * c₂ * s + (324 : K) * (v₂ : K) * c₁ * c₂ - (8 : K) * c₁ * c₁ * c₂ * s * s - (72 : K) * c₁ * c₁ * c₂ * s - (72 : K) * c₁ * c₁ * c₂ - (114 : K) * c₁ * c₂ * s - (36 : K) * c₁ * c₂ + (36 : K) * c₂ * s * s - (432 : K) * c₂ * s + (1692 : K) * c₂)) / ((72 : K)))]⟩, ⟨3, 1, [(((-c₁)) / (c₂ * c₂)), ((((2 : K) * (v₁ : K) * c₁ * c₁ * s - (2 : K) * (v₂ : K) * c₁ * c₁ * s + (15 : K) * c₁)) / ((6 : K) * c₂ * c₂)), (((-(2 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * s * s + (4 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * s * s - (2 : K) * (v₁ : K) * c₁ * c₁ * c₁ * s * s - (42 : K) * (v₁ : K) * c₁ * c₁ * s - (2 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * s * s + (2 : K) * (v₂ : K) * c₁ * c₁ * c₁ * s * s + (42 : K) * (v₂ : K) * c₁ * c₁ * s - (171 : K) * c₁)) / ((36 : K) * c₂ * c₂))]⟩, ⟨3, 0, [(((-c₁)) / (c₂)), (((-(v₁ : K) * c₁ * c₁ + (v₂ : K) * c₁ * c₁)) / ((2 : K) * c₂)), (((-(v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ + (2 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ + (v₁ : K) * c₁ * c₁ * c₁ - (2 : K) * (v₁ : K) * c₁ * c₁ * s + (10 : K) * (v₁ : K) * c₁ * c₁ - (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ - (v₂ : K) * c₁ * c₁ * c₁ + (2 : K) * (v₂ : K) * c₁ * c₁ * s - (10 : K) * (v₂ : K) * c₁ * c₁)) / ((8 : K) * c₂))]⟩⟩,
       ⟨⟨1, 0, [(1 : K)]⟩, ⟨1, 0, [(((-(3 : K) * c₁)) / ((8 : K)))]⟩, ⟨1, 0, [(((2 : K)) / ((3 : K) * c₂))]⟩, ⟨1, 0, [(((-c₁)) / ((4 : K) * c₂))]⟩⟩⟩ := by
  dsimp (config := { zeta := true, beta := true, iota := true, proj := true }) only [B1StepStgCond]
  try generalize h__d4 : (((15 : K) * c₁ * s * (v₁ : K)) - ((6 : K) * c₁ * s * (v₂ : K)) + ((9 : K) * c₁ * s) - ((9 : K) * c₁ * (v₁ : K)) + ((9 : K) * c₁ * (v₂ : K)) + (s * s) + ((18 : K) * s)) = d__4 at *
  try generalize h__d8 : ((c₁ * s * (v₁ : K)) - ((2 : K) * c₁ * s * (v₂ : K)) - (c₁ * s) - ((3 : K) * c₁ * (v₁ : K)) + ((3 : K) * c₁ * (v₂ : K)) + ((6 : K) * s)) = d__8 at *
  try generalize h__d10 : ((s * (v₁ : K)) - ((2 : K) * s * (v₂ : K)) - s - ((3 : K) * (v₁ : K)) + ((3 : K) * (v₂ : K))) = d__10 at *
  try generalize h__d2 : (((12 : K) * c₁ * (v₁ : K)) + ((12 : K) * c₁) + ((7 : K) * s)) = d__2 at *
  try generalize h__d6 : (((4 : K) * c₁ * (v₁ : K)) + ((4 : K) * c₁) - ((3 : K) * s)) = d__6 at *
  try generalize h__d3 : (((12 : K) * c₁ * (v₁ : K)) + ((12 : K) * c₁) + s) = d__3 at *
  try generalize h__d7 : (((4 : K) * c₁ * (v₁ : K)) + ((4 : K) * c₁) - s) = d__7 at *
  try generalize h__d5 : (((2 : K) * s) + (3 : K)) = d__5 at *
  try generalize h__d1 : ((v₁ : K) - (v₂ : K)) = d__1 at *
  try generalize h__d9 : (s - (3 : K)) = d__9 at *
  refine ⟨⟨by omega, by omega, by omega, by omega, by omega, by omega,
      by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
      by omega, by omega, by omega, by omega⟩,
     ⟨by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero ((by norm_num : (2 : K) ≠ 0)) (hc2))⟩, by b1_jp,
      (by b1_om), by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero ((by norm_num : (-2 : K) ≠ 0)) hc1) (mul_ne_zero (mul_ne_zero ((by norm_num : (3 : K) ≠ 0)) hc2) hc2))⟩, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-1 : K) ≠ 0)) hc1) hc1) (mul_ne_zero ((by norm_num : (6 : K) ≠ 0)) hc2))⟩, by b1_jp,
      (by b1_om), by b1_jp⟩,
     ⟨⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-1 : K) ≠ 0)) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (6 : K) ≠ 0)) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-1 : K) ≠ 0)) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (6 : K) ≠ 0)) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-1 : K) ≠ 0)) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (6 : K) ≠ 0)) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero ((by norm_num : (-2 : K) ≠ 0)) hc1) (mul_ne_zero ((by norm_num : (3 : K) ≠ 0)) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero ((by norm_num : (-2 : K) ≠ 0)) hc1) (mul_ne_zero ((by norm_num : (3 : K) ≠ 0)) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      by b1_jp,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (hc1) hc1) (mul_ne_zero (mul_ne_zero ((by norm_num : (4 : K) ≠ 0)) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩⟩,
     ⟨by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev⟩,
     ⟨by b1_jp, ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (by norm_num : (2 : K) ≠ 0)⟩, by b1_jp, by b1_jp,
      by b1_jp, (by b1_om), by b1_jp,
      by b1_jp, by b1_jp, ⟨by b1_om, by b1_om, by b1_om, by b1_zto, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-5 : K) ≠ 0)) hc1) hc1) (mul_ne_zero (mul_ne_zero ((by norm_num : (12 : K) ≠ 0)) hc2) hc2))⟩, by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_zto, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (4 : K) ≠ 0)) hc2) hc2) hc2) hc2))⟩, by b1_jp,
      (by b1_om), by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_zto, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-1 : K) ≠ 0)) hc1) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (6 : K) ≠ 0)) hc2) hc2) hc2) hc2) hc2))⟩, by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp⟩,
     ⟨⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-1 : K) ≠ 0)) hc1) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (6 : K) ≠ 0)) hc2) hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-1 : K) ≠ 0)) hc1) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (6 : K) ≠ 0)) hc2) hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-1 : K) ≠ 0)) hc1) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (6 : K) ≠ 0)) hc2) hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (by norm_num : (1 : K) ≠ 0), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (by norm_num : (1 : K) ≠ 0), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero ((by norm_num : (-1 : K) ≠ 0)) hc2) (hc1)), by b1_om, by b1_om, by b1_eq⟩,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp⟩⟩

set_option linter.unusedVariables false in
set_option maxHeartbeats 6000000 in
private theorem c1b_D1_Bp_R2_cond {K : Type u} [Field K] [CharZero K]
    (v₁ v₂ v₃ : ℤ) {c₁ c₂ s : K}
    (hc1 : c₁ ≠ 0) (hc2 : c₂ ≠ 0) (hs : s ≠ 0)
    (hv2 : 0 ≤ v₂)
    (hv3 : v₃ = v₁ + 1)
    (hneq : v₁ ≠ v₂)
    (hv_nz1 : ((v₁ : K) - (v₂ : K)) ≠ 0)
    (hs_nz1 : (((12 : K) * c₁ * (v₁ : K)) + ((12 : K) * c₁) + ((7 : K) * s)) ≠ 0)
    (hs_nz2 : (((12 : K) * c₁ * (v₁ : K)) + ((12 : K) * c₁) + s) ≠ 0)
    (hs_nz3 : (((15 : K) * c₁ * s * (v₁ : K)) - ((6 : K) * c₁ * s * (v₂ : K)) + ((9 : K) * c₁ * s) - ((9 : K) * c₁ * (v₁ : K)) + ((9 : K) * c₁ * (v₂ : K)) + (s * s) + ((18 : K) * s)) ≠ 0)
    (hs_nz4 : (((2 : K) * s) + (3 : K)) ≠ 0)
    (hs_nz5 : (((4 : K) * c₁ * (v₁ : K)) + ((4 : K) * c₁) - ((3 : K) * s)) ≠ 0)
    (hs_nz6 : (((4 : K) * c₁ * (v₁ : K)) + ((4 : K) * c₁) - s) ≠ 0)
    (hs_nz7 : ((c₁ * s * (v₁ : K)) - ((2 : K) * c₁ * s * (v₂ : K)) - (c₁ * s) - ((3 : K) * c₁ * (v₁ : K)) + ((3 : K) * c₁ * (v₂ : K)) + ((6 : K) * s)) ≠ 0)
    (hs_nz8 : (s - (3 : K)) ≠ 0)
    (hs_nz9 : ((s * (v₁ : K)) - ((2 : K) * s * (v₂ : K)) - s - ((3 : K) * (v₁ : K)) + ((3 : K) * (v₂ : K))) ≠ 0) :
    B1StepStgCond ⟨.XE (.TL), .XR, .XE (.TL), .XL, .XL, .XE (.TR), .XL, .XE (.TL), .XR, .XR, .XE (.TE 2), .XL, .XR, .XL, .XL, .XL⟩ (v₁) (v₂) (v₁ + 1) (c₁) c₂
      ⟨(-v₁ - 1), 0, (-v₂), (v₁ - v₂)⟩ ⟨(-v₃), (v₁ + v₂ - v₃ + 2), (-2 * v₂ - 1), (v₁ - v₂)⟩ ⟨(-v₁ - 1), (v₂ + 1), (-2 * v₂ - 1), (v₁ - v₂)⟩
      ⟨⟨4, 1, [(1 : K)]⟩, ⟨2, 1, [(((-c₁)) / ((2 : K))), ((c₁) / ((4 : K)))]⟩, ⟨4, 0, [(((1 : K)) / (c₂))]⟩, ⟨3, 0, [(((-c₁)) / ((2 : K) * c₂)), ((c₁) / ((4 : K) * c₂)), (((-c₁)) / ((8 : K) * c₂))]⟩⟩
      ⟨⟨3, 0, [(1 : K), (((-(v₁ : K) * c₁ * s - (9 : K) * (v₁ : K) * c₁ + (3 : K) * (v₂ : K) * c₁ - c₁ * s - (6 : K) * c₁ - (3 : K) * s + (18 : K))) / ((3 : K))), (((-(2 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * s * s + (27 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ - (12 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * s - (6 : K) * (v₁ : K) * c₁ * c₁ * s * s - (42 : K) * (v₁ : K) * c₁ * c₁ * s + (9 : K) * (v₁ : K) * c₁ * c₁ - (126 : K) * (v₁ : K) * c₁ - (9 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ + (9 : K) * (v₂ : K) * c₁ * c₁ - (18 : K) * (v₂ : K) * c₁ * s + (180 : K) * (v₂ : K) * c₁ - (4 : K) * c₁ * c₁ * s * s - (30 : K) * c₁ * c₁ * s - (18 : K) * c₁ * s + (54 : K) * c₁ + (18 : K) * s * s - (126 : K) * s + (252 : K))) / ((36 : K)))]⟩, ⟨3, -1, [c₂, (((-(15 : K) * (v₁ : K) * c₁ * c₂ - (2 : K) * (v₂ : K) * c₁ * c₂ * s + (3 : K) * (v₂ : K) * c₁ * c₂ - (2 : K) * c₁ * c₂ * s - (9 : K) * c₁ * c₂ - (6 : K) * c₂ * s + (51 : K) * c₂)) / ((6 : K))), (((-(8 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₂ * s * s - (72 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₂ * s - (45 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₂ + (60 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₂ * s + (126 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₂ - (24 : K) * (v₁ : K) * c₁ * c₁ * c₂ * s * s - (144 : K) * (v₁ : K) * c₁ * c₁ * c₂ * s - (153 : K) * (v₁ : K) * c₁ * c₁ * c₂ - (24 : K) * (v₁ : K) * c₁ * c₂ * s * s + (102 : K) * (v₁ : K) * c₁ * c₂ * s - (576 : K) * (v₁ : K) * c₁ * c₂ + (4 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₂ * s * s - (12 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₂ * s - (45 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₂ + (12 : K) * (v₂ : K) * c₁ * c₁ * c₂ * s * s + (48 : K) * (v₂ : K) * c₁ * c₁ * c₂ * s + (117 : K) * (v₂ : K) * c₁ * c₁ * c₂ + (24 : K) * (v₂ : K) * c₁ * c₂ * s * s - (198 : K) * (v₂ : K) * c₁ * c₂ * s + (324 : K) * (v₂ : K) * c₁ * c₂ - (8 : K) * c₁ * c₁ * c₂ * s * s - (72 : K) * c₁ * c₁ * c₂ * s - (72 : K) * c₁ * c₁ * c₂ - (114 : K) * c₁ * c₂ * s - (36 : K) * c₁ * c₂ + (36 : K) * c₂ * s * s - (432 : K) * c₂ * s + (1692 : K) * c₂)) / ((72 : K)))]⟩, ⟨3, 1, [(((-c₁)) / (c₂ * c₂)), ((((2 : K) * (v₁ : K) * c₁ * c₁ * s - (2 : K) * (v₂ : K) * c₁ * c₁ * s + (15 : K) * c₁)) / ((6 : K) * c₂ * c₂)), (((-(2 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * s * s + (4 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * s * s - (2 : K) * (v₁ : K) * c₁ * c₁ * c₁ * s * s - (42 : K) * (v₁ : K) * c₁ * c₁ * s - (2 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * s * s + (2 : K) * (v₂ : K) * c₁ * c₁ * c₁ * s * s + (42 : K) * (v₂ : K) * c₁ * c₁ * s - (171 : K) * c₁)) / ((36 : K) * c₂ * c₂))]⟩, ⟨3, 0, [(((-c₁)) / (c₂)), (((-(v₁ : K) * c₁ * c₁ + (v₂ : K) * c₁ * c₁)) / ((2 : K) * c₂)), (((-(v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ + (2 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ + (v₁ : K) * c₁ * c₁ * c₁ - (2 : K) * (v₁ : K) * c₁ * c₁ * s + (10 : K) * (v₁ : K) * c₁ * c₁ - (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ - (v₂ : K) * c₁ * c₁ * c₁ + (2 : K) * (v₂ : K) * c₁ * c₁ * s - (10 : K) * (v₂ : K) * c₁ * c₁)) / ((8 : K) * c₂))]⟩⟩
      ⟨⟨3, 0, [(2 : K), (((-(4 : K) * (v₁ : K) * c₁ * s - (4 : K) * c₁ * s - (3 : K) * s + (36 : K))) / ((3 : K))), ((((2 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * s * s - (33 : K) * (v₁ : K) * c₁ * s + (2 : K) * (v₂ : K) * c₁ * c₁ * s * s + (9 : K) * (v₂ : K) * c₁ * s - (24 : K) * c₁ * s - (27 : K) * s + (81 : K))) / ((9 : K)))]⟩, ⟨3, -1, [((((3 : K) * c₂)) / (s)), (((-(2 : K) * (v₁ : K) * c₁ * c₂ * s - (2 : K) * (v₂ : K) * c₁ * c₂ * s - (2 : K) * c₁ * c₂ * s - (3 : K) * c₂ * s + (42 : K) * c₂)) / ((2 : K) * s)), (((-(v₁ : K) * (v₁ : K) * c₁ * c₁ * c₂ * s * s + (2 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₂ * s * s - (7 : K) * (v₁ : K) * c₁ * c₁ * c₂ * s * s - (3 : K) * (v₁ : K) * c₁ * c₂ * s * s - (9 : K) * (v₁ : K) * c₁ * c₂ * s + (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₂ * s * s + (5 : K) * (v₂ : K) * c₁ * c₁ * c₂ * s * s + (3 : K) * (v₂ : K) * c₁ * c₂ * s * s - (27 : K) * (v₂ : K) * c₁ * c₂ * s - (4 : K) * c₁ * c₁ * c₂ * s * s - (3 : K) * c₁ * c₂ * s * s - (36 : K) * c₂ * s + (189 : K) * c₂)) / ((6 : K) * s))]⟩, ⟨3, 1, [(((-(2 : K) * c₁ * s)) / ((3 : K) * c₂ * c₂)), ((((2 : K) * c₁ * s)) / ((3 : K) * c₂ * c₂)), (((-(2 : K) * c₁ * s)) / ((3 : K) * c₂ * c₂))]⟩, ⟨3, 0, [(((-c₁)) / (c₂)), (((-(v₁ : K) * c₁ * c₁ * s + (v₂ : K) * c₁ * c₁ * s)) / ((3 : K) * c₂)), (((-(v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * s * s + (2 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * s * s + (v₁ : K) * c₁ * c₁ * c₁ * s * s + (6 : K) * (v₁ : K) * c₁ * c₁ * s - (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * s * s - (v₂ : K) * c₁ * c₁ * c₁ * s * s - (6 : K) * (v₂ : K) * c₁ * c₁ * s)) / ((18 : K) * c₂))]⟩⟩
      ⟨(-v₁ + v₂), (v₂ + 1), (-v₁ + v₃), v₃⟩ ⟨(-v₂ - v₃ - 1), (v₁ + v₂ - v₃ + 2), (-3 * v₂ - 2), (v₁ - v₂)⟩ ⟨(-v₂ - v₃ - 1), (v₁ - v₃ + 1), (-2 * v₂ - 1), (v₁ - v₂)⟩
      ⟨⟨3, 1, [(((-c₁)) / ((2 : K) * c₂)), ((c₁) / ((4 : K) * c₂)), (((-c₁)) / ((8 : K) * c₂))]⟩,
       ⟨3, 0, [(((-c₁)) / (c₂)), ((((2 : K) * (v₁ : K) * c₁ * c₁ * s + (15 : K) * (v₁ : K) * c₁ * c₁ - (3 : K) * (v₂ : K) * c₁ * c₁ + (2 : K) * c₁ * c₁ * s + (12 : K) * c₁ * c₁ + (6 : K) * c₁ * s - (36 : K) * c₁)) / ((6 : K) * c₂)), ((((4 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * s * s + (12 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * s + (45 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ + (12 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * s - (126 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ + (12 : K) * (v₁ : K) * c₁ * c₁ * c₁ * s * s + (96 : K) * (v₁ : K) * c₁ * c₁ * c₁ * s + (63 : K) * (v₁ : K) * c₁ * c₁ * c₁ + (18 : K) * (v₁ : K) * c₁ * c₁ * s + (126 : K) * (v₁ : K) * c₁ * c₁ + (45 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ - (12 : K) * (v₂ : K) * c₁ * c₁ * c₁ * s - (99 : K) * (v₂ : K) * c₁ * c₁ * c₁ + (18 : K) * (v₂ : K) * c₁ * c₁ * s - (234 : K) * (v₂ : K) * c₁ * c₁ + (8 : K) * c₁ * c₁ * c₁ * s * s + (60 : K) * c₁ * c₁ * c₁ * s + (36 : K) * c₁ * c₁ * s - (108 : K) * c₁ * c₁ - (36 : K) * c₁ * s * s + (252 : K) * c₁ * s - (504 : K) * c₁)) / ((72 : K) * c₂))]⟩,
       ⟨3, 0, [(((-(2 : K) * c₁)) / (c₂)), ((((2 : K) * (v₁ : K) * c₁ * c₁ * s + (2 : K) * (v₂ : K) * c₁ * c₁ * s + (4 : K) * c₁ * c₁ * s + (3 : K) * c₁ * s - (36 : K) * c₁)) / ((3 : K) * c₂)), ((((v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * s * s - (2 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * s * s + (5 : K) * (v₁ : K) * c₁ * c₁ * c₁ * s * s + (3 : K) * (v₁ : K) * c₁ * c₁ * s * s + (3 : K) * (v₁ : K) * c₁ * c₁ * s - (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * s * s - (7 : K) * (v₂ : K) * c₁ * c₁ * c₁ * s * s - (3 : K) * (v₂ : K) * c₁ * c₁ * s * s + (21 : K) * (v₂ : K) * c₁ * c₁ * s + (24 : K) * c₁ * c₁ * s + (27 : K) * c₁ * s - (81 : K) * c₁)) / ((9 : K) * c₂))]⟩,
       ⟨1, 1, [(1 : K)]⟩,
       ⟨1, 0, [(((2 : K)) / (c₂))]⟩,
       ⟨3, 2, [(((c₁ * c₁)) / (c₂ * c₂ * c₂)), (((-(5 : K) * c₁ * c₁)) / ((2 : K) * c₂ * c₂ * c₂)), ((((19 : K) * c₁ * c₁)) / ((4 : K) * c₂ * c₂ * c₂))]⟩,
       ⟨3, 1, [(((c₁ * c₁ * s)) / ((3 : K) * c₂ * c₂ * c₂)), (((-c₁ * c₁ * c₁ - c₁ * c₁ * s)) / ((2 : K) * c₂ * c₂ * c₂)), ((((18 : K) * c₁ * c₁ * c₁ + (7 : K) * c₁ * c₁ * s)) / ((12 : K) * c₂ * c₂ * c₂))]⟩,
       ⟨3, 0, [(((c₁ * c₁)) / (c₂ * c₂)), ((((2 : K) * (v₁ : K) * c₁ * c₁ * c₁ * s + (3 : K) * (v₁ : K) * c₁ * c₁ * c₁ - (2 : K) * (v₂ : K) * c₁ * c₁ * c₁ * s - (3 : K) * (v₂ : K) * c₁ * c₁ * c₁)) / ((6 : K) * c₂ * c₂)), ((((4 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * s * s + (12 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * s + (9 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ - (8 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s * s - (24 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s - (18 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (4 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * s * s - (9 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ - (6 : K) * (v₁ : K) * c₁ * c₁ * c₁ * s - (90 : K) * (v₁ : K) * c₁ * c₁ * c₁ + (4 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s * s + (12 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s + (9 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (4 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s * s + (9 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (6 : K) * (v₂ : K) * c₁ * c₁ * c₁ * s + (90 : K) * (v₂ : K) * c₁ * c₁ * c₁)) / ((72 : K) * c₂ * c₂))]⟩,
       ⟨3, 1, [(((-c₁)) / (c₂)), ((((2 : K) * (v₁ : K) * c₁ * c₁ * s + (6 : K) * (v₁ : K) * c₁ * c₁ - (2 : K) * (v₂ : K) * c₁ * c₁ + (2 : K) * c₁ * c₁ * s + (4 : K) * c₁ * c₁ + (3 : K) * c₁ * s - (23 : K) * c₁)) / ((2 : K) * c₂)), (((-(10 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * s * s - (72 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * s - (27 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ + (36 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * s - (10 : K) * (v₁ : K) * c₁ * c₁ * c₁ * s * s - (78 : K) * (v₁ : K) * c₁ * c₁ * c₁ * s - (9 : K) * (v₁ : K) * c₁ * c₁ * c₁ - (30 : K) * (v₁ : K) * c₁ * c₁ * s * s + (210 : K) * (v₁ : K) * c₁ * c₁ * s + (720 : K) * (v₁ : K) * c₁ * c₁ + (9 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ - (4 : K) * (v₂ : K) * c₁ * c₁ * c₁ * s * s + (24 : K) * (v₂ : K) * c₁ * c₁ * c₁ * s - (9 : K) * (v₂ : K) * c₁ * c₁ * c₁ + (18 : K) * (v₂ : K) * c₁ * c₁ * s - (378 : K) * (v₂ : K) * c₁ * c₁ - (4 : K) * c₁ * c₁ * c₁ * s * s - (18 : K) * c₁ * c₁ * c₁ * s - (30 : K) * c₁ * c₁ * s * s + (228 : K) * c₁ * c₁ * s + (342 : K) * c₁ * c₁ - (36 : K) * c₁ * s * s + (477 : K) * c₁ * s - (1503 : K) * c₁)) / ((36 : K) * c₂))]⟩,
       ⟨1, 0, [(((-c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂))]⟩,
       ⟨1, 1, [(((-c₁ * c₁ * c₁)) / ((2 : K) * c₂ * c₂))]⟩,
       ⟨3, 0, [(((-(3 : K) * c₁)) / (s)), ((((4 : K) * (v₁ : K) * c₁ * c₁ * s + (15 : K) * (v₁ : K) * c₁ * c₁ + (2 : K) * (v₂ : K) * c₁ * c₁ * s - (3 : K) * (v₂ : K) * c₁ * c₁ + (4 : K) * c₁ * c₁ * s + (12 : K) * c₁ * c₁ + (9 : K) * c₁ * s - (78 : K) * c₁)) / ((2 : K) * s)), (((-(48 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * s + (45 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ - (16 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * s * s - (36 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * s - (126 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ + (24 : K) * (v₁ : K) * c₁ * c₁ * c₁ * s * s - (12 : K) * (v₁ : K) * c₁ * c₁ * c₁ * s + (63 : K) * (v₁ : K) * c₁ * c₁ * c₁ - (24 : K) * (v₁ : K) * c₁ * c₁ * s * s + (276 : K) * (v₁ : K) * c₁ * c₁ * s + (1386 : K) * (v₁ : K) * c₁ * c₁ - (4 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * s * s + (12 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * s + (45 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ - (28 : K) * (v₂ : K) * c₁ * c₁ * c₁ * s * s - (48 : K) * (v₂ : K) * c₁ * c₁ * c₁ * s - (99 : K) * (v₂ : K) * c₁ * c₁ * c₁ - (36 : K) * (v₂ : K) * c₁ * c₁ * s * s + (288 : K) * (v₂ : K) * c₁ * c₁ * s - (486 : K) * (v₂ : K) * c₁ * c₁ + (16 : K) * c₁ * c₁ * c₁ * s * s + (12 : K) * c₁ * c₁ * c₁ * s - (24 : K) * c₁ * c₁ * s * s + (276 : K) * c₁ * c₁ * s + (900 : K) * c₁ * c₁ - (72 : K) * c₁ * s * s + (1116 : K) * c₁ * s - (4284 : K) * c₁)) / ((24 : K) * s))]⟩,
       ⟨3, -1, [c₁, (((-(4 : K) * (v₁ : K) * c₁ * c₁ * s * s - (15 : K) * (v₁ : K) * c₁ * c₁ * s - (2 : K) * (v₂ : K) * c₁ * c₁ * s * s + (3 : K) * (v₂ : K) * c₁ * c₁ * s - (6 : K) * c₁ * c₁ * s * s - (9 : K) * c₁ * c₁ * s + (9 : K) * c₁ * c₁ - (9 : K) * c₁ * s * s + (84 : K) * c₁ * s)) / ((6 : K) * s)), ((((48 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * s * s - (45 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * s + (16 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * s * s * s + (36 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * s * s + (126 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * s - (8 : K) * (v₁ : K) * c₁ * c₁ * c₁ * s * s * s + (48 : K) * (v₁ : K) * c₁ * c₁ * c₁ * s * s - (225 : K) * (v₁ : K) * c₁ * c₁ * c₁ * s - (270 : K) * (v₁ : K) * c₁ * c₁ * c₁ + (24 : K) * (v₁ : K) * c₁ * c₁ * s * s * s - (324 : K) * (v₁ : K) * c₁ * c₁ * s * s - (1566 : K) * (v₁ : K) * c₁ * c₁ * s + (4 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * s * s * s - (12 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * s * s - (45 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * s + (36 : K) * (v₂ : K) * c₁ * c₁ * c₁ * s * s * s + (24 : K) * (v₂ : K) * c₁ * c₁ * c₁ * s * s + (81 : K) * (v₂ : K) * c₁ * c₁ * c₁ * s + (54 : K) * (v₂ : K) * c₁ * c₁ * c₁ + (36 : K) * (v₂ : K) * c₁ * c₁ * s * s * s - (312 : K) * (v₂ : K) * c₁ * c₁ * s * s + (522 : K) * (v₂ : K) * c₁ * c₁ * s + (8 : K) * c₁ * c₁ * c₁ * s * s * s - (144 : K) * c₁ * c₁ * c₁ * s - (216 : K) * c₁ * c₁ * c₁ + (60 : K) * c₁ * c₁ * s * s * s - (672 : K) * c₁ * c₁ * s * s - (792 : K) * c₁ * c₁ * s + (1350 : K) * c₁ * c₁ + (72 : K) * c₁ * s * s * s - (1224 : K) * c₁ * s * s + (5184 : K) * c₁ * s)) / ((72 : K) * s))]⟩,
       ⟨3, 1, [(((-c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂)), ((((4 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * s + (15 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ + (2 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s - (3 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (6 : K) * c₁ * c₁ * c₁ * c₁ * s + (12 : K) * c₁ * c₁ * c₁ * c₁ + (9 : K) * c₁ * c₁ * c₁ * s - (69 : K) * c₁ * c₁ * c₁)) / ((6 : K) * c₂ * c₂ * c₂)), (((-(48 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s + (45 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (16 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (36 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s - (126 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (8 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (72 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s + (63 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (24 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * s * s + (204 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * s + (1116 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ - (4 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s + (12 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s + (45 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (36 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (36 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s - (99 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (36 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s * s + (252 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s - (432 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (8 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (36 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s - (60 : K) * c₁ * c₁ * c₁ * c₁ * s * s + (456 : K) * c₁ * c₁ * c₁ * c₁ * s + (684 : K) * c₁ * c₁ * c₁ * c₁ - (72 : K) * c₁ * c₁ * c₁ * s * s + (954 : K) * c₁ * c₁ * c₁ * s - (3006 : K) * c₁ * c₁ * c₁)) / ((72 : K) * c₂ * c₂ * c₂))]⟩,
       ⟨1, 1, [(((-c₁)) / ((2 : K)))]⟩,
       ⟨1, 0, [(((-c₁)) / (c₂))]⟩,
       ⟨3, -2, [(((c₂ * c₂ * c₂)) / (c₁ * c₁)), (((c₁ * c₂ * c₂ * c₂ * s + (3 : K) * c₁ * c₂ * c₂ * c₂ + (5 : K) * c₂ * c₂ * c₂ * s)) / ((2 : K) * s * c₁ * c₁)), ((((2 : K) * c₁ * c₁ * c₂ * c₂ * c₂ * s + c₁ * c₂ * c₂ * c₂ * s * s + (6 : K) * c₁ * c₂ * c₂ * c₂ + (6 : K) * c₂ * c₂ * c₂ * s)) / ((4 : K) * s * c₁ * c₁))]⟩,
       ⟨3, -1, [((((3 : K) * c₂)) / (s)), ((((2 : K) * (v₁ : K) * c₁ * c₂ * s + (3 : K) * (v₁ : K) * c₁ * c₂ - (2 : K) * (v₂ : K) * c₁ * c₂ * s - (3 : K) * (v₂ : K) * c₁ * c₂ + (2 : K) * c₁ * c₂ * s + (9 : K) * c₂)) / ((2 : K) * s)), ((((4 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₂ * s * s + (12 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₂ * s + (9 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₂ - (8 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₂ * s * s - (24 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₂ * s - (18 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₂ + (4 : K) * (v₁ : K) * c₁ * c₁ * c₂ * s * s + (12 : K) * (v₁ : K) * c₁ * c₁ * c₂ * s - (9 : K) * (v₁ : K) * c₁ * c₁ * c₂ + (30 : K) * (v₁ : K) * c₁ * c₂ * s - (36 : K) * (v₁ : K) * c₁ * c₂ + (4 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₂ * s * s + (12 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₂ * s + (9 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₂ - (4 : K) * (v₂ : K) * c₁ * c₁ * c₂ * s * s - (12 : K) * (v₂ : K) * c₁ * c₁ * c₂ * s + (9 : K) * (v₂ : K) * c₁ * c₁ * c₂ - (30 : K) * (v₂ : K) * c₁ * c₂ * s + (36 : K) * (v₂ : K) * c₁ * c₂ + (12 : K) * c₁ * c₂ * s + (36 : K) * c₂)) / ((24 : K) * s))]⟩,
       ⟨1, 0, [(1 : K)]⟩,
       ⟨3, 0, [(1 : K), (((c₁ * s + (3 : K) * c₁)) / ((2 : K) * s)), ((((2 : K) * c₁ * c₁ * s + c₁ * s * s - (5 : K) * c₁ * s - (9 : K) * c₁)) / ((4 : K) * s))]⟩,
       ⟨3, 0, [(1 : K), ((((2 : K) * c₁ * s * s - (9 : K) * c₁)) / ((6 : K) * s)), (((-(6 : K) * c₁ * c₁ * s - (4 : K) * c₁ * s * s + (27 : K) * c₁)) / ((12 : K) * s))]⟩,
       ⟨1, 0, [c₁]⟩,
       ⟨1, 0, [c₂]⟩,
       ⟨1, 0, [(1 : K)]⟩,
       ⟨3, 0, [c₁, ((((v₁ : K) * c₁ * c₁ * s + (3 : K) * (v₁ : K) * c₁ * c₁)) / ((2 : K) * s)), ((((v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * s * s + (6 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * s + (9 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ + (3 : K) * (v₁ : K) * c₁ * c₁ * c₁ * s * s - (6 : K) * (v₁ : K) * c₁ * c₁ * c₁ * s - (9 : K) * (v₁ : K) * c₁ * c₁ * c₁ + (2 : K) * (v₁ : K) * c₁ * c₁ * s * s * s - (10 : K) * (v₁ : K) * c₁ * c₁ * s * s - (18 : K) * (v₁ : K) * c₁ * c₁ * s)) / ((8 : K) * s * s))]⟩,
       ⟨3, 0, [c₂, ((((v₂ : K) * c₁ * c₂ * s + (3 : K) * (v₂ : K) * c₁ * c₂)) / ((2 : K) * s)), ((((v₂ : K) * (v₂ : K) * c₁ * c₁ * c₂ * s * s + (6 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₂ * s + (9 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₂ + (3 : K) * (v₂ : K) * c₁ * c₁ * c₂ * s * s - (6 : K) * (v₂ : K) * c₁ * c₁ * c₂ * s - (9 : K) * (v₂ : K) * c₁ * c₁ * c₂ + (2 : K) * (v₂ : K) * c₁ * c₂ * s * s * s - (10 : K) * (v₂ : K) * c₁ * c₂ * s * s - (18 : K) * (v₂ : K) * c₁ * c₂ * s)) / ((8 : K) * s * s))]⟩,
       ⟨1, 0, [(1 : K)]⟩,
       ⟨3, 0, [c₁, ((((2 : K) * (v₁ : K) * c₁ * c₁ * s * s - (9 : K) * (v₁ : K) * c₁ * c₁)) / ((6 : K) * s)), ((((4 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * s * s * s * s - (36 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * s * s + (81 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ - (4 : K) * (v₁ : K) * c₁ * c₁ * c₁ * s * s * s * s - (81 : K) * (v₁ : K) * c₁ * c₁ * c₁ - (24 : K) * (v₁ : K) * c₁ * c₁ * s * s * s + (162 : K) * (v₁ : K) * c₁ * c₁ * s)) / ((72 : K) * s * s))]⟩,
       ⟨3, 0, [c₂, ((((2 : K) * (v₂ : K) * c₁ * c₂ * s * s - (9 : K) * (v₂ : K) * c₁ * c₂)) / ((6 : K) * s)), ((((4 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₂ * s * s * s * s - (36 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₂ * s * s + (81 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₂ - (4 : K) * (v₂ : K) * c₁ * c₁ * c₂ * s * s * s * s - (81 : K) * (v₂ : K) * c₁ * c₁ * c₂ - (24 : K) * (v₂ : K) * c₁ * c₂ * s * s * s + (162 : K) * (v₂ : K) * c₁ * c₂ * s)) / ((72 : K) * s * s))]⟩,
       ⟨1, 0, [(1 : K)]⟩,
       ⟨1, 0, [((((2 : K) * c₁)) / (c₂))]⟩,
       ⟨1, 0, [(2 : K)]⟩,
       ⟨1, 0, [((((2 : K) * c₁)) / (c₂))]⟩,
       ⟨3, 2, [(((c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂)), ((((v₁ : K) * c₁ * c₁ * c₁ * c₁ * s + (3 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ - (5 : K) * c₁ * c₁ * c₁ * s)) / ((2 : K) * s * c₂ * c₂ * c₂)), ((((v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s + (6 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s + (9 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (3 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (6 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s - (9 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (2 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * s * s * s - (20 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * s * s - (48 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * s + (38 : K) * c₁ * c₁ * c₁ * s * s)) / ((8 : K) * s * s * c₂ * c₂ * c₂))]⟩,
       ⟨3, 2, [(((c₁ * c₁)) / (c₂ * c₂)), ((((v₂ : K) * c₁ * c₁ * c₁ * s + (3 : K) * (v₂ : K) * c₁ * c₁ * c₁ - (5 : K) * c₁ * c₁ * s)) / ((2 : K) * s * c₂ * c₂)), ((((v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s * s + (6 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s + (9 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (3 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s * s - (6 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s - (9 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (2 : K) * (v₂ : K) * c₁ * c₁ * c₁ * s * s * s - (20 : K) * (v₂ : K) * c₁ * c₁ * c₁ * s * s - (48 : K) * (v₂ : K) * c₁ * c₁ * c₁ * s + (38 : K) * c₁ * c₁ * s * s)) / ((8 : K) * c₂ * c₂ * s * s))]⟩,
       ⟨1, 0, [(((c₁ * c₁)) / (c₂ * c₂))]⟩,
       ⟨3, 1, [(((c₁ * c₁ * c₁ * c₁ * s)) / ((3 : K) * c₂ * c₂ * c₂ * c₂)), ((((2 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s + (3 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s - (3 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s - (9 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (9 : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (9 : K) * c₁ * c₁ * c₁ * c₁ * s)) / ((18 : K) * c₂ * c₂ * c₂ * c₂)), ((((4 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s + (12 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s + (9 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (12 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s - (54 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (54 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s - (4 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s - (45 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (54 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s - (42 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s - (144 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s + (9 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s + (54 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s + (81 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (9 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s + (54 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s + (81 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (18 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s + (144 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s + (324 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s + (324 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s + (126 : K) * c₁ * c₁ * c₁ * c₁ * s * s)) / ((216 : K) * s * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨3, 1, [(((c₁ * c₁ * c₁ * s)) / ((3 : K) * c₂ * c₂ * c₂)), ((((2 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * s * s - (9 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ - (9 : K) * c₁ * c₁ * c₁ * c₁ - (9 : K) * c₁ * c₁ * c₁ * s)) / ((18 : K) * c₂ * c₂ * c₂)), ((((4 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s - (36 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s + (81 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (4 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s - (36 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s + (81 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (60 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * s * s * s + (324 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * s + (324 : K) * c₁ * c₁ * c₁ * c₁ * s + (126 : K) * c₁ * c₁ * c₁ * s * s)) / ((216 : K) * s * c₂ * c₂ * c₂))]⟩,
       ⟨1, 5, [((((2 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (3 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s - (9 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (2 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s + (3 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s + (9 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / ((12 : K) * s * c₂ * c₂ * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 2, [(((-c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 5, [(((-(2 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s + (3 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s + (9 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (2 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (3 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s - (9 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / ((6 : K) * s * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 5, [(((-(2 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s + (3 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s + (9 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (2 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (3 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s - (9 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / ((12 : K) * s * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 2, [(((-c₁ * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 2, [(((-c₁ * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 3, [(((-(2 : K) * (v₁ : K) * c₁ * c₁ * c₁ * s * s + (3 : K) * (v₁ : K) * c₁ * c₁ * c₁ * s + (9 : K) * (v₁ : K) * c₁ * c₁ * c₁ + (2 : K) * (v₂ : K) * c₁ * c₁ * c₁ * s * s - (3 : K) * (v₂ : K) * c₁ * c₁ * c₁ * s - (9 : K) * (v₂ : K) * c₁ * c₁ * c₁)) / ((6 : K) * c₂ * s))]⟩,
       ⟨1, 3, [(((-(2 : K) * (v₁ : K) * c₁ * c₁ * c₁ * s * s + (3 : K) * (v₁ : K) * c₁ * c₁ * c₁ * s + (9 : K) * (v₁ : K) * c₁ * c₁ * c₁ + (2 : K) * (v₂ : K) * c₁ * c₁ * c₁ * s * s - (3 : K) * (v₂ : K) * c₁ * c₁ * c₁ * s - (9 : K) * (v₂ : K) * c₁ * c₁ * c₁)) / ((12 : K) * c₂ * s))]⟩,
       ⟨1, 0, [(((-c₂)) / (c₁))]⟩,
       ⟨1, -3, [(((-(6 : K) * c₂ * s)) / (((v₁ : K) - (v₂ : K)) * c₁ * c₁ * c₁ * (s - (3 : K)) * (((2 : K) * s) + (3 : K))))]⟩,
       ⟨1, -3, [(((-(12 : K) * c₂ * s)) / (((v₁ : K) - (v₂ : K)) * c₁ * c₁ * c₁ * (s - (3 : K)) * (((2 : K) * s) + (3 : K))))]⟩,
       ⟨1, 0, [(((-c₁)) / (c₂))]⟩,
       ⟨⟨1, -2, [(((-(6 : K) * c₂ * s)) / (((v₁ : K) - (v₂ : K)) * c₁ * c₁ * c₁ * (s - (3 : K)) * (((2 : K) * s) + (3 : K))))]⟩, ⟨1, -2, [((((6 : K) * c₂ * s)) / (((v₁ : K) - (v₂ : K)) * c₁ * c₁ * (s - (3 : K)) * (((2 : K) * s) + (3 : K))))]⟩, ⟨1, -3, [(((-(12 : K) * s)) / (((v₁ : K) - (v₂ : K)) * c₁ * c₁ * c₁ * (s - (3 : K)) * (((2 : K) * s) + (3 : K))))]⟩, ⟨1, -3, [((((12 : K) * s)) / (((v₁ : K) - (v₂ : K)) * c₁ * c₁ * (s - (3 : K)) * (((2 : K) * s) + (3 : K))))]⟩⟩,
       ⟨⟨1, 3, [(((-(2 : K) * (v₁ : K) * c₁ * c₁ * c₁ * s * s + (3 : K) * (v₁ : K) * c₁ * c₁ * c₁ * s + (9 : K) * (v₁ : K) * c₁ * c₁ * c₁ + (2 : K) * (v₂ : K) * c₁ * c₁ * c₁ * s * s - (3 : K) * (v₂ : K) * c₁ * c₁ * c₁ * s - (9 : K) * (v₂ : K) * c₁ * c₁ * c₁)) / ((6 : K) * c₂ * s))]⟩, ⟨1, 1, [((((2 : K) * (v₁ : K) * c₁ * c₁ * c₂ * s * s - (3 : K) * (v₁ : K) * c₁ * c₁ * c₂ * s - (9 : K) * (v₁ : K) * c₁ * c₁ * c₂ - (2 : K) * (v₂ : K) * c₁ * c₁ * c₂ * s * s + (3 : K) * (v₂ : K) * c₁ * c₁ * c₂ * s + (9 : K) * (v₂ : K) * c₁ * c₁ * c₂)) / ((6 : K) * s))]⟩, ⟨1, 2, [(((c₁ * c₁)) / (c₂ * c₂ * c₂))]⟩, ⟨1, 0, [(((-c₁)) / (c₂))]⟩⟩,
       ⟨⟨1, 3, [(((-(2 : K) * (v₁ : K) * c₁ * c₁ * c₁ * s * s + (3 : K) * (v₁ : K) * c₁ * c₁ * c₁ * s + (9 : K) * (v₁ : K) * c₁ * c₁ * c₁ + (2 : K) * (v₂ : K) * c₁ * c₁ * c₁ * s * s - (3 : K) * (v₂ : K) * c₁ * c₁ * c₁ * s - (9 : K) * (v₂ : K) * c₁ * c₁ * c₁)) / ((12 : K) * c₂ * s))]⟩, ⟨1, 2, [(((-(2 : K) * (v₁ : K) * c₁ * c₁ * c₁ * s * s + (3 : K) * (v₁ : K) * c₁ * c₁ * c₁ * s + (9 : K) * (v₁ : K) * c₁ * c₁ * c₁ + (2 : K) * (v₂ : K) * c₁ * c₁ * c₁ * s * s - (3 : K) * (v₂ : K) * c₁ * c₁ * c₁ * s - (9 : K) * (v₂ : K) * c₁ * c₁ * c₁)) / ((4 : K) * s * s))]⟩, ⟨1, 1, [(((-c₁ * s)) / ((3 : K) * c₂ * c₂))]⟩, ⟨1, 0, [(((-c₁)) / (c₂))]⟩⟩⟩ := by
  dsimp (config := { zeta := true, beta := true, iota := true, proj := true }) only [B1StepStgCond]
  try generalize h__d4 : (((15 : K) * c₁ * s * (v₁ : K)) - ((6 : K) * c₁ * s * (v₂ : K)) + ((9 : K) * c₁ * s) - ((9 : K) * c₁ * (v₁ : K)) + ((9 : K) * c₁ * (v₂ : K)) + (s * s) + ((18 : K) * s)) = d__4 at *
  try generalize h__d8 : ((c₁ * s * (v₁ : K)) - ((2 : K) * c₁ * s * (v₂ : K)) - (c₁ * s) - ((3 : K) * c₁ * (v₁ : K)) + ((3 : K) * c₁ * (v₂ : K)) + ((6 : K) * s)) = d__8 at *
  try generalize h__d10 : ((s * (v₁ : K)) - ((2 : K) * s * (v₂ : K)) - s - ((3 : K) * (v₁ : K)) + ((3 : K) * (v₂ : K))) = d__10 at *
  try generalize h__d2 : (((12 : K) * c₁ * (v₁ : K)) + ((12 : K) * c₁) + ((7 : K) * s)) = d__2 at *
  try generalize h__d6 : (((4 : K) * c₁ * (v₁ : K)) + ((4 : K) * c₁) - ((3 : K) * s)) = d__6 at *
  try generalize h__d3 : (((12 : K) * c₁ * (v₁ : K)) + ((12 : K) * c₁) + s) = d__3 at *
  try generalize h__d7 : (((4 : K) * c₁ * (v₁ : K)) + ((4 : K) * c₁) - s) = d__7 at *
  try generalize h__d5 : (((2 : K) * s) + (3 : K)) = d__5 at *
  try generalize h__d1 : ((v₁ : K) - (v₂ : K)) = d__1 at *
  try generalize h__d9 : (s - (3 : K)) = d__9 at *
  refine ⟨⟨by omega, by omega, by omega, by omega, by omega, by omega,
      by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
      by omega, by omega, by omega, by omega⟩,
     ⟨by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero ((by norm_num : (2 : K) ≠ 0)) (hc2))⟩, by b1_jp,
      (by b1_om), by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (hs) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (3 : K) ≠ 0)) hc2) hc2) hc2))⟩, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal hc1⟩, by b1_jp,
      (by b1_om), by b1_jp⟩,
     ⟨⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-1 : K) ≠ 0)) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-1 : K) ≠ 0)) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-1 : K) ≠ 0)) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero ((by norm_num : (-1 : K) ≠ 0)) hc1) (hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero ((by norm_num : (-1 : K) ≠ 0)) hc1) (hc2)), by b1_om, by b1_om, by b1_eq⟩,
      by b1_jp,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (hc1) hc1) (mul_ne_zero (hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩⟩,
     ⟨by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev⟩,
     ⟨by b1_jp, ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (by norm_num : (2 : K) ≠ 0)⟩, by b1_jp, by b1_jp,
      by b1_jp, (by b1_om), by b1_jp,
      by b1_jp, by b1_jp, (by b1_om), by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_zto, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hv_nz1) hc1) hc1) hc1) hc1) hc1) hc1) hc1) hc1) hs_nz8) hs_nz4) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (12 : K) ≠ 0)) hs) hc2) hc2) hc2) hc2) hc2) hc2))⟩, by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp⟩,
     ⟨⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hc1) hc1) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hc1) hc1) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hc1) hc1) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-1 : K) ≠ 0)) hv_nz1) hc1) hc1) hc1) hs_nz8) hs_nz4) (mul_ne_zero (mul_ne_zero ((by norm_num : (6 : K) ≠ 0)) hc2) hs)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-1 : K) ≠ 0)) hv_nz1) hc1) hc1) hc1) hs_nz8) hs_nz4) (mul_ne_zero (mul_ne_zero ((by norm_num : (12 : K) ≠ 0)) hc2) hs)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero ((by norm_num : (-1 : K) ≠ 0)) hc2) (hc1)), by b1_om, by b1_om, by b1_eq⟩,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp⟩⟩

set_option linter.unusedVariables false in
set_option maxHeartbeats 2400000 in
private theorem c1b_D1_Bp_R3_cond {K : Type u} [Field K] [CharZero K]
    (v₁ v₂ v₃ : ℤ) {c₁ c₂ s : K}
    (hc1 : c₁ ≠ 0) (hc2 : c₂ ≠ 0) (hs : s ≠ 0)
    (hv2 : 0 ≤ v₂)
    (hv3 : v₃ = v₁ + 1)
    (hneq : v₁ ≠ v₂)
    (hv_nz1 : ((v₁ : K) - (v₂ : K)) ≠ 0)
    (hs_nz1 : (((12 : K) * c₁ * (v₁ : K)) + ((12 : K) * c₁) + ((7 : K) * s)) ≠ 0)
    (hs_nz2 : (((12 : K) * c₁ * (v₁ : K)) + ((12 : K) * c₁) + s) ≠ 0)
    (hs_nz3 : (((15 : K) * c₁ * s * (v₁ : K)) - ((6 : K) * c₁ * s * (v₂ : K)) + ((9 : K) * c₁ * s) - ((9 : K) * c₁ * (v₁ : K)) + ((9 : K) * c₁ * (v₂ : K)) + (s * s) + ((18 : K) * s)) ≠ 0)
    (hs_nz4 : (((2 : K) * s) + (3 : K)) ≠ 0)
    (hs_nz5 : (((4 : K) * c₁ * (v₁ : K)) + ((4 : K) * c₁) - ((3 : K) * s)) ≠ 0)
    (hs_nz6 : (((4 : K) * c₁ * (v₁ : K)) + ((4 : K) * c₁) - s) ≠ 0)
    (hs_nz7 : ((c₁ * s * (v₁ : K)) - ((2 : K) * c₁ * s * (v₂ : K)) - (c₁ * s) - ((3 : K) * c₁ * (v₁ : K)) + ((3 : K) * c₁ * (v₂ : K)) + ((6 : K) * s)) ≠ 0)
    (hs_nz8 : (s - (3 : K)) ≠ 0)
    (hs_nz9 : ((s * (v₁ : K)) - ((2 : K) * s * (v₂ : K)) - s - ((3 : K) * (v₁ : K)) + ((3 : K) * (v₂ : K))) ≠ 0) :
    B1StepStgCond ⟨.XE (.TL), .XR, .XE (.TL), .XL, .XL, .XE (.TR), .XL, .XE (.TL), .XE (.TR), .XL, .XR, .XL, .XR, .XL, .XE (.TL), .XL⟩ (v₁) (v₂) (v₁ + 1) (c₁) c₂
      ⟨(-v₁ + v₂), (v₂ + 1), (-v₁ + v₃), v₃⟩ ⟨(-2 * v₁ + v₃ - 2), (-v₁ + v₃ - 1), (-v₂), (v₁ - v₂)⟩ ⟨(-v₁ - 1), (-v₁ + v₃ - 1), (-v₂), (-v₂ + v₃ - 1)⟩
      ⟨⟨1, -2, [(((-(6 : K) * c₂ * s)) / (((v₁ : K) - (v₂ : K)) * c₁ * c₁ * c₁ * (s - (3 : K)) * (((2 : K) * s) + (3 : K))))]⟩, ⟨1, -2, [((((6 : K) * c₂ * s)) / (((v₁ : K) - (v₂ : K)) * c₁ * c₁ * (s - (3 : K)) * (((2 : K) * s) + (3 : K))))]⟩, ⟨1, -3, [(((-(12 : K) * s)) / (((v₁ : K) - (v₂ : K)) * c₁ * c₁ * c₁ * (s - (3 : K)) * (((2 : K) * s) + (3 : K))))]⟩, ⟨1, -3, [((((12 : K) * s)) / (((v₁ : K) - (v₂ : K)) * c₁ * c₁ * (s - (3 : K)) * (((2 : K) * s) + (3 : K))))]⟩⟩
      ⟨⟨1, 2, [(1 : K)]⟩, ⟨1, 2, [(((-c₁)) / ((3 : K)))]⟩, ⟨1, 0, [(((2 : K)) / (c₂))]⟩, ⟨1, 0, [(((-(2 : K) * c₁)) / ((3 : K) * c₂))]⟩⟩
      ⟨⟨1, 2, [((((3 : K) * s)) / ((2 : K)))]⟩, ⟨1, 2, [(((-(3 : K) * c₁ * s)) / ((2 : K)))]⟩, ⟨1, 1, [(((3 : K)) / ((2 : K) * c₂))]⟩, ⟨1, 1, [(((-(3 : K) * c₁)) / ((2 : K) * c₂))]⟩⟩
      ⟨(-3 * v₁ + v₂ + 2 * v₃ - 2), (-2 * v₁ + v₂ + 2 * v₃ - 1), (-2 * v₁ + 2 * v₃ - 1), (-v₁ + 2 * v₃ - 1)⟩ ⟨(-v₃), (v₁ - v₃ + 1), (-v₁ - v₂ + v₃ - 1), (-v₂ + v₃ - 1)⟩ ⟨(-v₃), (v₁ - v₂ - v₃), 1, (v₁ - v₂)⟩
      ⟨⟨1, -5, [(((-(72 : K) * c₂ * s * s)) / (((v₁ : K) - (v₂ : K)) * ((v₁ : K) - (v₂ : K)) * c₁ * c₁ * c₁ * c₁ * c₁ * (s - (3 : K)) * (s - (3 : K)) * (((2 : K) * s) + (3 : K)) * (((2 : K) * s) + (3 : K))))]⟩,
       ⟨1, 2, [(((-(2 : K) * c₁)) / ((3 : K) * c₂))]⟩,
       ⟨1, 3, [(((-(9 : K) * c₁ * s)) / ((4 : K) * c₂))]⟩,
       ⟨1, 0, [(((-(6 : K) * c₂ * s)) / (((v₁ : K) - (v₂ : K)) * c₁ * c₁ * c₁ * (s - (3 : K)) * (((2 : K) * s) + (3 : K))))]⟩,
       ⟨1, -1, [(((-(18 : K) * s * s)) / (((v₁ : K) - (v₂ : K)) * c₁ * c₁ * c₁ * (s - (3 : K)) * (((2 : K) * s) + (3 : K))))]⟩,
       ⟨1, -1, [((((18 : K) * s)) / (((v₁ : K) - (v₂ : K)) * c₂ * c₁ * c₁ * (s - (3 : K)) * (((2 : K) * s) + (3 : K))))]⟩,
       ⟨1, -2, [((((18 : K) * s)) / (((v₁ : K) - (v₂ : K)) * c₂ * c₁ * c₁ * (s - (3 : K)) * (((2 : K) * s) + (3 : K))))]⟩,
       ⟨1, 1, [(((c₁ * c₁)) / (c₂ * c₂))]⟩,
       ⟨1, -1, [(((-(108 : K) * c₂ * s * s * s)) / (((v₁ : K) - (v₂ : K)) * ((v₁ : K) - (v₂ : K)) * c₁ * c₁ * c₁ * c₁ * c₁ * (s - (3 : K)) * (s - (3 : K)) * (((2 : K) * s) + (3 : K)) * (((2 : K) * s) + (3 : K))))]⟩,
       ⟨1, 0, [((((18 : K) * s * s)) / (((v₁ : K) - (v₂ : K)) * c₂ * c₂ * (s - (3 : K)) * (((2 : K) * s) + (3 : K))))]⟩,
       ⟨1, 1, [((((6 : K) * s)) / (((v₁ : K) - (v₂ : K)) * c₂ * (s - (3 : K)) * (((2 : K) * s) + (3 : K))))]⟩,
       ⟨1, 2, [(((-(6 : K) * s * s)) / (((v₁ : K) - (v₂ : K)) * c₁ * (s - (3 : K)) * (((2 : K) * s) + (3 : K))))]⟩,
       ⟨1, 1, [((((6 : K) * s * s)) / (((v₁ : K) - (v₂ : K)) * c₁ * (s - (3 : K)) * (((2 : K) * s) + (3 : K))))]⟩,
       ⟨1, 0, [(((-(108 : K) * s * s * s)) / (((v₁ : K) - (v₂ : K)) * ((v₁ : K) - (v₂ : K)) * c₂ * c₁ * c₁ * c₁ * (s - (3 : K)) * (s - (3 : K)) * (((2 : K) * s) + (3 : K)) * (((2 : K) * s) + (3 : K))))]⟩,
       ⟨1, 0, [((((6 : K) * c₂ * s)) / (((v₁ : K) - (v₂ : K)) * c₁ * c₁ * (s - (3 : K)) * (((2 : K) * s) + (3 : K))))]⟩,
       ⟨1, -1, [((((18 : K) * s * s)) / (((v₁ : K) - (v₂ : K)) * c₁ * c₁ * (s - (3 : K)) * (((2 : K) * s) + (3 : K))))]⟩,
       ⟨1, 1, [((((2 : K) * (v₁ : K) * c₁ * c₁ * c₂ * s * s - (3 : K) * (v₁ : K) * c₁ * c₁ * c₂ * s - (9 : K) * (v₁ : K) * c₁ * c₁ * c₂ - (2 : K) * (v₂ : K) * c₁ * c₁ * c₂ * s * s + (3 : K) * (v₂ : K) * c₁ * c₁ * c₂ * s + (9 : K) * (v₂ : K) * c₁ * c₁ * c₂)) / ((18 : K) * s))]⟩,
       ⟨1, 3, [((((2 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * s * s - (3 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * s - (9 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ - (2 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s * s + (3 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s + (9 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁)) / ((18 : K) * c₂ * s))]⟩,
       ⟨1, 0, [(1 : K)]⟩,
       ⟨1, 0, [(1 : K)]⟩,
       ⟨1, 0, [(1 : K)]⟩,
       ⟨1, 0, [c₁]⟩,
       ⟨1, 0, [c₂]⟩,
       ⟨1, 0, [(1 : K)]⟩,
       ⟨1, 0, [c₁]⟩,
       ⟨1, 0, [c₂]⟩,
       ⟨1, 0, [(1 : K)]⟩,
       ⟨1, 0, [c₁]⟩,
       ⟨1, 0, [c₂]⟩,
       ⟨1, 0, [(1 : K)]⟩,
       ⟨1, -1, [(((-(18 : K) * s * s)) / (((v₁ : K) - (v₂ : K)) * c₁ * c₁ * (s - (3 : K)) * (((2 : K) * s) + (3 : K))))]⟩,
       ⟨1, -1, [(((-(18 : K) * c₂ * s * s)) / (((v₁ : K) - (v₂ : K)) * c₁ * c₁ * c₁ * (s - (3 : K)) * (((2 : K) * s) + (3 : K))))]⟩,
       ⟨1, -2, [((((324 : K) * c₂ * s * s * s * s)) / (((v₁ : K) - (v₂ : K)) * ((v₁ : K) - (v₂ : K)) * c₁ * c₁ * c₁ * c₁ * c₁ * (s - (3 : K)) * (s - (3 : K)) * (((2 : K) * s) + (3 : K)) * (((2 : K) * s) + (3 : K))))]⟩,
       ⟨1, -1, [((((18 : K) * s)) / (((v₁ : K) - (v₂ : K)) * c₁ * c₂ * (s - (3 : K)) * (((2 : K) * s) + (3 : K))))]⟩,
       ⟨1, -1, [((((18 : K) * s)) / (((v₁ : K) - (v₂ : K)) * c₁ * c₁ * (s - (3 : K)) * (((2 : K) * s) + (3 : K))))]⟩,
       ⟨1, 1, [(((c₁ * c₁)) / (c₂ * c₂))]⟩,
       ⟨1, -1, [((((18 : K) * s)) / (((v₁ : K) - (v₂ : K)) * c₂ * c₂ * (s - (3 : K)) * (((2 : K) * s) + (3 : K))))]⟩,
       ⟨1, 1, [(((c₁ * c₁)) / (c₂ * c₂))]⟩,
       ⟨1, 0, [((((18 : K) * c₁ * s)) / (((v₁ : K) - (v₂ : K)) * c₂ * c₂ * c₂ * (s - (3 : K)) * (((2 : K) * s) + (3 : K))))]⟩,
       ⟨1, -1, [((((324 : K) * s * s * s)) / (((v₁ : K) - (v₂ : K)) * ((v₁ : K) - (v₂ : K)) * c₁ * c₂ * c₂ * c₂ * (s - (3 : K)) * (s - (3 : K)) * (((2 : K) * s) + (3 : K)) * (((2 : K) * s) + (3 : K))))]⟩,
       ⟨1, -1, [((((324 : K) * s * s * s)) / (((v₁ : K) - (v₂ : K)) * ((v₁ : K) - (v₂ : K)) * c₁ * c₂ * c₂ * c₂ * (s - (3 : K)) * (s - (3 : K)) * (((2 : K) * s) + (3 : K)) * (((2 : K) * s) + (3 : K))))]⟩,
       ⟨1, -1, [((((324 : K) * s * s * s)) / (((v₁ : K) - (v₂ : K)) * ((v₁ : K) - (v₂ : K)) * c₁ * c₂ * c₂ * c₂ * (s - (3 : K)) * (s - (3 : K)) * (((2 : K) * s) + (3 : K)) * (((2 : K) * s) + (3 : K))))]⟩,
       ⟨1, -1, [((((324 : K) * s * s * s)) / (((v₁ : K) - (v₂ : K)) * ((v₁ : K) - (v₂ : K)) * c₁ * c₁ * c₂ * c₂ * (s - (3 : K)) * (s - (3 : K)) * (((2 : K) * s) + (3 : K)) * (((2 : K) * s) + (3 : K))))]⟩,
       ⟨1, -1, [((((324 : K) * s * s * s)) / (((v₁ : K) - (v₂ : K)) * ((v₁ : K) - (v₂ : K)) * c₁ * c₁ * c₂ * c₂ * (s - (3 : K)) * (s - (3 : K)) * (((2 : K) * s) + (3 : K)) * (((2 : K) * s) + (3 : K))))]⟩,
       ⟨1, 0, [(-(1 : K))]⟩,
       ⟨1, 0, [(-(1 : K))]⟩,
       ⟨1, 0, [(((-c₂)) / (c₁))]⟩,
       ⟨1, 0, [(-(1 : K))]⟩,
       ⟨1, 0, [(-(1 : K))]⟩,
       ⟨1, 0, [(((-c₁)) / (c₂))]⟩,
       ⟨⟨1, 0, [((((6 : K) * c₂ * s)) / (((v₁ : K) - (v₂ : K)) * c₁ * c₁ * c₁ * (s - (3 : K)) * (((2 : K) * s) + (3 : K))))]⟩, ⟨1, 0, [(((-(6 : K) * c₂ * s)) / (((v₁ : K) - (v₂ : K)) * c₁ * c₁ * (s - (3 : K)) * (((2 : K) * s) + (3 : K))))]⟩, ⟨1, -1, [((((18 : K) * s * s)) / (((v₁ : K) - (v₂ : K)) * c₁ * c₁ * c₁ * (s - (3 : K)) * (((2 : K) * s) + (3 : K))))]⟩, ⟨1, -1, [(((-(18 : K) * s * s)) / (((v₁ : K) - (v₂ : K)) * c₁ * c₁ * (s - (3 : K)) * (((2 : K) * s) + (3 : K))))]⟩⟩,
       ⟨⟨1, 0, [(-(1 : K))]⟩, ⟨1, 1, [((((2 : K) * (v₁ : K) * c₁ * c₁ * c₁ * s * s - (3 : K) * (v₁ : K) * c₁ * c₁ * c₁ * s - (9 : K) * (v₁ : K) * c₁ * c₁ * c₁ - (2 : K) * (v₂ : K) * c₁ * c₁ * c₁ * s * s + (3 : K) * (v₂ : K) * c₁ * c₁ * c₁ * s + (9 : K) * (v₂ : K) * c₁ * c₁ * c₁)) / ((18 : K) * s))]⟩, ⟨1, -1, [((((18 : K) * s)) / (((v₁ : K) - (v₂ : K)) * c₂ * c₁ * c₁ * (s - (3 : K)) * (((2 : K) * s) + (3 : K))))]⟩, ⟨1, 0, [(((-c₁)) / (c₂))]⟩⟩,
       ⟨⟨1, 0, [(-(1 : K))]⟩, ⟨1, 3, [(((-(2 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * s * s + (3 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * s + (9 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ + (2 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s * s - (3 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s - (9 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁)) / ((18 : K) * c₂ * s))]⟩, ⟨1, -2, [(((-(18 : K) * s)) / (((v₁ : K) - (v₂ : K)) * c₁ * c₁ * c₁ * (s - (3 : K)) * (((2 : K) * s) + (3 : K))))]⟩, ⟨1, 1, [(((-c₁)) / (c₂))]⟩⟩⟩ := by
  dsimp (config := { zeta := true, beta := true, iota := true, proj := true }) only [B1StepStgCond]
  try generalize h__d4 : (((15 : K) * c₁ * s * (v₁ : K)) - ((6 : K) * c₁ * s * (v₂ : K)) + ((9 : K) * c₁ * s) - ((9 : K) * c₁ * (v₁ : K)) + ((9 : K) * c₁ * (v₂ : K)) + (s * s) + ((18 : K) * s)) = d__4 at *
  try generalize h__d8 : ((c₁ * s * (v₁ : K)) - ((2 : K) * c₁ * s * (v₂ : K)) - (c₁ * s) - ((3 : K) * c₁ * (v₁ : K)) + ((3 : K) * c₁ * (v₂ : K)) + ((6 : K) * s)) = d__8 at *
  try generalize h__d10 : ((s * (v₁ : K)) - ((2 : K) * s * (v₂ : K)) - s - ((3 : K) * (v₁ : K)) + ((3 : K) * (v₂ : K))) = d__10 at *
  try generalize h__d2 : (((12 : K) * c₁ * (v₁ : K)) + ((12 : K) * c₁) + ((7 : K) * s)) = d__2 at *
  try generalize h__d6 : (((4 : K) * c₁ * (v₁ : K)) + ((4 : K) * c₁) - ((3 : K) * s)) = d__6 at *
  try generalize h__d3 : (((12 : K) * c₁ * (v₁ : K)) + ((12 : K) * c₁) + s) = d__3 at *
  try generalize h__d7 : (((4 : K) * c₁ * (v₁ : K)) + ((4 : K) * c₁) - s) = d__7 at *
  try generalize h__d5 : (((2 : K) * s) + (3 : K)) = d__5 at *
  try generalize h__d1 : ((v₁ : K) - (v₂ : K)) = d__1 at *
  try generalize h__d9 : (s - (3 : K)) = d__9 at *
  refine ⟨⟨by omega, by omega, by omega, by omega, by omega, by omega,
      by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
      by omega, by omega, by omega, by omega⟩,
     ⟨by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-18 : K) ≠ 0)) hs) hs) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hv_nz1) hc1) hc1) hc1) hs_nz8) hs_nz4))⟩, by b1_jp,
      (by b1_om), by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero ((by norm_num : (18 : K) ≠ 0)) hs) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hv_nz1) hc2) hc1) hc1) hs_nz8) hs_nz4))⟩, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (6 : K) ≠ 0)) hs) hs) (mul_ne_zero (mul_ne_zero (mul_ne_zero (hv_nz1) hc1) hs_nz8) hs_nz4))⟩, by b1_jp,
      (by b1_om), by b1_jp⟩,
     ⟨⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-108 : K) ≠ 0)) hs) hs) hs) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hv_nz1) hv_nz1) hc2) hc1) hc1) hc1) hs_nz8) hs_nz8) hs_nz4) hs_nz4)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-108 : K) ≠ 0)) hs) hs) hs) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hv_nz1) hv_nz1) hc2) hc1) hc1) hc1) hs_nz8) hs_nz8) hs_nz4) hs_nz4)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-108 : K) ≠ 0)) hs) hs) hs) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hv_nz1) hv_nz1) hc2) hc1) hc1) hc1) hs_nz8) hs_nz8) hs_nz4) hs_nz4)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-108 : K) ≠ 0)) hc2) hs) hs) hs) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hv_nz1) hv_nz1) hc1) hc1) hc1) hc1) hc1) hs_nz8) hs_nz8) hs_nz4) hs_nz4)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-108 : K) ≠ 0)) hc2) hs) hs) hs) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hv_nz1) hv_nz1) hc1) hc1) hc1) hc1) hc1) hs_nz8) hs_nz8) hs_nz4) hs_nz4)), by b1_om, by b1_om, by b1_eq⟩,
      by b1_jp,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (hc1) hc1) (mul_ne_zero (hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩⟩,
     ⟨by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev⟩,
     ⟨by b1_jp, ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-18 : K) ≠ 0)) hc2) hs) hs) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hv_nz1) hc1) hc1) hc1) hs_nz8) hs_nz4))⟩, by b1_jp, by b1_jp,
      by b1_jp, ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero ((by norm_num : (18 : K) ≠ 0)) hs) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hv_nz1) hc1) hc1) hs_nz8) hs_nz4))⟩, by b1_jp,
      by b1_jp, by b1_jp, (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (324 : K) ≠ 0)) hs) hs) hs) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hv_nz1) hv_nz1) hc1) hc1) hc2) hc2) hs_nz8) hs_nz8) hs_nz4) hs_nz4))⟩, by b1_jp,
      (by b1_om), by b1_jp⟩,
     ⟨⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-324 : K) ≠ 0)) hs) hs) hs) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hv_nz1) hv_nz1) hc1) hc2) hc2) hc2) hs_nz8) hs_nz8) hs_nz4) hs_nz4)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-324 : K) ≠ 0)) hs) hs) hs) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hv_nz1) hv_nz1) hc1) hc2) hc2) hc2) hs_nz8) hs_nz8) hs_nz4) hs_nz4)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-324 : K) ≠ 0)) hs) hs) hs) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hv_nz1) hv_nz1) hc1) hc2) hc2) hc2) hs_nz8) hs_nz8) hs_nz4) hs_nz4)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (by norm_num : (-1 : K) ≠ 0), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (by norm_num : (-1 : K) ≠ 0), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero ((by norm_num : (-1 : K) ≠ 0)) hc2) (hc1)), by b1_om, by b1_om, by b1_eq⟩,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp⟩⟩

set_option maxHeartbeats 6000000 in
theorem classB1_c1b_D1_Bp_norm {K : Type u} [Field K] [CharZero K]
    {F₀ F₁ F₂ F₃ : RatFunc K} {v₁ v₂ v₃ : ℤ} {c₁ c₂ : K}
    (hc1 : c₁ ≠ 0) (hc2 : c₂ ≠ 0)
    (hF₀ : HasOrdVal F₀ 0 1) (hF₁ : HasOrdVal F₁ v₁ c₁)
    (hF₂ : HasOrdVal F₂ v₂ c₂) (hF₃ : HasOrdVal F₃ v₃ 1)
    (hv2 : 0 ≤ v₂) (hv3 : v₃ = v₁ + 1) (hneq : v₁ ≠ v₂) :
    B1NormGoal F₀ F₁ F₂ F₃ := by
  rw [hv3] at hF₃
  have hv_nz1 : ((v₁ : K) - (v₂ : K)) ≠ 0 := by
    have heq : ((v₁ : K) - (v₂ : K)) = (((v₁ - v₂) : ℤ) : K) := by push_cast; ring
    rw [heq]; exact Int.cast_ne_zero.mpr (by omega)
  let sP0 : Polynomial K := polyOfList [(((12 : K) * c₁ * (v₁ : K)) + ((12 : K) * c₁)), (7 : K)]
  let sP1 : Polynomial K := polyOfList [(((12 : K) * c₁ * (v₁ : K)) + ((12 : K) * c₁)), (1 : K)]
  let sP2 : Polynomial K := polyOfList [(-((9 : K) * c₁ * (v₁ : K)) + ((9 : K) * c₁ * (v₂ : K))), (((15 : K) * c₁ * (v₁ : K)) - ((6 : K) * c₁ * (v₂ : K)) + ((9 : K) * c₁) + (18 : K)), (1 : K)]
  let sP3 : Polynomial K := polyOfList [(3 : K), (2 : K)]
  let sP4 : Polynomial K := polyOfList [(((4 : K) * c₁ * (v₁ : K)) + ((4 : K) * c₁)), (-3 : K)]
  let sP5 : Polynomial K := polyOfList [(((4 : K) * c₁ * (v₁ : K)) + ((4 : K) * c₁)), (-1 : K)]
  let sP6 : Polynomial K := polyOfList [(-((3 : K) * c₁ * (v₁ : K)) + ((3 : K) * c₁ * (v₂ : K))), ((c₁ * (v₁ : K)) - ((2 : K) * c₁ * (v₂ : K)) - c₁ + (6 : K))]
  let sP7 : Polynomial K := polyOfList [(-3 : K), (1 : K)]
  let sP8 : Polynomial K := polyOfList [(-((3 : K) * (v₁ : K)) + ((3 : K) * (v₂ : K))), ((v₁ : K) - ((2 : K) * (v₂ : K)) - (1 : K))]
  obtain ⟨s, hs, hs_all⟩ := exists_ne_zero_eval_ne_zero [sP0, sP1, sP2, sP3, sP4, sP5, sP6, sP7, sP8] (by
    intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact poly_ne_zero_of_coeff 1 (by rw [polyOfList_coeff]; dsimp [listCoeff, List.getD]; exact (by norm_num : (7 : K) ≠ 0))
    · exact poly_ne_zero_of_coeff 1 (by rw [polyOfList_coeff]; dsimp [listCoeff, List.getD]; exact (by norm_num : (1 : K) ≠ 0))
    · exact poly_ne_zero_of_coeff 2 (by rw [polyOfList_coeff]; dsimp [listCoeff, List.getD]; exact (by norm_num : (1 : K) ≠ 0))
    · exact poly_ne_zero_of_coeff 0 (by rw [polyOfList_coeff]; dsimp [listCoeff, List.getD]; exact (by norm_num : (3 : K) ≠ 0))
    · exact poly_ne_zero_of_coeff 1 (by rw [polyOfList_coeff]; dsimp [listCoeff, List.getD]; exact (by norm_num : (-3 : K) ≠ 0))
    · exact poly_ne_zero_of_coeff 1 (by rw [polyOfList_coeff]; dsimp [listCoeff, List.getD]; exact (by norm_num : (-1 : K) ≠ 0))
    · exact poly_ne_zero_of_coeff 0 (by rw [polyOfList_coeff]; dsimp [listCoeff, List.getD]; exact (by have h_fac : (-((3 : K) * c₁ * (v₁ : K)) + ((3 : K) * c₁ * (v₂ : K))) = (-3 : K) * c₁ * ((v₁ : K) - (v₂ : K)) := (by ring); rw [h_fac]; exact mul_ne_zero (mul_ne_zero ((by norm_num : (-3 : K) ≠ 0)) hc1) hv_nz1 : (-((3 : K) * c₁ * (v₁ : K)) + ((3 : K) * c₁ * (v₂ : K))) ≠ 0))
    · exact poly_ne_zero_of_coeff 0 (by rw [polyOfList_coeff]; dsimp [listCoeff, List.getD]; exact (by norm_num : (-3 : K) ≠ 0))
    · exact poly_ne_zero_of_coeff 0 (by rw [polyOfList_coeff]; dsimp [listCoeff, List.getD]; exact (by have h_fac : (-((3 : K) * (v₁ : K)) + ((3 : K) * (v₂ : K))) = (-3 : K) * ((v₁ : K) - (v₂ : K)) := (by ring); rw [h_fac]; exact mul_ne_zero ((by norm_num : (-3 : K) ≠ 0)) hv_nz1 : (-((3 : K) * (v₁ : K)) + ((3 : K) * (v₂ : K))) ≠ 0))
  )
  have hs_nz1 : (((12 : K) * c₁ * (v₁ : K)) + ((12 : K) * c₁) + ((7 : K) * s)) ≠ 0 := by
    have hev := hs_all sP0 (by simp)
    convert hev using 1; simp only [sP0, polyOfList, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_zero]; ring
  have hs_nz2 : (((12 : K) * c₁ * (v₁ : K)) + ((12 : K) * c₁) + s) ≠ 0 := by
    have hev := hs_all sP1 (by simp)
    convert hev using 1; simp only [sP1, polyOfList, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_zero]; ring
  have hs_nz3 : (((15 : K) * c₁ * s * (v₁ : K)) - ((6 : K) * c₁ * s * (v₂ : K)) + ((9 : K) * c₁ * s) - ((9 : K) * c₁ * (v₁ : K)) + ((9 : K) * c₁ * (v₂ : K)) + (s * s) + ((18 : K) * s)) ≠ 0 := by
    have hev := hs_all sP2 (by simp)
    convert hev using 1; simp only [sP2, polyOfList, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_zero]; ring
  have hs_nz4 : (((2 : K) * s) + (3 : K)) ≠ 0 := by
    have hev := hs_all sP3 (by simp)
    convert hev using 1; simp only [sP3, polyOfList, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_zero]; ring
  have hs_nz5 : (((4 : K) * c₁ * (v₁ : K)) + ((4 : K) * c₁) - ((3 : K) * s)) ≠ 0 := by
    have hev := hs_all sP4 (by simp)
    convert hev using 1; simp only [sP4, polyOfList, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_zero]; ring
  have hs_nz6 : (((4 : K) * c₁ * (v₁ : K)) + ((4 : K) * c₁) - s) ≠ 0 := by
    have hev := hs_all sP5 (by simp)
    convert hev using 1; simp only [sP5, polyOfList, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_zero]; ring
  have hs_nz7 : ((c₁ * s * (v₁ : K)) - ((2 : K) * c₁ * s * (v₂ : K)) - (c₁ * s) - ((3 : K) * c₁ * (v₁ : K)) + ((3 : K) * c₁ * (v₂ : K)) + ((6 : K) * s)) ≠ 0 := by
    have hev := hs_all sP6 (by simp)
    convert hev using 1; simp only [sP6, polyOfList, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_zero]; ring
  have hs_nz8 : (s - (3 : K)) ≠ 0 := by
    have hev := hs_all sP7 (by simp)
    convert hev using 1; simp only [sP7, polyOfList, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_zero]; ring
  have hs_nz9 : ((s * (v₁ : K)) - ((2 : K) * s * (v₂ : K)) - s - ((3 : K) * (v₁ : K)) + ((3 : K) * (v₂ : K))) ≠ 0 := by
    have hev := hs_all sP8 (by simp)
    convert hev using 1; simp only [sP8, polyOfList, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_zero]; ring
  have hcM0 := c1b_D1_Bp_M0_cond v₁ v₂ v₃ hc1 hc2 hs hv2 hv3 hneq hv_nz1 hs_nz1 hs_nz2 hs_nz3 hs_nz4 hs_nz5 hs_nz6 hs_nz7 hs_nz8 hs_nz9
  have hM0 := mkB1CurveBlockD_xtK hF₀ hF₁ hF₂ hF₃ 4 (by b1_om) (-v₂) (-v₁ - 1) 1 (by b1_om) 0 1
    (C_k := (((1 : K)) / (c₂))) (A_k := (1 : K)) (div_ne_zero ((by norm_num : (1 : K) ≠ 0)) (hc2)) (by norm_num : (1 : K) ≠ 0) (.XE (.TE 0)) (.XE (.TL)) hcM0.1 hcM0.2.1
    (v₁ - v₂) 0 _ _ (by b1_om) (by b1_om) hcM0.2.2.1 hcM0.2.2.2
  have hcM1 := c1b_D1_Bp_M1_cond v₁ v₂ v₃ hc1 hc2 hs hv2 hv3 hneq hv_nz1 hs_nz1 hs_nz2 hs_nz3 hs_nz4 hs_nz5 hs_nz6 hs_nz7 hs_nz8 hs_nz9
  have hM1 := mkB1CurveBlockD_xtK hF₀ hF₁ hF₂ hF₃ 4 (by b1_om) (-v₂) (-v₁ - 1) 1 (by b1_om) 0 1
    (C_k := (((2 : K)) / (c₂))) (A_k := (1 : K)) (div_ne_zero ((by norm_num : (2 : K) ≠ 0)) (hc2)) (by norm_num : (1 : K) ≠ 0) (.XE (.TE 0)) (.XE (.TL)) hcM1.1 hcM1.2.1
    (v₁ - v₂) 0 _ _ (by b1_om) (by b1_om) hcM1.2.2.1 hcM1.2.2.2
  have hcM2 := c1b_D1_Bp_M2_cond v₁ v₂ v₃ hc1 hc2 hs hv2 hv3 hneq hv_nz1 hs_nz1 hs_nz2 hs_nz3 hs_nz4 hs_nz5 hs_nz6 hs_nz7 hs_nz8 hs_nz9
  have hM2 := mkB1CurveBlockD_xtK hF₀ hF₁ hF₂ hF₃ 4 (by b1_om) (-v₂) (-v₁ - 1) 1 (by b1_om) 0 1
    (C_k := (((1 : K)) / (c₂))) (A_k := s) (div_ne_zero ((by norm_num : (1 : K) ≠ 0)) (hc2)) hs (.XE (.TE 0)) (.XE (.TL)) hcM2.1 hcM2.2.1
    (v₁ - v₂) 0 _ _ (by b1_om) (by b1_om) hcM2.2.2.1 hcM2.2.2.2
  have hcM3 := c1b_D1_Bp_M3_cond v₁ v₂ v₃ hc1 hc2 hs hv2 hv3 hneq hv_nz1 hs_nz1 hs_nz2 hs_nz3 hs_nz4 hs_nz5 hs_nz6 hs_nz7 hs_nz8 hs_nz9
  have hM3 := mkB1CurveBlockD_xtK hF₀ hF₁ hF₂ hF₃ 4 (by b1_om) (-v₂) (-v₁ - 1) 1 (by b1_om) 0 1
    (C_k := (((3 : K)) / (c₂))) (A_k := (1 : K)) (div_ne_zero ((by norm_num : (3 : K) ≠ 0)) (hc2)) (by norm_num : (1 : K) ≠ 0) (.XE (.TE 0)) (.XE (.TL)) hcM3.1 hcM3.2.1
    (v₁ - v₂) 0 _ _ (by b1_om) (by b1_om) hcM3.2.2.1 hcM3.2.2.2
  have hcM4 := c1b_D1_Bp_M4_cond v₁ v₂ v₃ hc1 hc2 hs hv2 hv3 hneq hv_nz1 hs_nz1 hs_nz2 hs_nz3 hs_nz4 hs_nz5 hs_nz6 hs_nz7 hs_nz8 hs_nz9
  have hM4 := mkB1CurveBlockD_xtK hF₀ hF₁ hF₂ hF₃ 4 (by b1_om) (-v₂) (-v₁ - 1) 1 (by b1_om) 0 1
    (C_k := (((1 : K)) / (c₂))) (A_k := (3 : K)) (div_ne_zero ((by norm_num : (1 : K) ≠ 0)) (hc2)) (by norm_num : (3 : K) ≠ 0) (.XE (.TE 0)) (.XE (.TL)) hcM4.1 hcM4.2.1
    (v₁ - v₂) 0 _ _ (by b1_om) (by b1_om) hcM4.2.2.1 hcM4.2.2.2
  have hcM5 := c1b_D1_Bp_M5_cond v₁ v₂ v₃ hc1 hc2 hs hv2 hv3 hneq hv_nz1 hs_nz1 hs_nz2 hs_nz3 hs_nz4 hs_nz5 hs_nz6 hs_nz7 hs_nz8 hs_nz9
  have hM5 := mkB1CurveBlockD_xtK hF₀ hF₁ hF₂ hF₃ 4 (by b1_om) (-v₂) (-v₁ - 1) 1 (by b1_om) 0 1
    (C_k := (((2 : K)) / (c₂))) (A_k := (3 : K)) (div_ne_zero ((by norm_num : (2 : K) ≠ 0)) (hc2)) (by norm_num : (3 : K) ≠ 0) (.XE (.TE 0)) (.XE (.TL)) hcM5.1 hcM5.2.1
    (v₁ - v₂) 0 _ _ (by b1_om) (by b1_om) hcM5.2.2.1 hcM5.2.2.2
  have hL0 := b1_step_ord_xt_staged hF₀ hF₁ hF₂ hF₃ hM0.2.2 hM1.2.2 hM2.2.2 _ _ _ _ _ (c1b_D1_Bp_L0_cond v₁ v₂ v₃ hc1 hc2 hs hv2 hv3 hneq hv_nz1 hs_nz1 hs_nz2 hs_nz3 hs_nz4 hs_nz5 hs_nz6 hs_nz7 hs_nz8 hs_nz9)
  have hL1 := b1_step_ord_xt_staged hF₀ hF₁ hF₂ hF₃ hL0.2.1 hM3.2.2 hM4.2.2 _ _ _ _ _ (c1b_D1_Bp_L1_cond v₁ v₂ v₃ hc1 hc2 hs hv2 hv3 hneq hv_nz1 hs_nz1 hs_nz2 hs_nz3 hs_nz4 hs_nz5 hs_nz6 hs_nz7 hs_nz8 hs_nz9)
  have hL2 := b1_step_ord_xt_staged hF₀ hF₁ hF₂ hF₃ hL0.2.2.1 hL1.2.2.1 hM5.2.2 _ _ _ _ _ (c1b_D1_Bp_L2_cond v₁ v₂ v₃ hc1 hc2 hs hv2 hv3 hneq hv_nz1 hs_nz1 hs_nz2 hs_nz3 hs_nz4 hs_nz5 hs_nz6 hs_nz7 hs_nz8 hs_nz9)
  have hL3 := b1_step_ord_xt_staged hF₀ hF₁ hF₂ hF₃ hL0.2.2.2 hL1.2.2.2 hL2.2.2.2 _ _ _ _ _ (c1b_D1_Bp_L3_cond v₁ v₂ v₃ hc1 hc2 hs hv2 hv3 hneq hv_nz1 hs_nz1 hs_nz2 hs_nz3 hs_nz4 hs_nz5 hs_nz6 hs_nz7 hs_nz8 hs_nz9)
  have hR0 := b1_step_ord_xt_staged hF₀ hF₁ hF₂ hF₃ hM2.2.2 hM4.2.2 hM5.2.2 _ _ _ _ _ (c1b_D1_Bp_R0_cond v₁ v₂ v₃ hc1 hc2 hs hv2 hv3 hneq hv_nz1 hs_nz1 hs_nz2 hs_nz3 hs_nz4 hs_nz5 hs_nz6 hs_nz7 hs_nz8 hs_nz9)
  have hR1 := b1_step_ord_xt_staged hF₀ hF₁ hF₂ hF₃ hM1.2.2 hM3.2.2 hR0.2.2.2 _ _ _ _ _ (c1b_D1_Bp_R1_cond v₁ v₂ v₃ hc1 hc2 hs hv2 hv3 hneq hv_nz1 hs_nz1 hs_nz2 hs_nz3 hs_nz4 hs_nz5 hs_nz6 hs_nz7 hs_nz8 hs_nz9)
  have hR2 := b1_step_ord_xt_staged hF₀ hF₁ hF₂ hF₃ hM0.2.2 hR1.2.2.1 hR0.2.2.1 _ _ _ _ _ (c1b_D1_Bp_R2_cond v₁ v₂ v₃ hc1 hc2 hs hv2 hv3 hneq hv_nz1 hs_nz1 hs_nz2 hs_nz3 hs_nz4 hs_nz5 hs_nz6 hs_nz7 hs_nz8 hs_nz9)
  have hR3 := b1_step_ord_xt_staged hF₀ hF₁ hF₂ hF₃ hR2.2.1 hR1.2.1 hR0.2.1 _ _ _ _ _ (c1b_D1_Bp_R3_cond v₁ v₂ v₃ hc1 hc2 hs hv2 hv3 hneq hv_nz1 hs_nz1 hs_nz2 hs_nz3 hs_nz4 hs_nz5 hs_nz6 hs_nz7 hs_nz8 hs_nz9)
  refine finish_xt_chamber ⟨hM0.1, hM0.2.1⟩ ⟨hM1.1, hM1.2.1⟩ ⟨hM2.1, hM2.2.1⟩
    ⟨hM3.1, hM3.2.1⟩ ⟨hM4.1, hM4.2.1⟩ ⟨hM5.1, hM5.2.1⟩
    hL0.1 hL1.1 hL2.1 hL3.1 hR0.1 hR1.1 hR2.1 hR3.1 1 1 0 ?_
  simp only [leftPath, rightPath, step₁₂₃, step₁₂₄, step₁₃₄, step₂₃₄, onTriple, readTriple,
    Function.update_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Fin.isValue, Fin.reduceEq, ↓reduceIte]
  exact pgl2_of_ord_neK hL2.2.1 hR3.2.2.1 1 0 (by dsimp; omega)

end IntegrableSystems.Simplex.ThreeFold.ClassB1GenD1a1
