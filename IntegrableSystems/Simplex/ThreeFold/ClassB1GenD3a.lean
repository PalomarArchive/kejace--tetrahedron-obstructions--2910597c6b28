module

public import IntegrableSystems.Simplex.ThreeFold.ClassB1Staged

@[expose] public section

namespace IntegrableSystems.Simplex.ThreeFold.ClassB1GenD3a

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
private theorem c1b_Bp_lt1_M0_cond {K : Type u} [Field K] [CharZero K]
    (v₁ v₂ v₃ : ℤ) {c₁ c₂ s : K}
    (hc1 : c₁ ≠ 0) (hc2 : c₂ ≠ 0) (hs : s ≠ 0)
    (hv2 : 0 ≤ v₂)
    (hd : v₁ + 2 ≤ v₃)
    (hcmp : v₃ - v₁ < v₂ + 2)
    (hneq : v₁ ≠ v₂)
    (hd1 : v₁ ≠ -1)
    (hd2 : v₃ ≠ 0)
    (hv_nz1 : ((v₁ : K) + (1 : K)) ≠ 0)
    (hv_nz2 : ((v₁ : K) - (v₂ : K)) ≠ 0)
    (hv_nz3 : (v₃ : K) ≠ 0)
    (hs_nz1 : (((6 : K) * s * (v₁ : K)) - ((12 : K) * s * (v₃ : K)) + ((6 : K) * s) - (v₃ : K)) ≠ 0)
    (hs_nz2 : (((9 : K) * s) - (2 : K)) ≠ 0)
    (hs_nz3 : (((9 : K) * s * (v₁ : K)) - (s * (v₂ : K)) + ((8 : K) * s) - ((2 : K) * (v₁ : K)) - (2 : K)) ≠ 0)
    (hs_nz4 : ((s * (v₁ : K)) - (s * (v₂ : K)) - ((2 : K) * (v₁ : K)) - (2 : K)) ≠ 0) :
    XTCondQ (.XE (.TE 0)) 0 ((v₂) * 1 + (-v₂)) ⟨4, 0, [1]⟩ ⟨4, 0, [c₂ * ((((1 : K)) / (c₂)))]⟩ ∧
    XTCondQ (.XL) (match (.XE (.TE 0) : XTMode) with | .XL => 0 | .XR => (v₂) * 1 + (-v₂) | .XE _ => 0) ((v₃) * 1 + (-v₁ - 1))
      (xtAddJ (.XE (.TE 0)) ⟨4, 0, [1]⟩ ⟨4, 0, [c₂ * ((((1 : K)) / (c₂)))]⟩) ⟨4, 1, [s]⟩ ∧
    JPDivOK ⟨4, 0, [-((c₁) * ((((1 : K)) / (c₂))))]⟩ (xtAddJ (.XL) (xtAddJ (.XE (.TE 0)) ⟨4, 0, [1]⟩ ⟨4, 0, [c₂ * ((((1 : K)) / (c₂)))]⟩) ⟨4, 1, [s]⟩) ⟨4, 0, [(((-c₁)) / ((2 : K) * c₂))]⟩ ∧
    JPDivOK (jpMul ⟨4, 1, [s]⟩ ⟨4, 0, [(((-c₁)) / ((2 : K) * c₂))]⟩) ⟨4, 0, [(((1 : K)) / (c₂))]⟩ ⟨3, 1, [(((-c₁ * s)) / ((2 : K)))]⟩ := by
  try generalize h__d6 : (((9 : K) * s * (v₁ : K)) - (s * (v₂ : K)) + ((8 : K) * s) - ((2 : K) * (v₁ : K)) - (2 : K)) = d__6 at *
  try generalize h__d4 : (((6 : K) * s * (v₁ : K)) - ((12 : K) * s * (v₃ : K)) + ((6 : K) * s) - (v₃ : K)) = d__4 at *
  try generalize h__d7 : ((s * (v₁ : K)) - (s * (v₂ : K)) - ((2 : K) * (v₁ : K)) - (2 : K)) = d__7 at *
  try generalize h__d5 : (((9 : K) * s) - (2 : K)) = d__5 at *
  try generalize h__d2 : ((v₁ : K) - (v₂ : K)) = d__2 at *
  try generalize h__d1 : ((v₁ : K) + (1 : K)) = d__1 at *
  refine ⟨⟨by b1_om, by b1_om, by b1_om, by b1_zto, by b1_nz_goal (by norm_num : (2 : K) ≠ 0)⟩, (by b1_om),
    ⟨by b1_om, by b1_nz_goal (by norm_num : (2 : K) ≠ 0), by b1_om, by b1_om, by b1_eq⟩,
    ⟨by b1_om, by b1_nz_goal (div_ne_zero ((by norm_num : (1 : K) ≠ 0)) (hc2)), by b1_om, by b1_om, by b1_eq⟩⟩

set_option linter.unusedVariables false in
private theorem c1b_Bp_lt1_M1_cond {K : Type u} [Field K] [CharZero K]
    (v₁ v₂ v₃ : ℤ) {c₁ c₂ s : K}
    (hc1 : c₁ ≠ 0) (hc2 : c₂ ≠ 0) (hs : s ≠ 0)
    (hv2 : 0 ≤ v₂)
    (hd : v₁ + 2 ≤ v₃)
    (hcmp : v₃ - v₁ < v₂ + 2)
    (hneq : v₁ ≠ v₂)
    (hd1 : v₁ ≠ -1)
    (hd2 : v₃ ≠ 0)
    (hv_nz1 : ((v₁ : K) + (1 : K)) ≠ 0)
    (hv_nz2 : ((v₁ : K) - (v₂ : K)) ≠ 0)
    (hv_nz3 : (v₃ : K) ≠ 0)
    (hs_nz1 : (((6 : K) * s * (v₁ : K)) - ((12 : K) * s * (v₃ : K)) + ((6 : K) * s) - (v₃ : K)) ≠ 0)
    (hs_nz2 : (((9 : K) * s) - (2 : K)) ≠ 0)
    (hs_nz3 : (((9 : K) * s * (v₁ : K)) - (s * (v₂ : K)) + ((8 : K) * s) - ((2 : K) * (v₁ : K)) - (2 : K)) ≠ 0)
    (hs_nz4 : ((s * (v₁ : K)) - (s * (v₂ : K)) - ((2 : K) * (v₁ : K)) - (2 : K)) ≠ 0) :
    XTCondQ (.XE (.TE 0)) 0 ((v₂) * 1 + (-v₂)) ⟨4, 0, [1]⟩ ⟨4, 0, [c₂ * ((((2 : K)) / (c₂)))]⟩ ∧
    XTCondQ (.XL) (match (.XE (.TE 0) : XTMode) with | .XL => 0 | .XR => (v₂) * 1 + (-v₂) | .XE _ => 0) ((v₃) * 1 + (-v₁ - 1))
      (xtAddJ (.XE (.TE 0)) ⟨4, 0, [1]⟩ ⟨4, 0, [c₂ * ((((2 : K)) / (c₂)))]⟩) ⟨4, 1, [(1 : K)]⟩ ∧
    JPDivOK ⟨4, 0, [-((c₁) * ((((2 : K)) / (c₂))))]⟩ (xtAddJ (.XL) (xtAddJ (.XE (.TE 0)) ⟨4, 0, [1]⟩ ⟨4, 0, [c₂ * ((((2 : K)) / (c₂)))]⟩) ⟨4, 1, [(1 : K)]⟩) ⟨4, 0, [(((-(2 : K) * c₁)) / ((3 : K) * c₂))]⟩ ∧
    JPDivOK (jpMul ⟨4, 1, [(1 : K)]⟩ ⟨4, 0, [(((-(2 : K) * c₁)) / ((3 : K) * c₂))]⟩) ⟨4, 0, [(((2 : K)) / (c₂))]⟩ ⟨4, 1, [(((-c₁)) / ((3 : K)))]⟩ := by
  try generalize h__d6 : (((9 : K) * s * (v₁ : K)) - (s * (v₂ : K)) + ((8 : K) * s) - ((2 : K) * (v₁ : K)) - (2 : K)) = d__6 at *
  try generalize h__d4 : (((6 : K) * s * (v₁ : K)) - ((12 : K) * s * (v₃ : K)) + ((6 : K) * s) - (v₃ : K)) = d__4 at *
  try generalize h__d7 : ((s * (v₁ : K)) - (s * (v₂ : K)) - ((2 : K) * (v₁ : K)) - (2 : K)) = d__7 at *
  try generalize h__d5 : (((9 : K) * s) - (2 : K)) = d__5 at *
  try generalize h__d2 : ((v₁ : K) - (v₂ : K)) = d__2 at *
  try generalize h__d1 : ((v₁ : K) + (1 : K)) = d__1 at *
  refine ⟨⟨by b1_om, by b1_om, by b1_om, by b1_zto, by b1_nz_goal (by norm_num : (3 : K) ≠ 0)⟩, (by b1_om),
    ⟨by b1_om, by b1_nz_goal (by norm_num : (3 : K) ≠ 0), by b1_om, by b1_om, by b1_eq⟩,
    ⟨by b1_om, by b1_nz_goal (div_ne_zero ((by norm_num : (2 : K) ≠ 0)) (hc2)), by b1_om, by b1_om, by b1_eq⟩⟩

set_option linter.unusedVariables false in
private theorem c1b_Bp_lt1_M2_cond {K : Type u} [Field K] [CharZero K]
    (v₁ v₂ v₃ : ℤ) {c₁ c₂ s : K}
    (hc1 : c₁ ≠ 0) (hc2 : c₂ ≠ 0) (hs : s ≠ 0)
    (hv2 : 0 ≤ v₂)
    (hd : v₁ + 2 ≤ v₃)
    (hcmp : v₃ - v₁ < v₂ + 2)
    (hneq : v₁ ≠ v₂)
    (hd1 : v₁ ≠ -1)
    (hd2 : v₃ ≠ 0)
    (hv_nz1 : ((v₁ : K) + (1 : K)) ≠ 0)
    (hv_nz2 : ((v₁ : K) - (v₂ : K)) ≠ 0)
    (hv_nz3 : (v₃ : K) ≠ 0)
    (hs_nz1 : (((6 : K) * s * (v₁ : K)) - ((12 : K) * s * (v₃ : K)) + ((6 : K) * s) - (v₃ : K)) ≠ 0)
    (hs_nz2 : (((9 : K) * s) - (2 : K)) ≠ 0)
    (hs_nz3 : (((9 : K) * s * (v₁ : K)) - (s * (v₂ : K)) + ((8 : K) * s) - ((2 : K) * (v₁ : K)) - (2 : K)) ≠ 0)
    (hs_nz4 : ((s * (v₁ : K)) - (s * (v₂ : K)) - ((2 : K) * (v₁ : K)) - (2 : K)) ≠ 0) :
    XTCondQ (.XE (.TE 0)) 0 ((v₂) * 1 + (-v₂)) ⟨4, 0, [1]⟩ ⟨4, 0, [c₂ * ((((1 : K)) / (c₂)))]⟩ ∧
    XTCondQ (.XL) (match (.XE (.TE 0) : XTMode) with | .XL => 0 | .XR => (v₂) * 1 + (-v₂) | .XE _ => 0) ((v₃) * 1 + (-v₁ - 1))
      (xtAddJ (.XE (.TE 0)) ⟨4, 0, [1]⟩ ⟨4, 0, [c₂ * ((((1 : K)) / (c₂)))]⟩) ⟨4, 1, [(2 : K)]⟩ ∧
    JPDivOK ⟨4, 0, [-((c₁) * ((((1 : K)) / (c₂))))]⟩ (xtAddJ (.XL) (xtAddJ (.XE (.TE 0)) ⟨4, 0, [1]⟩ ⟨4, 0, [c₂ * ((((1 : K)) / (c₂)))]⟩) ⟨4, 1, [(2 : K)]⟩) ⟨4, 0, [(((-c₁)) / ((2 : K) * c₂))]⟩ ∧
    JPDivOK (jpMul ⟨4, 1, [(2 : K)]⟩ ⟨4, 0, [(((-c₁)) / ((2 : K) * c₂))]⟩) ⟨4, 0, [(((1 : K)) / (c₂))]⟩ ⟨4, 1, [(-c₁)]⟩ := by
  try generalize h__d6 : (((9 : K) * s * (v₁ : K)) - (s * (v₂ : K)) + ((8 : K) * s) - ((2 : K) * (v₁ : K)) - (2 : K)) = d__6 at *
  try generalize h__d4 : (((6 : K) * s * (v₁ : K)) - ((12 : K) * s * (v₃ : K)) + ((6 : K) * s) - (v₃ : K)) = d__4 at *
  try generalize h__d7 : ((s * (v₁ : K)) - (s * (v₂ : K)) - ((2 : K) * (v₁ : K)) - (2 : K)) = d__7 at *
  try generalize h__d5 : (((9 : K) * s) - (2 : K)) = d__5 at *
  try generalize h__d2 : ((v₁ : K) - (v₂ : K)) = d__2 at *
  try generalize h__d1 : ((v₁ : K) + (1 : K)) = d__1 at *
  refine ⟨⟨by b1_om, by b1_om, by b1_om, by b1_zto, by b1_nz_goal (by norm_num : (2 : K) ≠ 0)⟩, (by b1_om),
    ⟨by b1_om, by b1_nz_goal (by norm_num : (2 : K) ≠ 0), by b1_om, by b1_om, by b1_eq⟩,
    ⟨by b1_om, by b1_nz_goal (div_ne_zero ((by norm_num : (1 : K) ≠ 0)) (hc2)), by b1_om, by b1_om, by b1_eq⟩⟩

set_option linter.unusedVariables false in
private theorem c1b_Bp_lt1_M3_cond {K : Type u} [Field K] [CharZero K]
    (v₁ v₂ v₃ : ℤ) {c₁ c₂ s : K}
    (hc1 : c₁ ≠ 0) (hc2 : c₂ ≠ 0) (hs : s ≠ 0)
    (hv2 : 0 ≤ v₂)
    (hd : v₁ + 2 ≤ v₃)
    (hcmp : v₃ - v₁ < v₂ + 2)
    (hneq : v₁ ≠ v₂)
    (hd1 : v₁ ≠ -1)
    (hd2 : v₃ ≠ 0)
    (hv_nz1 : ((v₁ : K) + (1 : K)) ≠ 0)
    (hv_nz2 : ((v₁ : K) - (v₂ : K)) ≠ 0)
    (hv_nz3 : (v₃ : K) ≠ 0)
    (hs_nz1 : (((6 : K) * s * (v₁ : K)) - ((12 : K) * s * (v₃ : K)) + ((6 : K) * s) - (v₃ : K)) ≠ 0)
    (hs_nz2 : (((9 : K) * s) - (2 : K)) ≠ 0)
    (hs_nz3 : (((9 : K) * s * (v₁ : K)) - (s * (v₂ : K)) + ((8 : K) * s) - ((2 : K) * (v₁ : K)) - (2 : K)) ≠ 0)
    (hs_nz4 : ((s * (v₁ : K)) - (s * (v₂ : K)) - ((2 : K) * (v₁ : K)) - (2 : K)) ≠ 0) :
    XTCondQ (.XE (.TE 0)) 0 ((v₂) * 1 + (-v₂)) ⟨4, 0, [1]⟩ ⟨4, 0, [c₂ * ((((3 : K)) / (c₂)))]⟩ ∧
    XTCondQ (.XL) (match (.XE (.TE 0) : XTMode) with | .XL => 0 | .XR => (v₂) * 1 + (-v₂) | .XE _ => 0) ((v₃) * 1 + (-v₁ - 1))
      (xtAddJ (.XE (.TE 0)) ⟨4, 0, [1]⟩ ⟨4, 0, [c₂ * ((((3 : K)) / (c₂)))]⟩) ⟨4, 1, [(1 : K)]⟩ ∧
    JPDivOK ⟨4, 0, [-((c₁) * ((((3 : K)) / (c₂))))]⟩ (xtAddJ (.XL) (xtAddJ (.XE (.TE 0)) ⟨4, 0, [1]⟩ ⟨4, 0, [c₂ * ((((3 : K)) / (c₂)))]⟩) ⟨4, 1, [(1 : K)]⟩) ⟨4, 0, [(((-(3 : K) * c₁)) / ((4 : K) * c₂))]⟩ ∧
    JPDivOK (jpMul ⟨4, 1, [(1 : K)]⟩ ⟨4, 0, [(((-(3 : K) * c₁)) / ((4 : K) * c₂))]⟩) ⟨4, 0, [(((3 : K)) / (c₂))]⟩ ⟨4, 1, [(((-c₁)) / ((4 : K)))]⟩ := by
  try generalize h__d6 : (((9 : K) * s * (v₁ : K)) - (s * (v₂ : K)) + ((8 : K) * s) - ((2 : K) * (v₁ : K)) - (2 : K)) = d__6 at *
  try generalize h__d4 : (((6 : K) * s * (v₁ : K)) - ((12 : K) * s * (v₃ : K)) + ((6 : K) * s) - (v₃ : K)) = d__4 at *
  try generalize h__d7 : ((s * (v₁ : K)) - (s * (v₂ : K)) - ((2 : K) * (v₁ : K)) - (2 : K)) = d__7 at *
  try generalize h__d5 : (((9 : K) * s) - (2 : K)) = d__5 at *
  try generalize h__d2 : ((v₁ : K) - (v₂ : K)) = d__2 at *
  try generalize h__d1 : ((v₁ : K) + (1 : K)) = d__1 at *
  refine ⟨⟨by b1_om, by b1_om, by b1_om, by b1_zto, by b1_nz_goal (by norm_num : (4 : K) ≠ 0)⟩, (by b1_om),
    ⟨by b1_om, by b1_nz_goal (by norm_num : (4 : K) ≠ 0), by b1_om, by b1_om, by b1_eq⟩,
    ⟨by b1_om, by b1_nz_goal (div_ne_zero ((by norm_num : (3 : K) ≠ 0)) (hc2)), by b1_om, by b1_om, by b1_eq⟩⟩

set_option linter.unusedVariables false in
private theorem c1b_Bp_lt1_M4_cond {K : Type u} [Field K] [CharZero K]
    (v₁ v₂ v₃ : ℤ) {c₁ c₂ s : K}
    (hc1 : c₁ ≠ 0) (hc2 : c₂ ≠ 0) (hs : s ≠ 0)
    (hv2 : 0 ≤ v₂)
    (hd : v₁ + 2 ≤ v₃)
    (hcmp : v₃ - v₁ < v₂ + 2)
    (hneq : v₁ ≠ v₂)
    (hd1 : v₁ ≠ -1)
    (hd2 : v₃ ≠ 0)
    (hv_nz1 : ((v₁ : K) + (1 : K)) ≠ 0)
    (hv_nz2 : ((v₁ : K) - (v₂ : K)) ≠ 0)
    (hv_nz3 : (v₃ : K) ≠ 0)
    (hs_nz1 : (((6 : K) * s * (v₁ : K)) - ((12 : K) * s * (v₃ : K)) + ((6 : K) * s) - (v₃ : K)) ≠ 0)
    (hs_nz2 : (((9 : K) * s) - (2 : K)) ≠ 0)
    (hs_nz3 : (((9 : K) * s * (v₁ : K)) - (s * (v₂ : K)) + ((8 : K) * s) - ((2 : K) * (v₁ : K)) - (2 : K)) ≠ 0)
    (hs_nz4 : ((s * (v₁ : K)) - (s * (v₂ : K)) - ((2 : K) * (v₁ : K)) - (2 : K)) ≠ 0) :
    XTCondQ (.XE (.TE 0)) 0 ((v₂) * 1 + (-v₂)) ⟨4, 0, [1]⟩ ⟨4, 0, [c₂ * ((((1 : K)) / (c₂)))]⟩ ∧
    XTCondQ (.XL) (match (.XE (.TE 0) : XTMode) with | .XL => 0 | .XR => (v₂) * 1 + (-v₂) | .XE _ => 0) ((v₃) * 1 + (-v₁ - 1))
      (xtAddJ (.XE (.TE 0)) ⟨4, 0, [1]⟩ ⟨4, 0, [c₂ * ((((1 : K)) / (c₂)))]⟩) ⟨4, 1, [(3 : K)]⟩ ∧
    JPDivOK ⟨4, 0, [-((c₁) * ((((1 : K)) / (c₂))))]⟩ (xtAddJ (.XL) (xtAddJ (.XE (.TE 0)) ⟨4, 0, [1]⟩ ⟨4, 0, [c₂ * ((((1 : K)) / (c₂)))]⟩) ⟨4, 1, [(3 : K)]⟩) ⟨4, 0, [(((-c₁)) / ((2 : K) * c₂))]⟩ ∧
    JPDivOK (jpMul ⟨4, 1, [(3 : K)]⟩ ⟨4, 0, [(((-c₁)) / ((2 : K) * c₂))]⟩) ⟨4, 0, [(((1 : K)) / (c₂))]⟩ ⟨4, 1, [(((-(3 : K) * c₁)) / ((2 : K)))]⟩ := by
  try generalize h__d6 : (((9 : K) * s * (v₁ : K)) - (s * (v₂ : K)) + ((8 : K) * s) - ((2 : K) * (v₁ : K)) - (2 : K)) = d__6 at *
  try generalize h__d4 : (((6 : K) * s * (v₁ : K)) - ((12 : K) * s * (v₃ : K)) + ((6 : K) * s) - (v₃ : K)) = d__4 at *
  try generalize h__d7 : ((s * (v₁ : K)) - (s * (v₂ : K)) - ((2 : K) * (v₁ : K)) - (2 : K)) = d__7 at *
  try generalize h__d5 : (((9 : K) * s) - (2 : K)) = d__5 at *
  try generalize h__d2 : ((v₁ : K) - (v₂ : K)) = d__2 at *
  try generalize h__d1 : ((v₁ : K) + (1 : K)) = d__1 at *
  refine ⟨⟨by b1_om, by b1_om, by b1_om, by b1_zto, by b1_nz_goal (by norm_num : (2 : K) ≠ 0)⟩, (by b1_om),
    ⟨by b1_om, by b1_nz_goal (by norm_num : (2 : K) ≠ 0), by b1_om, by b1_om, by b1_eq⟩,
    ⟨by b1_om, by b1_nz_goal (div_ne_zero ((by norm_num : (1 : K) ≠ 0)) (hc2)), by b1_om, by b1_om, by b1_eq⟩⟩

set_option linter.unusedVariables false in
private theorem c1b_Bp_lt1_M5_cond {K : Type u} [Field K] [CharZero K]
    (v₁ v₂ v₃ : ℤ) {c₁ c₂ s : K}
    (hc1 : c₁ ≠ 0) (hc2 : c₂ ≠ 0) (hs : s ≠ 0)
    (hv2 : 0 ≤ v₂)
    (hd : v₁ + 2 ≤ v₃)
    (hcmp : v₃ - v₁ < v₂ + 2)
    (hneq : v₁ ≠ v₂)
    (hd1 : v₁ ≠ -1)
    (hd2 : v₃ ≠ 0)
    (hv_nz1 : ((v₁ : K) + (1 : K)) ≠ 0)
    (hv_nz2 : ((v₁ : K) - (v₂ : K)) ≠ 0)
    (hv_nz3 : (v₃ : K) ≠ 0)
    (hs_nz1 : (((6 : K) * s * (v₁ : K)) - ((12 : K) * s * (v₃ : K)) + ((6 : K) * s) - (v₃ : K)) ≠ 0)
    (hs_nz2 : (((9 : K) * s) - (2 : K)) ≠ 0)
    (hs_nz3 : (((9 : K) * s * (v₁ : K)) - (s * (v₂ : K)) + ((8 : K) * s) - ((2 : K) * (v₁ : K)) - (2 : K)) ≠ 0)
    (hs_nz4 : ((s * (v₁ : K)) - (s * (v₂ : K)) - ((2 : K) * (v₁ : K)) - (2 : K)) ≠ 0) :
    XTCondQ (.XE (.TE 0)) 0 ((v₂) * 1 + (-v₂)) ⟨4, 0, [1]⟩ ⟨4, 0, [c₂ * ((((2 : K)) / (c₂)))]⟩ ∧
    XTCondQ (.XL) (match (.XE (.TE 0) : XTMode) with | .XL => 0 | .XR => (v₂) * 1 + (-v₂) | .XE _ => 0) ((v₃) * 1 + (-v₁ - 1))
      (xtAddJ (.XE (.TE 0)) ⟨4, 0, [1]⟩ ⟨4, 0, [c₂ * ((((2 : K)) / (c₂)))]⟩) ⟨4, 1, [(3 : K)]⟩ ∧
    JPDivOK ⟨4, 0, [-((c₁) * ((((2 : K)) / (c₂))))]⟩ (xtAddJ (.XL) (xtAddJ (.XE (.TE 0)) ⟨4, 0, [1]⟩ ⟨4, 0, [c₂ * ((((2 : K)) / (c₂)))]⟩) ⟨4, 1, [(3 : K)]⟩) ⟨4, 0, [(((-(2 : K) * c₁)) / ((3 : K) * c₂))]⟩ ∧
    JPDivOK (jpMul ⟨4, 1, [(3 : K)]⟩ ⟨4, 0, [(((-(2 : K) * c₁)) / ((3 : K) * c₂))]⟩) ⟨4, 0, [(((2 : K)) / (c₂))]⟩ ⟨4, 1, [(-c₁)]⟩ := by
  try generalize h__d6 : (((9 : K) * s * (v₁ : K)) - (s * (v₂ : K)) + ((8 : K) * s) - ((2 : K) * (v₁ : K)) - (2 : K)) = d__6 at *
  try generalize h__d4 : (((6 : K) * s * (v₁ : K)) - ((12 : K) * s * (v₃ : K)) + ((6 : K) * s) - (v₃ : K)) = d__4 at *
  try generalize h__d7 : ((s * (v₁ : K)) - (s * (v₂ : K)) - ((2 : K) * (v₁ : K)) - (2 : K)) = d__7 at *
  try generalize h__d5 : (((9 : K) * s) - (2 : K)) = d__5 at *
  try generalize h__d2 : ((v₁ : K) - (v₂ : K)) = d__2 at *
  try generalize h__d1 : ((v₁ : K) + (1 : K)) = d__1 at *
  refine ⟨⟨by b1_om, by b1_om, by b1_om, by b1_zto, by b1_nz_goal (by norm_num : (3 : K) ≠ 0)⟩, (by b1_om),
    ⟨by b1_om, by b1_nz_goal (by norm_num : (3 : K) ≠ 0), by b1_om, by b1_om, by b1_eq⟩,
    ⟨by b1_om, by b1_nz_goal (div_ne_zero ((by norm_num : (2 : K) ≠ 0)) (hc2)), by b1_om, by b1_om, by b1_eq⟩⟩

set_option linter.unusedVariables false in
set_option maxHeartbeats 2400000 in
private theorem c1b_Bp_lt1_L0_cond {K : Type u} [Field K] [CharZero K]
    (v₁ v₂ v₃ : ℤ) {c₁ c₂ s : K}
    (hc1 : c₁ ≠ 0) (hc2 : c₂ ≠ 0) (hs : s ≠ 0)
    (hv2 : 0 ≤ v₂)
    (hd : v₁ + 2 ≤ v₃)
    (hcmp : v₃ - v₁ < v₂ + 2)
    (hneq : v₁ ≠ v₂)
    (hd1 : v₁ ≠ -1)
    (hd2 : v₃ ≠ 0)
    (hv_nz1 : ((v₁ : K) + (1 : K)) ≠ 0)
    (hv_nz2 : ((v₁ : K) - (v₂ : K)) ≠ 0)
    (hv_nz3 : (v₃ : K) ≠ 0)
    (hs_nz1 : (((6 : K) * s * (v₁ : K)) - ((12 : K) * s * (v₃ : K)) + ((6 : K) * s) - (v₃ : K)) ≠ 0)
    (hs_nz2 : (((9 : K) * s) - (2 : K)) ≠ 0)
    (hs_nz3 : (((9 : K) * s * (v₁ : K)) - (s * (v₂ : K)) + ((8 : K) * s) - ((2 : K) * (v₁ : K)) - (2 : K)) ≠ 0)
    (hs_nz4 : ((s * (v₁ : K)) - (s * (v₂ : K)) - ((2 : K) * (v₁ : K)) - (2 : K)) ≠ 0) :
    B1StepStgCond ⟨.XE (.TL), .XR, .XE (.TL), .XL, .XL, .XE (.TR), .XL, .XL, .XR, .XE (.TE 0), .XE (.TE 1), .XL, .XR, .XL, .XL, .XL⟩ (v₁) (v₂) (v₃) (c₁) c₂
      ⟨(-v₁ - 1), 0, (-v₂), (v₁ - v₂)⟩ ⟨(-v₁ - 1), 0, (-v₂), (v₁ - v₂)⟩ ⟨(-v₁ - 1), 0, (-v₂), (v₁ - v₂)⟩
      ⟨⟨4, 1, [s]⟩, ⟨3, 1, [(((-c₁ * s)) / ((2 : K)))]⟩, ⟨4, 0, [(((1 : K)) / (c₂))]⟩, ⟨4, 0, [(((-c₁)) / ((2 : K) * c₂))]⟩⟩
      ⟨⟨4, 1, [(1 : K)]⟩, ⟨4, 1, [(((-c₁)) / ((3 : K)))]⟩, ⟨4, 0, [(((2 : K)) / (c₂))]⟩, ⟨4, 0, [(((-(2 : K) * c₁)) / ((3 : K) * c₂))]⟩⟩
      ⟨⟨4, 1, [(2 : K)]⟩, ⟨4, 1, [(-c₁)]⟩, ⟨4, 0, [(((1 : K)) / (c₂))]⟩, ⟨4, 0, [(((-c₁)) / ((2 : K) * c₂))]⟩⟩
      ⟨(-2 * v₁ + v₃ - 2), (-v₁ + v₃ - 1), (-v₁ - v₂ + v₃ - 1), (-v₂ + v₃ - 1)⟩ ⟨(-v₃), (v₁ + v₂ - v₃ + 2), (-2 * v₂ - 1), (v₁ - v₂)⟩ ⟨(-v₃), (v₁ - v₃ + 1), (-v₂), (v₁ - v₂)⟩
      ⟨⟨3, 1, [(((-c₁ * s)) / ((2 : K) * c₂))]⟩,
       ⟨3, 1, [(((-(2 : K) * c₁)) / ((3 : K) * c₂))]⟩,
       ⟨3, 1, [(((-c₁)) / (c₂))]⟩,
       ⟨2, 2, [s]⟩,
       ⟨2, 1, [(((2 : K)) / (c₂)), (((-(2 : K) * c₁ * s)) / (c₂))]⟩,
       ⟨3, 1, [(((-c₁ * s)) / (c₂ * c₂))]⟩,
       ⟨3, 0, [(((-c₁)) / ((2 : K) * c₂ * c₂)), (((c₁ * c₁ * s)) / ((2 : K) * c₂ * c₂))]⟩,
       ⟨3, 0, [(((c₁ * c₁)) / ((3 : K) * c₂ * c₂))]⟩,
       ⟨3, 3, [(((-c₁ * s)) / (c₂))]⟩,
       ⟨2, 1, [(((-c₁ * c₁ * c₁)) / ((3 : K) * c₂ * c₂ * c₂))]⟩,
       ⟨2, 2, [(((-c₁ * c₁ * c₁ * s)) / ((6 : K) * c₂ * c₂))]⟩,
       ⟨3, 3, [((((2 : K) * c₁ * c₁ * s)) / ((3 : K) * c₂))]⟩,
       ⟨3, 2, [(((-c₁ * c₁)) / ((3 : K) * c₂)), (((-c₁ * c₁ * c₁ * s)) / ((3 : K) * c₂))]⟩,
       ⟨3, 3, [(((-c₁ * c₁ * c₁ * s)) / ((3 : K) * c₂ * c₂ * c₂))]⟩,
       ⟨2, 2, [(((-c₁ * s)) / ((2 : K)))]⟩,
       ⟨2, 1, [(((-c₁)) / (c₂))]⟩,
       ⟨3, -1, [(((-c₂ * c₂)) / (c₁ * s)), (-c₂ * c₂)]⟩,
       ⟨3, 0, [(((-(2 : K) * c₁)) / ((3 : K)))]⟩,
       ⟨2, 0, [(1 : K), (-c₁ * s)]⟩,
       ⟨3, 0, [(1 : K), (c₁ * s)]⟩,
       ⟨3, 0, [(1 : K), (-c₁ * s)]⟩,
       ⟨2, 0, [c₁, (-(v₁ : K) * c₁ * c₁ * s)]⟩,
       ⟨1, 0, [c₂]⟩,
       ⟨1, 0, [(1 : K)]⟩,
       ⟨3, 0, [c₁, ((v₁ : K) * c₁ * c₁ * s), ((((v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * s * s - (v₁ : K) * c₁ * c₁ * c₁ * s * s)) / ((2 : K)))]⟩,
       ⟨3, 0, [c₂, ((v₂ : K) * c₁ * c₂ * s), ((((v₂ : K) * (v₂ : K) * c₁ * c₁ * c₂ * s * s - (v₂ : K) * c₁ * c₁ * c₂ * s * s)) / ((2 : K)))]⟩,
       ⟨1, 0, [(1 : K)]⟩,
       ⟨3, 0, [c₁, (-(v₁ : K) * c₁ * c₁ * s), ((((v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * s * s - (v₁ : K) * c₁ * c₁ * c₁ * s * s)) / ((2 : K)))]⟩,
       ⟨3, 0, [c₂, (-(v₂ : K) * c₁ * c₂ * s), ((((v₂ : K) * (v₂ : K) * c₁ * c₁ * c₂ * s * s - (v₂ : K) * c₁ * c₁ * c₂ * s * s)) / ((2 : K)))]⟩,
       ⟨2, 0, [(1 : K), (-(v₃ : K) * c₁ * s)]⟩,
       ⟨2, 1, [((((2 : K) * c₁)) / (c₂)), (((-(2 : K) * (v₁ : K) * c₁ * c₁ * s - (2 : K) * c₁ * c₁ * s)) / (c₂))]⟩,
       ⟨1, 1, [(2 : K)]⟩,
       ⟨1, 2, [((((2 : K) * c₁)) / (c₂))]⟩,
       ⟨3, 1, [(((-c₁ * c₁ * s)) / (c₂ * c₂)), (((-(v₁ : K) * c₁ * c₁ * c₁ * s * s)) / (c₂ * c₂)), (((-(v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * s * s * s + (v₁ : K) * c₁ * c₁ * c₁ * c₁ * s * s * s)) / ((2 : K) * c₂ * c₂))]⟩,
       ⟨3, 1, [(((-c₁ * s)) / (c₂)), (((-(v₂ : K) * c₁ * c₁ * s * s)) / (c₂)), (((-(v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * s * s * s + (v₂ : K) * c₁ * c₁ * c₁ * s * s * s)) / ((2 : K) * c₂))]⟩,
       ⟨2, 0, [(((c₁ * c₁)) / ((3 : K) * c₂ * c₂)), (((-(v₃ : K) * c₁ * c₁ * c₁ * s)) / ((3 : K) * c₂ * c₂))]⟩,
       ⟨3, 0, [(((-c₁ * c₁ * c₁)) / ((6 : K) * c₂ * c₂ * c₂)), ((((v₂ : K) * c₁ * c₁ * c₁ * c₁ * s + c₁ * c₁ * c₁ * c₁ * s)) / ((6 : K) * c₂ * c₂ * c₂)), (((-(v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s)) / ((12 : K) * c₂ * c₂ * c₂))]⟩,
       ⟨3, 0, [(((-c₁ * c₁)) / ((6 : K) * c₂ * c₂)), ((((v₁ : K) * c₁ * c₁ * c₁ * s + c₁ * c₁ * c₁ * s)) / ((2 : K) * c₂ * c₂)), (((-(v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * s * s - (v₁ : K) * c₁ * c₁ * c₁ * c₁ * s * s)) / ((4 : K) * c₂ * c₂))]⟩,
       ⟨2, 2, [(((-(v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - c₁ * c₁ * c₁ * c₁ * c₁ * s * s)) / ((3 : K) * c₂ * c₂ * c₂ * c₂)), (((-(v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s - (2 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s + (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s)) / ((6 : K) * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨2, 2, [(((c₁ * c₁ * c₁ * c₁ * c₁ * s)) / ((3 : K) * c₂ * c₂ * c₂ * c₂ * c₂)), ((((v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s)) / ((3 : K) * c₂ * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨2, 3, [((((2 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s + (2 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s)) / ((3 : K) * c₂ * c₂ * c₂ * c₂ * c₂)), (((-(v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s - (2 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s - (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s - (2 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s)) / ((3 : K) * c₂ * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨2, 3, [((((v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s + c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s)) / ((3 : K) * c₂ * c₂ * c₂ * c₂ * c₂)), ((((v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s + (2 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s - (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s)) / ((6 : K) * c₂ * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨2, 2, [(((c₁ * c₁ * c₁ * c₁ * s)) / ((3 : K) * c₂ * c₂ * c₂ * c₂)), ((((v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s)) / ((3 : K) * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨2, 2, [(((c₁ * c₁ * c₁ * c₁ * s)) / ((3 : K) * c₂ * c₂ * c₂ * c₂)), ((((v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s)) / ((3 : K) * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨2, 1, [(-(2 : K) * (v₁ : K) * c₁ * s - (2 : K) * c₁ * s), ((3 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * s * s - (2 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * s * s + (4 : K) * (v₁ : K) * c₁ * c₁ * s * s + (v₂ : K) * c₁ * c₁ * s * s - (2 : K) * (v₃ : K) * c₁ * c₁ * s * s + (2 : K) * c₁ * c₁ * s * s)]⟩,
       ⟨2, 1, [(-(v₁ : K) * c₁ * s - c₁ * s), ((((v₁ : K) * (v₁ : K) * c₁ * c₁ * s * s - (2 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * s * s + (v₂ : K) * c₁ * c₁ * s * s - (2 : K) * (v₃ : K) * c₁ * c₁ * s * s)) / ((2 : K)))]⟩,
       ⟨2, 0, [(((-c₂)) / (c₁)), ((v₁ : K) * c₂ * s - (v₂ : K) * c₂ * s)]⟩,
       ⟨2, -1, [(((-(1 : K))) / ((2 : K) * c₁ * s * ((v₁ : K) + (1 : K)))), (((-(3 : K) * (v₁ : K) * (v₁ : K) + (2 : K) * (v₁ : K) * (v₃ : K) - (4 : K) * (v₁ : K) - (v₂ : K) + (2 : K) * (v₃ : K) - (2 : K))) / ((4 : K) * ((v₁ : K) + (1 : K)) * ((v₁ : K) + (1 : K))))]⟩,
       ⟨2, -1, [(((-(1 : K))) / (c₁ * s * ((v₁ : K) + (1 : K)))), (((-(v₁ : K) * (v₁ : K) + (2 : K) * (v₁ : K) * (v₃ : K) - (v₂ : K) + (2 : K) * (v₃ : K))) / ((2 : K) * ((v₁ : K) + (1 : K)) * ((v₁ : K) + (1 : K))))]⟩,
       ⟨2, 0, [(((-c₁)) / (c₂)), (((-(v₁ : K) * c₁ * c₁ * s + (v₂ : K) * c₁ * c₁ * s)) / (c₂))]⟩,
       ⟨⟨2, 1, [(((-(1 : K))) / ((2 : K) * c₁ * ((v₁ : K) + (1 : K)))), (((-(3 : K) * (v₁ : K) * (v₁ : K) * s + (2 : K) * (v₁ : K) * (v₃ : K) * s - (4 : K) * (v₁ : K) * s - (v₂ : K) * s + (2 : K) * (v₃ : K) * s - (2 : K) * s)) / ((4 : K) * ((v₁ : K) + (1 : K)) * ((v₁ : K) + (1 : K))))]⟩, ⟨2, 1, [(((1 : K)) / ((2 : K) * ((v₁ : K) + (1 : K)))), ((((v₁ : K) * (v₁ : K) * c₁ * s - (2 : K) * (v₁ : K) * (v₃ : K) * c₁ * s + (v₂ : K) * c₁ * s - (2 : K) * (v₃ : K) * c₁ * s)) / ((4 : K) * ((v₁ : K) + (1 : K)) * ((v₁ : K) + (1 : K))))]⟩, ⟨2, 0, [(((-(1 : K))) / (c₁ * c₂ * s * ((v₁ : K) + (1 : K)))), (((-(3 : K) * (v₁ : K) * (v₁ : K) + (2 : K) * (v₁ : K) * (v₃ : K) - (2 : K) * (v₁ : K) - (v₂ : K) + (2 : K) * (v₃ : K))) / ((2 : K) * c₂ * ((v₁ : K) + (1 : K)) * ((v₁ : K) + (1 : K))))]⟩, ⟨2, 0, [(((1 : K)) / (c₂ * s * ((v₁ : K) + (1 : K)))), ((((v₁ : K) * (v₁ : K) * c₁ - (2 : K) * (v₁ : K) * (v₃ : K) * c₁ + (v₂ : K) * c₁ - (2 : K) * (v₃ : K) * c₁)) / ((2 : K) * c₂ * ((v₁ : K) + (1 : K)) * ((v₁ : K) + (1 : K))))]⟩⟩,
       ⟨⟨2, 1, [(-(2 : K) * (v₁ : K) * c₁ * s - (2 : K) * c₁ * s), ((3 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * s * s - (2 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * s * s + (4 : K) * (v₁ : K) * c₁ * c₁ * s * s + (v₂ : K) * c₁ * c₁ * s * s - (2 : K) * (v₃ : K) * c₁ * c₁ * s * s + (2 : K) * c₁ * c₁ * s * s)]⟩, ⟨1, 0, [(-(2 : K) * (v₁ : K) * c₁ * c₂ - (2 : K) * c₁ * c₂)]⟩, ⟨1, 1, [(((-c₁ * s)) / (c₂ * c₂))]⟩, ⟨2, 0, [(((-c₁)) / (c₂)), (((-(v₁ : K) * c₁ * c₁ * s + (v₂ : K) * c₁ * c₁ * s)) / (c₂))]⟩⟩,
       ⟨⟨1, 1, [(-(v₁ : K) * c₁ * s - c₁ * s)]⟩, ⟨1, 1, [((((2 : K) * (v₁ : K) * c₁ * c₁ * s + (2 : K) * c₁ * c₁ * s)) / ((3 : K)))]⟩, ⟨1, 0, [(((1 : K)) / ((2 : K) * c₂))]⟩, ⟨1, 0, [(((-c₁)) / ((3 : K) * c₂))]⟩⟩⟩ := by
  dsimp (config := { zeta := true, beta := true, iota := true, proj := true }) only [B1StepStgCond]
  try generalize h__d6 : (((9 : K) * s * (v₁ : K)) - (s * (v₂ : K)) + ((8 : K) * s) - ((2 : K) * (v₁ : K)) - (2 : K)) = d__6 at *
  try generalize h__d4 : (((6 : K) * s * (v₁ : K)) - ((12 : K) * s * (v₃ : K)) + ((6 : K) * s) - (v₃ : K)) = d__4 at *
  try generalize h__d7 : ((s * (v₁ : K)) - (s * (v₂ : K)) - ((2 : K) * (v₁ : K)) - (2 : K)) = d__7 at *
  try generalize h__d5 : (((9 : K) * s) - (2 : K)) = d__5 at *
  try generalize h__d2 : ((v₁ : K) - (v₂ : K)) = d__2 at *
  try generalize h__d1 : ((v₁ : K) + (1 : K)) = d__1 at *
  refine ⟨⟨by omega, by omega, by omega, by omega, by omega, by omega,
      by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
      by omega, by omega, by omega, by omega⟩,
     ⟨by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero ((by norm_num : (2 : K) ≠ 0)) (hc2))⟩, by b1_jp,
      (by b1_om), by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero ((by norm_num : (-1 : K) ≠ 0)) hc1) (mul_ne_zero (mul_ne_zero ((by norm_num : (2 : K) ≠ 0)) hc2) hc2))⟩, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-1 : K) ≠ 0)) hc1) hc1) (mul_ne_zero ((by norm_num : (3 : K) ≠ 0)) hc2))⟩, by b1_jp,
      (by b1_om), by b1_jp⟩,
     ⟨⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-1 : K) ≠ 0)) hs) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (3 : K) ≠ 0)) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-1 : K) ≠ 0)) hs) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (3 : K) ≠ 0)) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-1 : K) ≠ 0)) hs) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (3 : K) ≠ 0)) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-1 : K) ≠ 0)) hc1) hs) (hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-1 : K) ≠ 0)) hc1) hs) (hc2)), by b1_om, by b1_om, by b1_eq⟩,
      by b1_jp,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (hc1) hc1) (mul_ne_zero (mul_ne_zero ((by norm_num : (3 : K) ≠ 0)) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩⟩,
     ⟨by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev⟩,
     ⟨by b1_jp, (by b1_om), by b1_jp, by b1_jp,
      by b1_jp, (by b1_om), by b1_jp,
      by b1_jp, by b1_jp, ⟨by b1_om, by b1_om, by b1_om, by b1_zto, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-1 : K) ≠ 0)) hc1) hc1) (mul_ne_zero (mul_ne_zero ((by norm_num : (6 : K) ≠ 0)) hc2) hc2))⟩, by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_zto, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-1 : K) ≠ 0)) hv_nz1) hs) hs) hc1) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (3 : K) ≠ 0)) hc2) hc2) hc2) hc2))⟩, by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp⟩,
     ⟨⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-1 : K) ≠ 0)) hs) hc1) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (3 : K) ≠ 0)) hc2) hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-1 : K) ≠ 0)) hs) hc1) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (3 : K) ≠ 0)) hc2) hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-1 : K) ≠ 0)) hs) hc1) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (3 : K) ≠ 0)) hc2) hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-2 : K) ≠ 0)) hc1) hs) hv_nz1, by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-1 : K) ≠ 0)) hc1) hs) hv_nz1, by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero ((by norm_num : (-1 : K) ≠ 0)) hc2) (hc1)), by b1_om, by b1_om, by b1_eq⟩,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp⟩⟩

set_option linter.unusedVariables false in
set_option maxHeartbeats 2400000 in
private theorem c1b_Bp_lt1_L1_cond {K : Type u} [Field K] [CharZero K]
    (v₁ v₂ v₃ : ℤ) {c₁ c₂ s : K}
    (hc1 : c₁ ≠ 0) (hc2 : c₂ ≠ 0) (hs : s ≠ 0)
    (hv2 : 0 ≤ v₂)
    (hd : v₁ + 2 ≤ v₃)
    (hcmp : v₃ - v₁ < v₂ + 2)
    (hneq : v₁ ≠ v₂)
    (hd1 : v₁ ≠ -1)
    (hd2 : v₃ ≠ 0)
    (hv_nz1 : ((v₁ : K) + (1 : K)) ≠ 0)
    (hv_nz2 : ((v₁ : K) - (v₂ : K)) ≠ 0)
    (hv_nz3 : (v₃ : K) ≠ 0)
    (hs_nz1 : (((6 : K) * s * (v₁ : K)) - ((12 : K) * s * (v₃ : K)) + ((6 : K) * s) - (v₃ : K)) ≠ 0)
    (hs_nz2 : (((9 : K) * s) - (2 : K)) ≠ 0)
    (hs_nz3 : (((9 : K) * s * (v₁ : K)) - (s * (v₂ : K)) + ((8 : K) * s) - ((2 : K) * (v₁ : K)) - (2 : K)) ≠ 0)
    (hs_nz4 : ((s * (v₁ : K)) - (s * (v₂ : K)) - ((2 : K) * (v₁ : K)) - (2 : K)) ≠ 0) :
    B1StepStgCond ⟨.XE (.TL), .XR, .XE (.TL), .XL, .XL, .XE (.TR), .XL, .XL, .XR, .XL, .XR, .XL, .XR, .XL, .XL, .XL⟩ (v₁) (v₂) (v₃) (c₁) c₂
      ⟨(-2 * v₁ + v₃ - 2), (-v₁ + v₃ - 1), (-v₁ - v₂ + v₃ - 1), (-v₂ + v₃ - 1)⟩ ⟨(-v₁ - 1), 0, (-v₂), (v₁ - v₂)⟩ ⟨(-v₁ - 1), 0, (-v₂), (v₁ - v₂)⟩
      ⟨⟨2, 1, [(((-(1 : K))) / ((2 : K) * c₁ * ((v₁ : K) + (1 : K)))), (((-(3 : K) * (v₁ : K) * (v₁ : K) * s + (2 : K) * (v₁ : K) * (v₃ : K) * s - (4 : K) * (v₁ : K) * s - (v₂ : K) * s + (2 : K) * (v₃ : K) * s - (2 : K) * s)) / ((4 : K) * ((v₁ : K) + (1 : K)) * ((v₁ : K) + (1 : K))))]⟩, ⟨2, 1, [(((1 : K)) / ((2 : K) * ((v₁ : K) + (1 : K)))), ((((v₁ : K) * (v₁ : K) * c₁ * s - (2 : K) * (v₁ : K) * (v₃ : K) * c₁ * s + (v₂ : K) * c₁ * s - (2 : K) * (v₃ : K) * c₁ * s)) / ((4 : K) * ((v₁ : K) + (1 : K)) * ((v₁ : K) + (1 : K))))]⟩, ⟨2, 0, [(((-(1 : K))) / (c₁ * c₂ * s * ((v₁ : K) + (1 : K)))), (((-(3 : K) * (v₁ : K) * (v₁ : K) + (2 : K) * (v₁ : K) * (v₃ : K) - (2 : K) * (v₁ : K) - (v₂ : K) + (2 : K) * (v₃ : K))) / ((2 : K) * c₂ * ((v₁ : K) + (1 : K)) * ((v₁ : K) + (1 : K))))]⟩, ⟨2, 0, [(((1 : K)) / (c₂ * s * ((v₁ : K) + (1 : K)))), ((((v₁ : K) * (v₁ : K) * c₁ - (2 : K) * (v₁ : K) * (v₃ : K) * c₁ + (v₂ : K) * c₁ - (2 : K) * (v₃ : K) * c₁)) / ((2 : K) * c₂ * ((v₁ : K) + (1 : K)) * ((v₁ : K) + (1 : K))))]⟩⟩
      ⟨⟨4, 1, [(1 : K)]⟩, ⟨4, 1, [(((-c₁)) / ((4 : K)))]⟩, ⟨4, 0, [(((3 : K)) / (c₂))]⟩, ⟨4, 0, [(((-(3 : K) * c₁)) / ((4 : K) * c₂))]⟩⟩
      ⟨⟨4, 1, [(3 : K)]⟩, ⟨4, 1, [(((-(3 : K) * c₁)) / ((2 : K)))]⟩, ⟨4, 0, [(((1 : K)) / (c₂))]⟩, ⟨4, 0, [(((-c₁)) / ((2 : K) * c₂))]⟩⟩
      ⟨(-3 * v₁ + 2 * v₃ - 3), (-2 * v₁ + 2 * v₃ - 2), (-2 * v₁ - v₂ + 2 * v₃ - 2), (-v₁ - v₂ + 2 * v₃ - 2)⟩ ⟨(-v₃), (2 * v₁ + v₂ - 2 * v₃ + 3), (-v₁ - 2 * v₂ + v₃ - 2), (v₁ - v₂)⟩ ⟨(-v₃), (2 * v₁ - 2 * v₃ + 2), (-v₁ - v₂ + v₃ - 1), (v₁ - v₂)⟩
      ⟨⟨2, 1, [(((-(1 : K))) / ((2 : K) * c₁ * c₂ * s * ((v₁ : K) + (1 : K)) * ((v₁ : K) + (1 : K)))), (((-(2 : K) * (v₁ : K) * (v₁ : K) + (2 : K) * (v₁ : K) * (v₃ : K) - (2 : K) * (v₁ : K) - (v₂ : K) + (2 : K) * (v₃ : K) - (1 : K))) / ((2 : K) * c₂ * ((v₁ : K) + (1 : K)) * ((v₁ : K) + (1 : K)) * ((v₁ : K) + (1 : K))))]⟩,
       ⟨2, 1, [(((-(3 : K) * c₁)) / ((4 : K) * c₂))]⟩,
       ⟨2, 1, [(((-(3 : K) * c₁)) / ((2 : K) * c₂))]⟩,
       ⟨2, 2, [(((-(1 : K))) / ((2 : K) * c₁ * ((v₁ : K) + (1 : K)))), (((-(3 : K) * (v₁ : K) * (v₁ : K) * s + (2 : K) * (v₁ : K) * (v₃ : K) * s - (4 : K) * (v₁ : K) * s - (v₂ : K) * s + (2 : K) * (v₃ : K) * s - (2 : K) * s)) / ((4 : K) * ((v₁ : K) + (1 : K)) * ((v₁ : K) + (1 : K))))]⟩,
       ⟨2, 1, [(((-(3 : K))) / (c₁ * c₂ * s * ((v₁ : K) + (1 : K)))), (((-(18 : K) * (v₁ : K) * (v₁ : K) + (12 : K) * (v₁ : K) * (v₃ : K) - (3 : K) * (v₁ : K) - (6 : K) * (v₂ : K) + (12 : K) * (v₃ : K) + (9 : K))) / ((4 : K) * c₂ * ((v₁ : K) + (1 : K)) * ((v₁ : K) + (1 : K))))]⟩,
       ⟨2, 1, [(((3 : K)) / ((4 : K) * ((v₁ : K) + (1 : K)) * c₂ * c₂)), ((((9 : K) * (v₁ : K) * (v₁ : K) * c₁ * s - (6 : K) * (v₁ : K) * (v₃ : K) * c₁ * s + (12 : K) * (v₁ : K) * c₁ * s + (3 : K) * (v₂ : K) * c₁ * s - (6 : K) * (v₃ : K) * c₁ * s + (6 : K) * c₁ * s)) / ((8 : K) * c₂ * c₂ * ((v₁ : K) + (1 : K)) * ((v₁ : K) + (1 : K))))]⟩,
       ⟨2, 0, [(((1 : K)) / (s * ((v₁ : K) + (1 : K)) * c₂ * c₂)), ((((2 : K) * (v₁ : K) * (v₁ : K) * c₁ - (4 : K) * (v₁ : K) * (v₃ : K) * c₁ - (3 : K) * (v₁ : K) * c₁ + (2 : K) * (v₂ : K) * c₁ - (4 : K) * (v₃ : K) * c₁ - (3 : K) * c₁)) / ((4 : K) * c₂ * c₂ * ((v₁ : K) + (1 : K)) * ((v₁ : K) + (1 : K))))]⟩,
       ⟨2, 0, [((((3 : K) * c₁ * c₁)) / ((8 : K) * c₂ * c₂))]⟩,
       ⟨2, 3, [(((-(3 : K))) / ((2 : K) * c₁ * c₂ * s * ((v₁ : K) + (1 : K)) * ((v₁ : K) + (1 : K)))), (((-(6 : K) * (v₁ : K) * (v₁ : K) + (6 : K) * (v₁ : K) * (v₃ : K) - (6 : K) * (v₁ : K) - (3 : K) * (v₂ : K) + (6 : K) * (v₃ : K) - (3 : K))) / ((2 : K) * c₂ * ((v₁ : K) + (1 : K)) * ((v₁ : K) + (1 : K)) * ((v₁ : K) + (1 : K))))]⟩,
       ⟨2, 1, [((((9 : K) * c₁ * c₁)) / ((8 : K) * s * ((v₁ : K) + (1 : K)) * c₂ * c₂ * c₂)), ((((9 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ - (18 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ + (9 : K) * (v₂ : K) * c₁ * c₁ * c₁ - (18 : K) * (v₃ : K) * c₁ * c₁ * c₁)) / ((16 : K) * ((v₁ : K) + (1 : K)) * ((v₁ : K) + (1 : K)) * c₂ * c₂ * c₂))]⟩,
       ⟨2, 2, [((((3 : K) * c₁ * c₁)) / ((16 : K) * ((v₁ : K) + (1 : K)) * c₂ * c₂)), ((((3 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * s - (6 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * s + (3 : K) * (v₂ : K) * c₁ * c₁ * c₁ * s - (6 : K) * (v₃ : K) * c₁ * c₁ * c₁ * s)) / ((32 : K) * c₂ * c₂ * ((v₁ : K) + (1 : K)) * ((v₁ : K) + (1 : K))))]⟩,
       ⟨2, 3, [(((-(9 : K) * c₁)) / ((16 : K) * c₂ * ((v₁ : K) + (1 : K)))), (((-(27 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * s + (18 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * s - (36 : K) * (v₁ : K) * c₁ * c₁ * s - (9 : K) * (v₂ : K) * c₁ * c₁ * s + (18 : K) * (v₃ : K) * c₁ * c₁ * s - (18 : K) * c₁ * c₁ * s)) / ((32 : K) * c₂ * ((v₁ : K) + (1 : K)) * ((v₁ : K) + (1 : K))))]⟩,
       ⟨2, 2, [((((3 : K) * c₁)) / ((4 : K) * c₂ * s * ((v₁ : K) + (1 : K)))), ((((6 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ - (12 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ + (9 : K) * (v₁ : K) * c₁ * c₁ + (6 : K) * (v₂ : K) * c₁ * c₁ - (12 : K) * (v₃ : K) * c₁ * c₁ + (9 : K) * c₁ * c₁)) / ((16 : K) * c₂ * ((v₁ : K) + (1 : K)) * ((v₁ : K) + (1 : K))))]⟩,
       ⟨2, 3, [(((-(9 : K) * c₁)) / ((16 : K) * s * ((v₁ : K) + (1 : K)) * ((v₁ : K) + (1 : K)) * c₂ * c₂ * c₂)), (((-(18 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ + (18 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ - (18 : K) * (v₁ : K) * c₁ * c₁ - (9 : K) * (v₂ : K) * c₁ * c₁ + (18 : K) * (v₃ : K) * c₁ * c₁ - (9 : K) * c₁ * c₁)) / ((16 : K) * c₂ * c₂ * c₂ * ((v₁ : K) + (1 : K)) * ((v₁ : K) + (1 : K)) * ((v₁ : K) + (1 : K))))]⟩,
       ⟨2, 2, [(((1 : K)) / ((2 : K) * ((v₁ : K) + (1 : K)))), ((((v₁ : K) * (v₁ : K) * c₁ * s - (2 : K) * (v₁ : K) * (v₃ : K) * c₁ * s + (v₂ : K) * c₁ * s - (2 : K) * (v₃ : K) * c₁ * s)) / ((4 : K) * ((v₁ : K) + (1 : K)) * ((v₁ : K) + (1 : K))))]⟩,
       ⟨2, 1, [(((3 : K)) / (c₂ * s * ((v₁ : K) + (1 : K)))), ((((3 : K) * (v₁ : K) * (v₁ : K) * c₁ - (6 : K) * (v₁ : K) * (v₃ : K) * c₁ + (3 : K) * (v₂ : K) * c₁ - (6 : K) * (v₃ : K) * c₁)) / ((2 : K) * c₂ * ((v₁ : K) + (1 : K)) * ((v₁ : K) + (1 : K))))]⟩,
       ⟨2, -1, [((((4 : K) * (v₁ : K) * c₂ * c₂ + (4 : K) * c₂ * c₂)) / ((3 : K))), (((-(6 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₂ * c₂ * s + (4 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₂ * c₂ * s - (5 : K) * (v₁ : K) * c₁ * c₂ * c₂ * s - (2 : K) * (v₂ : K) * c₁ * c₂ * c₂ * s + (4 : K) * (v₃ : K) * c₁ * c₂ * c₂ * s - c₁ * c₂ * c₂ * s)) / ((3 : K)))]⟩,
       ⟨2, 0, [((((3 : K) * (v₁ : K) * c₁ * c₁ * s + (3 : K) * c₁ * c₁ * s)) / ((8 : K))), (((-(3 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * s * s + (6 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * s * s - (3 : K) * (v₂ : K) * c₁ * c₁ * c₁ * s * s + (6 : K) * (v₃ : K) * c₁ * c₁ * c₁ * s * s)) / ((16 : K)))]⟩,
       ⟨2, 0, [(1 : K), (((-(7 : K) * c₁ * s)) / ((4 : K)))]⟩,
       ⟨2, 0, [(1 : K), ((((3 : K) * c₁ * s)) / ((4 : K)))]⟩,
       ⟨2, 0, [(1 : K), (((-(3 : K) * c₁ * s)) / ((4 : K)))]⟩,
       ⟨2, 0, [c₁, (((-(7 : K) * (v₁ : K) * c₁ * c₁ * s)) / ((4 : K)))]⟩,
       ⟨1, 0, [c₂]⟩,
       ⟨1, 0, [(1 : K)]⟩,
       ⟨2, 0, [c₁, ((((3 : K) * (v₁ : K) * c₁ * c₁ * s)) / ((4 : K)))]⟩,
       ⟨2, 0, [c₂, ((((3 : K) * (v₂ : K) * c₁ * c₂ * s)) / ((4 : K)))]⟩,
       ⟨1, 0, [(1 : K)]⟩,
       ⟨1, 0, [c₁]⟩,
       ⟨1, 0, [c₂]⟩,
       ⟨2, 0, [(1 : K), (((-(3 : K) * (v₃ : K) * c₁ * s)) / ((4 : K)))]⟩,
       ⟨2, 1, [(((-(3 : K))) / (c₂ * s * ((v₁ : K) + (1 : K)))), ((((3 : K) * (v₁ : K) * (v₁ : K) * c₁ + (12 : K) * (v₁ : K) * (v₃ : K) * c₁ + (18 : K) * (v₁ : K) * c₁ - (6 : K) * (v₂ : K) * c₁ + (12 : K) * (v₃ : K) * c₁ + (9 : K) * c₁)) / ((4 : K) * c₂ * ((v₁ : K) + (1 : K)) * ((v₁ : K) + (1 : K))))]⟩,
       ⟨1, 1, [(((-(3 : K))) / (c₁ * s * ((v₁ : K) + (1 : K))))]⟩,
       ⟨1, 2, [(((9 : K)) / (c₁ * c₂ * s * s * ((v₁ : K) + (1 : K)) * ((v₁ : K) + (1 : K))))]⟩,
       ⟨2, 1, [((((3 : K) * c₁)) / ((4 : K) * ((v₁ : K) + (1 : K)) * c₂ * c₂)), ((((27 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * s - (12 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * s + (33 : K) * (v₁ : K) * c₁ * c₁ * s + (6 : K) * (v₂ : K) * c₁ * c₁ * s - (12 : K) * (v₃ : K) * c₁ * c₁ * s + (12 : K) * c₁ * c₁ * s)) / ((16 : K) * c₂ * c₂ * ((v₁ : K) + (1 : K)) * ((v₁ : K) + (1 : K))))]⟩,
       ⟨2, 1, [(((3 : K)) / ((4 : K) * c₂ * ((v₁ : K) + (1 : K)))), ((((18 : K) * (v₁ : K) * (v₁ : K) * c₁ * s + (9 : K) * (v₁ : K) * (v₂ : K) * c₁ * s - (12 : K) * (v₁ : K) * (v₃ : K) * c₁ * s + (24 : K) * (v₁ : K) * c₁ * s + (15 : K) * (v₂ : K) * c₁ * s - (12 : K) * (v₃ : K) * c₁ * s + (12 : K) * c₁ * s)) / ((16 : K) * c₂ * ((v₁ : K) + (1 : K)) * ((v₁ : K) + (1 : K))))]⟩,
       ⟨2, 0, [((((3 : K) * c₁ * c₁)) / ((8 : K) * c₂ * c₂)), (((-(9 : K) * (v₃ : K) * c₁ * c₁ * c₁ * s)) / ((32 : K) * c₂ * c₂))]⟩,
       ⟨1, 0, [((((3 : K) * c₁ * c₁)) / ((8 : K) * s * ((v₁ : K) + (1 : K)) * c₂ * c₂ * c₂))]⟩,
       ⟨2, 0, [((((3 : K) * c₁ * c₁)) / ((8 : K) * c₂ * c₂))]⟩,
       ⟨2, 1, [((((9 : K) * c₁ * c₁ * c₁)) / ((32 : K) * ((v₁ : K) + (1 : K)) * c₂ * c₂ * c₂ * c₂)), ((((81 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * s - (36 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s + (99 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * s + (18 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s - (36 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s + (36 : K) * c₁ * c₁ * c₁ * c₁ * s)) / ((128 : K) * ((v₁ : K) + (1 : K)) * ((v₁ : K) + (1 : K)) * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨2, 2, [((((27 : K) * c₁ * c₁ * c₁)) / ((32 : K) * s * ((v₁ : K) + (1 : K)) * ((v₁ : K) + (1 : K)) * c₂ * c₂ * c₂ * c₂ * c₂)), ((((297 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ - (297 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ + (297 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ + (108 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (297 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ + (108 : K) * c₁ * c₁ * c₁ * c₁)) / ((128 : K) * ((v₁ : K) + (1 : K)) * ((v₁ : K) + (1 : K)) * ((v₁ : K) + (1 : K)) * c₂ * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨2, 2, [((((27 : K) * c₁ * c₁ * c₁)) / ((32 : K) * s * ((v₁ : K) + (1 : K)) * ((v₁ : K) + (1 : K)) * c₂ * c₂ * c₂ * c₂ * c₂)), ((((216 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ - (216 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ + (135 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ + (108 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (216 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ + (27 : K) * c₁ * c₁ * c₁ * c₁)) / ((128 : K) * ((v₁ : K) + (1 : K)) * ((v₁ : K) + (1 : K)) * ((v₁ : K) + (1 : K)) * c₂ * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 2, [((((27 : K) * c₁ * c₁ * c₁)) / ((32 : K) * s * ((v₁ : K) + (1 : K)) * ((v₁ : K) + (1 : K)) * c₂ * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨2, 2, [((((27 : K) * c₁ * c₁)) / ((32 : K) * s * ((v₁ : K) + (1 : K)) * ((v₁ : K) + (1 : K)) * c₂ * c₂ * c₂ * c₂)), ((((216 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ + (81 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ - (297 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ + (216 : K) * (v₁ : K) * c₁ * c₁ * c₁ + (189 : K) * (v₂ : K) * c₁ * c₁ * c₁ - (297 : K) * (v₃ : K) * c₁ * c₁ * c₁ + (108 : K) * c₁ * c₁ * c₁)) / ((128 : K) * ((v₁ : K) + (1 : K)) * ((v₁ : K) + (1 : K)) * ((v₁ : K) + (1 : K)) * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨2, 2, [((((27 : K) * c₁ * c₁)) / ((32 : K) * s * ((v₁ : K) + (1 : K)) * ((v₁ : K) + (1 : K)) * c₂ * c₂ * c₂ * c₂)), ((((216 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ + (81 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ - (297 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ + (216 : K) * (v₁ : K) * c₁ * c₁ * c₁ + (189 : K) * (v₂ : K) * c₁ * c₁ * c₁ - (297 : K) * (v₃ : K) * c₁ * c₁ * c₁ + (108 : K) * c₁ * c₁ * c₁)) / ((128 : K) * ((v₁ : K) + (1 : K)) * ((v₁ : K) + (1 : K)) * ((v₁ : K) + (1 : K)) * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨2, 0, [(-(1 : K)), ((((3 : K) * (v₁ : K) * c₁ * s - (3 : K) * (v₃ : K) * c₁ * s + (3 : K) * c₁ * s)) / ((4 : K)))]⟩,
       ⟨1, 0, [(-(1 : K))]⟩,
       ⟨2, 0, [(((-c₂)) / (c₁)), ((((3 : K) * (v₁ : K) * c₂ * s - (3 : K) * (v₂ : K) * c₂ * s)) / ((4 : K)))]⟩,
       ⟨1, 0, [(-(1 : K))]⟩,
       ⟨1, 0, [(-(1 : K))]⟩,
       ⟨2, 0, [(((-c₁)) / (c₂)), (((-(3 : K) * (v₁ : K) * c₁ * c₁ * s + (3 : K) * (v₂ : K) * c₁ * c₁ * s)) / ((4 : K) * c₂))]⟩,
       ⟨⟨1, 2, [(((1 : K)) / ((2 : K) * c₁ * ((v₁ : K) + (1 : K))))]⟩, ⟨1, 2, [(((-(1 : K))) / ((2 : K) * ((v₁ : K) + (1 : K))))]⟩, ⟨1, 1, [(((3 : K)) / (c₁ * c₂ * s * ((v₁ : K) + (1 : K))))]⟩, ⟨1, 1, [(((-(3 : K))) / (c₂ * s * ((v₁ : K) + (1 : K))))]⟩⟩,
       ⟨⟨2, 0, [(-(1 : K)), ((((3 : K) * (v₁ : K) * c₁ * s - (3 : K) * (v₃ : K) * c₁ * s + (3 : K) * c₁ * s)) / ((4 : K)))]⟩, ⟨2, -1, [((((4 : K) * (v₁ : K) * c₁ * c₂ + (4 : K) * c₁ * c₂)) / ((3 : K))), (((-(6 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₂ * s - (3 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₂ * s + (7 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₂ * s - (8 : K) * (v₁ : K) * c₁ * c₁ * c₂ * s - (5 : K) * (v₂ : K) * c₁ * c₁ * c₂ * s + (7 : K) * (v₃ : K) * c₁ * c₁ * c₂ * s - (4 : K) * c₁ * c₁ * c₂ * s)) / ((3 : K)))]⟩, ⟨2, 1, [(((3 : K)) / ((4 : K) * ((v₁ : K) + (1 : K)) * c₂ * c₂)), ((((9 : K) * (v₁ : K) * (v₁ : K) * c₁ * s - (6 : K) * (v₁ : K) * (v₃ : K) * c₁ * s + (12 : K) * (v₁ : K) * c₁ * s + (3 : K) * (v₂ : K) * c₁ * s - (6 : K) * (v₃ : K) * c₁ * s + (6 : K) * c₁ * s)) / ((8 : K) * c₂ * c₂ * ((v₁ : K) + (1 : K)) * ((v₁ : K) + (1 : K))))]⟩, ⟨2, 0, [(((-c₁)) / (c₂)), (((-(3 : K) * (v₁ : K) * c₁ * c₁ * s + (3 : K) * (v₂ : K) * c₁ * c₁ * s)) / ((4 : K) * c₂))]⟩⟩,
       ⟨⟨1, 0, [(-(1 : K))]⟩, ⟨1, 0, [(((-(3 : K) * (v₁ : K) * c₁ * c₁ * s - (3 : K) * c₁ * c₁ * s)) / ((8 : K)))]⟩, ⟨1, 0, [(((-(1 : K))) / (c₁ * c₂ * s * ((v₁ : K) + (1 : K))))]⟩, ⟨1, 0, [(((-(3 : K) * c₁)) / ((8 : K) * c₂))]⟩⟩⟩ := by
  dsimp (config := { zeta := true, beta := true, iota := true, proj := true }) only [B1StepStgCond]
  try generalize h__d6 : (((9 : K) * s * (v₁ : K)) - (s * (v₂ : K)) + ((8 : K) * s) - ((2 : K) * (v₁ : K)) - (2 : K)) = d__6 at *
  try generalize h__d4 : (((6 : K) * s * (v₁ : K)) - ((12 : K) * s * (v₃ : K)) + ((6 : K) * s) - (v₃ : K)) = d__4 at *
  try generalize h__d7 : ((s * (v₁ : K)) - (s * (v₂ : K)) - ((2 : K) * (v₁ : K)) - (2 : K)) = d__7 at *
  try generalize h__d5 : (((9 : K) * s) - (2 : K)) = d__5 at *
  try generalize h__d2 : ((v₁ : K) - (v₂ : K)) = d__2 at *
  try generalize h__d1 : ((v₁ : K) + (1 : K)) = d__1 at *
  refine ⟨⟨by omega, by omega, by omega, by omega, by omega, by omega,
      by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
      by omega, by omega, by omega, by omega⟩,
     ⟨by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero ((by norm_num : (-3 : K) ≠ 0)) (mul_ne_zero (mul_ne_zero (mul_ne_zero (hc1) hc2) hs) hv_nz1))⟩, by b1_jp,
      (by b1_om), by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero ((by norm_num : (1 : K) ≠ 0)) (mul_ne_zero (mul_ne_zero (mul_ne_zero (hs) hv_nz1) hc2) hc2))⟩, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero ((by norm_num : (3 : K) ≠ 0)) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (4 : K) ≠ 0)) hc2) hs) hv_nz1))⟩, by b1_jp,
      (by b1_om), by b1_jp⟩,
     ⟨⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero ((by norm_num : (-9 : K) ≠ 0)) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (16 : K) ≠ 0)) hs) hv_nz1) hv_nz1) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero ((by norm_num : (-9 : K) ≠ 0)) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (16 : K) ≠ 0)) hs) hv_nz1) hv_nz1) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero ((by norm_num : (-9 : K) ≠ 0)) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (16 : K) ≠ 0)) hs) hv_nz1) hv_nz1) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero ((by norm_num : (-3 : K) ≠ 0)) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (2 : K) ≠ 0)) hc1) hc2) hs) hv_nz1) hv_nz1)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero ((by norm_num : (-3 : K) ≠ 0)) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (2 : K) ≠ 0)) hc1) hc2) hs) hv_nz1) hv_nz1)), by b1_om, by b1_om, by b1_eq⟩,
      by b1_jp,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (3 : K) ≠ 0)) hc1) hc1) (mul_ne_zero (mul_ne_zero ((by norm_num : (8 : K) ≠ 0)) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩⟩,
     ⟨by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev⟩,
     ⟨by b1_jp, (by b1_om), by b1_jp, by b1_jp,
      by b1_jp, (by b1_om), by b1_jp,
      by b1_jp, by b1_jp, (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp⟩,
     ⟨⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-27 : K) ≠ 0)) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (32 : K) ≠ 0)) hs) hv_nz1) hv_nz1) hc2) hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-27 : K) ≠ 0)) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (32 : K) ≠ 0)) hs) hv_nz1) hv_nz1) hc2) hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-27 : K) ≠ 0)) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (32 : K) ≠ 0)) hs) hv_nz1) hv_nz1) hc2) hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (by norm_num : (-1 : K) ≠ 0), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (by norm_num : (-1 : K) ≠ 0), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero ((by norm_num : (-1 : K) ≠ 0)) hc2) (hc1)), by b1_om, by b1_om, by b1_eq⟩,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp⟩⟩

set_option linter.unusedVariables false in
set_option maxHeartbeats 2400000 in
private theorem c1b_Bp_lt1_L2_cond {K : Type u} [Field K] [CharZero K]
    (v₁ v₂ v₃ : ℤ) {c₁ c₂ s : K}
    (hc1 : c₁ ≠ 0) (hc2 : c₂ ≠ 0) (hs : s ≠ 0)
    (hv2 : 0 ≤ v₂)
    (hd : v₁ + 2 ≤ v₃)
    (hcmp : v₃ - v₁ < v₂ + 2)
    (hneq : v₁ ≠ v₂)
    (hd1 : v₁ ≠ -1)
    (hd2 : v₃ ≠ 0)
    (hv_nz1 : ((v₁ : K) + (1 : K)) ≠ 0)
    (hv_nz2 : ((v₁ : K) - (v₂ : K)) ≠ 0)
    (hv_nz3 : (v₃ : K) ≠ 0)
    (hs_nz1 : (((6 : K) * s * (v₁ : K)) - ((12 : K) * s * (v₃ : K)) + ((6 : K) * s) - (v₃ : K)) ≠ 0)
    (hs_nz2 : (((9 : K) * s) - (2 : K)) ≠ 0)
    (hs_nz3 : (((9 : K) * s * (v₁ : K)) - (s * (v₂ : K)) + ((8 : K) * s) - ((2 : K) * (v₁ : K)) - (2 : K)) ≠ 0)
    (hs_nz4 : ((s * (v₁ : K)) - (s * (v₂ : K)) - ((2 : K) * (v₁ : K)) - (2 : K)) ≠ 0) :
    B1StepStgCond ⟨.XE (.TL), .XR, .XE (.TL), .XL, .XL, .XE (.TR), .XL, .XL, .XR, .XE (.TE 0), .XE (.TE 1), .XL, .XR, .XL, .XL, .XL⟩ (v₁) (v₂) (v₃) (c₁) c₂
      ⟨(-v₃), (v₁ + v₂ - v₃ + 2), (-2 * v₂ - 1), (v₁ - v₂)⟩ ⟨(-v₃), (2 * v₁ + v₂ - 2 * v₃ + 3), (-v₁ - 2 * v₂ + v₃ - 2), (v₁ - v₂)⟩ ⟨(-v₁ - 1), 0, (-v₂), (v₁ - v₂)⟩
      ⟨⟨2, 1, [(-(2 : K) * (v₁ : K) * c₁ * s - (2 : K) * c₁ * s), ((3 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * s * s - (2 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * s * s + (4 : K) * (v₁ : K) * c₁ * c₁ * s * s + (v₂ : K) * c₁ * c₁ * s * s - (2 : K) * (v₃ : K) * c₁ * c₁ * s * s + (2 : K) * c₁ * c₁ * s * s)]⟩, ⟨1, 0, [(-(2 : K) * (v₁ : K) * c₁ * c₂ - (2 : K) * c₁ * c₂)]⟩, ⟨1, 1, [(((-c₁ * s)) / (c₂ * c₂))]⟩, ⟨2, 0, [(((-c₁)) / (c₂)), (((-(v₁ : K) * c₁ * c₁ * s + (v₂ : K) * c₁ * c₁ * s)) / (c₂))]⟩⟩
      ⟨⟨2, 0, [(-(1 : K)), ((((3 : K) * (v₁ : K) * c₁ * s - (3 : K) * (v₃ : K) * c₁ * s + (3 : K) * c₁ * s)) / ((4 : K)))]⟩, ⟨2, -1, [((((4 : K) * (v₁ : K) * c₁ * c₂ + (4 : K) * c₁ * c₂)) / ((3 : K))), (((-(6 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₂ * s - (3 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₂ * s + (7 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₂ * s - (8 : K) * (v₁ : K) * c₁ * c₁ * c₂ * s - (5 : K) * (v₂ : K) * c₁ * c₁ * c₂ * s + (7 : K) * (v₃ : K) * c₁ * c₁ * c₂ * s - (4 : K) * c₁ * c₁ * c₂ * s)) / ((3 : K)))]⟩, ⟨2, 1, [(((3 : K)) / ((4 : K) * ((v₁ : K) + (1 : K)) * c₂ * c₂)), ((((9 : K) * (v₁ : K) * (v₁ : K) * c₁ * s - (6 : K) * (v₁ : K) * (v₃ : K) * c₁ * s + (12 : K) * (v₁ : K) * c₁ * s + (3 : K) * (v₂ : K) * c₁ * s - (6 : K) * (v₃ : K) * c₁ * s + (6 : K) * c₁ * s)) / ((8 : K) * c₂ * c₂ * ((v₁ : K) + (1 : K)) * ((v₁ : K) + (1 : K))))]⟩, ⟨2, 0, [(((-c₁)) / (c₂)), (((-(3 : K) * (v₁ : K) * c₁ * c₁ * s + (3 : K) * (v₂ : K) * c₁ * c₁ * s)) / ((4 : K) * c₂))]⟩⟩
      ⟨⟨4, 1, [(3 : K)]⟩, ⟨4, 1, [(-c₁)]⟩, ⟨4, 0, [(((2 : K)) / (c₂))]⟩, ⟨4, 0, [(((-(2 : K) * c₁)) / ((3 : K) * c₂))]⟩⟩
      ⟨(v₂ - v₃ + 1), (v₁ + v₂ - v₃ + 2), (-v₁ - v₂ + v₃ - 1), (-v₂ + v₃ - 1)⟩ ⟨(-v₂ - v₃ - 1), (v₁ + v₂ - v₃ + 2), (-3 * v₂ - 2), (v₁ - v₂)⟩ ⟨(-v₃), (v₁ - v₃ + 1), (-v₂), (v₁ - v₂)⟩
      ⟨⟨2, 1, [((((2 : K) * (v₁ : K) * c₁ * c₁ * s + (2 : K) * c₁ * c₁ * s)) / (c₂)), (((-(v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * s * s - (2 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * s * s + (2 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * s * s - (2 : K) * (v₁ : K) * c₁ * c₁ * c₁ * s * s - (3 : K) * (v₂ : K) * c₁ * c₁ * c₁ * s * s + (2 : K) * (v₃ : K) * c₁ * c₁ * c₁ * s * s - (2 : K) * c₁ * c₁ * c₁ * s * s)) / (c₂))]⟩,
       ⟨2, 0, [((c₁) / (c₂)), (((-(3 : K) * (v₂ : K) * c₁ * c₁ * s + (3 : K) * (v₃ : K) * c₁ * c₁ * s - (3 : K) * c₁ * c₁ * s)) / ((4 : K) * c₂))]⟩,
       ⟨2, 1, [(((-(2 : K) * c₁)) / (c₂))]⟩,
       ⟨1, 1, [((2 : K) * (v₁ : K) * c₁ * s + (2 : K) * c₁ * s)]⟩,
       ⟨1, 2, [(((-(3 : K) * c₁ * s)) / (c₂ * c₂))]⟩,
       ⟨2, 2, [(((c₁ * c₁ * s)) / (c₂ * c₂ * c₂))]⟩,
       ⟨2, 0, [(((-(2 : K) * c₁)) / (c₂ * c₂)), (((-(2 : K) * (v₁ : K) * c₁ * c₁ * s + (2 : K) * (v₂ : K) * c₁ * c₁ * s + c₁ * c₁)) / (c₂ * c₂))]⟩,
       ⟨2, 0, [((((2 : K) * c₁ * c₁)) / ((3 : K) * c₂ * c₂)), ((((v₁ : K) * c₁ * c₁ * c₁ * s - (v₂ : K) * c₁ * c₁ * c₁ * s)) / ((2 : K) * c₂ * c₂))]⟩,
       ⟨2, 2, [(((-(6 : K) * (v₁ : K) * c₁ * c₁ * s - (6 : K) * c₁ * c₁ * s)) / (c₂)), ((((15 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * s * s + (12 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * s * s - (21 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * s * s + (30 : K) * (v₁ : K) * c₁ * c₁ * c₁ * s * s + (18 : K) * (v₂ : K) * c₁ * c₁ * c₁ * s * s - (21 : K) * (v₃ : K) * c₁ * c₁ * c₁ * s * s + (21 : K) * c₁ * c₁ * c₁ * s * s)) / ((2 : K) * c₂))]⟩,
       ⟨1, 1, [(((-(2 : K) * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂))]⟩,
       ⟨1, 0, [((((4 : K) * (v₁ : K) * c₁ * c₁ * c₁ + (4 : K) * c₁ * c₁ * c₁)) / ((3 : K) * c₂))]⟩,
       ⟨2, 2, [((((2 : K) * (v₁ : K) * c₁ * c₁ * c₁ * s + (2 : K) * c₁ * c₁ * c₁ * s)) / (c₂)), (((-(6 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * s * s - (3 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s * s + (7 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s * s - (11 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * s * s - (5 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s * s + (7 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s * s - (7 : K) * c₁ * c₁ * c₁ * c₁ * s * s)) / ((2 : K) * c₂))]⟩,
       ⟨2, 0, [((4 : K) * (v₁ : K) * c₁ * c₁ + (4 : K) * c₁ * c₁), (-(2 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * s - (7 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * s + (7 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * s - (4 : K) * (v₁ : K) * c₁ * c₁ * c₁ * s + (2 : K) * (v₁ : K) * c₁ * c₁ * c₁ - (9 : K) * (v₂ : K) * c₁ * c₁ * c₁ * s + (7 : K) * (v₃ : K) * c₁ * c₁ * c₁ * s - (4 : K) * c₁ * c₁ * c₁ * s + (2 : K) * c₁ * c₁ * c₁)]⟩,
       ⟨2, 2, [(((-(4 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * s - (4 : K) * c₁ * c₁ * c₁ * c₁ * s)) / (c₂ * c₂ * c₂)), ((((2 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s + (7 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (7 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s + (7 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s + (9 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (7 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s + (7 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s)) / (c₂ * c₂ * c₂))]⟩,
       ⟨1, 0, [((2 : K) * (v₁ : K) * c₁ * c₂ + (2 : K) * c₁ * c₂)]⟩,
       ⟨1, 1, [(((-(3 : K) * c₁)) / (c₂))]⟩,
       ⟨2, -2, [(((c₂ * c₂ * c₂)) / (s * c₁ * c₁)), ((((3 : K) * c₂ * c₂ * c₂ * s + (2 : K) * c₂ * c₂ * c₂)) / ((4 : K) * c₁ * s))]⟩,
       ⟨2, 0, [(((-c₁)) / ((3 : K))), ((((v₁ : K) * c₁ * c₁ * s - (v₂ : K) * c₁ * c₁ * s)) / ((12 : K)))]⟩,
       ⟨1, 0, [(1 : K)]⟩,
       ⟨2, 0, [(1 : K), ((((3 : K) * c₁ * s + (2 : K) * c₁)) / ((4 : K)))]⟩,
       ⟨2, 0, [(1 : K), (((-c₁)) / ((2 : K)))]⟩,
       ⟨1, 0, [c₁]⟩,
       ⟨1, 0, [c₂]⟩,
       ⟨1, 0, [(1 : K)]⟩,
       ⟨2, 0, [c₁, ((((3 : K) * (v₁ : K) * c₁ * c₁ * s + (2 : K) * (v₁ : K) * c₁ * c₁)) / ((4 : K)))]⟩,
       ⟨2, 0, [c₂, ((((3 : K) * (v₂ : K) * c₁ * c₂ * s + (2 : K) * (v₂ : K) * c₁ * c₂)) / ((4 : K)))]⟩,
       ⟨1, 0, [(1 : K)]⟩,
       ⟨2, 0, [c₁, (((-(v₁ : K) * c₁ * c₁)) / ((2 : K)))]⟩,
       ⟨2, 0, [c₂, (((-(v₂ : K) * c₁ * c₂)) / ((2 : K)))]⟩,
       ⟨1, 0, [(1 : K)]⟩,
       ⟨1, 2, [(((-(3 : K) * c₁ * c₁ * s)) / (c₂ * c₂))]⟩,
       ⟨1, 2, [(((-(3 : K) * c₁ * s)) / (c₂))]⟩,
       ⟨1, 3, [(((-(9 : K) * c₁ * c₁ * s)) / (c₂ * c₂))]⟩,
       ⟨2, 2, [(((c₁ * c₁ * c₁ * s)) / (c₂ * c₂ * c₂)), ((((3 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * s * s + (2 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * s)) / ((4 : K) * c₂ * c₂ * c₂))]⟩,
       ⟨2, 2, [(((c₁ * c₁ * s)) / (c₂ * c₂)), ((((3 : K) * (v₂ : K) * c₁ * c₁ * c₁ * s * s + (2 : K) * (v₂ : K) * c₁ * c₁ * c₁ * s)) / ((4 : K) * c₂ * c₂))]⟩,
       ⟨1, 0, [((((2 : K) * c₁ * c₁)) / ((3 : K) * c₂ * c₂))]⟩,
       ⟨2, 0, [(((-(4 : K) * c₁ * c₁ * c₁)) / ((3 : K) * c₂ * c₂ * c₂)), (((-(7 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * s + (7 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s + (2 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (2 : K) * c₁ * c₁ * c₁ * c₁)) / ((3 : K) * c₂ * c₂ * c₂))]⟩,
       ⟨2, 0, [(((-(4 : K) * c₁ * c₁)) / ((3 : K) * c₂ * c₂)), (((-(3 : K) * (v₁ : K) * c₁ * c₁ * c₁ * s + (2 : K) * (v₁ : K) * c₁ * c₁ * c₁ + (3 : K) * (v₂ : K) * c₁ * c₁ * c₁ * s + (2 : K) * c₁ * c₁ * c₁)) / ((2 : K) * c₂ * c₂))]⟩,
       ⟨1, 3, [(((-(v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s + (2 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s + (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s + (2 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s)) / ((6 : K) * c₂ * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 3, [(((-(2 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s)) / (c₂ * c₂ * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 5, [(((-(v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s + (2 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s + (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s + (2 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s)) / ((2 : K) * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 4, [((((v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (2 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s - (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (2 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s)) / ((2 : K) * c₂ * c₂ * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 3, [(((-(2 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s)) / (c₂ * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 3, [(((-(2 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s)) / (c₂ * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 2, [(((-(v₁ : K) * c₁ * c₁ * s * s + (2 : K) * (v₁ : K) * c₁ * c₁ * s + (v₂ : K) * c₁ * c₁ * s * s + (2 : K) * c₁ * c₁ * s)) / ((4 : K) * c₂))]⟩,
       ⟨1, 1, [((((v₁ : K) * c₁ * s - (2 : K) * (v₁ : K) * c₁ - (v₂ : K) * c₁ * s - (2 : K) * c₁)) / ((4 : K)))]⟩,
       ⟨1, 0, [(((-c₂)) / (c₁))]⟩,
       ⟨1, -2, [(((-(4 : K) * c₂)) / (s * c₁ * c₁ * ((s * (v₁ : K)) - (s * (v₂ : K)) - ((2 : K) * (v₁ : K)) - (2 : K))))]⟩,
       ⟨1, -1, [(((4 : K)) / (c₁ * ((s * (v₁ : K)) - (s * (v₂ : K)) - ((2 : K) * (v₁ : K)) - (2 : K))))]⟩,
       ⟨1, 0, [(((-c₁)) / (c₂))]⟩,
       ⟨⟨1, -1, [(((-(8 : K) * (v₁ : K) * c₂ - (8 : K) * c₂)) / (c₁ * ((s * (v₁ : K)) - (s * (v₂ : K)) - ((2 : K) * (v₁ : K)) - (2 : K))))]⟩, ⟨1, -1, [((((8 : K) * (v₁ : K) * c₂ + (8 : K) * c₂)) / (((s * (v₁ : K)) - (s * (v₂ : K)) - ((2 : K) * (v₁ : K)) - (2 : K))))]⟩, ⟨1, 0, [(((12 : K)) / (c₁ * c₂ * ((s * (v₁ : K)) - (s * (v₂ : K)) - ((2 : K) * (v₁ : K)) - (2 : K))))]⟩, ⟨1, 0, [(((-(12 : K))) / (c₂ * ((s * (v₁ : K)) - (s * (v₂ : K)) - ((2 : K) * (v₁ : K)) - (2 : K))))]⟩⟩,
       ⟨⟨1, 2, [(((-(v₁ : K) * c₁ * c₁ * s * s + (2 : K) * (v₁ : K) * c₁ * c₁ * s + (v₂ : K) * c₁ * c₁ * s * s + (2 : K) * c₁ * c₁ * s)) / ((4 : K) * c₂))]⟩, ⟨1, 0, [((((v₁ : K) * c₁ * c₂ * s - (2 : K) * (v₁ : K) * c₁ * c₂ - (v₂ : K) * c₁ * c₂ * s - (2 : K) * c₁ * c₂)) / ((4 : K)))]⟩, ⟨1, 2, [(((c₁ * c₁ * s)) / (c₂ * c₂ * c₂))]⟩, ⟨1, 0, [(((-c₁)) / (c₂))]⟩⟩,
       ⟨⟨1, 1, [((((v₁ : K) * c₁ * s - (2 : K) * (v₁ : K) * c₁ - (v₂ : K) * c₁ * s - (2 : K) * c₁)) / ((4 : K)))]⟩, ⟨1, 1, [(((-(v₁ : K) * c₁ * c₁ * s + (2 : K) * (v₁ : K) * c₁ * c₁ + (v₂ : K) * c₁ * c₁ * s + (2 : K) * c₁ * c₁)) / ((12 : K)))]⟩, ⟨1, 0, [(((2 : K)) / (c₂))]⟩, ⟨1, 0, [(((-(2 : K) * c₁)) / ((3 : K) * c₂))]⟩⟩⟩ := by
  dsimp (config := { zeta := true, beta := true, iota := true, proj := true }) only [B1StepStgCond]
  try generalize h__d6 : (((9 : K) * s * (v₁ : K)) - (s * (v₂ : K)) + ((8 : K) * s) - ((2 : K) * (v₁ : K)) - (2 : K)) = d__6 at *
  try generalize h__d4 : (((6 : K) * s * (v₁ : K)) - ((12 : K) * s * (v₃ : K)) + ((6 : K) * s) - (v₃ : K)) = d__4 at *
  try generalize h__d7 : ((s * (v₁ : K)) - (s * (v₂ : K)) - ((2 : K) * (v₁ : K)) - (2 : K)) = d__7 at *
  try generalize h__d5 : (((9 : K) * s) - (2 : K)) = d__5 at *
  try generalize h__d2 : ((v₁ : K) - (v₂ : K)) = d__2 at *
  try generalize h__d1 : ((v₁ : K) + (1 : K)) = d__1 at *
  refine ⟨⟨by omega, by omega, by omega, by omega, by omega, by omega,
      by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
      by omega, by omega, by omega, by omega⟩,
     ⟨by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-3 : K) ≠ 0)) hc1) hs) (mul_ne_zero (hc2) hc2))⟩, by b1_jp,
      (by b1_om), by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero ((by norm_num : (-2 : K) ≠ 0)) hc1) (mul_ne_zero (hc2) hc2))⟩, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (4 : K) ≠ 0)) hv_nz1) hc1) hc1⟩, by b1_jp,
      (by b1_om), by b1_jp⟩,
     ⟨⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-4 : K) ≠ 0)) hs) hv_nz1) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-4 : K) ≠ 0)) hs) hv_nz1) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-4 : K) ≠ 0)) hs) hv_nz1) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-6 : K) ≠ 0)) hs) hv_nz1) hc1) hc1) (hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-6 : K) ≠ 0)) hs) hv_nz1) hc1) hc1) (hc2)), by b1_om, by b1_om, by b1_eq⟩,
      by b1_jp,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (2 : K) ≠ 0)) hc1) hc1) (mul_ne_zero (mul_ne_zero ((by norm_num : (3 : K) ≠ 0)) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩⟩,
     ⟨by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev⟩,
     ⟨by b1_jp, (by b1_om), by b1_jp, by b1_jp,
      by b1_jp, (by b1_om), by b1_jp,
      by b1_jp, by b1_jp, ⟨by b1_om, by b1_om, by b1_om, by b1_zto, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-4 : K) ≠ 0)) hc1) hc1) (mul_ne_zero (mul_ne_zero ((by norm_num : (3 : K) ≠ 0)) hc2) hc2))⟩, by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_zto, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-1 : K) ≠ 0)) hs) hc1) hc1) hc1) hc1) hc1) hc1) hs_nz4) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (6 : K) ≠ 0)) hc2) hc2) hc2) hc2) hc2))⟩, by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp⟩,
     ⟨⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (2 : K) ≠ 0)) hs) hc1) hc1) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (2 : K) ≠ 0)) hs) hc1) hc1) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (2 : K) ≠ 0)) hs) hc1) hc1) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-1 : K) ≠ 0)) hs) hc1) hc1) hs_nz4) (mul_ne_zero ((by norm_num : (4 : K) ≠ 0)) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (hc1) hs_nz4) ((by norm_num : (4 : K) ≠ 0))), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero ((by norm_num : (-1 : K) ≠ 0)) hc2) (hc1)), by b1_om, by b1_om, by b1_eq⟩,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp⟩⟩

set_option linter.unusedVariables false in
set_option maxHeartbeats 2400000 in
private theorem c1b_Bp_lt1_L3_cond {K : Type u} [Field K] [CharZero K]
    (v₁ v₂ v₃ : ℤ) {c₁ c₂ s : K}
    (hc1 : c₁ ≠ 0) (hc2 : c₂ ≠ 0) (hs : s ≠ 0)
    (hv2 : 0 ≤ v₂)
    (hd : v₁ + 2 ≤ v₃)
    (hcmp : v₃ - v₁ < v₂ + 2)
    (hneq : v₁ ≠ v₂)
    (hd1 : v₁ ≠ -1)
    (hd2 : v₃ ≠ 0)
    (hv_nz1 : ((v₁ : K) + (1 : K)) ≠ 0)
    (hv_nz2 : ((v₁ : K) - (v₂ : K)) ≠ 0)
    (hv_nz3 : (v₃ : K) ≠ 0)
    (hs_nz1 : (((6 : K) * s * (v₁ : K)) - ((12 : K) * s * (v₃ : K)) + ((6 : K) * s) - (v₃ : K)) ≠ 0)
    (hs_nz2 : (((9 : K) * s) - (2 : K)) ≠ 0)
    (hs_nz3 : (((9 : K) * s * (v₁ : K)) - (s * (v₂ : K)) + ((8 : K) * s) - ((2 : K) * (v₁ : K)) - (2 : K)) ≠ 0)
    (hs_nz4 : ((s * (v₁ : K)) - (s * (v₂ : K)) - ((2 : K) * (v₁ : K)) - (2 : K)) ≠ 0) :
    B1StepStgCond ⟨.XE (.TL), .XR, .XE (.TL), .XL, .XL, .XE (.TR), .XL, .XE (.TE 0), .XR, .XE (.TE 0), .XE (.TE 0), .XL, .XE (.TR), .XL, .XL, .XL⟩ (v₁) (v₂) (v₃) (c₁) c₂
      ⟨(-v₃), (v₁ - v₃ + 1), (-v₂), (v₁ - v₂)⟩ ⟨(-v₃), (2 * v₁ - 2 * v₃ + 2), (-v₁ - v₂ + v₃ - 1), (v₁ - v₂)⟩ ⟨(-v₃), (v₁ - v₃ + 1), (-v₂), (v₁ - v₂)⟩
      ⟨⟨1, 1, [(-(v₁ : K) * c₁ * s - c₁ * s)]⟩, ⟨1, 1, [((((2 : K) * (v₁ : K) * c₁ * c₁ * s + (2 : K) * c₁ * c₁ * s)) / ((3 : K)))]⟩, ⟨1, 0, [(((1 : K)) / ((2 : K) * c₂))]⟩, ⟨1, 0, [(((-c₁)) / ((3 : K) * c₂))]⟩⟩
      ⟨⟨1, 0, [(-(1 : K))]⟩, ⟨1, 0, [(((-(3 : K) * (v₁ : K) * c₁ * c₁ * s - (3 : K) * c₁ * c₁ * s)) / ((8 : K)))]⟩, ⟨1, 0, [(((-(1 : K))) / (c₁ * c₂ * s * ((v₁ : K) + (1 : K))))]⟩, ⟨1, 0, [(((-(3 : K) * c₁)) / ((8 : K) * c₂))]⟩⟩
      ⟨⟨1, 1, [((((v₁ : K) * c₁ * s - (2 : K) * (v₁ : K) * c₁ - (v₂ : K) * c₁ * s - (2 : K) * c₁)) / ((4 : K)))]⟩, ⟨1, 1, [(((-(v₁ : K) * c₁ * c₁ * s + (2 : K) * (v₁ : K) * c₁ * c₁ + (v₂ : K) * c₁ * c₁ * s + (2 : K) * c₁ * c₁)) / ((12 : K)))]⟩, ⟨1, 0, [(((2 : K)) / (c₂))]⟩, ⟨1, 0, [(((-(2 : K) * c₁)) / ((3 : K) * c₂))]⟩⟩
      ⟨(-v₃), (v₁ - v₃ + 1), (-v₂), (v₁ - v₂)⟩ ⟨(-v₃), (v₁ + v₂ - v₃ + 2), (-2 * v₂ - 1), (v₁ - v₂)⟩ ⟨(-v₃), (v₁ - v₃ + 1), (-v₂), (v₁ - v₂)⟩
      ⟨⟨1, 1, [((((v₁ : K) * c₁ * c₁ * s + c₁ * c₁ * s)) / ((3 : K) * c₂))]⟩,
       ⟨1, 0, [((((3 : K) * c₁)) / ((8 : K) * c₂))]⟩,
       ⟨1, 1, [(((-(v₁ : K) * c₁ * c₁ * s + (2 : K) * (v₁ : K) * c₁ * c₁ + (v₂ : K) * c₁ * c₁ * s + (2 : K) * c₁ * c₁)) / ((6 : K) * c₂))]⟩,
       ⟨1, 1, [((v₁ : K) * c₁ * s + c₁ * s)]⟩,
       ⟨1, 1, [((((v₁ : K) * c₁ * s - (2 : K) * (v₁ : K) * c₁ - (v₂ : K) * c₁ * s - (2 : K) * c₁)) / ((8 : K) * c₂))]⟩,
       ⟨1, 1, [(((-(2 : K) * c₁)) / ((3 : K) * c₂ * c₂))]⟩,
       ⟨1, 0, [(((-(2 : K) * c₁)) / ((3 : K) * c₂ * c₂))]⟩,
       ⟨1, 0, [(((c₁ * c₁)) / ((4 : K) * c₂ * c₂))]⟩,
       ⟨1, 2, [(((-(v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * s * s + (2 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * s + (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * s * s - (v₁ : K) * c₁ * c₁ * c₁ * s * s + (4 : K) * (v₁ : K) * c₁ * c₁ * c₁ * s + (v₂ : K) * c₁ * c₁ * c₁ * s * s + (2 : K) * c₁ * c₁ * c₁ * s)) / ((12 : K) * c₂))]⟩,
       ⟨1, 1, [(((-(v₁ : K) * c₁ * c₁ * c₁ * c₁ * s + (2 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ + (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s + (2 : K) * c₁ * c₁ * c₁ * c₁)) / ((48 : K) * c₂ * c₂ * c₂))]⟩,
       ⟨1, 1, [(((-(v₁ : K) * c₁ * c₁ * c₁ * c₁ * s - c₁ * c₁ * c₁ * c₁ * s)) / ((6 : K) * c₂ * c₂))]⟩,
       ⟨1, 2, [((((v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * s * s - (2 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * s - (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s * s + (v₁ : K) * c₁ * c₁ * c₁ * c₁ * s * s - (4 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * s - (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s * s - (2 : K) * c₁ * c₁ * c₁ * c₁ * s)) / ((32 : K) * c₂))]⟩,
       ⟨1, 1, [(((-(v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * s * s + (2 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * s + (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s * s - (v₁ : K) * c₁ * c₁ * c₁ * c₁ * s * s + (4 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * s + (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s * s + (2 : K) * c₁ * c₁ * c₁ * c₁ * s)) / ((32 : K) * c₂))]⟩,
       ⟨1, 2, [(((-(v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s + (2 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s + (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s + (4 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s + (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s + (2 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s)) / ((48 : K) * c₂ * c₂ * c₂))]⟩,
       ⟨1, 1, [(((-(2 : K) * (v₁ : K) * c₁ * c₁ * s - (2 : K) * c₁ * c₁ * s)) / ((3 : K)))]⟩,
       ⟨1, 1, [(((-(v₁ : K) * c₁ * c₁ * s + (2 : K) * (v₁ : K) * c₁ * c₁ + (v₂ : K) * c₁ * c₁ * s + (2 : K) * c₁ * c₁)) / ((12 : K) * c₂))]⟩,
       ⟨1, -1, [(((-(3 : K) * c₂ * c₂)) / ((2 : K) * c₁))]⟩,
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
       ⟨1, 1, [((((v₁ : K) * c₁ * c₁ * s - (2 : K) * (v₁ : K) * c₁ * c₁ - (v₂ : K) * c₁ * c₁ * s - (2 : K) * c₁ * c₁)) / ((8 : K) * c₂))]⟩,
       ⟨1, 1, [((((9 : K) * (v₁ : K) * c₁ * s - (2 : K) * (v₁ : K) * c₁ - (v₂ : K) * c₁ * s + (8 : K) * c₁ * s - (2 : K) * c₁)) / ((8 : K)))]⟩,
       ⟨1, 2, [((((9 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * s * s - (20 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * s + (4 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ - (10 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * s * s + (4 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * s + (8 : K) * (v₁ : K) * c₁ * c₁ * c₁ * s * s - (36 : K) * (v₁ : K) * c₁ * c₁ * c₁ * s + (8 : K) * (v₁ : K) * c₁ * c₁ * c₁ + (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * s * s - (8 : K) * (v₂ : K) * c₁ * c₁ * c₁ * s * s + (4 : K) * (v₂ : K) * c₁ * c₁ * c₁ * s - (16 : K) * c₁ * c₁ * c₁ * s + (4 : K) * c₁ * c₁ * c₁)) / ((96 : K) * c₂))]⟩,
       ⟨1, 1, [(((-(2 : K) * c₁ * c₁)) / ((3 : K) * c₂ * c₂))]⟩,
       ⟨1, 1, [(((-(2 : K) * c₁)) / ((3 : K) * c₂))]⟩,
       ⟨1, 0, [(((c₁ * c₁)) / ((4 : K) * c₂ * c₂))]⟩,
       ⟨1, 0, [(((-c₁ * c₁ * c₁)) / ((6 : K) * c₂ * c₂ * c₂))]⟩,
       ⟨1, 0, [(((-(5 : K) * c₁ * c₁)) / ((12 : K) * c₂ * c₂))]⟩,
       ⟨1, 1, [(((c₁ * c₁ * c₁ * c₁)) / ((6 : K) * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 2, [((((v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s - (2 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s - (2 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / ((72 : K) * c₂ * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 2, [(((-(v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s + (2 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s + (2 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / ((48 : K) * c₂ * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 2, [(((-(v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s + (2 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s + (2 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / ((72 : K) * c₂ * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 2, [((((v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s - (2 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s - (2 : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / ((72 : K) * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 2, [((((v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s - (2 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s - (2 : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / ((72 : K) * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 0, [(((3 : K)) / ((2 : K)))]⟩,
       ⟨1, 0, [(1 : K)]⟩,
       ⟨1, 0, [(((-c₂)) / (c₁))]⟩,
       ⟨1, 0, [(((2 : K)) / ((3 : K)))]⟩,
       ⟨1, 0, [(1 : K)]⟩,
       ⟨1, 0, [(((-c₁)) / (c₂))]⟩,
       ⟨⟨1, 1, [((((2 : K) * (v₁ : K) * c₁ * s + (2 : K) * c₁ * s)) / ((3 : K)))]⟩, ⟨1, 1, [(((-(2 : K) * (v₁ : K) * c₁ * c₁ * s - (2 : K) * c₁ * c₁ * s)) / ((3 : K)))]⟩, ⟨1, 1, [((((v₁ : K) * c₁ * s - (2 : K) * (v₁ : K) * c₁ - (v₂ : K) * c₁ * s - (2 : K) * c₁)) / ((12 : K) * c₂))]⟩, ⟨1, 1, [(((-(v₁ : K) * c₁ * c₁ * s + (2 : K) * (v₁ : K) * c₁ * c₁ + (v₂ : K) * c₁ * c₁ * s + (2 : K) * c₁ * c₁)) / ((12 : K) * c₂))]⟩⟩,
       ⟨⟨1, 0, [(((3 : K)) / ((2 : K)))]⟩, ⟨1, -1, [((((9 : K) * c₂)) / ((4 : K)))]⟩, ⟨1, 1, [(((-(2 : K) * c₁)) / ((3 : K) * c₂ * c₂))]⟩, ⟨1, 0, [(((-c₁)) / (c₂))]⟩⟩,
       ⟨⟨1, 0, [(1 : K)]⟩, ⟨1, 0, [(((-(3 : K) * c₁)) / ((8 : K)))]⟩, ⟨1, 0, [(((2 : K)) / ((3 : K) * c₂))]⟩, ⟨1, 0, [(((-c₁)) / ((4 : K) * c₂))]⟩⟩⟩ := by
  dsimp (config := { zeta := true, beta := true, iota := true, proj := true }) only [B1StepStgCond]
  try generalize h__d6 : (((9 : K) * s * (v₁ : K)) - (s * (v₂ : K)) + ((8 : K) * s) - ((2 : K) * (v₁ : K)) - (2 : K)) = d__6 at *
  try generalize h__d4 : (((6 : K) * s * (v₁ : K)) - ((12 : K) * s * (v₃ : K)) + ((6 : K) * s) - (v₃ : K)) = d__4 at *
  try generalize h__d7 : ((s * (v₁ : K)) - (s * (v₂ : K)) - ((2 : K) * (v₁ : K)) - (2 : K)) = d__7 at *
  try generalize h__d5 : (((9 : K) * s) - (2 : K)) = d__5 at *
  try generalize h__d2 : ((v₁ : K) - (v₂ : K)) = d__2 at *
  try generalize h__d1 : ((v₁ : K) + (1 : K)) = d__1 at *
  refine ⟨⟨by omega, by omega, by omega, by omega, by omega, by omega,
      by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
      by omega, by omega, by omega, by omega⟩,
     ⟨by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (hc1) hs_nz4) (mul_ne_zero ((by norm_num : (8 : K) ≠ 0)) hc2))⟩, by b1_jp,
      (by b1_om), by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero ((by norm_num : (-2 : K) ≠ 0)) hc1) (mul_ne_zero (mul_ne_zero ((by norm_num : (3 : K) ≠ 0)) hc2) hc2))⟩, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-1 : K) ≠ 0)) hv_nz1) hs) hc1) hc1) hc1) hc1) hs_nz4) (mul_ne_zero ((by norm_num : (32 : K) ≠ 0)) hc2))⟩, by b1_jp,
      (by b1_om), by b1_jp⟩,
     ⟨⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-1 : K) ≠ 0)) hv_nz1) hs) hc1) hc1) hc1) hc1) hc1) hs_nz4) (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (48 : K) ≠ 0)) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-1 : K) ≠ 0)) hv_nz1) hs) hc1) hc1) hc1) hc1) hc1) hs_nz4) (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (48 : K) ≠ 0)) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-1 : K) ≠ 0)) hv_nz1) hs) hc1) hc1) hc1) hc1) hc1) hs_nz4) (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (48 : K) ≠ 0)) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-1 : K) ≠ 0)) hv_nz1) hs) hc1) hc1) hc1) hs_nz4) (mul_ne_zero ((by norm_num : (12 : K) ≠ 0)) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-1 : K) ≠ 0)) hv_nz1) hs) hc1) hc1) hc1) hs_nz4) (mul_ne_zero ((by norm_num : (12 : K) ≠ 0)) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      by b1_jp,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (hc1) hc1) (mul_ne_zero (mul_ne_zero ((by norm_num : (4 : K) ≠ 0)) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩⟩,
     ⟨by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev⟩,
     ⟨by b1_jp, ⟨by b1_om, by b1_om, by b1_om, by b1_zto, by b1_nz_goal (div_ne_zero (mul_ne_zero (hc1) hs_nz3) ((by norm_num : (8 : K) ≠ 0)))⟩, by b1_jp, by b1_jp,
      by b1_jp, (by b1_om), by b1_jp,
      by b1_jp, by b1_jp, ⟨by b1_om, by b1_om, by b1_om, by b1_zto, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-5 : K) ≠ 0)) hc1) hc1) (mul_ne_zero (mul_ne_zero ((by norm_num : (12 : K) ≠ 0)) hc2) hc2))⟩, by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_zto, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (6 : K) ≠ 0)) hc2) hc2) hc2) hc2))⟩, by b1_jp,
      (by b1_om), by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-1 : K) ≠ 0)) hc1) hc1) hc1) hc1) hc1) hc1) hs_nz4) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (48 : K) ≠ 0)) hc2) hc2) hc2) hc2) hc2))⟩, by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp⟩,
     ⟨⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-1 : K) ≠ 0)) hc1) hc1) hc1) hc1) hc1) hc1) hs_nz4) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (72 : K) ≠ 0)) hc2) hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-1 : K) ≠ 0)) hc1) hc1) hc1) hc1) hc1) hc1) hs_nz4) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (72 : K) ≠ 0)) hc2) hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-1 : K) ≠ 0)) hc1) hc1) hc1) hc1) hc1) hc1) hs_nz4) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (72 : K) ≠ 0)) hc2) hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero ((by norm_num : (3 : K) ≠ 0)) ((by norm_num : (2 : K) ≠ 0))), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (by norm_num : (1 : K) ≠ 0), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero ((by norm_num : (-1 : K) ≠ 0)) hc2) (hc1)), by b1_om, by b1_om, by b1_eq⟩,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp⟩⟩

set_option linter.unusedVariables false in
set_option maxHeartbeats 2400000 in
private theorem c1b_Bp_lt1_R0_cond {K : Type u} [Field K] [CharZero K]
    (v₁ v₂ v₃ : ℤ) {c₁ c₂ s : K}
    (hc1 : c₁ ≠ 0) (hc2 : c₂ ≠ 0) (hs : s ≠ 0)
    (hv2 : 0 ≤ v₂)
    (hd : v₁ + 2 ≤ v₃)
    (hcmp : v₃ - v₁ < v₂ + 2)
    (hneq : v₁ ≠ v₂)
    (hd1 : v₁ ≠ -1)
    (hd2 : v₃ ≠ 0)
    (hv_nz1 : ((v₁ : K) + (1 : K)) ≠ 0)
    (hv_nz2 : ((v₁ : K) - (v₂ : K)) ≠ 0)
    (hv_nz3 : (v₃ : K) ≠ 0)
    (hs_nz1 : (((6 : K) * s * (v₁ : K)) - ((12 : K) * s * (v₃ : K)) + ((6 : K) * s) - (v₃ : K)) ≠ 0)
    (hs_nz2 : (((9 : K) * s) - (2 : K)) ≠ 0)
    (hs_nz3 : (((9 : K) * s * (v₁ : K)) - (s * (v₂ : K)) + ((8 : K) * s) - ((2 : K) * (v₁ : K)) - (2 : K)) ≠ 0)
    (hs_nz4 : ((s * (v₁ : K)) - (s * (v₂ : K)) - ((2 : K) * (v₁ : K)) - (2 : K)) ≠ 0) :
    B1StepStgCond ⟨.XE (.TL), .XR, .XE (.TL), .XL, .XL, .XE (.TR), .XL, .XL, .XR, .XE (.TE 0), .XE (.TE 0), .XL, .XR, .XL, .XL, .XL⟩ (v₁) (v₂) (v₃) (c₁) c₂
      ⟨(-v₁ - 1), 0, (-v₂), (v₁ - v₂)⟩ ⟨(-v₁ - 1), 0, (-v₂), (v₁ - v₂)⟩ ⟨(-v₁ - 1), 0, (-v₂), (v₁ - v₂)⟩
      ⟨⟨4, 1, [(2 : K)]⟩, ⟨4, 1, [(-c₁)]⟩, ⟨4, 0, [(((1 : K)) / (c₂))]⟩, ⟨4, 0, [(((-c₁)) / ((2 : K) * c₂))]⟩⟩
      ⟨⟨4, 1, [(3 : K)]⟩, ⟨4, 1, [(((-(3 : K) * c₁)) / ((2 : K)))]⟩, ⟨4, 0, [(((1 : K)) / (c₂))]⟩, ⟨4, 0, [(((-c₁)) / ((2 : K) * c₂))]⟩⟩
      ⟨⟨4, 1, [(3 : K)]⟩, ⟨4, 1, [(-c₁)]⟩, ⟨4, 0, [(((2 : K)) / (c₂))]⟩, ⟨4, 0, [(((-(2 : K) * c₁)) / ((3 : K) * c₂))]⟩⟩
      ⟨(-2 * v₁ + v₃ - 2), (-v₁ + v₃ - 1), (-v₁ - v₂ + v₃ - 1), (-v₂ + v₃ - 1)⟩ ⟨(-v₃), (v₁ + v₂ - v₃ + 2), (-2 * v₂ - 1), (v₁ - v₂)⟩ ⟨(-v₃), (v₁ - v₃ + 1), (-v₂), (v₁ - v₂)⟩
      ⟨⟨4, 1, [(((-c₁)) / (c₂))]⟩,
       ⟨4, 1, [(((-(3 : K) * c₁)) / ((2 : K) * c₂))]⟩,
       ⟨4, 1, [(((-(2 : K) * c₁)) / (c₂))]⟩,
       ⟨4, 2, [(6 : K)]⟩,
       ⟨4, 1, [(((3 : K)) / (c₂)), (((-(2 : K) * c₁)) / (c₂))]⟩,
       ⟨4, 1, [(((-(4 : K) * c₁)) / ((3 : K) * c₂ * c₂))]⟩,
       ⟨4, 0, [(((-c₁)) / (c₂ * c₂)), ((((2 : K) * c₁ * c₁)) / ((3 : K) * c₂ * c₂))]⟩,
       ⟨4, 0, [(((c₁ * c₁)) / ((3 : K) * c₂ * c₂))]⟩,
       ⟨4, 3, [(((-(9 : K) * c₁)) / (c₂))]⟩,
       ⟨4, 1, [(((-c₁ * c₁ * c₁)) / ((2 : K) * c₂ * c₂ * c₂))]⟩,
       ⟨4, 2, [(((-c₁ * c₁ * c₁)) / (c₂ * c₂))]⟩,
       ⟨4, 3, [((((3 : K) * c₁ * c₁)) / (c₂))]⟩,
       ⟨4, 2, [(((-(9 : K) * c₁ * c₁)) / ((4 : K) * c₂)), (((-(3 : K) * c₁ * c₁ * c₁)) / ((2 : K) * c₂))]⟩,
       ⟨4, 3, [(((-(3 : K) * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂))]⟩,
       ⟨4, 2, [(-(3 : K) * c₁)]⟩,
       ⟨4, 1, [(((-(3 : K) * c₁)) / ((2 : K) * c₂))]⟩,
       ⟨4, -1, [(((-(3 : K) * c₂ * c₂)) / ((4 : K) * c₁)), (((-c₂ * c₂)) / ((2 : K)))]⟩,
       ⟨4, 0, [(((-c₁)) / ((3 : K)))]⟩,
       ⟨4, 0, [(1 : K), (((-(2 : K) * c₁)) / ((3 : K)))]⟩,
       ⟨4, 0, [(1 : K), ((((2 : K) * c₁)) / ((3 : K)))]⟩,
       ⟨4, 0, [(1 : K), (((-(2 : K) * c₁)) / ((3 : K)))]⟩,
       ⟨4, 0, [c₁, (((-(2 : K) * (v₁ : K) * c₁ * c₁)) / ((3 : K))), ((((2 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ - (2 : K) * (v₁ : K) * c₁ * c₁ * c₁)) / ((9 : K))), (((-(4 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ + (12 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ - (8 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁)) / ((81 : K)))]⟩,
       ⟨1, 0, [c₂]⟩,
       ⟨1, 0, [(1 : K)]⟩,
       ⟨4, 0, [c₁, ((((2 : K) * (v₁ : K) * c₁ * c₁)) / ((3 : K))), ((((2 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ - (2 : K) * (v₁ : K) * c₁ * c₁ * c₁)) / ((9 : K))), ((((4 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ - (12 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ + (8 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁)) / ((81 : K)))]⟩,
       ⟨4, 0, [c₂, ((((2 : K) * (v₂ : K) * c₁ * c₂)) / ((3 : K))), ((((2 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₂ - (2 : K) * (v₂ : K) * c₁ * c₁ * c₂)) / ((9 : K))), ((((4 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂ - (12 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂ + (8 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂)) / ((81 : K)))]⟩,
       ⟨1, 0, [(1 : K)]⟩,
       ⟨4, 0, [c₁, (((-(2 : K) * (v₁ : K) * c₁ * c₁)) / ((3 : K))), ((((2 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ - (2 : K) * (v₁ : K) * c₁ * c₁ * c₁)) / ((9 : K))), (((-(4 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ + (12 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ - (8 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁)) / ((81 : K)))]⟩,
       ⟨4, 0, [c₂, (((-(2 : K) * (v₂ : K) * c₁ * c₂)) / ((3 : K))), ((((2 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₂ - (2 : K) * (v₂ : K) * c₁ * c₁ * c₂)) / ((9 : K))), (((-(4 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂ + (12 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂ - (8 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂)) / ((81 : K)))]⟩,
       ⟨4, 0, [(1 : K), (((-(2 : K) * (v₃ : K) * c₁)) / ((3 : K))), ((((2 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ - (2 : K) * (v₃ : K) * c₁ * c₁)) / ((9 : K))), (((-(4 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ + (12 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ - (8 : K) * (v₃ : K) * c₁ * c₁ * c₁)) / ((81 : K)))]⟩,
       ⟨4, 1, [((((3 : K) * c₁)) / (c₂)), (((-(2 : K) * (v₁ : K) * c₁ * c₁ - (2 : K) * c₁ * c₁)) / (c₂)), ((((2 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ + (2 : K) * (v₁ : K) * c₁ * c₁ * c₁)) / ((3 : K) * c₂)), (((-(4 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ + (4 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁)) / ((27 : K) * c₂))]⟩,
       ⟨1, 1, [(3 : K)]⟩,
       ⟨1, 2, [((((9 : K) * c₁)) / ((2 : K) * c₂))]⟩,
       ⟨4, 1, [(((-(4 : K) * c₁ * c₁)) / ((3 : K) * c₂ * c₂)), (((-(8 : K) * (v₁ : K) * c₁ * c₁ * c₁)) / ((9 : K) * c₂ * c₂)), (((-(8 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ + (8 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁)) / ((27 : K) * c₂ * c₂)), (((-(16 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (48 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (32 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / ((243 : K) * c₂ * c₂))]⟩,
       ⟨4, 1, [(((-(4 : K) * c₁)) / ((3 : K) * c₂)), (((-(8 : K) * (v₂ : K) * c₁ * c₁)) / ((9 : K) * c₂)), (((-(8 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ + (8 : K) * (v₂ : K) * c₁ * c₁ * c₁)) / ((27 : K) * c₂)), (((-(16 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (48 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (32 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁)) / ((243 : K) * c₂))]⟩,
       ⟨4, 0, [(((c₁ * c₁)) / ((3 : K) * c₂ * c₂)), (((-(2 : K) * (v₃ : K) * c₁ * c₁ * c₁)) / ((9 : K) * c₂ * c₂)), ((((2 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ - (2 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁)) / ((27 : K) * c₂ * c₂)), (((-(4 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (12 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (8 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / ((243 : K) * c₂ * c₂))]⟩,
       ⟨4, 0, [(((-c₁ * c₁ * c₁)) / ((3 : K) * c₂ * c₂ * c₂)), ((((2 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (2 : K) * c₁ * c₁ * c₁ * c₁)) / ((9 : K) * c₂ * c₂ * c₂)), (((-(2 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (2 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / ((27 : K) * c₂ * c₂ * c₂)), ((((4 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (4 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / ((243 : K) * c₂ * c₂ * c₂))]⟩,
       ⟨4, 0, [(((-(2 : K) * c₁ * c₁)) / ((3 : K) * c₂ * c₂)), ((((2 : K) * (v₁ : K) * c₁ * c₁ * c₁ + (2 : K) * c₁ * c₁ * c₁)) / ((3 : K) * c₂ * c₂)), (((-(2 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ - (2 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁)) / ((9 : K) * c₂ * c₂)), ((((4 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (4 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / ((81 : K) * c₂ * c₂))]⟩,
       ⟨4, 1, [((((4 : K) * c₁ * c₁ * c₁ * c₁)) / ((9 : K) * c₂ * c₂ * c₂ * c₂)), (((-(8 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (16 : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / ((27 : K) * c₂ * c₂ * c₂ * c₂)), (((-(8 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (40 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (16 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / ((81 : K) * c₂ * c₂ * c₂ * c₂)), (((-(16 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (48 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (256 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (96 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / ((729 : K) * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨4, 2, [((((2 : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / ((3 : K) * c₂ * c₂ * c₂ * c₂ * c₂)), ((((4 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (4 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / ((9 : K) * c₂ * c₂ * c₂ * c₂ * c₂)), ((((4 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (8 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (4 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (4 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (4 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / ((27 : K) * c₂ * c₂ * c₂ * c₂ * c₂)), ((((8 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (24 : K) * (v₁ : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (24 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (24 : K) * (v₁ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (16 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (8 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (24 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (16 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / ((243 : K) * c₂ * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨4, 2, [(((-(4 : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / ((3 : K) * c₂ * c₂ * c₂ * c₂ * c₂)), ((((16 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (24 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / ((9 : K) * c₂ * c₂ * c₂ * c₂ * c₂)), (((-(16 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (16 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (16 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (32 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / ((27 : K) * c₂ * c₂ * c₂ * c₂ * c₂)), ((((32 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (192 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (96 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (416 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (192 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / ((243 : K) * c₂ * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨4, 2, [(((-(2 : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / ((3 : K) * c₂ * c₂ * c₂ * c₂ * c₂)), ((((4 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (8 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / ((9 : K) * c₂ * c₂ * c₂ * c₂ * c₂)), ((((4 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (20 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (8 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / ((27 : K) * c₂ * c₂ * c₂ * c₂ * c₂)), ((((8 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (24 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (128 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (48 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / ((243 : K) * c₂ * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨4, 2, [((((2 : K) * c₁ * c₁ * c₁ * c₁)) / ((3 : K) * c₂ * c₂ * c₂ * c₂)), ((((4 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (4 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / ((9 : K) * c₂ * c₂ * c₂ * c₂)), ((((4 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (8 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (4 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (4 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (4 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / ((27 : K) * c₂ * c₂ * c₂ * c₂)), ((((8 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (24 : K) * (v₂ : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (24 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (24 : K) * (v₂ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (16 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (8 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (24 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (16 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / ((243 : K) * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨4, 2, [((((2 : K) * c₁ * c₁ * c₁ * c₁)) / ((3 : K) * c₂ * c₂ * c₂ * c₂)), ((((4 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (4 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / ((9 : K) * c₂ * c₂ * c₂ * c₂)), ((((4 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (8 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (4 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (4 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (4 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / ((27 : K) * c₂ * c₂ * c₂ * c₂)), ((((8 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (24 : K) * (v₂ : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (24 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (24 : K) * (v₂ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (16 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (8 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (24 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (16 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / ((243 : K) * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨4, 0, [(2 : K), (((-(12 : K) * (v₁ : K) * c₁ + (4 : K) * (v₃ : K) * c₁ - (12 : K) * c₁)) / ((3 : K))), ((((28 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ - (24 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ + (36 : K) * (v₁ : K) * c₁ * c₁ + (8 : K) * (v₂ : K) * c₁ * c₁ + (4 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ - (20 : K) * (v₃ : K) * c₁ * c₁ + (16 : K) * c₁ * c₁)) / ((9 : K))), (((-(120 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ + (168 : K) * (v₁ : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ - (96 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ - (96 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ - (72 : K) * (v₁ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ + (144 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ + (24 : K) * (v₁ : K) * c₁ * c₁ * c₁ + (48 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ - (96 : K) * (v₂ : K) * c₁ * c₁ * c₁ + (8 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ - (48 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ + (40 : K) * (v₃ : K) * c₁ * c₁ * c₁)) / ((81 : K)))]⟩,
       ⟨4, 0, [(1 : K), (((-(4 : K) * (v₁ : K) * c₁ + (2 : K) * (v₃ : K) * c₁ - (4 : K) * c₁)) / ((3 : K))), ((((4 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ - (8 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ + (4 : K) * (v₂ : K) * c₁ * c₁ + (2 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ - (6 : K) * (v₃ : K) * c₁ * c₁)) / ((9 : K))), (((-(8 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ + (24 : K) * (v₁ : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ + (24 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ - (24 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ - (24 : K) * (v₁ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ - (24 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ + (32 : K) * (v₁ : K) * c₁ * c₁ * c₁ + (24 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ - (24 : K) * (v₂ : K) * c₁ * c₁ * c₁ + (4 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ - (12 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ - (16 : K) * (v₃ : K) * c₁ * c₁ * c₁)) / ((81 : K)))]⟩,
       ⟨4, 0, [(((-c₂)) / (c₁)), ((((2 : K) * (v₁ : K) * c₂ - (2 : K) * (v₂ : K) * c₂)) / ((3 : K))), (((-(2 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₂ + (4 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₂ - (2 : K) * (v₁ : K) * c₁ * c₂ - (2 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₂ + (2 : K) * (v₂ : K) * c₁ * c₂)) / ((9 : K))), ((((4 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₂ - (12 : K) * (v₁ : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₂ + (12 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₂ + (12 : K) * (v₁ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₂ - (24 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₂ + (8 : K) * (v₁ : K) * c₁ * c₁ * c₂ - (4 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₂ + (12 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₂ - (8 : K) * (v₂ : K) * c₁ * c₁ * c₂)) / ((81 : K)))]⟩,
       ⟨2, 0, [(((1 : K)) / ((2 : K))), ((((3 : K) * (v₁ : K) * c₁ - (v₃ : K) * c₁ + (3 : K) * c₁)) / ((3 : K)))]⟩,
       ⟨2, 0, [(1 : K), ((((4 : K) * (v₁ : K) * c₁ - (2 : K) * (v₃ : K) * c₁ + (4 : K) * c₁)) / ((3 : K)))]⟩,
       ⟨4, 0, [(((-c₁)) / (c₂)), (((-(2 : K) * (v₁ : K) * c₁ * c₁ + (2 : K) * (v₂ : K) * c₁ * c₁)) / ((3 : K) * c₂)), (((-(2 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ + (4 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ + (2 : K) * (v₁ : K) * c₁ * c₁ * c₁ - (2 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ - (2 : K) * (v₂ : K) * c₁ * c₁ * c₁)) / ((9 : K) * c₂)), (((-(4 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ + (12 : K) * (v₁ : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (12 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ - (12 : K) * (v₁ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (24 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (8 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ + (4 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (12 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (8 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁)) / ((81 : K) * c₂))]⟩,
       ⟨⟨2, 2, [(3 : K), ((6 : K) * (v₁ : K) * c₁ - (2 : K) * (v₃ : K) * c₁ + (6 : K) * c₁)]⟩, ⟨2, 2, [(-(3 : K) * c₁), (-(4 : K) * (v₁ : K) * c₁ * c₁ + (2 : K) * (v₃ : K) * c₁ * c₁ - (4 : K) * c₁ * c₁)]⟩, ⟨2, 1, [(((3 : K)) / ((2 : K) * c₂)), ((((3 : K) * (v₁ : K) * c₁ - (v₃ : K) * c₁ + (2 : K) * c₁)) / (c₂))]⟩, ⟨2, 1, [(((-(3 : K) * c₁)) / ((2 : K) * c₂)), (((-(2 : K) * (v₁ : K) * c₁ * c₁ + (v₃ : K) * c₁ * c₁ - (2 : K) * c₁ * c₁)) / (c₂))]⟩⟩,
       ⟨⟨4, 0, [(2 : K), (((-(12 : K) * (v₁ : K) * c₁ + (4 : K) * (v₃ : K) * c₁ - (12 : K) * c₁)) / ((3 : K))), ((((28 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ - (24 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ + (36 : K) * (v₁ : K) * c₁ * c₁ + (8 : K) * (v₂ : K) * c₁ * c₁ + (4 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ - (20 : K) * (v₃ : K) * c₁ * c₁ + (16 : K) * c₁ * c₁)) / ((9 : K))), (((-(120 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ + (168 : K) * (v₁ : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ - (96 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ - (96 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ - (72 : K) * (v₁ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ + (144 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ + (24 : K) * (v₁ : K) * c₁ * c₁ * c₁ + (48 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ - (96 : K) * (v₂ : K) * c₁ * c₁ * c₁ + (8 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ - (48 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ + (40 : K) * (v₃ : K) * c₁ * c₁ * c₁)) / ((81 : K)))]⟩, ⟨4, -1, [((((3 : K) * c₂)) / ((2 : K))), (-(2 : K) * (v₁ : K) * c₁ * c₂ - (v₂ : K) * c₁ * c₂ + (v₃ : K) * c₁ * c₂ - (2 : K) * c₁ * c₂), ((((2 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₂ + (4 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₂ - (4 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₂ - (2 : K) * (v₁ : K) * c₁ * c₁ * c₂ + (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₂ - (2 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₂ + (7 : K) * (v₂ : K) * c₁ * c₁ * c₂ + (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₂ - (3 : K) * (v₃ : K) * c₁ * c₁ * c₂ - (2 : K) * c₁ * c₁ * c₂)) / ((3 : K))), (((-(4 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₂ - (12 : K) * (v₁ : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂ + (12 : K) * (v₁ : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₂ + (36 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₂ - (12 : K) * (v₁ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂ + (24 : K) * (v₁ : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₂ - (12 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂ - (12 : K) * (v₁ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₂ - (24 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₂ + (64 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₂ - (2 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂ + (6 : K) * (v₂ : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₂ - (30 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂ - (6 : K) * (v₂ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₂ + (36 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₂ - (16 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂ + (2 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₂ - (6 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₂ - (20 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₂ + (24 : K) * c₁ * c₁ * c₁ * c₂)) / ((27 : K)))]⟩, ⟨4, 1, [(((-(4 : K) * c₁)) / ((3 : K) * c₂ * c₂))]⟩, ⟨4, 0, [(((-c₁)) / (c₂)), (((-(2 : K) * (v₁ : K) * c₁ * c₁ + (2 : K) * (v₂ : K) * c₁ * c₁)) / ((3 : K) * c₂)), (((-(2 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ + (4 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ + (2 : K) * (v₁ : K) * c₁ * c₁ * c₁ - (2 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ - (2 : K) * (v₂ : K) * c₁ * c₁ * c₁)) / ((9 : K) * c₂)), (((-(4 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ + (12 : K) * (v₁ : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (12 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ - (12 : K) * (v₁ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (24 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (8 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ + (4 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (12 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (8 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁)) / ((81 : K) * c₂))]⟩⟩,
       ⟨⟨4, 0, [(1 : K), (((-(4 : K) * (v₁ : K) * c₁ + (2 : K) * (v₃ : K) * c₁ - (4 : K) * c₁)) / ((3 : K))), ((((4 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ - (8 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ + (4 : K) * (v₂ : K) * c₁ * c₁ + (2 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ - (6 : K) * (v₃ : K) * c₁ * c₁)) / ((9 : K))), (((-(8 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ + (24 : K) * (v₁ : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ + (24 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ - (24 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ - (24 : K) * (v₁ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ - (24 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ + (32 : K) * (v₁ : K) * c₁ * c₁ * c₁ + (24 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ - (24 : K) * (v₂ : K) * c₁ * c₁ * c₁ + (4 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ - (12 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ - (16 : K) * (v₃ : K) * c₁ * c₁ * c₁)) / ((81 : K)))]⟩, ⟨4, 0, [(((-c₁)) / ((3 : K))), ((((4 : K) * (v₁ : K) * c₁ * c₁ - (2 : K) * (v₃ : K) * c₁ * c₁ + (4 : K) * c₁ * c₁)) / ((9 : K))), (((-(4 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ + (8 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ - (4 : K) * (v₂ : K) * c₁ * c₁ * c₁ - (2 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ + (6 : K) * (v₃ : K) * c₁ * c₁ * c₁)) / ((27 : K))), ((((8 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ - (24 : K) * (v₁ : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ - (24 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ + (24 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (24 : K) * (v₁ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ + (24 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ - (32 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ - (24 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ + (24 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (4 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ + (12 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ + (16 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁)) / ((243 : K)))]⟩, ⟨4, 0, [(((1 : K)) / (c₂)), (((-(2 : K) * (v₁ : K) * c₁ + (2 : K) * (v₂ : K) * c₁ - (2 : K) * c₁)) / ((3 : K) * c₂)), ((((2 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ - (4 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ + (6 : K) * (v₁ : K) * c₁ * c₁ + (2 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ - (6 : K) * (v₂ : K) * c₁ * c₁)) / ((9 : K) * c₂)), (((-(4 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ + (12 : K) * (v₁ : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ - (24 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ - (12 : K) * (v₁ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ + (48 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ - (20 : K) * (v₁ : K) * c₁ * c₁ * c₁ + (4 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ - (24 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ + (20 : K) * (v₂ : K) * c₁ * c₁ * c₁)) / ((81 : K) * c₂))]⟩, ⟨4, 0, [(((-c₁)) / ((3 : K) * c₂)), ((((2 : K) * (v₁ : K) * c₁ * c₁ - (2 : K) * (v₂ : K) * c₁ * c₁)) / ((9 : K) * c₂)), (((-(2 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ + (4 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ - (2 : K) * (v₁ : K) * c₁ * c₁ * c₁ - (2 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ + (2 : K) * (v₂ : K) * c₁ * c₁ * c₁)) / ((27 : K) * c₂)), ((((4 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ - (12 : K) * (v₁ : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (12 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ + (12 : K) * (v₁ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (24 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (8 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ - (4 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (12 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (8 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁)) / ((243 : K) * c₂))]⟩⟩⟩ := by
  dsimp (config := { zeta := true, beta := true, iota := true, proj := true }) only [B1StepStgCond]
  try generalize h__d6 : (((9 : K) * s * (v₁ : K)) - (s * (v₂ : K)) + ((8 : K) * s) - ((2 : K) * (v₁ : K)) - (2 : K)) = d__6 at *
  try generalize h__d4 : (((6 : K) * s * (v₁ : K)) - ((12 : K) * s * (v₃ : K)) + ((6 : K) * s) - (v₃ : K)) = d__4 at *
  try generalize h__d7 : ((s * (v₁ : K)) - (s * (v₂ : K)) - ((2 : K) * (v₁ : K)) - (2 : K)) = d__7 at *
  try generalize h__d5 : (((9 : K) * s) - (2 : K)) = d__5 at *
  try generalize h__d2 : ((v₁ : K) - (v₂ : K)) = d__2 at *
  try generalize h__d1 : ((v₁ : K) + (1 : K)) = d__1 at *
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
     ⟨⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-3 : K) ≠ 0)) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-3 : K) ≠ 0)) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-3 : K) ≠ 0)) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero ((by norm_num : (-9 : K) ≠ 0)) hc1) (hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero ((by norm_num : (-9 : K) ≠ 0)) hc1) (hc2)), by b1_om, by b1_om, by b1_eq⟩,
      by b1_jp,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (hc1) hc1) (mul_ne_zero (mul_ne_zero ((by norm_num : (3 : K) ≠ 0)) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩⟩,
     ⟨by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev⟩,
     ⟨by b1_jp, (by b1_om), by b1_jp, by b1_jp,
      by b1_jp, (by b1_om), by b1_jp,
      by b1_jp, by b1_jp, ⟨by b1_om, by b1_om, by b1_om, by b1_zto, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-2 : K) ≠ 0)) hc1) hc1) (mul_ne_zero (mul_ne_zero ((by norm_num : (3 : K) ≠ 0)) hc2) hc2))⟩, by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_zto, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (4 : K) ≠ 0)) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (9 : K) ≠ 0)) hc2) hc2) hc2) hc2))⟩, by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp⟩,
     ⟨⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-2 : K) ≠ 0)) hc1) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (3 : K) ≠ 0)) hc2) hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-2 : K) ≠ 0)) hc1) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (3 : K) ≠ 0)) hc2) hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-2 : K) ≠ 0)) hc1) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (3 : K) ≠ 0)) hc2) hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (by norm_num : (2 : K) ≠ 0), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (by norm_num : (1 : K) ≠ 0), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero ((by norm_num : (-1 : K) ≠ 0)) hc2) (hc1)), by b1_om, by b1_om, by b1_eq⟩,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp⟩⟩

set_option linter.unusedVariables false in
set_option maxHeartbeats 2400000 in
private theorem c1b_Bp_lt1_R1_cond {K : Type u} [Field K] [CharZero K]
    (v₁ v₂ v₃ : ℤ) {c₁ c₂ s : K}
    (hc1 : c₁ ≠ 0) (hc2 : c₂ ≠ 0) (hs : s ≠ 0)
    (hv2 : 0 ≤ v₂)
    (hd : v₁ + 2 ≤ v₃)
    (hcmp : v₃ - v₁ < v₂ + 2)
    (hneq : v₁ ≠ v₂)
    (hd1 : v₁ ≠ -1)
    (hd2 : v₃ ≠ 0)
    (hv_nz1 : ((v₁ : K) + (1 : K)) ≠ 0)
    (hv_nz2 : ((v₁ : K) - (v₂ : K)) ≠ 0)
    (hv_nz3 : (v₃ : K) ≠ 0)
    (hs_nz1 : (((6 : K) * s * (v₁ : K)) - ((12 : K) * s * (v₃ : K)) + ((6 : K) * s) - (v₃ : K)) ≠ 0)
    (hs_nz2 : (((9 : K) * s) - (2 : K)) ≠ 0)
    (hs_nz3 : (((9 : K) * s * (v₁ : K)) - (s * (v₂ : K)) + ((8 : K) * s) - ((2 : K) * (v₁ : K)) - (2 : K)) ≠ 0)
    (hs_nz4 : ((s * (v₁ : K)) - (s * (v₂ : K)) - ((2 : K) * (v₁ : K)) - (2 : K)) ≠ 0) :
    B1StepStgCond ⟨.XE (.TL), .XR, .XE (.TL), .XL, .XL, .XE (.TR), .XL, .XL, .XR, .XE (.TE 0), .XE (.TE 0), .XL, .XE (.TE 0), .XL, .XL, .XL⟩ (v₁) (v₂) (v₃) (c₁) c₂
      ⟨(-v₁ - 1), 0, (-v₂), (v₁ - v₂)⟩ ⟨(-v₁ - 1), 0, (-v₂), (v₁ - v₂)⟩ ⟨(-v₃), (v₁ - v₃ + 1), (-v₂), (v₁ - v₂)⟩
      ⟨⟨4, 1, [(1 : K)]⟩, ⟨4, 1, [(((-c₁)) / ((3 : K)))]⟩, ⟨4, 0, [(((2 : K)) / (c₂))]⟩, ⟨4, 0, [(((-(2 : K) * c₁)) / ((3 : K) * c₂))]⟩⟩
      ⟨⟨4, 1, [(1 : K)]⟩, ⟨4, 1, [(((-c₁)) / ((4 : K)))]⟩, ⟨4, 0, [(((3 : K)) / (c₂))]⟩, ⟨4, 0, [(((-(3 : K) * c₁)) / ((4 : K) * c₂))]⟩⟩
      ⟨⟨4, 0, [(1 : K), (((-(4 : K) * (v₁ : K) * c₁ + (2 : K) * (v₃ : K) * c₁ - (4 : K) * c₁)) / ((3 : K))), ((((4 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ - (8 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ + (4 : K) * (v₂ : K) * c₁ * c₁ + (2 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ - (6 : K) * (v₃ : K) * c₁ * c₁)) / ((9 : K))), (((-(8 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ + (24 : K) * (v₁ : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ + (24 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ - (24 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ - (24 : K) * (v₁ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ - (24 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ + (32 : K) * (v₁ : K) * c₁ * c₁ * c₁ + (24 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ - (24 : K) * (v₂ : K) * c₁ * c₁ * c₁ + (4 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ - (12 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ - (16 : K) * (v₃ : K) * c₁ * c₁ * c₁)) / ((81 : K)))]⟩, ⟨4, 0, [(((-c₁)) / ((3 : K))), ((((4 : K) * (v₁ : K) * c₁ * c₁ - (2 : K) * (v₃ : K) * c₁ * c₁ + (4 : K) * c₁ * c₁)) / ((9 : K))), (((-(4 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ + (8 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ - (4 : K) * (v₂ : K) * c₁ * c₁ * c₁ - (2 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ + (6 : K) * (v₃ : K) * c₁ * c₁ * c₁)) / ((27 : K))), ((((8 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ - (24 : K) * (v₁ : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ - (24 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ + (24 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (24 : K) * (v₁ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ + (24 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ - (32 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ - (24 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ + (24 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (4 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ + (12 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ + (16 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁)) / ((243 : K)))]⟩, ⟨4, 0, [(((1 : K)) / (c₂)), (((-(2 : K) * (v₁ : K) * c₁ + (2 : K) * (v₂ : K) * c₁ - (2 : K) * c₁)) / ((3 : K) * c₂)), ((((2 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ - (4 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ + (6 : K) * (v₁ : K) * c₁ * c₁ + (2 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ - (6 : K) * (v₂ : K) * c₁ * c₁)) / ((9 : K) * c₂)), (((-(4 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ + (12 : K) * (v₁ : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ - (24 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ - (12 : K) * (v₁ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ + (48 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ - (20 : K) * (v₁ : K) * c₁ * c₁ * c₁ + (4 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ - (24 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ + (20 : K) * (v₂ : K) * c₁ * c₁ * c₁)) / ((81 : K) * c₂))]⟩, ⟨4, 0, [(((-c₁)) / ((3 : K) * c₂)), ((((2 : K) * (v₁ : K) * c₁ * c₁ - (2 : K) * (v₂ : K) * c₁ * c₁)) / ((9 : K) * c₂)), (((-(2 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ + (4 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ - (2 : K) * (v₁ : K) * c₁ * c₁ * c₁ - (2 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ + (2 : K) * (v₂ : K) * c₁ * c₁ * c₁)) / ((27 : K) * c₂)), ((((4 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ - (12 : K) * (v₁ : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (12 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ + (12 : K) * (v₁ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (24 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (8 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ - (4 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (12 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (8 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁)) / ((243 : K) * c₂))]⟩⟩
      ⟨(-2 * v₁ + v₃ - 2), (-v₁ + v₃ - 1), (-v₂), (v₁ - v₂)⟩ ⟨(-v₃), (v₁ + v₂ - v₃ + 2), (-2 * v₂ - 1), (v₁ - v₂)⟩ ⟨(-v₃), (v₁ - v₃ + 1), (-v₂), (v₁ - v₂)⟩
      ⟨⟨4, 1, [(((-(2 : K) * c₁)) / ((3 : K) * c₂))]⟩,
       ⟨4, 1, [(((-(3 : K) * c₁)) / ((4 : K) * c₂))]⟩,
       ⟨4, 0, [(((-c₁)) / ((3 : K) * c₂)), ((((6 : K) * (v₁ : K) * c₁ * c₁ - (2 : K) * (v₂ : K) * c₁ * c₁ - (2 : K) * (v₃ : K) * c₁ * c₁ + (4 : K) * c₁ * c₁)) / ((9 : K) * c₂)), (((-(14 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ + (12 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ + (12 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ - (10 : K) * (v₁ : K) * c₁ * c₁ * c₁ - (2 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ - (4 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ + (6 : K) * (v₂ : K) * c₁ * c₁ * c₁ - (2 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ + (6 : K) * (v₃ : K) * c₁ * c₁ * c₁)) / ((27 : K) * c₂)), ((((60 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ - (84 : K) * (v₁ : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (84 : K) * (v₁ : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ + (36 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ + (36 : K) * (v₁ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (72 : K) * (v₁ : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ - (48 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (36 : K) * (v₁ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ - (24 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ - (4 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (12 : K) * (v₂ : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ + (12 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (12 : K) * (v₂ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ + (24 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ - (8 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (4 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ + (12 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ + (16 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁)) / ((243 : K) * c₂))]⟩,
       ⟨4, 2, [(1 : K)]⟩,
       ⟨4, 0, [(((2 : K)) / (c₂)), (((-(8 : K) * (v₁ : K) * c₁ + (4 : K) * (v₃ : K) * c₁ - (11 : K) * c₁)) / ((3 : K) * c₂)), ((((8 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ - (16 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ + (12 : K) * (v₁ : K) * c₁ * c₁ + (8 : K) * (v₂ : K) * c₁ * c₁ + (4 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ - (18 : K) * (v₃ : K) * c₁ * c₁ + (12 : K) * c₁ * c₁)) / ((9 : K) * c₂)), (((-(16 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ + (48 : K) * (v₁ : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ + (12 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ - (48 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ - (48 : K) * (v₁ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ + (24 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ + (64 : K) * (v₁ : K) * c₁ * c₁ * c₁ + (48 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ - (84 : K) * (v₂ : K) * c₁ * c₁ * c₁ + (8 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ - (42 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ + (22 : K) * (v₃ : K) * c₁ * c₁ * c₁)) / ((81 : K) * c₂))]⟩,
       ⟨4, 1, [(((-c₁)) / (c₂ * c₂)), ((((2 : K) * (v₁ : K) * c₁ * c₁ - (2 : K) * (v₂ : K) * c₁ * c₁)) / ((3 : K) * c₂ * c₂)), (((-(2 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ + (4 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ - (2 : K) * (v₁ : K) * c₁ * c₁ * c₁ - (2 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ + (2 : K) * (v₂ : K) * c₁ * c₁ * c₁)) / ((9 : K) * c₂ * c₂)), ((((4 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ - (12 : K) * (v₁ : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (12 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ + (12 : K) * (v₁ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (24 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (8 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ - (4 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (12 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (8 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁)) / ((81 : K) * c₂ * c₂))]⟩,
       ⟨4, 0, [(((-(2 : K) * c₁)) / ((3 : K) * c₂ * c₂)), ((((4 : K) * (v₁ : K) * c₁ * c₁ - (4 : K) * (v₂ : K) * c₁ * c₁ + (7 : K) * c₁ * c₁)) / ((9 : K) * c₂ * c₂)), (((-(4 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ + (8 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ - (18 : K) * (v₁ : K) * c₁ * c₁ * c₁ - (4 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ + (18 : K) * (v₂ : K) * c₁ * c₁ * c₁)) / ((27 : K) * c₂ * c₂)), ((((8 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ - (24 : K) * (v₁ : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (66 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ + (24 : K) * (v₁ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (132 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (58 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ - (8 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (66 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (58 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁)) / ((243 : K) * c₂ * c₂))]⟩,
       ⟨4, 0, [(((c₁ * c₁)) / ((4 : K) * c₂ * c₂)), (((-(v₁ : K) * c₁ * c₁ * c₁ + (v₂ : K) * c₁ * c₁ * c₁)) / ((6 : K) * c₂ * c₂)), ((((v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ - (2 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (v₁ : K) * c₁ * c₁ * c₁ * c₁ + (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (v₂ : K) * c₁ * c₁ * c₁ * c₁)) / ((18 : K) * c₂ * c₂)), (((-(v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (3 : K) * (v₁ : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (3 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (3 : K) * (v₁ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (6 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (2 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (3 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (2 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / ((81 : K) * c₂ * c₂))]⟩,
       ⟨4, 2, [(((-(2 : K) * c₁)) / ((3 : K) * c₂)), ((((8 : K) * (v₁ : K) * c₁ * c₁ - (4 : K) * (v₃ : K) * c₁ * c₁ + (8 : K) * c₁ * c₁)) / ((9 : K) * c₂)), (((-(8 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ + (16 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ - (8 : K) * (v₂ : K) * c₁ * c₁ * c₁ - (4 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ + (12 : K) * (v₃ : K) * c₁ * c₁ * c₁)) / ((27 : K) * c₂)), ((((16 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ - (48 : K) * (v₁ : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ - (48 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ + (48 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (48 : K) * (v₁ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ + (48 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ - (64 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ - (48 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ + (48 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (8 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ + (24 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ + (32 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁)) / ((243 : K) * c₂))]⟩,
       ⟨4, 0, [(((-c₁ * c₁ * c₁)) / ((6 : K) * c₂ * c₂ * c₂)), ((((3 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ - (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (v₃ : K) * c₁ * c₁ * c₁ * c₁ + (2 : K) * c₁ * c₁ * c₁ * c₁)) / ((9 : K) * c₂ * c₂ * c₂)), (((-(7 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (6 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (6 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (5 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (2 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (3 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (3 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / ((27 : K) * c₂ * c₂ * c₂)), ((((30 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (42 : K) * (v₁ : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (42 : K) * (v₁ : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (18 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (18 : K) * (v₁ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (36 : K) * (v₁ : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (24 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (18 : K) * (v₁ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (12 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (2 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (6 : K) * (v₂ : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (6 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (6 : K) * (v₂ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (12 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (4 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (2 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (6 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (8 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / ((243 : K) * c₂ * c₂ * c₂))]⟩,
       ⟨4, 2, [(((-c₁ * c₁ * c₁)) / ((12 : K) * c₂ * c₂)), ((((v₁ : K) * c₁ * c₁ * c₁ * c₁ - (v₂ : K) * c₁ * c₁ * c₁ * c₁)) / ((18 : K) * c₂ * c₂)), (((-(v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (2 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / ((54 : K) * c₂ * c₂)), ((((v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (3 : K) * (v₁ : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (3 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (3 : K) * (v₁ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (6 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (2 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (3 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (2 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / ((243 : K) * c₂ * c₂))]⟩,
       ⟨4, 2, [(((c₁ * c₁)) / ((4 : K) * c₂)), (((-(2 : K) * (v₁ : K) * c₁ * c₁ * c₁ + (v₃ : K) * c₁ * c₁ * c₁ - (2 : K) * c₁ * c₁ * c₁)) / ((6 : K) * c₂)), ((((2 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ - (4 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ + (2 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ - (3 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁)) / ((18 : K) * c₂)), (((-(2 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (6 : K) * (v₁ : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (6 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (6 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (6 : K) * (v₁ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (6 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (8 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (6 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (6 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (3 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (4 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / ((81 : K) * c₂))]⟩,
       ⟨4, 1, [(((-c₁ * c₁)) / ((6 : K) * c₂)), ((((8 : K) * (v₁ : K) * c₁ * c₁ * c₁ - (4 : K) * (v₃ : K) * c₁ * c₁ * c₁ + (5 : K) * c₁ * c₁ * c₁)) / ((36 : K) * c₂)), (((-(4 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ + (8 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ + (6 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ - (4 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (2 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ + (3 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ + (6 : K) * c₁ * c₁ * c₁ * c₁)) / ((54 : K) * c₂)), ((((8 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (24 : K) * (v₁ : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (42 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (24 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (24 : K) * (v₁ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (60 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (32 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (24 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (6 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (4 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (3 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (43 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / ((486 : K) * c₂))]⟩,
       ⟨4, 2, [(((-c₁ * c₁ * c₁)) / ((6 : K) * c₂ * c₂ * c₂)), ((((3 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ - (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (v₃ : K) * c₁ * c₁ * c₁ * c₁ + (2 : K) * c₁ * c₁ * c₁ * c₁)) / ((9 : K) * c₂ * c₂ * c₂)), (((-(7 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (6 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (6 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (5 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (2 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (3 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (3 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / ((27 : K) * c₂ * c₂ * c₂)), ((((30 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (42 : K) * (v₁ : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (42 : K) * (v₁ : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (18 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (18 : K) * (v₁ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (36 : K) * (v₁ : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (24 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (18 : K) * (v₁ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (12 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (2 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (6 : K) * (v₂ : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (6 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (6 : K) * (v₂ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (12 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (4 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (2 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (6 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (8 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / ((243 : K) * c₂ * c₂ * c₂))]⟩,
       ⟨4, 2, [(((-c₁)) / ((3 : K)))]⟩,
       ⟨4, 0, [(((-(2 : K) * c₁)) / ((3 : K) * c₂)), ((((8 : K) * (v₁ : K) * c₁ * c₁ - (4 : K) * (v₃ : K) * c₁ * c₁ + (8 : K) * c₁ * c₁)) / ((9 : K) * c₂)), (((-(8 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ + (16 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ - (8 : K) * (v₂ : K) * c₁ * c₁ * c₁ - (4 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ + (12 : K) * (v₃ : K) * c₁ * c₁ * c₁)) / ((27 : K) * c₂)), ((((16 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ - (48 : K) * (v₁ : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ - (48 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ + (48 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (48 : K) * (v₁ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ + (48 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ - (64 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ - (48 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ + (48 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (8 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ + (24 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ + (32 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁)) / ((243 : K) * c₂))]⟩,
       ⟨4, -1, [(((-c₂ * c₂)) / (c₁)), (((-(4 : K) * (v₁ : K) * c₂ * c₂ + (4 : K) * (v₂ : K) * c₂ * c₂ - (3 : K) * c₂ * c₂)) / ((6 : K))), (((-(2 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₂ * c₂ + (4 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₂ * c₂ - (v₁ : K) * c₁ * c₂ * c₂ - (2 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₂ * c₂ + (v₂ : K) * c₁ * c₂ * c₂)) / ((9 : K))), (((-(4 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₂ * c₂ + (12 : K) * (v₁ : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₂ * c₂ + (3 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₂ * c₂ - (12 : K) * (v₁ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₂ * c₂ - (6 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₂ * c₂ + (v₁ : K) * c₁ * c₁ * c₂ * c₂ + (4 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₂ * c₂ + (3 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₂ * c₂ - (v₂ : K) * c₁ * c₁ * c₂ * c₂)) / ((81 : K)))]⟩,
       ⟨4, 0, [(((-(3 : K) * c₁)) / ((8 : K)))]⟩,
       ⟨4, 0, [(1 : K), (((-c₁)) / ((2 : K)))]⟩,
       ⟨4, 0, [(1 : K), ((c₁) / ((2 : K)))]⟩,
       ⟨4, 0, [(1 : K), (((-(7 : K) * c₁)) / ((6 : K)))]⟩,
       ⟨4, 0, [c₁, (((-(v₁ : K) * c₁ * c₁)) / ((2 : K))), ((((v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ - (v₁ : K) * c₁ * c₁ * c₁)) / ((8 : K))), (((-(v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ + (3 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ - (2 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁)) / ((48 : K)))]⟩,
       ⟨4, 0, [c₂, (((-(v₂ : K) * c₁ * c₂)) / ((2 : K))), ((((v₂ : K) * (v₂ : K) * c₁ * c₁ * c₂ - (v₂ : K) * c₁ * c₁ * c₂)) / ((8 : K))), (((-(v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂ + (3 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂ - (2 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂)) / ((48 : K)))]⟩,
       ⟨1, 0, [(1 : K)]⟩,
       ⟨4, 0, [c₁, ((((v₁ : K) * c₁ * c₁)) / ((2 : K))), ((((v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ - (v₁ : K) * c₁ * c₁ * c₁)) / ((8 : K))), ((((v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ - (3 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ + (2 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁)) / ((48 : K)))]⟩,
       ⟨4, 0, [c₂, ((((v₂ : K) * c₁ * c₂)) / ((2 : K))), ((((v₂ : K) * (v₂ : K) * c₁ * c₁ * c₂ - (v₂ : K) * c₁ * c₁ * c₂)) / ((8 : K))), ((((v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂ - (3 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂ + (2 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂)) / ((48 : K)))]⟩,
       ⟨1, 0, [(1 : K)]⟩,
       ⟨4, 0, [c₁, (((-(7 : K) * (v₁ : K) * c₁ * c₁)) / ((6 : K))), ((((49 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ - (49 : K) * (v₁ : K) * c₁ * c₁ * c₁)) / ((72 : K))), (((-(343 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ + (1029 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ - (686 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁)) / ((1296 : K)))]⟩,
       ⟨4, 0, [c₂, (((-(7 : K) * (v₂ : K) * c₁ * c₂)) / ((6 : K))), ((((49 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₂ - (49 : K) * (v₂ : K) * c₁ * c₁ * c₂)) / ((72 : K))), (((-(343 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂ + (1029 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂ - (686 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂)) / ((1296 : K)))]⟩,
       ⟨4, 0, [(1 : K), (((-(7 : K) * (v₃ : K) * c₁)) / ((6 : K))), ((((49 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ - (49 : K) * (v₃ : K) * c₁ * c₁)) / ((72 : K))), (((-(343 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ + (1029 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ - (686 : K) * (v₃ : K) * c₁ * c₁ * c₁)) / ((1296 : K)))]⟩,
       ⟨4, 0, [((((2 : K) * c₁)) / (c₂)), (((-(11 : K) * (v₁ : K) * c₁ * c₁ + (4 : K) * (v₃ : K) * c₁ * c₁ - (11 : K) * c₁ * c₁)) / ((3 : K) * c₂)), ((((89 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ - (88 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ + (105 : K) * (v₁ : K) * c₁ * c₁ * c₁ + (32 : K) * (v₂ : K) * c₁ * c₁ * c₁ + (16 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ - (72 : K) * (v₃ : K) * c₁ * c₁ * c₁ + (48 : K) * c₁ * c₁ * c₁)) / ((36 : K) * c₂)), (((-(659 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ + (1068 : K) * (v₁ : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ - (336 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ - (672 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (528 : K) * (v₁ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ + (732 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ + (323 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ + (384 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ - (672 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (64 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ - (336 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ + (176 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁)) / ((648 : K) * c₂))]⟩,
       ⟨4, 0, [(2 : K), (((-(8 : K) * (v₁ : K) * c₁ - (3 : K) * (v₂ : K) * c₁ + (4 : K) * (v₃ : K) * c₁ - (11 : K) * c₁)) / ((3 : K))), ((((32 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ + (48 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ - (64 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ + (48 : K) * (v₁ : K) * c₁ * c₁ + (9 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ - (24 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ + (89 : K) * (v₂ : K) * c₁ * c₁ + (16 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ - (72 : K) * (v₃ : K) * c₁ * c₁ + (48 : K) * c₁ * c₁)) / ((36 : K))), (((-(128 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ - (288 : K) * (v₁ : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ + (384 : K) * (v₁ : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ + (96 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ - (216 : K) * (v₁ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ + (576 : K) * (v₁ : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ - (600 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ - (384 : K) * (v₁ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ + (192 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ + (512 : K) * (v₁ : K) * c₁ * c₁ * c₁ - (27 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ + (108 : K) * (v₂ : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ - (504 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ - (144 : K) * (v₂ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ + (924 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ - (861 : K) * (v₂ : K) * c₁ * c₁ * c₁ + (64 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ - (336 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ + (176 : K) * (v₃ : K) * c₁ * c₁ * c₁)) / ((648 : K)))]⟩,
       ⟨4, 0, [((((4 : K) * c₁)) / ((3 : K) * c₂)), (((-(32 : K) * (v₁ : K) * c₁ * c₁ - (6 : K) * (v₂ : K) * c₁ * c₁ + (16 : K) * (v₃ : K) * c₁ * c₁ - (38 : K) * c₁ * c₁)) / ((9 : K) * c₂)), ((((192 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ + (96 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ - (256 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ + (352 : K) * (v₁ : K) * c₁ * c₁ * c₁ + (9 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ - (48 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ + (169 : K) * (v₂ : K) * c₁ * c₁ * c₁ + (64 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ - (272 : K) * (v₃ : K) * c₁ * c₁ * c₁ + (224 : K) * c₁ * c₁ * c₁)) / ((54 : K) * c₂)), (((-(1792 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ - (1728 : K) * (v₁ : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (4608 : K) * (v₁ : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ - (2496 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ - (432 : K) * (v₁ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (2304 : K) * (v₁ : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ - (5040 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (3072 : K) * (v₁ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ + (6912 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ - (1280 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ - (27 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (216 : K) * (v₂ : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ - (1008 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (576 : K) * (v₂ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ + (3768 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ - (4437 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (512 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ - (2880 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ + (3808 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ - (1152 : K) * c₁ * c₁ * c₁ * c₁)) / ((972 : K) * c₂))]⟩,
       ⟨4, 1, [(((-c₁ * c₁)) / (c₂ * c₂)), ((((v₁ : K) * c₁ * c₁ * c₁ - (4 : K) * (v₂ : K) * c₁ * c₁ * c₁)) / ((6 : K) * c₂ * c₂)), (((-(v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ + (8 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (7 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ - (16 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (16 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁)) / ((72 : K) * c₂ * c₂)), ((((v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (12 : K) * (v₁ : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (21 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (48 : K) * (v₁ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (132 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (74 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (64 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (192 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (128 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / ((1296 : K) * c₂ * c₂))]⟩,
       ⟨4, 1, [(((-c₁)) / (c₂)), ((((4 : K) * (v₁ : K) * c₁ * c₁ - (7 : K) * (v₂ : K) * c₁ * c₁)) / ((6 : K) * c₂)), (((-(16 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ + (56 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ - (16 : K) * (v₁ : K) * c₁ * c₁ * c₁ - (49 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ + (25 : K) * (v₂ : K) * c₁ * c₁ * c₁)) / ((72 : K) * c₂)), ((((64 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ - (336 : K) * (v₁ : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (192 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ + (588 : K) * (v₁ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (636 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (128 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ - (343 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (525 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (182 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁)) / ((1296 : K) * c₂))]⟩,
       ⟨4, 0, [(((c₁ * c₁)) / ((4 : K) * c₂ * c₂)), (((-(4 : K) * (v₁ : K) * c₁ * c₁ * c₁ + (4 : K) * (v₂ : K) * c₁ * c₁ * c₁ - (7 : K) * (v₃ : K) * c₁ * c₁ * c₁)) / ((24 : K) * c₂ * c₂)), ((((16 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ - (32 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (56 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ + (16 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ + (16 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (56 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ - (16 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (49 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ - (49 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁)) / ((288 : K) * c₂ * c₂)), (((-(64 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (192 : K) * (v₁ : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (336 : K) * (v₁ : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (192 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (192 : K) * (v₁ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (672 : K) * (v₁ : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (384 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (588 : K) * (v₁ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (252 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (128 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (64 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (336 : K) * (v₂ : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (192 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (588 : K) * (v₂ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (252 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (128 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (343 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (1029 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (686 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / ((5184 : K) * c₂ * c₂))]⟩,
       ⟨4, 0, [(((-c₁ * c₁ * c₁)) / ((6 : K) * c₂ * c₂ * c₂)), ((((8 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ - (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (7 : K) * c₁ * c₁ * c₁ * c₁)) / ((36 : K) * c₂ * c₂ * c₂)), (((-(64 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (16 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (144 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (95 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / ((432 : K) * c₂ * c₂ * c₂)), ((((512 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (192 : K) * (v₁ : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (2112 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (24 : K) * (v₁ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (2376 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (928 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (264 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (1271 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / ((7776 : K) * c₂ * c₂ * c₂))]⟩,
       ⟨4, 0, [(((-(5 : K) * c₁ * c₁)) / ((12 : K) * c₂ * c₂)), ((((19 : K) * (v₁ : K) * c₁ * c₁ * c₁ - (5 : K) * (v₂ : K) * c₁ * c₁ * c₁ + (14 : K) * c₁ * c₁ * c₁)) / ((18 : K) * c₂ * c₂)), (((-(115 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ + (76 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (115 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ - (10 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (66 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁)) / ((108 : K) * c₂ * c₂)), ((((1307 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (1380 : K) * (v₁ : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (1380 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (456 : K) * (v₁ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (1836 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (73 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (40 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (456 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (416 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / ((1944 : K) * c₂ * c₂))]⟩,
       ⟨4, 1, [(((c₁ * c₁ * c₁ * c₁)) / ((4 : K) * c₂ * c₂ * c₂ * c₂)), (((-(19 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (8 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (14 : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / ((24 : K) * c₂ * c₂ * c₂ * c₂)), ((((789 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (912 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (635 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (192 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (620 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / ((864 : K) * c₂ * c₂ * c₂ * c₂)), (((-(3331 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (6312 : K) * (v₁ : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (2055 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (3648 : K) * (v₁ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (5128 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (218 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (512 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (2272 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (900 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / ((5184 : K) * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨4, 1, [(((c₁ * c₁ * c₁ * c₁ * c₁)) / ((6 : K) * c₂ * c₂ * c₂ * c₂ * c₂)), (((-(13 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (8 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (3 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (8 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / ((36 : K) * c₂ * c₂ * c₂ * c₂ * c₂)), ((((137 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (208 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (78 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (103 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (64 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (48 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (128 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (9 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (15 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / ((432 : K) * c₂ * c₂ * c₂ * c₂ * c₂)), (((-(1333 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (3288 : K) * (v₁ : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (1233 : K) * (v₁ : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (1113 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (2496 : K) * (v₁ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (1872 : K) * (v₁ : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (2856 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (351 : K) * (v₁ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (360 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (242 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (512 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (576 : K) * (v₂ : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (1536 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (216 : K) * (v₂ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (360 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (640 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (27 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (81 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (234 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / ((7776 : K) * c₂ * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨4, 1, [(((-c₁ * c₁ * c₁ * c₁ * c₁)) / ((6 : K) * c₂ * c₂ * c₂ * c₂ * c₂)), ((((48 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (14 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (10 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (37 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / ((36 : K) * c₂ * c₂ * c₂ * c₂ * c₂)), (((-(778 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (510 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (318 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (999 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (71 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (86 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (359 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (23 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (221 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (310 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / ((216 : K) * c₂ * c₂ * c₂ * c₂ * c₂)), ((((20616 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (22065 : K) * (v₁ : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (12729 : K) * (v₁ : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (31017 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (7065 : K) * (v₁ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (8010 : K) * (v₁ : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (25212 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (2097 : K) * (v₁ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (13842 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (14232 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (643 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (1077 : K) * (v₂ : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (4344 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (561 : K) * (v₂ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (4980 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (7265 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (95 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (1404 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (3589 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (1872 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / ((3888 : K) * c₂ * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨2, 1, [(((-c₁ * c₁ * c₁ * c₁ * c₁)) / ((6 : K) * c₂ * c₂ * c₂ * c₂ * c₂)), ((((27 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (8 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (4 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (22 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / ((36 : K) * c₂ * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨4, 1, [(((c₁ * c₁ * c₁ * c₁)) / ((6 : K) * c₂ * c₂ * c₂ * c₂)), (((-(16 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (11 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (3 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (8 : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / ((36 : K) * c₂ * c₂ * c₂ * c₂)), ((((224 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (352 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (96 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (160 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (121 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (66 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (185 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (9 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (15 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / ((432 : K) * c₂ * c₂ * c₂ * c₂)), (((-(2944 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (7392 : K) * (v₁ : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (2016 : K) * (v₁ : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (2688 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (5808 : K) * (v₁ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (3168 : K) * (v₁ : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (6096 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (432 : K) * (v₁ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (144 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (512 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (1331 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (1089 : K) * (v₂ : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (3201 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (297 : K) * (v₂ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (576 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (910 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (27 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (81 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (234 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / ((7776 : K) * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨4, 1, [(((c₁ * c₁ * c₁ * c₁)) / ((6 : K) * c₂ * c₂ * c₂ * c₂)), (((-(16 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (11 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (3 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (8 : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / ((36 : K) * c₂ * c₂ * c₂ * c₂)), ((((224 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (352 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (96 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (160 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (121 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (66 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (185 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (9 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (15 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / ((432 : K) * c₂ * c₂ * c₂ * c₂)), (((-(2944 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (7392 : K) * (v₁ : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (2016 : K) * (v₁ : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (2688 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (5808 : K) * (v₁ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (3168 : K) * (v₁ : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (6096 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (432 : K) * (v₁ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (144 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (512 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (1331 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (1089 : K) * (v₂ : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (3201 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (297 : K) * (v₂ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (576 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (910 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (27 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (81 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (234 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / ((7776 : K) * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨4, 0, [(1 : K), (((-(35 : K) * (v₁ : K) * c₁ + (6 : K) * (v₂ : K) * c₁ + (13 : K) * (v₃ : K) * c₁ - (29 : K) * c₁)) / ((6 : K))), ((((509 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ - (96 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ - (586 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ + (581 : K) * (v₁ : K) * c₁ * c₁ - (18 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ + (48 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ - (30 : K) * (v₂ : K) * c₁ * c₁ + (115 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ - (423 : K) * (v₃ : K) * c₁ * c₁ + (156 : K) * c₁ * c₁)) / ((72 : K))), (((-(5663 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ + (576 : K) * (v₁ : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ + (11265 : K) * (v₁ : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ - (3312 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ + (432 : K) * (v₁ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ - (1152 : K) * (v₁ : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ - (3240 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ - (6729 : K) * (v₁ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ + (6336 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ + (767 : K) * (v₁ : K) * c₁ * c₁ * c₁ + (54 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ - (216 : K) * (v₂ : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ + (1008 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ + (288 : K) * (v₂ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ + (1260 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ - (1710 : K) * (v₂ : K) * c₁ * c₁ * c₁ + (901 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ - (3738 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ - (499 : K) * (v₃ : K) * c₁ * c₁ * c₁)) / ((1296 : K)))]⟩,
       ⟨2, 0, [(1 : K), (((-(14 : K) * (v₁ : K) * c₁ + (7 : K) * (v₃ : K) * c₁ - (14 : K) * c₁)) / ((6 : K)))]⟩,
       ⟨4, 0, [(((-c₂)) / (c₁)), ((((v₁ : K) * c₂ - (v₂ : K) * c₂)) / ((2 : K))), (((-(v₁ : K) * (v₁ : K) * c₁ * c₂ + (2 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₂ - (v₁ : K) * c₁ * c₂ - (v₂ : K) * (v₂ : K) * c₁ * c₂ + (v₂ : K) * c₁ * c₂)) / ((8 : K))), ((((v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₂ - (3 : K) * (v₁ : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₂ + (3 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₂ + (3 : K) * (v₁ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₂ - (6 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₂ + (2 : K) * (v₁ : K) * c₁ * c₁ * c₂ - (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₂ + (3 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₂ - (2 : K) * (v₂ : K) * c₁ * c₁ * c₂)) / ((48 : K)))]⟩,
       ⟨2, 0, [(1 : K), ((((35 : K) * (v₁ : K) * c₁ - (6 : K) * (v₂ : K) * c₁ - (13 : K) * (v₃ : K) * c₁ + (29 : K) * c₁)) / ((6 : K)))]⟩,
       ⟨2, 0, [(1 : K), ((((14 : K) * (v₁ : K) * c₁ - (7 : K) * (v₃ : K) * c₁ + (14 : K) * c₁)) / ((6 : K)))]⟩,
       ⟨4, 0, [(((-c₁)) / (c₂)), (((-(v₁ : K) * c₁ * c₁ + (v₂ : K) * c₁ * c₁)) / ((2 : K) * c₂)), (((-(v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ + (2 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ + (v₁ : K) * c₁ * c₁ * c₁ - (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ - (v₂ : K) * c₁ * c₁ * c₁)) / ((8 : K) * c₂)), (((-(v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ + (3 : K) * (v₁ : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (3 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ - (3 : K) * (v₁ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (6 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (2 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ + (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (3 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (2 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁)) / ((48 : K) * c₂))]⟩,
       ⟨⟨2, 2, [(1 : K), ((((35 : K) * (v₁ : K) * c₁ - (6 : K) * (v₂ : K) * c₁ - (13 : K) * (v₃ : K) * c₁ + (29 : K) * c₁)) / ((6 : K)))]⟩, ⟨2, 2, [(((-c₁)) / ((3 : K))), (((-(14 : K) * (v₁ : K) * c₁ * c₁ + (7 : K) * (v₃ : K) * c₁ * c₁ - (14 : K) * c₁ * c₁)) / ((18 : K)))]⟩, ⟨2, 0, [(((2 : K)) / (c₂)), ((((9 : K) * (v₁ : K) * c₁ - (2 : K) * (v₂ : K) * c₁ - (3 : K) * (v₃ : K) * c₁ + (6 : K) * c₁)) / (c₂))]⟩, ⟨2, 0, [(((-(2 : K) * c₁)) / ((3 : K) * c₂)), (((-(2 : K) * (v₁ : K) * c₁ * c₁ + (v₃ : K) * c₁ * c₁ - (2 : K) * c₁ * c₁)) / ((3 : K) * c₂))]⟩⟩,
       ⟨⟨4, 0, [(1 : K), (((-(35 : K) * (v₁ : K) * c₁ + (6 : K) * (v₂ : K) * c₁ + (13 : K) * (v₃ : K) * c₁ - (29 : K) * c₁)) / ((6 : K))), ((((509 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ - (96 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ - (586 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ + (581 : K) * (v₁ : K) * c₁ * c₁ - (18 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ + (48 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ - (30 : K) * (v₂ : K) * c₁ * c₁ + (115 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ - (423 : K) * (v₃ : K) * c₁ * c₁ + (156 : K) * c₁ * c₁)) / ((72 : K))), (((-(5663 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ + (576 : K) * (v₁ : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ + (11265 : K) * (v₁ : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ - (3312 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ + (432 : K) * (v₁ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ - (1152 : K) * (v₁ : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ - (3240 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ - (6729 : K) * (v₁ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ + (6336 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ + (767 : K) * (v₁ : K) * c₁ * c₁ * c₁ + (54 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ - (216 : K) * (v₂ : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ + (1008 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ + (288 : K) * (v₂ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ + (1260 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ - (1710 : K) * (v₂ : K) * c₁ * c₁ * c₁ + (901 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ - (3738 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ - (499 : K) * (v₃ : K) * c₁ * c₁ * c₁)) / ((1296 : K)))]⟩, ⟨4, -1, [c₂, (((-(28 : K) * (v₁ : K) * c₁ * c₂ - (v₂ : K) * c₁ * c₂ + (13 : K) * (v₃ : K) * c₁ * c₂ - (26 : K) * c₁ * c₂)) / ((6 : K))), ((((68 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₂ + (380 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₂ - (404 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₂ - (18 : K) * (v₁ : K) * c₁ * c₁ * c₂ - (53 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₂ - (134 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₂ + (395 : K) * (v₂ : K) * c₁ * c₁ * c₂ + (115 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₂ - (345 : K) * (v₃ : K) * c₁ * c₁ * c₂ - (18 : K) * c₁ * c₁ * c₂)) / ((72 : K))), ((((224 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₂ - (1986 : K) * (v₁ : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂ + (870 : K) * (v₁ : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₂ + (7338 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₂ - (3810 : K) * (v₁ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂ + (8340 : K) * (v₁ : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₂ - (6150 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂ - (4314 : K) * (v₁ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₂ - (7158 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₂ + (7750 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₂ + (971 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂ + (687 : K) * (v₂ : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₂ - (3177 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂ - (2127 : K) * (v₂ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₂ + (9912 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₂ - (3734 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂ + (901 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₂ - (2703 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₂ - (4306 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₂ + (1404 : K) * c₁ * c₁ * c₁ * c₂)) / ((1296 : K)))]⟩, ⟨4, 1, [(((-c₁)) / (c₂ * c₂)), ((((2 : K) * (v₁ : K) * c₁ * c₁ - (2 : K) * (v₂ : K) * c₁ * c₁)) / ((3 : K) * c₂ * c₂)), (((-(2 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ + (4 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ - (2 : K) * (v₁ : K) * c₁ * c₁ * c₁ - (2 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ + (2 : K) * (v₂ : K) * c₁ * c₁ * c₁)) / ((9 : K) * c₂ * c₂)), ((((4 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ - (12 : K) * (v₁ : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (12 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ + (12 : K) * (v₁ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (24 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (8 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ - (4 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (12 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (8 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁)) / ((81 : K) * c₂ * c₂))]⟩, ⟨4, 0, [(((-c₁)) / (c₂)), (((-(v₁ : K) * c₁ * c₁ + (v₂ : K) * c₁ * c₁)) / ((2 : K) * c₂)), (((-(v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ + (2 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ + (v₁ : K) * c₁ * c₁ * c₁ - (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ - (v₂ : K) * c₁ * c₁ * c₁)) / ((8 : K) * c₂)), (((-(v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ + (3 : K) * (v₁ : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (3 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ - (3 : K) * (v₁ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (6 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (2 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ + (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (3 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (2 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁)) / ((48 : K) * c₂))]⟩⟩,
       ⟨⟨1, 0, [(1 : K)]⟩, ⟨1, 0, [(((-(3 : K) * c₁)) / ((8 : K)))]⟩, ⟨1, 0, [(((2 : K)) / ((3 : K) * c₂))]⟩, ⟨1, 0, [(((-c₁)) / ((4 : K) * c₂))]⟩⟩⟩ := by
  dsimp (config := { zeta := true, beta := true, iota := true, proj := true }) only [B1StepStgCond]
  try generalize h__d6 : (((9 : K) * s * (v₁ : K)) - (s * (v₂ : K)) + ((8 : K) * s) - ((2 : K) * (v₁ : K)) - (2 : K)) = d__6 at *
  try generalize h__d4 : (((6 : K) * s * (v₁ : K)) - ((12 : K) * s * (v₃ : K)) + ((6 : K) * s) - (v₃ : K)) = d__4 at *
  try generalize h__d7 : ((s * (v₁ : K)) - (s * (v₂ : K)) - ((2 : K) * (v₁ : K)) - (2 : K)) = d__7 at *
  try generalize h__d5 : (((9 : K) * s) - (2 : K)) = d__5 at *
  try generalize h__d2 : ((v₁ : K) - (v₂ : K)) = d__2 at *
  try generalize h__d1 : ((v₁ : K) + (1 : K)) = d__1 at *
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
     ⟨by b1_jp, (by b1_om), by b1_jp, by b1_jp,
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
set_option maxHeartbeats 2400000 in
private theorem c1b_Bp_lt1_R2_cond {K : Type u} [Field K] [CharZero K]
    (v₁ v₂ v₃ : ℤ) {c₁ c₂ s : K}
    (hc1 : c₁ ≠ 0) (hc2 : c₂ ≠ 0) (hs : s ≠ 0)
    (hv2 : 0 ≤ v₂)
    (hd : v₁ + 2 ≤ v₃)
    (hcmp : v₃ - v₁ < v₂ + 2)
    (hneq : v₁ ≠ v₂)
    (hd1 : v₁ ≠ -1)
    (hd2 : v₃ ≠ 0)
    (hv_nz1 : ((v₁ : K) + (1 : K)) ≠ 0)
    (hv_nz2 : ((v₁ : K) - (v₂ : K)) ≠ 0)
    (hv_nz3 : (v₃ : K) ≠ 0)
    (hs_nz1 : (((6 : K) * s * (v₁ : K)) - ((12 : K) * s * (v₃ : K)) + ((6 : K) * s) - (v₃ : K)) ≠ 0)
    (hs_nz2 : (((9 : K) * s) - (2 : K)) ≠ 0)
    (hs_nz3 : (((9 : K) * s * (v₁ : K)) - (s * (v₂ : K)) + ((8 : K) * s) - ((2 : K) * (v₁ : K)) - (2 : K)) ≠ 0)
    (hs_nz4 : ((s * (v₁ : K)) - (s * (v₂ : K)) - ((2 : K) * (v₁ : K)) - (2 : K)) ≠ 0) :
    B1StepStgCond ⟨.XE (.TL), .XR, .XE (.TL), .XL, .XL, .XE (.TR), .XL, .XL, .XR, .XR, .XE (.TE 2), .XL, .XR, .XL, .XL, .XL⟩ (v₁) (v₂) (v₃) (c₁) c₂
      ⟨(-v₁ - 1), 0, (-v₂), (v₁ - v₂)⟩ ⟨(-v₃), (v₁ + v₂ - v₃ + 2), (-2 * v₂ - 1), (v₁ - v₂)⟩ ⟨(-v₃), (v₁ + v₂ - v₃ + 2), (-2 * v₂ - 1), (v₁ - v₂)⟩
      ⟨⟨4, 1, [s]⟩, ⟨3, 1, [(((-c₁ * s)) / ((2 : K)))]⟩, ⟨4, 0, [(((1 : K)) / (c₂))]⟩, ⟨4, 0, [(((-c₁)) / ((2 : K) * c₂))]⟩⟩
      ⟨⟨4, 0, [(1 : K), (((-(35 : K) * (v₁ : K) * c₁ + (6 : K) * (v₂ : K) * c₁ + (13 : K) * (v₃ : K) * c₁ - (29 : K) * c₁)) / ((6 : K))), ((((509 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ - (96 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ - (586 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ + (581 : K) * (v₁ : K) * c₁ * c₁ - (18 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ + (48 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ - (30 : K) * (v₂ : K) * c₁ * c₁ + (115 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ - (423 : K) * (v₃ : K) * c₁ * c₁ + (156 : K) * c₁ * c₁)) / ((72 : K))), (((-(5663 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ + (576 : K) * (v₁ : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ + (11265 : K) * (v₁ : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ - (3312 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ + (432 : K) * (v₁ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ - (1152 : K) * (v₁ : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ - (3240 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ - (6729 : K) * (v₁ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ + (6336 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ + (767 : K) * (v₁ : K) * c₁ * c₁ * c₁ + (54 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ - (216 : K) * (v₂ : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ + (1008 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ + (288 : K) * (v₂ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ + (1260 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ - (1710 : K) * (v₂ : K) * c₁ * c₁ * c₁ + (901 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ - (3738 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ - (499 : K) * (v₃ : K) * c₁ * c₁ * c₁)) / ((1296 : K)))]⟩, ⟨4, -1, [c₂, (((-(28 : K) * (v₁ : K) * c₁ * c₂ - (v₂ : K) * c₁ * c₂ + (13 : K) * (v₃ : K) * c₁ * c₂ - (26 : K) * c₁ * c₂)) / ((6 : K))), ((((68 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₂ + (380 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₂ - (404 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₂ - (18 : K) * (v₁ : K) * c₁ * c₁ * c₂ - (53 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₂ - (134 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₂ + (395 : K) * (v₂ : K) * c₁ * c₁ * c₂ + (115 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₂ - (345 : K) * (v₃ : K) * c₁ * c₁ * c₂ - (18 : K) * c₁ * c₁ * c₂)) / ((72 : K))), ((((224 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₂ - (1986 : K) * (v₁ : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂ + (870 : K) * (v₁ : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₂ + (7338 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₂ - (3810 : K) * (v₁ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂ + (8340 : K) * (v₁ : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₂ - (6150 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂ - (4314 : K) * (v₁ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₂ - (7158 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₂ + (7750 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₂ + (971 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂ + (687 : K) * (v₂ : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₂ - (3177 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂ - (2127 : K) * (v₂ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₂ + (9912 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₂ - (3734 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂ + (901 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₂ - (2703 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₂ - (4306 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₂ + (1404 : K) * c₁ * c₁ * c₁ * c₂)) / ((1296 : K)))]⟩, ⟨4, 1, [(((-c₁)) / (c₂ * c₂)), ((((2 : K) * (v₁ : K) * c₁ * c₁ - (2 : K) * (v₂ : K) * c₁ * c₁)) / ((3 : K) * c₂ * c₂)), (((-(2 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ + (4 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ - (2 : K) * (v₁ : K) * c₁ * c₁ * c₁ - (2 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ + (2 : K) * (v₂ : K) * c₁ * c₁ * c₁)) / ((9 : K) * c₂ * c₂)), ((((4 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ - (12 : K) * (v₁ : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (12 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ + (12 : K) * (v₁ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (24 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (8 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ - (4 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (12 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (8 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁)) / ((81 : K) * c₂ * c₂))]⟩, ⟨4, 0, [(((-c₁)) / (c₂)), (((-(v₁ : K) * c₁ * c₁ + (v₂ : K) * c₁ * c₁)) / ((2 : K) * c₂)), (((-(v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ + (2 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ + (v₁ : K) * c₁ * c₁ * c₁ - (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ - (v₂ : K) * c₁ * c₁ * c₁)) / ((8 : K) * c₂)), (((-(v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ + (3 : K) * (v₁ : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (3 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ - (3 : K) * (v₁ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (6 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (2 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ + (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (3 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (2 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁)) / ((48 : K) * c₂))]⟩⟩
      ⟨⟨4, 0, [(2 : K), (((-(12 : K) * (v₁ : K) * c₁ + (4 : K) * (v₃ : K) * c₁ - (12 : K) * c₁)) / ((3 : K))), ((((28 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ - (24 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ + (36 : K) * (v₁ : K) * c₁ * c₁ + (8 : K) * (v₂ : K) * c₁ * c₁ + (4 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ - (20 : K) * (v₃ : K) * c₁ * c₁ + (16 : K) * c₁ * c₁)) / ((9 : K))), (((-(120 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ + (168 : K) * (v₁ : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ - (96 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ - (96 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ - (72 : K) * (v₁ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ + (144 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ + (24 : K) * (v₁ : K) * c₁ * c₁ * c₁ + (48 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ - (96 : K) * (v₂ : K) * c₁ * c₁ * c₁ + (8 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ - (48 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ + (40 : K) * (v₃ : K) * c₁ * c₁ * c₁)) / ((81 : K)))]⟩, ⟨4, -1, [((((3 : K) * c₂)) / ((2 : K))), (-(2 : K) * (v₁ : K) * c₁ * c₂ - (v₂ : K) * c₁ * c₂ + (v₃ : K) * c₁ * c₂ - (2 : K) * c₁ * c₂), ((((2 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₂ + (4 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₂ - (4 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₂ - (2 : K) * (v₁ : K) * c₁ * c₁ * c₂ + (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₂ - (2 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₂ + (7 : K) * (v₂ : K) * c₁ * c₁ * c₂ + (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₂ - (3 : K) * (v₃ : K) * c₁ * c₁ * c₂ - (2 : K) * c₁ * c₁ * c₂)) / ((3 : K))), (((-(4 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₂ - (12 : K) * (v₁ : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂ + (12 : K) * (v₁ : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₂ + (36 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₂ - (12 : K) * (v₁ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂ + (24 : K) * (v₁ : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₂ - (12 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂ - (12 : K) * (v₁ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₂ - (24 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₂ + (64 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₂ - (2 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂ + (6 : K) * (v₂ : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₂ - (30 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂ - (6 : K) * (v₂ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₂ + (36 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₂ - (16 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂ + (2 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₂ - (6 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₂ - (20 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₂ + (24 : K) * c₁ * c₁ * c₁ * c₂)) / ((27 : K)))]⟩, ⟨4, 1, [(((-(4 : K) * c₁)) / ((3 : K) * c₂ * c₂))]⟩, ⟨4, 0, [(((-c₁)) / (c₂)), (((-(2 : K) * (v₁ : K) * c₁ * c₁ + (2 : K) * (v₂ : K) * c₁ * c₁)) / ((3 : K) * c₂)), (((-(2 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ + (4 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ + (2 : K) * (v₁ : K) * c₁ * c₁ * c₁ - (2 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ - (2 : K) * (v₂ : K) * c₁ * c₁ * c₁)) / ((9 : K) * c₂)), (((-(4 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ + (12 : K) * (v₁ : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (12 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ - (12 : K) * (v₁ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (24 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (8 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ + (4 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (12 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (8 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁)) / ((81 : K) * c₂))]⟩⟩
      ⟨(-v₁ + v₂), (v₂ + 1), 1, (v₁ + 1)⟩ ⟨(-v₂ - v₃ - 1), (v₁ + v₂ - v₃ + 2), (-3 * v₂ - 2), (v₁ - v₂)⟩ ⟨(-v₂ - v₃ - 1), (v₁ - v₃ + 1), (-2 * v₂ - 1), (v₁ - v₂)⟩
      ⟨⟨4, 1, [(((-c₁ * s)) / ((2 : K) * c₂))]⟩,
       ⟨4, 0, [(((-c₁)) / (c₂)), ((((32 : K) * (v₁ : K) * c₁ * c₁ - (3 : K) * (v₂ : K) * c₁ * c₁ - (13 : K) * (v₃ : K) * c₁ * c₁ + (29 : K) * c₁ * c₁)) / ((6 : K) * c₂)), (((-(308 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ - (132 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ + (508 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ - (398 : K) * (v₁ : K) * c₁ * c₁ * c₁ + (45 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ + (30 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ - (153 : K) * (v₂ : K) * c₁ * c₁ * c₁ - (115 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ + (423 : K) * (v₃ : K) * c₁ * c₁ * c₁ - (156 : K) * c₁ * c₁ * c₁)) / ((72 : K) * c₂)), ((((2000 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ + (2898 : K) * (v₁ : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (6342 : K) * (v₁ : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ - (1998 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ + (54 : K) * (v₁ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (3852 : K) * (v₁ : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ + (8118 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (5694 : K) * (v₁ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ - (2178 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ - (3008 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ - (351 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (297 : K) * (v₂ : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ - (576 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (747 : K) * (v₂ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ - (5418 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ + (3951 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (901 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ + (3738 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ + (499 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁)) / ((1296 : K) * c₂))]⟩,
       ⟨4, 0, [(((-(2 : K) * c₁)) / (c₂)), ((((8 : K) * (v₁ : K) * c₁ * c₁ + (4 : K) * (v₂ : K) * c₁ * c₁ - (4 : K) * (v₃ : K) * c₁ * c₁ + (12 : K) * c₁ * c₁)) / ((3 : K) * c₂)), (((-(8 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ - (16 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ + (16 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ - (8 : K) * (v₁ : K) * c₁ * c₁ * c₁ - (4 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ + (8 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ - (36 : K) * (v₂ : K) * c₁ * c₁ * c₁ - (4 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ + (20 : K) * (v₃ : K) * c₁ * c₁ * c₁ - (16 : K) * c₁ * c₁ * c₁)) / ((9 : K) * c₂)), ((((16 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ + (48 : K) * (v₁ : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (48 : K) * (v₁ : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ - (96 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ + (48 : K) * (v₁ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (96 : K) * (v₁ : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ + (144 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (48 : K) * (v₁ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ - (208 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ + (8 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (24 : K) * (v₂ : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ + (144 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (24 : K) * (v₂ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ - (192 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ + (280 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (8 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ + (48 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ - (40 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁)) / ((81 : K) * c₂))]⟩,
       ⟨2, 1, [s, (((-(35 : K) * (v₁ : K) * c₁ * s + (6 : K) * (v₂ : K) * c₁ * s + (13 : K) * (v₃ : K) * c₁ * s - (29 : K) * c₁ * s)) / ((6 : K)))]⟩,
       ⟨2, 0, [(((2 : K)) / (c₂)), (((-(24 : K) * (v₁ : K) * c₁ + (8 : K) * (v₃ : K) * c₁ - (9 : K) * c₁ * s - (24 : K) * c₁)) / ((6 : K) * c₂))]⟩,
       ⟨4, 2, [(((c₁ * c₁ * s)) / (c₂ * c₂ * c₂))]⟩,
       ⟨4, 1, [((((2 : K) * c₁ * c₁)) / ((3 : K) * c₂ * c₂ * c₂)), (((-c₁ * c₁ * c₁ * s)) / ((2 : K) * c₂ * c₂ * c₂))]⟩,
       ⟨4, 0, [(((c₁ * c₁)) / (c₂ * c₂)), ((((7 : K) * (v₁ : K) * c₁ * c₁ * c₁ - (7 : K) * (v₂ : K) * c₁ * c₁ * c₁)) / ((6 : K) * c₂ * c₂)), ((((49 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ - (98 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (25 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ + (49 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (25 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁)) / ((72 : K) * c₂ * c₂)), ((((343 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (1029 : K) * (v₁ : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (525 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (1029 : K) * (v₁ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (1050 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (182 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (343 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (525 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (182 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / ((1296 : K) * c₂ * c₂))]⟩,
       ⟨4, 1, [(((-c₁ * s)) / (c₂)), ((((47 : K) * (v₁ : K) * c₁ * c₁ * s - (6 : K) * (v₂ : K) * c₁ * c₁ * s - (17 : K) * (v₃ : K) * c₁ * c₁ * s + (41 : K) * c₁ * c₁ * s)) / ((6 : K) * c₂)), (((-(1461 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * s + (240 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * s + (1274 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * s - (2261 : K) * (v₁ : K) * c₁ * c₁ * c₁ * s + (18 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * s - (96 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * s + (142 : K) * (v₂ : K) * c₁ * c₁ * c₁ * s - (235 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * s + (1047 : K) * (v₃ : K) * c₁ * c₁ * c₁ * s - (916 : K) * c₁ * c₁ * c₁ * s)) / ((72 : K) * c₂)), ((((36707 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * s - (6048 : K) * (v₁ : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s - (54261 : K) * (v₁ : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s + (68184 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * s - (1080 : K) * (v₁ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s + (5760 : K) * (v₁ : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s + (240 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s + (23901 : K) * (v₁ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s - (73152 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s + (44821 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * s - (54 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s + (432 : K) * (v₂ : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s - (2232 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s - (1152 : K) * (v₂ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s + (636 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s + (3030 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s - (2969 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s + (17850 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s - (26377 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s + (11184 : K) * c₁ * c₁ * c₁ * c₁ * s)) / ((1296 : K) * c₂))]⟩,
       ⟨2, 0, [(((-c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂)), ((((5 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ + (7 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (4 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ + (12 : K) * c₁ * c₁ * c₁ * c₁)) / ((6 : K) * c₂ * c₂ * c₂))]⟩,
       ⟨2, 1, [(((-c₁ * c₁ * c₁ * s)) / ((2 : K) * c₂ * c₂)), ((((28 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * s + (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s - (13 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s + (29 : K) * c₁ * c₁ * c₁ * c₁ * s)) / ((12 : K) * c₂ * c₂))]⟩,
       ⟨4, 0, [(((-(3 : K) * c₁ * s)) / ((2 : K))), ((((40 : K) * (v₁ : K) * c₁ * c₁ * s + (v₂ : K) * c₁ * c₁ * s - (17 : K) * (v₃ : K) * c₁ * c₁ * s + (37 : K) * c₁ * c₁ * s)) / ((4 : K))), (((-(852 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * s - (404 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * s + (1036 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * s - (1342 : K) * (v₁ : K) * c₁ * c₁ * c₁ * s + (53 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * s + (142 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * s - (449 : K) * (v₂ : K) * c₁ * c₁ * c₁ * s - (235 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * s + (911 : K) * (v₃ : K) * c₁ * c₁ * c₁ * s - (588 : K) * c₁ * c₁ * c₁ * s)) / ((48 : K))), ((((12592 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * s + (16002 : K) * (v₁ : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s - (30006 : K) * (v₁ : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s + (13506 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * s + (1902 : K) * (v₁ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s - (18012 : K) * (v₁ : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s + (36726 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s + (18966 : K) * (v₁ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s - (37458 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s + (2384 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * s - (971 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s - (51 : K) * (v₂ : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s + (1524 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s + (3783 : K) * (v₂ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s - (20922 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s + (20039 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s - (2969 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s + (15030 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s - (13813 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s + (192 : K) * c₁ * c₁ * c₁ * c₁ * s)) / ((864 : K)))]⟩,
       ⟨4, -1, [c₁, (((-(80 : K) * (v₁ : K) * c₁ * c₁ - (2 : K) * (v₂ : K) * c₁ * c₁ + (34 : K) * (v₃ : K) * c₁ * c₁ + (9 : K) * c₁ * c₁ * s - (76 : K) * c₁ * c₁)) / ((12 : K))), ((((852 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ + (404 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ - (1036 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ - (360 : K) * (v₁ : K) * c₁ * c₁ * c₁ * s + (1422 : K) * (v₁ : K) * c₁ * c₁ * c₁ - (53 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ - (142 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ - (9 : K) * (v₂ : K) * c₁ * c₁ * c₁ * s + (451 : K) * (v₂ : K) * c₁ * c₁ * c₁ + (235 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ + (153 : K) * (v₃ : K) * c₁ * c₁ * c₁ * s - (945 : K) * (v₃ : K) * c₁ * c₁ * c₁ - (333 : K) * c₁ * c₁ * c₁ * s + (670 : K) * c₁ * c₁ * c₁)) / ((72 : K))), (((-(25184 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ - (32004 : K) * (v₁ : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (60012 : K) * (v₁ : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ + (23004 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * s - (32124 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ - (3804 : K) * (v₁ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (36024 : K) * (v₁ : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ + (10908 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s - (75876 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (37932 : K) * (v₁ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ - (27972 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s + (81132 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ + (36234 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * s - (14740 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ + (1942 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (102 : K) * (v₂ : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ - (1431 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s - (2730 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (7566 : K) * (v₂ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ - (3834 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s + (42696 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ + (12123 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s - (42820 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (5938 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ + (6345 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s - (31470 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ - (24597 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s + (33908 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ + (15876 : K) * c₁ * c₁ * c₁ * c₁ * s - (5880 : K) * c₁ * c₁ * c₁ * c₁)) / ((2592 : K)))]⟩,
       ⟨4, 1, [(((-c₁ * c₁ * c₁ * s)) / (c₂ * c₂ * c₂)), ((((40 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * s + (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s - (17 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s + (41 : K) * c₁ * c₁ * c₁ * c₁ * s)) / ((6 : K) * c₂ * c₂ * c₂)), (((-(852 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s - (404 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s + (1036 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s - (1662 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s + (53 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s + (142 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s - (457 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s - (235 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s + (1047 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s - (916 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s)) / ((72 : K) * c₂ * c₂ * c₂)), ((((12592 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s + (16002 : K) * (v₁ : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s - (30006 : K) * (v₁ : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s + (23730 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s + (1902 : K) * (v₁ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s - (18012 : K) * (v₁ : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s + (41574 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s + (18966 : K) * (v₁ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s - (49890 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s + (22328 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s - (971 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s - (51 : K) * (v₂ : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s + (888 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s + (3783 : K) * (v₂ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s - (22626 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s + (25523 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s - (2969 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s + (17850 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s - (26377 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s + (11184 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s)) / ((1296 : K) * c₂ * c₂ * c₂))]⟩,
       ⟨2, 1, [(((-c₁ * s)) / ((2 : K))), ((((35 : K) * (v₁ : K) * c₁ * c₁ * s - (6 : K) * (v₂ : K) * c₁ * c₁ * s - (13 : K) * (v₃ : K) * c₁ * c₁ * s + (29 : K) * c₁ * c₁ * s)) / ((12 : K)))]⟩,
       ⟨2, 0, [(((-c₁)) / (c₂)), ((((6 : K) * (v₁ : K) * c₁ * c₁ - (2 : K) * (v₃ : K) * c₁ * c₁ + (6 : K) * c₁ * c₁)) / ((3 : K) * c₂))]⟩,
       ⟨4, -2, [(((c₂ * c₂ * c₂)) / (s * c₁ * c₁)), ((((3 : K) * c₂ * c₂ * c₂ * s + (2 : K) * c₂ * c₂ * c₂)) / ((4 : K) * c₁ * s)), (((c₂ * c₂ * c₂)) / ((2 : K)))]⟩,
       ⟨4, -1, [((((3 : K) * c₂)) / ((2 : K))), ((((7 : K) * (v₁ : K) * c₁ * c₂ - (7 : K) * (v₂ : K) * c₁ * c₂ + (4 : K) * c₁ * c₂)) / ((4 : K))), ((((49 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₂ - (98 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₂ + (31 : K) * (v₁ : K) * c₁ * c₁ * c₂ + (49 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₂ - (31 : K) * (v₂ : K) * c₁ * c₁ * c₂)) / ((48 : K))), ((((343 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₂ - (1029 : K) * (v₁ : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂ + (63 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₂ + (1029 : K) * (v₁ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂ - (126 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂ - (118 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₂ - (343 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂ + (63 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂ + (118 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂)) / ((864 : K)))]⟩,
       ⟨2, 0, [(1 : K), (((-(3 : K) * c₁ * s)) / ((4 : K)))]⟩,
       ⟨4, 0, [(1 : K), ((((3 : K) * c₁ * s + (2 : K) * c₁)) / ((4 : K))), (((c₁ * c₁ * s)) / ((2 : K)))]⟩,
       ⟨4, 0, [(1 : K), (((-(9 : K) * c₁ * s + (8 : K) * c₁)) / ((12 : K))), (((-c₁ * c₁ * s)) / ((2 : K)))]⟩,
       ⟨2, 0, [c₁, (((-(3 : K) * (v₁ : K) * c₁ * c₁ * s)) / ((4 : K)))]⟩,
       ⟨1, 0, [c₂]⟩,
       ⟨1, 0, [(1 : K)]⟩,
       ⟨4, 0, [c₁, ((((3 : K) * (v₁ : K) * c₁ * c₁ * s + (2 : K) * (v₁ : K) * c₁ * c₁)) / ((4 : K))), ((((9 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * s * s + (12 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * s + (4 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ - (9 : K) * (v₁ : K) * c₁ * c₁ * c₁ * s * s + (4 : K) * (v₁ : K) * c₁ * c₁ * c₁ * s - (4 : K) * (v₁ : K) * c₁ * c₁ * c₁)) / ((32 : K))), ((((27 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * s * s * s + (54 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * s * s + (36 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * s + (8 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ - (81 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * s * s * s - (18 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * s * s - (12 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * s - (24 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ + (54 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * s * s * s - (36 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * s * s - (24 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * s + (16 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁)) / ((384 : K)))]⟩,
       ⟨4, 0, [c₂, ((((3 : K) * (v₂ : K) * c₁ * c₂ * s + (2 : K) * (v₂ : K) * c₁ * c₂)) / ((4 : K))), ((((9 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₂ * s * s + (12 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₂ * s + (4 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₂ - (9 : K) * (v₂ : K) * c₁ * c₁ * c₂ * s * s + (4 : K) * (v₂ : K) * c₁ * c₁ * c₂ * s - (4 : K) * (v₂ : K) * c₁ * c₁ * c₂)) / ((32 : K))), ((((27 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂ * s * s * s + (54 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂ * s * s + (36 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂ * s + (8 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂ - (81 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂ * s * s * s - (18 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂ * s * s - (12 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂ * s - (24 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂ + (54 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂ * s * s * s - (36 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂ * s * s - (24 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂ * s + (16 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂)) / ((384 : K)))]⟩,
       ⟨1, 0, [(1 : K)]⟩,
       ⟨4, 0, [c₁, (((-(9 : K) * (v₁ : K) * c₁ * c₁ * s + (8 : K) * (v₁ : K) * c₁ * c₁)) / ((12 : K))), ((((81 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * s * s - (144 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * s + (64 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ - (81 : K) * (v₁ : K) * c₁ * c₁ * c₁ * s * s - (64 : K) * (v₁ : K) * c₁ * c₁ * c₁)) / ((288 : K))), (((-(729 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * s * s * s + (1944 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * s * s - (1728 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * s + (512 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ + (2187 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * s * s * s - (1944 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * s * s + (1728 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * s - (1536 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ - (1458 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * s * s * s + (1024 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁)) / ((10368 : K)))]⟩,
       ⟨4, 0, [c₂, (((-(9 : K) * (v₂ : K) * c₁ * c₂ * s + (8 : K) * (v₂ : K) * c₁ * c₂)) / ((12 : K))), ((((81 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₂ * s * s - (144 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₂ * s + (64 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₂ - (81 : K) * (v₂ : K) * c₁ * c₁ * c₂ * s * s - (64 : K) * (v₂ : K) * c₁ * c₁ * c₂)) / ((288 : K))), (((-(729 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂ * s * s * s + (1944 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂ * s * s - (1728 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂ * s + (512 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂ + (2187 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂ * s * s * s - (1944 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂ * s * s + (1728 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂ * s - (1536 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂ - (1458 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂ * s * s * s + (1024 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂)) / ((10368 : K)))]⟩,
       ⟨2, 0, [(1 : K), (((-(9 : K) * (v₃ : K) * c₁ * s + (8 : K) * (v₃ : K) * c₁)) / ((12 : K)))]⟩,
       ⟨2, 0, [((((2 : K) * c₁)) / (c₂)), (((-(9 : K) * (v₁ : K) * c₁ * c₁ * s - (24 : K) * (v₁ : K) * c₁ * c₁ + (8 : K) * (v₃ : K) * c₁ * c₁ - (9 : K) * c₁ * c₁ * s - (24 : K) * c₁ * c₁)) / ((6 : K) * c₂))]⟩,
       ⟨1, 0, [(2 : K)]⟩,
       ⟨1, 0, [((((2 : K) * c₁)) / (c₂))]⟩,
       ⟨4, 2, [(((c₁ * c₁ * c₁ * s)) / (c₂ * c₂ * c₂)), ((((3 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * s * s + (2 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * s)) / ((4 : K) * c₂ * c₂ * c₂)), ((((9 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s + (12 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s + (4 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s - (9 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s + (4 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (4 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s)) / ((32 : K) * c₂ * c₂ * c₂)), ((((27 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s + (54 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s + (36 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s + (8 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s - (81 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s - (18 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s - (12 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (24 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s + (54 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s - (36 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s - (24 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s + (16 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s)) / ((384 : K) * c₂ * c₂ * c₂))]⟩,
       ⟨4, 2, [(((c₁ * c₁ * s)) / (c₂ * c₂)), ((((3 : K) * (v₂ : K) * c₁ * c₁ * c₁ * s * s + (2 : K) * (v₂ : K) * c₁ * c₁ * c₁ * s)) / ((4 : K) * c₂ * c₂)), ((((9 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s * s * s + (12 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s * s + (4 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s - (9 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s * s * s + (4 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s * s - (4 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s)) / ((32 : K) * c₂ * c₂)), ((((27 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s + (54 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s + (36 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s + (8 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s - (81 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s - (18 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s - (12 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (24 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s + (54 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s - (36 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s - (24 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s + (16 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s)) / ((384 : K) * c₂ * c₂))]⟩,
       ⟨2, 0, [(((c₁ * c₁)) / (c₂ * c₂)), ((((14 : K) * (v₁ : K) * c₁ * c₁ * c₁ - (14 : K) * (v₂ : K) * c₁ * c₁ * c₁ - (9 : K) * (v₃ : K) * c₁ * c₁ * c₁ * s + (8 : K) * (v₃ : K) * c₁ * c₁ * c₁)) / ((12 : K) * c₂ * c₂))]⟩,
       ⟨4, 1, [((((2 : K) * c₁ * c₁ * c₁ * c₁)) / ((3 : K) * c₂ * c₂ * c₂ * c₂)), ((((14 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (9 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s - (6 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (9 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s)) / ((18 : K) * c₂ * c₂ * c₂ * c₂)), ((((196 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (252 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s - (168 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (252 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s - (100 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (81 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s + (108 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s + (36 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (81 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s + (108 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s + (36 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / ((432 : K) * c₂ * c₂ * c₂ * c₂)), ((((2744 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (5292 : K) * (v₁ : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s - (3528 : K) * (v₁ : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (5292 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s - (4200 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (3402 : K) * (v₁ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s + (4536 : K) * (v₁ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s + (1512 : K) * (v₁ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (3402 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s + (7236 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s + (3312 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (2700 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s + (1456 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (729 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s - (1458 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (972 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s - (216 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (1458 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (1944 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s - (648 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (729 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s - (972 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s - (432 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / ((15552 : K) * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨4, 1, [((((2 : K) * c₁ * c₁ * c₁)) / ((3 : K) * c₂ * c₂ * c₂)), (((-(9 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * s + (8 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ - (9 : K) * c₁ * c₁ * c₁ * c₁ * s)) / ((18 : K) * c₂ * c₂ * c₂)), ((((81 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (144 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s + (64 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (81 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (144 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s - (64 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / ((432 : K) * c₂ * c₂ * c₂)), (((-(729 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s + (1944 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (1728 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s + (512 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (1944 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (1536 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (729 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s + (1728 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s + (1024 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / ((15552 : K) * c₂ * c₂ * c₂))]⟩,
       ⟨2, 5, [(((-(9 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s + (2 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s + (9 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s - (2 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s)) / ((24 : K) * c₂ * c₂ * c₂ * c₂ * c₂ * c₂)), (((-(126 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s + (28 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s + (126 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s - (28 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s + (81 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s - (36 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s - (12 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (81 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s + (36 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s + (12 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s)) / ((288 : K) * c₂ * c₂ * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨2, 2, [(((-c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s)) / (c₂ * c₂ * c₂ * c₂ * c₂ * c₂)), (((-(9 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s + (4 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s + (14 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s + (9 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (16 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s + (24 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s)) / ((12 : K) * c₂ * c₂ * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨2, 5, [((((9 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s - (2 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (9 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s + (2 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s)) / ((12 : K) * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ * c₂)), (((-(81 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s - (72 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s + (20 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s + (81 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s + (72 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s - (20 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s + (72 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s - (16 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (162 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s - (162 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s + (60 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (72 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s + (16 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s + (162 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s + (162 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s - (60 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s)) / ((144 : K) * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨2, 5, [((((9 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s - (2 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (9 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s + (2 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s)) / ((24 : K) * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ * c₂)), (((-(90 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s + (20 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s + (90 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s - (20 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s + (72 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s - (16 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (81 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s - (180 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s + (60 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (72 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s + (16 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s + (81 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s + (180 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s - (60 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s)) / ((288 : K) * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 2, [(((-c₁ * c₁ * c₁ * c₁ * c₁ * s)) / (c₂ * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 2, [(((-c₁ * c₁ * c₁ * c₁ * c₁ * s)) / (c₂ * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨2, 3, [((((9 : K) * (v₁ : K) * c₁ * c₁ * c₁ * s * s - (2 : K) * (v₁ : K) * c₁ * c₁ * c₁ * s - (9 : K) * (v₂ : K) * c₁ * c₁ * c₁ * s * s + (2 : K) * (v₂ : K) * c₁ * c₁ * c₁ * s)) / ((12 : K) * c₂)), (((-(162 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * s * s * s - (18 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * s * s + (12 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * s + (162 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s * s * s + (144 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s * s - (40 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s + (81 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s * s * s - (90 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s * s + (16 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s - (162 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * s * s * s + (54 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * s * s + (12 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * s - (126 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s * s + (28 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s - (81 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s * s * s + (90 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s * s - (16 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s + (162 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s * s * s - (54 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s * s - (12 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s)) / ((144 : K) * c₂))]⟩,
       ⟨2, 3, [((((9 : K) * (v₁ : K) * c₁ * c₁ * c₁ * s * s - (2 : K) * (v₁ : K) * c₁ * c₁ * c₁ * s - (9 : K) * (v₂ : K) * c₁ * c₁ * c₁ * s * s + (2 : K) * (v₂ : K) * c₁ * c₁ * c₁ * s)) / ((24 : K) * c₂)), (((-(81 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * s * s * s - (36 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * s * s + (12 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * s + (81 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s * s * s + (162 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s * s - (40 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s + (81 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s * s * s - (90 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s * s + (16 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s - (81 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * s * s * s + (36 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * s * s + (12 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * s - (126 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s * s + (28 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s - (81 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s * s * s + (90 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s * s - (16 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s + (81 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s * s * s - (36 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s * s - (12 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s)) / ((288 : K) * c₂))]⟩,
       ⟨1, 0, [(((-c₂)) / (c₁))]⟩,
       ⟨2, -3, [((((12 : K) * c₂)) / (((v₁ : K) - (v₂ : K)) * s * c₁ * c₁ * c₁ * (((9 : K) * s) - (2 : K)))), ((((162 : K) * (v₁ : K) * c₂ * s * s + (18 : K) * (v₁ : K) * c₂ * s - (12 : K) * (v₁ : K) * c₂ - (126 : K) * (v₂ : K) * c₂ * s + (28 : K) * (v₂ : K) * c₂ - (81 : K) * (v₃ : K) * c₂ * s * s + (90 : K) * (v₃ : K) * c₂ * s - (16 : K) * (v₃ : K) * c₂ + (162 : K) * c₂ * s * s - (54 : K) * c₂ * s - (12 : K) * c₂)) / (((v₁ : K) - (v₂ : K)) * s * c₁ * c₁ * (((9 : K) * s) - (2 : K)) * (((9 : K) * s) - (2 : K))))]⟩,
       ⟨2, -3, [((((24 : K) * c₂)) / (((v₁ : K) - (v₂ : K)) * s * c₁ * c₁ * c₁ * (((9 : K) * s) - (2 : K)))), ((((162 : K) * (v₁ : K) * c₂ * s * s + (72 : K) * (v₁ : K) * c₂ * s - (24 : K) * (v₁ : K) * c₂ - (252 : K) * (v₂ : K) * c₂ * s + (56 : K) * (v₂ : K) * c₂ - (162 : K) * (v₃ : K) * c₂ * s * s + (180 : K) * (v₃ : K) * c₂ * s - (32 : K) * (v₃ : K) * c₂ + (162 : K) * c₂ * s * s - (72 : K) * c₂ * s - (24 : K) * c₂)) / (((v₁ : K) - (v₂ : K)) * s * c₁ * c₁ * (((9 : K) * s) - (2 : K)) * (((9 : K) * s) - (2 : K))))]⟩,
       ⟨1, 0, [(((-c₁)) / (c₂))]⟩,
       ⟨⟨2, -2, [((((12 : K) * c₂)) / (((v₁ : K) - (v₂ : K)) * c₁ * c₁ * c₁ * (((9 : K) * s) - (2 : K)))), ((((162 : K) * (v₁ : K) * c₂ * s * s - (612 : K) * (v₁ : K) * c₂ * s + (128 : K) * (v₁ : K) * c₂ - (18 : K) * (v₂ : K) * c₂ * s + (4 : K) * (v₂ : K) * c₂ - (81 : K) * (v₃ : K) * c₂ * s * s + (324 : K) * (v₃ : K) * c₂ * s - (68 : K) * (v₃ : K) * c₂ + (162 : K) * c₂ * s * s - (576 : K) * c₂ * s + (104 : K) * c₂)) / (((v₁ : K) - (v₂ : K)) * c₁ * c₁ * (((9 : K) * s) - (2 : K)) * (((9 : K) * s) - (2 : K))))]⟩, ⟨2, -2, [(((-(12 : K) * c₂)) / (((v₁ : K) - (v₂ : K)) * c₁ * c₁ * (((9 : K) * s) - (2 : K)))), (((-(81 : K) * (v₁ : K) * c₂ * s * s + (594 : K) * (v₁ : K) * c₂ * s - (128 : K) * (v₁ : K) * c₂ + (18 : K) * (v₂ : K) * c₂ * s - (4 : K) * (v₂ : K) * c₂ + (81 : K) * (v₃ : K) * c₂ * s * s - (324 : K) * (v₃ : K) * c₂ * s + (68 : K) * (v₃ : K) * c₂ - (81 : K) * c₂ * s * s + (558 : K) * c₂ * s - (104 : K) * c₂)) / (((v₁ : K) - (v₂ : K)) * c₁ * (((9 : K) * s) - (2 : K)) * (((9 : K) * s) - (2 : K))))]⟩, ⟨2, -3, [(((24 : K)) / (((v₁ : K) - (v₂ : K)) * s * c₁ * c₁ * c₁ * (((9 : K) * s) - (2 : K)))), ((((324 : K) * (v₁ : K) * s * s - (396 : K) * (v₁ : K) * s + (72 : K) * (v₁ : K) - (252 : K) * (v₂ : K) * s + (56 : K) * (v₂ : K) - (162 : K) * (v₃ : K) * s * s + (324 : K) * (v₃ : K) * s - (64 : K) * (v₃ : K) + (162 : K) * s * s - (504 : K) * s + (72 : K))) / (((v₁ : K) - (v₂ : K)) * s * c₁ * c₁ * (((9 : K) * s) - (2 : K)) * (((9 : K) * s) - (2 : K))))]⟩, ⟨2, -3, [(((-(24 : K))) / (((v₁ : K) - (v₂ : K)) * s * c₁ * c₁ * (((9 : K) * s) - (2 : K)))), (((-(162 : K) * (v₁ : K) * s * s + (360 : K) * (v₁ : K) * s - (72 : K) * (v₁ : K) + (252 : K) * (v₂ : K) * s - (56 : K) * (v₂ : K) + (162 : K) * (v₃ : K) * s * s - (324 : K) * (v₃ : K) * s + (64 : K) * (v₃ : K) - (162 : K) * s * s + (504 : K) * s - (72 : K))) / (((v₁ : K) - (v₂ : K)) * c₁ * s * (((9 : K) * s) - (2 : K)) * (((9 : K) * s) - (2 : K))))]⟩⟩,
       ⟨⟨1, 3, [((((9 : K) * (v₁ : K) * c₁ * c₁ * c₁ * s * s - (2 : K) * (v₁ : K) * c₁ * c₁ * c₁ * s - (9 : K) * (v₂ : K) * c₁ * c₁ * c₁ * s * s + (2 : K) * (v₂ : K) * c₁ * c₁ * c₁ * s)) / ((12 : K) * c₂))]⟩, ⟨1, 1, [(((-(9 : K) * (v₁ : K) * c₁ * c₁ * c₂ * s + (2 : K) * (v₁ : K) * c₁ * c₁ * c₂ + (9 : K) * (v₂ : K) * c₁ * c₁ * c₂ * s - (2 : K) * (v₂ : K) * c₁ * c₁ * c₂)) / ((12 : K)))]⟩, ⟨1, 2, [(((c₁ * c₁ * s)) / (c₂ * c₂ * c₂))]⟩, ⟨1, 0, [(((-c₁)) / (c₂))]⟩⟩,
       ⟨⟨1, 3, [((((9 : K) * (v₁ : K) * c₁ * c₁ * c₁ * s * s - (2 : K) * (v₁ : K) * c₁ * c₁ * c₁ * s - (9 : K) * (v₂ : K) * c₁ * c₁ * c₁ * s * s + (2 : K) * (v₂ : K) * c₁ * c₁ * c₁ * s)) / ((24 : K) * c₂))]⟩, ⟨1, 2, [((((9 : K) * (v₁ : K) * c₁ * c₁ * c₁ * s * s - (2 : K) * (v₁ : K) * c₁ * c₁ * c₁ * s - (9 : K) * (v₂ : K) * c₁ * c₁ * c₁ * s * s + (2 : K) * (v₂ : K) * c₁ * c₁ * c₁ * s)) / ((16 : K)))]⟩, ⟨1, 1, [(((-(2 : K) * c₁)) / ((3 : K) * c₂ * c₂))]⟩, ⟨1, 0, [(((-c₁)) / (c₂))]⟩⟩⟩ := by
  dsimp (config := { zeta := true, beta := true, iota := true, proj := true }) only [B1StepStgCond]
  try generalize h__d6 : (((9 : K) * s * (v₁ : K)) - (s * (v₂ : K)) + ((8 : K) * s) - ((2 : K) * (v₁ : K)) - (2 : K)) = d__6 at *
  try generalize h__d4 : (((6 : K) * s * (v₁ : K)) - ((12 : K) * s * (v₃ : K)) + ((6 : K) * s) - (v₃ : K)) = d__4 at *
  try generalize h__d7 : ((s * (v₁ : K)) - (s * (v₂ : K)) - ((2 : K) * (v₁ : K)) - (2 : K)) = d__7 at *
  try generalize h__d5 : (((9 : K) * s) - (2 : K)) = d__5 at *
  try generalize h__d2 : ((v₁ : K) - (v₂ : K)) = d__2 at *
  try generalize h__d1 : ((v₁ : K) + (1 : K)) = d__1 at *
  refine ⟨⟨by omega, by omega, by omega, by omega, by omega, by omega,
      by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
      by omega, by omega, by omega, by omega⟩,
     ⟨by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero ((by norm_num : (2 : K) ≠ 0)) (hc2))⟩, by b1_jp,
      (by b1_om), by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (2 : K) ≠ 0)) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (3 : K) ≠ 0)) hc2) hc2) hc2))⟩, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal hc1⟩, by b1_jp,
      (by b1_om), by b1_jp⟩,
     ⟨⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-1 : K) ≠ 0)) hs) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-1 : K) ≠ 0)) hs) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-1 : K) ≠ 0)) hs) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-1 : K) ≠ 0)) hc1) hs) (hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-1 : K) ≠ 0)) hc1) hs) (hc2)), by b1_om, by b1_om, by b1_eq⟩,
      by b1_jp,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (hc1) hc1) (mul_ne_zero (hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩⟩,
     ⟨by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev⟩,
     ⟨by b1_jp, (by b1_om), by b1_jp, by b1_jp,
      by b1_jp, (by b1_om), by b1_jp,
      by b1_jp, by b1_jp, (by b1_om), by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_zto, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-1 : K) ≠ 0)) hv_nz2) hs) hs) hc1) hc1) hc1) hc1) hc1) hc1) hc1) hc1) hs_nz2) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (24 : K) ≠ 0)) hc2) hc2) hc2) hc2) hc2) hc2))⟩, by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp⟩,
     ⟨⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hs) hc1) hc1) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hs) hc1) hc1) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hs) hc1) hc1) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hv_nz2) hs) hc1) hc1) hc1) hs_nz2) (mul_ne_zero ((by norm_num : (12 : K) ≠ 0)) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hv_nz2) hs) hc1) hc1) hc1) hs_nz2) (mul_ne_zero ((by norm_num : (24 : K) ≠ 0)) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero ((by norm_num : (-1 : K) ≠ 0)) hc2) (hc1)), by b1_om, by b1_om, by b1_eq⟩,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp⟩⟩

set_option linter.unusedVariables false in
set_option maxHeartbeats 2400000 in
private theorem c1b_Bp_lt1_R3_cond {K : Type u} [Field K] [CharZero K]
    (v₁ v₂ v₃ : ℤ) {c₁ c₂ s : K}
    (hc1 : c₁ ≠ 0) (hc2 : c₂ ≠ 0) (hs : s ≠ 0)
    (hv2 : 0 ≤ v₂)
    (hd : v₁ + 2 ≤ v₃)
    (hcmp : v₃ - v₁ < v₂ + 2)
    (hneq : v₁ ≠ v₂)
    (hd1 : v₁ ≠ -1)
    (hd2 : v₃ ≠ 0)
    (hv_nz1 : ((v₁ : K) + (1 : K)) ≠ 0)
    (hv_nz2 : ((v₁ : K) - (v₂ : K)) ≠ 0)
    (hv_nz3 : (v₃ : K) ≠ 0)
    (hs_nz1 : (((6 : K) * s * (v₁ : K)) - ((12 : K) * s * (v₃ : K)) + ((6 : K) * s) - (v₃ : K)) ≠ 0)
    (hs_nz2 : (((9 : K) * s) - (2 : K)) ≠ 0)
    (hs_nz3 : (((9 : K) * s * (v₁ : K)) - (s * (v₂ : K)) + ((8 : K) * s) - ((2 : K) * (v₁ : K)) - (2 : K)) ≠ 0)
    (hs_nz4 : ((s * (v₁ : K)) - (s * (v₂ : K)) - ((2 : K) * (v₁ : K)) - (2 : K)) ≠ 0) :
    B1StepStgCond ⟨.XE (.TL), .XR, .XE (.TL), .XL, .XL, .XE (.TR), .XL, .XL, .XL, .XL, .XR, .XL, .XR, .XL, .XE (.TE 1), .XL⟩ (v₁) (v₂) (v₃) (c₁) c₂
      ⟨(-v₁ + v₂), (v₂ + 1), 1, (v₁ + 1)⟩ ⟨(-2 * v₁ + v₃ - 2), (-v₁ + v₃ - 1), (-v₂), (v₁ - v₂)⟩ ⟨(-2 * v₁ + v₃ - 2), (-v₁ + v₃ - 1), (-v₁ - v₂ + v₃ - 1), (-v₂ + v₃ - 1)⟩
      ⟨⟨2, -2, [((((12 : K) * c₂)) / (((v₁ : K) - (v₂ : K)) * c₁ * c₁ * c₁ * (((9 : K) * s) - (2 : K)))), ((((162 : K) * (v₁ : K) * c₂ * s * s - (612 : K) * (v₁ : K) * c₂ * s + (128 : K) * (v₁ : K) * c₂ - (18 : K) * (v₂ : K) * c₂ * s + (4 : K) * (v₂ : K) * c₂ - (81 : K) * (v₃ : K) * c₂ * s * s + (324 : K) * (v₃ : K) * c₂ * s - (68 : K) * (v₃ : K) * c₂ + (162 : K) * c₂ * s * s - (576 : K) * c₂ * s + (104 : K) * c₂)) / (((v₁ : K) - (v₂ : K)) * c₁ * c₁ * (((9 : K) * s) - (2 : K)) * (((9 : K) * s) - (2 : K))))]⟩, ⟨2, -2, [(((-(12 : K) * c₂)) / (((v₁ : K) - (v₂ : K)) * c₁ * c₁ * (((9 : K) * s) - (2 : K)))), (((-(81 : K) * (v₁ : K) * c₂ * s * s + (594 : K) * (v₁ : K) * c₂ * s - (128 : K) * (v₁ : K) * c₂ + (18 : K) * (v₂ : K) * c₂ * s - (4 : K) * (v₂ : K) * c₂ + (81 : K) * (v₃ : K) * c₂ * s * s - (324 : K) * (v₃ : K) * c₂ * s + (68 : K) * (v₃ : K) * c₂ - (81 : K) * c₂ * s * s + (558 : K) * c₂ * s - (104 : K) * c₂)) / (((v₁ : K) - (v₂ : K)) * c₁ * (((9 : K) * s) - (2 : K)) * (((9 : K) * s) - (2 : K))))]⟩, ⟨2, -3, [(((24 : K)) / (((v₁ : K) - (v₂ : K)) * s * c₁ * c₁ * c₁ * (((9 : K) * s) - (2 : K)))), ((((324 : K) * (v₁ : K) * s * s - (396 : K) * (v₁ : K) * s + (72 : K) * (v₁ : K) - (252 : K) * (v₂ : K) * s + (56 : K) * (v₂ : K) - (162 : K) * (v₃ : K) * s * s + (324 : K) * (v₃ : K) * s - (64 : K) * (v₃ : K) + (162 : K) * s * s - (504 : K) * s + (72 : K))) / (((v₁ : K) - (v₂ : K)) * s * c₁ * c₁ * (((9 : K) * s) - (2 : K)) * (((9 : K) * s) - (2 : K))))]⟩, ⟨2, -3, [(((-(24 : K))) / (((v₁ : K) - (v₂ : K)) * s * c₁ * c₁ * (((9 : K) * s) - (2 : K)))), (((-(162 : K) * (v₁ : K) * s * s + (360 : K) * (v₁ : K) * s - (72 : K) * (v₁ : K) + (252 : K) * (v₂ : K) * s - (56 : K) * (v₂ : K) + (162 : K) * (v₃ : K) * s * s - (324 : K) * (v₃ : K) * s + (64 : K) * (v₃ : K) - (162 : K) * s * s + (504 : K) * s - (72 : K))) / (((v₁ : K) - (v₂ : K)) * c₁ * s * (((9 : K) * s) - (2 : K)) * (((9 : K) * s) - (2 : K))))]⟩⟩
      ⟨⟨2, 2, [(1 : K), ((((35 : K) * (v₁ : K) * c₁ - (6 : K) * (v₂ : K) * c₁ - (13 : K) * (v₃ : K) * c₁ + (29 : K) * c₁)) / ((6 : K)))]⟩, ⟨2, 2, [(((-c₁)) / ((3 : K))), (((-(14 : K) * (v₁ : K) * c₁ * c₁ + (7 : K) * (v₃ : K) * c₁ * c₁ - (14 : K) * c₁ * c₁)) / ((18 : K)))]⟩, ⟨2, 0, [(((2 : K)) / (c₂)), ((((9 : K) * (v₁ : K) * c₁ - (2 : K) * (v₂ : K) * c₁ - (3 : K) * (v₃ : K) * c₁ + (6 : K) * c₁)) / (c₂))]⟩, ⟨2, 0, [(((-(2 : K) * c₁)) / ((3 : K) * c₂)), (((-(2 : K) * (v₁ : K) * c₁ * c₁ + (v₃ : K) * c₁ * c₁ - (2 : K) * c₁ * c₁)) / ((3 : K) * c₂))]⟩⟩
      ⟨⟨2, 2, [(3 : K), ((6 : K) * (v₁ : K) * c₁ - (2 : K) * (v₃ : K) * c₁ + (6 : K) * c₁)]⟩, ⟨2, 2, [(-(3 : K) * c₁), (-(4 : K) * (v₁ : K) * c₁ * c₁ + (2 : K) * (v₃ : K) * c₁ * c₁ - (4 : K) * c₁ * c₁)]⟩, ⟨2, 1, [(((3 : K)) / ((2 : K) * c₂)), ((((3 : K) * (v₁ : K) * c₁ - (v₃ : K) * c₁ + (2 : K) * c₁)) / (c₂))]⟩, ⟨2, 1, [(((-(3 : K) * c₁)) / ((2 : K) * c₂)), (((-(2 : K) * (v₁ : K) * c₁ * c₁ + (v₃ : K) * c₁ * c₁ - (2 : K) * c₁ * c₁)) / (c₂))]⟩⟩
      ⟨(-3 * v₁ + v₂ + 2 * v₃ - 2), (-2 * v₁ + v₂ + 2 * v₃ - 1), (-2 * v₁ + 2 * v₃ - 1), (-v₁ + 2 * v₃ - 1)⟩ ⟨(-v₃), (v₁ - v₃ + 1), (-v₁ - v₂ + v₃ - 1), (-v₂ + v₃ - 1)⟩ ⟨(-v₃), (v₁ - v₂ - v₃), 1, (v₁ - v₂)⟩
      ⟨⟨2, -5, [(((-(288 : K) * c₂)) / (((v₁ : K) - (v₂ : K)) * ((v₁ : K) - (v₂ : K)) * s * c₁ * c₁ * c₁ * c₁ * c₁ * (((9 : K) * s) - (2 : K)) * (((9 : K) * s) - (2 : K)))), (((-(5832 : K) * (v₁ : K) * c₂ * s * s + (19008 : K) * (v₁ : K) * c₂ * s - (3936 : K) * (v₁ : K) * c₂ + (3456 : K) * (v₂ : K) * c₂ * s - (768 : K) * (v₂ : K) * c₂ + (3888 : K) * (v₃ : K) * c₂ * s * s - (11664 : K) * (v₃ : K) * c₂ * s + (2400 : K) * (v₃ : K) * c₂ - (5832 : K) * c₂ * s * s + (19872 : K) * c₂ * s - (3360 : K) * c₂)) / (((v₁ : K) - (v₂ : K)) * ((v₁ : K) - (v₂ : K)) * s * c₁ * c₁ * c₁ * c₁ * (((9 : K) * s) - (2 : K)) * (((9 : K) * s) - (2 : K)) * (((9 : K) * s) - (2 : K))))]⟩,
       ⟨2, 2, [(((-(2 : K) * c₁)) / ((3 : K) * c₂)), (((-(41 : K) * (v₁ : K) * c₁ * c₁ + (6 : K) * (v₂ : K) * c₁ * c₁ + (16 : K) * (v₃ : K) * c₁ * c₁ - (35 : K) * c₁ * c₁)) / ((9 : K) * c₂))]⟩,
       ⟨2, 3, [(((-(9 : K) * c₁)) / ((2 : K) * c₂)), (((-(15 : K) * (v₁ : K) * c₁ * c₁ + (6 : K) * (v₃ : K) * c₁ * c₁ - (15 : K) * c₁ * c₁)) / (c₂))]⟩,
       ⟨2, 0, [((((12 : K) * c₂)) / (((v₁ : K) - (v₂ : K)) * c₁ * c₁ * c₁ * (((9 : K) * s) - (2 : K)))), ((((162 : K) * (v₁ : K) * c₂ * s * s + (18 : K) * (v₁ : K) * c₂ * s - (12 : K) * (v₁ : K) * c₂ - (126 : K) * (v₂ : K) * c₂ * s + (28 : K) * (v₂ : K) * c₂ - (81 : K) * (v₃ : K) * c₂ * s * s + (90 : K) * (v₃ : K) * c₂ * s - (16 : K) * (v₃ : K) * c₂ + (162 : K) * c₂ * s * s - (54 : K) * c₂ * s - (12 : K) * c₂)) / (((v₁ : K) - (v₂ : K)) * c₁ * c₁ * (((9 : K) * s) - (2 : K)) * (((9 : K) * s) - (2 : K))))]⟩,
       ⟨2, -1, [(((72 : K)) / (((v₁ : K) - (v₂ : K)) * s * c₁ * c₁ * c₁ * (((9 : K) * s) - (2 : K)))), ((((972 : K) * (v₁ : K) * s * s + (108 : K) * (v₁ : K) * s - (72 : K) * (v₁ : K) - (756 : K) * (v₂ : K) * s + (168 : K) * (v₂ : K) - (486 : K) * (v₃ : K) * s * s + (540 : K) * (v₃ : K) * s - (96 : K) * (v₃ : K) - (162 : K) * s * s - (72 : K) * s - (72 : K))) / (((v₁ : K) - (v₂ : K)) * s * c₁ * c₁ * (((9 : K) * s) - (2 : K)) * (((9 : K) * s) - (2 : K))))]⟩,
       ⟨2, -1, [(((-(36 : K))) / (((v₁ : K) - (v₂ : K)) * c₂ * c₁ * c₁ * (((9 : K) * s) - (2 : K)))), (((-(486 : K) * (v₁ : K) * s * s - (54 : K) * (v₁ : K) * s + (36 : K) * (v₁ : K) + (378 : K) * (v₂ : K) * s - (84 : K) * (v₂ : K) + (243 : K) * (v₃ : K) * s * s - (270 : K) * (v₃ : K) * s + (48 : K) * (v₃ : K) - (486 : K) * s * s + (324 : K) * s)) / (((v₁ : K) - (v₂ : K)) * c₁ * c₂ * (((9 : K) * s) - (2 : K)) * (((9 : K) * s) - (2 : K))))]⟩,
       ⟨2, -2, [(((-(36 : K))) / (((v₁ : K) - (v₂ : K)) * c₂ * s * c₁ * c₁ * (((9 : K) * s) - (2 : K)))), (((-(243 : K) * (v₁ : K) * s * s - (108 : K) * (v₁ : K) * s + (36 : K) * (v₁ : K) + (378 : K) * (v₂ : K) * s - (84 : K) * (v₂ : K) + (243 : K) * (v₃ : K) * s * s - (270 : K) * (v₃ : K) * s + (48 : K) * (v₃ : K) + (81 : K) * s * s + (252 : K) * s - (12 : K))) / (((v₁ : K) - (v₂ : K)) * c₁ * c₂ * s * (((9 : K) * s) - (2 : K)) * (((9 : K) * s) - (2 : K))))]⟩,
       ⟨2, 1, [(((c₁ * c₁)) / (c₂ * c₂)), ((((14 : K) * (v₁ : K) * c₁ * c₁ * c₁ - (7 : K) * (v₃ : K) * c₁ * c₁ * c₁ + (14 : K) * c₁ * c₁ * c₁)) / ((6 : K) * c₂ * c₂))]⟩,
       ⟨2, -1, [(((-(864 : K) * c₂)) / (((v₁ : K) - (v₂ : K)) * ((v₁ : K) - (v₂ : K)) * s * c₁ * c₁ * c₁ * c₁ * c₁ * (((9 : K) * s) - (2 : K)) * (((9 : K) * s) - (2 : K)))), (((-(17496 : K) * (v₁ : K) * c₂ * s * s - (3888 : K) * (v₁ : K) * c₂ * s + (1728 : K) * (v₁ : K) * c₂ + (18144 : K) * (v₂ : K) * c₂ * s - (4032 : K) * (v₂ : K) * c₂ + (11664 : K) * (v₃ : K) * c₂ * s * s - (12960 : K) * (v₃ : K) * c₂ * s + (2304 : K) * (v₃ : K) * c₂ - (17496 : K) * c₂ * s * s + (6480 : K) * c₂ * s + (1728 : K) * c₂)) / (((v₁ : K) - (v₂ : K)) * ((v₁ : K) - (v₂ : K)) * s * c₁ * c₁ * c₁ * c₁ * (((9 : K) * s) - (2 : K)) * (((9 : K) * s) - (2 : K)) * (((9 : K) * s) - (2 : K))))]⟩,
       ⟨2, 0, [(((-(72 : K))) / (((v₁ : K) - (v₂ : K)) * s * c₂ * c₂ * (((9 : K) * s) - (2 : K)))), (((-(486 : K) * (v₁ : K) * c₁ * s * s - (1728 : K) * (v₁ : K) * c₁ * s + (408 : K) * (v₁ : K) * c₁ + (756 : K) * (v₂ : K) * c₁ * s - (168 : K) * (v₂ : K) * c₁ + (486 : K) * (v₃ : K) * c₁ * s * s + (216 : K) * (v₃ : K) * c₁ * s - (72 : K) * (v₃ : K) * c₁ - (486 : K) * c₁ * s * s - (1296 : K) * c₁ * s + (408 : K) * c₁)) / (((v₁ : K) - (v₂ : K)) * s * c₂ * c₂ * (((9 : K) * s) - (2 : K)) * (((9 : K) * s) - (2 : K))))]⟩,
       ⟨2, 1, [(((-(12 : K))) / (((v₁ : K) - (v₂ : K)) * c₂ * (((9 : K) * s) - (2 : K)))), (((-(81 : K) * (v₁ : K) * c₁ * s * s - (288 : K) * (v₁ : K) * c₁ * s + (68 : K) * (v₁ : K) * c₁ + (126 : K) * (v₂ : K) * c₁ * s - (28 : K) * (v₂ : K) * c₁ + (81 : K) * (v₃ : K) * c₁ * s * s + (36 : K) * (v₃ : K) * c₁ * s - (12 : K) * (v₃ : K) * c₁ - (81 : K) * c₁ * s * s - (216 : K) * c₁ * s + (68 : K) * c₁)) / (((v₁ : K) - (v₂ : K)) * c₂ * (((9 : K) * s) - (2 : K)) * (((9 : K) * s) - (2 : K))))]⟩,
       ⟨2, 2, [(((24 : K)) / (((v₁ : K) - (v₂ : K)) * c₁ * (((9 : K) * s) - (2 : K)))), ((((324 : K) * (v₁ : K) * s * s + (540 : K) * (v₁ : K) * s - (136 : K) * (v₁ : K) - (252 : K) * (v₂ : K) * s + (56 : K) * (v₂ : K) - (162 : K) * (v₃ : K) * s * s - (72 : K) * (v₃ : K) * s + (24 : K) * (v₃ : K) + (324 : K) * s * s + (396 : K) * s - (136 : K))) / (((v₁ : K) - (v₂ : K)) * (((9 : K) * s) - (2 : K)) * (((9 : K) * s) - (2 : K))))]⟩,
       ⟨2, 1, [(((-(24 : K))) / (((v₁ : K) - (v₂ : K)) * c₁ * s * (((9 : K) * s) - (2 : K)))), (((-(162 : K) * (v₁ : K) * s * s - (576 : K) * (v₁ : K) * s + (136 : K) * (v₁ : K) + (252 : K) * (v₂ : K) * s - (56 : K) * (v₂ : K) + (162 : K) * (v₃ : K) * s * s + (72 : K) * (v₃ : K) * s - (24 : K) * (v₃ : K) - (378 : K) * s * s - (384 : K) * s + (136 : K))) / (((v₁ : K) - (v₂ : K)) * s * (((9 : K) * s) - (2 : K)) * (((9 : K) * s) - (2 : K))))]⟩,
       ⟨2, 0, [(((-(864 : K))) / (((v₁ : K) - (v₂ : K)) * ((v₁ : K) - (v₂ : K)) * c₂ * s * c₁ * c₁ * c₁ * (((9 : K) * s) - (2 : K)) * (((9 : K) * s) - (2 : K)))), (((-(17496 : K) * (v₁ : K) * s * s - (22032 : K) * (v₁ : K) * s + (5760 : K) * (v₁ : K) + (18144 : K) * (v₂ : K) * s - (4032 : K) * (v₂ : K) + (11664 : K) * (v₃ : K) * s * s - (3888 : K) * (v₃ : K) * s + (288 : K) * (v₃ : K) - (17496 : K) * s * s - (11664 : K) * s + (5760 : K))) / (((v₁ : K) - (v₂ : K)) * ((v₁ : K) - (v₂ : K)) * c₂ * s * c₁ * c₁ * (((9 : K) * s) - (2 : K)) * (((9 : K) * s) - (2 : K)) * (((9 : K) * s) - (2 : K))))]⟩,
       ⟨2, 0, [(((-(12 : K) * c₂)) / (((v₁ : K) - (v₂ : K)) * c₁ * c₁ * (((9 : K) * s) - (2 : K)))), (((-(81 : K) * (v₁ : K) * c₂ * s * s - (36 : K) * (v₁ : K) * c₂ * s + (12 : K) * (v₁ : K) * c₂ + (126 : K) * (v₂ : K) * c₂ * s - (28 : K) * (v₂ : K) * c₂ + (81 : K) * (v₃ : K) * c₂ * s * s - (90 : K) * (v₃ : K) * c₂ * s + (16 : K) * (v₃ : K) * c₂ - (81 : K) * c₂ * s * s + (36 : K) * c₂ * s + (12 : K) * c₂)) / (((v₁ : K) - (v₂ : K)) * c₁ * (((9 : K) * s) - (2 : K)) * (((9 : K) * s) - (2 : K))))]⟩,
       ⟨2, -1, [(((-(72 : K))) / (((v₁ : K) - (v₂ : K)) * s * c₁ * c₁ * (((9 : K) * s) - (2 : K)))), (((-(486 : K) * (v₁ : K) * s * s - (216 : K) * (v₁ : K) * s + (72 : K) * (v₁ : K) + (756 : K) * (v₂ : K) * s - (168 : K) * (v₂ : K) + (486 : K) * (v₃ : K) * s * s - (540 : K) * (v₃ : K) * s + (96 : K) * (v₃ : K) - (486 : K) * s * s + (216 : K) * s + (72 : K))) / (((v₁ : K) - (v₂ : K)) * c₁ * s * (((9 : K) * s) - (2 : K)) * (((9 : K) * s) - (2 : K))))]⟩,
       ⟨2, 1, [(((-(9 : K) * (v₁ : K) * c₁ * c₁ * c₂ * s + (2 : K) * (v₁ : K) * c₁ * c₁ * c₂ + (9 : K) * (v₂ : K) * c₁ * c₁ * c₂ * s - (2 : K) * (v₂ : K) * c₁ * c₁ * c₂)) / ((36 : K))), ((((162 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₂ * s * s + (18 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₂ * s - (12 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₂ - (162 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂ * s * s - (144 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂ * s + (40 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂ - (81 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₂ * s * s + (90 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₂ * s - (16 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₂ + (54 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₂ * s * s - (30 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₂ * s - (12 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₂ + (126 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂ * s - (28 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂ + (81 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₂ * s * s - (90 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₂ * s + (16 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₂ - (54 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂ * s * s + (30 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂ * s + (12 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂)) / ((432 : K)))]⟩,
       ⟨2, 3, [(((-(9 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * s * s + (2 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * s + (9 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s * s - (2 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s)) / ((36 : K) * c₂)), ((((81 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s - (216 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s + (44 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s - (81 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s + (90 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (16 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s - (81 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s + (216 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (44 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s + (81 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s - (288 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s + (44 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s + (126 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (28 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s + (81 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s - (216 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s + (44 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s - (81 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s + (288 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (44 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s)) / ((432 : K) * c₂))]⟩,
       ⟨2, 0, [(1 : K), (((-(7 : K) * c₁ * s)) / ((4 : K)))]⟩,
       ⟨2, 0, [(1 : K), ((((2 : K) * c₁ * s - c₁)) / ((2 : K)))]⟩,
       ⟨2, 0, [(1 : K), (((-(3 : K) * c₁ * s - (2 : K) * c₁)) / ((3 : K)))]⟩,
       ⟨2, 0, [c₁, (((-(7 : K) * (v₁ : K) * c₁ * c₁ * s)) / ((4 : K)))]⟩,
       ⟨1, 0, [c₂]⟩,
       ⟨1, 0, [(1 : K)]⟩,
       ⟨1, 0, [c₁]⟩,
       ⟨1, 0, [c₂]⟩,
       ⟨2, 0, [(1 : K), ((((2 : K) * (v₃ : K) * c₁ * s - (v₃ : K) * c₁)) / ((2 : K)))]⟩,
       ⟨1, 0, [c₁]⟩,
       ⟨1, 0, [c₂]⟩,
       ⟨2, 0, [(1 : K), (((-(3 : K) * (v₃ : K) * c₁ * s - (2 : K) * (v₃ : K) * c₁)) / ((3 : K)))]⟩,
       ⟨2, -1, [(((72 : K)) / (((v₁ : K) - (v₂ : K)) * s * c₁ * c₁ * (((9 : K) * s) - (2 : K)))), (((-(162 : K) * (v₁ : K) * s * s + (360 : K) * (v₁ : K) * s - (72 : K) * (v₁ : K) - (756 : K) * (v₂ : K) * s + (168 : K) * (v₂ : K) - (486 : K) * (v₃ : K) * s * s + (540 : K) * (v₃ : K) * s - (96 : K) * (v₃ : K) - (162 : K) * s * s - (72 : K) * s - (72 : K))) / (((v₁ : K) - (v₂ : K)) * c₁ * s * (((9 : K) * s) - (2 : K)) * (((9 : K) * s) - (2 : K))))]⟩,
       ⟨1, -1, [((((72 : K) * c₂)) / (((v₁ : K) - (v₂ : K)) * s * c₁ * c₁ * c₁ * (((9 : K) * s) - (2 : K))))]⟩,
       ⟨1, -2, [((((5184 : K) * c₂)) / (((v₁ : K) - (v₂ : K)) * ((v₁ : K) - (v₂ : K)) * s * s * c₁ * c₁ * c₁ * c₁ * c₁ * (((9 : K) * s) - (2 : K)) * (((9 : K) * s) - (2 : K))))]⟩,
       ⟨1, -1, [(((-(36 : K))) / (((v₁ : K) - (v₂ : K)) * c₁ * c₂ * (((9 : K) * s) - (2 : K))))]⟩,
       ⟨2, 0, [(1 : K)]⟩,
       ⟨2, 1, [(((c₁ * c₁)) / (c₂ * c₂)), ((((14 : K) * (v₁ : K) * c₁ * c₁ * c₁ - (6 : K) * (v₃ : K) * c₁ * c₁ * c₁ * s - (11 : K) * (v₃ : K) * c₁ * c₁ * c₁ + (14 : K) * c₁ * c₁ * c₁)) / ((6 : K) * c₂ * c₂))]⟩,
       ⟨1, -1, [(((-(36 : K))) / (((v₁ : K) - (v₂ : K)) * s * c₂ * c₂ * (((9 : K) * s) - (2 : K))))]⟩,
       ⟨2, 1, [(((c₁ * c₁)) / (c₂ * c₂)), ((((14 : K) * (v₁ : K) * c₁ * c₁ * c₁ - (7 : K) * (v₃ : K) * c₁ * c₁ * c₁ + (14 : K) * c₁ * c₁ * c₁)) / ((6 : K) * c₂ * c₂))]⟩,
       ⟨1, 0, [(((-(36 : K) * c₁)) / (((v₁ : K) - (v₂ : K)) * c₂ * c₂ * c₂ * (((9 : K) * s) - (2 : K))))]⟩,
       ⟨1, -1, [(((2592 : K)) / (((v₁ : K) - (v₂ : K)) * ((v₁ : K) - (v₂ : K)) * c₁ * s * c₂ * c₂ * c₂ * (((9 : K) * s) - (2 : K)) * (((9 : K) * s) - (2 : K))))]⟩,
       ⟨1, -1, [(((2592 : K)) / (((v₁ : K) - (v₂ : K)) * ((v₁ : K) - (v₂ : K)) * c₁ * s * c₂ * c₂ * c₂ * (((9 : K) * s) - (2 : K)) * (((9 : K) * s) - (2 : K))))]⟩,
       ⟨1, -1, [(((2592 : K)) / (((v₁ : K) - (v₂ : K)) * ((v₁ : K) - (v₂ : K)) * c₁ * s * c₂ * c₂ * c₂ * (((9 : K) * s) - (2 : K)) * (((9 : K) * s) - (2 : K))))]⟩,
       ⟨1, 1, [(((-(72 : K) * (v₁ : K) * c₁ * s + (144 : K) * (v₃ : K) * c₁ * s + (12 : K) * (v₃ : K) * c₁ - (72 : K) * c₁ * s)) / (((v₁ : K) - (v₂ : K)) * s * c₂ * c₂ * (((9 : K) * s) - (2 : K))))]⟩,
       ⟨1, 1, [(((-(72 : K) * (v₁ : K) * c₁ * s + (144 : K) * (v₃ : K) * c₁ * s + (12 : K) * (v₃ : K) * c₁ - (72 : K) * c₁ * s)) / (((v₁ : K) - (v₂ : K)) * s * c₂ * c₂ * (((9 : K) * s) - (2 : K))))]⟩,
       ⟨1, 0, [(-(1 : K))]⟩,
       ⟨1, 0, [(-(1 : K))]⟩,
       ⟨1, 2, [((((54 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₂ * s * s - (12 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₂ * s - (54 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₂ * s * s + (12 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₂ * s - (108 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₂ * s * s + (15 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₂ * s + (2 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₂ + (54 : K) * (v₁ : K) * c₁ * c₁ * c₂ * s * s - (12 : K) * (v₁ : K) * c₁ * c₁ * c₂ * s + (108 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₂ * s * s - (15 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₂ * s - (2 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₂ - (54 : K) * (v₂ : K) * c₁ * c₁ * c₂ * s * s + (12 : K) * (v₂ : K) * c₁ * c₁ * c₂ * s)) / ((216 : K)))]⟩,
       ⟨1, 0, [(-(1 : K))]⟩,
       ⟨1, 0, [(-(1 : K))]⟩,
       ⟨1, -2, [(((216 : K)) / (((v₁ : K) - (v₂ : K)) * c₂ * c₁ * c₁ * (((6 : K) * s * (v₁ : K)) - ((12 : K) * s * (v₃ : K)) + ((6 : K) * s) - (v₃ : K)) * (((9 : K) * s) - (2 : K))))]⟩,
       ⟨⟨1, 0, [(((-(12 : K) * c₂)) / (((v₁ : K) - (v₂ : K)) * c₁ * c₁ * c₁ * (((9 : K) * s) - (2 : K))))]⟩, ⟨1, 0, [((((12 : K) * c₂)) / (((v₁ : K) - (v₂ : K)) * c₁ * c₁ * (((9 : K) * s) - (2 : K))))]⟩, ⟨1, -1, [(((-(72 : K))) / (((v₁ : K) - (v₂ : K)) * s * c₁ * c₁ * c₁ * (((9 : K) * s) - (2 : K))))]⟩, ⟨1, -1, [(((72 : K)) / (((v₁ : K) - (v₂ : K)) * s * c₁ * c₁ * (((9 : K) * s) - (2 : K))))]⟩⟩,
       ⟨⟨1, 0, [(-(1 : K))]⟩, ⟨1, -1, [(((6 : K)) / ((((6 : K) * s * (v₁ : K)) - ((12 : K) * s * (v₃ : K)) + ((6 : K) * s) - (v₃ : K))))]⟩, ⟨1, -1, [(((-(36 : K))) / (((v₁ : K) - (v₂ : K)) * c₂ * c₁ * c₁ * (((9 : K) * s) - (2 : K))))]⟩, ⟨1, -2, [(((216 : K)) / (((v₁ : K) - (v₂ : K)) * c₂ * c₁ * c₁ * (((6 : K) * s * (v₁ : K)) - ((12 : K) * s * (v₃ : K)) + ((6 : K) * s) - (v₃ : K)) * (((9 : K) * s) - (2 : K))))]⟩⟩,
       ⟨⟨1, 0, [(-(1 : K))]⟩, ⟨1, 3, [((((9 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * s * s - (2 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * s - (9 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s * s + (2 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s)) / ((36 : K) * c₂))]⟩, ⟨1, 0, [(((-(6 : K) * (v₁ : K) * s + (12 : K) * (v₃ : K) * s + (v₃ : K) - (6 : K) * s)) / ((6 : K) * s))]⟩, ⟨1, 3, [((((54 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * s * s - (12 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * s - (54 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s * s + (12 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s - (108 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s * s + (15 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s + (2 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ + (54 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * s * s - (12 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * s + (108 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s * s - (15 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s - (2 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ - (54 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s * s + (12 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s)) / ((216 : K) * c₂))]⟩⟩⟩ := by
  dsimp (config := { zeta := true, beta := true, iota := true, proj := true }) only [B1StepStgCond]
  try generalize h__d6 : (((9 : K) * s * (v₁ : K)) - (s * (v₂ : K)) + ((8 : K) * s) - ((2 : K) * (v₁ : K)) - (2 : K)) = d__6 at *
  try generalize h__d4 : (((6 : K) * s * (v₁ : K)) - ((12 : K) * s * (v₃ : K)) + ((6 : K) * s) - (v₃ : K)) = d__4 at *
  try generalize h__d7 : ((s * (v₁ : K)) - (s * (v₂ : K)) - ((2 : K) * (v₁ : K)) - (2 : K)) = d__7 at *
  try generalize h__d5 : (((9 : K) * s) - (2 : K)) = d__5 at *
  try generalize h__d2 : ((v₁ : K) - (v₂ : K)) = d__2 at *
  try generalize h__d1 : ((v₁ : K) + (1 : K)) = d__1 at *
  refine ⟨⟨by omega, by omega, by omega, by omega, by omega, by omega,
      by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
      by omega, by omega, by omega, by omega⟩,
     ⟨by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero ((by norm_num : (72 : K) ≠ 0)) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hv_nz2) hs) hc1) hc1) hc1) hs_nz2))⟩, by b1_jp,
      (by b1_om), by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero ((by norm_num : (-36 : K) ≠ 0)) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hv_nz2) hc2) hs) hc1) hc1) hs_nz2))⟩, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero ((by norm_num : (-24 : K) ≠ 0)) (mul_ne_zero (mul_ne_zero (mul_ne_zero (hv_nz2) hc1) hs) hs_nz2))⟩, by b1_jp,
      (by b1_om), by b1_jp⟩,
     ⟨⟨by b1_om, by b1_nz_goal (div_ne_zero ((by norm_num : (-864 : K) ≠ 0)) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hv_nz2) hv_nz2) hc2) hs) hc1) hc1) hc1) hs_nz2) hs_nz2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero ((by norm_num : (-864 : K) ≠ 0)) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hv_nz2) hv_nz2) hc2) hs) hc1) hc1) hc1) hs_nz2) hs_nz2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero ((by norm_num : (-864 : K) ≠ 0)) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hv_nz2) hv_nz2) hc2) hs) hc1) hc1) hc1) hs_nz2) hs_nz2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero ((by norm_num : (-864 : K) ≠ 0)) hc2) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hv_nz2) hv_nz2) hs) hc1) hc1) hc1) hc1) hc1) hs_nz2) hs_nz2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero ((by norm_num : (-864 : K) ≠ 0)) hc2) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hv_nz2) hv_nz2) hs) hc1) hc1) hc1) hc1) hc1) hs_nz2) hs_nz2)), by b1_om, by b1_om, by b1_eq⟩,
      by b1_jp,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (hc1) hc1) (mul_ne_zero (hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩⟩,
     ⟨by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev⟩,
     ⟨by b1_jp, (by b1_om), by b1_jp, by b1_jp,
      by b1_jp, (by b1_om), by b1_jp,
      by b1_jp, by b1_jp, (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_zto, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-12 : K) ≠ 0)) hc1) hs_nz1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hv_nz2) hs) hc2) hc2) hs_nz2))⟩, by b1_jp,
      (by b1_om), by b1_jp⟩,
     ⟨⟨by b1_om, by b1_nz_goal (div_ne_zero ((by norm_num : (-2592 : K) ≠ 0)) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hv_nz2) hv_nz2) hc1) hs) hc2) hc2) hc2) hs_nz2) hs_nz2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero ((by norm_num : (-2592 : K) ≠ 0)) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hv_nz2) hv_nz2) hc1) hs) hc2) hc2) hc2) hs_nz2) hs_nz2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero ((by norm_num : (-2592 : K) ≠ 0)) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hv_nz2) hv_nz2) hc1) hs) hc2) hc2) hc2) hs_nz2) hs_nz2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (by norm_num : (-1 : K) ≠ 0), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (by norm_num : (-1 : K) ≠ 0), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hv_nz2) hc2) hc1) hc1) hs_nz1) hs_nz2) ((by norm_num : (216 : K) ≠ 0))), by b1_om, by b1_om, by b1_eq⟩,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp⟩⟩

set_option maxHeartbeats 1600000 in
theorem classB1_c1b_Bp_lt1_norm {K : Type u} [Field K] [CharZero K]
    {F₀ F₁ F₂ F₃ : RatFunc K} {v₁ v₂ v₃ : ℤ} {c₁ c₂ : K}
    (hc1 : c₁ ≠ 0) (hc2 : c₂ ≠ 0)
    (hF₀ : HasOrdVal F₀ 0 1) (hF₁ : HasOrdVal F₁ v₁ c₁)
    (hF₂ : HasOrdVal F₂ v₂ c₂) (hF₃ : HasOrdVal F₃ v₃ 1)
    (hv2 : 0 ≤ v₂) (hd : v₁ + 2 ≤ v₃) (hcmp : v₃ - v₁ < v₂ + 2) (hneq : v₁ ≠ v₂) (hd1 : v₁ ≠ -1) (hd2 : v₃ ≠ 0) :
    B1NormGoal F₀ F₁ F₂ F₃ := by
  have hv_nz1 : ((v₁ : K) + (1 : K)) ≠ 0 := by
    have heq : ((v₁ : K) + (1 : K)) = (((v₁ + (1 : ℤ)) : ℤ) : K) := by push_cast; ring
    rw [heq]; exact Int.cast_ne_zero.mpr (by omega)
  have hv_nz2 : ((v₁ : K) - (v₂ : K)) ≠ 0 := by
    have heq : ((v₁ : K) - (v₂ : K)) = (((v₁ - v₂) : ℤ) : K) := by push_cast; ring
    rw [heq]; exact Int.cast_ne_zero.mpr (by omega)
  have hv_nz3 : (v₃ : K) ≠ 0 := by
    have heq : (v₃ : K) = ((v₃ : ℤ) : K) := rfl
    rw [heq]; exact Int.cast_ne_zero.mpr (by omega)
  let sP0 : Polynomial K := polyOfList [(-(v₃ : K)), (((6 : K) * (v₁ : K)) - ((12 : K) * (v₃ : K)) + (6 : K))]
  let sP1 : Polynomial K := polyOfList [(-2 : K), (9 : K)]
  let sP2 : Polynomial K := polyOfList [(-((2 : K) * (v₁ : K)) - (2 : K)), (((9 : K) * (v₁ : K)) - (v₂ : K) + (8 : K))]
  let sP3 : Polynomial K := polyOfList [(-((2 : K) * (v₁ : K)) - (2 : K)), ((v₁ : K) - (v₂ : K))]
  obtain ⟨s, hs, hs_all⟩ := exists_ne_zero_eval_ne_zero [sP0, sP1, sP2, sP3] (by
    intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl
    · exact poly_ne_zero_of_coeff 0 (by rw [polyOfList_coeff]; dsimp [listCoeff, List.getD]; exact (by have h_fac : (-(v₃ : K)) = (-1 : K) * (v₃ : K) := (by ring); rw [h_fac]; exact mul_ne_zero ((by norm_num : (-1 : K) ≠ 0)) hv_nz3 : (-(v₃ : K)) ≠ 0))
    · exact poly_ne_zero_of_coeff 0 (by rw [polyOfList_coeff]; dsimp [listCoeff, List.getD]; exact (by norm_num : (-2 : K) ≠ 0))
    · exact poly_ne_zero_of_coeff 0 (by rw [polyOfList_coeff]; dsimp [listCoeff, List.getD]; exact (by have h_fac : (-((2 : K) * (v₁ : K)) - (2 : K)) = (-2 : K) * ((v₁ : K) + (1 : K)) := (by ring); rw [h_fac]; exact mul_ne_zero ((by norm_num : (-2 : K) ≠ 0)) hv_nz1 : (-((2 : K) * (v₁ : K)) - (2 : K)) ≠ 0))
    · exact poly_ne_zero_of_coeff 0 (by rw [polyOfList_coeff]; dsimp [listCoeff, List.getD]; exact (by have h_fac : (-((2 : K) * (v₁ : K)) - (2 : K)) = (-2 : K) * ((v₁ : K) + (1 : K)) := (by ring); rw [h_fac]; exact mul_ne_zero ((by norm_num : (-2 : K) ≠ 0)) hv_nz1 : (-((2 : K) * (v₁ : K)) - (2 : K)) ≠ 0))
  )
  have hs_nz1 : (((6 : K) * s * (v₁ : K)) - ((12 : K) * s * (v₃ : K)) + ((6 : K) * s) - (v₃ : K)) ≠ 0 := by
    have hev := hs_all sP0 (by simp)
    convert hev using 1; simp only [sP0, polyOfList, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_zero]; ring
  have hs_nz2 : (((9 : K) * s) - (2 : K)) ≠ 0 := by
    have hev := hs_all sP1 (by simp)
    convert hev using 1; simp only [sP1, polyOfList, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_zero]; ring
  have hs_nz3 : (((9 : K) * s * (v₁ : K)) - (s * (v₂ : K)) + ((8 : K) * s) - ((2 : K) * (v₁ : K)) - (2 : K)) ≠ 0 := by
    have hev := hs_all sP2 (by simp)
    convert hev using 1; simp only [sP2, polyOfList, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_zero]; ring
  have hs_nz4 : ((s * (v₁ : K)) - (s * (v₂ : K)) - ((2 : K) * (v₁ : K)) - (2 : K)) ≠ 0 := by
    have hev := hs_all sP3 (by simp)
    convert hev using 1; simp only [sP3, polyOfList, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_zero]; ring
  have hcM0 := c1b_Bp_lt1_M0_cond v₁ v₂ v₃ hc1 hc2 hs hv2 hd hcmp hneq hd1 hd2 hv_nz1 hv_nz2 hv_nz3 hs_nz1 hs_nz2 hs_nz3 hs_nz4
  have hM0 := mkB1CurveBlockD_xtK hF₀ hF₁ hF₂ hF₃ 4 (by b1_om) (-v₂) (-v₁ - 1) 1 (by b1_om) 0 1
    (C_k := (((1 : K)) / (c₂))) (A_k := s) (div_ne_zero ((by norm_num : (1 : K) ≠ 0)) (hc2)) hs (.XE (.TE 0)) (.XL) hcM0.1 hcM0.2.1
    (v₁ - v₂) 0 _ _ (by b1_om) (by b1_om) hcM0.2.2.1 hcM0.2.2.2
  have hcM1 := c1b_Bp_lt1_M1_cond v₁ v₂ v₃ hc1 hc2 hs hv2 hd hcmp hneq hd1 hd2 hv_nz1 hv_nz2 hv_nz3 hs_nz1 hs_nz2 hs_nz3 hs_nz4
  have hM1 := mkB1CurveBlockD_xtK hF₀ hF₁ hF₂ hF₃ 4 (by b1_om) (-v₂) (-v₁ - 1) 1 (by b1_om) 0 1
    (C_k := (((2 : K)) / (c₂))) (A_k := (1 : K)) (div_ne_zero ((by norm_num : (2 : K) ≠ 0)) (hc2)) (by norm_num : (1 : K) ≠ 0) (.XE (.TE 0)) (.XL) hcM1.1 hcM1.2.1
    (v₁ - v₂) 0 _ _ (by b1_om) (by b1_om) hcM1.2.2.1 hcM1.2.2.2
  have hcM2 := c1b_Bp_lt1_M2_cond v₁ v₂ v₃ hc1 hc2 hs hv2 hd hcmp hneq hd1 hd2 hv_nz1 hv_nz2 hv_nz3 hs_nz1 hs_nz2 hs_nz3 hs_nz4
  have hM2 := mkB1CurveBlockD_xtK hF₀ hF₁ hF₂ hF₃ 4 (by b1_om) (-v₂) (-v₁ - 1) 1 (by b1_om) 0 1
    (C_k := (((1 : K)) / (c₂))) (A_k := (2 : K)) (div_ne_zero ((by norm_num : (1 : K) ≠ 0)) (hc2)) (by norm_num : (2 : K) ≠ 0) (.XE (.TE 0)) (.XL) hcM2.1 hcM2.2.1
    (v₁ - v₂) 0 _ _ (by b1_om) (by b1_om) hcM2.2.2.1 hcM2.2.2.2
  have hcM3 := c1b_Bp_lt1_M3_cond v₁ v₂ v₃ hc1 hc2 hs hv2 hd hcmp hneq hd1 hd2 hv_nz1 hv_nz2 hv_nz3 hs_nz1 hs_nz2 hs_nz3 hs_nz4
  have hM3 := mkB1CurveBlockD_xtK hF₀ hF₁ hF₂ hF₃ 4 (by b1_om) (-v₂) (-v₁ - 1) 1 (by b1_om) 0 1
    (C_k := (((3 : K)) / (c₂))) (A_k := (1 : K)) (div_ne_zero ((by norm_num : (3 : K) ≠ 0)) (hc2)) (by norm_num : (1 : K) ≠ 0) (.XE (.TE 0)) (.XL) hcM3.1 hcM3.2.1
    (v₁ - v₂) 0 _ _ (by b1_om) (by b1_om) hcM3.2.2.1 hcM3.2.2.2
  have hcM4 := c1b_Bp_lt1_M4_cond v₁ v₂ v₃ hc1 hc2 hs hv2 hd hcmp hneq hd1 hd2 hv_nz1 hv_nz2 hv_nz3 hs_nz1 hs_nz2 hs_nz3 hs_nz4
  have hM4 := mkB1CurveBlockD_xtK hF₀ hF₁ hF₂ hF₃ 4 (by b1_om) (-v₂) (-v₁ - 1) 1 (by b1_om) 0 1
    (C_k := (((1 : K)) / (c₂))) (A_k := (3 : K)) (div_ne_zero ((by norm_num : (1 : K) ≠ 0)) (hc2)) (by norm_num : (3 : K) ≠ 0) (.XE (.TE 0)) (.XL) hcM4.1 hcM4.2.1
    (v₁ - v₂) 0 _ _ (by b1_om) (by b1_om) hcM4.2.2.1 hcM4.2.2.2
  have hcM5 := c1b_Bp_lt1_M5_cond v₁ v₂ v₃ hc1 hc2 hs hv2 hd hcmp hneq hd1 hd2 hv_nz1 hv_nz2 hv_nz3 hs_nz1 hs_nz2 hs_nz3 hs_nz4
  have hM5 := mkB1CurveBlockD_xtK hF₀ hF₁ hF₂ hF₃ 4 (by b1_om) (-v₂) (-v₁ - 1) 1 (by b1_om) 0 1
    (C_k := (((2 : K)) / (c₂))) (A_k := (3 : K)) (div_ne_zero ((by norm_num : (2 : K) ≠ 0)) (hc2)) (by norm_num : (3 : K) ≠ 0) (.XE (.TE 0)) (.XL) hcM5.1 hcM5.2.1
    (v₁ - v₂) 0 _ _ (by b1_om) (by b1_om) hcM5.2.2.1 hcM5.2.2.2
  have hL0 := b1_step_ord_xt_staged hF₀ hF₁ hF₂ hF₃ hM0.2.2 hM1.2.2 hM2.2.2 _ _ _ _ _ (c1b_Bp_lt1_L0_cond v₁ v₂ v₃ hc1 hc2 hs hv2 hd hcmp hneq hd1 hd2 hv_nz1 hv_nz2 hv_nz3 hs_nz1 hs_nz2 hs_nz3 hs_nz4)
  have hL1 := b1_step_ord_xt_staged hF₀ hF₁ hF₂ hF₃ hL0.2.1 hM3.2.2 hM4.2.2 _ _ _ _ _ (c1b_Bp_lt1_L1_cond v₁ v₂ v₃ hc1 hc2 hs hv2 hd hcmp hneq hd1 hd2 hv_nz1 hv_nz2 hv_nz3 hs_nz1 hs_nz2 hs_nz3 hs_nz4)
  have hL2 := b1_step_ord_xt_staged hF₀ hF₁ hF₂ hF₃ hL0.2.2.1 hL1.2.2.1 hM5.2.2 _ _ _ _ _ (c1b_Bp_lt1_L2_cond v₁ v₂ v₃ hc1 hc2 hs hv2 hd hcmp hneq hd1 hd2 hv_nz1 hv_nz2 hv_nz3 hs_nz1 hs_nz2 hs_nz3 hs_nz4)
  have hL3 := b1_step_ord_xt_staged hF₀ hF₁ hF₂ hF₃ hL0.2.2.2 hL1.2.2.2 hL2.2.2.2 _ _ _ _ _ (c1b_Bp_lt1_L3_cond v₁ v₂ v₃ hc1 hc2 hs hv2 hd hcmp hneq hd1 hd2 hv_nz1 hv_nz2 hv_nz3 hs_nz1 hs_nz2 hs_nz3 hs_nz4)
  have hR0 := b1_step_ord_xt_staged hF₀ hF₁ hF₂ hF₃ hM2.2.2 hM4.2.2 hM5.2.2 _ _ _ _ _ (c1b_Bp_lt1_R0_cond v₁ v₂ v₃ hc1 hc2 hs hv2 hd hcmp hneq hd1 hd2 hv_nz1 hv_nz2 hv_nz3 hs_nz1 hs_nz2 hs_nz3 hs_nz4)
  have hR1 := b1_step_ord_xt_staged hF₀ hF₁ hF₂ hF₃ hM1.2.2 hM3.2.2 hR0.2.2.2 _ _ _ _ _ (c1b_Bp_lt1_R1_cond v₁ v₂ v₃ hc1 hc2 hs hv2 hd hcmp hneq hd1 hd2 hv_nz1 hv_nz2 hv_nz3 hs_nz1 hs_nz2 hs_nz3 hs_nz4)
  have hR2 := b1_step_ord_xt_staged hF₀ hF₁ hF₂ hF₃ hM0.2.2 hR1.2.2.1 hR0.2.2.1 _ _ _ _ _ (c1b_Bp_lt1_R2_cond v₁ v₂ v₃ hc1 hc2 hs hv2 hd hcmp hneq hd1 hd2 hv_nz1 hv_nz2 hv_nz3 hs_nz1 hs_nz2 hs_nz3 hs_nz4)
  have hR3 := b1_step_ord_xt_staged hF₀ hF₁ hF₂ hF₃ hR2.2.1 hR1.2.1 hR0.2.1 _ _ _ _ _ (c1b_Bp_lt1_R3_cond v₁ v₂ v₃ hc1 hc2 hs hv2 hd hcmp hneq hd1 hd2 hv_nz1 hv_nz2 hv_nz3 hs_nz1 hs_nz2 hs_nz3 hs_nz4)
  refine finish_xt_chamber ⟨hM0.1, hM0.2.1⟩ ⟨hM1.1, hM1.2.1⟩ ⟨hM2.1, hM2.2.1⟩
    ⟨hM3.1, hM3.2.1⟩ ⟨hM4.1, hM4.2.1⟩ ⟨hM5.1, hM5.2.1⟩
    hL0.1 hL1.1 hL2.1 hL3.1 hR0.1 hR1.1 hR2.1 hR3.1 1 1 0 ?_
  simp only [leftPath, rightPath, step₁₂₃, step₁₂₄, step₁₃₄, step₂₃₄, onTriple, readTriple,
    Function.update_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Fin.isValue, Fin.reduceEq, ↓reduceIte]
  exact pgl2_of_ord_neK hL2.2.1 hR3.2.2.1 1 0 (by dsimp; omega)

set_option linter.unusedVariables false in
private theorem c1b_Bp_eq1_M0_cond {K : Type u} [Field K] [CharZero K]
    (v₁ v₂ v₃ : ℤ) {c₁ c₂ s : K}
    (hc1 : c₁ ≠ 0) (hc2 : c₂ ≠ 0) (hs : s ≠ 0)
    (hv2 : 0 ≤ v₂)
    (hv3 : v₃ = v₁ + v₂ + 2)
    (hneq : v₁ ≠ v₂)
    (hd1 : v₁ ≠ -1)
    (hd2 : v₁ + v₂ + 2 ≠ 0)
    (hd3 : v₁ + 2 * v₂ + 3 ≠ 0)
    (hv_nz1 : ((v₁ : K) + (1 : K)) ≠ 0)
    (hv_nz2 : ((v₁ : K) + ((2 : K) * (v₂ : K)) + (3 : K)) ≠ 0)
    (hv_nz3 : ((v₁ : K) - (v₂ : K)) ≠ 0)
    (hv_nz4 : ((v₁ : K) + (v₂ : K) + (2 : K)) ≠ 0)
    (hs_nz1 : (((3 : K) * c₁ * c₂ * s * ((v₁ : K) * (v₁ : K))) + ((6 : K) * c₁ * c₂ * s * (v₁ : K) * (v₂ : K)) + ((12 : K) * c₁ * c₂ * s * (v₁ : K)) + ((6 : K) * c₁ * c₂ * s * (v₂ : K)) + ((9 : K) * c₁ * c₂ * s) - (2 : K)) ≠ 0)
    (hs_nz2 : (((6 : K) * s * (v₁ : K)) + ((12 : K) * s * (v₂ : K)) + ((18 : K) * s) + (v₁ : K) + (v₂ : K) + (2 : K)) ≠ 0)
    (hs_nz3 : (((9 : K) * s) - (2 : K)) ≠ 0)
    (hs_nz4 : ((c₁ * c₂ * s * ((v₁ : K) * (v₁ : K))) + ((2 : K) * c₁ * c₂ * s * (v₁ : K) * (v₂ : K)) + ((4 : K) * c₁ * c₂ * s * (v₁ : K)) + ((2 : K) * c₁ * c₂ * s * (v₂ : K)) + ((3 : K) * c₁ * c₂ * s) + (1 : K)) ≠ 0)
    (hs_nz5 : ((c₁ * c₂ * s * ((v₁ : K) * (v₁ : K))) + ((2 : K) * c₁ * c₂ * s * (v₁ : K) * (v₂ : K)) + ((4 : K) * c₁ * c₂ * s * (v₁ : K)) + ((2 : K) * c₁ * c₂ * s * (v₂ : K)) + ((3 : K) * c₁ * c₂ * s) - (1 : K)) ≠ 0) :
    XTCondQ (.XE (.TE 0)) 0 ((v₂) * 1 + (-v₂)) ⟨4, 0, [1]⟩ ⟨4, 0, [c₂ * ((((1 : K)) / (c₂)))]⟩ ∧
    XTCondQ (.XL) (match (.XE (.TE 0) : XTMode) with | .XL => 0 | .XR => (v₂) * 1 + (-v₂) | .XE _ => 0) ((v₁ + v₂ + 2) * 1 + (-v₁ - 1))
      (xtAddJ (.XE (.TE 0)) ⟨4, 0, [1]⟩ ⟨4, 0, [c₂ * ((((1 : K)) / (c₂)))]⟩) ⟨4, 1, [s]⟩ ∧
    JPDivOK ⟨4, 0, [-((c₁) * ((((1 : K)) / (c₂))))]⟩ (xtAddJ (.XL) (xtAddJ (.XE (.TE 0)) ⟨4, 0, [1]⟩ ⟨4, 0, [c₂ * ((((1 : K)) / (c₂)))]⟩) ⟨4, 1, [s]⟩) ⟨4, 0, [(((-c₁)) / ((2 : K) * c₂))]⟩ ∧
    JPDivOK (jpMul ⟨4, 1, [s]⟩ ⟨4, 0, [(((-c₁)) / ((2 : K) * c₂))]⟩) ⟨4, 0, [(((1 : K)) / (c₂))]⟩ ⟨3, 1, [(((-c₁ * s)) / ((2 : K)))]⟩ := by
  try generalize h__d5 : (((3 : K) * c₁ * c₂ * s * ((v₁ : K) * (v₁ : K))) + ((6 : K) * c₁ * c₂ * s * (v₁ : K) * (v₂ : K)) + ((12 : K) * c₁ * c₂ * s * (v₁ : K)) + ((6 : K) * c₁ * c₂ * s * (v₂ : K)) + ((9 : K) * c₁ * c₂ * s) - (2 : K)) = d__5 at *
  try generalize h__d8 : ((c₁ * c₂ * s * ((v₁ : K) * (v₁ : K))) + ((2 : K) * c₁ * c₂ * s * (v₁ : K) * (v₂ : K)) + ((4 : K) * c₁ * c₂ * s * (v₁ : K)) + ((2 : K) * c₁ * c₂ * s * (v₂ : K)) + ((3 : K) * c₁ * c₂ * s) + (1 : K)) = d__8 at *
  try generalize h__d9 : ((c₁ * c₂ * s * ((v₁ : K) * (v₁ : K))) + ((2 : K) * c₁ * c₂ * s * (v₁ : K) * (v₂ : K)) + ((4 : K) * c₁ * c₂ * s * (v₁ : K)) + ((2 : K) * c₁ * c₂ * s * (v₂ : K)) + ((3 : K) * c₁ * c₂ * s) - (1 : K)) = d__9 at *
  try generalize h__d6 : (((6 : K) * s * (v₁ : K)) + ((12 : K) * s * (v₂ : K)) + ((18 : K) * s) + (v₁ : K) + (v₂ : K) + (2 : K)) = d__6 at *
  try generalize h__d2 : ((v₁ : K) + ((2 : K) * (v₂ : K)) + (3 : K)) = d__2 at *
  try generalize h__d4 : ((v₁ : K) + (v₂ : K) + (2 : K)) = d__4 at *
  try generalize h__d7 : (((9 : K) * s) - (2 : K)) = d__7 at *
  try generalize h__d3 : ((v₁ : K) - (v₂ : K)) = d__3 at *
  try generalize h__d1 : ((v₁ : K) + (1 : K)) = d__1 at *
  refine ⟨⟨by b1_om, by b1_om, by b1_om, by b1_zto, by b1_nz_goal (by norm_num : (2 : K) ≠ 0)⟩, (by b1_om),
    ⟨by b1_om, by b1_nz_goal (by norm_num : (2 : K) ≠ 0), by b1_om, by b1_om, by b1_eq⟩,
    ⟨by b1_om, by b1_nz_goal (div_ne_zero ((by norm_num : (1 : K) ≠ 0)) (hc2)), by b1_om, by b1_om, by b1_eq⟩⟩

set_option linter.unusedVariables false in
private theorem c1b_Bp_eq1_M1_cond {K : Type u} [Field K] [CharZero K]
    (v₁ v₂ v₃ : ℤ) {c₁ c₂ s : K}
    (hc1 : c₁ ≠ 0) (hc2 : c₂ ≠ 0) (hs : s ≠ 0)
    (hv2 : 0 ≤ v₂)
    (hv3 : v₃ = v₁ + v₂ + 2)
    (hneq : v₁ ≠ v₂)
    (hd1 : v₁ ≠ -1)
    (hd2 : v₁ + v₂ + 2 ≠ 0)
    (hd3 : v₁ + 2 * v₂ + 3 ≠ 0)
    (hv_nz1 : ((v₁ : K) + (1 : K)) ≠ 0)
    (hv_nz2 : ((v₁ : K) + ((2 : K) * (v₂ : K)) + (3 : K)) ≠ 0)
    (hv_nz3 : ((v₁ : K) - (v₂ : K)) ≠ 0)
    (hv_nz4 : ((v₁ : K) + (v₂ : K) + (2 : K)) ≠ 0)
    (hs_nz1 : (((3 : K) * c₁ * c₂ * s * ((v₁ : K) * (v₁ : K))) + ((6 : K) * c₁ * c₂ * s * (v₁ : K) * (v₂ : K)) + ((12 : K) * c₁ * c₂ * s * (v₁ : K)) + ((6 : K) * c₁ * c₂ * s * (v₂ : K)) + ((9 : K) * c₁ * c₂ * s) - (2 : K)) ≠ 0)
    (hs_nz2 : (((6 : K) * s * (v₁ : K)) + ((12 : K) * s * (v₂ : K)) + ((18 : K) * s) + (v₁ : K) + (v₂ : K) + (2 : K)) ≠ 0)
    (hs_nz3 : (((9 : K) * s) - (2 : K)) ≠ 0)
    (hs_nz4 : ((c₁ * c₂ * s * ((v₁ : K) * (v₁ : K))) + ((2 : K) * c₁ * c₂ * s * (v₁ : K) * (v₂ : K)) + ((4 : K) * c₁ * c₂ * s * (v₁ : K)) + ((2 : K) * c₁ * c₂ * s * (v₂ : K)) + ((3 : K) * c₁ * c₂ * s) + (1 : K)) ≠ 0)
    (hs_nz5 : ((c₁ * c₂ * s * ((v₁ : K) * (v₁ : K))) + ((2 : K) * c₁ * c₂ * s * (v₁ : K) * (v₂ : K)) + ((4 : K) * c₁ * c₂ * s * (v₁ : K)) + ((2 : K) * c₁ * c₂ * s * (v₂ : K)) + ((3 : K) * c₁ * c₂ * s) - (1 : K)) ≠ 0) :
    XTCondQ (.XE (.TE 0)) 0 ((v₂) * 1 + (-v₂)) ⟨4, 0, [1]⟩ ⟨4, 0, [c₂ * ((((2 : K)) / (c₂)))]⟩ ∧
    XTCondQ (.XL) (match (.XE (.TE 0) : XTMode) with | .XL => 0 | .XR => (v₂) * 1 + (-v₂) | .XE _ => 0) ((v₁ + v₂ + 2) * 1 + (-v₁ - 1))
      (xtAddJ (.XE (.TE 0)) ⟨4, 0, [1]⟩ ⟨4, 0, [c₂ * ((((2 : K)) / (c₂)))]⟩) ⟨4, 1, [(1 : K)]⟩ ∧
    JPDivOK ⟨4, 0, [-((c₁) * ((((2 : K)) / (c₂))))]⟩ (xtAddJ (.XL) (xtAddJ (.XE (.TE 0)) ⟨4, 0, [1]⟩ ⟨4, 0, [c₂ * ((((2 : K)) / (c₂)))]⟩) ⟨4, 1, [(1 : K)]⟩) ⟨4, 0, [(((-(2 : K) * c₁)) / ((3 : K) * c₂))]⟩ ∧
    JPDivOK (jpMul ⟨4, 1, [(1 : K)]⟩ ⟨4, 0, [(((-(2 : K) * c₁)) / ((3 : K) * c₂))]⟩) ⟨4, 0, [(((2 : K)) / (c₂))]⟩ ⟨4, 1, [(((-c₁)) / ((3 : K)))]⟩ := by
  try generalize h__d5 : (((3 : K) * c₁ * c₂ * s * ((v₁ : K) * (v₁ : K))) + ((6 : K) * c₁ * c₂ * s * (v₁ : K) * (v₂ : K)) + ((12 : K) * c₁ * c₂ * s * (v₁ : K)) + ((6 : K) * c₁ * c₂ * s * (v₂ : K)) + ((9 : K) * c₁ * c₂ * s) - (2 : K)) = d__5 at *
  try generalize h__d8 : ((c₁ * c₂ * s * ((v₁ : K) * (v₁ : K))) + ((2 : K) * c₁ * c₂ * s * (v₁ : K) * (v₂ : K)) + ((4 : K) * c₁ * c₂ * s * (v₁ : K)) + ((2 : K) * c₁ * c₂ * s * (v₂ : K)) + ((3 : K) * c₁ * c₂ * s) + (1 : K)) = d__8 at *
  try generalize h__d9 : ((c₁ * c₂ * s * ((v₁ : K) * (v₁ : K))) + ((2 : K) * c₁ * c₂ * s * (v₁ : K) * (v₂ : K)) + ((4 : K) * c₁ * c₂ * s * (v₁ : K)) + ((2 : K) * c₁ * c₂ * s * (v₂ : K)) + ((3 : K) * c₁ * c₂ * s) - (1 : K)) = d__9 at *
  try generalize h__d6 : (((6 : K) * s * (v₁ : K)) + ((12 : K) * s * (v₂ : K)) + ((18 : K) * s) + (v₁ : K) + (v₂ : K) + (2 : K)) = d__6 at *
  try generalize h__d2 : ((v₁ : K) + ((2 : K) * (v₂ : K)) + (3 : K)) = d__2 at *
  try generalize h__d4 : ((v₁ : K) + (v₂ : K) + (2 : K)) = d__4 at *
  try generalize h__d7 : (((9 : K) * s) - (2 : K)) = d__7 at *
  try generalize h__d3 : ((v₁ : K) - (v₂ : K)) = d__3 at *
  try generalize h__d1 : ((v₁ : K) + (1 : K)) = d__1 at *
  refine ⟨⟨by b1_om, by b1_om, by b1_om, by b1_zto, by b1_nz_goal (by norm_num : (3 : K) ≠ 0)⟩, (by b1_om),
    ⟨by b1_om, by b1_nz_goal (by norm_num : (3 : K) ≠ 0), by b1_om, by b1_om, by b1_eq⟩,
    ⟨by b1_om, by b1_nz_goal (div_ne_zero ((by norm_num : (2 : K) ≠ 0)) (hc2)), by b1_om, by b1_om, by b1_eq⟩⟩

set_option linter.unusedVariables false in
private theorem c1b_Bp_eq1_M2_cond {K : Type u} [Field K] [CharZero K]
    (v₁ v₂ v₃ : ℤ) {c₁ c₂ s : K}
    (hc1 : c₁ ≠ 0) (hc2 : c₂ ≠ 0) (hs : s ≠ 0)
    (hv2 : 0 ≤ v₂)
    (hv3 : v₃ = v₁ + v₂ + 2)
    (hneq : v₁ ≠ v₂)
    (hd1 : v₁ ≠ -1)
    (hd2 : v₁ + v₂ + 2 ≠ 0)
    (hd3 : v₁ + 2 * v₂ + 3 ≠ 0)
    (hv_nz1 : ((v₁ : K) + (1 : K)) ≠ 0)
    (hv_nz2 : ((v₁ : K) + ((2 : K) * (v₂ : K)) + (3 : K)) ≠ 0)
    (hv_nz3 : ((v₁ : K) - (v₂ : K)) ≠ 0)
    (hv_nz4 : ((v₁ : K) + (v₂ : K) + (2 : K)) ≠ 0)
    (hs_nz1 : (((3 : K) * c₁ * c₂ * s * ((v₁ : K) * (v₁ : K))) + ((6 : K) * c₁ * c₂ * s * (v₁ : K) * (v₂ : K)) + ((12 : K) * c₁ * c₂ * s * (v₁ : K)) + ((6 : K) * c₁ * c₂ * s * (v₂ : K)) + ((9 : K) * c₁ * c₂ * s) - (2 : K)) ≠ 0)
    (hs_nz2 : (((6 : K) * s * (v₁ : K)) + ((12 : K) * s * (v₂ : K)) + ((18 : K) * s) + (v₁ : K) + (v₂ : K) + (2 : K)) ≠ 0)
    (hs_nz3 : (((9 : K) * s) - (2 : K)) ≠ 0)
    (hs_nz4 : ((c₁ * c₂ * s * ((v₁ : K) * (v₁ : K))) + ((2 : K) * c₁ * c₂ * s * (v₁ : K) * (v₂ : K)) + ((4 : K) * c₁ * c₂ * s * (v₁ : K)) + ((2 : K) * c₁ * c₂ * s * (v₂ : K)) + ((3 : K) * c₁ * c₂ * s) + (1 : K)) ≠ 0)
    (hs_nz5 : ((c₁ * c₂ * s * ((v₁ : K) * (v₁ : K))) + ((2 : K) * c₁ * c₂ * s * (v₁ : K) * (v₂ : K)) + ((4 : K) * c₁ * c₂ * s * (v₁ : K)) + ((2 : K) * c₁ * c₂ * s * (v₂ : K)) + ((3 : K) * c₁ * c₂ * s) - (1 : K)) ≠ 0) :
    XTCondQ (.XE (.TE 0)) 0 ((v₂) * 1 + (-v₂)) ⟨4, 0, [1]⟩ ⟨4, 0, [c₂ * ((((1 : K)) / (c₂)))]⟩ ∧
    XTCondQ (.XL) (match (.XE (.TE 0) : XTMode) with | .XL => 0 | .XR => (v₂) * 1 + (-v₂) | .XE _ => 0) ((v₁ + v₂ + 2) * 1 + (-v₁ - 1))
      (xtAddJ (.XE (.TE 0)) ⟨4, 0, [1]⟩ ⟨4, 0, [c₂ * ((((1 : K)) / (c₂)))]⟩) ⟨4, 1, [(2 : K)]⟩ ∧
    JPDivOK ⟨4, 0, [-((c₁) * ((((1 : K)) / (c₂))))]⟩ (xtAddJ (.XL) (xtAddJ (.XE (.TE 0)) ⟨4, 0, [1]⟩ ⟨4, 0, [c₂ * ((((1 : K)) / (c₂)))]⟩) ⟨4, 1, [(2 : K)]⟩) ⟨4, 0, [(((-c₁)) / ((2 : K) * c₂))]⟩ ∧
    JPDivOK (jpMul ⟨4, 1, [(2 : K)]⟩ ⟨4, 0, [(((-c₁)) / ((2 : K) * c₂))]⟩) ⟨4, 0, [(((1 : K)) / (c₂))]⟩ ⟨4, 1, [(-c₁)]⟩ := by
  try generalize h__d5 : (((3 : K) * c₁ * c₂ * s * ((v₁ : K) * (v₁ : K))) + ((6 : K) * c₁ * c₂ * s * (v₁ : K) * (v₂ : K)) + ((12 : K) * c₁ * c₂ * s * (v₁ : K)) + ((6 : K) * c₁ * c₂ * s * (v₂ : K)) + ((9 : K) * c₁ * c₂ * s) - (2 : K)) = d__5 at *
  try generalize h__d8 : ((c₁ * c₂ * s * ((v₁ : K) * (v₁ : K))) + ((2 : K) * c₁ * c₂ * s * (v₁ : K) * (v₂ : K)) + ((4 : K) * c₁ * c₂ * s * (v₁ : K)) + ((2 : K) * c₁ * c₂ * s * (v₂ : K)) + ((3 : K) * c₁ * c₂ * s) + (1 : K)) = d__8 at *
  try generalize h__d9 : ((c₁ * c₂ * s * ((v₁ : K) * (v₁ : K))) + ((2 : K) * c₁ * c₂ * s * (v₁ : K) * (v₂ : K)) + ((4 : K) * c₁ * c₂ * s * (v₁ : K)) + ((2 : K) * c₁ * c₂ * s * (v₂ : K)) + ((3 : K) * c₁ * c₂ * s) - (1 : K)) = d__9 at *
  try generalize h__d6 : (((6 : K) * s * (v₁ : K)) + ((12 : K) * s * (v₂ : K)) + ((18 : K) * s) + (v₁ : K) + (v₂ : K) + (2 : K)) = d__6 at *
  try generalize h__d2 : ((v₁ : K) + ((2 : K) * (v₂ : K)) + (3 : K)) = d__2 at *
  try generalize h__d4 : ((v₁ : K) + (v₂ : K) + (2 : K)) = d__4 at *
  try generalize h__d7 : (((9 : K) * s) - (2 : K)) = d__7 at *
  try generalize h__d3 : ((v₁ : K) - (v₂ : K)) = d__3 at *
  try generalize h__d1 : ((v₁ : K) + (1 : K)) = d__1 at *
  refine ⟨⟨by b1_om, by b1_om, by b1_om, by b1_zto, by b1_nz_goal (by norm_num : (2 : K) ≠ 0)⟩, (by b1_om),
    ⟨by b1_om, by b1_nz_goal (by norm_num : (2 : K) ≠ 0), by b1_om, by b1_om, by b1_eq⟩,
    ⟨by b1_om, by b1_nz_goal (div_ne_zero ((by norm_num : (1 : K) ≠ 0)) (hc2)), by b1_om, by b1_om, by b1_eq⟩⟩

set_option linter.unusedVariables false in
private theorem c1b_Bp_eq1_M3_cond {K : Type u} [Field K] [CharZero K]
    (v₁ v₂ v₃ : ℤ) {c₁ c₂ s : K}
    (hc1 : c₁ ≠ 0) (hc2 : c₂ ≠ 0) (hs : s ≠ 0)
    (hv2 : 0 ≤ v₂)
    (hv3 : v₃ = v₁ + v₂ + 2)
    (hneq : v₁ ≠ v₂)
    (hd1 : v₁ ≠ -1)
    (hd2 : v₁ + v₂ + 2 ≠ 0)
    (hd3 : v₁ + 2 * v₂ + 3 ≠ 0)
    (hv_nz1 : ((v₁ : K) + (1 : K)) ≠ 0)
    (hv_nz2 : ((v₁ : K) + ((2 : K) * (v₂ : K)) + (3 : K)) ≠ 0)
    (hv_nz3 : ((v₁ : K) - (v₂ : K)) ≠ 0)
    (hv_nz4 : ((v₁ : K) + (v₂ : K) + (2 : K)) ≠ 0)
    (hs_nz1 : (((3 : K) * c₁ * c₂ * s * ((v₁ : K) * (v₁ : K))) + ((6 : K) * c₁ * c₂ * s * (v₁ : K) * (v₂ : K)) + ((12 : K) * c₁ * c₂ * s * (v₁ : K)) + ((6 : K) * c₁ * c₂ * s * (v₂ : K)) + ((9 : K) * c₁ * c₂ * s) - (2 : K)) ≠ 0)
    (hs_nz2 : (((6 : K) * s * (v₁ : K)) + ((12 : K) * s * (v₂ : K)) + ((18 : K) * s) + (v₁ : K) + (v₂ : K) + (2 : K)) ≠ 0)
    (hs_nz3 : (((9 : K) * s) - (2 : K)) ≠ 0)
    (hs_nz4 : ((c₁ * c₂ * s * ((v₁ : K) * (v₁ : K))) + ((2 : K) * c₁ * c₂ * s * (v₁ : K) * (v₂ : K)) + ((4 : K) * c₁ * c₂ * s * (v₁ : K)) + ((2 : K) * c₁ * c₂ * s * (v₂ : K)) + ((3 : K) * c₁ * c₂ * s) + (1 : K)) ≠ 0)
    (hs_nz5 : ((c₁ * c₂ * s * ((v₁ : K) * (v₁ : K))) + ((2 : K) * c₁ * c₂ * s * (v₁ : K) * (v₂ : K)) + ((4 : K) * c₁ * c₂ * s * (v₁ : K)) + ((2 : K) * c₁ * c₂ * s * (v₂ : K)) + ((3 : K) * c₁ * c₂ * s) - (1 : K)) ≠ 0) :
    XTCondQ (.XE (.TE 0)) 0 ((v₂) * 1 + (-v₂)) ⟨4, 0, [1]⟩ ⟨4, 0, [c₂ * ((((3 : K)) / (c₂)))]⟩ ∧
    XTCondQ (.XL) (match (.XE (.TE 0) : XTMode) with | .XL => 0 | .XR => (v₂) * 1 + (-v₂) | .XE _ => 0) ((v₁ + v₂ + 2) * 1 + (-v₁ - 1))
      (xtAddJ (.XE (.TE 0)) ⟨4, 0, [1]⟩ ⟨4, 0, [c₂ * ((((3 : K)) / (c₂)))]⟩) ⟨4, 1, [(1 : K)]⟩ ∧
    JPDivOK ⟨4, 0, [-((c₁) * ((((3 : K)) / (c₂))))]⟩ (xtAddJ (.XL) (xtAddJ (.XE (.TE 0)) ⟨4, 0, [1]⟩ ⟨4, 0, [c₂ * ((((3 : K)) / (c₂)))]⟩) ⟨4, 1, [(1 : K)]⟩) ⟨4, 0, [(((-(3 : K) * c₁)) / ((4 : K) * c₂))]⟩ ∧
    JPDivOK (jpMul ⟨4, 1, [(1 : K)]⟩ ⟨4, 0, [(((-(3 : K) * c₁)) / ((4 : K) * c₂))]⟩) ⟨4, 0, [(((3 : K)) / (c₂))]⟩ ⟨4, 1, [(((-c₁)) / ((4 : K)))]⟩ := by
  try generalize h__d5 : (((3 : K) * c₁ * c₂ * s * ((v₁ : K) * (v₁ : K))) + ((6 : K) * c₁ * c₂ * s * (v₁ : K) * (v₂ : K)) + ((12 : K) * c₁ * c₂ * s * (v₁ : K)) + ((6 : K) * c₁ * c₂ * s * (v₂ : K)) + ((9 : K) * c₁ * c₂ * s) - (2 : K)) = d__5 at *
  try generalize h__d8 : ((c₁ * c₂ * s * ((v₁ : K) * (v₁ : K))) + ((2 : K) * c₁ * c₂ * s * (v₁ : K) * (v₂ : K)) + ((4 : K) * c₁ * c₂ * s * (v₁ : K)) + ((2 : K) * c₁ * c₂ * s * (v₂ : K)) + ((3 : K) * c₁ * c₂ * s) + (1 : K)) = d__8 at *
  try generalize h__d9 : ((c₁ * c₂ * s * ((v₁ : K) * (v₁ : K))) + ((2 : K) * c₁ * c₂ * s * (v₁ : K) * (v₂ : K)) + ((4 : K) * c₁ * c₂ * s * (v₁ : K)) + ((2 : K) * c₁ * c₂ * s * (v₂ : K)) + ((3 : K) * c₁ * c₂ * s) - (1 : K)) = d__9 at *
  try generalize h__d6 : (((6 : K) * s * (v₁ : K)) + ((12 : K) * s * (v₂ : K)) + ((18 : K) * s) + (v₁ : K) + (v₂ : K) + (2 : K)) = d__6 at *
  try generalize h__d2 : ((v₁ : K) + ((2 : K) * (v₂ : K)) + (3 : K)) = d__2 at *
  try generalize h__d4 : ((v₁ : K) + (v₂ : K) + (2 : K)) = d__4 at *
  try generalize h__d7 : (((9 : K) * s) - (2 : K)) = d__7 at *
  try generalize h__d3 : ((v₁ : K) - (v₂ : K)) = d__3 at *
  try generalize h__d1 : ((v₁ : K) + (1 : K)) = d__1 at *
  refine ⟨⟨by b1_om, by b1_om, by b1_om, by b1_zto, by b1_nz_goal (by norm_num : (4 : K) ≠ 0)⟩, (by b1_om),
    ⟨by b1_om, by b1_nz_goal (by norm_num : (4 : K) ≠ 0), by b1_om, by b1_om, by b1_eq⟩,
    ⟨by b1_om, by b1_nz_goal (div_ne_zero ((by norm_num : (3 : K) ≠ 0)) (hc2)), by b1_om, by b1_om, by b1_eq⟩⟩

set_option linter.unusedVariables false in
private theorem c1b_Bp_eq1_M4_cond {K : Type u} [Field K] [CharZero K]
    (v₁ v₂ v₃ : ℤ) {c₁ c₂ s : K}
    (hc1 : c₁ ≠ 0) (hc2 : c₂ ≠ 0) (hs : s ≠ 0)
    (hv2 : 0 ≤ v₂)
    (hv3 : v₃ = v₁ + v₂ + 2)
    (hneq : v₁ ≠ v₂)
    (hd1 : v₁ ≠ -1)
    (hd2 : v₁ + v₂ + 2 ≠ 0)
    (hd3 : v₁ + 2 * v₂ + 3 ≠ 0)
    (hv_nz1 : ((v₁ : K) + (1 : K)) ≠ 0)
    (hv_nz2 : ((v₁ : K) + ((2 : K) * (v₂ : K)) + (3 : K)) ≠ 0)
    (hv_nz3 : ((v₁ : K) - (v₂ : K)) ≠ 0)
    (hv_nz4 : ((v₁ : K) + (v₂ : K) + (2 : K)) ≠ 0)
    (hs_nz1 : (((3 : K) * c₁ * c₂ * s * ((v₁ : K) * (v₁ : K))) + ((6 : K) * c₁ * c₂ * s * (v₁ : K) * (v₂ : K)) + ((12 : K) * c₁ * c₂ * s * (v₁ : K)) + ((6 : K) * c₁ * c₂ * s * (v₂ : K)) + ((9 : K) * c₁ * c₂ * s) - (2 : K)) ≠ 0)
    (hs_nz2 : (((6 : K) * s * (v₁ : K)) + ((12 : K) * s * (v₂ : K)) + ((18 : K) * s) + (v₁ : K) + (v₂ : K) + (2 : K)) ≠ 0)
    (hs_nz3 : (((9 : K) * s) - (2 : K)) ≠ 0)
    (hs_nz4 : ((c₁ * c₂ * s * ((v₁ : K) * (v₁ : K))) + ((2 : K) * c₁ * c₂ * s * (v₁ : K) * (v₂ : K)) + ((4 : K) * c₁ * c₂ * s * (v₁ : K)) + ((2 : K) * c₁ * c₂ * s * (v₂ : K)) + ((3 : K) * c₁ * c₂ * s) + (1 : K)) ≠ 0)
    (hs_nz5 : ((c₁ * c₂ * s * ((v₁ : K) * (v₁ : K))) + ((2 : K) * c₁ * c₂ * s * (v₁ : K) * (v₂ : K)) + ((4 : K) * c₁ * c₂ * s * (v₁ : K)) + ((2 : K) * c₁ * c₂ * s * (v₂ : K)) + ((3 : K) * c₁ * c₂ * s) - (1 : K)) ≠ 0) :
    XTCondQ (.XE (.TE 0)) 0 ((v₂) * 1 + (-v₂)) ⟨4, 0, [1]⟩ ⟨4, 0, [c₂ * ((((1 : K)) / (c₂)))]⟩ ∧
    XTCondQ (.XL) (match (.XE (.TE 0) : XTMode) with | .XL => 0 | .XR => (v₂) * 1 + (-v₂) | .XE _ => 0) ((v₁ + v₂ + 2) * 1 + (-v₁ - 1))
      (xtAddJ (.XE (.TE 0)) ⟨4, 0, [1]⟩ ⟨4, 0, [c₂ * ((((1 : K)) / (c₂)))]⟩) ⟨4, 1, [(3 : K)]⟩ ∧
    JPDivOK ⟨4, 0, [-((c₁) * ((((1 : K)) / (c₂))))]⟩ (xtAddJ (.XL) (xtAddJ (.XE (.TE 0)) ⟨4, 0, [1]⟩ ⟨4, 0, [c₂ * ((((1 : K)) / (c₂)))]⟩) ⟨4, 1, [(3 : K)]⟩) ⟨4, 0, [(((-c₁)) / ((2 : K) * c₂))]⟩ ∧
    JPDivOK (jpMul ⟨4, 1, [(3 : K)]⟩ ⟨4, 0, [(((-c₁)) / ((2 : K) * c₂))]⟩) ⟨4, 0, [(((1 : K)) / (c₂))]⟩ ⟨4, 1, [(((-(3 : K) * c₁)) / ((2 : K)))]⟩ := by
  try generalize h__d5 : (((3 : K) * c₁ * c₂ * s * ((v₁ : K) * (v₁ : K))) + ((6 : K) * c₁ * c₂ * s * (v₁ : K) * (v₂ : K)) + ((12 : K) * c₁ * c₂ * s * (v₁ : K)) + ((6 : K) * c₁ * c₂ * s * (v₂ : K)) + ((9 : K) * c₁ * c₂ * s) - (2 : K)) = d__5 at *
  try generalize h__d8 : ((c₁ * c₂ * s * ((v₁ : K) * (v₁ : K))) + ((2 : K) * c₁ * c₂ * s * (v₁ : K) * (v₂ : K)) + ((4 : K) * c₁ * c₂ * s * (v₁ : K)) + ((2 : K) * c₁ * c₂ * s * (v₂ : K)) + ((3 : K) * c₁ * c₂ * s) + (1 : K)) = d__8 at *
  try generalize h__d9 : ((c₁ * c₂ * s * ((v₁ : K) * (v₁ : K))) + ((2 : K) * c₁ * c₂ * s * (v₁ : K) * (v₂ : K)) + ((4 : K) * c₁ * c₂ * s * (v₁ : K)) + ((2 : K) * c₁ * c₂ * s * (v₂ : K)) + ((3 : K) * c₁ * c₂ * s) - (1 : K)) = d__9 at *
  try generalize h__d6 : (((6 : K) * s * (v₁ : K)) + ((12 : K) * s * (v₂ : K)) + ((18 : K) * s) + (v₁ : K) + (v₂ : K) + (2 : K)) = d__6 at *
  try generalize h__d2 : ((v₁ : K) + ((2 : K) * (v₂ : K)) + (3 : K)) = d__2 at *
  try generalize h__d4 : ((v₁ : K) + (v₂ : K) + (2 : K)) = d__4 at *
  try generalize h__d7 : (((9 : K) * s) - (2 : K)) = d__7 at *
  try generalize h__d3 : ((v₁ : K) - (v₂ : K)) = d__3 at *
  try generalize h__d1 : ((v₁ : K) + (1 : K)) = d__1 at *
  refine ⟨⟨by b1_om, by b1_om, by b1_om, by b1_zto, by b1_nz_goal (by norm_num : (2 : K) ≠ 0)⟩, (by b1_om),
    ⟨by b1_om, by b1_nz_goal (by norm_num : (2 : K) ≠ 0), by b1_om, by b1_om, by b1_eq⟩,
    ⟨by b1_om, by b1_nz_goal (div_ne_zero ((by norm_num : (1 : K) ≠ 0)) (hc2)), by b1_om, by b1_om, by b1_eq⟩⟩

set_option linter.unusedVariables false in
private theorem c1b_Bp_eq1_M5_cond {K : Type u} [Field K] [CharZero K]
    (v₁ v₂ v₃ : ℤ) {c₁ c₂ s : K}
    (hc1 : c₁ ≠ 0) (hc2 : c₂ ≠ 0) (hs : s ≠ 0)
    (hv2 : 0 ≤ v₂)
    (hv3 : v₃ = v₁ + v₂ + 2)
    (hneq : v₁ ≠ v₂)
    (hd1 : v₁ ≠ -1)
    (hd2 : v₁ + v₂ + 2 ≠ 0)
    (hd3 : v₁ + 2 * v₂ + 3 ≠ 0)
    (hv_nz1 : ((v₁ : K) + (1 : K)) ≠ 0)
    (hv_nz2 : ((v₁ : K) + ((2 : K) * (v₂ : K)) + (3 : K)) ≠ 0)
    (hv_nz3 : ((v₁ : K) - (v₂ : K)) ≠ 0)
    (hv_nz4 : ((v₁ : K) + (v₂ : K) + (2 : K)) ≠ 0)
    (hs_nz1 : (((3 : K) * c₁ * c₂ * s * ((v₁ : K) * (v₁ : K))) + ((6 : K) * c₁ * c₂ * s * (v₁ : K) * (v₂ : K)) + ((12 : K) * c₁ * c₂ * s * (v₁ : K)) + ((6 : K) * c₁ * c₂ * s * (v₂ : K)) + ((9 : K) * c₁ * c₂ * s) - (2 : K)) ≠ 0)
    (hs_nz2 : (((6 : K) * s * (v₁ : K)) + ((12 : K) * s * (v₂ : K)) + ((18 : K) * s) + (v₁ : K) + (v₂ : K) + (2 : K)) ≠ 0)
    (hs_nz3 : (((9 : K) * s) - (2 : K)) ≠ 0)
    (hs_nz4 : ((c₁ * c₂ * s * ((v₁ : K) * (v₁ : K))) + ((2 : K) * c₁ * c₂ * s * (v₁ : K) * (v₂ : K)) + ((4 : K) * c₁ * c₂ * s * (v₁ : K)) + ((2 : K) * c₁ * c₂ * s * (v₂ : K)) + ((3 : K) * c₁ * c₂ * s) + (1 : K)) ≠ 0)
    (hs_nz5 : ((c₁ * c₂ * s * ((v₁ : K) * (v₁ : K))) + ((2 : K) * c₁ * c₂ * s * (v₁ : K) * (v₂ : K)) + ((4 : K) * c₁ * c₂ * s * (v₁ : K)) + ((2 : K) * c₁ * c₂ * s * (v₂ : K)) + ((3 : K) * c₁ * c₂ * s) - (1 : K)) ≠ 0) :
    XTCondQ (.XE (.TE 0)) 0 ((v₂) * 1 + (-v₂)) ⟨4, 0, [1]⟩ ⟨4, 0, [c₂ * ((((2 : K)) / (c₂)))]⟩ ∧
    XTCondQ (.XL) (match (.XE (.TE 0) : XTMode) with | .XL => 0 | .XR => (v₂) * 1 + (-v₂) | .XE _ => 0) ((v₁ + v₂ + 2) * 1 + (-v₁ - 1))
      (xtAddJ (.XE (.TE 0)) ⟨4, 0, [1]⟩ ⟨4, 0, [c₂ * ((((2 : K)) / (c₂)))]⟩) ⟨4, 1, [(3 : K)]⟩ ∧
    JPDivOK ⟨4, 0, [-((c₁) * ((((2 : K)) / (c₂))))]⟩ (xtAddJ (.XL) (xtAddJ (.XE (.TE 0)) ⟨4, 0, [1]⟩ ⟨4, 0, [c₂ * ((((2 : K)) / (c₂)))]⟩) ⟨4, 1, [(3 : K)]⟩) ⟨4, 0, [(((-(2 : K) * c₁)) / ((3 : K) * c₂))]⟩ ∧
    JPDivOK (jpMul ⟨4, 1, [(3 : K)]⟩ ⟨4, 0, [(((-(2 : K) * c₁)) / ((3 : K) * c₂))]⟩) ⟨4, 0, [(((2 : K)) / (c₂))]⟩ ⟨4, 1, [(-c₁)]⟩ := by
  try generalize h__d5 : (((3 : K) * c₁ * c₂ * s * ((v₁ : K) * (v₁ : K))) + ((6 : K) * c₁ * c₂ * s * (v₁ : K) * (v₂ : K)) + ((12 : K) * c₁ * c₂ * s * (v₁ : K)) + ((6 : K) * c₁ * c₂ * s * (v₂ : K)) + ((9 : K) * c₁ * c₂ * s) - (2 : K)) = d__5 at *
  try generalize h__d8 : ((c₁ * c₂ * s * ((v₁ : K) * (v₁ : K))) + ((2 : K) * c₁ * c₂ * s * (v₁ : K) * (v₂ : K)) + ((4 : K) * c₁ * c₂ * s * (v₁ : K)) + ((2 : K) * c₁ * c₂ * s * (v₂ : K)) + ((3 : K) * c₁ * c₂ * s) + (1 : K)) = d__8 at *
  try generalize h__d9 : ((c₁ * c₂ * s * ((v₁ : K) * (v₁ : K))) + ((2 : K) * c₁ * c₂ * s * (v₁ : K) * (v₂ : K)) + ((4 : K) * c₁ * c₂ * s * (v₁ : K)) + ((2 : K) * c₁ * c₂ * s * (v₂ : K)) + ((3 : K) * c₁ * c₂ * s) - (1 : K)) = d__9 at *
  try generalize h__d6 : (((6 : K) * s * (v₁ : K)) + ((12 : K) * s * (v₂ : K)) + ((18 : K) * s) + (v₁ : K) + (v₂ : K) + (2 : K)) = d__6 at *
  try generalize h__d2 : ((v₁ : K) + ((2 : K) * (v₂ : K)) + (3 : K)) = d__2 at *
  try generalize h__d4 : ((v₁ : K) + (v₂ : K) + (2 : K)) = d__4 at *
  try generalize h__d7 : (((9 : K) * s) - (2 : K)) = d__7 at *
  try generalize h__d3 : ((v₁ : K) - (v₂ : K)) = d__3 at *
  try generalize h__d1 : ((v₁ : K) + (1 : K)) = d__1 at *
  refine ⟨⟨by b1_om, by b1_om, by b1_om, by b1_zto, by b1_nz_goal (by norm_num : (3 : K) ≠ 0)⟩, (by b1_om),
    ⟨by b1_om, by b1_nz_goal (by norm_num : (3 : K) ≠ 0), by b1_om, by b1_om, by b1_eq⟩,
    ⟨by b1_om, by b1_nz_goal (div_ne_zero ((by norm_num : (2 : K) ≠ 0)) (hc2)), by b1_om, by b1_om, by b1_eq⟩⟩

set_option linter.unusedVariables false in
set_option maxHeartbeats 2400000 in
private theorem c1b_Bp_eq1_L0_cond {K : Type u} [Field K] [CharZero K]
    (v₁ v₂ v₃ : ℤ) {c₁ c₂ s : K}
    (hc1 : c₁ ≠ 0) (hc2 : c₂ ≠ 0) (hs : s ≠ 0)
    (hv2 : 0 ≤ v₂)
    (hv3 : v₃ = v₁ + v₂ + 2)
    (hneq : v₁ ≠ v₂)
    (hd1 : v₁ ≠ -1)
    (hd2 : v₁ + v₂ + 2 ≠ 0)
    (hd3 : v₁ + 2 * v₂ + 3 ≠ 0)
    (hv_nz1 : ((v₁ : K) + (1 : K)) ≠ 0)
    (hv_nz2 : ((v₁ : K) + ((2 : K) * (v₂ : K)) + (3 : K)) ≠ 0)
    (hv_nz3 : ((v₁ : K) - (v₂ : K)) ≠ 0)
    (hv_nz4 : ((v₁ : K) + (v₂ : K) + (2 : K)) ≠ 0)
    (hs_nz1 : (((3 : K) * c₁ * c₂ * s * ((v₁ : K) * (v₁ : K))) + ((6 : K) * c₁ * c₂ * s * (v₁ : K) * (v₂ : K)) + ((12 : K) * c₁ * c₂ * s * (v₁ : K)) + ((6 : K) * c₁ * c₂ * s * (v₂ : K)) + ((9 : K) * c₁ * c₂ * s) - (2 : K)) ≠ 0)
    (hs_nz2 : (((6 : K) * s * (v₁ : K)) + ((12 : K) * s * (v₂ : K)) + ((18 : K) * s) + (v₁ : K) + (v₂ : K) + (2 : K)) ≠ 0)
    (hs_nz3 : (((9 : K) * s) - (2 : K)) ≠ 0)
    (hs_nz4 : ((c₁ * c₂ * s * ((v₁ : K) * (v₁ : K))) + ((2 : K) * c₁ * c₂ * s * (v₁ : K) * (v₂ : K)) + ((4 : K) * c₁ * c₂ * s * (v₁ : K)) + ((2 : K) * c₁ * c₂ * s * (v₂ : K)) + ((3 : K) * c₁ * c₂ * s) + (1 : K)) ≠ 0)
    (hs_nz5 : ((c₁ * c₂ * s * ((v₁ : K) * (v₁ : K))) + ((2 : K) * c₁ * c₂ * s * (v₁ : K) * (v₂ : K)) + ((4 : K) * c₁ * c₂ * s * (v₁ : K)) + ((2 : K) * c₁ * c₂ * s * (v₂ : K)) + ((3 : K) * c₁ * c₂ * s) - (1 : K)) ≠ 0) :
    B1StepStgCond ⟨.XE (.TL), .XR, .XE (.TL), .XL, .XL, .XE (.TR), .XL, .XL, .XR, .XE (.TE 0), .XE (.TE 1), .XL, .XR, .XL, .XL, .XL⟩ (v₁) (v₂) (v₁ + v₂ + 2) (c₁) c₂
      ⟨(-v₁ - 1), 0, (-v₂), (v₁ - v₂)⟩ ⟨(-v₁ - 1), 0, (-v₂), (v₁ - v₂)⟩ ⟨(-v₁ - 1), 0, (-v₂), (v₁ - v₂)⟩
      ⟨⟨4, 1, [s]⟩, ⟨3, 1, [(((-c₁ * s)) / ((2 : K)))]⟩, ⟨4, 0, [(((1 : K)) / (c₂))]⟩, ⟨4, 0, [(((-c₁)) / ((2 : K) * c₂))]⟩⟩
      ⟨⟨4, 1, [(1 : K)]⟩, ⟨4, 1, [(((-c₁)) / ((3 : K)))]⟩, ⟨4, 0, [(((2 : K)) / (c₂))]⟩, ⟨4, 0, [(((-(2 : K) * c₁)) / ((3 : K) * c₂))]⟩⟩
      ⟨⟨4, 1, [(2 : K)]⟩, ⟨4, 1, [(-c₁)]⟩, ⟨4, 0, [(((1 : K)) / (c₂))]⟩, ⟨4, 0, [(((-c₁)) / ((2 : K) * c₂))]⟩⟩
      ⟨(-2 * v₁ + v₃ - 2), (-v₁ + v₃ - 1), (-v₁ - v₂ + v₃ - 1), (-v₂ + v₃ - 1)⟩ ⟨(-v₃), (v₁ + v₂ - v₃ + 2), (-2 * v₂ - 1), (v₁ - v₂)⟩ ⟨(-v₃), (v₁ - v₃ + 1), (-v₂), (v₁ - v₂)⟩
      ⟨⟨3, 1, [(((-c₁ * s)) / ((2 : K) * c₂))]⟩,
       ⟨3, 1, [(((-(2 : K) * c₁)) / ((3 : K) * c₂))]⟩,
       ⟨3, 1, [(((-c₁)) / (c₂))]⟩,
       ⟨2, 2, [s]⟩,
       ⟨2, 1, [(((2 : K)) / (c₂)), (((-(2 : K) * c₁ * s)) / (c₂))]⟩,
       ⟨3, 1, [(((-c₁ * s)) / (c₂ * c₂))]⟩,
       ⟨3, 0, [(((-c₁)) / ((2 : K) * c₂ * c₂)), (((c₁ * c₁ * s)) / ((2 : K) * c₂ * c₂))]⟩,
       ⟨3, 0, [(((c₁ * c₁)) / ((3 : K) * c₂ * c₂))]⟩,
       ⟨3, 3, [(((-c₁ * s)) / (c₂))]⟩,
       ⟨2, 1, [(((-c₁ * c₁ * c₁)) / ((3 : K) * c₂ * c₂ * c₂))]⟩,
       ⟨2, 2, [(((-c₁ * c₁ * c₁ * s)) / ((6 : K) * c₂ * c₂))]⟩,
       ⟨3, 3, [((((2 : K) * c₁ * c₁ * s)) / ((3 : K) * c₂))]⟩,
       ⟨3, 2, [(((-c₁ * c₁)) / ((3 : K) * c₂)), (((-c₁ * c₁ * c₁ * s)) / ((3 : K) * c₂))]⟩,
       ⟨3, 3, [(((-c₁ * c₁ * c₁ * s)) / ((3 : K) * c₂ * c₂ * c₂))]⟩,
       ⟨2, 2, [(((-c₁ * s)) / ((2 : K)))]⟩,
       ⟨2, 1, [(((-c₁)) / (c₂))]⟩,
       ⟨3, -1, [(((-c₂ * c₂)) / (c₁ * s)), (-c₂ * c₂)]⟩,
       ⟨3, 0, [(((-(2 : K) * c₁)) / ((3 : K)))]⟩,
       ⟨2, 0, [(1 : K), (-c₁ * s)]⟩,
       ⟨3, 0, [(1 : K), (c₁ * s)]⟩,
       ⟨3, 0, [(1 : K), (-c₁ * s)]⟩,
       ⟨2, 0, [c₁, (-(v₁ : K) * c₁ * c₁ * s)]⟩,
       ⟨1, 0, [c₂]⟩,
       ⟨1, 0, [(1 : K)]⟩,
       ⟨3, 0, [c₁, ((v₁ : K) * c₁ * c₁ * s), ((((v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * s * s - (v₁ : K) * c₁ * c₁ * c₁ * s * s)) / ((2 : K)))]⟩,
       ⟨3, 0, [c₂, ((v₂ : K) * c₁ * c₂ * s), ((((v₂ : K) * (v₂ : K) * c₁ * c₁ * c₂ * s * s - (v₂ : K) * c₁ * c₁ * c₂ * s * s)) / ((2 : K)))]⟩,
       ⟨1, 0, [(1 : K)]⟩,
       ⟨3, 0, [c₁, (-(v₁ : K) * c₁ * c₁ * s), ((((v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * s * s - (v₁ : K) * c₁ * c₁ * c₁ * s * s)) / ((2 : K)))]⟩,
       ⟨3, 0, [c₂, (-(v₂ : K) * c₁ * c₂ * s), ((((v₂ : K) * (v₂ : K) * c₁ * c₁ * c₂ * s * s - (v₂ : K) * c₁ * c₁ * c₂ * s * s)) / ((2 : K)))]⟩,
       ⟨2, 0, [(1 : K), (-(v₁ : K) * c₁ * s - (v₂ : K) * c₁ * s - (2 : K) * c₁ * s)]⟩,
       ⟨2, 1, [((((2 : K) * c₁)) / (c₂)), (((-(2 : K) * (v₁ : K) * c₁ * c₁ * s - (2 : K) * c₁ * c₁ * s)) / (c₂))]⟩,
       ⟨1, 1, [(2 : K)]⟩,
       ⟨1, 2, [((((2 : K) * c₁)) / (c₂))]⟩,
       ⟨3, 1, [(((-c₁ * c₁ * s)) / (c₂ * c₂)), (((-(v₁ : K) * c₁ * c₁ * c₁ * s * s)) / (c₂ * c₂)), (((-(v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * s * s * s + (v₁ : K) * c₁ * c₁ * c₁ * c₁ * s * s * s)) / ((2 : K) * c₂ * c₂))]⟩,
       ⟨3, 1, [(((-c₁ * s)) / (c₂)), (((-(v₂ : K) * c₁ * c₁ * s * s)) / (c₂)), (((-(v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * s * s * s + (v₂ : K) * c₁ * c₁ * c₁ * s * s * s)) / ((2 : K) * c₂))]⟩,
       ⟨2, 0, [(((c₁ * c₁)) / ((3 : K) * c₂ * c₂)), (((-(v₁ : K) * c₁ * c₁ * c₁ * s - (v₂ : K) * c₁ * c₁ * c₁ * s - (2 : K) * c₁ * c₁ * c₁ * s)) / ((3 : K) * c₂ * c₂))]⟩,
       ⟨3, 0, [(((-c₁ * c₁ * c₁)) / ((6 : K) * c₂ * c₂ * c₂)), ((((v₂ : K) * c₁ * c₁ * c₁ * c₁ * s + c₁ * c₁ * c₁ * c₁ * s)) / ((6 : K) * c₂ * c₂ * c₂)), (((-(v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s)) / ((12 : K) * c₂ * c₂ * c₂))]⟩,
       ⟨3, 0, [(((-c₁ * c₁)) / ((6 : K) * c₂ * c₂)), ((((v₁ : K) * c₁ * c₁ * c₁ * s + c₁ * c₁ * c₁ * s)) / ((2 : K) * c₂ * c₂)), (((-(v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * s * s - (v₁ : K) * c₁ * c₁ * c₁ * c₁ * s * s)) / ((4 : K) * c₂ * c₂))]⟩,
       ⟨2, 2, [(((-(v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - c₁ * c₁ * c₁ * c₁ * c₁ * s * s)) / ((3 : K) * c₂ * c₂ * c₂ * c₂)), (((-(v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s - (2 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s + (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s)) / ((6 : K) * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨2, 2, [(((c₁ * c₁ * c₁ * c₁ * c₁ * s)) / ((3 : K) * c₂ * c₂ * c₂ * c₂ * c₂)), (((-(v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (2 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s)) / ((3 : K) * c₂ * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨2, 3, [((((2 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s + (2 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s)) / ((3 : K) * c₂ * c₂ * c₂ * c₂ * c₂)), (((-(v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s - (2 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s - (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s - (2 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s)) / ((3 : K) * c₂ * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨2, 3, [((((v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s + c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s)) / ((3 : K) * c₂ * c₂ * c₂ * c₂ * c₂)), ((((v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s + (2 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s - (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s)) / ((6 : K) * c₂ * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 2, [(((c₁ * c₁ * c₁ * c₁ * s)) / ((3 : K) * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 2, [(((c₁ * c₁ * c₁ * c₁ * s)) / ((3 : K) * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨2, 1, [(-(2 : K) * (v₁ : K) * c₁ * s - (2 : K) * c₁ * s), ((v₁ : K) * (v₁ : K) * c₁ * c₁ * s * s - (2 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * s * s - (2 : K) * (v₁ : K) * c₁ * c₁ * s * s - (v₂ : K) * c₁ * c₁ * s * s - (2 : K) * c₁ * c₁ * s * s)]⟩,
       ⟨2, 1, [(-(v₁ : K) * c₁ * s - c₁ * s), (((-(v₁ : K) * (v₁ : K) * c₁ * c₁ * s * s - (2 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * s * s - (6 : K) * (v₁ : K) * c₁ * c₁ * s * s - (v₂ : K) * c₁ * c₁ * s * s - (4 : K) * c₁ * c₁ * s * s)) / ((2 : K)))]⟩,
       ⟨1, 0, [(((-c₂)) / (c₁))]⟩,
       ⟨2, -1, [(((-(1 : K))) / ((2 : K) * c₁ * s * ((v₁ : K) + (1 : K)))), (((-(v₁ : K) * (v₁ : K) + (2 : K) * (v₁ : K) * (v₂ : K) + (2 : K) * (v₁ : K) + (v₂ : K) + (2 : K))) / ((4 : K) * ((v₁ : K) + (1 : K)) * ((v₁ : K) + (1 : K))))]⟩,
       ⟨2, -1, [(((-(1 : K))) / (c₁ * s * ((v₁ : K) + (1 : K)))), ((((v₁ : K) * (v₁ : K) + (2 : K) * (v₁ : K) * (v₂ : K) + (6 : K) * (v₁ : K) + (v₂ : K) + (4 : K))) / ((2 : K) * ((v₁ : K) + (1 : K)) * ((v₁ : K) + (1 : K))))]⟩,
       ⟨1, 0, [(((-c₁)) / (c₂))]⟩,
       ⟨⟨2, 1, [(((-(1 : K))) / ((2 : K) * c₁ * ((v₁ : K) + (1 : K)))), (((-(v₁ : K) * (v₁ : K) * s + (2 : K) * (v₁ : K) * (v₂ : K) * s + (2 : K) * (v₁ : K) * s + (v₂ : K) * s + (2 : K) * s)) / ((4 : K) * ((v₁ : K) + (1 : K)) * ((v₁ : K) + (1 : K))))]⟩, ⟨2, 1, [(((1 : K)) / ((2 : K) * ((v₁ : K) + (1 : K)))), (((-(v₁ : K) * (v₁ : K) * c₁ * s - (2 : K) * (v₁ : K) * (v₂ : K) * c₁ * s - (6 : K) * (v₁ : K) * c₁ * s - (v₂ : K) * c₁ * s - (4 : K) * c₁ * s)) / ((4 : K) * ((v₁ : K) + (1 : K)) * ((v₁ : K) + (1 : K))))]⟩, ⟨2, 0, [(((-(1 : K))) / (c₁ * c₂ * s * ((v₁ : K) + (1 : K)))), (((-(v₁ : K) * (v₁ : K) + (2 : K) * (v₁ : K) * (v₂ : K) + (4 : K) * (v₁ : K) + (v₂ : K) + (4 : K))) / ((2 : K) * c₂ * ((v₁ : K) + (1 : K)) * ((v₁ : K) + (1 : K))))]⟩, ⟨2, 0, [(((1 : K)) / (c₂ * s * ((v₁ : K) + (1 : K)))), (((-(v₁ : K) * (v₁ : K) * c₁ - (2 : K) * (v₁ : K) * (v₂ : K) * c₁ - (6 : K) * (v₁ : K) * c₁ - (v₂ : K) * c₁ - (4 : K) * c₁)) / ((2 : K) * c₂ * ((v₁ : K) + (1 : K)) * ((v₁ : K) + (1 : K))))]⟩⟩,
       ⟨⟨1, 1, [(-(2 : K) * (v₁ : K) * c₁ * s - (2 : K) * c₁ * s)]⟩, ⟨1, 0, [(-(2 : K) * (v₁ : K) * c₁ * c₂ - (2 : K) * c₁ * c₂)]⟩, ⟨1, 1, [(((-c₁ * s)) / (c₂ * c₂))]⟩, ⟨1, 0, [(((-c₁)) / (c₂))]⟩⟩,
       ⟨⟨1, 1, [(-(v₁ : K) * c₁ * s - c₁ * s)]⟩, ⟨1, 1, [((((2 : K) * (v₁ : K) * c₁ * c₁ * s + (2 : K) * c₁ * c₁ * s)) / ((3 : K)))]⟩, ⟨1, 0, [(((1 : K)) / ((2 : K) * c₂))]⟩, ⟨1, 0, [(((-c₁)) / ((3 : K) * c₂))]⟩⟩⟩ := by
  dsimp (config := { zeta := true, beta := true, iota := true, proj := true }) only [B1StepStgCond]
  try generalize h__d5 : (((3 : K) * c₁ * c₂ * s * ((v₁ : K) * (v₁ : K))) + ((6 : K) * c₁ * c₂ * s * (v₁ : K) * (v₂ : K)) + ((12 : K) * c₁ * c₂ * s * (v₁ : K)) + ((6 : K) * c₁ * c₂ * s * (v₂ : K)) + ((9 : K) * c₁ * c₂ * s) - (2 : K)) = d__5 at *
  try generalize h__d8 : ((c₁ * c₂ * s * ((v₁ : K) * (v₁ : K))) + ((2 : K) * c₁ * c₂ * s * (v₁ : K) * (v₂ : K)) + ((4 : K) * c₁ * c₂ * s * (v₁ : K)) + ((2 : K) * c₁ * c₂ * s * (v₂ : K)) + ((3 : K) * c₁ * c₂ * s) + (1 : K)) = d__8 at *
  try generalize h__d9 : ((c₁ * c₂ * s * ((v₁ : K) * (v₁ : K))) + ((2 : K) * c₁ * c₂ * s * (v₁ : K) * (v₂ : K)) + ((4 : K) * c₁ * c₂ * s * (v₁ : K)) + ((2 : K) * c₁ * c₂ * s * (v₂ : K)) + ((3 : K) * c₁ * c₂ * s) - (1 : K)) = d__9 at *
  try generalize h__d6 : (((6 : K) * s * (v₁ : K)) + ((12 : K) * s * (v₂ : K)) + ((18 : K) * s) + (v₁ : K) + (v₂ : K) + (2 : K)) = d__6 at *
  try generalize h__d2 : ((v₁ : K) + ((2 : K) * (v₂ : K)) + (3 : K)) = d__2 at *
  try generalize h__d4 : ((v₁ : K) + (v₂ : K) + (2 : K)) = d__4 at *
  try generalize h__d7 : (((9 : K) * s) - (2 : K)) = d__7 at *
  try generalize h__d3 : ((v₁ : K) - (v₂ : K)) = d__3 at *
  try generalize h__d1 : ((v₁ : K) + (1 : K)) = d__1 at *
  refine ⟨⟨by omega, by omega, by omega, by omega, by omega, by omega,
      by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
      by omega, by omega, by omega, by omega⟩,
     ⟨by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero ((by norm_num : (2 : K) ≠ 0)) (hc2))⟩, by b1_jp,
      (by b1_om), by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero ((by norm_num : (-1 : K) ≠ 0)) hc1) (mul_ne_zero (mul_ne_zero ((by norm_num : (2 : K) ≠ 0)) hc2) hc2))⟩, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-1 : K) ≠ 0)) hc1) hc1) (mul_ne_zero ((by norm_num : (3 : K) ≠ 0)) hc2))⟩, by b1_jp,
      (by b1_om), by b1_jp⟩,
     ⟨⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-1 : K) ≠ 0)) hs) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (3 : K) ≠ 0)) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-1 : K) ≠ 0)) hs) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (3 : K) ≠ 0)) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-1 : K) ≠ 0)) hs) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (3 : K) ≠ 0)) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-1 : K) ≠ 0)) hc1) hs) (hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-1 : K) ≠ 0)) hc1) hs) (hc2)), by b1_om, by b1_om, by b1_eq⟩,
      by b1_jp,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (hc1) hc1) (mul_ne_zero (mul_ne_zero ((by norm_num : (3 : K) ≠ 0)) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩⟩,
     ⟨by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev⟩,
     ⟨by b1_jp, (by b1_om), by b1_jp, by b1_jp,
      by b1_jp, (by b1_om), by b1_jp,
      by b1_jp, by b1_jp, ⟨by b1_om, by b1_om, by b1_om, by b1_zto, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-1 : K) ≠ 0)) hc1) hc1) (mul_ne_zero (mul_ne_zero ((by norm_num : (6 : K) ≠ 0)) hc2) hc2))⟩, by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_zto, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-1 : K) ≠ 0)) hv_nz1) hs) hs) hc1) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (3 : K) ≠ 0)) hc2) hc2) hc2) hc2))⟩, by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp⟩,
     ⟨⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-1 : K) ≠ 0)) hs) hc1) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (3 : K) ≠ 0)) hc2) hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-1 : K) ≠ 0)) hs) hc1) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (3 : K) ≠ 0)) hc2) hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-1 : K) ≠ 0)) hs) hc1) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (3 : K) ≠ 0)) hc2) hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-2 : K) ≠ 0)) hc1) hs) hv_nz1, by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-1 : K) ≠ 0)) hc1) hs) hv_nz1, by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero ((by norm_num : (-1 : K) ≠ 0)) hc2) (hc1)), by b1_om, by b1_om, by b1_eq⟩,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp⟩⟩

set_option linter.unusedVariables false in
set_option maxHeartbeats 2400000 in
private theorem c1b_Bp_eq1_L1_cond {K : Type u} [Field K] [CharZero K]
    (v₁ v₂ v₃ : ℤ) {c₁ c₂ s : K}
    (hc1 : c₁ ≠ 0) (hc2 : c₂ ≠ 0) (hs : s ≠ 0)
    (hv2 : 0 ≤ v₂)
    (hv3 : v₃ = v₁ + v₂ + 2)
    (hneq : v₁ ≠ v₂)
    (hd1 : v₁ ≠ -1)
    (hd2 : v₁ + v₂ + 2 ≠ 0)
    (hd3 : v₁ + 2 * v₂ + 3 ≠ 0)
    (hv_nz1 : ((v₁ : K) + (1 : K)) ≠ 0)
    (hv_nz2 : ((v₁ : K) + ((2 : K) * (v₂ : K)) + (3 : K)) ≠ 0)
    (hv_nz3 : ((v₁ : K) - (v₂ : K)) ≠ 0)
    (hv_nz4 : ((v₁ : K) + (v₂ : K) + (2 : K)) ≠ 0)
    (hs_nz1 : (((3 : K) * c₁ * c₂ * s * ((v₁ : K) * (v₁ : K))) + ((6 : K) * c₁ * c₂ * s * (v₁ : K) * (v₂ : K)) + ((12 : K) * c₁ * c₂ * s * (v₁ : K)) + ((6 : K) * c₁ * c₂ * s * (v₂ : K)) + ((9 : K) * c₁ * c₂ * s) - (2 : K)) ≠ 0)
    (hs_nz2 : (((6 : K) * s * (v₁ : K)) + ((12 : K) * s * (v₂ : K)) + ((18 : K) * s) + (v₁ : K) + (v₂ : K) + (2 : K)) ≠ 0)
    (hs_nz3 : (((9 : K) * s) - (2 : K)) ≠ 0)
    (hs_nz4 : ((c₁ * c₂ * s * ((v₁ : K) * (v₁ : K))) + ((2 : K) * c₁ * c₂ * s * (v₁ : K) * (v₂ : K)) + ((4 : K) * c₁ * c₂ * s * (v₁ : K)) + ((2 : K) * c₁ * c₂ * s * (v₂ : K)) + ((3 : K) * c₁ * c₂ * s) + (1 : K)) ≠ 0)
    (hs_nz5 : ((c₁ * c₂ * s * ((v₁ : K) * (v₁ : K))) + ((2 : K) * c₁ * c₂ * s * (v₁ : K) * (v₂ : K)) + ((4 : K) * c₁ * c₂ * s * (v₁ : K)) + ((2 : K) * c₁ * c₂ * s * (v₂ : K)) + ((3 : K) * c₁ * c₂ * s) - (1 : K)) ≠ 0) :
    B1StepStgCond ⟨.XE (.TL), .XR, .XE (.TL), .XL, .XL, .XE (.TR), .XL, .XL, .XE (.TL), .XL, .XR, .XL, .XR, .XL, .XE (.TE 1), .XL⟩ (v₁) (v₂) (v₁ + v₂ + 2) (c₁) c₂
      ⟨(-2 * v₁ + v₃ - 2), (-v₁ + v₃ - 1), (-v₁ - v₂ + v₃ - 1), (-v₂ + v₃ - 1)⟩ ⟨(-v₁ - 1), 0, (-v₂), (v₁ - v₂)⟩ ⟨(-v₁ - 1), 0, (-v₂), (v₁ - v₂)⟩
      ⟨⟨2, 1, [(((-(1 : K))) / ((2 : K) * c₁ * ((v₁ : K) + (1 : K)))), (((-(v₁ : K) * (v₁ : K) * s + (2 : K) * (v₁ : K) * (v₂ : K) * s + (2 : K) * (v₁ : K) * s + (v₂ : K) * s + (2 : K) * s)) / ((4 : K) * ((v₁ : K) + (1 : K)) * ((v₁ : K) + (1 : K))))]⟩, ⟨2, 1, [(((1 : K)) / ((2 : K) * ((v₁ : K) + (1 : K)))), (((-(v₁ : K) * (v₁ : K) * c₁ * s - (2 : K) * (v₁ : K) * (v₂ : K) * c₁ * s - (6 : K) * (v₁ : K) * c₁ * s - (v₂ : K) * c₁ * s - (4 : K) * c₁ * s)) / ((4 : K) * ((v₁ : K) + (1 : K)) * ((v₁ : K) + (1 : K))))]⟩, ⟨2, 0, [(((-(1 : K))) / (c₁ * c₂ * s * ((v₁ : K) + (1 : K)))), (((-(v₁ : K) * (v₁ : K) + (2 : K) * (v₁ : K) * (v₂ : K) + (4 : K) * (v₁ : K) + (v₂ : K) + (4 : K))) / ((2 : K) * c₂ * ((v₁ : K) + (1 : K)) * ((v₁ : K) + (1 : K))))]⟩, ⟨2, 0, [(((1 : K)) / (c₂ * s * ((v₁ : K) + (1 : K)))), (((-(v₁ : K) * (v₁ : K) * c₁ - (2 : K) * (v₁ : K) * (v₂ : K) * c₁ - (6 : K) * (v₁ : K) * c₁ - (v₂ : K) * c₁ - (4 : K) * c₁)) / ((2 : K) * c₂ * ((v₁ : K) + (1 : K)) * ((v₁ : K) + (1 : K))))]⟩⟩
      ⟨⟨4, 1, [(1 : K)]⟩, ⟨4, 1, [(((-c₁)) / ((4 : K)))]⟩, ⟨4, 0, [(((3 : K)) / (c₂))]⟩, ⟨4, 0, [(((-(3 : K) * c₁)) / ((4 : K) * c₂))]⟩⟩
      ⟨⟨4, 1, [(3 : K)]⟩, ⟨4, 1, [(((-(3 : K) * c₁)) / ((2 : K)))]⟩, ⟨4, 0, [(((1 : K)) / (c₂))]⟩, ⟨4, 0, [(((-c₁)) / ((2 : K) * c₂))]⟩⟩
      ⟨(-3 * v₁ + 2 * v₃ - 3), (-2 * v₁ + 2 * v₃ - 2), (-2 * v₁ - v₂ + 2 * v₃ - 2), (-v₁ - v₂ + 2 * v₃ - 2)⟩ ⟨(-v₃), (v₁ - v₃ + 1), (-v₁ - 2 * v₂ + v₃ - 2), (-2 * v₂ + v₃ - 2)⟩ ⟨(-v₃), (2 * v₁ - 2 * v₃ + 2), 1, (2 * v₁ - v₃ + 2)⟩
      ⟨⟨2, 1, [(((-(1 : K))) / ((2 : K) * c₁ * c₂ * s * ((v₁ : K) + (1 : K)) * ((v₁ : K) + (1 : K)))), ((((2 : K) * (v₁ : K) * (v₂ : K) + (4 : K) * (v₁ : K) + (v₂ : K) + (3 : K))) / ((2 : K) * c₂ * ((v₁ : K) + (1 : K)) * ((v₁ : K) + (1 : K)) * ((v₁ : K) + (1 : K))))]⟩,
       ⟨2, 1, [(((-(3 : K) * c₁)) / ((4 : K) * c₂))]⟩,
       ⟨2, 1, [(((-(3 : K) * c₁)) / ((2 : K) * c₂))]⟩,
       ⟨2, 2, [(((-(1 : K))) / ((2 : K) * c₁ * ((v₁ : K) + (1 : K)))), (((-(v₁ : K) * (v₁ : K) * s + (2 : K) * (v₁ : K) * (v₂ : K) * s + (2 : K) * (v₁ : K) * s + (v₂ : K) * s + (2 : K) * s)) / ((4 : K) * ((v₁ : K) + (1 : K)) * ((v₁ : K) + (1 : K))))]⟩,
       ⟨2, 1, [(((-(3 : K))) / (c₁ * c₂ * s * ((v₁ : K) + (1 : K)))), (((-(6 : K) * (v₁ : K) * (v₁ : K) + (12 : K) * (v₁ : K) * (v₂ : K) + (33 : K) * (v₁ : K) + (6 : K) * (v₂ : K) + (33 : K))) / ((4 : K) * c₂ * ((v₁ : K) + (1 : K)) * ((v₁ : K) + (1 : K))))]⟩,
       ⟨2, 1, [(((3 : K)) / ((4 : K) * ((v₁ : K) + (1 : K)) * c₂ * c₂)), ((((3 : K) * (v₁ : K) * (v₁ : K) * c₁ * s - (6 : K) * (v₁ : K) * (v₂ : K) * c₁ * s - (6 : K) * (v₁ : K) * c₁ * s - (3 : K) * (v₂ : K) * c₁ * s - (6 : K) * c₁ * s)) / ((8 : K) * c₂ * c₂ * ((v₁ : K) + (1 : K)) * ((v₁ : K) + (1 : K))))]⟩,
       ⟨2, 0, [(((1 : K)) / (s * ((v₁ : K) + (1 : K)) * c₂ * c₂)), (((-(2 : K) * (v₁ : K) * (v₁ : K) * c₁ - (4 : K) * (v₁ : K) * (v₂ : K) * c₁ - (15 : K) * (v₁ : K) * c₁ - (2 : K) * (v₂ : K) * c₁ - (11 : K) * c₁)) / ((4 : K) * c₂ * c₂ * ((v₁ : K) + (1 : K)) * ((v₁ : K) + (1 : K))))]⟩,
       ⟨2, 0, [((((3 : K) * c₁ * c₁)) / ((8 : K) * c₂ * c₂))]⟩,
       ⟨2, 3, [(((-(3 : K))) / ((2 : K) * c₁ * c₂ * s * ((v₁ : K) + (1 : K)) * ((v₁ : K) + (1 : K)))), ((((6 : K) * (v₁ : K) * (v₂ : K) + (12 : K) * (v₁ : K) + (3 : K) * (v₂ : K) + (9 : K))) / ((2 : K) * c₂ * ((v₁ : K) + (1 : K)) * ((v₁ : K) + (1 : K)) * ((v₁ : K) + (1 : K))))]⟩,
       ⟨2, 1, [((((9 : K) * c₁ * c₁)) / ((8 : K) * s * ((v₁ : K) + (1 : K)) * c₂ * c₂ * c₂)), (((-(9 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ - (18 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ - (54 : K) * (v₁ : K) * c₁ * c₁ * c₁ - (9 : K) * (v₂ : K) * c₁ * c₁ * c₁ - (36 : K) * c₁ * c₁ * c₁)) / ((16 : K) * ((v₁ : K) + (1 : K)) * ((v₁ : K) + (1 : K)) * c₂ * c₂ * c₂))]⟩,
       ⟨2, 2, [((((3 : K) * c₁ * c₁)) / ((16 : K) * ((v₁ : K) + (1 : K)) * c₂ * c₂)), (((-(3 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * s - (6 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * s - (18 : K) * (v₁ : K) * c₁ * c₁ * c₁ * s - (3 : K) * (v₂ : K) * c₁ * c₁ * c₁ * s - (12 : K) * c₁ * c₁ * c₁ * s)) / ((32 : K) * c₂ * c₂ * ((v₁ : K) + (1 : K)) * ((v₁ : K) + (1 : K))))]⟩,
       ⟨2, 3, [(((-(9 : K) * c₁)) / ((16 : K) * c₂ * ((v₁ : K) + (1 : K)))), (((-(9 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * s + (18 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * s + (18 : K) * (v₁ : K) * c₁ * c₁ * s + (9 : K) * (v₂ : K) * c₁ * c₁ * s + (18 : K) * c₁ * c₁ * s)) / ((32 : K) * c₂ * ((v₁ : K) + (1 : K)) * ((v₁ : K) + (1 : K))))]⟩,
       ⟨2, 2, [((((3 : K) * c₁)) / ((4 : K) * c₂ * s * ((v₁ : K) + (1 : K)))), (((-(6 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ - (12 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ - (27 : K) * (v₁ : K) * c₁ * c₁ - (6 : K) * (v₂ : K) * c₁ * c₁ - (15 : K) * c₁ * c₁)) / ((16 : K) * c₂ * ((v₁ : K) + (1 : K)) * ((v₁ : K) + (1 : K))))]⟩,
       ⟨2, 3, [(((-(9 : K) * c₁)) / ((16 : K) * s * ((v₁ : K) + (1 : K)) * ((v₁ : K) + (1 : K)) * c₂ * c₂ * c₂)), ((((18 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ + (36 : K) * (v₁ : K) * c₁ * c₁ + (9 : K) * (v₂ : K) * c₁ * c₁ + (27 : K) * c₁ * c₁)) / ((16 : K) * c₂ * c₂ * c₂ * ((v₁ : K) + (1 : K)) * ((v₁ : K) + (1 : K)) * ((v₁ : K) + (1 : K))))]⟩,
       ⟨2, 2, [(((1 : K)) / ((2 : K) * ((v₁ : K) + (1 : K)))), (((-(v₁ : K) * (v₁ : K) * c₁ * s - (2 : K) * (v₁ : K) * (v₂ : K) * c₁ * s - (6 : K) * (v₁ : K) * c₁ * s - (v₂ : K) * c₁ * s - (4 : K) * c₁ * s)) / ((4 : K) * ((v₁ : K) + (1 : K)) * ((v₁ : K) + (1 : K))))]⟩,
       ⟨2, 1, [(((3 : K)) / (c₂ * s * ((v₁ : K) + (1 : K)))), (((-(3 : K) * (v₁ : K) * (v₁ : K) * c₁ - (6 : K) * (v₁ : K) * (v₂ : K) * c₁ - (18 : K) * (v₁ : K) * c₁ - (3 : K) * (v₂ : K) * c₁ - (12 : K) * c₁)) / ((2 : K) * c₂ * ((v₁ : K) + (1 : K)) * ((v₁ : K) + (1 : K))))]⟩,
       ⟨2, -1, [((((4 : K) * (v₁ : K) * c₂ * c₂ + (4 : K) * c₂ * c₂)) / ((3 : K))), (((-(2 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₂ * c₂ * s + (4 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₂ * c₂ * s + (7 : K) * (v₁ : K) * c₁ * c₂ * c₂ * s + (2 : K) * (v₂ : K) * c₁ * c₂ * c₂ * s + (7 : K) * c₁ * c₂ * c₂ * s)) / ((3 : K)))]⟩,
       ⟨2, 0, [((((3 : K) * (v₁ : K) * c₁ * c₁ * s + (3 : K) * c₁ * c₁ * s)) / ((8 : K))), ((((3 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * s * s + (6 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * s * s + (18 : K) * (v₁ : K) * c₁ * c₁ * c₁ * s * s + (3 : K) * (v₂ : K) * c₁ * c₁ * c₁ * s * s + (12 : K) * c₁ * c₁ * c₁ * s * s)) / ((16 : K)))]⟩,
       ⟨2, 0, [(1 : K), (((-(7 : K) * c₁ * s)) / ((4 : K)))]⟩,
       ⟨2, 0, [(1 : K), ((((3 : K) * c₁ * s)) / ((4 : K)))]⟩,
       ⟨2, 0, [(1 : K), (((-(3 : K) * c₁ * s)) / ((4 : K)))]⟩,
       ⟨2, 0, [c₁, (((-(7 : K) * (v₁ : K) * c₁ * c₁ * s)) / ((4 : K)))]⟩,
       ⟨1, 0, [c₂]⟩,
       ⟨1, 0, [(1 : K)]⟩,
       ⟨1, 0, [c₁]⟩,
       ⟨1, 0, [c₂]⟩,
       ⟨2, 0, [(1 : K), ((((3 : K) * (v₁ : K) * c₁ * s + (3 : K) * (v₂ : K) * c₁ * s + (6 : K) * c₁ * s)) / ((4 : K)))]⟩,
       ⟨1, 0, [c₁]⟩,
       ⟨1, 0, [c₂]⟩,
       ⟨2, 0, [(1 : K), (((-(3 : K) * (v₁ : K) * c₁ * s - (3 : K) * (v₂ : K) * c₁ * s - (6 : K) * c₁ * s)) / ((4 : K)))]⟩,
       ⟨2, 1, [(((-(3 : K))) / (c₂ * s * ((v₁ : K) + (1 : K)))), ((((15 : K) * (v₁ : K) * (v₁ : K) * c₁ + (12 : K) * (v₁ : K) * (v₂ : K) * c₁ + (54 : K) * (v₁ : K) * c₁ + (6 : K) * (v₂ : K) * c₁ + (33 : K) * c₁)) / ((4 : K) * c₂ * ((v₁ : K) + (1 : K)) * ((v₁ : K) + (1 : K))))]⟩,
       ⟨1, 1, [(((-(3 : K))) / (c₁ * s * ((v₁ : K) + (1 : K))))]⟩,
       ⟨1, 2, [(((9 : K)) / (c₁ * c₂ * s * s * ((v₁ : K) + (1 : K)) * ((v₁ : K) + (1 : K))))]⟩,
       ⟨1, 1, [((((3 : K) * c₁)) / ((4 : K) * ((v₁ : K) + (1 : K)) * c₂ * c₂))]⟩,
       ⟨2, 0, [(1 : K), (((3 : K)) / ((4 : K) * c₂ * ((v₁ : K) + (1 : K))))]⟩,
       ⟨2, 0, [((((3 : K) * c₁ * c₁)) / ((8 : K) * c₂ * c₂)), (((-(9 : K) * (v₁ : K) * c₁ * c₁ * c₁ * s - (9 : K) * (v₂ : K) * c₁ * c₁ * c₁ * s - (18 : K) * c₁ * c₁ * c₁ * s)) / ((32 : K) * c₂ * c₂))]⟩,
       ⟨1, 0, [((((3 : K) * c₁ * c₁)) / ((8 : K) * s * ((v₁ : K) + (1 : K)) * c₂ * c₂ * c₂))]⟩,
       ⟨2, 0, [((((3 : K) * c₁ * c₁)) / ((8 : K) * c₂ * c₂))]⟩,
       ⟨1, 1, [((((9 : K) * c₁ * c₁ * c₁)) / ((32 : K) * ((v₁ : K) + (1 : K)) * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 2, [((((27 : K) * c₁ * c₁ * c₁)) / ((32 : K) * s * ((v₁ : K) + (1 : K)) * ((v₁ : K) + (1 : K)) * c₂ * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 2, [((((27 : K) * c₁ * c₁ * c₁)) / ((32 : K) * s * ((v₁ : K) + (1 : K)) * ((v₁ : K) + (1 : K)) * c₂ * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 2, [((((27 : K) * c₁ * c₁ * c₁)) / ((32 : K) * s * ((v₁ : K) + (1 : K)) * ((v₁ : K) + (1 : K)) * c₂ * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 2, [(((-(27 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₂ * s - (54 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂ * s - (108 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₂ * s - (54 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂ * s - (81 : K) * c₁ * c₁ * c₁ * c₂ * s + (27 : K) * c₁ * c₁)) / ((32 : K) * s * ((v₁ : K) + (1 : K)) * ((v₁ : K) + (1 : K)) * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 2, [(((-(27 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₂ * s - (54 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂ * s - (108 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₂ * s - (54 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂ * s - (81 : K) * c₁ * c₁ * c₁ * c₂ * s + (27 : K) * c₁ * c₁)) / ((32 : K) * s * ((v₁ : K) + (1 : K)) * ((v₁ : K) + (1 : K)) * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 0, [(-(1 : K))]⟩,
       ⟨1, 0, [(-(1 : K))]⟩,
       ⟨1, 0, [((((v₁ : K) * (v₁ : K) * c₁ * c₂ * c₂ * s + (2 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₂ * c₂ * s + (4 : K) * (v₁ : K) * c₁ * c₂ * c₂ * s + (2 : K) * (v₂ : K) * c₁ * c₂ * c₂ * s + (3 : K) * c₁ * c₂ * c₂ * s - c₂)) / (c₁))]⟩,
       ⟨1, 0, [(-(1 : K))]⟩,
       ⟨1, 0, [(-(1 : K))]⟩,
       ⟨1, 0, [((c₁) / (c₂ * ((c₁ * c₂ * s * ((v₁ : K) * (v₁ : K))) + ((2 : K) * c₁ * c₂ * s * (v₁ : K) * (v₂ : K)) + ((4 : K) * c₁ * c₂ * s * (v₁ : K)) + ((2 : K) * c₁ * c₂ * s * (v₂ : K)) + ((3 : K) * c₁ * c₂ * s) - (1 : K))))]⟩,
       ⟨⟨1, 2, [(((1 : K)) / ((2 : K) * c₁ * ((v₁ : K) + (1 : K))))]⟩, ⟨1, 2, [(((-(1 : K))) / ((2 : K) * ((v₁ : K) + (1 : K))))]⟩, ⟨1, 1, [(((3 : K)) / (c₁ * c₂ * s * ((v₁ : K) + (1 : K))))]⟩, ⟨1, 1, [(((-(3 : K))) / (c₂ * s * ((v₁ : K) + (1 : K))))]⟩⟩,
       ⟨⟨1, 0, [(-(1 : K))]⟩, ⟨1, -1, [(((-(4 : K) * (v₁ : K) * c₁ * c₂ - (4 : K) * c₁ * c₂)) / ((3 : K) * ((c₁ * c₂ * s * ((v₁ : K) * (v₁ : K))) + ((2 : K) * c₁ * c₂ * s * (v₁ : K) * (v₂ : K)) + ((4 : K) * c₁ * c₂ * s * (v₁ : K)) + ((2 : K) * c₁ * c₂ * s * (v₂ : K)) + ((3 : K) * c₁ * c₂ * s) - (1 : K))))]⟩, ⟨1, 1, [(((3 : K)) / ((4 : K) * ((v₁ : K) + (1 : K)) * c₂ * c₂))]⟩, ⟨1, 0, [((c₁) / (c₂ * ((c₁ * c₂ * s * ((v₁ : K) * (v₁ : K))) + ((2 : K) * c₁ * c₂ * s * (v₁ : K) * (v₂ : K)) + ((4 : K) * c₁ * c₂ * s * (v₁ : K)) + ((2 : K) * c₁ * c₂ * s * (v₂ : K)) + ((3 : K) * c₁ * c₂ * s) - (1 : K))))]⟩⟩,
       ⟨⟨1, 0, [(-(1 : K))]⟩, ⟨1, 0, [(((-(3 : K) * (v₁ : K) * c₁ * c₁ * s - (3 : K) * c₁ * c₁ * s)) / ((8 : K)))]⟩, ⟨1, 0, [((((v₁ : K) * (v₁ : K) * c₁ * c₂ * s + (2 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₂ * s + (4 : K) * (v₁ : K) * c₁ * c₂ * s + (2 : K) * (v₂ : K) * c₁ * c₂ * s + (3 : K) * c₁ * c₂ * s - (1 : K))) / (c₁ * c₂ * s * ((v₁ : K) + (1 : K))))]⟩, ⟨1, 0, [((((3 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₂ * s + (6 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₂ * s + (12 : K) * (v₁ : K) * c₁ * c₁ * c₂ * s + (6 : K) * (v₂ : K) * c₁ * c₁ * c₂ * s + (9 : K) * c₁ * c₁ * c₂ * s - (3 : K) * c₁)) / ((8 : K) * c₂))]⟩⟩⟩ := by
  dsimp (config := { zeta := true, beta := true, iota := true, proj := true }) only [B1StepStgCond]
  try generalize h__d5 : (((3 : K) * c₁ * c₂ * s * ((v₁ : K) * (v₁ : K))) + ((6 : K) * c₁ * c₂ * s * (v₁ : K) * (v₂ : K)) + ((12 : K) * c₁ * c₂ * s * (v₁ : K)) + ((6 : K) * c₁ * c₂ * s * (v₂ : K)) + ((9 : K) * c₁ * c₂ * s) - (2 : K)) = d__5 at *
  try generalize h__d8 : ((c₁ * c₂ * s * ((v₁ : K) * (v₁ : K))) + ((2 : K) * c₁ * c₂ * s * (v₁ : K) * (v₂ : K)) + ((4 : K) * c₁ * c₂ * s * (v₁ : K)) + ((2 : K) * c₁ * c₂ * s * (v₂ : K)) + ((3 : K) * c₁ * c₂ * s) + (1 : K)) = d__8 at *
  try generalize h__d9 : ((c₁ * c₂ * s * ((v₁ : K) * (v₁ : K))) + ((2 : K) * c₁ * c₂ * s * (v₁ : K) * (v₂ : K)) + ((4 : K) * c₁ * c₂ * s * (v₁ : K)) + ((2 : K) * c₁ * c₂ * s * (v₂ : K)) + ((3 : K) * c₁ * c₂ * s) - (1 : K)) = d__9 at *
  try generalize h__d6 : (((6 : K) * s * (v₁ : K)) + ((12 : K) * s * (v₂ : K)) + ((18 : K) * s) + (v₁ : K) + (v₂ : K) + (2 : K)) = d__6 at *
  try generalize h__d2 : ((v₁ : K) + ((2 : K) * (v₂ : K)) + (3 : K)) = d__2 at *
  try generalize h__d4 : ((v₁ : K) + (v₂ : K) + (2 : K)) = d__4 at *
  try generalize h__d7 : (((9 : K) * s) - (2 : K)) = d__7 at *
  try generalize h__d3 : ((v₁ : K) - (v₂ : K)) = d__3 at *
  try generalize h__d1 : ((v₁ : K) + (1 : K)) = d__1 at *
  refine ⟨⟨by omega, by omega, by omega, by omega, by omega, by omega,
      by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
      by omega, by omega, by omega, by omega⟩,
     ⟨by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero ((by norm_num : (-3 : K) ≠ 0)) (mul_ne_zero (mul_ne_zero (mul_ne_zero (hc1) hc2) hs) hv_nz1))⟩, by b1_jp,
      (by b1_om), by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero ((by norm_num : (1 : K) ≠ 0)) (mul_ne_zero (mul_ne_zero (mul_ne_zero (hs) hv_nz1) hc2) hc2))⟩, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero ((by norm_num : (3 : K) ≠ 0)) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (4 : K) ≠ 0)) hc2) hs) hv_nz1))⟩, by b1_jp,
      (by b1_om), by b1_jp⟩,
     ⟨⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero ((by norm_num : (-9 : K) ≠ 0)) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (16 : K) ≠ 0)) hs) hv_nz1) hv_nz1) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero ((by norm_num : (-9 : K) ≠ 0)) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (16 : K) ≠ 0)) hs) hv_nz1) hv_nz1) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero ((by norm_num : (-9 : K) ≠ 0)) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (16 : K) ≠ 0)) hs) hv_nz1) hv_nz1) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero ((by norm_num : (-3 : K) ≠ 0)) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (2 : K) ≠ 0)) hc1) hc2) hs) hv_nz1) hv_nz1)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero ((by norm_num : (-3 : K) ≠ 0)) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (2 : K) ≠ 0)) hc1) hc2) hs) hv_nz1) hv_nz1)), by b1_om, by b1_om, by b1_eq⟩,
      by b1_jp,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (3 : K) ≠ 0)) hc1) hc1) (mul_ne_zero (mul_ne_zero ((by norm_num : (8 : K) ≠ 0)) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩⟩,
     ⟨by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev⟩,
     ⟨by b1_jp, (by b1_om), by b1_jp, by b1_jp,
      by b1_jp, ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (by norm_num : (1 : K) ≠ 0)⟩, by b1_jp,
      by b1_jp, by b1_jp, (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_zto, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-27 : K) ≠ 0)) hc1) hc1) hs_nz5) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (32 : K) ≠ 0)) hs) hv_nz1) hv_nz1) hc2) hc2) hc2) hc2))⟩, by b1_jp,
      (by b1_om), by b1_jp⟩,
     ⟨⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-27 : K) ≠ 0)) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (32 : K) ≠ 0)) hs) hv_nz1) hv_nz1) hc2) hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-27 : K) ≠ 0)) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (32 : K) ≠ 0)) hs) hv_nz1) hv_nz1) hc2) hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-27 : K) ≠ 0)) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (32 : K) ≠ 0)) hs) hv_nz1) hv_nz1) hc2) hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (by norm_num : (-1 : K) ≠ 0), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (by norm_num : (-1 : K) ≠ 0), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (hc2) hs_nz5) (hc1)), by b1_om, by b1_om, by b1_eq⟩,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp⟩⟩

set_option linter.unusedVariables false in
set_option maxHeartbeats 2400000 in
private theorem c1b_Bp_eq1_L2_cond {K : Type u} [Field K] [CharZero K]
    (v₁ v₂ v₃ : ℤ) {c₁ c₂ s : K}
    (hc1 : c₁ ≠ 0) (hc2 : c₂ ≠ 0) (hs : s ≠ 0)
    (hv2 : 0 ≤ v₂)
    (hv3 : v₃ = v₁ + v₂ + 2)
    (hneq : v₁ ≠ v₂)
    (hd1 : v₁ ≠ -1)
    (hd2 : v₁ + v₂ + 2 ≠ 0)
    (hd3 : v₁ + 2 * v₂ + 3 ≠ 0)
    (hv_nz1 : ((v₁ : K) + (1 : K)) ≠ 0)
    (hv_nz2 : ((v₁ : K) + ((2 : K) * (v₂ : K)) + (3 : K)) ≠ 0)
    (hv_nz3 : ((v₁ : K) - (v₂ : K)) ≠ 0)
    (hv_nz4 : ((v₁ : K) + (v₂ : K) + (2 : K)) ≠ 0)
    (hs_nz1 : (((3 : K) * c₁ * c₂ * s * ((v₁ : K) * (v₁ : K))) + ((6 : K) * c₁ * c₂ * s * (v₁ : K) * (v₂ : K)) + ((12 : K) * c₁ * c₂ * s * (v₁ : K)) + ((6 : K) * c₁ * c₂ * s * (v₂ : K)) + ((9 : K) * c₁ * c₂ * s) - (2 : K)) ≠ 0)
    (hs_nz2 : (((6 : K) * s * (v₁ : K)) + ((12 : K) * s * (v₂ : K)) + ((18 : K) * s) + (v₁ : K) + (v₂ : K) + (2 : K)) ≠ 0)
    (hs_nz3 : (((9 : K) * s) - (2 : K)) ≠ 0)
    (hs_nz4 : ((c₁ * c₂ * s * ((v₁ : K) * (v₁ : K))) + ((2 : K) * c₁ * c₂ * s * (v₁ : K) * (v₂ : K)) + ((4 : K) * c₁ * c₂ * s * (v₁ : K)) + ((2 : K) * c₁ * c₂ * s * (v₂ : K)) + ((3 : K) * c₁ * c₂ * s) + (1 : K)) ≠ 0)
    (hs_nz5 : ((c₁ * c₂ * s * ((v₁ : K) * (v₁ : K))) + ((2 : K) * c₁ * c₂ * s * (v₁ : K) * (v₂ : K)) + ((4 : K) * c₁ * c₂ * s * (v₁ : K)) + ((2 : K) * c₁ * c₂ * s * (v₂ : K)) + ((3 : K) * c₁ * c₂ * s) - (1 : K)) ≠ 0) :
    B1StepStgCond ⟨.XE (.TL), .XR, .XE (.TL), .XL, .XL, .XE (.TR), .XL, .XE (.TR), .XR, .XE (.TE 0), .XE (.TE 0), .XL, .XR, .XL, .XL, .XL⟩ (v₁) (v₂) (v₁ + v₂ + 2) (c₁) c₂
      ⟨(-v₃), (v₁ + v₂ - v₃ + 2), (-2 * v₂ - 1), (v₁ - v₂)⟩ ⟨(-v₃), (v₁ - v₃ + 1), (-v₁ - 2 * v₂ + v₃ - 2), (-2 * v₂ + v₃ - 2)⟩ ⟨(-v₁ - 1), 0, (-v₂), (v₁ - v₂)⟩
      ⟨⟨1, 1, [(-(2 : K) * (v₁ : K) * c₁ * s - (2 : K) * c₁ * s)]⟩, ⟨1, 0, [(-(2 : K) * (v₁ : K) * c₁ * c₂ - (2 : K) * c₁ * c₂)]⟩, ⟨1, 1, [(((-c₁ * s)) / (c₂ * c₂))]⟩, ⟨1, 0, [(((-c₁)) / (c₂))]⟩⟩
      ⟨⟨1, 0, [(-(1 : K))]⟩, ⟨1, -1, [(((-(4 : K) * (v₁ : K) * c₁ * c₂ - (4 : K) * c₁ * c₂)) / ((3 : K) * ((c₁ * c₂ * s * ((v₁ : K) * (v₁ : K))) + ((2 : K) * c₁ * c₂ * s * (v₁ : K) * (v₂ : K)) + ((4 : K) * c₁ * c₂ * s * (v₁ : K)) + ((2 : K) * c₁ * c₂ * s * (v₂ : K)) + ((3 : K) * c₁ * c₂ * s) - (1 : K))))]⟩, ⟨1, 1, [(((3 : K)) / ((4 : K) * ((v₁ : K) + (1 : K)) * c₂ * c₂))]⟩, ⟨1, 0, [((c₁) / (c₂ * ((c₁ * c₂ * s * ((v₁ : K) * (v₁ : K))) + ((2 : K) * c₁ * c₂ * s * (v₁ : K) * (v₂ : K)) + ((4 : K) * c₁ * c₂ * s * (v₁ : K)) + ((2 : K) * c₁ * c₂ * s * (v₂ : K)) + ((3 : K) * c₁ * c₂ * s) - (1 : K))))]⟩⟩
      ⟨⟨4, 1, [(3 : K)]⟩, ⟨4, 1, [(-c₁)]⟩, ⟨4, 0, [(((2 : K)) / (c₂))]⟩, ⟨4, 0, [(((-(2 : K) * c₁)) / ((3 : K) * c₂))]⟩⟩
      ⟨(v₂ - v₃ + 1), (v₁ + v₂ - v₃ + 2), (-v₁ - v₂ + v₃ - 1), (-v₂ + v₃ - 1)⟩ ⟨(-v₂ - v₃ - 1), (v₁ + v₂ - v₃ + 2), (-3 * v₂ - 2), (v₁ - v₂)⟩ ⟨(-v₃), (-v₂ - 1), (-v₂), (-2 * v₂ + v₃ - 2)⟩
      ⟨⟨1, 1, [((((2 : K) * (v₁ : K) * c₁ * c₁ * s + (2 : K) * c₁ * c₁ * s)) / (c₂))]⟩,
       ⟨1, 0, [(((-c₁)) / (c₂ * ((c₁ * c₂ * s * ((v₁ : K) * (v₁ : K))) + ((2 : K) * c₁ * c₂ * s * (v₁ : K) * (v₂ : K)) + ((4 : K) * c₁ * c₂ * s * (v₁ : K)) + ((2 : K) * c₁ * c₂ * s * (v₂ : K)) + ((3 : K) * c₁ * c₂ * s) - (1 : K))))]⟩,
       ⟨1, 1, [(((-(2 : K) * c₁)) / (c₂))]⟩,
       ⟨1, 1, [((2 : K) * (v₁ : K) * c₁ * s + (2 : K) * c₁ * s)]⟩,
       ⟨1, 2, [(((-(3 : K) * c₁ * s)) / (c₂ * c₂))]⟩,
       ⟨1, 2, [(((c₁ * c₁ * s)) / (c₂ * c₂ * c₂))]⟩,
       ⟨1, 0, [(((-(2 : K) * c₁)) / (c₂ * c₂))]⟩,
       ⟨1, 0, [(((-(2 : K) * c₁ * c₁)) / ((3 : K) * c₂ * c₂ * ((c₁ * c₂ * s * ((v₁ : K) * (v₁ : K))) + ((2 : K) * c₁ * c₂ * s * (v₁ : K) * (v₂ : K)) + ((4 : K) * c₁ * c₂ * s * (v₁ : K)) + ((2 : K) * c₁ * c₂ * s * (v₂ : K)) + ((3 : K) * c₁ * c₂ * s) - (1 : K))))]⟩,
       ⟨1, 2, [(((-(6 : K) * (v₁ : K) * c₁ * c₁ * s - (6 : K) * c₁ * c₁ * s)) / (c₂))]⟩,
       ⟨1, 1, [((((2 : K) * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂ * ((c₁ * c₂ * s * ((v₁ : K) * (v₁ : K))) + ((2 : K) * c₁ * c₂ * s * (v₁ : K) * (v₂ : K)) + ((4 : K) * c₁ * c₂ * s * (v₁ : K)) + ((2 : K) * c₁ * c₂ * s * (v₂ : K)) + ((3 : K) * c₁ * c₂ * s) - (1 : K))))]⟩,
       ⟨1, 0, [(((-(4 : K) * (v₁ : K) * c₁ * c₁ * c₁ - (4 : K) * c₁ * c₁ * c₁)) / ((3 : K) * c₂ * ((c₁ * c₂ * s * ((v₁ : K) * (v₁ : K))) + ((2 : K) * c₁ * c₂ * s * (v₁ : K) * (v₂ : K)) + ((4 : K) * c₁ * c₂ * s * (v₁ : K)) + ((2 : K) * c₁ * c₂ * s * (v₂ : K)) + ((3 : K) * c₁ * c₂ * s) - (1 : K))))]⟩,
       ⟨1, 2, [(((-(2 : K) * (v₁ : K) * c₁ * c₁ * c₁ * s - (2 : K) * c₁ * c₁ * c₁ * s)) / (c₂ * ((c₁ * c₂ * s * ((v₁ : K) * (v₁ : K))) + ((2 : K) * c₁ * c₂ * s * (v₁ : K) * (v₂ : K)) + ((4 : K) * c₁ * c₂ * s * (v₁ : K)) + ((2 : K) * c₁ * c₂ * s * (v₂ : K)) + ((3 : K) * c₁ * c₂ * s) - (1 : K))))]⟩,
       ⟨1, 0, [(((-(4 : K) * (v₁ : K) * c₁ * c₁ - (4 : K) * c₁ * c₁)) / (((c₁ * c₂ * s * ((v₁ : K) * (v₁ : K))) + ((2 : K) * c₁ * c₂ * s * (v₁ : K) * (v₂ : K)) + ((4 : K) * c₁ * c₂ * s * (v₁ : K)) + ((2 : K) * c₁ * c₂ * s * (v₂ : K)) + ((3 : K) * c₁ * c₂ * s) - (1 : K))))]⟩,
       ⟨1, 2, [((((4 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * s + (4 : K) * c₁ * c₁ * c₁ * c₁ * s)) / (c₂ * c₂ * c₂ * ((c₁ * c₂ * s * ((v₁ : K) * (v₁ : K))) + ((2 : K) * c₁ * c₂ * s * (v₁ : K) * (v₂ : K)) + ((4 : K) * c₁ * c₂ * s * (v₁ : K)) + ((2 : K) * c₁ * c₂ * s * (v₂ : K)) + ((3 : K) * c₁ * c₂ * s) - (1 : K))))]⟩,
       ⟨1, 0, [((2 : K) * (v₁ : K) * c₁ * c₂ + (2 : K) * c₁ * c₂)]⟩,
       ⟨1, 1, [(((-(3 : K) * c₁)) / (c₂))]⟩,
       ⟨1, -2, [(((c₂ * c₂ * c₂)) / (s * c₁ * c₁))]⟩,
       ⟨1, 0, [((c₁) / ((3 : K) * ((c₁ * c₂ * s * ((v₁ : K) * (v₁ : K))) + ((2 : K) * c₁ * c₂ * s * (v₁ : K) * (v₂ : K)) + ((4 : K) * c₁ * c₂ * s * (v₁ : K)) + ((2 : K) * c₁ * c₂ * s * (v₂ : K)) + ((3 : K) * c₁ * c₂ * s) - (1 : K))))]⟩,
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
       ⟨1, 2, [(((-(3 : K) * c₁ * c₁ * s)) / (c₂ * c₂))]⟩,
       ⟨1, 1, [((2 : K) * (v₁ : K) * c₁ * s + (2 : K) * c₁ * s)]⟩,
       ⟨1, 2, [((((6 : K) * (v₁ : K) * c₁ * c₁ * s + (6 : K) * c₁ * c₁ * s)) / (c₂))]⟩,
       ⟨1, 2, [(((c₁ * c₁ * c₁ * s)) / (c₂ * c₂ * c₂))]⟩,
       ⟨1, 2, [(((c₁ * c₁ * s)) / (c₂ * c₂))]⟩,
       ⟨1, 0, [(((-(2 : K) * c₁ * c₁)) / ((3 : K) * c₂ * c₂ * ((c₁ * c₂ * s * ((v₁ : K) * (v₁ : K))) + ((2 : K) * c₁ * c₂ * s * (v₁ : K) * (v₂ : K)) + ((4 : K) * c₁ * c₂ * s * (v₁ : K)) + ((2 : K) * c₁ * c₂ * s * (v₂ : K)) + ((3 : K) * c₁ * c₂ * s) - (1 : K))))]⟩,
       ⟨1, 0, [((((4 : K) * c₁ * c₁ * c₁)) / ((3 : K) * c₂ * c₂ * c₂ * ((c₁ * c₂ * s * ((v₁ : K) * (v₁ : K))) + ((2 : K) * c₁ * c₂ * s * (v₁ : K) * (v₂ : K)) + ((4 : K) * c₁ * c₂ * s * (v₁ : K)) + ((2 : K) * c₁ * c₂ * s * (v₂ : K)) + ((3 : K) * c₁ * c₂ * s) - (1 : K))))]⟩,
       ⟨1, 0, [(((-(6 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₂ * s - (12 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂ * s - (24 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₂ * s - (12 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂ * s - (18 : K) * c₁ * c₁ * c₁ * c₂ * s + (4 : K) * c₁ * c₁)) / ((3 : K) * c₂ * c₂ * ((c₁ * c₂ * s * ((v₁ : K) * (v₁ : K))) + ((2 : K) * c₁ * c₂ * s * (v₁ : K) * (v₂ : K)) + ((4 : K) * c₁ * c₂ * s * (v₁ : K)) + ((2 : K) * c₁ * c₂ * s * (v₂ : K)) + ((3 : K) * c₁ * c₂ * s) - (1 : K))))]⟩,
       ⟨1, 2, [(((-(2 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (4 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (8 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (4 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (6 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s)) / (c₂ * c₂ * c₂ * c₂ * ((c₁ * c₂ * s * ((v₁ : K) * (v₁ : K))) + ((2 : K) * c₁ * c₂ * s * (v₁ : K) * (v₂ : K)) + ((4 : K) * c₁ * c₂ * s * (v₁ : K)) + ((2 : K) * c₁ * c₂ * s * (v₂ : K)) + ((3 : K) * c₁ * c₂ * s) - (1 : K))))]⟩,
       ⟨1, 3, [((((2 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s)) / (c₂ * c₂ * c₂ * c₂ * c₂ * c₂ * ((c₁ * c₂ * s * ((v₁ : K) * (v₁ : K))) + ((2 : K) * c₁ * c₂ * s * (v₁ : K) * (v₂ : K)) + ((4 : K) * c₁ * c₂ * s * (v₁ : K)) + ((2 : K) * c₁ * c₂ * s * (v₂ : K)) + ((3 : K) * c₁ * c₂ * s) - (1 : K))))]⟩,
       ⟨1, 4, [(((-(6 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s - (12 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s - (24 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s - (12 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s - (18 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s)) / (c₂ * c₂ * c₂ * c₂ * c₂ * c₂ * ((c₁ * c₂ * s * ((v₁ : K) * (v₁ : K))) + ((2 : K) * c₁ * c₂ * s * (v₁ : K) * (v₂ : K)) + ((4 : K) * c₁ * c₂ * s * (v₁ : K)) + ((2 : K) * c₁ * c₂ * s * (v₂ : K)) + ((3 : K) * c₁ * c₂ * s) - (1 : K))))]⟩,
       ⟨1, 3, [((((6 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s + (12 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s + (24 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s + (12 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s + (18 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s)) / (c₂ * c₂ * c₂ * c₂ * c₂ * ((c₁ * c₂ * s * ((v₁ : K) * (v₁ : K))) + ((2 : K) * c₁ * c₂ * s * (v₁ : K) * (v₂ : K)) + ((4 : K) * c₁ * c₂ * s * (v₁ : K)) + ((2 : K) * c₁ * c₂ * s * (v₂ : K)) + ((3 : K) * c₁ * c₂ * s) - (1 : K))))]⟩,
       ⟨1, 3, [((((2 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s)) / (c₂ * c₂ * c₂ * c₂ * c₂ * ((c₁ * c₂ * s * ((v₁ : K) * (v₁ : K))) + ((2 : K) * c₁ * c₂ * s * (v₁ : K) * (v₂ : K)) + ((4 : K) * c₁ * c₂ * s * (v₁ : K)) + ((2 : K) * c₁ * c₂ * s * (v₂ : K)) + ((3 : K) * c₁ * c₂ * s) - (1 : K))))]⟩,
       ⟨1, 3, [((((2 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s)) / (c₂ * c₂ * c₂ * c₂ * c₂ * ((c₁ * c₂ * s * ((v₁ : K) * (v₁ : K))) + ((2 : K) * c₁ * c₂ * s * (v₁ : K) * (v₂ : K)) + ((4 : K) * c₁ * c₂ * s * (v₁ : K)) + ((2 : K) * c₁ * c₂ * s * (v₂ : K)) + ((3 : K) * c₁ * c₂ * s) - (1 : K))))]⟩,
       ⟨1, 1, [((3 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * s * s + (6 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * s * s + (12 : K) * (v₁ : K) * c₁ * c₁ * s * s + (6 : K) * (v₂ : K) * c₁ * c₁ * s * s + (9 : K) * c₁ * c₁ * s * s)]⟩,
       ⟨1, 0, [(-(3 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₂ * s - (6 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₂ * s - (12 : K) * (v₁ : K) * c₁ * c₂ * s - (6 : K) * (v₂ : K) * c₁ * c₂ * s - (9 : K) * c₁ * c₂ * s)]⟩,
       ⟨1, 0, [(((-c₂)) / (c₁))]⟩,
       ⟨1, -1, [(((1 : K)) / ((3 : K) * c₁ * c₁ * s * s * ((v₁ : K) + (1 : K)) * ((v₁ : K) + ((2 : K) * (v₂ : K)) + (3 : K))))]⟩,
       ⟨1, 0, [(((-(1 : K))) / ((3 : K) * c₁ * c₂ * s * ((v₁ : K) + (1 : K)) * ((v₁ : K) + ((2 : K) * (v₂ : K)) + (3 : K))))]⟩,
       ⟨1, 0, [(((-c₁)) / (c₂))]⟩,
       ⟨⟨1, 0, [(((2 : K)) / ((3 : K) * c₁ * s * ((v₁ : K) + ((2 : K) * (v₂ : K)) + (3 : K))))]⟩, ⟨1, 0, [(((-(2 : K))) / ((3 : K) * s * ((v₁ : K) + ((2 : K) * (v₂ : K)) + (3 : K))))]⟩, ⟨1, 1, [(((-(1 : K))) / (c₁ * s * c₂ * c₂ * ((v₁ : K) + (1 : K)) * ((v₁ : K) + ((2 : K) * (v₂ : K)) + (3 : K))))]⟩, ⟨1, 1, [(((1 : K)) / (s * c₂ * c₂ * ((v₁ : K) + (1 : K)) * ((v₁ : K) + ((2 : K) * (v₂ : K)) + (3 : K))))]⟩⟩,
       ⟨⟨1, 1, [((3 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * s * s + (6 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * s * s + (12 : K) * (v₁ : K) * c₁ * c₁ * s * s + (6 : K) * (v₂ : K) * c₁ * c₁ * s * s + (9 : K) * c₁ * c₁ * s * s)]⟩, ⟨1, -1, [(-(3 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₂ * c₂ * s - (6 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₂ * c₂ * s - (12 : K) * (v₁ : K) * c₁ * c₂ * c₂ * s - (6 : K) * (v₂ : K) * c₁ * c₂ * c₂ * s - (9 : K) * c₁ * c₂ * c₂ * s)]⟩, ⟨1, 2, [(((c₁ * c₁ * s)) / (c₂ * c₂ * c₂))]⟩, ⟨1, 0, [(((-c₁)) / (c₂))]⟩⟩,
       ⟨⟨1, 0, [(-(3 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₂ * s - (6 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₂ * s - (12 : K) * (v₁ : K) * c₁ * c₂ * s - (6 : K) * (v₂ : K) * c₁ * c₂ * s - (9 : K) * c₁ * c₂ * s)]⟩, ⟨1, 0, [(((-(v₁ : K) * (v₁ : K) * c₁ * c₁ * c₂ * s - (2 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₂ * s - (4 : K) * (v₁ : K) * c₁ * c₁ * c₂ * s - (2 : K) * (v₂ : K) * c₁ * c₁ * c₂ * s - (3 : K) * c₁ * c₁ * c₂ * s)) / (((c₁ * c₂ * s * ((v₁ : K) * (v₁ : K))) + ((2 : K) * c₁ * c₂ * s * (v₁ : K) * (v₂ : K)) + ((4 : K) * c₁ * c₂ * s * (v₁ : K)) + ((2 : K) * c₁ * c₂ * s * (v₂ : K)) + ((3 : K) * c₁ * c₂ * s) - (1 : K))))]⟩, ⟨1, 0, [(((2 : K)) / (c₂))]⟩, ⟨1, 0, [((((2 : K) * c₁)) / ((3 : K) * c₂ * ((c₁ * c₂ * s * ((v₁ : K) * (v₁ : K))) + ((2 : K) * c₁ * c₂ * s * (v₁ : K) * (v₂ : K)) + ((4 : K) * c₁ * c₂ * s * (v₁ : K)) + ((2 : K) * c₁ * c₂ * s * (v₂ : K)) + ((3 : K) * c₁ * c₂ * s) - (1 : K))))]⟩⟩⟩ := by
  dsimp (config := { zeta := true, beta := true, iota := true, proj := true }) only [B1StepStgCond]
  try generalize h__d5 : (((3 : K) * c₁ * c₂ * s * ((v₁ : K) * (v₁ : K))) + ((6 : K) * c₁ * c₂ * s * (v₁ : K) * (v₂ : K)) + ((12 : K) * c₁ * c₂ * s * (v₁ : K)) + ((6 : K) * c₁ * c₂ * s * (v₂ : K)) + ((9 : K) * c₁ * c₂ * s) - (2 : K)) = d__5 at *
  try generalize h__d8 : ((c₁ * c₂ * s * ((v₁ : K) * (v₁ : K))) + ((2 : K) * c₁ * c₂ * s * (v₁ : K) * (v₂ : K)) + ((4 : K) * c₁ * c₂ * s * (v₁ : K)) + ((2 : K) * c₁ * c₂ * s * (v₂ : K)) + ((3 : K) * c₁ * c₂ * s) + (1 : K)) = d__8 at *
  try generalize h__d9 : ((c₁ * c₂ * s * ((v₁ : K) * (v₁ : K))) + ((2 : K) * c₁ * c₂ * s * (v₁ : K) * (v₂ : K)) + ((4 : K) * c₁ * c₂ * s * (v₁ : K)) + ((2 : K) * c₁ * c₂ * s * (v₂ : K)) + ((3 : K) * c₁ * c₂ * s) - (1 : K)) = d__9 at *
  try generalize h__d6 : (((6 : K) * s * (v₁ : K)) + ((12 : K) * s * (v₂ : K)) + ((18 : K) * s) + (v₁ : K) + (v₂ : K) + (2 : K)) = d__6 at *
  try generalize h__d2 : ((v₁ : K) + ((2 : K) * (v₂ : K)) + (3 : K)) = d__2 at *
  try generalize h__d4 : ((v₁ : K) + (v₂ : K) + (2 : K)) = d__4 at *
  try generalize h__d7 : (((9 : K) * s) - (2 : K)) = d__7 at *
  try generalize h__d3 : ((v₁ : K) - (v₂ : K)) = d__3 at *
  try generalize h__d1 : ((v₁ : K) + (1 : K)) = d__1 at *
  refine ⟨⟨by omega, by omega, by omega, by omega, by omega, by omega,
      by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
      by omega, by omega, by omega, by omega⟩,
     ⟨by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-3 : K) ≠ 0)) hc1) hs) (mul_ne_zero (hc2) hc2))⟩, by b1_jp,
      (by b1_om), by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero ((by norm_num : (-2 : K) ≠ 0)) hc1) (mul_ne_zero (hc2) hc2))⟩, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-4 : K) ≠ 0)) hv_nz1) hc1) hc1) (hs_nz5))⟩, by b1_jp,
      (by b1_om), by b1_jp⟩,
     ⟨⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (4 : K) ≠ 0)) hs) hv_nz1) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2) hs_nz5)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (4 : K) ≠ 0)) hs) hv_nz1) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2) hs_nz5)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (4 : K) ≠ 0)) hs) hv_nz1) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2) hs_nz5)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-6 : K) ≠ 0)) hs) hv_nz1) hc1) hc1) (hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-6 : K) ≠ 0)) hs) hv_nz1) hc1) hc1) (hc2)), by b1_om, by b1_om, by b1_eq⟩,
      by b1_jp,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-2 : K) ≠ 0)) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (3 : K) ≠ 0)) hc2) hc2) hs_nz5)), by b1_om, by b1_om, by b1_eq⟩⟩,
     ⟨by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev⟩,
     ⟨by b1_jp, ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (2 : K) ≠ 0)) hc1) hs) hv_nz1⟩, by b1_jp, by b1_jp,
      by b1_jp, (by b1_om), by b1_jp,
      by b1_jp, by b1_jp, ⟨by b1_om, by b1_om, by b1_om, by b1_zto, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-2 : K) ≠ 0)) hc1) hc1) hs_nz1) (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (3 : K) ≠ 0)) hc2) hc2) hs_nz5))⟩, by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_zto, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-2 : K) ≠ 0)) hs) hs) hc1) hc1) hc1) hc1) hc1) hc1) hv_nz1) hv_nz2) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2) hc2) hs_nz5))⟩, by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp⟩,
     ⟨⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-2 : K) ≠ 0)) hs) hc1) hc1) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2) hc2) hc2) hc2) hs_nz5)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-2 : K) ≠ 0)) hs) hc1) hc1) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2) hc2) hc2) hc2) hs_nz5)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-2 : K) ≠ 0)) hs) hc1) hc1) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2) hc2) hc2) hc2) hs_nz5)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (3 : K) ≠ 0)) hc1) hc1) hs) hs) hv_nz1) hv_nz2, by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-3 : K) ≠ 0)) hc1) hc2) hs) hv_nz1) hv_nz2, by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero ((by norm_num : (-1 : K) ≠ 0)) hc2) (hc1)), by b1_om, by b1_om, by b1_eq⟩,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp⟩⟩

set_option linter.unusedVariables false in
set_option maxHeartbeats 2400000 in
private theorem c1b_Bp_eq1_L3_cond {K : Type u} [Field K] [CharZero K]
    (v₁ v₂ v₃ : ℤ) {c₁ c₂ s : K}
    (hc1 : c₁ ≠ 0) (hc2 : c₂ ≠ 0) (hs : s ≠ 0)
    (hv2 : 0 ≤ v₂)
    (hv3 : v₃ = v₁ + v₂ + 2)
    (hneq : v₁ ≠ v₂)
    (hd1 : v₁ ≠ -1)
    (hd2 : v₁ + v₂ + 2 ≠ 0)
    (hd3 : v₁ + 2 * v₂ + 3 ≠ 0)
    (hv_nz1 : ((v₁ : K) + (1 : K)) ≠ 0)
    (hv_nz2 : ((v₁ : K) + ((2 : K) * (v₂ : K)) + (3 : K)) ≠ 0)
    (hv_nz3 : ((v₁ : K) - (v₂ : K)) ≠ 0)
    (hv_nz4 : ((v₁ : K) + (v₂ : K) + (2 : K)) ≠ 0)
    (hs_nz1 : (((3 : K) * c₁ * c₂ * s * ((v₁ : K) * (v₁ : K))) + ((6 : K) * c₁ * c₂ * s * (v₁ : K) * (v₂ : K)) + ((12 : K) * c₁ * c₂ * s * (v₁ : K)) + ((6 : K) * c₁ * c₂ * s * (v₂ : K)) + ((9 : K) * c₁ * c₂ * s) - (2 : K)) ≠ 0)
    (hs_nz2 : (((6 : K) * s * (v₁ : K)) + ((12 : K) * s * (v₂ : K)) + ((18 : K) * s) + (v₁ : K) + (v₂ : K) + (2 : K)) ≠ 0)
    (hs_nz3 : (((9 : K) * s) - (2 : K)) ≠ 0)
    (hs_nz4 : ((c₁ * c₂ * s * ((v₁ : K) * (v₁ : K))) + ((2 : K) * c₁ * c₂ * s * (v₁ : K) * (v₂ : K)) + ((4 : K) * c₁ * c₂ * s * (v₁ : K)) + ((2 : K) * c₁ * c₂ * s * (v₂ : K)) + ((3 : K) * c₁ * c₂ * s) + (1 : K)) ≠ 0)
    (hs_nz5 : ((c₁ * c₂ * s * ((v₁ : K) * (v₁ : K))) + ((2 : K) * c₁ * c₂ * s * (v₁ : K) * (v₂ : K)) + ((4 : K) * c₁ * c₂ * s * (v₁ : K)) + ((2 : K) * c₁ * c₂ * s * (v₂ : K)) + ((3 : K) * c₁ * c₂ * s) - (1 : K)) ≠ 0) :
    B1StepStgCond ⟨.XE (.TL), .XR, .XE (.TL), .XL, .XL, .XE (.TR), .XL, .XE (.TL), .XR, .XE (.TE 0), .XE (.TE 0), .XL, .XE (.TE 0), .XL, .XL, .XL⟩ (v₁) (v₂) (v₁ + v₂ + 2) (c₁) c₂
      ⟨(-v₃), (v₁ - v₃ + 1), (-v₂), (v₁ - v₂)⟩ ⟨(-v₃), (2 * v₁ - 2 * v₃ + 2), 1, (2 * v₁ - v₃ + 2)⟩ ⟨(-v₃), (-v₂ - 1), (-v₂), (-2 * v₂ + v₃ - 2)⟩
      ⟨⟨1, 1, [(-(v₁ : K) * c₁ * s - c₁ * s)]⟩, ⟨1, 1, [((((2 : K) * (v₁ : K) * c₁ * c₁ * s + (2 : K) * c₁ * c₁ * s)) / ((3 : K)))]⟩, ⟨1, 0, [(((1 : K)) / ((2 : K) * c₂))]⟩, ⟨1, 0, [(((-c₁)) / ((3 : K) * c₂))]⟩⟩
      ⟨⟨1, 0, [(-(1 : K))]⟩, ⟨1, 0, [(((-(3 : K) * (v₁ : K) * c₁ * c₁ * s - (3 : K) * c₁ * c₁ * s)) / ((8 : K)))]⟩, ⟨1, 0, [((((v₁ : K) * (v₁ : K) * c₁ * c₂ * s + (2 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₂ * s + (4 : K) * (v₁ : K) * c₁ * c₂ * s + (2 : K) * (v₂ : K) * c₁ * c₂ * s + (3 : K) * c₁ * c₂ * s - (1 : K))) / (c₁ * c₂ * s * ((v₁ : K) + (1 : K))))]⟩, ⟨1, 0, [((((3 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₂ * s + (6 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₂ * s + (12 : K) * (v₁ : K) * c₁ * c₁ * c₂ * s + (6 : K) * (v₂ : K) * c₁ * c₁ * c₂ * s + (9 : K) * c₁ * c₁ * c₂ * s - (3 : K) * c₁)) / ((8 : K) * c₂))]⟩⟩
      ⟨⟨1, 0, [(-(3 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₂ * s - (6 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₂ * s - (12 : K) * (v₁ : K) * c₁ * c₂ * s - (6 : K) * (v₂ : K) * c₁ * c₂ * s - (9 : K) * c₁ * c₂ * s)]⟩, ⟨1, 0, [(((-(v₁ : K) * (v₁ : K) * c₁ * c₁ * c₂ * s - (2 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₂ * s - (4 : K) * (v₁ : K) * c₁ * c₁ * c₂ * s - (2 : K) * (v₂ : K) * c₁ * c₁ * c₂ * s - (3 : K) * c₁ * c₁ * c₂ * s)) / (((c₁ * c₂ * s * ((v₁ : K) * (v₁ : K))) + ((2 : K) * c₁ * c₂ * s * (v₁ : K) * (v₂ : K)) + ((4 : K) * c₁ * c₂ * s * (v₁ : K)) + ((2 : K) * c₁ * c₂ * s * (v₂ : K)) + ((3 : K) * c₁ * c₂ * s) - (1 : K))))]⟩, ⟨1, 0, [(((2 : K)) / (c₂))]⟩, ⟨1, 0, [((((2 : K) * c₁)) / ((3 : K) * c₂ * ((c₁ * c₂ * s * ((v₁ : K) * (v₁ : K))) + ((2 : K) * c₁ * c₂ * s * (v₁ : K) * (v₂ : K)) + ((4 : K) * c₁ * c₂ * s * (v₁ : K)) + ((2 : K) * c₁ * c₂ * s * (v₂ : K)) + ((3 : K) * c₁ * c₂ * s) - (1 : K))))]⟩⟩
      ⟨(-v₃), (v₁ - v₃ + 1), (-v₂), (v₁ - v₂)⟩ ⟨(-v₃), (v₁ + v₂ - v₃ + 2), (-2 * v₂ - 1), (v₁ - v₂)⟩ ⟨(-v₃), (v₁ - v₃ + 1), (-v₂), (v₁ - v₂)⟩
      ⟨⟨1, 1, [((((v₁ : K) * c₁ * c₁ * s + c₁ * c₁ * s)) / ((3 : K) * c₂))]⟩,
       ⟨1, 0, [(((-(3 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₂ * s - (6 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₂ * s - (12 : K) * (v₁ : K) * c₁ * c₁ * c₂ * s - (6 : K) * (v₂ : K) * c₁ * c₁ * c₂ * s - (9 : K) * c₁ * c₁ * c₂ * s + (3 : K) * c₁)) / ((8 : K) * c₂))]⟩,
       ⟨1, 0, [(((-(2 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * s - (4 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * s - (8 : K) * (v₁ : K) * c₁ * c₁ * s - (4 : K) * (v₂ : K) * c₁ * c₁ * s - (6 : K) * c₁ * c₁ * s)) / (((c₁ * c₂ * s * ((v₁ : K) * (v₁ : K))) + ((2 : K) * c₁ * c₂ * s * (v₁ : K) * (v₂ : K)) + ((4 : K) * c₁ * c₂ * s * (v₁ : K)) + ((2 : K) * c₁ * c₂ * s * (v₂ : K)) + ((3 : K) * c₁ * c₂ * s) - (1 : K))))]⟩,
       ⟨1, 1, [((v₁ : K) * c₁ * s + c₁ * s)]⟩,
       ⟨1, 0, [(((-(3 : K) * (v₁ : K) * (v₁ : K) * c₁ * s - (6 : K) * (v₁ : K) * (v₂ : K) * c₁ * s - (12 : K) * (v₁ : K) * c₁ * s - (6 : K) * (v₂ : K) * c₁ * s - (9 : K) * c₁ * s)) / ((2 : K)))]⟩,
       ⟨1, 1, [(((-(2 : K) * c₁)) / ((3 : K) * c₂ * c₂))]⟩,
       ⟨1, 0, [(((-(2 : K) * c₁)) / ((3 : K) * c₂ * c₂))]⟩,
       ⟨1, 0, [(((c₁ * c₁)) / ((4 : K) * c₂ * c₂))]⟩,
       ⟨1, 1, [((v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * s * s + (2 : K) * (v₁ : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * s * s + (5 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * s * s + (4 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * s * s + (7 : K) * (v₁ : K) * c₁ * c₁ * c₁ * s * s + (2 : K) * (v₂ : K) * c₁ * c₁ * c₁ * s * s + (3 : K) * c₁ * c₁ * c₁ * s * s)]⟩,
       ⟨1, 0, [((((v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * s + (2 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s + (4 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * s + (2 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s + (3 : K) * c₁ * c₁ * c₁ * c₁ * s)) / ((4 : K) * c₂ * c₂))]⟩,
       ⟨1, 1, [(((-(v₁ : K) * c₁ * c₁ * c₁ * c₁ * s - c₁ * c₁ * c₁ * c₁ * s)) / ((6 : K) * c₂ * c₂))]⟩,
       ⟨1, 1, [(((-(3 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * s * s - (6 : K) * (v₁ : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s * s - (15 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * s * s - (12 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s * s - (21 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * s * s - (6 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s * s - (9 : K) * c₁ * c₁ * c₁ * c₁ * s * s)) / ((8 : K)))]⟩,
       ⟨1, 0, [((((3 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * s * s + (6 : K) * (v₁ : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s * s + (15 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * s * s + (12 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s * s + (21 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * s * s + (6 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s * s + (9 : K) * c₁ * c₁ * c₁ * c₁ * s * s)) / ((8 : K)))]⟩,
       ⟨1, 1, [((((v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s + (2 : K) * (v₁ : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s + (5 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s + (4 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s + (7 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s + (2 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s + (3 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s)) / ((4 : K) * c₂ * c₂))]⟩,
       ⟨1, 1, [(((-(2 : K) * (v₁ : K) * c₁ * c₁ * s - (2 : K) * c₁ * c₁ * s)) / ((3 : K)))]⟩,
       ⟨1, 0, [((v₁ : K) * (v₁ : K) * c₁ * c₁ * s + (2 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * s + (4 : K) * (v₁ : K) * c₁ * c₁ * s + (2 : K) * (v₂ : K) * c₁ * c₁ * s + (3 : K) * c₁ * c₁ * s)]⟩,
       ⟨1, -1, [(((-(3 : K) * c₂ * c₂)) / ((2 : K) * c₁))]⟩,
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
       ⟨1, 0, [(((-(3 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * s - (6 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * s - (12 : K) * (v₁ : K) * c₁ * c₁ * s - (6 : K) * (v₂ : K) * c₁ * c₁ * s - (9 : K) * c₁ * c₁ * s)) / ((2 : K)))]⟩,
       ⟨1, 0, [(((-(3 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₂ * s - (6 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₂ * s - (12 : K) * (v₁ : K) * c₁ * c₂ * s - (6 : K) * (v₂ : K) * c₁ * c₂ * s - (9 : K) * c₁ * c₂ * s)) / ((2 : K)))]⟩,
       ⟨1, 0, [((((3 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₂ * s * s + (12 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂ * s * s + (24 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₂ * s * s + (12 : K) * (v₁ : K) * (v₁ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂ * s * s + (60 : K) * (v₁ : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂ * s * s + (66 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₂ * s * s + (24 : K) * (v₁ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂ * s * s + (84 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂ * s * s + (72 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₂ * s * s + (12 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂ * s * s + (36 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂ * s * s + (27 : K) * c₁ * c₁ * c₁ * c₂ * s * s)) / ((2 : K)))]⟩,
       ⟨1, 1, [(((-(2 : K) * c₁ * c₁)) / ((3 : K) * c₂ * c₂))]⟩,
       ⟨1, 1, [(((-(2 : K) * c₁)) / ((3 : K) * c₂))]⟩,
       ⟨1, 0, [(((c₁ * c₁)) / ((4 : K) * c₂ * c₂))]⟩,
       ⟨1, 0, [(((-c₁ * c₁ * c₁)) / ((6 : K) * c₂ * c₂ * c₂))]⟩,
       ⟨1, 0, [(((-(5 : K) * c₁ * c₁)) / ((12 : K) * c₂ * c₂))]⟩,
       ⟨1, 1, [(((c₁ * c₁ * c₁ * c₁)) / ((6 : K) * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 1, [(((-(v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s - (2 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s - (4 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s - (2 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s - (3 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s)) / ((6 : K) * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 1, [((((v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ * s * s + (4 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ * s * s + (8 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ * s * s + (4 : K) * (v₁ : K) * (v₁ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ * s * s + (20 : K) * (v₁ : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ * s * s + (22 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ * s * s + (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s + (8 : K) * (v₁ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ * s * s + (28 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ * s * s + (2 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s + (24 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ * s * s + (4 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s + (4 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ * s * s + (12 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ * s * s + (2 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s + (9 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ * s * s + (3 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s)) / ((4 : K) * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 1, [((((v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s + (2 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s + (4 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s + (2 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s + (3 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s)) / ((6 : K) * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 1, [(((-(v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s - (2 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s - (4 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s - (2 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s - (3 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s)) / ((6 : K) * c₂ * c₂ * c₂))]⟩,
       ⟨1, 1, [(((-(v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s - (2 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s - (4 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s - (2 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s - (3 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s)) / ((6 : K) * c₂ * c₂ * c₂))]⟩,
       ⟨1, 0, [((((3 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₂ * s + (6 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₂ * s + (12 : K) * (v₁ : K) * c₁ * c₂ * s + (6 : K) * (v₂ : K) * c₁ * c₂ * s + (9 : K) * c₁ * c₂ * s + (3 : K))) / ((2 : K)))]⟩,
       ⟨1, 0, [(1 : K)]⟩,
       ⟨1, 0, [(((-c₂)) / (c₁))]⟩,
       ⟨1, 0, [(((2 : K)) / ((3 : K) * ((c₁ * c₂ * s * ((v₁ : K) * (v₁ : K))) + ((2 : K) * c₁ * c₂ * s * (v₁ : K) * (v₂ : K)) + ((4 : K) * c₁ * c₂ * s * (v₁ : K)) + ((2 : K) * c₁ * c₂ * s * (v₂ : K)) + ((3 : K) * c₁ * c₂ * s) + (1 : K))))]⟩,
       ⟨1, 0, [(1 : K)]⟩,
       ⟨1, 0, [(((-c₁)) / (c₂))]⟩,
       ⟨⟨1, 1, [((((2 : K) * (v₁ : K) * c₁ * s + (2 : K) * c₁ * s)) / ((3 : K) * ((c₁ * c₂ * s * ((v₁ : K) * (v₁ : K))) + ((2 : K) * c₁ * c₂ * s * (v₁ : K) * (v₂ : K)) + ((4 : K) * c₁ * c₂ * s * (v₁ : K)) + ((2 : K) * c₁ * c₂ * s * (v₂ : K)) + ((3 : K) * c₁ * c₂ * s) + (1 : K))))]⟩, ⟨1, 1, [(((-(2 : K) * (v₁ : K) * c₁ * c₁ * s - (2 : K) * c₁ * c₁ * s)) / ((3 : K)))]⟩, ⟨1, 0, [(((-(v₁ : K) * (v₁ : K) * c₁ * s - (2 : K) * (v₁ : K) * (v₂ : K) * c₁ * s - (4 : K) * (v₁ : K) * c₁ * s - (2 : K) * (v₂ : K) * c₁ * s - (3 : K) * c₁ * s)) / (((c₁ * c₂ * s * ((v₁ : K) * (v₁ : K))) + ((2 : K) * c₁ * c₂ * s * (v₁ : K) * (v₂ : K)) + ((4 : K) * c₁ * c₂ * s * (v₁ : K)) + ((2 : K) * c₁ * c₂ * s * (v₂ : K)) + ((3 : K) * c₁ * c₂ * s) + (1 : K))))]⟩, ⟨1, 0, [((v₁ : K) * (v₁ : K) * c₁ * c₁ * s + (2 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * s + (4 : K) * (v₁ : K) * c₁ * c₁ * s + (2 : K) * (v₂ : K) * c₁ * c₁ * s + (3 : K) * c₁ * c₁ * s)]⟩⟩,
       ⟨⟨1, 0, [((((3 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₂ * s + (6 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₂ * s + (12 : K) * (v₁ : K) * c₁ * c₂ * s + (6 : K) * (v₂ : K) * c₁ * c₂ * s + (9 : K) * c₁ * c₂ * s + (3 : K))) / ((2 : K)))]⟩, ⟨1, -1, [((((9 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₂ * c₂ * s + (18 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₂ * c₂ * s + (36 : K) * (v₁ : K) * c₁ * c₂ * c₂ * s + (18 : K) * (v₂ : K) * c₁ * c₂ * c₂ * s + (27 : K) * c₁ * c₂ * c₂ * s + (9 : K) * c₂)) / ((4 : K)))]⟩, ⟨1, 1, [(((-(2 : K) * c₁)) / ((3 : K) * c₂ * c₂))]⟩, ⟨1, 0, [(((-c₁)) / (c₂))]⟩⟩,
       ⟨⟨1, 0, [(1 : K)]⟩, ⟨1, 0, [(((-(3 : K) * c₁)) / ((8 : K)))]⟩, ⟨1, 0, [(((2 : K)) / ((3 : K) * c₂))]⟩, ⟨1, 0, [(((-c₁)) / ((4 : K) * c₂))]⟩⟩⟩ := by
  dsimp (config := { zeta := true, beta := true, iota := true, proj := true }) only [B1StepStgCond]
  try generalize h__d5 : (((3 : K) * c₁ * c₂ * s * ((v₁ : K) * (v₁ : K))) + ((6 : K) * c₁ * c₂ * s * (v₁ : K) * (v₂ : K)) + ((12 : K) * c₁ * c₂ * s * (v₁ : K)) + ((6 : K) * c₁ * c₂ * s * (v₂ : K)) + ((9 : K) * c₁ * c₂ * s) - (2 : K)) = d__5 at *
  try generalize h__d8 : ((c₁ * c₂ * s * ((v₁ : K) * (v₁ : K))) + ((2 : K) * c₁ * c₂ * s * (v₁ : K) * (v₂ : K)) + ((4 : K) * c₁ * c₂ * s * (v₁ : K)) + ((2 : K) * c₁ * c₂ * s * (v₂ : K)) + ((3 : K) * c₁ * c₂ * s) + (1 : K)) = d__8 at *
  try generalize h__d9 : ((c₁ * c₂ * s * ((v₁ : K) * (v₁ : K))) + ((2 : K) * c₁ * c₂ * s * (v₁ : K) * (v₂ : K)) + ((4 : K) * c₁ * c₂ * s * (v₁ : K)) + ((2 : K) * c₁ * c₂ * s * (v₂ : K)) + ((3 : K) * c₁ * c₂ * s) - (1 : K)) = d__9 at *
  try generalize h__d6 : (((6 : K) * s * (v₁ : K)) + ((12 : K) * s * (v₂ : K)) + ((18 : K) * s) + (v₁ : K) + (v₂ : K) + (2 : K)) = d__6 at *
  try generalize h__d2 : ((v₁ : K) + ((2 : K) * (v₂ : K)) + (3 : K)) = d__2 at *
  try generalize h__d4 : ((v₁ : K) + (v₂ : K) + (2 : K)) = d__4 at *
  try generalize h__d7 : (((9 : K) * s) - (2 : K)) = d__7 at *
  try generalize h__d3 : ((v₁ : K) - (v₂ : K)) = d__3 at *
  try generalize h__d1 : ((v₁ : K) + (1 : K)) = d__1 at *
  refine ⟨⟨by omega, by omega, by omega, by omega, by omega, by omega,
      by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
      by omega, by omega, by omega, by omega⟩,
     ⟨by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-3 : K) ≠ 0)) hc1) hs) hv_nz1) hv_nz2) ((by norm_num : (2 : K) ≠ 0)))⟩, by b1_jp,
      (by b1_om), by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero ((by norm_num : (-2 : K) ≠ 0)) hc1) (mul_ne_zero (mul_ne_zero ((by norm_num : (3 : K) ≠ 0)) hc2) hc2))⟩, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (3 : K) ≠ 0)) hs) hs) hc1) hc1) hc1) hc1) hv_nz2) hv_nz1) hv_nz1) ((by norm_num : (8 : K) ≠ 0)))⟩, by b1_jp,
      (by b1_om), by b1_jp⟩,
     ⟨⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hs) hs) hc1) hc1) hc1) hc1) hc1) hv_nz2) hv_nz1) hv_nz1) (mul_ne_zero (mul_ne_zero ((by norm_num : (4 : K) ≠ 0)) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hs) hs) hc1) hc1) hc1) hc1) hc1) hv_nz2) hv_nz1) hv_nz1) (mul_ne_zero (mul_ne_zero ((by norm_num : (4 : K) ≠ 0)) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hs) hs) hc1) hc1) hc1) hc1) hc1) hv_nz2) hv_nz1) hv_nz1) (mul_ne_zero (mul_ne_zero ((by norm_num : (4 : K) ≠ 0)) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hs) hs) hc1) hc1) hc1) hv_nz2) hv_nz1) hv_nz1, by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hs) hs) hc1) hc1) hc1) hv_nz2) hv_nz1) hv_nz1, by b1_om, by b1_om, by b1_eq⟩,
      by b1_jp,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (hc1) hc1) (mul_ne_zero (mul_ne_zero ((by norm_num : (4 : K) ≠ 0)) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩⟩,
     ⟨by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev⟩,
     ⟨by b1_jp, ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-3 : K) ≠ 0)) hc1) hc2) hs) hv_nz1) hv_nz2) ((by norm_num : (2 : K) ≠ 0)))⟩, by b1_jp, by b1_jp,
      by b1_jp, (by b1_om), by b1_jp,
      by b1_jp, by b1_jp, ⟨by b1_om, by b1_om, by b1_om, by b1_zto, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-5 : K) ≠ 0)) hc1) hc1) (mul_ne_zero (mul_ne_zero ((by norm_num : (12 : K) ≠ 0)) hc2) hc2))⟩, by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_zto, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (6 : K) ≠ 0)) hc2) hc2) hc2) hc2))⟩, by b1_jp,
      (by b1_om), by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_zto, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hv_nz1) hv_nz2) hs) hc1) hc1) hc1) hc1) hc1) hc1) hs_nz4) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (4 : K) ≠ 0)) hc2) hc2) hc2) hc2))⟩, by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp⟩,
     ⟨⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hs) hc1) hc1) hc1) hc1) hc1) hc1) hv_nz1) hv_nz2) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (6 : K) ≠ 0)) hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hs) hc1) hc1) hc1) hc1) hc1) hc1) hv_nz1) hv_nz2) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (6 : K) ≠ 0)) hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hs) hc1) hc1) hc1) hc1) hc1) hc1) hv_nz1) hv_nz2) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (6 : K) ≠ 0)) hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero ((by norm_num : (3 : K) ≠ 0)) hs_nz4) ((by norm_num : (2 : K) ≠ 0))), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (by norm_num : (1 : K) ≠ 0), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero ((by norm_num : (-1 : K) ≠ 0)) hc2) (hc1)), by b1_om, by b1_om, by b1_eq⟩,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp⟩⟩

set_option linter.unusedVariables false in
set_option maxHeartbeats 2400000 in
private theorem c1b_Bp_eq1_R0_cond {K : Type u} [Field K] [CharZero K]
    (v₁ v₂ v₃ : ℤ) {c₁ c₂ s : K}
    (hc1 : c₁ ≠ 0) (hc2 : c₂ ≠ 0) (hs : s ≠ 0)
    (hv2 : 0 ≤ v₂)
    (hv3 : v₃ = v₁ + v₂ + 2)
    (hneq : v₁ ≠ v₂)
    (hd1 : v₁ ≠ -1)
    (hd2 : v₁ + v₂ + 2 ≠ 0)
    (hd3 : v₁ + 2 * v₂ + 3 ≠ 0)
    (hv_nz1 : ((v₁ : K) + (1 : K)) ≠ 0)
    (hv_nz2 : ((v₁ : K) + ((2 : K) * (v₂ : K)) + (3 : K)) ≠ 0)
    (hv_nz3 : ((v₁ : K) - (v₂ : K)) ≠ 0)
    (hv_nz4 : ((v₁ : K) + (v₂ : K) + (2 : K)) ≠ 0)
    (hs_nz1 : (((3 : K) * c₁ * c₂ * s * ((v₁ : K) * (v₁ : K))) + ((6 : K) * c₁ * c₂ * s * (v₁ : K) * (v₂ : K)) + ((12 : K) * c₁ * c₂ * s * (v₁ : K)) + ((6 : K) * c₁ * c₂ * s * (v₂ : K)) + ((9 : K) * c₁ * c₂ * s) - (2 : K)) ≠ 0)
    (hs_nz2 : (((6 : K) * s * (v₁ : K)) + ((12 : K) * s * (v₂ : K)) + ((18 : K) * s) + (v₁ : K) + (v₂ : K) + (2 : K)) ≠ 0)
    (hs_nz3 : (((9 : K) * s) - (2 : K)) ≠ 0)
    (hs_nz4 : ((c₁ * c₂ * s * ((v₁ : K) * (v₁ : K))) + ((2 : K) * c₁ * c₂ * s * (v₁ : K) * (v₂ : K)) + ((4 : K) * c₁ * c₂ * s * (v₁ : K)) + ((2 : K) * c₁ * c₂ * s * (v₂ : K)) + ((3 : K) * c₁ * c₂ * s) + (1 : K)) ≠ 0)
    (hs_nz5 : ((c₁ * c₂ * s * ((v₁ : K) * (v₁ : K))) + ((2 : K) * c₁ * c₂ * s * (v₁ : K) * (v₂ : K)) + ((4 : K) * c₁ * c₂ * s * (v₁ : K)) + ((2 : K) * c₁ * c₂ * s * (v₂ : K)) + ((3 : K) * c₁ * c₂ * s) - (1 : K)) ≠ 0) :
    B1StepStgCond ⟨.XE (.TL), .XR, .XE (.TL), .XL, .XL, .XE (.TR), .XL, .XL, .XR, .XE (.TE 0), .XE (.TE 0), .XL, .XR, .XL, .XL, .XL⟩ (v₁) (v₂) (v₁ + v₂ + 2) (c₁) c₂
      ⟨(-v₁ - 1), 0, (-v₂), (v₁ - v₂)⟩ ⟨(-v₁ - 1), 0, (-v₂), (v₁ - v₂)⟩ ⟨(-v₁ - 1), 0, (-v₂), (v₁ - v₂)⟩
      ⟨⟨4, 1, [(2 : K)]⟩, ⟨4, 1, [(-c₁)]⟩, ⟨4, 0, [(((1 : K)) / (c₂))]⟩, ⟨4, 0, [(((-c₁)) / ((2 : K) * c₂))]⟩⟩
      ⟨⟨4, 1, [(3 : K)]⟩, ⟨4, 1, [(((-(3 : K) * c₁)) / ((2 : K)))]⟩, ⟨4, 0, [(((1 : K)) / (c₂))]⟩, ⟨4, 0, [(((-c₁)) / ((2 : K) * c₂))]⟩⟩
      ⟨⟨4, 1, [(3 : K)]⟩, ⟨4, 1, [(-c₁)]⟩, ⟨4, 0, [(((2 : K)) / (c₂))]⟩, ⟨4, 0, [(((-(2 : K) * c₁)) / ((3 : K) * c₂))]⟩⟩
      ⟨(-2 * v₁ + v₃ - 2), (-v₁ + v₃ - 1), (-v₁ - v₂ + v₃ - 1), (-v₂ + v₃ - 1)⟩ ⟨(-v₃), (v₁ + v₂ - v₃ + 2), (-2 * v₂ - 1), (v₁ - v₂)⟩ ⟨(-v₃), (v₁ - v₃ + 1), (-v₂), (v₁ - v₂)⟩
      ⟨⟨4, 1, [(((-c₁)) / (c₂))]⟩,
       ⟨4, 1, [(((-(3 : K) * c₁)) / ((2 : K) * c₂))]⟩,
       ⟨4, 1, [(((-(2 : K) * c₁)) / (c₂))]⟩,
       ⟨4, 2, [(6 : K)]⟩,
       ⟨4, 1, [(((3 : K)) / (c₂)), (((-(2 : K) * c₁)) / (c₂))]⟩,
       ⟨4, 1, [(((-(4 : K) * c₁)) / ((3 : K) * c₂ * c₂))]⟩,
       ⟨4, 0, [(((-c₁)) / (c₂ * c₂)), ((((2 : K) * c₁ * c₁)) / ((3 : K) * c₂ * c₂))]⟩,
       ⟨4, 0, [(((c₁ * c₁)) / ((3 : K) * c₂ * c₂))]⟩,
       ⟨4, 3, [(((-(9 : K) * c₁)) / (c₂))]⟩,
       ⟨4, 1, [(((-c₁ * c₁ * c₁)) / ((2 : K) * c₂ * c₂ * c₂))]⟩,
       ⟨4, 2, [(((-c₁ * c₁ * c₁)) / (c₂ * c₂))]⟩,
       ⟨4, 3, [((((3 : K) * c₁ * c₁)) / (c₂))]⟩,
       ⟨4, 2, [(((-(9 : K) * c₁ * c₁)) / ((4 : K) * c₂)), (((-(3 : K) * c₁ * c₁ * c₁)) / ((2 : K) * c₂))]⟩,
       ⟨4, 3, [(((-(3 : K) * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂))]⟩,
       ⟨4, 2, [(-(3 : K) * c₁)]⟩,
       ⟨4, 1, [(((-(3 : K) * c₁)) / ((2 : K) * c₂))]⟩,
       ⟨4, -1, [(((-(3 : K) * c₂ * c₂)) / ((4 : K) * c₁)), (((-c₂ * c₂)) / ((2 : K)))]⟩,
       ⟨4, 0, [(((-c₁)) / ((3 : K)))]⟩,
       ⟨4, 0, [(1 : K), (((-(2 : K) * c₁)) / ((3 : K)))]⟩,
       ⟨4, 0, [(1 : K), ((((2 : K) * c₁)) / ((3 : K)))]⟩,
       ⟨4, 0, [(1 : K), (((-(2 : K) * c₁)) / ((3 : K)))]⟩,
       ⟨4, 0, [c₁, (((-(2 : K) * (v₁ : K) * c₁ * c₁)) / ((3 : K))), ((((2 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ - (2 : K) * (v₁ : K) * c₁ * c₁ * c₁)) / ((9 : K))), (((-(4 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ + (12 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ - (8 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁)) / ((81 : K)))]⟩,
       ⟨1, 0, [c₂]⟩,
       ⟨1, 0, [(1 : K)]⟩,
       ⟨4, 0, [c₁, ((((2 : K) * (v₁ : K) * c₁ * c₁)) / ((3 : K))), ((((2 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ - (2 : K) * (v₁ : K) * c₁ * c₁ * c₁)) / ((9 : K))), ((((4 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ - (12 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ + (8 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁)) / ((81 : K)))]⟩,
       ⟨4, 0, [c₂, ((((2 : K) * (v₂ : K) * c₁ * c₂)) / ((3 : K))), ((((2 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₂ - (2 : K) * (v₂ : K) * c₁ * c₁ * c₂)) / ((9 : K))), ((((4 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂ - (12 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂ + (8 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂)) / ((81 : K)))]⟩,
       ⟨1, 0, [(1 : K)]⟩,
       ⟨4, 0, [c₁, (((-(2 : K) * (v₁ : K) * c₁ * c₁)) / ((3 : K))), ((((2 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ - (2 : K) * (v₁ : K) * c₁ * c₁ * c₁)) / ((9 : K))), (((-(4 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ + (12 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ - (8 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁)) / ((81 : K)))]⟩,
       ⟨4, 0, [c₂, (((-(2 : K) * (v₂ : K) * c₁ * c₂)) / ((3 : K))), ((((2 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₂ - (2 : K) * (v₂ : K) * c₁ * c₁ * c₂)) / ((9 : K))), (((-(4 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂ + (12 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂ - (8 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂)) / ((81 : K)))]⟩,
       ⟨4, 0, [(1 : K), (((-(2 : K) * (v₁ : K) * c₁ - (2 : K) * (v₂ : K) * c₁ - (4 : K) * c₁)) / ((3 : K))), ((((2 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ + (4 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ + (6 : K) * (v₁ : K) * c₁ * c₁ + (2 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ + (6 : K) * (v₂ : K) * c₁ * c₁ + (4 : K) * c₁ * c₁)) / ((9 : K))), (((-(4 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ - (12 : K) * (v₁ : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ - (12 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ - (12 : K) * (v₁ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ - (24 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ - (8 : K) * (v₁ : K) * c₁ * c₁ * c₁ - (4 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ - (12 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ - (8 : K) * (v₂ : K) * c₁ * c₁ * c₁)) / ((81 : K)))]⟩,
       ⟨4, 1, [((((3 : K) * c₁)) / (c₂)), (((-(2 : K) * (v₁ : K) * c₁ * c₁ - (2 : K) * c₁ * c₁)) / (c₂)), ((((2 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ + (2 : K) * (v₁ : K) * c₁ * c₁ * c₁)) / ((3 : K) * c₂)), (((-(4 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ + (4 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁)) / ((27 : K) * c₂))]⟩,
       ⟨1, 1, [(3 : K)]⟩,
       ⟨1, 2, [((((9 : K) * c₁)) / ((2 : K) * c₂))]⟩,
       ⟨4, 1, [(((-(4 : K) * c₁ * c₁)) / ((3 : K) * c₂ * c₂)), (((-(8 : K) * (v₁ : K) * c₁ * c₁ * c₁)) / ((9 : K) * c₂ * c₂)), (((-(8 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ + (8 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁)) / ((27 : K) * c₂ * c₂)), (((-(16 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (48 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (32 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / ((243 : K) * c₂ * c₂))]⟩,
       ⟨4, 1, [(((-(4 : K) * c₁)) / ((3 : K) * c₂)), (((-(8 : K) * (v₂ : K) * c₁ * c₁)) / ((9 : K) * c₂)), (((-(8 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ + (8 : K) * (v₂ : K) * c₁ * c₁ * c₁)) / ((27 : K) * c₂)), (((-(16 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (48 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (32 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁)) / ((243 : K) * c₂))]⟩,
       ⟨4, 0, [(((c₁ * c₁)) / ((3 : K) * c₂ * c₂)), (((-(2 : K) * (v₁ : K) * c₁ * c₁ * c₁ - (2 : K) * (v₂ : K) * c₁ * c₁ * c₁ - (4 : K) * c₁ * c₁ * c₁)) / ((9 : K) * c₂ * c₂)), ((((2 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ + (4 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (6 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ + (2 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (6 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (4 : K) * c₁ * c₁ * c₁ * c₁)) / ((27 : K) * c₂ * c₂)), (((-(4 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (12 : K) * (v₁ : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (12 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (12 : K) * (v₁ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (24 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (8 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (4 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (12 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (8 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / ((243 : K) * c₂ * c₂))]⟩,
       ⟨4, 0, [(((-c₁ * c₁ * c₁)) / ((3 : K) * c₂ * c₂ * c₂)), ((((2 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (2 : K) * c₁ * c₁ * c₁ * c₁)) / ((9 : K) * c₂ * c₂ * c₂)), (((-(2 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (2 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / ((27 : K) * c₂ * c₂ * c₂)), ((((4 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (4 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / ((243 : K) * c₂ * c₂ * c₂))]⟩,
       ⟨4, 0, [(((-(2 : K) * c₁ * c₁)) / ((3 : K) * c₂ * c₂)), ((((2 : K) * (v₁ : K) * c₁ * c₁ * c₁ + (2 : K) * c₁ * c₁ * c₁)) / ((3 : K) * c₂ * c₂)), (((-(2 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ - (2 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁)) / ((9 : K) * c₂ * c₂)), ((((4 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (4 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / ((81 : K) * c₂ * c₂))]⟩,
       ⟨4, 1, [((((4 : K) * c₁ * c₁ * c₁ * c₁)) / ((9 : K) * c₂ * c₂ * c₂ * c₂)), (((-(8 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (16 : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / ((27 : K) * c₂ * c₂ * c₂ * c₂)), (((-(8 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (40 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (16 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / ((81 : K) * c₂ * c₂ * c₂ * c₂)), (((-(16 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (48 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (256 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (96 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / ((729 : K) * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨4, 2, [((((2 : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / ((3 : K) * c₂ * c₂ * c₂ * c₂ * c₂)), (((-(4 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (8 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / ((9 : K) * c₂ * c₂ * c₂ * c₂ * c₂)), (((-(8 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (4 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (12 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (8 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / ((27 : K) * c₂ * c₂ * c₂ * c₂ * c₂)), ((((48 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (96 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (8 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (24 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (16 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / ((243 : K) * c₂ * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨4, 2, [(((-(4 : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / ((3 : K) * c₂ * c₂ * c₂ * c₂ * c₂)), ((((16 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (24 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / ((9 : K) * c₂ * c₂ * c₂ * c₂ * c₂)), (((-(16 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (16 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (16 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (32 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / ((27 : K) * c₂ * c₂ * c₂ * c₂ * c₂)), ((((32 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (192 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (96 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (416 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (192 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / ((243 : K) * c₂ * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨4, 2, [(((-(2 : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / ((3 : K) * c₂ * c₂ * c₂ * c₂ * c₂)), ((((4 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (8 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / ((9 : K) * c₂ * c₂ * c₂ * c₂ * c₂)), ((((4 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (20 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (8 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / ((27 : K) * c₂ * c₂ * c₂ * c₂ * c₂)), ((((8 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (24 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (128 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (48 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / ((243 : K) * c₂ * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨4, 2, [((((2 : K) * c₁ * c₁ * c₁ * c₁)) / ((3 : K) * c₂ * c₂ * c₂ * c₂)), (((-(4 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (8 : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / ((9 : K) * c₂ * c₂ * c₂ * c₂)), ((((4 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (12 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (8 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (8 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / ((27 : K) * c₂ * c₂ * c₂ * c₂)), (((-(8 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (24 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (48 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (16 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (96 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / ((243 : K) * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨4, 2, [((((2 : K) * c₁ * c₁ * c₁ * c₁)) / ((3 : K) * c₂ * c₂ * c₂ * c₂)), (((-(4 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (8 : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / ((9 : K) * c₂ * c₂ * c₂ * c₂)), ((((4 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (12 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (8 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (8 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / ((27 : K) * c₂ * c₂ * c₂ * c₂)), (((-(8 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (24 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (48 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (16 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (96 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / ((243 : K) * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨4, 0, [(2 : K), (((-(8 : K) * (v₁ : K) * c₁ + (4 : K) * (v₂ : K) * c₁ - (4 : K) * c₁)) / ((3 : K))), ((((8 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ - (16 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ - (16 : K) * (v₁ : K) * c₁ * c₁ + (4 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ + (4 : K) * (v₂ : K) * c₁ * c₁ - (8 : K) * c₁ * c₁)) / ((9 : K))), (((-(16 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ + (48 : K) * (v₁ : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ + (96 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ - (48 : K) * (v₁ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ - (192 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ - (32 : K) * (v₁ : K) * c₁ * c₁ * c₁ + (8 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ + (48 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ - (56 : K) * (v₂ : K) * c₁ * c₁ * c₁ - (48 : K) * c₁ * c₁ * c₁)) / ((81 : K)))]⟩,
       ⟨4, 0, [(1 : K), (((-(2 : K) * (v₁ : K) * c₁ + (2 : K) * (v₂ : K) * c₁)) / ((3 : K))), (((-(2 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ - (4 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ - (14 : K) * (v₁ : K) * c₁ * c₁ + (2 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ + (6 : K) * (v₂ : K) * c₁ * c₁ - (4 : K) * c₁ * c₁)) / ((9 : K))), (((-(4 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ - (12 : K) * (v₁ : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ - (36 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ - (12 : K) * (v₁ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ - (96 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ - (128 : K) * (v₁ : K) * c₁ * c₁ * c₁ + (4 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ + (36 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ + (8 : K) * (v₂ : K) * c₁ * c₁ * c₁ - (48 : K) * c₁ * c₁ * c₁)) / ((81 : K)))]⟩,
       ⟨4, 0, [(((-c₂)) / (c₁)), ((((2 : K) * (v₁ : K) * c₂ - (2 : K) * (v₂ : K) * c₂)) / ((3 : K))), (((-(2 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₂ + (4 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₂ - (2 : K) * (v₁ : K) * c₁ * c₂ - (2 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₂ + (2 : K) * (v₂ : K) * c₁ * c₂)) / ((9 : K))), ((((4 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₂ - (12 : K) * (v₁ : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₂ + (12 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₂ + (12 : K) * (v₁ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₂ - (24 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₂ + (8 : K) * (v₁ : K) * c₁ * c₁ * c₂ - (4 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₂ + (12 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₂ - (8 : K) * (v₂ : K) * c₁ * c₁ * c₂)) / ((81 : K)))]⟩,
       ⟨2, 0, [(((1 : K)) / ((2 : K))), ((((2 : K) * (v₁ : K) * c₁ - (v₂ : K) * c₁ + c₁)) / ((3 : K)))]⟩,
       ⟨2, 0, [(1 : K), ((((2 : K) * (v₁ : K) * c₁ - (2 : K) * (v₂ : K) * c₁)) / ((3 : K)))]⟩,
       ⟨4, 0, [(((-c₁)) / (c₂)), (((-(2 : K) * (v₁ : K) * c₁ * c₁ + (2 : K) * (v₂ : K) * c₁ * c₁)) / ((3 : K) * c₂)), (((-(2 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ + (4 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ + (2 : K) * (v₁ : K) * c₁ * c₁ * c₁ - (2 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ - (2 : K) * (v₂ : K) * c₁ * c₁ * c₁)) / ((9 : K) * c₂)), (((-(4 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ + (12 : K) * (v₁ : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (12 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ - (12 : K) * (v₁ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (24 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (8 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ + (4 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (12 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (8 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁)) / ((81 : K) * c₂))]⟩,
       ⟨⟨2, 2, [(3 : K), ((4 : K) * (v₁ : K) * c₁ - (2 : K) * (v₂ : K) * c₁ + (2 : K) * c₁)]⟩, ⟨2, 2, [(-(3 : K) * c₁), (-(2 : K) * (v₁ : K) * c₁ * c₁ + (2 : K) * (v₂ : K) * c₁ * c₁)]⟩, ⟨2, 1, [(((3 : K)) / ((2 : K) * c₂)), ((((2 : K) * (v₁ : K) * c₁ - (v₂ : K) * c₁)) / (c₂))]⟩, ⟨2, 1, [(((-(3 : K) * c₁)) / ((2 : K) * c₂)), (((-(v₁ : K) * c₁ * c₁ + (v₂ : K) * c₁ * c₁)) / (c₂))]⟩⟩,
       ⟨⟨4, 0, [(2 : K), (((-(8 : K) * (v₁ : K) * c₁ + (4 : K) * (v₂ : K) * c₁ - (4 : K) * c₁)) / ((3 : K))), ((((8 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ - (16 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ - (16 : K) * (v₁ : K) * c₁ * c₁ + (4 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ + (4 : K) * (v₂ : K) * c₁ * c₁ - (8 : K) * c₁ * c₁)) / ((9 : K))), (((-(16 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ + (48 : K) * (v₁ : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ + (96 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ - (48 : K) * (v₁ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ - (192 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ - (32 : K) * (v₁ : K) * c₁ * c₁ * c₁ + (8 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ + (48 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ - (56 : K) * (v₂ : K) * c₁ * c₁ * c₁ - (48 : K) * c₁ * c₁ * c₁)) / ((81 : K)))]⟩, ⟨4, -1, [((((3 : K) * c₂)) / ((2 : K))), (-(v₁ : K) * c₁ * c₂), (((-(v₁ : K) * (v₁ : K) * c₁ * c₁ * c₂ - (9 : K) * (v₁ : K) * c₁ * c₁ * c₂ + (4 : K) * (v₂ : K) * c₁ * c₁ * c₂ - (4 : K) * c₁ * c₁ * c₂)) / ((3 : K))), (((-(2 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₂ - (6 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₂ - (12 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂ - (52 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₂ + (12 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂ - (24 : K) * c₁ * c₁ * c₁ * c₂)) / ((27 : K)))]⟩, ⟨4, 1, [(((-(4 : K) * c₁)) / ((3 : K) * c₂ * c₂))]⟩, ⟨4, 0, [(((-c₁)) / (c₂)), (((-(2 : K) * (v₁ : K) * c₁ * c₁ + (2 : K) * (v₂ : K) * c₁ * c₁)) / ((3 : K) * c₂)), (((-(2 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ + (4 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ + (2 : K) * (v₁ : K) * c₁ * c₁ * c₁ - (2 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ - (2 : K) * (v₂ : K) * c₁ * c₁ * c₁)) / ((9 : K) * c₂)), (((-(4 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ + (12 : K) * (v₁ : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (12 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ - (12 : K) * (v₁ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (24 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (8 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ + (4 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (12 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (8 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁)) / ((81 : K) * c₂))]⟩⟩,
       ⟨⟨4, 0, [(1 : K), (((-(2 : K) * (v₁ : K) * c₁ + (2 : K) * (v₂ : K) * c₁)) / ((3 : K))), (((-(2 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ - (4 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ - (14 : K) * (v₁ : K) * c₁ * c₁ + (2 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ + (6 : K) * (v₂ : K) * c₁ * c₁ - (4 : K) * c₁ * c₁)) / ((9 : K))), (((-(4 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ - (12 : K) * (v₁ : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ - (36 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ - (12 : K) * (v₁ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ - (96 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ - (128 : K) * (v₁ : K) * c₁ * c₁ * c₁ + (4 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ + (36 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ + (8 : K) * (v₂ : K) * c₁ * c₁ * c₁ - (48 : K) * c₁ * c₁ * c₁)) / ((81 : K)))]⟩, ⟨4, 0, [(((-c₁)) / ((3 : K))), ((((2 : K) * (v₁ : K) * c₁ * c₁ - (2 : K) * (v₂ : K) * c₁ * c₁)) / ((9 : K))), ((((2 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ + (4 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ + (14 : K) * (v₁ : K) * c₁ * c₁ * c₁ - (2 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ - (6 : K) * (v₂ : K) * c₁ * c₁ * c₁ + (4 : K) * c₁ * c₁ * c₁)) / ((27 : K))), ((((4 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ + (12 : K) * (v₁ : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (36 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ + (12 : K) * (v₁ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (96 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (128 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ - (4 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (36 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (8 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (48 : K) * c₁ * c₁ * c₁ * c₁)) / ((243 : K)))]⟩, ⟨4, 0, [(((1 : K)) / (c₂)), (((-(2 : K) * (v₁ : K) * c₁ + (2 : K) * (v₂ : K) * c₁ - (2 : K) * c₁)) / ((3 : K) * c₂)), ((((2 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ - (4 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ + (6 : K) * (v₁ : K) * c₁ * c₁ + (2 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ - (6 : K) * (v₂ : K) * c₁ * c₁)) / ((9 : K) * c₂)), (((-(4 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ + (12 : K) * (v₁ : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ - (24 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ - (12 : K) * (v₁ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ + (48 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ - (20 : K) * (v₁ : K) * c₁ * c₁ * c₁ + (4 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ - (24 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ + (20 : K) * (v₂ : K) * c₁ * c₁ * c₁)) / ((81 : K) * c₂))]⟩, ⟨4, 0, [(((-c₁)) / ((3 : K) * c₂)), ((((2 : K) * (v₁ : K) * c₁ * c₁ - (2 : K) * (v₂ : K) * c₁ * c₁)) / ((9 : K) * c₂)), (((-(2 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ + (4 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ - (2 : K) * (v₁ : K) * c₁ * c₁ * c₁ - (2 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ + (2 : K) * (v₂ : K) * c₁ * c₁ * c₁)) / ((27 : K) * c₂)), ((((4 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ - (12 : K) * (v₁ : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (12 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ + (12 : K) * (v₁ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (24 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (8 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ - (4 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (12 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (8 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁)) / ((243 : K) * c₂))]⟩⟩⟩ := by
  dsimp (config := { zeta := true, beta := true, iota := true, proj := true }) only [B1StepStgCond]
  try generalize h__d5 : (((3 : K) * c₁ * c₂ * s * ((v₁ : K) * (v₁ : K))) + ((6 : K) * c₁ * c₂ * s * (v₁ : K) * (v₂ : K)) + ((12 : K) * c₁ * c₂ * s * (v₁ : K)) + ((6 : K) * c₁ * c₂ * s * (v₂ : K)) + ((9 : K) * c₁ * c₂ * s) - (2 : K)) = d__5 at *
  try generalize h__d8 : ((c₁ * c₂ * s * ((v₁ : K) * (v₁ : K))) + ((2 : K) * c₁ * c₂ * s * (v₁ : K) * (v₂ : K)) + ((4 : K) * c₁ * c₂ * s * (v₁ : K)) + ((2 : K) * c₁ * c₂ * s * (v₂ : K)) + ((3 : K) * c₁ * c₂ * s) + (1 : K)) = d__8 at *
  try generalize h__d9 : ((c₁ * c₂ * s * ((v₁ : K) * (v₁ : K))) + ((2 : K) * c₁ * c₂ * s * (v₁ : K) * (v₂ : K)) + ((4 : K) * c₁ * c₂ * s * (v₁ : K)) + ((2 : K) * c₁ * c₂ * s * (v₂ : K)) + ((3 : K) * c₁ * c₂ * s) - (1 : K)) = d__9 at *
  try generalize h__d6 : (((6 : K) * s * (v₁ : K)) + ((12 : K) * s * (v₂ : K)) + ((18 : K) * s) + (v₁ : K) + (v₂ : K) + (2 : K)) = d__6 at *
  try generalize h__d2 : ((v₁ : K) + ((2 : K) * (v₂ : K)) + (3 : K)) = d__2 at *
  try generalize h__d4 : ((v₁ : K) + (v₂ : K) + (2 : K)) = d__4 at *
  try generalize h__d7 : (((9 : K) * s) - (2 : K)) = d__7 at *
  try generalize h__d3 : ((v₁ : K) - (v₂ : K)) = d__3 at *
  try generalize h__d1 : ((v₁ : K) + (1 : K)) = d__1 at *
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
     ⟨⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-3 : K) ≠ 0)) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-3 : K) ≠ 0)) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-3 : K) ≠ 0)) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero ((by norm_num : (-9 : K) ≠ 0)) hc1) (hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero ((by norm_num : (-9 : K) ≠ 0)) hc1) (hc2)), by b1_om, by b1_om, by b1_eq⟩,
      by b1_jp,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (hc1) hc1) (mul_ne_zero (mul_ne_zero ((by norm_num : (3 : K) ≠ 0)) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩⟩,
     ⟨by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev⟩,
     ⟨by b1_jp, (by b1_om), by b1_jp, by b1_jp,
      by b1_jp, (by b1_om), by b1_jp,
      by b1_jp, by b1_jp, ⟨by b1_om, by b1_om, by b1_om, by b1_zto, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-2 : K) ≠ 0)) hc1) hc1) (mul_ne_zero (mul_ne_zero ((by norm_num : (3 : K) ≠ 0)) hc2) hc2))⟩, by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_zto, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (4 : K) ≠ 0)) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (9 : K) ≠ 0)) hc2) hc2) hc2) hc2))⟩, by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp⟩,
     ⟨⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-2 : K) ≠ 0)) hc1) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (3 : K) ≠ 0)) hc2) hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-2 : K) ≠ 0)) hc1) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (3 : K) ≠ 0)) hc2) hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-2 : K) ≠ 0)) hc1) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (3 : K) ≠ 0)) hc2) hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (by norm_num : (2 : K) ≠ 0), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (by norm_num : (1 : K) ≠ 0), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero ((by norm_num : (-1 : K) ≠ 0)) hc2) (hc1)), by b1_om, by b1_om, by b1_eq⟩,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp⟩⟩

set_option linter.unusedVariables false in
set_option maxHeartbeats 2400000 in
private theorem c1b_Bp_eq1_R1_cond {K : Type u} [Field K] [CharZero K]
    (v₁ v₂ v₃ : ℤ) {c₁ c₂ s : K}
    (hc1 : c₁ ≠ 0) (hc2 : c₂ ≠ 0) (hs : s ≠ 0)
    (hv2 : 0 ≤ v₂)
    (hv3 : v₃ = v₁ + v₂ + 2)
    (hneq : v₁ ≠ v₂)
    (hd1 : v₁ ≠ -1)
    (hd2 : v₁ + v₂ + 2 ≠ 0)
    (hd3 : v₁ + 2 * v₂ + 3 ≠ 0)
    (hv_nz1 : ((v₁ : K) + (1 : K)) ≠ 0)
    (hv_nz2 : ((v₁ : K) + ((2 : K) * (v₂ : K)) + (3 : K)) ≠ 0)
    (hv_nz3 : ((v₁ : K) - (v₂ : K)) ≠ 0)
    (hv_nz4 : ((v₁ : K) + (v₂ : K) + (2 : K)) ≠ 0)
    (hs_nz1 : (((3 : K) * c₁ * c₂ * s * ((v₁ : K) * (v₁ : K))) + ((6 : K) * c₁ * c₂ * s * (v₁ : K) * (v₂ : K)) + ((12 : K) * c₁ * c₂ * s * (v₁ : K)) + ((6 : K) * c₁ * c₂ * s * (v₂ : K)) + ((9 : K) * c₁ * c₂ * s) - (2 : K)) ≠ 0)
    (hs_nz2 : (((6 : K) * s * (v₁ : K)) + ((12 : K) * s * (v₂ : K)) + ((18 : K) * s) + (v₁ : K) + (v₂ : K) + (2 : K)) ≠ 0)
    (hs_nz3 : (((9 : K) * s) - (2 : K)) ≠ 0)
    (hs_nz4 : ((c₁ * c₂ * s * ((v₁ : K) * (v₁ : K))) + ((2 : K) * c₁ * c₂ * s * (v₁ : K) * (v₂ : K)) + ((4 : K) * c₁ * c₂ * s * (v₁ : K)) + ((2 : K) * c₁ * c₂ * s * (v₂ : K)) + ((3 : K) * c₁ * c₂ * s) + (1 : K)) ≠ 0)
    (hs_nz5 : ((c₁ * c₂ * s * ((v₁ : K) * (v₁ : K))) + ((2 : K) * c₁ * c₂ * s * (v₁ : K) * (v₂ : K)) + ((4 : K) * c₁ * c₂ * s * (v₁ : K)) + ((2 : K) * c₁ * c₂ * s * (v₂ : K)) + ((3 : K) * c₁ * c₂ * s) - (1 : K)) ≠ 0) :
    B1StepStgCond ⟨.XE (.TL), .XR, .XE (.TL), .XL, .XL, .XE (.TR), .XL, .XL, .XR, .XE (.TE 0), .XE (.TE 0), .XL, .XE (.TE 0), .XL, .XL, .XL⟩ (v₁) (v₂) (v₁ + v₂ + 2) (c₁) c₂
      ⟨(-v₁ - 1), 0, (-v₂), (v₁ - v₂)⟩ ⟨(-v₁ - 1), 0, (-v₂), (v₁ - v₂)⟩ ⟨(-v₃), (v₁ - v₃ + 1), (-v₂), (v₁ - v₂)⟩
      ⟨⟨4, 1, [(1 : K)]⟩, ⟨4, 1, [(((-c₁)) / ((3 : K)))]⟩, ⟨4, 0, [(((2 : K)) / (c₂))]⟩, ⟨4, 0, [(((-(2 : K) * c₁)) / ((3 : K) * c₂))]⟩⟩
      ⟨⟨4, 1, [(1 : K)]⟩, ⟨4, 1, [(((-c₁)) / ((4 : K)))]⟩, ⟨4, 0, [(((3 : K)) / (c₂))]⟩, ⟨4, 0, [(((-(3 : K) * c₁)) / ((4 : K) * c₂))]⟩⟩
      ⟨⟨4, 0, [(1 : K), (((-(2 : K) * (v₁ : K) * c₁ + (2 : K) * (v₂ : K) * c₁)) / ((3 : K))), (((-(2 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ - (4 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ - (14 : K) * (v₁ : K) * c₁ * c₁ + (2 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ + (6 : K) * (v₂ : K) * c₁ * c₁ - (4 : K) * c₁ * c₁)) / ((9 : K))), (((-(4 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ - (12 : K) * (v₁ : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ - (36 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ - (12 : K) * (v₁ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ - (96 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ - (128 : K) * (v₁ : K) * c₁ * c₁ * c₁ + (4 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ + (36 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ + (8 : K) * (v₂ : K) * c₁ * c₁ * c₁ - (48 : K) * c₁ * c₁ * c₁)) / ((81 : K)))]⟩, ⟨4, 0, [(((-c₁)) / ((3 : K))), ((((2 : K) * (v₁ : K) * c₁ * c₁ - (2 : K) * (v₂ : K) * c₁ * c₁)) / ((9 : K))), ((((2 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ + (4 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ + (14 : K) * (v₁ : K) * c₁ * c₁ * c₁ - (2 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ - (6 : K) * (v₂ : K) * c₁ * c₁ * c₁ + (4 : K) * c₁ * c₁ * c₁)) / ((27 : K))), ((((4 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ + (12 : K) * (v₁ : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (36 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ + (12 : K) * (v₁ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (96 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (128 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ - (4 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (36 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (8 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (48 : K) * c₁ * c₁ * c₁ * c₁)) / ((243 : K)))]⟩, ⟨4, 0, [(((1 : K)) / (c₂)), (((-(2 : K) * (v₁ : K) * c₁ + (2 : K) * (v₂ : K) * c₁ - (2 : K) * c₁)) / ((3 : K) * c₂)), ((((2 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ - (4 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ + (6 : K) * (v₁ : K) * c₁ * c₁ + (2 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ - (6 : K) * (v₂ : K) * c₁ * c₁)) / ((9 : K) * c₂)), (((-(4 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ + (12 : K) * (v₁ : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ - (24 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ - (12 : K) * (v₁ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ + (48 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ - (20 : K) * (v₁ : K) * c₁ * c₁ * c₁ + (4 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ - (24 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ + (20 : K) * (v₂ : K) * c₁ * c₁ * c₁)) / ((81 : K) * c₂))]⟩, ⟨4, 0, [(((-c₁)) / ((3 : K) * c₂)), ((((2 : K) * (v₁ : K) * c₁ * c₁ - (2 : K) * (v₂ : K) * c₁ * c₁)) / ((9 : K) * c₂)), (((-(2 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ + (4 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ - (2 : K) * (v₁ : K) * c₁ * c₁ * c₁ - (2 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ + (2 : K) * (v₂ : K) * c₁ * c₁ * c₁)) / ((27 : K) * c₂)), ((((4 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ - (12 : K) * (v₁ : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (12 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ + (12 : K) * (v₁ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (24 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (8 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ - (4 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (12 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (8 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁)) / ((243 : K) * c₂))]⟩⟩
      ⟨(-2 * v₁ + v₃ - 2), (-v₁ + v₃ - 1), (-v₂), (v₁ - v₂)⟩ ⟨(-v₃), (v₁ + v₂ - v₃ + 2), (-2 * v₂ - 1), (v₁ - v₂)⟩ ⟨(-v₃), (v₁ - v₃ + 1), (-v₂), (v₁ - v₂)⟩
      ⟨⟨4, 1, [(((-(2 : K) * c₁)) / ((3 : K) * c₂))]⟩,
       ⟨4, 1, [(((-(3 : K) * c₁)) / ((4 : K) * c₂))]⟩,
       ⟨4, 0, [(((-c₁)) / ((3 : K) * c₂)), ((((4 : K) * (v₁ : K) * c₁ * c₁ - (4 : K) * (v₂ : K) * c₁ * c₁)) / ((9 : K) * c₂)), (((-(4 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ + (16 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ + (12 : K) * (v₁ : K) * c₁ * c₁ * c₁ - (8 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ - (4 : K) * (v₂ : K) * c₁ * c₁ * c₁ + (4 : K) * c₁ * c₁ * c₁)) / ((27 : K) * c₂)), ((((8 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ - (48 : K) * (v₁ : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (24 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ + (96 : K) * (v₁ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (168 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (112 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ - (32 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (48 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (8 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (48 : K) * c₁ * c₁ * c₁ * c₁)) / ((243 : K) * c₂))]⟩,
       ⟨4, 2, [(1 : K)]⟩,
       ⟨4, 0, [(((2 : K)) / (c₂)), (((-(4 : K) * (v₁ : K) * c₁ + (4 : K) * (v₂ : K) * c₁ - (3 : K) * c₁)) / ((3 : K) * c₂)), (((-(4 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ - (8 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ - (22 : K) * (v₁ : K) * c₁ * c₁ + (4 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ + (6 : K) * (v₂ : K) * c₁ * c₁ - (8 : K) * c₁ * c₁)) / ((9 : K) * c₂)), (((-(8 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ - (24 : K) * (v₁ : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ - (54 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ - (24 : K) * (v₁ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ - (156 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ - (130 : K) * (v₁ : K) * c₁ * c₁ * c₁ + (8 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ + (54 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ - (38 : K) * (v₂ : K) * c₁ * c₁ * c₁ - (60 : K) * c₁ * c₁ * c₁)) / ((81 : K) * c₂))]⟩,
       ⟨4, 1, [(((-c₁)) / (c₂ * c₂)), ((((2 : K) * (v₁ : K) * c₁ * c₁ - (2 : K) * (v₂ : K) * c₁ * c₁)) / ((3 : K) * c₂ * c₂)), (((-(2 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ + (4 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ - (2 : K) * (v₁ : K) * c₁ * c₁ * c₁ - (2 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ + (2 : K) * (v₂ : K) * c₁ * c₁ * c₁)) / ((9 : K) * c₂ * c₂)), ((((4 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ - (12 : K) * (v₁ : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (12 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ + (12 : K) * (v₁ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (24 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (8 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ - (4 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (12 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (8 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁)) / ((81 : K) * c₂ * c₂))]⟩,
       ⟨4, 0, [(((-(2 : K) * c₁)) / ((3 : K) * c₂ * c₂)), ((((4 : K) * (v₁ : K) * c₁ * c₁ - (4 : K) * (v₂ : K) * c₁ * c₁ + (7 : K) * c₁ * c₁)) / ((9 : K) * c₂ * c₂)), (((-(4 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ + (8 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ - (18 : K) * (v₁ : K) * c₁ * c₁ * c₁ - (4 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ + (18 : K) * (v₂ : K) * c₁ * c₁ * c₁)) / ((27 : K) * c₂ * c₂)), ((((8 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ - (24 : K) * (v₁ : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (66 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ + (24 : K) * (v₁ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (132 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (58 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ - (8 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (66 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (58 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁)) / ((243 : K) * c₂ * c₂))]⟩,
       ⟨4, 0, [(((c₁ * c₁)) / ((4 : K) * c₂ * c₂)), (((-(v₁ : K) * c₁ * c₁ * c₁ + (v₂ : K) * c₁ * c₁ * c₁)) / ((6 : K) * c₂ * c₂)), ((((v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ - (2 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (v₁ : K) * c₁ * c₁ * c₁ * c₁ + (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (v₂ : K) * c₁ * c₁ * c₁ * c₁)) / ((18 : K) * c₂ * c₂)), (((-(v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (3 : K) * (v₁ : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (3 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (3 : K) * (v₁ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (6 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (2 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (3 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (2 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / ((81 : K) * c₂ * c₂))]⟩,
       ⟨4, 2, [(((-(2 : K) * c₁)) / ((3 : K) * c₂)), ((((4 : K) * (v₁ : K) * c₁ * c₁ - (4 : K) * (v₂ : K) * c₁ * c₁)) / ((9 : K) * c₂)), ((((4 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ + (8 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ + (28 : K) * (v₁ : K) * c₁ * c₁ * c₁ - (4 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ - (12 : K) * (v₂ : K) * c₁ * c₁ * c₁ + (8 : K) * c₁ * c₁ * c₁)) / ((27 : K) * c₂)), ((((8 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ + (24 : K) * (v₁ : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (72 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ + (24 : K) * (v₁ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (192 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (256 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ - (8 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (72 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (16 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (96 : K) * c₁ * c₁ * c₁ * c₁)) / ((243 : K) * c₂))]⟩,
       ⟨4, 0, [(((-c₁ * c₁ * c₁)) / ((6 : K) * c₂ * c₂ * c₂)), ((((2 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ - (2 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁)) / ((9 : K) * c₂ * c₂ * c₂)), (((-(2 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (8 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (6 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (4 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (2 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (2 : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / ((27 : K) * c₂ * c₂ * c₂)), ((((4 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (24 : K) * (v₁ : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (12 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (48 : K) * (v₁ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (84 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (56 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (16 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (24 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (4 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (24 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / ((243 : K) * c₂ * c₂ * c₂))]⟩,
       ⟨4, 2, [(((-c₁ * c₁ * c₁)) / ((12 : K) * c₂ * c₂)), ((((v₁ : K) * c₁ * c₁ * c₁ * c₁ - (v₂ : K) * c₁ * c₁ * c₁ * c₁)) / ((18 : K) * c₂ * c₂)), (((-(v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (2 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / ((54 : K) * c₂ * c₂)), ((((v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (3 : K) * (v₁ : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (3 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (3 : K) * (v₁ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (6 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (2 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (3 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (2 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / ((243 : K) * c₂ * c₂))]⟩,
       ⟨4, 2, [(((c₁ * c₁)) / ((4 : K) * c₂)), (((-(v₁ : K) * c₁ * c₁ * c₁ + (v₂ : K) * c₁ * c₁ * c₁)) / ((6 : K) * c₂)), (((-(v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ - (2 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (7 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ + (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (3 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (2 : K) * c₁ * c₁ * c₁ * c₁)) / ((18 : K) * c₂)), (((-(v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (3 : K) * (v₁ : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (9 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (3 : K) * (v₁ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (24 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (32 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (9 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (2 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (12 : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / ((81 : K) * c₂))]⟩,
       ⟨4, 1, [(((-c₁ * c₁)) / ((6 : K) * c₂)), ((((4 : K) * (v₁ : K) * c₁ * c₁ * c₁ - (4 : K) * (v₂ : K) * c₁ * c₁ * c₁ - (3 : K) * c₁ * c₁ * c₁)) / ((36 : K) * c₂)), ((((2 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ + (4 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (17 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ - (2 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (9 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (4 : K) * c₁ * c₁ * c₁ * c₁)) / ((54 : K) * c₂)), ((((4 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (12 : K) * (v₁ : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (45 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (12 : K) * (v₁ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (114 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (191 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (4 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (45 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (35 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (66 : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / ((486 : K) * c₂))]⟩,
       ⟨4, 2, [(((-c₁ * c₁ * c₁)) / ((6 : K) * c₂ * c₂ * c₂)), ((((2 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ - (2 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁)) / ((9 : K) * c₂ * c₂ * c₂)), (((-(2 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (8 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (6 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (4 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (2 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (2 : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / ((27 : K) * c₂ * c₂ * c₂)), ((((4 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (24 : K) * (v₁ : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (12 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (48 : K) * (v₁ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (84 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (56 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (16 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (24 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (4 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (24 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / ((243 : K) * c₂ * c₂ * c₂))]⟩,
       ⟨4, 2, [(((-c₁)) / ((3 : K)))]⟩,
       ⟨4, 0, [(((-(2 : K) * c₁)) / ((3 : K) * c₂)), ((((4 : K) * (v₁ : K) * c₁ * c₁ - (4 : K) * (v₂ : K) * c₁ * c₁)) / ((9 : K) * c₂)), ((((4 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ + (8 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ + (28 : K) * (v₁ : K) * c₁ * c₁ * c₁ - (4 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ - (12 : K) * (v₂ : K) * c₁ * c₁ * c₁ + (8 : K) * c₁ * c₁ * c₁)) / ((27 : K) * c₂)), ((((8 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ + (24 : K) * (v₁ : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (72 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ + (24 : K) * (v₁ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (192 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (256 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ - (8 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (72 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (16 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (96 : K) * c₁ * c₁ * c₁ * c₁)) / ((243 : K) * c₂))]⟩,
       ⟨4, -1, [(((-c₂ * c₂)) / (c₁)), (((-(4 : K) * (v₁ : K) * c₂ * c₂ + (4 : K) * (v₂ : K) * c₂ * c₂ - (3 : K) * c₂ * c₂)) / ((6 : K))), (((-(2 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₂ * c₂ + (4 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₂ * c₂ - (v₁ : K) * c₁ * c₂ * c₂ - (2 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₂ * c₂ + (v₂ : K) * c₁ * c₂ * c₂)) / ((9 : K))), (((-(4 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₂ * c₂ + (12 : K) * (v₁ : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₂ * c₂ + (3 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₂ * c₂ - (12 : K) * (v₁ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₂ * c₂ - (6 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₂ * c₂ + (v₁ : K) * c₁ * c₁ * c₂ * c₂ + (4 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₂ * c₂ + (3 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₂ * c₂ - (v₂ : K) * c₁ * c₁ * c₂ * c₂)) / ((81 : K)))]⟩,
       ⟨4, 0, [(((-(3 : K) * c₁)) / ((8 : K)))]⟩,
       ⟨4, 0, [(1 : K), (((-c₁)) / ((2 : K)))]⟩,
       ⟨4, 0, [(1 : K), ((c₁) / ((2 : K)))]⟩,
       ⟨4, 0, [(1 : K), (((-(7 : K) * c₁)) / ((6 : K)))]⟩,
       ⟨4, 0, [c₁, (((-(v₁ : K) * c₁ * c₁)) / ((2 : K))), ((((v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ - (v₁ : K) * c₁ * c₁ * c₁)) / ((8 : K))), (((-(v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ + (3 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ - (2 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁)) / ((48 : K)))]⟩,
       ⟨4, 0, [c₂, (((-(v₂ : K) * c₁ * c₂)) / ((2 : K))), ((((v₂ : K) * (v₂ : K) * c₁ * c₁ * c₂ - (v₂ : K) * c₁ * c₁ * c₂)) / ((8 : K))), (((-(v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂ + (3 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂ - (2 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂)) / ((48 : K)))]⟩,
       ⟨1, 0, [(1 : K)]⟩,
       ⟨4, 0, [c₁, ((((v₁ : K) * c₁ * c₁)) / ((2 : K))), ((((v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ - (v₁ : K) * c₁ * c₁ * c₁)) / ((8 : K))), ((((v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ - (3 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ + (2 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁)) / ((48 : K)))]⟩,
       ⟨4, 0, [c₂, ((((v₂ : K) * c₁ * c₂)) / ((2 : K))), ((((v₂ : K) * (v₂ : K) * c₁ * c₁ * c₂ - (v₂ : K) * c₁ * c₁ * c₂)) / ((8 : K))), ((((v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂ - (3 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂ + (2 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂)) / ((48 : K)))]⟩,
       ⟨1, 0, [(1 : K)]⟩,
       ⟨4, 0, [c₁, (((-(7 : K) * (v₁ : K) * c₁ * c₁)) / ((6 : K))), ((((49 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ - (49 : K) * (v₁ : K) * c₁ * c₁ * c₁)) / ((72 : K))), (((-(343 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ + (1029 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ - (686 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁)) / ((1296 : K)))]⟩,
       ⟨4, 0, [c₂, (((-(7 : K) * (v₂ : K) * c₁ * c₂)) / ((6 : K))), ((((49 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₂ - (49 : K) * (v₂ : K) * c₁ * c₁ * c₂)) / ((72 : K))), (((-(343 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂ + (1029 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂ - (686 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂)) / ((1296 : K)))]⟩,
       ⟨4, 0, [(1 : K), (((-(7 : K) * (v₁ : K) * c₁ - (7 : K) * (v₂ : K) * c₁ - (14 : K) * c₁)) / ((6 : K))), ((((49 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ + (98 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ + (147 : K) * (v₁ : K) * c₁ * c₁ + (49 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ + (147 : K) * (v₂ : K) * c₁ * c₁ + (98 : K) * c₁ * c₁)) / ((72 : K))), (((-(343 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ - (1029 : K) * (v₁ : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ - (1029 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ - (1029 : K) * (v₁ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ - (2058 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ - (686 : K) * (v₁ : K) * c₁ * c₁ * c₁ - (343 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ - (1029 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ - (686 : K) * (v₂ : K) * c₁ * c₁ * c₁)) / ((1296 : K)))]⟩,
       ⟨4, 0, [((((2 : K) * c₁)) / (c₂)), (((-(7 : K) * (v₁ : K) * c₁ * c₁ + (4 : K) * (v₂ : K) * c₁ * c₁ - (3 : K) * c₁ * c₁)) / ((3 : K) * c₂)), ((((17 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ - (56 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ - (79 : K) * (v₁ : K) * c₁ * c₁ * c₁ + (16 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ + (24 : K) * (v₂ : K) * c₁ * c₁ * c₁ - (32 : K) * c₁ * c₁ * c₁)) / ((36 : K) * c₂)), (((-(55 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ + (204 : K) * (v₁ : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (468 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ - (336 : K) * (v₁ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (1572 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (725 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ + (64 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (432 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (304 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (480 : K) * c₁ * c₁ * c₁ * c₁)) / ((648 : K) * c₂))]⟩,
       ⟨4, 0, [(2 : K), (((-(4 : K) * (v₁ : K) * c₁ + (v₂ : K) * c₁ - (3 : K) * c₁)) / ((3 : K))), (((-(16 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ - (8 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ - (88 : K) * (v₁ : K) * c₁ * c₁ + (v₂ : K) * (v₂ : K) * c₁ * c₁ + (33 : K) * (v₂ : K) * c₁ * c₁ - (32 : K) * c₁ * c₁)) / ((36 : K))), (((-(64 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ - (48 : K) * (v₁ : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ - (432 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ - (12 : K) * (v₁ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ - (348 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ - (1040 : K) * (v₁ : K) * c₁ * c₁ * c₁ + (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ + (108 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ + (11 : K) * (v₂ : K) * c₁ * c₁ * c₁ - (480 : K) * c₁ * c₁ * c₁)) / ((648 : K)))]⟩,
       ⟨4, 0, [((((4 : K) * c₁)) / ((3 : K) * c₂)), (((-(16 : K) * (v₁ : K) * c₁ * c₁ + (10 : K) * (v₂ : K) * c₁ * c₁ - (6 : K) * c₁ * c₁)) / ((9 : K) * c₂)), (((-(80 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ - (176 : K) * (v₁ : K) * c₁ * c₁ * c₁ + (25 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ + (57 : K) * (v₂ : K) * c₁ * c₁ * c₁ - (64 : K) * c₁ * c₁ * c₁)) / ((54 : K) * c₂)), ((((256 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ + (1536 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ - (600 : K) * (v₁ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (3960 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (1312 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ + (125 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (1080 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (773 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (960 : K) * c₁ * c₁ * c₁ * c₁)) / ((972 : K) * c₂))]⟩,
       ⟨4, 1, [(((-c₁ * c₁)) / (c₂ * c₂)), ((((v₁ : K) * c₁ * c₁ * c₁ - (4 : K) * (v₂ : K) * c₁ * c₁ * c₁)) / ((6 : K) * c₂ * c₂)), (((-(v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ + (8 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (7 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ - (16 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (16 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁)) / ((72 : K) * c₂ * c₂)), ((((v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (12 : K) * (v₁ : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (21 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (48 : K) * (v₁ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (132 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (74 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (64 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (192 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (128 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / ((1296 : K) * c₂ * c₂))]⟩,
       ⟨4, 1, [(((-c₁)) / (c₂)), ((((4 : K) * (v₁ : K) * c₁ * c₁ - (7 : K) * (v₂ : K) * c₁ * c₁)) / ((6 : K) * c₂)), (((-(16 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ + (56 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ - (16 : K) * (v₁ : K) * c₁ * c₁ * c₁ - (49 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ + (25 : K) * (v₂ : K) * c₁ * c₁ * c₁)) / ((72 : K) * c₂)), ((((64 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ - (336 : K) * (v₁ : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (192 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ + (588 : K) * (v₁ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (636 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (128 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ - (343 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (525 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (182 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁)) / ((1296 : K) * c₂))]⟩,
       ⟨4, 0, [(((c₁ * c₁)) / ((4 : K) * c₂ * c₂)), (((-(11 : K) * (v₁ : K) * c₁ * c₁ * c₁ - (3 : K) * (v₂ : K) * c₁ * c₁ * c₁ - (14 : K) * c₁ * c₁ * c₁)) / ((24 : K) * c₂ * c₂)), ((((121 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ + (66 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (275 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ + (9 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (19 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (98 : K) * c₁ * c₁ * c₁ * c₁)) / ((288 : K) * c₂ * c₂)), (((-(1331 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (1089 : K) * (v₁ : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (3993 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (297 : K) * (v₁ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (330 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (2662 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (27 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (207 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (1290 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / ((5184 : K) * c₂ * c₂))]⟩,
       ⟨4, 0, [(((-c₁ * c₁ * c₁)) / ((6 : K) * c₂ * c₂ * c₂)), ((((8 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ - (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (7 : K) * c₁ * c₁ * c₁ * c₁)) / ((36 : K) * c₂ * c₂ * c₂)), (((-(64 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (16 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (144 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (95 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / ((432 : K) * c₂ * c₂ * c₂)), ((((512 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (192 : K) * (v₁ : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (2112 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (24 : K) * (v₁ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (2376 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (928 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (264 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (1271 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / ((7776 : K) * c₂ * c₂ * c₂))]⟩,
       ⟨4, 0, [(((-(5 : K) * c₁ * c₁)) / ((12 : K) * c₂ * c₂)), ((((19 : K) * (v₁ : K) * c₁ * c₁ * c₁ - (5 : K) * (v₂ : K) * c₁ * c₁ * c₁ + (14 : K) * c₁ * c₁ * c₁)) / ((18 : K) * c₂ * c₂)), (((-(115 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ + (76 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (115 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ - (10 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (66 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁)) / ((108 : K) * c₂ * c₂)), ((((1307 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (1380 : K) * (v₁ : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (1380 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (456 : K) * (v₁ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (1836 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (73 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (40 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (456 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (416 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / ((1944 : K) * c₂ * c₂))]⟩,
       ⟨4, 1, [(((c₁ * c₁ * c₁ * c₁)) / ((4 : K) * c₂ * c₂ * c₂ * c₂)), (((-(19 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (8 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (14 : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / ((24 : K) * c₂ * c₂ * c₂ * c₂)), ((((789 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (912 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (635 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (192 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (620 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / ((864 : K) * c₂ * c₂ * c₂ * c₂)), (((-(3331 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (6312 : K) * (v₁ : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (2055 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (3648 : K) * (v₁ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (5128 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (218 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (512 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (2272 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (900 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / ((5184 : K) * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨4, 1, [(((c₁ * c₁ * c₁ * c₁ * c₁)) / ((6 : K) * c₂ * c₂ * c₂ * c₂ * c₂)), (((-(16 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (5 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (14 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / ((36 : K) * c₂ * c₂ * c₂ * c₂ * c₂)), ((((224 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (160 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (310 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (25 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (173 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (66 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / ((432 : K) * c₂ * c₂ * c₂ * c₂ * c₂)), (((-(2944 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (3360 : K) * (v₁ : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (4704 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (1200 : K) * (v₁ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (6618 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (692 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (125 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (1545 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (2458 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (576 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / ((7776 : K) * c₂ * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨4, 1, [(((-c₁ * c₁ * c₁ * c₁ * c₁)) / ((6 : K) * c₂ * c₂ * c₂ * c₂ * c₂)), ((((38 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (24 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (17 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / ((36 : K) * c₂ * c₂ * c₂ * c₂ * c₂)), (((-(483 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (696 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (234 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (180 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (316 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (40 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / ((216 : K) * c₂ * c₂ * c₂ * c₂ * c₂)), ((((9889 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (23436 : K) * (v₁ : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (939 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (14688 : K) * (v₁ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (10242 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (4177 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (2376 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (5760 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (1338 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (450 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / ((3888 : K) * c₂ * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨2, 1, [(((-c₁ * c₁ * c₁ * c₁ * c₁)) / ((6 : K) * c₂ * c₂ * c₂ * c₂ * c₂)), ((((23 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (12 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (14 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / ((36 : K) * c₂ * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨4, 1, [(((c₁ * c₁ * c₁ * c₁)) / ((6 : K) * c₂ * c₂ * c₂ * c₂)), (((-(19 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (8 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (14 : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / ((36 : K) * c₂ * c₂ * c₂ * c₂)), ((((329 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (304 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (403 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (64 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (266 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (66 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / ((432 : K) * c₂ * c₂ * c₂ * c₂)), (((-(5419 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (7896 : K) * (v₁ : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (8385 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (3648 : K) * (v₁ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (12450 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (1718 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (512 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (3696 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (3484 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (576 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / ((7776 : K) * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨4, 1, [(((c₁ * c₁ * c₁ * c₁)) / ((6 : K) * c₂ * c₂ * c₂ * c₂)), (((-(19 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (8 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (14 : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / ((36 : K) * c₂ * c₂ * c₂ * c₂)), ((((329 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (304 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (403 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (64 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (266 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (66 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / ((432 : K) * c₂ * c₂ * c₂ * c₂)), (((-(5419 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (7896 : K) * (v₁ : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (8385 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (3648 : K) * (v₁ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (12450 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (1718 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (512 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (3696 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (3484 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (576 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / ((7776 : K) * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨4, 0, [(1 : K), (((-(22 : K) * (v₁ : K) * c₁ + (19 : K) * (v₂ : K) * c₁ - (3 : K) * c₁)) / ((6 : K))), ((((38 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ - (404 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ - (554 : K) * (v₁ : K) * c₁ * c₁ + (145 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ + (103 : K) * (v₂ : K) * c₁ * c₁ - (230 : K) * c₁ * c₁)) / ((72 : K))), (((-(226 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ + (222 : K) * (v₁ : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ + (306 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ - (4386 : K) * (v₁ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ - (20376 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ - (18116 : K) * (v₁ : K) * c₁ * c₁ * c₁ + (1027 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ + (4656 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ - (2677 : K) * (v₂ : K) * c₁ * c₁ * c₁ - (8742 : K) * c₁ * c₁ * c₁)) / ((1296 : K)))]⟩,
       ⟨2, 0, [(1 : K), (((-(7 : K) * (v₁ : K) * c₁ + (7 : K) * (v₂ : K) * c₁)) / ((6 : K)))]⟩,
       ⟨4, 0, [(((-c₂)) / (c₁)), ((((v₁ : K) * c₂ - (v₂ : K) * c₂)) / ((2 : K))), (((-(v₁ : K) * (v₁ : K) * c₁ * c₂ + (2 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₂ - (v₁ : K) * c₁ * c₂ - (v₂ : K) * (v₂ : K) * c₁ * c₂ + (v₂ : K) * c₁ * c₂)) / ((8 : K))), ((((v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₂ - (3 : K) * (v₁ : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₂ + (3 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₂ + (3 : K) * (v₁ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₂ - (6 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₂ + (2 : K) * (v₁ : K) * c₁ * c₁ * c₂ - (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₂ + (3 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₂ - (2 : K) * (v₂ : K) * c₁ * c₁ * c₂)) / ((48 : K)))]⟩,
       ⟨2, 0, [(1 : K), ((((22 : K) * (v₁ : K) * c₁ - (19 : K) * (v₂ : K) * c₁ + (3 : K) * c₁)) / ((6 : K)))]⟩,
       ⟨2, 0, [(1 : K), ((((7 : K) * (v₁ : K) * c₁ - (7 : K) * (v₂ : K) * c₁)) / ((6 : K)))]⟩,
       ⟨4, 0, [(((-c₁)) / (c₂)), (((-(v₁ : K) * c₁ * c₁ + (v₂ : K) * c₁ * c₁)) / ((2 : K) * c₂)), (((-(v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ + (2 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ + (v₁ : K) * c₁ * c₁ * c₁ - (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ - (v₂ : K) * c₁ * c₁ * c₁)) / ((8 : K) * c₂)), (((-(v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ + (3 : K) * (v₁ : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (3 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ - (3 : K) * (v₁ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (6 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (2 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ + (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (3 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (2 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁)) / ((48 : K) * c₂))]⟩,
       ⟨⟨2, 2, [(1 : K), ((((22 : K) * (v₁ : K) * c₁ - (19 : K) * (v₂ : K) * c₁ + (3 : K) * c₁)) / ((6 : K)))]⟩, ⟨2, 2, [(((-c₁)) / ((3 : K))), (((-(7 : K) * (v₁ : K) * c₁ * c₁ + (7 : K) * (v₂ : K) * c₁ * c₁)) / ((18 : K)))]⟩, ⟨2, 0, [(((2 : K)) / (c₂)), ((((6 : K) * (v₁ : K) * c₁ - (5 : K) * (v₂ : K) * c₁)) / (c₂))]⟩, ⟨2, 0, [(((-(2 : K) * c₁)) / ((3 : K) * c₂)), (((-(v₁ : K) * c₁ * c₁ + (v₂ : K) * c₁ * c₁)) / ((3 : K) * c₂))]⟩⟩,
       ⟨⟨4, 0, [(1 : K), (((-(22 : K) * (v₁ : K) * c₁ + (19 : K) * (v₂ : K) * c₁ - (3 : K) * c₁)) / ((6 : K))), ((((38 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ - (404 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ - (554 : K) * (v₁ : K) * c₁ * c₁ + (145 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ + (103 : K) * (v₂ : K) * c₁ * c₁ - (230 : K) * c₁ * c₁)) / ((72 : K))), (((-(226 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ + (222 : K) * (v₁ : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ + (306 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ - (4386 : K) * (v₁ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ - (20376 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ - (18116 : K) * (v₁ : K) * c₁ * c₁ * c₁ + (1027 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ + (4656 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ - (2677 : K) * (v₂ : K) * c₁ * c₁ * c₁ - (8742 : K) * c₁ * c₁ * c₁)) / ((1296 : K)))]⟩, ⟨4, -1, [c₂, (((-(5 : K) * (v₁ : K) * c₁ * c₂ + (4 : K) * (v₂ : K) * c₁ * c₂)) / ((2 : K))), (((-(221 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₂ + (72 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₂ - (711 : K) * (v₁ : K) * c₁ * c₁ * c₂ - (72 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₂ + (242 : K) * (v₂ : K) * c₁ * c₁ * c₂ - (248 : K) * c₁ * c₁ * c₂)) / ((72 : K))), (((-(773 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₂ - (276 : K) * (v₁ : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂ - (4211 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₂ - (216 : K) * (v₁ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂ - (2358 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂ - (9376 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₂ + (144 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂ + (768 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂ + (1092 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂ - (3604 : K) * c₁ * c₁ * c₁ * c₂)) / ((432 : K)))]⟩, ⟨4, 1, [(((-c₁)) / (c₂ * c₂)), ((((2 : K) * (v₁ : K) * c₁ * c₁ - (2 : K) * (v₂ : K) * c₁ * c₁)) / ((3 : K) * c₂ * c₂)), (((-(2 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ + (4 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ - (2 : K) * (v₁ : K) * c₁ * c₁ * c₁ - (2 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ + (2 : K) * (v₂ : K) * c₁ * c₁ * c₁)) / ((9 : K) * c₂ * c₂)), ((((4 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ - (12 : K) * (v₁ : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (12 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ + (12 : K) * (v₁ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (24 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (8 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ - (4 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (12 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (8 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁)) / ((81 : K) * c₂ * c₂))]⟩, ⟨4, 0, [(((-c₁)) / (c₂)), (((-(v₁ : K) * c₁ * c₁ + (v₂ : K) * c₁ * c₁)) / ((2 : K) * c₂)), (((-(v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ + (2 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ + (v₁ : K) * c₁ * c₁ * c₁ - (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ - (v₂ : K) * c₁ * c₁ * c₁)) / ((8 : K) * c₂)), (((-(v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ + (3 : K) * (v₁ : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (3 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ - (3 : K) * (v₁ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (6 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (2 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ + (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (3 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (2 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁)) / ((48 : K) * c₂))]⟩⟩,
       ⟨⟨1, 0, [(1 : K)]⟩, ⟨1, 0, [(((-(3 : K) * c₁)) / ((8 : K)))]⟩, ⟨1, 0, [(((2 : K)) / ((3 : K) * c₂))]⟩, ⟨1, 0, [(((-c₁)) / ((4 : K) * c₂))]⟩⟩⟩ := by
  dsimp (config := { zeta := true, beta := true, iota := true, proj := true }) only [B1StepStgCond]
  try generalize h__d5 : (((3 : K) * c₁ * c₂ * s * ((v₁ : K) * (v₁ : K))) + ((6 : K) * c₁ * c₂ * s * (v₁ : K) * (v₂ : K)) + ((12 : K) * c₁ * c₂ * s * (v₁ : K)) + ((6 : K) * c₁ * c₂ * s * (v₂ : K)) + ((9 : K) * c₁ * c₂ * s) - (2 : K)) = d__5 at *
  try generalize h__d8 : ((c₁ * c₂ * s * ((v₁ : K) * (v₁ : K))) + ((2 : K) * c₁ * c₂ * s * (v₁ : K) * (v₂ : K)) + ((4 : K) * c₁ * c₂ * s * (v₁ : K)) + ((2 : K) * c₁ * c₂ * s * (v₂ : K)) + ((3 : K) * c₁ * c₂ * s) + (1 : K)) = d__8 at *
  try generalize h__d9 : ((c₁ * c₂ * s * ((v₁ : K) * (v₁ : K))) + ((2 : K) * c₁ * c₂ * s * (v₁ : K) * (v₂ : K)) + ((4 : K) * c₁ * c₂ * s * (v₁ : K)) + ((2 : K) * c₁ * c₂ * s * (v₂ : K)) + ((3 : K) * c₁ * c₂ * s) - (1 : K)) = d__9 at *
  try generalize h__d6 : (((6 : K) * s * (v₁ : K)) + ((12 : K) * s * (v₂ : K)) + ((18 : K) * s) + (v₁ : K) + (v₂ : K) + (2 : K)) = d__6 at *
  try generalize h__d2 : ((v₁ : K) + ((2 : K) * (v₂ : K)) + (3 : K)) = d__2 at *
  try generalize h__d4 : ((v₁ : K) + (v₂ : K) + (2 : K)) = d__4 at *
  try generalize h__d7 : (((9 : K) * s) - (2 : K)) = d__7 at *
  try generalize h__d3 : ((v₁ : K) - (v₂ : K)) = d__3 at *
  try generalize h__d1 : ((v₁ : K) + (1 : K)) = d__1 at *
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
     ⟨by b1_jp, (by b1_om), by b1_jp, by b1_jp,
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
set_option maxHeartbeats 2400000 in
private theorem c1b_Bp_eq1_R2_cond {K : Type u} [Field K] [CharZero K]
    (v₁ v₂ v₃ : ℤ) {c₁ c₂ s : K}
    (hc1 : c₁ ≠ 0) (hc2 : c₂ ≠ 0) (hs : s ≠ 0)
    (hv2 : 0 ≤ v₂)
    (hv3 : v₃ = v₁ + v₂ + 2)
    (hneq : v₁ ≠ v₂)
    (hd1 : v₁ ≠ -1)
    (hd2 : v₁ + v₂ + 2 ≠ 0)
    (hd3 : v₁ + 2 * v₂ + 3 ≠ 0)
    (hv_nz1 : ((v₁ : K) + (1 : K)) ≠ 0)
    (hv_nz2 : ((v₁ : K) + ((2 : K) * (v₂ : K)) + (3 : K)) ≠ 0)
    (hv_nz3 : ((v₁ : K) - (v₂ : K)) ≠ 0)
    (hv_nz4 : ((v₁ : K) + (v₂ : K) + (2 : K)) ≠ 0)
    (hs_nz1 : (((3 : K) * c₁ * c₂ * s * ((v₁ : K) * (v₁ : K))) + ((6 : K) * c₁ * c₂ * s * (v₁ : K) * (v₂ : K)) + ((12 : K) * c₁ * c₂ * s * (v₁ : K)) + ((6 : K) * c₁ * c₂ * s * (v₂ : K)) + ((9 : K) * c₁ * c₂ * s) - (2 : K)) ≠ 0)
    (hs_nz2 : (((6 : K) * s * (v₁ : K)) + ((12 : K) * s * (v₂ : K)) + ((18 : K) * s) + (v₁ : K) + (v₂ : K) + (2 : K)) ≠ 0)
    (hs_nz3 : (((9 : K) * s) - (2 : K)) ≠ 0)
    (hs_nz4 : ((c₁ * c₂ * s * ((v₁ : K) * (v₁ : K))) + ((2 : K) * c₁ * c₂ * s * (v₁ : K) * (v₂ : K)) + ((4 : K) * c₁ * c₂ * s * (v₁ : K)) + ((2 : K) * c₁ * c₂ * s * (v₂ : K)) + ((3 : K) * c₁ * c₂ * s) + (1 : K)) ≠ 0)
    (hs_nz5 : ((c₁ * c₂ * s * ((v₁ : K) * (v₁ : K))) + ((2 : K) * c₁ * c₂ * s * (v₁ : K) * (v₂ : K)) + ((4 : K) * c₁ * c₂ * s * (v₁ : K)) + ((2 : K) * c₁ * c₂ * s * (v₂ : K)) + ((3 : K) * c₁ * c₂ * s) - (1 : K)) ≠ 0) :
    B1StepStgCond ⟨.XE (.TL), .XR, .XE (.TL), .XL, .XL, .XE (.TR), .XL, .XL, .XR, .XR, .XE (.TE 2), .XL, .XR, .XL, .XL, .XL⟩ (v₁) (v₂) (v₁ + v₂ + 2) (c₁) c₂
      ⟨(-v₁ - 1), 0, (-v₂), (v₁ - v₂)⟩ ⟨(-v₃), (v₁ + v₂ - v₃ + 2), (-2 * v₂ - 1), (v₁ - v₂)⟩ ⟨(-v₃), (v₁ + v₂ - v₃ + 2), (-2 * v₂ - 1), (v₁ - v₂)⟩
      ⟨⟨4, 1, [s]⟩, ⟨3, 1, [(((-c₁ * s)) / ((2 : K)))]⟩, ⟨4, 0, [(((1 : K)) / (c₂))]⟩, ⟨4, 0, [(((-c₁)) / ((2 : K) * c₂))]⟩⟩
      ⟨⟨4, 0, [(1 : K), (((-(22 : K) * (v₁ : K) * c₁ + (19 : K) * (v₂ : K) * c₁ - (3 : K) * c₁)) / ((6 : K))), ((((38 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ - (404 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ - (554 : K) * (v₁ : K) * c₁ * c₁ + (145 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ + (103 : K) * (v₂ : K) * c₁ * c₁ - (230 : K) * c₁ * c₁)) / ((72 : K))), (((-(226 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ + (222 : K) * (v₁ : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ + (306 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ - (4386 : K) * (v₁ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ - (20376 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ - (18116 : K) * (v₁ : K) * c₁ * c₁ * c₁ + (1027 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ + (4656 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ - (2677 : K) * (v₂ : K) * c₁ * c₁ * c₁ - (8742 : K) * c₁ * c₁ * c₁)) / ((1296 : K)))]⟩, ⟨4, -1, [c₂, (((-(5 : K) * (v₁ : K) * c₁ * c₂ + (4 : K) * (v₂ : K) * c₁ * c₂)) / ((2 : K))), (((-(221 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₂ + (72 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₂ - (711 : K) * (v₁ : K) * c₁ * c₁ * c₂ - (72 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₂ + (242 : K) * (v₂ : K) * c₁ * c₁ * c₂ - (248 : K) * c₁ * c₁ * c₂)) / ((72 : K))), (((-(773 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₂ - (276 : K) * (v₁ : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂ - (4211 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₂ - (216 : K) * (v₁ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂ - (2358 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂ - (9376 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₂ + (144 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂ + (768 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂ + (1092 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂ - (3604 : K) * c₁ * c₁ * c₁ * c₂)) / ((432 : K)))]⟩, ⟨4, 1, [(((-c₁)) / (c₂ * c₂)), ((((2 : K) * (v₁ : K) * c₁ * c₁ - (2 : K) * (v₂ : K) * c₁ * c₁)) / ((3 : K) * c₂ * c₂)), (((-(2 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ + (4 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ - (2 : K) * (v₁ : K) * c₁ * c₁ * c₁ - (2 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ + (2 : K) * (v₂ : K) * c₁ * c₁ * c₁)) / ((9 : K) * c₂ * c₂)), ((((4 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ - (12 : K) * (v₁ : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (12 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ + (12 : K) * (v₁ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (24 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (8 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ - (4 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (12 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (8 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁)) / ((81 : K) * c₂ * c₂))]⟩, ⟨4, 0, [(((-c₁)) / (c₂)), (((-(v₁ : K) * c₁ * c₁ + (v₂ : K) * c₁ * c₁)) / ((2 : K) * c₂)), (((-(v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ + (2 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ + (v₁ : K) * c₁ * c₁ * c₁ - (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ - (v₂ : K) * c₁ * c₁ * c₁)) / ((8 : K) * c₂)), (((-(v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ + (3 : K) * (v₁ : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (3 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ - (3 : K) * (v₁ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (6 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (2 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ + (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (3 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (2 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁)) / ((48 : K) * c₂))]⟩⟩
      ⟨⟨4, 0, [(2 : K), (((-(8 : K) * (v₁ : K) * c₁ + (4 : K) * (v₂ : K) * c₁ - (4 : K) * c₁)) / ((3 : K))), ((((8 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ - (16 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ - (16 : K) * (v₁ : K) * c₁ * c₁ + (4 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ + (4 : K) * (v₂ : K) * c₁ * c₁ - (8 : K) * c₁ * c₁)) / ((9 : K))), (((-(16 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ + (48 : K) * (v₁ : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ + (96 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ - (48 : K) * (v₁ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ - (192 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ - (32 : K) * (v₁ : K) * c₁ * c₁ * c₁ + (8 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ + (48 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ - (56 : K) * (v₂ : K) * c₁ * c₁ * c₁ - (48 : K) * c₁ * c₁ * c₁)) / ((81 : K)))]⟩, ⟨4, -1, [((((3 : K) * c₂)) / ((2 : K))), (-(v₁ : K) * c₁ * c₂), (((-(v₁ : K) * (v₁ : K) * c₁ * c₁ * c₂ - (9 : K) * (v₁ : K) * c₁ * c₁ * c₂ + (4 : K) * (v₂ : K) * c₁ * c₁ * c₂ - (4 : K) * c₁ * c₁ * c₂)) / ((3 : K))), (((-(2 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₂ - (6 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₂ - (12 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂ - (52 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₂ + (12 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂ - (24 : K) * c₁ * c₁ * c₁ * c₂)) / ((27 : K)))]⟩, ⟨4, 1, [(((-(4 : K) * c₁)) / ((3 : K) * c₂ * c₂))]⟩, ⟨4, 0, [(((-c₁)) / (c₂)), (((-(2 : K) * (v₁ : K) * c₁ * c₁ + (2 : K) * (v₂ : K) * c₁ * c₁)) / ((3 : K) * c₂)), (((-(2 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ + (4 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ + (2 : K) * (v₁ : K) * c₁ * c₁ * c₁ - (2 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ - (2 : K) * (v₂ : K) * c₁ * c₁ * c₁)) / ((9 : K) * c₂)), (((-(4 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ + (12 : K) * (v₁ : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (12 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ - (12 : K) * (v₁ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (24 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (8 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ + (4 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (12 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (8 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁)) / ((81 : K) * c₂))]⟩⟩
      ⟨(-v₁ + v₂), (v₂ + 1), 1, (v₁ + 1)⟩ ⟨(-v₂ - v₃ - 1), (v₁ + v₂ - v₃ + 2), (-3 * v₂ - 2), (v₁ - v₂)⟩ ⟨(-v₂ - v₃ - 1), (v₁ - v₃ + 1), (-2 * v₂ - 1), (v₁ - v₂)⟩
      ⟨⟨4, 1, [(((-c₁ * s)) / ((2 : K) * c₂))]⟩,
       ⟨4, 0, [(((-c₁)) / (c₂)), ((((19 : K) * (v₁ : K) * c₁ * c₁ - (16 : K) * (v₂ : K) * c₁ * c₁ + (3 : K) * c₁ * c₁)) / ((6 : K) * c₂)), ((((85 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ + (176 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ + (581 : K) * (v₁ : K) * c₁ * c₁ * c₁ - (40 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ - (130 : K) * (v₂ : K) * c₁ * c₁ * c₁ + (230 : K) * c₁ * c₁ * c₁)) / ((72 : K) * c₂)), ((((451 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ + (2136 : K) * (v₁ : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (4248 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ + (984 : K) * (v₁ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (15246 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (20051 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ - (208 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (4080 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (742 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (8742 : K) * c₁ * c₁ * c₁ * c₁)) / ((1296 : K) * c₂))]⟩,
       ⟨4, 0, [(((-(2 : K) * c₁)) / (c₂)), ((((4 : K) * (v₁ : K) * c₁ * c₁ + (4 : K) * c₁ * c₁)) / ((3 : K) * c₂)), ((((4 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ + (28 : K) * (v₁ : K) * c₁ * c₁ * c₁ - (16 : K) * (v₂ : K) * c₁ * c₁ * c₁ + (8 : K) * c₁ * c₁ * c₁)) / ((9 : K) * c₂)), ((((8 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ + (48 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (40 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ + (48 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (48 : K) * c₁ * c₁ * c₁ * c₁)) / ((81 : K) * c₂))]⟩,
       ⟨2, 1, [s, (((-(22 : K) * (v₁ : K) * c₁ * s + (19 : K) * (v₂ : K) * c₁ * s - (3 : K) * c₁ * s)) / ((6 : K)))]⟩,
       ⟨2, 0, [(((2 : K)) / (c₂)), (((-(16 : K) * (v₁ : K) * c₁ + (8 : K) * (v₂ : K) * c₁ - (9 : K) * c₁ * s - (8 : K) * c₁)) / ((6 : K) * c₂))]⟩,
       ⟨4, 2, [(((c₁ * c₁ * s)) / (c₂ * c₂ * c₂))]⟩,
       ⟨4, 1, [((((2 : K) * c₁ * c₁)) / ((3 : K) * c₂ * c₂ * c₂)), (((-c₁ * c₁ * c₁ * s)) / ((2 : K) * c₂ * c₂ * c₂))]⟩,
       ⟨4, 0, [(((c₁ * c₁)) / (c₂ * c₂)), ((((7 : K) * (v₁ : K) * c₁ * c₁ * c₁ - (7 : K) * (v₂ : K) * c₁ * c₁ * c₁)) / ((6 : K) * c₂ * c₂)), ((((49 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ - (98 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (25 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ + (49 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (25 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁)) / ((72 : K) * c₂ * c₂)), ((((343 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (1029 : K) * (v₁ : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (525 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (1029 : K) * (v₁ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (1050 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (182 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (343 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (525 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (182 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / ((1296 : K) * c₂ * c₂))]⟩,
       ⟨4, 1, [(((-c₁ * s)) / (c₂)), ((((30 : K) * (v₁ : K) * c₁ * c₁ * s - (23 : K) * (v₂ : K) * c₁ * c₁ * s + (7 : K) * c₁ * c₁ * s)) / ((6 : K) * c₂)), (((-(422 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * s + (948 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * s + (394 : K) * (v₁ : K) * c₁ * c₁ * c₁ * s - (313 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * s + (57 : K) * (v₂ : K) * c₁ * c₁ * c₁ * s + (238 : K) * c₁ * c₁ * c₁ * s)) / ((72 : K) * c₂)), ((((3378 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * s - (16806 : K) * (v₁ : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s - (17850 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * s + (17802 : K) * (v₁ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s + (30312 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s + (3516 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * s - (3743 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s - (5304 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s + (9089 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s + (6078 : K) * c₁ * c₁ * c₁ * c₁ * s)) / ((1296 : K) * c₂))]⟩,
       ⟨2, 0, [(((-c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂)), ((((v₁ : K) * c₁ * c₁ * c₁ * c₁ + (3 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (4 : K) * c₁ * c₁ * c₁ * c₁)) / ((6 : K) * c₂ * c₂ * c₂))]⟩,
       ⟨2, 1, [(((-c₁ * c₁ * c₁ * s)) / ((2 : K) * c₂ * c₂)), ((((5 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * s - (4 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s + c₁ * c₁ * c₁ * c₁ * s)) / ((4 : K) * c₂ * c₂))]⟩,
       ⟨4, 0, [(((-(3 : K) * c₁ * s)) / ((2 : K))), ((((23 : K) * (v₁ : K) * c₁ * c₁ * s - (16 : K) * (v₂ : K) * c₁ * c₁ * s + (3 : K) * c₁ * c₁ * s)) / ((4 : K))), (((-(51 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * s + (304 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * s + (701 : K) * (v₁ : K) * c₁ * c₁ * c₁ * s - (40 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * s - (194 : K) * (v₂ : K) * c₁ * c₁ * c₁ * s + (294 : K) * c₁ * c₁ * c₁ * s)) / ((48 : K))), (((-(1417 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * s + (792 : K) * (v₁ : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s - (10884 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * s + (1464 : K) * (v₁ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s + (27750 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s + (14011 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * s - (208 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s - (7152 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s + (4006 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s + (8934 : K) * c₁ * c₁ * c₁ * c₁ * s)) / ((864 : K)))]⟩,
       ⟨4, -1, [c₁, (((-(46 : K) * (v₁ : K) * c₁ * c₁ + (32 : K) * (v₂ : K) * c₁ * c₁ + (9 : K) * c₁ * c₁ * s - (8 : K) * c₁ * c₁)) / ((12 : K))), ((((51 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ - (304 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ - (207 : K) * (v₁ : K) * c₁ * c₁ * c₁ * s - (655 : K) * (v₁ : K) * c₁ * c₁ * c₁ + (40 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ + (144 : K) * (v₂ : K) * c₁ * c₁ * c₁ * s + (162 : K) * (v₂ : K) * c₁ * c₁ * c₁ - (27 : K) * c₁ * c₁ * c₁ * s - (280 : K) * c₁ * c₁ * c₁)) / ((72 : K))), ((((2834 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ - (1584 : K) * (v₁ : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (1377 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * s + (21462 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ - (2928 : K) * (v₁ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (8208 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s - (53676 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (18927 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * s - (24920 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ + (416 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (1080 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s + (14064 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (5238 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s - (8408 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (7938 : K) * c₁ * c₁ * c₁ * c₁ * s - (16440 : K) * c₁ * c₁ * c₁ * c₁)) / ((2592 : K)))]⟩,
       ⟨4, 1, [(((-c₁ * c₁ * c₁ * s)) / (c₂ * c₂ * c₂)), ((((23 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * s - (16 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s + (7 : K) * c₁ * c₁ * c₁ * c₁ * s)) / ((6 : K) * c₂ * c₂ * c₂)), (((-(51 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s + (304 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s + (517 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s - (40 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s - (66 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s + (238 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s)) / ((72 : K) * c₂ * c₂ * c₂)), (((-(1417 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s + (792 : K) * (v₁ : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s - (10272 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s + (1464 : K) * (v₁ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s + (24102 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s + (7807 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s - (208 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s - (6672 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s + (4798 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s + (6078 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s)) / ((1296 : K) * c₂ * c₂ * c₂))]⟩,
       ⟨2, 1, [(((-c₁ * s)) / ((2 : K))), ((((22 : K) * (v₁ : K) * c₁ * c₁ * s - (19 : K) * (v₂ : K) * c₁ * c₁ * s + (3 : K) * c₁ * c₁ * s)) / ((12 : K)))]⟩,
       ⟨2, 0, [(((-c₁)) / (c₂)), ((((4 : K) * (v₁ : K) * c₁ * c₁ - (2 : K) * (v₂ : K) * c₁ * c₁ + (2 : K) * c₁ * c₁)) / ((3 : K) * c₂))]⟩,
       ⟨4, -2, [(((c₂ * c₂ * c₂)) / (s * c₁ * c₁)), ((((3 : K) * c₂ * c₂ * c₂ * s + (2 : K) * c₂ * c₂ * c₂)) / ((4 : K) * c₁ * s)), (((c₂ * c₂ * c₂)) / ((2 : K)))]⟩,
       ⟨4, -1, [((((3 : K) * c₂)) / ((2 : K))), ((((7 : K) * (v₁ : K) * c₁ * c₂ - (7 : K) * (v₂ : K) * c₁ * c₂ + (4 : K) * c₁ * c₂)) / ((4 : K))), ((((49 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₂ - (98 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₂ + (31 : K) * (v₁ : K) * c₁ * c₁ * c₂ + (49 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₂ - (31 : K) * (v₂ : K) * c₁ * c₁ * c₂)) / ((48 : K))), ((((343 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₂ - (1029 : K) * (v₁ : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂ + (63 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₂ + (1029 : K) * (v₁ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂ - (126 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂ - (118 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₂ - (343 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂ + (63 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂ + (118 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂)) / ((864 : K)))]⟩,
       ⟨2, 0, [(1 : K), (((-(3 : K) * c₁ * s)) / ((4 : K)))]⟩,
       ⟨4, 0, [(1 : K), ((((3 : K) * c₁ * s + (2 : K) * c₁)) / ((4 : K))), (((c₁ * c₁ * s)) / ((2 : K)))]⟩,
       ⟨4, 0, [(1 : K), (((-(9 : K) * c₁ * s + (8 : K) * c₁)) / ((12 : K))), (((-c₁ * c₁ * s)) / ((2 : K)))]⟩,
       ⟨2, 0, [c₁, (((-(3 : K) * (v₁ : K) * c₁ * c₁ * s)) / ((4 : K)))]⟩,
       ⟨1, 0, [c₂]⟩,
       ⟨1, 0, [(1 : K)]⟩,
       ⟨4, 0, [c₁, ((((3 : K) * (v₁ : K) * c₁ * c₁ * s + (2 : K) * (v₁ : K) * c₁ * c₁)) / ((4 : K))), ((((9 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * s * s + (12 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * s + (4 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ - (9 : K) * (v₁ : K) * c₁ * c₁ * c₁ * s * s + (4 : K) * (v₁ : K) * c₁ * c₁ * c₁ * s - (4 : K) * (v₁ : K) * c₁ * c₁ * c₁)) / ((32 : K))), ((((27 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * s * s * s + (54 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * s * s + (36 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * s + (8 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ - (81 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * s * s * s - (18 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * s * s - (12 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * s - (24 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ + (54 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * s * s * s - (36 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * s * s - (24 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * s + (16 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁)) / ((384 : K)))]⟩,
       ⟨4, 0, [c₂, ((((3 : K) * (v₂ : K) * c₁ * c₂ * s + (2 : K) * (v₂ : K) * c₁ * c₂)) / ((4 : K))), ((((9 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₂ * s * s + (12 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₂ * s + (4 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₂ - (9 : K) * (v₂ : K) * c₁ * c₁ * c₂ * s * s + (4 : K) * (v₂ : K) * c₁ * c₁ * c₂ * s - (4 : K) * (v₂ : K) * c₁ * c₁ * c₂)) / ((32 : K))), ((((27 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂ * s * s * s + (54 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂ * s * s + (36 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂ * s + (8 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂ - (81 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂ * s * s * s - (18 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂ * s * s - (12 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂ * s - (24 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂ + (54 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂ * s * s * s - (36 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂ * s * s - (24 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂ * s + (16 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂)) / ((384 : K)))]⟩,
       ⟨1, 0, [(1 : K)]⟩,
       ⟨4, 0, [c₁, (((-(9 : K) * (v₁ : K) * c₁ * c₁ * s + (8 : K) * (v₁ : K) * c₁ * c₁)) / ((12 : K))), ((((81 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * s * s - (144 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * s + (64 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ - (81 : K) * (v₁ : K) * c₁ * c₁ * c₁ * s * s - (64 : K) * (v₁ : K) * c₁ * c₁ * c₁)) / ((288 : K))), (((-(729 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * s * s * s + (1944 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * s * s - (1728 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * s + (512 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ + (2187 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * s * s * s - (1944 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * s * s + (1728 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * s - (1536 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ - (1458 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * s * s * s + (1024 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁)) / ((10368 : K)))]⟩,
       ⟨4, 0, [c₂, (((-(9 : K) * (v₂ : K) * c₁ * c₂ * s + (8 : K) * (v₂ : K) * c₁ * c₂)) / ((12 : K))), ((((81 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₂ * s * s - (144 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₂ * s + (64 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₂ - (81 : K) * (v₂ : K) * c₁ * c₁ * c₂ * s * s - (64 : K) * (v₂ : K) * c₁ * c₁ * c₂)) / ((288 : K))), (((-(729 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂ * s * s * s + (1944 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂ * s * s - (1728 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂ * s + (512 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂ + (2187 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂ * s * s * s - (1944 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂ * s * s + (1728 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂ * s - (1536 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂ - (1458 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂ * s * s * s + (1024 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂)) / ((10368 : K)))]⟩,
       ⟨2, 0, [(1 : K), (((-(9 : K) * (v₁ : K) * c₁ * s + (8 : K) * (v₁ : K) * c₁ - (9 : K) * (v₂ : K) * c₁ * s + (8 : K) * (v₂ : K) * c₁ - (18 : K) * c₁ * s + (16 : K) * c₁)) / ((12 : K)))]⟩,
       ⟨2, 0, [((((2 : K) * c₁)) / (c₂)), (((-(9 : K) * (v₁ : K) * c₁ * c₁ * s - (16 : K) * (v₁ : K) * c₁ * c₁ + (8 : K) * (v₂ : K) * c₁ * c₁ - (9 : K) * c₁ * c₁ * s - (8 : K) * c₁ * c₁)) / ((6 : K) * c₂))]⟩,
       ⟨1, 0, [(2 : K)]⟩,
       ⟨1, 0, [((((2 : K) * c₁)) / (c₂))]⟩,
       ⟨4, 2, [(((c₁ * c₁ * c₁ * s)) / (c₂ * c₂ * c₂)), ((((3 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * s * s + (2 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * s)) / ((4 : K) * c₂ * c₂ * c₂)), ((((9 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s + (12 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s + (4 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s - (9 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s + (4 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (4 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s)) / ((32 : K) * c₂ * c₂ * c₂)), ((((27 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s + (54 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s + (36 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s + (8 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s - (81 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s - (18 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s - (12 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (24 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s + (54 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s - (36 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s - (24 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s + (16 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s)) / ((384 : K) * c₂ * c₂ * c₂))]⟩,
       ⟨4, 2, [(((c₁ * c₁ * s)) / (c₂ * c₂)), ((((3 : K) * (v₂ : K) * c₁ * c₁ * c₁ * s * s + (2 : K) * (v₂ : K) * c₁ * c₁ * c₁ * s)) / ((4 : K) * c₂ * c₂)), ((((9 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s * s * s + (12 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s * s + (4 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s - (9 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s * s * s + (4 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s * s - (4 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s)) / ((32 : K) * c₂ * c₂)), ((((27 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s + (54 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s + (36 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s + (8 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s - (81 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s - (18 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s - (12 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (24 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s + (54 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s - (36 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s - (24 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s + (16 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s)) / ((384 : K) * c₂ * c₂))]⟩,
       ⟨2, 0, [(((c₁ * c₁)) / (c₂ * c₂)), (((-(9 : K) * (v₁ : K) * c₁ * c₁ * c₁ * s + (22 : K) * (v₁ : K) * c₁ * c₁ * c₁ - (9 : K) * (v₂ : K) * c₁ * c₁ * c₁ * s - (6 : K) * (v₂ : K) * c₁ * c₁ * c₁ - (18 : K) * c₁ * c₁ * c₁ * s + (16 : K) * c₁ * c₁ * c₁)) / ((12 : K) * c₂ * c₂))]⟩,
       ⟨4, 1, [((((2 : K) * c₁ * c₁ * c₁ * c₁)) / ((3 : K) * c₂ * c₂ * c₂ * c₂)), ((((14 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (9 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s - (6 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (9 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s)) / ((18 : K) * c₂ * c₂ * c₂ * c₂)), ((((196 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (252 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s - (168 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (252 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s - (100 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (81 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s + (108 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s + (36 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (81 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s + (108 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s + (36 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / ((432 : K) * c₂ * c₂ * c₂ * c₂)), ((((2744 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (5292 : K) * (v₁ : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s - (3528 : K) * (v₁ : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (5292 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s - (4200 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (3402 : K) * (v₁ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s + (4536 : K) * (v₁ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s + (1512 : K) * (v₁ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (3402 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s + (7236 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s + (3312 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (2700 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s + (1456 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (729 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s - (1458 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (972 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s - (216 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (1458 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (1944 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s - (648 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (729 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s - (972 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s - (432 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / ((15552 : K) * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨4, 1, [((((2 : K) * c₁ * c₁ * c₁)) / ((3 : K) * c₂ * c₂ * c₂)), (((-(9 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * s + (8 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ - (9 : K) * c₁ * c₁ * c₁ * c₁ * s)) / ((18 : K) * c₂ * c₂ * c₂)), ((((81 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (144 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s + (64 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (81 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (144 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s - (64 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / ((432 : K) * c₂ * c₂ * c₂)), (((-(729 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s + (1944 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (1728 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s + (512 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (1944 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (1536 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (729 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s + (1728 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s + (1024 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / ((15552 : K) * c₂ * c₂ * c₂))]⟩,
       ⟨2, 5, [(((-(9 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s + (2 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s + (9 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s - (2 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s)) / ((24 : K) * c₂ * c₂ * c₂ * c₂ * c₂ * c₂)), (((-(126 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s + (28 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s + (126 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s - (28 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s + (81 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s - (36 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s - (12 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (81 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s + (36 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s + (12 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s)) / ((288 : K) * c₂ * c₂ * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨2, 2, [(((-c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s)) / (c₂ * c₂ * c₂ * c₂ * c₂ * c₂)), (((-(12 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s + (9 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (2 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s + (18 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (8 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s)) / ((12 : K) * c₂ * c₂ * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨2, 5, [((((9 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s - (2 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (9 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s + (2 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s)) / ((12 : K) * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ * c₂)), (((-(81 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s + (4 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s + (81 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s + (72 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s - (20 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (162 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s - (18 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s + (28 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (72 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s + (16 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s + (162 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s + (18 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s - (28 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s)) / ((144 : K) * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨2, 5, [((((9 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s - (2 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (9 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s + (2 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s)) / ((24 : K) * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ * c₂)), (((-(18 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s + (4 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s + (90 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s - (20 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (81 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s - (36 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s + (28 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (72 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s + (16 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s + (81 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s + (36 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s - (28 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s)) / ((288 : K) * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 2, [(((-c₁ * c₁ * c₁ * c₁ * c₁ * s)) / (c₂ * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 2, [(((-c₁ * c₁ * c₁ * c₁ * c₁ * s)) / (c₂ * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨2, 3, [((((9 : K) * (v₁ : K) * c₁ * c₁ * c₁ * s * s - (2 : K) * (v₁ : K) * c₁ * c₁ * c₁ * s - (9 : K) * (v₂ : K) * c₁ * c₁ * c₁ * s * s + (2 : K) * (v₂ : K) * c₁ * c₁ * c₁ * s)) / ((12 : K) * c₂)), (((-(81 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * s * s * s - (108 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * s * s + (28 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * s + (162 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s * s * s + (144 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s * s - (40 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s - (126 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * s * s + (44 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * s - (81 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s * s * s - (36 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s * s + (12 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s + (126 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s * s - (44 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s)) / ((144 : K) * c₂))]⟩,
       ⟨2, 3, [((((9 : K) * (v₁ : K) * c₁ * c₁ * c₁ * s * s - (2 : K) * (v₁ : K) * c₁ * c₁ * c₁ * s - (9 : K) * (v₂ : K) * c₁ * c₁ * c₁ * s * s + (2 : K) * (v₂ : K) * c₁ * c₁ * c₁ * s)) / ((24 : K) * c₂)), (((-(126 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * s * s + (28 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * s + (81 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s * s * s + (162 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s * s - (40 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s + (81 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * s * s * s - (144 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * s * s + (44 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * s - (81 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s * s * s - (36 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s * s + (12 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s - (81 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s * s * s + (144 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s * s - (44 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s)) / ((288 : K) * c₂))]⟩,
       ⟨1, 0, [(((-c₂)) / (c₁))]⟩,
       ⟨2, -3, [((((12 : K) * c₂)) / (((v₁ : K) - (v₂ : K)) * s * c₁ * c₁ * c₁ * (((9 : K) * s) - (2 : K)))), ((((81 : K) * (v₁ : K) * c₂ * s * s + (108 : K) * (v₁ : K) * c₂ * s - (28 : K) * (v₁ : K) * c₂ - (81 : K) * (v₂ : K) * c₂ * s * s - (36 : K) * (v₂ : K) * c₂ * s + (12 : K) * (v₂ : K) * c₂ + (126 : K) * c₂ * s - (44 : K) * c₂)) / (((v₁ : K) - (v₂ : K)) * s * c₁ * c₁ * (((9 : K) * s) - (2 : K)) * (((9 : K) * s) - (2 : K))))]⟩,
       ⟨2, -3, [((((24 : K) * c₂)) / (((v₁ : K) - (v₂ : K)) * s * c₁ * c₁ * c₁ * (((9 : K) * s) - (2 : K)))), ((((252 : K) * (v₁ : K) * c₂ * s - (56 : K) * (v₁ : K) * c₂ - (162 : K) * (v₂ : K) * c₂ * s * s - (72 : K) * (v₂ : K) * c₂ * s + (24 : K) * (v₂ : K) * c₂ - (162 : K) * c₂ * s * s + (288 : K) * c₂ * s - (88 : K) * c₂)) / (((v₁ : K) - (v₂ : K)) * s * c₁ * c₁ * (((9 : K) * s) - (2 : K)) * (((9 : K) * s) - (2 : K))))]⟩,
       ⟨1, 0, [(((-c₁)) / (c₂))]⟩,
       ⟨⟨2, -2, [((((12 : K) * c₂)) / (((v₁ : K) - (v₂ : K)) * c₁ * c₁ * c₁ * (((9 : K) * s) - (2 : K)))), ((((81 : K) * (v₁ : K) * c₂ * s * s - (288 : K) * (v₁ : K) * c₂ * s + (60 : K) * (v₁ : K) * c₂ - (81 : K) * (v₂ : K) * c₂ * s * s + (306 : K) * (v₂ : K) * c₂ * s - (64 : K) * (v₂ : K) * c₂ + (72 : K) * c₂ * s - (32 : K) * c₂)) / (((v₁ : K) - (v₂ : K)) * c₁ * c₁ * (((9 : K) * s) - (2 : K)) * (((9 : K) * s) - (2 : K))))]⟩, ⟨2, -2, [(((-(12 : K) * c₂)) / (((v₁ : K) - (v₂ : K)) * c₁ * c₁ * (((9 : K) * s) - (2 : K)))), ((((270 : K) * (v₁ : K) * c₂ * s - (60 : K) * (v₁ : K) * c₂ + (81 : K) * (v₂ : K) * c₂ * s * s - (306 : K) * (v₂ : K) * c₂ * s + (64 : K) * (v₂ : K) * c₂ + (81 : K) * c₂ * s * s - (90 : K) * c₂ * s + (32 : K) * c₂)) / (((v₁ : K) - (v₂ : K)) * c₁ * (((9 : K) * s) - (2 : K)) * (((9 : K) * s) - (2 : K))))]⟩, ⟨2, -3, [(((24 : K)) / (((v₁ : K) - (v₂ : K)) * s * c₁ * c₁ * c₁ * (((9 : K) * s) - (2 : K)))), ((((162 : K) * (v₁ : K) * s * s - (72 : K) * (v₁ : K) * s + (8 : K) * (v₁ : K) - (162 : K) * (v₂ : K) * s * s + (72 : K) * (v₂ : K) * s - (8 : K) * (v₂ : K) - (162 : K) * s * s + (144 : K) * s - (56 : K))) / (((v₁ : K) - (v₂ : K)) * s * c₁ * c₁ * (((9 : K) * s) - (2 : K)) * (((9 : K) * s) - (2 : K))))]⟩, ⟨2, -3, [(((-(24 : K))) / (((v₁ : K) - (v₂ : K)) * s * c₁ * c₁ * (((9 : K) * s) - (2 : K)))), ((((36 : K) * (v₁ : K) * s - (8 : K) * (v₁ : K) + (162 : K) * (v₂ : K) * s * s - (72 : K) * (v₂ : K) * s + (8 : K) * (v₂ : K) + (162 : K) * s * s - (144 : K) * s + (56 : K))) / (((v₁ : K) - (v₂ : K)) * c₁ * s * (((9 : K) * s) - (2 : K)) * (((9 : K) * s) - (2 : K))))]⟩⟩,
       ⟨⟨1, 3, [((((9 : K) * (v₁ : K) * c₁ * c₁ * c₁ * s * s - (2 : K) * (v₁ : K) * c₁ * c₁ * c₁ * s - (9 : K) * (v₂ : K) * c₁ * c₁ * c₁ * s * s + (2 : K) * (v₂ : K) * c₁ * c₁ * c₁ * s)) / ((12 : K) * c₂))]⟩, ⟨1, 1, [(((-(9 : K) * (v₁ : K) * c₁ * c₁ * c₂ * s + (2 : K) * (v₁ : K) * c₁ * c₁ * c₂ + (9 : K) * (v₂ : K) * c₁ * c₁ * c₂ * s - (2 : K) * (v₂ : K) * c₁ * c₁ * c₂)) / ((12 : K)))]⟩, ⟨1, 2, [(((c₁ * c₁ * s)) / (c₂ * c₂ * c₂))]⟩, ⟨1, 0, [(((-c₁)) / (c₂))]⟩⟩,
       ⟨⟨1, 3, [((((9 : K) * (v₁ : K) * c₁ * c₁ * c₁ * s * s - (2 : K) * (v₁ : K) * c₁ * c₁ * c₁ * s - (9 : K) * (v₂ : K) * c₁ * c₁ * c₁ * s * s + (2 : K) * (v₂ : K) * c₁ * c₁ * c₁ * s)) / ((24 : K) * c₂))]⟩, ⟨1, 2, [((((9 : K) * (v₁ : K) * c₁ * c₁ * c₁ * s * s - (2 : K) * (v₁ : K) * c₁ * c₁ * c₁ * s - (9 : K) * (v₂ : K) * c₁ * c₁ * c₁ * s * s + (2 : K) * (v₂ : K) * c₁ * c₁ * c₁ * s)) / ((16 : K)))]⟩, ⟨1, 1, [(((-(2 : K) * c₁)) / ((3 : K) * c₂ * c₂))]⟩, ⟨1, 0, [(((-c₁)) / (c₂))]⟩⟩⟩ := by
  dsimp (config := { zeta := true, beta := true, iota := true, proj := true }) only [B1StepStgCond]
  try generalize h__d5 : (((3 : K) * c₁ * c₂ * s * ((v₁ : K) * (v₁ : K))) + ((6 : K) * c₁ * c₂ * s * (v₁ : K) * (v₂ : K)) + ((12 : K) * c₁ * c₂ * s * (v₁ : K)) + ((6 : K) * c₁ * c₂ * s * (v₂ : K)) + ((9 : K) * c₁ * c₂ * s) - (2 : K)) = d__5 at *
  try generalize h__d8 : ((c₁ * c₂ * s * ((v₁ : K) * (v₁ : K))) + ((2 : K) * c₁ * c₂ * s * (v₁ : K) * (v₂ : K)) + ((4 : K) * c₁ * c₂ * s * (v₁ : K)) + ((2 : K) * c₁ * c₂ * s * (v₂ : K)) + ((3 : K) * c₁ * c₂ * s) + (1 : K)) = d__8 at *
  try generalize h__d9 : ((c₁ * c₂ * s * ((v₁ : K) * (v₁ : K))) + ((2 : K) * c₁ * c₂ * s * (v₁ : K) * (v₂ : K)) + ((4 : K) * c₁ * c₂ * s * (v₁ : K)) + ((2 : K) * c₁ * c₂ * s * (v₂ : K)) + ((3 : K) * c₁ * c₂ * s) - (1 : K)) = d__9 at *
  try generalize h__d6 : (((6 : K) * s * (v₁ : K)) + ((12 : K) * s * (v₂ : K)) + ((18 : K) * s) + (v₁ : K) + (v₂ : K) + (2 : K)) = d__6 at *
  try generalize h__d2 : ((v₁ : K) + ((2 : K) * (v₂ : K)) + (3 : K)) = d__2 at *
  try generalize h__d4 : ((v₁ : K) + (v₂ : K) + (2 : K)) = d__4 at *
  try generalize h__d7 : (((9 : K) * s) - (2 : K)) = d__7 at *
  try generalize h__d3 : ((v₁ : K) - (v₂ : K)) = d__3 at *
  try generalize h__d1 : ((v₁ : K) + (1 : K)) = d__1 at *
  refine ⟨⟨by omega, by omega, by omega, by omega, by omega, by omega,
      by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
      by omega, by omega, by omega, by omega⟩,
     ⟨by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero ((by norm_num : (2 : K) ≠ 0)) (hc2))⟩, by b1_jp,
      (by b1_om), by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (2 : K) ≠ 0)) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (3 : K) ≠ 0)) hc2) hc2) hc2))⟩, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal hc1⟩, by b1_jp,
      (by b1_om), by b1_jp⟩,
     ⟨⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-1 : K) ≠ 0)) hs) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-1 : K) ≠ 0)) hs) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-1 : K) ≠ 0)) hs) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-1 : K) ≠ 0)) hc1) hs) (hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-1 : K) ≠ 0)) hc1) hs) (hc2)), by b1_om, by b1_om, by b1_eq⟩,
      by b1_jp,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (hc1) hc1) (mul_ne_zero (hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩⟩,
     ⟨by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev⟩,
     ⟨by b1_jp, (by b1_om), by b1_jp, by b1_jp,
      by b1_jp, (by b1_om), by b1_jp,
      by b1_jp, by b1_jp, (by b1_om), by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_zto, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-1 : K) ≠ 0)) hv_nz3) hs) hs) hc1) hc1) hc1) hc1) hc1) hc1) hc1) hc1) hs_nz3) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (24 : K) ≠ 0)) hc2) hc2) hc2) hc2) hc2) hc2))⟩, by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp⟩,
     ⟨⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hs) hc1) hc1) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hs) hc1) hc1) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hs) hc1) hc1) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hv_nz3) hs) hc1) hc1) hc1) hs_nz3) (mul_ne_zero ((by norm_num : (12 : K) ≠ 0)) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hv_nz3) hs) hc1) hc1) hc1) hs_nz3) (mul_ne_zero ((by norm_num : (24 : K) ≠ 0)) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero ((by norm_num : (-1 : K) ≠ 0)) hc2) (hc1)), by b1_om, by b1_om, by b1_eq⟩,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp⟩⟩

set_option linter.unusedVariables false in
set_option maxHeartbeats 2400000 in
private theorem c1b_Bp_eq1_R3_cond {K : Type u} [Field K] [CharZero K]
    (v₁ v₂ v₃ : ℤ) {c₁ c₂ s : K}
    (hc1 : c₁ ≠ 0) (hc2 : c₂ ≠ 0) (hs : s ≠ 0)
    (hv2 : 0 ≤ v₂)
    (hv3 : v₃ = v₁ + v₂ + 2)
    (hneq : v₁ ≠ v₂)
    (hd1 : v₁ ≠ -1)
    (hd2 : v₁ + v₂ + 2 ≠ 0)
    (hd3 : v₁ + 2 * v₂ + 3 ≠ 0)
    (hv_nz1 : ((v₁ : K) + (1 : K)) ≠ 0)
    (hv_nz2 : ((v₁ : K) + ((2 : K) * (v₂ : K)) + (3 : K)) ≠ 0)
    (hv_nz3 : ((v₁ : K) - (v₂ : K)) ≠ 0)
    (hv_nz4 : ((v₁ : K) + (v₂ : K) + (2 : K)) ≠ 0)
    (hs_nz1 : (((3 : K) * c₁ * c₂ * s * ((v₁ : K) * (v₁ : K))) + ((6 : K) * c₁ * c₂ * s * (v₁ : K) * (v₂ : K)) + ((12 : K) * c₁ * c₂ * s * (v₁ : K)) + ((6 : K) * c₁ * c₂ * s * (v₂ : K)) + ((9 : K) * c₁ * c₂ * s) - (2 : K)) ≠ 0)
    (hs_nz2 : (((6 : K) * s * (v₁ : K)) + ((12 : K) * s * (v₂ : K)) + ((18 : K) * s) + (v₁ : K) + (v₂ : K) + (2 : K)) ≠ 0)
    (hs_nz3 : (((9 : K) * s) - (2 : K)) ≠ 0)
    (hs_nz4 : ((c₁ * c₂ * s * ((v₁ : K) * (v₁ : K))) + ((2 : K) * c₁ * c₂ * s * (v₁ : K) * (v₂ : K)) + ((4 : K) * c₁ * c₂ * s * (v₁ : K)) + ((2 : K) * c₁ * c₂ * s * (v₂ : K)) + ((3 : K) * c₁ * c₂ * s) + (1 : K)) ≠ 0)
    (hs_nz5 : ((c₁ * c₂ * s * ((v₁ : K) * (v₁ : K))) + ((2 : K) * c₁ * c₂ * s * (v₁ : K) * (v₂ : K)) + ((4 : K) * c₁ * c₂ * s * (v₁ : K)) + ((2 : K) * c₁ * c₂ * s * (v₂ : K)) + ((3 : K) * c₁ * c₂ * s) - (1 : K)) ≠ 0) :
    B1StepStgCond ⟨.XE (.TL), .XR, .XE (.TL), .XL, .XL, .XE (.TR), .XL, .XL, .XL, .XL, .XR, .XL, .XR, .XL, .XE (.TE 1), .XL⟩ (v₁) (v₂) (v₁ + v₂ + 2) (c₁) c₂
      ⟨(-v₁ + v₂), (v₂ + 1), 1, (v₁ + 1)⟩ ⟨(-2 * v₁ + v₃ - 2), (-v₁ + v₃ - 1), (-v₂), (v₁ - v₂)⟩ ⟨(-2 * v₁ + v₃ - 2), (-v₁ + v₃ - 1), (-v₁ - v₂ + v₃ - 1), (-v₂ + v₃ - 1)⟩
      ⟨⟨2, -2, [((((12 : K) * c₂)) / (((v₁ : K) - (v₂ : K)) * c₁ * c₁ * c₁ * (((9 : K) * s) - (2 : K)))), ((((81 : K) * (v₁ : K) * c₂ * s * s - (288 : K) * (v₁ : K) * c₂ * s + (60 : K) * (v₁ : K) * c₂ - (81 : K) * (v₂ : K) * c₂ * s * s + (306 : K) * (v₂ : K) * c₂ * s - (64 : K) * (v₂ : K) * c₂ + (72 : K) * c₂ * s - (32 : K) * c₂)) / (((v₁ : K) - (v₂ : K)) * c₁ * c₁ * (((9 : K) * s) - (2 : K)) * (((9 : K) * s) - (2 : K))))]⟩, ⟨2, -2, [(((-(12 : K) * c₂)) / (((v₁ : K) - (v₂ : K)) * c₁ * c₁ * (((9 : K) * s) - (2 : K)))), ((((270 : K) * (v₁ : K) * c₂ * s - (60 : K) * (v₁ : K) * c₂ + (81 : K) * (v₂ : K) * c₂ * s * s - (306 : K) * (v₂ : K) * c₂ * s + (64 : K) * (v₂ : K) * c₂ + (81 : K) * c₂ * s * s - (90 : K) * c₂ * s + (32 : K) * c₂)) / (((v₁ : K) - (v₂ : K)) * c₁ * (((9 : K) * s) - (2 : K)) * (((9 : K) * s) - (2 : K))))]⟩, ⟨2, -3, [(((24 : K)) / (((v₁ : K) - (v₂ : K)) * s * c₁ * c₁ * c₁ * (((9 : K) * s) - (2 : K)))), ((((162 : K) * (v₁ : K) * s * s - (72 : K) * (v₁ : K) * s + (8 : K) * (v₁ : K) - (162 : K) * (v₂ : K) * s * s + (72 : K) * (v₂ : K) * s - (8 : K) * (v₂ : K) - (162 : K) * s * s + (144 : K) * s - (56 : K))) / (((v₁ : K) - (v₂ : K)) * s * c₁ * c₁ * (((9 : K) * s) - (2 : K)) * (((9 : K) * s) - (2 : K))))]⟩, ⟨2, -3, [(((-(24 : K))) / (((v₁ : K) - (v₂ : K)) * s * c₁ * c₁ * (((9 : K) * s) - (2 : K)))), ((((36 : K) * (v₁ : K) * s - (8 : K) * (v₁ : K) + (162 : K) * (v₂ : K) * s * s - (72 : K) * (v₂ : K) * s + (8 : K) * (v₂ : K) + (162 : K) * s * s - (144 : K) * s + (56 : K))) / (((v₁ : K) - (v₂ : K)) * c₁ * s * (((9 : K) * s) - (2 : K)) * (((9 : K) * s) - (2 : K))))]⟩⟩
      ⟨⟨2, 2, [(1 : K), ((((22 : K) * (v₁ : K) * c₁ - (19 : K) * (v₂ : K) * c₁ + (3 : K) * c₁)) / ((6 : K)))]⟩, ⟨2, 2, [(((-c₁)) / ((3 : K))), (((-(7 : K) * (v₁ : K) * c₁ * c₁ + (7 : K) * (v₂ : K) * c₁ * c₁)) / ((18 : K)))]⟩, ⟨2, 0, [(((2 : K)) / (c₂)), ((((6 : K) * (v₁ : K) * c₁ - (5 : K) * (v₂ : K) * c₁)) / (c₂))]⟩, ⟨2, 0, [(((-(2 : K) * c₁)) / ((3 : K) * c₂)), (((-(v₁ : K) * c₁ * c₁ + (v₂ : K) * c₁ * c₁)) / ((3 : K) * c₂))]⟩⟩
      ⟨⟨2, 2, [(3 : K), ((4 : K) * (v₁ : K) * c₁ - (2 : K) * (v₂ : K) * c₁ + (2 : K) * c₁)]⟩, ⟨2, 2, [(-(3 : K) * c₁), (-(2 : K) * (v₁ : K) * c₁ * c₁ + (2 : K) * (v₂ : K) * c₁ * c₁)]⟩, ⟨2, 1, [(((3 : K)) / ((2 : K) * c₂)), ((((2 : K) * (v₁ : K) * c₁ - (v₂ : K) * c₁)) / (c₂))]⟩, ⟨2, 1, [(((-(3 : K) * c₁)) / ((2 : K) * c₂)), (((-(v₁ : K) * c₁ * c₁ + (v₂ : K) * c₁ * c₁)) / (c₂))]⟩⟩
      ⟨(-3 * v₁ + v₂ + 2 * v₃ - 2), (-2 * v₁ + v₂ + 2 * v₃ - 1), (-2 * v₁ + 2 * v₃ - 1), (-v₁ + 2 * v₃ - 1)⟩ ⟨(-v₃), (v₁ - v₃ + 1), (-v₁ - v₂ + v₃ - 1), (-v₂ + v₃ - 1)⟩ ⟨(-v₃), (v₁ - v₂ - v₃), 1, (v₁ - v₂)⟩
      ⟨⟨2, -5, [(((-(288 : K) * c₂)) / (((v₁ : K) - (v₂ : K)) * ((v₁ : K) - (v₂ : K)) * s * c₁ * c₁ * c₁ * c₁ * c₁ * (((9 : K) * s) - (2 : K)) * (((9 : K) * s) - (2 : K)))), (((-(1944 : K) * (v₁ : K) * c₂ * s * s + (7344 : K) * (v₁ : K) * c₂ * s - (1536 : K) * (v₁ : K) * c₂ + (3888 : K) * (v₂ : K) * c₂ * s * s - (8208 : K) * (v₂ : K) * c₂ * s + (1632 : K) * (v₂ : K) * c₂ + (1944 : K) * c₂ * s * s - (3456 : K) * c₂ * s + (1440 : K) * c₂)) / (((v₁ : K) - (v₂ : K)) * ((v₁ : K) - (v₂ : K)) * s * c₁ * c₁ * c₁ * c₁ * (((9 : K) * s) - (2 : K)) * (((9 : K) * s) - (2 : K)) * (((9 : K) * s) - (2 : K))))]⟩,
       ⟨2, 2, [(((-(2 : K) * c₁)) / ((3 : K) * c₂)), (((-(25 : K) * (v₁ : K) * c₁ * c₁ + (22 : K) * (v₂ : K) * c₁ * c₁ - (3 : K) * c₁ * c₁)) / ((9 : K) * c₂))]⟩,
       ⟨2, 3, [(((-(9 : K) * c₁)) / ((2 : K) * c₂)), (((-(9 : K) * (v₁ : K) * c₁ * c₁ + (6 : K) * (v₂ : K) * c₁ * c₁ - (3 : K) * c₁ * c₁)) / (c₂))]⟩,
       ⟨2, 0, [((((12 : K) * c₂)) / (((v₁ : K) - (v₂ : K)) * c₁ * c₁ * c₁ * (((9 : K) * s) - (2 : K)))), ((((81 : K) * (v₁ : K) * c₂ * s * s + (108 : K) * (v₁ : K) * c₂ * s - (28 : K) * (v₁ : K) * c₂ - (81 : K) * (v₂ : K) * c₂ * s * s - (36 : K) * (v₂ : K) * c₂ * s + (12 : K) * (v₂ : K) * c₂ + (126 : K) * c₂ * s - (44 : K) * c₂)) / (((v₁ : K) - (v₂ : K)) * c₁ * c₁ * (((9 : K) * s) - (2 : K)) * (((9 : K) * s) - (2 : K))))]⟩,
       ⟨2, -1, [(((72 : K)) / (((v₁ : K) - (v₂ : K)) * s * c₁ * c₁ * c₁ * (((9 : K) * s) - (2 : K)))), ((((486 : K) * (v₁ : K) * s * s + (648 : K) * (v₁ : K) * s - (168 : K) * (v₁ : K) - (486 : K) * (v₂ : K) * s * s - (216 : K) * (v₂ : K) * s + (72 : K) * (v₂ : K) - (1134 : K) * s * s + (1008 : K) * s - (264 : K))) / (((v₁ : K) - (v₂ : K)) * s * c₁ * c₁ * (((9 : K) * s) - (2 : K)) * (((9 : K) * s) - (2 : K))))]⟩,
       ⟨2, -1, [(((-(36 : K))) / (((v₁ : K) - (v₂ : K)) * c₂ * c₁ * c₁ * (((9 : K) * s) - (2 : K)))), (((-(243 : K) * (v₁ : K) * s * s - (324 : K) * (v₁ : K) * s + (84 : K) * (v₁ : K) + (243 : K) * (v₂ : K) * s * s + (108 : K) * (v₂ : K) * s - (36 : K) * (v₂ : K) - (216 : K) * s + (96 : K))) / (((v₁ : K) - (v₂ : K)) * c₁ * c₂ * (((9 : K) * s) - (2 : K)) * (((9 : K) * s) - (2 : K))))]⟩,
       ⟨2, -2, [(((-(36 : K))) / (((v₁ : K) - (v₂ : K)) * c₂ * s * c₁ * c₁ * (((9 : K) * s) - (2 : K)))), (((-(378 : K) * (v₁ : K) * s + (84 : K) * (v₁ : K) + (243 : K) * (v₂ : K) * s * s + (108 : K) * (v₂ : K) * s - (36 : K) * (v₂ : K) + (567 : K) * s * s - (288 : K) * s + (84 : K))) / (((v₁ : K) - (v₂ : K)) * c₁ * c₂ * s * (((9 : K) * s) - (2 : K)) * (((9 : K) * s) - (2 : K))))]⟩,
       ⟨2, 1, [(((c₁ * c₁)) / (c₂ * c₂)), ((((7 : K) * (v₁ : K) * c₁ * c₁ * c₁ - (7 : K) * (v₂ : K) * c₁ * c₁ * c₁)) / ((6 : K) * c₂ * c₂))]⟩,
       ⟨2, -1, [(((-(864 : K) * c₂)) / (((v₁ : K) - (v₂ : K)) * ((v₁ : K) - (v₂ : K)) * s * c₁ * c₁ * c₁ * c₁ * c₁ * (((9 : K) * s) - (2 : K)) * (((9 : K) * s) - (2 : K)))), (((-(5832 : K) * (v₁ : K) * c₂ * s * s - (16848 : K) * (v₁ : K) * c₂ * s + (4032 : K) * (v₁ : K) * c₂ + (11664 : K) * (v₂ : K) * c₂ * s * s + (5184 : K) * (v₂ : K) * c₂ * s - (1728 : K) * (v₂ : K) * c₂ + (5832 : K) * c₂ * s * s - (19440 : K) * c₂ * s + (6336 : K) * c₂)) / (((v₁ : K) - (v₂ : K)) * ((v₁ : K) - (v₂ : K)) * s * c₁ * c₁ * c₁ * c₁ * (((9 : K) * s) - (2 : K)) * (((9 : K) * s) - (2 : K)) * (((9 : K) * s) - (2 : K))))]⟩,
       ⟨2, 0, [(((-(72 : K))) / (((v₁ : K) - (v₂ : K)) * s * c₂ * c₂ * (((9 : K) * s) - (2 : K)))), (((-(1512 : K) * (v₁ : K) * c₁ * s + (336 : K) * (v₁ : K) * c₁ + (486 : K) * (v₂ : K) * c₁ * s * s + (972 : K) * (v₂ : K) * c₁ * s - (240 : K) * (v₂ : K) * c₁ + (486 : K) * c₁ * s * s - (864 : K) * c₁ * s + (264 : K) * c₁)) / (((v₁ : K) - (v₂ : K)) * s * c₂ * c₂ * (((9 : K) * s) - (2 : K)) * (((9 : K) * s) - (2 : K))))]⟩,
       ⟨2, 1, [(((-(12 : K))) / (((v₁ : K) - (v₂ : K)) * c₂ * (((9 : K) * s) - (2 : K)))), (((-(252 : K) * (v₁ : K) * c₁ * s + (56 : K) * (v₁ : K) * c₁ + (81 : K) * (v₂ : K) * c₁ * s * s + (162 : K) * (v₂ : K) * c₁ * s - (40 : K) * (v₂ : K) * c₁ + (81 : K) * c₁ * s * s - (144 : K) * c₁ * s + (44 : K) * c₁)) / (((v₁ : K) - (v₂ : K)) * c₂ * (((9 : K) * s) - (2 : K)) * (((9 : K) * s) - (2 : K))))]⟩,
       ⟨2, 2, [(((24 : K)) / (((v₁ : K) - (v₂ : K)) * c₁ * (((9 : K) * s) - (2 : K)))), ((((162 : K) * (v₁ : K) * s * s + (468 : K) * (v₁ : K) * s - (112 : K) * (v₁ : K) - (162 : K) * (v₂ : K) * s * s - (324 : K) * (v₂ : K) * s + (80 : K) * (v₂ : K) + (252 : K) * s - (88 : K))) / (((v₁ : K) - (v₂ : K)) * (((9 : K) * s) - (2 : K)) * (((9 : K) * s) - (2 : K))))]⟩,
       ⟨2, 1, [(((-(24 : K))) / (((v₁ : K) - (v₂ : K)) * c₁ * s * (((9 : K) * s) - (2 : K)))), (((-(504 : K) * (v₁ : K) * s + (112 : K) * (v₁ : K) + (162 : K) * (v₂ : K) * s * s + (324 : K) * (v₂ : K) * s - (80 : K) * (v₂ : K) - (54 : K) * s * s - (240 : K) * s + (88 : K))) / (((v₁ : K) - (v₂ : K)) * s * (((9 : K) * s) - (2 : K)) * (((9 : K) * s) - (2 : K))))]⟩,
       ⟨2, 0, [(((-(864 : K))) / (((v₁ : K) - (v₂ : K)) * ((v₁ : K) - (v₂ : K)) * c₂ * s * c₁ * c₁ * c₁ * (((9 : K) * s) - (2 : K)) * (((9 : K) * s) - (2 : K)))), (((-(5832 : K) * (v₁ : K) * s * s - (25920 : K) * (v₁ : K) * s + (6048 : K) * (v₁ : K) + (11664 : K) * (v₂ : K) * s * s + (14256 : K) * (v₂ : K) * s - (3744 : K) * (v₂ : K) + (5832 : K) * s * s - (19440 : K) * s + (6336 : K))) / (((v₁ : K) - (v₂ : K)) * ((v₁ : K) - (v₂ : K)) * c₂ * s * c₁ * c₁ * (((9 : K) * s) - (2 : K)) * (((9 : K) * s) - (2 : K)) * (((9 : K) * s) - (2 : K))))]⟩,
       ⟨2, 0, [(((-(12 : K) * c₂)) / (((v₁ : K) - (v₂ : K)) * c₁ * c₁ * (((9 : K) * s) - (2 : K)))), (((-(126 : K) * (v₁ : K) * c₂ * s + (28 : K) * (v₁ : K) * c₂ + (81 : K) * (v₂ : K) * c₂ * s * s + (36 : K) * (v₂ : K) * c₂ * s - (12 : K) * (v₂ : K) * c₂ + (81 : K) * c₂ * s * s - (144 : K) * c₂ * s + (44 : K) * c₂)) / (((v₁ : K) - (v₂ : K)) * c₁ * (((9 : K) * s) - (2 : K)) * (((9 : K) * s) - (2 : K))))]⟩,
       ⟨2, -1, [(((-(72 : K))) / (((v₁ : K) - (v₂ : K)) * s * c₁ * c₁ * (((9 : K) * s) - (2 : K)))), (((-(756 : K) * (v₁ : K) * s + (168 : K) * (v₁ : K) + (486 : K) * (v₂ : K) * s * s + (216 : K) * (v₂ : K) * s - (72 : K) * (v₂ : K) + (486 : K) * s * s - (864 : K) * s + (264 : K))) / (((v₁ : K) - (v₂ : K)) * c₁ * s * (((9 : K) * s) - (2 : K)) * (((9 : K) * s) - (2 : K))))]⟩,
       ⟨2, 1, [(((-(9 : K) * (v₁ : K) * c₁ * c₁ * c₂ * s + (2 : K) * (v₁ : K) * c₁ * c₁ * c₂ + (9 : K) * (v₂ : K) * c₁ * c₁ * c₂ * s - (2 : K) * (v₂ : K) * c₁ * c₁ * c₂)) / ((36 : K))), ((((81 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₂ * s * s + (108 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₂ * s - (28 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₂ - (162 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂ * s * s - (144 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂ * s + (40 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂ - (108 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₂ * s * s + (150 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₂ * s - (44 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₂ + (81 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂ * s * s + (36 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂ * s - (12 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂ + (108 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂ * s * s - (150 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂ * s + (44 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂)) / ((432 : K)))]⟩,
       ⟨2, 3, [(((-(9 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * s * s + (2 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * s + (9 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s * s - (2 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s)) / ((36 : K) * c₂)), (((-(81 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s + (90 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (16 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s - (81 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s + (144 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (44 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s + (81 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s - (90 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s + (16 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s + (81 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s - (144 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s + (44 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s)) / ((432 : K) * c₂))]⟩,
       ⟨2, 0, [(1 : K), (((-(7 : K) * c₁ * s)) / ((4 : K)))]⟩,
       ⟨2, 0, [(1 : K), ((((2 : K) * c₁ * s - c₁)) / ((2 : K)))]⟩,
       ⟨2, 0, [(1 : K), (((-(3 : K) * c₁ * s - (2 : K) * c₁)) / ((3 : K)))]⟩,
       ⟨2, 0, [c₁, (((-(7 : K) * (v₁ : K) * c₁ * c₁ * s)) / ((4 : K)))]⟩,
       ⟨1, 0, [c₂]⟩,
       ⟨1, 0, [(1 : K)]⟩,
       ⟨1, 0, [c₁]⟩,
       ⟨1, 0, [c₂]⟩,
       ⟨2, 0, [(1 : K), ((((2 : K) * (v₁ : K) * c₁ * s - (v₁ : K) * c₁ + (2 : K) * (v₂ : K) * c₁ * s - (v₂ : K) * c₁ + (4 : K) * c₁ * s - (2 : K) * c₁)) / ((2 : K)))]⟩,
       ⟨1, 0, [c₁]⟩,
       ⟨1, 0, [c₂]⟩,
       ⟨2, 0, [(1 : K), (((-(3 : K) * (v₁ : K) * c₁ * s - (2 : K) * (v₁ : K) * c₁ - (3 : K) * (v₂ : K) * c₁ * s - (2 : K) * (v₂ : K) * c₁ - (6 : K) * c₁ * s - (4 : K) * c₁)) / ((3 : K)))]⟩,
       ⟨2, -1, [(((72 : K)) / (((v₁ : K) - (v₂ : K)) * s * c₁ * c₁ * (((9 : K) * s) - (2 : K)))), (((-(648 : K) * (v₁ : K) * s * s + (900 : K) * (v₁ : K) * s - (168 : K) * (v₁ : K) - (486 : K) * (v₂ : K) * s * s - (216 : K) * (v₂ : K) * s + (72 : K) * (v₂ : K) - (1134 : K) * s * s + (1008 : K) * s - (264 : K))) / (((v₁ : K) - (v₂ : K)) * c₁ * s * (((9 : K) * s) - (2 : K)) * (((9 : K) * s) - (2 : K))))]⟩,
       ⟨1, -1, [((((72 : K) * c₂)) / (((v₁ : K) - (v₂ : K)) * s * c₁ * c₁ * c₁ * (((9 : K) * s) - (2 : K))))]⟩,
       ⟨1, -2, [((((5184 : K) * c₂)) / (((v₁ : K) - (v₂ : K)) * ((v₁ : K) - (v₂ : K)) * s * s * c₁ * c₁ * c₁ * c₁ * c₁ * (((9 : K) * s) - (2 : K)) * (((9 : K) * s) - (2 : K))))]⟩,
       ⟨1, -1, [(((-(36 : K))) / (((v₁ : K) - (v₂ : K)) * c₁ * c₂ * (((9 : K) * s) - (2 : K))))]⟩,
       ⟨2, 0, [(1 : K)]⟩,
       ⟨2, 1, [(((c₁ * c₁)) / (c₂ * c₂)), (((-(6 : K) * (v₁ : K) * c₁ * c₁ * c₁ * s + (3 : K) * (v₁ : K) * c₁ * c₁ * c₁ - (6 : K) * (v₂ : K) * c₁ * c₁ * c₁ * s - (11 : K) * (v₂ : K) * c₁ * c₁ * c₁ - (12 : K) * c₁ * c₁ * c₁ * s - (8 : K) * c₁ * c₁ * c₁)) / ((6 : K) * c₂ * c₂))]⟩,
       ⟨1, -1, [(((-(36 : K))) / (((v₁ : K) - (v₂ : K)) * s * c₂ * c₂ * (((9 : K) * s) - (2 : K))))]⟩,
       ⟨2, 1, [(((c₁ * c₁)) / (c₂ * c₂)), ((((7 : K) * (v₁ : K) * c₁ * c₁ * c₁ - (7 : K) * (v₂ : K) * c₁ * c₁ * c₁)) / ((6 : K) * c₂ * c₂))]⟩,
       ⟨1, 0, [(((-(36 : K) * c₁)) / (((v₁ : K) - (v₂ : K)) * c₂ * c₂ * c₂ * (((9 : K) * s) - (2 : K))))]⟩,
       ⟨1, -1, [(((2592 : K)) / (((v₁ : K) - (v₂ : K)) * ((v₁ : K) - (v₂ : K)) * c₁ * s * c₂ * c₂ * c₂ * (((9 : K) * s) - (2 : K)) * (((9 : K) * s) - (2 : K))))]⟩,
       ⟨1, -1, [(((2592 : K)) / (((v₁ : K) - (v₂ : K)) * ((v₁ : K) - (v₂ : K)) * c₁ * s * c₂ * c₂ * c₂ * (((9 : K) * s) - (2 : K)) * (((9 : K) * s) - (2 : K))))]⟩,
       ⟨1, -1, [(((2592 : K)) / (((v₁ : K) - (v₂ : K)) * ((v₁ : K) - (v₂ : K)) * c₁ * s * c₂ * c₂ * c₂ * (((9 : K) * s) - (2 : K)) * (((9 : K) * s) - (2 : K))))]⟩,
       ⟨1, 1, [((((72 : K) * (v₁ : K) * c₁ * s + (12 : K) * (v₁ : K) * c₁ + (144 : K) * (v₂ : K) * c₁ * s + (12 : K) * (v₂ : K) * c₁ + (216 : K) * c₁ * s + (24 : K) * c₁)) / (((v₁ : K) - (v₂ : K)) * s * c₂ * c₂ * (((9 : K) * s) - (2 : K))))]⟩,
       ⟨1, 1, [((((72 : K) * (v₁ : K) * c₁ * s + (12 : K) * (v₁ : K) * c₁ + (144 : K) * (v₂ : K) * c₁ * s + (12 : K) * (v₂ : K) * c₁ + (216 : K) * c₁ * s + (24 : K) * c₁)) / (((v₁ : K) - (v₂ : K)) * s * c₂ * c₂ * (((9 : K) * s) - (2 : K))))]⟩,
       ⟨1, 0, [(-(1 : K))]⟩,
       ⟨1, 0, [(-(1 : K))]⟩,
       ⟨1, 2, [(((-(54 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₂ * s * s + (3 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₂ * s + (2 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₂ - (54 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₂ * s * s + (12 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₂ * s - (162 : K) * (v₁ : K) * c₁ * c₁ * c₂ * s * s + (18 : K) * (v₁ : K) * c₁ * c₁ * c₂ * s + (4 : K) * (v₁ : K) * c₁ * c₁ * c₂ + (108 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₂ * s * s - (15 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₂ * s - (2 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₂ + (162 : K) * (v₂ : K) * c₁ * c₁ * c₂ * s * s - (18 : K) * (v₂ : K) * c₁ * c₁ * c₂ * s - (4 : K) * (v₂ : K) * c₁ * c₁ * c₂)) / ((216 : K)))]⟩,
       ⟨1, 0, [(-(1 : K))]⟩,
       ⟨1, 0, [(-(1 : K))]⟩,
       ⟨1, -2, [(((-(216 : K))) / (((v₁ : K) - (v₂ : K)) * c₂ * c₁ * c₁ * (((6 : K) * s * (v₁ : K)) + ((12 : K) * s * (v₂ : K)) + ((18 : K) * s) + (v₁ : K) + (v₂ : K) + (2 : K)) * (((9 : K) * s) - (2 : K))))]⟩,
       ⟨⟨1, 0, [(((-(12 : K) * c₂)) / (((v₁ : K) - (v₂ : K)) * c₁ * c₁ * c₁ * (((9 : K) * s) - (2 : K))))]⟩, ⟨1, 0, [((((12 : K) * c₂)) / (((v₁ : K) - (v₂ : K)) * c₁ * c₁ * (((9 : K) * s) - (2 : K))))]⟩, ⟨1, -1, [(((-(72 : K))) / (((v₁ : K) - (v₂ : K)) * s * c₁ * c₁ * c₁ * (((9 : K) * s) - (2 : K))))]⟩, ⟨1, -1, [(((72 : K)) / (((v₁ : K) - (v₂ : K)) * s * c₁ * c₁ * (((9 : K) * s) - (2 : K))))]⟩⟩,
       ⟨⟨1, 0, [(-(1 : K))]⟩, ⟨1, -1, [(((-(6 : K))) / ((((6 : K) * s * (v₁ : K)) + ((12 : K) * s * (v₂ : K)) + ((18 : K) * s) + (v₁ : K) + (v₂ : K) + (2 : K))))]⟩, ⟨1, -1, [(((-(36 : K))) / (((v₁ : K) - (v₂ : K)) * c₂ * c₁ * c₁ * (((9 : K) * s) - (2 : K))))]⟩, ⟨1, -2, [(((-(216 : K))) / (((v₁ : K) - (v₂ : K)) * c₂ * c₁ * c₁ * (((6 : K) * s * (v₁ : K)) + ((12 : K) * s * (v₂ : K)) + ((18 : K) * s) + (v₁ : K) + (v₂ : K) + (2 : K)) * (((9 : K) * s) - (2 : K))))]⟩⟩,
       ⟨⟨1, 0, [(-(1 : K))]⟩, ⟨1, 3, [((((9 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * s * s - (2 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * s - (9 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s * s + (2 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s)) / ((36 : K) * c₂))]⟩, ⟨1, 0, [((((6 : K) * (v₁ : K) * s + (v₁ : K) + (12 : K) * (v₂ : K) * s + (v₂ : K) + (18 : K) * s + (2 : K))) / ((6 : K) * s))]⟩, ⟨1, 3, [(((-(54 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * s * s + (3 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * s + (2 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ - (54 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s * s + (12 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s - (162 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * s * s + (18 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * s + (4 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ + (108 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s * s - (15 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s - (2 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (162 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s * s - (18 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s - (4 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁)) / ((216 : K) * c₂))]⟩⟩⟩ := by
  dsimp (config := { zeta := true, beta := true, iota := true, proj := true }) only [B1StepStgCond]
  try generalize h__d5 : (((3 : K) * c₁ * c₂ * s * ((v₁ : K) * (v₁ : K))) + ((6 : K) * c₁ * c₂ * s * (v₁ : K) * (v₂ : K)) + ((12 : K) * c₁ * c₂ * s * (v₁ : K)) + ((6 : K) * c₁ * c₂ * s * (v₂ : K)) + ((9 : K) * c₁ * c₂ * s) - (2 : K)) = d__5 at *
  try generalize h__d8 : ((c₁ * c₂ * s * ((v₁ : K) * (v₁ : K))) + ((2 : K) * c₁ * c₂ * s * (v₁ : K) * (v₂ : K)) + ((4 : K) * c₁ * c₂ * s * (v₁ : K)) + ((2 : K) * c₁ * c₂ * s * (v₂ : K)) + ((3 : K) * c₁ * c₂ * s) + (1 : K)) = d__8 at *
  try generalize h__d9 : ((c₁ * c₂ * s * ((v₁ : K) * (v₁ : K))) + ((2 : K) * c₁ * c₂ * s * (v₁ : K) * (v₂ : K)) + ((4 : K) * c₁ * c₂ * s * (v₁ : K)) + ((2 : K) * c₁ * c₂ * s * (v₂ : K)) + ((3 : K) * c₁ * c₂ * s) - (1 : K)) = d__9 at *
  try generalize h__d6 : (((6 : K) * s * (v₁ : K)) + ((12 : K) * s * (v₂ : K)) + ((18 : K) * s) + (v₁ : K) + (v₂ : K) + (2 : K)) = d__6 at *
  try generalize h__d2 : ((v₁ : K) + ((2 : K) * (v₂ : K)) + (3 : K)) = d__2 at *
  try generalize h__d4 : ((v₁ : K) + (v₂ : K) + (2 : K)) = d__4 at *
  try generalize h__d7 : (((9 : K) * s) - (2 : K)) = d__7 at *
  try generalize h__d3 : ((v₁ : K) - (v₂ : K)) = d__3 at *
  try generalize h__d1 : ((v₁ : K) + (1 : K)) = d__1 at *
  refine ⟨⟨by omega, by omega, by omega, by omega, by omega, by omega,
      by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
      by omega, by omega, by omega, by omega⟩,
     ⟨by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero ((by norm_num : (72 : K) ≠ 0)) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hv_nz3) hs) hc1) hc1) hc1) hs_nz3))⟩, by b1_jp,
      (by b1_om), by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero ((by norm_num : (-36 : K) ≠ 0)) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hv_nz3) hc2) hs) hc1) hc1) hs_nz3))⟩, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero ((by norm_num : (-24 : K) ≠ 0)) (mul_ne_zero (mul_ne_zero (mul_ne_zero (hv_nz3) hc1) hs) hs_nz3))⟩, by b1_jp,
      (by b1_om), by b1_jp⟩,
     ⟨⟨by b1_om, by b1_nz_goal (div_ne_zero ((by norm_num : (-864 : K) ≠ 0)) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hv_nz3) hv_nz3) hc2) hs) hc1) hc1) hc1) hs_nz3) hs_nz3)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero ((by norm_num : (-864 : K) ≠ 0)) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hv_nz3) hv_nz3) hc2) hs) hc1) hc1) hc1) hs_nz3) hs_nz3)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero ((by norm_num : (-864 : K) ≠ 0)) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hv_nz3) hv_nz3) hc2) hs) hc1) hc1) hc1) hs_nz3) hs_nz3)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero ((by norm_num : (-864 : K) ≠ 0)) hc2) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hv_nz3) hv_nz3) hs) hc1) hc1) hc1) hc1) hc1) hs_nz3) hs_nz3)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero ((by norm_num : (-864 : K) ≠ 0)) hc2) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hv_nz3) hv_nz3) hs) hc1) hc1) hc1) hc1) hc1) hs_nz3) hs_nz3)), by b1_om, by b1_om, by b1_eq⟩,
      by b1_jp,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (hc1) hc1) (mul_ne_zero (hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩⟩,
     ⟨by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev⟩,
     ⟨by b1_jp, (by b1_om), by b1_jp, by b1_jp,
      by b1_jp, (by b1_om), by b1_jp,
      by b1_jp, by b1_jp, (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_zto, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (12 : K) ≠ 0)) hc1) hs_nz2) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hv_nz3) hs) hc2) hc2) hs_nz3))⟩, by b1_jp,
      (by b1_om), by b1_jp⟩,
     ⟨⟨by b1_om, by b1_nz_goal (div_ne_zero ((by norm_num : (-2592 : K) ≠ 0)) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hv_nz3) hv_nz3) hc1) hs) hc2) hc2) hc2) hs_nz3) hs_nz3)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero ((by norm_num : (-2592 : K) ≠ 0)) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hv_nz3) hv_nz3) hc1) hs) hc2) hc2) hc2) hs_nz3) hs_nz3)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero ((by norm_num : (-2592 : K) ≠ 0)) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hv_nz3) hv_nz3) hc1) hs) hc2) hc2) hc2) hs_nz3) hs_nz3)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (by norm_num : (-1 : K) ≠ 0), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (by norm_num : (-1 : K) ≠ 0), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-1 : K) ≠ 0)) hv_nz3) hc2) hc1) hc1) hs_nz2) hs_nz3) ((by norm_num : (216 : K) ≠ 0))), by b1_om, by b1_om, by b1_eq⟩,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp⟩⟩

set_option maxHeartbeats 1600000 in
theorem classB1_c1b_Bp_eq1_norm {K : Type u} [Field K] [CharZero K]
    {F₀ F₁ F₂ F₃ : RatFunc K} {v₁ v₂ v₃ : ℤ} {c₁ c₂ : K}
    (hc1 : c₁ ≠ 0) (hc2 : c₂ ≠ 0)
    (hF₀ : HasOrdVal F₀ 0 1) (hF₁ : HasOrdVal F₁ v₁ c₁)
    (hF₂ : HasOrdVal F₂ v₂ c₂) (hF₃ : HasOrdVal F₃ v₃ 1)
    (hv2 : 0 ≤ v₂) (hv3 : v₃ = v₁ + v₂ + 2) (hneq : v₁ ≠ v₂) (hd1 : v₁ ≠ -1) (hd2 : v₁ + v₂ + 2 ≠ 0) (hd3 : v₁ + 2 * v₂ + 3 ≠ 0) :
    B1NormGoal F₀ F₁ F₂ F₃ := by
  rw [hv3] at hF₃
  have hv_nz1 : ((v₁ : K) + (1 : K)) ≠ 0 := by
    have heq : ((v₁ : K) + (1 : K)) = (((v₁ + (1 : ℤ)) : ℤ) : K) := by push_cast; ring
    rw [heq]; exact Int.cast_ne_zero.mpr (by omega)
  have hv_nz2 : ((v₁ : K) + ((2 : K) * (v₂ : K)) + (3 : K)) ≠ 0 := by
    have heq : ((v₁ : K) + ((2 : K) * (v₂ : K)) + (3 : K)) = (((v₁ + ((2 : ℤ) * v₂) + (3 : ℤ)) : ℤ) : K) := by push_cast; ring
    rw [heq]; exact Int.cast_ne_zero.mpr (by omega)
  have hv_nz3 : ((v₁ : K) - (v₂ : K)) ≠ 0 := by
    have heq : ((v₁ : K) - (v₂ : K)) = (((v₁ - v₂) : ℤ) : K) := by push_cast; ring
    rw [heq]; exact Int.cast_ne_zero.mpr (by omega)
  have hv_nz4 : ((v₁ : K) + (v₂ : K) + (2 : K)) ≠ 0 := by
    have heq : ((v₁ : K) + (v₂ : K) + (2 : K)) = (((v₁ + v₂ + (2 : ℤ)) : ℤ) : K) := by push_cast; ring
    rw [heq]; exact Int.cast_ne_zero.mpr (by omega)
  let sP0 : Polynomial K := polyOfList [(-2 : K), (((3 : K) * c₁ * c₂ * ((v₁ : K) * (v₁ : K))) + ((6 : K) * c₁ * c₂ * (v₁ : K) * (v₂ : K)) + ((12 : K) * c₁ * c₂ * (v₁ : K)) + ((6 : K) * c₁ * c₂ * (v₂ : K)) + ((9 : K) * c₁ * c₂))]
  let sP1 : Polynomial K := polyOfList [((v₁ : K) + (v₂ : K) + (2 : K)), (((6 : K) * (v₁ : K)) + ((12 : K) * (v₂ : K)) + (18 : K))]
  let sP2 : Polynomial K := polyOfList [(-2 : K), (9 : K)]
  let sP3 : Polynomial K := polyOfList [(1 : K), ((c₁ * c₂ * ((v₁ : K) * (v₁ : K))) + ((2 : K) * c₁ * c₂ * (v₁ : K) * (v₂ : K)) + ((4 : K) * c₁ * c₂ * (v₁ : K)) + ((2 : K) * c₁ * c₂ * (v₂ : K)) + ((3 : K) * c₁ * c₂))]
  let sP4 : Polynomial K := polyOfList [(-1 : K), ((c₁ * c₂ * ((v₁ : K) * (v₁ : K))) + ((2 : K) * c₁ * c₂ * (v₁ : K) * (v₂ : K)) + ((4 : K) * c₁ * c₂ * (v₁ : K)) + ((2 : K) * c₁ * c₂ * (v₂ : K)) + ((3 : K) * c₁ * c₂))]
  obtain ⟨s, hs, hs_all⟩ := exists_ne_zero_eval_ne_zero [sP0, sP1, sP2, sP3, sP4] (by
    intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl
    · exact poly_ne_zero_of_coeff 0 (by rw [polyOfList_coeff]; dsimp [listCoeff, List.getD]; exact (by norm_num : (-2 : K) ≠ 0))
    · exact poly_ne_zero_of_coeff 0 (by rw [polyOfList_coeff]; dsimp [listCoeff, List.getD]; exact hv_nz4)
    · exact poly_ne_zero_of_coeff 0 (by rw [polyOfList_coeff]; dsimp [listCoeff, List.getD]; exact (by norm_num : (-2 : K) ≠ 0))
    · exact poly_ne_zero_of_coeff 0 (by rw [polyOfList_coeff]; dsimp [listCoeff, List.getD]; exact (by norm_num : (1 : K) ≠ 0))
    · exact poly_ne_zero_of_coeff 0 (by rw [polyOfList_coeff]; dsimp [listCoeff, List.getD]; exact (by norm_num : (-1 : K) ≠ 0))
  )
  have hs_nz1 : (((3 : K) * c₁ * c₂ * s * ((v₁ : K) * (v₁ : K))) + ((6 : K) * c₁ * c₂ * s * (v₁ : K) * (v₂ : K)) + ((12 : K) * c₁ * c₂ * s * (v₁ : K)) + ((6 : K) * c₁ * c₂ * s * (v₂ : K)) + ((9 : K) * c₁ * c₂ * s) - (2 : K)) ≠ 0 := by
    have hev := hs_all sP0 (by simp)
    convert hev using 1; simp only [sP0, polyOfList, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_zero]; ring
  have hs_nz2 : (((6 : K) * s * (v₁ : K)) + ((12 : K) * s * (v₂ : K)) + ((18 : K) * s) + (v₁ : K) + (v₂ : K) + (2 : K)) ≠ 0 := by
    have hev := hs_all sP1 (by simp)
    convert hev using 1; simp only [sP1, polyOfList, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_zero]; ring
  have hs_nz3 : (((9 : K) * s) - (2 : K)) ≠ 0 := by
    have hev := hs_all sP2 (by simp)
    convert hev using 1; simp only [sP2, polyOfList, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_zero]; ring
  have hs_nz4 : ((c₁ * c₂ * s * ((v₁ : K) * (v₁ : K))) + ((2 : K) * c₁ * c₂ * s * (v₁ : K) * (v₂ : K)) + ((4 : K) * c₁ * c₂ * s * (v₁ : K)) + ((2 : K) * c₁ * c₂ * s * (v₂ : K)) + ((3 : K) * c₁ * c₂ * s) + (1 : K)) ≠ 0 := by
    have hev := hs_all sP3 (by simp)
    convert hev using 1; simp only [sP3, polyOfList, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_zero]; ring
  have hs_nz5 : ((c₁ * c₂ * s * ((v₁ : K) * (v₁ : K))) + ((2 : K) * c₁ * c₂ * s * (v₁ : K) * (v₂ : K)) + ((4 : K) * c₁ * c₂ * s * (v₁ : K)) + ((2 : K) * c₁ * c₂ * s * (v₂ : K)) + ((3 : K) * c₁ * c₂ * s) - (1 : K)) ≠ 0 := by
    have hev := hs_all sP4 (by simp)
    convert hev using 1; simp only [sP4, polyOfList, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_zero]; ring
  have hcM0 := c1b_Bp_eq1_M0_cond v₁ v₂ v₃ hc1 hc2 hs hv2 hv3 hneq hd1 hd2 hd3 hv_nz1 hv_nz2 hv_nz3 hv_nz4 hs_nz1 hs_nz2 hs_nz3 hs_nz4 hs_nz5
  have hM0 := mkB1CurveBlockD_xtK hF₀ hF₁ hF₂ hF₃ 4 (by b1_om) (-v₂) (-v₁ - 1) 1 (by b1_om) 0 1
    (C_k := (((1 : K)) / (c₂))) (A_k := s) (div_ne_zero ((by norm_num : (1 : K) ≠ 0)) (hc2)) hs (.XE (.TE 0)) (.XL) hcM0.1 hcM0.2.1
    (v₁ - v₂) 0 _ _ (by b1_om) (by b1_om) hcM0.2.2.1 hcM0.2.2.2
  have hcM1 := c1b_Bp_eq1_M1_cond v₁ v₂ v₃ hc1 hc2 hs hv2 hv3 hneq hd1 hd2 hd3 hv_nz1 hv_nz2 hv_nz3 hv_nz4 hs_nz1 hs_nz2 hs_nz3 hs_nz4 hs_nz5
  have hM1 := mkB1CurveBlockD_xtK hF₀ hF₁ hF₂ hF₃ 4 (by b1_om) (-v₂) (-v₁ - 1) 1 (by b1_om) 0 1
    (C_k := (((2 : K)) / (c₂))) (A_k := (1 : K)) (div_ne_zero ((by norm_num : (2 : K) ≠ 0)) (hc2)) (by norm_num : (1 : K) ≠ 0) (.XE (.TE 0)) (.XL) hcM1.1 hcM1.2.1
    (v₁ - v₂) 0 _ _ (by b1_om) (by b1_om) hcM1.2.2.1 hcM1.2.2.2
  have hcM2 := c1b_Bp_eq1_M2_cond v₁ v₂ v₃ hc1 hc2 hs hv2 hv3 hneq hd1 hd2 hd3 hv_nz1 hv_nz2 hv_nz3 hv_nz4 hs_nz1 hs_nz2 hs_nz3 hs_nz4 hs_nz5
  have hM2 := mkB1CurveBlockD_xtK hF₀ hF₁ hF₂ hF₃ 4 (by b1_om) (-v₂) (-v₁ - 1) 1 (by b1_om) 0 1
    (C_k := (((1 : K)) / (c₂))) (A_k := (2 : K)) (div_ne_zero ((by norm_num : (1 : K) ≠ 0)) (hc2)) (by norm_num : (2 : K) ≠ 0) (.XE (.TE 0)) (.XL) hcM2.1 hcM2.2.1
    (v₁ - v₂) 0 _ _ (by b1_om) (by b1_om) hcM2.2.2.1 hcM2.2.2.2
  have hcM3 := c1b_Bp_eq1_M3_cond v₁ v₂ v₃ hc1 hc2 hs hv2 hv3 hneq hd1 hd2 hd3 hv_nz1 hv_nz2 hv_nz3 hv_nz4 hs_nz1 hs_nz2 hs_nz3 hs_nz4 hs_nz5
  have hM3 := mkB1CurveBlockD_xtK hF₀ hF₁ hF₂ hF₃ 4 (by b1_om) (-v₂) (-v₁ - 1) 1 (by b1_om) 0 1
    (C_k := (((3 : K)) / (c₂))) (A_k := (1 : K)) (div_ne_zero ((by norm_num : (3 : K) ≠ 0)) (hc2)) (by norm_num : (1 : K) ≠ 0) (.XE (.TE 0)) (.XL) hcM3.1 hcM3.2.1
    (v₁ - v₂) 0 _ _ (by b1_om) (by b1_om) hcM3.2.2.1 hcM3.2.2.2
  have hcM4 := c1b_Bp_eq1_M4_cond v₁ v₂ v₃ hc1 hc2 hs hv2 hv3 hneq hd1 hd2 hd3 hv_nz1 hv_nz2 hv_nz3 hv_nz4 hs_nz1 hs_nz2 hs_nz3 hs_nz4 hs_nz5
  have hM4 := mkB1CurveBlockD_xtK hF₀ hF₁ hF₂ hF₃ 4 (by b1_om) (-v₂) (-v₁ - 1) 1 (by b1_om) 0 1
    (C_k := (((1 : K)) / (c₂))) (A_k := (3 : K)) (div_ne_zero ((by norm_num : (1 : K) ≠ 0)) (hc2)) (by norm_num : (3 : K) ≠ 0) (.XE (.TE 0)) (.XL) hcM4.1 hcM4.2.1
    (v₁ - v₂) 0 _ _ (by b1_om) (by b1_om) hcM4.2.2.1 hcM4.2.2.2
  have hcM5 := c1b_Bp_eq1_M5_cond v₁ v₂ v₃ hc1 hc2 hs hv2 hv3 hneq hd1 hd2 hd3 hv_nz1 hv_nz2 hv_nz3 hv_nz4 hs_nz1 hs_nz2 hs_nz3 hs_nz4 hs_nz5
  have hM5 := mkB1CurveBlockD_xtK hF₀ hF₁ hF₂ hF₃ 4 (by b1_om) (-v₂) (-v₁ - 1) 1 (by b1_om) 0 1
    (C_k := (((2 : K)) / (c₂))) (A_k := (3 : K)) (div_ne_zero ((by norm_num : (2 : K) ≠ 0)) (hc2)) (by norm_num : (3 : K) ≠ 0) (.XE (.TE 0)) (.XL) hcM5.1 hcM5.2.1
    (v₁ - v₂) 0 _ _ (by b1_om) (by b1_om) hcM5.2.2.1 hcM5.2.2.2
  have hL0 := b1_step_ord_xt_staged hF₀ hF₁ hF₂ hF₃ hM0.2.2 hM1.2.2 hM2.2.2 _ _ _ _ _ (c1b_Bp_eq1_L0_cond v₁ v₂ v₃ hc1 hc2 hs hv2 hv3 hneq hd1 hd2 hd3 hv_nz1 hv_nz2 hv_nz3 hv_nz4 hs_nz1 hs_nz2 hs_nz3 hs_nz4 hs_nz5)
  have hL1 := b1_step_ord_xt_staged hF₀ hF₁ hF₂ hF₃ hL0.2.1 hM3.2.2 hM4.2.2 _ _ _ _ _ (c1b_Bp_eq1_L1_cond v₁ v₂ v₃ hc1 hc2 hs hv2 hv3 hneq hd1 hd2 hd3 hv_nz1 hv_nz2 hv_nz3 hv_nz4 hs_nz1 hs_nz2 hs_nz3 hs_nz4 hs_nz5)
  have hL2 := b1_step_ord_xt_staged hF₀ hF₁ hF₂ hF₃ hL0.2.2.1 hL1.2.2.1 hM5.2.2 _ _ _ _ _ (c1b_Bp_eq1_L2_cond v₁ v₂ v₃ hc1 hc2 hs hv2 hv3 hneq hd1 hd2 hd3 hv_nz1 hv_nz2 hv_nz3 hv_nz4 hs_nz1 hs_nz2 hs_nz3 hs_nz4 hs_nz5)
  have hL3 := b1_step_ord_xt_staged hF₀ hF₁ hF₂ hF₃ hL0.2.2.2 hL1.2.2.2 hL2.2.2.2 _ _ _ _ _ (c1b_Bp_eq1_L3_cond v₁ v₂ v₃ hc1 hc2 hs hv2 hv3 hneq hd1 hd2 hd3 hv_nz1 hv_nz2 hv_nz3 hv_nz4 hs_nz1 hs_nz2 hs_nz3 hs_nz4 hs_nz5)
  have hR0 := b1_step_ord_xt_staged hF₀ hF₁ hF₂ hF₃ hM2.2.2 hM4.2.2 hM5.2.2 _ _ _ _ _ (c1b_Bp_eq1_R0_cond v₁ v₂ v₃ hc1 hc2 hs hv2 hv3 hneq hd1 hd2 hd3 hv_nz1 hv_nz2 hv_nz3 hv_nz4 hs_nz1 hs_nz2 hs_nz3 hs_nz4 hs_nz5)
  have hR1 := b1_step_ord_xt_staged hF₀ hF₁ hF₂ hF₃ hM1.2.2 hM3.2.2 hR0.2.2.2 _ _ _ _ _ (c1b_Bp_eq1_R1_cond v₁ v₂ v₃ hc1 hc2 hs hv2 hv3 hneq hd1 hd2 hd3 hv_nz1 hv_nz2 hv_nz3 hv_nz4 hs_nz1 hs_nz2 hs_nz3 hs_nz4 hs_nz5)
  have hR2 := b1_step_ord_xt_staged hF₀ hF₁ hF₂ hF₃ hM0.2.2 hR1.2.2.1 hR0.2.2.1 _ _ _ _ _ (c1b_Bp_eq1_R2_cond v₁ v₂ v₃ hc1 hc2 hs hv2 hv3 hneq hd1 hd2 hd3 hv_nz1 hv_nz2 hv_nz3 hv_nz4 hs_nz1 hs_nz2 hs_nz3 hs_nz4 hs_nz5)
  have hR3 := b1_step_ord_xt_staged hF₀ hF₁ hF₂ hF₃ hR2.2.1 hR1.2.1 hR0.2.1 _ _ _ _ _ (c1b_Bp_eq1_R3_cond v₁ v₂ v₃ hc1 hc2 hs hv2 hv3 hneq hd1 hd2 hd3 hv_nz1 hv_nz2 hv_nz3 hv_nz4 hs_nz1 hs_nz2 hs_nz3 hs_nz4 hs_nz5)
  refine finish_xt_chamber ⟨hM0.1, hM0.2.1⟩ ⟨hM1.1, hM1.2.1⟩ ⟨hM2.1, hM2.2.1⟩
    ⟨hM3.1, hM3.2.1⟩ ⟨hM4.1, hM4.2.1⟩ ⟨hM5.1, hM5.2.1⟩
    hL0.1 hL1.1 hL2.1 hL3.1 hR0.1 hR1.1 hR2.1 hR3.1 1 1 0 ?_
  simp only [leftPath, rightPath, step₁₂₃, step₁₂₄, step₁₃₄, step₂₃₄, onTriple, readTriple,
    Function.update_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Fin.isValue, Fin.reduceEq, ↓reduceIte]
  exact pgl2_of_ord_neK hL2.2.1 hR3.2.2.1 1 0 (by dsimp; omega)

end IntegrableSystems.Simplex.ThreeFold.ClassB1GenD3a
