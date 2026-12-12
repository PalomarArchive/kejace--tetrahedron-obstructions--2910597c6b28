module

public import IntegrableSystems.Simplex.ThreeFold.ClassB1Staged

@[expose] public section

namespace IntegrableSystems.Simplex.ThreeFold.ClassB1GenDH6a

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
private theorem cHD3_Bp_eq2_M0_cond {K : Type u} [Field K] [CharZero K]
    (v₁ v₂ v₃ : ℤ) {c₁ c₂ s : K}
    (hc1 : c₁ ≠ 0) (hc2 : c₂ ≠ 0) (hs : s ≠ 0)
    (hv1 : v₁ = -4 * v₂ - 5)
    (hv2 : 0 ≤ v₂)
    (hv3 : v₃ = -2 * v₂ - 2)
    (hv_nz1 : ((v₂ : K) + (1 : K)) ≠ 0)
    (hs_nz1 : (((11 : K) * c₁ * (c₂ * c₂) * (s * s) * ((v₂ : K) * (v₂ : K))) + ((22 : K) * c₁ * (c₂ * c₂) * (s * s) * (v₂ : K)) + ((11 : K) * c₁ * (c₂ * c₂) * (s * s)) + (1 : K)) ≠ 0)
    (hs_nz2 : (((33 : K) * c₁ * (c₂ * c₂) * (s * s) * ((v₂ : K) * (v₂ : K))) + ((66 : K) * c₁ * (c₂ * c₂) * (s * s) * (v₂ : K)) + ((33 : K) * c₁ * (c₂ * c₂) * (s * s)) - (2 : K)) ≠ 0)
    (hs_nz3 : (((44 : K) * c₁ * (c₂ * c₂) * (s * s) * ((v₂ : K) * (v₂ : K))) + ((88 : K) * c₁ * (c₂ * c₂) * (s * s) * (v₂ : K)) + ((44 : K) * c₁ * (c₂ * c₂) * (s * s)) + (1 : K)) ≠ 0)
    (hs_nz4 : (((66 : K) * c₁ * (c₂ * c₂) * (s * s) * ((v₂ : K) * (v₂ : K))) + ((132 : K) * c₁ * (c₂ * c₂) * (s * s) * (v₂ : K)) + ((66 : K) * c₁ * (c₂ * c₂) * (s * s)) - (1 : K)) ≠ 0)
    (hs_nz5 : (((9 : K) * s) - (2 : K)) ≠ 0) :
    XTCondQ (.XE (.TE 0)) 0 ((v₂) * 1 + (-v₂)) ⟨5, 0, [1]⟩ ⟨5, 0, [c₂ * ((((1 : K)) / (c₂)))]⟩ ∧
    XTCondQ (.XL) (match (.XE (.TE 0) : XTMode) with | .XL => 0 | .XR => (v₂) * 1 + (-v₂) | .XE _ => 0) ((-2 * v₂ - 2) * 1 + (-v₁ - 1))
      (xtAddJ (.XE (.TE 0)) ⟨5, 0, [1]⟩ ⟨5, 0, [c₂ * ((((1 : K)) / (c₂)))]⟩) ⟨5, 1, [s]⟩ ∧
    JPDivOK ⟨5, 0, [-((c₁) * ((((1 : K)) / (c₂))))]⟩ (xtAddJ (.XL) (xtAddJ (.XE (.TE 0)) ⟨5, 0, [1]⟩ ⟨5, 0, [c₂ * ((((1 : K)) / (c₂)))]⟩) ⟨5, 1, [s]⟩) ⟨4, 0, [(((-c₁)) / ((2 : K) * c₂))]⟩ ∧
    JPDivOK (jpMul ⟨5, 1, [s]⟩ ⟨4, 0, [(((-c₁)) / ((2 : K) * c₂))]⟩) ⟨5, 0, [(((1 : K)) / (c₂))]⟩ ⟨3, 1, [(((-c₁ * s)) / ((2 : K)))]⟩ := by
  try generalize h__d5 : (((66 : K) * c₁ * (c₂ * c₂) * (s * s) * ((v₂ : K) * (v₂ : K))) + ((132 : K) * c₁ * (c₂ * c₂) * (s * s) * (v₂ : K)) + ((66 : K) * c₁ * (c₂ * c₂) * (s * s)) - (1 : K)) = d__5 at *
  try generalize h__d2 : (((11 : K) * c₁ * (c₂ * c₂) * (s * s) * ((v₂ : K) * (v₂ : K))) + ((22 : K) * c₁ * (c₂ * c₂) * (s * s) * (v₂ : K)) + ((11 : K) * c₁ * (c₂ * c₂) * (s * s)) + (1 : K)) = d__2 at *
  try generalize h__d3 : (((33 : K) * c₁ * (c₂ * c₂) * (s * s) * ((v₂ : K) * (v₂ : K))) + ((66 : K) * c₁ * (c₂ * c₂) * (s * s) * (v₂ : K)) + ((33 : K) * c₁ * (c₂ * c₂) * (s * s)) - (2 : K)) = d__3 at *
  try generalize h__d4 : (((44 : K) * c₁ * (c₂ * c₂) * (s * s) * ((v₂ : K) * (v₂ : K))) + ((88 : K) * c₁ * (c₂ * c₂) * (s * s) * (v₂ : K)) + ((44 : K) * c₁ * (c₂ * c₂) * (s * s)) + (1 : K)) = d__4 at *
  try generalize h__d6 : (((9 : K) * s) - (2 : K)) = d__6 at *
  try generalize h__d1 : ((v₂ : K) + (1 : K)) = d__1 at *
  refine ⟨⟨by b1_om, by b1_om, by b1_om, by b1_zto, by b1_nz_goal (by norm_num : (2 : K) ≠ 0)⟩, (by b1_om),
    ⟨by b1_om, by b1_nz_goal (by norm_num : (2 : K) ≠ 0), by b1_om, by b1_om, by b1_eq⟩,
    ⟨by b1_om, by b1_nz_goal (div_ne_zero ((by norm_num : (1 : K) ≠ 0)) (hc2)), by b1_om, by b1_om, by b1_eq⟩⟩

set_option linter.unusedVariables false in
private theorem cHD3_Bp_eq2_M1_cond {K : Type u} [Field K] [CharZero K]
    (v₁ v₂ v₃ : ℤ) {c₁ c₂ s : K}
    (hc1 : c₁ ≠ 0) (hc2 : c₂ ≠ 0) (hs : s ≠ 0)
    (hv1 : v₁ = -4 * v₂ - 5)
    (hv2 : 0 ≤ v₂)
    (hv3 : v₃ = -2 * v₂ - 2)
    (hv_nz1 : ((v₂ : K) + (1 : K)) ≠ 0)
    (hs_nz1 : (((11 : K) * c₁ * (c₂ * c₂) * (s * s) * ((v₂ : K) * (v₂ : K))) + ((22 : K) * c₁ * (c₂ * c₂) * (s * s) * (v₂ : K)) + ((11 : K) * c₁ * (c₂ * c₂) * (s * s)) + (1 : K)) ≠ 0)
    (hs_nz2 : (((33 : K) * c₁ * (c₂ * c₂) * (s * s) * ((v₂ : K) * (v₂ : K))) + ((66 : K) * c₁ * (c₂ * c₂) * (s * s) * (v₂ : K)) + ((33 : K) * c₁ * (c₂ * c₂) * (s * s)) - (2 : K)) ≠ 0)
    (hs_nz3 : (((44 : K) * c₁ * (c₂ * c₂) * (s * s) * ((v₂ : K) * (v₂ : K))) + ((88 : K) * c₁ * (c₂ * c₂) * (s * s) * (v₂ : K)) + ((44 : K) * c₁ * (c₂ * c₂) * (s * s)) + (1 : K)) ≠ 0)
    (hs_nz4 : (((66 : K) * c₁ * (c₂ * c₂) * (s * s) * ((v₂ : K) * (v₂ : K))) + ((132 : K) * c₁ * (c₂ * c₂) * (s * s) * (v₂ : K)) + ((66 : K) * c₁ * (c₂ * c₂) * (s * s)) - (1 : K)) ≠ 0)
    (hs_nz5 : (((9 : K) * s) - (2 : K)) ≠ 0) :
    XTCondQ (.XE (.TE 0)) 0 ((v₂) * 1 + (-v₂)) ⟨5, 0, [1]⟩ ⟨5, 0, [c₂ * ((((2 : K)) / (c₂)))]⟩ ∧
    XTCondQ (.XL) (match (.XE (.TE 0) : XTMode) with | .XL => 0 | .XR => (v₂) * 1 + (-v₂) | .XE _ => 0) ((-2 * v₂ - 2) * 1 + (-v₁ - 1))
      (xtAddJ (.XE (.TE 0)) ⟨5, 0, [1]⟩ ⟨5, 0, [c₂ * ((((2 : K)) / (c₂)))]⟩) ⟨5, 1, [(1 : K)]⟩ ∧
    JPDivOK ⟨5, 0, [-((c₁) * ((((2 : K)) / (c₂))))]⟩ (xtAddJ (.XL) (xtAddJ (.XE (.TE 0)) ⟨5, 0, [1]⟩ ⟨5, 0, [c₂ * ((((2 : K)) / (c₂)))]⟩) ⟨5, 1, [(1 : K)]⟩) ⟨4, 0, [(((-(2 : K) * c₁)) / ((3 : K) * c₂))]⟩ ∧
    JPDivOK (jpMul ⟨5, 1, [(1 : K)]⟩ ⟨4, 0, [(((-(2 : K) * c₁)) / ((3 : K) * c₂))]⟩) ⟨5, 0, [(((2 : K)) / (c₂))]⟩ ⟨4, 1, [(((-c₁)) / ((3 : K)))]⟩ := by
  try generalize h__d5 : (((66 : K) * c₁ * (c₂ * c₂) * (s * s) * ((v₂ : K) * (v₂ : K))) + ((132 : K) * c₁ * (c₂ * c₂) * (s * s) * (v₂ : K)) + ((66 : K) * c₁ * (c₂ * c₂) * (s * s)) - (1 : K)) = d__5 at *
  try generalize h__d2 : (((11 : K) * c₁ * (c₂ * c₂) * (s * s) * ((v₂ : K) * (v₂ : K))) + ((22 : K) * c₁ * (c₂ * c₂) * (s * s) * (v₂ : K)) + ((11 : K) * c₁ * (c₂ * c₂) * (s * s)) + (1 : K)) = d__2 at *
  try generalize h__d3 : (((33 : K) * c₁ * (c₂ * c₂) * (s * s) * ((v₂ : K) * (v₂ : K))) + ((66 : K) * c₁ * (c₂ * c₂) * (s * s) * (v₂ : K)) + ((33 : K) * c₁ * (c₂ * c₂) * (s * s)) - (2 : K)) = d__3 at *
  try generalize h__d4 : (((44 : K) * c₁ * (c₂ * c₂) * (s * s) * ((v₂ : K) * (v₂ : K))) + ((88 : K) * c₁ * (c₂ * c₂) * (s * s) * (v₂ : K)) + ((44 : K) * c₁ * (c₂ * c₂) * (s * s)) + (1 : K)) = d__4 at *
  try generalize h__d6 : (((9 : K) * s) - (2 : K)) = d__6 at *
  try generalize h__d1 : ((v₂ : K) + (1 : K)) = d__1 at *
  refine ⟨⟨by b1_om, by b1_om, by b1_om, by b1_zto, by b1_nz_goal (by norm_num : (3 : K) ≠ 0)⟩, (by b1_om),
    ⟨by b1_om, by b1_nz_goal (by norm_num : (3 : K) ≠ 0), by b1_om, by b1_om, by b1_eq⟩,
    ⟨by b1_om, by b1_nz_goal (div_ne_zero ((by norm_num : (2 : K) ≠ 0)) (hc2)), by b1_om, by b1_om, by b1_eq⟩⟩

set_option linter.unusedVariables false in
private theorem cHD3_Bp_eq2_M2_cond {K : Type u} [Field K] [CharZero K]
    (v₁ v₂ v₃ : ℤ) {c₁ c₂ s : K}
    (hc1 : c₁ ≠ 0) (hc2 : c₂ ≠ 0) (hs : s ≠ 0)
    (hv1 : v₁ = -4 * v₂ - 5)
    (hv2 : 0 ≤ v₂)
    (hv3 : v₃ = -2 * v₂ - 2)
    (hv_nz1 : ((v₂ : K) + (1 : K)) ≠ 0)
    (hs_nz1 : (((11 : K) * c₁ * (c₂ * c₂) * (s * s) * ((v₂ : K) * (v₂ : K))) + ((22 : K) * c₁ * (c₂ * c₂) * (s * s) * (v₂ : K)) + ((11 : K) * c₁ * (c₂ * c₂) * (s * s)) + (1 : K)) ≠ 0)
    (hs_nz2 : (((33 : K) * c₁ * (c₂ * c₂) * (s * s) * ((v₂ : K) * (v₂ : K))) + ((66 : K) * c₁ * (c₂ * c₂) * (s * s) * (v₂ : K)) + ((33 : K) * c₁ * (c₂ * c₂) * (s * s)) - (2 : K)) ≠ 0)
    (hs_nz3 : (((44 : K) * c₁ * (c₂ * c₂) * (s * s) * ((v₂ : K) * (v₂ : K))) + ((88 : K) * c₁ * (c₂ * c₂) * (s * s) * (v₂ : K)) + ((44 : K) * c₁ * (c₂ * c₂) * (s * s)) + (1 : K)) ≠ 0)
    (hs_nz4 : (((66 : K) * c₁ * (c₂ * c₂) * (s * s) * ((v₂ : K) * (v₂ : K))) + ((132 : K) * c₁ * (c₂ * c₂) * (s * s) * (v₂ : K)) + ((66 : K) * c₁ * (c₂ * c₂) * (s * s)) - (1 : K)) ≠ 0)
    (hs_nz5 : (((9 : K) * s) - (2 : K)) ≠ 0) :
    XTCondQ (.XE (.TE 0)) 0 ((v₂) * 1 + (-v₂)) ⟨5, 0, [1]⟩ ⟨5, 0, [c₂ * ((((1 : K)) / (c₂)))]⟩ ∧
    XTCondQ (.XL) (match (.XE (.TE 0) : XTMode) with | .XL => 0 | .XR => (v₂) * 1 + (-v₂) | .XE _ => 0) ((-2 * v₂ - 2) * 1 + (-v₁ - 1))
      (xtAddJ (.XE (.TE 0)) ⟨5, 0, [1]⟩ ⟨5, 0, [c₂ * ((((1 : K)) / (c₂)))]⟩) ⟨5, 1, [(2 : K)]⟩ ∧
    JPDivOK ⟨5, 0, [-((c₁) * ((((1 : K)) / (c₂))))]⟩ (xtAddJ (.XL) (xtAddJ (.XE (.TE 0)) ⟨5, 0, [1]⟩ ⟨5, 0, [c₂ * ((((1 : K)) / (c₂)))]⟩) ⟨5, 1, [(2 : K)]⟩) ⟨4, 0, [(((-c₁)) / ((2 : K) * c₂))]⟩ ∧
    JPDivOK (jpMul ⟨5, 1, [(2 : K)]⟩ ⟨4, 0, [(((-c₁)) / ((2 : K) * c₂))]⟩) ⟨5, 0, [(((1 : K)) / (c₂))]⟩ ⟨4, 1, [(-c₁)]⟩ := by
  try generalize h__d5 : (((66 : K) * c₁ * (c₂ * c₂) * (s * s) * ((v₂ : K) * (v₂ : K))) + ((132 : K) * c₁ * (c₂ * c₂) * (s * s) * (v₂ : K)) + ((66 : K) * c₁ * (c₂ * c₂) * (s * s)) - (1 : K)) = d__5 at *
  try generalize h__d2 : (((11 : K) * c₁ * (c₂ * c₂) * (s * s) * ((v₂ : K) * (v₂ : K))) + ((22 : K) * c₁ * (c₂ * c₂) * (s * s) * (v₂ : K)) + ((11 : K) * c₁ * (c₂ * c₂) * (s * s)) + (1 : K)) = d__2 at *
  try generalize h__d3 : (((33 : K) * c₁ * (c₂ * c₂) * (s * s) * ((v₂ : K) * (v₂ : K))) + ((66 : K) * c₁ * (c₂ * c₂) * (s * s) * (v₂ : K)) + ((33 : K) * c₁ * (c₂ * c₂) * (s * s)) - (2 : K)) = d__3 at *
  try generalize h__d4 : (((44 : K) * c₁ * (c₂ * c₂) * (s * s) * ((v₂ : K) * (v₂ : K))) + ((88 : K) * c₁ * (c₂ * c₂) * (s * s) * (v₂ : K)) + ((44 : K) * c₁ * (c₂ * c₂) * (s * s)) + (1 : K)) = d__4 at *
  try generalize h__d6 : (((9 : K) * s) - (2 : K)) = d__6 at *
  try generalize h__d1 : ((v₂ : K) + (1 : K)) = d__1 at *
  refine ⟨⟨by b1_om, by b1_om, by b1_om, by b1_zto, by b1_nz_goal (by norm_num : (2 : K) ≠ 0)⟩, (by b1_om),
    ⟨by b1_om, by b1_nz_goal (by norm_num : (2 : K) ≠ 0), by b1_om, by b1_om, by b1_eq⟩,
    ⟨by b1_om, by b1_nz_goal (div_ne_zero ((by norm_num : (1 : K) ≠ 0)) (hc2)), by b1_om, by b1_om, by b1_eq⟩⟩

set_option linter.unusedVariables false in
private theorem cHD3_Bp_eq2_M3_cond {K : Type u} [Field K] [CharZero K]
    (v₁ v₂ v₃ : ℤ) {c₁ c₂ s : K}
    (hc1 : c₁ ≠ 0) (hc2 : c₂ ≠ 0) (hs : s ≠ 0)
    (hv1 : v₁ = -4 * v₂ - 5)
    (hv2 : 0 ≤ v₂)
    (hv3 : v₃ = -2 * v₂ - 2)
    (hv_nz1 : ((v₂ : K) + (1 : K)) ≠ 0)
    (hs_nz1 : (((11 : K) * c₁ * (c₂ * c₂) * (s * s) * ((v₂ : K) * (v₂ : K))) + ((22 : K) * c₁ * (c₂ * c₂) * (s * s) * (v₂ : K)) + ((11 : K) * c₁ * (c₂ * c₂) * (s * s)) + (1 : K)) ≠ 0)
    (hs_nz2 : (((33 : K) * c₁ * (c₂ * c₂) * (s * s) * ((v₂ : K) * (v₂ : K))) + ((66 : K) * c₁ * (c₂ * c₂) * (s * s) * (v₂ : K)) + ((33 : K) * c₁ * (c₂ * c₂) * (s * s)) - (2 : K)) ≠ 0)
    (hs_nz3 : (((44 : K) * c₁ * (c₂ * c₂) * (s * s) * ((v₂ : K) * (v₂ : K))) + ((88 : K) * c₁ * (c₂ * c₂) * (s * s) * (v₂ : K)) + ((44 : K) * c₁ * (c₂ * c₂) * (s * s)) + (1 : K)) ≠ 0)
    (hs_nz4 : (((66 : K) * c₁ * (c₂ * c₂) * (s * s) * ((v₂ : K) * (v₂ : K))) + ((132 : K) * c₁ * (c₂ * c₂) * (s * s) * (v₂ : K)) + ((66 : K) * c₁ * (c₂ * c₂) * (s * s)) - (1 : K)) ≠ 0)
    (hs_nz5 : (((9 : K) * s) - (2 : K)) ≠ 0) :
    XTCondQ (.XE (.TE 0)) 0 ((v₂) * 1 + (-v₂)) ⟨5, 0, [1]⟩ ⟨5, 0, [c₂ * ((((3 : K)) / (c₂)))]⟩ ∧
    XTCondQ (.XL) (match (.XE (.TE 0) : XTMode) with | .XL => 0 | .XR => (v₂) * 1 + (-v₂) | .XE _ => 0) ((-2 * v₂ - 2) * 1 + (-v₁ - 1))
      (xtAddJ (.XE (.TE 0)) ⟨5, 0, [1]⟩ ⟨5, 0, [c₂ * ((((3 : K)) / (c₂)))]⟩) ⟨5, 1, [(1 : K)]⟩ ∧
    JPDivOK ⟨5, 0, [-((c₁) * ((((3 : K)) / (c₂))))]⟩ (xtAddJ (.XL) (xtAddJ (.XE (.TE 0)) ⟨5, 0, [1]⟩ ⟨5, 0, [c₂ * ((((3 : K)) / (c₂)))]⟩) ⟨5, 1, [(1 : K)]⟩) ⟨4, 0, [(((-(3 : K) * c₁)) / ((4 : K) * c₂))]⟩ ∧
    JPDivOK (jpMul ⟨5, 1, [(1 : K)]⟩ ⟨4, 0, [(((-(3 : K) * c₁)) / ((4 : K) * c₂))]⟩) ⟨5, 0, [(((3 : K)) / (c₂))]⟩ ⟨4, 1, [(((-c₁)) / ((4 : K)))]⟩ := by
  try generalize h__d5 : (((66 : K) * c₁ * (c₂ * c₂) * (s * s) * ((v₂ : K) * (v₂ : K))) + ((132 : K) * c₁ * (c₂ * c₂) * (s * s) * (v₂ : K)) + ((66 : K) * c₁ * (c₂ * c₂) * (s * s)) - (1 : K)) = d__5 at *
  try generalize h__d2 : (((11 : K) * c₁ * (c₂ * c₂) * (s * s) * ((v₂ : K) * (v₂ : K))) + ((22 : K) * c₁ * (c₂ * c₂) * (s * s) * (v₂ : K)) + ((11 : K) * c₁ * (c₂ * c₂) * (s * s)) + (1 : K)) = d__2 at *
  try generalize h__d3 : (((33 : K) * c₁ * (c₂ * c₂) * (s * s) * ((v₂ : K) * (v₂ : K))) + ((66 : K) * c₁ * (c₂ * c₂) * (s * s) * (v₂ : K)) + ((33 : K) * c₁ * (c₂ * c₂) * (s * s)) - (2 : K)) = d__3 at *
  try generalize h__d4 : (((44 : K) * c₁ * (c₂ * c₂) * (s * s) * ((v₂ : K) * (v₂ : K))) + ((88 : K) * c₁ * (c₂ * c₂) * (s * s) * (v₂ : K)) + ((44 : K) * c₁ * (c₂ * c₂) * (s * s)) + (1 : K)) = d__4 at *
  try generalize h__d6 : (((9 : K) * s) - (2 : K)) = d__6 at *
  try generalize h__d1 : ((v₂ : K) + (1 : K)) = d__1 at *
  refine ⟨⟨by b1_om, by b1_om, by b1_om, by b1_zto, by b1_nz_goal (by norm_num : (4 : K) ≠ 0)⟩, (by b1_om),
    ⟨by b1_om, by b1_nz_goal (by norm_num : (4 : K) ≠ 0), by b1_om, by b1_om, by b1_eq⟩,
    ⟨by b1_om, by b1_nz_goal (div_ne_zero ((by norm_num : (3 : K) ≠ 0)) (hc2)), by b1_om, by b1_om, by b1_eq⟩⟩

set_option linter.unusedVariables false in
private theorem cHD3_Bp_eq2_M4_cond {K : Type u} [Field K] [CharZero K]
    (v₁ v₂ v₃ : ℤ) {c₁ c₂ s : K}
    (hc1 : c₁ ≠ 0) (hc2 : c₂ ≠ 0) (hs : s ≠ 0)
    (hv1 : v₁ = -4 * v₂ - 5)
    (hv2 : 0 ≤ v₂)
    (hv3 : v₃ = -2 * v₂ - 2)
    (hv_nz1 : ((v₂ : K) + (1 : K)) ≠ 0)
    (hs_nz1 : (((11 : K) * c₁ * (c₂ * c₂) * (s * s) * ((v₂ : K) * (v₂ : K))) + ((22 : K) * c₁ * (c₂ * c₂) * (s * s) * (v₂ : K)) + ((11 : K) * c₁ * (c₂ * c₂) * (s * s)) + (1 : K)) ≠ 0)
    (hs_nz2 : (((33 : K) * c₁ * (c₂ * c₂) * (s * s) * ((v₂ : K) * (v₂ : K))) + ((66 : K) * c₁ * (c₂ * c₂) * (s * s) * (v₂ : K)) + ((33 : K) * c₁ * (c₂ * c₂) * (s * s)) - (2 : K)) ≠ 0)
    (hs_nz3 : (((44 : K) * c₁ * (c₂ * c₂) * (s * s) * ((v₂ : K) * (v₂ : K))) + ((88 : K) * c₁ * (c₂ * c₂) * (s * s) * (v₂ : K)) + ((44 : K) * c₁ * (c₂ * c₂) * (s * s)) + (1 : K)) ≠ 0)
    (hs_nz4 : (((66 : K) * c₁ * (c₂ * c₂) * (s * s) * ((v₂ : K) * (v₂ : K))) + ((132 : K) * c₁ * (c₂ * c₂) * (s * s) * (v₂ : K)) + ((66 : K) * c₁ * (c₂ * c₂) * (s * s)) - (1 : K)) ≠ 0)
    (hs_nz5 : (((9 : K) * s) - (2 : K)) ≠ 0) :
    XTCondQ (.XE (.TE 0)) 0 ((v₂) * 1 + (-v₂)) ⟨5, 0, [1]⟩ ⟨5, 0, [c₂ * ((((1 : K)) / (c₂)))]⟩ ∧
    XTCondQ (.XL) (match (.XE (.TE 0) : XTMode) with | .XL => 0 | .XR => (v₂) * 1 + (-v₂) | .XE _ => 0) ((-2 * v₂ - 2) * 1 + (-v₁ - 1))
      (xtAddJ (.XE (.TE 0)) ⟨5, 0, [1]⟩ ⟨5, 0, [c₂ * ((((1 : K)) / (c₂)))]⟩) ⟨5, 1, [(3 : K)]⟩ ∧
    JPDivOK ⟨5, 0, [-((c₁) * ((((1 : K)) / (c₂))))]⟩ (xtAddJ (.XL) (xtAddJ (.XE (.TE 0)) ⟨5, 0, [1]⟩ ⟨5, 0, [c₂ * ((((1 : K)) / (c₂)))]⟩) ⟨5, 1, [(3 : K)]⟩) ⟨4, 0, [(((-c₁)) / ((2 : K) * c₂))]⟩ ∧
    JPDivOK (jpMul ⟨5, 1, [(3 : K)]⟩ ⟨4, 0, [(((-c₁)) / ((2 : K) * c₂))]⟩) ⟨5, 0, [(((1 : K)) / (c₂))]⟩ ⟨4, 1, [(((-(3 : K) * c₁)) / ((2 : K)))]⟩ := by
  try generalize h__d5 : (((66 : K) * c₁ * (c₂ * c₂) * (s * s) * ((v₂ : K) * (v₂ : K))) + ((132 : K) * c₁ * (c₂ * c₂) * (s * s) * (v₂ : K)) + ((66 : K) * c₁ * (c₂ * c₂) * (s * s)) - (1 : K)) = d__5 at *
  try generalize h__d2 : (((11 : K) * c₁ * (c₂ * c₂) * (s * s) * ((v₂ : K) * (v₂ : K))) + ((22 : K) * c₁ * (c₂ * c₂) * (s * s) * (v₂ : K)) + ((11 : K) * c₁ * (c₂ * c₂) * (s * s)) + (1 : K)) = d__2 at *
  try generalize h__d3 : (((33 : K) * c₁ * (c₂ * c₂) * (s * s) * ((v₂ : K) * (v₂ : K))) + ((66 : K) * c₁ * (c₂ * c₂) * (s * s) * (v₂ : K)) + ((33 : K) * c₁ * (c₂ * c₂) * (s * s)) - (2 : K)) = d__3 at *
  try generalize h__d4 : (((44 : K) * c₁ * (c₂ * c₂) * (s * s) * ((v₂ : K) * (v₂ : K))) + ((88 : K) * c₁ * (c₂ * c₂) * (s * s) * (v₂ : K)) + ((44 : K) * c₁ * (c₂ * c₂) * (s * s)) + (1 : K)) = d__4 at *
  try generalize h__d6 : (((9 : K) * s) - (2 : K)) = d__6 at *
  try generalize h__d1 : ((v₂ : K) + (1 : K)) = d__1 at *
  refine ⟨⟨by b1_om, by b1_om, by b1_om, by b1_zto, by b1_nz_goal (by norm_num : (2 : K) ≠ 0)⟩, (by b1_om),
    ⟨by b1_om, by b1_nz_goal (by norm_num : (2 : K) ≠ 0), by b1_om, by b1_om, by b1_eq⟩,
    ⟨by b1_om, by b1_nz_goal (div_ne_zero ((by norm_num : (1 : K) ≠ 0)) (hc2)), by b1_om, by b1_om, by b1_eq⟩⟩

set_option linter.unusedVariables false in
private theorem cHD3_Bp_eq2_M5_cond {K : Type u} [Field K] [CharZero K]
    (v₁ v₂ v₃ : ℤ) {c₁ c₂ s : K}
    (hc1 : c₁ ≠ 0) (hc2 : c₂ ≠ 0) (hs : s ≠ 0)
    (hv1 : v₁ = -4 * v₂ - 5)
    (hv2 : 0 ≤ v₂)
    (hv3 : v₃ = -2 * v₂ - 2)
    (hv_nz1 : ((v₂ : K) + (1 : K)) ≠ 0)
    (hs_nz1 : (((11 : K) * c₁ * (c₂ * c₂) * (s * s) * ((v₂ : K) * (v₂ : K))) + ((22 : K) * c₁ * (c₂ * c₂) * (s * s) * (v₂ : K)) + ((11 : K) * c₁ * (c₂ * c₂) * (s * s)) + (1 : K)) ≠ 0)
    (hs_nz2 : (((33 : K) * c₁ * (c₂ * c₂) * (s * s) * ((v₂ : K) * (v₂ : K))) + ((66 : K) * c₁ * (c₂ * c₂) * (s * s) * (v₂ : K)) + ((33 : K) * c₁ * (c₂ * c₂) * (s * s)) - (2 : K)) ≠ 0)
    (hs_nz3 : (((44 : K) * c₁ * (c₂ * c₂) * (s * s) * ((v₂ : K) * (v₂ : K))) + ((88 : K) * c₁ * (c₂ * c₂) * (s * s) * (v₂ : K)) + ((44 : K) * c₁ * (c₂ * c₂) * (s * s)) + (1 : K)) ≠ 0)
    (hs_nz4 : (((66 : K) * c₁ * (c₂ * c₂) * (s * s) * ((v₂ : K) * (v₂ : K))) + ((132 : K) * c₁ * (c₂ * c₂) * (s * s) * (v₂ : K)) + ((66 : K) * c₁ * (c₂ * c₂) * (s * s)) - (1 : K)) ≠ 0)
    (hs_nz5 : (((9 : K) * s) - (2 : K)) ≠ 0) :
    XTCondQ (.XE (.TE 0)) 0 ((v₂) * 1 + (-v₂)) ⟨5, 0, [1]⟩ ⟨5, 0, [c₂ * ((((2 : K)) / (c₂)))]⟩ ∧
    XTCondQ (.XL) (match (.XE (.TE 0) : XTMode) with | .XL => 0 | .XR => (v₂) * 1 + (-v₂) | .XE _ => 0) ((-2 * v₂ - 2) * 1 + (-v₁ - 1))
      (xtAddJ (.XE (.TE 0)) ⟨5, 0, [1]⟩ ⟨5, 0, [c₂ * ((((2 : K)) / (c₂)))]⟩) ⟨5, 1, [(3 : K)]⟩ ∧
    JPDivOK ⟨5, 0, [-((c₁) * ((((2 : K)) / (c₂))))]⟩ (xtAddJ (.XL) (xtAddJ (.XE (.TE 0)) ⟨5, 0, [1]⟩ ⟨5, 0, [c₂ * ((((2 : K)) / (c₂)))]⟩) ⟨5, 1, [(3 : K)]⟩) ⟨4, 0, [(((-(2 : K) * c₁)) / ((3 : K) * c₂))]⟩ ∧
    JPDivOK (jpMul ⟨5, 1, [(3 : K)]⟩ ⟨4, 0, [(((-(2 : K) * c₁)) / ((3 : K) * c₂))]⟩) ⟨5, 0, [(((2 : K)) / (c₂))]⟩ ⟨4, 1, [(-c₁)]⟩ := by
  try generalize h__d5 : (((66 : K) * c₁ * (c₂ * c₂) * (s * s) * ((v₂ : K) * (v₂ : K))) + ((132 : K) * c₁ * (c₂ * c₂) * (s * s) * (v₂ : K)) + ((66 : K) * c₁ * (c₂ * c₂) * (s * s)) - (1 : K)) = d__5 at *
  try generalize h__d2 : (((11 : K) * c₁ * (c₂ * c₂) * (s * s) * ((v₂ : K) * (v₂ : K))) + ((22 : K) * c₁ * (c₂ * c₂) * (s * s) * (v₂ : K)) + ((11 : K) * c₁ * (c₂ * c₂) * (s * s)) + (1 : K)) = d__2 at *
  try generalize h__d3 : (((33 : K) * c₁ * (c₂ * c₂) * (s * s) * ((v₂ : K) * (v₂ : K))) + ((66 : K) * c₁ * (c₂ * c₂) * (s * s) * (v₂ : K)) + ((33 : K) * c₁ * (c₂ * c₂) * (s * s)) - (2 : K)) = d__3 at *
  try generalize h__d4 : (((44 : K) * c₁ * (c₂ * c₂) * (s * s) * ((v₂ : K) * (v₂ : K))) + ((88 : K) * c₁ * (c₂ * c₂) * (s * s) * (v₂ : K)) + ((44 : K) * c₁ * (c₂ * c₂) * (s * s)) + (1 : K)) = d__4 at *
  try generalize h__d6 : (((9 : K) * s) - (2 : K)) = d__6 at *
  try generalize h__d1 : ((v₂ : K) + (1 : K)) = d__1 at *
  refine ⟨⟨by b1_om, by b1_om, by b1_om, by b1_zto, by b1_nz_goal (by norm_num : (3 : K) ≠ 0)⟩, (by b1_om),
    ⟨by b1_om, by b1_nz_goal (by norm_num : (3 : K) ≠ 0), by b1_om, by b1_om, by b1_eq⟩,
    ⟨by b1_om, by b1_nz_goal (div_ne_zero ((by norm_num : (2 : K) ≠ 0)) (hc2)), by b1_om, by b1_om, by b1_eq⟩⟩

set_option linter.unusedVariables false in
set_option maxHeartbeats 2400000 in
private theorem cHD3_Bp_eq2_L0_cond {K : Type u} [Field K] [CharZero K]
    (v₁ v₂ v₃ : ℤ) {c₁ c₂ s : K}
    (hc1 : c₁ ≠ 0) (hc2 : c₂ ≠ 0) (hs : s ≠ 0)
    (hv1 : v₁ = -4 * v₂ - 5)
    (hv2 : 0 ≤ v₂)
    (hv3 : v₃ = -2 * v₂ - 2)
    (hv_nz1 : ((v₂ : K) + (1 : K)) ≠ 0)
    (hs_nz1 : (((11 : K) * c₁ * (c₂ * c₂) * (s * s) * ((v₂ : K) * (v₂ : K))) + ((22 : K) * c₁ * (c₂ * c₂) * (s * s) * (v₂ : K)) + ((11 : K) * c₁ * (c₂ * c₂) * (s * s)) + (1 : K)) ≠ 0)
    (hs_nz2 : (((33 : K) * c₁ * (c₂ * c₂) * (s * s) * ((v₂ : K) * (v₂ : K))) + ((66 : K) * c₁ * (c₂ * c₂) * (s * s) * (v₂ : K)) + ((33 : K) * c₁ * (c₂ * c₂) * (s * s)) - (2 : K)) ≠ 0)
    (hs_nz3 : (((44 : K) * c₁ * (c₂ * c₂) * (s * s) * ((v₂ : K) * (v₂ : K))) + ((88 : K) * c₁ * (c₂ * c₂) * (s * s) * (v₂ : K)) + ((44 : K) * c₁ * (c₂ * c₂) * (s * s)) + (1 : K)) ≠ 0)
    (hs_nz4 : (((66 : K) * c₁ * (c₂ * c₂) * (s * s) * ((v₂ : K) * (v₂ : K))) + ((132 : K) * c₁ * (c₂ * c₂) * (s * s) * (v₂ : K)) + ((66 : K) * c₁ * (c₂ * c₂) * (s * s)) - (1 : K)) ≠ 0)
    (hs_nz5 : (((9 : K) * s) - (2 : K)) ≠ 0) :
    B1StepStgCond ⟨.XE (.TL), .XR, .XE (.TL), .XL, .XL, .XE (.TR), .XL, .XL, .XR, .XE (.TE 0), .XE (.TE 1), .XL, .XR, .XL, .XL, .XL⟩ (-4 * v₂ - 5) (v₂) (-2 * v₂ - 2) (c₁) c₂
      ⟨(-v₁ - 1), 0, (-v₂), (v₁ - v₂)⟩ ⟨(-v₁ - 1), 0, (-v₂), (v₁ - v₂)⟩ ⟨(-v₁ - 1), 0, (-v₂), (v₁ - v₂)⟩
      ⟨⟨5, 1, [s]⟩, ⟨3, 1, [(((-c₁ * s)) / ((2 : K)))]⟩, ⟨5, 0, [(((1 : K)) / (c₂))]⟩, ⟨4, 0, [(((-c₁)) / ((2 : K) * c₂))]⟩⟩
      ⟨⟨5, 1, [(1 : K)]⟩, ⟨4, 1, [(((-c₁)) / ((3 : K)))]⟩, ⟨5, 0, [(((2 : K)) / (c₂))]⟩, ⟨4, 0, [(((-(2 : K) * c₁)) / ((3 : K) * c₂))]⟩⟩
      ⟨⟨5, 1, [(2 : K)]⟩, ⟨4, 1, [(-c₁)]⟩, ⟨5, 0, [(((1 : K)) / (c₂))]⟩, ⟨4, 0, [(((-c₁)) / ((2 : K) * c₂))]⟩⟩
      ⟨(-2 * v₁ + v₃ - 2), (-v₁ + v₃ - 1), (-v₁ - v₂ + v₃ - 1), (-v₂ + v₃ - 1)⟩ ⟨(-v₃), (v₁ + v₂ - v₃ + 2), (-2 * v₂ - 1), (v₁ - v₂)⟩ ⟨(-v₃), (v₁ - v₃ + 1), (-v₂), (v₁ - v₂)⟩
      ⟨⟨4, 1, [(((-c₁ * s)) / ((2 : K) * c₂))]⟩,
       ⟨4, 1, [(((-(2 : K) * c₁)) / ((3 : K) * c₂))]⟩,
       ⟨4, 1, [(((-c₁)) / (c₂))]⟩,
       ⟨3, 2, [s]⟩,
       ⟨3, 1, [(((2 : K)) / (c₂)), (((-(2 : K) * c₁ * s)) / (c₂))]⟩,
       ⟨4, 1, [(((-c₁ * s)) / (c₂ * c₂))]⟩,
       ⟨4, 0, [(((-c₁)) / ((2 : K) * c₂ * c₂)), (((c₁ * c₁ * s)) / ((2 : K) * c₂ * c₂))]⟩,
       ⟨4, 0, [(((c₁ * c₁)) / ((3 : K) * c₂ * c₂))]⟩,
       ⟨4, 3, [(((-c₁ * s)) / (c₂))]⟩,
       ⟨3, 1, [(((-c₁ * c₁ * c₁)) / ((3 : K) * c₂ * c₂ * c₂))]⟩,
       ⟨3, 2, [(((-c₁ * c₁ * c₁ * s)) / ((6 : K) * c₂ * c₂))]⟩,
       ⟨4, 3, [((((2 : K) * c₁ * c₁ * s)) / ((3 : K) * c₂))]⟩,
       ⟨4, 2, [(((-c₁ * c₁)) / ((3 : K) * c₂)), (((-c₁ * c₁ * c₁ * s)) / ((3 : K) * c₂))]⟩,
       ⟨4, 3, [(((-c₁ * c₁ * c₁ * s)) / ((3 : K) * c₂ * c₂ * c₂))]⟩,
       ⟨3, 2, [(((-c₁ * s)) / ((2 : K)))]⟩,
       ⟨3, 1, [(((-c₁)) / (c₂))]⟩,
       ⟨4, -1, [(((-c₂ * c₂)) / (c₁ * s)), (-c₂ * c₂)]⟩,
       ⟨4, 0, [(((-(2 : K) * c₁)) / ((3 : K)))]⟩,
       ⟨3, 0, [(1 : K), (-c₁ * s)]⟩,
       ⟨4, 0, [(1 : K), (c₁ * s)]⟩,
       ⟨4, 0, [(1 : K), (-c₁ * s)]⟩,
       ⟨3, 0, [c₁, ((4 : K) * (v₂ : K) * c₁ * c₁ * s + (5 : K) * c₁ * c₁ * s), ((8 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * s * s + (22 : K) * (v₂ : K) * c₁ * c₁ * c₁ * s * s + (15 : K) * c₁ * c₁ * c₁ * s * s)]⟩,
       ⟨1, 0, [c₂]⟩,
       ⟨1, 0, [(1 : K)]⟩,
       ⟨4, 0, [c₁, (-(4 : K) * (v₂ : K) * c₁ * c₁ * s - (5 : K) * c₁ * c₁ * s), ((8 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * s * s + (22 : K) * (v₂ : K) * c₁ * c₁ * c₁ * s * s + (15 : K) * c₁ * c₁ * c₁ * s * s), (((-(32 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s * s * s - (144 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s * s * s - (214 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s * s * s - (105 : K) * c₁ * c₁ * c₁ * c₁ * s * s * s)) / ((3 : K)))]⟩,
       ⟨4, 0, [c₂, ((v₂ : K) * c₁ * c₂ * s), ((((v₂ : K) * (v₂ : K) * c₁ * c₁ * c₂ * s * s - (v₂ : K) * c₁ * c₁ * c₂ * s * s)) / ((2 : K))), ((((v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂ * s * s * s - (3 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂ * s * s * s + (2 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂ * s * s * s)) / ((6 : K)))]⟩,
       ⟨1, 0, [(1 : K)]⟩,
       ⟨4, 0, [c₁, ((4 : K) * (v₂ : K) * c₁ * c₁ * s + (5 : K) * c₁ * c₁ * s), ((8 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * s * s + (22 : K) * (v₂ : K) * c₁ * c₁ * c₁ * s * s + (15 : K) * c₁ * c₁ * c₁ * s * s), ((((32 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s * s * s + (144 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s * s * s + (214 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s * s * s + (105 : K) * c₁ * c₁ * c₁ * c₁ * s * s * s)) / ((3 : K)))]⟩,
       ⟨4, 0, [c₂, (-(v₂ : K) * c₁ * c₂ * s), ((((v₂ : K) * (v₂ : K) * c₁ * c₁ * c₂ * s * s - (v₂ : K) * c₁ * c₁ * c₂ * s * s)) / ((2 : K))), (((-(v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂ * s * s * s + (3 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂ * s * s * s - (2 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂ * s * s * s)) / ((6 : K)))]⟩,
       ⟨3, 0, [(1 : K), ((2 : K) * (v₂ : K) * c₁ * s + (2 : K) * c₁ * s), ((2 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * s * s + (5 : K) * (v₂ : K) * c₁ * c₁ * s * s + (3 : K) * c₁ * c₁ * s * s)]⟩,
       ⟨3, 1, [((((2 : K) * c₁)) / (c₂)), ((((8 : K) * (v₂ : K) * c₁ * c₁ * s + (8 : K) * c₁ * c₁ * s)) / (c₂)), ((((16 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * s * s + (36 : K) * (v₂ : K) * c₁ * c₁ * c₁ * s * s + (20 : K) * c₁ * c₁ * c₁ * s * s)) / (c₂))]⟩,
       ⟨1, 1, [(2 : K)]⟩,
       ⟨1, 2, [((((2 : K) * c₁)) / (c₂))]⟩,
       ⟨4, 1, [(((-c₁ * c₁ * s)) / (c₂ * c₂)), ((((4 : K) * (v₂ : K) * c₁ * c₁ * c₁ * s * s + (5 : K) * c₁ * c₁ * c₁ * s * s)) / (c₂ * c₂)), (((-(8 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s * s * s - (22 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s * s * s - (15 : K) * c₁ * c₁ * c₁ * c₁ * s * s * s)) / (c₂ * c₂)), ((((32 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s + (144 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s + (214 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s + (105 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s)) / ((3 : K) * c₂ * c₂))]⟩,
       ⟨4, 1, [(((-c₁ * s)) / (c₂)), (((-(v₂ : K) * c₁ * c₁ * s * s)) / (c₂)), (((-(v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * s * s * s + (v₂ : K) * c₁ * c₁ * c₁ * s * s * s)) / ((2 : K) * c₂)), (((-(v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s * s * s * s + (3 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s * s * s * s - (2 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s * s * s * s)) / ((6 : K) * c₂))]⟩,
       ⟨3, 0, [(((c₁ * c₁)) / ((3 : K) * c₂ * c₂)), ((((2 : K) * (v₂ : K) * c₁ * c₁ * c₁ * s + (2 : K) * c₁ * c₁ * c₁ * s)) / ((3 : K) * c₂ * c₂)), ((((2 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s * s + (5 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s * s + (3 : K) * c₁ * c₁ * c₁ * c₁ * s * s)) / ((3 : K) * c₂ * c₂))]⟩,
       ⟨4, 0, [(((-c₁ * c₁ * c₁)) / ((6 : K) * c₂ * c₂ * c₂)), ((((v₂ : K) * c₁ * c₁ * c₁ * c₁ * s + c₁ * c₁ * c₁ * c₁ * s)) / ((6 : K) * c₂ * c₂ * c₂)), (((-(v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s)) / ((12 : K) * c₂ * c₂ * c₂)), ((((v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s - (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s)) / ((36 : K) * c₂ * c₂ * c₂))]⟩,
       ⟨4, 0, [(((-c₁ * c₁)) / ((6 : K) * c₂ * c₂)), (((-(2 : K) * (v₂ : K) * c₁ * c₁ * c₁ * s - (2 : K) * c₁ * c₁ * c₁ * s)) / (c₂ * c₂)), (((-(4 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s * s - (9 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s * s - (5 : K) * c₁ * c₁ * c₁ * c₁ * s * s)) / (c₂ * c₂)), (((-(16 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s - (60 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s - (74 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s - (30 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s)) / ((3 : K) * c₂ * c₂))]⟩,
       ⟨3, 2, [((((4 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s + (4 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s)) / ((3 : K) * c₂ * c₂ * c₂ * c₂)), (((-(16 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s - (31 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s - (15 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s)) / ((6 : K) * c₂ * c₂ * c₂ * c₂)), ((((64 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s + (288 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s + (389 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s + (165 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s)) / ((18 : K) * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨3, 2, [(((c₁ * c₁ * c₁ * c₁ * c₁ * s)) / ((3 : K) * c₂ * c₂ * c₂ * c₂ * c₂)), (((-(2 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (3 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s)) / ((3 : K) * c₂ * c₂ * c₂ * c₂ * c₂)), ((((2 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s + (9 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s + (8 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s)) / ((3 : K) * c₂ * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨3, 3, [(((-(8 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (8 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s)) / ((3 : K) * c₂ * c₂ * c₂ * c₂ * c₂)), (((-(16 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s - (33 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s - (17 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s)) / ((3 : K) * c₂ * c₂ * c₂ * c₂ * c₂)), (((-(64 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s - (348 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s - (509 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s - (225 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s)) / ((9 : K) * c₂ * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨3, 3, [(((-(4 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (4 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s)) / ((3 : K) * c₂ * c₂ * c₂ * c₂ * c₂)), ((((16 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s + (31 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s + (15 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s)) / ((6 : K) * c₂ * c₂ * c₂ * c₂ * c₂)), (((-(64 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s - (288 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s - (389 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s - (165 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s)) / ((18 : K) * c₂ * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 2, [(((c₁ * c₁ * c₁ * c₁ * s)) / ((3 : K) * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 2, [(((c₁ * c₁ * c₁ * c₁ * s)) / ((3 : K) * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨3, 1, [((8 : K) * (v₂ : K) * c₁ * s + (8 : K) * c₁ * s), ((32 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * s * s + (73 : K) * (v₂ : K) * c₁ * c₁ * s * s + (41 : K) * c₁ * c₁ * s * s), ((((208 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * s * s * s + (810 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * s * s * s + (1004 : K) * (v₂ : K) * c₁ * c₁ * c₁ * s * s * s + (402 : K) * c₁ * c₁ * c₁ * s * s * s)) / ((3 : K)))]⟩,
       ⟨3, 1, [((4 : K) * (v₂ : K) * c₁ * s + (4 : K) * c₁ * s), ((((9 : K) * (v₂ : K) * c₁ * c₁ * s * s + (9 : K) * c₁ * c₁ * s * s)) / ((2 : K))), ((((8 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * s * s * s + (39 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * s * s * s + (58 : K) * (v₂ : K) * c₁ * c₁ * c₁ * s * s * s + (27 : K) * c₁ * c₁ * c₁ * s * s * s)) / ((3 : K)))]⟩,
       ⟨1, 0, [(((-c₂)) / (c₁))]⟩,
       ⟨3, -1, [(((1 : K)) / ((8 : K) * c₁ * s * ((v₂ : K) + (1 : K)))), (((-(32 : K) * (v₂ : K) - (41 : K))) / ((64 : K) * ((v₂ : K) + (1 : K)))), ((((1408 : K) * (v₂ : K) * (v₂ : K) * c₁ * s + (3056 : K) * (v₂ : K) * c₁ * s + (1827 : K) * c₁ * s)) / ((1536 : K) * ((v₂ : K) + (1 : K))))]⟩,
       ⟨3, -1, [(((1 : K)) / ((4 : K) * c₁ * s * ((v₂ : K) + (1 : K)))), (((-(9 : K))) / ((32 : K) * ((v₂ : K) + (1 : K)))), (((-(128 : K) * (v₂ : K) * (v₂ : K) * c₁ * s - (496 : K) * (v₂ : K) * c₁ * s - (189 : K) * c₁ * s)) / ((768 : K) * ((v₂ : K) + (1 : K))))]⟩,
       ⟨1, 0, [(((-c₁)) / (c₂))]⟩,
       ⟨⟨3, 1, [(((1 : K)) / ((8 : K) * c₁ * ((v₂ : K) + (1 : K)))), (((-(32 : K) * (v₂ : K) * s - (41 : K) * s)) / ((64 : K) * ((v₂ : K) + (1 : K)))), ((((1408 : K) * (v₂ : K) * (v₂ : K) * c₁ * s * s + (3056 : K) * (v₂ : K) * c₁ * s * s + (1827 : K) * c₁ * s * s)) / ((1536 : K) * ((v₂ : K) + (1 : K))))]⟩, ⟨3, 1, [(((-(1 : K))) / ((8 : K) * ((v₂ : K) + (1 : K)))), ((((9 : K) * c₁ * s)) / ((64 : K) * ((v₂ : K) + (1 : K)))), ((((128 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * s * s + (496 : K) * (v₂ : K) * c₁ * c₁ * s * s + (189 : K) * c₁ * c₁ * s * s)) / ((1536 : K) * ((v₂ : K) + (1 : K))))]⟩, ⟨3, 0, [(((1 : K)) / ((4 : K) * c₁ * c₂ * s * ((v₂ : K) + (1 : K)))), (((-(32 : K) * (v₂ : K) - (49 : K))) / ((32 : K) * c₂ * ((v₂ : K) + (1 : K)))), ((((1408 : K) * (v₂ : K) * (v₂ : K) * c₁ * s + (3824 : K) * (v₂ : K) * c₁ * s + (2811 : K) * c₁ * s)) / ((768 : K) * c₂ * ((v₂ : K) + (1 : K))))]⟩, ⟨3, 0, [(((-(1 : K))) / ((4 : K) * c₂ * s * ((v₂ : K) + (1 : K)))), ((((9 : K) * c₁)) / ((32 : K) * c₂ * ((v₂ : K) + (1 : K)))), ((((128 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * s + (496 : K) * (v₂ : K) * c₁ * c₁ * s + (189 : K) * c₁ * c₁ * s)) / ((768 : K) * c₂ * ((v₂ : K) + (1 : K))))]⟩⟩,
       ⟨⟨1, 1, [((8 : K) * (v₂ : K) * c₁ * s + (8 : K) * c₁ * s)]⟩, ⟨1, 0, [((8 : K) * (v₂ : K) * c₁ * c₂ + (8 : K) * c₁ * c₂)]⟩, ⟨1, 1, [(((-c₁ * s)) / (c₂ * c₂))]⟩, ⟨1, 0, [(((-c₁)) / (c₂))]⟩⟩,
       ⟨⟨1, 1, [((4 : K) * (v₂ : K) * c₁ * s + (4 : K) * c₁ * s)]⟩, ⟨1, 1, [(((-(8 : K) * (v₂ : K) * c₁ * c₁ * s - (8 : K) * c₁ * c₁ * s)) / ((3 : K)))]⟩, ⟨1, 0, [(((1 : K)) / ((2 : K) * c₂))]⟩, ⟨1, 0, [(((-c₁)) / ((3 : K) * c₂))]⟩⟩⟩ := by
  dsimp (config := { zeta := true, beta := true, iota := true, proj := true }) only [B1StepStgCond]
  try generalize h__d5 : (((66 : K) * c₁ * (c₂ * c₂) * (s * s) * ((v₂ : K) * (v₂ : K))) + ((132 : K) * c₁ * (c₂ * c₂) * (s * s) * (v₂ : K)) + ((66 : K) * c₁ * (c₂ * c₂) * (s * s)) - (1 : K)) = d__5 at *
  try generalize h__d2 : (((11 : K) * c₁ * (c₂ * c₂) * (s * s) * ((v₂ : K) * (v₂ : K))) + ((22 : K) * c₁ * (c₂ * c₂) * (s * s) * (v₂ : K)) + ((11 : K) * c₁ * (c₂ * c₂) * (s * s)) + (1 : K)) = d__2 at *
  try generalize h__d3 : (((33 : K) * c₁ * (c₂ * c₂) * (s * s) * ((v₂ : K) * (v₂ : K))) + ((66 : K) * c₁ * (c₂ * c₂) * (s * s) * (v₂ : K)) + ((33 : K) * c₁ * (c₂ * c₂) * (s * s)) - (2 : K)) = d__3 at *
  try generalize h__d4 : (((44 : K) * c₁ * (c₂ * c₂) * (s * s) * ((v₂ : K) * (v₂ : K))) + ((88 : K) * c₁ * (c₂ * c₂) * (s * s) * (v₂ : K)) + ((44 : K) * c₁ * (c₂ * c₂) * (s * s)) + (1 : K)) = d__4 at *
  try generalize h__d6 : (((9 : K) * s) - (2 : K)) = d__6 at *
  try generalize h__d1 : ((v₂ : K) + (1 : K)) = d__1 at *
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
      ⟨by b1_om, by b1_om, by b1_om, by b1_zto, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (4 : K) ≠ 0)) hv_nz1) hs) hs) hc1) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (3 : K) ≠ 0)) hc2) hc2) hc2) hc2))⟩, by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp⟩,
     ⟨⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-1 : K) ≠ 0)) hs) hc1) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (3 : K) ≠ 0)) hc2) hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-1 : K) ≠ 0)) hs) hc1) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (3 : K) ≠ 0)) hc2) hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-1 : K) ≠ 0)) hs) hc1) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (3 : K) ≠ 0)) hc2) hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (8 : K) ≠ 0)) hc1) hs) hv_nz1, by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (4 : K) ≠ 0)) hc1) hs) hv_nz1, by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero ((by norm_num : (-1 : K) ≠ 0)) hc2) (hc1)), by b1_om, by b1_om, by b1_eq⟩,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp⟩⟩

set_option linter.unusedVariables false in
set_option maxHeartbeats 2400000 in
private theorem cHD3_Bp_eq2_L1_cond {K : Type u} [Field K] [CharZero K]
    (v₁ v₂ v₃ : ℤ) {c₁ c₂ s : K}
    (hc1 : c₁ ≠ 0) (hc2 : c₂ ≠ 0) (hs : s ≠ 0)
    (hv1 : v₁ = -4 * v₂ - 5)
    (hv2 : 0 ≤ v₂)
    (hv3 : v₃ = -2 * v₂ - 2)
    (hv_nz1 : ((v₂ : K) + (1 : K)) ≠ 0)
    (hs_nz1 : (((11 : K) * c₁ * (c₂ * c₂) * (s * s) * ((v₂ : K) * (v₂ : K))) + ((22 : K) * c₁ * (c₂ * c₂) * (s * s) * (v₂ : K)) + ((11 : K) * c₁ * (c₂ * c₂) * (s * s)) + (1 : K)) ≠ 0)
    (hs_nz2 : (((33 : K) * c₁ * (c₂ * c₂) * (s * s) * ((v₂ : K) * (v₂ : K))) + ((66 : K) * c₁ * (c₂ * c₂) * (s * s) * (v₂ : K)) + ((33 : K) * c₁ * (c₂ * c₂) * (s * s)) - (2 : K)) ≠ 0)
    (hs_nz3 : (((44 : K) * c₁ * (c₂ * c₂) * (s * s) * ((v₂ : K) * (v₂ : K))) + ((88 : K) * c₁ * (c₂ * c₂) * (s * s) * (v₂ : K)) + ((44 : K) * c₁ * (c₂ * c₂) * (s * s)) + (1 : K)) ≠ 0)
    (hs_nz4 : (((66 : K) * c₁ * (c₂ * c₂) * (s * s) * ((v₂ : K) * (v₂ : K))) + ((132 : K) * c₁ * (c₂ * c₂) * (s * s) * (v₂ : K)) + ((66 : K) * c₁ * (c₂ * c₂) * (s * s)) - (1 : K)) ≠ 0)
    (hs_nz5 : (((9 : K) * s) - (2 : K)) ≠ 0) :
    B1StepStgCond ⟨.XE (.TL), .XR, .XE (.TL), .XL, .XL, .XE (.TR), .XL, .XL, .XL, .XL, .XR, .XL, .XR, .XL, .XE (.TE 2), .XL⟩ (-4 * v₂ - 5) (v₂) (-2 * v₂ - 2) (c₁) c₂
      ⟨(-2 * v₁ + v₃ - 2), (-v₁ + v₃ - 1), (-v₁ - v₂ + v₃ - 1), (-v₂ + v₃ - 1)⟩ ⟨(-v₁ - 1), 0, (-v₂), (v₁ - v₂)⟩ ⟨(-v₁ - 1), 0, (-v₂), (v₁ - v₂)⟩
      ⟨⟨3, 1, [(((1 : K)) / ((8 : K) * c₁ * ((v₂ : K) + (1 : K)))), (((-(32 : K) * (v₂ : K) * s - (41 : K) * s)) / ((64 : K) * ((v₂ : K) + (1 : K)))), ((((1408 : K) * (v₂ : K) * (v₂ : K) * c₁ * s * s + (3056 : K) * (v₂ : K) * c₁ * s * s + (1827 : K) * c₁ * s * s)) / ((1536 : K) * ((v₂ : K) + (1 : K))))]⟩, ⟨3, 1, [(((-(1 : K))) / ((8 : K) * ((v₂ : K) + (1 : K)))), ((((9 : K) * c₁ * s)) / ((64 : K) * ((v₂ : K) + (1 : K)))), ((((128 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * s * s + (496 : K) * (v₂ : K) * c₁ * c₁ * s * s + (189 : K) * c₁ * c₁ * s * s)) / ((1536 : K) * ((v₂ : K) + (1 : K))))]⟩, ⟨3, 0, [(((1 : K)) / ((4 : K) * c₁ * c₂ * s * ((v₂ : K) + (1 : K)))), (((-(32 : K) * (v₂ : K) - (49 : K))) / ((32 : K) * c₂ * ((v₂ : K) + (1 : K)))), ((((1408 : K) * (v₂ : K) * (v₂ : K) * c₁ * s + (3824 : K) * (v₂ : K) * c₁ * s + (2811 : K) * c₁ * s)) / ((768 : K) * c₂ * ((v₂ : K) + (1 : K))))]⟩, ⟨3, 0, [(((-(1 : K))) / ((4 : K) * c₂ * s * ((v₂ : K) + (1 : K)))), ((((9 : K) * c₁)) / ((32 : K) * c₂ * ((v₂ : K) + (1 : K)))), ((((128 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * s + (496 : K) * (v₂ : K) * c₁ * c₁ * s + (189 : K) * c₁ * c₁ * s)) / ((768 : K) * c₂ * ((v₂ : K) + (1 : K))))]⟩⟩
      ⟨⟨5, 1, [(1 : K)]⟩, ⟨4, 1, [(((-c₁)) / ((4 : K)))]⟩, ⟨5, 0, [(((3 : K)) / (c₂))]⟩, ⟨4, 0, [(((-(3 : K) * c₁)) / ((4 : K) * c₂))]⟩⟩
      ⟨⟨5, 1, [(3 : K)]⟩, ⟨4, 1, [(((-(3 : K) * c₁)) / ((2 : K)))]⟩, ⟨5, 0, [(((1 : K)) / (c₂))]⟩, ⟨4, 0, [(((-c₁)) / ((2 : K) * c₂))]⟩⟩
      ⟨(-3 * v₁ + 2 * v₃ - 3), (-2 * v₁ + 2 * v₃ - 2), (-2 * v₁ - v₂ + 2 * v₃ - 2), (-v₁ - v₂ + 2 * v₃ - 2)⟩ ⟨(-v₃), (v₁ - v₃ + 1), (-v₁ - 2 * v₂ + v₃ - 2), (-2 * v₂ + v₃ - 2)⟩ ⟨(-v₃), (2 * v₁ - 2 * v₃ + 2), 1, (2 * v₁ - v₃ + 2)⟩
      ⟨⟨3, 1, [(((-(1 : K))) / ((32 : K) * c₁ * c₂ * s * ((v₂ : K) + (1 : K)) * ((v₂ : K) + (1 : K)))), ((((16 : K) * (v₂ : K) + (25 : K))) / ((128 : K) * c₂ * ((v₂ : K) + (1 : K)) * ((v₂ : K) + (1 : K)))), (((-(1280 : K) * (v₂ : K) * (v₂ : K) * c₁ * s - (3424 : K) * (v₂ : K) * c₁ * s - (2745 : K) * c₁ * s)) / ((6144 : K) * c₂ * ((v₂ : K) + (1 : K)) * ((v₂ : K) + (1 : K))))]⟩,
       ⟨3, 1, [(((-(3 : K) * c₁)) / ((4 : K) * c₂))]⟩,
       ⟨3, 1, [(((-(3 : K) * c₁)) / ((2 : K) * c₂))]⟩,
       ⟨3, 2, [(((1 : K)) / ((8 : K) * c₁ * ((v₂ : K) + (1 : K)))), (((-(32 : K) * (v₂ : K) * s - (41 : K) * s)) / ((64 : K) * ((v₂ : K) + (1 : K)))), ((((1408 : K) * (v₂ : K) * (v₂ : K) * c₁ * s * s + (3056 : K) * (v₂ : K) * c₁ * s * s + (1827 : K) * c₁ * s * s)) / ((1536 : K) * ((v₂ : K) + (1 : K))))]⟩,
       ⟨3, 1, [(((3 : K)) / ((4 : K) * c₁ * c₂ * s * ((v₂ : K) + (1 : K)))), (((-(96 : K) * (v₂ : K) - (165 : K))) / ((32 : K) * c₂ * ((v₂ : K) + (1 : K)))), ((((1408 : K) * (v₂ : K) * (v₂ : K) * c₁ * s + (4400 : K) * (v₂ : K) * c₁ * s + (3549 : K) * c₁ * s)) / ((256 : K) * c₂ * ((v₂ : K) + (1 : K))))]⟩,
       ⟨3, 1, [(((-(3 : K))) / ((16 : K) * ((v₂ : K) + (1 : K)) * c₂ * c₂)), ((((96 : K) * (v₂ : K) * c₁ * s + (123 : K) * c₁ * s)) / ((128 : K) * ((v₂ : K) + (1 : K)) * c₂ * c₂)), (((-(1408 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * s * s - (3056 : K) * (v₂ : K) * c₁ * c₁ * s * s - (1827 : K) * c₁ * c₁ * s * s)) / ((1024 : K) * ((v₂ : K) + (1 : K)) * c₂ * c₂))]⟩,
       ⟨3, 0, [(((-(1 : K))) / ((4 : K) * s * ((v₂ : K) + (1 : K)) * c₂ * c₂)), ((((15 : K) * c₁)) / ((32 : K) * ((v₂ : K) + (1 : K)) * c₂ * c₂)), ((((128 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * s + (496 : K) * (v₂ : K) * c₁ * c₁ * s + (27 : K) * c₁ * c₁ * s)) / ((768 : K) * ((v₂ : K) + (1 : K)) * c₂ * c₂))]⟩,
       ⟨3, 0, [((((3 : K) * c₁ * c₁)) / ((8 : K) * c₂ * c₂))]⟩,
       ⟨3, 3, [(((-(3 : K))) / ((32 : K) * c₁ * c₂ * s * ((v₂ : K) + (1 : K)) * ((v₂ : K) + (1 : K)))), ((((48 : K) * (v₂ : K) + (75 : K))) / ((128 : K) * c₂ * ((v₂ : K) + (1 : K)) * ((v₂ : K) + (1 : K)))), (((-(1280 : K) * (v₂ : K) * (v₂ : K) * c₁ * s - (3424 : K) * (v₂ : K) * c₁ * s - (2745 : K) * c₁ * s)) / ((2048 : K) * c₂ * ((v₂ : K) + (1 : K)) * ((v₂ : K) + (1 : K))))]⟩,
       ⟨3, 1, [(((-(9 : K) * c₁ * c₁)) / ((32 : K) * s * ((v₂ : K) + (1 : K)) * c₂ * c₂ * c₂)), ((((81 : K) * c₁ * c₁ * c₁)) / ((256 : K) * ((v₂ : K) + (1 : K)) * c₂ * c₂ * c₂)), ((((384 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s + (1488 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s + (567 : K) * c₁ * c₁ * c₁ * c₁ * s)) / ((2048 : K) * ((v₂ : K) + (1 : K)) * c₂ * c₂ * c₂))]⟩,
       ⟨3, 2, [(((-(3 : K) * c₁ * c₁)) / ((64 : K) * ((v₂ : K) + (1 : K)) * c₂ * c₂)), ((((27 : K) * c₁ * c₁ * c₁ * s)) / ((512 : K) * ((v₂ : K) + (1 : K)) * c₂ * c₂)), ((((128 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s * s + (496 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s * s + (189 : K) * c₁ * c₁ * c₁ * c₁ * s * s)) / ((4096 : K) * ((v₂ : K) + (1 : K)) * c₂ * c₂))]⟩,
       ⟨3, 3, [((((9 : K) * c₁)) / ((64 : K) * c₂ * ((v₂ : K) + (1 : K)))), (((-(288 : K) * (v₂ : K) * c₁ * c₁ * s - (369 : K) * c₁ * c₁ * s)) / ((512 : K) * c₂ * ((v₂ : K) + (1 : K)))), ((((4224 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * s * s + (9168 : K) * (v₂ : K) * c₁ * c₁ * c₁ * s * s + (5481 : K) * c₁ * c₁ * c₁ * s * s)) / ((4096 : K) * c₂ * ((v₂ : K) + (1 : K))))]⟩,
       ⟨3, 2, [(((-(3 : K) * c₁)) / ((16 : K) * c₂ * s * ((v₂ : K) + (1 : K)))), ((((9 : K) * c₁ * c₁)) / ((128 : K) * c₂ * ((v₂ : K) + (1 : K)))), ((((128 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * s + (496 : K) * (v₂ : K) * c₁ * c₁ * c₁ * s + (351 : K) * c₁ * c₁ * c₁ * s)) / ((1024 : K) * c₂ * ((v₂ : K) + (1 : K))))]⟩,
       ⟨3, 3, [(((-(9 : K) * c₁)) / ((256 : K) * s * ((v₂ : K) + (1 : K)) * ((v₂ : K) + (1 : K)) * c₂ * c₂ * c₂)), ((((144 : K) * (v₂ : K) * c₁ * c₁ + (225 : K) * c₁ * c₁)) / ((1024 : K) * ((v₂ : K) + (1 : K)) * ((v₂ : K) + (1 : K)) * c₂ * c₂ * c₂)), (((-(3840 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * s - (10272 : K) * (v₂ : K) * c₁ * c₁ * c₁ * s - (8235 : K) * c₁ * c₁ * c₁ * s)) / ((16384 : K) * ((v₂ : K) + (1 : K)) * ((v₂ : K) + (1 : K)) * c₂ * c₂ * c₂))]⟩,
       ⟨3, 2, [(((-(1 : K))) / ((8 : K) * ((v₂ : K) + (1 : K)))), ((((9 : K) * c₁ * s)) / ((64 : K) * ((v₂ : K) + (1 : K)))), ((((128 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * s * s + (496 : K) * (v₂ : K) * c₁ * c₁ * s * s + (189 : K) * c₁ * c₁ * s * s)) / ((1536 : K) * ((v₂ : K) + (1 : K))))]⟩,
       ⟨3, 1, [(((-(3 : K))) / ((4 : K) * c₂ * s * ((v₂ : K) + (1 : K)))), ((((27 : K) * c₁)) / ((32 : K) * c₂ * ((v₂ : K) + (1 : K)))), ((((128 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * s + (496 : K) * (v₂ : K) * c₁ * c₁ * s + (189 : K) * c₁ * c₁ * s)) / ((256 : K) * c₂ * ((v₂ : K) + (1 : K))))]⟩,
       ⟨3, -1, [(((-(16 : K) * (v₂ : K) * c₂ * c₂ - (16 : K) * c₂ * c₂)) / ((3 : K))), (((-(64 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₂ * c₂ * s - (158 : K) * (v₂ : K) * c₁ * c₂ * c₂ * s - (94 : K) * c₁ * c₂ * c₂ * s)) / ((3 : K))), (((-(832 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₂ * c₂ * s * s - (3528 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₂ * c₂ * s * s - (4673 : K) * (v₂ : K) * c₁ * c₁ * c₂ * c₂ * s * s - (1977 : K) * c₁ * c₁ * c₂ * c₂ * s * s)) / ((18 : K)))]⟩,
       ⟨3, 0, [(((-(3 : K) * (v₂ : K) * c₁ * c₁ * s - (3 : K) * c₁ * c₁ * s)) / ((2 : K))), (((-(27 : K) * (v₂ : K) * c₁ * c₁ * c₁ * s * s - (27 : K) * c₁ * c₁ * c₁ * s * s)) / ((16 : K))), (((-(8 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s * s * s - (39 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s * s * s - (58 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s * s * s - (27 : K) * c₁ * c₁ * c₁ * c₁ * s * s * s)) / ((8 : K)))]⟩,
       ⟨3, 0, [(1 : K), (((-(7 : K) * c₁ * s)) / ((4 : K)))]⟩,
       ⟨3, 0, [(1 : K), ((((3 : K) * c₁ * s)) / ((4 : K)))]⟩,
       ⟨3, 0, [(1 : K), (((-(3 : K) * c₁ * s)) / ((4 : K)))]⟩,
       ⟨3, 0, [c₁, ((((28 : K) * (v₂ : K) * c₁ * c₁ * s + (35 : K) * c₁ * c₁ * s)) / ((4 : K))), ((((392 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * s * s + (1078 : K) * (v₂ : K) * c₁ * c₁ * c₁ * s * s + (735 : K) * c₁ * c₁ * c₁ * s * s)) / ((16 : K)))]⟩,
       ⟨1, 0, [c₂]⟩,
       ⟨1, 0, [(1 : K)]⟩,
       ⟨1, 0, [c₁]⟩,
       ⟨1, 0, [c₂]⟩,
       ⟨3, 0, [(1 : K), (((-(3 : K) * (v₂ : K) * c₁ * s - (3 : K) * c₁ * s)) / ((2 : K))), ((((18 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * s * s + (45 : K) * (v₂ : K) * c₁ * c₁ * s * s + (27 : K) * c₁ * c₁ * s * s)) / ((16 : K)))]⟩,
       ⟨1, 0, [c₁]⟩,
       ⟨1, 0, [c₂]⟩,
       ⟨3, 0, [(1 : K), ((((3 : K) * (v₂ : K) * c₁ * s + (3 : K) * c₁ * s)) / ((2 : K))), ((((18 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * s * s + (45 : K) * (v₂ : K) * c₁ * c₁ * s * s + (27 : K) * c₁ * c₁ * s * s)) / ((16 : K)))]⟩,
       ⟨3, 1, [(((3 : K)) / ((4 : K) * c₂ * s * ((v₂ : K) + (1 : K)))), ((((72 : K) * (v₂ : K) * c₁ + (45 : K) * c₁)) / ((32 : K) * c₂ * ((v₂ : K) + (1 : K)))), ((((736 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * s + (1376 : K) * (v₂ : K) * c₁ * c₁ * s + (819 : K) * c₁ * c₁ * s)) / ((256 : K) * c₂ * ((v₂ : K) + (1 : K))))]⟩,
       ⟨1, 1, [(((3 : K)) / ((4 : K) * c₁ * s * ((v₂ : K) + (1 : K))))]⟩,
       ⟨1, 2, [(((9 : K)) / ((16 : K) * c₁ * c₂ * s * s * ((v₂ : K) + (1 : K)) * ((v₂ : K) + (1 : K))))]⟩,
       ⟨1, 1, [(((-(3 : K) * c₁)) / ((16 : K) * ((v₂ : K) + (1 : K)) * c₂ * c₂))]⟩,
       ⟨3, 0, [(1 : K)]⟩,
       ⟨3, 0, [((((3 : K) * c₁ * c₁)) / ((8 : K) * c₂ * c₂)), ((((9 : K) * (v₂ : K) * c₁ * c₁ * c₁ * s + (9 : K) * c₁ * c₁ * c₁ * s)) / ((16 : K) * c₂ * c₂)), ((((54 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s * s + (135 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s * s + (81 : K) * c₁ * c₁ * c₁ * c₁ * s * s)) / ((128 : K) * c₂ * c₂))]⟩,
       ⟨1, 0, [(((-(3 : K) * c₁ * c₁)) / ((32 : K) * s * ((v₂ : K) + (1 : K)) * c₂ * c₂ * c₂))]⟩,
       ⟨3, 0, [((((3 : K) * c₁ * c₁)) / ((8 : K) * c₂ * c₂))]⟩,
       ⟨1, 1, [(((-(9 : K) * c₁ * c₁ * c₁)) / ((128 : K) * ((v₂ : K) + (1 : K)) * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 2, [((((27 : K) * c₁ * c₁ * c₁)) / ((512 : K) * s * ((v₂ : K) + (1 : K)) * ((v₂ : K) + (1 : K)) * c₂ * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 2, [((((27 : K) * c₁ * c₁ * c₁)) / ((512 : K) * s * ((v₂ : K) + (1 : K)) * ((v₂ : K) + (1 : K)) * c₂ * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 2, [((((27 : K) * c₁ * c₁ * c₁)) / ((512 : K) * s * ((v₂ : K) + (1 : K)) * ((v₂ : K) + (1 : K)) * c₂ * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 3, [((((297 : K) * c₁ * c₁ * c₁ * c₁ * s)) / ((256 : K) * c₂ * c₂ * c₂))]⟩,
       ⟨1, 3, [((((297 : K) * c₁ * c₁ * c₁ * c₁ * s)) / ((256 : K) * c₂ * c₂ * c₂))]⟩,
       ⟨1, 0, [(-(1 : K))]⟩,
       ⟨1, 0, [(-(1 : K))]⟩,
       ⟨1, 1, [(-(22 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₂ * c₂ * s * s - (44 : K) * (v₂ : K) * c₁ * c₂ * c₂ * s * s - (22 : K) * c₁ * c₂ * c₂ * s * s)]⟩,
       ⟨1, 0, [(-(1 : K))]⟩,
       ⟨1, 0, [(-(1 : K))]⟩,
       ⟨1, -1, [(((-(1 : K))) / ((22 : K) * c₁ * c₂ * c₂ * s * s * ((v₂ : K) + (1 : K)) * ((v₂ : K) + (1 : K))))]⟩,
       ⟨⟨1, 2, [(((-(1 : K))) / ((8 : K) * c₁ * ((v₂ : K) + (1 : K))))]⟩, ⟨1, 2, [(((1 : K)) / ((8 : K) * ((v₂ : K) + (1 : K))))]⟩, ⟨1, 1, [(((-(3 : K))) / ((4 : K) * c₁ * c₂ * s * ((v₂ : K) + (1 : K))))]⟩, ⟨1, 1, [(((3 : K)) / ((4 : K) * c₂ * s * ((v₂ : K) + (1 : K))))]⟩⟩,
       ⟨⟨1, 0, [(-(1 : K))]⟩, ⟨1, -2, [(((-(8 : K))) / ((33 : K) * c₁ * ((v₂ : K) + (1 : K)) * s * s))]⟩, ⟨1, 1, [(((-(3 : K))) / ((16 : K) * ((v₂ : K) + (1 : K)) * c₂ * c₂))]⟩, ⟨1, -1, [(((-(1 : K))) / ((22 : K) * c₁ * c₂ * c₂ * s * s * ((v₂ : K) + (1 : K)) * ((v₂ : K) + (1 : K))))]⟩⟩,
       ⟨⟨1, 0, [(-(1 : K))]⟩, ⟨1, 0, [((((3 : K) * (v₂ : K) * c₁ * c₁ * s + (3 : K) * c₁ * c₁ * s)) / ((2 : K)))]⟩, ⟨1, 1, [((((11 : K) * (v₂ : K) * c₁ * s + (11 : K) * c₁ * s)) / ((2 : K)))]⟩, ⟨1, 1, [(((-(33 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * s * s - (66 : K) * (v₂ : K) * c₁ * c₁ * c₁ * s * s - (33 : K) * c₁ * c₁ * c₁ * s * s)) / ((4 : K)))]⟩⟩⟩ := by
  dsimp (config := { zeta := true, beta := true, iota := true, proj := true }) only [B1StepStgCond]
  try generalize h__d5 : (((66 : K) * c₁ * (c₂ * c₂) * (s * s) * ((v₂ : K) * (v₂ : K))) + ((132 : K) * c₁ * (c₂ * c₂) * (s * s) * (v₂ : K)) + ((66 : K) * c₁ * (c₂ * c₂) * (s * s)) - (1 : K)) = d__5 at *
  try generalize h__d2 : (((11 : K) * c₁ * (c₂ * c₂) * (s * s) * ((v₂ : K) * (v₂ : K))) + ((22 : K) * c₁ * (c₂ * c₂) * (s * s) * (v₂ : K)) + ((11 : K) * c₁ * (c₂ * c₂) * (s * s)) + (1 : K)) = d__2 at *
  try generalize h__d3 : (((33 : K) * c₁ * (c₂ * c₂) * (s * s) * ((v₂ : K) * (v₂ : K))) + ((66 : K) * c₁ * (c₂ * c₂) * (s * s) * (v₂ : K)) + ((33 : K) * c₁ * (c₂ * c₂) * (s * s)) - (2 : K)) = d__3 at *
  try generalize h__d4 : (((44 : K) * c₁ * (c₂ * c₂) * (s * s) * ((v₂ : K) * (v₂ : K))) + ((88 : K) * c₁ * (c₂ * c₂) * (s * s) * (v₂ : K)) + ((44 : K) * c₁ * (c₂ * c₂) * (s * s)) + (1 : K)) = d__4 at *
  try generalize h__d6 : (((9 : K) * s) - (2 : K)) = d__6 at *
  try generalize h__d1 : ((v₂ : K) + (1 : K)) = d__1 at *
  refine ⟨⟨by omega, by omega, by omega, by omega, by omega, by omega,
      by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
      by omega, by omega, by omega, by omega⟩,
     ⟨by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero ((by norm_num : (3 : K) ≠ 0)) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (4 : K) ≠ 0)) hc1) hc2) hs) hv_nz1))⟩, by b1_jp,
      (by b1_om), by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero ((by norm_num : (-1 : K) ≠ 0)) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (4 : K) ≠ 0)) hs) hv_nz1) hc2) hc2))⟩, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero ((by norm_num : (-3 : K) ≠ 0)) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (16 : K) ≠ 0)) hc2) hs) hv_nz1))⟩, by b1_jp,
      (by b1_om), by b1_jp⟩,
     ⟨⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero ((by norm_num : (-9 : K) ≠ 0)) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (256 : K) ≠ 0)) hs) hv_nz1) hv_nz1) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero ((by norm_num : (-9 : K) ≠ 0)) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (256 : K) ≠ 0)) hs) hv_nz1) hv_nz1) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero ((by norm_num : (-9 : K) ≠ 0)) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (256 : K) ≠ 0)) hs) hv_nz1) hv_nz1) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero ((by norm_num : (-3 : K) ≠ 0)) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (32 : K) ≠ 0)) hc1) hc2) hs) hv_nz1) hv_nz1)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero ((by norm_num : (-3 : K) ≠ 0)) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (32 : K) ≠ 0)) hc1) hc2) hs) hv_nz1) hv_nz1)), by b1_om, by b1_om, by b1_eq⟩,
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
      ⟨by b1_om, by b1_om, by b1_om, by b1_zto, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (297 : K) ≠ 0)) hs) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (256 : K) ≠ 0)) hc2) hc2) hc2))⟩, by b1_jp,
      (by b1_om), by b1_jp⟩,
     ⟨⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-27 : K) ≠ 0)) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (512 : K) ≠ 0)) hs) hv_nz1) hv_nz1) hc2) hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-27 : K) ≠ 0)) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (512 : K) ≠ 0)) hs) hv_nz1) hv_nz1) hc2) hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-27 : K) ≠ 0)) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (512 : K) ≠ 0)) hs) hv_nz1) hv_nz1) hc2) hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (by norm_num : (-1 : K) ≠ 0), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (by norm_num : (-1 : K) ≠ 0), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-22 : K) ≠ 0)) hc1) hc2) hc2) hs) hs) hv_nz1) hv_nz1, by b1_om, by b1_om, by b1_eq⟩,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp⟩⟩

set_option linter.unusedVariables false in
set_option maxHeartbeats 6000000 in
private theorem cHD3_Bp_eq2_L2_cond {K : Type u} [Field K] [CharZero K]
    (v₁ v₂ v₃ : ℤ) {c₁ c₂ s : K}
    (hc1 : c₁ ≠ 0) (hc2 : c₂ ≠ 0) (hs : s ≠ 0)
    (hv1 : v₁ = -4 * v₂ - 5)
    (hv2 : 0 ≤ v₂)
    (hv3 : v₃ = -2 * v₂ - 2)
    (hv_nz1 : ((v₂ : K) + (1 : K)) ≠ 0)
    (hs_nz1 : (((11 : K) * c₁ * (c₂ * c₂) * (s * s) * ((v₂ : K) * (v₂ : K))) + ((22 : K) * c₁ * (c₂ * c₂) * (s * s) * (v₂ : K)) + ((11 : K) * c₁ * (c₂ * c₂) * (s * s)) + (1 : K)) ≠ 0)
    (hs_nz2 : (((33 : K) * c₁ * (c₂ * c₂) * (s * s) * ((v₂ : K) * (v₂ : K))) + ((66 : K) * c₁ * (c₂ * c₂) * (s * s) * (v₂ : K)) + ((33 : K) * c₁ * (c₂ * c₂) * (s * s)) - (2 : K)) ≠ 0)
    (hs_nz3 : (((44 : K) * c₁ * (c₂ * c₂) * (s * s) * ((v₂ : K) * (v₂ : K))) + ((88 : K) * c₁ * (c₂ * c₂) * (s * s) * (v₂ : K)) + ((44 : K) * c₁ * (c₂ * c₂) * (s * s)) + (1 : K)) ≠ 0)
    (hs_nz4 : (((66 : K) * c₁ * (c₂ * c₂) * (s * s) * ((v₂ : K) * (v₂ : K))) + ((132 : K) * c₁ * (c₂ * c₂) * (s * s) * (v₂ : K)) + ((66 : K) * c₁ * (c₂ * c₂) * (s * s)) - (1 : K)) ≠ 0)
    (hs_nz5 : (((9 : K) * s) - (2 : K)) ≠ 0) :
    B1StepStgCond ⟨.XE (.TL), .XR, .XE (.TL), .XL, .XL, .XE (.TR), .XL, .XR, .XR, .XR, .XR, .XL, .XR, .XL, .XE (.TE 0), .XL⟩ (-4 * v₂ - 5) (v₂) (-2 * v₂ - 2) (c₁) c₂
      ⟨(-v₃), (v₁ + v₂ - v₃ + 2), (-2 * v₂ - 1), (v₁ - v₂)⟩ ⟨(-v₃), (v₁ - v₃ + 1), (-v₁ - 2 * v₂ + v₃ - 2), (-2 * v₂ + v₃ - 2)⟩ ⟨(-v₁ - 1), 0, (-v₂), (v₁ - v₂)⟩
      ⟨⟨1, 1, [((8 : K) * (v₂ : K) * c₁ * s + (8 : K) * c₁ * s)]⟩, ⟨1, 0, [((8 : K) * (v₂ : K) * c₁ * c₂ + (8 : K) * c₁ * c₂)]⟩, ⟨1, 1, [(((-c₁ * s)) / (c₂ * c₂))]⟩, ⟨1, 0, [(((-c₁)) / (c₂))]⟩⟩
      ⟨⟨1, 0, [(-(1 : K))]⟩, ⟨1, -2, [(((-(8 : K))) / ((33 : K) * c₁ * ((v₂ : K) + (1 : K)) * s * s))]⟩, ⟨1, 1, [(((-(3 : K))) / ((16 : K) * ((v₂ : K) + (1 : K)) * c₂ * c₂))]⟩, ⟨1, -1, [(((-(1 : K))) / ((22 : K) * c₁ * c₂ * c₂ * s * s * ((v₂ : K) + (1 : K)) * ((v₂ : K) + (1 : K))))]⟩⟩
      ⟨⟨5, 1, [(3 : K)]⟩, ⟨4, 1, [(-c₁)]⟩, ⟨5, 0, [(((2 : K)) / (c₂))]⟩, ⟨4, 0, [(((-(2 : K) * c₁)) / ((3 : K) * c₂))]⟩⟩
      ⟨(-v₁ - 1), 0, (-2 * v₁ - 2 * v₂ + 2 * v₃ - 3), (-v₁ - 2 * v₂ + 2 * v₃ - 3)⟩ ⟨(v₁ - 2 * v₃ + 1), (2 * v₁ + 2 * v₂ - 2 * v₃ + 4), (-3 * v₂ - 2), (v₁ - v₂)⟩ ⟨(v₁ + v₂ - 2 * v₃ + 2), (v₁ - v₃ + 1), (-v₂), (-2 * v₂ + v₃ - 2)⟩
      ⟨⟨1, 1, [(((-(8 : K) * (v₂ : K) * c₁ * c₁ * s - (8 : K) * c₁ * c₁ * s)) / (c₂))]⟩,
       ⟨1, -1, [(((1 : K)) / ((22 : K) * c₁ * c₂ * c₂ * s * s * ((v₂ : K) + (1 : K)) * ((v₂ : K) + (1 : K))))]⟩,
       ⟨1, 1, [(((-(2 : K) * c₁)) / (c₂))]⟩,
       ⟨1, 1, [(-(8 : K) * (v₂ : K) * c₁ * s - (8 : K) * c₁ * s)]⟩,
       ⟨1, 2, [(((-(3 : K) * c₁ * s)) / (c₂ * c₂))]⟩,
       ⟨1, 2, [(((c₁ * c₁ * s)) / (c₂ * c₂ * c₂))]⟩,
       ⟨1, 0, [(((-(2 : K) * c₁)) / (c₂ * c₂))]⟩,
       ⟨1, -1, [(((1 : K)) / ((33 : K) * s * s * ((v₂ : K) + (1 : K)) * ((v₂ : K) + (1 : K)) * c₂ * c₂ * c₂))]⟩,
       ⟨1, 2, [((((24 : K) * (v₂ : K) * c₁ * c₁ * s + (24 : K) * c₁ * c₁ * s)) / (c₂))]⟩,
       ⟨1, 0, [(((-c₁)) / ((11 : K) * s * s * ((v₂ : K) + (1 : K)) * ((v₂ : K) + (1 : K)) * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, -1, [(((-(8 : K) * c₁)) / ((33 : K) * ((v₂ : K) + (1 : K)) * c₂ * c₂ * s * s))]⟩,
       ⟨1, 1, [(((-(4 : K) * c₁)) / ((11 : K) * s * ((v₂ : K) + (1 : K)) * c₂ * c₂))]⟩,
       ⟨1, -1, [(((-(8 : K))) / ((11 : K) * c₂ * ((v₂ : K) + (1 : K)) * s * s))]⟩,
       ⟨1, 1, [((((8 : K) * c₁ * c₁)) / ((11 : K) * s * ((v₂ : K) + (1 : K)) * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 0, [(-(8 : K) * (v₂ : K) * c₁ * c₂ - (8 : K) * c₁ * c₂)]⟩,
       ⟨1, 1, [(((-(3 : K) * c₁)) / (c₂))]⟩,
       ⟨1, -2, [(((c₂ * c₂ * c₂)) / (s * c₁ * c₁))]⟩,
       ⟨1, -1, [(((-(1 : K))) / ((66 : K) * c₁ * c₂ * s * s * ((v₂ : K) + (1 : K)) * ((v₂ : K) + (1 : K))))]⟩,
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
       ⟨1, 1, [(-(8 : K) * (v₂ : K) * c₁ * s - (8 : K) * c₁ * s)]⟩,
       ⟨1, 2, [(((-(24 : K) * (v₂ : K) * c₁ * c₁ * s - (24 : K) * c₁ * c₁ * s)) / (c₂))]⟩,
       ⟨1, 2, [(((c₁ * c₁ * c₁ * s)) / (c₂ * c₂ * c₂))]⟩,
       ⟨1, 2, [(((c₁ * c₁ * s)) / (c₂ * c₂))]⟩,
       ⟨1, -1, [(((1 : K)) / ((33 : K) * s * s * ((v₂ : K) + (1 : K)) * ((v₂ : K) + (1 : K)) * c₂ * c₂ * c₂))]⟩,
       ⟨1, -1, [(((-(2 : K) * c₁)) / ((33 : K) * s * s * ((v₂ : K) + (1 : K)) * ((v₂ : K) + (1 : K)) * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 0, [(((-(2 : K) * c₁ * c₁)) / (c₂ * c₂))]⟩,
       ⟨1, 2, [(((-(2 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s)) / (c₂ * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 2, [(((-c₁ * c₁ * c₁ * c₁)) / ((11 : K) * s * ((v₂ : K) + (1 : K)) * ((v₂ : K) + (1 : K)) * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 4, [(((-(6 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s)) / (c₂ * c₂ * c₂ * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 3, [((((6 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s)) / (c₂ * c₂ * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 2, [((((66 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₂ * c₂ * s * s + (132 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₂ * c₂ * s * s + (66 : K) * c₁ * c₁ * c₁ * c₁ * c₂ * c₂ * s * s - c₁ * c₁ * c₁)) / ((11 : K) * s * ((v₂ : K) + (1 : K)) * ((v₂ : K) + (1 : K)) * c₂ * c₂ * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 2, [((((66 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₂ * c₂ * s * s + (132 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₂ * c₂ * s * s + (66 : K) * c₁ * c₁ * c₁ * c₁ * c₂ * c₂ * s * s - c₁ * c₁ * c₁)) / ((11 : K) * s * ((v₂ : K) + (1 : K)) * ((v₂ : K) + (1 : K)) * c₂ * c₂ * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 2, [(-(66 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * s * s * s - (132 : K) * (v₂ : K) * c₁ * c₁ * c₁ * s * s * s - (66 : K) * c₁ * c₁ * c₁ * s * s * s)]⟩,
       ⟨1, 1, [((66 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₂ * s * s + (132 : K) * (v₂ : K) * c₁ * c₁ * c₂ * s * s + (66 : K) * c₁ * c₁ * c₂ * s * s)]⟩,
       ⟨1, 0, [((((66 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₂ * c₂ * c₂ * s * s + (132 : K) * (v₂ : K) * c₁ * c₂ * c₂ * c₂ * s * s + (66 : K) * c₁ * c₂ * c₂ * c₂ * s * s - c₂)) / (c₁))]⟩,
       ⟨1, -2, [(((-(1 : K))) / ((66 : K) * ((v₂ : K) + (1 : K)) * ((v₂ : K) + (1 : K)) * c₁ * c₁ * c₁ * s * s * s))]⟩,
       ⟨1, -1, [(((1 : K)) / ((66 : K) * c₂ * c₁ * c₁ * s * s * ((v₂ : K) + (1 : K)) * ((v₂ : K) + (1 : K))))]⟩,
       ⟨1, 0, [((c₁) / (c₂ * (((66 : K) * c₁ * (c₂ * c₂) * (s * s) * ((v₂ : K) * (v₂ : K))) + ((132 : K) * c₁ * (c₂ * c₂) * (s * s) * (v₂ : K)) + ((66 : K) * c₁ * (c₂ * c₂) * (s * s)) - (1 : K))))]⟩,
       ⟨⟨1, -1, [(((4 : K)) / ((33 : K) * ((v₂ : K) + (1 : K)) * c₁ * c₁ * s * s))]⟩, ⟨1, -1, [(((-(4 : K))) / ((33 : K) * c₁ * ((v₂ : K) + (1 : K)) * s * s))]⟩, ⟨1, 0, [(((1 : K)) / ((22 : K) * c₁ * c₁ * c₂ * c₂ * s * s * ((v₂ : K) + (1 : K)) * ((v₂ : K) + (1 : K))))]⟩, ⟨1, 0, [(((-(1 : K))) / ((22 : K) * c₁ * c₂ * c₂ * s * s * ((v₂ : K) + (1 : K)) * ((v₂ : K) + (1 : K))))]⟩⟩,
       ⟨⟨1, 2, [(-(66 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * s * s * s - (132 : K) * (v₂ : K) * c₁ * c₁ * c₁ * s * s * s - (66 : K) * c₁ * c₁ * c₁ * s * s * s)]⟩, ⟨1, 0, [(((-(66 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₂ * c₂ * s * s - (132 : K) * (v₂ : K) * c₁ * c₁ * c₂ * c₂ * s * s - (66 : K) * c₁ * c₁ * c₂ * c₂ * s * s)) / ((((66 : K) * c₁ * (c₂ * c₂) * (s * s) * ((v₂ : K) * (v₂ : K))) + ((132 : K) * c₁ * (c₂ * c₂) * (s * s) * (v₂ : K)) + ((66 : K) * c₁ * (c₂ * c₂) * (s * s)) - (1 : K))))]⟩, ⟨1, 2, [(((c₁ * c₁ * s)) / (c₂ * c₂ * c₂))]⟩, ⟨1, 0, [((c₁) / (c₂ * (((66 : K) * c₁ * (c₂ * c₂) * (s * s) * ((v₂ : K) * (v₂ : K))) + ((132 : K) * c₁ * (c₂ * c₂) * (s * s) * (v₂ : K)) + ((66 : K) * c₁ * (c₂ * c₂) * (s * s)) - (1 : K))))]⟩⟩,
       ⟨⟨1, 1, [((66 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₂ * s * s + (132 : K) * (v₂ : K) * c₁ * c₁ * c₂ * s * s + (66 : K) * c₁ * c₁ * c₂ * s * s)]⟩, ⟨1, 0, [(-c₁)]⟩, ⟨1, 0, [(((-(132 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₂ * c₂ * s * s - (264 : K) * (v₂ : K) * c₁ * c₂ * c₂ * s * s - (132 : K) * c₁ * c₂ * c₂ * s * s + (2 : K))) / (c₂))]⟩, ⟨1, -1, [((((66 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₂ * c₂ * s * s + (132 : K) * (v₂ : K) * c₁ * c₂ * c₂ * s * s + (66 : K) * c₁ * c₂ * c₂ * s * s - (1 : K))) / ((33 : K) * c₁ * c₂ * c₂ * s * s * ((v₂ : K) + (1 : K)) * ((v₂ : K) + (1 : K))))]⟩⟩⟩ := by
  dsimp (config := { zeta := true, beta := true, iota := true, proj := true }) only [B1StepStgCond]
  try generalize h__d5 : (((66 : K) * c₁ * (c₂ * c₂) * (s * s) * ((v₂ : K) * (v₂ : K))) + ((132 : K) * c₁ * (c₂ * c₂) * (s * s) * (v₂ : K)) + ((66 : K) * c₁ * (c₂ * c₂) * (s * s)) - (1 : K)) = d__5 at *
  try generalize h__d2 : (((11 : K) * c₁ * (c₂ * c₂) * (s * s) * ((v₂ : K) * (v₂ : K))) + ((22 : K) * c₁ * (c₂ * c₂) * (s * s) * (v₂ : K)) + ((11 : K) * c₁ * (c₂ * c₂) * (s * s)) + (1 : K)) = d__2 at *
  try generalize h__d3 : (((33 : K) * c₁ * (c₂ * c₂) * (s * s) * ((v₂ : K) * (v₂ : K))) + ((66 : K) * c₁ * (c₂ * c₂) * (s * s) * (v₂ : K)) + ((33 : K) * c₁ * (c₂ * c₂) * (s * s)) - (2 : K)) = d__3 at *
  try generalize h__d4 : (((44 : K) * c₁ * (c₂ * c₂) * (s * s) * ((v₂ : K) * (v₂ : K))) + ((88 : K) * c₁ * (c₂ * c₂) * (s * s) * (v₂ : K)) + ((44 : K) * c₁ * (c₂ * c₂) * (s * s)) + (1 : K)) = d__4 at *
  try generalize h__d6 : (((9 : K) * s) - (2 : K)) = d__6 at *
  try generalize h__d1 : ((v₂ : K) + (1 : K)) = d__1 at *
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
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero ((by norm_num : (-8 : K) ≠ 0)) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (11 : K) ≠ 0)) hc2) hv_nz1) hs) hs))⟩, by b1_jp,
      (by b1_om), by b1_jp⟩,
     ⟨⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (8 : K) ≠ 0)) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (11 : K) ≠ 0)) hs) hv_nz1) hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (8 : K) ≠ 0)) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (11 : K) ≠ 0)) hs) hv_nz1) hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (8 : K) ≠ 0)) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (11 : K) ≠ 0)) hs) hv_nz1) hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (24 : K) ≠ 0)) hs) hv_nz1) hc1) hc1) (hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (24 : K) ≠ 0)) hs) hv_nz1) hc1) hc1) (hc2)), by b1_om, by b1_om, by b1_eq⟩,
      by b1_jp,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero ((by norm_num : (1 : K) ≠ 0)) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (33 : K) ≠ 0)) hs) hs) hv_nz1) hv_nz1) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩⟩,
     ⟨by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev⟩,
     ⟨by b1_jp, (by b1_om), by b1_jp, by b1_jp,
      by b1_jp, (by b1_om), by b1_jp,
      by b1_jp, by b1_jp, (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_zto, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hc1) hc1) hc1) hs_nz4) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (11 : K) ≠ 0)) hs) hv_nz1) hv_nz1) hc2) hc2) hc2) hc2) hc2) hc2))⟩, by b1_jp,
      (by b1_om), by b1_jp⟩,
     ⟨⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (11 : K) ≠ 0)) hs) hv_nz1) hv_nz1) hc2) hc2) hc2) hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (11 : K) ≠ 0)) hs) hv_nz1) hv_nz1) hc2) hc2) hc2) hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (11 : K) ≠ 0)) hs) hv_nz1) hv_nz1) hc2) hc2) hc2) hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-66 : K) ≠ 0)) hv_nz1) hv_nz1) hc1) hc1) hc1) hs) hs) hs, by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (66 : K) ≠ 0)) hc2) hc1) hc1) hs) hs) hv_nz1) hv_nz1, by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (hc2) hs_nz4) (hc1)), by b1_om, by b1_om, by b1_eq⟩,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp⟩⟩

set_option linter.unusedVariables false in
set_option maxHeartbeats 2400000 in
private theorem cHD3_Bp_eq2_L3_cond {K : Type u} [Field K] [CharZero K]
    (v₁ v₂ v₃ : ℤ) {c₁ c₂ s : K}
    (hc1 : c₁ ≠ 0) (hc2 : c₂ ≠ 0) (hs : s ≠ 0)
    (hv1 : v₁ = -4 * v₂ - 5)
    (hv2 : 0 ≤ v₂)
    (hv3 : v₃ = -2 * v₂ - 2)
    (hv_nz1 : ((v₂ : K) + (1 : K)) ≠ 0)
    (hs_nz1 : (((11 : K) * c₁ * (c₂ * c₂) * (s * s) * ((v₂ : K) * (v₂ : K))) + ((22 : K) * c₁ * (c₂ * c₂) * (s * s) * (v₂ : K)) + ((11 : K) * c₁ * (c₂ * c₂) * (s * s)) + (1 : K)) ≠ 0)
    (hs_nz2 : (((33 : K) * c₁ * (c₂ * c₂) * (s * s) * ((v₂ : K) * (v₂ : K))) + ((66 : K) * c₁ * (c₂ * c₂) * (s * s) * (v₂ : K)) + ((33 : K) * c₁ * (c₂ * c₂) * (s * s)) - (2 : K)) ≠ 0)
    (hs_nz3 : (((44 : K) * c₁ * (c₂ * c₂) * (s * s) * ((v₂ : K) * (v₂ : K))) + ((88 : K) * c₁ * (c₂ * c₂) * (s * s) * (v₂ : K)) + ((44 : K) * c₁ * (c₂ * c₂) * (s * s)) + (1 : K)) ≠ 0)
    (hs_nz4 : (((66 : K) * c₁ * (c₂ * c₂) * (s * s) * ((v₂ : K) * (v₂ : K))) + ((132 : K) * c₁ * (c₂ * c₂) * (s * s) * (v₂ : K)) + ((66 : K) * c₁ * (c₂ * c₂) * (s * s)) - (1 : K)) ≠ 0)
    (hs_nz5 : (((9 : K) * s) - (2 : K)) ≠ 0) :
    B1StepStgCond ⟨.XE (.TL), .XR, .XE (.TL), .XL, .XL, .XE (.TR), .XL, .XL, .XR, .XE (.TE 0), .XE (.TE 0), .XL, .XL, .XE (.TE 0), .XL, .XE (.TE 0)⟩ (-4 * v₂ - 5) (v₂) (-2 * v₂ - 2) (c₁) c₂
      ⟨(-v₃), (v₁ - v₃ + 1), (-v₂), (v₁ - v₂)⟩ ⟨(-v₃), (2 * v₁ - 2 * v₃ + 2), 1, (2 * v₁ - v₃ + 2)⟩ ⟨(v₁ + v₂ - 2 * v₃ + 2), (v₁ - v₃ + 1), (-v₂), (-2 * v₂ + v₃ - 2)⟩
      ⟨⟨1, 1, [((4 : K) * (v₂ : K) * c₁ * s + (4 : K) * c₁ * s)]⟩, ⟨1, 1, [(((-(8 : K) * (v₂ : K) * c₁ * c₁ * s - (8 : K) * c₁ * c₁ * s)) / ((3 : K)))]⟩, ⟨1, 0, [(((1 : K)) / ((2 : K) * c₂))]⟩, ⟨1, 0, [(((-c₁)) / ((3 : K) * c₂))]⟩⟩
      ⟨⟨1, 0, [(-(1 : K))]⟩, ⟨1, 0, [((((3 : K) * (v₂ : K) * c₁ * c₁ * s + (3 : K) * c₁ * c₁ * s)) / ((2 : K)))]⟩, ⟨1, 1, [((((11 : K) * (v₂ : K) * c₁ * s + (11 : K) * c₁ * s)) / ((2 : K)))]⟩, ⟨1, 1, [(((-(33 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * s * s - (66 : K) * (v₂ : K) * c₁ * c₁ * c₁ * s * s - (33 : K) * c₁ * c₁ * c₁ * s * s)) / ((4 : K)))]⟩⟩
      ⟨⟨1, 1, [((66 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₂ * s * s + (132 : K) * (v₂ : K) * c₁ * c₁ * c₂ * s * s + (66 : K) * c₁ * c₁ * c₂ * s * s)]⟩, ⟨1, 0, [(-c₁)]⟩, ⟨1, 0, [(((-(132 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₂ * c₂ * s * s - (264 : K) * (v₂ : K) * c₁ * c₂ * c₂ * s * s - (132 : K) * c₁ * c₂ * c₂ * s * s + (2 : K))) / (c₂))]⟩, ⟨1, -1, [((((66 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₂ * c₂ * s * s + (132 : K) * (v₂ : K) * c₁ * c₂ * c₂ * s * s + (66 : K) * c₁ * c₂ * c₂ * s * s - (1 : K))) / ((33 : K) * c₁ * c₂ * c₂ * s * s * ((v₂ : K) + (1 : K)) * ((v₂ : K) + (1 : K))))]⟩⟩
      ⟨(-v₁ - v₂ - 2), (v₁ - v₃ + 1), (-v₂), (2 * v₁ - v₃ + 2)⟩ ⟨(v₁ + v₂ - 2 * v₃ + 2), (2 * v₁ + 2 * v₂ - 2 * v₃ + 4), (-2 * v₂ - 1), (v₁ - v₂)⟩ ⟨(-v₃), (v₁ - v₃ + 1), (-v₂), (v₁ - v₂)⟩
      ⟨⟨1, 1, [(((-(4 : K) * (v₂ : K) * c₁ * c₁ * s - (4 : K) * c₁ * c₁ * s)) / ((3 : K) * c₂))]⟩,
       ⟨1, 1, [((((33 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * s * s + (66 : K) * (v₂ : K) * c₁ * c₁ * c₁ * s * s + (33 : K) * c₁ * c₁ * c₁ * s * s)) / ((4 : K)))]⟩,
       ⟨1, 0, [((((132 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₂ * c₂ * s * s + (264 : K) * (v₂ : K) * c₁ * c₁ * c₂ * c₂ * s * s + (132 : K) * c₁ * c₁ * c₂ * c₂ * s * s - (2 : K) * c₁)) / (c₂))]⟩,
       ⟨1, 1, [(-(4 : K) * (v₂ : K) * c₁ * s - (4 : K) * c₁ * s)]⟩,
       ⟨1, 1, [((33 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * s * s + (66 : K) * (v₂ : K) * c₁ * c₁ * s * s + (33 : K) * c₁ * c₁ * s * s)]⟩,
       ⟨1, 1, [((((132 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₂ * c₂ * s * s + (264 : K) * (v₂ : K) * c₁ * c₁ * c₂ * c₂ * s * s + (132 : K) * c₁ * c₁ * c₂ * c₂ * s * s - (2 : K) * c₁)) / ((3 : K) * c₂ * c₂))]⟩,
       ⟨1, 0, [((((132 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₂ * c₂ * s * s + (264 : K) * (v₂ : K) * c₁ * c₁ * c₂ * c₂ * s * s + (132 : K) * c₁ * c₁ * c₂ * c₂ * s * s - (2 : K) * c₁)) / ((3 : K) * c₂ * c₂))]⟩,
       ⟨1, 0, [(((-(66 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂ * c₂ * s * s - (132 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂ * c₂ * s * s - (66 : K) * c₁ * c₁ * c₁ * c₂ * c₂ * s * s + c₁ * c₁)) / ((4 : K) * c₂ * c₂))]⟩,
       ⟨1, 2, [((88 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s * s * s + (264 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s * s * s + (264 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s * s * s + (88 : K) * c₁ * c₁ * c₁ * c₁ * s * s * s)]⟩,
       ⟨1, 1, [((((726 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ * c₂ * s * s * s * s + (2904 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ * c₂ * s * s * s * s + (4356 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ * c₂ * s * s * s * s - (11 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s + (2904 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ * c₂ * s * s * s * s - (22 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s + (726 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ * c₂ * s * s * s * s - (11 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s)) / ((2 : K) * c₂ * c₂))]⟩,
       ⟨1, 1, [(((-(132 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ * c₂ * s * s * s - (396 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ * c₂ * s * s * s - (396 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ * c₂ * s * s * s + (2 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s - (132 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ * c₂ * s * s * s + (2 : K) * c₁ * c₁ * c₁ * c₁ * s)) / ((3 : K) * c₂ * c₂))]⟩,
       ⟨1, 2, [(-(33 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s - (99 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s - (99 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s - (33 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s)]⟩,
       ⟨1, 1, [((33 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s + (99 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s + (99 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s + (33 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s)]⟩,
       ⟨1, 2, [(((-(1452 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ * c₂ * s * s * s * s * s - (7260 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ * c₂ * s * s * s * s * s - (14520 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ * c₂ * s * s * s * s * s + (22 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s - (14520 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ * c₂ * s * s * s * s * s + (66 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s - (7260 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ * c₂ * s * s * s * s * s + (66 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s - (1452 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ * c₂ * s * s * s * s * s + (22 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s)) / (c₂ * c₂))]⟩,
       ⟨1, 1, [((((8 : K) * (v₂ : K) * c₁ * c₁ * s + (8 : K) * c₁ * c₁ * s)) / ((3 : K)))]⟩,
       ⟨1, 1, [(-(22 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * s * s - (44 : K) * (v₂ : K) * c₁ * c₁ * c₁ * s * s - (22 : K) * c₁ * c₁ * c₁ * s * s)]⟩,
       ⟨1, -1, [((((3 : K) * c₂ * c₂)) / ((2 : K) * c₁ * (((66 : K) * c₁ * (c₂ * c₂) * (s * s) * ((v₂ : K) * (v₂ : K))) + ((132 : K) * c₁ * (c₂ * c₂) * (s * s) * (v₂ : K)) + ((66 : K) * c₁ * (c₂ * c₂) * (s * s)) - (1 : K))))]⟩,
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
       ⟨1, 1, [((33 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * s * s + (66 : K) * (v₂ : K) * c₁ * c₁ * c₁ * s * s + (33 : K) * c₁ * c₁ * c₁ * s * s)]⟩,
       ⟨1, 1, [((33 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₂ * s * s + (66 : K) * (v₂ : K) * c₁ * c₁ * c₂ * s * s + (33 : K) * c₁ * c₁ * c₂ * s * s)]⟩,
       ⟨1, 2, [((726 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ * s * s * s * s + (2904 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ * s * s * s * s + (4356 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ * s * s * s * s + (2904 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ * s * s * s * s + (726 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ * s * s * s * s)]⟩,
       ⟨1, 1, [((((132 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂ * c₂ * s * s + (264 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂ * c₂ * s * s + (132 : K) * c₁ * c₁ * c₁ * c₂ * c₂ * s * s - (2 : K) * c₁ * c₁)) / ((3 : K) * c₂ * c₂))]⟩,
       ⟨1, 1, [((((132 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₂ * c₂ * s * s + (264 : K) * (v₂ : K) * c₁ * c₁ * c₂ * c₂ * s * s + (132 : K) * c₁ * c₁ * c₂ * c₂ * s * s - (2 : K) * c₁)) / ((3 : K) * c₂))]⟩,
       ⟨1, 0, [(((-(66 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂ * c₂ * s * s - (132 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂ * c₂ * s * s - (66 : K) * c₁ * c₁ * c₁ * c₂ * c₂ * s * s + c₁ * c₁)) / ((4 : K) * c₂ * c₂))]⟩,
       ⟨1, 0, [(((-(4356 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ * c₂ * c₂ * c₂ * s * s * s * s - (17424 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ * c₂ * c₂ * c₂ * s * s * s * s - (26136 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ * c₂ * c₂ * c₂ * s * s * s * s + (132 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₂ * c₂ * s * s - (17424 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ * c₂ * c₂ * c₂ * s * s * s * s + (264 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₂ * c₂ * s * s - (4356 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ * c₂ * c₂ * c₂ * s * s * s * s + (132 : K) * c₁ * c₁ * c₁ * c₁ * c₂ * c₂ * s * s - c₁ * c₁ * c₁)) / ((6 : K) * c₂ * c₂ * c₂))]⟩,
       ⟨1, 0, [((((330 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂ * c₂ * s * s + (660 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂ * c₂ * s * s + (330 : K) * c₁ * c₁ * c₁ * c₂ * c₂ * s * s - (5 : K) * c₁ * c₁)) / ((12 : K) * c₂ * c₂))]⟩,
       ⟨1, 1, [((((191664 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ * s * s * s * s * s * s + (1149984 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ * s * s * s * s * s * s + (2874960 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ * s * s * s * s * s * s - (1452 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ * c₂ * c₂ * c₂ * s * s * s * s + (3833280 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ * s * s * s * s * s * s - (5808 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ * c₂ * c₂ * c₂ * s * s * s * s + (2874960 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ * s * s * s * s * s * s - (8712 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ * c₂ * c₂ * c₂ * s * s * s * s - (88 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ * c₂ * s * s + (1149984 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ * s * s * s * s * s * s - (5808 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ * c₂ * c₂ * c₂ * s * s * s * s - (176 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ * c₂ * s * s + (191664 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ * s * s * s * s * s * s - (1452 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ * c₂ * c₂ * c₂ * s * s * s * s - (88 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ * c₂ * s * s + c₁ * c₁ * c₁ * c₁)) / ((6 : K) * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 2, [((((47916 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ * c₂ * c₂ * c₂ * s * s * s * s * s * s + (287496 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ * c₂ * c₂ * c₂ * s * s * s * s * s * s + (718740 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ * c₂ * c₂ * c₂ * s * s * s * s * s * s - (1452 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ * c₂ * s * s * s * s + (958320 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ * c₂ * c₂ * c₂ * s * s * s * s * s * s - (5808 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ * c₂ * s * s * s * s + (718740 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ * c₂ * c₂ * c₂ * s * s * s * s * s * s - (8712 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ * c₂ * s * s * s * s + (11 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s + (287496 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ * c₂ * c₂ * c₂ * s * s * s * s * s * s - (5808 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ * c₂ * s * s * s * s + (22 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s + (47916 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ * c₂ * c₂ * c₂ * s * s * s * s * s * s - (1452 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ * c₂ * s * s * s * s + (11 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s)) / ((3 : K) * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 3, [((((527076 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ * c₂ * c₂ * c₂ * s * s * s * s * s * s * s * s + (4216608 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ * c₂ * c₂ * c₂ * s * s * s * s * s * s * s * s + (14758128 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ * c₂ * c₂ * c₂ * s * s * s * s * s * s * s * s - (15972 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ * c₂ * s * s * s * s * s * s + (29516256 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ * c₂ * c₂ * c₂ * s * s * s * s * s * s * s * s - (95832 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ * c₂ * s * s * s * s * s * s + (36895320 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ * c₂ * c₂ * c₂ * s * s * s * s * s * s * s * s - (239580 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ * c₂ * s * s * s * s * s * s + (121 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s + (29516256 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ * c₂ * c₂ * c₂ * s * s * s * s * s * s * s * s - (319440 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ * c₂ * s * s * s * s * s * s + (484 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s + (14758128 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ * c₂ * c₂ * c₂ * s * s * s * s * s * s * s * s - (239580 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ * c₂ * s * s * s * s * s * s + (726 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s + (4216608 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ * c₂ * c₂ * c₂ * s * s * s * s * s * s * s * s - (95832 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ * c₂ * s * s * s * s * s * s + (484 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s + (527076 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ * c₂ * c₂ * c₂ * s * s * s * s * s * s * s * s - (15972 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ * c₂ * s * s * s * s * s * s + (121 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s)) / (c₂ * c₂ * c₂))]⟩,
       ⟨1, 2, [(((-(527076 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ * s * s * s * s * s * s * s * s - (4216608 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ * s * s * s * s * s * s * s * s - (14758128 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ * s * s * s * s * s * s * s * s - (31944 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ * c₂ * c₂ * c₂ * s * s * s * s * s * s - (29516256 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ * s * s * s * s * s * s * s * s - (191664 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ * c₂ * c₂ * c₂ * s * s * s * s * s * s - (36895320 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ * s * s * s * s * s * s * s * s - (479160 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ * c₂ * c₂ * c₂ * s * s * s * s * s * s + (1331 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ * c₂ * s * s * s * s - (29516256 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ * s * s * s * s * s * s * s * s - (638880 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ * c₂ * c₂ * c₂ * s * s * s * s * s * s + (5324 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ * c₂ * s * s * s * s - (14758128 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ * s * s * s * s * s * s * s * s - (479160 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ * c₂ * c₂ * c₂ * s * s * s * s * s * s + (7986 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ * c₂ * s * s * s * s - (11 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (4216608 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ * s * s * s * s * s * s * s * s - (191664 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ * c₂ * c₂ * c₂ * s * s * s * s * s * s + (5324 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ * c₂ * s * s * s * s - (22 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (527076 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ * s * s * s * s * s * s * s * s - (31944 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ * c₂ * c₂ * c₂ * s * s * s * s * s * s + (1331 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ * c₂ * s * s * s * s - (11 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s)) / ((3 : K) * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 2, [((((47916 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ * c₂ * c₂ * c₂ * s * s * s * s * s * s + (287496 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ * c₂ * c₂ * c₂ * s * s * s * s * s * s + (718740 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ * c₂ * c₂ * c₂ * s * s * s * s * s * s - (1452 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ * c₂ * s * s * s * s + (958320 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ * c₂ * c₂ * c₂ * s * s * s * s * s * s - (5808 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ * c₂ * s * s * s * s + (718740 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ * c₂ * c₂ * c₂ * s * s * s * s * s * s - (8712 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ * c₂ * s * s * s * s + (11 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s + (287496 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ * c₂ * c₂ * c₂ * s * s * s * s * s * s - (5808 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ * c₂ * s * s * s * s + (22 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s + (47916 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ * c₂ * c₂ * c₂ * s * s * s * s * s * s - (1452 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ * c₂ * s * s * s * s + (11 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s)) / ((3 : K) * c₂ * c₂ * c₂))]⟩,
       ⟨1, 2, [((((23958 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ * c₂ * c₂ * c₂ * s * s * s * s * s * s + (143748 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ * c₂ * c₂ * c₂ * s * s * s * s * s * s + (359370 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ * c₂ * c₂ * c₂ * s * s * s * s * s * s - (1815 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ * c₂ * s * s * s * s + (479160 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ * c₂ * c₂ * c₂ * s * s * s * s * s * s - (7260 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ * c₂ * s * s * s * s + (359370 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ * c₂ * c₂ * c₂ * s * s * s * s * s * s - (10890 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ * c₂ * s * s * s * s + (22 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s + (143748 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ * c₂ * c₂ * c₂ * s * s * s * s * s * s - (7260 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ * c₂ * s * s * s * s + (44 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s + (23958 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ * c₂ * c₂ * c₂ * s * s * s * s * s * s - (1815 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ * c₂ * s * s * s * s + (22 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s)) / ((6 : K) * c₂ * c₂ * c₂))]⟩,
       ⟨1, 1, [(-(33 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₂ * s * s - (66 : K) * (v₂ : K) * c₁ * c₁ * c₂ * s * s - (33 : K) * c₁ * c₁ * c₂ * s * s)]⟩,
       ⟨1, 0, [((11 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₂ * c₂ * s * s + (22 : K) * (v₂ : K) * c₁ * c₂ * c₂ * s * s + (11 : K) * c₁ * c₂ * c₂ * s * s + (1 : K))]⟩,
       ⟨1, 0, [(((-(33 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₂ * c₂ * c₂ * s * s - (66 : K) * (v₂ : K) * c₁ * c₂ * c₂ * c₂ * s * s - (33 : K) * c₁ * c₂ * c₂ * c₂ * s * s + (2 : K) * c₂)) / ((2 : K) * c₁ * (((66 : K) * c₁ * (c₂ * c₂) * (s * s) * ((v₂ : K) * (v₂ : K))) + ((132 : K) * c₁ * (c₂ * c₂) * (s * s) * (v₂ : K)) + ((66 : K) * c₁ * (c₂ * c₂) * (s * s)) - (1 : K))))]⟩,
       ⟨1, -1, [(((-(1 : K))) / ((33 : K) * c₂ * c₁ * c₁ * s * s * ((v₂ : K) + (1 : K)) * ((v₂ : K) + (1 : K))))]⟩,
       ⟨1, 0, [(((1 : K)) / ((((11 : K) * c₁ * (c₂ * c₂) * (s * s) * ((v₂ : K) * (v₂ : K))) + ((22 : K) * c₁ * (c₂ * c₂) * (s * s) * (v₂ : K)) + ((11 : K) * c₁ * (c₂ * c₂) * (s * s)) + (1 : K))))]⟩,
       ⟨1, 0, [(((-(132 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₂ * c₂ * s * s - (264 : K) * (v₂ : K) * c₁ * c₁ * c₂ * c₂ * s * s - (132 : K) * c₁ * c₁ * c₂ * c₂ * s * s + (2 : K) * c₁)) / (c₂ * (((33 : K) * c₁ * (c₂ * c₂) * (s * s) * ((v₂ : K) * (v₂ : K))) + ((66 : K) * c₁ * (c₂ * c₂) * (s * s) * (v₂ : K)) + ((33 : K) * c₁ * (c₂ * c₂) * (s * s)) - (2 : K))))]⟩,
       ⟨⟨1, 0, [(((4 : K)) / ((33 : K) * c₁ * c₂ * s * ((v₂ : K) + (1 : K))))]⟩, ⟨1, 1, [((((8 : K) * (v₂ : K) * c₁ * c₁ * s + (8 : K) * c₁ * c₁ * s)) / ((3 : K) * (((11 : K) * c₁ * (c₂ * c₂) * (s * s) * ((v₂ : K) * (v₂ : K))) + ((22 : K) * c₁ * (c₂ * c₂) * (s * s) * (v₂ : K)) + ((11 : K) * c₁ * (c₂ * c₂) * (s * s)) + (1 : K))))]⟩, ⟨1, 0, [(((-(1 : K))) / (c₂))]⟩, ⟨1, 1, [(((-(22 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * s * s - (44 : K) * (v₂ : K) * c₁ * c₁ * c₁ * s * s - (22 : K) * c₁ * c₁ * c₁ * s * s)) / ((((11 : K) * c₁ * (c₂ * c₂) * (s * s) * ((v₂ : K) * (v₂ : K))) + ((22 : K) * c₁ * (c₂ * c₂) * (s * s) * (v₂ : K)) + ((11 : K) * c₁ * (c₂ * c₂) * (s * s)) + (1 : K))))]⟩⟩,
       ⟨⟨1, 1, [(-(33 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₂ * s * s - (66 : K) * (v₂ : K) * c₁ * c₁ * c₂ * s * s - (33 : K) * c₁ * c₁ * c₂ * s * s)]⟩, ⟨1, 0, [((((99 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₂ * c₂ * s * s + (198 : K) * (v₂ : K) * c₁ * c₁ * c₂ * c₂ * s * s + (99 : K) * c₁ * c₁ * c₂ * c₂ * s * s)) / ((((33 : K) * c₁ * (c₂ * c₂) * (s * s) * ((v₂ : K) * (v₂ : K))) + ((66 : K) * c₁ * (c₂ * c₂) * (s * s) * (v₂ : K)) + ((33 : K) * c₁ * (c₂ * c₂) * (s * s)) - (2 : K))))]⟩, ⟨1, 1, [((((132 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₂ * c₂ * s * s + (264 : K) * (v₂ : K) * c₁ * c₁ * c₂ * c₂ * s * s + (132 : K) * c₁ * c₁ * c₂ * c₂ * s * s - (2 : K) * c₁)) / ((3 : K) * c₂ * c₂))]⟩, ⟨1, 0, [(((-(132 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₂ * c₂ * s * s - (264 : K) * (v₂ : K) * c₁ * c₁ * c₂ * c₂ * s * s - (132 : K) * c₁ * c₁ * c₂ * c₂ * s * s + (2 : K) * c₁)) / (c₂ * (((33 : K) * c₁ * (c₂ * c₂) * (s * s) * ((v₂ : K) * (v₂ : K))) + ((66 : K) * c₁ * (c₂ * c₂) * (s * s) * (v₂ : K)) + ((33 : K) * c₁ * (c₂ * c₂) * (s * s)) - (2 : K))))]⟩⟩,
       ⟨⟨1, 0, [((11 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₂ * c₂ * s * s + (22 : K) * (v₂ : K) * c₁ * c₂ * c₂ * s * s + (11 : K) * c₁ * c₂ * c₂ * s * s + (1 : K))]⟩, ⟨1, 0, [(((-(33 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₂ * c₂ * s * s - (66 : K) * (v₂ : K) * c₁ * c₁ * c₂ * c₂ * s * s - (33 : K) * c₁ * c₁ * c₂ * c₂ * s * s - (3 : K) * c₁)) / ((8 : K)))]⟩, ⟨1, 0, [(((-(33 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₂ * c₂ * s * s - (66 : K) * (v₂ : K) * c₁ * c₂ * c₂ * s * s - (33 : K) * c₁ * c₂ * c₂ * s * s + (2 : K))) / ((3 : K) * c₂))]⟩, ⟨1, 0, [((((33 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₂ * c₂ * s * s + (66 : K) * (v₂ : K) * c₁ * c₁ * c₂ * c₂ * s * s + (33 : K) * c₁ * c₁ * c₂ * c₂ * s * s - (2 : K) * c₁)) / ((8 : K) * c₂))]⟩⟩⟩ := by
  dsimp (config := { zeta := true, beta := true, iota := true, proj := true }) only [B1StepStgCond]
  try generalize h__d5 : (((66 : K) * c₁ * (c₂ * c₂) * (s * s) * ((v₂ : K) * (v₂ : K))) + ((132 : K) * c₁ * (c₂ * c₂) * (s * s) * (v₂ : K)) + ((66 : K) * c₁ * (c₂ * c₂) * (s * s)) - (1 : K)) = d__5 at *
  try generalize h__d2 : (((11 : K) * c₁ * (c₂ * c₂) * (s * s) * ((v₂ : K) * (v₂ : K))) + ((22 : K) * c₁ * (c₂ * c₂) * (s * s) * (v₂ : K)) + ((11 : K) * c₁ * (c₂ * c₂) * (s * s)) + (1 : K)) = d__2 at *
  try generalize h__d3 : (((33 : K) * c₁ * (c₂ * c₂) * (s * s) * ((v₂ : K) * (v₂ : K))) + ((66 : K) * c₁ * (c₂ * c₂) * (s * s) * (v₂ : K)) + ((33 : K) * c₁ * (c₂ * c₂) * (s * s)) - (2 : K)) = d__3 at *
  try generalize h__d4 : (((44 : K) * c₁ * (c₂ * c₂) * (s * s) * ((v₂ : K) * (v₂ : K))) + ((88 : K) * c₁ * (c₂ * c₂) * (s * s) * (v₂ : K)) + ((44 : K) * c₁ * (c₂ * c₂) * (s * s)) + (1 : K)) = d__4 at *
  try generalize h__d6 : (((9 : K) * s) - (2 : K)) = d__6 at *
  try generalize h__d1 : ((v₂ : K) + (1 : K)) = d__1 at *
  refine ⟨⟨by omega, by omega, by omega, by omega, by omega, by omega,
      by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
      by omega, by omega, by omega, by omega⟩,
     ⟨by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (33 : K) ≠ 0)) hc1) hc1) hs) hs) hv_nz1) hv_nz1⟩, by b1_jp,
      (by b1_om), by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (2 : K) ≠ 0)) hc1) hs_nz4) (mul_ne_zero (mul_ne_zero ((by norm_num : (3 : K) ≠ 0)) hc2) hc2))⟩, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (33 : K) ≠ 0)) hs) hs) hs) hv_nz1) hv_nz1) hv_nz1) hc1) hc1) hc1) hc1) hc1⟩, by b1_jp,
      (by b1_om), by b1_jp⟩,
     ⟨⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-22 : K) ≠ 0)) hv_nz1) hv_nz1) hv_nz1) hs) hs) hs) hc1) hc1) hc1) hc1) hc1) hc1) hs_nz4) (mul_ne_zero (hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-22 : K) ≠ 0)) hv_nz1) hv_nz1) hv_nz1) hs) hs) hs) hc1) hc1) hc1) hc1) hc1) hc1) hs_nz4) (mul_ne_zero (hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-22 : K) ≠ 0)) hv_nz1) hv_nz1) hv_nz1) hs) hs) hs) hc1) hc1) hc1) hc1) hc1) hc1) hs_nz4) (mul_ne_zero (hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (88 : K) ≠ 0)) hs) hs) hs) hv_nz1) hv_nz1) hv_nz1) hc1) hc1) hc1) hc1, by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (88 : K) ≠ 0)) hs) hs) hs) hv_nz1) hv_nz1) hv_nz1) hc1) hc1) hc1) hc1, by b1_om, by b1_om, by b1_eq⟩,
      by b1_jp,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-1 : K) ≠ 0)) hc1) hc1) hs_nz4) (mul_ne_zero (mul_ne_zero ((by norm_num : (4 : K) ≠ 0)) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩⟩,
     ⟨by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev⟩,
     ⟨by b1_jp, (by b1_om), by b1_jp, by b1_jp,
      by b1_jp, (by b1_om), by b1_jp,
      by b1_jp, by b1_jp, ⟨by b1_om, by b1_om, by b1_om, by b1_zto, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (5 : K) ≠ 0)) hc1) hc1) hs_nz4) (mul_ne_zero (mul_ne_zero ((by norm_num : (12 : K) ≠ 0)) hc2) hc2))⟩, by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_zto, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hc1) hc1) hc1) hc1) hs_nz3) hs_nz4) hs_nz4) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (6 : K) ≠ 0)) hc2) hc2) hc2) hc2))⟩, by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_zto, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-11 : K) ≠ 0)) hv_nz1) hv_nz1) hs) hs) hc1) hc1) hc1) hc1) hc1) hc1) hc1) hs_nz1) hs_nz4) hs_nz4) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (3 : K) ≠ 0)) hc2) hc2) hc2) hc2))⟩, by b1_jp,
      (by b1_om), by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_zto, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (11 : K) ≠ 0)) hv_nz1) hv_nz1) hs) hs) hc1) hc1) hc1) hc1) hc1) hc1) hs_nz2) hs_nz4) (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (6 : K) ≠ 0)) hc2) hc2) hc2))⟩, by b1_jp⟩,
     ⟨⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-11 : K) ≠ 0)) hv_nz1) hv_nz1) hs) hs) hc1) hc1) hc1) hc1) hc1) hc1) hc1) hs_nz4) hs_nz4) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (3 : K) ≠ 0)) hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-11 : K) ≠ 0)) hv_nz1) hv_nz1) hs) hs) hc1) hc1) hc1) hc1) hc1) hc1) hc1) hs_nz4) hs_nz4) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (3 : K) ≠ 0)) hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-11 : K) ≠ 0)) hv_nz1) hv_nz1) hs) hs) hc1) hc1) hc1) hc1) hc1) hc1) hc1) hs_nz4) hs_nz4) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (3 : K) ≠ 0)) hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-33 : K) ≠ 0)) hc2) hc1) hc1) hs) hs) hv_nz1) hv_nz1, by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal hs_nz1, by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-1 : K) ≠ 0)) hc2) hs_nz2) (mul_ne_zero (mul_ne_zero ((by norm_num : (2 : K) ≠ 0)) hc1) hs_nz4)), by b1_om, by b1_om, by b1_eq⟩,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp⟩⟩

set_option linter.unusedVariables false in
set_option maxHeartbeats 2400000 in
private theorem cHD3_Bp_eq2_R0_cond {K : Type u} [Field K] [CharZero K]
    (v₁ v₂ v₃ : ℤ) {c₁ c₂ s : K}
    (hc1 : c₁ ≠ 0) (hc2 : c₂ ≠ 0) (hs : s ≠ 0)
    (hv1 : v₁ = -4 * v₂ - 5)
    (hv2 : 0 ≤ v₂)
    (hv3 : v₃ = -2 * v₂ - 2)
    (hv_nz1 : ((v₂ : K) + (1 : K)) ≠ 0)
    (hs_nz1 : (((11 : K) * c₁ * (c₂ * c₂) * (s * s) * ((v₂ : K) * (v₂ : K))) + ((22 : K) * c₁ * (c₂ * c₂) * (s * s) * (v₂ : K)) + ((11 : K) * c₁ * (c₂ * c₂) * (s * s)) + (1 : K)) ≠ 0)
    (hs_nz2 : (((33 : K) * c₁ * (c₂ * c₂) * (s * s) * ((v₂ : K) * (v₂ : K))) + ((66 : K) * c₁ * (c₂ * c₂) * (s * s) * (v₂ : K)) + ((33 : K) * c₁ * (c₂ * c₂) * (s * s)) - (2 : K)) ≠ 0)
    (hs_nz3 : (((44 : K) * c₁ * (c₂ * c₂) * (s * s) * ((v₂ : K) * (v₂ : K))) + ((88 : K) * c₁ * (c₂ * c₂) * (s * s) * (v₂ : K)) + ((44 : K) * c₁ * (c₂ * c₂) * (s * s)) + (1 : K)) ≠ 0)
    (hs_nz4 : (((66 : K) * c₁ * (c₂ * c₂) * (s * s) * ((v₂ : K) * (v₂ : K))) + ((132 : K) * c₁ * (c₂ * c₂) * (s * s) * (v₂ : K)) + ((66 : K) * c₁ * (c₂ * c₂) * (s * s)) - (1 : K)) ≠ 0)
    (hs_nz5 : (((9 : K) * s) - (2 : K)) ≠ 0) :
    B1StepStgCond ⟨.XE (.TL), .XR, .XE (.TL), .XL, .XL, .XE (.TR), .XL, .XL, .XR, .XE (.TE 0), .XE (.TE 0), .XL, .XR, .XL, .XL, .XL⟩ (-4 * v₂ - 5) (v₂) (-2 * v₂ - 2) (c₁) c₂
      ⟨(-v₁ - 1), 0, (-v₂), (v₁ - v₂)⟩ ⟨(-v₁ - 1), 0, (-v₂), (v₁ - v₂)⟩ ⟨(-v₁ - 1), 0, (-v₂), (v₁ - v₂)⟩
      ⟨⟨5, 1, [(2 : K)]⟩, ⟨4, 1, [(-c₁)]⟩, ⟨5, 0, [(((1 : K)) / (c₂))]⟩, ⟨4, 0, [(((-c₁)) / ((2 : K) * c₂))]⟩⟩
      ⟨⟨5, 1, [(3 : K)]⟩, ⟨4, 1, [(((-(3 : K) * c₁)) / ((2 : K)))]⟩, ⟨5, 0, [(((1 : K)) / (c₂))]⟩, ⟨4, 0, [(((-c₁)) / ((2 : K) * c₂))]⟩⟩
      ⟨⟨5, 1, [(3 : K)]⟩, ⟨4, 1, [(-c₁)]⟩, ⟨5, 0, [(((2 : K)) / (c₂))]⟩, ⟨4, 0, [(((-(2 : K) * c₁)) / ((3 : K) * c₂))]⟩⟩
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
       ⟨4, 0, [c₁, ((((8 : K) * (v₂ : K) * c₁ * c₁ + (10 : K) * c₁ * c₁)) / ((3 : K))), ((((32 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ + (88 : K) * (v₂ : K) * c₁ * c₁ * c₁ + (60 : K) * c₁ * c₁ * c₁)) / ((9 : K))), ((((256 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (1152 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (1712 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (840 : K) * c₁ * c₁ * c₁ * c₁)) / ((81 : K)))]⟩,
       ⟨1, 0, [c₂]⟩,
       ⟨1, 0, [(1 : K)]⟩,
       ⟨4, 0, [c₁, (((-(8 : K) * (v₂ : K) * c₁ * c₁ - (10 : K) * c₁ * c₁)) / ((3 : K))), ((((32 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ + (88 : K) * (v₂ : K) * c₁ * c₁ * c₁ + (60 : K) * c₁ * c₁ * c₁)) / ((9 : K))), (((-(256 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (1152 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (1712 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (840 : K) * c₁ * c₁ * c₁ * c₁)) / ((81 : K)))]⟩,
       ⟨4, 0, [c₂, ((((2 : K) * (v₂ : K) * c₁ * c₂)) / ((3 : K))), ((((2 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₂ - (2 : K) * (v₂ : K) * c₁ * c₁ * c₂)) / ((9 : K))), ((((4 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂ - (12 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂ + (8 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂)) / ((81 : K)))]⟩,
       ⟨1, 0, [(1 : K)]⟩,
       ⟨4, 0, [c₁, ((((8 : K) * (v₂ : K) * c₁ * c₁ + (10 : K) * c₁ * c₁)) / ((3 : K))), ((((32 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ + (88 : K) * (v₂ : K) * c₁ * c₁ * c₁ + (60 : K) * c₁ * c₁ * c₁)) / ((9 : K))), ((((256 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (1152 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (1712 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (840 : K) * c₁ * c₁ * c₁ * c₁)) / ((81 : K)))]⟩,
       ⟨4, 0, [c₂, (((-(2 : K) * (v₂ : K) * c₁ * c₂)) / ((3 : K))), ((((2 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₂ - (2 : K) * (v₂ : K) * c₁ * c₁ * c₂)) / ((9 : K))), (((-(4 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂ + (12 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂ - (8 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂)) / ((81 : K)))]⟩,
       ⟨4, 0, [(1 : K), ((((4 : K) * (v₂ : K) * c₁ + (4 : K) * c₁)) / ((3 : K))), ((((8 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ + (20 : K) * (v₂ : K) * c₁ * c₁ + (12 : K) * c₁ * c₁)) / ((9 : K))), ((((32 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ + (144 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ + (208 : K) * (v₂ : K) * c₁ * c₁ * c₁ + (96 : K) * c₁ * c₁ * c₁)) / ((81 : K)))]⟩,
       ⟨4, 1, [((((3 : K) * c₁)) / (c₂)), ((((8 : K) * (v₂ : K) * c₁ * c₁ + (8 : K) * c₁ * c₁)) / (c₂)), ((((32 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ + (72 : K) * (v₂ : K) * c₁ * c₁ * c₁ + (40 : K) * c₁ * c₁ * c₁)) / ((3 : K) * c₂)), ((((256 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (960 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (1184 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (480 : K) * c₁ * c₁ * c₁ * c₁)) / ((27 : K) * c₂))]⟩,
       ⟨1, 1, [(3 : K)]⟩,
       ⟨1, 2, [((((9 : K) * c₁)) / ((2 : K) * c₂))]⟩,
       ⟨4, 1, [(((-(4 : K) * c₁ * c₁)) / ((3 : K) * c₂ * c₂)), ((((32 : K) * (v₂ : K) * c₁ * c₁ * c₁ + (40 : K) * c₁ * c₁ * c₁)) / ((9 : K) * c₂ * c₂)), (((-(128 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (352 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (240 : K) * c₁ * c₁ * c₁ * c₁)) / ((27 : K) * c₂ * c₂)), ((((1024 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (4608 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (6848 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (3360 : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / ((243 : K) * c₂ * c₂))]⟩,
       ⟨4, 1, [(((-(4 : K) * c₁)) / ((3 : K) * c₂)), (((-(8 : K) * (v₂ : K) * c₁ * c₁)) / ((9 : K) * c₂)), (((-(8 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ + (8 : K) * (v₂ : K) * c₁ * c₁ * c₁)) / ((27 : K) * c₂)), (((-(16 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (48 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (32 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁)) / ((243 : K) * c₂))]⟩,
       ⟨4, 0, [(((c₁ * c₁)) / ((3 : K) * c₂ * c₂)), ((((4 : K) * (v₂ : K) * c₁ * c₁ * c₁ + (4 : K) * c₁ * c₁ * c₁)) / ((9 : K) * c₂ * c₂)), ((((8 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (20 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (12 : K) * c₁ * c₁ * c₁ * c₁)) / ((27 : K) * c₂ * c₂)), ((((32 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (144 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (208 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (96 : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / ((243 : K) * c₂ * c₂))]⟩,
       ⟨4, 0, [(((-c₁ * c₁ * c₁)) / ((3 : K) * c₂ * c₂ * c₂)), ((((2 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (2 : K) * c₁ * c₁ * c₁ * c₁)) / ((9 : K) * c₂ * c₂ * c₂)), (((-(2 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (2 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / ((27 : K) * c₂ * c₂ * c₂)), ((((4 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (4 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / ((243 : K) * c₂ * c₂ * c₂))]⟩,
       ⟨4, 0, [(((-(2 : K) * c₁ * c₁)) / ((3 : K) * c₂ * c₂)), (((-(8 : K) * (v₂ : K) * c₁ * c₁ * c₁ - (8 : K) * c₁ * c₁ * c₁)) / ((3 : K) * c₂ * c₂)), (((-(32 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (72 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (40 : K) * c₁ * c₁ * c₁ * c₁)) / ((9 : K) * c₂ * c₂)), (((-(256 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (960 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (1184 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (480 : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / ((81 : K) * c₂ * c₂))]⟩,
       ⟨4, 1, [((((4 : K) * c₁ * c₁ * c₁ * c₁)) / ((9 : K) * c₂ * c₂ * c₂ * c₂)), ((((32 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (24 : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / ((27 : K) * c₂ * c₂ * c₂ * c₂)), (((-(128 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (144 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / ((81 : K) * c₂ * c₂ * c₂ * c₂)), ((((1024 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (4608 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (5600 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (1920 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / ((729 : K) * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨4, 2, [((((2 : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / ((3 : K) * c₂ * c₂ * c₂ * c₂ * c₂)), (((-(8 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (12 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / ((9 : K) * c₂ * c₂ * c₂ * c₂ * c₂)), ((((16 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (72 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (64 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / ((27 : K) * c₂ * c₂ * c₂ * c₂ * c₂)), (((-(64 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (576 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (1232 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (768 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / ((243 : K) * c₂ * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨4, 2, [(((-(4 : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / ((3 : K) * c₂ * c₂ * c₂ * c₂ * c₂)), (((-(64 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (56 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / ((9 : K) * c₂ * c₂ * c₂ * c₂ * c₂)), (((-(256 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (592 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (352 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / ((27 : K) * c₂ * c₂ * c₂ * c₂ * c₂)), (((-(2048 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (11136 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (15904 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (6720 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / ((243 : K) * c₂ * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨4, 2, [(((-(2 : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / ((3 : K) * c₂ * c₂ * c₂ * c₂ * c₂)), (((-(16 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (12 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / ((9 : K) * c₂ * c₂ * c₂ * c₂ * c₂)), ((((64 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (72 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / ((27 : K) * c₂ * c₂ * c₂ * c₂ * c₂)), (((-(512 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (2304 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (2800 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (960 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / ((243 : K) * c₂ * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨4, 2, [((((2 : K) * c₁ * c₁ * c₁ * c₁)) / ((3 : K) * c₂ * c₂ * c₂ * c₂)), ((((12 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (8 : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / ((9 : K) * c₂ * c₂ * c₂ * c₂)), ((((36 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (52 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (24 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / ((27 : K) * c₂ * c₂ * c₂ * c₂)), ((((72 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (168 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (176 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (64 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / ((81 : K) * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨4, 2, [((((2 : K) * c₁ * c₁ * c₁ * c₁)) / ((3 : K) * c₂ * c₂ * c₂ * c₂)), ((((12 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (8 : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / ((9 : K) * c₂ * c₂ * c₂ * c₂)), ((((36 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (52 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (24 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / ((27 : K) * c₂ * c₂ * c₂ * c₂)), ((((72 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (168 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (176 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (64 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / ((81 : K) * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨4, 0, [(2 : K), ((((40 : K) * (v₂ : K) * c₁ + (40 : K) * c₁)) / ((3 : K))), ((((272 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ + (624 : K) * (v₂ : K) * c₁ * c₁ + (352 : K) * c₁ * c₁)) / ((9 : K))), ((((3392 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ + (13248 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ + (16480 : K) * (v₂ : K) * c₁ * c₁ * c₁ + (6624 : K) * c₁ * c₁ * c₁)) / ((81 : K)))]⟩,
       ⟨4, 0, [(1 : K), ((4 : K) * (v₂ : K) * c₁ + (4 : K) * c₁), ((((8 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ + (48 : K) * (v₂ : K) * c₁ * c₁ + (40 : K) * c₁ * c₁)) / ((9 : K))), ((((32 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ + (192 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ + (304 : K) * (v₂ : K) * c₁ * c₁ * c₁ + (144 : K) * c₁ * c₁ * c₁)) / ((27 : K)))]⟩,
       ⟨4, 0, [(((-c₂)) / (c₁)), (((-(10 : K) * (v₂ : K) * c₂ - (10 : K) * c₂)) / ((3 : K))), (((-(50 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₂ - (90 : K) * (v₂ : K) * c₁ * c₂ - (40 : K) * c₁ * c₂)) / ((9 : K))), (((-(500 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₂ - (1200 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₂ - (940 : K) * (v₂ : K) * c₁ * c₁ * c₂ - (240 : K) * c₁ * c₁ * c₂)) / ((81 : K)))]⟩,
       ⟨2, 0, [(((1 : K)) / ((2 : K))), (((-(10 : K) * (v₂ : K) * c₁ - (10 : K) * c₁)) / ((3 : K)))]⟩,
       ⟨2, 0, [(1 : K), (-(4 : K) * (v₂ : K) * c₁ - (4 : K) * c₁)]⟩,
       ⟨4, 0, [(((-c₁)) / (c₂)), ((((10 : K) * (v₂ : K) * c₁ * c₁ + (10 : K) * c₁ * c₁)) / ((3 : K) * c₂)), (((-(50 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ - (110 : K) * (v₂ : K) * c₁ * c₁ * c₁ - (60 : K) * c₁ * c₁ * c₁)) / ((9 : K) * c₂)), ((((500 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (1800 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (2140 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (840 : K) * c₁ * c₁ * c₁ * c₁)) / ((81 : K) * c₂))]⟩,
       ⟨⟨2, 2, [(3 : K), (-(20 : K) * (v₂ : K) * c₁ - (20 : K) * c₁)]⟩, ⟨2, 2, [(-(3 : K) * c₁), ((12 : K) * (v₂ : K) * c₁ * c₁ + (12 : K) * c₁ * c₁)]⟩, ⟨2, 1, [(((3 : K)) / ((2 : K) * c₂)), (((-(10 : K) * (v₂ : K) * c₁ - (11 : K) * c₁)) / (c₂))]⟩, ⟨2, 1, [(((-(3 : K) * c₁)) / ((2 : K) * c₂)), ((((6 : K) * (v₂ : K) * c₁ * c₁ + (6 : K) * c₁ * c₁)) / (c₂))]⟩⟩,
       ⟨⟨4, 0, [(2 : K), ((((40 : K) * (v₂ : K) * c₁ + (40 : K) * c₁)) / ((3 : K))), ((((272 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ + (624 : K) * (v₂ : K) * c₁ * c₁ + (352 : K) * c₁ * c₁)) / ((9 : K))), ((((3392 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ + (13248 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ + (16480 : K) * (v₂ : K) * c₁ * c₁ * c₁ + (6624 : K) * c₁ * c₁ * c₁)) / ((81 : K)))]⟩, ⟨4, -1, [((((3 : K) * c₂)) / ((2 : K))), ((5 : K) * (v₂ : K) * c₁ * c₂ + (6 : K) * c₁ * c₂), (((-(7 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₂ + (21 : K) * (v₂ : K) * c₁ * c₁ * c₂ + (28 : K) * c₁ * c₁ * c₂)) / ((3 : K))), ((((58 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂ + (450 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂ + (896 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂ + (504 : K) * c₁ * c₁ * c₁ * c₂)) / ((27 : K)))]⟩, ⟨4, 1, [(((-(4 : K) * c₁)) / ((3 : K) * c₂ * c₂))]⟩, ⟨4, 0, [(((-c₁)) / (c₂)), ((((10 : K) * (v₂ : K) * c₁ * c₁ + (10 : K) * c₁ * c₁)) / ((3 : K) * c₂)), (((-(50 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ - (110 : K) * (v₂ : K) * c₁ * c₁ * c₁ - (60 : K) * c₁ * c₁ * c₁)) / ((9 : K) * c₂)), ((((500 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (1800 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (2140 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (840 : K) * c₁ * c₁ * c₁ * c₁)) / ((81 : K) * c₂))]⟩⟩,
       ⟨⟨4, 0, [(1 : K), ((4 : K) * (v₂ : K) * c₁ + (4 : K) * c₁), ((((8 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ + (48 : K) * (v₂ : K) * c₁ * c₁ + (40 : K) * c₁ * c₁)) / ((9 : K))), ((((32 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ + (192 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ + (304 : K) * (v₂ : K) * c₁ * c₁ * c₁ + (144 : K) * c₁ * c₁ * c₁)) / ((27 : K)))]⟩, ⟨4, 0, [(((-c₁)) / ((3 : K))), (((-(4 : K) * (v₂ : K) * c₁ * c₁ - (4 : K) * c₁ * c₁)) / ((3 : K))), (((-(8 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ - (48 : K) * (v₂ : K) * c₁ * c₁ * c₁ - (40 : K) * c₁ * c₁ * c₁)) / ((27 : K))), (((-(32 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (192 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (304 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (144 : K) * c₁ * c₁ * c₁ * c₁)) / ((81 : K)))]⟩, ⟨4, 0, [(((1 : K)) / (c₂)), ((((10 : K) * (v₂ : K) * c₁ + (8 : K) * c₁)) / ((3 : K) * c₂)), ((((50 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ + (70 : K) * (v₂ : K) * c₁ * c₁ + (20 : K) * c₁ * c₁)) / ((9 : K) * c₂)), ((((500 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ + (900 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ + (400 : K) * (v₂ : K) * c₁ * c₁ * c₁)) / ((81 : K) * c₂))]⟩, ⟨4, 0, [(((-c₁)) / ((3 : K) * c₂)), (((-(10 : K) * (v₂ : K) * c₁ * c₁ - (10 : K) * c₁ * c₁)) / ((9 : K) * c₂)), (((-(50 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ - (90 : K) * (v₂ : K) * c₁ * c₁ * c₁ - (40 : K) * c₁ * c₁ * c₁)) / ((27 : K) * c₂)), (((-(500 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (1200 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (940 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (240 : K) * c₁ * c₁ * c₁ * c₁)) / ((243 : K) * c₂))]⟩⟩⟩ := by
  dsimp (config := { zeta := true, beta := true, iota := true, proj := true }) only [B1StepStgCond]
  try generalize h__d5 : (((66 : K) * c₁ * (c₂ * c₂) * (s * s) * ((v₂ : K) * (v₂ : K))) + ((132 : K) * c₁ * (c₂ * c₂) * (s * s) * (v₂ : K)) + ((66 : K) * c₁ * (c₂ * c₂) * (s * s)) - (1 : K)) = d__5 at *
  try generalize h__d2 : (((11 : K) * c₁ * (c₂ * c₂) * (s * s) * ((v₂ : K) * (v₂ : K))) + ((22 : K) * c₁ * (c₂ * c₂) * (s * s) * (v₂ : K)) + ((11 : K) * c₁ * (c₂ * c₂) * (s * s)) + (1 : K)) = d__2 at *
  try generalize h__d3 : (((33 : K) * c₁ * (c₂ * c₂) * (s * s) * ((v₂ : K) * (v₂ : K))) + ((66 : K) * c₁ * (c₂ * c₂) * (s * s) * (v₂ : K)) + ((33 : K) * c₁ * (c₂ * c₂) * (s * s)) - (2 : K)) = d__3 at *
  try generalize h__d4 : (((44 : K) * c₁ * (c₂ * c₂) * (s * s) * ((v₂ : K) * (v₂ : K))) + ((88 : K) * c₁ * (c₂ * c₂) * (s * s) * (v₂ : K)) + ((44 : K) * c₁ * (c₂ * c₂) * (s * s)) + (1 : K)) = d__4 at *
  try generalize h__d6 : (((9 : K) * s) - (2 : K)) = d__6 at *
  try generalize h__d1 : ((v₂ : K) + (1 : K)) = d__1 at *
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
private theorem cHD3_Bp_eq2_R1_cond {K : Type u} [Field K] [CharZero K]
    (v₁ v₂ v₃ : ℤ) {c₁ c₂ s : K}
    (hc1 : c₁ ≠ 0) (hc2 : c₂ ≠ 0) (hs : s ≠ 0)
    (hv1 : v₁ = -4 * v₂ - 5)
    (hv2 : 0 ≤ v₂)
    (hv3 : v₃ = -2 * v₂ - 2)
    (hv_nz1 : ((v₂ : K) + (1 : K)) ≠ 0)
    (hs_nz1 : (((11 : K) * c₁ * (c₂ * c₂) * (s * s) * ((v₂ : K) * (v₂ : K))) + ((22 : K) * c₁ * (c₂ * c₂) * (s * s) * (v₂ : K)) + ((11 : K) * c₁ * (c₂ * c₂) * (s * s)) + (1 : K)) ≠ 0)
    (hs_nz2 : (((33 : K) * c₁ * (c₂ * c₂) * (s * s) * ((v₂ : K) * (v₂ : K))) + ((66 : K) * c₁ * (c₂ * c₂) * (s * s) * (v₂ : K)) + ((33 : K) * c₁ * (c₂ * c₂) * (s * s)) - (2 : K)) ≠ 0)
    (hs_nz3 : (((44 : K) * c₁ * (c₂ * c₂) * (s * s) * ((v₂ : K) * (v₂ : K))) + ((88 : K) * c₁ * (c₂ * c₂) * (s * s) * (v₂ : K)) + ((44 : K) * c₁ * (c₂ * c₂) * (s * s)) + (1 : K)) ≠ 0)
    (hs_nz4 : (((66 : K) * c₁ * (c₂ * c₂) * (s * s) * ((v₂ : K) * (v₂ : K))) + ((132 : K) * c₁ * (c₂ * c₂) * (s * s) * (v₂ : K)) + ((66 : K) * c₁ * (c₂ * c₂) * (s * s)) - (1 : K)) ≠ 0)
    (hs_nz5 : (((9 : K) * s) - (2 : K)) ≠ 0) :
    B1StepStgCond ⟨.XE (.TL), .XR, .XE (.TL), .XL, .XL, .XE (.TR), .XL, .XL, .XR, .XE (.TE 0), .XE (.TE 0), .XL, .XE (.TE 0), .XL, .XL, .XL⟩ (-4 * v₂ - 5) (v₂) (-2 * v₂ - 2) (c₁) c₂
      ⟨(-v₁ - 1), 0, (-v₂), (v₁ - v₂)⟩ ⟨(-v₁ - 1), 0, (-v₂), (v₁ - v₂)⟩ ⟨(-v₃), (v₁ - v₃ + 1), (-v₂), (v₁ - v₂)⟩
      ⟨⟨5, 1, [(1 : K)]⟩, ⟨4, 1, [(((-c₁)) / ((3 : K)))]⟩, ⟨5, 0, [(((2 : K)) / (c₂))]⟩, ⟨4, 0, [(((-(2 : K) * c₁)) / ((3 : K) * c₂))]⟩⟩
      ⟨⟨5, 1, [(1 : K)]⟩, ⟨4, 1, [(((-c₁)) / ((4 : K)))]⟩, ⟨5, 0, [(((3 : K)) / (c₂))]⟩, ⟨4, 0, [(((-(3 : K) * c₁)) / ((4 : K) * c₂))]⟩⟩
      ⟨⟨4, 0, [(1 : K), ((4 : K) * (v₂ : K) * c₁ + (4 : K) * c₁), ((((8 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ + (48 : K) * (v₂ : K) * c₁ * c₁ + (40 : K) * c₁ * c₁)) / ((9 : K))), ((((32 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ + (192 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ + (304 : K) * (v₂ : K) * c₁ * c₁ * c₁ + (144 : K) * c₁ * c₁ * c₁)) / ((27 : K)))]⟩, ⟨4, 0, [(((-c₁)) / ((3 : K))), (((-(4 : K) * (v₂ : K) * c₁ * c₁ - (4 : K) * c₁ * c₁)) / ((3 : K))), (((-(8 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ - (48 : K) * (v₂ : K) * c₁ * c₁ * c₁ - (40 : K) * c₁ * c₁ * c₁)) / ((27 : K))), (((-(32 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (192 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (304 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (144 : K) * c₁ * c₁ * c₁ * c₁)) / ((81 : K)))]⟩, ⟨4, 0, [(((1 : K)) / (c₂)), ((((10 : K) * (v₂ : K) * c₁ + (8 : K) * c₁)) / ((3 : K) * c₂)), ((((50 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ + (70 : K) * (v₂ : K) * c₁ * c₁ + (20 : K) * c₁ * c₁)) / ((9 : K) * c₂)), ((((500 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ + (900 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ + (400 : K) * (v₂ : K) * c₁ * c₁ * c₁)) / ((81 : K) * c₂))]⟩, ⟨4, 0, [(((-c₁)) / ((3 : K) * c₂)), (((-(10 : K) * (v₂ : K) * c₁ * c₁ - (10 : K) * c₁ * c₁)) / ((9 : K) * c₂)), (((-(50 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ - (90 : K) * (v₂ : K) * c₁ * c₁ * c₁ - (40 : K) * c₁ * c₁ * c₁)) / ((27 : K) * c₂)), (((-(500 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (1200 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (940 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (240 : K) * c₁ * c₁ * c₁ * c₁)) / ((243 : K) * c₂))]⟩⟩
      ⟨(-2 * v₁ + v₃ - 2), (-v₁ + v₃ - 1), (-v₂), (v₁ - v₂)⟩ ⟨(-v₃), (v₁ + v₂ - v₃ + 2), (-2 * v₂ - 1), (v₁ - v₂)⟩ ⟨(-v₃), (v₁ - v₃ + 1), (-v₂), (v₁ - v₂)⟩
      ⟨⟨4, 1, [(((-(2 : K) * c₁)) / ((3 : K) * c₂))]⟩,
       ⟨4, 1, [(((-(3 : K) * c₁)) / ((4 : K) * c₂))]⟩,
       ⟨4, 0, [(((-c₁)) / ((3 : K) * c₂)), (((-(22 : K) * (v₂ : K) * c₁ * c₁ - (22 : K) * c₁ * c₁)) / ((9 : K) * c₂)), (((-(178 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ - (378 : K) * (v₂ : K) * c₁ * c₁ * c₁ - (200 : K) * c₁ * c₁ * c₁)) / ((27 : K) * c₂)), (((-(2636 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (8496 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (9172 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (3312 : K) * c₁ * c₁ * c₁ * c₁)) / ((243 : K) * c₂))]⟩,
       ⟨4, 2, [(1 : K)]⟩,
       ⟨4, 0, [(((2 : K)) / (c₂)), ((((8 : K) * (v₂ : K) * c₁ + (7 : K) * c₁)) / (c₂)), ((((16 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ + (60 : K) * (v₂ : K) * c₁ * c₁ + (44 : K) * c₁ * c₁)) / ((9 : K) * c₂)), ((((64 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ + (360 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ + (464 : K) * (v₂ : K) * c₁ * c₁ * c₁ + (168 : K) * c₁ * c₁ * c₁)) / ((27 : K) * c₂))]⟩,
       ⟨4, 1, [(((-c₁)) / (c₂ * c₂)), (((-(10 : K) * (v₂ : K) * c₁ * c₁ - (10 : K) * c₁ * c₁)) / ((3 : K) * c₂ * c₂)), (((-(50 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ - (90 : K) * (v₂ : K) * c₁ * c₁ * c₁ - (40 : K) * c₁ * c₁ * c₁)) / ((9 : K) * c₂ * c₂)), (((-(500 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (1200 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (940 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (240 : K) * c₁ * c₁ * c₁ * c₁)) / ((81 : K) * c₂ * c₂))]⟩,
       ⟨4, 0, [(((-(2 : K) * c₁)) / ((3 : K) * c₂ * c₂)), (((-(20 : K) * (v₂ : K) * c₁ * c₁ - (13 : K) * c₁ * c₁)) / ((9 : K) * c₂ * c₂)), (((-(100 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ - (110 : K) * (v₂ : K) * c₁ * c₁ * c₁ - (10 : K) * c₁ * c₁ * c₁)) / ((27 : K) * c₂ * c₂)), (((-(1000 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (1350 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (10 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (360 : K) * c₁ * c₁ * c₁ * c₁)) / ((243 : K) * c₂ * c₂))]⟩,
       ⟨4, 0, [(((c₁ * c₁)) / ((4 : K) * c₂ * c₂)), ((((5 : K) * (v₂ : K) * c₁ * c₁ * c₁ + (5 : K) * c₁ * c₁ * c₁)) / ((6 : K) * c₂ * c₂)), ((((25 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (45 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (20 : K) * c₁ * c₁ * c₁ * c₁)) / ((18 : K) * c₂ * c₂)), ((((125 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (300 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (235 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (60 : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / ((81 : K) * c₂ * c₂))]⟩,
       ⟨4, 2, [(((-(2 : K) * c₁)) / ((3 : K) * c₂)), (((-(8 : K) * (v₂ : K) * c₁ * c₁ - (8 : K) * c₁ * c₁)) / ((3 : K) * c₂)), (((-(16 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ - (96 : K) * (v₂ : K) * c₁ * c₁ * c₁ - (80 : K) * c₁ * c₁ * c₁)) / ((27 : K) * c₂)), (((-(64 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (384 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (608 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (288 : K) * c₁ * c₁ * c₁ * c₁)) / ((81 : K) * c₂))]⟩,
       ⟨4, 0, [(((-c₁ * c₁ * c₁)) / ((6 : K) * c₂ * c₂ * c₂)), (((-(11 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (11 : K) * c₁ * c₁ * c₁ * c₁)) / ((9 : K) * c₂ * c₂ * c₂)), (((-(89 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (189 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (100 : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / ((27 : K) * c₂ * c₂ * c₂)), (((-(1318 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (4248 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (4586 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (1656 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / ((243 : K) * c₂ * c₂ * c₂))]⟩,
       ⟨4, 2, [(((-c₁ * c₁ * c₁)) / ((12 : K) * c₂ * c₂)), (((-(5 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (5 : K) * c₁ * c₁ * c₁ * c₁)) / ((18 : K) * c₂ * c₂)), (((-(25 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (45 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (20 : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / ((54 : K) * c₂ * c₂)), (((-(125 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (300 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (235 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (60 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / ((243 : K) * c₂ * c₂))]⟩,
       ⟨4, 2, [(((c₁ * c₁)) / ((4 : K) * c₂)), ((((v₂ : K) * c₁ * c₁ * c₁ + c₁ * c₁ * c₁)) / (c₂)), ((((2 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (12 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (10 : K) * c₁ * c₁ * c₁ * c₁)) / ((9 : K) * c₂)), ((((8 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (48 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (76 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (36 : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / ((27 : K) * c₂))]⟩,
       ⟨4, 1, [(((-c₁ * c₁)) / ((6 : K) * c₂)), (((-(8 : K) * (v₂ : K) * c₁ * c₁ * c₁ - (9 : K) * c₁ * c₁ * c₁)) / ((12 : K) * c₂)), (((-(4 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (33 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (29 : K) * c₁ * c₁ * c₁ * c₁)) / ((27 : K) * c₂)), (((-(16 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (102 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (188 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (102 : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / ((81 : K) * c₂))]⟩,
       ⟨4, 2, [(((-c₁ * c₁ * c₁)) / ((6 : K) * c₂ * c₂ * c₂)), (((-(11 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (11 : K) * c₁ * c₁ * c₁ * c₁)) / ((9 : K) * c₂ * c₂ * c₂)), (((-(89 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (189 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (100 : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / ((27 : K) * c₂ * c₂ * c₂)), (((-(1318 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (4248 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (4586 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (1656 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / ((243 : K) * c₂ * c₂ * c₂))]⟩,
       ⟨4, 2, [(((-c₁)) / ((3 : K)))]⟩,
       ⟨4, 0, [(((-(2 : K) * c₁)) / ((3 : K) * c₂)), (((-(8 : K) * (v₂ : K) * c₁ * c₁ - (8 : K) * c₁ * c₁)) / ((3 : K) * c₂)), (((-(16 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ - (96 : K) * (v₂ : K) * c₁ * c₁ * c₁ - (80 : K) * c₁ * c₁ * c₁)) / ((27 : K) * c₂)), (((-(64 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (384 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (608 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (288 : K) * c₁ * c₁ * c₁ * c₁)) / ((81 : K) * c₂))]⟩,
       ⟨4, -1, [(((-c₂ * c₂)) / (c₁)), ((((20 : K) * (v₂ : K) * c₂ * c₂ + (17 : K) * c₂ * c₂)) / ((6 : K))), (((-(50 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₂ * c₂ - (95 : K) * (v₂ : K) * c₁ * c₂ * c₂ - (45 : K) * c₁ * c₂ * c₂)) / ((9 : K))), ((((500 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₂ * c₂ + (1575 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₂ * c₂ + (1645 : K) * (v₂ : K) * c₁ * c₁ * c₂ * c₂ + (570 : K) * c₁ * c₁ * c₂ * c₂)) / ((81 : K)))]⟩,
       ⟨4, 0, [(((-(3 : K) * c₁)) / ((8 : K)))]⟩,
       ⟨4, 0, [(1 : K), (((-c₁)) / ((2 : K)))]⟩,
       ⟨4, 0, [(1 : K), ((c₁) / ((2 : K)))]⟩,
       ⟨4, 0, [(1 : K), (((-(7 : K) * c₁)) / ((6 : K)))]⟩,
       ⟨4, 0, [c₁, ((((4 : K) * (v₂ : K) * c₁ * c₁ + (5 : K) * c₁ * c₁)) / ((2 : K))), ((((8 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ + (22 : K) * (v₂ : K) * c₁ * c₁ * c₁ + (15 : K) * c₁ * c₁ * c₁)) / ((4 : K))), ((((32 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (144 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (214 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (105 : K) * c₁ * c₁ * c₁ * c₁)) / ((24 : K)))]⟩,
       ⟨4, 0, [c₂, (((-(v₂ : K) * c₁ * c₂)) / ((2 : K))), ((((v₂ : K) * (v₂ : K) * c₁ * c₁ * c₂ - (v₂ : K) * c₁ * c₁ * c₂)) / ((8 : K))), (((-(v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂ + (3 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂ - (2 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂)) / ((48 : K)))]⟩,
       ⟨1, 0, [(1 : K)]⟩,
       ⟨4, 0, [c₁, (((-(4 : K) * (v₂ : K) * c₁ * c₁ - (5 : K) * c₁ * c₁)) / ((2 : K))), ((((8 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ + (22 : K) * (v₂ : K) * c₁ * c₁ * c₁ + (15 : K) * c₁ * c₁ * c₁)) / ((4 : K))), (((-(32 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (144 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (214 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (105 : K) * c₁ * c₁ * c₁ * c₁)) / ((24 : K)))]⟩,
       ⟨4, 0, [c₂, ((((v₂ : K) * c₁ * c₂)) / ((2 : K))), ((((v₂ : K) * (v₂ : K) * c₁ * c₁ * c₂ - (v₂ : K) * c₁ * c₁ * c₂)) / ((8 : K))), ((((v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂ - (3 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂ + (2 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂)) / ((48 : K)))]⟩,
       ⟨1, 0, [(1 : K)]⟩,
       ⟨4, 0, [c₁, ((((28 : K) * (v₂ : K) * c₁ * c₁ + (35 : K) * c₁ * c₁)) / ((6 : K))), ((((392 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ + (1078 : K) * (v₂ : K) * c₁ * c₁ * c₁ + (735 : K) * c₁ * c₁ * c₁)) / ((36 : K))), ((((10976 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (49392 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (73402 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (36015 : K) * c₁ * c₁ * c₁ * c₁)) / ((648 : K)))]⟩,
       ⟨4, 0, [c₂, (((-(7 : K) * (v₂ : K) * c₁ * c₂)) / ((6 : K))), ((((49 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₂ - (49 : K) * (v₂ : K) * c₁ * c₁ * c₂)) / ((72 : K))), (((-(343 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂ + (1029 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂ - (686 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂)) / ((1296 : K)))]⟩,
       ⟨4, 0, [(1 : K), ((((7 : K) * (v₂ : K) * c₁ + (7 : K) * c₁)) / ((3 : K))), ((((98 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ + (245 : K) * (v₂ : K) * c₁ * c₁ + (147 : K) * c₁ * c₁)) / ((36 : K))), ((((686 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ + (3087 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ + (4459 : K) * (v₂ : K) * c₁ * c₁ * c₁ + (2058 : K) * c₁ * c₁ * c₁)) / ((324 : K)))]⟩,
       ⟨4, 0, [((((2 : K) * c₁)) / (c₂)), ((((12 : K) * (v₂ : K) * c₁ * c₁ + (12 : K) * c₁ * c₁)) / (c₂)), ((((196 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ + (465 : K) * (v₂ : K) * c₁ * c₁ * c₁ + (269 : K) * c₁ * c₁ * c₁)) / ((9 : K) * c₂)), ((((664 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (2730 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (3509 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (1443 : K) * c₁ * c₁ * c₁ * c₁)) / ((27 : K) * c₂))]⟩,
       ⟨4, 0, [(2 : K), ((7 : K) * (v₂ : K) * c₁ + (7 : K) * c₁), (((-(71 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ + (105 : K) * (v₂ : K) * c₁ * c₁ + (176 : K) * c₁ * c₁)) / ((36 : K))), ((((527 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ + (2160 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ + (2977 : K) * (v₂ : K) * c₁ * c₁ * c₁ + (1344 : K) * c₁ * c₁ * c₁)) / ((216 : K)))]⟩,
       ⟨4, 0, [((((4 : K) * c₁)) / ((3 : K) * c₂)), ((((10 : K) * (v₂ : K) * c₁ * c₁ + (10 : K) * c₁ * c₁)) / (c₂)), ((((1001 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ + (2505 : K) * (v₂ : K) * c₁ * c₁ * c₁ + (1504 : K) * c₁ * c₁ * c₁)) / ((54 : K) * c₂)), ((((679 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (15456 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (29369 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (14592 : K) * c₁ * c₁ * c₁ * c₁)) / ((324 : K) * c₂))]⟩,
       ⟨4, 1, [(((-c₁ * c₁)) / (c₂ * c₂)), (((-(8 : K) * (v₂ : K) * c₁ * c₁ * c₁ - (5 : K) * c₁ * c₁ * c₁)) / ((6 : K) * c₂ * c₂)), (((-(32 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (18 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (5 : K) * c₁ * c₁ * c₁ * c₁)) / ((36 : K) * c₂ * c₂)), (((-(256 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (48 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (238 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (15 : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / ((648 : K) * c₂ * c₂))]⟩,
       ⟨4, 1, [(((-c₁)) / (c₂)), (((-(23 : K) * (v₂ : K) * c₁ * c₁ - (20 : K) * c₁ * c₁)) / ((6 : K) * c₂)), (((-(529 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ - (831 : K) * (v₂ : K) * c₁ * c₁ * c₁ - (320 : K) * c₁ * c₁ * c₁)) / ((72 : K) * c₂)), (((-(12167 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (25599 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (17434 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (3840 : K) * c₁ * c₁ * c₁ * c₁)) / ((1296 : K) * c₂))]⟩,
       ⟨4, 0, [(((c₁ * c₁)) / ((4 : K) * c₂ * c₂)), ((((17 : K) * (v₂ : K) * c₁ * c₁ * c₁ + (17 : K) * c₁ * c₁ * c₁)) / ((12 : K) * c₂ * c₂)), ((((578 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (1165 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (587 : K) * c₁ * c₁ * c₁ * c₁)) / ((144 : K) * c₂ * c₂)), ((((9826 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (29937 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (30899 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (10788 : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / ((1296 : K) * c₂ * c₂))]⟩,
       ⟨4, 0, [(((-c₁ * c₁ * c₁)) / ((6 : K) * c₂ * c₂ * c₂)), (((-(11 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (11 : K) * c₁ * c₁ * c₁ * c₁)) / ((12 : K) * c₂ * c₂ * c₂)), (((-(1089 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (1969 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (880 : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / ((432 : K) * c₂ * c₂ * c₂)), (((-(3993 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (9680 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (7447 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (1760 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / ((864 : K) * c₂ * c₂ * c₂))]⟩,
       ⟨4, 0, [(((-(5 : K) * c₁ * c₁)) / ((12 : K) * c₂ * c₂)), (((-(9 : K) * (v₂ : K) * c₁ * c₁ * c₁ - (9 : K) * c₁ * c₁ * c₁)) / ((2 : K) * c₂ * c₂)), (((-(1077 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (2227 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (1150 : K) * c₁ * c₁ * c₁ * c₁)) / ((54 : K) * c₂ * c₂)), (((-(4483 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (14220 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (15122 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (5385 : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / ((81 : K) * c₂ * c₂))]⟩,
       ⟨4, 1, [(((c₁ * c₁ * c₁ * c₁)) / ((4 : K) * c₂ * c₂ * c₂ * c₂)), ((((28 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (27 : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / ((8 : K) * c₂ * c₂ * c₂ * c₂)), ((((8232 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (16480 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (8275 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / ((432 : K) * c₂ * c₂ * c₂ * c₂)), ((((164640 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (507248 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (524644 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (181955 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / ((2592 : K) * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨4, 1, [(((c₁ * c₁ * c₁ * c₁ * c₁)) / ((6 : K) * c₂ * c₂ * c₂ * c₂ * c₂)), ((((22 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (21 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / ((12 : K) * c₂ * c₂ * c₂ * c₂ * c₂)), ((((1922 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (3761 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (1848 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / ((216 : K) * c₂ * c₂ * c₂ * c₂ * c₂)), ((((35116 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (104868 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (105171 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (35392 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / ((1296 : K) * c₂ * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨4, 1, [(((-c₁ * c₁ * c₁ * c₁ * c₁)) / ((6 : K) * c₂ * c₂ * c₂ * c₂ * c₂)), (((-(62 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (61 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / ((12 : K) * c₂ * c₂ * c₂ * c₂ * c₂)), (((-(11935 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (24045 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (12119 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / ((216 : K) * c₂ * c₂ * c₂ * c₂ * c₂)), (((-(420947 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (1306217 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (1352370 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (467073 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / ((1296 : K) * c₂ * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨2, 1, [(((-c₁ * c₁ * c₁ * c₁ * c₁)) / ((6 : K) * c₂ * c₂ * c₂ * c₂ * c₂)), (((-(36 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (35 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / ((12 : K) * c₂ * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨4, 1, [(((c₁ * c₁ * c₁ * c₁)) / ((6 : K) * c₂ * c₂ * c₂ * c₂)), ((((27 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (26 : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / ((12 : K) * c₂ * c₂ * c₂ * c₂)), ((((6049 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (11797 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (5766 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / ((432 : K) * c₂ * c₂ * c₂ * c₂)), ((((143867 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (423831 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (418122 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (138104 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / ((2592 : K) * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨4, 1, [(((c₁ * c₁ * c₁ * c₁)) / ((6 : K) * c₂ * c₂ * c₂ * c₂)), ((((27 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (26 : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / ((12 : K) * c₂ * c₂ * c₂ * c₂)), ((((6049 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (11797 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (5766 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / ((432 : K) * c₂ * c₂ * c₂ * c₂)), ((((143867 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (423831 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (418122 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (138104 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / ((2592 : K) * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨4, 0, [(1 : K), ((20 : K) * (v₂ : K) * c₁ + (20 : K) * c₁), ((((2093 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ + (4804 : K) * (v₂ : K) * c₁ * c₁ + (2711 : K) * c₁ * c₁)) / ((36 : K))), ((((17053 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ + (70466 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ + (92541 : K) * (v₂ : K) * c₁ * c₁ * c₁ + (39128 : K) * c₁ * c₁ * c₁)) / ((216 : K)))]⟩,
       ⟨2, 0, [(1 : K), ((7 : K) * (v₂ : K) * c₁ + (7 : K) * c₁)]⟩,
       ⟨4, 0, [(((-c₂)) / (c₁)), (((-(5 : K) * (v₂ : K) * c₂ - (5 : K) * c₂)) / ((2 : K))), (((-(25 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₂ - (45 : K) * (v₂ : K) * c₁ * c₂ - (20 : K) * c₁ * c₂)) / ((8 : K))), (((-(125 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₂ - (300 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₂ - (235 : K) * (v₂ : K) * c₁ * c₁ * c₂ - (60 : K) * c₁ * c₁ * c₂)) / ((48 : K)))]⟩,
       ⟨2, 0, [(1 : K), (-(20 : K) * (v₂ : K) * c₁ - (20 : K) * c₁)]⟩,
       ⟨2, 0, [(1 : K), (-(7 : K) * (v₂ : K) * c₁ - (7 : K) * c₁)]⟩,
       ⟨4, 0, [(((-c₁)) / (c₂)), ((((5 : K) * (v₂ : K) * c₁ * c₁ + (5 : K) * c₁ * c₁)) / ((2 : K) * c₂)), (((-(25 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ - (55 : K) * (v₂ : K) * c₁ * c₁ * c₁ - (30 : K) * c₁ * c₁ * c₁)) / ((8 : K) * c₂)), ((((125 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (450 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (535 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (210 : K) * c₁ * c₁ * c₁ * c₁)) / ((48 : K) * c₂))]⟩,
       ⟨⟨2, 2, [(1 : K), (-(20 : K) * (v₂ : K) * c₁ - (20 : K) * c₁)]⟩, ⟨2, 2, [(((-c₁)) / ((3 : K))), ((((7 : K) * (v₂ : K) * c₁ * c₁ + (7 : K) * c₁ * c₁)) / ((3 : K)))]⟩, ⟨2, 0, [(((2 : K)) / (c₂)), (((-(32 : K) * (v₂ : K) * c₁ - (33 : K) * c₁)) / (c₂))]⟩, ⟨2, 0, [(((-(2 : K) * c₁)) / ((3 : K) * c₂)), ((((2 : K) * (v₂ : K) * c₁ * c₁ + (2 : K) * c₁ * c₁)) / (c₂))]⟩⟩,
       ⟨⟨4, 0, [(1 : K), ((20 : K) * (v₂ : K) * c₁ + (20 : K) * c₁), ((((2093 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ + (4804 : K) * (v₂ : K) * c₁ * c₁ + (2711 : K) * c₁ * c₁)) / ((36 : K))), ((((17053 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ + (70466 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ + (92541 : K) * (v₂ : K) * c₁ * c₁ * c₁ + (39128 : K) * c₁ * c₁ * c₁)) / ((216 : K)))]⟩, ⟨4, -1, [c₂, ((((85 : K) * (v₂ : K) * c₁ * c₂ + (88 : K) * c₁ * c₂)) / ((6 : K))), (((-(2989 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₂ - (4107 : K) * (v₂ : K) * c₁ * c₁ * c₂ - (1118 : K) * c₁ * c₁ * c₂)) / ((72 : K))), ((((60913 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂ + (173775 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂ + (192758 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂ + (79896 : K) * c₁ * c₁ * c₁ * c₂)) / ((1296 : K)))]⟩, ⟨4, 1, [(((-c₁)) / (c₂ * c₂)), (((-(10 : K) * (v₂ : K) * c₁ * c₁ - (10 : K) * c₁ * c₁)) / ((3 : K) * c₂ * c₂)), (((-(50 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ - (90 : K) * (v₂ : K) * c₁ * c₁ * c₁ - (40 : K) * c₁ * c₁ * c₁)) / ((9 : K) * c₂ * c₂)), (((-(500 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (1200 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (940 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (240 : K) * c₁ * c₁ * c₁ * c₁)) / ((81 : K) * c₂ * c₂))]⟩, ⟨4, 0, [(((-c₁)) / (c₂)), ((((5 : K) * (v₂ : K) * c₁ * c₁ + (5 : K) * c₁ * c₁)) / ((2 : K) * c₂)), (((-(25 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ - (55 : K) * (v₂ : K) * c₁ * c₁ * c₁ - (30 : K) * c₁ * c₁ * c₁)) / ((8 : K) * c₂)), ((((125 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (450 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (535 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (210 : K) * c₁ * c₁ * c₁ * c₁)) / ((48 : K) * c₂))]⟩⟩,
       ⟨⟨1, 0, [(1 : K)]⟩, ⟨1, 0, [(((-(3 : K) * c₁)) / ((8 : K)))]⟩, ⟨1, 0, [(((2 : K)) / ((3 : K) * c₂))]⟩, ⟨1, 0, [(((-c₁)) / ((4 : K) * c₂))]⟩⟩⟩ := by
  dsimp (config := { zeta := true, beta := true, iota := true, proj := true }) only [B1StepStgCond]
  try generalize h__d5 : (((66 : K) * c₁ * (c₂ * c₂) * (s * s) * ((v₂ : K) * (v₂ : K))) + ((132 : K) * c₁ * (c₂ * c₂) * (s * s) * (v₂ : K)) + ((66 : K) * c₁ * (c₂ * c₂) * (s * s)) - (1 : K)) = d__5 at *
  try generalize h__d2 : (((11 : K) * c₁ * (c₂ * c₂) * (s * s) * ((v₂ : K) * (v₂ : K))) + ((22 : K) * c₁ * (c₂ * c₂) * (s * s) * (v₂ : K)) + ((11 : K) * c₁ * (c₂ * c₂) * (s * s)) + (1 : K)) = d__2 at *
  try generalize h__d3 : (((33 : K) * c₁ * (c₂ * c₂) * (s * s) * ((v₂ : K) * (v₂ : K))) + ((66 : K) * c₁ * (c₂ * c₂) * (s * s) * (v₂ : K)) + ((33 : K) * c₁ * (c₂ * c₂) * (s * s)) - (2 : K)) = d__3 at *
  try generalize h__d4 : (((44 : K) * c₁ * (c₂ * c₂) * (s * s) * ((v₂ : K) * (v₂ : K))) + ((88 : K) * c₁ * (c₂ * c₂) * (s * s) * (v₂ : K)) + ((44 : K) * c₁ * (c₂ * c₂) * (s * s)) + (1 : K)) = d__4 at *
  try generalize h__d6 : (((9 : K) * s) - (2 : K)) = d__6 at *
  try generalize h__d1 : ((v₂ : K) + (1 : K)) = d__1 at *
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
set_option maxHeartbeats 6000000 in
private theorem cHD3_Bp_eq2_R2_cond {K : Type u} [Field K] [CharZero K]
    (v₁ v₂ v₃ : ℤ) {c₁ c₂ s : K}
    (hc1 : c₁ ≠ 0) (hc2 : c₂ ≠ 0) (hs : s ≠ 0)
    (hv1 : v₁ = -4 * v₂ - 5)
    (hv2 : 0 ≤ v₂)
    (hv3 : v₃ = -2 * v₂ - 2)
    (hv_nz1 : ((v₂ : K) + (1 : K)) ≠ 0)
    (hs_nz1 : (((11 : K) * c₁ * (c₂ * c₂) * (s * s) * ((v₂ : K) * (v₂ : K))) + ((22 : K) * c₁ * (c₂ * c₂) * (s * s) * (v₂ : K)) + ((11 : K) * c₁ * (c₂ * c₂) * (s * s)) + (1 : K)) ≠ 0)
    (hs_nz2 : (((33 : K) * c₁ * (c₂ * c₂) * (s * s) * ((v₂ : K) * (v₂ : K))) + ((66 : K) * c₁ * (c₂ * c₂) * (s * s) * (v₂ : K)) + ((33 : K) * c₁ * (c₂ * c₂) * (s * s)) - (2 : K)) ≠ 0)
    (hs_nz3 : (((44 : K) * c₁ * (c₂ * c₂) * (s * s) * ((v₂ : K) * (v₂ : K))) + ((88 : K) * c₁ * (c₂ * c₂) * (s * s) * (v₂ : K)) + ((44 : K) * c₁ * (c₂ * c₂) * (s * s)) + (1 : K)) ≠ 0)
    (hs_nz4 : (((66 : K) * c₁ * (c₂ * c₂) * (s * s) * ((v₂ : K) * (v₂ : K))) + ((132 : K) * c₁ * (c₂ * c₂) * (s * s) * (v₂ : K)) + ((66 : K) * c₁ * (c₂ * c₂) * (s * s)) - (1 : K)) ≠ 0)
    (hs_nz5 : (((9 : K) * s) - (2 : K)) ≠ 0) :
    B1StepStgCond ⟨.XE (.TL), .XR, .XE (.TL), .XL, .XL, .XE (.TR), .XL, .XL, .XR, .XR, .XE (.TE 2), .XL, .XR, .XL, .XL, .XL⟩ (-4 * v₂ - 5) (v₂) (-2 * v₂ - 2) (c₁) c₂
      ⟨(-v₁ - 1), 0, (-v₂), (v₁ - v₂)⟩ ⟨(-v₃), (v₁ + v₂ - v₃ + 2), (-2 * v₂ - 1), (v₁ - v₂)⟩ ⟨(-v₃), (v₁ + v₂ - v₃ + 2), (-2 * v₂ - 1), (v₁ - v₂)⟩
      ⟨⟨5, 1, [s]⟩, ⟨3, 1, [(((-c₁ * s)) / ((2 : K)))]⟩, ⟨5, 0, [(((1 : K)) / (c₂))]⟩, ⟨4, 0, [(((-c₁)) / ((2 : K) * c₂))]⟩⟩
      ⟨⟨4, 0, [(1 : K), ((20 : K) * (v₂ : K) * c₁ + (20 : K) * c₁), ((((2093 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ + (4804 : K) * (v₂ : K) * c₁ * c₁ + (2711 : K) * c₁ * c₁)) / ((36 : K))), ((((17053 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ + (70466 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ + (92541 : K) * (v₂ : K) * c₁ * c₁ * c₁ + (39128 : K) * c₁ * c₁ * c₁)) / ((216 : K)))]⟩, ⟨4, -1, [c₂, ((((85 : K) * (v₂ : K) * c₁ * c₂ + (88 : K) * c₁ * c₂)) / ((6 : K))), (((-(2989 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₂ - (4107 : K) * (v₂ : K) * c₁ * c₁ * c₂ - (1118 : K) * c₁ * c₁ * c₂)) / ((72 : K))), ((((60913 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂ + (173775 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂ + (192758 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂ + (79896 : K) * c₁ * c₁ * c₁ * c₂)) / ((1296 : K)))]⟩, ⟨4, 1, [(((-c₁)) / (c₂ * c₂)), (((-(10 : K) * (v₂ : K) * c₁ * c₁ - (10 : K) * c₁ * c₁)) / ((3 : K) * c₂ * c₂)), (((-(50 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ - (90 : K) * (v₂ : K) * c₁ * c₁ * c₁ - (40 : K) * c₁ * c₁ * c₁)) / ((9 : K) * c₂ * c₂)), (((-(500 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (1200 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (940 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (240 : K) * c₁ * c₁ * c₁ * c₁)) / ((81 : K) * c₂ * c₂))]⟩, ⟨4, 0, [(((-c₁)) / (c₂)), ((((5 : K) * (v₂ : K) * c₁ * c₁ + (5 : K) * c₁ * c₁)) / ((2 : K) * c₂)), (((-(25 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ - (55 : K) * (v₂ : K) * c₁ * c₁ * c₁ - (30 : K) * c₁ * c₁ * c₁)) / ((8 : K) * c₂)), ((((125 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (450 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (535 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (210 : K) * c₁ * c₁ * c₁ * c₁)) / ((48 : K) * c₂))]⟩⟩
      ⟨⟨4, 0, [(2 : K), ((((40 : K) * (v₂ : K) * c₁ + (40 : K) * c₁)) / ((3 : K))), ((((272 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ + (624 : K) * (v₂ : K) * c₁ * c₁ + (352 : K) * c₁ * c₁)) / ((9 : K))), ((((3392 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ + (13248 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ + (16480 : K) * (v₂ : K) * c₁ * c₁ * c₁ + (6624 : K) * c₁ * c₁ * c₁)) / ((81 : K)))]⟩, ⟨4, -1, [((((3 : K) * c₂)) / ((2 : K))), ((5 : K) * (v₂ : K) * c₁ * c₂ + (6 : K) * c₁ * c₂), (((-(7 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₂ + (21 : K) * (v₂ : K) * c₁ * c₁ * c₂ + (28 : K) * c₁ * c₁ * c₂)) / ((3 : K))), ((((58 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂ + (450 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂ + (896 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂ + (504 : K) * c₁ * c₁ * c₁ * c₂)) / ((27 : K)))]⟩, ⟨4, 1, [(((-(4 : K) * c₁)) / ((3 : K) * c₂ * c₂))]⟩, ⟨4, 0, [(((-c₁)) / (c₂)), ((((10 : K) * (v₂ : K) * c₁ * c₁ + (10 : K) * c₁ * c₁)) / ((3 : K) * c₂)), (((-(50 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ - (110 : K) * (v₂ : K) * c₁ * c₁ * c₁ - (60 : K) * c₁ * c₁ * c₁)) / ((9 : K) * c₂)), ((((500 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (1800 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (2140 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (840 : K) * c₁ * c₁ * c₁ * c₁)) / ((81 : K) * c₂))]⟩⟩
      ⟨(-v₁ + v₂), (v₂ + 1), 1, (v₁ + 1)⟩ ⟨(-v₂ - v₃ - 1), (v₁ + v₂ - v₃ + 2), (-3 * v₂ - 2), (v₁ - v₂)⟩ ⟨(-v₂ - v₃ - 1), (v₁ - v₃ + 1), (-2 * v₂ - 1), (v₁ - v₂)⟩
      ⟨⟨4, 1, [(((-c₁ * s)) / ((2 : K) * c₂))]⟩,
       ⟨4, 0, [(((-c₁)) / (c₂)), (((-(35 : K) * (v₂ : K) * c₁ * c₁ - (35 : K) * c₁ * c₁)) / ((2 : K) * c₂)), (((-(811 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ - (2903 : K) * (v₂ : K) * c₁ * c₁ * c₁ - (2092 : K) * c₁ * c₁ * c₁)) / ((72 : K) * c₂)), ((((2809 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (16372 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (46617 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (27436 : K) * c₁ * c₁ * c₁ * c₁)) / ((432 : K) * c₂))]⟩,
       ⟨4, 0, [(((-(2 : K) * c₁)) / (c₂)), (((-(20 : K) * (v₂ : K) * c₁ * c₁ - (20 : K) * c₁ * c₁)) / ((3 : K) * c₂)), ((((28 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ - (44 : K) * (v₂ : K) * c₁ * c₁ * c₁ - (72 : K) * c₁ * c₁ * c₁)) / ((9 : K) * c₂)), (((-(232 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (1968 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (3320 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (1584 : K) * c₁ * c₁ * c₁ * c₁)) / ((81 : K) * c₂))]⟩,
       ⟨2, 1, [s, ((20 : K) * (v₂ : K) * c₁ * s + (20 : K) * c₁ * s)]⟩,
       ⟨2, 0, [(((2 : K)) / (c₂)), ((((80 : K) * (v₂ : K) * c₁ - (9 : K) * c₁ * s + (80 : K) * c₁)) / ((6 : K) * c₂))]⟩,
       ⟨4, 2, [(((c₁ * c₁ * s)) / (c₂ * c₂ * c₂))]⟩,
       ⟨4, 1, [((((2 : K) * c₁ * c₁)) / ((3 : K) * c₂ * c₂ * c₂)), (((-c₁ * c₁ * c₁ * s)) / ((2 : K) * c₂ * c₂ * c₂))]⟩,
       ⟨4, 0, [(((c₁ * c₁)) / (c₂ * c₂)), (((-(35 : K) * (v₂ : K) * c₁ * c₁ * c₁ - (35 : K) * c₁ * c₁ * c₁)) / ((6 : K) * c₂ * c₂)), ((((1225 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (2575 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (1350 : K) * c₁ * c₁ * c₁ * c₁)) / ((72 : K) * c₂ * c₂)), (((-(42875 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (141750 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (155785 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (56910 : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / ((1296 : K) * c₂ * c₂))]⟩,
       ⟨4, 1, [(((-c₁ * s)) / (c₂)), (((-(80 : K) * (v₂ : K) * c₁ * c₁ * s - (80 : K) * c₁ * c₁ * s)) / ((3 : K) * c₂)), (((-(7437 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * s - (15652 : K) * (v₂ : K) * c₁ * c₁ * c₁ * s - (8215 : K) * c₁ * c₁ * c₁ * s)) / ((36 : K) * c₂)), (((-(511727 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s - (1737150 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s - (1948063 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s - (722640 : K) * c₁ * c₁ * c₁ * c₁ * s)) / ((648 : K) * c₂))]⟩,
       ⟨2, 0, [(((-c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂)), (((-(5 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (5 : K) * c₁ * c₁ * c₁ * c₁)) / ((6 : K) * c₂ * c₂ * c₂))]⟩,
       ⟨2, 1, [(((-c₁ * c₁ * c₁ * s)) / ((2 : K) * c₂ * c₂)), (((-(85 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s - (85 : K) * c₁ * c₁ * c₁ * c₁ * s)) / ((12 : K) * c₂ * c₂))]⟩,
       ⟨4, 0, [(((-(3 : K) * c₁ * s)) / ((2 : K))), (((-(125 : K) * (v₂ : K) * c₁ * c₁ * s - (129 : K) * c₁ * c₁ * s)) / ((4 : K))), (((-(4899 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * s - (12479 : K) * (v₂ : K) * c₁ * c₁ * c₁ * s - (7580 : K) * c₁ * c₁ * c₁ * s)) / ((48 : K))), (((-(6809 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s - (366648 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s - (750019 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s - (390180 : K) * c₁ * c₁ * c₁ * c₁ * s)) / ((864 : K)))]⟩,
       ⟨4, -1, [c₁, ((((250 : K) * (v₂ : K) * c₁ * c₁ + (9 : K) * c₁ * c₁ * s + (256 : K) * c₁ * c₁)) / ((12 : K))), ((((4899 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ + (1125 : K) * (v₂ : K) * c₁ * c₁ * c₁ * s + (12229 : K) * (v₂ : K) * c₁ * c₁ * c₁ + (1161 : K) * c₁ * c₁ * c₁ * s + (7330 : K) * c₁ * c₁ * c₁)) / ((72 : K))), ((((13618 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (132273 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s + (703902 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (336933 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s + (1431164 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (204660 : K) * c₁ * c₁ * c₁ * c₁ * s + (740880 : K) * c₁ * c₁ * c₁ * c₁)) / ((2592 : K)))]⟩,
       ⟨4, 1, [(((-c₁ * c₁ * c₁ * s)) / (c₂ * c₂ * c₂)), (((-(125 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s - (125 : K) * c₁ * c₁ * c₁ * c₁ * s)) / ((6 : K) * c₂ * c₂ * c₂)), (((-(4899 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s - (11479 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s - (6580 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s)) / ((72 : K) * c₂ * c₂ * c₂)), (((-(6809 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s - (307860 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s - (612271 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s - (311220 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s)) / ((1296 : K) * c₂ * c₂ * c₂))]⟩,
       ⟨2, 1, [(((-c₁ * s)) / ((2 : K))), (-(10 : K) * (v₂ : K) * c₁ * c₁ * s - (10 : K) * c₁ * c₁ * s)]⟩,
       ⟨2, 0, [(((-c₁)) / (c₂)), (((-(20 : K) * (v₂ : K) * c₁ * c₁ - (20 : K) * c₁ * c₁)) / ((3 : K) * c₂))]⟩,
       ⟨4, -2, [(((c₂ * c₂ * c₂)) / (s * c₁ * c₁)), ((((3 : K) * c₂ * c₂ * c₂ * s + (2 : K) * c₂ * c₂ * c₂)) / ((4 : K) * c₁ * s)), (((c₂ * c₂ * c₂)) / ((2 : K)))]⟩,
       ⟨4, -1, [((((3 : K) * c₂)) / ((2 : K))), (((-(35 : K) * (v₂ : K) * c₁ * c₂ - (31 : K) * c₁ * c₂)) / ((4 : K))), ((((1225 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₂ + (2295 : K) * (v₂ : K) * c₁ * c₁ * c₂ + (1070 : K) * c₁ * c₁ * c₂)) / ((48 : K))), (((-(42875 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂ - (127050 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂ - (124885 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂ - (40710 : K) * c₁ * c₁ * c₁ * c₂)) / ((864 : K)))]⟩,
       ⟨2, 0, [(1 : K), (((-(3 : K) * c₁ * s)) / ((4 : K)))]⟩,
       ⟨4, 0, [(1 : K), ((((3 : K) * c₁ * s + (2 : K) * c₁)) / ((4 : K))), (((c₁ * c₁ * s)) / ((2 : K)))]⟩,
       ⟨4, 0, [(1 : K), (((-(9 : K) * c₁ * s + (8 : K) * c₁)) / ((12 : K))), (((-c₁ * c₁ * s)) / ((2 : K)))]⟩,
       ⟨2, 0, [c₁, ((((12 : K) * (v₂ : K) * c₁ * c₁ * s + (15 : K) * c₁ * c₁ * s)) / ((4 : K)))]⟩,
       ⟨1, 0, [c₂]⟩,
       ⟨1, 0, [(1 : K)]⟩,
       ⟨4, 0, [c₁, (((-(12 : K) * (v₂ : K) * c₁ * c₁ * s - (8 : K) * (v₂ : K) * c₁ * c₁ - (15 : K) * c₁ * c₁ * s - (10 : K) * c₁ * c₁)) / ((4 : K))), ((((72 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * s * s + (96 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * s + (32 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ + (198 : K) * (v₂ : K) * c₁ * c₁ * c₁ * s * s + (232 : K) * (v₂ : K) * c₁ * c₁ * c₁ * s + (88 : K) * (v₂ : K) * c₁ * c₁ * c₁ + (135 : K) * c₁ * c₁ * c₁ * s * s + (140 : K) * c₁ * c₁ * c₁ * s + (60 : K) * c₁ * c₁ * c₁)) / ((16 : K))), (((-(864 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s * s * s - (1728 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s * s - (1152 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s - (256 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (3888 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s * s * s - (6624 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s * s - (4416 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s - (1152 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (5778 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s * s * s - (8388 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s * s - (5592 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s - (1712 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (2835 : K) * c₁ * c₁ * c₁ * c₁ * s * s * s - (3510 : K) * c₁ * c₁ * c₁ * c₁ * s * s - (2340 : K) * c₁ * c₁ * c₁ * c₁ * s - (840 : K) * c₁ * c₁ * c₁ * c₁)) / ((192 : K)))]⟩,
       ⟨4, 0, [c₂, ((((3 : K) * (v₂ : K) * c₁ * c₂ * s + (2 : K) * (v₂ : K) * c₁ * c₂)) / ((4 : K))), ((((9 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₂ * s * s + (12 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₂ * s + (4 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₂ - (9 : K) * (v₂ : K) * c₁ * c₁ * c₂ * s * s + (4 : K) * (v₂ : K) * c₁ * c₁ * c₂ * s - (4 : K) * (v₂ : K) * c₁ * c₁ * c₂)) / ((32 : K))), ((((27 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂ * s * s * s + (54 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂ * s * s + (36 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂ * s + (8 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂ - (81 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂ * s * s * s - (18 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂ * s * s - (12 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂ * s - (24 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂ + (54 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂ * s * s * s - (36 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂ * s * s - (24 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂ * s + (16 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂)) / ((384 : K)))]⟩,
       ⟨1, 0, [(1 : K)]⟩,
       ⟨4, 0, [c₁, ((((36 : K) * (v₂ : K) * c₁ * c₁ * s - (32 : K) * (v₂ : K) * c₁ * c₁ + (45 : K) * c₁ * c₁ * s - (40 : K) * c₁ * c₁)) / ((12 : K))), ((((648 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * s * s - (1152 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * s + (512 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ + (1782 : K) * (v₂ : K) * c₁ * c₁ * c₁ * s * s - (2880 : K) * (v₂ : K) * c₁ * c₁ * c₁ * s + (1408 : K) * (v₂ : K) * c₁ * c₁ * c₁ + (1215 : K) * c₁ * c₁ * c₁ * s * s - (1800 : K) * c₁ * c₁ * c₁ * s + (960 : K) * c₁ * c₁ * c₁)) / ((144 : K))), ((((23328 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s * s * s - (62208 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s * s + (55296 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s - (16384 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (104976 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s * s * s - (248832 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s * s + (221184 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s - (73728 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (156006 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s * s * s - (330480 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s * s + (293760 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s - (109568 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (76545 : K) * c₁ * c₁ * c₁ * c₁ * s * s * s - (145800 : K) * c₁ * c₁ * c₁ * c₁ * s * s + (129600 : K) * c₁ * c₁ * c₁ * c₁ * s - (53760 : K) * c₁ * c₁ * c₁ * c₁)) / ((5184 : K)))]⟩,
       ⟨4, 0, [c₂, (((-(9 : K) * (v₂ : K) * c₁ * c₂ * s + (8 : K) * (v₂ : K) * c₁ * c₂)) / ((12 : K))), ((((81 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₂ * s * s - (144 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₂ * s + (64 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₂ - (81 : K) * (v₂ : K) * c₁ * c₁ * c₂ * s * s - (64 : K) * (v₂ : K) * c₁ * c₁ * c₂)) / ((288 : K))), (((-(729 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂ * s * s * s + (1944 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂ * s * s - (1728 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂ * s + (512 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂ + (2187 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂ * s * s * s - (1944 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂ * s * s + (1728 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂ * s - (1536 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂ - (1458 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂ * s * s * s + (1024 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂)) / ((10368 : K)))]⟩,
       ⟨2, 0, [(1 : K), ((((9 : K) * (v₂ : K) * c₁ * s - (8 : K) * (v₂ : K) * c₁ + (9 : K) * c₁ * s - (8 : K) * c₁)) / ((6 : K)))]⟩,
       ⟨2, 0, [((((2 : K) * c₁)) / (c₂)), ((((18 : K) * (v₂ : K) * c₁ * c₁ * s + (40 : K) * (v₂ : K) * c₁ * c₁ + (18 : K) * c₁ * c₁ * s + (40 : K) * c₁ * c₁)) / ((3 : K) * c₂))]⟩,
       ⟨1, 0, [(2 : K)]⟩,
       ⟨1, 0, [((((2 : K) * c₁)) / (c₂))]⟩,
       ⟨4, 2, [(((c₁ * c₁ * c₁ * s)) / (c₂ * c₂ * c₂)), (((-(12 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s * s - (8 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s - (15 : K) * c₁ * c₁ * c₁ * c₁ * s * s - (10 : K) * c₁ * c₁ * c₁ * c₁ * s)) / ((4 : K) * c₂ * c₂ * c₂)), ((((72 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s + (96 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s + (32 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s + (198 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s + (232 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s + (88 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s + (135 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s + (140 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s + (60 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s)) / ((16 : K) * c₂ * c₂ * c₂)), (((-(864 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s - (1728 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s - (1152 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (256 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s - (3888 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s - (6624 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s - (4416 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (1152 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s - (5778 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s - (8388 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s - (5592 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (1712 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s - (2835 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s - (3510 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s - (2340 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (840 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s)) / ((192 : K) * c₂ * c₂ * c₂))]⟩,
       ⟨4, 2, [(((c₁ * c₁ * s)) / (c₂ * c₂)), ((((3 : K) * (v₂ : K) * c₁ * c₁ * c₁ * s * s + (2 : K) * (v₂ : K) * c₁ * c₁ * c₁ * s)) / ((4 : K) * c₂ * c₂)), ((((9 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s * s * s + (12 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s * s + (4 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s - (9 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s * s * s + (4 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s * s - (4 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s)) / ((32 : K) * c₂ * c₂)), ((((27 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s + (54 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s + (36 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s + (8 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s - (81 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s - (18 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s - (12 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (24 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s + (54 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s - (36 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s - (24 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s + (16 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s)) / ((384 : K) * c₂ * c₂))]⟩,
       ⟨2, 0, [(((c₁ * c₁)) / (c₂ * c₂)), ((((9 : K) * (v₂ : K) * c₁ * c₁ * c₁ * s - (43 : K) * (v₂ : K) * c₁ * c₁ * c₁ + (9 : K) * c₁ * c₁ * c₁ * s - (43 : K) * c₁ * c₁ * c₁)) / ((6 : K) * c₂ * c₂))]⟩,
       ⟨4, 1, [((((2 : K) * c₁ * c₁ * c₁ * c₁)) / ((3 : K) * c₂ * c₂ * c₂ * c₂)), (((-(9 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s - (62 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (9 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s - (70 : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / ((18 : K) * c₂ * c₂ * c₂ * c₂)), ((((81 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s + (1116 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s + (3844 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (81 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s + (2376 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s + (9116 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (1260 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s + (5400 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / ((432 : K) * c₂ * c₂ * c₂ * c₂)), (((-(729 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s - (15066 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (103788 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s - (238328 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (32076 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (349920 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s - (888336 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (729 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s - (17010 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (391932 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s - (1102216 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (145800 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s - (455280 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / ((15552 : K) * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨4, 1, [((((2 : K) * c₁ * c₁ * c₁)) / ((3 : K) * c₂ * c₂ * c₂)), ((((18 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s - (16 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (18 : K) * c₁ * c₁ * c₁ * c₁ * s - (20 : K) * c₁ * c₁ * c₁ * c₁)) / ((9 : K) * c₂ * c₂ * c₂)), ((((324 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (576 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s + (256 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (729 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (1296 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s + (704 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (405 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (720 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s + (480 : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / ((108 : K) * c₂ * c₂ * c₂)), ((((5832 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s - (15552 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s + (13824 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s - (4096 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (21870 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s - (54432 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s + (51840 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s - (18432 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (26973 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s - (63180 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s + (63936 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s - (27392 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (10935 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s - (24300 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s + (25920 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s - (13440 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / ((1944 : K) * c₂ * c₂ * c₂))]⟩,
       ⟨2, 5, [((((45 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s - (10 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s + (45 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s - (10 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s)) / ((24 : K) * c₂ * c₂ * c₂ * c₂ * c₂ * c₂)), (((-(2520 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s + (560 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (405 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s - (5490 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s + (1320 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (405 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s - (2970 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s + (760 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s)) / ((288 : K) * c₂ * c₂ * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨2, 2, [(((-c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s)) / (c₂ * c₂ * c₂ * c₂ * c₂ * c₂)), ((((6 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s + (10 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s + (9 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s + (12 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s)) / ((4 : K) * c₂ * c₂ * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨2, 5, [(((-(45 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s + (10 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (45 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s + (10 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s)) / ((12 : K) * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ * c₂)), (((-(1620 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s - (720 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s + (240 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (2835 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s - (990 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s + (280 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (1215 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s - (270 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s + (40 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s)) / ((144 : K) * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨2, 5, [(((-(45 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s + (10 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (45 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s + (10 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s)) / ((24 : K) * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ * c₂)), (((-(1080 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s + (240 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s + (405 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s - (1710 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s + (280 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s + (405 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s - (630 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s + (40 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s)) / ((288 : K) * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 2, [(((-c₁ * c₁ * c₁ * c₁ * c₁ * s)) / (c₂ * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 2, [(((-c₁ * c₁ * c₁ * c₁ * c₁ * s)) / (c₂ * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨2, 3, [(((-(45 : K) * (v₂ : K) * c₁ * c₁ * c₁ * s * s + (10 : K) * (v₂ : K) * c₁ * c₁ * c₁ * s - (45 : K) * c₁ * c₁ * c₁ * s * s + (10 : K) * c₁ * c₁ * c₁ * s)) / ((12 : K) * c₂)), (((-(1215 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s * s * s - (945 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s * s + (270 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s - (2430 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s * s * s - (1755 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s * s + (470 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s - (1215 : K) * c₁ * c₁ * c₁ * c₁ * s * s * s - (810 : K) * c₁ * c₁ * c₁ * c₁ * s * s + (200 : K) * c₁ * c₁ * c₁ * c₁ * s)) / ((72 : K) * c₂))]⟩,
       ⟨2, 3, [(((-(45 : K) * (v₂ : K) * c₁ * c₁ * c₁ * s * s + (10 : K) * (v₂ : K) * c₁ * c₁ * c₁ * s - (45 : K) * c₁ * c₁ * c₁ * s * s + (10 : K) * c₁ * c₁ * c₁ * s)) / ((24 : K) * c₂)), (((-(405 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s * s * s - (1125 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s * s + (270 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s - (810 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s * s * s - (2115 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s * s + (470 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s - (405 : K) * c₁ * c₁ * c₁ * c₁ * s * s * s - (990 : K) * c₁ * c₁ * c₁ * c₁ * s * s + (200 : K) * c₁ * c₁ * c₁ * c₁ * s)) / ((144 : K) * c₂))]⟩,
       ⟨1, 0, [(((-c₂)) / (c₁))]⟩,
       ⟨2, -3, [(((-(12 : K) * c₂)) / ((5 : K) * ((v₂ : K) + (1 : K)) * s * c₁ * c₁ * c₁ * (((9 : K) * s) - (2 : K)))), ((((486 : K) * (v₂ : K) * c₂ * s * s + (378 : K) * (v₂ : K) * c₂ * s - (108 : K) * (v₂ : K) * c₂ + (486 : K) * c₂ * s * s + (324 : K) * c₂ * s - (80 : K) * c₂)) / ((5 : K) * ((v₂ : K) + (1 : K)) * s * c₁ * c₁ * (((9 : K) * s) - (2 : K)) * (((9 : K) * s) - (2 : K))))]⟩,
       ⟨2, -3, [(((-(24 : K) * c₂)) / ((5 : K) * ((v₂ : K) + (1 : K)) * s * c₁ * c₁ * c₁ * (((9 : K) * s) - (2 : K)))), ((((324 : K) * (v₂ : K) * c₂ * s * s + (900 : K) * (v₂ : K) * c₂ * s - (216 : K) * (v₂ : K) * c₂ + (324 : K) * c₂ * s * s + (792 : K) * c₂ * s - (160 : K) * c₂)) / ((5 : K) * ((v₂ : K) + (1 : K)) * s * c₁ * c₁ * (((9 : K) * s) - (2 : K)) * (((9 : K) * s) - (2 : K))))]⟩,
       ⟨1, 0, [(((-c₁)) / (c₂))]⟩,
       ⟨⟨2, -2, [(((-(12 : K) * c₂)) / ((5 : K) * ((v₂ : K) + (1 : K)) * c₁ * c₁ * c₁ * (((9 : K) * s) - (2 : K)))), ((((486 : K) * (v₂ : K) * c₂ * s * s - (1782 : K) * (v₂ : K) * c₂ * s + (372 : K) * (v₂ : K) * c₂ + (486 : K) * c₂ * s * s - (1836 : K) * c₂ * s + (400 : K) * c₂)) / ((5 : K) * ((v₂ : K) + (1 : K)) * c₁ * c₁ * (((9 : K) * s) - (2 : K)) * (((9 : K) * s) - (2 : K))))]⟩, ⟨2, -2, [((((12 : K) * c₂)) / ((5 : K) * ((v₂ : K) + (1 : K)) * c₁ * c₁ * (((9 : K) * s) - (2 : K)))), (((-(162 : K) * (v₂ : K) * c₂ * s * s + (1710 : K) * (v₂ : K) * c₂ * s - (372 : K) * (v₂ : K) * c₂ - (162 : K) * c₂ * s * s + (1764 : K) * c₂ * s - (400 : K) * c₂)) / ((5 : K) * ((v₂ : K) + (1 : K)) * c₁ * (((9 : K) * s) - (2 : K)) * (((9 : K) * s) - (2 : K))))]⟩, ⟨2, -3, [(((-(24 : K))) / ((5 : K) * ((v₂ : K) + (1 : K)) * s * c₁ * c₁ * c₁ * (((9 : K) * s) - (2 : K)))), ((((972 : K) * (v₂ : K) * s * s - (684 : K) * (v₂ : K) * s + (104 : K) * (v₂ : K) + (1134 : K) * s * s - (828 : K) * s + (160 : K))) / ((5 : K) * ((v₂ : K) + (1 : K)) * s * c₁ * c₁ * (((9 : K) * s) - (2 : K)) * (((9 : K) * s) - (2 : K))))]⟩, ⟨2, -3, [(((24 : K)) / ((5 : K) * ((v₂ : K) + (1 : K)) * s * c₁ * c₁ * (((9 : K) * s) - (2 : K)))), (((-(324 : K) * (v₂ : K) * s * s + (540 : K) * (v₂ : K) * s - (104 : K) * (v₂ : K) - (324 : K) * s * s + (648 : K) * s - (160 : K))) / ((5 : K) * ((v₂ : K) + (1 : K)) * c₁ * s * (((9 : K) * s) - (2 : K)) * (((9 : K) * s) - (2 : K))))]⟩⟩,
       ⟨⟨1, 3, [(((-(45 : K) * (v₂ : K) * c₁ * c₁ * c₁ * s * s + (10 : K) * (v₂ : K) * c₁ * c₁ * c₁ * s - (45 : K) * c₁ * c₁ * c₁ * s * s + (10 : K) * c₁ * c₁ * c₁ * s)) / ((12 : K) * c₂))]⟩, ⟨1, 1, [((((45 : K) * (v₂ : K) * c₁ * c₁ * c₂ * s - (10 : K) * (v₂ : K) * c₁ * c₁ * c₂ + (45 : K) * c₁ * c₁ * c₂ * s - (10 : K) * c₁ * c₁ * c₂)) / ((12 : K)))]⟩, ⟨1, 2, [(((c₁ * c₁ * s)) / (c₂ * c₂ * c₂))]⟩, ⟨1, 0, [(((-c₁)) / (c₂))]⟩⟩,
       ⟨⟨1, 3, [(((-(45 : K) * (v₂ : K) * c₁ * c₁ * c₁ * s * s + (10 : K) * (v₂ : K) * c₁ * c₁ * c₁ * s - (45 : K) * c₁ * c₁ * c₁ * s * s + (10 : K) * c₁ * c₁ * c₁ * s)) / ((24 : K) * c₂))]⟩, ⟨1, 2, [(((-(45 : K) * (v₂ : K) * c₁ * c₁ * c₁ * s * s + (10 : K) * (v₂ : K) * c₁ * c₁ * c₁ * s - (45 : K) * c₁ * c₁ * c₁ * s * s + (10 : K) * c₁ * c₁ * c₁ * s)) / ((16 : K)))]⟩, ⟨1, 1, [(((-(2 : K) * c₁)) / ((3 : K) * c₂ * c₂))]⟩, ⟨1, 0, [(((-c₁)) / (c₂))]⟩⟩⟩ := by
  dsimp (config := { zeta := true, beta := true, iota := true, proj := true }) only [B1StepStgCond]
  try generalize h__d5 : (((66 : K) * c₁ * (c₂ * c₂) * (s * s) * ((v₂ : K) * (v₂ : K))) + ((132 : K) * c₁ * (c₂ * c₂) * (s * s) * (v₂ : K)) + ((66 : K) * c₁ * (c₂ * c₂) * (s * s)) - (1 : K)) = d__5 at *
  try generalize h__d2 : (((11 : K) * c₁ * (c₂ * c₂) * (s * s) * ((v₂ : K) * (v₂ : K))) + ((22 : K) * c₁ * (c₂ * c₂) * (s * s) * (v₂ : K)) + ((11 : K) * c₁ * (c₂ * c₂) * (s * s)) + (1 : K)) = d__2 at *
  try generalize h__d3 : (((33 : K) * c₁ * (c₂ * c₂) * (s * s) * ((v₂ : K) * (v₂ : K))) + ((66 : K) * c₁ * (c₂ * c₂) * (s * s) * (v₂ : K)) + ((33 : K) * c₁ * (c₂ * c₂) * (s * s)) - (2 : K)) = d__3 at *
  try generalize h__d4 : (((44 : K) * c₁ * (c₂ * c₂) * (s * s) * ((v₂ : K) * (v₂ : K))) + ((88 : K) * c₁ * (c₂ * c₂) * (s * s) * (v₂ : K)) + ((44 : K) * c₁ * (c₂ * c₂) * (s * s)) + (1 : K)) = d__4 at *
  try generalize h__d6 : (((9 : K) * s) - (2 : K)) = d__6 at *
  try generalize h__d1 : ((v₂ : K) + (1 : K)) = d__1 at *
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
      ⟨by b1_om, by b1_om, by b1_om, by b1_zto, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (5 : K) ≠ 0)) hv_nz1) hs) hs) hc1) hc1) hc1) hc1) hc1) hc1) hc1) hc1) hs_nz5) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (24 : K) ≠ 0)) hc2) hc2) hc2) hc2) hc2) hc2))⟩, by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp⟩,
     ⟨⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hs) hc1) hc1) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hs) hc1) hc1) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hs) hc1) hc1) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-5 : K) ≠ 0)) hv_nz1) hs) hc1) hc1) hc1) hs_nz5) (mul_ne_zero ((by norm_num : (12 : K) ≠ 0)) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-5 : K) ≠ 0)) hv_nz1) hs) hc1) hc1) hc1) hs_nz5) (mul_ne_zero ((by norm_num : (24 : K) ≠ 0)) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero ((by norm_num : (-1 : K) ≠ 0)) hc2) (hc1)), by b1_om, by b1_om, by b1_eq⟩,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp⟩⟩

set_option linter.unusedVariables false in
set_option maxHeartbeats 2400000 in
private theorem cHD3_Bp_eq2_R3_cond {K : Type u} [Field K] [CharZero K]
    (v₁ v₂ v₃ : ℤ) {c₁ c₂ s : K}
    (hc1 : c₁ ≠ 0) (hc2 : c₂ ≠ 0) (hs : s ≠ 0)
    (hv1 : v₁ = -4 * v₂ - 5)
    (hv2 : 0 ≤ v₂)
    (hv3 : v₃ = -2 * v₂ - 2)
    (hv_nz1 : ((v₂ : K) + (1 : K)) ≠ 0)
    (hs_nz1 : (((11 : K) * c₁ * (c₂ * c₂) * (s * s) * ((v₂ : K) * (v₂ : K))) + ((22 : K) * c₁ * (c₂ * c₂) * (s * s) * (v₂ : K)) + ((11 : K) * c₁ * (c₂ * c₂) * (s * s)) + (1 : K)) ≠ 0)
    (hs_nz2 : (((33 : K) * c₁ * (c₂ * c₂) * (s * s) * ((v₂ : K) * (v₂ : K))) + ((66 : K) * c₁ * (c₂ * c₂) * (s * s) * (v₂ : K)) + ((33 : K) * c₁ * (c₂ * c₂) * (s * s)) - (2 : K)) ≠ 0)
    (hs_nz3 : (((44 : K) * c₁ * (c₂ * c₂) * (s * s) * ((v₂ : K) * (v₂ : K))) + ((88 : K) * c₁ * (c₂ * c₂) * (s * s) * (v₂ : K)) + ((44 : K) * c₁ * (c₂ * c₂) * (s * s)) + (1 : K)) ≠ 0)
    (hs_nz4 : (((66 : K) * c₁ * (c₂ * c₂) * (s * s) * ((v₂ : K) * (v₂ : K))) + ((132 : K) * c₁ * (c₂ * c₂) * (s * s) * (v₂ : K)) + ((66 : K) * c₁ * (c₂ * c₂) * (s * s)) - (1 : K)) ≠ 0)
    (hs_nz5 : (((9 : K) * s) - (2 : K)) ≠ 0) :
    B1StepStgCond ⟨.XE (.TL), .XR, .XE (.TL), .XL, .XL, .XE (.TR), .XL, .XL, .XL, .XL, .XR, .XL, .XR, .XL, .XE (.TE 1), .XL⟩ (-4 * v₂ - 5) (v₂) (-2 * v₂ - 2) (c₁) c₂
      ⟨(-v₁ + v₂), (v₂ + 1), 1, (v₁ + 1)⟩ ⟨(-2 * v₁ + v₃ - 2), (-v₁ + v₃ - 1), (-v₂), (v₁ - v₂)⟩ ⟨(-2 * v₁ + v₃ - 2), (-v₁ + v₃ - 1), (-v₁ - v₂ + v₃ - 1), (-v₂ + v₃ - 1)⟩
      ⟨⟨2, -2, [(((-(12 : K) * c₂)) / ((5 : K) * ((v₂ : K) + (1 : K)) * c₁ * c₁ * c₁ * (((9 : K) * s) - (2 : K)))), ((((486 : K) * (v₂ : K) * c₂ * s * s - (1782 : K) * (v₂ : K) * c₂ * s + (372 : K) * (v₂ : K) * c₂ + (486 : K) * c₂ * s * s - (1836 : K) * c₂ * s + (400 : K) * c₂)) / ((5 : K) * ((v₂ : K) + (1 : K)) * c₁ * c₁ * (((9 : K) * s) - (2 : K)) * (((9 : K) * s) - (2 : K))))]⟩, ⟨2, -2, [((((12 : K) * c₂)) / ((5 : K) * ((v₂ : K) + (1 : K)) * c₁ * c₁ * (((9 : K) * s) - (2 : K)))), (((-(162 : K) * (v₂ : K) * c₂ * s * s + (1710 : K) * (v₂ : K) * c₂ * s - (372 : K) * (v₂ : K) * c₂ - (162 : K) * c₂ * s * s + (1764 : K) * c₂ * s - (400 : K) * c₂)) / ((5 : K) * ((v₂ : K) + (1 : K)) * c₁ * (((9 : K) * s) - (2 : K)) * (((9 : K) * s) - (2 : K))))]⟩, ⟨2, -3, [(((-(24 : K))) / ((5 : K) * ((v₂ : K) + (1 : K)) * s * c₁ * c₁ * c₁ * (((9 : K) * s) - (2 : K)))), ((((972 : K) * (v₂ : K) * s * s - (684 : K) * (v₂ : K) * s + (104 : K) * (v₂ : K) + (1134 : K) * s * s - (828 : K) * s + (160 : K))) / ((5 : K) * ((v₂ : K) + (1 : K)) * s * c₁ * c₁ * (((9 : K) * s) - (2 : K)) * (((9 : K) * s) - (2 : K))))]⟩, ⟨2, -3, [(((24 : K)) / ((5 : K) * ((v₂ : K) + (1 : K)) * s * c₁ * c₁ * (((9 : K) * s) - (2 : K)))), (((-(324 : K) * (v₂ : K) * s * s + (540 : K) * (v₂ : K) * s - (104 : K) * (v₂ : K) - (324 : K) * s * s + (648 : K) * s - (160 : K))) / ((5 : K) * ((v₂ : K) + (1 : K)) * c₁ * s * (((9 : K) * s) - (2 : K)) * (((9 : K) * s) - (2 : K))))]⟩⟩
      ⟨⟨2, 2, [(1 : K), (-(20 : K) * (v₂ : K) * c₁ - (20 : K) * c₁)]⟩, ⟨2, 2, [(((-c₁)) / ((3 : K))), ((((7 : K) * (v₂ : K) * c₁ * c₁ + (7 : K) * c₁ * c₁)) / ((3 : K)))]⟩, ⟨2, 0, [(((2 : K)) / (c₂)), (((-(32 : K) * (v₂ : K) * c₁ - (33 : K) * c₁)) / (c₂))]⟩, ⟨2, 0, [(((-(2 : K) * c₁)) / ((3 : K) * c₂)), ((((2 : K) * (v₂ : K) * c₁ * c₁ + (2 : K) * c₁ * c₁)) / (c₂))]⟩⟩
      ⟨⟨2, 2, [(3 : K), (-(20 : K) * (v₂ : K) * c₁ - (20 : K) * c₁)]⟩, ⟨2, 2, [(-(3 : K) * c₁), ((12 : K) * (v₂ : K) * c₁ * c₁ + (12 : K) * c₁ * c₁)]⟩, ⟨2, 1, [(((3 : K)) / ((2 : K) * c₂)), (((-(10 : K) * (v₂ : K) * c₁ - (11 : K) * c₁)) / (c₂))]⟩, ⟨2, 1, [(((-(3 : K) * c₁)) / ((2 : K) * c₂)), ((((6 : K) * (v₂ : K) * c₁ * c₁ + (6 : K) * c₁ * c₁)) / (c₂))]⟩⟩
      ⟨(-3 * v₁ + v₂ + 2 * v₃ - 2), (-2 * v₁ + v₂ + 2 * v₃ - 1), (-2 * v₁ + 2 * v₃ - 1), (-v₁ + 2 * v₃ - 1)⟩ ⟨(-v₃), (v₁ - v₃ + 1), (-v₁ - v₂ + v₃ - 1), (-v₂ + v₃ - 1)⟩ ⟨(-v₃), (v₁ - v₂ - v₃), 1, (v₁ - v₂)⟩
      ⟨⟨2, -5, [(((-(288 : K) * c₂)) / ((25 : K) * ((v₂ : K) + (1 : K)) * ((v₂ : K) + (1 : K)) * s * c₁ * c₁ * c₁ * c₁ * c₁ * (((9 : K) * s) - (2 : K)) * (((9 : K) * s) - (2 : K)))), ((((15552 : K) * (v₂ : K) * c₂ * s * s - (49248 : K) * (v₂ : K) * c₂ * s + (10176 : K) * (v₂ : K) * c₂ + (15552 : K) * c₂ * s * s - (51840 : K) * c₂ * s + (11520 : K) * c₂)) / ((25 : K) * ((v₂ : K) + (1 : K)) * ((v₂ : K) + (1 : K)) * s * c₁ * c₁ * c₁ * c₁ * (((9 : K) * s) - (2 : K)) * (((9 : K) * s) - (2 : K)) * (((9 : K) * s) - (2 : K))))]⟩,
       ⟨2, 2, [(((-(2 : K) * c₁)) / ((3 : K) * c₂)), ((((46 : K) * (v₂ : K) * c₁ * c₁ + (46 : K) * c₁ * c₁)) / ((3 : K) * c₂))]⟩,
       ⟨2, 3, [(((-(9 : K) * c₁)) / ((2 : K) * c₂)), ((((48 : K) * (v₂ : K) * c₁ * c₁ + (48 : K) * c₁ * c₁)) / (c₂))]⟩,
       ⟨2, 0, [(((-(12 : K) * c₂)) / ((5 : K) * ((v₂ : K) + (1 : K)) * c₁ * c₁ * c₁ * (((9 : K) * s) - (2 : K)))), ((((486 : K) * (v₂ : K) * c₂ * s * s + (378 : K) * (v₂ : K) * c₂ * s - (108 : K) * (v₂ : K) * c₂ + (486 : K) * c₂ * s * s + (324 : K) * c₂ * s - (80 : K) * c₂)) / ((5 : K) * ((v₂ : K) + (1 : K)) * c₁ * c₁ * (((9 : K) * s) - (2 : K)) * (((9 : K) * s) - (2 : K))))]⟩,
       ⟨2, -1, [(((-(72 : K))) / ((5 : K) * ((v₂ : K) + (1 : K)) * s * c₁ * c₁ * c₁ * (((9 : K) * s) - (2 : K)))), ((((2916 : K) * (v₂ : K) * s * s + (2268 : K) * (v₂ : K) * s - (648 : K) * (v₂ : K) + (4050 : K) * s * s + (1692 : K) * s - (480 : K))) / ((5 : K) * ((v₂ : K) + (1 : K)) * s * c₁ * c₁ * (((9 : K) * s) - (2 : K)) * (((9 : K) * s) - (2 : K))))]⟩,
       ⟨2, -1, [(((36 : K)) / ((5 : K) * ((v₂ : K) + (1 : K)) * c₂ * c₁ * c₁ * (((9 : K) * s) - (2 : K)))), (((-(1458 : K) * (v₂ : K) * s * s - (1134 : K) * (v₂ : K) * s + (324 : K) * (v₂ : K) - (1458 : K) * s * s - (1134 : K) * s + (276 : K))) / ((5 : K) * ((v₂ : K) + (1 : K)) * c₁ * c₂ * (((9 : K) * s) - (2 : K)) * (((9 : K) * s) - (2 : K))))]⟩,
       ⟨2, -2, [(((36 : K)) / ((5 : K) * ((v₂ : K) + (1 : K)) * c₂ * s * c₁ * c₁ * (((9 : K) * s) - (2 : K)))), (((-(486 : K) * (v₂ : K) * s * s - (1350 : K) * (v₂ : K) * s + (324 : K) * (v₂ : K) - (810 : K) * s * s - (1332 : K) * s + (288 : K))) / ((5 : K) * ((v₂ : K) + (1 : K)) * c₁ * c₂ * s * (((9 : K) * s) - (2 : K)) * (((9 : K) * s) - (2 : K))))]⟩,
       ⟨2, 1, [(((c₁ * c₁)) / (c₂ * c₂)), (((-(7 : K) * (v₂ : K) * c₁ * c₁ * c₁ - (7 : K) * c₁ * c₁ * c₁)) / (c₂ * c₂))]⟩,
       ⟨2, -1, [(((-(864 : K) * c₂)) / ((25 : K) * ((v₂ : K) + (1 : K)) * ((v₂ : K) + (1 : K)) * s * c₁ * c₁ * c₁ * c₁ * c₁ * (((9 : K) * s) - (2 : K)) * (((9 : K) * s) - (2 : K)))), ((((46656 : K) * (v₂ : K) * c₂ * s * s + (59616 : K) * (v₂ : K) * c₂ * s - (15552 : K) * (v₂ : K) * c₂ + (46656 : K) * c₂ * s * s + (51840 : K) * c₂ * s - (11520 : K) * c₂)) / ((25 : K) * ((v₂ : K) + (1 : K)) * ((v₂ : K) + (1 : K)) * s * c₁ * c₁ * c₁ * c₁ * (((9 : K) * s) - (2 : K)) * (((9 : K) * s) - (2 : K)) * (((9 : K) * s) - (2 : K))))]⟩,
       ⟨2, 0, [(((72 : K)) / ((5 : K) * ((v₂ : K) + (1 : K)) * s * c₂ * c₂ * (((9 : K) * s) - (2 : K)))), (((-(972 : K) * (v₂ : K) * c₁ * s * s - (7236 : K) * (v₂ : K) * c₁ * s + (1656 : K) * (v₂ : K) * c₁ - (972 : K) * c₁ * s * s - (6912 : K) * c₁ * s + (1488 : K) * c₁)) / ((5 : K) * ((v₂ : K) + (1 : K)) * s * c₂ * c₂ * (((9 : K) * s) - (2 : K)) * (((9 : K) * s) - (2 : K))))]⟩,
       ⟨2, 1, [(((12 : K)) / ((5 : K) * ((v₂ : K) + (1 : K)) * c₂ * (((9 : K) * s) - (2 : K)))), (((-(162 : K) * (v₂ : K) * c₁ * s * s - (1206 : K) * (v₂ : K) * c₁ * s + (276 : K) * (v₂ : K) * c₁ - (162 : K) * c₁ * s * s - (1152 : K) * c₁ * s + (248 : K) * c₁)) / ((5 : K) * ((v₂ : K) + (1 : K)) * c₂ * (((9 : K) * s) - (2 : K)) * (((9 : K) * s) - (2 : K))))]⟩,
       ⟨2, 2, [(((-(24 : K))) / ((5 : K) * ((v₂ : K) + (1 : K)) * c₁ * (((9 : K) * s) - (2 : K)))), ((((972 : K) * (v₂ : K) * s * s + (2268 : K) * (v₂ : K) * s - (552 : K) * (v₂ : K) + (972 : K) * s * s + (2160 : K) * s - (496 : K))) / ((5 : K) * ((v₂ : K) + (1 : K)) * (((9 : K) * s) - (2 : K)) * (((9 : K) * s) - (2 : K))))]⟩,
       ⟨2, 1, [(((24 : K)) / ((5 : K) * ((v₂ : K) + (1 : K)) * c₁ * s * (((9 : K) * s) - (2 : K)))), (((-(324 : K) * (v₂ : K) * s * s - (2412 : K) * (v₂ : K) * s + (552 : K) * (v₂ : K) - (108 : K) * s * s - (2352 : K) * s + (496 : K))) / ((5 : K) * ((v₂ : K) + (1 : K)) * s * (((9 : K) * s) - (2 : K)) * (((9 : K) * s) - (2 : K))))]⟩,
       ⟨2, 0, [(((-(864 : K))) / ((25 : K) * ((v₂ : K) + (1 : K)) * ((v₂ : K) + (1 : K)) * c₂ * s * c₁ * c₁ * c₁ * (((9 : K) * s) - (2 : K)) * (((9 : K) * s) - (2 : K)))), ((((46656 : K) * (v₂ : K) * s * s + (114048 : K) * (v₂ : K) * s - (27648 : K) * (v₂ : K) + (46656 : K) * s * s + (106272 : K) * s - (23616 : K))) / ((25 : K) * ((v₂ : K) + (1 : K)) * ((v₂ : K) + (1 : K)) * c₂ * s * c₁ * c₁ * (((9 : K) * s) - (2 : K)) * (((9 : K) * s) - (2 : K)) * (((9 : K) * s) - (2 : K))))]⟩,
       ⟨2, 0, [((((12 : K) * c₂)) / ((5 : K) * ((v₂ : K) + (1 : K)) * c₁ * c₁ * (((9 : K) * s) - (2 : K)))), (((-(162 : K) * (v₂ : K) * c₂ * s * s - (450 : K) * (v₂ : K) * c₂ * s + (108 : K) * (v₂ : K) * c₂ - (162 : K) * c₂ * s * s - (396 : K) * c₂ * s + (80 : K) * c₂)) / ((5 : K) * ((v₂ : K) + (1 : K)) * c₁ * (((9 : K) * s) - (2 : K)) * (((9 : K) * s) - (2 : K))))]⟩,
       ⟨2, -1, [(((72 : K)) / ((5 : K) * ((v₂ : K) + (1 : K)) * s * c₁ * c₁ * (((9 : K) * s) - (2 : K)))), (((-(972 : K) * (v₂ : K) * s * s - (2700 : K) * (v₂ : K) * s + (648 : K) * (v₂ : K) - (972 : K) * s * s - (2376 : K) * s + (480 : K))) / ((5 : K) * ((v₂ : K) + (1 : K)) * c₁ * s * (((9 : K) * s) - (2 : K)) * (((9 : K) * s) - (2 : K))))]⟩,
       ⟨2, 1, [((((45 : K) * (v₂ : K) * c₁ * c₁ * c₂ * s - (10 : K) * (v₂ : K) * c₁ * c₁ * c₂ + (45 : K) * c₁ * c₁ * c₂ * s - (10 : K) * c₁ * c₁ * c₂)) / ((36 : K))), ((((1215 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂ * s * s + (945 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂ * s - (270 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂ + (2700 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂ * s * s + (1695 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂ * s - (470 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂ + (1485 : K) * c₁ * c₁ * c₁ * c₂ * s * s + (750 : K) * c₁ * c₁ * c₁ * c₂ * s - (200 : K) * c₁ * c₁ * c₁ * c₂)) / ((216 : K)))]⟩,
       ⟨2, 3, [((((45 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s * s - (10 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s + (45 : K) * c₁ * c₁ * c₁ * c₁ * s * s - (10 : K) * c₁ * c₁ * c₁ * c₁ * s)) / ((36 : K) * c₂)), ((((405 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s - (765 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s + (150 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s + (810 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s - (1665 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s + (370 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s + (405 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s - (900 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s + (220 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s)) / ((216 : K) * c₂))]⟩,
       ⟨2, 0, [(1 : K), (((-(7 : K) * c₁ * s)) / ((4 : K)))]⟩,
       ⟨2, 0, [(1 : K), ((((2 : K) * c₁ * s - c₁)) / ((2 : K)))]⟩,
       ⟨2, 0, [(1 : K), (((-(3 : K) * c₁ * s - (2 : K) * c₁)) / ((3 : K)))]⟩,
       ⟨2, 0, [c₁, ((((28 : K) * (v₂ : K) * c₁ * c₁ * s + (35 : K) * c₁ * c₁ * s)) / ((4 : K)))]⟩,
       ⟨1, 0, [c₂]⟩,
       ⟨1, 0, [(1 : K)]⟩,
       ⟨1, 0, [c₁]⟩,
       ⟨1, 0, [c₂]⟩,
       ⟨2, 0, [(1 : K), (-(2 : K) * (v₂ : K) * c₁ * s + (v₂ : K) * c₁ - (2 : K) * c₁ * s + c₁)]⟩,
       ⟨1, 0, [c₁]⟩,
       ⟨1, 0, [c₂]⟩,
       ⟨2, 0, [(1 : K), ((((6 : K) * (v₂ : K) * c₁ * s + (4 : K) * (v₂ : K) * c₁ + (6 : K) * c₁ * s + (4 : K) * c₁)) / ((3 : K)))]⟩,
       ⟨2, -1, [(((-(72 : K))) / ((5 : K) * ((v₂ : K) + (1 : K)) * s * c₁ * c₁ * (((9 : K) * s) - (2 : K)))), (((-(1620 : K) * (v₂ : K) * s * s + (3276 : K) * (v₂ : K) * s - (648 : K) * (v₂ : K) - (1620 : K) * s * s + (2952 : K) * s - (480 : K))) / ((5 : K) * ((v₂ : K) + (1 : K)) * c₁ * s * (((9 : K) * s) - (2 : K)) * (((9 : K) * s) - (2 : K))))]⟩,
       ⟨1, -1, [(((-(72 : K) * c₂)) / ((5 : K) * ((v₂ : K) + (1 : K)) * s * c₁ * c₁ * c₁ * (((9 : K) * s) - (2 : K))))]⟩,
       ⟨1, -2, [((((5184 : K) * c₂)) / ((25 : K) * ((v₂ : K) + (1 : K)) * ((v₂ : K) + (1 : K)) * s * s * c₁ * c₁ * c₁ * c₁ * c₁ * (((9 : K) * s) - (2 : K)) * (((9 : K) * s) - (2 : K))))]⟩,
       ⟨1, -1, [(((36 : K)) / ((5 : K) * ((v₂ : K) + (1 : K)) * c₁ * c₂ * (((9 : K) * s) - (2 : K))))]⟩,
       ⟨2, 0, [(1 : K)]⟩,
       ⟨2, 1, [(((c₁ * c₁)) / (c₂ * c₂)), ((((6 : K) * (v₂ : K) * c₁ * c₁ * c₁ * s - (17 : K) * (v₂ : K) * c₁ * c₁ * c₁ + (6 : K) * c₁ * c₁ * c₁ * s - (17 : K) * c₁ * c₁ * c₁)) / ((3 : K) * c₂ * c₂))]⟩,
       ⟨1, -1, [(((36 : K)) / ((5 : K) * ((v₂ : K) + (1 : K)) * s * c₂ * c₂ * (((9 : K) * s) - (2 : K))))]⟩,
       ⟨2, 1, [(((c₁ * c₁)) / (c₂ * c₂)), (((-(7 : K) * (v₂ : K) * c₁ * c₁ * c₁ - (7 : K) * c₁ * c₁ * c₁)) / (c₂ * c₂))]⟩,
       ⟨1, 0, [((((36 : K) * c₁)) / ((5 : K) * ((v₂ : K) + (1 : K)) * c₂ * c₂ * c₂ * (((9 : K) * s) - (2 : K))))]⟩,
       ⟨1, -1, [(((2592 : K)) / ((25 : K) * ((v₂ : K) + (1 : K)) * ((v₂ : K) + (1 : K)) * c₁ * s * c₂ * c₂ * c₂ * (((9 : K) * s) - (2 : K)) * (((9 : K) * s) - (2 : K))))]⟩,
       ⟨1, -1, [(((2592 : K)) / ((25 : K) * ((v₂ : K) + (1 : K)) * ((v₂ : K) + (1 : K)) * c₁ * s * c₂ * c₂ * c₂ * (((9 : K) * s) - (2 : K)) * (((9 : K) * s) - (2 : K))))]⟩,
       ⟨1, -1, [(((2592 : K)) / ((25 : K) * ((v₂ : K) + (1 : K)) * ((v₂ : K) + (1 : K)) * c₁ * s * c₂ * c₂ * c₂ * (((9 : K) * s) - (2 : K)) * (((9 : K) * s) - (2 : K))))]⟩,
       ⟨1, 1, [((((24 : K) * c₁)) / ((5 : K) * s * (((9 : K) * s) - (2 : K)) * c₂ * c₂))]⟩,
       ⟨1, 1, [((((24 : K) * c₁)) / ((5 : K) * s * (((9 : K) * s) - (2 : K)) * c₂ * c₂))]⟩,
       ⟨1, 0, [(-(1 : K))]⟩,
       ⟨1, 0, [(-(1 : K))]⟩,
       ⟨1, 2, [(((-(45 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₂ * s + (10 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₂ - (90 : K) * (v₂ : K) * c₁ * c₁ * c₂ * s + (20 : K) * (v₂ : K) * c₁ * c₁ * c₂ - (45 : K) * c₁ * c₁ * c₂ * s + (10 : K) * c₁ * c₁ * c₂)) / ((108 : K)))]⟩,
       ⟨1, 0, [(-(1 : K))]⟩,
       ⟨1, 0, [(-(1 : K))]⟩,
       ⟨1, -2, [(((-(108 : K))) / ((5 : K) * ((v₂ : K) + (1 : K)) * ((v₂ : K) + (1 : K)) * c₂ * c₁ * c₁ * (((9 : K) * s) - (2 : K))))]⟩,
       ⟨⟨1, 0, [((((12 : K) * c₂)) / ((5 : K) * ((v₂ : K) + (1 : K)) * c₁ * c₁ * c₁ * (((9 : K) * s) - (2 : K))))]⟩, ⟨1, 0, [(((-(12 : K) * c₂)) / ((5 : K) * ((v₂ : K) + (1 : K)) * c₁ * c₁ * (((9 : K) * s) - (2 : K))))]⟩, ⟨1, -1, [(((72 : K)) / ((5 : K) * ((v₂ : K) + (1 : K)) * s * c₁ * c₁ * c₁ * (((9 : K) * s) - (2 : K))))]⟩, ⟨1, -1, [(((-(72 : K))) / ((5 : K) * ((v₂ : K) + (1 : K)) * s * c₁ * c₁ * (((9 : K) * s) - (2 : K))))]⟩⟩,
       ⟨⟨1, 0, [(-(1 : K))]⟩, ⟨1, -1, [(((3 : K)) / (((v₂ : K) + (1 : K))))]⟩, ⟨1, -1, [(((36 : K)) / ((5 : K) * ((v₂ : K) + (1 : K)) * c₂ * c₁ * c₁ * (((9 : K) * s) - (2 : K))))]⟩, ⟨1, -2, [(((-(108 : K))) / ((5 : K) * ((v₂ : K) + (1 : K)) * ((v₂ : K) + (1 : K)) * c₂ * c₁ * c₁ * (((9 : K) * s) - (2 : K))))]⟩⟩,
       ⟨⟨1, 0, [(-(1 : K))]⟩, ⟨1, 3, [(((-(45 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s * s + (10 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s - (45 : K) * c₁ * c₁ * c₁ * c₁ * s * s + (10 : K) * c₁ * c₁ * c₁ * c₁ * s)) / ((36 : K) * c₂))]⟩, ⟨1, 0, [(((-(v₂ : K) - (1 : K))) / ((3 : K) * s))]⟩, ⟨1, 3, [(((-(45 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s + (10 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (90 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s + (20 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (45 : K) * c₁ * c₁ * c₁ * c₁ * s + (10 : K) * c₁ * c₁ * c₁ * c₁)) / ((108 : K) * c₂))]⟩⟩⟩ := by
  dsimp (config := { zeta := true, beta := true, iota := true, proj := true }) only [B1StepStgCond]
  try generalize h__d5 : (((66 : K) * c₁ * (c₂ * c₂) * (s * s) * ((v₂ : K) * (v₂ : K))) + ((132 : K) * c₁ * (c₂ * c₂) * (s * s) * (v₂ : K)) + ((66 : K) * c₁ * (c₂ * c₂) * (s * s)) - (1 : K)) = d__5 at *
  try generalize h__d2 : (((11 : K) * c₁ * (c₂ * c₂) * (s * s) * ((v₂ : K) * (v₂ : K))) + ((22 : K) * c₁ * (c₂ * c₂) * (s * s) * (v₂ : K)) + ((11 : K) * c₁ * (c₂ * c₂) * (s * s)) + (1 : K)) = d__2 at *
  try generalize h__d3 : (((33 : K) * c₁ * (c₂ * c₂) * (s * s) * ((v₂ : K) * (v₂ : K))) + ((66 : K) * c₁ * (c₂ * c₂) * (s * s) * (v₂ : K)) + ((33 : K) * c₁ * (c₂ * c₂) * (s * s)) - (2 : K)) = d__3 at *
  try generalize h__d4 : (((44 : K) * c₁ * (c₂ * c₂) * (s * s) * ((v₂ : K) * (v₂ : K))) + ((88 : K) * c₁ * (c₂ * c₂) * (s * s) * (v₂ : K)) + ((44 : K) * c₁ * (c₂ * c₂) * (s * s)) + (1 : K)) = d__4 at *
  try generalize h__d6 : (((9 : K) * s) - (2 : K)) = d__6 at *
  try generalize h__d1 : ((v₂ : K) + (1 : K)) = d__1 at *
  refine ⟨⟨by omega, by omega, by omega, by omega, by omega, by omega,
      by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
      by omega, by omega, by omega, by omega⟩,
     ⟨by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero ((by norm_num : (-72 : K) ≠ 0)) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (5 : K) ≠ 0)) hv_nz1) hs) hc1) hc1) hc1) hs_nz5))⟩, by b1_jp,
      (by b1_om), by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero ((by norm_num : (36 : K) ≠ 0)) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (5 : K) ≠ 0)) hv_nz1) hc2) hs) hc1) hc1) hs_nz5))⟩, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero ((by norm_num : (24 : K) ≠ 0)) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (5 : K) ≠ 0)) hv_nz1) hc1) hs) hs_nz5))⟩, by b1_jp,
      (by b1_om), by b1_jp⟩,
     ⟨⟨by b1_om, by b1_nz_goal (div_ne_zero ((by norm_num : (-864 : K) ≠ 0)) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (25 : K) ≠ 0)) hv_nz1) hv_nz1) hc2) hs) hc1) hc1) hc1) hs_nz5) hs_nz5)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero ((by norm_num : (-864 : K) ≠ 0)) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (25 : K) ≠ 0)) hv_nz1) hv_nz1) hc2) hs) hc1) hc1) hc1) hs_nz5) hs_nz5)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero ((by norm_num : (-864 : K) ≠ 0)) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (25 : K) ≠ 0)) hv_nz1) hv_nz1) hc2) hs) hc1) hc1) hc1) hs_nz5) hs_nz5)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero ((by norm_num : (-864 : K) ≠ 0)) hc2) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (25 : K) ≠ 0)) hv_nz1) hv_nz1) hs) hc1) hc1) hc1) hc1) hc1) hs_nz5) hs_nz5)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero ((by norm_num : (-864 : K) ≠ 0)) hc2) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (25 : K) ≠ 0)) hv_nz1) hv_nz1) hs) hc1) hc1) hc1) hc1) hc1) hs_nz5) hs_nz5)), by b1_om, by b1_om, by b1_eq⟩,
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
      ⟨by b1_om, by b1_om, by b1_om, by b1_zto, by b1_nz_goal (div_ne_zero (mul_ne_zero ((by norm_num : (24 : K) ≠ 0)) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (5 : K) ≠ 0)) hs) hs_nz5) hc2) hc2))⟩, by b1_jp,
      (by b1_om), by b1_jp⟩,
     ⟨⟨by b1_om, by b1_nz_goal (div_ne_zero ((by norm_num : (-2592 : K) ≠ 0)) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (25 : K) ≠ 0)) hv_nz1) hv_nz1) hc1) hs) hc2) hc2) hc2) hs_nz5) hs_nz5)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero ((by norm_num : (-2592 : K) ≠ 0)) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (25 : K) ≠ 0)) hv_nz1) hv_nz1) hc1) hs) hc2) hc2) hc2) hs_nz5) hs_nz5)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero ((by norm_num : (-2592 : K) ≠ 0)) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (25 : K) ≠ 0)) hv_nz1) hv_nz1) hc1) hs) hc2) hc2) hc2) hs_nz5) hs_nz5)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (by norm_num : (-1 : K) ≠ 0), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (by norm_num : (-1 : K) ≠ 0), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-5 : K) ≠ 0)) hv_nz1) hv_nz1) hc2) hc1) hc1) hs_nz5) ((by norm_num : (108 : K) ≠ 0))), by b1_om, by b1_om, by b1_eq⟩,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp⟩⟩

set_option maxHeartbeats 6000000 in
theorem classB1_cHD3_Bp_eq2_norm {K : Type u} [Field K] [CharZero K]
    {F₀ F₁ F₂ F₃ : RatFunc K} {v₁ v₂ v₃ : ℤ} {c₁ c₂ : K}
    (hc1 : c₁ ≠ 0) (hc2 : c₂ ≠ 0)
    (hF₀ : HasOrdVal F₀ 0 1) (hF₁ : HasOrdVal F₁ v₁ c₁)
    (hF₂ : HasOrdVal F₂ v₂ c₂) (hF₃ : HasOrdVal F₃ v₃ 1)
    (hv1 : v₁ = -4 * v₂ - 5) (hv2 : 0 ≤ v₂) (hv3 : v₃ = -2 * v₂ - 2) :
    B1NormGoal F₀ F₁ F₂ F₃ := by
  rw [hv1] at hF₁
  rw [hv3] at hF₃
  have hv_nz1 : ((v₂ : K) + (1 : K)) ≠ 0 := by
    have heq : ((v₂ : K) + (1 : K)) = (((v₂ + (1 : ℤ)) : ℤ) : K) := by push_cast; ring
    rw [heq]; exact Int.cast_ne_zero.mpr (by omega)
  let sP0 : Polynomial K := polyOfList [(1 : K), (0 : K), (((11 : K) * c₁ * (c₂ * c₂) * ((v₂ : K) * (v₂ : K))) + ((22 : K) * c₁ * (c₂ * c₂) * (v₂ : K)) + ((11 : K) * c₁ * (c₂ * c₂)))]
  let sP1 : Polynomial K := polyOfList [(-2 : K), (0 : K), (((33 : K) * c₁ * (c₂ * c₂) * ((v₂ : K) * (v₂ : K))) + ((66 : K) * c₁ * (c₂ * c₂) * (v₂ : K)) + ((33 : K) * c₁ * (c₂ * c₂)))]
  let sP2 : Polynomial K := polyOfList [(1 : K), (0 : K), (((44 : K) * c₁ * (c₂ * c₂) * ((v₂ : K) * (v₂ : K))) + ((88 : K) * c₁ * (c₂ * c₂) * (v₂ : K)) + ((44 : K) * c₁ * (c₂ * c₂)))]
  let sP3 : Polynomial K := polyOfList [(-1 : K), (0 : K), (((66 : K) * c₁ * (c₂ * c₂) * ((v₂ : K) * (v₂ : K))) + ((132 : K) * c₁ * (c₂ * c₂) * (v₂ : K)) + ((66 : K) * c₁ * (c₂ * c₂)))]
  let sP4 : Polynomial K := polyOfList [(-2 : K), (9 : K)]
  obtain ⟨s, hs, hs_all⟩ := exists_ne_zero_eval_ne_zero [sP0, sP1, sP2, sP3, sP4] (by
    intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl
    · exact poly_ne_zero_of_coeff 0 (by rw [polyOfList_coeff]; dsimp [listCoeff, List.getD]; exact (by norm_num : (1 : K) ≠ 0))
    · exact poly_ne_zero_of_coeff 0 (by rw [polyOfList_coeff]; dsimp [listCoeff, List.getD]; exact (by norm_num : (-2 : K) ≠ 0))
    · exact poly_ne_zero_of_coeff 0 (by rw [polyOfList_coeff]; dsimp [listCoeff, List.getD]; exact (by norm_num : (1 : K) ≠ 0))
    · exact poly_ne_zero_of_coeff 0 (by rw [polyOfList_coeff]; dsimp [listCoeff, List.getD]; exact (by norm_num : (-1 : K) ≠ 0))
    · exact poly_ne_zero_of_coeff 0 (by rw [polyOfList_coeff]; dsimp [listCoeff, List.getD]; exact (by norm_num : (-2 : K) ≠ 0))
  )
  have hs_nz1 : (((11 : K) * c₁ * (c₂ * c₂) * (s * s) * ((v₂ : K) * (v₂ : K))) + ((22 : K) * c₁ * (c₂ * c₂) * (s * s) * (v₂ : K)) + ((11 : K) * c₁ * (c₂ * c₂) * (s * s)) + (1 : K)) ≠ 0 := by
    have hev := hs_all sP0 (by simp)
    convert hev using 1; simp only [sP0, polyOfList, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_zero]; ring
  have hs_nz2 : (((33 : K) * c₁ * (c₂ * c₂) * (s * s) * ((v₂ : K) * (v₂ : K))) + ((66 : K) * c₁ * (c₂ * c₂) * (s * s) * (v₂ : K)) + ((33 : K) * c₁ * (c₂ * c₂) * (s * s)) - (2 : K)) ≠ 0 := by
    have hev := hs_all sP1 (by simp)
    convert hev using 1; simp only [sP1, polyOfList, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_zero]; ring
  have hs_nz3 : (((44 : K) * c₁ * (c₂ * c₂) * (s * s) * ((v₂ : K) * (v₂ : K))) + ((88 : K) * c₁ * (c₂ * c₂) * (s * s) * (v₂ : K)) + ((44 : K) * c₁ * (c₂ * c₂) * (s * s)) + (1 : K)) ≠ 0 := by
    have hev := hs_all sP2 (by simp)
    convert hev using 1; simp only [sP2, polyOfList, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_zero]; ring
  have hs_nz4 : (((66 : K) * c₁ * (c₂ * c₂) * (s * s) * ((v₂ : K) * (v₂ : K))) + ((132 : K) * c₁ * (c₂ * c₂) * (s * s) * (v₂ : K)) + ((66 : K) * c₁ * (c₂ * c₂) * (s * s)) - (1 : K)) ≠ 0 := by
    have hev := hs_all sP3 (by simp)
    convert hev using 1; simp only [sP3, polyOfList, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_zero]; ring
  have hs_nz5 : (((9 : K) * s) - (2 : K)) ≠ 0 := by
    have hev := hs_all sP4 (by simp)
    convert hev using 1; simp only [sP4, polyOfList, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_zero]; ring
  have hcM0 := cHD3_Bp_eq2_M0_cond v₁ v₂ v₃ hc1 hc2 hs hv1 hv2 hv3 hv_nz1 hs_nz1 hs_nz2 hs_nz3 hs_nz4 hs_nz5
  have hM0 := mkB1CurveBlockD_xtK hF₀ hF₁ hF₂ hF₃ 5 (by b1_om) (-v₂) (-v₁ - 1) 1 (by b1_om) 0 1
    (C_k := (((1 : K)) / (c₂))) (A_k := s) (div_ne_zero ((by norm_num : (1 : K) ≠ 0)) (hc2)) hs (.XE (.TE 0)) (.XL) hcM0.1 hcM0.2.1
    (v₁ - v₂) 0 _ _ (by b1_om) (by b1_om) hcM0.2.2.1 hcM0.2.2.2
  have hcM1 := cHD3_Bp_eq2_M1_cond v₁ v₂ v₃ hc1 hc2 hs hv1 hv2 hv3 hv_nz1 hs_nz1 hs_nz2 hs_nz3 hs_nz4 hs_nz5
  have hM1 := mkB1CurveBlockD_xtK hF₀ hF₁ hF₂ hF₃ 5 (by b1_om) (-v₂) (-v₁ - 1) 1 (by b1_om) 0 1
    (C_k := (((2 : K)) / (c₂))) (A_k := (1 : K)) (div_ne_zero ((by norm_num : (2 : K) ≠ 0)) (hc2)) (by norm_num : (1 : K) ≠ 0) (.XE (.TE 0)) (.XL) hcM1.1 hcM1.2.1
    (v₁ - v₂) 0 _ _ (by b1_om) (by b1_om) hcM1.2.2.1 hcM1.2.2.2
  have hcM2 := cHD3_Bp_eq2_M2_cond v₁ v₂ v₃ hc1 hc2 hs hv1 hv2 hv3 hv_nz1 hs_nz1 hs_nz2 hs_nz3 hs_nz4 hs_nz5
  have hM2 := mkB1CurveBlockD_xtK hF₀ hF₁ hF₂ hF₃ 5 (by b1_om) (-v₂) (-v₁ - 1) 1 (by b1_om) 0 1
    (C_k := (((1 : K)) / (c₂))) (A_k := (2 : K)) (div_ne_zero ((by norm_num : (1 : K) ≠ 0)) (hc2)) (by norm_num : (2 : K) ≠ 0) (.XE (.TE 0)) (.XL) hcM2.1 hcM2.2.1
    (v₁ - v₂) 0 _ _ (by b1_om) (by b1_om) hcM2.2.2.1 hcM2.2.2.2
  have hcM3 := cHD3_Bp_eq2_M3_cond v₁ v₂ v₃ hc1 hc2 hs hv1 hv2 hv3 hv_nz1 hs_nz1 hs_nz2 hs_nz3 hs_nz4 hs_nz5
  have hM3 := mkB1CurveBlockD_xtK hF₀ hF₁ hF₂ hF₃ 5 (by b1_om) (-v₂) (-v₁ - 1) 1 (by b1_om) 0 1
    (C_k := (((3 : K)) / (c₂))) (A_k := (1 : K)) (div_ne_zero ((by norm_num : (3 : K) ≠ 0)) (hc2)) (by norm_num : (1 : K) ≠ 0) (.XE (.TE 0)) (.XL) hcM3.1 hcM3.2.1
    (v₁ - v₂) 0 _ _ (by b1_om) (by b1_om) hcM3.2.2.1 hcM3.2.2.2
  have hcM4 := cHD3_Bp_eq2_M4_cond v₁ v₂ v₃ hc1 hc2 hs hv1 hv2 hv3 hv_nz1 hs_nz1 hs_nz2 hs_nz3 hs_nz4 hs_nz5
  have hM4 := mkB1CurveBlockD_xtK hF₀ hF₁ hF₂ hF₃ 5 (by b1_om) (-v₂) (-v₁ - 1) 1 (by b1_om) 0 1
    (C_k := (((1 : K)) / (c₂))) (A_k := (3 : K)) (div_ne_zero ((by norm_num : (1 : K) ≠ 0)) (hc2)) (by norm_num : (3 : K) ≠ 0) (.XE (.TE 0)) (.XL) hcM4.1 hcM4.2.1
    (v₁ - v₂) 0 _ _ (by b1_om) (by b1_om) hcM4.2.2.1 hcM4.2.2.2
  have hcM5 := cHD3_Bp_eq2_M5_cond v₁ v₂ v₃ hc1 hc2 hs hv1 hv2 hv3 hv_nz1 hs_nz1 hs_nz2 hs_nz3 hs_nz4 hs_nz5
  have hM5 := mkB1CurveBlockD_xtK hF₀ hF₁ hF₂ hF₃ 5 (by b1_om) (-v₂) (-v₁ - 1) 1 (by b1_om) 0 1
    (C_k := (((2 : K)) / (c₂))) (A_k := (3 : K)) (div_ne_zero ((by norm_num : (2 : K) ≠ 0)) (hc2)) (by norm_num : (3 : K) ≠ 0) (.XE (.TE 0)) (.XL) hcM5.1 hcM5.2.1
    (v₁ - v₂) 0 _ _ (by b1_om) (by b1_om) hcM5.2.2.1 hcM5.2.2.2
  have hL0 := b1_step_ord_xt_staged hF₀ hF₁ hF₂ hF₃ hM0.2.2 hM1.2.2 hM2.2.2 _ _ _ _ _ (cHD3_Bp_eq2_L0_cond v₁ v₂ v₃ hc1 hc2 hs hv1 hv2 hv3 hv_nz1 hs_nz1 hs_nz2 hs_nz3 hs_nz4 hs_nz5)
  have hL1 := b1_step_ord_xt_staged hF₀ hF₁ hF₂ hF₃ hL0.2.1 hM3.2.2 hM4.2.2 _ _ _ _ _ (cHD3_Bp_eq2_L1_cond v₁ v₂ v₃ hc1 hc2 hs hv1 hv2 hv3 hv_nz1 hs_nz1 hs_nz2 hs_nz3 hs_nz4 hs_nz5)
  have hL2 := b1_step_ord_xt_staged hF₀ hF₁ hF₂ hF₃ hL0.2.2.1 hL1.2.2.1 hM5.2.2 _ _ _ _ _ (cHD3_Bp_eq2_L2_cond v₁ v₂ v₃ hc1 hc2 hs hv1 hv2 hv3 hv_nz1 hs_nz1 hs_nz2 hs_nz3 hs_nz4 hs_nz5)
  have hL3 := b1_step_ord_xt_staged hF₀ hF₁ hF₂ hF₃ hL0.2.2.2 hL1.2.2.2 hL2.2.2.2 _ _ _ _ _ (cHD3_Bp_eq2_L3_cond v₁ v₂ v₃ hc1 hc2 hs hv1 hv2 hv3 hv_nz1 hs_nz1 hs_nz2 hs_nz3 hs_nz4 hs_nz5)
  have hR0 := b1_step_ord_xt_staged hF₀ hF₁ hF₂ hF₃ hM2.2.2 hM4.2.2 hM5.2.2 _ _ _ _ _ (cHD3_Bp_eq2_R0_cond v₁ v₂ v₃ hc1 hc2 hs hv1 hv2 hv3 hv_nz1 hs_nz1 hs_nz2 hs_nz3 hs_nz4 hs_nz5)
  have hR1 := b1_step_ord_xt_staged hF₀ hF₁ hF₂ hF₃ hM1.2.2 hM3.2.2 hR0.2.2.2 _ _ _ _ _ (cHD3_Bp_eq2_R1_cond v₁ v₂ v₃ hc1 hc2 hs hv1 hv2 hv3 hv_nz1 hs_nz1 hs_nz2 hs_nz3 hs_nz4 hs_nz5)
  have hR2 := b1_step_ord_xt_staged hF₀ hF₁ hF₂ hF₃ hM0.2.2 hR1.2.2.1 hR0.2.2.1 _ _ _ _ _ (cHD3_Bp_eq2_R2_cond v₁ v₂ v₃ hc1 hc2 hs hv1 hv2 hv3 hv_nz1 hs_nz1 hs_nz2 hs_nz3 hs_nz4 hs_nz5)
  have hR3 := b1_step_ord_xt_staged hF₀ hF₁ hF₂ hF₃ hR2.2.1 hR1.2.1 hR0.2.1 _ _ _ _ _ (cHD3_Bp_eq2_R3_cond v₁ v₂ v₃ hc1 hc2 hs hv1 hv2 hv3 hv_nz1 hs_nz1 hs_nz2 hs_nz3 hs_nz4 hs_nz5)
  refine finish_xt_chamber ⟨hM0.1, hM0.2.1⟩ ⟨hM1.1, hM1.2.1⟩ ⟨hM2.1, hM2.2.1⟩
    ⟨hM3.1, hM3.2.1⟩ ⟨hM4.1, hM4.2.1⟩ ⟨hM5.1, hM5.2.1⟩
    hL0.1 hL1.1 hL2.1 hL3.1 hR0.1 hR1.1 hR2.1 hR3.1 1 1 0 ?_
  simp only [leftPath, rightPath, step₁₂₃, step₁₂₄, step₁₃₄, step₂₃₄, onTriple, readTriple,
    Function.update_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Fin.isValue, Fin.reduceEq, ↓reduceIte]
  exact pgl2_of_ord_neK hL2.2.1 hR3.2.2.1 1 0 (by dsimp; omega)

set_option linter.unusedVariables false in
private theorem cHD3_Bp_gt2_M0_cond {K : Type u} [Field K] [CharZero K]
    (v₁ v₂ v₃ : ℤ) {c₁ c₂ s : K}
    (hc1 : c₁ ≠ 0) (hc2 : c₂ ≠ 0) (hs : s ≠ 0)
    (hv1 : v₁ = 2 * v₃ - 1)
    (hv2 : 0 ≤ v₂)
    (hv3 : v₃ ≤ -1)
    (hcmp : 2 * v₂ + v₃ + 2 < 0)
    (hv_nz1 : ((v₂ : K) - ((2 : K) * (v₃ : K)) + (1 : K)) ≠ 0)
    (hv_nz2 : (v₃ : K) ≠ 0)
    (hs_nz1 : (((9 : K) * s) - (2 : K)) ≠ 0) :
    XTCondQ (.XE (.TE 0)) 0 ((v₂) * 1 + (-v₂)) ⟨5, 0, [1]⟩ ⟨5, 0, [c₂ * ((((1 : K)) / (c₂)))]⟩ ∧
    XTCondQ (.XL) (match (.XE (.TE 0) : XTMode) with | .XL => 0 | .XR => (v₂) * 1 + (-v₂) | .XE _ => 0) ((v₃) * 1 + (-v₁ - 1))
      (xtAddJ (.XE (.TE 0)) ⟨5, 0, [1]⟩ ⟨5, 0, [c₂ * ((((1 : K)) / (c₂)))]⟩) ⟨5, 1, [s]⟩ ∧
    JPDivOK ⟨5, 0, [-((c₁) * ((((1 : K)) / (c₂))))]⟩ (xtAddJ (.XL) (xtAddJ (.XE (.TE 0)) ⟨5, 0, [1]⟩ ⟨5, 0, [c₂ * ((((1 : K)) / (c₂)))]⟩) ⟨5, 1, [s]⟩) ⟨4, 0, [(((-c₁)) / ((2 : K) * c₂))]⟩ ∧
    JPDivOK (jpMul ⟨5, 1, [s]⟩ ⟨4, 0, [(((-c₁)) / ((2 : K) * c₂))]⟩) ⟨5, 0, [(((1 : K)) / (c₂))]⟩ ⟨3, 1, [(((-c₁ * s)) / ((2 : K)))]⟩ := by
  try generalize h__d1 : ((v₂ : K) - ((2 : K) * (v₃ : K)) + (1 : K)) = d__1 at *
  try generalize h__d3 : (((9 : K) * s) - (2 : K)) = d__3 at *
  refine ⟨⟨by b1_om, by b1_om, by b1_om, by b1_zto, by b1_nz_goal (by norm_num : (2 : K) ≠ 0)⟩, (by b1_om),
    ⟨by b1_om, by b1_nz_goal (by norm_num : (2 : K) ≠ 0), by b1_om, by b1_om, by b1_eq⟩,
    ⟨by b1_om, by b1_nz_goal (div_ne_zero ((by norm_num : (1 : K) ≠ 0)) (hc2)), by b1_om, by b1_om, by b1_eq⟩⟩

set_option linter.unusedVariables false in
private theorem cHD3_Bp_gt2_M1_cond {K : Type u} [Field K] [CharZero K]
    (v₁ v₂ v₃ : ℤ) {c₁ c₂ s : K}
    (hc1 : c₁ ≠ 0) (hc2 : c₂ ≠ 0) (hs : s ≠ 0)
    (hv1 : v₁ = 2 * v₃ - 1)
    (hv2 : 0 ≤ v₂)
    (hv3 : v₃ ≤ -1)
    (hcmp : 2 * v₂ + v₃ + 2 < 0)
    (hv_nz1 : ((v₂ : K) - ((2 : K) * (v₃ : K)) + (1 : K)) ≠ 0)
    (hv_nz2 : (v₃ : K) ≠ 0)
    (hs_nz1 : (((9 : K) * s) - (2 : K)) ≠ 0) :
    XTCondQ (.XE (.TE 0)) 0 ((v₂) * 1 + (-v₂)) ⟨5, 0, [1]⟩ ⟨5, 0, [c₂ * ((((2 : K)) / (c₂)))]⟩ ∧
    XTCondQ (.XL) (match (.XE (.TE 0) : XTMode) with | .XL => 0 | .XR => (v₂) * 1 + (-v₂) | .XE _ => 0) ((v₃) * 1 + (-v₁ - 1))
      (xtAddJ (.XE (.TE 0)) ⟨5, 0, [1]⟩ ⟨5, 0, [c₂ * ((((2 : K)) / (c₂)))]⟩) ⟨5, 1, [(1 : K)]⟩ ∧
    JPDivOK ⟨5, 0, [-((c₁) * ((((2 : K)) / (c₂))))]⟩ (xtAddJ (.XL) (xtAddJ (.XE (.TE 0)) ⟨5, 0, [1]⟩ ⟨5, 0, [c₂ * ((((2 : K)) / (c₂)))]⟩) ⟨5, 1, [(1 : K)]⟩) ⟨4, 0, [(((-(2 : K) * c₁)) / ((3 : K) * c₂))]⟩ ∧
    JPDivOK (jpMul ⟨5, 1, [(1 : K)]⟩ ⟨4, 0, [(((-(2 : K) * c₁)) / ((3 : K) * c₂))]⟩) ⟨5, 0, [(((2 : K)) / (c₂))]⟩ ⟨4, 1, [(((-c₁)) / ((3 : K)))]⟩ := by
  try generalize h__d1 : ((v₂ : K) - ((2 : K) * (v₃ : K)) + (1 : K)) = d__1 at *
  try generalize h__d3 : (((9 : K) * s) - (2 : K)) = d__3 at *
  refine ⟨⟨by b1_om, by b1_om, by b1_om, by b1_zto, by b1_nz_goal (by norm_num : (3 : K) ≠ 0)⟩, (by b1_om),
    ⟨by b1_om, by b1_nz_goal (by norm_num : (3 : K) ≠ 0), by b1_om, by b1_om, by b1_eq⟩,
    ⟨by b1_om, by b1_nz_goal (div_ne_zero ((by norm_num : (2 : K) ≠ 0)) (hc2)), by b1_om, by b1_om, by b1_eq⟩⟩

set_option linter.unusedVariables false in
private theorem cHD3_Bp_gt2_M2_cond {K : Type u} [Field K] [CharZero K]
    (v₁ v₂ v₃ : ℤ) {c₁ c₂ s : K}
    (hc1 : c₁ ≠ 0) (hc2 : c₂ ≠ 0) (hs : s ≠ 0)
    (hv1 : v₁ = 2 * v₃ - 1)
    (hv2 : 0 ≤ v₂)
    (hv3 : v₃ ≤ -1)
    (hcmp : 2 * v₂ + v₃ + 2 < 0)
    (hv_nz1 : ((v₂ : K) - ((2 : K) * (v₃ : K)) + (1 : K)) ≠ 0)
    (hv_nz2 : (v₃ : K) ≠ 0)
    (hs_nz1 : (((9 : K) * s) - (2 : K)) ≠ 0) :
    XTCondQ (.XE (.TE 0)) 0 ((v₂) * 1 + (-v₂)) ⟨5, 0, [1]⟩ ⟨5, 0, [c₂ * ((((1 : K)) / (c₂)))]⟩ ∧
    XTCondQ (.XL) (match (.XE (.TE 0) : XTMode) with | .XL => 0 | .XR => (v₂) * 1 + (-v₂) | .XE _ => 0) ((v₃) * 1 + (-v₁ - 1))
      (xtAddJ (.XE (.TE 0)) ⟨5, 0, [1]⟩ ⟨5, 0, [c₂ * ((((1 : K)) / (c₂)))]⟩) ⟨5, 1, [(2 : K)]⟩ ∧
    JPDivOK ⟨5, 0, [-((c₁) * ((((1 : K)) / (c₂))))]⟩ (xtAddJ (.XL) (xtAddJ (.XE (.TE 0)) ⟨5, 0, [1]⟩ ⟨5, 0, [c₂ * ((((1 : K)) / (c₂)))]⟩) ⟨5, 1, [(2 : K)]⟩) ⟨4, 0, [(((-c₁)) / ((2 : K) * c₂))]⟩ ∧
    JPDivOK (jpMul ⟨5, 1, [(2 : K)]⟩ ⟨4, 0, [(((-c₁)) / ((2 : K) * c₂))]⟩) ⟨5, 0, [(((1 : K)) / (c₂))]⟩ ⟨4, 1, [(-c₁)]⟩ := by
  try generalize h__d1 : ((v₂ : K) - ((2 : K) * (v₃ : K)) + (1 : K)) = d__1 at *
  try generalize h__d3 : (((9 : K) * s) - (2 : K)) = d__3 at *
  refine ⟨⟨by b1_om, by b1_om, by b1_om, by b1_zto, by b1_nz_goal (by norm_num : (2 : K) ≠ 0)⟩, (by b1_om),
    ⟨by b1_om, by b1_nz_goal (by norm_num : (2 : K) ≠ 0), by b1_om, by b1_om, by b1_eq⟩,
    ⟨by b1_om, by b1_nz_goal (div_ne_zero ((by norm_num : (1 : K) ≠ 0)) (hc2)), by b1_om, by b1_om, by b1_eq⟩⟩

set_option linter.unusedVariables false in
private theorem cHD3_Bp_gt2_M3_cond {K : Type u} [Field K] [CharZero K]
    (v₁ v₂ v₃ : ℤ) {c₁ c₂ s : K}
    (hc1 : c₁ ≠ 0) (hc2 : c₂ ≠ 0) (hs : s ≠ 0)
    (hv1 : v₁ = 2 * v₃ - 1)
    (hv2 : 0 ≤ v₂)
    (hv3 : v₃ ≤ -1)
    (hcmp : 2 * v₂ + v₃ + 2 < 0)
    (hv_nz1 : ((v₂ : K) - ((2 : K) * (v₃ : K)) + (1 : K)) ≠ 0)
    (hv_nz2 : (v₃ : K) ≠ 0)
    (hs_nz1 : (((9 : K) * s) - (2 : K)) ≠ 0) :
    XTCondQ (.XE (.TE 0)) 0 ((v₂) * 1 + (-v₂)) ⟨5, 0, [1]⟩ ⟨5, 0, [c₂ * ((((3 : K)) / (c₂)))]⟩ ∧
    XTCondQ (.XL) (match (.XE (.TE 0) : XTMode) with | .XL => 0 | .XR => (v₂) * 1 + (-v₂) | .XE _ => 0) ((v₃) * 1 + (-v₁ - 1))
      (xtAddJ (.XE (.TE 0)) ⟨5, 0, [1]⟩ ⟨5, 0, [c₂ * ((((3 : K)) / (c₂)))]⟩) ⟨5, 1, [(1 : K)]⟩ ∧
    JPDivOK ⟨5, 0, [-((c₁) * ((((3 : K)) / (c₂))))]⟩ (xtAddJ (.XL) (xtAddJ (.XE (.TE 0)) ⟨5, 0, [1]⟩ ⟨5, 0, [c₂ * ((((3 : K)) / (c₂)))]⟩) ⟨5, 1, [(1 : K)]⟩) ⟨4, 0, [(((-(3 : K) * c₁)) / ((4 : K) * c₂))]⟩ ∧
    JPDivOK (jpMul ⟨5, 1, [(1 : K)]⟩ ⟨4, 0, [(((-(3 : K) * c₁)) / ((4 : K) * c₂))]⟩) ⟨5, 0, [(((3 : K)) / (c₂))]⟩ ⟨4, 1, [(((-c₁)) / ((4 : K)))]⟩ := by
  try generalize h__d1 : ((v₂ : K) - ((2 : K) * (v₃ : K)) + (1 : K)) = d__1 at *
  try generalize h__d3 : (((9 : K) * s) - (2 : K)) = d__3 at *
  refine ⟨⟨by b1_om, by b1_om, by b1_om, by b1_zto, by b1_nz_goal (by norm_num : (4 : K) ≠ 0)⟩, (by b1_om),
    ⟨by b1_om, by b1_nz_goal (by norm_num : (4 : K) ≠ 0), by b1_om, by b1_om, by b1_eq⟩,
    ⟨by b1_om, by b1_nz_goal (div_ne_zero ((by norm_num : (3 : K) ≠ 0)) (hc2)), by b1_om, by b1_om, by b1_eq⟩⟩

set_option linter.unusedVariables false in
private theorem cHD3_Bp_gt2_M4_cond {K : Type u} [Field K] [CharZero K]
    (v₁ v₂ v₃ : ℤ) {c₁ c₂ s : K}
    (hc1 : c₁ ≠ 0) (hc2 : c₂ ≠ 0) (hs : s ≠ 0)
    (hv1 : v₁ = 2 * v₃ - 1)
    (hv2 : 0 ≤ v₂)
    (hv3 : v₃ ≤ -1)
    (hcmp : 2 * v₂ + v₃ + 2 < 0)
    (hv_nz1 : ((v₂ : K) - ((2 : K) * (v₃ : K)) + (1 : K)) ≠ 0)
    (hv_nz2 : (v₃ : K) ≠ 0)
    (hs_nz1 : (((9 : K) * s) - (2 : K)) ≠ 0) :
    XTCondQ (.XE (.TE 0)) 0 ((v₂) * 1 + (-v₂)) ⟨5, 0, [1]⟩ ⟨5, 0, [c₂ * ((((1 : K)) / (c₂)))]⟩ ∧
    XTCondQ (.XL) (match (.XE (.TE 0) : XTMode) with | .XL => 0 | .XR => (v₂) * 1 + (-v₂) | .XE _ => 0) ((v₃) * 1 + (-v₁ - 1))
      (xtAddJ (.XE (.TE 0)) ⟨5, 0, [1]⟩ ⟨5, 0, [c₂ * ((((1 : K)) / (c₂)))]⟩) ⟨5, 1, [(3 : K)]⟩ ∧
    JPDivOK ⟨5, 0, [-((c₁) * ((((1 : K)) / (c₂))))]⟩ (xtAddJ (.XL) (xtAddJ (.XE (.TE 0)) ⟨5, 0, [1]⟩ ⟨5, 0, [c₂ * ((((1 : K)) / (c₂)))]⟩) ⟨5, 1, [(3 : K)]⟩) ⟨4, 0, [(((-c₁)) / ((2 : K) * c₂))]⟩ ∧
    JPDivOK (jpMul ⟨5, 1, [(3 : K)]⟩ ⟨4, 0, [(((-c₁)) / ((2 : K) * c₂))]⟩) ⟨5, 0, [(((1 : K)) / (c₂))]⟩ ⟨4, 1, [(((-(3 : K) * c₁)) / ((2 : K)))]⟩ := by
  try generalize h__d1 : ((v₂ : K) - ((2 : K) * (v₃ : K)) + (1 : K)) = d__1 at *
  try generalize h__d3 : (((9 : K) * s) - (2 : K)) = d__3 at *
  refine ⟨⟨by b1_om, by b1_om, by b1_om, by b1_zto, by b1_nz_goal (by norm_num : (2 : K) ≠ 0)⟩, (by b1_om),
    ⟨by b1_om, by b1_nz_goal (by norm_num : (2 : K) ≠ 0), by b1_om, by b1_om, by b1_eq⟩,
    ⟨by b1_om, by b1_nz_goal (div_ne_zero ((by norm_num : (1 : K) ≠ 0)) (hc2)), by b1_om, by b1_om, by b1_eq⟩⟩

set_option linter.unusedVariables false in
private theorem cHD3_Bp_gt2_M5_cond {K : Type u} [Field K] [CharZero K]
    (v₁ v₂ v₃ : ℤ) {c₁ c₂ s : K}
    (hc1 : c₁ ≠ 0) (hc2 : c₂ ≠ 0) (hs : s ≠ 0)
    (hv1 : v₁ = 2 * v₃ - 1)
    (hv2 : 0 ≤ v₂)
    (hv3 : v₃ ≤ -1)
    (hcmp : 2 * v₂ + v₃ + 2 < 0)
    (hv_nz1 : ((v₂ : K) - ((2 : K) * (v₃ : K)) + (1 : K)) ≠ 0)
    (hv_nz2 : (v₃ : K) ≠ 0)
    (hs_nz1 : (((9 : K) * s) - (2 : K)) ≠ 0) :
    XTCondQ (.XE (.TE 0)) 0 ((v₂) * 1 + (-v₂)) ⟨5, 0, [1]⟩ ⟨5, 0, [c₂ * ((((2 : K)) / (c₂)))]⟩ ∧
    XTCondQ (.XL) (match (.XE (.TE 0) : XTMode) with | .XL => 0 | .XR => (v₂) * 1 + (-v₂) | .XE _ => 0) ((v₃) * 1 + (-v₁ - 1))
      (xtAddJ (.XE (.TE 0)) ⟨5, 0, [1]⟩ ⟨5, 0, [c₂ * ((((2 : K)) / (c₂)))]⟩) ⟨5, 1, [(3 : K)]⟩ ∧
    JPDivOK ⟨5, 0, [-((c₁) * ((((2 : K)) / (c₂))))]⟩ (xtAddJ (.XL) (xtAddJ (.XE (.TE 0)) ⟨5, 0, [1]⟩ ⟨5, 0, [c₂ * ((((2 : K)) / (c₂)))]⟩) ⟨5, 1, [(3 : K)]⟩) ⟨4, 0, [(((-(2 : K) * c₁)) / ((3 : K) * c₂))]⟩ ∧
    JPDivOK (jpMul ⟨5, 1, [(3 : K)]⟩ ⟨4, 0, [(((-(2 : K) * c₁)) / ((3 : K) * c₂))]⟩) ⟨5, 0, [(((2 : K)) / (c₂))]⟩ ⟨4, 1, [(-c₁)]⟩ := by
  try generalize h__d1 : ((v₂ : K) - ((2 : K) * (v₃ : K)) + (1 : K)) = d__1 at *
  try generalize h__d3 : (((9 : K) * s) - (2 : K)) = d__3 at *
  refine ⟨⟨by b1_om, by b1_om, by b1_om, by b1_zto, by b1_nz_goal (by norm_num : (3 : K) ≠ 0)⟩, (by b1_om),
    ⟨by b1_om, by b1_nz_goal (by norm_num : (3 : K) ≠ 0), by b1_om, by b1_om, by b1_eq⟩,
    ⟨by b1_om, by b1_nz_goal (div_ne_zero ((by norm_num : (2 : K) ≠ 0)) (hc2)), by b1_om, by b1_om, by b1_eq⟩⟩

set_option linter.unusedVariables false in
set_option maxHeartbeats 2400000 in
private theorem cHD3_Bp_gt2_L0_cond {K : Type u} [Field K] [CharZero K]
    (v₁ v₂ v₃ : ℤ) {c₁ c₂ s : K}
    (hc1 : c₁ ≠ 0) (hc2 : c₂ ≠ 0) (hs : s ≠ 0)
    (hv1 : v₁ = 2 * v₃ - 1)
    (hv2 : 0 ≤ v₂)
    (hv3 : v₃ ≤ -1)
    (hcmp : 2 * v₂ + v₃ + 2 < 0)
    (hv_nz1 : ((v₂ : K) - ((2 : K) * (v₃ : K)) + (1 : K)) ≠ 0)
    (hv_nz2 : (v₃ : K) ≠ 0)
    (hs_nz1 : (((9 : K) * s) - (2 : K)) ≠ 0) :
    B1StepStgCond ⟨.XE (.TL), .XR, .XE (.TL), .XL, .XL, .XE (.TR), .XL, .XL, .XR, .XE (.TE 0), .XE (.TE 1), .XL, .XR, .XL, .XL, .XL⟩ (2 * v₃ - 1) (v₂) (v₃) (c₁) c₂
      ⟨(-v₁ - 1), 0, (-v₂), (v₁ - v₂)⟩ ⟨(-v₁ - 1), 0, (-v₂), (v₁ - v₂)⟩ ⟨(-v₁ - 1), 0, (-v₂), (v₁ - v₂)⟩
      ⟨⟨5, 1, [s]⟩, ⟨3, 1, [(((-c₁ * s)) / ((2 : K)))]⟩, ⟨5, 0, [(((1 : K)) / (c₂))]⟩, ⟨4, 0, [(((-c₁)) / ((2 : K) * c₂))]⟩⟩
      ⟨⟨5, 1, [(1 : K)]⟩, ⟨4, 1, [(((-c₁)) / ((3 : K)))]⟩, ⟨5, 0, [(((2 : K)) / (c₂))]⟩, ⟨4, 0, [(((-(2 : K) * c₁)) / ((3 : K) * c₂))]⟩⟩
      ⟨⟨5, 1, [(2 : K)]⟩, ⟨4, 1, [(-c₁)]⟩, ⟨5, 0, [(((1 : K)) / (c₂))]⟩, ⟨4, 0, [(((-c₁)) / ((2 : K) * c₂))]⟩⟩
      ⟨(-2 * v₁ + v₃ - 2), (-v₁ + v₃ - 1), (-v₁ - v₂ + v₃ - 1), (-v₂ + v₃ - 1)⟩ ⟨(-v₃), (v₁ + v₂ - v₃ + 2), (-2 * v₂ - 1), (v₁ - v₂)⟩ ⟨(-v₃), (v₁ - v₃ + 1), (-v₂), (v₁ - v₂)⟩
      ⟨⟨4, 1, [(((-c₁ * s)) / ((2 : K) * c₂))]⟩,
       ⟨4, 1, [(((-(2 : K) * c₁)) / ((3 : K) * c₂))]⟩,
       ⟨4, 1, [(((-c₁)) / (c₂))]⟩,
       ⟨3, 2, [s]⟩,
       ⟨3, 1, [(((2 : K)) / (c₂)), (((-(2 : K) * c₁ * s)) / (c₂))]⟩,
       ⟨4, 1, [(((-c₁ * s)) / (c₂ * c₂))]⟩,
       ⟨4, 0, [(((-c₁)) / ((2 : K) * c₂ * c₂)), (((c₁ * c₁ * s)) / ((2 : K) * c₂ * c₂))]⟩,
       ⟨4, 0, [(((c₁ * c₁)) / ((3 : K) * c₂ * c₂))]⟩,
       ⟨4, 3, [(((-c₁ * s)) / (c₂))]⟩,
       ⟨3, 1, [(((-c₁ * c₁ * c₁)) / ((3 : K) * c₂ * c₂ * c₂))]⟩,
       ⟨3, 2, [(((-c₁ * c₁ * c₁ * s)) / ((6 : K) * c₂ * c₂))]⟩,
       ⟨4, 3, [((((2 : K) * c₁ * c₁ * s)) / ((3 : K) * c₂))]⟩,
       ⟨4, 2, [(((-c₁ * c₁)) / ((3 : K) * c₂)), (((-c₁ * c₁ * c₁ * s)) / ((3 : K) * c₂))]⟩,
       ⟨4, 3, [(((-c₁ * c₁ * c₁ * s)) / ((3 : K) * c₂ * c₂ * c₂))]⟩,
       ⟨3, 2, [(((-c₁ * s)) / ((2 : K)))]⟩,
       ⟨3, 1, [(((-c₁)) / (c₂))]⟩,
       ⟨4, -1, [(((-c₂ * c₂)) / (c₁ * s)), (-c₂ * c₂)]⟩,
       ⟨4, 0, [(((-(2 : K) * c₁)) / ((3 : K)))]⟩,
       ⟨3, 0, [(1 : K), (-c₁ * s)]⟩,
       ⟨4, 0, [(1 : K), (c₁ * s)]⟩,
       ⟨4, 0, [(1 : K), (-c₁ * s)]⟩,
       ⟨3, 0, [c₁, (-(2 : K) * (v₃ : K) * c₁ * c₁ * s + c₁ * c₁ * s), ((2 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * s * s - (3 : K) * (v₃ : K) * c₁ * c₁ * c₁ * s * s + c₁ * c₁ * c₁ * s * s)]⟩,
       ⟨1, 0, [c₂]⟩,
       ⟨1, 0, [(1 : K)]⟩,
       ⟨4, 0, [c₁, ((2 : K) * (v₃ : K) * c₁ * c₁ * s - c₁ * c₁ * s), ((2 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * s * s - (3 : K) * (v₃ : K) * c₁ * c₁ * c₁ * s * s + c₁ * c₁ * c₁ * s * s), ((((4 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s * s * s - (12 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s * s * s + (11 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s * s * s - (3 : K) * c₁ * c₁ * c₁ * c₁ * s * s * s)) / ((3 : K)))]⟩,
       ⟨4, 0, [c₂, ((v₂ : K) * c₁ * c₂ * s), ((((v₂ : K) * (v₂ : K) * c₁ * c₁ * c₂ * s * s - (v₂ : K) * c₁ * c₁ * c₂ * s * s)) / ((2 : K))), ((((v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂ * s * s * s - (3 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂ * s * s * s + (2 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂ * s * s * s)) / ((6 : K)))]⟩,
       ⟨1, 0, [(1 : K)]⟩,
       ⟨4, 0, [c₁, (-(2 : K) * (v₃ : K) * c₁ * c₁ * s + c₁ * c₁ * s), ((2 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * s * s - (3 : K) * (v₃ : K) * c₁ * c₁ * c₁ * s * s + c₁ * c₁ * c₁ * s * s), (((-(4 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s * s * s + (12 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s * s * s - (11 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s * s * s + (3 : K) * c₁ * c₁ * c₁ * c₁ * s * s * s)) / ((3 : K)))]⟩,
       ⟨4, 0, [c₂, (-(v₂ : K) * c₁ * c₂ * s), ((((v₂ : K) * (v₂ : K) * c₁ * c₁ * c₂ * s * s - (v₂ : K) * c₁ * c₁ * c₂ * s * s)) / ((2 : K))), (((-(v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂ * s * s * s + (3 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂ * s * s * s - (2 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂ * s * s * s)) / ((6 : K)))]⟩,
       ⟨3, 0, [(1 : K), (-(v₃ : K) * c₁ * s), ((((v₃ : K) * (v₃ : K) * c₁ * c₁ * s * s - (v₃ : K) * c₁ * c₁ * s * s)) / ((2 : K)))]⟩,
       ⟨3, 1, [((((2 : K) * c₁)) / (c₂)), (((-(4 : K) * (v₃ : K) * c₁ * c₁ * s)) / (c₂)), ((((4 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * s * s - (2 : K) * (v₃ : K) * c₁ * c₁ * c₁ * s * s)) / (c₂))]⟩,
       ⟨1, 1, [(2 : K)]⟩,
       ⟨1, 2, [((((2 : K) * c₁)) / (c₂))]⟩,
       ⟨4, 1, [(((-c₁ * c₁ * s)) / (c₂ * c₂)), (((-(2 : K) * (v₃ : K) * c₁ * c₁ * c₁ * s * s + c₁ * c₁ * c₁ * s * s)) / (c₂ * c₂)), (((-(2 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s * s * s + (3 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s * s * s - c₁ * c₁ * c₁ * c₁ * s * s * s)) / (c₂ * c₂)), (((-(4 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s + (12 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s - (11 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s + (3 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s)) / ((3 : K) * c₂ * c₂))]⟩,
       ⟨4, 1, [(((-c₁ * s)) / (c₂)), (((-(v₂ : K) * c₁ * c₁ * s * s)) / (c₂)), (((-(v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * s * s * s + (v₂ : K) * c₁ * c₁ * c₁ * s * s * s)) / ((2 : K) * c₂)), (((-(v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s * s * s * s + (3 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s * s * s * s - (2 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s * s * s * s)) / ((6 : K) * c₂))]⟩,
       ⟨3, 0, [(((c₁ * c₁)) / ((3 : K) * c₂ * c₂)), (((-(v₃ : K) * c₁ * c₁ * c₁ * s)) / ((3 : K) * c₂ * c₂)), ((((v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s * s - (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s * s)) / ((6 : K) * c₂ * c₂))]⟩,
       ⟨4, 0, [(((-c₁ * c₁ * c₁)) / ((6 : K) * c₂ * c₂ * c₂)), ((((v₂ : K) * c₁ * c₁ * c₁ * c₁ * s + c₁ * c₁ * c₁ * c₁ * s)) / ((6 : K) * c₂ * c₂ * c₂)), (((-(v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s)) / ((12 : K) * c₂ * c₂ * c₂)), ((((v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s - (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s)) / ((36 : K) * c₂ * c₂ * c₂))]⟩,
       ⟨4, 0, [(((-c₁ * c₁)) / ((6 : K) * c₂ * c₂)), ((((v₃ : K) * c₁ * c₁ * c₁ * s)) / (c₂ * c₂)), (((-(2 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s * s + (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s * s)) / ((2 : K) * c₂ * c₂)), ((((2 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s - (3 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s + (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s)) / ((3 : K) * c₂ * c₂))]⟩,
       ⟨3, 2, [(((-(2 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s)) / ((3 : K) * c₂ * c₂ * c₂ * c₂)), ((((v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s - (4 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s + c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s)) / ((6 : K) * c₂ * c₂ * c₂ * c₂)), (((-(3 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s - (8 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s + (24 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s - (4 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s - (3 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s)) / ((18 : K) * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨3, 2, [(((c₁ * c₁ * c₁ * c₁ * c₁ * s)) / ((3 : K) * c₂ * c₂ * c₂ * c₂ * c₂)), ((((v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s)) / ((3 : K) * c₂ * c₂ * c₂ * c₂ * c₂)), ((((v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s - (5 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s + (2 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s)) / ((6 : K) * c₂ * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨3, 3, [((((4 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s)) / ((3 : K) * c₂ * c₂ * c₂ * c₂ * c₂)), (((-(v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s - (4 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s - c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s)) / ((3 : K) * c₂ * c₂ * c₂ * c₂ * c₂)), ((((6 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s + (3 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s + (8 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s - (36 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s + (10 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s + (3 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s)) / ((9 : K) * c₂ * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨3, 3, [((((2 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s)) / ((3 : K) * c₂ * c₂ * c₂ * c₂ * c₂)), (((-(v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s + (4 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s - c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s)) / ((6 : K) * c₂ * c₂ * c₂ * c₂ * c₂)), ((((3 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s + (8 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s - (24 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s + (4 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s + (3 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s)) / ((18 : K) * c₂ * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 2, [(((c₁ * c₁ * c₁ * c₁ * s)) / ((3 : K) * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 2, [(((c₁ * c₁ * c₁ * c₁ * s)) / ((3 : K) * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨3, 1, [(-(4 : K) * (v₃ : K) * c₁ * s), ((v₂ : K) * c₁ * c₁ * s * s + (8 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * s * s - (4 : K) * (v₃ : K) * c₁ * c₁ * s * s + c₁ * c₁ * s * s), (((-(9 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * s * s * s - (26 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * s * s * s + (42 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * s * s * s - (13 : K) * (v₃ : K) * c₁ * c₁ * c₁ * s * s * s)) / ((3 : K)))]⟩,
       ⟨3, 1, [(-(2 : K) * (v₃ : K) * c₁ * s), ((((v₂ : K) * c₁ * c₁ * s * s - (4 : K) * (v₃ : K) * c₁ * c₁ * s * s + c₁ * c₁ * s * s)) / ((2 : K))), (((-(3 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * s * s * s - (2 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * s * s * s + (6 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * s * s * s - (7 : K) * (v₃ : K) * c₁ * c₁ * c₁ * s * s * s)) / ((6 : K)))]⟩,
       ⟨1, 0, [(((-c₂)) / (c₁))]⟩,
       ⟨3, -1, [(((-(1 : K))) / ((4 : K) * c₁ * s * (v₃ : K))), (((-(v₂ : K) - (8 : K) * (v₃ : K) * (v₃ : K) + (4 : K) * (v₃ : K) - (1 : K))) / ((16 : K) * (v₃ : K) * (v₃ : K))), (((-(3 : K) * (v₂ : K) * (v₂ : K) * c₁ * s - (12 : K) * (v₂ : K) * (v₃ : K) * (v₃ : K) * c₁ * s + (24 : K) * (v₂ : K) * (v₃ : K) * c₁ * s - (6 : K) * (v₂ : K) * c₁ * s - (88 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * s + (24 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * s - (44 : K) * (v₃ : K) * (v₃ : K) * c₁ * s + (24 : K) * (v₃ : K) * c₁ * s - (3 : K) * c₁ * s)) / ((192 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K)))]⟩,
       ⟨3, -1, [(((-(1 : K))) / ((2 : K) * c₁ * s * (v₃ : K))), (((-(v₂ : K) + (4 : K) * (v₃ : K) - (1 : K))) / ((8 : K) * (v₃ : K) * (v₃ : K))), (((-(3 : K) * (v₂ : K) * (v₂ : K) * c₁ * s + (12 : K) * (v₂ : K) * (v₃ : K) * (v₃ : K) * c₁ * s + (24 : K) * (v₂ : K) * (v₃ : K) * c₁ * s - (6 : K) * (v₂ : K) * c₁ * s + (8 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * s - (24 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * s - (20 : K) * (v₃ : K) * (v₃ : K) * c₁ * s + (24 : K) * (v₃ : K) * c₁ * s - (3 : K) * c₁ * s)) / ((96 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K)))]⟩,
       ⟨1, 0, [(((-c₁)) / (c₂))]⟩,
       ⟨⟨3, 1, [(((-(1 : K))) / ((4 : K) * c₁ * (v₃ : K))), (((-(v₂ : K) * s - (8 : K) * (v₃ : K) * (v₃ : K) * s + (4 : K) * (v₃ : K) * s - s)) / ((16 : K) * (v₃ : K) * (v₃ : K))), (((-(3 : K) * (v₂ : K) * (v₂ : K) * c₁ * s * s - (12 : K) * (v₂ : K) * (v₃ : K) * (v₃ : K) * c₁ * s * s + (24 : K) * (v₂ : K) * (v₃ : K) * c₁ * s * s - (6 : K) * (v₂ : K) * c₁ * s * s - (88 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * s * s + (24 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * s * s - (44 : K) * (v₃ : K) * (v₃ : K) * c₁ * s * s + (24 : K) * (v₃ : K) * c₁ * s * s - (3 : K) * c₁ * s * s)) / ((192 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K)))]⟩, ⟨3, 1, [(((1 : K)) / ((4 : K) * (v₃ : K))), ((((v₂ : K) * c₁ * s - (4 : K) * (v₃ : K) * c₁ * s + c₁ * s)) / ((16 : K) * (v₃ : K) * (v₃ : K))), ((((3 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * s * s - (12 : K) * (v₂ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * s * s - (24 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * s * s + (6 : K) * (v₂ : K) * c₁ * c₁ * s * s - (8 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * s * s + (24 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * s * s + (20 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * s * s - (24 : K) * (v₃ : K) * c₁ * c₁ * s * s + (3 : K) * c₁ * c₁ * s * s)) / ((192 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K)))]⟩, ⟨3, 0, [(((-(1 : K))) / ((2 : K) * c₁ * c₂ * s * (v₃ : K))), (((-(v₂ : K) - (8 : K) * (v₃ : K) * (v₃ : K) + (8 : K) * (v₃ : K) - (1 : K))) / ((8 : K) * c₂ * (v₃ : K) * (v₃ : K))), (((-(3 : K) * (v₂ : K) * (v₂ : K) * c₁ * s - (12 : K) * (v₂ : K) * (v₃ : K) * (v₃ : K) * c₁ * s + (36 : K) * (v₂ : K) * (v₃ : K) * c₁ * s - (6 : K) * (v₂ : K) * c₁ * s - (88 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * s + (120 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * s - (92 : K) * (v₃ : K) * (v₃ : K) * c₁ * s + (36 : K) * (v₃ : K) * c₁ * s - (3 : K) * c₁ * s)) / ((96 : K) * c₂ * (v₃ : K) * (v₃ : K) * (v₃ : K)))]⟩, ⟨3, 0, [(((1 : K)) / ((2 : K) * c₂ * s * (v₃ : K))), ((((v₂ : K) * c₁ - (4 : K) * (v₃ : K) * c₁ + c₁)) / ((8 : K) * c₂ * (v₃ : K) * (v₃ : K))), ((((3 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * s - (12 : K) * (v₂ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * s - (24 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * s + (6 : K) * (v₂ : K) * c₁ * c₁ * s - (8 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * s + (24 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * s + (20 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * s - (24 : K) * (v₃ : K) * c₁ * c₁ * s + (3 : K) * c₁ * c₁ * s)) / ((96 : K) * c₂ * (v₃ : K) * (v₃ : K) * (v₃ : K)))]⟩⟩,
       ⟨⟨1, 1, [(-(4 : K) * (v₃ : K) * c₁ * s)]⟩, ⟨1, 0, [(-(4 : K) * (v₃ : K) * c₁ * c₂)]⟩, ⟨1, 1, [(((-c₁ * s)) / (c₂ * c₂))]⟩, ⟨1, 0, [(((-c₁)) / (c₂))]⟩⟩,
       ⟨⟨1, 1, [(-(2 : K) * (v₃ : K) * c₁ * s)]⟩, ⟨1, 1, [((((4 : K) * (v₃ : K) * c₁ * c₁ * s)) / ((3 : K)))]⟩, ⟨1, 0, [(((1 : K)) / ((2 : K) * c₂))]⟩, ⟨1, 0, [(((-c₁)) / ((3 : K) * c₂))]⟩⟩⟩ := by
  dsimp (config := { zeta := true, beta := true, iota := true, proj := true }) only [B1StepStgCond]
  try generalize h__d1 : ((v₂ : K) - ((2 : K) * (v₃ : K)) + (1 : K)) = d__1 at *
  try generalize h__d3 : (((9 : K) * s) - (2 : K)) = d__3 at *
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
      ⟨by b1_om, by b1_om, by b1_om, by b1_zto, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-2 : K) ≠ 0)) hv_nz2) hs) hs) hc1) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (3 : K) ≠ 0)) hc2) hc2) hc2) hc2))⟩, by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp⟩,
     ⟨⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-1 : K) ≠ 0)) hs) hc1) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (3 : K) ≠ 0)) hc2) hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-1 : K) ≠ 0)) hs) hc1) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (3 : K) ≠ 0)) hc2) hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-1 : K) ≠ 0)) hs) hc1) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (3 : K) ≠ 0)) hc2) hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-4 : K) ≠ 0)) hc1) hs) hv_nz2, by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-2 : K) ≠ 0)) hc1) hs) hv_nz2, by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero ((by norm_num : (-1 : K) ≠ 0)) hc2) (hc1)), by b1_om, by b1_om, by b1_eq⟩,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp⟩⟩

set_option linter.unusedVariables false in
set_option maxHeartbeats 2400000 in
private theorem cHD3_Bp_gt2_L1_cond {K : Type u} [Field K] [CharZero K]
    (v₁ v₂ v₃ : ℤ) {c₁ c₂ s : K}
    (hc1 : c₁ ≠ 0) (hc2 : c₂ ≠ 0) (hs : s ≠ 0)
    (hv1 : v₁ = 2 * v₃ - 1)
    (hv2 : 0 ≤ v₂)
    (hv3 : v₃ ≤ -1)
    (hcmp : 2 * v₂ + v₃ + 2 < 0)
    (hv_nz1 : ((v₂ : K) - ((2 : K) * (v₃ : K)) + (1 : K)) ≠ 0)
    (hv_nz2 : (v₃ : K) ≠ 0)
    (hs_nz1 : (((9 : K) * s) - (2 : K)) ≠ 0) :
    B1StepStgCond ⟨.XE (.TL), .XR, .XE (.TL), .XL, .XL, .XE (.TR), .XL, .XL, .XL, .XL, .XR, .XL, .XR, .XL, .XE (.TE 2), .XL⟩ (2 * v₃ - 1) (v₂) (v₃) (c₁) c₂
      ⟨(-2 * v₁ + v₃ - 2), (-v₁ + v₃ - 1), (-v₁ - v₂ + v₃ - 1), (-v₂ + v₃ - 1)⟩ ⟨(-v₁ - 1), 0, (-v₂), (v₁ - v₂)⟩ ⟨(-v₁ - 1), 0, (-v₂), (v₁ - v₂)⟩
      ⟨⟨3, 1, [(((-(1 : K))) / ((4 : K) * c₁ * (v₃ : K))), (((-(v₂ : K) * s - (8 : K) * (v₃ : K) * (v₃ : K) * s + (4 : K) * (v₃ : K) * s - s)) / ((16 : K) * (v₃ : K) * (v₃ : K))), (((-(3 : K) * (v₂ : K) * (v₂ : K) * c₁ * s * s - (12 : K) * (v₂ : K) * (v₃ : K) * (v₃ : K) * c₁ * s * s + (24 : K) * (v₂ : K) * (v₃ : K) * c₁ * s * s - (6 : K) * (v₂ : K) * c₁ * s * s - (88 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * s * s + (24 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * s * s - (44 : K) * (v₃ : K) * (v₃ : K) * c₁ * s * s + (24 : K) * (v₃ : K) * c₁ * s * s - (3 : K) * c₁ * s * s)) / ((192 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K)))]⟩, ⟨3, 1, [(((1 : K)) / ((4 : K) * (v₃ : K))), ((((v₂ : K) * c₁ * s - (4 : K) * (v₃ : K) * c₁ * s + c₁ * s)) / ((16 : K) * (v₃ : K) * (v₃ : K))), ((((3 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * s * s - (12 : K) * (v₂ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * s * s - (24 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * s * s + (6 : K) * (v₂ : K) * c₁ * c₁ * s * s - (8 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * s * s + (24 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * s * s + (20 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * s * s - (24 : K) * (v₃ : K) * c₁ * c₁ * s * s + (3 : K) * c₁ * c₁ * s * s)) / ((192 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K)))]⟩, ⟨3, 0, [(((-(1 : K))) / ((2 : K) * c₁ * c₂ * s * (v₃ : K))), (((-(v₂ : K) - (8 : K) * (v₃ : K) * (v₃ : K) + (8 : K) * (v₃ : K) - (1 : K))) / ((8 : K) * c₂ * (v₃ : K) * (v₃ : K))), (((-(3 : K) * (v₂ : K) * (v₂ : K) * c₁ * s - (12 : K) * (v₂ : K) * (v₃ : K) * (v₃ : K) * c₁ * s + (36 : K) * (v₂ : K) * (v₃ : K) * c₁ * s - (6 : K) * (v₂ : K) * c₁ * s - (88 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * s + (120 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * s - (92 : K) * (v₃ : K) * (v₃ : K) * c₁ * s + (36 : K) * (v₃ : K) * c₁ * s - (3 : K) * c₁ * s)) / ((96 : K) * c₂ * (v₃ : K) * (v₃ : K) * (v₃ : K)))]⟩, ⟨3, 0, [(((1 : K)) / ((2 : K) * c₂ * s * (v₃ : K))), ((((v₂ : K) * c₁ - (4 : K) * (v₃ : K) * c₁ + c₁)) / ((8 : K) * c₂ * (v₃ : K) * (v₃ : K))), ((((3 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * s - (12 : K) * (v₂ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * s - (24 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * s + (6 : K) * (v₂ : K) * c₁ * c₁ * s - (8 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * s + (24 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * s + (20 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * s - (24 : K) * (v₃ : K) * c₁ * c₁ * s + (3 : K) * c₁ * c₁ * s)) / ((96 : K) * c₂ * (v₃ : K) * (v₃ : K) * (v₃ : K)))]⟩⟩
      ⟨⟨5, 1, [(1 : K)]⟩, ⟨4, 1, [(((-c₁)) / ((4 : K)))]⟩, ⟨5, 0, [(((3 : K)) / (c₂))]⟩, ⟨4, 0, [(((-(3 : K) * c₁)) / ((4 : K) * c₂))]⟩⟩
      ⟨⟨5, 1, [(3 : K)]⟩, ⟨4, 1, [(((-(3 : K) * c₁)) / ((2 : K)))]⟩, ⟨5, 0, [(((1 : K)) / (c₂))]⟩, ⟨4, 0, [(((-c₁)) / ((2 : K) * c₂))]⟩⟩
      ⟨(-3 * v₁ + 2 * v₃ - 3), (-2 * v₁ + 2 * v₃ - 2), (-2 * v₁ - v₂ + 2 * v₃ - 2), (-v₁ - v₂ + 2 * v₃ - 2)⟩ ⟨(-v₃), (v₁ - v₃ + 1), (-v₁ - 2 * v₂ + v₃ - 2), (-2 * v₂ + v₃ - 2)⟩ ⟨(-v₃), (2 * v₁ - 2 * v₃ + 2), 1, (2 * v₁ - v₃ + 2)⟩
      ⟨⟨3, 1, [(((-(1 : K))) / ((8 : K) * c₁ * c₂ * s * (v₃ : K) * (v₃ : K))), (((-(v₂ : K) - (4 : K) * (v₃ : K) * (v₃ : K) + (4 : K) * (v₃ : K) - (1 : K))) / ((16 : K) * c₂ * (v₃ : K) * (v₃ : K) * (v₃ : K))), (((-(9 : K) * (v₂ : K) * (v₂ : K) * c₁ * s - (24 : K) * (v₂ : K) * (v₃ : K) * (v₃ : K) * c₁ * s + (72 : K) * (v₂ : K) * (v₃ : K) * c₁ * s - (18 : K) * (v₂ : K) * c₁ * s - (80 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * s + (96 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * s - (136 : K) * (v₃ : K) * (v₃ : K) * c₁ * s + (72 : K) * (v₃ : K) * c₁ * s - (9 : K) * c₁ * s)) / ((384 : K) * c₂ * (v₃ : K) * (v₃ : K) * (v₃ : K) * (v₃ : K)))]⟩,
       ⟨3, 1, [(((-(3 : K) * c₁)) / ((4 : K) * c₂))]⟩,
       ⟨3, 1, [(((-(3 : K) * c₁)) / ((2 : K) * c₂))]⟩,
       ⟨3, 2, [(((-(1 : K))) / ((4 : K) * c₁ * (v₃ : K))), (((-(v₂ : K) * s - (8 : K) * (v₃ : K) * (v₃ : K) * s + (4 : K) * (v₃ : K) * s - s)) / ((16 : K) * (v₃ : K) * (v₃ : K))), (((-(3 : K) * (v₂ : K) * (v₂ : K) * c₁ * s * s - (12 : K) * (v₂ : K) * (v₃ : K) * (v₃ : K) * c₁ * s * s + (24 : K) * (v₂ : K) * (v₃ : K) * c₁ * s * s - (6 : K) * (v₂ : K) * c₁ * s * s - (88 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * s * s + (24 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * s * s - (44 : K) * (v₃ : K) * (v₃ : K) * c₁ * s * s + (24 : K) * (v₃ : K) * c₁ * s * s - (3 : K) * c₁ * s * s)) / ((192 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K)))]⟩,
       ⟨3, 1, [(((-(3 : K))) / ((2 : K) * c₁ * c₂ * s * (v₃ : K))), (((-(3 : K) * (v₂ : K) - (24 : K) * (v₃ : K) * (v₃ : K) + (33 : K) * (v₃ : K) - (3 : K))) / ((8 : K) * c₂ * (v₃ : K) * (v₃ : K))), (((-(3 : K) * (v₂ : K) * (v₂ : K) * c₁ * s - (12 : K) * (v₂ : K) * (v₃ : K) * (v₃ : K) * c₁ * s + (45 : K) * (v₂ : K) * (v₃ : K) * c₁ * s - (6 : K) * (v₂ : K) * c₁ * s - (88 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * s + (192 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * s - (128 : K) * (v₃ : K) * (v₃ : K) * c₁ * s + (45 : K) * (v₃ : K) * c₁ * s - (3 : K) * c₁ * s)) / ((32 : K) * c₂ * (v₃ : K) * (v₃ : K) * (v₃ : K)))]⟩,
       ⟨3, 1, [(((3 : K)) / ((8 : K) * (v₃ : K) * c₂ * c₂)), ((((3 : K) * (v₂ : K) * c₁ * s + (24 : K) * (v₃ : K) * (v₃ : K) * c₁ * s - (12 : K) * (v₃ : K) * c₁ * s + (3 : K) * c₁ * s)) / ((32 : K) * c₂ * c₂ * (v₃ : K) * (v₃ : K))), ((((3 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * s * s + (12 : K) * (v₂ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * s * s - (24 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * s * s + (6 : K) * (v₂ : K) * c₁ * c₁ * s * s + (88 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * s * s - (24 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * s * s + (44 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * s * s - (24 : K) * (v₃ : K) * c₁ * c₁ * s * s + (3 : K) * c₁ * c₁ * s * s)) / ((128 : K) * c₂ * c₂ * (v₃ : K) * (v₃ : K) * (v₃ : K)))]⟩,
       ⟨3, 0, [(((1 : K)) / ((2 : K) * s * (v₃ : K) * c₂ * c₂)), ((((v₂ : K) * c₁ - (7 : K) * (v₃ : K) * c₁ + c₁)) / ((8 : K) * c₂ * c₂ * (v₃ : K) * (v₃ : K))), ((((3 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * s - (12 : K) * (v₂ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * s - (33 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * s + (6 : K) * (v₂ : K) * c₁ * c₁ * s - (8 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * s + (24 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * s + (56 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * s - (33 : K) * (v₃ : K) * c₁ * c₁ * s + (3 : K) * c₁ * c₁ * s)) / ((96 : K) * c₂ * c₂ * (v₃ : K) * (v₃ : K) * (v₃ : K)))]⟩,
       ⟨3, 0, [((((3 : K) * c₁ * c₁)) / ((8 : K) * c₂ * c₂))]⟩,
       ⟨3, 3, [(((-(3 : K))) / ((8 : K) * c₁ * c₂ * s * (v₃ : K) * (v₃ : K))), (((-(3 : K) * (v₂ : K) - (12 : K) * (v₃ : K) * (v₃ : K) + (12 : K) * (v₃ : K) - (3 : K))) / ((16 : K) * c₂ * (v₃ : K) * (v₃ : K) * (v₃ : K))), (((-(9 : K) * (v₂ : K) * (v₂ : K) * c₁ * s - (24 : K) * (v₂ : K) * (v₃ : K) * (v₃ : K) * c₁ * s + (72 : K) * (v₂ : K) * (v₃ : K) * c₁ * s - (18 : K) * (v₂ : K) * c₁ * s - (80 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * s + (96 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * s - (136 : K) * (v₃ : K) * (v₃ : K) * c₁ * s + (72 : K) * (v₃ : K) * c₁ * s - (9 : K) * c₁ * s)) / ((128 : K) * c₂ * (v₃ : K) * (v₃ : K) * (v₃ : K) * (v₃ : K)))]⟩,
       ⟨3, 1, [((((9 : K) * c₁ * c₁)) / ((16 : K) * s * (v₃ : K) * c₂ * c₂ * c₂)), ((((9 : K) * (v₂ : K) * c₁ * c₁ * c₁ - (36 : K) * (v₃ : K) * c₁ * c₁ * c₁ + (9 : K) * c₁ * c₁ * c₁)) / ((64 : K) * (v₃ : K) * (v₃ : K) * c₂ * c₂ * c₂)), ((((9 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s - (36 : K) * (v₂ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s - (72 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s + (18 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s - (24 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s + (72 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s + (60 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s - (72 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s + (9 : K) * c₁ * c₁ * c₁ * c₁ * s)) / ((256 : K) * c₂ * c₂ * c₂ * (v₃ : K) * (v₃ : K) * (v₃ : K)))]⟩,
       ⟨3, 2, [((((3 : K) * c₁ * c₁)) / ((32 : K) * (v₃ : K) * c₂ * c₂)), ((((3 : K) * (v₂ : K) * c₁ * c₁ * c₁ * s - (12 : K) * (v₃ : K) * c₁ * c₁ * c₁ * s + (3 : K) * c₁ * c₁ * c₁ * s)) / ((128 : K) * c₂ * c₂ * (v₃ : K) * (v₃ : K))), ((((3 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s * s - (12 : K) * (v₂ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s * s - (24 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s * s + (6 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s * s - (8 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s * s + (24 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s * s + (20 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s * s - (24 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s * s + (3 : K) * c₁ * c₁ * c₁ * c₁ * s * s)) / ((512 : K) * c₂ * c₂ * (v₃ : K) * (v₃ : K) * (v₃ : K)))]⟩,
       ⟨3, 3, [(((-(9 : K) * c₁)) / ((32 : K) * c₂ * (v₃ : K))), (((-(9 : K) * (v₂ : K) * c₁ * c₁ * s - (72 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * s + (36 : K) * (v₃ : K) * c₁ * c₁ * s - (9 : K) * c₁ * c₁ * s)) / ((128 : K) * c₂ * (v₃ : K) * (v₃ : K))), (((-(9 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * s * s - (36 : K) * (v₂ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * s * s + (72 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * s * s - (18 : K) * (v₂ : K) * c₁ * c₁ * c₁ * s * s - (264 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * s * s + (72 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * s * s - (132 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * s * s + (72 : K) * (v₃ : K) * c₁ * c₁ * c₁ * s * s - (9 : K) * c₁ * c₁ * c₁ * s * s)) / ((512 : K) * c₂ * (v₃ : K) * (v₃ : K) * (v₃ : K)))]⟩,
       ⟨3, 2, [((((3 : K) * c₁)) / ((8 : K) * c₂ * s * (v₃ : K))), ((((3 : K) * (v₂ : K) * c₁ * c₁ - (3 : K) * (v₃ : K) * c₁ * c₁ + (3 : K) * c₁ * c₁)) / ((32 : K) * c₂ * (v₃ : K) * (v₃ : K))), ((((3 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * s - (12 : K) * (v₂ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * s - (15 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * s + (6 : K) * (v₂ : K) * c₁ * c₁ * c₁ * s - (8 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * s + (24 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * s - (16 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * s - (15 : K) * (v₃ : K) * c₁ * c₁ * c₁ * s + (3 : K) * c₁ * c₁ * c₁ * s)) / ((128 : K) * c₂ * (v₃ : K) * (v₃ : K) * (v₃ : K)))]⟩,
       ⟨3, 3, [(((-(9 : K) * c₁)) / ((64 : K) * s * (v₃ : K) * (v₃ : K) * c₂ * c₂ * c₂)), (((-(9 : K) * (v₂ : K) * c₁ * c₁ - (36 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ + (36 : K) * (v₃ : K) * c₁ * c₁ - (9 : K) * c₁ * c₁)) / ((128 : K) * c₂ * c₂ * c₂ * (v₃ : K) * (v₃ : K) * (v₃ : K))), (((-(27 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * s - (72 : K) * (v₂ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * s + (216 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * s - (54 : K) * (v₂ : K) * c₁ * c₁ * c₁ * s - (240 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * s + (288 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * s - (408 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * s + (216 : K) * (v₃ : K) * c₁ * c₁ * c₁ * s - (27 : K) * c₁ * c₁ * c₁ * s)) / ((1024 : K) * c₂ * c₂ * c₂ * (v₃ : K) * (v₃ : K) * (v₃ : K) * (v₃ : K)))]⟩,
       ⟨3, 2, [(((1 : K)) / ((4 : K) * (v₃ : K))), ((((v₂ : K) * c₁ * s - (4 : K) * (v₃ : K) * c₁ * s + c₁ * s)) / ((16 : K) * (v₃ : K) * (v₃ : K))), ((((3 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * s * s - (12 : K) * (v₂ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * s * s - (24 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * s * s + (6 : K) * (v₂ : K) * c₁ * c₁ * s * s - (8 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * s * s + (24 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * s * s + (20 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * s * s - (24 : K) * (v₃ : K) * c₁ * c₁ * s * s + (3 : K) * c₁ * c₁ * s * s)) / ((192 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K)))]⟩,
       ⟨3, 1, [(((3 : K)) / ((2 : K) * c₂ * s * (v₃ : K))), ((((3 : K) * (v₂ : K) * c₁ - (12 : K) * (v₃ : K) * c₁ + (3 : K) * c₁)) / ((8 : K) * c₂ * (v₃ : K) * (v₃ : K))), ((((3 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * s - (12 : K) * (v₂ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * s - (24 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * s + (6 : K) * (v₂ : K) * c₁ * c₁ * s - (8 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * s + (24 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * s + (20 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * s - (24 : K) * (v₃ : K) * c₁ * c₁ * s + (3 : K) * c₁ * c₁ * s)) / ((32 : K) * c₂ * (v₃ : K) * (v₃ : K) * (v₃ : K)))]⟩,
       ⟨3, -1, [((((8 : K) * (v₃ : K) * c₂ * c₂)) / ((3 : K))), (((-(2 : K) * (v₂ : K) * c₁ * c₂ * c₂ * s - (16 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₂ * c₂ * s + (14 : K) * (v₃ : K) * c₁ * c₂ * c₂ * s - (2 : K) * c₁ * c₂ * c₂ * s)) / ((3 : K))), ((((36 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₂ * c₂ * s * s - (9 : K) * (v₂ : K) * c₁ * c₁ * c₂ * c₂ * s * s + (104 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₂ * c₂ * s * s - (240 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₂ * c₂ * s * s + (88 : K) * (v₃ : K) * c₁ * c₁ * c₂ * c₂ * s * s - (9 : K) * c₁ * c₁ * c₂ * c₂ * s * s)) / ((18 : K)))]⟩,
       ⟨3, 0, [((((3 : K) * (v₃ : K) * c₁ * c₁ * s)) / ((4 : K))), (((-(3 : K) * (v₂ : K) * c₁ * c₁ * c₁ * s * s + (12 : K) * (v₃ : K) * c₁ * c₁ * c₁ * s * s - (3 : K) * c₁ * c₁ * c₁ * s * s)) / ((16 : K))), ((((3 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s * s * s + (2 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s * s * s - (6 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s * s * s + (7 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s * s * s)) / ((16 : K)))]⟩,
       ⟨3, 0, [(1 : K), (((-(7 : K) * c₁ * s)) / ((4 : K)))]⟩,
       ⟨3, 0, [(1 : K), ((((3 : K) * c₁ * s)) / ((4 : K)))]⟩,
       ⟨3, 0, [(1 : K), (((-(3 : K) * c₁ * s)) / ((4 : K)))]⟩,
       ⟨3, 0, [c₁, (((-(14 : K) * (v₃ : K) * c₁ * c₁ * s + (7 : K) * c₁ * c₁ * s)) / ((4 : K))), ((((98 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * s * s - (147 : K) * (v₃ : K) * c₁ * c₁ * c₁ * s * s + (49 : K) * c₁ * c₁ * c₁ * s * s)) / ((16 : K)))]⟩,
       ⟨1, 0, [c₂]⟩,
       ⟨1, 0, [(1 : K)]⟩,
       ⟨1, 0, [c₁]⟩,
       ⟨1, 0, [c₂]⟩,
       ⟨3, 0, [(1 : K), ((((3 : K) * (v₃ : K) * c₁ * s)) / ((4 : K))), ((((9 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * s * s - (9 : K) * (v₃ : K) * c₁ * c₁ * s * s)) / ((32 : K)))]⟩,
       ⟨1, 0, [c₁]⟩,
       ⟨1, 0, [c₂]⟩,
       ⟨3, 0, [(1 : K), (((-(3 : K) * (v₃ : K) * c₁ * s)) / ((4 : K))), ((((9 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * s * s - (9 : K) * (v₃ : K) * c₁ * c₁ * s * s)) / ((32 : K)))]⟩,
       ⟨3, 1, [(((-(3 : K))) / ((2 : K) * c₂ * s * (v₃ : K))), (((-(3 : K) * (v₂ : K) * c₁ + (18 : K) * (v₃ : K) * (v₃ : K) * c₁ + (12 : K) * (v₃ : K) * c₁ - (3 : K) * c₁)) / ((8 : K) * c₂ * (v₃ : K) * (v₃ : K))), (((-(3 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * s + (30 : K) * (v₂ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * s + (24 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * s - (6 : K) * (v₂ : K) * c₁ * c₁ * s - (46 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * s + (3 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * s - (2 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * s + (24 : K) * (v₃ : K) * c₁ * c₁ * s - (3 : K) * c₁ * c₁ * s)) / ((32 : K) * c₂ * (v₃ : K) * (v₃ : K) * (v₃ : K)))]⟩,
       ⟨1, 1, [(((-(3 : K))) / ((2 : K) * c₁ * s * (v₃ : K)))]⟩,
       ⟨1, 2, [(((9 : K)) / ((4 : K) * c₁ * c₂ * s * s * (v₃ : K) * (v₃ : K)))]⟩,
       ⟨1, 1, [((((3 : K) * c₁)) / ((8 : K) * (v₃ : K) * c₂ * c₂))]⟩,
       ⟨3, 0, [(1 : K)]⟩,
       ⟨3, 0, [((((3 : K) * c₁ * c₁)) / ((8 : K) * c₂ * c₂)), (((-(9 : K) * (v₃ : K) * c₁ * c₁ * c₁ * s)) / ((32 : K) * c₂ * c₂)), ((((27 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s * s - (27 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s * s)) / ((256 : K) * c₂ * c₂))]⟩,
       ⟨1, 0, [((((3 : K) * c₁ * c₁)) / ((16 : K) * s * (v₃ : K) * c₂ * c₂ * c₂))]⟩,
       ⟨3, 0, [((((3 : K) * c₁ * c₁)) / ((8 : K) * c₂ * c₂))]⟩,
       ⟨1, 1, [((((9 : K) * c₁ * c₁ * c₁)) / ((64 : K) * (v₃ : K) * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 2, [((((27 : K) * c₁ * c₁ * c₁)) / ((128 : K) * s * (v₃ : K) * (v₃ : K) * c₂ * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 2, [((((27 : K) * c₁ * c₁ * c₁)) / ((128 : K) * s * (v₃ : K) * (v₃ : K) * c₂ * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 2, [((((27 : K) * c₁ * c₁ * c₁)) / ((128 : K) * s * (v₃ : K) * (v₃ : K) * c₂ * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 3, [((((297 : K) * c₁ * c₁ * c₁ * c₁ * s)) / ((256 : K) * c₂ * c₂ * c₂))]⟩,
       ⟨1, 3, [((((297 : K) * c₁ * c₁ * c₁ * c₁ * s)) / ((256 : K) * c₂ * c₂ * c₂))]⟩,
       ⟨1, 0, [(-(1 : K))]⟩,
       ⟨1, 0, [(-(1 : K))]⟩,
       ⟨1, 1, [(((-(11 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₂ * c₂ * s * s)) / ((2 : K)))]⟩,
       ⟨1, 0, [(-(1 : K))]⟩,
       ⟨1, 0, [(-(1 : K))]⟩,
       ⟨1, -1, [(((-(2 : K))) / ((11 : K) * c₁ * c₂ * c₂ * s * s * (v₃ : K) * (v₃ : K)))]⟩,
       ⟨⟨1, 2, [(((1 : K)) / ((4 : K) * c₁ * (v₃ : K)))]⟩, ⟨1, 2, [(((-(1 : K))) / ((4 : K) * (v₃ : K)))]⟩, ⟨1, 1, [(((3 : K)) / ((2 : K) * c₁ * c₂ * s * (v₃ : K)))]⟩, ⟨1, 1, [(((-(3 : K))) / ((2 : K) * c₂ * s * (v₃ : K)))]⟩⟩,
       ⟨⟨1, 0, [(-(1 : K))]⟩, ⟨1, -2, [(((16 : K)) / ((33 : K) * c₁ * (v₃ : K) * s * s))]⟩, ⟨1, 1, [(((3 : K)) / ((8 : K) * (v₃ : K) * c₂ * c₂))]⟩, ⟨1, -1, [(((-(2 : K))) / ((11 : K) * c₁ * c₂ * c₂ * s * s * (v₃ : K) * (v₃ : K)))]⟩⟩,
       ⟨⟨1, 0, [(-(1 : K))]⟩, ⟨1, 0, [(((-(3 : K) * (v₃ : K) * c₁ * c₁ * s)) / ((4 : K)))]⟩, ⟨1, 1, [(((-(11 : K) * (v₃ : K) * c₁ * s)) / ((4 : K)))]⟩, ⟨1, 1, [(((-(33 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * s * s)) / ((16 : K)))]⟩⟩⟩ := by
  dsimp (config := { zeta := true, beta := true, iota := true, proj := true }) only [B1StepStgCond]
  try generalize h__d1 : ((v₂ : K) - ((2 : K) * (v₃ : K)) + (1 : K)) = d__1 at *
  try generalize h__d3 : (((9 : K) * s) - (2 : K)) = d__3 at *
  refine ⟨⟨by omega, by omega, by omega, by omega, by omega, by omega,
      by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
      by omega, by omega, by omega, by omega⟩,
     ⟨by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero ((by norm_num : (-3 : K) ≠ 0)) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (2 : K) ≠ 0)) hc1) hc2) hs) hv_nz2))⟩, by b1_jp,
      (by b1_om), by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero ((by norm_num : (1 : K) ≠ 0)) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (2 : K) ≠ 0)) hs) hv_nz2) hc2) hc2))⟩, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero ((by norm_num : (3 : K) ≠ 0)) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (8 : K) ≠ 0)) hc2) hs) hv_nz2))⟩, by b1_jp,
      (by b1_om), by b1_jp⟩,
     ⟨⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero ((by norm_num : (-9 : K) ≠ 0)) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (64 : K) ≠ 0)) hs) hv_nz2) hv_nz2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero ((by norm_num : (-9 : K) ≠ 0)) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (64 : K) ≠ 0)) hs) hv_nz2) hv_nz2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero ((by norm_num : (-9 : K) ≠ 0)) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (64 : K) ≠ 0)) hs) hv_nz2) hv_nz2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero ((by norm_num : (-3 : K) ≠ 0)) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (8 : K) ≠ 0)) hc1) hc2) hs) hv_nz2) hv_nz2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero ((by norm_num : (-3 : K) ≠ 0)) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (8 : K) ≠ 0)) hc1) hc2) hs) hv_nz2) hv_nz2)), by b1_om, by b1_om, by b1_eq⟩,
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
      ⟨by b1_om, by b1_om, by b1_om, by b1_zto, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (297 : K) ≠ 0)) hs) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (256 : K) ≠ 0)) hc2) hc2) hc2))⟩, by b1_jp,
      (by b1_om), by b1_jp⟩,
     ⟨⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-27 : K) ≠ 0)) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (128 : K) ≠ 0)) hs) hv_nz2) hv_nz2) hc2) hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-27 : K) ≠ 0)) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (128 : K) ≠ 0)) hs) hv_nz2) hv_nz2) hc2) hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-27 : K) ≠ 0)) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (128 : K) ≠ 0)) hs) hv_nz2) hv_nz2) hc2) hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (by norm_num : (-1 : K) ≠ 0), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (by norm_num : (-1 : K) ≠ 0), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-11 : K) ≠ 0)) hc1) hc2) hc2) hs) hs) hv_nz2) hv_nz2) ((by norm_num : (2 : K) ≠ 0))), by b1_om, by b1_om, by b1_eq⟩,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp⟩⟩

set_option linter.unusedVariables false in
set_option maxHeartbeats 6000000 in
private theorem cHD3_Bp_gt2_L2_cond {K : Type u} [Field K] [CharZero K]
    (v₁ v₂ v₃ : ℤ) {c₁ c₂ s : K}
    (hc1 : c₁ ≠ 0) (hc2 : c₂ ≠ 0) (hs : s ≠ 0)
    (hv1 : v₁ = 2 * v₃ - 1)
    (hv2 : 0 ≤ v₂)
    (hv3 : v₃ ≤ -1)
    (hcmp : 2 * v₂ + v₃ + 2 < 0)
    (hv_nz1 : ((v₂ : K) - ((2 : K) * (v₃ : K)) + (1 : K)) ≠ 0)
    (hv_nz2 : (v₃ : K) ≠ 0)
    (hs_nz1 : (((9 : K) * s) - (2 : K)) ≠ 0) :
    B1StepStgCond ⟨.XE (.TL), .XR, .XE (.TL), .XL, .XL, .XE (.TR), .XL, .XR, .XR, .XR, .XR, .XL, .XR, .XL, .XR, .XL⟩ (2 * v₃ - 1) (v₂) (v₃) (c₁) c₂
      ⟨(-v₃), (v₁ + v₂ - v₃ + 2), (-2 * v₂ - 1), (v₁ - v₂)⟩ ⟨(-v₃), (v₁ - v₃ + 1), (-v₁ - 2 * v₂ + v₃ - 2), (-2 * v₂ + v₃ - 2)⟩ ⟨(-v₁ - 1), 0, (-v₂), (v₁ - v₂)⟩
      ⟨⟨1, 1, [(-(4 : K) * (v₃ : K) * c₁ * s)]⟩, ⟨1, 0, [(-(4 : K) * (v₃ : K) * c₁ * c₂)]⟩, ⟨1, 1, [(((-c₁ * s)) / (c₂ * c₂))]⟩, ⟨1, 0, [(((-c₁)) / (c₂))]⟩⟩
      ⟨⟨1, 0, [(-(1 : K))]⟩, ⟨1, -2, [(((16 : K)) / ((33 : K) * c₁ * (v₃ : K) * s * s))]⟩, ⟨1, 1, [(((3 : K)) / ((8 : K) * (v₃ : K) * c₂ * c₂))]⟩, ⟨1, -1, [(((-(2 : K))) / ((11 : K) * c₁ * c₂ * c₂ * s * s * (v₃ : K) * (v₃ : K)))]⟩⟩
      ⟨⟨5, 1, [(3 : K)]⟩, ⟨4, 1, [(-c₁)]⟩, ⟨5, 0, [(((2 : K)) / (c₂))]⟩, ⟨4, 0, [(((-(2 : K) * c₁)) / ((3 : K) * c₂))]⟩⟩
      ⟨(-v₁ - 1), 0, (-2 * v₁ - 2 * v₂ + 2 * v₃ - 3), (-v₁ - 2 * v₂ + 2 * v₃ - 3)⟩ ⟨(v₁ - 2 * v₃ + 1), (v₁ - v₃ + 1), (-3 * v₂ - 2), (-3 * v₂ + v₃ - 3)⟩ ⟨(v₁ + v₂ - 2 * v₃ + 2), (v₁ - v₃ + 1), (v₁ + v₂ - v₃ + 3), (v₁ + 1)⟩
      ⟨⟨1, 1, [((((4 : K) * (v₃ : K) * c₁ * c₁ * s)) / (c₂))]⟩,
       ⟨1, -1, [(((2 : K)) / ((11 : K) * c₁ * c₂ * c₂ * s * s * (v₃ : K) * (v₃ : K)))]⟩,
       ⟨1, 1, [(((-(2 : K) * c₁)) / (c₂))]⟩,
       ⟨1, 1, [((4 : K) * (v₃ : K) * c₁ * s)]⟩,
       ⟨1, 2, [(((-(3 : K) * c₁ * s)) / (c₂ * c₂))]⟩,
       ⟨1, 2, [(((c₁ * c₁ * s)) / (c₂ * c₂ * c₂))]⟩,
       ⟨1, 0, [(((-(2 : K) * c₁)) / (c₂ * c₂))]⟩,
       ⟨1, -1, [(((4 : K)) / ((33 : K) * s * s * (v₃ : K) * (v₃ : K) * c₂ * c₂ * c₂))]⟩,
       ⟨1, 2, [(((-(12 : K) * (v₃ : K) * c₁ * c₁ * s)) / (c₂))]⟩,
       ⟨1, 0, [(((-(4 : K) * c₁)) / ((11 : K) * s * s * (v₃ : K) * (v₃ : K) * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, -1, [((((16 : K) * c₁)) / ((33 : K) * (v₃ : K) * c₂ * c₂ * s * s))]⟩,
       ⟨1, 1, [((((8 : K) * c₁)) / ((11 : K) * s * (v₃ : K) * c₂ * c₂))]⟩,
       ⟨1, -1, [(((16 : K)) / ((11 : K) * c₂ * (v₃ : K) * s * s))]⟩,
       ⟨1, 1, [(((-(16 : K) * c₁ * c₁)) / ((11 : K) * s * (v₃ : K) * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 0, [((4 : K) * (v₃ : K) * c₁ * c₂)]⟩,
       ⟨1, 1, [(((-(3 : K) * c₁)) / (c₂))]⟩,
       ⟨1, -2, [(((c₂ * c₂ * c₂)) / (s * c₁ * c₁))]⟩,
       ⟨1, -1, [(((-(2 : K))) / ((33 : K) * c₁ * c₂ * s * s * (v₃ : K) * (v₃ : K)))]⟩,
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
       ⟨1, 1, [((4 : K) * (v₃ : K) * c₁ * s)]⟩,
       ⟨1, 2, [((((12 : K) * (v₃ : K) * c₁ * c₁ * s)) / (c₂))]⟩,
       ⟨1, 2, [(((c₁ * c₁ * c₁ * s)) / (c₂ * c₂ * c₂))]⟩,
       ⟨1, 2, [(((c₁ * c₁ * s)) / (c₂ * c₂))]⟩,
       ⟨1, -1, [(((4 : K)) / ((33 : K) * s * s * (v₃ : K) * (v₃ : K) * c₂ * c₂ * c₂))]⟩,
       ⟨1, -1, [(((-(8 : K) * c₁)) / ((33 : K) * s * s * (v₃ : K) * (v₃ : K) * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 0, [(((-(2 : K) * c₁ * c₁)) / (c₂ * c₂))]⟩,
       ⟨1, 2, [(((-(2 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s)) / (c₂ * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 2, [(((-(4 : K) * c₁ * c₁ * c₁ * c₁)) / ((11 : K) * s * (v₃ : K) * (v₃ : K) * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 4, [(((-(6 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s)) / (c₂ * c₂ * c₂ * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 3, [((((6 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s)) / (c₂ * c₂ * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 2, [((((6 : K) * c₁ * c₁ * c₁ * c₁ * s)) / (c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 2, [((((6 : K) * c₁ * c₁ * c₁ * c₁ * s)) / (c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 2, [(((-(33 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * s * s * s)) / ((2 : K)))]⟩,
       ⟨1, 1, [((((33 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₂ * s * s)) / ((2 : K)))]⟩,
       ⟨1, 0, [((((33 : K) * (v₃ : K) * (v₃ : K) * c₂ * c₂ * c₂ * s * s)) / ((2 : K)))]⟩,
       ⟨1, -2, [(((-(2 : K))) / ((33 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * s * s * s))]⟩,
       ⟨1, -1, [(((2 : K)) / ((33 : K) * c₂ * c₁ * c₁ * s * s * (v₃ : K) * (v₃ : K)))]⟩,
       ⟨1, 0, [(((2 : K)) / ((33 : K) * s * s * (v₃ : K) * (v₃ : K) * c₂ * c₂ * c₂))]⟩,
       ⟨⟨1, -1, [(((-(8 : K))) / ((33 : K) * (v₃ : K) * c₁ * c₁ * s * s))]⟩, ⟨1, -1, [(((8 : K)) / ((33 : K) * c₁ * (v₃ : K) * s * s))]⟩, ⟨1, 0, [(((2 : K)) / ((11 : K) * c₁ * c₁ * c₂ * c₂ * s * s * (v₃ : K) * (v₃ : K)))]⟩, ⟨1, 0, [(((-(2 : K))) / ((11 : K) * c₁ * c₂ * c₂ * s * s * (v₃ : K) * (v₃ : K)))]⟩⟩,
       ⟨⟨1, 2, [(((-(33 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * s * s * s)) / ((2 : K)))]⟩, ⟨1, 0, [(-c₁)]⟩, ⟨1, 2, [(((c₁ * c₁ * s)) / (c₂ * c₂ * c₂))]⟩, ⟨1, 0, [(((2 : K)) / ((33 : K) * s * s * (v₃ : K) * (v₃ : K) * c₂ * c₂ * c₂))]⟩⟩,
       ⟨⟨1, 1, [((((33 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₂ * s * s)) / ((2 : K)))]⟩, ⟨1, 0, [(-c₁)]⟩, ⟨1, 0, [(-(33 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₂ * s * s)]⟩, ⟨1, -1, [(2 : K)]⟩⟩⟩ := by
  dsimp (config := { zeta := true, beta := true, iota := true, proj := true }) only [B1StepStgCond]
  try generalize h__d1 : ((v₂ : K) - ((2 : K) * (v₃ : K)) + (1 : K)) = d__1 at *
  try generalize h__d3 : (((9 : K) * s) - (2 : K)) = d__3 at *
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
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero ((by norm_num : (16 : K) ≠ 0)) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (11 : K) ≠ 0)) hc2) hv_nz2) hs) hs))⟩, by b1_jp,
      (by b1_om), by b1_jp⟩,
     ⟨⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-16 : K) ≠ 0)) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (11 : K) ≠ 0)) hs) hv_nz2) hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-16 : K) ≠ 0)) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (11 : K) ≠ 0)) hs) hv_nz2) hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-16 : K) ≠ 0)) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (11 : K) ≠ 0)) hs) hv_nz2) hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-12 : K) ≠ 0)) hs) hv_nz2) hc1) hc1) (hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-12 : K) ≠ 0)) hs) hv_nz2) hc1) hc1) (hc2)), by b1_om, by b1_om, by b1_eq⟩,
      by b1_jp,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero ((by norm_num : (4 : K) ≠ 0)) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (33 : K) ≠ 0)) hs) hs) hv_nz2) hv_nz2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩⟩,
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
     ⟨⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (4 : K) ≠ 0)) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (11 : K) ≠ 0)) hs) hv_nz2) hv_nz2) hc2) hc2) hc2) hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (4 : K) ≠ 0)) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (11 : K) ≠ 0)) hs) hv_nz2) hv_nz2) hc2) hc2) hc2) hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (4 : K) ≠ 0)) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (11 : K) ≠ 0)) hs) hv_nz2) hv_nz2) hc2) hc2) hc2) hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-33 : K) ≠ 0)) hv_nz2) hv_nz2) hc1) hc1) hc1) hs) hs) hs) ((by norm_num : (2 : K) ≠ 0))), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (33 : K) ≠ 0)) hc2) hc1) hc1) hs) hs) hv_nz2) hv_nz2) ((by norm_num : (2 : K) ≠ 0))), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (33 : K) ≠ 0)) hs) hs) hv_nz2) hv_nz2) hc2) hc2) hc2) ((by norm_num : (2 : K) ≠ 0))), by b1_om, by b1_om, by b1_eq⟩,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp⟩⟩

set_option linter.unusedVariables false in
set_option maxHeartbeats 2400000 in
private theorem cHD3_Bp_gt2_L3_cond {K : Type u} [Field K] [CharZero K]
    (v₁ v₂ v₃ : ℤ) {c₁ c₂ s : K}
    (hc1 : c₁ ≠ 0) (hc2 : c₂ ≠ 0) (hs : s ≠ 0)
    (hv1 : v₁ = 2 * v₃ - 1)
    (hv2 : 0 ≤ v₂)
    (hv3 : v₃ ≤ -1)
    (hcmp : 2 * v₂ + v₃ + 2 < 0)
    (hv_nz1 : ((v₂ : K) - ((2 : K) * (v₃ : K)) + (1 : K)) ≠ 0)
    (hv_nz2 : (v₃ : K) ≠ 0)
    (hs_nz1 : (((9 : K) * s) - (2 : K)) ≠ 0) :
    B1StepStgCond ⟨.XE (.TL), .XR, .XE (.TL), .XL, .XL, .XE (.TR), .XL, .XL, .XR, .XE (.TE 0), .XL, .XL, .XL, .XE (.TE 0), .XL, .XE (.TE 0)⟩ (2 * v₃ - 1) (v₂) (v₃) (c₁) c₂
      ⟨(-v₃), (v₁ - v₃ + 1), (-v₂), (v₁ - v₂)⟩ ⟨(-v₃), (2 * v₁ - 2 * v₃ + 2), 1, (2 * v₁ - v₃ + 2)⟩ ⟨(v₁ + v₂ - 2 * v₃ + 2), (v₁ - v₃ + 1), (v₁ + v₂ - v₃ + 3), (v₁ + 1)⟩
      ⟨⟨1, 1, [(-(2 : K) * (v₃ : K) * c₁ * s)]⟩, ⟨1, 1, [((((4 : K) * (v₃ : K) * c₁ * c₁ * s)) / ((3 : K)))]⟩, ⟨1, 0, [(((1 : K)) / ((2 : K) * c₂))]⟩, ⟨1, 0, [(((-c₁)) / ((3 : K) * c₂))]⟩⟩
      ⟨⟨1, 0, [(-(1 : K))]⟩, ⟨1, 0, [(((-(3 : K) * (v₃ : K) * c₁ * c₁ * s)) / ((4 : K)))]⟩, ⟨1, 1, [(((-(11 : K) * (v₃ : K) * c₁ * s)) / ((4 : K)))]⟩, ⟨1, 1, [(((-(33 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * s * s)) / ((16 : K)))]⟩⟩
      ⟨⟨1, 1, [((((33 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₂ * s * s)) / ((2 : K)))]⟩, ⟨1, 0, [(-c₁)]⟩, ⟨1, 0, [(-(33 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₂ * s * s)]⟩, ⟨1, -1, [(2 : K)]⟩⟩
      ⟨(-v₁ - v₂ - 2), (-2 * v₂ - 2), (-v₂), (v₁ - 2 * v₂ - 1)⟩ ⟨(v₁ + v₂ - 2 * v₃ + 2), (v₁ - v₃ + 1), (v₁ - v₃ + 2), (v₁ - v₂)⟩ ⟨(v₁ + 2 * v₂ - 2 * v₃ + 3), (2 * v₁ + 2 * v₂ - 2 * v₃ + 4), (v₁ + v₂ - v₃ + 3), (2 * v₁ + v₂ - v₃ + 3)⟩
      ⟨⟨1, 1, [((((2 : K) * (v₃ : K) * c₁ * c₁ * s)) / ((3 : K) * c₂))]⟩,
       ⟨1, 1, [((((33 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * s * s)) / ((16 : K)))]⟩,
       ⟨1, 0, [((33 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₂ * s * s)]⟩,
       ⟨1, 1, [((2 : K) * (v₃ : K) * c₁ * s)]⟩,
       ⟨1, 1, [((((33 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * s * s)) / ((4 : K)))]⟩,
       ⟨1, 1, [((11 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * s * s)]⟩,
       ⟨1, 0, [((11 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * s * s)]⟩,
       ⟨1, 0, [(((-(33 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * s * s)) / ((8 : K)))]⟩,
       ⟨1, 2, [(-(11 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s * s * s)]⟩,
       ⟨1, 1, [((((363 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s)) / ((16 : K)))]⟩,
       ⟨1, 1, [((((11 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s)) / ((2 : K)))]⟩,
       ⟨1, 2, [((((33 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s)) / ((8 : K)))]⟩,
       ⟨1, 1, [(((-(33 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s)) / ((8 : K)))]⟩,
       ⟨1, 2, [((((363 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s * s)) / ((8 : K)))]⟩,
       ⟨1, 1, [(((-(4 : K) * (v₃ : K) * c₁ * c₁ * s)) / ((3 : K)))]⟩,
       ⟨1, 1, [(((-(11 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * s * s)) / ((2 : K)))]⟩,
       ⟨1, -1, [(((1 : K)) / ((11 : K) * c₁ * c₁ * s * s * (v₃ : K) * (v₃ : K)))]⟩,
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
       ⟨1, 1, [((((33 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * s * s)) / ((4 : K)))]⟩,
       ⟨1, 1, [((((33 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₂ * s * s)) / ((4 : K)))]⟩,
       ⟨1, 2, [((((363 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ * s * s * s * s)) / ((8 : K)))]⟩,
       ⟨1, 1, [((11 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * s * s)]⟩,
       ⟨1, 1, [((11 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₂ * s * s)]⟩,
       ⟨1, 0, [(((-(33 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * s * s)) / ((8 : K)))]⟩,
       ⟨1, 0, [(((-(363 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ * s * s * s * s)) / ((8 : K)))]⟩,
       ⟨1, 0, [((((55 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * s * s)) / ((8 : K)))]⟩,
       ⟨1, 1, [((((3993 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ * c₂ * s * s * s * s * s * s)) / ((8 : K)))]⟩,
       ⟨1, 2, [((((3993 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s * s * s)) / ((16 : K)))]⟩,
       ⟨1, 3, [((((131769 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ * s * s * s * s * s * s * s * s)) / ((64 : K)))]⟩,
       ⟨1, 2, [(((-(43923 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ * c₂ * s * s * s * s * s * s * s * s)) / ((64 : K)))]⟩,
       ⟨1, 2, [((((3993 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ * s * s * s * s * s * s)) / ((16 : K)))]⟩,
       ⟨1, 2, [((((3993 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ * s * s * s * s * s * s)) / ((64 : K)))]⟩,
       ⟨1, 1, [(((-(33 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₂ * s * s)) / ((4 : K)))]⟩,
       ⟨1, 0, [((((11 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₂ * c₂ * s * s)) / ((4 : K)))]⟩,
       ⟨1, 0, [(((-c₂)) / ((4 : K) * c₁))]⟩,
       ⟨1, -1, [(((-(4 : K))) / ((33 : K) * c₂ * c₁ * c₁ * s * s * (v₃ : K) * (v₃ : K)))]⟩,
       ⟨1, 0, [(((4 : K)) / ((11 : K) * c₁ * c₂ * c₂ * s * s * (v₃ : K) * (v₃ : K)))]⟩,
       ⟨1, 0, [(((-(4 : K) * c₁)) / (c₂))]⟩,
       ⟨⟨1, 0, [(((-(8 : K))) / ((33 : K) * c₁ * c₂ * s * (v₃ : K)))]⟩, ⟨1, 1, [(((-(16 : K) * c₁)) / ((33 : K) * s * (v₃ : K) * c₂ * c₂))]⟩, ⟨1, 0, [(((-(1 : K))) / (c₂))]⟩, ⟨1, 1, [(((-(2 : K) * c₁ * c₁)) / (c₂ * c₂))]⟩⟩,
       ⟨⟨1, 1, [(((-(33 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₂ * s * s)) / ((4 : K)))]⟩, ⟨1, 0, [((3 : K) * c₁)]⟩, ⟨1, 1, [((11 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * s * s)]⟩, ⟨1, 0, [(((-(4 : K) * c₁)) / (c₂))]⟩⟩,
       ⟨⟨1, 0, [((((11 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₂ * c₂ * s * s)) / ((4 : K)))]⟩, ⟨1, 0, [(((-(33 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₂ * c₂ * s * s)) / ((32 : K)))]⟩, ⟨1, 0, [(((-(11 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₂ * s * s)) / ((4 : K)))]⟩, ⟨1, 0, [((((33 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₂ * s * s)) / ((32 : K)))]⟩⟩⟩ := by
  dsimp (config := { zeta := true, beta := true, iota := true, proj := true }) only [B1StepStgCond]
  try generalize h__d1 : ((v₂ : K) - ((2 : K) * (v₃ : K)) + (1 : K)) = d__1 at *
  try generalize h__d3 : (((9 : K) * s) - (2 : K)) = d__3 at *
  refine ⟨⟨by omega, by omega, by omega, by omega, by omega, by omega,
      by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
      by omega, by omega, by omega, by omega⟩,
     ⟨by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (33 : K) ≠ 0)) hc1) hc1) hs) hs) hv_nz2) hv_nz2) ((by norm_num : (4 : K) ≠ 0)))⟩, by b1_jp,
      (by b1_om), by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (11 : K) ≠ 0)) hc1) hc1) hs) hs) hv_nz2) hv_nz2⟩, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-33 : K) ≠ 0)) hs) hs) hs) hv_nz2) hv_nz2) hv_nz2) hc1) hc1) hc1) hc1) hc1) ((by norm_num : (8 : K) ≠ 0)))⟩, by b1_jp,
      (by b1_om), by b1_jp⟩,
     ⟨⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (363 : K) ≠ 0)) hs) hs) hs) hs) hs) hv_nz2) hv_nz2) hv_nz2) hv_nz2) hv_nz2) hc1) hc1) hc1) hc1) hc1) hc1) hc1) ((by norm_num : (8 : K) ≠ 0))), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (363 : K) ≠ 0)) hs) hs) hs) hs) hs) hv_nz2) hv_nz2) hv_nz2) hv_nz2) hv_nz2) hc1) hc1) hc1) hc1) hc1) hc1) hc1) ((by norm_num : (8 : K) ≠ 0))), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (363 : K) ≠ 0)) hs) hs) hs) hs) hs) hv_nz2) hv_nz2) hv_nz2) hv_nz2) hv_nz2) hc1) hc1) hc1) hc1) hc1) hc1) hc1) ((by norm_num : (8 : K) ≠ 0))), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-11 : K) ≠ 0)) hs) hs) hs) hv_nz2) hv_nz2) hv_nz2) hc1) hc1) hc1) hc1, by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-11 : K) ≠ 0)) hs) hs) hs) hv_nz2) hv_nz2) hv_nz2) hc1) hc1) hc1) hc1, by b1_om, by b1_om, by b1_eq⟩,
      by b1_jp,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-33 : K) ≠ 0)) hs) hs) hv_nz2) hv_nz2) hc1) hc1) hc1) ((by norm_num : (8 : K) ≠ 0))), by b1_om, by b1_om, by b1_eq⟩⟩,
     ⟨by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev⟩,
     ⟨by b1_jp, (by b1_om), by b1_jp, by b1_jp,
      by b1_jp, (by b1_om), by b1_jp,
      by b1_jp, by b1_jp, ⟨by b1_om, by b1_om, by b1_om, by b1_zto, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (55 : K) ≠ 0)) hs) hs) hv_nz2) hv_nz2) hc1) hc1) hc1) ((by norm_num : (8 : K) ≠ 0)))⟩, by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_zto, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-43923 : K) ≠ 0)) hc2) hc2) hs) hs) hs) hs) hs) hs) hs) hs) hv_nz2) hv_nz2) hv_nz2) hv_nz2) hv_nz2) hv_nz2) hv_nz2) hv_nz2) hc1) hc1) hc1) hc1) hc1) hc1) hc1) hc1) hc1) hc1) ((by norm_num : (64 : K) ≠ 0)))⟩, by b1_jp,
      (by b1_om), by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_zto, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (3993 : K) ≠ 0)) hc2) hs) hs) hs) hs) hs) hs) hv_nz2) hv_nz2) hv_nz2) hv_nz2) hv_nz2) hv_nz2) hc1) hc1) hc1) hc1) hc1) hc1) hc1) hc1) ((by norm_num : (64 : K) ≠ 0)))⟩, by b1_jp⟩,
     ⟨⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-3993 : K) ≠ 0)) hs) hs) hs) hs) hs) hs) hv_nz2) hv_nz2) hv_nz2) hv_nz2) hv_nz2) hv_nz2) hc1) hc1) hc1) hc1) hc1) hc1) hc1) hc1) hc1) ((by norm_num : (16 : K) ≠ 0))), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-3993 : K) ≠ 0)) hs) hs) hs) hs) hs) hs) hv_nz2) hv_nz2) hv_nz2) hv_nz2) hv_nz2) hv_nz2) hc1) hc1) hc1) hc1) hc1) hc1) hc1) hc1) hc1) ((by norm_num : (16 : K) ≠ 0))), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-3993 : K) ≠ 0)) hs) hs) hs) hs) hs) hs) hv_nz2) hv_nz2) hv_nz2) hv_nz2) hv_nz2) hv_nz2) hc1) hc1) hc1) hc1) hc1) hc1) hc1) hc1) hc1) ((by norm_num : (16 : K) ≠ 0))), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-33 : K) ≠ 0)) hc2) hc1) hc1) hs) hs) hv_nz2) hv_nz2) ((by norm_num : (4 : K) ≠ 0))), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (11 : K) ≠ 0)) hc1) hc2) hc2) hs) hs) hv_nz2) hv_nz2) ((by norm_num : (4 : K) ≠ 0))), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero ((by norm_num : (-1 : K) ≠ 0)) hc2) (mul_ne_zero ((by norm_num : (4 : K) ≠ 0)) hc1)), by b1_om, by b1_om, by b1_eq⟩,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp⟩⟩

set_option linter.unusedVariables false in
set_option maxHeartbeats 2400000 in
private theorem cHD3_Bp_gt2_R0_cond {K : Type u} [Field K] [CharZero K]
    (v₁ v₂ v₃ : ℤ) {c₁ c₂ s : K}
    (hc1 : c₁ ≠ 0) (hc2 : c₂ ≠ 0) (hs : s ≠ 0)
    (hv1 : v₁ = 2 * v₃ - 1)
    (hv2 : 0 ≤ v₂)
    (hv3 : v₃ ≤ -1)
    (hcmp : 2 * v₂ + v₃ + 2 < 0)
    (hv_nz1 : ((v₂ : K) - ((2 : K) * (v₃ : K)) + (1 : K)) ≠ 0)
    (hv_nz2 : (v₃ : K) ≠ 0)
    (hs_nz1 : (((9 : K) * s) - (2 : K)) ≠ 0) :
    B1StepStgCond ⟨.XE (.TL), .XR, .XE (.TL), .XL, .XL, .XE (.TR), .XL, .XL, .XR, .XE (.TE 0), .XE (.TE 0), .XL, .XR, .XL, .XL, .XL⟩ (2 * v₃ - 1) (v₂) (v₃) (c₁) c₂
      ⟨(-v₁ - 1), 0, (-v₂), (v₁ - v₂)⟩ ⟨(-v₁ - 1), 0, (-v₂), (v₁ - v₂)⟩ ⟨(-v₁ - 1), 0, (-v₂), (v₁ - v₂)⟩
      ⟨⟨5, 1, [(2 : K)]⟩, ⟨4, 1, [(-c₁)]⟩, ⟨5, 0, [(((1 : K)) / (c₂))]⟩, ⟨4, 0, [(((-c₁)) / ((2 : K) * c₂))]⟩⟩
      ⟨⟨5, 1, [(3 : K)]⟩, ⟨4, 1, [(((-(3 : K) * c₁)) / ((2 : K)))]⟩, ⟨5, 0, [(((1 : K)) / (c₂))]⟩, ⟨4, 0, [(((-c₁)) / ((2 : K) * c₂))]⟩⟩
      ⟨⟨5, 1, [(3 : K)]⟩, ⟨4, 1, [(-c₁)]⟩, ⟨5, 0, [(((2 : K)) / (c₂))]⟩, ⟨4, 0, [(((-(2 : K) * c₁)) / ((3 : K) * c₂))]⟩⟩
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
       ⟨4, 0, [c₁, (((-(4 : K) * (v₃ : K) * c₁ * c₁ + (2 : K) * c₁ * c₁)) / ((3 : K))), ((((8 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ - (12 : K) * (v₃ : K) * c₁ * c₁ * c₁ + (4 : K) * c₁ * c₁ * c₁)) / ((9 : K))), (((-(32 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ + (96 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ - (88 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ + (24 : K) * c₁ * c₁ * c₁ * c₁)) / ((81 : K)))]⟩,
       ⟨1, 0, [c₂]⟩,
       ⟨1, 0, [(1 : K)]⟩,
       ⟨4, 0, [c₁, ((((4 : K) * (v₃ : K) * c₁ * c₁ - (2 : K) * c₁ * c₁)) / ((3 : K))), ((((8 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ - (12 : K) * (v₃ : K) * c₁ * c₁ * c₁ + (4 : K) * c₁ * c₁ * c₁)) / ((9 : K))), ((((32 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ - (96 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ + (88 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ - (24 : K) * c₁ * c₁ * c₁ * c₁)) / ((81 : K)))]⟩,
       ⟨4, 0, [c₂, ((((2 : K) * (v₂ : K) * c₁ * c₂)) / ((3 : K))), ((((2 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₂ - (2 : K) * (v₂ : K) * c₁ * c₁ * c₂)) / ((9 : K))), ((((4 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂ - (12 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂ + (8 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂)) / ((81 : K)))]⟩,
       ⟨1, 0, [(1 : K)]⟩,
       ⟨4, 0, [c₁, (((-(4 : K) * (v₃ : K) * c₁ * c₁ + (2 : K) * c₁ * c₁)) / ((3 : K))), ((((8 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ - (12 : K) * (v₃ : K) * c₁ * c₁ * c₁ + (4 : K) * c₁ * c₁ * c₁)) / ((9 : K))), (((-(32 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ + (96 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ - (88 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ + (24 : K) * c₁ * c₁ * c₁ * c₁)) / ((81 : K)))]⟩,
       ⟨4, 0, [c₂, (((-(2 : K) * (v₂ : K) * c₁ * c₂)) / ((3 : K))), ((((2 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₂ - (2 : K) * (v₂ : K) * c₁ * c₁ * c₂)) / ((9 : K))), (((-(4 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂ + (12 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂ - (8 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂)) / ((81 : K)))]⟩,
       ⟨4, 0, [(1 : K), (((-(2 : K) * (v₃ : K) * c₁)) / ((3 : K))), ((((2 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ - (2 : K) * (v₃ : K) * c₁ * c₁)) / ((9 : K))), (((-(4 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ + (12 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ - (8 : K) * (v₃ : K) * c₁ * c₁ * c₁)) / ((81 : K)))]⟩,
       ⟨4, 1, [((((3 : K) * c₁)) / (c₂)), (((-(4 : K) * (v₃ : K) * c₁ * c₁)) / (c₂)), ((((8 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ - (4 : K) * (v₃ : K) * c₁ * c₁ * c₁)) / ((3 : K) * c₂)), (((-(32 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ + (48 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ - (16 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁)) / ((27 : K) * c₂))]⟩,
       ⟨1, 1, [(3 : K)]⟩,
       ⟨1, 2, [((((9 : K) * c₁)) / ((2 : K) * c₂))]⟩,
       ⟨4, 1, [(((-(4 : K) * c₁ * c₁)) / ((3 : K) * c₂ * c₂)), (((-(16 : K) * (v₃ : K) * c₁ * c₁ * c₁ + (8 : K) * c₁ * c₁ * c₁)) / ((9 : K) * c₂ * c₂)), (((-(32 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ + (48 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ - (16 : K) * c₁ * c₁ * c₁ * c₁)) / ((27 : K) * c₂ * c₂)), (((-(128 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (384 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (352 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (96 : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / ((243 : K) * c₂ * c₂))]⟩,
       ⟨4, 1, [(((-(4 : K) * c₁)) / ((3 : K) * c₂)), (((-(8 : K) * (v₂ : K) * c₁ * c₁)) / ((9 : K) * c₂)), (((-(8 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ + (8 : K) * (v₂ : K) * c₁ * c₁ * c₁)) / ((27 : K) * c₂)), (((-(16 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (48 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (32 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁)) / ((243 : K) * c₂))]⟩,
       ⟨4, 0, [(((c₁ * c₁)) / ((3 : K) * c₂ * c₂)), (((-(2 : K) * (v₃ : K) * c₁ * c₁ * c₁)) / ((9 : K) * c₂ * c₂)), ((((2 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ - (2 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁)) / ((27 : K) * c₂ * c₂)), (((-(4 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (12 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (8 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / ((243 : K) * c₂ * c₂))]⟩,
       ⟨4, 0, [(((-c₁ * c₁ * c₁)) / ((3 : K) * c₂ * c₂ * c₂)), ((((2 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (2 : K) * c₁ * c₁ * c₁ * c₁)) / ((9 : K) * c₂ * c₂ * c₂)), (((-(2 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (2 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / ((27 : K) * c₂ * c₂ * c₂)), ((((4 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (4 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / ((243 : K) * c₂ * c₂ * c₂))]⟩,
       ⟨4, 0, [(((-(2 : K) * c₁ * c₁)) / ((3 : K) * c₂ * c₂)), ((((4 : K) * (v₃ : K) * c₁ * c₁ * c₁)) / ((3 : K) * c₂ * c₂)), (((-(8 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ + (4 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁)) / ((9 : K) * c₂ * c₂)), ((((32 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (48 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (16 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / ((81 : K) * c₂ * c₂))]⟩,
       ⟨4, 1, [((((4 : K) * c₁ * c₁ * c₁ * c₁)) / ((9 : K) * c₂ * c₂ * c₂ * c₂)), (((-(16 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (8 : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / ((27 : K) * c₂ * c₂ * c₂ * c₂)), ((((16 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (32 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (48 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (32 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / ((81 : K) * c₂ * c₂ * c₂ * c₂)), (((-(96 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (128 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (384 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (224 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (192 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / ((729 : K) * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨4, 2, [((((2 : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / ((3 : K) * c₂ * c₂ * c₂ * c₂ * c₂)), ((((4 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (4 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / ((9 : K) * c₂ * c₂ * c₂ * c₂ * c₂)), ((((4 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (20 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (8 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / ((27 : K) * c₂ * c₂ * c₂ * c₂ * c₂)), ((((8 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (96 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (136 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (48 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / ((243 : K) * c₂ * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨4, 2, [(((-(4 : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / ((3 : K) * c₂ * c₂ * c₂ * c₂ * c₂)), ((((32 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (8 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / ((9 : K) * c₂ * c₂ * c₂ * c₂ * c₂)), (((-(16 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (64 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (32 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (32 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / ((27 : K) * c₂ * c₂ * c₂ * c₂ * c₂)), ((((192 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (96 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (256 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (1152 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (128 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (192 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / ((243 : K) * c₂ * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨4, 2, [(((-(2 : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / ((3 : K) * c₂ * c₂ * c₂ * c₂ * c₂)), ((((8 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (4 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / ((9 : K) * c₂ * c₂ * c₂ * c₂ * c₂)), (((-(8 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (16 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (24 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (16 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / ((27 : K) * c₂ * c₂ * c₂ * c₂ * c₂)), ((((48 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (64 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (192 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (112 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (96 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / ((243 : K) * c₂ * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨4, 2, [((((2 : K) * c₁ * c₁ * c₁ * c₁)) / ((3 : K) * c₂ * c₂ * c₂ * c₂)), ((((4 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (4 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / ((9 : K) * c₂ * c₂ * c₂ * c₂)), ((((4 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (8 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (4 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (4 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (4 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / ((27 : K) * c₂ * c₂ * c₂ * c₂)), ((((8 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (24 : K) * (v₂ : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (24 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (24 : K) * (v₂ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (16 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (8 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (24 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (16 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / ((243 : K) * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨4, 2, [((((2 : K) * c₁ * c₁ * c₁ * c₁)) / ((3 : K) * c₂ * c₂ * c₂ * c₂)), ((((4 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (4 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / ((9 : K) * c₂ * c₂ * c₂ * c₂)), ((((4 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (8 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (4 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (4 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (4 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / ((27 : K) * c₂ * c₂ * c₂ * c₂)), ((((8 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (24 : K) * (v₂ : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (24 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (24 : K) * (v₂ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (16 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (8 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (24 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (16 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / ((243 : K) * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨4, 0, [(2 : K), (((-(20 : K) * (v₃ : K) * c₁)) / ((3 : K))), ((((8 : K) * (v₂ : K) * c₁ * c₁ + (68 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ - (36 : K) * (v₃ : K) * c₁ * c₁ + (8 : K) * c₁ * c₁)) / ((9 : K))), (((-(144 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ - (424 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ + (696 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ - (224 : K) * (v₃ : K) * c₁ * c₁ * c₁)) / ((81 : K)))]⟩,
       ⟨4, 0, [(1 : K), (-(2 : K) * (v₃ : K) * c₁), ((((4 : K) * (v₂ : K) * c₁ * c₁ + (2 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ - (14 : K) * (v₃ : K) * c₁ * c₁ + (4 : K) * c₁ * c₁)) / ((9 : K))), (((-(8 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ - (4 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ + (20 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ - (16 : K) * (v₃ : K) * c₁ * c₁ * c₁)) / ((27 : K)))]⟩,
       ⟨4, 0, [(((-c₂)) / (c₁)), (((-(2 : K) * (v₂ : K) * c₂ + (4 : K) * (v₃ : K) * c₂ - (2 : K) * c₂)) / ((3 : K))), (((-(2 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₂ + (8 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₂ - (2 : K) * (v₂ : K) * c₁ * c₂ - (8 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₂ + (4 : K) * (v₃ : K) * c₁ * c₂)) / ((9 : K))), (((-(4 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₂ + (24 : K) * (v₂ : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₂ - (48 : K) * (v₂ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₂ + (4 : K) * (v₂ : K) * c₁ * c₁ * c₂ + (32 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₂ - (8 : K) * (v₃ : K) * c₁ * c₁ * c₂)) / ((81 : K)))]⟩,
       ⟨2, 0, [(((1 : K)) / ((2 : K))), ((((5 : K) * (v₃ : K) * c₁)) / ((3 : K)))]⟩,
       ⟨2, 0, [(1 : K), ((2 : K) * (v₃ : K) * c₁)]⟩,
       ⟨4, 0, [(((-c₁)) / (c₂)), ((((2 : K) * (v₂ : K) * c₁ * c₁ - (4 : K) * (v₃ : K) * c₁ * c₁ + (2 : K) * c₁ * c₁)) / ((3 : K) * c₂)), (((-(2 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ + (8 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ - (6 : K) * (v₂ : K) * c₁ * c₁ * c₁ - (8 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ + (12 : K) * (v₃ : K) * c₁ * c₁ * c₁ - (4 : K) * c₁ * c₁ * c₁)) / ((9 : K) * c₂)), ((((4 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (24 : K) * (v₂ : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ + (24 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (48 : K) * (v₂ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ - (96 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ + (44 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (32 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ + (96 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ - (88 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ + (24 : K) * c₁ * c₁ * c₁ * c₁)) / ((81 : K) * c₂))]⟩,
       ⟨⟨2, 2, [(3 : K), ((10 : K) * (v₃ : K) * c₁)]⟩, ⟨2, 2, [(-(3 : K) * c₁), (-(6 : K) * (v₃ : K) * c₁ * c₁)]⟩, ⟨2, 1, [(((3 : K)) / ((2 : K) * c₂)), ((((5 : K) * (v₃ : K) * c₁ - c₁)) / (c₂))]⟩, ⟨2, 1, [(((-(3 : K) * c₁)) / ((2 : K) * c₂)), (((-(3 : K) * (v₃ : K) * c₁ * c₁)) / (c₂))]⟩⟩,
       ⟨⟨4, 0, [(2 : K), (((-(20 : K) * (v₃ : K) * c₁)) / ((3 : K))), ((((8 : K) * (v₂ : K) * c₁ * c₁ + (68 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ - (36 : K) * (v₃ : K) * c₁ * c₁ + (8 : K) * c₁ * c₁)) / ((9 : K))), (((-(144 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ - (424 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ + (696 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ - (224 : K) * (v₃ : K) * c₁ * c₁ * c₁)) / ((81 : K)))]⟩, ⟨4, -1, [((((3 : K) * c₂)) / ((2 : K))), (-(v₂ : K) * c₁ * c₂ - (3 : K) * (v₃ : K) * c₁ * c₂), ((((v₂ : K) * (v₂ : K) * c₁ * c₁ * c₂ + (6 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₂ + (3 : K) * (v₂ : K) * c₁ * c₁ * c₂ + (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₂ - (11 : K) * (v₃ : K) * c₁ * c₁ * c₂ + (2 : K) * c₁ * c₁ * c₂)) / ((3 : K))), (((-(2 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂ - (18 : K) * (v₂ : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₂ - (18 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂ - (6 : K) * (v₂ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₂ + (36 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₂ - (16 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂ - (6 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₂ + (102 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₂ - (24 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₂)) / ((27 : K)))]⟩, ⟨4, 1, [(((-(4 : K) * c₁)) / ((3 : K) * c₂ * c₂))]⟩, ⟨4, 0, [(((-c₁)) / (c₂)), ((((2 : K) * (v₂ : K) * c₁ * c₁ - (4 : K) * (v₃ : K) * c₁ * c₁ + (2 : K) * c₁ * c₁)) / ((3 : K) * c₂)), (((-(2 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ + (8 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ - (6 : K) * (v₂ : K) * c₁ * c₁ * c₁ - (8 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ + (12 : K) * (v₃ : K) * c₁ * c₁ * c₁ - (4 : K) * c₁ * c₁ * c₁)) / ((9 : K) * c₂)), ((((4 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (24 : K) * (v₂ : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ + (24 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (48 : K) * (v₂ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ - (96 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ + (44 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (32 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ + (96 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ - (88 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ + (24 : K) * c₁ * c₁ * c₁ * c₁)) / ((81 : K) * c₂))]⟩⟩,
       ⟨⟨4, 0, [(1 : K), (-(2 : K) * (v₃ : K) * c₁), ((((4 : K) * (v₂ : K) * c₁ * c₁ + (2 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ - (14 : K) * (v₃ : K) * c₁ * c₁ + (4 : K) * c₁ * c₁)) / ((9 : K))), (((-(8 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ - (4 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ + (20 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ - (16 : K) * (v₃ : K) * c₁ * c₁ * c₁)) / ((27 : K)))]⟩, ⟨4, 0, [(((-c₁)) / ((3 : K))), ((((2 : K) * (v₃ : K) * c₁ * c₁)) / ((3 : K))), (((-(4 : K) * (v₂ : K) * c₁ * c₁ * c₁ - (2 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ + (14 : K) * (v₃ : K) * c₁ * c₁ * c₁ - (4 : K) * c₁ * c₁ * c₁)) / ((27 : K))), ((((8 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ + (4 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ - (20 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ + (16 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁)) / ((81 : K)))]⟩, ⟨4, 0, [(((1 : K)) / (c₂)), ((((2 : K) * (v₂ : K) * c₁ - (4 : K) * (v₃ : K) * c₁)) / ((3 : K) * c₂)), ((((2 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ - (8 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ - (2 : K) * (v₂ : K) * c₁ * c₁ + (8 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ + (4 : K) * (v₃ : K) * c₁ * c₁ - (4 : K) * c₁ * c₁)) / ((9 : K) * c₂)), ((((4 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ - (24 : K) * (v₂ : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ - (12 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ + (48 : K) * (v₂ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ + (48 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ - (16 : K) * (v₂ : K) * c₁ * c₁ * c₁ - (32 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ - (48 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ + (32 : K) * (v₃ : K) * c₁ * c₁ * c₁)) / ((81 : K) * c₂))]⟩, ⟨4, 0, [(((-c₁)) / ((3 : K) * c₂)), (((-(2 : K) * (v₂ : K) * c₁ * c₁ + (4 : K) * (v₃ : K) * c₁ * c₁ - (2 : K) * c₁ * c₁)) / ((9 : K) * c₂)), (((-(2 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ + (8 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ - (2 : K) * (v₂ : K) * c₁ * c₁ * c₁ - (8 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ + (4 : K) * (v₃ : K) * c₁ * c₁ * c₁)) / ((27 : K) * c₂)), (((-(4 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (24 : K) * (v₂ : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ - (48 : K) * (v₂ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ + (4 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (32 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ - (8 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁)) / ((243 : K) * c₂))]⟩⟩⟩ := by
  dsimp (config := { zeta := true, beta := true, iota := true, proj := true }) only [B1StepStgCond]
  try generalize h__d1 : ((v₂ : K) - ((2 : K) * (v₃ : K)) + (1 : K)) = d__1 at *
  try generalize h__d3 : (((9 : K) * s) - (2 : K)) = d__3 at *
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
private theorem cHD3_Bp_gt2_R1_cond {K : Type u} [Field K] [CharZero K]
    (v₁ v₂ v₃ : ℤ) {c₁ c₂ s : K}
    (hc1 : c₁ ≠ 0) (hc2 : c₂ ≠ 0) (hs : s ≠ 0)
    (hv1 : v₁ = 2 * v₃ - 1)
    (hv2 : 0 ≤ v₂)
    (hv3 : v₃ ≤ -1)
    (hcmp : 2 * v₂ + v₃ + 2 < 0)
    (hv_nz1 : ((v₂ : K) - ((2 : K) * (v₃ : K)) + (1 : K)) ≠ 0)
    (hv_nz2 : (v₃ : K) ≠ 0)
    (hs_nz1 : (((9 : K) * s) - (2 : K)) ≠ 0) :
    B1StepStgCond ⟨.XE (.TL), .XR, .XE (.TL), .XL, .XL, .XE (.TR), .XL, .XL, .XR, .XE (.TE 0), .XE (.TE 0), .XL, .XE (.TE 0), .XL, .XL, .XL⟩ (2 * v₃ - 1) (v₂) (v₃) (c₁) c₂
      ⟨(-v₁ - 1), 0, (-v₂), (v₁ - v₂)⟩ ⟨(-v₁ - 1), 0, (-v₂), (v₁ - v₂)⟩ ⟨(-v₃), (v₁ - v₃ + 1), (-v₂), (v₁ - v₂)⟩
      ⟨⟨5, 1, [(1 : K)]⟩, ⟨4, 1, [(((-c₁)) / ((3 : K)))]⟩, ⟨5, 0, [(((2 : K)) / (c₂))]⟩, ⟨4, 0, [(((-(2 : K) * c₁)) / ((3 : K) * c₂))]⟩⟩
      ⟨⟨5, 1, [(1 : K)]⟩, ⟨4, 1, [(((-c₁)) / ((4 : K)))]⟩, ⟨5, 0, [(((3 : K)) / (c₂))]⟩, ⟨4, 0, [(((-(3 : K) * c₁)) / ((4 : K) * c₂))]⟩⟩
      ⟨⟨4, 0, [(1 : K), (-(2 : K) * (v₃ : K) * c₁), ((((4 : K) * (v₂ : K) * c₁ * c₁ + (2 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ - (14 : K) * (v₃ : K) * c₁ * c₁ + (4 : K) * c₁ * c₁)) / ((9 : K))), (((-(8 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ - (4 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ + (20 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ - (16 : K) * (v₃ : K) * c₁ * c₁ * c₁)) / ((27 : K)))]⟩, ⟨4, 0, [(((-c₁)) / ((3 : K))), ((((2 : K) * (v₃ : K) * c₁ * c₁)) / ((3 : K))), (((-(4 : K) * (v₂ : K) * c₁ * c₁ * c₁ - (2 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ + (14 : K) * (v₃ : K) * c₁ * c₁ * c₁ - (4 : K) * c₁ * c₁ * c₁)) / ((27 : K))), ((((8 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ + (4 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ - (20 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ + (16 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁)) / ((81 : K)))]⟩, ⟨4, 0, [(((1 : K)) / (c₂)), ((((2 : K) * (v₂ : K) * c₁ - (4 : K) * (v₃ : K) * c₁)) / ((3 : K) * c₂)), ((((2 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ - (8 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ - (2 : K) * (v₂ : K) * c₁ * c₁ + (8 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ + (4 : K) * (v₃ : K) * c₁ * c₁ - (4 : K) * c₁ * c₁)) / ((9 : K) * c₂)), ((((4 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ - (24 : K) * (v₂ : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ - (12 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ + (48 : K) * (v₂ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ + (48 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ - (16 : K) * (v₂ : K) * c₁ * c₁ * c₁ - (32 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ - (48 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ + (32 : K) * (v₃ : K) * c₁ * c₁ * c₁)) / ((81 : K) * c₂))]⟩, ⟨4, 0, [(((-c₁)) / ((3 : K) * c₂)), (((-(2 : K) * (v₂ : K) * c₁ * c₁ + (4 : K) * (v₃ : K) * c₁ * c₁ - (2 : K) * c₁ * c₁)) / ((9 : K) * c₂)), (((-(2 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ + (8 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ - (2 : K) * (v₂ : K) * c₁ * c₁ * c₁ - (8 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ + (4 : K) * (v₃ : K) * c₁ * c₁ * c₁)) / ((27 : K) * c₂)), (((-(4 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (24 : K) * (v₂ : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ - (48 : K) * (v₂ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ + (4 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (32 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ - (8 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁)) / ((243 : K) * c₂))]⟩⟩
      ⟨(-2 * v₁ + v₃ - 2), (-v₁ + v₃ - 1), (-v₂), (v₁ - v₂)⟩ ⟨(-v₃), (v₁ + v₂ - v₃ + 2), (-2 * v₂ - 1), (v₁ - v₂)⟩ ⟨(-v₃), (v₁ - v₃ + 1), (-v₂), (v₁ - v₂)⟩
      ⟨⟨4, 1, [(((-(2 : K) * c₁)) / ((3 : K) * c₂))]⟩,
       ⟨4, 1, [(((-(3 : K) * c₁)) / ((4 : K) * c₂))]⟩,
       ⟨4, 0, [(((-c₁)) / ((3 : K) * c₂)), (((-(2 : K) * (v₂ : K) * c₁ * c₁ + (10 : K) * (v₃ : K) * c₁ * c₁ - (2 : K) * c₁ * c₁)) / ((9 : K) * c₂)), (((-(2 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ + (20 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ - (6 : K) * (v₂ : K) * c₁ * c₁ * c₁ - (34 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ + (30 : K) * (v₃ : K) * c₁ * c₁ * c₁ - (4 : K) * c₁ * c₁ * c₁)) / ((27 : K) * c₂)), (((-(4 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (60 : K) * (v₂ : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ - (24 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (204 : K) * (v₂ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ + (192 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ - (44 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (212 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ - (312 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ + (172 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ - (24 : K) * c₁ * c₁ * c₁ * c₁)) / ((243 : K) * c₂))]⟩,
       ⟨4, 2, [(1 : K)]⟩,
       ⟨4, 0, [(((2 : K)) / (c₂)), (((-(4 : K) * (v₃ : K) * c₁ - c₁)) / (c₂)), ((((8 : K) * (v₂ : K) * c₁ * c₁ + (4 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ - (10 : K) * (v₃ : K) * c₁ * c₁ + (8 : K) * c₁ * c₁)) / ((9 : K) * c₂)), (((-(16 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ - (12 : K) * (v₂ : K) * c₁ * c₁ * c₁ - (8 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ + (34 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ + (10 : K) * (v₃ : K) * c₁ * c₁ * c₁ - (12 : K) * c₁ * c₁ * c₁)) / ((27 : K) * c₂))]⟩,
       ⟨4, 1, [(((-c₁)) / (c₂ * c₂)), (((-(2 : K) * (v₂ : K) * c₁ * c₁ + (4 : K) * (v₃ : K) * c₁ * c₁ - (2 : K) * c₁ * c₁)) / ((3 : K) * c₂ * c₂)), (((-(2 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ + (8 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ - (2 : K) * (v₂ : K) * c₁ * c₁ * c₁ - (8 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ + (4 : K) * (v₃ : K) * c₁ * c₁ * c₁)) / ((9 : K) * c₂ * c₂)), (((-(4 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (24 : K) * (v₂ : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ - (48 : K) * (v₂ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ + (4 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (32 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ - (8 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁)) / ((81 : K) * c₂ * c₂))]⟩,
       ⟨4, 0, [(((-(2 : K) * c₁)) / ((3 : K) * c₂ * c₂)), (((-(4 : K) * (v₂ : K) * c₁ * c₁ + (8 : K) * (v₃ : K) * c₁ * c₁ + (3 : K) * c₁ * c₁)) / ((9 : K) * c₂ * c₂)), (((-(4 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ + (16 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ + (10 : K) * (v₂ : K) * c₁ * c₁ * c₁ - (16 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ - (20 : K) * (v₃ : K) * c₁ * c₁ * c₁ + (14 : K) * c₁ * c₁ * c₁)) / ((27 : K) * c₂ * c₂)), (((-(8 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (48 : K) * (v₂ : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ + (42 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (96 : K) * (v₂ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ - (168 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ + (50 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (64 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ + (168 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ - (100 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁)) / ((243 : K) * c₂ * c₂))]⟩,
       ⟨4, 0, [(((c₁ * c₁)) / ((4 : K) * c₂ * c₂)), ((((v₂ : K) * c₁ * c₁ * c₁ - (2 : K) * (v₃ : K) * c₁ * c₁ * c₁ + c₁ * c₁ * c₁)) / ((6 : K) * c₂ * c₂)), ((((v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (4 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ + (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (4 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ - (2 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁)) / ((18 : K) * c₂ * c₂)), ((((v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (6 : K) * (v₂ : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (12 : K) * (v₂ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (8 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (2 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / ((81 : K) * c₂ * c₂))]⟩,
       ⟨4, 2, [(((-(2 : K) * c₁)) / ((3 : K) * c₂)), ((((4 : K) * (v₃ : K) * c₁ * c₁)) / ((3 : K) * c₂)), (((-(8 : K) * (v₂ : K) * c₁ * c₁ * c₁ - (4 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ + (28 : K) * (v₃ : K) * c₁ * c₁ * c₁ - (8 : K) * c₁ * c₁ * c₁)) / ((27 : K) * c₂)), ((((16 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ + (8 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ - (40 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ + (32 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁)) / ((81 : K) * c₂))]⟩,
       ⟨4, 0, [(((-c₁ * c₁ * c₁)) / ((6 : K) * c₂ * c₂ * c₂)), (((-(v₂ : K) * c₁ * c₁ * c₁ * c₁ + (5 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ - c₁ * c₁ * c₁ * c₁)) / ((9 : K) * c₂ * c₂ * c₂)), (((-(v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (10 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (3 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (17 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (15 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (2 : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / ((27 : K) * c₂ * c₂ * c₂)), (((-(2 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (30 : K) * (v₂ : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (12 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (102 : K) * (v₂ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (96 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (22 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (106 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (156 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (86 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (12 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / ((243 : K) * c₂ * c₂ * c₂))]⟩,
       ⟨4, 2, [(((-c₁ * c₁ * c₁)) / ((12 : K) * c₂ * c₂)), (((-(v₂ : K) * c₁ * c₁ * c₁ * c₁ + (2 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ - c₁ * c₁ * c₁ * c₁)) / ((18 : K) * c₂ * c₂)), (((-(v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (4 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (4 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (2 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / ((54 : K) * c₂ * c₂)), (((-(v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (6 : K) * (v₂ : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (12 : K) * (v₂ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (8 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (2 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / ((243 : K) * c₂ * c₂))]⟩,
       ⟨4, 2, [(((c₁ * c₁)) / ((4 : K) * c₂)), (((-(v₃ : K) * c₁ * c₁ * c₁)) / ((2 : K) * c₂)), ((((2 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ - (7 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ + (2 : K) * c₁ * c₁ * c₁ * c₁)) / ((18 : K) * c₂)), (((-(2 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (5 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (4 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / ((27 : K) * c₂))]⟩,
       ⟨4, 1, [(((-c₁ * c₁)) / ((6 : K) * c₂)), ((((4 : K) * (v₃ : K) * c₁ * c₁ * c₁ - c₁ * c₁ * c₁)) / ((12 : K) * c₂)), (((-(4 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (2 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ + (23 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ - (4 : K) * c₁ * c₁ * c₁ * c₁)) / ((54 : K) * c₂)), ((((8 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (6 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (4 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (23 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (37 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (6 : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / ((162 : K) * c₂))]⟩,
       ⟨4, 2, [(((-c₁ * c₁ * c₁)) / ((6 : K) * c₂ * c₂ * c₂)), (((-(v₂ : K) * c₁ * c₁ * c₁ * c₁ + (5 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ - c₁ * c₁ * c₁ * c₁)) / ((9 : K) * c₂ * c₂ * c₂)), (((-(v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (10 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (3 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (17 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (15 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (2 : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / ((27 : K) * c₂ * c₂ * c₂)), (((-(2 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (30 : K) * (v₂ : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (12 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (102 : K) * (v₂ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (96 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (22 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (106 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (156 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (86 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (12 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / ((243 : K) * c₂ * c₂ * c₂))]⟩,
       ⟨4, 2, [(((-c₁)) / ((3 : K)))]⟩,
       ⟨4, 0, [(((-(2 : K) * c₁)) / ((3 : K) * c₂)), ((((4 : K) * (v₃ : K) * c₁ * c₁)) / ((3 : K) * c₂)), (((-(8 : K) * (v₂ : K) * c₁ * c₁ * c₁ - (4 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ + (28 : K) * (v₃ : K) * c₁ * c₁ * c₁ - (8 : K) * c₁ * c₁ * c₁)) / ((27 : K) * c₂)), ((((16 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ + (8 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ - (40 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ + (32 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁)) / ((81 : K) * c₂))]⟩,
       ⟨4, -1, [(((-c₂ * c₂)) / (c₁)), ((((4 : K) * (v₂ : K) * c₂ * c₂ - (8 : K) * (v₃ : K) * c₂ * c₂ + c₂ * c₂)) / ((6 : K))), (((-(2 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₂ * c₂ + (8 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₂ * c₂ - (3 : K) * (v₂ : K) * c₁ * c₂ * c₂ - (8 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₂ * c₂ + (6 : K) * (v₃ : K) * c₁ * c₂ * c₂ - c₁ * c₂ * c₂)) / ((9 : K))), ((((4 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₂ * c₂ - (24 : K) * (v₂ : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₂ * c₂ + (15 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₂ * c₂ + (48 : K) * (v₂ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₂ * c₂ - (60 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₂ * c₂ + (17 : K) * (v₂ : K) * c₁ * c₁ * c₂ * c₂ - (32 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₂ * c₂ + (60 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₂ * c₂ - (34 : K) * (v₃ : K) * c₁ * c₁ * c₂ * c₂ + (6 : K) * c₁ * c₁ * c₂ * c₂)) / ((81 : K)))]⟩,
       ⟨4, 0, [(((-(3 : K) * c₁)) / ((8 : K)))]⟩,
       ⟨4, 0, [(1 : K), (((-c₁)) / ((2 : K)))]⟩,
       ⟨4, 0, [(1 : K), ((c₁) / ((2 : K)))]⟩,
       ⟨4, 0, [(1 : K), (((-(7 : K) * c₁)) / ((6 : K)))]⟩,
       ⟨4, 0, [c₁, (((-(2 : K) * (v₃ : K) * c₁ * c₁ + c₁ * c₁)) / ((2 : K))), ((((2 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ - (3 : K) * (v₃ : K) * c₁ * c₁ * c₁ + c₁ * c₁ * c₁)) / ((4 : K))), (((-(4 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ + (12 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ - (11 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ + (3 : K) * c₁ * c₁ * c₁ * c₁)) / ((24 : K)))]⟩,
       ⟨4, 0, [c₂, (((-(v₂ : K) * c₁ * c₂)) / ((2 : K))), ((((v₂ : K) * (v₂ : K) * c₁ * c₁ * c₂ - (v₂ : K) * c₁ * c₁ * c₂)) / ((8 : K))), (((-(v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂ + (3 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂ - (2 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂)) / ((48 : K)))]⟩,
       ⟨1, 0, [(1 : K)]⟩,
       ⟨4, 0, [c₁, ((((2 : K) * (v₃ : K) * c₁ * c₁ - c₁ * c₁)) / ((2 : K))), ((((2 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ - (3 : K) * (v₃ : K) * c₁ * c₁ * c₁ + c₁ * c₁ * c₁)) / ((4 : K))), ((((4 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ - (12 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ + (11 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ - (3 : K) * c₁ * c₁ * c₁ * c₁)) / ((24 : K)))]⟩,
       ⟨4, 0, [c₂, ((((v₂ : K) * c₁ * c₂)) / ((2 : K))), ((((v₂ : K) * (v₂ : K) * c₁ * c₁ * c₂ - (v₂ : K) * c₁ * c₁ * c₂)) / ((8 : K))), ((((v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂ - (3 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂ + (2 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂)) / ((48 : K)))]⟩,
       ⟨1, 0, [(1 : K)]⟩,
       ⟨4, 0, [c₁, (((-(14 : K) * (v₃ : K) * c₁ * c₁ + (7 : K) * c₁ * c₁)) / ((6 : K))), ((((98 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ - (147 : K) * (v₃ : K) * c₁ * c₁ * c₁ + (49 : K) * c₁ * c₁ * c₁)) / ((36 : K))), (((-(1372 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ + (4116 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ - (3773 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ + (1029 : K) * c₁ * c₁ * c₁ * c₁)) / ((648 : K)))]⟩,
       ⟨4, 0, [c₂, (((-(7 : K) * (v₂ : K) * c₁ * c₂)) / ((6 : K))), ((((49 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₂ - (49 : K) * (v₂ : K) * c₁ * c₁ * c₂)) / ((72 : K))), (((-(343 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂ + (1029 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂ - (686 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂)) / ((1296 : K)))]⟩,
       ⟨4, 0, [(1 : K), (((-(7 : K) * (v₃ : K) * c₁)) / ((6 : K))), ((((49 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ - (49 : K) * (v₃ : K) * c₁ * c₁)) / ((72 : K))), (((-(343 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ + (1029 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ - (686 : K) * (v₃ : K) * c₁ * c₁ * c₁)) / ((1296 : K)))]⟩,
       ⟨4, 0, [((((2 : K) * c₁)) / (c₂)), (((-(6 : K) * (v₃ : K) * c₁ * c₁)) / (c₂)), ((((16 : K) * (v₂ : K) * c₁ * c₁ * c₁ + (98 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ - (65 : K) * (v₃ : K) * c₁ * c₁ * c₁ + (16 : K) * c₁ * c₁ * c₁)) / ((18 : K) * c₂)), (((-(80 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ - (166 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ + (329 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ - (121 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁)) / ((54 : K) * c₂))]⟩,
       ⟨4, 0, [(2 : K), (-(v₂ : K) * c₁ - (4 : K) * (v₃ : K) * c₁ - c₁), ((((9 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ + (72 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ + (41 : K) * (v₂ : K) * c₁ * c₁ + (16 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ - (40 : K) * (v₃ : K) * c₁ * c₁ + (32 : K) * c₁ * c₁)) / ((36 : K))), (((-(9 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ - (108 : K) * (v₂ : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ - (96 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ - (48 : K) * (v₂ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ + (100 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ - (183 : K) * (v₂ : K) * c₁ * c₁ * c₁ - (64 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ + (272 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ + (80 : K) * (v₃ : K) * c₁ * c₁ * c₁ - (96 : K) * c₁ * c₁ * c₁)) / ((216 : K)))]⟩,
       ⟨4, 0, [((((4 : K) * c₁)) / ((3 : K) * c₂)), (((-(2 : K) * (v₂ : K) * c₁ * c₁ - (16 : K) * (v₃ : K) * c₁ * c₁ - (2 : K) * c₁ * c₁)) / ((3 : K) * c₂)), ((((9 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ + (144 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ + (73 : K) * (v₂ : K) * c₁ * c₁ * c₁ + (320 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ - (80 : K) * (v₃ : K) * c₁ * c₁ * c₁ + (64 : K) * c₁ * c₁ * c₁)) / ((54 : K) * c₂)), (((-(9 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (216 : K) * (v₂ : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ - (192 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (960 : K) * (v₂ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ - (568 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ - (375 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (512 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ + (2368 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ - (608 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ - (192 : K) * c₁ * c₁ * c₁ * c₁)) / ((324 : K) * c₂))]⟩,
       ⟨4, 1, [(((-c₁ * c₁)) / (c₂ * c₂)), (((-(4 : K) * (v₂ : K) * c₁ * c₁ * c₁ + (2 : K) * (v₃ : K) * c₁ * c₁ * c₁ - c₁ * c₁ * c₁)) / ((6 : K) * c₂ * c₂)), (((-(8 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (8 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ + (4 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (2 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ - (5 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ + (3 : K) * c₁ * c₁ * c₁ * c₁)) / ((36 : K) * c₂ * c₂)), (((-(32 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (48 : K) * (v₂ : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (72 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (24 : K) * (v₂ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (108 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (4 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (4 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (36 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (35 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (27 : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / ((648 : K) * c₂ * c₂))]⟩,
       ⟨4, 1, [(((-c₁)) / (c₂)), (((-(7 : K) * (v₂ : K) * c₁ * c₁ + (8 : K) * (v₃ : K) * c₁ * c₁ - (4 : K) * c₁ * c₁)) / ((6 : K) * c₂)), (((-(49 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ + (112 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ - (31 : K) * (v₂ : K) * c₁ * c₁ * c₁ - (64 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ + (32 : K) * (v₃ : K) * c₁ * c₁ * c₁)) / ((72 : K) * c₂)), (((-(343 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (1176 : K) * (v₂ : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ - (63 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (1344 : K) * (v₂ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ + (72 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ + (118 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (512 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ - (128 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁)) / ((1296 : K) * c₂))]⟩,
       ⟨4, 0, [(((c₁ * c₁)) / ((4 : K) * c₂ * c₂)), ((((4 : K) * (v₂ : K) * c₁ * c₁ * c₁ - (15 : K) * (v₃ : K) * c₁ * c₁ * c₁ + (4 : K) * c₁ * c₁ * c₁)) / ((24 : K) * c₂ * c₂)), ((((16 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (120 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ + (16 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (225 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ - (137 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁)) / ((288 : K) * c₂ * c₂)), ((((64 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (720 : K) * (v₂ : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (2700 : K) * (v₂ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (924 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (64 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (3375 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (3465 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (1146 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / ((5184 : K) * c₂ * c₂))]⟩,
       ⟨4, 0, [(((-c₁ * c₁ * c₁)) / ((6 : K) * c₂ * c₂ * c₂)), (((-(v₂ : K) * c₁ * c₁ * c₁ * c₁ + (16 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ - c₁ * c₁ * c₁ * c₁)) / ((36 : K) * c₂ * c₂ * c₂)), (((-(v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (32 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (79 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (256 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (32 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (80 : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / ((432 : K) * c₂ * c₂ * c₂)), (((-(v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (48 : K) * (v₂ : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (240 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (768 : K) * (v₂ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (3984 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (913 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (4096 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (2304 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (3520 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (672 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / ((7776 : K) * c₂ * c₂ * c₂))]⟩,
       ⟨4, 0, [(((-(5 : K) * c₁ * c₁)) / ((12 : K) * c₂ * c₂)), (((-(5 : K) * (v₂ : K) * c₁ * c₁ * c₁ + (38 : K) * (v₃ : K) * c₁ * c₁ * c₁ - (5 : K) * c₁ * c₁ * c₁)) / ((18 : K) * c₂ * c₂)), (((-(5 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (76 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ - (5 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (230 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ + (115 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁)) / ((54 : K) * c₂ * c₂)), (((-(10 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (228 : K) * (v₂ : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (1380 : K) * (v₂ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (462 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (10 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (2614 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (2541 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (617 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / ((486 : K) * c₂ * c₂))]⟩,
       ⟨4, 1, [(((c₁ * c₁ * c₁ * c₁)) / ((4 : K) * c₂ * c₂ * c₂ * c₂)), ((((8 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (38 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (5 : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / ((24 : K) * c₂ * c₂ * c₂ * c₂)), ((((96 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (912 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (146 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (1578 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (943 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (77 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / ((432 : K) * c₂ * c₂ * c₂ * c₂)), ((((256 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (3648 : K) * (v₂ : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (688 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (12624 : K) * (v₂ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (7496 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (1042 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (13324 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (15876 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (5665 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (529 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / ((2592 : K) * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨4, 1, [(((c₁ * c₁ * c₁ * c₁ * c₁)) / ((6 : K) * c₂ * c₂ * c₂ * c₂ * c₂)), ((((8 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (29 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (5 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / ((36 : K) * c₂ * c₂ * c₂ * c₂ * c₂)), ((((64 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (464 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (80 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (713 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (405 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (34 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / ((432 : K) * c₂ * c₂ * c₂ * c₂ * c₂)), ((((512 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (5568 : K) * (v₂ : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (960 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (17112 : K) * (v₂ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (8952 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (1072 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (16325 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (17628 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (5389 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (462 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / ((7776 : K) * c₂ * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨4, 1, [(((-c₁ * c₁ * c₁ * c₁ * c₁)) / ((6 : K) * c₂ * c₂ * c₂ * c₂ * c₂)), (((-(14 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (86 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (11 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / ((36 : K) * c₂ * c₂ * c₂ * c₂ * c₂)), (((-(71 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (934 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (151 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (2499 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (1017 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (89 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / ((216 : K) * c₂ * c₂ * c₂ * c₂ * c₂)), (((-(643 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (13053 : K) * (v₂ : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (2721 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (72801 : K) * (v₂ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (34806 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (4118 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (118111 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (100785 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (25616 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (1959 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / ((3888 : K) * c₂ * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨2, 1, [(((-c₁ * c₁ * c₁ * c₁ * c₁)) / ((6 : K) * c₂ * c₂ * c₂ * c₂ * c₂)), (((-(8 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (50 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (5 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / ((36 : K) * c₂ * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨4, 1, [(((c₁ * c₁ * c₁ * c₁)) / ((6 : K) * c₂ * c₂ * c₂ * c₂)), ((((11 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (35 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (8 : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / ((36 : K) * c₂ * c₂ * c₂ * c₂)), ((((121 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (770 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (167 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (1097 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (657 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (64 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / ((432 : K) * c₂ * c₂ * c₂ * c₂)), ((((1331 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (12705 : K) * (v₂ : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (2607 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (36201 : K) * (v₂ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (19968 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (2206 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (32507 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (33441 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (9862 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (768 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / ((7776 : K) * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨4, 1, [(((c₁ * c₁ * c₁ * c₁)) / ((6 : K) * c₂ * c₂ * c₂ * c₂)), ((((11 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (35 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (8 : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / ((36 : K) * c₂ * c₂ * c₂ * c₂)), ((((121 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (770 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (167 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (1097 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (657 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (64 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / ((432 : K) * c₂ * c₂ * c₂ * c₂)), ((((1331 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (12705 : K) * (v₂ : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (2607 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (36201 : K) * (v₂ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (19968 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (2206 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (32507 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (33441 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (9862 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (768 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / ((7776 : K) * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨4, 0, [(1 : K), ((((2 : K) * (v₂ : K) * c₁ - (19 : K) * (v₃ : K) * c₁ + (2 : K) * c₁)) / ((2 : K))), (((-(18 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ - (144 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ + (66 : K) * (v₂ : K) * c₁ * c₁ + (979 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ - (711 : K) * (v₃ : K) * c₁ * c₁ + (84 : K) * c₁ * c₁)) / ((72 : K))), ((((18 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ + (216 : K) * (v₂ : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ + (192 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ + (96 : K) * (v₂ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ - (2124 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ + (702 : K) * (v₂ : K) * c₁ * c₁ * c₁ - (4267 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ + (8437 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ - (4922 : K) * (v₃ : K) * c₁ * c₁ * c₁ + (528 : K) * c₁ * c₁ * c₁)) / ((432 : K)))]⟩,
       ⟨2, 0, [(1 : K), (((-(7 : K) * (v₃ : K) * c₁)) / ((2 : K)))]⟩,
       ⟨4, 0, [(((-c₂)) / (c₁)), (((-(v₂ : K) * c₂ + (2 : K) * (v₃ : K) * c₂ - c₂)) / ((2 : K))), (((-(v₂ : K) * (v₂ : K) * c₁ * c₂ + (4 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₂ - (v₂ : K) * c₁ * c₂ - (4 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₂ + (2 : K) * (v₃ : K) * c₁ * c₂)) / ((8 : K))), (((-(v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₂ + (6 : K) * (v₂ : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₂ - (12 : K) * (v₂ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₂ + (v₂ : K) * c₁ * c₁ * c₂ + (8 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₂ - (2 : K) * (v₃ : K) * c₁ * c₁ * c₂)) / ((48 : K)))]⟩,
       ⟨2, 0, [(1 : K), (((-(2 : K) * (v₂ : K) * c₁ + (19 : K) * (v₃ : K) * c₁ - (2 : K) * c₁)) / ((2 : K)))]⟩,
       ⟨2, 0, [(1 : K), ((((7 : K) * (v₃ : K) * c₁)) / ((2 : K)))]⟩,
       ⟨4, 0, [(((-c₁)) / (c₂)), ((((v₂ : K) * c₁ * c₁ - (2 : K) * (v₃ : K) * c₁ * c₁ + c₁ * c₁)) / ((2 : K) * c₂)), (((-(v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ + (4 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ - (3 : K) * (v₂ : K) * c₁ * c₁ * c₁ - (4 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ + (6 : K) * (v₃ : K) * c₁ * c₁ * c₁ - (2 : K) * c₁ * c₁ * c₁)) / ((8 : K) * c₂)), ((((v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (6 : K) * (v₂ : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ + (6 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (12 : K) * (v₂ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ - (24 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ + (11 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (8 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ + (24 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ - (22 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ + (6 : K) * c₁ * c₁ * c₁ * c₁)) / ((48 : K) * c₂))]⟩,
       ⟨⟨2, 2, [(1 : K), (((-(2 : K) * (v₂ : K) * c₁ + (19 : K) * (v₃ : K) * c₁ - (2 : K) * c₁)) / ((2 : K)))]⟩, ⟨2, 2, [(((-c₁)) / ((3 : K))), (((-(7 : K) * (v₃ : K) * c₁ * c₁)) / ((6 : K)))]⟩, ⟨2, 0, [(((2 : K)) / (c₂)), (((-(2 : K) * (v₂ : K) * c₁ + (15 : K) * (v₃ : K) * c₁ - (3 : K) * c₁)) / (c₂))]⟩, ⟨2, 0, [(((-(2 : K) * c₁)) / ((3 : K) * c₂)), (((-(v₃ : K) * c₁ * c₁)) / (c₂))]⟩⟩,
       ⟨⟨4, 0, [(1 : K), ((((2 : K) * (v₂ : K) * c₁ - (19 : K) * (v₃ : K) * c₁ + (2 : K) * c₁)) / ((2 : K))), (((-(18 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ - (144 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ + (66 : K) * (v₂ : K) * c₁ * c₁ + (979 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ - (711 : K) * (v₃ : K) * c₁ * c₁ + (84 : K) * c₁ * c₁)) / ((72 : K))), ((((18 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ + (216 : K) * (v₂ : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ + (192 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ + (96 : K) * (v₂ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ - (2124 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ + (702 : K) * (v₂ : K) * c₁ * c₁ * c₁ - (4267 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ + (8437 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ - (4922 : K) * (v₃ : K) * c₁ * c₁ * c₁ + (528 : K) * c₁ * c₁ * c₁)) / ((432 : K)))]⟩, ⟨4, -1, [c₂, (((-(v₂ : K) * c₁ * c₂ - (43 : K) * (v₃ : K) * c₁ * c₂ + (2 : K) * c₁ * c₂)) / ((6 : K))), (((-(53 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₂ + (626 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₂ + (15 : K) * (v₂ : K) * c₁ * c₁ * c₂ - (421 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₂ - (249 : K) * (v₃ : K) * c₁ * c₁ * c₂ + (68 : K) * c₁ * c₁ * c₂)) / ((72 : K))), ((((971 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂ - (6933 : K) * (v₂ : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₂ + (633 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂ + (6609 : K) * (v₂ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₂ - (2784 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₂ + (430 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂ - (2455 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₂ + (10479 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₂ - (8786 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₂ + (768 : K) * c₁ * c₁ * c₁ * c₂)) / ((1296 : K)))]⟩, ⟨4, 1, [(((-c₁)) / (c₂ * c₂)), (((-(2 : K) * (v₂ : K) * c₁ * c₁ + (4 : K) * (v₃ : K) * c₁ * c₁ - (2 : K) * c₁ * c₁)) / ((3 : K) * c₂ * c₂)), (((-(2 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ + (8 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ - (2 : K) * (v₂ : K) * c₁ * c₁ * c₁ - (8 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ + (4 : K) * (v₃ : K) * c₁ * c₁ * c₁)) / ((9 : K) * c₂ * c₂)), (((-(4 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (24 : K) * (v₂ : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ - (48 : K) * (v₂ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ + (4 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (32 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ - (8 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁)) / ((81 : K) * c₂ * c₂))]⟩, ⟨4, 0, [(((-c₁)) / (c₂)), ((((v₂ : K) * c₁ * c₁ - (2 : K) * (v₃ : K) * c₁ * c₁ + c₁ * c₁)) / ((2 : K) * c₂)), (((-(v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ + (4 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ - (3 : K) * (v₂ : K) * c₁ * c₁ * c₁ - (4 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ + (6 : K) * (v₃ : K) * c₁ * c₁ * c₁ - (2 : K) * c₁ * c₁ * c₁)) / ((8 : K) * c₂)), ((((v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (6 : K) * (v₂ : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ + (6 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (12 : K) * (v₂ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ - (24 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ + (11 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (8 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ + (24 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ - (22 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ + (6 : K) * c₁ * c₁ * c₁ * c₁)) / ((48 : K) * c₂))]⟩⟩,
       ⟨⟨1, 0, [(1 : K)]⟩, ⟨1, 0, [(((-(3 : K) * c₁)) / ((8 : K)))]⟩, ⟨1, 0, [(((2 : K)) / ((3 : K) * c₂))]⟩, ⟨1, 0, [(((-c₁)) / ((4 : K) * c₂))]⟩⟩⟩ := by
  dsimp (config := { zeta := true, beta := true, iota := true, proj := true }) only [B1StepStgCond]
  try generalize h__d1 : ((v₂ : K) - ((2 : K) * (v₃ : K)) + (1 : K)) = d__1 at *
  try generalize h__d3 : (((9 : K) * s) - (2 : K)) = d__3 at *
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
set_option maxHeartbeats 6000000 in
private theorem cHD3_Bp_gt2_R2_cond {K : Type u} [Field K] [CharZero K]
    (v₁ v₂ v₃ : ℤ) {c₁ c₂ s : K}
    (hc1 : c₁ ≠ 0) (hc2 : c₂ ≠ 0) (hs : s ≠ 0)
    (hv1 : v₁ = 2 * v₃ - 1)
    (hv2 : 0 ≤ v₂)
    (hv3 : v₃ ≤ -1)
    (hcmp : 2 * v₂ + v₃ + 2 < 0)
    (hv_nz1 : ((v₂ : K) - ((2 : K) * (v₃ : K)) + (1 : K)) ≠ 0)
    (hv_nz2 : (v₃ : K) ≠ 0)
    (hs_nz1 : (((9 : K) * s) - (2 : K)) ≠ 0) :
    B1StepStgCond ⟨.XE (.TL), .XR, .XE (.TL), .XL, .XL, .XE (.TR), .XL, .XL, .XR, .XR, .XE (.TE 2), .XL, .XR, .XL, .XL, .XL⟩ (2 * v₃ - 1) (v₂) (v₃) (c₁) c₂
      ⟨(-v₁ - 1), 0, (-v₂), (v₁ - v₂)⟩ ⟨(-v₃), (v₁ + v₂ - v₃ + 2), (-2 * v₂ - 1), (v₁ - v₂)⟩ ⟨(-v₃), (v₁ + v₂ - v₃ + 2), (-2 * v₂ - 1), (v₁ - v₂)⟩
      ⟨⟨5, 1, [s]⟩, ⟨3, 1, [(((-c₁ * s)) / ((2 : K)))]⟩, ⟨5, 0, [(((1 : K)) / (c₂))]⟩, ⟨4, 0, [(((-c₁)) / ((2 : K) * c₂))]⟩⟩
      ⟨⟨4, 0, [(1 : K), ((((2 : K) * (v₂ : K) * c₁ - (19 : K) * (v₃ : K) * c₁ + (2 : K) * c₁)) / ((2 : K))), (((-(18 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ - (144 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ + (66 : K) * (v₂ : K) * c₁ * c₁ + (979 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ - (711 : K) * (v₃ : K) * c₁ * c₁ + (84 : K) * c₁ * c₁)) / ((72 : K))), ((((18 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ + (216 : K) * (v₂ : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ + (192 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ + (96 : K) * (v₂ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ - (2124 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ + (702 : K) * (v₂ : K) * c₁ * c₁ * c₁ - (4267 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ + (8437 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ - (4922 : K) * (v₃ : K) * c₁ * c₁ * c₁ + (528 : K) * c₁ * c₁ * c₁)) / ((432 : K)))]⟩, ⟨4, -1, [c₂, (((-(v₂ : K) * c₁ * c₂ - (43 : K) * (v₃ : K) * c₁ * c₂ + (2 : K) * c₁ * c₂)) / ((6 : K))), (((-(53 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₂ + (626 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₂ + (15 : K) * (v₂ : K) * c₁ * c₁ * c₂ - (421 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₂ - (249 : K) * (v₃ : K) * c₁ * c₁ * c₂ + (68 : K) * c₁ * c₁ * c₂)) / ((72 : K))), ((((971 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂ - (6933 : K) * (v₂ : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₂ + (633 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂ + (6609 : K) * (v₂ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₂ - (2784 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₂ + (430 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂ - (2455 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₂ + (10479 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₂ - (8786 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₂ + (768 : K) * c₁ * c₁ * c₁ * c₂)) / ((1296 : K)))]⟩, ⟨4, 1, [(((-c₁)) / (c₂ * c₂)), (((-(2 : K) * (v₂ : K) * c₁ * c₁ + (4 : K) * (v₃ : K) * c₁ * c₁ - (2 : K) * c₁ * c₁)) / ((3 : K) * c₂ * c₂)), (((-(2 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ + (8 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ - (2 : K) * (v₂ : K) * c₁ * c₁ * c₁ - (8 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ + (4 : K) * (v₃ : K) * c₁ * c₁ * c₁)) / ((9 : K) * c₂ * c₂)), (((-(4 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (24 : K) * (v₂ : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ - (48 : K) * (v₂ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ + (4 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (32 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ - (8 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁)) / ((81 : K) * c₂ * c₂))]⟩, ⟨4, 0, [(((-c₁)) / (c₂)), ((((v₂ : K) * c₁ * c₁ - (2 : K) * (v₃ : K) * c₁ * c₁ + c₁ * c₁)) / ((2 : K) * c₂)), (((-(v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ + (4 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ - (3 : K) * (v₂ : K) * c₁ * c₁ * c₁ - (4 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ + (6 : K) * (v₃ : K) * c₁ * c₁ * c₁ - (2 : K) * c₁ * c₁ * c₁)) / ((8 : K) * c₂)), ((((v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (6 : K) * (v₂ : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ + (6 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (12 : K) * (v₂ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ - (24 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ + (11 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (8 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ + (24 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ - (22 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ + (6 : K) * c₁ * c₁ * c₁ * c₁)) / ((48 : K) * c₂))]⟩⟩
      ⟨⟨4, 0, [(2 : K), (((-(20 : K) * (v₃ : K) * c₁)) / ((3 : K))), ((((8 : K) * (v₂ : K) * c₁ * c₁ + (68 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ - (36 : K) * (v₃ : K) * c₁ * c₁ + (8 : K) * c₁ * c₁)) / ((9 : K))), (((-(144 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ - (424 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ + (696 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ - (224 : K) * (v₃ : K) * c₁ * c₁ * c₁)) / ((81 : K)))]⟩, ⟨4, -1, [((((3 : K) * c₂)) / ((2 : K))), (-(v₂ : K) * c₁ * c₂ - (3 : K) * (v₃ : K) * c₁ * c₂), ((((v₂ : K) * (v₂ : K) * c₁ * c₁ * c₂ + (6 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₂ + (3 : K) * (v₂ : K) * c₁ * c₁ * c₂ + (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₂ - (11 : K) * (v₃ : K) * c₁ * c₁ * c₂ + (2 : K) * c₁ * c₁ * c₂)) / ((3 : K))), (((-(2 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂ - (18 : K) * (v₂ : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₂ - (18 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂ - (6 : K) * (v₂ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₂ + (36 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₂ - (16 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂ - (6 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₂ + (102 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₂ - (24 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₂)) / ((27 : K)))]⟩, ⟨4, 1, [(((-(4 : K) * c₁)) / ((3 : K) * c₂ * c₂))]⟩, ⟨4, 0, [(((-c₁)) / (c₂)), ((((2 : K) * (v₂ : K) * c₁ * c₁ - (4 : K) * (v₃ : K) * c₁ * c₁ + (2 : K) * c₁ * c₁)) / ((3 : K) * c₂)), (((-(2 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ + (8 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ - (6 : K) * (v₂ : K) * c₁ * c₁ * c₁ - (8 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ + (12 : K) * (v₃ : K) * c₁ * c₁ * c₁ - (4 : K) * c₁ * c₁ * c₁)) / ((9 : K) * c₂)), ((((4 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (24 : K) * (v₂ : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ + (24 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (48 : K) * (v₂ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ - (96 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ + (44 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (32 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ + (96 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ - (88 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ + (24 : K) * c₁ * c₁ * c₁ * c₁)) / ((81 : K) * c₂))]⟩⟩
      ⟨(-v₁ + v₂), (v₂ + 1), 1, (v₁ + 1)⟩ ⟨(-v₂ - v₃ - 1), (v₁ + v₂ - v₃ + 2), (-3 * v₂ - 2), (v₁ - v₂)⟩ ⟨(-v₂ - v₃ - 1), (v₁ - v₃ + 1), (-2 * v₂ - 1), (v₁ - v₂)⟩
      ⟨⟨4, 1, [(((-c₁ * s)) / ((2 : K) * c₂))]⟩,
       ⟨4, 0, [(((-c₁)) / (c₂)), (((-(v₂ : K) * c₁ * c₁ + (17 : K) * (v₃ : K) * c₁ * c₁ - c₁ * c₁)) / ((2 : K) * c₂)), ((((45 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ - (234 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ - (21 : K) * (v₂ : K) * c₁ * c₁ * c₁ - (331 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ + (351 : K) * (v₃ : K) * c₁ * c₁ * c₁ - (66 : K) * c₁ * c₁ * c₁)) / ((72 : K) * c₂)), (((-(117 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (135 : K) * (v₂ : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ - (210 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (1545 : K) * (v₂ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ + (1026 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ - (423 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (373 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ - (4312 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ + (3437 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ - (330 : K) * c₁ * c₁ * c₁ * c₁)) / ((432 : K) * c₂))]⟩,
       ⟨4, 0, [(((-(2 : K) * c₁)) / (c₂)), ((((4 : K) * (v₂ : K) * c₁ * c₁ + (12 : K) * (v₃ : K) * c₁ * c₁ + (4 : K) * c₁ * c₁)) / ((3 : K) * c₂)), (((-(4 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ - (24 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ - (20 : K) * (v₂ : K) * c₁ * c₁ * c₁ - (4 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ + (20 : K) * (v₃ : K) * c₁ * c₁ * c₁ - (16 : K) * c₁ * c₁ * c₁)) / ((9 : K) * c₂)), ((((8 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (72 : K) * (v₂ : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ + (96 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (24 : K) * (v₂ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ + (184 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (24 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ - (384 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ - (24 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ + (96 : K) * c₁ * c₁ * c₁ * c₁)) / ((81 : K) * c₂))]⟩,
       ⟨2, 1, [s, ((((2 : K) * (v₂ : K) * c₁ * s - (19 : K) * (v₃ : K) * c₁ * s + (2 : K) * c₁ * s)) / ((2 : K)))]⟩,
       ⟨2, 0, [(((2 : K)) / (c₂)), (((-(40 : K) * (v₃ : K) * c₁ - (9 : K) * c₁ * s)) / ((6 : K) * c₂))]⟩,
       ⟨4, 2, [(((c₁ * c₁ * s)) / (c₂ * c₂ * c₂))]⟩,
       ⟨4, 1, [((((2 : K) * c₁ * c₁)) / ((3 : K) * c₂ * c₂ * c₂)), (((-c₁ * c₁ * c₁ * s)) / ((2 : K) * c₂ * c₂ * c₂))]⟩,
       ⟨4, 0, [(((c₁ * c₁)) / (c₂ * c₂)), (((-(7 : K) * (v₂ : K) * c₁ * c₁ * c₁ + (14 : K) * (v₃ : K) * c₁ * c₁ * c₁ - (7 : K) * c₁ * c₁ * c₁)) / ((6 : K) * c₂ * c₂)), ((((49 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (196 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ + (123 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (196 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ - (246 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ + (74 : K) * c₁ * c₁ * c₁ * c₁)) / ((72 : K) * c₂ * c₂)), (((-(343 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (2058 : K) * (v₂ : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (1554 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (4116 : K) * (v₂ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (6216 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (2261 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (2744 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (6216 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (4522 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (1050 : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / ((1296 : K) * c₂ * c₂))]⟩,
       ⟨4, 1, [(((-c₁ * s)) / (c₂)), (((-(6 : K) * (v₂ : K) * c₁ * c₁ * s + (77 : K) * (v₃ : K) * c₁ * c₁ * s - (6 : K) * c₁ * c₁ * s)) / ((6 : K) * c₂)), ((((18 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * s + (384 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * s - (98 : K) * (v₂ : K) * c₁ * c₁ * c₁ * s - (3531 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * s + (1095 : K) * (v₃ : K) * c₁ * c₁ * c₁ * s - (116 : K) * c₁ * c₁ * c₁ * s)) / ((72 : K) * c₂)), (((-(54 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s - (1728 : K) * (v₂ : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s - (1152 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s - (13824 : K) * (v₂ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s + (19548 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s - (3258 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s + (121445 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s - (103059 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s + (29662 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s - (2160 : K) * c₁ * c₁ * c₁ * c₁ * s)) / ((1296 : K) * c₂))]⟩,
       ⟨2, 0, [(((-c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂)), ((((7 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (6 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ + (7 : K) * c₁ * c₁ * c₁ * c₁)) / ((6 : K) * c₂ * c₂ * c₂))]⟩,
       ⟨2, 1, [(((-c₁ * c₁ * c₁ * s)) / ((2 : K) * c₂ * c₂)), ((((v₂ : K) * c₁ * c₁ * c₁ * c₁ * s + (43 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s + c₁ * c₁ * c₁ * c₁ * s)) / ((12 : K) * c₂ * c₂))]⟩,
       ⟨4, 0, [(((-(3 : K) * c₁ * s)) / ((2 : K))), ((((v₂ : K) * c₁ * c₁ * s + (63 : K) * (v₃ : K) * c₁ * c₁ * s - (3 : K) * c₁ * c₁ * s)) / ((4 : K))), ((((53 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * s - (666 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * s - (45 : K) * (v₂ : K) * c₁ * c₁ * c₁ * s - (1571 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * s + (599 : K) * (v₃ : K) * c₁ * c₁ * c₁ * s - (98 : K) * c₁ * c₁ * c₁ * s)) / ((48 : K))), (((-(971 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s + (3753 : K) * (v₂ : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s - (378 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s + (31767 : K) * (v₂ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s + (6534 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s - (685 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s + (15675 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s - (55908 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s + (19935 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s - (1278 : K) * c₁ * c₁ * c₁ * c₁ * s)) / ((864 : K)))]⟩,
       ⟨4, -1, [c₁, (((-(2 : K) * (v₂ : K) * c₁ * c₁ - (126 : K) * (v₃ : K) * c₁ * c₁ + (9 : K) * c₁ * c₁ * s + (4 : K) * c₁ * c₁)) / ((12 : K))), (((-(53 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ + (666 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ - (9 : K) * (v₂ : K) * c₁ * c₁ * c₁ * s + (47 : K) * (v₂ : K) * c₁ * c₁ * c₁ + (1571 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ - (567 : K) * (v₃ : K) * c₁ * c₁ * c₁ * s - (473 : K) * (v₃ : K) * c₁ * c₁ * c₁ + (27 : K) * c₁ * c₁ * c₁ * s + (100 : K) * c₁ * c₁ * c₁)) / ((72 : K))), ((((1942 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (7506 : K) * (v₂ : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ - (1431 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s + (1074 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (63534 : K) * (v₂ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ + (17982 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s - (17064 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ + (1215 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s + (1052 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (31350 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ + (42417 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s + (102390 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ - (16173 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s - (39300 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ + (2646 : K) * c₁ * c₁ * c₁ * c₁ * s + (1920 : K) * c₁ * c₁ * c₁ * c₁)) / ((2592 : K)))]⟩,
       ⟨4, 1, [(((-c₁ * c₁ * c₁ * s)) / (c₂ * c₂ * c₂)), ((((v₂ : K) * c₁ * c₁ * c₁ * c₁ * s + (63 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s + c₁ * c₁ * c₁ * c₁ * s)) / ((6 : K) * c₂ * c₂ * c₂)), ((((53 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s - (666 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s - (53 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s - (1571 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s + (95 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s - (106 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s)) / ((72 : K) * c₂ * c₂ * c₂)), (((-(971 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s + (3753 : K) * (v₂ : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s - (1014 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s + (31767 : K) * (v₂ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s + (14526 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s - (49 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s + (15675 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s - (37056 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s + (18795 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s - (6 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s)) / ((1296 : K) * c₂ * c₂ * c₂))]⟩,
       ⟨2, 1, [(((-c₁ * s)) / ((2 : K))), (((-(2 : K) * (v₂ : K) * c₁ * c₁ * s + (19 : K) * (v₃ : K) * c₁ * c₁ * s - (2 : K) * c₁ * c₁ * s)) / ((4 : K)))]⟩,
       ⟨2, 0, [(((-c₁)) / (c₂)), ((((10 : K) * (v₃ : K) * c₁ * c₁)) / ((3 : K) * c₂))]⟩,
       ⟨4, -2, [(((c₂ * c₂ * c₂)) / (s * c₁ * c₁)), ((((3 : K) * c₂ * c₂ * c₂ * s + (2 : K) * c₂ * c₂ * c₂)) / ((4 : K) * c₁ * s)), (((c₂ * c₂ * c₂)) / ((2 : K)))]⟩,
       ⟨4, -1, [((((3 : K) * c₂)) / ((2 : K))), (((-(7 : K) * (v₂ : K) * c₁ * c₂ + (14 : K) * (v₃ : K) * c₁ * c₂ - (3 : K) * c₁ * c₂)) / ((4 : K))), ((((49 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₂ - (196 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₂ + (67 : K) * (v₂ : K) * c₁ * c₁ * c₂ + (196 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₂ - (134 : K) * (v₃ : K) * c₁ * c₁ * c₂ + (18 : K) * c₁ * c₁ * c₂)) / ((48 : K))), (((-(343 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂ + (2058 : K) * (v₂ : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₂ - (966 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂ - (4116 : K) * (v₂ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₂ + (3864 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₂ - (785 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂ + (2744 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₂ - (3864 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₂ + (1570 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₂ - (162 : K) * c₁ * c₁ * c₁ * c₂)) / ((864 : K)))]⟩,
       ⟨2, 0, [(1 : K), (((-(3 : K) * c₁ * s)) / ((4 : K)))]⟩,
       ⟨4, 0, [(1 : K), ((((3 : K) * c₁ * s + (2 : K) * c₁)) / ((4 : K))), (((c₁ * c₁ * s)) / ((2 : K)))]⟩,
       ⟨4, 0, [(1 : K), (((-(9 : K) * c₁ * s + (8 : K) * c₁)) / ((12 : K))), (((-c₁ * c₁ * s)) / ((2 : K)))]⟩,
       ⟨2, 0, [c₁, (((-(6 : K) * (v₃ : K) * c₁ * c₁ * s + (3 : K) * c₁ * c₁ * s)) / ((4 : K)))]⟩,
       ⟨1, 0, [c₂]⟩,
       ⟨1, 0, [(1 : K)]⟩,
       ⟨4, 0, [c₁, ((((6 : K) * (v₃ : K) * c₁ * c₁ * s + (4 : K) * (v₃ : K) * c₁ * c₁ - (3 : K) * c₁ * c₁ * s - (2 : K) * c₁ * c₁)) / ((4 : K))), ((((18 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * s * s + (24 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * s + (8 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ - (27 : K) * (v₃ : K) * c₁ * c₁ * c₁ * s * s - (20 : K) * (v₃ : K) * c₁ * c₁ * c₁ * s - (12 : K) * (v₃ : K) * c₁ * c₁ * c₁ + (9 : K) * c₁ * c₁ * c₁ * s * s + (4 : K) * c₁ * c₁ * c₁ * s + (4 : K) * c₁ * c₁ * c₁)) / ((16 : K))), ((((108 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s * s * s + (216 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s * s + (144 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s + (32 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ - (324 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s * s * s - (360 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s * s - (240 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s - (96 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ + (297 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s * s * s + (162 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s * s + (108 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s + (88 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ - (81 : K) * c₁ * c₁ * c₁ * c₁ * s * s * s - (18 : K) * c₁ * c₁ * c₁ * c₁ * s * s - (12 : K) * c₁ * c₁ * c₁ * c₁ * s - (24 : K) * c₁ * c₁ * c₁ * c₁)) / ((192 : K)))]⟩,
       ⟨4, 0, [c₂, ((((3 : K) * (v₂ : K) * c₁ * c₂ * s + (2 : K) * (v₂ : K) * c₁ * c₂)) / ((4 : K))), ((((9 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₂ * s * s + (12 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₂ * s + (4 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₂ - (9 : K) * (v₂ : K) * c₁ * c₁ * c₂ * s * s + (4 : K) * (v₂ : K) * c₁ * c₁ * c₂ * s - (4 : K) * (v₂ : K) * c₁ * c₁ * c₂)) / ((32 : K))), ((((27 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂ * s * s * s + (54 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂ * s * s + (36 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂ * s + (8 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂ - (81 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂ * s * s * s - (18 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂ * s * s - (12 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂ * s - (24 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂ + (54 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂ * s * s * s - (36 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂ * s * s - (24 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂ * s + (16 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂)) / ((384 : K)))]⟩,
       ⟨1, 0, [(1 : K)]⟩,
       ⟨4, 0, [c₁, (((-(18 : K) * (v₃ : K) * c₁ * c₁ * s + (16 : K) * (v₃ : K) * c₁ * c₁ + (9 : K) * c₁ * c₁ * s - (8 : K) * c₁ * c₁)) / ((12 : K))), ((((162 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * s * s - (288 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * s + (128 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ - (243 : K) * (v₃ : K) * c₁ * c₁ * c₁ * s * s + (288 : K) * (v₃ : K) * c₁ * c₁ * c₁ * s - (192 : K) * (v₃ : K) * c₁ * c₁ * c₁ + (81 : K) * c₁ * c₁ * c₁ * s * s - (72 : K) * c₁ * c₁ * c₁ * s + (64 : K) * c₁ * c₁ * c₁)) / ((144 : K))), (((-(2916 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s * s * s + (7776 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s * s - (6912 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s + (2048 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ + (8748 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s * s * s - (15552 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s * s + (13824 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s - (6144 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ - (8019 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s * s * s + (9720 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s * s - (8640 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s + (5632 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ + (2187 : K) * c₁ * c₁ * c₁ * c₁ * s * s * s - (1944 : K) * c₁ * c₁ * c₁ * c₁ * s * s + (1728 : K) * c₁ * c₁ * c₁ * c₁ * s - (1536 : K) * c₁ * c₁ * c₁ * c₁)) / ((5184 : K)))]⟩,
       ⟨4, 0, [c₂, (((-(9 : K) * (v₂ : K) * c₁ * c₂ * s + (8 : K) * (v₂ : K) * c₁ * c₂)) / ((12 : K))), ((((81 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₂ * s * s - (144 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₂ * s + (64 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₂ - (81 : K) * (v₂ : K) * c₁ * c₁ * c₂ * s * s - (64 : K) * (v₂ : K) * c₁ * c₁ * c₂)) / ((288 : K))), (((-(729 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂ * s * s * s + (1944 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂ * s * s - (1728 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂ * s + (512 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂ + (2187 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂ * s * s * s - (1944 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂ * s * s + (1728 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂ * s - (1536 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂ - (1458 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂ * s * s * s + (1024 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂)) / ((10368 : K)))]⟩,
       ⟨2, 0, [(1 : K), (((-(9 : K) * (v₃ : K) * c₁ * s + (8 : K) * (v₃ : K) * c₁)) / ((12 : K)))]⟩,
       ⟨2, 0, [((((2 : K) * c₁)) / (c₂)), (((-(9 : K) * (v₃ : K) * c₁ * c₁ * s - (20 : K) * (v₃ : K) * c₁ * c₁)) / ((3 : K) * c₂))]⟩,
       ⟨1, 0, [(2 : K)]⟩,
       ⟨1, 0, [((((2 : K) * c₁)) / (c₂))]⟩,
       ⟨4, 2, [(((c₁ * c₁ * c₁ * s)) / (c₂ * c₂ * c₂)), ((((6 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s * s + (4 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s - (3 : K) * c₁ * c₁ * c₁ * c₁ * s * s - (2 : K) * c₁ * c₁ * c₁ * c₁ * s)) / ((4 : K) * c₂ * c₂ * c₂)), ((((18 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s + (24 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s + (8 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s - (27 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s - (20 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (12 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s + (9 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s + (4 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s + (4 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s)) / ((16 : K) * c₂ * c₂ * c₂)), ((((108 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s + (216 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s + (144 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s + (32 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s - (324 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s - (360 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s - (240 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (96 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s + (297 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s + (162 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s + (108 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s + (88 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s - (81 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s - (18 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s - (12 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (24 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s)) / ((192 : K) * c₂ * c₂ * c₂))]⟩,
       ⟨4, 2, [(((c₁ * c₁ * s)) / (c₂ * c₂)), ((((3 : K) * (v₂ : K) * c₁ * c₁ * c₁ * s * s + (2 : K) * (v₂ : K) * c₁ * c₁ * c₁ * s)) / ((4 : K) * c₂ * c₂)), ((((9 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s * s * s + (12 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s * s + (4 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s - (9 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s * s * s + (4 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s * s - (4 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s)) / ((32 : K) * c₂ * c₂)), ((((27 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s + (54 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s + (36 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s + (8 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s - (81 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s - (18 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s - (12 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (24 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s + (54 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s - (36 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s - (24 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s + (16 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s)) / ((384 : K) * c₂ * c₂))]⟩,
       ⟨2, 0, [(((c₁ * c₁)) / (c₂ * c₂)), (((-(14 : K) * (v₂ : K) * c₁ * c₁ * c₁ - (9 : K) * (v₃ : K) * c₁ * c₁ * c₁ * s + (36 : K) * (v₃ : K) * c₁ * c₁ * c₁ - (14 : K) * c₁ * c₁ * c₁)) / ((12 : K) * c₂ * c₂))]⟩,
       ⟨4, 1, [((((2 : K) * c₁ * c₁ * c₁ * c₁)) / ((3 : K) * c₂ * c₂ * c₂ * c₂)), (((-(9 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s - (6 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (28 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (9 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s - (14 : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / ((18 : K) * c₂ * c₂ * c₂ * c₂)), ((((81 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s + (108 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s + (36 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (504 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s - (336 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (81 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s + (360 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s + (204 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (784 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (504 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s - (984 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (252 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s + (296 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / ((432 : K) * c₂ * c₂ * c₂ * c₂)), (((-(729 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s - (1458 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (972 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s - (216 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (6804 : K) * (v₂ : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s + (9072 : K) * (v₂ : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s + (3024 : K) * (v₂ : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (4860 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (6480 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s - (2160 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (21168 : K) * (v₂ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s - (14112 : K) * (v₂ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (6804 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s + (35640 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s + (20736 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (729 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s - (3402 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (13500 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s - (7272 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (21952 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (21168 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s - (49728 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (26568 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s + (36176 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (7992 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s - (8400 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / ((15552 : K) * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨4, 1, [((((2 : K) * c₁ * c₁ * c₁)) / ((3 : K) * c₂ * c₂ * c₂)), (((-(9 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s + (8 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ - (4 : K) * c₁ * c₁ * c₁ * c₁)) / ((9 : K) * c₂ * c₂ * c₂)), ((((162 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (288 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s + (128 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (81 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s + (144 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s - (192 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (64 : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / ((216 : K) * c₂ * c₂ * c₂)), (((-(1458 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s + (3888 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (3456 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s + (1024 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (2187 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s - (3888 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s + (5184 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s - (3072 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (729 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s + (972 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (1728 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s + (2816 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (768 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / ((3888 : K) * c₂ * c₂ * c₂))]⟩,
       ⟨2, 5, [((((9 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s - (2 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (18 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s + (4 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s + (9 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s - (2 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s)) / ((24 : K) * c₂ * c₂ * c₂ * c₂ * c₂ * c₂)), ((((252 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s - (56 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (81 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s - (90 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s + (40 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (504 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s + (112 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s + (162 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s + (432 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s - (136 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (81 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s - (90 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s + (40 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s)) / ((288 : K) * c₂ * c₂ * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨2, 2, [(((-c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s)) / (c₂ * c₂ * c₂ * c₂ * c₂ * c₂)), ((((14 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s - (9 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (8 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s + (9 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s + (20 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s)) / ((12 : K) * c₂ * c₂ * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨2, 5, [(((-(9 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s + (2 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s + (18 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s - (4 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (9 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s + (2 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s)) / ((12 : K) * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ * c₂)), ((((162 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s + (72 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s - (24 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s + (81 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s + (90 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s - (40 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (324 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s - (144 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s + (48 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (108 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s + (56 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s + (81 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s + (90 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s - (40 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s)) / ((144 : K) * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨2, 5, [(((-(9 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s + (2 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s + (18 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s - (4 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (9 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s + (2 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s)) / ((24 : K) * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ * c₂)), ((((108 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s - (24 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s + (81 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s + (90 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s - (40 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (216 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s + (48 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (162 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s - (72 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s + (56 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s + (81 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s + (90 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s - (40 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s)) / ((288 : K) * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 2, [(((-c₁ * c₁ * c₁ * c₁ * c₁ * s)) / (c₂ * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 2, [(((-c₁ * c₁ * c₁ * c₁ * c₁ * s)) / (c₂ * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨2, 3, [(((-(9 : K) * (v₂ : K) * c₁ * c₁ * c₁ * s * s + (2 : K) * (v₂ : K) * c₁ * c₁ * c₁ * s + (18 : K) * (v₃ : K) * c₁ * c₁ * c₁ * s * s - (4 : K) * (v₃ : K) * c₁ * c₁ * c₁ * s - (9 : K) * c₁ * c₁ * c₁ * s * s + (2 : K) * c₁ * c₁ * c₁ * s)) / ((12 : K) * c₂)), (((-(126 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s * s + (28 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s + (243 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s * s * s + (378 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s * s - (96 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s - (198 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s * s + (28 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s - (486 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s * s * s - (252 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s * s + (80 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s + (243 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s * s * s + (270 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s * s - (40 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s - (72 : K) * c₁ * c₁ * c₁ * c₁ * s * s)) / ((144 : K) * c₂))]⟩,
       ⟨2, 3, [(((-(9 : K) * (v₂ : K) * c₁ * c₁ * c₁ * s * s + (2 : K) * (v₂ : K) * c₁ * c₁ * c₁ * s + (18 : K) * (v₃ : K) * c₁ * c₁ * c₁ * s * s - (4 : K) * (v₃ : K) * c₁ * c₁ * c₁ * s - (9 : K) * c₁ * c₁ * c₁ * s * s + (2 : K) * c₁ * c₁ * c₁ * s)) / ((24 : K) * c₂)), (((-(126 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s * s + (28 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s + (81 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s * s * s + (414 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s * s - (96 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s - (198 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s * s + (28 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s - (162 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s * s * s - (324 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s * s + (80 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s + (81 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s * s * s + (306 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s * s - (40 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s - (72 : K) * c₁ * c₁ * c₁ * c₁ * s * s)) / ((288 : K) * c₂))]⟩,
       ⟨1, 0, [(((-c₂)) / (c₁))]⟩,
       ⟨2, -3, [(((-(12 : K) * c₂)) / (((v₂ : K) - ((2 : K) * (v₃ : K)) + (1 : K)) * s * c₁ * c₁ * c₁ * (((9 : K) * s) - (2 : K)))), ((((126 : K) * (v₂ : K) * c₂ * s - (28 : K) * (v₂ : K) * c₂ - (243 : K) * (v₃ : K) * c₂ * s * s - (126 : K) * (v₃ : K) * c₂ * s + (40 : K) * (v₃ : K) * c₂ + (72 : K) * c₂ * s)) / (((v₂ : K) - ((2 : K) * (v₃ : K)) + (1 : K)) * s * c₁ * c₁ * (((9 : K) * s) - (2 : K)) * (((9 : K) * s) - (2 : K))))]⟩,
       ⟨2, -3, [(((-(24 : K) * c₂)) / (((v₂ : K) - ((2 : K) * (v₃ : K)) + (1 : K)) * s * c₁ * c₁ * c₁ * (((9 : K) * s) - (2 : K)))), ((((252 : K) * (v₂ : K) * c₂ * s - (56 : K) * (v₂ : K) * c₂ - (162 : K) * (v₃ : K) * c₂ * s * s - (324 : K) * (v₃ : K) * c₂ * s + (80 : K) * (v₃ : K) * c₂ + (144 : K) * c₂ * s)) / (((v₂ : K) - ((2 : K) * (v₃ : K)) + (1 : K)) * s * c₁ * c₁ * (((9 : K) * s) - (2 : K)) * (((9 : K) * s) - (2 : K))))]⟩,
       ⟨1, 0, [(((-c₁)) / (c₂))]⟩,
       ⟨⟨2, -2, [(((-(12 : K) * c₂)) / (((v₂ : K) - ((2 : K) * (v₃ : K)) + (1 : K)) * c₁ * c₁ * c₁ * (((9 : K) * s) - (2 : K)))), ((((18 : K) * (v₂ : K) * c₂ * s - (4 : K) * (v₂ : K) * c₂ - (243 : K) * (v₃ : K) * c₂ * s * s + (900 : K) * (v₃ : K) * c₂ * s - (188 : K) * (v₃ : K) * c₂ - (36 : K) * c₂ * s + (24 : K) * c₂)) / (((v₂ : K) - ((2 : K) * (v₃ : K)) + (1 : K)) * c₁ * c₁ * (((9 : K) * s) - (2 : K)) * (((9 : K) * s) - (2 : K))))]⟩, ⟨2, -2, [((((12 : K) * c₂)) / (((v₂ : K) - ((2 : K) * (v₃ : K)) + (1 : K)) * c₁ * c₁ * (((9 : K) * s) - (2 : K)))), (((-(18 : K) * (v₂ : K) * c₂ * s + (4 : K) * (v₂ : K) * c₂ + (81 : K) * (v₃ : K) * c₂ * s * s - (864 : K) * (v₃ : K) * c₂ * s + (188 : K) * (v₃ : K) * c₂ + (36 : K) * c₂ * s - (24 : K) * c₂)) / (((v₂ : K) - ((2 : K) * (v₃ : K)) + (1 : K)) * c₁ * (((9 : K) * s) - (2 : K)) * (((9 : K) * s) - (2 : K))))]⟩, ⟨2, -3, [(((-(24 : K))) / (((v₂ : K) - ((2 : K) * (v₃ : K)) + (1 : K)) * s * c₁ * c₁ * c₁ * (((9 : K) * s) - (2 : K)))), ((((252 : K) * (v₂ : K) * s - (56 : K) * (v₂ : K) - (486 : K) * (v₃ : K) * s * s + (468 : K) * (v₃ : K) * s - (80 : K) * (v₃ : K) + (162 : K) * s * s + (108 : K) * s)) / (((v₂ : K) - ((2 : K) * (v₃ : K)) + (1 : K)) * s * c₁ * c₁ * (((9 : K) * s) - (2 : K)) * (((9 : K) * s) - (2 : K))))]⟩, ⟨2, -3, [(((24 : K)) / (((v₂ : K) - ((2 : K) * (v₃ : K)) + (1 : K)) * s * c₁ * c₁ * (((9 : K) * s) - (2 : K)))), (((-(252 : K) * (v₂ : K) * s + (56 : K) * (v₂ : K) + (162 : K) * (v₃ : K) * s * s - (396 : K) * (v₃ : K) * s + (80 : K) * (v₃ : K) - (144 : K) * s)) / (((v₂ : K) - ((2 : K) * (v₃ : K)) + (1 : K)) * c₁ * s * (((9 : K) * s) - (2 : K)) * (((9 : K) * s) - (2 : K))))]⟩⟩,
       ⟨⟨1, 3, [(((-(9 : K) * (v₂ : K) * c₁ * c₁ * c₁ * s * s + (2 : K) * (v₂ : K) * c₁ * c₁ * c₁ * s + (18 : K) * (v₃ : K) * c₁ * c₁ * c₁ * s * s - (4 : K) * (v₃ : K) * c₁ * c₁ * c₁ * s - (9 : K) * c₁ * c₁ * c₁ * s * s + (2 : K) * c₁ * c₁ * c₁ * s)) / ((12 : K) * c₂))]⟩, ⟨1, 1, [((((9 : K) * (v₂ : K) * c₁ * c₁ * c₂ * s - (2 : K) * (v₂ : K) * c₁ * c₁ * c₂ - (18 : K) * (v₃ : K) * c₁ * c₁ * c₂ * s + (4 : K) * (v₃ : K) * c₁ * c₁ * c₂ + (9 : K) * c₁ * c₁ * c₂ * s - (2 : K) * c₁ * c₁ * c₂)) / ((12 : K)))]⟩, ⟨1, 2, [(((c₁ * c₁ * s)) / (c₂ * c₂ * c₂))]⟩, ⟨1, 0, [(((-c₁)) / (c₂))]⟩⟩,
       ⟨⟨1, 3, [(((-(9 : K) * (v₂ : K) * c₁ * c₁ * c₁ * s * s + (2 : K) * (v₂ : K) * c₁ * c₁ * c₁ * s + (18 : K) * (v₃ : K) * c₁ * c₁ * c₁ * s * s - (4 : K) * (v₃ : K) * c₁ * c₁ * c₁ * s - (9 : K) * c₁ * c₁ * c₁ * s * s + (2 : K) * c₁ * c₁ * c₁ * s)) / ((24 : K) * c₂))]⟩, ⟨1, 2, [(((-(9 : K) * (v₂ : K) * c₁ * c₁ * c₁ * s * s + (2 : K) * (v₂ : K) * c₁ * c₁ * c₁ * s + (18 : K) * (v₃ : K) * c₁ * c₁ * c₁ * s * s - (4 : K) * (v₃ : K) * c₁ * c₁ * c₁ * s - (9 : K) * c₁ * c₁ * c₁ * s * s + (2 : K) * c₁ * c₁ * c₁ * s)) / ((16 : K)))]⟩, ⟨1, 1, [(((-(2 : K) * c₁)) / ((3 : K) * c₂ * c₂))]⟩, ⟨1, 0, [(((-c₁)) / (c₂))]⟩⟩⟩ := by
  dsimp (config := { zeta := true, beta := true, iota := true, proj := true }) only [B1StepStgCond]
  try generalize h__d1 : ((v₂ : K) - ((2 : K) * (v₃ : K)) + (1 : K)) = d__1 at *
  try generalize h__d3 : (((9 : K) * s) - (2 : K)) = d__3 at *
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
      ⟨by b1_om, by b1_om, by b1_om, by b1_zto, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hv_nz1) hs) hs) hc1) hc1) hc1) hc1) hc1) hc1) hc1) hc1) hs_nz1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (24 : K) ≠ 0)) hc2) hc2) hc2) hc2) hc2) hc2))⟩, by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp⟩,
     ⟨⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hs) hc1) hc1) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hs) hc1) hc1) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hs) hc1) hc1) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-1 : K) ≠ 0)) hv_nz1) hs) hc1) hc1) hc1) hs_nz1) (mul_ne_zero ((by norm_num : (12 : K) ≠ 0)) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-1 : K) ≠ 0)) hv_nz1) hs) hc1) hc1) hc1) hs_nz1) (mul_ne_zero ((by norm_num : (24 : K) ≠ 0)) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero ((by norm_num : (-1 : K) ≠ 0)) hc2) (hc1)), by b1_om, by b1_om, by b1_eq⟩,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp⟩⟩

set_option linter.unusedVariables false in
set_option maxHeartbeats 2400000 in
private theorem cHD3_Bp_gt2_R3_cond {K : Type u} [Field K] [CharZero K]
    (v₁ v₂ v₃ : ℤ) {c₁ c₂ s : K}
    (hc1 : c₁ ≠ 0) (hc2 : c₂ ≠ 0) (hs : s ≠ 0)
    (hv1 : v₁ = 2 * v₃ - 1)
    (hv2 : 0 ≤ v₂)
    (hv3 : v₃ ≤ -1)
    (hcmp : 2 * v₂ + v₃ + 2 < 0)
    (hv_nz1 : ((v₂ : K) - ((2 : K) * (v₃ : K)) + (1 : K)) ≠ 0)
    (hv_nz2 : (v₃ : K) ≠ 0)
    (hs_nz1 : (((9 : K) * s) - (2 : K)) ≠ 0) :
    B1StepStgCond ⟨.XE (.TL), .XR, .XE (.TL), .XL, .XL, .XE (.TR), .XL, .XL, .XL, .XL, .XR, .XL, .XR, .XL, .XE (.TE 1), .XL⟩ (2 * v₃ - 1) (v₂) (v₃) (c₁) c₂
      ⟨(-v₁ + v₂), (v₂ + 1), 1, (v₁ + 1)⟩ ⟨(-2 * v₁ + v₃ - 2), (-v₁ + v₃ - 1), (-v₂), (v₁ - v₂)⟩ ⟨(-2 * v₁ + v₃ - 2), (-v₁ + v₃ - 1), (-v₁ - v₂ + v₃ - 1), (-v₂ + v₃ - 1)⟩
      ⟨⟨2, -2, [(((-(12 : K) * c₂)) / (((v₂ : K) - ((2 : K) * (v₃ : K)) + (1 : K)) * c₁ * c₁ * c₁ * (((9 : K) * s) - (2 : K)))), ((((18 : K) * (v₂ : K) * c₂ * s - (4 : K) * (v₂ : K) * c₂ - (243 : K) * (v₃ : K) * c₂ * s * s + (900 : K) * (v₃ : K) * c₂ * s - (188 : K) * (v₃ : K) * c₂ - (36 : K) * c₂ * s + (24 : K) * c₂)) / (((v₂ : K) - ((2 : K) * (v₃ : K)) + (1 : K)) * c₁ * c₁ * (((9 : K) * s) - (2 : K)) * (((9 : K) * s) - (2 : K))))]⟩, ⟨2, -2, [((((12 : K) * c₂)) / (((v₂ : K) - ((2 : K) * (v₃ : K)) + (1 : K)) * c₁ * c₁ * (((9 : K) * s) - (2 : K)))), (((-(18 : K) * (v₂ : K) * c₂ * s + (4 : K) * (v₂ : K) * c₂ + (81 : K) * (v₃ : K) * c₂ * s * s - (864 : K) * (v₃ : K) * c₂ * s + (188 : K) * (v₃ : K) * c₂ + (36 : K) * c₂ * s - (24 : K) * c₂)) / (((v₂ : K) - ((2 : K) * (v₃ : K)) + (1 : K)) * c₁ * (((9 : K) * s) - (2 : K)) * (((9 : K) * s) - (2 : K))))]⟩, ⟨2, -3, [(((-(24 : K))) / (((v₂ : K) - ((2 : K) * (v₃ : K)) + (1 : K)) * s * c₁ * c₁ * c₁ * (((9 : K) * s) - (2 : K)))), ((((252 : K) * (v₂ : K) * s - (56 : K) * (v₂ : K) - (486 : K) * (v₃ : K) * s * s + (468 : K) * (v₃ : K) * s - (80 : K) * (v₃ : K) + (162 : K) * s * s + (108 : K) * s)) / (((v₂ : K) - ((2 : K) * (v₃ : K)) + (1 : K)) * s * c₁ * c₁ * (((9 : K) * s) - (2 : K)) * (((9 : K) * s) - (2 : K))))]⟩, ⟨2, -3, [(((24 : K)) / (((v₂ : K) - ((2 : K) * (v₃ : K)) + (1 : K)) * s * c₁ * c₁ * (((9 : K) * s) - (2 : K)))), (((-(252 : K) * (v₂ : K) * s + (56 : K) * (v₂ : K) + (162 : K) * (v₃ : K) * s * s - (396 : K) * (v₃ : K) * s + (80 : K) * (v₃ : K) - (144 : K) * s)) / (((v₂ : K) - ((2 : K) * (v₃ : K)) + (1 : K)) * c₁ * s * (((9 : K) * s) - (2 : K)) * (((9 : K) * s) - (2 : K))))]⟩⟩
      ⟨⟨2, 2, [(1 : K), (((-(2 : K) * (v₂ : K) * c₁ + (19 : K) * (v₃ : K) * c₁ - (2 : K) * c₁)) / ((2 : K)))]⟩, ⟨2, 2, [(((-c₁)) / ((3 : K))), (((-(7 : K) * (v₃ : K) * c₁ * c₁)) / ((6 : K)))]⟩, ⟨2, 0, [(((2 : K)) / (c₂)), (((-(2 : K) * (v₂ : K) * c₁ + (15 : K) * (v₃ : K) * c₁ - (3 : K) * c₁)) / (c₂))]⟩, ⟨2, 0, [(((-(2 : K) * c₁)) / ((3 : K) * c₂)), (((-(v₃ : K) * c₁ * c₁)) / (c₂))]⟩⟩
      ⟨⟨2, 2, [(3 : K), ((10 : K) * (v₃ : K) * c₁)]⟩, ⟨2, 2, [(-(3 : K) * c₁), (-(6 : K) * (v₃ : K) * c₁ * c₁)]⟩, ⟨2, 1, [(((3 : K)) / ((2 : K) * c₂)), ((((5 : K) * (v₃ : K) * c₁ - c₁)) / (c₂))]⟩, ⟨2, 1, [(((-(3 : K) * c₁)) / ((2 : K) * c₂)), (((-(3 : K) * (v₃ : K) * c₁ * c₁)) / (c₂))]⟩⟩
      ⟨(-3 * v₁ + v₂ + 2 * v₃ - 2), (-2 * v₁ + v₂ + 2 * v₃ - 1), (-2 * v₁ + 2 * v₃ - 1), (-v₁ + 2 * v₃ - 1)⟩ ⟨(-v₃), (v₁ - v₃ + 1), (-v₁ - v₂ + v₃ - 1), (-v₂ + v₃ - 1)⟩ ⟨(-v₃), (v₁ - v₂ - v₃), 1, (v₁ - v₂)⟩
      ⟨⟨2, -5, [(((-(288 : K) * c₂)) / (((v₂ : K) - ((2 : K) * (v₃ : K)) + (1 : K)) * ((v₂ : K) - ((2 : K) * (v₃ : K)) + (1 : K)) * s * c₁ * c₁ * c₁ * c₁ * c₁ * (((9 : K) * s) - (2 : K)) * (((9 : K) * s) - (2 : K)))), ((((3456 : K) * (v₂ : K) * c₂ * s - (768 : K) * (v₂ : K) * c₂ - (7776 : K) * (v₃ : K) * c₂ * s * s + (26352 : K) * (v₃ : K) * c₂ * s - (5472 : K) * (v₃ : K) * c₂ + (864 : K) * c₂ * s + (576 : K) * c₂)) / (((v₂ : K) - ((2 : K) * (v₃ : K)) + (1 : K)) * ((v₂ : K) - ((2 : K) * (v₃ : K)) + (1 : K)) * s * c₁ * c₁ * c₁ * c₁ * (((9 : K) * s) - (2 : K)) * (((9 : K) * s) - (2 : K)) * (((9 : K) * s) - (2 : K))))]⟩,
       ⟨2, 2, [(((-(2 : K) * c₁)) / ((3 : K) * c₂)), ((((2 : K) * (v₂ : K) * c₁ * c₁ - (22 : K) * (v₃ : K) * c₁ * c₁ + (2 : K) * c₁ * c₁)) / ((3 : K) * c₂))]⟩,
       ⟨2, 3, [(((-(9 : K) * c₁)) / ((2 : K) * c₂)), (((-(24 : K) * (v₃ : K) * c₁ * c₁)) / (c₂))]⟩,
       ⟨2, 0, [(((-(12 : K) * c₂)) / (((v₂ : K) - ((2 : K) * (v₃ : K)) + (1 : K)) * c₁ * c₁ * c₁ * (((9 : K) * s) - (2 : K)))), ((((126 : K) * (v₂ : K) * c₂ * s - (28 : K) * (v₂ : K) * c₂ - (243 : K) * (v₃ : K) * c₂ * s * s - (126 : K) * (v₃ : K) * c₂ * s + (40 : K) * (v₃ : K) * c₂ + (72 : K) * c₂ * s)) / (((v₂ : K) - ((2 : K) * (v₃ : K)) + (1 : K)) * c₁ * c₁ * (((9 : K) * s) - (2 : K)) * (((9 : K) * s) - (2 : K))))]⟩,
       ⟨2, -1, [(((-(72 : K))) / (((v₂ : K) - ((2 : K) * (v₃ : K)) + (1 : K)) * s * c₁ * c₁ * c₁ * (((9 : K) * s) - (2 : K)))), ((((756 : K) * (v₂ : K) * s - (168 : K) * (v₂ : K) - (1458 : K) * (v₃ : K) * s * s - (756 : K) * (v₃ : K) * s + (240 : K) * (v₃ : K) + (1134 : K) * s * s + (180 : K) * s)) / (((v₂ : K) - ((2 : K) * (v₃ : K)) + (1 : K)) * s * c₁ * c₁ * (((9 : K) * s) - (2 : K)) * (((9 : K) * s) - (2 : K))))]⟩,
       ⟨2, -1, [(((36 : K)) / (((v₂ : K) - ((2 : K) * (v₃ : K)) + (1 : K)) * c₂ * c₁ * c₁ * (((9 : K) * s) - (2 : K)))), (((-(378 : K) * (v₂ : K) * s + (84 : K) * (v₂ : K) + (729 : K) * (v₃ : K) * s * s + (378 : K) * (v₃ : K) * s - (120 : K) * (v₃ : K) - (378 : K) * s + (36 : K))) / (((v₂ : K) - ((2 : K) * (v₃ : K)) + (1 : K)) * c₁ * c₂ * (((9 : K) * s) - (2 : K)) * (((9 : K) * s) - (2 : K))))]⟩,
       ⟨2, -2, [(((36 : K)) / (((v₂ : K) - ((2 : K) * (v₃ : K)) + (1 : K)) * c₂ * s * c₁ * c₁ * (((9 : K) * s) - (2 : K)))), (((-(378 : K) * (v₂ : K) * s + (84 : K) * (v₂ : K) + (243 : K) * (v₃ : K) * s * s + (486 : K) * (v₃ : K) * s - (120 : K) * (v₃ : K) - (324 : K) * s * s - (360 : K) * s + (48 : K))) / (((v₂ : K) - ((2 : K) * (v₃ : K)) + (1 : K)) * c₁ * c₂ * s * (((9 : K) * s) - (2 : K)) * (((9 : K) * s) - (2 : K))))]⟩,
       ⟨2, 1, [(((c₁ * c₁)) / (c₂ * c₂)), ((((7 : K) * (v₃ : K) * c₁ * c₁ * c₁)) / ((2 : K) * c₂ * c₂))]⟩,
       ⟨2, -1, [(((-(864 : K) * c₂)) / (((v₂ : K) - ((2 : K) * (v₃ : K)) + (1 : K)) * ((v₂ : K) - ((2 : K) * (v₃ : K)) + (1 : K)) * s * c₁ * c₁ * c₁ * c₁ * c₁ * (((9 : K) * s) - (2 : K)) * (((9 : K) * s) - (2 : K)))), ((((18144 : K) * (v₂ : K) * c₂ * s - (4032 : K) * (v₂ : K) * c₂ - (23328 : K) * (v₃ : K) * c₂ * s * s - (20736 : K) * (v₃ : K) * c₂ * s + (5760 : K) * (v₃ : K) * c₂ + (10368 : K) * c₂ * s)) / (((v₂ : K) - ((2 : K) * (v₃ : K)) + (1 : K)) * ((v₂ : K) - ((2 : K) * (v₃ : K)) + (1 : K)) * s * c₁ * c₁ * c₁ * c₁ * (((9 : K) * s) - (2 : K)) * (((9 : K) * s) - (2 : K)) * (((9 : K) * s) - (2 : K))))]⟩,
       ⟨2, 0, [(((72 : K)) / (((v₂ : K) - ((2 : K) * (v₃ : K)) + (1 : K)) * s * c₂ * c₂ * (((9 : K) * s) - (2 : K)))), (((-(756 : K) * (v₂ : K) * c₁ * s + (168 : K) * (v₂ : K) * c₁ + (486 : K) * (v₃ : K) * c₁ * s * s + (3240 : K) * (v₃ : K) * c₁ * s - (744 : K) * (v₃ : K) * c₁ - (432 : K) * c₁ * s)) / (((v₂ : K) - ((2 : K) * (v₃ : K)) + (1 : K)) * s * c₂ * c₂ * (((9 : K) * s) - (2 : K)) * (((9 : K) * s) - (2 : K))))]⟩,
       ⟨2, 1, [(((12 : K)) / (((v₂ : K) - ((2 : K) * (v₃ : K)) + (1 : K)) * c₂ * (((9 : K) * s) - (2 : K)))), (((-(126 : K) * (v₂ : K) * c₁ * s + (28 : K) * (v₂ : K) * c₁ + (81 : K) * (v₃ : K) * c₁ * s * s + (540 : K) * (v₃ : K) * c₁ * s - (124 : K) * (v₃ : K) * c₁ - (72 : K) * c₁ * s)) / (((v₂ : K) - ((2 : K) * (v₃ : K)) + (1 : K)) * c₂ * (((9 : K) * s) - (2 : K)) * (((9 : K) * s) - (2 : K))))]⟩,
       ⟨2, 2, [(((-(24 : K))) / (((v₂ : K) - ((2 : K) * (v₃ : K)) + (1 : K)) * c₁ * (((9 : K) * s) - (2 : K)))), ((((252 : K) * (v₂ : K) * s - (56 : K) * (v₂ : K) - (486 : K) * (v₃ : K) * s * s - (1008 : K) * (v₃ : K) * s + (248 : K) * (v₃ : K) + (144 : K) * s)) / (((v₂ : K) - ((2 : K) * (v₃ : K)) + (1 : K)) * (((9 : K) * s) - (2 : K)) * (((9 : K) * s) - (2 : K))))]⟩,
       ⟨2, 1, [(((24 : K)) / (((v₂ : K) - ((2 : K) * (v₃ : K)) + (1 : K)) * c₁ * s * (((9 : K) * s) - (2 : K)))), (((-(252 : K) * (v₂ : K) * s + (56 : K) * (v₂ : K) + (162 : K) * (v₃ : K) * s * s + (1080 : K) * (v₃ : K) * s - (248 : K) * (v₃ : K) + (216 : K) * s * s - (192 : K) * s)) / (((v₂ : K) - ((2 : K) * (v₃ : K)) + (1 : K)) * s * (((9 : K) * s) - (2 : K)) * (((9 : K) * s) - (2 : K))))]⟩,
       ⟨2, 0, [(((-(864 : K))) / (((v₂ : K) - ((2 : K) * (v₃ : K)) + (1 : K)) * ((v₂ : K) - ((2 : K) * (v₃ : K)) + (1 : K)) * c₂ * s * c₁ * c₁ * c₁ * (((9 : K) * s) - (2 : K)) * (((9 : K) * s) - (2 : K)))), ((((18144 : K) * (v₂ : K) * s - (4032 : K) * (v₂ : K) - (23328 : K) * (v₃ : K) * s * s - (47952 : K) * (v₃ : K) * s + (11808 : K) * (v₃ : K) + (10368 : K) * s)) / (((v₂ : K) - ((2 : K) * (v₃ : K)) + (1 : K)) * ((v₂ : K) - ((2 : K) * (v₃ : K)) + (1 : K)) * c₂ * s * c₁ * c₁ * (((9 : K) * s) - (2 : K)) * (((9 : K) * s) - (2 : K)) * (((9 : K) * s) - (2 : K))))]⟩,
       ⟨2, 0, [((((12 : K) * c₂)) / (((v₂ : K) - ((2 : K) * (v₃ : K)) + (1 : K)) * c₁ * c₁ * (((9 : K) * s) - (2 : K)))), (((-(126 : K) * (v₂ : K) * c₂ * s + (28 : K) * (v₂ : K) * c₂ + (81 : K) * (v₃ : K) * c₂ * s * s + (162 : K) * (v₃ : K) * c₂ * s - (40 : K) * (v₃ : K) * c₂ - (72 : K) * c₂ * s)) / (((v₂ : K) - ((2 : K) * (v₃ : K)) + (1 : K)) * c₁ * (((9 : K) * s) - (2 : K)) * (((9 : K) * s) - (2 : K))))]⟩,
       ⟨2, -1, [(((72 : K)) / (((v₂ : K) - ((2 : K) * (v₃ : K)) + (1 : K)) * s * c₁ * c₁ * (((9 : K) * s) - (2 : K)))), (((-(756 : K) * (v₂ : K) * s + (168 : K) * (v₂ : K) + (486 : K) * (v₃ : K) * s * s + (972 : K) * (v₃ : K) * s - (240 : K) * (v₃ : K) - (432 : K) * s)) / (((v₂ : K) - ((2 : K) * (v₃ : K)) + (1 : K)) * c₁ * s * (((9 : K) * s) - (2 : K)) * (((9 : K) * s) - (2 : K))))]⟩,
       ⟨2, 1, [((((9 : K) * (v₂ : K) * c₁ * c₁ * c₂ * s - (2 : K) * (v₂ : K) * c₁ * c₁ * c₂ - (18 : K) * (v₃ : K) * c₁ * c₁ * c₂ * s + (4 : K) * (v₃ : K) * c₁ * c₁ * c₂ + (9 : K) * c₁ * c₁ * c₂ * s - (2 : K) * c₁ * c₁ * c₂)) / ((36 : K))), ((((126 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂ * s - (28 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂ - (243 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₂ * s * s - (378 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₂ * s + (96 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₂ + (108 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂ * s * s + (174 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂ * s - (28 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂ + (486 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₂ * s * s + (252 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₂ * s - (80 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₂ - (459 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₂ * s * s - (222 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₂ * s + (40 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₂ + (108 : K) * c₁ * c₁ * c₁ * c₂ * s * s + (48 : K) * c₁ * c₁ * c₁ * c₂ * s)) / ((432 : K)))]⟩,
       ⟨2, 3, [((((9 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s * s - (2 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s - (18 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s * s + (4 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s + (9 : K) * c₁ * c₁ * c₁ * c₁ * s * s - (2 : K) * c₁ * c₁ * c₁ * c₁ * s)) / ((36 : K) * c₂)), ((((126 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (28 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s - (81 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s - (36 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s + (12 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s + (198 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (28 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s + (162 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s - (432 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s + (88 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s - (81 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s + (72 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (44 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s + (72 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s)) / ((432 : K) * c₂))]⟩,
       ⟨2, 0, [(1 : K), (((-(7 : K) * c₁ * s)) / ((4 : K)))]⟩,
       ⟨2, 0, [(1 : K), ((((2 : K) * c₁ * s - c₁)) / ((2 : K)))]⟩,
       ⟨2, 0, [(1 : K), (((-(3 : K) * c₁ * s - (2 : K) * c₁)) / ((3 : K)))]⟩,
       ⟨2, 0, [c₁, (((-(14 : K) * (v₃ : K) * c₁ * c₁ * s + (7 : K) * c₁ * c₁ * s)) / ((4 : K)))]⟩,
       ⟨1, 0, [c₂]⟩,
       ⟨1, 0, [(1 : K)]⟩,
       ⟨1, 0, [c₁]⟩,
       ⟨1, 0, [c₂]⟩,
       ⟨2, 0, [(1 : K), ((((2 : K) * (v₃ : K) * c₁ * s - (v₃ : K) * c₁)) / ((2 : K)))]⟩,
       ⟨1, 0, [c₁]⟩,
       ⟨1, 0, [c₂]⟩,
       ⟨2, 0, [(1 : K), (((-(3 : K) * (v₃ : K) * c₁ * s - (2 : K) * (v₃ : K) * c₁)) / ((3 : K)))]⟩,
       ⟨2, -1, [(((-(72 : K))) / (((v₂ : K) - ((2 : K) * (v₃ : K)) + (1 : K)) * s * c₁ * c₁ * (((9 : K) * s) - (2 : K)))), ((((756 : K) * (v₂ : K) * s - (168 : K) * (v₂ : K) + (810 : K) * (v₃ : K) * s * s - (1260 : K) * (v₃ : K) * s + (240 : K) * (v₃ : K) + (432 : K) * s)) / (((v₂ : K) - ((2 : K) * (v₃ : K)) + (1 : K)) * c₁ * s * (((9 : K) * s) - (2 : K)) * (((9 : K) * s) - (2 : K))))]⟩,
       ⟨1, -1, [(((-(72 : K) * c₂)) / (((v₂ : K) - ((2 : K) * (v₃ : K)) + (1 : K)) * s * c₁ * c₁ * c₁ * (((9 : K) * s) - (2 : K))))]⟩,
       ⟨1, -2, [((((5184 : K) * c₂)) / (((v₂ : K) - ((2 : K) * (v₃ : K)) + (1 : K)) * ((v₂ : K) - ((2 : K) * (v₃ : K)) + (1 : K)) * s * s * c₁ * c₁ * c₁ * c₁ * c₁ * (((9 : K) * s) - (2 : K)) * (((9 : K) * s) - (2 : K))))]⟩,
       ⟨1, -1, [(((36 : K)) / (((v₂ : K) - ((2 : K) * (v₃ : K)) + (1 : K)) * c₁ * c₂ * (((9 : K) * s) - (2 : K))))]⟩,
       ⟨2, 0, [(1 : K)]⟩,
       ⟨2, 1, [(((c₁ * c₁)) / (c₂ * c₂)), (((-(6 : K) * (v₃ : K) * c₁ * c₁ * c₁ * s + (17 : K) * (v₃ : K) * c₁ * c₁ * c₁)) / ((6 : K) * c₂ * c₂))]⟩,
       ⟨1, -1, [(((36 : K)) / (((v₂ : K) - ((2 : K) * (v₃ : K)) + (1 : K)) * s * c₂ * c₂ * (((9 : K) * s) - (2 : K))))]⟩,
       ⟨2, 1, [(((c₁ * c₁)) / (c₂ * c₂)), ((((7 : K) * (v₃ : K) * c₁ * c₁ * c₁)) / ((2 : K) * c₂ * c₂))]⟩,
       ⟨1, 0, [((((36 : K) * c₁)) / (((v₂ : K) - ((2 : K) * (v₃ : K)) + (1 : K)) * c₂ * c₂ * c₂ * (((9 : K) * s) - (2 : K))))]⟩,
       ⟨1, -1, [(((2592 : K)) / (((v₂ : K) - ((2 : K) * (v₃ : K)) + (1 : K)) * ((v₂ : K) - ((2 : K) * (v₃ : K)) + (1 : K)) * c₁ * s * c₂ * c₂ * c₂ * (((9 : K) * s) - (2 : K)) * (((9 : K) * s) - (2 : K))))]⟩,
       ⟨1, -1, [(((2592 : K)) / (((v₂ : K) - ((2 : K) * (v₃ : K)) + (1 : K)) * ((v₂ : K) - ((2 : K) * (v₃ : K)) + (1 : K)) * c₁ * s * c₂ * c₂ * c₂ * (((9 : K) * s) - (2 : K)) * (((9 : K) * s) - (2 : K))))]⟩,
       ⟨1, -1, [(((2592 : K)) / (((v₂ : K) - ((2 : K) * (v₃ : K)) + (1 : K)) * ((v₂ : K) - ((2 : K) * (v₃ : K)) + (1 : K)) * c₁ * s * c₂ * c₂ * c₂ * (((9 : K) * s) - (2 : K)) * (((9 : K) * s) - (2 : K))))]⟩,
       ⟨1, 1, [(((-(12 : K) * (v₃ : K) * c₁)) / (((v₂ : K) - ((2 : K) * (v₃ : K)) + (1 : K)) * s * c₂ * c₂ * (((9 : K) * s) - (2 : K))))]⟩,
       ⟨1, 1, [(((-(12 : K) * (v₃ : K) * c₁)) / (((v₂ : K) - ((2 : K) * (v₃ : K)) + (1 : K)) * s * c₂ * c₂ * (((9 : K) * s) - (2 : K))))]⟩,
       ⟨1, 0, [(-(1 : K))]⟩,
       ⟨1, 0, [(-(1 : K))]⟩,
       ⟨1, 2, [((((9 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₂ * s - (2 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₂ - (18 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₂ * s + (4 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₂ + (9 : K) * (v₃ : K) * c₁ * c₁ * c₂ * s - (2 : K) * (v₃ : K) * c₁ * c₁ * c₂)) / ((216 : K)))]⟩,
       ⟨1, 0, [(-(1 : K))]⟩,
       ⟨1, 0, [(-(1 : K))]⟩,
       ⟨1, -2, [(((216 : K)) / (((v₂ : K) - ((2 : K) * (v₃ : K)) + (1 : K)) * c₂ * (v₃ : K) * c₁ * c₁ * (((9 : K) * s) - (2 : K))))]⟩,
       ⟨⟨1, 0, [((((12 : K) * c₂)) / (((v₂ : K) - ((2 : K) * (v₃ : K)) + (1 : K)) * c₁ * c₁ * c₁ * (((9 : K) * s) - (2 : K))))]⟩, ⟨1, 0, [(((-(12 : K) * c₂)) / (((v₂ : K) - ((2 : K) * (v₃ : K)) + (1 : K)) * c₁ * c₁ * (((9 : K) * s) - (2 : K))))]⟩, ⟨1, -1, [(((72 : K)) / (((v₂ : K) - ((2 : K) * (v₃ : K)) + (1 : K)) * s * c₁ * c₁ * c₁ * (((9 : K) * s) - (2 : K))))]⟩, ⟨1, -1, [(((-(72 : K))) / (((v₂ : K) - ((2 : K) * (v₃ : K)) + (1 : K)) * s * c₁ * c₁ * (((9 : K) * s) - (2 : K))))]⟩⟩,
       ⟨⟨1, 0, [(-(1 : K))]⟩, ⟨1, -1, [(((-(6 : K))) / ((v₃ : K)))]⟩, ⟨1, -1, [(((36 : K)) / (((v₂ : K) - ((2 : K) * (v₃ : K)) + (1 : K)) * c₂ * c₁ * c₁ * (((9 : K) * s) - (2 : K))))]⟩, ⟨1, -2, [(((216 : K)) / (((v₂ : K) - ((2 : K) * (v₃ : K)) + (1 : K)) * c₂ * (v₃ : K) * c₁ * c₁ * (((9 : K) * s) - (2 : K))))]⟩⟩,
       ⟨⟨1, 0, [(-(1 : K))]⟩, ⟨1, 3, [(((-(9 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s * s + (2 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s + (18 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s * s - (4 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s - (9 : K) * c₁ * c₁ * c₁ * c₁ * s * s + (2 : K) * c₁ * c₁ * c₁ * c₁ * s)) / ((36 : K) * c₂))]⟩, ⟨1, 0, [(((v₃ : K)) / ((6 : K) * s))]⟩, ⟨1, 3, [((((9 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s - (2 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ - (18 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s + (4 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ + (9 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s - (2 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁)) / ((216 : K) * c₂))]⟩⟩⟩ := by
  dsimp (config := { zeta := true, beta := true, iota := true, proj := true }) only [B1StepStgCond]
  try generalize h__d1 : ((v₂ : K) - ((2 : K) * (v₃ : K)) + (1 : K)) = d__1 at *
  try generalize h__d3 : (((9 : K) * s) - (2 : K)) = d__3 at *
  refine ⟨⟨by omega, by omega, by omega, by omega, by omega, by omega,
      by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
      by omega, by omega, by omega, by omega⟩,
     ⟨by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero ((by norm_num : (-72 : K) ≠ 0)) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hv_nz1) hs) hc1) hc1) hc1) hs_nz1))⟩, by b1_jp,
      (by b1_om), by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero ((by norm_num : (36 : K) ≠ 0)) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hv_nz1) hc2) hs) hc1) hc1) hs_nz1))⟩, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero ((by norm_num : (24 : K) ≠ 0)) (mul_ne_zero (mul_ne_zero (mul_ne_zero (hv_nz1) hc1) hs) hs_nz1))⟩, by b1_jp,
      (by b1_om), by b1_jp⟩,
     ⟨⟨by b1_om, by b1_nz_goal (div_ne_zero ((by norm_num : (-864 : K) ≠ 0)) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hv_nz1) hv_nz1) hc2) hs) hc1) hc1) hc1) hs_nz1) hs_nz1)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero ((by norm_num : (-864 : K) ≠ 0)) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hv_nz1) hv_nz1) hc2) hs) hc1) hc1) hc1) hs_nz1) hs_nz1)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero ((by norm_num : (-864 : K) ≠ 0)) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hv_nz1) hv_nz1) hc2) hs) hc1) hc1) hc1) hs_nz1) hs_nz1)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero ((by norm_num : (-864 : K) ≠ 0)) hc2) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hv_nz1) hv_nz1) hs) hc1) hc1) hc1) hc1) hc1) hs_nz1) hs_nz1)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero ((by norm_num : (-864 : K) ≠ 0)) hc2) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hv_nz1) hv_nz1) hs) hc1) hc1) hc1) hc1) hc1) hs_nz1) hs_nz1)), by b1_om, by b1_om, by b1_eq⟩,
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
      ⟨by b1_om, by b1_om, by b1_om, by b1_zto, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-12 : K) ≠ 0)) hc1) hv_nz2) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hv_nz1) hs) hc2) hc2) hs_nz1))⟩, by b1_jp,
      (by b1_om), by b1_jp⟩,
     ⟨⟨by b1_om, by b1_nz_goal (div_ne_zero ((by norm_num : (-2592 : K) ≠ 0)) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hv_nz1) hv_nz1) hc1) hs) hc2) hc2) hc2) hs_nz1) hs_nz1)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero ((by norm_num : (-2592 : K) ≠ 0)) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hv_nz1) hv_nz1) hc1) hs) hc2) hc2) hc2) hs_nz1) hs_nz1)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero ((by norm_num : (-2592 : K) ≠ 0)) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hv_nz1) hv_nz1) hc1) hs) hc2) hc2) hc2) hs_nz1) hs_nz1)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (by norm_num : (-1 : K) ≠ 0), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (by norm_num : (-1 : K) ≠ 0), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hv_nz1) hc2) hv_nz2) hc1) hc1) hs_nz1) ((by norm_num : (216 : K) ≠ 0))), by b1_om, by b1_om, by b1_eq⟩,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp⟩⟩

set_option maxHeartbeats 6000000 in
theorem classB1_cHD3_Bp_gt2_norm {K : Type u} [Field K] [CharZero K]
    {F₀ F₁ F₂ F₃ : RatFunc K} {v₁ v₂ v₃ : ℤ} {c₁ c₂ : K}
    (hc1 : c₁ ≠ 0) (hc2 : c₂ ≠ 0)
    (hF₀ : HasOrdVal F₀ 0 1) (hF₁ : HasOrdVal F₁ v₁ c₁)
    (hF₂ : HasOrdVal F₂ v₂ c₂) (hF₃ : HasOrdVal F₃ v₃ 1)
    (hv1 : v₁ = 2 * v₃ - 1) (hv2 : 0 ≤ v₂) (hv3 : v₃ ≤ -1) (hcmp : 2 * v₂ + v₃ + 2 < 0) :
    B1NormGoal F₀ F₁ F₂ F₃ := by
  rw [hv1] at hF₁
  have hv_nz1 : ((v₂ : K) - ((2 : K) * (v₃ : K)) + (1 : K)) ≠ 0 := by
    have heq : ((v₂ : K) - ((2 : K) * (v₃ : K)) + (1 : K)) = (((v₂ - ((2 : ℤ) * v₃) + (1 : ℤ)) : ℤ) : K) := by push_cast; ring
    rw [heq]; exact Int.cast_ne_zero.mpr (by omega)
  have hv_nz2 : (v₃ : K) ≠ 0 := by
    have heq : (v₃ : K) = ((v₃ : ℤ) : K) := rfl
    rw [heq]; exact Int.cast_ne_zero.mpr (by omega)
  let sP0 : Polynomial K := polyOfList [(-2 : K), (9 : K)]
  obtain ⟨s, hs, hs_all⟩ := exists_ne_zero_eval_ne_zero [sP0] (by
    intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    subst hp
    exact poly_ne_zero_of_coeff 0 (by rw [polyOfList_coeff]; dsimp [listCoeff, List.getD]; exact (by norm_num : (-2 : K) ≠ 0)))
  have hs_nz1 : (((9 : K) * s) - (2 : K)) ≠ 0 := by
    have hev := hs_all sP0 (by simp)
    convert hev using 1; simp only [sP0, polyOfList, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_zero]; ring
  have hcM0 := cHD3_Bp_gt2_M0_cond v₁ v₂ v₃ hc1 hc2 hs hv1 hv2 hv3 hcmp hv_nz1 hv_nz2 hs_nz1
  have hM0 := mkB1CurveBlockD_xtK hF₀ hF₁ hF₂ hF₃ 5 (by b1_om) (-v₂) (-v₁ - 1) 1 (by b1_om) 0 1
    (C_k := (((1 : K)) / (c₂))) (A_k := s) (div_ne_zero ((by norm_num : (1 : K) ≠ 0)) (hc2)) hs (.XE (.TE 0)) (.XL) hcM0.1 hcM0.2.1
    (v₁ - v₂) 0 _ _ (by b1_om) (by b1_om) hcM0.2.2.1 hcM0.2.2.2
  have hcM1 := cHD3_Bp_gt2_M1_cond v₁ v₂ v₃ hc1 hc2 hs hv1 hv2 hv3 hcmp hv_nz1 hv_nz2 hs_nz1
  have hM1 := mkB1CurveBlockD_xtK hF₀ hF₁ hF₂ hF₃ 5 (by b1_om) (-v₂) (-v₁ - 1) 1 (by b1_om) 0 1
    (C_k := (((2 : K)) / (c₂))) (A_k := (1 : K)) (div_ne_zero ((by norm_num : (2 : K) ≠ 0)) (hc2)) (by norm_num : (1 : K) ≠ 0) (.XE (.TE 0)) (.XL) hcM1.1 hcM1.2.1
    (v₁ - v₂) 0 _ _ (by b1_om) (by b1_om) hcM1.2.2.1 hcM1.2.2.2
  have hcM2 := cHD3_Bp_gt2_M2_cond v₁ v₂ v₃ hc1 hc2 hs hv1 hv2 hv3 hcmp hv_nz1 hv_nz2 hs_nz1
  have hM2 := mkB1CurveBlockD_xtK hF₀ hF₁ hF₂ hF₃ 5 (by b1_om) (-v₂) (-v₁ - 1) 1 (by b1_om) 0 1
    (C_k := (((1 : K)) / (c₂))) (A_k := (2 : K)) (div_ne_zero ((by norm_num : (1 : K) ≠ 0)) (hc2)) (by norm_num : (2 : K) ≠ 0) (.XE (.TE 0)) (.XL) hcM2.1 hcM2.2.1
    (v₁ - v₂) 0 _ _ (by b1_om) (by b1_om) hcM2.2.2.1 hcM2.2.2.2
  have hcM3 := cHD3_Bp_gt2_M3_cond v₁ v₂ v₃ hc1 hc2 hs hv1 hv2 hv3 hcmp hv_nz1 hv_nz2 hs_nz1
  have hM3 := mkB1CurveBlockD_xtK hF₀ hF₁ hF₂ hF₃ 5 (by b1_om) (-v₂) (-v₁ - 1) 1 (by b1_om) 0 1
    (C_k := (((3 : K)) / (c₂))) (A_k := (1 : K)) (div_ne_zero ((by norm_num : (3 : K) ≠ 0)) (hc2)) (by norm_num : (1 : K) ≠ 0) (.XE (.TE 0)) (.XL) hcM3.1 hcM3.2.1
    (v₁ - v₂) 0 _ _ (by b1_om) (by b1_om) hcM3.2.2.1 hcM3.2.2.2
  have hcM4 := cHD3_Bp_gt2_M4_cond v₁ v₂ v₃ hc1 hc2 hs hv1 hv2 hv3 hcmp hv_nz1 hv_nz2 hs_nz1
  have hM4 := mkB1CurveBlockD_xtK hF₀ hF₁ hF₂ hF₃ 5 (by b1_om) (-v₂) (-v₁ - 1) 1 (by b1_om) 0 1
    (C_k := (((1 : K)) / (c₂))) (A_k := (3 : K)) (div_ne_zero ((by norm_num : (1 : K) ≠ 0)) (hc2)) (by norm_num : (3 : K) ≠ 0) (.XE (.TE 0)) (.XL) hcM4.1 hcM4.2.1
    (v₁ - v₂) 0 _ _ (by b1_om) (by b1_om) hcM4.2.2.1 hcM4.2.2.2
  have hcM5 := cHD3_Bp_gt2_M5_cond v₁ v₂ v₃ hc1 hc2 hs hv1 hv2 hv3 hcmp hv_nz1 hv_nz2 hs_nz1
  have hM5 := mkB1CurveBlockD_xtK hF₀ hF₁ hF₂ hF₃ 5 (by b1_om) (-v₂) (-v₁ - 1) 1 (by b1_om) 0 1
    (C_k := (((2 : K)) / (c₂))) (A_k := (3 : K)) (div_ne_zero ((by norm_num : (2 : K) ≠ 0)) (hc2)) (by norm_num : (3 : K) ≠ 0) (.XE (.TE 0)) (.XL) hcM5.1 hcM5.2.1
    (v₁ - v₂) 0 _ _ (by b1_om) (by b1_om) hcM5.2.2.1 hcM5.2.2.2
  have hL0 := b1_step_ord_xt_staged hF₀ hF₁ hF₂ hF₃ hM0.2.2 hM1.2.2 hM2.2.2 _ _ _ _ _ (cHD3_Bp_gt2_L0_cond v₁ v₂ v₃ hc1 hc2 hs hv1 hv2 hv3 hcmp hv_nz1 hv_nz2 hs_nz1)
  have hL1 := b1_step_ord_xt_staged hF₀ hF₁ hF₂ hF₃ hL0.2.1 hM3.2.2 hM4.2.2 _ _ _ _ _ (cHD3_Bp_gt2_L1_cond v₁ v₂ v₃ hc1 hc2 hs hv1 hv2 hv3 hcmp hv_nz1 hv_nz2 hs_nz1)
  have hL2 := b1_step_ord_xt_staged hF₀ hF₁ hF₂ hF₃ hL0.2.2.1 hL1.2.2.1 hM5.2.2 _ _ _ _ _ (cHD3_Bp_gt2_L2_cond v₁ v₂ v₃ hc1 hc2 hs hv1 hv2 hv3 hcmp hv_nz1 hv_nz2 hs_nz1)
  have hL3 := b1_step_ord_xt_staged hF₀ hF₁ hF₂ hF₃ hL0.2.2.2 hL1.2.2.2 hL2.2.2.2 _ _ _ _ _ (cHD3_Bp_gt2_L3_cond v₁ v₂ v₃ hc1 hc2 hs hv1 hv2 hv3 hcmp hv_nz1 hv_nz2 hs_nz1)
  have hR0 := b1_step_ord_xt_staged hF₀ hF₁ hF₂ hF₃ hM2.2.2 hM4.2.2 hM5.2.2 _ _ _ _ _ (cHD3_Bp_gt2_R0_cond v₁ v₂ v₃ hc1 hc2 hs hv1 hv2 hv3 hcmp hv_nz1 hv_nz2 hs_nz1)
  have hR1 := b1_step_ord_xt_staged hF₀ hF₁ hF₂ hF₃ hM1.2.2 hM3.2.2 hR0.2.2.2 _ _ _ _ _ (cHD3_Bp_gt2_R1_cond v₁ v₂ v₃ hc1 hc2 hs hv1 hv2 hv3 hcmp hv_nz1 hv_nz2 hs_nz1)
  have hR2 := b1_step_ord_xt_staged hF₀ hF₁ hF₂ hF₃ hM0.2.2 hR1.2.2.1 hR0.2.2.1 _ _ _ _ _ (cHD3_Bp_gt2_R2_cond v₁ v₂ v₃ hc1 hc2 hs hv1 hv2 hv3 hcmp hv_nz1 hv_nz2 hs_nz1)
  have hR3 := b1_step_ord_xt_staged hF₀ hF₁ hF₂ hF₃ hR2.2.1 hR1.2.1 hR0.2.1 _ _ _ _ _ (cHD3_Bp_gt2_R3_cond v₁ v₂ v₃ hc1 hc2 hs hv1 hv2 hv3 hcmp hv_nz1 hv_nz2 hs_nz1)
  refine finish_xt_chamber ⟨hM0.1, hM0.2.1⟩ ⟨hM1.1, hM1.2.1⟩ ⟨hM2.1, hM2.2.1⟩
    ⟨hM3.1, hM3.2.1⟩ ⟨hM4.1, hM4.2.1⟩ ⟨hM5.1, hM5.2.1⟩
    hL0.1 hL1.1 hL2.1 hL3.1 hR0.1 hR1.1 hR2.1 hR3.1 1 1 0 ?_
  simp only [leftPath, rightPath, step₁₂₃, step₁₂₄, step₁₃₄, step₂₃₄, onTriple, readTriple,
    Function.update_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Fin.isValue, Fin.reduceEq, ↓reduceIte]
  exact pgl2_of_ord_neK hL2.2.1 hR3.2.2.1 1 0 (by dsimp; omega)

end IntegrableSystems.Simplex.ThreeFold.ClassB1GenDH6a
