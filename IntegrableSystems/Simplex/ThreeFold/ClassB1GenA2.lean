module

public import IntegrableSystems.Simplex.ThreeFold.ClassB1Staged

@[expose] public section

namespace IntegrableSystems.Simplex.ThreeFold.ClassB1GenA2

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
    Int.reduceSub, Int.reduceNeg, Int.reduceAdd, Int.reduceToNat, Int.toNat_zero, Int.toNat_one, Nat.cast_zero, add_zero, zero_add,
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
private theorem c1a_Bp_mid_M0_cond {K : Type u} [Field K] [CharZero K]
    (v₁ v₂ v₃ : ℤ) {c₁ c₂ s : K}
    (hc1 : c₁ ≠ 0) (hc2 : c₂ ≠ 0) (hs : s ≠ 0)
    (hv2 : 0 ≤ v₂)
    (hlo : v₂ < v₁ - v₃)
    (hhi : v₁ - v₃ < 2 * v₂ + 1)
    (hneq : v₁ ≠ v₂)
    (hha : 2 * v₁ - v₂ - v₃ + 1 ≠ 0)
    (hv_nz1 : (((2 : K) * (v₁ : K)) - (v₂ : K) - (v₃ : K) + (1 : K)) ≠ 0)
    (hv_nz2 : ((v₁ : K) - (v₂ : K)) ≠ 0)
    (hv_nz3 : ((v₁ : K) - (v₂ : K) - (v₃ : K)) ≠ 0)
    (hs_nz1 : (((36 : K) * s) + (19 : K)) ≠ 0)
    (hs_nz2 : (((76 : K) * (s * s) * (v₁ : K)) - ((76 : K) * (s * s) * (v₂ : K)) + ((162 : K) * s * (v₁ : K)) - ((81 : K) * s * (v₂ : K)) - ((81 : K) * s * (v₃ : K)) + ((81 : K) * s) + ((81 : K) * (v₁ : K)) - ((81 : K) * (v₂ : K)) - ((81 : K) * (v₃ : K))) ≠ 0)
    (hs_nz3 : (s + (1 : K)) ≠ 0)
    (hs_nz4 : (s - (2 : K)) ≠ 0)
    (hs_nz5 : (s - (3 : K)) ≠ 0) :
    XTCondQ (.XL) (-v₂ + v₃ - 1) ((v₁) * 1 + (-v₂)) ⟨4, 1, [((c₁) / (c₂))]⟩ ⟨4, 0, [(c₁) * ((((1 : K)) / (c₂)))]⟩ ∧
    XTCondQ (.XE (.TE 0)) (match (.XL : XTMode) with | .XL => (-v₂ + v₃ - 1) | .XR => (v₁) * 1 + (-v₂) | .XE _ => (-v₂ + v₃ - 1)) ((v₂) * 1 + (-v₂) + (-v₂ + v₃ - 1))
      (xtAddJ (.XL) ⟨4, 1, [((c₁) / (c₂))]⟩ ⟨4, 0, [(c₁) * ((((1 : K)) / (c₂)))]⟩) ⟨4, 0 + 1, [c₂ * ((((1 : K)) / (c₂))) * (((c₁) / (c₂)))]⟩ ∧
    JPDivOK (jpNeg (xtAddJ (.XE (.TE 0)) (xtAddJ (.XL) ⟨4, 1, [((c₁) / (c₂))]⟩ ⟨4, 0, [(c₁) * ((((1 : K)) / (c₂)))]⟩) ⟨4, 0 + 1, [c₂ * ((((1 : K)) / (c₂))) * (((c₁) / (c₂)))]⟩)) ⟨4, 1, [((c₁) / (c₂))]⟩ ⟨3, 0, [(-(2 : K))]⟩ ∧
    JPDivOK (jpMul ⟨3, 0, [(-(2 : K))]⟩ ⟨4, 1, [((c₁) / (c₂))]⟩) ⟨4, 0, [(((1 : K)) / (c₂))]⟩ ⟨2, 1, [(-(2 : K) * c₁)]⟩ := by
  try generalize h__d5 : (((76 : K) * (s * s) * (v₁ : K)) - ((76 : K) * (s * s) * (v₂ : K)) + ((162 : K) * s * (v₁ : K)) - ((81 : K) * s * (v₂ : K)) - ((81 : K) * s * (v₃ : K)) + ((81 : K) * s) + ((81 : K) * (v₁ : K)) - ((81 : K) * (v₂ : K)) - ((81 : K) * (v₃ : K))) = d__5 at *
  try generalize h__d1 : (((2 : K) * (v₁ : K)) - (v₂ : K) - (v₃ : K) + (1 : K)) = d__1 at *
  try generalize h__d3 : ((v₁ : K) - (v₂ : K) - (v₃ : K)) = d__3 at *
  try generalize h__d4 : (((36 : K) * s) + (19 : K)) = d__4 at *
  try generalize h__d2 : ((v₁ : K) - (v₂ : K)) = d__2 at *
  try generalize h__d6 : (s + (1 : K)) = d__6 at *
  try generalize h__d7 : (s - (2 : K)) = d__7 at *
  try generalize h__d8 : (s - (3 : K)) = d__8 at *
  refine ⟨(by b1_om), ⟨by b1_om, by b1_om, by b1_om, by b1_zto, by b1_nz_goal (div_ne_zero (mul_ne_zero ((by norm_num : (2 : K) ≠ 0)) hc1) (hc2))⟩,
    ⟨by b1_om, by b1_nz_goal (div_ne_zero (hc1) (hc2)), by b1_om, by b1_om, by b1_eq⟩,
    ⟨by b1_om, by b1_nz_goal (div_ne_zero ((by norm_num : (1 : K) ≠ 0)) (hc2)), by b1_om, by b1_om, by b1_eq⟩⟩

set_option linter.unusedVariables false in
private theorem c1a_Bp_mid_M1_cond {K : Type u} [Field K] [CharZero K]
    (v₁ v₂ v₃ : ℤ) {c₁ c₂ s : K}
    (hc1 : c₁ ≠ 0) (hc2 : c₂ ≠ 0) (hs : s ≠ 0)
    (hv2 : 0 ≤ v₂)
    (hlo : v₂ < v₁ - v₃)
    (hhi : v₁ - v₃ < 2 * v₂ + 1)
    (hneq : v₁ ≠ v₂)
    (hha : 2 * v₁ - v₂ - v₃ + 1 ≠ 0)
    (hv_nz1 : (((2 : K) * (v₁ : K)) - (v₂ : K) - (v₃ : K) + (1 : K)) ≠ 0)
    (hv_nz2 : ((v₁ : K) - (v₂ : K)) ≠ 0)
    (hv_nz3 : ((v₁ : K) - (v₂ : K) - (v₃ : K)) ≠ 0)
    (hs_nz1 : (((36 : K) * s) + (19 : K)) ≠ 0)
    (hs_nz2 : (((76 : K) * (s * s) * (v₁ : K)) - ((76 : K) * (s * s) * (v₂ : K)) + ((162 : K) * s * (v₁ : K)) - ((81 : K) * s * (v₂ : K)) - ((81 : K) * s * (v₃ : K)) + ((81 : K) * s) + ((81 : K) * (v₁ : K)) - ((81 : K) * (v₂ : K)) - ((81 : K) * (v₃ : K))) ≠ 0)
    (hs_nz3 : (s + (1 : K)) ≠ 0)
    (hs_nz4 : (s - (2 : K)) ≠ 0)
    (hs_nz5 : (s - (3 : K)) ≠ 0) :
    XTCondQ (.XL) (-v₂ + v₃ - 1) ((v₁) * 1 + (-v₂)) ⟨4, 1, [((c₁) / (c₂))]⟩ ⟨4, 0, [(c₁) * ((((2 : K)) / (c₂)))]⟩ ∧
    XTCondQ (.XE (.TE 0)) (match (.XL : XTMode) with | .XL => (-v₂ + v₃ - 1) | .XR => (v₁) * 1 + (-v₂) | .XE _ => (-v₂ + v₃ - 1)) ((v₂) * 1 + (-v₂) + (-v₂ + v₃ - 1))
      (xtAddJ (.XL) ⟨4, 1, [((c₁) / (c₂))]⟩ ⟨4, 0, [(c₁) * ((((2 : K)) / (c₂)))]⟩) ⟨4, 0 + 1, [c₂ * ((((2 : K)) / (c₂))) * (((c₁) / (c₂)))]⟩ ∧
    JPDivOK (jpNeg (xtAddJ (.XE (.TE 0)) (xtAddJ (.XL) ⟨4, 1, [((c₁) / (c₂))]⟩ ⟨4, 0, [(c₁) * ((((2 : K)) / (c₂)))]⟩) ⟨4, 0 + 1, [c₂ * ((((2 : K)) / (c₂))) * (((c₁) / (c₂)))]⟩)) ⟨4, 1, [((c₁) / (c₂))]⟩ ⟨4, 0, [(-(3 : K))]⟩ ∧
    JPDivOK (jpMul ⟨4, 0, [(-(3 : K))]⟩ ⟨4, 1, [((c₁) / (c₂))]⟩) ⟨4, 0, [(((2 : K)) / (c₂))]⟩ ⟨4, 1, [(((-(3 : K) * c₁)) / ((2 : K)))]⟩ := by
  try generalize h__d5 : (((76 : K) * (s * s) * (v₁ : K)) - ((76 : K) * (s * s) * (v₂ : K)) + ((162 : K) * s * (v₁ : K)) - ((81 : K) * s * (v₂ : K)) - ((81 : K) * s * (v₃ : K)) + ((81 : K) * s) + ((81 : K) * (v₁ : K)) - ((81 : K) * (v₂ : K)) - ((81 : K) * (v₃ : K))) = d__5 at *
  try generalize h__d1 : (((2 : K) * (v₁ : K)) - (v₂ : K) - (v₃ : K) + (1 : K)) = d__1 at *
  try generalize h__d3 : ((v₁ : K) - (v₂ : K) - (v₃ : K)) = d__3 at *
  try generalize h__d4 : (((36 : K) * s) + (19 : K)) = d__4 at *
  try generalize h__d2 : ((v₁ : K) - (v₂ : K)) = d__2 at *
  try generalize h__d6 : (s + (1 : K)) = d__6 at *
  try generalize h__d7 : (s - (2 : K)) = d__7 at *
  try generalize h__d8 : (s - (3 : K)) = d__8 at *
  refine ⟨(by b1_om), ⟨by b1_om, by b1_om, by b1_om, by b1_zto, by b1_nz_goal (div_ne_zero (mul_ne_zero ((by norm_num : (3 : K) ≠ 0)) hc1) (hc2))⟩,
    ⟨by b1_om, by b1_nz_goal (div_ne_zero (hc1) (hc2)), by b1_om, by b1_om, by b1_eq⟩,
    ⟨by b1_om, by b1_nz_goal (div_ne_zero ((by norm_num : (2 : K) ≠ 0)) (hc2)), by b1_om, by b1_om, by b1_eq⟩⟩

set_option linter.unusedVariables false in
private theorem c1a_Bp_mid_M2_cond {K : Type u} [Field K] [CharZero K]
    (v₁ v₂ v₃ : ℤ) {c₁ c₂ s : K}
    (hc1 : c₁ ≠ 0) (hc2 : c₂ ≠ 0) (hs : s ≠ 0)
    (hv2 : 0 ≤ v₂)
    (hlo : v₂ < v₁ - v₃)
    (hhi : v₁ - v₃ < 2 * v₂ + 1)
    (hneq : v₁ ≠ v₂)
    (hha : 2 * v₁ - v₂ - v₃ + 1 ≠ 0)
    (hv_nz1 : (((2 : K) * (v₁ : K)) - (v₂ : K) - (v₃ : K) + (1 : K)) ≠ 0)
    (hv_nz2 : ((v₁ : K) - (v₂ : K)) ≠ 0)
    (hv_nz3 : ((v₁ : K) - (v₂ : K) - (v₃ : K)) ≠ 0)
    (hs_nz1 : (((36 : K) * s) + (19 : K)) ≠ 0)
    (hs_nz2 : (((76 : K) * (s * s) * (v₁ : K)) - ((76 : K) * (s * s) * (v₂ : K)) + ((162 : K) * s * (v₁ : K)) - ((81 : K) * s * (v₂ : K)) - ((81 : K) * s * (v₃ : K)) + ((81 : K) * s) + ((81 : K) * (v₁ : K)) - ((81 : K) * (v₂ : K)) - ((81 : K) * (v₃ : K))) ≠ 0)
    (hs_nz3 : (s + (1 : K)) ≠ 0)
    (hs_nz4 : (s - (2 : K)) ≠ 0)
    (hs_nz5 : (s - (3 : K)) ≠ 0) :
    XTCondQ (.XL) (-v₂ + v₃ - 1) ((v₁) * 1 + (-v₂)) ⟨4, 1, [((((2 : K) * c₁)) / (c₂))]⟩ ⟨4, 0, [(c₁) * ((((1 : K)) / (c₂)))]⟩ ∧
    XTCondQ (.XE (.TE 0)) (match (.XL : XTMode) with | .XL => (-v₂ + v₃ - 1) | .XR => (v₁) * 1 + (-v₂) | .XE _ => (-v₂ + v₃ - 1)) ((v₂) * 1 + (-v₂) + (-v₂ + v₃ - 1))
      (xtAddJ (.XL) ⟨4, 1, [((((2 : K) * c₁)) / (c₂))]⟩ ⟨4, 0, [(c₁) * ((((1 : K)) / (c₂)))]⟩) ⟨4, 0 + 1, [c₂ * ((((1 : K)) / (c₂))) * (((((2 : K) * c₁)) / (c₂)))]⟩ ∧
    JPDivOK (jpNeg (xtAddJ (.XE (.TE 0)) (xtAddJ (.XL) ⟨4, 1, [((((2 : K) * c₁)) / (c₂))]⟩ ⟨4, 0, [(c₁) * ((((1 : K)) / (c₂)))]⟩) ⟨4, 0 + 1, [c₂ * ((((1 : K)) / (c₂))) * (((((2 : K) * c₁)) / (c₂)))]⟩)) ⟨4, 1, [((((2 : K) * c₁)) / (c₂))]⟩ ⟨4, 0, [(-(2 : K))]⟩ ∧
    JPDivOK (jpMul ⟨4, 0, [(-(2 : K))]⟩ ⟨4, 1, [((((2 : K) * c₁)) / (c₂))]⟩) ⟨4, 0, [(((1 : K)) / (c₂))]⟩ ⟨4, 1, [(-(4 : K) * c₁)]⟩ := by
  try generalize h__d5 : (((76 : K) * (s * s) * (v₁ : K)) - ((76 : K) * (s * s) * (v₂ : K)) + ((162 : K) * s * (v₁ : K)) - ((81 : K) * s * (v₂ : K)) - ((81 : K) * s * (v₃ : K)) + ((81 : K) * s) + ((81 : K) * (v₁ : K)) - ((81 : K) * (v₂ : K)) - ((81 : K) * (v₃ : K))) = d__5 at *
  try generalize h__d1 : (((2 : K) * (v₁ : K)) - (v₂ : K) - (v₃ : K) + (1 : K)) = d__1 at *
  try generalize h__d3 : ((v₁ : K) - (v₂ : K) - (v₃ : K)) = d__3 at *
  try generalize h__d4 : (((36 : K) * s) + (19 : K)) = d__4 at *
  try generalize h__d2 : ((v₁ : K) - (v₂ : K)) = d__2 at *
  try generalize h__d6 : (s + (1 : K)) = d__6 at *
  try generalize h__d7 : (s - (2 : K)) = d__7 at *
  try generalize h__d8 : (s - (3 : K)) = d__8 at *
  refine ⟨(by b1_om), ⟨by b1_om, by b1_om, by b1_om, by b1_zto, by b1_nz_goal (div_ne_zero (mul_ne_zero ((by norm_num : (4 : K) ≠ 0)) hc1) (hc2))⟩,
    ⟨by b1_om, by b1_nz_goal (div_ne_zero ((by have h_fac : ((2 : K) * c₁) = (2 : K) * c₁ := (by ring); rw [h_fac]; exact mul_ne_zero ((by norm_num : (2 : K) ≠ 0)) hc1 : ((2 : K) * c₁) ≠ 0)) (hc2)), by b1_om, by b1_om, by b1_eq⟩,
    ⟨by b1_om, by b1_nz_goal (div_ne_zero ((by norm_num : (1 : K) ≠ 0)) (hc2)), by b1_om, by b1_om, by b1_eq⟩⟩

set_option linter.unusedVariables false in
private theorem c1a_Bp_mid_M3_cond {K : Type u} [Field K] [CharZero K]
    (v₁ v₂ v₃ : ℤ) {c₁ c₂ s : K}
    (hc1 : c₁ ≠ 0) (hc2 : c₂ ≠ 0) (hs : s ≠ 0)
    (hv2 : 0 ≤ v₂)
    (hlo : v₂ < v₁ - v₃)
    (hhi : v₁ - v₃ < 2 * v₂ + 1)
    (hneq : v₁ ≠ v₂)
    (hha : 2 * v₁ - v₂ - v₃ + 1 ≠ 0)
    (hv_nz1 : (((2 : K) * (v₁ : K)) - (v₂ : K) - (v₃ : K) + (1 : K)) ≠ 0)
    (hv_nz2 : ((v₁ : K) - (v₂ : K)) ≠ 0)
    (hv_nz3 : ((v₁ : K) - (v₂ : K) - (v₃ : K)) ≠ 0)
    (hs_nz1 : (((36 : K) * s) + (19 : K)) ≠ 0)
    (hs_nz2 : (((76 : K) * (s * s) * (v₁ : K)) - ((76 : K) * (s * s) * (v₂ : K)) + ((162 : K) * s * (v₁ : K)) - ((81 : K) * s * (v₂ : K)) - ((81 : K) * s * (v₃ : K)) + ((81 : K) * s) + ((81 : K) * (v₁ : K)) - ((81 : K) * (v₂ : K)) - ((81 : K) * (v₃ : K))) ≠ 0)
    (hs_nz3 : (s + (1 : K)) ≠ 0)
    (hs_nz4 : (s - (2 : K)) ≠ 0)
    (hs_nz5 : (s - (3 : K)) ≠ 0) :
    XTCondQ (.XL) (-v₂ + v₃ - 1) ((v₁) * 1 + (-v₂)) ⟨4, 1, [((c₁) / (c₂))]⟩ ⟨4, 0, [(c₁) * ((((3 : K)) / (c₂)))]⟩ ∧
    XTCondQ (.XE (.TE 0)) (match (.XL : XTMode) with | .XL => (-v₂ + v₃ - 1) | .XR => (v₁) * 1 + (-v₂) | .XE _ => (-v₂ + v₃ - 1)) ((v₂) * 1 + (-v₂) + (-v₂ + v₃ - 1))
      (xtAddJ (.XL) ⟨4, 1, [((c₁) / (c₂))]⟩ ⟨4, 0, [(c₁) * ((((3 : K)) / (c₂)))]⟩) ⟨4, 0 + 1, [c₂ * ((((3 : K)) / (c₂))) * (((c₁) / (c₂)))]⟩ ∧
    JPDivOK (jpNeg (xtAddJ (.XE (.TE 0)) (xtAddJ (.XL) ⟨4, 1, [((c₁) / (c₂))]⟩ ⟨4, 0, [(c₁) * ((((3 : K)) / (c₂)))]⟩) ⟨4, 0 + 1, [c₂ * ((((3 : K)) / (c₂))) * (((c₁) / (c₂)))]⟩)) ⟨4, 1, [((c₁) / (c₂))]⟩ ⟨4, 0, [(-(4 : K))]⟩ ∧
    JPDivOK (jpMul ⟨4, 0, [(-(4 : K))]⟩ ⟨4, 1, [((c₁) / (c₂))]⟩) ⟨4, 0, [(((3 : K)) / (c₂))]⟩ ⟨4, 1, [(((-(4 : K) * c₁)) / ((3 : K)))]⟩ := by
  try generalize h__d5 : (((76 : K) * (s * s) * (v₁ : K)) - ((76 : K) * (s * s) * (v₂ : K)) + ((162 : K) * s * (v₁ : K)) - ((81 : K) * s * (v₂ : K)) - ((81 : K) * s * (v₃ : K)) + ((81 : K) * s) + ((81 : K) * (v₁ : K)) - ((81 : K) * (v₂ : K)) - ((81 : K) * (v₃ : K))) = d__5 at *
  try generalize h__d1 : (((2 : K) * (v₁ : K)) - (v₂ : K) - (v₃ : K) + (1 : K)) = d__1 at *
  try generalize h__d3 : ((v₁ : K) - (v₂ : K) - (v₃ : K)) = d__3 at *
  try generalize h__d4 : (((36 : K) * s) + (19 : K)) = d__4 at *
  try generalize h__d2 : ((v₁ : K) - (v₂ : K)) = d__2 at *
  try generalize h__d6 : (s + (1 : K)) = d__6 at *
  try generalize h__d7 : (s - (2 : K)) = d__7 at *
  try generalize h__d8 : (s - (3 : K)) = d__8 at *
  refine ⟨(by b1_om), ⟨by b1_om, by b1_om, by b1_om, by b1_zto, by b1_nz_goal (div_ne_zero (mul_ne_zero ((by norm_num : (4 : K) ≠ 0)) hc1) (hc2))⟩,
    ⟨by b1_om, by b1_nz_goal (div_ne_zero (hc1) (hc2)), by b1_om, by b1_om, by b1_eq⟩,
    ⟨by b1_om, by b1_nz_goal (div_ne_zero ((by norm_num : (3 : K) ≠ 0)) (hc2)), by b1_om, by b1_om, by b1_eq⟩⟩

set_option linter.unusedVariables false in
private theorem c1a_Bp_mid_M4_cond {K : Type u} [Field K] [CharZero K]
    (v₁ v₂ v₃ : ℤ) {c₁ c₂ s : K}
    (hc1 : c₁ ≠ 0) (hc2 : c₂ ≠ 0) (hs : s ≠ 0)
    (hv2 : 0 ≤ v₂)
    (hlo : v₂ < v₁ - v₃)
    (hhi : v₁ - v₃ < 2 * v₂ + 1)
    (hneq : v₁ ≠ v₂)
    (hha : 2 * v₁ - v₂ - v₃ + 1 ≠ 0)
    (hv_nz1 : (((2 : K) * (v₁ : K)) - (v₂ : K) - (v₃ : K) + (1 : K)) ≠ 0)
    (hv_nz2 : ((v₁ : K) - (v₂ : K)) ≠ 0)
    (hv_nz3 : ((v₁ : K) - (v₂ : K) - (v₃ : K)) ≠ 0)
    (hs_nz1 : (((36 : K) * s) + (19 : K)) ≠ 0)
    (hs_nz2 : (((76 : K) * (s * s) * (v₁ : K)) - ((76 : K) * (s * s) * (v₂ : K)) + ((162 : K) * s * (v₁ : K)) - ((81 : K) * s * (v₂ : K)) - ((81 : K) * s * (v₃ : K)) + ((81 : K) * s) + ((81 : K) * (v₁ : K)) - ((81 : K) * (v₂ : K)) - ((81 : K) * (v₃ : K))) ≠ 0)
    (hs_nz3 : (s + (1 : K)) ≠ 0)
    (hs_nz4 : (s - (2 : K)) ≠ 0)
    (hs_nz5 : (s - (3 : K)) ≠ 0) :
    XTCondQ (.XL) (-v₂ + v₃ - 1) ((v₁) * 1 + (-v₂)) ⟨4, 1, [((((3 : K) * c₁)) / (c₂))]⟩ ⟨4, 0, [(c₁) * ((((1 : K)) / (c₂)))]⟩ ∧
    XTCondQ (.XE (.TE 0)) (match (.XL : XTMode) with | .XL => (-v₂ + v₃ - 1) | .XR => (v₁) * 1 + (-v₂) | .XE _ => (-v₂ + v₃ - 1)) ((v₂) * 1 + (-v₂) + (-v₂ + v₃ - 1))
      (xtAddJ (.XL) ⟨4, 1, [((((3 : K) * c₁)) / (c₂))]⟩ ⟨4, 0, [(c₁) * ((((1 : K)) / (c₂)))]⟩) ⟨4, 0 + 1, [c₂ * ((((1 : K)) / (c₂))) * (((((3 : K) * c₁)) / (c₂)))]⟩ ∧
    JPDivOK (jpNeg (xtAddJ (.XE (.TE 0)) (xtAddJ (.XL) ⟨4, 1, [((((3 : K) * c₁)) / (c₂))]⟩ ⟨4, 0, [(c₁) * ((((1 : K)) / (c₂)))]⟩) ⟨4, 0 + 1, [c₂ * ((((1 : K)) / (c₂))) * (((((3 : K) * c₁)) / (c₂)))]⟩)) ⟨4, 1, [((((3 : K) * c₁)) / (c₂))]⟩ ⟨4, 0, [(-(2 : K))]⟩ ∧
    JPDivOK (jpMul ⟨4, 0, [(-(2 : K))]⟩ ⟨4, 1, [((((3 : K) * c₁)) / (c₂))]⟩) ⟨4, 0, [(((1 : K)) / (c₂))]⟩ ⟨4, 1, [(-(6 : K) * c₁)]⟩ := by
  try generalize h__d5 : (((76 : K) * (s * s) * (v₁ : K)) - ((76 : K) * (s * s) * (v₂ : K)) + ((162 : K) * s * (v₁ : K)) - ((81 : K) * s * (v₂ : K)) - ((81 : K) * s * (v₃ : K)) + ((81 : K) * s) + ((81 : K) * (v₁ : K)) - ((81 : K) * (v₂ : K)) - ((81 : K) * (v₃ : K))) = d__5 at *
  try generalize h__d1 : (((2 : K) * (v₁ : K)) - (v₂ : K) - (v₃ : K) + (1 : K)) = d__1 at *
  try generalize h__d3 : ((v₁ : K) - (v₂ : K) - (v₃ : K)) = d__3 at *
  try generalize h__d4 : (((36 : K) * s) + (19 : K)) = d__4 at *
  try generalize h__d2 : ((v₁ : K) - (v₂ : K)) = d__2 at *
  try generalize h__d6 : (s + (1 : K)) = d__6 at *
  try generalize h__d7 : (s - (2 : K)) = d__7 at *
  try generalize h__d8 : (s - (3 : K)) = d__8 at *
  refine ⟨(by b1_om), ⟨by b1_om, by b1_om, by b1_om, by b1_zto, by b1_nz_goal (div_ne_zero (mul_ne_zero ((by norm_num : (6 : K) ≠ 0)) hc1) (hc2))⟩,
    ⟨by b1_om, by b1_nz_goal (div_ne_zero ((by have h_fac : ((3 : K) * c₁) = (3 : K) * c₁ := (by ring); rw [h_fac]; exact mul_ne_zero ((by norm_num : (3 : K) ≠ 0)) hc1 : ((3 : K) * c₁) ≠ 0)) (hc2)), by b1_om, by b1_om, by b1_eq⟩,
    ⟨by b1_om, by b1_nz_goal (div_ne_zero ((by norm_num : (1 : K) ≠ 0)) (hc2)), by b1_om, by b1_om, by b1_eq⟩⟩

set_option linter.unusedVariables false in
private theorem c1a_Bp_mid_M5_cond {K : Type u} [Field K] [CharZero K]
    (v₁ v₂ v₃ : ℤ) {c₁ c₂ s : K}
    (hc1 : c₁ ≠ 0) (hc2 : c₂ ≠ 0) (hs : s ≠ 0)
    (hv2 : 0 ≤ v₂)
    (hlo : v₂ < v₁ - v₃)
    (hhi : v₁ - v₃ < 2 * v₂ + 1)
    (hneq : v₁ ≠ v₂)
    (hha : 2 * v₁ - v₂ - v₃ + 1 ≠ 0)
    (hv_nz1 : (((2 : K) * (v₁ : K)) - (v₂ : K) - (v₃ : K) + (1 : K)) ≠ 0)
    (hv_nz2 : ((v₁ : K) - (v₂ : K)) ≠ 0)
    (hv_nz3 : ((v₁ : K) - (v₂ : K) - (v₃ : K)) ≠ 0)
    (hs_nz1 : (((36 : K) * s) + (19 : K)) ≠ 0)
    (hs_nz2 : (((76 : K) * (s * s) * (v₁ : K)) - ((76 : K) * (s * s) * (v₂ : K)) + ((162 : K) * s * (v₁ : K)) - ((81 : K) * s * (v₂ : K)) - ((81 : K) * s * (v₃ : K)) + ((81 : K) * s) + ((81 : K) * (v₁ : K)) - ((81 : K) * (v₂ : K)) - ((81 : K) * (v₃ : K))) ≠ 0)
    (hs_nz3 : (s + (1 : K)) ≠ 0)
    (hs_nz4 : (s - (2 : K)) ≠ 0)
    (hs_nz5 : (s - (3 : K)) ≠ 0) :
    XTCondQ (.XL) (-v₂ + v₃ - 1) ((v₁) * 1 + (-v₂)) ⟨4, 1, [((((3 : K) * c₁)) / (c₂))]⟩ ⟨4, 0, [(c₁) * (((s) / (c₂)))]⟩ ∧
    XTCondQ (.XE (.TE 0)) (match (.XL : XTMode) with | .XL => (-v₂ + v₃ - 1) | .XR => (v₁) * 1 + (-v₂) | .XE _ => (-v₂ + v₃ - 1)) ((v₂) * 1 + (-v₂) + (-v₂ + v₃ - 1))
      (xtAddJ (.XL) ⟨4, 1, [((((3 : K) * c₁)) / (c₂))]⟩ ⟨4, 0, [(c₁) * (((s) / (c₂)))]⟩) ⟨4, 0 + 1, [c₂ * (((s) / (c₂))) * (((((3 : K) * c₁)) / (c₂)))]⟩ ∧
    JPDivOK (jpNeg (xtAddJ (.XE (.TE 0)) (xtAddJ (.XL) ⟨4, 1, [((((3 : K) * c₁)) / (c₂))]⟩ ⟨4, 0, [(c₁) * (((s) / (c₂)))]⟩) ⟨4, 0 + 1, [c₂ * (((s) / (c₂))) * (((((3 : K) * c₁)) / (c₂)))]⟩)) ⟨4, 1, [((((3 : K) * c₁)) / (c₂))]⟩ ⟨4, 0, [(-s - (1 : K))]⟩ ∧
    JPDivOK (jpMul ⟨4, 0, [(-s - (1 : K))]⟩ ⟨4, 1, [((((3 : K) * c₁)) / (c₂))]⟩) ⟨4, 0, [((s) / (c₂))]⟩ ⟨4, 1, [(((-(3 : K) * c₁ * s - (3 : K) * c₁)) / (s))]⟩ := by
  try generalize h__d5 : (((76 : K) * (s * s) * (v₁ : K)) - ((76 : K) * (s * s) * (v₂ : K)) + ((162 : K) * s * (v₁ : K)) - ((81 : K) * s * (v₂ : K)) - ((81 : K) * s * (v₃ : K)) + ((81 : K) * s) + ((81 : K) * (v₁ : K)) - ((81 : K) * (v₂ : K)) - ((81 : K) * (v₃ : K))) = d__5 at *
  try generalize h__d1 : (((2 : K) * (v₁ : K)) - (v₂ : K) - (v₃ : K) + (1 : K)) = d__1 at *
  try generalize h__d3 : ((v₁ : K) - (v₂ : K) - (v₃ : K)) = d__3 at *
  try generalize h__d4 : (((36 : K) * s) + (19 : K)) = d__4 at *
  try generalize h__d2 : ((v₁ : K) - (v₂ : K)) = d__2 at *
  try generalize h__d6 : (s + (1 : K)) = d__6 at *
  try generalize h__d7 : (s - (2 : K)) = d__7 at *
  try generalize h__d8 : (s - (3 : K)) = d__8 at *
  refine ⟨(by b1_om), ⟨by b1_om, by b1_om, by b1_om, by b1_zto, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (3 : K) ≠ 0)) hc1) hs_nz3) (hc2))⟩,
    ⟨by b1_om, by b1_nz_goal (div_ne_zero ((by have h_fac : ((3 : K) * c₁) = (3 : K) * c₁ := (by ring); rw [h_fac]; exact mul_ne_zero ((by norm_num : (3 : K) ≠ 0)) hc1 : ((3 : K) * c₁) ≠ 0)) (hc2)), by b1_om, by b1_om, by b1_eq⟩,
    ⟨by b1_om, by b1_nz_goal (div_ne_zero (hs) (hc2)), by b1_om, by b1_om, by b1_eq⟩⟩

set_option linter.unusedVariables false in
set_option maxHeartbeats 2400000 in
private theorem c1a_Bp_mid_L0_cond {K : Type u} [Field K] [CharZero K]
    (v₁ v₂ v₃ : ℤ) {c₁ c₂ s : K}
    (hc1 : c₁ ≠ 0) (hc2 : c₂ ≠ 0) (hs : s ≠ 0)
    (hv2 : 0 ≤ v₂)
    (hlo : v₂ < v₁ - v₃)
    (hhi : v₁ - v₃ < 2 * v₂ + 1)
    (hneq : v₁ ≠ v₂)
    (hha : 2 * v₁ - v₂ - v₃ + 1 ≠ 0)
    (hv_nz1 : (((2 : K) * (v₁ : K)) - (v₂ : K) - (v₃ : K) + (1 : K)) ≠ 0)
    (hv_nz2 : ((v₁ : K) - (v₂ : K)) ≠ 0)
    (hv_nz3 : ((v₁ : K) - (v₂ : K) - (v₃ : K)) ≠ 0)
    (hs_nz1 : (((36 : K) * s) + (19 : K)) ≠ 0)
    (hs_nz2 : (((76 : K) * (s * s) * (v₁ : K)) - ((76 : K) * (s * s) * (v₂ : K)) + ((162 : K) * s * (v₁ : K)) - ((81 : K) * s * (v₂ : K)) - ((81 : K) * s * (v₃ : K)) + ((81 : K) * s) + ((81 : K) * (v₁ : K)) - ((81 : K) * (v₂ : K)) - ((81 : K) * (v₃ : K))) ≠ 0)
    (hs_nz3 : (s + (1 : K)) ≠ 0)
    (hs_nz4 : (s - (2 : K)) ≠ 0)
    (hs_nz5 : (s - (3 : K)) ≠ 0) :
    B1StepStgCond ⟨.XE (.TL), .XR, .XE (.TL), .XL, .XL, .XE (.TR), .XL, .XE (.TE 0), .XR, .XL, .XL, .XL, .XE (.TE 0), .XL, .XL, .XL⟩ (v₁) (v₂) (v₃) (c₁) c₂
      ⟨(-v₃), 0, (-v₂), (-v₂ + v₃ - 1)⟩ ⟨(-v₃), 0, (-v₂), (-v₂ + v₃ - 1)⟩ ⟨(-v₃), 0, (-v₂), (-v₂ + v₃ - 1)⟩
      ⟨⟨3, 0, [(-(2 : K))]⟩, ⟨2, 1, [(-(2 : K) * c₁)]⟩, ⟨4, 0, [(((1 : K)) / (c₂))]⟩, ⟨4, 1, [((c₁) / (c₂))]⟩⟩
      ⟨⟨4, 0, [(-(3 : K))]⟩, ⟨4, 1, [(((-(3 : K) * c₁)) / ((2 : K)))]⟩, ⟨4, 0, [(((2 : K)) / (c₂))]⟩, ⟨4, 1, [((c₁) / (c₂))]⟩⟩
      ⟨⟨4, 0, [(-(2 : K))]⟩, ⟨4, 1, [(-(4 : K) * c₁)]⟩, ⟨4, 0, [(((1 : K)) / (c₂))]⟩, ⟨4, 1, [((((2 : K) * c₁)) / (c₂))]⟩⟩
      ⟨(-v₃), (v₁ - v₃ + 1), (-v₂), (v₁ - v₂)⟩ ⟨(-v₃), (v₁ + v₂ - v₃ + 2), (-2 * v₂ - 1), (v₁ - v₂)⟩ ⟨(-v₁ - 1), (-v₁ + v₃ - 1), (-v₁ - v₂ + v₃ - 1), (-v₁ - v₂ + 2 * v₃ - 2)⟩
      ⟨⟨2, 1, [(((-(2 : K) * c₁)) / (c₂))]⟩,
       ⟨2, 1, [(((-(3 : K) * c₁)) / (c₂))]⟩,
       ⟨2, 1, [(((-(4 : K) * c₁)) / (c₂))]⟩,
       ⟨2, 0, [(6 : K)]⟩,
       ⟨2, 0, [(((-(2 : K))) / (c₂)), ((((16 : K) * c₁)) / (c₂))]⟩,
       ⟨2, 1, [(((-(8 : K) * c₁)) / (c₂ * c₂))]⟩,
       ⟨2, 1, [((c₁) / (c₂ * c₂)), (((-(8 : K) * c₁ * c₁)) / (c₂ * c₂))]⟩,
       ⟨2, 2, [((((2 : K) * c₁ * c₁)) / (c₂ * c₂))]⟩,
       ⟨2, 1, [(((-(12 : K) * c₁)) / (c₂))]⟩,
       ⟨2, 3, [(((-(4 : K) * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂))]⟩,
       ⟨2, 3, [((((12 : K) * c₁ * c₁ * c₁)) / (c₂ * c₂))]⟩,
       ⟨2, 2, [(((-(24 : K) * c₁ * c₁)) / (c₂))]⟩,
       ⟨2, 2, [(((-(3 : K) * c₁ * c₁)) / (c₂)), (((-(24 : K) * c₁ * c₁ * c₁)) / (c₂))]⟩,
       ⟨2, 3, [(((-(24 : K) * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂))]⟩,
       ⟨2, 1, [((6 : K) * c₁)]⟩,
       ⟨2, 1, [(((-(2 : K) * c₁)) / (c₂))]⟩,
       ⟨2, -1, [(((-c₂ * c₂)) / ((8 : K) * c₁)), (-c₂ * c₂)]⟩,
       ⟨2, 1, [((2 : K) * c₁)]⟩,
       ⟨2, 0, [(1 : K), (-(8 : K) * c₁)]⟩,
       ⟨2, 0, [(1 : K), ((8 : K) * c₁)]⟩,
       ⟨2, 0, [(1 : K), (-(8 : K) * c₁)]⟩,
       ⟨2, 0, [c₁, (-(8 : K) * (v₁ : K) * c₁ * c₁)]⟩,
       ⟨2, 0, [c₂, (-(8 : K) * (v₂ : K) * c₁ * c₂)]⟩,
       ⟨2, 0, [(1 : K), (-(8 : K) * (v₃ : K) * c₁)]⟩,
       ⟨2, 0, [c₁, ((8 : K) * (v₁ : K) * c₁ * c₁)]⟩,
       ⟨2, 0, [c₂, ((8 : K) * (v₂ : K) * c₁ * c₂)]⟩,
       ⟨1, 0, [(1 : K)]⟩,
       ⟨1, 0, [c₁]⟩,
       ⟨2, 0, [c₂, (-(8 : K) * (v₂ : K) * c₁ * c₂)]⟩,
       ⟨2, 0, [(1 : K), (-(8 : K) * (v₃ : K) * c₁)]⟩,
       ⟨2, 0, [(((-(2 : K) * c₁)) / (c₂)), ((((16 : K) * (v₁ : K) * c₁ * c₁ + (16 : K) * c₁ * c₁)) / (c₂))]⟩,
       ⟨2, 0, [(4 : K), ((16 : K) * (v₂ : K) * c₁ - (48 : K) * (v₃ : K) * c₁ + (16 : K) * c₁)]⟩,
       ⟨2, 1, [((((8 : K) * c₁)) / (c₂)), ((((32 : K) * (v₂ : K) * c₁ * c₁ - (96 : K) * (v₃ : K) * c₁ * c₁ + (32 : K) * c₁ * c₁)) / (c₂))]⟩,
       ⟨2, 1, [(((-(8 : K) * c₁ * c₁)) / (c₂ * c₂)), (((-(64 : K) * (v₁ : K) * c₁ * c₁ * c₁)) / (c₂ * c₂))]⟩,
       ⟨2, 1, [(((-(8 : K) * c₁)) / (c₂)), (((-(64 : K) * (v₂ : K) * c₁ * c₁)) / (c₂))]⟩,
       ⟨2, 2, [((((2 : K) * c₁ * c₁)) / (c₂ * c₂)), (((-(16 : K) * (v₃ : K) * c₁ * c₁ * c₁)) / (c₂ * c₂))]⟩,
       ⟨2, 3, [((((2 : K) * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂)), (((-(16 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (16 : K) * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂))]⟩,
       ⟨1, 2, [((((2 : K) * c₁ * c₁)) / (c₂ * c₂))]⟩,
       ⟨2, 4, [((((16 : K) * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂ * c₂)), (((-(128 : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨2, 4, [((((32 : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂ * c₂ * c₂)), ((((256 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (256 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨2, 4, [((((160 : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂ * c₂ * c₂)), ((((768 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (512 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (2560 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨2, 5, [(((-(32 : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂ * c₂ * c₂)), ((((256 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨2, 4, [((((32 : K) * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂ * c₂)), ((((256 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (256 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨2, 4, [((((32 : K) * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂ * c₂)), ((((256 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (256 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨2, 0, [(-(5 : K)), ((16 : K) * (v₁ : K) * c₁ - (16 : K) * (v₂ : K) * c₁ + (40 : K) * (v₃ : K) * c₁)]⟩,
       ⟨2, 1, [(1 : K), (-(8 : K) * (v₁ : K) * c₁ + (8 : K) * (v₃ : K) * c₁ - (8 : K) * c₁)]⟩,
       ⟨2, 0, [(((-c₂)) / (c₁)), ((8 : K) * (v₁ : K) * c₂ - (8 : K) * (v₂ : K) * c₂)]⟩,
       ⟨2, 0, [(((-(1 : K))) / ((5 : K))), (((-(16 : K) * (v₁ : K) * c₁ + (16 : K) * (v₂ : K) * c₁ - (40 : K) * (v₃ : K) * c₁)) / ((25 : K)))]⟩,
       ⟨2, -1, [(1 : K), ((8 : K) * (v₁ : K) * c₁ - (8 : K) * (v₃ : K) * c₁ + (8 : K) * c₁)]⟩,
       ⟨2, 0, [(((-c₁)) / (c₂)), (((-(8 : K) * (v₁ : K) * c₁ * c₁ + (8 : K) * (v₂ : K) * c₁ * c₁)) / (c₂))]⟩,
       ⟨⟨2, 0, [(((-(6 : K))) / ((5 : K))), (((-(96 : K) * (v₁ : K) * c₁ + (96 : K) * (v₂ : K) * c₁ - (240 : K) * (v₃ : K) * c₁)) / ((25 : K)))]⟩, ⟨2, 0, [((6 : K) * c₁), ((48 : K) * (v₁ : K) * c₁ * c₁ - (48 : K) * (v₃ : K) * c₁ * c₁ + (48 : K) * c₁ * c₁)]⟩, ⟨2, 0, [(((2 : K)) / ((5 : K) * c₂)), ((((32 : K) * (v₁ : K) * c₁ - (32 : K) * (v₂ : K) * c₁ + (80 : K) * (v₃ : K) * c₁ - (80 : K) * c₁)) / ((25 : K) * c₂))]⟩, ⟨2, 0, [(((-(2 : K) * c₁)) / (c₂)), (((-(16 : K) * (v₁ : K) * c₁ * c₁ + (16 : K) * (v₃ : K) * c₁ * c₁ - (16 : K) * c₁ * c₁)) / (c₂))]⟩⟩,
       ⟨⟨2, 0, [(-(5 : K)), ((16 : K) * (v₁ : K) * c₁ - (16 : K) * (v₂ : K) * c₁ + (40 : K) * (v₃ : K) * c₁)]⟩, ⟨2, -1, [(((-(5 : K) * c₂)) / ((8 : K))), (-(3 : K) * (v₁ : K) * c₁ * c₂ + (3 : K) * (v₂ : K) * c₁ * c₂ + (5 : K) * (v₃ : K) * c₁ * c₂ - (5 : K) * c₁ * c₂)]⟩, ⟨2, 1, [(((-(8 : K) * c₁)) / (c₂ * c₂))]⟩, ⟨2, 0, [(((-c₁)) / (c₂)), (((-(8 : K) * (v₁ : K) * c₁ * c₁ + (8 : K) * (v₂ : K) * c₁ * c₁)) / (c₂))]⟩⟩,
       ⟨⟨1, 1, [(1 : K)]⟩, ⟨1, 2, [((2 : K) * c₁)]⟩, ⟨1, 1, [(((-(1 : K))) / (c₂))]⟩, ⟨1, 2, [(((-(2 : K) * c₁)) / (c₂))]⟩⟩⟩ := by
  dsimp (config := { zeta := true, beta := true, iota := true, proj := true }) only [B1StepStgCond]
  try generalize h__d5 : (((76 : K) * (s * s) * (v₁ : K)) - ((76 : K) * (s * s) * (v₂ : K)) + ((162 : K) * s * (v₁ : K)) - ((81 : K) * s * (v₂ : K)) - ((81 : K) * s * (v₃ : K)) + ((81 : K) * s) + ((81 : K) * (v₁ : K)) - ((81 : K) * (v₂ : K)) - ((81 : K) * (v₃ : K))) = d__5 at *
  try generalize h__d1 : (((2 : K) * (v₁ : K)) - (v₂ : K) - (v₃ : K) + (1 : K)) = d__1 at *
  try generalize h__d3 : ((v₁ : K) - (v₂ : K) - (v₃ : K)) = d__3 at *
  try generalize h__d4 : (((36 : K) * s) + (19 : K)) = d__4 at *
  try generalize h__d2 : ((v₁ : K) - (v₂ : K)) = d__2 at *
  try generalize h__d6 : (s + (1 : K)) = d__6 at *
  try generalize h__d7 : (s - (2 : K)) = d__7 at *
  try generalize h__d8 : (s - (3 : K)) = d__8 at *
  refine ⟨⟨by omega, by omega, by omega, by omega, by omega, by omega,
      by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
      by omega, by omega, by omega, by omega⟩,
     ⟨by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero ((by norm_num : (-2 : K) ≠ 0)) (hc2))⟩, by b1_jp,
      (by b1_om), by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero (hc1) (mul_ne_zero (hc2) hc2))⟩, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-3 : K) ≠ 0)) hc1) hc1) (hc2))⟩, by b1_jp,
      (by b1_om), by b1_jp⟩,
     ⟨⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-24 : K) ≠ 0)) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-24 : K) ≠ 0)) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-24 : K) ≠ 0)) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero ((by norm_num : (-12 : K) ≠ 0)) hc1) (hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero ((by norm_num : (-12 : K) ≠ 0)) hc1) (hc2)), by b1_om, by b1_om, by b1_eq⟩,
      by b1_jp,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (2 : K) ≠ 0)) hc1) hc1) (mul_ne_zero (hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩⟩,
     ⟨by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev⟩,
     ⟨by b1_jp, ⟨by b1_om, by b1_om, by b1_om, by b1_zto, by b1_nz_goal (by norm_num : (4 : K) ≠ 0)⟩, by b1_jp, by b1_jp,
      by b1_jp, (by b1_om), by b1_jp,
      by b1_jp, by b1_jp, (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_zto, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (160 : K) ≠ 0)) hc1) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2) hc2) hc2))⟩, by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp⟩,
     ⟨⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-32 : K) ≠ 0)) hc1) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-32 : K) ≠ 0)) hc1) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-32 : K) ≠ 0)) hc1) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (by norm_num : (-5 : K) ≠ 0), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (by norm_num : (1 : K) ≠ 0), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero ((by norm_num : (-1 : K) ≠ 0)) hc2) (hc1)), by b1_om, by b1_om, by b1_eq⟩,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp⟩⟩

set_option linter.unusedVariables false in
set_option maxHeartbeats 2400000 in
private theorem c1a_Bp_mid_L1_cond {K : Type u} [Field K] [CharZero K]
    (v₁ v₂ v₃ : ℤ) {c₁ c₂ s : K}
    (hc1 : c₁ ≠ 0) (hc2 : c₂ ≠ 0) (hs : s ≠ 0)
    (hv2 : 0 ≤ v₂)
    (hlo : v₂ < v₁ - v₃)
    (hhi : v₁ - v₃ < 2 * v₂ + 1)
    (hneq : v₁ ≠ v₂)
    (hha : 2 * v₁ - v₂ - v₃ + 1 ≠ 0)
    (hv_nz1 : (((2 : K) * (v₁ : K)) - (v₂ : K) - (v₃ : K) + (1 : K)) ≠ 0)
    (hv_nz2 : ((v₁ : K) - (v₂ : K)) ≠ 0)
    (hv_nz3 : ((v₁ : K) - (v₂ : K) - (v₃ : K)) ≠ 0)
    (hs_nz1 : (((36 : K) * s) + (19 : K)) ≠ 0)
    (hs_nz2 : (((76 : K) * (s * s) * (v₁ : K)) - ((76 : K) * (s * s) * (v₂ : K)) + ((162 : K) * s * (v₁ : K)) - ((81 : K) * s * (v₂ : K)) - ((81 : K) * s * (v₃ : K)) + ((81 : K) * s) + ((81 : K) * (v₁ : K)) - ((81 : K) * (v₂ : K)) - ((81 : K) * (v₃ : K))) ≠ 0)
    (hs_nz3 : (s + (1 : K)) ≠ 0)
    (hs_nz4 : (s - (2 : K)) ≠ 0)
    (hs_nz5 : (s - (3 : K)) ≠ 0) :
    B1StepStgCond ⟨.XE (.TL), .XR, .XE (.TL), .XL, .XL, .XE (.TR), .XL, .XE (.TE 0), .XR, .XL, .XE (.TE 0), .XL, .XE (.TE 0), .XL, .XL, .XL⟩ (v₁) (v₂) (v₃) (c₁) c₂
      ⟨(-v₃), (v₁ - v₃ + 1), (-v₂), (v₁ - v₂)⟩ ⟨(-v₃), 0, (-v₂), (-v₂ + v₃ - 1)⟩ ⟨(-v₃), 0, (-v₂), (-v₂ + v₃ - 1)⟩
      ⟨⟨2, 0, [(((-(6 : K))) / ((5 : K))), (((-(96 : K) * (v₁ : K) * c₁ + (96 : K) * (v₂ : K) * c₁ - (240 : K) * (v₃ : K) * c₁)) / ((25 : K)))]⟩, ⟨2, 0, [((6 : K) * c₁), ((48 : K) * (v₁ : K) * c₁ * c₁ - (48 : K) * (v₃ : K) * c₁ * c₁ + (48 : K) * c₁ * c₁)]⟩, ⟨2, 0, [(((2 : K)) / ((5 : K) * c₂)), ((((32 : K) * (v₁ : K) * c₁ - (32 : K) * (v₂ : K) * c₁ + (80 : K) * (v₃ : K) * c₁ - (80 : K) * c₁)) / ((25 : K) * c₂))]⟩, ⟨2, 0, [(((-(2 : K) * c₁)) / (c₂)), (((-(16 : K) * (v₁ : K) * c₁ * c₁ + (16 : K) * (v₃ : K) * c₁ * c₁ - (16 : K) * c₁ * c₁)) / (c₂))]⟩⟩
      ⟨⟨4, 0, [(-(4 : K))]⟩, ⟨4, 1, [(((-(4 : K) * c₁)) / ((3 : K)))]⟩, ⟨4, 0, [(((3 : K)) / (c₂))]⟩, ⟨4, 1, [((c₁) / (c₂))]⟩⟩
      ⟨⟨4, 0, [(-(2 : K))]⟩, ⟨4, 1, [(-(6 : K) * c₁)]⟩, ⟨4, 0, [(((1 : K)) / (c₂))]⟩, ⟨4, 1, [((((3 : K) * c₁)) / (c₂))]⟩⟩
      ⟨(-v₃), (v₁ - v₃ + 1), (-v₂), (v₁ - v₂)⟩ ⟨(-v₃), (v₁ + v₂ - v₃ + 2), (-2 * v₂ - 1), (v₁ - v₂)⟩ ⟨(-v₃), (-v₁ + v₃ - 1), (-v₂), (-v₁ - v₂ + 2 * v₃ - 2)⟩
      ⟨⟨2, 0, [((((12 : K) * c₁)) / ((5 : K) * c₂)), ((((672 : K) * (v₁ : K) * c₁ * c₁ - (192 : K) * (v₂ : K) * c₁ * c₁ + (480 : K) * c₁ * c₁)) / ((25 : K) * c₂))]⟩,
       ⟨2, 1, [(((-(4 : K) * c₁)) / (c₂))]⟩,
       ⟨2, 1, [(((-(6 : K) * c₁)) / (c₂))]⟩,
       ⟨2, 0, [(((24 : K)) / ((5 : K))), ((((384 : K) * (v₁ : K) * c₁ - (384 : K) * (v₂ : K) * c₁ + (960 : K) * (v₃ : K) * c₁)) / ((25 : K)))]⟩,
       ⟨2, 0, [(((-(4 : K))) / ((5 : K) * c₂)), (((-(64 : K) * (v₁ : K) * c₁ + (64 : K) * (v₂ : K) * c₁ - (160 : K) * (v₃ : K) * c₁ + (700 : K) * c₁)) / ((25 : K) * c₂))]⟩,
       ⟨2, 1, [(((-(54 : K) * c₁)) / ((5 : K) * c₂ * c₂)), (((-(864 : K) * (v₁ : K) * c₁ * c₁ + (864 : K) * (v₂ : K) * c₁ * c₁ - (2160 : K) * (v₃ : K) * c₁ * c₁)) / ((25 : K) * c₂ * c₂))]⟩,
       ⟨2, 0, [(((-(2 : K) * c₁)) / (c₂ * c₂)), (((-(16 : K) * (v₁ : K) * c₁ * c₁ + (16 : K) * (v₃ : K) * c₁ * c₁ + (38 : K) * c₁ * c₁)) / (c₂ * c₂))]⟩,
       ⟨2, 2, [((((3 : K) * c₁ * c₁)) / (c₂ * c₂))]⟩,
       ⟨2, 0, [((((96 : K) * c₁)) / ((5 : K) * c₂)), ((((5376 : K) * (v₁ : K) * c₁ * c₁ - (1536 : K) * (v₂ : K) * c₁ * c₁ + (3840 : K) * c₁ * c₁)) / ((25 : K) * c₂))]⟩,
       ⟨2, 2, [((((12 : K) * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂)), ((((96 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ - (96 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ + (96 : K) * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂))]⟩,
       ⟨2, 2, [(((-(72 : K) * c₁ * c₁ * c₁)) / (c₂ * c₂)), (((-(576 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ + (576 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ - (576 : K) * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂))]⟩,
       ⟨2, 2, [(((-(144 : K) * c₁ * c₁)) / ((5 : K) * c₂)), (((-(2304 : K) * (v₁ : K) * c₁ * c₁ * c₁ + (2304 : K) * (v₂ : K) * c₁ * c₁ * c₁ - (5760 : K) * (v₃ : K) * c₁ * c₁ * c₁)) / ((25 : K) * c₂))]⟩,
       ⟨2, 1, [((((16 : K) * c₁ * c₁)) / ((3 : K) * c₂)), ((((128 : K) * (v₁ : K) * c₁ * c₁ * c₁ - (128 : K) * (v₃ : K) * c₁ * c₁ * c₁ + (560 : K) * c₁ * c₁ * c₁)) / ((3 : K) * c₂))]⟩,
       ⟨2, 2, [((((288 : K) * c₁ * c₁ * c₁)) / ((5 : K) * c₂ * c₂ * c₂)), ((((16128 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ - (4608 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (11520 : K) * c₁ * c₁ * c₁ * c₁)) / ((25 : K) * c₂ * c₂ * c₂))]⟩,
       ⟨2, 0, [(-(24 : K) * c₁), (-(192 : K) * (v₁ : K) * c₁ * c₁ + (192 : K) * (v₃ : K) * c₁ * c₁ - (192 : K) * c₁ * c₁)]⟩,
       ⟨2, 0, [((((4 : K) * c₁)) / (c₂)), ((((32 : K) * (v₁ : K) * c₁ * c₁ - (32 : K) * (v₃ : K) * c₁ * c₁ + (32 : K) * c₁ * c₁)) / (c₂))]⟩,
       ⟨2, -1, [(((-(5 : K) * c₂ * c₂)) / ((54 : K) * c₁)), ((((16 : K) * (v₁ : K) * c₂ * c₂ - (16 : K) * (v₂ : K) * c₂ * c₂ + (40 : K) * (v₃ : K) * c₂ * c₂ - (135 : K) * c₂ * c₂)) / ((54 : K)))]⟩,
       ⟨2, 2, [(((-(3 : K) * c₁)) / ((2 : K))), ((12 : K) * (v₁ : K) * c₁ * c₁ - (12 : K) * (v₃ : K) * c₁ * c₁ + (12 : K) * c₁ * c₁)]⟩,
       ⟨2, 0, [(1 : K), (-(35 : K) * c₁)]⟩,
       ⟨2, 0, [(1 : K), ((27 : K) * c₁)]⟩,
       ⟨2, 0, [(1 : K), (-(27 : K) * c₁)]⟩,
       ⟨2, 0, [c₁, (-(35 : K) * (v₁ : K) * c₁ * c₁)]⟩,
       ⟨2, 0, [c₂, (-(35 : K) * (v₂ : K) * c₁ * c₂)]⟩,
       ⟨2, 0, [(1 : K), (-(35 : K) * (v₃ : K) * c₁)]⟩,
       ⟨2, 0, [c₁, ((27 : K) * (v₁ : K) * c₁ * c₁)]⟩,
       ⟨2, 0, [c₂, ((27 : K) * (v₂ : K) * c₁ * c₂)]⟩,
       ⟨1, 0, [(1 : K)]⟩,
       ⟨1, 0, [c₁]⟩,
       ⟨2, 0, [c₂, (-(27 : K) * (v₂ : K) * c₁ * c₂)]⟩,
       ⟨2, 0, [(1 : K), (-(27 : K) * (v₃ : K) * c₁)]⟩,
       ⟨2, 0, [(((-(4 : K) * c₁)) / ((5 : K) * c₂)), ((((636 : K) * (v₁ : K) * c₁ * c₁ + (64 : K) * (v₂ : K) * c₁ * c₁ - (160 : K) * (v₃ : K) * c₁ * c₁ + (700 : K) * c₁ * c₁)) / ((25 : K) * c₂))]⟩,
       ⟨2, 0, [(4 : K), ((((64 : K) * (v₁ : K) * c₁ + (76 : K) * (v₂ : K) * c₁ - (680 : K) * (v₃ : K) * c₁ + (140 : K) * c₁)) / ((5 : K)))]⟩,
       ⟨2, 0, [(((-(16 : K) * c₁)) / (c₂)), (((-(896 : K) * (v₁ : K) * c₁ * c₁ - (304 : K) * (v₂ : K) * c₁ * c₁ + (3360 : K) * (v₃ : K) * c₁ * c₁ - (1200 : K) * c₁ * c₁)) / ((5 : K) * c₂))]⟩,
       ⟨2, 1, [(((-(54 : K) * c₁ * c₁)) / ((5 : K) * c₂ * c₂)), (((-(8154 : K) * (v₁ : K) * c₁ * c₁ * c₁ + (864 : K) * (v₂ : K) * c₁ * c₁ * c₁ - (2160 : K) * (v₃ : K) * c₁ * c₁ * c₁)) / ((25 : K) * c₂ * c₂))]⟩,
       ⟨2, 1, [(((-(54 : K) * c₁)) / ((5 : K) * c₂)), (((-(864 : K) * (v₁ : K) * c₁ * c₁ - (6426 : K) * (v₂ : K) * c₁ * c₁ - (2160 : K) * (v₃ : K) * c₁ * c₁)) / ((25 : K) * c₂))]⟩,
       ⟨2, 2, [((((3 : K) * c₁ * c₁)) / (c₂ * c₂)), (((-(81 : K) * (v₃ : K) * c₁ * c₁ * c₁)) / (c₂ * c₂))]⟩,
       ⟨2, 2, [(((-(6 : K) * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂)), (((-(48 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ + (162 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (48 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ + (114 : K) * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂))]⟩,
       ⟨2, 2, [((((3 : K) * c₁ * c₁)) / (c₂ * c₂))]⟩,
       ⟨2, 3, [(((-(486 : K) * c₁ * c₁ * c₁ * c₁)) / ((5 : K) * c₂ * c₂ * c₂ * c₂)), (((-(42606 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (7776 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (6480 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (30780 : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / ((25 : K) * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨2, 3, [(((-(648 : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / ((5 : K) * c₂ * c₂ * c₂ * c₂ * c₂)), (((-(123768 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (10368 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (87480 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (25920 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / ((25 : K) * c₂ * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨2, 3, [(((-(14904 : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / ((25 : K) * c₂ * c₂ * c₂ * c₂ * c₂)), (((-(2544048 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (23328 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (3849120 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (508680 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / ((125 : K) * c₂ * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 3, [(((-(1944 : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / ((5 : K) * c₂ * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨2, 3, [(((-(648 : K) * c₁ * c₁ * c₁ * c₁)) / ((5 : K) * c₂ * c₂ * c₂ * c₂)), (((-(36288 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (77112 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (87480 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (25920 : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / ((25 : K) * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨2, 3, [(((-(648 : K) * c₁ * c₁ * c₁ * c₁)) / ((5 : K) * c₂ * c₂ * c₂ * c₂)), (((-(36288 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (77112 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (87480 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (25920 : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / ((25 : K) * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨2, 0, [(((-(23 : K))) / ((5 : K))), ((((467 : K) * (v₁ : K) * c₁ - (332 : K) * (v₂ : K) * c₁ + (2835 : K) * (v₃ : K) * c₁ + (135 : K) * c₁)) / ((25 : K)))]⟩,
       ⟨1, 0, [(-(3 : K))]⟩,
       ⟨2, 0, [(((-c₂)) / (c₁)), ((27 : K) * (v₁ : K) * c₂ - (27 : K) * (v₂ : K) * c₂)]⟩,
       ⟨1, 0, [(((-(5 : K))) / ((23 : K)))]⟩,
       ⟨1, 0, [(((-(1 : K))) / ((3 : K)))]⟩,
       ⟨2, 0, [(((-c₁)) / (c₂)), (((-(27 : K) * (v₁ : K) * c₁ * c₁ + (27 : K) * (v₂ : K) * c₁ * c₁)) / (c₂))]⟩,
       ⟨⟨1, 0, [(((-(24 : K))) / ((23 : K)))]⟩, ⟨1, 0, [((8 : K) * c₁)]⟩, ⟨1, 0, [(((4 : K)) / ((23 : K) * c₂))]⟩, ⟨1, 0, [(((-(4 : K) * c₁)) / ((3 : K) * c₂))]⟩⟩,
       ⟨⟨2, 0, [(((-(23 : K))) / ((5 : K))), ((((467 : K) * (v₁ : K) * c₁ - (332 : K) * (v₂ : K) * c₁ + (2835 : K) * (v₃ : K) * c₁ + (135 : K) * c₁)) / ((25 : K)))]⟩, ⟨2, -1, [(((-(23 : K) * c₂)) / ((54 : K))), (((-(454 : K) * (v₁ : K) * c₁ * c₂ + (481 : K) * (v₂ : K) * c₁ * c₂ + (751 : K) * (v₃ : K) * c₁ * c₂ - (594 : K) * c₁ * c₂)) / ((54 : K)))]⟩, ⟨2, 1, [(((-(54 : K) * c₁)) / ((5 : K) * c₂ * c₂)), (((-(864 : K) * (v₁ : K) * c₁ * c₁ + (864 : K) * (v₂ : K) * c₁ * c₁ - (2160 : K) * (v₃ : K) * c₁ * c₁)) / ((25 : K) * c₂ * c₂))]⟩, ⟨2, 0, [(((-c₁)) / (c₂)), (((-(27 : K) * (v₁ : K) * c₁ * c₁ + (27 : K) * (v₂ : K) * c₁ * c₁)) / (c₂))]⟩⟩,
       ⟨⟨1, 0, [(-(3 : K))]⟩, ⟨1, 2, [((((9 : K) * c₁)) / ((2 : K)))]⟩, ⟨1, 0, [(((2 : K)) / (c₂))]⟩, ⟨1, 2, [(((-(3 : K) * c₁)) / (c₂))]⟩⟩⟩ := by
  dsimp (config := { zeta := true, beta := true, iota := true, proj := true }) only [B1StepStgCond]
  try generalize h__d5 : (((76 : K) * (s * s) * (v₁ : K)) - ((76 : K) * (s * s) * (v₂ : K)) + ((162 : K) * s * (v₁ : K)) - ((81 : K) * s * (v₂ : K)) - ((81 : K) * s * (v₃ : K)) + ((81 : K) * s) + ((81 : K) * (v₁ : K)) - ((81 : K) * (v₂ : K)) - ((81 : K) * (v₃ : K))) = d__5 at *
  try generalize h__d1 : (((2 : K) * (v₁ : K)) - (v₂ : K) - (v₃ : K) + (1 : K)) = d__1 at *
  try generalize h__d3 : ((v₁ : K) - (v₂ : K) - (v₃ : K)) = d__3 at *
  try generalize h__d4 : (((36 : K) * s) + (19 : K)) = d__4 at *
  try generalize h__d2 : ((v₁ : K) - (v₂ : K)) = d__2 at *
  try generalize h__d6 : (s + (1 : K)) = d__6 at *
  try generalize h__d7 : (s - (2 : K)) = d__7 at *
  try generalize h__d8 : (s - (3 : K)) = d__8 at *
  refine ⟨⟨by omega, by omega, by omega, by omega, by omega, by omega,
      by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
      by omega, by omega, by omega, by omega⟩,
     ⟨by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero ((by norm_num : (-4 : K) ≠ 0)) (mul_ne_zero ((by norm_num : (5 : K) ≠ 0)) hc2))⟩, by b1_jp,
      (by b1_om), by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero ((by norm_num : (-2 : K) ≠ 0)) hc1) (mul_ne_zero (hc2) hc2))⟩, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (16 : K) ≠ 0)) hc1) hc1) (mul_ne_zero ((by norm_num : (3 : K) ≠ 0)) hc2))⟩, by b1_jp,
      (by b1_om), by b1_jp⟩,
     ⟨⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (288 : K) ≠ 0)) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (5 : K) ≠ 0)) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (288 : K) ≠ 0)) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (5 : K) ≠ 0)) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (288 : K) ≠ 0)) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (5 : K) ≠ 0)) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero ((by norm_num : (96 : K) ≠ 0)) hc1) (mul_ne_zero ((by norm_num : (5 : K) ≠ 0)) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero ((by norm_num : (96 : K) ≠ 0)) hc1) (mul_ne_zero ((by norm_num : (5 : K) ≠ 0)) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      by b1_jp,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (3 : K) ≠ 0)) hc1) hc1) (mul_ne_zero (hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩⟩,
     ⟨by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev⟩,
     ⟨by b1_jp, ⟨by b1_om, by b1_om, by b1_om, by b1_zto, by b1_nz_goal (by norm_num : (4 : K) ≠ 0)⟩, by b1_jp, by b1_jp,
      by b1_jp, (by b1_om), by b1_jp,
      by b1_jp, by b1_jp, (by b1_om), by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_zto, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-486 : K) ≠ 0)) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (5 : K) ≠ 0)) hc2) hc2) hc2) hc2))⟩, by b1_jp,
      (by b1_om), by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_zto, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-14904 : K) ≠ 0)) hc1) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (25 : K) ≠ 0)) hc2) hc2) hc2) hc2) hc2))⟩, by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp⟩,
     ⟨⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (648 : K) ≠ 0)) hc1) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (5 : K) ≠ 0)) hc2) hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (648 : K) ≠ 0)) hc1) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (5 : K) ≠ 0)) hc2) hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (648 : K) ≠ 0)) hc1) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (5 : K) ≠ 0)) hc2) hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero ((by norm_num : (-23 : K) ≠ 0)) ((by norm_num : (5 : K) ≠ 0))), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (by norm_num : (-3 : K) ≠ 0), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero ((by norm_num : (-1 : K) ≠ 0)) hc2) (hc1)), by b1_om, by b1_om, by b1_eq⟩,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp⟩⟩

set_option linter.unusedVariables false in
set_option maxHeartbeats 2400000 in
private theorem c1a_Bp_mid_L2_cond {K : Type u} [Field K] [CharZero K]
    (v₁ v₂ v₃ : ℤ) {c₁ c₂ s : K}
    (hc1 : c₁ ≠ 0) (hc2 : c₂ ≠ 0) (hs : s ≠ 0)
    (hv2 : 0 ≤ v₂)
    (hlo : v₂ < v₁ - v₃)
    (hhi : v₁ - v₃ < 2 * v₂ + 1)
    (hneq : v₁ ≠ v₂)
    (hha : 2 * v₁ - v₂ - v₃ + 1 ≠ 0)
    (hv_nz1 : (((2 : K) * (v₁ : K)) - (v₂ : K) - (v₃ : K) + (1 : K)) ≠ 0)
    (hv_nz2 : ((v₁ : K) - (v₂ : K)) ≠ 0)
    (hv_nz3 : ((v₁ : K) - (v₂ : K) - (v₃ : K)) ≠ 0)
    (hs_nz1 : (((36 : K) * s) + (19 : K)) ≠ 0)
    (hs_nz2 : (((76 : K) * (s * s) * (v₁ : K)) - ((76 : K) * (s * s) * (v₂ : K)) + ((162 : K) * s * (v₁ : K)) - ((81 : K) * s * (v₂ : K)) - ((81 : K) * s * (v₃ : K)) + ((81 : K) * s) + ((81 : K) * (v₁ : K)) - ((81 : K) * (v₂ : K)) - ((81 : K) * (v₃ : K))) ≠ 0)
    (hs_nz3 : (s + (1 : K)) ≠ 0)
    (hs_nz4 : (s - (2 : K)) ≠ 0)
    (hs_nz5 : (s - (3 : K)) ≠ 0) :
    B1StepStgCond ⟨.XE (.TL), .XR, .XE (.TL), .XL, .XL, .XE (.TR), .XL, .XL, .XR, .XL, .XE (.TE 0), .XL, .XE (.TE 1), .XL, .XL, .XL⟩ (v₁) (v₂) (v₃) (c₁) c₂
      ⟨(-v₃), (v₁ + v₂ - v₃ + 2), (-2 * v₂ - 1), (v₁ - v₂)⟩ ⟨(-v₃), (v₁ + v₂ - v₃ + 2), (-2 * v₂ - 1), (v₁ - v₂)⟩ ⟨(-v₃), 0, (-v₂), (-v₂ + v₃ - 1)⟩
      ⟨⟨2, 0, [(-(5 : K)), ((16 : K) * (v₁ : K) * c₁ - (16 : K) * (v₂ : K) * c₁ + (40 : K) * (v₃ : K) * c₁)]⟩, ⟨2, -1, [(((-(5 : K) * c₂)) / ((8 : K))), (-(3 : K) * (v₁ : K) * c₁ * c₂ + (3 : K) * (v₂ : K) * c₁ * c₂ + (5 : K) * (v₃ : K) * c₁ * c₂ - (5 : K) * c₁ * c₂)]⟩, ⟨2, 1, [(((-(8 : K) * c₁)) / (c₂ * c₂))]⟩, ⟨2, 0, [(((-c₁)) / (c₂)), (((-(8 : K) * (v₁ : K) * c₁ * c₁ + (8 : K) * (v₂ : K) * c₁ * c₁)) / (c₂))]⟩⟩
      ⟨⟨2, 0, [(((-(23 : K))) / ((5 : K))), ((((467 : K) * (v₁ : K) * c₁ - (332 : K) * (v₂ : K) * c₁ + (2835 : K) * (v₃ : K) * c₁ + (135 : K) * c₁)) / ((25 : K)))]⟩, ⟨2, -1, [(((-(23 : K) * c₂)) / ((54 : K))), (((-(454 : K) * (v₁ : K) * c₁ * c₂ + (481 : K) * (v₂ : K) * c₁ * c₂ + (751 : K) * (v₃ : K) * c₁ * c₂ - (594 : K) * c₁ * c₂)) / ((54 : K)))]⟩, ⟨2, 1, [(((-(54 : K) * c₁)) / ((5 : K) * c₂ * c₂)), (((-(864 : K) * (v₁ : K) * c₁ * c₁ + (864 : K) * (v₂ : K) * c₁ * c₁ - (2160 : K) * (v₃ : K) * c₁ * c₁)) / ((25 : K) * c₂ * c₂))]⟩, ⟨2, 0, [(((-c₁)) / (c₂)), (((-(27 : K) * (v₁ : K) * c₁ * c₁ + (27 : K) * (v₂ : K) * c₁ * c₁)) / (c₂))]⟩⟩
      ⟨⟨4, 0, [(-s - (1 : K))]⟩, ⟨4, 1, [(((-(3 : K) * c₁ * s - (3 : K) * c₁)) / (s))]⟩, ⟨4, 0, [((s) / (c₂))]⟩, ⟨4, 1, [((((3 : K) * c₁)) / (c₂))]⟩⟩
      ⟨(v₂ - v₃ + 1), (v₁ + v₂ - v₃ + 2), (-v₂), (v₁ - v₂)⟩ ⟨(-v₂ - v₃ - 1), (v₁ + v₂ - v₃ + 2), (-3 * v₂ - 2), (v₁ - v₂)⟩ ⟨(-v₃), 0, (-v₂), (-v₂ + v₃ - 1)⟩
      ⟨⟨2, 0, [((((5 : K) * c₁)) / (c₂)), ((((24 : K) * (v₁ : K) * c₁ * c₁ - (24 : K) * (v₂ : K) * c₁ * c₁ - (40 : K) * (v₃ : K) * c₁ * c₁)) / (c₂))]⟩,
       ⟨2, 0, [((((23 : K) * c₁)) / ((5 : K) * c₂)), ((((2638 : K) * (v₁ : K) * c₁ * c₁ - (2773 : K) * (v₂ : K) * c₁ * c₁ - (2835 : K) * (v₃ : K) * c₁ * c₁ - (135 : K) * c₁ * c₁)) / ((25 : K) * c₂))]⟩,
       ⟨2, 1, [(((-(3 : K) * c₁ * s - (3 : K) * c₁)) / (c₂))]⟩,
       ⟨2, 0, [(23 : K), (-(167 : K) * (v₁ : K) * c₁ + (140 : K) * (v₂ : K) * c₁ - (751 : K) * (v₃ : K) * c₁ - (27 : K) * c₁)]⟩,
       ⟨2, 1, [((((8 : K) * c₁ * s + (8 : K) * c₁)) / (c₂ * c₂)), (((-(162 : K) * c₁ * c₁ * s - (162 : K) * c₁ * c₁)) / (s * c₂ * c₂))]⟩,
       ⟨2, 2, [((((162 : K) * c₁ * c₁)) / (c₂ * c₂ * c₂))]⟩,
       ⟨2, 0, [(((-c₁ * s)) / (c₂ * c₂)), (((-(32 : K) * (v₁ : K) * c₁ * c₁ * s + (32 : K) * (v₂ : K) * c₁ * c₁ * s + (81 : K) * c₁ * c₁)) / ((4 : K) * c₂ * c₂))]⟩,
       ⟨2, 1, [(((-(3 : K) * c₁ * c₁)) / (c₂ * c₂)), (((-(81 : K) * (v₁ : K) * c₁ * c₁ * c₁ + (81 : K) * (v₂ : K) * c₁ * c₁ * c₁)) / (c₂ * c₂))]⟩,
       ⟨2, 0, [((((23 : K) * c₁ * s + (23 : K) * c₁)) / (c₂)), ((((17 : K) * (v₁ : K) * c₁ * c₁ * s + (17 : K) * (v₁ : K) * c₁ * c₁ - (44 : K) * (v₂ : K) * c₁ * c₁ * s - (44 : K) * (v₂ : K) * c₁ * c₁ - (751 : K) * (v₃ : K) * c₁ * c₁ * s - (751 : K) * (v₃ : K) * c₁ * c₁ - (27 : K) * c₁ * c₁ * s - (27 : K) * c₁ * c₁)) / (c₂))]⟩,
       ⟨2, 1, [(((-(3 : K) * c₁ * c₁ * c₁ * s - (3 : K) * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂)), (((-(105 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * s - (105 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ + (105 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s + (105 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂))]⟩,
       ⟨2, 0, [(((-(69 : K) * c₁ * c₁)) / ((8 : K) * c₂)), (((-(1914 : K) * (v₁ : K) * c₁ * c₁ * c₁ + (1995 : K) * (v₂ : K) * c₁ * c₁ * c₁ + (2253 : K) * (v₃ : K) * c₁ * c₁ * c₁ - (471 : K) * c₁ * c₁ * c₁)) / ((8 : K) * c₂))]⟩,
       ⟨2, 1, [((((69 : K) * c₁ * c₁ * s + (69 : K) * c₁ * c₁)) / (c₂ * s)), ((((1362 : K) * (v₁ : K) * c₁ * c₁ * c₁ * s + (1362 : K) * (v₁ : K) * c₁ * c₁ * c₁ - (1443 : K) * (v₂ : K) * c₁ * c₁ * c₁ * s - (1443 : K) * (v₂ : K) * c₁ * c₁ * c₁ - (2253 : K) * (v₃ : K) * c₁ * c₁ * c₁ * s - (2253 : K) * (v₃ : K) * c₁ * c₁ * c₁ - (81 : K) * c₁ * c₁ * c₁ * s - (81 : K) * c₁ * c₁ * c₁)) / (c₂ * s))]⟩,
       ⟨2, -1, [((((23 : K) * c₁ * s + (23 : K) * c₁)) / ((54 : K))), ((((2552 : K) * (v₁ : K) * c₁ * c₁ * s * s + (2552 : K) * (v₁ : K) * c₁ * c₁ * s - (2660 : K) * (v₂ : K) * c₁ * c₁ * s * s - (2660 : K) * (v₂ : K) * c₁ * c₁ * s - (3004 : K) * (v₃ : K) * c₁ * c₁ * s * s - (3004 : K) * (v₃ : K) * c₁ * c₁ * s + (2376 : K) * c₁ * c₁ * s * s + (4239 : K) * c₁ * c₁ * s + (1863 : K) * c₁ * c₁)) / ((216 : K) * s))]⟩,
       ⟨2, 1, [(((-(69 : K) * c₁ * c₁ * c₁ * s - (69 : K) * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂)), (((-(1914 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * s - (1914 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ + (1995 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s + (1995 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (2253 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s + (2253 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ + (81 : K) * c₁ * c₁ * c₁ * c₁ * s + (81 : K) * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂))]⟩,
       ⟨2, -1, [((((23 : K) * c₂)) / ((8 : K))), ((((17 : K) * (v₁ : K) * c₁ * c₂ - (44 : K) * (v₂ : K) * c₁ * c₂ - (751 : K) * (v₃ : K) * c₁ * c₂ + (157 : K) * c₁ * c₂)) / ((8 : K)))]⟩,
       ⟨2, 0, [(((c₁ * s + c₁)) / (c₂)), ((((8 : K) * (v₁ : K) * c₁ * c₁ * s + (8 : K) * (v₁ : K) * c₁ * c₁ - (8 : K) * (v₂ : K) * c₁ * c₁ * s - (8 : K) * (v₂ : K) * c₁ * c₁)) / (c₂))]⟩,
       ⟨2, -2, [(((c₂ * c₂ * c₂)) / ((162 : K) * c₁ * c₁)), ((((4 : K) * c₂ * c₂ * c₂ * s + (3 : K) * c₂ * c₂ * c₂)) / ((24 : K) * c₁ * s))]⟩,
       ⟨2, 1, [((((3 : K) * c₁)) / (s)), ((((57 : K) * (v₁ : K) * c₁ * c₁ - (57 : K) * (v₂ : K) * c₁ * c₁)) / (s))]⟩,
       ⟨2, 0, [(1 : K), ((((32 : K) * c₁ * s - (81 : K) * c₁)) / ((4 : K) * s))]⟩,
       ⟨2, 0, [(1 : K), ((((108 : K) * c₁ * s + (81 : K) * c₁)) / ((4 : K) * s))]⟩,
       ⟨2, 0, [(1 : K), (((-(81 : K) * c₁)) / ((4 : K) * s))]⟩,
       ⟨2, 0, [c₁, ((((32 : K) * (v₁ : K) * c₁ * c₁ * s - (81 : K) * (v₁ : K) * c₁ * c₁)) / ((4 : K) * s))]⟩,
       ⟨2, 0, [c₂, ((((32 : K) * (v₂ : K) * c₁ * c₂ * s - (81 : K) * (v₂ : K) * c₁ * c₂)) / ((4 : K) * s))]⟩,
       ⟨1, 0, [(1 : K)]⟩,
       ⟨2, 0, [c₁, ((((108 : K) * (v₁ : K) * c₁ * c₁ * s + (81 : K) * (v₁ : K) * c₁ * c₁)) / ((4 : K) * s))]⟩,
       ⟨2, 0, [c₂, ((((108 : K) * (v₂ : K) * c₁ * c₂ * s + (81 : K) * (v₂ : K) * c₁ * c₂)) / ((4 : K) * s))]⟩,
       ⟨1, 0, [(1 : K)]⟩,
       ⟨1, 0, [c₁]⟩,
       ⟨2, 0, [c₂, (((-(81 : K) * (v₂ : K) * c₁ * c₂)) / ((4 : K) * s))]⟩,
       ⟨2, 0, [(1 : K), (((-(81 : K) * (v₃ : K) * c₁)) / ((4 : K) * s))]⟩,
       ⟨2, 1, [((((8 : K) * c₁ * c₁ * s + (8 : K) * c₁ * c₁)) / (c₂ * c₂)), ((((64 : K) * (v₁ : K) * c₁ * c₁ * c₁ * s * s - (98 : K) * (v₁ : K) * c₁ * c₁ * c₁ * s - (162 : K) * (v₁ : K) * c₁ * c₁ * c₁ - (162 : K) * c₁ * c₁ * c₁ * s - (162 : K) * c₁ * c₁ * c₁)) / (s * c₂ * c₂))]⟩,
       ⟨2, 1, [((((8 : K) * c₁ * s + (8 : K) * c₁)) / (c₂)), ((((64 : K) * (v₂ : K) * c₁ * c₁ * s * s - (98 : K) * (v₂ : K) * c₁ * c₁ * s - (162 : K) * (v₂ : K) * c₁ * c₁ - (162 : K) * c₁ * c₁ * s - (162 : K) * c₁ * c₁)) / (c₂ * s))]⟩,
       ⟨2, 1, [(((-(8 : K) * c₁ * c₁ * s * s - (16 : K) * c₁ * c₁ * s - (8 : K) * c₁ * c₁)) / (c₂ * c₂)), (((-(64 : K) * (v₁ : K) * c₁ * c₁ * c₁ * s * s * s - (128 : K) * (v₁ : K) * c₁ * c₁ * c₁ * s * s - (64 : K) * (v₁ : K) * c₁ * c₁ * c₁ * s + (162 : K) * (v₂ : K) * c₁ * c₁ * c₁ * s * s + (324 : K) * (v₂ : K) * c₁ * c₁ * c₁ * s + (162 : K) * (v₂ : K) * c₁ * c₁ * c₁ + (162 : K) * c₁ * c₁ * c₁ * s * s + (324 : K) * c₁ * c₁ * c₁ * s + (162 : K) * c₁ * c₁ * c₁)) / (s * c₂ * c₂))]⟩,
       ⟨2, 2, [((((162 : K) * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂)), ((((8748 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * s + (6561 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁)) / ((2 : K) * s * c₂ * c₂ * c₂))]⟩,
       ⟨2, 2, [((((162 : K) * c₁ * c₁)) / (c₂ * c₂)), ((((8748 : K) * (v₂ : K) * c₁ * c₁ * c₁ * s + (6561 : K) * (v₂ : K) * c₁ * c₁ * c₁)) / ((2 : K) * s * c₂ * c₂))]⟩,
       ⟨2, 1, [(((-(3 : K) * c₁ * c₁)) / (c₂ * c₂)), (((-(324 : K) * (v₁ : K) * c₁ * c₁ * c₁ * s + (324 : K) * (v₂ : K) * c₁ * c₁ * c₁ * s + (243 : K) * (v₃ : K) * c₁ * c₁ * c₁)) / ((4 : K) * s * c₂ * c₂))]⟩,
       ⟨2, 1, [((((3 : K) * c₁ * c₁ * c₁ * s)) / (c₂ * c₂ * c₂)), ((((420 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * s - (420 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s - (243 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (243 : K) * c₁ * c₁ * c₁ * c₁)) / ((4 : K) * c₂ * c₂ * c₂))]⟩,
       ⟨2, 1, [(((-(3 : K) * c₁ * c₁)) / (c₂ * c₂)), (((-(81 : K) * (v₁ : K) * c₁ * c₁ * c₁ + (81 : K) * (v₂ : K) * c₁ * c₁ * c₁)) / (c₂ * c₂))]⟩,
       ⟨2, 3, [(((-(486 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s - (486 : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂ * c₂ * c₂)), (((-(34020 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (52488 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s - (19683 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (7776 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s + (26244 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s + (19683 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s)) / ((2 : K) * s * c₂ * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 3, [(((-(486 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s - (486 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 5, [(((-(73872 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s - (231336 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (236196 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s - (78732 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (73872 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s + (152604 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s + (157464 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s + (78732 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (78732 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s + (157464 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s + (78732 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (78732 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (78732 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s)) / (s * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 3, [(((-(486 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (972 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s - (486 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 3, [(((-(486 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s - (486 : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 3, [(((-(486 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s - (486 : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 2, [(((-(152 : K) * (v₁ : K) * c₁ * c₁ * s * s - (324 : K) * (v₁ : K) * c₁ * c₁ * s - (162 : K) * (v₁ : K) * c₁ * c₁ + (152 : K) * (v₂ : K) * c₁ * c₁ * s * s + (162 : K) * (v₂ : K) * c₁ * c₁ * s + (162 : K) * (v₂ : K) * c₁ * c₁ + (162 : K) * (v₃ : K) * c₁ * c₁ * s + (162 : K) * (v₃ : K) * c₁ * c₁ - (162 : K) * c₁ * c₁ * s)) / (c₂ * s))]⟩,
       ⟨1, 0, [(-s - (1 : K))]⟩,
       ⟨1, 0, [(((-c₂)) / (c₁))]⟩,
       ⟨1, -2, [(((-c₂ * s)) / ((2 : K) * c₁ * c₁ * (((76 : K) * (s * s) * (v₁ : K)) - ((76 : K) * (s * s) * (v₂ : K)) + ((162 : K) * s * (v₁ : K)) - ((81 : K) * s * (v₂ : K)) - ((81 : K) * s * (v₃ : K)) + ((81 : K) * s) + ((81 : K) * (v₁ : K)) - ((81 : K) * (v₂ : K)) - ((81 : K) * (v₃ : K)))))]⟩,
       ⟨1, 0, [(((-(1 : K))) / ((s + (1 : K))))]⟩,
       ⟨1, 0, [(((-c₁)) / (c₂))]⟩,
       ⟨⟨1, -2, [(((-(23 : K) * c₂ * s)) / ((2 : K) * c₁ * c₁ * (((76 : K) * (s * s) * (v₁ : K)) - ((76 : K) * (s * s) * (v₂ : K)) + ((162 : K) * s * (v₁ : K)) - ((81 : K) * s * (v₂ : K)) - ((81 : K) * s * (v₃ : K)) + ((81 : K) * s) + ((81 : K) * (v₁ : K)) - ((81 : K) * (v₂ : K)) - ((81 : K) * (v₃ : K)))))]⟩, ⟨1, -1, [(((-(23 : K) * c₂)) / ((8 : K) * (s + (1 : K))))]⟩, ⟨1, -1, [(((-(4 : K) * s * s - (4 : K) * s)) / (c₁ * c₂ * (((76 : K) * (s * s) * (v₁ : K)) - ((76 : K) * (s * s) * (v₂ : K)) + ((162 : K) * s * (v₁ : K)) - ((81 : K) * s * (v₂ : K)) - ((81 : K) * s * (v₃ : K)) + ((81 : K) * s) + ((81 : K) * (v₁ : K)) - ((81 : K) * (v₂ : K)) - ((81 : K) * (v₃ : K)))))]⟩, ⟨1, 0, [(((-c₁)) / (c₂))]⟩⟩,
       ⟨⟨1, 2, [(((-(152 : K) * (v₁ : K) * c₁ * c₁ * s * s - (324 : K) * (v₁ : K) * c₁ * c₁ * s - (162 : K) * (v₁ : K) * c₁ * c₁ + (152 : K) * (v₂ : K) * c₁ * c₁ * s * s + (162 : K) * (v₂ : K) * c₁ * c₁ * s + (162 : K) * (v₂ : K) * c₁ * c₁ + (162 : K) * (v₃ : K) * c₁ * c₁ * s + (162 : K) * (v₃ : K) * c₁ * c₁ - (162 : K) * c₁ * c₁ * s)) / (c₂ * s))]⟩, ⟨1, 0, [((((76 : K) * (v₁ : K) * c₁ * c₂ * s * s + (162 : K) * (v₁ : K) * c₁ * c₂ * s + (81 : K) * (v₁ : K) * c₁ * c₂ - (76 : K) * (v₂ : K) * c₁ * c₂ * s * s - (81 : K) * (v₂ : K) * c₁ * c₂ * s - (81 : K) * (v₂ : K) * c₁ * c₂ - (81 : K) * (v₃ : K) * c₁ * c₂ * s - (81 : K) * (v₃ : K) * c₁ * c₂ + (81 : K) * c₁ * c₂ * s)) / ((81 : K) * s))]⟩, ⟨1, 2, [((((162 : K) * c₁ * c₁)) / (c₂ * c₂ * c₂))]⟩, ⟨1, 0, [(((-c₁)) / (c₂))]⟩⟩,
       ⟨⟨1, 0, [(-s - (1 : K))]⟩, ⟨1, 1, [(((-(3 : K) * c₁ * s - (3 : K) * c₁)) / (s))]⟩, ⟨1, 0, [((s) / (c₂))]⟩, ⟨1, 1, [((((3 : K) * c₁)) / (c₂))]⟩⟩⟩ := by
  dsimp (config := { zeta := true, beta := true, iota := true, proj := true }) only [B1StepStgCond]
  try generalize h__d5 : (((76 : K) * (s * s) * (v₁ : K)) - ((76 : K) * (s * s) * (v₂ : K)) + ((162 : K) * s * (v₁ : K)) - ((81 : K) * s * (v₂ : K)) - ((81 : K) * s * (v₃ : K)) + ((81 : K) * s) + ((81 : K) * (v₁ : K)) - ((81 : K) * (v₂ : K)) - ((81 : K) * (v₃ : K))) = d__5 at *
  try generalize h__d1 : (((2 : K) * (v₁ : K)) - (v₂ : K) - (v₃ : K) + (1 : K)) = d__1 at *
  try generalize h__d3 : ((v₁ : K) - (v₂ : K) - (v₃ : K)) = d__3 at *
  try generalize h__d4 : (((36 : K) * s) + (19 : K)) = d__4 at *
  try generalize h__d2 : ((v₁ : K) - (v₂ : K)) = d__2 at *
  try generalize h__d6 : (s + (1 : K)) = d__6 at *
  try generalize h__d7 : (s - (2 : K)) = d__7 at *
  try generalize h__d8 : (s - (3 : K)) = d__8 at *
  refine ⟨⟨by omega, by omega, by omega, by omega, by omega, by omega,
      by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
      by omega, by omega, by omega, by omega⟩,
     ⟨by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (8 : K) ≠ 0)) hc1) hs_nz3) (mul_ne_zero (hc2) hc2))⟩, by b1_jp,
      (by b1_om), by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-1 : K) ≠ 0)) hc1) hs) (mul_ne_zero (hc2) hc2))⟩, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (23 : K) ≠ 0)) hc1) hs_nz3) ((by norm_num : (54 : K) ≠ 0)))⟩, by b1_jp,
      (by b1_om), by b1_jp⟩,
     ⟨⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-69 : K) ≠ 0)) hs_nz3) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-69 : K) ≠ 0)) hs_nz3) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-69 : K) ≠ 0)) hs_nz3) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (23 : K) ≠ 0)) hc1) hs_nz3) (hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (23 : K) ≠ 0)) hc1) hs_nz3) (hc2)), by b1_om, by b1_om, by b1_eq⟩,
      by b1_jp,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-3 : K) ≠ 0)) hc1) hc1) (mul_ne_zero (hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩⟩,
     ⟨by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev⟩,
     ⟨by b1_jp, (by b1_om), by b1_jp, by b1_jp,
      by b1_jp, (by b1_om), by b1_jp,
      by b1_jp, by b1_jp, (by b1_om), by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_zto, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-486 : K) ≠ 0)) hs_nz3) hc1) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2) hc2) hc2))⟩, by b1_jp,
      (by b1_om), by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_zto, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-972 : K) ≠ 0)) hc1) hc1) hc1) hc1) hc1) hc1) hc1) hc1) hs_nz3) hs_nz2) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hs) hc2) hc2) hc2) hc2) hc2) hc2) hc2))⟩, by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp⟩,
     ⟨⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (486 : K) ≠ 0)) hs_nz3) hc1) hc1) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (486 : K) ≠ 0)) hs_nz3) hc1) hc1) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (486 : K) ≠ 0)) hs_nz3) hc1) hc1) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-2 : K) ≠ 0)) hc1) hc1) hs_nz2) (mul_ne_zero (hc2) hs)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal mul_ne_zero ((by norm_num : (-1 : K) ≠ 0)) hs_nz3, by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero ((by norm_num : (-1 : K) ≠ 0)) hc2) (hc1)), by b1_om, by b1_om, by b1_eq⟩,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp⟩⟩

set_option linter.unusedVariables false in
set_option maxHeartbeats 2400000 in
private theorem c1a_Bp_mid_L3_cond {K : Type u} [Field K] [CharZero K]
    (v₁ v₂ v₃ : ℤ) {c₁ c₂ s : K}
    (hc1 : c₁ ≠ 0) (hc2 : c₂ ≠ 0) (hs : s ≠ 0)
    (hv2 : 0 ≤ v₂)
    (hlo : v₂ < v₁ - v₃)
    (hhi : v₁ - v₃ < 2 * v₂ + 1)
    (hneq : v₁ ≠ v₂)
    (hha : 2 * v₁ - v₂ - v₃ + 1 ≠ 0)
    (hv_nz1 : (((2 : K) * (v₁ : K)) - (v₂ : K) - (v₃ : K) + (1 : K)) ≠ 0)
    (hv_nz2 : ((v₁ : K) - (v₂ : K)) ≠ 0)
    (hv_nz3 : ((v₁ : K) - (v₂ : K) - (v₃ : K)) ≠ 0)
    (hs_nz1 : (((36 : K) * s) + (19 : K)) ≠ 0)
    (hs_nz2 : (((76 : K) * (s * s) * (v₁ : K)) - ((76 : K) * (s * s) * (v₂ : K)) + ((162 : K) * s * (v₁ : K)) - ((81 : K) * s * (v₂ : K)) - ((81 : K) * s * (v₃ : K)) + ((81 : K) * s) + ((81 : K) * (v₁ : K)) - ((81 : K) * (v₂ : K)) - ((81 : K) * (v₃ : K))) ≠ 0)
    (hs_nz3 : (s + (1 : K)) ≠ 0)
    (hs_nz4 : (s - (2 : K)) ≠ 0)
    (hs_nz5 : (s - (3 : K)) ≠ 0) :
    B1StepStgCond ⟨.XE (.TL), .XR, .XE (.TL), .XL, .XL, .XE (.TR), .XL, .XE (.TE 0), .XR, .XL, .XL, .XL, .XE (.TE 0), .XL, .XL, .XL⟩ (v₁) (v₂) (v₃) (c₁) c₂
      ⟨(-v₁ - 1), (-v₁ + v₃ - 1), (-v₁ - v₂ + v₃ - 1), (-v₁ - v₂ + 2 * v₃ - 2)⟩ ⟨(-v₃), (-v₁ + v₃ - 1), (-v₂), (-v₁ - v₂ + 2 * v₃ - 2)⟩ ⟨(-v₃), 0, (-v₂), (-v₂ + v₃ - 1)⟩
      ⟨⟨1, 1, [(1 : K)]⟩, ⟨1, 2, [((2 : K) * c₁)]⟩, ⟨1, 1, [(((-(1 : K))) / (c₂))]⟩, ⟨1, 2, [(((-(2 : K) * c₁)) / (c₂))]⟩⟩
      ⟨⟨1, 0, [(-(3 : K))]⟩, ⟨1, 2, [((((9 : K) * c₁)) / ((2 : K)))]⟩, ⟨1, 0, [(((2 : K)) / (c₂))]⟩, ⟨1, 2, [(((-(3 : K) * c₁)) / (c₂))]⟩⟩
      ⟨⟨1, 0, [(-s - (1 : K))]⟩, ⟨1, 1, [(((-(3 : K) * c₁ * s - (3 : K) * c₁)) / (s))]⟩, ⟨1, 0, [((s) / (c₂))]⟩, ⟨1, 1, [((((3 : K) * c₁)) / (c₂))]⟩⟩
      ⟨(-v₃), (v₁ - v₃ + 1), (-v₂), (v₁ - v₂)⟩ ⟨(-v₁ - 1), (v₁ + v₂ - v₃ + 2), (-v₁ - 2 * v₂ + v₃ - 2), (v₁ - v₂)⟩ ⟨(-2 * v₁ + v₃ - 2), (-2 * v₁ + 2 * v₃ - 2), (-2 * v₁ - v₂ + 2 * v₃ - 2), (-2 * v₁ - v₂ + 3 * v₃ - 3)⟩
      ⟨⟨1, 3, [(((-(2 : K) * c₁)) / (c₂))]⟩,
       ⟨1, 2, [((((9 : K) * c₁)) / (c₂))]⟩,
       ⟨1, 1, [(((-(3 : K) * c₁ * s - (3 : K) * c₁)) / (c₂))]⟩,
       ⟨1, 1, [(-(3 : K))]⟩,
       ⟨1, 1, [(((s + (1 : K))) / (c₂))]⟩,
       ⟨1, 2, [((((6 : K) * c₁)) / (c₂ * c₂))]⟩,
       ⟨1, 2, [(((-(2 : K) * c₁ * s)) / (c₂ * c₂))]⟩,
       ⟨1, 3, [(((-(9 : K) * c₁ * c₁)) / (c₂ * c₂))]⟩,
       ⟨1, 3, [(((-(6 : K) * c₁ * s - (6 : K) * c₁)) / (c₂))]⟩,
       ⟨1, 5, [(((-(18 : K) * c₁ * c₁ * c₁ * s - (18 : K) * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂))]⟩,
       ⟨1, 5, [((((54 : K) * c₁ * c₁ * c₁)) / (c₂ * c₂))]⟩,
       ⟨1, 4, [(((-(27 : K) * c₁ * c₁ * s - (27 : K) * c₁ * c₁)) / (c₂ * s))]⟩,
       ⟨1, 4, [(((-(9 : K) * c₁ * c₁ * s - (9 : K) * c₁ * c₁)) / (c₂))]⟩,
       ⟨1, 6, [((((54 : K) * c₁ * c₁ * c₁ * s + (54 : K) * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂))]⟩,
       ⟨1, 2, [(-(6 : K) * c₁)]⟩,
       ⟨1, 2, [((((2 : K) * c₁ * s + (2 : K) * c₁)) / (c₂))]⟩,
       ⟨1, -2, [(((c₂ * c₂)) / ((6 : K) * c₁))]⟩,
       ⟨1, 1, [((((9 : K) * c₁)) / ((2 : K) * s))]⟩,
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
       ⟨1, 1, [(((c₁ * s + c₁)) / (c₂))]⟩,
       ⟨1, 1, [(s - (2 : K))]⟩,
       ⟨1, 3, [(((-(2 : K) * c₁ * s * s + (2 : K) * c₁ * s + (4 : K) * c₁)) / (c₂))]⟩,
       ⟨1, 2, [((((6 : K) * c₁ * c₁)) / (c₂ * c₂))]⟩,
       ⟨1, 2, [((((6 : K) * c₁)) / (c₂))]⟩,
       ⟨1, 3, [(((-(9 : K) * c₁ * c₁)) / (c₂ * c₂))]⟩,
       ⟨1, 5, [((((18 : K) * c₁ * c₁ * c₁ * s)) / (c₂ * c₂ * c₂))]⟩,
       ⟨1, 3, [(((-(9 : K) * c₁ * c₁)) / (c₂ * c₂))]⟩,
       ⟨1, 7, [(((-(108 : K) * c₁ * c₁ * c₁ * c₁ * s)) / (c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 7, [(((-(108 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s - (108 : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 8, [((((216 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s + (216 : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 9, [(((-(216 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (216 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s)) / (c₂ * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 7, [(((-(108 : K) * c₁ * c₁ * c₁ * c₁ * s - (108 : K) * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 7, [(((-(108 : K) * c₁ * c₁ * c₁ * c₁ * s - (108 : K) * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 1, [(2 : K)]⟩,
       ⟨1, 2, [(-(2 : K) * s)]⟩,
       ⟨1, 0, [(((-c₂)) / (c₁))]⟩,
       ⟨1, -1, [(((1 : K)) / ((2 : K)))]⟩,
       ⟨1, -2, [(((-(1 : K))) / ((2 : K) * s))]⟩,
       ⟨1, 0, [(((-c₁)) / (c₂))]⟩,
       ⟨⟨1, 0, [(((-(3 : K))) / ((2 : K)))]⟩, ⟨1, 0, [((((3 : K) * c₁)) / (s))]⟩, ⟨1, 0, [(((s + (1 : K))) / ((2 : K) * c₂))]⟩, ⟨1, 0, [(((-c₁ * s - c₁)) / (c₂ * s))]⟩⟩,
       ⟨⟨1, 1, [(2 : K)]⟩, ⟨1, -1, [(((-c₂)) / ((3 : K)))]⟩, ⟨1, 2, [((((6 : K) * c₁)) / (c₂ * c₂))]⟩, ⟨1, 0, [(((-c₁)) / (c₂))]⟩⟩,
       ⟨⟨1, 2, [(-(2 : K) * s)]⟩, ⟨1, 3, [(-(9 : K) * c₁)]⟩, ⟨1, 2, [((((2 : K) * s)) / (c₂))]⟩, ⟨1, 3, [((((9 : K) * c₁)) / (c₂))]⟩⟩⟩ := by
  dsimp (config := { zeta := true, beta := true, iota := true, proj := true }) only [B1StepStgCond]
  try generalize h__d5 : (((76 : K) * (s * s) * (v₁ : K)) - ((76 : K) * (s * s) * (v₂ : K)) + ((162 : K) * s * (v₁ : K)) - ((81 : K) * s * (v₂ : K)) - ((81 : K) * s * (v₃ : K)) + ((81 : K) * s) + ((81 : K) * (v₁ : K)) - ((81 : K) * (v₂ : K)) - ((81 : K) * (v₃ : K))) = d__5 at *
  try generalize h__d1 : (((2 : K) * (v₁ : K)) - (v₂ : K) - (v₃ : K) + (1 : K)) = d__1 at *
  try generalize h__d3 : ((v₁ : K) - (v₂ : K) - (v₃ : K)) = d__3 at *
  try generalize h__d4 : (((36 : K) * s) + (19 : K)) = d__4 at *
  try generalize h__d2 : ((v₁ : K) - (v₂ : K)) = d__2 at *
  try generalize h__d6 : (s + (1 : K)) = d__6 at *
  try generalize h__d7 : (s - (2 : K)) = d__7 at *
  try generalize h__d8 : (s - (3 : K)) = d__8 at *
  refine ⟨⟨by omega, by omega, by omega, by omega, by omega, by omega,
      by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
      by omega, by omega, by omega, by omega⟩,
     ⟨by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero (hs_nz3) (hc2))⟩, by b1_jp,
      (by b1_om), by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-2 : K) ≠ 0)) hc1) hs) (mul_ne_zero (hc2) hc2))⟩, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-9 : K) ≠ 0)) hs_nz3) hc1) hc1) (hc2))⟩, by b1_jp,
      (by b1_om), by b1_jp⟩,
     ⟨⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (54 : K) ≠ 0)) hs_nz3) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (54 : K) ≠ 0)) hs_nz3) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (54 : K) ≠ 0)) hs_nz3) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-6 : K) ≠ 0)) hc1) hs_nz3) (hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-6 : K) ≠ 0)) hc1) hs_nz3) (hc2)), by b1_om, by b1_om, by b1_eq⟩,
      by b1_jp,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-9 : K) ≠ 0)) hc1) hc1) (mul_ne_zero (hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩⟩,
     ⟨by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev⟩,
     ⟨by b1_jp, ⟨by b1_om, by b1_om, by b1_om, by b1_zto, by b1_nz_goal hs_nz4⟩, by b1_jp, by b1_jp,
      by b1_jp, (by b1_om), by b1_jp,
      by b1_jp, by b1_jp, (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_zto, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (216 : K) ≠ 0)) hs_nz3) hc1) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2) hc2) hc2))⟩, by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp⟩,
     ⟨⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (108 : K) ≠ 0)) hs_nz3) hc1) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (108 : K) ≠ 0)) hs_nz3) hc1) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (108 : K) ≠ 0)) hs_nz3) hc1) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (by norm_num : (2 : K) ≠ 0), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal mul_ne_zero ((by norm_num : (-2 : K) ≠ 0)) hs, by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero ((by norm_num : (-1 : K) ≠ 0)) hc2) (hc1)), by b1_om, by b1_om, by b1_eq⟩,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp⟩⟩

set_option linter.unusedVariables false in
set_option maxHeartbeats 2400000 in
private theorem c1a_Bp_mid_R0_cond {K : Type u} [Field K] [CharZero K]
    (v₁ v₂ v₃ : ℤ) {c₁ c₂ s : K}
    (hc1 : c₁ ≠ 0) (hc2 : c₂ ≠ 0) (hs : s ≠ 0)
    (hv2 : 0 ≤ v₂)
    (hlo : v₂ < v₁ - v₃)
    (hhi : v₁ - v₃ < 2 * v₂ + 1)
    (hneq : v₁ ≠ v₂)
    (hha : 2 * v₁ - v₂ - v₃ + 1 ≠ 0)
    (hv_nz1 : (((2 : K) * (v₁ : K)) - (v₂ : K) - (v₃ : K) + (1 : K)) ≠ 0)
    (hv_nz2 : ((v₁ : K) - (v₂ : K)) ≠ 0)
    (hv_nz3 : ((v₁ : K) - (v₂ : K) - (v₃ : K)) ≠ 0)
    (hs_nz1 : (((36 : K) * s) + (19 : K)) ≠ 0)
    (hs_nz2 : (((76 : K) * (s * s) * (v₁ : K)) - ((76 : K) * (s * s) * (v₂ : K)) + ((162 : K) * s * (v₁ : K)) - ((81 : K) * s * (v₂ : K)) - ((81 : K) * s * (v₃ : K)) + ((81 : K) * s) + ((81 : K) * (v₁ : K)) - ((81 : K) * (v₂ : K)) - ((81 : K) * (v₃ : K))) ≠ 0)
    (hs_nz3 : (s + (1 : K)) ≠ 0)
    (hs_nz4 : (s - (2 : K)) ≠ 0)
    (hs_nz5 : (s - (3 : K)) ≠ 0) :
    B1StepStgCond ⟨.XE (.TL), .XR, .XE (.TL), .XL, .XL, .XE (.TR), .XL, .XE (.TE 0), .XR, .XL, .XL, .XL, .XE (.TE 0), .XL, .XL, .XL⟩ (v₁) (v₂) (v₃) (c₁) c₂
      ⟨(-v₃), 0, (-v₂), (-v₂ + v₃ - 1)⟩ ⟨(-v₃), 0, (-v₂), (-v₂ + v₃ - 1)⟩ ⟨(-v₃), 0, (-v₂), (-v₂ + v₃ - 1)⟩
      ⟨⟨4, 0, [(-(2 : K))]⟩, ⟨4, 1, [(-(4 : K) * c₁)]⟩, ⟨4, 0, [(((1 : K)) / (c₂))]⟩, ⟨4, 1, [((((2 : K) * c₁)) / (c₂))]⟩⟩
      ⟨⟨4, 0, [(-(2 : K))]⟩, ⟨4, 1, [(-(6 : K) * c₁)]⟩, ⟨4, 0, [(((1 : K)) / (c₂))]⟩, ⟨4, 1, [((((3 : K) * c₁)) / (c₂))]⟩⟩
      ⟨⟨4, 0, [(-s - (1 : K))]⟩, ⟨4, 1, [(((-(3 : K) * c₁ * s - (3 : K) * c₁)) / (s))]⟩, ⟨4, 0, [((s) / (c₂))]⟩, ⟨4, 1, [((((3 : K) * c₁)) / (c₂))]⟩⟩
      ⟨(-v₃), (v₁ - v₃ + 1), (-v₂), (v₁ - v₂)⟩ ⟨(-v₃), (v₁ + v₂ - v₃ + 2), (-2 * v₂ - 1), (v₁ - v₂)⟩ ⟨(-v₁ - 1), (-v₁ + v₃ - 1), (-v₁ - v₂ + v₃ - 1), (-v₁ - v₂ + 2 * v₃ - 2)⟩
      ⟨⟨4, 1, [(((-(4 : K) * c₁)) / (c₂))]⟩,
       ⟨4, 1, [(((-(6 : K) * c₁)) / (c₂))]⟩,
       ⟨4, 1, [(((-(3 : K) * c₁ * s - (3 : K) * c₁)) / (c₂))]⟩,
       ⟨4, 0, [(4 : K)]⟩,
       ⟨4, 0, [(((-s - (1 : K))) / (c₂)), ((((6 : K) * c₁ * s + (6 : K) * c₁)) / (c₂ * s))]⟩,
       ⟨4, 1, [(((-(6 : K) * c₁)) / (c₂ * c₂))]⟩,
       ⟨4, 1, [((((2 : K) * c₁ * s)) / (c₂ * c₂)), (((-(12 : K) * c₁ * c₁)) / (c₂ * c₂))]⟩,
       ⟨4, 2, [((((9 : K) * c₁ * c₁)) / (c₂ * c₂))]⟩,
       ⟨4, 1, [(((-(8 : K) * c₁ * s - (8 : K) * c₁)) / (c₂))]⟩,
       ⟨4, 3, [(((-(18 : K) * c₁ * c₁ * c₁ * s - (18 : K) * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂))]⟩,
       ⟨4, 3, [((((72 : K) * c₁ * c₁ * c₁)) / (c₂ * c₂))]⟩,
       ⟨4, 2, [(((-(36 : K) * c₁ * c₁ * s - (36 : K) * c₁ * c₁)) / (c₂ * s))]⟩,
       ⟨4, 2, [(((-(12 : K) * c₁ * c₁ * s - (12 : K) * c₁ * c₁)) / (c₂)), (((-(72 : K) * c₁ * c₁ * c₁ * s - (72 : K) * c₁ * c₁ * c₁)) / (c₂ * s))]⟩,
       ⟨4, 3, [(((-(72 : K) * c₁ * c₁ * c₁ * s - (72 : K) * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂))]⟩,
       ⟨4, 1, [((8 : K) * c₁)]⟩,
       ⟨4, 1, [(((-(2 : K) * c₁ * s - (2 : K) * c₁)) / (c₂))]⟩,
       ⟨4, -1, [(((-c₂ * c₂)) / ((6 : K) * c₁)), (((-c₂ * c₂)) / (s))]⟩,
       ⟨4, 1, [((((9 : K) * c₁)) / ((2 : K) * s))]⟩,
       ⟨4, 0, [(1 : K), (((-(6 : K) * c₁)) / (s))]⟩,
       ⟨4, 0, [(1 : K), ((((6 : K) * c₁)) / (s))]⟩,
       ⟨4, 0, [(1 : K), (((-(6 : K) * c₁)) / (s))]⟩,
       ⟨3, 0, [c₁, (((-(6 : K) * (v₁ : K) * c₁ * c₁)) / (s)), ((((18 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ - (18 : K) * (v₁ : K) * c₁ * c₁ * c₁)) / (s * s))]⟩,
       ⟨3, 0, [c₂, (((-(6 : K) * (v₂ : K) * c₁ * c₂)) / (s)), ((((18 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₂ - (18 : K) * (v₂ : K) * c₁ * c₁ * c₂)) / (s * s))]⟩,
       ⟨3, 0, [(1 : K), (((-(6 : K) * (v₃ : K) * c₁)) / (s)), ((((18 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ - (18 : K) * (v₃ : K) * c₁ * c₁)) / (s * s))]⟩,
       ⟨4, 0, [c₁, ((((6 : K) * (v₁ : K) * c₁ * c₁)) / (s)), ((((18 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ - (18 : K) * (v₁ : K) * c₁ * c₁ * c₁)) / (s * s)), ((((36 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ - (108 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ + (72 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁)) / (s * s * s))]⟩,
       ⟨4, 0, [c₂, ((((6 : K) * (v₂ : K) * c₁ * c₂)) / (s)), ((((18 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₂ - (18 : K) * (v₂ : K) * c₁ * c₁ * c₂)) / (s * s)), ((((36 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂ - (108 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂ + (72 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂)) / (s * s * s))]⟩,
       ⟨1, 0, [(1 : K)]⟩,
       ⟨1, 0, [c₁]⟩,
       ⟨4, 0, [c₂, (((-(6 : K) * (v₂ : K) * c₁ * c₂)) / (s)), ((((18 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₂ - (18 : K) * (v₂ : K) * c₁ * c₁ * c₂)) / (s * s)), (((-(36 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂ + (108 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂ - (72 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂)) / (s * s * s))]⟩,
       ⟨4, 0, [(1 : K), (((-(6 : K) * (v₃ : K) * c₁)) / (s)), ((((18 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ - (18 : K) * (v₃ : K) * c₁ * c₁)) / (s * s)), (((-(36 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ + (108 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ - (72 : K) * (v₃ : K) * c₁ * c₁ * c₁)) / (s * s * s))]⟩,
       ⟨3, 0, [(((-c₁ * s - c₁)) / (c₂)), ((((6 : K) * (v₁ : K) * c₁ * c₁ * s + (6 : K) * (v₁ : K) * c₁ * c₁ + (6 : K) * c₁ * c₁ * s + (6 : K) * c₁ * c₁)) / (c₂ * s)), (((-(18 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * s - (18 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ - (18 : K) * (v₁ : K) * c₁ * c₁ * c₁ * s - (18 : K) * (v₁ : K) * c₁ * c₁ * c₁)) / (c₂ * s * s))]⟩,
       ⟨3, 0, [(-s + (3 : K)), ((((6 : K) * (v₂ : K) * c₁ * s + (6 : K) * (v₂ : K) * c₁ - (24 : K) * (v₃ : K) * c₁ + (6 : K) * c₁ * s + (6 : K) * c₁)) / (s)), (((-(18 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * s - (18 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ - (18 : K) * (v₂ : K) * c₁ * c₁ * s - (18 : K) * (v₂ : K) * c₁ * c₁ + (72 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ - (72 : K) * (v₃ : K) * c₁ * c₁)) / (s * s))]⟩,
       ⟨3, 1, [(((-(2 : K) * c₁ * s * s + (4 : K) * c₁ * s + (6 : K) * c₁)) / (c₂)), ((((12 : K) * (v₂ : K) * c₁ * c₁ * s * s + (24 : K) * (v₂ : K) * c₁ * c₁ * s + (12 : K) * (v₂ : K) * c₁ * c₁ - (48 : K) * (v₃ : K) * c₁ * c₁ * s - (48 : K) * (v₃ : K) * c₁ * c₁ + (12 : K) * c₁ * c₁ * s * s + (24 : K) * c₁ * c₁ * s + (12 : K) * c₁ * c₁)) / (c₂ * s)), (((-(36 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * s * s - (72 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * s - (36 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ - (36 : K) * (v₂ : K) * c₁ * c₁ * c₁ * s * s - (72 : K) * (v₂ : K) * c₁ * c₁ * c₁ * s - (36 : K) * (v₂ : K) * c₁ * c₁ * c₁ + (144 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * s + (144 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ - (144 : K) * (v₃ : K) * c₁ * c₁ * c₁ * s - (144 : K) * (v₃ : K) * c₁ * c₁ * c₁)) / (c₂ * s * s))]⟩,
       ⟨4, 1, [(((-(6 : K) * c₁ * c₁)) / (c₂ * c₂)), (((-(36 : K) * (v₁ : K) * c₁ * c₁ * c₁)) / (s * c₂ * c₂)), (((-(108 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ + (108 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * s * s)), (((-(216 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (648 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (432 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * s * s * s))]⟩,
       ⟨4, 1, [(((-(6 : K) * c₁)) / (c₂)), (((-(36 : K) * (v₂ : K) * c₁ * c₁)) / (c₂ * s)), (((-(108 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ + (108 : K) * (v₂ : K) * c₁ * c₁ * c₁)) / (c₂ * s * s)), (((-(216 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (648 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (432 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁)) / (c₂ * s * s * s))]⟩,
       ⟨4, 2, [((((9 : K) * c₁ * c₁)) / (c₂ * c₂)), (((-(54 : K) * (v₃ : K) * c₁ * c₁ * c₁)) / (s * c₂ * c₂)), ((((162 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ - (162 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * s * s)), (((-(324 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (972 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (648 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * s * s * s))]⟩,
       ⟨4, 3, [((((18 : K) * c₁ * c₁ * c₁ * s)) / (c₂ * c₂ * c₂)), (((-(108 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (108 : K) * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂)), ((((324 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (324 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / (s * c₂ * c₂ * c₂)), (((-(648 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (648 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / (s * s * c₂ * c₂ * c₂))]⟩,
       ⟨1, 2, [((((9 : K) * c₁ * c₁)) / (c₂ * c₂))]⟩,
       ⟨4, 4, [((((108 : K) * c₁ * c₁ * c₁ * c₁ * s)) / (c₂ * c₂ * c₂ * c₂)), (((-(648 : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂ * c₂)), (((-(3888 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / (s * c₂ * c₂ * c₂ * c₂)), ((((23328 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / (s * s * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨4, 4, [((((108 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s + (108 : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂ * c₂ * c₂)), ((((648 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s + (648 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (648 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s - (648 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / (s * c₂ * c₂ * c₂ * c₂ * c₂)), ((((1944 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s + (1944 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (3888 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s - (3888 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (1944 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s - (1944 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (1944 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s + (1944 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (1944 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s - (1944 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / (s * s * c₂ * c₂ * c₂ * c₂ * c₂)), ((((3888 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s + (3888 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (11664 : K) * (v₁ : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s - (11664 : K) * (v₁ : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (11664 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s - (11664 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (11664 : K) * (v₁ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s + (11664 : K) * (v₁ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (7776 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s + (7776 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (3888 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s - (3888 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (11664 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s + (11664 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (7776 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s - (7776 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / (s * s * s * c₂ * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨3, 4, [((((324 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s + (324 : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂ * c₂ * c₂)), (((-(1296 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s + (648 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s + (1944 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (648 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s + (1296 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s + (648 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (648 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (3888 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s - (4536 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (648 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s + (648 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / (s * c₂ * c₂ * c₂ * c₂ * c₂)), ((((5832 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s + (5832 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (3888 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s + (7776 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s + (3888 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (3888 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (23328 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s - (27216 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (11664 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s + (9720 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s - (1944 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (1944 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (3888 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s - (1944 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (3888 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (7776 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s - (3888 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (5832 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (7776 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s - (1944 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (1944 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s + (27216 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s + (29160 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (1944 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (19440 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s - (17496 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (3888 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s + (3888 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s)) / (s * s * c₂ * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨4, 5, [(((-(216 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (216 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s)) / (c₂ * c₂ * c₂ * c₂ * c₂)), ((((1296 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s + (1296 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂ * c₂ * c₂)), ((((7776 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s + (7776 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / (s * c₂ * c₂ * c₂ * c₂ * c₂)), (((-(46656 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s - (46656 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / (s * s * c₂ * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨4, 4, [((((108 : K) * c₁ * c₁ * c₁ * c₁ * s + (108 : K) * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂ * c₂)), ((((648 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s + (648 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (648 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s - (648 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / (s * c₂ * c₂ * c₂ * c₂)), ((((1944 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s + (1944 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (3888 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s - (3888 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (1944 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s - (1944 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (1944 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s + (1944 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (1944 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s - (1944 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / (s * s * c₂ * c₂ * c₂ * c₂)), ((((3888 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s + (3888 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (11664 : K) * (v₂ : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s - (11664 : K) * (v₂ : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (11664 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s - (11664 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (11664 : K) * (v₂ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s + (11664 : K) * (v₂ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (7776 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s + (7776 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (3888 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s - (3888 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (11664 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s + (11664 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (7776 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s - (7776 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / (s * s * s * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨4, 4, [((((108 : K) * c₁ * c₁ * c₁ * c₁ * s + (108 : K) * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂ * c₂)), ((((648 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s + (648 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (648 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s - (648 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / (s * c₂ * c₂ * c₂ * c₂)), ((((1944 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s + (1944 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (3888 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s - (3888 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (1944 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s - (1944 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (1944 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s + (1944 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (1944 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s - (1944 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / (s * s * c₂ * c₂ * c₂ * c₂)), ((((3888 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s + (3888 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (11664 : K) * (v₂ : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s - (11664 : K) * (v₂ : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (11664 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s - (11664 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (11664 : K) * (v₂ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s + (11664 : K) * (v₂ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (7776 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s + (7776 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (3888 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s - (3888 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (11664 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s + (11664 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (7776 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s - (7776 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / (s * s * s * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨3, 0, [(-(3 : K)), ((((12 : K) * (v₁ : K) * c₁ * s - (6 : K) * (v₂ : K) * c₁ * s - (6 : K) * (v₂ : K) * c₁ - (6 : K) * (v₃ : K) * c₁ * s + (24 : K) * (v₃ : K) * c₁ + (6 : K) * c₁ * s - (6 : K) * c₁)) / (s)), (((-(72 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * s + (72 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * s - (144 : K) * (v₁ : K) * c₁ * c₁ * s + (18 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * s + (18 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ + (54 : K) * (v₂ : K) * c₁ * c₁ * s + (18 : K) * (v₂ : K) * c₁ * c₁ - (18 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * s - (72 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ + (54 : K) * (v₃ : K) * c₁ * c₁ * s + (72 : K) * (v₃ : K) * c₁ * c₁ - (36 : K) * c₁ * c₁ * s)) / (s * s))]⟩,
       ⟨4, 1, [((2 : K) * s), (-(12 : K) * (v₁ : K) * c₁ + (12 : K) * (v₃ : K) * c₁ - (12 : K) * c₁), ((((36 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ - (72 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ + (108 : K) * (v₁ : K) * c₁ * c₁ - (72 : K) * (v₂ : K) * c₁ * c₁ + (36 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ - (36 : K) * (v₃ : K) * c₁ * c₁)) / (s)), (((-(72 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ + (216 : K) * (v₁ : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ - (432 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ + (432 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ - (216 : K) * (v₁ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ + (432 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ - (360 : K) * (v₁ : K) * c₁ * c₁ * c₁ - (432 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ + (432 : K) * (v₂ : K) * c₁ * c₁ * c₁ + (72 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ - (72 : K) * (v₃ : K) * c₁ * c₁ * c₁)) / (s * s))]⟩,
       ⟨4, 0, [(((-c₂)) / (c₁)), ((((6 : K) * (v₁ : K) * c₂ - (6 : K) * (v₂ : K) * c₂)) / (s)), (((-(18 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₂ + (36 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₂ - (18 : K) * (v₁ : K) * c₁ * c₂ - (18 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₂ + (18 : K) * (v₂ : K) * c₁ * c₂)) / (s * s)), ((((36 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₂ - (108 : K) * (v₁ : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₂ + (108 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₂ + (108 : K) * (v₁ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₂ - (216 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₂ + (72 : K) * (v₁ : K) * c₁ * c₁ * c₂ - (36 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₂ + (108 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₂ - (72 : K) * (v₂ : K) * c₁ * c₁ * c₂)) / (s * s * s))]⟩,
       ⟨1, 0, [(((-(1 : K))) / ((3 : K)))]⟩,
       ⟨1, -1, [(((1 : K)) / ((2 : K) * s))]⟩,
       ⟨3, 0, [(((-c₁)) / (c₂)), (((-(6 : K) * (v₁ : K) * c₁ * c₁ + (6 : K) * (v₂ : K) * c₁ * c₁)) / (c₂ * s)), (((-(18 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ + (36 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ + (18 : K) * (v₁ : K) * c₁ * c₁ * c₁ - (18 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ - (18 : K) * (v₂ : K) * c₁ * c₁ * c₁)) / (c₂ * s * s))]⟩,
       ⟨⟨1, 0, [(((-(4 : K))) / ((3 : K)))]⟩, ⟨1, 0, [((((4 : K) * c₁)) / (s))]⟩, ⟨1, 0, [(((s + (1 : K))) / ((3 : K) * c₂))]⟩, ⟨1, 0, [(((-c₁ * s - c₁)) / (c₂ * s))]⟩⟩,
       ⟨⟨3, 0, [(-(3 : K)), ((((12 : K) * (v₁ : K) * c₁ * s - (6 : K) * (v₂ : K) * c₁ * s - (6 : K) * (v₂ : K) * c₁ - (6 : K) * (v₃ : K) * c₁ * s + (24 : K) * (v₃ : K) * c₁ + (6 : K) * c₁ * s - (6 : K) * c₁)) / (s)), (((-(72 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * s + (72 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * s - (144 : K) * (v₁ : K) * c₁ * c₁ * s + (18 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * s + (18 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ + (54 : K) * (v₂ : K) * c₁ * c₁ * s + (18 : K) * (v₂ : K) * c₁ * c₁ - (18 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * s - (72 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ + (54 : K) * (v₃ : K) * c₁ * c₁ * s + (72 : K) * (v₃ : K) * c₁ * c₁ - (36 : K) * c₁ * c₁ * s)) / (s * s))]⟩, ⟨3, -1, [(((-c₂)) / ((2 : K))), ((((2 : K) * (v₁ : K) * c₁ * c₂ * s - (3 : K) * (v₁ : K) * c₁ * c₂ - (v₂ : K) * c₁ * c₂ * s + (2 : K) * (v₂ : K) * c₁ * c₂ - (v₃ : K) * c₁ * c₂ * s + (4 : K) * (v₃ : K) * c₁ * c₂ + c₁ * c₂ * s - (4 : K) * c₁ * c₂)) / (s)), (((-(9 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₂ - (18 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₂ * s + (12 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₂ + (6 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₂ * s + (24 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₂ - (6 : K) * (v₁ : K) * c₁ * c₁ * c₂ * s - (15 : K) * (v₁ : K) * c₁ * c₁ * c₂ + (9 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₂ * s + (6 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₂ * s - (24 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₂ - (3 : K) * (v₂ : K) * c₁ * c₁ * c₂ * s + (12 : K) * (v₂ : K) * c₁ * c₁ * c₂ - (3 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₂ * s - (12 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₂ + (3 : K) * (v₃ : K) * c₁ * c₁ * c₂ * s + (36 : K) * (v₃ : K) * c₁ * c₁ * c₂ - (6 : K) * c₁ * c₁ * c₂)) / (s * s))]⟩, ⟨3, 1, [(((-(6 : K) * c₁)) / (c₂ * c₂))]⟩, ⟨3, 0, [(((-c₁)) / (c₂)), (((-(6 : K) * (v₁ : K) * c₁ * c₁ + (6 : K) * (v₂ : K) * c₁ * c₁)) / (c₂ * s)), (((-(18 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ + (36 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ + (18 : K) * (v₁ : K) * c₁ * c₁ * c₁ - (18 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ - (18 : K) * (v₂ : K) * c₁ * c₁ * c₁)) / (c₂ * s * s))]⟩⟩,
       ⟨⟨4, 1, [((2 : K) * s), (-(12 : K) * (v₁ : K) * c₁ + (12 : K) * (v₃ : K) * c₁ - (12 : K) * c₁), ((((36 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ - (72 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ + (108 : K) * (v₁ : K) * c₁ * c₁ - (72 : K) * (v₂ : K) * c₁ * c₁ + (36 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ - (36 : K) * (v₃ : K) * c₁ * c₁)) / (s)), (((-(72 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ + (216 : K) * (v₁ : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ - (432 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ + (432 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ - (216 : K) * (v₁ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ + (432 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ - (360 : K) * (v₁ : K) * c₁ * c₁ * c₁ - (432 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ + (432 : K) * (v₂ : K) * c₁ * c₁ * c₁ + (72 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ - (72 : K) * (v₃ : K) * c₁ * c₁ * c₁)) / (s * s))]⟩, ⟨4, 2, [((9 : K) * c₁), (((-(54 : K) * (v₁ : K) * c₁ * c₁ + (54 : K) * (v₃ : K) * c₁ * c₁ - (54 : K) * c₁ * c₁)) / (s)), ((((162 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ - (324 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ + (486 : K) * (v₁ : K) * c₁ * c₁ * c₁ - (324 : K) * (v₂ : K) * c₁ * c₁ * c₁ + (162 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ - (162 : K) * (v₃ : K) * c₁ * c₁ * c₁)) / (s * s)), (((-(324 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ + (972 : K) * (v₁ : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ - (1944 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ + (1944 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (972 : K) * (v₁ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ + (1944 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ - (1620 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ - (1944 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ + (1944 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (324 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ - (324 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁)) / (s * s * s))]⟩, ⟨4, 1, [(((-(2 : K) * s)) / (c₂)), ((((12 : K) * (v₁ : K) * c₁ - (12 : K) * (v₂ : K) * c₁ + (12 : K) * c₁)) / (c₂)), (((-(36 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ + (72 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ - (108 : K) * (v₁ : K) * c₁ * c₁ - (36 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ + (108 : K) * (v₂ : K) * c₁ * c₁)) / (c₂ * s)), ((((72 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ - (216 : K) * (v₁ : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ + (432 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ + (216 : K) * (v₁ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ - (864 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ + (360 : K) * (v₁ : K) * c₁ * c₁ * c₁ - (72 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ + (432 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ - (360 : K) * (v₂ : K) * c₁ * c₁ * c₁)) / (c₂ * s * s))]⟩, ⟨4, 2, [(((-(9 : K) * c₁)) / (c₂)), ((((54 : K) * (v₁ : K) * c₁ * c₁ - (54 : K) * (v₂ : K) * c₁ * c₁)) / (c₂ * s)), (((-(162 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ + (324 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ - (162 : K) * (v₁ : K) * c₁ * c₁ * c₁ - (162 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ + (162 : K) * (v₂ : K) * c₁ * c₁ * c₁)) / (c₂ * s * s)), ((((324 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ - (972 : K) * (v₁ : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (972 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ + (972 : K) * (v₁ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (1944 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (648 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ - (324 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (972 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (648 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁)) / (c₂ * s * s * s))]⟩⟩⟩ := by
  dsimp (config := { zeta := true, beta := true, iota := true, proj := true }) only [B1StepStgCond]
  try generalize h__d5 : (((76 : K) * (s * s) * (v₁ : K)) - ((76 : K) * (s * s) * (v₂ : K)) + ((162 : K) * s * (v₁ : K)) - ((81 : K) * s * (v₂ : K)) - ((81 : K) * s * (v₃ : K)) + ((81 : K) * s) + ((81 : K) * (v₁ : K)) - ((81 : K) * (v₂ : K)) - ((81 : K) * (v₃ : K))) = d__5 at *
  try generalize h__d1 : (((2 : K) * (v₁ : K)) - (v₂ : K) - (v₃ : K) + (1 : K)) = d__1 at *
  try generalize h__d3 : ((v₁ : K) - (v₂ : K) - (v₃ : K)) = d__3 at *
  try generalize h__d4 : (((36 : K) * s) + (19 : K)) = d__4 at *
  try generalize h__d2 : ((v₁ : K) - (v₂ : K)) = d__2 at *
  try generalize h__d6 : (s + (1 : K)) = d__6 at *
  try generalize h__d7 : (s - (2 : K)) = d__7 at *
  try generalize h__d8 : (s - (3 : K)) = d__8 at *
  refine ⟨⟨by omega, by omega, by omega, by omega, by omega, by omega,
      by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
      by omega, by omega, by omega, by omega⟩,
     ⟨by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero ((by norm_num : (-1 : K) ≠ 0)) hs_nz3) (hc2))⟩, by b1_jp,
      (by b1_om), by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (2 : K) ≠ 0)) hc1) hs) (mul_ne_zero (hc2) hc2))⟩, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-12 : K) ≠ 0)) hs_nz3) hc1) hc1) (hc2))⟩, by b1_jp,
      (by b1_om), by b1_jp⟩,
     ⟨⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-72 : K) ≠ 0)) hs_nz3) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-72 : K) ≠ 0)) hs_nz3) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-72 : K) ≠ 0)) hs_nz3) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-8 : K) ≠ 0)) hc1) hs_nz3) (hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-8 : K) ≠ 0)) hc1) hs_nz3) (hc2)), by b1_om, by b1_om, by b1_eq⟩,
      by b1_jp,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (9 : K) ≠ 0)) hc1) hc1) (mul_ne_zero (hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩⟩,
     ⟨by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev⟩,
     ⟨by b1_jp, ⟨by b1_om, by b1_om, by b1_om, by b1_zto, by b1_nz_goal mul_ne_zero ((by norm_num : (-1 : K) ≠ 0)) hs_nz5⟩, by b1_jp, by b1_jp,
      by b1_jp, (by b1_om), by b1_jp,
      by b1_jp, by b1_jp, (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_zto, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (324 : K) ≠ 0)) hs_nz3) hc1) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2) hc2) hc2))⟩, by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp⟩,
     ⟨⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-108 : K) ≠ 0)) hs_nz3) hc1) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-108 : K) ≠ 0)) hs_nz3) hc1) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-108 : K) ≠ 0)) hs_nz3) hc1) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (by norm_num : (-3 : K) ≠ 0), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal mul_ne_zero ((by norm_num : (2 : K) ≠ 0)) hs, by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero ((by norm_num : (-1 : K) ≠ 0)) hc2) (hc1)), by b1_om, by b1_om, by b1_eq⟩,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp⟩⟩

set_option linter.unusedVariables false in
set_option maxHeartbeats 2400000 in
private theorem c1a_Bp_mid_R1_cond {K : Type u} [Field K] [CharZero K]
    (v₁ v₂ v₃ : ℤ) {c₁ c₂ s : K}
    (hc1 : c₁ ≠ 0) (hc2 : c₂ ≠ 0) (hs : s ≠ 0)
    (hv2 : 0 ≤ v₂)
    (hlo : v₂ < v₁ - v₃)
    (hhi : v₁ - v₃ < 2 * v₂ + 1)
    (hneq : v₁ ≠ v₂)
    (hha : 2 * v₁ - v₂ - v₃ + 1 ≠ 0)
    (hv_nz1 : (((2 : K) * (v₁ : K)) - (v₂ : K) - (v₃ : K) + (1 : K)) ≠ 0)
    (hv_nz2 : ((v₁ : K) - (v₂ : K)) ≠ 0)
    (hv_nz3 : ((v₁ : K) - (v₂ : K) - (v₃ : K)) ≠ 0)
    (hs_nz1 : (((36 : K) * s) + (19 : K)) ≠ 0)
    (hs_nz2 : (((76 : K) * (s * s) * (v₁ : K)) - ((76 : K) * (s * s) * (v₂ : K)) + ((162 : K) * s * (v₁ : K)) - ((81 : K) * s * (v₂ : K)) - ((81 : K) * s * (v₃ : K)) + ((81 : K) * s) + ((81 : K) * (v₁ : K)) - ((81 : K) * (v₂ : K)) - ((81 : K) * (v₃ : K))) ≠ 0)
    (hs_nz3 : (s + (1 : K)) ≠ 0)
    (hs_nz4 : (s - (2 : K)) ≠ 0)
    (hs_nz5 : (s - (3 : K)) ≠ 0) :
    B1StepStgCond ⟨.XE (.TL), .XR, .XE (.TL), .XL, .XL, .XE (.TR), .XL, .XL, .XR, .XL, .XL, .XL, .XE (.TE 1), .XL, .XL, .XL⟩ (v₁) (v₂) (v₃) (c₁) c₂
      ⟨(-v₃), 0, (-v₂), (-v₂ + v₃ - 1)⟩ ⟨(-v₃), 0, (-v₂), (-v₂ + v₃ - 1)⟩ ⟨(-v₁ - 1), (-v₁ + v₃ - 1), (-v₁ - v₂ + v₃ - 1), (-v₁ - v₂ + 2 * v₃ - 2)⟩
      ⟨⟨4, 0, [(-(3 : K))]⟩, ⟨4, 1, [(((-(3 : K) * c₁)) / ((2 : K)))]⟩, ⟨4, 0, [(((2 : K)) / (c₂))]⟩, ⟨4, 1, [((c₁) / (c₂))]⟩⟩
      ⟨⟨4, 0, [(-(4 : K))]⟩, ⟨4, 1, [(((-(4 : K) * c₁)) / ((3 : K)))]⟩, ⟨4, 0, [(((3 : K)) / (c₂))]⟩, ⟨4, 1, [((c₁) / (c₂))]⟩⟩
      ⟨⟨4, 1, [((2 : K) * s), (-(12 : K) * (v₁ : K) * c₁ + (12 : K) * (v₃ : K) * c₁ - (12 : K) * c₁), ((((36 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ - (72 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ + (108 : K) * (v₁ : K) * c₁ * c₁ - (72 : K) * (v₂ : K) * c₁ * c₁ + (36 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ - (36 : K) * (v₃ : K) * c₁ * c₁)) / (s)), (((-(72 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ + (216 : K) * (v₁ : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ - (432 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ + (432 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ - (216 : K) * (v₁ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ + (432 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ - (360 : K) * (v₁ : K) * c₁ * c₁ * c₁ - (432 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ + (432 : K) * (v₂ : K) * c₁ * c₁ * c₁ + (72 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ - (72 : K) * (v₃ : K) * c₁ * c₁ * c₁)) / (s * s))]⟩, ⟨4, 2, [((9 : K) * c₁), (((-(54 : K) * (v₁ : K) * c₁ * c₁ + (54 : K) * (v₃ : K) * c₁ * c₁ - (54 : K) * c₁ * c₁)) / (s)), ((((162 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ - (324 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ + (486 : K) * (v₁ : K) * c₁ * c₁ * c₁ - (324 : K) * (v₂ : K) * c₁ * c₁ * c₁ + (162 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ - (162 : K) * (v₃ : K) * c₁ * c₁ * c₁)) / (s * s)), (((-(324 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ + (972 : K) * (v₁ : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ - (1944 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ + (1944 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (972 : K) * (v₁ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ + (1944 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ - (1620 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ - (1944 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ + (1944 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (324 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ - (324 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁)) / (s * s * s))]⟩, ⟨4, 1, [(((-(2 : K) * s)) / (c₂)), ((((12 : K) * (v₁ : K) * c₁ - (12 : K) * (v₂ : K) * c₁ + (12 : K) * c₁)) / (c₂)), (((-(36 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ + (72 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ - (108 : K) * (v₁ : K) * c₁ * c₁ - (36 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ + (108 : K) * (v₂ : K) * c₁ * c₁)) / (c₂ * s)), ((((72 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ - (216 : K) * (v₁ : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ + (432 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ + (216 : K) * (v₁ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ - (864 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ + (360 : K) * (v₁ : K) * c₁ * c₁ * c₁ - (72 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ + (432 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ - (360 : K) * (v₂ : K) * c₁ * c₁ * c₁)) / (c₂ * s * s))]⟩, ⟨4, 2, [(((-(9 : K) * c₁)) / (c₂)), ((((54 : K) * (v₁ : K) * c₁ * c₁ - (54 : K) * (v₂ : K) * c₁ * c₁)) / (c₂ * s)), (((-(162 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ + (324 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ - (162 : K) * (v₁ : K) * c₁ * c₁ * c₁ - (162 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ + (162 : K) * (v₂ : K) * c₁ * c₁ * c₁)) / (c₂ * s * s)), ((((324 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ - (972 : K) * (v₁ : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (972 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ + (972 : K) * (v₁ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (1944 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (648 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ - (324 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (972 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (648 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁)) / (c₂ * s * s * s))]⟩⟩
      ⟨(v₁ - 2 * v₃ + 1), (2 * v₁ - 2 * v₃ + 2), (-v₂), (v₁ - v₂)⟩ ⟨(-v₁ - 1), (v₁ + v₂ - v₃ + 2), (-v₁ - 2 * v₂ + v₃ - 2), (v₁ - v₂)⟩ ⟨(-2 * v₁ + v₃ - 2), (-2 * v₁ + 2 * v₃ - 2), (-2 * v₁ - v₂ + 2 * v₃ - 2), (-2 * v₁ - v₂ + 3 * v₃ - 3)⟩
      ⟨⟨4, 1, [(((-(3 : K) * c₁)) / (c₂))]⟩,
       ⟨4, 1, [(((-(4 : K) * c₁)) / (c₂))]⟩,
       ⟨4, 3, [(((-(18 : K) * c₁ * s)) / (c₂)), ((((216 : K) * (v₁ : K) * c₁ * c₁ - (108 : K) * (v₂ : K) * c₁ * c₁ - (108 : K) * (v₃ : K) * c₁ * c₁ + (108 : K) * c₁ * c₁)) / (c₂)), (((-(1296 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ + (1296 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ + (1296 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ - (1944 : K) * (v₁ : K) * c₁ * c₁ * c₁ - (324 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ - (648 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ + (1620 : K) * (v₂ : K) * c₁ * c₁ * c₁ - (324 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ + (324 : K) * (v₃ : K) * c₁ * c₁ * c₁)) / (c₂ * s)), ((((5184 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ - (7776 : K) * (v₁ : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (7776 : K) * (v₁ : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ + (15552 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ + (3888 : K) * (v₁ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (7776 : K) * (v₁ : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ - (23328 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (3888 : K) * (v₁ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ - (7776 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ + (6480 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ - (648 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (1944 : K) * (v₂ : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ + (7776 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (1944 : K) * (v₂ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ + (7776 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ - (7128 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (648 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ + (648 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁)) / (c₂ * s * s))]⟩,
       ⟨4, 0, [(12 : K)]⟩,
       ⟨4, 1, [((((4 : K) * s)) / (c₂)), (((-(24 : K) * (v₁ : K) * c₁ + (24 : K) * (v₃ : K) * c₁ - (105 : K) * c₁)) / (c₂)), ((((72 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ - (144 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ + (702 : K) * (v₁ : K) * c₁ * c₁ - (144 : K) * (v₂ : K) * c₁ * c₁ + (72 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ - (558 : K) * (v₃ : K) * c₁ * c₁ + (486 : K) * c₁ * c₁)) / (c₂ * s)), (((-(144 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ + (432 : K) * (v₁ : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ - (2322 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ + (864 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ - (432 : K) * (v₁ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ + (3780 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ - (5094 : K) * (v₁ : K) * c₁ * c₁ * c₁ - (864 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ + (3780 : K) * (v₂ : K) * c₁ * c₁ * c₁ + (144 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ - (1458 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ + (1314 : K) * (v₃ : K) * c₁ * c₁ * c₁)) / (c₂ * s * s))]⟩,
       ⟨4, 2, [((((81 : K) * c₁)) / (c₂ * c₂)), (((-(486 : K) * (v₁ : K) * c₁ * c₁ + (486 : K) * (v₂ : K) * c₁ * c₁)) / (s * c₂ * c₂)), ((((1458 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ - (2916 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ + (1458 : K) * (v₁ : K) * c₁ * c₁ * c₁ + (1458 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ - (1458 : K) * (v₂ : K) * c₁ * c₁ * c₁)) / (c₂ * c₂ * s * s)), (((-(2916 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ + (8748 : K) * (v₁ : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (8748 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ - (8748 : K) * (v₁ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (17496 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (5832 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ + (2916 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (8748 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (5832 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * s * s * s))]⟩,
       ⟨4, 2, [(((-(2 : K) * c₁ * s)) / (c₂ * c₂)), ((((24 : K) * (v₁ : K) * c₁ * c₁ - (24 : K) * (v₂ : K) * c₁ * c₁ + (105 : K) * c₁ * c₁)) / ((2 : K) * c₂ * c₂)), (((-(36 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ + (72 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ - (351 : K) * (v₁ : K) * c₁ * c₁ * c₁ - (36 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ + (351 : K) * (v₂ : K) * c₁ * c₁ * c₁)) / (s * c₂ * c₂)), ((((72 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ - (216 : K) * (v₁ : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (1161 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ + (216 : K) * (v₁ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (2322 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (1089 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ - (72 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (1161 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (1089 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * s * s))]⟩,
       ⟨4, 3, [(((-(9 : K) * c₁ * c₁)) / (c₂ * c₂)), ((((54 : K) * (v₁ : K) * c₁ * c₁ * c₁ - (54 : K) * (v₂ : K) * c₁ * c₁ * c₁)) / (s * c₂ * c₂)), (((-(162 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ + (324 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (162 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ - (162 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (162 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * s * s)), ((((324 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (972 : K) * (v₁ : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (972 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (972 : K) * (v₁ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (1944 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (648 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (324 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (972 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (648 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * s * s * s))]⟩,
       ⟨4, 2, [((((24 : K) * c₁ * s)) / (c₂)), (((-(144 : K) * (v₁ : K) * c₁ * c₁ + (144 : K) * (v₃ : K) * c₁ * c₁ - (144 : K) * c₁ * c₁)) / (c₂)), ((((432 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ - (864 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ + (1296 : K) * (v₁ : K) * c₁ * c₁ * c₁ - (864 : K) * (v₂ : K) * c₁ * c₁ * c₁ + (432 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ - (432 : K) * (v₃ : K) * c₁ * c₁ * c₁)) / (c₂ * s)), (((-(864 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ + (2592 : K) * (v₁ : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ - (5184 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ + (5184 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (2592 : K) * (v₁ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ + (5184 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ - (4320 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ - (5184 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ + (5184 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (864 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ - (864 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁)) / (c₂ * s * s))]⟩,
       ⟨4, 5, [(((-(18 : K) * c₁ * c₁ * c₁ * s)) / (c₂ * c₂ * c₂)), ((((216 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ - (108 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (108 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ + (108 : K) * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂)), (((-(1296 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (1296 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (1296 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (1944 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (324 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (648 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (1620 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (324 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (324 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / (s * c₂ * c₂ * c₂)), ((((5184 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (7776 : K) * (v₁ : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (7776 : K) * (v₁ : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (15552 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (3888 : K) * (v₁ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (7776 : K) * (v₁ : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (23328 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (3888 : K) * (v₁ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (7776 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (6480 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (648 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (1944 : K) * (v₂ : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (7776 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (1944 : K) * (v₂ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (7776 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (7128 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (648 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (648 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / (s * s * c₂ * c₂ * c₂))]⟩,
       ⟨4, 4, [(((-(54 : K) * c₁ * c₁ * c₁)) / (c₂ * c₂)), ((((324 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ - (324 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁)) / (s * c₂ * c₂)), (((-(972 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (1944 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (972 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (972 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (972 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * s * s)), ((((1944 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (5832 : K) * (v₁ : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (5832 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (5832 : K) * (v₁ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (11664 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (3888 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (1944 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (5832 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (3888 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * s * s * s))]⟩,
       ⟨4, 3, [((((108 : K) * c₁ * c₁)) / (c₂)), (((-(648 : K) * (v₁ : K) * c₁ * c₁ * c₁ + (648 : K) * (v₃ : K) * c₁ * c₁ * c₁ - (648 : K) * c₁ * c₁ * c₁)) / (c₂ * s)), ((((1944 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ - (3888 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ + (5832 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ - (3888 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (1944 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ - (1944 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁)) / (c₂ * s * s)), (((-(3888 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (11664 : K) * (v₁ : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (23328 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (23328 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (11664 : K) * (v₁ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (23328 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (19440 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (23328 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (23328 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (3888 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (3888 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / (c₂ * s * s * s))]⟩,
       ⟨4, 3, [((((8 : K) * c₁ * c₁ * s)) / ((3 : K) * c₂)), (((-(16 : K) * (v₁ : K) * c₁ * c₁ * c₁ + (16 : K) * (v₃ : K) * c₁ * c₁ * c₁ + (38 : K) * c₁ * c₁ * c₁)) / (c₂)), ((((48 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ - (96 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ - (180 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ - (96 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (48 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ + (276 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ - (324 : K) * c₁ * c₁ * c₁ * c₁)) / (c₂ * s)), (((-(96 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (288 : K) * (v₁ : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (396 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (576 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (288 : K) * (v₁ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (1368 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (2436 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (576 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (1368 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (96 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (972 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (1068 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / (c₂ * s * s))]⟩,
       ⟨4, 5, [(((-(216 : K) * c₁ * c₁ * c₁ * s)) / (c₂ * c₂ * c₂)), ((((2592 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ - (1296 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (1296 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ + (1296 : K) * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂)), (((-(15552 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (15552 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (15552 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (23328 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (3888 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (7776 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (19440 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (3888 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (3888 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / (s * c₂ * c₂ * c₂)), ((((62208 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (93312 : K) * (v₁ : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (93312 : K) * (v₁ : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (186624 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (46656 : K) * (v₁ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (93312 : K) * (v₁ : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (279936 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (46656 : K) * (v₁ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (93312 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (77760 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (7776 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (23328 : K) * (v₂ : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (93312 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (23328 : K) * (v₂ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (93312 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (85536 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (7776 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (7776 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / (s * s * c₂ * c₂ * c₂))]⟩,
       ⟨4, 1, [((6 : K) * c₁)]⟩,
       ⟨4, 2, [((((2 : K) * c₁ * s)) / (c₂)), (((-(12 : K) * (v₁ : K) * c₁ * c₁ + (12 : K) * (v₃ : K) * c₁ * c₁ - (12 : K) * c₁ * c₁)) / (c₂)), ((((36 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ - (72 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ + (108 : K) * (v₁ : K) * c₁ * c₁ * c₁ - (72 : K) * (v₂ : K) * c₁ * c₁ * c₁ + (36 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ - (36 : K) * (v₃ : K) * c₁ * c₁ * c₁)) / (c₂ * s)), (((-(72 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ + (216 : K) * (v₁ : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ - (432 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ + (432 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (216 : K) * (v₁ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ + (432 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ - (360 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ - (432 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ + (432 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (72 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ - (72 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁)) / (c₂ * s * s))]⟩,
       ⟨4, -2, [(((c₂ * c₂)) / ((81 : K) * c₁)), ((((8 : K) * (v₁ : K) * c₂ * c₂ - (8 : K) * (v₂ : K) * c₂ * c₂ + (27 : K) * c₂ * c₂)) / ((108 : K) * s)), ((((4 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₂ * c₂ - (8 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₂ * c₂ + (23 : K) * (v₁ : K) * c₁ * c₂ * c₂ + (4 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₂ * c₂ - (23 : K) * (v₂ : K) * c₁ * c₂ * c₂)) / ((18 : K) * s * s)), ((((8 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₂ * c₂ - (24 : K) * (v₁ : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₂ * c₂ + (57 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₂ * c₂ + (24 : K) * (v₁ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₂ * c₂ - (114 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₂ * c₂ - (65 : K) * (v₁ : K) * c₁ * c₁ * c₂ * c₂ - (8 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₂ * c₂ + (57 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₂ * c₂ + (65 : K) * (v₂ : K) * c₁ * c₁ * c₂ * c₂)) / ((18 : K) * s * s * s))]⟩,
       ⟨4, 1, [((((9 : K) * c₁)) / ((2 : K) * s))]⟩,
       ⟨4, 0, [(1 : K), (((-(81 : K) * c₁)) / ((4 : K) * s))]⟩,
       ⟨4, 0, [(1 : K), ((((81 : K) * c₁)) / ((4 : K) * s))]⟩,
       ⟨4, 0, [(1 : K), (((-(105 : K) * c₁)) / ((4 : K) * s))]⟩,
       ⟨4, 0, [c₁, (((-(81 : K) * (v₁ : K) * c₁ * c₁)) / ((4 : K) * s)), ((((6561 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ - (6561 : K) * (v₁ : K) * c₁ * c₁ * c₁)) / ((32 : K) * s * s)), (((-(177147 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ + (531441 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ - (354294 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁)) / ((128 : K) * s * s * s))]⟩,
       ⟨4, 0, [c₂, (((-(81 : K) * (v₂ : K) * c₁ * c₂)) / ((4 : K) * s)), ((((6561 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₂ - (6561 : K) * (v₂ : K) * c₁ * c₁ * c₂)) / ((32 : K) * s * s)), (((-(177147 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂ + (531441 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂ - (354294 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂)) / ((128 : K) * s * s * s))]⟩,
       ⟨1, 0, [(1 : K)]⟩,
       ⟨4, 0, [c₁, ((((81 : K) * (v₁ : K) * c₁ * c₁)) / ((4 : K) * s)), ((((6561 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ - (6561 : K) * (v₁ : K) * c₁ * c₁ * c₁)) / ((32 : K) * s * s)), ((((177147 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ - (531441 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ + (354294 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁)) / ((128 : K) * s * s * s))]⟩,
       ⟨4, 0, [c₂, ((((81 : K) * (v₂ : K) * c₁ * c₂)) / ((4 : K) * s)), ((((6561 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₂ - (6561 : K) * (v₂ : K) * c₁ * c₁ * c₂)) / ((32 : K) * s * s)), ((((177147 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂ - (531441 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂ + (354294 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂)) / ((128 : K) * s * s * s))]⟩,
       ⟨1, 0, [(1 : K)]⟩,
       ⟨1, 0, [c₁]⟩,
       ⟨4, 0, [c₂, (((-(105 : K) * (v₂ : K) * c₁ * c₂)) / ((4 : K) * s)), ((((11025 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₂ - (11025 : K) * (v₂ : K) * c₁ * c₁ * c₂)) / ((32 : K) * s * s)), (((-(385875 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂ + (1157625 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂ - (771750 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂)) / ((128 : K) * s * s * s))]⟩,
       ⟨4, 0, [(1 : K), (((-(105 : K) * (v₃ : K) * c₁)) / ((4 : K) * s)), ((((11025 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ - (11025 : K) * (v₃ : K) * c₁ * c₁)) / ((32 : K) * s * s)), (((-(385875 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ + (1157625 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ - (771750 : K) * (v₃ : K) * c₁ * c₁ * c₁)) / ((128 : K) * s * s * s))]⟩,
       ⟨4, 1, [((((4 : K) * c₁ * s)) / (c₂)), (((-(105 : K) * (v₁ : K) * c₁ * c₁ + (24 : K) * (v₃ : K) * c₁ * c₁ - (105 : K) * c₁ * c₁)) / (c₂)), ((((11025 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ - (5040 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ + (16065 : K) * (v₁ : K) * c₁ * c₁ * c₁ - (1152 : K) * (v₂ : K) * c₁ * c₁ * c₁ + (576 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ - (4464 : K) * (v₃ : K) * c₁ * c₁ * c₁ + (3888 : K) * c₁ * c₁ * c₁)) / ((8 : K) * c₂ * s)), (((-(385875 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ + (264600 : K) * (v₁ : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ - (529200 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ + (120960 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (60480 : K) * (v₁ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ + (325080 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ - (143325 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ - (27648 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ + (120960 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (4608 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ - (46656 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ + (42048 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁)) / ((32 : K) * c₂ * s * s))]⟩,
       ⟨4, 1, [((4 : K) * s), (-(24 : K) * (v₁ : K) * c₁ - (81 : K) * (v₂ : K) * c₁ + (24 : K) * (v₃ : K) * c₁ - (105 : K) * c₁), ((((576 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ + (3888 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ - (1152 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ + (5616 : K) * (v₁ : K) * c₁ * c₁ + (6561 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ - (3888 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ + (9297 : K) * (v₂ : K) * c₁ * c₁ + (576 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ - (4464 : K) * (v₃ : K) * c₁ * c₁ + (3888 : K) * c₁ * c₁)) / ((8 : K) * s)), (((-(4608 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ - (46656 : K) * (v₁ : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ + (13824 : K) * (v₁ : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ - (74304 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ - (157464 : K) * (v₁ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ + (93312 : K) * (v₁ : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ - (269784 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ - (13824 : K) * (v₁ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ + (120960 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ - (163008 : K) * (v₁ : K) * c₁ * c₁ * c₁ - (177147 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ + (157464 : K) * (v₂ : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ - (64152 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ - (46656 : K) * (v₂ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ + (176472 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ + (140643 : K) * (v₂ : K) * c₁ * c₁ * c₁ + (4608 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ - (46656 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ + (42048 : K) * (v₃ : K) * c₁ * c₁ * c₁)) / ((32 : K) * s * s))]⟩,
       ⟨4, 3, [(((-(8 : K) * c₁ * s * s)) / (c₂)), ((((96 : K) * (v₁ : K) * c₁ * c₁ * s + (162 : K) * (v₂ : K) * c₁ * c₁ * s - (96 : K) * (v₃ : K) * c₁ * c₁ * s + (258 : K) * c₁ * c₁ * s)) / (c₂)), (((-(2304 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ - (7776 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ + (4608 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ - (13536 : K) * (v₁ : K) * c₁ * c₁ * c₁ - (6561 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ + (7776 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ - (12033 : K) * (v₂ : K) * c₁ * c₁ * c₁ - (2304 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ + (11232 : K) * (v₃ : K) * c₁ * c₁ * c₁ - (8928 : K) * c₁ * c₁ * c₁)) / ((4 : K) * c₂)), ((((36864 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ + (186624 : K) * (v₁ : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (110592 : K) * (v₁ : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ + (352512 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ + (314928 : K) * (v₁ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (373248 : K) * (v₁ : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ + (670896 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (110592 : K) * (v₁ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ - (594432 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ + (595584 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ + (177147 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (314928 : K) * (v₂ : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ + (128304 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (186624 : K) * (v₂ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ - (484272 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ - (66123 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (36864 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ + (241920 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ - (298368 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ + (93312 : K) * c₁ * c₁ * c₁ * c₁)) / ((16 : K) * c₂ * s))]⟩,
       ⟨4, 2, [((((81 : K) * c₁ * c₁)) / (c₂ * c₂)), ((((4617 : K) * (v₁ : K) * c₁ * c₁ * c₁ + (1944 : K) * (v₂ : K) * c₁ * c₁ * c₁)) / ((4 : K) * s * c₂ * c₂)), ((((263169 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ + (221616 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (484785 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ + (46656 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (46656 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁)) / ((32 : K) * c₂ * c₂ * s * s)), ((((5000211 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (6316056 : K) * (v₁ : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (27632745 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (2659392 : K) * (v₁ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (14294232 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (27951318 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (373248 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (1119744 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (746496 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / ((128 : K) * c₂ * c₂ * s * s * s))]⟩,
       ⟨4, 2, [((((81 : K) * c₁)) / (c₂)), (((-(1944 : K) * (v₁ : K) * c₁ * c₁ + (8505 : K) * (v₂ : K) * c₁ * c₁)) / ((4 : K) * c₂ * s)), ((((46656 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ - (408240 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ + (46656 : K) * (v₁ : K) * c₁ * c₁ * c₁ + (893025 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ - (578097 : K) * (v₂ : K) * c₁ * c₁ * c₁)) / ((32 : K) * c₂ * s * s)), (((-(373248 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ + (4898880 : K) * (v₁ : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (1119744 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ - (21432600 : K) * (v₁ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (18773208 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (746496 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ + (31255875 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (60700185 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (29444310 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁)) / ((128 : K) * c₂ * s * s * s))]⟩,
       ⟨4, 3, [(((-(9 : K) * c₁ * c₁)) / (c₂ * c₂)), ((((216 : K) * (v₁ : K) * c₁ * c₁ * c₁ - (216 : K) * (v₂ : K) * c₁ * c₁ * c₁ + (945 : K) * (v₃ : K) * c₁ * c₁ * c₁)) / ((4 : K) * s * c₂ * c₂)), (((-(5184 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ + (10368 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (45360 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ - (5184 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ - (5184 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (45360 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ + (5184 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (99225 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ + (99225 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁)) / ((32 : K) * c₂ * c₂ * s * s)), ((((41472 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (124416 : K) * (v₁ : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (544320 : K) * (v₁ : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (124416 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (124416 : K) * (v₁ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (1088640 : K) * (v₁ : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (248832 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (2381400 : K) * (v₁ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (1837080 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (82944 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (41472 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (544320 : K) * (v₂ : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (124416 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (2381400 : K) * (v₂ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (1837080 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (82944 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (3472875 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (10418625 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (6945750 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / ((128 : K) * c₂ * c₂ * s * s * s))]⟩,
       ⟨4, 5, [((((18 : K) * c₁ * c₁ * c₁ * s)) / (c₂ * c₂ * c₂)), (((-(432 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ - (513 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (945 : K) * c₁ * c₁ * c₁ * c₁)) / ((2 : K) * c₂ * c₂ * c₂)), ((((20736 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (49248 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (101088 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (29241 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (1863 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / ((16 : K) * s * c₂ * c₂ * c₂)), (((-(331776 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (1181952 : K) * (v₁ : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (2674944 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (1403568 : K) * (v₁ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (501552 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (1254528 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (555579 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (3176496 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (4727403 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / ((64 : K) * s * s * c₂ * c₂ * c₂))]⟩,
       ⟨1, 3, [(((-(9 : K) * c₁ * c₁)) / (c₂ * c₂))]⟩,
       ⟨4, 7, [(((-(1458 : K) * c₁ * c₁ * c₁ * c₁ * s)) / (c₂ * c₂ * c₂ * c₂)), ((((52488 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (34992 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (76545 : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / ((2 : K) * c₂ * c₂ * c₂ * c₂)), (((-(1889568 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (2519424 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (6141096 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (839808 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (10714113 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / ((8 : K) * s * c₂ * c₂ * c₂ * c₂)), ((((45349632 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (90699264 : K) * (v₁ : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (243754272 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (60466176 : K) * (v₁ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (801649224 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (76212576 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (13436928 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (426097584 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (597110049 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / ((32 : K) * s * s * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨3, 7, [(((-(1458 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s)) / (c₂ * c₂ * c₂ * c₂ * c₂)), (((-(6561 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (34992 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (59049 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (17496 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / ((2 : K) * c₂ * c₂ * c₂ * c₂ * c₂)), (((-(59049 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (629856 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (1062882 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (3838185 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (1679616 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (5668704 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (3359232 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (4782969 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (4782969 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / ((16 : K) * s * c₂ * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨3, 9, [(((-(236196 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s + (118098 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s + (118098 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s - (118098 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s)) / (c₂ * c₂ * c₂ * c₂ * c₂)), ((((22674816 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (13108878 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (7440174 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (51372630 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (885735 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (1062882 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (28520667 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (1948617 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (10451673 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (12400290 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / ((4 : K) * c₂ * c₂ * c₂ * c₂ * c₂)), (((-(1346671494 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (1101677193 : K) * (v₁ : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (557481609 : K) * (v₁ : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (4272254199 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (285383817 : K) * (v₁ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (256154562 : K) * (v₁ : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (4974287760 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (38795193 : K) * (v₁ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (1027806894 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (3514419333 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (35606547 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (85562001 : K) * (v₂ : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (1207433952 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (98316585 : K) * (v₂ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (990606024 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (3274208001 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (48361131 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (182815704 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (364037085 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (229582512 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / ((16 : K) * s * c₂ * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 9, [(((-(2916 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s)) / (c₂ * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨3, 7, [(((-(1458 : K) * c₁ * c₁ * c₁ * c₁ * s)) / (c₂ * c₂ * c₂ * c₂)), ((((52488 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (94041 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (59049 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (17496 : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / ((2 : K) * c₂ * c₂ * c₂ * c₂)), (((-(3779136 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (13541904 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (8503056 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (3779136 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (12131289 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (15234642 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (10976553 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (4782969 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (4782969 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / ((16 : K) * s * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨3, 7, [(((-(1458 : K) * c₁ * c₁ * c₁ * c₁ * s)) / (c₂ * c₂ * c₂ * c₂)), ((((52488 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (94041 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (59049 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (17496 : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / ((2 : K) * c₂ * c₂ * c₂ * c₂)), (((-(3779136 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (13541904 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (8503056 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (3779136 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (12131289 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (15234642 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (10976553 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (4782969 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (4782969 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / ((16 : K) * s * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨3, 2, [(-(162 : K) * (v₁ : K) * c₁ + (81 : K) * (v₂ : K) * c₁ + (81 : K) * (v₃ : K) * c₁ - (81 : K) * c₁), ((((34020 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ - (3888 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ - (37908 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ + (64152 : K) * (v₁ : K) * c₁ * c₁ - (6561 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ + (3888 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ - (27459 : K) * (v₂ : K) * c₁ * c₁ + (10449 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ - (23571 : K) * (v₃ : K) * c₁ * c₁ + (13122 : K) * c₁ * c₁)) / ((8 : K) * s)), (((-(2140344 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ + (46656 : K) * (v₁ : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ + (3618756 : K) * (v₁ : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ - (6467688 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ + (157464 : K) * (v₁ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ - (93312 : K) * (v₁ : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ + (3647916 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ - (2036826 : K) * (v₁ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ + (5154030 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ - (3825792 : K) * (v₁ : K) * c₁ * c₁ * c₁ + (177147 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ - (157464 : K) * (v₂ : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ + (64152 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ + (46656 : K) * (v₂ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ - (2083482 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ + (2829249 : K) * (v₂ : K) * c₁ * c₁ * c₁ + (381267 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ - (846369 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ + (465102 : K) * (v₃ : K) * c₁ * c₁ * c₁)) / ((32 : K) * s * s))]⟩,
       ⟨1, 2, [(-(2 : K) * s)]⟩,
       ⟨3, 0, [(((-c₂)) / (c₁)), ((((81 : K) * (v₁ : K) * c₂ - (81 : K) * (v₂ : K) * c₂)) / ((4 : K) * s)), (((-(6561 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₂ + (13122 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₂ - (6561 : K) * (v₁ : K) * c₁ * c₂ - (6561 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₂ + (6561 : K) * (v₂ : K) * c₁ * c₂)) / ((32 : K) * s * s))]⟩,
       ⟨1, -2, [(((-(1 : K))) / ((81 : K) * c₁ * (((2 : K) * (v₁ : K)) - (v₂ : K) - (v₃ : K) + (1 : K))))]⟩,
       ⟨1, -2, [(((-(1 : K))) / ((2 : K) * s))]⟩,
       ⟨3, 0, [(((-c₁)) / (c₂)), (((-(81 : K) * (v₁ : K) * c₁ * c₁ + (81 : K) * (v₂ : K) * c₁ * c₁)) / ((4 : K) * c₂ * s)), (((-(6561 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ + (13122 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ + (6561 : K) * (v₁ : K) * c₁ * c₁ * c₁ - (6561 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ - (6561 : K) * (v₂ : K) * c₁ * c₁ * c₁)) / ((32 : K) * c₂ * s * s))]⟩,
       ⟨⟨1, -2, [(((-(4 : K))) / ((27 : K) * c₁ * (((2 : K) * (v₁ : K)) - (v₂ : K) - (v₃ : K) + (1 : K))))]⟩, ⟨1, -1, [(((-(3 : K) * c₁)) / (s))]⟩, ⟨1, -1, [(((-(4 : K) * s)) / ((81 : K) * c₁ * c₂ * (((2 : K) * (v₁ : K)) - (v₂ : K) - (v₃ : K) + (1 : K))))]⟩, ⟨1, 0, [(((-c₁)) / (c₂))]⟩⟩,
       ⟨⟨3, 2, [(-(162 : K) * (v₁ : K) * c₁ + (81 : K) * (v₂ : K) * c₁ + (81 : K) * (v₃ : K) * c₁ - (81 : K) * c₁), ((((34020 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ - (3888 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ - (37908 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ + (64152 : K) * (v₁ : K) * c₁ * c₁ - (6561 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ + (3888 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ - (27459 : K) * (v₂ : K) * c₁ * c₁ + (10449 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ - (23571 : K) * (v₃ : K) * c₁ * c₁ + (13122 : K) * c₁ * c₁)) / ((8 : K) * s)), (((-(2140344 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ + (46656 : K) * (v₁ : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ + (3618756 : K) * (v₁ : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ - (6467688 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ + (157464 : K) * (v₁ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ - (93312 : K) * (v₁ : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ + (3647916 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ - (2036826 : K) * (v₁ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ + (5154030 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ - (3825792 : K) * (v₁ : K) * c₁ * c₁ * c₁ + (177147 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ - (157464 : K) * (v₂ : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ + (64152 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ + (46656 : K) * (v₂ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ - (2083482 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ + (2829249 : K) * (v₂ : K) * c₁ * c₁ * c₁ + (381267 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ - (846369 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ + (465102 : K) * (v₃ : K) * c₁ * c₁ * c₁)) / ((32 : K) * s * s))]⟩, ⟨3, 0, [((2 : K) * (v₁ : K) * c₁ * c₂ - (v₂ : K) * c₁ * c₂ - (v₃ : K) * c₁ * c₂ + c₁ * c₂), (((-(582 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₂ + (258 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₂ - (258 : K) * (v₁ : K) * c₁ * c₁ * c₂ + (291 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₂ + (162 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₂ - (33 : K) * (v₂ : K) * c₁ * c₁ * c₂ - (129 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₂ + (129 : K) * (v₃ : K) * c₁ * c₁ * c₂)) / ((8 : K) * s)), ((((4374 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₂ - (6561 : K) * (v₁ : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂ - (6561 : K) * (v₁ : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₂ - (6561 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₂ + (45621 : K) * (v₁ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂ - (30978 : K) * (v₁ : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₂ + (25938 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂ + (11601 : K) * (v₁ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₂ - (5040 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₂ - (24057 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₂ - (21717 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂ - (4041 : K) * (v₂ : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₂ - (8928 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂ + (12969 : K) * (v₂ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₂ + (1152 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₂ - (333 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂ - (4707 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₂ + (17829 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₂ - (13122 : K) * c₁ * c₁ * c₁ * c₂)) / ((32 : K) * s * s))]⟩, ⟨3, 2, [((((81 : K) * c₁)) / (c₂ * c₂)), (((-(486 : K) * (v₁ : K) * c₁ * c₁ + (486 : K) * (v₂ : K) * c₁ * c₁)) / (s * c₂ * c₂)), ((((1458 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ - (2916 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ + (1458 : K) * (v₁ : K) * c₁ * c₁ * c₁ + (1458 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ - (1458 : K) * (v₂ : K) * c₁ * c₁ * c₁)) / (c₂ * c₂ * s * s))]⟩, ⟨3, 0, [(((-c₁)) / (c₂)), (((-(81 : K) * (v₁ : K) * c₁ * c₁ + (81 : K) * (v₂ : K) * c₁ * c₁)) / ((4 : K) * c₂ * s)), (((-(6561 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ + (13122 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ + (6561 : K) * (v₁ : K) * c₁ * c₁ * c₁ - (6561 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ - (6561 : K) * (v₂ : K) * c₁ * c₁ * c₁)) / ((32 : K) * c₂ * s * s))]⟩⟩,
       ⟨⟨1, 2, [(-(2 : K) * s)]⟩, ⟨1, 3, [(-(9 : K) * c₁)]⟩, ⟨1, 2, [((((2 : K) * s)) / (c₂))]⟩, ⟨1, 3, [((((9 : K) * c₁)) / (c₂))]⟩⟩⟩ := by
  dsimp (config := { zeta := true, beta := true, iota := true, proj := true }) only [B1StepStgCond]
  try generalize h__d5 : (((76 : K) * (s * s) * (v₁ : K)) - ((76 : K) * (s * s) * (v₂ : K)) + ((162 : K) * s * (v₁ : K)) - ((81 : K) * s * (v₂ : K)) - ((81 : K) * s * (v₃ : K)) + ((81 : K) * s) + ((81 : K) * (v₁ : K)) - ((81 : K) * (v₂ : K)) - ((81 : K) * (v₃ : K))) = d__5 at *
  try generalize h__d1 : (((2 : K) * (v₁ : K)) - (v₂ : K) - (v₃ : K) + (1 : K)) = d__1 at *
  try generalize h__d3 : ((v₁ : K) - (v₂ : K) - (v₃ : K)) = d__3 at *
  try generalize h__d4 : (((36 : K) * s) + (19 : K)) = d__4 at *
  try generalize h__d2 : ((v₁ : K) - (v₂ : K)) = d__2 at *
  try generalize h__d6 : (s + (1 : K)) = d__6 at *
  try generalize h__d7 : (s - (2 : K)) = d__7 at *
  try generalize h__d8 : (s - (3 : K)) = d__8 at *
  refine ⟨⟨by omega, by omega, by omega, by omega, by omega, by omega,
      by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
      by omega, by omega, by omega, by omega⟩,
     ⟨by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero ((by norm_num : (4 : K) ≠ 0)) hs) (hc2))⟩, by b1_jp,
      (by b1_om), by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-2 : K) ≠ 0)) hc1) hs) (mul_ne_zero (hc2) hc2))⟩, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (8 : K) ≠ 0)) hs) hc1) hc1) (mul_ne_zero ((by norm_num : (3 : K) ≠ 0)) hc2))⟩, by b1_jp,
      (by b1_om), by b1_jp⟩,
     ⟨⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-216 : K) ≠ 0)) hs) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-216 : K) ≠ 0)) hs) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-216 : K) ≠ 0)) hs) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (24 : K) ≠ 0)) hc1) hs) (hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (24 : K) ≠ 0)) hc1) hs) (hc2)), by b1_om, by b1_om, by b1_eq⟩,
      by b1_jp,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-9 : K) ≠ 0)) hc1) hc1) (mul_ne_zero (hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩⟩,
     ⟨by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev⟩,
     ⟨by b1_jp, (by b1_om), by b1_jp, by b1_jp,
      by b1_jp, (by b1_om), by b1_jp,
      by b1_jp, by b1_jp, (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_zto, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-118098 : K) ≠ 0)) hs) hc1) hc1) hc1) hc1) hc1) hc1) hv_nz1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2) hc2) hc2))⟩, by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp⟩,
     ⟨⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (1458 : K) ≠ 0)) hs) hc1) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (1458 : K) ≠ 0)) hs) hc1) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (1458 : K) ≠ 0)) hs) hc1) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal mul_ne_zero (mul_ne_zero ((by norm_num : (-81 : K) ≠ 0)) hc1) hv_nz1, by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal mul_ne_zero ((by norm_num : (-2 : K) ≠ 0)) hs, by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero ((by norm_num : (-1 : K) ≠ 0)) hc2) (hc1)), by b1_om, by b1_om, by b1_eq⟩,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp⟩⟩

set_option linter.unusedVariables false in
set_option maxHeartbeats 2400000 in
private theorem c1a_Bp_mid_R2_cond {K : Type u} [Field K] [CharZero K]
    (v₁ v₂ v₃ : ℤ) {c₁ c₂ s : K}
    (hc1 : c₁ ≠ 0) (hc2 : c₂ ≠ 0) (hs : s ≠ 0)
    (hv2 : 0 ≤ v₂)
    (hlo : v₂ < v₁ - v₃)
    (hhi : v₁ - v₃ < 2 * v₂ + 1)
    (hneq : v₁ ≠ v₂)
    (hha : 2 * v₁ - v₂ - v₃ + 1 ≠ 0)
    (hv_nz1 : (((2 : K) * (v₁ : K)) - (v₂ : K) - (v₃ : K) + (1 : K)) ≠ 0)
    (hv_nz2 : ((v₁ : K) - (v₂ : K)) ≠ 0)
    (hv_nz3 : ((v₁ : K) - (v₂ : K) - (v₃ : K)) ≠ 0)
    (hs_nz1 : (((36 : K) * s) + (19 : K)) ≠ 0)
    (hs_nz2 : (((76 : K) * (s * s) * (v₁ : K)) - ((76 : K) * (s * s) * (v₂ : K)) + ((162 : K) * s * (v₁ : K)) - ((81 : K) * s * (v₂ : K)) - ((81 : K) * s * (v₃ : K)) + ((81 : K) * s) + ((81 : K) * (v₁ : K)) - ((81 : K) * (v₂ : K)) - ((81 : K) * (v₃ : K))) ≠ 0)
    (hs_nz3 : (s + (1 : K)) ≠ 0)
    (hs_nz4 : (s - (2 : K)) ≠ 0)
    (hs_nz5 : (s - (3 : K)) ≠ 0) :
    B1StepStgCond ⟨.XE (.TL), .XR, .XE (.TL), .XL, .XL, .XE (.TR), .XL, .XR, .XR, .XR, .XE (.TE 2), .XL, .XL, .XL, .XL, .XL⟩ (v₁) (v₂) (v₃) (c₁) c₂
      ⟨(-v₃), 0, (-v₂), (-v₂ + v₃ - 1)⟩ ⟨(-v₁ - 1), (v₁ + v₂ - v₃ + 2), (-v₁ - 2 * v₂ + v₃ - 2), (v₁ - v₂)⟩ ⟨(-v₃), (v₁ + v₂ - v₃ + 2), (-2 * v₂ - 1), (v₁ - v₂)⟩
      ⟨⟨3, 0, [(-(2 : K))]⟩, ⟨2, 1, [(-(2 : K) * c₁)]⟩, ⟨4, 0, [(((1 : K)) / (c₂))]⟩, ⟨4, 1, [((c₁) / (c₂))]⟩⟩
      ⟨⟨3, 2, [(-(162 : K) * (v₁ : K) * c₁ + (81 : K) * (v₂ : K) * c₁ + (81 : K) * (v₃ : K) * c₁ - (81 : K) * c₁), ((((34020 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ - (3888 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ - (37908 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ + (64152 : K) * (v₁ : K) * c₁ * c₁ - (6561 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ + (3888 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ - (27459 : K) * (v₂ : K) * c₁ * c₁ + (10449 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ - (23571 : K) * (v₃ : K) * c₁ * c₁ + (13122 : K) * c₁ * c₁)) / ((8 : K) * s)), (((-(2140344 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ + (46656 : K) * (v₁ : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ + (3618756 : K) * (v₁ : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ - (6467688 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ + (157464 : K) * (v₁ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ - (93312 : K) * (v₁ : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ + (3647916 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ - (2036826 : K) * (v₁ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ + (5154030 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ - (3825792 : K) * (v₁ : K) * c₁ * c₁ * c₁ + (177147 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ - (157464 : K) * (v₂ : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ + (64152 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ + (46656 : K) * (v₂ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ - (2083482 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ + (2829249 : K) * (v₂ : K) * c₁ * c₁ * c₁ + (381267 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ - (846369 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ + (465102 : K) * (v₃ : K) * c₁ * c₁ * c₁)) / ((32 : K) * s * s))]⟩, ⟨3, 0, [((2 : K) * (v₁ : K) * c₁ * c₂ - (v₂ : K) * c₁ * c₂ - (v₃ : K) * c₁ * c₂ + c₁ * c₂), (((-(582 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₂ + (258 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₂ - (258 : K) * (v₁ : K) * c₁ * c₁ * c₂ + (291 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₂ + (162 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₂ - (33 : K) * (v₂ : K) * c₁ * c₁ * c₂ - (129 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₂ + (129 : K) * (v₃ : K) * c₁ * c₁ * c₂)) / ((8 : K) * s)), ((((4374 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₂ - (6561 : K) * (v₁ : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂ - (6561 : K) * (v₁ : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₂ - (6561 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₂ + (45621 : K) * (v₁ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂ - (30978 : K) * (v₁ : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₂ + (25938 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂ + (11601 : K) * (v₁ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₂ - (5040 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₂ - (24057 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₂ - (21717 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂ - (4041 : K) * (v₂ : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₂ - (8928 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂ + (12969 : K) * (v₂ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₂ + (1152 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₂ - (333 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂ - (4707 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₂ + (17829 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₂ - (13122 : K) * c₁ * c₁ * c₁ * c₂)) / ((32 : K) * s * s))]⟩, ⟨3, 2, [((((81 : K) * c₁)) / (c₂ * c₂)), (((-(486 : K) * (v₁ : K) * c₁ * c₁ + (486 : K) * (v₂ : K) * c₁ * c₁)) / (s * c₂ * c₂)), ((((1458 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ - (2916 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ + (1458 : K) * (v₁ : K) * c₁ * c₁ * c₁ + (1458 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ - (1458 : K) * (v₂ : K) * c₁ * c₁ * c₁)) / (c₂ * c₂ * s * s))]⟩, ⟨3, 0, [(((-c₁)) / (c₂)), (((-(81 : K) * (v₁ : K) * c₁ * c₁ + (81 : K) * (v₂ : K) * c₁ * c₁)) / ((4 : K) * c₂ * s)), (((-(6561 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ + (13122 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ + (6561 : K) * (v₁ : K) * c₁ * c₁ * c₁ - (6561 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ - (6561 : K) * (v₂ : K) * c₁ * c₁ * c₁)) / ((32 : K) * c₂ * s * s))]⟩⟩
      ⟨⟨3, 0, [(-(3 : K)), ((((12 : K) * (v₁ : K) * c₁ * s - (6 : K) * (v₂ : K) * c₁ * s - (6 : K) * (v₂ : K) * c₁ - (6 : K) * (v₃ : K) * c₁ * s + (24 : K) * (v₃ : K) * c₁ + (6 : K) * c₁ * s - (6 : K) * c₁)) / (s)), (((-(72 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * s + (72 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * s - (144 : K) * (v₁ : K) * c₁ * c₁ * s + (18 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * s + (18 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ + (54 : K) * (v₂ : K) * c₁ * c₁ * s + (18 : K) * (v₂ : K) * c₁ * c₁ - (18 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * s - (72 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ + (54 : K) * (v₃ : K) * c₁ * c₁ * s + (72 : K) * (v₃ : K) * c₁ * c₁ - (36 : K) * c₁ * c₁ * s)) / (s * s))]⟩, ⟨3, -1, [(((-c₂)) / ((2 : K))), ((((2 : K) * (v₁ : K) * c₁ * c₂ * s - (3 : K) * (v₁ : K) * c₁ * c₂ - (v₂ : K) * c₁ * c₂ * s + (2 : K) * (v₂ : K) * c₁ * c₂ - (v₃ : K) * c₁ * c₂ * s + (4 : K) * (v₃ : K) * c₁ * c₂ + c₁ * c₂ * s - (4 : K) * c₁ * c₂)) / (s)), (((-(9 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₂ - (18 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₂ * s + (12 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₂ + (6 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₂ * s + (24 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₂ - (6 : K) * (v₁ : K) * c₁ * c₁ * c₂ * s - (15 : K) * (v₁ : K) * c₁ * c₁ * c₂ + (9 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₂ * s + (6 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₂ * s - (24 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₂ - (3 : K) * (v₂ : K) * c₁ * c₁ * c₂ * s + (12 : K) * (v₂ : K) * c₁ * c₁ * c₂ - (3 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₂ * s - (12 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₂ + (3 : K) * (v₃ : K) * c₁ * c₁ * c₂ * s + (36 : K) * (v₃ : K) * c₁ * c₁ * c₂ - (6 : K) * c₁ * c₁ * c₂)) / (s * s))]⟩, ⟨3, 1, [(((-(6 : K) * c₁)) / (c₂ * c₂))]⟩, ⟨3, 0, [(((-c₁)) / (c₂)), (((-(6 : K) * (v₁ : K) * c₁ * c₁ + (6 : K) * (v₂ : K) * c₁ * c₁)) / (c₂ * s)), (((-(18 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ + (36 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ + (18 : K) * (v₁ : K) * c₁ * c₁ * c₁ - (18 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ - (18 : K) * (v₂ : K) * c₁ * c₁ * c₁)) / (c₂ * s * s))]⟩⟩
      ⟨(-v₃), (v₂ + 1), (v₁ - v₂ - v₃ + 1), (v₁ + 1)⟩ ⟨(-v₁ - 1), (2 * v₂ + 2), (-3 * v₂ - 2), (v₁ - v₂)⟩ ⟨(-v₁ - v₂ - 2), (v₁ - v₃ + 1), (-v₁ - 2 * v₂ + v₃ - 2), (v₁ - v₂)⟩
      ⟨⟨3, 1, [(((-(2 : K) * c₁)) / (c₂))]⟩,
       ⟨3, 2, [((((162 : K) * (v₁ : K) * c₁ * c₁ - (81 : K) * (v₂ : K) * c₁ * c₁ - (81 : K) * (v₃ : K) * c₁ * c₁ + (81 : K) * c₁ * c₁)) / (c₂)), (((-(7776 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ - (35478 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ + (24786 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ - (51030 : K) * (v₁ : K) * c₁ * c₁ * c₁ + (19683 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ + (9234 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ + (14337 : K) * (v₂ : K) * c₁ * c₁ * c₁ - (10449 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ + (23571 : K) * (v₃ : K) * c₁ * c₁ * c₁ - (13122 : K) * c₁ * c₁ * c₁)) / ((8 : K) * c₂ * s)), ((((447606 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ + (366687 : K) * (v₁ : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (1079649 : K) * (v₁ : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ + (739935 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ + (2184813 : K) * (v₁ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (2229282 : K) * (v₁ : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ + (4304016 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (1190457 : K) * (v₁ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ - (2713338 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ + (2231469 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ - (1240029 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (59049 : K) * (v₂ : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ - (2288331 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (799713 : K) * (v₂ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ - (357210 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ - (1234926 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (381267 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ + (846369 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ - (465102 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁)) / ((32 : K) * c₂ * s * s))]⟩,
       ⟨3, 0, [((((3 : K) * c₁)) / (c₂)), (((-(12 : K) * (v₁ : K) * c₁ * c₁ * s + (18 : K) * (v₁ : K) * c₁ * c₁ + (6 : K) * (v₂ : K) * c₁ * c₁ * s - (12 : K) * (v₂ : K) * c₁ * c₁ + (6 : K) * (v₃ : K) * c₁ * c₁ * s - (24 : K) * (v₃ : K) * c₁ * c₁ - (6 : K) * c₁ * c₁ * s + (6 : K) * c₁ * c₁)) / (c₂ * s)), ((((54 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ + (108 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * s - (72 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ - (36 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * s - (144 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ + (108 : K) * (v₁ : K) * c₁ * c₁ * c₁ * s - (18 : K) * (v₁ : K) * c₁ * c₁ * c₁ - (54 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * s - (36 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * s + (144 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ - (18 : K) * (v₂ : K) * c₁ * c₁ * c₁ * s + (18 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * s + (72 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ - (54 : K) * (v₃ : K) * c₁ * c₁ * c₁ * s - (72 : K) * (v₃ : K) * c₁ * c₁ * c₁ + (36 : K) * c₁ * c₁ * c₁ * s)) / (c₂ * s * s))]⟩,
       ⟨1, 2, [((324 : K) * (v₁ : K) * c₁ - (162 : K) * (v₂ : K) * c₁ - (162 : K) * (v₃ : K) * c₁ + (162 : K) * c₁)]⟩,
       ⟨1, 0, [(((-(3 : K))) / (c₂))]⟩,
       ⟨3, 2, [((((162 : K) * c₁ * c₁)) / (c₂ * c₂ * c₂))]⟩,
       ⟨3, 2, [(((-(6 : K) * c₁ * c₁)) / (c₂ * c₂ * c₂)), ((((162 : K) * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂))]⟩,
       ⟨3, 0, [(((c₁ * c₁)) / (c₂ * c₂)), ((((105 : K) * (v₁ : K) * c₁ * c₁ * c₁ - (105 : K) * (v₂ : K) * c₁ * c₁ * c₁)) / ((4 : K) * s * c₂ * c₂)), ((((11025 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ - (22050 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (7137 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ + (11025 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (7137 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁)) / ((32 : K) * c₂ * c₂ * s * s))]⟩,
       ⟨3, 3, [(((-(972 : K) * (v₁ : K) * c₁ * c₁ + (486 : K) * (v₂ : K) * c₁ * c₁ + (486 : K) * (v₃ : K) * c₁ * c₁ - (486 : K) * c₁ * c₁)) / (c₂)), ((((15552 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * s + (102060 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ - (15552 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * s - (19440 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ - (15552 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * s - (82620 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ + (15552 : K) * (v₁ : K) * c₁ * c₁ * c₁ * s + (184680 : K) * (v₁ : K) * c₁ * c₁ * c₁ + (3888 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * s - (15795 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ + (7776 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * s - (7776 : K) * (v₂ : K) * c₁ * c₁ * c₁ * s - (82377 : K) * (v₂ : K) * c₁ * c₁ * c₁ + (3888 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * s + (15795 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ - (7776 : K) * (v₃ : K) * c₁ * c₁ * c₁ * s - (51273 : K) * (v₃ : K) * c₁ * c₁ * c₁ + (3888 : K) * c₁ * c₁ * c₁ * s + (35478 : K) * c₁ * c₁ * c₁)) / ((4 : K) * c₂ * s)), (((-(2006208 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * s - (6421032 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ + (1189728 : K) * (v₁ : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s + (956448 : K) * (v₁ : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (3195936 : K) * (v₁ : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s + (7590348 : K) * (v₁ : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ - (4828896 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * s - (18586584 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ + (314928 : K) * (v₁ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s + (472392 : K) * (v₁ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (1376352 : K) * (v₁ : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s - (816480 : K) * (v₁ : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ + (3604176 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s + (12483396 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (1691280 : K) * (v₁ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s - (2844558 : K) * (v₁ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ + (4420656 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s + (8766954 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ - (2729376 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * s - (9937728 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ - (204120 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s + (327321 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (110808 : K) * (v₂ : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s + (204120 : K) * (v₂ : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ - (594864 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s - (624024 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (390744 : K) * (v₂ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s + (204120 : K) * (v₂ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ - (1597968 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s - (4320054 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ + (1207224 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s + (8190315 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (297432 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s + (327321 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ - (1003104 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s - (398763 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ + (1113912 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s - (243486 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ - (408240 : K) * c₁ * c₁ * c₁ * c₁ * s + (314928 : K) * c₁ * c₁ * c₁ * c₁)) / ((16 : K) * c₂ * s * s))]⟩,
       ⟨1, 1, [(((-(3 : K) * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂))]⟩,
       ⟨1, 3, [((((324 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ - (162 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (162 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ + (162 : K) * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂))]⟩,
       ⟨3, 1, [((162 : K) * (v₁ : K) * c₁ * c₁ - (81 : K) * (v₂ : K) * c₁ * c₁ - (81 : K) * (v₃ : K) * c₁ * c₁ + (81 : K) * c₁ * c₁), (((-(5184 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * s + (5184 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * s - (44550 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ + (5184 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * s + (10530 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ - (5184 : K) * (v₁ : K) * c₁ * c₁ * c₁ * s - (36774 : K) * (v₁ : K) * c₁ * c₁ * c₁ - (1296 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * s + (22275 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ - (2592 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * s + (17010 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ + (2592 : K) * (v₂ : K) * c₁ * c₁ * c₁ * s + (6561 : K) * (v₂ : K) * c₁ * c₁ * c₁ - (1296 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * s - (5265 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ + (2592 : K) * (v₃ : K) * c₁ * c₁ * c₁ * s + (13203 : K) * (v₃ : K) * c₁ * c₁ * c₁ - (1296 : K) * c₁ * c₁ * c₁ * s - (7938 : K) * c₁ * c₁ * c₁)) / ((8 : K) * s)), ((((124416 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * s + (354294 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ + (692064 : K) * (v₁ : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s - (531441 : K) * (v₁ : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (520992 : K) * (v₁ : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s - (531441 : K) * (v₁ : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ + (940896 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * s - (531441 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ - (785376 : K) * (v₁ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s + (3287061 : K) * (v₁ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (357696 : K) * (v₁ : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s - (833490 : K) * (v₁ : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ - (260496 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s + (4064904 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (427680 : K) * (v₁ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s + (395361 : K) * (v₁ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ - (1076976 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s - (296946 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ + (649296 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * s + (423549 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ + (204120 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s - (1554957 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (309096 : K) * (v₂ : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s - (961065 : K) * (v₂ : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ - (104976 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s - (1825659 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (5832 : K) * (v₂ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s + (484785 : K) * (v₂ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ + (198288 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s - (524394 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ - (204120 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s - (659502 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (99144 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s - (109107 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ + (303264 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s + (6561 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ - (309096 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s + (491346 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ + (104976 : K) * c₁ * c₁ * c₁ * c₁ * s - (388800 : K) * c₁ * c₁ * c₁ * c₁)) / ((32 : K) * s * s))]⟩,
       ⟨3, 1, [((6 : K) * (v₁ : K) * c₁ * c₁ - (3 : K) * (v₂ : K) * c₁ * c₁ - (3 : K) * (v₃ : K) * c₁ * c₁ + (3 : K) * c₁ * c₁), (((-(192 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * s + (192 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * s - (1650 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ + (192 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * s + (390 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ + (1104 : K) * (v₁ : K) * c₁ * c₁ * c₁ * s - (678 : K) * (v₁ : K) * c₁ * c₁ * c₁ - (48 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * s + (825 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ - (96 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * s + (630 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ - (552 : K) * (v₂ : K) * c₁ * c₁ * c₁ * s - (99 : K) * (v₂ : K) * c₁ * c₁ * c₁ - (48 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * s - (195 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ - (552 : K) * (v₃ : K) * c₁ * c₁ * c₁ * s + (147 : K) * (v₃ : K) * c₁ * c₁ * c₁ + (600 : K) * c₁ * c₁ * c₁ * s + (48 : K) * c₁ * c₁ * c₁)) / ((8 : K) * s)), ((((4608 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * s + (13122 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ + (25632 : K) * (v₁ : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s - (19683 : K) * (v₁ : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (19296 : K) * (v₁ : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s - (19683 : K) * (v₁ : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ - (20736 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * s * s + (23904 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * s - (19683 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ - (29088 : K) * (v₁ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s + (121743 : K) * (v₁ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (13248 : K) * (v₁ : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s - (30870 : K) * (v₁ : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ + (20736 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s * s - (176904 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s + (56502 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (15840 : K) * (v₁ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s + (14643 : K) * (v₁ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ + (20736 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s * s + (13176 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s + (11232 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ - (20736 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * s * s - (133992 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * s - (78363 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ + (7560 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s - (57591 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (11448 : K) * (v₂ : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s - (35595 : K) * (v₂ : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ - (5184 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s * s + (82476 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s - (20592 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (216 : K) * (v₂ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s + (17955 : K) * (v₂ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ - (10368 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s * s + (69912 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s + (16488 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ + (10368 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s * s + (24156 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s - (2367 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (3672 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s - (4041 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ - (5184 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s * s - (12564 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s - (10872 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ + (10368 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s * s + (46836 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s + (54279 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ - (5184 : K) * c₁ * c₁ * c₁ * c₁ * s * s - (30600 : K) * c₁ * c₁ * c₁ * c₁ * s - (39366 : K) * c₁ * c₁ * c₁ * c₁)) / ((32 : K) * s * s))]⟩,
       ⟨3, 3, [(((-(972 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ + (486 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (486 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ - (486 : K) * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂)), ((((15552 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s - (15552 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s + (133650 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (15552 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s - (31590 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (15552 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s + (133650 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (3888 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s - (66825 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (7776 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s - (51030 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (7776 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s - (31347 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (3888 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s + (15795 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (7776 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s - (51273 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (3888 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s + (35478 : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / ((4 : K) * s * c₂ * c₂ * c₂)), (((-(373248 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s - (1062882 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (2076192 : K) * (v₁ : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s + (1594323 : K) * (v₁ : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (1562976 : K) * (v₁ : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s + (1594323 : K) * (v₁ : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (3195936 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s + (1594323 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (2356128 : K) * (v₁ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s - (9861183 : K) * (v₁ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (1073088 : K) * (v₁ : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s + (2500470 : K) * (v₁ : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (1154736 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s - (15402312 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (1283040 : K) * (v₁ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s - (1186083 : K) * (v₁ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (3604176 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s + (1648998 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (2321136 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s - (4478247 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (612360 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s + (4664871 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (927288 : K) * (v₂ : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s + (2883195 : K) * (v₂ : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (221616 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s + (7080777 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (17496 : K) * (v₂ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s - (1454355 : K) * (v₂ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (781488 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s + (2797902 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (798984 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s + (2730834 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (297432 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s + (327321 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (1003104 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s - (398763 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (1113912 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s - (243486 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (408240 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s + (314928 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / ((16 : K) * s * s * c₂ * c₂ * c₂))]⟩,
       ⟨1, 3, [((324 : K) * (v₁ : K) * c₁ * c₁ - (162 : K) * (v₂ : K) * c₁ * c₁ - (162 : K) * (v₃ : K) * c₁ * c₁ + (162 : K) * c₁ * c₁)]⟩,
       ⟨1, 1, [(((-(3 : K) * c₁)) / (c₂))]⟩,
       ⟨3, -2, [(((c₂ * c₂ * c₂)) / ((162 : K) * c₁ * c₁)), ((((4 : K) * c₂ * c₂ * c₂ * s + (3 : K) * c₂ * c₂ * c₂)) / ((24 : K) * c₁ * s)), (((c₂ * c₂ * c₂)) / (s))]⟩,
       ⟨3, -2, [(((-c₂)) / ((6 : K))), (((-(35 : K) * (v₁ : K) * c₁ * c₂ + (35 : K) * (v₂ : K) * c₁ * c₂ - (8 : K) * c₁ * c₂)) / ((8 : K) * s)), (((-(3675 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₂ + (7350 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₂ + (699 : K) * (v₁ : K) * c₁ * c₁ * c₂ - (3675 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₂ - (699 : K) * (v₂ : K) * c₁ * c₁ * c₂)) / ((64 : K) * s * s))]⟩,
       ⟨1, 0, [(1 : K)]⟩,
       ⟨3, 0, [(1 : K), ((((108 : K) * c₁ * s + (81 : K) * c₁)) / ((4 : K) * s)), ((((162 : K) * c₁ * c₁)) / (s))]⟩,
       ⟨3, 0, [(1 : K), (((-(27 : K) * c₁ * s + (6 : K) * c₁)) / (s)), (((-(162 : K) * c₁ * c₁)) / (s))]⟩,
       ⟨1, 0, [c₁]⟩,
       ⟨1, 0, [c₂]⟩,
       ⟨1, 0, [(1 : K)]⟩,
       ⟨3, 0, [c₁, ((((108 : K) * (v₁ : K) * c₁ * c₁ * s + (81 : K) * (v₁ : K) * c₁ * c₁)) / ((4 : K) * s)), ((((11664 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * s * s + (17496 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * s + (6561 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ - (11664 : K) * (v₁ : K) * c₁ * c₁ * c₁ * s * s - (12312 : K) * (v₁ : K) * c₁ * c₁ * c₁ * s - (6561 : K) * (v₁ : K) * c₁ * c₁ * c₁)) / ((32 : K) * s * s))]⟩,
       ⟨3, 0, [c₂, ((((108 : K) * (v₂ : K) * c₁ * c₂ * s + (81 : K) * (v₂ : K) * c₁ * c₂)) / ((4 : K) * s)), ((((11664 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₂ * s * s + (17496 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₂ * s + (6561 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₂ - (11664 : K) * (v₂ : K) * c₁ * c₁ * c₂ * s * s - (12312 : K) * (v₂ : K) * c₁ * c₁ * c₂ * s - (6561 : K) * (v₂ : K) * c₁ * c₁ * c₂)) / ((32 : K) * s * s))]⟩,
       ⟨1, 0, [(1 : K)]⟩,
       ⟨3, 0, [c₁, (((-(27 : K) * (v₁ : K) * c₁ * c₁ * s + (6 : K) * (v₁ : K) * c₁ * c₁)) / (s)), ((((729 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * s * s - (324 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * s + (36 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ - (729 : K) * (v₁ : K) * c₁ * c₁ * c₁ * s * s - (36 : K) * (v₁ : K) * c₁ * c₁ * c₁)) / ((2 : K) * s * s))]⟩,
       ⟨3, 0, [c₂, (((-(27 : K) * (v₂ : K) * c₁ * c₂ * s + (6 : K) * (v₂ : K) * c₁ * c₂)) / (s)), ((((729 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₂ * s * s - (324 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₂ * s + (36 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₂ - (729 : K) * (v₂ : K) * c₁ * c₁ * c₂ * s * s - (36 : K) * (v₂ : K) * c₁ * c₁ * c₂)) / ((2 : K) * s * s))]⟩,
       ⟨1, 0, [(1 : K)]⟩,
       ⟨1, 0, [(((-(3 : K) * c₁)) / (c₂))]⟩,
       ⟨1, 2, [((324 : K) * (v₁ : K) * c₁ - (162 : K) * (v₂ : K) * c₁ - (162 : K) * (v₃ : K) * c₁ + (162 : K) * c₁)]⟩,
       ⟨1, 3, [((((972 : K) * (v₁ : K) * c₁ * c₁ - (486 : K) * (v₂ : K) * c₁ * c₁ - (486 : K) * (v₃ : K) * c₁ * c₁ + (486 : K) * c₁ * c₁)) / (c₂))]⟩,
       ⟨3, 2, [((((162 : K) * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂)), ((((8748 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * s + (6561 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁)) / ((2 : K) * s * c₂ * c₂ * c₂)), ((((944784 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s + (1417176 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s + (531441 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (944784 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (997272 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s - (531441 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / ((16 : K) * s * s * c₂ * c₂ * c₂))]⟩,
       ⟨3, 2, [((((162 : K) * c₁ * c₁)) / (c₂ * c₂)), ((((8748 : K) * (v₂ : K) * c₁ * c₁ * c₁ * s + (6561 : K) * (v₂ : K) * c₁ * c₁ * c₁)) / ((2 : K) * s * c₂ * c₂)), ((((944784 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s * s + (1417176 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s + (531441 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (944784 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s * s - (997272 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s - (531441 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁)) / ((16 : K) * c₂ * c₂ * s * s))]⟩,
       ⟨1, 0, [(((c₁ * c₁)) / (c₂ * c₂))]⟩,
       ⟨3, 2, [(((-(6 : K) * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂ * c₂)), (((-(315 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (324 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s + (243 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (324 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s)) / ((2 : K) * s * c₂ * c₂ * c₂ * c₂)), (((-(33075 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (68040 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s + (51030 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (68040 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s + (21411 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (34992 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (52488 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s - (19683 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (34992 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (52488 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s - (19683 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / ((16 : K) * s * s * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨3, 2, [(((-(6 : K) * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂)), ((((162 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * s - (36 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ + (162 : K) * c₁ * c₁ * c₁ * c₁ * s)) / (s * c₂ * c₂ * c₂)), (((-(2187 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s + (972 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s - (108 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (2187 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s + (972 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s + (108 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / (s * s * c₂ * c₂ * c₂))]⟩,
       ⟨1, 6, [((((708588 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s + (373977 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (708588 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s - (373977 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / (s * c₂ * c₂ * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 3, [(((-(486 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 5, [(((-(157464 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (78732 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (78732 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (78732 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 7, [(((-(2125764 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s - (1121931 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (2125764 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s + (1121931 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / (s * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 3, [(((-(486 : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 3, [(((-(486 : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 2, [(-(324 : K) * (v₁ : K) * c₁ + (162 : K) * (v₂ : K) * c₁ + (162 : K) * (v₃ : K) * c₁ - (162 : K) * c₁)]⟩,
       ⟨1, 4, [(((-(8748 : K) * (v₁ : K) * c₁ * c₁ * c₁ * s - (4617 : K) * (v₁ : K) * c₁ * c₁ * c₁ + (8748 : K) * (v₂ : K) * c₁ * c₁ * c₁ * s + (4617 : K) * (v₂ : K) * c₁ * c₁ * c₁)) / ((2 : K) * c₂ * s))]⟩,
       ⟨1, 0, [(((-c₂)) / (c₁))]⟩,
       ⟨1, -2, [(((-(1 : K))) / ((162 : K) * c₁ * (((2 : K) * (v₁ : K)) - (v₂ : K) - (v₃ : K) + (1 : K))))]⟩,
       ⟨1, -4, [(((-(2 : K) * c₂ * s)) / ((243 : K) * ((v₁ : K) - (v₂ : K)) * c₁ * c₁ * c₁ * (((36 : K) * s) + (19 : K))))]⟩,
       ⟨1, 0, [(((-c₁)) / (c₂))]⟩,
       ⟨⟨1, 0, [(-(1 : K))]⟩, ⟨1, -1, [(((-(8 : K) * (v₁ : K) * c₂ * s + (4 : K) * (v₂ : K) * c₂ * s + (4 : K) * (v₃ : K) * c₂ * s - (4 : K) * c₂ * s)) / ((3 : K) * ((v₁ : K) - (v₂ : K)) * c₁ * (((36 : K) * s) + (19 : K))))]⟩, ⟨1, -2, [(((1 : K)) / ((54 : K) * c₁ * c₂ * (((2 : K) * (v₁ : K)) - (v₂ : K) - (v₃ : K) + (1 : K))))]⟩, ⟨1, -3, [((((2 : K) * s)) / ((81 : K) * ((v₁ : K) - (v₂ : K)) * c₁ * c₁ * (((36 : K) * s) + (19 : K))))]⟩⟩,
       ⟨⟨1, 2, [(-(324 : K) * (v₁ : K) * c₁ + (162 : K) * (v₂ : K) * c₁ + (162 : K) * (v₃ : K) * c₁ - (162 : K) * c₁)]⟩, ⟨1, 0, [((2 : K) * (v₁ : K) * c₂ * c₂ - (v₂ : K) * c₂ * c₂ - (v₃ : K) * c₂ * c₂ + c₂ * c₂)]⟩, ⟨1, 2, [((((162 : K) * c₁ * c₁)) / (c₂ * c₂ * c₂))]⟩, ⟨1, 0, [(((-c₁)) / (c₂))]⟩⟩,
       ⟨⟨1, 4, [(((-(8748 : K) * (v₁ : K) * c₁ * c₁ * c₁ * s - (4617 : K) * (v₁ : K) * c₁ * c₁ * c₁ + (8748 : K) * (v₂ : K) * c₁ * c₁ * c₁ * s + (4617 : K) * (v₂ : K) * c₁ * c₁ * c₁)) / ((2 : K) * c₂ * s))]⟩, ⟨1, 2, [((((2916 : K) * (v₁ : K) * c₁ * c₁ * c₁ * s + (1539 : K) * (v₁ : K) * c₁ * c₁ * c₁ - (2916 : K) * (v₂ : K) * c₁ * c₁ * c₁ * s - (1539 : K) * (v₂ : K) * c₁ * c₁ * c₁)) / ((4 : K) * s))]⟩, ⟨1, 2, [((((6 : K) * c₁)) / (c₂ * c₂))]⟩, ⟨1, 0, [(((-c₁)) / (c₂))]⟩⟩⟩ := by
  dsimp (config := { zeta := true, beta := true, iota := true, proj := true }) only [B1StepStgCond]
  try generalize h__d5 : (((76 : K) * (s * s) * (v₁ : K)) - ((76 : K) * (s * s) * (v₂ : K)) + ((162 : K) * s * (v₁ : K)) - ((81 : K) * s * (v₂ : K)) - ((81 : K) * s * (v₃ : K)) + ((81 : K) * s) + ((81 : K) * (v₁ : K)) - ((81 : K) * (v₂ : K)) - ((81 : K) * (v₃ : K))) = d__5 at *
  try generalize h__d1 : (((2 : K) * (v₁ : K)) - (v₂ : K) - (v₃ : K) + (1 : K)) = d__1 at *
  try generalize h__d3 : ((v₁ : K) - (v₂ : K) - (v₃ : K)) = d__3 at *
  try generalize h__d4 : (((36 : K) * s) + (19 : K)) = d__4 at *
  try generalize h__d2 : ((v₁ : K) - (v₂ : K)) = d__2 at *
  try generalize h__d6 : (s + (1 : K)) = d__6 at *
  try generalize h__d7 : (s - (2 : K)) = d__7 at *
  try generalize h__d8 : (s - (3 : K)) = d__8 at *
  refine ⟨⟨by omega, by omega, by omega, by omega, by omega, by omega,
      by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
      by omega, by omega, by omega, by omega⟩,
     ⟨by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero ((by norm_num : (-3 : K) ≠ 0)) (hc2))⟩, by b1_jp,
      (by b1_om), by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-6 : K) ≠ 0)) hc1) hc1) (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2))⟩, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (3 : K) ≠ 0)) hc1) hc1) hv_nz1⟩, by b1_jp,
      (by b1_om), by b1_jp⟩,
     ⟨⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-486 : K) ≠ 0)) hc1) hc1) hc1) hc1) hv_nz1) (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-486 : K) ≠ 0)) hc1) hc1) hc1) hc1) hv_nz1) (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-486 : K) ≠ 0)) hc1) hc1) hc1) hc1) hv_nz1) (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-486 : K) ≠ 0)) hc1) hc1) hv_nz1) (hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-486 : K) ≠ 0)) hc1) hc1) hv_nz1) (hc2)), by b1_om, by b1_om, by b1_eq⟩,
      by b1_jp,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (hc1) hc1) (mul_ne_zero (hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩⟩,
     ⟨by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev⟩,
     ⟨by b1_jp, (by b1_om), by b1_jp, by b1_jp,
      by b1_jp, (by b1_om), by b1_jp,
      by b1_jp, by b1_jp, (by b1_om), by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_zto, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (19683 : K) ≠ 0)) hv_nz2) hc1) hc1) hc1) hc1) hc1) hc1) hc1) hc1) hs_nz1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hs) hc2) hc2) hc2) hc2) hc2) hc2))⟩, by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp⟩,
     ⟨⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (486 : K) ≠ 0)) hc1) hc1) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (486 : K) ≠ 0)) hc1) hc1) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (486 : K) ≠ 0)) hc1) hc1) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal mul_ne_zero (mul_ne_zero ((by norm_num : (-162 : K) ≠ 0)) hc1) hv_nz1, by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-243 : K) ≠ 0)) hv_nz2) hc1) hc1) hc1) hs_nz1) (mul_ne_zero (mul_ne_zero ((by norm_num : (2 : K) ≠ 0)) hc2) hs)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero ((by norm_num : (-1 : K) ≠ 0)) hc2) (hc1)), by b1_om, by b1_om, by b1_eq⟩,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp⟩⟩

set_option linter.unusedVariables false in
set_option maxHeartbeats 2400000 in
private theorem c1a_Bp_mid_R3_cond {K : Type u} [Field K] [CharZero K]
    (v₁ v₂ v₃ : ℤ) {c₁ c₂ s : K}
    (hc1 : c₁ ≠ 0) (hc2 : c₂ ≠ 0) (hs : s ≠ 0)
    (hv2 : 0 ≤ v₂)
    (hlo : v₂ < v₁ - v₃)
    (hhi : v₁ - v₃ < 2 * v₂ + 1)
    (hneq : v₁ ≠ v₂)
    (hha : 2 * v₁ - v₂ - v₃ + 1 ≠ 0)
    (hv_nz1 : (((2 : K) * (v₁ : K)) - (v₂ : K) - (v₃ : K) + (1 : K)) ≠ 0)
    (hv_nz2 : ((v₁ : K) - (v₂ : K)) ≠ 0)
    (hv_nz3 : ((v₁ : K) - (v₂ : K) - (v₃ : K)) ≠ 0)
    (hs_nz1 : (((36 : K) * s) + (19 : K)) ≠ 0)
    (hs_nz2 : (((76 : K) * (s * s) * (v₁ : K)) - ((76 : K) * (s * s) * (v₂ : K)) + ((162 : K) * s * (v₁ : K)) - ((81 : K) * s * (v₂ : K)) - ((81 : K) * s * (v₃ : K)) + ((81 : K) * s) + ((81 : K) * (v₁ : K)) - ((81 : K) * (v₂ : K)) - ((81 : K) * (v₃ : K))) ≠ 0)
    (hs_nz3 : (s + (1 : K)) ≠ 0)
    (hs_nz4 : (s - (2 : K)) ≠ 0)
    (hs_nz5 : (s - (3 : K)) ≠ 0) :
    B1StepStgCond ⟨.XE (.TL), .XR, .XE (.TL), .XL, .XL, .XE (.TR), .XL, .XE (.TE 0), .XL, .XL, .XR, .XL, .XR, .XL, .XL, .XL⟩ (v₁) (v₂) (v₃) (c₁) c₂
      ⟨(-v₃), (v₂ + 1), (v₁ - v₂ - v₃ + 1), (v₁ + 1)⟩ ⟨(v₁ - 2 * v₃ + 1), (2 * v₁ - 2 * v₃ + 2), (-v₂), (v₁ - v₂)⟩ ⟨(-v₃), (v₁ - v₃ + 1), (-v₂), (v₁ - v₂)⟩
      ⟨⟨1, 0, [(-(1 : K))]⟩, ⟨1, -1, [(((-(8 : K) * (v₁ : K) * c₂ * s + (4 : K) * (v₂ : K) * c₂ * s + (4 : K) * (v₃ : K) * c₂ * s - (4 : K) * c₂ * s)) / ((3 : K) * ((v₁ : K) - (v₂ : K)) * c₁ * (((36 : K) * s) + (19 : K))))]⟩, ⟨1, -2, [(((1 : K)) / ((54 : K) * c₁ * c₂ * (((2 : K) * (v₁ : K)) - (v₂ : K) - (v₃ : K) + (1 : K))))]⟩, ⟨1, -3, [((((2 : K) * s)) / ((81 : K) * ((v₁ : K) - (v₂ : K)) * c₁ * c₁ * (((36 : K) * s) + (19 : K))))]⟩⟩
      ⟨⟨1, -2, [(((-(4 : K))) / ((27 : K) * c₁ * (((2 : K) * (v₁ : K)) - (v₂ : K) - (v₃ : K) + (1 : K))))]⟩, ⟨1, -1, [(((-(3 : K) * c₁)) / (s))]⟩, ⟨1, -1, [(((-(4 : K) * s)) / ((81 : K) * c₁ * c₂ * (((2 : K) * (v₁ : K)) - (v₂ : K) - (v₃ : K) + (1 : K))))]⟩, ⟨1, 0, [(((-c₁)) / (c₂))]⟩⟩
      ⟨⟨1, 0, [(((-(4 : K))) / ((3 : K)))]⟩, ⟨1, 0, [((((4 : K) * c₁)) / (s))]⟩, ⟨1, 0, [(((s + (1 : K))) / ((3 : K) * c₂))]⟩, ⟨1, 0, [(((-c₁ * s - c₁)) / (c₂ * s))]⟩⟩
      ⟨(v₂ - v₃ + 1), (v₁ + v₂ - v₃ + 2), 1, (v₁ + 1)⟩ ⟨(v₁ - v₂ - 2 * v₃), (2 * v₁ - v₂ - 2 * v₃ + 1), (v₁ - 2 * v₂ - v₃), (2 * v₁ - 2 * v₂ - v₃)⟩ ⟨(-v₃), (v₁ - v₂ - v₃), (-v₁ + v₂ + v₃ + 1), v₃⟩
      ⟨⟨1, -3, [(((-(2 : K) * s)) / ((81 : K) * ((v₁ : K) - (v₂ : K)) * c₁ * c₁ * (((36 : K) * s) + (19 : K))))]⟩,
       ⟨1, -2, [(((4 : K)) / ((27 : K) * c₂ * (((2 : K) * (v₁ : K)) - (v₂ : K) - (v₃ : K) + (1 : K))))]⟩,
       ⟨1, 0, [((((4 : K) * c₁ * s + (4 : K) * c₁)) / ((3 : K) * c₂ * s))]⟩,
       ⟨1, -2, [(((4 : K)) / ((27 : K) * c₁ * (((2 : K) * (v₁ : K)) - (v₂ : K) - (v₃ : K) + (1 : K))))]⟩,
       ⟨1, -2, [(((-(2 : K))) / ((81 : K) * c₁ * c₂ * (((2 : K) * (v₁ : K)) - (v₂ : K) - (v₃ : K) + (1 : K))))]⟩,
       ⟨1, -1, [(((-(4 : K) * s - (4 : K))) / ((81 : K) * c₂ * c₂ * (((2 : K) * (v₁ : K)) - (v₂ : K) - (v₃ : K) + (1 : K))))]⟩,
       ⟨1, -3, [((((2 : K) * s * s + (2 : K) * s)) / ((243 : K) * ((v₁ : K) - (v₂ : K)) * c₂ * c₁ * c₁ * (((36 : K) * s) + (19 : K))))]⟩,
       ⟨1, 0, [(((c₁ * c₁ * s + c₁ * c₁)) / (s * c₂ * c₂))]⟩,
       ⟨1, -5, [(((-(32 : K) * s)) / ((6561 : K) * ((v₁ : K) - (v₂ : K)) * (((2 : K) * (v₁ : K)) - (v₂ : K) - (v₃ : K) + (1 : K)) * c₁ * c₁ * c₁ * (((36 : K) * s) + (19 : K))))]⟩,
       ⟨1, -3, [(((-(8 : K) * s - (8 : K))) / ((243 : K) * ((v₁ : K) - (v₂ : K)) * c₂ * c₂ * (((36 : K) * s) + (19 : K))))]⟩,
       ⟨1, -3, [((((16 : K) * s + (16 : K))) / ((81 : K) * ((v₁ : K) - (v₂ : K)) * c₂ * (((36 : K) * s) + (19 : K))))]⟩,
       ⟨1, -2, [(((-(16 : K) * c₁)) / ((27 : K) * c₂ * s * (((2 : K) * (v₁ : K)) - (v₂ : K) - (v₃ : K) + (1 : K))))]⟩,
       ⟨1, -4, [(((-(8 : K))) / ((81 : K) * ((v₁ : K) - (v₂ : K)) * c₁ * (((36 : K) * s) + (19 : K))))]⟩,
       ⟨1, -5, [(((-(32 : K) * s - (32 : K))) / ((6561 : K) * ((v₁ : K) - (v₂ : K)) * (((2 : K) * (v₁ : K)) - (v₂ : K) - (v₃ : K) + (1 : K)) * c₁ * c₂ * c₂ * (((36 : K) * s) + (19 : K))))]⟩,
       ⟨1, -3, [((((16 : K) * c₂ * s)) / ((81 : K) * ((v₁ : K) - (v₂ : K)) * c₁ * c₁ * (((36 : K) * s) + (19 : K))))]⟩,
       ⟨1, -3, [(((-(8 : K) * s)) / ((243 : K) * ((v₁ : K) - (v₂ : K)) * c₁ * c₁ * (((36 : K) * s) + (19 : K))))]⟩,
       ⟨1, 1, [(((-(162 : K) * (v₁ : K) * c₂ * c₂ + (81 : K) * (v₂ : K) * c₂ * c₂ + (81 : K) * (v₃ : K) * c₂ * c₂ - (81 : K) * c₂ * c₂)) / ((4 : K) * (s + (1 : K))))]⟩,
       ⟨1, 3, [((((8748 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * s + (4617 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ - (8748 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s - (4617 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁)) / ((2 : K) * c₂ * s * s))]⟩,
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
       ⟨1, -2, [(((-(2 : K))) / ((81 : K) * c₂ * (((2 : K) * (v₁ : K)) - (v₂ : K) - (v₃ : K) + (1 : K))))]⟩,
       ⟨1, -2, [(((10 : K)) / ((81 : K) * c₁ * (((2 : K) * (v₁ : K)) - (v₂ : K) - (v₃ : K) + (1 : K))))]⟩,
       ⟨1, -5, [((((80 : K) * s)) / ((19683 : K) * ((v₁ : K) - (v₂ : K)) * (((2 : K) * (v₁ : K)) - (v₂ : K) - (v₃ : K) + (1 : K)) * c₁ * c₁ * c₁ * (((36 : K) * s) + (19 : K))))]⟩,
       ⟨1, -1, [(((-(4 : K) * c₁ * s - (4 : K) * c₁)) / ((81 : K) * c₂ * c₂ * (((2 : K) * (v₁ : K)) - (v₂ : K) - (v₃ : K) + (1 : K))))]⟩,
       ⟨1, 0, [(1 : K)]⟩,
       ⟨1, 0, [(((c₁ * c₁ * s + c₁ * c₁)) / (s * c₂ * c₂))]⟩,
       ⟨1, -3, [((((2 : K) * s * s + (4 : K) * s + (2 : K))) / ((243 : K) * ((v₁ : K) - (v₂ : K)) * c₂ * c₂ * (((36 : K) * s) + (19 : K))))]⟩,
       ⟨1, 0, [(((c₁ * c₁ * s + c₁ * c₁)) / (s * c₂ * c₂))]⟩,
       ⟨1, -1, [(((-(4 : K) * c₁ * c₁ * c₁ * s * s - (8 : K) * c₁ * c₁ * c₁ * s - (4 : K) * c₁ * c₁ * c₁)) / ((81 : K) * s * c₂ * c₂ * c₂ * c₂ * (((2 : K) * (v₁ : K)) - (v₂ : K) - (v₃ : K) + (1 : K))))]⟩,
       ⟨1, -4, [((((32 : K) * c₁ * s * s + (64 : K) * c₁ * s + (32 : K) * c₁)) / ((19683 : K) * ((v₁ : K) - (v₂ : K)) * (((2 : K) * (v₁ : K)) - (v₂ : K) - (v₃ : K) + (1 : K)) * c₂ * c₂ * c₂ * c₂ * (((36 : K) * s) + (19 : K))))]⟩,
       ⟨1, -3, [(((-(8 : K) * c₁ * c₁ * c₁ * s * s - (16 : K) * c₁ * c₁ * c₁ * s - (8 : K) * c₁ * c₁ * c₁)) / ((6561 : K) * s * c₂ * c₂ * c₂ * c₂ * c₂ * (((2 : K) * (v₁ : K)) - (v₂ : K) - (v₃ : K) + (1 : K)) * (((2 : K) * (v₁ : K)) - (v₂ : K) - (v₃ : K) + (1 : K))))]⟩,
       ⟨1, -4, [((((32 : K) * c₁ * s * s + (64 : K) * c₁ * s + (32 : K) * c₁)) / ((19683 : K) * ((v₁ : K) - (v₂ : K)) * (((2 : K) * (v₁ : K)) - (v₂ : K) - (v₃ : K) + (1 : K)) * c₂ * c₂ * c₂ * c₂ * (((36 : K) * s) + (19 : K))))]⟩,
       ⟨1, -3, [(((-(8 : K) * s - (8 : K))) / ((243 : K) * ((v₁ : K) - (v₂ : K)) * c₂ * c₂ * (((36 : K) * s) + (19 : K))))]⟩,
       ⟨1, -3, [(((-(8 : K) * s - (8 : K))) / ((243 : K) * ((v₁ : K) - (v₂ : K)) * c₂ * c₂ * (((36 : K) * s) + (19 : K))))]⟩,
       ⟨1, 1, [((((108 : K) * (v₁ : K) * c₁ * c₁ * s + (57 : K) * (v₁ : K) * c₁ * c₁ - (108 : K) * (v₂ : K) * c₁ * c₁ * s - (57 : K) * (v₂ : K) * c₁ * c₁)) / ((4 : K) * c₂ * s * (((2 : K) * (v₁ : K)) - (v₂ : K) - (v₃ : K) + (1 : K))))]⟩,
       ⟨1, 0, [(-(1 : K))]⟩,
       ⟨1, 1, [((((162 : K) * (v₁ : K) * c₂ * c₂ - (81 : K) * (v₂ : K) * c₂ * c₂ - (81 : K) * (v₃ : K) * c₂ * c₂ + (81 : K) * c₂ * c₂)) / ((4 : K) * c₁ * (s + (1 : K))))]⟩,
       ⟨1, -1, [((((8 : K) * (v₁ : K) * c₂ * s - (4 : K) * (v₂ : K) * c₂ * s - (4 : K) * (v₃ : K) * c₂ * s + (4 : K) * c₂ * s)) / ((3 : K) * ((v₁ : K) - (v₂ : K)) * c₁ * c₁ * (((36 : K) * s) + (19 : K))))]⟩,
       ⟨1, 0, [(-(1 : K))]⟩,
       ⟨1, -1, [((((4 : K) * c₁ * s + (4 : K) * c₁)) / ((81 : K) * c₂ * c₂ * (((2 : K) * (v₁ : K)) - (v₂ : K) - (v₃ : K) + (1 : K))))]⟩,
       ⟨⟨1, -3, [((((16 : K) * c₂ * s)) / ((81 : K) * ((v₁ : K) - (v₂ : K)) * c₁ * c₁ * c₁ * (((36 : K) * s) + (19 : K))))]⟩, ⟨1, -3, [(((-(16 : K) * c₂ * s)) / ((81 : K) * ((v₁ : K) - (v₂ : K)) * c₁ * c₁ * (((36 : K) * s) + (19 : K))))]⟩, ⟨1, -3, [(((-(8 : K) * s)) / ((243 : K) * ((v₁ : K) - (v₂ : K)) * c₁ * c₁ * c₁ * (((36 : K) * s) + (19 : K))))]⟩, ⟨1, -3, [((((8 : K) * s)) / ((243 : K) * ((v₁ : K) - (v₂ : K)) * c₁ * c₁ * (((36 : K) * s) + (19 : K))))]⟩⟩,
       ⟨⟨1, 1, [((((108 : K) * (v₁ : K) * c₁ * c₁ * s + (57 : K) * (v₁ : K) * c₁ * c₁ - (108 : K) * (v₂ : K) * c₁ * c₁ * s - (57 : K) * (v₂ : K) * c₁ * c₁)) / ((4 : K) * c₂ * s * (((2 : K) * (v₁ : K)) - (v₂ : K) - (v₃ : K) + (1 : K))))]⟩, ⟨1, 1, [(((-(108 : K) * (v₁ : K) * c₁ * c₁ * c₁ * s - (57 : K) * (v₁ : K) * c₁ * c₁ * c₁ + (108 : K) * (v₂ : K) * c₁ * c₁ * c₁ * s + (57 : K) * (v₂ : K) * c₁ * c₁ * c₁)) / ((4 : K) * c₂ * s * (((2 : K) * (v₁ : K)) - (v₂ : K) - (v₃ : K) + (1 : K))))]⟩, ⟨1, -1, [(((-(4 : K) * s - (4 : K))) / ((81 : K) * c₂ * c₂ * (((2 : K) * (v₁ : K)) - (v₂ : K) - (v₃ : K) + (1 : K))))]⟩, ⟨1, -1, [((((4 : K) * c₁ * s + (4 : K) * c₁)) / ((81 : K) * c₂ * c₂ * (((2 : K) * (v₁ : K)) - (v₂ : K) - (v₃ : K) + (1 : K))))]⟩⟩,
       ⟨⟨1, 0, [(-(1 : K))]⟩, ⟨1, 3, [(((-(8748 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * s - (4617 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ + (8748 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s + (4617 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁)) / ((2 : K) * c₂ * s * s))]⟩, ⟨1, -2, [((((2 : K) * (v₁ : K) * c₂ * s - (v₂ : K) * c₂ * s - (v₃ : K) * c₂ * s + c₂ * s)) / ((6 : K) * ((v₁ : K) - (v₂ : K)) * c₁ * c₁ * c₁ * (((36 : K) * s) + (19 : K))))]⟩, ⟨1, 1, [((((162 : K) * (v₁ : K) * c₁ - (81 : K) * (v₂ : K) * c₁ - (81 : K) * (v₃ : K) * c₁ + (81 : K) * c₁)) / ((4 : K) * s))]⟩⟩⟩ := by
  dsimp (config := { zeta := true, beta := true, iota := true, proj := true }) only [B1StepStgCond]
  try generalize h__d5 : (((76 : K) * (s * s) * (v₁ : K)) - ((76 : K) * (s * s) * (v₂ : K)) + ((162 : K) * s * (v₁ : K)) - ((81 : K) * s * (v₂ : K)) - ((81 : K) * s * (v₃ : K)) + ((81 : K) * s) + ((81 : K) * (v₁ : K)) - ((81 : K) * (v₂ : K)) - ((81 : K) * (v₃ : K))) = d__5 at *
  try generalize h__d1 : (((2 : K) * (v₁ : K)) - (v₂ : K) - (v₃ : K) + (1 : K)) = d__1 at *
  try generalize h__d3 : ((v₁ : K) - (v₂ : K) - (v₃ : K)) = d__3 at *
  try generalize h__d4 : (((36 : K) * s) + (19 : K)) = d__4 at *
  try generalize h__d2 : ((v₁ : K) - (v₂ : K)) = d__2 at *
  try generalize h__d6 : (s + (1 : K)) = d__6 at *
  try generalize h__d7 : (s - (2 : K)) = d__7 at *
  try generalize h__d8 : (s - (3 : K)) = d__8 at *
  refine ⟨⟨by omega, by omega, by omega, by omega, by omega, by omega,
      by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
      by omega, by omega, by omega, by omega⟩,
     ⟨by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero ((by norm_num : (-2 : K) ≠ 0)) (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (81 : K) ≠ 0)) hc1) hc2) hv_nz1))⟩, by b1_jp,
      (by b1_om), by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (2 : K) ≠ 0)) hs) hs_nz3) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (243 : K) ≠ 0)) hv_nz2) hc2) hc1) hc1) hs_nz1))⟩, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero ((by norm_num : (-8 : K) ≠ 0)) (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (81 : K) ≠ 0)) hv_nz2) hc1) hs_nz1))⟩, by b1_jp,
      (by b1_om), by b1_jp⟩,
     ⟨⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero ((by norm_num : (-32 : K) ≠ 0)) hs_nz3) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (6561 : K) ≠ 0)) hv_nz2) hv_nz1) hc1) hc2) hc2) hs_nz1)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero ((by norm_num : (-32 : K) ≠ 0)) hs_nz3) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (6561 : K) ≠ 0)) hv_nz2) hv_nz1) hc1) hc2) hc2) hs_nz1)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero ((by norm_num : (-32 : K) ≠ 0)) hs_nz3) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (6561 : K) ≠ 0)) hv_nz2) hv_nz1) hc1) hc2) hc2) hs_nz1)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero ((by norm_num : (-32 : K) ≠ 0)) hs) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (6561 : K) ≠ 0)) hv_nz2) hv_nz1) hc1) hc1) hc1) hs_nz1)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero ((by norm_num : (-32 : K) ≠ 0)) hs) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (6561 : K) ≠ 0)) hv_nz2) hv_nz1) hc1) hc1) hc1) hs_nz1)), by b1_om, by b1_om, by b1_eq⟩,
      by b1_jp,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (hs_nz3) hc1) hc1) (mul_ne_zero (mul_ne_zero (hs) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩⟩,
     ⟨by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev⟩,
     ⟨by b1_jp, ⟨by b1_om, by b1_om, by b1_om, by b1_zto, by b1_nz_goal (div_ne_zero ((by norm_num : (10 : K) ≠ 0)) (mul_ne_zero (mul_ne_zero ((by norm_num : (81 : K) ≠ 0)) hc1) hv_nz1))⟩, by b1_jp, by b1_jp,
      by b1_jp, (by b1_om), by b1_jp,
      by b1_jp, by b1_jp, (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp⟩,
     ⟨⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-32 : K) ≠ 0)) hc1) hs_nz3) hs_nz3) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (19683 : K) ≠ 0)) hv_nz2) hv_nz1) hc2) hc2) hc2) hc2) hs_nz1)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-32 : K) ≠ 0)) hc1) hs_nz3) hs_nz3) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (19683 : K) ≠ 0)) hv_nz2) hv_nz1) hc2) hc2) hc2) hc2) hs_nz1)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-32 : K) ≠ 0)) hc1) hs_nz3) hs_nz3) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (19683 : K) ≠ 0)) hv_nz2) hv_nz1) hc2) hc2) hc2) hc2) hs_nz1)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (3 : K) ≠ 0)) hv_nz2) hc1) hc1) hs_nz1) (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (4 : K) ≠ 0)) hc2) hs) hv_nz1)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (by norm_num : (-1 : K) ≠ 0), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (81 : K) ≠ 0)) hc2) hc2) hv_nz1) (mul_ne_zero (mul_ne_zero ((by norm_num : (4 : K) ≠ 0)) hc1) hs_nz3)), by b1_om, by b1_om, by b1_eq⟩,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp⟩⟩

set_option maxHeartbeats 1600000 in
theorem classB1_c1a_Bp_mid_norm {K : Type u} [Field K] [CharZero K]
    {F₀ F₁ F₂ F₃ : RatFunc K} {v₁ v₂ v₃ : ℤ} {c₁ c₂ : K}
    (hc1 : c₁ ≠ 0) (hc2 : c₂ ≠ 0)
    (hF₀ : HasOrdVal F₀ 0 1) (hF₁ : HasOrdVal F₁ v₁ c₁)
    (hF₂ : HasOrdVal F₂ v₂ c₂) (hF₃ : HasOrdVal F₃ v₃ 1)
    (hv2 : 0 ≤ v₂) (hlo : v₂ < v₁ - v₃) (hhi : v₁ - v₃ < 2 * v₂ + 1) (hneq : v₁ ≠ v₂) (hha : 2 * v₁ - v₂ - v₃ + 1 ≠ 0) :
    B1NormGoal F₀ F₁ F₂ F₃ := by
  have hv_nz1 : (((2 : K) * (v₁ : K)) - (v₂ : K) - (v₃ : K) + (1 : K)) ≠ 0 := by
    have heq : (((2 : K) * (v₁ : K)) - (v₂ : K) - (v₃ : K) + (1 : K)) = (((((2 : ℤ) * v₁) - v₂ - v₃ + (1 : ℤ)) : ℤ) : K) := by first | rfl | (push_cast; ring)
    rw [heq]; exact Int.cast_ne_zero.mpr (by omega)
  have hv_nz2 : ((v₁ : K) - (v₂ : K)) ≠ 0 := by
    have heq : ((v₁ : K) - (v₂ : K)) = (((v₁ - v₂) : ℤ) : K) := by first | rfl | (push_cast; ring)
    rw [heq]; exact Int.cast_ne_zero.mpr (by omega)
  have hv_nz3 : ((v₁ : K) - (v₂ : K) - (v₃ : K)) ≠ 0 := by
    have heq : ((v₁ : K) - (v₂ : K) - (v₃ : K)) = (((v₁ - v₂ - v₃) : ℤ) : K) := by first | rfl | (push_cast; ring)
    rw [heq]; exact Int.cast_ne_zero.mpr (by omega)
  let sP0 : Polynomial K := polyOfList [(19 : K), (36 : K)]
  let sP1 : Polynomial K := polyOfList [(((81 : K) * (v₁ : K)) - ((81 : K) * (v₂ : K)) - ((81 : K) * (v₃ : K))), (((162 : K) * (v₁ : K)) - ((81 : K) * (v₂ : K)) - ((81 : K) * (v₃ : K)) + (81 : K)), (((76 : K) * (v₁ : K)) - ((76 : K) * (v₂ : K)))]
  let sP2 : Polynomial K := polyOfList [(1 : K), (1 : K)]
  let sP3 : Polynomial K := polyOfList [(-2 : K), (1 : K)]
  let sP4 : Polynomial K := polyOfList [(-3 : K), (1 : K)]
  obtain ⟨s, hs, hs_all⟩ := exists_ne_zero_eval_ne_zero [sP0, sP1, sP2, sP3, sP4] (by
    intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl
    · exact poly_ne_zero_of_coeff 0 (by rw [polyOfList_coeff]; dsimp [listCoeff, List.getD]; exact (by norm_num : (19 : K) ≠ 0))
    · exact poly_ne_zero_of_coeff 0 (by rw [polyOfList_coeff]; dsimp [listCoeff, List.getD]; exact (by have h_fac : (((81 : K) * (v₁ : K)) - ((81 : K) * (v₂ : K)) - ((81 : K) * (v₃ : K))) = (81 : K) * ((v₁ : K) - (v₂ : K) - (v₃ : K)) := (by ring); rw [h_fac]; exact mul_ne_zero ((by norm_num : (81 : K) ≠ 0)) hv_nz3 : (((81 : K) * (v₁ : K)) - ((81 : K) * (v₂ : K)) - ((81 : K) * (v₃ : K))) ≠ 0))
    · exact poly_ne_zero_of_coeff 0 (by rw [polyOfList_coeff]; dsimp [listCoeff, List.getD]; exact (by norm_num : (1 : K) ≠ 0))
    · exact poly_ne_zero_of_coeff 0 (by rw [polyOfList_coeff]; dsimp [listCoeff, List.getD]; exact (by norm_num : (-2 : K) ≠ 0))
    · exact poly_ne_zero_of_coeff 0 (by rw [polyOfList_coeff]; dsimp [listCoeff, List.getD]; exact (by norm_num : (-3 : K) ≠ 0))
  )
  have hs_nz1 : (((36 : K) * s) + (19 : K)) ≠ 0 := by
    have hev := hs_all sP0 (by simp)
    convert hev using 1; simp only [sP0, polyOfList, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_zero]; ring
  have hs_nz2 : (((76 : K) * (s * s) * (v₁ : K)) - ((76 : K) * (s * s) * (v₂ : K)) + ((162 : K) * s * (v₁ : K)) - ((81 : K) * s * (v₂ : K)) - ((81 : K) * s * (v₃ : K)) + ((81 : K) * s) + ((81 : K) * (v₁ : K)) - ((81 : K) * (v₂ : K)) - ((81 : K) * (v₃ : K))) ≠ 0 := by
    have hev := hs_all sP1 (by simp)
    convert hev using 1; simp only [sP1, polyOfList, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_zero]; ring
  have hs_nz3 : (s + (1 : K)) ≠ 0 := by
    have hev := hs_all sP2 (by simp)
    convert hev using 1; simp only [sP2, polyOfList, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_zero]; ring
  have hs_nz4 : (s - (2 : K)) ≠ 0 := by
    have hev := hs_all sP3 (by simp)
    convert hev using 1; simp only [sP3, polyOfList, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_zero]; ring
  have hs_nz5 : (s - (3 : K)) ≠ 0 := by
    have hev := hs_all sP4 (by simp)
    convert hev using 1; simp only [sP4, polyOfList, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_zero]; ring
  have hcM0 := c1a_Bp_mid_M0_cond v₁ v₂ v₃ hc1 hc2 hs hv2 hlo hhi hneq hha hv_nz1 hv_nz2 hv_nz3 hs_nz1 hs_nz2 hs_nz3 hs_nz4 hs_nz5
  have hM0 := mkB1CurveBlockA_xtK hF₀ hF₁ hF₂ hF₃ 4 (by b1_om) (-v₂) (-v₂ + v₃ - 1) 1 (by b1_om) 0 1
    (C_k := (((1 : K)) / (c₂))) (D_k := ((c₁) / (c₂))) (div_ne_zero ((by norm_num : (1 : K) ≠ 0)) (hc2)) (div_ne_zero (hc1) (hc2)) (.XL) (.XE (.TE 0)) hcM0.1 hcM0.2.1
    (-v₃) 0 _ _ (by b1_om) (by b1_om) hcM0.2.2.1 hcM0.2.2.2
  have hcM1 := c1a_Bp_mid_M1_cond v₁ v₂ v₃ hc1 hc2 hs hv2 hlo hhi hneq hha hv_nz1 hv_nz2 hv_nz3 hs_nz1 hs_nz2 hs_nz3 hs_nz4 hs_nz5
  have hM1 := mkB1CurveBlockA_xtK hF₀ hF₁ hF₂ hF₃ 4 (by b1_om) (-v₂) (-v₂ + v₃ - 1) 1 (by b1_om) 0 1
    (C_k := (((2 : K)) / (c₂))) (D_k := ((c₁) / (c₂))) (div_ne_zero ((by norm_num : (2 : K) ≠ 0)) (hc2)) (div_ne_zero (hc1) (hc2)) (.XL) (.XE (.TE 0)) hcM1.1 hcM1.2.1
    (-v₃) 0 _ _ (by b1_om) (by b1_om) hcM1.2.2.1 hcM1.2.2.2
  have hcM2 := c1a_Bp_mid_M2_cond v₁ v₂ v₃ hc1 hc2 hs hv2 hlo hhi hneq hha hv_nz1 hv_nz2 hv_nz3 hs_nz1 hs_nz2 hs_nz3 hs_nz4 hs_nz5
  have hM2 := mkB1CurveBlockA_xtK hF₀ hF₁ hF₂ hF₃ 4 (by b1_om) (-v₂) (-v₂ + v₃ - 1) 1 (by b1_om) 0 1
    (C_k := (((1 : K)) / (c₂))) (D_k := ((((2 : K) * c₁)) / (c₂))) (div_ne_zero ((by norm_num : (1 : K) ≠ 0)) (hc2)) (div_ne_zero ((by have h_fac : ((2 : K) * c₁) = (2 : K) * c₁ := (by ring); rw [h_fac]; exact mul_ne_zero ((by norm_num : (2 : K) ≠ 0)) hc1 : ((2 : K) * c₁) ≠ 0)) (hc2)) (.XL) (.XE (.TE 0)) hcM2.1 hcM2.2.1
    (-v₃) 0 _ _ (by b1_om) (by b1_om) hcM2.2.2.1 hcM2.2.2.2
  have hcM3 := c1a_Bp_mid_M3_cond v₁ v₂ v₃ hc1 hc2 hs hv2 hlo hhi hneq hha hv_nz1 hv_nz2 hv_nz3 hs_nz1 hs_nz2 hs_nz3 hs_nz4 hs_nz5
  have hM3 := mkB1CurveBlockA_xtK hF₀ hF₁ hF₂ hF₃ 4 (by b1_om) (-v₂) (-v₂ + v₃ - 1) 1 (by b1_om) 0 1
    (C_k := (((3 : K)) / (c₂))) (D_k := ((c₁) / (c₂))) (div_ne_zero ((by norm_num : (3 : K) ≠ 0)) (hc2)) (div_ne_zero (hc1) (hc2)) (.XL) (.XE (.TE 0)) hcM3.1 hcM3.2.1
    (-v₃) 0 _ _ (by b1_om) (by b1_om) hcM3.2.2.1 hcM3.2.2.2
  have hcM4 := c1a_Bp_mid_M4_cond v₁ v₂ v₃ hc1 hc2 hs hv2 hlo hhi hneq hha hv_nz1 hv_nz2 hv_nz3 hs_nz1 hs_nz2 hs_nz3 hs_nz4 hs_nz5
  have hM4 := mkB1CurveBlockA_xtK hF₀ hF₁ hF₂ hF₃ 4 (by b1_om) (-v₂) (-v₂ + v₃ - 1) 1 (by b1_om) 0 1
    (C_k := (((1 : K)) / (c₂))) (D_k := ((((3 : K) * c₁)) / (c₂))) (div_ne_zero ((by norm_num : (1 : K) ≠ 0)) (hc2)) (div_ne_zero ((by have h_fac : ((3 : K) * c₁) = (3 : K) * c₁ := (by ring); rw [h_fac]; exact mul_ne_zero ((by norm_num : (3 : K) ≠ 0)) hc1 : ((3 : K) * c₁) ≠ 0)) (hc2)) (.XL) (.XE (.TE 0)) hcM4.1 hcM4.2.1
    (-v₃) 0 _ _ (by b1_om) (by b1_om) hcM4.2.2.1 hcM4.2.2.2
  have hcM5 := c1a_Bp_mid_M5_cond v₁ v₂ v₃ hc1 hc2 hs hv2 hlo hhi hneq hha hv_nz1 hv_nz2 hv_nz3 hs_nz1 hs_nz2 hs_nz3 hs_nz4 hs_nz5
  have hM5 := mkB1CurveBlockA_xtK hF₀ hF₁ hF₂ hF₃ 4 (by b1_om) (-v₂) (-v₂ + v₃ - 1) 1 (by b1_om) 0 1
    (C_k := ((s) / (c₂))) (D_k := ((((3 : K) * c₁)) / (c₂))) (div_ne_zero (hs) (hc2)) (div_ne_zero ((by have h_fac : ((3 : K) * c₁) = (3 : K) * c₁ := (by ring); rw [h_fac]; exact mul_ne_zero ((by norm_num : (3 : K) ≠ 0)) hc1 : ((3 : K) * c₁) ≠ 0)) (hc2)) (.XL) (.XE (.TE 0)) hcM5.1 hcM5.2.1
    (-v₃) 0 _ _ (by b1_om) (by b1_om) hcM5.2.2.1 hcM5.2.2.2
  have hL0 := b1_step_ord_xt_staged hF₀ hF₁ hF₂ hF₃ hM0.2.2 hM1.2.2 hM2.2.2 _ _ _ _ _ (c1a_Bp_mid_L0_cond v₁ v₂ v₃ hc1 hc2 hs hv2 hlo hhi hneq hha hv_nz1 hv_nz2 hv_nz3 hs_nz1 hs_nz2 hs_nz3 hs_nz4 hs_nz5)
  have hL1 := b1_step_ord_xt_staged hF₀ hF₁ hF₂ hF₃ hL0.2.1 hM3.2.2 hM4.2.2 _ _ _ _ _ (c1a_Bp_mid_L1_cond v₁ v₂ v₃ hc1 hc2 hs hv2 hlo hhi hneq hha hv_nz1 hv_nz2 hv_nz3 hs_nz1 hs_nz2 hs_nz3 hs_nz4 hs_nz5)
  have hL2 := b1_step_ord_xt_staged hF₀ hF₁ hF₂ hF₃ hL0.2.2.1 hL1.2.2.1 hM5.2.2 _ _ _ _ _ (c1a_Bp_mid_L2_cond v₁ v₂ v₃ hc1 hc2 hs hv2 hlo hhi hneq hha hv_nz1 hv_nz2 hv_nz3 hs_nz1 hs_nz2 hs_nz3 hs_nz4 hs_nz5)
  have hL3 := b1_step_ord_xt_staged hF₀ hF₁ hF₂ hF₃ hL0.2.2.2 hL1.2.2.2 hL2.2.2.2 _ _ _ _ _ (c1a_Bp_mid_L3_cond v₁ v₂ v₃ hc1 hc2 hs hv2 hlo hhi hneq hha hv_nz1 hv_nz2 hv_nz3 hs_nz1 hs_nz2 hs_nz3 hs_nz4 hs_nz5)
  have hR0 := b1_step_ord_xt_staged hF₀ hF₁ hF₂ hF₃ hM2.2.2 hM4.2.2 hM5.2.2 _ _ _ _ _ (c1a_Bp_mid_R0_cond v₁ v₂ v₃ hc1 hc2 hs hv2 hlo hhi hneq hha hv_nz1 hv_nz2 hv_nz3 hs_nz1 hs_nz2 hs_nz3 hs_nz4 hs_nz5)
  have hR1 := b1_step_ord_xt_staged hF₀ hF₁ hF₂ hF₃ hM1.2.2 hM3.2.2 hR0.2.2.2 _ _ _ _ _ (c1a_Bp_mid_R1_cond v₁ v₂ v₃ hc1 hc2 hs hv2 hlo hhi hneq hha hv_nz1 hv_nz2 hv_nz3 hs_nz1 hs_nz2 hs_nz3 hs_nz4 hs_nz5)
  have hR2 := b1_step_ord_xt_staged hF₀ hF₁ hF₂ hF₃ hM0.2.2 hR1.2.2.1 hR0.2.2.1 _ _ _ _ _ (c1a_Bp_mid_R2_cond v₁ v₂ v₃ hc1 hc2 hs hv2 hlo hhi hneq hha hv_nz1 hv_nz2 hv_nz3 hs_nz1 hs_nz2 hs_nz3 hs_nz4 hs_nz5)
  have hR3 := b1_step_ord_xt_staged hF₀ hF₁ hF₂ hF₃ hR2.2.1 hR1.2.1 hR0.2.1 _ _ _ _ _ (c1a_Bp_mid_R3_cond v₁ v₂ v₃ hc1 hc2 hs hv2 hlo hhi hneq hha hv_nz1 hv_nz2 hv_nz3 hs_nz1 hs_nz2 hs_nz3 hs_nz4 hs_nz5)
  refine finish_xt_chamber ⟨hM0.1, hM0.2.1⟩ ⟨hM1.1, hM1.2.1⟩ ⟨hM2.1, hM2.2.1⟩
    ⟨hM3.1, hM3.2.1⟩ ⟨hM4.1, hM4.2.1⟩ ⟨hM5.1, hM5.2.1⟩
    hL0.1 hL1.1 hL2.1 hL3.1 hR0.1 hR1.1 hR2.1 hR3.1 1 1 0 ?_
  simp only [leftPath, rightPath, step₁₂₃, step₁₂₄, step₁₃₄, step₂₃₄, onTriple, readTriple,
    Function.update_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Fin.isValue, Fin.reduceEq, ↓reduceIte]
  exact pgl2_of_ord_neK hL2.2.1 hR3.2.2.1 1 0 (by dsimp; omega)

set_option linter.unusedVariables false in
private theorem c1a_Bp_gt2_M0_cond {K : Type u} [Field K] [CharZero K]
    (v₁ v₂ v₃ : ℤ) {c₁ c₂ s : K}
    (hc1 : c₁ ≠ 0) (hc2 : c₂ ≠ 0) (hs : s ≠ 0)
    (hv2 : 0 ≤ v₂)
    (hlo : 2 * v₂ + 1 < v₁ - v₃)
    (hneq : v₁ ≠ v₂)
    (hha : 2 * v₁ - v₂ - v₃ + 1 ≠ 0)
    (hv_nz1 : (((2 : K) * (v₁ : K)) - (v₂ : K) - (v₃ : K) + (1 : K)) ≠ 0)
    (hv_nz2 : ((v₁ : K) - (v₂ : K)) ≠ 0)
    (hv_nz3 : ((v₁ : K) - (v₂ : K) - (v₃ : K)) ≠ 0)
    (hs_nz1 : (((36 : K) * s) + (19 : K)) ≠ 0)
    (hs_nz2 : (((76 : K) * (s * s) * (v₁ : K)) - ((76 : K) * (s * s) * (v₂ : K)) + ((162 : K) * s * (v₁ : K)) - ((81 : K) * s * (v₂ : K)) - ((81 : K) * s * (v₃ : K)) + ((81 : K) * s) + ((81 : K) * (v₁ : K)) - ((81 : K) * (v₂ : K)) - ((81 : K) * (v₃ : K))) ≠ 0)
    (hs_nz3 : (s + (1 : K)) ≠ 0)
    (hs_nz4 : (s - (2 : K)) ≠ 0)
    (hs_nz5 : (s - (3 : K)) ≠ 0) :
    XTCondQ (.XL) (-v₂ + v₃ - 1) ((v₁) * 1 + (-v₂)) ⟨4, 1, [((c₁) / (c₂))]⟩ ⟨4, 0, [(c₁) * ((((1 : K)) / (c₂)))]⟩ ∧
    XTCondQ (.XE (.TE 0)) (match (.XL : XTMode) with | .XL => (-v₂ + v₃ - 1) | .XR => (v₁) * 1 + (-v₂) | .XE _ => (-v₂ + v₃ - 1)) ((v₂) * 1 + (-v₂) + (-v₂ + v₃ - 1))
      (xtAddJ (.XL) ⟨4, 1, [((c₁) / (c₂))]⟩ ⟨4, 0, [(c₁) * ((((1 : K)) / (c₂)))]⟩) ⟨4, 0 + 1, [c₂ * ((((1 : K)) / (c₂))) * (((c₁) / (c₂)))]⟩ ∧
    JPDivOK (jpNeg (xtAddJ (.XE (.TE 0)) (xtAddJ (.XL) ⟨4, 1, [((c₁) / (c₂))]⟩ ⟨4, 0, [(c₁) * ((((1 : K)) / (c₂)))]⟩) ⟨4, 0 + 1, [c₂ * ((((1 : K)) / (c₂))) * (((c₁) / (c₂)))]⟩)) ⟨4, 1, [((c₁) / (c₂))]⟩ ⟨3, 0, [(-(2 : K))]⟩ ∧
    JPDivOK (jpMul ⟨3, 0, [(-(2 : K))]⟩ ⟨4, 1, [((c₁) / (c₂))]⟩) ⟨4, 0, [(((1 : K)) / (c₂))]⟩ ⟨2, 1, [(-(2 : K) * c₁)]⟩ := by
  try generalize h__d5 : (((76 : K) * (s * s) * (v₁ : K)) - ((76 : K) * (s * s) * (v₂ : K)) + ((162 : K) * s * (v₁ : K)) - ((81 : K) * s * (v₂ : K)) - ((81 : K) * s * (v₃ : K)) + ((81 : K) * s) + ((81 : K) * (v₁ : K)) - ((81 : K) * (v₂ : K)) - ((81 : K) * (v₃ : K))) = d__5 at *
  try generalize h__d1 : (((2 : K) * (v₁ : K)) - (v₂ : K) - (v₃ : K) + (1 : K)) = d__1 at *
  try generalize h__d3 : ((v₁ : K) - (v₂ : K) - (v₃ : K)) = d__3 at *
  try generalize h__d4 : (((36 : K) * s) + (19 : K)) = d__4 at *
  try generalize h__d2 : ((v₁ : K) - (v₂ : K)) = d__2 at *
  try generalize h__d6 : (s + (1 : K)) = d__6 at *
  try generalize h__d7 : (s - (2 : K)) = d__7 at *
  try generalize h__d8 : (s - (3 : K)) = d__8 at *
  refine ⟨(by b1_om), ⟨by b1_om, by b1_om, by b1_om, by b1_zto, by b1_nz_goal (div_ne_zero (mul_ne_zero ((by norm_num : (2 : K) ≠ 0)) hc1) (hc2))⟩,
    ⟨by b1_om, by b1_nz_goal (div_ne_zero (hc1) (hc2)), by b1_om, by b1_om, by b1_eq⟩,
    ⟨by b1_om, by b1_nz_goal (div_ne_zero ((by norm_num : (1 : K) ≠ 0)) (hc2)), by b1_om, by b1_om, by b1_eq⟩⟩

set_option linter.unusedVariables false in
private theorem c1a_Bp_gt2_M1_cond {K : Type u} [Field K] [CharZero K]
    (v₁ v₂ v₃ : ℤ) {c₁ c₂ s : K}
    (hc1 : c₁ ≠ 0) (hc2 : c₂ ≠ 0) (hs : s ≠ 0)
    (hv2 : 0 ≤ v₂)
    (hlo : 2 * v₂ + 1 < v₁ - v₃)
    (hneq : v₁ ≠ v₂)
    (hha : 2 * v₁ - v₂ - v₃ + 1 ≠ 0)
    (hv_nz1 : (((2 : K) * (v₁ : K)) - (v₂ : K) - (v₃ : K) + (1 : K)) ≠ 0)
    (hv_nz2 : ((v₁ : K) - (v₂ : K)) ≠ 0)
    (hv_nz3 : ((v₁ : K) - (v₂ : K) - (v₃ : K)) ≠ 0)
    (hs_nz1 : (((36 : K) * s) + (19 : K)) ≠ 0)
    (hs_nz2 : (((76 : K) * (s * s) * (v₁ : K)) - ((76 : K) * (s * s) * (v₂ : K)) + ((162 : K) * s * (v₁ : K)) - ((81 : K) * s * (v₂ : K)) - ((81 : K) * s * (v₃ : K)) + ((81 : K) * s) + ((81 : K) * (v₁ : K)) - ((81 : K) * (v₂ : K)) - ((81 : K) * (v₃ : K))) ≠ 0)
    (hs_nz3 : (s + (1 : K)) ≠ 0)
    (hs_nz4 : (s - (2 : K)) ≠ 0)
    (hs_nz5 : (s - (3 : K)) ≠ 0) :
    XTCondQ (.XL) (-v₂ + v₃ - 1) ((v₁) * 1 + (-v₂)) ⟨4, 1, [((c₁) / (c₂))]⟩ ⟨4, 0, [(c₁) * ((((2 : K)) / (c₂)))]⟩ ∧
    XTCondQ (.XE (.TE 0)) (match (.XL : XTMode) with | .XL => (-v₂ + v₃ - 1) | .XR => (v₁) * 1 + (-v₂) | .XE _ => (-v₂ + v₃ - 1)) ((v₂) * 1 + (-v₂) + (-v₂ + v₃ - 1))
      (xtAddJ (.XL) ⟨4, 1, [((c₁) / (c₂))]⟩ ⟨4, 0, [(c₁) * ((((2 : K)) / (c₂)))]⟩) ⟨4, 0 + 1, [c₂ * ((((2 : K)) / (c₂))) * (((c₁) / (c₂)))]⟩ ∧
    JPDivOK (jpNeg (xtAddJ (.XE (.TE 0)) (xtAddJ (.XL) ⟨4, 1, [((c₁) / (c₂))]⟩ ⟨4, 0, [(c₁) * ((((2 : K)) / (c₂)))]⟩) ⟨4, 0 + 1, [c₂ * ((((2 : K)) / (c₂))) * (((c₁) / (c₂)))]⟩)) ⟨4, 1, [((c₁) / (c₂))]⟩ ⟨4, 0, [(-(3 : K))]⟩ ∧
    JPDivOK (jpMul ⟨4, 0, [(-(3 : K))]⟩ ⟨4, 1, [((c₁) / (c₂))]⟩) ⟨4, 0, [(((2 : K)) / (c₂))]⟩ ⟨4, 1, [(((-(3 : K) * c₁)) / ((2 : K)))]⟩ := by
  try generalize h__d5 : (((76 : K) * (s * s) * (v₁ : K)) - ((76 : K) * (s * s) * (v₂ : K)) + ((162 : K) * s * (v₁ : K)) - ((81 : K) * s * (v₂ : K)) - ((81 : K) * s * (v₃ : K)) + ((81 : K) * s) + ((81 : K) * (v₁ : K)) - ((81 : K) * (v₂ : K)) - ((81 : K) * (v₃ : K))) = d__5 at *
  try generalize h__d1 : (((2 : K) * (v₁ : K)) - (v₂ : K) - (v₃ : K) + (1 : K)) = d__1 at *
  try generalize h__d3 : ((v₁ : K) - (v₂ : K) - (v₃ : K)) = d__3 at *
  try generalize h__d4 : (((36 : K) * s) + (19 : K)) = d__4 at *
  try generalize h__d2 : ((v₁ : K) - (v₂ : K)) = d__2 at *
  try generalize h__d6 : (s + (1 : K)) = d__6 at *
  try generalize h__d7 : (s - (2 : K)) = d__7 at *
  try generalize h__d8 : (s - (3 : K)) = d__8 at *
  refine ⟨(by b1_om), ⟨by b1_om, by b1_om, by b1_om, by b1_zto, by b1_nz_goal (div_ne_zero (mul_ne_zero ((by norm_num : (3 : K) ≠ 0)) hc1) (hc2))⟩,
    ⟨by b1_om, by b1_nz_goal (div_ne_zero (hc1) (hc2)), by b1_om, by b1_om, by b1_eq⟩,
    ⟨by b1_om, by b1_nz_goal (div_ne_zero ((by norm_num : (2 : K) ≠ 0)) (hc2)), by b1_om, by b1_om, by b1_eq⟩⟩

set_option linter.unusedVariables false in
private theorem c1a_Bp_gt2_M2_cond {K : Type u} [Field K] [CharZero K]
    (v₁ v₂ v₃ : ℤ) {c₁ c₂ s : K}
    (hc1 : c₁ ≠ 0) (hc2 : c₂ ≠ 0) (hs : s ≠ 0)
    (hv2 : 0 ≤ v₂)
    (hlo : 2 * v₂ + 1 < v₁ - v₃)
    (hneq : v₁ ≠ v₂)
    (hha : 2 * v₁ - v₂ - v₃ + 1 ≠ 0)
    (hv_nz1 : (((2 : K) * (v₁ : K)) - (v₂ : K) - (v₃ : K) + (1 : K)) ≠ 0)
    (hv_nz2 : ((v₁ : K) - (v₂ : K)) ≠ 0)
    (hv_nz3 : ((v₁ : K) - (v₂ : K) - (v₃ : K)) ≠ 0)
    (hs_nz1 : (((36 : K) * s) + (19 : K)) ≠ 0)
    (hs_nz2 : (((76 : K) * (s * s) * (v₁ : K)) - ((76 : K) * (s * s) * (v₂ : K)) + ((162 : K) * s * (v₁ : K)) - ((81 : K) * s * (v₂ : K)) - ((81 : K) * s * (v₃ : K)) + ((81 : K) * s) + ((81 : K) * (v₁ : K)) - ((81 : K) * (v₂ : K)) - ((81 : K) * (v₃ : K))) ≠ 0)
    (hs_nz3 : (s + (1 : K)) ≠ 0)
    (hs_nz4 : (s - (2 : K)) ≠ 0)
    (hs_nz5 : (s - (3 : K)) ≠ 0) :
    XTCondQ (.XL) (-v₂ + v₃ - 1) ((v₁) * 1 + (-v₂)) ⟨4, 1, [((((2 : K) * c₁)) / (c₂))]⟩ ⟨4, 0, [(c₁) * ((((1 : K)) / (c₂)))]⟩ ∧
    XTCondQ (.XE (.TE 0)) (match (.XL : XTMode) with | .XL => (-v₂ + v₃ - 1) | .XR => (v₁) * 1 + (-v₂) | .XE _ => (-v₂ + v₃ - 1)) ((v₂) * 1 + (-v₂) + (-v₂ + v₃ - 1))
      (xtAddJ (.XL) ⟨4, 1, [((((2 : K) * c₁)) / (c₂))]⟩ ⟨4, 0, [(c₁) * ((((1 : K)) / (c₂)))]⟩) ⟨4, 0 + 1, [c₂ * ((((1 : K)) / (c₂))) * (((((2 : K) * c₁)) / (c₂)))]⟩ ∧
    JPDivOK (jpNeg (xtAddJ (.XE (.TE 0)) (xtAddJ (.XL) ⟨4, 1, [((((2 : K) * c₁)) / (c₂))]⟩ ⟨4, 0, [(c₁) * ((((1 : K)) / (c₂)))]⟩) ⟨4, 0 + 1, [c₂ * ((((1 : K)) / (c₂))) * (((((2 : K) * c₁)) / (c₂)))]⟩)) ⟨4, 1, [((((2 : K) * c₁)) / (c₂))]⟩ ⟨4, 0, [(-(2 : K))]⟩ ∧
    JPDivOK (jpMul ⟨4, 0, [(-(2 : K))]⟩ ⟨4, 1, [((((2 : K) * c₁)) / (c₂))]⟩) ⟨4, 0, [(((1 : K)) / (c₂))]⟩ ⟨4, 1, [(-(4 : K) * c₁)]⟩ := by
  try generalize h__d5 : (((76 : K) * (s * s) * (v₁ : K)) - ((76 : K) * (s * s) * (v₂ : K)) + ((162 : K) * s * (v₁ : K)) - ((81 : K) * s * (v₂ : K)) - ((81 : K) * s * (v₃ : K)) + ((81 : K) * s) + ((81 : K) * (v₁ : K)) - ((81 : K) * (v₂ : K)) - ((81 : K) * (v₃ : K))) = d__5 at *
  try generalize h__d1 : (((2 : K) * (v₁ : K)) - (v₂ : K) - (v₃ : K) + (1 : K)) = d__1 at *
  try generalize h__d3 : ((v₁ : K) - (v₂ : K) - (v₃ : K)) = d__3 at *
  try generalize h__d4 : (((36 : K) * s) + (19 : K)) = d__4 at *
  try generalize h__d2 : ((v₁ : K) - (v₂ : K)) = d__2 at *
  try generalize h__d6 : (s + (1 : K)) = d__6 at *
  try generalize h__d7 : (s - (2 : K)) = d__7 at *
  try generalize h__d8 : (s - (3 : K)) = d__8 at *
  refine ⟨(by b1_om), ⟨by b1_om, by b1_om, by b1_om, by b1_zto, by b1_nz_goal (div_ne_zero (mul_ne_zero ((by norm_num : (4 : K) ≠ 0)) hc1) (hc2))⟩,
    ⟨by b1_om, by b1_nz_goal (div_ne_zero ((by have h_fac : ((2 : K) * c₁) = (2 : K) * c₁ := (by ring); rw [h_fac]; exact mul_ne_zero ((by norm_num : (2 : K) ≠ 0)) hc1 : ((2 : K) * c₁) ≠ 0)) (hc2)), by b1_om, by b1_om, by b1_eq⟩,
    ⟨by b1_om, by b1_nz_goal (div_ne_zero ((by norm_num : (1 : K) ≠ 0)) (hc2)), by b1_om, by b1_om, by b1_eq⟩⟩

set_option linter.unusedVariables false in
private theorem c1a_Bp_gt2_M3_cond {K : Type u} [Field K] [CharZero K]
    (v₁ v₂ v₃ : ℤ) {c₁ c₂ s : K}
    (hc1 : c₁ ≠ 0) (hc2 : c₂ ≠ 0) (hs : s ≠ 0)
    (hv2 : 0 ≤ v₂)
    (hlo : 2 * v₂ + 1 < v₁ - v₃)
    (hneq : v₁ ≠ v₂)
    (hha : 2 * v₁ - v₂ - v₃ + 1 ≠ 0)
    (hv_nz1 : (((2 : K) * (v₁ : K)) - (v₂ : K) - (v₃ : K) + (1 : K)) ≠ 0)
    (hv_nz2 : ((v₁ : K) - (v₂ : K)) ≠ 0)
    (hv_nz3 : ((v₁ : K) - (v₂ : K) - (v₃ : K)) ≠ 0)
    (hs_nz1 : (((36 : K) * s) + (19 : K)) ≠ 0)
    (hs_nz2 : (((76 : K) * (s * s) * (v₁ : K)) - ((76 : K) * (s * s) * (v₂ : K)) + ((162 : K) * s * (v₁ : K)) - ((81 : K) * s * (v₂ : K)) - ((81 : K) * s * (v₃ : K)) + ((81 : K) * s) + ((81 : K) * (v₁ : K)) - ((81 : K) * (v₂ : K)) - ((81 : K) * (v₃ : K))) ≠ 0)
    (hs_nz3 : (s + (1 : K)) ≠ 0)
    (hs_nz4 : (s - (2 : K)) ≠ 0)
    (hs_nz5 : (s - (3 : K)) ≠ 0) :
    XTCondQ (.XL) (-v₂ + v₃ - 1) ((v₁) * 1 + (-v₂)) ⟨4, 1, [((c₁) / (c₂))]⟩ ⟨4, 0, [(c₁) * ((((3 : K)) / (c₂)))]⟩ ∧
    XTCondQ (.XE (.TE 0)) (match (.XL : XTMode) with | .XL => (-v₂ + v₃ - 1) | .XR => (v₁) * 1 + (-v₂) | .XE _ => (-v₂ + v₃ - 1)) ((v₂) * 1 + (-v₂) + (-v₂ + v₃ - 1))
      (xtAddJ (.XL) ⟨4, 1, [((c₁) / (c₂))]⟩ ⟨4, 0, [(c₁) * ((((3 : K)) / (c₂)))]⟩) ⟨4, 0 + 1, [c₂ * ((((3 : K)) / (c₂))) * (((c₁) / (c₂)))]⟩ ∧
    JPDivOK (jpNeg (xtAddJ (.XE (.TE 0)) (xtAddJ (.XL) ⟨4, 1, [((c₁) / (c₂))]⟩ ⟨4, 0, [(c₁) * ((((3 : K)) / (c₂)))]⟩) ⟨4, 0 + 1, [c₂ * ((((3 : K)) / (c₂))) * (((c₁) / (c₂)))]⟩)) ⟨4, 1, [((c₁) / (c₂))]⟩ ⟨4, 0, [(-(4 : K))]⟩ ∧
    JPDivOK (jpMul ⟨4, 0, [(-(4 : K))]⟩ ⟨4, 1, [((c₁) / (c₂))]⟩) ⟨4, 0, [(((3 : K)) / (c₂))]⟩ ⟨4, 1, [(((-(4 : K) * c₁)) / ((3 : K)))]⟩ := by
  try generalize h__d5 : (((76 : K) * (s * s) * (v₁ : K)) - ((76 : K) * (s * s) * (v₂ : K)) + ((162 : K) * s * (v₁ : K)) - ((81 : K) * s * (v₂ : K)) - ((81 : K) * s * (v₃ : K)) + ((81 : K) * s) + ((81 : K) * (v₁ : K)) - ((81 : K) * (v₂ : K)) - ((81 : K) * (v₃ : K))) = d__5 at *
  try generalize h__d1 : (((2 : K) * (v₁ : K)) - (v₂ : K) - (v₃ : K) + (1 : K)) = d__1 at *
  try generalize h__d3 : ((v₁ : K) - (v₂ : K) - (v₃ : K)) = d__3 at *
  try generalize h__d4 : (((36 : K) * s) + (19 : K)) = d__4 at *
  try generalize h__d2 : ((v₁ : K) - (v₂ : K)) = d__2 at *
  try generalize h__d6 : (s + (1 : K)) = d__6 at *
  try generalize h__d7 : (s - (2 : K)) = d__7 at *
  try generalize h__d8 : (s - (3 : K)) = d__8 at *
  refine ⟨(by b1_om), ⟨by b1_om, by b1_om, by b1_om, by b1_zto, by b1_nz_goal (div_ne_zero (mul_ne_zero ((by norm_num : (4 : K) ≠ 0)) hc1) (hc2))⟩,
    ⟨by b1_om, by b1_nz_goal (div_ne_zero (hc1) (hc2)), by b1_om, by b1_om, by b1_eq⟩,
    ⟨by b1_om, by b1_nz_goal (div_ne_zero ((by norm_num : (3 : K) ≠ 0)) (hc2)), by b1_om, by b1_om, by b1_eq⟩⟩

set_option linter.unusedVariables false in
private theorem c1a_Bp_gt2_M4_cond {K : Type u} [Field K] [CharZero K]
    (v₁ v₂ v₃ : ℤ) {c₁ c₂ s : K}
    (hc1 : c₁ ≠ 0) (hc2 : c₂ ≠ 0) (hs : s ≠ 0)
    (hv2 : 0 ≤ v₂)
    (hlo : 2 * v₂ + 1 < v₁ - v₃)
    (hneq : v₁ ≠ v₂)
    (hha : 2 * v₁ - v₂ - v₃ + 1 ≠ 0)
    (hv_nz1 : (((2 : K) * (v₁ : K)) - (v₂ : K) - (v₃ : K) + (1 : K)) ≠ 0)
    (hv_nz2 : ((v₁ : K) - (v₂ : K)) ≠ 0)
    (hv_nz3 : ((v₁ : K) - (v₂ : K) - (v₃ : K)) ≠ 0)
    (hs_nz1 : (((36 : K) * s) + (19 : K)) ≠ 0)
    (hs_nz2 : (((76 : K) * (s * s) * (v₁ : K)) - ((76 : K) * (s * s) * (v₂ : K)) + ((162 : K) * s * (v₁ : K)) - ((81 : K) * s * (v₂ : K)) - ((81 : K) * s * (v₃ : K)) + ((81 : K) * s) + ((81 : K) * (v₁ : K)) - ((81 : K) * (v₂ : K)) - ((81 : K) * (v₃ : K))) ≠ 0)
    (hs_nz3 : (s + (1 : K)) ≠ 0)
    (hs_nz4 : (s - (2 : K)) ≠ 0)
    (hs_nz5 : (s - (3 : K)) ≠ 0) :
    XTCondQ (.XL) (-v₂ + v₃ - 1) ((v₁) * 1 + (-v₂)) ⟨4, 1, [((((3 : K) * c₁)) / (c₂))]⟩ ⟨4, 0, [(c₁) * ((((1 : K)) / (c₂)))]⟩ ∧
    XTCondQ (.XE (.TE 0)) (match (.XL : XTMode) with | .XL => (-v₂ + v₃ - 1) | .XR => (v₁) * 1 + (-v₂) | .XE _ => (-v₂ + v₃ - 1)) ((v₂) * 1 + (-v₂) + (-v₂ + v₃ - 1))
      (xtAddJ (.XL) ⟨4, 1, [((((3 : K) * c₁)) / (c₂))]⟩ ⟨4, 0, [(c₁) * ((((1 : K)) / (c₂)))]⟩) ⟨4, 0 + 1, [c₂ * ((((1 : K)) / (c₂))) * (((((3 : K) * c₁)) / (c₂)))]⟩ ∧
    JPDivOK (jpNeg (xtAddJ (.XE (.TE 0)) (xtAddJ (.XL) ⟨4, 1, [((((3 : K) * c₁)) / (c₂))]⟩ ⟨4, 0, [(c₁) * ((((1 : K)) / (c₂)))]⟩) ⟨4, 0 + 1, [c₂ * ((((1 : K)) / (c₂))) * (((((3 : K) * c₁)) / (c₂)))]⟩)) ⟨4, 1, [((((3 : K) * c₁)) / (c₂))]⟩ ⟨4, 0, [(-(2 : K))]⟩ ∧
    JPDivOK (jpMul ⟨4, 0, [(-(2 : K))]⟩ ⟨4, 1, [((((3 : K) * c₁)) / (c₂))]⟩) ⟨4, 0, [(((1 : K)) / (c₂))]⟩ ⟨4, 1, [(-(6 : K) * c₁)]⟩ := by
  try generalize h__d5 : (((76 : K) * (s * s) * (v₁ : K)) - ((76 : K) * (s * s) * (v₂ : K)) + ((162 : K) * s * (v₁ : K)) - ((81 : K) * s * (v₂ : K)) - ((81 : K) * s * (v₃ : K)) + ((81 : K) * s) + ((81 : K) * (v₁ : K)) - ((81 : K) * (v₂ : K)) - ((81 : K) * (v₃ : K))) = d__5 at *
  try generalize h__d1 : (((2 : K) * (v₁ : K)) - (v₂ : K) - (v₃ : K) + (1 : K)) = d__1 at *
  try generalize h__d3 : ((v₁ : K) - (v₂ : K) - (v₃ : K)) = d__3 at *
  try generalize h__d4 : (((36 : K) * s) + (19 : K)) = d__4 at *
  try generalize h__d2 : ((v₁ : K) - (v₂ : K)) = d__2 at *
  try generalize h__d6 : (s + (1 : K)) = d__6 at *
  try generalize h__d7 : (s - (2 : K)) = d__7 at *
  try generalize h__d8 : (s - (3 : K)) = d__8 at *
  refine ⟨(by b1_om), ⟨by b1_om, by b1_om, by b1_om, by b1_zto, by b1_nz_goal (div_ne_zero (mul_ne_zero ((by norm_num : (6 : K) ≠ 0)) hc1) (hc2))⟩,
    ⟨by b1_om, by b1_nz_goal (div_ne_zero ((by have h_fac : ((3 : K) * c₁) = (3 : K) * c₁ := (by ring); rw [h_fac]; exact mul_ne_zero ((by norm_num : (3 : K) ≠ 0)) hc1 : ((3 : K) * c₁) ≠ 0)) (hc2)), by b1_om, by b1_om, by b1_eq⟩,
    ⟨by b1_om, by b1_nz_goal (div_ne_zero ((by norm_num : (1 : K) ≠ 0)) (hc2)), by b1_om, by b1_om, by b1_eq⟩⟩

set_option linter.unusedVariables false in
private theorem c1a_Bp_gt2_M5_cond {K : Type u} [Field K] [CharZero K]
    (v₁ v₂ v₃ : ℤ) {c₁ c₂ s : K}
    (hc1 : c₁ ≠ 0) (hc2 : c₂ ≠ 0) (hs : s ≠ 0)
    (hv2 : 0 ≤ v₂)
    (hlo : 2 * v₂ + 1 < v₁ - v₃)
    (hneq : v₁ ≠ v₂)
    (hha : 2 * v₁ - v₂ - v₃ + 1 ≠ 0)
    (hv_nz1 : (((2 : K) * (v₁ : K)) - (v₂ : K) - (v₃ : K) + (1 : K)) ≠ 0)
    (hv_nz2 : ((v₁ : K) - (v₂ : K)) ≠ 0)
    (hv_nz3 : ((v₁ : K) - (v₂ : K) - (v₃ : K)) ≠ 0)
    (hs_nz1 : (((36 : K) * s) + (19 : K)) ≠ 0)
    (hs_nz2 : (((76 : K) * (s * s) * (v₁ : K)) - ((76 : K) * (s * s) * (v₂ : K)) + ((162 : K) * s * (v₁ : K)) - ((81 : K) * s * (v₂ : K)) - ((81 : K) * s * (v₃ : K)) + ((81 : K) * s) + ((81 : K) * (v₁ : K)) - ((81 : K) * (v₂ : K)) - ((81 : K) * (v₃ : K))) ≠ 0)
    (hs_nz3 : (s + (1 : K)) ≠ 0)
    (hs_nz4 : (s - (2 : K)) ≠ 0)
    (hs_nz5 : (s - (3 : K)) ≠ 0) :
    XTCondQ (.XL) (-v₂ + v₃ - 1) ((v₁) * 1 + (-v₂)) ⟨4, 1, [((((3 : K) * c₁)) / (c₂))]⟩ ⟨4, 0, [(c₁) * (((s) / (c₂)))]⟩ ∧
    XTCondQ (.XE (.TE 0)) (match (.XL : XTMode) with | .XL => (-v₂ + v₃ - 1) | .XR => (v₁) * 1 + (-v₂) | .XE _ => (-v₂ + v₃ - 1)) ((v₂) * 1 + (-v₂) + (-v₂ + v₃ - 1))
      (xtAddJ (.XL) ⟨4, 1, [((((3 : K) * c₁)) / (c₂))]⟩ ⟨4, 0, [(c₁) * (((s) / (c₂)))]⟩) ⟨4, 0 + 1, [c₂ * (((s) / (c₂))) * (((((3 : K) * c₁)) / (c₂)))]⟩ ∧
    JPDivOK (jpNeg (xtAddJ (.XE (.TE 0)) (xtAddJ (.XL) ⟨4, 1, [((((3 : K) * c₁)) / (c₂))]⟩ ⟨4, 0, [(c₁) * (((s) / (c₂)))]⟩) ⟨4, 0 + 1, [c₂ * (((s) / (c₂))) * (((((3 : K) * c₁)) / (c₂)))]⟩)) ⟨4, 1, [((((3 : K) * c₁)) / (c₂))]⟩ ⟨4, 0, [(-s - (1 : K))]⟩ ∧
    JPDivOK (jpMul ⟨4, 0, [(-s - (1 : K))]⟩ ⟨4, 1, [((((3 : K) * c₁)) / (c₂))]⟩) ⟨4, 0, [((s) / (c₂))]⟩ ⟨4, 1, [(((-(3 : K) * c₁ * s - (3 : K) * c₁)) / (s))]⟩ := by
  try generalize h__d5 : (((76 : K) * (s * s) * (v₁ : K)) - ((76 : K) * (s * s) * (v₂ : K)) + ((162 : K) * s * (v₁ : K)) - ((81 : K) * s * (v₂ : K)) - ((81 : K) * s * (v₃ : K)) + ((81 : K) * s) + ((81 : K) * (v₁ : K)) - ((81 : K) * (v₂ : K)) - ((81 : K) * (v₃ : K))) = d__5 at *
  try generalize h__d1 : (((2 : K) * (v₁ : K)) - (v₂ : K) - (v₃ : K) + (1 : K)) = d__1 at *
  try generalize h__d3 : ((v₁ : K) - (v₂ : K) - (v₃ : K)) = d__3 at *
  try generalize h__d4 : (((36 : K) * s) + (19 : K)) = d__4 at *
  try generalize h__d2 : ((v₁ : K) - (v₂ : K)) = d__2 at *
  try generalize h__d6 : (s + (1 : K)) = d__6 at *
  try generalize h__d7 : (s - (2 : K)) = d__7 at *
  try generalize h__d8 : (s - (3 : K)) = d__8 at *
  refine ⟨(by b1_om), ⟨by b1_om, by b1_om, by b1_om, by b1_zto, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (3 : K) ≠ 0)) hc1) hs_nz3) (hc2))⟩,
    ⟨by b1_om, by b1_nz_goal (div_ne_zero ((by have h_fac : ((3 : K) * c₁) = (3 : K) * c₁ := (by ring); rw [h_fac]; exact mul_ne_zero ((by norm_num : (3 : K) ≠ 0)) hc1 : ((3 : K) * c₁) ≠ 0)) (hc2)), by b1_om, by b1_om, by b1_eq⟩,
    ⟨by b1_om, by b1_nz_goal (div_ne_zero (hs) (hc2)), by b1_om, by b1_om, by b1_eq⟩⟩

set_option linter.unusedVariables false in
set_option maxHeartbeats 2400000 in
private theorem c1a_Bp_gt2_L0_cond {K : Type u} [Field K] [CharZero K]
    (v₁ v₂ v₃ : ℤ) {c₁ c₂ s : K}
    (hc1 : c₁ ≠ 0) (hc2 : c₂ ≠ 0) (hs : s ≠ 0)
    (hv2 : 0 ≤ v₂)
    (hlo : 2 * v₂ + 1 < v₁ - v₃)
    (hneq : v₁ ≠ v₂)
    (hha : 2 * v₁ - v₂ - v₃ + 1 ≠ 0)
    (hv_nz1 : (((2 : K) * (v₁ : K)) - (v₂ : K) - (v₃ : K) + (1 : K)) ≠ 0)
    (hv_nz2 : ((v₁ : K) - (v₂ : K)) ≠ 0)
    (hv_nz3 : ((v₁ : K) - (v₂ : K) - (v₃ : K)) ≠ 0)
    (hs_nz1 : (((36 : K) * s) + (19 : K)) ≠ 0)
    (hs_nz2 : (((76 : K) * (s * s) * (v₁ : K)) - ((76 : K) * (s * s) * (v₂ : K)) + ((162 : K) * s * (v₁ : K)) - ((81 : K) * s * (v₂ : K)) - ((81 : K) * s * (v₃ : K)) + ((81 : K) * s) + ((81 : K) * (v₁ : K)) - ((81 : K) * (v₂ : K)) - ((81 : K) * (v₃ : K))) ≠ 0)
    (hs_nz3 : (s + (1 : K)) ≠ 0)
    (hs_nz4 : (s - (2 : K)) ≠ 0)
    (hs_nz5 : (s - (3 : K)) ≠ 0) :
    B1StepStgCond ⟨.XE (.TL), .XR, .XE (.TL), .XL, .XL, .XE (.TR), .XL, .XE (.TE 0), .XR, .XL, .XL, .XL, .XE (.TE 0), .XL, .XL, .XL⟩ (v₁) (v₂) (v₃) (c₁) c₂
      ⟨(-v₃), 0, (-v₂), (-v₂ + v₃ - 1)⟩ ⟨(-v₃), 0, (-v₂), (-v₂ + v₃ - 1)⟩ ⟨(-v₃), 0, (-v₂), (-v₂ + v₃ - 1)⟩
      ⟨⟨3, 0, [(-(2 : K))]⟩, ⟨2, 1, [(-(2 : K) * c₁)]⟩, ⟨4, 0, [(((1 : K)) / (c₂))]⟩, ⟨4, 1, [((c₁) / (c₂))]⟩⟩
      ⟨⟨4, 0, [(-(3 : K))]⟩, ⟨4, 1, [(((-(3 : K) * c₁)) / ((2 : K)))]⟩, ⟨4, 0, [(((2 : K)) / (c₂))]⟩, ⟨4, 1, [((c₁) / (c₂))]⟩⟩
      ⟨⟨4, 0, [(-(2 : K))]⟩, ⟨4, 1, [(-(4 : K) * c₁)]⟩, ⟨4, 0, [(((1 : K)) / (c₂))]⟩, ⟨4, 1, [((((2 : K) * c₁)) / (c₂))]⟩⟩
      ⟨(-v₃), (v₁ - v₃ + 1), (-v₂), (v₁ - v₂)⟩ ⟨(-v₃), (v₁ + v₂ - v₃ + 2), (-2 * v₂ - 1), (v₁ - v₂)⟩ ⟨(-v₁ - 1), (-v₁ + v₃ - 1), (-v₁ - v₂ + v₃ - 1), (-v₁ - v₂ + 2 * v₃ - 2)⟩
      ⟨⟨2, 1, [(((-(2 : K) * c₁)) / (c₂))]⟩,
       ⟨2, 1, [(((-(3 : K) * c₁)) / (c₂))]⟩,
       ⟨2, 1, [(((-(4 : K) * c₁)) / (c₂))]⟩,
       ⟨2, 0, [(6 : K)]⟩,
       ⟨2, 0, [(((-(2 : K))) / (c₂)), ((((16 : K) * c₁)) / (c₂))]⟩,
       ⟨2, 1, [(((-(8 : K) * c₁)) / (c₂ * c₂))]⟩,
       ⟨2, 1, [((c₁) / (c₂ * c₂)), (((-(8 : K) * c₁ * c₁)) / (c₂ * c₂))]⟩,
       ⟨2, 2, [((((2 : K) * c₁ * c₁)) / (c₂ * c₂))]⟩,
       ⟨2, 1, [(((-(12 : K) * c₁)) / (c₂))]⟩,
       ⟨2, 3, [(((-(4 : K) * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂))]⟩,
       ⟨2, 3, [((((12 : K) * c₁ * c₁ * c₁)) / (c₂ * c₂))]⟩,
       ⟨2, 2, [(((-(24 : K) * c₁ * c₁)) / (c₂))]⟩,
       ⟨2, 2, [(((-(3 : K) * c₁ * c₁)) / (c₂)), (((-(24 : K) * c₁ * c₁ * c₁)) / (c₂))]⟩,
       ⟨2, 3, [(((-(24 : K) * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂))]⟩,
       ⟨2, 1, [((6 : K) * c₁)]⟩,
       ⟨2, 1, [(((-(2 : K) * c₁)) / (c₂))]⟩,
       ⟨2, -1, [(((-c₂ * c₂)) / ((8 : K) * c₁)), (-c₂ * c₂)]⟩,
       ⟨2, 1, [((2 : K) * c₁)]⟩,
       ⟨2, 0, [(1 : K), (-(8 : K) * c₁)]⟩,
       ⟨2, 0, [(1 : K), ((8 : K) * c₁)]⟩,
       ⟨2, 0, [(1 : K), (-(8 : K) * c₁)]⟩,
       ⟨2, 0, [c₁, (-(8 : K) * (v₁ : K) * c₁ * c₁)]⟩,
       ⟨2, 0, [c₂, (-(8 : K) * (v₂ : K) * c₁ * c₂)]⟩,
       ⟨2, 0, [(1 : K), (-(8 : K) * (v₃ : K) * c₁)]⟩,
       ⟨2, 0, [c₁, ((8 : K) * (v₁ : K) * c₁ * c₁)]⟩,
       ⟨2, 0, [c₂, ((8 : K) * (v₂ : K) * c₁ * c₂)]⟩,
       ⟨1, 0, [(1 : K)]⟩,
       ⟨1, 0, [c₁]⟩,
       ⟨2, 0, [c₂, (-(8 : K) * (v₂ : K) * c₁ * c₂)]⟩,
       ⟨2, 0, [(1 : K), (-(8 : K) * (v₃ : K) * c₁)]⟩,
       ⟨2, 0, [(((-(2 : K) * c₁)) / (c₂)), ((((16 : K) * (v₁ : K) * c₁ * c₁ + (16 : K) * c₁ * c₁)) / (c₂))]⟩,
       ⟨2, 0, [(4 : K), ((16 : K) * (v₂ : K) * c₁ - (48 : K) * (v₃ : K) * c₁ + (16 : K) * c₁)]⟩,
       ⟨2, 1, [((((8 : K) * c₁)) / (c₂)), ((((32 : K) * (v₂ : K) * c₁ * c₁ - (96 : K) * (v₃ : K) * c₁ * c₁ + (32 : K) * c₁ * c₁)) / (c₂))]⟩,
       ⟨2, 1, [(((-(8 : K) * c₁ * c₁)) / (c₂ * c₂)), (((-(64 : K) * (v₁ : K) * c₁ * c₁ * c₁)) / (c₂ * c₂))]⟩,
       ⟨2, 1, [(((-(8 : K) * c₁)) / (c₂)), (((-(64 : K) * (v₂ : K) * c₁ * c₁)) / (c₂))]⟩,
       ⟨2, 2, [((((2 : K) * c₁ * c₁)) / (c₂ * c₂)), (((-(16 : K) * (v₃ : K) * c₁ * c₁ * c₁)) / (c₂ * c₂))]⟩,
       ⟨2, 3, [((((2 : K) * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂)), (((-(16 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (16 : K) * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂))]⟩,
       ⟨1, 2, [((((2 : K) * c₁ * c₁)) / (c₂ * c₂))]⟩,
       ⟨2, 4, [((((16 : K) * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂ * c₂)), (((-(128 : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨2, 4, [((((32 : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂ * c₂ * c₂)), ((((256 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (256 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨2, 4, [((((160 : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂ * c₂ * c₂)), ((((768 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (512 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (2560 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨2, 5, [(((-(32 : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂ * c₂ * c₂)), ((((256 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨2, 4, [((((32 : K) * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂ * c₂)), ((((256 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (256 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨2, 4, [((((32 : K) * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂ * c₂)), ((((256 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (256 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨2, 0, [(-(5 : K)), ((16 : K) * (v₁ : K) * c₁ - (16 : K) * (v₂ : K) * c₁ + (40 : K) * (v₃ : K) * c₁)]⟩,
       ⟨2, 1, [(1 : K), (-(8 : K) * (v₁ : K) * c₁ + (8 : K) * (v₃ : K) * c₁ - (8 : K) * c₁)]⟩,
       ⟨2, 0, [(((-c₂)) / (c₁)), ((8 : K) * (v₁ : K) * c₂ - (8 : K) * (v₂ : K) * c₂)]⟩,
       ⟨2, 0, [(((-(1 : K))) / ((5 : K))), (((-(16 : K) * (v₁ : K) * c₁ + (16 : K) * (v₂ : K) * c₁ - (40 : K) * (v₃ : K) * c₁)) / ((25 : K)))]⟩,
       ⟨2, -1, [(1 : K), ((8 : K) * (v₁ : K) * c₁ - (8 : K) * (v₃ : K) * c₁ + (8 : K) * c₁)]⟩,
       ⟨2, 0, [(((-c₁)) / (c₂)), (((-(8 : K) * (v₁ : K) * c₁ * c₁ + (8 : K) * (v₂ : K) * c₁ * c₁)) / (c₂))]⟩,
       ⟨⟨2, 0, [(((-(6 : K))) / ((5 : K))), (((-(96 : K) * (v₁ : K) * c₁ + (96 : K) * (v₂ : K) * c₁ - (240 : K) * (v₃ : K) * c₁)) / ((25 : K)))]⟩, ⟨2, 0, [((6 : K) * c₁), ((48 : K) * (v₁ : K) * c₁ * c₁ - (48 : K) * (v₃ : K) * c₁ * c₁ + (48 : K) * c₁ * c₁)]⟩, ⟨2, 0, [(((2 : K)) / ((5 : K) * c₂)), ((((32 : K) * (v₁ : K) * c₁ - (32 : K) * (v₂ : K) * c₁ + (80 : K) * (v₃ : K) * c₁ - (80 : K) * c₁)) / ((25 : K) * c₂))]⟩, ⟨2, 0, [(((-(2 : K) * c₁)) / (c₂)), (((-(16 : K) * (v₁ : K) * c₁ * c₁ + (16 : K) * (v₃ : K) * c₁ * c₁ - (16 : K) * c₁ * c₁)) / (c₂))]⟩⟩,
       ⟨⟨2, 0, [(-(5 : K)), ((16 : K) * (v₁ : K) * c₁ - (16 : K) * (v₂ : K) * c₁ + (40 : K) * (v₃ : K) * c₁)]⟩, ⟨2, -1, [(((-(5 : K) * c₂)) / ((8 : K))), (-(3 : K) * (v₁ : K) * c₁ * c₂ + (3 : K) * (v₂ : K) * c₁ * c₂ + (5 : K) * (v₃ : K) * c₁ * c₂ - (5 : K) * c₁ * c₂)]⟩, ⟨2, 1, [(((-(8 : K) * c₁)) / (c₂ * c₂))]⟩, ⟨2, 0, [(((-c₁)) / (c₂)), (((-(8 : K) * (v₁ : K) * c₁ * c₁ + (8 : K) * (v₂ : K) * c₁ * c₁)) / (c₂))]⟩⟩,
       ⟨⟨1, 1, [(1 : K)]⟩, ⟨1, 2, [((2 : K) * c₁)]⟩, ⟨1, 1, [(((-(1 : K))) / (c₂))]⟩, ⟨1, 2, [(((-(2 : K) * c₁)) / (c₂))]⟩⟩⟩ := by
  dsimp (config := { zeta := true, beta := true, iota := true, proj := true }) only [B1StepStgCond]
  try generalize h__d5 : (((76 : K) * (s * s) * (v₁ : K)) - ((76 : K) * (s * s) * (v₂ : K)) + ((162 : K) * s * (v₁ : K)) - ((81 : K) * s * (v₂ : K)) - ((81 : K) * s * (v₃ : K)) + ((81 : K) * s) + ((81 : K) * (v₁ : K)) - ((81 : K) * (v₂ : K)) - ((81 : K) * (v₃ : K))) = d__5 at *
  try generalize h__d1 : (((2 : K) * (v₁ : K)) - (v₂ : K) - (v₃ : K) + (1 : K)) = d__1 at *
  try generalize h__d3 : ((v₁ : K) - (v₂ : K) - (v₃ : K)) = d__3 at *
  try generalize h__d4 : (((36 : K) * s) + (19 : K)) = d__4 at *
  try generalize h__d2 : ((v₁ : K) - (v₂ : K)) = d__2 at *
  try generalize h__d6 : (s + (1 : K)) = d__6 at *
  try generalize h__d7 : (s - (2 : K)) = d__7 at *
  try generalize h__d8 : (s - (3 : K)) = d__8 at *
  refine ⟨⟨by omega, by omega, by omega, by omega, by omega, by omega,
      by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
      by omega, by omega, by omega, by omega⟩,
     ⟨by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero ((by norm_num : (-2 : K) ≠ 0)) (hc2))⟩, by b1_jp,
      (by b1_om), by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero (hc1) (mul_ne_zero (hc2) hc2))⟩, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-3 : K) ≠ 0)) hc1) hc1) (hc2))⟩, by b1_jp,
      (by b1_om), by b1_jp⟩,
     ⟨⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-24 : K) ≠ 0)) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-24 : K) ≠ 0)) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-24 : K) ≠ 0)) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero ((by norm_num : (-12 : K) ≠ 0)) hc1) (hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero ((by norm_num : (-12 : K) ≠ 0)) hc1) (hc2)), by b1_om, by b1_om, by b1_eq⟩,
      by b1_jp,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (2 : K) ≠ 0)) hc1) hc1) (mul_ne_zero (hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩⟩,
     ⟨by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev⟩,
     ⟨by b1_jp, ⟨by b1_om, by b1_om, by b1_om, by b1_zto, by b1_nz_goal (by norm_num : (4 : K) ≠ 0)⟩, by b1_jp, by b1_jp,
      by b1_jp, (by b1_om), by b1_jp,
      by b1_jp, by b1_jp, (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_zto, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (160 : K) ≠ 0)) hc1) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2) hc2) hc2))⟩, by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp⟩,
     ⟨⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-32 : K) ≠ 0)) hc1) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-32 : K) ≠ 0)) hc1) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-32 : K) ≠ 0)) hc1) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (by norm_num : (-5 : K) ≠ 0), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (by norm_num : (1 : K) ≠ 0), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero ((by norm_num : (-1 : K) ≠ 0)) hc2) (hc1)), by b1_om, by b1_om, by b1_eq⟩,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp⟩⟩

set_option linter.unusedVariables false in
set_option maxHeartbeats 2400000 in
private theorem c1a_Bp_gt2_L1_cond {K : Type u} [Field K] [CharZero K]
    (v₁ v₂ v₃ : ℤ) {c₁ c₂ s : K}
    (hc1 : c₁ ≠ 0) (hc2 : c₂ ≠ 0) (hs : s ≠ 0)
    (hv2 : 0 ≤ v₂)
    (hlo : 2 * v₂ + 1 < v₁ - v₃)
    (hneq : v₁ ≠ v₂)
    (hha : 2 * v₁ - v₂ - v₃ + 1 ≠ 0)
    (hv_nz1 : (((2 : K) * (v₁ : K)) - (v₂ : K) - (v₃ : K) + (1 : K)) ≠ 0)
    (hv_nz2 : ((v₁ : K) - (v₂ : K)) ≠ 0)
    (hv_nz3 : ((v₁ : K) - (v₂ : K) - (v₃ : K)) ≠ 0)
    (hs_nz1 : (((36 : K) * s) + (19 : K)) ≠ 0)
    (hs_nz2 : (((76 : K) * (s * s) * (v₁ : K)) - ((76 : K) * (s * s) * (v₂ : K)) + ((162 : K) * s * (v₁ : K)) - ((81 : K) * s * (v₂ : K)) - ((81 : K) * s * (v₃ : K)) + ((81 : K) * s) + ((81 : K) * (v₁ : K)) - ((81 : K) * (v₂ : K)) - ((81 : K) * (v₃ : K))) ≠ 0)
    (hs_nz3 : (s + (1 : K)) ≠ 0)
    (hs_nz4 : (s - (2 : K)) ≠ 0)
    (hs_nz5 : (s - (3 : K)) ≠ 0) :
    B1StepStgCond ⟨.XE (.TL), .XR, .XE (.TL), .XL, .XL, .XE (.TR), .XL, .XE (.TE 0), .XR, .XL, .XE (.TE 0), .XL, .XE (.TE 0), .XL, .XL, .XL⟩ (v₁) (v₂) (v₃) (c₁) c₂
      ⟨(-v₃), (v₁ - v₃ + 1), (-v₂), (v₁ - v₂)⟩ ⟨(-v₃), 0, (-v₂), (-v₂ + v₃ - 1)⟩ ⟨(-v₃), 0, (-v₂), (-v₂ + v₃ - 1)⟩
      ⟨⟨2, 0, [(((-(6 : K))) / ((5 : K))), (((-(96 : K) * (v₁ : K) * c₁ + (96 : K) * (v₂ : K) * c₁ - (240 : K) * (v₃ : K) * c₁)) / ((25 : K)))]⟩, ⟨2, 0, [((6 : K) * c₁), ((48 : K) * (v₁ : K) * c₁ * c₁ - (48 : K) * (v₃ : K) * c₁ * c₁ + (48 : K) * c₁ * c₁)]⟩, ⟨2, 0, [(((2 : K)) / ((5 : K) * c₂)), ((((32 : K) * (v₁ : K) * c₁ - (32 : K) * (v₂ : K) * c₁ + (80 : K) * (v₃ : K) * c₁ - (80 : K) * c₁)) / ((25 : K) * c₂))]⟩, ⟨2, 0, [(((-(2 : K) * c₁)) / (c₂)), (((-(16 : K) * (v₁ : K) * c₁ * c₁ + (16 : K) * (v₃ : K) * c₁ * c₁ - (16 : K) * c₁ * c₁)) / (c₂))]⟩⟩
      ⟨⟨4, 0, [(-(4 : K))]⟩, ⟨4, 1, [(((-(4 : K) * c₁)) / ((3 : K)))]⟩, ⟨4, 0, [(((3 : K)) / (c₂))]⟩, ⟨4, 1, [((c₁) / (c₂))]⟩⟩
      ⟨⟨4, 0, [(-(2 : K))]⟩, ⟨4, 1, [(-(6 : K) * c₁)]⟩, ⟨4, 0, [(((1 : K)) / (c₂))]⟩, ⟨4, 1, [((((3 : K) * c₁)) / (c₂))]⟩⟩
      ⟨(-v₃), (v₁ - v₃ + 1), (-v₂), (v₁ - v₂)⟩ ⟨(-v₃), (v₁ + v₂ - v₃ + 2), (-2 * v₂ - 1), (v₁ - v₂)⟩ ⟨(-v₃), (-v₁ + v₃ - 1), (-v₂), (-v₁ - v₂ + 2 * v₃ - 2)⟩
      ⟨⟨2, 0, [((((12 : K) * c₁)) / ((5 : K) * c₂)), ((((672 : K) * (v₁ : K) * c₁ * c₁ - (192 : K) * (v₂ : K) * c₁ * c₁ + (480 : K) * c₁ * c₁)) / ((25 : K) * c₂))]⟩,
       ⟨2, 1, [(((-(4 : K) * c₁)) / (c₂))]⟩,
       ⟨2, 1, [(((-(6 : K) * c₁)) / (c₂))]⟩,
       ⟨2, 0, [(((24 : K)) / ((5 : K))), ((((384 : K) * (v₁ : K) * c₁ - (384 : K) * (v₂ : K) * c₁ + (960 : K) * (v₃ : K) * c₁)) / ((25 : K)))]⟩,
       ⟨2, 0, [(((-(4 : K))) / ((5 : K) * c₂)), (((-(64 : K) * (v₁ : K) * c₁ + (64 : K) * (v₂ : K) * c₁ - (160 : K) * (v₃ : K) * c₁ + (700 : K) * c₁)) / ((25 : K) * c₂))]⟩,
       ⟨2, 1, [(((-(54 : K) * c₁)) / ((5 : K) * c₂ * c₂)), (((-(864 : K) * (v₁ : K) * c₁ * c₁ + (864 : K) * (v₂ : K) * c₁ * c₁ - (2160 : K) * (v₃ : K) * c₁ * c₁)) / ((25 : K) * c₂ * c₂))]⟩,
       ⟨2, 0, [(((-(2 : K) * c₁)) / (c₂ * c₂)), (((-(16 : K) * (v₁ : K) * c₁ * c₁ + (16 : K) * (v₃ : K) * c₁ * c₁ + (38 : K) * c₁ * c₁)) / (c₂ * c₂))]⟩,
       ⟨2, 2, [((((3 : K) * c₁ * c₁)) / (c₂ * c₂))]⟩,
       ⟨2, 0, [((((96 : K) * c₁)) / ((5 : K) * c₂)), ((((5376 : K) * (v₁ : K) * c₁ * c₁ - (1536 : K) * (v₂ : K) * c₁ * c₁ + (3840 : K) * c₁ * c₁)) / ((25 : K) * c₂))]⟩,
       ⟨2, 2, [((((12 : K) * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂)), ((((96 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ - (96 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ + (96 : K) * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂))]⟩,
       ⟨2, 2, [(((-(72 : K) * c₁ * c₁ * c₁)) / (c₂ * c₂)), (((-(576 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ + (576 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ - (576 : K) * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂))]⟩,
       ⟨2, 2, [(((-(144 : K) * c₁ * c₁)) / ((5 : K) * c₂)), (((-(2304 : K) * (v₁ : K) * c₁ * c₁ * c₁ + (2304 : K) * (v₂ : K) * c₁ * c₁ * c₁ - (5760 : K) * (v₃ : K) * c₁ * c₁ * c₁)) / ((25 : K) * c₂))]⟩,
       ⟨2, 1, [((((16 : K) * c₁ * c₁)) / ((3 : K) * c₂)), ((((128 : K) * (v₁ : K) * c₁ * c₁ * c₁ - (128 : K) * (v₃ : K) * c₁ * c₁ * c₁ + (560 : K) * c₁ * c₁ * c₁)) / ((3 : K) * c₂))]⟩,
       ⟨2, 2, [((((288 : K) * c₁ * c₁ * c₁)) / ((5 : K) * c₂ * c₂ * c₂)), ((((16128 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ - (4608 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (11520 : K) * c₁ * c₁ * c₁ * c₁)) / ((25 : K) * c₂ * c₂ * c₂))]⟩,
       ⟨2, 0, [(-(24 : K) * c₁), (-(192 : K) * (v₁ : K) * c₁ * c₁ + (192 : K) * (v₃ : K) * c₁ * c₁ - (192 : K) * c₁ * c₁)]⟩,
       ⟨2, 0, [((((4 : K) * c₁)) / (c₂)), ((((32 : K) * (v₁ : K) * c₁ * c₁ - (32 : K) * (v₃ : K) * c₁ * c₁ + (32 : K) * c₁ * c₁)) / (c₂))]⟩,
       ⟨2, -1, [(((-(5 : K) * c₂ * c₂)) / ((54 : K) * c₁)), ((((16 : K) * (v₁ : K) * c₂ * c₂ - (16 : K) * (v₂ : K) * c₂ * c₂ + (40 : K) * (v₃ : K) * c₂ * c₂ - (135 : K) * c₂ * c₂)) / ((54 : K)))]⟩,
       ⟨2, 2, [(((-(3 : K) * c₁)) / ((2 : K))), ((12 : K) * (v₁ : K) * c₁ * c₁ - (12 : K) * (v₃ : K) * c₁ * c₁ + (12 : K) * c₁ * c₁)]⟩,
       ⟨2, 0, [(1 : K), (-(35 : K) * c₁)]⟩,
       ⟨2, 0, [(1 : K), ((27 : K) * c₁)]⟩,
       ⟨2, 0, [(1 : K), (-(27 : K) * c₁)]⟩,
       ⟨2, 0, [c₁, (-(35 : K) * (v₁ : K) * c₁ * c₁)]⟩,
       ⟨2, 0, [c₂, (-(35 : K) * (v₂ : K) * c₁ * c₂)]⟩,
       ⟨2, 0, [(1 : K), (-(35 : K) * (v₃ : K) * c₁)]⟩,
       ⟨2, 0, [c₁, ((27 : K) * (v₁ : K) * c₁ * c₁)]⟩,
       ⟨2, 0, [c₂, ((27 : K) * (v₂ : K) * c₁ * c₂)]⟩,
       ⟨1, 0, [(1 : K)]⟩,
       ⟨1, 0, [c₁]⟩,
       ⟨2, 0, [c₂, (-(27 : K) * (v₂ : K) * c₁ * c₂)]⟩,
       ⟨2, 0, [(1 : K), (-(27 : K) * (v₃ : K) * c₁)]⟩,
       ⟨2, 0, [(((-(4 : K) * c₁)) / ((5 : K) * c₂)), ((((636 : K) * (v₁ : K) * c₁ * c₁ + (64 : K) * (v₂ : K) * c₁ * c₁ - (160 : K) * (v₃ : K) * c₁ * c₁ + (700 : K) * c₁ * c₁)) / ((25 : K) * c₂))]⟩,
       ⟨2, 0, [(4 : K), ((((64 : K) * (v₁ : K) * c₁ + (76 : K) * (v₂ : K) * c₁ - (680 : K) * (v₃ : K) * c₁ + (140 : K) * c₁)) / ((5 : K)))]⟩,
       ⟨2, 0, [(((-(16 : K) * c₁)) / (c₂)), (((-(896 : K) * (v₁ : K) * c₁ * c₁ - (304 : K) * (v₂ : K) * c₁ * c₁ + (3360 : K) * (v₃ : K) * c₁ * c₁ - (1200 : K) * c₁ * c₁)) / ((5 : K) * c₂))]⟩,
       ⟨2, 1, [(((-(54 : K) * c₁ * c₁)) / ((5 : K) * c₂ * c₂)), (((-(8154 : K) * (v₁ : K) * c₁ * c₁ * c₁ + (864 : K) * (v₂ : K) * c₁ * c₁ * c₁ - (2160 : K) * (v₃ : K) * c₁ * c₁ * c₁)) / ((25 : K) * c₂ * c₂))]⟩,
       ⟨2, 1, [(((-(54 : K) * c₁)) / ((5 : K) * c₂)), (((-(864 : K) * (v₁ : K) * c₁ * c₁ - (6426 : K) * (v₂ : K) * c₁ * c₁ - (2160 : K) * (v₃ : K) * c₁ * c₁)) / ((25 : K) * c₂))]⟩,
       ⟨2, 2, [((((3 : K) * c₁ * c₁)) / (c₂ * c₂)), (((-(81 : K) * (v₃ : K) * c₁ * c₁ * c₁)) / (c₂ * c₂))]⟩,
       ⟨2, 2, [(((-(6 : K) * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂)), (((-(48 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ + (162 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (48 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ + (114 : K) * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂))]⟩,
       ⟨2, 2, [((((3 : K) * c₁ * c₁)) / (c₂ * c₂))]⟩,
       ⟨2, 3, [(((-(486 : K) * c₁ * c₁ * c₁ * c₁)) / ((5 : K) * c₂ * c₂ * c₂ * c₂)), (((-(42606 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (7776 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (6480 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (30780 : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / ((25 : K) * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨2, 3, [(((-(648 : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / ((5 : K) * c₂ * c₂ * c₂ * c₂ * c₂)), (((-(123768 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (10368 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (87480 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (25920 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / ((25 : K) * c₂ * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨2, 3, [(((-(14904 : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / ((25 : K) * c₂ * c₂ * c₂ * c₂ * c₂)), (((-(2544048 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (23328 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (3849120 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (508680 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / ((125 : K) * c₂ * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 3, [(((-(1944 : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / ((5 : K) * c₂ * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨2, 3, [(((-(648 : K) * c₁ * c₁ * c₁ * c₁)) / ((5 : K) * c₂ * c₂ * c₂ * c₂)), (((-(36288 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (77112 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (87480 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (25920 : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / ((25 : K) * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨2, 3, [(((-(648 : K) * c₁ * c₁ * c₁ * c₁)) / ((5 : K) * c₂ * c₂ * c₂ * c₂)), (((-(36288 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (77112 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (87480 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (25920 : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / ((25 : K) * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨2, 0, [(((-(23 : K))) / ((5 : K))), ((((467 : K) * (v₁ : K) * c₁ - (332 : K) * (v₂ : K) * c₁ + (2835 : K) * (v₃ : K) * c₁ + (135 : K) * c₁)) / ((25 : K)))]⟩,
       ⟨1, 0, [(-(3 : K))]⟩,
       ⟨2, 0, [(((-c₂)) / (c₁)), ((27 : K) * (v₁ : K) * c₂ - (27 : K) * (v₂ : K) * c₂)]⟩,
       ⟨1, 0, [(((-(5 : K))) / ((23 : K)))]⟩,
       ⟨1, 0, [(((-(1 : K))) / ((3 : K)))]⟩,
       ⟨2, 0, [(((-c₁)) / (c₂)), (((-(27 : K) * (v₁ : K) * c₁ * c₁ + (27 : K) * (v₂ : K) * c₁ * c₁)) / (c₂))]⟩,
       ⟨⟨1, 0, [(((-(24 : K))) / ((23 : K)))]⟩, ⟨1, 0, [((8 : K) * c₁)]⟩, ⟨1, 0, [(((4 : K)) / ((23 : K) * c₂))]⟩, ⟨1, 0, [(((-(4 : K) * c₁)) / ((3 : K) * c₂))]⟩⟩,
       ⟨⟨2, 0, [(((-(23 : K))) / ((5 : K))), ((((467 : K) * (v₁ : K) * c₁ - (332 : K) * (v₂ : K) * c₁ + (2835 : K) * (v₃ : K) * c₁ + (135 : K) * c₁)) / ((25 : K)))]⟩, ⟨2, -1, [(((-(23 : K) * c₂)) / ((54 : K))), (((-(454 : K) * (v₁ : K) * c₁ * c₂ + (481 : K) * (v₂ : K) * c₁ * c₂ + (751 : K) * (v₃ : K) * c₁ * c₂ - (594 : K) * c₁ * c₂)) / ((54 : K)))]⟩, ⟨2, 1, [(((-(54 : K) * c₁)) / ((5 : K) * c₂ * c₂)), (((-(864 : K) * (v₁ : K) * c₁ * c₁ + (864 : K) * (v₂ : K) * c₁ * c₁ - (2160 : K) * (v₃ : K) * c₁ * c₁)) / ((25 : K) * c₂ * c₂))]⟩, ⟨2, 0, [(((-c₁)) / (c₂)), (((-(27 : K) * (v₁ : K) * c₁ * c₁ + (27 : K) * (v₂ : K) * c₁ * c₁)) / (c₂))]⟩⟩,
       ⟨⟨1, 0, [(-(3 : K))]⟩, ⟨1, 2, [((((9 : K) * c₁)) / ((2 : K)))]⟩, ⟨1, 0, [(((2 : K)) / (c₂))]⟩, ⟨1, 2, [(((-(3 : K) * c₁)) / (c₂))]⟩⟩⟩ := by
  dsimp (config := { zeta := true, beta := true, iota := true, proj := true }) only [B1StepStgCond]
  try generalize h__d5 : (((76 : K) * (s * s) * (v₁ : K)) - ((76 : K) * (s * s) * (v₂ : K)) + ((162 : K) * s * (v₁ : K)) - ((81 : K) * s * (v₂ : K)) - ((81 : K) * s * (v₃ : K)) + ((81 : K) * s) + ((81 : K) * (v₁ : K)) - ((81 : K) * (v₂ : K)) - ((81 : K) * (v₃ : K))) = d__5 at *
  try generalize h__d1 : (((2 : K) * (v₁ : K)) - (v₂ : K) - (v₃ : K) + (1 : K)) = d__1 at *
  try generalize h__d3 : ((v₁ : K) - (v₂ : K) - (v₃ : K)) = d__3 at *
  try generalize h__d4 : (((36 : K) * s) + (19 : K)) = d__4 at *
  try generalize h__d2 : ((v₁ : K) - (v₂ : K)) = d__2 at *
  try generalize h__d6 : (s + (1 : K)) = d__6 at *
  try generalize h__d7 : (s - (2 : K)) = d__7 at *
  try generalize h__d8 : (s - (3 : K)) = d__8 at *
  refine ⟨⟨by omega, by omega, by omega, by omega, by omega, by omega,
      by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
      by omega, by omega, by omega, by omega⟩,
     ⟨by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero ((by norm_num : (-4 : K) ≠ 0)) (mul_ne_zero ((by norm_num : (5 : K) ≠ 0)) hc2))⟩, by b1_jp,
      (by b1_om), by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero ((by norm_num : (-2 : K) ≠ 0)) hc1) (mul_ne_zero (hc2) hc2))⟩, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (16 : K) ≠ 0)) hc1) hc1) (mul_ne_zero ((by norm_num : (3 : K) ≠ 0)) hc2))⟩, by b1_jp,
      (by b1_om), by b1_jp⟩,
     ⟨⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (288 : K) ≠ 0)) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (5 : K) ≠ 0)) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (288 : K) ≠ 0)) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (5 : K) ≠ 0)) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (288 : K) ≠ 0)) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (5 : K) ≠ 0)) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero ((by norm_num : (96 : K) ≠ 0)) hc1) (mul_ne_zero ((by norm_num : (5 : K) ≠ 0)) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero ((by norm_num : (96 : K) ≠ 0)) hc1) (mul_ne_zero ((by norm_num : (5 : K) ≠ 0)) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      by b1_jp,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (3 : K) ≠ 0)) hc1) hc1) (mul_ne_zero (hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩⟩,
     ⟨by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev⟩,
     ⟨by b1_jp, ⟨by b1_om, by b1_om, by b1_om, by b1_zto, by b1_nz_goal (by norm_num : (4 : K) ≠ 0)⟩, by b1_jp, by b1_jp,
      by b1_jp, (by b1_om), by b1_jp,
      by b1_jp, by b1_jp, (by b1_om), by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_zto, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-486 : K) ≠ 0)) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (5 : K) ≠ 0)) hc2) hc2) hc2) hc2))⟩, by b1_jp,
      (by b1_om), by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_zto, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-14904 : K) ≠ 0)) hc1) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (25 : K) ≠ 0)) hc2) hc2) hc2) hc2) hc2))⟩, by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp⟩,
     ⟨⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (648 : K) ≠ 0)) hc1) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (5 : K) ≠ 0)) hc2) hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (648 : K) ≠ 0)) hc1) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (5 : K) ≠ 0)) hc2) hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (648 : K) ≠ 0)) hc1) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (5 : K) ≠ 0)) hc2) hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero ((by norm_num : (-23 : K) ≠ 0)) ((by norm_num : (5 : K) ≠ 0))), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (by norm_num : (-3 : K) ≠ 0), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero ((by norm_num : (-1 : K) ≠ 0)) hc2) (hc1)), by b1_om, by b1_om, by b1_eq⟩,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp⟩⟩

set_option linter.unusedVariables false in
set_option maxHeartbeats 2400000 in
private theorem c1a_Bp_gt2_L2_cond {K : Type u} [Field K] [CharZero K]
    (v₁ v₂ v₃ : ℤ) {c₁ c₂ s : K}
    (hc1 : c₁ ≠ 0) (hc2 : c₂ ≠ 0) (hs : s ≠ 0)
    (hv2 : 0 ≤ v₂)
    (hlo : 2 * v₂ + 1 < v₁ - v₃)
    (hneq : v₁ ≠ v₂)
    (hha : 2 * v₁ - v₂ - v₃ + 1 ≠ 0)
    (hv_nz1 : (((2 : K) * (v₁ : K)) - (v₂ : K) - (v₃ : K) + (1 : K)) ≠ 0)
    (hv_nz2 : ((v₁ : K) - (v₂ : K)) ≠ 0)
    (hv_nz3 : ((v₁ : K) - (v₂ : K) - (v₃ : K)) ≠ 0)
    (hs_nz1 : (((36 : K) * s) + (19 : K)) ≠ 0)
    (hs_nz2 : (((76 : K) * (s * s) * (v₁ : K)) - ((76 : K) * (s * s) * (v₂ : K)) + ((162 : K) * s * (v₁ : K)) - ((81 : K) * s * (v₂ : K)) - ((81 : K) * s * (v₃ : K)) + ((81 : K) * s) + ((81 : K) * (v₁ : K)) - ((81 : K) * (v₂ : K)) - ((81 : K) * (v₃ : K))) ≠ 0)
    (hs_nz3 : (s + (1 : K)) ≠ 0)
    (hs_nz4 : (s - (2 : K)) ≠ 0)
    (hs_nz5 : (s - (3 : K)) ≠ 0) :
    B1StepStgCond ⟨.XE (.TL), .XR, .XE (.TL), .XL, .XL, .XE (.TR), .XL, .XL, .XR, .XL, .XE (.TE 0), .XL, .XE (.TE 1), .XL, .XL, .XL⟩ (v₁) (v₂) (v₃) (c₁) c₂
      ⟨(-v₃), (v₁ + v₂ - v₃ + 2), (-2 * v₂ - 1), (v₁ - v₂)⟩ ⟨(-v₃), (v₁ + v₂ - v₃ + 2), (-2 * v₂ - 1), (v₁ - v₂)⟩ ⟨(-v₃), 0, (-v₂), (-v₂ + v₃ - 1)⟩
      ⟨⟨2, 0, [(-(5 : K)), ((16 : K) * (v₁ : K) * c₁ - (16 : K) * (v₂ : K) * c₁ + (40 : K) * (v₃ : K) * c₁)]⟩, ⟨2, -1, [(((-(5 : K) * c₂)) / ((8 : K))), (-(3 : K) * (v₁ : K) * c₁ * c₂ + (3 : K) * (v₂ : K) * c₁ * c₂ + (5 : K) * (v₃ : K) * c₁ * c₂ - (5 : K) * c₁ * c₂)]⟩, ⟨2, 1, [(((-(8 : K) * c₁)) / (c₂ * c₂))]⟩, ⟨2, 0, [(((-c₁)) / (c₂)), (((-(8 : K) * (v₁ : K) * c₁ * c₁ + (8 : K) * (v₂ : K) * c₁ * c₁)) / (c₂))]⟩⟩
      ⟨⟨2, 0, [(((-(23 : K))) / ((5 : K))), ((((467 : K) * (v₁ : K) * c₁ - (332 : K) * (v₂ : K) * c₁ + (2835 : K) * (v₃ : K) * c₁ + (135 : K) * c₁)) / ((25 : K)))]⟩, ⟨2, -1, [(((-(23 : K) * c₂)) / ((54 : K))), (((-(454 : K) * (v₁ : K) * c₁ * c₂ + (481 : K) * (v₂ : K) * c₁ * c₂ + (751 : K) * (v₃ : K) * c₁ * c₂ - (594 : K) * c₁ * c₂)) / ((54 : K)))]⟩, ⟨2, 1, [(((-(54 : K) * c₁)) / ((5 : K) * c₂ * c₂)), (((-(864 : K) * (v₁ : K) * c₁ * c₁ + (864 : K) * (v₂ : K) * c₁ * c₁ - (2160 : K) * (v₃ : K) * c₁ * c₁)) / ((25 : K) * c₂ * c₂))]⟩, ⟨2, 0, [(((-c₁)) / (c₂)), (((-(27 : K) * (v₁ : K) * c₁ * c₁ + (27 : K) * (v₂ : K) * c₁ * c₁)) / (c₂))]⟩⟩
      ⟨⟨4, 0, [(-s - (1 : K))]⟩, ⟨4, 1, [(((-(3 : K) * c₁ * s - (3 : K) * c₁)) / (s))]⟩, ⟨4, 0, [((s) / (c₂))]⟩, ⟨4, 1, [((((3 : K) * c₁)) / (c₂))]⟩⟩
      ⟨(v₂ - v₃ + 1), (v₁ + v₂ - v₃ + 2), (-v₂), (v₁ - v₂)⟩ ⟨(-v₂ - v₃ - 1), (v₁ + v₂ - v₃ + 2), (-3 * v₂ - 2), (v₁ - v₂)⟩ ⟨(-v₃), 0, (-v₂), (-v₂ + v₃ - 1)⟩
      ⟨⟨2, 0, [((((5 : K) * c₁)) / (c₂)), ((((24 : K) * (v₁ : K) * c₁ * c₁ - (24 : K) * (v₂ : K) * c₁ * c₁ - (40 : K) * (v₃ : K) * c₁ * c₁)) / (c₂))]⟩,
       ⟨2, 0, [((((23 : K) * c₁)) / ((5 : K) * c₂)), ((((2638 : K) * (v₁ : K) * c₁ * c₁ - (2773 : K) * (v₂ : K) * c₁ * c₁ - (2835 : K) * (v₃ : K) * c₁ * c₁ - (135 : K) * c₁ * c₁)) / ((25 : K) * c₂))]⟩,
       ⟨2, 1, [(((-(3 : K) * c₁ * s - (3 : K) * c₁)) / (c₂))]⟩,
       ⟨2, 0, [(23 : K), (-(167 : K) * (v₁ : K) * c₁ + (140 : K) * (v₂ : K) * c₁ - (751 : K) * (v₃ : K) * c₁ - (27 : K) * c₁)]⟩,
       ⟨2, 1, [((((8 : K) * c₁ * s + (8 : K) * c₁)) / (c₂ * c₂)), (((-(162 : K) * c₁ * c₁ * s - (162 : K) * c₁ * c₁)) / (s * c₂ * c₂))]⟩,
       ⟨2, 2, [((((162 : K) * c₁ * c₁)) / (c₂ * c₂ * c₂))]⟩,
       ⟨2, 0, [(((-c₁ * s)) / (c₂ * c₂)), (((-(32 : K) * (v₁ : K) * c₁ * c₁ * s + (32 : K) * (v₂ : K) * c₁ * c₁ * s + (81 : K) * c₁ * c₁)) / ((4 : K) * c₂ * c₂))]⟩,
       ⟨2, 1, [(((-(3 : K) * c₁ * c₁)) / (c₂ * c₂)), (((-(81 : K) * (v₁ : K) * c₁ * c₁ * c₁ + (81 : K) * (v₂ : K) * c₁ * c₁ * c₁)) / (c₂ * c₂))]⟩,
       ⟨2, 0, [((((23 : K) * c₁ * s + (23 : K) * c₁)) / (c₂)), ((((17 : K) * (v₁ : K) * c₁ * c₁ * s + (17 : K) * (v₁ : K) * c₁ * c₁ - (44 : K) * (v₂ : K) * c₁ * c₁ * s - (44 : K) * (v₂ : K) * c₁ * c₁ - (751 : K) * (v₃ : K) * c₁ * c₁ * s - (751 : K) * (v₃ : K) * c₁ * c₁ - (27 : K) * c₁ * c₁ * s - (27 : K) * c₁ * c₁)) / (c₂))]⟩,
       ⟨2, 1, [(((-(3 : K) * c₁ * c₁ * c₁ * s - (3 : K) * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂)), (((-(105 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * s - (105 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ + (105 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s + (105 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂))]⟩,
       ⟨2, 0, [(((-(69 : K) * c₁ * c₁)) / ((8 : K) * c₂)), (((-(1914 : K) * (v₁ : K) * c₁ * c₁ * c₁ + (1995 : K) * (v₂ : K) * c₁ * c₁ * c₁ + (2253 : K) * (v₃ : K) * c₁ * c₁ * c₁ - (471 : K) * c₁ * c₁ * c₁)) / ((8 : K) * c₂))]⟩,
       ⟨2, 1, [((((69 : K) * c₁ * c₁ * s + (69 : K) * c₁ * c₁)) / (c₂ * s)), ((((1362 : K) * (v₁ : K) * c₁ * c₁ * c₁ * s + (1362 : K) * (v₁ : K) * c₁ * c₁ * c₁ - (1443 : K) * (v₂ : K) * c₁ * c₁ * c₁ * s - (1443 : K) * (v₂ : K) * c₁ * c₁ * c₁ - (2253 : K) * (v₃ : K) * c₁ * c₁ * c₁ * s - (2253 : K) * (v₃ : K) * c₁ * c₁ * c₁ - (81 : K) * c₁ * c₁ * c₁ * s - (81 : K) * c₁ * c₁ * c₁)) / (c₂ * s))]⟩,
       ⟨2, -1, [((((23 : K) * c₁ * s + (23 : K) * c₁)) / ((54 : K))), ((((2552 : K) * (v₁ : K) * c₁ * c₁ * s * s + (2552 : K) * (v₁ : K) * c₁ * c₁ * s - (2660 : K) * (v₂ : K) * c₁ * c₁ * s * s - (2660 : K) * (v₂ : K) * c₁ * c₁ * s - (3004 : K) * (v₃ : K) * c₁ * c₁ * s * s - (3004 : K) * (v₃ : K) * c₁ * c₁ * s + (2376 : K) * c₁ * c₁ * s * s + (4239 : K) * c₁ * c₁ * s + (1863 : K) * c₁ * c₁)) / ((216 : K) * s))]⟩,
       ⟨2, 1, [(((-(69 : K) * c₁ * c₁ * c₁ * s - (69 : K) * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂)), (((-(1914 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * s - (1914 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ + (1995 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s + (1995 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (2253 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s + (2253 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ + (81 : K) * c₁ * c₁ * c₁ * c₁ * s + (81 : K) * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂))]⟩,
       ⟨2, -1, [((((23 : K) * c₂)) / ((8 : K))), ((((17 : K) * (v₁ : K) * c₁ * c₂ - (44 : K) * (v₂ : K) * c₁ * c₂ - (751 : K) * (v₃ : K) * c₁ * c₂ + (157 : K) * c₁ * c₂)) / ((8 : K)))]⟩,
       ⟨2, 0, [(((c₁ * s + c₁)) / (c₂)), ((((8 : K) * (v₁ : K) * c₁ * c₁ * s + (8 : K) * (v₁ : K) * c₁ * c₁ - (8 : K) * (v₂ : K) * c₁ * c₁ * s - (8 : K) * (v₂ : K) * c₁ * c₁)) / (c₂))]⟩,
       ⟨2, -2, [(((c₂ * c₂ * c₂)) / ((162 : K) * c₁ * c₁)), ((((4 : K) * c₂ * c₂ * c₂ * s + (3 : K) * c₂ * c₂ * c₂)) / ((24 : K) * c₁ * s))]⟩,
       ⟨2, 1, [((((3 : K) * c₁)) / (s)), ((((57 : K) * (v₁ : K) * c₁ * c₁ - (57 : K) * (v₂ : K) * c₁ * c₁)) / (s))]⟩,
       ⟨2, 0, [(1 : K), ((((32 : K) * c₁ * s - (81 : K) * c₁)) / ((4 : K) * s))]⟩,
       ⟨2, 0, [(1 : K), ((((108 : K) * c₁ * s + (81 : K) * c₁)) / ((4 : K) * s))]⟩,
       ⟨2, 0, [(1 : K), (((-(81 : K) * c₁)) / ((4 : K) * s))]⟩,
       ⟨2, 0, [c₁, ((((32 : K) * (v₁ : K) * c₁ * c₁ * s - (81 : K) * (v₁ : K) * c₁ * c₁)) / ((4 : K) * s))]⟩,
       ⟨2, 0, [c₂, ((((32 : K) * (v₂ : K) * c₁ * c₂ * s - (81 : K) * (v₂ : K) * c₁ * c₂)) / ((4 : K) * s))]⟩,
       ⟨1, 0, [(1 : K)]⟩,
       ⟨2, 0, [c₁, ((((108 : K) * (v₁ : K) * c₁ * c₁ * s + (81 : K) * (v₁ : K) * c₁ * c₁)) / ((4 : K) * s))]⟩,
       ⟨2, 0, [c₂, ((((108 : K) * (v₂ : K) * c₁ * c₂ * s + (81 : K) * (v₂ : K) * c₁ * c₂)) / ((4 : K) * s))]⟩,
       ⟨1, 0, [(1 : K)]⟩,
       ⟨1, 0, [c₁]⟩,
       ⟨2, 0, [c₂, (((-(81 : K) * (v₂ : K) * c₁ * c₂)) / ((4 : K) * s))]⟩,
       ⟨2, 0, [(1 : K), (((-(81 : K) * (v₃ : K) * c₁)) / ((4 : K) * s))]⟩,
       ⟨2, 1, [((((8 : K) * c₁ * c₁ * s + (8 : K) * c₁ * c₁)) / (c₂ * c₂)), ((((64 : K) * (v₁ : K) * c₁ * c₁ * c₁ * s * s - (98 : K) * (v₁ : K) * c₁ * c₁ * c₁ * s - (162 : K) * (v₁ : K) * c₁ * c₁ * c₁ - (162 : K) * c₁ * c₁ * c₁ * s - (162 : K) * c₁ * c₁ * c₁)) / (s * c₂ * c₂))]⟩,
       ⟨2, 1, [((((8 : K) * c₁ * s + (8 : K) * c₁)) / (c₂)), ((((64 : K) * (v₂ : K) * c₁ * c₁ * s * s - (98 : K) * (v₂ : K) * c₁ * c₁ * s - (162 : K) * (v₂ : K) * c₁ * c₁ - (162 : K) * c₁ * c₁ * s - (162 : K) * c₁ * c₁)) / (c₂ * s))]⟩,
       ⟨2, 1, [(((-(8 : K) * c₁ * c₁ * s * s - (16 : K) * c₁ * c₁ * s - (8 : K) * c₁ * c₁)) / (c₂ * c₂)), (((-(64 : K) * (v₁ : K) * c₁ * c₁ * c₁ * s * s * s - (128 : K) * (v₁ : K) * c₁ * c₁ * c₁ * s * s - (64 : K) * (v₁ : K) * c₁ * c₁ * c₁ * s + (162 : K) * (v₂ : K) * c₁ * c₁ * c₁ * s * s + (324 : K) * (v₂ : K) * c₁ * c₁ * c₁ * s + (162 : K) * (v₂ : K) * c₁ * c₁ * c₁ + (162 : K) * c₁ * c₁ * c₁ * s * s + (324 : K) * c₁ * c₁ * c₁ * s + (162 : K) * c₁ * c₁ * c₁)) / (s * c₂ * c₂))]⟩,
       ⟨2, 2, [((((162 : K) * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂)), ((((8748 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * s + (6561 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁)) / ((2 : K) * s * c₂ * c₂ * c₂))]⟩,
       ⟨2, 2, [((((162 : K) * c₁ * c₁)) / (c₂ * c₂)), ((((8748 : K) * (v₂ : K) * c₁ * c₁ * c₁ * s + (6561 : K) * (v₂ : K) * c₁ * c₁ * c₁)) / ((2 : K) * s * c₂ * c₂))]⟩,
       ⟨2, 1, [(((-(3 : K) * c₁ * c₁)) / (c₂ * c₂)), (((-(324 : K) * (v₁ : K) * c₁ * c₁ * c₁ * s + (324 : K) * (v₂ : K) * c₁ * c₁ * c₁ * s + (243 : K) * (v₃ : K) * c₁ * c₁ * c₁)) / ((4 : K) * s * c₂ * c₂))]⟩,
       ⟨2, 1, [((((3 : K) * c₁ * c₁ * c₁ * s)) / (c₂ * c₂ * c₂)), ((((420 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * s - (420 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s - (243 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (243 : K) * c₁ * c₁ * c₁ * c₁)) / ((4 : K) * c₂ * c₂ * c₂))]⟩,
       ⟨2, 1, [(((-(3 : K) * c₁ * c₁)) / (c₂ * c₂)), (((-(81 : K) * (v₁ : K) * c₁ * c₁ * c₁ + (81 : K) * (v₂ : K) * c₁ * c₁ * c₁)) / (c₂ * c₂))]⟩,
       ⟨2, 3, [(((-(486 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s - (486 : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂ * c₂ * c₂)), (((-(34020 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (52488 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s - (19683 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (7776 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s + (26244 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s + (19683 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s)) / ((2 : K) * s * c₂ * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 3, [(((-(486 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s - (486 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 5, [(((-(73872 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s - (231336 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (236196 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s - (78732 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (73872 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s + (152604 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s + (157464 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s + (78732 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (78732 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s + (157464 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s + (78732 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (78732 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (78732 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s)) / (s * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 3, [(((-(486 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (972 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s - (486 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 3, [(((-(486 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s - (486 : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 3, [(((-(486 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s - (486 : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 2, [(((-(152 : K) * (v₁ : K) * c₁ * c₁ * s * s - (324 : K) * (v₁ : K) * c₁ * c₁ * s - (162 : K) * (v₁ : K) * c₁ * c₁ + (152 : K) * (v₂ : K) * c₁ * c₁ * s * s + (162 : K) * (v₂ : K) * c₁ * c₁ * s + (162 : K) * (v₂ : K) * c₁ * c₁ + (162 : K) * (v₃ : K) * c₁ * c₁ * s + (162 : K) * (v₃ : K) * c₁ * c₁ - (162 : K) * c₁ * c₁ * s)) / (c₂ * s))]⟩,
       ⟨1, 0, [(-s - (1 : K))]⟩,
       ⟨1, 0, [(((-c₂)) / (c₁))]⟩,
       ⟨1, -2, [(((-c₂ * s)) / ((2 : K) * c₁ * c₁ * (((76 : K) * (s * s) * (v₁ : K)) - ((76 : K) * (s * s) * (v₂ : K)) + ((162 : K) * s * (v₁ : K)) - ((81 : K) * s * (v₂ : K)) - ((81 : K) * s * (v₃ : K)) + ((81 : K) * s) + ((81 : K) * (v₁ : K)) - ((81 : K) * (v₂ : K)) - ((81 : K) * (v₃ : K)))))]⟩,
       ⟨1, 0, [(((-(1 : K))) / ((s + (1 : K))))]⟩,
       ⟨1, 0, [(((-c₁)) / (c₂))]⟩,
       ⟨⟨1, -2, [(((-(23 : K) * c₂ * s)) / ((2 : K) * c₁ * c₁ * (((76 : K) * (s * s) * (v₁ : K)) - ((76 : K) * (s * s) * (v₂ : K)) + ((162 : K) * s * (v₁ : K)) - ((81 : K) * s * (v₂ : K)) - ((81 : K) * s * (v₃ : K)) + ((81 : K) * s) + ((81 : K) * (v₁ : K)) - ((81 : K) * (v₂ : K)) - ((81 : K) * (v₃ : K)))))]⟩, ⟨1, -1, [(((-(23 : K) * c₂)) / ((8 : K) * (s + (1 : K))))]⟩, ⟨1, -1, [(((-(4 : K) * s * s - (4 : K) * s)) / (c₁ * c₂ * (((76 : K) * (s * s) * (v₁ : K)) - ((76 : K) * (s * s) * (v₂ : K)) + ((162 : K) * s * (v₁ : K)) - ((81 : K) * s * (v₂ : K)) - ((81 : K) * s * (v₃ : K)) + ((81 : K) * s) + ((81 : K) * (v₁ : K)) - ((81 : K) * (v₂ : K)) - ((81 : K) * (v₃ : K)))))]⟩, ⟨1, 0, [(((-c₁)) / (c₂))]⟩⟩,
       ⟨⟨1, 2, [(((-(152 : K) * (v₁ : K) * c₁ * c₁ * s * s - (324 : K) * (v₁ : K) * c₁ * c₁ * s - (162 : K) * (v₁ : K) * c₁ * c₁ + (152 : K) * (v₂ : K) * c₁ * c₁ * s * s + (162 : K) * (v₂ : K) * c₁ * c₁ * s + (162 : K) * (v₂ : K) * c₁ * c₁ + (162 : K) * (v₃ : K) * c₁ * c₁ * s + (162 : K) * (v₃ : K) * c₁ * c₁ - (162 : K) * c₁ * c₁ * s)) / (c₂ * s))]⟩, ⟨1, 0, [((((76 : K) * (v₁ : K) * c₁ * c₂ * s * s + (162 : K) * (v₁ : K) * c₁ * c₂ * s + (81 : K) * (v₁ : K) * c₁ * c₂ - (76 : K) * (v₂ : K) * c₁ * c₂ * s * s - (81 : K) * (v₂ : K) * c₁ * c₂ * s - (81 : K) * (v₂ : K) * c₁ * c₂ - (81 : K) * (v₃ : K) * c₁ * c₂ * s - (81 : K) * (v₃ : K) * c₁ * c₂ + (81 : K) * c₁ * c₂ * s)) / ((81 : K) * s))]⟩, ⟨1, 2, [((((162 : K) * c₁ * c₁)) / (c₂ * c₂ * c₂))]⟩, ⟨1, 0, [(((-c₁)) / (c₂))]⟩⟩,
       ⟨⟨1, 0, [(-s - (1 : K))]⟩, ⟨1, 1, [(((-(3 : K) * c₁ * s - (3 : K) * c₁)) / (s))]⟩, ⟨1, 0, [((s) / (c₂))]⟩, ⟨1, 1, [((((3 : K) * c₁)) / (c₂))]⟩⟩⟩ := by
  dsimp (config := { zeta := true, beta := true, iota := true, proj := true }) only [B1StepStgCond]
  try generalize h__d5 : (((76 : K) * (s * s) * (v₁ : K)) - ((76 : K) * (s * s) * (v₂ : K)) + ((162 : K) * s * (v₁ : K)) - ((81 : K) * s * (v₂ : K)) - ((81 : K) * s * (v₃ : K)) + ((81 : K) * s) + ((81 : K) * (v₁ : K)) - ((81 : K) * (v₂ : K)) - ((81 : K) * (v₃ : K))) = d__5 at *
  try generalize h__d1 : (((2 : K) * (v₁ : K)) - (v₂ : K) - (v₃ : K) + (1 : K)) = d__1 at *
  try generalize h__d3 : ((v₁ : K) - (v₂ : K) - (v₃ : K)) = d__3 at *
  try generalize h__d4 : (((36 : K) * s) + (19 : K)) = d__4 at *
  try generalize h__d2 : ((v₁ : K) - (v₂ : K)) = d__2 at *
  try generalize h__d6 : (s + (1 : K)) = d__6 at *
  try generalize h__d7 : (s - (2 : K)) = d__7 at *
  try generalize h__d8 : (s - (3 : K)) = d__8 at *
  refine ⟨⟨by omega, by omega, by omega, by omega, by omega, by omega,
      by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
      by omega, by omega, by omega, by omega⟩,
     ⟨by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (8 : K) ≠ 0)) hc1) hs_nz3) (mul_ne_zero (hc2) hc2))⟩, by b1_jp,
      (by b1_om), by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-1 : K) ≠ 0)) hc1) hs) (mul_ne_zero (hc2) hc2))⟩, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (23 : K) ≠ 0)) hc1) hs_nz3) ((by norm_num : (54 : K) ≠ 0)))⟩, by b1_jp,
      (by b1_om), by b1_jp⟩,
     ⟨⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-69 : K) ≠ 0)) hs_nz3) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-69 : K) ≠ 0)) hs_nz3) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-69 : K) ≠ 0)) hs_nz3) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (23 : K) ≠ 0)) hc1) hs_nz3) (hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (23 : K) ≠ 0)) hc1) hs_nz3) (hc2)), by b1_om, by b1_om, by b1_eq⟩,
      by b1_jp,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-3 : K) ≠ 0)) hc1) hc1) (mul_ne_zero (hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩⟩,
     ⟨by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev⟩,
     ⟨by b1_jp, (by b1_om), by b1_jp, by b1_jp,
      by b1_jp, (by b1_om), by b1_jp,
      by b1_jp, by b1_jp, (by b1_om), by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_zto, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-486 : K) ≠ 0)) hs_nz3) hc1) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2) hc2) hc2))⟩, by b1_jp,
      (by b1_om), by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_zto, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-972 : K) ≠ 0)) hc1) hc1) hc1) hc1) hc1) hc1) hc1) hc1) hs_nz3) hs_nz2) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hs) hc2) hc2) hc2) hc2) hc2) hc2) hc2))⟩, by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp⟩,
     ⟨⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (486 : K) ≠ 0)) hs_nz3) hc1) hc1) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (486 : K) ≠ 0)) hs_nz3) hc1) hc1) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (486 : K) ≠ 0)) hs_nz3) hc1) hc1) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-2 : K) ≠ 0)) hc1) hc1) hs_nz2) (mul_ne_zero (hc2) hs)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal mul_ne_zero ((by norm_num : (-1 : K) ≠ 0)) hs_nz3, by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero ((by norm_num : (-1 : K) ≠ 0)) hc2) (hc1)), by b1_om, by b1_om, by b1_eq⟩,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp⟩⟩

set_option linter.unusedVariables false in
set_option maxHeartbeats 2400000 in
private theorem c1a_Bp_gt2_L3_cond {K : Type u} [Field K] [CharZero K]
    (v₁ v₂ v₃ : ℤ) {c₁ c₂ s : K}
    (hc1 : c₁ ≠ 0) (hc2 : c₂ ≠ 0) (hs : s ≠ 0)
    (hv2 : 0 ≤ v₂)
    (hlo : 2 * v₂ + 1 < v₁ - v₃)
    (hneq : v₁ ≠ v₂)
    (hha : 2 * v₁ - v₂ - v₃ + 1 ≠ 0)
    (hv_nz1 : (((2 : K) * (v₁ : K)) - (v₂ : K) - (v₃ : K) + (1 : K)) ≠ 0)
    (hv_nz2 : ((v₁ : K) - (v₂ : K)) ≠ 0)
    (hv_nz3 : ((v₁ : K) - (v₂ : K) - (v₃ : K)) ≠ 0)
    (hs_nz1 : (((36 : K) * s) + (19 : K)) ≠ 0)
    (hs_nz2 : (((76 : K) * (s * s) * (v₁ : K)) - ((76 : K) * (s * s) * (v₂ : K)) + ((162 : K) * s * (v₁ : K)) - ((81 : K) * s * (v₂ : K)) - ((81 : K) * s * (v₃ : K)) + ((81 : K) * s) + ((81 : K) * (v₁ : K)) - ((81 : K) * (v₂ : K)) - ((81 : K) * (v₃ : K))) ≠ 0)
    (hs_nz3 : (s + (1 : K)) ≠ 0)
    (hs_nz4 : (s - (2 : K)) ≠ 0)
    (hs_nz5 : (s - (3 : K)) ≠ 0) :
    B1StepStgCond ⟨.XE (.TL), .XR, .XE (.TL), .XL, .XL, .XE (.TR), .XL, .XE (.TE 0), .XR, .XL, .XL, .XL, .XE (.TE 0), .XL, .XL, .XL⟩ (v₁) (v₂) (v₃) (c₁) c₂
      ⟨(-v₁ - 1), (-v₁ + v₃ - 1), (-v₁ - v₂ + v₃ - 1), (-v₁ - v₂ + 2 * v₃ - 2)⟩ ⟨(-v₃), (-v₁ + v₃ - 1), (-v₂), (-v₁ - v₂ + 2 * v₃ - 2)⟩ ⟨(-v₃), 0, (-v₂), (-v₂ + v₃ - 1)⟩
      ⟨⟨1, 1, [(1 : K)]⟩, ⟨1, 2, [((2 : K) * c₁)]⟩, ⟨1, 1, [(((-(1 : K))) / (c₂))]⟩, ⟨1, 2, [(((-(2 : K) * c₁)) / (c₂))]⟩⟩
      ⟨⟨1, 0, [(-(3 : K))]⟩, ⟨1, 2, [((((9 : K) * c₁)) / ((2 : K)))]⟩, ⟨1, 0, [(((2 : K)) / (c₂))]⟩, ⟨1, 2, [(((-(3 : K) * c₁)) / (c₂))]⟩⟩
      ⟨⟨1, 0, [(-s - (1 : K))]⟩, ⟨1, 1, [(((-(3 : K) * c₁ * s - (3 : K) * c₁)) / (s))]⟩, ⟨1, 0, [((s) / (c₂))]⟩, ⟨1, 1, [((((3 : K) * c₁)) / (c₂))]⟩⟩
      ⟨(-v₃), (v₁ - v₃ + 1), (-v₂), (v₁ - v₂)⟩ ⟨(-v₁ - 1), (v₁ + v₂ - v₃ + 2), (-v₁ - 2 * v₂ + v₃ - 2), (v₁ - v₂)⟩ ⟨(-2 * v₁ + v₃ - 2), (-2 * v₁ + 2 * v₃ - 2), (-2 * v₁ - v₂ + 2 * v₃ - 2), (-2 * v₁ - v₂ + 3 * v₃ - 3)⟩
      ⟨⟨1, 3, [(((-(2 : K) * c₁)) / (c₂))]⟩,
       ⟨1, 2, [((((9 : K) * c₁)) / (c₂))]⟩,
       ⟨1, 1, [(((-(3 : K) * c₁ * s - (3 : K) * c₁)) / (c₂))]⟩,
       ⟨1, 1, [(-(3 : K))]⟩,
       ⟨1, 1, [(((s + (1 : K))) / (c₂))]⟩,
       ⟨1, 2, [((((6 : K) * c₁)) / (c₂ * c₂))]⟩,
       ⟨1, 2, [(((-(2 : K) * c₁ * s)) / (c₂ * c₂))]⟩,
       ⟨1, 3, [(((-(9 : K) * c₁ * c₁)) / (c₂ * c₂))]⟩,
       ⟨1, 3, [(((-(6 : K) * c₁ * s - (6 : K) * c₁)) / (c₂))]⟩,
       ⟨1, 5, [(((-(18 : K) * c₁ * c₁ * c₁ * s - (18 : K) * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂))]⟩,
       ⟨1, 5, [((((54 : K) * c₁ * c₁ * c₁)) / (c₂ * c₂))]⟩,
       ⟨1, 4, [(((-(27 : K) * c₁ * c₁ * s - (27 : K) * c₁ * c₁)) / (c₂ * s))]⟩,
       ⟨1, 4, [(((-(9 : K) * c₁ * c₁ * s - (9 : K) * c₁ * c₁)) / (c₂))]⟩,
       ⟨1, 6, [((((54 : K) * c₁ * c₁ * c₁ * s + (54 : K) * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂))]⟩,
       ⟨1, 2, [(-(6 : K) * c₁)]⟩,
       ⟨1, 2, [((((2 : K) * c₁ * s + (2 : K) * c₁)) / (c₂))]⟩,
       ⟨1, -2, [(((c₂ * c₂)) / ((6 : K) * c₁))]⟩,
       ⟨1, 1, [((((9 : K) * c₁)) / ((2 : K) * s))]⟩,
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
       ⟨1, 1, [(((c₁ * s + c₁)) / (c₂))]⟩,
       ⟨1, 1, [(s - (2 : K))]⟩,
       ⟨1, 3, [(((-(2 : K) * c₁ * s * s + (2 : K) * c₁ * s + (4 : K) * c₁)) / (c₂))]⟩,
       ⟨1, 2, [((((6 : K) * c₁ * c₁)) / (c₂ * c₂))]⟩,
       ⟨1, 2, [((((6 : K) * c₁)) / (c₂))]⟩,
       ⟨1, 3, [(((-(9 : K) * c₁ * c₁)) / (c₂ * c₂))]⟩,
       ⟨1, 5, [((((18 : K) * c₁ * c₁ * c₁ * s)) / (c₂ * c₂ * c₂))]⟩,
       ⟨1, 3, [(((-(9 : K) * c₁ * c₁)) / (c₂ * c₂))]⟩,
       ⟨1, 7, [(((-(108 : K) * c₁ * c₁ * c₁ * c₁ * s)) / (c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 7, [(((-(108 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s - (108 : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 8, [((((216 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s + (216 : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 9, [(((-(216 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (216 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s)) / (c₂ * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 7, [(((-(108 : K) * c₁ * c₁ * c₁ * c₁ * s - (108 : K) * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 7, [(((-(108 : K) * c₁ * c₁ * c₁ * c₁ * s - (108 : K) * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 1, [(2 : K)]⟩,
       ⟨1, 2, [(-(2 : K) * s)]⟩,
       ⟨1, 0, [(((-c₂)) / (c₁))]⟩,
       ⟨1, -1, [(((1 : K)) / ((2 : K)))]⟩,
       ⟨1, -2, [(((-(1 : K))) / ((2 : K) * s))]⟩,
       ⟨1, 0, [(((-c₁)) / (c₂))]⟩,
       ⟨⟨1, 0, [(((-(3 : K))) / ((2 : K)))]⟩, ⟨1, 0, [((((3 : K) * c₁)) / (s))]⟩, ⟨1, 0, [(((s + (1 : K))) / ((2 : K) * c₂))]⟩, ⟨1, 0, [(((-c₁ * s - c₁)) / (c₂ * s))]⟩⟩,
       ⟨⟨1, 1, [(2 : K)]⟩, ⟨1, -1, [(((-c₂)) / ((3 : K)))]⟩, ⟨1, 2, [((((6 : K) * c₁)) / (c₂ * c₂))]⟩, ⟨1, 0, [(((-c₁)) / (c₂))]⟩⟩,
       ⟨⟨1, 2, [(-(2 : K) * s)]⟩, ⟨1, 3, [(-(9 : K) * c₁)]⟩, ⟨1, 2, [((((2 : K) * s)) / (c₂))]⟩, ⟨1, 3, [((((9 : K) * c₁)) / (c₂))]⟩⟩⟩ := by
  dsimp (config := { zeta := true, beta := true, iota := true, proj := true }) only [B1StepStgCond]
  try generalize h__d5 : (((76 : K) * (s * s) * (v₁ : K)) - ((76 : K) * (s * s) * (v₂ : K)) + ((162 : K) * s * (v₁ : K)) - ((81 : K) * s * (v₂ : K)) - ((81 : K) * s * (v₃ : K)) + ((81 : K) * s) + ((81 : K) * (v₁ : K)) - ((81 : K) * (v₂ : K)) - ((81 : K) * (v₃ : K))) = d__5 at *
  try generalize h__d1 : (((2 : K) * (v₁ : K)) - (v₂ : K) - (v₃ : K) + (1 : K)) = d__1 at *
  try generalize h__d3 : ((v₁ : K) - (v₂ : K) - (v₃ : K)) = d__3 at *
  try generalize h__d4 : (((36 : K) * s) + (19 : K)) = d__4 at *
  try generalize h__d2 : ((v₁ : K) - (v₂ : K)) = d__2 at *
  try generalize h__d6 : (s + (1 : K)) = d__6 at *
  try generalize h__d7 : (s - (2 : K)) = d__7 at *
  try generalize h__d8 : (s - (3 : K)) = d__8 at *
  refine ⟨⟨by omega, by omega, by omega, by omega, by omega, by omega,
      by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
      by omega, by omega, by omega, by omega⟩,
     ⟨by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero (hs_nz3) (hc2))⟩, by b1_jp,
      (by b1_om), by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-2 : K) ≠ 0)) hc1) hs) (mul_ne_zero (hc2) hc2))⟩, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-9 : K) ≠ 0)) hs_nz3) hc1) hc1) (hc2))⟩, by b1_jp,
      (by b1_om), by b1_jp⟩,
     ⟨⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (54 : K) ≠ 0)) hs_nz3) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (54 : K) ≠ 0)) hs_nz3) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (54 : K) ≠ 0)) hs_nz3) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-6 : K) ≠ 0)) hc1) hs_nz3) (hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-6 : K) ≠ 0)) hc1) hs_nz3) (hc2)), by b1_om, by b1_om, by b1_eq⟩,
      by b1_jp,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-9 : K) ≠ 0)) hc1) hc1) (mul_ne_zero (hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩⟩,
     ⟨by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev⟩,
     ⟨by b1_jp, ⟨by b1_om, by b1_om, by b1_om, by b1_zto, by b1_nz_goal hs_nz4⟩, by b1_jp, by b1_jp,
      by b1_jp, (by b1_om), by b1_jp,
      by b1_jp, by b1_jp, (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_zto, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (216 : K) ≠ 0)) hs_nz3) hc1) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2) hc2) hc2))⟩, by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp⟩,
     ⟨⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (108 : K) ≠ 0)) hs_nz3) hc1) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (108 : K) ≠ 0)) hs_nz3) hc1) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (108 : K) ≠ 0)) hs_nz3) hc1) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (by norm_num : (2 : K) ≠ 0), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal mul_ne_zero ((by norm_num : (-2 : K) ≠ 0)) hs, by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero ((by norm_num : (-1 : K) ≠ 0)) hc2) (hc1)), by b1_om, by b1_om, by b1_eq⟩,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp⟩⟩

set_option linter.unusedVariables false in
set_option maxHeartbeats 2400000 in
private theorem c1a_Bp_gt2_R0_cond {K : Type u} [Field K] [CharZero K]
    (v₁ v₂ v₃ : ℤ) {c₁ c₂ s : K}
    (hc1 : c₁ ≠ 0) (hc2 : c₂ ≠ 0) (hs : s ≠ 0)
    (hv2 : 0 ≤ v₂)
    (hlo : 2 * v₂ + 1 < v₁ - v₃)
    (hneq : v₁ ≠ v₂)
    (hha : 2 * v₁ - v₂ - v₃ + 1 ≠ 0)
    (hv_nz1 : (((2 : K) * (v₁ : K)) - (v₂ : K) - (v₃ : K) + (1 : K)) ≠ 0)
    (hv_nz2 : ((v₁ : K) - (v₂ : K)) ≠ 0)
    (hv_nz3 : ((v₁ : K) - (v₂ : K) - (v₃ : K)) ≠ 0)
    (hs_nz1 : (((36 : K) * s) + (19 : K)) ≠ 0)
    (hs_nz2 : (((76 : K) * (s * s) * (v₁ : K)) - ((76 : K) * (s * s) * (v₂ : K)) + ((162 : K) * s * (v₁ : K)) - ((81 : K) * s * (v₂ : K)) - ((81 : K) * s * (v₃ : K)) + ((81 : K) * s) + ((81 : K) * (v₁ : K)) - ((81 : K) * (v₂ : K)) - ((81 : K) * (v₃ : K))) ≠ 0)
    (hs_nz3 : (s + (1 : K)) ≠ 0)
    (hs_nz4 : (s - (2 : K)) ≠ 0)
    (hs_nz5 : (s - (3 : K)) ≠ 0) :
    B1StepStgCond ⟨.XE (.TL), .XR, .XE (.TL), .XL, .XL, .XE (.TR), .XL, .XE (.TE 0), .XR, .XL, .XL, .XL, .XE (.TE 0), .XL, .XL, .XL⟩ (v₁) (v₂) (v₃) (c₁) c₂
      ⟨(-v₃), 0, (-v₂), (-v₂ + v₃ - 1)⟩ ⟨(-v₃), 0, (-v₂), (-v₂ + v₃ - 1)⟩ ⟨(-v₃), 0, (-v₂), (-v₂ + v₃ - 1)⟩
      ⟨⟨4, 0, [(-(2 : K))]⟩, ⟨4, 1, [(-(4 : K) * c₁)]⟩, ⟨4, 0, [(((1 : K)) / (c₂))]⟩, ⟨4, 1, [((((2 : K) * c₁)) / (c₂))]⟩⟩
      ⟨⟨4, 0, [(-(2 : K))]⟩, ⟨4, 1, [(-(6 : K) * c₁)]⟩, ⟨4, 0, [(((1 : K)) / (c₂))]⟩, ⟨4, 1, [((((3 : K) * c₁)) / (c₂))]⟩⟩
      ⟨⟨4, 0, [(-s - (1 : K))]⟩, ⟨4, 1, [(((-(3 : K) * c₁ * s - (3 : K) * c₁)) / (s))]⟩, ⟨4, 0, [((s) / (c₂))]⟩, ⟨4, 1, [((((3 : K) * c₁)) / (c₂))]⟩⟩
      ⟨(-v₃), (v₁ - v₃ + 1), (-v₂), (v₁ - v₂)⟩ ⟨(-v₃), (v₁ + v₂ - v₃ + 2), (-2 * v₂ - 1), (v₁ - v₂)⟩ ⟨(-v₁ - 1), (-v₁ + v₃ - 1), (-v₁ - v₂ + v₃ - 1), (-v₁ - v₂ + 2 * v₃ - 2)⟩
      ⟨⟨4, 1, [(((-(4 : K) * c₁)) / (c₂))]⟩,
       ⟨4, 1, [(((-(6 : K) * c₁)) / (c₂))]⟩,
       ⟨4, 1, [(((-(3 : K) * c₁ * s - (3 : K) * c₁)) / (c₂))]⟩,
       ⟨4, 0, [(4 : K)]⟩,
       ⟨4, 0, [(((-s - (1 : K))) / (c₂)), ((((6 : K) * c₁ * s + (6 : K) * c₁)) / (c₂ * s))]⟩,
       ⟨4, 1, [(((-(6 : K) * c₁)) / (c₂ * c₂))]⟩,
       ⟨4, 1, [((((2 : K) * c₁ * s)) / (c₂ * c₂)), (((-(12 : K) * c₁ * c₁)) / (c₂ * c₂))]⟩,
       ⟨4, 2, [((((9 : K) * c₁ * c₁)) / (c₂ * c₂))]⟩,
       ⟨4, 1, [(((-(8 : K) * c₁ * s - (8 : K) * c₁)) / (c₂))]⟩,
       ⟨4, 3, [(((-(18 : K) * c₁ * c₁ * c₁ * s - (18 : K) * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂))]⟩,
       ⟨4, 3, [((((72 : K) * c₁ * c₁ * c₁)) / (c₂ * c₂))]⟩,
       ⟨4, 2, [(((-(36 : K) * c₁ * c₁ * s - (36 : K) * c₁ * c₁)) / (c₂ * s))]⟩,
       ⟨4, 2, [(((-(12 : K) * c₁ * c₁ * s - (12 : K) * c₁ * c₁)) / (c₂)), (((-(72 : K) * c₁ * c₁ * c₁ * s - (72 : K) * c₁ * c₁ * c₁)) / (c₂ * s))]⟩,
       ⟨4, 3, [(((-(72 : K) * c₁ * c₁ * c₁ * s - (72 : K) * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂))]⟩,
       ⟨4, 1, [((8 : K) * c₁)]⟩,
       ⟨4, 1, [(((-(2 : K) * c₁ * s - (2 : K) * c₁)) / (c₂))]⟩,
       ⟨4, -1, [(((-c₂ * c₂)) / ((6 : K) * c₁)), (((-c₂ * c₂)) / (s))]⟩,
       ⟨4, 1, [((((9 : K) * c₁)) / ((2 : K) * s))]⟩,
       ⟨4, 0, [(1 : K), (((-(6 : K) * c₁)) / (s))]⟩,
       ⟨4, 0, [(1 : K), ((((6 : K) * c₁)) / (s))]⟩,
       ⟨4, 0, [(1 : K), (((-(6 : K) * c₁)) / (s))]⟩,
       ⟨3, 0, [c₁, (((-(6 : K) * (v₁ : K) * c₁ * c₁)) / (s)), ((((18 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ - (18 : K) * (v₁ : K) * c₁ * c₁ * c₁)) / (s * s))]⟩,
       ⟨3, 0, [c₂, (((-(6 : K) * (v₂ : K) * c₁ * c₂)) / (s)), ((((18 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₂ - (18 : K) * (v₂ : K) * c₁ * c₁ * c₂)) / (s * s))]⟩,
       ⟨3, 0, [(1 : K), (((-(6 : K) * (v₃ : K) * c₁)) / (s)), ((((18 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ - (18 : K) * (v₃ : K) * c₁ * c₁)) / (s * s))]⟩,
       ⟨4, 0, [c₁, ((((6 : K) * (v₁ : K) * c₁ * c₁)) / (s)), ((((18 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ - (18 : K) * (v₁ : K) * c₁ * c₁ * c₁)) / (s * s)), ((((36 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ - (108 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ + (72 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁)) / (s * s * s))]⟩,
       ⟨4, 0, [c₂, ((((6 : K) * (v₂ : K) * c₁ * c₂)) / (s)), ((((18 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₂ - (18 : K) * (v₂ : K) * c₁ * c₁ * c₂)) / (s * s)), ((((36 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂ - (108 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂ + (72 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂)) / (s * s * s))]⟩,
       ⟨1, 0, [(1 : K)]⟩,
       ⟨1, 0, [c₁]⟩,
       ⟨4, 0, [c₂, (((-(6 : K) * (v₂ : K) * c₁ * c₂)) / (s)), ((((18 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₂ - (18 : K) * (v₂ : K) * c₁ * c₁ * c₂)) / (s * s)), (((-(36 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂ + (108 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂ - (72 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂)) / (s * s * s))]⟩,
       ⟨4, 0, [(1 : K), (((-(6 : K) * (v₃ : K) * c₁)) / (s)), ((((18 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ - (18 : K) * (v₃ : K) * c₁ * c₁)) / (s * s)), (((-(36 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ + (108 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ - (72 : K) * (v₃ : K) * c₁ * c₁ * c₁)) / (s * s * s))]⟩,
       ⟨3, 0, [(((-c₁ * s - c₁)) / (c₂)), ((((6 : K) * (v₁ : K) * c₁ * c₁ * s + (6 : K) * (v₁ : K) * c₁ * c₁ + (6 : K) * c₁ * c₁ * s + (6 : K) * c₁ * c₁)) / (c₂ * s)), (((-(18 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * s - (18 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ - (18 : K) * (v₁ : K) * c₁ * c₁ * c₁ * s - (18 : K) * (v₁ : K) * c₁ * c₁ * c₁)) / (c₂ * s * s))]⟩,
       ⟨3, 0, [(-s + (3 : K)), ((((6 : K) * (v₂ : K) * c₁ * s + (6 : K) * (v₂ : K) * c₁ - (24 : K) * (v₃ : K) * c₁ + (6 : K) * c₁ * s + (6 : K) * c₁)) / (s)), (((-(18 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * s - (18 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ - (18 : K) * (v₂ : K) * c₁ * c₁ * s - (18 : K) * (v₂ : K) * c₁ * c₁ + (72 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ - (72 : K) * (v₃ : K) * c₁ * c₁)) / (s * s))]⟩,
       ⟨3, 1, [(((-(2 : K) * c₁ * s * s + (4 : K) * c₁ * s + (6 : K) * c₁)) / (c₂)), ((((12 : K) * (v₂ : K) * c₁ * c₁ * s * s + (24 : K) * (v₂ : K) * c₁ * c₁ * s + (12 : K) * (v₂ : K) * c₁ * c₁ - (48 : K) * (v₃ : K) * c₁ * c₁ * s - (48 : K) * (v₃ : K) * c₁ * c₁ + (12 : K) * c₁ * c₁ * s * s + (24 : K) * c₁ * c₁ * s + (12 : K) * c₁ * c₁)) / (c₂ * s)), (((-(36 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * s * s - (72 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * s - (36 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ - (36 : K) * (v₂ : K) * c₁ * c₁ * c₁ * s * s - (72 : K) * (v₂ : K) * c₁ * c₁ * c₁ * s - (36 : K) * (v₂ : K) * c₁ * c₁ * c₁ + (144 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * s + (144 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ - (144 : K) * (v₃ : K) * c₁ * c₁ * c₁ * s - (144 : K) * (v₃ : K) * c₁ * c₁ * c₁)) / (c₂ * s * s))]⟩,
       ⟨4, 1, [(((-(6 : K) * c₁ * c₁)) / (c₂ * c₂)), (((-(36 : K) * (v₁ : K) * c₁ * c₁ * c₁)) / (s * c₂ * c₂)), (((-(108 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ + (108 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * s * s)), (((-(216 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (648 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (432 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * s * s * s))]⟩,
       ⟨4, 1, [(((-(6 : K) * c₁)) / (c₂)), (((-(36 : K) * (v₂ : K) * c₁ * c₁)) / (c₂ * s)), (((-(108 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ + (108 : K) * (v₂ : K) * c₁ * c₁ * c₁)) / (c₂ * s * s)), (((-(216 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (648 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (432 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁)) / (c₂ * s * s * s))]⟩,
       ⟨4, 2, [((((9 : K) * c₁ * c₁)) / (c₂ * c₂)), (((-(54 : K) * (v₃ : K) * c₁ * c₁ * c₁)) / (s * c₂ * c₂)), ((((162 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ - (162 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * s * s)), (((-(324 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (972 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (648 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * s * s * s))]⟩,
       ⟨4, 3, [((((18 : K) * c₁ * c₁ * c₁ * s)) / (c₂ * c₂ * c₂)), (((-(108 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (108 : K) * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂)), ((((324 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (324 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / (s * c₂ * c₂ * c₂)), (((-(648 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (648 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / (s * s * c₂ * c₂ * c₂))]⟩,
       ⟨1, 2, [((((9 : K) * c₁ * c₁)) / (c₂ * c₂))]⟩,
       ⟨4, 4, [((((108 : K) * c₁ * c₁ * c₁ * c₁ * s)) / (c₂ * c₂ * c₂ * c₂)), (((-(648 : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂ * c₂)), (((-(3888 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / (s * c₂ * c₂ * c₂ * c₂)), ((((23328 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / (s * s * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨4, 4, [((((108 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s + (108 : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂ * c₂ * c₂)), ((((648 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s + (648 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (648 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s - (648 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / (s * c₂ * c₂ * c₂ * c₂ * c₂)), ((((1944 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s + (1944 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (3888 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s - (3888 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (1944 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s - (1944 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (1944 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s + (1944 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (1944 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s - (1944 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / (s * s * c₂ * c₂ * c₂ * c₂ * c₂)), ((((3888 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s + (3888 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (11664 : K) * (v₁ : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s - (11664 : K) * (v₁ : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (11664 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s - (11664 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (11664 : K) * (v₁ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s + (11664 : K) * (v₁ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (7776 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s + (7776 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (3888 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s - (3888 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (11664 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s + (11664 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (7776 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s - (7776 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / (s * s * s * c₂ * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨3, 4, [((((324 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s + (324 : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂ * c₂ * c₂)), (((-(1296 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s + (648 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s + (1944 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (648 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s + (1296 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s + (648 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (648 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (3888 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s - (4536 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (648 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s + (648 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / (s * c₂ * c₂ * c₂ * c₂ * c₂)), ((((5832 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s + (5832 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (3888 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s + (7776 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s + (3888 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (3888 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (23328 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s - (27216 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (11664 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s + (9720 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s - (1944 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (1944 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (3888 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s - (1944 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (3888 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (7776 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s - (3888 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (5832 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (7776 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s - (1944 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (1944 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s + (27216 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s + (29160 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (1944 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (19440 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s - (17496 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (3888 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s + (3888 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s)) / (s * s * c₂ * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨4, 5, [(((-(216 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (216 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s)) / (c₂ * c₂ * c₂ * c₂ * c₂)), ((((1296 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s + (1296 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂ * c₂ * c₂)), ((((7776 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s + (7776 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / (s * c₂ * c₂ * c₂ * c₂ * c₂)), (((-(46656 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s - (46656 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / (s * s * c₂ * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨4, 4, [((((108 : K) * c₁ * c₁ * c₁ * c₁ * s + (108 : K) * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂ * c₂)), ((((648 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s + (648 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (648 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s - (648 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / (s * c₂ * c₂ * c₂ * c₂)), ((((1944 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s + (1944 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (3888 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s - (3888 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (1944 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s - (1944 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (1944 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s + (1944 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (1944 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s - (1944 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / (s * s * c₂ * c₂ * c₂ * c₂)), ((((3888 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s + (3888 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (11664 : K) * (v₂ : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s - (11664 : K) * (v₂ : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (11664 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s - (11664 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (11664 : K) * (v₂ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s + (11664 : K) * (v₂ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (7776 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s + (7776 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (3888 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s - (3888 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (11664 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s + (11664 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (7776 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s - (7776 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / (s * s * s * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨4, 4, [((((108 : K) * c₁ * c₁ * c₁ * c₁ * s + (108 : K) * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂ * c₂)), ((((648 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s + (648 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (648 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s - (648 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / (s * c₂ * c₂ * c₂ * c₂)), ((((1944 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s + (1944 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (3888 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s - (3888 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (1944 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s - (1944 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (1944 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s + (1944 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (1944 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s - (1944 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / (s * s * c₂ * c₂ * c₂ * c₂)), ((((3888 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s + (3888 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (11664 : K) * (v₂ : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s - (11664 : K) * (v₂ : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (11664 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s - (11664 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (11664 : K) * (v₂ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s + (11664 : K) * (v₂ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (7776 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s + (7776 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (3888 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s - (3888 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (11664 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s + (11664 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (7776 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s - (7776 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / (s * s * s * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨3, 0, [(-(3 : K)), ((((12 : K) * (v₁ : K) * c₁ * s - (6 : K) * (v₂ : K) * c₁ * s - (6 : K) * (v₂ : K) * c₁ - (6 : K) * (v₃ : K) * c₁ * s + (24 : K) * (v₃ : K) * c₁ + (6 : K) * c₁ * s - (6 : K) * c₁)) / (s)), (((-(72 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * s + (72 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * s - (144 : K) * (v₁ : K) * c₁ * c₁ * s + (18 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * s + (18 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ + (54 : K) * (v₂ : K) * c₁ * c₁ * s + (18 : K) * (v₂ : K) * c₁ * c₁ - (18 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * s - (72 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ + (54 : K) * (v₃ : K) * c₁ * c₁ * s + (72 : K) * (v₃ : K) * c₁ * c₁ - (36 : K) * c₁ * c₁ * s)) / (s * s))]⟩,
       ⟨4, 1, [((2 : K) * s), (-(12 : K) * (v₁ : K) * c₁ + (12 : K) * (v₃ : K) * c₁ - (12 : K) * c₁), ((((36 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ - (72 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ + (108 : K) * (v₁ : K) * c₁ * c₁ - (72 : K) * (v₂ : K) * c₁ * c₁ + (36 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ - (36 : K) * (v₃ : K) * c₁ * c₁)) / (s)), (((-(72 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ + (216 : K) * (v₁ : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ - (432 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ + (432 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ - (216 : K) * (v₁ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ + (432 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ - (360 : K) * (v₁ : K) * c₁ * c₁ * c₁ - (432 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ + (432 : K) * (v₂ : K) * c₁ * c₁ * c₁ + (72 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ - (72 : K) * (v₃ : K) * c₁ * c₁ * c₁)) / (s * s))]⟩,
       ⟨4, 0, [(((-c₂)) / (c₁)), ((((6 : K) * (v₁ : K) * c₂ - (6 : K) * (v₂ : K) * c₂)) / (s)), (((-(18 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₂ + (36 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₂ - (18 : K) * (v₁ : K) * c₁ * c₂ - (18 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₂ + (18 : K) * (v₂ : K) * c₁ * c₂)) / (s * s)), ((((36 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₂ - (108 : K) * (v₁ : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₂ + (108 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₂ + (108 : K) * (v₁ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₂ - (216 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₂ + (72 : K) * (v₁ : K) * c₁ * c₁ * c₂ - (36 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₂ + (108 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₂ - (72 : K) * (v₂ : K) * c₁ * c₁ * c₂)) / (s * s * s))]⟩,
       ⟨1, 0, [(((-(1 : K))) / ((3 : K)))]⟩,
       ⟨1, -1, [(((1 : K)) / ((2 : K) * s))]⟩,
       ⟨3, 0, [(((-c₁)) / (c₂)), (((-(6 : K) * (v₁ : K) * c₁ * c₁ + (6 : K) * (v₂ : K) * c₁ * c₁)) / (c₂ * s)), (((-(18 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ + (36 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ + (18 : K) * (v₁ : K) * c₁ * c₁ * c₁ - (18 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ - (18 : K) * (v₂ : K) * c₁ * c₁ * c₁)) / (c₂ * s * s))]⟩,
       ⟨⟨1, 0, [(((-(4 : K))) / ((3 : K)))]⟩, ⟨1, 0, [((((4 : K) * c₁)) / (s))]⟩, ⟨1, 0, [(((s + (1 : K))) / ((3 : K) * c₂))]⟩, ⟨1, 0, [(((-c₁ * s - c₁)) / (c₂ * s))]⟩⟩,
       ⟨⟨3, 0, [(-(3 : K)), ((((12 : K) * (v₁ : K) * c₁ * s - (6 : K) * (v₂ : K) * c₁ * s - (6 : K) * (v₂ : K) * c₁ - (6 : K) * (v₃ : K) * c₁ * s + (24 : K) * (v₃ : K) * c₁ + (6 : K) * c₁ * s - (6 : K) * c₁)) / (s)), (((-(72 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * s + (72 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * s - (144 : K) * (v₁ : K) * c₁ * c₁ * s + (18 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * s + (18 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ + (54 : K) * (v₂ : K) * c₁ * c₁ * s + (18 : K) * (v₂ : K) * c₁ * c₁ - (18 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * s - (72 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ + (54 : K) * (v₃ : K) * c₁ * c₁ * s + (72 : K) * (v₃ : K) * c₁ * c₁ - (36 : K) * c₁ * c₁ * s)) / (s * s))]⟩, ⟨3, -1, [(((-c₂)) / ((2 : K))), ((((2 : K) * (v₁ : K) * c₁ * c₂ * s - (3 : K) * (v₁ : K) * c₁ * c₂ - (v₂ : K) * c₁ * c₂ * s + (2 : K) * (v₂ : K) * c₁ * c₂ - (v₃ : K) * c₁ * c₂ * s + (4 : K) * (v₃ : K) * c₁ * c₂ + c₁ * c₂ * s - (4 : K) * c₁ * c₂)) / (s)), (((-(9 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₂ - (18 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₂ * s + (12 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₂ + (6 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₂ * s + (24 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₂ - (6 : K) * (v₁ : K) * c₁ * c₁ * c₂ * s - (15 : K) * (v₁ : K) * c₁ * c₁ * c₂ + (9 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₂ * s + (6 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₂ * s - (24 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₂ - (3 : K) * (v₂ : K) * c₁ * c₁ * c₂ * s + (12 : K) * (v₂ : K) * c₁ * c₁ * c₂ - (3 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₂ * s - (12 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₂ + (3 : K) * (v₃ : K) * c₁ * c₁ * c₂ * s + (36 : K) * (v₃ : K) * c₁ * c₁ * c₂ - (6 : K) * c₁ * c₁ * c₂)) / (s * s))]⟩, ⟨3, 1, [(((-(6 : K) * c₁)) / (c₂ * c₂))]⟩, ⟨3, 0, [(((-c₁)) / (c₂)), (((-(6 : K) * (v₁ : K) * c₁ * c₁ + (6 : K) * (v₂ : K) * c₁ * c₁)) / (c₂ * s)), (((-(18 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ + (36 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ + (18 : K) * (v₁ : K) * c₁ * c₁ * c₁ - (18 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ - (18 : K) * (v₂ : K) * c₁ * c₁ * c₁)) / (c₂ * s * s))]⟩⟩,
       ⟨⟨4, 1, [((2 : K) * s), (-(12 : K) * (v₁ : K) * c₁ + (12 : K) * (v₃ : K) * c₁ - (12 : K) * c₁), ((((36 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ - (72 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ + (108 : K) * (v₁ : K) * c₁ * c₁ - (72 : K) * (v₂ : K) * c₁ * c₁ + (36 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ - (36 : K) * (v₃ : K) * c₁ * c₁)) / (s)), (((-(72 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ + (216 : K) * (v₁ : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ - (432 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ + (432 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ - (216 : K) * (v₁ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ + (432 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ - (360 : K) * (v₁ : K) * c₁ * c₁ * c₁ - (432 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ + (432 : K) * (v₂ : K) * c₁ * c₁ * c₁ + (72 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ - (72 : K) * (v₃ : K) * c₁ * c₁ * c₁)) / (s * s))]⟩, ⟨4, 2, [((9 : K) * c₁), (((-(54 : K) * (v₁ : K) * c₁ * c₁ + (54 : K) * (v₃ : K) * c₁ * c₁ - (54 : K) * c₁ * c₁)) / (s)), ((((162 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ - (324 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ + (486 : K) * (v₁ : K) * c₁ * c₁ * c₁ - (324 : K) * (v₂ : K) * c₁ * c₁ * c₁ + (162 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ - (162 : K) * (v₃ : K) * c₁ * c₁ * c₁)) / (s * s)), (((-(324 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ + (972 : K) * (v₁ : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ - (1944 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ + (1944 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (972 : K) * (v₁ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ + (1944 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ - (1620 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ - (1944 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ + (1944 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (324 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ - (324 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁)) / (s * s * s))]⟩, ⟨4, 1, [(((-(2 : K) * s)) / (c₂)), ((((12 : K) * (v₁ : K) * c₁ - (12 : K) * (v₂ : K) * c₁ + (12 : K) * c₁)) / (c₂)), (((-(36 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ + (72 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ - (108 : K) * (v₁ : K) * c₁ * c₁ - (36 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ + (108 : K) * (v₂ : K) * c₁ * c₁)) / (c₂ * s)), ((((72 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ - (216 : K) * (v₁ : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ + (432 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ + (216 : K) * (v₁ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ - (864 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ + (360 : K) * (v₁ : K) * c₁ * c₁ * c₁ - (72 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ + (432 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ - (360 : K) * (v₂ : K) * c₁ * c₁ * c₁)) / (c₂ * s * s))]⟩, ⟨4, 2, [(((-(9 : K) * c₁)) / (c₂)), ((((54 : K) * (v₁ : K) * c₁ * c₁ - (54 : K) * (v₂ : K) * c₁ * c₁)) / (c₂ * s)), (((-(162 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ + (324 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ - (162 : K) * (v₁ : K) * c₁ * c₁ * c₁ - (162 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ + (162 : K) * (v₂ : K) * c₁ * c₁ * c₁)) / (c₂ * s * s)), ((((324 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ - (972 : K) * (v₁ : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (972 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ + (972 : K) * (v₁ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (1944 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (648 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ - (324 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (972 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (648 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁)) / (c₂ * s * s * s))]⟩⟩⟩ := by
  dsimp (config := { zeta := true, beta := true, iota := true, proj := true }) only [B1StepStgCond]
  try generalize h__d5 : (((76 : K) * (s * s) * (v₁ : K)) - ((76 : K) * (s * s) * (v₂ : K)) + ((162 : K) * s * (v₁ : K)) - ((81 : K) * s * (v₂ : K)) - ((81 : K) * s * (v₃ : K)) + ((81 : K) * s) + ((81 : K) * (v₁ : K)) - ((81 : K) * (v₂ : K)) - ((81 : K) * (v₃ : K))) = d__5 at *
  try generalize h__d1 : (((2 : K) * (v₁ : K)) - (v₂ : K) - (v₃ : K) + (1 : K)) = d__1 at *
  try generalize h__d3 : ((v₁ : K) - (v₂ : K) - (v₃ : K)) = d__3 at *
  try generalize h__d4 : (((36 : K) * s) + (19 : K)) = d__4 at *
  try generalize h__d2 : ((v₁ : K) - (v₂ : K)) = d__2 at *
  try generalize h__d6 : (s + (1 : K)) = d__6 at *
  try generalize h__d7 : (s - (2 : K)) = d__7 at *
  try generalize h__d8 : (s - (3 : K)) = d__8 at *
  refine ⟨⟨by omega, by omega, by omega, by omega, by omega, by omega,
      by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
      by omega, by omega, by omega, by omega⟩,
     ⟨by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero ((by norm_num : (-1 : K) ≠ 0)) hs_nz3) (hc2))⟩, by b1_jp,
      (by b1_om), by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (2 : K) ≠ 0)) hc1) hs) (mul_ne_zero (hc2) hc2))⟩, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-12 : K) ≠ 0)) hs_nz3) hc1) hc1) (hc2))⟩, by b1_jp,
      (by b1_om), by b1_jp⟩,
     ⟨⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-72 : K) ≠ 0)) hs_nz3) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-72 : K) ≠ 0)) hs_nz3) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-72 : K) ≠ 0)) hs_nz3) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-8 : K) ≠ 0)) hc1) hs_nz3) (hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-8 : K) ≠ 0)) hc1) hs_nz3) (hc2)), by b1_om, by b1_om, by b1_eq⟩,
      by b1_jp,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (9 : K) ≠ 0)) hc1) hc1) (mul_ne_zero (hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩⟩,
     ⟨by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev⟩,
     ⟨by b1_jp, ⟨by b1_om, by b1_om, by b1_om, by b1_zto, by b1_nz_goal mul_ne_zero ((by norm_num : (-1 : K) ≠ 0)) hs_nz5⟩, by b1_jp, by b1_jp,
      by b1_jp, (by b1_om), by b1_jp,
      by b1_jp, by b1_jp, (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_zto, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (324 : K) ≠ 0)) hs_nz3) hc1) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2) hc2) hc2))⟩, by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp⟩,
     ⟨⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-108 : K) ≠ 0)) hs_nz3) hc1) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-108 : K) ≠ 0)) hs_nz3) hc1) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-108 : K) ≠ 0)) hs_nz3) hc1) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (by norm_num : (-3 : K) ≠ 0), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal mul_ne_zero ((by norm_num : (2 : K) ≠ 0)) hs, by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero ((by norm_num : (-1 : K) ≠ 0)) hc2) (hc1)), by b1_om, by b1_om, by b1_eq⟩,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp⟩⟩

set_option linter.unusedVariables false in
set_option maxHeartbeats 2400000 in
private theorem c1a_Bp_gt2_R1_cond {K : Type u} [Field K] [CharZero K]
    (v₁ v₂ v₃ : ℤ) {c₁ c₂ s : K}
    (hc1 : c₁ ≠ 0) (hc2 : c₂ ≠ 0) (hs : s ≠ 0)
    (hv2 : 0 ≤ v₂)
    (hlo : 2 * v₂ + 1 < v₁ - v₃)
    (hneq : v₁ ≠ v₂)
    (hha : 2 * v₁ - v₂ - v₃ + 1 ≠ 0)
    (hv_nz1 : (((2 : K) * (v₁ : K)) - (v₂ : K) - (v₃ : K) + (1 : K)) ≠ 0)
    (hv_nz2 : ((v₁ : K) - (v₂ : K)) ≠ 0)
    (hv_nz3 : ((v₁ : K) - (v₂ : K) - (v₃ : K)) ≠ 0)
    (hs_nz1 : (((36 : K) * s) + (19 : K)) ≠ 0)
    (hs_nz2 : (((76 : K) * (s * s) * (v₁ : K)) - ((76 : K) * (s * s) * (v₂ : K)) + ((162 : K) * s * (v₁ : K)) - ((81 : K) * s * (v₂ : K)) - ((81 : K) * s * (v₃ : K)) + ((81 : K) * s) + ((81 : K) * (v₁ : K)) - ((81 : K) * (v₂ : K)) - ((81 : K) * (v₃ : K))) ≠ 0)
    (hs_nz3 : (s + (1 : K)) ≠ 0)
    (hs_nz4 : (s - (2 : K)) ≠ 0)
    (hs_nz5 : (s - (3 : K)) ≠ 0) :
    B1StepStgCond ⟨.XE (.TL), .XR, .XE (.TL), .XL, .XL, .XE (.TR), .XL, .XL, .XR, .XL, .XL, .XL, .XE (.TE 1), .XL, .XL, .XL⟩ (v₁) (v₂) (v₃) (c₁) c₂
      ⟨(-v₃), 0, (-v₂), (-v₂ + v₃ - 1)⟩ ⟨(-v₃), 0, (-v₂), (-v₂ + v₃ - 1)⟩ ⟨(-v₁ - 1), (-v₁ + v₃ - 1), (-v₁ - v₂ + v₃ - 1), (-v₁ - v₂ + 2 * v₃ - 2)⟩
      ⟨⟨4, 0, [(-(3 : K))]⟩, ⟨4, 1, [(((-(3 : K) * c₁)) / ((2 : K)))]⟩, ⟨4, 0, [(((2 : K)) / (c₂))]⟩, ⟨4, 1, [((c₁) / (c₂))]⟩⟩
      ⟨⟨4, 0, [(-(4 : K))]⟩, ⟨4, 1, [(((-(4 : K) * c₁)) / ((3 : K)))]⟩, ⟨4, 0, [(((3 : K)) / (c₂))]⟩, ⟨4, 1, [((c₁) / (c₂))]⟩⟩
      ⟨⟨4, 1, [((2 : K) * s), (-(12 : K) * (v₁ : K) * c₁ + (12 : K) * (v₃ : K) * c₁ - (12 : K) * c₁), ((((36 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ - (72 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ + (108 : K) * (v₁ : K) * c₁ * c₁ - (72 : K) * (v₂ : K) * c₁ * c₁ + (36 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ - (36 : K) * (v₃ : K) * c₁ * c₁)) / (s)), (((-(72 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ + (216 : K) * (v₁ : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ - (432 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ + (432 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ - (216 : K) * (v₁ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ + (432 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ - (360 : K) * (v₁ : K) * c₁ * c₁ * c₁ - (432 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ + (432 : K) * (v₂ : K) * c₁ * c₁ * c₁ + (72 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ - (72 : K) * (v₃ : K) * c₁ * c₁ * c₁)) / (s * s))]⟩, ⟨4, 2, [((9 : K) * c₁), (((-(54 : K) * (v₁ : K) * c₁ * c₁ + (54 : K) * (v₃ : K) * c₁ * c₁ - (54 : K) * c₁ * c₁)) / (s)), ((((162 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ - (324 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ + (486 : K) * (v₁ : K) * c₁ * c₁ * c₁ - (324 : K) * (v₂ : K) * c₁ * c₁ * c₁ + (162 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ - (162 : K) * (v₃ : K) * c₁ * c₁ * c₁)) / (s * s)), (((-(324 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ + (972 : K) * (v₁ : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ - (1944 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ + (1944 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (972 : K) * (v₁ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ + (1944 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ - (1620 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ - (1944 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ + (1944 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (324 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ - (324 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁)) / (s * s * s))]⟩, ⟨4, 1, [(((-(2 : K) * s)) / (c₂)), ((((12 : K) * (v₁ : K) * c₁ - (12 : K) * (v₂ : K) * c₁ + (12 : K) * c₁)) / (c₂)), (((-(36 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ + (72 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ - (108 : K) * (v₁ : K) * c₁ * c₁ - (36 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ + (108 : K) * (v₂ : K) * c₁ * c₁)) / (c₂ * s)), ((((72 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ - (216 : K) * (v₁ : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ + (432 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ + (216 : K) * (v₁ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ - (864 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ + (360 : K) * (v₁ : K) * c₁ * c₁ * c₁ - (72 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ + (432 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ - (360 : K) * (v₂ : K) * c₁ * c₁ * c₁)) / (c₂ * s * s))]⟩, ⟨4, 2, [(((-(9 : K) * c₁)) / (c₂)), ((((54 : K) * (v₁ : K) * c₁ * c₁ - (54 : K) * (v₂ : K) * c₁ * c₁)) / (c₂ * s)), (((-(162 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ + (324 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ - (162 : K) * (v₁ : K) * c₁ * c₁ * c₁ - (162 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ + (162 : K) * (v₂ : K) * c₁ * c₁ * c₁)) / (c₂ * s * s)), ((((324 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ - (972 : K) * (v₁ : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (972 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ + (972 : K) * (v₁ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (1944 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (648 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ - (324 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (972 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (648 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁)) / (c₂ * s * s * s))]⟩⟩
      ⟨(v₁ - 2 * v₃ + 1), (2 * v₁ - 2 * v₃ + 2), (-v₂), (v₁ - v₂)⟩ ⟨(-v₁ - 1), (v₁ + v₂ - v₃ + 2), (-v₁ - 2 * v₂ + v₃ - 2), (v₁ - v₂)⟩ ⟨(-2 * v₁ + v₃ - 2), (-2 * v₁ + 2 * v₃ - 2), (-2 * v₁ - v₂ + 2 * v₃ - 2), (-2 * v₁ - v₂ + 3 * v₃ - 3)⟩
      ⟨⟨4, 1, [(((-(3 : K) * c₁)) / (c₂))]⟩,
       ⟨4, 1, [(((-(4 : K) * c₁)) / (c₂))]⟩,
       ⟨4, 3, [(((-(18 : K) * c₁ * s)) / (c₂)), ((((216 : K) * (v₁ : K) * c₁ * c₁ - (108 : K) * (v₂ : K) * c₁ * c₁ - (108 : K) * (v₃ : K) * c₁ * c₁ + (108 : K) * c₁ * c₁)) / (c₂)), (((-(1296 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ + (1296 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ + (1296 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ - (1944 : K) * (v₁ : K) * c₁ * c₁ * c₁ - (324 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ - (648 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ + (1620 : K) * (v₂ : K) * c₁ * c₁ * c₁ - (324 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ + (324 : K) * (v₃ : K) * c₁ * c₁ * c₁)) / (c₂ * s)), ((((5184 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ - (7776 : K) * (v₁ : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (7776 : K) * (v₁ : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ + (15552 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ + (3888 : K) * (v₁ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (7776 : K) * (v₁ : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ - (23328 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (3888 : K) * (v₁ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ - (7776 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ + (6480 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ - (648 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (1944 : K) * (v₂ : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ + (7776 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (1944 : K) * (v₂ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ + (7776 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ - (7128 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (648 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ + (648 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁)) / (c₂ * s * s))]⟩,
       ⟨4, 0, [(12 : K)]⟩,
       ⟨4, 1, [((((4 : K) * s)) / (c₂)), (((-(24 : K) * (v₁ : K) * c₁ + (24 : K) * (v₃ : K) * c₁ - (105 : K) * c₁)) / (c₂)), ((((72 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ - (144 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ + (702 : K) * (v₁ : K) * c₁ * c₁ - (144 : K) * (v₂ : K) * c₁ * c₁ + (72 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ - (558 : K) * (v₃ : K) * c₁ * c₁ + (486 : K) * c₁ * c₁)) / (c₂ * s)), (((-(144 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ + (432 : K) * (v₁ : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ - (2322 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ + (864 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ - (432 : K) * (v₁ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ + (3780 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ - (5094 : K) * (v₁ : K) * c₁ * c₁ * c₁ - (864 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ + (3780 : K) * (v₂ : K) * c₁ * c₁ * c₁ + (144 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ - (1458 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ + (1314 : K) * (v₃ : K) * c₁ * c₁ * c₁)) / (c₂ * s * s))]⟩,
       ⟨4, 2, [((((81 : K) * c₁)) / (c₂ * c₂)), (((-(486 : K) * (v₁ : K) * c₁ * c₁ + (486 : K) * (v₂ : K) * c₁ * c₁)) / (s * c₂ * c₂)), ((((1458 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ - (2916 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ + (1458 : K) * (v₁ : K) * c₁ * c₁ * c₁ + (1458 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ - (1458 : K) * (v₂ : K) * c₁ * c₁ * c₁)) / (c₂ * c₂ * s * s)), (((-(2916 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ + (8748 : K) * (v₁ : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (8748 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ - (8748 : K) * (v₁ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (17496 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (5832 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ + (2916 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (8748 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (5832 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * s * s * s))]⟩,
       ⟨4, 2, [(((-(2 : K) * c₁ * s)) / (c₂ * c₂)), ((((24 : K) * (v₁ : K) * c₁ * c₁ - (24 : K) * (v₂ : K) * c₁ * c₁ + (105 : K) * c₁ * c₁)) / ((2 : K) * c₂ * c₂)), (((-(36 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ + (72 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ - (351 : K) * (v₁ : K) * c₁ * c₁ * c₁ - (36 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ + (351 : K) * (v₂ : K) * c₁ * c₁ * c₁)) / (s * c₂ * c₂)), ((((72 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ - (216 : K) * (v₁ : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (1161 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ + (216 : K) * (v₁ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (2322 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (1089 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ - (72 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (1161 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (1089 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * s * s))]⟩,
       ⟨4, 3, [(((-(9 : K) * c₁ * c₁)) / (c₂ * c₂)), ((((54 : K) * (v₁ : K) * c₁ * c₁ * c₁ - (54 : K) * (v₂ : K) * c₁ * c₁ * c₁)) / (s * c₂ * c₂)), (((-(162 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ + (324 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (162 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ - (162 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (162 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * s * s)), ((((324 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (972 : K) * (v₁ : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (972 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (972 : K) * (v₁ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (1944 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (648 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (324 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (972 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (648 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * s * s * s))]⟩,
       ⟨4, 2, [((((24 : K) * c₁ * s)) / (c₂)), (((-(144 : K) * (v₁ : K) * c₁ * c₁ + (144 : K) * (v₃ : K) * c₁ * c₁ - (144 : K) * c₁ * c₁)) / (c₂)), ((((432 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ - (864 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ + (1296 : K) * (v₁ : K) * c₁ * c₁ * c₁ - (864 : K) * (v₂ : K) * c₁ * c₁ * c₁ + (432 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ - (432 : K) * (v₃ : K) * c₁ * c₁ * c₁)) / (c₂ * s)), (((-(864 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ + (2592 : K) * (v₁ : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ - (5184 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ + (5184 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (2592 : K) * (v₁ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ + (5184 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ - (4320 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ - (5184 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ + (5184 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (864 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ - (864 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁)) / (c₂ * s * s))]⟩,
       ⟨4, 5, [(((-(18 : K) * c₁ * c₁ * c₁ * s)) / (c₂ * c₂ * c₂)), ((((216 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ - (108 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (108 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ + (108 : K) * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂)), (((-(1296 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (1296 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (1296 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (1944 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (324 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (648 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (1620 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (324 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (324 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / (s * c₂ * c₂ * c₂)), ((((5184 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (7776 : K) * (v₁ : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (7776 : K) * (v₁ : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (15552 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (3888 : K) * (v₁ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (7776 : K) * (v₁ : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (23328 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (3888 : K) * (v₁ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (7776 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (6480 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (648 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (1944 : K) * (v₂ : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (7776 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (1944 : K) * (v₂ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (7776 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (7128 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (648 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (648 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / (s * s * c₂ * c₂ * c₂))]⟩,
       ⟨4, 4, [(((-(54 : K) * c₁ * c₁ * c₁)) / (c₂ * c₂)), ((((324 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ - (324 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁)) / (s * c₂ * c₂)), (((-(972 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (1944 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (972 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (972 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (972 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * s * s)), ((((1944 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (5832 : K) * (v₁ : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (5832 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (5832 : K) * (v₁ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (11664 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (3888 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (1944 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (5832 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (3888 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * s * s * s))]⟩,
       ⟨4, 3, [((((108 : K) * c₁ * c₁)) / (c₂)), (((-(648 : K) * (v₁ : K) * c₁ * c₁ * c₁ + (648 : K) * (v₃ : K) * c₁ * c₁ * c₁ - (648 : K) * c₁ * c₁ * c₁)) / (c₂ * s)), ((((1944 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ - (3888 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ + (5832 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ - (3888 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (1944 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ - (1944 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁)) / (c₂ * s * s)), (((-(3888 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (11664 : K) * (v₁ : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (23328 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (23328 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (11664 : K) * (v₁ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (23328 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (19440 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (23328 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (23328 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (3888 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (3888 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / (c₂ * s * s * s))]⟩,
       ⟨4, 3, [((((8 : K) * c₁ * c₁ * s)) / ((3 : K) * c₂)), (((-(16 : K) * (v₁ : K) * c₁ * c₁ * c₁ + (16 : K) * (v₃ : K) * c₁ * c₁ * c₁ + (38 : K) * c₁ * c₁ * c₁)) / (c₂)), ((((48 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ - (96 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ - (180 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ - (96 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (48 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ + (276 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ - (324 : K) * c₁ * c₁ * c₁ * c₁)) / (c₂ * s)), (((-(96 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (288 : K) * (v₁ : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (396 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (576 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (288 : K) * (v₁ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (1368 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (2436 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (576 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (1368 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (96 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (972 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (1068 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / (c₂ * s * s))]⟩,
       ⟨4, 5, [(((-(216 : K) * c₁ * c₁ * c₁ * s)) / (c₂ * c₂ * c₂)), ((((2592 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ - (1296 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (1296 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ + (1296 : K) * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂)), (((-(15552 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (15552 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (15552 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (23328 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (3888 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (7776 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (19440 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (3888 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (3888 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / (s * c₂ * c₂ * c₂)), ((((62208 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (93312 : K) * (v₁ : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (93312 : K) * (v₁ : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (186624 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (46656 : K) * (v₁ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (93312 : K) * (v₁ : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (279936 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (46656 : K) * (v₁ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (93312 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (77760 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (7776 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (23328 : K) * (v₂ : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (93312 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (23328 : K) * (v₂ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (93312 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (85536 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (7776 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (7776 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / (s * s * c₂ * c₂ * c₂))]⟩,
       ⟨4, 1, [((6 : K) * c₁)]⟩,
       ⟨4, 2, [((((2 : K) * c₁ * s)) / (c₂)), (((-(12 : K) * (v₁ : K) * c₁ * c₁ + (12 : K) * (v₃ : K) * c₁ * c₁ - (12 : K) * c₁ * c₁)) / (c₂)), ((((36 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ - (72 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ + (108 : K) * (v₁ : K) * c₁ * c₁ * c₁ - (72 : K) * (v₂ : K) * c₁ * c₁ * c₁ + (36 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ - (36 : K) * (v₃ : K) * c₁ * c₁ * c₁)) / (c₂ * s)), (((-(72 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ + (216 : K) * (v₁ : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ - (432 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ + (432 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (216 : K) * (v₁ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ + (432 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ - (360 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ - (432 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ + (432 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (72 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ - (72 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁)) / (c₂ * s * s))]⟩,
       ⟨4, -2, [(((c₂ * c₂)) / ((81 : K) * c₁)), ((((8 : K) * (v₁ : K) * c₂ * c₂ - (8 : K) * (v₂ : K) * c₂ * c₂ + (27 : K) * c₂ * c₂)) / ((108 : K) * s)), ((((4 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₂ * c₂ - (8 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₂ * c₂ + (23 : K) * (v₁ : K) * c₁ * c₂ * c₂ + (4 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₂ * c₂ - (23 : K) * (v₂ : K) * c₁ * c₂ * c₂)) / ((18 : K) * s * s)), ((((8 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₂ * c₂ - (24 : K) * (v₁ : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₂ * c₂ + (57 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₂ * c₂ + (24 : K) * (v₁ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₂ * c₂ - (114 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₂ * c₂ - (65 : K) * (v₁ : K) * c₁ * c₁ * c₂ * c₂ - (8 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₂ * c₂ + (57 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₂ * c₂ + (65 : K) * (v₂ : K) * c₁ * c₁ * c₂ * c₂)) / ((18 : K) * s * s * s))]⟩,
       ⟨4, 1, [((((9 : K) * c₁)) / ((2 : K) * s))]⟩,
       ⟨4, 0, [(1 : K), (((-(81 : K) * c₁)) / ((4 : K) * s))]⟩,
       ⟨4, 0, [(1 : K), ((((81 : K) * c₁)) / ((4 : K) * s))]⟩,
       ⟨4, 0, [(1 : K), (((-(105 : K) * c₁)) / ((4 : K) * s))]⟩,
       ⟨4, 0, [c₁, (((-(81 : K) * (v₁ : K) * c₁ * c₁)) / ((4 : K) * s)), ((((6561 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ - (6561 : K) * (v₁ : K) * c₁ * c₁ * c₁)) / ((32 : K) * s * s)), (((-(177147 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ + (531441 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ - (354294 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁)) / ((128 : K) * s * s * s))]⟩,
       ⟨4, 0, [c₂, (((-(81 : K) * (v₂ : K) * c₁ * c₂)) / ((4 : K) * s)), ((((6561 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₂ - (6561 : K) * (v₂ : K) * c₁ * c₁ * c₂)) / ((32 : K) * s * s)), (((-(177147 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂ + (531441 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂ - (354294 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂)) / ((128 : K) * s * s * s))]⟩,
       ⟨1, 0, [(1 : K)]⟩,
       ⟨4, 0, [c₁, ((((81 : K) * (v₁ : K) * c₁ * c₁)) / ((4 : K) * s)), ((((6561 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ - (6561 : K) * (v₁ : K) * c₁ * c₁ * c₁)) / ((32 : K) * s * s)), ((((177147 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ - (531441 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ + (354294 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁)) / ((128 : K) * s * s * s))]⟩,
       ⟨4, 0, [c₂, ((((81 : K) * (v₂ : K) * c₁ * c₂)) / ((4 : K) * s)), ((((6561 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₂ - (6561 : K) * (v₂ : K) * c₁ * c₁ * c₂)) / ((32 : K) * s * s)), ((((177147 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂ - (531441 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂ + (354294 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂)) / ((128 : K) * s * s * s))]⟩,
       ⟨1, 0, [(1 : K)]⟩,
       ⟨1, 0, [c₁]⟩,
       ⟨4, 0, [c₂, (((-(105 : K) * (v₂ : K) * c₁ * c₂)) / ((4 : K) * s)), ((((11025 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₂ - (11025 : K) * (v₂ : K) * c₁ * c₁ * c₂)) / ((32 : K) * s * s)), (((-(385875 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂ + (1157625 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂ - (771750 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂)) / ((128 : K) * s * s * s))]⟩,
       ⟨4, 0, [(1 : K), (((-(105 : K) * (v₃ : K) * c₁)) / ((4 : K) * s)), ((((11025 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ - (11025 : K) * (v₃ : K) * c₁ * c₁)) / ((32 : K) * s * s)), (((-(385875 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ + (1157625 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ - (771750 : K) * (v₃ : K) * c₁ * c₁ * c₁)) / ((128 : K) * s * s * s))]⟩,
       ⟨4, 1, [((((4 : K) * c₁ * s)) / (c₂)), (((-(105 : K) * (v₁ : K) * c₁ * c₁ + (24 : K) * (v₃ : K) * c₁ * c₁ - (105 : K) * c₁ * c₁)) / (c₂)), ((((11025 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ - (5040 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ + (16065 : K) * (v₁ : K) * c₁ * c₁ * c₁ - (1152 : K) * (v₂ : K) * c₁ * c₁ * c₁ + (576 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ - (4464 : K) * (v₃ : K) * c₁ * c₁ * c₁ + (3888 : K) * c₁ * c₁ * c₁)) / ((8 : K) * c₂ * s)), (((-(385875 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ + (264600 : K) * (v₁ : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ - (529200 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ + (120960 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (60480 : K) * (v₁ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ + (325080 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ - (143325 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ - (27648 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ + (120960 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (4608 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ - (46656 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ + (42048 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁)) / ((32 : K) * c₂ * s * s))]⟩,
       ⟨4, 1, [((4 : K) * s), (-(24 : K) * (v₁ : K) * c₁ - (81 : K) * (v₂ : K) * c₁ + (24 : K) * (v₃ : K) * c₁ - (105 : K) * c₁), ((((576 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ + (3888 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ - (1152 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ + (5616 : K) * (v₁ : K) * c₁ * c₁ + (6561 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ - (3888 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ + (9297 : K) * (v₂ : K) * c₁ * c₁ + (576 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ - (4464 : K) * (v₃ : K) * c₁ * c₁ + (3888 : K) * c₁ * c₁)) / ((8 : K) * s)), (((-(4608 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ - (46656 : K) * (v₁ : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ + (13824 : K) * (v₁ : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ - (74304 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ - (157464 : K) * (v₁ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ + (93312 : K) * (v₁ : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ - (269784 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ - (13824 : K) * (v₁ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ + (120960 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ - (163008 : K) * (v₁ : K) * c₁ * c₁ * c₁ - (177147 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ + (157464 : K) * (v₂ : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ - (64152 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ - (46656 : K) * (v₂ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ + (176472 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ + (140643 : K) * (v₂ : K) * c₁ * c₁ * c₁ + (4608 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ - (46656 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ + (42048 : K) * (v₃ : K) * c₁ * c₁ * c₁)) / ((32 : K) * s * s))]⟩,
       ⟨4, 3, [(((-(8 : K) * c₁ * s * s)) / (c₂)), ((((96 : K) * (v₁ : K) * c₁ * c₁ * s + (162 : K) * (v₂ : K) * c₁ * c₁ * s - (96 : K) * (v₃ : K) * c₁ * c₁ * s + (258 : K) * c₁ * c₁ * s)) / (c₂)), (((-(2304 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ - (7776 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ + (4608 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ - (13536 : K) * (v₁ : K) * c₁ * c₁ * c₁ - (6561 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ + (7776 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ - (12033 : K) * (v₂ : K) * c₁ * c₁ * c₁ - (2304 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ + (11232 : K) * (v₃ : K) * c₁ * c₁ * c₁ - (8928 : K) * c₁ * c₁ * c₁)) / ((4 : K) * c₂)), ((((36864 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ + (186624 : K) * (v₁ : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (110592 : K) * (v₁ : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ + (352512 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ + (314928 : K) * (v₁ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (373248 : K) * (v₁ : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ + (670896 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (110592 : K) * (v₁ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ - (594432 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ + (595584 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ + (177147 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (314928 : K) * (v₂ : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ + (128304 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (186624 : K) * (v₂ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ - (484272 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ - (66123 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (36864 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ + (241920 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ - (298368 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ + (93312 : K) * c₁ * c₁ * c₁ * c₁)) / ((16 : K) * c₂ * s))]⟩,
       ⟨4, 2, [((((81 : K) * c₁ * c₁)) / (c₂ * c₂)), ((((4617 : K) * (v₁ : K) * c₁ * c₁ * c₁ + (1944 : K) * (v₂ : K) * c₁ * c₁ * c₁)) / ((4 : K) * s * c₂ * c₂)), ((((263169 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ + (221616 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (484785 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ + (46656 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (46656 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁)) / ((32 : K) * c₂ * c₂ * s * s)), ((((5000211 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (6316056 : K) * (v₁ : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (27632745 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (2659392 : K) * (v₁ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (14294232 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (27951318 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (373248 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (1119744 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (746496 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / ((128 : K) * c₂ * c₂ * s * s * s))]⟩,
       ⟨4, 2, [((((81 : K) * c₁)) / (c₂)), (((-(1944 : K) * (v₁ : K) * c₁ * c₁ + (8505 : K) * (v₂ : K) * c₁ * c₁)) / ((4 : K) * c₂ * s)), ((((46656 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ - (408240 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ + (46656 : K) * (v₁ : K) * c₁ * c₁ * c₁ + (893025 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ - (578097 : K) * (v₂ : K) * c₁ * c₁ * c₁)) / ((32 : K) * c₂ * s * s)), (((-(373248 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ + (4898880 : K) * (v₁ : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (1119744 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ - (21432600 : K) * (v₁ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (18773208 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (746496 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ + (31255875 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (60700185 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (29444310 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁)) / ((128 : K) * c₂ * s * s * s))]⟩,
       ⟨4, 3, [(((-(9 : K) * c₁ * c₁)) / (c₂ * c₂)), ((((216 : K) * (v₁ : K) * c₁ * c₁ * c₁ - (216 : K) * (v₂ : K) * c₁ * c₁ * c₁ + (945 : K) * (v₃ : K) * c₁ * c₁ * c₁)) / ((4 : K) * s * c₂ * c₂)), (((-(5184 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ + (10368 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (45360 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ - (5184 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ - (5184 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (45360 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ + (5184 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (99225 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ + (99225 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁)) / ((32 : K) * c₂ * c₂ * s * s)), ((((41472 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (124416 : K) * (v₁ : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (544320 : K) * (v₁ : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (124416 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (124416 : K) * (v₁ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (1088640 : K) * (v₁ : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (248832 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (2381400 : K) * (v₁ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (1837080 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (82944 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (41472 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (544320 : K) * (v₂ : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (124416 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (2381400 : K) * (v₂ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (1837080 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (82944 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (3472875 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (10418625 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (6945750 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / ((128 : K) * c₂ * c₂ * s * s * s))]⟩,
       ⟨4, 5, [((((18 : K) * c₁ * c₁ * c₁ * s)) / (c₂ * c₂ * c₂)), (((-(432 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ - (513 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (945 : K) * c₁ * c₁ * c₁ * c₁)) / ((2 : K) * c₂ * c₂ * c₂)), ((((20736 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (49248 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (101088 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (29241 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (1863 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / ((16 : K) * s * c₂ * c₂ * c₂)), (((-(331776 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (1181952 : K) * (v₁ : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (2674944 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (1403568 : K) * (v₁ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (501552 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (1254528 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (555579 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (3176496 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (4727403 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / ((64 : K) * s * s * c₂ * c₂ * c₂))]⟩,
       ⟨1, 3, [(((-(9 : K) * c₁ * c₁)) / (c₂ * c₂))]⟩,
       ⟨4, 7, [(((-(1458 : K) * c₁ * c₁ * c₁ * c₁ * s)) / (c₂ * c₂ * c₂ * c₂)), ((((52488 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (34992 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (76545 : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / ((2 : K) * c₂ * c₂ * c₂ * c₂)), (((-(1889568 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (2519424 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (6141096 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (839808 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (10714113 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / ((8 : K) * s * c₂ * c₂ * c₂ * c₂)), ((((45349632 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (90699264 : K) * (v₁ : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (243754272 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (60466176 : K) * (v₁ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (801649224 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (76212576 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (13436928 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (426097584 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (597110049 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / ((32 : K) * s * s * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨3, 7, [(((-(1458 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s)) / (c₂ * c₂ * c₂ * c₂ * c₂)), (((-(6561 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (34992 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (59049 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (17496 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / ((2 : K) * c₂ * c₂ * c₂ * c₂ * c₂)), (((-(59049 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (629856 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (1062882 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (3838185 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (1679616 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (5668704 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (3359232 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (4782969 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (4782969 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / ((16 : K) * s * c₂ * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨3, 9, [(((-(236196 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s + (118098 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s + (118098 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s - (118098 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s)) / (c₂ * c₂ * c₂ * c₂ * c₂)), ((((22674816 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (13108878 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (7440174 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (51372630 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (885735 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (1062882 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (28520667 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (1948617 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (10451673 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (12400290 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / ((4 : K) * c₂ * c₂ * c₂ * c₂ * c₂)), (((-(1346671494 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (1101677193 : K) * (v₁ : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (557481609 : K) * (v₁ : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (4272254199 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (285383817 : K) * (v₁ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (256154562 : K) * (v₁ : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (4974287760 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (38795193 : K) * (v₁ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (1027806894 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (3514419333 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (35606547 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (85562001 : K) * (v₂ : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (1207433952 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (98316585 : K) * (v₂ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (990606024 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (3274208001 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (48361131 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (182815704 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (364037085 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (229582512 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / ((16 : K) * s * c₂ * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 9, [(((-(2916 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s)) / (c₂ * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨3, 7, [(((-(1458 : K) * c₁ * c₁ * c₁ * c₁ * s)) / (c₂ * c₂ * c₂ * c₂)), ((((52488 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (94041 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (59049 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (17496 : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / ((2 : K) * c₂ * c₂ * c₂ * c₂)), (((-(3779136 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (13541904 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (8503056 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (3779136 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (12131289 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (15234642 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (10976553 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (4782969 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (4782969 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / ((16 : K) * s * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨3, 7, [(((-(1458 : K) * c₁ * c₁ * c₁ * c₁ * s)) / (c₂ * c₂ * c₂ * c₂)), ((((52488 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (94041 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (59049 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (17496 : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / ((2 : K) * c₂ * c₂ * c₂ * c₂)), (((-(3779136 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (13541904 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (8503056 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (3779136 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (12131289 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (15234642 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (10976553 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (4782969 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (4782969 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / ((16 : K) * s * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨3, 2, [(-(162 : K) * (v₁ : K) * c₁ + (81 : K) * (v₂ : K) * c₁ + (81 : K) * (v₃ : K) * c₁ - (81 : K) * c₁), ((((34020 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ - (3888 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ - (37908 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ + (64152 : K) * (v₁ : K) * c₁ * c₁ - (6561 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ + (3888 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ - (27459 : K) * (v₂ : K) * c₁ * c₁ + (10449 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ - (23571 : K) * (v₃ : K) * c₁ * c₁ + (13122 : K) * c₁ * c₁)) / ((8 : K) * s)), (((-(2140344 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ + (46656 : K) * (v₁ : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ + (3618756 : K) * (v₁ : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ - (6467688 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ + (157464 : K) * (v₁ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ - (93312 : K) * (v₁ : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ + (3647916 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ - (2036826 : K) * (v₁ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ + (5154030 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ - (3825792 : K) * (v₁ : K) * c₁ * c₁ * c₁ + (177147 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ - (157464 : K) * (v₂ : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ + (64152 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ + (46656 : K) * (v₂ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ - (2083482 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ + (2829249 : K) * (v₂ : K) * c₁ * c₁ * c₁ + (381267 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ - (846369 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ + (465102 : K) * (v₃ : K) * c₁ * c₁ * c₁)) / ((32 : K) * s * s))]⟩,
       ⟨1, 2, [(-(2 : K) * s)]⟩,
       ⟨3, 0, [(((-c₂)) / (c₁)), ((((81 : K) * (v₁ : K) * c₂ - (81 : K) * (v₂ : K) * c₂)) / ((4 : K) * s)), (((-(6561 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₂ + (13122 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₂ - (6561 : K) * (v₁ : K) * c₁ * c₂ - (6561 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₂ + (6561 : K) * (v₂ : K) * c₁ * c₂)) / ((32 : K) * s * s))]⟩,
       ⟨1, -2, [(((-(1 : K))) / ((81 : K) * c₁ * (((2 : K) * (v₁ : K)) - (v₂ : K) - (v₃ : K) + (1 : K))))]⟩,
       ⟨1, -2, [(((-(1 : K))) / ((2 : K) * s))]⟩,
       ⟨3, 0, [(((-c₁)) / (c₂)), (((-(81 : K) * (v₁ : K) * c₁ * c₁ + (81 : K) * (v₂ : K) * c₁ * c₁)) / ((4 : K) * c₂ * s)), (((-(6561 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ + (13122 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ + (6561 : K) * (v₁ : K) * c₁ * c₁ * c₁ - (6561 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ - (6561 : K) * (v₂ : K) * c₁ * c₁ * c₁)) / ((32 : K) * c₂ * s * s))]⟩,
       ⟨⟨1, -2, [(((-(4 : K))) / ((27 : K) * c₁ * (((2 : K) * (v₁ : K)) - (v₂ : K) - (v₃ : K) + (1 : K))))]⟩, ⟨1, -1, [(((-(3 : K) * c₁)) / (s))]⟩, ⟨1, -1, [(((-(4 : K) * s)) / ((81 : K) * c₁ * c₂ * (((2 : K) * (v₁ : K)) - (v₂ : K) - (v₃ : K) + (1 : K))))]⟩, ⟨1, 0, [(((-c₁)) / (c₂))]⟩⟩,
       ⟨⟨3, 2, [(-(162 : K) * (v₁ : K) * c₁ + (81 : K) * (v₂ : K) * c₁ + (81 : K) * (v₃ : K) * c₁ - (81 : K) * c₁), ((((34020 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ - (3888 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ - (37908 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ + (64152 : K) * (v₁ : K) * c₁ * c₁ - (6561 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ + (3888 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ - (27459 : K) * (v₂ : K) * c₁ * c₁ + (10449 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ - (23571 : K) * (v₃ : K) * c₁ * c₁ + (13122 : K) * c₁ * c₁)) / ((8 : K) * s)), (((-(2140344 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ + (46656 : K) * (v₁ : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ + (3618756 : K) * (v₁ : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ - (6467688 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ + (157464 : K) * (v₁ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ - (93312 : K) * (v₁ : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ + (3647916 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ - (2036826 : K) * (v₁ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ + (5154030 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ - (3825792 : K) * (v₁ : K) * c₁ * c₁ * c₁ + (177147 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ - (157464 : K) * (v₂ : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ + (64152 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ + (46656 : K) * (v₂ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ - (2083482 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ + (2829249 : K) * (v₂ : K) * c₁ * c₁ * c₁ + (381267 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ - (846369 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ + (465102 : K) * (v₃ : K) * c₁ * c₁ * c₁)) / ((32 : K) * s * s))]⟩, ⟨3, 0, [((2 : K) * (v₁ : K) * c₁ * c₂ - (v₂ : K) * c₁ * c₂ - (v₃ : K) * c₁ * c₂ + c₁ * c₂), (((-(582 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₂ + (258 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₂ - (258 : K) * (v₁ : K) * c₁ * c₁ * c₂ + (291 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₂ + (162 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₂ - (33 : K) * (v₂ : K) * c₁ * c₁ * c₂ - (129 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₂ + (129 : K) * (v₃ : K) * c₁ * c₁ * c₂)) / ((8 : K) * s)), ((((4374 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₂ - (6561 : K) * (v₁ : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂ - (6561 : K) * (v₁ : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₂ - (6561 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₂ + (45621 : K) * (v₁ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂ - (30978 : K) * (v₁ : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₂ + (25938 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂ + (11601 : K) * (v₁ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₂ - (5040 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₂ - (24057 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₂ - (21717 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂ - (4041 : K) * (v₂ : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₂ - (8928 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂ + (12969 : K) * (v₂ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₂ + (1152 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₂ - (333 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂ - (4707 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₂ + (17829 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₂ - (13122 : K) * c₁ * c₁ * c₁ * c₂)) / ((32 : K) * s * s))]⟩, ⟨3, 2, [((((81 : K) * c₁)) / (c₂ * c₂)), (((-(486 : K) * (v₁ : K) * c₁ * c₁ + (486 : K) * (v₂ : K) * c₁ * c₁)) / (s * c₂ * c₂)), ((((1458 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ - (2916 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ + (1458 : K) * (v₁ : K) * c₁ * c₁ * c₁ + (1458 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ - (1458 : K) * (v₂ : K) * c₁ * c₁ * c₁)) / (c₂ * c₂ * s * s))]⟩, ⟨3, 0, [(((-c₁)) / (c₂)), (((-(81 : K) * (v₁ : K) * c₁ * c₁ + (81 : K) * (v₂ : K) * c₁ * c₁)) / ((4 : K) * c₂ * s)), (((-(6561 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ + (13122 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ + (6561 : K) * (v₁ : K) * c₁ * c₁ * c₁ - (6561 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ - (6561 : K) * (v₂ : K) * c₁ * c₁ * c₁)) / ((32 : K) * c₂ * s * s))]⟩⟩,
       ⟨⟨1, 2, [(-(2 : K) * s)]⟩, ⟨1, 3, [(-(9 : K) * c₁)]⟩, ⟨1, 2, [((((2 : K) * s)) / (c₂))]⟩, ⟨1, 3, [((((9 : K) * c₁)) / (c₂))]⟩⟩⟩ := by
  dsimp (config := { zeta := true, beta := true, iota := true, proj := true }) only [B1StepStgCond]
  try generalize h__d5 : (((76 : K) * (s * s) * (v₁ : K)) - ((76 : K) * (s * s) * (v₂ : K)) + ((162 : K) * s * (v₁ : K)) - ((81 : K) * s * (v₂ : K)) - ((81 : K) * s * (v₃ : K)) + ((81 : K) * s) + ((81 : K) * (v₁ : K)) - ((81 : K) * (v₂ : K)) - ((81 : K) * (v₃ : K))) = d__5 at *
  try generalize h__d1 : (((2 : K) * (v₁ : K)) - (v₂ : K) - (v₃ : K) + (1 : K)) = d__1 at *
  try generalize h__d3 : ((v₁ : K) - (v₂ : K) - (v₃ : K)) = d__3 at *
  try generalize h__d4 : (((36 : K) * s) + (19 : K)) = d__4 at *
  try generalize h__d2 : ((v₁ : K) - (v₂ : K)) = d__2 at *
  try generalize h__d6 : (s + (1 : K)) = d__6 at *
  try generalize h__d7 : (s - (2 : K)) = d__7 at *
  try generalize h__d8 : (s - (3 : K)) = d__8 at *
  refine ⟨⟨by omega, by omega, by omega, by omega, by omega, by omega,
      by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
      by omega, by omega, by omega, by omega⟩,
     ⟨by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero ((by norm_num : (4 : K) ≠ 0)) hs) (hc2))⟩, by b1_jp,
      (by b1_om), by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-2 : K) ≠ 0)) hc1) hs) (mul_ne_zero (hc2) hc2))⟩, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (8 : K) ≠ 0)) hs) hc1) hc1) (mul_ne_zero ((by norm_num : (3 : K) ≠ 0)) hc2))⟩, by b1_jp,
      (by b1_om), by b1_jp⟩,
     ⟨⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-216 : K) ≠ 0)) hs) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-216 : K) ≠ 0)) hs) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-216 : K) ≠ 0)) hs) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (24 : K) ≠ 0)) hc1) hs) (hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (24 : K) ≠ 0)) hc1) hs) (hc2)), by b1_om, by b1_om, by b1_eq⟩,
      by b1_jp,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-9 : K) ≠ 0)) hc1) hc1) (mul_ne_zero (hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩⟩,
     ⟨by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev⟩,
     ⟨by b1_jp, (by b1_om), by b1_jp, by b1_jp,
      by b1_jp, (by b1_om), by b1_jp,
      by b1_jp, by b1_jp, (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_zto, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-118098 : K) ≠ 0)) hs) hc1) hc1) hc1) hc1) hc1) hc1) hv_nz1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2) hc2) hc2))⟩, by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp⟩,
     ⟨⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (1458 : K) ≠ 0)) hs) hc1) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (1458 : K) ≠ 0)) hs) hc1) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (1458 : K) ≠ 0)) hs) hc1) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal mul_ne_zero (mul_ne_zero ((by norm_num : (-81 : K) ≠ 0)) hc1) hv_nz1, by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal mul_ne_zero ((by norm_num : (-2 : K) ≠ 0)) hs, by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero ((by norm_num : (-1 : K) ≠ 0)) hc2) (hc1)), by b1_om, by b1_om, by b1_eq⟩,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp⟩⟩

set_option linter.unusedVariables false in
set_option maxHeartbeats 2400000 in
private theorem c1a_Bp_gt2_R2_cond {K : Type u} [Field K] [CharZero K]
    (v₁ v₂ v₃ : ℤ) {c₁ c₂ s : K}
    (hc1 : c₁ ≠ 0) (hc2 : c₂ ≠ 0) (hs : s ≠ 0)
    (hv2 : 0 ≤ v₂)
    (hlo : 2 * v₂ + 1 < v₁ - v₃)
    (hneq : v₁ ≠ v₂)
    (hha : 2 * v₁ - v₂ - v₃ + 1 ≠ 0)
    (hv_nz1 : (((2 : K) * (v₁ : K)) - (v₂ : K) - (v₃ : K) + (1 : K)) ≠ 0)
    (hv_nz2 : ((v₁ : K) - (v₂ : K)) ≠ 0)
    (hv_nz3 : ((v₁ : K) - (v₂ : K) - (v₃ : K)) ≠ 0)
    (hs_nz1 : (((36 : K) * s) + (19 : K)) ≠ 0)
    (hs_nz2 : (((76 : K) * (s * s) * (v₁ : K)) - ((76 : K) * (s * s) * (v₂ : K)) + ((162 : K) * s * (v₁ : K)) - ((81 : K) * s * (v₂ : K)) - ((81 : K) * s * (v₃ : K)) + ((81 : K) * s) + ((81 : K) * (v₁ : K)) - ((81 : K) * (v₂ : K)) - ((81 : K) * (v₃ : K))) ≠ 0)
    (hs_nz3 : (s + (1 : K)) ≠ 0)
    (hs_nz4 : (s - (2 : K)) ≠ 0)
    (hs_nz5 : (s - (3 : K)) ≠ 0) :
    B1StepStgCond ⟨.XE (.TL), .XR, .XE (.TL), .XL, .XL, .XE (.TR), .XL, .XR, .XR, .XR, .XE (.TE 2), .XL, .XL, .XR, .XL, .XR⟩ (v₁) (v₂) (v₃) (c₁) c₂
      ⟨(-v₃), 0, (-v₂), (-v₂ + v₃ - 1)⟩ ⟨(-v₁ - 1), (v₁ + v₂ - v₃ + 2), (-v₁ - 2 * v₂ + v₃ - 2), (v₁ - v₂)⟩ ⟨(-v₃), (v₁ + v₂ - v₃ + 2), (-2 * v₂ - 1), (v₁ - v₂)⟩
      ⟨⟨3, 0, [(-(2 : K))]⟩, ⟨2, 1, [(-(2 : K) * c₁)]⟩, ⟨4, 0, [(((1 : K)) / (c₂))]⟩, ⟨4, 1, [((c₁) / (c₂))]⟩⟩
      ⟨⟨3, 2, [(-(162 : K) * (v₁ : K) * c₁ + (81 : K) * (v₂ : K) * c₁ + (81 : K) * (v₃ : K) * c₁ - (81 : K) * c₁), ((((34020 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ - (3888 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ - (37908 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ + (64152 : K) * (v₁ : K) * c₁ * c₁ - (6561 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ + (3888 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ - (27459 : K) * (v₂ : K) * c₁ * c₁ + (10449 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ - (23571 : K) * (v₃ : K) * c₁ * c₁ + (13122 : K) * c₁ * c₁)) / ((8 : K) * s)), (((-(2140344 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ + (46656 : K) * (v₁ : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ + (3618756 : K) * (v₁ : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ - (6467688 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ + (157464 : K) * (v₁ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ - (93312 : K) * (v₁ : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ + (3647916 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ - (2036826 : K) * (v₁ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ + (5154030 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ - (3825792 : K) * (v₁ : K) * c₁ * c₁ * c₁ + (177147 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ - (157464 : K) * (v₂ : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ + (64152 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ + (46656 : K) * (v₂ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ - (2083482 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ + (2829249 : K) * (v₂ : K) * c₁ * c₁ * c₁ + (381267 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ - (846369 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ + (465102 : K) * (v₃ : K) * c₁ * c₁ * c₁)) / ((32 : K) * s * s))]⟩, ⟨3, 0, [((2 : K) * (v₁ : K) * c₁ * c₂ - (v₂ : K) * c₁ * c₂ - (v₃ : K) * c₁ * c₂ + c₁ * c₂), (((-(582 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₂ + (258 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₂ - (258 : K) * (v₁ : K) * c₁ * c₁ * c₂ + (291 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₂ + (162 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₂ - (33 : K) * (v₂ : K) * c₁ * c₁ * c₂ - (129 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₂ + (129 : K) * (v₃ : K) * c₁ * c₁ * c₂)) / ((8 : K) * s)), ((((4374 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₂ - (6561 : K) * (v₁ : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂ - (6561 : K) * (v₁ : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₂ - (6561 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₂ + (45621 : K) * (v₁ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂ - (30978 : K) * (v₁ : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₂ + (25938 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂ + (11601 : K) * (v₁ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₂ - (5040 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₂ - (24057 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₂ - (21717 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂ - (4041 : K) * (v₂ : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₂ - (8928 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂ + (12969 : K) * (v₂ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₂ + (1152 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₂ - (333 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂ - (4707 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₂ + (17829 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₂ - (13122 : K) * c₁ * c₁ * c₁ * c₂)) / ((32 : K) * s * s))]⟩, ⟨3, 2, [((((81 : K) * c₁)) / (c₂ * c₂)), (((-(486 : K) * (v₁ : K) * c₁ * c₁ + (486 : K) * (v₂ : K) * c₁ * c₁)) / (s * c₂ * c₂)), ((((1458 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ - (2916 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ + (1458 : K) * (v₁ : K) * c₁ * c₁ * c₁ + (1458 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ - (1458 : K) * (v₂ : K) * c₁ * c₁ * c₁)) / (c₂ * c₂ * s * s))]⟩, ⟨3, 0, [(((-c₁)) / (c₂)), (((-(81 : K) * (v₁ : K) * c₁ * c₁ + (81 : K) * (v₂ : K) * c₁ * c₁)) / ((4 : K) * c₂ * s)), (((-(6561 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ + (13122 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ + (6561 : K) * (v₁ : K) * c₁ * c₁ * c₁ - (6561 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ - (6561 : K) * (v₂ : K) * c₁ * c₁ * c₁)) / ((32 : K) * c₂ * s * s))]⟩⟩
      ⟨⟨3, 0, [(-(3 : K)), ((((12 : K) * (v₁ : K) * c₁ * s - (6 : K) * (v₂ : K) * c₁ * s - (6 : K) * (v₂ : K) * c₁ - (6 : K) * (v₃ : K) * c₁ * s + (24 : K) * (v₃ : K) * c₁ + (6 : K) * c₁ * s - (6 : K) * c₁)) / (s)), (((-(72 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * s + (72 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * s - (144 : K) * (v₁ : K) * c₁ * c₁ * s + (18 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * s + (18 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ + (54 : K) * (v₂ : K) * c₁ * c₁ * s + (18 : K) * (v₂ : K) * c₁ * c₁ - (18 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * s - (72 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ + (54 : K) * (v₃ : K) * c₁ * c₁ * s + (72 : K) * (v₃ : K) * c₁ * c₁ - (36 : K) * c₁ * c₁ * s)) / (s * s))]⟩, ⟨3, -1, [(((-c₂)) / ((2 : K))), ((((2 : K) * (v₁ : K) * c₁ * c₂ * s - (3 : K) * (v₁ : K) * c₁ * c₂ - (v₂ : K) * c₁ * c₂ * s + (2 : K) * (v₂ : K) * c₁ * c₂ - (v₃ : K) * c₁ * c₂ * s + (4 : K) * (v₃ : K) * c₁ * c₂ + c₁ * c₂ * s - (4 : K) * c₁ * c₂)) / (s)), (((-(9 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₂ - (18 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₂ * s + (12 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₂ + (6 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₂ * s + (24 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₂ - (6 : K) * (v₁ : K) * c₁ * c₁ * c₂ * s - (15 : K) * (v₁ : K) * c₁ * c₁ * c₂ + (9 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₂ * s + (6 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₂ * s - (24 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₂ - (3 : K) * (v₂ : K) * c₁ * c₁ * c₂ * s + (12 : K) * (v₂ : K) * c₁ * c₁ * c₂ - (3 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₂ * s - (12 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₂ + (3 : K) * (v₃ : K) * c₁ * c₁ * c₂ * s + (36 : K) * (v₃ : K) * c₁ * c₁ * c₂ - (6 : K) * c₁ * c₁ * c₂)) / (s * s))]⟩, ⟨3, 1, [(((-(6 : K) * c₁)) / (c₂ * c₂))]⟩, ⟨3, 0, [(((-c₁)) / (c₂)), (((-(6 : K) * (v₁ : K) * c₁ * c₁ + (6 : K) * (v₂ : K) * c₁ * c₁)) / (c₂ * s)), (((-(18 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ + (36 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ + (18 : K) * (v₁ : K) * c₁ * c₁ * c₁ - (18 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ - (18 : K) * (v₂ : K) * c₁ * c₁ * c₁)) / (c₂ * s * s))]⟩⟩
      ⟨(-v₃), (v₁ - v₂ - v₃), (v₁ - v₂ - v₃ + 1), (2 * v₁ - 2 * v₂ - v₃)⟩ ⟨(-v₁ - 1), (v₁ - v₃ + 1), (-3 * v₂ - 2), (2 * v₁ - 3 * v₂ - v₃ - 1)⟩ ⟨(-2 * v₁ + v₂ + v₃ - 1), (2 * v₂ + 2), (-2 * v₁ + 2 * v₃ - 1), (v₂ + v₃ + 1)⟩
      ⟨⟨3, 1, [(((-(2 : K) * c₁)) / (c₂))]⟩,
       ⟨3, 2, [((((162 : K) * (v₁ : K) * c₁ * c₁ - (81 : K) * (v₂ : K) * c₁ * c₁ - (81 : K) * (v₃ : K) * c₁ * c₁ + (81 : K) * c₁ * c₁)) / (c₂)), (((-(7776 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ - (35478 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ + (24786 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ - (51030 : K) * (v₁ : K) * c₁ * c₁ * c₁ + (19683 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ + (9234 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ + (14337 : K) * (v₂ : K) * c₁ * c₁ * c₁ - (10449 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ + (23571 : K) * (v₃ : K) * c₁ * c₁ * c₁ - (13122 : K) * c₁ * c₁ * c₁)) / ((8 : K) * c₂ * s)), ((((447606 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ + (366687 : K) * (v₁ : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (1079649 : K) * (v₁ : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ + (739935 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ + (2184813 : K) * (v₁ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (2229282 : K) * (v₁ : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ + (4304016 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (1190457 : K) * (v₁ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ - (2713338 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ + (2231469 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ - (1240029 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (59049 : K) * (v₂ : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ - (2288331 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (799713 : K) * (v₂ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ - (357210 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ - (1234926 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (381267 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ + (846369 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ - (465102 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁)) / ((32 : K) * c₂ * s * s))]⟩,
       ⟨3, 0, [((((3 : K) * c₁)) / (c₂)), (((-(12 : K) * (v₁ : K) * c₁ * c₁ * s + (18 : K) * (v₁ : K) * c₁ * c₁ + (6 : K) * (v₂ : K) * c₁ * c₁ * s - (12 : K) * (v₂ : K) * c₁ * c₁ + (6 : K) * (v₃ : K) * c₁ * c₁ * s - (24 : K) * (v₃ : K) * c₁ * c₁ - (6 : K) * c₁ * c₁ * s + (6 : K) * c₁ * c₁)) / (c₂ * s)), ((((54 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ + (108 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * s - (72 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ - (36 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * s - (144 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ + (108 : K) * (v₁ : K) * c₁ * c₁ * c₁ * s - (18 : K) * (v₁ : K) * c₁ * c₁ * c₁ - (54 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * s - (36 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * s + (144 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ - (18 : K) * (v₂ : K) * c₁ * c₁ * c₁ * s + (18 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * s + (72 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ - (54 : K) * (v₃ : K) * c₁ * c₁ * c₁ * s - (72 : K) * (v₃ : K) * c₁ * c₁ * c₁ + (36 : K) * c₁ * c₁ * c₁ * s)) / (c₂ * s * s))]⟩,
       ⟨1, 2, [((324 : K) * (v₁ : K) * c₁ - (162 : K) * (v₂ : K) * c₁ - (162 : K) * (v₃ : K) * c₁ + (162 : K) * c₁)]⟩,
       ⟨1, 0, [(((-(3 : K))) / (c₂))]⟩,
       ⟨3, 2, [((((162 : K) * c₁ * c₁)) / (c₂ * c₂ * c₂))]⟩,
       ⟨3, 2, [(((-(6 : K) * c₁ * c₁)) / (c₂ * c₂ * c₂)), ((((162 : K) * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂))]⟩,
       ⟨3, 0, [(((c₁ * c₁)) / (c₂ * c₂)), ((((105 : K) * (v₁ : K) * c₁ * c₁ * c₁ - (105 : K) * (v₂ : K) * c₁ * c₁ * c₁)) / ((4 : K) * s * c₂ * c₂)), ((((11025 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ - (22050 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (7137 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ + (11025 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (7137 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁)) / ((32 : K) * c₂ * c₂ * s * s))]⟩,
       ⟨3, 3, [(((-(972 : K) * (v₁ : K) * c₁ * c₁ + (486 : K) * (v₂ : K) * c₁ * c₁ + (486 : K) * (v₃ : K) * c₁ * c₁ - (486 : K) * c₁ * c₁)) / (c₂)), ((((15552 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * s + (102060 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ - (15552 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * s - (19440 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ - (15552 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * s - (82620 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ + (15552 : K) * (v₁ : K) * c₁ * c₁ * c₁ * s + (184680 : K) * (v₁ : K) * c₁ * c₁ * c₁ + (3888 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * s - (15795 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ + (7776 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * s - (7776 : K) * (v₂ : K) * c₁ * c₁ * c₁ * s - (82377 : K) * (v₂ : K) * c₁ * c₁ * c₁ + (3888 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * s + (15795 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ - (7776 : K) * (v₃ : K) * c₁ * c₁ * c₁ * s - (51273 : K) * (v₃ : K) * c₁ * c₁ * c₁ + (3888 : K) * c₁ * c₁ * c₁ * s + (35478 : K) * c₁ * c₁ * c₁)) / ((4 : K) * c₂ * s)), (((-(2006208 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * s - (6421032 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ + (1189728 : K) * (v₁ : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s + (956448 : K) * (v₁ : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (3195936 : K) * (v₁ : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s + (7590348 : K) * (v₁ : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ - (4828896 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * s - (18586584 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ + (314928 : K) * (v₁ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s + (472392 : K) * (v₁ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (1376352 : K) * (v₁ : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s - (816480 : K) * (v₁ : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ + (3604176 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s + (12483396 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (1691280 : K) * (v₁ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s - (2844558 : K) * (v₁ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ + (4420656 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s + (8766954 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ - (2729376 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * s - (9937728 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ - (204120 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s + (327321 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (110808 : K) * (v₂ : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s + (204120 : K) * (v₂ : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ - (594864 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s - (624024 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (390744 : K) * (v₂ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s + (204120 : K) * (v₂ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ - (1597968 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s - (4320054 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ + (1207224 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s + (8190315 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (297432 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s + (327321 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ - (1003104 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s - (398763 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ + (1113912 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s - (243486 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ - (408240 : K) * c₁ * c₁ * c₁ * c₁ * s + (314928 : K) * c₁ * c₁ * c₁ * c₁)) / ((16 : K) * c₂ * s * s))]⟩,
       ⟨1, 1, [(((-(3 : K) * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂))]⟩,
       ⟨1, 3, [((((324 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ - (162 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (162 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ + (162 : K) * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂))]⟩,
       ⟨3, 1, [((162 : K) * (v₁ : K) * c₁ * c₁ - (81 : K) * (v₂ : K) * c₁ * c₁ - (81 : K) * (v₃ : K) * c₁ * c₁ + (81 : K) * c₁ * c₁), (((-(5184 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * s + (5184 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * s - (44550 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ + (5184 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * s + (10530 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ - (5184 : K) * (v₁ : K) * c₁ * c₁ * c₁ * s - (36774 : K) * (v₁ : K) * c₁ * c₁ * c₁ - (1296 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * s + (22275 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ - (2592 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * s + (17010 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ + (2592 : K) * (v₂ : K) * c₁ * c₁ * c₁ * s + (6561 : K) * (v₂ : K) * c₁ * c₁ * c₁ - (1296 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * s - (5265 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ + (2592 : K) * (v₃ : K) * c₁ * c₁ * c₁ * s + (13203 : K) * (v₃ : K) * c₁ * c₁ * c₁ - (1296 : K) * c₁ * c₁ * c₁ * s - (7938 : K) * c₁ * c₁ * c₁)) / ((8 : K) * s)), ((((124416 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * s + (354294 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ + (692064 : K) * (v₁ : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s - (531441 : K) * (v₁ : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (520992 : K) * (v₁ : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s - (531441 : K) * (v₁ : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ + (940896 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * s - (531441 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ - (785376 : K) * (v₁ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s + (3287061 : K) * (v₁ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (357696 : K) * (v₁ : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s - (833490 : K) * (v₁ : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ - (260496 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s + (4064904 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (427680 : K) * (v₁ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s + (395361 : K) * (v₁ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ - (1076976 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s - (296946 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ + (649296 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * s + (423549 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ + (204120 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s - (1554957 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (309096 : K) * (v₂ : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s - (961065 : K) * (v₂ : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ - (104976 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s - (1825659 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (5832 : K) * (v₂ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s + (484785 : K) * (v₂ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ + (198288 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s - (524394 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ - (204120 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s - (659502 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (99144 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s - (109107 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ + (303264 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s + (6561 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ - (309096 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s + (491346 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ + (104976 : K) * c₁ * c₁ * c₁ * c₁ * s - (388800 : K) * c₁ * c₁ * c₁ * c₁)) / ((32 : K) * s * s))]⟩,
       ⟨3, 1, [((6 : K) * (v₁ : K) * c₁ * c₁ - (3 : K) * (v₂ : K) * c₁ * c₁ - (3 : K) * (v₃ : K) * c₁ * c₁ + (3 : K) * c₁ * c₁), (((-(192 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * s + (192 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * s - (1650 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ + (192 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * s + (390 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ + (1104 : K) * (v₁ : K) * c₁ * c₁ * c₁ * s - (678 : K) * (v₁ : K) * c₁ * c₁ * c₁ - (48 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * s + (825 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ - (96 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * s + (630 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ - (552 : K) * (v₂ : K) * c₁ * c₁ * c₁ * s - (99 : K) * (v₂ : K) * c₁ * c₁ * c₁ - (48 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * s - (195 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ - (552 : K) * (v₃ : K) * c₁ * c₁ * c₁ * s + (147 : K) * (v₃ : K) * c₁ * c₁ * c₁ + (600 : K) * c₁ * c₁ * c₁ * s + (48 : K) * c₁ * c₁ * c₁)) / ((8 : K) * s)), ((((4608 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * s + (13122 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ + (25632 : K) * (v₁ : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s - (19683 : K) * (v₁ : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (19296 : K) * (v₁ : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s - (19683 : K) * (v₁ : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ - (20736 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * s * s + (23904 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * s - (19683 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ - (29088 : K) * (v₁ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s + (121743 : K) * (v₁ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (13248 : K) * (v₁ : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s - (30870 : K) * (v₁ : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ + (20736 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s * s - (176904 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s + (56502 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (15840 : K) * (v₁ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s + (14643 : K) * (v₁ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ + (20736 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s * s + (13176 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s + (11232 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ - (20736 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * s * s - (133992 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * s - (78363 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ + (7560 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s - (57591 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (11448 : K) * (v₂ : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s - (35595 : K) * (v₂ : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ - (5184 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s * s + (82476 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s - (20592 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (216 : K) * (v₂ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s + (17955 : K) * (v₂ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ - (10368 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s * s + (69912 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s + (16488 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ + (10368 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s * s + (24156 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s - (2367 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (3672 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s - (4041 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ - (5184 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s * s - (12564 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s - (10872 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ + (10368 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s * s + (46836 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s + (54279 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ - (5184 : K) * c₁ * c₁ * c₁ * c₁ * s * s - (30600 : K) * c₁ * c₁ * c₁ * c₁ * s - (39366 : K) * c₁ * c₁ * c₁ * c₁)) / ((32 : K) * s * s))]⟩,
       ⟨3, 3, [(((-(972 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ + (486 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (486 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ - (486 : K) * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂)), ((((15552 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s - (15552 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s + (133650 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (15552 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s - (31590 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (15552 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s + (133650 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (3888 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s - (66825 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (7776 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s - (51030 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (7776 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s - (31347 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (3888 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s + (15795 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (7776 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s - (51273 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (3888 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s + (35478 : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / ((4 : K) * s * c₂ * c₂ * c₂)), (((-(373248 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s - (1062882 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (2076192 : K) * (v₁ : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s + (1594323 : K) * (v₁ : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (1562976 : K) * (v₁ : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s + (1594323 : K) * (v₁ : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (3195936 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s + (1594323 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (2356128 : K) * (v₁ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s - (9861183 : K) * (v₁ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (1073088 : K) * (v₁ : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s + (2500470 : K) * (v₁ : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (1154736 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s - (15402312 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (1283040 : K) * (v₁ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s - (1186083 : K) * (v₁ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (3604176 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s + (1648998 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (2321136 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s - (4478247 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (612360 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s + (4664871 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (927288 : K) * (v₂ : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s + (2883195 : K) * (v₂ : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (221616 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s + (7080777 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (17496 : K) * (v₂ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s - (1454355 : K) * (v₂ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (781488 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s + (2797902 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (798984 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s + (2730834 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (297432 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s + (327321 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (1003104 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s - (398763 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (1113912 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s - (243486 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (408240 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s + (314928 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / ((16 : K) * s * s * c₂ * c₂ * c₂))]⟩,
       ⟨1, 3, [((324 : K) * (v₁ : K) * c₁ * c₁ - (162 : K) * (v₂ : K) * c₁ * c₁ - (162 : K) * (v₃ : K) * c₁ * c₁ + (162 : K) * c₁ * c₁)]⟩,
       ⟨1, 1, [(((-(3 : K) * c₁)) / (c₂))]⟩,
       ⟨3, -2, [(((c₂ * c₂ * c₂)) / ((162 : K) * c₁ * c₁)), ((((4 : K) * c₂ * c₂ * c₂ * s + (3 : K) * c₂ * c₂ * c₂)) / ((24 : K) * c₁ * s)), (((c₂ * c₂ * c₂)) / (s))]⟩,
       ⟨3, -2, [(((-c₂)) / ((6 : K))), (((-(35 : K) * (v₁ : K) * c₁ * c₂ + (35 : K) * (v₂ : K) * c₁ * c₂ - (8 : K) * c₁ * c₂)) / ((8 : K) * s)), (((-(3675 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₂ + (7350 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₂ + (699 : K) * (v₁ : K) * c₁ * c₁ * c₂ - (3675 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₂ - (699 : K) * (v₂ : K) * c₁ * c₁ * c₂)) / ((64 : K) * s * s))]⟩,
       ⟨1, 0, [(1 : K)]⟩,
       ⟨3, 0, [(1 : K), ((((108 : K) * c₁ * s + (81 : K) * c₁)) / ((4 : K) * s)), ((((162 : K) * c₁ * c₁)) / (s))]⟩,
       ⟨3, 0, [(1 : K), (((-(27 : K) * c₁ * s + (6 : K) * c₁)) / (s)), (((-(162 : K) * c₁ * c₁)) / (s))]⟩,
       ⟨1, 0, [c₁]⟩,
       ⟨1, 0, [c₂]⟩,
       ⟨1, 0, [(1 : K)]⟩,
       ⟨3, 0, [c₁, ((((108 : K) * (v₁ : K) * c₁ * c₁ * s + (81 : K) * (v₁ : K) * c₁ * c₁)) / ((4 : K) * s)), ((((11664 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * s * s + (17496 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * s + (6561 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ - (11664 : K) * (v₁ : K) * c₁ * c₁ * c₁ * s * s - (12312 : K) * (v₁ : K) * c₁ * c₁ * c₁ * s - (6561 : K) * (v₁ : K) * c₁ * c₁ * c₁)) / ((32 : K) * s * s))]⟩,
       ⟨3, 0, [c₂, ((((108 : K) * (v₂ : K) * c₁ * c₂ * s + (81 : K) * (v₂ : K) * c₁ * c₂)) / ((4 : K) * s)), ((((11664 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₂ * s * s + (17496 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₂ * s + (6561 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₂ - (11664 : K) * (v₂ : K) * c₁ * c₁ * c₂ * s * s - (12312 : K) * (v₂ : K) * c₁ * c₁ * c₂ * s - (6561 : K) * (v₂ : K) * c₁ * c₁ * c₂)) / ((32 : K) * s * s))]⟩,
       ⟨1, 0, [(1 : K)]⟩,
       ⟨3, 0, [c₁, (((-(27 : K) * (v₁ : K) * c₁ * c₁ * s + (6 : K) * (v₁ : K) * c₁ * c₁)) / (s)), ((((729 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * s * s - (324 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * s + (36 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ - (729 : K) * (v₁ : K) * c₁ * c₁ * c₁ * s * s - (36 : K) * (v₁ : K) * c₁ * c₁ * c₁)) / ((2 : K) * s * s))]⟩,
       ⟨3, 0, [c₂, (((-(27 : K) * (v₂ : K) * c₁ * c₂ * s + (6 : K) * (v₂ : K) * c₁ * c₂)) / (s)), ((((729 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₂ * s * s - (324 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₂ * s + (36 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₂ - (729 : K) * (v₂ : K) * c₁ * c₁ * c₂ * s * s - (36 : K) * (v₂ : K) * c₁ * c₁ * c₂)) / ((2 : K) * s * s))]⟩,
       ⟨1, 0, [(1 : K)]⟩,
       ⟨1, 0, [(((-(3 : K) * c₁)) / (c₂))]⟩,
       ⟨1, 2, [((324 : K) * (v₁ : K) * c₁ - (162 : K) * (v₂ : K) * c₁ - (162 : K) * (v₃ : K) * c₁ + (162 : K) * c₁)]⟩,
       ⟨1, 3, [((((972 : K) * (v₁ : K) * c₁ * c₁ - (486 : K) * (v₂ : K) * c₁ * c₁ - (486 : K) * (v₃ : K) * c₁ * c₁ + (486 : K) * c₁ * c₁)) / (c₂))]⟩,
       ⟨3, 2, [((((162 : K) * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂)), ((((8748 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * s + (6561 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁)) / ((2 : K) * s * c₂ * c₂ * c₂)), ((((944784 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s + (1417176 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s + (531441 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (944784 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (997272 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s - (531441 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / ((16 : K) * s * s * c₂ * c₂ * c₂))]⟩,
       ⟨3, 2, [((((162 : K) * c₁ * c₁)) / (c₂ * c₂)), ((((8748 : K) * (v₂ : K) * c₁ * c₁ * c₁ * s + (6561 : K) * (v₂ : K) * c₁ * c₁ * c₁)) / ((2 : K) * s * c₂ * c₂)), ((((944784 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s * s + (1417176 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s + (531441 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (944784 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s * s - (997272 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s - (531441 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁)) / ((16 : K) * c₂ * c₂ * s * s))]⟩,
       ⟨1, 0, [(((c₁ * c₁)) / (c₂ * c₂))]⟩,
       ⟨3, 2, [(((-(6 : K) * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂ * c₂)), (((-(315 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (324 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s + (243 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (324 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s)) / ((2 : K) * s * c₂ * c₂ * c₂ * c₂)), (((-(33075 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (68040 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s + (51030 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (68040 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s + (21411 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (34992 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (52488 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s - (19683 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (34992 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (52488 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s - (19683 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / ((16 : K) * s * s * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨3, 2, [(((-(6 : K) * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂)), ((((162 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * s - (36 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ + (162 : K) * c₁ * c₁ * c₁ * c₁ * s)) / (s * c₂ * c₂ * c₂)), (((-(2187 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s + (972 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s - (108 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (2187 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s + (972 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s + (108 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / (s * s * c₂ * c₂ * c₂))]⟩,
       ⟨1, 6, [((((708588 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s + (373977 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (708588 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s - (373977 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / (s * c₂ * c₂ * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 3, [(((-(486 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 5, [(((-(157464 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (78732 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (78732 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (78732 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 5, [((((5832 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (2916 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (2916 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (2916 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 3, [(((-(486 : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 3, [((((972 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ - (486 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (486 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ + (486 : K) * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂))]⟩,
       ⟨1, 2, [(-(324 : K) * (v₁ : K) * c₁ + (162 : K) * (v₂ : K) * c₁ + (162 : K) * (v₃ : K) * c₁ - (162 : K) * c₁)]⟩,
       ⟨1, 2, [((12 : K) * (v₁ : K) * c₂ - (6 : K) * (v₂ : K) * c₂ - (6 : K) * (v₃ : K) * c₂ + (6 : K) * c₂)]⟩,
       ⟨1, 0, [((((2 : K) * (v₁ : K) * c₂ * c₂ * c₂ - (v₂ : K) * c₂ * c₂ * c₂ - (v₃ : K) * c₂ * c₂ * c₂ + c₂ * c₂ * c₂)) / (c₁ * c₁))]⟩,
       ⟨1, -2, [(((-(1 : K))) / ((162 : K) * c₁ * (((2 : K) * (v₁ : K)) - (v₂ : K) - (v₃ : K) + (1 : K))))]⟩,
       ⟨1, -2, [(((1 : K)) / ((6 : K) * c₂ * (((2 : K) * (v₁ : K)) - (v₂ : K) - (v₃ : K) + (1 : K))))]⟩,
       ⟨1, 0, [(((c₁ * c₁)) / (c₂ * c₂ * c₂ * (((2 : K) * (v₁ : K)) - (v₂ : K) - (v₃ : K) + (1 : K))))]⟩,
       ⟨⟨1, 0, [(-(1 : K))]⟩, ⟨1, 1, [((((27 : K) * c₁ * c₁)) / (c₂))]⟩, ⟨1, -2, [(((1 : K)) / ((54 : K) * c₁ * c₂ * (((2 : K) * (v₁ : K)) - (v₂ : K) - (v₃ : K) + (1 : K))))]⟩, ⟨1, -1, [(((-c₁)) / ((2 : K) * c₂ * c₂ * (((2 : K) * (v₁ : K)) - (v₂ : K) - (v₃ : K) + (1 : K))))]⟩⟩,
       ⟨⟨1, 2, [(-(324 : K) * (v₁ : K) * c₁ + (162 : K) * (v₂ : K) * c₁ + (162 : K) * (v₃ : K) * c₁ - (162 : K) * c₁)]⟩, ⟨1, 0, [(-c₁)]⟩, ⟨1, 2, [((((162 : K) * c₁ * c₁)) / (c₂ * c₂ * c₂))]⟩, ⟨1, 0, [(((c₁ * c₁)) / (c₂ * c₂ * c₂ * (((2 : K) * (v₁ : K)) - (v₂ : K) - (v₃ : K) + (1 : K))))]⟩⟩,
       ⟨⟨1, 2, [((12 : K) * (v₁ : K) * c₂ - (6 : K) * (v₂ : K) * c₂ - (6 : K) * (v₃ : K) * c₂ + (6 : K) * c₂)]⟩, ⟨1, 0, [(-(2 : K) * (v₁ : K) * c₂ * c₂ + (v₂ : K) * c₂ * c₂ + (v₃ : K) * c₂ * c₂ - c₂ * c₂)]⟩, ⟨1, 2, [(-(12 : K) * (v₁ : K) + (6 : K) * (v₂ : K) + (6 : K) * (v₃ : K) - (6 : K))]⟩, ⟨1, 0, [((2 : K) * (v₁ : K) * c₂ - (v₂ : K) * c₂ - (v₃ : K) * c₂ + c₂)]⟩⟩⟩ := by
  dsimp (config := { zeta := true, beta := true, iota := true, proj := true }) only [B1StepStgCond]
  try generalize h__d5 : (((76 : K) * (s * s) * (v₁ : K)) - ((76 : K) * (s * s) * (v₂ : K)) + ((162 : K) * s * (v₁ : K)) - ((81 : K) * s * (v₂ : K)) - ((81 : K) * s * (v₃ : K)) + ((81 : K) * s) + ((81 : K) * (v₁ : K)) - ((81 : K) * (v₂ : K)) - ((81 : K) * (v₃ : K))) = d__5 at *
  try generalize h__d1 : (((2 : K) * (v₁ : K)) - (v₂ : K) - (v₃ : K) + (1 : K)) = d__1 at *
  try generalize h__d3 : ((v₁ : K) - (v₂ : K) - (v₃ : K)) = d__3 at *
  try generalize h__d4 : (((36 : K) * s) + (19 : K)) = d__4 at *
  try generalize h__d2 : ((v₁ : K) - (v₂ : K)) = d__2 at *
  try generalize h__d6 : (s + (1 : K)) = d__6 at *
  try generalize h__d7 : (s - (2 : K)) = d__7 at *
  try generalize h__d8 : (s - (3 : K)) = d__8 at *
  refine ⟨⟨by omega, by omega, by omega, by omega, by omega, by omega,
      by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
      by omega, by omega, by omega, by omega⟩,
     ⟨by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero ((by norm_num : (-3 : K) ≠ 0)) (hc2))⟩, by b1_jp,
      (by b1_om), by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-6 : K) ≠ 0)) hc1) hc1) (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2))⟩, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (3 : K) ≠ 0)) hc1) hc1) hv_nz1⟩, by b1_jp,
      (by b1_om), by b1_jp⟩,
     ⟨⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-486 : K) ≠ 0)) hc1) hc1) hc1) hc1) hv_nz1) (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-486 : K) ≠ 0)) hc1) hc1) hc1) hc1) hv_nz1) (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-486 : K) ≠ 0)) hc1) hc1) hc1) hc1) hv_nz1) (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-486 : K) ≠ 0)) hc1) hc1) hv_nz1) (hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-486 : K) ≠ 0)) hc1) hc1) hv_nz1) (hc2)), by b1_om, by b1_om, by b1_eq⟩,
      by b1_jp,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (hc1) hc1) (mul_ne_zero (hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩⟩,
     ⟨by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev⟩,
     ⟨by b1_jp, (by b1_om), by b1_jp, by b1_jp,
      by b1_jp, (by b1_om), by b1_jp,
      by b1_jp, by b1_jp, (by b1_om), by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_zto, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (19683 : K) ≠ 0)) hv_nz2) hc1) hc1) hc1) hc1) hc1) hc1) hc1) hc1) hs_nz1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hs) hc2) hc2) hc2) hc2) hc2) hc2))⟩, by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp⟩,
     ⟨⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (486 : K) ≠ 0)) hc1) hc1) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (486 : K) ≠ 0)) hc1) hc1) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (486 : K) ≠ 0)) hc1) hc1) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal mul_ne_zero (mul_ne_zero ((by norm_num : (-162 : K) ≠ 0)) hc1) hv_nz1, by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal mul_ne_zero (mul_ne_zero ((by norm_num : (6 : K) ≠ 0)) hc2) hv_nz1, by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2) hv_nz1) (mul_ne_zero (hc1) hc1)), by b1_om, by b1_om, by b1_eq⟩,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp⟩⟩

set_option linter.unusedVariables false in
set_option maxHeartbeats 2400000 in
private theorem c1a_Bp_gt2_R3_cond {K : Type u} [Field K] [CharZero K]
    (v₁ v₂ v₃ : ℤ) {c₁ c₂ s : K}
    (hc1 : c₁ ≠ 0) (hc2 : c₂ ≠ 0) (hs : s ≠ 0)
    (hv2 : 0 ≤ v₂)
    (hlo : 2 * v₂ + 1 < v₁ - v₃)
    (hneq : v₁ ≠ v₂)
    (hha : 2 * v₁ - v₂ - v₃ + 1 ≠ 0)
    (hv_nz1 : (((2 : K) * (v₁ : K)) - (v₂ : K) - (v₃ : K) + (1 : K)) ≠ 0)
    (hv_nz2 : ((v₁ : K) - (v₂ : K)) ≠ 0)
    (hv_nz3 : ((v₁ : K) - (v₂ : K) - (v₃ : K)) ≠ 0)
    (hs_nz1 : (((36 : K) * s) + (19 : K)) ≠ 0)
    (hs_nz2 : (((76 : K) * (s * s) * (v₁ : K)) - ((76 : K) * (s * s) * (v₂ : K)) + ((162 : K) * s * (v₁ : K)) - ((81 : K) * s * (v₂ : K)) - ((81 : K) * s * (v₃ : K)) + ((81 : K) * s) + ((81 : K) * (v₁ : K)) - ((81 : K) * (v₂ : K)) - ((81 : K) * (v₃ : K))) ≠ 0)
    (hs_nz3 : (s + (1 : K)) ≠ 0)
    (hs_nz4 : (s - (2 : K)) ≠ 0)
    (hs_nz5 : (s - (3 : K)) ≠ 0) :
    B1StepStgCond ⟨.XE (.TL), .XR, .XE (.TL), .XL, .XL, .XE (.TR), .XL, .XE (.TE 0), .XL, .XL, .XE (.TE 0), .XL, .XR, .XL, .XL, .XL⟩ (v₁) (v₂) (v₃) (c₁) c₂
      ⟨(-v₃), (v₁ - v₂ - v₃), (v₁ - v₂ - v₃ + 1), (2 * v₁ - 2 * v₂ - v₃)⟩ ⟨(v₁ - 2 * v₃ + 1), (2 * v₁ - 2 * v₃ + 2), (-v₂), (v₁ - v₂)⟩ ⟨(-v₃), (v₁ - v₃ + 1), (-v₂), (v₁ - v₂)⟩
      ⟨⟨1, 0, [(-(1 : K))]⟩, ⟨1, 1, [((((27 : K) * c₁ * c₁)) / (c₂))]⟩, ⟨1, -2, [(((1 : K)) / ((54 : K) * c₁ * c₂ * (((2 : K) * (v₁ : K)) - (v₂ : K) - (v₃ : K) + (1 : K))))]⟩, ⟨1, -1, [(((-c₁)) / ((2 : K) * c₂ * c₂ * (((2 : K) * (v₁ : K)) - (v₂ : K) - (v₃ : K) + (1 : K))))]⟩⟩
      ⟨⟨1, -2, [(((-(4 : K))) / ((27 : K) * c₁ * (((2 : K) * (v₁ : K)) - (v₂ : K) - (v₃ : K) + (1 : K))))]⟩, ⟨1, -1, [(((-(3 : K) * c₁)) / (s))]⟩, ⟨1, -1, [(((-(4 : K) * s)) / ((81 : K) * c₁ * c₂ * (((2 : K) * (v₁ : K)) - (v₂ : K) - (v₃ : K) + (1 : K))))]⟩, ⟨1, 0, [(((-c₁)) / (c₂))]⟩⟩
      ⟨⟨1, 0, [(((-(4 : K))) / ((3 : K)))]⟩, ⟨1, 0, [((((4 : K) * c₁)) / (s))]⟩, ⟨1, 0, [(((s + (1 : K))) / ((3 : K) * c₂))]⟩, ⟨1, 0, [(((-c₁ * s - c₁)) / (c₂ * s))]⟩⟩
      ⟨(v₁ - v₂ - 2 * v₃), (2 * v₁ - v₂ - 2 * v₃ + 1), (v₁ - 2 * v₂ - v₃), (2 * v₁ - 2 * v₂ - v₃)⟩ ⟨(v₂ - v₃ + 1), (v₁ + v₂ - v₃ + 2), (v₁ - 2 * v₂ - v₃), (2 * v₁ - 2 * v₂ - v₃)⟩ ⟨(-v₃), (v₂ + 1), (-v₂), v₃⟩
      ⟨⟨1, -1, [((c₁) / ((2 : K) * c₂ * c₂ * (((2 : K) * (v₁ : K)) - (v₂ : K) - (v₃ : K) + (1 : K))))]⟩,
       ⟨1, -2, [(((4 : K)) / ((27 : K) * c₂ * (((2 : K) * (v₁ : K)) - (v₂ : K) - (v₃ : K) + (1 : K))))]⟩,
       ⟨1, 0, [((((4 : K) * c₁ * s + (4 : K) * c₁)) / ((3 : K) * c₂ * s))]⟩,
       ⟨1, -2, [(((4 : K)) / ((27 : K) * c₁ * (((2 : K) * (v₁ : K)) - (v₂ : K) - (v₃ : K) + (1 : K))))]⟩,
       ⟨1, -2, [(((-(2 : K))) / ((81 : K) * c₁ * c₂ * (((2 : K) * (v₁ : K)) - (v₂ : K) - (v₃ : K) + (1 : K))))]⟩,
       ⟨1, -1, [(((-(4 : K) * s - (4 : K))) / ((81 : K) * c₂ * c₂ * (((2 : K) * (v₁ : K)) - (v₂ : K) - (v₃ : K) + (1 : K))))]⟩,
       ⟨1, -1, [(((-c₁ * s - c₁)) / ((6 : K) * c₂ * c₂ * c₂ * (((2 : K) * (v₁ : K)) - (v₂ : K) - (v₃ : K) + (1 : K))))]⟩,
       ⟨1, 0, [(((c₁ * c₁ * s + c₁ * c₁)) / (s * c₂ * c₂))]⟩,
       ⟨1, -3, [(((8 : K)) / ((81 : K) * c₂ * c₂ * (((2 : K) * (v₁ : K)) - (v₂ : K) - (v₃ : K) + (1 : K)) * (((2 : K) * (v₁ : K)) - (v₂ : K) - (v₃ : K) + (1 : K))))]⟩,
       ⟨1, -1, [((((2 : K) * c₁ * c₁ * c₁ * s + (2 : K) * c₁ * c₁ * c₁)) / ((3 : K) * s * c₂ * c₂ * c₂ * c₂ * (((2 : K) * (v₁ : K)) - (v₂ : K) - (v₃ : K) + (1 : K))))]⟩,
       ⟨1, -1, [(((-(4 : K) * c₁ * c₁ * c₁ * s - (4 : K) * c₁ * c₁ * c₁)) / (s * c₂ * c₂ * c₂ * (((2 : K) * (v₁ : K)) - (v₂ : K) - (v₃ : K) + (1 : K))))]⟩,
       ⟨1, -2, [(((-(16 : K) * c₁)) / ((27 : K) * c₂ * s * (((2 : K) * (v₁ : K)) - (v₂ : K) - (v₃ : K) + (1 : K))))]⟩,
       ⟨1, -2, [((((2 : K) * c₁ * c₁)) / (s * c₂ * c₂ * (((2 : K) * (v₁ : K)) - (v₂ : K) - (v₃ : K) + (1 : K))))]⟩,
       ⟨1, -3, [((((8 : K) * c₁ * c₁ * s + (8 : K) * c₁ * c₁)) / ((81 : K) * s * c₂ * c₂ * c₂ * c₂ * (((2 : K) * (v₁ : K)) - (v₂ : K) - (v₃ : K) + (1 : K)) * (((2 : K) * (v₁ : K)) - (v₂ : K) - (v₃ : K) + (1 : K))))]⟩,
       ⟨1, -1, [(((-(4 : K) * c₁)) / (c₂ * (((2 : K) * (v₁ : K)) - (v₂ : K) - (v₃ : K) + (1 : K))))]⟩,
       ⟨1, -1, [((((2 : K) * c₁)) / ((3 : K) * c₂ * c₂ * (((2 : K) * (v₁ : K)) - (v₂ : K) - (v₃ : K) + (1 : K))))]⟩,
       ⟨1, 1, [(((-(162 : K) * (v₁ : K) * c₂ * c₂ + (81 : K) * (v₂ : K) * c₂ * c₂ + (81 : K) * (v₃ : K) * c₂ * c₂ - (81 : K) * c₂ * c₂)) / ((4 : K) * (s + (1 : K))))]⟩,
       ⟨1, 1, [(((-(12 : K) * (v₁ : K) * c₁ * c₂ + (6 : K) * (v₂ : K) * c₁ * c₂ + (6 : K) * (v₃ : K) * c₁ * c₂ - (6 : K) * c₁ * c₂)) / (s))]⟩,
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
       ⟨1, -2, [(((-(2 : K))) / ((81 : K) * c₂ * (((2 : K) * (v₁ : K)) - (v₂ : K) - (v₃ : K) + (1 : K))))]⟩,
       ⟨1, -2, [(((10 : K)) / ((81 : K) * c₁ * (((2 : K) * (v₁ : K)) - (v₂ : K) - (v₃ : K) + (1 : K))))]⟩,
       ⟨1, -3, [(((-(20 : K))) / ((243 : K) * c₂ * c₂ * (((2 : K) * (v₁ : K)) - (v₂ : K) - (v₃ : K) + (1 : K)) * (((2 : K) * (v₁ : K)) - (v₂ : K) - (v₃ : K) + (1 : K))))]⟩,
       ⟨1, -1, [(((-(4 : K) * c₁ * s - (4 : K) * c₁)) / ((81 : K) * c₂ * c₂ * (((2 : K) * (v₁ : K)) - (v₂ : K) - (v₃ : K) + (1 : K))))]⟩,
       ⟨1, 0, [(1 : K)]⟩,
       ⟨1, 0, [(((c₁ * c₁ * s + c₁ * c₁)) / (s * c₂ * c₂))]⟩,
       ⟨1, -1, [(((-c₁ * c₁ * c₁ * s * s - (2 : K) * c₁ * c₁ * c₁ * s - c₁ * c₁ * c₁)) / ((6 : K) * s * c₂ * c₂ * c₂ * c₂ * (((2 : K) * (v₁ : K)) - (v₂ : K) - (v₃ : K) + (1 : K))))]⟩,
       ⟨1, 0, [(((c₁ * c₁ * s + c₁ * c₁)) / (s * c₂ * c₂))]⟩,
       ⟨1, -1, [((((19 : K) * c₁ * c₁ * c₁ * s * s + (38 : K) * c₁ * c₁ * c₁ * s + (19 : K) * c₁ * c₁ * c₁)) / ((162 : K) * s * c₂ * c₂ * c₂ * c₂ * (((2 : K) * (v₁ : K)) - (v₂ : K) - (v₃ : K) + (1 : K))))]⟩,
       ⟨1, -2, [(((-(8 : K) * c₁ * c₁ * c₁ * c₁ * s * s - (16 : K) * c₁ * c₁ * c₁ * c₁ * s - (8 : K) * c₁ * c₁ * c₁ * c₁)) / ((243 : K) * s * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ * (((2 : K) * (v₁ : K)) - (v₂ : K) - (v₃ : K) + (1 : K)) * (((2 : K) * (v₁ : K)) - (v₂ : K) - (v₃ : K) + (1 : K))))]⟩,
       ⟨1, -3, [((((19 : K) * c₁ * c₁ * c₁ * s * s + (38 : K) * c₁ * c₁ * c₁ * s + (19 : K) * c₁ * c₁ * c₁)) / ((6561 : K) * s * c₂ * c₂ * c₂ * c₂ * c₂ * (((2 : K) * (v₁ : K)) - (v₂ : K) - (v₃ : K) + (1 : K)) * (((2 : K) * (v₁ : K)) - (v₂ : K) - (v₃ : K) + (1 : K))))]⟩,
       ⟨1, -2, [((((19 : K) * c₁ * c₁ * c₁ * c₁ * s * s + (38 : K) * c₁ * c₁ * c₁ * c₁ * s + (19 : K) * c₁ * c₁ * c₁ * c₁)) / ((243 : K) * s * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ * (((2 : K) * (v₁ : K)) - (v₂ : K) - (v₃ : K) + (1 : K)) * (((2 : K) * (v₁ : K)) - (v₂ : K) - (v₃ : K) + (1 : K))))]⟩,
       ⟨1, -1, [((((2 : K) * c₁ * c₁ * c₁ * s + (2 : K) * c₁ * c₁ * c₁)) / ((3 : K) * s * c₂ * c₂ * c₂ * c₂ * (((2 : K) * (v₁ : K)) - (v₂ : K) - (v₃ : K) + (1 : K))))]⟩,
       ⟨1, -1, [((((2 : K) * c₁ * c₁ * c₁ * s + (2 : K) * c₁ * c₁ * c₁)) / ((3 : K) * s * c₂ * c₂ * c₂ * c₂ * (((2 : K) * (v₁ : K)) - (v₂ : K) - (v₃ : K) + (1 : K))))]⟩,
       ⟨1, -1, [((((19 : K) * c₂)) / ((216 : K) * c₁))]⟩,
       ⟨1, 0, [(((19 : K)) / ((8 : K)))]⟩,
       ⟨1, 1, [((((162 : K) * (v₁ : K) * c₂ * c₂ - (81 : K) * (v₂ : K) * c₂ * c₂ - (81 : K) * (v₃ : K) * c₂ * c₂ + (81 : K) * c₂ * c₂)) / ((4 : K) * c₁ * (s + (1 : K))))]⟩,
       ⟨1, 1, [((((216 : K) * c₁)) / ((19 : K) * c₂))]⟩,
       ⟨1, 0, [(((8 : K)) / ((19 : K)))]⟩,
       ⟨1, -1, [((((4 : K) * c₁ * s + (4 : K) * c₁)) / ((81 : K) * c₂ * c₂ * (((2 : K) * (v₁ : K)) - (v₂ : K) - (v₃ : K) + (1 : K))))]⟩,
       ⟨⟨1, -1, [(((32 : K)) / ((19 : K) * c₂ * (((2 : K) * (v₁ : K)) - (v₂ : K) - (v₃ : K) + (1 : K))))]⟩, ⟨1, -1, [(((-(32 : K) * c₁)) / ((19 : K) * c₂ * (((2 : K) * (v₁ : K)) - (v₂ : K) - (v₃ : K) + (1 : K))))]⟩, ⟨1, -1, [(((-(16 : K))) / ((57 : K) * c₂ * c₂ * (((2 : K) * (v₁ : K)) - (v₂ : K) - (v₃ : K) + (1 : K))))]⟩, ⟨1, -1, [((((16 : K) * c₁)) / ((57 : K) * c₂ * c₂ * (((2 : K) * (v₁ : K)) - (v₂ : K) - (v₃ : K) + (1 : K))))]⟩⟩,
       ⟨⟨1, -1, [((((19 : K) * c₂)) / ((216 : K) * c₁))]⟩, ⟨1, -1, [(((-(19 : K) * c₂)) / ((216 : K)))]⟩, ⟨1, -1, [(((-(4 : K) * s - (4 : K))) / ((81 : K) * c₂ * c₂ * (((2 : K) * (v₁ : K)) - (v₂ : K) - (v₃ : K) + (1 : K))))]⟩, ⟨1, -1, [((((4 : K) * c₁ * s + (4 : K) * c₁)) / ((81 : K) * c₂ * c₂ * (((2 : K) * (v₁ : K)) - (v₂ : K) - (v₃ : K) + (1 : K))))]⟩⟩,
       ⟨⟨1, 0, [(((19 : K)) / ((8 : K)))]⟩, ⟨1, 1, [(((-(114 : K) * (v₁ : K) * c₁ * c₂ + (57 : K) * (v₂ : K) * c₁ * c₂ + (57 : K) * (v₃ : K) * c₁ * c₂ - (57 : K) * c₁ * c₂)) / ((4 : K) * s))]⟩, ⟨1, 0, [(((-(27 : K))) / ((8 : K) * c₂))]⟩, ⟨1, 1, [((((162 : K) * (v₁ : K) * c₁ - (81 : K) * (v₂ : K) * c₁ - (81 : K) * (v₃ : K) * c₁ + (81 : K) * c₁)) / ((4 : K) * s))]⟩⟩⟩ := by
  dsimp (config := { zeta := true, beta := true, iota := true, proj := true }) only [B1StepStgCond]
  try generalize h__d5 : (((76 : K) * (s * s) * (v₁ : K)) - ((76 : K) * (s * s) * (v₂ : K)) + ((162 : K) * s * (v₁ : K)) - ((81 : K) * s * (v₂ : K)) - ((81 : K) * s * (v₃ : K)) + ((81 : K) * s) + ((81 : K) * (v₁ : K)) - ((81 : K) * (v₂ : K)) - ((81 : K) * (v₃ : K))) = d__5 at *
  try generalize h__d1 : (((2 : K) * (v₁ : K)) - (v₂ : K) - (v₃ : K) + (1 : K)) = d__1 at *
  try generalize h__d3 : ((v₁ : K) - (v₂ : K) - (v₃ : K)) = d__3 at *
  try generalize h__d4 : (((36 : K) * s) + (19 : K)) = d__4 at *
  try generalize h__d2 : ((v₁ : K) - (v₂ : K)) = d__2 at *
  try generalize h__d6 : (s + (1 : K)) = d__6 at *
  try generalize h__d7 : (s - (2 : K)) = d__7 at *
  try generalize h__d8 : (s - (3 : K)) = d__8 at *
  refine ⟨⟨by omega, by omega, by omega, by omega, by omega, by omega,
      by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
      by omega, by omega, by omega, by omega⟩,
     ⟨by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero ((by norm_num : (-2 : K) ≠ 0)) (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (81 : K) ≠ 0)) hc1) hc2) hv_nz1))⟩, by b1_jp,
      (by b1_om), by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-1 : K) ≠ 0)) hc1) hs_nz3) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (6 : K) ≠ 0)) hc2) hc2) hc2) hv_nz1))⟩, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (2 : K) ≠ 0)) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (hs) hc2) hc2) hv_nz1))⟩, by b1_jp,
      (by b1_om), by b1_jp⟩,
     ⟨⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (8 : K) ≠ 0)) hs_nz3) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (81 : K) ≠ 0)) hs) hc2) hc2) hc2) hc2) hv_nz1) hv_nz1)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (8 : K) ≠ 0)) hs_nz3) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (81 : K) ≠ 0)) hs) hc2) hc2) hc2) hc2) hv_nz1) hv_nz1)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (8 : K) ≠ 0)) hs_nz3) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (81 : K) ≠ 0)) hs) hc2) hc2) hc2) hc2) hv_nz1) hv_nz1)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero ((by norm_num : (8 : K) ≠ 0)) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (81 : K) ≠ 0)) hc2) hc2) hv_nz1) hv_nz1)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero ((by norm_num : (8 : K) ≠ 0)) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (81 : K) ≠ 0)) hc2) hc2) hv_nz1) hv_nz1)), by b1_om, by b1_om, by b1_eq⟩,
      by b1_jp,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (hs_nz3) hc1) hc1) (mul_ne_zero (mul_ne_zero (hs) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩⟩,
     ⟨by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev⟩,
     ⟨by b1_jp, ⟨by b1_om, by b1_om, by b1_om, by b1_zto, by b1_nz_goal (div_ne_zero ((by norm_num : (10 : K) ≠ 0)) (mul_ne_zero (mul_ne_zero ((by norm_num : (81 : K) ≠ 0)) hc1) hv_nz1))⟩, by b1_jp, by b1_jp,
      by b1_jp, (by b1_om), by b1_jp,
      by b1_jp, by b1_jp, (by b1_om), by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_zto, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (19 : K) ≠ 0)) hs_nz3) hs_nz3) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (162 : K) ≠ 0)) hs) hc2) hc2) hc2) hc2) hv_nz1))⟩, by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp⟩,
     ⟨⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (8 : K) ≠ 0)) hs_nz3) hs_nz3) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (243 : K) ≠ 0)) hs) hc2) hc2) hc2) hc2) hc2) hc2) hv_nz1) hv_nz1)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (8 : K) ≠ 0)) hs_nz3) hs_nz3) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (243 : K) ≠ 0)) hs) hc2) hc2) hc2) hc2) hc2) hc2) hv_nz1) hv_nz1)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (8 : K) ≠ 0)) hs_nz3) hs_nz3) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (243 : K) ≠ 0)) hs) hc2) hc2) hc2) hc2) hc2) hc2) hv_nz1) hv_nz1)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero ((by norm_num : (19 : K) ≠ 0)) hc2) (mul_ne_zero ((by norm_num : (216 : K) ≠ 0)) hc1)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero ((by norm_num : (19 : K) ≠ 0)) ((by norm_num : (8 : K) ≠ 0))), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (81 : K) ≠ 0)) hc2) hc2) hv_nz1) (mul_ne_zero (mul_ne_zero ((by norm_num : (4 : K) ≠ 0)) hc1) hs_nz3)), by b1_om, by b1_om, by b1_eq⟩,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp⟩⟩

set_option maxHeartbeats 1600000 in
theorem classB1_c1a_Bp_gt2_norm {K : Type u} [Field K] [CharZero K]
    {F₀ F₁ F₂ F₃ : RatFunc K} {v₁ v₂ v₃ : ℤ} {c₁ c₂ : K}
    (hc1 : c₁ ≠ 0) (hc2 : c₂ ≠ 0)
    (hF₀ : HasOrdVal F₀ 0 1) (hF₁ : HasOrdVal F₁ v₁ c₁)
    (hF₂ : HasOrdVal F₂ v₂ c₂) (hF₃ : HasOrdVal F₃ v₃ 1)
    (hv2 : 0 ≤ v₂) (hlo : 2 * v₂ + 1 < v₁ - v₃) (hneq : v₁ ≠ v₂) (hha : 2 * v₁ - v₂ - v₃ + 1 ≠ 0) :
    B1NormGoal F₀ F₁ F₂ F₃ := by
  have hv_nz1 : (((2 : K) * (v₁ : K)) - (v₂ : K) - (v₃ : K) + (1 : K)) ≠ 0 := by
    have heq : (((2 : K) * (v₁ : K)) - (v₂ : K) - (v₃ : K) + (1 : K)) = (((((2 : ℤ) * v₁) - v₂ - v₃ + (1 : ℤ)) : ℤ) : K) := by first | rfl | (push_cast; ring)
    rw [heq]; exact Int.cast_ne_zero.mpr (by omega)
  have hv_nz2 : ((v₁ : K) - (v₂ : K)) ≠ 0 := by
    have heq : ((v₁ : K) - (v₂ : K)) = (((v₁ - v₂) : ℤ) : K) := by first | rfl | (push_cast; ring)
    rw [heq]; exact Int.cast_ne_zero.mpr (by omega)
  have hv_nz3 : ((v₁ : K) - (v₂ : K) - (v₃ : K)) ≠ 0 := by
    have heq : ((v₁ : K) - (v₂ : K) - (v₃ : K)) = (((v₁ - v₂ - v₃) : ℤ) : K) := by first | rfl | (push_cast; ring)
    rw [heq]; exact Int.cast_ne_zero.mpr (by omega)
  let sP0 : Polynomial K := polyOfList [(19 : K), (36 : K)]
  let sP1 : Polynomial K := polyOfList [(((81 : K) * (v₁ : K)) - ((81 : K) * (v₂ : K)) - ((81 : K) * (v₃ : K))), (((162 : K) * (v₁ : K)) - ((81 : K) * (v₂ : K)) - ((81 : K) * (v₃ : K)) + (81 : K)), (((76 : K) * (v₁ : K)) - ((76 : K) * (v₂ : K)))]
  let sP2 : Polynomial K := polyOfList [(1 : K), (1 : K)]
  let sP3 : Polynomial K := polyOfList [(-2 : K), (1 : K)]
  let sP4 : Polynomial K := polyOfList [(-3 : K), (1 : K)]
  obtain ⟨s, hs, hs_all⟩ := exists_ne_zero_eval_ne_zero [sP0, sP1, sP2, sP3, sP4] (by
    intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl
    · exact poly_ne_zero_of_coeff 0 (by rw [polyOfList_coeff]; dsimp [listCoeff, List.getD]; exact (by norm_num : (19 : K) ≠ 0))
    · exact poly_ne_zero_of_coeff 0 (by rw [polyOfList_coeff]; dsimp [listCoeff, List.getD]; exact (by have h_fac : (((81 : K) * (v₁ : K)) - ((81 : K) * (v₂ : K)) - ((81 : K) * (v₃ : K))) = (81 : K) * ((v₁ : K) - (v₂ : K) - (v₃ : K)) := (by ring); rw [h_fac]; exact mul_ne_zero ((by norm_num : (81 : K) ≠ 0)) hv_nz3 : (((81 : K) * (v₁ : K)) - ((81 : K) * (v₂ : K)) - ((81 : K) * (v₃ : K))) ≠ 0))
    · exact poly_ne_zero_of_coeff 0 (by rw [polyOfList_coeff]; dsimp [listCoeff, List.getD]; exact (by norm_num : (1 : K) ≠ 0))
    · exact poly_ne_zero_of_coeff 0 (by rw [polyOfList_coeff]; dsimp [listCoeff, List.getD]; exact (by norm_num : (-2 : K) ≠ 0))
    · exact poly_ne_zero_of_coeff 0 (by rw [polyOfList_coeff]; dsimp [listCoeff, List.getD]; exact (by norm_num : (-3 : K) ≠ 0))
  )
  have hs_nz1 : (((36 : K) * s) + (19 : K)) ≠ 0 := by
    have hev := hs_all sP0 (by simp)
    convert hev using 1; simp only [sP0, polyOfList, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_zero]; ring
  have hs_nz2 : (((76 : K) * (s * s) * (v₁ : K)) - ((76 : K) * (s * s) * (v₂ : K)) + ((162 : K) * s * (v₁ : K)) - ((81 : K) * s * (v₂ : K)) - ((81 : K) * s * (v₃ : K)) + ((81 : K) * s) + ((81 : K) * (v₁ : K)) - ((81 : K) * (v₂ : K)) - ((81 : K) * (v₃ : K))) ≠ 0 := by
    have hev := hs_all sP1 (by simp)
    convert hev using 1; simp only [sP1, polyOfList, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_zero]; ring
  have hs_nz3 : (s + (1 : K)) ≠ 0 := by
    have hev := hs_all sP2 (by simp)
    convert hev using 1; simp only [sP2, polyOfList, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_zero]; ring
  have hs_nz4 : (s - (2 : K)) ≠ 0 := by
    have hev := hs_all sP3 (by simp)
    convert hev using 1; simp only [sP3, polyOfList, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_zero]; ring
  have hs_nz5 : (s - (3 : K)) ≠ 0 := by
    have hev := hs_all sP4 (by simp)
    convert hev using 1; simp only [sP4, polyOfList, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_zero]; ring
  have hcM0 := c1a_Bp_gt2_M0_cond v₁ v₂ v₃ hc1 hc2 hs hv2 hlo hneq hha hv_nz1 hv_nz2 hv_nz3 hs_nz1 hs_nz2 hs_nz3 hs_nz4 hs_nz5
  have hM0 := mkB1CurveBlockA_xtK hF₀ hF₁ hF₂ hF₃ 4 (by b1_om) (-v₂) (-v₂ + v₃ - 1) 1 (by b1_om) 0 1
    (C_k := (((1 : K)) / (c₂))) (D_k := ((c₁) / (c₂))) (div_ne_zero ((by norm_num : (1 : K) ≠ 0)) (hc2)) (div_ne_zero (hc1) (hc2)) (.XL) (.XE (.TE 0)) hcM0.1 hcM0.2.1
    (-v₃) 0 _ _ (by b1_om) (by b1_om) hcM0.2.2.1 hcM0.2.2.2
  have hcM1 := c1a_Bp_gt2_M1_cond v₁ v₂ v₃ hc1 hc2 hs hv2 hlo hneq hha hv_nz1 hv_nz2 hv_nz3 hs_nz1 hs_nz2 hs_nz3 hs_nz4 hs_nz5
  have hM1 := mkB1CurveBlockA_xtK hF₀ hF₁ hF₂ hF₃ 4 (by b1_om) (-v₂) (-v₂ + v₃ - 1) 1 (by b1_om) 0 1
    (C_k := (((2 : K)) / (c₂))) (D_k := ((c₁) / (c₂))) (div_ne_zero ((by norm_num : (2 : K) ≠ 0)) (hc2)) (div_ne_zero (hc1) (hc2)) (.XL) (.XE (.TE 0)) hcM1.1 hcM1.2.1
    (-v₃) 0 _ _ (by b1_om) (by b1_om) hcM1.2.2.1 hcM1.2.2.2
  have hcM2 := c1a_Bp_gt2_M2_cond v₁ v₂ v₃ hc1 hc2 hs hv2 hlo hneq hha hv_nz1 hv_nz2 hv_nz3 hs_nz1 hs_nz2 hs_nz3 hs_nz4 hs_nz5
  have hM2 := mkB1CurveBlockA_xtK hF₀ hF₁ hF₂ hF₃ 4 (by b1_om) (-v₂) (-v₂ + v₃ - 1) 1 (by b1_om) 0 1
    (C_k := (((1 : K)) / (c₂))) (D_k := ((((2 : K) * c₁)) / (c₂))) (div_ne_zero ((by norm_num : (1 : K) ≠ 0)) (hc2)) (div_ne_zero ((by have h_fac : ((2 : K) * c₁) = (2 : K) * c₁ := (by ring); rw [h_fac]; exact mul_ne_zero ((by norm_num : (2 : K) ≠ 0)) hc1 : ((2 : K) * c₁) ≠ 0)) (hc2)) (.XL) (.XE (.TE 0)) hcM2.1 hcM2.2.1
    (-v₃) 0 _ _ (by b1_om) (by b1_om) hcM2.2.2.1 hcM2.2.2.2
  have hcM3 := c1a_Bp_gt2_M3_cond v₁ v₂ v₃ hc1 hc2 hs hv2 hlo hneq hha hv_nz1 hv_nz2 hv_nz3 hs_nz1 hs_nz2 hs_nz3 hs_nz4 hs_nz5
  have hM3 := mkB1CurveBlockA_xtK hF₀ hF₁ hF₂ hF₃ 4 (by b1_om) (-v₂) (-v₂ + v₃ - 1) 1 (by b1_om) 0 1
    (C_k := (((3 : K)) / (c₂))) (D_k := ((c₁) / (c₂))) (div_ne_zero ((by norm_num : (3 : K) ≠ 0)) (hc2)) (div_ne_zero (hc1) (hc2)) (.XL) (.XE (.TE 0)) hcM3.1 hcM3.2.1
    (-v₃) 0 _ _ (by b1_om) (by b1_om) hcM3.2.2.1 hcM3.2.2.2
  have hcM4 := c1a_Bp_gt2_M4_cond v₁ v₂ v₃ hc1 hc2 hs hv2 hlo hneq hha hv_nz1 hv_nz2 hv_nz3 hs_nz1 hs_nz2 hs_nz3 hs_nz4 hs_nz5
  have hM4 := mkB1CurveBlockA_xtK hF₀ hF₁ hF₂ hF₃ 4 (by b1_om) (-v₂) (-v₂ + v₃ - 1) 1 (by b1_om) 0 1
    (C_k := (((1 : K)) / (c₂))) (D_k := ((((3 : K) * c₁)) / (c₂))) (div_ne_zero ((by norm_num : (1 : K) ≠ 0)) (hc2)) (div_ne_zero ((by have h_fac : ((3 : K) * c₁) = (3 : K) * c₁ := (by ring); rw [h_fac]; exact mul_ne_zero ((by norm_num : (3 : K) ≠ 0)) hc1 : ((3 : K) * c₁) ≠ 0)) (hc2)) (.XL) (.XE (.TE 0)) hcM4.1 hcM4.2.1
    (-v₃) 0 _ _ (by b1_om) (by b1_om) hcM4.2.2.1 hcM4.2.2.2
  have hcM5 := c1a_Bp_gt2_M5_cond v₁ v₂ v₃ hc1 hc2 hs hv2 hlo hneq hha hv_nz1 hv_nz2 hv_nz3 hs_nz1 hs_nz2 hs_nz3 hs_nz4 hs_nz5
  have hM5 := mkB1CurveBlockA_xtK hF₀ hF₁ hF₂ hF₃ 4 (by b1_om) (-v₂) (-v₂ + v₃ - 1) 1 (by b1_om) 0 1
    (C_k := ((s) / (c₂))) (D_k := ((((3 : K) * c₁)) / (c₂))) (div_ne_zero (hs) (hc2)) (div_ne_zero ((by have h_fac : ((3 : K) * c₁) = (3 : K) * c₁ := (by ring); rw [h_fac]; exact mul_ne_zero ((by norm_num : (3 : K) ≠ 0)) hc1 : ((3 : K) * c₁) ≠ 0)) (hc2)) (.XL) (.XE (.TE 0)) hcM5.1 hcM5.2.1
    (-v₃) 0 _ _ (by b1_om) (by b1_om) hcM5.2.2.1 hcM5.2.2.2
  have hL0 := b1_step_ord_xt_staged hF₀ hF₁ hF₂ hF₃ hM0.2.2 hM1.2.2 hM2.2.2 _ _ _ _ _ (c1a_Bp_gt2_L0_cond v₁ v₂ v₃ hc1 hc2 hs hv2 hlo hneq hha hv_nz1 hv_nz2 hv_nz3 hs_nz1 hs_nz2 hs_nz3 hs_nz4 hs_nz5)
  have hL1 := b1_step_ord_xt_staged hF₀ hF₁ hF₂ hF₃ hL0.2.1 hM3.2.2 hM4.2.2 _ _ _ _ _ (c1a_Bp_gt2_L1_cond v₁ v₂ v₃ hc1 hc2 hs hv2 hlo hneq hha hv_nz1 hv_nz2 hv_nz3 hs_nz1 hs_nz2 hs_nz3 hs_nz4 hs_nz5)
  have hL2 := b1_step_ord_xt_staged hF₀ hF₁ hF₂ hF₃ hL0.2.2.1 hL1.2.2.1 hM5.2.2 _ _ _ _ _ (c1a_Bp_gt2_L2_cond v₁ v₂ v₃ hc1 hc2 hs hv2 hlo hneq hha hv_nz1 hv_nz2 hv_nz3 hs_nz1 hs_nz2 hs_nz3 hs_nz4 hs_nz5)
  have hL3 := b1_step_ord_xt_staged hF₀ hF₁ hF₂ hF₃ hL0.2.2.2 hL1.2.2.2 hL2.2.2.2 _ _ _ _ _ (c1a_Bp_gt2_L3_cond v₁ v₂ v₃ hc1 hc2 hs hv2 hlo hneq hha hv_nz1 hv_nz2 hv_nz3 hs_nz1 hs_nz2 hs_nz3 hs_nz4 hs_nz5)
  have hR0 := b1_step_ord_xt_staged hF₀ hF₁ hF₂ hF₃ hM2.2.2 hM4.2.2 hM5.2.2 _ _ _ _ _ (c1a_Bp_gt2_R0_cond v₁ v₂ v₃ hc1 hc2 hs hv2 hlo hneq hha hv_nz1 hv_nz2 hv_nz3 hs_nz1 hs_nz2 hs_nz3 hs_nz4 hs_nz5)
  have hR1 := b1_step_ord_xt_staged hF₀ hF₁ hF₂ hF₃ hM1.2.2 hM3.2.2 hR0.2.2.2 _ _ _ _ _ (c1a_Bp_gt2_R1_cond v₁ v₂ v₃ hc1 hc2 hs hv2 hlo hneq hha hv_nz1 hv_nz2 hv_nz3 hs_nz1 hs_nz2 hs_nz3 hs_nz4 hs_nz5)
  have hR2 := b1_step_ord_xt_staged hF₀ hF₁ hF₂ hF₃ hM0.2.2 hR1.2.2.1 hR0.2.2.1 _ _ _ _ _ (c1a_Bp_gt2_R2_cond v₁ v₂ v₃ hc1 hc2 hs hv2 hlo hneq hha hv_nz1 hv_nz2 hv_nz3 hs_nz1 hs_nz2 hs_nz3 hs_nz4 hs_nz5)
  have hR3 := b1_step_ord_xt_staged hF₀ hF₁ hF₂ hF₃ hR2.2.1 hR1.2.1 hR0.2.1 _ _ _ _ _ (c1a_Bp_gt2_R3_cond v₁ v₂ v₃ hc1 hc2 hs hv2 hlo hneq hha hv_nz1 hv_nz2 hv_nz3 hs_nz1 hs_nz2 hs_nz3 hs_nz4 hs_nz5)
  refine finish_xt_chamber ⟨hM0.1, hM0.2.1⟩ ⟨hM1.1, hM1.2.1⟩ ⟨hM2.1, hM2.2.1⟩
    ⟨hM3.1, hM3.2.1⟩ ⟨hM4.1, hM4.2.1⟩ ⟨hM5.1, hM5.2.1⟩
    hL0.1 hL1.1 hL2.1 hL3.1 hR0.1 hR1.1 hR2.1 hR3.1 1 1 0 ?_
  simp only [leftPath, rightPath, step₁₂₃, step₁₂₄, step₁₃₄, step₂₃₄, onTriple, readTriple,
    Function.update_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Fin.isValue, Fin.reduceEq, ↓reduceIte]
  exact pgl2_of_ord_neK hL2.2.1 hR3.2.2.1 1 0 (by dsimp; omega)

end IntegrableSystems.Simplex.ThreeFold.ClassB1GenA2
