module

public import IntegrableSystems.Simplex.ThreeFold.ClassB1Staged

@[expose] public section

namespace IntegrableSystems.Simplex.ThreeFold.ClassB1GenAH2a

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
private theorem cHA_Bp_mid_M0_cond {K : Type u} [Field K] [CharZero K]
    (v₁ v₂ v₃ : ℤ) {c₁ c₂ s : K}
    (hc1 : c₁ ≠ 0) (hc2 : c₂ ≠ 0) (hs : s ≠ 0)
    (hv1 : v₁ ≤ -2)
    (hv2 : v₂ = 2 * v₁ - v₃ + 1)
    (hcmp : v₃ < 3 * v₁ + 3)
    (hv_nz1 : ((v₁ : K) - (v₃ : K) + (1 : K)) ≠ 0)
    (hv_nz2 : ((v₁ : K) + (1 : K)) ≠ 0)
    (hs_nz1 : (((36 : K) * s) + (19 : K)) ≠ 0)
    (hs_nz2 : (((76 : K) * (s * s) * (v₁ : K)) - ((76 : K) * (s * s) * (v₃ : K)) + ((76 : K) * (s * s)) + ((81 : K) * (v₁ : K)) + (81 : K)) ≠ 0)
    (hs_nz3 : (s + (1 : K)) ≠ 0)
    (hs_nz4 : (s - (2 : K)) ≠ 0)
    (hs_nz5 : (s - (3 : K)) ≠ 0) :
    XTCondQ (.XL) (-v₂ + v₃ - 1) ((v₁) * 1 + (-v₂)) ⟨5, 1, [((c₁) / (c₂))]⟩ ⟨5, 0, [(c₁) * ((((1 : K)) / (c₂)))]⟩ ∧
    XTCondQ (.XE (.TE 0)) (match (.XL : XTMode) with | .XL => (-v₂ + v₃ - 1) | .XR => (v₁) * 1 + (-v₂) | .XE _ => (-v₂ + v₃ - 1)) ((2 * v₁ - v₃ + 1) * 1 + (-v₂) + (-v₂ + v₃ - 1))
      (xtAddJ (.XL) ⟨5, 1, [((c₁) / (c₂))]⟩ ⟨5, 0, [(c₁) * ((((1 : K)) / (c₂)))]⟩) ⟨5, 0 + 1, [c₂ * ((((1 : K)) / (c₂))) * (((c₁) / (c₂)))]⟩ ∧
    JPDivOK (jpNeg (xtAddJ (.XE (.TE 0)) (xtAddJ (.XL) ⟨5, 1, [((c₁) / (c₂))]⟩ ⟨5, 0, [(c₁) * ((((1 : K)) / (c₂)))]⟩) ⟨5, 0 + 1, [c₂ * ((((1 : K)) / (c₂))) * (((c₁) / (c₂)))]⟩)) ⟨5, 1, [((c₁) / (c₂))]⟩ ⟨3, 0, [(-(2 : K))]⟩ ∧
    JPDivOK (jpMul ⟨3, 0, [(-(2 : K))]⟩ ⟨5, 1, [((c₁) / (c₂))]⟩) ⟨5, 0, [(((1 : K)) / (c₂))]⟩ ⟨2, 1, [(-(2 : K) * c₁)]⟩ := by
  try generalize h__d4 : (((76 : K) * (s * s) * (v₁ : K)) - ((76 : K) * (s * s) * (v₃ : K)) + ((76 : K) * (s * s)) + ((81 : K) * (v₁ : K)) + (81 : K)) = d__4 at *
  try generalize h__d1 : ((v₁ : K) - (v₃ : K) + (1 : K)) = d__1 at *
  try generalize h__d3 : (((36 : K) * s) + (19 : K)) = d__3 at *
  try generalize h__d2 : ((v₁ : K) + (1 : K)) = d__2 at *
  try generalize h__d5 : (s + (1 : K)) = d__5 at *
  try generalize h__d6 : (s - (2 : K)) = d__6 at *
  try generalize h__d7 : (s - (3 : K)) = d__7 at *
  refine ⟨(by b1_om), ⟨by b1_om, by b1_om, by b1_om, by b1_zto, by b1_nz_goal (div_ne_zero (mul_ne_zero ((by norm_num : (2 : K) ≠ 0)) hc1) (hc2))⟩,
    ⟨by b1_om, by b1_nz_goal (div_ne_zero (hc1) (hc2)), by b1_om, by b1_om, by b1_eq⟩,
    ⟨by b1_om, by b1_nz_goal (div_ne_zero ((by norm_num : (1 : K) ≠ 0)) (hc2)), by b1_om, by b1_om, by b1_eq⟩⟩

set_option linter.unusedVariables false in
private theorem cHA_Bp_mid_M1_cond {K : Type u} [Field K] [CharZero K]
    (v₁ v₂ v₃ : ℤ) {c₁ c₂ s : K}
    (hc1 : c₁ ≠ 0) (hc2 : c₂ ≠ 0) (hs : s ≠ 0)
    (hv1 : v₁ ≤ -2)
    (hv2 : v₂ = 2 * v₁ - v₃ + 1)
    (hcmp : v₃ < 3 * v₁ + 3)
    (hv_nz1 : ((v₁ : K) - (v₃ : K) + (1 : K)) ≠ 0)
    (hv_nz2 : ((v₁ : K) + (1 : K)) ≠ 0)
    (hs_nz1 : (((36 : K) * s) + (19 : K)) ≠ 0)
    (hs_nz2 : (((76 : K) * (s * s) * (v₁ : K)) - ((76 : K) * (s * s) * (v₃ : K)) + ((76 : K) * (s * s)) + ((81 : K) * (v₁ : K)) + (81 : K)) ≠ 0)
    (hs_nz3 : (s + (1 : K)) ≠ 0)
    (hs_nz4 : (s - (2 : K)) ≠ 0)
    (hs_nz5 : (s - (3 : K)) ≠ 0) :
    XTCondQ (.XL) (-v₂ + v₃ - 1) ((v₁) * 1 + (-v₂)) ⟨5, 1, [((c₁) / (c₂))]⟩ ⟨5, 0, [(c₁) * ((((2 : K)) / (c₂)))]⟩ ∧
    XTCondQ (.XE (.TE 0)) (match (.XL : XTMode) with | .XL => (-v₂ + v₃ - 1) | .XR => (v₁) * 1 + (-v₂) | .XE _ => (-v₂ + v₃ - 1)) ((2 * v₁ - v₃ + 1) * 1 + (-v₂) + (-v₂ + v₃ - 1))
      (xtAddJ (.XL) ⟨5, 1, [((c₁) / (c₂))]⟩ ⟨5, 0, [(c₁) * ((((2 : K)) / (c₂)))]⟩) ⟨5, 0 + 1, [c₂ * ((((2 : K)) / (c₂))) * (((c₁) / (c₂)))]⟩ ∧
    JPDivOK (jpNeg (xtAddJ (.XE (.TE 0)) (xtAddJ (.XL) ⟨5, 1, [((c₁) / (c₂))]⟩ ⟨5, 0, [(c₁) * ((((2 : K)) / (c₂)))]⟩) ⟨5, 0 + 1, [c₂ * ((((2 : K)) / (c₂))) * (((c₁) / (c₂)))]⟩)) ⟨5, 1, [((c₁) / (c₂))]⟩ ⟨5, 0, [(-(3 : K))]⟩ ∧
    JPDivOK (jpMul ⟨5, 0, [(-(3 : K))]⟩ ⟨5, 1, [((c₁) / (c₂))]⟩) ⟨5, 0, [(((2 : K)) / (c₂))]⟩ ⟨5, 1, [(((-(3 : K) * c₁)) / ((2 : K)))]⟩ := by
  try generalize h__d4 : (((76 : K) * (s * s) * (v₁ : K)) - ((76 : K) * (s * s) * (v₃ : K)) + ((76 : K) * (s * s)) + ((81 : K) * (v₁ : K)) + (81 : K)) = d__4 at *
  try generalize h__d1 : ((v₁ : K) - (v₃ : K) + (1 : K)) = d__1 at *
  try generalize h__d3 : (((36 : K) * s) + (19 : K)) = d__3 at *
  try generalize h__d2 : ((v₁ : K) + (1 : K)) = d__2 at *
  try generalize h__d5 : (s + (1 : K)) = d__5 at *
  try generalize h__d6 : (s - (2 : K)) = d__6 at *
  try generalize h__d7 : (s - (3 : K)) = d__7 at *
  refine ⟨(by b1_om), ⟨by b1_om, by b1_om, by b1_om, by b1_zto, by b1_nz_goal (div_ne_zero (mul_ne_zero ((by norm_num : (3 : K) ≠ 0)) hc1) (hc2))⟩,
    ⟨by b1_om, by b1_nz_goal (div_ne_zero (hc1) (hc2)), by b1_om, by b1_om, by b1_eq⟩,
    ⟨by b1_om, by b1_nz_goal (div_ne_zero ((by norm_num : (2 : K) ≠ 0)) (hc2)), by b1_om, by b1_om, by b1_eq⟩⟩

set_option linter.unusedVariables false in
private theorem cHA_Bp_mid_M2_cond {K : Type u} [Field K] [CharZero K]
    (v₁ v₂ v₃ : ℤ) {c₁ c₂ s : K}
    (hc1 : c₁ ≠ 0) (hc2 : c₂ ≠ 0) (hs : s ≠ 0)
    (hv1 : v₁ ≤ -2)
    (hv2 : v₂ = 2 * v₁ - v₃ + 1)
    (hcmp : v₃ < 3 * v₁ + 3)
    (hv_nz1 : ((v₁ : K) - (v₃ : K) + (1 : K)) ≠ 0)
    (hv_nz2 : ((v₁ : K) + (1 : K)) ≠ 0)
    (hs_nz1 : (((36 : K) * s) + (19 : K)) ≠ 0)
    (hs_nz2 : (((76 : K) * (s * s) * (v₁ : K)) - ((76 : K) * (s * s) * (v₃ : K)) + ((76 : K) * (s * s)) + ((81 : K) * (v₁ : K)) + (81 : K)) ≠ 0)
    (hs_nz3 : (s + (1 : K)) ≠ 0)
    (hs_nz4 : (s - (2 : K)) ≠ 0)
    (hs_nz5 : (s - (3 : K)) ≠ 0) :
    XTCondQ (.XL) (-v₂ + v₃ - 1) ((v₁) * 1 + (-v₂)) ⟨5, 1, [((((2 : K) * c₁)) / (c₂))]⟩ ⟨5, 0, [(c₁) * ((((1 : K)) / (c₂)))]⟩ ∧
    XTCondQ (.XE (.TE 0)) (match (.XL : XTMode) with | .XL => (-v₂ + v₃ - 1) | .XR => (v₁) * 1 + (-v₂) | .XE _ => (-v₂ + v₃ - 1)) ((2 * v₁ - v₃ + 1) * 1 + (-v₂) + (-v₂ + v₃ - 1))
      (xtAddJ (.XL) ⟨5, 1, [((((2 : K) * c₁)) / (c₂))]⟩ ⟨5, 0, [(c₁) * ((((1 : K)) / (c₂)))]⟩) ⟨5, 0 + 1, [c₂ * ((((1 : K)) / (c₂))) * (((((2 : K) * c₁)) / (c₂)))]⟩ ∧
    JPDivOK (jpNeg (xtAddJ (.XE (.TE 0)) (xtAddJ (.XL) ⟨5, 1, [((((2 : K) * c₁)) / (c₂))]⟩ ⟨5, 0, [(c₁) * ((((1 : K)) / (c₂)))]⟩) ⟨5, 0 + 1, [c₂ * ((((1 : K)) / (c₂))) * (((((2 : K) * c₁)) / (c₂)))]⟩)) ⟨5, 1, [((((2 : K) * c₁)) / (c₂))]⟩ ⟨5, 0, [(-(2 : K))]⟩ ∧
    JPDivOK (jpMul ⟨5, 0, [(-(2 : K))]⟩ ⟨5, 1, [((((2 : K) * c₁)) / (c₂))]⟩) ⟨5, 0, [(((1 : K)) / (c₂))]⟩ ⟨5, 1, [(-(4 : K) * c₁)]⟩ := by
  try generalize h__d4 : (((76 : K) * (s * s) * (v₁ : K)) - ((76 : K) * (s * s) * (v₃ : K)) + ((76 : K) * (s * s)) + ((81 : K) * (v₁ : K)) + (81 : K)) = d__4 at *
  try generalize h__d1 : ((v₁ : K) - (v₃ : K) + (1 : K)) = d__1 at *
  try generalize h__d3 : (((36 : K) * s) + (19 : K)) = d__3 at *
  try generalize h__d2 : ((v₁ : K) + (1 : K)) = d__2 at *
  try generalize h__d5 : (s + (1 : K)) = d__5 at *
  try generalize h__d6 : (s - (2 : K)) = d__6 at *
  try generalize h__d7 : (s - (3 : K)) = d__7 at *
  refine ⟨(by b1_om), ⟨by b1_om, by b1_om, by b1_om, by b1_zto, by b1_nz_goal (div_ne_zero (mul_ne_zero ((by norm_num : (4 : K) ≠ 0)) hc1) (hc2))⟩,
    ⟨by b1_om, by b1_nz_goal (div_ne_zero ((by have h_fac : ((2 : K) * c₁) = (2 : K) * c₁ := (by ring); rw [h_fac]; exact mul_ne_zero ((by norm_num : (2 : K) ≠ 0)) hc1 : ((2 : K) * c₁) ≠ 0)) (hc2)), by b1_om, by b1_om, by b1_eq⟩,
    ⟨by b1_om, by b1_nz_goal (div_ne_zero ((by norm_num : (1 : K) ≠ 0)) (hc2)), by b1_om, by b1_om, by b1_eq⟩⟩

set_option linter.unusedVariables false in
private theorem cHA_Bp_mid_M3_cond {K : Type u} [Field K] [CharZero K]
    (v₁ v₂ v₃ : ℤ) {c₁ c₂ s : K}
    (hc1 : c₁ ≠ 0) (hc2 : c₂ ≠ 0) (hs : s ≠ 0)
    (hv1 : v₁ ≤ -2)
    (hv2 : v₂ = 2 * v₁ - v₃ + 1)
    (hcmp : v₃ < 3 * v₁ + 3)
    (hv_nz1 : ((v₁ : K) - (v₃ : K) + (1 : K)) ≠ 0)
    (hv_nz2 : ((v₁ : K) + (1 : K)) ≠ 0)
    (hs_nz1 : (((36 : K) * s) + (19 : K)) ≠ 0)
    (hs_nz2 : (((76 : K) * (s * s) * (v₁ : K)) - ((76 : K) * (s * s) * (v₃ : K)) + ((76 : K) * (s * s)) + ((81 : K) * (v₁ : K)) + (81 : K)) ≠ 0)
    (hs_nz3 : (s + (1 : K)) ≠ 0)
    (hs_nz4 : (s - (2 : K)) ≠ 0)
    (hs_nz5 : (s - (3 : K)) ≠ 0) :
    XTCondQ (.XL) (-v₂ + v₃ - 1) ((v₁) * 1 + (-v₂)) ⟨5, 1, [((c₁) / (c₂))]⟩ ⟨5, 0, [(c₁) * ((((3 : K)) / (c₂)))]⟩ ∧
    XTCondQ (.XE (.TE 0)) (match (.XL : XTMode) with | .XL => (-v₂ + v₃ - 1) | .XR => (v₁) * 1 + (-v₂) | .XE _ => (-v₂ + v₃ - 1)) ((2 * v₁ - v₃ + 1) * 1 + (-v₂) + (-v₂ + v₃ - 1))
      (xtAddJ (.XL) ⟨5, 1, [((c₁) / (c₂))]⟩ ⟨5, 0, [(c₁) * ((((3 : K)) / (c₂)))]⟩) ⟨5, 0 + 1, [c₂ * ((((3 : K)) / (c₂))) * (((c₁) / (c₂)))]⟩ ∧
    JPDivOK (jpNeg (xtAddJ (.XE (.TE 0)) (xtAddJ (.XL) ⟨5, 1, [((c₁) / (c₂))]⟩ ⟨5, 0, [(c₁) * ((((3 : K)) / (c₂)))]⟩) ⟨5, 0 + 1, [c₂ * ((((3 : K)) / (c₂))) * (((c₁) / (c₂)))]⟩)) ⟨5, 1, [((c₁) / (c₂))]⟩ ⟨5, 0, [(-(4 : K))]⟩ ∧
    JPDivOK (jpMul ⟨5, 0, [(-(4 : K))]⟩ ⟨5, 1, [((c₁) / (c₂))]⟩) ⟨5, 0, [(((3 : K)) / (c₂))]⟩ ⟨5, 1, [(((-(4 : K) * c₁)) / ((3 : K)))]⟩ := by
  try generalize h__d4 : (((76 : K) * (s * s) * (v₁ : K)) - ((76 : K) * (s * s) * (v₃ : K)) + ((76 : K) * (s * s)) + ((81 : K) * (v₁ : K)) + (81 : K)) = d__4 at *
  try generalize h__d1 : ((v₁ : K) - (v₃ : K) + (1 : K)) = d__1 at *
  try generalize h__d3 : (((36 : K) * s) + (19 : K)) = d__3 at *
  try generalize h__d2 : ((v₁ : K) + (1 : K)) = d__2 at *
  try generalize h__d5 : (s + (1 : K)) = d__5 at *
  try generalize h__d6 : (s - (2 : K)) = d__6 at *
  try generalize h__d7 : (s - (3 : K)) = d__7 at *
  refine ⟨(by b1_om), ⟨by b1_om, by b1_om, by b1_om, by b1_zto, by b1_nz_goal (div_ne_zero (mul_ne_zero ((by norm_num : (4 : K) ≠ 0)) hc1) (hc2))⟩,
    ⟨by b1_om, by b1_nz_goal (div_ne_zero (hc1) (hc2)), by b1_om, by b1_om, by b1_eq⟩,
    ⟨by b1_om, by b1_nz_goal (div_ne_zero ((by norm_num : (3 : K) ≠ 0)) (hc2)), by b1_om, by b1_om, by b1_eq⟩⟩

set_option linter.unusedVariables false in
private theorem cHA_Bp_mid_M4_cond {K : Type u} [Field K] [CharZero K]
    (v₁ v₂ v₃ : ℤ) {c₁ c₂ s : K}
    (hc1 : c₁ ≠ 0) (hc2 : c₂ ≠ 0) (hs : s ≠ 0)
    (hv1 : v₁ ≤ -2)
    (hv2 : v₂ = 2 * v₁ - v₃ + 1)
    (hcmp : v₃ < 3 * v₁ + 3)
    (hv_nz1 : ((v₁ : K) - (v₃ : K) + (1 : K)) ≠ 0)
    (hv_nz2 : ((v₁ : K) + (1 : K)) ≠ 0)
    (hs_nz1 : (((36 : K) * s) + (19 : K)) ≠ 0)
    (hs_nz2 : (((76 : K) * (s * s) * (v₁ : K)) - ((76 : K) * (s * s) * (v₃ : K)) + ((76 : K) * (s * s)) + ((81 : K) * (v₁ : K)) + (81 : K)) ≠ 0)
    (hs_nz3 : (s + (1 : K)) ≠ 0)
    (hs_nz4 : (s - (2 : K)) ≠ 0)
    (hs_nz5 : (s - (3 : K)) ≠ 0) :
    XTCondQ (.XL) (-v₂ + v₃ - 1) ((v₁) * 1 + (-v₂)) ⟨5, 1, [((((3 : K) * c₁)) / (c₂))]⟩ ⟨5, 0, [(c₁) * ((((1 : K)) / (c₂)))]⟩ ∧
    XTCondQ (.XE (.TE 0)) (match (.XL : XTMode) with | .XL => (-v₂ + v₃ - 1) | .XR => (v₁) * 1 + (-v₂) | .XE _ => (-v₂ + v₃ - 1)) ((2 * v₁ - v₃ + 1) * 1 + (-v₂) + (-v₂ + v₃ - 1))
      (xtAddJ (.XL) ⟨5, 1, [((((3 : K) * c₁)) / (c₂))]⟩ ⟨5, 0, [(c₁) * ((((1 : K)) / (c₂)))]⟩) ⟨5, 0 + 1, [c₂ * ((((1 : K)) / (c₂))) * (((((3 : K) * c₁)) / (c₂)))]⟩ ∧
    JPDivOK (jpNeg (xtAddJ (.XE (.TE 0)) (xtAddJ (.XL) ⟨5, 1, [((((3 : K) * c₁)) / (c₂))]⟩ ⟨5, 0, [(c₁) * ((((1 : K)) / (c₂)))]⟩) ⟨5, 0 + 1, [c₂ * ((((1 : K)) / (c₂))) * (((((3 : K) * c₁)) / (c₂)))]⟩)) ⟨5, 1, [((((3 : K) * c₁)) / (c₂))]⟩ ⟨5, 0, [(-(2 : K))]⟩ ∧
    JPDivOK (jpMul ⟨5, 0, [(-(2 : K))]⟩ ⟨5, 1, [((((3 : K) * c₁)) / (c₂))]⟩) ⟨5, 0, [(((1 : K)) / (c₂))]⟩ ⟨5, 1, [(-(6 : K) * c₁)]⟩ := by
  try generalize h__d4 : (((76 : K) * (s * s) * (v₁ : K)) - ((76 : K) * (s * s) * (v₃ : K)) + ((76 : K) * (s * s)) + ((81 : K) * (v₁ : K)) + (81 : K)) = d__4 at *
  try generalize h__d1 : ((v₁ : K) - (v₃ : K) + (1 : K)) = d__1 at *
  try generalize h__d3 : (((36 : K) * s) + (19 : K)) = d__3 at *
  try generalize h__d2 : ((v₁ : K) + (1 : K)) = d__2 at *
  try generalize h__d5 : (s + (1 : K)) = d__5 at *
  try generalize h__d6 : (s - (2 : K)) = d__6 at *
  try generalize h__d7 : (s - (3 : K)) = d__7 at *
  refine ⟨(by b1_om), ⟨by b1_om, by b1_om, by b1_om, by b1_zto, by b1_nz_goal (div_ne_zero (mul_ne_zero ((by norm_num : (6 : K) ≠ 0)) hc1) (hc2))⟩,
    ⟨by b1_om, by b1_nz_goal (div_ne_zero ((by have h_fac : ((3 : K) * c₁) = (3 : K) * c₁ := (by ring); rw [h_fac]; exact mul_ne_zero ((by norm_num : (3 : K) ≠ 0)) hc1 : ((3 : K) * c₁) ≠ 0)) (hc2)), by b1_om, by b1_om, by b1_eq⟩,
    ⟨by b1_om, by b1_nz_goal (div_ne_zero ((by norm_num : (1 : K) ≠ 0)) (hc2)), by b1_om, by b1_om, by b1_eq⟩⟩

set_option linter.unusedVariables false in
private theorem cHA_Bp_mid_M5_cond {K : Type u} [Field K] [CharZero K]
    (v₁ v₂ v₃ : ℤ) {c₁ c₂ s : K}
    (hc1 : c₁ ≠ 0) (hc2 : c₂ ≠ 0) (hs : s ≠ 0)
    (hv1 : v₁ ≤ -2)
    (hv2 : v₂ = 2 * v₁ - v₃ + 1)
    (hcmp : v₃ < 3 * v₁ + 3)
    (hv_nz1 : ((v₁ : K) - (v₃ : K) + (1 : K)) ≠ 0)
    (hv_nz2 : ((v₁ : K) + (1 : K)) ≠ 0)
    (hs_nz1 : (((36 : K) * s) + (19 : K)) ≠ 0)
    (hs_nz2 : (((76 : K) * (s * s) * (v₁ : K)) - ((76 : K) * (s * s) * (v₃ : K)) + ((76 : K) * (s * s)) + ((81 : K) * (v₁ : K)) + (81 : K)) ≠ 0)
    (hs_nz3 : (s + (1 : K)) ≠ 0)
    (hs_nz4 : (s - (2 : K)) ≠ 0)
    (hs_nz5 : (s - (3 : K)) ≠ 0) :
    XTCondQ (.XL) (-v₂ + v₃ - 1) ((v₁) * 1 + (-v₂)) ⟨5, 1, [((((3 : K) * c₁)) / (c₂))]⟩ ⟨5, 0, [(c₁) * (((s) / (c₂)))]⟩ ∧
    XTCondQ (.XE (.TE 0)) (match (.XL : XTMode) with | .XL => (-v₂ + v₃ - 1) | .XR => (v₁) * 1 + (-v₂) | .XE _ => (-v₂ + v₃ - 1)) ((2 * v₁ - v₃ + 1) * 1 + (-v₂) + (-v₂ + v₃ - 1))
      (xtAddJ (.XL) ⟨5, 1, [((((3 : K) * c₁)) / (c₂))]⟩ ⟨5, 0, [(c₁) * (((s) / (c₂)))]⟩) ⟨5, 0 + 1, [c₂ * (((s) / (c₂))) * (((((3 : K) * c₁)) / (c₂)))]⟩ ∧
    JPDivOK (jpNeg (xtAddJ (.XE (.TE 0)) (xtAddJ (.XL) ⟨5, 1, [((((3 : K) * c₁)) / (c₂))]⟩ ⟨5, 0, [(c₁) * (((s) / (c₂)))]⟩) ⟨5, 0 + 1, [c₂ * (((s) / (c₂))) * (((((3 : K) * c₁)) / (c₂)))]⟩)) ⟨5, 1, [((((3 : K) * c₁)) / (c₂))]⟩ ⟨5, 0, [(-s - (1 : K))]⟩ ∧
    JPDivOK (jpMul ⟨5, 0, [(-s - (1 : K))]⟩ ⟨5, 1, [((((3 : K) * c₁)) / (c₂))]⟩) ⟨5, 0, [((s) / (c₂))]⟩ ⟨5, 1, [(((-(3 : K) * c₁ * s - (3 : K) * c₁)) / (s))]⟩ := by
  try generalize h__d4 : (((76 : K) * (s * s) * (v₁ : K)) - ((76 : K) * (s * s) * (v₃ : K)) + ((76 : K) * (s * s)) + ((81 : K) * (v₁ : K)) + (81 : K)) = d__4 at *
  try generalize h__d1 : ((v₁ : K) - (v₃ : K) + (1 : K)) = d__1 at *
  try generalize h__d3 : (((36 : K) * s) + (19 : K)) = d__3 at *
  try generalize h__d2 : ((v₁ : K) + (1 : K)) = d__2 at *
  try generalize h__d5 : (s + (1 : K)) = d__5 at *
  try generalize h__d6 : (s - (2 : K)) = d__6 at *
  try generalize h__d7 : (s - (3 : K)) = d__7 at *
  refine ⟨(by b1_om), ⟨by b1_om, by b1_om, by b1_om, by b1_zto, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (3 : K) ≠ 0)) hc1) hs_nz3) (hc2))⟩,
    ⟨by b1_om, by b1_nz_goal (div_ne_zero ((by have h_fac : ((3 : K) * c₁) = (3 : K) * c₁ := (by ring); rw [h_fac]; exact mul_ne_zero ((by norm_num : (3 : K) ≠ 0)) hc1 : ((3 : K) * c₁) ≠ 0)) (hc2)), by b1_om, by b1_om, by b1_eq⟩,
    ⟨by b1_om, by b1_nz_goal (div_ne_zero (hs) (hc2)), by b1_om, by b1_om, by b1_eq⟩⟩

set_option linter.unusedVariables false in
set_option maxHeartbeats 2400000 in
private theorem cHA_Bp_mid_L0_cond {K : Type u} [Field K] [CharZero K]
    (v₁ v₂ v₃ : ℤ) {c₁ c₂ s : K}
    (hc1 : c₁ ≠ 0) (hc2 : c₂ ≠ 0) (hs : s ≠ 0)
    (hv1 : v₁ ≤ -2)
    (hv2 : v₂ = 2 * v₁ - v₃ + 1)
    (hcmp : v₃ < 3 * v₁ + 3)
    (hv_nz1 : ((v₁ : K) - (v₃ : K) + (1 : K)) ≠ 0)
    (hv_nz2 : ((v₁ : K) + (1 : K)) ≠ 0)
    (hs_nz1 : (((36 : K) * s) + (19 : K)) ≠ 0)
    (hs_nz2 : (((76 : K) * (s * s) * (v₁ : K)) - ((76 : K) * (s * s) * (v₃ : K)) + ((76 : K) * (s * s)) + ((81 : K) * (v₁ : K)) + (81 : K)) ≠ 0)
    (hs_nz3 : (s + (1 : K)) ≠ 0)
    (hs_nz4 : (s - (2 : K)) ≠ 0)
    (hs_nz5 : (s - (3 : K)) ≠ 0) :
    B1StepStgCond ⟨.XE (.TL), .XR, .XE (.TL), .XL, .XL, .XE (.TR), .XL, .XE (.TE 0), .XR, .XL, .XL, .XL, .XE (.TE 0), .XL, .XL, .XL⟩ (v₁) (2 * v₁ - v₃ + 1) (v₃) (c₁) c₂
      ⟨(-v₃), 0, (-v₂), (-v₂ + v₃ - 1)⟩ ⟨(-v₃), 0, (-v₂), (-v₂ + v₃ - 1)⟩ ⟨(-v₃), 0, (-v₂), (-v₂ + v₃ - 1)⟩
      ⟨⟨3, 0, [(-(2 : K))]⟩, ⟨2, 1, [(-(2 : K) * c₁)]⟩, ⟨5, 0, [(((1 : K)) / (c₂))]⟩, ⟨5, 1, [((c₁) / (c₂))]⟩⟩
      ⟨⟨5, 0, [(-(3 : K))]⟩, ⟨5, 1, [(((-(3 : K) * c₁)) / ((2 : K)))]⟩, ⟨5, 0, [(((2 : K)) / (c₂))]⟩, ⟨5, 1, [((c₁) / (c₂))]⟩⟩
      ⟨⟨5, 0, [(-(2 : K))]⟩, ⟨5, 1, [(-(4 : K) * c₁)]⟩, ⟨5, 0, [(((1 : K)) / (c₂))]⟩, ⟨5, 1, [((((2 : K) * c₁)) / (c₂))]⟩⟩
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
       ⟨2, 0, [c₂, (-(16 : K) * (v₁ : K) * c₁ * c₂ + (8 : K) * (v₃ : K) * c₁ * c₂ - (8 : K) * c₁ * c₂)]⟩,
       ⟨2, 0, [(1 : K), (-(8 : K) * (v₃ : K) * c₁)]⟩,
       ⟨2, 0, [c₁, ((8 : K) * (v₁ : K) * c₁ * c₁)]⟩,
       ⟨2, 0, [c₂, ((16 : K) * (v₁ : K) * c₁ * c₂ - (8 : K) * (v₃ : K) * c₁ * c₂ + (8 : K) * c₁ * c₂)]⟩,
       ⟨1, 0, [(1 : K)]⟩,
       ⟨1, 0, [c₁]⟩,
       ⟨2, 0, [c₂, (-(16 : K) * (v₁ : K) * c₁ * c₂ + (8 : K) * (v₃ : K) * c₁ * c₂ - (8 : K) * c₁ * c₂)]⟩,
       ⟨2, 0, [(1 : K), (-(8 : K) * (v₃ : K) * c₁)]⟩,
       ⟨2, 0, [(((-(2 : K) * c₁)) / (c₂)), ((((16 : K) * (v₁ : K) * c₁ * c₁ + (16 : K) * c₁ * c₁)) / (c₂))]⟩,
       ⟨2, 0, [(4 : K), ((32 : K) * (v₁ : K) * c₁ - (64 : K) * (v₃ : K) * c₁ + (32 : K) * c₁)]⟩,
       ⟨2, 1, [((((8 : K) * c₁)) / (c₂)), ((((64 : K) * (v₁ : K) * c₁ * c₁ - (128 : K) * (v₃ : K) * c₁ * c₁ + (64 : K) * c₁ * c₁)) / (c₂))]⟩,
       ⟨2, 1, [(((-(8 : K) * c₁ * c₁)) / (c₂ * c₂)), (((-(64 : K) * (v₁ : K) * c₁ * c₁ * c₁)) / (c₂ * c₂))]⟩,
       ⟨2, 1, [(((-(8 : K) * c₁)) / (c₂)), (((-(128 : K) * (v₁ : K) * c₁ * c₁ + (64 : K) * (v₃ : K) * c₁ * c₁ - (64 : K) * c₁ * c₁)) / (c₂))]⟩,
       ⟨2, 2, [((((2 : K) * c₁ * c₁)) / (c₂ * c₂)), (((-(16 : K) * (v₃ : K) * c₁ * c₁ * c₁)) / (c₂ * c₂))]⟩,
       ⟨2, 3, [((((2 : K) * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂)), (((-(32 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ + (16 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ - (32 : K) * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂))]⟩,
       ⟨1, 2, [((((2 : K) * c₁ * c₁)) / (c₂ * c₂))]⟩,
       ⟨2, 4, [((((16 : K) * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂ * c₂)), (((-(128 : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨2, 4, [((((32 : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂ * c₂ * c₂)), ((((256 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (256 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨2, 4, [((((160 : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂ * c₂ * c₂)), ((((1792 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (3072 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (512 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨2, 5, [(((-(32 : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂ * c₂ * c₂)), ((((256 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨2, 4, [((((32 : K) * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂ * c₂)), ((((512 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (512 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (256 : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨2, 4, [((((32 : K) * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂ * c₂)), ((((512 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (512 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (256 : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨2, 0, [(-(5 : K)), (-(16 : K) * (v₁ : K) * c₁ + (56 : K) * (v₃ : K) * c₁ - (16 : K) * c₁)]⟩,
       ⟨2, 1, [(1 : K), (-(8 : K) * (v₁ : K) * c₁ + (8 : K) * (v₃ : K) * c₁ - (8 : K) * c₁)]⟩,
       ⟨2, 0, [(((-c₂)) / (c₁)), (-(8 : K) * (v₁ : K) * c₂ + (8 : K) * (v₃ : K) * c₂ - (8 : K) * c₂)]⟩,
       ⟨2, 0, [(((-(1 : K))) / ((5 : K))), ((((16 : K) * (v₁ : K) * c₁ - (56 : K) * (v₃ : K) * c₁ + (16 : K) * c₁)) / ((25 : K)))]⟩,
       ⟨2, -1, [(1 : K), ((8 : K) * (v₁ : K) * c₁ - (8 : K) * (v₃ : K) * c₁ + (8 : K) * c₁)]⟩,
       ⟨2, 0, [(((-c₁)) / (c₂)), ((((8 : K) * (v₁ : K) * c₁ * c₁ - (8 : K) * (v₃ : K) * c₁ * c₁ + (8 : K) * c₁ * c₁)) / (c₂))]⟩,
       ⟨⟨2, 0, [(((-(6 : K))) / ((5 : K))), ((((96 : K) * (v₁ : K) * c₁ - (336 : K) * (v₃ : K) * c₁ + (96 : K) * c₁)) / ((25 : K)))]⟩, ⟨2, 0, [((6 : K) * c₁), ((48 : K) * (v₁ : K) * c₁ * c₁ - (48 : K) * (v₃ : K) * c₁ * c₁ + (48 : K) * c₁ * c₁)]⟩, ⟨2, 0, [(((2 : K)) / ((5 : K) * c₂)), (((-(32 : K) * (v₁ : K) * c₁ + (112 : K) * (v₃ : K) * c₁ - (112 : K) * c₁)) / ((25 : K) * c₂))]⟩, ⟨2, 0, [(((-(2 : K) * c₁)) / (c₂)), (((-(16 : K) * (v₁ : K) * c₁ * c₁ + (16 : K) * (v₃ : K) * c₁ * c₁ - (16 : K) * c₁ * c₁)) / (c₂))]⟩⟩,
       ⟨⟨2, 0, [(-(5 : K)), (-(16 : K) * (v₁ : K) * c₁ + (56 : K) * (v₃ : K) * c₁ - (16 : K) * c₁)]⟩, ⟨2, -1, [(((-(5 : K) * c₂)) / ((8 : K))), ((3 : K) * (v₁ : K) * c₁ * c₂ + (2 : K) * (v₃ : K) * c₁ * c₂ - (2 : K) * c₁ * c₂)]⟩, ⟨2, 1, [(((-(8 : K) * c₁)) / (c₂ * c₂))]⟩, ⟨2, 0, [(((-c₁)) / (c₂)), ((((8 : K) * (v₁ : K) * c₁ * c₁ - (8 : K) * (v₃ : K) * c₁ * c₁ + (8 : K) * c₁ * c₁)) / (c₂))]⟩⟩,
       ⟨⟨1, 1, [(1 : K)]⟩, ⟨1, 2, [((2 : K) * c₁)]⟩, ⟨1, 1, [(((-(1 : K))) / (c₂))]⟩, ⟨1, 2, [(((-(2 : K) * c₁)) / (c₂))]⟩⟩⟩ := by
  dsimp (config := { zeta := true, beta := true, iota := true, proj := true }) only [B1StepStgCond]
  try generalize h__d4 : (((76 : K) * (s * s) * (v₁ : K)) - ((76 : K) * (s * s) * (v₃ : K)) + ((76 : K) * (s * s)) + ((81 : K) * (v₁ : K)) + (81 : K)) = d__4 at *
  try generalize h__d1 : ((v₁ : K) - (v₃ : K) + (1 : K)) = d__1 at *
  try generalize h__d3 : (((36 : K) * s) + (19 : K)) = d__3 at *
  try generalize h__d2 : ((v₁ : K) + (1 : K)) = d__2 at *
  try generalize h__d5 : (s + (1 : K)) = d__5 at *
  try generalize h__d6 : (s - (2 : K)) = d__6 at *
  try generalize h__d7 : (s - (3 : K)) = d__7 at *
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
private theorem cHA_Bp_mid_L1_cond {K : Type u} [Field K] [CharZero K]
    (v₁ v₂ v₃ : ℤ) {c₁ c₂ s : K}
    (hc1 : c₁ ≠ 0) (hc2 : c₂ ≠ 0) (hs : s ≠ 0)
    (hv1 : v₁ ≤ -2)
    (hv2 : v₂ = 2 * v₁ - v₃ + 1)
    (hcmp : v₃ < 3 * v₁ + 3)
    (hv_nz1 : ((v₁ : K) - (v₃ : K) + (1 : K)) ≠ 0)
    (hv_nz2 : ((v₁ : K) + (1 : K)) ≠ 0)
    (hs_nz1 : (((36 : K) * s) + (19 : K)) ≠ 0)
    (hs_nz2 : (((76 : K) * (s * s) * (v₁ : K)) - ((76 : K) * (s * s) * (v₃ : K)) + ((76 : K) * (s * s)) + ((81 : K) * (v₁ : K)) + (81 : K)) ≠ 0)
    (hs_nz3 : (s + (1 : K)) ≠ 0)
    (hs_nz4 : (s - (2 : K)) ≠ 0)
    (hs_nz5 : (s - (3 : K)) ≠ 0) :
    B1StepStgCond ⟨.XE (.TL), .XR, .XE (.TL), .XL, .XL, .XE (.TR), .XL, .XE (.TE 0), .XR, .XL, .XE (.TE 0), .XL, .XE (.TE 0), .XL, .XL, .XL⟩ (v₁) (2 * v₁ - v₃ + 1) (v₃) (c₁) c₂
      ⟨(-v₃), (v₁ - v₃ + 1), (-v₂), (v₁ - v₂)⟩ ⟨(-v₃), 0, (-v₂), (-v₂ + v₃ - 1)⟩ ⟨(-v₃), 0, (-v₂), (-v₂ + v₃ - 1)⟩
      ⟨⟨2, 0, [(((-(6 : K))) / ((5 : K))), ((((96 : K) * (v₁ : K) * c₁ - (336 : K) * (v₃ : K) * c₁ + (96 : K) * c₁)) / ((25 : K)))]⟩, ⟨2, 0, [((6 : K) * c₁), ((48 : K) * (v₁ : K) * c₁ * c₁ - (48 : K) * (v₃ : K) * c₁ * c₁ + (48 : K) * c₁ * c₁)]⟩, ⟨2, 0, [(((2 : K)) / ((5 : K) * c₂)), (((-(32 : K) * (v₁ : K) * c₁ + (112 : K) * (v₃ : K) * c₁ - (112 : K) * c₁)) / ((25 : K) * c₂))]⟩, ⟨2, 0, [(((-(2 : K) * c₁)) / (c₂)), (((-(16 : K) * (v₁ : K) * c₁ * c₁ + (16 : K) * (v₃ : K) * c₁ * c₁ - (16 : K) * c₁ * c₁)) / (c₂))]⟩⟩
      ⟨⟨5, 0, [(-(4 : K))]⟩, ⟨5, 1, [(((-(4 : K) * c₁)) / ((3 : K)))]⟩, ⟨5, 0, [(((3 : K)) / (c₂))]⟩, ⟨5, 1, [((c₁) / (c₂))]⟩⟩
      ⟨⟨5, 0, [(-(2 : K))]⟩, ⟨5, 1, [(-(6 : K) * c₁)]⟩, ⟨5, 0, [(((1 : K)) / (c₂))]⟩, ⟨5, 1, [((((3 : K) * c₁)) / (c₂))]⟩⟩
      ⟨(-v₃), (v₁ - v₃ + 1), (-v₂), (v₁ - v₂)⟩ ⟨(-v₃), (v₁ + v₂ - v₃ + 2), (-2 * v₂ - 1), (v₁ - v₂)⟩ ⟨(-v₃), (-v₁ + v₃ - 1), (-v₂), (-v₁ - v₂ + 2 * v₃ - 2)⟩
      ⟨⟨2, 0, [((((12 : K) * c₁)) / ((5 : K) * c₂)), ((((288 : K) * (v₁ : K) * c₁ * c₁ + (192 : K) * (v₃ : K) * c₁ * c₁ + (288 : K) * c₁ * c₁)) / ((25 : K) * c₂))]⟩,
       ⟨2, 1, [(((-(4 : K) * c₁)) / (c₂))]⟩,
       ⟨2, 1, [(((-(6 : K) * c₁)) / (c₂))]⟩,
       ⟨2, 0, [(((24 : K)) / ((5 : K))), (((-(384 : K) * (v₁ : K) * c₁ + (1344 : K) * (v₃ : K) * c₁ - (384 : K) * c₁)) / ((25 : K)))]⟩,
       ⟨2, 0, [(((-(4 : K))) / ((5 : K) * c₂)), ((((64 : K) * (v₁ : K) * c₁ - (224 : K) * (v₃ : K) * c₁ + (764 : K) * c₁)) / ((25 : K) * c₂))]⟩,
       ⟨2, 1, [(((-(54 : K) * c₁)) / ((5 : K) * c₂ * c₂)), ((((864 : K) * (v₁ : K) * c₁ * c₁ - (3024 : K) * (v₃ : K) * c₁ * c₁ + (864 : K) * c₁ * c₁)) / ((25 : K) * c₂ * c₂))]⟩,
       ⟨2, 0, [(((-(2 : K) * c₁)) / (c₂ * c₂)), (((-(16 : K) * (v₁ : K) * c₁ * c₁ + (16 : K) * (v₃ : K) * c₁ * c₁ + (38 : K) * c₁ * c₁)) / (c₂ * c₂))]⟩,
       ⟨2, 2, [((((3 : K) * c₁ * c₁)) / (c₂ * c₂))]⟩,
       ⟨2, 0, [((((96 : K) * c₁)) / ((5 : K) * c₂)), ((((2304 : K) * (v₁ : K) * c₁ * c₁ + (1536 : K) * (v₃ : K) * c₁ * c₁ + (2304 : K) * c₁ * c₁)) / ((25 : K) * c₂))]⟩,
       ⟨2, 2, [((((12 : K) * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂)), ((((96 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ - (96 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ + (96 : K) * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂))]⟩,
       ⟨2, 2, [(((-(72 : K) * c₁ * c₁ * c₁)) / (c₂ * c₂)), (((-(576 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ + (576 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ - (576 : K) * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂))]⟩,
       ⟨2, 2, [(((-(144 : K) * c₁ * c₁)) / ((5 : K) * c₂)), ((((2304 : K) * (v₁ : K) * c₁ * c₁ * c₁ - (8064 : K) * (v₃ : K) * c₁ * c₁ * c₁ + (2304 : K) * c₁ * c₁ * c₁)) / ((25 : K) * c₂))]⟩,
       ⟨2, 1, [((((16 : K) * c₁ * c₁)) / ((3 : K) * c₂)), ((((128 : K) * (v₁ : K) * c₁ * c₁ * c₁ - (128 : K) * (v₃ : K) * c₁ * c₁ * c₁ + (560 : K) * c₁ * c₁ * c₁)) / ((3 : K) * c₂))]⟩,
       ⟨2, 2, [((((288 : K) * c₁ * c₁ * c₁)) / ((5 : K) * c₂ * c₂ * c₂)), ((((6912 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ + (4608 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ + (6912 : K) * c₁ * c₁ * c₁ * c₁)) / ((25 : K) * c₂ * c₂ * c₂))]⟩,
       ⟨2, 0, [(-(24 : K) * c₁), (-(192 : K) * (v₁ : K) * c₁ * c₁ + (192 : K) * (v₃ : K) * c₁ * c₁ - (192 : K) * c₁ * c₁)]⟩,
       ⟨2, 0, [((((4 : K) * c₁)) / (c₂)), ((((32 : K) * (v₁ : K) * c₁ * c₁ - (32 : K) * (v₃ : K) * c₁ * c₁ + (32 : K) * c₁ * c₁)) / (c₂))]⟩,
       ⟨2, -1, [(((-(5 : K) * c₂ * c₂)) / ((54 : K) * c₁)), (((-(16 : K) * (v₁ : K) * c₂ * c₂ + (56 : K) * (v₃ : K) * c₂ * c₂ - (151 : K) * c₂ * c₂)) / ((54 : K)))]⟩,
       ⟨2, 2, [(((-(3 : K) * c₁)) / ((2 : K))), ((12 : K) * (v₁ : K) * c₁ * c₁ - (12 : K) * (v₃ : K) * c₁ * c₁ + (12 : K) * c₁ * c₁)]⟩,
       ⟨2, 0, [(1 : K), (-(35 : K) * c₁)]⟩,
       ⟨2, 0, [(1 : K), ((27 : K) * c₁)]⟩,
       ⟨2, 0, [(1 : K), (-(27 : K) * c₁)]⟩,
       ⟨2, 0, [c₁, (-(35 : K) * (v₁ : K) * c₁ * c₁)]⟩,
       ⟨2, 0, [c₂, (-(70 : K) * (v₁ : K) * c₁ * c₂ + (35 : K) * (v₃ : K) * c₁ * c₂ - (35 : K) * c₁ * c₂)]⟩,
       ⟨2, 0, [(1 : K), (-(35 : K) * (v₃ : K) * c₁)]⟩,
       ⟨2, 0, [c₁, ((27 : K) * (v₁ : K) * c₁ * c₁)]⟩,
       ⟨2, 0, [c₂, ((54 : K) * (v₁ : K) * c₁ * c₂ - (27 : K) * (v₃ : K) * c₁ * c₂ + (27 : K) * c₁ * c₂)]⟩,
       ⟨1, 0, [(1 : K)]⟩,
       ⟨1, 0, [c₁]⟩,
       ⟨2, 0, [c₂, (-(54 : K) * (v₁ : K) * c₁ * c₂ + (27 : K) * (v₃ : K) * c₁ * c₂ - (27 : K) * c₁ * c₂)]⟩,
       ⟨2, 0, [(1 : K), (-(27 : K) * (v₃ : K) * c₁)]⟩,
       ⟨2, 0, [(((-(4 : K) * c₁)) / ((5 : K) * c₂)), ((((764 : K) * (v₁ : K) * c₁ * c₁ - (224 : K) * (v₃ : K) * c₁ * c₁ + (764 : K) * c₁ * c₁)) / ((25 : K) * c₂))]⟩,
       ⟨2, 0, [(4 : K), ((((216 : K) * (v₁ : K) * c₁ - (756 : K) * (v₃ : K) * c₁ + (216 : K) * c₁)) / ((5 : K)))]⟩,
       ⟨2, 0, [(((-(16 : K) * c₁)) / (c₂)), (((-(1504 : K) * (v₁ : K) * c₁ * c₁ + (3664 : K) * (v₃ : K) * c₁ * c₁ - (1504 : K) * c₁ * c₁)) / ((5 : K) * c₂))]⟩,
       ⟨2, 1, [(((-(54 : K) * c₁ * c₁)) / ((5 : K) * c₂ * c₂)), (((-(6426 : K) * (v₁ : K) * c₁ * c₁ * c₁ - (3024 : K) * (v₃ : K) * c₁ * c₁ * c₁ + (864 : K) * c₁ * c₁ * c₁)) / ((25 : K) * c₂ * c₂))]⟩,
       ⟨2, 1, [(((-(54 : K) * c₁)) / ((5 : K) * c₂)), (((-(13716 : K) * (v₁ : K) * c₁ * c₁ + (4266 : K) * (v₃ : K) * c₁ * c₁ - (6426 : K) * c₁ * c₁)) / ((25 : K) * c₂))]⟩,
       ⟨2, 2, [((((3 : K) * c₁ * c₁)) / (c₂ * c₂)), (((-(81 : K) * (v₃ : K) * c₁ * c₁ * c₁)) / (c₂ * c₂))]⟩,
       ⟨2, 2, [(((-(6 : K) * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂)), ((((276 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ - (114 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ + (276 : K) * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂))]⟩,
       ⟨2, 2, [((((3 : K) * c₁ * c₁)) / (c₂ * c₂))]⟩,
       ⟨2, 3, [(((-(486 : K) * c₁ * c₁ * c₁ * c₁)) / ((5 : K) * c₂ * c₂ * c₂ * c₂)), (((-(27054 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (14256 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (38556 : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / ((25 : K) * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨2, 3, [(((-(648 : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / ((5 : K) * c₂ * c₂ * c₂ * c₂ * c₂)), (((-(103032 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (77112 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (15552 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / ((25 : K) * c₂ * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨2, 3, [(((-(14904 : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / ((25 : K) * c₂ * c₂ * c₂ * c₂ * c₂)), (((-(2497392 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (3825792 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (485352 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / ((125 : K) * c₂ * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 3, [(((-(1944 : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / ((5 : K) * c₂ * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨2, 3, [(((-(648 : K) * c₁ * c₁ * c₁ * c₁)) / ((5 : K) * c₂ * c₂ * c₂ * c₂)), (((-(190512 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (164592 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (103032 : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / ((25 : K) * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨2, 3, [(((-(648 : K) * c₁ * c₁ * c₁ * c₁)) / ((5 : K) * c₂ * c₂ * c₂ * c₂)), (((-(190512 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (164592 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (103032 : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / ((25 : K) * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨2, 0, [(((-(23 : K))) / ((5 : K))), (((-(197 : K) * (v₁ : K) * c₁ + (3167 : K) * (v₃ : K) * c₁ - (197 : K) * c₁)) / ((25 : K)))]⟩,
       ⟨1, 0, [(-(3 : K))]⟩,
       ⟨2, 0, [(((-c₂)) / (c₁)), (-(27 : K) * (v₁ : K) * c₂ + (27 : K) * (v₃ : K) * c₂ - (27 : K) * c₂)]⟩,
       ⟨1, 0, [(((-(5 : K))) / ((23 : K)))]⟩,
       ⟨1, 0, [(((-(1 : K))) / ((3 : K)))]⟩,
       ⟨2, 0, [(((-c₁)) / (c₂)), ((((27 : K) * (v₁ : K) * c₁ * c₁ - (27 : K) * (v₃ : K) * c₁ * c₁ + (27 : K) * c₁ * c₁)) / (c₂))]⟩,
       ⟨⟨1, 0, [(((-(24 : K))) / ((23 : K)))]⟩, ⟨1, 0, [((8 : K) * c₁)]⟩, ⟨1, 0, [(((4 : K)) / ((23 : K) * c₂))]⟩, ⟨1, 0, [(((-(4 : K) * c₁)) / ((3 : K) * c₂))]⟩⟩,
       ⟨⟨2, 0, [(((-(23 : K))) / ((5 : K))), (((-(197 : K) * (v₁ : K) * c₁ + (3167 : K) * (v₃ : K) * c₁ - (197 : K) * c₁)) / ((25 : K)))]⟩, ⟨2, -1, [(((-(23 : K) * c₂)) / ((54 : K))), ((((508 : K) * (v₁ : K) * c₁ * c₂ + (270 : K) * (v₃ : K) * c₁ * c₂ - (113 : K) * c₁ * c₂)) / ((54 : K)))]⟩, ⟨2, 1, [(((-(54 : K) * c₁)) / ((5 : K) * c₂ * c₂)), ((((864 : K) * (v₁ : K) * c₁ * c₁ - (3024 : K) * (v₃ : K) * c₁ * c₁ + (864 : K) * c₁ * c₁)) / ((25 : K) * c₂ * c₂))]⟩, ⟨2, 0, [(((-c₁)) / (c₂)), ((((27 : K) * (v₁ : K) * c₁ * c₁ - (27 : K) * (v₃ : K) * c₁ * c₁ + (27 : K) * c₁ * c₁)) / (c₂))]⟩⟩,
       ⟨⟨1, 0, [(-(3 : K))]⟩, ⟨1, 2, [((((9 : K) * c₁)) / ((2 : K)))]⟩, ⟨1, 0, [(((2 : K)) / (c₂))]⟩, ⟨1, 2, [(((-(3 : K) * c₁)) / (c₂))]⟩⟩⟩ := by
  dsimp (config := { zeta := true, beta := true, iota := true, proj := true }) only [B1StepStgCond]
  try generalize h__d4 : (((76 : K) * (s * s) * (v₁ : K)) - ((76 : K) * (s * s) * (v₃ : K)) + ((76 : K) * (s * s)) + ((81 : K) * (v₁ : K)) + (81 : K)) = d__4 at *
  try generalize h__d1 : ((v₁ : K) - (v₃ : K) + (1 : K)) = d__1 at *
  try generalize h__d3 : (((36 : K) * s) + (19 : K)) = d__3 at *
  try generalize h__d2 : ((v₁ : K) + (1 : K)) = d__2 at *
  try generalize h__d5 : (s + (1 : K)) = d__5 at *
  try generalize h__d6 : (s - (2 : K)) = d__6 at *
  try generalize h__d7 : (s - (3 : K)) = d__7 at *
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
private theorem cHA_Bp_mid_L2_cond {K : Type u} [Field K] [CharZero K]
    (v₁ v₂ v₃ : ℤ) {c₁ c₂ s : K}
    (hc1 : c₁ ≠ 0) (hc2 : c₂ ≠ 0) (hs : s ≠ 0)
    (hv1 : v₁ ≤ -2)
    (hv2 : v₂ = 2 * v₁ - v₃ + 1)
    (hcmp : v₃ < 3 * v₁ + 3)
    (hv_nz1 : ((v₁ : K) - (v₃ : K) + (1 : K)) ≠ 0)
    (hv_nz2 : ((v₁ : K) + (1 : K)) ≠ 0)
    (hs_nz1 : (((36 : K) * s) + (19 : K)) ≠ 0)
    (hs_nz2 : (((76 : K) * (s * s) * (v₁ : K)) - ((76 : K) * (s * s) * (v₃ : K)) + ((76 : K) * (s * s)) + ((81 : K) * (v₁ : K)) + (81 : K)) ≠ 0)
    (hs_nz3 : (s + (1 : K)) ≠ 0)
    (hs_nz4 : (s - (2 : K)) ≠ 0)
    (hs_nz5 : (s - (3 : K)) ≠ 0) :
    B1StepStgCond ⟨.XE (.TL), .XR, .XE (.TL), .XL, .XL, .XE (.TR), .XL, .XL, .XR, .XL, .XE (.TE 0), .XL, .XE (.TE 1), .XL, .XL, .XL⟩ (v₁) (2 * v₁ - v₃ + 1) (v₃) (c₁) c₂
      ⟨(-v₃), (v₁ + v₂ - v₃ + 2), (-2 * v₂ - 1), (v₁ - v₂)⟩ ⟨(-v₃), (v₁ + v₂ - v₃ + 2), (-2 * v₂ - 1), (v₁ - v₂)⟩ ⟨(-v₃), 0, (-v₂), (-v₂ + v₃ - 1)⟩
      ⟨⟨2, 0, [(-(5 : K)), (-(16 : K) * (v₁ : K) * c₁ + (56 : K) * (v₃ : K) * c₁ - (16 : K) * c₁)]⟩, ⟨2, -1, [(((-(5 : K) * c₂)) / ((8 : K))), ((3 : K) * (v₁ : K) * c₁ * c₂ + (2 : K) * (v₃ : K) * c₁ * c₂ - (2 : K) * c₁ * c₂)]⟩, ⟨2, 1, [(((-(8 : K) * c₁)) / (c₂ * c₂))]⟩, ⟨2, 0, [(((-c₁)) / (c₂)), ((((8 : K) * (v₁ : K) * c₁ * c₁ - (8 : K) * (v₃ : K) * c₁ * c₁ + (8 : K) * c₁ * c₁)) / (c₂))]⟩⟩
      ⟨⟨2, 0, [(((-(23 : K))) / ((5 : K))), (((-(197 : K) * (v₁ : K) * c₁ + (3167 : K) * (v₃ : K) * c₁ - (197 : K) * c₁)) / ((25 : K)))]⟩, ⟨2, -1, [(((-(23 : K) * c₂)) / ((54 : K))), ((((508 : K) * (v₁ : K) * c₁ * c₂ + (270 : K) * (v₃ : K) * c₁ * c₂ - (113 : K) * c₁ * c₂)) / ((54 : K)))]⟩, ⟨2, 1, [(((-(54 : K) * c₁)) / ((5 : K) * c₂ * c₂)), ((((864 : K) * (v₁ : K) * c₁ * c₁ - (3024 : K) * (v₃ : K) * c₁ * c₁ + (864 : K) * c₁ * c₁)) / ((25 : K) * c₂ * c₂))]⟩, ⟨2, 0, [(((-c₁)) / (c₂)), ((((27 : K) * (v₁ : K) * c₁ * c₁ - (27 : K) * (v₃ : K) * c₁ * c₁ + (27 : K) * c₁ * c₁)) / (c₂))]⟩⟩
      ⟨⟨5, 0, [(-s - (1 : K))]⟩, ⟨5, 1, [(((-(3 : K) * c₁ * s - (3 : K) * c₁)) / (s))]⟩, ⟨5, 0, [((s) / (c₂))]⟩, ⟨5, 1, [((((3 : K) * c₁)) / (c₂))]⟩⟩
      ⟨(v₂ - v₃ + 1), (v₁ + v₂ - v₃ + 2), (-v₂), (v₁ - v₂)⟩ ⟨(-v₂ - v₃ - 1), (v₁ + v₂ - v₃ + 2), (-3 * v₂ - 2), (v₁ - v₂)⟩ ⟨(-v₃), 0, (-v₂), (-v₂ + v₃ - 1)⟩
      ⟨⟨2, 0, [((((5 : K) * c₁)) / (c₂)), (((-(24 : K) * (v₁ : K) * c₁ * c₁ - (16 : K) * (v₃ : K) * c₁ * c₁ - (24 : K) * c₁ * c₁)) / (c₂))]⟩,
       ⟨2, 0, [((((23 : K) * c₁)) / ((5 : K) * c₂)), (((-(2908 : K) * (v₁ : K) * c₁ * c₁ - (62 : K) * (v₃ : K) * c₁ * c₁ - (2908 : K) * c₁ * c₁)) / ((25 : K) * c₂))]⟩,
       ⟨2, 1, [(((-(3 : K) * c₁ * s - (3 : K) * c₁)) / (c₂))]⟩,
       ⟨2, 0, [(23 : K), ((113 : K) * (v₁ : K) * c₁ - (891 : K) * (v₃ : K) * c₁ + (113 : K) * c₁)]⟩,
       ⟨2, 1, [((((8 : K) * c₁ * s + (8 : K) * c₁)) / (c₂ * c₂)), (((-(162 : K) * c₁ * c₁ * s - (162 : K) * c₁ * c₁)) / (s * c₂ * c₂))]⟩,
       ⟨2, 2, [((((162 : K) * c₁ * c₁)) / (c₂ * c₂ * c₂))]⟩,
       ⟨2, 0, [(((-c₁ * s)) / (c₂ * c₂)), ((((32 : K) * (v₁ : K) * c₁ * c₁ * s - (32 : K) * (v₃ : K) * c₁ * c₁ * s + (32 : K) * c₁ * c₁ * s + (81 : K) * c₁ * c₁)) / ((4 : K) * c₂ * c₂))]⟩,
       ⟨2, 1, [(((-(3 : K) * c₁ * c₁)) / (c₂ * c₂)), ((((81 : K) * (v₁ : K) * c₁ * c₁ * c₁ - (81 : K) * (v₃ : K) * c₁ * c₁ * c₁ + (81 : K) * c₁ * c₁ * c₁)) / (c₂ * c₂))]⟩,
       ⟨2, 0, [((((23 : K) * c₁ * s + (23 : K) * c₁)) / (c₂)), (((-(71 : K) * (v₁ : K) * c₁ * c₁ * s - (71 : K) * (v₁ : K) * c₁ * c₁ - (707 : K) * (v₃ : K) * c₁ * c₁ * s - (707 : K) * (v₃ : K) * c₁ * c₁ - (71 : K) * c₁ * c₁ * s - (71 : K) * c₁ * c₁)) / (c₂))]⟩,
       ⟨2, 1, [(((-(3 : K) * c₁ * c₁ * c₁ * s - (3 : K) * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂)), ((((105 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * s + (105 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ - (105 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s - (105 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ + (105 : K) * c₁ * c₁ * c₁ * c₁ * s + (105 : K) * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂))]⟩,
       ⟨2, 0, [(((-(69 : K) * c₁ * c₁)) / ((8 : K) * c₂)), ((((1038 : K) * (v₁ : K) * c₁ * c₁ * c₁ + (129 : K) * (v₃ : K) * c₁ * c₁ * c₁ + (762 : K) * c₁ * c₁ * c₁)) / ((4 : K) * c₂))]⟩,
       ⟨2, 1, [((((69 : K) * c₁ * c₁ * s + (69 : K) * c₁ * c₁)) / (c₂ * s)), (((-(1524 : K) * (v₁ : K) * c₁ * c₁ * c₁ * s - (1524 : K) * (v₁ : K) * c₁ * c₁ * c₁ - (810 : K) * (v₃ : K) * c₁ * c₁ * c₁ * s - (810 : K) * (v₃ : K) * c₁ * c₁ * c₁ - (1524 : K) * c₁ * c₁ * c₁ * s - (1524 : K) * c₁ * c₁ * c₁)) / (c₂ * s))]⟩,
       ⟨2, -1, [((((23 : K) * c₁ * s + (23 : K) * c₁)) / ((54 : K))), (((-(2768 : K) * (v₁ : K) * c₁ * c₁ * s * s - (2768 : K) * (v₁ : K) * c₁ * c₁ * s - (344 : K) * (v₃ : K) * c₁ * c₁ * s * s - (344 : K) * (v₃ : K) * c₁ * c₁ * s - (284 : K) * c₁ * c₁ * s * s + (1579 : K) * c₁ * c₁ * s + (1863 : K) * c₁ * c₁)) / ((216 : K) * s))]⟩,
       ⟨2, 1, [(((-(69 : K) * c₁ * c₁ * c₁ * s - (69 : K) * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂)), ((((2076 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * s + (2076 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ + (258 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s + (258 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ + (2076 : K) * c₁ * c₁ * c₁ * c₁ * s + (2076 : K) * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂))]⟩,
       ⟨2, -1, [((((23 : K) * c₂)) / ((8 : K))), (((-(71 : K) * (v₁ : K) * c₁ * c₂ - (707 : K) * (v₃ : K) * c₁ * c₂ + (113 : K) * c₁ * c₂)) / ((8 : K)))]⟩,
       ⟨2, 0, [(((c₁ * s + c₁)) / (c₂)), (((-(8 : K) * (v₁ : K) * c₁ * c₁ * s - (8 : K) * (v₁ : K) * c₁ * c₁ + (8 : K) * (v₃ : K) * c₁ * c₁ * s + (8 : K) * (v₃ : K) * c₁ * c₁ - (8 : K) * c₁ * c₁ * s - (8 : K) * c₁ * c₁)) / (c₂))]⟩,
       ⟨2, -2, [(((c₂ * c₂ * c₂)) / ((162 : K) * c₁ * c₁)), ((((4 : K) * c₂ * c₂ * c₂ * s + (3 : K) * c₂ * c₂ * c₂)) / ((24 : K) * c₁ * s))]⟩,
       ⟨2, 1, [((((3 : K) * c₁)) / (s)), (((-(57 : K) * (v₁ : K) * c₁ * c₁ + (57 : K) * (v₃ : K) * c₁ * c₁ - (57 : K) * c₁ * c₁)) / (s))]⟩,
       ⟨2, 0, [(1 : K), ((((32 : K) * c₁ * s - (81 : K) * c₁)) / ((4 : K) * s))]⟩,
       ⟨2, 0, [(1 : K), ((((108 : K) * c₁ * s + (81 : K) * c₁)) / ((4 : K) * s))]⟩,
       ⟨2, 0, [(1 : K), (((-(81 : K) * c₁)) / ((4 : K) * s))]⟩,
       ⟨2, 0, [c₁, ((((32 : K) * (v₁ : K) * c₁ * c₁ * s - (81 : K) * (v₁ : K) * c₁ * c₁)) / ((4 : K) * s))]⟩,
       ⟨2, 0, [c₂, ((((64 : K) * (v₁ : K) * c₁ * c₂ * s - (162 : K) * (v₁ : K) * c₁ * c₂ - (32 : K) * (v₃ : K) * c₁ * c₂ * s + (81 : K) * (v₃ : K) * c₁ * c₂ + (32 : K) * c₁ * c₂ * s - (81 : K) * c₁ * c₂)) / ((4 : K) * s))]⟩,
       ⟨1, 0, [(1 : K)]⟩,
       ⟨2, 0, [c₁, ((((108 : K) * (v₁ : K) * c₁ * c₁ * s + (81 : K) * (v₁ : K) * c₁ * c₁)) / ((4 : K) * s))]⟩,
       ⟨2, 0, [c₂, ((((216 : K) * (v₁ : K) * c₁ * c₂ * s + (162 : K) * (v₁ : K) * c₁ * c₂ - (108 : K) * (v₃ : K) * c₁ * c₂ * s - (81 : K) * (v₃ : K) * c₁ * c₂ + (108 : K) * c₁ * c₂ * s + (81 : K) * c₁ * c₂)) / ((4 : K) * s))]⟩,
       ⟨1, 0, [(1 : K)]⟩,
       ⟨1, 0, [c₁]⟩,
       ⟨2, 0, [c₂, (((-(162 : K) * (v₁ : K) * c₁ * c₂ + (81 : K) * (v₃ : K) * c₁ * c₂ - (81 : K) * c₁ * c₂)) / ((4 : K) * s))]⟩,
       ⟨2, 0, [(1 : K), (((-(81 : K) * (v₃ : K) * c₁)) / ((4 : K) * s))]⟩,
       ⟨2, 1, [((((8 : K) * c₁ * c₁ * s + (8 : K) * c₁ * c₁)) / (c₂ * c₂)), ((((64 : K) * (v₁ : K) * c₁ * c₁ * c₁ * s * s - (98 : K) * (v₁ : K) * c₁ * c₁ * c₁ * s - (162 : K) * (v₁ : K) * c₁ * c₁ * c₁ - (162 : K) * c₁ * c₁ * c₁ * s - (162 : K) * c₁ * c₁ * c₁)) / (s * c₂ * c₂))]⟩,
       ⟨2, 1, [((((8 : K) * c₁ * s + (8 : K) * c₁)) / (c₂)), ((((128 : K) * (v₁ : K) * c₁ * c₁ * s * s - (196 : K) * (v₁ : K) * c₁ * c₁ * s - (324 : K) * (v₁ : K) * c₁ * c₁ - (64 : K) * (v₃ : K) * c₁ * c₁ * s * s + (98 : K) * (v₃ : K) * c₁ * c₁ * s + (162 : K) * (v₃ : K) * c₁ * c₁ + (64 : K) * c₁ * c₁ * s * s - (260 : K) * c₁ * c₁ * s - (324 : K) * c₁ * c₁)) / (c₂ * s))]⟩,
       ⟨2, 1, [(((-(8 : K) * c₁ * c₁ * s * s - (16 : K) * c₁ * c₁ * s - (8 : K) * c₁ * c₁)) / (c₂ * c₂)), (((-(64 : K) * (v₁ : K) * c₁ * c₁ * c₁ * s * s * s + (196 : K) * (v₁ : K) * c₁ * c₁ * c₁ * s * s + (584 : K) * (v₁ : K) * c₁ * c₁ * c₁ * s + (324 : K) * (v₁ : K) * c₁ * c₁ * c₁ - (162 : K) * (v₃ : K) * c₁ * c₁ * c₁ * s * s - (324 : K) * (v₃ : K) * c₁ * c₁ * c₁ * s - (162 : K) * (v₃ : K) * c₁ * c₁ * c₁ + (324 : K) * c₁ * c₁ * c₁ * s * s + (648 : K) * c₁ * c₁ * c₁ * s + (324 : K) * c₁ * c₁ * c₁)) / (s * c₂ * c₂))]⟩,
       ⟨2, 2, [((((162 : K) * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂)), ((((8748 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * s + (6561 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁)) / ((2 : K) * s * c₂ * c₂ * c₂))]⟩,
       ⟨2, 2, [((((162 : K) * c₁ * c₁)) / (c₂ * c₂)), ((((17496 : K) * (v₁ : K) * c₁ * c₁ * c₁ * s + (13122 : K) * (v₁ : K) * c₁ * c₁ * c₁ - (8748 : K) * (v₃ : K) * c₁ * c₁ * c₁ * s - (6561 : K) * (v₃ : K) * c₁ * c₁ * c₁ + (8748 : K) * c₁ * c₁ * c₁ * s + (6561 : K) * c₁ * c₁ * c₁)) / ((2 : K) * s * c₂ * c₂))]⟩,
       ⟨2, 1, [(((-(3 : K) * c₁ * c₁)) / (c₂ * c₂)), ((((324 : K) * (v₁ : K) * c₁ * c₁ * c₁ * s - (324 : K) * (v₃ : K) * c₁ * c₁ * c₁ * s + (243 : K) * (v₃ : K) * c₁ * c₁ * c₁ + (324 : K) * c₁ * c₁ * c₁ * s)) / ((4 : K) * s * c₂ * c₂))]⟩,
       ⟨2, 1, [((((3 : K) * c₁ * c₁ * c₁ * s)) / (c₂ * c₂ * c₂)), (((-(420 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * s - (486 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ + (420 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s + (243 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ - (420 : K) * c₁ * c₁ * c₁ * c₁ * s - (486 : K) * c₁ * c₁ * c₁ * c₁)) / ((4 : K) * c₂ * c₂ * c₂))]⟩,
       ⟨2, 1, [(((-(3 : K) * c₁ * c₁)) / (c₂ * c₂)), ((((81 : K) * (v₁ : K) * c₁ * c₁ * c₁ - (81 : K) * (v₃ : K) * c₁ * c₁ * c₁ + (81 : K) * c₁ * c₁ * c₁)) / (c₂ * c₂))]⟩,
       ⟨2, 3, [(((-(486 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s - (486 : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂ * c₂ * c₂)), (((-(18468 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (19683 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (7776 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (26244 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s + (7776 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s + (45927 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s)) / ((2 : K) * s * c₂ * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 3, [(((-(486 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s - (486 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 5, [((((73872 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s + (73872 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s + (78732 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s + (78732 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (73872 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s - (73872 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s + (73872 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s + (73872 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s + (78732 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s + (78732 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / (s * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 3, [(((-(486 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (972 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s - (486 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 3, [(((-(486 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s - (486 : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 3, [(((-(486 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s - (486 : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 2, [((((152 : K) * (v₁ : K) * c₁ * c₁ * s * s + (162 : K) * (v₁ : K) * c₁ * c₁ - (152 : K) * (v₃ : K) * c₁ * c₁ * s * s + (152 : K) * c₁ * c₁ * s * s + (162 : K) * c₁ * c₁)) / (c₂ * s))]⟩,
       ⟨1, 0, [(-s - (1 : K))]⟩,
       ⟨1, 0, [(((-c₂)) / (c₁))]⟩,
       ⟨1, -2, [(((c₂ * s)) / ((2 : K) * c₁ * c₁ * (((76 : K) * (s * s) * (v₁ : K)) - ((76 : K) * (s * s) * (v₃ : K)) + ((76 : K) * (s * s)) + ((81 : K) * (v₁ : K)) + (81 : K))))]⟩,
       ⟨1, 0, [(((-(1 : K))) / ((s + (1 : K))))]⟩,
       ⟨1, 0, [(((-c₁)) / (c₂))]⟩,
       ⟨⟨1, -2, [((((23 : K) * c₂ * s)) / ((2 : K) * c₁ * c₁ * (((76 : K) * (s * s) * (v₁ : K)) - ((76 : K) * (s * s) * (v₃ : K)) + ((76 : K) * (s * s)) + ((81 : K) * (v₁ : K)) + (81 : K))))]⟩, ⟨1, -1, [(((-(23 : K) * c₂)) / ((8 : K) * (s + (1 : K))))]⟩, ⟨1, -1, [((((4 : K) * s * s + (4 : K) * s)) / (c₁ * c₂ * (((76 : K) * (s * s) * (v₁ : K)) - ((76 : K) * (s * s) * (v₃ : K)) + ((76 : K) * (s * s)) + ((81 : K) * (v₁ : K)) + (81 : K))))]⟩, ⟨1, 0, [(((-c₁)) / (c₂))]⟩⟩,
       ⟨⟨1, 2, [((((152 : K) * (v₁ : K) * c₁ * c₁ * s * s + (162 : K) * (v₁ : K) * c₁ * c₁ - (152 : K) * (v₃ : K) * c₁ * c₁ * s * s + (152 : K) * c₁ * c₁ * s * s + (162 : K) * c₁ * c₁)) / (c₂ * s))]⟩, ⟨1, 0, [(((-(76 : K) * (v₁ : K) * c₁ * c₂ * s * s - (81 : K) * (v₁ : K) * c₁ * c₂ + (76 : K) * (v₃ : K) * c₁ * c₂ * s * s - (76 : K) * c₁ * c₂ * s * s - (81 : K) * c₁ * c₂)) / ((81 : K) * s))]⟩, ⟨1, 2, [((((162 : K) * c₁ * c₁)) / (c₂ * c₂ * c₂))]⟩, ⟨1, 0, [(((-c₁)) / (c₂))]⟩⟩,
       ⟨⟨1, 0, [(-s - (1 : K))]⟩, ⟨1, 1, [(((-(3 : K) * c₁ * s - (3 : K) * c₁)) / (s))]⟩, ⟨1, 0, [((s) / (c₂))]⟩, ⟨1, 1, [((((3 : K) * c₁)) / (c₂))]⟩⟩⟩ := by
  dsimp (config := { zeta := true, beta := true, iota := true, proj := true }) only [B1StepStgCond]
  try generalize h__d4 : (((76 : K) * (s * s) * (v₁ : K)) - ((76 : K) * (s * s) * (v₃ : K)) + ((76 : K) * (s * s)) + ((81 : K) * (v₁ : K)) + (81 : K)) = d__4 at *
  try generalize h__d1 : ((v₁ : K) - (v₃ : K) + (1 : K)) = d__1 at *
  try generalize h__d3 : (((36 : K) * s) + (19 : K)) = d__3 at *
  try generalize h__d2 : ((v₁ : K) + (1 : K)) = d__2 at *
  try generalize h__d5 : (s + (1 : K)) = d__5 at *
  try generalize h__d6 : (s - (2 : K)) = d__6 at *
  try generalize h__d7 : (s - (3 : K)) = d__7 at *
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
      ⟨by b1_om, by b1_om, by b1_om, by b1_zto, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (972 : K) ≠ 0)) hc1) hc1) hc1) hc1) hc1) hc1) hc1) hc1) hs_nz3) hs_nz2) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hs) hc2) hc2) hc2) hc2) hc2) hc2) hc2))⟩, by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp⟩,
     ⟨⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (486 : K) ≠ 0)) hs_nz3) hc1) hc1) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (486 : K) ≠ 0)) hs_nz3) hc1) hc1) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (486 : K) ≠ 0)) hs_nz3) hc1) hc1) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (2 : K) ≠ 0)) hc1) hc1) hs_nz2) (mul_ne_zero (hc2) hs)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal mul_ne_zero ((by norm_num : (-1 : K) ≠ 0)) hs_nz3, by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero ((by norm_num : (-1 : K) ≠ 0)) hc2) (hc1)), by b1_om, by b1_om, by b1_eq⟩,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp⟩⟩

set_option linter.unusedVariables false in
set_option maxHeartbeats 2400000 in
private theorem cHA_Bp_mid_L3_cond {K : Type u} [Field K] [CharZero K]
    (v₁ v₂ v₃ : ℤ) {c₁ c₂ s : K}
    (hc1 : c₁ ≠ 0) (hc2 : c₂ ≠ 0) (hs : s ≠ 0)
    (hv1 : v₁ ≤ -2)
    (hv2 : v₂ = 2 * v₁ - v₃ + 1)
    (hcmp : v₃ < 3 * v₁ + 3)
    (hv_nz1 : ((v₁ : K) - (v₃ : K) + (1 : K)) ≠ 0)
    (hv_nz2 : ((v₁ : K) + (1 : K)) ≠ 0)
    (hs_nz1 : (((36 : K) * s) + (19 : K)) ≠ 0)
    (hs_nz2 : (((76 : K) * (s * s) * (v₁ : K)) - ((76 : K) * (s * s) * (v₃ : K)) + ((76 : K) * (s * s)) + ((81 : K) * (v₁ : K)) + (81 : K)) ≠ 0)
    (hs_nz3 : (s + (1 : K)) ≠ 0)
    (hs_nz4 : (s - (2 : K)) ≠ 0)
    (hs_nz5 : (s - (3 : K)) ≠ 0) :
    B1StepStgCond ⟨.XE (.TL), .XR, .XE (.TL), .XL, .XL, .XE (.TR), .XL, .XE (.TE 0), .XR, .XL, .XL, .XL, .XE (.TE 0), .XL, .XL, .XL⟩ (v₁) (2 * v₁ - v₃ + 1) (v₃) (c₁) c₂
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
  try generalize h__d4 : (((76 : K) * (s * s) * (v₁ : K)) - ((76 : K) * (s * s) * (v₃ : K)) + ((76 : K) * (s * s)) + ((81 : K) * (v₁ : K)) + (81 : K)) = d__4 at *
  try generalize h__d1 : ((v₁ : K) - (v₃ : K) + (1 : K)) = d__1 at *
  try generalize h__d3 : (((36 : K) * s) + (19 : K)) = d__3 at *
  try generalize h__d2 : ((v₁ : K) + (1 : K)) = d__2 at *
  try generalize h__d5 : (s + (1 : K)) = d__5 at *
  try generalize h__d6 : (s - (2 : K)) = d__6 at *
  try generalize h__d7 : (s - (3 : K)) = d__7 at *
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
private theorem cHA_Bp_mid_R0_cond {K : Type u} [Field K] [CharZero K]
    (v₁ v₂ v₃ : ℤ) {c₁ c₂ s : K}
    (hc1 : c₁ ≠ 0) (hc2 : c₂ ≠ 0) (hs : s ≠ 0)
    (hv1 : v₁ ≤ -2)
    (hv2 : v₂ = 2 * v₁ - v₃ + 1)
    (hcmp : v₃ < 3 * v₁ + 3)
    (hv_nz1 : ((v₁ : K) - (v₃ : K) + (1 : K)) ≠ 0)
    (hv_nz2 : ((v₁ : K) + (1 : K)) ≠ 0)
    (hs_nz1 : (((36 : K) * s) + (19 : K)) ≠ 0)
    (hs_nz2 : (((76 : K) * (s * s) * (v₁ : K)) - ((76 : K) * (s * s) * (v₃ : K)) + ((76 : K) * (s * s)) + ((81 : K) * (v₁ : K)) + (81 : K)) ≠ 0)
    (hs_nz3 : (s + (1 : K)) ≠ 0)
    (hs_nz4 : (s - (2 : K)) ≠ 0)
    (hs_nz5 : (s - (3 : K)) ≠ 0) :
    B1StepStgCond ⟨.XE (.TL), .XR, .XE (.TL), .XL, .XL, .XE (.TR), .XL, .XE (.TE 0), .XR, .XL, .XL, .XL, .XE (.TE 0), .XL, .XL, .XL⟩ (v₁) (2 * v₁ - v₃ + 1) (v₃) (c₁) c₂
      ⟨(-v₃), 0, (-v₂), (-v₂ + v₃ - 1)⟩ ⟨(-v₃), 0, (-v₂), (-v₂ + v₃ - 1)⟩ ⟨(-v₃), 0, (-v₂), (-v₂ + v₃ - 1)⟩
      ⟨⟨5, 0, [(-(2 : K))]⟩, ⟨5, 1, [(-(4 : K) * c₁)]⟩, ⟨5, 0, [(((1 : K)) / (c₂))]⟩, ⟨5, 1, [((((2 : K) * c₁)) / (c₂))]⟩⟩
      ⟨⟨5, 0, [(-(2 : K))]⟩, ⟨5, 1, [(-(6 : K) * c₁)]⟩, ⟨5, 0, [(((1 : K)) / (c₂))]⟩, ⟨5, 1, [((((3 : K) * c₁)) / (c₂))]⟩⟩
      ⟨⟨5, 0, [(-s - (1 : K))]⟩, ⟨5, 1, [(((-(3 : K) * c₁ * s - (3 : K) * c₁)) / (s))]⟩, ⟨5, 0, [((s) / (c₂))]⟩, ⟨5, 1, [((((3 : K) * c₁)) / (c₂))]⟩⟩
      ⟨(-v₃), (v₁ - v₃ + 1), (-v₂), (v₁ - v₂)⟩ ⟨(-v₃), (v₁ + v₂ - v₃ + 2), (-2 * v₂ - 1), (v₁ - v₂)⟩ ⟨(-v₁ - 1), (-v₁ + v₃ - 1), (-v₁ - v₂ + v₃ - 1), (-v₁ - v₂ + 2 * v₃ - 2)⟩
      ⟨⟨5, 1, [(((-(4 : K) * c₁)) / (c₂))]⟩,
       ⟨5, 1, [(((-(6 : K) * c₁)) / (c₂))]⟩,
       ⟨5, 1, [(((-(3 : K) * c₁ * s - (3 : K) * c₁)) / (c₂))]⟩,
       ⟨5, 0, [(4 : K)]⟩,
       ⟨5, 0, [(((-s - (1 : K))) / (c₂)), ((((6 : K) * c₁ * s + (6 : K) * c₁)) / (c₂ * s))]⟩,
       ⟨5, 1, [(((-(6 : K) * c₁)) / (c₂ * c₂))]⟩,
       ⟨5, 1, [((((2 : K) * c₁ * s)) / (c₂ * c₂)), (((-(12 : K) * c₁ * c₁)) / (c₂ * c₂))]⟩,
       ⟨5, 2, [((((9 : K) * c₁ * c₁)) / (c₂ * c₂))]⟩,
       ⟨5, 1, [(((-(8 : K) * c₁ * s - (8 : K) * c₁)) / (c₂))]⟩,
       ⟨5, 3, [(((-(18 : K) * c₁ * c₁ * c₁ * s - (18 : K) * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂))]⟩,
       ⟨5, 3, [((((72 : K) * c₁ * c₁ * c₁)) / (c₂ * c₂))]⟩,
       ⟨5, 2, [(((-(36 : K) * c₁ * c₁ * s - (36 : K) * c₁ * c₁)) / (c₂ * s))]⟩,
       ⟨5, 2, [(((-(12 : K) * c₁ * c₁ * s - (12 : K) * c₁ * c₁)) / (c₂)), (((-(72 : K) * c₁ * c₁ * c₁ * s - (72 : K) * c₁ * c₁ * c₁)) / (c₂ * s))]⟩,
       ⟨5, 3, [(((-(72 : K) * c₁ * c₁ * c₁ * s - (72 : K) * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂))]⟩,
       ⟨5, 1, [((8 : K) * c₁)]⟩,
       ⟨5, 1, [(((-(2 : K) * c₁ * s - (2 : K) * c₁)) / (c₂))]⟩,
       ⟨5, -1, [(((-c₂ * c₂)) / ((6 : K) * c₁)), (((-c₂ * c₂)) / (s))]⟩,
       ⟨5, 1, [((((9 : K) * c₁)) / ((2 : K) * s))]⟩,
       ⟨5, 0, [(1 : K), (((-(6 : K) * c₁)) / (s))]⟩,
       ⟨5, 0, [(1 : K), ((((6 : K) * c₁)) / (s))]⟩,
       ⟨5, 0, [(1 : K), (((-(6 : K) * c₁)) / (s))]⟩,
       ⟨3, 0, [c₁, (((-(6 : K) * (v₁ : K) * c₁ * c₁)) / (s)), ((((18 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ - (18 : K) * (v₁ : K) * c₁ * c₁ * c₁)) / (s * s))]⟩,
       ⟨3, 0, [c₂, (((-(12 : K) * (v₁ : K) * c₁ * c₂ + (6 : K) * (v₃ : K) * c₁ * c₂ - (6 : K) * c₁ * c₂)) / (s)), ((((72 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₂ - (72 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₂ + (36 : K) * (v₁ : K) * c₁ * c₁ * c₂ + (18 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₂ - (18 : K) * (v₃ : K) * c₁ * c₁ * c₂)) / (s * s))]⟩,
       ⟨3, 0, [(1 : K), (((-(6 : K) * (v₃ : K) * c₁)) / (s)), ((((18 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ - (18 : K) * (v₃ : K) * c₁ * c₁)) / (s * s))]⟩,
       ⟨5, 0, [c₁, ((((6 : K) * (v₁ : K) * c₁ * c₁)) / (s)), ((((18 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ - (18 : K) * (v₁ : K) * c₁ * c₁ * c₁)) / (s * s)), ((((36 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ - (108 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ + (72 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁)) / (s * s * s)), ((((54 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (324 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (594 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (324 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / (s * s * s * s))]⟩,
       ⟨5, 0, [c₂, ((((12 : K) * (v₁ : K) * c₁ * c₂ - (6 : K) * (v₃ : K) * c₁ * c₂ + (6 : K) * c₁ * c₂)) / (s)), ((((72 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₂ - (72 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₂ + (36 : K) * (v₁ : K) * c₁ * c₁ * c₂ + (18 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₂ - (18 : K) * (v₃ : K) * c₁ * c₁ * c₂)) / (s * s)), ((((288 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₂ - (432 : K) * (v₁ : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₂ + (216 : K) * (v₁ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₂ - (72 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₂ - (36 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₂ + (36 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₂)) / (s * s * s)), ((((864 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₂ - (1728 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₂ - (864 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₂ + (1296 : K) * (v₁ : K) * (v₁ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₂ + (1296 : K) * (v₁ : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₂ - (216 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₂ - (432 : K) * (v₁ : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₂ - (648 : K) * (v₁ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₂ + (216 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₂ + (216 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₂ + (54 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₂ + (108 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₂ - (54 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₂ - (108 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₂)) / (s * s * s * s))]⟩,
       ⟨1, 0, [(1 : K)]⟩,
       ⟨1, 0, [c₁]⟩,
       ⟨5, 0, [c₂, (((-(12 : K) * (v₁ : K) * c₁ * c₂ + (6 : K) * (v₃ : K) * c₁ * c₂ - (6 : K) * c₁ * c₂)) / (s)), ((((72 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₂ - (72 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₂ + (36 : K) * (v₁ : K) * c₁ * c₁ * c₂ + (18 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₂ - (18 : K) * (v₃ : K) * c₁ * c₁ * c₂)) / (s * s)), (((-(288 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₂ + (432 : K) * (v₁ : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₂ - (216 : K) * (v₁ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₂ + (72 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₂ + (36 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₂ - (36 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₂)) / (s * s * s)), ((((864 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₂ - (1728 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₂ - (864 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₂ + (1296 : K) * (v₁ : K) * (v₁ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₂ + (1296 : K) * (v₁ : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₂ - (216 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₂ - (432 : K) * (v₁ : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₂ - (648 : K) * (v₁ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₂ + (216 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₂ + (216 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₂ + (54 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₂ + (108 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₂ - (54 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₂ - (108 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₂)) / (s * s * s * s))]⟩,
       ⟨5, 0, [(1 : K), (((-(6 : K) * (v₃ : K) * c₁)) / (s)), ((((18 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ - (18 : K) * (v₃ : K) * c₁ * c₁)) / (s * s)), (((-(36 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ + (108 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ - (72 : K) * (v₃ : K) * c₁ * c₁ * c₁)) / (s * s * s)), ((((54 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ - (324 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ + (594 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ - (324 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁)) / (s * s * s * s))]⟩,
       ⟨3, 0, [(((-c₁ * s - c₁)) / (c₂)), ((((6 : K) * (v₁ : K) * c₁ * c₁ * s + (6 : K) * (v₁ : K) * c₁ * c₁ + (6 : K) * c₁ * c₁ * s + (6 : K) * c₁ * c₁)) / (c₂ * s)), (((-(18 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * s - (18 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ - (18 : K) * (v₁ : K) * c₁ * c₁ * c₁ * s - (18 : K) * (v₁ : K) * c₁ * c₁ * c₁)) / (c₂ * s * s))]⟩,
       ⟨3, 0, [(-s + (3 : K)), ((((12 : K) * (v₁ : K) * c₁ * s + (12 : K) * (v₁ : K) * c₁ - (6 : K) * (v₃ : K) * c₁ * s - (30 : K) * (v₃ : K) * c₁ + (12 : K) * c₁ * s + (12 : K) * c₁)) / (s)), (((-(72 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * s - (72 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ + (72 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * s + (72 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ - (108 : K) * (v₁ : K) * c₁ * c₁ * s - (108 : K) * (v₁ : K) * c₁ * c₁ - (18 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * s + (54 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ + (54 : K) * (v₃ : K) * c₁ * c₁ * s - (18 : K) * (v₃ : K) * c₁ * c₁ - (36 : K) * c₁ * c₁ * s - (36 : K) * c₁ * c₁)) / (s * s))]⟩,
       ⟨3, 1, [(((-(2 : K) * c₁ * s * s + (4 : K) * c₁ * s + (6 : K) * c₁)) / (c₂)), ((((24 : K) * (v₁ : K) * c₁ * c₁ * s * s + (48 : K) * (v₁ : K) * c₁ * c₁ * s + (24 : K) * (v₁ : K) * c₁ * c₁ - (12 : K) * (v₃ : K) * c₁ * c₁ * s * s - (72 : K) * (v₃ : K) * c₁ * c₁ * s - (60 : K) * (v₃ : K) * c₁ * c₁ + (24 : K) * c₁ * c₁ * s * s + (48 : K) * c₁ * c₁ * s + (24 : K) * c₁ * c₁)) / (c₂ * s)), (((-(144 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * s * s - (288 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * s - (144 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ + (144 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * s * s + (288 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * s + (144 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ - (216 : K) * (v₁ : K) * c₁ * c₁ * c₁ * s * s - (432 : K) * (v₁ : K) * c₁ * c₁ * c₁ * s - (216 : K) * (v₁ : K) * c₁ * c₁ * c₁ - (36 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * s * s + (72 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * s + (108 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ + (108 : K) * (v₃ : K) * c₁ * c₁ * c₁ * s * s + (72 : K) * (v₃ : K) * c₁ * c₁ * c₁ * s - (36 : K) * (v₃ : K) * c₁ * c₁ * c₁ - (72 : K) * c₁ * c₁ * c₁ * s * s - (144 : K) * c₁ * c₁ * c₁ * s - (72 : K) * c₁ * c₁ * c₁)) / (c₂ * s * s))]⟩,
       ⟨5, 1, [(((-(6 : K) * c₁ * c₁)) / (c₂ * c₂)), (((-(36 : K) * (v₁ : K) * c₁ * c₁ * c₁)) / (s * c₂ * c₂)), (((-(108 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ + (108 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * s * s)), (((-(216 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (648 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (432 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * s * s * s)), (((-(324 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (1944 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (3564 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (1944 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * s * s * s * s))]⟩,
       ⟨5, 1, [(((-(6 : K) * c₁)) / (c₂)), (((-(72 : K) * (v₁ : K) * c₁ * c₁ + (36 : K) * (v₃ : K) * c₁ * c₁ - (36 : K) * c₁ * c₁)) / (c₂ * s)), (((-(432 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ + (432 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ - (216 : K) * (v₁ : K) * c₁ * c₁ * c₁ - (108 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ + (108 : K) * (v₃ : K) * c₁ * c₁ * c₁)) / (c₂ * s * s)), (((-(1728 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ + (2592 : K) * (v₁ : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ - (1296 : K) * (v₁ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ + (432 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ + (216 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ - (216 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁)) / (c₂ * s * s * s)), (((-(5184 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (10368 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (5184 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (7776 : K) * (v₁ : K) * (v₁ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (7776 : K) * (v₁ : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (1296 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (2592 : K) * (v₁ : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (3888 : K) * (v₁ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (1296 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (1296 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (324 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (648 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (324 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (648 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / (c₂ * s * s * s * s))]⟩,
       ⟨5, 2, [((((9 : K) * c₁ * c₁)) / (c₂ * c₂)), (((-(54 : K) * (v₃ : K) * c₁ * c₁ * c₁)) / (s * c₂ * c₂)), ((((162 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ - (162 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * s * s)), (((-(324 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (972 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (648 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * s * s * s)), ((((486 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (2916 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (5346 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (2916 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * s * s * s * s))]⟩,
       ⟨5, 3, [((((18 : K) * c₁ * c₁ * c₁ * s)) / (c₂ * c₂ * c₂)), (((-(216 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ + (108 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ - (216 : K) * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂)), ((((1296 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (1296 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (1944 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (324 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (972 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (648 : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / (s * c₂ * c₂ * c₂)), (((-(5184 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (7776 : K) * (v₁ : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (7776 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (3888 : K) * (v₁ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (7776 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (2592 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (648 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (1944 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (1296 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / (s * s * c₂ * c₂ * c₂)), ((((15552 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (31104 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (15552 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (23328 : K) * (v₁ : K) * (v₁ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (23328 : K) * (v₁ : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (3888 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (7776 : K) * (v₁ : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (11664 : K) * (v₁ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (3888 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (3888 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (972 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (1944 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (972 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (1944 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂ * s * s * s))]⟩,
       ⟨1, 2, [((((9 : K) * c₁ * c₁)) / (c₂ * c₂))]⟩,
       ⟨5, 4, [((((108 : K) * c₁ * c₁ * c₁ * c₁ * s)) / (c₂ * c₂ * c₂ * c₂)), (((-(648 : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂ * c₂)), (((-(7776 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (3888 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (3888 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / (s * c₂ * c₂ * c₂ * c₂)), ((((46656 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (23328 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (23328 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / (s * s * c₂ * c₂ * c₂ * c₂)), ((((279936 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (279936 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (139968 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (69984 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (69984 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / (s * s * s * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨5, 4, [((((108 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s + (108 : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂ * c₂ * c₂)), ((((648 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s + (648 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (648 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s - (648 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / (s * c₂ * c₂ * c₂ * c₂ * c₂)), ((((1944 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s + (1944 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (3888 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s - (3888 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (1944 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s - (1944 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (1944 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s + (1944 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (1944 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s - (1944 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / (s * s * c₂ * c₂ * c₂ * c₂ * c₂)), ((((3888 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s + (3888 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (11664 : K) * (v₁ : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s - (11664 : K) * (v₁ : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (11664 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s - (11664 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (11664 : K) * (v₁ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s + (11664 : K) * (v₁ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (7776 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s + (7776 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (3888 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s - (3888 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (11664 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s + (11664 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (7776 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s - (7776 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / (s * s * s * c₂ * c₂ * c₂ * c₂ * c₂)), ((((5832 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s + (5832 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (23328 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s - (23328 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (34992 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s - (34992 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (34992 : K) * (v₁ : K) * (v₁ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s + (34992 : K) * (v₁ : K) * (v₁ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (34992 : K) * (v₁ : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s + (34992 : K) * (v₁ : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (64152 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s + (64152 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (23328 : K) * (v₁ : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s - (23328 : K) * (v₁ : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (34992 : K) * (v₁ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s + (34992 : K) * (v₁ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (58320 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s - (58320 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (34992 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s - (34992 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (5832 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s + (5832 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (34992 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s - (34992 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (64152 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s + (64152 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (34992 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s - (34992 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / (s * s * s * s * c₂ * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨3, 4, [((((324 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s + (324 : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂ * c₂ * c₂)), ((((3240 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s + (3240 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (5184 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s - (5184 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (1296 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s + (1296 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / (s * c₂ * c₂ * c₂ * c₂ * c₂)), ((((5832 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s + (5832 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (31104 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s - (31104 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (3888 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (13608 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s - (9720 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (31104 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s + (31104 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (3888 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (11664 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s - (15552 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (3888 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (7776 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s - (3888 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / (s * s * c₂ * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨5, 5, [(((-(216 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (216 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s)) / (c₂ * c₂ * c₂ * c₂ * c₂)), ((((1296 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s + (1296 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂ * c₂ * c₂)), ((((15552 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s + (15552 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (7776 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s - (7776 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (7776 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s + (7776 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / (s * c₂ * c₂ * c₂ * c₂ * c₂)), (((-(93312 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s - (93312 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (46656 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s + (46656 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (46656 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s - (46656 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / (s * s * c₂ * c₂ * c₂ * c₂ * c₂)), (((-(559872 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s - (559872 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (559872 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s + (559872 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (279936 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s - (279936 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (139968 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s - (139968 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (139968 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s + (139968 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / (s * s * s * c₂ * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨5, 4, [((((108 : K) * c₁ * c₁ * c₁ * c₁ * s + (108 : K) * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂ * c₂)), ((((1296 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s + (1296 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (1296 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s - (1296 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (648 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s + (648 : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / (s * c₂ * c₂ * c₂ * c₂)), ((((7776 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s + (7776 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (15552 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s - (15552 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (3888 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s + (3888 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (7776 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s + (7776 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (7776 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s - (7776 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / (s * s * c₂ * c₂ * c₂ * c₂)), ((((31104 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s + (31104 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (93312 : K) * (v₁ : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s - (93312 : K) * (v₁ : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (93312 : K) * (v₁ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s + (93312 : K) * (v₁ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (46656 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s - (46656 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (7776 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s - (7776 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (31104 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s - (31104 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (46656 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s + (46656 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (15552 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s - (15552 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / (s * s * s * c₂ * c₂ * c₂ * c₂)), ((((93312 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s + (93312 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (373248 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s - (373248 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (93312 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s - (93312 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (559872 : K) * (v₁ : K) * (v₁ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s + (559872 : K) * (v₁ : K) * (v₁ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (23328 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s - (23328 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (373248 : K) * (v₁ : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s - (373248 : K) * (v₁ : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (279936 : K) * (v₁ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s + (279936 : K) * (v₁ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (93312 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s - (93312 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (23328 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s + (23328 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (93312 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s + (93312 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (186624 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s - (186624 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (186624 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s + (186624 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (93312 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s - (93312 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂ * c₂ * s * s * s * s))]⟩,
       ⟨5, 4, [((((108 : K) * c₁ * c₁ * c₁ * c₁ * s + (108 : K) * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂ * c₂)), ((((1296 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s + (1296 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (1296 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s - (1296 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (648 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s + (648 : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / (s * c₂ * c₂ * c₂ * c₂)), ((((7776 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s + (7776 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (15552 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s - (15552 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (3888 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s + (3888 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (7776 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s + (7776 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (7776 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s - (7776 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / (s * s * c₂ * c₂ * c₂ * c₂)), ((((31104 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s + (31104 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (93312 : K) * (v₁ : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s - (93312 : K) * (v₁ : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (93312 : K) * (v₁ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s + (93312 : K) * (v₁ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (46656 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s - (46656 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (7776 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s - (7776 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (31104 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s - (31104 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (46656 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s + (46656 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (15552 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s - (15552 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / (s * s * s * c₂ * c₂ * c₂ * c₂)), ((((93312 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s + (93312 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (373248 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s - (373248 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (93312 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s - (93312 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (559872 : K) * (v₁ : K) * (v₁ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s + (559872 : K) * (v₁ : K) * (v₁ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (23328 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s - (23328 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (373248 : K) * (v₁ : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s - (373248 : K) * (v₁ : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (279936 : K) * (v₁ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s + (279936 : K) * (v₁ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (93312 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s - (93312 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (23328 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s + (23328 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (93312 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s + (93312 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (186624 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s - (186624 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (186624 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s + (186624 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (93312 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s - (93312 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂ * c₂ * s * s * s * s))]⟩,
       ⟨3, 0, [(-(3 : K)), (((-(12 : K) * (v₁ : K) * c₁ + (30 : K) * (v₃ : K) * c₁ - (12 : K) * c₁)) / (s)), ((((72 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ - (72 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ + (36 : K) * (v₁ : K) * c₁ * c₁ * s + (108 : K) * (v₁ : K) * c₁ * c₁ - (54 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ - (36 : K) * (v₃ : K) * c₁ * c₁ * s + (18 : K) * (v₃ : K) * c₁ * c₁ + (36 : K) * c₁ * c₁ * s + (36 : K) * c₁ * c₁)) / (s * s))]⟩,
       ⟨5, 1, [((2 : K) * s), (-(12 : K) * (v₁ : K) * c₁ + (12 : K) * (v₃ : K) * c₁ - (12 : K) * c₁), ((((36 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ - (72 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ - (36 : K) * (v₁ : K) * c₁ * c₁ + (36 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ + (36 : K) * (v₃ : K) * c₁ * c₁ - (72 : K) * c₁ * c₁)) / (s)), (((-(72 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ + (216 : K) * (v₁ : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ + (432 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ - (216 : K) * (v₁ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ - (864 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ + (936 : K) * (v₁ : K) * c₁ * c₁ * c₁ + (72 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ + (432 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ - (936 : K) * (v₃ : K) * c₁ * c₁ * c₁ + (432 : K) * c₁ * c₁ * c₁)) / (s * s)), ((((108 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ - (432 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ - (1512 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ + (648 : K) * (v₁ : K) * (v₁ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ + (4536 : K) * (v₁ : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ - (1404 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ - (432 : K) * (v₁ : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ - (4536 : K) * (v₁ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ + (2808 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ + (216 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ + (108 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ + (1512 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ - (1404 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ - (216 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁)) / (s * s * s))]⟩,
       ⟨5, 0, [(((-c₂)) / (c₁)), (((-(6 : K) * (v₁ : K) * c₂ + (6 : K) * (v₃ : K) * c₂ - (6 : K) * c₂)) / (s)), (((-(18 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₂ + (36 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₂ - (18 : K) * (v₁ : K) * c₁ * c₂ - (18 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₂ + (18 : K) * (v₃ : K) * c₁ * c₂)) / (s * s)), (((-(36 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₂ + (108 : K) * (v₁ : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₂ - (108 : K) * (v₁ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₂ + (36 : K) * (v₁ : K) * c₁ * c₁ * c₂ + (36 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₂ - (36 : K) * (v₃ : K) * c₁ * c₁ * c₂)) / (s * s * s)), (((-(54 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₂ + (216 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₂ + (108 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₂ - (324 : K) * (v₁ : K) * (v₁ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₂ - (324 : K) * (v₁ : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₂ + (54 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₂ + (216 : K) * (v₁ : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₂ + (324 : K) * (v₁ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₂ - (108 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₂ - (108 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₂ - (54 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₂ - (108 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₂ + (54 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₂ + (108 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₂)) / (s * s * s * s))]⟩,
       ⟨1, 0, [(((-(1 : K))) / ((3 : K)))]⟩,
       ⟨1, -1, [(((1 : K)) / ((2 : K) * s))]⟩,
       ⟨3, 0, [(((-c₁)) / (c₂)), ((((6 : K) * (v₁ : K) * c₁ * c₁ - (6 : K) * (v₃ : K) * c₁ * c₁ + (6 : K) * c₁ * c₁)) / (c₂ * s)), (((-(18 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ + (36 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ - (54 : K) * (v₁ : K) * c₁ * c₁ * c₁ - (18 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ + (54 : K) * (v₃ : K) * c₁ * c₁ * c₁ - (36 : K) * c₁ * c₁ * c₁)) / (c₂ * s * s))]⟩,
       ⟨⟨1, 0, [(((-(4 : K))) / ((3 : K)))]⟩, ⟨1, 0, [((((4 : K) * c₁)) / (s))]⟩, ⟨1, 0, [(((s + (1 : K))) / ((3 : K) * c₂))]⟩, ⟨1, 0, [(((-c₁ * s - c₁)) / (c₂ * s))]⟩⟩,
       ⟨⟨3, 0, [(-(3 : K)), (((-(12 : K) * (v₁ : K) * c₁ + (30 : K) * (v₃ : K) * c₁ - (12 : K) * c₁)) / (s)), ((((72 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ - (72 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ + (36 : K) * (v₁ : K) * c₁ * c₁ * s + (108 : K) * (v₁ : K) * c₁ * c₁ - (54 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ - (36 : K) * (v₃ : K) * c₁ * c₁ * s + (18 : K) * (v₃ : K) * c₁ * c₁ + (36 : K) * c₁ * c₁ * s + (36 : K) * c₁ * c₁)) / (s * s))]⟩, ⟨3, -1, [(((-c₂)) / ((2 : K))), ((((v₁ : K) * c₁ * c₂ + (2 : K) * (v₃ : K) * c₁ * c₂ - (2 : K) * c₁ * c₂)) / (s)), ((((15 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₂ - (36 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₂ + (6 : K) * (v₁ : K) * c₁ * c₁ * c₂ * s + (21 : K) * (v₁ : K) * c₁ * c₁ * c₂ + (12 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₂ - (6 : K) * (v₃ : K) * c₁ * c₁ * c₂ * s + (6 : K) * c₁ * c₁ * c₂ * s + (6 : K) * c₁ * c₁ * c₂)) / (s * s))]⟩, ⟨3, 1, [(((-(6 : K) * c₁)) / (c₂ * c₂))]⟩, ⟨3, 0, [(((-c₁)) / (c₂)), ((((6 : K) * (v₁ : K) * c₁ * c₁ - (6 : K) * (v₃ : K) * c₁ * c₁ + (6 : K) * c₁ * c₁)) / (c₂ * s)), (((-(18 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ + (36 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ - (54 : K) * (v₁ : K) * c₁ * c₁ * c₁ - (18 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ + (54 : K) * (v₃ : K) * c₁ * c₁ * c₁ - (36 : K) * c₁ * c₁ * c₁)) / (c₂ * s * s))]⟩⟩,
       ⟨⟨5, 1, [((2 : K) * s), (-(12 : K) * (v₁ : K) * c₁ + (12 : K) * (v₃ : K) * c₁ - (12 : K) * c₁), ((((36 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ - (72 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ - (36 : K) * (v₁ : K) * c₁ * c₁ + (36 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ + (36 : K) * (v₃ : K) * c₁ * c₁ - (72 : K) * c₁ * c₁)) / (s)), (((-(72 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ + (216 : K) * (v₁ : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ + (432 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ - (216 : K) * (v₁ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ - (864 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ + (936 : K) * (v₁ : K) * c₁ * c₁ * c₁ + (72 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ + (432 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ - (936 : K) * (v₃ : K) * c₁ * c₁ * c₁ + (432 : K) * c₁ * c₁ * c₁)) / (s * s)), ((((108 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ - (432 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ - (1512 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ + (648 : K) * (v₁ : K) * (v₁ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ + (4536 : K) * (v₁ : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ - (1404 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ - (432 : K) * (v₁ : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ - (4536 : K) * (v₁ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ + (2808 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ + (216 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ + (108 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ + (1512 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ - (1404 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ - (216 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁)) / (s * s * s))]⟩, ⟨5, 2, [((9 : K) * c₁), (((-(54 : K) * (v₁ : K) * c₁ * c₁ + (54 : K) * (v₃ : K) * c₁ * c₁ - (54 : K) * c₁ * c₁)) / (s)), ((((162 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ - (324 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ - (162 : K) * (v₁ : K) * c₁ * c₁ * c₁ + (162 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ + (162 : K) * (v₃ : K) * c₁ * c₁ * c₁ - (324 : K) * c₁ * c₁ * c₁)) / (s * s)), (((-(324 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ + (972 : K) * (v₁ : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ + (1944 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ - (972 : K) * (v₁ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ - (3888 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ + (4212 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ + (324 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ + (1944 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ - (4212 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ + (1944 : K) * c₁ * c₁ * c₁ * c₁)) / (s * s * s)), ((((486 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (1944 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (6804 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (2916 : K) * (v₁ : K) * (v₁ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (20412 : K) * (v₁ : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (6318 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (1944 : K) * (v₁ : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (20412 : K) * (v₁ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (12636 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (972 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (486 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (6804 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (6318 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (972 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / (s * s * s * s))]⟩, ⟨5, 1, [(((-(2 : K) * s)) / (c₂)), (((-(12 : K) * (v₁ : K) * c₁ + (12 : K) * (v₃ : K) * c₁)) / (c₂)), (((-(36 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ + (72 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ + (36 : K) * (v₁ : K) * c₁ * c₁ - (36 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ - (36 : K) * (v₃ : K) * c₁ * c₁ + (72 : K) * c₁ * c₁)) / (c₂ * s)), (((-(72 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ + (216 : K) * (v₁ : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ + (216 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ - (216 : K) * (v₁ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ - (432 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ + (288 : K) * (v₁ : K) * c₁ * c₁ * c₁ + (72 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ + (216 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ - (288 : K) * (v₃ : K) * c₁ * c₁ * c₁)) / (c₂ * s * s)), (((-(108 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ + (432 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ + (648 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ - (648 : K) * (v₁ : K) * (v₁ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ - (1944 : K) * (v₁ : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ + (108 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ + (432 : K) * (v₁ : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ + (1944 : K) * (v₁ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ - (216 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ - (648 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ - (108 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ - (648 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ + (108 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ + (648 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁)) / (c₂ * s * s * s))]⟩, ⟨5, 2, [(((-(9 : K) * c₁)) / (c₂)), (((-(54 : K) * (v₁ : K) * c₁ * c₁ + (54 : K) * (v₃ : K) * c₁ * c₁ - (54 : K) * c₁ * c₁)) / (c₂ * s)), (((-(162 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ + (324 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ - (162 : K) * (v₁ : K) * c₁ * c₁ * c₁ - (162 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ + (162 : K) * (v₃ : K) * c₁ * c₁ * c₁)) / (c₂ * s * s)), (((-(324 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ + (972 : K) * (v₁ : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ - (972 : K) * (v₁ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ + (324 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ + (324 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ - (324 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁)) / (c₂ * s * s * s)), (((-(486 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (1944 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (972 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (2916 : K) * (v₁ : K) * (v₁ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (2916 : K) * (v₁ : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (486 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (1944 : K) * (v₁ : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (2916 : K) * (v₁ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (972 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (972 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (486 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (972 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (486 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (972 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / (c₂ * s * s * s * s))]⟩⟩⟩ := by
  dsimp (config := { zeta := true, beta := true, iota := true, proj := true }) only [B1StepStgCond]
  try generalize h__d4 : (((76 : K) * (s * s) * (v₁ : K)) - ((76 : K) * (s * s) * (v₃ : K)) + ((76 : K) * (s * s)) + ((81 : K) * (v₁ : K)) + (81 : K)) = d__4 at *
  try generalize h__d1 : ((v₁ : K) - (v₃ : K) + (1 : K)) = d__1 at *
  try generalize h__d3 : (((36 : K) * s) + (19 : K)) = d__3 at *
  try generalize h__d2 : ((v₁ : K) + (1 : K)) = d__2 at *
  try generalize h__d5 : (s + (1 : K)) = d__5 at *
  try generalize h__d6 : (s - (2 : K)) = d__6 at *
  try generalize h__d7 : (s - (3 : K)) = d__7 at *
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
private theorem cHA_Bp_mid_R1_cond {K : Type u} [Field K] [CharZero K]
    (v₁ v₂ v₃ : ℤ) {c₁ c₂ s : K}
    (hc1 : c₁ ≠ 0) (hc2 : c₂ ≠ 0) (hs : s ≠ 0)
    (hv1 : v₁ ≤ -2)
    (hv2 : v₂ = 2 * v₁ - v₃ + 1)
    (hcmp : v₃ < 3 * v₁ + 3)
    (hv_nz1 : ((v₁ : K) - (v₃ : K) + (1 : K)) ≠ 0)
    (hv_nz2 : ((v₁ : K) + (1 : K)) ≠ 0)
    (hs_nz1 : (((36 : K) * s) + (19 : K)) ≠ 0)
    (hs_nz2 : (((76 : K) * (s * s) * (v₁ : K)) - ((76 : K) * (s * s) * (v₃ : K)) + ((76 : K) * (s * s)) + ((81 : K) * (v₁ : K)) + (81 : K)) ≠ 0)
    (hs_nz3 : (s + (1 : K)) ≠ 0)
    (hs_nz4 : (s - (2 : K)) ≠ 0)
    (hs_nz5 : (s - (3 : K)) ≠ 0) :
    B1StepStgCond ⟨.XE (.TL), .XR, .XE (.TL), .XL, .XL, .XE (.TR), .XL, .XL, .XR, .XL, .XL, .XL, .XE (.TE 2), .XL, .XL, .XL⟩ (v₁) (2 * v₁ - v₃ + 1) (v₃) (c₁) c₂
      ⟨(-v₃), 0, (-v₂), (-v₂ + v₃ - 1)⟩ ⟨(-v₃), 0, (-v₂), (-v₂ + v₃ - 1)⟩ ⟨(-v₁ - 1), (-v₁ + v₃ - 1), (-v₁ - v₂ + v₃ - 1), (-v₁ - v₂ + 2 * v₃ - 2)⟩
      ⟨⟨5, 0, [(-(3 : K))]⟩, ⟨5, 1, [(((-(3 : K) * c₁)) / ((2 : K)))]⟩, ⟨5, 0, [(((2 : K)) / (c₂))]⟩, ⟨5, 1, [((c₁) / (c₂))]⟩⟩
      ⟨⟨5, 0, [(-(4 : K))]⟩, ⟨5, 1, [(((-(4 : K) * c₁)) / ((3 : K)))]⟩, ⟨5, 0, [(((3 : K)) / (c₂))]⟩, ⟨5, 1, [((c₁) / (c₂))]⟩⟩
      ⟨⟨5, 1, [((2 : K) * s), (-(12 : K) * (v₁ : K) * c₁ + (12 : K) * (v₃ : K) * c₁ - (12 : K) * c₁), ((((36 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ - (72 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ - (36 : K) * (v₁ : K) * c₁ * c₁ + (36 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ + (36 : K) * (v₃ : K) * c₁ * c₁ - (72 : K) * c₁ * c₁)) / (s)), (((-(72 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ + (216 : K) * (v₁ : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ + (432 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ - (216 : K) * (v₁ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ - (864 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ + (936 : K) * (v₁ : K) * c₁ * c₁ * c₁ + (72 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ + (432 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ - (936 : K) * (v₃ : K) * c₁ * c₁ * c₁ + (432 : K) * c₁ * c₁ * c₁)) / (s * s)), ((((108 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ - (432 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ - (1512 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ + (648 : K) * (v₁ : K) * (v₁ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ + (4536 : K) * (v₁ : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ - (1404 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ - (432 : K) * (v₁ : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ - (4536 : K) * (v₁ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ + (2808 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ + (216 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ + (108 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ + (1512 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ - (1404 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ - (216 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁)) / (s * s * s))]⟩, ⟨5, 2, [((9 : K) * c₁), (((-(54 : K) * (v₁ : K) * c₁ * c₁ + (54 : K) * (v₃ : K) * c₁ * c₁ - (54 : K) * c₁ * c₁)) / (s)), ((((162 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ - (324 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ - (162 : K) * (v₁ : K) * c₁ * c₁ * c₁ + (162 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ + (162 : K) * (v₃ : K) * c₁ * c₁ * c₁ - (324 : K) * c₁ * c₁ * c₁)) / (s * s)), (((-(324 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ + (972 : K) * (v₁ : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ + (1944 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ - (972 : K) * (v₁ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ - (3888 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ + (4212 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ + (324 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ + (1944 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ - (4212 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ + (1944 : K) * c₁ * c₁ * c₁ * c₁)) / (s * s * s)), ((((486 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (1944 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (6804 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (2916 : K) * (v₁ : K) * (v₁ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (20412 : K) * (v₁ : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (6318 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (1944 : K) * (v₁ : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (20412 : K) * (v₁ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (12636 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (972 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (486 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (6804 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (6318 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (972 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / (s * s * s * s))]⟩, ⟨5, 1, [(((-(2 : K) * s)) / (c₂)), (((-(12 : K) * (v₁ : K) * c₁ + (12 : K) * (v₃ : K) * c₁)) / (c₂)), (((-(36 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ + (72 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ + (36 : K) * (v₁ : K) * c₁ * c₁ - (36 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ - (36 : K) * (v₃ : K) * c₁ * c₁ + (72 : K) * c₁ * c₁)) / (c₂ * s)), (((-(72 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ + (216 : K) * (v₁ : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ + (216 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ - (216 : K) * (v₁ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ - (432 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ + (288 : K) * (v₁ : K) * c₁ * c₁ * c₁ + (72 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ + (216 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ - (288 : K) * (v₃ : K) * c₁ * c₁ * c₁)) / (c₂ * s * s)), (((-(108 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ + (432 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ + (648 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ - (648 : K) * (v₁ : K) * (v₁ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ - (1944 : K) * (v₁ : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ + (108 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ + (432 : K) * (v₁ : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ + (1944 : K) * (v₁ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ - (216 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ - (648 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ - (108 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ - (648 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ + (108 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ + (648 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁)) / (c₂ * s * s * s))]⟩, ⟨5, 2, [(((-(9 : K) * c₁)) / (c₂)), (((-(54 : K) * (v₁ : K) * c₁ * c₁ + (54 : K) * (v₃ : K) * c₁ * c₁ - (54 : K) * c₁ * c₁)) / (c₂ * s)), (((-(162 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ + (324 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ - (162 : K) * (v₁ : K) * c₁ * c₁ * c₁ - (162 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ + (162 : K) * (v₃ : K) * c₁ * c₁ * c₁)) / (c₂ * s * s)), (((-(324 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ + (972 : K) * (v₁ : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ - (972 : K) * (v₁ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ + (324 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ + (324 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ - (324 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁)) / (c₂ * s * s * s)), (((-(486 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (1944 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (972 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (2916 : K) * (v₁ : K) * (v₁ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (2916 : K) * (v₁ : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (486 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (1944 : K) * (v₁ : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (2916 : K) * (v₁ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (972 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (972 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (486 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (972 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (486 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (972 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / (c₂ * s * s * s * s))]⟩⟩
      ⟨(v₁ - 2 * v₃ + 1), (2 * v₁ - 2 * v₃ + 2), (-v₂), (v₁ - v₂)⟩ ⟨(-v₁ - 1), (v₁ + v₂ - v₃ + 2), (-v₁ - 2 * v₂ + v₃ - 2), (v₁ - v₂)⟩ ⟨(-2 * v₁ + v₃ - 2), (-2 * v₁ + 2 * v₃ - 2), (-2 * v₁ - v₂ + 2 * v₃ - 2), (-2 * v₁ - v₂ + 3 * v₃ - 3)⟩
      ⟨⟨5, 1, [(((-(3 : K) * c₁)) / (c₂))]⟩,
       ⟨5, 1, [(((-(4 : K) * c₁)) / (c₂))]⟩,
       ⟨5, 3, [(((-(18 : K) * c₁ * s)) / (c₂)), (0 : K), ((((1296 : K) * (v₁ : K) * c₁ * c₁ * c₁ - (1296 : K) * (v₃ : K) * c₁ * c₁ * c₁ + (1296 : K) * c₁ * c₁ * c₁)) / (c₂ * s)), (0 : K), (((-(46656 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (93312 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (69984 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (46656 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (69984 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (23328 : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / (c₂ * s * s * s))]⟩,
       ⟨5, 0, [(12 : K)]⟩,
       ⟨5, 1, [((((4 : K) * s)) / (c₂)), (((-(24 : K) * (v₁ : K) * c₁ + (24 : K) * (v₃ : K) * c₁ - (105 : K) * c₁)) / (c₂)), ((((72 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ - (144 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ + (414 : K) * (v₁ : K) * c₁ * c₁ + (72 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ - (414 : K) * (v₃ : K) * c₁ * c₁ + (342 : K) * c₁ * c₁)) / (c₂ * s)), (((-(144 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ + (432 : K) * (v₁ : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ - (594 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ - (432 : K) * (v₁ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ + (1188 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ + (3330 : K) * (v₁ : K) * c₁ * c₁ * c₁ + (144 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ - (594 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ - (3330 : K) * (v₃ : K) * c₁ * c₁ * c₁ + (3780 : K) * c₁ * c₁ * c₁)) / (c₂ * s * s)), ((((216 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ - (864 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ - (108 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ + (1296 : K) * (v₁ : K) * (v₁ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ + (324 : K) * (v₁ : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ - (20304 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ - (864 : K) * (v₁ : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ - (324 : K) * (v₁ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ + (40608 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ - (37476 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ + (216 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ + (108 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ - (20304 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ + (37476 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ - (17496 : K) * c₁ * c₁ * c₁ * c₁)) / (c₂ * s * s * s))]⟩,
       ⟨5, 2, [((((81 : K) * c₁)) / (c₂ * c₂)), ((((486 : K) * (v₁ : K) * c₁ * c₁ - (486 : K) * (v₃ : K) * c₁ * c₁ + (486 : K) * c₁ * c₁)) / (s * c₂ * c₂)), ((((1458 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ - (2916 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ + (1458 : K) * (v₁ : K) * c₁ * c₁ * c₁ + (1458 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ - (1458 : K) * (v₃ : K) * c₁ * c₁ * c₁)) / (c₂ * c₂ * s * s)), ((((2916 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ - (8748 : K) * (v₁ : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ + (8748 : K) * (v₁ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ - (2916 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ - (2916 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ + (2916 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * s * s * s)), ((((4374 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (17496 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (8748 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (26244 : K) * (v₁ : K) * (v₁ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (26244 : K) * (v₁ : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (4374 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (17496 : K) * (v₁ : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (26244 : K) * (v₁ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (8748 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (8748 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (4374 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (8748 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (4374 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (8748 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * s * s * s * s))]⟩,
       ⟨5, 2, [(((-(2 : K) * c₁ * s)) / (c₂ * c₂)), (((-(24 : K) * (v₁ : K) * c₁ * c₁ + (24 : K) * (v₃ : K) * c₁ * c₁ + (81 : K) * c₁ * c₁)) / ((2 : K) * c₂ * c₂)), (((-(36 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ + (72 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ + (279 : K) * (v₁ : K) * c₁ * c₁ * c₁ - (36 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ - (279 : K) * (v₃ : K) * c₁ * c₁ * c₁ + (315 : K) * c₁ * c₁ * c₁)) / (s * c₂ * c₂)), (((-(72 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ + (216 : K) * (v₁ : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ + (945 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ - (216 : K) * (v₁ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ - (1890 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ + (1017 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ + (72 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ + (945 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ - (1017 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * s * s)), (((-(108 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (432 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (2106 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (648 : K) * (v₁ : K) * (v₁ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (6318 : K) * (v₁ : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (108 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (432 : K) * (v₁ : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (6318 : K) * (v₁ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (216 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (2106 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (108 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (2106 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (108 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (2106 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * s * s * s))]⟩,
       ⟨5, 3, [(((-(9 : K) * c₁ * c₁)) / (c₂ * c₂)), (((-(54 : K) * (v₁ : K) * c₁ * c₁ * c₁ + (54 : K) * (v₃ : K) * c₁ * c₁ * c₁ - (54 : K) * c₁ * c₁ * c₁)) / (s * c₂ * c₂)), (((-(162 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ + (324 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ - (162 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ - (162 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ + (162 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * s * s)), (((-(324 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (972 : K) * (v₁ : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (972 : K) * (v₁ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (324 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (324 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (324 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * s * s * s)), (((-(486 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (1944 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (972 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (2916 : K) * (v₁ : K) * (v₁ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (2916 : K) * (v₁ : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (486 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (1944 : K) * (v₁ : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (2916 : K) * (v₁ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (972 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (972 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (486 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (972 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (486 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (972 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * s * s * s * s))]⟩,
       ⟨5, 2, [((((24 : K) * c₁ * s)) / (c₂)), (((-(144 : K) * (v₁ : K) * c₁ * c₁ + (144 : K) * (v₃ : K) * c₁ * c₁ - (144 : K) * c₁ * c₁)) / (c₂)), ((((432 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ - (864 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ - (432 : K) * (v₁ : K) * c₁ * c₁ * c₁ + (432 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ + (432 : K) * (v₃ : K) * c₁ * c₁ * c₁ - (864 : K) * c₁ * c₁ * c₁)) / (c₂ * s)), (((-(864 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ + (2592 : K) * (v₁ : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ + (5184 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ - (2592 : K) * (v₁ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ - (10368 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ + (11232 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ + (864 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ + (5184 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ - (11232 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ + (5184 : K) * c₁ * c₁ * c₁ * c₁)) / (c₂ * s * s)), ((((1296 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (5184 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (18144 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (7776 : K) * (v₁ : K) * (v₁ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (54432 : K) * (v₁ : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (16848 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (5184 : K) * (v₁ : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (54432 : K) * (v₁ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (33696 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (2592 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (1296 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (18144 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (16848 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (2592 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / (c₂ * s * s * s))]⟩,
       ⟨5, 5, [(((-(18 : K) * c₁ * c₁ * c₁ * s)) / (c₂ * c₂ * c₂)), (0 : K), ((((1296 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (1296 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (1296 : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / (s * c₂ * c₂ * c₂)), (0 : K), (((-(46656 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (93312 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (69984 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (46656 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (69984 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (23328 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂ * s * s * s))]⟩,
       ⟨5, 4, [(((-(54 : K) * c₁ * c₁ * c₁)) / (c₂ * c₂)), (((-(324 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ + (324 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ - (324 : K) * c₁ * c₁ * c₁ * c₁)) / (s * c₂ * c₂)), (((-(972 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (1944 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (972 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (972 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (972 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * s * s)), (((-(1944 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (5832 : K) * (v₁ : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (5832 : K) * (v₁ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (1944 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (1944 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (1944 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * s * s * s)), (((-(2916 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (11664 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (5832 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (17496 : K) * (v₁ : K) * (v₁ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (17496 : K) * (v₁ : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (2916 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (11664 : K) * (v₁ : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (17496 : K) * (v₁ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (5832 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (5832 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (2916 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (5832 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (2916 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (5832 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * s * s * s * s))]⟩,
       ⟨5, 3, [((((108 : K) * c₁ * c₁)) / (c₂)), (((-(648 : K) * (v₁ : K) * c₁ * c₁ * c₁ + (648 : K) * (v₃ : K) * c₁ * c₁ * c₁ - (648 : K) * c₁ * c₁ * c₁)) / (c₂ * s)), ((((1944 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ - (3888 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ - (1944 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ + (1944 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ + (1944 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ - (3888 : K) * c₁ * c₁ * c₁ * c₁)) / (c₂ * s * s)), (((-(3888 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (11664 : K) * (v₁ : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (23328 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (11664 : K) * (v₁ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (46656 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (50544 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (3888 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (23328 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (50544 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (23328 : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / (c₂ * s * s * s)), ((((5832 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (23328 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (81648 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (34992 : K) * (v₁ : K) * (v₁ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (244944 : K) * (v₁ : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (75816 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (23328 : K) * (v₁ : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (244944 : K) * (v₁ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (151632 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (11664 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (5832 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (81648 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (75816 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (11664 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / (c₂ * s * s * s * s))]⟩,
       ⟨5, 3, [((((8 : K) * c₁ * c₁ * s)) / ((3 : K) * c₂)), (((-(16 : K) * (v₁ : K) * c₁ * c₁ * c₁ + (16 : K) * (v₃ : K) * c₁ * c₁ * c₁ + (38 : K) * c₁ * c₁ * c₁)) / (c₂)), ((((48 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ - (96 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ - (372 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ + (48 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ + (372 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ - (420 : K) * c₁ * c₁ * c₁ * c₁)) / (c₂ * s)), (((-(96 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (288 : K) * (v₁ : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (1548 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (288 : K) * (v₁ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (3096 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (276 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (96 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (1548 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (276 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (1368 : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / (c₂ * s * s)), ((((144 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (576 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (3960 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (864 : K) * (v₁ : K) * (v₁ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (11880 : K) * (v₁ : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (9792 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (576 : K) * (v₁ : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (11880 : K) * (v₁ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (19584 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (25560 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (144 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (3960 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (9792 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (25560 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (11664 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / (c₂ * s * s * s))]⟩,
       ⟨5, 5, [(((-(216 : K) * c₁ * c₁ * c₁ * s)) / (c₂ * c₂ * c₂)), (0 : K), ((((15552 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (15552 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (15552 : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / (s * c₂ * c₂ * c₂)), (0 : K), (((-(559872 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (1119744 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (839808 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (559872 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (839808 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (279936 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂ * s * s * s))]⟩,
       ⟨5, 1, [((6 : K) * c₁)]⟩,
       ⟨5, 2, [((((2 : K) * c₁ * s)) / (c₂)), (((-(12 : K) * (v₁ : K) * c₁ * c₁ + (12 : K) * (v₃ : K) * c₁ * c₁ - (12 : K) * c₁ * c₁)) / (c₂)), ((((36 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ - (72 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ - (36 : K) * (v₁ : K) * c₁ * c₁ * c₁ + (36 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ + (36 : K) * (v₃ : K) * c₁ * c₁ * c₁ - (72 : K) * c₁ * c₁ * c₁)) / (c₂ * s)), (((-(72 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ + (216 : K) * (v₁ : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ + (432 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ - (216 : K) * (v₁ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ - (864 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ + (936 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ + (72 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ + (432 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ - (936 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ + (432 : K) * c₁ * c₁ * c₁ * c₁)) / (c₂ * s * s)), ((((108 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (432 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (1512 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (648 : K) * (v₁ : K) * (v₁ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (4536 : K) * (v₁ : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (1404 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (432 : K) * (v₁ : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (4536 : K) * (v₁ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (2808 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (216 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (108 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (1512 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (1404 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (216 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / (c₂ * s * s * s))]⟩,
       ⟨5, -2, [(((c₂ * c₂)) / ((81 : K) * c₁)), (((-(8 : K) * (v₁ : K) * c₂ * c₂ + (8 : K) * (v₃ : K) * c₂ * c₂ + (19 : K) * c₂ * c₂)) / ((108 : K) * s)), ((((4 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₂ * c₂ - (8 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₂ * c₂ - (15 : K) * (v₁ : K) * c₁ * c₂ * c₂ + (4 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₂ * c₂ + (15 : K) * (v₃ : K) * c₁ * c₂ * c₂ - (19 : K) * c₁ * c₂ * c₂)) / ((18 : K) * s * s)), (((-(8 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₂ * c₂ + (24 : K) * (v₁ : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₂ * c₂ + (33 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₂ * c₂ - (24 : K) * (v₁ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₂ * c₂ - (66 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₂ * c₂ + (155 : K) * (v₁ : K) * c₁ * c₁ * c₂ * c₂ + (8 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₂ * c₂ + (33 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₂ * c₂ - (155 : K) * (v₃ : K) * c₁ * c₁ * c₂ * c₂ + (114 : K) * c₁ * c₁ * c₂ * c₂)) / ((18 : K) * s * s * s)), ((((2 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₂ * c₂ - (8 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₂ * c₂ - (7 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₂ * c₂ + (12 : K) * (v₁ : K) * (v₁ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₂ * c₂ + (21 : K) * (v₁ : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₂ * c₂ - (92 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₂ * c₂ - (8 : K) * (v₁ : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₂ * c₂ - (21 : K) * (v₁ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₂ * c₂ + (184 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₂ * c₂ - (197 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₂ * c₂ + (2 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₂ * c₂ + (7 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₂ * c₂ - (92 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₂ * c₂ + (197 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₂ * c₂ - (114 : K) * c₁ * c₁ * c₁ * c₂ * c₂)) / ((3 : K) * s * s * s * s))]⟩,
       ⟨5, 1, [((((9 : K) * c₁)) / ((2 : K) * s))]⟩,
       ⟨5, 0, [(1 : K), (((-(81 : K) * c₁)) / ((4 : K) * s))]⟩,
       ⟨5, 0, [(1 : K), ((((81 : K) * c₁)) / ((4 : K) * s))]⟩,
       ⟨5, 0, [(1 : K), (((-(105 : K) * c₁)) / ((4 : K) * s))]⟩,
       ⟨5, 0, [c₁, (((-(81 : K) * (v₁ : K) * c₁ * c₁)) / ((4 : K) * s)), ((((6561 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ - (6561 : K) * (v₁ : K) * c₁ * c₁ * c₁)) / ((32 : K) * s * s)), (((-(177147 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ + (531441 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ - (354294 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁)) / ((128 : K) * s * s * s)), ((((14348907 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (86093442 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (157837977 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (86093442 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / ((2048 : K) * s * s * s * s))]⟩,
       ⟨5, 0, [c₂, (((-(162 : K) * (v₁ : K) * c₁ * c₂ + (81 : K) * (v₃ : K) * c₁ * c₂ - (81 : K) * c₁ * c₂)) / ((4 : K) * s)), ((((26244 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₂ - (26244 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₂ + (13122 : K) * (v₁ : K) * c₁ * c₁ * c₂ + (6561 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₂ - (6561 : K) * (v₃ : K) * c₁ * c₁ * c₂)) / ((32 : K) * s * s)), (((-(1417176 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₂ + (2125764 : K) * (v₁ : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₂ - (1062882 : K) * (v₁ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₂ + (354294 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₂ + (177147 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₂ - (177147 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₂)) / ((128 : K) * s * s * s)), ((((229582512 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₂ - (459165024 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₂ - (229582512 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₂ + (344373768 : K) * (v₁ : K) * (v₁ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₂ + (344373768 : K) * (v₁ : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₂ - (57395628 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₂ - (114791256 : K) * (v₁ : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₂ - (172186884 : K) * (v₁ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₂ + (57395628 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₂ + (57395628 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₂ + (14348907 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₂ + (28697814 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₂ - (14348907 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₂ - (28697814 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₂)) / ((2048 : K) * s * s * s * s))]⟩,
       ⟨1, 0, [(1 : K)]⟩,
       ⟨5, 0, [c₁, ((((81 : K) * (v₁ : K) * c₁ * c₁)) / ((4 : K) * s)), ((((6561 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ - (6561 : K) * (v₁ : K) * c₁ * c₁ * c₁)) / ((32 : K) * s * s)), ((((177147 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ - (531441 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ + (354294 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁)) / ((128 : K) * s * s * s)), ((((14348907 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (86093442 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (157837977 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (86093442 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / ((2048 : K) * s * s * s * s))]⟩,
       ⟨5, 0, [c₂, ((((162 : K) * (v₁ : K) * c₁ * c₂ - (81 : K) * (v₃ : K) * c₁ * c₂ + (81 : K) * c₁ * c₂)) / ((4 : K) * s)), ((((26244 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₂ - (26244 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₂ + (13122 : K) * (v₁ : K) * c₁ * c₁ * c₂ + (6561 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₂ - (6561 : K) * (v₃ : K) * c₁ * c₁ * c₂)) / ((32 : K) * s * s)), ((((1417176 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₂ - (2125764 : K) * (v₁ : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₂ + (1062882 : K) * (v₁ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₂ - (354294 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₂ - (177147 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₂ + (177147 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₂)) / ((128 : K) * s * s * s)), ((((229582512 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₂ - (459165024 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₂ - (229582512 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₂ + (344373768 : K) * (v₁ : K) * (v₁ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₂ + (344373768 : K) * (v₁ : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₂ - (57395628 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₂ - (114791256 : K) * (v₁ : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₂ - (172186884 : K) * (v₁ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₂ + (57395628 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₂ + (57395628 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₂ + (14348907 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₂ + (28697814 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₂ - (14348907 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₂ - (28697814 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₂)) / ((2048 : K) * s * s * s * s))]⟩,
       ⟨1, 0, [(1 : K)]⟩,
       ⟨1, 0, [c₁]⟩,
       ⟨5, 0, [c₂, (((-(210 : K) * (v₁ : K) * c₁ * c₂ + (105 : K) * (v₃ : K) * c₁ * c₂ - (105 : K) * c₁ * c₂)) / ((4 : K) * s)), ((((44100 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₂ - (44100 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₂ + (22050 : K) * (v₁ : K) * c₁ * c₁ * c₂ + (11025 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₂ - (11025 : K) * (v₃ : K) * c₁ * c₁ * c₂)) / ((32 : K) * s * s)), (((-(3087000 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₂ + (4630500 : K) * (v₁ : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₂ - (2315250 : K) * (v₁ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₂ + (771750 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₂ + (385875 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₂ - (385875 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₂)) / ((128 : K) * s * s * s)), ((((648270000 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₂ - (1296540000 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₂ - (648270000 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₂ + (972405000 : K) * (v₁ : K) * (v₁ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₂ + (972405000 : K) * (v₁ : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₂ - (162067500 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₂ - (324135000 : K) * (v₁ : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₂ - (486202500 : K) * (v₁ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₂ + (162067500 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₂ + (162067500 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₂ + (40516875 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₂ + (81033750 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₂ - (40516875 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₂ - (81033750 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₂)) / ((2048 : K) * s * s * s * s))]⟩,
       ⟨5, 0, [(1 : K), (((-(105 : K) * (v₃ : K) * c₁)) / ((4 : K) * s)), ((((11025 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ - (11025 : K) * (v₃ : K) * c₁ * c₁)) / ((32 : K) * s * s)), (((-(385875 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ + (1157625 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ - (771750 : K) * (v₃ : K) * c₁ * c₁ * c₁)) / ((128 : K) * s * s * s)), ((((40516875 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ - (243101250 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ + (445685625 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ - (243101250 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁)) / ((2048 : K) * s * s * s * s))]⟩,
       ⟨5, 1, [((((4 : K) * c₁ * s)) / (c₂)), (((-(105 : K) * (v₁ : K) * c₁ * c₁ + (24 : K) * (v₃ : K) * c₁ * c₁ - (105 : K) * c₁ * c₁)) / (c₂)), ((((11025 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ - (5040 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ + (13761 : K) * (v₁ : K) * c₁ * c₁ * c₁ + (576 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ - (3312 : K) * (v₃ : K) * c₁ * c₁ * c₁ + (2736 : K) * c₁ * c₁ * c₁)) / ((8 : K) * c₂ * s)), (((-(385875 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ + (264600 : K) * (v₁ : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ - (287280 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ - (60480 : K) * (v₁ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ + (148824 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ + (219555 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ + (4608 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ - (19008 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ - (106560 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ + (120960 : K) * c₁ * c₁ * c₁ * c₁)) / ((32 : K) * c₂ * s * s)), ((((40516875 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (37044000 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (20704950 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (12700800 : K) * (v₁ : K) * (v₁ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (10523520 : K) * (v₁ : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (83834379 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (1935360 : K) * (v₁ : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (1565568 : K) * (v₁ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (64764576 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (31570506 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (110592 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (55296 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (10395648 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (19187712 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (8957952 : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / ((512 : K) * c₂ * s * s * s))]⟩,
       ⟨5, 1, [((4 : K) * s), (-(186 : K) * (v₁ : K) * c₁ + (105 : K) * (v₃ : K) * c₁ - (186 : K) * c₁), ((((34596 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ - (39060 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ + (54342 : K) * (v₁ : K) * c₁ * c₁ + (11025 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ - (30771 : K) * (v₃ : K) * c₁ * c₁ + (19746 : K) * c₁ * c₁)) / ((8 : K) * s)), (((-(2144952 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ + (3632580 : K) * (v₁ : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ - (3672756 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ - (2050650 : K) * (v₁ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ + (4164156 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ - (1628460 : K) * (v₁ : K) * c₁ * c₁ * c₁ + (385875 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ - (1180305 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ + (895086 : K) * (v₃ : K) * c₁ * c₁ * c₁ - (100656 : K) * c₁ * c₁ * c₁)) / ((32 : K) * s * s)), ((((398961072 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ - (900879840 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ + (568343088 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ + (762841800 : K) * (v₁ : K) * (v₁ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ - (969025032 : K) * (v₁ : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ + (65831508 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ - (287091000 : K) * (v₁ : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ + (550704420 : K) * (v₁ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ - (53522964 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ - (151699500 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ + (40516875 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ - (104318550 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ + (9244341 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ + (102706326 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ - (48148992 : K) * c₁ * c₁ * c₁ * c₁)) / ((512 : K) * s * s * s))]⟩,
       ⟨5, 3, [(((-(8 : K) * c₁ * s * s)) / (c₂)), ((((420 : K) * (v₁ : K) * c₁ * c₁ * s - (258 : K) * (v₃ : K) * c₁ * c₁ * s + (420 : K) * c₁ * c₁ * s)) / (c₂)), (((-(44100 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ + (54180 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ - (71622 : K) * (v₁ : K) * c₁ * c₁ * c₁ - (16641 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ + (44163 : K) * (v₃ : K) * c₁ * c₁ * c₁ - (27522 : K) * c₁ * c₁ * c₁)) / ((4 : K) * c₂)), ((((3087000 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ - (5688900 : K) * (v₁ : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ + (5779620 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ + (3494610 : K) * (v₁ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ - (7135668 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ + (3025260 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ - (715563 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ + (2202417 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ - (1819494 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ + (332640 : K) * c₁ * c₁ * c₁ * c₁)) / ((16 : K) * c₂ * s)), (((-(648270000 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (1592892000 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (1130900400 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (1467736200 : K) * (v₁ : K) * (v₁ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (2098784520 : K) * (v₁ : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (388608084 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (601072920 : K) * (v₁ : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (1298281284 : K) * (v₁ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (439248852 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (198573228 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (92307627 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (267687126 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (123211989 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (156718422 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (104550912 : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / ((256 : K) * c₂ * s * s))]⟩,
       ⟨5, 2, [((((81 : K) * c₁ * c₁)) / (c₂ * c₂)), ((((8505 : K) * (v₁ : K) * c₁ * c₁ * c₁ - (1944 : K) * (v₃ : K) * c₁ * c₁ * c₁ + (1944 : K) * c₁ * c₁ * c₁)) / ((4 : K) * s * c₂ * c₂)), ((((893025 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ - (408240 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ - (169857 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ + (46656 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ - (46656 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁)) / ((32 : K) * c₂ * c₂ * s * s)), ((((31255875 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (21432600 : K) * (v₁ : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (39267585 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (4898880 : K) * (v₁ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (8975448 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (15569982 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (373248 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (373248 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / ((128 : K) * c₂ * c₂ * s * s * s)), ((((3281866875 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (3000564000 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (9746474850 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (1028764800 : K) * (v₁ : K) * (v₁ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (4798452960 : K) * (v₁ : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (10665270729 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (156764160 : K) * (v₁ : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (665967744 : K) * (v₁ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (2003921856 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (4200662754 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (8957952 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (17915904 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (8957952 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (17915904 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / ((2048 : K) * c₂ * c₂ * s * s * s * s))]⟩,
       ⟨5, 2, [((((81 : K) * c₁)) / (c₂)), ((((15066 : K) * (v₁ : K) * c₁ * c₁ - (8505 : K) * (v₃ : K) * c₁ * c₁ + (8505 : K) * c₁ * c₁)) / ((4 : K) * c₂ * s)), ((((2802276 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ - (3163860 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ + (2054322 : K) * (v₁ : K) * c₁ * c₁ * c₁ + (893025 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ - (1207953 : K) * (v₃ : K) * c₁ * c₁ * c₁ + (314928 : K) * c₁ * c₁ * c₁)) / ((32 : K) * c₂ * s * s)), ((((173741112 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ - (294238980 : K) * (v₁ : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ + (87864912 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ + (166102650 : K) * (v₁ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ - (108177768 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ + (217242 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ - (31255875 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ + (33067440 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ - (1811565 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁)) / ((128 : K) * c₂ * s * s * s)), ((((32315846832 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (72971267040 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (3799886256 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (61790185800 : K) * (v₁ : K) * (v₁ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (3096424584 : K) * (v₁ : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (6430418604 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (23254371000 : K) * (v₁ : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (136862460 : K) * (v₁ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (7325583948 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (1791039276 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (3281866875 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (380428650 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (2057426811 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (844011414 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / ((2048 : K) * c₂ * s * s * s * s))]⟩,
       ⟨5, 3, [(((-(9 : K) * c₁ * c₁)) / (c₂ * c₂)), (((-(216 : K) * (v₁ : K) * c₁ * c₁ * c₁ + (1161 : K) * (v₃ : K) * c₁ * c₁ * c₁ - (216 : K) * c₁ * c₁ * c₁)) / ((4 : K) * s * c₂ * c₂)), (((-(5184 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ + (55728 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ - (5184 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ - (149769 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ + (149769 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁)) / ((32 : K) * c₂ * c₂ * s * s)), (((-(41472 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (668736 : K) * (v₁ : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (3594456 : K) * (v₁ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (2925720 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (41472 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (6440067 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (15725745 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (9285678 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / ((128 : K) * c₂ * c₂ * s * s * s)), (((-(995328 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (21399552 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (1990656 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (172533888 : K) * (v₁ : K) * (v₁ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (108335232 : K) * (v₁ : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (995328 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (618246432 : K) * (v₁ : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (1337137632 : K) * (v₁ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (761690304 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (1990656 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (830768643 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (3748118994 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (5774044257 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (2856693906 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / ((2048 : K) * c₂ * c₂ * s * s * s * s))]⟩,
       ⟨5, 5, [((((18 : K) * c₁ * c₁ * c₁ * s)) / (c₂ * c₂ * c₂)), (((-(1458 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ + (513 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ - (1458 : K) * c₁ * c₁ * c₁ * c₁)) / ((2 : K) * c₂ * c₂ * c₂)), ((((236196 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (166212 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (263574 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (29241 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (56619 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (27378 : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / ((16 : K) * s * c₂ * c₂ * c₂)), (((-(12754584 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (13463172 : K) * (v₁ : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (4435236 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (4737042 : K) * (v₁ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (2730348 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (15667668 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (555579 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (1509759 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (9413658 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (7348320 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / ((64 : K) * s * s * c₂ * c₂ * c₂)), ((((2066242608 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (2908045152 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (2695468752 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (1534801608 : K) * (v₁ : K) * (v₁ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (4741083576 : K) * (v₁ : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (6744670092 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (360015192 : K) * (v₁ : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (2335223196 : K) * (v₁ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (5597958924 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (1525729932 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (31668003 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (352120122 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (989702307 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (148685382 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (457228800 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / ((1024 : K) * c₂ * c₂ * c₂ * s * s * s))]⟩,
       ⟨1, 3, [(((-(9 : K) * c₁ * c₁)) / (c₂ * c₂))]⟩,
       ⟨5, 7, [(((-(1458 : K) * c₁ * c₁ * c₁ * c₁ * s)) / (c₂ * c₂ * c₂ * c₂)), (((-(17496 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (34992 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (41553 : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / ((2 : K) * c₂ * c₂ * c₂ * c₂)), (((-(209952 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (839808 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (14447322 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (839808 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (9034497 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (9874305 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / ((8 : K) * s * c₂ * c₂ * c₂ * c₂)), (((-(1679616 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (10077696 : K) * (v₁ : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (334768464 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (20155392 : K) * (v₁ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (862430328 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (235421802 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (13436928 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (385786800 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (214774335 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (184449393 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / ((32 : K) * s * s * c₂ * c₂ * c₂ * c₂)), (((-(20155392 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (161243136 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (7938705024 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (483729408 : K) * (v₁ : K) * (v₁ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (36192785472 : K) * (v₁ : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (265141268676 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (644972544 : K) * (v₁ : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (49506681600 : K) * (v₁ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (294815989332 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (286405404066 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (322486272 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (17751861504 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (70116888681 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (164258630649 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (76067394192 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / ((256 : K) * s * s * s * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨3, 7, [(((-(1458 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s)) / (c₂ * c₂ * c₂ * c₂ * c₂)), (((-(76545 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (94041 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (17496 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / ((2 : K) * c₂ * c₂ * c₂ * c₂ * c₂)), (((-(8037225 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (19748610 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (3208329 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (12131289 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (10451673 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (1679616 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / ((16 : K) * s * c₂ * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨3, 10, [(((-(7617321 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (7617321 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (7617321 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / ((2 : K) * c₂ * c₂ * c₂ * c₂ * c₂)), ((((617003001 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (434187297 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (1553402043 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (182815704 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (753583338 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (936399042 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / ((8 : K) * s * c₂ * c₂ * c₂ * c₂ * c₂)), (((-(49977243081 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (20361099033 : K) * (v₁ : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (62951843655 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (25228567152 : K) * (v₁ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (268182666153 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (135724716990 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (4387576896 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (121249858473 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (148433065623 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (22795630254 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / ((64 : K) * s * s * c₂ * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 9, [(((-(2916 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s)) / (c₂ * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨3, 7, [(((-(1458 : K) * c₁ * c₁ * c₁ * c₁ * s)) / (c₂ * c₂ * c₂ * c₂)), (((-(135594 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (153090 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (76545 : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / ((2 : K) * c₂ * c₂ * c₂ * c₂)), (((-(12610242 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (28474740 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (8404641 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (16074450 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (16651818 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (577368 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / ((8 : K) * s * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨3, 7, [(((-(1458 : K) * c₁ * c₁ * c₁ * c₁ * s)) / (c₂ * c₂ * c₂ * c₂)), (((-(135594 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (153090 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (76545 : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / ((2 : K) * c₂ * c₂ * c₂ * c₂)), (((-(12610242 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (28474740 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (8404641 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (16074450 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (16651818 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (577368 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / ((8 : K) * s * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨3, 3, [(((-(10449 : K) * (v₁ : K) * c₁ * c₁ + (10449 : K) * (v₃ : K) * c₁ * c₁ - (10449 : K) * c₁ * c₁)) / ((4 : K) * s)), ((((1943514 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ - (3040659 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ + (3478788 : K) * (v₁ : K) * c₁ * c₁ * c₁ + (1097145 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ - (2632419 : K) * (v₃ : K) * c₁ * c₁ * c₁ + (1535274 : K) * c₁ * c₁ * c₁)) / ((16 : K) * s * s)), (((-(361493604 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ + (769631544 : K) * (v₁ : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ - (668266281 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ - (523338165 : K) * (v₁ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ + (841524795 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ - (373270599 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ + (115200225 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ - (241814403 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ + (193112100 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ - (66497922 : K) * c₁ * c₁ * c₁ * c₁)) / ((128 : K) * s * s * s))]⟩,
       ⟨1, 2, [(-(2 : K) * s)]⟩,
       ⟨3, 0, [(((-c₂)) / (c₁)), (((-(81 : K) * (v₁ : K) * c₂ + (81 : K) * (v₃ : K) * c₂ - (81 : K) * c₂)) / ((4 : K) * s)), (((-(6561 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₂ + (13122 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₂ - (6561 : K) * (v₁ : K) * c₁ * c₂ - (6561 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₂ + (6561 : K) * (v₃ : K) * c₁ * c₂)) / ((32 : K) * s * s))]⟩,
       ⟨1, -3, [(((-(4 : K) * s)) / ((10449 : K) * c₁ * c₁ * ((v₁ : K) - (v₃ : K) + (1 : K))))]⟩,
       ⟨1, -2, [(((-(1 : K))) / ((2 : K) * s))]⟩,
       ⟨3, 0, [(((-c₁)) / (c₂)), ((((81 : K) * (v₁ : K) * c₁ * c₁ - (81 : K) * (v₃ : K) * c₁ * c₁ + (81 : K) * c₁ * c₁)) / ((4 : K) * c₂ * s)), (((-(6561 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ + (13122 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ - (19683 : K) * (v₁ : K) * c₁ * c₁ * c₁ - (6561 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ + (19683 : K) * (v₃ : K) * c₁ * c₁ * c₁ - (13122 : K) * c₁ * c₁ * c₁)) / ((32 : K) * c₂ * s * s))]⟩,
       ⟨⟨1, -3, [(((-(16 : K) * s)) / ((3483 : K) * c₁ * c₁ * ((v₁ : K) - (v₃ : K) + (1 : K))))]⟩, ⟨1, -1, [(((-(3 : K) * c₁)) / (s))]⟩, ⟨1, -2, [(((-(16 : K) * s * s)) / ((10449 : K) * c₂ * c₁ * c₁ * ((v₁ : K) - (v₃ : K) + (1 : K))))]⟩, ⟨1, 0, [(((-c₁)) / (c₂))]⟩⟩,
       ⟨⟨3, 3, [(((-(10449 : K) * (v₁ : K) * c₁ * c₁ + (10449 : K) * (v₃ : K) * c₁ * c₁ - (10449 : K) * c₁ * c₁)) / ((4 : K) * s)), ((((1943514 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ - (3040659 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ + (3478788 : K) * (v₁ : K) * c₁ * c₁ * c₁ + (1097145 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ - (2632419 : K) * (v₃ : K) * c₁ * c₁ * c₁ + (1535274 : K) * c₁ * c₁ * c₁)) / ((16 : K) * s * s)), (((-(361493604 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ + (769631544 : K) * (v₁ : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ - (668266281 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ - (523338165 : K) * (v₁ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ + (841524795 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ - (373270599 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ + (115200225 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ - (241814403 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ + (193112100 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ - (66497922 : K) * c₁ * c₁ * c₁ * c₁)) / ((128 : K) * s * s * s))]⟩, ⟨3, 1, [((((129 : K) * (v₁ : K) * c₁ * c₁ * c₂ - (129 : K) * (v₃ : K) * c₁ * c₁ * c₂ + (129 : K) * c₁ * c₁ * c₂)) / ((4 : K) * s)), (((-(37539 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₂ + (64629 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₂ - (59589 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₂ - (27090 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₂ + (49140 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₂ - (22050 : K) * c₁ * c₁ * c₁ * c₂)) / ((16 : K) * s * s)), ((((10923849 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₂ - (26690229 : K) * (v₁ : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₂ + (21414051 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₂ + (21455280 : K) * (v₁ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₂ - (34021053 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₂ + (12369564 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₂ - (5688900 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₂ + (13453371 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₂ - (9643833 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₂ + (1879362 : K) * c₁ * c₁ * c₁ * c₁ * c₂)) / ((128 : K) * s * s * s))]⟩, ⟨3, 2, [((((81 : K) * c₁)) / (c₂ * c₂)), ((((486 : K) * (v₁ : K) * c₁ * c₁ - (486 : K) * (v₃ : K) * c₁ * c₁ + (486 : K) * c₁ * c₁)) / (s * c₂ * c₂)), ((((1458 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ - (2916 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ + (1458 : K) * (v₁ : K) * c₁ * c₁ * c₁ + (1458 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ - (1458 : K) * (v₃ : K) * c₁ * c₁ * c₁)) / (c₂ * c₂ * s * s))]⟩, ⟨3, 0, [(((-c₁)) / (c₂)), ((((81 : K) * (v₁ : K) * c₁ * c₁ - (81 : K) * (v₃ : K) * c₁ * c₁ + (81 : K) * c₁ * c₁)) / ((4 : K) * c₂ * s)), (((-(6561 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ + (13122 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ - (19683 : K) * (v₁ : K) * c₁ * c₁ * c₁ - (6561 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ + (19683 : K) * (v₃ : K) * c₁ * c₁ * c₁ - (13122 : K) * c₁ * c₁ * c₁)) / ((32 : K) * c₂ * s * s))]⟩⟩,
       ⟨⟨1, 2, [(-(2 : K) * s)]⟩, ⟨1, 3, [(-(9 : K) * c₁)]⟩, ⟨1, 2, [((((2 : K) * s)) / (c₂))]⟩, ⟨1, 3, [((((9 : K) * c₁)) / (c₂))]⟩⟩⟩ := by
  dsimp (config := { zeta := true, beta := true, iota := true, proj := true }) only [B1StepStgCond]
  try generalize h__d4 : (((76 : K) * (s * s) * (v₁ : K)) - ((76 : K) * (s * s) * (v₃ : K)) + ((76 : K) * (s * s)) + ((81 : K) * (v₁ : K)) + (81 : K)) = d__4 at *
  try generalize h__d1 : ((v₁ : K) - (v₃ : K) + (1 : K)) = d__1 at *
  try generalize h__d3 : (((36 : K) * s) + (19 : K)) = d__3 at *
  try generalize h__d2 : ((v₁ : K) + (1 : K)) = d__2 at *
  try generalize h__d5 : (s + (1 : K)) = d__5 at *
  try generalize h__d6 : (s - (2 : K)) = d__6 at *
  try generalize h__d7 : (s - (3 : K)) = d__7 at *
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
      ⟨by b1_om, by b1_om, by b1_om, by b1_zto, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-7617321 : K) ≠ 0)) hc1) hc1) hc1) hc1) hc1) hc1) hc1) hv_nz1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (2 : K) ≠ 0)) hc2) hc2) hc2) hc2) hc2))⟩, by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp⟩,
     ⟨⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (1458 : K) ≠ 0)) hs) hc1) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (1458 : K) ≠ 0)) hs) hc1) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (1458 : K) ≠ 0)) hs) hc1) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-10449 : K) ≠ 0)) hc1) hc1) hv_nz1) (mul_ne_zero ((by norm_num : (4 : K) ≠ 0)) hs)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal mul_ne_zero ((by norm_num : (-2 : K) ≠ 0)) hs, by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero ((by norm_num : (-1 : K) ≠ 0)) hc2) (hc1)), by b1_om, by b1_om, by b1_eq⟩,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp⟩⟩

set_option linter.unusedVariables false in
set_option maxHeartbeats 2400000 in
private theorem cHA_Bp_mid_R2_cond {K : Type u} [Field K] [CharZero K]
    (v₁ v₂ v₃ : ℤ) {c₁ c₂ s : K}
    (hc1 : c₁ ≠ 0) (hc2 : c₂ ≠ 0) (hs : s ≠ 0)
    (hv1 : v₁ ≤ -2)
    (hv2 : v₂ = 2 * v₁ - v₃ + 1)
    (hcmp : v₃ < 3 * v₁ + 3)
    (hv_nz1 : ((v₁ : K) - (v₃ : K) + (1 : K)) ≠ 0)
    (hv_nz2 : ((v₁ : K) + (1 : K)) ≠ 0)
    (hs_nz1 : (((36 : K) * s) + (19 : K)) ≠ 0)
    (hs_nz2 : (((76 : K) * (s * s) * (v₁ : K)) - ((76 : K) * (s * s) * (v₃ : K)) + ((76 : K) * (s * s)) + ((81 : K) * (v₁ : K)) + (81 : K)) ≠ 0)
    (hs_nz3 : (s + (1 : K)) ≠ 0)
    (hs_nz4 : (s - (2 : K)) ≠ 0)
    (hs_nz5 : (s - (3 : K)) ≠ 0) :
    B1StepStgCond ⟨.XE (.TL), .XR, .XE (.TL), .XL, .XL, .XE (.TR), .XL, .XR, .XR, .XR, .XE (.TE 2), .XL, .XL, .XL, .XL, .XL⟩ (v₁) (2 * v₁ - v₃ + 1) (v₃) (c₁) c₂
      ⟨(-v₃), 0, (-v₂), (-v₂ + v₃ - 1)⟩ ⟨(-v₁ - 1), (v₁ + v₂ - v₃ + 2), (-v₁ - 2 * v₂ + v₃ - 2), (v₁ - v₂)⟩ ⟨(-v₃), (v₁ + v₂ - v₃ + 2), (-2 * v₂ - 1), (v₁ - v₂)⟩
      ⟨⟨3, 0, [(-(2 : K))]⟩, ⟨2, 1, [(-(2 : K) * c₁)]⟩, ⟨5, 0, [(((1 : K)) / (c₂))]⟩, ⟨5, 1, [((c₁) / (c₂))]⟩⟩
      ⟨⟨3, 3, [(((-(10449 : K) * (v₁ : K) * c₁ * c₁ + (10449 : K) * (v₃ : K) * c₁ * c₁ - (10449 : K) * c₁ * c₁)) / ((4 : K) * s)), ((((1943514 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ - (3040659 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ + (3478788 : K) * (v₁ : K) * c₁ * c₁ * c₁ + (1097145 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ - (2632419 : K) * (v₃ : K) * c₁ * c₁ * c₁ + (1535274 : K) * c₁ * c₁ * c₁)) / ((16 : K) * s * s)), (((-(361493604 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ + (769631544 : K) * (v₁ : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ - (668266281 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ - (523338165 : K) * (v₁ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ + (841524795 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ - (373270599 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ + (115200225 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ - (241814403 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ + (193112100 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ - (66497922 : K) * c₁ * c₁ * c₁ * c₁)) / ((128 : K) * s * s * s))]⟩, ⟨3, 1, [((((129 : K) * (v₁ : K) * c₁ * c₁ * c₂ - (129 : K) * (v₃ : K) * c₁ * c₁ * c₂ + (129 : K) * c₁ * c₁ * c₂)) / ((4 : K) * s)), (((-(37539 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₂ + (64629 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₂ - (59589 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₂ - (27090 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₂ + (49140 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₂ - (22050 : K) * c₁ * c₁ * c₁ * c₂)) / ((16 : K) * s * s)), ((((10923849 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₂ - (26690229 : K) * (v₁ : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₂ + (21414051 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₂ + (21455280 : K) * (v₁ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₂ - (34021053 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₂ + (12369564 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₂ - (5688900 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₂ + (13453371 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₂ - (9643833 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₂ + (1879362 : K) * c₁ * c₁ * c₁ * c₁ * c₂)) / ((128 : K) * s * s * s))]⟩, ⟨3, 2, [((((81 : K) * c₁)) / (c₂ * c₂)), ((((486 : K) * (v₁ : K) * c₁ * c₁ - (486 : K) * (v₃ : K) * c₁ * c₁ + (486 : K) * c₁ * c₁)) / (s * c₂ * c₂)), ((((1458 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ - (2916 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ + (1458 : K) * (v₁ : K) * c₁ * c₁ * c₁ + (1458 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ - (1458 : K) * (v₃ : K) * c₁ * c₁ * c₁)) / (c₂ * c₂ * s * s))]⟩, ⟨3, 0, [(((-c₁)) / (c₂)), ((((81 : K) * (v₁ : K) * c₁ * c₁ - (81 : K) * (v₃ : K) * c₁ * c₁ + (81 : K) * c₁ * c₁)) / ((4 : K) * c₂ * s)), (((-(6561 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ + (13122 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ - (19683 : K) * (v₁ : K) * c₁ * c₁ * c₁ - (6561 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ + (19683 : K) * (v₃ : K) * c₁ * c₁ * c₁ - (13122 : K) * c₁ * c₁ * c₁)) / ((32 : K) * c₂ * s * s))]⟩⟩
      ⟨⟨3, 0, [(-(3 : K)), (((-(12 : K) * (v₁ : K) * c₁ + (30 : K) * (v₃ : K) * c₁ - (12 : K) * c₁)) / (s)), ((((72 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ - (72 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ + (36 : K) * (v₁ : K) * c₁ * c₁ * s + (108 : K) * (v₁ : K) * c₁ * c₁ - (54 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ - (36 : K) * (v₃ : K) * c₁ * c₁ * s + (18 : K) * (v₃ : K) * c₁ * c₁ + (36 : K) * c₁ * c₁ * s + (36 : K) * c₁ * c₁)) / (s * s))]⟩, ⟨3, -1, [(((-c₂)) / ((2 : K))), ((((v₁ : K) * c₁ * c₂ + (2 : K) * (v₃ : K) * c₁ * c₂ - (2 : K) * c₁ * c₂)) / (s)), ((((15 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₂ - (36 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₂ + (6 : K) * (v₁ : K) * c₁ * c₁ * c₂ * s + (21 : K) * (v₁ : K) * c₁ * c₁ * c₂ + (12 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₂ - (6 : K) * (v₃ : K) * c₁ * c₁ * c₂ * s + (6 : K) * c₁ * c₁ * c₂ * s + (6 : K) * c₁ * c₁ * c₂)) / (s * s))]⟩, ⟨3, 1, [(((-(6 : K) * c₁)) / (c₂ * c₂))]⟩, ⟨3, 0, [(((-c₁)) / (c₂)), ((((6 : K) * (v₁ : K) * c₁ * c₁ - (6 : K) * (v₃ : K) * c₁ * c₁ + (6 : K) * c₁ * c₁)) / (c₂ * s)), (((-(18 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ + (36 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ - (54 : K) * (v₁ : K) * c₁ * c₁ * c₁ - (18 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ + (54 : K) * (v₃ : K) * c₁ * c₁ * c₁ - (36 : K) * c₁ * c₁ * c₁)) / (c₂ * s * s))]⟩⟩
      ⟨(-v₃), (v₂ + 1), (v₁ - v₂ - v₃ + 1), (v₁ + 1)⟩ ⟨(-v₁ - 1), (2 * v₂ + 2), (-3 * v₂ - 2), (v₁ - v₂)⟩ ⟨(-v₁ - v₂ - 2), (v₁ - v₃ + 1), (-v₁ - 2 * v₂ + v₃ - 2), (v₁ - v₂)⟩
      ⟨⟨3, 1, [(((-(2 : K) * c₁)) / (c₂))]⟩,
       ⟨3, 3, [((((10449 : K) * (v₁ : K) * c₁ * c₁ * c₁ - (10449 : K) * (v₃ : K) * c₁ * c₁ * c₁ + (10449 : K) * c₁ * c₁ * c₁)) / ((4 : K) * c₂ * s)), (((-(2789883 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ + (4733397 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ - (5171526 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ - (1943514 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ + (4325157 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ - (2381643 : K) * c₁ * c₁ * c₁ * c₁)) / ((16 : K) * c₂ * s * s)), ((((744898761 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (1782735237 : K) * (v₁ : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (1820902761 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (1399330080 : K) * (v₁ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (2872574199 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (1528328088 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (361493604 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (1120227327 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (1211057811 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (452324088 : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / ((128 : K) * c₂ * s * s * s))]⟩,
       ⟨3, 0, [((((3 : K) * c₁)) / (c₂)), (((-(6 : K) * (v₁ : K) * c₁ * c₁ - (12 : K) * (v₃ : K) * c₁ * c₁ - (6 : K) * c₁ * c₁)) / (c₂ * s)), (((-(90 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ + (216 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ - (36 : K) * (v₁ : K) * c₁ * c₁ * c₁ * s - (90 : K) * (v₁ : K) * c₁ * c₁ * c₁ - (72 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ + (36 : K) * (v₃ : K) * c₁ * c₁ * c₁ * s + (72 : K) * (v₃ : K) * c₁ * c₁ * c₁ - (36 : K) * c₁ * c₁ * c₁ * s)) / (c₂ * s * s))]⟩,
       ⟨1, 3, [((((10449 : K) * (v₁ : K) * c₁ * c₁ - (10449 : K) * (v₃ : K) * c₁ * c₁ + (10449 : K) * c₁ * c₁)) / ((2 : K) * s))]⟩,
       ⟨1, 0, [(((-(3 : K))) / (c₂))]⟩,
       ⟨3, 2, [((((162 : K) * c₁ * c₁)) / (c₂ * c₂ * c₂))]⟩,
       ⟨3, 2, [(((-(6 : K) * c₁ * c₁)) / (c₂ * c₂ * c₂)), ((((162 : K) * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂))]⟩,
       ⟨3, 0, [(((c₁ * c₁)) / (c₂ * c₂)), (((-(105 : K) * (v₁ : K) * c₁ * c₁ * c₁ + (105 : K) * (v₃ : K) * c₁ * c₁ * c₁ - (105 : K) * c₁ * c₁ * c₁)) / ((4 : K) * s * c₂ * c₂)), ((((11025 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ - (22050 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ + (29187 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ + (11025 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ - (29187 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ + (18162 : K) * c₁ * c₁ * c₁ * c₁)) / ((32 : K) * c₂ * c₂ * s * s))]⟩,
       ⟨3, 4, [(((-(31347 : K) * (v₁ : K) * c₁ * c₁ * c₁ + (31347 : K) * (v₃ : K) * c₁ * c₁ * c₁ - (31347 : K) * c₁ * c₁ * c₁)) / ((2 : K) * c₂ * s)), ((((5328990 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ - (7366545 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ + (9433260 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ + (2037555 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ - (6141825 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ + (4104270 : K) * c₁ * c₁ * c₁ * c₁)) / ((8 : K) * c₂ * s * s)), (((-(873828972 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (1502399016 : K) * (v₁ : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (12037248 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s - (1424071611 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (728911791 : K) * (v₁ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (24074496 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s + (1090882161 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (24074496 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s - (590312853 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (100341747 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (12037248 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s - (12411225 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (24074496 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s - (47860308 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (12037248 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s - (40070214 : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / ((64 : K) * c₂ * s * s * s))]⟩,
       ⟨1, 1, [(((-(3 : K) * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂))]⟩,
       ⟨1, 4, [((((10449 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (10449 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (10449 : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / ((2 : K) * s * c₂ * c₂))]⟩,
       ⟨3, 2, [((((10449 : K) * (v₁ : K) * c₁ * c₁ * c₁ - (10449 : K) * (v₃ : K) * c₁ * c₁ * c₁ + (10449 : K) * c₁ * c₁ * c₁)) / ((4 : K) * s)), (((-(2873475 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ + (4649805 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ - (5087934 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ - (1776330 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ + (3990789 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ - (2214459 : K) * c₁ * c₁ * c₁ * c₁)) / ((16 : K) * s * s)), ((((779505849 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (1735087797 : K) * (v₁ : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (4012416 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s + (1790296425 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (1246858272 : K) * (v₁ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (8024832 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s - (2586701223 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (8024832 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s + (1382889672 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (291276324 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (4012416 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s + (911605023 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (8024832 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s - (992427795 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (4012416 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s + (372099096 : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / ((128 : K) * s * s * s))]⟩,
       ⟨3, 2, [((((387 : K) * (v₁ : K) * c₁ * c₁ * c₁ - (387 : K) * (v₃ : K) * c₁ * c₁ * c₁ + (387 : K) * c₁ * c₁ * c₁)) / ((4 : K) * s)), (((-(106425 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ + (172215 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ + (41796 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * s - (166383 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ - (65790 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ - (41796 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s + (125748 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ + (41796 : K) * c₁ * c₁ * c₁ * c₁ * s - (59958 : K) * c₁ * c₁ * c₁ * c₁)) / ((16 : K) * s * s)), ((((28870587 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (64262511 : K) * (v₁ : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (23136408 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s + (54174825 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (46179936 : K) * (v₁ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (37495656 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s - (76171239 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (41000688 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s + (28676916 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (10788012 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (14359248 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s + (26263089 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (32223528 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s - (18847755 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (17864280 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s + (3372678 : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / ((128 : K) * s * s * s))]⟩,
       ⟨3, 4, [(((-(31347 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (31347 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (31347 : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / ((2 : K) * s * c₂ * c₂ * c₂)), ((((8620425 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (13949415 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (16016130 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (5328990 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (12724695 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (7395705 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / ((8 : K) * s * s * c₂ * c₂ * c₂)), (((-(2338517547 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (5205263391 : K) * (v₁ : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (12037248 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s - (5784669675 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (3740574816 : K) * (v₁ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (24074496 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s + (8429675589 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (24074496 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s - (4917443256 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (873828972 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (12037248 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s - (2990606589 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (24074496 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s + (3588068745 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (12037248 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s - (1471291128 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / ((64 : K) * c₂ * c₂ * c₂ * s * s * s))]⟩,
       ⟨1, 4, [((((10449 : K) * (v₁ : K) * c₁ * c₁ * c₁ - (10449 : K) * (v₃ : K) * c₁ * c₁ * c₁ + (10449 : K) * c₁ * c₁ * c₁)) / ((2 : K) * s))]⟩,
       ⟨1, 1, [(((-(3 : K) * c₁)) / (c₂))]⟩,
       ⟨3, -2, [(((c₂ * c₂ * c₂)) / ((162 : K) * c₁ * c₁)), ((((4 : K) * c₂ * c₂ * c₂ * s + (3 : K) * c₂ * c₂ * c₂)) / ((24 : K) * c₁ * s)), (((c₂ * c₂ * c₂)) / (s))]⟩,
       ⟨3, -2, [(((-c₂)) / ((6 : K))), ((((35 : K) * (v₁ : K) * c₁ * c₂ - (35 : K) * (v₃ : K) * c₁ * c₂ + (27 : K) * c₁ * c₂)) / ((8 : K) * s)), (((-(3675 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₂ + (7350 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₂ - (8049 : K) * (v₁ : K) * c₁ * c₁ * c₂ - (3675 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₂ + (8049 : K) * (v₃ : K) * c₁ * c₁ * c₂ - (4374 : K) * c₁ * c₁ * c₂)) / ((64 : K) * s * s))]⟩,
       ⟨1, 0, [(1 : K)]⟩,
       ⟨3, 0, [(1 : K), ((((108 : K) * c₁ * s + (81 : K) * c₁)) / ((4 : K) * s)), ((((162 : K) * c₁ * c₁)) / (s))]⟩,
       ⟨3, 0, [(1 : K), (((-(27 : K) * c₁ * s + (6 : K) * c₁)) / (s)), (((-(162 : K) * c₁ * c₁)) / (s))]⟩,
       ⟨1, 0, [c₁]⟩,
       ⟨1, 0, [c₂]⟩,
       ⟨1, 0, [(1 : K)]⟩,
       ⟨3, 0, [c₁, ((((108 : K) * (v₁ : K) * c₁ * c₁ * s + (81 : K) * (v₁ : K) * c₁ * c₁)) / ((4 : K) * s)), ((((11664 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * s * s + (17496 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * s + (6561 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ - (11664 : K) * (v₁ : K) * c₁ * c₁ * c₁ * s * s - (12312 : K) * (v₁ : K) * c₁ * c₁ * c₁ * s - (6561 : K) * (v₁ : K) * c₁ * c₁ * c₁)) / ((32 : K) * s * s))]⟩,
       ⟨3, 0, [c₂, ((((216 : K) * (v₁ : K) * c₁ * c₂ * s + (162 : K) * (v₁ : K) * c₁ * c₂ - (108 : K) * (v₃ : K) * c₁ * c₂ * s - (81 : K) * (v₃ : K) * c₁ * c₂ + (108 : K) * c₁ * c₂ * s + (81 : K) * c₁ * c₂)) / ((4 : K) * s)), ((((46656 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₂ * s * s + (69984 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₂ * s + (26244 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₂ - (46656 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₂ * s * s - (69984 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₂ * s - (26244 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₂ + (23328 : K) * (v₁ : K) * c₁ * c₁ * c₂ * s * s + (45360 : K) * (v₁ : K) * c₁ * c₁ * c₂ * s + (13122 : K) * (v₁ : K) * c₁ * c₁ * c₂ + (11664 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₂ * s * s + (17496 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₂ * s + (6561 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₂ - (11664 : K) * (v₃ : K) * c₁ * c₁ * c₂ * s * s - (22680 : K) * (v₃ : K) * c₁ * c₁ * c₂ * s - (6561 : K) * (v₃ : K) * c₁ * c₁ * c₂ + (5184 : K) * c₁ * c₁ * c₂ * s)) / ((32 : K) * s * s))]⟩,
       ⟨1, 0, [(1 : K)]⟩,
       ⟨3, 0, [c₁, (((-(27 : K) * (v₁ : K) * c₁ * c₁ * s + (6 : K) * (v₁ : K) * c₁ * c₁)) / (s)), ((((729 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * s * s - (324 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * s + (36 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ - (729 : K) * (v₁ : K) * c₁ * c₁ * c₁ * s * s - (36 : K) * (v₁ : K) * c₁ * c₁ * c₁)) / ((2 : K) * s * s))]⟩,
       ⟨3, 0, [c₂, (((-(54 : K) * (v₁ : K) * c₁ * c₂ * s + (12 : K) * (v₁ : K) * c₁ * c₂ + (27 : K) * (v₃ : K) * c₁ * c₂ * s - (6 : K) * (v₃ : K) * c₁ * c₂ - (27 : K) * c₁ * c₂ * s + (6 : K) * c₁ * c₂)) / (s)), ((((2916 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₂ * s * s - (1296 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₂ * s + (144 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₂ - (2916 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₂ * s * s + (1296 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₂ * s - (144 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₂ + (1458 : K) * (v₁ : K) * c₁ * c₁ * c₂ * s * s - (1296 : K) * (v₁ : K) * c₁ * c₁ * c₂ * s + (72 : K) * (v₁ : K) * c₁ * c₁ * c₂ + (729 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₂ * s * s - (324 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₂ * s + (36 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₂ - (729 : K) * (v₃ : K) * c₁ * c₁ * c₂ * s * s + (648 : K) * (v₃ : K) * c₁ * c₁ * c₂ * s - (36 : K) * (v₃ : K) * c₁ * c₁ * c₂ - (324 : K) * c₁ * c₁ * c₂ * s)) / ((2 : K) * s * s))]⟩,
       ⟨1, 0, [(1 : K)]⟩,
       ⟨1, 0, [(((-(3 : K) * c₁)) / (c₂))]⟩,
       ⟨1, 3, [((((10449 : K) * (v₁ : K) * c₁ * c₁ - (10449 : K) * (v₃ : K) * c₁ * c₁ + (10449 : K) * c₁ * c₁)) / ((2 : K) * s))]⟩,
       ⟨1, 4, [((((31347 : K) * (v₁ : K) * c₁ * c₁ * c₁ - (31347 : K) * (v₃ : K) * c₁ * c₁ * c₁ + (31347 : K) * c₁ * c₁ * c₁)) / ((2 : K) * c₂ * s))]⟩,
       ⟨3, 2, [((((162 : K) * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂)), ((((8748 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * s + (6561 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁)) / ((2 : K) * s * c₂ * c₂ * c₂)), ((((944784 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s + (1417176 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s + (531441 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (944784 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (997272 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s - (531441 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / ((16 : K) * s * s * c₂ * c₂ * c₂))]⟩,
       ⟨3, 2, [((((162 : K) * c₁ * c₁)) / (c₂ * c₂)), ((((17496 : K) * (v₁ : K) * c₁ * c₁ * c₁ * s + (13122 : K) * (v₁ : K) * c₁ * c₁ * c₁ - (8748 : K) * (v₃ : K) * c₁ * c₁ * c₁ * s - (6561 : K) * (v₃ : K) * c₁ * c₁ * c₁ + (8748 : K) * c₁ * c₁ * c₁ * s + (6561 : K) * c₁ * c₁ * c₁)) / ((2 : K) * s * c₂ * c₂)), ((((3779136 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * s * s + (5668704 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * s + (2125764 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ - (3779136 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s * s - (5668704 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s - (2125764 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ + (1889568 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * s * s + (3674160 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * s + (1062882 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ + (944784 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s * s + (1417176 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s + (531441 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ - (944784 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s * s - (1837080 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s - (531441 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ + (419904 : K) * c₁ * c₁ * c₁ * c₁ * s)) / ((16 : K) * c₂ * c₂ * s * s))]⟩,
       ⟨1, 0, [(((c₁ * c₁)) / (c₂ * c₂))]⟩,
       ⟨3, 2, [(((-(6 : K) * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂ * c₂)), ((((648 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s + (171 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (324 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s - (243 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (648 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s + (243 : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / ((2 : K) * s * c₂ * c₂ * c₂ * c₂)), (((-(139968 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (73872 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s - (9747 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (139968 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s + (141912 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s + (27702 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (209952 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (178848 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s - (45657 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (34992 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (52488 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s - (19683 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (104976 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s + (157464 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s + (59049 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (69984 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (104976 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s - (39366 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / ((16 : K) * s * s * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨3, 2, [(((-(6 : K) * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂)), ((((162 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * s - (36 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ + (162 : K) * c₁ * c₁ * c₁ * c₁ * s)) / (s * c₂ * c₂ * c₂)), (((-(2187 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s + (972 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s - (108 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (2187 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s + (972 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s + (108 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / (s * s * c₂ * c₂ * c₂))]⟩,
       ⟨1, 6, [(((-(708588 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s - (373977 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (708588 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s + (373977 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (708588 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s - (373977 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / (s * c₂ * c₂ * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 3, [(((-(486 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 6, [(((-(2539107 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (2539107 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (2539107 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / (s * c₂ * c₂ * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 7, [((((2125764 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s + (1121931 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (2125764 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s - (1121931 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (2125764 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s + (1121931 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / (s * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 3, [(((-(486 : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 3, [(((-(486 : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 3, [(((-(10449 : K) * (v₁ : K) * c₁ * c₁ + (10449 : K) * (v₃ : K) * c₁ * c₁ - (10449 : K) * c₁ * c₁)) / ((2 : K) * s))]⟩,
       ⟨1, 4, [((((8748 : K) * (v₁ : K) * c₁ * c₁ * c₁ * s + (4617 : K) * (v₁ : K) * c₁ * c₁ * c₁ - (8748 : K) * (v₃ : K) * c₁ * c₁ * c₁ * s - (4617 : K) * (v₃ : K) * c₁ * c₁ * c₁ + (8748 : K) * c₁ * c₁ * c₁ * s + (4617 : K) * c₁ * c₁ * c₁)) / ((2 : K) * c₂ * s))]⟩,
       ⟨1, 0, [(((-c₂)) / (c₁))]⟩,
       ⟨1, -3, [(((-(2 : K) * s)) / ((10449 : K) * c₁ * c₁ * ((v₁ : K) - (v₃ : K) + (1 : K))))]⟩,
       ⟨1, -4, [((((2 : K) * c₂ * s)) / ((243 : K) * ((v₁ : K) - (v₃ : K) + (1 : K)) * c₁ * c₁ * c₁ * (((36 : K) * s) + (19 : K))))]⟩,
       ⟨1, 0, [(((-c₁)) / (c₂))]⟩,
       ⟨⟨1, 0, [(-(1 : K))]⟩, ⟨1, 0, [((((43 : K) * c₂)) / ((((36 : K) * s) + (19 : K))))]⟩, ⟨1, -3, [((((2 : K) * s)) / ((3483 : K) * c₂ * c₁ * c₁ * ((v₁ : K) - (v₃ : K) + (1 : K))))]⟩, ⟨1, -3, [(((-(2 : K) * s)) / ((81 : K) * ((v₁ : K) - (v₃ : K) + (1 : K)) * c₁ * c₁ * (((36 : K) * s) + (19 : K))))]⟩⟩,
       ⟨⟨1, 3, [(((-(10449 : K) * (v₁ : K) * c₁ * c₁ + (10449 : K) * (v₃ : K) * c₁ * c₁ - (10449 : K) * c₁ * c₁)) / ((2 : K) * s))]⟩, ⟨1, 1, [((((129 : K) * (v₁ : K) * c₁ * c₂ * c₂ - (129 : K) * (v₃ : K) * c₁ * c₂ * c₂ + (129 : K) * c₁ * c₂ * c₂)) / ((4 : K) * s))]⟩, ⟨1, 2, [((((162 : K) * c₁ * c₁)) / (c₂ * c₂ * c₂))]⟩, ⟨1, 0, [(((-c₁)) / (c₂))]⟩⟩,
       ⟨⟨1, 4, [((((8748 : K) * (v₁ : K) * c₁ * c₁ * c₁ * s + (4617 : K) * (v₁ : K) * c₁ * c₁ * c₁ - (8748 : K) * (v₃ : K) * c₁ * c₁ * c₁ * s - (4617 : K) * (v₃ : K) * c₁ * c₁ * c₁ + (8748 : K) * c₁ * c₁ * c₁ * s + (4617 : K) * c₁ * c₁ * c₁)) / ((2 : K) * c₂ * s))]⟩, ⟨1, 2, [(((-(2916 : K) * (v₁ : K) * c₁ * c₁ * c₁ * s - (1539 : K) * (v₁ : K) * c₁ * c₁ * c₁ + (2916 : K) * (v₃ : K) * c₁ * c₁ * c₁ * s + (1539 : K) * (v₃ : K) * c₁ * c₁ * c₁ - (2916 : K) * c₁ * c₁ * c₁ * s - (1539 : K) * c₁ * c₁ * c₁)) / ((4 : K) * s))]⟩, ⟨1, 2, [((((6 : K) * c₁)) / (c₂ * c₂))]⟩, ⟨1, 0, [(((-c₁)) / (c₂))]⟩⟩⟩ := by
  dsimp (config := { zeta := true, beta := true, iota := true, proj := true }) only [B1StepStgCond]
  try generalize h__d4 : (((76 : K) * (s * s) * (v₁ : K)) - ((76 : K) * (s * s) * (v₃ : K)) + ((76 : K) * (s * s)) + ((81 : K) * (v₁ : K)) + (81 : K)) = d__4 at *
  try generalize h__d1 : ((v₁ : K) - (v₃ : K) + (1 : K)) = d__1 at *
  try generalize h__d3 : (((36 : K) * s) + (19 : K)) = d__3 at *
  try generalize h__d2 : ((v₁ : K) + (1 : K)) = d__2 at *
  try generalize h__d5 : (s + (1 : K)) = d__5 at *
  try generalize h__d6 : (s - (2 : K)) = d__6 at *
  try generalize h__d7 : (s - (3 : K)) = d__7 at *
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
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (387 : K) ≠ 0)) hc1) hc1) hc1) hv_nz1) (mul_ne_zero ((by norm_num : (4 : K) ≠ 0)) hs))⟩, by b1_jp,
      (by b1_om), by b1_jp⟩,
     ⟨⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-31347 : K) ≠ 0)) hc1) hc1) hc1) hc1) hc1) hv_nz1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (2 : K) ≠ 0)) hs) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-31347 : K) ≠ 0)) hc1) hc1) hc1) hc1) hc1) hv_nz1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (2 : K) ≠ 0)) hs) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-31347 : K) ≠ 0)) hc1) hc1) hc1) hc1) hc1) hv_nz1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (2 : K) ≠ 0)) hs) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-31347 : K) ≠ 0)) hc1) hc1) hc1) hv_nz1) (mul_ne_zero (mul_ne_zero ((by norm_num : (2 : K) ≠ 0)) hc2) hs)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-31347 : K) ≠ 0)) hc1) hc1) hc1) hv_nz1) (mul_ne_zero (mul_ne_zero ((by norm_num : (2 : K) ≠ 0)) hc2) hs)), by b1_om, by b1_om, by b1_eq⟩,
      by b1_jp,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (hc1) hc1) (mul_ne_zero (hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩⟩,
     ⟨by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev⟩,
     ⟨by b1_jp, (by b1_om), by b1_jp, by b1_jp,
      by b1_jp, (by b1_om), by b1_jp,
      by b1_jp, by b1_jp, (by b1_om), by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_zto, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-19683 : K) ≠ 0)) hv_nz1) hc1) hc1) hc1) hc1) hc1) hc1) hc1) hc1) hs_nz1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hs) hc2) hc2) hc2) hc2) hc2) hc2))⟩, by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp⟩,
     ⟨⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (486 : K) ≠ 0)) hc1) hc1) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (486 : K) ≠ 0)) hc1) hc1) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (486 : K) ≠ 0)) hc1) hc1) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-10449 : K) ≠ 0)) hc1) hc1) hv_nz1) (mul_ne_zero ((by norm_num : (2 : K) ≠ 0)) hs)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (243 : K) ≠ 0)) hv_nz1) hc1) hc1) hc1) hs_nz1) (mul_ne_zero (mul_ne_zero ((by norm_num : (2 : K) ≠ 0)) hc2) hs)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero ((by norm_num : (-1 : K) ≠ 0)) hc2) (hc1)), by b1_om, by b1_om, by b1_eq⟩,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp⟩⟩

set_option linter.unusedVariables false in
set_option maxHeartbeats 2400000 in
private theorem cHA_Bp_mid_R3_cond {K : Type u} [Field K] [CharZero K]
    (v₁ v₂ v₃ : ℤ) {c₁ c₂ s : K}
    (hc1 : c₁ ≠ 0) (hc2 : c₂ ≠ 0) (hs : s ≠ 0)
    (hv1 : v₁ ≤ -2)
    (hv2 : v₂ = 2 * v₁ - v₃ + 1)
    (hcmp : v₃ < 3 * v₁ + 3)
    (hv_nz1 : ((v₁ : K) - (v₃ : K) + (1 : K)) ≠ 0)
    (hv_nz2 : ((v₁ : K) + (1 : K)) ≠ 0)
    (hs_nz1 : (((36 : K) * s) + (19 : K)) ≠ 0)
    (hs_nz2 : (((76 : K) * (s * s) * (v₁ : K)) - ((76 : K) * (s * s) * (v₃ : K)) + ((76 : K) * (s * s)) + ((81 : K) * (v₁ : K)) + (81 : K)) ≠ 0)
    (hs_nz3 : (s + (1 : K)) ≠ 0)
    (hs_nz4 : (s - (2 : K)) ≠ 0)
    (hs_nz5 : (s - (3 : K)) ≠ 0) :
    B1StepStgCond ⟨.XE (.TL), .XR, .XE (.TL), .XL, .XL, .XE (.TR), .XL, .XE (.TE 0), .XL, .XL, .XR, .XL, .XR, .XL, .XL, .XL⟩ (v₁) (2 * v₁ - v₃ + 1) (v₃) (c₁) c₂
      ⟨(-v₃), (v₂ + 1), (v₁ - v₂ - v₃ + 1), (v₁ + 1)⟩ ⟨(v₁ - 2 * v₃ + 1), (2 * v₁ - 2 * v₃ + 2), (-v₂), (v₁ - v₂)⟩ ⟨(-v₃), (v₁ - v₃ + 1), (-v₂), (v₁ - v₂)⟩
      ⟨⟨1, 0, [(-(1 : K))]⟩, ⟨1, 0, [((((43 : K) * c₂)) / ((((36 : K) * s) + (19 : K))))]⟩, ⟨1, -3, [((((2 : K) * s)) / ((3483 : K) * c₂ * c₁ * c₁ * ((v₁ : K) - (v₃ : K) + (1 : K))))]⟩, ⟨1, -3, [(((-(2 : K) * s)) / ((81 : K) * ((v₁ : K) - (v₃ : K) + (1 : K)) * c₁ * c₁ * (((36 : K) * s) + (19 : K))))]⟩⟩
      ⟨⟨1, -3, [(((-(16 : K) * s)) / ((3483 : K) * c₁ * c₁ * ((v₁ : K) - (v₃ : K) + (1 : K))))]⟩, ⟨1, -1, [(((-(3 : K) * c₁)) / (s))]⟩, ⟨1, -2, [(((-(16 : K) * s * s)) / ((10449 : K) * c₂ * c₁ * c₁ * ((v₁ : K) - (v₃ : K) + (1 : K))))]⟩, ⟨1, 0, [(((-c₁)) / (c₂))]⟩⟩
      ⟨⟨1, 0, [(((-(4 : K))) / ((3 : K)))]⟩, ⟨1, 0, [((((4 : K) * c₁)) / (s))]⟩, ⟨1, 0, [(((s + (1 : K))) / ((3 : K) * c₂))]⟩, ⟨1, 0, [(((-c₁ * s - c₁)) / (c₂ * s))]⟩⟩
      ⟨(v₂ - v₃ + 1), (v₁ + v₂ - v₃ + 2), 1, (v₁ + 1)⟩ ⟨(v₁ - v₂ - 2 * v₃), (2 * v₁ - v₂ - 2 * v₃ + 1), (v₁ - 2 * v₂ - v₃), (2 * v₁ - 2 * v₂ - v₃)⟩ ⟨(-v₃), (v₁ - v₂ - v₃), (-v₁ + v₂ + v₃ + 1), v₃⟩
      ⟨⟨1, -3, [((((2 : K) * s)) / ((81 : K) * ((v₁ : K) - (v₃ : K) + (1 : K)) * c₁ * c₁ * (((36 : K) * s) + (19 : K))))]⟩,
       ⟨1, -3, [((((16 : K) * s)) / ((3483 : K) * c₁ * c₂ * ((v₁ : K) - (v₃ : K) + (1 : K))))]⟩,
       ⟨1, 0, [((((4 : K) * c₁ * s + (4 : K) * c₁)) / ((3 : K) * c₂ * s))]⟩,
       ⟨1, -3, [((((16 : K) * s)) / ((3483 : K) * c₁ * c₁ * ((v₁ : K) - (v₃ : K) + (1 : K))))]⟩,
       ⟨1, -3, [(((-(8 : K) * s)) / ((10449 : K) * c₂ * c₁ * c₁ * ((v₁ : K) - (v₃ : K) + (1 : K))))]⟩,
       ⟨1, -2, [(((-(16 : K) * s * s - (16 : K) * s)) / ((10449 : K) * c₁ * c₂ * c₂ * ((v₁ : K) - (v₃ : K) + (1 : K))))]⟩,
       ⟨1, -3, [(((-(2 : K) * s * s - (2 : K) * s)) / ((243 : K) * ((v₁ : K) - (v₃ : K) + (1 : K)) * c₂ * c₁ * c₁ * (((36 : K) * s) + (19 : K))))]⟩,
       ⟨1, 0, [(((c₁ * c₁ * s + c₁ * c₁)) / (s * c₂ * c₂))]⟩,
       ⟨1, -6, [((((128 : K) * s * s)) / ((846369 : K) * ((v₁ : K) - (v₃ : K) + (1 : K)) * ((v₁ : K) - (v₃ : K) + (1 : K)) * c₁ * c₁ * c₁ * c₁ * (((36 : K) * s) + (19 : K))))]⟩,
       ⟨1, -3, [((((8 : K) * s + (8 : K))) / ((243 : K) * ((v₁ : K) - (v₃ : K) + (1 : K)) * c₂ * c₂ * (((36 : K) * s) + (19 : K))))]⟩,
       ⟨1, -3, [(((-(16 : K) * s - (16 : K))) / ((81 : K) * ((v₁ : K) - (v₃ : K) + (1 : K)) * c₂ * (((36 : K) * s) + (19 : K))))]⟩,
       ⟨1, -3, [(((-(64 : K))) / ((3483 : K) * c₂ * ((v₁ : K) - (v₃ : K) + (1 : K))))]⟩,
       ⟨1, -4, [(((8 : K)) / ((81 : K) * ((v₁ : K) - (v₃ : K) + (1 : K)) * c₁ * (((36 : K) * s) + (19 : K))))]⟩,
       ⟨1, -6, [((((128 : K) * s * s + (128 : K) * s)) / ((846369 : K) * ((v₁ : K) - (v₃ : K) + (1 : K)) * ((v₁ : K) - (v₃ : K) + (1 : K)) * c₁ * c₁ * c₂ * c₂ * (((36 : K) * s) + (19 : K))))]⟩,
       ⟨1, -3, [(((-(16 : K) * c₂ * s)) / ((81 : K) * ((v₁ : K) - (v₃ : K) + (1 : K)) * c₁ * c₁ * (((36 : K) * s) + (19 : K))))]⟩,
       ⟨1, -3, [((((8 : K) * s)) / ((243 : K) * ((v₁ : K) - (v₃ : K) + (1 : K)) * c₁ * c₁ * (((36 : K) * s) + (19 : K))))]⟩,
       ⟨1, 2, [(((-(10449 : K) * (v₁ : K) * c₁ * c₂ * c₂ + (10449 : K) * (v₃ : K) * c₁ * c₂ * c₂ - (10449 : K) * c₁ * c₂ * c₂)) / ((16 : K) * s * (s + (1 : K))))]⟩,
       ⟨1, 3, [(((-(8748 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * s - (4617 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ + (8748 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s + (4617 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ - (8748 : K) * c₁ * c₁ * c₁ * c₁ * s - (4617 : K) * c₁ * c₁ * c₁ * c₁)) / ((2 : K) * c₂ * s * s))]⟩,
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
       ⟨1, -3, [(((-(8 : K) * s)) / ((10449 : K) * c₁ * c₂ * ((v₁ : K) - (v₃ : K) + (1 : K))))]⟩,
       ⟨1, -3, [((((40 : K) * s)) / ((10449 : K) * c₁ * c₁ * ((v₁ : K) - (v₃ : K) + (1 : K))))]⟩,
       ⟨1, -6, [(((-(320 : K) * s * s)) / ((2539107 : K) * ((v₁ : K) - (v₃ : K) + (1 : K)) * ((v₁ : K) - (v₃ : K) + (1 : K)) * c₁ * c₁ * c₁ * c₁ * (((36 : K) * s) + (19 : K))))]⟩,
       ⟨1, -2, [(((-(16 : K) * s * s - (16 : K) * s)) / ((10449 : K) * c₂ * c₂ * ((v₁ : K) - (v₃ : K) + (1 : K))))]⟩,
       ⟨1, 0, [(1 : K)]⟩,
       ⟨1, 0, [(((c₁ * c₁ * s + c₁ * c₁)) / (s * c₂ * c₂))]⟩,
       ⟨1, -3, [(((-(2 : K) * s * s - (4 : K) * s - (2 : K))) / ((243 : K) * ((v₁ : K) - (v₃ : K) + (1 : K)) * c₂ * c₂ * (((36 : K) * s) + (19 : K))))]⟩,
       ⟨1, 0, [(((c₁ * c₁ * s + c₁ * c₁)) / (s * c₂ * c₂))]⟩,
       ⟨1, -2, [(((-(16 : K) * c₁ * c₁ * s * s - (32 : K) * c₁ * c₁ * s - (16 : K) * c₁ * c₁)) / ((10449 : K) * c₂ * c₂ * c₂ * c₂ * ((v₁ : K) - (v₃ : K) + (1 : K))))]⟩,
       ⟨1, -5, [(((-(128 : K) * s * s * s - (256 : K) * s * s - (128 : K) * s)) / ((2539107 : K) * ((v₁ : K) - (v₃ : K) + (1 : K)) * ((v₁ : K) - (v₃ : K) + (1 : K)) * c₂ * c₂ * c₂ * c₂ * (((36 : K) * s) + (19 : K))))]⟩,
       ⟨1, -5, [(((-(128 : K) * c₁ * s * s * s - (256 : K) * c₁ * s * s - (128 : K) * c₁ * s)) / ((109181601 : K) * c₂ * c₂ * c₂ * c₂ * c₂ * ((v₁ : K) - (v₃ : K) + (1 : K)) * ((v₁ : K) - (v₃ : K) + (1 : K))))]⟩,
       ⟨1, -5, [(((-(128 : K) * s * s * s - (256 : K) * s * s - (128 : K) * s)) / ((2539107 : K) * ((v₁ : K) - (v₃ : K) + (1 : K)) * ((v₁ : K) - (v₃ : K) + (1 : K)) * c₂ * c₂ * c₂ * c₂ * (((36 : K) * s) + (19 : K))))]⟩,
       ⟨1, -3, [((((8 : K) * s + (8 : K))) / ((243 : K) * ((v₁ : K) - (v₃ : K) + (1 : K)) * c₂ * c₂ * (((36 : K) * s) + (19 : K))))]⟩,
       ⟨1, -3, [((((8 : K) * s + (8 : K))) / ((243 : K) * ((v₁ : K) - (v₃ : K) + (1 : K)) * c₂ * c₂ * (((36 : K) * s) + (19 : K))))]⟩,
       ⟨1, 0, [(((-(36 : K) * c₁ * s - (19 : K) * c₁)) / ((43 : K) * c₂))]⟩,
       ⟨1, 0, [(-(1 : K))]⟩,
       ⟨1, 2, [((((10449 : K) * (v₁ : K) * c₂ * c₂ - (10449 : K) * (v₃ : K) * c₂ * c₂ + (10449 : K) * c₂ * c₂)) / ((16 : K) * s * (s + (1 : K))))]⟩,
       ⟨1, 0, [(((-(43 : K) * c₂)) / (c₁ * (((36 : K) * s) + (19 : K))))]⟩,
       ⟨1, 0, [(-(1 : K))]⟩,
       ⟨1, -2, [((((16 : K) * s * s + (16 : K) * s)) / ((10449 : K) * c₂ * c₂ * ((v₁ : K) - (v₃ : K) + (1 : K))))]⟩,
       ⟨⟨1, -3, [(((-(16 : K) * c₂ * s)) / ((81 : K) * ((v₁ : K) - (v₃ : K) + (1 : K)) * c₁ * c₁ * c₁ * (((36 : K) * s) + (19 : K))))]⟩, ⟨1, -3, [((((16 : K) * c₂ * s)) / ((81 : K) * ((v₁ : K) - (v₃ : K) + (1 : K)) * c₁ * c₁ * (((36 : K) * s) + (19 : K))))]⟩, ⟨1, -3, [((((8 : K) * s)) / ((243 : K) * ((v₁ : K) - (v₃ : K) + (1 : K)) * c₁ * c₁ * c₁ * (((36 : K) * s) + (19 : K))))]⟩, ⟨1, -3, [(((-(8 : K) * s)) / ((243 : K) * ((v₁ : K) - (v₃ : K) + (1 : K)) * c₁ * c₁ * (((36 : K) * s) + (19 : K))))]⟩⟩,
       ⟨⟨1, 0, [(((-(36 : K) * c₁ * s - (19 : K) * c₁)) / ((43 : K) * c₂))]⟩, ⟨1, 0, [((((36 : K) * c₁ * c₁ * s + (19 : K) * c₁ * c₁)) / ((43 : K) * c₂))]⟩, ⟨1, -2, [(((-(16 : K) * s * s - (16 : K) * s)) / ((10449 : K) * c₁ * c₂ * c₂ * ((v₁ : K) - (v₃ : K) + (1 : K))))]⟩, ⟨1, -2, [((((16 : K) * s * s + (16 : K) * s)) / ((10449 : K) * c₂ * c₂ * ((v₁ : K) - (v₃ : K) + (1 : K))))]⟩⟩,
       ⟨⟨1, 0, [(-(1 : K))]⟩, ⟨1, 3, [((((8748 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * s + (4617 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ - (8748 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s - (4617 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ + (8748 : K) * c₁ * c₁ * c₁ * c₁ * s + (4617 : K) * c₁ * c₁ * c₁ * c₁)) / ((2 : K) * c₂ * s * s))]⟩, ⟨1, -1, [(((-(43 : K) * c₂)) / ((8 : K) * (((36 : K) * s) + (19 : K)) * c₁ * c₁))]⟩, ⟨1, 2, [((((10449 : K) * (v₁ : K) * c₁ * c₁ - (10449 : K) * (v₃ : K) * c₁ * c₁ + (10449 : K) * c₁ * c₁)) / ((16 : K) * s * s))]⟩⟩⟩ := by
  dsimp (config := { zeta := true, beta := true, iota := true, proj := true }) only [B1StepStgCond]
  try generalize h__d4 : (((76 : K) * (s * s) * (v₁ : K)) - ((76 : K) * (s * s) * (v₃ : K)) + ((76 : K) * (s * s)) + ((81 : K) * (v₁ : K)) + (81 : K)) = d__4 at *
  try generalize h__d1 : ((v₁ : K) - (v₃ : K) + (1 : K)) = d__1 at *
  try generalize h__d3 : (((36 : K) * s) + (19 : K)) = d__3 at *
  try generalize h__d2 : ((v₁ : K) + (1 : K)) = d__2 at *
  try generalize h__d5 : (s + (1 : K)) = d__5 at *
  try generalize h__d6 : (s - (2 : K)) = d__6 at *
  try generalize h__d7 : (s - (3 : K)) = d__7 at *
  refine ⟨⟨by omega, by omega, by omega, by omega, by omega, by omega,
      by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
      by omega, by omega, by omega, by omega⟩,
     ⟨by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero ((by norm_num : (-8 : K) ≠ 0)) hs) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (10449 : K) ≠ 0)) hc2) hc1) hc1) hv_nz1))⟩, by b1_jp,
      (by b1_om), by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-2 : K) ≠ 0)) hs) hs_nz3) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (243 : K) ≠ 0)) hv_nz1) hc2) hc1) hc1) hs_nz1))⟩, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero ((by norm_num : (8 : K) ≠ 0)) (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (81 : K) ≠ 0)) hv_nz1) hc1) hs_nz1))⟩, by b1_jp,
      (by b1_om), by b1_jp⟩,
     ⟨⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (128 : K) ≠ 0)) hs) hs_nz3) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (846369 : K) ≠ 0)) hv_nz1) hv_nz1) hc1) hc1) hc2) hc2) hs_nz1)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (128 : K) ≠ 0)) hs) hs_nz3) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (846369 : K) ≠ 0)) hv_nz1) hv_nz1) hc1) hc1) hc2) hc2) hs_nz1)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (128 : K) ≠ 0)) hs) hs_nz3) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (846369 : K) ≠ 0)) hv_nz1) hv_nz1) hc1) hc1) hc2) hc2) hs_nz1)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (128 : K) ≠ 0)) hs) hs) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (846369 : K) ≠ 0)) hv_nz1) hv_nz1) hc1) hc1) hc1) hc1) hs_nz1)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (128 : K) ≠ 0)) hs) hs) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (846369 : K) ≠ 0)) hv_nz1) hv_nz1) hc1) hc1) hc1) hc1) hs_nz1)), by b1_om, by b1_om, by b1_eq⟩,
      by b1_jp,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (hs_nz3) hc1) hc1) (mul_ne_zero (mul_ne_zero (hs) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩⟩,
     ⟨by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev⟩,
     ⟨by b1_jp, ⟨by b1_om, by b1_om, by b1_om, by b1_zto, by b1_nz_goal (div_ne_zero (mul_ne_zero ((by norm_num : (40 : K) ≠ 0)) hs) (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (10449 : K) ≠ 0)) hc1) hc1) hv_nz1))⟩, by b1_jp, by b1_jp,
      by b1_jp, (by b1_om), by b1_jp,
      by b1_jp, by b1_jp, (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp⟩,
     ⟨⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (128 : K) ≠ 0)) hs) hs_nz3) hs_nz3) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (2539107 : K) ≠ 0)) hv_nz1) hv_nz1) hc2) hc2) hc2) hc2) hs_nz1)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (128 : K) ≠ 0)) hs) hs_nz3) hs_nz3) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (2539107 : K) ≠ 0)) hv_nz1) hv_nz1) hc2) hc2) hc2) hc2) hs_nz1)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (128 : K) ≠ 0)) hs) hs_nz3) hs_nz3) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (2539107 : K) ≠ 0)) hv_nz1) hv_nz1) hc2) hc2) hc2) hc2) hs_nz1)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-1 : K) ≠ 0)) hc1) hs_nz1) (mul_ne_zero ((by norm_num : (43 : K) ≠ 0)) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (by norm_num : (-1 : K) ≠ 0), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (10449 : K) ≠ 0)) hc2) hc2) hv_nz1) (mul_ne_zero (mul_ne_zero ((by norm_num : (16 : K) ≠ 0)) hs) hs_nz3)), by b1_om, by b1_om, by b1_eq⟩,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp⟩⟩

set_option maxHeartbeats 1600000 in
theorem classB1_cHA_Bp_mid_norm {K : Type u} [Field K] [CharZero K]
    {F₀ F₁ F₂ F₃ : RatFunc K} {v₁ v₂ v₃ : ℤ} {c₁ c₂ : K}
    (hc1 : c₁ ≠ 0) (hc2 : c₂ ≠ 0)
    (hF₀ : HasOrdVal F₀ 0 1) (hF₁ : HasOrdVal F₁ v₁ c₁)
    (hF₂ : HasOrdVal F₂ v₂ c₂) (hF₃ : HasOrdVal F₃ v₃ 1)
    (hv1 : v₁ ≤ -2) (hv2 : v₂ = 2 * v₁ - v₃ + 1) (hcmp : v₃ < 3 * v₁ + 3) :
    B1NormGoal F₀ F₁ F₂ F₃ := by
  rw [hv2] at hF₂
  have hv_nz1 : ((v₁ : K) - (v₃ : K) + (1 : K)) ≠ 0 := by
    have heq : ((v₁ : K) - (v₃ : K) + (1 : K)) = (((v₁ - v₃ + (1 : ℤ)) : ℤ) : K) := by push_cast; ring
    rw [heq]; exact Int.cast_ne_zero.mpr (by omega)
  have hv_nz2 : ((v₁ : K) + (1 : K)) ≠ 0 := by
    have heq : ((v₁ : K) + (1 : K)) = (((v₁ + (1 : ℤ)) : ℤ) : K) := by push_cast; ring
    rw [heq]; exact Int.cast_ne_zero.mpr (by omega)
  let sP0 : Polynomial K := polyOfList [(19 : K), (36 : K)]
  let sP1 : Polynomial K := polyOfList [(((81 : K) * (v₁ : K)) + (81 : K)), (0 : K), (((76 : K) * (v₁ : K)) - ((76 : K) * (v₃ : K)) + (76 : K))]
  let sP2 : Polynomial K := polyOfList [(1 : K), (1 : K)]
  let sP3 : Polynomial K := polyOfList [(-2 : K), (1 : K)]
  let sP4 : Polynomial K := polyOfList [(-3 : K), (1 : K)]
  obtain ⟨s, hs, hs_all⟩ := exists_ne_zero_eval_ne_zero [sP0, sP1, sP2, sP3, sP4] (by
    intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl
    · exact poly_ne_zero_of_coeff 0 (by rw [polyOfList_coeff]; dsimp [listCoeff, List.getD]; exact (by norm_num : (19 : K) ≠ 0))
    · exact poly_ne_zero_of_coeff 0 (by rw [polyOfList_coeff]; dsimp [listCoeff, List.getD]; exact (by have h_fac : (((81 : K) * (v₁ : K)) + (81 : K)) = (81 : K) * ((v₁ : K) + (1 : K)) := (by ring); rw [h_fac]; exact mul_ne_zero ((by norm_num : (81 : K) ≠ 0)) hv_nz2 : (((81 : K) * (v₁ : K)) + (81 : K)) ≠ 0))
    · exact poly_ne_zero_of_coeff 0 (by rw [polyOfList_coeff]; dsimp [listCoeff, List.getD]; exact (by norm_num : (1 : K) ≠ 0))
    · exact poly_ne_zero_of_coeff 0 (by rw [polyOfList_coeff]; dsimp [listCoeff, List.getD]; exact (by norm_num : (-2 : K) ≠ 0))
    · exact poly_ne_zero_of_coeff 0 (by rw [polyOfList_coeff]; dsimp [listCoeff, List.getD]; exact (by norm_num : (-3 : K) ≠ 0))
  )
  have hs_nz1 : (((36 : K) * s) + (19 : K)) ≠ 0 := by
    have hev := hs_all sP0 (by simp)
    convert hev using 1; simp only [sP0, polyOfList, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_zero]; ring
  have hs_nz2 : (((76 : K) * (s * s) * (v₁ : K)) - ((76 : K) * (s * s) * (v₃ : K)) + ((76 : K) * (s * s)) + ((81 : K) * (v₁ : K)) + (81 : K)) ≠ 0 := by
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
  have hcM0 := cHA_Bp_mid_M0_cond v₁ v₂ v₃ hc1 hc2 hs hv1 hv2 hcmp hv_nz1 hv_nz2 hs_nz1 hs_nz2 hs_nz3 hs_nz4 hs_nz5
  have hM0 := mkB1CurveBlockA_xtK hF₀ hF₁ hF₂ hF₃ 5 (by b1_om) (-v₂) (-v₂ + v₃ - 1) 1 (by b1_om) 0 1
    (C_k := (((1 : K)) / (c₂))) (D_k := ((c₁) / (c₂))) (div_ne_zero ((by norm_num : (1 : K) ≠ 0)) (hc2)) (div_ne_zero (hc1) (hc2)) (.XL) (.XE (.TE 0)) hcM0.1 hcM0.2.1
    (-v₃) 0 _ _ (by b1_om) (by b1_om) hcM0.2.2.1 hcM0.2.2.2
  have hcM1 := cHA_Bp_mid_M1_cond v₁ v₂ v₃ hc1 hc2 hs hv1 hv2 hcmp hv_nz1 hv_nz2 hs_nz1 hs_nz2 hs_nz3 hs_nz4 hs_nz5
  have hM1 := mkB1CurveBlockA_xtK hF₀ hF₁ hF₂ hF₃ 5 (by b1_om) (-v₂) (-v₂ + v₃ - 1) 1 (by b1_om) 0 1
    (C_k := (((2 : K)) / (c₂))) (D_k := ((c₁) / (c₂))) (div_ne_zero ((by norm_num : (2 : K) ≠ 0)) (hc2)) (div_ne_zero (hc1) (hc2)) (.XL) (.XE (.TE 0)) hcM1.1 hcM1.2.1
    (-v₃) 0 _ _ (by b1_om) (by b1_om) hcM1.2.2.1 hcM1.2.2.2
  have hcM2 := cHA_Bp_mid_M2_cond v₁ v₂ v₃ hc1 hc2 hs hv1 hv2 hcmp hv_nz1 hv_nz2 hs_nz1 hs_nz2 hs_nz3 hs_nz4 hs_nz5
  have hM2 := mkB1CurveBlockA_xtK hF₀ hF₁ hF₂ hF₃ 5 (by b1_om) (-v₂) (-v₂ + v₃ - 1) 1 (by b1_om) 0 1
    (C_k := (((1 : K)) / (c₂))) (D_k := ((((2 : K) * c₁)) / (c₂))) (div_ne_zero ((by norm_num : (1 : K) ≠ 0)) (hc2)) (div_ne_zero ((by have h_fac : ((2 : K) * c₁) = (2 : K) * c₁ := (by ring); rw [h_fac]; exact mul_ne_zero ((by norm_num : (2 : K) ≠ 0)) hc1 : ((2 : K) * c₁) ≠ 0)) (hc2)) (.XL) (.XE (.TE 0)) hcM2.1 hcM2.2.1
    (-v₃) 0 _ _ (by b1_om) (by b1_om) hcM2.2.2.1 hcM2.2.2.2
  have hcM3 := cHA_Bp_mid_M3_cond v₁ v₂ v₃ hc1 hc2 hs hv1 hv2 hcmp hv_nz1 hv_nz2 hs_nz1 hs_nz2 hs_nz3 hs_nz4 hs_nz5
  have hM3 := mkB1CurveBlockA_xtK hF₀ hF₁ hF₂ hF₃ 5 (by b1_om) (-v₂) (-v₂ + v₃ - 1) 1 (by b1_om) 0 1
    (C_k := (((3 : K)) / (c₂))) (D_k := ((c₁) / (c₂))) (div_ne_zero ((by norm_num : (3 : K) ≠ 0)) (hc2)) (div_ne_zero (hc1) (hc2)) (.XL) (.XE (.TE 0)) hcM3.1 hcM3.2.1
    (-v₃) 0 _ _ (by b1_om) (by b1_om) hcM3.2.2.1 hcM3.2.2.2
  have hcM4 := cHA_Bp_mid_M4_cond v₁ v₂ v₃ hc1 hc2 hs hv1 hv2 hcmp hv_nz1 hv_nz2 hs_nz1 hs_nz2 hs_nz3 hs_nz4 hs_nz5
  have hM4 := mkB1CurveBlockA_xtK hF₀ hF₁ hF₂ hF₃ 5 (by b1_om) (-v₂) (-v₂ + v₃ - 1) 1 (by b1_om) 0 1
    (C_k := (((1 : K)) / (c₂))) (D_k := ((((3 : K) * c₁)) / (c₂))) (div_ne_zero ((by norm_num : (1 : K) ≠ 0)) (hc2)) (div_ne_zero ((by have h_fac : ((3 : K) * c₁) = (3 : K) * c₁ := (by ring); rw [h_fac]; exact mul_ne_zero ((by norm_num : (3 : K) ≠ 0)) hc1 : ((3 : K) * c₁) ≠ 0)) (hc2)) (.XL) (.XE (.TE 0)) hcM4.1 hcM4.2.1
    (-v₃) 0 _ _ (by b1_om) (by b1_om) hcM4.2.2.1 hcM4.2.2.2
  have hcM5 := cHA_Bp_mid_M5_cond v₁ v₂ v₃ hc1 hc2 hs hv1 hv2 hcmp hv_nz1 hv_nz2 hs_nz1 hs_nz2 hs_nz3 hs_nz4 hs_nz5
  have hM5 := mkB1CurveBlockA_xtK hF₀ hF₁ hF₂ hF₃ 5 (by b1_om) (-v₂) (-v₂ + v₃ - 1) 1 (by b1_om) 0 1
    (C_k := ((s) / (c₂))) (D_k := ((((3 : K) * c₁)) / (c₂))) (div_ne_zero (hs) (hc2)) (div_ne_zero ((by have h_fac : ((3 : K) * c₁) = (3 : K) * c₁ := (by ring); rw [h_fac]; exact mul_ne_zero ((by norm_num : (3 : K) ≠ 0)) hc1 : ((3 : K) * c₁) ≠ 0)) (hc2)) (.XL) (.XE (.TE 0)) hcM5.1 hcM5.2.1
    (-v₃) 0 _ _ (by b1_om) (by b1_om) hcM5.2.2.1 hcM5.2.2.2
  have hL0 := b1_step_ord_xt_staged hF₀ hF₁ hF₂ hF₃ hM0.2.2 hM1.2.2 hM2.2.2 _ _ _ _ _ (cHA_Bp_mid_L0_cond v₁ v₂ v₃ hc1 hc2 hs hv1 hv2 hcmp hv_nz1 hv_nz2 hs_nz1 hs_nz2 hs_nz3 hs_nz4 hs_nz5)
  have hL1 := b1_step_ord_xt_staged hF₀ hF₁ hF₂ hF₃ hL0.2.1 hM3.2.2 hM4.2.2 _ _ _ _ _ (cHA_Bp_mid_L1_cond v₁ v₂ v₃ hc1 hc2 hs hv1 hv2 hcmp hv_nz1 hv_nz2 hs_nz1 hs_nz2 hs_nz3 hs_nz4 hs_nz5)
  have hL2 := b1_step_ord_xt_staged hF₀ hF₁ hF₂ hF₃ hL0.2.2.1 hL1.2.2.1 hM5.2.2 _ _ _ _ _ (cHA_Bp_mid_L2_cond v₁ v₂ v₃ hc1 hc2 hs hv1 hv2 hcmp hv_nz1 hv_nz2 hs_nz1 hs_nz2 hs_nz3 hs_nz4 hs_nz5)
  have hL3 := b1_step_ord_xt_staged hF₀ hF₁ hF₂ hF₃ hL0.2.2.2 hL1.2.2.2 hL2.2.2.2 _ _ _ _ _ (cHA_Bp_mid_L3_cond v₁ v₂ v₃ hc1 hc2 hs hv1 hv2 hcmp hv_nz1 hv_nz2 hs_nz1 hs_nz2 hs_nz3 hs_nz4 hs_nz5)
  have hR0 := b1_step_ord_xt_staged hF₀ hF₁ hF₂ hF₃ hM2.2.2 hM4.2.2 hM5.2.2 _ _ _ _ _ (cHA_Bp_mid_R0_cond v₁ v₂ v₃ hc1 hc2 hs hv1 hv2 hcmp hv_nz1 hv_nz2 hs_nz1 hs_nz2 hs_nz3 hs_nz4 hs_nz5)
  have hR1 := b1_step_ord_xt_staged hF₀ hF₁ hF₂ hF₃ hM1.2.2 hM3.2.2 hR0.2.2.2 _ _ _ _ _ (cHA_Bp_mid_R1_cond v₁ v₂ v₃ hc1 hc2 hs hv1 hv2 hcmp hv_nz1 hv_nz2 hs_nz1 hs_nz2 hs_nz3 hs_nz4 hs_nz5)
  have hR2 := b1_step_ord_xt_staged hF₀ hF₁ hF₂ hF₃ hM0.2.2 hR1.2.2.1 hR0.2.2.1 _ _ _ _ _ (cHA_Bp_mid_R2_cond v₁ v₂ v₃ hc1 hc2 hs hv1 hv2 hcmp hv_nz1 hv_nz2 hs_nz1 hs_nz2 hs_nz3 hs_nz4 hs_nz5)
  have hR3 := b1_step_ord_xt_staged hF₀ hF₁ hF₂ hF₃ hR2.2.1 hR1.2.1 hR0.2.1 _ _ _ _ _ (cHA_Bp_mid_R3_cond v₁ v₂ v₃ hc1 hc2 hs hv1 hv2 hcmp hv_nz1 hv_nz2 hs_nz1 hs_nz2 hs_nz3 hs_nz4 hs_nz5)
  refine finish_xt_chamber ⟨hM0.1, hM0.2.1⟩ ⟨hM1.1, hM1.2.1⟩ ⟨hM2.1, hM2.2.1⟩
    ⟨hM3.1, hM3.2.1⟩ ⟨hM4.1, hM4.2.1⟩ ⟨hM5.1, hM5.2.1⟩
    hL0.1 hL1.1 hL2.1 hL3.1 hR0.1 hR1.1 hR2.1 hR3.1 1 1 0 ?_
  simp only [leftPath, rightPath, step₁₂₃, step₁₂₄, step₁₃₄, step₂₃₄, onTriple, readTriple,
    Function.update_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Fin.isValue, Fin.reduceEq, ↓reduceIte]
  exact pgl2_of_ord_neK hL2.2.1 hR3.2.2.1 1 0 (by dsimp; omega)

set_option linter.unusedVariables false in
private theorem cHA_Bp_eq2_M0_cond {K : Type u} [Field K] [CharZero K]
    (v₁ v₂ v₃ : ℤ) {c₁ c₂ s : K}
    (hc1 : c₁ ≠ 0) (hc2 : c₂ ≠ 0) (hs : s ≠ 0)
    (hv1 : v₁ ≤ -2)
    (hv2 : v₂ = -v₁ - 2)
    (hv3 : v₃ = 3 * v₁ + 3)
    (hv_nz1 : ((v₁ : K) + (1 : K)) ≠ 0)
    (hs_nz1 : (((152 : K) * (s * s)) - (81 : K)) ≠ 0)
    (hs_nz2 : (((36 : K) * s) + (19 : K)) ≠ 0)
    (hs_nz3 : (s + (1 : K)) ≠ 0)
    (hs_nz4 : (s - (2 : K)) ≠ 0)
    (hs_nz5 : (s - (3 : K)) ≠ 0) :
    XTCondQ (.XL) (-v₂ + v₃ - 1) ((v₁) * 1 + (-v₂)) ⟨5, 1, [((c₁) / (c₂))]⟩ ⟨5, 0, [(c₁) * ((((1 : K)) / (c₂)))]⟩ ∧
    XTCondQ (.XE (.TE 0)) (match (.XL : XTMode) with | .XL => (-v₂ + v₃ - 1) | .XR => (v₁) * 1 + (-v₂) | .XE _ => (-v₂ + v₃ - 1)) ((-v₁ - 2) * 1 + (-v₂) + (-v₂ + v₃ - 1))
      (xtAddJ (.XL) ⟨5, 1, [((c₁) / (c₂))]⟩ ⟨5, 0, [(c₁) * ((((1 : K)) / (c₂)))]⟩) ⟨5, 0 + 1, [c₂ * ((((1 : K)) / (c₂))) * (((c₁) / (c₂)))]⟩ ∧
    JPDivOK (jpNeg (xtAddJ (.XE (.TE 0)) (xtAddJ (.XL) ⟨5, 1, [((c₁) / (c₂))]⟩ ⟨5, 0, [(c₁) * ((((1 : K)) / (c₂)))]⟩) ⟨5, 0 + 1, [c₂ * ((((1 : K)) / (c₂))) * (((c₁) / (c₂)))]⟩)) ⟨5, 1, [((c₁) / (c₂))]⟩ ⟨3, 0, [(-(2 : K))]⟩ ∧
    JPDivOK (jpMul ⟨3, 0, [(-(2 : K))]⟩ ⟨5, 1, [((c₁) / (c₂))]⟩) ⟨5, 0, [(((1 : K)) / (c₂))]⟩ ⟨2, 1, [(-(2 : K) * c₁)]⟩ := by
  try generalize h__d2 : (((152 : K) * (s * s)) - (81 : K)) = d__2 at *
  try generalize h__d3 : (((36 : K) * s) + (19 : K)) = d__3 at *
  try generalize h__d1 : ((v₁ : K) + (1 : K)) = d__1 at *
  try generalize h__d4 : (s + (1 : K)) = d__4 at *
  try generalize h__d5 : (s - (2 : K)) = d__5 at *
  try generalize h__d6 : (s - (3 : K)) = d__6 at *
  refine ⟨(by b1_om), ⟨by b1_om, by b1_om, by b1_om, by b1_zto, by b1_nz_goal (div_ne_zero (mul_ne_zero ((by norm_num : (2 : K) ≠ 0)) hc1) (hc2))⟩,
    ⟨by b1_om, by b1_nz_goal (div_ne_zero (hc1) (hc2)), by b1_om, by b1_om, by b1_eq⟩,
    ⟨by b1_om, by b1_nz_goal (div_ne_zero ((by norm_num : (1 : K) ≠ 0)) (hc2)), by b1_om, by b1_om, by b1_eq⟩⟩

set_option linter.unusedVariables false in
private theorem cHA_Bp_eq2_M1_cond {K : Type u} [Field K] [CharZero K]
    (v₁ v₂ v₃ : ℤ) {c₁ c₂ s : K}
    (hc1 : c₁ ≠ 0) (hc2 : c₂ ≠ 0) (hs : s ≠ 0)
    (hv1 : v₁ ≤ -2)
    (hv2 : v₂ = -v₁ - 2)
    (hv3 : v₃ = 3 * v₁ + 3)
    (hv_nz1 : ((v₁ : K) + (1 : K)) ≠ 0)
    (hs_nz1 : (((152 : K) * (s * s)) - (81 : K)) ≠ 0)
    (hs_nz2 : (((36 : K) * s) + (19 : K)) ≠ 0)
    (hs_nz3 : (s + (1 : K)) ≠ 0)
    (hs_nz4 : (s - (2 : K)) ≠ 0)
    (hs_nz5 : (s - (3 : K)) ≠ 0) :
    XTCondQ (.XL) (-v₂ + v₃ - 1) ((v₁) * 1 + (-v₂)) ⟨5, 1, [((c₁) / (c₂))]⟩ ⟨5, 0, [(c₁) * ((((2 : K)) / (c₂)))]⟩ ∧
    XTCondQ (.XE (.TE 0)) (match (.XL : XTMode) with | .XL => (-v₂ + v₃ - 1) | .XR => (v₁) * 1 + (-v₂) | .XE _ => (-v₂ + v₃ - 1)) ((-v₁ - 2) * 1 + (-v₂) + (-v₂ + v₃ - 1))
      (xtAddJ (.XL) ⟨5, 1, [((c₁) / (c₂))]⟩ ⟨5, 0, [(c₁) * ((((2 : K)) / (c₂)))]⟩) ⟨5, 0 + 1, [c₂ * ((((2 : K)) / (c₂))) * (((c₁) / (c₂)))]⟩ ∧
    JPDivOK (jpNeg (xtAddJ (.XE (.TE 0)) (xtAddJ (.XL) ⟨5, 1, [((c₁) / (c₂))]⟩ ⟨5, 0, [(c₁) * ((((2 : K)) / (c₂)))]⟩) ⟨5, 0 + 1, [c₂ * ((((2 : K)) / (c₂))) * (((c₁) / (c₂)))]⟩)) ⟨5, 1, [((c₁) / (c₂))]⟩ ⟨5, 0, [(-(3 : K))]⟩ ∧
    JPDivOK (jpMul ⟨5, 0, [(-(3 : K))]⟩ ⟨5, 1, [((c₁) / (c₂))]⟩) ⟨5, 0, [(((2 : K)) / (c₂))]⟩ ⟨5, 1, [(((-(3 : K) * c₁)) / ((2 : K)))]⟩ := by
  try generalize h__d2 : (((152 : K) * (s * s)) - (81 : K)) = d__2 at *
  try generalize h__d3 : (((36 : K) * s) + (19 : K)) = d__3 at *
  try generalize h__d1 : ((v₁ : K) + (1 : K)) = d__1 at *
  try generalize h__d4 : (s + (1 : K)) = d__4 at *
  try generalize h__d5 : (s - (2 : K)) = d__5 at *
  try generalize h__d6 : (s - (3 : K)) = d__6 at *
  refine ⟨(by b1_om), ⟨by b1_om, by b1_om, by b1_om, by b1_zto, by b1_nz_goal (div_ne_zero (mul_ne_zero ((by norm_num : (3 : K) ≠ 0)) hc1) (hc2))⟩,
    ⟨by b1_om, by b1_nz_goal (div_ne_zero (hc1) (hc2)), by b1_om, by b1_om, by b1_eq⟩,
    ⟨by b1_om, by b1_nz_goal (div_ne_zero ((by norm_num : (2 : K) ≠ 0)) (hc2)), by b1_om, by b1_om, by b1_eq⟩⟩

set_option linter.unusedVariables false in
private theorem cHA_Bp_eq2_M2_cond {K : Type u} [Field K] [CharZero K]
    (v₁ v₂ v₃ : ℤ) {c₁ c₂ s : K}
    (hc1 : c₁ ≠ 0) (hc2 : c₂ ≠ 0) (hs : s ≠ 0)
    (hv1 : v₁ ≤ -2)
    (hv2 : v₂ = -v₁ - 2)
    (hv3 : v₃ = 3 * v₁ + 3)
    (hv_nz1 : ((v₁ : K) + (1 : K)) ≠ 0)
    (hs_nz1 : (((152 : K) * (s * s)) - (81 : K)) ≠ 0)
    (hs_nz2 : (((36 : K) * s) + (19 : K)) ≠ 0)
    (hs_nz3 : (s + (1 : K)) ≠ 0)
    (hs_nz4 : (s - (2 : K)) ≠ 0)
    (hs_nz5 : (s - (3 : K)) ≠ 0) :
    XTCondQ (.XL) (-v₂ + v₃ - 1) ((v₁) * 1 + (-v₂)) ⟨5, 1, [((((2 : K) * c₁)) / (c₂))]⟩ ⟨5, 0, [(c₁) * ((((1 : K)) / (c₂)))]⟩ ∧
    XTCondQ (.XE (.TE 0)) (match (.XL : XTMode) with | .XL => (-v₂ + v₃ - 1) | .XR => (v₁) * 1 + (-v₂) | .XE _ => (-v₂ + v₃ - 1)) ((-v₁ - 2) * 1 + (-v₂) + (-v₂ + v₃ - 1))
      (xtAddJ (.XL) ⟨5, 1, [((((2 : K) * c₁)) / (c₂))]⟩ ⟨5, 0, [(c₁) * ((((1 : K)) / (c₂)))]⟩) ⟨5, 0 + 1, [c₂ * ((((1 : K)) / (c₂))) * (((((2 : K) * c₁)) / (c₂)))]⟩ ∧
    JPDivOK (jpNeg (xtAddJ (.XE (.TE 0)) (xtAddJ (.XL) ⟨5, 1, [((((2 : K) * c₁)) / (c₂))]⟩ ⟨5, 0, [(c₁) * ((((1 : K)) / (c₂)))]⟩) ⟨5, 0 + 1, [c₂ * ((((1 : K)) / (c₂))) * (((((2 : K) * c₁)) / (c₂)))]⟩)) ⟨5, 1, [((((2 : K) * c₁)) / (c₂))]⟩ ⟨5, 0, [(-(2 : K))]⟩ ∧
    JPDivOK (jpMul ⟨5, 0, [(-(2 : K))]⟩ ⟨5, 1, [((((2 : K) * c₁)) / (c₂))]⟩) ⟨5, 0, [(((1 : K)) / (c₂))]⟩ ⟨5, 1, [(-(4 : K) * c₁)]⟩ := by
  try generalize h__d2 : (((152 : K) * (s * s)) - (81 : K)) = d__2 at *
  try generalize h__d3 : (((36 : K) * s) + (19 : K)) = d__3 at *
  try generalize h__d1 : ((v₁ : K) + (1 : K)) = d__1 at *
  try generalize h__d4 : (s + (1 : K)) = d__4 at *
  try generalize h__d5 : (s - (2 : K)) = d__5 at *
  try generalize h__d6 : (s - (3 : K)) = d__6 at *
  refine ⟨(by b1_om), ⟨by b1_om, by b1_om, by b1_om, by b1_zto, by b1_nz_goal (div_ne_zero (mul_ne_zero ((by norm_num : (4 : K) ≠ 0)) hc1) (hc2))⟩,
    ⟨by b1_om, by b1_nz_goal (div_ne_zero ((by have h_fac : ((2 : K) * c₁) = (2 : K) * c₁ := (by ring); rw [h_fac]; exact mul_ne_zero ((by norm_num : (2 : K) ≠ 0)) hc1 : ((2 : K) * c₁) ≠ 0)) (hc2)), by b1_om, by b1_om, by b1_eq⟩,
    ⟨by b1_om, by b1_nz_goal (div_ne_zero ((by norm_num : (1 : K) ≠ 0)) (hc2)), by b1_om, by b1_om, by b1_eq⟩⟩

set_option linter.unusedVariables false in
private theorem cHA_Bp_eq2_M3_cond {K : Type u} [Field K] [CharZero K]
    (v₁ v₂ v₃ : ℤ) {c₁ c₂ s : K}
    (hc1 : c₁ ≠ 0) (hc2 : c₂ ≠ 0) (hs : s ≠ 0)
    (hv1 : v₁ ≤ -2)
    (hv2 : v₂ = -v₁ - 2)
    (hv3 : v₃ = 3 * v₁ + 3)
    (hv_nz1 : ((v₁ : K) + (1 : K)) ≠ 0)
    (hs_nz1 : (((152 : K) * (s * s)) - (81 : K)) ≠ 0)
    (hs_nz2 : (((36 : K) * s) + (19 : K)) ≠ 0)
    (hs_nz3 : (s + (1 : K)) ≠ 0)
    (hs_nz4 : (s - (2 : K)) ≠ 0)
    (hs_nz5 : (s - (3 : K)) ≠ 0) :
    XTCondQ (.XL) (-v₂ + v₃ - 1) ((v₁) * 1 + (-v₂)) ⟨5, 1, [((c₁) / (c₂))]⟩ ⟨5, 0, [(c₁) * ((((3 : K)) / (c₂)))]⟩ ∧
    XTCondQ (.XE (.TE 0)) (match (.XL : XTMode) with | .XL => (-v₂ + v₃ - 1) | .XR => (v₁) * 1 + (-v₂) | .XE _ => (-v₂ + v₃ - 1)) ((-v₁ - 2) * 1 + (-v₂) + (-v₂ + v₃ - 1))
      (xtAddJ (.XL) ⟨5, 1, [((c₁) / (c₂))]⟩ ⟨5, 0, [(c₁) * ((((3 : K)) / (c₂)))]⟩) ⟨5, 0 + 1, [c₂ * ((((3 : K)) / (c₂))) * (((c₁) / (c₂)))]⟩ ∧
    JPDivOK (jpNeg (xtAddJ (.XE (.TE 0)) (xtAddJ (.XL) ⟨5, 1, [((c₁) / (c₂))]⟩ ⟨5, 0, [(c₁) * ((((3 : K)) / (c₂)))]⟩) ⟨5, 0 + 1, [c₂ * ((((3 : K)) / (c₂))) * (((c₁) / (c₂)))]⟩)) ⟨5, 1, [((c₁) / (c₂))]⟩ ⟨5, 0, [(-(4 : K))]⟩ ∧
    JPDivOK (jpMul ⟨5, 0, [(-(4 : K))]⟩ ⟨5, 1, [((c₁) / (c₂))]⟩) ⟨5, 0, [(((3 : K)) / (c₂))]⟩ ⟨5, 1, [(((-(4 : K) * c₁)) / ((3 : K)))]⟩ := by
  try generalize h__d2 : (((152 : K) * (s * s)) - (81 : K)) = d__2 at *
  try generalize h__d3 : (((36 : K) * s) + (19 : K)) = d__3 at *
  try generalize h__d1 : ((v₁ : K) + (1 : K)) = d__1 at *
  try generalize h__d4 : (s + (1 : K)) = d__4 at *
  try generalize h__d5 : (s - (2 : K)) = d__5 at *
  try generalize h__d6 : (s - (3 : K)) = d__6 at *
  refine ⟨(by b1_om), ⟨by b1_om, by b1_om, by b1_om, by b1_zto, by b1_nz_goal (div_ne_zero (mul_ne_zero ((by norm_num : (4 : K) ≠ 0)) hc1) (hc2))⟩,
    ⟨by b1_om, by b1_nz_goal (div_ne_zero (hc1) (hc2)), by b1_om, by b1_om, by b1_eq⟩,
    ⟨by b1_om, by b1_nz_goal (div_ne_zero ((by norm_num : (3 : K) ≠ 0)) (hc2)), by b1_om, by b1_om, by b1_eq⟩⟩

set_option linter.unusedVariables false in
private theorem cHA_Bp_eq2_M4_cond {K : Type u} [Field K] [CharZero K]
    (v₁ v₂ v₃ : ℤ) {c₁ c₂ s : K}
    (hc1 : c₁ ≠ 0) (hc2 : c₂ ≠ 0) (hs : s ≠ 0)
    (hv1 : v₁ ≤ -2)
    (hv2 : v₂ = -v₁ - 2)
    (hv3 : v₃ = 3 * v₁ + 3)
    (hv_nz1 : ((v₁ : K) + (1 : K)) ≠ 0)
    (hs_nz1 : (((152 : K) * (s * s)) - (81 : K)) ≠ 0)
    (hs_nz2 : (((36 : K) * s) + (19 : K)) ≠ 0)
    (hs_nz3 : (s + (1 : K)) ≠ 0)
    (hs_nz4 : (s - (2 : K)) ≠ 0)
    (hs_nz5 : (s - (3 : K)) ≠ 0) :
    XTCondQ (.XL) (-v₂ + v₃ - 1) ((v₁) * 1 + (-v₂)) ⟨5, 1, [((((3 : K) * c₁)) / (c₂))]⟩ ⟨5, 0, [(c₁) * ((((1 : K)) / (c₂)))]⟩ ∧
    XTCondQ (.XE (.TE 0)) (match (.XL : XTMode) with | .XL => (-v₂ + v₃ - 1) | .XR => (v₁) * 1 + (-v₂) | .XE _ => (-v₂ + v₃ - 1)) ((-v₁ - 2) * 1 + (-v₂) + (-v₂ + v₃ - 1))
      (xtAddJ (.XL) ⟨5, 1, [((((3 : K) * c₁)) / (c₂))]⟩ ⟨5, 0, [(c₁) * ((((1 : K)) / (c₂)))]⟩) ⟨5, 0 + 1, [c₂ * ((((1 : K)) / (c₂))) * (((((3 : K) * c₁)) / (c₂)))]⟩ ∧
    JPDivOK (jpNeg (xtAddJ (.XE (.TE 0)) (xtAddJ (.XL) ⟨5, 1, [((((3 : K) * c₁)) / (c₂))]⟩ ⟨5, 0, [(c₁) * ((((1 : K)) / (c₂)))]⟩) ⟨5, 0 + 1, [c₂ * ((((1 : K)) / (c₂))) * (((((3 : K) * c₁)) / (c₂)))]⟩)) ⟨5, 1, [((((3 : K) * c₁)) / (c₂))]⟩ ⟨5, 0, [(-(2 : K))]⟩ ∧
    JPDivOK (jpMul ⟨5, 0, [(-(2 : K))]⟩ ⟨5, 1, [((((3 : K) * c₁)) / (c₂))]⟩) ⟨5, 0, [(((1 : K)) / (c₂))]⟩ ⟨5, 1, [(-(6 : K) * c₁)]⟩ := by
  try generalize h__d2 : (((152 : K) * (s * s)) - (81 : K)) = d__2 at *
  try generalize h__d3 : (((36 : K) * s) + (19 : K)) = d__3 at *
  try generalize h__d1 : ((v₁ : K) + (1 : K)) = d__1 at *
  try generalize h__d4 : (s + (1 : K)) = d__4 at *
  try generalize h__d5 : (s - (2 : K)) = d__5 at *
  try generalize h__d6 : (s - (3 : K)) = d__6 at *
  refine ⟨(by b1_om), ⟨by b1_om, by b1_om, by b1_om, by b1_zto, by b1_nz_goal (div_ne_zero (mul_ne_zero ((by norm_num : (6 : K) ≠ 0)) hc1) (hc2))⟩,
    ⟨by b1_om, by b1_nz_goal (div_ne_zero ((by have h_fac : ((3 : K) * c₁) = (3 : K) * c₁ := (by ring); rw [h_fac]; exact mul_ne_zero ((by norm_num : (3 : K) ≠ 0)) hc1 : ((3 : K) * c₁) ≠ 0)) (hc2)), by b1_om, by b1_om, by b1_eq⟩,
    ⟨by b1_om, by b1_nz_goal (div_ne_zero ((by norm_num : (1 : K) ≠ 0)) (hc2)), by b1_om, by b1_om, by b1_eq⟩⟩

set_option linter.unusedVariables false in
private theorem cHA_Bp_eq2_M5_cond {K : Type u} [Field K] [CharZero K]
    (v₁ v₂ v₃ : ℤ) {c₁ c₂ s : K}
    (hc1 : c₁ ≠ 0) (hc2 : c₂ ≠ 0) (hs : s ≠ 0)
    (hv1 : v₁ ≤ -2)
    (hv2 : v₂ = -v₁ - 2)
    (hv3 : v₃ = 3 * v₁ + 3)
    (hv_nz1 : ((v₁ : K) + (1 : K)) ≠ 0)
    (hs_nz1 : (((152 : K) * (s * s)) - (81 : K)) ≠ 0)
    (hs_nz2 : (((36 : K) * s) + (19 : K)) ≠ 0)
    (hs_nz3 : (s + (1 : K)) ≠ 0)
    (hs_nz4 : (s - (2 : K)) ≠ 0)
    (hs_nz5 : (s - (3 : K)) ≠ 0) :
    XTCondQ (.XL) (-v₂ + v₃ - 1) ((v₁) * 1 + (-v₂)) ⟨5, 1, [((((3 : K) * c₁)) / (c₂))]⟩ ⟨5, 0, [(c₁) * (((s) / (c₂)))]⟩ ∧
    XTCondQ (.XE (.TE 0)) (match (.XL : XTMode) with | .XL => (-v₂ + v₃ - 1) | .XR => (v₁) * 1 + (-v₂) | .XE _ => (-v₂ + v₃ - 1)) ((-v₁ - 2) * 1 + (-v₂) + (-v₂ + v₃ - 1))
      (xtAddJ (.XL) ⟨5, 1, [((((3 : K) * c₁)) / (c₂))]⟩ ⟨5, 0, [(c₁) * (((s) / (c₂)))]⟩) ⟨5, 0 + 1, [c₂ * (((s) / (c₂))) * (((((3 : K) * c₁)) / (c₂)))]⟩ ∧
    JPDivOK (jpNeg (xtAddJ (.XE (.TE 0)) (xtAddJ (.XL) ⟨5, 1, [((((3 : K) * c₁)) / (c₂))]⟩ ⟨5, 0, [(c₁) * (((s) / (c₂)))]⟩) ⟨5, 0 + 1, [c₂ * (((s) / (c₂))) * (((((3 : K) * c₁)) / (c₂)))]⟩)) ⟨5, 1, [((((3 : K) * c₁)) / (c₂))]⟩ ⟨5, 0, [(-s - (1 : K))]⟩ ∧
    JPDivOK (jpMul ⟨5, 0, [(-s - (1 : K))]⟩ ⟨5, 1, [((((3 : K) * c₁)) / (c₂))]⟩) ⟨5, 0, [((s) / (c₂))]⟩ ⟨5, 1, [(((-(3 : K) * c₁ * s - (3 : K) * c₁)) / (s))]⟩ := by
  try generalize h__d2 : (((152 : K) * (s * s)) - (81 : K)) = d__2 at *
  try generalize h__d3 : (((36 : K) * s) + (19 : K)) = d__3 at *
  try generalize h__d1 : ((v₁ : K) + (1 : K)) = d__1 at *
  try generalize h__d4 : (s + (1 : K)) = d__4 at *
  try generalize h__d5 : (s - (2 : K)) = d__5 at *
  try generalize h__d6 : (s - (3 : K)) = d__6 at *
  refine ⟨(by b1_om), ⟨by b1_om, by b1_om, by b1_om, by b1_zto, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (3 : K) ≠ 0)) hc1) hs_nz3) (hc2))⟩,
    ⟨by b1_om, by b1_nz_goal (div_ne_zero ((by have h_fac : ((3 : K) * c₁) = (3 : K) * c₁ := (by ring); rw [h_fac]; exact mul_ne_zero ((by norm_num : (3 : K) ≠ 0)) hc1 : ((3 : K) * c₁) ≠ 0)) (hc2)), by b1_om, by b1_om, by b1_eq⟩,
    ⟨by b1_om, by b1_nz_goal (div_ne_zero (hs) (hc2)), by b1_om, by b1_om, by b1_eq⟩⟩

set_option linter.unusedVariables false in
set_option maxHeartbeats 2400000 in
private theorem cHA_Bp_eq2_L0_cond {K : Type u} [Field K] [CharZero K]
    (v₁ v₂ v₃ : ℤ) {c₁ c₂ s : K}
    (hc1 : c₁ ≠ 0) (hc2 : c₂ ≠ 0) (hs : s ≠ 0)
    (hv1 : v₁ ≤ -2)
    (hv2 : v₂ = -v₁ - 2)
    (hv3 : v₃ = 3 * v₁ + 3)
    (hv_nz1 : ((v₁ : K) + (1 : K)) ≠ 0)
    (hs_nz1 : (((152 : K) * (s * s)) - (81 : K)) ≠ 0)
    (hs_nz2 : (((36 : K) * s) + (19 : K)) ≠ 0)
    (hs_nz3 : (s + (1 : K)) ≠ 0)
    (hs_nz4 : (s - (2 : K)) ≠ 0)
    (hs_nz5 : (s - (3 : K)) ≠ 0) :
    B1StepStgCond ⟨.XE (.TL), .XR, .XE (.TL), .XL, .XL, .XE (.TR), .XL, .XE (.TE 0), .XR, .XL, .XL, .XL, .XE (.TE 0), .XL, .XL, .XL⟩ (v₁) (-v₁ - 2) (3 * v₁ + 3) (c₁) c₂
      ⟨(-v₃), 0, (-v₂), (-v₂ + v₃ - 1)⟩ ⟨(-v₃), 0, (-v₂), (-v₂ + v₃ - 1)⟩ ⟨(-v₃), 0, (-v₂), (-v₂ + v₃ - 1)⟩
      ⟨⟨3, 0, [(-(2 : K))]⟩, ⟨2, 1, [(-(2 : K) * c₁)]⟩, ⟨5, 0, [(((1 : K)) / (c₂))]⟩, ⟨5, 1, [((c₁) / (c₂))]⟩⟩
      ⟨⟨5, 0, [(-(3 : K))]⟩, ⟨5, 1, [(((-(3 : K) * c₁)) / ((2 : K)))]⟩, ⟨5, 0, [(((2 : K)) / (c₂))]⟩, ⟨5, 1, [((c₁) / (c₂))]⟩⟩
      ⟨⟨5, 0, [(-(2 : K))]⟩, ⟨5, 1, [(-(4 : K) * c₁)]⟩, ⟨5, 0, [(((1 : K)) / (c₂))]⟩, ⟨5, 1, [((((2 : K) * c₁)) / (c₂))]⟩⟩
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
       ⟨2, 0, [c₂, ((8 : K) * (v₁ : K) * c₁ * c₂ + (16 : K) * c₁ * c₂)]⟩,
       ⟨2, 0, [(1 : K), (-(24 : K) * (v₁ : K) * c₁ - (24 : K) * c₁)]⟩,
       ⟨2, 0, [c₁, ((8 : K) * (v₁ : K) * c₁ * c₁)]⟩,
       ⟨2, 0, [c₂, (-(8 : K) * (v₁ : K) * c₁ * c₂ - (16 : K) * c₁ * c₂)]⟩,
       ⟨1, 0, [(1 : K)]⟩,
       ⟨1, 0, [c₁]⟩,
       ⟨2, 0, [c₂, ((8 : K) * (v₁ : K) * c₁ * c₂ + (16 : K) * c₁ * c₂)]⟩,
       ⟨2, 0, [(1 : K), (-(24 : K) * (v₁ : K) * c₁ - (24 : K) * c₁)]⟩,
       ⟨2, 0, [(((-(2 : K) * c₁)) / (c₂)), ((((16 : K) * (v₁ : K) * c₁ * c₁ + (16 : K) * c₁ * c₁)) / (c₂))]⟩,
       ⟨2, 0, [(4 : K), (-(160 : K) * (v₁ : K) * c₁ - (160 : K) * c₁)]⟩,
       ⟨2, 1, [((((8 : K) * c₁)) / (c₂)), (((-(320 : K) * (v₁ : K) * c₁ * c₁ - (320 : K) * c₁ * c₁)) / (c₂))]⟩,
       ⟨2, 1, [(((-(8 : K) * c₁ * c₁)) / (c₂ * c₂)), (((-(64 : K) * (v₁ : K) * c₁ * c₁ * c₁)) / (c₂ * c₂))]⟩,
       ⟨2, 1, [(((-(8 : K) * c₁)) / (c₂)), ((((64 : K) * (v₁ : K) * c₁ * c₁ + (128 : K) * c₁ * c₁)) / (c₂))]⟩,
       ⟨2, 2, [((((2 : K) * c₁ * c₁)) / (c₂ * c₂)), (((-(48 : K) * (v₁ : K) * c₁ * c₁ * c₁ - (48 : K) * c₁ * c₁ * c₁)) / (c₂ * c₂))]⟩,
       ⟨2, 3, [((((2 : K) * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂)), ((((16 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ + (16 : K) * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂))]⟩,
       ⟨1, 2, [((((2 : K) * c₁ * c₁)) / (c₂ * c₂))]⟩,
       ⟨2, 4, [((((16 : K) * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂ * c₂)), (((-(128 : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨2, 4, [((((32 : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂ * c₂ * c₂)), (((-(512 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (768 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨2, 4, [((((160 : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂ * c₂ * c₂)), (((-(7424 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (8704 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨2, 5, [(((-(32 : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂ * c₂ * c₂)), ((((256 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨2, 4, [((((32 : K) * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂ * c₂)), (((-(1024 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (1280 : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨2, 4, [((((32 : K) * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂ * c₂)), (((-(1024 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (1280 : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨2, 0, [(-(5 : K)), ((152 : K) * (v₁ : K) * c₁ + (152 : K) * c₁)]⟩,
       ⟨2, 1, [(1 : K), ((16 : K) * (v₁ : K) * c₁ + (16 : K) * c₁)]⟩,
       ⟨2, 0, [(((-c₂)) / (c₁)), ((16 : K) * (v₁ : K) * c₂ + (16 : K) * c₂)]⟩,
       ⟨2, 0, [(((-(1 : K))) / ((5 : K))), (((-(152 : K) * (v₁ : K) * c₁ - (152 : K) * c₁)) / ((25 : K)))]⟩,
       ⟨2, -1, [(1 : K), (-(16 : K) * (v₁ : K) * c₁ - (16 : K) * c₁)]⟩,
       ⟨2, 0, [(((-c₁)) / (c₂)), (((-(16 : K) * (v₁ : K) * c₁ * c₁ - (16 : K) * c₁ * c₁)) / (c₂))]⟩,
       ⟨⟨2, 0, [(((-(6 : K))) / ((5 : K))), (((-(912 : K) * (v₁ : K) * c₁ - (912 : K) * c₁)) / ((25 : K)))]⟩, ⟨2, 0, [((6 : K) * c₁), (-(96 : K) * (v₁ : K) * c₁ * c₁ - (96 : K) * c₁ * c₁)]⟩, ⟨2, 0, [(((2 : K)) / ((5 : K) * c₂)), ((((304 : K) * (v₁ : K) * c₁ + (224 : K) * c₁)) / ((25 : K) * c₂))]⟩, ⟨2, 0, [(((-(2 : K) * c₁)) / (c₂)), ((((32 : K) * (v₁ : K) * c₁ * c₁ + (32 : K) * c₁ * c₁)) / (c₂))]⟩⟩,
       ⟨⟨2, 0, [(-(5 : K)), ((152 : K) * (v₁ : K) * c₁ + (152 : K) * c₁)]⟩, ⟨2, -1, [(((-(5 : K) * c₂)) / ((8 : K))), ((9 : K) * (v₁ : K) * c₁ * c₂ + (4 : K) * c₁ * c₂)]⟩, ⟨2, 1, [(((-(8 : K) * c₁)) / (c₂ * c₂))]⟩, ⟨2, 0, [(((-c₁)) / (c₂)), (((-(16 : K) * (v₁ : K) * c₁ * c₁ - (16 : K) * c₁ * c₁)) / (c₂))]⟩⟩,
       ⟨⟨1, 1, [(1 : K)]⟩, ⟨1, 2, [((2 : K) * c₁)]⟩, ⟨1, 1, [(((-(1 : K))) / (c₂))]⟩, ⟨1, 2, [(((-(2 : K) * c₁)) / (c₂))]⟩⟩⟩ := by
  dsimp (config := { zeta := true, beta := true, iota := true, proj := true }) only [B1StepStgCond]
  try generalize h__d2 : (((152 : K) * (s * s)) - (81 : K)) = d__2 at *
  try generalize h__d3 : (((36 : K) * s) + (19 : K)) = d__3 at *
  try generalize h__d1 : ((v₁ : K) + (1 : K)) = d__1 at *
  try generalize h__d4 : (s + (1 : K)) = d__4 at *
  try generalize h__d5 : (s - (2 : K)) = d__5 at *
  try generalize h__d6 : (s - (3 : K)) = d__6 at *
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
private theorem cHA_Bp_eq2_L1_cond {K : Type u} [Field K] [CharZero K]
    (v₁ v₂ v₃ : ℤ) {c₁ c₂ s : K}
    (hc1 : c₁ ≠ 0) (hc2 : c₂ ≠ 0) (hs : s ≠ 0)
    (hv1 : v₁ ≤ -2)
    (hv2 : v₂ = -v₁ - 2)
    (hv3 : v₃ = 3 * v₁ + 3)
    (hv_nz1 : ((v₁ : K) + (1 : K)) ≠ 0)
    (hs_nz1 : (((152 : K) * (s * s)) - (81 : K)) ≠ 0)
    (hs_nz2 : (((36 : K) * s) + (19 : K)) ≠ 0)
    (hs_nz3 : (s + (1 : K)) ≠ 0)
    (hs_nz4 : (s - (2 : K)) ≠ 0)
    (hs_nz5 : (s - (3 : K)) ≠ 0) :
    B1StepStgCond ⟨.XE (.TL), .XR, .XE (.TL), .XL, .XL, .XE (.TR), .XL, .XE (.TE 0), .XR, .XL, .XE (.TE 0), .XL, .XE (.TE 0), .XL, .XL, .XL⟩ (v₁) (-v₁ - 2) (3 * v₁ + 3) (c₁) c₂
      ⟨(-v₃), (v₁ - v₃ + 1), (-v₂), (v₁ - v₂)⟩ ⟨(-v₃), 0, (-v₂), (-v₂ + v₃ - 1)⟩ ⟨(-v₃), 0, (-v₂), (-v₂ + v₃ - 1)⟩
      ⟨⟨2, 0, [(((-(6 : K))) / ((5 : K))), (((-(912 : K) * (v₁ : K) * c₁ - (912 : K) * c₁)) / ((25 : K)))]⟩, ⟨2, 0, [((6 : K) * c₁), (-(96 : K) * (v₁ : K) * c₁ * c₁ - (96 : K) * c₁ * c₁)]⟩, ⟨2, 0, [(((2 : K)) / ((5 : K) * c₂)), ((((304 : K) * (v₁ : K) * c₁ + (224 : K) * c₁)) / ((25 : K) * c₂))]⟩, ⟨2, 0, [(((-(2 : K) * c₁)) / (c₂)), ((((32 : K) * (v₁ : K) * c₁ * c₁ + (32 : K) * c₁ * c₁)) / (c₂))]⟩⟩
      ⟨⟨5, 0, [(-(4 : K))]⟩, ⟨5, 1, [(((-(4 : K) * c₁)) / ((3 : K)))]⟩, ⟨5, 0, [(((3 : K)) / (c₂))]⟩, ⟨5, 1, [((c₁) / (c₂))]⟩⟩
      ⟨⟨5, 0, [(-(2 : K))]⟩, ⟨5, 1, [(-(6 : K) * c₁)]⟩, ⟨5, 0, [(((1 : K)) / (c₂))]⟩, ⟨5, 1, [((((3 : K) * c₁)) / (c₂))]⟩⟩
      ⟨(-v₃), (v₁ - v₃ + 1), (-v₂), (v₁ - v₂)⟩ ⟨(-v₃), (v₁ + v₂ - v₃ + 2), (-2 * v₂ - 1), (v₁ - v₂)⟩ ⟨(-v₃), (-v₁ + v₃ - 1), (-v₂), (-v₁ - v₂ + 2 * v₃ - 2)⟩
      ⟨⟨2, 0, [((((12 : K) * c₁)) / ((5 : K) * c₂)), ((((864 : K) * (v₁ : K) * c₁ * c₁ + (864 : K) * c₁ * c₁)) / ((25 : K) * c₂))]⟩,
       ⟨2, 1, [(((-(4 : K) * c₁)) / (c₂))]⟩,
       ⟨2, 1, [(((-(6 : K) * c₁)) / (c₂))]⟩,
       ⟨2, 0, [(((24 : K)) / ((5 : K))), ((((3648 : K) * (v₁ : K) * c₁ + (3648 : K) * c₁)) / ((25 : K)))]⟩,
       ⟨2, 0, [(((-(4 : K))) / ((5 : K) * c₂)), (((-(608 : K) * (v₁ : K) * c₁ + (92 : K) * c₁)) / ((25 : K) * c₂))]⟩,
       ⟨2, 1, [(((-(54 : K) * c₁)) / ((5 : K) * c₂ * c₂)), (((-(8208 : K) * (v₁ : K) * c₁ * c₁ - (8208 : K) * c₁ * c₁)) / ((25 : K) * c₂ * c₂))]⟩,
       ⟨2, 0, [(((-(2 : K) * c₁)) / (c₂ * c₂)), ((((32 : K) * (v₁ : K) * c₁ * c₁ + (86 : K) * c₁ * c₁)) / (c₂ * c₂))]⟩,
       ⟨2, 2, [((((3 : K) * c₁ * c₁)) / (c₂ * c₂))]⟩,
       ⟨2, 0, [((((96 : K) * c₁)) / ((5 : K) * c₂)), ((((6912 : K) * (v₁ : K) * c₁ * c₁ + (6912 : K) * c₁ * c₁)) / ((25 : K) * c₂))]⟩,
       ⟨2, 2, [((((12 : K) * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂)), (((-(192 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ - (192 : K) * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂))]⟩,
       ⟨2, 2, [(((-(72 : K) * c₁ * c₁ * c₁)) / (c₂ * c₂)), ((((1152 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ + (1152 : K) * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂))]⟩,
       ⟨2, 2, [(((-(144 : K) * c₁ * c₁)) / ((5 : K) * c₂)), (((-(21888 : K) * (v₁ : K) * c₁ * c₁ * c₁ - (21888 : K) * c₁ * c₁ * c₁)) / ((25 : K) * c₂))]⟩,
       ⟨2, 1, [((((16 : K) * c₁ * c₁)) / ((3 : K) * c₂)), (((-(256 : K) * (v₁ : K) * c₁ * c₁ * c₁ + (176 : K) * c₁ * c₁ * c₁)) / ((3 : K) * c₂))]⟩,
       ⟨2, 2, [((((288 : K) * c₁ * c₁ * c₁)) / ((5 : K) * c₂ * c₂ * c₂)), ((((20736 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ + (20736 : K) * c₁ * c₁ * c₁ * c₁)) / ((25 : K) * c₂ * c₂ * c₂))]⟩,
       ⟨2, 0, [(-(24 : K) * c₁), ((384 : K) * (v₁ : K) * c₁ * c₁ + (384 : K) * c₁ * c₁)]⟩,
       ⟨2, 0, [((((4 : K) * c₁)) / (c₂)), (((-(64 : K) * (v₁ : K) * c₁ * c₁ - (64 : K) * c₁ * c₁)) / (c₂))]⟩,
       ⟨2, -1, [(((-(5 : K) * c₂ * c₂)) / ((54 : K) * c₁)), ((((152 : K) * (v₁ : K) * c₂ * c₂ + (17 : K) * c₂ * c₂)) / ((54 : K)))]⟩,
       ⟨2, 2, [(((-(3 : K) * c₁)) / ((2 : K))), (-(24 : K) * (v₁ : K) * c₁ * c₁ - (24 : K) * c₁ * c₁)]⟩,
       ⟨2, 0, [(1 : K), (-(35 : K) * c₁)]⟩,
       ⟨2, 0, [(1 : K), ((27 : K) * c₁)]⟩,
       ⟨2, 0, [(1 : K), (-(27 : K) * c₁)]⟩,
       ⟨2, 0, [c₁, (-(35 : K) * (v₁ : K) * c₁ * c₁)]⟩,
       ⟨2, 0, [c₂, ((35 : K) * (v₁ : K) * c₁ * c₂ + (70 : K) * c₁ * c₂)]⟩,
       ⟨2, 0, [(1 : K), (-(105 : K) * (v₁ : K) * c₁ - (105 : K) * c₁)]⟩,
       ⟨2, 0, [c₁, ((27 : K) * (v₁ : K) * c₁ * c₁)]⟩,
       ⟨2, 0, [c₂, (-(27 : K) * (v₁ : K) * c₁ * c₂ - (54 : K) * c₁ * c₂)]⟩,
       ⟨1, 0, [(1 : K)]⟩,
       ⟨1, 0, [c₁]⟩,
       ⟨2, 0, [c₂, ((27 : K) * (v₁ : K) * c₁ * c₂ + (54 : K) * c₁ * c₂)]⟩,
       ⟨2, 0, [(1 : K), (-(81 : K) * (v₁ : K) * c₁ - (81 : K) * c₁)]⟩,
       ⟨2, 0, [(((-(4 : K) * c₁)) / ((5 : K) * c₂)), ((((92 : K) * (v₁ : K) * c₁ * c₁ + (92 : K) * c₁ * c₁)) / ((25 : K) * c₂))]⟩,
       ⟨2, 0, [(4 : K), (((-(2052 : K) * (v₁ : K) * c₁ - (2052 : K) * c₁)) / ((5 : K)))]⟩,
       ⟨2, 0, [(((-(16 : K) * c₁)) / (c₂)), ((((9488 : K) * (v₁ : K) * c₁ * c₁ + (9488 : K) * c₁ * c₁)) / ((5 : K) * c₂))]⟩,
       ⟨2, 1, [(((-(54 : K) * c₁ * c₁)) / ((5 : K) * c₂ * c₂)), (((-(15498 : K) * (v₁ : K) * c₁ * c₁ * c₁ - (8208 : K) * c₁ * c₁ * c₁)) / ((25 : K) * c₂ * c₂))]⟩,
       ⟨2, 1, [(((-(54 : K) * c₁)) / ((5 : K) * c₂)), (((-(918 : K) * (v₁ : K) * c₁ * c₁ + (6372 : K) * c₁ * c₁)) / ((25 : K) * c₂))]⟩,
       ⟨2, 2, [((((3 : K) * c₁ * c₁)) / (c₂ * c₂)), (((-(243 : K) * (v₁ : K) * c₁ * c₁ * c₁ - (243 : K) * c₁ * c₁ * c₁)) / (c₂ * c₂))]⟩,
       ⟨2, 2, [(((-(6 : K) * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂)), (((-(66 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ - (66 : K) * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂))]⟩,
       ⟨2, 2, [((((3 : K) * c₁ * c₁)) / (c₂ * c₂))]⟩,
       ⟨2, 3, [(((-(486 : K) * c₁ * c₁ * c₁ * c₁)) / ((5 : K) * c₂ * c₂ * c₂ * c₂)), (((-(69822 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (4212 : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / ((25 : K) * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨2, 3, [(((-(648 : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / ((5 : K) * c₂ * c₂ * c₂ * c₂ * c₂)), ((((128304 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (215784 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / ((25 : K) * c₂ * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨2, 3, [(((-(14904 : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / ((25 : K) * c₂ * c₂ * c₂ * c₂ * c₂)), ((((8979984 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (10992024 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / ((125 : K) * c₂ * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 3, [(((-(1944 : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / ((5 : K) * c₂ * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨2, 3, [(((-(648 : K) * c₁ * c₁ * c₁ * c₁)) / ((5 : K) * c₂ * c₂ * c₂ * c₂)), ((((303264 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (390744 : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / ((25 : K) * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨2, 3, [(((-(648 : K) * c₁ * c₁ * c₁ * c₁)) / ((5 : K) * c₂ * c₂ * c₂ * c₂)), ((((303264 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (390744 : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / ((25 : K) * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨2, 0, [(((-(23 : K))) / ((5 : K))), ((((9304 : K) * (v₁ : K) * c₁ + (9304 : K) * c₁)) / ((25 : K)))]⟩,
       ⟨1, 0, [(-(3 : K))]⟩,
       ⟨2, 0, [(((-c₂)) / (c₁)), ((54 : K) * (v₁ : K) * c₂ + (54 : K) * c₂)]⟩,
       ⟨1, 0, [(((-(5 : K))) / ((23 : K)))]⟩,
       ⟨1, 0, [(((-(1 : K))) / ((3 : K)))]⟩,
       ⟨2, 0, [(((-c₁)) / (c₂)), (((-(54 : K) * (v₁ : K) * c₁ * c₁ - (54 : K) * c₁ * c₁)) / (c₂))]⟩,
       ⟨⟨1, 0, [(((-(24 : K))) / ((23 : K)))]⟩, ⟨1, 0, [((8 : K) * c₁)]⟩, ⟨1, 0, [(((4 : K)) / ((23 : K) * c₂))]⟩, ⟨1, 0, [(((-(4 : K) * c₁)) / ((3 : K) * c₂))]⟩⟩,
       ⟨⟨2, 0, [(((-(23 : K))) / ((5 : K))), ((((9304 : K) * (v₁ : K) * c₁ + (9304 : K) * c₁)) / ((25 : K)))]⟩, ⟨2, -1, [(((-(23 : K) * c₂)) / ((54 : K))), ((((1318 : K) * (v₁ : K) * c₁ * c₂ + (697 : K) * c₁ * c₂)) / ((54 : K)))]⟩, ⟨2, 1, [(((-(54 : K) * c₁)) / ((5 : K) * c₂ * c₂)), (((-(8208 : K) * (v₁ : K) * c₁ * c₁ - (8208 : K) * c₁ * c₁)) / ((25 : K) * c₂ * c₂))]⟩, ⟨2, 0, [(((-c₁)) / (c₂)), (((-(54 : K) * (v₁ : K) * c₁ * c₁ - (54 : K) * c₁ * c₁)) / (c₂))]⟩⟩,
       ⟨⟨1, 0, [(-(3 : K))]⟩, ⟨1, 2, [((((9 : K) * c₁)) / ((2 : K)))]⟩, ⟨1, 0, [(((2 : K)) / (c₂))]⟩, ⟨1, 2, [(((-(3 : K) * c₁)) / (c₂))]⟩⟩⟩ := by
  dsimp (config := { zeta := true, beta := true, iota := true, proj := true }) only [B1StepStgCond]
  try generalize h__d2 : (((152 : K) * (s * s)) - (81 : K)) = d__2 at *
  try generalize h__d3 : (((36 : K) * s) + (19 : K)) = d__3 at *
  try generalize h__d1 : ((v₁ : K) + (1 : K)) = d__1 at *
  try generalize h__d4 : (s + (1 : K)) = d__4 at *
  try generalize h__d5 : (s - (2 : K)) = d__5 at *
  try generalize h__d6 : (s - (3 : K)) = d__6 at *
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
private theorem cHA_Bp_eq2_L2_cond {K : Type u} [Field K] [CharZero K]
    (v₁ v₂ v₃ : ℤ) {c₁ c₂ s : K}
    (hc1 : c₁ ≠ 0) (hc2 : c₂ ≠ 0) (hs : s ≠ 0)
    (hv1 : v₁ ≤ -2)
    (hv2 : v₂ = -v₁ - 2)
    (hv3 : v₃ = 3 * v₁ + 3)
    (hv_nz1 : ((v₁ : K) + (1 : K)) ≠ 0)
    (hs_nz1 : (((152 : K) * (s * s)) - (81 : K)) ≠ 0)
    (hs_nz2 : (((36 : K) * s) + (19 : K)) ≠ 0)
    (hs_nz3 : (s + (1 : K)) ≠ 0)
    (hs_nz4 : (s - (2 : K)) ≠ 0)
    (hs_nz5 : (s - (3 : K)) ≠ 0) :
    B1StepStgCond ⟨.XE (.TL), .XR, .XE (.TL), .XL, .XL, .XE (.TR), .XL, .XL, .XR, .XL, .XE (.TE 0), .XL, .XE (.TE 1), .XL, .XL, .XL⟩ (v₁) (-v₁ - 2) (3 * v₁ + 3) (c₁) c₂
      ⟨(-v₃), (v₁ + v₂ - v₃ + 2), (-2 * v₂ - 1), (v₁ - v₂)⟩ ⟨(-v₃), (v₁ + v₂ - v₃ + 2), (-2 * v₂ - 1), (v₁ - v₂)⟩ ⟨(-v₃), 0, (-v₂), (-v₂ + v₃ - 1)⟩
      ⟨⟨2, 0, [(-(5 : K)), ((152 : K) * (v₁ : K) * c₁ + (152 : K) * c₁)]⟩, ⟨2, -1, [(((-(5 : K) * c₂)) / ((8 : K))), ((9 : K) * (v₁ : K) * c₁ * c₂ + (4 : K) * c₁ * c₂)]⟩, ⟨2, 1, [(((-(8 : K) * c₁)) / (c₂ * c₂))]⟩, ⟨2, 0, [(((-c₁)) / (c₂)), (((-(16 : K) * (v₁ : K) * c₁ * c₁ - (16 : K) * c₁ * c₁)) / (c₂))]⟩⟩
      ⟨⟨2, 0, [(((-(23 : K))) / ((5 : K))), ((((9304 : K) * (v₁ : K) * c₁ + (9304 : K) * c₁)) / ((25 : K)))]⟩, ⟨2, -1, [(((-(23 : K) * c₂)) / ((54 : K))), ((((1318 : K) * (v₁ : K) * c₁ * c₂ + (697 : K) * c₁ * c₂)) / ((54 : K)))]⟩, ⟨2, 1, [(((-(54 : K) * c₁)) / ((5 : K) * c₂ * c₂)), (((-(8208 : K) * (v₁ : K) * c₁ * c₁ - (8208 : K) * c₁ * c₁)) / ((25 : K) * c₂ * c₂))]⟩, ⟨2, 0, [(((-c₁)) / (c₂)), (((-(54 : K) * (v₁ : K) * c₁ * c₁ - (54 : K) * c₁ * c₁)) / (c₂))]⟩⟩
      ⟨⟨5, 0, [(-s - (1 : K))]⟩, ⟨5, 1, [(((-(3 : K) * c₁ * s - (3 : K) * c₁)) / (s))]⟩, ⟨5, 0, [((s) / (c₂))]⟩, ⟨5, 1, [((((3 : K) * c₁)) / (c₂))]⟩⟩
      ⟨(v₂ - v₃ + 1), (v₁ + v₂ - v₃ + 2), (-v₂), (v₁ - v₂)⟩ ⟨(-v₂ - v₃ - 1), (v₁ + v₂ - v₃ + 2), (-3 * v₂ - 2), (v₁ - v₂)⟩ ⟨(-v₃), 0, (-v₂), (-v₂ + v₃ - 1)⟩
      ⟨⟨2, 0, [((((5 : K) * c₁)) / (c₂)), (((-(72 : K) * (v₁ : K) * c₁ * c₁ - (72 : K) * c₁ * c₁)) / (c₂))]⟩,
       ⟨2, 0, [((((23 : K) * c₁)) / ((5 : K) * c₂)), (((-(3094 : K) * (v₁ : K) * c₁ * c₁ - (3094 : K) * c₁ * c₁)) / ((25 : K) * c₂))]⟩,
       ⟨2, 1, [(((-(3 : K) * c₁ * s - (3 : K) * c₁)) / (c₂))]⟩,
       ⟨2, 0, [(23 : K), (-(2560 : K) * (v₁ : K) * c₁ - (2560 : K) * c₁)]⟩,
       ⟨2, 1, [((((8 : K) * c₁ * s + (8 : K) * c₁)) / (c₂ * c₂)), (((-(162 : K) * c₁ * c₁ * s - (162 : K) * c₁ * c₁)) / (s * c₂ * c₂))]⟩,
       ⟨2, 2, [((((162 : K) * c₁ * c₁)) / (c₂ * c₂ * c₂))]⟩,
       ⟨2, 0, [(((-c₁ * s)) / (c₂ * c₂)), (((-(64 : K) * (v₁ : K) * c₁ * c₁ * s - (64 : K) * c₁ * c₁ * s + (81 : K) * c₁ * c₁)) / ((4 : K) * c₂ * c₂))]⟩,
       ⟨2, 1, [(((-(3 : K) * c₁ * c₁)) / (c₂ * c₂)), (((-(162 : K) * (v₁ : K) * c₁ * c₁ * c₁ - (162 : K) * c₁ * c₁ * c₁)) / (c₂ * c₂))]⟩,
       ⟨2, 0, [((((23 : K) * c₁ * s + (23 : K) * c₁)) / (c₂)), (((-(2192 : K) * (v₁ : K) * c₁ * c₁ * s - (2192 : K) * (v₁ : K) * c₁ * c₁ - (2192 : K) * c₁ * c₁ * s - (2192 : K) * c₁ * c₁)) / (c₂))]⟩,
       ⟨2, 1, [(((-(3 : K) * c₁ * c₁ * c₁ * s - (3 : K) * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂)), (((-(210 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * s - (210 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ - (210 : K) * c₁ * c₁ * c₁ * c₁ * s - (210 : K) * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂))]⟩,
       ⟨2, 0, [(((-(69 : K) * c₁ * c₁)) / ((8 : K) * c₂)), ((((1425 : K) * (v₁ : K) * c₁ * c₁ * c₁ + (1149 : K) * c₁ * c₁ * c₁)) / ((4 : K) * c₂))]⟩,
       ⟨2, 1, [((((69 : K) * c₁ * c₁ * s + (69 : K) * c₁ * c₁)) / (c₂ * s)), (((-(3954 : K) * (v₁ : K) * c₁ * c₁ * c₁ * s - (3954 : K) * (v₁ : K) * c₁ * c₁ * c₁ - (3954 : K) * c₁ * c₁ * c₁ * s - (3954 : K) * c₁ * c₁ * c₁)) / (c₂ * s))]⟩,
       ⟨2, -1, [((((23 : K) * c₁ * s + (23 : K) * c₁)) / ((54 : K))), (((-(3800 : K) * (v₁ : K) * c₁ * c₁ * s * s - (3800 : K) * (v₁ : K) * c₁ * c₁ * s - (1316 : K) * c₁ * c₁ * s * s + (547 : K) * c₁ * c₁ * s + (1863 : K) * c₁ * c₁)) / ((216 : K) * s))]⟩,
       ⟨2, 1, [(((-(69 : K) * c₁ * c₁ * c₁ * s - (69 : K) * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂)), ((((2850 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * s + (2850 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ + (2850 : K) * c₁ * c₁ * c₁ * c₁ * s + (2850 : K) * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂))]⟩,
       ⟨2, -1, [((((23 : K) * c₂)) / ((8 : K))), (-(274 : K) * (v₁ : K) * c₁ * c₂ - (251 : K) * c₁ * c₂)]⟩,
       ⟨2, 0, [(((c₁ * s + c₁)) / (c₂)), ((((16 : K) * (v₁ : K) * c₁ * c₁ * s + (16 : K) * (v₁ : K) * c₁ * c₁ + (16 : K) * c₁ * c₁ * s + (16 : K) * c₁ * c₁)) / (c₂))]⟩,
       ⟨2, -2, [(((c₂ * c₂ * c₂)) / ((162 : K) * c₁ * c₁)), ((((4 : K) * c₂ * c₂ * c₂ * s + (3 : K) * c₂ * c₂ * c₂)) / ((24 : K) * c₁ * s))]⟩,
       ⟨2, 1, [((((3 : K) * c₁)) / (s)), ((((114 : K) * (v₁ : K) * c₁ * c₁ + (114 : K) * c₁ * c₁)) / (s))]⟩,
       ⟨2, 0, [(1 : K), ((((32 : K) * c₁ * s - (81 : K) * c₁)) / ((4 : K) * s))]⟩,
       ⟨2, 0, [(1 : K), ((((108 : K) * c₁ * s + (81 : K) * c₁)) / ((4 : K) * s))]⟩,
       ⟨2, 0, [(1 : K), (((-(81 : K) * c₁)) / ((4 : K) * s))]⟩,
       ⟨2, 0, [c₁, ((((32 : K) * (v₁ : K) * c₁ * c₁ * s - (81 : K) * (v₁ : K) * c₁ * c₁)) / ((4 : K) * s))]⟩,
       ⟨2, 0, [c₂, (((-(32 : K) * (v₁ : K) * c₁ * c₂ * s + (81 : K) * (v₁ : K) * c₁ * c₂ - (64 : K) * c₁ * c₂ * s + (162 : K) * c₁ * c₂)) / ((4 : K) * s))]⟩,
       ⟨1, 0, [(1 : K)]⟩,
       ⟨2, 0, [c₁, ((((108 : K) * (v₁ : K) * c₁ * c₁ * s + (81 : K) * (v₁ : K) * c₁ * c₁)) / ((4 : K) * s))]⟩,
       ⟨2, 0, [c₂, (((-(108 : K) * (v₁ : K) * c₁ * c₂ * s - (81 : K) * (v₁ : K) * c₁ * c₂ - (216 : K) * c₁ * c₂ * s - (162 : K) * c₁ * c₂)) / ((4 : K) * s))]⟩,
       ⟨1, 0, [(1 : K)]⟩,
       ⟨1, 0, [c₁]⟩,
       ⟨2, 0, [c₂, ((((81 : K) * (v₁ : K) * c₁ * c₂ + (162 : K) * c₁ * c₂)) / ((4 : K) * s))]⟩,
       ⟨2, 0, [(1 : K), (((-(243 : K) * (v₁ : K) * c₁ - (243 : K) * c₁)) / ((4 : K) * s))]⟩,
       ⟨2, 1, [((((8 : K) * c₁ * c₁ * s + (8 : K) * c₁ * c₁)) / (c₂ * c₂)), ((((64 : K) * (v₁ : K) * c₁ * c₁ * c₁ * s * s - (98 : K) * (v₁ : K) * c₁ * c₁ * c₁ * s - (162 : K) * (v₁ : K) * c₁ * c₁ * c₁ - (162 : K) * c₁ * c₁ * c₁ * s - (162 : K) * c₁ * c₁ * c₁)) / (s * c₂ * c₂))]⟩,
       ⟨2, 1, [((((8 : K) * c₁ * s + (8 : K) * c₁)) / (c₂)), (((-(64 : K) * (v₁ : K) * c₁ * c₁ * s * s + (98 : K) * (v₁ : K) * c₁ * c₁ * s + (162 : K) * (v₁ : K) * c₁ * c₁ - (128 : K) * c₁ * c₁ * s * s + (34 : K) * c₁ * c₁ * s + (162 : K) * c₁ * c₁)) / (c₂ * s))]⟩,
       ⟨2, 1, [(((-(8 : K) * c₁ * c₁ * s * s - (16 : K) * c₁ * c₁ * s - (8 : K) * c₁ * c₁)) / (c₂ * c₂)), (((-(64 : K) * (v₁ : K) * c₁ * c₁ * c₁ * s * s * s - (290 : K) * (v₁ : K) * c₁ * c₁ * c₁ * s * s - (388 : K) * (v₁ : K) * c₁ * c₁ * c₁ * s - (162 : K) * (v₁ : K) * c₁ * c₁ * c₁ - (162 : K) * c₁ * c₁ * c₁ * s * s - (324 : K) * c₁ * c₁ * c₁ * s - (162 : K) * c₁ * c₁ * c₁)) / (s * c₂ * c₂))]⟩,
       ⟨2, 2, [((((162 : K) * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂)), ((((8748 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * s + (6561 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁)) / ((2 : K) * s * c₂ * c₂ * c₂))]⟩,
       ⟨2, 2, [((((162 : K) * c₁ * c₁)) / (c₂ * c₂)), (((-(8748 : K) * (v₁ : K) * c₁ * c₁ * c₁ * s - (6561 : K) * (v₁ : K) * c₁ * c₁ * c₁ - (17496 : K) * c₁ * c₁ * c₁ * s - (13122 : K) * c₁ * c₁ * c₁)) / ((2 : K) * s * c₂ * c₂))]⟩,
       ⟨2, 1, [(((-(3 : K) * c₁ * c₁)) / (c₂ * c₂)), (((-(648 : K) * (v₁ : K) * c₁ * c₁ * c₁ * s + (729 : K) * (v₁ : K) * c₁ * c₁ * c₁ - (648 : K) * c₁ * c₁ * c₁ * s + (729 : K) * c₁ * c₁ * c₁)) / ((4 : K) * s * c₂ * c₂))]⟩,
       ⟨2, 1, [((((3 : K) * c₁ * c₁ * c₁ * s)) / (c₂ * c₂ * c₂)), ((((840 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * s + (243 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ + (840 : K) * c₁ * c₁ * c₁ * c₁ * s + (243 : K) * c₁ * c₁ * c₁ * c₁)) / ((4 : K) * c₂ * c₂ * c₂))]⟩,
       ⟨2, 1, [(((-(3 : K) * c₁ * c₁)) / (c₂ * c₂)), (((-(162 : K) * (v₁ : K) * c₁ * c₁ * c₁ - (162 : K) * c₁ * c₁ * c₁)) / (c₂ * c₂))]⟩,
       ⟨2, 3, [(((-(486 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s - (486 : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂ * c₂ * c₂)), (((-(41796 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (78732 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s - (19683 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (15552 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (32805 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s)) / ((2 : K) * s * c₂ * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 3, [(((-(486 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s - (486 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 5, [(((-(147744 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s - (147744 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s + (78732 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s + (78732 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (147744 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s - (147744 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s + (78732 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s + (78732 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / (s * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 3, [(((-(486 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (972 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s - (486 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 3, [(((-(486 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s - (486 : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 3, [(((-(486 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s - (486 : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 2, [(((-(304 : K) * (v₁ : K) * c₁ * c₁ * s * s + (162 : K) * (v₁ : K) * c₁ * c₁ - (304 : K) * c₁ * c₁ * s * s + (162 : K) * c₁ * c₁)) / (c₂ * s))]⟩,
       ⟨1, 0, [(-s - (1 : K))]⟩,
       ⟨1, 0, [(((-c₂)) / (c₁))]⟩,
       ⟨1, -2, [(((-c₂ * s)) / ((2 : K) * ((v₁ : K) + (1 : K)) * c₁ * c₁ * (((152 : K) * (s * s)) - (81 : K))))]⟩,
       ⟨1, 0, [(((-(1 : K))) / ((s + (1 : K))))]⟩,
       ⟨1, 0, [(((-c₁)) / (c₂))]⟩,
       ⟨⟨1, -2, [(((-(23 : K) * c₂ * s)) / ((2 : K) * ((v₁ : K) + (1 : K)) * c₁ * c₁ * (((152 : K) * (s * s)) - (81 : K))))]⟩, ⟨1, -1, [(((-(23 : K) * c₂)) / ((8 : K) * (s + (1 : K))))]⟩, ⟨1, -1, [(((-(4 : K) * s * s - (4 : K) * s)) / (((v₁ : K) + (1 : K)) * c₁ * c₂ * (((152 : K) * (s * s)) - (81 : K))))]⟩, ⟨1, 0, [(((-c₁)) / (c₂))]⟩⟩,
       ⟨⟨1, 2, [(((-(304 : K) * (v₁ : K) * c₁ * c₁ * s * s + (162 : K) * (v₁ : K) * c₁ * c₁ - (304 : K) * c₁ * c₁ * s * s + (162 : K) * c₁ * c₁)) / (c₂ * s))]⟩, ⟨1, 0, [((((152 : K) * (v₁ : K) * c₁ * c₂ * s * s - (81 : K) * (v₁ : K) * c₁ * c₂ + (152 : K) * c₁ * c₂ * s * s - (81 : K) * c₁ * c₂)) / ((81 : K) * s))]⟩, ⟨1, 2, [((((162 : K) * c₁ * c₁)) / (c₂ * c₂ * c₂))]⟩, ⟨1, 0, [(((-c₁)) / (c₂))]⟩⟩,
       ⟨⟨1, 0, [(-s - (1 : K))]⟩, ⟨1, 1, [(((-(3 : K) * c₁ * s - (3 : K) * c₁)) / (s))]⟩, ⟨1, 0, [((s) / (c₂))]⟩, ⟨1, 1, [((((3 : K) * c₁)) / (c₂))]⟩⟩⟩ := by
  dsimp (config := { zeta := true, beta := true, iota := true, proj := true }) only [B1StepStgCond]
  try generalize h__d2 : (((152 : K) * (s * s)) - (81 : K)) = d__2 at *
  try generalize h__d3 : (((36 : K) * s) + (19 : K)) = d__3 at *
  try generalize h__d1 : ((v₁ : K) + (1 : K)) = d__1 at *
  try generalize h__d4 : (s + (1 : K)) = d__4 at *
  try generalize h__d5 : (s - (2 : K)) = d__5 at *
  try generalize h__d6 : (s - (3 : K)) = d__6 at *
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
      ⟨by b1_om, by b1_om, by b1_om, by b1_zto, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-972 : K) ≠ 0)) hv_nz1) hc1) hc1) hc1) hc1) hc1) hc1) hc1) hc1) hs_nz3) hs_nz1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hs) hc2) hc2) hc2) hc2) hc2) hc2) hc2))⟩, by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp⟩,
     ⟨⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (486 : K) ≠ 0)) hs_nz3) hc1) hc1) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (486 : K) ≠ 0)) hs_nz3) hc1) hc1) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (486 : K) ≠ 0)) hs_nz3) hc1) hc1) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-2 : K) ≠ 0)) hv_nz1) hc1) hc1) hs_nz1) (mul_ne_zero (hc2) hs)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal mul_ne_zero ((by norm_num : (-1 : K) ≠ 0)) hs_nz3, by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero ((by norm_num : (-1 : K) ≠ 0)) hc2) (hc1)), by b1_om, by b1_om, by b1_eq⟩,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp⟩⟩

set_option linter.unusedVariables false in
set_option maxHeartbeats 2400000 in
private theorem cHA_Bp_eq2_L3_cond {K : Type u} [Field K] [CharZero K]
    (v₁ v₂ v₃ : ℤ) {c₁ c₂ s : K}
    (hc1 : c₁ ≠ 0) (hc2 : c₂ ≠ 0) (hs : s ≠ 0)
    (hv1 : v₁ ≤ -2)
    (hv2 : v₂ = -v₁ - 2)
    (hv3 : v₃ = 3 * v₁ + 3)
    (hv_nz1 : ((v₁ : K) + (1 : K)) ≠ 0)
    (hs_nz1 : (((152 : K) * (s * s)) - (81 : K)) ≠ 0)
    (hs_nz2 : (((36 : K) * s) + (19 : K)) ≠ 0)
    (hs_nz3 : (s + (1 : K)) ≠ 0)
    (hs_nz4 : (s - (2 : K)) ≠ 0)
    (hs_nz5 : (s - (3 : K)) ≠ 0) :
    B1StepStgCond ⟨.XE (.TL), .XR, .XE (.TL), .XL, .XL, .XE (.TR), .XL, .XE (.TE 0), .XR, .XL, .XL, .XL, .XE (.TE 0), .XL, .XL, .XL⟩ (v₁) (-v₁ - 2) (3 * v₁ + 3) (c₁) c₂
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
  try generalize h__d2 : (((152 : K) * (s * s)) - (81 : K)) = d__2 at *
  try generalize h__d3 : (((36 : K) * s) + (19 : K)) = d__3 at *
  try generalize h__d1 : ((v₁ : K) + (1 : K)) = d__1 at *
  try generalize h__d4 : (s + (1 : K)) = d__4 at *
  try generalize h__d5 : (s - (2 : K)) = d__5 at *
  try generalize h__d6 : (s - (3 : K)) = d__6 at *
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
private theorem cHA_Bp_eq2_R0_cond {K : Type u} [Field K] [CharZero K]
    (v₁ v₂ v₃ : ℤ) {c₁ c₂ s : K}
    (hc1 : c₁ ≠ 0) (hc2 : c₂ ≠ 0) (hs : s ≠ 0)
    (hv1 : v₁ ≤ -2)
    (hv2 : v₂ = -v₁ - 2)
    (hv3 : v₃ = 3 * v₁ + 3)
    (hv_nz1 : ((v₁ : K) + (1 : K)) ≠ 0)
    (hs_nz1 : (((152 : K) * (s * s)) - (81 : K)) ≠ 0)
    (hs_nz2 : (((36 : K) * s) + (19 : K)) ≠ 0)
    (hs_nz3 : (s + (1 : K)) ≠ 0)
    (hs_nz4 : (s - (2 : K)) ≠ 0)
    (hs_nz5 : (s - (3 : K)) ≠ 0) :
    B1StepStgCond ⟨.XE (.TL), .XR, .XE (.TL), .XL, .XL, .XE (.TR), .XL, .XE (.TE 0), .XR, .XL, .XL, .XL, .XE (.TE 0), .XL, .XL, .XL⟩ (v₁) (-v₁ - 2) (3 * v₁ + 3) (c₁) c₂
      ⟨(-v₃), 0, (-v₂), (-v₂ + v₃ - 1)⟩ ⟨(-v₃), 0, (-v₂), (-v₂ + v₃ - 1)⟩ ⟨(-v₃), 0, (-v₂), (-v₂ + v₃ - 1)⟩
      ⟨⟨5, 0, [(-(2 : K))]⟩, ⟨5, 1, [(-(4 : K) * c₁)]⟩, ⟨5, 0, [(((1 : K)) / (c₂))]⟩, ⟨5, 1, [((((2 : K) * c₁)) / (c₂))]⟩⟩
      ⟨⟨5, 0, [(-(2 : K))]⟩, ⟨5, 1, [(-(6 : K) * c₁)]⟩, ⟨5, 0, [(((1 : K)) / (c₂))]⟩, ⟨5, 1, [((((3 : K) * c₁)) / (c₂))]⟩⟩
      ⟨⟨5, 0, [(-s - (1 : K))]⟩, ⟨5, 1, [(((-(3 : K) * c₁ * s - (3 : K) * c₁)) / (s))]⟩, ⟨5, 0, [((s) / (c₂))]⟩, ⟨5, 1, [((((3 : K) * c₁)) / (c₂))]⟩⟩
      ⟨(-v₃), (v₁ - v₃ + 1), (-v₂), (v₁ - v₂)⟩ ⟨(-v₃), (v₁ + v₂ - v₃ + 2), (-2 * v₂ - 1), (v₁ - v₂)⟩ ⟨(-v₁ - 1), (-v₁ + v₃ - 1), (-v₁ - v₂ + v₃ - 1), (-v₁ - v₂ + 2 * v₃ - 2)⟩
      ⟨⟨5, 1, [(((-(4 : K) * c₁)) / (c₂))]⟩,
       ⟨5, 1, [(((-(6 : K) * c₁)) / (c₂))]⟩,
       ⟨5, 1, [(((-(3 : K) * c₁ * s - (3 : K) * c₁)) / (c₂))]⟩,
       ⟨5, 0, [(4 : K)]⟩,
       ⟨5, 0, [(((-s - (1 : K))) / (c₂)), ((((6 : K) * c₁ * s + (6 : K) * c₁)) / (c₂ * s))]⟩,
       ⟨5, 1, [(((-(6 : K) * c₁)) / (c₂ * c₂))]⟩,
       ⟨5, 1, [((((2 : K) * c₁ * s)) / (c₂ * c₂)), (((-(12 : K) * c₁ * c₁)) / (c₂ * c₂))]⟩,
       ⟨5, 2, [((((9 : K) * c₁ * c₁)) / (c₂ * c₂))]⟩,
       ⟨5, 1, [(((-(8 : K) * c₁ * s - (8 : K) * c₁)) / (c₂))]⟩,
       ⟨5, 3, [(((-(18 : K) * c₁ * c₁ * c₁ * s - (18 : K) * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂))]⟩,
       ⟨5, 3, [((((72 : K) * c₁ * c₁ * c₁)) / (c₂ * c₂))]⟩,
       ⟨5, 2, [(((-(36 : K) * c₁ * c₁ * s - (36 : K) * c₁ * c₁)) / (c₂ * s))]⟩,
       ⟨5, 2, [(((-(12 : K) * c₁ * c₁ * s - (12 : K) * c₁ * c₁)) / (c₂)), (((-(72 : K) * c₁ * c₁ * c₁ * s - (72 : K) * c₁ * c₁ * c₁)) / (c₂ * s))]⟩,
       ⟨5, 3, [(((-(72 : K) * c₁ * c₁ * c₁ * s - (72 : K) * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂))]⟩,
       ⟨5, 1, [((8 : K) * c₁)]⟩,
       ⟨5, 1, [(((-(2 : K) * c₁ * s - (2 : K) * c₁)) / (c₂))]⟩,
       ⟨5, -1, [(((-c₂ * c₂)) / ((6 : K) * c₁)), (((-c₂ * c₂)) / (s))]⟩,
       ⟨5, 1, [((((9 : K) * c₁)) / ((2 : K) * s))]⟩,
       ⟨5, 0, [(1 : K), (((-(6 : K) * c₁)) / (s))]⟩,
       ⟨5, 0, [(1 : K), ((((6 : K) * c₁)) / (s))]⟩,
       ⟨5, 0, [(1 : K), (((-(6 : K) * c₁)) / (s))]⟩,
       ⟨3, 0, [c₁, (((-(6 : K) * (v₁ : K) * c₁ * c₁)) / (s)), ((((18 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ - (18 : K) * (v₁ : K) * c₁ * c₁ * c₁)) / (s * s))]⟩,
       ⟨3, 0, [c₂, ((((6 : K) * (v₁ : K) * c₁ * c₂ + (12 : K) * c₁ * c₂)) / (s)), ((((18 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₂ + (90 : K) * (v₁ : K) * c₁ * c₁ * c₂ + (108 : K) * c₁ * c₁ * c₂)) / (s * s))]⟩,
       ⟨3, 0, [(1 : K), (((-(18 : K) * (v₁ : K) * c₁ - (18 : K) * c₁)) / (s)), ((((162 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ + (270 : K) * (v₁ : K) * c₁ * c₁ + (108 : K) * c₁ * c₁)) / (s * s))]⟩,
       ⟨5, 0, [c₁, ((((6 : K) * (v₁ : K) * c₁ * c₁)) / (s)), ((((18 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ - (18 : K) * (v₁ : K) * c₁ * c₁ * c₁)) / (s * s)), ((((36 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ - (108 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ + (72 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁)) / (s * s * s)), ((((54 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (324 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (594 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (324 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / (s * s * s * s))]⟩,
       ⟨5, 0, [c₂, (((-(6 : K) * (v₁ : K) * c₁ * c₂ - (12 : K) * c₁ * c₂)) / (s)), ((((18 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₂ + (90 : K) * (v₁ : K) * c₁ * c₁ * c₂ + (108 : K) * c₁ * c₁ * c₂)) / (s * s)), (((-(36 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₂ - (324 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₂ - (936 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₂ - (864 : K) * c₁ * c₁ * c₁ * c₂)) / (s * s * s)), ((((54 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₂ + (756 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₂ + (3834 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₂ + (8316 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₂ + (6480 : K) * c₁ * c₁ * c₁ * c₁ * c₂)) / (s * s * s * s))]⟩,
       ⟨1, 0, [(1 : K)]⟩,
       ⟨1, 0, [c₁]⟩,
       ⟨5, 0, [c₂, ((((6 : K) * (v₁ : K) * c₁ * c₂ + (12 : K) * c₁ * c₂)) / (s)), ((((18 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₂ + (90 : K) * (v₁ : K) * c₁ * c₁ * c₂ + (108 : K) * c₁ * c₁ * c₂)) / (s * s)), ((((36 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₂ + (324 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₂ + (936 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₂ + (864 : K) * c₁ * c₁ * c₁ * c₂)) / (s * s * s)), ((((54 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₂ + (756 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₂ + (3834 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₂ + (8316 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₂ + (6480 : K) * c₁ * c₁ * c₁ * c₁ * c₂)) / (s * s * s * s))]⟩,
       ⟨5, 0, [(1 : K), (((-(18 : K) * (v₁ : K) * c₁ - (18 : K) * c₁)) / (s)), ((((162 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ + (270 : K) * (v₁ : K) * c₁ * c₁ + (108 : K) * c₁ * c₁)) / (s * s)), (((-(972 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ - (1944 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ - (1188 : K) * (v₁ : K) * c₁ * c₁ * c₁ - (216 : K) * c₁ * c₁ * c₁)) / (s * s * s)), ((((4374 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ + (8748 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ + (5346 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ + (972 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁)) / (s * s * s * s))]⟩,
       ⟨3, 0, [(((-c₁ * s - c₁)) / (c₂)), ((((6 : K) * (v₁ : K) * c₁ * c₁ * s + (6 : K) * (v₁ : K) * c₁ * c₁ + (6 : K) * c₁ * c₁ * s + (6 : K) * c₁ * c₁)) / (c₂ * s)), (((-(18 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * s - (18 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ - (18 : K) * (v₁ : K) * c₁ * c₁ * c₁ * s - (18 : K) * (v₁ : K) * c₁ * c₁ * c₁)) / (c₂ * s * s))]⟩,
       ⟨3, 0, [(-s + (3 : K)), (((-(6 : K) * (v₁ : K) * c₁ * s - (78 : K) * (v₁ : K) * c₁ - (6 : K) * c₁ * s - (78 : K) * c₁)) / (s)), (((-(18 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * s + (630 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ - (54 : K) * (v₁ : K) * c₁ * c₁ * s + (1026 : K) * (v₁ : K) * c₁ * c₁ - (36 : K) * c₁ * c₁ * s + (396 : K) * c₁ * c₁)) / (s * s))]⟩,
       ⟨3, 1, [(((-(2 : K) * c₁ * s * s + (4 : K) * c₁ * s + (6 : K) * c₁)) / (c₂)), (((-(12 : K) * (v₁ : K) * c₁ * c₁ * s * s - (168 : K) * (v₁ : K) * c₁ * c₁ * s - (156 : K) * (v₁ : K) * c₁ * c₁ - (12 : K) * c₁ * c₁ * s * s - (168 : K) * c₁ * c₁ * s - (156 : K) * c₁ * c₁)) / (c₂ * s)), (((-(36 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * s * s + (1224 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * s + (1260 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ - (108 : K) * (v₁ : K) * c₁ * c₁ * c₁ * s * s + (1944 : K) * (v₁ : K) * c₁ * c₁ * c₁ * s + (2052 : K) * (v₁ : K) * c₁ * c₁ * c₁ - (72 : K) * c₁ * c₁ * c₁ * s * s + (720 : K) * c₁ * c₁ * c₁ * s + (792 : K) * c₁ * c₁ * c₁)) / (c₂ * s * s))]⟩,
       ⟨5, 1, [(((-(6 : K) * c₁ * c₁)) / (c₂ * c₂)), (((-(36 : K) * (v₁ : K) * c₁ * c₁ * c₁)) / (s * c₂ * c₂)), (((-(108 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ + (108 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * s * s)), (((-(216 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (648 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (432 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * s * s * s)), (((-(324 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (1944 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (3564 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (1944 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * s * s * s * s))]⟩,
       ⟨5, 1, [(((-(6 : K) * c₁)) / (c₂)), ((((36 : K) * (v₁ : K) * c₁ * c₁ + (72 : K) * c₁ * c₁)) / (c₂ * s)), (((-(108 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ - (540 : K) * (v₁ : K) * c₁ * c₁ * c₁ - (648 : K) * c₁ * c₁ * c₁)) / (c₂ * s * s)), ((((216 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ + (1944 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ + (5616 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ + (5184 : K) * c₁ * c₁ * c₁ * c₁)) / (c₂ * s * s * s)), (((-(324 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (4536 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (23004 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (49896 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (38880 : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / (c₂ * s * s * s * s))]⟩,
       ⟨5, 2, [((((9 : K) * c₁ * c₁)) / (c₂ * c₂)), (((-(162 : K) * (v₁ : K) * c₁ * c₁ * c₁ - (162 : K) * c₁ * c₁ * c₁)) / (s * c₂ * c₂)), ((((1458 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ + (2430 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ + (972 : K) * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * s * s)), (((-(8748 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (17496 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (10692 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (1944 : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * s * s * s)), ((((39366 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (78732 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (48114 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (8748 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * s * s * s * s))]⟩,
       ⟨5, 3, [((((18 : K) * c₁ * c₁ * c₁ * s)) / (c₂ * c₂ * c₂)), ((((108 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ + (108 : K) * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂)), ((((324 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (972 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (648 : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / (s * c₂ * c₂ * c₂)), ((((648 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (3888 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (7128 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (3888 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / (s * s * c₂ * c₂ * c₂)), ((((972 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (9720 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (34020 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (48600 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (23328 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂ * s * s * s))]⟩,
       ⟨1, 2, [((((9 : K) * c₁ * c₁)) / (c₂ * c₂))]⟩,
       ⟨5, 4, [((((108 : K) * c₁ * c₁ * c₁ * c₁ * s)) / (c₂ * c₂ * c₂ * c₂)), (((-(648 : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂ * c₂)), ((((3888 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (7776 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / (s * c₂ * c₂ * c₂ * c₂)), (((-(23328 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (46656 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / (s * s * c₂ * c₂ * c₂ * c₂)), ((((69984 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (349920 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (419904 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / (s * s * s * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨5, 4, [((((108 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s + (108 : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂ * c₂ * c₂)), (((-(1296 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s - (1296 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (1944 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s - (1944 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / (s * c₂ * c₂ * c₂ * c₂ * c₂)), ((((7776 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s + (7776 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (15552 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s + (15552 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (11664 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s + (11664 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / (s * s * c₂ * c₂ * c₂ * c₂ * c₂)), (((-(31104 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s - (31104 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (46656 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s - (46656 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (15552 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s - (15552 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (23328 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s - (23328 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / (s * s * s * c₂ * c₂ * c₂ * c₂ * c₂)), ((((93312 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s + (93312 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (373248 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s - (373248 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (419904 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s - (419904 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / (s * s * s * s * c₂ * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨3, 4, [((((324 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s + (324 : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂ * c₂ * c₂)), (((-(12312 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s - (12312 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (14256 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s - (14256 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / (s * c₂ * c₂ * c₂ * c₂ * c₂)), ((((192456 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s + (192456 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (7776 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s + (417960 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s + (410184 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (7776 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s + (237168 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s + (229392 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / (s * s * c₂ * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨5, 5, [(((-(216 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (216 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s)) / (c₂ * c₂ * c₂ * c₂ * c₂)), ((((1296 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s + (1296 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂ * c₂ * c₂)), (((-(7776 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s - (7776 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (15552 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s - (15552 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / (s * c₂ * c₂ * c₂ * c₂ * c₂)), ((((46656 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s + (46656 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (93312 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s + (93312 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / (s * s * c₂ * c₂ * c₂ * c₂ * c₂)), (((-(139968 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s - (139968 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (699840 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s - (699840 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (839808 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s - (839808 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / (s * s * s * c₂ * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨5, 4, [((((108 : K) * c₁ * c₁ * c₁ * c₁ * s + (108 : K) * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂ * c₂)), (((-(2592 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s - (2592 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (3240 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s - (3240 : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / (s * c₂ * c₂ * c₂ * c₂)), ((((31104 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s + (31104 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (73872 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s + (73872 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (46656 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s + (46656 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / (s * s * c₂ * c₂ * c₂ * c₂)), (((-(248832 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s - (248832 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (839808 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s - (839808 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (1034208 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s - (1034208 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (466560 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s - (466560 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / (s * s * s * c₂ * c₂ * c₂ * c₂)), ((((1492992 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s + (1492992 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (6345216 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s + (6345216 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (11454048 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s + (11454048 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (10380960 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s + (10380960 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (3919104 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s + (3919104 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂ * c₂ * s * s * s * s))]⟩,
       ⟨5, 4, [((((108 : K) * c₁ * c₁ * c₁ * c₁ * s + (108 : K) * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂ * c₂)), (((-(2592 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s - (2592 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (3240 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s - (3240 : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / (s * c₂ * c₂ * c₂ * c₂)), ((((31104 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s + (31104 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (73872 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s + (73872 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (46656 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s + (46656 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / (s * s * c₂ * c₂ * c₂ * c₂)), (((-(248832 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s - (248832 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (839808 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s - (839808 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (1034208 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s - (1034208 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (466560 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s - (466560 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / (s * s * s * c₂ * c₂ * c₂ * c₂)), ((((1492992 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s + (1492992 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (6345216 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s + (6345216 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (11454048 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s + (11454048 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (10380960 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s + (10380960 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (3919104 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s + (3919104 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂ * c₂ * s * s * s * s))]⟩,
       ⟨3, 0, [(-(3 : K)), ((((78 : K) * (v₁ : K) * c₁ + (78 : K) * c₁)) / (s)), (((-(630 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ - (72 : K) * (v₁ : K) * c₁ * c₁ * s - (1026 : K) * (v₁ : K) * c₁ * c₁ - (72 : K) * c₁ * c₁ * s - (396 : K) * c₁ * c₁)) / (s * s))]⟩,
       ⟨5, 1, [((2 : K) * s), ((24 : K) * (v₁ : K) * c₁ + (24 : K) * c₁), ((((144 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ + (504 : K) * (v₁ : K) * c₁ * c₁ + (360 : K) * c₁ * c₁)) / (s)), ((((576 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ + (4320 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ + (7200 : K) * (v₁ : K) * c₁ * c₁ * c₁ + (3456 : K) * c₁ * c₁ * c₁)) / (s * s)), ((((1728 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ + (22464 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ + (72144 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ + (87696 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ + (36288 : K) * c₁ * c₁ * c₁ * c₁)) / (s * s * s))]⟩,
       ⟨5, 0, [(((-c₂)) / (c₁)), ((((12 : K) * (v₁ : K) * c₂ + (12 : K) * c₂)) / (s)), (((-(72 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₂ - (180 : K) * (v₁ : K) * c₁ * c₂ - (108 : K) * c₁ * c₂)) / (s * s)), ((((288 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₂ + (1296 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₂ + (1872 : K) * (v₁ : K) * c₁ * c₁ * c₂ + (864 : K) * c₁ * c₁ * c₂)) / (s * s * s)), (((-(864 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₂ - (6048 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₂ - (15336 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₂ - (16632 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₂ - (6480 : K) * c₁ * c₁ * c₁ * c₂)) / (s * s * s * s))]⟩,
       ⟨1, 0, [(((-(1 : K))) / ((3 : K)))]⟩,
       ⟨1, -1, [(((1 : K)) / ((2 : K) * s))]⟩,
       ⟨3, 0, [(((-c₁)) / (c₂)), (((-(12 : K) * (v₁ : K) * c₁ * c₁ - (12 : K) * c₁ * c₁)) / (c₂ * s)), (((-(72 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ - (108 : K) * (v₁ : K) * c₁ * c₁ * c₁ - (36 : K) * c₁ * c₁ * c₁)) / (c₂ * s * s))]⟩,
       ⟨⟨1, 0, [(((-(4 : K))) / ((3 : K)))]⟩, ⟨1, 0, [((((4 : K) * c₁)) / (s))]⟩, ⟨1, 0, [(((s + (1 : K))) / ((3 : K) * c₂))]⟩, ⟨1, 0, [(((-c₁ * s - c₁)) / (c₂ * s))]⟩⟩,
       ⟨⟨3, 0, [(-(3 : K)), ((((78 : K) * (v₁ : K) * c₁ + (78 : K) * c₁)) / (s)), (((-(630 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ - (72 : K) * (v₁ : K) * c₁ * c₁ * s - (1026 : K) * (v₁ : K) * c₁ * c₁ - (72 : K) * c₁ * c₁ * s - (396 : K) * c₁ * c₁)) / (s * s))]⟩, ⟨3, -1, [(((-c₂)) / ((2 : K))), ((((7 : K) * (v₁ : K) * c₁ * c₂ + (4 : K) * c₁ * c₂)) / (s)), ((((15 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₂ - (12 : K) * (v₁ : K) * c₁ * c₁ * c₂ * s + (129 : K) * (v₁ : K) * c₁ * c₁ * c₂ - (12 : K) * c₁ * c₁ * c₂ * s + (114 : K) * c₁ * c₁ * c₂)) / (s * s))]⟩, ⟨3, 1, [(((-(6 : K) * c₁)) / (c₂ * c₂))]⟩, ⟨3, 0, [(((-c₁)) / (c₂)), (((-(12 : K) * (v₁ : K) * c₁ * c₁ - (12 : K) * c₁ * c₁)) / (c₂ * s)), (((-(72 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ - (108 : K) * (v₁ : K) * c₁ * c₁ * c₁ - (36 : K) * c₁ * c₁ * c₁)) / (c₂ * s * s))]⟩⟩,
       ⟨⟨5, 1, [((2 : K) * s), ((24 : K) * (v₁ : K) * c₁ + (24 : K) * c₁), ((((144 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ + (504 : K) * (v₁ : K) * c₁ * c₁ + (360 : K) * c₁ * c₁)) / (s)), ((((576 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ + (4320 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ + (7200 : K) * (v₁ : K) * c₁ * c₁ * c₁ + (3456 : K) * c₁ * c₁ * c₁)) / (s * s)), ((((1728 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ + (22464 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ + (72144 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ + (87696 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ + (36288 : K) * c₁ * c₁ * c₁ * c₁)) / (s * s * s))]⟩, ⟨5, 2, [((9 : K) * c₁), ((((108 : K) * (v₁ : K) * c₁ * c₁ + (108 : K) * c₁ * c₁)) / (s)), ((((648 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ + (2268 : K) * (v₁ : K) * c₁ * c₁ * c₁ + (1620 : K) * c₁ * c₁ * c₁)) / (s * s)), ((((2592 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ + (19440 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ + (32400 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ + (15552 : K) * c₁ * c₁ * c₁ * c₁)) / (s * s * s)), ((((7776 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (101088 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (324648 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (394632 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (163296 : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / (s * s * s * s))]⟩, ⟨5, 1, [(((-(2 : K) * s)) / (c₂)), ((((24 : K) * (v₁ : K) * c₁ + (36 : K) * c₁)) / (c₂)), (((-(144 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ - (504 : K) * (v₁ : K) * c₁ * c₁ - (360 : K) * c₁ * c₁)) / (c₂ * s)), ((((576 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ + (3456 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ + (5904 : K) * (v₁ : K) * c₁ * c₁ * c₁ + (3024 : K) * c₁ * c₁ * c₁)) / (c₂ * s * s)), (((-(1728 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ - (15552 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ - (46224 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ - (55728 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ - (23328 : K) * c₁ * c₁ * c₁ * c₁)) / (c₂ * s * s * s))]⟩, ⟨5, 2, [(((-(9 : K) * c₁)) / (c₂)), ((((108 : K) * (v₁ : K) * c₁ * c₁ + (108 : K) * c₁ * c₁)) / (c₂ * s)), (((-(648 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ - (1620 : K) * (v₁ : K) * c₁ * c₁ * c₁ - (972 : K) * c₁ * c₁ * c₁)) / (c₂ * s * s)), ((((2592 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ + (11664 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ + (16848 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ + (7776 : K) * c₁ * c₁ * c₁ * c₁)) / (c₂ * s * s * s)), (((-(7776 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (54432 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (138024 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (149688 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (58320 : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / (c₂ * s * s * s * s))]⟩⟩⟩ := by
  dsimp (config := { zeta := true, beta := true, iota := true, proj := true }) only [B1StepStgCond]
  try generalize h__d2 : (((152 : K) * (s * s)) - (81 : K)) = d__2 at *
  try generalize h__d3 : (((36 : K) * s) + (19 : K)) = d__3 at *
  try generalize h__d1 : ((v₁ : K) + (1 : K)) = d__1 at *
  try generalize h__d4 : (s + (1 : K)) = d__4 at *
  try generalize h__d5 : (s - (2 : K)) = d__5 at *
  try generalize h__d6 : (s - (3 : K)) = d__6 at *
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
private theorem cHA_Bp_eq2_R1_cond {K : Type u} [Field K] [CharZero K]
    (v₁ v₂ v₃ : ℤ) {c₁ c₂ s : K}
    (hc1 : c₁ ≠ 0) (hc2 : c₂ ≠ 0) (hs : s ≠ 0)
    (hv1 : v₁ ≤ -2)
    (hv2 : v₂ = -v₁ - 2)
    (hv3 : v₃ = 3 * v₁ + 3)
    (hv_nz1 : ((v₁ : K) + (1 : K)) ≠ 0)
    (hs_nz1 : (((152 : K) * (s * s)) - (81 : K)) ≠ 0)
    (hs_nz2 : (((36 : K) * s) + (19 : K)) ≠ 0)
    (hs_nz3 : (s + (1 : K)) ≠ 0)
    (hs_nz4 : (s - (2 : K)) ≠ 0)
    (hs_nz5 : (s - (3 : K)) ≠ 0) :
    B1StepStgCond ⟨.XE (.TL), .XR, .XE (.TL), .XL, .XL, .XE (.TR), .XL, .XL, .XR, .XL, .XL, .XL, .XE (.TE 2), .XL, .XL, .XL⟩ (v₁) (-v₁ - 2) (3 * v₁ + 3) (c₁) c₂
      ⟨(-v₃), 0, (-v₂), (-v₂ + v₃ - 1)⟩ ⟨(-v₃), 0, (-v₂), (-v₂ + v₃ - 1)⟩ ⟨(-v₁ - 1), (-v₁ + v₃ - 1), (-v₁ - v₂ + v₃ - 1), (-v₁ - v₂ + 2 * v₃ - 2)⟩
      ⟨⟨5, 0, [(-(3 : K))]⟩, ⟨5, 1, [(((-(3 : K) * c₁)) / ((2 : K)))]⟩, ⟨5, 0, [(((2 : K)) / (c₂))]⟩, ⟨5, 1, [((c₁) / (c₂))]⟩⟩
      ⟨⟨5, 0, [(-(4 : K))]⟩, ⟨5, 1, [(((-(4 : K) * c₁)) / ((3 : K)))]⟩, ⟨5, 0, [(((3 : K)) / (c₂))]⟩, ⟨5, 1, [((c₁) / (c₂))]⟩⟩
      ⟨⟨5, 1, [((2 : K) * s), ((24 : K) * (v₁ : K) * c₁ + (24 : K) * c₁), ((((144 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ + (504 : K) * (v₁ : K) * c₁ * c₁ + (360 : K) * c₁ * c₁)) / (s)), ((((576 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ + (4320 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ + (7200 : K) * (v₁ : K) * c₁ * c₁ * c₁ + (3456 : K) * c₁ * c₁ * c₁)) / (s * s)), ((((1728 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ + (22464 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ + (72144 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ + (87696 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ + (36288 : K) * c₁ * c₁ * c₁ * c₁)) / (s * s * s))]⟩, ⟨5, 2, [((9 : K) * c₁), ((((108 : K) * (v₁ : K) * c₁ * c₁ + (108 : K) * c₁ * c₁)) / (s)), ((((648 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ + (2268 : K) * (v₁ : K) * c₁ * c₁ * c₁ + (1620 : K) * c₁ * c₁ * c₁)) / (s * s)), ((((2592 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ + (19440 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ + (32400 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ + (15552 : K) * c₁ * c₁ * c₁ * c₁)) / (s * s * s)), ((((7776 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (101088 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (324648 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (394632 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (163296 : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / (s * s * s * s))]⟩, ⟨5, 1, [(((-(2 : K) * s)) / (c₂)), ((((24 : K) * (v₁ : K) * c₁ + (36 : K) * c₁)) / (c₂)), (((-(144 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ - (504 : K) * (v₁ : K) * c₁ * c₁ - (360 : K) * c₁ * c₁)) / (c₂ * s)), ((((576 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ + (3456 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ + (5904 : K) * (v₁ : K) * c₁ * c₁ * c₁ + (3024 : K) * c₁ * c₁ * c₁)) / (c₂ * s * s)), (((-(1728 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ - (15552 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ - (46224 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ - (55728 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ - (23328 : K) * c₁ * c₁ * c₁ * c₁)) / (c₂ * s * s * s))]⟩, ⟨5, 2, [(((-(9 : K) * c₁)) / (c₂)), ((((108 : K) * (v₁ : K) * c₁ * c₁ + (108 : K) * c₁ * c₁)) / (c₂ * s)), (((-(648 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ - (1620 : K) * (v₁ : K) * c₁ * c₁ * c₁ - (972 : K) * c₁ * c₁ * c₁)) / (c₂ * s * s)), ((((2592 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ + (11664 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ + (16848 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ + (7776 : K) * c₁ * c₁ * c₁ * c₁)) / (c₂ * s * s * s)), (((-(7776 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (54432 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (138024 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (149688 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (58320 : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / (c₂ * s * s * s * s))]⟩⟩
      ⟨(v₁ - 2 * v₃ + 1), (2 * v₁ - 2 * v₃ + 2), (-v₂), (v₁ - v₂)⟩ ⟨(-v₁ - 1), (v₁ + v₂ - v₃ + 2), (-v₁ - 2 * v₂ + v₃ - 2), (v₁ - v₂)⟩ ⟨(-2 * v₁ + v₃ - 2), (-2 * v₁ + 2 * v₃ - 2), (-2 * v₁ - v₂ + 2 * v₃ - 2), (-2 * v₁ - v₂ + 3 * v₃ - 3)⟩
      ⟨⟨5, 1, [(((-(3 : K) * c₁)) / (c₂))]⟩,
       ⟨5, 1, [(((-(4 : K) * c₁)) / (c₂))]⟩,
       ⟨5, 3, [(((-(18 : K) * c₁ * s)) / (c₂)), (0 : K), (((-(2592 : K) * (v₁ : K) * c₁ * c₁ * c₁ - (2592 : K) * c₁ * c₁ * c₁)) / (c₂ * s)), (0 : K), (((-(186624 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (419904 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (233280 : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / (c₂ * s * s * s))]⟩,
       ⟨5, 0, [(12 : K)]⟩,
       ⟨5, 1, [((((4 : K) * s)) / (c₂)), ((((48 : K) * (v₁ : K) * c₁ - (33 : K) * c₁)) / (c₂)), ((((288 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ + (36 : K) * (v₁ : K) * c₁ * c₁ - (252 : K) * c₁ * c₁)) / (c₂ * s)), ((((1152 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ + (2808 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ - (6012 : K) * (v₁ : K) * c₁ * c₁ * c₁ - (7668 : K) * c₁ * c₁ * c₁)) / (c₂ * s * s)), ((((3456 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ + (21600 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ - (30672 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ - (116208 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ - (67392 : K) * c₁ * c₁ * c₁ * c₁)) / (c₂ * s * s * s))]⟩,
       ⟨5, 2, [((((81 : K) * c₁)) / (c₂ * c₂)), (((-(972 : K) * (v₁ : K) * c₁ * c₁ - (972 : K) * c₁ * c₁)) / (s * c₂ * c₂)), ((((5832 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ + (14580 : K) * (v₁ : K) * c₁ * c₁ * c₁ + (8748 : K) * c₁ * c₁ * c₁)) / (c₂ * c₂ * s * s)), (((-(23328 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ - (104976 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ - (151632 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ - (69984 : K) * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * s * s * s)), ((((69984 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (489888 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (1242216 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (1347192 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (524880 : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * s * s * s * s))]⟩,
       ⟨5, 2, [(((-(2 : K) * c₁ * s)) / (c₂ * c₂)), ((((48 : K) * (v₁ : K) * c₁ * c₁ + (153 : K) * c₁ * c₁)) / ((2 : K) * c₂ * c₂)), (((-(144 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ - (990 : K) * (v₁ : K) * c₁ * c₁ * c₁ - (846 : K) * c₁ * c₁ * c₁)) / (s * c₂ * c₂)), ((((576 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ + (6372 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ + (13194 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ + (7398 : K) * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * s * s)), (((-(1728 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (27216 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (98712 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (131544 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (58320 : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * s * s * s))]⟩,
       ⟨5, 3, [(((-(9 : K) * c₁ * c₁)) / (c₂ * c₂)), ((((108 : K) * (v₁ : K) * c₁ * c₁ * c₁ + (108 : K) * c₁ * c₁ * c₁)) / (s * c₂ * c₂)), (((-(648 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ - (1620 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ - (972 : K) * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * s * s)), ((((2592 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (11664 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (16848 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (7776 : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * s * s * s)), (((-(7776 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (54432 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (138024 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (149688 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (58320 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * s * s * s * s))]⟩,
       ⟨5, 2, [((((24 : K) * c₁ * s)) / (c₂)), ((((288 : K) * (v₁ : K) * c₁ * c₁ + (288 : K) * c₁ * c₁)) / (c₂)), ((((1728 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ + (6048 : K) * (v₁ : K) * c₁ * c₁ * c₁ + (4320 : K) * c₁ * c₁ * c₁)) / (c₂ * s)), ((((6912 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ + (51840 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ + (86400 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ + (41472 : K) * c₁ * c₁ * c₁ * c₁)) / (c₂ * s * s)), ((((20736 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (269568 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (865728 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (1052352 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (435456 : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / (c₂ * s * s * s))]⟩,
       ⟨5, 5, [(((-(18 : K) * c₁ * c₁ * c₁ * s)) / (c₂ * c₂ * c₂)), (0 : K), (((-(2592 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (2592 : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / (s * c₂ * c₂ * c₂)), (0 : K), (((-(186624 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (419904 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (233280 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂ * s * s * s))]⟩,
       ⟨5, 4, [(((-(54 : K) * c₁ * c₁ * c₁)) / (c₂ * c₂)), ((((648 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ + (648 : K) * c₁ * c₁ * c₁ * c₁)) / (s * c₂ * c₂)), (((-(3888 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (9720 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (5832 : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * s * s)), ((((15552 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (69984 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (101088 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (46656 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * s * s * s)), (((-(46656 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (326592 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (828144 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (898128 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (349920 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * s * s * s * s))]⟩,
       ⟨5, 3, [((((108 : K) * c₁ * c₁)) / (c₂)), ((((1296 : K) * (v₁ : K) * c₁ * c₁ * c₁ + (1296 : K) * c₁ * c₁ * c₁)) / (c₂ * s)), ((((7776 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ + (27216 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ + (19440 : K) * c₁ * c₁ * c₁ * c₁)) / (c₂ * s * s)), ((((31104 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (233280 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (388800 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (186624 : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / (c₂ * s * s * s)), ((((93312 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (1213056 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (3895776 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (4735584 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (1959552 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / (c₂ * s * s * s * s))]⟩,
       ⟨5, 3, [((((8 : K) * c₁ * c₁ * s)) / ((3 : K) * c₂)), ((((32 : K) * (v₁ : K) * c₁ * c₁ * c₁ + (86 : K) * c₁ * c₁ * c₁)) / (c₂)), ((((192 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ + (1320 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ + (1128 : K) * c₁ * c₁ * c₁ * c₁)) / (c₂ * s)), ((((768 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (9648 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (23208 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (14328 : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / (c₂ * s * s)), ((((2304 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (45504 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (212832 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (311328 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (141696 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / (c₂ * s * s * s))]⟩,
       ⟨5, 5, [(((-(216 : K) * c₁ * c₁ * c₁ * s)) / (c₂ * c₂ * c₂)), (0 : K), (((-(31104 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (31104 : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / (s * c₂ * c₂ * c₂)), (0 : K), (((-(2239488 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (5038848 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (2799360 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂ * s * s * s))]⟩,
       ⟨5, 1, [((6 : K) * c₁)]⟩,
       ⟨5, 2, [((((2 : K) * c₁ * s)) / (c₂)), ((((24 : K) * (v₁ : K) * c₁ * c₁ + (24 : K) * c₁ * c₁)) / (c₂)), ((((144 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ + (504 : K) * (v₁ : K) * c₁ * c₁ * c₁ + (360 : K) * c₁ * c₁ * c₁)) / (c₂ * s)), ((((576 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ + (4320 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ + (7200 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ + (3456 : K) * c₁ * c₁ * c₁ * c₁)) / (c₂ * s * s)), ((((1728 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (22464 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (72144 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (87696 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (36288 : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / (c₂ * s * s * s))]⟩,
       ⟨5, -2, [(((c₂ * c₂)) / ((81 : K) * c₁)), ((((16 : K) * (v₁ : K) * c₂ * c₂ + (43 : K) * c₂ * c₂)) / ((108 : K) * s)), ((((8 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₂ * c₂ + (39 : K) * (v₁ : K) * c₁ * c₂ * c₂ + (31 : K) * c₁ * c₂ * c₂)) / ((9 : K) * s * s)), ((((32 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₂ * c₂ + (210 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₂ * c₂ + (259 : K) * (v₁ : K) * c₁ * c₁ * c₂ * c₂ + (81 : K) * c₁ * c₁ * c₂ * c₂)) / ((9 : K) * s * s * s)), ((((32 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₂ * c₂ + (248 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₂ * c₂ + (316 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₂ * c₂ + (100 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₂ * c₂)) / ((3 : K) * s * s * s * s))]⟩,
       ⟨5, 1, [((((9 : K) * c₁)) / ((2 : K) * s))]⟩,
       ⟨5, 0, [(1 : K), (((-(81 : K) * c₁)) / ((4 : K) * s))]⟩,
       ⟨5, 0, [(1 : K), ((((81 : K) * c₁)) / ((4 : K) * s))]⟩,
       ⟨5, 0, [(1 : K), (((-(105 : K) * c₁)) / ((4 : K) * s))]⟩,
       ⟨5, 0, [c₁, (((-(81 : K) * (v₁ : K) * c₁ * c₁)) / ((4 : K) * s)), ((((6561 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ - (6561 : K) * (v₁ : K) * c₁ * c₁ * c₁)) / ((32 : K) * s * s)), (((-(177147 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ + (531441 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ - (354294 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁)) / ((128 : K) * s * s * s)), ((((14348907 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (86093442 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (157837977 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (86093442 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / ((2048 : K) * s * s * s * s))]⟩,
       ⟨5, 0, [c₂, ((((81 : K) * (v₁ : K) * c₁ * c₂ + (162 : K) * c₁ * c₂)) / ((4 : K) * s)), ((((6561 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₂ + (32805 : K) * (v₁ : K) * c₁ * c₁ * c₂ + (39366 : K) * c₁ * c₁ * c₂)) / ((32 : K) * s * s)), ((((177147 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₂ + (1594323 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₂ + (4605822 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₂ + (4251528 : K) * c₁ * c₁ * c₁ * c₂)) / ((128 : K) * s * s * s)), ((((14348907 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₂ + (200884698 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₂ + (1018772397 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₂ + (2209731678 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₂ + (1721868840 : K) * c₁ * c₁ * c₁ * c₁ * c₂)) / ((2048 : K) * s * s * s * s))]⟩,
       ⟨1, 0, [(1 : K)]⟩,
       ⟨5, 0, [c₁, ((((81 : K) * (v₁ : K) * c₁ * c₁)) / ((4 : K) * s)), ((((6561 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ - (6561 : K) * (v₁ : K) * c₁ * c₁ * c₁)) / ((32 : K) * s * s)), ((((177147 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ - (531441 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ + (354294 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁)) / ((128 : K) * s * s * s)), ((((14348907 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (86093442 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (157837977 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (86093442 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / ((2048 : K) * s * s * s * s))]⟩,
       ⟨5, 0, [c₂, (((-(81 : K) * (v₁ : K) * c₁ * c₂ - (162 : K) * c₁ * c₂)) / ((4 : K) * s)), ((((6561 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₂ + (32805 : K) * (v₁ : K) * c₁ * c₁ * c₂ + (39366 : K) * c₁ * c₁ * c₂)) / ((32 : K) * s * s)), (((-(177147 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₂ - (1594323 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₂ - (4605822 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₂ - (4251528 : K) * c₁ * c₁ * c₁ * c₂)) / ((128 : K) * s * s * s)), ((((14348907 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₂ + (200884698 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₂ + (1018772397 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₂ + (2209731678 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₂ + (1721868840 : K) * c₁ * c₁ * c₁ * c₁ * c₂)) / ((2048 : K) * s * s * s * s))]⟩,
       ⟨1, 0, [(1 : K)]⟩,
       ⟨1, 0, [c₁]⟩,
       ⟨5, 0, [c₂, ((((105 : K) * (v₁ : K) * c₁ * c₂ + (210 : K) * c₁ * c₂)) / ((4 : K) * s)), ((((11025 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₂ + (55125 : K) * (v₁ : K) * c₁ * c₁ * c₂ + (66150 : K) * c₁ * c₁ * c₂)) / ((32 : K) * s * s)), ((((385875 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₂ + (3472875 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₂ + (10032750 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₂ + (9261000 : K) * c₁ * c₁ * c₁ * c₂)) / ((128 : K) * s * s * s)), ((((40516875 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₂ + (567236250 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₂ + (2876698125 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₂ + (6239598750 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₂ + (4862025000 : K) * c₁ * c₁ * c₁ * c₁ * c₂)) / ((2048 : K) * s * s * s * s))]⟩,
       ⟨5, 0, [(1 : K), (((-(315 : K) * (v₁ : K) * c₁ - (315 : K) * c₁)) / ((4 : K) * s)), ((((99225 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ + (165375 : K) * (v₁ : K) * c₁ * c₁ + (66150 : K) * c₁ * c₁)) / ((32 : K) * s * s)), (((-(10418625 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ - (20837250 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ - (12733875 : K) * (v₁ : K) * c₁ * c₁ * c₁ - (2315250 : K) * c₁ * c₁ * c₁)) / ((128 : K) * s * s * s)), ((((3281866875 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ + (6563733750 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ + (4011170625 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ + (729303750 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁)) / ((2048 : K) * s * s * s * s))]⟩,
       ⟨5, 1, [((((4 : K) * c₁ * s)) / (c₂)), (((-(33 : K) * (v₁ : K) * c₁ * c₁ - (33 : K) * c₁ * c₁)) / (c₂)), ((((1089 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ - (927 : K) * (v₁ : K) * c₁ * c₁ * c₁ - (2016 : K) * c₁ * c₁ * c₁)) / ((8 : K) * c₂ * s)), (((-(11979 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ + (66528 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ - (166869 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ - (245376 : K) * c₁ * c₁ * c₁ * c₁)) / ((32 : K) * c₂ * s * s)), ((((395307 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (5181462 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (36058581 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (7130646 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (34504704 : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / ((512 : K) * c₂ * s * s * s))]⟩,
       ⟨5, 1, [((4 : K) * s), ((129 : K) * (v₁ : K) * c₁ + (129 : K) * c₁), ((((16641 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ + (43299 : K) * (v₁ : K) * c₁ * c₁ + (26658 : K) * c₁ * c₁)) / ((8 : K) * s)), ((((715563 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ + (3438882 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ + (5103801 : K) * (v₁ : K) * c₁ * c₁ * c₁ + (2380482 : K) * c₁ * c₁ * c₁)) / ((32 : K) * s * s)), ((((92307627 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ + (702616302 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ + (1846670049 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ + (2044796454 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ + (808435080 : K) * c₁ * c₁ * c₁ * c₁)) / ((512 : K) * s * s * s))]⟩,
       ⟨5, 3, [(((-(8 : K) * c₁ * s * s)) / (c₂)), (((-(354 : K) * (v₁ : K) * c₁ * c₁ * s - (354 : K) * c₁ * c₁ * s)) / (c₂)), (((-(31329 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ - (76131 : K) * (v₁ : K) * c₁ * c₁ * c₁ - (44802 : K) * c₁ * c₁ * c₁)) / ((4 : K) * c₂)), (((-(1848411 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ - (7929954 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ - (10705833 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ - (4624290 : K) * c₁ * c₁ * c₁ * c₁)) / ((16 : K) * c₂ * s)), (((-(327168747 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (2152866222 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (4954047777 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (4852227942 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (1723877640 : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / ((256 : K) * c₂ * s * s))]⟩,
       ⟨5, 2, [((((81 : K) * c₁ * c₁)) / (c₂ * c₂)), ((((2673 : K) * (v₁ : K) * c₁ * c₁ * c₁ - (3888 : K) * c₁ * c₁ * c₁)) / ((4 : K) * s * c₂ * c₂)), ((((88209 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ - (694737 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ + (279936 : K) * c₁ * c₁ * c₁ * c₁)) / ((32 : K) * c₂ * c₂ * s * s)), ((((970299 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (18692289 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (57472902 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (8957952 : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / ((128 : K) * c₂ * c₂ * s * s * s)), ((((32019867 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (1140542370 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (9346562217 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (16300196514 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (1074954240 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / ((2048 : K) * c₂ * c₂ * s * s * s * s))]⟩,
       ⟨5, 2, [((((81 : K) * c₁)) / (c₂)), (((-(10449 : K) * (v₁ : K) * c₁ * c₁ - (17010 : K) * c₁ * c₁)) / ((4 : K) * c₂ * s)), ((((1347921 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ + (5013333 : K) * (v₁ : K) * c₁ * c₁ * c₁ + (4728294 : K) * c₁ * c₁ * c₁)) / ((32 : K) * c₂ * s * s)), (((-(57960603 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ - (363656547 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ - (771338862 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ - (551736360 : K) * c₁ * c₁ * c₁ * c₁)) / ((128 : K) * c₂ * s * s * s)), ((((7476917787 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (69479935866 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (245462491773 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (390075966270 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (234510767784 : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / ((2048 : K) * c₂ * s * s * s * s))]⟩,
       ⟨5, 3, [(((-(9 : K) * c₁ * c₁)) / (c₂ * c₂)), ((((3267 : K) * (v₁ : K) * c₁ * c₁ * c₁ + (3267 : K) * c₁ * c₁ * c₁)) / ((4 : K) * s * c₂ * c₂)), (((-(1185921 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ - (2084535 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ - (898614 : K) * c₁ * c₁ * c₁ * c₁)) / ((32 : K) * c₂ * c₂ * s * s)), ((((143496441 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (326196882 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (242907579 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (60207138 : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / ((128 : K) * c₂ * c₂ * s * s * s)), (((-(52089208083 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (132640520166 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (125054569737 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (53992621494 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (9489363840 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / ((2048 : K) * c₂ * c₂ * s * s * s * s))]⟩,
       ⟨5, 5, [((((18 : K) * c₁ * c₁ * c₁ * s)) / (c₂ * c₂ * c₂)), ((((81 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ + (81 : K) * c₁ * c₁ * c₁ * c₁)) / ((2 : K) * c₂ * c₂ * c₂)), ((((729 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (121419 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (120690 : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / ((16 : K) * s * c₂ * c₂ * c₂)), ((((2187 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (1086210 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (8779833 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (7695810 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / ((64 : K) * s * s * c₂ * c₂ * c₂)), ((((19683 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (19512414 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (1895482377 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (5944305366 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (4068315720 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / ((1024 : K) * c₂ * c₂ * c₂ * s * s * s))]⟩,
       ⟨1, 3, [(((-(9 : K) * c₁ * c₁)) / (c₂ * c₂))]⟩,
       ⟨5, 7, [(((-(1458 : K) * c₁ * c₁ * c₁ * c₁ * s)) / (c₂ * c₂ * c₂ * c₂)), ((((87480 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (146529 : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / ((2 : K) * c₂ * c₂ * c₂ * c₂)), (((-(5248800 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (25253289 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (24787458 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / ((8 : K) * s * c₂ * c₂ * c₂ * c₂)), ((((209952000 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (1975385880 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (4384119249 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (3006105858 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / ((32 : K) * s * s * c₂ * c₂ * c₂ * c₂)), (((-(12597120000 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (194845953600 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (775943285049 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (1250697481245 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (719765149014 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / ((256 : K) * s * s * s * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨3, 7, [(((-(1458 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s)) / (c₂ * c₂ * c₂ * c₂ * c₂)), ((((205578 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (264627 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / ((2 : K) * c₂ * c₂ * c₂ * c₂ * c₂)), (((-(28986498 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (62277012 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (38073483 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / ((8 : K) * s * c₂ * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨3, 10, [((((7617321 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (7617321 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂ * c₂ * c₂)), (((-(1165450113 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (2650296267 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (1484846154 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / ((4 : K) * s * c₂ * c₂ * c₂ * c₂ * c₂)), ((((178313867289 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (610121902932 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (825412903560 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (393604867917 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / ((32 : K) * s * s * c₂ * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 9, [(((-(2916 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s)) / (c₂ * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨3, 7, [(((-(1458 : K) * c₁ * c₁ * c₁ * c₁ * s)) / (c₂ * c₂ * c₂ * c₂)), ((((323676 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (382725 : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / ((2 : K) * c₂ * c₂ * c₂ * c₂)), (((-(71856072 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (162365067 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (95291964 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / ((8 : K) * s * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨3, 7, [(((-(1458 : K) * c₁ * c₁ * c₁ * c₁ * s)) / (c₂ * c₂ * c₂ * c₂)), ((((323676 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (382725 : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / ((2 : K) * c₂ * c₂ * c₂ * c₂)), (((-(71856072 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (162365067 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (95291964 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / ((8 : K) * s * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨3, 3, [((((10449 : K) * (v₁ : K) * c₁ * c₁ + (10449 : K) * c₁ * c₁)) / ((2 : K) * s)), ((((1347921 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ + (3104082 : K) * (v₁ : K) * c₁ * c₁ * c₁ + (1756161 : K) * c₁ * c₁ * c₁)) / ((8 : K) * s * s)), ((((173881809 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ + (950002182 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ + (1499577786 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ + (723457413 : K) * c₁ * c₁ * c₁ * c₁)) / ((64 : K) * s * s * s))]⟩,
       ⟨1, 2, [(-(2 : K) * s)]⟩,
       ⟨3, 0, [(((-c₂)) / (c₁)), ((((81 : K) * (v₁ : K) * c₂ + (81 : K) * c₂)) / ((2 : K) * s)), (((-(13122 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₂ - (32805 : K) * (v₁ : K) * c₁ * c₂ - (19683 : K) * c₁ * c₂)) / ((16 : K) * s * s))]⟩,
       ⟨1, -3, [((((2 : K) * s)) / ((10449 : K) * ((v₁ : K) + (1 : K)) * c₁ * c₁))]⟩,
       ⟨1, -2, [(((-(1 : K))) / ((2 : K) * s))]⟩,
       ⟨3, 0, [(((-c₁)) / (c₂)), (((-(81 : K) * (v₁ : K) * c₁ * c₁ - (81 : K) * c₁ * c₁)) / ((2 : K) * c₂ * s)), (((-(13122 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ - (19683 : K) * (v₁ : K) * c₁ * c₁ * c₁ - (6561 : K) * c₁ * c₁ * c₁)) / ((16 : K) * c₂ * s * s))]⟩,
       ⟨⟨1, -3, [((((8 : K) * s)) / ((3483 : K) * ((v₁ : K) + (1 : K)) * c₁ * c₁))]⟩, ⟨1, -1, [(((-(3 : K) * c₁)) / (s))]⟩, ⟨1, -2, [((((8 : K) * s * s)) / ((10449 : K) * c₂ * ((v₁ : K) + (1 : K)) * c₁ * c₁))]⟩, ⟨1, 0, [(((-c₁)) / (c₂))]⟩⟩,
       ⟨⟨3, 3, [((((10449 : K) * (v₁ : K) * c₁ * c₁ + (10449 : K) * c₁ * c₁)) / ((2 : K) * s)), ((((1347921 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ + (3104082 : K) * (v₁ : K) * c₁ * c₁ * c₁ + (1756161 : K) * c₁ * c₁ * c₁)) / ((8 : K) * s * s)), ((((173881809 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ + (950002182 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ + (1499577786 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ + (723457413 : K) * c₁ * c₁ * c₁ * c₁)) / ((64 : K) * s * s * s))]⟩, ⟨3, 1, [(((-(129 : K) * (v₁ : K) * c₁ * c₁ * c₂ - (129 : K) * c₁ * c₁ * c₂)) / ((2 : K) * s)), (((-(43731 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₂ - (102951 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₂ - (59220 : K) * c₁ * c₁ * c₁ * c₂)) / ((8 : K) * s * s)), (((-(14824809 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₂ - (57122658 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₂ - (72083898 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₂ - (29786049 : K) * c₁ * c₁ * c₁ * c₁ * c₂)) / ((64 : K) * s * s * s))]⟩, ⟨3, 2, [((((81 : K) * c₁)) / (c₂ * c₂)), (((-(972 : K) * (v₁ : K) * c₁ * c₁ - (972 : K) * c₁ * c₁)) / (s * c₂ * c₂)), ((((5832 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ + (14580 : K) * (v₁ : K) * c₁ * c₁ * c₁ + (8748 : K) * c₁ * c₁ * c₁)) / (c₂ * c₂ * s * s))]⟩, ⟨3, 0, [(((-c₁)) / (c₂)), (((-(81 : K) * (v₁ : K) * c₁ * c₁ - (81 : K) * c₁ * c₁)) / ((2 : K) * c₂ * s)), (((-(13122 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ - (19683 : K) * (v₁ : K) * c₁ * c₁ * c₁ - (6561 : K) * c₁ * c₁ * c₁)) / ((16 : K) * c₂ * s * s))]⟩⟩,
       ⟨⟨1, 2, [(-(2 : K) * s)]⟩, ⟨1, 3, [(-(9 : K) * c₁)]⟩, ⟨1, 2, [((((2 : K) * s)) / (c₂))]⟩, ⟨1, 3, [((((9 : K) * c₁)) / (c₂))]⟩⟩⟩ := by
  dsimp (config := { zeta := true, beta := true, iota := true, proj := true }) only [B1StepStgCond]
  try generalize h__d2 : (((152 : K) * (s * s)) - (81 : K)) = d__2 at *
  try generalize h__d3 : (((36 : K) * s) + (19 : K)) = d__3 at *
  try generalize h__d1 : ((v₁ : K) + (1 : K)) = d__1 at *
  try generalize h__d4 : (s + (1 : K)) = d__4 at *
  try generalize h__d5 : (s - (2 : K)) = d__5 at *
  try generalize h__d6 : (s - (3 : K)) = d__6 at *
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
      ⟨by b1_om, by b1_om, by b1_om, by b1_zto, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (7617321 : K) ≠ 0)) hv_nz1) hc1) hc1) hc1) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2) hc2) hc2))⟩, by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp⟩,
     ⟨⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (1458 : K) ≠ 0)) hs) hc1) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (1458 : K) ≠ 0)) hs) hc1) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (1458 : K) ≠ 0)) hs) hc1) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (10449 : K) ≠ 0)) hv_nz1) hc1) hc1) (mul_ne_zero ((by norm_num : (2 : K) ≠ 0)) hs)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal mul_ne_zero ((by norm_num : (-2 : K) ≠ 0)) hs, by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero ((by norm_num : (-1 : K) ≠ 0)) hc2) (hc1)), by b1_om, by b1_om, by b1_eq⟩,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp⟩⟩

set_option linter.unusedVariables false in
set_option maxHeartbeats 2400000 in
private theorem cHA_Bp_eq2_R2_cond {K : Type u} [Field K] [CharZero K]
    (v₁ v₂ v₃ : ℤ) {c₁ c₂ s : K}
    (hc1 : c₁ ≠ 0) (hc2 : c₂ ≠ 0) (hs : s ≠ 0)
    (hv1 : v₁ ≤ -2)
    (hv2 : v₂ = -v₁ - 2)
    (hv3 : v₃ = 3 * v₁ + 3)
    (hv_nz1 : ((v₁ : K) + (1 : K)) ≠ 0)
    (hs_nz1 : (((152 : K) * (s * s)) - (81 : K)) ≠ 0)
    (hs_nz2 : (((36 : K) * s) + (19 : K)) ≠ 0)
    (hs_nz3 : (s + (1 : K)) ≠ 0)
    (hs_nz4 : (s - (2 : K)) ≠ 0)
    (hs_nz5 : (s - (3 : K)) ≠ 0) :
    B1StepStgCond ⟨.XE (.TL), .XR, .XE (.TL), .XL, .XL, .XE (.TR), .XL, .XR, .XR, .XR, .XE (.TE 2), .XL, .XL, .XE (.TR), .XL, .XE (.TL)⟩ (v₁) (-v₁ - 2) (3 * v₁ + 3) (c₁) c₂
      ⟨(-v₃), 0, (-v₂), (-v₂ + v₃ - 1)⟩ ⟨(-v₁ - 1), (v₁ + v₂ - v₃ + 2), (-v₁ - 2 * v₂ + v₃ - 2), (v₁ - v₂)⟩ ⟨(-v₃), (v₁ + v₂ - v₃ + 2), (-2 * v₂ - 1), (v₁ - v₂)⟩
      ⟨⟨3, 0, [(-(2 : K))]⟩, ⟨2, 1, [(-(2 : K) * c₁)]⟩, ⟨5, 0, [(((1 : K)) / (c₂))]⟩, ⟨5, 1, [((c₁) / (c₂))]⟩⟩
      ⟨⟨3, 3, [((((10449 : K) * (v₁ : K) * c₁ * c₁ + (10449 : K) * c₁ * c₁)) / ((2 : K) * s)), ((((1347921 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ + (3104082 : K) * (v₁ : K) * c₁ * c₁ * c₁ + (1756161 : K) * c₁ * c₁ * c₁)) / ((8 : K) * s * s)), ((((173881809 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ + (950002182 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ + (1499577786 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ + (723457413 : K) * c₁ * c₁ * c₁ * c₁)) / ((64 : K) * s * s * s))]⟩, ⟨3, 1, [(((-(129 : K) * (v₁ : K) * c₁ * c₁ * c₂ - (129 : K) * c₁ * c₁ * c₂)) / ((2 : K) * s)), (((-(43731 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₂ - (102951 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₂ - (59220 : K) * c₁ * c₁ * c₁ * c₂)) / ((8 : K) * s * s)), (((-(14824809 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₂ - (57122658 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₂ - (72083898 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₂ - (29786049 : K) * c₁ * c₁ * c₁ * c₁ * c₂)) / ((64 : K) * s * s * s))]⟩, ⟨3, 2, [((((81 : K) * c₁)) / (c₂ * c₂)), (((-(972 : K) * (v₁ : K) * c₁ * c₁ - (972 : K) * c₁ * c₁)) / (s * c₂ * c₂)), ((((5832 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ + (14580 : K) * (v₁ : K) * c₁ * c₁ * c₁ + (8748 : K) * c₁ * c₁ * c₁)) / (c₂ * c₂ * s * s))]⟩, ⟨3, 0, [(((-c₁)) / (c₂)), (((-(81 : K) * (v₁ : K) * c₁ * c₁ - (81 : K) * c₁ * c₁)) / ((2 : K) * c₂ * s)), (((-(13122 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ - (19683 : K) * (v₁ : K) * c₁ * c₁ * c₁ - (6561 : K) * c₁ * c₁ * c₁)) / ((16 : K) * c₂ * s * s))]⟩⟩
      ⟨⟨3, 0, [(-(3 : K)), ((((78 : K) * (v₁ : K) * c₁ + (78 : K) * c₁)) / (s)), (((-(630 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ - (72 : K) * (v₁ : K) * c₁ * c₁ * s - (1026 : K) * (v₁ : K) * c₁ * c₁ - (72 : K) * c₁ * c₁ * s - (396 : K) * c₁ * c₁)) / (s * s))]⟩, ⟨3, -1, [(((-c₂)) / ((2 : K))), ((((7 : K) * (v₁ : K) * c₁ * c₂ + (4 : K) * c₁ * c₂)) / (s)), ((((15 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₂ - (12 : K) * (v₁ : K) * c₁ * c₁ * c₂ * s + (129 : K) * (v₁ : K) * c₁ * c₁ * c₂ - (12 : K) * c₁ * c₁ * c₂ * s + (114 : K) * c₁ * c₁ * c₂)) / (s * s))]⟩, ⟨3, 1, [(((-(6 : K) * c₁)) / (c₂ * c₂))]⟩, ⟨3, 0, [(((-c₁)) / (c₂)), (((-(12 : K) * (v₁ : K) * c₁ * c₁ - (12 : K) * c₁ * c₁)) / (c₂ * s)), (((-(72 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ - (108 : K) * (v₁ : K) * c₁ * c₁ * c₁ - (36 : K) * c₁ * c₁ * c₁)) / (c₂ * s * s))]⟩⟩
      ⟨(-v₃), (v₂ + 1), (v₁ - v₂ - v₃ + 1), (v₁ + 1)⟩ ⟨(-v₁ - 1), (2 * v₂ + 2), (-3 * v₂ - 2), (v₁ - v₂)⟩ ⟨(-v₁ - v₂ - 2), (v₁ - v₃ + 1), (-v₁ - 2 * v₂ + v₃ - 2), (v₁ - v₂)⟩
      ⟨⟨3, 1, [(((-(2 : K) * c₁)) / (c₂))]⟩,
       ⟨3, 3, [(((-(10449 : K) * (v₁ : K) * c₁ * c₁ * c₁ - (10449 : K) * c₁ * c₁ * c₁)) / ((2 : K) * c₂ * s)), (((-(3040659 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ - (6489558 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ - (3448899 : K) * c₁ * c₁ * c₁ * c₁)) / ((8 : K) * c₂ * s * s)), (((-(884831769 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (3078010044 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (3622743630 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (1429565355 : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / ((64 : K) * c₂ * s * s * s))]⟩,
       ⟨3, 0, [((((3 : K) * c₁)) / (c₂)), (((-(42 : K) * (v₁ : K) * c₁ * c₁ - (42 : K) * c₁ * c₁)) / (c₂ * s)), (((-(90 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ + (72 : K) * (v₁ : K) * c₁ * c₁ * c₁ * s - (522 : K) * (v₁ : K) * c₁ * c₁ * c₁ + (72 : K) * c₁ * c₁ * c₁ * s - (432 : K) * c₁ * c₁ * c₁)) / (c₂ * s * s))]⟩,
       ⟨1, 3, [(((-(10449 : K) * (v₁ : K) * c₁ * c₁ - (10449 : K) * c₁ * c₁)) / (s))]⟩,
       ⟨1, 0, [(((-(3 : K))) / (c₂))]⟩,
       ⟨3, 2, [((((162 : K) * c₁ * c₁)) / (c₂ * c₂ * c₂))]⟩,
       ⟨3, 2, [(((-(6 : K) * c₁ * c₁)) / (c₂ * c₂ * c₂)), ((((162 : K) * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂))]⟩,
       ⟨3, 0, [(((c₁ * c₁)) / (c₂ * c₂)), ((((105 : K) * (v₁ : K) * c₁ * c₁ * c₁ + (105 : K) * c₁ * c₁ * c₁)) / ((2 : K) * s * c₂ * c₂)), ((((22050 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ + (36963 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ + (14913 : K) * c₁ * c₁ * c₁ * c₁)) / ((16 : K) * c₂ * c₂ * s * s))]⟩,
       ⟨3, 4, [((((31347 : K) * (v₁ : K) * c₁ * c₁ * c₁ + (31347 : K) * c₁ * c₁ * c₁)) / (c₂ * s)), ((((783675 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ + (2792070 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ + (2008395 : K) * c₁ * c₁ * c₁ * c₁)) / ((4 : K) * c₂ * s * s)), (((-(108805437 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (24074496 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s + (625670082 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (48148992 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s + (1941413022 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (24074496 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s + (1206937503 : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / ((32 : K) * c₂ * s * s * s))]⟩,
       ⟨1, 1, [(((-(3 : K) * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂))]⟩,
       ⟨1, 4, [(((-(10449 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (10449 : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / (s * c₂ * c₂))]⟩,
       ⟨3, 2, [(((-(10449 : K) * (v₁ : K) * c₁ * c₁ * c₁ - (10449 : K) * c₁ * c₁ * c₁)) / ((2 : K) * s)), (((-(2455515 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ - (5570046 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ - (3114531 : K) * c₁ * c₁ * c₁ * c₁)) / ((8 : K) * s * s)), (((-(534246921 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (8024832 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s - (2060279388 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (16049664 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s - (2658632382 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (8024832 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s - (1132599915 : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / ((64 : K) * s * s * s))]⟩,
       ⟨3, 2, [(((-(387 : K) * (v₁ : K) * c₁ * c₁ * c₁ - (387 : K) * c₁ * c₁ * c₁)) / ((2 : K) * s)), (((-(90945 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ - (41796 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * s - (228357 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ - (41796 : K) * c₁ * c₁ * c₁ * c₁ * s - (137412 : K) * c₁ * c₁ * c₁ * c₁)) / ((8 : K) * s * s)), (((-(19786923 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (19941336 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s - (86674374 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (45154800 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s - (120927006 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (25213464 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s - (54039555 : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / ((64 : K) * s * s * s))]⟩,
       ⟨3, 4, [((((31347 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (31347 : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / (s * c₂ * c₂ * c₂)), ((((7366545 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (15957810 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (8591265 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / ((4 : K) * s * s * c₂ * c₂ * c₂)), ((((1602740763 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (24074496 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s + (5827244004 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (48148992 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s + (7209922266 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (24074496 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s + (2985419025 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / ((32 : K) * c₂ * c₂ * c₂ * s * s * s))]⟩,
       ⟨1, 4, [(((-(10449 : K) * (v₁ : K) * c₁ * c₁ * c₁ - (10449 : K) * c₁ * c₁ * c₁)) / (s))]⟩,
       ⟨1, 1, [(((-(3 : K) * c₁)) / (c₂))]⟩,
       ⟨3, -2, [(((c₂ * c₂ * c₂)) / ((162 : K) * c₁ * c₁)), ((((4 : K) * c₂ * c₂ * c₂ * s + (3 : K) * c₂ * c₂ * c₂)) / ((24 : K) * c₁ * s)), (((c₂ * c₂ * c₂)) / (s))]⟩,
       ⟨3, -2, [(((-c₂)) / ((6 : K))), (((-(35 : K) * (v₁ : K) * c₁ * c₂ - (39 : K) * c₁ * c₂)) / ((4 : K) * s)), (((-(7350 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₂ - (14001 : K) * (v₁ : K) * c₁ * c₁ * c₂ - (6651 : K) * c₁ * c₁ * c₂)) / ((32 : K) * s * s))]⟩,
       ⟨1, 0, [(1 : K)]⟩,
       ⟨3, 0, [(1 : K), ((((108 : K) * c₁ * s + (81 : K) * c₁)) / ((4 : K) * s)), ((((162 : K) * c₁ * c₁)) / (s))]⟩,
       ⟨3, 0, [(1 : K), (((-(27 : K) * c₁ * s + (6 : K) * c₁)) / (s)), (((-(162 : K) * c₁ * c₁)) / (s))]⟩,
       ⟨1, 0, [c₁]⟩,
       ⟨1, 0, [c₂]⟩,
       ⟨1, 0, [(1 : K)]⟩,
       ⟨3, 0, [c₁, ((((108 : K) * (v₁ : K) * c₁ * c₁ * s + (81 : K) * (v₁ : K) * c₁ * c₁)) / ((4 : K) * s)), ((((11664 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * s * s + (17496 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * s + (6561 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ - (11664 : K) * (v₁ : K) * c₁ * c₁ * c₁ * s * s - (12312 : K) * (v₁ : K) * c₁ * c₁ * c₁ * s - (6561 : K) * (v₁ : K) * c₁ * c₁ * c₁)) / ((32 : K) * s * s))]⟩,
       ⟨3, 0, [c₂, (((-(108 : K) * (v₁ : K) * c₁ * c₂ * s - (81 : K) * (v₁ : K) * c₁ * c₂ - (216 : K) * c₁ * c₂ * s - (162 : K) * c₁ * c₂)) / ((4 : K) * s)), ((((11664 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₂ * s * s + (17496 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₂ * s + (6561 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₂ + (58320 : K) * (v₁ : K) * c₁ * c₁ * c₂ * s * s + (82296 : K) * (v₁ : K) * c₁ * c₁ * c₂ * s + (32805 : K) * (v₁ : K) * c₁ * c₁ * c₂ + (69984 : K) * c₁ * c₁ * c₂ * s * s + (94608 : K) * c₁ * c₁ * c₂ * s + (39366 : K) * c₁ * c₁ * c₂)) / ((32 : K) * s * s))]⟩,
       ⟨1, 0, [(1 : K)]⟩,
       ⟨3, 0, [c₁, (((-(27 : K) * (v₁ : K) * c₁ * c₁ * s + (6 : K) * (v₁ : K) * c₁ * c₁)) / (s)), ((((729 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * s * s - (324 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * s + (36 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ - (729 : K) * (v₁ : K) * c₁ * c₁ * c₁ * s * s - (36 : K) * (v₁ : K) * c₁ * c₁ * c₁)) / ((2 : K) * s * s))]⟩,
       ⟨3, 0, [c₂, ((((27 : K) * (v₁ : K) * c₁ * c₂ * s - (6 : K) * (v₁ : K) * c₁ * c₂ + (54 : K) * c₁ * c₂ * s - (12 : K) * c₁ * c₂)) / (s)), ((((729 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₂ * s * s - (324 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₂ * s + (36 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₂ + (3645 : K) * (v₁ : K) * c₁ * c₁ * c₂ * s * s - (1296 : K) * (v₁ : K) * c₁ * c₁ * c₂ * s + (180 : K) * (v₁ : K) * c₁ * c₁ * c₂ + (4374 : K) * c₁ * c₁ * c₂ * s * s - (1296 : K) * c₁ * c₁ * c₂ * s + (216 : K) * c₁ * c₁ * c₂)) / ((2 : K) * s * s))]⟩,
       ⟨1, 0, [(1 : K)]⟩,
       ⟨1, 0, [(((-(3 : K) * c₁)) / (c₂))]⟩,
       ⟨1, 3, [(((-(10449 : K) * (v₁ : K) * c₁ * c₁ - (10449 : K) * c₁ * c₁)) / (s))]⟩,
       ⟨1, 4, [(((-(31347 : K) * (v₁ : K) * c₁ * c₁ * c₁ - (31347 : K) * c₁ * c₁ * c₁)) / (c₂ * s))]⟩,
       ⟨3, 2, [((((162 : K) * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂)), ((((8748 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * s + (6561 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁)) / ((2 : K) * s * c₂ * c₂ * c₂)), ((((944784 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s + (1417176 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s + (531441 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (944784 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (997272 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s - (531441 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / ((16 : K) * s * s * c₂ * c₂ * c₂))]⟩,
       ⟨3, 2, [((((162 : K) * c₁ * c₁)) / (c₂ * c₂)), (((-(8748 : K) * (v₁ : K) * c₁ * c₁ * c₁ * s - (6561 : K) * (v₁ : K) * c₁ * c₁ * c₁ - (17496 : K) * c₁ * c₁ * c₁ * s - (13122 : K) * c₁ * c₁ * c₁)) / ((2 : K) * s * c₂ * c₂)), ((((944784 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * s * s + (1417176 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * s + (531441 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ + (4723920 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * s * s + (6665976 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * s + (2657205 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ + (5668704 : K) * c₁ * c₁ * c₁ * c₁ * s * s + (7663248 : K) * c₁ * c₁ * c₁ * c₁ * s + (3188646 : K) * c₁ * c₁ * c₁ * c₁)) / ((16 : K) * c₂ * c₂ * s * s))]⟩,
       ⟨1, 0, [(((c₁ * c₁)) / (c₂ * c₂))]⟩,
       ⟨3, 2, [(((-(6 : K) * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂ * c₂)), (((-(162 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s - (279 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (162 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s - (243 : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / (s * c₂ * c₂ * c₂ * c₂)), (((-(17496 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (60264 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s - (51894 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (52488 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (112752 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s - (69849 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (34992 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (52488 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s - (19683 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / ((8 : K) * s * s * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨3, 2, [(((-(6 : K) * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂)), ((((162 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * s - (36 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ + (162 : K) * c₁ * c₁ * c₁ * c₁ * s)) / (s * c₂ * c₂ * c₂)), (((-(2187 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s + (972 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s - (108 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (2187 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s + (972 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s + (108 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / (s * s * c₂ * c₂ * c₂))]⟩,
       ⟨1, 6, [((((1417176 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s + (747954 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (1417176 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s + (747954 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / (s * c₂ * c₂ * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 3, [(((-(486 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 6, [((((5078214 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (5078214 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / (s * c₂ * c₂ * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 6, [(((-(188082 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (188082 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / (s * c₂ * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 3, [(((-(486 : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 3, [(((-(486 : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 3, [((((10449 : K) * (v₁ : K) * c₁ * c₁ + (10449 : K) * c₁ * c₁)) / (s))]⟩,
       ⟨1, 3, [(((-(387 : K) * (v₁ : K) * c₁ * c₂ - (387 : K) * c₁ * c₂)) / (s))]⟩,
       ⟨1, 0, [(((-c₂)) / (c₁))]⟩,
       ⟨1, -3, [((s) / ((10449 : K) * ((v₁ : K) + (1 : K)) * c₁ * c₁))]⟩,
       ⟨1, -3, [(((-s)) / ((387 : K) * c₁ * c₂ * ((v₁ : K) + (1 : K))))]⟩,
       ⟨1, 0, [(((-c₁)) / (c₂))]⟩,
       ⟨⟨1, 0, [(-(1 : K))]⟩, ⟨1, 1, [((((27 : K) * c₁ * c₁)) / (c₂))]⟩, ⟨1, -3, [(((-s)) / ((3483 : K) * c₂ * ((v₁ : K) + (1 : K)) * c₁ * c₁))]⟩, ⟨1, -2, [((s) / ((129 : K) * ((v₁ : K) + (1 : K)) * c₂ * c₂))]⟩⟩,
       ⟨⟨1, 3, [((((10449 : K) * (v₁ : K) * c₁ * c₁ + (10449 : K) * c₁ * c₁)) / (s))]⟩, ⟨1, 1, [(((-(129 : K) * (v₁ : K) * c₁ * c₂ * c₂ - (129 : K) * c₁ * c₂ * c₂)) / ((2 : K) * s))]⟩, ⟨1, 2, [((((162 : K) * c₁ * c₁)) / (c₂ * c₂ * c₂))]⟩, ⟨1, 0, [(((-c₁)) / (c₂))]⟩⟩,
       ⟨⟨1, 3, [(((-(387 : K) * (v₁ : K) * c₁ * c₂ - (387 : K) * c₁ * c₂)) / (s))]⟩, ⟨1, 1, [((((129 : K) * (v₁ : K) * c₁ * c₂ * c₂ + (129 : K) * c₁ * c₂ * c₂)) / ((2 : K) * s))]⟩, ⟨1, 2, [((((6 : K) * c₁)) / (c₂ * c₂))]⟩, ⟨1, 0, [(((-c₁)) / (c₂))]⟩⟩⟩ := by
  dsimp (config := { zeta := true, beta := true, iota := true, proj := true }) only [B1StepStgCond]
  try generalize h__d2 : (((152 : K) * (s * s)) - (81 : K)) = d__2 at *
  try generalize h__d3 : (((36 : K) * s) + (19 : K)) = d__3 at *
  try generalize h__d1 : ((v₁ : K) + (1 : K)) = d__1 at *
  try generalize h__d4 : (s + (1 : K)) = d__4 at *
  try generalize h__d5 : (s - (2 : K)) = d__5 at *
  try generalize h__d6 : (s - (3 : K)) = d__6 at *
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
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-387 : K) ≠ 0)) hv_nz1) hc1) hc1) hc1) (mul_ne_zero ((by norm_num : (2 : K) ≠ 0)) hs))⟩, by b1_jp,
      (by b1_om), by b1_jp⟩,
     ⟨⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (31347 : K) ≠ 0)) hv_nz1) hc1) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (hs) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (31347 : K) ≠ 0)) hv_nz1) hc1) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (hs) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (31347 : K) ≠ 0)) hv_nz1) hc1) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (hs) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (31347 : K) ≠ 0)) hv_nz1) hc1) hc1) hc1) (mul_ne_zero (hc2) hs)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (31347 : K) ≠ 0)) hv_nz1) hc1) hc1) hc1) (mul_ne_zero (hc2) hs)), by b1_om, by b1_om, by b1_eq⟩,
      by b1_jp,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (hc1) hc1) (mul_ne_zero (hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩⟩,
     ⟨by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev⟩,
     ⟨by b1_jp, (by b1_om), by b1_jp, by b1_jp,
      by b1_jp, (by b1_om), by b1_jp,
      by b1_jp, by b1_jp, (by b1_om), by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_zto, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (39366 : K) ≠ 0)) hv_nz1) hc1) hc1) hc1) hc1) hc1) hc1) hc1) hc1) hs_nz2) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hs) hc2) hc2) hc2) hc2) hc2) hc2))⟩, by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-188082 : K) ≠ 0)) hv_nz1) hc1) hc1) hc1) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hs) hc2) hc2) hc2) hc2) hc2))⟩, by b1_jp,
      (by b1_om), by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-486 : K) ≠ 0)) hc1) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2) hc2) hc2))⟩, by b1_jp⟩,
     ⟨⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (486 : K) ≠ 0)) hc1) hc1) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (486 : K) ≠ 0)) hc1) hc1) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (486 : K) ≠ 0)) hc1) hc1) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (10449 : K) ≠ 0)) hv_nz1) hc1) hc1) (hs)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-387 : K) ≠ 0)) hc1) hc2) hv_nz1) (hs)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero ((by norm_num : (-1 : K) ≠ 0)) hc2) (hc1)), by b1_om, by b1_om, by b1_eq⟩,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp⟩⟩

set_option linter.unusedVariables false in
set_option maxHeartbeats 2400000 in
private theorem cHA_Bp_eq2_R3_cond {K : Type u} [Field K] [CharZero K]
    (v₁ v₂ v₃ : ℤ) {c₁ c₂ s : K}
    (hc1 : c₁ ≠ 0) (hc2 : c₂ ≠ 0) (hs : s ≠ 0)
    (hv1 : v₁ ≤ -2)
    (hv2 : v₂ = -v₁ - 2)
    (hv3 : v₃ = 3 * v₁ + 3)
    (hv_nz1 : ((v₁ : K) + (1 : K)) ≠ 0)
    (hs_nz1 : (((152 : K) * (s * s)) - (81 : K)) ≠ 0)
    (hs_nz2 : (((36 : K) * s) + (19 : K)) ≠ 0)
    (hs_nz3 : (s + (1 : K)) ≠ 0)
    (hs_nz4 : (s - (2 : K)) ≠ 0)
    (hs_nz5 : (s - (3 : K)) ≠ 0) :
    B1StepStgCond ⟨.XE (.TL), .XR, .XE (.TL), .XL, .XL, .XE (.TR), .XL, .XE (.TE 0), .XL, .XL, .XE (.TE 0), .XL, .XR, .XL, .XL, .XL⟩ (v₁) (-v₁ - 2) (3 * v₁ + 3) (c₁) c₂
      ⟨(-v₃), (v₂ + 1), (v₁ - v₂ - v₃ + 1), (v₁ + 1)⟩ ⟨(v₁ - 2 * v₃ + 1), (2 * v₁ - 2 * v₃ + 2), (-v₂), (v₁ - v₂)⟩ ⟨(-v₃), (v₁ - v₃ + 1), (-v₂), (v₁ - v₂)⟩
      ⟨⟨1, 0, [(-(1 : K))]⟩, ⟨1, 1, [((((27 : K) * c₁ * c₁)) / (c₂))]⟩, ⟨1, -3, [(((-s)) / ((3483 : K) * c₂ * ((v₁ : K) + (1 : K)) * c₁ * c₁))]⟩, ⟨1, -2, [((s) / ((129 : K) * ((v₁ : K) + (1 : K)) * c₂ * c₂))]⟩⟩
      ⟨⟨1, -3, [((((8 : K) * s)) / ((3483 : K) * ((v₁ : K) + (1 : K)) * c₁ * c₁))]⟩, ⟨1, -1, [(((-(3 : K) * c₁)) / (s))]⟩, ⟨1, -2, [((((8 : K) * s * s)) / ((10449 : K) * c₂ * ((v₁ : K) + (1 : K)) * c₁ * c₁))]⟩, ⟨1, 0, [(((-c₁)) / (c₂))]⟩⟩
      ⟨⟨1, 0, [(((-(4 : K))) / ((3 : K)))]⟩, ⟨1, 0, [((((4 : K) * c₁)) / (s))]⟩, ⟨1, 0, [(((s + (1 : K))) / ((3 : K) * c₂))]⟩, ⟨1, 0, [(((-c₁ * s - c₁)) / (c₂ * s))]⟩⟩
      ⟨(v₁ - v₂ - 2 * v₃), (2 * v₁ - v₂ - 2 * v₃ + 1), (v₁ - 2 * v₂ - v₃), (2 * v₁ - 2 * v₂ - v₃)⟩ ⟨(v₂ - v₃ + 1), (v₁ + v₂ - v₃ + 2), (v₁ - 2 * v₂ - v₃), (2 * v₁ - 2 * v₂ - v₃)⟩ ⟨(-v₁ + 2 * v₂ + 1), (v₂ + 1), (-v₁ + v₂ + v₃ + 1), v₃⟩
      ⟨⟨1, -2, [(((-s)) / ((129 : K) * ((v₁ : K) + (1 : K)) * c₂ * c₂))]⟩,
       ⟨1, -3, [(((-(8 : K) * s)) / ((3483 : K) * c₁ * c₂ * ((v₁ : K) + (1 : K))))]⟩,
       ⟨1, 0, [((((4 : K) * c₁ * s + (4 : K) * c₁)) / ((3 : K) * c₂ * s))]⟩,
       ⟨1, -3, [(((-(8 : K) * s)) / ((3483 : K) * ((v₁ : K) + (1 : K)) * c₁ * c₁))]⟩,
       ⟨1, -3, [((((4 : K) * s)) / ((10449 : K) * c₂ * ((v₁ : K) + (1 : K)) * c₁ * c₁))]⟩,
       ⟨1, -2, [((((8 : K) * s * s + (8 : K) * s)) / ((10449 : K) * c₁ * ((v₁ : K) + (1 : K)) * c₂ * c₂))]⟩,
       ⟨1, -2, [(((s * s + s)) / ((387 : K) * ((v₁ : K) + (1 : K)) * c₂ * c₂ * c₂))]⟩,
       ⟨1, 0, [(((c₁ * c₁ * s + c₁ * c₁)) / (s * c₂ * c₂))]⟩,
       ⟨1, -5, [((((32 : K) * s * s)) / ((1347921 : K) * c₁ * c₁ * c₂ * c₂ * ((v₁ : K) + (1 : K)) * ((v₁ : K) + (1 : K))))]⟩,
       ⟨1, -2, [(((-(4 : K) * c₁ * c₁ * s - (4 : K) * c₁ * c₁)) / ((387 : K) * ((v₁ : K) + (1 : K)) * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, -2, [((((8 : K) * c₁ * c₁ * s + (8 : K) * c₁ * c₁)) / ((129 : K) * ((v₁ : K) + (1 : K)) * c₂ * c₂ * c₂))]⟩,
       ⟨1, -3, [(((32 : K)) / ((3483 : K) * c₂ * ((v₁ : K) + (1 : K))))]⟩,
       ⟨1, -3, [(((-(4 : K) * c₁)) / ((129 : K) * ((v₁ : K) + (1 : K)) * c₂ * c₂))]⟩,
       ⟨1, -5, [((((32 : K) * s * s + (32 : K) * s)) / ((1347921 : K) * ((v₁ : K) + (1 : K)) * ((v₁ : K) + (1 : K)) * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, -2, [((((8 : K) * s)) / ((129 : K) * c₂ * ((v₁ : K) + (1 : K))))]⟩,
       ⟨1, -2, [(((-(4 : K) * s)) / ((387 : K) * ((v₁ : K) + (1 : K)) * c₂ * c₂))]⟩,
       ⟨1, 2, [((((10449 : K) * (v₁ : K) * c₁ * c₂ * c₂ + (10449 : K) * c₁ * c₂ * c₂)) / ((8 : K) * s * (s + (1 : K))))]⟩,
       ⟨1, 2, [((((387 : K) * (v₁ : K) * c₁ * c₁ * c₂ + (387 : K) * c₁ * c₁ * c₂)) / (s * s))]⟩,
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
       ⟨1, -3, [((((4 : K) * s)) / ((10449 : K) * c₁ * c₂ * ((v₁ : K) + (1 : K))))]⟩,
       ⟨1, -3, [(((-(20 : K) * s)) / ((10449 : K) * ((v₁ : K) + (1 : K)) * c₁ * c₁))]⟩,
       ⟨1, -5, [(((-(80 : K) * s * s)) / ((4043763 : K) * c₁ * c₁ * c₂ * c₂ * ((v₁ : K) + (1 : K)) * ((v₁ : K) + (1 : K))))]⟩,
       ⟨1, -2, [((((8 : K) * s * s + (8 : K) * s)) / ((10449 : K) * ((v₁ : K) + (1 : K)) * c₂ * c₂))]⟩,
       ⟨1, 0, [(1 : K)]⟩,
       ⟨1, 0, [(((c₁ * c₁ * s + c₁ * c₁)) / (s * c₂ * c₂))]⟩,
       ⟨1, -2, [(((c₁ * c₁ * s * s + (2 : K) * c₁ * c₁ * s + c₁ * c₁)) / ((387 : K) * ((v₁ : K) + (1 : K)) * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 0, [(((c₁ * c₁ * s + c₁ * c₁)) / (s * c₂ * c₂))]⟩,
       ⟨1, -2, [(((-(19 : K) * c₁ * c₁ * s * s - (38 : K) * c₁ * c₁ * s - (19 : K) * c₁ * c₁)) / ((10449 : K) * ((v₁ : K) + (1 : K)) * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, -4, [(((-(32 : K) * c₁ * c₁ * s * s * s - (64 : K) * c₁ * c₁ * s * s - (32 : K) * c₁ * c₁ * s)) / ((4043763 : K) * ((v₁ : K) + (1 : K)) * ((v₁ : K) + (1 : K)) * c₂ * c₂ * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, -5, [((((76 : K) * c₁ * s * s * s + (152 : K) * c₁ * s * s + (76 : K) * c₁ * s)) / ((109181601 : K) * ((v₁ : K) + (1 : K)) * ((v₁ : K) + (1 : K)) * c₂ * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, -4, [((((76 : K) * c₁ * c₁ * s * s * s + (152 : K) * c₁ * c₁ * s * s + (76 : K) * c₁ * c₁ * s)) / ((4043763 : K) * ((v₁ : K) + (1 : K)) * ((v₁ : K) + (1 : K)) * c₂ * c₂ * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, -2, [(((-(4 : K) * c₁ * c₁ * s - (4 : K) * c₁ * c₁)) / ((387 : K) * ((v₁ : K) + (1 : K)) * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, -2, [(((-(4 : K) * c₁ * c₁ * s - (4 : K) * c₁ * c₁)) / ((387 : K) * ((v₁ : K) + (1 : K)) * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, -1, [((((19 : K) * c₂)) / ((216 : K) * c₁))]⟩,
       ⟨1, 0, [(((19 : K)) / ((8 : K)))]⟩,
       ⟨1, 2, [(((-(10449 : K) * (v₁ : K) * c₂ * c₂ - (10449 : K) * c₂ * c₂)) / ((8 : K) * s * (s + (1 : K))))]⟩,
       ⟨1, 1, [((((216 : K) * c₁)) / ((19 : K) * c₂))]⟩,
       ⟨1, 0, [(((8 : K)) / ((19 : K)))]⟩,
       ⟨1, -2, [(((-(8 : K) * s * s - (8 : K) * s)) / ((10449 : K) * ((v₁ : K) + (1 : K)) * c₂ * c₂))]⟩,
       ⟨⟨1, -2, [(((-(64 : K) * s)) / ((2451 : K) * c₁ * c₂ * ((v₁ : K) + (1 : K))))]⟩, ⟨1, -2, [((((64 : K) * s)) / ((2451 : K) * c₂ * ((v₁ : K) + (1 : K))))]⟩, ⟨1, -2, [((((32 : K) * s)) / ((7353 : K) * c₁ * ((v₁ : K) + (1 : K)) * c₂ * c₂))]⟩, ⟨1, -2, [(((-(32 : K) * s)) / ((7353 : K) * ((v₁ : K) + (1 : K)) * c₂ * c₂))]⟩⟩,
       ⟨⟨1, -1, [((((19 : K) * c₂)) / ((216 : K) * c₁))]⟩, ⟨1, -1, [(((-(19 : K) * c₂)) / ((216 : K)))]⟩, ⟨1, -2, [((((8 : K) * s * s + (8 : K) * s)) / ((10449 : K) * c₁ * ((v₁ : K) + (1 : K)) * c₂ * c₂))]⟩, ⟨1, -2, [(((-(8 : K) * s * s - (8 : K) * s)) / ((10449 : K) * ((v₁ : K) + (1 : K)) * c₂ * c₂))]⟩⟩,
       ⟨⟨1, 0, [(((19 : K)) / ((8 : K)))]⟩, ⟨1, 2, [((((7353 : K) * (v₁ : K) * c₁ * c₁ * c₂ + (7353 : K) * c₁ * c₁ * c₂)) / ((8 : K) * s * s))]⟩, ⟨1, 0, [(((-(27 : K))) / ((8 : K) * c₂))]⟩, ⟨1, 2, [(((-(10449 : K) * (v₁ : K) * c₁ * c₁ - (10449 : K) * c₁ * c₁)) / ((8 : K) * s * s))]⟩⟩⟩ := by
  dsimp (config := { zeta := true, beta := true, iota := true, proj := true }) only [B1StepStgCond]
  try generalize h__d2 : (((152 : K) * (s * s)) - (81 : K)) = d__2 at *
  try generalize h__d3 : (((36 : K) * s) + (19 : K)) = d__3 at *
  try generalize h__d1 : ((v₁ : K) + (1 : K)) = d__1 at *
  try generalize h__d4 : (s + (1 : K)) = d__4 at *
  try generalize h__d5 : (s - (2 : K)) = d__5 at *
  try generalize h__d6 : (s - (3 : K)) = d__6 at *
  refine ⟨⟨by omega, by omega, by omega, by omega, by omega, by omega,
      by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
      by omega, by omega, by omega, by omega⟩,
     ⟨by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero ((by norm_num : (4 : K) ≠ 0)) hs) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (10449 : K) ≠ 0)) hc2) hv_nz1) hc1) hc1))⟩, by b1_jp,
      (by b1_om), by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (hs) hs_nz3) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (387 : K) ≠ 0)) hv_nz1) hc2) hc2) hc2))⟩, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero ((by norm_num : (-4 : K) ≠ 0)) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (129 : K) ≠ 0)) hv_nz1) hc2) hc2))⟩, by b1_jp,
      (by b1_om), by b1_jp⟩,
     ⟨⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (32 : K) ≠ 0)) hs) hs_nz3) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (1347921 : K) ≠ 0)) hv_nz1) hv_nz1) hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (32 : K) ≠ 0)) hs) hs_nz3) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (1347921 : K) ≠ 0)) hv_nz1) hv_nz1) hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (32 : K) ≠ 0)) hs) hs_nz3) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (1347921 : K) ≠ 0)) hv_nz1) hv_nz1) hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (32 : K) ≠ 0)) hs) hs) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (1347921 : K) ≠ 0)) hc1) hc1) hc2) hc2) hv_nz1) hv_nz1)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (32 : K) ≠ 0)) hs) hs) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (1347921 : K) ≠ 0)) hc1) hc1) hc2) hc2) hv_nz1) hv_nz1)), by b1_om, by b1_om, by b1_eq⟩,
      by b1_jp,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (hs_nz3) hc1) hc1) (mul_ne_zero (mul_ne_zero (hs) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩⟩,
     ⟨by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev⟩,
     ⟨by b1_jp, ⟨by b1_om, by b1_om, by b1_om, by b1_zto, by b1_nz_goal (div_ne_zero (mul_ne_zero ((by norm_num : (-20 : K) ≠ 0)) hs) (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (10449 : K) ≠ 0)) hv_nz1) hc1) hc1))⟩, by b1_jp, by b1_jp,
      by b1_jp, (by b1_om), by b1_jp,
      by b1_jp, by b1_jp, (by b1_om), by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_zto, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-19 : K) ≠ 0)) hc1) hc1) hs_nz3) hs_nz3) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (10449 : K) ≠ 0)) hv_nz1) hc2) hc2) hc2) hc2))⟩, by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp⟩,
     ⟨⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (32 : K) ≠ 0)) hs) hc1) hc1) hs_nz3) hs_nz3) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (4043763 : K) ≠ 0)) hv_nz1) hv_nz1) hc2) hc2) hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (32 : K) ≠ 0)) hs) hc1) hc1) hs_nz3) hs_nz3) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (4043763 : K) ≠ 0)) hv_nz1) hv_nz1) hc2) hc2) hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (32 : K) ≠ 0)) hs) hc1) hc1) hs_nz3) hs_nz3) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (4043763 : K) ≠ 0)) hv_nz1) hv_nz1) hc2) hc2) hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero ((by norm_num : (19 : K) ≠ 0)) hc2) (mul_ne_zero ((by norm_num : (216 : K) ≠ 0)) hc1)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero ((by norm_num : (19 : K) ≠ 0)) ((by norm_num : (8 : K) ≠ 0))), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-10449 : K) ≠ 0)) hv_nz1) hc2) hc2) (mul_ne_zero (mul_ne_zero ((by norm_num : (8 : K) ≠ 0)) hs) hs_nz3)), by b1_om, by b1_om, by b1_eq⟩,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp⟩⟩

set_option maxHeartbeats 1600000 in
theorem classB1_cHA_Bp_eq2_norm {K : Type u} [Field K] [CharZero K]
    {F₀ F₁ F₂ F₃ : RatFunc K} {v₁ v₂ v₃ : ℤ} {c₁ c₂ : K}
    (hc1 : c₁ ≠ 0) (hc2 : c₂ ≠ 0)
    (hF₀ : HasOrdVal F₀ 0 1) (hF₁ : HasOrdVal F₁ v₁ c₁)
    (hF₂ : HasOrdVal F₂ v₂ c₂) (hF₃ : HasOrdVal F₃ v₃ 1)
    (hv1 : v₁ ≤ -2) (hv2 : v₂ = -v₁ - 2) (hv3 : v₃ = 3 * v₁ + 3) :
    B1NormGoal F₀ F₁ F₂ F₃ := by
  rw [hv2] at hF₂
  rw [hv3] at hF₃
  have hv_nz1 : ((v₁ : K) + (1 : K)) ≠ 0 := by
    have heq : ((v₁ : K) + (1 : K)) = (((v₁ + (1 : ℤ)) : ℤ) : K) := by push_cast; ring
    rw [heq]; exact Int.cast_ne_zero.mpr (by omega)
  let sP0 : Polynomial K := polyOfList [(-81 : K), (0 : K), (152 : K)]
  let sP1 : Polynomial K := polyOfList [(19 : K), (36 : K)]
  let sP2 : Polynomial K := polyOfList [(1 : K), (1 : K)]
  let sP3 : Polynomial K := polyOfList [(-2 : K), (1 : K)]
  let sP4 : Polynomial K := polyOfList [(-3 : K), (1 : K)]
  obtain ⟨s, hs, hs_all⟩ := exists_ne_zero_eval_ne_zero [sP0, sP1, sP2, sP3, sP4] (by
    intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl
    · exact poly_ne_zero_of_coeff 0 (by rw [polyOfList_coeff]; dsimp [listCoeff, List.getD]; exact (by norm_num : (-81 : K) ≠ 0))
    · exact poly_ne_zero_of_coeff 0 (by rw [polyOfList_coeff]; dsimp [listCoeff, List.getD]; exact (by norm_num : (19 : K) ≠ 0))
    · exact poly_ne_zero_of_coeff 0 (by rw [polyOfList_coeff]; dsimp [listCoeff, List.getD]; exact (by norm_num : (1 : K) ≠ 0))
    · exact poly_ne_zero_of_coeff 0 (by rw [polyOfList_coeff]; dsimp [listCoeff, List.getD]; exact (by norm_num : (-2 : K) ≠ 0))
    · exact poly_ne_zero_of_coeff 0 (by rw [polyOfList_coeff]; dsimp [listCoeff, List.getD]; exact (by norm_num : (-3 : K) ≠ 0))
  )
  have hs_nz1 : (((152 : K) * (s * s)) - (81 : K)) ≠ 0 := by
    have hev := hs_all sP0 (by simp)
    convert hev using 1; simp only [sP0, polyOfList, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_zero]; ring
  have hs_nz2 : (((36 : K) * s) + (19 : K)) ≠ 0 := by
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
  have hcM0 := cHA_Bp_eq2_M0_cond v₁ v₂ v₃ hc1 hc2 hs hv1 hv2 hv3 hv_nz1 hs_nz1 hs_nz2 hs_nz3 hs_nz4 hs_nz5
  have hM0 := mkB1CurveBlockA_xtK hF₀ hF₁ hF₂ hF₃ 5 (by b1_om) (-v₂) (-v₂ + v₃ - 1) 1 (by b1_om) 0 1
    (C_k := (((1 : K)) / (c₂))) (D_k := ((c₁) / (c₂))) (div_ne_zero ((by norm_num : (1 : K) ≠ 0)) (hc2)) (div_ne_zero (hc1) (hc2)) (.XL) (.XE (.TE 0)) hcM0.1 hcM0.2.1
    (-v₃) 0 _ _ (by b1_om) (by b1_om) hcM0.2.2.1 hcM0.2.2.2
  have hcM1 := cHA_Bp_eq2_M1_cond v₁ v₂ v₃ hc1 hc2 hs hv1 hv2 hv3 hv_nz1 hs_nz1 hs_nz2 hs_nz3 hs_nz4 hs_nz5
  have hM1 := mkB1CurveBlockA_xtK hF₀ hF₁ hF₂ hF₃ 5 (by b1_om) (-v₂) (-v₂ + v₃ - 1) 1 (by b1_om) 0 1
    (C_k := (((2 : K)) / (c₂))) (D_k := ((c₁) / (c₂))) (div_ne_zero ((by norm_num : (2 : K) ≠ 0)) (hc2)) (div_ne_zero (hc1) (hc2)) (.XL) (.XE (.TE 0)) hcM1.1 hcM1.2.1
    (-v₃) 0 _ _ (by b1_om) (by b1_om) hcM1.2.2.1 hcM1.2.2.2
  have hcM2 := cHA_Bp_eq2_M2_cond v₁ v₂ v₃ hc1 hc2 hs hv1 hv2 hv3 hv_nz1 hs_nz1 hs_nz2 hs_nz3 hs_nz4 hs_nz5
  have hM2 := mkB1CurveBlockA_xtK hF₀ hF₁ hF₂ hF₃ 5 (by b1_om) (-v₂) (-v₂ + v₃ - 1) 1 (by b1_om) 0 1
    (C_k := (((1 : K)) / (c₂))) (D_k := ((((2 : K) * c₁)) / (c₂))) (div_ne_zero ((by norm_num : (1 : K) ≠ 0)) (hc2)) (div_ne_zero ((by have h_fac : ((2 : K) * c₁) = (2 : K) * c₁ := (by ring); rw [h_fac]; exact mul_ne_zero ((by norm_num : (2 : K) ≠ 0)) hc1 : ((2 : K) * c₁) ≠ 0)) (hc2)) (.XL) (.XE (.TE 0)) hcM2.1 hcM2.2.1
    (-v₃) 0 _ _ (by b1_om) (by b1_om) hcM2.2.2.1 hcM2.2.2.2
  have hcM3 := cHA_Bp_eq2_M3_cond v₁ v₂ v₃ hc1 hc2 hs hv1 hv2 hv3 hv_nz1 hs_nz1 hs_nz2 hs_nz3 hs_nz4 hs_nz5
  have hM3 := mkB1CurveBlockA_xtK hF₀ hF₁ hF₂ hF₃ 5 (by b1_om) (-v₂) (-v₂ + v₃ - 1) 1 (by b1_om) 0 1
    (C_k := (((3 : K)) / (c₂))) (D_k := ((c₁) / (c₂))) (div_ne_zero ((by norm_num : (3 : K) ≠ 0)) (hc2)) (div_ne_zero (hc1) (hc2)) (.XL) (.XE (.TE 0)) hcM3.1 hcM3.2.1
    (-v₃) 0 _ _ (by b1_om) (by b1_om) hcM3.2.2.1 hcM3.2.2.2
  have hcM4 := cHA_Bp_eq2_M4_cond v₁ v₂ v₃ hc1 hc2 hs hv1 hv2 hv3 hv_nz1 hs_nz1 hs_nz2 hs_nz3 hs_nz4 hs_nz5
  have hM4 := mkB1CurveBlockA_xtK hF₀ hF₁ hF₂ hF₃ 5 (by b1_om) (-v₂) (-v₂ + v₃ - 1) 1 (by b1_om) 0 1
    (C_k := (((1 : K)) / (c₂))) (D_k := ((((3 : K) * c₁)) / (c₂))) (div_ne_zero ((by norm_num : (1 : K) ≠ 0)) (hc2)) (div_ne_zero ((by have h_fac : ((3 : K) * c₁) = (3 : K) * c₁ := (by ring); rw [h_fac]; exact mul_ne_zero ((by norm_num : (3 : K) ≠ 0)) hc1 : ((3 : K) * c₁) ≠ 0)) (hc2)) (.XL) (.XE (.TE 0)) hcM4.1 hcM4.2.1
    (-v₃) 0 _ _ (by b1_om) (by b1_om) hcM4.2.2.1 hcM4.2.2.2
  have hcM5 := cHA_Bp_eq2_M5_cond v₁ v₂ v₃ hc1 hc2 hs hv1 hv2 hv3 hv_nz1 hs_nz1 hs_nz2 hs_nz3 hs_nz4 hs_nz5
  have hM5 := mkB1CurveBlockA_xtK hF₀ hF₁ hF₂ hF₃ 5 (by b1_om) (-v₂) (-v₂ + v₃ - 1) 1 (by b1_om) 0 1
    (C_k := ((s) / (c₂))) (D_k := ((((3 : K) * c₁)) / (c₂))) (div_ne_zero (hs) (hc2)) (div_ne_zero ((by have h_fac : ((3 : K) * c₁) = (3 : K) * c₁ := (by ring); rw [h_fac]; exact mul_ne_zero ((by norm_num : (3 : K) ≠ 0)) hc1 : ((3 : K) * c₁) ≠ 0)) (hc2)) (.XL) (.XE (.TE 0)) hcM5.1 hcM5.2.1
    (-v₃) 0 _ _ (by b1_om) (by b1_om) hcM5.2.2.1 hcM5.2.2.2
  have hL0 := b1_step_ord_xt_staged hF₀ hF₁ hF₂ hF₃ hM0.2.2 hM1.2.2 hM2.2.2 _ _ _ _ _ (cHA_Bp_eq2_L0_cond v₁ v₂ v₃ hc1 hc2 hs hv1 hv2 hv3 hv_nz1 hs_nz1 hs_nz2 hs_nz3 hs_nz4 hs_nz5)
  have hL1 := b1_step_ord_xt_staged hF₀ hF₁ hF₂ hF₃ hL0.2.1 hM3.2.2 hM4.2.2 _ _ _ _ _ (cHA_Bp_eq2_L1_cond v₁ v₂ v₃ hc1 hc2 hs hv1 hv2 hv3 hv_nz1 hs_nz1 hs_nz2 hs_nz3 hs_nz4 hs_nz5)
  have hL2 := b1_step_ord_xt_staged hF₀ hF₁ hF₂ hF₃ hL0.2.2.1 hL1.2.2.1 hM5.2.2 _ _ _ _ _ (cHA_Bp_eq2_L2_cond v₁ v₂ v₃ hc1 hc2 hs hv1 hv2 hv3 hv_nz1 hs_nz1 hs_nz2 hs_nz3 hs_nz4 hs_nz5)
  have hL3 := b1_step_ord_xt_staged hF₀ hF₁ hF₂ hF₃ hL0.2.2.2 hL1.2.2.2 hL2.2.2.2 _ _ _ _ _ (cHA_Bp_eq2_L3_cond v₁ v₂ v₃ hc1 hc2 hs hv1 hv2 hv3 hv_nz1 hs_nz1 hs_nz2 hs_nz3 hs_nz4 hs_nz5)
  have hR0 := b1_step_ord_xt_staged hF₀ hF₁ hF₂ hF₃ hM2.2.2 hM4.2.2 hM5.2.2 _ _ _ _ _ (cHA_Bp_eq2_R0_cond v₁ v₂ v₃ hc1 hc2 hs hv1 hv2 hv3 hv_nz1 hs_nz1 hs_nz2 hs_nz3 hs_nz4 hs_nz5)
  have hR1 := b1_step_ord_xt_staged hF₀ hF₁ hF₂ hF₃ hM1.2.2 hM3.2.2 hR0.2.2.2 _ _ _ _ _ (cHA_Bp_eq2_R1_cond v₁ v₂ v₃ hc1 hc2 hs hv1 hv2 hv3 hv_nz1 hs_nz1 hs_nz2 hs_nz3 hs_nz4 hs_nz5)
  have hR2 := b1_step_ord_xt_staged hF₀ hF₁ hF₂ hF₃ hM0.2.2 hR1.2.2.1 hR0.2.2.1 _ _ _ _ _ (cHA_Bp_eq2_R2_cond v₁ v₂ v₃ hc1 hc2 hs hv1 hv2 hv3 hv_nz1 hs_nz1 hs_nz2 hs_nz3 hs_nz4 hs_nz5)
  have hR3 := b1_step_ord_xt_staged hF₀ hF₁ hF₂ hF₃ hR2.2.1 hR1.2.1 hR0.2.1 _ _ _ _ _ (cHA_Bp_eq2_R3_cond v₁ v₂ v₃ hc1 hc2 hs hv1 hv2 hv3 hv_nz1 hs_nz1 hs_nz2 hs_nz3 hs_nz4 hs_nz5)
  refine finish_xt_chamber ⟨hM0.1, hM0.2.1⟩ ⟨hM1.1, hM1.2.1⟩ ⟨hM2.1, hM2.2.1⟩
    ⟨hM3.1, hM3.2.1⟩ ⟨hM4.1, hM4.2.1⟩ ⟨hM5.1, hM5.2.1⟩
    hL0.1 hL1.1 hL2.1 hL3.1 hR0.1 hR1.1 hR2.1 hR3.1 1 1 0 ?_
  simp only [leftPath, rightPath, step₁₂₃, step₁₂₄, step₁₃₄, step₂₃₄, onTriple, readTriple,
    Function.update_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Fin.isValue, Fin.reduceEq, ↓reduceIte]
  exact pgl2_of_ord_neK hL2.2.1 hR3.2.2.1 1 0 (by dsimp; omega)

end IntegrableSystems.Simplex.ThreeFold.ClassB1GenAH2a
