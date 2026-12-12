module

public import IntegrableSystems.Simplex.ThreeFold.ClassB1Staged

@[expose] public section

namespace IntegrableSystems.Simplex.ThreeFold.ClassB1PlaneB1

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
    Int.reduceSub, Int.reduceAdd, Int.reduceNeg, Int.reduceToNat])
  all_goals omega))

local macro "b1_reduce" : tactic => `(tactic| (
  simp only [
    listEqTo, listZeroTo, listCoeff, listMulTrunc, listAdd, listNeg, listShift, listScale,
    listZpow, listZpowAux, listPowTrunc, jpMul, jpNeg, jpOne, jpAdd, xtAddJ,
    List.getD_cons_zero, List.getD_cons_succ, List.getD_nil,
    List.take, List.drop, List.map, List.tail,
    Nat.min_def, Nat.reduceAdd, Nat.reduceSub, Nat.reduceLeDiff, Nat.reduceEqDiff, ↓reduceIte,
    Int.reduceSub, Int.reduceNeg, Int.reduceAdd, Int.reduceToNat,
    zchoose_zero, zchoose_one, zchoose_two, zchoose_three, zchoose_four,
    zchoose_five, zchoose_six, zchoose_seven, zchoose_eight]))

local macro "b1_eq" : tactic => `(tactic| (
  b1_reduce
  all_goals repeat (first | exact trivial | constructor | ((try push_cast); field_simp <;> (try subst_vars; ring)))))

local macro "b1_zto" : tactic => `(tactic| (
  b1_reduce
  all_goals repeat (first | exact trivial | constructor | (field_simp <;> (try subst_vars; ring)))))

local macro "b1_jp" : tactic => `(tactic| (
  refine ⟨by b1_om, by b1_om, ?_⟩
  b1_eq))

local macro "b1_ev" : tactic => `(tactic| (
  refine ⟨by b1_om, by b1_om, ⟨_, rfl⟩, by b1_om, by b1_om, ?_⟩
  b1_eq))

local macro "b1_nz_goal" h:term : tactic => `(tactic| (
  have h__ := $h
  b1_reduce
  convert h__ using 1 <;> (field_simp <;> (try subst_vars; ring))))

set_option linter.unusedVariables false in
private theorem c3b_lt_M0_cond {K : Type u} [Field K] [CharZero K]
    (v₁ v₂ v₃ : ℤ) {c₁ c₂ : K}
    (hc1 : c₁ ≠ 0) (hc2 : c₂ ≠ 0)
    (hv1 : 0 ≤ v₁)
    (hv2 : v₂ ≤ -2)
    (hv3 : v₃ = 0)
    (hcmp : v₁ + v₂ + 2 < 0)
    (hv_nz1 : (((13 : K) * (v₁ : K)) - ((16 : K) * (v₂ : K)) - (3 : K)) ≠ 0)
    (hv_nz2 : (((2 : K) * (v₁ : K)) - (v₂ : K) + (1 : K)) ≠ 0) :
    XTCondQ (.XL) (-v₂ - 1) ((v₁) * 1 + (-v₂)) ⟨4, 1, [((c₁) / (c₂))]⟩ ⟨4, 0, [c₁ * ((((1 : K)) / (c₂)))]⟩ ∧
    XTCondQ (.XE (.TE 0)) (match (.XL : XTMode) with | .XL => (-v₂ - 1) | .XR => (v₁) * 1 + (-v₂) | .XE _ => (-v₂ - 1)) ((v₂) * 1 + (-v₂) + (-v₂ - 1))
      (xtAddJ (.XL) ⟨4, 1, [((c₁) / (c₂))]⟩ ⟨4, 0, [c₁ * ((((1 : K)) / (c₂)))]⟩) ⟨4, 0 + 1, [c₂ * ((((1 : K)) / (c₂))) * (((c₁) / (c₂)))]⟩ ∧
    JPDivOK (jpNeg (xtAddJ (.XE (.TE 0)) (xtAddJ (.XL) ⟨4, 1, [((c₁) / (c₂))]⟩ ⟨4, 0, [c₁ * ((((1 : K)) / (c₂)))]⟩) ⟨4, 0 + 1, [c₂ * ((((1 : K)) / (c₂))) * (((c₁) / (c₂)))]⟩)) ⟨4, 1, [((c₁) / (c₂))]⟩ ⟨3, 0, [(-(2 : K))]⟩ ∧
    JPDivOK (jpMul ⟨3, 0, [(-(2 : K))]⟩ ⟨4, 1, [((c₁) / (c₂))]⟩) ⟨4, 0, [(((1 : K)) / (c₂))]⟩ ⟨3, 1, [(-(2 : K) * c₁)]⟩ := by
  try generalize h__d1 : (((13 : K) * (v₁ : K)) - ((16 : K) * (v₂ : K)) - (3 : K)) = d__1 at *
  try generalize h__d2 : (((2 : K) * (v₁ : K)) - (v₂ : K) + (1 : K)) = d__2 at *
  refine ⟨(by b1_om), ⟨by b1_om, by b1_om, by b1_om, by b1_zto, by b1_nz_goal (div_ne_zero (mul_ne_zero ((by norm_num : (2 : K) ≠ 0)) hc1) (hc2))⟩,
    ⟨by b1_om, by b1_nz_goal (div_ne_zero (hc1) (hc2)), by b1_om, by b1_om, by b1_eq⟩,
    ⟨by b1_om, by b1_nz_goal (div_ne_zero ((by norm_num : (1 : K) ≠ 0)) (hc2)), by b1_om, by b1_om, by b1_eq⟩⟩

set_option linter.unusedVariables false in
private theorem c3b_lt_M1_cond {K : Type u} [Field K] [CharZero K]
    (v₁ v₂ v₃ : ℤ) {c₁ c₂ : K}
    (hc1 : c₁ ≠ 0) (hc2 : c₂ ≠ 0)
    (hv1 : 0 ≤ v₁)
    (hv2 : v₂ ≤ -2)
    (hv3 : v₃ = 0)
    (hcmp : v₁ + v₂ + 2 < 0)
    (hv_nz1 : (((13 : K) * (v₁ : K)) - ((16 : K) * (v₂ : K)) - (3 : K)) ≠ 0)
    (hv_nz2 : (((2 : K) * (v₁ : K)) - (v₂ : K) + (1 : K)) ≠ 0) :
    XTCondQ (.XL) (-v₂ - 1) ((v₁) * 1 + (-v₂)) ⟨4, 1, [((c₁) / (c₂))]⟩ ⟨4, 0, [c₁ * ((((2 : K)) / (c₂)))]⟩ ∧
    XTCondQ (.XE (.TE 0)) (match (.XL : XTMode) with | .XL => (-v₂ - 1) | .XR => (v₁) * 1 + (-v₂) | .XE _ => (-v₂ - 1)) ((v₂) * 1 + (-v₂) + (-v₂ - 1))
      (xtAddJ (.XL) ⟨4, 1, [((c₁) / (c₂))]⟩ ⟨4, 0, [c₁ * ((((2 : K)) / (c₂)))]⟩) ⟨4, 0 + 1, [c₂ * ((((2 : K)) / (c₂))) * (((c₁) / (c₂)))]⟩ ∧
    JPDivOK (jpNeg (xtAddJ (.XE (.TE 0)) (xtAddJ (.XL) ⟨4, 1, [((c₁) / (c₂))]⟩ ⟨4, 0, [c₁ * ((((2 : K)) / (c₂)))]⟩) ⟨4, 0 + 1, [c₂ * ((((2 : K)) / (c₂))) * (((c₁) / (c₂)))]⟩)) ⟨4, 1, [((c₁) / (c₂))]⟩ ⟨3, 0, [(-(3 : K))]⟩ ∧
    JPDivOK (jpMul ⟨3, 0, [(-(3 : K))]⟩ ⟨4, 1, [((c₁) / (c₂))]⟩) ⟨4, 0, [(((2 : K)) / (c₂))]⟩ ⟨3, 1, [(((-(3 : K) * c₁)) / ((2 : K)))]⟩ := by
  try generalize h__d1 : (((13 : K) * (v₁ : K)) - ((16 : K) * (v₂ : K)) - (3 : K)) = d__1 at *
  try generalize h__d2 : (((2 : K) * (v₁ : K)) - (v₂ : K) + (1 : K)) = d__2 at *
  refine ⟨(by b1_om), ⟨by b1_om, by b1_om, by b1_om, by b1_zto, by b1_nz_goal (div_ne_zero (mul_ne_zero ((by norm_num : (3 : K) ≠ 0)) hc1) (hc2))⟩,
    ⟨by b1_om, by b1_nz_goal (div_ne_zero (hc1) (hc2)), by b1_om, by b1_om, by b1_eq⟩,
    ⟨by b1_om, by b1_nz_goal (div_ne_zero ((by norm_num : (2 : K) ≠ 0)) (hc2)), by b1_om, by b1_om, by b1_eq⟩⟩

set_option linter.unusedVariables false in
private theorem c3b_lt_M2_cond {K : Type u} [Field K] [CharZero K]
    (v₁ v₂ v₃ : ℤ) {c₁ c₂ : K}
    (hc1 : c₁ ≠ 0) (hc2 : c₂ ≠ 0)
    (hv1 : 0 ≤ v₁)
    (hv2 : v₂ ≤ -2)
    (hv3 : v₃ = 0)
    (hcmp : v₁ + v₂ + 2 < 0)
    (hv_nz1 : (((13 : K) * (v₁ : K)) - ((16 : K) * (v₂ : K)) - (3 : K)) ≠ 0)
    (hv_nz2 : (((2 : K) * (v₁ : K)) - (v₂ : K) + (1 : K)) ≠ 0) :
    XTCondQ (.XL) (-v₂ - 1) ((v₁) * 1 + (-v₂)) ⟨4, 1, [((((2 : K) * c₁)) / (c₂))]⟩ ⟨4, 0, [c₁ * ((((1 : K)) / (c₂)))]⟩ ∧
    XTCondQ (.XE (.TE 0)) (match (.XL : XTMode) with | .XL => (-v₂ - 1) | .XR => (v₁) * 1 + (-v₂) | .XE _ => (-v₂ - 1)) ((v₂) * 1 + (-v₂) + (-v₂ - 1))
      (xtAddJ (.XL) ⟨4, 1, [((((2 : K) * c₁)) / (c₂))]⟩ ⟨4, 0, [c₁ * ((((1 : K)) / (c₂)))]⟩) ⟨4, 0 + 1, [c₂ * ((((1 : K)) / (c₂))) * (((((2 : K) * c₁)) / (c₂)))]⟩ ∧
    JPDivOK (jpNeg (xtAddJ (.XE (.TE 0)) (xtAddJ (.XL) ⟨4, 1, [((((2 : K) * c₁)) / (c₂))]⟩ ⟨4, 0, [c₁ * ((((1 : K)) / (c₂)))]⟩) ⟨4, 0 + 1, [c₂ * ((((1 : K)) / (c₂))) * (((((2 : K) * c₁)) / (c₂)))]⟩)) ⟨4, 1, [((((2 : K) * c₁)) / (c₂))]⟩ ⟨3, 0, [(-(2 : K))]⟩ ∧
    JPDivOK (jpMul ⟨3, 0, [(-(2 : K))]⟩ ⟨4, 1, [((((2 : K) * c₁)) / (c₂))]⟩) ⟨4, 0, [(((1 : K)) / (c₂))]⟩ ⟨3, 1, [(-(4 : K) * c₁)]⟩ := by
  try generalize h__d1 : (((13 : K) * (v₁ : K)) - ((16 : K) * (v₂ : K)) - (3 : K)) = d__1 at *
  try generalize h__d2 : (((2 : K) * (v₁ : K)) - (v₂ : K) + (1 : K)) = d__2 at *
  refine ⟨(by b1_om), ⟨by b1_om, by b1_om, by b1_om, by b1_zto, by b1_nz_goal (div_ne_zero (mul_ne_zero ((by norm_num : (4 : K) ≠ 0)) hc1) (hc2))⟩,
    ⟨by b1_om, by b1_nz_goal (div_ne_zero ((by have h_fac : ((2 : K) * c₁) = (2 : K) * c₁ := (by ring); rw [h_fac]; exact mul_ne_zero ((by norm_num : (2 : K) ≠ 0)) hc1 : ((2 : K) * c₁) ≠ 0)) (hc2)), by b1_om, by b1_om, by b1_eq⟩,
    ⟨by b1_om, by b1_nz_goal (div_ne_zero ((by norm_num : (1 : K) ≠ 0)) (hc2)), by b1_om, by b1_om, by b1_eq⟩⟩

set_option linter.unusedVariables false in
private theorem c3b_lt_M3_cond {K : Type u} [Field K] [CharZero K]
    (v₁ v₂ v₃ : ℤ) {c₁ c₂ : K}
    (hc1 : c₁ ≠ 0) (hc2 : c₂ ≠ 0)
    (hv1 : 0 ≤ v₁)
    (hv2 : v₂ ≤ -2)
    (hv3 : v₃ = 0)
    (hcmp : v₁ + v₂ + 2 < 0)
    (hv_nz1 : (((13 : K) * (v₁ : K)) - ((16 : K) * (v₂ : K)) - (3 : K)) ≠ 0)
    (hv_nz2 : (((2 : K) * (v₁ : K)) - (v₂ : K) + (1 : K)) ≠ 0) :
    XTCondQ (.XL) (-v₂ - 1) ((v₁) * 1 + (-v₂)) ⟨4, 1, [((c₁) / (c₂))]⟩ ⟨4, 0, [c₁ * ((((3 : K)) / (c₂)))]⟩ ∧
    XTCondQ (.XE (.TE 0)) (match (.XL : XTMode) with | .XL => (-v₂ - 1) | .XR => (v₁) * 1 + (-v₂) | .XE _ => (-v₂ - 1)) ((v₂) * 1 + (-v₂) + (-v₂ - 1))
      (xtAddJ (.XL) ⟨4, 1, [((c₁) / (c₂))]⟩ ⟨4, 0, [c₁ * ((((3 : K)) / (c₂)))]⟩) ⟨4, 0 + 1, [c₂ * ((((3 : K)) / (c₂))) * (((c₁) / (c₂)))]⟩ ∧
    JPDivOK (jpNeg (xtAddJ (.XE (.TE 0)) (xtAddJ (.XL) ⟨4, 1, [((c₁) / (c₂))]⟩ ⟨4, 0, [c₁ * ((((3 : K)) / (c₂)))]⟩) ⟨4, 0 + 1, [c₂ * ((((3 : K)) / (c₂))) * (((c₁) / (c₂)))]⟩)) ⟨4, 1, [((c₁) / (c₂))]⟩ ⟨3, 0, [(-(4 : K))]⟩ ∧
    JPDivOK (jpMul ⟨3, 0, [(-(4 : K))]⟩ ⟨4, 1, [((c₁) / (c₂))]⟩) ⟨4, 0, [(((3 : K)) / (c₂))]⟩ ⟨3, 1, [(((-(4 : K) * c₁)) / ((3 : K)))]⟩ := by
  try generalize h__d1 : (((13 : K) * (v₁ : K)) - ((16 : K) * (v₂ : K)) - (3 : K)) = d__1 at *
  try generalize h__d2 : (((2 : K) * (v₁ : K)) - (v₂ : K) + (1 : K)) = d__2 at *
  refine ⟨(by b1_om), ⟨by b1_om, by b1_om, by b1_om, by b1_zto, by b1_nz_goal (div_ne_zero (mul_ne_zero ((by norm_num : (4 : K) ≠ 0)) hc1) (hc2))⟩,
    ⟨by b1_om, by b1_nz_goal (div_ne_zero (hc1) (hc2)), by b1_om, by b1_om, by b1_eq⟩,
    ⟨by b1_om, by b1_nz_goal (div_ne_zero ((by norm_num : (3 : K) ≠ 0)) (hc2)), by b1_om, by b1_om, by b1_eq⟩⟩

set_option linter.unusedVariables false in
private theorem c3b_lt_M4_cond {K : Type u} [Field K] [CharZero K]
    (v₁ v₂ v₃ : ℤ) {c₁ c₂ : K}
    (hc1 : c₁ ≠ 0) (hc2 : c₂ ≠ 0)
    (hv1 : 0 ≤ v₁)
    (hv2 : v₂ ≤ -2)
    (hv3 : v₃ = 0)
    (hcmp : v₁ + v₂ + 2 < 0)
    (hv_nz1 : (((13 : K) * (v₁ : K)) - ((16 : K) * (v₂ : K)) - (3 : K)) ≠ 0)
    (hv_nz2 : (((2 : K) * (v₁ : K)) - (v₂ : K) + (1 : K)) ≠ 0) :
    XTCondQ (.XL) (-v₂ - 1) ((v₁) * 1 + (-v₂)) ⟨4, 1, [((((3 : K) * c₁)) / (c₂))]⟩ ⟨4, 0, [c₁ * ((((1 : K)) / (c₂)))]⟩ ∧
    XTCondQ (.XE (.TE 0)) (match (.XL : XTMode) with | .XL => (-v₂ - 1) | .XR => (v₁) * 1 + (-v₂) | .XE _ => (-v₂ - 1)) ((v₂) * 1 + (-v₂) + (-v₂ - 1))
      (xtAddJ (.XL) ⟨4, 1, [((((3 : K) * c₁)) / (c₂))]⟩ ⟨4, 0, [c₁ * ((((1 : K)) / (c₂)))]⟩) ⟨4, 0 + 1, [c₂ * ((((1 : K)) / (c₂))) * (((((3 : K) * c₁)) / (c₂)))]⟩ ∧
    JPDivOK (jpNeg (xtAddJ (.XE (.TE 0)) (xtAddJ (.XL) ⟨4, 1, [((((3 : K) * c₁)) / (c₂))]⟩ ⟨4, 0, [c₁ * ((((1 : K)) / (c₂)))]⟩) ⟨4, 0 + 1, [c₂ * ((((1 : K)) / (c₂))) * (((((3 : K) * c₁)) / (c₂)))]⟩)) ⟨4, 1, [((((3 : K) * c₁)) / (c₂))]⟩ ⟨3, 0, [(-(2 : K))]⟩ ∧
    JPDivOK (jpMul ⟨3, 0, [(-(2 : K))]⟩ ⟨4, 1, [((((3 : K) * c₁)) / (c₂))]⟩) ⟨4, 0, [(((1 : K)) / (c₂))]⟩ ⟨3, 1, [(-(6 : K) * c₁)]⟩ := by
  try generalize h__d1 : (((13 : K) * (v₁ : K)) - ((16 : K) * (v₂ : K)) - (3 : K)) = d__1 at *
  try generalize h__d2 : (((2 : K) * (v₁ : K)) - (v₂ : K) + (1 : K)) = d__2 at *
  refine ⟨(by b1_om), ⟨by b1_om, by b1_om, by b1_om, by b1_zto, by b1_nz_goal (div_ne_zero (mul_ne_zero ((by norm_num : (6 : K) ≠ 0)) hc1) (hc2))⟩,
    ⟨by b1_om, by b1_nz_goal (div_ne_zero ((by have h_fac : ((3 : K) * c₁) = (3 : K) * c₁ := (by ring); rw [h_fac]; exact mul_ne_zero ((by norm_num : (3 : K) ≠ 0)) hc1 : ((3 : K) * c₁) ≠ 0)) (hc2)), by b1_om, by b1_om, by b1_eq⟩,
    ⟨by b1_om, by b1_nz_goal (div_ne_zero ((by norm_num : (1 : K) ≠ 0)) (hc2)), by b1_om, by b1_om, by b1_eq⟩⟩

set_option linter.unusedVariables false in
private theorem c3b_lt_M5_cond {K : Type u} [Field K] [CharZero K]
    (v₁ v₂ v₃ : ℤ) {c₁ c₂ : K}
    (hc1 : c₁ ≠ 0) (hc2 : c₂ ≠ 0)
    (hv1 : 0 ≤ v₁)
    (hv2 : v₂ ≤ -2)
    (hv3 : v₃ = 0)
    (hcmp : v₁ + v₂ + 2 < 0)
    (hv_nz1 : (((13 : K) * (v₁ : K)) - ((16 : K) * (v₂ : K)) - (3 : K)) ≠ 0)
    (hv_nz2 : (((2 : K) * (v₁ : K)) - (v₂ : K) + (1 : K)) ≠ 0) :
    XTCondQ (.XL) 0 ((v₁) * 1 + 1) ⟨4, 1, [((((3 : K) * c₁)) / (c₂))]⟩ ⟨4, 0, [c₁ * ((((2 : K)) / (c₂)))]⟩ ∧
    XTCondQ (.XR) (match (.XL : XTMode) with | .XL => 0 | .XR => (v₁) * 1 + 1 | .XE _ => 0) ((v₂) * 1 + 1 + 0)
      (xtAddJ (.XL) ⟨4, 1, [((((3 : K) * c₁)) / (c₂))]⟩ ⟨4, 0, [c₁ * ((((2 : K)) / (c₂)))]⟩) ⟨4, 0 + 1, [c₂ * ((((2 : K)) / (c₂))) * (((((3 : K) * c₁)) / (c₂)))]⟩ ∧
    JPDivOK (jpNeg (xtAddJ (.XR) (xtAddJ (.XL) ⟨4, 1, [((((3 : K) * c₁)) / (c₂))]⟩ ⟨4, 0, [c₁ * ((((2 : K)) / (c₂)))]⟩) ⟨4, 0 + 1, [c₂ * ((((2 : K)) / (c₂))) * (((((3 : K) * c₁)) / (c₂)))]⟩)) ⟨4, 1, [((((3 : K) * c₁)) / (c₂))]⟩ ⟨3, 0, [(-(2 : K))]⟩ ∧
    JPDivOK (jpMul ⟨3, 0, [(-(2 : K))]⟩ ⟨4, 1, [((((3 : K) * c₁)) / (c₂))]⟩) ⟨4, 0, [(((2 : K)) / (c₂))]⟩ ⟨3, 1, [(-(3 : K) * c₁)]⟩ := by
  try generalize h__d1 : (((13 : K) * (v₁ : K)) - ((16 : K) * (v₂ : K)) - (3 : K)) = d__1 at *
  try generalize h__d2 : (((2 : K) * (v₁ : K)) - (v₂ : K) + (1 : K)) = d__2 at *
  refine ⟨(by b1_om), (by b1_om),
    ⟨by b1_om, by b1_nz_goal (div_ne_zero ((by have h_fac : ((3 : K) * c₁) = (3 : K) * c₁ := (by ring); rw [h_fac]; exact mul_ne_zero ((by norm_num : (3 : K) ≠ 0)) hc1 : ((3 : K) * c₁) ≠ 0)) (hc2)), by b1_om, by b1_om, by b1_eq⟩,
    ⟨by b1_om, by b1_nz_goal (div_ne_zero ((by norm_num : (2 : K) ≠ 0)) (hc2)), by b1_om, by b1_om, by b1_eq⟩⟩

set_option linter.unusedVariables false in
set_option maxHeartbeats 1200000 in
private theorem c3b_lt_L0_cond {K : Type u} [Field K] [CharZero K]
    (v₁ v₂ v₃ : ℤ) {c₁ c₂ : K}
    (hc1 : c₁ ≠ 0) (hc2 : c₂ ≠ 0)
    (hv1 : 0 ≤ v₁)
    (hv2 : v₂ ≤ -2)
    (hv3 : v₃ = 0)
    (hcmp : v₁ + v₂ + 2 < 0)
    (hv_nz1 : (((13 : K) * (v₁ : K)) - ((16 : K) * (v₂ : K)) - (3 : K)) ≠ 0)
    (hv_nz2 : (((2 : K) * (v₁ : K)) - (v₂ : K) + (1 : K)) ≠ 0) :
    B1StepStgCond ⟨.XE (.TL), .XR, .XE (.TL), .XL, .XL, .XE (.TR), .XL, .XE (.TE 0), .XL, .XL, .XL, .XR, .XR, .XE (.TE 0), .XL, .XE (.TE 0)⟩ (v₁) (v₂) (0) c₁ c₂
      ⟨0, 0, (-v₂), (-v₂ - 1)⟩ ⟨0, 0, (-v₂), (-v₂ - 1)⟩ ⟨0, 0, (-v₂), (-v₂ - 1)⟩
      ⟨⟨3, 0, [(-(2 : K))]⟩, ⟨3, 1, [(-(2 : K) * c₁)]⟩, ⟨4, 0, [(((1 : K)) / (c₂))]⟩, ⟨4, 1, [((c₁) / (c₂))]⟩⟩
      ⟨⟨3, 0, [(-(3 : K))]⟩, ⟨3, 1, [(((-(3 : K) * c₁)) / ((2 : K)))]⟩, ⟨4, 0, [(((2 : K)) / (c₂))]⟩, ⟨4, 1, [((c₁) / (c₂))]⟩⟩
      ⟨⟨3, 0, [(-(2 : K))]⟩, ⟨3, 1, [(-(4 : K) * c₁)]⟩, ⟨4, 0, [(((1 : K)) / (c₂))]⟩, ⟨4, 1, [((((2 : K) * c₁)) / (c₂))]⟩⟩
      ⟨0, (v₁ + 1), (-v₂), (v₁ - v₂)⟩ ⟨0, (v₁ + v₂ + 2), (-2 * v₂ - 1), (v₁ - v₂)⟩ ⟨(-v₁ - 1), (-v₁ - 1), (-v₁ - v₂ - 1), (-v₁ - v₂ - 2)⟩
      ⟨⟨3, 1, [(((-(2 : K) * c₁)) / (c₂))]⟩,
       ⟨3, 1, [(((-(3 : K) * c₁)) / (c₂))]⟩,
       ⟨3, 1, [(((-(4 : K) * c₁)) / (c₂))]⟩,
       ⟨3, 0, [(6 : K)]⟩,
       ⟨3, 0, [(((-(2 : K))) / (c₂)), ((((16 : K) * c₁)) / (c₂))]⟩,
       ⟨3, 1, [(((-(8 : K) * c₁)) / (c₂ * c₂))]⟩,
       ⟨3, 1, [((c₁) / (c₂ * c₂)), (((-(8 : K) * c₁ * c₁)) / (c₂ * c₂))]⟩,
       ⟨3, 2, [((((2 : K) * c₁ * c₁)) / (c₂ * c₂))]⟩,
       ⟨3, 1, [(((-(12 : K) * c₁)) / (c₂))]⟩,
       ⟨3, 3, [(((-(4 : K) * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂))]⟩,
       ⟨3, 3, [((((12 : K) * c₁ * c₁ * c₁)) / (c₂ * c₂))]⟩,
       ⟨3, 2, [(((-(24 : K) * c₁ * c₁)) / (c₂))]⟩,
       ⟨3, 2, [(((-(3 : K) * c₁ * c₁)) / (c₂)), (((-(24 : K) * c₁ * c₁ * c₁)) / (c₂))]⟩,
       ⟨3, 3, [(((-(24 : K) * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂))]⟩,
       ⟨3, 1, [((6 : K) * c₁)]⟩,
       ⟨3, 1, [(((-(2 : K) * c₁)) / (c₂))]⟩,
       ⟨3, -1, [(((-c₂ * c₂)) / ((8 : K) * c₁)), (-c₂ * c₂)]⟩,
       ⟨3, 1, [((2 : K) * c₁)]⟩,
       ⟨3, 0, [(1 : K), (-(8 : K) * c₁)]⟩,
       ⟨3, 0, [(1 : K), ((8 : K) * c₁)]⟩,
       ⟨3, 0, [(1 : K), (-(8 : K) * c₁)]⟩,
       ⟨3, 0, [c₁, (-(8 : K) * (v₁ : K) * c₁ * c₁), ((32 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ - (32 : K) * (v₁ : K) * c₁ * c₁ * c₁)]⟩,
       ⟨3, 0, [c₂, (-(8 : K) * (v₂ : K) * c₁ * c₂), ((32 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₂ - (32 : K) * (v₂ : K) * c₁ * c₁ * c₂)]⟩,
       ⟨3, 0, [(1 : K)]⟩,
       ⟨1, 0, [c₁]⟩,
       ⟨1, 0, [c₂]⟩,
       ⟨3, 0, [(1 : K)]⟩,
       ⟨1, 0, [c₁]⟩,
       ⟨3, 0, [c₂, (-(8 : K) * (v₂ : K) * c₁ * c₂), ((32 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₂ - (32 : K) * (v₂ : K) * c₁ * c₁ * c₂)]⟩,
       ⟨3, 0, [(1 : K)]⟩,
       ⟨3, 0, [(((-(2 : K) * c₁)) / (c₂)), ((((16 : K) * (v₁ : K) * c₁ * c₁ + (16 : K) * c₁ * c₁)) / (c₂)), (((-(64 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ - (64 : K) * (v₁ : K) * c₁ * c₁ * c₁)) / (c₂))]⟩,
       ⟨3, 0, [(4 : K), ((16 : K) * (v₂ : K) * c₁ + (16 : K) * c₁), (-(64 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ - (64 : K) * (v₂ : K) * c₁ * c₁)]⟩,
       ⟨3, 1, [((((8 : K) * c₁)) / (c₂)), ((((32 : K) * (v₂ : K) * c₁ * c₁ + (32 : K) * c₁ * c₁)) / (c₂)), (((-(128 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ - (128 : K) * (v₂ : K) * c₁ * c₁ * c₁)) / (c₂))]⟩,
       ⟨1, 1, [(((-(8 : K) * c₁ * c₁)) / (c₂ * c₂))]⟩,
       ⟨3, 0, [(1 : K)]⟩,
       ⟨3, 2, [((((2 : K) * c₁ * c₁)) / (c₂ * c₂))]⟩,
       ⟨3, 3, [((((2 : K) * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂)), (((-(16 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (16 : K) * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂)), ((((64 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (64 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂))]⟩,
       ⟨1, 2, [((((2 : K) * c₁ * c₁)) / (c₂ * c₂))]⟩,
       ⟨3, 3, [(((-(2 : K) * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂)), ((((16 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (16 : K) * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂)), (((-(64 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (64 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂))]⟩,
       ⟨3, 3, [(((-(4 : K) * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂ * c₂)), ((((32 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (32 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (64 : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂ * c₂)), (((-(128 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (256 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (384 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (128 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (384 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (256 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨3, 3, [(((-(4 : K) * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂ * c₂)), ((((32 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (32 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (64 : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂ * c₂)), (((-(128 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (256 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (384 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (128 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (384 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (256 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨3, 4, [(((-(12 : K) * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂ * c₂)), ((((32 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (32 : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂ * c₂)), ((((384 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (896 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (512 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨3, 3, [(((-(4 : K) * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂))]⟩,
       ⟨3, 3, [((((12 : K) * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂)), ((((64 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (64 : K) * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂)), (((-(256 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (256 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂))]⟩,
       ⟨3, 0, [(-(1 : K))]⟩,
       ⟨3, 1, [(-(3 : K)), (-(24 : K) * (v₁ : K) * c₁ - (16 : K) * (v₂ : K) * c₁ - (40 : K) * c₁), (-(96 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ - (128 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ - (416 : K) * (v₁ : K) * c₁ * c₁ + (64 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ - (64 : K) * (v₂ : K) * c₁ * c₁ - (320 : K) * c₁ * c₁)]⟩,
       ⟨3, 0, [((((3 : K) * c₂)) / (c₁)), ((24 : K) * (v₁ : K) * c₂ + (40 : K) * (v₂ : K) * c₂ + (64 : K) * c₂), ((96 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₂ + (320 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₂ + (608 : K) * (v₁ : K) * c₁ * c₂ + (160 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₂ + (800 : K) * (v₂ : K) * c₁ * c₂ + (832 : K) * c₁ * c₂)]⟩,
       ⟨3, 0, [(-(1 : K))]⟩,
       ⟨3, -1, [(((-(1 : K))) / ((3 : K))), ((((24 : K) * (v₁ : K) * c₁ + (16 : K) * (v₂ : K) * c₁ + (40 : K) * c₁)) / ((9 : K))), (((-(288 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ - (384 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ - (672 : K) * (v₁ : K) * c₁ * c₁ - (448 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ - (1088 : K) * (v₂ : K) * c₁ * c₁ - (640 : K) * c₁ * c₁)) / ((27 : K)))]⟩,
       ⟨3, 0, [((c₁) / ((3 : K) * c₂)), (((-(24 : K) * (v₁ : K) * c₁ * c₁ - (40 : K) * (v₂ : K) * c₁ * c₁ - (64 : K) * c₁ * c₁)) / ((9 : K) * c₂)), ((((288 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ + (960 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ + (1248 : K) * (v₁ : K) * c₁ * c₁ * c₁ + (1120 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ + (2720 : K) * (v₂ : K) * c₁ * c₁ * c₁ + (1600 : K) * c₁ * c₁ * c₁)) / ((27 : K) * c₂))]⟩,
       ⟨⟨3, 0, [(-(6 : K))]⟩, ⟨3, 0, [(-(2 : K) * c₁), ((((48 : K) * (v₁ : K) * c₁ * c₁ + (32 : K) * (v₂ : K) * c₁ * c₁ + (80 : K) * c₁ * c₁)) / ((3 : K))), (((-(576 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ - (768 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ - (1344 : K) * (v₁ : K) * c₁ * c₁ * c₁ - (896 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ - (2176 : K) * (v₂ : K) * c₁ * c₁ * c₁ - (1280 : K) * c₁ * c₁ * c₁)) / ((9 : K)))]⟩, ⟨3, 0, [(((2 : K)) / (c₂)), (((-(16 : K) * c₁)) / (c₂))]⟩, ⟨3, 0, [((((2 : K) * c₁)) / ((3 : K) * c₂)), (((-(48 : K) * (v₁ : K) * c₁ * c₁ - (32 : K) * (v₂ : K) * c₁ * c₁ - (80 : K) * c₁ * c₁)) / ((9 : K) * c₂)), ((((576 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ + (768 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ + (1344 : K) * (v₁ : K) * c₁ * c₁ * c₁ + (896 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ + (2176 : K) * (v₂ : K) * c₁ * c₁ * c₁ + (1280 : K) * c₁ * c₁ * c₁)) / ((27 : K) * c₂))]⟩⟩,
       ⟨⟨3, 0, [(-(1 : K))]⟩, ⟨3, -1, [((c₂) / ((24 : K))), (((-(3 : K) * (v₁ : K) * c₁ * c₂ - (5 : K) * (v₂ : K) * c₁ * c₂ - (5 : K) * c₁ * c₂)) / ((9 : K))), ((((36 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₂ + (120 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₂ + (84 : K) * (v₁ : K) * c₁ * c₁ * c₂ + (140 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₂ + (220 : K) * (v₂ : K) * c₁ * c₁ * c₂ + (8 : K) * c₁ * c₁ * c₂)) / ((27 : K)))]⟩, ⟨3, 1, [(((-(8 : K) * c₁)) / (c₂ * c₂))]⟩, ⟨3, 0, [((c₁) / ((3 : K) * c₂)), (((-(24 : K) * (v₁ : K) * c₁ * c₁ - (40 : K) * (v₂ : K) * c₁ * c₁ - (64 : K) * c₁ * c₁)) / ((9 : K) * c₂)), ((((288 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ + (960 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ + (1248 : K) * (v₁ : K) * c₁ * c₁ * c₁ + (1120 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ + (2720 : K) * (v₂ : K) * c₁ * c₁ * c₁ + (1600 : K) * c₁ * c₁ * c₁)) / ((27 : K) * c₂))]⟩⟩,
       ⟨⟨2, 1, [(-(3 : K)), (-(24 : K) * (v₁ : K) * c₁ - (16 : K) * (v₂ : K) * c₁ - (40 : K) * c₁)]⟩, ⟨2, 2, [(-(6 : K) * c₁), (-(48 : K) * (v₁ : K) * c₁ * c₁ - (32 : K) * (v₂ : K) * c₁ * c₁ - (80 : K) * c₁ * c₁)]⟩, ⟨2, 1, [(((3 : K)) / (c₂)), ((((24 : K) * (v₁ : K) * c₁ + (40 : K) * (v₂ : K) * c₁ + (40 : K) * c₁)) / (c₂))]⟩, ⟨2, 2, [((((6 : K) * c₁)) / (c₂)), ((((48 : K) * (v₁ : K) * c₁ * c₁ + (80 : K) * (v₂ : K) * c₁ * c₁ + (128 : K) * c₁ * c₁)) / (c₂))]⟩⟩⟩ := by
  dsimp (config := { zeta := true, beta := true, iota := true, proj := true }) only [B1StepStgCond]
  try generalize h__d1 : (((13 : K) * (v₁ : K)) - ((16 : K) * (v₂ : K)) - (3 : K)) = d__1 at *
  try generalize h__d2 : (((2 : K) * (v₁ : K)) - (v₂ : K) + (1 : K)) = d__2 at *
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
      (by b1_om), by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_zto, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-12 : K) ≠ 0)) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2) hc2))⟩, by b1_jp,
      (by b1_om), by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_zto, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (12 : K) ≠ 0)) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2))⟩, by b1_jp⟩,
     ⟨⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (4 : K) ≠ 0)) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (4 : K) ≠ 0)) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (4 : K) ≠ 0)) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (by norm_num : (-1 : K) ≠ 0), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (by norm_num : (-3 : K) ≠ 0), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero ((by norm_num : (3 : K) ≠ 0)) hc2) (hc1)), by b1_om, by b1_om, by b1_eq⟩,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp⟩⟩

set_option linter.unusedVariables false in
set_option maxHeartbeats 1200000 in
private theorem c3b_lt_L1_cond {K : Type u} [Field K] [CharZero K]
    (v₁ v₂ v₃ : ℤ) {c₁ c₂ : K}
    (hc1 : c₁ ≠ 0) (hc2 : c₂ ≠ 0)
    (hv1 : 0 ≤ v₁)
    (hv2 : v₂ ≤ -2)
    (hv3 : v₃ = 0)
    (hcmp : v₁ + v₂ + 2 < 0)
    (hv_nz1 : (((13 : K) * (v₁ : K)) - ((16 : K) * (v₂ : K)) - (3 : K)) ≠ 0)
    (hv_nz2 : (((2 : K) * (v₁ : K)) - (v₂ : K) + (1 : K)) ≠ 0) :
    B1StepStgCond ⟨.XE (.TL), .XR, .XE (.TL), .XL, .XL, .XE (.TR), .XL, .XE (.TE 0), .XL, .XL, .XL, .XR, .XR, .XE (.TE 0), .XE (.TE 0), .XE (.TE 0)⟩ (v₁) (v₂) (0) c₁ c₂
      ⟨0, (v₁ + 1), (-v₂), (v₁ - v₂)⟩ ⟨0, 0, (-v₂), (-v₂ - 1)⟩ ⟨0, 0, (-v₂), (-v₂ - 1)⟩
      ⟨⟨3, 0, [(-(6 : K))]⟩, ⟨3, 0, [(-(2 : K) * c₁), ((((48 : K) * (v₁ : K) * c₁ * c₁ + (32 : K) * (v₂ : K) * c₁ * c₁ + (80 : K) * c₁ * c₁)) / ((3 : K))), (((-(576 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ - (768 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ - (1344 : K) * (v₁ : K) * c₁ * c₁ * c₁ - (896 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ - (2176 : K) * (v₂ : K) * c₁ * c₁ * c₁ - (1280 : K) * c₁ * c₁ * c₁)) / ((9 : K)))]⟩, ⟨3, 0, [(((2 : K)) / (c₂)), (((-(16 : K) * c₁)) / (c₂))]⟩, ⟨3, 0, [((((2 : K) * c₁)) / ((3 : K) * c₂)), (((-(48 : K) * (v₁ : K) * c₁ * c₁ - (32 : K) * (v₂ : K) * c₁ * c₁ - (80 : K) * c₁ * c₁)) / ((9 : K) * c₂)), ((((576 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ + (768 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ + (1344 : K) * (v₁ : K) * c₁ * c₁ * c₁ + (896 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ + (2176 : K) * (v₂ : K) * c₁ * c₁ * c₁ + (1280 : K) * c₁ * c₁ * c₁)) / ((27 : K) * c₂))]⟩⟩
      ⟨⟨3, 0, [(-(4 : K))]⟩, ⟨3, 1, [(((-(4 : K) * c₁)) / ((3 : K)))]⟩, ⟨4, 0, [(((3 : K)) / (c₂))]⟩, ⟨4, 1, [((c₁) / (c₂))]⟩⟩
      ⟨⟨3, 0, [(-(2 : K))]⟩, ⟨3, 1, [(-(6 : K) * c₁)]⟩, ⟨4, 0, [(((1 : K)) / (c₂))]⟩, ⟨4, 1, [((((3 : K) * c₁)) / (c₂))]⟩⟩
      ⟨0, (v₁ + 1), (-v₂), (v₁ - v₂)⟩ ⟨0, (v₁ + v₂ + 2), (-2 * v₂ - 1), (v₁ - v₂)⟩ ⟨0, (-v₁ - 1), (-v₂), (-v₁ - v₂ - 2)⟩
      ⟨⟨3, 0, [(((-(4 : K) * c₁)) / (c₂)), ((((96 : K) * (v₁ : K) * c₁ * c₁ + (64 : K) * (v₂ : K) * c₁ * c₁ + (160 : K) * c₁ * c₁)) / ((3 : K) * c₂)), (((-(1152 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ - (1536 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ - (2688 : K) * (v₁ : K) * c₁ * c₁ * c₁ - (1792 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ - (4352 : K) * (v₂ : K) * c₁ * c₁ * c₁ - (2560 : K) * c₁ * c₁ * c₁)) / ((9 : K) * c₂))]⟩,
       ⟨3, 1, [(((-(4 : K) * c₁)) / (c₂))]⟩,
       ⟨3, 1, [(((-(6 : K) * c₁)) / (c₂))]⟩,
       ⟨3, 0, [(24 : K)]⟩,
       ⟨3, 0, [(((-(4 : K))) / (c₂)), ((((140 : K) * c₁)) / (c₂))]⟩,
       ⟨3, 1, [(((-(54 : K) * c₁)) / (c₂ * c₂))]⟩,
       ⟨3, 0, [((((2 : K) * c₁)) / ((3 : K) * c₂ * c₂)), (((-(48 : K) * (v₁ : K) * c₁ * c₁ - (32 : K) * (v₂ : K) * c₁ * c₁ - (242 : K) * c₁ * c₁)) / ((9 : K) * c₂ * c₂)), ((((576 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ + (768 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ + (5232 : K) * (v₁ : K) * c₁ * c₁ * c₁ + (896 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ + (4768 : K) * (v₂ : K) * c₁ * c₁ * c₁ + (7760 : K) * c₁ * c₁ * c₁)) / ((27 : K) * c₂ * c₂))]⟩,
       ⟨3, 2, [((((3 : K) * c₁ * c₁)) / (c₂ * c₂))]⟩,
       ⟨3, 0, [(((-(32 : K) * c₁)) / (c₂)), ((((768 : K) * (v₁ : K) * c₁ * c₁ + (512 : K) * (v₂ : K) * c₁ * c₁ + (1280 : K) * c₁ * c₁)) / ((3 : K) * c₂)), (((-(9216 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ - (12288 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ - (21504 : K) * (v₁ : K) * c₁ * c₁ * c₁ - (14336 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ - (34816 : K) * (v₂ : K) * c₁ * c₁ * c₁ - (20480 : K) * c₁ * c₁ * c₁)) / ((9 : K) * c₂))]⟩,
       ⟨3, 2, [(((-(4 : K) * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂)), ((((96 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ + (64 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (160 : K) * c₁ * c₁ * c₁ * c₁)) / ((3 : K) * c₂ * c₂ * c₂)), (((-(1152 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (1536 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (2688 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (1792 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (4352 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (2560 : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / ((9 : K) * c₂ * c₂ * c₂))]⟩,
       ⟨3, 2, [((((24 : K) * c₁ * c₁ * c₁)) / (c₂ * c₂)), (((-(192 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ - (128 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (320 : K) * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂)), ((((2304 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (3072 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (5376 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (3584 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (8704 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (5120 : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / ((3 : K) * c₂ * c₂))]⟩,
       ⟨3, 2, [(((-(144 : K) * c₁ * c₁)) / (c₂))]⟩,
       ⟨3, 1, [(((-(16 : K) * c₁ * c₁)) / ((9 : K) * c₂)), ((((384 : K) * (v₁ : K) * c₁ * c₁ * c₁ + (256 : K) * (v₂ : K) * c₁ * c₁ * c₁ - (656 : K) * c₁ * c₁ * c₁)) / ((27 : K) * c₂)), (((-(4608 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ - (6144 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (20352 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ - (7168 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (3328 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (41600 : K) * c₁ * c₁ * c₁ * c₁)) / ((81 : K) * c₂))]⟩,
       ⟨3, 2, [(((-(96 : K) * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂)), ((((768 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ + (512 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (1280 : K) * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂)), (((-(9216 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (12288 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (21504 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (14336 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (34816 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (20480 : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / ((3 : K) * c₂ * c₂ * c₂))]⟩,
       ⟨3, 0, [((8 : K) * c₁), (((-(192 : K) * (v₁ : K) * c₁ * c₁ - (128 : K) * (v₂ : K) * c₁ * c₁ - (320 : K) * c₁ * c₁)) / ((3 : K))), ((((2304 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ + (3072 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ + (5376 : K) * (v₁ : K) * c₁ * c₁ * c₁ + (3584 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ + (8704 : K) * (v₂ : K) * c₁ * c₁ * c₁ + (5120 : K) * c₁ * c₁ * c₁)) / ((9 : K)))]⟩,
       ⟨3, 0, [(((-(4 : K) * c₁)) / ((3 : K) * c₂)), ((((96 : K) * (v₁ : K) * c₁ * c₁ + (64 : K) * (v₂ : K) * c₁ * c₁ + (160 : K) * c₁ * c₁)) / ((9 : K) * c₂)), (((-(1152 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ - (1536 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ - (2688 : K) * (v₁ : K) * c₁ * c₁ * c₁ - (1792 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ - (4352 : K) * (v₂ : K) * c₁ * c₁ * c₁ - (2560 : K) * c₁ * c₁ * c₁)) / ((27 : K) * c₂))]⟩,
       ⟨3, -1, [(((-c₂ * c₂)) / ((54 : K) * c₁)), (((-c₂ * c₂)) / ((2 : K)))]⟩,
       ⟨3, 2, [((((9 : K) * c₁)) / ((2 : K))), ((36 : K) * (v₁ : K) * c₁ * c₁ + (24 : K) * (v₂ : K) * c₁ * c₁ + (60 : K) * c₁ * c₁), ((144 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ + (192 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ + (624 : K) * (v₁ : K) * c₁ * c₁ * c₁ - (96 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ + (96 : K) * (v₂ : K) * c₁ * c₁ * c₁ + (480 : K) * c₁ * c₁ * c₁)]⟩,
       ⟨3, 0, [(1 : K), (-(35 : K) * c₁)]⟩,
       ⟨3, 0, [(1 : K), ((27 : K) * c₁)]⟩,
       ⟨3, 0, [(1 : K), (-(27 : K) * c₁)]⟩,
       ⟨3, 0, [c₁, (-(35 : K) * (v₁ : K) * c₁ * c₁), ((((1225 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ - (1225 : K) * (v₁ : K) * c₁ * c₁ * c₁)) / ((2 : K)))]⟩,
       ⟨3, 0, [c₂, (-(35 : K) * (v₂ : K) * c₁ * c₂), ((((1225 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₂ - (1225 : K) * (v₂ : K) * c₁ * c₁ * c₂)) / ((2 : K)))]⟩,
       ⟨3, 0, [(1 : K)]⟩,
       ⟨1, 0, [c₁]⟩,
       ⟨1, 0, [c₂]⟩,
       ⟨3, 0, [(1 : K)]⟩,
       ⟨1, 0, [c₁]⟩,
       ⟨3, 0, [c₂, (-(27 : K) * (v₂ : K) * c₁ * c₂), ((((729 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₂ - (729 : K) * (v₂ : K) * c₁ * c₁ * c₂)) / ((2 : K)))]⟩,
       ⟨3, 0, [(1 : K)]⟩,
       ⟨3, 0, [(((-(4 : K) * c₁)) / (c₂)), ((((140 : K) * (v₁ : K) * c₁ * c₁ + (140 : K) * c₁ * c₁)) / (c₂)), (((-(2450 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ - (2450 : K) * (v₁ : K) * c₁ * c₁ * c₁)) / (c₂))]⟩,
       ⟨3, 0, [(20 : K), ((140 : K) * (v₂ : K) * c₁ + (140 : K) * c₁), (-(2450 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ - (2450 : K) * (v₂ : K) * c₁ * c₁)]⟩,
       ⟨3, 0, [((((80 : K) * c₁)) / ((3 : K) * c₂)), (((-(1920 : K) * (v₁ : K) * c₁ * c₁ + (400 : K) * (v₂ : K) * c₁ * c₁ - (1520 : K) * c₁ * c₁)) / ((9 : K) * c₂)), ((((23040 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ - (9600 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ + (13440 : K) * (v₁ : K) * c₁ * c₁ * c₁ - (79240 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ - (95240 : K) * (v₂ : K) * c₁ * c₁ * c₁ - (16000 : K) * c₁ * c₁ * c₁)) / ((27 : K) * c₂))]⟩,
       ⟨1, 1, [(((-(54 : K) * c₁ * c₁)) / (c₂ * c₂))]⟩,
       ⟨3, 0, [(1 : K)]⟩,
       ⟨3, 2, [((((3 : K) * c₁ * c₁)) / (c₂ * c₂))]⟩,
       ⟨3, 2, [((((2 : K) * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂)), (((-(48 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ - (194 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (242 : K) * c₁ * c₁ * c₁ * c₁)) / ((3 : K) * c₂ * c₂ * c₂)), ((((576 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (4656 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (5232 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (10049 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (17809 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (7760 : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / ((9 : K) * c₂ * c₂ * c₂))]⟩,
       ⟨3, 2, [((((3 : K) * c₁ * c₁)) / (c₂ * c₂))]⟩,
       ⟨3, 2, [(((-(2 : K) * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂)), ((((48 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ + (194 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (242 : K) * c₁ * c₁ * c₁ * c₁)) / ((3 : K) * c₂ * c₂ * c₂)), (((-(576 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (4656 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (5232 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (10049 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (17809 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (7760 : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / ((9 : K) * c₂ * c₂ * c₂))]⟩,
       ⟨3, 2, [(((-(8 : K) * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂ * c₂)), ((((1032 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (776 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (1808 : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / ((3 : K) * c₂ * c₂ * c₂ * c₂)), (((-(66564 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (100104 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (186828 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (40196 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (152716 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (132680 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / ((9 : K) * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨3, 2, [(((-(8 : K) * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂ * c₂)), ((((1032 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (776 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (1808 : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / ((3 : K) * c₂ * c₂ * c₂ * c₂)), (((-(66564 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (100104 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (186828 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (40196 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (152716 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (132680 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / ((9 : K) * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨2, 2, [(((-(152 : K) * c₁ * c₁ * c₁ * c₁)) / ((3 : K) * c₂ * c₂ * c₂ * c₂)), ((((7296 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (13816 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (21112 : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / ((9 : K) * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨3, 2, [(((-(16 : K) * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂)), ((((1356 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ + (64 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (1420 : K) * c₁ * c₁ * c₁ * c₁)) / ((3 : K) * c₂ * c₂ * c₂)), (((-(67302 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (1536 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (68838 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (1792 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (4352 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (2560 : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / ((9 : K) * c₂ * c₂ * c₂))]⟩,
       ⟨3, 2, [((((64 : K) * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂)), (((-(564 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ + (464 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (100 : K) * c₁ * c₁ * c₁ * c₁)) / ((3 : K) * c₂ * c₂ * c₂)), (((-(44262 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (11136 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (55398 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (81032 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (99592 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (18560 : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / ((9 : K) * c₂ * c₂ * c₂))]⟩,
       ⟨3, 0, [(-(1 : K))]⟩,
       ⟨2, 0, [(((-(19 : K))) / ((3 : K))), (((-(1539 : K) * (v₁ : K) * c₁ - (116 : K) * (v₂ : K) * c₁ - (1655 : K) * c₁)) / ((9 : K)))]⟩,
       ⟨3, 0, [((((8 : K) * c₂)) / (c₁)), ((((641 : K) * (v₁ : K) * c₂ + (556 : K) * (v₂ : K) * c₂ + (1197 : K) * c₂)) / ((2 : K))), ((((23083 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₂ + (44158 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₂ + (113407 : K) * (v₁ : K) * c₁ * c₂ + (13588 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₂ + (87770 : K) * (v₂ : K) * c₁ * c₂ + (120348 : K) * c₁ * c₂)) / ((4 : K)))]⟩,
       ⟨1, 0, [(-(1 : K))]⟩,
       ⟨1, 0, [(((-(3 : K))) / ((19 : K)))]⟩,
       ⟨3, 0, [((c₁) / ((8 : K) * c₂)), (((-(641 : K) * (v₁ : K) * c₁ * c₁ - (556 : K) * (v₂ : K) * c₁ * c₁ - (1197 : K) * c₁ * c₁)) / ((128 : K) * c₂)), ((((226217 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ + (359528 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ + (627298 : K) * (v₁ : K) * c₁ * c₁ * c₁ + (200432 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ + (628904 : K) * (v₂ : K) * c₁ * c₁ * c₁ + (470025 : K) * c₁ * c₁ * c₁)) / ((2048 : K) * c₂))]⟩,
       ⟨⟨1, 0, [(-(24 : K))]⟩, ⟨1, 0, [(((-(24 : K) * c₁)) / ((19 : K)))]⟩, ⟨1, 0, [(((4 : K)) / (c₂))]⟩, ⟨1, 0, [((((4 : K) * c₁)) / ((19 : K) * c₂))]⟩⟩,
       ⟨⟨3, 0, [(-(1 : K))]⟩, ⟨3, -1, [((c₂) / ((432 : K))), (((-(641 : K) * (v₁ : K) * c₁ * c₂ - (556 : K) * (v₂ : K) * c₁ * c₂ - (765 : K) * c₁ * c₂)) / ((6912 : K))), ((((226217 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₂ + (359528 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₂ + (350386 : K) * (v₁ : K) * c₁ * c₁ * c₂ + (200432 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₂ + (388712 : K) * (v₂ : K) * c₁ * c₁ * c₂ - (47079 : K) * c₁ * c₁ * c₂)) / ((110592 : K)))]⟩, ⟨3, 1, [(((-(54 : K) * c₁)) / (c₂ * c₂))]⟩, ⟨3, 0, [((c₁) / ((8 : K) * c₂)), (((-(641 : K) * (v₁ : K) * c₁ * c₁ - (556 : K) * (v₂ : K) * c₁ * c₁ - (1197 : K) * c₁ * c₁)) / ((128 : K) * c₂)), ((((226217 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ + (359528 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ + (627298 : K) * (v₁ : K) * c₁ * c₁ * c₁ + (200432 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ + (628904 : K) * (v₂ : K) * c₁ * c₁ * c₁ + (470025 : K) * c₁ * c₁ * c₁)) / ((2048 : K) * c₂))]⟩⟩,
       ⟨⟨2, 0, [(((-(19 : K))) / ((3 : K))), (((-(1539 : K) * (v₁ : K) * c₁ - (116 : K) * (v₂ : K) * c₁ - (1655 : K) * c₁)) / ((9 : K)))]⟩, ⟨2, 2, [(((-(57 : K) * c₁)) / ((2 : K))), (((-(1995 : K) * (v₁ : K) * c₁ * c₁ - (420 : K) * (v₂ : K) * c₁ * c₁ - (2415 : K) * c₁ * c₁)) / ((2 : K)))]⟩, ⟨2, 0, [(((16 : K)) / ((3 : K) * c₂)), ((((1539 : K) * (v₁ : K) * c₁ + (1412 : K) * (v₂ : K) * c₁ + (1655 : K) * c₁)) / ((9 : K) * c₂))]⟩, ⟨2, 2, [((((24 : K) * c₁)) / (c₂)), ((((1923 : K) * (v₁ : K) * c₁ * c₁ + (1668 : K) * (v₂ : K) * c₁ * c₁ + (3591 : K) * c₁ * c₁)) / ((2 : K) * c₂))]⟩⟩⟩ := by
  dsimp (config := { zeta := true, beta := true, iota := true, proj := true }) only [B1StepStgCond]
  try generalize h__d1 : (((13 : K) * (v₁ : K)) - ((16 : K) * (v₂ : K)) - (3 : K)) = d__1 at *
  try generalize h__d2 : (((2 : K) * (v₁ : K)) - (v₂ : K) + (1 : K)) = d__2 at *
  refine ⟨⟨by omega, by omega, by omega, by omega, by omega, by omega,
      by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
      by omega, by omega, by omega, by omega⟩,
     ⟨by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero ((by norm_num : (-4 : K) ≠ 0)) (hc2))⟩, by b1_jp,
      (by b1_om), by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero ((by norm_num : (2 : K) ≠ 0)) hc1) (mul_ne_zero (mul_ne_zero ((by norm_num : (3 : K) ≠ 0)) hc2) hc2))⟩, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-16 : K) ≠ 0)) hc1) hc1) (mul_ne_zero ((by norm_num : (9 : K) ≠ 0)) hc2))⟩, by b1_jp,
      (by b1_om), by b1_jp⟩,
     ⟨⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-96 : K) ≠ 0)) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-96 : K) ≠ 0)) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-96 : K) ≠ 0)) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero ((by norm_num : (-32 : K) ≠ 0)) hc1) (hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero ((by norm_num : (-32 : K) ≠ 0)) hc1) (hc2)), by b1_om, by b1_om, by b1_eq⟩,
      by b1_jp,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (3 : K) ≠ 0)) hc1) hc1) (mul_ne_zero (hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩⟩,
     ⟨by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev⟩,
     ⟨by b1_jp, ⟨by b1_om, by b1_om, by b1_om, by b1_zto, by b1_nz_goal (by norm_num : (20 : K) ≠ 0)⟩, by b1_jp, by b1_jp,
      by b1_jp, (by b1_om), by b1_jp,
      by b1_jp, by b1_jp, (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_zto, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-152 : K) ≠ 0)) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (3 : K) ≠ 0)) hc2) hc2) hc2) hc2))⟩, by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_zto, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-16 : K) ≠ 0)) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2))⟩, by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_zto, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (64 : K) ≠ 0)) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2))⟩, by b1_jp⟩,
     ⟨⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (8 : K) ≠ 0)) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (8 : K) ≠ 0)) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (8 : K) ≠ 0)) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (by norm_num : (-1 : K) ≠ 0), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero ((by norm_num : (-19 : K) ≠ 0)) ((by norm_num : (3 : K) ≠ 0))), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero ((by norm_num : (8 : K) ≠ 0)) hc2) (hc1)), by b1_om, by b1_om, by b1_eq⟩,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp⟩⟩

set_option linter.unusedVariables false in
set_option maxHeartbeats 1200000 in
private theorem c3b_lt_L2_cond {K : Type u} [Field K] [CharZero K]
    (v₁ v₂ v₃ : ℤ) {c₁ c₂ : K}
    (hc1 : c₁ ≠ 0) (hc2 : c₂ ≠ 0)
    (hv1 : 0 ≤ v₁)
    (hv2 : v₂ ≤ -2)
    (hv3 : v₃ = 0)
    (hcmp : v₁ + v₂ + 2 < 0)
    (hv_nz1 : (((13 : K) * (v₁ : K)) - ((16 : K) * (v₂ : K)) - (3 : K)) ≠ 0)
    (hv_nz2 : (((2 : K) * (v₁ : K)) - (v₂ : K) + (1 : K)) ≠ 0) :
    B1StepStgCond ⟨.XE (.TL), .XR, .XE (.TL), .XL, .XL, .XE (.TR), .XL, .XE (.TR), .XL, .XL, .XL, .XR, .XR, .XE (.TE 1), .XL, .XE (.TE 1)⟩ (v₁) (v₂) (0) c₁ c₂
      ⟨0, (v₁ + v₂ + 2), (-2 * v₂ - 1), (v₁ - v₂)⟩ ⟨0, (v₁ + v₂ + 2), (-2 * v₂ - 1), (v₁ - v₂)⟩ ⟨(v₂ + 1), (v₂ + 1), 1, 0⟩
      ⟨⟨3, 0, [(-(1 : K))]⟩, ⟨3, -1, [((c₂) / ((24 : K))), (((-(3 : K) * (v₁ : K) * c₁ * c₂ - (5 : K) * (v₂ : K) * c₁ * c₂ - (5 : K) * c₁ * c₂)) / ((9 : K))), ((((36 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₂ + (120 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₂ + (84 : K) * (v₁ : K) * c₁ * c₁ * c₂ + (140 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₂ + (220 : K) * (v₂ : K) * c₁ * c₁ * c₂ + (8 : K) * c₁ * c₁ * c₂)) / ((27 : K)))]⟩, ⟨3, 1, [(((-(8 : K) * c₁)) / (c₂ * c₂))]⟩, ⟨3, 0, [((c₁) / ((3 : K) * c₂)), (((-(24 : K) * (v₁ : K) * c₁ * c₁ - (40 : K) * (v₂ : K) * c₁ * c₁ - (64 : K) * c₁ * c₁)) / ((9 : K) * c₂)), ((((288 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ + (960 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ + (1248 : K) * (v₁ : K) * c₁ * c₁ * c₁ + (1120 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ + (2720 : K) * (v₂ : K) * c₁ * c₁ * c₁ + (1600 : K) * c₁ * c₁ * c₁)) / ((27 : K) * c₂))]⟩⟩
      ⟨⟨3, 0, [(-(1 : K))]⟩, ⟨3, -1, [((c₂) / ((432 : K))), (((-(641 : K) * (v₁ : K) * c₁ * c₂ - (556 : K) * (v₂ : K) * c₁ * c₂ - (765 : K) * c₁ * c₂)) / ((6912 : K))), ((((226217 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₂ + (359528 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₂ + (350386 : K) * (v₁ : K) * c₁ * c₁ * c₂ + (200432 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₂ + (388712 : K) * (v₂ : K) * c₁ * c₁ * c₂ - (47079 : K) * c₁ * c₁ * c₂)) / ((110592 : K)))]⟩, ⟨3, 1, [(((-(54 : K) * c₁)) / (c₂ * c₂))]⟩, ⟨3, 0, [((c₁) / ((8 : K) * c₂)), (((-(641 : K) * (v₁ : K) * c₁ * c₁ - (556 : K) * (v₂ : K) * c₁ * c₁ - (1197 : K) * c₁ * c₁)) / ((128 : K) * c₂)), ((((226217 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ + (359528 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ + (627298 : K) * (v₁ : K) * c₁ * c₁ * c₁ + (200432 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ + (628904 : K) * (v₂ : K) * c₁ * c₁ * c₁ + (470025 : K) * c₁ * c₁ * c₁)) / ((2048 : K) * c₂))]⟩⟩
      ⟨⟨3, 0, [(-(2 : K))]⟩, ⟨3, 1, [(-(3 : K) * c₁)]⟩, ⟨4, 0, [(((2 : K)) / (c₂))]⟩, ⟨4, 1, [((((3 : K) * c₁)) / (c₂))]⟩⟩
      ⟨0, (v₁ + 1), (-v₂), (v₁ - v₂)⟩ ⟨0, (v₁ + v₂ + 2), (-2 * v₂ - 1), (v₁ - v₂)⟩ ⟨(v₂ + 1), (v₂ + 1), 1, 0⟩
      ⟨⟨3, 0, [(((-c₁)) / ((3 : K) * c₂)), ((((24 : K) * (v₁ : K) * c₁ * c₁ + (40 : K) * (v₂ : K) * c₁ * c₁ + (64 : K) * c₁ * c₁)) / ((9 : K) * c₂)), (((-(288 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ - (960 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ - (1248 : K) * (v₁ : K) * c₁ * c₁ * c₁ - (1120 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ - (2720 : K) * (v₂ : K) * c₁ * c₁ * c₁ - (1600 : K) * c₁ * c₁ * c₁)) / ((27 : K) * c₂))]⟩,
       ⟨3, 0, [(((-c₁)) / ((8 : K) * c₂)), ((((641 : K) * (v₁ : K) * c₁ * c₁ + (556 : K) * (v₂ : K) * c₁ * c₁ + (1197 : K) * c₁ * c₁)) / ((128 : K) * c₂)), (((-(226217 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ - (359528 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ - (627298 : K) * (v₁ : K) * c₁ * c₁ * c₁ - (200432 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ - (628904 : K) * (v₂ : K) * c₁ * c₁ * c₁ - (470025 : K) * c₁ * c₁ * c₁)) / ((2048 : K) * c₂))]⟩,
       ⟨3, 1, [(((-(6 : K) * c₁)) / (c₂))]⟩,
       ⟨3, 0, [(1 : K)]⟩,
       ⟨3, 1, [((((16 : K) * c₁)) / (c₂ * c₂)), (((-(162 : K) * c₁ * c₁)) / (c₂ * c₂))]⟩,
       ⟨3, 2, [((((162 : K) * c₁ * c₁)) / (c₂ * c₂ * c₂))]⟩,
       ⟨3, 0, [((((2 : K) * c₁)) / ((3 : K) * c₂ * c₂)), (((-(192 : K) * (v₁ : K) * c₁ * c₁ - (320 : K) * (v₂ : K) * c₁ * c₁ - (755 : K) * c₁ * c₁)) / ((36 : K) * c₂ * c₂)), ((((576 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ + (1920 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ + (3954 : K) * (v₁ : K) * c₁ * c₁ * c₁ + (2240 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ + (7870 : K) * (v₂ : K) * c₁ * c₁ * c₁ + (5630 : K) * c₁ * c₁ * c₁)) / ((27 : K) * c₂ * c₂))]⟩,
       ⟨3, 1, [((((3 : K) * c₁ * c₁)) / ((8 : K) * c₂ * c₂)), (((-(1923 : K) * (v₁ : K) * c₁ * c₁ * c₁ - (1668 : K) * (v₂ : K) * c₁ * c₁ * c₁ - (3591 : K) * c₁ * c₁ * c₁)) / ((128 : K) * c₂ * c₂)), ((((678651 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ + (1078584 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (1881894 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ + (601296 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (1886712 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (1410075 : K) * c₁ * c₁ * c₁ * c₁)) / ((2048 : K) * c₂ * c₂))]⟩,
       ⟨3, 0, [(((-(2 : K) * c₁)) / ((3 : K) * c₂)), ((((48 : K) * (v₁ : K) * c₁ * c₁ + (80 : K) * (v₂ : K) * c₁ * c₁ + (128 : K) * c₁ * c₁)) / ((9 : K) * c₂)), (((-(576 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ - (1920 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ - (2496 : K) * (v₁ : K) * c₁ * c₁ * c₁ - (2240 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ - (5440 : K) * (v₂ : K) * c₁ * c₁ * c₁ - (3200 : K) * c₁ * c₁ * c₁)) / ((27 : K) * c₂))]⟩,
       ⟨3, 1, [(((-c₁ * c₁ * c₁)) / ((4 : K) * c₂ * c₂ * c₂)), ((((2307 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ + (2308 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (4615 : K) * c₁ * c₁ * c₁ * c₁)) / ((192 : K) * c₂ * c₂ * c₂)), (((-(2848113 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (5352744 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (9313266 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (3158128 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (10362728 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (8317009 : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / ((9216 : K) * c₂ * c₂ * c₂))]⟩,
       ⟨3, 0, [(((-c₁ * c₁)) / ((64 : K) * c₂)), ((((2307 : K) * (v₁ : K) * c₁ * c₁ * c₁ + (2308 : K) * (v₂ : K) * c₁ * c₁ * c₁ + (4231 : K) * c₁ * c₁ * c₁)) / ((3072 : K) * c₂)), (((-(2848113 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ - (5352744 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (8427378 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ - (3158128 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (9476456 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (6544849 : K) * c₁ * c₁ * c₁ * c₁)) / ((147456 : K) * c₂))]⟩,
       ⟨3, 1, [(((-(3 : K) * c₁ * c₁)) / ((8 : K) * c₂)), ((((1923 : K) * (v₁ : K) * c₁ * c₁ * c₁ + (1668 : K) * (v₂ : K) * c₁ * c₁ * c₁ + (3591 : K) * c₁ * c₁ * c₁)) / ((128 : K) * c₂)), (((-(678651 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ - (1078584 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (1881894 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ - (601296 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (1886712 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (1410075 : K) * c₁ * c₁ * c₁ * c₁)) / ((2048 : K) * c₂))]⟩,
       ⟨3, -1, [((c₁) / ((648 : K))), (((-(2307 : K) * (v₁ : K) * c₁ * c₁ - (2308 : K) * (v₂ : K) * c₁ * c₁ - (2833 : K) * c₁ * c₁)) / ((31104 : K))), ((((2848113 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ + (5352744 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ + (5202192 : K) * (v₁ : K) * c₁ * c₁ * c₁ + (3158128 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ + (6249872 : K) * (v₂ : K) * c₁ * c₁ * c₁ + (279703 : K) * c₁ * c₁ * c₁)) / ((1492992 : K)))]⟩,
       ⟨3, 1, [(((-c₁ * c₁ * c₁)) / ((4 : K) * c₂ * c₂ * c₂)), ((((2307 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ + (2308 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (4615 : K) * c₁ * c₁ * c₁ * c₁)) / ((192 : K) * c₂ * c₂ * c₂)), (((-(2848113 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (5352744 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (9313266 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (3158128 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (10362728 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (8317009 : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / ((9216 : K) * c₂ * c₂ * c₂))]⟩,
       ⟨3, -1, [(((-c₂)) / ((24 : K))), ((((3 : K) * (v₁ : K) * c₁ * c₂ + (5 : K) * (v₂ : K) * c₁ * c₂ + (5 : K) * c₁ * c₂)) / ((9 : K))), (((-(36 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₂ - (120 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₂ - (84 : K) * (v₁ : K) * c₁ * c₁ * c₂ - (140 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₂ - (220 : K) * (v₂ : K) * c₁ * c₁ * c₂ - (8 : K) * c₁ * c₁ * c₂)) / ((27 : K)))]⟩,
       ⟨3, 0, [(((-(2 : K) * c₁)) / ((3 : K) * c₂)), ((((48 : K) * (v₁ : K) * c₁ * c₁ + (80 : K) * (v₂ : K) * c₁ * c₁ + (128 : K) * c₁ * c₁)) / ((9 : K) * c₂)), (((-(576 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ - (1920 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ - (2496 : K) * (v₁ : K) * c₁ * c₁ * c₁ - (2240 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ - (5440 : K) * (v₂ : K) * c₁ * c₁ * c₁ - (3200 : K) * c₁ * c₁ * c₁)) / ((27 : K) * c₂))]⟩,
       ⟨3, -2, [(((c₂ * c₂ * c₂)) / ((162 : K) * c₁ * c₁)), ((((11 : K) * c₂ * c₂ * c₂)) / ((48 : K) * c₁)), (((c₂ * c₂ * c₂)) / ((2 : K)))]⟩,
       ⟨3, 1, [((((9 : K) * c₁)) / ((16 : K))), (((-(4617 : K) * (v₁ : K) * c₁ * c₁ - (3084 : K) * (v₂ : K) * c₁ * c₁ - (7701 : K) * c₁ * c₁)) / ((256 : K))), ((((1371249 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ + (1610280 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ + (2764530 : K) * (v₁ : K) * c₁ * c₁ * c₁ + (859248 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ + (2268264 : K) * (v₂ : K) * c₁ * c₁ * c₁ + (1192017 : K) * c₁ * c₁ * c₁)) / ((4096 : K)))]⟩,
       ⟨3, 0, [(1 : K), (((-(17 : K) * c₁)) / ((8 : K))), (-(81 : K) * c₁ * c₁)]⟩,
       ⟨3, 0, [(1 : K), ((((297 : K) * c₁)) / ((8 : K))), ((81 : K) * c₁ * c₁)]⟩,
       ⟨3, 0, [(1 : K), (((-(81 : K) * c₁)) / ((8 : K))), (-(81 : K) * c₁ * c₁)]⟩,
       ⟨2, 0, [c₁, (((-(17 : K) * (v₁ : K) * c₁ * c₁)) / ((8 : K)))]⟩,
       ⟨2, 0, [c₂, (((-(17 : K) * (v₂ : K) * c₁ * c₂)) / ((8 : K)))]⟩,
       ⟨3, 0, [(1 : K)]⟩,
       ⟨1, 0, [c₁]⟩,
       ⟨1, 0, [c₂]⟩,
       ⟨3, 0, [(1 : K)]⟩,
       ⟨1, 0, [c₁]⟩,
       ⟨3, 0, [c₂, (((-(81 : K) * (v₂ : K) * c₁ * c₂)) / ((8 : K))), ((((6561 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₂ - (16929 : K) * (v₂ : K) * c₁ * c₁ * c₂)) / ((128 : K)))]⟩,
       ⟨3, 0, [(1 : K)]⟩,
       ⟨2, 1, [((((16 : K) * c₁ * c₁)) / (c₂ * c₂)), (((-(34 : K) * (v₁ : K) * c₁ * c₁ * c₁ - (162 : K) * c₁ * c₁ * c₁)) / (c₂ * c₂))]⟩,
       ⟨3, 0, [(1 : K), ((((16 : K) * c₁)) / (c₂)), (((-(34 : K) * (v₂ : K) * c₁ * c₁ - (162 : K) * c₁ * c₁)) / (c₂))]⟩,
       ⟨3, 0, [((((2 : K) * c₁)) / ((3 : K) * c₂)), (((-(48 : K) * (v₁ : K) * c₁ * c₁ * c₂ - (80 : K) * (v₂ : K) * c₁ * c₁ * c₂ - (128 : K) * c₁ * c₁ * c₂ + (96 : K) * c₁ * c₁)) / ((9 : K) * c₂ * c₂)), ((((576 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₂ + (1920 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂ + (2496 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₂ - (2304 : K) * (v₁ : K) * c₁ * c₁ * c₁ + (2240 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂ + (5440 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂ - (4452 : K) * (v₂ : K) * c₁ * c₁ * c₁ + (3200 : K) * c₁ * c₁ * c₁ * c₂ - (9060 : K) * c₁ * c₁ * c₁)) / ((27 : K) * c₂ * c₂))]⟩,
       ⟨1, 2, [((((162 : K) * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂))]⟩,
       ⟨3, 0, [(1 : K)]⟩,
       ⟨3, 1, [((((3 : K) * c₁ * c₁)) / ((8 : K) * c₂ * c₂)), (((-(1923 : K) * (v₁ : K) * c₁ * c₁ * c₁ - (1668 : K) * (v₂ : K) * c₁ * c₁ * c₁ - (3591 : K) * c₁ * c₁ * c₁)) / ((128 : K) * c₂ * c₂)), ((((678651 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ + (1078584 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (1881894 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ + (601296 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (1886712 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (1410075 : K) * c₁ * c₁ * c₁ * c₁)) / ((2048 : K) * c₂ * c₂))]⟩,
       ⟨3, 1, [(((c₁ * c₁ * c₁)) / ((4 : K) * c₂ * c₂ * c₂)), (((-(2307 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ - (2794 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (5101 : K) * c₁ * c₁ * c₁ * c₁)) / ((192 : K) * c₂ * c₂ * c₂)), ((((2848113 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (6473946 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (10434468 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (4397914 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (13658780 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (10373275 : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / ((9216 : K) * c₂ * c₂ * c₂))]⟩,
       ⟨1, 1, [((((3 : K) * c₁ * c₁)) / ((8 : K) * c₂ * c₂))]⟩,
       ⟨3, 1, [(((-c₁ * c₁ * c₁)) / ((4 : K) * c₂ * c₂ * c₂)), ((((2307 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ + (2794 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (5101 : K) * c₁ * c₁ * c₁ * c₁)) / ((192 : K) * c₂ * c₂ * c₂)), (((-(2848113 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (6473946 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (10434468 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (4397914 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (13658780 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (10373275 : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / ((9216 : K) * c₂ * c₂ * c₂))]⟩,
       ⟨2, 2, [((((4 : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂ * c₂ * c₂)), (((-(2409 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (2794 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (5587 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / ((12 : K) * c₂ * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 2, [((((4 : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨2, 2, [(((-(8 : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / ((3 : K) * c₂ * c₂ * c₂ * c₂ * c₂)), ((((2691 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (3536 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (6611 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / ((18 : K) * c₂ * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨3, 1, [(((-c₁ * c₁ * c₁)) / ((4 : K) * c₂ * c₂ * c₂)), ((((2307 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ + (2308 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (4615 : K) * c₁ * c₁ * c₁ * c₁)) / ((192 : K) * c₂ * c₂ * c₂)), (((-(2848113 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (5352744 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (9313266 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (3158128 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (10362728 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (8317009 : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / ((9216 : K) * c₂ * c₂ * c₂))]⟩,
       ⟨2, 2, [((((4 : K) * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂ * c₂)), (((-(2307 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (2410 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (5101 : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / ((12 : K) * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 0, [(-(1 : K))]⟩,
       ⟨2, 0, [(((2 : K)) / ((3 : K))), (((-(141 : K) * (v₁ : K) * c₁ - (371 : K) * (v₂ : K) * c₁ - (512 : K) * c₁)) / ((36 : K)))]⟩,
       ⟨2, 0, [(((-c₂)) / (c₁)), (((-(17 : K) * (v₁ : K) * c₂ - (64 : K) * (v₂ : K) * c₂ - (81 : K) * c₂)) / ((8 : K)))]⟩,
       ⟨1, 0, [(-(1 : K))]⟩,
       ⟨1, 0, [(((3 : K)) / ((2 : K)))]⟩,
       ⟨1, 0, [(((-c₁)) / (c₂))]⟩,
       ⟨⟨1, 0, [(-(1 : K))]⟩, ⟨1, -1, [(((-c₂)) / ((16 : K)))]⟩, ⟨1, 1, [(((-(16 : K) * c₁)) / (c₂ * c₂))]⟩, ⟨1, 0, [(((-c₁)) / (c₂))]⟩⟩,
       ⟨⟨1, 0, [(-(1 : K))]⟩, ⟨1, -2, [(((c₂ * c₂)) / ((162 : K) * c₁))]⟩, ⟨1, 2, [((((162 : K) * c₁ * c₁)) / (c₂ * c₂ * c₂))]⟩, ⟨1, 0, [(((-c₁)) / (c₂))]⟩⟩,
       ⟨⟨2, 0, [(((2 : K)) / ((3 : K))), (((-(141 : K) * (v₁ : K) * c₁ - (371 : K) * (v₂ : K) * c₁ - (512 : K) * c₁)) / ((36 : K)))]⟩, ⟨2, 1, [((((3 : K) * c₁)) / ((8 : K))), (((-(1821 : K) * (v₁ : K) * c₁ * c₁ - (1770 : K) * (v₂ : K) * c₁ * c₁ - (3591 : K) * c₁ * c₁)) / ((128 : K)))]⟩, ⟨2, 0, [(((-(2 : K))) / ((3 : K) * c₂)), ((((141 : K) * (v₁ : K) * c₁ + (128 : K) * (v₂ : K) * c₁ + (512 : K) * c₁)) / ((36 : K) * c₂))]⟩, ⟨2, 1, [(((-(3 : K) * c₁)) / ((8 : K) * c₂)), ((((1821 : K) * (v₁ : K) * c₁ * c₁ + (1284 : K) * (v₂ : K) * c₁ * c₁ + (3105 : K) * c₁ * c₁)) / ((128 : K) * c₂))]⟩⟩⟩ := by
  dsimp (config := { zeta := true, beta := true, iota := true, proj := true }) only [B1StepStgCond]
  try generalize h__d1 : (((13 : K) * (v₁ : K)) - ((16 : K) * (v₂ : K)) - (3 : K)) = d__1 at *
  try generalize h__d2 : (((2 : K) * (v₁ : K)) - (v₂ : K) + (1 : K)) = d__2 at *
  refine ⟨⟨by omega, by omega, by omega, by omega, by omega, by omega,
      by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
      by omega, by omega, by omega, by omega⟩,
     ⟨by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero ((by norm_num : (16 : K) ≠ 0)) hc1) (mul_ne_zero (hc2) hc2))⟩, by b1_jp,
      (by b1_om), by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero ((by norm_num : (2 : K) ≠ 0)) hc1) (mul_ne_zero (mul_ne_zero ((by norm_num : (3 : K) ≠ 0)) hc2) hc2))⟩, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero (hc1) ((by norm_num : (648 : K) ≠ 0)))⟩, by b1_jp,
      (by b1_om), by b1_jp⟩,
     ⟨⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-1 : K) ≠ 0)) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (4 : K) ≠ 0)) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-1 : K) ≠ 0)) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (4 : K) ≠ 0)) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-1 : K) ≠ 0)) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (4 : K) ≠ 0)) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero ((by norm_num : (-2 : K) ≠ 0)) hc1) (mul_ne_zero ((by norm_num : (3 : K) ≠ 0)) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero ((by norm_num : (-2 : K) ≠ 0)) hc1) (mul_ne_zero ((by norm_num : (3 : K) ≠ 0)) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      by b1_jp,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (3 : K) ≠ 0)) hc1) hc1) (mul_ne_zero (mul_ne_zero ((by norm_num : (8 : K) ≠ 0)) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩⟩,
     ⟨by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev⟩,
     ⟨by b1_jp, ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (by norm_num : (1 : K) ≠ 0)⟩, by b1_jp, by b1_jp,
      by b1_jp, (by b1_om), by b1_jp,
      by b1_jp, by b1_jp, (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_zto, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-8 : K) ≠ 0)) hc1) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (3 : K) ≠ 0)) hc2) hc2) hc2) hc2) hc2))⟩, by b1_jp,
      (by b1_om), by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_zto, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (4 : K) ≠ 0)) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2) hc2))⟩, by b1_jp⟩,
     ⟨⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-4 : K) ≠ 0)) hc1) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-4 : K) ≠ 0)) hc1) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-4 : K) ≠ 0)) hc1) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (by norm_num : (-1 : K) ≠ 0), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero ((by norm_num : (2 : K) ≠ 0)) ((by norm_num : (3 : K) ≠ 0))), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero ((by norm_num : (-1 : K) ≠ 0)) hc2) (hc1)), by b1_om, by b1_om, by b1_eq⟩,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp⟩⟩

set_option linter.unusedVariables false in
set_option maxHeartbeats 1200000 in
private theorem c3b_lt_L3_cond {K : Type u} [Field K] [CharZero K]
    (v₁ v₂ v₃ : ℤ) {c₁ c₂ : K}
    (hc1 : c₁ ≠ 0) (hc2 : c₂ ≠ 0)
    (hv1 : 0 ≤ v₁)
    (hv2 : v₂ ≤ -2)
    (hv3 : v₃ = 0)
    (hcmp : v₁ + v₂ + 2 < 0)
    (hv_nz1 : (((13 : K) * (v₁ : K)) - ((16 : K) * (v₂ : K)) - (3 : K)) ≠ 0)
    (hv_nz2 : (((2 : K) * (v₁ : K)) - (v₂ : K) + (1 : K)) ≠ 0) :
    B1StepStgCond ⟨.XE (.TL), .XR, .XE (.TL), .XL, .XL, .XE (.TR), .XL, .XL, .XR, .XL, .XL, .XR, .XE (.TE 1), .XR, .XL, .XR⟩ (v₁) (v₂) (0) c₁ c₂
      ⟨(-v₁ - 1), (-v₁ - 1), (-v₁ - v₂ - 1), (-v₁ - v₂ - 2)⟩ ⟨0, (-v₁ - 1), (-v₂), (-v₁ - v₂ - 2)⟩ ⟨(v₂ + 1), (v₂ + 1), 1, 0⟩
      ⟨⟨2, 1, [(-(3 : K)), (-(24 : K) * (v₁ : K) * c₁ - (16 : K) * (v₂ : K) * c₁ - (40 : K) * c₁)]⟩, ⟨2, 2, [(-(6 : K) * c₁), (-(48 : K) * (v₁ : K) * c₁ * c₁ - (32 : K) * (v₂ : K) * c₁ * c₁ - (80 : K) * c₁ * c₁)]⟩, ⟨2, 1, [(((3 : K)) / (c₂)), ((((24 : K) * (v₁ : K) * c₁ + (40 : K) * (v₂ : K) * c₁ + (40 : K) * c₁)) / (c₂))]⟩, ⟨2, 2, [((((6 : K) * c₁)) / (c₂)), ((((48 : K) * (v₁ : K) * c₁ * c₁ + (80 : K) * (v₂ : K) * c₁ * c₁ + (128 : K) * c₁ * c₁)) / (c₂))]⟩⟩
      ⟨⟨2, 0, [(((-(19 : K))) / ((3 : K))), (((-(1539 : K) * (v₁ : K) * c₁ - (116 : K) * (v₂ : K) * c₁ - (1655 : K) * c₁)) / ((9 : K)))]⟩, ⟨2, 2, [(((-(57 : K) * c₁)) / ((2 : K))), (((-(1995 : K) * (v₁ : K) * c₁ * c₁ - (420 : K) * (v₂ : K) * c₁ * c₁ - (2415 : K) * c₁ * c₁)) / ((2 : K)))]⟩, ⟨2, 0, [(((16 : K)) / ((3 : K) * c₂)), ((((1539 : K) * (v₁ : K) * c₁ + (1412 : K) * (v₂ : K) * c₁ + (1655 : K) * c₁)) / ((9 : K) * c₂))]⟩, ⟨2, 2, [((((24 : K) * c₁)) / (c₂)), ((((1923 : K) * (v₁ : K) * c₁ * c₁ + (1668 : K) * (v₂ : K) * c₁ * c₁ + (3591 : K) * c₁ * c₁)) / ((2 : K) * c₂))]⟩⟩
      ⟨⟨2, 0, [(((2 : K)) / ((3 : K))), (((-(141 : K) * (v₁ : K) * c₁ - (371 : K) * (v₂ : K) * c₁ - (512 : K) * c₁)) / ((36 : K)))]⟩, ⟨2, 1, [((((3 : K) * c₁)) / ((8 : K))), (((-(1821 : K) * (v₁ : K) * c₁ * c₁ - (1770 : K) * (v₂ : K) * c₁ * c₁ - (3591 : K) * c₁ * c₁)) / ((128 : K)))]⟩, ⟨2, 0, [(((-(2 : K))) / ((3 : K) * c₂)), ((((141 : K) * (v₁ : K) * c₁ + (128 : K) * (v₂ : K) * c₁ + (512 : K) * c₁)) / ((36 : K) * c₂))]⟩, ⟨2, 1, [(((-(3 : K) * c₁)) / ((8 : K) * c₂)), ((((1821 : K) * (v₁ : K) * c₁ * c₁ + (1284 : K) * (v₂ : K) * c₁ * c₁ + (3105 : K) * c₁ * c₁)) / ((128 : K) * c₂))]⟩⟩
      ⟨0, (v₁ - v₂), 1, (v₁ - v₂)⟩ ⟨(-v₁ - 1), (v₁ + 1), (-v₁ - v₂ - 1), (v₁ - v₂)⟩ ⟨(-2 * v₁ + v₂ - 1), (-2 * v₁ + v₂ - 1), (-2 * v₁ - 1), (-2 * v₁ - 2)⟩
      ⟨⟨2, 3, [(((-(18 : K) * c₁)) / (c₂)), (((-(288 : K) * (v₁ : K) * c₁ * c₁ - (336 : K) * (v₂ : K) * c₁ * c₁ - (624 : K) * c₁ * c₁)) / (c₂))]⟩,
       ⟨2, 2, [(((-(152 : K) * c₁)) / (c₂)), (((-(61161 : K) * (v₁ : K) * c₁ * c₁ - (33548 : K) * (v₂ : K) * c₁ * c₁ - (94709 : K) * c₁ * c₁)) / ((6 : K) * c₂))]⟩,
       ⟨2, 1, [(((-c₁)) / ((4 : K) * c₂)), ((((2103 : K) * (v₁ : K) * c₁ * c₁ + (2026 : K) * (v₂ : K) * c₁ * c₁ + (4129 : K) * c₁ * c₁)) / ((192 : K) * c₂))]⟩,
       ⟨2, 1, [(19 : K), ((665 : K) * (v₁ : K) * c₁ + (140 : K) * (v₂ : K) * c₁ + (805 : K) * c₁)]⟩,
       ⟨2, 1, [(((2 : K)) / (c₂)), ((((17 : K) * (v₁ : K) * c₁ - (17 : K) * (v₂ : K) * c₁ - (88 : K) * c₁)) / ((4 : K) * c₂))]⟩,
       ⟨2, 2, [((((6 : K) * c₁)) / (c₂ * c₂)), ((((51 : K) * (v₁ : K) * c₁ * c₁ + (192 : K) * (v₂ : K) * c₁ * c₁ - (405 : K) * c₁ * c₁)) / ((4 : K) * c₂ * c₂))]⟩,
       ⟨2, 2, [(((-(4 : K) * c₁)) / (c₂ * c₂)), (((-(17 : K) * (v₁ : K) * c₁ * c₁ - (64 : K) * (v₂ : K) * c₁ * c₁ + (24 : K) * c₁ * c₁)) / ((2 : K) * c₂ * c₂))]⟩,
       ⟨2, 3, [(((-(9 : K) * c₁ * c₁)) / (c₂ * c₂)), (((-(153 : K) * (v₁ : K) * c₁ * c₁ * c₁ - (576 : K) * (v₂ : K) * c₁ * c₁ * c₁ - (729 : K) * c₁ * c₁ * c₁)) / ((8 : K) * c₂ * c₂))]⟩,
       ⟨2, 3, [((((76 : K) * c₁)) / (c₂)), ((((5643 : K) * (v₁ : K) * c₁ * c₁ + (797 : K) * (v₂ : K) * c₁ * c₁ + (6440 : K) * c₁ * c₁)) / ((2 : K) * c₂))]⟩,
       ⟨2, 5, [(((-(36 : K) * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂)), (((-(306 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ - (423 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (729 : K) * c₁ * c₁ * c₁ * c₁)) / ((2 : K) * c₂ * c₂ * c₂))]⟩,
       ⟨2, 5, [(((-(342 : K) * c₁ * c₁ * c₁)) / (c₂ * c₂)), (((-(50787 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ - (21024 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (71811 : K) * c₁ * c₁ * c₁ * c₁)) / ((4 : K) * c₂ * c₂))]⟩,
       ⟨2, 4, [((((171 : K) * c₁ * c₁)) / (c₂)), ((((50787 : K) * (v₁ : K) * c₁ * c₁ * c₁ + (7173 : K) * (v₂ : K) * c₁ * c₁ * c₁ + (57960 : K) * c₁ * c₁ * c₁)) / ((8 : K) * c₂))]⟩,
       ⟨2, 4, [((((114 : K) * c₁ * c₁)) / (c₂)), ((((16929 : K) * (v₁ : K) * c₁ * c₁ * c₁ + (2391 : K) * (v₂ : K) * c₁ * c₁ * c₁ + (20688 : K) * c₁ * c₁ * c₁)) / ((4 : K) * c₂))]⟩,
       ⟨2, 6, [(((-(684 : K) * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂)), (((-(53694 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ - (18117 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (71811 : K) * c₁ * c₁ * c₁ * c₁)) / ((2 : K) * c₂ * c₂ * c₂))]⟩,
       ⟨2, 2, [((38 : K) * c₁), ((1330 : K) * (v₁ : K) * c₁ * c₁ + (280 : K) * (v₂ : K) * c₁ * c₁ + (1610 : K) * c₁ * c₁)]⟩,
       ⟨2, 2, [((((4 : K) * c₁)) / (c₂)), ((((17 : K) * (v₁ : K) * c₁ * c₁ - (17 : K) * (v₂ : K) * c₁ * c₁)) / ((2 : K) * c₂))]⟩,
       ⟨2, -2, [(((c₂ * c₂)) / ((6 : K) * c₁)), (((-(17 : K) * (v₁ : K) * c₂ * c₂ - (64 : K) * (v₂ : K) * c₂ * c₂ - (57 : K) * c₂ * c₂)) / ((48 : K)))]⟩,
       ⟨2, 1, [((((9 : K) * c₁)) / ((4 : K)))]⟩,
       ⟨2, 0, [(1 : K), (-(11 : K) * c₁)]⟩,
       ⟨2, 0, [(1 : K), (-(24 : K) * c₁)]⟩,
       ⟨2, 0, [(1 : K), (((-(105 : K) * c₁)) / ((8 : K)))]⟩,
       ⟨2, 0, [c₁, (-(11 : K) * (v₁ : K) * c₁ * c₁)]⟩,
       ⟨2, 0, [c₂, (-(11 : K) * (v₂ : K) * c₁ * c₂)]⟩,
       ⟨1, 0, [(1 : K)]⟩,
       ⟨2, 0, [c₁, (-(24 : K) * (v₁ : K) * c₁ * c₁)]⟩,
       ⟨2, 0, [c₂, (-(24 : K) * (v₂ : K) * c₁ * c₂)]⟩,
       ⟨1, 0, [(1 : K)]⟩,
       ⟨1, 0, [c₁]⟩,
       ⟨2, 0, [c₂, (((-(105 : K) * (v₂ : K) * c₁ * c₂)) / ((8 : K)))]⟩,
       ⟨2, 0, [(1 : K)]⟩,
       ⟨2, 1, [((((2 : K) * c₁)) / (c₂)), (((-(71 : K) * (v₁ : K) * c₁ * c₁ - (17 : K) * (v₂ : K) * c₁ * c₁ - (88 : K) * c₁ * c₁)) / ((4 : K) * c₂))]⟩,
       ⟨2, 1, [(2 : K), ((((17 : K) * (v₁ : K) * c₁ - (105 : K) * (v₂ : K) * c₁ - (88 : K) * c₁)) / ((4 : K)))]⟩,
       ⟨2, 3, [(((-(8 : K) * c₁)) / (c₂)), (((-(34 : K) * (v₁ : K) * c₁ * c₁ + (122 : K) * (v₂ : K) * c₁ * c₁ + (88 : K) * c₁ * c₁)) / (c₂))]⟩,
       ⟨2, 2, [((((6 : K) * c₁ * c₁)) / (c₂ * c₂)), (((-(525 : K) * (v₁ : K) * c₁ * c₁ * c₁ + (192 : K) * (v₂ : K) * c₁ * c₁ * c₁ - (405 : K) * c₁ * c₁ * c₁)) / ((4 : K) * c₂ * c₂))]⟩,
       ⟨2, 2, [((((6 : K) * c₁)) / (c₂)), ((((51 : K) * (v₁ : K) * c₁ * c₁ - (384 : K) * (v₂ : K) * c₁ * c₁ - (405 : K) * c₁ * c₁)) / ((4 : K) * c₂))]⟩,
       ⟨2, 3, [(((-(9 : K) * c₁ * c₁)) / (c₂ * c₂)), (((-(153 : K) * (v₁ : K) * c₁ * c₁ * c₁ - (576 : K) * (v₂ : K) * c₁ * c₁ * c₁ - (729 : K) * c₁ * c₁ * c₁)) / ((8 : K) * c₂ * c₂))]⟩,
       ⟨2, 5, [((((36 : K) * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂)), ((((306 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ + (207 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (513 : K) * c₁ * c₁ * c₁ * c₁)) / ((2 : K) * c₂ * c₂ * c₂))]⟩,
       ⟨1, 3, [(((-(9 : K) * c₁ * c₁)) / (c₂ * c₂))]⟩,
       ⟨2, 7, [(((-(216 : K) * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂ * c₂)), (((-(1377 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (2835 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (2106 : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 6, [((((72 : K) * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 9, [((((5616 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (6912 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (1296 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 8, [((((288 : K) * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 7, [(((-(216 : K) * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 6, [((((72 : K) * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂))]⟩,
       ⟨1, 3, [(((-(78 : K) * (v₁ : K) * c₁ * c₁ + (96 : K) * (v₂ : K) * c₁ * c₁ + (18 : K) * c₁ * c₁)) / (c₂))]⟩,
       ⟨1, 2, [(-(4 : K))]⟩,
       ⟨1, 0, [(((-c₂)) / (c₁))]⟩,
       ⟨1, -3, [(((-c₂)) / ((6 : K) * c₁ * c₁ * (((13 : K) * (v₁ : K)) - ((16 : K) * (v₂ : K)) - (3 : K))))]⟩,
       ⟨1, -2, [(((-(1 : K))) / ((4 : K)))]⟩,
       ⟨1, 0, [(((-c₁)) / (c₂))]⟩,
       ⟨⟨1, -2, [(((-(19 : K) * c₂)) / ((6 : K) * c₁ * c₁ * (((13 : K) * (v₁ : K)) - ((16 : K) * (v₂ : K)) - (3 : K))))]⟩, ⟨1, 0, [(((-(19 : K) * c₁)) / ((2 : K)))]⟩, ⟨1, -2, [(((-(1 : K))) / ((3 : K) * c₁ * c₁ * (((13 : K) * (v₁ : K)) - ((16 : K) * (v₂ : K)) - (3 : K))))]⟩, ⟨1, 0, [(((-c₁)) / (c₂))]⟩⟩,
       ⟨⟨1, 3, [(((-(78 : K) * (v₁ : K) * c₁ * c₁ + (96 : K) * (v₂ : K) * c₁ * c₁ + (18 : K) * c₁ * c₁)) / (c₂))]⟩, ⟨1, 1, [((13 : K) * (v₁ : K) * c₁ * c₁ - (16 : K) * (v₂ : K) * c₁ * c₁ - (3 : K) * c₁ * c₁)]⟩, ⟨1, 2, [((((6 : K) * c₁)) / (c₂ * c₂))]⟩, ⟨1, 0, [(((-c₁)) / (c₂))]⟩⟩,
       ⟨⟨1, 2, [(-(4 : K))]⟩, ⟨1, 3, [(-(9 : K) * c₁)]⟩, ⟨1, 2, [(((4 : K)) / (c₂))]⟩, ⟨1, 3, [((((9 : K) * c₁)) / (c₂))]⟩⟩⟩ := by
  dsimp (config := { zeta := true, beta := true, iota := true, proj := true }) only [B1StepStgCond]
  try generalize h__d1 : (((13 : K) * (v₁ : K)) - ((16 : K) * (v₂ : K)) - (3 : K)) = d__1 at *
  try generalize h__d2 : (((2 : K) * (v₁ : K)) - (v₂ : K) + (1 : K)) = d__2 at *
  refine ⟨⟨by omega, by omega, by omega, by omega, by omega, by omega,
      by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
      by omega, by omega, by omega, by omega⟩,
     ⟨by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero ((by norm_num : (2 : K) ≠ 0)) (hc2))⟩, by b1_jp,
      (by b1_om), by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero ((by norm_num : (-4 : K) ≠ 0)) hc1) (mul_ne_zero (hc2) hc2))⟩, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (114 : K) ≠ 0)) hc1) hc1) (hc2))⟩, by b1_jp,
      (by b1_om), by b1_jp⟩,
     ⟨⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-684 : K) ≠ 0)) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-684 : K) ≠ 0)) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-684 : K) ≠ 0)) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero ((by norm_num : (76 : K) ≠ 0)) hc1) (hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero ((by norm_num : (76 : K) ≠ 0)) hc1) (hc2)), by b1_om, by b1_om, by b1_eq⟩,
      by b1_jp,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-9 : K) ≠ 0)) hc1) hc1) (mul_ne_zero (hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩⟩,
     ⟨by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev⟩,
     ⟨by b1_jp, (by b1_om), by b1_jp, by b1_jp,
      by b1_jp, (by b1_om), by b1_jp,
      by b1_jp, by b1_jp, (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_zto, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (432 : K) ≠ 0)) hc1) hc1) hc1) hc1) hc1) hc1) hv_nz1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2) hc2) hc2))⟩, by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp⟩,
     ⟨⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-72 : K) ≠ 0)) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-72 : K) ≠ 0)) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-72 : K) ≠ 0)) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-6 : K) ≠ 0)) hc1) hc1) hv_nz1) (hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (by norm_num : (-4 : K) ≠ 0), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero ((by norm_num : (-1 : K) ≠ 0)) hc2) (hc1)), by b1_om, by b1_om, by b1_eq⟩,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp⟩⟩

set_option linter.unusedVariables false in
set_option maxHeartbeats 1200000 in
private theorem c3b_lt_R0_cond {K : Type u} [Field K] [CharZero K]
    (v₁ v₂ v₃ : ℤ) {c₁ c₂ : K}
    (hc1 : c₁ ≠ 0) (hc2 : c₂ ≠ 0)
    (hv1 : 0 ≤ v₁)
    (hv2 : v₂ ≤ -2)
    (hv3 : v₃ = 0)
    (hcmp : v₁ + v₂ + 2 < 0)
    (hv_nz1 : (((13 : K) * (v₁ : K)) - ((16 : K) * (v₂ : K)) - (3 : K)) ≠ 0)
    (hv_nz2 : (((2 : K) * (v₁ : K)) - (v₂ : K) + (1 : K)) ≠ 0) :
    B1StepStgCond ⟨.XE (.TL), .XR, .XE (.TL), .XL, .XL, .XE (.TR), .XL, .XL, .XE (.TL), .XL, .XL, .XR, .XE (.TR), .XR, .XL, .XR⟩ (v₁) (v₂) (0) c₁ c₂
      ⟨0, 0, (-v₂), (-v₂ - 1)⟩ ⟨0, 0, (-v₂), (-v₂ - 1)⟩ ⟨(v₂ + 1), (v₂ + 1), 1, 0⟩
      ⟨⟨3, 0, [(-(2 : K))]⟩, ⟨3, 1, [(-(4 : K) * c₁)]⟩, ⟨4, 0, [(((1 : K)) / (c₂))]⟩, ⟨4, 1, [((((2 : K) * c₁)) / (c₂))]⟩⟩
      ⟨⟨3, 0, [(-(2 : K))]⟩, ⟨3, 1, [(-(6 : K) * c₁)]⟩, ⟨4, 0, [(((1 : K)) / (c₂))]⟩, ⟨4, 1, [((((3 : K) * c₁)) / (c₂))]⟩⟩
      ⟨⟨3, 0, [(-(2 : K))]⟩, ⟨3, 1, [(-(3 : K) * c₁)]⟩, ⟨4, 0, [(((2 : K)) / (c₂))]⟩, ⟨4, 1, [((((3 : K) * c₁)) / (c₂))]⟩⟩
      ⟨0, (v₁ - v₂), 1, (v₁ - v₂)⟩ ⟨0, (v₁ + 1), (-v₂), (v₁ - v₂)⟩ ⟨(-v₁ + v₂), (-v₁ + v₂), (-v₁), (-v₁ - 1)⟩
      ⟨⟨2, 1, [(((-(4 : K) * c₁)) / (c₂))]⟩,
       ⟨2, 1, [(((-(6 : K) * c₁)) / (c₂))]⟩,
       ⟨2, 1, [(((-(6 : K) * c₁)) / (c₂))]⟩,
       ⟨2, 0, [(4 : K)]⟩,
       ⟨2, 0, [(((-(2 : K))) / (c₂)), ((((6 : K) * c₁)) / (c₂))]⟩,
       ⟨2, 1, [(((-(6 : K) * c₁)) / (c₂ * c₂))]⟩,
       ⟨2, 1, [((((4 : K) * c₁)) / (c₂ * c₂)), (((-(12 : K) * c₁ * c₁)) / (c₂ * c₂))]⟩,
       ⟨2, 2, [((((9 : K) * c₁ * c₁)) / (c₂ * c₂))]⟩,
       ⟨2, 1, [(((-(16 : K) * c₁)) / (c₂))]⟩,
       ⟨2, 3, [(((-(36 : K) * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂))]⟩,
       ⟨2, 3, [((((72 : K) * c₁ * c₁ * c₁)) / (c₂ * c₂))]⟩,
       ⟨2, 2, [(((-(36 : K) * c₁ * c₁)) / (c₂))]⟩,
       ⟨2, 2, [(((-(24 : K) * c₁ * c₁)) / (c₂)), (((-(72 : K) * c₁ * c₁ * c₁)) / (c₂))]⟩,
       ⟨2, 3, [(((-(144 : K) * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂))]⟩,
       ⟨2, 1, [((8 : K) * c₁)]⟩,
       ⟨2, 1, [(((-(4 : K) * c₁)) / (c₂))]⟩,
       ⟨2, -1, [(((-c₂ * c₂)) / ((6 : K) * c₁)), (((-c₂ * c₂)) / ((2 : K)))]⟩,
       ⟨2, 1, [((((9 : K) * c₁)) / ((4 : K)))]⟩,
       ⟨2, 0, [(1 : K), (-(3 : K) * c₁)]⟩,
       ⟨2, 0, [(1 : K), ((3 : K) * c₁)]⟩,
       ⟨2, 0, [(1 : K), (-(3 : K) * c₁)]⟩,
       ⟨2, 0, [c₁, (-(3 : K) * (v₁ : K) * c₁ * c₁)]⟩,
       ⟨2, 0, [c₂, (-(3 : K) * (v₂ : K) * c₁ * c₂)]⟩,
       ⟨1, 0, [(1 : K)]⟩,
       ⟨1, 0, [c₁]⟩,
       ⟨1, 0, [c₂]⟩,
       ⟨2, 0, [(1 : K)]⟩,
       ⟨1, 0, [c₁]⟩,
       ⟨2, 0, [c₂, (-(3 : K) * (v₂ : K) * c₁ * c₂)]⟩,
       ⟨2, 0, [(1 : K)]⟩,
       ⟨2, 0, [(((-(2 : K) * c₁)) / (c₂)), ((((6 : K) * (v₁ : K) * c₁ * c₁ + (6 : K) * c₁ * c₁)) / (c₂))]⟩,
       ⟨2, 0, [(-(2 : K)), ((6 : K) * (v₂ : K) * c₁ + (6 : K) * c₁)]⟩,
       ⟨2, 1, [(((-(8 : K) * c₁)) / (c₂)), ((((24 : K) * (v₂ : K) * c₁ * c₁ + (24 : K) * c₁ * c₁)) / (c₂))]⟩,
       ⟨1, 1, [(((-(6 : K) * c₁ * c₁)) / (c₂ * c₂))]⟩,
       ⟨1, 0, [(1 : K)]⟩,
       ⟨2, 2, [((((9 : K) * c₁ * c₁)) / (c₂ * c₂))]⟩,
       ⟨2, 3, [((((36 : K) * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂)), (((-(108 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (108 : K) * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂))]⟩,
       ⟨1, 2, [((((9 : K) * c₁ * c₁)) / (c₂ * c₂))]⟩,
       ⟨1, 3, [(((-(36 : K) * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂))]⟩,
       ⟨2, 3, [(((-(72 : K) * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂ * c₂)), ((((216 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (216 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (432 : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 3, [(((-(72 : K) * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨2, 4, [((((288 : K) * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂ * c₂)), (((-(1728 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (1728 : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 3, [(((-(36 : K) * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂))]⟩,
       ⟨2, 3, [(((-(72 : K) * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂)), ((((216 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (216 : K) * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂))]⟩,
       ⟨1, 0, [(-(1 : K))]⟩,
       ⟨2, 1, [(4 : K), ((12 : K) * (v₁ : K) * c₁ - (12 : K) * (v₂ : K) * c₁)]⟩,
       ⟨2, 0, [(((-c₂)) / (c₁)), (-(3 : K) * (v₁ : K) * c₂ - (3 : K) * c₂)]⟩,
       ⟨1, 0, [(-(1 : K))]⟩,
       ⟨1, -1, [(((1 : K)) / ((4 : K)))]⟩,
       ⟨1, 0, [(((-c₁)) / (c₂))]⟩,
       ⟨⟨1, 0, [(-(4 : K))]⟩, ⟨1, 0, [((2 : K) * c₁)]⟩, ⟨1, 0, [(((2 : K)) / (c₂))]⟩, ⟨1, 0, [(((-c₁)) / (c₂))]⟩⟩,
       ⟨⟨1, 0, [(-(1 : K))]⟩, ⟨1, -1, [(((-c₂)) / ((6 : K)))]⟩, ⟨1, 1, [(((-(6 : K) * c₁)) / (c₂ * c₂))]⟩, ⟨1, 0, [(((-c₁)) / (c₂))]⟩⟩,
       ⟨⟨2, 1, [(4 : K), ((12 : K) * (v₁ : K) * c₁ - (12 : K) * (v₂ : K) * c₁)]⟩, ⟨2, 2, [((9 : K) * c₁), ((27 : K) * (v₁ : K) * c₁ * c₁ - (27 : K) * (v₂ : K) * c₁ * c₁)]⟩, ⟨2, 1, [(((-(4 : K))) / (c₂)), (((-(12 : K) * (v₁ : K) * c₁)) / (c₂))]⟩, ⟨2, 2, [(((-(9 : K) * c₁)) / (c₂)), (((-(27 : K) * (v₁ : K) * c₁ * c₁ - (27 : K) * c₁ * c₁)) / (c₂))]⟩⟩⟩ := by
  dsimp (config := { zeta := true, beta := true, iota := true, proj := true }) only [B1StepStgCond]
  try generalize h__d1 : (((13 : K) * (v₁ : K)) - ((16 : K) * (v₂ : K)) - (3 : K)) = d__1 at *
  try generalize h__d2 : (((2 : K) * (v₁ : K)) - (v₂ : K) + (1 : K)) = d__2 at *
  refine ⟨⟨by omega, by omega, by omega, by omega, by omega, by omega,
      by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
      by omega, by omega, by omega, by omega⟩,
     ⟨by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero ((by norm_num : (-2 : K) ≠ 0)) (hc2))⟩, by b1_jp,
      (by b1_om), by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero ((by norm_num : (4 : K) ≠ 0)) hc1) (mul_ne_zero (hc2) hc2))⟩, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-24 : K) ≠ 0)) hc1) hc1) (hc2))⟩, by b1_jp,
      (by b1_om), by b1_jp⟩,
     ⟨⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-144 : K) ≠ 0)) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-144 : K) ≠ 0)) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-144 : K) ≠ 0)) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero ((by norm_num : (-16 : K) ≠ 0)) hc1) (hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero ((by norm_num : (-16 : K) ≠ 0)) hc1) (hc2)), by b1_om, by b1_om, by b1_eq⟩,
      by b1_jp,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (9 : K) ≠ 0)) hc1) hc1) (mul_ne_zero (hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩⟩,
     ⟨by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev⟩,
     ⟨by b1_jp, (by b1_om), by b1_jp, by b1_jp,
      by b1_jp, ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (by norm_num : (1 : K) ≠ 0)⟩, by b1_jp,
      by b1_jp, by b1_jp, (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-72 : K) ≠ 0)) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2) hc2))⟩, by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp⟩,
     ⟨⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (72 : K) ≠ 0)) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (72 : K) ≠ 0)) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (72 : K) ≠ 0)) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (by norm_num : (-1 : K) ≠ 0), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (by norm_num : (4 : K) ≠ 0), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero ((by norm_num : (-1 : K) ≠ 0)) hc2) (hc1)), by b1_om, by b1_om, by b1_eq⟩,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp⟩⟩

set_option linter.unusedVariables false in
set_option maxHeartbeats 1200000 in
private theorem c3b_lt_R1_cond {K : Type u} [Field K] [CharZero K]
    (v₁ v₂ v₃ : ℤ) {c₁ c₂ : K}
    (hc1 : c₁ ≠ 0) (hc2 : c₂ ≠ 0)
    (hv1 : 0 ≤ v₁)
    (hv2 : v₂ ≤ -2)
    (hv3 : v₃ = 0)
    (hcmp : v₁ + v₂ + 2 < 0)
    (hv_nz1 : (((13 : K) * (v₁ : K)) - ((16 : K) * (v₂ : K)) - (3 : K)) ≠ 0)
    (hv_nz2 : (((2 : K) * (v₁ : K)) - (v₂ : K) + (1 : K)) ≠ 0) :
    B1StepStgCond ⟨.XE (.TL), .XR, .XE (.TL), .XL, .XL, .XE (.TR), .XL, .XL, .XR, .XL, .XL, .XR, .XE (.TE 1), .XR, .XL, .XR⟩ (v₁) (v₂) (0) c₁ c₂
      ⟨0, 0, (-v₂), (-v₂ - 1)⟩ ⟨0, 0, (-v₂), (-v₂ - 1)⟩ ⟨(-v₁ + v₂), (-v₁ + v₂), (-v₁), (-v₁ - 1)⟩
      ⟨⟨3, 0, [(-(3 : K))]⟩, ⟨3, 1, [(((-(3 : K) * c₁)) / ((2 : K)))]⟩, ⟨4, 0, [(((2 : K)) / (c₂))]⟩, ⟨4, 1, [((c₁) / (c₂))]⟩⟩
      ⟨⟨3, 0, [(-(4 : K))]⟩, ⟨3, 1, [(((-(4 : K) * c₁)) / ((3 : K)))]⟩, ⟨4, 0, [(((3 : K)) / (c₂))]⟩, ⟨4, 1, [((c₁) / (c₂))]⟩⟩
      ⟨⟨2, 1, [(4 : K), ((12 : K) * (v₁ : K) * c₁ - (12 : K) * (v₂ : K) * c₁)]⟩, ⟨2, 2, [((9 : K) * c₁), ((27 : K) * (v₁ : K) * c₁ * c₁ - (27 : K) * (v₂ : K) * c₁ * c₁)]⟩, ⟨2, 1, [(((-(4 : K))) / (c₂)), (((-(12 : K) * (v₁ : K) * c₁)) / (c₂))]⟩, ⟨2, 2, [(((-(9 : K) * c₁)) / (c₂)), (((-(27 : K) * (v₁ : K) * c₁ * c₁ - (27 : K) * c₁ * c₁)) / (c₂))]⟩⟩
      ⟨(v₁ + 1), (2 * v₁ - v₂ + 1), 1, (v₁ - v₂)⟩ ⟨(-v₁ - 1), (v₁ + 1), (-v₁ - v₂ - 1), (v₁ - v₂)⟩ ⟨(-2 * v₁ + v₂ - 1), (-2 * v₁ + v₂ - 1), (-2 * v₁ - 1), (-2 * v₁ - 2)⟩
      ⟨⟨2, 1, [(((-(3 : K) * c₁)) / (c₂))]⟩,
       ⟨2, 1, [(((-(4 : K) * c₁)) / (c₂))]⟩,
       ⟨2, 3, [(((-(36 : K) * c₁)) / (c₂)), (((-(216 : K) * (v₁ : K) * c₁ * c₁ + (108 : K) * (v₂ : K) * c₁ * c₁ - (108 : K) * c₁ * c₁)) / (c₂))]⟩,
       ⟨2, 0, [(12 : K)]⟩,
       ⟨2, 1, [(((8 : K)) / (c₂)), ((((24 : K) * (v₁ : K) * c₁ - (24 : K) * (v₂ : K) * c₁ - (81 : K) * c₁)) / (c₂))]⟩,
       ⟨2, 2, [((((81 : K) * c₁)) / (c₂ * c₂)), ((((243 : K) * (v₁ : K) * c₁ * c₁ + (243 : K) * c₁ * c₁)) / (c₂ * c₂))]⟩,
       ⟨2, 2, [(((-(4 : K) * c₁)) / (c₂ * c₂)), (((-(24 : K) * (v₁ : K) * c₁ * c₁ + (81 : K) * c₁ * c₁)) / ((2 : K) * c₂ * c₂))]⟩,
       ⟨2, 3, [(((-(9 : K) * c₁ * c₁)) / (c₂ * c₂)), (((-(27 : K) * (v₁ : K) * c₁ * c₁ * c₁ - (27 : K) * c₁ * c₁ * c₁)) / (c₂ * c₂))]⟩,
       ⟨2, 2, [((((48 : K) * c₁)) / (c₂)), ((((144 : K) * (v₁ : K) * c₁ * c₁ - (144 : K) * (v₂ : K) * c₁ * c₁)) / (c₂))]⟩,
       ⟨2, 5, [(((-(36 : K) * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂)), (((-(216 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ + (108 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (108 : K) * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂))]⟩,
       ⟨2, 4, [(((-(54 : K) * c₁ * c₁ * c₁)) / (c₂ * c₂)), (((-(162 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ - (162 : K) * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂))]⟩,
       ⟨2, 3, [((((108 : K) * c₁ * c₁)) / (c₂)), ((((324 : K) * (v₁ : K) * c₁ * c₁ * c₁ - (324 : K) * (v₂ : K) * c₁ * c₁ * c₁)) / (c₂))]⟩,
       ⟨2, 3, [((((16 : K) * c₁ * c₁)) / ((3 : K) * c₂)), ((((16 : K) * (v₁ : K) * c₁ * c₁ * c₁ - (16 : K) * (v₂ : K) * c₁ * c₁ * c₁ + (54 : K) * c₁ * c₁ * c₁)) / (c₂))]⟩,
       ⟨2, 5, [(((-(432 : K) * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂)), (((-(2592 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ + (1296 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (1296 : K) * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂))]⟩,
       ⟨2, 1, [((6 : K) * c₁)]⟩,
       ⟨2, 2, [((((4 : K) * c₁)) / (c₂)), ((((12 : K) * (v₁ : K) * c₁ * c₁ - (12 : K) * (v₂ : K) * c₁ * c₁)) / (c₂))]⟩,
       ⟨2, -2, [(((c₂ * c₂)) / ((81 : K) * c₁)), (((-(8 : K) * (v₁ : K) * c₂ * c₂ + (19 : K) * c₂ * c₂)) / ((216 : K)))]⟩,
       ⟨2, 1, [((((9 : K) * c₁)) / ((4 : K)))]⟩,
       ⟨2, 0, [(1 : K), (((-(81 : K) * c₁)) / ((8 : K)))]⟩,
       ⟨2, 0, [(1 : K), ((((81 : K) * c₁)) / ((8 : K)))]⟩,
       ⟨2, 0, [(1 : K), (((-(105 : K) * c₁)) / ((8 : K)))]⟩,
       ⟨2, 0, [c₁, (((-(81 : K) * (v₁ : K) * c₁ * c₁)) / ((8 : K)))]⟩,
       ⟨2, 0, [c₂, (((-(81 : K) * (v₂ : K) * c₁ * c₂)) / ((8 : K)))]⟩,
       ⟨1, 0, [(1 : K)]⟩,
       ⟨2, 0, [c₁, ((((81 : K) * (v₁ : K) * c₁ * c₁)) / ((8 : K)))]⟩,
       ⟨2, 0, [c₂, ((((81 : K) * (v₂ : K) * c₁ * c₂)) / ((8 : K)))]⟩,
       ⟨1, 0, [(1 : K)]⟩,
       ⟨1, 0, [c₁]⟩,
       ⟨2, 0, [c₂, (((-(105 : K) * (v₂ : K) * c₁ * c₂)) / ((8 : K)))]⟩,
       ⟨2, 0, [(1 : K)]⟩,
       ⟨2, 1, [((((8 : K) * c₁)) / (c₂)), (((-(57 : K) * (v₁ : K) * c₁ * c₁ - (24 : K) * (v₂ : K) * c₁ * c₁ - (81 : K) * c₁ * c₁)) / (c₂))]⟩,
       ⟨2, 1, [(8 : K), ((24 : K) * (v₁ : K) * c₁ - (105 : K) * (v₂ : K) * c₁ - (81 : K) * c₁)]⟩,
       ⟨2, 3, [(((-(32 : K) * c₁)) / (c₂)), (((-(192 : K) * (v₁ : K) * c₁ * c₁ + (516 : K) * (v₂ : K) * c₁ * c₁ + (324 : K) * c₁ * c₁)) / (c₂))]⟩,
       ⟨2, 2, [((((81 : K) * c₁ * c₁)) / (c₂ * c₂)), ((((8505 : K) * (v₁ : K) * c₁ * c₁ * c₁ + (1944 : K) * c₁ * c₁ * c₁)) / ((8 : K) * c₂ * c₂))]⟩,
       ⟨2, 2, [((((81 : K) * c₁)) / (c₂)), ((((1944 : K) * (v₁ : K) * c₁ * c₁ + (6561 : K) * (v₂ : K) * c₁ * c₁ + (1944 : K) * c₁ * c₁)) / ((8 : K) * c₂))]⟩,
       ⟨2, 3, [(((-(9 : K) * c₁ * c₁)) / (c₂ * c₂)), (((-(27 : K) * (v₁ : K) * c₁ * c₁ * c₁ - (27 : K) * c₁ * c₁ * c₁)) / (c₂ * c₂))]⟩,
       ⟨2, 5, [((((36 : K) * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂)), ((((432 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ - (945 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (513 : K) * c₁ * c₁ * c₁ * c₁)) / ((2 : K) * c₂ * c₂ * c₂))]⟩,
       ⟨1, 3, [(((-(9 : K) * c₁ * c₁)) / (c₂ * c₂))]⟩,
       ⟨2, 7, [(((-(2916 : K) * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂ * c₂)), (((-(52488 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (17496 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (24057 : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / ((2 : K) * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 6, [((((288 : K) * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 9, [(((-(472392 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (236196 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (236196 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 8, [((((1152 : K) * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 7, [(((-(2916 : K) * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 6, [((((288 : K) * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂))]⟩,
       ⟨1, 3, [((((13122 : K) * (v₁ : K) * c₁ * c₁ - (6561 : K) * (v₂ : K) * c₁ * c₁ + (6561 : K) * c₁ * c₁)) / ((8 : K) * c₂))]⟩,
       ⟨1, 2, [(-(4 : K))]⟩,
       ⟨1, 0, [(((-c₂)) / (c₁))]⟩,
       ⟨1, -3, [((((8 : K) * c₂)) / ((6561 : K) * c₁ * c₁ * (((2 : K) * (v₁ : K)) - (v₂ : K) + (1 : K))))]⟩,
       ⟨1, -2, [(((-(1 : K))) / ((4 : K)))]⟩,
       ⟨1, 0, [(((-c₁)) / (c₂))]⟩,
       ⟨⟨1, -3, [((((32 : K) * c₂)) / ((2187 : K) * c₁ * c₁ * (((2 : K) * (v₁ : K)) - (v₂ : K) + (1 : K))))]⟩, ⟨1, -1, [(((-(3 : K) * c₁)) / ((2 : K)))]⟩, ⟨1, -2, [(((64 : K)) / ((6561 : K) * c₁ * c₁ * (((2 : K) * (v₁ : K)) - (v₂ : K) + (1 : K))))]⟩, ⟨1, 0, [(((-c₁)) / (c₂))]⟩⟩,
       ⟨⟨1, 3, [((((13122 : K) * (v₁ : K) * c₁ * c₁ - (6561 : K) * (v₂ : K) * c₁ * c₁ + (6561 : K) * c₁ * c₁)) / ((8 : K) * c₂))]⟩, ⟨1, 1, [(((-(162 : K) * (v₁ : K) * c₁ * c₁ + (81 : K) * (v₂ : K) * c₁ * c₁ - (81 : K) * c₁ * c₁)) / ((8 : K)))]⟩, ⟨1, 2, [((((81 : K) * c₁)) / (c₂ * c₂))]⟩, ⟨1, 0, [(((-c₁)) / (c₂))]⟩⟩,
       ⟨⟨1, 2, [(-(4 : K))]⟩, ⟨1, 3, [(-(9 : K) * c₁)]⟩, ⟨1, 2, [(((4 : K)) / (c₂))]⟩, ⟨1, 3, [((((9 : K) * c₁)) / (c₂))]⟩⟩⟩ := by
  dsimp (config := { zeta := true, beta := true, iota := true, proj := true }) only [B1StepStgCond]
  try generalize h__d1 : (((13 : K) * (v₁ : K)) - ((16 : K) * (v₂ : K)) - (3 : K)) = d__1 at *
  try generalize h__d2 : (((2 : K) * (v₁ : K)) - (v₂ : K) + (1 : K)) = d__2 at *
  refine ⟨⟨by omega, by omega, by omega, by omega, by omega, by omega,
      by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
      by omega, by omega, by omega, by omega⟩,
     ⟨by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero ((by norm_num : (8 : K) ≠ 0)) (hc2))⟩, by b1_jp,
      (by b1_om), by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero ((by norm_num : (-4 : K) ≠ 0)) hc1) (mul_ne_zero (hc2) hc2))⟩, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (16 : K) ≠ 0)) hc1) hc1) (mul_ne_zero ((by norm_num : (3 : K) ≠ 0)) hc2))⟩, by b1_jp,
      (by b1_om), by b1_jp⟩,
     ⟨⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-432 : K) ≠ 0)) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-432 : K) ≠ 0)) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-432 : K) ≠ 0)) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero ((by norm_num : (48 : K) ≠ 0)) hc1) (hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero ((by norm_num : (48 : K) ≠ 0)) hc1) (hc2)), by b1_om, by b1_om, by b1_eq⟩,
      by b1_jp,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-9 : K) ≠ 0)) hc1) hc1) (mul_ne_zero (hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩⟩,
     ⟨by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev⟩,
     ⟨by b1_jp, (by b1_om), by b1_jp, by b1_jp,
      by b1_jp, (by b1_om), by b1_jp,
      by b1_jp, by b1_jp, (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_zto, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-236196 : K) ≠ 0)) hc1) hc1) hc1) hc1) hc1) hc1) hv_nz2) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2) hc2) hc2))⟩, by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp⟩,
     ⟨⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-288 : K) ≠ 0)) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-288 : K) ≠ 0)) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-288 : K) ≠ 0)) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (6561 : K) ≠ 0)) hc1) hc1) hv_nz2) (mul_ne_zero ((by norm_num : (8 : K) ≠ 0)) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (by norm_num : (-4 : K) ≠ 0), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero ((by norm_num : (-1 : K) ≠ 0)) hc2) (hc1)), by b1_om, by b1_om, by b1_eq⟩,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp⟩⟩

set_option linter.unusedVariables false in
set_option maxHeartbeats 1200000 in
private theorem c3b_lt_R2_cond {K : Type u} [Field K] [CharZero K]
    (v₁ v₂ v₃ : ℤ) {c₁ c₂ : K}
    (hc1 : c₁ ≠ 0) (hc2 : c₂ ≠ 0)
    (hv1 : 0 ≤ v₁)
    (hv2 : v₂ ≤ -2)
    (hv3 : v₃ = 0)
    (hcmp : v₁ + v₂ + 2 < 0)
    (hv_nz1 : (((13 : K) * (v₁ : K)) - ((16 : K) * (v₂ : K)) - (3 : K)) ≠ 0)
    (hv_nz2 : (((2 : K) * (v₁ : K)) - (v₂ : K) + (1 : K)) ≠ 0) :
    B1StepStgCond ⟨.XE (.TL), .XR, .XE (.TL), .XL, .XL, .XE (.TR), .XL, .XR, .XL, .XR, .XL, .XR, .XR, .XR, .XE (.TL), .XR⟩ (v₁) (v₂) (0) c₁ c₂
      ⟨0, 0, (-v₂), (-v₂ - 1)⟩ ⟨(-v₁ - 1), (v₁ + 1), (-v₁ - v₂ - 1), (v₁ - v₂)⟩ ⟨0, (v₁ + 1), (-v₂), (v₁ - v₂)⟩
      ⟨⟨3, 0, [(-(2 : K))]⟩, ⟨3, 1, [(-(2 : K) * c₁)]⟩, ⟨4, 0, [(((1 : K)) / (c₂))]⟩, ⟨4, 1, [((c₁) / (c₂))]⟩⟩
      ⟨⟨1, 3, [((((13122 : K) * (v₁ : K) * c₁ * c₁ - (6561 : K) * (v₂ : K) * c₁ * c₁ + (6561 : K) * c₁ * c₁)) / ((8 : K) * c₂))]⟩, ⟨1, 1, [(((-(162 : K) * (v₁ : K) * c₁ * c₁ + (81 : K) * (v₂ : K) * c₁ * c₁ - (81 : K) * c₁ * c₁)) / ((8 : K)))]⟩, ⟨1, 2, [((((81 : K) * c₁)) / (c₂ * c₂))]⟩, ⟨1, 0, [(((-c₁)) / (c₂))]⟩⟩
      ⟨⟨1, 0, [(-(1 : K))]⟩, ⟨1, -1, [(((-c₂)) / ((6 : K)))]⟩, ⟨1, 1, [(((-(6 : K) * c₁)) / (c₂ * c₂))]⟩, ⟨1, 0, [(((-c₁)) / (c₂))]⟩⟩
      ⟨(-v₁ - 1), (v₁ + 1), (-v₂), (2 * v₁ - v₂ + 1)⟩ ⟨0, (2 * v₁ + v₂ + 3), (-2 * v₂ - 1), (2 * v₁ - v₂ + 1)⟩ ⟨(-2 * v₁ - 2), 0, (-2 * v₁ - v₂ - 2), (-v₂ - 1)⟩
      ⟨⟨1, 1, [(((-(2 : K) * c₁)) / (c₂))]⟩,
       ⟨1, 3, [(((-(13122 : K) * (v₁ : K) * c₁ * c₁ * c₁ + (6561 : K) * (v₂ : K) * c₁ * c₁ * c₁ - (6561 : K) * c₁ * c₁ * c₁)) / ((8 : K) * c₂ * c₂))]⟩,
       ⟨1, 0, [((c₁) / (c₂))]⟩,
       ⟨1, 3, [(((-(13122 : K) * (v₁ : K) * c₁ * c₁ + (6561 : K) * (v₂ : K) * c₁ * c₁ - (6561 : K) * c₁ * c₁)) / ((4 : K) * c₂))]⟩,
       ⟨1, 0, [(((-(1 : K))) / (c₂))]⟩,
       ⟨1, 2, [((((162 : K) * c₁ * c₁)) / (c₂ * c₂ * c₂))]⟩,
       ⟨1, 2, [(((-(6 : K) * c₁ * c₁)) / (c₂ * c₂ * c₂))]⟩,
       ⟨1, 0, [(((c₁ * c₁)) / (c₂ * c₂))]⟩,
       ⟨1, 4, [((((13122 : K) * (v₁ : K) * c₁ * c₁ * c₁ - (6561 : K) * (v₂ : K) * c₁ * c₁ * c₁ + (6561 : K) * c₁ * c₁ * c₁)) / ((4 : K) * c₂ * c₂))]⟩,
       ⟨1, 1, [(((-c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂))]⟩,
       ⟨1, 4, [(((-(13122 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (6561 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (6561 : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / ((4 : K) * c₂ * c₂ * c₂))]⟩,
       ⟨1, 2, [(((-(4374 : K) * (v₁ : K) * c₁ * c₁ * c₁ + (2187 : K) * (v₂ : K) * c₁ * c₁ * c₁ - (2187 : K) * c₁ * c₁ * c₁)) / ((8 : K) * c₂))]⟩,
       ⟨1, 2, [(((-(162 : K) * (v₁ : K) * c₁ * c₁ * c₁ + (81 : K) * (v₂ : K) * c₁ * c₁ * c₁ - (81 : K) * c₁ * c₁ * c₁)) / ((8 : K) * c₂))]⟩,
       ⟨1, 4, [((((13122 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (6561 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (6561 : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / ((4 : K) * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 4, [(((-(13122 : K) * (v₁ : K) * c₁ * c₁ * c₁ + (6561 : K) * (v₂ : K) * c₁ * c₁ * c₁ - (6561 : K) * c₁ * c₁ * c₁)) / ((4 : K) * c₂))]⟩,
       ⟨1, 1, [(((-c₁)) / (c₂))]⟩,
       ⟨1, -2, [(((c₂ * c₂ * c₂)) / ((162 : K) * c₁ * c₁))]⟩,
       ⟨1, -2, [(((-c₂)) / ((6 : K)))]⟩,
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
       ⟨1, 0, [(((-c₁)) / (c₂))]⟩,
       ⟨1, 3, [(((-(13122 : K) * (v₁ : K) * c₁ * c₁ + (6561 : K) * (v₂ : K) * c₁ * c₁ - (6561 : K) * c₁ * c₁)) / ((4 : K) * c₂))]⟩,
       ⟨1, 4, [(((-(13122 : K) * (v₁ : K) * c₁ * c₁ * c₁ + (6561 : K) * (v₂ : K) * c₁ * c₁ * c₁ - (6561 : K) * c₁ * c₁ * c₁)) / ((4 : K) * c₂ * c₂))]⟩,
       ⟨1, 2, [((((162 : K) * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂))]⟩,
       ⟨1, 0, [(1 : K)]⟩,
       ⟨1, 0, [(((c₁ * c₁)) / (c₂ * c₂))]⟩,
       ⟨1, 2, [(((-(6 : K) * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 2, [(((-(6 : K) * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂))]⟩,
       ⟨1, 2, [((((6 : K) * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 2, [((((6 : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 2, [((((6 : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 6, [(((-(39366 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (19683 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (19683 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / ((2 : K) * c₂ * c₂ * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 1, [(((-c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂))]⟩,
       ⟨1, 4, [(((-(13122 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (6561 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (6561 : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / ((4 : K) * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 0, [(-(1 : K))]⟩,
       ⟨1, 4, [((((13122 : K) * (v₁ : K) * c₁ * c₁ - (6561 : K) * (v₂ : K) * c₁ * c₁ + (6561 : K) * c₁ * c₁)) / ((4 : K) * c₂))]⟩,
       ⟨1, 2, [((((4374 : K) * (v₁ : K) * c₂ - (2187 : K) * (v₂ : K) * c₂ + (2187 : K) * c₂)) / ((8 : K)))]⟩,
       ⟨1, 0, [(-(1 : K))]⟩,
       ⟨1, -4, [((((4 : K) * c₂)) / ((6561 : K) * c₁ * c₁ * (((2 : K) * (v₁ : K)) - (v₂ : K) + (1 : K))))]⟩,
       ⟨1, -2, [(((8 : K)) / ((2187 : K) * c₂ * (((2 : K) * (v₁ : K)) - (v₂ : K) + (1 : K))))]⟩,
       ⟨⟨1, 3, [((((13122 : K) * (v₁ : K) * c₁ * c₁ - (6561 : K) * (v₂ : K) * c₁ * c₁ + (6561 : K) * c₁ * c₁)) / ((4 : K) * c₂))]⟩, ⟨1, 0, [(-c₁)]⟩, ⟨1, 0, [(((1 : K)) / (c₂))]⟩, ⟨1, -3, [(((-(4 : K))) / ((6561 : K) * c₁ * (((2 : K) * (v₁ : K)) - (v₂ : K) + (1 : K))))]⟩⟩,
       ⟨⟨1, 0, [(-(1 : K))]⟩, ⟨1, -4, [(((-(4 : K) * c₂ * c₂)) / ((177147 : K) * c₁ * c₁ * (((2 : K) * (v₁ : K)) - (v₂ : K) + (1 : K))))]⟩, ⟨1, 2, [((((162 : K) * c₁ * c₁)) / (c₂ * c₂ * c₂))]⟩, ⟨1, -2, [(((8 : K)) / ((2187 : K) * c₂ * (((2 : K) * (v₁ : K)) - (v₂ : K) + (1 : K))))]⟩⟩,
       ⟨⟨1, 4, [((((13122 : K) * (v₁ : K) * c₁ * c₁ - (6561 : K) * (v₂ : K) * c₁ * c₁ + (6561 : K) * c₁ * c₁)) / ((4 : K) * c₂))]⟩, ⟨1, 2, [(((-(4374 : K) * (v₁ : K) * c₁ * c₁ + (2187 : K) * (v₂ : K) * c₁ * c₁ - (2187 : K) * c₁ * c₁)) / ((8 : K)))]⟩, ⟨1, 4, [(((-(13122 : K) * (v₁ : K) * c₁ * c₁ + (6561 : K) * (v₂ : K) * c₁ * c₁ - (6561 : K) * c₁ * c₁)) / ((4 : K) * c₂ * c₂))]⟩, ⟨1, 2, [((((4374 : K) * (v₁ : K) * c₁ * c₁ - (2187 : K) * (v₂ : K) * c₁ * c₁ + (2187 : K) * c₁ * c₁)) / ((8 : K) * c₂))]⟩⟩⟩ := by
  dsimp (config := { zeta := true, beta := true, iota := true, proj := true }) only [B1StepStgCond]
  try generalize h__d1 : (((13 : K) * (v₁ : K)) - ((16 : K) * (v₂ : K)) - (3 : K)) = d__1 at *
  try generalize h__d2 : (((2 : K) * (v₁ : K)) - (v₂ : K) + (1 : K)) = d__2 at *
  refine ⟨⟨by omega, by omega, by omega, by omega, by omega, by omega,
      by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
      by omega, by omega, by omega, by omega⟩,
     ⟨by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero ((by norm_num : (-1 : K) ≠ 0)) (hc2))⟩, by b1_jp,
      (by b1_om), by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-6 : K) ≠ 0)) hc1) hc1) (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2))⟩, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-81 : K) ≠ 0)) hc1) hc1) hc1) hv_nz2) (mul_ne_zero ((by norm_num : (8 : K) ≠ 0)) hc2))⟩, by b1_jp,
      (by b1_om), by b1_jp⟩,
     ⟨⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (6561 : K) ≠ 0)) hc1) hc1) hc1) hc1) hc1) hv_nz2) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (4 : K) ≠ 0)) hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (6561 : K) ≠ 0)) hc1) hc1) hc1) hc1) hc1) hv_nz2) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (4 : K) ≠ 0)) hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (6561 : K) ≠ 0)) hc1) hc1) hc1) hc1) hc1) hv_nz2) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (4 : K) ≠ 0)) hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (6561 : K) ≠ 0)) hc1) hc1) hc1) hv_nz2) (mul_ne_zero (mul_ne_zero ((by norm_num : (4 : K) ≠ 0)) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (6561 : K) ≠ 0)) hc1) hc1) hc1) hv_nz2) (mul_ne_zero (mul_ne_zero ((by norm_num : (4 : K) ≠ 0)) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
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
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-1 : K) ≠ 0)) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2))⟩, by b1_jp,
      (by b1_om), by b1_jp⟩,
     ⟨⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-6 : K) ≠ 0)) hc1) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-6 : K) ≠ 0)) hc1) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-6 : K) ≠ 0)) hc1) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (by norm_num : (-1 : K) ≠ 0), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (6561 : K) ≠ 0)) hc1) hc1) hv_nz2) (mul_ne_zero ((by norm_num : (4 : K) ≠ 0)) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (2187 : K) ≠ 0)) hc2) hv_nz2) ((by norm_num : (8 : K) ≠ 0))), by b1_om, by b1_om, by b1_eq⟩,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp⟩⟩

set_option linter.unusedVariables false in
set_option maxHeartbeats 1200000 in
private theorem c3b_lt_R3_cond {K : Type u} [Field K] [CharZero K]
    (v₁ v₂ v₃ : ℤ) {c₁ c₂ : K}
    (hc1 : c₁ ≠ 0) (hc2 : c₂ ≠ 0)
    (hv1 : 0 ≤ v₁)
    (hv2 : v₂ ≤ -2)
    (hv3 : v₃ = 0)
    (hcmp : v₁ + v₂ + 2 < 0)
    (hv_nz1 : (((13 : K) * (v₁ : K)) - ((16 : K) * (v₂ : K)) - (3 : K)) ≠ 0)
    (hv_nz2 : (((2 : K) * (v₁ : K)) - (v₂ : K) + (1 : K)) ≠ 0) :
    B1StepStgCond ⟨.XE (.TL), .XR, .XE (.TL), .XL, .XL, .XE (.TR), .XL, .XE (.TE 0), .XE (.TL), .XR, .XE (.TL), .XR, .XR, .XE (.TE 0), .XR, .XL⟩ (v₁) (v₂) (0) c₁ c₂
      ⟨(-v₁ - 1), (v₁ + 1), (-v₂), (2 * v₁ - v₂ + 1)⟩ ⟨(v₁ + 1), (2 * v₁ - v₂ + 1), 1, (v₁ - v₂)⟩ ⟨0, (v₁ - v₂), 1, (v₁ - v₂)⟩
      ⟨⟨1, 3, [((((13122 : K) * (v₁ : K) * c₁ * c₁ - (6561 : K) * (v₂ : K) * c₁ * c₁ + (6561 : K) * c₁ * c₁)) / ((4 : K) * c₂))]⟩, ⟨1, 0, [(-c₁)]⟩, ⟨1, 0, [(((1 : K)) / (c₂))]⟩, ⟨1, -3, [(((-(4 : K))) / ((6561 : K) * c₁ * (((2 : K) * (v₁ : K)) - (v₂ : K) + (1 : K))))]⟩⟩
      ⟨⟨1, -3, [((((32 : K) * c₂)) / ((2187 : K) * c₁ * c₁ * (((2 : K) * (v₁ : K)) - (v₂ : K) + (1 : K))))]⟩, ⟨1, -1, [(((-(3 : K) * c₁)) / ((2 : K)))]⟩, ⟨1, -2, [(((64 : K)) / ((6561 : K) * c₁ * c₁ * (((2 : K) * (v₁ : K)) - (v₂ : K) + (1 : K))))]⟩, ⟨1, 0, [(((-c₁)) / (c₂))]⟩⟩
      ⟨⟨1, 0, [(-(4 : K))]⟩, ⟨1, 0, [((2 : K) * c₁)]⟩, ⟨1, 0, [(((2 : K)) / (c₂))]⟩, ⟨1, 0, [(((-c₁)) / (c₂))]⟩⟩
      ⟨0, (v₁ + 1), (-v₂), (v₁ - v₂)⟩ ⟨0, (v₁ + 1), (-v₂), (v₁ - v₂)⟩ ⟨(v₁ + 1), (v₁ - v₂), (v₁ + 2), (v₁ - v₂)⟩
      ⟨⟨1, 0, [(((-c₁)) / (c₂))]⟩,
       ⟨1, -3, [(((-(32 : K))) / ((2187 : K) * c₁ * (((2 : K) * (v₁ : K)) - (v₂ : K) + (1 : K))))]⟩,
       ⟨1, 0, [((((4 : K) * c₁)) / (c₂))]⟩,
       ⟨1, 0, [(24 : K)]⟩,
       ⟨1, 0, [(((-(4 : K))) / (c₂))]⟩,
       ⟨1, 1, [(((-(16 : K) * c₁)) / (c₂ * c₂))]⟩,
       ⟨1, -3, [(((-(8 : K))) / ((6561 : K) * c₁ * c₂ * (((2 : K) * (v₁ : K)) - (v₂ : K) + (1 : K))))]⟩,
       ⟨1, 0, [(((c₁ * c₁)) / (c₂ * c₂))]⟩,
       ⟨1, -3, [(((128 : K)) / ((2187 : K) * c₁ * (((2 : K) * (v₁ : K)) - (v₂ : K) + (1 : K))))]⟩,
       ⟨1, -3, [((((16 : K) * c₁)) / ((6561 : K) * c₂ * c₂ * (((2 : K) * (v₁ : K)) - (v₂ : K) + (1 : K))))]⟩,
       ⟨1, -3, [(((-(32 : K) * c₁)) / ((2187 : K) * c₂ * (((2 : K) * (v₁ : K)) - (v₂ : K) + (1 : K))))]⟩,
       ⟨1, 0, [(((-(48 : K) * c₁ * c₁)) / (c₂))]⟩,
       ⟨1, -4, [(((8 : K)) / ((2187 : K) * (((2 : K) * (v₁ : K)) - (v₂ : K) + (1 : K))))]⟩,
       ⟨1, -3, [((((128 : K) * c₁)) / ((2187 : K) * c₂ * c₂ * (((2 : K) * (v₁ : K)) - (v₂ : K) + (1 : K))))]⟩,
       ⟨1, -3, [(((-(32 : K) * c₂)) / ((2187 : K) * c₁ * (((2 : K) * (v₁ : K)) - (v₂ : K) + (1 : K))))]⟩,
       ⟨1, -3, [(((16 : K)) / ((6561 : K) * c₁ * (((2 : K) * (v₁ : K)) - (v₂ : K) + (1 : K))))]⟩,
       ⟨1, -1, [(((-c₂ * c₂)) / ((16 : K) * c₁))]⟩,
       ⟨1, 3, [(((-(13122 : K) * (v₁ : K) * c₁ * c₁ * c₁ + (6561 : K) * (v₂ : K) * c₁ * c₁ * c₁ - (6561 : K) * c₁ * c₁ * c₁)) / ((8 : K) * c₂))]⟩,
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
       ⟨1, 0, [(((-(4 : K) * c₁)) / (c₂))]⟩,
       ⟨1, 0, [(20 : K)]⟩,
       ⟨1, -3, [(((-(320 : K))) / ((6561 : K) * c₁ * (((2 : K) * (v₁ : K)) - (v₂ : K) + (1 : K))))]⟩,
       ⟨1, 1, [(((-(16 : K) * c₁ * c₁)) / (c₂ * c₂))]⟩,
       ⟨1, 0, [(1 : K)]⟩,
       ⟨1, 0, [(((c₁ * c₁)) / (c₂ * c₂))]⟩,
       ⟨1, -3, [(((-(8 : K) * c₁)) / ((6561 : K) * c₂ * c₂ * (((2 : K) * (v₁ : K)) - (v₂ : K) + (1 : K))))]⟩,
       ⟨1, -3, [(((-(8 : K))) / ((6561 : K) * c₂ * (((2 : K) * (v₁ : K)) - (v₂ : K) + (1 : K))))]⟩,
       ⟨1, -3, [((((8 : K) * c₁)) / ((6561 : K) * c₂ * c₂ * (((2 : K) * (v₁ : K)) - (v₂ : K) + (1 : K))))]⟩,
       ⟨1, -3, [((((32 : K) * c₁ * c₁)) / ((6561 : K) * c₂ * c₂ * c₂ * (((2 : K) * (v₁ : K)) - (v₂ : K) + (1 : K))))]⟩,
       ⟨1, -3, [((((32 : K) * c₁ * c₁)) / ((6561 : K) * c₂ * c₂ * c₂ * (((2 : K) * (v₁ : K)) - (v₂ : K) + (1 : K))))]⟩,
       ⟨1, -6, [(((-(2432 : K))) / ((43046721 : K) * c₂ * c₂ * (((2 : K) * (v₁ : K)) - (v₂ : K) + (1 : K)) * (((2 : K) * (v₁ : K)) - (v₂ : K) + (1 : K))))]⟩,
       ⟨1, -3, [((((32 : K) * c₁)) / ((6561 : K) * c₂ * c₂ * (((2 : K) * (v₁ : K)) - (v₂ : K) + (1 : K))))]⟩,
       ⟨1, -3, [((((32 : K) * c₁)) / ((6561 : K) * c₂ * c₂ * (((2 : K) * (v₁ : K)) - (v₂ : K) + (1 : K))))]⟩,
       ⟨1, 0, [(-(1 : K))]⟩,
       ⟨1, -3, [((((76 : K) * c₂)) / ((6561 : K) * c₁ * c₁ * (((2 : K) * (v₁ : K)) - (v₂ : K) + (1 : K))))]⟩,
       ⟨1, 0, [(((-c₂)) / (c₁))]⟩,
       ⟨1, 0, [(-(1 : K))]⟩,
       ⟨1, 3, [((((13122 : K) * (v₁ : K) * c₁ * c₁ - (6561 : K) * (v₂ : K) * c₁ * c₁ + (6561 : K) * c₁ * c₁)) / ((76 : K) * c₂))]⟩,
       ⟨1, 0, [(((-c₁)) / (c₂))]⟩,
       ⟨⟨1, 0, [(-(24 : K))]⟩, ⟨1, 0, [(((-(24 : K) * c₁)) / ((19 : K)))]⟩, ⟨1, 0, [(((4 : K)) / (c₂))]⟩, ⟨1, 0, [((((4 : K) * c₁)) / ((19 : K) * c₂))]⟩⟩,
       ⟨⟨1, 0, [(-(1 : K))]⟩, ⟨1, -1, [(((-c₂)) / ((16 : K)))]⟩, ⟨1, 1, [(((-(16 : K) * c₁)) / (c₂ * c₂))]⟩, ⟨1, 0, [(((-c₁)) / (c₂))]⟩⟩,
       ⟨⟨1, -3, [((((76 : K) * c₂)) / ((6561 : K) * c₁ * c₁ * (((2 : K) * (v₁ : K)) - (v₂ : K) + (1 : K))))]⟩, ⟨1, 0, [(((-(19 : K) * c₁)) / ((2 : K)))]⟩, ⟨1, -3, [(((8 : K)) / ((6561 : K) * c₁ * c₁ * (((2 : K) * (v₁ : K)) - (v₂ : K) + (1 : K))))]⟩, ⟨1, 0, [(((-c₁)) / (c₂))]⟩⟩⟩ := by
  dsimp (config := { zeta := true, beta := true, iota := true, proj := true }) only [B1StepStgCond]
  try generalize h__d1 : (((13 : K) * (v₁ : K)) - ((16 : K) * (v₂ : K)) - (3 : K)) = d__1 at *
  try generalize h__d2 : (((2 : K) * (v₁ : K)) - (v₂ : K) + (1 : K)) = d__2 at *
  refine ⟨⟨by omega, by omega, by omega, by omega, by omega, by omega,
      by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
      by omega, by omega, by omega, by omega⟩,
     ⟨by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero ((by norm_num : (-4 : K) ≠ 0)) (hc2))⟩, by b1_jp,
      (by b1_om), by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero ((by norm_num : (-8 : K) ≠ 0)) (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (6561 : K) ≠ 0)) hc1) hc2) hv_nz2))⟩, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero ((by norm_num : (8 : K) ≠ 0)) (mul_ne_zero ((by norm_num : (2187 : K) ≠ 0)) hv_nz2))⟩, by b1_jp,
      (by b1_om), by b1_jp⟩,
     ⟨⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero ((by norm_num : (128 : K) ≠ 0)) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (2187 : K) ≠ 0)) hc2) hc2) hv_nz2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero ((by norm_num : (128 : K) ≠ 0)) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (2187 : K) ≠ 0)) hc2) hc2) hv_nz2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero ((by norm_num : (128 : K) ≠ 0)) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (2187 : K) ≠ 0)) hc2) hc2) hv_nz2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero ((by norm_num : (128 : K) ≠ 0)) (mul_ne_zero (mul_ne_zero ((by norm_num : (2187 : K) ≠ 0)) hc1) hv_nz2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero ((by norm_num : (128 : K) ≠ 0)) (mul_ne_zero (mul_ne_zero ((by norm_num : (2187 : K) ≠ 0)) hc1) hv_nz2)), by b1_om, by b1_om, by b1_eq⟩,
      by b1_jp,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (hc1) hc1) (mul_ne_zero (hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩⟩,
     ⟨by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev⟩,
     ⟨by b1_jp, ⟨by b1_om, by b1_om, by b1_om, by b1_zto, by b1_nz_goal (by norm_num : (20 : K) ≠ 0)⟩, by b1_jp, by b1_jp,
      by b1_jp, ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (by norm_num : (1 : K) ≠ 0)⟩, by b1_jp,
      by b1_jp, by b1_jp, (by b1_om), by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero ((by norm_num : (8 : K) ≠ 0)) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (6561 : K) ≠ 0)) hc2) hc2) hv_nz2))⟩, by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_zto, by b1_nz_goal (div_ne_zero ((by norm_num : (-2432 : K) ≠ 0)) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (43046721 : K) ≠ 0)) hc2) hc2) hv_nz2) hv_nz2))⟩, by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp⟩,
     ⟨⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-32 : K) ≠ 0)) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (6561 : K) ≠ 0)) hc2) hc2) hc2) hv_nz2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-32 : K) ≠ 0)) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (6561 : K) ≠ 0)) hc2) hc2) hc2) hv_nz2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-32 : K) ≠ 0)) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (6561 : K) ≠ 0)) hc2) hc2) hc2) hv_nz2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (by norm_num : (-1 : K) ≠ 0), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero ((by norm_num : (76 : K) ≠ 0)) hc2) (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (6561 : K) ≠ 0)) hc1) hc1) hv_nz2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero ((by norm_num : (-1 : K) ≠ 0)) hc2) (hc1)), by b1_om, by b1_om, by b1_eq⟩,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp⟩⟩

set_option maxHeartbeats 1600000 in
theorem classB1_c3b_lt_norm {K : Type u} [Field K] [CharZero K]
    {F₀ F₁ F₂ F₃ : RatFunc K} {v₁ v₂ v₃ : ℤ} {c₁ c₂ : K}
    (hc1 : c₁ ≠ 0) (hc2 : c₂ ≠ 0)
    (hF₀ : HasOrdVal F₀ 0 1) (hF₁ : HasOrdVal F₁ v₁ c₁)
    (hF₂ : HasOrdVal F₂ v₂ c₂) (hF₃ : HasOrdVal F₃ v₃ 1)
    (hv1 : 0 ≤ v₁) (hv2 : v₂ ≤ -2) (hv3 : v₃ = 0) (hcmp : v₁ + v₂ + 2 < 0) :
    B1NormGoal F₀ F₁ F₂ F₃ := by
  rw [hv3] at hF₃
  have hv_nz1 : (((13 : K) * (v₁ : K)) - ((16 : K) * (v₂ : K)) - (3 : K)) ≠ 0 := by
    have heq : (((13 : K) * (v₁ : K)) - ((16 : K) * (v₂ : K)) - (3 : K)) = (((((13 : ℤ) * v₁) - ((16 : ℤ) * v₂) - (3 : ℤ)) : ℤ) : K) := by first | rfl | (push_cast; ring)
    rw [heq]; exact Int.cast_ne_zero.mpr (by omega)
  have hv_nz2 : (((2 : K) * (v₁ : K)) - (v₂ : K) + (1 : K)) ≠ 0 := by
    have heq : (((2 : K) * (v₁ : K)) - (v₂ : K) + (1 : K)) = (((((2 : ℤ) * v₁) - v₂ + (1 : ℤ)) : ℤ) : K) := by first | rfl | (push_cast; ring)
    rw [heq]; exact Int.cast_ne_zero.mpr (by omega)
  have hcM0 := c3b_lt_M0_cond v₁ v₂ v₃ hc1 hc2 hv1 hv2 hv3 hcmp hv_nz1 hv_nz2
  have hM0 := mkB1CurveBlockA_xtK hF₀ hF₁ hF₂ hF₃ 4 (by b1_om) (-v₂) (-v₂ - 1) 1 (by b1_om) 0 1
    (C_k := (((1 : K)) / (c₂))) (D_k := ((c₁) / (c₂))) (div_ne_zero ((by norm_num : (1 : K) ≠ 0)) (hc2)) (div_ne_zero (hc1) (hc2)) (.XL) (.XE (.TE 0)) hcM0.1 hcM0.2.1
    0 0 _ _ (by b1_om) (by b1_om) hcM0.2.2.1 hcM0.2.2.2
  have hcM1 := c3b_lt_M1_cond v₁ v₂ v₃ hc1 hc2 hv1 hv2 hv3 hcmp hv_nz1 hv_nz2
  have hM1 := mkB1CurveBlockA_xtK hF₀ hF₁ hF₂ hF₃ 4 (by b1_om) (-v₂) (-v₂ - 1) 1 (by b1_om) 0 1
    (C_k := (((2 : K)) / (c₂))) (D_k := ((c₁) / (c₂))) (div_ne_zero ((by norm_num : (2 : K) ≠ 0)) (hc2)) (div_ne_zero (hc1) (hc2)) (.XL) (.XE (.TE 0)) hcM1.1 hcM1.2.1
    0 0 _ _ (by b1_om) (by b1_om) hcM1.2.2.1 hcM1.2.2.2
  have hcM2 := c3b_lt_M2_cond v₁ v₂ v₃ hc1 hc2 hv1 hv2 hv3 hcmp hv_nz1 hv_nz2
  have hM2 := mkB1CurveBlockA_xtK hF₀ hF₁ hF₂ hF₃ 4 (by b1_om) (-v₂) (-v₂ - 1) 1 (by b1_om) 0 1
    (C_k := (((1 : K)) / (c₂))) (D_k := ((((2 : K) * c₁)) / (c₂))) (div_ne_zero ((by norm_num : (1 : K) ≠ 0)) (hc2)) (div_ne_zero ((by have h_fac : ((2 : K) * c₁) = (2 : K) * c₁ := (by ring); rw [h_fac]; exact mul_ne_zero ((by norm_num : (2 : K) ≠ 0)) hc1 : ((2 : K) * c₁) ≠ 0)) (hc2)) (.XL) (.XE (.TE 0)) hcM2.1 hcM2.2.1
    0 0 _ _ (by b1_om) (by b1_om) hcM2.2.2.1 hcM2.2.2.2
  have hcM3 := c3b_lt_M3_cond v₁ v₂ v₃ hc1 hc2 hv1 hv2 hv3 hcmp hv_nz1 hv_nz2
  have hM3 := mkB1CurveBlockA_xtK hF₀ hF₁ hF₂ hF₃ 4 (by b1_om) (-v₂) (-v₂ - 1) 1 (by b1_om) 0 1
    (C_k := (((3 : K)) / (c₂))) (D_k := ((c₁) / (c₂))) (div_ne_zero ((by norm_num : (3 : K) ≠ 0)) (hc2)) (div_ne_zero (hc1) (hc2)) (.XL) (.XE (.TE 0)) hcM3.1 hcM3.2.1
    0 0 _ _ (by b1_om) (by b1_om) hcM3.2.2.1 hcM3.2.2.2
  have hcM4 := c3b_lt_M4_cond v₁ v₂ v₃ hc1 hc2 hv1 hv2 hv3 hcmp hv_nz1 hv_nz2
  have hM4 := mkB1CurveBlockA_xtK hF₀ hF₁ hF₂ hF₃ 4 (by b1_om) (-v₂) (-v₂ - 1) 1 (by b1_om) 0 1
    (C_k := (((1 : K)) / (c₂))) (D_k := ((((3 : K) * c₁)) / (c₂))) (div_ne_zero ((by norm_num : (1 : K) ≠ 0)) (hc2)) (div_ne_zero ((by have h_fac : ((3 : K) * c₁) = (3 : K) * c₁ := (by ring); rw [h_fac]; exact mul_ne_zero ((by norm_num : (3 : K) ≠ 0)) hc1 : ((3 : K) * c₁) ≠ 0)) (hc2)) (.XL) (.XE (.TE 0)) hcM4.1 hcM4.2.1
    0 0 _ _ (by b1_om) (by b1_om) hcM4.2.2.1 hcM4.2.2.2
  have hcM5 := c3b_lt_M5_cond v₁ v₂ v₃ hc1 hc2 hv1 hv2 hv3 hcmp hv_nz1 hv_nz2
  have hM5 := mkB1CurveBlockA_xtK hF₀ hF₁ hF₂ hF₃ 4 (by b1_om) 1 0 1 (by b1_om) 0 1
    (C_k := (((2 : K)) / (c₂))) (D_k := ((((3 : K) * c₁)) / (c₂))) (div_ne_zero ((by norm_num : (2 : K) ≠ 0)) (hc2)) (div_ne_zero ((by have h_fac : ((3 : K) * c₁) = (3 : K) * c₁ := (by ring); rw [h_fac]; exact mul_ne_zero ((by norm_num : (3 : K) ≠ 0)) hc1 : ((3 : K) * c₁) ≠ 0)) (hc2)) (.XL) (.XR) hcM5.1 hcM5.2.1
    (v₂ + 1) (v₂ + 1) _ _ (by b1_om) (by b1_om) hcM5.2.2.1 hcM5.2.2.2
  have hL0 := b1_step_ord_xt_staged hF₀ hF₁ hF₂ hF₃ hM0.2.2 hM1.2.2 hM2.2.2 _ _ _ _ _ (c3b_lt_L0_cond v₁ v₂ v₃ hc1 hc2 hv1 hv2 hv3 hcmp hv_nz1 hv_nz2)
  have hL1 := b1_step_ord_xt_staged hF₀ hF₁ hF₂ hF₃ hL0.2.1 hM3.2.2 hM4.2.2 _ _ _ _ _ (c3b_lt_L1_cond v₁ v₂ v₃ hc1 hc2 hv1 hv2 hv3 hcmp hv_nz1 hv_nz2)
  have hL2 := b1_step_ord_xt_staged hF₀ hF₁ hF₂ hF₃ hL0.2.2.1 hL1.2.2.1 hM5.2.2 _ _ _ _ _ (c3b_lt_L2_cond v₁ v₂ v₃ hc1 hc2 hv1 hv2 hv3 hcmp hv_nz1 hv_nz2)
  have hL3 := b1_step_ord_xt_staged hF₀ hF₁ hF₂ hF₃ hL0.2.2.2 hL1.2.2.2 hL2.2.2.2 _ _ _ _ _ (c3b_lt_L3_cond v₁ v₂ v₃ hc1 hc2 hv1 hv2 hv3 hcmp hv_nz1 hv_nz2)
  have hR0 := b1_step_ord_xt_staged hF₀ hF₁ hF₂ hF₃ hM2.2.2 hM4.2.2 hM5.2.2 _ _ _ _ _ (c3b_lt_R0_cond v₁ v₂ v₃ hc1 hc2 hv1 hv2 hv3 hcmp hv_nz1 hv_nz2)
  have hR1 := b1_step_ord_xt_staged hF₀ hF₁ hF₂ hF₃ hM1.2.2 hM3.2.2 hR0.2.2.2 _ _ _ _ _ (c3b_lt_R1_cond v₁ v₂ v₃ hc1 hc2 hv1 hv2 hv3 hcmp hv_nz1 hv_nz2)
  have hR2 := b1_step_ord_xt_staged hF₀ hF₁ hF₂ hF₃ hM0.2.2 hR1.2.2.1 hR0.2.2.1 _ _ _ _ _ (c3b_lt_R2_cond v₁ v₂ v₃ hc1 hc2 hv1 hv2 hv3 hcmp hv_nz1 hv_nz2)
  have hR3 := b1_step_ord_xt_staged hF₀ hF₁ hF₂ hF₃ hR2.2.1 hR1.2.1 hR0.2.1 _ _ _ _ _ (c3b_lt_R3_cond v₁ v₂ v₃ hc1 hc2 hv1 hv2 hv3 hcmp hv_nz1 hv_nz2)
  refine finish_xt_chamber ⟨hM0.1, hM0.2.1⟩ ⟨hM1.1, hM1.2.1⟩ ⟨hM2.1, hM2.2.1⟩
    ⟨hM3.1, hM3.2.1⟩ ⟨hM4.1, hM4.2.1⟩ ⟨hM5.1, hM5.2.1⟩
    hL0.1 hL1.1 hL2.1 hL3.1 hR0.1 hR1.1 hR2.1 hR3.1 2 0 1 ?_
  simp only [leftPath, rightPath, step₁₂₃, step₁₂₄, step₁₃₄, step₂₃₄, onTriple, readTriple,
    Function.update_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Fin.isValue, Fin.reduceEq, ↓reduceIte]
  exact pgl2_of_ord_neK hL3.2.1 hR3.2.2.2 0 1 (by dsimp; omega)

set_option linter.unusedVariables false in
private theorem c3b_eq_M0_cond {K : Type u} [Field K] [CharZero K]
    (v₁ v₂ v₃ : ℤ) {c₁ c₂ : K}
    (hc1 : c₁ ≠ 0) (hc2 : c₂ ≠ 0)
    (hv1 : v₁ = -v₂ - 2)
    (hv2 : v₂ ≤ -2)
    (hv3 : v₃ = 0)
    (hv_nz1 : ((v₂ : K) + (1 : K)) ≠ 0) :
    XTCondQ (.XL) (-v₂ - 1) ((-v₂ - 2) * 1 + (-v₂)) ⟨4, 1, [((c₁) / (c₂))]⟩ ⟨4, 0, [c₁ * ((((1 : K)) / (c₂)))]⟩ ∧
    XTCondQ (.XE (.TE 0)) (match (.XL : XTMode) with | .XL => (-v₂ - 1) | .XR => (-v₂ - 2) * 1 + (-v₂) | .XE _ => (-v₂ - 1)) ((v₂) * 1 + (-v₂) + (-v₂ - 1))
      (xtAddJ (.XL) ⟨4, 1, [((c₁) / (c₂))]⟩ ⟨4, 0, [c₁ * ((((1 : K)) / (c₂)))]⟩) ⟨4, 0 + 1, [c₂ * ((((1 : K)) / (c₂))) * (((c₁) / (c₂)))]⟩ ∧
    JPDivOK (jpNeg (xtAddJ (.XE (.TE 0)) (xtAddJ (.XL) ⟨4, 1, [((c₁) / (c₂))]⟩ ⟨4, 0, [c₁ * ((((1 : K)) / (c₂)))]⟩) ⟨4, 0 + 1, [c₂ * ((((1 : K)) / (c₂))) * (((c₁) / (c₂)))]⟩)) ⟨4, 1, [((c₁) / (c₂))]⟩ ⟨3, 0, [(-(2 : K))]⟩ ∧
    JPDivOK (jpMul ⟨3, 0, [(-(2 : K))]⟩ ⟨4, 1, [((c₁) / (c₂))]⟩) ⟨4, 0, [(((1 : K)) / (c₂))]⟩ ⟨3, 1, [(-(2 : K) * c₁)]⟩ := by
  try generalize h__d1 : ((v₂ : K) + (1 : K)) = d__1 at *
  refine ⟨(by b1_om), ⟨by b1_om, by b1_om, by b1_om, by b1_zto, by b1_nz_goal (div_ne_zero (mul_ne_zero ((by norm_num : (2 : K) ≠ 0)) hc1) (hc2))⟩,
    ⟨by b1_om, by b1_nz_goal (div_ne_zero (hc1) (hc2)), by b1_om, by b1_om, by b1_eq⟩,
    ⟨by b1_om, by b1_nz_goal (div_ne_zero ((by norm_num : (1 : K) ≠ 0)) (hc2)), by b1_om, by b1_om, by b1_eq⟩⟩

set_option linter.unusedVariables false in
private theorem c3b_eq_M1_cond {K : Type u} [Field K] [CharZero K]
    (v₁ v₂ v₃ : ℤ) {c₁ c₂ : K}
    (hc1 : c₁ ≠ 0) (hc2 : c₂ ≠ 0)
    (hv1 : v₁ = -v₂ - 2)
    (hv2 : v₂ ≤ -2)
    (hv3 : v₃ = 0)
    (hv_nz1 : ((v₂ : K) + (1 : K)) ≠ 0) :
    XTCondQ (.XL) (-v₂ - 1) ((-v₂ - 2) * 1 + (-v₂)) ⟨4, 1, [((c₁) / (c₂))]⟩ ⟨4, 0, [c₁ * ((((2 : K)) / (c₂)))]⟩ ∧
    XTCondQ (.XE (.TE 0)) (match (.XL : XTMode) with | .XL => (-v₂ - 1) | .XR => (-v₂ - 2) * 1 + (-v₂) | .XE _ => (-v₂ - 1)) ((v₂) * 1 + (-v₂) + (-v₂ - 1))
      (xtAddJ (.XL) ⟨4, 1, [((c₁) / (c₂))]⟩ ⟨4, 0, [c₁ * ((((2 : K)) / (c₂)))]⟩) ⟨4, 0 + 1, [c₂ * ((((2 : K)) / (c₂))) * (((c₁) / (c₂)))]⟩ ∧
    JPDivOK (jpNeg (xtAddJ (.XE (.TE 0)) (xtAddJ (.XL) ⟨4, 1, [((c₁) / (c₂))]⟩ ⟨4, 0, [c₁ * ((((2 : K)) / (c₂)))]⟩) ⟨4, 0 + 1, [c₂ * ((((2 : K)) / (c₂))) * (((c₁) / (c₂)))]⟩)) ⟨4, 1, [((c₁) / (c₂))]⟩ ⟨3, 0, [(-(3 : K))]⟩ ∧
    JPDivOK (jpMul ⟨3, 0, [(-(3 : K))]⟩ ⟨4, 1, [((c₁) / (c₂))]⟩) ⟨4, 0, [(((2 : K)) / (c₂))]⟩ ⟨3, 1, [(((-(3 : K) * c₁)) / ((2 : K)))]⟩ := by
  try generalize h__d1 : ((v₂ : K) + (1 : K)) = d__1 at *
  refine ⟨(by b1_om), ⟨by b1_om, by b1_om, by b1_om, by b1_zto, by b1_nz_goal (div_ne_zero (mul_ne_zero ((by norm_num : (3 : K) ≠ 0)) hc1) (hc2))⟩,
    ⟨by b1_om, by b1_nz_goal (div_ne_zero (hc1) (hc2)), by b1_om, by b1_om, by b1_eq⟩,
    ⟨by b1_om, by b1_nz_goal (div_ne_zero ((by norm_num : (2 : K) ≠ 0)) (hc2)), by b1_om, by b1_om, by b1_eq⟩⟩

set_option linter.unusedVariables false in
private theorem c3b_eq_M2_cond {K : Type u} [Field K] [CharZero K]
    (v₁ v₂ v₃ : ℤ) {c₁ c₂ : K}
    (hc1 : c₁ ≠ 0) (hc2 : c₂ ≠ 0)
    (hv1 : v₁ = -v₂ - 2)
    (hv2 : v₂ ≤ -2)
    (hv3 : v₃ = 0)
    (hv_nz1 : ((v₂ : K) + (1 : K)) ≠ 0) :
    XTCondQ (.XL) (-v₂ - 1) ((-v₂ - 2) * 1 + (-v₂)) ⟨4, 1, [((((2 : K) * c₁)) / (c₂))]⟩ ⟨4, 0, [c₁ * ((((1 : K)) / (c₂)))]⟩ ∧
    XTCondQ (.XE (.TE 0)) (match (.XL : XTMode) with | .XL => (-v₂ - 1) | .XR => (-v₂ - 2) * 1 + (-v₂) | .XE _ => (-v₂ - 1)) ((v₂) * 1 + (-v₂) + (-v₂ - 1))
      (xtAddJ (.XL) ⟨4, 1, [((((2 : K) * c₁)) / (c₂))]⟩ ⟨4, 0, [c₁ * ((((1 : K)) / (c₂)))]⟩) ⟨4, 0 + 1, [c₂ * ((((1 : K)) / (c₂))) * (((((2 : K) * c₁)) / (c₂)))]⟩ ∧
    JPDivOK (jpNeg (xtAddJ (.XE (.TE 0)) (xtAddJ (.XL) ⟨4, 1, [((((2 : K) * c₁)) / (c₂))]⟩ ⟨4, 0, [c₁ * ((((1 : K)) / (c₂)))]⟩) ⟨4, 0 + 1, [c₂ * ((((1 : K)) / (c₂))) * (((((2 : K) * c₁)) / (c₂)))]⟩)) ⟨4, 1, [((((2 : K) * c₁)) / (c₂))]⟩ ⟨3, 0, [(-(2 : K))]⟩ ∧
    JPDivOK (jpMul ⟨3, 0, [(-(2 : K))]⟩ ⟨4, 1, [((((2 : K) * c₁)) / (c₂))]⟩) ⟨4, 0, [(((1 : K)) / (c₂))]⟩ ⟨3, 1, [(-(4 : K) * c₁)]⟩ := by
  try generalize h__d1 : ((v₂ : K) + (1 : K)) = d__1 at *
  refine ⟨(by b1_om), ⟨by b1_om, by b1_om, by b1_om, by b1_zto, by b1_nz_goal (div_ne_zero (mul_ne_zero ((by norm_num : (4 : K) ≠ 0)) hc1) (hc2))⟩,
    ⟨by b1_om, by b1_nz_goal (div_ne_zero ((by have h_fac : ((2 : K) * c₁) = (2 : K) * c₁ := (by ring); rw [h_fac]; exact mul_ne_zero ((by norm_num : (2 : K) ≠ 0)) hc1 : ((2 : K) * c₁) ≠ 0)) (hc2)), by b1_om, by b1_om, by b1_eq⟩,
    ⟨by b1_om, by b1_nz_goal (div_ne_zero ((by norm_num : (1 : K) ≠ 0)) (hc2)), by b1_om, by b1_om, by b1_eq⟩⟩

set_option linter.unusedVariables false in
private theorem c3b_eq_M3_cond {K : Type u} [Field K] [CharZero K]
    (v₁ v₂ v₃ : ℤ) {c₁ c₂ : K}
    (hc1 : c₁ ≠ 0) (hc2 : c₂ ≠ 0)
    (hv1 : v₁ = -v₂ - 2)
    (hv2 : v₂ ≤ -2)
    (hv3 : v₃ = 0)
    (hv_nz1 : ((v₂ : K) + (1 : K)) ≠ 0) :
    XTCondQ (.XL) (-v₂ - 1) ((-v₂ - 2) * 1 + (-v₂)) ⟨4, 1, [((c₁) / (c₂))]⟩ ⟨4, 0, [c₁ * ((((3 : K)) / (c₂)))]⟩ ∧
    XTCondQ (.XE (.TE 0)) (match (.XL : XTMode) with | .XL => (-v₂ - 1) | .XR => (-v₂ - 2) * 1 + (-v₂) | .XE _ => (-v₂ - 1)) ((v₂) * 1 + (-v₂) + (-v₂ - 1))
      (xtAddJ (.XL) ⟨4, 1, [((c₁) / (c₂))]⟩ ⟨4, 0, [c₁ * ((((3 : K)) / (c₂)))]⟩) ⟨4, 0 + 1, [c₂ * ((((3 : K)) / (c₂))) * (((c₁) / (c₂)))]⟩ ∧
    JPDivOK (jpNeg (xtAddJ (.XE (.TE 0)) (xtAddJ (.XL) ⟨4, 1, [((c₁) / (c₂))]⟩ ⟨4, 0, [c₁ * ((((3 : K)) / (c₂)))]⟩) ⟨4, 0 + 1, [c₂ * ((((3 : K)) / (c₂))) * (((c₁) / (c₂)))]⟩)) ⟨4, 1, [((c₁) / (c₂))]⟩ ⟨3, 0, [(-(4 : K))]⟩ ∧
    JPDivOK (jpMul ⟨3, 0, [(-(4 : K))]⟩ ⟨4, 1, [((c₁) / (c₂))]⟩) ⟨4, 0, [(((3 : K)) / (c₂))]⟩ ⟨3, 1, [(((-(4 : K) * c₁)) / ((3 : K)))]⟩ := by
  try generalize h__d1 : ((v₂ : K) + (1 : K)) = d__1 at *
  refine ⟨(by b1_om), ⟨by b1_om, by b1_om, by b1_om, by b1_zto, by b1_nz_goal (div_ne_zero (mul_ne_zero ((by norm_num : (4 : K) ≠ 0)) hc1) (hc2))⟩,
    ⟨by b1_om, by b1_nz_goal (div_ne_zero (hc1) (hc2)), by b1_om, by b1_om, by b1_eq⟩,
    ⟨by b1_om, by b1_nz_goal (div_ne_zero ((by norm_num : (3 : K) ≠ 0)) (hc2)), by b1_om, by b1_om, by b1_eq⟩⟩

set_option linter.unusedVariables false in
private theorem c3b_eq_M4_cond {K : Type u} [Field K] [CharZero K]
    (v₁ v₂ v₃ : ℤ) {c₁ c₂ : K}
    (hc1 : c₁ ≠ 0) (hc2 : c₂ ≠ 0)
    (hv1 : v₁ = -v₂ - 2)
    (hv2 : v₂ ≤ -2)
    (hv3 : v₃ = 0)
    (hv_nz1 : ((v₂ : K) + (1 : K)) ≠ 0) :
    XTCondQ (.XL) (-v₂ - 1) ((-v₂ - 2) * 1 + (-v₂)) ⟨4, 1, [((((3 : K) * c₁)) / (c₂))]⟩ ⟨4, 0, [c₁ * ((((1 : K)) / (c₂)))]⟩ ∧
    XTCondQ (.XE (.TE 0)) (match (.XL : XTMode) with | .XL => (-v₂ - 1) | .XR => (-v₂ - 2) * 1 + (-v₂) | .XE _ => (-v₂ - 1)) ((v₂) * 1 + (-v₂) + (-v₂ - 1))
      (xtAddJ (.XL) ⟨4, 1, [((((3 : K) * c₁)) / (c₂))]⟩ ⟨4, 0, [c₁ * ((((1 : K)) / (c₂)))]⟩) ⟨4, 0 + 1, [c₂ * ((((1 : K)) / (c₂))) * (((((3 : K) * c₁)) / (c₂)))]⟩ ∧
    JPDivOK (jpNeg (xtAddJ (.XE (.TE 0)) (xtAddJ (.XL) ⟨4, 1, [((((3 : K) * c₁)) / (c₂))]⟩ ⟨4, 0, [c₁ * ((((1 : K)) / (c₂)))]⟩) ⟨4, 0 + 1, [c₂ * ((((1 : K)) / (c₂))) * (((((3 : K) * c₁)) / (c₂)))]⟩)) ⟨4, 1, [((((3 : K) * c₁)) / (c₂))]⟩ ⟨3, 0, [(-(2 : K))]⟩ ∧
    JPDivOK (jpMul ⟨3, 0, [(-(2 : K))]⟩ ⟨4, 1, [((((3 : K) * c₁)) / (c₂))]⟩) ⟨4, 0, [(((1 : K)) / (c₂))]⟩ ⟨3, 1, [(-(6 : K) * c₁)]⟩ := by
  try generalize h__d1 : ((v₂ : K) + (1 : K)) = d__1 at *
  refine ⟨(by b1_om), ⟨by b1_om, by b1_om, by b1_om, by b1_zto, by b1_nz_goal (div_ne_zero (mul_ne_zero ((by norm_num : (6 : K) ≠ 0)) hc1) (hc2))⟩,
    ⟨by b1_om, by b1_nz_goal (div_ne_zero ((by have h_fac : ((3 : K) * c₁) = (3 : K) * c₁ := (by ring); rw [h_fac]; exact mul_ne_zero ((by norm_num : (3 : K) ≠ 0)) hc1 : ((3 : K) * c₁) ≠ 0)) (hc2)), by b1_om, by b1_om, by b1_eq⟩,
    ⟨by b1_om, by b1_nz_goal (div_ne_zero ((by norm_num : (1 : K) ≠ 0)) (hc2)), by b1_om, by b1_om, by b1_eq⟩⟩

set_option linter.unusedVariables false in
private theorem c3b_eq_M5_cond {K : Type u} [Field K] [CharZero K]
    (v₁ v₂ v₃ : ℤ) {c₁ c₂ : K}
    (hc1 : c₁ ≠ 0) (hc2 : c₂ ≠ 0)
    (hv1 : v₁ = -v₂ - 2)
    (hv2 : v₂ ≤ -2)
    (hv3 : v₃ = 0)
    (hv_nz1 : ((v₂ : K) + (1 : K)) ≠ 0) :
    XTCondQ (.XL) 0 ((-v₂ - 2) * 1 + 1) ⟨4, 1, [((((3 : K) * c₁)) / (c₂))]⟩ ⟨4, 0, [c₁ * ((((2 : K)) / (c₂)))]⟩ ∧
    XTCondQ (.XR) (match (.XL : XTMode) with | .XL => 0 | .XR => (-v₂ - 2) * 1 + 1 | .XE _ => 0) ((v₂) * 1 + 1 + 0)
      (xtAddJ (.XL) ⟨4, 1, [((((3 : K) * c₁)) / (c₂))]⟩ ⟨4, 0, [c₁ * ((((2 : K)) / (c₂)))]⟩) ⟨4, 0 + 1, [c₂ * ((((2 : K)) / (c₂))) * (((((3 : K) * c₁)) / (c₂)))]⟩ ∧
    JPDivOK (jpNeg (xtAddJ (.XR) (xtAddJ (.XL) ⟨4, 1, [((((3 : K) * c₁)) / (c₂))]⟩ ⟨4, 0, [c₁ * ((((2 : K)) / (c₂)))]⟩) ⟨4, 0 + 1, [c₂ * ((((2 : K)) / (c₂))) * (((((3 : K) * c₁)) / (c₂)))]⟩)) ⟨4, 1, [((((3 : K) * c₁)) / (c₂))]⟩ ⟨3, 0, [(-(2 : K))]⟩ ∧
    JPDivOK (jpMul ⟨3, 0, [(-(2 : K))]⟩ ⟨4, 1, [((((3 : K) * c₁)) / (c₂))]⟩) ⟨4, 0, [(((2 : K)) / (c₂))]⟩ ⟨3, 1, [(-(3 : K) * c₁)]⟩ := by
  try generalize h__d1 : ((v₂ : K) + (1 : K)) = d__1 at *
  refine ⟨(by b1_om), (by b1_om),
    ⟨by b1_om, by b1_nz_goal (div_ne_zero ((by have h_fac : ((3 : K) * c₁) = (3 : K) * c₁ := (by ring); rw [h_fac]; exact mul_ne_zero ((by norm_num : (3 : K) ≠ 0)) hc1 : ((3 : K) * c₁) ≠ 0)) (hc2)), by b1_om, by b1_om, by b1_eq⟩,
    ⟨by b1_om, by b1_nz_goal (div_ne_zero ((by norm_num : (2 : K) ≠ 0)) (hc2)), by b1_om, by b1_om, by b1_eq⟩⟩

set_option linter.unusedVariables false in
set_option maxHeartbeats 1200000 in
private theorem c3b_eq_L0_cond {K : Type u} [Field K] [CharZero K]
    (v₁ v₂ v₃ : ℤ) {c₁ c₂ : K}
    (hc1 : c₁ ≠ 0) (hc2 : c₂ ≠ 0)
    (hv1 : v₁ = -v₂ - 2)
    (hv2 : v₂ ≤ -2)
    (hv3 : v₃ = 0)
    (hv_nz1 : ((v₂ : K) + (1 : K)) ≠ 0) :
    B1StepStgCond ⟨.XE (.TL), .XR, .XE (.TL), .XL, .XL, .XE (.TR), .XL, .XE (.TE 0), .XL, .XL, .XL, .XR, .XR, .XE (.TE 0), .XL, .XE (.TE 0)⟩ (-v₂ - 2) (v₂) (0) c₁ c₂
      ⟨0, 0, (-v₂), (-v₂ - 1)⟩ ⟨0, 0, (-v₂), (-v₂ - 1)⟩ ⟨0, 0, (-v₂), (-v₂ - 1)⟩
      ⟨⟨3, 0, [(-(2 : K))]⟩, ⟨3, 1, [(-(2 : K) * c₁)]⟩, ⟨4, 0, [(((1 : K)) / (c₂))]⟩, ⟨4, 1, [((c₁) / (c₂))]⟩⟩
      ⟨⟨3, 0, [(-(3 : K))]⟩, ⟨3, 1, [(((-(3 : K) * c₁)) / ((2 : K)))]⟩, ⟨4, 0, [(((2 : K)) / (c₂))]⟩, ⟨4, 1, [((c₁) / (c₂))]⟩⟩
      ⟨⟨3, 0, [(-(2 : K))]⟩, ⟨3, 1, [(-(4 : K) * c₁)]⟩, ⟨4, 0, [(((1 : K)) / (c₂))]⟩, ⟨4, 1, [((((2 : K) * c₁)) / (c₂))]⟩⟩
      ⟨0, (v₁ + 1), (-v₂), (v₁ - v₂)⟩ ⟨0, (v₁ + v₂ + 2), (-2 * v₂ - 1), (v₁ - v₂)⟩ ⟨(-v₁ - 1), (-v₁ - 1), (-v₁ - v₂ - 1), (-v₁ - v₂ - 2)⟩
      ⟨⟨3, 1, [(((-(2 : K) * c₁)) / (c₂))]⟩,
       ⟨3, 1, [(((-(3 : K) * c₁)) / (c₂))]⟩,
       ⟨3, 1, [(((-(4 : K) * c₁)) / (c₂))]⟩,
       ⟨3, 0, [(6 : K)]⟩,
       ⟨3, 0, [(((-(2 : K))) / (c₂)), ((((16 : K) * c₁)) / (c₂))]⟩,
       ⟨3, 1, [(((-(8 : K) * c₁)) / (c₂ * c₂))]⟩,
       ⟨3, 1, [((c₁) / (c₂ * c₂)), (((-(8 : K) * c₁ * c₁)) / (c₂ * c₂))]⟩,
       ⟨3, 2, [((((2 : K) * c₁ * c₁)) / (c₂ * c₂))]⟩,
       ⟨3, 1, [(((-(12 : K) * c₁)) / (c₂))]⟩,
       ⟨3, 3, [(((-(4 : K) * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂))]⟩,
       ⟨3, 3, [((((12 : K) * c₁ * c₁ * c₁)) / (c₂ * c₂))]⟩,
       ⟨3, 2, [(((-(24 : K) * c₁ * c₁)) / (c₂))]⟩,
       ⟨3, 2, [(((-(3 : K) * c₁ * c₁)) / (c₂)), (((-(24 : K) * c₁ * c₁ * c₁)) / (c₂))]⟩,
       ⟨3, 3, [(((-(24 : K) * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂))]⟩,
       ⟨3, 1, [((6 : K) * c₁)]⟩,
       ⟨3, 1, [(((-(2 : K) * c₁)) / (c₂))]⟩,
       ⟨3, -1, [(((-c₂ * c₂)) / ((8 : K) * c₁)), (-c₂ * c₂)]⟩,
       ⟨3, 1, [((2 : K) * c₁)]⟩,
       ⟨3, 0, [(1 : K), (-(8 : K) * c₁)]⟩,
       ⟨3, 0, [(1 : K), ((8 : K) * c₁)]⟩,
       ⟨3, 0, [(1 : K), (-(8 : K) * c₁)]⟩,
       ⟨3, 0, [c₁, ((8 : K) * (v₂ : K) * c₁ * c₁ + (16 : K) * c₁ * c₁), ((32 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ + (160 : K) * (v₂ : K) * c₁ * c₁ * c₁ + (192 : K) * c₁ * c₁ * c₁)]⟩,
       ⟨3, 0, [c₂, (-(8 : K) * (v₂ : K) * c₁ * c₂), ((32 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₂ - (32 : K) * (v₂ : K) * c₁ * c₁ * c₂)]⟩,
       ⟨3, 0, [(1 : K)]⟩,
       ⟨1, 0, [c₁]⟩,
       ⟨1, 0, [c₂]⟩,
       ⟨3, 0, [(1 : K)]⟩,
       ⟨1, 0, [c₁]⟩,
       ⟨3, 0, [c₂, (-(8 : K) * (v₂ : K) * c₁ * c₂), ((32 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₂ - (32 : K) * (v₂ : K) * c₁ * c₁ * c₂)]⟩,
       ⟨3, 0, [(1 : K)]⟩,
       ⟨3, 0, [(((-(2 : K) * c₁)) / (c₂)), (((-(16 : K) * (v₂ : K) * c₁ * c₁ - (16 : K) * c₁ * c₁)) / (c₂)), (((-(64 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ - (192 : K) * (v₂ : K) * c₁ * c₁ * c₁ - (128 : K) * c₁ * c₁ * c₁)) / (c₂))]⟩,
       ⟨3, 0, [(4 : K), ((16 : K) * (v₂ : K) * c₁ + (16 : K) * c₁), (-(64 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ - (64 : K) * (v₂ : K) * c₁ * c₁)]⟩,
       ⟨3, 1, [((((8 : K) * c₁)) / (c₂)), ((((32 : K) * (v₂ : K) * c₁ * c₁ + (32 : K) * c₁ * c₁)) / (c₂)), (((-(128 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ - (128 : K) * (v₂ : K) * c₁ * c₁ * c₁)) / (c₂))]⟩,
       ⟨1, 1, [(((-(8 : K) * c₁ * c₁)) / (c₂ * c₂))]⟩,
       ⟨3, 0, [(1 : K)]⟩,
       ⟨3, 2, [((((2 : K) * c₁ * c₁)) / (c₂ * c₂))]⟩,
       ⟨3, 3, [((((2 : K) * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂)), (((-(16 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (16 : K) * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂)), ((((64 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (64 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂))]⟩,
       ⟨1, 2, [((((2 : K) * c₁ * c₁)) / (c₂ * c₂))]⟩,
       ⟨3, 3, [(((-(2 : K) * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂)), ((((16 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (16 : K) * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂)), (((-(64 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (64 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂))]⟩,
       ⟨3, 3, [(((-(4 : K) * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨3, 3, [(((-(4 : K) * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨3, 4, [(((-(12 : K) * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂ * c₂)), ((((32 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (32 : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂ * c₂)), ((((384 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (896 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (512 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨3, 3, [(((-(4 : K) * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂))]⟩,
       ⟨3, 3, [((((12 : K) * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂)), ((((64 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (64 : K) * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂)), (((-(256 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (256 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂))]⟩,
       ⟨3, 0, [(-(1 : K))]⟩,
       ⟨3, 1, [(-(3 : K)), ((8 : K) * (v₂ : K) * c₁ + (8 : K) * c₁), ((96 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ + (224 : K) * (v₂ : K) * c₁ * c₁ + (128 : K) * c₁ * c₁)]⟩,
       ⟨3, 0, [((((3 : K) * c₂)) / (c₁)), ((16 : K) * (v₂ : K) * c₂ + (16 : K) * c₂), (-(64 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₂ - (64 : K) * (v₂ : K) * c₁ * c₂)]⟩,
       ⟨3, 0, [(-(1 : K))]⟩,
       ⟨3, -1, [(((-(1 : K))) / ((3 : K))), (((-(8 : K) * (v₂ : K) * c₁ - (8 : K) * c₁)) / ((9 : K))), (((-(352 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ - (800 : K) * (v₂ : K) * c₁ * c₁ - (448 : K) * c₁ * c₁)) / ((27 : K)))]⟩,
       ⟨3, 0, [((c₁) / ((3 : K) * c₂)), (((-(16 : K) * (v₂ : K) * c₁ * c₁ - (16 : K) * c₁ * c₁)) / ((9 : K) * c₂)), ((((448 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ + (704 : K) * (v₂ : K) * c₁ * c₁ * c₁ + (256 : K) * c₁ * c₁ * c₁)) / ((27 : K) * c₂))]⟩,
       ⟨⟨3, 0, [(-(6 : K))]⟩, ⟨3, 0, [(-(2 : K) * c₁), (((-(16 : K) * (v₂ : K) * c₁ * c₁ - (16 : K) * c₁ * c₁)) / ((3 : K))), (((-(704 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ - (1600 : K) * (v₂ : K) * c₁ * c₁ * c₁ - (896 : K) * c₁ * c₁ * c₁)) / ((9 : K)))]⟩, ⟨3, 0, [(((2 : K)) / (c₂)), (((-(16 : K) * c₁)) / (c₂))]⟩, ⟨3, 0, [((((2 : K) * c₁)) / ((3 : K) * c₂)), ((((16 : K) * (v₂ : K) * c₁ * c₁ + (16 : K) * c₁ * c₁)) / ((9 : K) * c₂)), ((((704 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ + (1600 : K) * (v₂ : K) * c₁ * c₁ * c₁ + (896 : K) * c₁ * c₁ * c₁)) / ((27 : K) * c₂))]⟩⟩,
       ⟨⟨3, 0, [(-(1 : K))]⟩, ⟨3, -1, [((c₂) / ((24 : K))), (((-(2 : K) * (v₂ : K) * c₁ * c₂ + c₁ * c₂)) / ((9 : K))), ((((56 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₂ + (40 : K) * (v₂ : K) * c₁ * c₁ * c₂ - (16 : K) * c₁ * c₁ * c₂)) / ((27 : K)))]⟩, ⟨3, 1, [(((-(8 : K) * c₁)) / (c₂ * c₂))]⟩, ⟨3, 0, [((c₁) / ((3 : K) * c₂)), (((-(16 : K) * (v₂ : K) * c₁ * c₁ - (16 : K) * c₁ * c₁)) / ((9 : K) * c₂)), ((((448 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ + (704 : K) * (v₂ : K) * c₁ * c₁ * c₁ + (256 : K) * c₁ * c₁ * c₁)) / ((27 : K) * c₂))]⟩⟩,
       ⟨⟨2, 1, [(-(3 : K)), ((8 : K) * (v₂ : K) * c₁ + (8 : K) * c₁)]⟩, ⟨2, 2, [(-(6 : K) * c₁), ((16 : K) * (v₂ : K) * c₁ * c₁ + (16 : K) * c₁ * c₁)]⟩, ⟨2, 1, [(((3 : K)) / (c₂)), ((((16 : K) * (v₂ : K) * c₁ - (8 : K) * c₁)) / (c₂))]⟩, ⟨2, 2, [((((6 : K) * c₁)) / (c₂)), ((((32 : K) * (v₂ : K) * c₁ * c₁ + (32 : K) * c₁ * c₁)) / (c₂))]⟩⟩⟩ := by
  dsimp (config := { zeta := true, beta := true, iota := true, proj := true }) only [B1StepStgCond]
  try generalize h__d1 : ((v₂ : K) + (1 : K)) = d__1 at *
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
      (by b1_om), by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_zto, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-12 : K) ≠ 0)) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2) hc2))⟩, by b1_jp,
      (by b1_om), by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_zto, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (12 : K) ≠ 0)) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2))⟩, by b1_jp⟩,
     ⟨⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (4 : K) ≠ 0)) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (4 : K) ≠ 0)) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (4 : K) ≠ 0)) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (by norm_num : (-1 : K) ≠ 0), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (by norm_num : (-3 : K) ≠ 0), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero ((by norm_num : (3 : K) ≠ 0)) hc2) (hc1)), by b1_om, by b1_om, by b1_eq⟩,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp⟩⟩

set_option linter.unusedVariables false in
set_option maxHeartbeats 1200000 in
private theorem c3b_eq_L1_cond {K : Type u} [Field K] [CharZero K]
    (v₁ v₂ v₃ : ℤ) {c₁ c₂ : K}
    (hc1 : c₁ ≠ 0) (hc2 : c₂ ≠ 0)
    (hv1 : v₁ = -v₂ - 2)
    (hv2 : v₂ ≤ -2)
    (hv3 : v₃ = 0)
    (hv_nz1 : ((v₂ : K) + (1 : K)) ≠ 0) :
    B1StepStgCond ⟨.XE (.TL), .XR, .XE (.TL), .XL, .XL, .XE (.TR), .XL, .XE (.TE 0), .XL, .XL, .XL, .XR, .XR, .XE (.TE 0), .XE (.TE 0), .XE (.TE 0)⟩ (-v₂ - 2) (v₂) (0) c₁ c₂
      ⟨0, (v₁ + 1), (-v₂), (v₁ - v₂)⟩ ⟨0, 0, (-v₂), (-v₂ - 1)⟩ ⟨0, 0, (-v₂), (-v₂ - 1)⟩
      ⟨⟨3, 0, [(-(6 : K))]⟩, ⟨3, 0, [(-(2 : K) * c₁), (((-(16 : K) * (v₂ : K) * c₁ * c₁ - (16 : K) * c₁ * c₁)) / ((3 : K))), (((-(704 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ - (1600 : K) * (v₂ : K) * c₁ * c₁ * c₁ - (896 : K) * c₁ * c₁ * c₁)) / ((9 : K)))]⟩, ⟨3, 0, [(((2 : K)) / (c₂)), (((-(16 : K) * c₁)) / (c₂))]⟩, ⟨3, 0, [((((2 : K) * c₁)) / ((3 : K) * c₂)), ((((16 : K) * (v₂ : K) * c₁ * c₁ + (16 : K) * c₁ * c₁)) / ((9 : K) * c₂)), ((((704 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ + (1600 : K) * (v₂ : K) * c₁ * c₁ * c₁ + (896 : K) * c₁ * c₁ * c₁)) / ((27 : K) * c₂))]⟩⟩
      ⟨⟨3, 0, [(-(4 : K))]⟩, ⟨3, 1, [(((-(4 : K) * c₁)) / ((3 : K)))]⟩, ⟨4, 0, [(((3 : K)) / (c₂))]⟩, ⟨4, 1, [((c₁) / (c₂))]⟩⟩
      ⟨⟨3, 0, [(-(2 : K))]⟩, ⟨3, 1, [(-(6 : K) * c₁)]⟩, ⟨4, 0, [(((1 : K)) / (c₂))]⟩, ⟨4, 1, [((((3 : K) * c₁)) / (c₂))]⟩⟩
      ⟨0, (v₁ + 1), (-v₂), (v₁ - v₂)⟩ ⟨0, (v₁ + v₂ + 2), (-2 * v₂ - 1), (v₁ - v₂)⟩ ⟨0, (-v₁ - 1), (-v₂), (-v₁ - v₂ - 2)⟩
      ⟨⟨3, 0, [(((-(4 : K) * c₁)) / (c₂)), (((-(32 : K) * (v₂ : K) * c₁ * c₁ - (32 : K) * c₁ * c₁)) / ((3 : K) * c₂)), (((-(1408 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ - (3200 : K) * (v₂ : K) * c₁ * c₁ * c₁ - (1792 : K) * c₁ * c₁ * c₁)) / ((9 : K) * c₂))]⟩,
       ⟨3, 1, [(((-(4 : K) * c₁)) / (c₂))]⟩,
       ⟨3, 1, [(((-(6 : K) * c₁)) / (c₂))]⟩,
       ⟨3, 0, [(24 : K)]⟩,
       ⟨3, 0, [(((-(4 : K))) / (c₂)), ((((140 : K) * c₁)) / (c₂))]⟩,
       ⟨3, 1, [(((-(54 : K) * c₁)) / (c₂ * c₂))]⟩,
       ⟨3, 0, [((((2 : K) * c₁)) / ((3 : K) * c₂ * c₂)), ((((16 : K) * (v₂ : K) * c₁ * c₁ - (146 : K) * c₁ * c₁)) / ((9 : K) * c₂ * c₂)), ((((704 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ + (304 : K) * (v₂ : K) * c₁ * c₁ * c₁ - (400 : K) * c₁ * c₁ * c₁)) / ((27 : K) * c₂ * c₂))]⟩,
       ⟨3, 2, [((((3 : K) * c₁ * c₁)) / (c₂ * c₂))]⟩,
       ⟨3, 0, [(((-(32 : K) * c₁)) / (c₂)), (((-(256 : K) * (v₂ : K) * c₁ * c₁ - (256 : K) * c₁ * c₁)) / ((3 : K) * c₂)), (((-(11264 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ - (25600 : K) * (v₂ : K) * c₁ * c₁ * c₁ - (14336 : K) * c₁ * c₁ * c₁)) / ((9 : K) * c₂))]⟩,
       ⟨3, 2, [(((-(4 : K) * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂)), (((-(32 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (32 : K) * c₁ * c₁ * c₁ * c₁)) / ((3 : K) * c₂ * c₂ * c₂)), (((-(1408 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (3200 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (1792 : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / ((9 : K) * c₂ * c₂ * c₂))]⟩,
       ⟨3, 2, [((((24 : K) * c₁ * c₁ * c₁)) / (c₂ * c₂)), ((((64 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (64 : K) * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂)), ((((2816 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (6400 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (3584 : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / ((3 : K) * c₂ * c₂))]⟩,
       ⟨3, 2, [(((-(144 : K) * c₁ * c₁)) / (c₂))]⟩,
       ⟨3, 1, [(((-(16 : K) * c₁ * c₁)) / ((9 : K) * c₂)), (((-(128 : K) * (v₂ : K) * c₁ * c₁ * c₁ - (1424 : K) * c₁ * c₁ * c₁)) / ((27 : K) * c₂)), (((-(5632 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (23168 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (17536 : K) * c₁ * c₁ * c₁ * c₁)) / ((81 : K) * c₂))]⟩,
       ⟨3, 2, [(((-(96 : K) * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂)), (((-(256 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (256 : K) * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂)), (((-(11264 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (25600 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (14336 : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / ((3 : K) * c₂ * c₂ * c₂))]⟩,
       ⟨3, 0, [((8 : K) * c₁), ((((64 : K) * (v₂ : K) * c₁ * c₁ + (64 : K) * c₁ * c₁)) / ((3 : K))), ((((2816 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ + (6400 : K) * (v₂ : K) * c₁ * c₁ * c₁ + (3584 : K) * c₁ * c₁ * c₁)) / ((9 : K)))]⟩,
       ⟨3, 0, [(((-(4 : K) * c₁)) / ((3 : K) * c₂)), (((-(32 : K) * (v₂ : K) * c₁ * c₁ - (32 : K) * c₁ * c₁)) / ((9 : K) * c₂)), (((-(1408 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ - (3200 : K) * (v₂ : K) * c₁ * c₁ * c₁ - (1792 : K) * c₁ * c₁ * c₁)) / ((27 : K) * c₂))]⟩,
       ⟨3, -1, [(((-c₂ * c₂)) / ((54 : K) * c₁)), (((-c₂ * c₂)) / ((2 : K)))]⟩,
       ⟨3, 2, [((((9 : K) * c₁)) / ((2 : K))), (-(12 : K) * (v₂ : K) * c₁ * c₁ - (12 : K) * c₁ * c₁), (-(144 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ - (336 : K) * (v₂ : K) * c₁ * c₁ * c₁ - (192 : K) * c₁ * c₁ * c₁)]⟩,
       ⟨3, 0, [(1 : K), (-(35 : K) * c₁)]⟩,
       ⟨3, 0, [(1 : K), ((27 : K) * c₁)]⟩,
       ⟨3, 0, [(1 : K), (-(27 : K) * c₁)]⟩,
       ⟨3, 0, [c₁, ((35 : K) * (v₂ : K) * c₁ * c₁ + (70 : K) * c₁ * c₁), ((((1225 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ + (6125 : K) * (v₂ : K) * c₁ * c₁ * c₁ + (7350 : K) * c₁ * c₁ * c₁)) / ((2 : K)))]⟩,
       ⟨3, 0, [c₂, (-(35 : K) * (v₂ : K) * c₁ * c₂), ((((1225 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₂ - (1225 : K) * (v₂ : K) * c₁ * c₁ * c₂)) / ((2 : K)))]⟩,
       ⟨3, 0, [(1 : K)]⟩,
       ⟨1, 0, [c₁]⟩,
       ⟨1, 0, [c₂]⟩,
       ⟨3, 0, [(1 : K)]⟩,
       ⟨1, 0, [c₁]⟩,
       ⟨3, 0, [c₂, (-(27 : K) * (v₂ : K) * c₁ * c₂), ((((729 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₂ - (729 : K) * (v₂ : K) * c₁ * c₁ * c₂)) / ((2 : K)))]⟩,
       ⟨3, 0, [(1 : K)]⟩,
       ⟨3, 0, [(((-(4 : K) * c₁)) / (c₂)), (((-(140 : K) * (v₂ : K) * c₁ * c₁ - (140 : K) * c₁ * c₁)) / (c₂)), (((-(2450 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ - (7350 : K) * (v₂ : K) * c₁ * c₁ * c₁ - (4900 : K) * c₁ * c₁ * c₁)) / (c₂))]⟩,
       ⟨3, 0, [(20 : K), ((140 : K) * (v₂ : K) * c₁ + (140 : K) * c₁), (-(2450 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ - (2450 : K) * (v₂ : K) * c₁ * c₁)]⟩,
       ⟨3, 0, [((((80 : K) * c₁)) / ((3 : K) * c₂)), ((((2320 : K) * (v₂ : K) * c₁ * c₁ + (2320 : K) * c₁ * c₁)) / ((9 : K) * c₂)), (((-(46600 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ + (2680 : K) * (v₂ : K) * c₁ * c₁ * c₁ + (49280 : K) * c₁ * c₁ * c₁)) / ((27 : K) * c₂))]⟩,
       ⟨1, 1, [(((-(54 : K) * c₁ * c₁)) / (c₂ * c₂))]⟩,
       ⟨3, 0, [(1 : K)]⟩,
       ⟨3, 2, [((((3 : K) * c₁ * c₁)) / (c₂ * c₂))]⟩,
       ⟨3, 2, [((((2 : K) * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂)), (((-(146 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (146 : K) * c₁ * c₁ * c₁ * c₁)) / ((3 : K) * c₂ * c₂ * c₂)), ((((5969 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (5569 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (400 : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / ((9 : K) * c₂ * c₂ * c₂))]⟩,
       ⟨3, 2, [((((3 : K) * c₁ * c₁)) / (c₂ * c₂))]⟩,
       ⟨3, 2, [(((-(2 : K) * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂)), ((((146 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (146 : K) * c₁ * c₁ * c₁ * c₁)) / ((3 : K) * c₂ * c₂ * c₂)), (((-(5969 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (5569 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (400 : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / ((9 : K) * c₂ * c₂ * c₂))]⟩,
       ⟨3, 2, [(((-(8 : K) * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂ * c₂)), (((-(256 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (256 : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / ((3 : K) * c₂ * c₂ * c₂ * c₂)), (((-(6656 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (31936 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (25280 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / ((9 : K) * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨3, 2, [(((-(8 : K) * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂ * c₂)), (((-(256 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (256 : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / ((3 : K) * c₂ * c₂ * c₂ * c₂)), (((-(6656 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (31936 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (25280 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / ((9 : K) * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨2, 2, [(((-(152 : K) * c₁ * c₁ * c₁ * c₁)) / ((3 : K) * c₂ * c₂ * c₂ * c₂)), ((((6520 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (6520 : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / ((9 : K) * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨3, 2, [(((-(16 : K) * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂)), (((-(1292 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (1292 : K) * c₁ * c₁ * c₁ * c₁)) / ((3 : K) * c₂ * c₂ * c₂)), (((-(67558 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (201650 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (134092 : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / ((9 : K) * c₂ * c₂ * c₂))]⟩,
       ⟨3, 2, [((((64 : K) * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂)), ((((1028 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (1028 : K) * c₁ * c₁ * c₁ * c₁)) / ((3 : K) * c₂ * c₂ * c₂)), (((-(114158 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (198970 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (84812 : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / ((9 : K) * c₂ * c₂ * c₂))]⟩,
       ⟨3, 0, [(-(1 : K))]⟩,
       ⟨2, 0, [(((-(19 : K))) / ((3 : K))), ((((1423 : K) * (v₂ : K) * c₁ + (1423 : K) * c₁)) / ((9 : K)))]⟩,
       ⟨3, 0, [((((8 : K) * c₂)) / (c₁)), (((-(85 : K) * (v₂ : K) * c₂ - (85 : K) * c₂)) / ((2 : K))), (((-(7487 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₂ - (21621 : K) * (v₂ : K) * c₁ * c₂ - (14134 : K) * c₁ * c₂)) / ((4 : K)))]⟩,
       ⟨1, 0, [(-(1 : K))]⟩,
       ⟨1, 0, [(((-(3 : K))) / ((19 : K)))]⟩,
       ⟨3, 0, [((c₁) / ((8 : K) * c₂)), ((((85 : K) * (v₂ : K) * c₁ * c₁ + (85 : K) * c₁ * c₁)) / ((128 : K) * c₂)), ((((67121 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ + (187418 : K) * (v₂ : K) * c₁ * c₁ * c₁ + (120297 : K) * c₁ * c₁ * c₁)) / ((2048 : K) * c₂))]⟩,
       ⟨⟨1, 0, [(-(24 : K))]⟩, ⟨1, 0, [(((-(24 : K) * c₁)) / ((19 : K)))]⟩, ⟨1, 0, [(((4 : K)) / (c₂))]⟩, ⟨1, 0, [((((4 : K) * c₁)) / ((19 : K) * c₂))]⟩⟩,
       ⟨⟨3, 0, [(-(1 : K))]⟩, ⟨3, -1, [((c₂) / ((432 : K))), ((((85 : K) * (v₂ : K) * c₁ * c₂ + (517 : K) * c₁ * c₂)) / ((6912 : K))), ((((67121 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₂ + (224138 : K) * (v₂ : K) * c₁ * c₁ * c₂ + (157017 : K) * c₁ * c₁ * c₂)) / ((110592 : K)))]⟩, ⟨3, 1, [(((-(54 : K) * c₁)) / (c₂ * c₂))]⟩, ⟨3, 0, [((c₁) / ((8 : K) * c₂)), ((((85 : K) * (v₂ : K) * c₁ * c₁ + (85 : K) * c₁ * c₁)) / ((128 : K) * c₂)), ((((67121 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ + (187418 : K) * (v₂ : K) * c₁ * c₁ * c₁ + (120297 : K) * c₁ * c₁ * c₁)) / ((2048 : K) * c₂))]⟩⟩,
       ⟨⟨2, 0, [(((-(19 : K))) / ((3 : K))), ((((1423 : K) * (v₂ : K) * c₁ + (1423 : K) * c₁)) / ((9 : K)))]⟩, ⟨2, 2, [(((-(57 : K) * c₁)) / ((2 : K))), ((((1575 : K) * (v₂ : K) * c₁ * c₁ + (1575 : K) * c₁ * c₁)) / ((2 : K)))]⟩, ⟨2, 0, [(((16 : K)) / ((3 : K) * c₂)), (((-(127 : K) * (v₂ : K) * c₁ - (1423 : K) * c₁)) / ((9 : K) * c₂))]⟩, ⟨2, 2, [((((24 : K) * c₁)) / (c₂)), (((-(255 : K) * (v₂ : K) * c₁ * c₁ - (255 : K) * c₁ * c₁)) / ((2 : K) * c₂))]⟩⟩⟩ := by
  dsimp (config := { zeta := true, beta := true, iota := true, proj := true }) only [B1StepStgCond]
  try generalize h__d1 : ((v₂ : K) + (1 : K)) = d__1 at *
  refine ⟨⟨by omega, by omega, by omega, by omega, by omega, by omega,
      by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
      by omega, by omega, by omega, by omega⟩,
     ⟨by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero ((by norm_num : (-4 : K) ≠ 0)) (hc2))⟩, by b1_jp,
      (by b1_om), by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero ((by norm_num : (2 : K) ≠ 0)) hc1) (mul_ne_zero (mul_ne_zero ((by norm_num : (3 : K) ≠ 0)) hc2) hc2))⟩, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-16 : K) ≠ 0)) hc1) hc1) (mul_ne_zero ((by norm_num : (9 : K) ≠ 0)) hc2))⟩, by b1_jp,
      (by b1_om), by b1_jp⟩,
     ⟨⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-96 : K) ≠ 0)) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-96 : K) ≠ 0)) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-96 : K) ≠ 0)) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero ((by norm_num : (-32 : K) ≠ 0)) hc1) (hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero ((by norm_num : (-32 : K) ≠ 0)) hc1) (hc2)), by b1_om, by b1_om, by b1_eq⟩,
      by b1_jp,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (3 : K) ≠ 0)) hc1) hc1) (mul_ne_zero (hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩⟩,
     ⟨by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev⟩,
     ⟨by b1_jp, ⟨by b1_om, by b1_om, by b1_om, by b1_zto, by b1_nz_goal (by norm_num : (20 : K) ≠ 0)⟩, by b1_jp, by b1_jp,
      by b1_jp, (by b1_om), by b1_jp,
      by b1_jp, by b1_jp, (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_zto, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-152 : K) ≠ 0)) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (3 : K) ≠ 0)) hc2) hc2) hc2) hc2))⟩, by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_zto, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-16 : K) ≠ 0)) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2))⟩, by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_zto, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (64 : K) ≠ 0)) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2))⟩, by b1_jp⟩,
     ⟨⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (8 : K) ≠ 0)) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (8 : K) ≠ 0)) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (8 : K) ≠ 0)) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (by norm_num : (-1 : K) ≠ 0), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero ((by norm_num : (-19 : K) ≠ 0)) ((by norm_num : (3 : K) ≠ 0))), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero ((by norm_num : (8 : K) ≠ 0)) hc2) (hc1)), by b1_om, by b1_om, by b1_eq⟩,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp⟩⟩

set_option linter.unusedVariables false in
set_option maxHeartbeats 1200000 in
private theorem c3b_eq_L2_cond {K : Type u} [Field K] [CharZero K]
    (v₁ v₂ v₃ : ℤ) {c₁ c₂ : K}
    (hc1 : c₁ ≠ 0) (hc2 : c₂ ≠ 0)
    (hv1 : v₁ = -v₂ - 2)
    (hv2 : v₂ ≤ -2)
    (hv3 : v₃ = 0)
    (hv_nz1 : ((v₂ : K) + (1 : K)) ≠ 0) :
    B1StepStgCond ⟨.XE (.TL), .XR, .XE (.TL), .XL, .XL, .XE (.TR), .XL, .XE (.TR), .XL, .XL, .XL, .XR, .XR, .XE (.TE 1), .XL, .XE (.TE 1)⟩ (-v₂ - 2) (v₂) (0) c₁ c₂
      ⟨0, (v₁ + v₂ + 2), (-2 * v₂ - 1), (v₁ - v₂)⟩ ⟨0, (v₁ + v₂ + 2), (-2 * v₂ - 1), (v₁ - v₂)⟩ ⟨(v₂ + 1), (v₂ + 1), 1, 0⟩
      ⟨⟨3, 0, [(-(1 : K))]⟩, ⟨3, -1, [((c₂) / ((24 : K))), (((-(2 : K) * (v₂ : K) * c₁ * c₂ + c₁ * c₂)) / ((9 : K))), ((((56 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₂ + (40 : K) * (v₂ : K) * c₁ * c₁ * c₂ - (16 : K) * c₁ * c₁ * c₂)) / ((27 : K)))]⟩, ⟨3, 1, [(((-(8 : K) * c₁)) / (c₂ * c₂))]⟩, ⟨3, 0, [((c₁) / ((3 : K) * c₂)), (((-(16 : K) * (v₂ : K) * c₁ * c₁ - (16 : K) * c₁ * c₁)) / ((9 : K) * c₂)), ((((448 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ + (704 : K) * (v₂ : K) * c₁ * c₁ * c₁ + (256 : K) * c₁ * c₁ * c₁)) / ((27 : K) * c₂))]⟩⟩
      ⟨⟨3, 0, [(-(1 : K))]⟩, ⟨3, -1, [((c₂) / ((432 : K))), ((((85 : K) * (v₂ : K) * c₁ * c₂ + (517 : K) * c₁ * c₂)) / ((6912 : K))), ((((67121 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₂ + (224138 : K) * (v₂ : K) * c₁ * c₁ * c₂ + (157017 : K) * c₁ * c₁ * c₂)) / ((110592 : K)))]⟩, ⟨3, 1, [(((-(54 : K) * c₁)) / (c₂ * c₂))]⟩, ⟨3, 0, [((c₁) / ((8 : K) * c₂)), ((((85 : K) * (v₂ : K) * c₁ * c₁ + (85 : K) * c₁ * c₁)) / ((128 : K) * c₂)), ((((67121 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ + (187418 : K) * (v₂ : K) * c₁ * c₁ * c₁ + (120297 : K) * c₁ * c₁ * c₁)) / ((2048 : K) * c₂))]⟩⟩
      ⟨⟨3, 0, [(-(2 : K))]⟩, ⟨3, 1, [(-(3 : K) * c₁)]⟩, ⟨4, 0, [(((2 : K)) / (c₂))]⟩, ⟨4, 1, [((((3 : K) * c₁)) / (c₂))]⟩⟩
      ⟨0, (v₁ + 1), (-v₂), (v₁ - v₂)⟩ ⟨0, (v₁ + v₂ + 2), (-2 * v₂ - 1), (v₁ - v₂)⟩ ⟨(v₂ + 1), (v₂ + 1), 1, 0⟩
      ⟨⟨3, 0, [(((-c₁)) / ((3 : K) * c₂)), ((((16 : K) * (v₂ : K) * c₁ * c₁ + (16 : K) * c₁ * c₁)) / ((9 : K) * c₂)), (((-(448 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ - (704 : K) * (v₂ : K) * c₁ * c₁ * c₁ - (256 : K) * c₁ * c₁ * c₁)) / ((27 : K) * c₂))]⟩,
       ⟨3, 0, [(((-c₁)) / ((8 : K) * c₂)), (((-(85 : K) * (v₂ : K) * c₁ * c₁ - (85 : K) * c₁ * c₁)) / ((128 : K) * c₂)), (((-(67121 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ - (187418 : K) * (v₂ : K) * c₁ * c₁ * c₁ - (120297 : K) * c₁ * c₁ * c₁)) / ((2048 : K) * c₂))]⟩,
       ⟨3, 1, [(((-(6 : K) * c₁)) / (c₂))]⟩,
       ⟨3, 0, [(1 : K)]⟩,
       ⟨3, 1, [((((16 : K) * c₁)) / (c₂ * c₂)), (((-(162 : K) * c₁ * c₁)) / (c₂ * c₂))]⟩,
       ⟨3, 2, [((((162 : K) * c₁ * c₁)) / (c₂ * c₂ * c₂))]⟩,
       ⟨3, 0, [((((2 : K) * c₁)) / ((3 : K) * c₂ * c₂)), (((-(128 : K) * (v₂ : K) * c₁ * c₁ - (371 : K) * c₁ * c₁)) / ((36 : K) * c₂ * c₂)), ((((896 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ + (2380 : K) * (v₂ : K) * c₁ * c₁ * c₁ + (26 : K) * c₁ * c₁ * c₁)) / ((27 : K) * c₂ * c₂))]⟩,
       ⟨3, 1, [((((3 : K) * c₁ * c₁)) / ((8 : K) * c₂ * c₂)), ((((255 : K) * (v₂ : K) * c₁ * c₁ * c₁ + (255 : K) * c₁ * c₁ * c₁)) / ((128 : K) * c₂ * c₂)), ((((201363 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (562254 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (360891 : K) * c₁ * c₁ * c₁ * c₁)) / ((2048 : K) * c₂ * c₂))]⟩,
       ⟨3, 0, [(((-(2 : K) * c₁)) / ((3 : K) * c₂)), ((((32 : K) * (v₂ : K) * c₁ * c₁ + (32 : K) * c₁ * c₁)) / ((9 : K) * c₂)), (((-(896 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ - (1408 : K) * (v₂ : K) * c₁ * c₁ * c₁ - (512 : K) * c₁ * c₁ * c₁)) / ((27 : K) * c₂))]⟩,
       ⟨3, 1, [(((-c₁ * c₁ * c₁)) / ((4 : K) * c₂ * c₂ * c₂)), ((((v₂ : K) * c₁ * c₁ * c₁ * c₁ + c₁ * c₁ * c₁ * c₁)) / ((192 : K) * c₂ * c₂ * c₂)), (((-(653497 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (1736426 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (1082929 : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / ((9216 : K) * c₂ * c₂ * c₂))]⟩,
       ⟨3, 0, [(((-c₁ * c₁)) / ((64 : K) * c₂)), ((((v₂ : K) * c₁ * c₁ * c₁ - (383 : K) * c₁ * c₁ * c₁)) / ((3072 : K) * c₂)), (((-(653497 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (1736042 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (1082545 : K) * c₁ * c₁ * c₁ * c₁)) / ((147456 : K) * c₂))]⟩,
       ⟨3, 1, [(((-(3 : K) * c₁ * c₁)) / ((8 : K) * c₂)), (((-(255 : K) * (v₂ : K) * c₁ * c₁ * c₁ - (255 : K) * c₁ * c₁ * c₁)) / ((128 : K) * c₂)), (((-(201363 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (562254 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (360891 : K) * c₁ * c₁ * c₁ * c₁)) / ((2048 : K) * c₂))]⟩,
       ⟨3, -1, [((c₁) / ((648 : K))), (((-(v₂ : K) * c₁ * c₁ + (1781 : K) * c₁ * c₁)) / ((31104 : K))), ((((653497 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ + (1734644 : K) * (v₂ : K) * c₁ * c₁ * c₁ + (1267771 : K) * c₁ * c₁ * c₁)) / ((1492992 : K)))]⟩,
       ⟨3, 1, [(((-c₁ * c₁ * c₁)) / ((4 : K) * c₂ * c₂ * c₂)), ((((v₂ : K) * c₁ * c₁ * c₁ * c₁ + c₁ * c₁ * c₁ * c₁)) / ((192 : K) * c₂ * c₂ * c₂)), (((-(653497 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (1736426 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (1082929 : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / ((9216 : K) * c₂ * c₂ * c₂))]⟩,
       ⟨3, -1, [(((-c₂)) / ((24 : K))), ((((2 : K) * (v₂ : K) * c₁ * c₂ - c₁ * c₂)) / ((9 : K))), (((-(56 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₂ - (40 : K) * (v₂ : K) * c₁ * c₁ * c₂ + (16 : K) * c₁ * c₁ * c₂)) / ((27 : K)))]⟩,
       ⟨3, 0, [(((-(2 : K) * c₁)) / ((3 : K) * c₂)), ((((32 : K) * (v₂ : K) * c₁ * c₁ + (32 : K) * c₁ * c₁)) / ((9 : K) * c₂)), (((-(896 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ - (1408 : K) * (v₂ : K) * c₁ * c₁ * c₁ - (512 : K) * c₁ * c₁ * c₁)) / ((27 : K) * c₂))]⟩,
       ⟨3, -2, [(((c₂ * c₂ * c₂)) / ((162 : K) * c₁ * c₁)), ((((11 : K) * c₂ * c₂ * c₂)) / ((48 : K) * c₁)), (((c₂ * c₂ * c₂)) / ((2 : K)))]⟩,
       ⟨3, 1, [((((9 : K) * c₁)) / ((16 : K))), ((((1533 : K) * (v₂ : K) * c₁ * c₁ + (1533 : K) * c₁ * c₁)) / ((256 : K))), ((((620217 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ + (1768170 : K) * (v₂ : K) * c₁ * c₁ * c₁ + (1147953 : K) * c₁ * c₁ * c₁)) / ((4096 : K)))]⟩,
       ⟨3, 0, [(1 : K), (((-(17 : K) * c₁)) / ((8 : K))), (-(81 : K) * c₁ * c₁)]⟩,
       ⟨3, 0, [(1 : K), ((((297 : K) * c₁)) / ((8 : K))), ((81 : K) * c₁ * c₁)]⟩,
       ⟨3, 0, [(1 : K), (((-(81 : K) * c₁)) / ((8 : K))), (-(81 : K) * c₁ * c₁)]⟩,
       ⟨2, 0, [c₁, ((((17 : K) * (v₂ : K) * c₁ * c₁ + (34 : K) * c₁ * c₁)) / ((8 : K)))]⟩,
       ⟨2, 0, [c₂, (((-(17 : K) * (v₂ : K) * c₁ * c₂)) / ((8 : K)))]⟩,
       ⟨3, 0, [(1 : K)]⟩,
       ⟨1, 0, [c₁]⟩,
       ⟨1, 0, [c₂]⟩,
       ⟨3, 0, [(1 : K)]⟩,
       ⟨1, 0, [c₁]⟩,
       ⟨3, 0, [c₂, (((-(81 : K) * (v₂ : K) * c₁ * c₂)) / ((8 : K))), ((((6561 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₂ - (16929 : K) * (v₂ : K) * c₁ * c₁ * c₂)) / ((128 : K)))]⟩,
       ⟨3, 0, [(1 : K)]⟩,
       ⟨2, 1, [((((16 : K) * c₁ * c₁)) / (c₂ * c₂)), ((((34 : K) * (v₂ : K) * c₁ * c₁ * c₁ - (94 : K) * c₁ * c₁ * c₁)) / (c₂ * c₂))]⟩,
       ⟨3, 0, [(1 : K), ((((16 : K) * c₁)) / (c₂)), (((-(34 : K) * (v₂ : K) * c₁ * c₁ - (162 : K) * c₁ * c₁)) / (c₂))]⟩,
       ⟨3, 0, [((((2 : K) * c₁)) / ((3 : K) * c₂)), (((-(32 : K) * (v₂ : K) * c₁ * c₁ * c₂ - (32 : K) * c₁ * c₁ * c₂ + (96 : K) * c₁ * c₁)) / ((9 : K) * c₂ * c₂)), ((((896 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂ + (1408 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂ - (2148 : K) * (v₂ : K) * c₁ * c₁ * c₁ + (512 : K) * c₁ * c₁ * c₁ * c₂ - (4452 : K) * c₁ * c₁ * c₁)) / ((27 : K) * c₂ * c₂))]⟩,
       ⟨1, 2, [((((162 : K) * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂))]⟩,
       ⟨3, 0, [(1 : K)]⟩,
       ⟨3, 1, [((((3 : K) * c₁ * c₁)) / ((8 : K) * c₂ * c₂)), ((((255 : K) * (v₂ : K) * c₁ * c₁ * c₁ + (255 : K) * c₁ * c₁ * c₁)) / ((128 : K) * c₂ * c₂)), ((((201363 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (562254 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (360891 : K) * c₁ * c₁ * c₁ * c₁)) / ((2048 : K) * c₂ * c₂))]⟩,
       ⟨3, 1, [(((c₁ * c₁ * c₁)) / ((4 : K) * c₂ * c₂ * c₂)), (((-(487 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (487 : K) * c₁ * c₁ * c₁ * c₁)) / ((192 : K) * c₂ * c₂ * c₂)), ((((772081 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (1668872 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (896791 : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / ((9216 : K) * c₂ * c₂ * c₂))]⟩,
       ⟨1, 1, [((((3 : K) * c₁ * c₁)) / ((8 : K) * c₂ * c₂))]⟩,
       ⟨3, 1, [(((-c₁ * c₁ * c₁)) / ((4 : K) * c₂ * c₂ * c₂)), ((((487 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (487 : K) * c₁ * c₁ * c₁ * c₁)) / ((192 : K) * c₂ * c₂ * c₂)), (((-(772081 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (1668872 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (896791 : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / ((9216 : K) * c₂ * c₂ * c₂))]⟩,
       ⟨2, 2, [((((4 : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂ * c₂ * c₂)), (((-(385 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (769 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / ((12 : K) * c₂ * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 2, [((((4 : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨2, 2, [(((-(8 : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / ((3 : K) * c₂ * c₂ * c₂ * c₂ * c₂)), ((((845 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (1229 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / ((18 : K) * c₂ * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨3, 1, [(((-c₁ * c₁ * c₁)) / ((4 : K) * c₂ * c₂ * c₂)), ((((v₂ : K) * c₁ * c₁ * c₁ * c₁ + c₁ * c₁ * c₁ * c₁)) / ((192 : K) * c₂ * c₂ * c₂)), (((-(653497 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (1736426 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (1082929 : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / ((9216 : K) * c₂ * c₂ * c₂))]⟩,
       ⟨2, 2, [((((4 : K) * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂ * c₂)), (((-(103 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (487 : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / ((12 : K) * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 0, [(-(1 : K))]⟩,
       ⟨2, 0, [(((2 : K)) / ((3 : K))), (((-(115 : K) * (v₂ : K) * c₁ - (115 : K) * c₁)) / ((18 : K)))]⟩,
       ⟨2, 0, [(((-c₂)) / (c₁)), (((-(47 : K) * (v₂ : K) * c₂ - (47 : K) * c₂)) / ((8 : K)))]⟩,
       ⟨1, 0, [(-(1 : K))]⟩,
       ⟨1, 0, [(((3 : K)) / ((2 : K)))]⟩,
       ⟨1, 0, [(((-c₁)) / (c₂))]⟩,
       ⟨⟨1, 0, [(-(1 : K))]⟩, ⟨1, -1, [(((-c₂)) / ((16 : K)))]⟩, ⟨1, 1, [(((-(16 : K) * c₁)) / (c₂ * c₂))]⟩, ⟨1, 0, [(((-c₁)) / (c₂))]⟩⟩,
       ⟨⟨1, 0, [(-(1 : K))]⟩, ⟨1, -2, [(((c₂ * c₂)) / ((162 : K) * c₁))]⟩, ⟨1, 2, [((((162 : K) * c₁ * c₁)) / (c₂ * c₂ * c₂))]⟩, ⟨1, 0, [(((-c₁)) / (c₂))]⟩⟩,
       ⟨⟨2, 0, [(((2 : K)) / ((3 : K))), (((-(115 : K) * (v₂ : K) * c₁ - (115 : K) * c₁)) / ((18 : K)))]⟩, ⟨2, 1, [((((3 : K) * c₁)) / ((8 : K))), ((((51 : K) * (v₂ : K) * c₁ * c₁ + (51 : K) * c₁ * c₁)) / ((128 : K)))]⟩, ⟨2, 0, [(((-(2 : K))) / ((3 : K) * c₂)), (((-(13 : K) * (v₂ : K) * c₁ + (230 : K) * c₁)) / ((36 : K) * c₂))]⟩, ⟨2, 1, [(((-(3 : K) * c₁)) / ((8 : K) * c₂)), (((-(537 : K) * (v₂ : K) * c₁ * c₁ - (537 : K) * c₁ * c₁)) / ((128 : K) * c₂))]⟩⟩⟩ := by
  dsimp (config := { zeta := true, beta := true, iota := true, proj := true }) only [B1StepStgCond]
  try generalize h__d1 : ((v₂ : K) + (1 : K)) = d__1 at *
  refine ⟨⟨by omega, by omega, by omega, by omega, by omega, by omega,
      by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
      by omega, by omega, by omega, by omega⟩,
     ⟨by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero ((by norm_num : (16 : K) ≠ 0)) hc1) (mul_ne_zero (hc2) hc2))⟩, by b1_jp,
      (by b1_om), by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero ((by norm_num : (2 : K) ≠ 0)) hc1) (mul_ne_zero (mul_ne_zero ((by norm_num : (3 : K) ≠ 0)) hc2) hc2))⟩, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero (hc1) ((by norm_num : (648 : K) ≠ 0)))⟩, by b1_jp,
      (by b1_om), by b1_jp⟩,
     ⟨⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-1 : K) ≠ 0)) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (4 : K) ≠ 0)) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-1 : K) ≠ 0)) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (4 : K) ≠ 0)) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-1 : K) ≠ 0)) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (4 : K) ≠ 0)) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero ((by norm_num : (-2 : K) ≠ 0)) hc1) (mul_ne_zero ((by norm_num : (3 : K) ≠ 0)) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero ((by norm_num : (-2 : K) ≠ 0)) hc1) (mul_ne_zero ((by norm_num : (3 : K) ≠ 0)) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      by b1_jp,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (3 : K) ≠ 0)) hc1) hc1) (mul_ne_zero (mul_ne_zero ((by norm_num : (8 : K) ≠ 0)) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩⟩,
     ⟨by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev⟩,
     ⟨by b1_jp, ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (by norm_num : (1 : K) ≠ 0)⟩, by b1_jp, by b1_jp,
      by b1_jp, (by b1_om), by b1_jp,
      by b1_jp, by b1_jp, (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_zto, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-8 : K) ≠ 0)) hc1) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (3 : K) ≠ 0)) hc2) hc2) hc2) hc2) hc2))⟩, by b1_jp,
      (by b1_om), by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_zto, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (4 : K) ≠ 0)) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2) hc2))⟩, by b1_jp⟩,
     ⟨⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-4 : K) ≠ 0)) hc1) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-4 : K) ≠ 0)) hc1) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-4 : K) ≠ 0)) hc1) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (by norm_num : (-1 : K) ≠ 0), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero ((by norm_num : (2 : K) ≠ 0)) ((by norm_num : (3 : K) ≠ 0))), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero ((by norm_num : (-1 : K) ≠ 0)) hc2) (hc1)), by b1_om, by b1_om, by b1_eq⟩,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp⟩⟩

set_option linter.unusedVariables false in
set_option maxHeartbeats 1200000 in
private theorem c3b_eq_L3_cond {K : Type u} [Field K] [CharZero K]
    (v₁ v₂ v₃ : ℤ) {c₁ c₂ : K}
    (hc1 : c₁ ≠ 0) (hc2 : c₂ ≠ 0)
    (hv1 : v₁ = -v₂ - 2)
    (hv2 : v₂ ≤ -2)
    (hv3 : v₃ = 0)
    (hv_nz1 : ((v₂ : K) + (1 : K)) ≠ 0) :
    B1StepStgCond ⟨.XE (.TL), .XR, .XE (.TL), .XL, .XL, .XE (.TR), .XL, .XL, .XR, .XL, .XL, .XR, .XE (.TE 1), .XR, .XL, .XR⟩ (-v₂ - 2) (v₂) (0) c₁ c₂
      ⟨(-v₁ - 1), (-v₁ - 1), (-v₁ - v₂ - 1), (-v₁ - v₂ - 2)⟩ ⟨0, (-v₁ - 1), (-v₂), (-v₁ - v₂ - 2)⟩ ⟨(v₂ + 1), (v₂ + 1), 1, 0⟩
      ⟨⟨2, 1, [(-(3 : K)), ((8 : K) * (v₂ : K) * c₁ + (8 : K) * c₁)]⟩, ⟨2, 2, [(-(6 : K) * c₁), ((16 : K) * (v₂ : K) * c₁ * c₁ + (16 : K) * c₁ * c₁)]⟩, ⟨2, 1, [(((3 : K)) / (c₂)), ((((16 : K) * (v₂ : K) * c₁ - (8 : K) * c₁)) / (c₂))]⟩, ⟨2, 2, [((((6 : K) * c₁)) / (c₂)), ((((32 : K) * (v₂ : K) * c₁ * c₁ + (32 : K) * c₁ * c₁)) / (c₂))]⟩⟩
      ⟨⟨2, 0, [(((-(19 : K))) / ((3 : K))), ((((1423 : K) * (v₂ : K) * c₁ + (1423 : K) * c₁)) / ((9 : K)))]⟩, ⟨2, 2, [(((-(57 : K) * c₁)) / ((2 : K))), ((((1575 : K) * (v₂ : K) * c₁ * c₁ + (1575 : K) * c₁ * c₁)) / ((2 : K)))]⟩, ⟨2, 0, [(((16 : K)) / ((3 : K) * c₂)), (((-(127 : K) * (v₂ : K) * c₁ - (1423 : K) * c₁)) / ((9 : K) * c₂))]⟩, ⟨2, 2, [((((24 : K) * c₁)) / (c₂)), (((-(255 : K) * (v₂ : K) * c₁ * c₁ - (255 : K) * c₁ * c₁)) / ((2 : K) * c₂))]⟩⟩
      ⟨⟨2, 0, [(((2 : K)) / ((3 : K))), (((-(115 : K) * (v₂ : K) * c₁ - (115 : K) * c₁)) / ((18 : K)))]⟩, ⟨2, 1, [((((3 : K) * c₁)) / ((8 : K))), ((((51 : K) * (v₂ : K) * c₁ * c₁ + (51 : K) * c₁ * c₁)) / ((128 : K)))]⟩, ⟨2, 0, [(((-(2 : K))) / ((3 : K) * c₂)), (((-(13 : K) * (v₂ : K) * c₁ + (230 : K) * c₁)) / ((36 : K) * c₂))]⟩, ⟨2, 1, [(((-(3 : K) * c₁)) / ((8 : K) * c₂)), (((-(537 : K) * (v₂ : K) * c₁ * c₁ - (537 : K) * c₁ * c₁)) / ((128 : K) * c₂))]⟩⟩
      ⟨0, (v₁ - v₂), 1, (v₁ - v₂)⟩ ⟨(-v₁ - 1), (v₁ + 1), (-v₁ - v₂ - 1), (v₁ - v₂)⟩ ⟨(-2 * v₁ + v₂ - 1), (-2 * v₁ + v₂ - 1), (-2 * v₁ - 1), (-2 * v₁ - 2)⟩
      ⟨⟨2, 3, [(((-(18 : K) * c₁)) / (c₂)), (((-(48 : K) * (v₂ : K) * c₁ * c₁ - (48 : K) * c₁ * c₁)) / (c₂))]⟩,
       ⟨2, 2, [(((-(152 : K) * c₁)) / (c₂)), ((((27613 : K) * (v₂ : K) * c₁ * c₁ + (27613 : K) * c₁ * c₁)) / ((6 : K) * c₂))]⟩,
       ⟨2, 1, [(((-c₁)) / ((4 : K) * c₂)), (((-(77 : K) * (v₂ : K) * c₁ * c₁ - (77 : K) * c₁ * c₁)) / ((192 : K) * c₂))]⟩,
       ⟨2, 1, [(19 : K), (-(525 : K) * (v₂ : K) * c₁ - (525 : K) * c₁)]⟩,
       ⟨2, 1, [(((2 : K)) / (c₂)), (((-(17 : K) * (v₂ : K) * c₁ - (61 : K) * c₁)) / ((2 : K) * c₂))]⟩,
       ⟨2, 2, [((((6 : K) * c₁)) / (c₂ * c₂)), ((((141 : K) * (v₂ : K) * c₁ * c₁ - (507 : K) * c₁ * c₁)) / ((4 : K) * c₂ * c₂))]⟩,
       ⟨2, 2, [(((-(4 : K) * c₁)) / (c₂ * c₂)), (((-(47 : K) * (v₂ : K) * c₁ * c₁ + (58 : K) * c₁ * c₁)) / ((2 : K) * c₂ * c₂))]⟩,
       ⟨2, 3, [(((-(9 : K) * c₁ * c₁)) / (c₂ * c₂)), (((-(423 : K) * (v₂ : K) * c₁ * c₁ * c₁ - (423 : K) * c₁ * c₁ * c₁)) / ((8 : K) * c₂ * c₂))]⟩,
       ⟨2, 3, [((((76 : K) * c₁)) / (c₂)), (((-(2423 : K) * (v₂ : K) * c₁ * c₁ - (2423 : K) * c₁ * c₁)) / (c₂))]⟩,
       ⟨2, 5, [(((-(36 : K) * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂)), (((-(117 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (117 : K) * c₁ * c₁ * c₁ * c₁)) / ((2 : K) * c₂ * c₂ * c₂))]⟩,
       ⟨2, 5, [(((-(342 : K) * c₁ * c₁ * c₁)) / (c₂ * c₂)), ((((29763 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (29763 : K) * c₁ * c₁ * c₁ * c₁)) / ((4 : K) * c₂ * c₂))]⟩,
       ⟨2, 4, [((((171 : K) * c₁ * c₁)) / (c₂)), (((-(21807 : K) * (v₂ : K) * c₁ * c₁ * c₁ - (21807 : K) * c₁ * c₁ * c₁)) / ((4 : K) * c₂))]⟩,
       ⟨2, 4, [((((114 : K) * c₁ * c₁)) / (c₂)), (((-(7269 : K) * (v₂ : K) * c₁ * c₁ * c₁ - (6585 : K) * c₁ * c₁ * c₁)) / ((2 : K) * c₂))]⟩,
       ⟨2, 6, [(((-(684 : K) * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂)), ((((35577 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (35577 : K) * c₁ * c₁ * c₁ * c₁)) / ((2 : K) * c₂ * c₂ * c₂))]⟩,
       ⟨2, 2, [((38 : K) * c₁), (-(1050 : K) * (v₂ : K) * c₁ * c₁ - (1050 : K) * c₁ * c₁)]⟩,
       ⟨2, 2, [((((4 : K) * c₁)) / (c₂)), (((-(17 : K) * (v₂ : K) * c₁ * c₁ - (17 : K) * c₁ * c₁)) / (c₂))]⟩,
       ⟨2, -2, [(((c₂ * c₂)) / ((6 : K) * c₁)), (((-(47 : K) * (v₂ : K) * c₂ * c₂ - (23 : K) * c₂ * c₂)) / ((48 : K)))]⟩,
       ⟨2, 1, [((((9 : K) * c₁)) / ((4 : K)))]⟩,
       ⟨2, 0, [(1 : K), (-(11 : K) * c₁)]⟩,
       ⟨2, 0, [(1 : K), (-(24 : K) * c₁)]⟩,
       ⟨2, 0, [(1 : K), (((-(105 : K) * c₁)) / ((8 : K)))]⟩,
       ⟨2, 0, [c₁, ((11 : K) * (v₂ : K) * c₁ * c₁ + (22 : K) * c₁ * c₁)]⟩,
       ⟨2, 0, [c₂, (-(11 : K) * (v₂ : K) * c₁ * c₂)]⟩,
       ⟨1, 0, [(1 : K)]⟩,
       ⟨2, 0, [c₁, ((24 : K) * (v₂ : K) * c₁ * c₁ + (48 : K) * c₁ * c₁)]⟩,
       ⟨2, 0, [c₂, (-(24 : K) * (v₂ : K) * c₁ * c₂)]⟩,
       ⟨1, 0, [(1 : K)]⟩,
       ⟨1, 0, [c₁]⟩,
       ⟨2, 0, [c₂, (((-(105 : K) * (v₂ : K) * c₁ * c₂)) / ((8 : K)))]⟩,
       ⟨2, 0, [(1 : K)]⟩,
       ⟨2, 1, [((((2 : K) * c₁)) / (c₂)), ((((27 : K) * (v₂ : K) * c₁ * c₁ + (27 : K) * c₁ * c₁)) / ((2 : K) * c₂))]⟩,
       ⟨2, 1, [(2 : K), (((-(61 : K) * (v₂ : K) * c₁ - (61 : K) * c₁)) / ((2 : K)))]⟩,
       ⟨2, 3, [(((-(8 : K) * c₁)) / (c₂)), ((((156 : K) * (v₂ : K) * c₁ * c₁ + (156 : K) * c₁ * c₁)) / (c₂))]⟩,
       ⟨2, 2, [((((6 : K) * c₁ * c₁)) / (c₂ * c₂)), ((((717 : K) * (v₂ : K) * c₁ * c₁ * c₁ + (645 : K) * c₁ * c₁ * c₁)) / ((4 : K) * c₂ * c₂))]⟩,
       ⟨2, 2, [((((6 : K) * c₁)) / (c₂)), (((-(435 : K) * (v₂ : K) * c₁ * c₁ - (507 : K) * c₁ * c₁)) / ((4 : K) * c₂))]⟩,
       ⟨2, 3, [(((-(9 : K) * c₁ * c₁)) / (c₂ * c₂)), (((-(423 : K) * (v₂ : K) * c₁ * c₁ * c₁ - (423 : K) * c₁ * c₁ * c₁)) / ((8 : K) * c₂ * c₂))]⟩,
       ⟨2, 5, [((((36 : K) * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂)), (((-(99 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (99 : K) * c₁ * c₁ * c₁ * c₁)) / ((2 : K) * c₂ * c₂ * c₂))]⟩,
       ⟨1, 3, [(((-(9 : K) * c₁ * c₁)) / (c₂ * c₂))]⟩,
       ⟨2, 7, [(((-(216 : K) * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂ * c₂)), ((((4212 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (4860 : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 6, [((((72 : K) * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 9, [(((-(12528 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (12528 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 8, [((((288 : K) * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 7, [(((-(216 : K) * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 6, [((((72 : K) * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂))]⟩,
       ⟨1, 3, [((((174 : K) * (v₂ : K) * c₁ * c₁ + (174 : K) * c₁ * c₁)) / (c₂))]⟩,
       ⟨1, 2, [(-(4 : K))]⟩,
       ⟨1, 0, [(((-c₂)) / (c₁))]⟩,
       ⟨1, -3, [((c₂) / ((174 : K) * ((v₂ : K) + (1 : K)) * c₁ * c₁))]⟩,
       ⟨1, -2, [(((-(1 : K))) / ((4 : K)))]⟩,
       ⟨1, 0, [(((-c₁)) / (c₂))]⟩,
       ⟨⟨1, -2, [((((19 : K) * c₂)) / ((174 : K) * ((v₂ : K) + (1 : K)) * c₁ * c₁))]⟩, ⟨1, 0, [(((-(19 : K) * c₁)) / ((2 : K)))]⟩, ⟨1, -2, [(((1 : K)) / ((87 : K) * ((v₂ : K) + (1 : K)) * c₁ * c₁))]⟩, ⟨1, 0, [(((-c₁)) / (c₂))]⟩⟩,
       ⟨⟨1, 3, [((((174 : K) * (v₂ : K) * c₁ * c₁ + (174 : K) * c₁ * c₁)) / (c₂))]⟩, ⟨1, 1, [(-(29 : K) * (v₂ : K) * c₁ * c₁ - (29 : K) * c₁ * c₁)]⟩, ⟨1, 2, [((((6 : K) * c₁)) / (c₂ * c₂))]⟩, ⟨1, 0, [(((-c₁)) / (c₂))]⟩⟩,
       ⟨⟨1, 2, [(-(4 : K))]⟩, ⟨1, 3, [(-(9 : K) * c₁)]⟩, ⟨1, 2, [(((4 : K)) / (c₂))]⟩, ⟨1, 3, [((((9 : K) * c₁)) / (c₂))]⟩⟩⟩ := by
  dsimp (config := { zeta := true, beta := true, iota := true, proj := true }) only [B1StepStgCond]
  try generalize h__d1 : ((v₂ : K) + (1 : K)) = d__1 at *
  refine ⟨⟨by omega, by omega, by omega, by omega, by omega, by omega,
      by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
      by omega, by omega, by omega, by omega⟩,
     ⟨by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero ((by norm_num : (2 : K) ≠ 0)) (hc2))⟩, by b1_jp,
      (by b1_om), by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero ((by norm_num : (-4 : K) ≠ 0)) hc1) (mul_ne_zero (hc2) hc2))⟩, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (114 : K) ≠ 0)) hc1) hc1) (hc2))⟩, by b1_jp,
      (by b1_om), by b1_jp⟩,
     ⟨⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-684 : K) ≠ 0)) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-684 : K) ≠ 0)) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-684 : K) ≠ 0)) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero ((by norm_num : (76 : K) ≠ 0)) hc1) (hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero ((by norm_num : (76 : K) ≠ 0)) hc1) (hc2)), by b1_om, by b1_om, by b1_eq⟩,
      by b1_jp,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-9 : K) ≠ 0)) hc1) hc1) (mul_ne_zero (hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩⟩,
     ⟨by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev⟩,
     ⟨by b1_jp, (by b1_om), by b1_jp, by b1_jp,
      by b1_jp, (by b1_om), by b1_jp,
      by b1_jp, by b1_jp, (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_zto, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-12528 : K) ≠ 0)) hv_nz1) hc1) hc1) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2) hc2) hc2))⟩, by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp⟩,
     ⟨⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-72 : K) ≠ 0)) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-72 : K) ≠ 0)) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-72 : K) ≠ 0)) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (174 : K) ≠ 0)) hv_nz1) hc1) hc1) (hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (by norm_num : (-4 : K) ≠ 0), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero ((by norm_num : (-1 : K) ≠ 0)) hc2) (hc1)), by b1_om, by b1_om, by b1_eq⟩,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp⟩⟩

set_option linter.unusedVariables false in
set_option maxHeartbeats 1200000 in
private theorem c3b_eq_R0_cond {K : Type u} [Field K] [CharZero K]
    (v₁ v₂ v₃ : ℤ) {c₁ c₂ : K}
    (hc1 : c₁ ≠ 0) (hc2 : c₂ ≠ 0)
    (hv1 : v₁ = -v₂ - 2)
    (hv2 : v₂ ≤ -2)
    (hv3 : v₃ = 0)
    (hv_nz1 : ((v₂ : K) + (1 : K)) ≠ 0) :
    B1StepStgCond ⟨.XE (.TL), .XR, .XE (.TL), .XL, .XL, .XE (.TR), .XL, .XL, .XE (.TL), .XL, .XL, .XR, .XE (.TR), .XR, .XL, .XR⟩ (-v₂ - 2) (v₂) (0) c₁ c₂
      ⟨0, 0, (-v₂), (-v₂ - 1)⟩ ⟨0, 0, (-v₂), (-v₂ - 1)⟩ ⟨(v₂ + 1), (v₂ + 1), 1, 0⟩
      ⟨⟨3, 0, [(-(2 : K))]⟩, ⟨3, 1, [(-(4 : K) * c₁)]⟩, ⟨4, 0, [(((1 : K)) / (c₂))]⟩, ⟨4, 1, [((((2 : K) * c₁)) / (c₂))]⟩⟩
      ⟨⟨3, 0, [(-(2 : K))]⟩, ⟨3, 1, [(-(6 : K) * c₁)]⟩, ⟨4, 0, [(((1 : K)) / (c₂))]⟩, ⟨4, 1, [((((3 : K) * c₁)) / (c₂))]⟩⟩
      ⟨⟨3, 0, [(-(2 : K))]⟩, ⟨3, 1, [(-(3 : K) * c₁)]⟩, ⟨4, 0, [(((2 : K)) / (c₂))]⟩, ⟨4, 1, [((((3 : K) * c₁)) / (c₂))]⟩⟩
      ⟨0, (v₁ - v₂), 1, (v₁ - v₂)⟩ ⟨0, (v₁ + 1), (-v₂), (v₁ - v₂)⟩ ⟨(-v₁ + v₂), (-v₁ + v₂), (-v₁), (-v₁ - 1)⟩
      ⟨⟨2, 1, [(((-(4 : K) * c₁)) / (c₂))]⟩,
       ⟨2, 1, [(((-(6 : K) * c₁)) / (c₂))]⟩,
       ⟨2, 1, [(((-(6 : K) * c₁)) / (c₂))]⟩,
       ⟨2, 0, [(4 : K)]⟩,
       ⟨2, 0, [(((-(2 : K))) / (c₂)), ((((6 : K) * c₁)) / (c₂))]⟩,
       ⟨2, 1, [(((-(6 : K) * c₁)) / (c₂ * c₂))]⟩,
       ⟨2, 1, [((((4 : K) * c₁)) / (c₂ * c₂)), (((-(12 : K) * c₁ * c₁)) / (c₂ * c₂))]⟩,
       ⟨2, 2, [((((9 : K) * c₁ * c₁)) / (c₂ * c₂))]⟩,
       ⟨2, 1, [(((-(16 : K) * c₁)) / (c₂))]⟩,
       ⟨2, 3, [(((-(36 : K) * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂))]⟩,
       ⟨2, 3, [((((72 : K) * c₁ * c₁ * c₁)) / (c₂ * c₂))]⟩,
       ⟨2, 2, [(((-(36 : K) * c₁ * c₁)) / (c₂))]⟩,
       ⟨2, 2, [(((-(24 : K) * c₁ * c₁)) / (c₂)), (((-(72 : K) * c₁ * c₁ * c₁)) / (c₂))]⟩,
       ⟨2, 3, [(((-(144 : K) * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂))]⟩,
       ⟨2, 1, [((8 : K) * c₁)]⟩,
       ⟨2, 1, [(((-(4 : K) * c₁)) / (c₂))]⟩,
       ⟨2, -1, [(((-c₂ * c₂)) / ((6 : K) * c₁)), (((-c₂ * c₂)) / ((2 : K)))]⟩,
       ⟨2, 1, [((((9 : K) * c₁)) / ((4 : K)))]⟩,
       ⟨2, 0, [(1 : K), (-(3 : K) * c₁)]⟩,
       ⟨2, 0, [(1 : K), ((3 : K) * c₁)]⟩,
       ⟨2, 0, [(1 : K), (-(3 : K) * c₁)]⟩,
       ⟨2, 0, [c₁, ((3 : K) * (v₂ : K) * c₁ * c₁ + (6 : K) * c₁ * c₁)]⟩,
       ⟨2, 0, [c₂, (-(3 : K) * (v₂ : K) * c₁ * c₂)]⟩,
       ⟨1, 0, [(1 : K)]⟩,
       ⟨1, 0, [c₁]⟩,
       ⟨1, 0, [c₂]⟩,
       ⟨2, 0, [(1 : K)]⟩,
       ⟨1, 0, [c₁]⟩,
       ⟨2, 0, [c₂, (-(3 : K) * (v₂ : K) * c₁ * c₂)]⟩,
       ⟨2, 0, [(1 : K)]⟩,
       ⟨2, 0, [(((-(2 : K) * c₁)) / (c₂)), (((-(6 : K) * (v₂ : K) * c₁ * c₁ - (6 : K) * c₁ * c₁)) / (c₂))]⟩,
       ⟨2, 0, [(-(2 : K)), ((6 : K) * (v₂ : K) * c₁ + (6 : K) * c₁)]⟩,
       ⟨2, 1, [(((-(8 : K) * c₁)) / (c₂)), ((((24 : K) * (v₂ : K) * c₁ * c₁ + (24 : K) * c₁ * c₁)) / (c₂))]⟩,
       ⟨1, 1, [(((-(6 : K) * c₁ * c₁)) / (c₂ * c₂))]⟩,
       ⟨1, 0, [(1 : K)]⟩,
       ⟨2, 2, [((((9 : K) * c₁ * c₁)) / (c₂ * c₂))]⟩,
       ⟨2, 3, [((((36 : K) * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂)), (((-(108 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (108 : K) * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂))]⟩,
       ⟨1, 2, [((((9 : K) * c₁ * c₁)) / (c₂ * c₂))]⟩,
       ⟨1, 3, [(((-(36 : K) * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂))]⟩,
       ⟨2, 3, [(((-(72 : K) * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 3, [(((-(72 : K) * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨2, 4, [((((288 : K) * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂ * c₂)), (((-(1728 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (1728 : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 3, [(((-(36 : K) * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂))]⟩,
       ⟨2, 3, [(((-(72 : K) * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂)), ((((216 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (216 : K) * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂))]⟩,
       ⟨1, 0, [(-(1 : K))]⟩,
       ⟨2, 1, [(4 : K), (-(24 : K) * (v₂ : K) * c₁ - (24 : K) * c₁)]⟩,
       ⟨2, 0, [(((-c₂)) / (c₁)), ((3 : K) * (v₂ : K) * c₂ + (3 : K) * c₂)]⟩,
       ⟨1, 0, [(-(1 : K))]⟩,
       ⟨1, -1, [(((1 : K)) / ((4 : K)))]⟩,
       ⟨1, 0, [(((-c₁)) / (c₂))]⟩,
       ⟨⟨1, 0, [(-(4 : K))]⟩, ⟨1, 0, [((2 : K) * c₁)]⟩, ⟨1, 0, [(((2 : K)) / (c₂))]⟩, ⟨1, 0, [(((-c₁)) / (c₂))]⟩⟩,
       ⟨⟨1, 0, [(-(1 : K))]⟩, ⟨1, -1, [(((-c₂)) / ((6 : K)))]⟩, ⟨1, 1, [(((-(6 : K) * c₁)) / (c₂ * c₂))]⟩, ⟨1, 0, [(((-c₁)) / (c₂))]⟩⟩,
       ⟨⟨2, 1, [(4 : K), (-(24 : K) * (v₂ : K) * c₁ - (24 : K) * c₁)]⟩, ⟨2, 2, [((9 : K) * c₁), (-(54 : K) * (v₂ : K) * c₁ * c₁ - (54 : K) * c₁ * c₁)]⟩, ⟨2, 1, [(((-(4 : K))) / (c₂)), ((((12 : K) * (v₂ : K) * c₁ + (24 : K) * c₁)) / (c₂))]⟩, ⟨2, 2, [(((-(9 : K) * c₁)) / (c₂)), ((((27 : K) * (v₂ : K) * c₁ * c₁ + (27 : K) * c₁ * c₁)) / (c₂))]⟩⟩⟩ := by
  dsimp (config := { zeta := true, beta := true, iota := true, proj := true }) only [B1StepStgCond]
  try generalize h__d1 : ((v₂ : K) + (1 : K)) = d__1 at *
  refine ⟨⟨by omega, by omega, by omega, by omega, by omega, by omega,
      by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
      by omega, by omega, by omega, by omega⟩,
     ⟨by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero ((by norm_num : (-2 : K) ≠ 0)) (hc2))⟩, by b1_jp,
      (by b1_om), by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero ((by norm_num : (4 : K) ≠ 0)) hc1) (mul_ne_zero (hc2) hc2))⟩, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-24 : K) ≠ 0)) hc1) hc1) (hc2))⟩, by b1_jp,
      (by b1_om), by b1_jp⟩,
     ⟨⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-144 : K) ≠ 0)) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-144 : K) ≠ 0)) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-144 : K) ≠ 0)) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero ((by norm_num : (-16 : K) ≠ 0)) hc1) (hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero ((by norm_num : (-16 : K) ≠ 0)) hc1) (hc2)), by b1_om, by b1_om, by b1_eq⟩,
      by b1_jp,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (9 : K) ≠ 0)) hc1) hc1) (mul_ne_zero (hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩⟩,
     ⟨by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev⟩,
     ⟨by b1_jp, (by b1_om), by b1_jp, by b1_jp,
      by b1_jp, ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (by norm_num : (1 : K) ≠ 0)⟩, by b1_jp,
      by b1_jp, by b1_jp, (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-72 : K) ≠ 0)) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2) hc2))⟩, by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp⟩,
     ⟨⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (72 : K) ≠ 0)) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (72 : K) ≠ 0)) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (72 : K) ≠ 0)) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (by norm_num : (-1 : K) ≠ 0), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (by norm_num : (4 : K) ≠ 0), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero ((by norm_num : (-1 : K) ≠ 0)) hc2) (hc1)), by b1_om, by b1_om, by b1_eq⟩,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp⟩⟩

set_option linter.unusedVariables false in
set_option maxHeartbeats 1200000 in
private theorem c3b_eq_R1_cond {K : Type u} [Field K] [CharZero K]
    (v₁ v₂ v₃ : ℤ) {c₁ c₂ : K}
    (hc1 : c₁ ≠ 0) (hc2 : c₂ ≠ 0)
    (hv1 : v₁ = -v₂ - 2)
    (hv2 : v₂ ≤ -2)
    (hv3 : v₃ = 0)
    (hv_nz1 : ((v₂ : K) + (1 : K)) ≠ 0) :
    B1StepStgCond ⟨.XE (.TL), .XR, .XE (.TL), .XL, .XL, .XE (.TR), .XL, .XL, .XR, .XL, .XL, .XR, .XE (.TE 1), .XR, .XL, .XR⟩ (-v₂ - 2) (v₂) (0) c₁ c₂
      ⟨0, 0, (-v₂), (-v₂ - 1)⟩ ⟨0, 0, (-v₂), (-v₂ - 1)⟩ ⟨(-v₁ + v₂), (-v₁ + v₂), (-v₁), (-v₁ - 1)⟩
      ⟨⟨3, 0, [(-(3 : K))]⟩, ⟨3, 1, [(((-(3 : K) * c₁)) / ((2 : K)))]⟩, ⟨4, 0, [(((2 : K)) / (c₂))]⟩, ⟨4, 1, [((c₁) / (c₂))]⟩⟩
      ⟨⟨3, 0, [(-(4 : K))]⟩, ⟨3, 1, [(((-(4 : K) * c₁)) / ((3 : K)))]⟩, ⟨4, 0, [(((3 : K)) / (c₂))]⟩, ⟨4, 1, [((c₁) / (c₂))]⟩⟩
      ⟨⟨2, 1, [(4 : K), (-(24 : K) * (v₂ : K) * c₁ - (24 : K) * c₁)]⟩, ⟨2, 2, [((9 : K) * c₁), (-(54 : K) * (v₂ : K) * c₁ * c₁ - (54 : K) * c₁ * c₁)]⟩, ⟨2, 1, [(((-(4 : K))) / (c₂)), ((((12 : K) * (v₂ : K) * c₁ + (24 : K) * c₁)) / (c₂))]⟩, ⟨2, 2, [(((-(9 : K) * c₁)) / (c₂)), ((((27 : K) * (v₂ : K) * c₁ * c₁ + (27 : K) * c₁ * c₁)) / (c₂))]⟩⟩
      ⟨(v₁ + 1), (2 * v₁ - v₂ + 1), 1, (v₁ - v₂)⟩ ⟨(-v₁ - 1), (v₁ + 1), (-v₁ - v₂ - 1), (v₁ - v₂)⟩ ⟨(-2 * v₁ + v₂ - 1), (-2 * v₁ + v₂ - 1), (-2 * v₁ - 1), (-2 * v₁ - 2)⟩
      ⟨⟨2, 1, [(((-(3 : K) * c₁)) / (c₂))]⟩,
       ⟨2, 1, [(((-(4 : K) * c₁)) / (c₂))]⟩,
       ⟨2, 3, [(((-(36 : K) * c₁)) / (c₂)), ((((324 : K) * (v₂ : K) * c₁ * c₁ + (324 : K) * c₁ * c₁)) / (c₂))]⟩,
       ⟨2, 0, [(12 : K)]⟩,
       ⟨2, 1, [(((8 : K)) / (c₂)), (((-(48 : K) * (v₂ : K) * c₁ - (129 : K) * c₁)) / (c₂))]⟩,
       ⟨2, 2, [((((81 : K) * c₁)) / (c₂ * c₂)), (((-(243 : K) * (v₂ : K) * c₁ * c₁ - (243 : K) * c₁ * c₁)) / (c₂ * c₂))]⟩,
       ⟨2, 2, [(((-(4 : K) * c₁)) / (c₂ * c₂)), ((((24 : K) * (v₂ : K) * c₁ * c₁ + (129 : K) * c₁ * c₁)) / ((2 : K) * c₂ * c₂))]⟩,
       ⟨2, 3, [(((-(9 : K) * c₁ * c₁)) / (c₂ * c₂)), ((((27 : K) * (v₂ : K) * c₁ * c₁ * c₁ + (27 : K) * c₁ * c₁ * c₁)) / (c₂ * c₂))]⟩,
       ⟨2, 2, [((((48 : K) * c₁)) / (c₂)), (((-(288 : K) * (v₂ : K) * c₁ * c₁ - (288 : K) * c₁ * c₁)) / (c₂))]⟩,
       ⟨2, 5, [(((-(36 : K) * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂)), ((((324 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (324 : K) * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂))]⟩,
       ⟨2, 4, [(((-(54 : K) * c₁ * c₁ * c₁)) / (c₂ * c₂)), ((((162 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (162 : K) * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂))]⟩,
       ⟨2, 3, [((((108 : K) * c₁ * c₁)) / (c₂)), (((-(648 : K) * (v₂ : K) * c₁ * c₁ * c₁ - (648 : K) * c₁ * c₁ * c₁)) / (c₂))]⟩,
       ⟨2, 3, [((((16 : K) * c₁ * c₁)) / ((3 : K) * c₂)), (((-(32 : K) * (v₂ : K) * c₁ * c₁ * c₁ + (22 : K) * c₁ * c₁ * c₁)) / (c₂))]⟩,
       ⟨2, 5, [(((-(432 : K) * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂)), ((((3888 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (3888 : K) * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂))]⟩,
       ⟨2, 1, [((6 : K) * c₁)]⟩,
       ⟨2, 2, [((((4 : K) * c₁)) / (c₂)), (((-(24 : K) * (v₂ : K) * c₁ * c₁ - (24 : K) * c₁ * c₁)) / (c₂))]⟩,
       ⟨2, -2, [(((c₂ * c₂)) / ((81 : K) * c₁)), ((((8 : K) * (v₂ : K) * c₂ * c₂ + (35 : K) * c₂ * c₂)) / ((216 : K)))]⟩,
       ⟨2, 1, [((((9 : K) * c₁)) / ((4 : K)))]⟩,
       ⟨2, 0, [(1 : K), (((-(81 : K) * c₁)) / ((8 : K)))]⟩,
       ⟨2, 0, [(1 : K), ((((81 : K) * c₁)) / ((8 : K)))]⟩,
       ⟨2, 0, [(1 : K), (((-(105 : K) * c₁)) / ((8 : K)))]⟩,
       ⟨2, 0, [c₁, ((((81 : K) * (v₂ : K) * c₁ * c₁ + (162 : K) * c₁ * c₁)) / ((8 : K)))]⟩,
       ⟨2, 0, [c₂, (((-(81 : K) * (v₂ : K) * c₁ * c₂)) / ((8 : K)))]⟩,
       ⟨1, 0, [(1 : K)]⟩,
       ⟨2, 0, [c₁, (((-(81 : K) * (v₂ : K) * c₁ * c₁ - (162 : K) * c₁ * c₁)) / ((8 : K)))]⟩,
       ⟨2, 0, [c₂, ((((81 : K) * (v₂ : K) * c₁ * c₂)) / ((8 : K)))]⟩,
       ⟨1, 0, [(1 : K)]⟩,
       ⟨1, 0, [c₁]⟩,
       ⟨2, 0, [c₂, (((-(105 : K) * (v₂ : K) * c₁ * c₂)) / ((8 : K)))]⟩,
       ⟨2, 0, [(1 : K)]⟩,
       ⟨2, 1, [((((8 : K) * c₁)) / (c₂)), ((((33 : K) * (v₂ : K) * c₁ * c₁ + (33 : K) * c₁ * c₁)) / (c₂))]⟩,
       ⟨2, 1, [(8 : K), (-(129 : K) * (v₂ : K) * c₁ - (129 : K) * c₁)]⟩,
       ⟨2, 3, [(((-(32 : K) * c₁)) / (c₂)), ((((708 : K) * (v₂ : K) * c₁ * c₁ + (708 : K) * c₁ * c₁)) / (c₂))]⟩,
       ⟨2, 2, [((((81 : K) * c₁ * c₁)) / (c₂ * c₂)), (((-(8505 : K) * (v₂ : K) * c₁ * c₁ * c₁ - (15066 : K) * c₁ * c₁ * c₁)) / ((8 : K) * c₂ * c₂))]⟩,
       ⟨2, 2, [((((81 : K) * c₁)) / (c₂)), ((((4617 : K) * (v₂ : K) * c₁ * c₁ - (1944 : K) * c₁ * c₁)) / ((8 : K) * c₂))]⟩,
       ⟨2, 3, [(((-(9 : K) * c₁ * c₁)) / (c₂ * c₂)), ((((27 : K) * (v₂ : K) * c₁ * c₁ * c₁ + (27 : K) * c₁ * c₁ * c₁)) / (c₂ * c₂))]⟩,
       ⟨2, 5, [((((36 : K) * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂)), (((-(1377 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (1377 : K) * c₁ * c₁ * c₁ * c₁)) / ((2 : K) * c₂ * c₂ * c₂))]⟩,
       ⟨1, 3, [(((-(9 : K) * c₁ * c₁)) / (c₂ * c₂))]⟩,
       ⟨2, 7, [(((-(2916 : K) * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂ * c₂)), ((((69984 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (129033 : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / ((2 : K) * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 6, [((((288 : K) * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 9, [((((708588 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (708588 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 8, [((((1152 : K) * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 7, [(((-(2916 : K) * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 6, [((((288 : K) * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂))]⟩,
       ⟨1, 3, [(((-(19683 : K) * (v₂ : K) * c₁ * c₁ - (19683 : K) * c₁ * c₁)) / ((8 : K) * c₂))]⟩,
       ⟨1, 2, [(-(4 : K))]⟩,
       ⟨1, 0, [(((-c₂)) / (c₁))]⟩,
       ⟨1, -3, [(((-(8 : K) * c₂)) / ((19683 : K) * ((v₂ : K) + (1 : K)) * c₁ * c₁))]⟩,
       ⟨1, -2, [(((-(1 : K))) / ((4 : K)))]⟩,
       ⟨1, 0, [(((-c₁)) / (c₂))]⟩,
       ⟨⟨1, -3, [(((-(32 : K) * c₂)) / ((6561 : K) * ((v₂ : K) + (1 : K)) * c₁ * c₁))]⟩, ⟨1, -1, [(((-(3 : K) * c₁)) / ((2 : K)))]⟩, ⟨1, -2, [(((-(64 : K))) / ((19683 : K) * ((v₂ : K) + (1 : K)) * c₁ * c₁))]⟩, ⟨1, 0, [(((-c₁)) / (c₂))]⟩⟩,
       ⟨⟨1, 3, [(((-(19683 : K) * (v₂ : K) * c₁ * c₁ - (19683 : K) * c₁ * c₁)) / ((8 : K) * c₂))]⟩, ⟨1, 1, [((((243 : K) * (v₂ : K) * c₁ * c₁ + (243 : K) * c₁ * c₁)) / ((8 : K)))]⟩, ⟨1, 2, [((((81 : K) * c₁)) / (c₂ * c₂))]⟩, ⟨1, 0, [(((-c₁)) / (c₂))]⟩⟩,
       ⟨⟨1, 2, [(-(4 : K))]⟩, ⟨1, 3, [(-(9 : K) * c₁)]⟩, ⟨1, 2, [(((4 : K)) / (c₂))]⟩, ⟨1, 3, [((((9 : K) * c₁)) / (c₂))]⟩⟩⟩ := by
  dsimp (config := { zeta := true, beta := true, iota := true, proj := true }) only [B1StepStgCond]
  try generalize h__d1 : ((v₂ : K) + (1 : K)) = d__1 at *
  refine ⟨⟨by omega, by omega, by omega, by omega, by omega, by omega,
      by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
      by omega, by omega, by omega, by omega⟩,
     ⟨by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero ((by norm_num : (8 : K) ≠ 0)) (hc2))⟩, by b1_jp,
      (by b1_om), by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero ((by norm_num : (-4 : K) ≠ 0)) hc1) (mul_ne_zero (hc2) hc2))⟩, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (16 : K) ≠ 0)) hc1) hc1) (mul_ne_zero ((by norm_num : (3 : K) ≠ 0)) hc2))⟩, by b1_jp,
      (by b1_om), by b1_jp⟩,
     ⟨⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-432 : K) ≠ 0)) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-432 : K) ≠ 0)) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-432 : K) ≠ 0)) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero ((by norm_num : (48 : K) ≠ 0)) hc1) (hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero ((by norm_num : (48 : K) ≠ 0)) hc1) (hc2)), by b1_om, by b1_om, by b1_eq⟩,
      by b1_jp,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-9 : K) ≠ 0)) hc1) hc1) (mul_ne_zero (hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩⟩,
     ⟨by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev⟩,
     ⟨by b1_jp, (by b1_om), by b1_jp, by b1_jp,
      by b1_jp, (by b1_om), by b1_jp,
      by b1_jp, by b1_jp, (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_zto, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (708588 : K) ≠ 0)) hv_nz1) hc1) hc1) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2) hc2) hc2))⟩, by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp⟩,
     ⟨⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-288 : K) ≠ 0)) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-288 : K) ≠ 0)) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-288 : K) ≠ 0)) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-19683 : K) ≠ 0)) hv_nz1) hc1) hc1) (mul_ne_zero ((by norm_num : (8 : K) ≠ 0)) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (by norm_num : (-4 : K) ≠ 0), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero ((by norm_num : (-1 : K) ≠ 0)) hc2) (hc1)), by b1_om, by b1_om, by b1_eq⟩,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp⟩⟩

set_option linter.unusedVariables false in
set_option maxHeartbeats 1200000 in
private theorem c3b_eq_R2_cond {K : Type u} [Field K] [CharZero K]
    (v₁ v₂ v₃ : ℤ) {c₁ c₂ : K}
    (hc1 : c₁ ≠ 0) (hc2 : c₂ ≠ 0)
    (hv1 : v₁ = -v₂ - 2)
    (hv2 : v₂ ≤ -2)
    (hv3 : v₃ = 0)
    (hv_nz1 : ((v₂ : K) + (1 : K)) ≠ 0) :
    B1StepStgCond ⟨.XE (.TL), .XR, .XE (.TL), .XL, .XL, .XE (.TR), .XL, .XR, .XL, .XR, .XL, .XR, .XE (.TR), .XR, .XE (.TL), .XR⟩ (-v₂ - 2) (v₂) (0) c₁ c₂
      ⟨0, 0, (-v₂), (-v₂ - 1)⟩ ⟨(-v₁ - 1), (v₁ + 1), (-v₁ - v₂ - 1), (v₁ - v₂)⟩ ⟨0, (v₁ + 1), (-v₂), (v₁ - v₂)⟩
      ⟨⟨3, 0, [(-(2 : K))]⟩, ⟨3, 1, [(-(2 : K) * c₁)]⟩, ⟨4, 0, [(((1 : K)) / (c₂))]⟩, ⟨4, 1, [((c₁) / (c₂))]⟩⟩
      ⟨⟨1, 3, [(((-(19683 : K) * (v₂ : K) * c₁ * c₁ - (19683 : K) * c₁ * c₁)) / ((8 : K) * c₂))]⟩, ⟨1, 1, [((((243 : K) * (v₂ : K) * c₁ * c₁ + (243 : K) * c₁ * c₁)) / ((8 : K)))]⟩, ⟨1, 2, [((((81 : K) * c₁)) / (c₂ * c₂))]⟩, ⟨1, 0, [(((-c₁)) / (c₂))]⟩⟩
      ⟨⟨1, 0, [(-(1 : K))]⟩, ⟨1, -1, [(((-c₂)) / ((6 : K)))]⟩, ⟨1, 1, [(((-(6 : K) * c₁)) / (c₂ * c₂))]⟩, ⟨1, 0, [(((-c₁)) / (c₂))]⟩⟩
      ⟨(v₂ + 1), (v₁ + 1), (v₁ + 2), (2 * v₁ - v₂ + 1)⟩ ⟨(-v₁ - v₂ - 2), (v₁ + 1), (-2 * v₂ - 1), (2 * v₁ - v₂ + 1)⟩ ⟨(-2 * v₁ - 2), 0, (-2 * v₁ - v₂ - 2), (-v₂ - 1)⟩
      ⟨⟨1, 1, [(((-(2 : K) * c₁)) / (c₂))]⟩,
       ⟨1, 3, [((((19683 : K) * (v₂ : K) * c₁ * c₁ * c₁ + (19683 : K) * c₁ * c₁ * c₁)) / ((8 : K) * c₂ * c₂))]⟩,
       ⟨1, 0, [((c₁) / (c₂))]⟩,
       ⟨1, 3, [((((19683 : K) * (v₂ : K) * c₁ * c₁ + (19683 : K) * c₁ * c₁)) / ((4 : K) * c₂))]⟩,
       ⟨1, 0, [(((-(1 : K))) / (c₂))]⟩,
       ⟨1, 2, [((((162 : K) * c₁ * c₁)) / (c₂ * c₂ * c₂))]⟩,
       ⟨1, 2, [(((-(6 : K) * c₁ * c₁)) / (c₂ * c₂ * c₂))]⟩,
       ⟨1, 0, [(((c₁ * c₁)) / (c₂ * c₂))]⟩,
       ⟨1, 4, [(((-(19683 : K) * (v₂ : K) * c₁ * c₁ * c₁ - (19683 : K) * c₁ * c₁ * c₁)) / ((4 : K) * c₂ * c₂))]⟩,
       ⟨1, 1, [(((-c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂))]⟩,
       ⟨1, 4, [((((19683 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (19683 : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / ((4 : K) * c₂ * c₂ * c₂))]⟩,
       ⟨1, 2, [((((6561 : K) * (v₂ : K) * c₁ * c₁ * c₁ + (6561 : K) * c₁ * c₁ * c₁)) / ((8 : K) * c₂))]⟩,
       ⟨1, 2, [((((243 : K) * (v₂ : K) * c₁ * c₁ * c₁ + (243 : K) * c₁ * c₁ * c₁)) / ((8 : K) * c₂))]⟩,
       ⟨1, 4, [(((-(19683 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (19683 : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / ((4 : K) * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 4, [((((19683 : K) * (v₂ : K) * c₁ * c₁ * c₁ + (19683 : K) * c₁ * c₁ * c₁)) / ((4 : K) * c₂))]⟩,
       ⟨1, 1, [(((-c₁)) / (c₂))]⟩,
       ⟨1, -2, [(((c₂ * c₂ * c₂)) / ((162 : K) * c₁ * c₁))]⟩,
       ⟨1, -2, [(((-c₂)) / ((6 : K)))]⟩,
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
       ⟨1, 0, [(((-c₁)) / (c₂))]⟩,
       ⟨1, 3, [((((19683 : K) * (v₂ : K) * c₁ * c₁ + (19683 : K) * c₁ * c₁)) / ((4 : K) * c₂))]⟩,
       ⟨1, 4, [((((19683 : K) * (v₂ : K) * c₁ * c₁ * c₁ + (19683 : K) * c₁ * c₁ * c₁)) / ((4 : K) * c₂ * c₂))]⟩,
       ⟨1, 2, [((((162 : K) * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂))]⟩,
       ⟨1, 0, [(1 : K)]⟩,
       ⟨1, 0, [(((c₁ * c₁)) / (c₂ * c₂))]⟩,
       ⟨1, 2, [(((-(6 : K) * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 2, [(((-(6 : K) * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂))]⟩,
       ⟨1, 2, [((((6 : K) * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 2, [((((6 : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 2, [((((6 : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 6, [((((59049 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (59049 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / ((2 : K) * c₂ * c₂ * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 1, [(((-c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂))]⟩,
       ⟨1, 4, [((((19683 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (19683 : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / ((4 : K) * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 0, [(-(1 : K))]⟩,
       ⟨1, 4, [(((-(19683 : K) * (v₂ : K) * c₁ * c₁ - (19683 : K) * c₁ * c₁)) / ((4 : K) * c₂))]⟩,
       ⟨1, 2, [(((-(6561 : K) * (v₂ : K) * c₂ - (6561 : K) * c₂)) / ((8 : K)))]⟩,
       ⟨1, 0, [(-(1 : K))]⟩,
       ⟨1, -4, [(((-(4 : K) * c₂)) / ((19683 : K) * ((v₂ : K) + (1 : K)) * c₁ * c₁))]⟩,
       ⟨1, -2, [(((-(8 : K))) / ((6561 : K) * c₂ * ((v₂ : K) + (1 : K))))]⟩,
       ⟨⟨1, 3, [(((-(19683 : K) * (v₂ : K) * c₁ * c₁ - (19683 : K) * c₁ * c₁)) / ((4 : K) * c₂))]⟩, ⟨1, 0, [(-c₁)]⟩, ⟨1, 0, [(((1 : K)) / (c₂))]⟩, ⟨1, -3, [(((4 : K)) / ((19683 : K) * c₁ * ((v₂ : K) + (1 : K))))]⟩⟩,
       ⟨⟨1, 0, [(-(1 : K))]⟩, ⟨1, -4, [((((4 : K) * c₂ * c₂)) / ((531441 : K) * ((v₂ : K) + (1 : K)) * c₁ * c₁))]⟩, ⟨1, 2, [((((162 : K) * c₁ * c₁)) / (c₂ * c₂ * c₂))]⟩, ⟨1, -2, [(((-(8 : K))) / ((6561 : K) * c₂ * ((v₂ : K) + (1 : K))))]⟩⟩,
       ⟨⟨1, 4, [(((-(19683 : K) * (v₂ : K) * c₁ * c₁ - (19683 : K) * c₁ * c₁)) / ((4 : K) * c₂))]⟩, ⟨1, 2, [((((6561 : K) * (v₂ : K) * c₁ * c₁ + (6561 : K) * c₁ * c₁)) / ((8 : K)))]⟩, ⟨1, 4, [((((19683 : K) * (v₂ : K) * c₁ * c₁ + (19683 : K) * c₁ * c₁)) / ((4 : K) * c₂ * c₂))]⟩, ⟨1, 2, [(((-(6561 : K) * (v₂ : K) * c₁ * c₁ - (6561 : K) * c₁ * c₁)) / ((8 : K) * c₂))]⟩⟩⟩ := by
  dsimp (config := { zeta := true, beta := true, iota := true, proj := true }) only [B1StepStgCond]
  try generalize h__d1 : ((v₂ : K) + (1 : K)) = d__1 at *
  refine ⟨⟨by omega, by omega, by omega, by omega, by omega, by omega,
      by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
      by omega, by omega, by omega, by omega⟩,
     ⟨by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero ((by norm_num : (-1 : K) ≠ 0)) (hc2))⟩, by b1_jp,
      (by b1_om), by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-6 : K) ≠ 0)) hc1) hc1) (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2))⟩, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (243 : K) ≠ 0)) hv_nz1) hc1) hc1) hc1) (mul_ne_zero ((by norm_num : (8 : K) ≠ 0)) hc2))⟩, by b1_jp,
      (by b1_om), by b1_jp⟩,
     ⟨⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-19683 : K) ≠ 0)) hv_nz1) hc1) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (4 : K) ≠ 0)) hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-19683 : K) ≠ 0)) hv_nz1) hc1) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (4 : K) ≠ 0)) hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-19683 : K) ≠ 0)) hv_nz1) hc1) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (4 : K) ≠ 0)) hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-19683 : K) ≠ 0)) hv_nz1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero ((by norm_num : (4 : K) ≠ 0)) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-19683 : K) ≠ 0)) hv_nz1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero ((by norm_num : (4 : K) ≠ 0)) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      by b1_jp,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (hc1) hc1) (mul_ne_zero (hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩⟩,
     ⟨by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev⟩,
     ⟨by b1_jp, (by b1_om), by b1_jp, by b1_jp,
      by b1_jp, (by b1_om), by b1_jp,
      by b1_jp, by b1_jp, (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (6 : K) ≠ 0)) hc1) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2) hc2) hc2))⟩, by b1_jp,
      (by b1_om), by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-1 : K) ≠ 0)) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2))⟩, by b1_jp,
      (by b1_om), by b1_jp⟩,
     ⟨⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-6 : K) ≠ 0)) hc1) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-6 : K) ≠ 0)) hc1) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-6 : K) ≠ 0)) hc1) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (by norm_num : (-1 : K) ≠ 0), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-19683 : K) ≠ 0)) hv_nz1) hc1) hc1) (mul_ne_zero ((by norm_num : (4 : K) ≠ 0)) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-6561 : K) ≠ 0)) hc2) hv_nz1) ((by norm_num : (8 : K) ≠ 0))), by b1_om, by b1_om, by b1_eq⟩,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp⟩⟩

set_option linter.unusedVariables false in
set_option maxHeartbeats 1200000 in
private theorem c3b_eq_R3_cond {K : Type u} [Field K] [CharZero K]
    (v₁ v₂ v₃ : ℤ) {c₁ c₂ : K}
    (hc1 : c₁ ≠ 0) (hc2 : c₂ ≠ 0)
    (hv1 : v₁ = -v₂ - 2)
    (hv2 : v₂ ≤ -2)
    (hv3 : v₃ = 0)
    (hv_nz1 : ((v₂ : K) + (1 : K)) ≠ 0) :
    B1StepStgCond ⟨.XE (.TL), .XR, .XE (.TL), .XL, .XL, .XE (.TR), .XL, .XE (.TE 0), .XE (.TL), .XE (.TR), .XE (.TL), .XR, .XR, .XE (.TE 0), .XR, .XL⟩ (-v₂ - 2) (v₂) (0) c₁ c₂
      ⟨(v₂ + 1), (v₁ + 1), (v₁ + 2), (2 * v₁ - v₂ + 1)⟩ ⟨(v₁ + 1), (2 * v₁ - v₂ + 1), 1, (v₁ - v₂)⟩ ⟨0, (v₁ - v₂), 1, (v₁ - v₂)⟩
      ⟨⟨1, 3, [(((-(19683 : K) * (v₂ : K) * c₁ * c₁ - (19683 : K) * c₁ * c₁)) / ((4 : K) * c₂))]⟩, ⟨1, 0, [(-c₁)]⟩, ⟨1, 0, [(((1 : K)) / (c₂))]⟩, ⟨1, -3, [(((4 : K)) / ((19683 : K) * c₁ * ((v₂ : K) + (1 : K))))]⟩⟩
      ⟨⟨1, -3, [(((-(32 : K) * c₂)) / ((6561 : K) * ((v₂ : K) + (1 : K)) * c₁ * c₁))]⟩, ⟨1, -1, [(((-(3 : K) * c₁)) / ((2 : K)))]⟩, ⟨1, -2, [(((-(64 : K))) / ((19683 : K) * ((v₂ : K) + (1 : K)) * c₁ * c₁))]⟩, ⟨1, 0, [(((-c₁)) / (c₂))]⟩⟩
      ⟨⟨1, 0, [(-(4 : K))]⟩, ⟨1, 0, [((2 : K) * c₁)]⟩, ⟨1, 0, [(((2 : K)) / (c₂))]⟩, ⟨1, 0, [(((-c₁)) / (c₂))]⟩⟩
      ⟨(v₁ + v₂ + 2), (2 * v₁ + v₂ + 3), (v₁ + 2), (2 * v₁ + 2)⟩ ⟨0, (v₁ + 1), (v₁ + 2), (2 * v₁ + 2)⟩ ⟨(-v₂ - 1), (-2 * v₂ - 2), (-v₂), (-2 * v₂ - 2)⟩
      ⟨⟨1, 0, [(((-c₁)) / (c₂))]⟩,
       ⟨1, -3, [(((32 : K)) / ((6561 : K) * c₁ * ((v₂ : K) + (1 : K))))]⟩,
       ⟨1, 0, [((((4 : K) * c₁)) / (c₂))]⟩,
       ⟨1, 0, [(24 : K)]⟩,
       ⟨1, 0, [(((-(4 : K))) / (c₂))]⟩,
       ⟨1, 1, [(((-(16 : K) * c₁)) / (c₂ * c₂))]⟩,
       ⟨1, -3, [(((8 : K)) / ((19683 : K) * c₁ * c₂ * ((v₂ : K) + (1 : K))))]⟩,
       ⟨1, 0, [(((c₁ * c₁)) / (c₂ * c₂))]⟩,
       ⟨1, -3, [(((-(128 : K))) / ((6561 : K) * c₁ * ((v₂ : K) + (1 : K))))]⟩,
       ⟨1, -3, [(((-(16 : K) * c₁)) / ((19683 : K) * ((v₂ : K) + (1 : K)) * c₂ * c₂))]⟩,
       ⟨1, -3, [((((32 : K) * c₁)) / ((6561 : K) * c₂ * ((v₂ : K) + (1 : K))))]⟩,
       ⟨1, 0, [(((-(48 : K) * c₁ * c₁)) / (c₂))]⟩,
       ⟨1, -4, [(((-(8 : K))) / ((6561 : K) * ((v₂ : K) + (1 : K))))]⟩,
       ⟨1, -3, [(((-(128 : K) * c₁)) / ((6561 : K) * ((v₂ : K) + (1 : K)) * c₂ * c₂))]⟩,
       ⟨1, -3, [((((32 : K) * c₂)) / ((6561 : K) * c₁ * ((v₂ : K) + (1 : K))))]⟩,
       ⟨1, -3, [(((-(16 : K))) / ((19683 : K) * c₁ * ((v₂ : K) + (1 : K))))]⟩,
       ⟨1, -1, [(((-c₂ * c₂)) / ((16 : K) * c₁))]⟩,
       ⟨1, 3, [((((19683 : K) * (v₂ : K) * c₁ * c₁ * c₁ + (19683 : K) * c₁ * c₁ * c₁)) / ((8 : K) * c₂))]⟩,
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
       ⟨1, 0, [(((-(4 : K) * c₁)) / (c₂))]⟩,
       ⟨1, 0, [(20 : K)]⟩,
       ⟨1, -3, [(((320 : K)) / ((19683 : K) * c₁ * ((v₂ : K) + (1 : K))))]⟩,
       ⟨1, 1, [(((-(16 : K) * c₁ * c₁)) / (c₂ * c₂))]⟩,
       ⟨1, 0, [(1 : K)]⟩,
       ⟨1, 0, [(((c₁ * c₁)) / (c₂ * c₂))]⟩,
       ⟨1, -3, [((((8 : K) * c₁)) / ((19683 : K) * ((v₂ : K) + (1 : K)) * c₂ * c₂))]⟩,
       ⟨1, -3, [(((8 : K)) / ((19683 : K) * c₂ * ((v₂ : K) + (1 : K))))]⟩,
       ⟨1, -3, [(((-(8 : K) * c₁)) / ((19683 : K) * ((v₂ : K) + (1 : K)) * c₂ * c₂))]⟩,
       ⟨1, -3, [(((-(32 : K) * c₁ * c₁)) / ((19683 : K) * ((v₂ : K) + (1 : K)) * c₂ * c₂ * c₂))]⟩,
       ⟨1, -3, [(((-(32 : K) * c₁ * c₁)) / ((19683 : K) * ((v₂ : K) + (1 : K)) * c₂ * c₂ * c₂))]⟩,
       ⟨1, -6, [(((-(2432 : K))) / ((387420489 : K) * c₂ * c₂ * ((v₂ : K) + (1 : K)) * ((v₂ : K) + (1 : K))))]⟩,
       ⟨1, -3, [(((-(32 : K) * c₁)) / ((19683 : K) * ((v₂ : K) + (1 : K)) * c₂ * c₂))]⟩,
       ⟨1, -3, [(((-(32 : K) * c₁)) / ((19683 : K) * ((v₂ : K) + (1 : K)) * c₂ * c₂))]⟩,
       ⟨1, 0, [(-(1 : K))]⟩,
       ⟨1, -3, [(((-(76 : K) * c₂)) / ((19683 : K) * ((v₂ : K) + (1 : K)) * c₁ * c₁))]⟩,
       ⟨1, 0, [(((-c₂)) / (c₁))]⟩,
       ⟨1, 0, [(-(1 : K))]⟩,
       ⟨1, 3, [(((-(19683 : K) * (v₂ : K) * c₁ * c₁ - (19683 : K) * c₁ * c₁)) / ((76 : K) * c₂))]⟩,
       ⟨1, 0, [(((-c₁)) / (c₂))]⟩,
       ⟨⟨1, 0, [(-(24 : K))]⟩, ⟨1, 0, [(((-(24 : K) * c₁)) / ((19 : K)))]⟩, ⟨1, 0, [(((4 : K)) / (c₂))]⟩, ⟨1, 0, [((((4 : K) * c₁)) / ((19 : K) * c₂))]⟩⟩,
       ⟨⟨1, 0, [(-(1 : K))]⟩, ⟨1, -1, [(((-c₂)) / ((16 : K)))]⟩, ⟨1, 1, [(((-(16 : K) * c₁)) / (c₂ * c₂))]⟩, ⟨1, 0, [(((-c₁)) / (c₂))]⟩⟩,
       ⟨⟨1, -3, [(((-(76 : K) * c₂)) / ((19683 : K) * ((v₂ : K) + (1 : K)) * c₁ * c₁))]⟩, ⟨1, 0, [(((-(19 : K) * c₁)) / ((2 : K)))]⟩, ⟨1, -3, [(((-(8 : K))) / ((19683 : K) * ((v₂ : K) + (1 : K)) * c₁ * c₁))]⟩, ⟨1, 0, [(((-c₁)) / (c₂))]⟩⟩⟩ := by
  dsimp (config := { zeta := true, beta := true, iota := true, proj := true }) only [B1StepStgCond]
  try generalize h__d1 : ((v₂ : K) + (1 : K)) = d__1 at *
  refine ⟨⟨by omega, by omega, by omega, by omega, by omega, by omega,
      by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
      by omega, by omega, by omega, by omega⟩,
     ⟨by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero ((by norm_num : (-4 : K) ≠ 0)) (hc2))⟩, by b1_jp,
      (by b1_om), by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero ((by norm_num : (8 : K) ≠ 0)) (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (19683 : K) ≠ 0)) hc1) hc2) hv_nz1))⟩, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero ((by norm_num : (-8 : K) ≠ 0)) (mul_ne_zero ((by norm_num : (6561 : K) ≠ 0)) hv_nz1))⟩, by b1_jp,
      (by b1_om), by b1_jp⟩,
     ⟨⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero ((by norm_num : (-128 : K) ≠ 0)) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (6561 : K) ≠ 0)) hv_nz1) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero ((by norm_num : (-128 : K) ≠ 0)) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (6561 : K) ≠ 0)) hv_nz1) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero ((by norm_num : (-128 : K) ≠ 0)) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (6561 : K) ≠ 0)) hv_nz1) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero ((by norm_num : (-128 : K) ≠ 0)) (mul_ne_zero (mul_ne_zero ((by norm_num : (6561 : K) ≠ 0)) hc1) hv_nz1)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero ((by norm_num : (-128 : K) ≠ 0)) (mul_ne_zero (mul_ne_zero ((by norm_num : (6561 : K) ≠ 0)) hc1) hv_nz1)), by b1_om, by b1_om, by b1_eq⟩,
      by b1_jp,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (hc1) hc1) (mul_ne_zero (hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩⟩,
     ⟨by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev⟩,
     ⟨by b1_jp, ⟨by b1_om, by b1_om, by b1_om, by b1_zto, by b1_nz_goal (by norm_num : (20 : K) ≠ 0)⟩, by b1_jp, by b1_jp,
      by b1_jp, ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (by norm_num : (1 : K) ≠ 0)⟩, by b1_jp,
      by b1_jp, by b1_jp, ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero ((by norm_num : (8 : K) ≠ 0)) (mul_ne_zero (mul_ne_zero ((by norm_num : (19683 : K) ≠ 0)) hc2) hv_nz1))⟩, by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero ((by norm_num : (-8 : K) ≠ 0)) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (19683 : K) ≠ 0)) hv_nz1) hc2) hc2))⟩, by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_zto, by b1_nz_goal (div_ne_zero ((by norm_num : (-2432 : K) ≠ 0)) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (387420489 : K) ≠ 0)) hc2) hc2) hv_nz1) hv_nz1))⟩, by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp⟩,
     ⟨⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (32 : K) ≠ 0)) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (19683 : K) ≠ 0)) hv_nz1) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (32 : K) ≠ 0)) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (19683 : K) ≠ 0)) hv_nz1) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (32 : K) ≠ 0)) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (19683 : K) ≠ 0)) hv_nz1) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (by norm_num : (-1 : K) ≠ 0), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero ((by norm_num : (-76 : K) ≠ 0)) hc2) (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (19683 : K) ≠ 0)) hv_nz1) hc1) hc1)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero ((by norm_num : (-1 : K) ≠ 0)) hc2) (hc1)), by b1_om, by b1_om, by b1_eq⟩,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp⟩⟩

set_option maxHeartbeats 1600000 in
theorem classB1_c3b_eq_norm {K : Type u} [Field K] [CharZero K]
    {F₀ F₁ F₂ F₃ : RatFunc K} {v₁ v₂ v₃ : ℤ} {c₁ c₂ : K}
    (hc1 : c₁ ≠ 0) (hc2 : c₂ ≠ 0)
    (hF₀ : HasOrdVal F₀ 0 1) (hF₁ : HasOrdVal F₁ v₁ c₁)
    (hF₂ : HasOrdVal F₂ v₂ c₂) (hF₃ : HasOrdVal F₃ v₃ 1)
    (hv1 : v₁ = -v₂ - 2) (hv2 : v₂ ≤ -2) (hv3 : v₃ = 0) :
    B1NormGoal F₀ F₁ F₂ F₃ := by
  rw [hv1] at hF₁
  rw [hv3] at hF₃
  have hv_nz1 : ((v₂ : K) + (1 : K)) ≠ 0 := by
    have heq : ((v₂ : K) + (1 : K)) = (((v₂ + (1 : ℤ)) : ℤ) : K) := by first | rfl | (push_cast; ring)
    rw [heq]; exact Int.cast_ne_zero.mpr (by omega)
  have hcM0 := c3b_eq_M0_cond v₁ v₂ v₃ hc1 hc2 hv1 hv2 hv3 hv_nz1
  have hM0 := mkB1CurveBlockA_xtK hF₀ hF₁ hF₂ hF₃ 4 (by b1_om) (-v₂) (-v₂ - 1) 1 (by b1_om) 0 1
    (C_k := (((1 : K)) / (c₂))) (D_k := ((c₁) / (c₂))) (div_ne_zero ((by norm_num : (1 : K) ≠ 0)) (hc2)) (div_ne_zero (hc1) (hc2)) (.XL) (.XE (.TE 0)) hcM0.1 hcM0.2.1
    0 0 _ _ (by b1_om) (by b1_om) hcM0.2.2.1 hcM0.2.2.2
  have hcM1 := c3b_eq_M1_cond v₁ v₂ v₃ hc1 hc2 hv1 hv2 hv3 hv_nz1
  have hM1 := mkB1CurveBlockA_xtK hF₀ hF₁ hF₂ hF₃ 4 (by b1_om) (-v₂) (-v₂ - 1) 1 (by b1_om) 0 1
    (C_k := (((2 : K)) / (c₂))) (D_k := ((c₁) / (c₂))) (div_ne_zero ((by norm_num : (2 : K) ≠ 0)) (hc2)) (div_ne_zero (hc1) (hc2)) (.XL) (.XE (.TE 0)) hcM1.1 hcM1.2.1
    0 0 _ _ (by b1_om) (by b1_om) hcM1.2.2.1 hcM1.2.2.2
  have hcM2 := c3b_eq_M2_cond v₁ v₂ v₃ hc1 hc2 hv1 hv2 hv3 hv_nz1
  have hM2 := mkB1CurveBlockA_xtK hF₀ hF₁ hF₂ hF₃ 4 (by b1_om) (-v₂) (-v₂ - 1) 1 (by b1_om) 0 1
    (C_k := (((1 : K)) / (c₂))) (D_k := ((((2 : K) * c₁)) / (c₂))) (div_ne_zero ((by norm_num : (1 : K) ≠ 0)) (hc2)) (div_ne_zero ((by have h_fac : ((2 : K) * c₁) = (2 : K) * c₁ := (by ring); rw [h_fac]; exact mul_ne_zero ((by norm_num : (2 : K) ≠ 0)) hc1 : ((2 : K) * c₁) ≠ 0)) (hc2)) (.XL) (.XE (.TE 0)) hcM2.1 hcM2.2.1
    0 0 _ _ (by b1_om) (by b1_om) hcM2.2.2.1 hcM2.2.2.2
  have hcM3 := c3b_eq_M3_cond v₁ v₂ v₃ hc1 hc2 hv1 hv2 hv3 hv_nz1
  have hM3 := mkB1CurveBlockA_xtK hF₀ hF₁ hF₂ hF₃ 4 (by b1_om) (-v₂) (-v₂ - 1) 1 (by b1_om) 0 1
    (C_k := (((3 : K)) / (c₂))) (D_k := ((c₁) / (c₂))) (div_ne_zero ((by norm_num : (3 : K) ≠ 0)) (hc2)) (div_ne_zero (hc1) (hc2)) (.XL) (.XE (.TE 0)) hcM3.1 hcM3.2.1
    0 0 _ _ (by b1_om) (by b1_om) hcM3.2.2.1 hcM3.2.2.2
  have hcM4 := c3b_eq_M4_cond v₁ v₂ v₃ hc1 hc2 hv1 hv2 hv3 hv_nz1
  have hM4 := mkB1CurveBlockA_xtK hF₀ hF₁ hF₂ hF₃ 4 (by b1_om) (-v₂) (-v₂ - 1) 1 (by b1_om) 0 1
    (C_k := (((1 : K)) / (c₂))) (D_k := ((((3 : K) * c₁)) / (c₂))) (div_ne_zero ((by norm_num : (1 : K) ≠ 0)) (hc2)) (div_ne_zero ((by have h_fac : ((3 : K) * c₁) = (3 : K) * c₁ := (by ring); rw [h_fac]; exact mul_ne_zero ((by norm_num : (3 : K) ≠ 0)) hc1 : ((3 : K) * c₁) ≠ 0)) (hc2)) (.XL) (.XE (.TE 0)) hcM4.1 hcM4.2.1
    0 0 _ _ (by b1_om) (by b1_om) hcM4.2.2.1 hcM4.2.2.2
  have hcM5 := c3b_eq_M5_cond v₁ v₂ v₃ hc1 hc2 hv1 hv2 hv3 hv_nz1
  have hM5 := mkB1CurveBlockA_xtK hF₀ hF₁ hF₂ hF₃ 4 (by b1_om) 1 0 1 (by b1_om) 0 1
    (C_k := (((2 : K)) / (c₂))) (D_k := ((((3 : K) * c₁)) / (c₂))) (div_ne_zero ((by norm_num : (2 : K) ≠ 0)) (hc2)) (div_ne_zero ((by have h_fac : ((3 : K) * c₁) = (3 : K) * c₁ := (by ring); rw [h_fac]; exact mul_ne_zero ((by norm_num : (3 : K) ≠ 0)) hc1 : ((3 : K) * c₁) ≠ 0)) (hc2)) (.XL) (.XR) hcM5.1 hcM5.2.1
    (v₂ + 1) (v₂ + 1) _ _ (by b1_om) (by b1_om) hcM5.2.2.1 hcM5.2.2.2
  have hL0 := b1_step_ord_xt_staged hF₀ hF₁ hF₂ hF₃ hM0.2.2 hM1.2.2 hM2.2.2 _ _ _ _ _ (c3b_eq_L0_cond v₁ v₂ v₃ hc1 hc2 hv1 hv2 hv3 hv_nz1)
  have hL1 := b1_step_ord_xt_staged hF₀ hF₁ hF₂ hF₃ hL0.2.1 hM3.2.2 hM4.2.2 _ _ _ _ _ (c3b_eq_L1_cond v₁ v₂ v₃ hc1 hc2 hv1 hv2 hv3 hv_nz1)
  have hL2 := b1_step_ord_xt_staged hF₀ hF₁ hF₂ hF₃ hL0.2.2.1 hL1.2.2.1 hM5.2.2 _ _ _ _ _ (c3b_eq_L2_cond v₁ v₂ v₃ hc1 hc2 hv1 hv2 hv3 hv_nz1)
  have hL3 := b1_step_ord_xt_staged hF₀ hF₁ hF₂ hF₃ hL0.2.2.2 hL1.2.2.2 hL2.2.2.2 _ _ _ _ _ (c3b_eq_L3_cond v₁ v₂ v₃ hc1 hc2 hv1 hv2 hv3 hv_nz1)
  have hR0 := b1_step_ord_xt_staged hF₀ hF₁ hF₂ hF₃ hM2.2.2 hM4.2.2 hM5.2.2 _ _ _ _ _ (c3b_eq_R0_cond v₁ v₂ v₃ hc1 hc2 hv1 hv2 hv3 hv_nz1)
  have hR1 := b1_step_ord_xt_staged hF₀ hF₁ hF₂ hF₃ hM1.2.2 hM3.2.2 hR0.2.2.2 _ _ _ _ _ (c3b_eq_R1_cond v₁ v₂ v₃ hc1 hc2 hv1 hv2 hv3 hv_nz1)
  have hR2 := b1_step_ord_xt_staged hF₀ hF₁ hF₂ hF₃ hM0.2.2 hR1.2.2.1 hR0.2.2.1 _ _ _ _ _ (c3b_eq_R2_cond v₁ v₂ v₃ hc1 hc2 hv1 hv2 hv3 hv_nz1)
  have hR3 := b1_step_ord_xt_staged hF₀ hF₁ hF₂ hF₃ hR2.2.1 hR1.2.1 hR0.2.1 _ _ _ _ _ (c3b_eq_R3_cond v₁ v₂ v₃ hc1 hc2 hv1 hv2 hv3 hv_nz1)
  refine finish_xt_chamber ⟨hM0.1, hM0.2.1⟩ ⟨hM1.1, hM1.2.1⟩ ⟨hM2.1, hM2.2.1⟩
    ⟨hM3.1, hM3.2.1⟩ ⟨hM4.1, hM4.2.1⟩ ⟨hM5.1, hM5.2.1⟩
    hL0.1 hL1.1 hL2.1 hL3.1 hR0.1 hR1.1 hR2.1 hR3.1 2 0 1 ?_
  simp only [leftPath, rightPath, step₁₂₃, step₁₂₄, step₁₃₄, step₂₃₄, onTriple, readTriple,
    Function.update_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Fin.isValue, Fin.reduceEq, ↓reduceIte]
  exact pgl2_of_ord_neK hL3.2.1 hR3.2.2.2 0 1 (by dsimp; omega)

set_option linter.unusedVariables false in
private theorem c3b_gt_M0_cond {K : Type u} [Field K] [CharZero K]
    (v₁ v₂ v₃ : ℤ) {c₁ c₂ : K}
    (hc1 : c₁ ≠ 0) (hc2 : c₂ ≠ 0)
    (hv1 : 0 ≤ v₁)
    (hv2 : v₂ ≤ -2)
    (hv3 : v₃ = 0)
    (hcmp : 0 < v₁ + v₂ + 2)
    (hv_nz1 : (((13 : K) * (v₁ : K)) - ((16 : K) * (v₂ : K)) - (3 : K)) ≠ 0)
    (hv_nz2 : (((2 : K) * (v₁ : K)) - (v₂ : K) + (1 : K)) ≠ 0) :
    XTCondQ (.XL) (-v₂ - 1) ((v₁) * 1 + (-v₂)) ⟨4, 1, [((c₁) / (c₂))]⟩ ⟨4, 0, [c₁ * ((((1 : K)) / (c₂)))]⟩ ∧
    XTCondQ (.XE (.TE 0)) (match (.XL : XTMode) with | .XL => (-v₂ - 1) | .XR => (v₁) * 1 + (-v₂) | .XE _ => (-v₂ - 1)) ((v₂) * 1 + (-v₂) + (-v₂ - 1))
      (xtAddJ (.XL) ⟨4, 1, [((c₁) / (c₂))]⟩ ⟨4, 0, [c₁ * ((((1 : K)) / (c₂)))]⟩) ⟨4, 0 + 1, [c₂ * ((((1 : K)) / (c₂))) * (((c₁) / (c₂)))]⟩ ∧
    JPDivOK (jpNeg (xtAddJ (.XE (.TE 0)) (xtAddJ (.XL) ⟨4, 1, [((c₁) / (c₂))]⟩ ⟨4, 0, [c₁ * ((((1 : K)) / (c₂)))]⟩) ⟨4, 0 + 1, [c₂ * ((((1 : K)) / (c₂))) * (((c₁) / (c₂)))]⟩)) ⟨4, 1, [((c₁) / (c₂))]⟩ ⟨3, 0, [(-(2 : K))]⟩ ∧
    JPDivOK (jpMul ⟨3, 0, [(-(2 : K))]⟩ ⟨4, 1, [((c₁) / (c₂))]⟩) ⟨4, 0, [(((1 : K)) / (c₂))]⟩ ⟨3, 1, [(-(2 : K) * c₁)]⟩ := by
  try generalize h__d1 : (((13 : K) * (v₁ : K)) - ((16 : K) * (v₂ : K)) - (3 : K)) = d__1 at *
  try generalize h__d2 : (((2 : K) * (v₁ : K)) - (v₂ : K) + (1 : K)) = d__2 at *
  refine ⟨(by b1_om), ⟨by b1_om, by b1_om, by b1_om, by b1_zto, by b1_nz_goal (div_ne_zero (mul_ne_zero ((by norm_num : (2 : K) ≠ 0)) hc1) (hc2))⟩,
    ⟨by b1_om, by b1_nz_goal (div_ne_zero (hc1) (hc2)), by b1_om, by b1_om, by b1_eq⟩,
    ⟨by b1_om, by b1_nz_goal (div_ne_zero ((by norm_num : (1 : K) ≠ 0)) (hc2)), by b1_om, by b1_om, by b1_eq⟩⟩

set_option linter.unusedVariables false in
private theorem c3b_gt_M1_cond {K : Type u} [Field K] [CharZero K]
    (v₁ v₂ v₃ : ℤ) {c₁ c₂ : K}
    (hc1 : c₁ ≠ 0) (hc2 : c₂ ≠ 0)
    (hv1 : 0 ≤ v₁)
    (hv2 : v₂ ≤ -2)
    (hv3 : v₃ = 0)
    (hcmp : 0 < v₁ + v₂ + 2)
    (hv_nz1 : (((13 : K) * (v₁ : K)) - ((16 : K) * (v₂ : K)) - (3 : K)) ≠ 0)
    (hv_nz2 : (((2 : K) * (v₁ : K)) - (v₂ : K) + (1 : K)) ≠ 0) :
    XTCondQ (.XL) (-v₂ - 1) ((v₁) * 1 + (-v₂)) ⟨4, 1, [((c₁) / (c₂))]⟩ ⟨4, 0, [c₁ * ((((2 : K)) / (c₂)))]⟩ ∧
    XTCondQ (.XE (.TE 0)) (match (.XL : XTMode) with | .XL => (-v₂ - 1) | .XR => (v₁) * 1 + (-v₂) | .XE _ => (-v₂ - 1)) ((v₂) * 1 + (-v₂) + (-v₂ - 1))
      (xtAddJ (.XL) ⟨4, 1, [((c₁) / (c₂))]⟩ ⟨4, 0, [c₁ * ((((2 : K)) / (c₂)))]⟩) ⟨4, 0 + 1, [c₂ * ((((2 : K)) / (c₂))) * (((c₁) / (c₂)))]⟩ ∧
    JPDivOK (jpNeg (xtAddJ (.XE (.TE 0)) (xtAddJ (.XL) ⟨4, 1, [((c₁) / (c₂))]⟩ ⟨4, 0, [c₁ * ((((2 : K)) / (c₂)))]⟩) ⟨4, 0 + 1, [c₂ * ((((2 : K)) / (c₂))) * (((c₁) / (c₂)))]⟩)) ⟨4, 1, [((c₁) / (c₂))]⟩ ⟨3, 0, [(-(3 : K))]⟩ ∧
    JPDivOK (jpMul ⟨3, 0, [(-(3 : K))]⟩ ⟨4, 1, [((c₁) / (c₂))]⟩) ⟨4, 0, [(((2 : K)) / (c₂))]⟩ ⟨3, 1, [(((-(3 : K) * c₁)) / ((2 : K)))]⟩ := by
  try generalize h__d1 : (((13 : K) * (v₁ : K)) - ((16 : K) * (v₂ : K)) - (3 : K)) = d__1 at *
  try generalize h__d2 : (((2 : K) * (v₁ : K)) - (v₂ : K) + (1 : K)) = d__2 at *
  refine ⟨(by b1_om), ⟨by b1_om, by b1_om, by b1_om, by b1_zto, by b1_nz_goal (div_ne_zero (mul_ne_zero ((by norm_num : (3 : K) ≠ 0)) hc1) (hc2))⟩,
    ⟨by b1_om, by b1_nz_goal (div_ne_zero (hc1) (hc2)), by b1_om, by b1_om, by b1_eq⟩,
    ⟨by b1_om, by b1_nz_goal (div_ne_zero ((by norm_num : (2 : K) ≠ 0)) (hc2)), by b1_om, by b1_om, by b1_eq⟩⟩

set_option linter.unusedVariables false in
private theorem c3b_gt_M2_cond {K : Type u} [Field K] [CharZero K]
    (v₁ v₂ v₃ : ℤ) {c₁ c₂ : K}
    (hc1 : c₁ ≠ 0) (hc2 : c₂ ≠ 0)
    (hv1 : 0 ≤ v₁)
    (hv2 : v₂ ≤ -2)
    (hv3 : v₃ = 0)
    (hcmp : 0 < v₁ + v₂ + 2)
    (hv_nz1 : (((13 : K) * (v₁ : K)) - ((16 : K) * (v₂ : K)) - (3 : K)) ≠ 0)
    (hv_nz2 : (((2 : K) * (v₁ : K)) - (v₂ : K) + (1 : K)) ≠ 0) :
    XTCondQ (.XL) (-v₂ - 1) ((v₁) * 1 + (-v₂)) ⟨4, 1, [((((2 : K) * c₁)) / (c₂))]⟩ ⟨4, 0, [c₁ * ((((1 : K)) / (c₂)))]⟩ ∧
    XTCondQ (.XE (.TE 0)) (match (.XL : XTMode) with | .XL => (-v₂ - 1) | .XR => (v₁) * 1 + (-v₂) | .XE _ => (-v₂ - 1)) ((v₂) * 1 + (-v₂) + (-v₂ - 1))
      (xtAddJ (.XL) ⟨4, 1, [((((2 : K) * c₁)) / (c₂))]⟩ ⟨4, 0, [c₁ * ((((1 : K)) / (c₂)))]⟩) ⟨4, 0 + 1, [c₂ * ((((1 : K)) / (c₂))) * (((((2 : K) * c₁)) / (c₂)))]⟩ ∧
    JPDivOK (jpNeg (xtAddJ (.XE (.TE 0)) (xtAddJ (.XL) ⟨4, 1, [((((2 : K) * c₁)) / (c₂))]⟩ ⟨4, 0, [c₁ * ((((1 : K)) / (c₂)))]⟩) ⟨4, 0 + 1, [c₂ * ((((1 : K)) / (c₂))) * (((((2 : K) * c₁)) / (c₂)))]⟩)) ⟨4, 1, [((((2 : K) * c₁)) / (c₂))]⟩ ⟨3, 0, [(-(2 : K))]⟩ ∧
    JPDivOK (jpMul ⟨3, 0, [(-(2 : K))]⟩ ⟨4, 1, [((((2 : K) * c₁)) / (c₂))]⟩) ⟨4, 0, [(((1 : K)) / (c₂))]⟩ ⟨3, 1, [(-(4 : K) * c₁)]⟩ := by
  try generalize h__d1 : (((13 : K) * (v₁ : K)) - ((16 : K) * (v₂ : K)) - (3 : K)) = d__1 at *
  try generalize h__d2 : (((2 : K) * (v₁ : K)) - (v₂ : K) + (1 : K)) = d__2 at *
  refine ⟨(by b1_om), ⟨by b1_om, by b1_om, by b1_om, by b1_zto, by b1_nz_goal (div_ne_zero (mul_ne_zero ((by norm_num : (4 : K) ≠ 0)) hc1) (hc2))⟩,
    ⟨by b1_om, by b1_nz_goal (div_ne_zero ((by have h_fac : ((2 : K) * c₁) = (2 : K) * c₁ := (by ring); rw [h_fac]; exact mul_ne_zero ((by norm_num : (2 : K) ≠ 0)) hc1 : ((2 : K) * c₁) ≠ 0)) (hc2)), by b1_om, by b1_om, by b1_eq⟩,
    ⟨by b1_om, by b1_nz_goal (div_ne_zero ((by norm_num : (1 : K) ≠ 0)) (hc2)), by b1_om, by b1_om, by b1_eq⟩⟩

set_option linter.unusedVariables false in
private theorem c3b_gt_M3_cond {K : Type u} [Field K] [CharZero K]
    (v₁ v₂ v₃ : ℤ) {c₁ c₂ : K}
    (hc1 : c₁ ≠ 0) (hc2 : c₂ ≠ 0)
    (hv1 : 0 ≤ v₁)
    (hv2 : v₂ ≤ -2)
    (hv3 : v₃ = 0)
    (hcmp : 0 < v₁ + v₂ + 2)
    (hv_nz1 : (((13 : K) * (v₁ : K)) - ((16 : K) * (v₂ : K)) - (3 : K)) ≠ 0)
    (hv_nz2 : (((2 : K) * (v₁ : K)) - (v₂ : K) + (1 : K)) ≠ 0) :
    XTCondQ (.XL) (-v₂ - 1) ((v₁) * 1 + (-v₂)) ⟨4, 1, [((c₁) / (c₂))]⟩ ⟨4, 0, [c₁ * ((((3 : K)) / (c₂)))]⟩ ∧
    XTCondQ (.XE (.TE 0)) (match (.XL : XTMode) with | .XL => (-v₂ - 1) | .XR => (v₁) * 1 + (-v₂) | .XE _ => (-v₂ - 1)) ((v₂) * 1 + (-v₂) + (-v₂ - 1))
      (xtAddJ (.XL) ⟨4, 1, [((c₁) / (c₂))]⟩ ⟨4, 0, [c₁ * ((((3 : K)) / (c₂)))]⟩) ⟨4, 0 + 1, [c₂ * ((((3 : K)) / (c₂))) * (((c₁) / (c₂)))]⟩ ∧
    JPDivOK (jpNeg (xtAddJ (.XE (.TE 0)) (xtAddJ (.XL) ⟨4, 1, [((c₁) / (c₂))]⟩ ⟨4, 0, [c₁ * ((((3 : K)) / (c₂)))]⟩) ⟨4, 0 + 1, [c₂ * ((((3 : K)) / (c₂))) * (((c₁) / (c₂)))]⟩)) ⟨4, 1, [((c₁) / (c₂))]⟩ ⟨3, 0, [(-(4 : K))]⟩ ∧
    JPDivOK (jpMul ⟨3, 0, [(-(4 : K))]⟩ ⟨4, 1, [((c₁) / (c₂))]⟩) ⟨4, 0, [(((3 : K)) / (c₂))]⟩ ⟨3, 1, [(((-(4 : K) * c₁)) / ((3 : K)))]⟩ := by
  try generalize h__d1 : (((13 : K) * (v₁ : K)) - ((16 : K) * (v₂ : K)) - (3 : K)) = d__1 at *
  try generalize h__d2 : (((2 : K) * (v₁ : K)) - (v₂ : K) + (1 : K)) = d__2 at *
  refine ⟨(by b1_om), ⟨by b1_om, by b1_om, by b1_om, by b1_zto, by b1_nz_goal (div_ne_zero (mul_ne_zero ((by norm_num : (4 : K) ≠ 0)) hc1) (hc2))⟩,
    ⟨by b1_om, by b1_nz_goal (div_ne_zero (hc1) (hc2)), by b1_om, by b1_om, by b1_eq⟩,
    ⟨by b1_om, by b1_nz_goal (div_ne_zero ((by norm_num : (3 : K) ≠ 0)) (hc2)), by b1_om, by b1_om, by b1_eq⟩⟩

set_option linter.unusedVariables false in
private theorem c3b_gt_M4_cond {K : Type u} [Field K] [CharZero K]
    (v₁ v₂ v₃ : ℤ) {c₁ c₂ : K}
    (hc1 : c₁ ≠ 0) (hc2 : c₂ ≠ 0)
    (hv1 : 0 ≤ v₁)
    (hv2 : v₂ ≤ -2)
    (hv3 : v₃ = 0)
    (hcmp : 0 < v₁ + v₂ + 2)
    (hv_nz1 : (((13 : K) * (v₁ : K)) - ((16 : K) * (v₂ : K)) - (3 : K)) ≠ 0)
    (hv_nz2 : (((2 : K) * (v₁ : K)) - (v₂ : K) + (1 : K)) ≠ 0) :
    XTCondQ (.XL) (-v₂ - 1) ((v₁) * 1 + (-v₂)) ⟨4, 1, [((((3 : K) * c₁)) / (c₂))]⟩ ⟨4, 0, [c₁ * ((((1 : K)) / (c₂)))]⟩ ∧
    XTCondQ (.XE (.TE 0)) (match (.XL : XTMode) with | .XL => (-v₂ - 1) | .XR => (v₁) * 1 + (-v₂) | .XE _ => (-v₂ - 1)) ((v₂) * 1 + (-v₂) + (-v₂ - 1))
      (xtAddJ (.XL) ⟨4, 1, [((((3 : K) * c₁)) / (c₂))]⟩ ⟨4, 0, [c₁ * ((((1 : K)) / (c₂)))]⟩) ⟨4, 0 + 1, [c₂ * ((((1 : K)) / (c₂))) * (((((3 : K) * c₁)) / (c₂)))]⟩ ∧
    JPDivOK (jpNeg (xtAddJ (.XE (.TE 0)) (xtAddJ (.XL) ⟨4, 1, [((((3 : K) * c₁)) / (c₂))]⟩ ⟨4, 0, [c₁ * ((((1 : K)) / (c₂)))]⟩) ⟨4, 0 + 1, [c₂ * ((((1 : K)) / (c₂))) * (((((3 : K) * c₁)) / (c₂)))]⟩)) ⟨4, 1, [((((3 : K) * c₁)) / (c₂))]⟩ ⟨3, 0, [(-(2 : K))]⟩ ∧
    JPDivOK (jpMul ⟨3, 0, [(-(2 : K))]⟩ ⟨4, 1, [((((3 : K) * c₁)) / (c₂))]⟩) ⟨4, 0, [(((1 : K)) / (c₂))]⟩ ⟨3, 1, [(-(6 : K) * c₁)]⟩ := by
  try generalize h__d1 : (((13 : K) * (v₁ : K)) - ((16 : K) * (v₂ : K)) - (3 : K)) = d__1 at *
  try generalize h__d2 : (((2 : K) * (v₁ : K)) - (v₂ : K) + (1 : K)) = d__2 at *
  refine ⟨(by b1_om), ⟨by b1_om, by b1_om, by b1_om, by b1_zto, by b1_nz_goal (div_ne_zero (mul_ne_zero ((by norm_num : (6 : K) ≠ 0)) hc1) (hc2))⟩,
    ⟨by b1_om, by b1_nz_goal (div_ne_zero ((by have h_fac : ((3 : K) * c₁) = (3 : K) * c₁ := (by ring); rw [h_fac]; exact mul_ne_zero ((by norm_num : (3 : K) ≠ 0)) hc1 : ((3 : K) * c₁) ≠ 0)) (hc2)), by b1_om, by b1_om, by b1_eq⟩,
    ⟨by b1_om, by b1_nz_goal (div_ne_zero ((by norm_num : (1 : K) ≠ 0)) (hc2)), by b1_om, by b1_om, by b1_eq⟩⟩

set_option linter.unusedVariables false in
private theorem c3b_gt_M5_cond {K : Type u} [Field K] [CharZero K]
    (v₁ v₂ v₃ : ℤ) {c₁ c₂ : K}
    (hc1 : c₁ ≠ 0) (hc2 : c₂ ≠ 0)
    (hv1 : 0 ≤ v₁)
    (hv2 : v₂ ≤ -2)
    (hv3 : v₃ = 0)
    (hcmp : 0 < v₁ + v₂ + 2)
    (hv_nz1 : (((13 : K) * (v₁ : K)) - ((16 : K) * (v₂ : K)) - (3 : K)) ≠ 0)
    (hv_nz2 : (((2 : K) * (v₁ : K)) - (v₂ : K) + (1 : K)) ≠ 0) :
    XTCondQ (.XL) 0 ((v₁) * 1 + 1) ⟨4, 1, [((((3 : K) * c₁)) / (c₂))]⟩ ⟨4, 0, [c₁ * ((((2 : K)) / (c₂)))]⟩ ∧
    XTCondQ (.XR) (match (.XL : XTMode) with | .XL => 0 | .XR => (v₁) * 1 + 1 | .XE _ => 0) ((v₂) * 1 + 1 + 0)
      (xtAddJ (.XL) ⟨4, 1, [((((3 : K) * c₁)) / (c₂))]⟩ ⟨4, 0, [c₁ * ((((2 : K)) / (c₂)))]⟩) ⟨4, 0 + 1, [c₂ * ((((2 : K)) / (c₂))) * (((((3 : K) * c₁)) / (c₂)))]⟩ ∧
    JPDivOK (jpNeg (xtAddJ (.XR) (xtAddJ (.XL) ⟨4, 1, [((((3 : K) * c₁)) / (c₂))]⟩ ⟨4, 0, [c₁ * ((((2 : K)) / (c₂)))]⟩) ⟨4, 0 + 1, [c₂ * ((((2 : K)) / (c₂))) * (((((3 : K) * c₁)) / (c₂)))]⟩)) ⟨4, 1, [((((3 : K) * c₁)) / (c₂))]⟩ ⟨3, 0, [(-(2 : K))]⟩ ∧
    JPDivOK (jpMul ⟨3, 0, [(-(2 : K))]⟩ ⟨4, 1, [((((3 : K) * c₁)) / (c₂))]⟩) ⟨4, 0, [(((2 : K)) / (c₂))]⟩ ⟨3, 1, [(-(3 : K) * c₁)]⟩ := by
  try generalize h__d1 : (((13 : K) * (v₁ : K)) - ((16 : K) * (v₂ : K)) - (3 : K)) = d__1 at *
  try generalize h__d2 : (((2 : K) * (v₁ : K)) - (v₂ : K) + (1 : K)) = d__2 at *
  refine ⟨(by b1_om), (by b1_om),
    ⟨by b1_om, by b1_nz_goal (div_ne_zero ((by have h_fac : ((3 : K) * c₁) = (3 : K) * c₁ := (by ring); rw [h_fac]; exact mul_ne_zero ((by norm_num : (3 : K) ≠ 0)) hc1 : ((3 : K) * c₁) ≠ 0)) (hc2)), by b1_om, by b1_om, by b1_eq⟩,
    ⟨by b1_om, by b1_nz_goal (div_ne_zero ((by norm_num : (2 : K) ≠ 0)) (hc2)), by b1_om, by b1_om, by b1_eq⟩⟩

set_option linter.unusedVariables false in
set_option maxHeartbeats 1200000 in
private theorem c3b_gt_L0_cond {K : Type u} [Field K] [CharZero K]
    (v₁ v₂ v₃ : ℤ) {c₁ c₂ : K}
    (hc1 : c₁ ≠ 0) (hc2 : c₂ ≠ 0)
    (hv1 : 0 ≤ v₁)
    (hv2 : v₂ ≤ -2)
    (hv3 : v₃ = 0)
    (hcmp : 0 < v₁ + v₂ + 2)
    (hv_nz1 : (((13 : K) * (v₁ : K)) - ((16 : K) * (v₂ : K)) - (3 : K)) ≠ 0)
    (hv_nz2 : (((2 : K) * (v₁ : K)) - (v₂ : K) + (1 : K)) ≠ 0) :
    B1StepStgCond ⟨.XE (.TL), .XR, .XE (.TL), .XL, .XL, .XE (.TR), .XL, .XE (.TE 0), .XL, .XL, .XL, .XR, .XR, .XE (.TE 0), .XL, .XE (.TE 0)⟩ (v₁) (v₂) (0) c₁ c₂
      ⟨0, 0, (-v₂), (-v₂ - 1)⟩ ⟨0, 0, (-v₂), (-v₂ - 1)⟩ ⟨0, 0, (-v₂), (-v₂ - 1)⟩
      ⟨⟨3, 0, [(-(2 : K))]⟩, ⟨3, 1, [(-(2 : K) * c₁)]⟩, ⟨4, 0, [(((1 : K)) / (c₂))]⟩, ⟨4, 1, [((c₁) / (c₂))]⟩⟩
      ⟨⟨3, 0, [(-(3 : K))]⟩, ⟨3, 1, [(((-(3 : K) * c₁)) / ((2 : K)))]⟩, ⟨4, 0, [(((2 : K)) / (c₂))]⟩, ⟨4, 1, [((c₁) / (c₂))]⟩⟩
      ⟨⟨3, 0, [(-(2 : K))]⟩, ⟨3, 1, [(-(4 : K) * c₁)]⟩, ⟨4, 0, [(((1 : K)) / (c₂))]⟩, ⟨4, 1, [((((2 : K) * c₁)) / (c₂))]⟩⟩
      ⟨0, (v₁ + 1), (-v₂), (v₁ - v₂)⟩ ⟨0, (v₁ + v₂ + 2), (-2 * v₂ - 1), (v₁ - v₂)⟩ ⟨(-v₁ - 1), (-v₁ - 1), (-v₁ - v₂ - 1), (-v₁ - v₂ - 2)⟩
      ⟨⟨3, 1, [(((-(2 : K) * c₁)) / (c₂))]⟩,
       ⟨3, 1, [(((-(3 : K) * c₁)) / (c₂))]⟩,
       ⟨3, 1, [(((-(4 : K) * c₁)) / (c₂))]⟩,
       ⟨3, 0, [(6 : K)]⟩,
       ⟨3, 0, [(((-(2 : K))) / (c₂)), ((((16 : K) * c₁)) / (c₂))]⟩,
       ⟨3, 1, [(((-(8 : K) * c₁)) / (c₂ * c₂))]⟩,
       ⟨3, 1, [((c₁) / (c₂ * c₂)), (((-(8 : K) * c₁ * c₁)) / (c₂ * c₂))]⟩,
       ⟨3, 2, [((((2 : K) * c₁ * c₁)) / (c₂ * c₂))]⟩,
       ⟨3, 1, [(((-(12 : K) * c₁)) / (c₂))]⟩,
       ⟨3, 3, [(((-(4 : K) * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂))]⟩,
       ⟨3, 3, [((((12 : K) * c₁ * c₁ * c₁)) / (c₂ * c₂))]⟩,
       ⟨3, 2, [(((-(24 : K) * c₁ * c₁)) / (c₂))]⟩,
       ⟨3, 2, [(((-(3 : K) * c₁ * c₁)) / (c₂)), (((-(24 : K) * c₁ * c₁ * c₁)) / (c₂))]⟩,
       ⟨3, 3, [(((-(24 : K) * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂))]⟩,
       ⟨3, 1, [((6 : K) * c₁)]⟩,
       ⟨3, 1, [(((-(2 : K) * c₁)) / (c₂))]⟩,
       ⟨3, -1, [(((-c₂ * c₂)) / ((8 : K) * c₁)), (-c₂ * c₂)]⟩,
       ⟨3, 1, [((2 : K) * c₁)]⟩,
       ⟨3, 0, [(1 : K), (-(8 : K) * c₁)]⟩,
       ⟨3, 0, [(1 : K), ((8 : K) * c₁)]⟩,
       ⟨3, 0, [(1 : K), (-(8 : K) * c₁)]⟩,
       ⟨3, 0, [c₁, (-(8 : K) * (v₁ : K) * c₁ * c₁), ((32 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ - (32 : K) * (v₁ : K) * c₁ * c₁ * c₁)]⟩,
       ⟨3, 0, [c₂, (-(8 : K) * (v₂ : K) * c₁ * c₂), ((32 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₂ - (32 : K) * (v₂ : K) * c₁ * c₁ * c₂)]⟩,
       ⟨3, 0, [(1 : K)]⟩,
       ⟨1, 0, [c₁]⟩,
       ⟨1, 0, [c₂]⟩,
       ⟨3, 0, [(1 : K)]⟩,
       ⟨1, 0, [c₁]⟩,
       ⟨3, 0, [c₂, (-(8 : K) * (v₂ : K) * c₁ * c₂), ((32 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₂ - (32 : K) * (v₂ : K) * c₁ * c₁ * c₂)]⟩,
       ⟨3, 0, [(1 : K)]⟩,
       ⟨3, 0, [(((-(2 : K) * c₁)) / (c₂)), ((((16 : K) * (v₁ : K) * c₁ * c₁ + (16 : K) * c₁ * c₁)) / (c₂)), (((-(64 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ - (64 : K) * (v₁ : K) * c₁ * c₁ * c₁)) / (c₂))]⟩,
       ⟨3, 0, [(4 : K), ((16 : K) * (v₂ : K) * c₁ + (16 : K) * c₁), (-(64 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ - (64 : K) * (v₂ : K) * c₁ * c₁)]⟩,
       ⟨3, 1, [((((8 : K) * c₁)) / (c₂)), ((((32 : K) * (v₂ : K) * c₁ * c₁ + (32 : K) * c₁ * c₁)) / (c₂)), (((-(128 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ - (128 : K) * (v₂ : K) * c₁ * c₁ * c₁)) / (c₂))]⟩,
       ⟨1, 1, [(((-(8 : K) * c₁ * c₁)) / (c₂ * c₂))]⟩,
       ⟨3, 0, [(1 : K)]⟩,
       ⟨3, 2, [((((2 : K) * c₁ * c₁)) / (c₂ * c₂))]⟩,
       ⟨3, 3, [((((2 : K) * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂)), (((-(16 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (16 : K) * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂)), ((((64 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (64 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂))]⟩,
       ⟨1, 2, [((((2 : K) * c₁ * c₁)) / (c₂ * c₂))]⟩,
       ⟨3, 3, [(((-(2 : K) * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂)), ((((16 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (16 : K) * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂)), (((-(64 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (64 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂))]⟩,
       ⟨3, 3, [(((-(4 : K) * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂ * c₂)), ((((32 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (32 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (64 : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂ * c₂)), (((-(128 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (256 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (384 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (128 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (384 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (256 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨3, 3, [(((-(4 : K) * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂ * c₂)), ((((32 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (32 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (64 : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂ * c₂)), (((-(128 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (256 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (384 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (128 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (384 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (256 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨3, 4, [(((-(12 : K) * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂ * c₂)), ((((32 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (32 : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂ * c₂)), ((((384 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (896 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (512 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨3, 3, [(((-(4 : K) * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂))]⟩,
       ⟨3, 3, [((((12 : K) * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂)), ((((64 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (64 : K) * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂)), (((-(256 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (256 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂))]⟩,
       ⟨3, 0, [(-(1 : K))]⟩,
       ⟨3, 1, [(-(3 : K)), (-(24 : K) * (v₁ : K) * c₁ - (16 : K) * (v₂ : K) * c₁ - (40 : K) * c₁), (-(96 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ - (128 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ - (416 : K) * (v₁ : K) * c₁ * c₁ + (64 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ - (64 : K) * (v₂ : K) * c₁ * c₁ - (320 : K) * c₁ * c₁)]⟩,
       ⟨3, 0, [((((3 : K) * c₂)) / (c₁)), ((24 : K) * (v₁ : K) * c₂ + (40 : K) * (v₂ : K) * c₂ + (64 : K) * c₂), ((96 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₂ + (320 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₂ + (608 : K) * (v₁ : K) * c₁ * c₂ + (160 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₂ + (800 : K) * (v₂ : K) * c₁ * c₂ + (832 : K) * c₁ * c₂)]⟩,
       ⟨3, 0, [(-(1 : K))]⟩,
       ⟨3, -1, [(((-(1 : K))) / ((3 : K))), ((((24 : K) * (v₁ : K) * c₁ + (16 : K) * (v₂ : K) * c₁ + (40 : K) * c₁)) / ((9 : K))), (((-(288 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ - (384 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ - (672 : K) * (v₁ : K) * c₁ * c₁ - (448 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ - (1088 : K) * (v₂ : K) * c₁ * c₁ - (640 : K) * c₁ * c₁)) / ((27 : K)))]⟩,
       ⟨3, 0, [((c₁) / ((3 : K) * c₂)), (((-(24 : K) * (v₁ : K) * c₁ * c₁ - (40 : K) * (v₂ : K) * c₁ * c₁ - (64 : K) * c₁ * c₁)) / ((9 : K) * c₂)), ((((288 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ + (960 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ + (1248 : K) * (v₁ : K) * c₁ * c₁ * c₁ + (1120 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ + (2720 : K) * (v₂ : K) * c₁ * c₁ * c₁ + (1600 : K) * c₁ * c₁ * c₁)) / ((27 : K) * c₂))]⟩,
       ⟨⟨3, 0, [(-(6 : K))]⟩, ⟨3, 0, [(-(2 : K) * c₁), ((((48 : K) * (v₁ : K) * c₁ * c₁ + (32 : K) * (v₂ : K) * c₁ * c₁ + (80 : K) * c₁ * c₁)) / ((3 : K))), (((-(576 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ - (768 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ - (1344 : K) * (v₁ : K) * c₁ * c₁ * c₁ - (896 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ - (2176 : K) * (v₂ : K) * c₁ * c₁ * c₁ - (1280 : K) * c₁ * c₁ * c₁)) / ((9 : K)))]⟩, ⟨3, 0, [(((2 : K)) / (c₂)), (((-(16 : K) * c₁)) / (c₂))]⟩, ⟨3, 0, [((((2 : K) * c₁)) / ((3 : K) * c₂)), (((-(48 : K) * (v₁ : K) * c₁ * c₁ - (32 : K) * (v₂ : K) * c₁ * c₁ - (80 : K) * c₁ * c₁)) / ((9 : K) * c₂)), ((((576 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ + (768 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ + (1344 : K) * (v₁ : K) * c₁ * c₁ * c₁ + (896 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ + (2176 : K) * (v₂ : K) * c₁ * c₁ * c₁ + (1280 : K) * c₁ * c₁ * c₁)) / ((27 : K) * c₂))]⟩⟩,
       ⟨⟨3, 0, [(-(1 : K))]⟩, ⟨3, -1, [((c₂) / ((24 : K))), (((-(3 : K) * (v₁ : K) * c₁ * c₂ - (5 : K) * (v₂ : K) * c₁ * c₂ - (5 : K) * c₁ * c₂)) / ((9 : K))), ((((36 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₂ + (120 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₂ + (84 : K) * (v₁ : K) * c₁ * c₁ * c₂ + (140 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₂ + (220 : K) * (v₂ : K) * c₁ * c₁ * c₂ + (8 : K) * c₁ * c₁ * c₂)) / ((27 : K)))]⟩, ⟨3, 1, [(((-(8 : K) * c₁)) / (c₂ * c₂))]⟩, ⟨3, 0, [((c₁) / ((3 : K) * c₂)), (((-(24 : K) * (v₁ : K) * c₁ * c₁ - (40 : K) * (v₂ : K) * c₁ * c₁ - (64 : K) * c₁ * c₁)) / ((9 : K) * c₂)), ((((288 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ + (960 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ + (1248 : K) * (v₁ : K) * c₁ * c₁ * c₁ + (1120 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ + (2720 : K) * (v₂ : K) * c₁ * c₁ * c₁ + (1600 : K) * c₁ * c₁ * c₁)) / ((27 : K) * c₂))]⟩⟩,
       ⟨⟨2, 1, [(-(3 : K)), (-(24 : K) * (v₁ : K) * c₁ - (16 : K) * (v₂ : K) * c₁ - (40 : K) * c₁)]⟩, ⟨2, 2, [(-(6 : K) * c₁), (-(48 : K) * (v₁ : K) * c₁ * c₁ - (32 : K) * (v₂ : K) * c₁ * c₁ - (80 : K) * c₁ * c₁)]⟩, ⟨2, 1, [(((3 : K)) / (c₂)), ((((24 : K) * (v₁ : K) * c₁ + (40 : K) * (v₂ : K) * c₁ + (40 : K) * c₁)) / (c₂))]⟩, ⟨2, 2, [((((6 : K) * c₁)) / (c₂)), ((((48 : K) * (v₁ : K) * c₁ * c₁ + (80 : K) * (v₂ : K) * c₁ * c₁ + (128 : K) * c₁ * c₁)) / (c₂))]⟩⟩⟩ := by
  dsimp (config := { zeta := true, beta := true, iota := true, proj := true }) only [B1StepStgCond]
  try generalize h__d1 : (((13 : K) * (v₁ : K)) - ((16 : K) * (v₂ : K)) - (3 : K)) = d__1 at *
  try generalize h__d2 : (((2 : K) * (v₁ : K)) - (v₂ : K) + (1 : K)) = d__2 at *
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
      (by b1_om), by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_zto, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-12 : K) ≠ 0)) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2) hc2))⟩, by b1_jp,
      (by b1_om), by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_zto, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (12 : K) ≠ 0)) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2))⟩, by b1_jp⟩,
     ⟨⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (4 : K) ≠ 0)) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (4 : K) ≠ 0)) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (4 : K) ≠ 0)) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (by norm_num : (-1 : K) ≠ 0), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (by norm_num : (-3 : K) ≠ 0), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero ((by norm_num : (3 : K) ≠ 0)) hc2) (hc1)), by b1_om, by b1_om, by b1_eq⟩,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp⟩⟩

set_option linter.unusedVariables false in
set_option maxHeartbeats 1200000 in
private theorem c3b_gt_L1_cond {K : Type u} [Field K] [CharZero K]
    (v₁ v₂ v₃ : ℤ) {c₁ c₂ : K}
    (hc1 : c₁ ≠ 0) (hc2 : c₂ ≠ 0)
    (hv1 : 0 ≤ v₁)
    (hv2 : v₂ ≤ -2)
    (hv3 : v₃ = 0)
    (hcmp : 0 < v₁ + v₂ + 2)
    (hv_nz1 : (((13 : K) * (v₁ : K)) - ((16 : K) * (v₂ : K)) - (3 : K)) ≠ 0)
    (hv_nz2 : (((2 : K) * (v₁ : K)) - (v₂ : K) + (1 : K)) ≠ 0) :
    B1StepStgCond ⟨.XE (.TL), .XR, .XE (.TL), .XL, .XL, .XE (.TR), .XL, .XE (.TE 0), .XL, .XL, .XL, .XR, .XR, .XE (.TE 0), .XE (.TE 0), .XE (.TE 0)⟩ (v₁) (v₂) (0) c₁ c₂
      ⟨0, (v₁ + 1), (-v₂), (v₁ - v₂)⟩ ⟨0, 0, (-v₂), (-v₂ - 1)⟩ ⟨0, 0, (-v₂), (-v₂ - 1)⟩
      ⟨⟨3, 0, [(-(6 : K))]⟩, ⟨3, 0, [(-(2 : K) * c₁), ((((48 : K) * (v₁ : K) * c₁ * c₁ + (32 : K) * (v₂ : K) * c₁ * c₁ + (80 : K) * c₁ * c₁)) / ((3 : K))), (((-(576 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ - (768 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ - (1344 : K) * (v₁ : K) * c₁ * c₁ * c₁ - (896 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ - (2176 : K) * (v₂ : K) * c₁ * c₁ * c₁ - (1280 : K) * c₁ * c₁ * c₁)) / ((9 : K)))]⟩, ⟨3, 0, [(((2 : K)) / (c₂)), (((-(16 : K) * c₁)) / (c₂))]⟩, ⟨3, 0, [((((2 : K) * c₁)) / ((3 : K) * c₂)), (((-(48 : K) * (v₁ : K) * c₁ * c₁ - (32 : K) * (v₂ : K) * c₁ * c₁ - (80 : K) * c₁ * c₁)) / ((9 : K) * c₂)), ((((576 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ + (768 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ + (1344 : K) * (v₁ : K) * c₁ * c₁ * c₁ + (896 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ + (2176 : K) * (v₂ : K) * c₁ * c₁ * c₁ + (1280 : K) * c₁ * c₁ * c₁)) / ((27 : K) * c₂))]⟩⟩
      ⟨⟨3, 0, [(-(4 : K))]⟩, ⟨3, 1, [(((-(4 : K) * c₁)) / ((3 : K)))]⟩, ⟨4, 0, [(((3 : K)) / (c₂))]⟩, ⟨4, 1, [((c₁) / (c₂))]⟩⟩
      ⟨⟨3, 0, [(-(2 : K))]⟩, ⟨3, 1, [(-(6 : K) * c₁)]⟩, ⟨4, 0, [(((1 : K)) / (c₂))]⟩, ⟨4, 1, [((((3 : K) * c₁)) / (c₂))]⟩⟩
      ⟨0, (v₁ + 1), (-v₂), (v₁ - v₂)⟩ ⟨0, (v₁ + v₂ + 2), (-2 * v₂ - 1), (v₁ - v₂)⟩ ⟨0, (-v₁ - 1), (-v₂), (-v₁ - v₂ - 2)⟩
      ⟨⟨3, 0, [(((-(4 : K) * c₁)) / (c₂)), ((((96 : K) * (v₁ : K) * c₁ * c₁ + (64 : K) * (v₂ : K) * c₁ * c₁ + (160 : K) * c₁ * c₁)) / ((3 : K) * c₂)), (((-(1152 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ - (1536 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ - (2688 : K) * (v₁ : K) * c₁ * c₁ * c₁ - (1792 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ - (4352 : K) * (v₂ : K) * c₁ * c₁ * c₁ - (2560 : K) * c₁ * c₁ * c₁)) / ((9 : K) * c₂))]⟩,
       ⟨3, 1, [(((-(4 : K) * c₁)) / (c₂))]⟩,
       ⟨3, 1, [(((-(6 : K) * c₁)) / (c₂))]⟩,
       ⟨3, 0, [(24 : K)]⟩,
       ⟨3, 0, [(((-(4 : K))) / (c₂)), ((((140 : K) * c₁)) / (c₂))]⟩,
       ⟨3, 1, [(((-(54 : K) * c₁)) / (c₂ * c₂))]⟩,
       ⟨3, 0, [((((2 : K) * c₁)) / ((3 : K) * c₂ * c₂)), (((-(48 : K) * (v₁ : K) * c₁ * c₁ - (32 : K) * (v₂ : K) * c₁ * c₁ - (242 : K) * c₁ * c₁)) / ((9 : K) * c₂ * c₂)), ((((576 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ + (768 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ + (5232 : K) * (v₁ : K) * c₁ * c₁ * c₁ + (896 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ + (4768 : K) * (v₂ : K) * c₁ * c₁ * c₁ + (7760 : K) * c₁ * c₁ * c₁)) / ((27 : K) * c₂ * c₂))]⟩,
       ⟨3, 2, [((((3 : K) * c₁ * c₁)) / (c₂ * c₂))]⟩,
       ⟨3, 0, [(((-(32 : K) * c₁)) / (c₂)), ((((768 : K) * (v₁ : K) * c₁ * c₁ + (512 : K) * (v₂ : K) * c₁ * c₁ + (1280 : K) * c₁ * c₁)) / ((3 : K) * c₂)), (((-(9216 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ - (12288 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ - (21504 : K) * (v₁ : K) * c₁ * c₁ * c₁ - (14336 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ - (34816 : K) * (v₂ : K) * c₁ * c₁ * c₁ - (20480 : K) * c₁ * c₁ * c₁)) / ((9 : K) * c₂))]⟩,
       ⟨3, 2, [(((-(4 : K) * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂)), ((((96 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ + (64 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (160 : K) * c₁ * c₁ * c₁ * c₁)) / ((3 : K) * c₂ * c₂ * c₂)), (((-(1152 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (1536 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (2688 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (1792 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (4352 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (2560 : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / ((9 : K) * c₂ * c₂ * c₂))]⟩,
       ⟨3, 2, [((((24 : K) * c₁ * c₁ * c₁)) / (c₂ * c₂)), (((-(192 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ - (128 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (320 : K) * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂)), ((((2304 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (3072 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (5376 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (3584 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (8704 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (5120 : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / ((3 : K) * c₂ * c₂))]⟩,
       ⟨3, 2, [(((-(144 : K) * c₁ * c₁)) / (c₂))]⟩,
       ⟨3, 1, [(((-(16 : K) * c₁ * c₁)) / ((9 : K) * c₂)), ((((384 : K) * (v₁ : K) * c₁ * c₁ * c₁ + (256 : K) * (v₂ : K) * c₁ * c₁ * c₁ - (656 : K) * c₁ * c₁ * c₁)) / ((27 : K) * c₂)), (((-(4608 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ - (6144 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (20352 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ - (7168 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (3328 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (41600 : K) * c₁ * c₁ * c₁ * c₁)) / ((81 : K) * c₂))]⟩,
       ⟨3, 2, [(((-(96 : K) * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂)), ((((768 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ + (512 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (1280 : K) * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂)), (((-(9216 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (12288 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (21504 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (14336 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (34816 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (20480 : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / ((3 : K) * c₂ * c₂ * c₂))]⟩,
       ⟨3, 0, [((8 : K) * c₁), (((-(192 : K) * (v₁ : K) * c₁ * c₁ - (128 : K) * (v₂ : K) * c₁ * c₁ - (320 : K) * c₁ * c₁)) / ((3 : K))), ((((2304 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ + (3072 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ + (5376 : K) * (v₁ : K) * c₁ * c₁ * c₁ + (3584 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ + (8704 : K) * (v₂ : K) * c₁ * c₁ * c₁ + (5120 : K) * c₁ * c₁ * c₁)) / ((9 : K)))]⟩,
       ⟨3, 0, [(((-(4 : K) * c₁)) / ((3 : K) * c₂)), ((((96 : K) * (v₁ : K) * c₁ * c₁ + (64 : K) * (v₂ : K) * c₁ * c₁ + (160 : K) * c₁ * c₁)) / ((9 : K) * c₂)), (((-(1152 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ - (1536 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ - (2688 : K) * (v₁ : K) * c₁ * c₁ * c₁ - (1792 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ - (4352 : K) * (v₂ : K) * c₁ * c₁ * c₁ - (2560 : K) * c₁ * c₁ * c₁)) / ((27 : K) * c₂))]⟩,
       ⟨3, -1, [(((-c₂ * c₂)) / ((54 : K) * c₁)), (((-c₂ * c₂)) / ((2 : K)))]⟩,
       ⟨3, 2, [((((9 : K) * c₁)) / ((2 : K))), ((36 : K) * (v₁ : K) * c₁ * c₁ + (24 : K) * (v₂ : K) * c₁ * c₁ + (60 : K) * c₁ * c₁), ((144 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ + (192 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ + (624 : K) * (v₁ : K) * c₁ * c₁ * c₁ - (96 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ + (96 : K) * (v₂ : K) * c₁ * c₁ * c₁ + (480 : K) * c₁ * c₁ * c₁)]⟩,
       ⟨3, 0, [(1 : K), (-(35 : K) * c₁)]⟩,
       ⟨3, 0, [(1 : K), ((27 : K) * c₁)]⟩,
       ⟨3, 0, [(1 : K), (-(27 : K) * c₁)]⟩,
       ⟨3, 0, [c₁, (-(35 : K) * (v₁ : K) * c₁ * c₁), ((((1225 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ - (1225 : K) * (v₁ : K) * c₁ * c₁ * c₁)) / ((2 : K)))]⟩,
       ⟨3, 0, [c₂, (-(35 : K) * (v₂ : K) * c₁ * c₂), ((((1225 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₂ - (1225 : K) * (v₂ : K) * c₁ * c₁ * c₂)) / ((2 : K)))]⟩,
       ⟨3, 0, [(1 : K)]⟩,
       ⟨1, 0, [c₁]⟩,
       ⟨1, 0, [c₂]⟩,
       ⟨3, 0, [(1 : K)]⟩,
       ⟨1, 0, [c₁]⟩,
       ⟨3, 0, [c₂, (-(27 : K) * (v₂ : K) * c₁ * c₂), ((((729 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₂ - (729 : K) * (v₂ : K) * c₁ * c₁ * c₂)) / ((2 : K)))]⟩,
       ⟨3, 0, [(1 : K)]⟩,
       ⟨3, 0, [(((-(4 : K) * c₁)) / (c₂)), ((((140 : K) * (v₁ : K) * c₁ * c₁ + (140 : K) * c₁ * c₁)) / (c₂)), (((-(2450 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ - (2450 : K) * (v₁ : K) * c₁ * c₁ * c₁)) / (c₂))]⟩,
       ⟨3, 0, [(20 : K), ((140 : K) * (v₂ : K) * c₁ + (140 : K) * c₁), (-(2450 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ - (2450 : K) * (v₂ : K) * c₁ * c₁)]⟩,
       ⟨3, 0, [((((80 : K) * c₁)) / ((3 : K) * c₂)), (((-(1920 : K) * (v₁ : K) * c₁ * c₁ + (400 : K) * (v₂ : K) * c₁ * c₁ - (1520 : K) * c₁ * c₁)) / ((9 : K) * c₂)), ((((23040 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ - (9600 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ + (13440 : K) * (v₁ : K) * c₁ * c₁ * c₁ - (79240 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ - (95240 : K) * (v₂ : K) * c₁ * c₁ * c₁ - (16000 : K) * c₁ * c₁ * c₁)) / ((27 : K) * c₂))]⟩,
       ⟨1, 1, [(((-(54 : K) * c₁ * c₁)) / (c₂ * c₂))]⟩,
       ⟨3, 0, [(1 : K)]⟩,
       ⟨3, 2, [((((3 : K) * c₁ * c₁)) / (c₂ * c₂))]⟩,
       ⟨3, 2, [((((2 : K) * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂)), (((-(48 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ - (194 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (242 : K) * c₁ * c₁ * c₁ * c₁)) / ((3 : K) * c₂ * c₂ * c₂)), ((((576 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (4656 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (5232 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (10049 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (17809 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (7760 : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / ((9 : K) * c₂ * c₂ * c₂))]⟩,
       ⟨3, 2, [((((3 : K) * c₁ * c₁)) / (c₂ * c₂))]⟩,
       ⟨3, 2, [(((-(2 : K) * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂)), ((((48 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ + (194 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (242 : K) * c₁ * c₁ * c₁ * c₁)) / ((3 : K) * c₂ * c₂ * c₂)), (((-(576 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (4656 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (5232 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (10049 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (17809 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (7760 : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / ((9 : K) * c₂ * c₂ * c₂))]⟩,
       ⟨3, 2, [(((-(8 : K) * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂ * c₂)), ((((1032 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (776 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (1808 : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / ((3 : K) * c₂ * c₂ * c₂ * c₂)), (((-(66564 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (100104 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (186828 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (40196 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (152716 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (132680 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / ((9 : K) * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨3, 2, [(((-(8 : K) * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂ * c₂)), ((((1032 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (776 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (1808 : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / ((3 : K) * c₂ * c₂ * c₂ * c₂)), (((-(66564 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (100104 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (186828 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (40196 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (152716 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (132680 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / ((9 : K) * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨2, 2, [(((-(152 : K) * c₁ * c₁ * c₁ * c₁)) / ((3 : K) * c₂ * c₂ * c₂ * c₂)), ((((7296 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (13816 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (21112 : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / ((9 : K) * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨3, 2, [(((-(16 : K) * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂)), ((((1356 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ + (64 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (1420 : K) * c₁ * c₁ * c₁ * c₁)) / ((3 : K) * c₂ * c₂ * c₂)), (((-(67302 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (1536 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (68838 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (1792 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (4352 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (2560 : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / ((9 : K) * c₂ * c₂ * c₂))]⟩,
       ⟨3, 2, [((((64 : K) * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂)), (((-(564 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ + (464 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (100 : K) * c₁ * c₁ * c₁ * c₁)) / ((3 : K) * c₂ * c₂ * c₂)), (((-(44262 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (11136 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (55398 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (81032 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (99592 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (18560 : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / ((9 : K) * c₂ * c₂ * c₂))]⟩,
       ⟨3, 0, [(-(1 : K))]⟩,
       ⟨2, 0, [(((-(19 : K))) / ((3 : K))), (((-(1539 : K) * (v₁ : K) * c₁ - (116 : K) * (v₂ : K) * c₁ - (1655 : K) * c₁)) / ((9 : K)))]⟩,
       ⟨3, 0, [((((8 : K) * c₂)) / (c₁)), ((((641 : K) * (v₁ : K) * c₂ + (556 : K) * (v₂ : K) * c₂ + (1197 : K) * c₂)) / ((2 : K))), ((((23083 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₂ + (44158 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₂ + (113407 : K) * (v₁ : K) * c₁ * c₂ + (13588 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₂ + (87770 : K) * (v₂ : K) * c₁ * c₂ + (120348 : K) * c₁ * c₂)) / ((4 : K)))]⟩,
       ⟨1, 0, [(-(1 : K))]⟩,
       ⟨1, 0, [(((-(3 : K))) / ((19 : K)))]⟩,
       ⟨3, 0, [((c₁) / ((8 : K) * c₂)), (((-(641 : K) * (v₁ : K) * c₁ * c₁ - (556 : K) * (v₂ : K) * c₁ * c₁ - (1197 : K) * c₁ * c₁)) / ((128 : K) * c₂)), ((((226217 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ + (359528 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ + (627298 : K) * (v₁ : K) * c₁ * c₁ * c₁ + (200432 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ + (628904 : K) * (v₂ : K) * c₁ * c₁ * c₁ + (470025 : K) * c₁ * c₁ * c₁)) / ((2048 : K) * c₂))]⟩,
       ⟨⟨1, 0, [(-(24 : K))]⟩, ⟨1, 0, [(((-(24 : K) * c₁)) / ((19 : K)))]⟩, ⟨1, 0, [(((4 : K)) / (c₂))]⟩, ⟨1, 0, [((((4 : K) * c₁)) / ((19 : K) * c₂))]⟩⟩,
       ⟨⟨3, 0, [(-(1 : K))]⟩, ⟨3, -1, [((c₂) / ((432 : K))), (((-(641 : K) * (v₁ : K) * c₁ * c₂ - (556 : K) * (v₂ : K) * c₁ * c₂ - (765 : K) * c₁ * c₂)) / ((6912 : K))), ((((226217 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₂ + (359528 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₂ + (350386 : K) * (v₁ : K) * c₁ * c₁ * c₂ + (200432 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₂ + (388712 : K) * (v₂ : K) * c₁ * c₁ * c₂ - (47079 : K) * c₁ * c₁ * c₂)) / ((110592 : K)))]⟩, ⟨3, 1, [(((-(54 : K) * c₁)) / (c₂ * c₂))]⟩, ⟨3, 0, [((c₁) / ((8 : K) * c₂)), (((-(641 : K) * (v₁ : K) * c₁ * c₁ - (556 : K) * (v₂ : K) * c₁ * c₁ - (1197 : K) * c₁ * c₁)) / ((128 : K) * c₂)), ((((226217 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ + (359528 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ + (627298 : K) * (v₁ : K) * c₁ * c₁ * c₁ + (200432 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ + (628904 : K) * (v₂ : K) * c₁ * c₁ * c₁ + (470025 : K) * c₁ * c₁ * c₁)) / ((2048 : K) * c₂))]⟩⟩,
       ⟨⟨2, 0, [(((-(19 : K))) / ((3 : K))), (((-(1539 : K) * (v₁ : K) * c₁ - (116 : K) * (v₂ : K) * c₁ - (1655 : K) * c₁)) / ((9 : K)))]⟩, ⟨2, 2, [(((-(57 : K) * c₁)) / ((2 : K))), (((-(1995 : K) * (v₁ : K) * c₁ * c₁ - (420 : K) * (v₂ : K) * c₁ * c₁ - (2415 : K) * c₁ * c₁)) / ((2 : K)))]⟩, ⟨2, 0, [(((16 : K)) / ((3 : K) * c₂)), ((((1539 : K) * (v₁ : K) * c₁ + (1412 : K) * (v₂ : K) * c₁ + (1655 : K) * c₁)) / ((9 : K) * c₂))]⟩, ⟨2, 2, [((((24 : K) * c₁)) / (c₂)), ((((1923 : K) * (v₁ : K) * c₁ * c₁ + (1668 : K) * (v₂ : K) * c₁ * c₁ + (3591 : K) * c₁ * c₁)) / ((2 : K) * c₂))]⟩⟩⟩ := by
  dsimp (config := { zeta := true, beta := true, iota := true, proj := true }) only [B1StepStgCond]
  try generalize h__d1 : (((13 : K) * (v₁ : K)) - ((16 : K) * (v₂ : K)) - (3 : K)) = d__1 at *
  try generalize h__d2 : (((2 : K) * (v₁ : K)) - (v₂ : K) + (1 : K)) = d__2 at *
  refine ⟨⟨by omega, by omega, by omega, by omega, by omega, by omega,
      by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
      by omega, by omega, by omega, by omega⟩,
     ⟨by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero ((by norm_num : (-4 : K) ≠ 0)) (hc2))⟩, by b1_jp,
      (by b1_om), by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero ((by norm_num : (2 : K) ≠ 0)) hc1) (mul_ne_zero (mul_ne_zero ((by norm_num : (3 : K) ≠ 0)) hc2) hc2))⟩, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-16 : K) ≠ 0)) hc1) hc1) (mul_ne_zero ((by norm_num : (9 : K) ≠ 0)) hc2))⟩, by b1_jp,
      (by b1_om), by b1_jp⟩,
     ⟨⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-96 : K) ≠ 0)) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-96 : K) ≠ 0)) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-96 : K) ≠ 0)) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero ((by norm_num : (-32 : K) ≠ 0)) hc1) (hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero ((by norm_num : (-32 : K) ≠ 0)) hc1) (hc2)), by b1_om, by b1_om, by b1_eq⟩,
      by b1_jp,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (3 : K) ≠ 0)) hc1) hc1) (mul_ne_zero (hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩⟩,
     ⟨by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev⟩,
     ⟨by b1_jp, ⟨by b1_om, by b1_om, by b1_om, by b1_zto, by b1_nz_goal (by norm_num : (20 : K) ≠ 0)⟩, by b1_jp, by b1_jp,
      by b1_jp, (by b1_om), by b1_jp,
      by b1_jp, by b1_jp, (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_zto, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-152 : K) ≠ 0)) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (3 : K) ≠ 0)) hc2) hc2) hc2) hc2))⟩, by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_zto, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-16 : K) ≠ 0)) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2))⟩, by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_zto, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (64 : K) ≠ 0)) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2))⟩, by b1_jp⟩,
     ⟨⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (8 : K) ≠ 0)) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (8 : K) ≠ 0)) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (8 : K) ≠ 0)) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (by norm_num : (-1 : K) ≠ 0), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero ((by norm_num : (-19 : K) ≠ 0)) ((by norm_num : (3 : K) ≠ 0))), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero ((by norm_num : (8 : K) ≠ 0)) hc2) (hc1)), by b1_om, by b1_om, by b1_eq⟩,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp⟩⟩

set_option linter.unusedVariables false in
set_option maxHeartbeats 1200000 in
private theorem c3b_gt_L2_cond {K : Type u} [Field K] [CharZero K]
    (v₁ v₂ v₃ : ℤ) {c₁ c₂ : K}
    (hc1 : c₁ ≠ 0) (hc2 : c₂ ≠ 0)
    (hv1 : 0 ≤ v₁)
    (hv2 : v₂ ≤ -2)
    (hv3 : v₃ = 0)
    (hcmp : 0 < v₁ + v₂ + 2)
    (hv_nz1 : (((13 : K) * (v₁ : K)) - ((16 : K) * (v₂ : K)) - (3 : K)) ≠ 0)
    (hv_nz2 : (((2 : K) * (v₁ : K)) - (v₂ : K) + (1 : K)) ≠ 0) :
    B1StepStgCond ⟨.XE (.TL), .XR, .XE (.TL), .XL, .XL, .XE (.TR), .XL, .XE (.TR), .XL, .XL, .XL, .XR, .XR, .XE (.TE 1), .XL, .XE (.TE 1)⟩ (v₁) (v₂) (0) c₁ c₂
      ⟨0, (v₁ + v₂ + 2), (-2 * v₂ - 1), (v₁ - v₂)⟩ ⟨0, (v₁ + v₂ + 2), (-2 * v₂ - 1), (v₁ - v₂)⟩ ⟨(v₂ + 1), (v₂ + 1), 1, 0⟩
      ⟨⟨3, 0, [(-(1 : K))]⟩, ⟨3, -1, [((c₂) / ((24 : K))), (((-(3 : K) * (v₁ : K) * c₁ * c₂ - (5 : K) * (v₂ : K) * c₁ * c₂ - (5 : K) * c₁ * c₂)) / ((9 : K))), ((((36 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₂ + (120 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₂ + (84 : K) * (v₁ : K) * c₁ * c₁ * c₂ + (140 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₂ + (220 : K) * (v₂ : K) * c₁ * c₁ * c₂ + (8 : K) * c₁ * c₁ * c₂)) / ((27 : K)))]⟩, ⟨3, 1, [(((-(8 : K) * c₁)) / (c₂ * c₂))]⟩, ⟨3, 0, [((c₁) / ((3 : K) * c₂)), (((-(24 : K) * (v₁ : K) * c₁ * c₁ - (40 : K) * (v₂ : K) * c₁ * c₁ - (64 : K) * c₁ * c₁)) / ((9 : K) * c₂)), ((((288 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ + (960 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ + (1248 : K) * (v₁ : K) * c₁ * c₁ * c₁ + (1120 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ + (2720 : K) * (v₂ : K) * c₁ * c₁ * c₁ + (1600 : K) * c₁ * c₁ * c₁)) / ((27 : K) * c₂))]⟩⟩
      ⟨⟨3, 0, [(-(1 : K))]⟩, ⟨3, -1, [((c₂) / ((432 : K))), (((-(641 : K) * (v₁ : K) * c₁ * c₂ - (556 : K) * (v₂ : K) * c₁ * c₂ - (765 : K) * c₁ * c₂)) / ((6912 : K))), ((((226217 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₂ + (359528 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₂ + (350386 : K) * (v₁ : K) * c₁ * c₁ * c₂ + (200432 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₂ + (388712 : K) * (v₂ : K) * c₁ * c₁ * c₂ - (47079 : K) * c₁ * c₁ * c₂)) / ((110592 : K)))]⟩, ⟨3, 1, [(((-(54 : K) * c₁)) / (c₂ * c₂))]⟩, ⟨3, 0, [((c₁) / ((8 : K) * c₂)), (((-(641 : K) * (v₁ : K) * c₁ * c₁ - (556 : K) * (v₂ : K) * c₁ * c₁ - (1197 : K) * c₁ * c₁)) / ((128 : K) * c₂)), ((((226217 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ + (359528 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ + (627298 : K) * (v₁ : K) * c₁ * c₁ * c₁ + (200432 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ + (628904 : K) * (v₂ : K) * c₁ * c₁ * c₁ + (470025 : K) * c₁ * c₁ * c₁)) / ((2048 : K) * c₂))]⟩⟩
      ⟨⟨3, 0, [(-(2 : K))]⟩, ⟨3, 1, [(-(3 : K) * c₁)]⟩, ⟨4, 0, [(((2 : K)) / (c₂))]⟩, ⟨4, 1, [((((3 : K) * c₁)) / (c₂))]⟩⟩
      ⟨0, (v₁ + 1), (-v₂), (v₁ - v₂)⟩ ⟨0, (v₁ + v₂ + 2), (-2 * v₂ - 1), (v₁ - v₂)⟩ ⟨(v₂ + 1), (v₂ + 1), 1, 0⟩
      ⟨⟨3, 0, [(((-c₁)) / ((3 : K) * c₂)), ((((24 : K) * (v₁ : K) * c₁ * c₁ + (40 : K) * (v₂ : K) * c₁ * c₁ + (64 : K) * c₁ * c₁)) / ((9 : K) * c₂)), (((-(288 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ - (960 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ - (1248 : K) * (v₁ : K) * c₁ * c₁ * c₁ - (1120 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ - (2720 : K) * (v₂ : K) * c₁ * c₁ * c₁ - (1600 : K) * c₁ * c₁ * c₁)) / ((27 : K) * c₂))]⟩,
       ⟨3, 0, [(((-c₁)) / ((8 : K) * c₂)), ((((641 : K) * (v₁ : K) * c₁ * c₁ + (556 : K) * (v₂ : K) * c₁ * c₁ + (1197 : K) * c₁ * c₁)) / ((128 : K) * c₂)), (((-(226217 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ - (359528 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ - (627298 : K) * (v₁ : K) * c₁ * c₁ * c₁ - (200432 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ - (628904 : K) * (v₂ : K) * c₁ * c₁ * c₁ - (470025 : K) * c₁ * c₁ * c₁)) / ((2048 : K) * c₂))]⟩,
       ⟨3, 1, [(((-(6 : K) * c₁)) / (c₂))]⟩,
       ⟨3, 0, [(1 : K)]⟩,
       ⟨3, 1, [((((16 : K) * c₁)) / (c₂ * c₂)), (((-(162 : K) * c₁ * c₁)) / (c₂ * c₂))]⟩,
       ⟨3, 2, [((((162 : K) * c₁ * c₁)) / (c₂ * c₂ * c₂))]⟩,
       ⟨3, 0, [((((2 : K) * c₁)) / ((3 : K) * c₂ * c₂)), (((-(192 : K) * (v₁ : K) * c₁ * c₁ - (320 : K) * (v₂ : K) * c₁ * c₁ - (755 : K) * c₁ * c₁)) / ((36 : K) * c₂ * c₂)), ((((576 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ + (1920 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ + (3954 : K) * (v₁ : K) * c₁ * c₁ * c₁ + (2240 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ + (7870 : K) * (v₂ : K) * c₁ * c₁ * c₁ + (5630 : K) * c₁ * c₁ * c₁)) / ((27 : K) * c₂ * c₂))]⟩,
       ⟨3, 1, [((((3 : K) * c₁ * c₁)) / ((8 : K) * c₂ * c₂)), (((-(1923 : K) * (v₁ : K) * c₁ * c₁ * c₁ - (1668 : K) * (v₂ : K) * c₁ * c₁ * c₁ - (3591 : K) * c₁ * c₁ * c₁)) / ((128 : K) * c₂ * c₂)), ((((678651 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ + (1078584 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (1881894 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ + (601296 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (1886712 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (1410075 : K) * c₁ * c₁ * c₁ * c₁)) / ((2048 : K) * c₂ * c₂))]⟩,
       ⟨3, 0, [(((-(2 : K) * c₁)) / ((3 : K) * c₂)), ((((48 : K) * (v₁ : K) * c₁ * c₁ + (80 : K) * (v₂ : K) * c₁ * c₁ + (128 : K) * c₁ * c₁)) / ((9 : K) * c₂)), (((-(576 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ - (1920 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ - (2496 : K) * (v₁ : K) * c₁ * c₁ * c₁ - (2240 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ - (5440 : K) * (v₂ : K) * c₁ * c₁ * c₁ - (3200 : K) * c₁ * c₁ * c₁)) / ((27 : K) * c₂))]⟩,
       ⟨3, 1, [(((-c₁ * c₁ * c₁)) / ((4 : K) * c₂ * c₂ * c₂)), ((((2307 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ + (2308 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (4615 : K) * c₁ * c₁ * c₁ * c₁)) / ((192 : K) * c₂ * c₂ * c₂)), (((-(2848113 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (5352744 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (9313266 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (3158128 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (10362728 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (8317009 : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / ((9216 : K) * c₂ * c₂ * c₂))]⟩,
       ⟨3, 0, [(((-c₁ * c₁)) / ((64 : K) * c₂)), ((((2307 : K) * (v₁ : K) * c₁ * c₁ * c₁ + (2308 : K) * (v₂ : K) * c₁ * c₁ * c₁ + (4231 : K) * c₁ * c₁ * c₁)) / ((3072 : K) * c₂)), (((-(2848113 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ - (5352744 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (8427378 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ - (3158128 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (9476456 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (6544849 : K) * c₁ * c₁ * c₁ * c₁)) / ((147456 : K) * c₂))]⟩,
       ⟨3, 1, [(((-(3 : K) * c₁ * c₁)) / ((8 : K) * c₂)), ((((1923 : K) * (v₁ : K) * c₁ * c₁ * c₁ + (1668 : K) * (v₂ : K) * c₁ * c₁ * c₁ + (3591 : K) * c₁ * c₁ * c₁)) / ((128 : K) * c₂)), (((-(678651 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ - (1078584 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (1881894 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ - (601296 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (1886712 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (1410075 : K) * c₁ * c₁ * c₁ * c₁)) / ((2048 : K) * c₂))]⟩,
       ⟨3, -1, [((c₁) / ((648 : K))), (((-(2307 : K) * (v₁ : K) * c₁ * c₁ - (2308 : K) * (v₂ : K) * c₁ * c₁ - (2833 : K) * c₁ * c₁)) / ((31104 : K))), ((((2848113 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ + (5352744 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ + (5202192 : K) * (v₁ : K) * c₁ * c₁ * c₁ + (3158128 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ + (6249872 : K) * (v₂ : K) * c₁ * c₁ * c₁ + (279703 : K) * c₁ * c₁ * c₁)) / ((1492992 : K)))]⟩,
       ⟨3, 1, [(((-c₁ * c₁ * c₁)) / ((4 : K) * c₂ * c₂ * c₂)), ((((2307 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ + (2308 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (4615 : K) * c₁ * c₁ * c₁ * c₁)) / ((192 : K) * c₂ * c₂ * c₂)), (((-(2848113 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (5352744 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (9313266 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (3158128 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (10362728 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (8317009 : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / ((9216 : K) * c₂ * c₂ * c₂))]⟩,
       ⟨3, -1, [(((-c₂)) / ((24 : K))), ((((3 : K) * (v₁ : K) * c₁ * c₂ + (5 : K) * (v₂ : K) * c₁ * c₂ + (5 : K) * c₁ * c₂)) / ((9 : K))), (((-(36 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₂ - (120 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₂ - (84 : K) * (v₁ : K) * c₁ * c₁ * c₂ - (140 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₂ - (220 : K) * (v₂ : K) * c₁ * c₁ * c₂ - (8 : K) * c₁ * c₁ * c₂)) / ((27 : K)))]⟩,
       ⟨3, 0, [(((-(2 : K) * c₁)) / ((3 : K) * c₂)), ((((48 : K) * (v₁ : K) * c₁ * c₁ + (80 : K) * (v₂ : K) * c₁ * c₁ + (128 : K) * c₁ * c₁)) / ((9 : K) * c₂)), (((-(576 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ - (1920 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ - (2496 : K) * (v₁ : K) * c₁ * c₁ * c₁ - (2240 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ - (5440 : K) * (v₂ : K) * c₁ * c₁ * c₁ - (3200 : K) * c₁ * c₁ * c₁)) / ((27 : K) * c₂))]⟩,
       ⟨3, -2, [(((c₂ * c₂ * c₂)) / ((162 : K) * c₁ * c₁)), ((((11 : K) * c₂ * c₂ * c₂)) / ((48 : K) * c₁)), (((c₂ * c₂ * c₂)) / ((2 : K)))]⟩,
       ⟨3, 1, [((((9 : K) * c₁)) / ((16 : K))), (((-(4617 : K) * (v₁ : K) * c₁ * c₁ - (3084 : K) * (v₂ : K) * c₁ * c₁ - (7701 : K) * c₁ * c₁)) / ((256 : K))), ((((1371249 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ + (1610280 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ + (2764530 : K) * (v₁ : K) * c₁ * c₁ * c₁ + (859248 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ + (2268264 : K) * (v₂ : K) * c₁ * c₁ * c₁ + (1192017 : K) * c₁ * c₁ * c₁)) / ((4096 : K)))]⟩,
       ⟨3, 0, [(1 : K), (((-(17 : K) * c₁)) / ((8 : K))), (-(81 : K) * c₁ * c₁)]⟩,
       ⟨3, 0, [(1 : K), ((((297 : K) * c₁)) / ((8 : K))), ((81 : K) * c₁ * c₁)]⟩,
       ⟨3, 0, [(1 : K), (((-(81 : K) * c₁)) / ((8 : K))), (-(81 : K) * c₁ * c₁)]⟩,
       ⟨2, 0, [c₁, (((-(17 : K) * (v₁ : K) * c₁ * c₁)) / ((8 : K)))]⟩,
       ⟨2, 0, [c₂, (((-(17 : K) * (v₂ : K) * c₁ * c₂)) / ((8 : K)))]⟩,
       ⟨3, 0, [(1 : K)]⟩,
       ⟨1, 0, [c₁]⟩,
       ⟨1, 0, [c₂]⟩,
       ⟨3, 0, [(1 : K)]⟩,
       ⟨1, 0, [c₁]⟩,
       ⟨3, 0, [c₂, (((-(81 : K) * (v₂ : K) * c₁ * c₂)) / ((8 : K))), ((((6561 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₂ - (16929 : K) * (v₂ : K) * c₁ * c₁ * c₂)) / ((128 : K)))]⟩,
       ⟨3, 0, [(1 : K)]⟩,
       ⟨2, 1, [((((16 : K) * c₁ * c₁)) / (c₂ * c₂)), (((-(34 : K) * (v₁ : K) * c₁ * c₁ * c₁ - (162 : K) * c₁ * c₁ * c₁)) / (c₂ * c₂))]⟩,
       ⟨3, 0, [(1 : K), ((((16 : K) * c₁)) / (c₂)), (((-(34 : K) * (v₂ : K) * c₁ * c₁ - (162 : K) * c₁ * c₁)) / (c₂))]⟩,
       ⟨3, 0, [((((2 : K) * c₁)) / ((3 : K) * c₂)), (((-(48 : K) * (v₁ : K) * c₁ * c₁ * c₂ - (80 : K) * (v₂ : K) * c₁ * c₁ * c₂ - (128 : K) * c₁ * c₁ * c₂ + (96 : K) * c₁ * c₁)) / ((9 : K) * c₂ * c₂)), ((((576 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₂ + (1920 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂ + (2496 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₂ - (2304 : K) * (v₁ : K) * c₁ * c₁ * c₁ + (2240 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂ + (5440 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂ - (4452 : K) * (v₂ : K) * c₁ * c₁ * c₁ + (3200 : K) * c₁ * c₁ * c₁ * c₂ - (9060 : K) * c₁ * c₁ * c₁)) / ((27 : K) * c₂ * c₂))]⟩,
       ⟨1, 2, [((((162 : K) * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂))]⟩,
       ⟨3, 0, [(1 : K)]⟩,
       ⟨3, 1, [((((3 : K) * c₁ * c₁)) / ((8 : K) * c₂ * c₂)), (((-(1923 : K) * (v₁ : K) * c₁ * c₁ * c₁ - (1668 : K) * (v₂ : K) * c₁ * c₁ * c₁ - (3591 : K) * c₁ * c₁ * c₁)) / ((128 : K) * c₂ * c₂)), ((((678651 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ + (1078584 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (1881894 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ + (601296 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (1886712 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (1410075 : K) * c₁ * c₁ * c₁ * c₁)) / ((2048 : K) * c₂ * c₂))]⟩,
       ⟨3, 1, [(((c₁ * c₁ * c₁)) / ((4 : K) * c₂ * c₂ * c₂)), (((-(2307 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ - (2794 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (5101 : K) * c₁ * c₁ * c₁ * c₁)) / ((192 : K) * c₂ * c₂ * c₂)), ((((2848113 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (6473946 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (10434468 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (4397914 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (13658780 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (10373275 : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / ((9216 : K) * c₂ * c₂ * c₂))]⟩,
       ⟨1, 1, [((((3 : K) * c₁ * c₁)) / ((8 : K) * c₂ * c₂))]⟩,
       ⟨3, 1, [(((-c₁ * c₁ * c₁)) / ((4 : K) * c₂ * c₂ * c₂)), ((((2307 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ + (2794 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (5101 : K) * c₁ * c₁ * c₁ * c₁)) / ((192 : K) * c₂ * c₂ * c₂)), (((-(2848113 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (6473946 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (10434468 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (4397914 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (13658780 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (10373275 : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / ((9216 : K) * c₂ * c₂ * c₂))]⟩,
       ⟨2, 2, [((((4 : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂ * c₂ * c₂)), (((-(2409 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (2794 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (5587 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / ((12 : K) * c₂ * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 2, [((((4 : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨2, 2, [(((-(8 : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / ((3 : K) * c₂ * c₂ * c₂ * c₂ * c₂)), ((((2691 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (3536 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (6611 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / ((18 : K) * c₂ * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨3, 1, [(((-c₁ * c₁ * c₁)) / ((4 : K) * c₂ * c₂ * c₂)), ((((2307 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ + (2308 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (4615 : K) * c₁ * c₁ * c₁ * c₁)) / ((192 : K) * c₂ * c₂ * c₂)), (((-(2848113 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (5352744 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (9313266 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (3158128 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (10362728 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (8317009 : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / ((9216 : K) * c₂ * c₂ * c₂))]⟩,
       ⟨2, 2, [((((4 : K) * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂ * c₂)), (((-(2307 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (2410 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (5101 : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / ((12 : K) * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 0, [(-(1 : K))]⟩,
       ⟨2, 0, [(((2 : K)) / ((3 : K))), (((-(141 : K) * (v₁ : K) * c₁ - (371 : K) * (v₂ : K) * c₁ - (512 : K) * c₁)) / ((36 : K)))]⟩,
       ⟨2, 0, [(((-c₂)) / (c₁)), (((-(17 : K) * (v₁ : K) * c₂ - (64 : K) * (v₂ : K) * c₂ - (81 : K) * c₂)) / ((8 : K)))]⟩,
       ⟨1, 0, [(-(1 : K))]⟩,
       ⟨1, 0, [(((3 : K)) / ((2 : K)))]⟩,
       ⟨1, 0, [(((-c₁)) / (c₂))]⟩,
       ⟨⟨1, 0, [(-(1 : K))]⟩, ⟨1, -1, [(((-c₂)) / ((16 : K)))]⟩, ⟨1, 1, [(((-(16 : K) * c₁)) / (c₂ * c₂))]⟩, ⟨1, 0, [(((-c₁)) / (c₂))]⟩⟩,
       ⟨⟨1, 0, [(-(1 : K))]⟩, ⟨1, -2, [(((c₂ * c₂)) / ((162 : K) * c₁))]⟩, ⟨1, 2, [((((162 : K) * c₁ * c₁)) / (c₂ * c₂ * c₂))]⟩, ⟨1, 0, [(((-c₁)) / (c₂))]⟩⟩,
       ⟨⟨2, 0, [(((2 : K)) / ((3 : K))), (((-(141 : K) * (v₁ : K) * c₁ - (371 : K) * (v₂ : K) * c₁ - (512 : K) * c₁)) / ((36 : K)))]⟩, ⟨2, 1, [((((3 : K) * c₁)) / ((8 : K))), (((-(1821 : K) * (v₁ : K) * c₁ * c₁ - (1770 : K) * (v₂ : K) * c₁ * c₁ - (3591 : K) * c₁ * c₁)) / ((128 : K)))]⟩, ⟨2, 0, [(((-(2 : K))) / ((3 : K) * c₂)), ((((141 : K) * (v₁ : K) * c₁ + (128 : K) * (v₂ : K) * c₁ + (512 : K) * c₁)) / ((36 : K) * c₂))]⟩, ⟨2, 1, [(((-(3 : K) * c₁)) / ((8 : K) * c₂)), ((((1821 : K) * (v₁ : K) * c₁ * c₁ + (1284 : K) * (v₂ : K) * c₁ * c₁ + (3105 : K) * c₁ * c₁)) / ((128 : K) * c₂))]⟩⟩⟩ := by
  dsimp (config := { zeta := true, beta := true, iota := true, proj := true }) only [B1StepStgCond]
  try generalize h__d1 : (((13 : K) * (v₁ : K)) - ((16 : K) * (v₂ : K)) - (3 : K)) = d__1 at *
  try generalize h__d2 : (((2 : K) * (v₁ : K)) - (v₂ : K) + (1 : K)) = d__2 at *
  refine ⟨⟨by omega, by omega, by omega, by omega, by omega, by omega,
      by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
      by omega, by omega, by omega, by omega⟩,
     ⟨by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero ((by norm_num : (16 : K) ≠ 0)) hc1) (mul_ne_zero (hc2) hc2))⟩, by b1_jp,
      (by b1_om), by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero ((by norm_num : (2 : K) ≠ 0)) hc1) (mul_ne_zero (mul_ne_zero ((by norm_num : (3 : K) ≠ 0)) hc2) hc2))⟩, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero (hc1) ((by norm_num : (648 : K) ≠ 0)))⟩, by b1_jp,
      (by b1_om), by b1_jp⟩,
     ⟨⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-1 : K) ≠ 0)) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (4 : K) ≠ 0)) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-1 : K) ≠ 0)) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (4 : K) ≠ 0)) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-1 : K) ≠ 0)) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (4 : K) ≠ 0)) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero ((by norm_num : (-2 : K) ≠ 0)) hc1) (mul_ne_zero ((by norm_num : (3 : K) ≠ 0)) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero ((by norm_num : (-2 : K) ≠ 0)) hc1) (mul_ne_zero ((by norm_num : (3 : K) ≠ 0)) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      by b1_jp,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (3 : K) ≠ 0)) hc1) hc1) (mul_ne_zero (mul_ne_zero ((by norm_num : (8 : K) ≠ 0)) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩⟩,
     ⟨by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev⟩,
     ⟨by b1_jp, ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (by norm_num : (1 : K) ≠ 0)⟩, by b1_jp, by b1_jp,
      by b1_jp, (by b1_om), by b1_jp,
      by b1_jp, by b1_jp, (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_zto, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-8 : K) ≠ 0)) hc1) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (3 : K) ≠ 0)) hc2) hc2) hc2) hc2) hc2))⟩, by b1_jp,
      (by b1_om), by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_zto, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (4 : K) ≠ 0)) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2) hc2))⟩, by b1_jp⟩,
     ⟨⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-4 : K) ≠ 0)) hc1) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-4 : K) ≠ 0)) hc1) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-4 : K) ≠ 0)) hc1) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (by norm_num : (-1 : K) ≠ 0), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero ((by norm_num : (2 : K) ≠ 0)) ((by norm_num : (3 : K) ≠ 0))), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero ((by norm_num : (-1 : K) ≠ 0)) hc2) (hc1)), by b1_om, by b1_om, by b1_eq⟩,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp⟩⟩

set_option linter.unusedVariables false in
set_option maxHeartbeats 1200000 in
private theorem c3b_gt_L3_cond {K : Type u} [Field K] [CharZero K]
    (v₁ v₂ v₃ : ℤ) {c₁ c₂ : K}
    (hc1 : c₁ ≠ 0) (hc2 : c₂ ≠ 0)
    (hv1 : 0 ≤ v₁)
    (hv2 : v₂ ≤ -2)
    (hv3 : v₃ = 0)
    (hcmp : 0 < v₁ + v₂ + 2)
    (hv_nz1 : (((13 : K) * (v₁ : K)) - ((16 : K) * (v₂ : K)) - (3 : K)) ≠ 0)
    (hv_nz2 : (((2 : K) * (v₁ : K)) - (v₂ : K) + (1 : K)) ≠ 0) :
    B1StepStgCond ⟨.XE (.TL), .XR, .XE (.TL), .XL, .XL, .XE (.TR), .XL, .XL, .XR, .XL, .XL, .XR, .XE (.TE 1), .XR, .XL, .XR⟩ (v₁) (v₂) (0) c₁ c₂
      ⟨(-v₁ - 1), (-v₁ - 1), (-v₁ - v₂ - 1), (-v₁ - v₂ - 2)⟩ ⟨0, (-v₁ - 1), (-v₂), (-v₁ - v₂ - 2)⟩ ⟨(v₂ + 1), (v₂ + 1), 1, 0⟩
      ⟨⟨2, 1, [(-(3 : K)), (-(24 : K) * (v₁ : K) * c₁ - (16 : K) * (v₂ : K) * c₁ - (40 : K) * c₁)]⟩, ⟨2, 2, [(-(6 : K) * c₁), (-(48 : K) * (v₁ : K) * c₁ * c₁ - (32 : K) * (v₂ : K) * c₁ * c₁ - (80 : K) * c₁ * c₁)]⟩, ⟨2, 1, [(((3 : K)) / (c₂)), ((((24 : K) * (v₁ : K) * c₁ + (40 : K) * (v₂ : K) * c₁ + (40 : K) * c₁)) / (c₂))]⟩, ⟨2, 2, [((((6 : K) * c₁)) / (c₂)), ((((48 : K) * (v₁ : K) * c₁ * c₁ + (80 : K) * (v₂ : K) * c₁ * c₁ + (128 : K) * c₁ * c₁)) / (c₂))]⟩⟩
      ⟨⟨2, 0, [(((-(19 : K))) / ((3 : K))), (((-(1539 : K) * (v₁ : K) * c₁ - (116 : K) * (v₂ : K) * c₁ - (1655 : K) * c₁)) / ((9 : K)))]⟩, ⟨2, 2, [(((-(57 : K) * c₁)) / ((2 : K))), (((-(1995 : K) * (v₁ : K) * c₁ * c₁ - (420 : K) * (v₂ : K) * c₁ * c₁ - (2415 : K) * c₁ * c₁)) / ((2 : K)))]⟩, ⟨2, 0, [(((16 : K)) / ((3 : K) * c₂)), ((((1539 : K) * (v₁ : K) * c₁ + (1412 : K) * (v₂ : K) * c₁ + (1655 : K) * c₁)) / ((9 : K) * c₂))]⟩, ⟨2, 2, [((((24 : K) * c₁)) / (c₂)), ((((1923 : K) * (v₁ : K) * c₁ * c₁ + (1668 : K) * (v₂ : K) * c₁ * c₁ + (3591 : K) * c₁ * c₁)) / ((2 : K) * c₂))]⟩⟩
      ⟨⟨2, 0, [(((2 : K)) / ((3 : K))), (((-(141 : K) * (v₁ : K) * c₁ - (371 : K) * (v₂ : K) * c₁ - (512 : K) * c₁)) / ((36 : K)))]⟩, ⟨2, 1, [((((3 : K) * c₁)) / ((8 : K))), (((-(1821 : K) * (v₁ : K) * c₁ * c₁ - (1770 : K) * (v₂ : K) * c₁ * c₁ - (3591 : K) * c₁ * c₁)) / ((128 : K)))]⟩, ⟨2, 0, [(((-(2 : K))) / ((3 : K) * c₂)), ((((141 : K) * (v₁ : K) * c₁ + (128 : K) * (v₂ : K) * c₁ + (512 : K) * c₁)) / ((36 : K) * c₂))]⟩, ⟨2, 1, [(((-(3 : K) * c₁)) / ((8 : K) * c₂)), ((((1821 : K) * (v₁ : K) * c₁ * c₁ + (1284 : K) * (v₂ : K) * c₁ * c₁ + (3105 : K) * c₁ * c₁)) / ((128 : K) * c₂))]⟩⟩
      ⟨0, (v₁ - v₂), 1, (v₁ - v₂)⟩ ⟨(-v₁ - 1), (v₁ + 1), (-v₁ - v₂ - 1), (v₁ - v₂)⟩ ⟨(-2 * v₁ + v₂ - 1), (-2 * v₁ + v₂ - 1), (-2 * v₁ - 1), (-2 * v₁ - 2)⟩
      ⟨⟨2, 3, [(((-(18 : K) * c₁)) / (c₂)), (((-(288 : K) * (v₁ : K) * c₁ * c₁ - (336 : K) * (v₂ : K) * c₁ * c₁ - (624 : K) * c₁ * c₁)) / (c₂))]⟩,
       ⟨2, 2, [(((-(152 : K) * c₁)) / (c₂)), (((-(61161 : K) * (v₁ : K) * c₁ * c₁ - (33548 : K) * (v₂ : K) * c₁ * c₁ - (94709 : K) * c₁ * c₁)) / ((6 : K) * c₂))]⟩,
       ⟨2, 1, [(((-c₁)) / ((4 : K) * c₂)), ((((2103 : K) * (v₁ : K) * c₁ * c₁ + (2026 : K) * (v₂ : K) * c₁ * c₁ + (4129 : K) * c₁ * c₁)) / ((192 : K) * c₂))]⟩,
       ⟨2, 1, [(19 : K), ((665 : K) * (v₁ : K) * c₁ + (140 : K) * (v₂ : K) * c₁ + (805 : K) * c₁)]⟩,
       ⟨2, 1, [(((2 : K)) / (c₂)), ((((17 : K) * (v₁ : K) * c₁ - (17 : K) * (v₂ : K) * c₁ - (88 : K) * c₁)) / ((4 : K) * c₂))]⟩,
       ⟨2, 2, [((((6 : K) * c₁)) / (c₂ * c₂)), ((((51 : K) * (v₁ : K) * c₁ * c₁ + (192 : K) * (v₂ : K) * c₁ * c₁ - (405 : K) * c₁ * c₁)) / ((4 : K) * c₂ * c₂))]⟩,
       ⟨2, 2, [(((-(4 : K) * c₁)) / (c₂ * c₂)), (((-(17 : K) * (v₁ : K) * c₁ * c₁ - (64 : K) * (v₂ : K) * c₁ * c₁ + (24 : K) * c₁ * c₁)) / ((2 : K) * c₂ * c₂))]⟩,
       ⟨2, 3, [(((-(9 : K) * c₁ * c₁)) / (c₂ * c₂)), (((-(153 : K) * (v₁ : K) * c₁ * c₁ * c₁ - (576 : K) * (v₂ : K) * c₁ * c₁ * c₁ - (729 : K) * c₁ * c₁ * c₁)) / ((8 : K) * c₂ * c₂))]⟩,
       ⟨2, 3, [((((76 : K) * c₁)) / (c₂)), ((((5643 : K) * (v₁ : K) * c₁ * c₁ + (797 : K) * (v₂ : K) * c₁ * c₁ + (6440 : K) * c₁ * c₁)) / ((2 : K) * c₂))]⟩,
       ⟨2, 5, [(((-(36 : K) * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂)), (((-(306 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ - (423 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (729 : K) * c₁ * c₁ * c₁ * c₁)) / ((2 : K) * c₂ * c₂ * c₂))]⟩,
       ⟨2, 5, [(((-(342 : K) * c₁ * c₁ * c₁)) / (c₂ * c₂)), (((-(50787 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ - (21024 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (71811 : K) * c₁ * c₁ * c₁ * c₁)) / ((4 : K) * c₂ * c₂))]⟩,
       ⟨2, 4, [((((171 : K) * c₁ * c₁)) / (c₂)), ((((50787 : K) * (v₁ : K) * c₁ * c₁ * c₁ + (7173 : K) * (v₂ : K) * c₁ * c₁ * c₁ + (57960 : K) * c₁ * c₁ * c₁)) / ((8 : K) * c₂))]⟩,
       ⟨2, 4, [((((114 : K) * c₁ * c₁)) / (c₂)), ((((16929 : K) * (v₁ : K) * c₁ * c₁ * c₁ + (2391 : K) * (v₂ : K) * c₁ * c₁ * c₁ + (20688 : K) * c₁ * c₁ * c₁)) / ((4 : K) * c₂))]⟩,
       ⟨2, 6, [(((-(684 : K) * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂)), (((-(53694 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ - (18117 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (71811 : K) * c₁ * c₁ * c₁ * c₁)) / ((2 : K) * c₂ * c₂ * c₂))]⟩,
       ⟨2, 2, [((38 : K) * c₁), ((1330 : K) * (v₁ : K) * c₁ * c₁ + (280 : K) * (v₂ : K) * c₁ * c₁ + (1610 : K) * c₁ * c₁)]⟩,
       ⟨2, 2, [((((4 : K) * c₁)) / (c₂)), ((((17 : K) * (v₁ : K) * c₁ * c₁ - (17 : K) * (v₂ : K) * c₁ * c₁)) / ((2 : K) * c₂))]⟩,
       ⟨2, -2, [(((c₂ * c₂)) / ((6 : K) * c₁)), (((-(17 : K) * (v₁ : K) * c₂ * c₂ - (64 : K) * (v₂ : K) * c₂ * c₂ - (57 : K) * c₂ * c₂)) / ((48 : K)))]⟩,
       ⟨2, 1, [((((9 : K) * c₁)) / ((4 : K)))]⟩,
       ⟨2, 0, [(1 : K), (-(11 : K) * c₁)]⟩,
       ⟨2, 0, [(1 : K), (-(24 : K) * c₁)]⟩,
       ⟨2, 0, [(1 : K), (((-(105 : K) * c₁)) / ((8 : K)))]⟩,
       ⟨2, 0, [c₁, (-(11 : K) * (v₁ : K) * c₁ * c₁)]⟩,
       ⟨2, 0, [c₂, (-(11 : K) * (v₂ : K) * c₁ * c₂)]⟩,
       ⟨1, 0, [(1 : K)]⟩,
       ⟨2, 0, [c₁, (-(24 : K) * (v₁ : K) * c₁ * c₁)]⟩,
       ⟨2, 0, [c₂, (-(24 : K) * (v₂ : K) * c₁ * c₂)]⟩,
       ⟨1, 0, [(1 : K)]⟩,
       ⟨1, 0, [c₁]⟩,
       ⟨2, 0, [c₂, (((-(105 : K) * (v₂ : K) * c₁ * c₂)) / ((8 : K)))]⟩,
       ⟨2, 0, [(1 : K)]⟩,
       ⟨2, 1, [((((2 : K) * c₁)) / (c₂)), (((-(71 : K) * (v₁ : K) * c₁ * c₁ - (17 : K) * (v₂ : K) * c₁ * c₁ - (88 : K) * c₁ * c₁)) / ((4 : K) * c₂))]⟩,
       ⟨2, 1, [(2 : K), ((((17 : K) * (v₁ : K) * c₁ - (105 : K) * (v₂ : K) * c₁ - (88 : K) * c₁)) / ((4 : K)))]⟩,
       ⟨2, 3, [(((-(8 : K) * c₁)) / (c₂)), (((-(34 : K) * (v₁ : K) * c₁ * c₁ + (122 : K) * (v₂ : K) * c₁ * c₁ + (88 : K) * c₁ * c₁)) / (c₂))]⟩,
       ⟨2, 2, [((((6 : K) * c₁ * c₁)) / (c₂ * c₂)), (((-(525 : K) * (v₁ : K) * c₁ * c₁ * c₁ + (192 : K) * (v₂ : K) * c₁ * c₁ * c₁ - (405 : K) * c₁ * c₁ * c₁)) / ((4 : K) * c₂ * c₂))]⟩,
       ⟨2, 2, [((((6 : K) * c₁)) / (c₂)), ((((51 : K) * (v₁ : K) * c₁ * c₁ - (384 : K) * (v₂ : K) * c₁ * c₁ - (405 : K) * c₁ * c₁)) / ((4 : K) * c₂))]⟩,
       ⟨2, 3, [(((-(9 : K) * c₁ * c₁)) / (c₂ * c₂)), (((-(153 : K) * (v₁ : K) * c₁ * c₁ * c₁ - (576 : K) * (v₂ : K) * c₁ * c₁ * c₁ - (729 : K) * c₁ * c₁ * c₁)) / ((8 : K) * c₂ * c₂))]⟩,
       ⟨2, 5, [((((36 : K) * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂)), ((((306 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ + (207 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (513 : K) * c₁ * c₁ * c₁ * c₁)) / ((2 : K) * c₂ * c₂ * c₂))]⟩,
       ⟨1, 3, [(((-(9 : K) * c₁ * c₁)) / (c₂ * c₂))]⟩,
       ⟨2, 7, [(((-(216 : K) * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂ * c₂)), (((-(1377 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (2835 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (2106 : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 6, [((((72 : K) * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 9, [((((5616 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (6912 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (1296 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 8, [((((288 : K) * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 7, [(((-(216 : K) * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 6, [((((72 : K) * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂))]⟩,
       ⟨1, 3, [(((-(78 : K) * (v₁ : K) * c₁ * c₁ + (96 : K) * (v₂ : K) * c₁ * c₁ + (18 : K) * c₁ * c₁)) / (c₂))]⟩,
       ⟨1, 2, [(-(4 : K))]⟩,
       ⟨1, 0, [(((-c₂)) / (c₁))]⟩,
       ⟨1, -3, [(((-c₂)) / ((6 : K) * c₁ * c₁ * (((13 : K) * (v₁ : K)) - ((16 : K) * (v₂ : K)) - (3 : K))))]⟩,
       ⟨1, -2, [(((-(1 : K))) / ((4 : K)))]⟩,
       ⟨1, 0, [(((-c₁)) / (c₂))]⟩,
       ⟨⟨1, -2, [(((-(19 : K) * c₂)) / ((6 : K) * c₁ * c₁ * (((13 : K) * (v₁ : K)) - ((16 : K) * (v₂ : K)) - (3 : K))))]⟩, ⟨1, 0, [(((-(19 : K) * c₁)) / ((2 : K)))]⟩, ⟨1, -2, [(((-(1 : K))) / ((3 : K) * c₁ * c₁ * (((13 : K) * (v₁ : K)) - ((16 : K) * (v₂ : K)) - (3 : K))))]⟩, ⟨1, 0, [(((-c₁)) / (c₂))]⟩⟩,
       ⟨⟨1, 3, [(((-(78 : K) * (v₁ : K) * c₁ * c₁ + (96 : K) * (v₂ : K) * c₁ * c₁ + (18 : K) * c₁ * c₁)) / (c₂))]⟩, ⟨1, 1, [((13 : K) * (v₁ : K) * c₁ * c₁ - (16 : K) * (v₂ : K) * c₁ * c₁ - (3 : K) * c₁ * c₁)]⟩, ⟨1, 2, [((((6 : K) * c₁)) / (c₂ * c₂))]⟩, ⟨1, 0, [(((-c₁)) / (c₂))]⟩⟩,
       ⟨⟨1, 2, [(-(4 : K))]⟩, ⟨1, 3, [(-(9 : K) * c₁)]⟩, ⟨1, 2, [(((4 : K)) / (c₂))]⟩, ⟨1, 3, [((((9 : K) * c₁)) / (c₂))]⟩⟩⟩ := by
  dsimp (config := { zeta := true, beta := true, iota := true, proj := true }) only [B1StepStgCond]
  try generalize h__d1 : (((13 : K) * (v₁ : K)) - ((16 : K) * (v₂ : K)) - (3 : K)) = d__1 at *
  try generalize h__d2 : (((2 : K) * (v₁ : K)) - (v₂ : K) + (1 : K)) = d__2 at *
  refine ⟨⟨by omega, by omega, by omega, by omega, by omega, by omega,
      by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
      by omega, by omega, by omega, by omega⟩,
     ⟨by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero ((by norm_num : (2 : K) ≠ 0)) (hc2))⟩, by b1_jp,
      (by b1_om), by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero ((by norm_num : (-4 : K) ≠ 0)) hc1) (mul_ne_zero (hc2) hc2))⟩, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (114 : K) ≠ 0)) hc1) hc1) (hc2))⟩, by b1_jp,
      (by b1_om), by b1_jp⟩,
     ⟨⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-684 : K) ≠ 0)) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-684 : K) ≠ 0)) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-684 : K) ≠ 0)) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero ((by norm_num : (76 : K) ≠ 0)) hc1) (hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero ((by norm_num : (76 : K) ≠ 0)) hc1) (hc2)), by b1_om, by b1_om, by b1_eq⟩,
      by b1_jp,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-9 : K) ≠ 0)) hc1) hc1) (mul_ne_zero (hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩⟩,
     ⟨by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev⟩,
     ⟨by b1_jp, (by b1_om), by b1_jp, by b1_jp,
      by b1_jp, (by b1_om), by b1_jp,
      by b1_jp, by b1_jp, (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_zto, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (432 : K) ≠ 0)) hc1) hc1) hc1) hc1) hc1) hc1) hv_nz1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2) hc2) hc2))⟩, by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp⟩,
     ⟨⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-72 : K) ≠ 0)) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-72 : K) ≠ 0)) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-72 : K) ≠ 0)) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-6 : K) ≠ 0)) hc1) hc1) hv_nz1) (hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (by norm_num : (-4 : K) ≠ 0), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero ((by norm_num : (-1 : K) ≠ 0)) hc2) (hc1)), by b1_om, by b1_om, by b1_eq⟩,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp⟩⟩

set_option linter.unusedVariables false in
set_option maxHeartbeats 1200000 in
private theorem c3b_gt_R0_cond {K : Type u} [Field K] [CharZero K]
    (v₁ v₂ v₃ : ℤ) {c₁ c₂ : K}
    (hc1 : c₁ ≠ 0) (hc2 : c₂ ≠ 0)
    (hv1 : 0 ≤ v₁)
    (hv2 : v₂ ≤ -2)
    (hv3 : v₃ = 0)
    (hcmp : 0 < v₁ + v₂ + 2)
    (hv_nz1 : (((13 : K) * (v₁ : K)) - ((16 : K) * (v₂ : K)) - (3 : K)) ≠ 0)
    (hv_nz2 : (((2 : K) * (v₁ : K)) - (v₂ : K) + (1 : K)) ≠ 0) :
    B1StepStgCond ⟨.XE (.TL), .XR, .XE (.TL), .XL, .XL, .XE (.TR), .XL, .XL, .XE (.TL), .XL, .XL, .XR, .XE (.TR), .XR, .XL, .XR⟩ (v₁) (v₂) (0) c₁ c₂
      ⟨0, 0, (-v₂), (-v₂ - 1)⟩ ⟨0, 0, (-v₂), (-v₂ - 1)⟩ ⟨(v₂ + 1), (v₂ + 1), 1, 0⟩
      ⟨⟨3, 0, [(-(2 : K))]⟩, ⟨3, 1, [(-(4 : K) * c₁)]⟩, ⟨4, 0, [(((1 : K)) / (c₂))]⟩, ⟨4, 1, [((((2 : K) * c₁)) / (c₂))]⟩⟩
      ⟨⟨3, 0, [(-(2 : K))]⟩, ⟨3, 1, [(-(6 : K) * c₁)]⟩, ⟨4, 0, [(((1 : K)) / (c₂))]⟩, ⟨4, 1, [((((3 : K) * c₁)) / (c₂))]⟩⟩
      ⟨⟨3, 0, [(-(2 : K))]⟩, ⟨3, 1, [(-(3 : K) * c₁)]⟩, ⟨4, 0, [(((2 : K)) / (c₂))]⟩, ⟨4, 1, [((((3 : K) * c₁)) / (c₂))]⟩⟩
      ⟨0, (v₁ - v₂), 1, (v₁ - v₂)⟩ ⟨0, (v₁ + 1), (-v₂), (v₁ - v₂)⟩ ⟨(-v₁ + v₂), (-v₁ + v₂), (-v₁), (-v₁ - 1)⟩
      ⟨⟨2, 1, [(((-(4 : K) * c₁)) / (c₂))]⟩,
       ⟨2, 1, [(((-(6 : K) * c₁)) / (c₂))]⟩,
       ⟨2, 1, [(((-(6 : K) * c₁)) / (c₂))]⟩,
       ⟨2, 0, [(4 : K)]⟩,
       ⟨2, 0, [(((-(2 : K))) / (c₂)), ((((6 : K) * c₁)) / (c₂))]⟩,
       ⟨2, 1, [(((-(6 : K) * c₁)) / (c₂ * c₂))]⟩,
       ⟨2, 1, [((((4 : K) * c₁)) / (c₂ * c₂)), (((-(12 : K) * c₁ * c₁)) / (c₂ * c₂))]⟩,
       ⟨2, 2, [((((9 : K) * c₁ * c₁)) / (c₂ * c₂))]⟩,
       ⟨2, 1, [(((-(16 : K) * c₁)) / (c₂))]⟩,
       ⟨2, 3, [(((-(36 : K) * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂))]⟩,
       ⟨2, 3, [((((72 : K) * c₁ * c₁ * c₁)) / (c₂ * c₂))]⟩,
       ⟨2, 2, [(((-(36 : K) * c₁ * c₁)) / (c₂))]⟩,
       ⟨2, 2, [(((-(24 : K) * c₁ * c₁)) / (c₂)), (((-(72 : K) * c₁ * c₁ * c₁)) / (c₂))]⟩,
       ⟨2, 3, [(((-(144 : K) * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂))]⟩,
       ⟨2, 1, [((8 : K) * c₁)]⟩,
       ⟨2, 1, [(((-(4 : K) * c₁)) / (c₂))]⟩,
       ⟨2, -1, [(((-c₂ * c₂)) / ((6 : K) * c₁)), (((-c₂ * c₂)) / ((2 : K)))]⟩,
       ⟨2, 1, [((((9 : K) * c₁)) / ((4 : K)))]⟩,
       ⟨2, 0, [(1 : K), (-(3 : K) * c₁)]⟩,
       ⟨2, 0, [(1 : K), ((3 : K) * c₁)]⟩,
       ⟨2, 0, [(1 : K), (-(3 : K) * c₁)]⟩,
       ⟨2, 0, [c₁, (-(3 : K) * (v₁ : K) * c₁ * c₁)]⟩,
       ⟨2, 0, [c₂, (-(3 : K) * (v₂ : K) * c₁ * c₂)]⟩,
       ⟨1, 0, [(1 : K)]⟩,
       ⟨1, 0, [c₁]⟩,
       ⟨1, 0, [c₂]⟩,
       ⟨2, 0, [(1 : K)]⟩,
       ⟨1, 0, [c₁]⟩,
       ⟨2, 0, [c₂, (-(3 : K) * (v₂ : K) * c₁ * c₂)]⟩,
       ⟨2, 0, [(1 : K)]⟩,
       ⟨2, 0, [(((-(2 : K) * c₁)) / (c₂)), ((((6 : K) * (v₁ : K) * c₁ * c₁ + (6 : K) * c₁ * c₁)) / (c₂))]⟩,
       ⟨2, 0, [(-(2 : K)), ((6 : K) * (v₂ : K) * c₁ + (6 : K) * c₁)]⟩,
       ⟨2, 1, [(((-(8 : K) * c₁)) / (c₂)), ((((24 : K) * (v₂ : K) * c₁ * c₁ + (24 : K) * c₁ * c₁)) / (c₂))]⟩,
       ⟨1, 1, [(((-(6 : K) * c₁ * c₁)) / (c₂ * c₂))]⟩,
       ⟨1, 0, [(1 : K)]⟩,
       ⟨2, 2, [((((9 : K) * c₁ * c₁)) / (c₂ * c₂))]⟩,
       ⟨2, 3, [((((36 : K) * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂)), (((-(108 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (108 : K) * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂))]⟩,
       ⟨1, 2, [((((9 : K) * c₁ * c₁)) / (c₂ * c₂))]⟩,
       ⟨1, 3, [(((-(36 : K) * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂))]⟩,
       ⟨2, 3, [(((-(72 : K) * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂ * c₂)), ((((216 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (216 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (432 : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 3, [(((-(72 : K) * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨2, 4, [((((288 : K) * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂ * c₂)), (((-(1728 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (1728 : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 3, [(((-(36 : K) * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂))]⟩,
       ⟨2, 3, [(((-(72 : K) * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂)), ((((216 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (216 : K) * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂))]⟩,
       ⟨1, 0, [(-(1 : K))]⟩,
       ⟨2, 1, [(4 : K), ((12 : K) * (v₁ : K) * c₁ - (12 : K) * (v₂ : K) * c₁)]⟩,
       ⟨2, 0, [(((-c₂)) / (c₁)), (-(3 : K) * (v₁ : K) * c₂ - (3 : K) * c₂)]⟩,
       ⟨1, 0, [(-(1 : K))]⟩,
       ⟨1, -1, [(((1 : K)) / ((4 : K)))]⟩,
       ⟨1, 0, [(((-c₁)) / (c₂))]⟩,
       ⟨⟨1, 0, [(-(4 : K))]⟩, ⟨1, 0, [((2 : K) * c₁)]⟩, ⟨1, 0, [(((2 : K)) / (c₂))]⟩, ⟨1, 0, [(((-c₁)) / (c₂))]⟩⟩,
       ⟨⟨1, 0, [(-(1 : K))]⟩, ⟨1, -1, [(((-c₂)) / ((6 : K)))]⟩, ⟨1, 1, [(((-(6 : K) * c₁)) / (c₂ * c₂))]⟩, ⟨1, 0, [(((-c₁)) / (c₂))]⟩⟩,
       ⟨⟨2, 1, [(4 : K), ((12 : K) * (v₁ : K) * c₁ - (12 : K) * (v₂ : K) * c₁)]⟩, ⟨2, 2, [((9 : K) * c₁), ((27 : K) * (v₁ : K) * c₁ * c₁ - (27 : K) * (v₂ : K) * c₁ * c₁)]⟩, ⟨2, 1, [(((-(4 : K))) / (c₂)), (((-(12 : K) * (v₁ : K) * c₁)) / (c₂))]⟩, ⟨2, 2, [(((-(9 : K) * c₁)) / (c₂)), (((-(27 : K) * (v₁ : K) * c₁ * c₁ - (27 : K) * c₁ * c₁)) / (c₂))]⟩⟩⟩ := by
  dsimp (config := { zeta := true, beta := true, iota := true, proj := true }) only [B1StepStgCond]
  try generalize h__d1 : (((13 : K) * (v₁ : K)) - ((16 : K) * (v₂ : K)) - (3 : K)) = d__1 at *
  try generalize h__d2 : (((2 : K) * (v₁ : K)) - (v₂ : K) + (1 : K)) = d__2 at *
  refine ⟨⟨by omega, by omega, by omega, by omega, by omega, by omega,
      by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
      by omega, by omega, by omega, by omega⟩,
     ⟨by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero ((by norm_num : (-2 : K) ≠ 0)) (hc2))⟩, by b1_jp,
      (by b1_om), by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero ((by norm_num : (4 : K) ≠ 0)) hc1) (mul_ne_zero (hc2) hc2))⟩, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-24 : K) ≠ 0)) hc1) hc1) (hc2))⟩, by b1_jp,
      (by b1_om), by b1_jp⟩,
     ⟨⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-144 : K) ≠ 0)) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-144 : K) ≠ 0)) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-144 : K) ≠ 0)) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero ((by norm_num : (-16 : K) ≠ 0)) hc1) (hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero ((by norm_num : (-16 : K) ≠ 0)) hc1) (hc2)), by b1_om, by b1_om, by b1_eq⟩,
      by b1_jp,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (9 : K) ≠ 0)) hc1) hc1) (mul_ne_zero (hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩⟩,
     ⟨by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev⟩,
     ⟨by b1_jp, (by b1_om), by b1_jp, by b1_jp,
      by b1_jp, ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (by norm_num : (1 : K) ≠ 0)⟩, by b1_jp,
      by b1_jp, by b1_jp, (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-72 : K) ≠ 0)) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2) hc2))⟩, by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp⟩,
     ⟨⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (72 : K) ≠ 0)) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (72 : K) ≠ 0)) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (72 : K) ≠ 0)) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (by norm_num : (-1 : K) ≠ 0), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (by norm_num : (4 : K) ≠ 0), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero ((by norm_num : (-1 : K) ≠ 0)) hc2) (hc1)), by b1_om, by b1_om, by b1_eq⟩,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp⟩⟩

set_option linter.unusedVariables false in
set_option maxHeartbeats 1200000 in
private theorem c3b_gt_R1_cond {K : Type u} [Field K] [CharZero K]
    (v₁ v₂ v₃ : ℤ) {c₁ c₂ : K}
    (hc1 : c₁ ≠ 0) (hc2 : c₂ ≠ 0)
    (hv1 : 0 ≤ v₁)
    (hv2 : v₂ ≤ -2)
    (hv3 : v₃ = 0)
    (hcmp : 0 < v₁ + v₂ + 2)
    (hv_nz1 : (((13 : K) * (v₁ : K)) - ((16 : K) * (v₂ : K)) - (3 : K)) ≠ 0)
    (hv_nz2 : (((2 : K) * (v₁ : K)) - (v₂ : K) + (1 : K)) ≠ 0) :
    B1StepStgCond ⟨.XE (.TL), .XR, .XE (.TL), .XL, .XL, .XE (.TR), .XL, .XL, .XR, .XL, .XL, .XR, .XE (.TE 1), .XR, .XL, .XR⟩ (v₁) (v₂) (0) c₁ c₂
      ⟨0, 0, (-v₂), (-v₂ - 1)⟩ ⟨0, 0, (-v₂), (-v₂ - 1)⟩ ⟨(-v₁ + v₂), (-v₁ + v₂), (-v₁), (-v₁ - 1)⟩
      ⟨⟨3, 0, [(-(3 : K))]⟩, ⟨3, 1, [(((-(3 : K) * c₁)) / ((2 : K)))]⟩, ⟨4, 0, [(((2 : K)) / (c₂))]⟩, ⟨4, 1, [((c₁) / (c₂))]⟩⟩
      ⟨⟨3, 0, [(-(4 : K))]⟩, ⟨3, 1, [(((-(4 : K) * c₁)) / ((3 : K)))]⟩, ⟨4, 0, [(((3 : K)) / (c₂))]⟩, ⟨4, 1, [((c₁) / (c₂))]⟩⟩
      ⟨⟨2, 1, [(4 : K), ((12 : K) * (v₁ : K) * c₁ - (12 : K) * (v₂ : K) * c₁)]⟩, ⟨2, 2, [((9 : K) * c₁), ((27 : K) * (v₁ : K) * c₁ * c₁ - (27 : K) * (v₂ : K) * c₁ * c₁)]⟩, ⟨2, 1, [(((-(4 : K))) / (c₂)), (((-(12 : K) * (v₁ : K) * c₁)) / (c₂))]⟩, ⟨2, 2, [(((-(9 : K) * c₁)) / (c₂)), (((-(27 : K) * (v₁ : K) * c₁ * c₁ - (27 : K) * c₁ * c₁)) / (c₂))]⟩⟩
      ⟨(v₁ + 1), (2 * v₁ - v₂ + 1), 1, (v₁ - v₂)⟩ ⟨(-v₁ - 1), (v₁ + 1), (-v₁ - v₂ - 1), (v₁ - v₂)⟩ ⟨(-2 * v₁ + v₂ - 1), (-2 * v₁ + v₂ - 1), (-2 * v₁ - 1), (-2 * v₁ - 2)⟩
      ⟨⟨2, 1, [(((-(3 : K) * c₁)) / (c₂))]⟩,
       ⟨2, 1, [(((-(4 : K) * c₁)) / (c₂))]⟩,
       ⟨2, 3, [(((-(36 : K) * c₁)) / (c₂)), (((-(216 : K) * (v₁ : K) * c₁ * c₁ + (108 : K) * (v₂ : K) * c₁ * c₁ - (108 : K) * c₁ * c₁)) / (c₂))]⟩,
       ⟨2, 0, [(12 : K)]⟩,
       ⟨2, 1, [(((8 : K)) / (c₂)), ((((24 : K) * (v₁ : K) * c₁ - (24 : K) * (v₂ : K) * c₁ - (81 : K) * c₁)) / (c₂))]⟩,
       ⟨2, 2, [((((81 : K) * c₁)) / (c₂ * c₂)), ((((243 : K) * (v₁ : K) * c₁ * c₁ + (243 : K) * c₁ * c₁)) / (c₂ * c₂))]⟩,
       ⟨2, 2, [(((-(4 : K) * c₁)) / (c₂ * c₂)), (((-(24 : K) * (v₁ : K) * c₁ * c₁ + (81 : K) * c₁ * c₁)) / ((2 : K) * c₂ * c₂))]⟩,
       ⟨2, 3, [(((-(9 : K) * c₁ * c₁)) / (c₂ * c₂)), (((-(27 : K) * (v₁ : K) * c₁ * c₁ * c₁ - (27 : K) * c₁ * c₁ * c₁)) / (c₂ * c₂))]⟩,
       ⟨2, 2, [((((48 : K) * c₁)) / (c₂)), ((((144 : K) * (v₁ : K) * c₁ * c₁ - (144 : K) * (v₂ : K) * c₁ * c₁)) / (c₂))]⟩,
       ⟨2, 5, [(((-(36 : K) * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂)), (((-(216 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ + (108 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (108 : K) * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂))]⟩,
       ⟨2, 4, [(((-(54 : K) * c₁ * c₁ * c₁)) / (c₂ * c₂)), (((-(162 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ - (162 : K) * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂))]⟩,
       ⟨2, 3, [((((108 : K) * c₁ * c₁)) / (c₂)), ((((324 : K) * (v₁ : K) * c₁ * c₁ * c₁ - (324 : K) * (v₂ : K) * c₁ * c₁ * c₁)) / (c₂))]⟩,
       ⟨2, 3, [((((16 : K) * c₁ * c₁)) / ((3 : K) * c₂)), ((((16 : K) * (v₁ : K) * c₁ * c₁ * c₁ - (16 : K) * (v₂ : K) * c₁ * c₁ * c₁ + (54 : K) * c₁ * c₁ * c₁)) / (c₂))]⟩,
       ⟨2, 5, [(((-(432 : K) * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂)), (((-(2592 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ + (1296 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (1296 : K) * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂))]⟩,
       ⟨2, 1, [((6 : K) * c₁)]⟩,
       ⟨2, 2, [((((4 : K) * c₁)) / (c₂)), ((((12 : K) * (v₁ : K) * c₁ * c₁ - (12 : K) * (v₂ : K) * c₁ * c₁)) / (c₂))]⟩,
       ⟨2, -2, [(((c₂ * c₂)) / ((81 : K) * c₁)), (((-(8 : K) * (v₁ : K) * c₂ * c₂ + (19 : K) * c₂ * c₂)) / ((216 : K)))]⟩,
       ⟨2, 1, [((((9 : K) * c₁)) / ((4 : K)))]⟩,
       ⟨2, 0, [(1 : K), (((-(81 : K) * c₁)) / ((8 : K)))]⟩,
       ⟨2, 0, [(1 : K), ((((81 : K) * c₁)) / ((8 : K)))]⟩,
       ⟨2, 0, [(1 : K), (((-(105 : K) * c₁)) / ((8 : K)))]⟩,
       ⟨2, 0, [c₁, (((-(81 : K) * (v₁ : K) * c₁ * c₁)) / ((8 : K)))]⟩,
       ⟨2, 0, [c₂, (((-(81 : K) * (v₂ : K) * c₁ * c₂)) / ((8 : K)))]⟩,
       ⟨1, 0, [(1 : K)]⟩,
       ⟨2, 0, [c₁, ((((81 : K) * (v₁ : K) * c₁ * c₁)) / ((8 : K)))]⟩,
       ⟨2, 0, [c₂, ((((81 : K) * (v₂ : K) * c₁ * c₂)) / ((8 : K)))]⟩,
       ⟨1, 0, [(1 : K)]⟩,
       ⟨1, 0, [c₁]⟩,
       ⟨2, 0, [c₂, (((-(105 : K) * (v₂ : K) * c₁ * c₂)) / ((8 : K)))]⟩,
       ⟨2, 0, [(1 : K)]⟩,
       ⟨2, 1, [((((8 : K) * c₁)) / (c₂)), (((-(57 : K) * (v₁ : K) * c₁ * c₁ - (24 : K) * (v₂ : K) * c₁ * c₁ - (81 : K) * c₁ * c₁)) / (c₂))]⟩,
       ⟨2, 1, [(8 : K), ((24 : K) * (v₁ : K) * c₁ - (105 : K) * (v₂ : K) * c₁ - (81 : K) * c₁)]⟩,
       ⟨2, 3, [(((-(32 : K) * c₁)) / (c₂)), (((-(192 : K) * (v₁ : K) * c₁ * c₁ + (516 : K) * (v₂ : K) * c₁ * c₁ + (324 : K) * c₁ * c₁)) / (c₂))]⟩,
       ⟨2, 2, [((((81 : K) * c₁ * c₁)) / (c₂ * c₂)), ((((8505 : K) * (v₁ : K) * c₁ * c₁ * c₁ + (1944 : K) * c₁ * c₁ * c₁)) / ((8 : K) * c₂ * c₂))]⟩,
       ⟨2, 2, [((((81 : K) * c₁)) / (c₂)), ((((1944 : K) * (v₁ : K) * c₁ * c₁ + (6561 : K) * (v₂ : K) * c₁ * c₁ + (1944 : K) * c₁ * c₁)) / ((8 : K) * c₂))]⟩,
       ⟨2, 3, [(((-(9 : K) * c₁ * c₁)) / (c₂ * c₂)), (((-(27 : K) * (v₁ : K) * c₁ * c₁ * c₁ - (27 : K) * c₁ * c₁ * c₁)) / (c₂ * c₂))]⟩,
       ⟨2, 5, [((((36 : K) * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂)), ((((432 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ - (945 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (513 : K) * c₁ * c₁ * c₁ * c₁)) / ((2 : K) * c₂ * c₂ * c₂))]⟩,
       ⟨1, 3, [(((-(9 : K) * c₁ * c₁)) / (c₂ * c₂))]⟩,
       ⟨2, 7, [(((-(2916 : K) * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂ * c₂)), (((-(52488 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (17496 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (24057 : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / ((2 : K) * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 6, [((((288 : K) * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 9, [(((-(472392 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (236196 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (236196 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 8, [((((1152 : K) * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 7, [(((-(2916 : K) * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 6, [((((288 : K) * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂))]⟩,
       ⟨1, 3, [((((13122 : K) * (v₁ : K) * c₁ * c₁ - (6561 : K) * (v₂ : K) * c₁ * c₁ + (6561 : K) * c₁ * c₁)) / ((8 : K) * c₂))]⟩,
       ⟨1, 2, [(-(4 : K))]⟩,
       ⟨1, 0, [(((-c₂)) / (c₁))]⟩,
       ⟨1, -3, [((((8 : K) * c₂)) / ((6561 : K) * c₁ * c₁ * (((2 : K) * (v₁ : K)) - (v₂ : K) + (1 : K))))]⟩,
       ⟨1, -2, [(((-(1 : K))) / ((4 : K)))]⟩,
       ⟨1, 0, [(((-c₁)) / (c₂))]⟩,
       ⟨⟨1, -3, [((((32 : K) * c₂)) / ((2187 : K) * c₁ * c₁ * (((2 : K) * (v₁ : K)) - (v₂ : K) + (1 : K))))]⟩, ⟨1, -1, [(((-(3 : K) * c₁)) / ((2 : K)))]⟩, ⟨1, -2, [(((64 : K)) / ((6561 : K) * c₁ * c₁ * (((2 : K) * (v₁ : K)) - (v₂ : K) + (1 : K))))]⟩, ⟨1, 0, [(((-c₁)) / (c₂))]⟩⟩,
       ⟨⟨1, 3, [((((13122 : K) * (v₁ : K) * c₁ * c₁ - (6561 : K) * (v₂ : K) * c₁ * c₁ + (6561 : K) * c₁ * c₁)) / ((8 : K) * c₂))]⟩, ⟨1, 1, [(((-(162 : K) * (v₁ : K) * c₁ * c₁ + (81 : K) * (v₂ : K) * c₁ * c₁ - (81 : K) * c₁ * c₁)) / ((8 : K)))]⟩, ⟨1, 2, [((((81 : K) * c₁)) / (c₂ * c₂))]⟩, ⟨1, 0, [(((-c₁)) / (c₂))]⟩⟩,
       ⟨⟨1, 2, [(-(4 : K))]⟩, ⟨1, 3, [(-(9 : K) * c₁)]⟩, ⟨1, 2, [(((4 : K)) / (c₂))]⟩, ⟨1, 3, [((((9 : K) * c₁)) / (c₂))]⟩⟩⟩ := by
  dsimp (config := { zeta := true, beta := true, iota := true, proj := true }) only [B1StepStgCond]
  try generalize h__d1 : (((13 : K) * (v₁ : K)) - ((16 : K) * (v₂ : K)) - (3 : K)) = d__1 at *
  try generalize h__d2 : (((2 : K) * (v₁ : K)) - (v₂ : K) + (1 : K)) = d__2 at *
  refine ⟨⟨by omega, by omega, by omega, by omega, by omega, by omega,
      by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
      by omega, by omega, by omega, by omega⟩,
     ⟨by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero ((by norm_num : (8 : K) ≠ 0)) (hc2))⟩, by b1_jp,
      (by b1_om), by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero ((by norm_num : (-4 : K) ≠ 0)) hc1) (mul_ne_zero (hc2) hc2))⟩, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (16 : K) ≠ 0)) hc1) hc1) (mul_ne_zero ((by norm_num : (3 : K) ≠ 0)) hc2))⟩, by b1_jp,
      (by b1_om), by b1_jp⟩,
     ⟨⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-432 : K) ≠ 0)) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-432 : K) ≠ 0)) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-432 : K) ≠ 0)) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero ((by norm_num : (48 : K) ≠ 0)) hc1) (hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero ((by norm_num : (48 : K) ≠ 0)) hc1) (hc2)), by b1_om, by b1_om, by b1_eq⟩,
      by b1_jp,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-9 : K) ≠ 0)) hc1) hc1) (mul_ne_zero (hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩⟩,
     ⟨by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev⟩,
     ⟨by b1_jp, (by b1_om), by b1_jp, by b1_jp,
      by b1_jp, (by b1_om), by b1_jp,
      by b1_jp, by b1_jp, (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_zto, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-236196 : K) ≠ 0)) hc1) hc1) hc1) hc1) hc1) hc1) hv_nz2) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2) hc2) hc2))⟩, by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp⟩,
     ⟨⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-288 : K) ≠ 0)) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-288 : K) ≠ 0)) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-288 : K) ≠ 0)) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (6561 : K) ≠ 0)) hc1) hc1) hv_nz2) (mul_ne_zero ((by norm_num : (8 : K) ≠ 0)) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (by norm_num : (-4 : K) ≠ 0), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero ((by norm_num : (-1 : K) ≠ 0)) hc2) (hc1)), by b1_om, by b1_om, by b1_eq⟩,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp⟩⟩

set_option linter.unusedVariables false in
set_option maxHeartbeats 1200000 in
private theorem c3b_gt_R2_cond {K : Type u} [Field K] [CharZero K]
    (v₁ v₂ v₃ : ℤ) {c₁ c₂ : K}
    (hc1 : c₁ ≠ 0) (hc2 : c₂ ≠ 0)
    (hv1 : 0 ≤ v₁)
    (hv2 : v₂ ≤ -2)
    (hv3 : v₃ = 0)
    (hcmp : 0 < v₁ + v₂ + 2)
    (hv_nz1 : (((13 : K) * (v₁ : K)) - ((16 : K) * (v₂ : K)) - (3 : K)) ≠ 0)
    (hv_nz2 : (((2 : K) * (v₁ : K)) - (v₂ : K) + (1 : K)) ≠ 0) :
    B1StepStgCond ⟨.XE (.TL), .XR, .XE (.TL), .XL, .XL, .XE (.TR), .XL, .XR, .XL, .XR, .XL, .XR, .XL, .XR, .XE (.TL), .XR⟩ (v₁) (v₂) (0) c₁ c₂
      ⟨0, 0, (-v₂), (-v₂ - 1)⟩ ⟨(-v₁ - 1), (v₁ + 1), (-v₁ - v₂ - 1), (v₁ - v₂)⟩ ⟨0, (v₁ + 1), (-v₂), (v₁ - v₂)⟩
      ⟨⟨3, 0, [(-(2 : K))]⟩, ⟨3, 1, [(-(2 : K) * c₁)]⟩, ⟨4, 0, [(((1 : K)) / (c₂))]⟩, ⟨4, 1, [((c₁) / (c₂))]⟩⟩
      ⟨⟨1, 3, [((((13122 : K) * (v₁ : K) * c₁ * c₁ - (6561 : K) * (v₂ : K) * c₁ * c₁ + (6561 : K) * c₁ * c₁)) / ((8 : K) * c₂))]⟩, ⟨1, 1, [(((-(162 : K) * (v₁ : K) * c₁ * c₁ + (81 : K) * (v₂ : K) * c₁ * c₁ - (81 : K) * c₁ * c₁)) / ((8 : K)))]⟩, ⟨1, 2, [((((81 : K) * c₁)) / (c₂ * c₂))]⟩, ⟨1, 0, [(((-c₁)) / (c₂))]⟩⟩
      ⟨⟨1, 0, [(-(1 : K))]⟩, ⟨1, -1, [(((-c₂)) / ((6 : K)))]⟩, ⟨1, 1, [(((-(6 : K) * c₁)) / (c₂ * c₂))]⟩, ⟨1, 0, [(((-c₁)) / (c₂))]⟩⟩
      ⟨(v₂ + 1), (v₁ + 1), (v₁ + 2), (2 * v₁ - v₂ + 1)⟩ ⟨(-v₁ - v₂ - 2), (v₁ + 1), (-2 * v₂ - 1), (2 * v₁ - v₂ + 1)⟩ ⟨(-2 * v₁ - 2), 0, (-2 * v₁ - v₂ - 2), (-v₂ - 1)⟩
      ⟨⟨1, 1, [(((-(2 : K) * c₁)) / (c₂))]⟩,
       ⟨1, 3, [(((-(13122 : K) * (v₁ : K) * c₁ * c₁ * c₁ + (6561 : K) * (v₂ : K) * c₁ * c₁ * c₁ - (6561 : K) * c₁ * c₁ * c₁)) / ((8 : K) * c₂ * c₂))]⟩,
       ⟨1, 0, [((c₁) / (c₂))]⟩,
       ⟨1, 3, [(((-(13122 : K) * (v₁ : K) * c₁ * c₁ + (6561 : K) * (v₂ : K) * c₁ * c₁ - (6561 : K) * c₁ * c₁)) / ((4 : K) * c₂))]⟩,
       ⟨1, 0, [(((-(1 : K))) / (c₂))]⟩,
       ⟨1, 2, [((((162 : K) * c₁ * c₁)) / (c₂ * c₂ * c₂))]⟩,
       ⟨1, 2, [(((-(6 : K) * c₁ * c₁)) / (c₂ * c₂ * c₂))]⟩,
       ⟨1, 0, [(((c₁ * c₁)) / (c₂ * c₂))]⟩,
       ⟨1, 4, [((((13122 : K) * (v₁ : K) * c₁ * c₁ * c₁ - (6561 : K) * (v₂ : K) * c₁ * c₁ * c₁ + (6561 : K) * c₁ * c₁ * c₁)) / ((4 : K) * c₂ * c₂))]⟩,
       ⟨1, 1, [(((-c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂))]⟩,
       ⟨1, 4, [(((-(13122 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (6561 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (6561 : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / ((4 : K) * c₂ * c₂ * c₂))]⟩,
       ⟨1, 2, [(((-(4374 : K) * (v₁ : K) * c₁ * c₁ * c₁ + (2187 : K) * (v₂ : K) * c₁ * c₁ * c₁ - (2187 : K) * c₁ * c₁ * c₁)) / ((8 : K) * c₂))]⟩,
       ⟨1, 2, [(((-(162 : K) * (v₁ : K) * c₁ * c₁ * c₁ + (81 : K) * (v₂ : K) * c₁ * c₁ * c₁ - (81 : K) * c₁ * c₁ * c₁)) / ((8 : K) * c₂))]⟩,
       ⟨1, 4, [((((13122 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (6561 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (6561 : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / ((4 : K) * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 4, [(((-(13122 : K) * (v₁ : K) * c₁ * c₁ * c₁ + (6561 : K) * (v₂ : K) * c₁ * c₁ * c₁ - (6561 : K) * c₁ * c₁ * c₁)) / ((4 : K) * c₂))]⟩,
       ⟨1, 1, [(((-c₁)) / (c₂))]⟩,
       ⟨1, -2, [(((c₂ * c₂ * c₂)) / ((162 : K) * c₁ * c₁))]⟩,
       ⟨1, -2, [(((-c₂)) / ((6 : K)))]⟩,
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
       ⟨1, 0, [(((-c₁)) / (c₂))]⟩,
       ⟨1, 3, [(((-(13122 : K) * (v₁ : K) * c₁ * c₁ + (6561 : K) * (v₂ : K) * c₁ * c₁ - (6561 : K) * c₁ * c₁)) / ((4 : K) * c₂))]⟩,
       ⟨1, 4, [(((-(13122 : K) * (v₁ : K) * c₁ * c₁ * c₁ + (6561 : K) * (v₂ : K) * c₁ * c₁ * c₁ - (6561 : K) * c₁ * c₁ * c₁)) / ((4 : K) * c₂ * c₂))]⟩,
       ⟨1, 2, [((((162 : K) * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂))]⟩,
       ⟨1, 0, [(1 : K)]⟩,
       ⟨1, 0, [(((c₁ * c₁)) / (c₂ * c₂))]⟩,
       ⟨1, 2, [(((-(6 : K) * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 2, [(((-(6 : K) * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂))]⟩,
       ⟨1, 2, [((((6 : K) * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 2, [((((6 : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 6, [((((1062882 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (531441 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (531441 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / ((2 : K) * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 6, [(((-(39366 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (19683 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (19683 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / ((2 : K) * c₂ * c₂ * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 1, [(((-c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂))]⟩,
       ⟨1, 4, [(((-(13122 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (6561 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (6561 : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / ((4 : K) * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 4, [(((-(354294 : K) * (v₁ : K) * c₁ * c₁ * c₁ + (177147 : K) * (v₂ : K) * c₁ * c₁ * c₁ - (177147 : K) * c₁ * c₁ * c₁)) / ((4 : K) * c₂ * c₂))]⟩,
       ⟨1, 4, [((((13122 : K) * (v₁ : K) * c₁ * c₁ - (6561 : K) * (v₂ : K) * c₁ * c₁ + (6561 : K) * c₁ * c₁)) / ((4 : K) * c₂))]⟩,
       ⟨1, 2, [((((4374 : K) * (v₁ : K) * c₂ - (2187 : K) * (v₂ : K) * c₂ + (2187 : K) * c₂)) / ((8 : K)))]⟩,
       ⟨1, -4, [(((-(4 : K) * c₂ * c₂)) / ((177147 : K) * c₁ * c₁ * c₁ * (((2 : K) * (v₁ : K)) - (v₂ : K) + (1 : K))))]⟩,
       ⟨1, -4, [((((4 : K) * c₂)) / ((6561 : K) * c₁ * c₁ * (((2 : K) * (v₁ : K)) - (v₂ : K) + (1 : K))))]⟩,
       ⟨1, -2, [(((8 : K)) / ((2187 : K) * c₂ * (((2 : K) * (v₁ : K)) - (v₂ : K) + (1 : K))))]⟩,
       ⟨⟨1, -1, [((c₂) / ((27 : K) * c₁))]⟩, ⟨1, 0, [(-c₁)]⟩, ⟨1, -4, [((((4 : K) * c₂)) / ((177147 : K) * c₁ * c₁ * c₁ * (((2 : K) * (v₁ : K)) - (v₂ : K) + (1 : K))))]⟩, ⟨1, -3, [(((-(4 : K))) / ((6561 : K) * c₁ * (((2 : K) * (v₁ : K)) - (v₂ : K) + (1 : K))))]⟩⟩,
       ⟨⟨1, 4, [(((-(354294 : K) * (v₁ : K) * c₁ * c₁ * c₁ + (177147 : K) * (v₂ : K) * c₁ * c₁ * c₁ - (177147 : K) * c₁ * c₁ * c₁)) / ((4 : K) * c₂ * c₂))]⟩, ⟨1, 0, [(-c₁)]⟩, ⟨1, 2, [((((162 : K) * c₁ * c₁)) / (c₂ * c₂ * c₂))]⟩, ⟨1, -2, [(((8 : K)) / ((2187 : K) * c₂ * (((2 : K) * (v₁ : K)) - (v₂ : K) + (1 : K))))]⟩⟩,
       ⟨⟨1, 4, [((((13122 : K) * (v₁ : K) * c₁ * c₁ - (6561 : K) * (v₂ : K) * c₁ * c₁ + (6561 : K) * c₁ * c₁)) / ((4 : K) * c₂))]⟩, ⟨1, 2, [(((-(4374 : K) * (v₁ : K) * c₁ * c₁ + (2187 : K) * (v₂ : K) * c₁ * c₁ - (2187 : K) * c₁ * c₁)) / ((8 : K)))]⟩, ⟨1, 4, [(((-(13122 : K) * (v₁ : K) * c₁ * c₁ + (6561 : K) * (v₂ : K) * c₁ * c₁ - (6561 : K) * c₁ * c₁)) / ((4 : K) * c₂ * c₂))]⟩, ⟨1, 2, [((((4374 : K) * (v₁ : K) * c₁ * c₁ - (2187 : K) * (v₂ : K) * c₁ * c₁ + (2187 : K) * c₁ * c₁)) / ((8 : K) * c₂))]⟩⟩⟩ := by
  dsimp (config := { zeta := true, beta := true, iota := true, proj := true }) only [B1StepStgCond]
  try generalize h__d1 : (((13 : K) * (v₁ : K)) - ((16 : K) * (v₂ : K)) - (3 : K)) = d__1 at *
  try generalize h__d2 : (((2 : K) * (v₁ : K)) - (v₂ : K) + (1 : K)) = d__2 at *
  refine ⟨⟨by omega, by omega, by omega, by omega, by omega, by omega,
      by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
      by omega, by omega, by omega, by omega⟩,
     ⟨by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero ((by norm_num : (-1 : K) ≠ 0)) (hc2))⟩, by b1_jp,
      (by b1_om), by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-6 : K) ≠ 0)) hc1) hc1) (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2))⟩, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-81 : K) ≠ 0)) hc1) hc1) hc1) hv_nz2) (mul_ne_zero ((by norm_num : (8 : K) ≠ 0)) hc2))⟩, by b1_jp,
      (by b1_om), by b1_jp⟩,
     ⟨⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (6561 : K) ≠ 0)) hc1) hc1) hc1) hc1) hc1) hv_nz2) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (4 : K) ≠ 0)) hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (6561 : K) ≠ 0)) hc1) hc1) hc1) hc1) hc1) hv_nz2) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (4 : K) ≠ 0)) hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (6561 : K) ≠ 0)) hc1) hc1) hc1) hc1) hc1) hv_nz2) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (4 : K) ≠ 0)) hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (6561 : K) ≠ 0)) hc1) hc1) hc1) hv_nz2) (mul_ne_zero (mul_ne_zero ((by norm_num : (4 : K) ≠ 0)) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (6561 : K) ≠ 0)) hc1) hc1) hc1) hv_nz2) (mul_ne_zero (mul_ne_zero ((by norm_num : (4 : K) ≠ 0)) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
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
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-1 : K) ≠ 0)) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2))⟩, by b1_jp,
      (by b1_om), by b1_jp⟩,
     ⟨⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-6 : K) ≠ 0)) hc1) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-6 : K) ≠ 0)) hc1) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-6 : K) ≠ 0)) hc1) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-177147 : K) ≠ 0)) hc1) hc1) hc1) hv_nz2) (mul_ne_zero (mul_ne_zero ((by norm_num : (4 : K) ≠ 0)) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (6561 : K) ≠ 0)) hc1) hc1) hv_nz2) (mul_ne_zero ((by norm_num : (4 : K) ≠ 0)) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (2187 : K) ≠ 0)) hc2) hv_nz2) ((by norm_num : (8 : K) ≠ 0))), by b1_om, by b1_om, by b1_eq⟩,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp⟩⟩

set_option linter.unusedVariables false in
set_option maxHeartbeats 1200000 in
private theorem c3b_gt_R3_cond {K : Type u} [Field K] [CharZero K]
    (v₁ v₂ v₃ : ℤ) {c₁ c₂ : K}
    (hc1 : c₁ ≠ 0) (hc2 : c₂ ≠ 0)
    (hv1 : 0 ≤ v₁)
    (hv2 : v₂ ≤ -2)
    (hv3 : v₃ = 0)
    (hcmp : 0 < v₁ + v₂ + 2)
    (hv_nz1 : (((13 : K) * (v₁ : K)) - ((16 : K) * (v₂ : K)) - (3 : K)) ≠ 0)
    (hv_nz2 : (((2 : K) * (v₁ : K)) - (v₂ : K) + (1 : K)) ≠ 0) :
    B1StepStgCond ⟨.XE (.TL), .XR, .XE (.TL), .XL, .XL, .XE (.TR), .XL, .XE (.TE 0), .XL, .XL, .XE (.TE 0), .XR, .XR, .XL, .XR, .XL⟩ (v₁) (v₂) (0) c₁ c₂
      ⟨(v₂ + 1), (v₁ + 1), (v₁ + 2), (2 * v₁ - v₂ + 1)⟩ ⟨(v₁ + 1), (2 * v₁ - v₂ + 1), 1, (v₁ - v₂)⟩ ⟨0, (v₁ - v₂), 1, (v₁ - v₂)⟩
      ⟨⟨1, -1, [((c₂) / ((27 : K) * c₁))]⟩, ⟨1, 0, [(-c₁)]⟩, ⟨1, -4, [((((4 : K) * c₂)) / ((177147 : K) * c₁ * c₁ * c₁ * (((2 : K) * (v₁ : K)) - (v₂ : K) + (1 : K))))]⟩, ⟨1, -3, [(((-(4 : K))) / ((6561 : K) * c₁ * (((2 : K) * (v₁ : K)) - (v₂ : K) + (1 : K))))]⟩⟩
      ⟨⟨1, -3, [((((32 : K) * c₂)) / ((2187 : K) * c₁ * c₁ * (((2 : K) * (v₁ : K)) - (v₂ : K) + (1 : K))))]⟩, ⟨1, -1, [(((-(3 : K) * c₁)) / ((2 : K)))]⟩, ⟨1, -2, [(((64 : K)) / ((6561 : K) * c₁ * c₁ * (((2 : K) * (v₁ : K)) - (v₂ : K) + (1 : K))))]⟩, ⟨1, 0, [(((-c₁)) / (c₂))]⟩⟩
      ⟨⟨1, 0, [(-(4 : K))]⟩, ⟨1, 0, [((2 : K) * c₁)]⟩, ⟨1, 0, [(((2 : K)) / (c₂))]⟩, ⟨1, 0, [(((-c₁)) / (c₂))]⟩⟩
      ⟨(v₁ + v₂ + 2), (2 * v₁ + v₂ + 3), (v₁ + 2), (2 * v₁ + 2)⟩ ⟨0, (v₁ + 1), (v₁ + 2), (2 * v₁ + 2)⟩ ⟨(-v₂ - 1), (-2 * v₂ - 2), (-v₂), (-2 * v₂ - 2)⟩
      ⟨⟨1, -4, [(((-(4 : K) * c₂)) / ((177147 : K) * c₁ * c₁ * (((2 : K) * (v₁ : K)) - (v₂ : K) + (1 : K))))]⟩,
       ⟨1, -3, [(((-(32 : K))) / ((2187 : K) * c₁ * (((2 : K) * (v₁ : K)) - (v₂ : K) + (1 : K))))]⟩,
       ⟨1, 0, [((((4 : K) * c₁)) / (c₂))]⟩,
       ⟨1, -4, [((((32 : K) * c₂ * c₂)) / ((59049 : K) * c₁ * c₁ * c₁ * (((2 : K) * (v₁ : K)) - (v₂ : K) + (1 : K))))]⟩,
       ⟨1, -4, [(((-(16 : K) * c₂)) / ((177147 : K) * c₁ * c₁ * c₁ * (((2 : K) * (v₁ : K)) - (v₂ : K) + (1 : K))))]⟩,
       ⟨1, -3, [(((-(64 : K))) / ((177147 : K) * c₁ * c₁ * (((2 : K) * (v₁ : K)) - (v₂ : K) + (1 : K))))]⟩,
       ⟨1, -3, [(((-(8 : K))) / ((6561 : K) * c₁ * c₂ * (((2 : K) * (v₁ : K)) - (v₂ : K) + (1 : K))))]⟩,
       ⟨1, 0, [(((c₁ * c₁)) / (c₂ * c₂))]⟩,
       ⟨1, -7, [((((512 : K) * c₂ * c₂)) / ((387420489 : K) * c₁ * c₁ * c₁ * c₁ * (((2 : K) * (v₁ : K)) - (v₂ : K) + (1 : K)) * (((2 : K) * (v₁ : K)) - (v₂ : K) + (1 : K))))]⟩,
       ⟨1, -3, [((((16 : K) * c₁)) / ((6561 : K) * c₂ * c₂ * (((2 : K) * (v₁ : K)) - (v₂ : K) + (1 : K))))]⟩,
       ⟨1, -3, [(((-(32 : K) * c₁)) / ((2187 : K) * c₂ * (((2 : K) * (v₁ : K)) - (v₂ : K) + (1 : K))))]⟩,
       ⟨1, -4, [(((-(64 : K) * c₂)) / ((59049 : K) * c₁ * (((2 : K) * (v₁ : K)) - (v₂ : K) + (1 : K))))]⟩,
       ⟨1, -4, [(((8 : K)) / ((2187 : K) * (((2 : K) * (v₁ : K)) - (v₂ : K) + (1 : K))))]⟩,
       ⟨1, -7, [(((512 : K)) / ((387420489 : K) * c₁ * c₁ * (((2 : K) * (v₁ : K)) - (v₂ : K) + (1 : K)) * (((2 : K) * (v₁ : K)) - (v₂ : K) + (1 : K))))]⟩,
       ⟨1, -3, [(((-(32 : K) * c₂)) / ((2187 : K) * c₁ * (((2 : K) * (v₁ : K)) - (v₂ : K) + (1 : K))))]⟩,
       ⟨1, -3, [(((16 : K)) / ((6561 : K) * c₁ * (((2 : K) * (v₁ : K)) - (v₂ : K) + (1 : K))))]⟩,
       ⟨1, 3, [(((-(354294 : K) * (v₁ : K) * c₁ * c₁ + (177147 : K) * (v₂ : K) * c₁ * c₁ - (177147 : K) * c₁ * c₁)) / ((64 : K)))]⟩,
       ⟨1, 3, [(((-(13122 : K) * (v₁ : K) * c₁ * c₁ * c₁ + (6561 : K) * (v₂ : K) * c₁ * c₁ * c₁ - (6561 : K) * c₁ * c₁ * c₁)) / ((8 : K) * c₂))]⟩,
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
       ⟨1, -4, [(((-(16 : K) * c₂)) / ((177147 : K) * c₁ * c₁ * (((2 : K) * (v₁ : K)) - (v₂ : K) + (1 : K))))]⟩,
       ⟨1, -4, [((((80 : K) * c₂ * c₂)) / ((177147 : K) * c₁ * c₁ * c₁ * (((2 : K) * (v₁ : K)) - (v₂ : K) + (1 : K))))]⟩,
       ⟨1, -7, [(((-(1280 : K) * c₂ * c₂)) / ((1162261467 : K) * c₁ * c₁ * c₁ * c₁ * (((2 : K) * (v₁ : K)) - (v₂ : K) + (1 : K)) * (((2 : K) * (v₁ : K)) - (v₂ : K) + (1 : K))))]⟩,
       ⟨1, -3, [(((-(64 : K))) / ((177147 : K) * c₁ * (((2 : K) * (v₁ : K)) - (v₂ : K) + (1 : K))))]⟩,
       ⟨1, 0, [(1 : K)]⟩,
       ⟨1, 0, [(((c₁ * c₁)) / (c₂ * c₂))]⟩,
       ⟨1, -3, [(((-(8 : K) * c₁)) / ((6561 : K) * c₂ * c₂ * (((2 : K) * (v₁ : K)) - (v₂ : K) + (1 : K))))]⟩,
       ⟨1, 0, [(((c₁ * c₁)) / (c₂ * c₂))]⟩,
       ⟨1, -3, [((((152 : K) * c₁)) / ((177147 : K) * c₂ * c₂ * (((2 : K) * (v₁ : K)) - (v₂ : K) + (1 : K))))]⟩,
       ⟨1, -7, [(((128 : K)) / ((1162261467 : K) * c₁ * c₂ * (((2 : K) * (v₁ : K)) - (v₂ : K) + (1 : K)) * (((2 : K) * (v₁ : K)) - (v₂ : K) + (1 : K))))]⟩,
       ⟨1, -7, [(((2432 : K)) / ((31381059609 : K) * c₁ * c₂ * (((2 : K) * (v₁ : K)) - (v₂ : K) + (1 : K)) * (((2 : K) * (v₁ : K)) - (v₂ : K) + (1 : K))))]⟩,
       ⟨1, -6, [(((2432 : K)) / ((1162261467 : K) * c₂ * c₂ * (((2 : K) * (v₁ : K)) - (v₂ : K) + (1 : K)) * (((2 : K) * (v₁ : K)) - (v₂ : K) + (1 : K))))]⟩,
       ⟨1, -4, [(((-(16 : K))) / ((177147 : K) * c₂ * (((2 : K) * (v₁ : K)) - (v₂ : K) + (1 : K))))]⟩,
       ⟨1, -4, [(((-(16 : K))) / ((177147 : K) * c₂ * (((2 : K) * (v₁ : K)) - (v₂ : K) + (1 : K))))]⟩,
       ⟨1, 0, [(((-(19 : K))) / ((27 : K)))]⟩,
       ⟨1, 1, [(((-(19 : K) * c₁)) / (c₂))]⟩,
       ⟨1, 3, [((((13122 : K) * (v₁ : K) * c₁ - (6561 : K) * (v₂ : K) * c₁ + (6561 : K) * c₁)) / ((8 : K)))]⟩,
       ⟨1, 0, [(((-(27 : K))) / ((19 : K)))]⟩,
       ⟨1, -1, [(((-c₂)) / ((19 : K) * c₁))]⟩,
       ⟨1, -3, [(((8 : K)) / ((6561 : K) * c₁ * (((2 : K) * (v₁ : K)) - (v₂ : K) + (1 : K))))]⟩,
       ⟨⟨1, -4, [(((-(32 : K) * c₂ * c₂)) / ((41553 : K) * c₁ * c₁ * c₁ * (((2 : K) * (v₁ : K)) - (v₂ : K) + (1 : K))))]⟩, ⟨1, -4, [((((32 : K) * c₂ * c₂)) / ((41553 : K) * c₁ * c₁ * (((2 : K) * (v₁ : K)) - (v₂ : K) + (1 : K))))]⟩, ⟨1, -4, [((((16 : K) * c₂)) / ((124659 : K) * c₁ * c₁ * c₁ * (((2 : K) * (v₁ : K)) - (v₂ : K) + (1 : K))))]⟩, ⟨1, -4, [(((-(16 : K) * c₂)) / ((124659 : K) * c₁ * c₁ * (((2 : K) * (v₁ : K)) - (v₂ : K) + (1 : K))))]⟩⟩,
       ⟨⟨1, 0, [(((-(19 : K))) / ((27 : K)))]⟩, ⟨1, 0, [((((19 : K) * c₁)) / ((8 : K)))]⟩, ⟨1, -3, [(((-(64 : K))) / ((177147 : K) * c₁ * c₁ * (((2 : K) * (v₁ : K)) - (v₂ : K) + (1 : K))))]⟩, ⟨1, -3, [(((8 : K)) / ((6561 : K) * c₁ * (((2 : K) * (v₁ : K)) - (v₂ : K) + (1 : K))))]⟩⟩,
       ⟨⟨1, 1, [(((-(19 : K) * c₁)) / (c₂))]⟩, ⟨1, 4, [((((249318 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ - (124659 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (124659 : K) * c₁ * c₁ * c₁ * c₁)) / ((8 : K) * c₂ * c₂))]⟩, ⟨1, 0, [(((-(1 : K))) / (c₂))]⟩, ⟨1, 3, [((((13122 : K) * (v₁ : K) * c₁ * c₁ * c₁ - (6561 : K) * (v₂ : K) * c₁ * c₁ * c₁ + (6561 : K) * c₁ * c₁ * c₁)) / ((8 : K) * c₂ * c₂))]⟩⟩⟩ := by
  dsimp (config := { zeta := true, beta := true, iota := true, proj := true }) only [B1StepStgCond]
  try generalize h__d1 : (((13 : K) * (v₁ : K)) - ((16 : K) * (v₂ : K)) - (3 : K)) = d__1 at *
  try generalize h__d2 : (((2 : K) * (v₁ : K)) - (v₂ : K) + (1 : K)) = d__2 at *
  refine ⟨⟨by omega, by omega, by omega, by omega, by omega, by omega,
      by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
      by omega, by omega, by omega, by omega⟩,
     ⟨by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero ((by norm_num : (-16 : K) ≠ 0)) hc2) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (177147 : K) ≠ 0)) hc1) hc1) hc1) hv_nz2))⟩, by b1_jp,
      (by b1_om), by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero ((by norm_num : (-8 : K) ≠ 0)) (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (6561 : K) ≠ 0)) hc1) hc2) hv_nz2))⟩, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero ((by norm_num : (8 : K) ≠ 0)) (mul_ne_zero ((by norm_num : (2187 : K) ≠ 0)) hv_nz2))⟩, by b1_jp,
      (by b1_om), by b1_jp⟩,
     ⟨⟨by b1_om, by b1_nz_goal (div_ne_zero ((by norm_num : (512 : K) ≠ 0)) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (387420489 : K) ≠ 0)) hc1) hc1) hv_nz2) hv_nz2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero ((by norm_num : (512 : K) ≠ 0)) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (387420489 : K) ≠ 0)) hc1) hc1) hv_nz2) hv_nz2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero ((by norm_num : (512 : K) ≠ 0)) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (387420489 : K) ≠ 0)) hc1) hc1) hv_nz2) hv_nz2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (512 : K) ≠ 0)) hc2) hc2) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (387420489 : K) ≠ 0)) hc1) hc1) hc1) hc1) hv_nz2) hv_nz2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (512 : K) ≠ 0)) hc2) hc2) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (387420489 : K) ≠ 0)) hc1) hc1) hc1) hc1) hv_nz2) hv_nz2)), by b1_om, by b1_om, by b1_eq⟩,
      by b1_jp,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (hc1) hc1) (mul_ne_zero (hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩⟩,
     ⟨by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev⟩,
     ⟨by b1_jp, ⟨by b1_om, by b1_om, by b1_om, by b1_zto, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (80 : K) ≠ 0)) hc2) hc2) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (177147 : K) ≠ 0)) hc1) hc1) hc1) hv_nz2))⟩, by b1_jp, by b1_jp,
      by b1_jp, (by b1_om), by b1_jp,
      by b1_jp, by b1_jp, (by b1_om), by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_zto, by b1_nz_goal (div_ne_zero (mul_ne_zero ((by norm_num : (152 : K) ≠ 0)) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (177147 : K) ≠ 0)) hc2) hc2) hv_nz2))⟩, by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp⟩,
     ⟨⟨by b1_om, by b1_nz_goal (div_ne_zero ((by norm_num : (-128 : K) ≠ 0)) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (1162261467 : K) ≠ 0)) hc1) hc2) hv_nz2) hv_nz2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero ((by norm_num : (-128 : K) ≠ 0)) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (1162261467 : K) ≠ 0)) hc1) hc2) hv_nz2) hv_nz2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero ((by norm_num : (-128 : K) ≠ 0)) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (1162261467 : K) ≠ 0)) hc1) hc2) hv_nz2) hv_nz2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero ((by norm_num : (-19 : K) ≠ 0)) ((by norm_num : (27 : K) ≠ 0))), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero ((by norm_num : (-19 : K) ≠ 0)) hc1) (hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (6561 : K) ≠ 0)) hc1) hv_nz2) ((by norm_num : (8 : K) ≠ 0))), by b1_om, by b1_om, by b1_eq⟩,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp⟩⟩

set_option maxHeartbeats 1600000 in
theorem classB1_c3b_gt_norm {K : Type u} [Field K] [CharZero K]
    {F₀ F₁ F₂ F₃ : RatFunc K} {v₁ v₂ v₃ : ℤ} {c₁ c₂ : K}
    (hc1 : c₁ ≠ 0) (hc2 : c₂ ≠ 0)
    (hF₀ : HasOrdVal F₀ 0 1) (hF₁ : HasOrdVal F₁ v₁ c₁)
    (hF₂ : HasOrdVal F₂ v₂ c₂) (hF₃ : HasOrdVal F₃ v₃ 1)
    (hv1 : 0 ≤ v₁) (hv2 : v₂ ≤ -2) (hv3 : v₃ = 0) (hcmp : 0 < v₁ + v₂ + 2) :
    B1NormGoal F₀ F₁ F₂ F₃ := by
  rw [hv3] at hF₃
  have hv_nz1 : (((13 : K) * (v₁ : K)) - ((16 : K) * (v₂ : K)) - (3 : K)) ≠ 0 := by
    have heq : (((13 : K) * (v₁ : K)) - ((16 : K) * (v₂ : K)) - (3 : K)) = (((((13 : ℤ) * v₁) - ((16 : ℤ) * v₂) - (3 : ℤ)) : ℤ) : K) := by first | rfl | (push_cast; ring)
    rw [heq]; exact Int.cast_ne_zero.mpr (by omega)
  have hv_nz2 : (((2 : K) * (v₁ : K)) - (v₂ : K) + (1 : K)) ≠ 0 := by
    have heq : (((2 : K) * (v₁ : K)) - (v₂ : K) + (1 : K)) = (((((2 : ℤ) * v₁) - v₂ + (1 : ℤ)) : ℤ) : K) := by first | rfl | (push_cast; ring)
    rw [heq]; exact Int.cast_ne_zero.mpr (by omega)
  have hcM0 := c3b_gt_M0_cond v₁ v₂ v₃ hc1 hc2 hv1 hv2 hv3 hcmp hv_nz1 hv_nz2
  have hM0 := mkB1CurveBlockA_xtK hF₀ hF₁ hF₂ hF₃ 4 (by b1_om) (-v₂) (-v₂ - 1) 1 (by b1_om) 0 1
    (C_k := (((1 : K)) / (c₂))) (D_k := ((c₁) / (c₂))) (div_ne_zero ((by norm_num : (1 : K) ≠ 0)) (hc2)) (div_ne_zero (hc1) (hc2)) (.XL) (.XE (.TE 0)) hcM0.1 hcM0.2.1
    0 0 _ _ (by b1_om) (by b1_om) hcM0.2.2.1 hcM0.2.2.2
  have hcM1 := c3b_gt_M1_cond v₁ v₂ v₃ hc1 hc2 hv1 hv2 hv3 hcmp hv_nz1 hv_nz2
  have hM1 := mkB1CurveBlockA_xtK hF₀ hF₁ hF₂ hF₃ 4 (by b1_om) (-v₂) (-v₂ - 1) 1 (by b1_om) 0 1
    (C_k := (((2 : K)) / (c₂))) (D_k := ((c₁) / (c₂))) (div_ne_zero ((by norm_num : (2 : K) ≠ 0)) (hc2)) (div_ne_zero (hc1) (hc2)) (.XL) (.XE (.TE 0)) hcM1.1 hcM1.2.1
    0 0 _ _ (by b1_om) (by b1_om) hcM1.2.2.1 hcM1.2.2.2
  have hcM2 := c3b_gt_M2_cond v₁ v₂ v₃ hc1 hc2 hv1 hv2 hv3 hcmp hv_nz1 hv_nz2
  have hM2 := mkB1CurveBlockA_xtK hF₀ hF₁ hF₂ hF₃ 4 (by b1_om) (-v₂) (-v₂ - 1) 1 (by b1_om) 0 1
    (C_k := (((1 : K)) / (c₂))) (D_k := ((((2 : K) * c₁)) / (c₂))) (div_ne_zero ((by norm_num : (1 : K) ≠ 0)) (hc2)) (div_ne_zero ((by have h_fac : ((2 : K) * c₁) = (2 : K) * c₁ := (by ring); rw [h_fac]; exact mul_ne_zero ((by norm_num : (2 : K) ≠ 0)) hc1 : ((2 : K) * c₁) ≠ 0)) (hc2)) (.XL) (.XE (.TE 0)) hcM2.1 hcM2.2.1
    0 0 _ _ (by b1_om) (by b1_om) hcM2.2.2.1 hcM2.2.2.2
  have hcM3 := c3b_gt_M3_cond v₁ v₂ v₃ hc1 hc2 hv1 hv2 hv3 hcmp hv_nz1 hv_nz2
  have hM3 := mkB1CurveBlockA_xtK hF₀ hF₁ hF₂ hF₃ 4 (by b1_om) (-v₂) (-v₂ - 1) 1 (by b1_om) 0 1
    (C_k := (((3 : K)) / (c₂))) (D_k := ((c₁) / (c₂))) (div_ne_zero ((by norm_num : (3 : K) ≠ 0)) (hc2)) (div_ne_zero (hc1) (hc2)) (.XL) (.XE (.TE 0)) hcM3.1 hcM3.2.1
    0 0 _ _ (by b1_om) (by b1_om) hcM3.2.2.1 hcM3.2.2.2
  have hcM4 := c3b_gt_M4_cond v₁ v₂ v₃ hc1 hc2 hv1 hv2 hv3 hcmp hv_nz1 hv_nz2
  have hM4 := mkB1CurveBlockA_xtK hF₀ hF₁ hF₂ hF₃ 4 (by b1_om) (-v₂) (-v₂ - 1) 1 (by b1_om) 0 1
    (C_k := (((1 : K)) / (c₂))) (D_k := ((((3 : K) * c₁)) / (c₂))) (div_ne_zero ((by norm_num : (1 : K) ≠ 0)) (hc2)) (div_ne_zero ((by have h_fac : ((3 : K) * c₁) = (3 : K) * c₁ := (by ring); rw [h_fac]; exact mul_ne_zero ((by norm_num : (3 : K) ≠ 0)) hc1 : ((3 : K) * c₁) ≠ 0)) (hc2)) (.XL) (.XE (.TE 0)) hcM4.1 hcM4.2.1
    0 0 _ _ (by b1_om) (by b1_om) hcM4.2.2.1 hcM4.2.2.2
  have hcM5 := c3b_gt_M5_cond v₁ v₂ v₃ hc1 hc2 hv1 hv2 hv3 hcmp hv_nz1 hv_nz2
  have hM5 := mkB1CurveBlockA_xtK hF₀ hF₁ hF₂ hF₃ 4 (by b1_om) 1 0 1 (by b1_om) 0 1
    (C_k := (((2 : K)) / (c₂))) (D_k := ((((3 : K) * c₁)) / (c₂))) (div_ne_zero ((by norm_num : (2 : K) ≠ 0)) (hc2)) (div_ne_zero ((by have h_fac : ((3 : K) * c₁) = (3 : K) * c₁ := (by ring); rw [h_fac]; exact mul_ne_zero ((by norm_num : (3 : K) ≠ 0)) hc1 : ((3 : K) * c₁) ≠ 0)) (hc2)) (.XL) (.XR) hcM5.1 hcM5.2.1
    (v₂ + 1) (v₂ + 1) _ _ (by b1_om) (by b1_om) hcM5.2.2.1 hcM5.2.2.2
  have hL0 := b1_step_ord_xt_staged hF₀ hF₁ hF₂ hF₃ hM0.2.2 hM1.2.2 hM2.2.2 _ _ _ _ _ (c3b_gt_L0_cond v₁ v₂ v₃ hc1 hc2 hv1 hv2 hv3 hcmp hv_nz1 hv_nz2)
  have hL1 := b1_step_ord_xt_staged hF₀ hF₁ hF₂ hF₃ hL0.2.1 hM3.2.2 hM4.2.2 _ _ _ _ _ (c3b_gt_L1_cond v₁ v₂ v₃ hc1 hc2 hv1 hv2 hv3 hcmp hv_nz1 hv_nz2)
  have hL2 := b1_step_ord_xt_staged hF₀ hF₁ hF₂ hF₃ hL0.2.2.1 hL1.2.2.1 hM5.2.2 _ _ _ _ _ (c3b_gt_L2_cond v₁ v₂ v₃ hc1 hc2 hv1 hv2 hv3 hcmp hv_nz1 hv_nz2)
  have hL3 := b1_step_ord_xt_staged hF₀ hF₁ hF₂ hF₃ hL0.2.2.2 hL1.2.2.2 hL2.2.2.2 _ _ _ _ _ (c3b_gt_L3_cond v₁ v₂ v₃ hc1 hc2 hv1 hv2 hv3 hcmp hv_nz1 hv_nz2)
  have hR0 := b1_step_ord_xt_staged hF₀ hF₁ hF₂ hF₃ hM2.2.2 hM4.2.2 hM5.2.2 _ _ _ _ _ (c3b_gt_R0_cond v₁ v₂ v₃ hc1 hc2 hv1 hv2 hv3 hcmp hv_nz1 hv_nz2)
  have hR1 := b1_step_ord_xt_staged hF₀ hF₁ hF₂ hF₃ hM1.2.2 hM3.2.2 hR0.2.2.2 _ _ _ _ _ (c3b_gt_R1_cond v₁ v₂ v₃ hc1 hc2 hv1 hv2 hv3 hcmp hv_nz1 hv_nz2)
  have hR2 := b1_step_ord_xt_staged hF₀ hF₁ hF₂ hF₃ hM0.2.2 hR1.2.2.1 hR0.2.2.1 _ _ _ _ _ (c3b_gt_R2_cond v₁ v₂ v₃ hc1 hc2 hv1 hv2 hv3 hcmp hv_nz1 hv_nz2)
  have hR3 := b1_step_ord_xt_staged hF₀ hF₁ hF₂ hF₃ hR2.2.1 hR1.2.1 hR0.2.1 _ _ _ _ _ (c3b_gt_R3_cond v₁ v₂ v₃ hc1 hc2 hv1 hv2 hv3 hcmp hv_nz1 hv_nz2)
  refine finish_xt_chamber ⟨hM0.1, hM0.2.1⟩ ⟨hM1.1, hM1.2.1⟩ ⟨hM2.1, hM2.2.1⟩
    ⟨hM3.1, hM3.2.1⟩ ⟨hM4.1, hM4.2.1⟩ ⟨hM5.1, hM5.2.1⟩
    hL0.1 hL1.1 hL2.1 hL3.1 hR0.1 hR1.1 hR2.1 hR3.1 1 1 0 ?_
  simp only [leftPath, rightPath, step₁₂₃, step₁₂₄, step₁₃₄, step₂₃₄, onTriple, readTriple,
    Function.update_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Fin.isValue, Fin.reduceEq, ↓reduceIte]
  exact pgl2_of_ord_neK hL2.2.1 hR3.2.2.1 1 0 (by dsimp; omega)

theorem classB1_planeBpos_norm {K : Type u} [Field K] [CharZero K]
    {F₀ F₁ F₂ F₃ : RatFunc K} {v₁ v₂ v₃ : ℤ} {c₁ c₂ : K}
    (hc1 : c₁ ≠ 0) (hc2 : c₂ ≠ 0)
    (hF₀ : HasOrdVal F₀ 0 1) (hF₁ : HasOrdVal F₁ v₁ c₁)
    (hF₂ : HasOrdVal F₂ v₂ c₂) (hF₃ : HasOrdVal F₃ v₃ 1)
    (hv1 : 0 ≤ v₁) (hv2 : v₂ ≤ -2) (hv3 : v₃ = 0) :
    B1NormGoal F₀ F₁ F₂ F₃ := by
  rcases lt_trichotomy (v₁ + v₂ + 2) 0 with hlt | heq | hgt
  · exact classB1_c3b_lt_norm hc1 hc2 hF₀ hF₁ hF₂ hF₃ hv1 hv2 hv3 hlt
  · exact classB1_c3b_eq_norm hc1 hc2 hF₀ hF₁ hF₂ hF₃ (by omega) hv2 hv3
  · exact classB1_c3b_gt_norm hc1 hc2 hF₀ hF₁ hF₂ hF₃ hv1 hv2 hv3 hgt

end IntegrableSystems.Simplex.ThreeFold.ClassB1PlaneB1
