module

public import IntegrableSystems.Simplex.ThreeFold.ClassB1Staged

@[expose] public section

namespace IntegrableSystems.Simplex.ThreeFold.ClassB1PlaneA2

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
private theorem c2a_pos_gt_M0_cond {K : Type u} [Field K] [CharZero K]
    (v₁ v₂ v₃ : ℤ) {c₁ c₂ s : K}
    (hc1 : c₁ ≠ 0) (hc2 : c₂ ≠ 0) (hs : s ≠ 0)
    (hv1 : 0 ≤ v₁)
    (hv2 : v₂ = v₁)
    (hv3p : 0 < v₃)
    (hv3le : v₃ ≤ v₁)
    (hcmp : 0 < v₁ - 2 * v₃ + 1)
    (hv_nz1 : (v₃ : K) ≠ 0)
    (hs_nz1 : ((c₂ * (v₃ : K)) + s) ≠ 0) :
    XTCondQ (.XL) (-v₁ + v₃ - 1) ((v₁) * 1 + (-v₁)) ⟨4, 1, [((c₁) / (c₂))]⟩ ⟨4, 0, [c₁ * ((((1 : K)) / (c₂)))]⟩ ∧
    XTCondQ (.XE (.TE 0)) (match (.XL : XTMode) with | .XL => (-v₁ + v₃ - 1) | .XR => (v₁) * 1 + (-v₁) | .XE _ => (-v₁ + v₃ - 1)) ((v₁) * 1 + (-v₁) + (-v₁ + v₃ - 1))
      (xtAddJ (.XL) ⟨4, 1, [((c₁) / (c₂))]⟩ ⟨4, 0, [c₁ * ((((1 : K)) / (c₂)))]⟩) ⟨4, 0 + 1, [c₂ * ((((1 : K)) / (c₂))) * (((c₁) / (c₂)))]⟩ ∧
    JPDivOK (jpNeg (xtAddJ (.XE (.TE 0)) (xtAddJ (.XL) ⟨4, 1, [((c₁) / (c₂))]⟩ ⟨4, 0, [c₁ * ((((1 : K)) / (c₂)))]⟩) ⟨4, 0 + 1, [c₂ * ((((1 : K)) / (c₂))) * (((c₁) / (c₂)))]⟩)) ⟨4, 1, [((c₁) / (c₂))]⟩ ⟨2, 0, [(-(2 : K))]⟩ ∧
    JPDivOK (jpMul ⟨2, 0, [(-(2 : K))]⟩ ⟨4, 1, [((c₁) / (c₂))]⟩) ⟨4, 0, [(((1 : K)) / (c₂))]⟩ ⟨2, 1, [(-(2 : K) * c₁)]⟩ := by
  try generalize h__d2 : ((c₂ * (v₃ : K)) + s) = d__2 at *
  refine ⟨(by b1_om), ⟨by b1_om, by b1_om, by b1_om, by b1_zto, by b1_nz_goal (div_ne_zero (mul_ne_zero ((by norm_num : (2 : K) ≠ 0)) hc1) (hc2))⟩,
    ⟨by b1_om, by b1_nz_goal (div_ne_zero (hc1) (hc2)), by b1_om, by b1_om, by b1_eq⟩,
    ⟨by b1_om, by b1_nz_goal (div_ne_zero ((by norm_num : (1 : K) ≠ 0)) (hc2)), by b1_om, by b1_om, by b1_eq⟩⟩

set_option linter.unusedVariables false in
private theorem c2a_pos_gt_M1_cond {K : Type u} [Field K] [CharZero K]
    (v₁ v₂ v₃ : ℤ) {c₁ c₂ s : K}
    (hc1 : c₁ ≠ 0) (hc2 : c₂ ≠ 0) (hs : s ≠ 0)
    (hv1 : 0 ≤ v₁)
    (hv2 : v₂ = v₁)
    (hv3p : 0 < v₃)
    (hv3le : v₃ ≤ v₁)
    (hcmp : 0 < v₁ - 2 * v₃ + 1)
    (hv_nz1 : (v₃ : K) ≠ 0)
    (hs_nz1 : ((c₂ * (v₃ : K)) + s) ≠ 0) :
    XTCondQ (.XL) (-v₁ + v₃ - 1) ((v₁) * 1 + (-v₁)) ⟨4, 1, [((c₁) / (c₂))]⟩ ⟨4, 0, [c₁ * ((((2 : K)) / (c₂)))]⟩ ∧
    XTCondQ (.XE (.TE 0)) (match (.XL : XTMode) with | .XL => (-v₁ + v₃ - 1) | .XR => (v₁) * 1 + (-v₁) | .XE _ => (-v₁ + v₃ - 1)) ((v₁) * 1 + (-v₁) + (-v₁ + v₃ - 1))
      (xtAddJ (.XL) ⟨4, 1, [((c₁) / (c₂))]⟩ ⟨4, 0, [c₁ * ((((2 : K)) / (c₂)))]⟩) ⟨4, 0 + 1, [c₂ * ((((2 : K)) / (c₂))) * (((c₁) / (c₂)))]⟩ ∧
    JPDivOK (jpNeg (xtAddJ (.XE (.TE 0)) (xtAddJ (.XL) ⟨4, 1, [((c₁) / (c₂))]⟩ ⟨4, 0, [c₁ * ((((2 : K)) / (c₂)))]⟩) ⟨4, 0 + 1, [c₂ * ((((2 : K)) / (c₂))) * (((c₁) / (c₂)))]⟩)) ⟨4, 1, [((c₁) / (c₂))]⟩ ⟨2, 0, [(-(3 : K))]⟩ ∧
    JPDivOK (jpMul ⟨2, 0, [(-(3 : K))]⟩ ⟨4, 1, [((c₁) / (c₂))]⟩) ⟨4, 0, [(((2 : K)) / (c₂))]⟩ ⟨2, 1, [(((-(3 : K) * c₁)) / ((2 : K)))]⟩ := by
  try generalize h__d2 : ((c₂ * (v₃ : K)) + s) = d__2 at *
  refine ⟨(by b1_om), ⟨by b1_om, by b1_om, by b1_om, by b1_zto, by b1_nz_goal (div_ne_zero (mul_ne_zero ((by norm_num : (3 : K) ≠ 0)) hc1) (hc2))⟩,
    ⟨by b1_om, by b1_nz_goal (div_ne_zero (hc1) (hc2)), by b1_om, by b1_om, by b1_eq⟩,
    ⟨by b1_om, by b1_nz_goal (div_ne_zero ((by norm_num : (2 : K) ≠ 0)) (hc2)), by b1_om, by b1_om, by b1_eq⟩⟩

set_option linter.unusedVariables false in
private theorem c2a_pos_gt_M2_cond {K : Type u} [Field K] [CharZero K]
    (v₁ v₂ v₃ : ℤ) {c₁ c₂ s : K}
    (hc1 : c₁ ≠ 0) (hc2 : c₂ ≠ 0) (hs : s ≠ 0)
    (hv1 : 0 ≤ v₁)
    (hv2 : v₂ = v₁)
    (hv3p : 0 < v₃)
    (hv3le : v₃ ≤ v₁)
    (hcmp : 0 < v₁ - 2 * v₃ + 1)
    (hv_nz1 : (v₃ : K) ≠ 0)
    (hs_nz1 : ((c₂ * (v₃ : K)) + s) ≠ 0) :
    XTCondQ (.XL) (-v₁ + v₃ - 1) ((v₁) * 1 + (-v₁)) ⟨4, 1, [((((2 : K) * c₁)) / (c₂))]⟩ ⟨4, 0, [c₁ * ((((1 : K)) / (c₂)))]⟩ ∧
    XTCondQ (.XE (.TE 0)) (match (.XL : XTMode) with | .XL => (-v₁ + v₃ - 1) | .XR => (v₁) * 1 + (-v₁) | .XE _ => (-v₁ + v₃ - 1)) ((v₁) * 1 + (-v₁) + (-v₁ + v₃ - 1))
      (xtAddJ (.XL) ⟨4, 1, [((((2 : K) * c₁)) / (c₂))]⟩ ⟨4, 0, [c₁ * ((((1 : K)) / (c₂)))]⟩) ⟨4, 0 + 1, [c₂ * ((((1 : K)) / (c₂))) * (((((2 : K) * c₁)) / (c₂)))]⟩ ∧
    JPDivOK (jpNeg (xtAddJ (.XE (.TE 0)) (xtAddJ (.XL) ⟨4, 1, [((((2 : K) * c₁)) / (c₂))]⟩ ⟨4, 0, [c₁ * ((((1 : K)) / (c₂)))]⟩) ⟨4, 0 + 1, [c₂ * ((((1 : K)) / (c₂))) * (((((2 : K) * c₁)) / (c₂)))]⟩)) ⟨4, 1, [((((2 : K) * c₁)) / (c₂))]⟩ ⟨2, 0, [(-(2 : K))]⟩ ∧
    JPDivOK (jpMul ⟨2, 0, [(-(2 : K))]⟩ ⟨4, 1, [((((2 : K) * c₁)) / (c₂))]⟩) ⟨4, 0, [(((1 : K)) / (c₂))]⟩ ⟨2, 1, [(-(4 : K) * c₁)]⟩ := by
  try generalize h__d2 : ((c₂ * (v₃ : K)) + s) = d__2 at *
  refine ⟨(by b1_om), ⟨by b1_om, by b1_om, by b1_om, by b1_zto, by b1_nz_goal (div_ne_zero (mul_ne_zero ((by norm_num : (4 : K) ≠ 0)) hc1) (hc2))⟩,
    ⟨by b1_om, by b1_nz_goal (div_ne_zero ((by have h_fac : ((2 : K) * c₁) = (2 : K) * c₁ := (by ring); rw [h_fac]; exact mul_ne_zero ((by norm_num : (2 : K) ≠ 0)) hc1 : ((2 : K) * c₁) ≠ 0)) (hc2)), by b1_om, by b1_om, by b1_eq⟩,
    ⟨by b1_om, by b1_nz_goal (div_ne_zero ((by norm_num : (1 : K) ≠ 0)) (hc2)), by b1_om, by b1_om, by b1_eq⟩⟩

set_option linter.unusedVariables false in
private theorem c2a_pos_gt_M3_cond {K : Type u} [Field K] [CharZero K]
    (v₁ v₂ v₃ : ℤ) {c₁ c₂ s : K}
    (hc1 : c₁ ≠ 0) (hc2 : c₂ ≠ 0) (hs : s ≠ 0)
    (hv1 : 0 ≤ v₁)
    (hv2 : v₂ = v₁)
    (hv3p : 0 < v₃)
    (hv3le : v₃ ≤ v₁)
    (hcmp : 0 < v₁ - 2 * v₃ + 1)
    (hv_nz1 : (v₃ : K) ≠ 0)
    (hs_nz1 : ((c₂ * (v₃ : K)) + s) ≠ 0) :
    XTCondQ (.XL) (-v₁ + v₃ - 1) ((v₁) * 1 + (-v₁)) ⟨4, 1, [((c₁) / (c₂))]⟩ ⟨4, 0, [c₁ * ((((3 : K)) / (c₂)))]⟩ ∧
    XTCondQ (.XE (.TE 0)) (match (.XL : XTMode) with | .XL => (-v₁ + v₃ - 1) | .XR => (v₁) * 1 + (-v₁) | .XE _ => (-v₁ + v₃ - 1)) ((v₁) * 1 + (-v₁) + (-v₁ + v₃ - 1))
      (xtAddJ (.XL) ⟨4, 1, [((c₁) / (c₂))]⟩ ⟨4, 0, [c₁ * ((((3 : K)) / (c₂)))]⟩) ⟨4, 0 + 1, [c₂ * ((((3 : K)) / (c₂))) * (((c₁) / (c₂)))]⟩ ∧
    JPDivOK (jpNeg (xtAddJ (.XE (.TE 0)) (xtAddJ (.XL) ⟨4, 1, [((c₁) / (c₂))]⟩ ⟨4, 0, [c₁ * ((((3 : K)) / (c₂)))]⟩) ⟨4, 0 + 1, [c₂ * ((((3 : K)) / (c₂))) * (((c₁) / (c₂)))]⟩)) ⟨4, 1, [((c₁) / (c₂))]⟩ ⟨2, 0, [(-(4 : K))]⟩ ∧
    JPDivOK (jpMul ⟨2, 0, [(-(4 : K))]⟩ ⟨4, 1, [((c₁) / (c₂))]⟩) ⟨4, 0, [(((3 : K)) / (c₂))]⟩ ⟨2, 1, [(((-(4 : K) * c₁)) / ((3 : K)))]⟩ := by
  try generalize h__d2 : ((c₂ * (v₃ : K)) + s) = d__2 at *
  refine ⟨(by b1_om), ⟨by b1_om, by b1_om, by b1_om, by b1_zto, by b1_nz_goal (div_ne_zero (mul_ne_zero ((by norm_num : (4 : K) ≠ 0)) hc1) (hc2))⟩,
    ⟨by b1_om, by b1_nz_goal (div_ne_zero (hc1) (hc2)), by b1_om, by b1_om, by b1_eq⟩,
    ⟨by b1_om, by b1_nz_goal (div_ne_zero ((by norm_num : (3 : K) ≠ 0)) (hc2)), by b1_om, by b1_om, by b1_eq⟩⟩

set_option linter.unusedVariables false in
private theorem c2a_pos_gt_M4_cond {K : Type u} [Field K] [CharZero K]
    (v₁ v₂ v₃ : ℤ) {c₁ c₂ s : K}
    (hc1 : c₁ ≠ 0) (hc2 : c₂ ≠ 0) (hs : s ≠ 0)
    (hv1 : 0 ≤ v₁)
    (hv2 : v₂ = v₁)
    (hv3p : 0 < v₃)
    (hv3le : v₃ ≤ v₁)
    (hcmp : 0 < v₁ - 2 * v₃ + 1)
    (hv_nz1 : (v₃ : K) ≠ 0)
    (hs_nz1 : ((c₂ * (v₃ : K)) + s) ≠ 0) :
    XTCondQ (.XL) (-v₁ + v₃ - 1) ((v₁) * 1 + (-v₁)) ⟨4, 1, [((((3 : K) * c₁)) / (c₂))]⟩ ⟨4, 0, [c₁ * ((((1 : K)) / (c₂)))]⟩ ∧
    XTCondQ (.XE (.TE 0)) (match (.XL : XTMode) with | .XL => (-v₁ + v₃ - 1) | .XR => (v₁) * 1 + (-v₁) | .XE _ => (-v₁ + v₃ - 1)) ((v₁) * 1 + (-v₁) + (-v₁ + v₃ - 1))
      (xtAddJ (.XL) ⟨4, 1, [((((3 : K) * c₁)) / (c₂))]⟩ ⟨4, 0, [c₁ * ((((1 : K)) / (c₂)))]⟩) ⟨4, 0 + 1, [c₂ * ((((1 : K)) / (c₂))) * (((((3 : K) * c₁)) / (c₂)))]⟩ ∧
    JPDivOK (jpNeg (xtAddJ (.XE (.TE 0)) (xtAddJ (.XL) ⟨4, 1, [((((3 : K) * c₁)) / (c₂))]⟩ ⟨4, 0, [c₁ * ((((1 : K)) / (c₂)))]⟩) ⟨4, 0 + 1, [c₂ * ((((1 : K)) / (c₂))) * (((((3 : K) * c₁)) / (c₂)))]⟩)) ⟨4, 1, [((((3 : K) * c₁)) / (c₂))]⟩ ⟨2, 0, [(-(2 : K))]⟩ ∧
    JPDivOK (jpMul ⟨2, 0, [(-(2 : K))]⟩ ⟨4, 1, [((((3 : K) * c₁)) / (c₂))]⟩) ⟨4, 0, [(((1 : K)) / (c₂))]⟩ ⟨2, 1, [(-(6 : K) * c₁)]⟩ := by
  try generalize h__d2 : ((c₂ * (v₃ : K)) + s) = d__2 at *
  refine ⟨(by b1_om), ⟨by b1_om, by b1_om, by b1_om, by b1_zto, by b1_nz_goal (div_ne_zero (mul_ne_zero ((by norm_num : (6 : K) ≠ 0)) hc1) (hc2))⟩,
    ⟨by b1_om, by b1_nz_goal (div_ne_zero ((by have h_fac : ((3 : K) * c₁) = (3 : K) * c₁ := (by ring); rw [h_fac]; exact mul_ne_zero ((by norm_num : (3 : K) ≠ 0)) hc1 : ((3 : K) * c₁) ≠ 0)) (hc2)), by b1_om, by b1_om, by b1_eq⟩,
    ⟨by b1_om, by b1_nz_goal (div_ne_zero ((by norm_num : (1 : K) ≠ 0)) (hc2)), by b1_om, by b1_om, by b1_eq⟩⟩

set_option linter.unusedVariables false in
private theorem c2a_pos_gt_M5_cond {K : Type u} [Field K] [CharZero K]
    (v₁ v₂ v₃ : ℤ) {c₁ c₂ s : K}
    (hc1 : c₁ ≠ 0) (hc2 : c₂ ≠ 0) (hs : s ≠ 0)
    (hv1 : 0 ≤ v₁)
    (hv2 : v₂ = v₁)
    (hv3p : 0 < v₃)
    (hv3le : v₃ ≤ v₁)
    (hcmp : 0 < v₁ - 2 * v₃ + 1)
    (hv_nz1 : (v₃ : K) ≠ 0)
    (hs_nz1 : ((c₂ * (v₃ : K)) + s) ≠ 0) :
    XTCondQ (.XL) v₃ ((v₁) * 1 + 1) ⟨4, 1, [((((3 : K) * c₁)) / (c₂))]⟩ ⟨4, 0, [c₁ * (((s) / (c₂)))]⟩ ∧
    XTCondQ (.XL) (match (.XL : XTMode) with | .XL => v₃ | .XR => (v₁) * 1 + 1 | .XE _ => v₃) ((v₁) * 1 + 1 + v₃)
      (xtAddJ (.XL) ⟨4, 1, [((((3 : K) * c₁)) / (c₂))]⟩ ⟨4, 0, [c₁ * (((s) / (c₂)))]⟩) ⟨4, 0 + 1, [c₂ * (((s) / (c₂))) * (((((3 : K) * c₁)) / (c₂)))]⟩ ∧
    JPDivOK (jpNeg (xtAddJ (.XL) (xtAddJ (.XL) ⟨4, 1, [((((3 : K) * c₁)) / (c₂))]⟩ ⟨4, 0, [c₁ * (((s) / (c₂)))]⟩) ⟨4, 0 + 1, [c₂ * (((s) / (c₂))) * (((((3 : K) * c₁)) / (c₂)))]⟩)) ⟨4, 1, [((((3 : K) * c₁)) / (c₂))]⟩ ⟨2, 0, [(-(1 : K))]⟩ ∧
    JPDivOK (jpMul ⟨2, 0, [(-(1 : K))]⟩ ⟨4, 1, [((((3 : K) * c₁)) / (c₂))]⟩) ⟨4, 0, [((s) / (c₂))]⟩ ⟨2, 1, [(((-(3 : K) * c₁)) / (s))]⟩ := by
  try generalize h__d2 : ((c₂ * (v₃ : K)) + s) = d__2 at *
  refine ⟨(by b1_om), (by b1_om),
    ⟨by b1_om, by b1_nz_goal (div_ne_zero ((by have h_fac : ((3 : K) * c₁) = (3 : K) * c₁ := (by ring); rw [h_fac]; exact mul_ne_zero ((by norm_num : (3 : K) ≠ 0)) hc1 : ((3 : K) * c₁) ≠ 0)) (hc2)), by b1_om, by b1_om, by b1_eq⟩,
    ⟨by b1_om, by b1_nz_goal (div_ne_zero (hs) (hc2)), by b1_om, by b1_om, by b1_eq⟩⟩

set_option linter.unusedVariables false in
set_option maxHeartbeats 2400000 in
private theorem c2a_pos_gt_L0_cond {K : Type u} [Field K] [CharZero K]
    (v₁ v₂ v₃ : ℤ) {c₁ c₂ s : K}
    (hc1 : c₁ ≠ 0) (hc2 : c₂ ≠ 0) (hs : s ≠ 0)
    (hv1 : 0 ≤ v₁)
    (hv2 : v₂ = v₁)
    (hv3p : 0 < v₃)
    (hv3le : v₃ ≤ v₁)
    (hcmp : 0 < v₁ - 2 * v₃ + 1)
    (hv_nz1 : (v₃ : K) ≠ 0)
    (hs_nz1 : ((c₂ * (v₃ : K)) + s) ≠ 0) :
    B1StepStgCond ⟨.XE (.TL), .XR, .XE (.TL), .XL, .XL, .XE (.TR), .XL, .XE (.TE 0), .XR, .XL, .XL, .XL, .XE (.TE 0), .XL, .XL, .XL⟩ (v₁) (v₁) (v₃) c₁ c₂
      ⟨(-v₃), 0, (-v₁), (-v₁ + v₃ - 1)⟩ ⟨(-v₃), 0, (-v₁), (-v₁ + v₃ - 1)⟩ ⟨(-v₃), 0, (-v₁), (-v₁ + v₃ - 1)⟩
      ⟨⟨2, 0, [(-(2 : K))]⟩, ⟨2, 1, [(-(2 : K) * c₁)]⟩, ⟨4, 0, [(((1 : K)) / (c₂))]⟩, ⟨4, 1, [((c₁) / (c₂))]⟩⟩
      ⟨⟨2, 0, [(-(3 : K))]⟩, ⟨2, 1, [(((-(3 : K) * c₁)) / ((2 : K)))]⟩, ⟨4, 0, [(((2 : K)) / (c₂))]⟩, ⟨4, 1, [((c₁) / (c₂))]⟩⟩
      ⟨⟨2, 0, [(-(2 : K))]⟩, ⟨2, 1, [(-(4 : K) * c₁)]⟩, ⟨4, 0, [(((1 : K)) / (c₂))]⟩, ⟨4, 1, [((((2 : K) * c₁)) / (c₂))]⟩⟩
      ⟨(v₁ - v₂ - v₃), (3 * v₁ - 2 * v₂ - v₃ + 1), (-v₂), (2 * v₁ - 2 * v₂)⟩ ⟨(-v₁ + v₂ - v₃), (2 * v₁ - v₃ + 2), (-2 * v₁ - 1), (v₁ - v₂)⟩ ⟨(-3 * v₁ + 2 * v₂ - 1), (-3 * v₁ + 2 * v₂ + v₃ - 1), (-3 * v₁ + v₂ + v₃ - 1), (-3 * v₁ + v₂ + 2 * v₃ - 2)⟩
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
       ⟨2, 0, [c₂, (-(8 : K) * (v₁ : K) * c₁ * c₂)]⟩,
       ⟨2, 0, [(1 : K), (-(8 : K) * (v₃ : K) * c₁)]⟩,
       ⟨2, 0, [c₁, ((8 : K) * (v₁ : K) * c₁ * c₁)]⟩,
       ⟨2, 0, [c₂, ((8 : K) * (v₁ : K) * c₁ * c₂)]⟩,
       ⟨1, 0, [(1 : K)]⟩,
       ⟨1, 0, [c₁]⟩,
       ⟨2, 0, [c₂, (-(8 : K) * (v₁ : K) * c₁ * c₂)]⟩,
       ⟨2, 0, [(1 : K), (-(8 : K) * (v₃ : K) * c₁)]⟩,
       ⟨2, 0, [(((-(2 : K) * c₁)) / (c₂)), ((((16 : K) * (v₁ : K) * c₁ * c₁ + (16 : K) * c₁ * c₁)) / (c₂))]⟩,
       ⟨2, 0, [(4 : K), ((16 : K) * (v₁ : K) * c₁ - (48 : K) * (v₃ : K) * c₁ + (16 : K) * c₁)]⟩,
       ⟨2, 1, [((((8 : K) * c₁)) / (c₂)), ((((32 : K) * (v₁ : K) * c₁ * c₁ - (96 : K) * (v₃ : K) * c₁ * c₁ + (32 : K) * c₁ * c₁)) / (c₂))]⟩,
       ⟨2, 1, [(((-(8 : K) * c₁ * c₁)) / (c₂ * c₂)), (((-(64 : K) * (v₁ : K) * c₁ * c₁ * c₁)) / (c₂ * c₂))]⟩,
       ⟨2, 1, [(((-(8 : K) * c₁)) / (c₂)), (((-(64 : K) * (v₁ : K) * c₁ * c₁)) / (c₂))]⟩,
       ⟨2, 2, [((((2 : K) * c₁ * c₁)) / (c₂ * c₂)), (((-(16 : K) * (v₃ : K) * c₁ * c₁ * c₁)) / (c₂ * c₂))]⟩,
       ⟨2, 3, [((((2 : K) * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂)), (((-(16 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ - (16 : K) * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂))]⟩,
       ⟨1, 2, [((((2 : K) * c₁ * c₁)) / (c₂ * c₂))]⟩,
       ⟨2, 4, [((((16 : K) * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂ * c₂)), (((-(128 : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨2, 4, [((((32 : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂ * c₂ * c₂)), ((((256 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (256 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨2, 4, [((((160 : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂ * c₂ * c₂)), ((((1280 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (2560 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨2, 5, [(((-(32 : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂ * c₂ * c₂)), ((((256 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨2, 4, [((((32 : K) * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂ * c₂)), ((((256 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (256 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨2, 4, [((((32 : K) * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂ * c₂)), ((((256 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (256 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨2, 0, [(-(5 : K)), ((40 : K) * (v₃ : K) * c₁)]⟩,
       ⟨2, 1, [(1 : K), (-(8 : K) * (v₁ : K) * c₁ + (8 : K) * (v₃ : K) * c₁ - (8 : K) * c₁)]⟩,
       ⟨2, 0, [(((-c₂)) / (c₁))]⟩,
       ⟨2, 0, [(((-(1 : K))) / ((5 : K))), (((-(8 : K) * (v₃ : K) * c₁)) / ((5 : K)))]⟩,
       ⟨2, -1, [(1 : K), ((8 : K) * (v₁ : K) * c₁ - (8 : K) * (v₃ : K) * c₁ + (8 : K) * c₁)]⟩,
       ⟨2, 0, [(((-c₁)) / (c₂))]⟩,
       ⟨⟨2, 0, [(((-(6 : K))) / ((5 : K))), (((-(48 : K) * (v₃ : K) * c₁)) / ((5 : K)))]⟩, ⟨2, 0, [((6 : K) * c₁), ((48 : K) * (v₁ : K) * c₁ * c₁ - (48 : K) * (v₃ : K) * c₁ * c₁ + (48 : K) * c₁ * c₁)]⟩, ⟨2, 0, [(((2 : K)) / ((5 : K) * c₂)), ((((16 : K) * (v₃ : K) * c₁ - (16 : K) * c₁)) / ((5 : K) * c₂))]⟩, ⟨2, 0, [(((-(2 : K) * c₁)) / (c₂)), (((-(16 : K) * (v₁ : K) * c₁ * c₁ + (16 : K) * (v₃ : K) * c₁ * c₁ - (16 : K) * c₁ * c₁)) / (c₂))]⟩⟩,
       ⟨⟨2, 0, [(-(5 : K)), ((40 : K) * (v₃ : K) * c₁)]⟩, ⟨2, -1, [(((-(5 : K) * c₂)) / ((8 : K))), ((5 : K) * (v₃ : K) * c₁ * c₂ - (5 : K) * c₁ * c₂)]⟩, ⟨2, 1, [(((-(8 : K) * c₁)) / (c₂ * c₂))]⟩, ⟨2, 0, [(((-c₁)) / (c₂))]⟩⟩,
       ⟨⟨1, 1, [(1 : K)]⟩, ⟨1, 2, [((2 : K) * c₁)]⟩, ⟨1, 1, [(((-(1 : K))) / (c₂))]⟩, ⟨1, 2, [(((-(2 : K) * c₁)) / (c₂))]⟩⟩⟩ := by
  dsimp (config := { zeta := true, beta := true, iota := true, proj := true }) only [B1StepStgCond]
  try generalize h__d2 : ((c₂ * (v₃ : K)) + s) = d__2 at *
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
private theorem c2a_pos_gt_L1_cond {K : Type u} [Field K] [CharZero K]
    (v₁ v₂ v₃ : ℤ) {c₁ c₂ s : K}
    (hc1 : c₁ ≠ 0) (hc2 : c₂ ≠ 0) (hs : s ≠ 0)
    (hv1 : 0 ≤ v₁)
    (hv2 : v₂ = v₁)
    (hv3p : 0 < v₃)
    (hv3le : v₃ ≤ v₁)
    (hcmp : 0 < v₁ - 2 * v₃ + 1)
    (hv_nz1 : (v₃ : K) ≠ 0)
    (hs_nz1 : ((c₂ * (v₃ : K)) + s) ≠ 0) :
    B1StepStgCond ⟨.XE (.TL), .XR, .XE (.TL), .XL, .XL, .XE (.TR), .XL, .XE (.TE 0), .XR, .XL, .XE (.TE 0), .XL, .XE (.TE 0), .XL, .XL, .XL⟩ (v₁) (v₁) (v₃) c₁ c₂
      ⟨(v₁ - v₂ - v₃), (3 * v₁ - 2 * v₂ - v₃ + 1), (-v₂), (2 * v₁ - 2 * v₂)⟩ ⟨(-v₃), 0, (-v₁), (-v₁ + v₃ - 1)⟩ ⟨(-v₃), 0, (-v₁), (-v₁ + v₃ - 1)⟩
      ⟨⟨2, 0, [(((-(6 : K))) / ((5 : K))), (((-(48 : K) * (v₃ : K) * c₁)) / ((5 : K)))]⟩, ⟨2, 0, [((6 : K) * c₁), ((48 : K) * (v₁ : K) * c₁ * c₁ - (48 : K) * (v₃ : K) * c₁ * c₁ + (48 : K) * c₁ * c₁)]⟩, ⟨2, 0, [(((2 : K)) / ((5 : K) * c₂)), ((((16 : K) * (v₃ : K) * c₁ - (16 : K) * c₁)) / ((5 : K) * c₂))]⟩, ⟨2, 0, [(((-(2 : K) * c₁)) / (c₂)), (((-(16 : K) * (v₁ : K) * c₁ * c₁ + (16 : K) * (v₃ : K) * c₁ * c₁ - (16 : K) * c₁ * c₁)) / (c₂))]⟩⟩
      ⟨⟨2, 0, [(-(4 : K))]⟩, ⟨2, 1, [(((-(4 : K) * c₁)) / ((3 : K)))]⟩, ⟨4, 0, [(((3 : K)) / (c₂))]⟩, ⟨4, 1, [((c₁) / (c₂))]⟩⟩
      ⟨⟨2, 0, [(-(2 : K))]⟩, ⟨2, 1, [(-(6 : K) * c₁)]⟩, ⟨4, 0, [(((1 : K)) / (c₂))]⟩, ⟨4, 1, [((((3 : K) * c₁)) / (c₂))]⟩⟩
      ⟨(v₁ - v₂ - v₃), (3 * v₁ - 2 * v₂ - v₃ + 1), (-v₂), (2 * v₁ - 2 * v₂)⟩ ⟨(-v₃), (2 * v₁ - v₃ + 2), (-v₁ - v₂ - 1), (v₁ - v₂)⟩ ⟨(-v₃), (-3 * v₁ + 2 * v₂ + v₃ - 1), (-v₂), (-3 * v₁ + v₂ + 2 * v₃ - 2)⟩
      ⟨⟨2, 0, [((((12 : K) * c₁)) / ((5 : K) * c₂)), ((((96 : K) * (v₁ : K) * c₁ * c₁ + (96 : K) * c₁ * c₁)) / ((5 : K) * c₂))]⟩,
       ⟨2, 1, [(((-(4 : K) * c₁)) / (c₂))]⟩,
       ⟨2, 1, [(((-(6 : K) * c₁)) / (c₂))]⟩,
       ⟨2, 0, [(((24 : K)) / ((5 : K))), ((((192 : K) * (v₃ : K) * c₁)) / ((5 : K)))]⟩,
       ⟨2, 0, [(((-(4 : K))) / ((5 : K) * c₂)), (((-(32 : K) * (v₃ : K) * c₁ + (140 : K) * c₁)) / ((5 : K) * c₂))]⟩,
       ⟨2, 1, [(((-(54 : K) * c₁)) / ((5 : K) * c₂ * c₂)), (((-(432 : K) * (v₃ : K) * c₁ * c₁)) / ((5 : K) * c₂ * c₂))]⟩,
       ⟨2, 0, [(((-(2 : K) * c₁)) / (c₂ * c₂)), (((-(16 : K) * (v₁ : K) * c₁ * c₁ + (16 : K) * (v₃ : K) * c₁ * c₁ + (38 : K) * c₁ * c₁)) / (c₂ * c₂))]⟩,
       ⟨2, 2, [((((3 : K) * c₁ * c₁)) / (c₂ * c₂))]⟩,
       ⟨2, 0, [((((96 : K) * c₁)) / ((5 : K) * c₂)), ((((768 : K) * (v₁ : K) * c₁ * c₁ + (768 : K) * c₁ * c₁)) / ((5 : K) * c₂))]⟩,
       ⟨2, 2, [((((12 : K) * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂)), ((((96 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ - (96 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ + (96 : K) * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂))]⟩,
       ⟨2, 2, [(((-(72 : K) * c₁ * c₁ * c₁)) / (c₂ * c₂)), (((-(576 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ + (576 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ - (576 : K) * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂))]⟩,
       ⟨2, 2, [(((-(144 : K) * c₁ * c₁)) / ((5 : K) * c₂)), (((-(1152 : K) * (v₃ : K) * c₁ * c₁ * c₁)) / ((5 : K) * c₂))]⟩,
       ⟨2, 1, [((((16 : K) * c₁ * c₁)) / ((3 : K) * c₂)), ((((128 : K) * (v₁ : K) * c₁ * c₁ * c₁ - (128 : K) * (v₃ : K) * c₁ * c₁ * c₁ + (560 : K) * c₁ * c₁ * c₁)) / ((3 : K) * c₂))]⟩,
       ⟨2, 2, [((((288 : K) * c₁ * c₁ * c₁)) / ((5 : K) * c₂ * c₂ * c₂)), ((((2304 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ + (2304 : K) * c₁ * c₁ * c₁ * c₁)) / ((5 : K) * c₂ * c₂ * c₂))]⟩,
       ⟨2, 0, [(-(24 : K) * c₁), (-(192 : K) * (v₁ : K) * c₁ * c₁ + (192 : K) * (v₃ : K) * c₁ * c₁ - (192 : K) * c₁ * c₁)]⟩,
       ⟨2, 0, [((((4 : K) * c₁)) / (c₂)), ((((32 : K) * (v₁ : K) * c₁ * c₁ - (32 : K) * (v₃ : K) * c₁ * c₁ + (32 : K) * c₁ * c₁)) / (c₂))]⟩,
       ⟨2, -1, [(((-(5 : K) * c₂ * c₂)) / ((54 : K) * c₁)), ((((40 : K) * (v₃ : K) * c₂ * c₂ - (135 : K) * c₂ * c₂)) / ((54 : K)))]⟩,
       ⟨2, 2, [(((-(3 : K) * c₁)) / ((2 : K))), ((12 : K) * (v₁ : K) * c₁ * c₁ - (12 : K) * (v₃ : K) * c₁ * c₁ + (12 : K) * c₁ * c₁)]⟩,
       ⟨2, 0, [(1 : K), (-(35 : K) * c₁)]⟩,
       ⟨2, 0, [(1 : K), ((27 : K) * c₁)]⟩,
       ⟨2, 0, [(1 : K), (-(27 : K) * c₁)]⟩,
       ⟨2, 0, [c₁, (-(35 : K) * (v₁ : K) * c₁ * c₁)]⟩,
       ⟨2, 0, [c₂, (-(35 : K) * (v₁ : K) * c₁ * c₂)]⟩,
       ⟨2, 0, [(1 : K), (-(35 : K) * (v₃ : K) * c₁)]⟩,
       ⟨2, 0, [c₁, ((27 : K) * (v₁ : K) * c₁ * c₁)]⟩,
       ⟨2, 0, [c₂, ((27 : K) * (v₁ : K) * c₁ * c₂)]⟩,
       ⟨1, 0, [(1 : K)]⟩,
       ⟨1, 0, [c₁]⟩,
       ⟨2, 0, [c₂, (-(27 : K) * (v₁ : K) * c₁ * c₂)]⟩,
       ⟨2, 0, [(1 : K), (-(27 : K) * (v₃ : K) * c₁)]⟩,
       ⟨2, 0, [(((-(4 : K) * c₁)) / ((5 : K) * c₂)), ((((140 : K) * (v₁ : K) * c₁ * c₁ - (32 : K) * (v₃ : K) * c₁ * c₁ + (140 : K) * c₁ * c₁)) / ((5 : K) * c₂))]⟩,
       ⟨2, 0, [(4 : K), ((28 : K) * (v₁ : K) * c₁ - (136 : K) * (v₃ : K) * c₁ + (28 : K) * c₁)]⟩,
       ⟨2, 0, [(((-(16 : K) * c₁)) / (c₂)), (((-(240 : K) * (v₁ : K) * c₁ * c₁ + (672 : K) * (v₃ : K) * c₁ * c₁ - (240 : K) * c₁ * c₁)) / (c₂))]⟩,
       ⟨2, 1, [(((-(54 : K) * c₁ * c₁)) / ((5 : K) * c₂ * c₂)), (((-(1458 : K) * (v₁ : K) * c₁ * c₁ * c₁ - (432 : K) * (v₃ : K) * c₁ * c₁ * c₁)) / ((5 : K) * c₂ * c₂))]⟩,
       ⟨2, 1, [(((-(54 : K) * c₁)) / ((5 : K) * c₂)), (((-(1458 : K) * (v₁ : K) * c₁ * c₁ - (432 : K) * (v₃ : K) * c₁ * c₁)) / ((5 : K) * c₂))]⟩,
       ⟨2, 2, [((((3 : K) * c₁ * c₁)) / (c₂ * c₂)), (((-(81 : K) * (v₃ : K) * c₁ * c₁ * c₁)) / (c₂ * c₂))]⟩,
       ⟨2, 2, [(((-(6 : K) * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂)), ((((114 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ + (48 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ + (114 : K) * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂))]⟩,
       ⟨2, 2, [((((3 : K) * c₁ * c₁)) / (c₂ * c₂))]⟩,
       ⟨2, 3, [(((-(486 : K) * c₁ * c₁ * c₁ * c₁)) / ((5 : K) * c₂ * c₂ * c₂ * c₂)), (((-(6966 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (1296 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (6156 : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / ((5 : K) * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨2, 3, [(((-(648 : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / ((5 : K) * c₂ * c₂ * c₂ * c₂ * c₂)), (((-(22680 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (17496 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (5184 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / ((5 : K) * c₂ * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨2, 3, [(((-(14904 : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / ((25 : K) * c₂ * c₂ * c₂ * c₂ * c₂)), (((-(504144 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (769824 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (101736 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / ((25 : K) * c₂ * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 3, [(((-(1944 : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / ((5 : K) * c₂ * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨2, 3, [(((-(648 : K) * c₁ * c₁ * c₁ * c₁)) / ((5 : K) * c₂ * c₂ * c₂ * c₂)), (((-(22680 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (17496 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (5184 : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / ((5 : K) * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨2, 3, [(((-(648 : K) * c₁ * c₁ * c₁ * c₁)) / ((5 : K) * c₂ * c₂ * c₂ * c₂)), (((-(22680 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (17496 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (5184 : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / ((5 : K) * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨2, 0, [(((-(23 : K))) / ((5 : K))), ((((27 : K) * (v₁ : K) * c₁ + (567 : K) * (v₃ : K) * c₁ + (27 : K) * c₁)) / ((5 : K)))]⟩,
       ⟨1, 0, [(-(3 : K))]⟩,
       ⟨2, 0, [(((-c₂)) / (c₁))]⟩,
       ⟨1, 0, [(((-(5 : K))) / ((23 : K)))]⟩,
       ⟨1, 0, [(((-(1 : K))) / ((3 : K)))]⟩,
       ⟨2, 0, [(((-c₁)) / (c₂))]⟩,
       ⟨⟨1, 0, [(((-(24 : K))) / ((23 : K)))]⟩, ⟨1, 0, [((8 : K) * c₁)]⟩, ⟨1, 0, [(((4 : K)) / ((23 : K) * c₂))]⟩, ⟨1, 0, [(((-(4 : K) * c₁)) / ((3 : K) * c₂))]⟩⟩,
       ⟨⟨2, 0, [(((-(23 : K))) / ((5 : K))), ((((27 : K) * (v₁ : K) * c₁ + (567 : K) * (v₃ : K) * c₁ + (27 : K) * c₁)) / ((5 : K)))]⟩, ⟨2, -1, [(((-(23 : K) * c₂)) / ((54 : K))), ((((27 : K) * (v₁ : K) * c₁ * c₂ + (751 : K) * (v₃ : K) * c₁ * c₂ - (594 : K) * c₁ * c₂)) / ((54 : K)))]⟩, ⟨2, 1, [(((-(54 : K) * c₁)) / ((5 : K) * c₂ * c₂)), (((-(432 : K) * (v₃ : K) * c₁ * c₁)) / ((5 : K) * c₂ * c₂))]⟩, ⟨2, 0, [(((-c₁)) / (c₂))]⟩⟩,
       ⟨⟨1, 0, [(-(3 : K))]⟩, ⟨1, 2, [((((9 : K) * c₁)) / ((2 : K)))]⟩, ⟨1, 0, [(((2 : K)) / (c₂))]⟩, ⟨1, 2, [(((-(3 : K) * c₁)) / (c₂))]⟩⟩⟩ := by
  dsimp (config := { zeta := true, beta := true, iota := true, proj := true }) only [B1StepStgCond]
  try generalize h__d2 : ((c₂ * (v₃ : K)) + s) = d__2 at *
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
private theorem c2a_pos_gt_L2_cond {K : Type u} [Field K] [CharZero K]
    (v₁ v₂ v₃ : ℤ) {c₁ c₂ s : K}
    (hc1 : c₁ ≠ 0) (hc2 : c₂ ≠ 0) (hs : s ≠ 0)
    (hv1 : 0 ≤ v₁)
    (hv2 : v₂ = v₁)
    (hv3p : 0 < v₃)
    (hv3le : v₃ ≤ v₁)
    (hcmp : 0 < v₁ - 2 * v₃ + 1)
    (hv_nz1 : (v₃ : K) ≠ 0)
    (hs_nz1 : ((c₂ * (v₃ : K)) + s) ≠ 0) :
    B1StepStgCond ⟨.XE (.TL), .XR, .XE (.TL), .XL, .XL, .XE (.TR), .XL, .XL, .XR, .XL, .XR, .XL, .XE (.TE 1), .XL, .XE (.TR), .XE (.TE 1)⟩ (v₁) (v₁) (v₃) c₁ c₂
      ⟨(-v₁ + v₂ - v₃), (2 * v₁ - v₃ + 2), (-2 * v₁ - 1), (v₁ - v₂)⟩ ⟨(-v₃), (2 * v₁ - v₃ + 2), (-v₁ - v₂ - 1), (v₁ - v₂)⟩ ⟨(-v₃), 0, 1, v₃⟩
      ⟨⟨2, 0, [(-(5 : K)), ((40 : K) * (v₃ : K) * c₁)]⟩, ⟨2, -1, [(((-(5 : K) * c₂)) / ((8 : K))), ((5 : K) * (v₃ : K) * c₁ * c₂ - (5 : K) * c₁ * c₂)]⟩, ⟨2, 1, [(((-(8 : K) * c₁)) / (c₂ * c₂))]⟩, ⟨2, 0, [(((-c₁)) / (c₂))]⟩⟩
      ⟨⟨2, 0, [(((-(23 : K))) / ((5 : K))), ((((27 : K) * (v₁ : K) * c₁ + (567 : K) * (v₃ : K) * c₁ + (27 : K) * c₁)) / ((5 : K)))]⟩, ⟨2, -1, [(((-(23 : K) * c₂)) / ((54 : K))), ((((27 : K) * (v₁ : K) * c₁ * c₂ + (751 : K) * (v₃ : K) * c₁ * c₂ - (594 : K) * c₁ * c₂)) / ((54 : K)))]⟩, ⟨2, 1, [(((-(54 : K) * c₁)) / ((5 : K) * c₂ * c₂)), (((-(432 : K) * (v₃ : K) * c₁ * c₁)) / ((5 : K) * c₂ * c₂))]⟩, ⟨2, 0, [(((-c₁)) / (c₂))]⟩⟩
      ⟨⟨2, 0, [(-(1 : K))]⟩, ⟨2, 1, [(((-(3 : K) * c₁)) / (s))]⟩, ⟨4, 0, [((s) / (c₂))]⟩, ⟨4, 1, [((((3 : K) * c₁)) / (c₂))]⟩⟩
      ⟨(v₁ - v₃ + 1), (2 * v₁ - v₃ + 2), (-v₂), (v₁ - v₂)⟩ ⟨(-2 * v₁ + v₂ - v₃ - 1), (v₁ - v₃ + 1), (-2 * v₁ - 1), (v₁ - v₂)⟩ ⟨(-v₃), 0, 1, v₃⟩
      ⟨⟨2, 0, [((((5 : K) * c₁)) / (c₂)), (((-(40 : K) * (v₃ : K) * c₁ * c₁)) / (c₂))]⟩,
       ⟨2, 0, [((((23 : K) * c₁)) / ((5 : K) * c₂)), (((-(27 : K) * (v₁ : K) * c₁ * c₁ - (567 : K) * (v₃ : K) * c₁ * c₁ - (27 : K) * c₁ * c₁)) / ((5 : K) * c₂))]⟩,
       ⟨2, 1, [(((-(3 : K) * c₁)) / (c₂))]⟩,
       ⟨2, 0, [(23 : K), (-(27 : K) * (v₁ : K) * c₁ - (751 : K) * (v₃ : K) * c₁ - (27 : K) * c₁)]⟩,
       ⟨2, 1, [((((8 : K) * c₁)) / (c₂ * c₂)), (((-(162 : K) * c₁ * c₁)) / (s * c₂ * c₂))]⟩,
       ⟨2, 2, [((((162 : K) * c₁ * c₁)) / (c₂ * c₂ * c₂))]⟩,
       ⟨2, 0, [(((-c₁ * s)) / (c₂ * c₂)), ((((81 : K) * c₁ * c₁)) / ((4 : K) * c₂ * c₂))]⟩,
       ⟨2, 1, [(((-(3 : K) * c₁ * c₁)) / (c₂ * c₂))]⟩,
       ⟨2, 0, [((((23 : K) * c₁)) / (c₂)), (((-(27 : K) * (v₁ : K) * c₁ * c₁ - (751 : K) * (v₃ : K) * c₁ * c₁ - (27 : K) * c₁ * c₁)) / (c₂))]⟩,
       ⟨2, 1, [(((-(3 : K) * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂))]⟩,
       ⟨2, 0, [(((-(69 : K) * c₁ * c₁)) / ((8 : K) * c₂)), ((((81 : K) * (v₁ : K) * c₁ * c₁ * c₁ + (2253 : K) * (v₃ : K) * c₁ * c₁ * c₁ - (471 : K) * c₁ * c₁ * c₁)) / ((8 : K) * c₂))]⟩,
       ⟨2, 1, [((((69 : K) * c₁ * c₁)) / (c₂ * s)), (((-(81 : K) * (v₁ : K) * c₁ * c₁ * c₁ - (2253 : K) * (v₃ : K) * c₁ * c₁ * c₁ - (81 : K) * c₁ * c₁ * c₁)) / (c₂ * s))]⟩,
       ⟨2, -1, [((((23 : K) * c₁)) / ((54 : K))), (((-(108 : K) * (v₁ : K) * c₁ * c₁ * s - (3004 : K) * (v₃ : K) * c₁ * c₁ * s + (2376 : K) * c₁ * c₁ * s + (1863 : K) * c₁ * c₁)) / ((216 : K) * s))]⟩,
       ⟨2, 1, [(((-(69 : K) * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂)), ((((81 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ + (2253 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ + (81 : K) * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂))]⟩,
       ⟨2, -1, [((((23 : K) * c₂)) / ((8 : K))), (((-(27 : K) * (v₁ : K) * c₁ * c₂ - (751 : K) * (v₃ : K) * c₁ * c₂ + (157 : K) * c₁ * c₂)) / ((8 : K)))]⟩,
       ⟨2, 0, [((c₁) / (c₂))]⟩,
       ⟨2, -2, [(((c₂ * c₂ * c₂)) / ((162 : K) * c₁ * c₁)), ((((4 : K) * c₂ * c₂ * c₂ * s + (3 : K) * c₂ * c₂ * c₂)) / ((24 : K) * c₁ * s))]⟩,
       ⟨2, 1, [((((3 : K) * c₁)) / (s))]⟩,
       ⟨2, 0, [(1 : K), ((((32 : K) * c₁ * s - (81 : K) * c₁)) / ((4 : K) * s))]⟩,
       ⟨2, 0, [(1 : K), ((((108 : K) * c₁ * s + (81 : K) * c₁)) / ((4 : K) * s))]⟩,
       ⟨2, 0, [(1 : K), (((-(81 : K) * c₁)) / ((4 : K) * s))]⟩,
       ⟨2, 0, [c₁, ((((32 : K) * (v₁ : K) * c₁ * c₁ * s - (81 : K) * (v₁ : K) * c₁ * c₁)) / ((4 : K) * s))]⟩,
       ⟨2, 0, [c₂, ((((32 : K) * (v₁ : K) * c₁ * c₂ * s - (81 : K) * (v₁ : K) * c₁ * c₂)) / ((4 : K) * s))]⟩,
       ⟨1, 0, [(1 : K)]⟩,
       ⟨2, 0, [c₁, ((((108 : K) * (v₁ : K) * c₁ * c₁ * s + (81 : K) * (v₁ : K) * c₁ * c₁)) / ((4 : K) * s))]⟩,
       ⟨1, 0, [c₂]⟩,
       ⟨2, 0, [(1 : K), ((((108 : K) * (v₃ : K) * c₁ * s + (81 : K) * (v₃ : K) * c₁)) / ((4 : K) * s))]⟩,
       ⟨1, 0, [c₁]⟩,
       ⟨1, 0, [c₂]⟩,
       ⟨2, 0, [(1 : K), (((-(81 : K) * (v₃ : K) * c₁)) / ((4 : K) * s))]⟩,
       ⟨2, 1, [((((8 : K) * c₁ * c₁)) / (c₂ * c₂)), ((((64 : K) * (v₁ : K) * c₁ * c₁ * c₁ * s - (162 : K) * (v₁ : K) * c₁ * c₁ * c₁ - (162 : K) * c₁ * c₁ * c₁)) / (s * c₂ * c₂))]⟩,
       ⟨2, 1, [((((8 : K) * c₁)) / (c₂)), ((((64 : K) * (v₁ : K) * c₁ * c₁ * s - (162 : K) * (v₁ : K) * c₁ * c₁ - (162 : K) * c₁ * c₁)) / (c₂ * s))]⟩,
       ⟨2, 1, [(((-(8 : K) * c₁ * c₁)) / (c₂ * c₂)), (((-(64 : K) * (v₁ : K) * c₁ * c₁ * c₁ * s + (162 : K) * (v₁ : K) * c₁ * c₁ * c₁ + (162 : K) * c₁ * c₁ * c₁)) / (s * c₂ * c₂))]⟩,
       ⟨2, 2, [((((162 : K) * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂)), ((((8748 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * s + (6561 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁)) / ((2 : K) * s * c₂ * c₂ * c₂))]⟩,
       ⟨1, 2, [((((162 : K) * c₁ * c₁)) / (c₂ * c₂))]⟩,
       ⟨2, 1, [(((-(3 : K) * c₁ * c₁)) / (c₂ * c₂)), ((((243 : K) * (v₃ : K) * c₁ * c₁ * c₁)) / ((4 : K) * s * c₂ * c₂))]⟩,
       ⟨1, 1, [((((3 : K) * c₁ * c₁ * c₁ * s)) / (c₂ * c₂ * c₂))]⟩,
       ⟨2, 1, [(((-(3 : K) * c₁ * c₁)) / (c₂ * c₂))]⟩,
       ⟨2, 3, [(((-(486 : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂ * c₂ * c₂)), (((-(26244 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s - (19683 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / ((2 : K) * s * c₂ * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 3, [(((-(486 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 5, [((((78732 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / (s * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 3, [(((-(486 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨2, 2, [(((-(24 : K) * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂ * c₂)), (((-(192 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ * s + (486 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ - (648 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ * s - (486 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ + (486 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ - (486 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s)) / (s * c₂ * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 3, [(((-(486 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ - (486 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s)) / (s * c₂ * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 2, [((((162 : K) * (v₃ : K) * c₁ * c₁)) / (c₂ * s))]⟩,
       ⟨1, 0, [(-(1 : K))]⟩,
       ⟨1, 0, [(((-(v₃ : K) * c₂ * c₂ - c₂ * s)) / (c₁ * s))]⟩,
       ⟨1, -2, [(((c₂ * s)) / ((162 : K) * (v₃ : K) * c₁ * c₁))]⟩,
       ⟨1, 0, [(-(1 : K))]⟩,
       ⟨1, 0, [(((-c₁ * s)) / (c₂ * ((c₂ * (v₃ : K)) + s)))]⟩,
       ⟨⟨1, -2, [((((23 : K) * c₂ * s)) / ((162 : K) * (v₃ : K) * c₁ * c₁))]⟩, ⟨1, -1, [(((-(23 : K) * c₂)) / ((8 : K)))]⟩, ⟨1, -1, [((((4 : K) * s)) / ((81 : K) * c₁ * c₂ * (v₃ : K)))]⟩, ⟨1, 0, [(((-c₁)) / (c₂))]⟩⟩,
       ⟨⟨1, 2, [((((162 : K) * (v₃ : K) * c₁ * c₁)) / (c₂ * s))]⟩, ⟨1, 0, [(((-(v₃ : K) * c₁ * c₂)) / (((c₂ * (v₃ : K)) + s)))]⟩, ⟨1, 2, [((((162 : K) * c₁ * c₁)) / (c₂ * c₂ * c₂))]⟩, ⟨1, 0, [(((-c₁ * s)) / (c₂ * ((c₂ * (v₃ : K)) + s)))]⟩⟩,
       ⟨⟨1, 0, [(-(1 : K))]⟩, ⟨1, 1, [(((-(3 : K) * c₁)) / (s))]⟩, ⟨1, 0, [((((v₃ : K) * c₂ + s)) / (c₂))]⟩, ⟨1, 1, [((((3 : K) * (v₃ : K) * c₁ * c₂ + (3 : K) * c₁ * s)) / (c₂ * s))]⟩⟩⟩ := by
  dsimp (config := { zeta := true, beta := true, iota := true, proj := true }) only [B1StepStgCond]
  try generalize h__d2 : ((c₂ * (v₃ : K)) + s) = d__2 at *
  refine ⟨⟨by omega, by omega, by omega, by omega, by omega, by omega,
      by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
      by omega, by omega, by omega, by omega⟩,
     ⟨by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero ((by norm_num : (8 : K) ≠ 0)) hc1) (mul_ne_zero (hc2) hc2))⟩, by b1_jp,
      (by b1_om), by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-1 : K) ≠ 0)) hc1) hs) (mul_ne_zero (hc2) hc2))⟩, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero ((by norm_num : (23 : K) ≠ 0)) hc1) ((by norm_num : (54 : K) ≠ 0)))⟩, by b1_jp,
      (by b1_om), by b1_jp⟩,
     ⟨⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-69 : K) ≠ 0)) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-69 : K) ≠ 0)) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-69 : K) ≠ 0)) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero ((by norm_num : (23 : K) ≠ 0)) hc1) (hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero ((by norm_num : (23 : K) ≠ 0)) hc1) (hc2)), by b1_om, by b1_om, by b1_eq⟩,
      by b1_jp,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-3 : K) ≠ 0)) hc1) hc1) (mul_ne_zero (hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩⟩,
     ⟨by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev⟩,
     ⟨by b1_jp, (by b1_om), by b1_jp, by b1_jp,
      by b1_jp, (by b1_om), by b1_jp,
      by b1_jp, by b1_jp, (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_zto, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (78732 : K) ≠ 0)) hv_nz1) hc1) hc1) hc1) hc1) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hs) hc2) hc2) hc2) hc2) hc2) hc2) hc2))⟩, by b1_jp,
      (by b1_om), by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-24 : K) ≠ 0)) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2) hc2))⟩, by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_zto, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-486 : K) ≠ 0)) hc1) hc1) hc1) hc1) hc1) hs_nz1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hs) hc2) hc2) hc2) hc2) hc2))⟩, by b1_jp⟩,
     ⟨⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (486 : K) ≠ 0)) hc1) hc1) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (486 : K) ≠ 0)) hc1) hc1) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (486 : K) ≠ 0)) hc1) hc1) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (162 : K) ≠ 0)) hv_nz1) hc1) hc1) (mul_ne_zero (hc2) hs)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (by norm_num : (-1 : K) ≠ 0), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-1 : K) ≠ 0)) hc2) hs_nz1) (mul_ne_zero (hc1) hs)), by b1_om, by b1_om, by b1_eq⟩,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp⟩⟩

set_option linter.unusedVariables false in
set_option maxHeartbeats 2400000 in
private theorem c2a_pos_gt_L3_cond {K : Type u} [Field K] [CharZero K]
    (v₁ v₂ v₃ : ℤ) {c₁ c₂ s : K}
    (hc1 : c₁ ≠ 0) (hc2 : c₂ ≠ 0) (hs : s ≠ 0)
    (hv1 : 0 ≤ v₁)
    (hv2 : v₂ = v₁)
    (hv3p : 0 < v₃)
    (hv3le : v₃ ≤ v₁)
    (hcmp : 0 < v₁ - 2 * v₃ + 1)
    (hv_nz1 : (v₃ : K) ≠ 0)
    (hs_nz1 : ((c₂ * (v₃ : K)) + s) ≠ 0) :
    B1StepStgCond ⟨.XE (.TL), .XR, .XE (.TL), .XL, .XL, .XE (.TR), .XL, .XE (.TE 0), .XR, .XL, .XL, .XL, .XL, .XE (.TR), .XL, .XE (.TR)⟩ (v₁) (v₁) (v₃) c₁ c₂
      ⟨(-3 * v₁ + 2 * v₂ - 1), (-3 * v₁ + 2 * v₂ + v₃ - 1), (-3 * v₁ + v₂ + v₃ - 1), (-3 * v₁ + v₂ + 2 * v₃ - 2)⟩ ⟨(-v₃), (-3 * v₁ + 2 * v₂ + v₃ - 1), (-v₂), (-3 * v₁ + v₂ + 2 * v₃ - 2)⟩ ⟨(-v₃), 0, 1, v₃⟩
      ⟨⟨1, 1, [(1 : K)]⟩, ⟨1, 2, [((2 : K) * c₁)]⟩, ⟨1, 1, [(((-(1 : K))) / (c₂))]⟩, ⟨1, 2, [(((-(2 : K) * c₁)) / (c₂))]⟩⟩
      ⟨⟨1, 0, [(-(3 : K))]⟩, ⟨1, 2, [((((9 : K) * c₁)) / ((2 : K)))]⟩, ⟨1, 0, [(((2 : K)) / (c₂))]⟩, ⟨1, 2, [(((-(3 : K) * c₁)) / (c₂))]⟩⟩
      ⟨⟨1, 0, [(-(1 : K))]⟩, ⟨1, 1, [(((-(3 : K) * c₁)) / (s))]⟩, ⟨1, 0, [((((v₃ : K) * c₂ + s)) / (c₂))]⟩, ⟨1, 1, [((((3 : K) * (v₃ : K) * c₁ * c₂ + (3 : K) * c₁ * s)) / (c₂ * s))]⟩⟩
      ⟨(-v₃), (v₁ - v₂ - v₃), (-v₂), (v₁ - 2 * v₂ - 1)⟩ ⟨(-3 * v₁ + 2 * v₂ - 1), (v₁ - v₃ + 1), (-3 * v₁ + v₂ + v₃ - 1), (v₁ - v₂)⟩ ⟨(-4 * v₁ + 3 * v₂ + v₃ - 1), (-4 * v₁ + 3 * v₂ + 2 * v₃ - 1), (-4 * v₁ + 2 * v₂ + 2 * v₃ - 1), (-4 * v₁ + 2 * v₂ + 3 * v₃ - 2)⟩
      ⟨⟨1, 3, [(((-(2 : K) * c₁)) / (c₂))]⟩,
       ⟨1, 2, [((((9 : K) * c₁)) / (c₂))]⟩,
       ⟨1, 1, [(((-(3 : K) * (v₃ : K) * c₁ * c₂ - (3 : K) * c₁ * s)) / (c₂ * s))]⟩,
       ⟨1, 1, [(-(3 : K))]⟩,
       ⟨1, 1, [(((1 : K)) / (c₂))]⟩,
       ⟨1, 2, [((((6 : K) * (v₃ : K) * c₁ * c₂ + (6 : K) * c₁ * s)) / (s * c₂ * c₂))]⟩,
       ⟨1, 2, [(((-(2 : K) * (v₃ : K) * c₁ * c₂ - (2 : K) * c₁ * s)) / (c₂ * c₂))]⟩,
       ⟨1, 3, [(((-(9 : K) * (v₃ : K) * c₁ * c₁ * c₂ - (9 : K) * c₁ * c₁ * s)) / (s * c₂ * c₂))]⟩,
       ⟨1, 3, [(((-(6 : K) * c₁)) / (c₂))]⟩,
       ⟨1, 5, [(((-(18 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₂ - (18 : K) * c₁ * c₁ * c₁ * s)) / (s * c₂ * c₂ * c₂))]⟩,
       ⟨1, 5, [((((54 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₂ + (54 : K) * c₁ * c₁ * c₁ * s)) / (s * c₂ * c₂))]⟩,
       ⟨1, 4, [(((-(27 : K) * c₁ * c₁)) / (c₂ * s))]⟩,
       ⟨1, 4, [(((-(9 : K) * c₁ * c₁)) / (c₂))]⟩,
       ⟨1, 6, [((((54 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₂ + (54 : K) * c₁ * c₁ * c₁ * s)) / (s * c₂ * c₂ * c₂))]⟩,
       ⟨1, 2, [(-(6 : K) * c₁)]⟩,
       ⟨1, 2, [((((2 : K) * c₁)) / (c₂))]⟩,
       ⟨1, -2, [(((c₂ * c₂ * s)) / ((6 : K) * c₁ * ((c₂ * (v₃ : K)) + s)))]⟩,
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
       ⟨1, 1, [((c₁) / (c₂))]⟩,
       ⟨1, 1, [(-(2 : K))]⟩,
       ⟨1, 3, [((((4 : K) * c₁)) / (c₂))]⟩,
       ⟨1, 2, [((((6 : K) * (v₃ : K) * c₁ * c₁ * c₂ + (6 : K) * c₁ * c₁ * s)) / (s * c₂ * c₂))]⟩,
       ⟨1, 2, [((((6 : K) * (v₃ : K) * c₁ * c₂ + (6 : K) * c₁ * s)) / (c₂ * s))]⟩,
       ⟨1, 3, [(((-(9 : K) * (v₃ : K) * c₁ * c₁ * c₂ - (9 : K) * c₁ * c₁ * s)) / (s * c₂ * c₂))]⟩,
       ⟨1, 5, [((((18 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₂ * c₂ + (36 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₂ * s + (18 : K) * c₁ * c₁ * c₁ * s * s)) / (s * c₂ * c₂ * c₂))]⟩,
       ⟨1, 3, [(((-(9 : K) * (v₃ : K) * c₁ * c₁ * c₂ - (9 : K) * c₁ * c₁ * s)) / (s * c₂ * c₂))]⟩,
       ⟨1, 7, [(((-(108 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₂ * c₂ * c₂ - (324 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₂ * c₂ * s - (324 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₂ * s * s - (108 : K) * c₁ * c₁ * c₁ * c₁ * s * s * s)) / (s * s * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 7, [(((-(108 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ * c₂ - (216 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ * s - (108 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s)) / (s * s * c₂ * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 8, [((((216 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ * c₂ + (432 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ * s + (216 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s)) / (s * s * c₂ * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 8, [(((-(72 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₂ * c₂ - (144 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₂ * s - (72 : K) * c₁ * c₁ * c₁ * c₁ * s * s)) / (s * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 7, [(((-(108 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₂ * c₂ - (216 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₂ * s - (108 : K) * c₁ * c₁ * c₁ * c₁ * s * s)) / (s * s * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 6, [(((-(36 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₂ - (36 : K) * c₁ * c₁ * c₁ * s)) / (s * c₂ * c₂ * c₂))]⟩,
       ⟨1, 1, [(2 : K)]⟩,
       ⟨1, 1, [(((-(2 : K) * c₂ * s)) / ((3 : K) * c₁))]⟩,
       ⟨1, -1, [(((-c₂ * c₂ * s)) / ((3 : K) * c₁ * c₁ * ((c₂ * (v₃ : K)) + s)))]⟩,
       ⟨1, -1, [(((1 : K)) / ((2 : K)))]⟩,
       ⟨1, -1, [(((-(3 : K) * c₁)) / ((2 : K) * c₂ * s))]⟩,
       ⟨1, 1, [(((-(3 : K) * (v₃ : K) * c₁ * c₁ * c₂ - (3 : K) * c₁ * c₁ * s)) / (s * c₂ * c₂))]⟩,
       ⟨⟨1, 0, [(((-(3 : K))) / ((2 : K)))]⟩, ⟨1, 1, [((((9 : K) * c₁ * c₁)) / (c₂ * s))]⟩, ⟨1, 0, [(((1 : K)) / ((2 : K) * c₂))]⟩, ⟨1, 1, [(((-(3 : K) * c₁ * c₁)) / (s * c₂ * c₂))]⟩⟩,
       ⟨⟨1, 1, [(2 : K)]⟩, ⟨1, 0, [(-c₁)]⟩, ⟨1, 2, [((((6 : K) * (v₃ : K) * c₁ * c₂ + (6 : K) * c₁ * s)) / (s * c₂ * c₂))]⟩, ⟨1, 1, [(((-(3 : K) * (v₃ : K) * c₁ * c₁ * c₂ - (3 : K) * c₁ * c₁ * s)) / (s * c₂ * c₂))]⟩⟩,
       ⟨⟨1, 1, [(((-(2 : K) * c₂ * s)) / ((3 : K) * c₁))]⟩, ⟨1, 2, [(-(3 : K) * c₂)]⟩, ⟨1, 1, [((((2 : K) * s)) / ((3 : K) * c₁))]⟩, ⟨1, 2, [(3 : K)]⟩⟩⟩ := by
  dsimp (config := { zeta := true, beta := true, iota := true, proj := true }) only [B1StepStgCond]
  try generalize h__d2 : ((c₂ * (v₃ : K)) + s) = d__2 at *
  refine ⟨⟨by omega, by omega, by omega, by omega, by omega, by omega,
      by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
      by omega, by omega, by omega, by omega⟩,
     ⟨by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero ((by norm_num : (1 : K) ≠ 0)) (hc2))⟩, by b1_jp,
      (by b1_om), by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-2 : K) ≠ 0)) hc1) hs_nz1) (mul_ne_zero (hc2) hc2))⟩, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-9 : K) ≠ 0)) hc1) hc1) (hc2))⟩, by b1_jp,
      (by b1_om), by b1_jp⟩,
     ⟨⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (54 : K) ≠ 0)) hc1) hc1) hc1) hs_nz1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (hs) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (54 : K) ≠ 0)) hc1) hc1) hc1) hs_nz1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (hs) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (54 : K) ≠ 0)) hc1) hc1) hc1) hs_nz1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (hs) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero ((by norm_num : (-6 : K) ≠ 0)) hc1) (hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero ((by norm_num : (-6 : K) ≠ 0)) hc1) (hc2)), by b1_om, by b1_om, by b1_eq⟩,
      by b1_jp,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-9 : K) ≠ 0)) hc1) hc1) hs_nz1) (mul_ne_zero (mul_ne_zero (hs) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩⟩,
     ⟨by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev⟩,
     ⟨by b1_jp, ⟨by b1_om, by b1_om, by b1_om, by b1_zto, by b1_nz_goal (by norm_num : (-2 : K) ≠ 0)⟩, by b1_jp, by b1_jp,
      by b1_jp, (by b1_om), by b1_jp,
      by b1_jp, by b1_jp, (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-72 : K) ≠ 0)) hc1) hc1) hc1) hc1) hs_nz1) hs_nz1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hs) hc2) hc2) hc2) hc2))⟩, by b1_jp,
      (by b1_om), by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-36 : K) ≠ 0)) hc1) hc1) hc1) hs_nz1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (hs) hc2) hc2) hc2))⟩, by b1_jp⟩,
     ⟨⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (108 : K) ≠ 0)) hc1) hc1) hc1) hc1) hc1) hs_nz1) hs_nz1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hs) hs) hc2) hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (108 : K) ≠ 0)) hc1) hc1) hc1) hc1) hc1) hs_nz1) hs_nz1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hs) hs) hc2) hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (108 : K) ≠ 0)) hc1) hc1) hc1) hc1) hc1) hs_nz1) hs_nz1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hs) hs) hc2) hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (by norm_num : (2 : K) ≠ 0), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-2 : K) ≠ 0)) hc2) hs) (mul_ne_zero ((by norm_num : (3 : K) ≠ 0)) hc1)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-1 : K) ≠ 0)) hs) hc2) hc2) (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (3 : K) ≠ 0)) hc1) hc1) hs_nz1)), by b1_om, by b1_om, by b1_eq⟩,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp⟩⟩

set_option linter.unusedVariables false in
set_option maxHeartbeats 2400000 in
private theorem c2a_pos_gt_R0_cond {K : Type u} [Field K] [CharZero K]
    (v₁ v₂ v₃ : ℤ) {c₁ c₂ s : K}
    (hc1 : c₁ ≠ 0) (hc2 : c₂ ≠ 0) (hs : s ≠ 0)
    (hv1 : 0 ≤ v₁)
    (hv2 : v₂ = v₁)
    (hv3p : 0 < v₃)
    (hv3le : v₃ ≤ v₁)
    (hcmp : 0 < v₁ - 2 * v₃ + 1)
    (hv_nz1 : (v₃ : K) ≠ 0)
    (hs_nz1 : ((c₂ * (v₃ : K)) + s) ≠ 0) :
    B1StepStgCond ⟨.XE (.TL), .XR, .XE (.TL), .XL, .XL, .XE (.TR), .XL, .XE (.TE 0), .XE (.TL), .XL, .XR, .XL, .XL, .XL, .XL, .XE (.TE 0)⟩ (v₁) (v₁) (v₃) c₁ c₂
      ⟨(-v₃), 0, (-v₁), (-v₁ + v₃ - 1)⟩ ⟨(-v₃), 0, (-v₁), (-v₁ + v₃ - 1)⟩ ⟨(-v₃), 0, 1, v₃⟩
      ⟨⟨2, 0, [(-(2 : K))]⟩, ⟨2, 1, [(-(4 : K) * c₁)]⟩, ⟨4, 0, [(((1 : K)) / (c₂))]⟩, ⟨4, 1, [((((2 : K) * c₁)) / (c₂))]⟩⟩
      ⟨⟨2, 0, [(-(2 : K))]⟩, ⟨2, 1, [(-(6 : K) * c₁)]⟩, ⟨4, 0, [(((1 : K)) / (c₂))]⟩, ⟨4, 1, [((((3 : K) * c₁)) / (c₂))]⟩⟩
      ⟨⟨2, 0, [(-(1 : K))]⟩, ⟨2, 1, [(((-(3 : K) * c₁)) / (s))]⟩, ⟨4, 0, [((s) / (c₂))]⟩, ⟨4, 1, [((((3 : K) * c₁)) / (c₂))]⟩⟩
      ⟨(v₁ - v₂ - v₃), 0, (-v₂), (-v₁ + v₃ - 1)⟩ ⟨(-v₁ + v₂ - v₃), (v₂ - v₃ + 1), (-v₁), 0⟩ ⟨(-v₃), 0, (-v₁ + v₃), (-v₁ + 2 * v₃ - 1)⟩
      ⟨⟨1, 1, [(((-(4 : K) * c₁)) / (c₂))]⟩,
       ⟨1, 1, [(((-(6 : K) * c₁)) / (c₂))]⟩,
       ⟨1, 1, [(((-(3 : K) * c₁)) / (c₂))]⟩,
       ⟨1, 0, [(4 : K)]⟩,
       ⟨1, 0, [(((-(1 : K))) / (c₂))]⟩,
       ⟨1, 1, [(((-(6 : K) * c₁)) / (c₂ * c₂))]⟩,
       ⟨1, 1, [((((2 : K) * c₁ * s)) / (c₂ * c₂))]⟩,
       ⟨1, 2, [((((9 : K) * c₁ * c₁)) / (c₂ * c₂))]⟩,
       ⟨1, 1, [(((-(8 : K) * c₁)) / (c₂))]⟩,
       ⟨1, 3, [(((-(18 : K) * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂))]⟩,
       ⟨1, 3, [((((72 : K) * c₁ * c₁ * c₁)) / (c₂ * c₂))]⟩,
       ⟨1, 2, [(((-(36 : K) * c₁ * c₁)) / (c₂ * s))]⟩,
       ⟨1, 2, [(((-(12 : K) * c₁ * c₁)) / (c₂))]⟩,
       ⟨1, 3, [(((-(72 : K) * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂))]⟩,
       ⟨1, 1, [((8 : K) * c₁)]⟩,
       ⟨1, 1, [(((-(2 : K) * c₁)) / (c₂))]⟩,
       ⟨1, -1, [(((-c₂ * c₂)) / ((6 : K) * c₁))]⟩,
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
       ⟨1, 0, [(((-c₁)) / (c₂))]⟩,
       ⟨1, 0, [(3 : K)]⟩,
       ⟨1, 1, [((((6 : K) * c₁)) / (c₂))]⟩,
       ⟨1, 1, [(((-(6 : K) * c₁ * c₁)) / (c₂ * c₂))]⟩,
       ⟨1, 0, [(1 : K)]⟩,
       ⟨1, 2, [((((9 : K) * c₁ * c₁)) / (c₂ * c₂))]⟩,
       ⟨1, 3, [((((18 : K) * c₁ * c₁ * c₁ * s)) / (c₂ * c₂ * c₂))]⟩,
       ⟨1, 2, [((((9 : K) * c₁ * c₁)) / (c₂ * c₂))]⟩,
       ⟨1, 3, [(((-(54 : K) * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 4, [((((108 : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 4, [((((324 : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 4, [((((108 : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 3, [(((-(18 : K) * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂))]⟩,
       ⟨1, 3, [((((36 : K) * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂))]⟩,
       ⟨1, 0, [(-(3 : K))]⟩,
       ⟨1, 0, [(-(1 : K))]⟩,
       ⟨1, -1, [(((-c₂ * c₂)) / ((3 : K) * c₁ * c₁))]⟩,
       ⟨1, 0, [(((-(1 : K))) / ((3 : K)))]⟩,
       ⟨1, 0, [(-(1 : K))]⟩,
       ⟨1, 1, [(((-(3 : K) * c₁ * c₁)) / (c₂ * c₂))]⟩,
       ⟨⟨1, 0, [(((-(4 : K))) / ((3 : K)))]⟩, ⟨1, 1, [(-(8 : K) * c₁)]⟩, ⟨1, 0, [(((1 : K)) / ((3 : K) * c₂))]⟩, ⟨1, 1, [((((2 : K) * c₁)) / (c₂))]⟩⟩,
       ⟨⟨1, 0, [(-(3 : K))]⟩, ⟨1, 0, [(((-(3 : K) * c₁)) / ((2 : K)))]⟩, ⟨1, 1, [(((-(6 : K) * c₁)) / (c₂ * c₂))]⟩, ⟨1, 1, [(((-(3 : K) * c₁ * c₁)) / (c₂ * c₂))]⟩⟩,
       ⟨⟨1, 0, [(-(1 : K))]⟩, ⟨1, 1, [(((-(9 : K) * c₁)) / ((2 : K) * s))]⟩, ⟨1, 0, [(((-(2 : K) * s)) / ((3 : K) * c₁))]⟩, ⟨1, 1, [(-(3 : K))]⟩⟩⟩ := by
  dsimp (config := { zeta := true, beta := true, iota := true, proj := true }) only [B1StepStgCond]
  try generalize h__d2 : ((c₂ * (v₃ : K)) + s) = d__2 at *
  refine ⟨⟨by omega, by omega, by omega, by omega, by omega, by omega,
      by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
      by omega, by omega, by omega, by omega⟩,
     ⟨by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero ((by norm_num : (-1 : K) ≠ 0)) (hc2))⟩, by b1_jp,
      (by b1_om), by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (2 : K) ≠ 0)) hc1) hs) (mul_ne_zero (hc2) hc2))⟩, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-12 : K) ≠ 0)) hc1) hc1) (hc2))⟩, by b1_jp,
      (by b1_om), by b1_jp⟩,
     ⟨⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-72 : K) ≠ 0)) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-72 : K) ≠ 0)) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-72 : K) ≠ 0)) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero ((by norm_num : (-8 : K) ≠ 0)) hc1) (hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero ((by norm_num : (-8 : K) ≠ 0)) hc1) (hc2)), by b1_om, by b1_om, by b1_eq⟩,
      by b1_jp,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (9 : K) ≠ 0)) hc1) hc1) (mul_ne_zero (hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩⟩,
     ⟨by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev⟩,
     ⟨by b1_jp, ⟨by b1_om, by b1_om, by b1_om, by b1_zto, by b1_nz_goal (by norm_num : (3 : K) ≠ 0)⟩, by b1_jp, by b1_jp,
      by b1_jp, ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (by norm_num : (1 : K) ≠ 0)⟩, by b1_jp,
      by b1_jp, by b1_jp, (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_zto, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (36 : K) ≠ 0)) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2))⟩, by b1_jp⟩,
     ⟨⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-108 : K) ≠ 0)) hc1) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-108 : K) ≠ 0)) hc1) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-108 : K) ≠ 0)) hc1) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (by norm_num : (-3 : K) ≠ 0), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (by norm_num : (-1 : K) ≠ 0), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-1 : K) ≠ 0)) hc2) hc2) (mul_ne_zero (mul_ne_zero ((by norm_num : (3 : K) ≠ 0)) hc1) hc1)), by b1_om, by b1_om, by b1_eq⟩,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp⟩⟩

set_option linter.unusedVariables false in
set_option maxHeartbeats 2400000 in
private theorem c2a_pos_gt_R1_cond {K : Type u} [Field K] [CharZero K]
    (v₁ v₂ v₃ : ℤ) {c₁ c₂ s : K}
    (hc1 : c₁ ≠ 0) (hc2 : c₂ ≠ 0) (hs : s ≠ 0)
    (hv1 : 0 ≤ v₁)
    (hv2 : v₂ = v₁)
    (hv3p : 0 < v₃)
    (hv3le : v₃ ≤ v₁)
    (hcmp : 0 < v₁ - 2 * v₃ + 1)
    (hv_nz1 : (v₃ : K) ≠ 0)
    (hs_nz1 : ((c₂ * (v₃ : K)) + s) ≠ 0) :
    B1StepStgCond ⟨.XE (.TL), .XR, .XE (.TL), .XL, .XL, .XE (.TR), .XL, .XE (.TE 0), .XR, .XL, .XL, .XL, .XL, .XL, .XL, .XL⟩ (v₁) (v₁) (v₃) c₁ c₂
      ⟨(-v₃), 0, (-v₁), (-v₁ + v₃ - 1)⟩ ⟨(-v₃), 0, (-v₁), (-v₁ + v₃ - 1)⟩ ⟨(-v₃), 0, (-v₁ + v₃), (-v₁ + 2 * v₃ - 1)⟩
      ⟨⟨2, 0, [(-(3 : K))]⟩, ⟨2, 1, [(((-(3 : K) * c₁)) / ((2 : K)))]⟩, ⟨4, 0, [(((2 : K)) / (c₂))]⟩, ⟨4, 1, [((c₁) / (c₂))]⟩⟩
      ⟨⟨2, 0, [(-(4 : K))]⟩, ⟨2, 1, [(((-(4 : K) * c₁)) / ((3 : K)))]⟩, ⟨4, 0, [(((3 : K)) / (c₂))]⟩, ⟨4, 1, [((c₁) / (c₂))]⟩⟩
      ⟨⟨1, 0, [(-(1 : K))]⟩, ⟨1, 1, [(((-(9 : K) * c₁)) / ((2 : K) * s))]⟩, ⟨1, 0, [(((-(2 : K) * s)) / ((3 : K) * c₁))]⟩, ⟨1, 1, [(-(3 : K))]⟩⟩
      ⟨(v₁ - v₂ - v₃), (3 * v₁ - 2 * v₂ - 2 * v₃ + 1), (-v₂), (2 * v₁ - 2 * v₂ - v₃)⟩ ⟨(-v₁ + v₂ - v₃), (2 * v₁ - 2 * v₃ + 2), (-2 * v₁ + v₃ - 1), (v₁ - v₂)⟩ ⟨(-3 * v₁ + 2 * v₂ + v₃ - 1), (-3 * v₁ + 2 * v₂ + 2 * v₃ - 1), (-3 * v₁ + v₂ + 2 * v₃ - 1), (-3 * v₁ + v₂ + 3 * v₃ - 2)⟩
      ⟨⟨1, 1, [(((-(3 : K) * c₁)) / (c₂))]⟩,
       ⟨1, 1, [(((-(4 : K) * c₁)) / (c₂))]⟩,
       ⟨1, 1, [(3 : K)]⟩,
       ⟨1, 0, [(12 : K)]⟩,
       ⟨1, 0, [(((-(2 : K))) / (c₂))]⟩,
       ⟨1, 1, [(((27 : K)) / (c₂))]⟩,
       ⟨1, 1, [(((-(2 : K) * s)) / ((3 : K) * c₂))]⟩,
       ⟨1, 2, [(((-(3 : K) * c₁)) / (c₂))]⟩,
       ⟨1, 1, [(((-(12 : K) * c₁)) / (c₂))]⟩,
       ⟨1, 3, [((((3 : K) * c₁ * c₁)) / (c₂ * c₂))]⟩,
       ⟨1, 3, [(((-(18 : K) * c₁ * c₁)) / (c₂))]⟩,
       ⟨1, 2, [(((-(54 : K) * c₁ * c₁)) / (c₂ * s))]⟩,
       ⟨1, 2, [(((-(4 : K) * c₁ * c₁)) / ((3 : K) * c₂))]⟩,
       ⟨1, 3, [((((36 : K) * c₁ * c₁)) / (c₂ * c₂))]⟩,
       ⟨1, 1, [((6 : K) * c₁)]⟩,
       ⟨1, 1, [(((-c₁)) / (c₂))]⟩,
       ⟨1, -1, [((c₂) / ((27 : K)))]⟩,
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
       ⟨1, 0, [(((-(2 : K) * c₁)) / (c₂))]⟩,
       ⟨1, 0, [(10 : K)]⟩,
       ⟨1, 1, [((((10 : K) * c₁)) / (c₂))]⟩,
       ⟨1, 1, [((((27 : K) * c₁)) / (c₂))]⟩,
       ⟨1, 1, [(27 : K)]⟩,
       ⟨1, 2, [(((-(3 : K) * c₁)) / (c₂))]⟩,
       ⟨1, 3, [((((2 : K) * c₁ * s)) / (c₂))]⟩,
       ⟨1, 2, [(((-(3 : K) * c₁)) / (c₂))]⟩,
       ⟨1, 4, [(((-(54 : K) * c₁ * s)) / (c₂))]⟩,
       ⟨1, 4, [((((81 : K) * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂))]⟩,
       ⟨1, 4, [((((810 : K) * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂))]⟩,
       ⟨1, 5, [((((54 : K) * c₁ * c₁ * s)) / (c₂ * c₂))]⟩,
       ⟨1, 4, [((((81 : K) * c₁ * c₁)) / (c₂ * c₂))]⟩,
       ⟨1, 4, [((((81 : K) * c₁ * c₁)) / (c₂ * c₂))]⟩,
       ⟨1, 0, [(-(10 : K))]⟩,
       ⟨1, 1, [(((-(2 : K) * c₂ * s)) / ((3 : K) * c₁))]⟩,
       ⟨1, 0, [(((-c₂)) / (c₁))]⟩,
       ⟨1, 0, [(((-(1 : K))) / ((10 : K)))]⟩,
       ⟨1, -1, [(((-(3 : K) * c₁)) / ((2 : K) * c₂ * s))]⟩,
       ⟨1, 0, [(((-c₁)) / (c₂))]⟩,
       ⟨⟨1, 0, [(((-(6 : K))) / ((5 : K)))]⟩, ⟨1, 0, [(((-(9 : K) * c₁ * c₁)) / (c₂ * s))]⟩, ⟨1, 0, [(((1 : K)) / ((5 : K) * c₂))]⟩, ⟨1, 0, [((((3 : K) * c₁ * c₁)) / ((2 : K) * s * c₂ * c₂))]⟩⟩,
       ⟨⟨1, 0, [(-(10 : K))]⟩, ⟨1, -1, [((((10 : K) * c₁)) / ((27 : K)))]⟩, ⟨1, 1, [(((27 : K)) / (c₂))]⟩, ⟨1, 0, [(((-c₁)) / (c₂))]⟩⟩,
       ⟨⟨1, 1, [(((-(2 : K) * c₂ * s)) / ((3 : K) * c₁))]⟩, ⟨1, 2, [(-(3 : K) * c₂)]⟩, ⟨1, 1, [((((2 : K) * s)) / ((3 : K) * c₁))]⟩, ⟨1, 2, [(3 : K)]⟩⟩⟩ := by
  dsimp (config := { zeta := true, beta := true, iota := true, proj := true }) only [B1StepStgCond]
  try generalize h__d2 : ((c₂ * (v₃ : K)) + s) = d__2 at *
  refine ⟨⟨by omega, by omega, by omega, by omega, by omega, by omega,
      by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
      by omega, by omega, by omega, by omega⟩,
     ⟨by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero ((by norm_num : (-2 : K) ≠ 0)) (hc2))⟩, by b1_jp,
      (by b1_om), by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero ((by norm_num : (-2 : K) ≠ 0)) hs) (mul_ne_zero ((by norm_num : (3 : K) ≠ 0)) hc2))⟩, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-4 : K) ≠ 0)) hc1) hc1) (mul_ne_zero ((by norm_num : (3 : K) ≠ 0)) hc2))⟩, by b1_jp,
      (by b1_om), by b1_jp⟩,
     ⟨⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (36 : K) ≠ 0)) hc1) hc1) (mul_ne_zero (hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (36 : K) ≠ 0)) hc1) hc1) (mul_ne_zero (hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (36 : K) ≠ 0)) hc1) hc1) (mul_ne_zero (hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero ((by norm_num : (-12 : K) ≠ 0)) hc1) (hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero ((by norm_num : (-12 : K) ≠ 0)) hc1) (hc2)), by b1_om, by b1_om, by b1_eq⟩,
      by b1_jp,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero ((by norm_num : (-3 : K) ≠ 0)) hc1) (hc2)), by b1_om, by b1_om, by b1_eq⟩⟩,
     ⟨by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev⟩,
     ⟨by b1_jp, ⟨by b1_om, by b1_om, by b1_om, by b1_zto, by b1_nz_goal (by norm_num : (10 : K) ≠ 0)⟩, by b1_jp, by b1_jp,
      by b1_jp, (by b1_om), by b1_jp,
      by b1_jp, by b1_jp, (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp⟩,
     ⟨⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-81 : K) ≠ 0)) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-81 : K) ≠ 0)) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-81 : K) ≠ 0)) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (by norm_num : (-10 : K) ≠ 0), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-2 : K) ≠ 0)) hc2) hs) (mul_ne_zero ((by norm_num : (3 : K) ≠ 0)) hc1)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero ((by norm_num : (-1 : K) ≠ 0)) hc2) (hc1)), by b1_om, by b1_om, by b1_eq⟩,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp⟩⟩

set_option linter.unusedVariables false in
set_option maxHeartbeats 2400000 in
private theorem c2a_pos_gt_R2_cond {K : Type u} [Field K] [CharZero K]
    (v₁ v₂ v₃ : ℤ) {c₁ c₂ s : K}
    (hc1 : c₁ ≠ 0) (hc2 : c₂ ≠ 0) (hs : s ≠ 0)
    (hv1 : 0 ≤ v₁)
    (hv2 : v₂ = v₁)
    (hv3p : 0 < v₃)
    (hv3le : v₃ ≤ v₁)
    (hcmp : 0 < v₁ - 2 * v₃ + 1)
    (hv_nz1 : (v₃ : K) ≠ 0)
    (hs_nz1 : ((c₂ * (v₃ : K)) + s) ≠ 0) :
    B1StepStgCond ⟨.XE (.TL), .XR, .XE (.TL), .XL, .XL, .XE (.TR), .XL, .XE (.TE 0), .XR, .XR, .XE (.TR), .XL, .XE (.TE 0), .XL, .XL, .XL⟩ (v₁) (v₁) (v₃) c₁ c₂
      ⟨(-v₃), 0, (-v₁), (-v₁ + v₃ - 1)⟩ ⟨(-v₁ + v₂ - v₃), (2 * v₁ - 2 * v₃ + 2), (-2 * v₁ + v₃ - 1), (v₁ - v₂)⟩ ⟨(-v₁ + v₂ - v₃), (v₂ - v₃ + 1), (-v₁), 0⟩
      ⟨⟨2, 0, [(-(2 : K))]⟩, ⟨2, 1, [(-(2 : K) * c₁)]⟩, ⟨4, 0, [(((1 : K)) / (c₂))]⟩, ⟨4, 1, [((c₁) / (c₂))]⟩⟩
      ⟨⟨1, 0, [(-(10 : K))]⟩, ⟨1, -1, [((((10 : K) * c₁)) / ((27 : K)))]⟩, ⟨1, 1, [(((27 : K)) / (c₂))]⟩, ⟨1, 0, [(((-c₁)) / (c₂))]⟩⟩
      ⟨⟨1, 0, [(-(3 : K))]⟩, ⟨1, 0, [(((-(3 : K) * c₁)) / ((2 : K)))]⟩, ⟨1, 1, [(((-(6 : K) * c₁)) / (c₂ * c₂))]⟩, ⟨1, 1, [(((-(3 : K) * c₁ * c₁)) / (c₂ * c₂))]⟩⟩
      ⟨(v₁ - v₂ - v₃), (2 * v₁ - v₂ - v₃ + 1), (-v₂), (v₁ - v₂)⟩ ⟨(-2 * v₁ + 2 * v₂ - v₃), (v₁ + v₂ - v₃ + 2), (-2 * v₁ - 1), (v₁ - v₂)⟩ ⟨(-3 * v₁ + 2 * v₂ - 1), (v₂ - v₃ + 1), (-3 * v₁ + v₂ + v₃ - 1), 0⟩
      ⟨⟨1, 1, [(((-(2 : K) * c₁)) / (c₂))]⟩,
       ⟨1, 0, [((((10 : K) * c₁)) / (c₂))]⟩,
       ⟨1, 1, [((((9 : K) * c₁ * c₁)) / (c₂ * c₂))]⟩,
       ⟨1, 0, [(20 : K)]⟩,
       ⟨1, 0, [(((-(3 : K))) / (c₂))]⟩,
       ⟨1, 2, [((((162 : K) * c₁ * c₁)) / (c₂ * c₂ * c₂))]⟩,
       ⟨1, 2, [(((-(6 : K) * c₁ * c₁)) / (c₂ * c₂ * c₂))]⟩,
       ⟨1, 1, [((((3 : K) * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂))]⟩,
       ⟨1, 1, [(((-(60 : K) * c₁)) / (c₂))]⟩,
       ⟨1, 2, [(((-(9 : K) * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 2, [((((60 : K) * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂))]⟩,
       ⟨1, 0, [((((30 : K) * c₁ * c₁)) / (c₂))]⟩,
       ⟨1, 0, [((((10 : K) * c₁ * c₁)) / ((9 : K) * c₂))]⟩,
       ⟨1, 2, [(((-(180 : K) * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 1, [((20 : K) * c₁)]⟩,
       ⟨1, 1, [(((-(3 : K) * c₁)) / (c₂))]⟩,
       ⟨1, -2, [(((c₂ * c₂ * c₂)) / ((162 : K) * c₁ * c₁))]⟩,
       ⟨1, -1, [(((-c₁)) / ((2 : K)))]⟩,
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
       ⟨1, 0, [(((-(3 : K) * c₁)) / (c₂))]⟩,
       ⟨1, 0, [(17 : K)]⟩,
       ⟨1, 1, [((((51 : K) * c₁)) / (c₂))]⟩,
       ⟨1, 2, [((((162 : K) * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂))]⟩,
       ⟨1, 2, [((((162 : K) * c₁ * c₁)) / (c₂ * c₂))]⟩,
       ⟨1, 1, [((((3 : K) * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂))]⟩,
       ⟨1, 3, [(((-(18 : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 2, [(((-(6 : K) * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂))]⟩,
       ⟨1, 4, [(((-(972 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 4, [(((-(1458 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂ * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 4, [(((-(27702 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂ * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 5, [((((2916 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂ * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 4, [(((-(1458 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 4, [(((-(1458 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 0, [(-(19 : K))]⟩,
       ⟨1, 1, [(2 : K)]⟩,
       ⟨1, 0, [(((-c₂)) / (c₁))]⟩,
       ⟨1, 0, [(((-(1 : K))) / ((19 : K)))]⟩,
       ⟨1, -1, [(((1 : K)) / ((2 : K)))]⟩,
       ⟨1, 0, [(((-c₁)) / (c₂))]⟩,
       ⟨⟨1, 0, [(((-(20 : K))) / ((19 : K)))]⟩, ⟨1, 0, [((10 : K) * c₁)]⟩, ⟨1, 0, [(((3 : K)) / ((19 : K) * c₂))]⟩, ⟨1, 0, [(((-(3 : K) * c₁)) / ((2 : K) * c₂))]⟩⟩,
       ⟨⟨1, 0, [(-(19 : K))]⟩, ⟨1, -2, [((((19 : K) * c₂ * c₂)) / ((162 : K) * c₁))]⟩, ⟨1, 2, [((((162 : K) * c₁ * c₁)) / (c₂ * c₂ * c₂))]⟩, ⟨1, 0, [(((-c₁)) / (c₂))]⟩⟩,
       ⟨⟨1, 1, [(2 : K)]⟩, ⟨1, 0, [(-c₁)]⟩, ⟨1, 2, [((((6 : K) * c₁)) / (c₂ * c₂))]⟩, ⟨1, 1, [(((-(3 : K) * c₁ * c₁)) / (c₂ * c₂))]⟩⟩⟩ := by
  dsimp (config := { zeta := true, beta := true, iota := true, proj := true }) only [B1StepStgCond]
  try generalize h__d2 : ((c₂ * (v₃ : K)) + s) = d__2 at *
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
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (10 : K) ≠ 0)) hc1) hc1) (mul_ne_zero ((by norm_num : (9 : K) ≠ 0)) hc2))⟩, by b1_jp,
      (by b1_om), by b1_jp⟩,
     ⟨⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-180 : K) ≠ 0)) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-180 : K) ≠ 0)) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-180 : K) ≠ 0)) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero ((by norm_num : (-60 : K) ≠ 0)) hc1) (hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero ((by norm_num : (-60 : K) ≠ 0)) hc1) (hc2)), by b1_om, by b1_om, by b1_eq⟩,
      by b1_jp,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (3 : K) ≠ 0)) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩⟩,
     ⟨by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev⟩,
     ⟨by b1_jp, ⟨by b1_om, by b1_om, by b1_om, by b1_zto, by b1_nz_goal (by norm_num : (17 : K) ≠ 0)⟩, by b1_jp, by b1_jp,
      by b1_jp, (by b1_om), by b1_jp,
      by b1_jp, by b1_jp, (by b1_om), by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-972 : K) ≠ 0)) hc1) hc1) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2) hc2) hc2) hc2))⟩, by b1_jp,
      (by b1_om), by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_zto, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-27702 : K) ≠ 0)) hc1) hc1) hc1) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2) hc2) hc2) hc2) hc2))⟩, by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp⟩,
     ⟨⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (1458 : K) ≠ 0)) hc1) hc1) hc1) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2) hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (1458 : K) ≠ 0)) hc1) hc1) hc1) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2) hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (1458 : K) ≠ 0)) hc1) hc1) hc1) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2) hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (by norm_num : (-19 : K) ≠ 0), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (by norm_num : (2 : K) ≠ 0), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero ((by norm_num : (-1 : K) ≠ 0)) hc2) (hc1)), by b1_om, by b1_om, by b1_eq⟩,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp⟩⟩

set_option linter.unusedVariables false in
set_option maxHeartbeats 2400000 in
private theorem c2a_pos_gt_R3_cond {K : Type u} [Field K] [CharZero K]
    (v₁ v₂ v₃ : ℤ) {c₁ c₂ s : K}
    (hc1 : c₁ ≠ 0) (hc2 : c₂ ≠ 0) (hs : s ≠ 0)
    (hv1 : 0 ≤ v₁)
    (hv2 : v₂ = v₁)
    (hv3p : 0 < v₃)
    (hv3le : v₃ ≤ v₁)
    (hcmp : 0 < v₁ - 2 * v₃ + 1)
    (hv_nz1 : (v₃ : K) ≠ 0)
    (hs_nz1 : ((c₂ * (v₃ : K)) + s) ≠ 0) :
    B1StepStgCond ⟨.XE (.TL), .XR, .XE (.TL), .XL, .XL, .XE (.TR), .XL, .XE (.TE 0), .XR, .XL, .XE (.TE 0), .XL, .XE (.TE 0), .XL, .XL, .XL⟩ (v₁) (v₁) (v₃) c₁ c₂
      ⟨(v₁ - v₂ - v₃), (2 * v₁ - v₂ - v₃ + 1), (-v₂), (v₁ - v₂)⟩ ⟨(v₁ - v₂ - v₃), (3 * v₁ - 2 * v₂ - 2 * v₃ + 1), (-v₂), (2 * v₁ - 2 * v₂ - v₃)⟩ ⟨(v₁ - v₂ - v₃), 0, (-v₂), (-v₁ + v₃ - 1)⟩
      ⟨⟨1, 0, [(((-(20 : K))) / ((19 : K)))]⟩, ⟨1, 0, [((10 : K) * c₁)]⟩, ⟨1, 0, [(((3 : K)) / ((19 : K) * c₂))]⟩, ⟨1, 0, [(((-(3 : K) * c₁)) / ((2 : K) * c₂))]⟩⟩
      ⟨⟨1, 0, [(((-(6 : K))) / ((5 : K)))]⟩, ⟨1, 0, [(((-(9 : K) * c₁ * c₁)) / (c₂ * s))]⟩, ⟨1, 0, [(((1 : K)) / ((5 : K) * c₂))]⟩, ⟨1, 0, [((((3 : K) * c₁ * c₁)) / ((2 : K) * s * c₂ * c₂))]⟩⟩
      ⟨⟨1, 0, [(((-(4 : K))) / ((3 : K)))]⟩, ⟨1, 1, [(-(8 : K) * c₁)]⟩, ⟨1, 0, [(((1 : K)) / ((3 : K) * c₂))]⟩, ⟨1, 1, [((((2 : K) * c₁)) / (c₂))]⟩⟩
      ⟨(v₁ - v₂ - v₃), (3 * v₁ - 2 * v₂ - v₃ + 1), (-v₂), (2 * v₁ - 2 * v₂)⟩ ⟨(v₁ - v₂ - v₃), (2 * v₁ - v₃ + 2), (-2 * v₂ - 1), (v₁ - v₂)⟩ ⟨(-v₃), (-v₃), (-v₂), (-v₂ - 1)⟩
      ⟨⟨1, 0, [((((30 : K) * c₁)) / ((19 : K) * c₂))]⟩,
       ⟨1, 0, [(((-(9 : K) * c₁ * c₁)) / ((5 : K) * s * c₂ * c₂))]⟩,
       ⟨1, 1, [(((-(8 : K) * c₁)) / ((3 : K) * c₂))]⟩,
       ⟨1, 0, [(((24 : K)) / ((19 : K)))]⟩,
       ⟨1, 0, [(((-(4 : K))) / ((19 : K) * c₂))]⟩,
       ⟨1, 1, [(((-(8 : K) * c₁)) / ((19 : K) * c₂ * c₂))]⟩,
       ⟨1, 0, [(((-c₁)) / ((2 : K) * c₂ * c₂))]⟩,
       ⟨1, 1, [((((3 : K) * c₁ * c₁ * c₁)) / (s * c₂ * c₂ * c₂))]⟩,
       ⟨1, 0, [((((48 : K) * c₁)) / ((19 : K) * c₂))]⟩,
       ⟨1, 1, [((((6 : K) * c₁ * c₁ * c₁ * c₁)) / (s * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 1, [(((-(36 : K) * c₁ * c₁ * c₁ * c₁)) / (s * c₂ * c₂ * c₂))]⟩,
       ⟨1, 1, [(((-(288 : K) * c₁ * c₁ * c₁)) / ((19 : K) * s * c₂ * c₂))]⟩,
       ⟨1, 0, [((((18 : K) * c₁ * c₁ * c₁)) / (s * c₂ * c₂))]⟩,
       ⟨1, 1, [((((144 : K) * c₁ * c₁ * c₁ * c₁)) / ((19 : K) * s * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 0, [(-(12 : K) * c₁)]⟩,
       ⟨1, 0, [((((2 : K) * c₁)) / (c₂))]⟩,
       ⟨1, -1, [(((-(19 : K) * c₂ * c₂)) / ((8 : K) * c₁))]⟩,
       ⟨1, 1, [(((-(6 : K) * c₁ * c₁)) / (c₂ * s))]⟩,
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
       ⟨1, 0, [(((-(4 : K) * c₁)) / ((19 : K) * c₂))]⟩,
       ⟨1, 0, [(((20 : K)) / ((19 : K)))]⟩,
       ⟨1, 0, [(((-(40 : K) * c₁)) / ((19 : K) * c₂))]⟩,
       ⟨1, 1, [(((-(8 : K) * c₁ * c₁)) / ((19 : K) * c₂ * c₂))]⟩,
       ⟨1, 1, [(((-(8 : K) * c₁)) / ((19 : K) * c₂))]⟩,
       ⟨1, 1, [((((3 : K) * c₁ * c₁ * c₁)) / (s * c₂ * c₂ * c₂))]⟩,
       ⟨1, 1, [(((-(3 : K) * c₁ * c₁ * c₁ * c₁)) / ((2 : K) * s * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 1, [((((3 : K) * c₁ * c₁ * c₁)) / (s * c₂ * c₂ * c₂))]⟩,
       ⟨1, 2, [(((-(36 : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / ((19 : K) * s * c₂ * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 2, [(((-(48 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / ((19 : K) * s * c₂ * c₂ * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 2, [(((-(1104 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / ((361 : K) * s * c₂ * c₂ * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 2, [(((-(72 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / ((19 : K) * s * c₂ * c₂ * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 2, [(((-(48 : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / ((19 : K) * s * c₂ * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 2, [(((-(48 : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / ((19 : K) * s * c₂ * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 0, [(((-(23 : K))) / ((19 : K)))]⟩,
       ⟨1, 0, [(((-(3 : K))) / ((2 : K)))]⟩,
       ⟨1, 0, [(((-c₂)) / (c₁))]⟩,
       ⟨1, 0, [(((-(19 : K))) / ((23 : K)))]⟩,
       ⟨1, 0, [(((-(2 : K))) / ((3 : K)))]⟩,
       ⟨1, 0, [(((-c₁)) / (c₂))]⟩,
       ⟨⟨1, 0, [(((-(24 : K))) / ((23 : K)))]⟩, ⟨1, 0, [((8 : K) * c₁)]⟩, ⟨1, 0, [(((4 : K)) / ((23 : K) * c₂))]⟩, ⟨1, 0, [(((-(4 : K) * c₁)) / ((3 : K) * c₂))]⟩⟩,
       ⟨⟨1, 0, [(((-(23 : K))) / ((19 : K)))]⟩, ⟨1, -1, [(((-(23 : K) * c₂)) / ((8 : K)))]⟩, ⟨1, 1, [(((-(8 : K) * c₁)) / ((19 : K) * c₂ * c₂))]⟩, ⟨1, 0, [(((-c₁)) / (c₂))]⟩⟩,
       ⟨⟨1, 0, [(((-(3 : K))) / ((2 : K)))]⟩, ⟨1, 1, [((((9 : K) * c₁ * c₁)) / (c₂ * s))]⟩, ⟨1, 0, [(((1 : K)) / ((2 : K) * c₂))]⟩, ⟨1, 1, [(((-(3 : K) * c₁ * c₁)) / (s * c₂ * c₂))]⟩⟩⟩ := by
  dsimp (config := { zeta := true, beta := true, iota := true, proj := true }) only [B1StepStgCond]
  try generalize h__d2 : ((c₂ * (v₃ : K)) + s) = d__2 at *
  refine ⟨⟨by omega, by omega, by omega, by omega, by omega, by omega,
      by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
      by omega, by omega, by omega, by omega⟩,
     ⟨by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero ((by norm_num : (-4 : K) ≠ 0)) (mul_ne_zero ((by norm_num : (19 : K) ≠ 0)) hc2))⟩, by b1_jp,
      (by b1_om), by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero ((by norm_num : (-1 : K) ≠ 0)) hc1) (mul_ne_zero (mul_ne_zero ((by norm_num : (2 : K) ≠ 0)) hc2) hc2))⟩, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (18 : K) ≠ 0)) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (hs) hc2) hc2))⟩, by b1_jp,
      (by b1_om), by b1_jp⟩,
     ⟨⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (144 : K) ≠ 0)) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (19 : K) ≠ 0)) hs) hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (144 : K) ≠ 0)) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (19 : K) ≠ 0)) hs) hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (144 : K) ≠ 0)) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (19 : K) ≠ 0)) hs) hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero ((by norm_num : (48 : K) ≠ 0)) hc1) (mul_ne_zero ((by norm_num : (19 : K) ≠ 0)) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero ((by norm_num : (48 : K) ≠ 0)) hc1) (mul_ne_zero ((by norm_num : (19 : K) ≠ 0)) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      by b1_jp,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (3 : K) ≠ 0)) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (hs) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩⟩,
     ⟨by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev⟩,
     ⟨by b1_jp, ⟨by b1_om, by b1_om, by b1_om, by b1_zto, by b1_nz_goal (div_ne_zero ((by norm_num : (20 : K) ≠ 0)) ((by norm_num : (19 : K) ≠ 0)))⟩, by b1_jp, by b1_jp,
      by b1_jp, (by b1_om), by b1_jp,
      by b1_jp, by b1_jp, (by b1_om), by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_zto, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-36 : K) ≠ 0)) hc1) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (19 : K) ≠ 0)) hs) hc2) hc2) hc2) hc2) hc2))⟩, by b1_jp,
      (by b1_om), by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_zto, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-1104 : K) ≠ 0)) hc1) hc1) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (361 : K) ≠ 0)) hs) hc2) hc2) hc2) hc2) hc2) hc2))⟩, by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp⟩,
     ⟨⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (48 : K) ≠ 0)) hc1) hc1) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (19 : K) ≠ 0)) hs) hc2) hc2) hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (48 : K) ≠ 0)) hc1) hc1) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (19 : K) ≠ 0)) hs) hc2) hc2) hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (48 : K) ≠ 0)) hc1) hc1) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (19 : K) ≠ 0)) hs) hc2) hc2) hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero ((by norm_num : (-23 : K) ≠ 0)) ((by norm_num : (19 : K) ≠ 0))), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero ((by norm_num : (-3 : K) ≠ 0)) ((by norm_num : (2 : K) ≠ 0))), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero ((by norm_num : (-1 : K) ≠ 0)) hc2) (hc1)), by b1_om, by b1_om, by b1_eq⟩,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp⟩⟩

set_option maxHeartbeats 1600000 in
theorem classB1_c2a_pos_gt_norm {K : Type u} [Field K] [CharZero K]
    {F₀ F₁ F₂ F₃ : RatFunc K} {v₁ v₂ v₃ : ℤ} {c₁ c₂ : K}
    (hc1 : c₁ ≠ 0) (hc2 : c₂ ≠ 0)
    (hF₀ : HasOrdVal F₀ 0 1) (hF₁ : HasOrdVal F₁ v₁ c₁)
    (hF₂ : HasOrdVal F₂ v₂ c₂) (hF₃ : HasOrdVal F₃ v₃ 1)
    (hv1 : 0 ≤ v₁) (hv2 : v₂ = v₁) (hv3p : 0 < v₃) (hv3le : v₃ ≤ v₁) (hcmp : 0 < v₁ - 2 * v₃ + 1) :
    B1NormGoal F₀ F₁ F₂ F₃ := by
  rw [hv2] at hF₂
  have hv_nz1 : (v₃ : K) ≠ 0 := by
    have heq : (v₃ : K) = ((v₃ : ℤ) : K) := rfl
    rw [heq]; exact Int.cast_ne_zero.mpr (by omega)
  let sP0 : Polynomial K := polyOfList [(c₂ * (v₃ : K)), (1 : K)]
  obtain ⟨s, hs, hs_all⟩ := exists_ne_zero_eval_ne_zero [sP0] (by
    intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    subst hp
    exact poly_ne_zero_of_coeff 1 (by rw [polyOfList_coeff]; dsimp [listCoeff, List.getD]; exact (by norm_num : (1 : K) ≠ 0)))
  have hs_nz1 : ((c₂ * (v₃ : K)) + s) ≠ 0 := by
    have hev := hs_all sP0 (by simp)
    convert hev using 1; simp only [sP0, polyOfList, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_zero]; ring
  have hcM0 := c2a_pos_gt_M0_cond v₁ v₂ v₃ hc1 hc2 hs hv1 hv2 hv3p hv3le hcmp hv_nz1 hs_nz1
  have hM0 := mkB1CurveBlockA_xtK hF₀ hF₁ hF₂ hF₃ 4 (by b1_om) (-v₁) (-v₁ + v₃ - 1) 1 (by b1_om) 0 1
    (C_k := (((1 : K)) / (c₂))) (D_k := ((c₁) / (c₂))) (div_ne_zero ((by norm_num : (1 : K) ≠ 0)) (hc2)) (div_ne_zero (hc1) (hc2)) (.XL) (.XE (.TE 0)) hcM0.1 hcM0.2.1
    (-v₃) 0 _ _ (by b1_om) (by b1_om) hcM0.2.2.1 hcM0.2.2.2
  have hcM1 := c2a_pos_gt_M1_cond v₁ v₂ v₃ hc1 hc2 hs hv1 hv2 hv3p hv3le hcmp hv_nz1 hs_nz1
  have hM1 := mkB1CurveBlockA_xtK hF₀ hF₁ hF₂ hF₃ 4 (by b1_om) (-v₁) (-v₁ + v₃ - 1) 1 (by b1_om) 0 1
    (C_k := (((2 : K)) / (c₂))) (D_k := ((c₁) / (c₂))) (div_ne_zero ((by norm_num : (2 : K) ≠ 0)) (hc2)) (div_ne_zero (hc1) (hc2)) (.XL) (.XE (.TE 0)) hcM1.1 hcM1.2.1
    (-v₃) 0 _ _ (by b1_om) (by b1_om) hcM1.2.2.1 hcM1.2.2.2
  have hcM2 := c2a_pos_gt_M2_cond v₁ v₂ v₃ hc1 hc2 hs hv1 hv2 hv3p hv3le hcmp hv_nz1 hs_nz1
  have hM2 := mkB1CurveBlockA_xtK hF₀ hF₁ hF₂ hF₃ 4 (by b1_om) (-v₁) (-v₁ + v₃ - 1) 1 (by b1_om) 0 1
    (C_k := (((1 : K)) / (c₂))) (D_k := ((((2 : K) * c₁)) / (c₂))) (div_ne_zero ((by norm_num : (1 : K) ≠ 0)) (hc2)) (div_ne_zero ((by have h_fac : ((2 : K) * c₁) = (2 : K) * c₁ := (by ring); rw [h_fac]; exact mul_ne_zero ((by norm_num : (2 : K) ≠ 0)) hc1 : ((2 : K) * c₁) ≠ 0)) (hc2)) (.XL) (.XE (.TE 0)) hcM2.1 hcM2.2.1
    (-v₃) 0 _ _ (by b1_om) (by b1_om) hcM2.2.2.1 hcM2.2.2.2
  have hcM3 := c2a_pos_gt_M3_cond v₁ v₂ v₃ hc1 hc2 hs hv1 hv2 hv3p hv3le hcmp hv_nz1 hs_nz1
  have hM3 := mkB1CurveBlockA_xtK hF₀ hF₁ hF₂ hF₃ 4 (by b1_om) (-v₁) (-v₁ + v₃ - 1) 1 (by b1_om) 0 1
    (C_k := (((3 : K)) / (c₂))) (D_k := ((c₁) / (c₂))) (div_ne_zero ((by norm_num : (3 : K) ≠ 0)) (hc2)) (div_ne_zero (hc1) (hc2)) (.XL) (.XE (.TE 0)) hcM3.1 hcM3.2.1
    (-v₃) 0 _ _ (by b1_om) (by b1_om) hcM3.2.2.1 hcM3.2.2.2
  have hcM4 := c2a_pos_gt_M4_cond v₁ v₂ v₃ hc1 hc2 hs hv1 hv2 hv3p hv3le hcmp hv_nz1 hs_nz1
  have hM4 := mkB1CurveBlockA_xtK hF₀ hF₁ hF₂ hF₃ 4 (by b1_om) (-v₁) (-v₁ + v₃ - 1) 1 (by b1_om) 0 1
    (C_k := (((1 : K)) / (c₂))) (D_k := ((((3 : K) * c₁)) / (c₂))) (div_ne_zero ((by norm_num : (1 : K) ≠ 0)) (hc2)) (div_ne_zero ((by have h_fac : ((3 : K) * c₁) = (3 : K) * c₁ := (by ring); rw [h_fac]; exact mul_ne_zero ((by norm_num : (3 : K) ≠ 0)) hc1 : ((3 : K) * c₁) ≠ 0)) (hc2)) (.XL) (.XE (.TE 0)) hcM4.1 hcM4.2.1
    (-v₃) 0 _ _ (by b1_om) (by b1_om) hcM4.2.2.1 hcM4.2.2.2
  have hcM5 := c2a_pos_gt_M5_cond v₁ v₂ v₃ hc1 hc2 hs hv1 hv2 hv3p hv3le hcmp hv_nz1 hs_nz1
  have hM5 := mkB1CurveBlockA_xtK hF₀ hF₁ hF₂ hF₃ 4 (by b1_om) 1 v₃ 1 (by b1_om) 0 1
    (C_k := ((s) / (c₂))) (D_k := ((((3 : K) * c₁)) / (c₂))) (div_ne_zero (hs) (hc2)) (div_ne_zero ((by have h_fac : ((3 : K) * c₁) = (3 : K) * c₁ := (by ring); rw [h_fac]; exact mul_ne_zero ((by norm_num : (3 : K) ≠ 0)) hc1 : ((3 : K) * c₁) ≠ 0)) (hc2)) (.XL) (.XL) hcM5.1 hcM5.2.1
    (-v₃) 0 _ _ (by b1_om) (by b1_om) hcM5.2.2.1 hcM5.2.2.2
  have hL0 := b1_step_ord_xt_staged hF₀ hF₁ hF₂ hF₃ hM0.2.2 hM1.2.2 hM2.2.2 _ _ _ _ _ (c2a_pos_gt_L0_cond v₁ v₂ v₃ hc1 hc2 hs hv1 hv2 hv3p hv3le hcmp hv_nz1 hs_nz1)
  have hL1 := b1_step_ord_xt_staged hF₀ hF₁ hF₂ hF₃ hL0.2.1 hM3.2.2 hM4.2.2 _ _ _ _ _ (c2a_pos_gt_L1_cond v₁ v₂ v₃ hc1 hc2 hs hv1 hv2 hv3p hv3le hcmp hv_nz1 hs_nz1)
  have hL2 := b1_step_ord_xt_staged hF₀ hF₁ hF₂ hF₃ hL0.2.2.1 hL1.2.2.1 hM5.2.2 _ _ _ _ _ (c2a_pos_gt_L2_cond v₁ v₂ v₃ hc1 hc2 hs hv1 hv2 hv3p hv3le hcmp hv_nz1 hs_nz1)
  have hL3 := b1_step_ord_xt_staged hF₀ hF₁ hF₂ hF₃ hL0.2.2.2 hL1.2.2.2 hL2.2.2.2 _ _ _ _ _ (c2a_pos_gt_L3_cond v₁ v₂ v₃ hc1 hc2 hs hv1 hv2 hv3p hv3le hcmp hv_nz1 hs_nz1)
  have hR0 := b1_step_ord_xt_staged hF₀ hF₁ hF₂ hF₃ hM2.2.2 hM4.2.2 hM5.2.2 _ _ _ _ _ (c2a_pos_gt_R0_cond v₁ v₂ v₃ hc1 hc2 hs hv1 hv2 hv3p hv3le hcmp hv_nz1 hs_nz1)
  have hR1 := b1_step_ord_xt_staged hF₀ hF₁ hF₂ hF₃ hM1.2.2 hM3.2.2 hR0.2.2.2 _ _ _ _ _ (c2a_pos_gt_R1_cond v₁ v₂ v₃ hc1 hc2 hs hv1 hv2 hv3p hv3le hcmp hv_nz1 hs_nz1)
  have hR2 := b1_step_ord_xt_staged hF₀ hF₁ hF₂ hF₃ hM0.2.2 hR1.2.2.1 hR0.2.2.1 _ _ _ _ _ (c2a_pos_gt_R2_cond v₁ v₂ v₃ hc1 hc2 hs hv1 hv2 hv3p hv3le hcmp hv_nz1 hs_nz1)
  have hR3 := b1_step_ord_xt_staged hF₀ hF₁ hF₂ hF₃ hR2.2.1 hR1.2.1 hR0.2.1 _ _ _ _ _ (c2a_pos_gt_R3_cond v₁ v₂ v₃ hc1 hc2 hs hv1 hv2 hv3p hv3le hcmp hv_nz1 hs_nz1)
  refine finish_xt_chamber ⟨hM0.1, hM0.2.1⟩ ⟨hM1.1, hM1.2.1⟩ ⟨hM2.1, hM2.2.1⟩
    ⟨hM3.1, hM3.2.1⟩ ⟨hM4.1, hM4.2.1⟩ ⟨hM5.1, hM5.2.1⟩
    hL0.1 hL1.1 hL2.1 hL3.1 hR0.1 hR1.1 hR2.1 hR3.1 1 0 1 ?_
  simp only [leftPath, rightPath, step₁₂₃, step₁₂₄, step₁₃₄, step₂₃₄, onTriple, readTriple,
    Function.update_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Fin.isValue, Fin.reduceEq, ↓reduceIte]
  exact pgl2_of_ord_neK hL2.2.1 hR3.2.2.1 0 1 (by dsimp; omega)

set_option linter.unusedVariables false in
private theorem c2a_pos_eq_M0_cond {K : Type u} [Field K] [CharZero K]
    (v₁ v₂ v₃ : ℤ) {c₁ c₂ s : K}
    (hc1 : c₁ ≠ 0) (hc2 : c₂ ≠ 0) (hs : s ≠ 0)
    (hv1 : v₁ = 2 * v₃ - 1)
    (hv2 : v₂ = 2 * v₃ - 1)
    (hv3p : 0 < v₃)
    (hv_nz1 : (v₃ : K) ≠ 0)
    (hs_nz1 : ((c₂ * (v₃ : K)) + s) ≠ 0) :
    XTCondQ (.XL) (-v₁ + v₃ - 1) ((2 * v₃ - 1) * 1 + (-v₁)) ⟨4, 1, [((c₁) / (c₂))]⟩ ⟨4, 0, [c₁ * ((((1 : K)) / (c₂)))]⟩ ∧
    XTCondQ (.XE (.TE 0)) (match (.XL : XTMode) with | .XL => (-v₁ + v₃ - 1) | .XR => (2 * v₃ - 1) * 1 + (-v₁) | .XE _ => (-v₁ + v₃ - 1)) ((2 * v₃ - 1) * 1 + (-v₁) + (-v₁ + v₃ - 1))
      (xtAddJ (.XL) ⟨4, 1, [((c₁) / (c₂))]⟩ ⟨4, 0, [c₁ * ((((1 : K)) / (c₂)))]⟩) ⟨4, 0 + 1, [c₂ * ((((1 : K)) / (c₂))) * (((c₁) / (c₂)))]⟩ ∧
    JPDivOK (jpNeg (xtAddJ (.XE (.TE 0)) (xtAddJ (.XL) ⟨4, 1, [((c₁) / (c₂))]⟩ ⟨4, 0, [c₁ * ((((1 : K)) / (c₂)))]⟩) ⟨4, 0 + 1, [c₂ * ((((1 : K)) / (c₂))) * (((c₁) / (c₂)))]⟩)) ⟨4, 1, [((c₁) / (c₂))]⟩ ⟨2, 0, [(-(2 : K))]⟩ ∧
    JPDivOK (jpMul ⟨2, 0, [(-(2 : K))]⟩ ⟨4, 1, [((c₁) / (c₂))]⟩) ⟨4, 0, [(((1 : K)) / (c₂))]⟩ ⟨2, 1, [(-(2 : K) * c₁)]⟩ := by
  try generalize h__d2 : ((c₂ * (v₃ : K)) + s) = d__2 at *
  refine ⟨(by b1_om), ⟨by b1_om, by b1_om, by b1_om, by b1_zto, by b1_nz_goal (div_ne_zero (mul_ne_zero ((by norm_num : (2 : K) ≠ 0)) hc1) (hc2))⟩,
    ⟨by b1_om, by b1_nz_goal (div_ne_zero (hc1) (hc2)), by b1_om, by b1_om, by b1_eq⟩,
    ⟨by b1_om, by b1_nz_goal (div_ne_zero ((by norm_num : (1 : K) ≠ 0)) (hc2)), by b1_om, by b1_om, by b1_eq⟩⟩

set_option linter.unusedVariables false in
private theorem c2a_pos_eq_M1_cond {K : Type u} [Field K] [CharZero K]
    (v₁ v₂ v₃ : ℤ) {c₁ c₂ s : K}
    (hc1 : c₁ ≠ 0) (hc2 : c₂ ≠ 0) (hs : s ≠ 0)
    (hv1 : v₁ = 2 * v₃ - 1)
    (hv2 : v₂ = 2 * v₃ - 1)
    (hv3p : 0 < v₃)
    (hv_nz1 : (v₃ : K) ≠ 0)
    (hs_nz1 : ((c₂ * (v₃ : K)) + s) ≠ 0) :
    XTCondQ (.XL) (-v₁ + v₃ - 1) ((2 * v₃ - 1) * 1 + (-v₁)) ⟨4, 1, [((c₁) / (c₂))]⟩ ⟨4, 0, [c₁ * ((((2 : K)) / (c₂)))]⟩ ∧
    XTCondQ (.XE (.TE 0)) (match (.XL : XTMode) with | .XL => (-v₁ + v₃ - 1) | .XR => (2 * v₃ - 1) * 1 + (-v₁) | .XE _ => (-v₁ + v₃ - 1)) ((2 * v₃ - 1) * 1 + (-v₁) + (-v₁ + v₃ - 1))
      (xtAddJ (.XL) ⟨4, 1, [((c₁) / (c₂))]⟩ ⟨4, 0, [c₁ * ((((2 : K)) / (c₂)))]⟩) ⟨4, 0 + 1, [c₂ * ((((2 : K)) / (c₂))) * (((c₁) / (c₂)))]⟩ ∧
    JPDivOK (jpNeg (xtAddJ (.XE (.TE 0)) (xtAddJ (.XL) ⟨4, 1, [((c₁) / (c₂))]⟩ ⟨4, 0, [c₁ * ((((2 : K)) / (c₂)))]⟩) ⟨4, 0 + 1, [c₂ * ((((2 : K)) / (c₂))) * (((c₁) / (c₂)))]⟩)) ⟨4, 1, [((c₁) / (c₂))]⟩ ⟨2, 0, [(-(3 : K))]⟩ ∧
    JPDivOK (jpMul ⟨2, 0, [(-(3 : K))]⟩ ⟨4, 1, [((c₁) / (c₂))]⟩) ⟨4, 0, [(((2 : K)) / (c₂))]⟩ ⟨2, 1, [(((-(3 : K) * c₁)) / ((2 : K)))]⟩ := by
  try generalize h__d2 : ((c₂ * (v₃ : K)) + s) = d__2 at *
  refine ⟨(by b1_om), ⟨by b1_om, by b1_om, by b1_om, by b1_zto, by b1_nz_goal (div_ne_zero (mul_ne_zero ((by norm_num : (3 : K) ≠ 0)) hc1) (hc2))⟩,
    ⟨by b1_om, by b1_nz_goal (div_ne_zero (hc1) (hc2)), by b1_om, by b1_om, by b1_eq⟩,
    ⟨by b1_om, by b1_nz_goal (div_ne_zero ((by norm_num : (2 : K) ≠ 0)) (hc2)), by b1_om, by b1_om, by b1_eq⟩⟩

set_option linter.unusedVariables false in
private theorem c2a_pos_eq_M2_cond {K : Type u} [Field K] [CharZero K]
    (v₁ v₂ v₃ : ℤ) {c₁ c₂ s : K}
    (hc1 : c₁ ≠ 0) (hc2 : c₂ ≠ 0) (hs : s ≠ 0)
    (hv1 : v₁ = 2 * v₃ - 1)
    (hv2 : v₂ = 2 * v₃ - 1)
    (hv3p : 0 < v₃)
    (hv_nz1 : (v₃ : K) ≠ 0)
    (hs_nz1 : ((c₂ * (v₃ : K)) + s) ≠ 0) :
    XTCondQ (.XL) (-v₁ + v₃ - 1) ((2 * v₃ - 1) * 1 + (-v₁)) ⟨4, 1, [((((2 : K) * c₁)) / (c₂))]⟩ ⟨4, 0, [c₁ * ((((1 : K)) / (c₂)))]⟩ ∧
    XTCondQ (.XE (.TE 0)) (match (.XL : XTMode) with | .XL => (-v₁ + v₃ - 1) | .XR => (2 * v₃ - 1) * 1 + (-v₁) | .XE _ => (-v₁ + v₃ - 1)) ((2 * v₃ - 1) * 1 + (-v₁) + (-v₁ + v₃ - 1))
      (xtAddJ (.XL) ⟨4, 1, [((((2 : K) * c₁)) / (c₂))]⟩ ⟨4, 0, [c₁ * ((((1 : K)) / (c₂)))]⟩) ⟨4, 0 + 1, [c₂ * ((((1 : K)) / (c₂))) * (((((2 : K) * c₁)) / (c₂)))]⟩ ∧
    JPDivOK (jpNeg (xtAddJ (.XE (.TE 0)) (xtAddJ (.XL) ⟨4, 1, [((((2 : K) * c₁)) / (c₂))]⟩ ⟨4, 0, [c₁ * ((((1 : K)) / (c₂)))]⟩) ⟨4, 0 + 1, [c₂ * ((((1 : K)) / (c₂))) * (((((2 : K) * c₁)) / (c₂)))]⟩)) ⟨4, 1, [((((2 : K) * c₁)) / (c₂))]⟩ ⟨2, 0, [(-(2 : K))]⟩ ∧
    JPDivOK (jpMul ⟨2, 0, [(-(2 : K))]⟩ ⟨4, 1, [((((2 : K) * c₁)) / (c₂))]⟩) ⟨4, 0, [(((1 : K)) / (c₂))]⟩ ⟨2, 1, [(-(4 : K) * c₁)]⟩ := by
  try generalize h__d2 : ((c₂ * (v₃ : K)) + s) = d__2 at *
  refine ⟨(by b1_om), ⟨by b1_om, by b1_om, by b1_om, by b1_zto, by b1_nz_goal (div_ne_zero (mul_ne_zero ((by norm_num : (4 : K) ≠ 0)) hc1) (hc2))⟩,
    ⟨by b1_om, by b1_nz_goal (div_ne_zero ((by have h_fac : ((2 : K) * c₁) = (2 : K) * c₁ := (by ring); rw [h_fac]; exact mul_ne_zero ((by norm_num : (2 : K) ≠ 0)) hc1 : ((2 : K) * c₁) ≠ 0)) (hc2)), by b1_om, by b1_om, by b1_eq⟩,
    ⟨by b1_om, by b1_nz_goal (div_ne_zero ((by norm_num : (1 : K) ≠ 0)) (hc2)), by b1_om, by b1_om, by b1_eq⟩⟩

set_option linter.unusedVariables false in
private theorem c2a_pos_eq_M3_cond {K : Type u} [Field K] [CharZero K]
    (v₁ v₂ v₃ : ℤ) {c₁ c₂ s : K}
    (hc1 : c₁ ≠ 0) (hc2 : c₂ ≠ 0) (hs : s ≠ 0)
    (hv1 : v₁ = 2 * v₃ - 1)
    (hv2 : v₂ = 2 * v₃ - 1)
    (hv3p : 0 < v₃)
    (hv_nz1 : (v₃ : K) ≠ 0)
    (hs_nz1 : ((c₂ * (v₃ : K)) + s) ≠ 0) :
    XTCondQ (.XL) (-v₁ + v₃ - 1) ((2 * v₃ - 1) * 1 + (-v₁)) ⟨4, 1, [((c₁) / (c₂))]⟩ ⟨4, 0, [c₁ * ((((3 : K)) / (c₂)))]⟩ ∧
    XTCondQ (.XE (.TE 0)) (match (.XL : XTMode) with | .XL => (-v₁ + v₃ - 1) | .XR => (2 * v₃ - 1) * 1 + (-v₁) | .XE _ => (-v₁ + v₃ - 1)) ((2 * v₃ - 1) * 1 + (-v₁) + (-v₁ + v₃ - 1))
      (xtAddJ (.XL) ⟨4, 1, [((c₁) / (c₂))]⟩ ⟨4, 0, [c₁ * ((((3 : K)) / (c₂)))]⟩) ⟨4, 0 + 1, [c₂ * ((((3 : K)) / (c₂))) * (((c₁) / (c₂)))]⟩ ∧
    JPDivOK (jpNeg (xtAddJ (.XE (.TE 0)) (xtAddJ (.XL) ⟨4, 1, [((c₁) / (c₂))]⟩ ⟨4, 0, [c₁ * ((((3 : K)) / (c₂)))]⟩) ⟨4, 0 + 1, [c₂ * ((((3 : K)) / (c₂))) * (((c₁) / (c₂)))]⟩)) ⟨4, 1, [((c₁) / (c₂))]⟩ ⟨2, 0, [(-(4 : K))]⟩ ∧
    JPDivOK (jpMul ⟨2, 0, [(-(4 : K))]⟩ ⟨4, 1, [((c₁) / (c₂))]⟩) ⟨4, 0, [(((3 : K)) / (c₂))]⟩ ⟨2, 1, [(((-(4 : K) * c₁)) / ((3 : K)))]⟩ := by
  try generalize h__d2 : ((c₂ * (v₃ : K)) + s) = d__2 at *
  refine ⟨(by b1_om), ⟨by b1_om, by b1_om, by b1_om, by b1_zto, by b1_nz_goal (div_ne_zero (mul_ne_zero ((by norm_num : (4 : K) ≠ 0)) hc1) (hc2))⟩,
    ⟨by b1_om, by b1_nz_goal (div_ne_zero (hc1) (hc2)), by b1_om, by b1_om, by b1_eq⟩,
    ⟨by b1_om, by b1_nz_goal (div_ne_zero ((by norm_num : (3 : K) ≠ 0)) (hc2)), by b1_om, by b1_om, by b1_eq⟩⟩

set_option linter.unusedVariables false in
private theorem c2a_pos_eq_M4_cond {K : Type u} [Field K] [CharZero K]
    (v₁ v₂ v₃ : ℤ) {c₁ c₂ s : K}
    (hc1 : c₁ ≠ 0) (hc2 : c₂ ≠ 0) (hs : s ≠ 0)
    (hv1 : v₁ = 2 * v₃ - 1)
    (hv2 : v₂ = 2 * v₃ - 1)
    (hv3p : 0 < v₃)
    (hv_nz1 : (v₃ : K) ≠ 0)
    (hs_nz1 : ((c₂ * (v₃ : K)) + s) ≠ 0) :
    XTCondQ (.XL) (-v₁ + v₃ - 1) ((2 * v₃ - 1) * 1 + (-v₁)) ⟨4, 1, [((((3 : K) * c₁)) / (c₂))]⟩ ⟨4, 0, [c₁ * ((((1 : K)) / (c₂)))]⟩ ∧
    XTCondQ (.XE (.TE 0)) (match (.XL : XTMode) with | .XL => (-v₁ + v₃ - 1) | .XR => (2 * v₃ - 1) * 1 + (-v₁) | .XE _ => (-v₁ + v₃ - 1)) ((2 * v₃ - 1) * 1 + (-v₁) + (-v₁ + v₃ - 1))
      (xtAddJ (.XL) ⟨4, 1, [((((3 : K) * c₁)) / (c₂))]⟩ ⟨4, 0, [c₁ * ((((1 : K)) / (c₂)))]⟩) ⟨4, 0 + 1, [c₂ * ((((1 : K)) / (c₂))) * (((((3 : K) * c₁)) / (c₂)))]⟩ ∧
    JPDivOK (jpNeg (xtAddJ (.XE (.TE 0)) (xtAddJ (.XL) ⟨4, 1, [((((3 : K) * c₁)) / (c₂))]⟩ ⟨4, 0, [c₁ * ((((1 : K)) / (c₂)))]⟩) ⟨4, 0 + 1, [c₂ * ((((1 : K)) / (c₂))) * (((((3 : K) * c₁)) / (c₂)))]⟩)) ⟨4, 1, [((((3 : K) * c₁)) / (c₂))]⟩ ⟨2, 0, [(-(2 : K))]⟩ ∧
    JPDivOK (jpMul ⟨2, 0, [(-(2 : K))]⟩ ⟨4, 1, [((((3 : K) * c₁)) / (c₂))]⟩) ⟨4, 0, [(((1 : K)) / (c₂))]⟩ ⟨2, 1, [(-(6 : K) * c₁)]⟩ := by
  try generalize h__d2 : ((c₂ * (v₃ : K)) + s) = d__2 at *
  refine ⟨(by b1_om), ⟨by b1_om, by b1_om, by b1_om, by b1_zto, by b1_nz_goal (div_ne_zero (mul_ne_zero ((by norm_num : (6 : K) ≠ 0)) hc1) (hc2))⟩,
    ⟨by b1_om, by b1_nz_goal (div_ne_zero ((by have h_fac : ((3 : K) * c₁) = (3 : K) * c₁ := (by ring); rw [h_fac]; exact mul_ne_zero ((by norm_num : (3 : K) ≠ 0)) hc1 : ((3 : K) * c₁) ≠ 0)) (hc2)), by b1_om, by b1_om, by b1_eq⟩,
    ⟨by b1_om, by b1_nz_goal (div_ne_zero ((by norm_num : (1 : K) ≠ 0)) (hc2)), by b1_om, by b1_om, by b1_eq⟩⟩

set_option linter.unusedVariables false in
private theorem c2a_pos_eq_M5_cond {K : Type u} [Field K] [CharZero K]
    (v₁ v₂ v₃ : ℤ) {c₁ c₂ s : K}
    (hc1 : c₁ ≠ 0) (hc2 : c₂ ≠ 0) (hs : s ≠ 0)
    (hv1 : v₁ = 2 * v₃ - 1)
    (hv2 : v₂ = 2 * v₃ - 1)
    (hv3p : 0 < v₃)
    (hv_nz1 : (v₃ : K) ≠ 0)
    (hs_nz1 : ((c₂ * (v₃ : K)) + s) ≠ 0) :
    XTCondQ (.XL) v₃ ((2 * v₃ - 1) * 1 + 1) ⟨4, 1, [((((3 : K) * c₁)) / (c₂))]⟩ ⟨4, 0, [c₁ * (((s) / (c₂)))]⟩ ∧
    XTCondQ (.XL) (match (.XL : XTMode) with | .XL => v₃ | .XR => (2 * v₃ - 1) * 1 + 1 | .XE _ => v₃) ((2 * v₃ - 1) * 1 + 1 + v₃)
      (xtAddJ (.XL) ⟨4, 1, [((((3 : K) * c₁)) / (c₂))]⟩ ⟨4, 0, [c₁ * (((s) / (c₂)))]⟩) ⟨4, 0 + 1, [c₂ * (((s) / (c₂))) * (((((3 : K) * c₁)) / (c₂)))]⟩ ∧
    JPDivOK (jpNeg (xtAddJ (.XL) (xtAddJ (.XL) ⟨4, 1, [((((3 : K) * c₁)) / (c₂))]⟩ ⟨4, 0, [c₁ * (((s) / (c₂)))]⟩) ⟨4, 0 + 1, [c₂ * (((s) / (c₂))) * (((((3 : K) * c₁)) / (c₂)))]⟩)) ⟨4, 1, [((((3 : K) * c₁)) / (c₂))]⟩ ⟨2, 0, [(-(1 : K))]⟩ ∧
    JPDivOK (jpMul ⟨2, 0, [(-(1 : K))]⟩ ⟨4, 1, [((((3 : K) * c₁)) / (c₂))]⟩) ⟨4, 0, [((s) / (c₂))]⟩ ⟨2, 1, [(((-(3 : K) * c₁)) / (s))]⟩ := by
  try generalize h__d2 : ((c₂ * (v₃ : K)) + s) = d__2 at *
  refine ⟨(by b1_om), (by b1_om),
    ⟨by b1_om, by b1_nz_goal (div_ne_zero ((by have h_fac : ((3 : K) * c₁) = (3 : K) * c₁ := (by ring); rw [h_fac]; exact mul_ne_zero ((by norm_num : (3 : K) ≠ 0)) hc1 : ((3 : K) * c₁) ≠ 0)) (hc2)), by b1_om, by b1_om, by b1_eq⟩,
    ⟨by b1_om, by b1_nz_goal (div_ne_zero (hs) (hc2)), by b1_om, by b1_om, by b1_eq⟩⟩

set_option linter.unusedVariables false in
set_option maxHeartbeats 2400000 in
private theorem c2a_pos_eq_L0_cond {K : Type u} [Field K] [CharZero K]
    (v₁ v₂ v₃ : ℤ) {c₁ c₂ s : K}
    (hc1 : c₁ ≠ 0) (hc2 : c₂ ≠ 0) (hs : s ≠ 0)
    (hv1 : v₁ = 2 * v₃ - 1)
    (hv2 : v₂ = 2 * v₃ - 1)
    (hv3p : 0 < v₃)
    (hv_nz1 : (v₃ : K) ≠ 0)
    (hs_nz1 : ((c₂ * (v₃ : K)) + s) ≠ 0) :
    B1StepStgCond ⟨.XE (.TL), .XR, .XE (.TL), .XL, .XL, .XE (.TR), .XL, .XE (.TE 0), .XR, .XL, .XL, .XL, .XE (.TE 0), .XL, .XL, .XL⟩ (2 * v₃ - 1) (2 * v₃ - 1) (v₃) c₁ c₂
      ⟨(-v₃), 0, (-v₁), (-v₁ + v₃ - 1)⟩ ⟨(-v₃), 0, (-v₁), (-v₁ + v₃ - 1)⟩ ⟨(-v₃), 0, (-v₁), (-v₁ + v₃ - 1)⟩
      ⟨⟨2, 0, [(-(2 : K))]⟩, ⟨2, 1, [(-(2 : K) * c₁)]⟩, ⟨4, 0, [(((1 : K)) / (c₂))]⟩, ⟨4, 1, [((c₁) / (c₂))]⟩⟩
      ⟨⟨2, 0, [(-(3 : K))]⟩, ⟨2, 1, [(((-(3 : K) * c₁)) / ((2 : K)))]⟩, ⟨4, 0, [(((2 : K)) / (c₂))]⟩, ⟨4, 1, [((c₁) / (c₂))]⟩⟩
      ⟨⟨2, 0, [(-(2 : K))]⟩, ⟨2, 1, [(-(4 : K) * c₁)]⟩, ⟨4, 0, [(((1 : K)) / (c₂))]⟩, ⟨4, 1, [((((2 : K) * c₁)) / (c₂))]⟩⟩
      ⟨(v₁ - v₂ - v₃), (3 * v₁ - 2 * v₂ - v₃ + 1), (-v₂), (2 * v₁ - 2 * v₂)⟩ ⟨(-v₁ + v₂ - v₃), (2 * v₁ - v₃ + 2), (-2 * v₁ - 1), (v₁ - v₂)⟩ ⟨(-3 * v₁ + 2 * v₂ - 1), (-3 * v₁ + 2 * v₂ + v₃ - 1), (-3 * v₁ + v₂ + v₃ - 1), (-3 * v₁ + v₂ + 2 * v₃ - 2)⟩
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
       ⟨2, 0, [c₁, (-(16 : K) * (v₃ : K) * c₁ * c₁ + (8 : K) * c₁ * c₁)]⟩,
       ⟨2, 0, [c₂, (-(16 : K) * (v₃ : K) * c₁ * c₂ + (8 : K) * c₁ * c₂)]⟩,
       ⟨2, 0, [(1 : K), (-(8 : K) * (v₃ : K) * c₁)]⟩,
       ⟨2, 0, [c₁, ((16 : K) * (v₃ : K) * c₁ * c₁ - (8 : K) * c₁ * c₁)]⟩,
       ⟨2, 0, [c₂, ((16 : K) * (v₃ : K) * c₁ * c₂ - (8 : K) * c₁ * c₂)]⟩,
       ⟨1, 0, [(1 : K)]⟩,
       ⟨1, 0, [c₁]⟩,
       ⟨2, 0, [c₂, (-(16 : K) * (v₃ : K) * c₁ * c₂ + (8 : K) * c₁ * c₂)]⟩,
       ⟨2, 0, [(1 : K), (-(8 : K) * (v₃ : K) * c₁)]⟩,
       ⟨2, 0, [(((-(2 : K) * c₁)) / (c₂)), ((((32 : K) * (v₃ : K) * c₁ * c₁)) / (c₂))]⟩,
       ⟨2, 0, [(4 : K), (-(16 : K) * (v₃ : K) * c₁)]⟩,
       ⟨2, 1, [((((8 : K) * c₁)) / (c₂)), (((-(32 : K) * (v₃ : K) * c₁ * c₁)) / (c₂))]⟩,
       ⟨2, 1, [(((-(8 : K) * c₁ * c₁)) / (c₂ * c₂)), (((-(128 : K) * (v₃ : K) * c₁ * c₁ * c₁ + (64 : K) * c₁ * c₁ * c₁)) / (c₂ * c₂))]⟩,
       ⟨2, 1, [(((-(8 : K) * c₁)) / (c₂)), (((-(128 : K) * (v₃ : K) * c₁ * c₁ + (64 : K) * c₁ * c₁)) / (c₂))]⟩,
       ⟨2, 2, [((((2 : K) * c₁ * c₁)) / (c₂ * c₂)), (((-(16 : K) * (v₃ : K) * c₁ * c₁ * c₁)) / (c₂ * c₂))]⟩,
       ⟨2, 3, [((((2 : K) * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂)), (((-(32 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂))]⟩,
       ⟨1, 2, [((((2 : K) * c₁ * c₁)) / (c₂ * c₂))]⟩,
       ⟨2, 4, [((((16 : K) * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂ * c₂)), (((-(128 : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨2, 4, [((((32 : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂ * c₂ * c₂)), ((((256 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (256 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨2, 4, [((((160 : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂ * c₂ * c₂)), (((-(1280 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨2, 5, [(((-(32 : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂ * c₂ * c₂)), ((((256 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨2, 4, [((((32 : K) * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂ * c₂)), ((((256 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (256 : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨2, 4, [((((32 : K) * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂ * c₂)), ((((256 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (256 : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨2, 0, [(-(5 : K)), ((40 : K) * (v₃ : K) * c₁)]⟩,
       ⟨2, 1, [(1 : K), (-(8 : K) * (v₃ : K) * c₁)]⟩,
       ⟨2, 0, [(((-c₂)) / (c₁))]⟩,
       ⟨2, 0, [(((-(1 : K))) / ((5 : K))), (((-(8 : K) * (v₃ : K) * c₁)) / ((5 : K)))]⟩,
       ⟨2, -1, [(1 : K), ((8 : K) * (v₃ : K) * c₁)]⟩,
       ⟨2, 0, [(((-c₁)) / (c₂))]⟩,
       ⟨⟨2, 0, [(((-(6 : K))) / ((5 : K))), (((-(48 : K) * (v₃ : K) * c₁)) / ((5 : K)))]⟩, ⟨2, 0, [((6 : K) * c₁), ((48 : K) * (v₃ : K) * c₁ * c₁)]⟩, ⟨2, 0, [(((2 : K)) / ((5 : K) * c₂)), ((((16 : K) * (v₃ : K) * c₁ - (16 : K) * c₁)) / ((5 : K) * c₂))]⟩, ⟨2, 0, [(((-(2 : K) * c₁)) / (c₂)), (((-(16 : K) * (v₃ : K) * c₁ * c₁)) / (c₂))]⟩⟩,
       ⟨⟨2, 0, [(-(5 : K)), ((40 : K) * (v₃ : K) * c₁)]⟩, ⟨2, -1, [(((-(5 : K) * c₂)) / ((8 : K))), ((5 : K) * (v₃ : K) * c₁ * c₂ - (5 : K) * c₁ * c₂)]⟩, ⟨2, 1, [(((-(8 : K) * c₁)) / (c₂ * c₂))]⟩, ⟨2, 0, [(((-c₁)) / (c₂))]⟩⟩,
       ⟨⟨1, 1, [(1 : K)]⟩, ⟨1, 2, [((2 : K) * c₁)]⟩, ⟨1, 1, [(((-(1 : K))) / (c₂))]⟩, ⟨1, 2, [(((-(2 : K) * c₁)) / (c₂))]⟩⟩⟩ := by
  dsimp (config := { zeta := true, beta := true, iota := true, proj := true }) only [B1StepStgCond]
  try generalize h__d2 : ((c₂ * (v₃ : K)) + s) = d__2 at *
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
private theorem c2a_pos_eq_L1_cond {K : Type u} [Field K] [CharZero K]
    (v₁ v₂ v₃ : ℤ) {c₁ c₂ s : K}
    (hc1 : c₁ ≠ 0) (hc2 : c₂ ≠ 0) (hs : s ≠ 0)
    (hv1 : v₁ = 2 * v₃ - 1)
    (hv2 : v₂ = 2 * v₃ - 1)
    (hv3p : 0 < v₃)
    (hv_nz1 : (v₃ : K) ≠ 0)
    (hs_nz1 : ((c₂ * (v₃ : K)) + s) ≠ 0) :
    B1StepStgCond ⟨.XE (.TL), .XR, .XE (.TL), .XL, .XL, .XE (.TR), .XL, .XE (.TE 0), .XR, .XL, .XE (.TE 0), .XL, .XE (.TE 0), .XL, .XL, .XL⟩ (2 * v₃ - 1) (2 * v₃ - 1) (v₃) c₁ c₂
      ⟨(v₁ - v₂ - v₃), (3 * v₁ - 2 * v₂ - v₃ + 1), (-v₂), (2 * v₁ - 2 * v₂)⟩ ⟨(-v₃), 0, (-v₁), (-v₁ + v₃ - 1)⟩ ⟨(-v₃), 0, (-v₁), (-v₁ + v₃ - 1)⟩
      ⟨⟨2, 0, [(((-(6 : K))) / ((5 : K))), (((-(48 : K) * (v₃ : K) * c₁)) / ((5 : K)))]⟩, ⟨2, 0, [((6 : K) * c₁), ((48 : K) * (v₃ : K) * c₁ * c₁)]⟩, ⟨2, 0, [(((2 : K)) / ((5 : K) * c₂)), ((((16 : K) * (v₃ : K) * c₁ - (16 : K) * c₁)) / ((5 : K) * c₂))]⟩, ⟨2, 0, [(((-(2 : K) * c₁)) / (c₂)), (((-(16 : K) * (v₃ : K) * c₁ * c₁)) / (c₂))]⟩⟩
      ⟨⟨2, 0, [(-(4 : K))]⟩, ⟨2, 1, [(((-(4 : K) * c₁)) / ((3 : K)))]⟩, ⟨4, 0, [(((3 : K)) / (c₂))]⟩, ⟨4, 1, [((c₁) / (c₂))]⟩⟩
      ⟨⟨2, 0, [(-(2 : K))]⟩, ⟨2, 1, [(-(6 : K) * c₁)]⟩, ⟨4, 0, [(((1 : K)) / (c₂))]⟩, ⟨4, 1, [((((3 : K) * c₁)) / (c₂))]⟩⟩
      ⟨(v₁ - v₂ - v₃), (3 * v₁ - 2 * v₂ - v₃ + 1), (-v₂), (2 * v₁ - 2 * v₂)⟩ ⟨(-v₃), (2 * v₁ - v₃ + 2), (-v₁ - v₂ - 1), (v₁ - v₂)⟩ ⟨(-v₃), (-3 * v₁ + 2 * v₂ + v₃ - 1), (-v₂), (-3 * v₁ + v₂ + 2 * v₃ - 2)⟩
      ⟨⟨2, 0, [((((12 : K) * c₁)) / ((5 : K) * c₂)), ((((192 : K) * (v₃ : K) * c₁ * c₁)) / ((5 : K) * c₂))]⟩,
       ⟨2, 1, [(((-(4 : K) * c₁)) / (c₂))]⟩,
       ⟨2, 1, [(((-(6 : K) * c₁)) / (c₂))]⟩,
       ⟨2, 0, [(((24 : K)) / ((5 : K))), ((((192 : K) * (v₃ : K) * c₁)) / ((5 : K)))]⟩,
       ⟨2, 0, [(((-(4 : K))) / ((5 : K) * c₂)), (((-(32 : K) * (v₃ : K) * c₁ + (140 : K) * c₁)) / ((5 : K) * c₂))]⟩,
       ⟨2, 1, [(((-(54 : K) * c₁)) / ((5 : K) * c₂ * c₂)), (((-(432 : K) * (v₃ : K) * c₁ * c₁)) / ((5 : K) * c₂ * c₂))]⟩,
       ⟨2, 0, [(((-(2 : K) * c₁)) / (c₂ * c₂)), (((-(16 : K) * (v₃ : K) * c₁ * c₁ + (54 : K) * c₁ * c₁)) / (c₂ * c₂))]⟩,
       ⟨2, 2, [((((3 : K) * c₁ * c₁)) / (c₂ * c₂))]⟩,
       ⟨2, 0, [((((96 : K) * c₁)) / ((5 : K) * c₂)), ((((1536 : K) * (v₃ : K) * c₁ * c₁)) / ((5 : K) * c₂))]⟩,
       ⟨2, 2, [((((12 : K) * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂)), ((((96 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂))]⟩,
       ⟨2, 2, [(((-(72 : K) * c₁ * c₁ * c₁)) / (c₂ * c₂)), (((-(576 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂))]⟩,
       ⟨2, 2, [(((-(144 : K) * c₁ * c₁)) / ((5 : K) * c₂)), (((-(1152 : K) * (v₃ : K) * c₁ * c₁ * c₁)) / ((5 : K) * c₂))]⟩,
       ⟨2, 1, [((((16 : K) * c₁ * c₁)) / ((3 : K) * c₂)), ((((128 : K) * (v₃ : K) * c₁ * c₁ * c₁ + (432 : K) * c₁ * c₁ * c₁)) / ((3 : K) * c₂))]⟩,
       ⟨2, 2, [((((288 : K) * c₁ * c₁ * c₁)) / ((5 : K) * c₂ * c₂ * c₂)), ((((4608 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁)) / ((5 : K) * c₂ * c₂ * c₂))]⟩,
       ⟨2, 0, [(-(24 : K) * c₁), (-(192 : K) * (v₃ : K) * c₁ * c₁)]⟩,
       ⟨2, 0, [((((4 : K) * c₁)) / (c₂)), ((((32 : K) * (v₃ : K) * c₁ * c₁)) / (c₂))]⟩,
       ⟨2, -1, [(((-(5 : K) * c₂ * c₂)) / ((54 : K) * c₁)), ((((40 : K) * (v₃ : K) * c₂ * c₂ - (135 : K) * c₂ * c₂)) / ((54 : K)))]⟩,
       ⟨2, 2, [(((-(3 : K) * c₁)) / ((2 : K))), ((12 : K) * (v₃ : K) * c₁ * c₁)]⟩,
       ⟨2, 0, [(1 : K), (-(35 : K) * c₁)]⟩,
       ⟨2, 0, [(1 : K), ((27 : K) * c₁)]⟩,
       ⟨2, 0, [(1 : K), (-(27 : K) * c₁)]⟩,
       ⟨2, 0, [c₁, (-(70 : K) * (v₃ : K) * c₁ * c₁ + (35 : K) * c₁ * c₁)]⟩,
       ⟨2, 0, [c₂, (-(70 : K) * (v₃ : K) * c₁ * c₂ + (35 : K) * c₁ * c₂)]⟩,
       ⟨2, 0, [(1 : K), (-(35 : K) * (v₃ : K) * c₁)]⟩,
       ⟨2, 0, [c₁, ((54 : K) * (v₃ : K) * c₁ * c₁ - (27 : K) * c₁ * c₁)]⟩,
       ⟨2, 0, [c₂, ((54 : K) * (v₃ : K) * c₁ * c₂ - (27 : K) * c₁ * c₂)]⟩,
       ⟨1, 0, [(1 : K)]⟩,
       ⟨1, 0, [c₁]⟩,
       ⟨2, 0, [c₂, (-(54 : K) * (v₃ : K) * c₁ * c₂ + (27 : K) * c₁ * c₂)]⟩,
       ⟨2, 0, [(1 : K), (-(27 : K) * (v₃ : K) * c₁)]⟩,
       ⟨2, 0, [(((-(4 : K) * c₁)) / ((5 : K) * c₂)), ((((248 : K) * (v₃ : K) * c₁ * c₁)) / ((5 : K) * c₂))]⟩,
       ⟨2, 0, [(4 : K), (-(80 : K) * (v₃ : K) * c₁)]⟩,
       ⟨2, 0, [(((-(16 : K) * c₁)) / (c₂)), ((((192 : K) * (v₃ : K) * c₁ * c₁)) / (c₂))]⟩,
       ⟨2, 1, [(((-(54 : K) * c₁ * c₁)) / ((5 : K) * c₂ * c₂)), (((-(3348 : K) * (v₃ : K) * c₁ * c₁ * c₁ + (1458 : K) * c₁ * c₁ * c₁)) / ((5 : K) * c₂ * c₂))]⟩,
       ⟨2, 1, [(((-(54 : K) * c₁)) / ((5 : K) * c₂)), (((-(3348 : K) * (v₃ : K) * c₁ * c₁ + (1458 : K) * c₁ * c₁)) / ((5 : K) * c₂))]⟩,
       ⟨2, 2, [((((3 : K) * c₁ * c₁)) / (c₂ * c₂)), (((-(81 : K) * (v₃ : K) * c₁ * c₁ * c₁)) / (c₂ * c₂))]⟩,
       ⟨2, 2, [(((-(6 : K) * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂)), ((((276 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂))]⟩,
       ⟨2, 2, [((((3 : K) * c₁ * c₁)) / (c₂ * c₂))]⟩,
       ⟨2, 3, [(((-(486 : K) * c₁ * c₁ * c₁ * c₁)) / ((5 : K) * c₂ * c₂ * c₂ * c₂)), (((-(15228 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (13122 : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / ((5 : K) * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨2, 3, [(((-(648 : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / ((5 : K) * c₂ * c₂ * c₂ * c₂ * c₂)), (((-(27864 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (17496 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / ((5 : K) * c₂ * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨2, 3, [(((-(14904 : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / ((25 : K) * c₂ * c₂ * c₂ * c₂ * c₂)), (((-(238464 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (402408 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / ((25 : K) * c₂ * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 3, [(((-(1944 : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / ((5 : K) * c₂ * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨2, 3, [(((-(648 : K) * c₁ * c₁ * c₁ * c₁)) / ((5 : K) * c₂ * c₂ * c₂ * c₂)), (((-(27864 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (17496 : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / ((5 : K) * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨2, 3, [(((-(648 : K) * c₁ * c₁ * c₁ * c₁)) / ((5 : K) * c₂ * c₂ * c₂ * c₂)), (((-(27864 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (17496 : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / ((5 : K) * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨2, 0, [(((-(23 : K))) / ((5 : K))), ((((621 : K) * (v₃ : K) * c₁)) / ((5 : K)))]⟩,
       ⟨1, 0, [(-(3 : K))]⟩,
       ⟨2, 0, [(((-c₂)) / (c₁))]⟩,
       ⟨1, 0, [(((-(5 : K))) / ((23 : K)))]⟩,
       ⟨1, 0, [(((-(1 : K))) / ((3 : K)))]⟩,
       ⟨2, 0, [(((-c₁)) / (c₂))]⟩,
       ⟨⟨1, 0, [(((-(24 : K))) / ((23 : K)))]⟩, ⟨1, 0, [((8 : K) * c₁)]⟩, ⟨1, 0, [(((4 : K)) / ((23 : K) * c₂))]⟩, ⟨1, 0, [(((-(4 : K) * c₁)) / ((3 : K) * c₂))]⟩⟩,
       ⟨⟨2, 0, [(((-(23 : K))) / ((5 : K))), ((((621 : K) * (v₃ : K) * c₁)) / ((5 : K)))]⟩, ⟨2, -1, [(((-(23 : K) * c₂)) / ((54 : K))), ((((805 : K) * (v₃ : K) * c₁ * c₂ - (621 : K) * c₁ * c₂)) / ((54 : K)))]⟩, ⟨2, 1, [(((-(54 : K) * c₁)) / ((5 : K) * c₂ * c₂)), (((-(432 : K) * (v₃ : K) * c₁ * c₁)) / ((5 : K) * c₂ * c₂))]⟩, ⟨2, 0, [(((-c₁)) / (c₂))]⟩⟩,
       ⟨⟨1, 0, [(-(3 : K))]⟩, ⟨1, 2, [((((9 : K) * c₁)) / ((2 : K)))]⟩, ⟨1, 0, [(((2 : K)) / (c₂))]⟩, ⟨1, 2, [(((-(3 : K) * c₁)) / (c₂))]⟩⟩⟩ := by
  dsimp (config := { zeta := true, beta := true, iota := true, proj := true }) only [B1StepStgCond]
  try generalize h__d2 : ((c₂ * (v₃ : K)) + s) = d__2 at *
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
private theorem c2a_pos_eq_L2_cond {K : Type u} [Field K] [CharZero K]
    (v₁ v₂ v₃ : ℤ) {c₁ c₂ s : K}
    (hc1 : c₁ ≠ 0) (hc2 : c₂ ≠ 0) (hs : s ≠ 0)
    (hv1 : v₁ = 2 * v₃ - 1)
    (hv2 : v₂ = 2 * v₃ - 1)
    (hv3p : 0 < v₃)
    (hv_nz1 : (v₃ : K) ≠ 0)
    (hs_nz1 : ((c₂ * (v₃ : K)) + s) ≠ 0) :
    B1StepStgCond ⟨.XE (.TL), .XR, .XE (.TL), .XL, .XL, .XE (.TR), .XL, .XL, .XR, .XL, .XR, .XL, .XE (.TE 1), .XL, .XE (.TR), .XE (.TE 1)⟩ (2 * v₃ - 1) (2 * v₃ - 1) (v₃) c₁ c₂
      ⟨(-v₁ + v₂ - v₃), (2 * v₁ - v₃ + 2), (-2 * v₁ - 1), (v₁ - v₂)⟩ ⟨(-v₃), (2 * v₁ - v₃ + 2), (-v₁ - v₂ - 1), (v₁ - v₂)⟩ ⟨(-v₃), 0, 1, v₃⟩
      ⟨⟨2, 0, [(-(5 : K)), ((40 : K) * (v₃ : K) * c₁)]⟩, ⟨2, -1, [(((-(5 : K) * c₂)) / ((8 : K))), ((5 : K) * (v₃ : K) * c₁ * c₂ - (5 : K) * c₁ * c₂)]⟩, ⟨2, 1, [(((-(8 : K) * c₁)) / (c₂ * c₂))]⟩, ⟨2, 0, [(((-c₁)) / (c₂))]⟩⟩
      ⟨⟨2, 0, [(((-(23 : K))) / ((5 : K))), ((((621 : K) * (v₃ : K) * c₁)) / ((5 : K)))]⟩, ⟨2, -1, [(((-(23 : K) * c₂)) / ((54 : K))), ((((805 : K) * (v₃ : K) * c₁ * c₂ - (621 : K) * c₁ * c₂)) / ((54 : K)))]⟩, ⟨2, 1, [(((-(54 : K) * c₁)) / ((5 : K) * c₂ * c₂)), (((-(432 : K) * (v₃ : K) * c₁ * c₁)) / ((5 : K) * c₂ * c₂))]⟩, ⟨2, 0, [(((-c₁)) / (c₂))]⟩⟩
      ⟨⟨2, 0, [(-(1 : K))]⟩, ⟨2, 1, [(((-(3 : K) * c₁)) / (s))]⟩, ⟨4, 0, [((s) / (c₂))]⟩, ⟨4, 1, [((((3 : K) * c₁)) / (c₂))]⟩⟩
      ⟨(v₁ - v₃ + 1), (2 * v₁ - v₃ + 2), (-v₂), (v₁ - v₂)⟩ ⟨(-2 * v₁ + v₂ - v₃ - 1), (v₁ - v₃ + 1), (-2 * v₁ - 1), (v₁ - v₂)⟩ ⟨(-v₃), 0, 1, v₃⟩
      ⟨⟨2, 0, [((((5 : K) * c₁)) / (c₂)), (((-(40 : K) * (v₃ : K) * c₁ * c₁)) / (c₂))]⟩,
       ⟨2, 0, [((((23 : K) * c₁)) / ((5 : K) * c₂)), (((-(621 : K) * (v₃ : K) * c₁ * c₁)) / ((5 : K) * c₂))]⟩,
       ⟨2, 1, [(((-(3 : K) * c₁)) / (c₂))]⟩,
       ⟨2, 0, [(23 : K), (-(805 : K) * (v₃ : K) * c₁)]⟩,
       ⟨2, 1, [((((8 : K) * c₁)) / (c₂ * c₂)), (((-(162 : K) * c₁ * c₁)) / (s * c₂ * c₂))]⟩,
       ⟨2, 2, [((((162 : K) * c₁ * c₁)) / (c₂ * c₂ * c₂))]⟩,
       ⟨2, 0, [(((-c₁ * s)) / (c₂ * c₂)), ((((81 : K) * c₁ * c₁)) / ((4 : K) * c₂ * c₂))]⟩,
       ⟨2, 1, [(((-(3 : K) * c₁ * c₁)) / (c₂ * c₂))]⟩,
       ⟨2, 0, [((((23 : K) * c₁)) / (c₂)), (((-(805 : K) * (v₃ : K) * c₁ * c₁)) / (c₂))]⟩,
       ⟨2, 1, [(((-(3 : K) * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂))]⟩,
       ⟨2, 0, [(((-(69 : K) * c₁ * c₁)) / ((8 : K) * c₂)), ((((2415 : K) * (v₃ : K) * c₁ * c₁ * c₁ - (552 : K) * c₁ * c₁ * c₁)) / ((8 : K) * c₂))]⟩,
       ⟨2, 1, [((((69 : K) * c₁ * c₁)) / (c₂ * s)), (((-(2415 : K) * (v₃ : K) * c₁ * c₁ * c₁)) / (c₂ * s))]⟩,
       ⟨2, -1, [((((23 : K) * c₁)) / ((54 : K))), (((-(3220 : K) * (v₃ : K) * c₁ * c₁ * s + (2484 : K) * c₁ * c₁ * s + (1863 : K) * c₁ * c₁)) / ((216 : K) * s))]⟩,
       ⟨2, 1, [(((-(69 : K) * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂)), ((((2415 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂))]⟩,
       ⟨2, -1, [((((23 : K) * c₂)) / ((8 : K))), (((-(805 : K) * (v₃ : K) * c₁ * c₂ + (184 : K) * c₁ * c₂)) / ((8 : K)))]⟩,
       ⟨2, 0, [((c₁) / (c₂))]⟩,
       ⟨2, -2, [(((c₂ * c₂ * c₂)) / ((162 : K) * c₁ * c₁)), ((((4 : K) * c₂ * c₂ * c₂ * s + (3 : K) * c₂ * c₂ * c₂)) / ((24 : K) * c₁ * s))]⟩,
       ⟨2, 1, [((((3 : K) * c₁)) / (s))]⟩,
       ⟨2, 0, [(1 : K), ((((32 : K) * c₁ * s - (81 : K) * c₁)) / ((4 : K) * s))]⟩,
       ⟨2, 0, [(1 : K), ((((108 : K) * c₁ * s + (81 : K) * c₁)) / ((4 : K) * s))]⟩,
       ⟨2, 0, [(1 : K), (((-(81 : K) * c₁)) / ((4 : K) * s))]⟩,
       ⟨2, 0, [c₁, ((((64 : K) * (v₃ : K) * c₁ * c₁ * s - (162 : K) * (v₃ : K) * c₁ * c₁ - (32 : K) * c₁ * c₁ * s + (81 : K) * c₁ * c₁)) / ((4 : K) * s))]⟩,
       ⟨2, 0, [c₂, ((((64 : K) * (v₃ : K) * c₁ * c₂ * s - (162 : K) * (v₃ : K) * c₁ * c₂ - (32 : K) * c₁ * c₂ * s + (81 : K) * c₁ * c₂)) / ((4 : K) * s))]⟩,
       ⟨1, 0, [(1 : K)]⟩,
       ⟨2, 0, [c₁, ((((216 : K) * (v₃ : K) * c₁ * c₁ * s + (162 : K) * (v₃ : K) * c₁ * c₁ - (108 : K) * c₁ * c₁ * s - (81 : K) * c₁ * c₁)) / ((4 : K) * s))]⟩,
       ⟨1, 0, [c₂]⟩,
       ⟨2, 0, [(1 : K), ((((108 : K) * (v₃ : K) * c₁ * s + (81 : K) * (v₃ : K) * c₁)) / ((4 : K) * s))]⟩,
       ⟨1, 0, [c₁]⟩,
       ⟨1, 0, [c₂]⟩,
       ⟨2, 0, [(1 : K), (((-(81 : K) * (v₃ : K) * c₁)) / ((4 : K) * s))]⟩,
       ⟨2, 1, [((((8 : K) * c₁ * c₁)) / (c₂ * c₂)), ((((128 : K) * (v₃ : K) * c₁ * c₁ * c₁ * s - (324 : K) * (v₃ : K) * c₁ * c₁ * c₁ - (64 : K) * c₁ * c₁ * c₁ * s)) / (s * c₂ * c₂))]⟩,
       ⟨2, 1, [((((8 : K) * c₁)) / (c₂)), ((((128 : K) * (v₃ : K) * c₁ * c₁ * s - (324 : K) * (v₃ : K) * c₁ * c₁ - (64 : K) * c₁ * c₁ * s)) / (c₂ * s))]⟩,
       ⟨2, 1, [(((-(8 : K) * c₁ * c₁)) / (c₂ * c₂)), (((-(128 : K) * (v₃ : K) * c₁ * c₁ * c₁ * s + (324 : K) * (v₃ : K) * c₁ * c₁ * c₁ + (64 : K) * c₁ * c₁ * c₁ * s)) / (s * c₂ * c₂))]⟩,
       ⟨2, 2, [((((162 : K) * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂)), ((((17496 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s + (13122 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ - (8748 : K) * c₁ * c₁ * c₁ * c₁ * s - (6561 : K) * c₁ * c₁ * c₁ * c₁)) / ((2 : K) * s * c₂ * c₂ * c₂))]⟩,
       ⟨1, 2, [((((162 : K) * c₁ * c₁)) / (c₂ * c₂))]⟩,
       ⟨2, 1, [(((-(3 : K) * c₁ * c₁)) / (c₂ * c₂)), ((((243 : K) * (v₃ : K) * c₁ * c₁ * c₁)) / ((4 : K) * s * c₂ * c₂))]⟩,
       ⟨1, 1, [((((3 : K) * c₁ * c₁ * c₁ * s)) / (c₂ * c₂ * c₂))]⟩,
       ⟨2, 1, [(((-(3 : K) * c₁ * c₁)) / (c₂ * c₂))]⟩,
       ⟨2, 3, [(((-(486 : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂ * c₂ * c₂)), (((-(52488 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s - (39366 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (26244 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s + (19683 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / ((2 : K) * s * c₂ * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 3, [(((-(486 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 5, [((((78732 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / (s * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 3, [(((-(486 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨2, 2, [(((-(24 : K) * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂ * c₂)), (((-(1032 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ * s + (486 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ + (192 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ * s - (486 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s)) / (s * c₂ * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 3, [(((-(486 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ - (486 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s)) / (s * c₂ * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 2, [((((162 : K) * (v₃ : K) * c₁ * c₁)) / (c₂ * s))]⟩,
       ⟨1, 0, [(-(1 : K))]⟩,
       ⟨1, 0, [(((-(v₃ : K) * c₂ * c₂ - c₂ * s)) / (c₁ * s))]⟩,
       ⟨1, -2, [(((c₂ * s)) / ((162 : K) * (v₃ : K) * c₁ * c₁))]⟩,
       ⟨1, 0, [(-(1 : K))]⟩,
       ⟨1, 0, [(((-c₁ * s)) / (c₂ * ((c₂ * (v₃ : K)) + s)))]⟩,
       ⟨⟨1, -2, [((((23 : K) * c₂ * s)) / ((162 : K) * (v₃ : K) * c₁ * c₁))]⟩, ⟨1, -1, [(((-(23 : K) * c₂)) / ((8 : K)))]⟩, ⟨1, -1, [((((4 : K) * s)) / ((81 : K) * c₁ * c₂ * (v₃ : K)))]⟩, ⟨1, 0, [(((-c₁)) / (c₂))]⟩⟩,
       ⟨⟨1, 2, [((((162 : K) * (v₃ : K) * c₁ * c₁)) / (c₂ * s))]⟩, ⟨1, 0, [(((-(v₃ : K) * c₁ * c₂)) / (((c₂ * (v₃ : K)) + s)))]⟩, ⟨1, 2, [((((162 : K) * c₁ * c₁)) / (c₂ * c₂ * c₂))]⟩, ⟨1, 0, [(((-c₁ * s)) / (c₂ * ((c₂ * (v₃ : K)) + s)))]⟩⟩,
       ⟨⟨1, 0, [(-(1 : K))]⟩, ⟨1, 1, [(((-(3 : K) * c₁)) / (s))]⟩, ⟨1, 0, [((((v₃ : K) * c₂ + s)) / (c₂))]⟩, ⟨1, 1, [((((3 : K) * (v₃ : K) * c₁ * c₂ + (3 : K) * c₁ * s)) / (c₂ * s))]⟩⟩⟩ := by
  dsimp (config := { zeta := true, beta := true, iota := true, proj := true }) only [B1StepStgCond]
  try generalize h__d2 : ((c₂ * (v₃ : K)) + s) = d__2 at *
  refine ⟨⟨by omega, by omega, by omega, by omega, by omega, by omega,
      by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
      by omega, by omega, by omega, by omega⟩,
     ⟨by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero ((by norm_num : (8 : K) ≠ 0)) hc1) (mul_ne_zero (hc2) hc2))⟩, by b1_jp,
      (by b1_om), by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-1 : K) ≠ 0)) hc1) hs) (mul_ne_zero (hc2) hc2))⟩, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero ((by norm_num : (23 : K) ≠ 0)) hc1) ((by norm_num : (54 : K) ≠ 0)))⟩, by b1_jp,
      (by b1_om), by b1_jp⟩,
     ⟨⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-69 : K) ≠ 0)) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-69 : K) ≠ 0)) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-69 : K) ≠ 0)) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero ((by norm_num : (23 : K) ≠ 0)) hc1) (hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero ((by norm_num : (23 : K) ≠ 0)) hc1) (hc2)), by b1_om, by b1_om, by b1_eq⟩,
      by b1_jp,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-3 : K) ≠ 0)) hc1) hc1) (mul_ne_zero (hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩⟩,
     ⟨by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev⟩,
     ⟨by b1_jp, (by b1_om), by b1_jp, by b1_jp,
      by b1_jp, (by b1_om), by b1_jp,
      by b1_jp, by b1_jp, (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_zto, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (78732 : K) ≠ 0)) hv_nz1) hc1) hc1) hc1) hc1) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hs) hc2) hc2) hc2) hc2) hc2) hc2) hc2))⟩, by b1_jp,
      (by b1_om), by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-24 : K) ≠ 0)) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2) hc2))⟩, by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_zto, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-486 : K) ≠ 0)) hc1) hc1) hc1) hc1) hc1) hs_nz1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hs) hc2) hc2) hc2) hc2) hc2))⟩, by b1_jp⟩,
     ⟨⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (486 : K) ≠ 0)) hc1) hc1) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (486 : K) ≠ 0)) hc1) hc1) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (486 : K) ≠ 0)) hc1) hc1) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (162 : K) ≠ 0)) hv_nz1) hc1) hc1) (mul_ne_zero (hc2) hs)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (by norm_num : (-1 : K) ≠ 0), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-1 : K) ≠ 0)) hc2) hs_nz1) (mul_ne_zero (hc1) hs)), by b1_om, by b1_om, by b1_eq⟩,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp⟩⟩

set_option linter.unusedVariables false in
set_option maxHeartbeats 2400000 in
private theorem c2a_pos_eq_L3_cond {K : Type u} [Field K] [CharZero K]
    (v₁ v₂ v₃ : ℤ) {c₁ c₂ s : K}
    (hc1 : c₁ ≠ 0) (hc2 : c₂ ≠ 0) (hs : s ≠ 0)
    (hv1 : v₁ = 2 * v₃ - 1)
    (hv2 : v₂ = 2 * v₃ - 1)
    (hv3p : 0 < v₃)
    (hv_nz1 : (v₃ : K) ≠ 0)
    (hs_nz1 : ((c₂ * (v₃ : K)) + s) ≠ 0) :
    B1StepStgCond ⟨.XE (.TL), .XR, .XE (.TL), .XL, .XL, .XE (.TR), .XL, .XE (.TE 0), .XR, .XL, .XE (.TR), .XL, .XL, .XE (.TL), .XL, .XE (.TR)⟩ (2 * v₃ - 1) (2 * v₃ - 1) (v₃) c₁ c₂
      ⟨(-3 * v₁ + 2 * v₂ - 1), (-3 * v₁ + 2 * v₂ + v₃ - 1), (-3 * v₁ + v₂ + v₃ - 1), (-3 * v₁ + v₂ + 2 * v₃ - 2)⟩ ⟨(-v₃), (-3 * v₁ + 2 * v₂ + v₃ - 1), (-v₂), (-3 * v₁ + v₂ + 2 * v₃ - 2)⟩ ⟨(-v₃), 0, 1, v₃⟩
      ⟨⟨1, 1, [(1 : K)]⟩, ⟨1, 2, [((2 : K) * c₁)]⟩, ⟨1, 1, [(((-(1 : K))) / (c₂))]⟩, ⟨1, 2, [(((-(2 : K) * c₁)) / (c₂))]⟩⟩
      ⟨⟨1, 0, [(-(3 : K))]⟩, ⟨1, 2, [((((9 : K) * c₁)) / ((2 : K)))]⟩, ⟨1, 0, [(((2 : K)) / (c₂))]⟩, ⟨1, 2, [(((-(3 : K) * c₁)) / (c₂))]⟩⟩
      ⟨⟨1, 0, [(-(1 : K))]⟩, ⟨1, 1, [(((-(3 : K) * c₁)) / (s))]⟩, ⟨1, 0, [((((v₃ : K) * c₂ + s)) / (c₂))]⟩, ⟨1, 1, [((((3 : K) * (v₃ : K) * c₁ * c₂ + (3 : K) * c₁ * s)) / (c₂ * s))]⟩⟩
      ⟨(-v₃), (v₁ - v₂ - v₃), (-v₂), (v₁ - 2 * v₂ - 1)⟩ ⟨(-3 * v₁ + 2 * v₂ - 1), (v₁ - v₃ + 1), (-3 * v₁ + v₂ + v₃ - 1), (v₁ - v₂)⟩ ⟨(-4 * v₁ + 3 * v₂ + v₃ - 1), (-4 * v₁ + 3 * v₂ + 2 * v₃ - 1), (-4 * v₁ + 2 * v₂ + 2 * v₃ - 1), (-4 * v₁ + 2 * v₂ + 3 * v₃ - 2)⟩
      ⟨⟨1, 3, [(((-(2 : K) * c₁)) / (c₂))]⟩,
       ⟨1, 2, [((((9 : K) * c₁)) / (c₂))]⟩,
       ⟨1, 1, [(((-(3 : K) * (v₃ : K) * c₁ * c₂ - (3 : K) * c₁ * s)) / (c₂ * s))]⟩,
       ⟨1, 1, [(-(3 : K))]⟩,
       ⟨1, 1, [(((1 : K)) / (c₂))]⟩,
       ⟨1, 2, [((((6 : K) * (v₃ : K) * c₁ * c₂ + (6 : K) * c₁ * s)) / (s * c₂ * c₂))]⟩,
       ⟨1, 2, [(((-(2 : K) * (v₃ : K) * c₁ * c₂ - (2 : K) * c₁ * s)) / (c₂ * c₂))]⟩,
       ⟨1, 3, [(((-(9 : K) * (v₃ : K) * c₁ * c₁ * c₂ - (9 : K) * c₁ * c₁ * s)) / (s * c₂ * c₂))]⟩,
       ⟨1, 3, [(((-(6 : K) * c₁)) / (c₂))]⟩,
       ⟨1, 5, [(((-(18 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₂ - (18 : K) * c₁ * c₁ * c₁ * s)) / (s * c₂ * c₂ * c₂))]⟩,
       ⟨1, 5, [((((54 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₂ + (54 : K) * c₁ * c₁ * c₁ * s)) / (s * c₂ * c₂))]⟩,
       ⟨1, 4, [(((-(27 : K) * c₁ * c₁)) / (c₂ * s))]⟩,
       ⟨1, 4, [(((-(9 : K) * c₁ * c₁)) / (c₂))]⟩,
       ⟨1, 6, [((((54 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₂ + (54 : K) * c₁ * c₁ * c₁ * s)) / (s * c₂ * c₂ * c₂))]⟩,
       ⟨1, 2, [(-(6 : K) * c₁)]⟩,
       ⟨1, 2, [((((2 : K) * c₁)) / (c₂))]⟩,
       ⟨1, -2, [(((c₂ * c₂ * s)) / ((6 : K) * c₁ * ((c₂ * (v₃ : K)) + s)))]⟩,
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
       ⟨1, 1, [((c₁) / (c₂))]⟩,
       ⟨1, 1, [(-(2 : K))]⟩,
       ⟨1, 3, [((((4 : K) * c₁)) / (c₂))]⟩,
       ⟨1, 2, [((((6 : K) * (v₃ : K) * c₁ * c₁ * c₂ + (6 : K) * c₁ * c₁ * s)) / (s * c₂ * c₂))]⟩,
       ⟨1, 2, [((((6 : K) * (v₃ : K) * c₁ * c₂ + (6 : K) * c₁ * s)) / (c₂ * s))]⟩,
       ⟨1, 3, [(((-(9 : K) * (v₃ : K) * c₁ * c₁ * c₂ - (9 : K) * c₁ * c₁ * s)) / (s * c₂ * c₂))]⟩,
       ⟨1, 5, [((((18 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₂ * c₂ + (36 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₂ * s + (18 : K) * c₁ * c₁ * c₁ * s * s)) / (s * c₂ * c₂ * c₂))]⟩,
       ⟨1, 3, [(((-(9 : K) * (v₃ : K) * c₁ * c₁ * c₂ - (9 : K) * c₁ * c₁ * s)) / (s * c₂ * c₂))]⟩,
       ⟨1, 5, [(((-(54 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₂ * c₂ - (108 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₂ * s - (54 : K) * c₁ * c₁ * c₁ * c₁ * s * s)) / (s * s * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 7, [(((-(108 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ * c₂ - (216 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ * s - (108 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s)) / (s * s * c₂ * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 8, [((((216 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ * c₂ + (432 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ * s + (216 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s)) / (s * s * c₂ * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 7, [(((-(108 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ * c₂ - (216 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ * s - (108 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s)) / (s * s * c₂ * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 7, [(((-(108 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₂ * c₂ - (216 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₂ * s - (108 : K) * c₁ * c₁ * c₁ * c₁ * s * s)) / (s * s * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 6, [(((-(36 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₂ - (36 : K) * c₁ * c₁ * c₁ * s)) / (s * c₂ * c₂ * c₂))]⟩,
       ⟨1, 1, [(2 : K)]⟩,
       ⟨1, 0, [(-(1 : K))]⟩,
       ⟨1, -1, [(((-c₂ * c₂ * s)) / ((3 : K) * c₁ * c₁ * ((c₂ * (v₃ : K)) + s)))]⟩,
       ⟨1, -1, [(((1 : K)) / ((2 : K)))]⟩,
       ⟨1, 0, [(-(1 : K))]⟩,
       ⟨1, 1, [(((-(3 : K) * (v₃ : K) * c₁ * c₁ * c₂ - (3 : K) * c₁ * c₁ * s)) / (s * c₂ * c₂))]⟩,
       ⟨⟨1, 0, [(((-(3 : K))) / ((2 : K)))]⟩, ⟨1, 2, [((6 : K) * c₁)]⟩, ⟨1, 0, [(((1 : K)) / ((2 : K) * c₂))]⟩, ⟨1, 2, [(((-(2 : K) * c₁)) / (c₂))]⟩⟩,
       ⟨⟨1, 1, [(2 : K)]⟩, ⟨1, 0, [(-c₁)]⟩, ⟨1, 2, [((((6 : K) * (v₃ : K) * c₁ * c₂ + (6 : K) * c₁ * s)) / (s * c₂ * c₂))]⟩, ⟨1, 1, [(((-(3 : K) * (v₃ : K) * c₁ * c₁ * c₂ - (3 : K) * c₁ * c₁ * s)) / (s * c₂ * c₂))]⟩⟩,
       ⟨⟨1, 0, [(-(1 : K))]⟩, ⟨1, 1, [(((-(9 : K) * c₁)) / ((2 : K) * s))]⟩, ⟨1, 1, [((((2 : K) * s)) / ((3 : K) * c₁))]⟩, ⟨1, 2, [(3 : K)]⟩⟩⟩ := by
  dsimp (config := { zeta := true, beta := true, iota := true, proj := true }) only [B1StepStgCond]
  try generalize h__d2 : ((c₂ * (v₃ : K)) + s) = d__2 at *
  refine ⟨⟨by omega, by omega, by omega, by omega, by omega, by omega,
      by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
      by omega, by omega, by omega, by omega⟩,
     ⟨by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero ((by norm_num : (1 : K) ≠ 0)) (hc2))⟩, by b1_jp,
      (by b1_om), by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-2 : K) ≠ 0)) hc1) hs_nz1) (mul_ne_zero (hc2) hc2))⟩, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-9 : K) ≠ 0)) hc1) hc1) (hc2))⟩, by b1_jp,
      (by b1_om), by b1_jp⟩,
     ⟨⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (54 : K) ≠ 0)) hc1) hc1) hc1) hs_nz1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (hs) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (54 : K) ≠ 0)) hc1) hc1) hc1) hs_nz1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (hs) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (54 : K) ≠ 0)) hc1) hc1) hc1) hs_nz1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (hs) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero ((by norm_num : (-6 : K) ≠ 0)) hc1) (hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero ((by norm_num : (-6 : K) ≠ 0)) hc1) (hc2)), by b1_om, by b1_om, by b1_eq⟩,
      by b1_jp,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-9 : K) ≠ 0)) hc1) hc1) hs_nz1) (mul_ne_zero (mul_ne_zero (hs) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩⟩,
     ⟨by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev⟩,
     ⟨by b1_jp, ⟨by b1_om, by b1_om, by b1_om, by b1_zto, by b1_nz_goal (by norm_num : (-2 : K) ≠ 0)⟩, by b1_jp, by b1_jp,
      by b1_jp, (by b1_om), by b1_jp,
      by b1_jp, by b1_jp, (by b1_om), by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-54 : K) ≠ 0)) hc1) hc1) hc1) hc1) hs_nz1) hs_nz1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hs) hs) hc2) hc2) hc2) hc2))⟩, by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-108 : K) ≠ 0)) hc1) hc1) hc1) hc1) hc1) hs_nz1) hs_nz1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hs) hs) hc2) hc2) hc2) hc2) hc2))⟩, by b1_jp,
      (by b1_om), by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-36 : K) ≠ 0)) hc1) hc1) hc1) hs_nz1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (hs) hc2) hc2) hc2))⟩, by b1_jp⟩,
     ⟨⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (108 : K) ≠ 0)) hc1) hc1) hc1) hc1) hc1) hs_nz1) hs_nz1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hs) hs) hc2) hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (108 : K) ≠ 0)) hc1) hc1) hc1) hc1) hc1) hs_nz1) hs_nz1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hs) hs) hc2) hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (108 : K) ≠ 0)) hc1) hc1) hc1) hc1) hc1) hs_nz1) hs_nz1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hs) hs) hc2) hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (by norm_num : (2 : K) ≠ 0), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (by norm_num : (-1 : K) ≠ 0), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-1 : K) ≠ 0)) hs) hc2) hc2) (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (3 : K) ≠ 0)) hc1) hc1) hs_nz1)), by b1_om, by b1_om, by b1_eq⟩,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp⟩⟩

set_option linter.unusedVariables false in
set_option maxHeartbeats 2400000 in
private theorem c2a_pos_eq_R0_cond {K : Type u} [Field K] [CharZero K]
    (v₁ v₂ v₃ : ℤ) {c₁ c₂ s : K}
    (hc1 : c₁ ≠ 0) (hc2 : c₂ ≠ 0) (hs : s ≠ 0)
    (hv1 : v₁ = 2 * v₃ - 1)
    (hv2 : v₂ = 2 * v₃ - 1)
    (hv3p : 0 < v₃)
    (hv_nz1 : (v₃ : K) ≠ 0)
    (hs_nz1 : ((c₂ * (v₃ : K)) + s) ≠ 0) :
    B1StepStgCond ⟨.XE (.TL), .XR, .XE (.TL), .XL, .XL, .XE (.TR), .XL, .XE (.TE 0), .XE (.TL), .XL, .XR, .XL, .XL, .XL, .XL, .XE (.TE 0)⟩ (2 * v₃ - 1) (2 * v₃ - 1) (v₃) c₁ c₂
      ⟨(-v₃), 0, (-v₁), (-v₁ + v₃ - 1)⟩ ⟨(-v₃), 0, (-v₁), (-v₁ + v₃ - 1)⟩ ⟨(-v₃), 0, 1, v₃⟩
      ⟨⟨2, 0, [(-(2 : K))]⟩, ⟨2, 1, [(-(4 : K) * c₁)]⟩, ⟨4, 0, [(((1 : K)) / (c₂))]⟩, ⟨4, 1, [((((2 : K) * c₁)) / (c₂))]⟩⟩
      ⟨⟨2, 0, [(-(2 : K))]⟩, ⟨2, 1, [(-(6 : K) * c₁)]⟩, ⟨4, 0, [(((1 : K)) / (c₂))]⟩, ⟨4, 1, [((((3 : K) * c₁)) / (c₂))]⟩⟩
      ⟨⟨2, 0, [(-(1 : K))]⟩, ⟨2, 1, [(((-(3 : K) * c₁)) / (s))]⟩, ⟨4, 0, [((s) / (c₂))]⟩, ⟨4, 1, [((((3 : K) * c₁)) / (c₂))]⟩⟩
      ⟨(v₁ - v₂ - v₃), 0, (-v₂), (-v₁ + v₃ - 1)⟩ ⟨(-v₁ + v₂ - v₃), (v₂ - v₃ + 1), (-v₁), 0⟩ ⟨(-v₃), 0, (-v₁ + v₃), (-v₁ + 2 * v₃ - 1)⟩
      ⟨⟨1, 1, [(((-(4 : K) * c₁)) / (c₂))]⟩,
       ⟨1, 1, [(((-(6 : K) * c₁)) / (c₂))]⟩,
       ⟨1, 1, [(((-(3 : K) * c₁)) / (c₂))]⟩,
       ⟨1, 0, [(4 : K)]⟩,
       ⟨1, 0, [(((-(1 : K))) / (c₂))]⟩,
       ⟨1, 1, [(((-(6 : K) * c₁)) / (c₂ * c₂))]⟩,
       ⟨1, 1, [((((2 : K) * c₁ * s)) / (c₂ * c₂))]⟩,
       ⟨1, 2, [((((9 : K) * c₁ * c₁)) / (c₂ * c₂))]⟩,
       ⟨1, 1, [(((-(8 : K) * c₁)) / (c₂))]⟩,
       ⟨1, 3, [(((-(18 : K) * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂))]⟩,
       ⟨1, 3, [((((72 : K) * c₁ * c₁ * c₁)) / (c₂ * c₂))]⟩,
       ⟨1, 2, [(((-(36 : K) * c₁ * c₁)) / (c₂ * s))]⟩,
       ⟨1, 2, [(((-(12 : K) * c₁ * c₁)) / (c₂))]⟩,
       ⟨1, 3, [(((-(72 : K) * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂))]⟩,
       ⟨1, 1, [((8 : K) * c₁)]⟩,
       ⟨1, 1, [(((-(2 : K) * c₁)) / (c₂))]⟩,
       ⟨1, -1, [(((-c₂ * c₂)) / ((6 : K) * c₁))]⟩,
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
       ⟨1, 0, [(((-c₁)) / (c₂))]⟩,
       ⟨1, 0, [(3 : K)]⟩,
       ⟨1, 1, [((((6 : K) * c₁)) / (c₂))]⟩,
       ⟨1, 1, [(((-(6 : K) * c₁ * c₁)) / (c₂ * c₂))]⟩,
       ⟨1, 0, [(1 : K)]⟩,
       ⟨1, 2, [((((9 : K) * c₁ * c₁)) / (c₂ * c₂))]⟩,
       ⟨1, 3, [((((18 : K) * c₁ * c₁ * c₁ * s)) / (c₂ * c₂ * c₂))]⟩,
       ⟨1, 2, [((((9 : K) * c₁ * c₁)) / (c₂ * c₂))]⟩,
       ⟨1, 3, [(((-(54 : K) * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 4, [((((108 : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 4, [((((324 : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 4, [((((108 : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 3, [(((-(18 : K) * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂))]⟩,
       ⟨1, 3, [((((36 : K) * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂))]⟩,
       ⟨1, 0, [(-(3 : K))]⟩,
       ⟨1, 0, [(-(1 : K))]⟩,
       ⟨1, -1, [(((-c₂ * c₂)) / ((3 : K) * c₁ * c₁))]⟩,
       ⟨1, 0, [(((-(1 : K))) / ((3 : K)))]⟩,
       ⟨1, 0, [(-(1 : K))]⟩,
       ⟨1, 1, [(((-(3 : K) * c₁ * c₁)) / (c₂ * c₂))]⟩,
       ⟨⟨1, 0, [(((-(4 : K))) / ((3 : K)))]⟩, ⟨1, 1, [(-(8 : K) * c₁)]⟩, ⟨1, 0, [(((1 : K)) / ((3 : K) * c₂))]⟩, ⟨1, 1, [((((2 : K) * c₁)) / (c₂))]⟩⟩,
       ⟨⟨1, 0, [(-(3 : K))]⟩, ⟨1, 0, [(((-(3 : K) * c₁)) / ((2 : K)))]⟩, ⟨1, 1, [(((-(6 : K) * c₁)) / (c₂ * c₂))]⟩, ⟨1, 1, [(((-(3 : K) * c₁ * c₁)) / (c₂ * c₂))]⟩⟩,
       ⟨⟨1, 0, [(-(1 : K))]⟩, ⟨1, 1, [(((-(9 : K) * c₁)) / ((2 : K) * s))]⟩, ⟨1, 0, [(((-(2 : K) * s)) / ((3 : K) * c₁))]⟩, ⟨1, 1, [(-(3 : K))]⟩⟩⟩ := by
  dsimp (config := { zeta := true, beta := true, iota := true, proj := true }) only [B1StepStgCond]
  try generalize h__d2 : ((c₂ * (v₃ : K)) + s) = d__2 at *
  refine ⟨⟨by omega, by omega, by omega, by omega, by omega, by omega,
      by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
      by omega, by omega, by omega, by omega⟩,
     ⟨by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero ((by norm_num : (-1 : K) ≠ 0)) (hc2))⟩, by b1_jp,
      (by b1_om), by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (2 : K) ≠ 0)) hc1) hs) (mul_ne_zero (hc2) hc2))⟩, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-12 : K) ≠ 0)) hc1) hc1) (hc2))⟩, by b1_jp,
      (by b1_om), by b1_jp⟩,
     ⟨⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-72 : K) ≠ 0)) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-72 : K) ≠ 0)) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-72 : K) ≠ 0)) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero ((by norm_num : (-8 : K) ≠ 0)) hc1) (hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero ((by norm_num : (-8 : K) ≠ 0)) hc1) (hc2)), by b1_om, by b1_om, by b1_eq⟩,
      by b1_jp,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (9 : K) ≠ 0)) hc1) hc1) (mul_ne_zero (hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩⟩,
     ⟨by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev⟩,
     ⟨by b1_jp, ⟨by b1_om, by b1_om, by b1_om, by b1_zto, by b1_nz_goal (by norm_num : (3 : K) ≠ 0)⟩, by b1_jp, by b1_jp,
      by b1_jp, ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (by norm_num : (1 : K) ≠ 0)⟩, by b1_jp,
      by b1_jp, by b1_jp, (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_zto, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (36 : K) ≠ 0)) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2))⟩, by b1_jp⟩,
     ⟨⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-108 : K) ≠ 0)) hc1) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-108 : K) ≠ 0)) hc1) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-108 : K) ≠ 0)) hc1) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (by norm_num : (-3 : K) ≠ 0), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (by norm_num : (-1 : K) ≠ 0), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-1 : K) ≠ 0)) hc2) hc2) (mul_ne_zero (mul_ne_zero ((by norm_num : (3 : K) ≠ 0)) hc1) hc1)), by b1_om, by b1_om, by b1_eq⟩,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp⟩⟩

set_option linter.unusedVariables false in
set_option maxHeartbeats 2400000 in
private theorem c2a_pos_eq_R1_cond {K : Type u} [Field K] [CharZero K]
    (v₁ v₂ v₃ : ℤ) {c₁ c₂ s : K}
    (hc1 : c₁ ≠ 0) (hc2 : c₂ ≠ 0) (hs : s ≠ 0)
    (hv1 : v₁ = 2 * v₃ - 1)
    (hv2 : v₂ = 2 * v₃ - 1)
    (hv3p : 0 < v₃)
    (hv_nz1 : (v₃ : K) ≠ 0)
    (hs_nz1 : ((c₂ * (v₃ : K)) + s) ≠ 0) :
    B1StepStgCond ⟨.XE (.TL), .XR, .XE (.TL), .XL, .XL, .XE (.TR), .XL, .XE (.TE 0), .XR, .XL, .XE (.TR), .XL, .XL, .XL, .XL, .XL⟩ (2 * v₃ - 1) (2 * v₃ - 1) (v₃) c₁ c₂
      ⟨(-v₃), 0, (-v₁), (-v₁ + v₃ - 1)⟩ ⟨(-v₃), 0, (-v₁), (-v₁ + v₃ - 1)⟩ ⟨(-v₃), 0, (-v₁ + v₃), (-v₁ + 2 * v₃ - 1)⟩
      ⟨⟨2, 0, [(-(3 : K))]⟩, ⟨2, 1, [(((-(3 : K) * c₁)) / ((2 : K)))]⟩, ⟨4, 0, [(((2 : K)) / (c₂))]⟩, ⟨4, 1, [((c₁) / (c₂))]⟩⟩
      ⟨⟨2, 0, [(-(4 : K))]⟩, ⟨2, 1, [(((-(4 : K) * c₁)) / ((3 : K)))]⟩, ⟨4, 0, [(((3 : K)) / (c₂))]⟩, ⟨4, 1, [((c₁) / (c₂))]⟩⟩
      ⟨⟨1, 0, [(-(1 : K))]⟩, ⟨1, 1, [(((-(9 : K) * c₁)) / ((2 : K) * s))]⟩, ⟨1, 0, [(((-(2 : K) * s)) / ((3 : K) * c₁))]⟩, ⟨1, 1, [(-(3 : K))]⟩⟩
      ⟨(v₁ - v₂ - v₃), (3 * v₁ - 2 * v₂ - 2 * v₃ + 1), (-v₂), (2 * v₁ - 2 * v₂ - v₃)⟩ ⟨(-v₁ + v₂ - v₃), (2 * v₁ - 2 * v₃ + 2), (-2 * v₁ + v₃ - 1), (v₁ - v₂)⟩ ⟨(-3 * v₁ + 2 * v₂ + v₃ - 1), (-3 * v₁ + 2 * v₂ + 2 * v₃ - 1), (-3 * v₁ + v₂ + 2 * v₃ - 1), (-3 * v₁ + v₂ + 3 * v₃ - 2)⟩
      ⟨⟨1, 1, [(((-(3 : K) * c₁)) / (c₂))]⟩,
       ⟨1, 1, [(((-(4 : K) * c₁)) / (c₂))]⟩,
       ⟨1, 1, [(3 : K)]⟩,
       ⟨1, 0, [(12 : K)]⟩,
       ⟨1, 0, [(((-(2 : K))) / (c₂))]⟩,
       ⟨1, 1, [(((27 : K)) / (c₂))]⟩,
       ⟨1, 1, [(((-(2 : K) * s)) / ((3 : K) * c₂))]⟩,
       ⟨1, 2, [(((-(3 : K) * c₁)) / (c₂))]⟩,
       ⟨1, 1, [(((-(12 : K) * c₁)) / (c₂))]⟩,
       ⟨1, 3, [((((3 : K) * c₁ * c₁)) / (c₂ * c₂))]⟩,
       ⟨1, 3, [(((-(18 : K) * c₁ * c₁)) / (c₂))]⟩,
       ⟨1, 2, [(((-(54 : K) * c₁ * c₁)) / (c₂ * s))]⟩,
       ⟨1, 2, [(((-(4 : K) * c₁ * c₁)) / ((3 : K) * c₂))]⟩,
       ⟨1, 3, [((((36 : K) * c₁ * c₁)) / (c₂ * c₂))]⟩,
       ⟨1, 1, [((6 : K) * c₁)]⟩,
       ⟨1, 1, [(((-c₁)) / (c₂))]⟩,
       ⟨1, -1, [((c₂) / ((27 : K)))]⟩,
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
       ⟨1, 0, [(((-(2 : K) * c₁)) / (c₂))]⟩,
       ⟨1, 0, [(10 : K)]⟩,
       ⟨1, 1, [((((10 : K) * c₁)) / (c₂))]⟩,
       ⟨1, 1, [((((27 : K) * c₁)) / (c₂))]⟩,
       ⟨1, 1, [(27 : K)]⟩,
       ⟨1, 2, [(((-(3 : K) * c₁)) / (c₂))]⟩,
       ⟨1, 3, [((((2 : K) * c₁ * s)) / (c₂))]⟩,
       ⟨1, 2, [(((-(3 : K) * c₁)) / (c₂))]⟩,
       ⟨1, 3, [(((-(81 : K) * c₁ * c₁)) / (c₂ * c₂))]⟩,
       ⟨1, 4, [((((81 : K) * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂))]⟩,
       ⟨1, 4, [((((810 : K) * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂))]⟩,
       ⟨1, 4, [((((81 : K) * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂))]⟩,
       ⟨1, 4, [((((81 : K) * c₁ * c₁)) / (c₂ * c₂))]⟩,
       ⟨1, 4, [((((81 : K) * c₁ * c₁)) / (c₂ * c₂))]⟩,
       ⟨1, 0, [(-(10 : K))]⟩,
       ⟨1, 0, [(-(1 : K))]⟩,
       ⟨1, 0, [(((-c₂)) / (c₁))]⟩,
       ⟨1, 0, [(((-(1 : K))) / ((10 : K)))]⟩,
       ⟨1, 0, [(-(1 : K))]⟩,
       ⟨1, 0, [(((-c₁)) / (c₂))]⟩,
       ⟨⟨1, 0, [(((-(6 : K))) / ((5 : K)))]⟩, ⟨1, 1, [(-(6 : K) * c₁)]⟩, ⟨1, 0, [(((1 : K)) / ((5 : K) * c₂))]⟩, ⟨1, 1, [((c₁) / (c₂))]⟩⟩,
       ⟨⟨1, 0, [(-(10 : K))]⟩, ⟨1, -1, [((((10 : K) * c₁)) / ((27 : K)))]⟩, ⟨1, 1, [(((27 : K)) / (c₂))]⟩, ⟨1, 0, [(((-c₁)) / (c₂))]⟩⟩,
       ⟨⟨1, 0, [(-(1 : K))]⟩, ⟨1, 1, [(((-(9 : K) * c₁)) / ((2 : K) * s))]⟩, ⟨1, 1, [((((2 : K) * s)) / ((3 : K) * c₁))]⟩, ⟨1, 2, [(3 : K)]⟩⟩⟩ := by
  dsimp (config := { zeta := true, beta := true, iota := true, proj := true }) only [B1StepStgCond]
  try generalize h__d2 : ((c₂ * (v₃ : K)) + s) = d__2 at *
  refine ⟨⟨by omega, by omega, by omega, by omega, by omega, by omega,
      by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
      by omega, by omega, by omega, by omega⟩,
     ⟨by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero ((by norm_num : (-2 : K) ≠ 0)) (hc2))⟩, by b1_jp,
      (by b1_om), by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero ((by norm_num : (-2 : K) ≠ 0)) hs) (mul_ne_zero ((by norm_num : (3 : K) ≠ 0)) hc2))⟩, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-4 : K) ≠ 0)) hc1) hc1) (mul_ne_zero ((by norm_num : (3 : K) ≠ 0)) hc2))⟩, by b1_jp,
      (by b1_om), by b1_jp⟩,
     ⟨⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (36 : K) ≠ 0)) hc1) hc1) (mul_ne_zero (hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (36 : K) ≠ 0)) hc1) hc1) (mul_ne_zero (hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (36 : K) ≠ 0)) hc1) hc1) (mul_ne_zero (hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero ((by norm_num : (-12 : K) ≠ 0)) hc1) (hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero ((by norm_num : (-12 : K) ≠ 0)) hc1) (hc2)), by b1_om, by b1_om, by b1_eq⟩,
      by b1_jp,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero ((by norm_num : (-3 : K) ≠ 0)) hc1) (hc2)), by b1_om, by b1_om, by b1_eq⟩⟩,
     ⟨by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev⟩,
     ⟨by b1_jp, ⟨by b1_om, by b1_om, by b1_om, by b1_zto, by b1_nz_goal (by norm_num : (10 : K) ≠ 0)⟩, by b1_jp, by b1_jp,
      by b1_jp, (by b1_om), by b1_jp,
      by b1_jp, by b1_jp, (by b1_om), by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-81 : K) ≠ 0)) hc1) hc1) (mul_ne_zero (hc2) hc2))⟩, by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp⟩,
     ⟨⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-81 : K) ≠ 0)) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-81 : K) ≠ 0)) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-81 : K) ≠ 0)) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (by norm_num : (-10 : K) ≠ 0), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (by norm_num : (-1 : K) ≠ 0), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero ((by norm_num : (-1 : K) ≠ 0)) hc2) (hc1)), by b1_om, by b1_om, by b1_eq⟩,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp⟩⟩

set_option linter.unusedVariables false in
set_option maxHeartbeats 2400000 in
private theorem c2a_pos_eq_R2_cond {K : Type u} [Field K] [CharZero K]
    (v₁ v₂ v₃ : ℤ) {c₁ c₂ s : K}
    (hc1 : c₁ ≠ 0) (hc2 : c₂ ≠ 0) (hs : s ≠ 0)
    (hv1 : v₁ = 2 * v₃ - 1)
    (hv2 : v₂ = 2 * v₃ - 1)
    (hv3p : 0 < v₃)
    (hv_nz1 : (v₃ : K) ≠ 0)
    (hs_nz1 : ((c₂ * (v₃ : K)) + s) ≠ 0) :
    B1StepStgCond ⟨.XE (.TL), .XR, .XE (.TL), .XL, .XL, .XE (.TR), .XL, .XE (.TE 0), .XR, .XR, .XE (.TR), .XL, .XE (.TE 0), .XL, .XL, .XL⟩ (2 * v₃ - 1) (2 * v₃ - 1) (v₃) c₁ c₂
      ⟨(-v₃), 0, (-v₁), (-v₁ + v₃ - 1)⟩ ⟨(-v₁ + v₂ - v₃), (2 * v₁ - 2 * v₃ + 2), (-2 * v₁ + v₃ - 1), (v₁ - v₂)⟩ ⟨(-v₁ + v₂ - v₃), (v₂ - v₃ + 1), (-v₁), 0⟩
      ⟨⟨2, 0, [(-(2 : K))]⟩, ⟨2, 1, [(-(2 : K) * c₁)]⟩, ⟨4, 0, [(((1 : K)) / (c₂))]⟩, ⟨4, 1, [((c₁) / (c₂))]⟩⟩
      ⟨⟨1, 0, [(-(10 : K))]⟩, ⟨1, -1, [((((10 : K) * c₁)) / ((27 : K)))]⟩, ⟨1, 1, [(((27 : K)) / (c₂))]⟩, ⟨1, 0, [(((-c₁)) / (c₂))]⟩⟩
      ⟨⟨1, 0, [(-(3 : K))]⟩, ⟨1, 0, [(((-(3 : K) * c₁)) / ((2 : K)))]⟩, ⟨1, 1, [(((-(6 : K) * c₁)) / (c₂ * c₂))]⟩, ⟨1, 1, [(((-(3 : K) * c₁ * c₁)) / (c₂ * c₂))]⟩⟩
      ⟨(v₁ - v₂ - v₃), (2 * v₁ - v₂ - v₃ + 1), (-v₂), (v₁ - v₂)⟩ ⟨(-2 * v₁ + 2 * v₂ - v₃), (v₁ + v₂ - v₃ + 2), (-2 * v₁ - 1), (v₁ - v₂)⟩ ⟨(-3 * v₁ + 2 * v₂ - 1), (v₂ - v₃ + 1), (-3 * v₁ + v₂ + v₃ - 1), 0⟩
      ⟨⟨1, 1, [(((-(2 : K) * c₁)) / (c₂))]⟩,
       ⟨1, 0, [((((10 : K) * c₁)) / (c₂))]⟩,
       ⟨1, 1, [((((9 : K) * c₁ * c₁)) / (c₂ * c₂))]⟩,
       ⟨1, 0, [(20 : K)]⟩,
       ⟨1, 0, [(((-(3 : K))) / (c₂))]⟩,
       ⟨1, 2, [((((162 : K) * c₁ * c₁)) / (c₂ * c₂ * c₂))]⟩,
       ⟨1, 2, [(((-(6 : K) * c₁ * c₁)) / (c₂ * c₂ * c₂))]⟩,
       ⟨1, 1, [((((3 : K) * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂))]⟩,
       ⟨1, 1, [(((-(60 : K) * c₁)) / (c₂))]⟩,
       ⟨1, 2, [(((-(9 : K) * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 2, [((((60 : K) * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂))]⟩,
       ⟨1, 0, [((((30 : K) * c₁ * c₁)) / (c₂))]⟩,
       ⟨1, 0, [((((10 : K) * c₁ * c₁)) / ((9 : K) * c₂))]⟩,
       ⟨1, 2, [(((-(180 : K) * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 1, [((20 : K) * c₁)]⟩,
       ⟨1, 1, [(((-(3 : K) * c₁)) / (c₂))]⟩,
       ⟨1, -2, [(((c₂ * c₂ * c₂)) / ((162 : K) * c₁ * c₁))]⟩,
       ⟨1, -1, [(((-c₁)) / ((2 : K)))]⟩,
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
       ⟨1, 0, [(((-(3 : K) * c₁)) / (c₂))]⟩,
       ⟨1, 0, [(17 : K)]⟩,
       ⟨1, 1, [((((51 : K) * c₁)) / (c₂))]⟩,
       ⟨1, 2, [((((162 : K) * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂))]⟩,
       ⟨1, 2, [((((162 : K) * c₁ * c₁)) / (c₂ * c₂))]⟩,
       ⟨1, 1, [((((3 : K) * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂))]⟩,
       ⟨1, 3, [(((-(18 : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 2, [(((-(6 : K) * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂))]⟩,
       ⟨1, 4, [(((-(972 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 4, [(((-(1458 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂ * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 4, [(((-(27702 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂ * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 5, [((((2916 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂ * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 4, [(((-(1458 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 4, [(((-(1458 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 0, [(-(19 : K))]⟩,
       ⟨1, 1, [(2 : K)]⟩,
       ⟨1, 0, [(((-c₂)) / (c₁))]⟩,
       ⟨1, 0, [(((-(1 : K))) / ((19 : K)))]⟩,
       ⟨1, -1, [(((1 : K)) / ((2 : K)))]⟩,
       ⟨1, 0, [(((-c₁)) / (c₂))]⟩,
       ⟨⟨1, 0, [(((-(20 : K))) / ((19 : K)))]⟩, ⟨1, 0, [((10 : K) * c₁)]⟩, ⟨1, 0, [(((3 : K)) / ((19 : K) * c₂))]⟩, ⟨1, 0, [(((-(3 : K) * c₁)) / ((2 : K) * c₂))]⟩⟩,
       ⟨⟨1, 0, [(-(19 : K))]⟩, ⟨1, -2, [((((19 : K) * c₂ * c₂)) / ((162 : K) * c₁))]⟩, ⟨1, 2, [((((162 : K) * c₁ * c₁)) / (c₂ * c₂ * c₂))]⟩, ⟨1, 0, [(((-c₁)) / (c₂))]⟩⟩,
       ⟨⟨1, 1, [(2 : K)]⟩, ⟨1, 0, [(-c₁)]⟩, ⟨1, 2, [((((6 : K) * c₁)) / (c₂ * c₂))]⟩, ⟨1, 1, [(((-(3 : K) * c₁ * c₁)) / (c₂ * c₂))]⟩⟩⟩ := by
  dsimp (config := { zeta := true, beta := true, iota := true, proj := true }) only [B1StepStgCond]
  try generalize h__d2 : ((c₂ * (v₃ : K)) + s) = d__2 at *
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
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (10 : K) ≠ 0)) hc1) hc1) (mul_ne_zero ((by norm_num : (9 : K) ≠ 0)) hc2))⟩, by b1_jp,
      (by b1_om), by b1_jp⟩,
     ⟨⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-180 : K) ≠ 0)) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-180 : K) ≠ 0)) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-180 : K) ≠ 0)) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero ((by norm_num : (-60 : K) ≠ 0)) hc1) (hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero ((by norm_num : (-60 : K) ≠ 0)) hc1) (hc2)), by b1_om, by b1_om, by b1_eq⟩,
      by b1_jp,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (3 : K) ≠ 0)) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩⟩,
     ⟨by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev⟩,
     ⟨by b1_jp, ⟨by b1_om, by b1_om, by b1_om, by b1_zto, by b1_nz_goal (by norm_num : (17 : K) ≠ 0)⟩, by b1_jp, by b1_jp,
      by b1_jp, (by b1_om), by b1_jp,
      by b1_jp, by b1_jp, (by b1_om), by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-972 : K) ≠ 0)) hc1) hc1) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2) hc2) hc2) hc2))⟩, by b1_jp,
      (by b1_om), by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_zto, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-27702 : K) ≠ 0)) hc1) hc1) hc1) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2) hc2) hc2) hc2) hc2))⟩, by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp⟩,
     ⟨⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (1458 : K) ≠ 0)) hc1) hc1) hc1) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2) hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (1458 : K) ≠ 0)) hc1) hc1) hc1) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2) hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (1458 : K) ≠ 0)) hc1) hc1) hc1) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2) hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (by norm_num : (-19 : K) ≠ 0), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (by norm_num : (2 : K) ≠ 0), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero ((by norm_num : (-1 : K) ≠ 0)) hc2) (hc1)), by b1_om, by b1_om, by b1_eq⟩,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp⟩⟩

set_option linter.unusedVariables false in
set_option maxHeartbeats 2400000 in
private theorem c2a_pos_eq_R3_cond {K : Type u} [Field K] [CharZero K]
    (v₁ v₂ v₃ : ℤ) {c₁ c₂ s : K}
    (hc1 : c₁ ≠ 0) (hc2 : c₂ ≠ 0) (hs : s ≠ 0)
    (hv1 : v₁ = 2 * v₃ - 1)
    (hv2 : v₂ = 2 * v₃ - 1)
    (hv3p : 0 < v₃)
    (hv_nz1 : (v₃ : K) ≠ 0)
    (hs_nz1 : ((c₂ * (v₃ : K)) + s) ≠ 0) :
    B1StepStgCond ⟨.XE (.TL), .XR, .XE (.TL), .XL, .XL, .XE (.TR), .XL, .XE (.TE 0), .XR, .XL, .XE (.TE 0), .XL, .XE (.TE 0), .XL, .XL, .XL⟩ (2 * v₃ - 1) (2 * v₃ - 1) (v₃) c₁ c₂
      ⟨(v₁ - v₂ - v₃), (2 * v₁ - v₂ - v₃ + 1), (-v₂), (v₁ - v₂)⟩ ⟨(v₁ - v₂ - v₃), (3 * v₁ - 2 * v₂ - 2 * v₃ + 1), (-v₂), (2 * v₁ - 2 * v₂ - v₃)⟩ ⟨(v₁ - v₂ - v₃), 0, (-v₂), (-v₁ + v₃ - 1)⟩
      ⟨⟨1, 0, [(((-(20 : K))) / ((19 : K)))]⟩, ⟨1, 0, [((10 : K) * c₁)]⟩, ⟨1, 0, [(((3 : K)) / ((19 : K) * c₂))]⟩, ⟨1, 0, [(((-(3 : K) * c₁)) / ((2 : K) * c₂))]⟩⟩
      ⟨⟨1, 0, [(((-(6 : K))) / ((5 : K)))]⟩, ⟨1, 1, [(-(6 : K) * c₁)]⟩, ⟨1, 0, [(((1 : K)) / ((5 : K) * c₂))]⟩, ⟨1, 1, [((c₁) / (c₂))]⟩⟩
      ⟨⟨1, 0, [(((-(4 : K))) / ((3 : K)))]⟩, ⟨1, 1, [(-(8 : K) * c₁)]⟩, ⟨1, 0, [(((1 : K)) / ((3 : K) * c₂))]⟩, ⟨1, 1, [((((2 : K) * c₁)) / (c₂))]⟩⟩
      ⟨(v₁ - v₂ - v₃), (3 * v₁ - 2 * v₂ - v₃ + 1), (-v₂), (2 * v₁ - 2 * v₂)⟩ ⟨(v₁ - v₂ - v₃), (2 * v₁ - v₃ + 2), (-2 * v₂ - 1), (v₁ - v₂)⟩ ⟨(-v₃), (-v₃), (-v₂), (-v₂ - 1)⟩
      ⟨⟨1, 0, [((((30 : K) * c₁)) / ((19 : K) * c₂))]⟩,
       ⟨1, 1, [(((-(6 : K) * c₁)) / ((5 : K) * c₂))]⟩,
       ⟨1, 1, [(((-(8 : K) * c₁)) / ((3 : K) * c₂))]⟩,
       ⟨1, 0, [(((24 : K)) / ((19 : K)))]⟩,
       ⟨1, 0, [(((-(4 : K))) / ((19 : K) * c₂))]⟩,
       ⟨1, 1, [(((-(8 : K) * c₁)) / ((19 : K) * c₂ * c₂))]⟩,
       ⟨1, 0, [(((-c₁)) / ((2 : K) * c₂ * c₂))]⟩,
       ⟨1, 2, [((((2 : K) * c₁ * c₁)) / (c₂ * c₂))]⟩,
       ⟨1, 0, [((((48 : K) * c₁)) / ((19 : K) * c₂))]⟩,
       ⟨1, 2, [((((4 : K) * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂))]⟩,
       ⟨1, 2, [(((-(24 : K) * c₁ * c₁ * c₁)) / (c₂ * c₂))]⟩,
       ⟨1, 2, [(((-(192 : K) * c₁ * c₁)) / ((19 : K) * c₂))]⟩,
       ⟨1, 1, [((((12 : K) * c₁ * c₁)) / (c₂))]⟩,
       ⟨1, 2, [((((96 : K) * c₁ * c₁ * c₁)) / ((19 : K) * c₂ * c₂ * c₂))]⟩,
       ⟨1, 0, [(-(12 : K) * c₁)]⟩,
       ⟨1, 0, [((((2 : K) * c₁)) / (c₂))]⟩,
       ⟨1, -1, [(((-(19 : K) * c₂ * c₂)) / ((8 : K) * c₁))]⟩,
       ⟨1, 2, [(-(4 : K) * c₁)]⟩,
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
       ⟨1, 0, [(((-(4 : K) * c₁)) / ((19 : K) * c₂))]⟩,
       ⟨1, 0, [(((20 : K)) / ((19 : K)))]⟩,
       ⟨1, 0, [(((-(40 : K) * c₁)) / ((19 : K) * c₂))]⟩,
       ⟨1, 1, [(((-(8 : K) * c₁ * c₁)) / ((19 : K) * c₂ * c₂))]⟩,
       ⟨1, 1, [(((-(8 : K) * c₁)) / ((19 : K) * c₂))]⟩,
       ⟨1, 2, [((((2 : K) * c₁ * c₁)) / (c₂ * c₂))]⟩,
       ⟨1, 2, [(((-c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂))]⟩,
       ⟨1, 2, [((((2 : K) * c₁ * c₁)) / (c₂ * c₂))]⟩,
       ⟨1, 3, [(((-(24 : K) * c₁ * c₁ * c₁ * c₁)) / ((19 : K) * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 3, [(((-(32 : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / ((19 : K) * c₂ * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 3, [(((-(736 : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / ((361 : K) * c₂ * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 3, [(((-(48 : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / ((19 : K) * c₂ * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 3, [(((-(32 : K) * c₁ * c₁ * c₁ * c₁)) / ((19 : K) * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 3, [(((-(32 : K) * c₁ * c₁ * c₁ * c₁)) / ((19 : K) * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 0, [(((-(23 : K))) / ((19 : K)))]⟩,
       ⟨1, 0, [(((-(3 : K))) / ((2 : K)))]⟩,
       ⟨1, 0, [(((-c₂)) / (c₁))]⟩,
       ⟨1, 0, [(((-(19 : K))) / ((23 : K)))]⟩,
       ⟨1, 0, [(((-(2 : K))) / ((3 : K)))]⟩,
       ⟨1, 0, [(((-c₁)) / (c₂))]⟩,
       ⟨⟨1, 0, [(((-(24 : K))) / ((23 : K)))]⟩, ⟨1, 0, [((8 : K) * c₁)]⟩, ⟨1, 0, [(((4 : K)) / ((23 : K) * c₂))]⟩, ⟨1, 0, [(((-(4 : K) * c₁)) / ((3 : K) * c₂))]⟩⟩,
       ⟨⟨1, 0, [(((-(23 : K))) / ((19 : K)))]⟩, ⟨1, -1, [(((-(23 : K) * c₂)) / ((8 : K)))]⟩, ⟨1, 1, [(((-(8 : K) * c₁)) / ((19 : K) * c₂ * c₂))]⟩, ⟨1, 0, [(((-c₁)) / (c₂))]⟩⟩,
       ⟨⟨1, 0, [(((-(3 : K))) / ((2 : K)))]⟩, ⟨1, 2, [((6 : K) * c₁)]⟩, ⟨1, 0, [(((1 : K)) / ((2 : K) * c₂))]⟩, ⟨1, 2, [(((-(2 : K) * c₁)) / (c₂))]⟩⟩⟩ := by
  dsimp (config := { zeta := true, beta := true, iota := true, proj := true }) only [B1StepStgCond]
  try generalize h__d2 : ((c₂ * (v₃ : K)) + s) = d__2 at *
  refine ⟨⟨by omega, by omega, by omega, by omega, by omega, by omega,
      by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
      by omega, by omega, by omega, by omega⟩,
     ⟨by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero ((by norm_num : (-4 : K) ≠ 0)) (mul_ne_zero ((by norm_num : (19 : K) ≠ 0)) hc2))⟩, by b1_jp,
      (by b1_om), by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero ((by norm_num : (-1 : K) ≠ 0)) hc1) (mul_ne_zero (mul_ne_zero ((by norm_num : (2 : K) ≠ 0)) hc2) hc2))⟩, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (12 : K) ≠ 0)) hc1) hc1) (hc2))⟩, by b1_jp,
      (by b1_om), by b1_jp⟩,
     ⟨⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (96 : K) ≠ 0)) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (19 : K) ≠ 0)) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (96 : K) ≠ 0)) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (19 : K) ≠ 0)) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (96 : K) ≠ 0)) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (19 : K) ≠ 0)) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero ((by norm_num : (48 : K) ≠ 0)) hc1) (mul_ne_zero ((by norm_num : (19 : K) ≠ 0)) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero ((by norm_num : (48 : K) ≠ 0)) hc1) (mul_ne_zero ((by norm_num : (19 : K) ≠ 0)) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      by b1_jp,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (2 : K) ≠ 0)) hc1) hc1) (mul_ne_zero (hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩⟩,
     ⟨by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev⟩,
     ⟨by b1_jp, ⟨by b1_om, by b1_om, by b1_om, by b1_zto, by b1_nz_goal (div_ne_zero ((by norm_num : (20 : K) ≠ 0)) ((by norm_num : (19 : K) ≠ 0)))⟩, by b1_jp, by b1_jp,
      by b1_jp, (by b1_om), by b1_jp,
      by b1_jp, by b1_jp, (by b1_om), by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_zto, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-24 : K) ≠ 0)) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (19 : K) ≠ 0)) hc2) hc2) hc2) hc2))⟩, by b1_jp,
      (by b1_om), by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_zto, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-736 : K) ≠ 0)) hc1) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (361 : K) ≠ 0)) hc2) hc2) hc2) hc2) hc2))⟩, by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp⟩,
     ⟨⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (32 : K) ≠ 0)) hc1) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (19 : K) ≠ 0)) hc2) hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (32 : K) ≠ 0)) hc1) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (19 : K) ≠ 0)) hc2) hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (32 : K) ≠ 0)) hc1) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (19 : K) ≠ 0)) hc2) hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero ((by norm_num : (-23 : K) ≠ 0)) ((by norm_num : (19 : K) ≠ 0))), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero ((by norm_num : (-3 : K) ≠ 0)) ((by norm_num : (2 : K) ≠ 0))), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero ((by norm_num : (-1 : K) ≠ 0)) hc2) (hc1)), by b1_om, by b1_om, by b1_eq⟩,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp⟩⟩

set_option maxHeartbeats 1600000 in
theorem classB1_c2a_pos_eq_norm {K : Type u} [Field K] [CharZero K]
    {F₀ F₁ F₂ F₃ : RatFunc K} {v₁ v₂ v₃ : ℤ} {c₁ c₂ : K}
    (hc1 : c₁ ≠ 0) (hc2 : c₂ ≠ 0)
    (hF₀ : HasOrdVal F₀ 0 1) (hF₁ : HasOrdVal F₁ v₁ c₁)
    (hF₂ : HasOrdVal F₂ v₂ c₂) (hF₃ : HasOrdVal F₃ v₃ 1)
    (hv1 : v₁ = 2 * v₃ - 1) (hv2 : v₂ = 2 * v₃ - 1) (hv3p : 0 < v₃) :
    B1NormGoal F₀ F₁ F₂ F₃ := by
  rw [hv1] at hF₁
  rw [hv2] at hF₂
  have hv_nz1 : (v₃ : K) ≠ 0 := by
    have heq : (v₃ : K) = ((v₃ : ℤ) : K) := rfl
    rw [heq]; exact Int.cast_ne_zero.mpr (by omega)
  let sP0 : Polynomial K := polyOfList [(c₂ * (v₃ : K)), (1 : K)]
  obtain ⟨s, hs, hs_all⟩ := exists_ne_zero_eval_ne_zero [sP0] (by
    intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    subst hp
    exact poly_ne_zero_of_coeff 1 (by rw [polyOfList_coeff]; dsimp [listCoeff, List.getD]; exact (by norm_num : (1 : K) ≠ 0)))
  have hs_nz1 : ((c₂ * (v₃ : K)) + s) ≠ 0 := by
    have hev := hs_all sP0 (by simp)
    convert hev using 1; simp only [sP0, polyOfList, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_zero]; ring
  have hcM0 := c2a_pos_eq_M0_cond v₁ v₂ v₃ hc1 hc2 hs hv1 hv2 hv3p hv_nz1 hs_nz1
  have hM0 := mkB1CurveBlockA_xtK hF₀ hF₁ hF₂ hF₃ 4 (by b1_om) (-v₁) (-v₁ + v₃ - 1) 1 (by b1_om) 0 1
    (C_k := (((1 : K)) / (c₂))) (D_k := ((c₁) / (c₂))) (div_ne_zero ((by norm_num : (1 : K) ≠ 0)) (hc2)) (div_ne_zero (hc1) (hc2)) (.XL) (.XE (.TE 0)) hcM0.1 hcM0.2.1
    (-v₃) 0 _ _ (by b1_om) (by b1_om) hcM0.2.2.1 hcM0.2.2.2
  have hcM1 := c2a_pos_eq_M1_cond v₁ v₂ v₃ hc1 hc2 hs hv1 hv2 hv3p hv_nz1 hs_nz1
  have hM1 := mkB1CurveBlockA_xtK hF₀ hF₁ hF₂ hF₃ 4 (by b1_om) (-v₁) (-v₁ + v₃ - 1) 1 (by b1_om) 0 1
    (C_k := (((2 : K)) / (c₂))) (D_k := ((c₁) / (c₂))) (div_ne_zero ((by norm_num : (2 : K) ≠ 0)) (hc2)) (div_ne_zero (hc1) (hc2)) (.XL) (.XE (.TE 0)) hcM1.1 hcM1.2.1
    (-v₃) 0 _ _ (by b1_om) (by b1_om) hcM1.2.2.1 hcM1.2.2.2
  have hcM2 := c2a_pos_eq_M2_cond v₁ v₂ v₃ hc1 hc2 hs hv1 hv2 hv3p hv_nz1 hs_nz1
  have hM2 := mkB1CurveBlockA_xtK hF₀ hF₁ hF₂ hF₃ 4 (by b1_om) (-v₁) (-v₁ + v₃ - 1) 1 (by b1_om) 0 1
    (C_k := (((1 : K)) / (c₂))) (D_k := ((((2 : K) * c₁)) / (c₂))) (div_ne_zero ((by norm_num : (1 : K) ≠ 0)) (hc2)) (div_ne_zero ((by have h_fac : ((2 : K) * c₁) = (2 : K) * c₁ := (by ring); rw [h_fac]; exact mul_ne_zero ((by norm_num : (2 : K) ≠ 0)) hc1 : ((2 : K) * c₁) ≠ 0)) (hc2)) (.XL) (.XE (.TE 0)) hcM2.1 hcM2.2.1
    (-v₃) 0 _ _ (by b1_om) (by b1_om) hcM2.2.2.1 hcM2.2.2.2
  have hcM3 := c2a_pos_eq_M3_cond v₁ v₂ v₃ hc1 hc2 hs hv1 hv2 hv3p hv_nz1 hs_nz1
  have hM3 := mkB1CurveBlockA_xtK hF₀ hF₁ hF₂ hF₃ 4 (by b1_om) (-v₁) (-v₁ + v₃ - 1) 1 (by b1_om) 0 1
    (C_k := (((3 : K)) / (c₂))) (D_k := ((c₁) / (c₂))) (div_ne_zero ((by norm_num : (3 : K) ≠ 0)) (hc2)) (div_ne_zero (hc1) (hc2)) (.XL) (.XE (.TE 0)) hcM3.1 hcM3.2.1
    (-v₃) 0 _ _ (by b1_om) (by b1_om) hcM3.2.2.1 hcM3.2.2.2
  have hcM4 := c2a_pos_eq_M4_cond v₁ v₂ v₃ hc1 hc2 hs hv1 hv2 hv3p hv_nz1 hs_nz1
  have hM4 := mkB1CurveBlockA_xtK hF₀ hF₁ hF₂ hF₃ 4 (by b1_om) (-v₁) (-v₁ + v₃ - 1) 1 (by b1_om) 0 1
    (C_k := (((1 : K)) / (c₂))) (D_k := ((((3 : K) * c₁)) / (c₂))) (div_ne_zero ((by norm_num : (1 : K) ≠ 0)) (hc2)) (div_ne_zero ((by have h_fac : ((3 : K) * c₁) = (3 : K) * c₁ := (by ring); rw [h_fac]; exact mul_ne_zero ((by norm_num : (3 : K) ≠ 0)) hc1 : ((3 : K) * c₁) ≠ 0)) (hc2)) (.XL) (.XE (.TE 0)) hcM4.1 hcM4.2.1
    (-v₃) 0 _ _ (by b1_om) (by b1_om) hcM4.2.2.1 hcM4.2.2.2
  have hcM5 := c2a_pos_eq_M5_cond v₁ v₂ v₃ hc1 hc2 hs hv1 hv2 hv3p hv_nz1 hs_nz1
  have hM5 := mkB1CurveBlockA_xtK hF₀ hF₁ hF₂ hF₃ 4 (by b1_om) 1 v₃ 1 (by b1_om) 0 1
    (C_k := ((s) / (c₂))) (D_k := ((((3 : K) * c₁)) / (c₂))) (div_ne_zero (hs) (hc2)) (div_ne_zero ((by have h_fac : ((3 : K) * c₁) = (3 : K) * c₁ := (by ring); rw [h_fac]; exact mul_ne_zero ((by norm_num : (3 : K) ≠ 0)) hc1 : ((3 : K) * c₁) ≠ 0)) (hc2)) (.XL) (.XL) hcM5.1 hcM5.2.1
    (-v₃) 0 _ _ (by b1_om) (by b1_om) hcM5.2.2.1 hcM5.2.2.2
  have hL0 := b1_step_ord_xt_staged hF₀ hF₁ hF₂ hF₃ hM0.2.2 hM1.2.2 hM2.2.2 _ _ _ _ _ (c2a_pos_eq_L0_cond v₁ v₂ v₃ hc1 hc2 hs hv1 hv2 hv3p hv_nz1 hs_nz1)
  have hL1 := b1_step_ord_xt_staged hF₀ hF₁ hF₂ hF₃ hL0.2.1 hM3.2.2 hM4.2.2 _ _ _ _ _ (c2a_pos_eq_L1_cond v₁ v₂ v₃ hc1 hc2 hs hv1 hv2 hv3p hv_nz1 hs_nz1)
  have hL2 := b1_step_ord_xt_staged hF₀ hF₁ hF₂ hF₃ hL0.2.2.1 hL1.2.2.1 hM5.2.2 _ _ _ _ _ (c2a_pos_eq_L2_cond v₁ v₂ v₃ hc1 hc2 hs hv1 hv2 hv3p hv_nz1 hs_nz1)
  have hL3 := b1_step_ord_xt_staged hF₀ hF₁ hF₂ hF₃ hL0.2.2.2 hL1.2.2.2 hL2.2.2.2 _ _ _ _ _ (c2a_pos_eq_L3_cond v₁ v₂ v₃ hc1 hc2 hs hv1 hv2 hv3p hv_nz1 hs_nz1)
  have hR0 := b1_step_ord_xt_staged hF₀ hF₁ hF₂ hF₃ hM2.2.2 hM4.2.2 hM5.2.2 _ _ _ _ _ (c2a_pos_eq_R0_cond v₁ v₂ v₃ hc1 hc2 hs hv1 hv2 hv3p hv_nz1 hs_nz1)
  have hR1 := b1_step_ord_xt_staged hF₀ hF₁ hF₂ hF₃ hM1.2.2 hM3.2.2 hR0.2.2.2 _ _ _ _ _ (c2a_pos_eq_R1_cond v₁ v₂ v₃ hc1 hc2 hs hv1 hv2 hv3p hv_nz1 hs_nz1)
  have hR2 := b1_step_ord_xt_staged hF₀ hF₁ hF₂ hF₃ hM0.2.2 hR1.2.2.1 hR0.2.2.1 _ _ _ _ _ (c2a_pos_eq_R2_cond v₁ v₂ v₃ hc1 hc2 hs hv1 hv2 hv3p hv_nz1 hs_nz1)
  have hR3 := b1_step_ord_xt_staged hF₀ hF₁ hF₂ hF₃ hR2.2.1 hR1.2.1 hR0.2.1 _ _ _ _ _ (c2a_pos_eq_R3_cond v₁ v₂ v₃ hc1 hc2 hs hv1 hv2 hv3p hv_nz1 hs_nz1)
  refine finish_xt_chamber ⟨hM0.1, hM0.2.1⟩ ⟨hM1.1, hM1.2.1⟩ ⟨hM2.1, hM2.2.1⟩
    ⟨hM3.1, hM3.2.1⟩ ⟨hM4.1, hM4.2.1⟩ ⟨hM5.1, hM5.2.1⟩
    hL0.1 hL1.1 hL2.1 hL3.1 hR0.1 hR1.1 hR2.1 hR3.1 1 0 1 ?_
  simp only [leftPath, rightPath, step₁₂₃, step₁₂₄, step₁₃₄, step₂₃₄, onTriple, readTriple,
    Function.update_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Fin.isValue, Fin.reduceEq, ↓reduceIte]
  exact pgl2_of_ord_neK hL2.2.1 hR3.2.2.1 0 1 (by dsimp; omega)

set_option linter.unusedVariables false in
private theorem c2a_pos_lt_M0_cond {K : Type u} [Field K] [CharZero K]
    (v₁ v₂ v₃ : ℤ) {c₁ c₂ s : K}
    (hc1 : c₁ ≠ 0) (hc2 : c₂ ≠ 0) (hs : s ≠ 0)
    (hv1 : 0 ≤ v₁)
    (hv2 : v₂ = v₁)
    (hv3p : 0 < v₃)
    (hv3le : v₃ ≤ v₁)
    (hcmp : v₁ - 2 * v₃ + 1 < 0)
    (hv_nz1 : (v₃ : K) ≠ 0)
    (hs_nz1 : ((c₂ * (v₃ : K)) + s) ≠ 0) :
    XTCondQ (.XL) (-v₁ + v₃ - 1) ((v₁) * 1 + (-v₁)) ⟨4, 1, [((c₁) / (c₂))]⟩ ⟨4, 0, [c₁ * ((((1 : K)) / (c₂)))]⟩ ∧
    XTCondQ (.XE (.TE 0)) (match (.XL : XTMode) with | .XL => (-v₁ + v₃ - 1) | .XR => (v₁) * 1 + (-v₁) | .XE _ => (-v₁ + v₃ - 1)) ((v₁) * 1 + (-v₁) + (-v₁ + v₃ - 1))
      (xtAddJ (.XL) ⟨4, 1, [((c₁) / (c₂))]⟩ ⟨4, 0, [c₁ * ((((1 : K)) / (c₂)))]⟩) ⟨4, 0 + 1, [c₂ * ((((1 : K)) / (c₂))) * (((c₁) / (c₂)))]⟩ ∧
    JPDivOK (jpNeg (xtAddJ (.XE (.TE 0)) (xtAddJ (.XL) ⟨4, 1, [((c₁) / (c₂))]⟩ ⟨4, 0, [c₁ * ((((1 : K)) / (c₂)))]⟩) ⟨4, 0 + 1, [c₂ * ((((1 : K)) / (c₂))) * (((c₁) / (c₂)))]⟩)) ⟨4, 1, [((c₁) / (c₂))]⟩ ⟨2, 0, [(-(2 : K))]⟩ ∧
    JPDivOK (jpMul ⟨2, 0, [(-(2 : K))]⟩ ⟨4, 1, [((c₁) / (c₂))]⟩) ⟨4, 0, [(((1 : K)) / (c₂))]⟩ ⟨2, 1, [(-(2 : K) * c₁)]⟩ := by
  try generalize h__d2 : ((c₂ * (v₃ : K)) + s) = d__2 at *
  refine ⟨(by b1_om), ⟨by b1_om, by b1_om, by b1_om, by b1_zto, by b1_nz_goal (div_ne_zero (mul_ne_zero ((by norm_num : (2 : K) ≠ 0)) hc1) (hc2))⟩,
    ⟨by b1_om, by b1_nz_goal (div_ne_zero (hc1) (hc2)), by b1_om, by b1_om, by b1_eq⟩,
    ⟨by b1_om, by b1_nz_goal (div_ne_zero ((by norm_num : (1 : K) ≠ 0)) (hc2)), by b1_om, by b1_om, by b1_eq⟩⟩

set_option linter.unusedVariables false in
private theorem c2a_pos_lt_M1_cond {K : Type u} [Field K] [CharZero K]
    (v₁ v₂ v₃ : ℤ) {c₁ c₂ s : K}
    (hc1 : c₁ ≠ 0) (hc2 : c₂ ≠ 0) (hs : s ≠ 0)
    (hv1 : 0 ≤ v₁)
    (hv2 : v₂ = v₁)
    (hv3p : 0 < v₃)
    (hv3le : v₃ ≤ v₁)
    (hcmp : v₁ - 2 * v₃ + 1 < 0)
    (hv_nz1 : (v₃ : K) ≠ 0)
    (hs_nz1 : ((c₂ * (v₃ : K)) + s) ≠ 0) :
    XTCondQ (.XL) (-v₁ + v₃ - 1) ((v₁) * 1 + (-v₁)) ⟨4, 1, [((c₁) / (c₂))]⟩ ⟨4, 0, [c₁ * ((((2 : K)) / (c₂)))]⟩ ∧
    XTCondQ (.XE (.TE 0)) (match (.XL : XTMode) with | .XL => (-v₁ + v₃ - 1) | .XR => (v₁) * 1 + (-v₁) | .XE _ => (-v₁ + v₃ - 1)) ((v₁) * 1 + (-v₁) + (-v₁ + v₃ - 1))
      (xtAddJ (.XL) ⟨4, 1, [((c₁) / (c₂))]⟩ ⟨4, 0, [c₁ * ((((2 : K)) / (c₂)))]⟩) ⟨4, 0 + 1, [c₂ * ((((2 : K)) / (c₂))) * (((c₁) / (c₂)))]⟩ ∧
    JPDivOK (jpNeg (xtAddJ (.XE (.TE 0)) (xtAddJ (.XL) ⟨4, 1, [((c₁) / (c₂))]⟩ ⟨4, 0, [c₁ * ((((2 : K)) / (c₂)))]⟩) ⟨4, 0 + 1, [c₂ * ((((2 : K)) / (c₂))) * (((c₁) / (c₂)))]⟩)) ⟨4, 1, [((c₁) / (c₂))]⟩ ⟨2, 0, [(-(3 : K))]⟩ ∧
    JPDivOK (jpMul ⟨2, 0, [(-(3 : K))]⟩ ⟨4, 1, [((c₁) / (c₂))]⟩) ⟨4, 0, [(((2 : K)) / (c₂))]⟩ ⟨2, 1, [(((-(3 : K) * c₁)) / ((2 : K)))]⟩ := by
  try generalize h__d2 : ((c₂ * (v₃ : K)) + s) = d__2 at *
  refine ⟨(by b1_om), ⟨by b1_om, by b1_om, by b1_om, by b1_zto, by b1_nz_goal (div_ne_zero (mul_ne_zero ((by norm_num : (3 : K) ≠ 0)) hc1) (hc2))⟩,
    ⟨by b1_om, by b1_nz_goal (div_ne_zero (hc1) (hc2)), by b1_om, by b1_om, by b1_eq⟩,
    ⟨by b1_om, by b1_nz_goal (div_ne_zero ((by norm_num : (2 : K) ≠ 0)) (hc2)), by b1_om, by b1_om, by b1_eq⟩⟩

set_option linter.unusedVariables false in
private theorem c2a_pos_lt_M2_cond {K : Type u} [Field K] [CharZero K]
    (v₁ v₂ v₃ : ℤ) {c₁ c₂ s : K}
    (hc1 : c₁ ≠ 0) (hc2 : c₂ ≠ 0) (hs : s ≠ 0)
    (hv1 : 0 ≤ v₁)
    (hv2 : v₂ = v₁)
    (hv3p : 0 < v₃)
    (hv3le : v₃ ≤ v₁)
    (hcmp : v₁ - 2 * v₃ + 1 < 0)
    (hv_nz1 : (v₃ : K) ≠ 0)
    (hs_nz1 : ((c₂ * (v₃ : K)) + s) ≠ 0) :
    XTCondQ (.XL) (-v₁ + v₃ - 1) ((v₁) * 1 + (-v₁)) ⟨4, 1, [((((2 : K) * c₁)) / (c₂))]⟩ ⟨4, 0, [c₁ * ((((1 : K)) / (c₂)))]⟩ ∧
    XTCondQ (.XE (.TE 0)) (match (.XL : XTMode) with | .XL => (-v₁ + v₃ - 1) | .XR => (v₁) * 1 + (-v₁) | .XE _ => (-v₁ + v₃ - 1)) ((v₁) * 1 + (-v₁) + (-v₁ + v₃ - 1))
      (xtAddJ (.XL) ⟨4, 1, [((((2 : K) * c₁)) / (c₂))]⟩ ⟨4, 0, [c₁ * ((((1 : K)) / (c₂)))]⟩) ⟨4, 0 + 1, [c₂ * ((((1 : K)) / (c₂))) * (((((2 : K) * c₁)) / (c₂)))]⟩ ∧
    JPDivOK (jpNeg (xtAddJ (.XE (.TE 0)) (xtAddJ (.XL) ⟨4, 1, [((((2 : K) * c₁)) / (c₂))]⟩ ⟨4, 0, [c₁ * ((((1 : K)) / (c₂)))]⟩) ⟨4, 0 + 1, [c₂ * ((((1 : K)) / (c₂))) * (((((2 : K) * c₁)) / (c₂)))]⟩)) ⟨4, 1, [((((2 : K) * c₁)) / (c₂))]⟩ ⟨2, 0, [(-(2 : K))]⟩ ∧
    JPDivOK (jpMul ⟨2, 0, [(-(2 : K))]⟩ ⟨4, 1, [((((2 : K) * c₁)) / (c₂))]⟩) ⟨4, 0, [(((1 : K)) / (c₂))]⟩ ⟨2, 1, [(-(4 : K) * c₁)]⟩ := by
  try generalize h__d2 : ((c₂ * (v₃ : K)) + s) = d__2 at *
  refine ⟨(by b1_om), ⟨by b1_om, by b1_om, by b1_om, by b1_zto, by b1_nz_goal (div_ne_zero (mul_ne_zero ((by norm_num : (4 : K) ≠ 0)) hc1) (hc2))⟩,
    ⟨by b1_om, by b1_nz_goal (div_ne_zero ((by have h_fac : ((2 : K) * c₁) = (2 : K) * c₁ := (by ring); rw [h_fac]; exact mul_ne_zero ((by norm_num : (2 : K) ≠ 0)) hc1 : ((2 : K) * c₁) ≠ 0)) (hc2)), by b1_om, by b1_om, by b1_eq⟩,
    ⟨by b1_om, by b1_nz_goal (div_ne_zero ((by norm_num : (1 : K) ≠ 0)) (hc2)), by b1_om, by b1_om, by b1_eq⟩⟩

set_option linter.unusedVariables false in
private theorem c2a_pos_lt_M3_cond {K : Type u} [Field K] [CharZero K]
    (v₁ v₂ v₃ : ℤ) {c₁ c₂ s : K}
    (hc1 : c₁ ≠ 0) (hc2 : c₂ ≠ 0) (hs : s ≠ 0)
    (hv1 : 0 ≤ v₁)
    (hv2 : v₂ = v₁)
    (hv3p : 0 < v₃)
    (hv3le : v₃ ≤ v₁)
    (hcmp : v₁ - 2 * v₃ + 1 < 0)
    (hv_nz1 : (v₃ : K) ≠ 0)
    (hs_nz1 : ((c₂ * (v₃ : K)) + s) ≠ 0) :
    XTCondQ (.XL) (-v₁ + v₃ - 1) ((v₁) * 1 + (-v₁)) ⟨4, 1, [((c₁) / (c₂))]⟩ ⟨4, 0, [c₁ * ((((3 : K)) / (c₂)))]⟩ ∧
    XTCondQ (.XE (.TE 0)) (match (.XL : XTMode) with | .XL => (-v₁ + v₃ - 1) | .XR => (v₁) * 1 + (-v₁) | .XE _ => (-v₁ + v₃ - 1)) ((v₁) * 1 + (-v₁) + (-v₁ + v₃ - 1))
      (xtAddJ (.XL) ⟨4, 1, [((c₁) / (c₂))]⟩ ⟨4, 0, [c₁ * ((((3 : K)) / (c₂)))]⟩) ⟨4, 0 + 1, [c₂ * ((((3 : K)) / (c₂))) * (((c₁) / (c₂)))]⟩ ∧
    JPDivOK (jpNeg (xtAddJ (.XE (.TE 0)) (xtAddJ (.XL) ⟨4, 1, [((c₁) / (c₂))]⟩ ⟨4, 0, [c₁ * ((((3 : K)) / (c₂)))]⟩) ⟨4, 0 + 1, [c₂ * ((((3 : K)) / (c₂))) * (((c₁) / (c₂)))]⟩)) ⟨4, 1, [((c₁) / (c₂))]⟩ ⟨2, 0, [(-(4 : K))]⟩ ∧
    JPDivOK (jpMul ⟨2, 0, [(-(4 : K))]⟩ ⟨4, 1, [((c₁) / (c₂))]⟩) ⟨4, 0, [(((3 : K)) / (c₂))]⟩ ⟨2, 1, [(((-(4 : K) * c₁)) / ((3 : K)))]⟩ := by
  try generalize h__d2 : ((c₂ * (v₃ : K)) + s) = d__2 at *
  refine ⟨(by b1_om), ⟨by b1_om, by b1_om, by b1_om, by b1_zto, by b1_nz_goal (div_ne_zero (mul_ne_zero ((by norm_num : (4 : K) ≠ 0)) hc1) (hc2))⟩,
    ⟨by b1_om, by b1_nz_goal (div_ne_zero (hc1) (hc2)), by b1_om, by b1_om, by b1_eq⟩,
    ⟨by b1_om, by b1_nz_goal (div_ne_zero ((by norm_num : (3 : K) ≠ 0)) (hc2)), by b1_om, by b1_om, by b1_eq⟩⟩

set_option linter.unusedVariables false in
private theorem c2a_pos_lt_M4_cond {K : Type u} [Field K] [CharZero K]
    (v₁ v₂ v₃ : ℤ) {c₁ c₂ s : K}
    (hc1 : c₁ ≠ 0) (hc2 : c₂ ≠ 0) (hs : s ≠ 0)
    (hv1 : 0 ≤ v₁)
    (hv2 : v₂ = v₁)
    (hv3p : 0 < v₃)
    (hv3le : v₃ ≤ v₁)
    (hcmp : v₁ - 2 * v₃ + 1 < 0)
    (hv_nz1 : (v₃ : K) ≠ 0)
    (hs_nz1 : ((c₂ * (v₃ : K)) + s) ≠ 0) :
    XTCondQ (.XL) (-v₁ + v₃ - 1) ((v₁) * 1 + (-v₁)) ⟨4, 1, [((((3 : K) * c₁)) / (c₂))]⟩ ⟨4, 0, [c₁ * ((((1 : K)) / (c₂)))]⟩ ∧
    XTCondQ (.XE (.TE 0)) (match (.XL : XTMode) with | .XL => (-v₁ + v₃ - 1) | .XR => (v₁) * 1 + (-v₁) | .XE _ => (-v₁ + v₃ - 1)) ((v₁) * 1 + (-v₁) + (-v₁ + v₃ - 1))
      (xtAddJ (.XL) ⟨4, 1, [((((3 : K) * c₁)) / (c₂))]⟩ ⟨4, 0, [c₁ * ((((1 : K)) / (c₂)))]⟩) ⟨4, 0 + 1, [c₂ * ((((1 : K)) / (c₂))) * (((((3 : K) * c₁)) / (c₂)))]⟩ ∧
    JPDivOK (jpNeg (xtAddJ (.XE (.TE 0)) (xtAddJ (.XL) ⟨4, 1, [((((3 : K) * c₁)) / (c₂))]⟩ ⟨4, 0, [c₁ * ((((1 : K)) / (c₂)))]⟩) ⟨4, 0 + 1, [c₂ * ((((1 : K)) / (c₂))) * (((((3 : K) * c₁)) / (c₂)))]⟩)) ⟨4, 1, [((((3 : K) * c₁)) / (c₂))]⟩ ⟨2, 0, [(-(2 : K))]⟩ ∧
    JPDivOK (jpMul ⟨2, 0, [(-(2 : K))]⟩ ⟨4, 1, [((((3 : K) * c₁)) / (c₂))]⟩) ⟨4, 0, [(((1 : K)) / (c₂))]⟩ ⟨2, 1, [(-(6 : K) * c₁)]⟩ := by
  try generalize h__d2 : ((c₂ * (v₃ : K)) + s) = d__2 at *
  refine ⟨(by b1_om), ⟨by b1_om, by b1_om, by b1_om, by b1_zto, by b1_nz_goal (div_ne_zero (mul_ne_zero ((by norm_num : (6 : K) ≠ 0)) hc1) (hc2))⟩,
    ⟨by b1_om, by b1_nz_goal (div_ne_zero ((by have h_fac : ((3 : K) * c₁) = (3 : K) * c₁ := (by ring); rw [h_fac]; exact mul_ne_zero ((by norm_num : (3 : K) ≠ 0)) hc1 : ((3 : K) * c₁) ≠ 0)) (hc2)), by b1_om, by b1_om, by b1_eq⟩,
    ⟨by b1_om, by b1_nz_goal (div_ne_zero ((by norm_num : (1 : K) ≠ 0)) (hc2)), by b1_om, by b1_om, by b1_eq⟩⟩

set_option linter.unusedVariables false in
private theorem c2a_pos_lt_M5_cond {K : Type u} [Field K] [CharZero K]
    (v₁ v₂ v₃ : ℤ) {c₁ c₂ s : K}
    (hc1 : c₁ ≠ 0) (hc2 : c₂ ≠ 0) (hs : s ≠ 0)
    (hv1 : 0 ≤ v₁)
    (hv2 : v₂ = v₁)
    (hv3p : 0 < v₃)
    (hv3le : v₃ ≤ v₁)
    (hcmp : v₁ - 2 * v₃ + 1 < 0)
    (hv_nz1 : (v₃ : K) ≠ 0)
    (hs_nz1 : ((c₂ * (v₃ : K)) + s) ≠ 0) :
    XTCondQ (.XL) v₃ ((v₁) * 1 + 1) ⟨4, 1, [((((3 : K) * c₁)) / (c₂))]⟩ ⟨4, 0, [c₁ * (((s) / (c₂)))]⟩ ∧
    XTCondQ (.XL) (match (.XL : XTMode) with | .XL => v₃ | .XR => (v₁) * 1 + 1 | .XE _ => v₃) ((v₁) * 1 + 1 + v₃)
      (xtAddJ (.XL) ⟨4, 1, [((((3 : K) * c₁)) / (c₂))]⟩ ⟨4, 0, [c₁ * (((s) / (c₂)))]⟩) ⟨4, 0 + 1, [c₂ * (((s) / (c₂))) * (((((3 : K) * c₁)) / (c₂)))]⟩ ∧
    JPDivOK (jpNeg (xtAddJ (.XL) (xtAddJ (.XL) ⟨4, 1, [((((3 : K) * c₁)) / (c₂))]⟩ ⟨4, 0, [c₁ * (((s) / (c₂)))]⟩) ⟨4, 0 + 1, [c₂ * (((s) / (c₂))) * (((((3 : K) * c₁)) / (c₂)))]⟩)) ⟨4, 1, [((((3 : K) * c₁)) / (c₂))]⟩ ⟨2, 0, [(-(1 : K))]⟩ ∧
    JPDivOK (jpMul ⟨2, 0, [(-(1 : K))]⟩ ⟨4, 1, [((((3 : K) * c₁)) / (c₂))]⟩) ⟨4, 0, [((s) / (c₂))]⟩ ⟨2, 1, [(((-(3 : K) * c₁)) / (s))]⟩ := by
  try generalize h__d2 : ((c₂ * (v₃ : K)) + s) = d__2 at *
  refine ⟨(by b1_om), (by b1_om),
    ⟨by b1_om, by b1_nz_goal (div_ne_zero ((by have h_fac : ((3 : K) * c₁) = (3 : K) * c₁ := (by ring); rw [h_fac]; exact mul_ne_zero ((by norm_num : (3 : K) ≠ 0)) hc1 : ((3 : K) * c₁) ≠ 0)) (hc2)), by b1_om, by b1_om, by b1_eq⟩,
    ⟨by b1_om, by b1_nz_goal (div_ne_zero (hs) (hc2)), by b1_om, by b1_om, by b1_eq⟩⟩

set_option linter.unusedVariables false in
set_option maxHeartbeats 2400000 in
private theorem c2a_pos_lt_L0_cond {K : Type u} [Field K] [CharZero K]
    (v₁ v₂ v₃ : ℤ) {c₁ c₂ s : K}
    (hc1 : c₁ ≠ 0) (hc2 : c₂ ≠ 0) (hs : s ≠ 0)
    (hv1 : 0 ≤ v₁)
    (hv2 : v₂ = v₁)
    (hv3p : 0 < v₃)
    (hv3le : v₃ ≤ v₁)
    (hcmp : v₁ - 2 * v₃ + 1 < 0)
    (hv_nz1 : (v₃ : K) ≠ 0)
    (hs_nz1 : ((c₂ * (v₃ : K)) + s) ≠ 0) :
    B1StepStgCond ⟨.XE (.TL), .XR, .XE (.TL), .XL, .XL, .XE (.TR), .XL, .XE (.TE 0), .XR, .XL, .XL, .XL, .XE (.TE 0), .XL, .XL, .XL⟩ (v₁) (v₁) (v₃) c₁ c₂
      ⟨(-v₃), 0, (-v₁), (-v₁ + v₃ - 1)⟩ ⟨(-v₃), 0, (-v₁), (-v₁ + v₃ - 1)⟩ ⟨(-v₃), 0, (-v₁), (-v₁ + v₃ - 1)⟩
      ⟨⟨2, 0, [(-(2 : K))]⟩, ⟨2, 1, [(-(2 : K) * c₁)]⟩, ⟨4, 0, [(((1 : K)) / (c₂))]⟩, ⟨4, 1, [((c₁) / (c₂))]⟩⟩
      ⟨⟨2, 0, [(-(3 : K))]⟩, ⟨2, 1, [(((-(3 : K) * c₁)) / ((2 : K)))]⟩, ⟨4, 0, [(((2 : K)) / (c₂))]⟩, ⟨4, 1, [((c₁) / (c₂))]⟩⟩
      ⟨⟨2, 0, [(-(2 : K))]⟩, ⟨2, 1, [(-(4 : K) * c₁)]⟩, ⟨4, 0, [(((1 : K)) / (c₂))]⟩, ⟨4, 1, [((((2 : K) * c₁)) / (c₂))]⟩⟩
      ⟨(v₁ - v₂ - v₃), (3 * v₁ - 2 * v₂ - v₃ + 1), (-v₂), (2 * v₁ - 2 * v₂)⟩ ⟨(-v₁ + v₂ - v₃), (2 * v₁ - v₃ + 2), (-2 * v₁ - 1), (v₁ - v₂)⟩ ⟨(-3 * v₁ + 2 * v₂ - 1), (-3 * v₁ + 2 * v₂ + v₃ - 1), (-3 * v₁ + v₂ + v₃ - 1), (-3 * v₁ + v₂ + 2 * v₃ - 2)⟩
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
       ⟨2, 0, [c₂, (-(8 : K) * (v₁ : K) * c₁ * c₂)]⟩,
       ⟨2, 0, [(1 : K), (-(8 : K) * (v₃ : K) * c₁)]⟩,
       ⟨2, 0, [c₁, ((8 : K) * (v₁ : K) * c₁ * c₁)]⟩,
       ⟨2, 0, [c₂, ((8 : K) * (v₁ : K) * c₁ * c₂)]⟩,
       ⟨1, 0, [(1 : K)]⟩,
       ⟨1, 0, [c₁]⟩,
       ⟨2, 0, [c₂, (-(8 : K) * (v₁ : K) * c₁ * c₂)]⟩,
       ⟨2, 0, [(1 : K), (-(8 : K) * (v₃ : K) * c₁)]⟩,
       ⟨2, 0, [(((-(2 : K) * c₁)) / (c₂)), ((((16 : K) * (v₁ : K) * c₁ * c₁ + (16 : K) * c₁ * c₁)) / (c₂))]⟩,
       ⟨2, 0, [(4 : K), ((16 : K) * (v₁ : K) * c₁ - (48 : K) * (v₃ : K) * c₁ + (16 : K) * c₁)]⟩,
       ⟨2, 1, [((((8 : K) * c₁)) / (c₂)), ((((32 : K) * (v₁ : K) * c₁ * c₁ - (96 : K) * (v₃ : K) * c₁ * c₁ + (32 : K) * c₁ * c₁)) / (c₂))]⟩,
       ⟨2, 1, [(((-(8 : K) * c₁ * c₁)) / (c₂ * c₂)), (((-(64 : K) * (v₁ : K) * c₁ * c₁ * c₁)) / (c₂ * c₂))]⟩,
       ⟨2, 1, [(((-(8 : K) * c₁)) / (c₂)), (((-(64 : K) * (v₁ : K) * c₁ * c₁)) / (c₂))]⟩,
       ⟨2, 2, [((((2 : K) * c₁ * c₁)) / (c₂ * c₂)), (((-(16 : K) * (v₃ : K) * c₁ * c₁ * c₁)) / (c₂ * c₂))]⟩,
       ⟨2, 3, [((((2 : K) * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂)), (((-(16 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ - (16 : K) * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂))]⟩,
       ⟨1, 2, [((((2 : K) * c₁ * c₁)) / (c₂ * c₂))]⟩,
       ⟨2, 4, [((((16 : K) * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂ * c₂)), (((-(128 : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨2, 4, [((((32 : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂ * c₂ * c₂)), ((((256 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (256 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨2, 4, [((((160 : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂ * c₂ * c₂)), ((((1280 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (2560 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨2, 5, [(((-(32 : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂ * c₂ * c₂)), ((((256 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨2, 4, [((((32 : K) * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂ * c₂)), ((((256 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (256 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨2, 4, [((((32 : K) * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂ * c₂)), ((((256 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (256 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨2, 0, [(-(5 : K)), ((40 : K) * (v₃ : K) * c₁)]⟩,
       ⟨2, 1, [(1 : K), (-(8 : K) * (v₁ : K) * c₁ + (8 : K) * (v₃ : K) * c₁ - (8 : K) * c₁)]⟩,
       ⟨2, 0, [(((-c₂)) / (c₁))]⟩,
       ⟨2, 0, [(((-(1 : K))) / ((5 : K))), (((-(8 : K) * (v₃ : K) * c₁)) / ((5 : K)))]⟩,
       ⟨2, -1, [(1 : K), ((8 : K) * (v₁ : K) * c₁ - (8 : K) * (v₃ : K) * c₁ + (8 : K) * c₁)]⟩,
       ⟨2, 0, [(((-c₁)) / (c₂))]⟩,
       ⟨⟨2, 0, [(((-(6 : K))) / ((5 : K))), (((-(48 : K) * (v₃ : K) * c₁)) / ((5 : K)))]⟩, ⟨2, 0, [((6 : K) * c₁), ((48 : K) * (v₁ : K) * c₁ * c₁ - (48 : K) * (v₃ : K) * c₁ * c₁ + (48 : K) * c₁ * c₁)]⟩, ⟨2, 0, [(((2 : K)) / ((5 : K) * c₂)), ((((16 : K) * (v₃ : K) * c₁ - (16 : K) * c₁)) / ((5 : K) * c₂))]⟩, ⟨2, 0, [(((-(2 : K) * c₁)) / (c₂)), (((-(16 : K) * (v₁ : K) * c₁ * c₁ + (16 : K) * (v₃ : K) * c₁ * c₁ - (16 : K) * c₁ * c₁)) / (c₂))]⟩⟩,
       ⟨⟨2, 0, [(-(5 : K)), ((40 : K) * (v₃ : K) * c₁)]⟩, ⟨2, -1, [(((-(5 : K) * c₂)) / ((8 : K))), ((5 : K) * (v₃ : K) * c₁ * c₂ - (5 : K) * c₁ * c₂)]⟩, ⟨2, 1, [(((-(8 : K) * c₁)) / (c₂ * c₂))]⟩, ⟨2, 0, [(((-c₁)) / (c₂))]⟩⟩,
       ⟨⟨1, 1, [(1 : K)]⟩, ⟨1, 2, [((2 : K) * c₁)]⟩, ⟨1, 1, [(((-(1 : K))) / (c₂))]⟩, ⟨1, 2, [(((-(2 : K) * c₁)) / (c₂))]⟩⟩⟩ := by
  dsimp (config := { zeta := true, beta := true, iota := true, proj := true }) only [B1StepStgCond]
  try generalize h__d2 : ((c₂ * (v₃ : K)) + s) = d__2 at *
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
private theorem c2a_pos_lt_L1_cond {K : Type u} [Field K] [CharZero K]
    (v₁ v₂ v₃ : ℤ) {c₁ c₂ s : K}
    (hc1 : c₁ ≠ 0) (hc2 : c₂ ≠ 0) (hs : s ≠ 0)
    (hv1 : 0 ≤ v₁)
    (hv2 : v₂ = v₁)
    (hv3p : 0 < v₃)
    (hv3le : v₃ ≤ v₁)
    (hcmp : v₁ - 2 * v₃ + 1 < 0)
    (hv_nz1 : (v₃ : K) ≠ 0)
    (hs_nz1 : ((c₂ * (v₃ : K)) + s) ≠ 0) :
    B1StepStgCond ⟨.XE (.TL), .XR, .XE (.TL), .XL, .XL, .XE (.TR), .XL, .XE (.TE 0), .XR, .XL, .XE (.TE 0), .XL, .XE (.TE 0), .XL, .XL, .XL⟩ (v₁) (v₁) (v₃) c₁ c₂
      ⟨(v₁ - v₂ - v₃), (3 * v₁ - 2 * v₂ - v₃ + 1), (-v₂), (2 * v₁ - 2 * v₂)⟩ ⟨(-v₃), 0, (-v₁), (-v₁ + v₃ - 1)⟩ ⟨(-v₃), 0, (-v₁), (-v₁ + v₃ - 1)⟩
      ⟨⟨2, 0, [(((-(6 : K))) / ((5 : K))), (((-(48 : K) * (v₃ : K) * c₁)) / ((5 : K)))]⟩, ⟨2, 0, [((6 : K) * c₁), ((48 : K) * (v₁ : K) * c₁ * c₁ - (48 : K) * (v₃ : K) * c₁ * c₁ + (48 : K) * c₁ * c₁)]⟩, ⟨2, 0, [(((2 : K)) / ((5 : K) * c₂)), ((((16 : K) * (v₃ : K) * c₁ - (16 : K) * c₁)) / ((5 : K) * c₂))]⟩, ⟨2, 0, [(((-(2 : K) * c₁)) / (c₂)), (((-(16 : K) * (v₁ : K) * c₁ * c₁ + (16 : K) * (v₃ : K) * c₁ * c₁ - (16 : K) * c₁ * c₁)) / (c₂))]⟩⟩
      ⟨⟨2, 0, [(-(4 : K))]⟩, ⟨2, 1, [(((-(4 : K) * c₁)) / ((3 : K)))]⟩, ⟨4, 0, [(((3 : K)) / (c₂))]⟩, ⟨4, 1, [((c₁) / (c₂))]⟩⟩
      ⟨⟨2, 0, [(-(2 : K))]⟩, ⟨2, 1, [(-(6 : K) * c₁)]⟩, ⟨4, 0, [(((1 : K)) / (c₂))]⟩, ⟨4, 1, [((((3 : K) * c₁)) / (c₂))]⟩⟩
      ⟨(v₁ - v₂ - v₃), (3 * v₁ - 2 * v₂ - v₃ + 1), (-v₂), (2 * v₁ - 2 * v₂)⟩ ⟨(-v₃), (2 * v₁ - v₃ + 2), (-v₁ - v₂ - 1), (v₁ - v₂)⟩ ⟨(-v₃), (-3 * v₁ + 2 * v₂ + v₃ - 1), (-v₂), (-3 * v₁ + v₂ + 2 * v₃ - 2)⟩
      ⟨⟨2, 0, [((((12 : K) * c₁)) / ((5 : K) * c₂)), ((((96 : K) * (v₁ : K) * c₁ * c₁ + (96 : K) * c₁ * c₁)) / ((5 : K) * c₂))]⟩,
       ⟨2, 1, [(((-(4 : K) * c₁)) / (c₂))]⟩,
       ⟨2, 1, [(((-(6 : K) * c₁)) / (c₂))]⟩,
       ⟨2, 0, [(((24 : K)) / ((5 : K))), ((((192 : K) * (v₃ : K) * c₁)) / ((5 : K)))]⟩,
       ⟨2, 0, [(((-(4 : K))) / ((5 : K) * c₂)), (((-(32 : K) * (v₃ : K) * c₁ + (140 : K) * c₁)) / ((5 : K) * c₂))]⟩,
       ⟨2, 1, [(((-(54 : K) * c₁)) / ((5 : K) * c₂ * c₂)), (((-(432 : K) * (v₃ : K) * c₁ * c₁)) / ((5 : K) * c₂ * c₂))]⟩,
       ⟨2, 0, [(((-(2 : K) * c₁)) / (c₂ * c₂)), (((-(16 : K) * (v₁ : K) * c₁ * c₁ + (16 : K) * (v₃ : K) * c₁ * c₁ + (38 : K) * c₁ * c₁)) / (c₂ * c₂))]⟩,
       ⟨2, 2, [((((3 : K) * c₁ * c₁)) / (c₂ * c₂))]⟩,
       ⟨2, 0, [((((96 : K) * c₁)) / ((5 : K) * c₂)), ((((768 : K) * (v₁ : K) * c₁ * c₁ + (768 : K) * c₁ * c₁)) / ((5 : K) * c₂))]⟩,
       ⟨2, 2, [((((12 : K) * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂)), ((((96 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ - (96 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ + (96 : K) * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂))]⟩,
       ⟨2, 2, [(((-(72 : K) * c₁ * c₁ * c₁)) / (c₂ * c₂)), (((-(576 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ + (576 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ - (576 : K) * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂))]⟩,
       ⟨2, 2, [(((-(144 : K) * c₁ * c₁)) / ((5 : K) * c₂)), (((-(1152 : K) * (v₃ : K) * c₁ * c₁ * c₁)) / ((5 : K) * c₂))]⟩,
       ⟨2, 1, [((((16 : K) * c₁ * c₁)) / ((3 : K) * c₂)), ((((128 : K) * (v₁ : K) * c₁ * c₁ * c₁ - (128 : K) * (v₃ : K) * c₁ * c₁ * c₁ + (560 : K) * c₁ * c₁ * c₁)) / ((3 : K) * c₂))]⟩,
       ⟨2, 2, [((((288 : K) * c₁ * c₁ * c₁)) / ((5 : K) * c₂ * c₂ * c₂)), ((((2304 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ + (2304 : K) * c₁ * c₁ * c₁ * c₁)) / ((5 : K) * c₂ * c₂ * c₂))]⟩,
       ⟨2, 0, [(-(24 : K) * c₁), (-(192 : K) * (v₁ : K) * c₁ * c₁ + (192 : K) * (v₃ : K) * c₁ * c₁ - (192 : K) * c₁ * c₁)]⟩,
       ⟨2, 0, [((((4 : K) * c₁)) / (c₂)), ((((32 : K) * (v₁ : K) * c₁ * c₁ - (32 : K) * (v₃ : K) * c₁ * c₁ + (32 : K) * c₁ * c₁)) / (c₂))]⟩,
       ⟨2, -1, [(((-(5 : K) * c₂ * c₂)) / ((54 : K) * c₁)), ((((40 : K) * (v₃ : K) * c₂ * c₂ - (135 : K) * c₂ * c₂)) / ((54 : K)))]⟩,
       ⟨2, 2, [(((-(3 : K) * c₁)) / ((2 : K))), ((12 : K) * (v₁ : K) * c₁ * c₁ - (12 : K) * (v₃ : K) * c₁ * c₁ + (12 : K) * c₁ * c₁)]⟩,
       ⟨2, 0, [(1 : K), (-(35 : K) * c₁)]⟩,
       ⟨2, 0, [(1 : K), ((27 : K) * c₁)]⟩,
       ⟨2, 0, [(1 : K), (-(27 : K) * c₁)]⟩,
       ⟨2, 0, [c₁, (-(35 : K) * (v₁ : K) * c₁ * c₁)]⟩,
       ⟨2, 0, [c₂, (-(35 : K) * (v₁ : K) * c₁ * c₂)]⟩,
       ⟨2, 0, [(1 : K), (-(35 : K) * (v₃ : K) * c₁)]⟩,
       ⟨2, 0, [c₁, ((27 : K) * (v₁ : K) * c₁ * c₁)]⟩,
       ⟨2, 0, [c₂, ((27 : K) * (v₁ : K) * c₁ * c₂)]⟩,
       ⟨1, 0, [(1 : K)]⟩,
       ⟨1, 0, [c₁]⟩,
       ⟨2, 0, [c₂, (-(27 : K) * (v₁ : K) * c₁ * c₂)]⟩,
       ⟨2, 0, [(1 : K), (-(27 : K) * (v₃ : K) * c₁)]⟩,
       ⟨2, 0, [(((-(4 : K) * c₁)) / ((5 : K) * c₂)), ((((140 : K) * (v₁ : K) * c₁ * c₁ - (32 : K) * (v₃ : K) * c₁ * c₁ + (140 : K) * c₁ * c₁)) / ((5 : K) * c₂))]⟩,
       ⟨2, 0, [(4 : K), ((28 : K) * (v₁ : K) * c₁ - (136 : K) * (v₃ : K) * c₁ + (28 : K) * c₁)]⟩,
       ⟨2, 0, [(((-(16 : K) * c₁)) / (c₂)), (((-(240 : K) * (v₁ : K) * c₁ * c₁ + (672 : K) * (v₃ : K) * c₁ * c₁ - (240 : K) * c₁ * c₁)) / (c₂))]⟩,
       ⟨2, 1, [(((-(54 : K) * c₁ * c₁)) / ((5 : K) * c₂ * c₂)), (((-(1458 : K) * (v₁ : K) * c₁ * c₁ * c₁ - (432 : K) * (v₃ : K) * c₁ * c₁ * c₁)) / ((5 : K) * c₂ * c₂))]⟩,
       ⟨2, 1, [(((-(54 : K) * c₁)) / ((5 : K) * c₂)), (((-(1458 : K) * (v₁ : K) * c₁ * c₁ - (432 : K) * (v₃ : K) * c₁ * c₁)) / ((5 : K) * c₂))]⟩,
       ⟨2, 2, [((((3 : K) * c₁ * c₁)) / (c₂ * c₂)), (((-(81 : K) * (v₃ : K) * c₁ * c₁ * c₁)) / (c₂ * c₂))]⟩,
       ⟨2, 2, [(((-(6 : K) * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂)), ((((114 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ + (48 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ + (114 : K) * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂))]⟩,
       ⟨2, 2, [((((3 : K) * c₁ * c₁)) / (c₂ * c₂))]⟩,
       ⟨2, 3, [(((-(486 : K) * c₁ * c₁ * c₁ * c₁)) / ((5 : K) * c₂ * c₂ * c₂ * c₂)), (((-(6966 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (1296 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (6156 : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / ((5 : K) * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨2, 3, [(((-(648 : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / ((5 : K) * c₂ * c₂ * c₂ * c₂ * c₂)), (((-(22680 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (17496 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (5184 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / ((5 : K) * c₂ * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨2, 3, [(((-(14904 : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / ((25 : K) * c₂ * c₂ * c₂ * c₂ * c₂)), (((-(504144 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (769824 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (101736 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / ((25 : K) * c₂ * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 3, [(((-(1944 : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / ((5 : K) * c₂ * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨2, 3, [(((-(648 : K) * c₁ * c₁ * c₁ * c₁)) / ((5 : K) * c₂ * c₂ * c₂ * c₂)), (((-(22680 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (17496 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (5184 : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / ((5 : K) * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨2, 3, [(((-(648 : K) * c₁ * c₁ * c₁ * c₁)) / ((5 : K) * c₂ * c₂ * c₂ * c₂)), (((-(22680 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (17496 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (5184 : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / ((5 : K) * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨2, 0, [(((-(23 : K))) / ((5 : K))), ((((27 : K) * (v₁ : K) * c₁ + (567 : K) * (v₃ : K) * c₁ + (27 : K) * c₁)) / ((5 : K)))]⟩,
       ⟨1, 0, [(-(3 : K))]⟩,
       ⟨2, 0, [(((-c₂)) / (c₁))]⟩,
       ⟨1, 0, [(((-(5 : K))) / ((23 : K)))]⟩,
       ⟨1, 0, [(((-(1 : K))) / ((3 : K)))]⟩,
       ⟨2, 0, [(((-c₁)) / (c₂))]⟩,
       ⟨⟨1, 0, [(((-(24 : K))) / ((23 : K)))]⟩, ⟨1, 0, [((8 : K) * c₁)]⟩, ⟨1, 0, [(((4 : K)) / ((23 : K) * c₂))]⟩, ⟨1, 0, [(((-(4 : K) * c₁)) / ((3 : K) * c₂))]⟩⟩,
       ⟨⟨2, 0, [(((-(23 : K))) / ((5 : K))), ((((27 : K) * (v₁ : K) * c₁ + (567 : K) * (v₃ : K) * c₁ + (27 : K) * c₁)) / ((5 : K)))]⟩, ⟨2, -1, [(((-(23 : K) * c₂)) / ((54 : K))), ((((27 : K) * (v₁ : K) * c₁ * c₂ + (751 : K) * (v₃ : K) * c₁ * c₂ - (594 : K) * c₁ * c₂)) / ((54 : K)))]⟩, ⟨2, 1, [(((-(54 : K) * c₁)) / ((5 : K) * c₂ * c₂)), (((-(432 : K) * (v₃ : K) * c₁ * c₁)) / ((5 : K) * c₂ * c₂))]⟩, ⟨2, 0, [(((-c₁)) / (c₂))]⟩⟩,
       ⟨⟨1, 0, [(-(3 : K))]⟩, ⟨1, 2, [((((9 : K) * c₁)) / ((2 : K)))]⟩, ⟨1, 0, [(((2 : K)) / (c₂))]⟩, ⟨1, 2, [(((-(3 : K) * c₁)) / (c₂))]⟩⟩⟩ := by
  dsimp (config := { zeta := true, beta := true, iota := true, proj := true }) only [B1StepStgCond]
  try generalize h__d2 : ((c₂ * (v₃ : K)) + s) = d__2 at *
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
private theorem c2a_pos_lt_L2_cond {K : Type u} [Field K] [CharZero K]
    (v₁ v₂ v₃ : ℤ) {c₁ c₂ s : K}
    (hc1 : c₁ ≠ 0) (hc2 : c₂ ≠ 0) (hs : s ≠ 0)
    (hv1 : 0 ≤ v₁)
    (hv2 : v₂ = v₁)
    (hv3p : 0 < v₃)
    (hv3le : v₃ ≤ v₁)
    (hcmp : v₁ - 2 * v₃ + 1 < 0)
    (hv_nz1 : (v₃ : K) ≠ 0)
    (hs_nz1 : ((c₂ * (v₃ : K)) + s) ≠ 0) :
    B1StepStgCond ⟨.XE (.TL), .XR, .XE (.TL), .XL, .XL, .XE (.TR), .XL, .XL, .XR, .XL, .XR, .XL, .XE (.TE 1), .XL, .XE (.TR), .XE (.TE 1)⟩ (v₁) (v₁) (v₃) c₁ c₂
      ⟨(-v₁ + v₂ - v₃), (2 * v₁ - v₃ + 2), (-2 * v₁ - 1), (v₁ - v₂)⟩ ⟨(-v₃), (2 * v₁ - v₃ + 2), (-v₁ - v₂ - 1), (v₁ - v₂)⟩ ⟨(-v₃), 0, 1, v₃⟩
      ⟨⟨2, 0, [(-(5 : K)), ((40 : K) * (v₃ : K) * c₁)]⟩, ⟨2, -1, [(((-(5 : K) * c₂)) / ((8 : K))), ((5 : K) * (v₃ : K) * c₁ * c₂ - (5 : K) * c₁ * c₂)]⟩, ⟨2, 1, [(((-(8 : K) * c₁)) / (c₂ * c₂))]⟩, ⟨2, 0, [(((-c₁)) / (c₂))]⟩⟩
      ⟨⟨2, 0, [(((-(23 : K))) / ((5 : K))), ((((27 : K) * (v₁ : K) * c₁ + (567 : K) * (v₃ : K) * c₁ + (27 : K) * c₁)) / ((5 : K)))]⟩, ⟨2, -1, [(((-(23 : K) * c₂)) / ((54 : K))), ((((27 : K) * (v₁ : K) * c₁ * c₂ + (751 : K) * (v₃ : K) * c₁ * c₂ - (594 : K) * c₁ * c₂)) / ((54 : K)))]⟩, ⟨2, 1, [(((-(54 : K) * c₁)) / ((5 : K) * c₂ * c₂)), (((-(432 : K) * (v₃ : K) * c₁ * c₁)) / ((5 : K) * c₂ * c₂))]⟩, ⟨2, 0, [(((-c₁)) / (c₂))]⟩⟩
      ⟨⟨2, 0, [(-(1 : K))]⟩, ⟨2, 1, [(((-(3 : K) * c₁)) / (s))]⟩, ⟨4, 0, [((s) / (c₂))]⟩, ⟨4, 1, [((((3 : K) * c₁)) / (c₂))]⟩⟩
      ⟨(v₁ - v₃ + 1), (2 * v₁ - v₃ + 2), (-v₂), (v₁ - v₂)⟩ ⟨(-2 * v₁ + v₂ - v₃ - 1), (v₁ - v₃ + 1), (-2 * v₁ - 1), (v₁ - v₂)⟩ ⟨(-v₃), 0, 1, v₃⟩
      ⟨⟨2, 0, [((((5 : K) * c₁)) / (c₂)), (((-(40 : K) * (v₃ : K) * c₁ * c₁)) / (c₂))]⟩,
       ⟨2, 0, [((((23 : K) * c₁)) / ((5 : K) * c₂)), (((-(27 : K) * (v₁ : K) * c₁ * c₁ - (567 : K) * (v₃ : K) * c₁ * c₁ - (27 : K) * c₁ * c₁)) / ((5 : K) * c₂))]⟩,
       ⟨2, 1, [(((-(3 : K) * c₁)) / (c₂))]⟩,
       ⟨2, 0, [(23 : K), (-(27 : K) * (v₁ : K) * c₁ - (751 : K) * (v₃ : K) * c₁ - (27 : K) * c₁)]⟩,
       ⟨2, 1, [((((8 : K) * c₁)) / (c₂ * c₂)), (((-(162 : K) * c₁ * c₁)) / (s * c₂ * c₂))]⟩,
       ⟨2, 2, [((((162 : K) * c₁ * c₁)) / (c₂ * c₂ * c₂))]⟩,
       ⟨2, 0, [(((-c₁ * s)) / (c₂ * c₂)), ((((81 : K) * c₁ * c₁)) / ((4 : K) * c₂ * c₂))]⟩,
       ⟨2, 1, [(((-(3 : K) * c₁ * c₁)) / (c₂ * c₂))]⟩,
       ⟨2, 0, [((((23 : K) * c₁)) / (c₂)), (((-(27 : K) * (v₁ : K) * c₁ * c₁ - (751 : K) * (v₃ : K) * c₁ * c₁ - (27 : K) * c₁ * c₁)) / (c₂))]⟩,
       ⟨2, 1, [(((-(3 : K) * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂))]⟩,
       ⟨2, 0, [(((-(69 : K) * c₁ * c₁)) / ((8 : K) * c₂)), ((((81 : K) * (v₁ : K) * c₁ * c₁ * c₁ + (2253 : K) * (v₃ : K) * c₁ * c₁ * c₁ - (471 : K) * c₁ * c₁ * c₁)) / ((8 : K) * c₂))]⟩,
       ⟨2, 1, [((((69 : K) * c₁ * c₁)) / (c₂ * s)), (((-(81 : K) * (v₁ : K) * c₁ * c₁ * c₁ - (2253 : K) * (v₃ : K) * c₁ * c₁ * c₁ - (81 : K) * c₁ * c₁ * c₁)) / (c₂ * s))]⟩,
       ⟨2, -1, [((((23 : K) * c₁)) / ((54 : K))), (((-(108 : K) * (v₁ : K) * c₁ * c₁ * s - (3004 : K) * (v₃ : K) * c₁ * c₁ * s + (2376 : K) * c₁ * c₁ * s + (1863 : K) * c₁ * c₁)) / ((216 : K) * s))]⟩,
       ⟨2, 1, [(((-(69 : K) * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂)), ((((81 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ + (2253 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ + (81 : K) * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂))]⟩,
       ⟨2, -1, [((((23 : K) * c₂)) / ((8 : K))), (((-(27 : K) * (v₁ : K) * c₁ * c₂ - (751 : K) * (v₃ : K) * c₁ * c₂ + (157 : K) * c₁ * c₂)) / ((8 : K)))]⟩,
       ⟨2, 0, [((c₁) / (c₂))]⟩,
       ⟨2, -2, [(((c₂ * c₂ * c₂)) / ((162 : K) * c₁ * c₁)), ((((4 : K) * c₂ * c₂ * c₂ * s + (3 : K) * c₂ * c₂ * c₂)) / ((24 : K) * c₁ * s))]⟩,
       ⟨2, 1, [((((3 : K) * c₁)) / (s))]⟩,
       ⟨2, 0, [(1 : K), ((((32 : K) * c₁ * s - (81 : K) * c₁)) / ((4 : K) * s))]⟩,
       ⟨2, 0, [(1 : K), ((((108 : K) * c₁ * s + (81 : K) * c₁)) / ((4 : K) * s))]⟩,
       ⟨2, 0, [(1 : K), (((-(81 : K) * c₁)) / ((4 : K) * s))]⟩,
       ⟨2, 0, [c₁, ((((32 : K) * (v₁ : K) * c₁ * c₁ * s - (81 : K) * (v₁ : K) * c₁ * c₁)) / ((4 : K) * s))]⟩,
       ⟨2, 0, [c₂, ((((32 : K) * (v₁ : K) * c₁ * c₂ * s - (81 : K) * (v₁ : K) * c₁ * c₂)) / ((4 : K) * s))]⟩,
       ⟨1, 0, [(1 : K)]⟩,
       ⟨2, 0, [c₁, ((((108 : K) * (v₁ : K) * c₁ * c₁ * s + (81 : K) * (v₁ : K) * c₁ * c₁)) / ((4 : K) * s))]⟩,
       ⟨1, 0, [c₂]⟩,
       ⟨2, 0, [(1 : K), ((((108 : K) * (v₃ : K) * c₁ * s + (81 : K) * (v₃ : K) * c₁)) / ((4 : K) * s))]⟩,
       ⟨1, 0, [c₁]⟩,
       ⟨1, 0, [c₂]⟩,
       ⟨2, 0, [(1 : K), (((-(81 : K) * (v₃ : K) * c₁)) / ((4 : K) * s))]⟩,
       ⟨2, 1, [((((8 : K) * c₁ * c₁)) / (c₂ * c₂)), ((((64 : K) * (v₁ : K) * c₁ * c₁ * c₁ * s - (162 : K) * (v₁ : K) * c₁ * c₁ * c₁ - (162 : K) * c₁ * c₁ * c₁)) / (s * c₂ * c₂))]⟩,
       ⟨2, 1, [((((8 : K) * c₁)) / (c₂)), ((((64 : K) * (v₁ : K) * c₁ * c₁ * s - (162 : K) * (v₁ : K) * c₁ * c₁ - (162 : K) * c₁ * c₁)) / (c₂ * s))]⟩,
       ⟨2, 1, [(((-(8 : K) * c₁ * c₁)) / (c₂ * c₂)), (((-(64 : K) * (v₁ : K) * c₁ * c₁ * c₁ * s + (162 : K) * (v₁ : K) * c₁ * c₁ * c₁ + (162 : K) * c₁ * c₁ * c₁)) / (s * c₂ * c₂))]⟩,
       ⟨2, 2, [((((162 : K) * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂)), ((((8748 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * s + (6561 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁)) / ((2 : K) * s * c₂ * c₂ * c₂))]⟩,
       ⟨1, 2, [((((162 : K) * c₁ * c₁)) / (c₂ * c₂))]⟩,
       ⟨2, 1, [(((-(3 : K) * c₁ * c₁)) / (c₂ * c₂)), ((((243 : K) * (v₃ : K) * c₁ * c₁ * c₁)) / ((4 : K) * s * c₂ * c₂))]⟩,
       ⟨1, 1, [((((3 : K) * c₁ * c₁ * c₁ * s)) / (c₂ * c₂ * c₂))]⟩,
       ⟨2, 1, [(((-(3 : K) * c₁ * c₁)) / (c₂ * c₂))]⟩,
       ⟨2, 3, [(((-(486 : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂ * c₂ * c₂)), (((-(26244 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s - (19683 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / ((2 : K) * s * c₂ * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 3, [(((-(486 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 5, [((((78732 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / (s * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 3, [(((-(486 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨2, 2, [(((-(24 : K) * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂ * c₂)), (((-(192 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ * s + (486 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ - (648 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ * s - (486 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ + (486 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ - (486 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s)) / (s * c₂ * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 3, [(((-(486 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ - (486 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s)) / (s * c₂ * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 2, [((((162 : K) * (v₃ : K) * c₁ * c₁)) / (c₂ * s))]⟩,
       ⟨1, 0, [(-(1 : K))]⟩,
       ⟨1, 0, [(((-(v₃ : K) * c₂ * c₂ - c₂ * s)) / (c₁ * s))]⟩,
       ⟨1, -2, [(((c₂ * s)) / ((162 : K) * (v₃ : K) * c₁ * c₁))]⟩,
       ⟨1, 0, [(-(1 : K))]⟩,
       ⟨1, 0, [(((-c₁ * s)) / (c₂ * ((c₂ * (v₃ : K)) + s)))]⟩,
       ⟨⟨1, -2, [((((23 : K) * c₂ * s)) / ((162 : K) * (v₃ : K) * c₁ * c₁))]⟩, ⟨1, -1, [(((-(23 : K) * c₂)) / ((8 : K)))]⟩, ⟨1, -1, [((((4 : K) * s)) / ((81 : K) * c₁ * c₂ * (v₃ : K)))]⟩, ⟨1, 0, [(((-c₁)) / (c₂))]⟩⟩,
       ⟨⟨1, 2, [((((162 : K) * (v₃ : K) * c₁ * c₁)) / (c₂ * s))]⟩, ⟨1, 0, [(((-(v₃ : K) * c₁ * c₂)) / (((c₂ * (v₃ : K)) + s)))]⟩, ⟨1, 2, [((((162 : K) * c₁ * c₁)) / (c₂ * c₂ * c₂))]⟩, ⟨1, 0, [(((-c₁ * s)) / (c₂ * ((c₂ * (v₃ : K)) + s)))]⟩⟩,
       ⟨⟨1, 0, [(-(1 : K))]⟩, ⟨1, 1, [(((-(3 : K) * c₁)) / (s))]⟩, ⟨1, 0, [((((v₃ : K) * c₂ + s)) / (c₂))]⟩, ⟨1, 1, [((((3 : K) * (v₃ : K) * c₁ * c₂ + (3 : K) * c₁ * s)) / (c₂ * s))]⟩⟩⟩ := by
  dsimp (config := { zeta := true, beta := true, iota := true, proj := true }) only [B1StepStgCond]
  try generalize h__d2 : ((c₂ * (v₃ : K)) + s) = d__2 at *
  refine ⟨⟨by omega, by omega, by omega, by omega, by omega, by omega,
      by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
      by omega, by omega, by omega, by omega⟩,
     ⟨by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero ((by norm_num : (8 : K) ≠ 0)) hc1) (mul_ne_zero (hc2) hc2))⟩, by b1_jp,
      (by b1_om), by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-1 : K) ≠ 0)) hc1) hs) (mul_ne_zero (hc2) hc2))⟩, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero ((by norm_num : (23 : K) ≠ 0)) hc1) ((by norm_num : (54 : K) ≠ 0)))⟩, by b1_jp,
      (by b1_om), by b1_jp⟩,
     ⟨⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-69 : K) ≠ 0)) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-69 : K) ≠ 0)) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-69 : K) ≠ 0)) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero ((by norm_num : (23 : K) ≠ 0)) hc1) (hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero ((by norm_num : (23 : K) ≠ 0)) hc1) (hc2)), by b1_om, by b1_om, by b1_eq⟩,
      by b1_jp,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-3 : K) ≠ 0)) hc1) hc1) (mul_ne_zero (hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩⟩,
     ⟨by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev⟩,
     ⟨by b1_jp, (by b1_om), by b1_jp, by b1_jp,
      by b1_jp, (by b1_om), by b1_jp,
      by b1_jp, by b1_jp, (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_zto, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (78732 : K) ≠ 0)) hv_nz1) hc1) hc1) hc1) hc1) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hs) hc2) hc2) hc2) hc2) hc2) hc2) hc2))⟩, by b1_jp,
      (by b1_om), by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-24 : K) ≠ 0)) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2) hc2))⟩, by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_zto, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-486 : K) ≠ 0)) hc1) hc1) hc1) hc1) hc1) hs_nz1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hs) hc2) hc2) hc2) hc2) hc2))⟩, by b1_jp⟩,
     ⟨⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (486 : K) ≠ 0)) hc1) hc1) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (486 : K) ≠ 0)) hc1) hc1) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (486 : K) ≠ 0)) hc1) hc1) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (162 : K) ≠ 0)) hv_nz1) hc1) hc1) (mul_ne_zero (hc2) hs)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (by norm_num : (-1 : K) ≠ 0), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-1 : K) ≠ 0)) hc2) hs_nz1) (mul_ne_zero (hc1) hs)), by b1_om, by b1_om, by b1_eq⟩,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp⟩⟩

set_option linter.unusedVariables false in
set_option maxHeartbeats 2400000 in
private theorem c2a_pos_lt_L3_cond {K : Type u} [Field K] [CharZero K]
    (v₁ v₂ v₃ : ℤ) {c₁ c₂ s : K}
    (hc1 : c₁ ≠ 0) (hc2 : c₂ ≠ 0) (hs : s ≠ 0)
    (hv1 : 0 ≤ v₁)
    (hv2 : v₂ = v₁)
    (hv3p : 0 < v₃)
    (hv3le : v₃ ≤ v₁)
    (hcmp : v₁ - 2 * v₃ + 1 < 0)
    (hv_nz1 : (v₃ : K) ≠ 0)
    (hs_nz1 : ((c₂ * (v₃ : K)) + s) ≠ 0) :
    B1StepStgCond ⟨.XE (.TL), .XR, .XE (.TL), .XL, .XL, .XE (.TR), .XL, .XE (.TE 0), .XR, .XL, .XR, .XL, .XL, .XL, .XL, .XE (.TR)⟩ (v₁) (v₁) (v₃) c₁ c₂
      ⟨(-3 * v₁ + 2 * v₂ - 1), (-3 * v₁ + 2 * v₂ + v₃ - 1), (-3 * v₁ + v₂ + v₃ - 1), (-3 * v₁ + v₂ + 2 * v₃ - 2)⟩ ⟨(-v₃), (-3 * v₁ + 2 * v₂ + v₃ - 1), (-v₂), (-3 * v₁ + v₂ + 2 * v₃ - 2)⟩ ⟨(-v₃), 0, 1, v₃⟩
      ⟨⟨1, 1, [(1 : K)]⟩, ⟨1, 2, [((2 : K) * c₁)]⟩, ⟨1, 1, [(((-(1 : K))) / (c₂))]⟩, ⟨1, 2, [(((-(2 : K) * c₁)) / (c₂))]⟩⟩
      ⟨⟨1, 0, [(-(3 : K))]⟩, ⟨1, 2, [((((9 : K) * c₁)) / ((2 : K)))]⟩, ⟨1, 0, [(((2 : K)) / (c₂))]⟩, ⟨1, 2, [(((-(3 : K) * c₁)) / (c₂))]⟩⟩
      ⟨⟨1, 0, [(-(1 : K))]⟩, ⟨1, 1, [(((-(3 : K) * c₁)) / (s))]⟩, ⟨1, 0, [((((v₃ : K) * c₂ + s)) / (c₂))]⟩, ⟨1, 1, [((((3 : K) * (v₃ : K) * c₁ * c₂ + (3 : K) * c₁ * s)) / (c₂ * s))]⟩⟩
      ⟨(-v₃), (-3 * v₁ + 2 * v₂ + v₃ - 1), (-v₂), (-3 * v₁ + v₂ + 2 * v₃ - 2)⟩ ⟨(-3 * v₁ + 2 * v₂ - 1), (v₁ - v₃ + 1), (-3 * v₁ + v₂ + v₃ - 1), (v₁ - v₂)⟩ ⟨(-v₃), 0, (-4 * v₁ + 2 * v₂ + 2 * v₃ - 1), (-4 * v₁ + 2 * v₂ + 3 * v₃ - 2)⟩
      ⟨⟨1, 3, [(((-(2 : K) * c₁)) / (c₂))]⟩,
       ⟨1, 2, [((((9 : K) * c₁)) / (c₂))]⟩,
       ⟨1, 1, [(((-(3 : K) * (v₃ : K) * c₁ * c₂ - (3 : K) * c₁ * s)) / (c₂ * s))]⟩,
       ⟨1, 1, [(-(3 : K))]⟩,
       ⟨1, 1, [(((1 : K)) / (c₂))]⟩,
       ⟨1, 2, [((((6 : K) * (v₃ : K) * c₁ * c₂ + (6 : K) * c₁ * s)) / (s * c₂ * c₂))]⟩,
       ⟨1, 2, [(((-(2 : K) * (v₃ : K) * c₁ * c₂ - (2 : K) * c₁ * s)) / (c₂ * c₂))]⟩,
       ⟨1, 3, [(((-(9 : K) * (v₃ : K) * c₁ * c₁ * c₂ - (9 : K) * c₁ * c₁ * s)) / (s * c₂ * c₂))]⟩,
       ⟨1, 3, [(((-(6 : K) * c₁)) / (c₂))]⟩,
       ⟨1, 5, [(((-(18 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₂ - (18 : K) * c₁ * c₁ * c₁ * s)) / (s * c₂ * c₂ * c₂))]⟩,
       ⟨1, 5, [((((54 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₂ + (54 : K) * c₁ * c₁ * c₁ * s)) / (s * c₂ * c₂))]⟩,
       ⟨1, 4, [(((-(27 : K) * c₁ * c₁)) / (c₂ * s))]⟩,
       ⟨1, 4, [(((-(9 : K) * c₁ * c₁)) / (c₂))]⟩,
       ⟨1, 6, [((((54 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₂ + (54 : K) * c₁ * c₁ * c₁ * s)) / (s * c₂ * c₂ * c₂))]⟩,
       ⟨1, 2, [(-(6 : K) * c₁)]⟩,
       ⟨1, 2, [((((2 : K) * c₁)) / (c₂))]⟩,
       ⟨1, -2, [(((c₂ * c₂ * s)) / ((6 : K) * c₁ * ((c₂ * (v₃ : K)) + s)))]⟩,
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
       ⟨1, 1, [((c₁) / (c₂))]⟩,
       ⟨1, 1, [(-(2 : K))]⟩,
       ⟨1, 3, [((((4 : K) * c₁)) / (c₂))]⟩,
       ⟨1, 2, [((((6 : K) * (v₃ : K) * c₁ * c₁ * c₂ + (6 : K) * c₁ * c₁ * s)) / (s * c₂ * c₂))]⟩,
       ⟨1, 2, [((((6 : K) * (v₃ : K) * c₁ * c₂ + (6 : K) * c₁ * s)) / (c₂ * s))]⟩,
       ⟨1, 3, [(((-(9 : K) * (v₃ : K) * c₁ * c₁ * c₂ - (9 : K) * c₁ * c₁ * s)) / (s * c₂ * c₂))]⟩,
       ⟨1, 5, [((((18 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₂ * c₂ + (36 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₂ * s + (18 : K) * c₁ * c₁ * c₁ * s * s)) / (s * c₂ * c₂ * c₂))]⟩,
       ⟨1, 3, [(((-(9 : K) * (v₃ : K) * c₁ * c₁ * c₂ - (9 : K) * c₁ * c₁ * s)) / (s * c₂ * c₂))]⟩,
       ⟨1, 5, [(((-(54 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₂ * c₂ - (108 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₂ * s - (54 : K) * c₁ * c₁ * c₁ * c₁ * s * s)) / (s * s * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 7, [(((-(108 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ * c₂ - (216 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ * s - (108 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s)) / (s * s * c₂ * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 8, [((((216 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ * c₂ + (432 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ * s + (216 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s)) / (s * s * c₂ * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 7, [(((-(108 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ * c₂ - (216 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ * s - (108 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s)) / (s * s * c₂ * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 7, [(((-(108 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₂ * c₂ - (216 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₂ * s - (108 : K) * c₁ * c₁ * c₁ * c₁ * s * s)) / (s * s * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 6, [(((-(36 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₂ - (36 : K) * c₁ * c₁ * c₁ * s)) / (s * c₂ * c₂ * c₂))]⟩,
       ⟨1, 1, [(2 : K)]⟩,
       ⟨1, 0, [(-(1 : K))]⟩,
       ⟨1, -1, [(((-c₂ * c₂ * s)) / ((3 : K) * c₁ * c₁ * ((c₂ * (v₃ : K)) + s)))]⟩,
       ⟨1, -1, [(((1 : K)) / ((2 : K)))]⟩,
       ⟨1, 0, [(-(1 : K))]⟩,
       ⟨1, 1, [(((-(3 : K) * (v₃ : K) * c₁ * c₁ * c₂ - (3 : K) * c₁ * c₁ * s)) / (s * c₂ * c₂))]⟩,
       ⟨⟨1, 0, [(((-(3 : K))) / ((2 : K)))]⟩, ⟨1, 2, [((6 : K) * c₁)]⟩, ⟨1, 0, [(((1 : K)) / ((2 : K) * c₂))]⟩, ⟨1, 2, [(((-(2 : K) * c₁)) / (c₂))]⟩⟩,
       ⟨⟨1, 1, [(2 : K)]⟩, ⟨1, 0, [(-c₁)]⟩, ⟨1, 2, [((((6 : K) * (v₃ : K) * c₁ * c₂ + (6 : K) * c₁ * s)) / (s * c₂ * c₂))]⟩, ⟨1, 1, [(((-(3 : K) * (v₃ : K) * c₁ * c₁ * c₂ - (3 : K) * c₁ * c₁ * s)) / (s * c₂ * c₂))]⟩⟩,
       ⟨⟨1, 0, [(-(1 : K))]⟩, ⟨1, 1, [(((-(9 : K) * c₁)) / ((2 : K) * s))]⟩, ⟨1, 1, [((((2 : K) * s)) / ((3 : K) * c₁))]⟩, ⟨1, 2, [(3 : K)]⟩⟩⟩ := by
  dsimp (config := { zeta := true, beta := true, iota := true, proj := true }) only [B1StepStgCond]
  try generalize h__d2 : ((c₂ * (v₃ : K)) + s) = d__2 at *
  refine ⟨⟨by omega, by omega, by omega, by omega, by omega, by omega,
      by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
      by omega, by omega, by omega, by omega⟩,
     ⟨by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero ((by norm_num : (1 : K) ≠ 0)) (hc2))⟩, by b1_jp,
      (by b1_om), by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-2 : K) ≠ 0)) hc1) hs_nz1) (mul_ne_zero (hc2) hc2))⟩, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-9 : K) ≠ 0)) hc1) hc1) (hc2))⟩, by b1_jp,
      (by b1_om), by b1_jp⟩,
     ⟨⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (54 : K) ≠ 0)) hc1) hc1) hc1) hs_nz1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (hs) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (54 : K) ≠ 0)) hc1) hc1) hc1) hs_nz1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (hs) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (54 : K) ≠ 0)) hc1) hc1) hc1) hs_nz1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (hs) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero ((by norm_num : (-6 : K) ≠ 0)) hc1) (hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero ((by norm_num : (-6 : K) ≠ 0)) hc1) (hc2)), by b1_om, by b1_om, by b1_eq⟩,
      by b1_jp,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-9 : K) ≠ 0)) hc1) hc1) hs_nz1) (mul_ne_zero (mul_ne_zero (hs) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩⟩,
     ⟨by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev⟩,
     ⟨by b1_jp, ⟨by b1_om, by b1_om, by b1_om, by b1_zto, by b1_nz_goal (by norm_num : (-2 : K) ≠ 0)⟩, by b1_jp, by b1_jp,
      by b1_jp, (by b1_om), by b1_jp,
      by b1_jp, by b1_jp, (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-36 : K) ≠ 0)) hc1) hc1) hc1) hs_nz1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (hs) hc2) hc2) hc2))⟩, by b1_jp⟩,
     ⟨⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (108 : K) ≠ 0)) hc1) hc1) hc1) hc1) hc1) hs_nz1) hs_nz1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hs) hs) hc2) hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (108 : K) ≠ 0)) hc1) hc1) hc1) hc1) hc1) hs_nz1) hs_nz1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hs) hs) hc2) hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (108 : K) ≠ 0)) hc1) hc1) hc1) hc1) hc1) hs_nz1) hs_nz1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hs) hs) hc2) hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (by norm_num : (2 : K) ≠ 0), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (by norm_num : (-1 : K) ≠ 0), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-1 : K) ≠ 0)) hs) hc2) hc2) (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (3 : K) ≠ 0)) hc1) hc1) hs_nz1)), by b1_om, by b1_om, by b1_eq⟩,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp⟩⟩

set_option linter.unusedVariables false in
set_option maxHeartbeats 2400000 in
private theorem c2a_pos_lt_R0_cond {K : Type u} [Field K] [CharZero K]
    (v₁ v₂ v₃ : ℤ) {c₁ c₂ s : K}
    (hc1 : c₁ ≠ 0) (hc2 : c₂ ≠ 0) (hs : s ≠ 0)
    (hv1 : 0 ≤ v₁)
    (hv2 : v₂ = v₁)
    (hv3p : 0 < v₃)
    (hv3le : v₃ ≤ v₁)
    (hcmp : v₁ - 2 * v₃ + 1 < 0)
    (hv_nz1 : (v₃ : K) ≠ 0)
    (hs_nz1 : ((c₂ * (v₃ : K)) + s) ≠ 0) :
    B1StepStgCond ⟨.XE (.TL), .XR, .XE (.TL), .XL, .XL, .XE (.TR), .XL, .XE (.TE 0), .XE (.TL), .XL, .XR, .XL, .XL, .XL, .XL, .XE (.TE 0)⟩ (v₁) (v₁) (v₃) c₁ c₂
      ⟨(-v₃), 0, (-v₁), (-v₁ + v₃ - 1)⟩ ⟨(-v₃), 0, (-v₁), (-v₁ + v₃ - 1)⟩ ⟨(-v₃), 0, 1, v₃⟩
      ⟨⟨2, 0, [(-(2 : K))]⟩, ⟨2, 1, [(-(4 : K) * c₁)]⟩, ⟨4, 0, [(((1 : K)) / (c₂))]⟩, ⟨4, 1, [((((2 : K) * c₁)) / (c₂))]⟩⟩
      ⟨⟨2, 0, [(-(2 : K))]⟩, ⟨2, 1, [(-(6 : K) * c₁)]⟩, ⟨4, 0, [(((1 : K)) / (c₂))]⟩, ⟨4, 1, [((((3 : K) * c₁)) / (c₂))]⟩⟩
      ⟨⟨2, 0, [(-(1 : K))]⟩, ⟨2, 1, [(((-(3 : K) * c₁)) / (s))]⟩, ⟨4, 0, [((s) / (c₂))]⟩, ⟨4, 1, [((((3 : K) * c₁)) / (c₂))]⟩⟩
      ⟨(v₁ - v₂ - v₃), 0, (-v₂), (-v₁ + v₃ - 1)⟩ ⟨(-v₁ + v₂ - v₃), (v₂ - v₃ + 1), (-v₁), 0⟩ ⟨(-v₃), 0, (-v₁ + v₃), (-v₁ + 2 * v₃ - 1)⟩
      ⟨⟨1, 1, [(((-(4 : K) * c₁)) / (c₂))]⟩,
       ⟨1, 1, [(((-(6 : K) * c₁)) / (c₂))]⟩,
       ⟨1, 1, [(((-(3 : K) * c₁)) / (c₂))]⟩,
       ⟨1, 0, [(4 : K)]⟩,
       ⟨1, 0, [(((-(1 : K))) / (c₂))]⟩,
       ⟨1, 1, [(((-(6 : K) * c₁)) / (c₂ * c₂))]⟩,
       ⟨1, 1, [((((2 : K) * c₁ * s)) / (c₂ * c₂))]⟩,
       ⟨1, 2, [((((9 : K) * c₁ * c₁)) / (c₂ * c₂))]⟩,
       ⟨1, 1, [(((-(8 : K) * c₁)) / (c₂))]⟩,
       ⟨1, 3, [(((-(18 : K) * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂))]⟩,
       ⟨1, 3, [((((72 : K) * c₁ * c₁ * c₁)) / (c₂ * c₂))]⟩,
       ⟨1, 2, [(((-(36 : K) * c₁ * c₁)) / (c₂ * s))]⟩,
       ⟨1, 2, [(((-(12 : K) * c₁ * c₁)) / (c₂))]⟩,
       ⟨1, 3, [(((-(72 : K) * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂))]⟩,
       ⟨1, 1, [((8 : K) * c₁)]⟩,
       ⟨1, 1, [(((-(2 : K) * c₁)) / (c₂))]⟩,
       ⟨1, -1, [(((-c₂ * c₂)) / ((6 : K) * c₁))]⟩,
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
       ⟨1, 0, [(((-c₁)) / (c₂))]⟩,
       ⟨1, 0, [(3 : K)]⟩,
       ⟨1, 1, [((((6 : K) * c₁)) / (c₂))]⟩,
       ⟨1, 1, [(((-(6 : K) * c₁ * c₁)) / (c₂ * c₂))]⟩,
       ⟨1, 0, [(1 : K)]⟩,
       ⟨1, 2, [((((9 : K) * c₁ * c₁)) / (c₂ * c₂))]⟩,
       ⟨1, 3, [((((18 : K) * c₁ * c₁ * c₁ * s)) / (c₂ * c₂ * c₂))]⟩,
       ⟨1, 2, [((((9 : K) * c₁ * c₁)) / (c₂ * c₂))]⟩,
       ⟨1, 3, [(((-(54 : K) * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 4, [((((108 : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 4, [((((324 : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 4, [((((108 : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 3, [(((-(18 : K) * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂))]⟩,
       ⟨1, 3, [((((36 : K) * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂))]⟩,
       ⟨1, 0, [(-(3 : K))]⟩,
       ⟨1, 0, [(-(1 : K))]⟩,
       ⟨1, -1, [(((-c₂ * c₂)) / ((3 : K) * c₁ * c₁))]⟩,
       ⟨1, 0, [(((-(1 : K))) / ((3 : K)))]⟩,
       ⟨1, 0, [(-(1 : K))]⟩,
       ⟨1, 1, [(((-(3 : K) * c₁ * c₁)) / (c₂ * c₂))]⟩,
       ⟨⟨1, 0, [(((-(4 : K))) / ((3 : K)))]⟩, ⟨1, 1, [(-(8 : K) * c₁)]⟩, ⟨1, 0, [(((1 : K)) / ((3 : K) * c₂))]⟩, ⟨1, 1, [((((2 : K) * c₁)) / (c₂))]⟩⟩,
       ⟨⟨1, 0, [(-(3 : K))]⟩, ⟨1, 0, [(((-(3 : K) * c₁)) / ((2 : K)))]⟩, ⟨1, 1, [(((-(6 : K) * c₁)) / (c₂ * c₂))]⟩, ⟨1, 1, [(((-(3 : K) * c₁ * c₁)) / (c₂ * c₂))]⟩⟩,
       ⟨⟨1, 0, [(-(1 : K))]⟩, ⟨1, 1, [(((-(9 : K) * c₁)) / ((2 : K) * s))]⟩, ⟨1, 0, [(((-(2 : K) * s)) / ((3 : K) * c₁))]⟩, ⟨1, 1, [(-(3 : K))]⟩⟩⟩ := by
  dsimp (config := { zeta := true, beta := true, iota := true, proj := true }) only [B1StepStgCond]
  try generalize h__d2 : ((c₂ * (v₃ : K)) + s) = d__2 at *
  refine ⟨⟨by omega, by omega, by omega, by omega, by omega, by omega,
      by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
      by omega, by omega, by omega, by omega⟩,
     ⟨by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero ((by norm_num : (-1 : K) ≠ 0)) (hc2))⟩, by b1_jp,
      (by b1_om), by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (2 : K) ≠ 0)) hc1) hs) (mul_ne_zero (hc2) hc2))⟩, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-12 : K) ≠ 0)) hc1) hc1) (hc2))⟩, by b1_jp,
      (by b1_om), by b1_jp⟩,
     ⟨⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-72 : K) ≠ 0)) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-72 : K) ≠ 0)) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-72 : K) ≠ 0)) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero ((by norm_num : (-8 : K) ≠ 0)) hc1) (hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero ((by norm_num : (-8 : K) ≠ 0)) hc1) (hc2)), by b1_om, by b1_om, by b1_eq⟩,
      by b1_jp,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (9 : K) ≠ 0)) hc1) hc1) (mul_ne_zero (hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩⟩,
     ⟨by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev⟩,
     ⟨by b1_jp, ⟨by b1_om, by b1_om, by b1_om, by b1_zto, by b1_nz_goal (by norm_num : (3 : K) ≠ 0)⟩, by b1_jp, by b1_jp,
      by b1_jp, ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (by norm_num : (1 : K) ≠ 0)⟩, by b1_jp,
      by b1_jp, by b1_jp, (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_zto, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (36 : K) ≠ 0)) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2))⟩, by b1_jp⟩,
     ⟨⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-108 : K) ≠ 0)) hc1) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-108 : K) ≠ 0)) hc1) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-108 : K) ≠ 0)) hc1) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (by norm_num : (-3 : K) ≠ 0), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (by norm_num : (-1 : K) ≠ 0), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-1 : K) ≠ 0)) hc2) hc2) (mul_ne_zero (mul_ne_zero ((by norm_num : (3 : K) ≠ 0)) hc1) hc1)), by b1_om, by b1_om, by b1_eq⟩,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp⟩⟩

set_option linter.unusedVariables false in
set_option maxHeartbeats 2400000 in
private theorem c2a_pos_lt_R1_cond {K : Type u} [Field K] [CharZero K]
    (v₁ v₂ v₃ : ℤ) {c₁ c₂ s : K}
    (hc1 : c₁ ≠ 0) (hc2 : c₂ ≠ 0) (hs : s ≠ 0)
    (hv1 : 0 ≤ v₁)
    (hv2 : v₂ = v₁)
    (hv3p : 0 < v₃)
    (hv3le : v₃ ≤ v₁)
    (hcmp : v₁ - 2 * v₃ + 1 < 0)
    (hv_nz1 : (v₃ : K) ≠ 0)
    (hs_nz1 : ((c₂ * (v₃ : K)) + s) ≠ 0) :
    B1StepStgCond ⟨.XE (.TL), .XR, .XE (.TL), .XL, .XL, .XE (.TR), .XL, .XE (.TE 0), .XR, .XL, .XR, .XL, .XL, .XL, .XL, .XL⟩ (v₁) (v₁) (v₃) c₁ c₂
      ⟨(-v₃), 0, (-v₁), (-v₁ + v₃ - 1)⟩ ⟨(-v₃), 0, (-v₁), (-v₁ + v₃ - 1)⟩ ⟨(-v₃), 0, (-v₁ + v₃), (-v₁ + 2 * v₃ - 1)⟩
      ⟨⟨2, 0, [(-(3 : K))]⟩, ⟨2, 1, [(((-(3 : K) * c₁)) / ((2 : K)))]⟩, ⟨4, 0, [(((2 : K)) / (c₂))]⟩, ⟨4, 1, [((c₁) / (c₂))]⟩⟩
      ⟨⟨2, 0, [(-(4 : K))]⟩, ⟨2, 1, [(((-(4 : K) * c₁)) / ((3 : K)))]⟩, ⟨4, 0, [(((3 : K)) / (c₂))]⟩, ⟨4, 1, [((c₁) / (c₂))]⟩⟩
      ⟨⟨1, 0, [(-(1 : K))]⟩, ⟨1, 1, [(((-(9 : K) * c₁)) / ((2 : K) * s))]⟩, ⟨1, 0, [(((-(2 : K) * s)) / ((3 : K) * c₁))]⟩, ⟨1, 1, [(-(3 : K))]⟩⟩
      ⟨(v₁ - v₂ - v₃), 0, (-v₂), (-v₁ + v₃ - 1)⟩ ⟨(-v₁ + v₂ - v₃), (2 * v₁ - 2 * v₃ + 2), (-2 * v₁ + v₃ - 1), (v₁ - v₂)⟩ ⟨(-v₃), 0, (-3 * v₁ + v₂ + 2 * v₃ - 1), (-3 * v₁ + v₂ + 3 * v₃ - 2)⟩
      ⟨⟨1, 1, [(((-(3 : K) * c₁)) / (c₂))]⟩,
       ⟨1, 1, [(((-(4 : K) * c₁)) / (c₂))]⟩,
       ⟨1, 1, [(3 : K)]⟩,
       ⟨1, 0, [(12 : K)]⟩,
       ⟨1, 0, [(((-(2 : K))) / (c₂))]⟩,
       ⟨1, 1, [(((27 : K)) / (c₂))]⟩,
       ⟨1, 1, [(((-(2 : K) * s)) / ((3 : K) * c₂))]⟩,
       ⟨1, 2, [(((-(3 : K) * c₁)) / (c₂))]⟩,
       ⟨1, 1, [(((-(12 : K) * c₁)) / (c₂))]⟩,
       ⟨1, 3, [((((3 : K) * c₁ * c₁)) / (c₂ * c₂))]⟩,
       ⟨1, 3, [(((-(18 : K) * c₁ * c₁)) / (c₂))]⟩,
       ⟨1, 2, [(((-(54 : K) * c₁ * c₁)) / (c₂ * s))]⟩,
       ⟨1, 2, [(((-(4 : K) * c₁ * c₁)) / ((3 : K) * c₂))]⟩,
       ⟨1, 3, [((((36 : K) * c₁ * c₁)) / (c₂ * c₂))]⟩,
       ⟨1, 1, [((6 : K) * c₁)]⟩,
       ⟨1, 1, [(((-c₁)) / (c₂))]⟩,
       ⟨1, -1, [((c₂) / ((27 : K)))]⟩,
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
       ⟨1, 0, [(((-(2 : K) * c₁)) / (c₂))]⟩,
       ⟨1, 0, [(10 : K)]⟩,
       ⟨1, 1, [((((10 : K) * c₁)) / (c₂))]⟩,
       ⟨1, 1, [((((27 : K) * c₁)) / (c₂))]⟩,
       ⟨1, 1, [(27 : K)]⟩,
       ⟨1, 2, [(((-(3 : K) * c₁)) / (c₂))]⟩,
       ⟨1, 3, [((((2 : K) * c₁ * s)) / (c₂))]⟩,
       ⟨1, 2, [(((-(3 : K) * c₁)) / (c₂))]⟩,
       ⟨1, 3, [(((-(81 : K) * c₁ * c₁)) / (c₂ * c₂))]⟩,
       ⟨1, 4, [((((81 : K) * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂))]⟩,
       ⟨1, 4, [((((810 : K) * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂))]⟩,
       ⟨1, 4, [((((81 : K) * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂))]⟩,
       ⟨1, 4, [((((81 : K) * c₁ * c₁)) / (c₂ * c₂))]⟩,
       ⟨1, 4, [((((81 : K) * c₁ * c₁)) / (c₂ * c₂))]⟩,
       ⟨1, 0, [(-(10 : K))]⟩,
       ⟨1, 0, [(-(1 : K))]⟩,
       ⟨1, 0, [(((-c₂)) / (c₁))]⟩,
       ⟨1, 0, [(((-(1 : K))) / ((10 : K)))]⟩,
       ⟨1, 0, [(-(1 : K))]⟩,
       ⟨1, 0, [(((-c₁)) / (c₂))]⟩,
       ⟨⟨1, 0, [(((-(6 : K))) / ((5 : K)))]⟩, ⟨1, 1, [(-(6 : K) * c₁)]⟩, ⟨1, 0, [(((1 : K)) / ((5 : K) * c₂))]⟩, ⟨1, 1, [((c₁) / (c₂))]⟩⟩,
       ⟨⟨1, 0, [(-(10 : K))]⟩, ⟨1, -1, [((((10 : K) * c₁)) / ((27 : K)))]⟩, ⟨1, 1, [(((27 : K)) / (c₂))]⟩, ⟨1, 0, [(((-c₁)) / (c₂))]⟩⟩,
       ⟨⟨1, 0, [(-(1 : K))]⟩, ⟨1, 1, [(((-(9 : K) * c₁)) / ((2 : K) * s))]⟩, ⟨1, 1, [((((2 : K) * s)) / ((3 : K) * c₁))]⟩, ⟨1, 2, [(3 : K)]⟩⟩⟩ := by
  dsimp (config := { zeta := true, beta := true, iota := true, proj := true }) only [B1StepStgCond]
  try generalize h__d2 : ((c₂ * (v₃ : K)) + s) = d__2 at *
  refine ⟨⟨by omega, by omega, by omega, by omega, by omega, by omega,
      by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
      by omega, by omega, by omega, by omega⟩,
     ⟨by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero ((by norm_num : (-2 : K) ≠ 0)) (hc2))⟩, by b1_jp,
      (by b1_om), by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero ((by norm_num : (-2 : K) ≠ 0)) hs) (mul_ne_zero ((by norm_num : (3 : K) ≠ 0)) hc2))⟩, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-4 : K) ≠ 0)) hc1) hc1) (mul_ne_zero ((by norm_num : (3 : K) ≠ 0)) hc2))⟩, by b1_jp,
      (by b1_om), by b1_jp⟩,
     ⟨⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (36 : K) ≠ 0)) hc1) hc1) (mul_ne_zero (hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (36 : K) ≠ 0)) hc1) hc1) (mul_ne_zero (hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (36 : K) ≠ 0)) hc1) hc1) (mul_ne_zero (hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero ((by norm_num : (-12 : K) ≠ 0)) hc1) (hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero ((by norm_num : (-12 : K) ≠ 0)) hc1) (hc2)), by b1_om, by b1_om, by b1_eq⟩,
      by b1_jp,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero ((by norm_num : (-3 : K) ≠ 0)) hc1) (hc2)), by b1_om, by b1_om, by b1_eq⟩⟩,
     ⟨by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev⟩,
     ⟨by b1_jp, ⟨by b1_om, by b1_om, by b1_om, by b1_zto, by b1_nz_goal (by norm_num : (10 : K) ≠ 0)⟩, by b1_jp, by b1_jp,
      by b1_jp, (by b1_om), by b1_jp,
      by b1_jp, by b1_jp, (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp⟩,
     ⟨⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-81 : K) ≠ 0)) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-81 : K) ≠ 0)) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-81 : K) ≠ 0)) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (by norm_num : (-10 : K) ≠ 0), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (by norm_num : (-1 : K) ≠ 0), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero ((by norm_num : (-1 : K) ≠ 0)) hc2) (hc1)), by b1_om, by b1_om, by b1_eq⟩,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp⟩⟩

set_option linter.unusedVariables false in
set_option maxHeartbeats 2400000 in
private theorem c2a_pos_lt_R2_cond {K : Type u} [Field K] [CharZero K]
    (v₁ v₂ v₃ : ℤ) {c₁ c₂ s : K}
    (hc1 : c₁ ≠ 0) (hc2 : c₂ ≠ 0) (hs : s ≠ 0)
    (hv1 : 0 ≤ v₁)
    (hv2 : v₂ = v₁)
    (hv3p : 0 < v₃)
    (hv3le : v₃ ≤ v₁)
    (hcmp : v₁ - 2 * v₃ + 1 < 0)
    (hv_nz1 : (v₃ : K) ≠ 0)
    (hs_nz1 : ((c₂ * (v₃ : K)) + s) ≠ 0) :
    B1StepStgCond ⟨.XE (.TL), .XR, .XE (.TL), .XL, .XL, .XE (.TR), .XL, .XE (.TE 0), .XR, .XR, .XE (.TR), .XL, .XE (.TE 0), .XL, .XL, .XL⟩ (v₁) (v₁) (v₃) c₁ c₂
      ⟨(-v₃), 0, (-v₁), (-v₁ + v₃ - 1)⟩ ⟨(-v₁ + v₂ - v₃), (2 * v₁ - 2 * v₃ + 2), (-2 * v₁ + v₃ - 1), (v₁ - v₂)⟩ ⟨(-v₁ + v₂ - v₃), (v₂ - v₃ + 1), (-v₁), 0⟩
      ⟨⟨2, 0, [(-(2 : K))]⟩, ⟨2, 1, [(-(2 : K) * c₁)]⟩, ⟨4, 0, [(((1 : K)) / (c₂))]⟩, ⟨4, 1, [((c₁) / (c₂))]⟩⟩
      ⟨⟨1, 0, [(-(10 : K))]⟩, ⟨1, -1, [((((10 : K) * c₁)) / ((27 : K)))]⟩, ⟨1, 1, [(((27 : K)) / (c₂))]⟩, ⟨1, 0, [(((-c₁)) / (c₂))]⟩⟩
      ⟨⟨1, 0, [(-(3 : K))]⟩, ⟨1, 0, [(((-(3 : K) * c₁)) / ((2 : K)))]⟩, ⟨1, 1, [(((-(6 : K) * c₁)) / (c₂ * c₂))]⟩, ⟨1, 1, [(((-(3 : K) * c₁ * c₁)) / (c₂ * c₂))]⟩⟩
      ⟨(v₁ - v₂ - v₃), (2 * v₁ - v₂ - v₃ + 1), (-v₂), (v₁ - v₂)⟩ ⟨(-2 * v₁ + 2 * v₂ - v₃), (v₁ + v₂ - v₃ + 2), (-2 * v₁ - 1), (v₁ - v₂)⟩ ⟨(-3 * v₁ + 2 * v₂ - 1), (v₂ - v₃ + 1), (-3 * v₁ + v₂ + v₃ - 1), 0⟩
      ⟨⟨1, 1, [(((-(2 : K) * c₁)) / (c₂))]⟩,
       ⟨1, 0, [((((10 : K) * c₁)) / (c₂))]⟩,
       ⟨1, 1, [((((9 : K) * c₁ * c₁)) / (c₂ * c₂))]⟩,
       ⟨1, 0, [(20 : K)]⟩,
       ⟨1, 0, [(((-(3 : K))) / (c₂))]⟩,
       ⟨1, 2, [((((162 : K) * c₁ * c₁)) / (c₂ * c₂ * c₂))]⟩,
       ⟨1, 2, [(((-(6 : K) * c₁ * c₁)) / (c₂ * c₂ * c₂))]⟩,
       ⟨1, 1, [((((3 : K) * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂))]⟩,
       ⟨1, 1, [(((-(60 : K) * c₁)) / (c₂))]⟩,
       ⟨1, 2, [(((-(9 : K) * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 2, [((((60 : K) * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂))]⟩,
       ⟨1, 0, [((((30 : K) * c₁ * c₁)) / (c₂))]⟩,
       ⟨1, 0, [((((10 : K) * c₁ * c₁)) / ((9 : K) * c₂))]⟩,
       ⟨1, 2, [(((-(180 : K) * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 1, [((20 : K) * c₁)]⟩,
       ⟨1, 1, [(((-(3 : K) * c₁)) / (c₂))]⟩,
       ⟨1, -2, [(((c₂ * c₂ * c₂)) / ((162 : K) * c₁ * c₁))]⟩,
       ⟨1, -1, [(((-c₁)) / ((2 : K)))]⟩,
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
       ⟨1, 0, [(((-(3 : K) * c₁)) / (c₂))]⟩,
       ⟨1, 0, [(17 : K)]⟩,
       ⟨1, 1, [((((51 : K) * c₁)) / (c₂))]⟩,
       ⟨1, 2, [((((162 : K) * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂))]⟩,
       ⟨1, 2, [((((162 : K) * c₁ * c₁)) / (c₂ * c₂))]⟩,
       ⟨1, 1, [((((3 : K) * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂))]⟩,
       ⟨1, 3, [(((-(18 : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 2, [(((-(6 : K) * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂))]⟩,
       ⟨1, 4, [(((-(972 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 4, [(((-(1458 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂ * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 4, [(((-(27702 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂ * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 5, [((((2916 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂ * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 4, [(((-(1458 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 4, [(((-(1458 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 0, [(-(19 : K))]⟩,
       ⟨1, 1, [(2 : K)]⟩,
       ⟨1, 0, [(((-c₂)) / (c₁))]⟩,
       ⟨1, 0, [(((-(1 : K))) / ((19 : K)))]⟩,
       ⟨1, -1, [(((1 : K)) / ((2 : K)))]⟩,
       ⟨1, 0, [(((-c₁)) / (c₂))]⟩,
       ⟨⟨1, 0, [(((-(20 : K))) / ((19 : K)))]⟩, ⟨1, 0, [((10 : K) * c₁)]⟩, ⟨1, 0, [(((3 : K)) / ((19 : K) * c₂))]⟩, ⟨1, 0, [(((-(3 : K) * c₁)) / ((2 : K) * c₂))]⟩⟩,
       ⟨⟨1, 0, [(-(19 : K))]⟩, ⟨1, -2, [((((19 : K) * c₂ * c₂)) / ((162 : K) * c₁))]⟩, ⟨1, 2, [((((162 : K) * c₁ * c₁)) / (c₂ * c₂ * c₂))]⟩, ⟨1, 0, [(((-c₁)) / (c₂))]⟩⟩,
       ⟨⟨1, 1, [(2 : K)]⟩, ⟨1, 0, [(-c₁)]⟩, ⟨1, 2, [((((6 : K) * c₁)) / (c₂ * c₂))]⟩, ⟨1, 1, [(((-(3 : K) * c₁ * c₁)) / (c₂ * c₂))]⟩⟩⟩ := by
  dsimp (config := { zeta := true, beta := true, iota := true, proj := true }) only [B1StepStgCond]
  try generalize h__d2 : ((c₂ * (v₃ : K)) + s) = d__2 at *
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
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (10 : K) ≠ 0)) hc1) hc1) (mul_ne_zero ((by norm_num : (9 : K) ≠ 0)) hc2))⟩, by b1_jp,
      (by b1_om), by b1_jp⟩,
     ⟨⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-180 : K) ≠ 0)) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-180 : K) ≠ 0)) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-180 : K) ≠ 0)) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero ((by norm_num : (-60 : K) ≠ 0)) hc1) (hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero ((by norm_num : (-60 : K) ≠ 0)) hc1) (hc2)), by b1_om, by b1_om, by b1_eq⟩,
      by b1_jp,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (3 : K) ≠ 0)) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩⟩,
     ⟨by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev⟩,
     ⟨by b1_jp, ⟨by b1_om, by b1_om, by b1_om, by b1_zto, by b1_nz_goal (by norm_num : (17 : K) ≠ 0)⟩, by b1_jp, by b1_jp,
      by b1_jp, (by b1_om), by b1_jp,
      by b1_jp, by b1_jp, (by b1_om), by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-972 : K) ≠ 0)) hc1) hc1) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2) hc2) hc2) hc2))⟩, by b1_jp,
      (by b1_om), by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_zto, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-27702 : K) ≠ 0)) hc1) hc1) hc1) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2) hc2) hc2) hc2) hc2))⟩, by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp⟩,
     ⟨⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (1458 : K) ≠ 0)) hc1) hc1) hc1) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2) hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (1458 : K) ≠ 0)) hc1) hc1) hc1) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2) hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (1458 : K) ≠ 0)) hc1) hc1) hc1) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2) hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (by norm_num : (-19 : K) ≠ 0), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (by norm_num : (2 : K) ≠ 0), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero ((by norm_num : (-1 : K) ≠ 0)) hc2) (hc1)), by b1_om, by b1_om, by b1_eq⟩,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp⟩⟩

set_option linter.unusedVariables false in
set_option maxHeartbeats 2400000 in
private theorem c2a_pos_lt_R3_cond {K : Type u} [Field K] [CharZero K]
    (v₁ v₂ v₃ : ℤ) {c₁ c₂ s : K}
    (hc1 : c₁ ≠ 0) (hc2 : c₂ ≠ 0) (hs : s ≠ 0)
    (hv1 : 0 ≤ v₁)
    (hv2 : v₂ = v₁)
    (hv3p : 0 < v₃)
    (hv3le : v₃ ≤ v₁)
    (hcmp : v₁ - 2 * v₃ + 1 < 0)
    (hv_nz1 : (v₃ : K) ≠ 0)
    (hs_nz1 : ((c₂ * (v₃ : K)) + s) ≠ 0) :
    B1StepStgCond ⟨.XE (.TL), .XR, .XE (.TL), .XL, .XL, .XE (.TR), .XL, .XE (.TE 0), .XR, .XL, .XE (.TE 0), .XL, .XE (.TE 0), .XL, .XL, .XL⟩ (v₁) (v₁) (v₃) c₁ c₂
      ⟨(v₁ - v₂ - v₃), (2 * v₁ - v₂ - v₃ + 1), (-v₂), (v₁ - v₂)⟩ ⟨(v₁ - v₂ - v₃), 0, (-v₂), (-v₁ + v₃ - 1)⟩ ⟨(v₁ - v₂ - v₃), 0, (-v₂), (-v₁ + v₃ - 1)⟩
      ⟨⟨1, 0, [(((-(20 : K))) / ((19 : K)))]⟩, ⟨1, 0, [((10 : K) * c₁)]⟩, ⟨1, 0, [(((3 : K)) / ((19 : K) * c₂))]⟩, ⟨1, 0, [(((-(3 : K) * c₁)) / ((2 : K) * c₂))]⟩⟩
      ⟨⟨1, 0, [(((-(6 : K))) / ((5 : K)))]⟩, ⟨1, 1, [(-(6 : K) * c₁)]⟩, ⟨1, 0, [(((1 : K)) / ((5 : K) * c₂))]⟩, ⟨1, 1, [((c₁) / (c₂))]⟩⟩
      ⟨⟨1, 0, [(((-(4 : K))) / ((3 : K)))]⟩, ⟨1, 1, [(-(8 : K) * c₁)]⟩, ⟨1, 0, [(((1 : K)) / ((3 : K) * c₂))]⟩, ⟨1, 1, [((((2 : K) * c₁)) / (c₂))]⟩⟩
      ⟨(v₁ - v₂ - v₃), (3 * v₁ - 2 * v₂ - v₃ + 1), (-v₂), (2 * v₁ - 2 * v₂)⟩ ⟨(v₁ - v₂ - v₃), (2 * v₁ - v₃ + 2), (-2 * v₂ - 1), (v₁ - v₂)⟩ ⟨(-v₃), (-3 * v₁ + 2 * v₂ + v₃ - 1), (-v₂), (-3 * v₁ + v₂ + 2 * v₃ - 2)⟩
      ⟨⟨1, 0, [((((30 : K) * c₁)) / ((19 : K) * c₂))]⟩,
       ⟨1, 1, [(((-(6 : K) * c₁)) / ((5 : K) * c₂))]⟩,
       ⟨1, 1, [(((-(8 : K) * c₁)) / ((3 : K) * c₂))]⟩,
       ⟨1, 0, [(((24 : K)) / ((19 : K)))]⟩,
       ⟨1, 0, [(((-(4 : K))) / ((19 : K) * c₂))]⟩,
       ⟨1, 1, [(((-(8 : K) * c₁)) / ((19 : K) * c₂ * c₂))]⟩,
       ⟨1, 0, [(((-c₁)) / ((2 : K) * c₂ * c₂))]⟩,
       ⟨1, 2, [((((2 : K) * c₁ * c₁)) / (c₂ * c₂))]⟩,
       ⟨1, 0, [((((48 : K) * c₁)) / ((19 : K) * c₂))]⟩,
       ⟨1, 2, [((((4 : K) * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂))]⟩,
       ⟨1, 2, [(((-(24 : K) * c₁ * c₁ * c₁)) / (c₂ * c₂))]⟩,
       ⟨1, 2, [(((-(192 : K) * c₁ * c₁)) / ((19 : K) * c₂))]⟩,
       ⟨1, 1, [((((12 : K) * c₁ * c₁)) / (c₂))]⟩,
       ⟨1, 2, [((((96 : K) * c₁ * c₁ * c₁)) / ((19 : K) * c₂ * c₂ * c₂))]⟩,
       ⟨1, 0, [(-(12 : K) * c₁)]⟩,
       ⟨1, 0, [((((2 : K) * c₁)) / (c₂))]⟩,
       ⟨1, -1, [(((-(19 : K) * c₂ * c₂)) / ((8 : K) * c₁))]⟩,
       ⟨1, 2, [(-(4 : K) * c₁)]⟩,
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
       ⟨1, 0, [(((-(4 : K) * c₁)) / ((19 : K) * c₂))]⟩,
       ⟨1, 0, [(((20 : K)) / ((19 : K)))]⟩,
       ⟨1, 0, [(((-(40 : K) * c₁)) / ((19 : K) * c₂))]⟩,
       ⟨1, 1, [(((-(8 : K) * c₁ * c₁)) / ((19 : K) * c₂ * c₂))]⟩,
       ⟨1, 1, [(((-(8 : K) * c₁)) / ((19 : K) * c₂))]⟩,
       ⟨1, 2, [((((2 : K) * c₁ * c₁)) / (c₂ * c₂))]⟩,
       ⟨1, 2, [(((-c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂))]⟩,
       ⟨1, 2, [((((2 : K) * c₁ * c₁)) / (c₂ * c₂))]⟩,
       ⟨1, 3, [(((-(24 : K) * c₁ * c₁ * c₁ * c₁)) / ((19 : K) * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 3, [(((-(32 : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / ((19 : K) * c₂ * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 3, [(((-(736 : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / ((361 : K) * c₂ * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 3, [(((-(48 : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / ((19 : K) * c₂ * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 3, [(((-(32 : K) * c₁ * c₁ * c₁ * c₁)) / ((19 : K) * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 3, [(((-(32 : K) * c₁ * c₁ * c₁ * c₁)) / ((19 : K) * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 0, [(((-(23 : K))) / ((19 : K)))]⟩,
       ⟨1, 0, [(((-(3 : K))) / ((2 : K)))]⟩,
       ⟨1, 0, [(((-c₂)) / (c₁))]⟩,
       ⟨1, 0, [(((-(19 : K))) / ((23 : K)))]⟩,
       ⟨1, 0, [(((-(2 : K))) / ((3 : K)))]⟩,
       ⟨1, 0, [(((-c₁)) / (c₂))]⟩,
       ⟨⟨1, 0, [(((-(24 : K))) / ((23 : K)))]⟩, ⟨1, 0, [((8 : K) * c₁)]⟩, ⟨1, 0, [(((4 : K)) / ((23 : K) * c₂))]⟩, ⟨1, 0, [(((-(4 : K) * c₁)) / ((3 : K) * c₂))]⟩⟩,
       ⟨⟨1, 0, [(((-(23 : K))) / ((19 : K)))]⟩, ⟨1, -1, [(((-(23 : K) * c₂)) / ((8 : K)))]⟩, ⟨1, 1, [(((-(8 : K) * c₁)) / ((19 : K) * c₂ * c₂))]⟩, ⟨1, 0, [(((-c₁)) / (c₂))]⟩⟩,
       ⟨⟨1, 0, [(((-(3 : K))) / ((2 : K)))]⟩, ⟨1, 2, [((6 : K) * c₁)]⟩, ⟨1, 0, [(((1 : K)) / ((2 : K) * c₂))]⟩, ⟨1, 2, [(((-(2 : K) * c₁)) / (c₂))]⟩⟩⟩ := by
  dsimp (config := { zeta := true, beta := true, iota := true, proj := true }) only [B1StepStgCond]
  try generalize h__d2 : ((c₂ * (v₃ : K)) + s) = d__2 at *
  refine ⟨⟨by omega, by omega, by omega, by omega, by omega, by omega,
      by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
      by omega, by omega, by omega, by omega⟩,
     ⟨by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero ((by norm_num : (-4 : K) ≠ 0)) (mul_ne_zero ((by norm_num : (19 : K) ≠ 0)) hc2))⟩, by b1_jp,
      (by b1_om), by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero ((by norm_num : (-1 : K) ≠ 0)) hc1) (mul_ne_zero (mul_ne_zero ((by norm_num : (2 : K) ≠ 0)) hc2) hc2))⟩, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (12 : K) ≠ 0)) hc1) hc1) (hc2))⟩, by b1_jp,
      (by b1_om), by b1_jp⟩,
     ⟨⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (96 : K) ≠ 0)) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (19 : K) ≠ 0)) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (96 : K) ≠ 0)) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (19 : K) ≠ 0)) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (96 : K) ≠ 0)) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (19 : K) ≠ 0)) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero ((by norm_num : (48 : K) ≠ 0)) hc1) (mul_ne_zero ((by norm_num : (19 : K) ≠ 0)) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero ((by norm_num : (48 : K) ≠ 0)) hc1) (mul_ne_zero ((by norm_num : (19 : K) ≠ 0)) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      by b1_jp,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (2 : K) ≠ 0)) hc1) hc1) (mul_ne_zero (hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩⟩,
     ⟨by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev⟩,
     ⟨by b1_jp, ⟨by b1_om, by b1_om, by b1_om, by b1_zto, by b1_nz_goal (div_ne_zero ((by norm_num : (20 : K) ≠ 0)) ((by norm_num : (19 : K) ≠ 0)))⟩, by b1_jp, by b1_jp,
      by b1_jp, (by b1_om), by b1_jp,
      by b1_jp, by b1_jp, (by b1_om), by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_zto, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-24 : K) ≠ 0)) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (19 : K) ≠ 0)) hc2) hc2) hc2) hc2))⟩, by b1_jp,
      (by b1_om), by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_zto, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-736 : K) ≠ 0)) hc1) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (361 : K) ≠ 0)) hc2) hc2) hc2) hc2) hc2))⟩, by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp⟩,
     ⟨⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (32 : K) ≠ 0)) hc1) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (19 : K) ≠ 0)) hc2) hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (32 : K) ≠ 0)) hc1) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (19 : K) ≠ 0)) hc2) hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (32 : K) ≠ 0)) hc1) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (19 : K) ≠ 0)) hc2) hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero ((by norm_num : (-23 : K) ≠ 0)) ((by norm_num : (19 : K) ≠ 0))), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero ((by norm_num : (-3 : K) ≠ 0)) ((by norm_num : (2 : K) ≠ 0))), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero ((by norm_num : (-1 : K) ≠ 0)) hc2) (hc1)), by b1_om, by b1_om, by b1_eq⟩,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp⟩⟩

set_option maxHeartbeats 1600000 in
theorem classB1_c2a_pos_lt_norm {K : Type u} [Field K] [CharZero K]
    {F₀ F₁ F₂ F₃ : RatFunc K} {v₁ v₂ v₃ : ℤ} {c₁ c₂ : K}
    (hc1 : c₁ ≠ 0) (hc2 : c₂ ≠ 0)
    (hF₀ : HasOrdVal F₀ 0 1) (hF₁ : HasOrdVal F₁ v₁ c₁)
    (hF₂ : HasOrdVal F₂ v₂ c₂) (hF₃ : HasOrdVal F₃ v₃ 1)
    (hv1 : 0 ≤ v₁) (hv2 : v₂ = v₁) (hv3p : 0 < v₃) (hv3le : v₃ ≤ v₁) (hcmp : v₁ - 2 * v₃ + 1 < 0) :
    B1NormGoal F₀ F₁ F₂ F₃ := by
  rw [hv2] at hF₂
  have hv_nz1 : (v₃ : K) ≠ 0 := by
    have heq : (v₃ : K) = ((v₃ : ℤ) : K) := rfl
    rw [heq]; exact Int.cast_ne_zero.mpr (by omega)
  let sP0 : Polynomial K := polyOfList [(c₂ * (v₃ : K)), (1 : K)]
  obtain ⟨s, hs, hs_all⟩ := exists_ne_zero_eval_ne_zero [sP0] (by
    intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    subst hp
    exact poly_ne_zero_of_coeff 1 (by rw [polyOfList_coeff]; dsimp [listCoeff, List.getD]; exact (by norm_num : (1 : K) ≠ 0)))
  have hs_nz1 : ((c₂ * (v₃ : K)) + s) ≠ 0 := by
    have hev := hs_all sP0 (by simp)
    convert hev using 1; simp only [sP0, polyOfList, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_zero]; ring
  have hcM0 := c2a_pos_lt_M0_cond v₁ v₂ v₃ hc1 hc2 hs hv1 hv2 hv3p hv3le hcmp hv_nz1 hs_nz1
  have hM0 := mkB1CurveBlockA_xtK hF₀ hF₁ hF₂ hF₃ 4 (by b1_om) (-v₁) (-v₁ + v₃ - 1) 1 (by b1_om) 0 1
    (C_k := (((1 : K)) / (c₂))) (D_k := ((c₁) / (c₂))) (div_ne_zero ((by norm_num : (1 : K) ≠ 0)) (hc2)) (div_ne_zero (hc1) (hc2)) (.XL) (.XE (.TE 0)) hcM0.1 hcM0.2.1
    (-v₃) 0 _ _ (by b1_om) (by b1_om) hcM0.2.2.1 hcM0.2.2.2
  have hcM1 := c2a_pos_lt_M1_cond v₁ v₂ v₃ hc1 hc2 hs hv1 hv2 hv3p hv3le hcmp hv_nz1 hs_nz1
  have hM1 := mkB1CurveBlockA_xtK hF₀ hF₁ hF₂ hF₃ 4 (by b1_om) (-v₁) (-v₁ + v₃ - 1) 1 (by b1_om) 0 1
    (C_k := (((2 : K)) / (c₂))) (D_k := ((c₁) / (c₂))) (div_ne_zero ((by norm_num : (2 : K) ≠ 0)) (hc2)) (div_ne_zero (hc1) (hc2)) (.XL) (.XE (.TE 0)) hcM1.1 hcM1.2.1
    (-v₃) 0 _ _ (by b1_om) (by b1_om) hcM1.2.2.1 hcM1.2.2.2
  have hcM2 := c2a_pos_lt_M2_cond v₁ v₂ v₃ hc1 hc2 hs hv1 hv2 hv3p hv3le hcmp hv_nz1 hs_nz1
  have hM2 := mkB1CurveBlockA_xtK hF₀ hF₁ hF₂ hF₃ 4 (by b1_om) (-v₁) (-v₁ + v₃ - 1) 1 (by b1_om) 0 1
    (C_k := (((1 : K)) / (c₂))) (D_k := ((((2 : K) * c₁)) / (c₂))) (div_ne_zero ((by norm_num : (1 : K) ≠ 0)) (hc2)) (div_ne_zero ((by have h_fac : ((2 : K) * c₁) = (2 : K) * c₁ := (by ring); rw [h_fac]; exact mul_ne_zero ((by norm_num : (2 : K) ≠ 0)) hc1 : ((2 : K) * c₁) ≠ 0)) (hc2)) (.XL) (.XE (.TE 0)) hcM2.1 hcM2.2.1
    (-v₃) 0 _ _ (by b1_om) (by b1_om) hcM2.2.2.1 hcM2.2.2.2
  have hcM3 := c2a_pos_lt_M3_cond v₁ v₂ v₃ hc1 hc2 hs hv1 hv2 hv3p hv3le hcmp hv_nz1 hs_nz1
  have hM3 := mkB1CurveBlockA_xtK hF₀ hF₁ hF₂ hF₃ 4 (by b1_om) (-v₁) (-v₁ + v₃ - 1) 1 (by b1_om) 0 1
    (C_k := (((3 : K)) / (c₂))) (D_k := ((c₁) / (c₂))) (div_ne_zero ((by norm_num : (3 : K) ≠ 0)) (hc2)) (div_ne_zero (hc1) (hc2)) (.XL) (.XE (.TE 0)) hcM3.1 hcM3.2.1
    (-v₃) 0 _ _ (by b1_om) (by b1_om) hcM3.2.2.1 hcM3.2.2.2
  have hcM4 := c2a_pos_lt_M4_cond v₁ v₂ v₃ hc1 hc2 hs hv1 hv2 hv3p hv3le hcmp hv_nz1 hs_nz1
  have hM4 := mkB1CurveBlockA_xtK hF₀ hF₁ hF₂ hF₃ 4 (by b1_om) (-v₁) (-v₁ + v₃ - 1) 1 (by b1_om) 0 1
    (C_k := (((1 : K)) / (c₂))) (D_k := ((((3 : K) * c₁)) / (c₂))) (div_ne_zero ((by norm_num : (1 : K) ≠ 0)) (hc2)) (div_ne_zero ((by have h_fac : ((3 : K) * c₁) = (3 : K) * c₁ := (by ring); rw [h_fac]; exact mul_ne_zero ((by norm_num : (3 : K) ≠ 0)) hc1 : ((3 : K) * c₁) ≠ 0)) (hc2)) (.XL) (.XE (.TE 0)) hcM4.1 hcM4.2.1
    (-v₃) 0 _ _ (by b1_om) (by b1_om) hcM4.2.2.1 hcM4.2.2.2
  have hcM5 := c2a_pos_lt_M5_cond v₁ v₂ v₃ hc1 hc2 hs hv1 hv2 hv3p hv3le hcmp hv_nz1 hs_nz1
  have hM5 := mkB1CurveBlockA_xtK hF₀ hF₁ hF₂ hF₃ 4 (by b1_om) 1 v₃ 1 (by b1_om) 0 1
    (C_k := ((s) / (c₂))) (D_k := ((((3 : K) * c₁)) / (c₂))) (div_ne_zero (hs) (hc2)) (div_ne_zero ((by have h_fac : ((3 : K) * c₁) = (3 : K) * c₁ := (by ring); rw [h_fac]; exact mul_ne_zero ((by norm_num : (3 : K) ≠ 0)) hc1 : ((3 : K) * c₁) ≠ 0)) (hc2)) (.XL) (.XL) hcM5.1 hcM5.2.1
    (-v₃) 0 _ _ (by b1_om) (by b1_om) hcM5.2.2.1 hcM5.2.2.2
  have hL0 := b1_step_ord_xt_staged hF₀ hF₁ hF₂ hF₃ hM0.2.2 hM1.2.2 hM2.2.2 _ _ _ _ _ (c2a_pos_lt_L0_cond v₁ v₂ v₃ hc1 hc2 hs hv1 hv2 hv3p hv3le hcmp hv_nz1 hs_nz1)
  have hL1 := b1_step_ord_xt_staged hF₀ hF₁ hF₂ hF₃ hL0.2.1 hM3.2.2 hM4.2.2 _ _ _ _ _ (c2a_pos_lt_L1_cond v₁ v₂ v₃ hc1 hc2 hs hv1 hv2 hv3p hv3le hcmp hv_nz1 hs_nz1)
  have hL2 := b1_step_ord_xt_staged hF₀ hF₁ hF₂ hF₃ hL0.2.2.1 hL1.2.2.1 hM5.2.2 _ _ _ _ _ (c2a_pos_lt_L2_cond v₁ v₂ v₃ hc1 hc2 hs hv1 hv2 hv3p hv3le hcmp hv_nz1 hs_nz1)
  have hL3 := b1_step_ord_xt_staged hF₀ hF₁ hF₂ hF₃ hL0.2.2.2 hL1.2.2.2 hL2.2.2.2 _ _ _ _ _ (c2a_pos_lt_L3_cond v₁ v₂ v₃ hc1 hc2 hs hv1 hv2 hv3p hv3le hcmp hv_nz1 hs_nz1)
  have hR0 := b1_step_ord_xt_staged hF₀ hF₁ hF₂ hF₃ hM2.2.2 hM4.2.2 hM5.2.2 _ _ _ _ _ (c2a_pos_lt_R0_cond v₁ v₂ v₃ hc1 hc2 hs hv1 hv2 hv3p hv3le hcmp hv_nz1 hs_nz1)
  have hR1 := b1_step_ord_xt_staged hF₀ hF₁ hF₂ hF₃ hM1.2.2 hM3.2.2 hR0.2.2.2 _ _ _ _ _ (c2a_pos_lt_R1_cond v₁ v₂ v₃ hc1 hc2 hs hv1 hv2 hv3p hv3le hcmp hv_nz1 hs_nz1)
  have hR2 := b1_step_ord_xt_staged hF₀ hF₁ hF₂ hF₃ hM0.2.2 hR1.2.2.1 hR0.2.2.1 _ _ _ _ _ (c2a_pos_lt_R2_cond v₁ v₂ v₃ hc1 hc2 hs hv1 hv2 hv3p hv3le hcmp hv_nz1 hs_nz1)
  have hR3 := b1_step_ord_xt_staged hF₀ hF₁ hF₂ hF₃ hR2.2.1 hR1.2.1 hR0.2.1 _ _ _ _ _ (c2a_pos_lt_R3_cond v₁ v₂ v₃ hc1 hc2 hs hv1 hv2 hv3p hv3le hcmp hv_nz1 hs_nz1)
  refine finish_xt_chamber ⟨hM0.1, hM0.2.1⟩ ⟨hM1.1, hM1.2.1⟩ ⟨hM2.1, hM2.2.1⟩
    ⟨hM3.1, hM3.2.1⟩ ⟨hM4.1, hM4.2.1⟩ ⟨hM5.1, hM5.2.1⟩
    hL0.1 hL1.1 hL2.1 hL3.1 hR0.1 hR1.1 hR2.1 hR3.1 1 0 1 ?_
  simp only [leftPath, rightPath, step₁₂₃, step₁₂₄, step₁₃₄, step₂₃₄, onTriple, readTriple,
    Function.update_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Fin.isValue, Fin.reduceEq, ↓reduceIte]
  exact pgl2_of_ord_neK hL2.2.1 hR3.2.2.1 0 1 (by dsimp; omega)

theorem classB1_planeApos_norm {K : Type u} [Field K] [CharZero K]
    {F₀ F₁ F₂ F₃ : RatFunc K} {v₁ v₂ v₃ : ℤ} {c₁ c₂ : K}
    (hc1 : c₁ ≠ 0) (hc2 : c₂ ≠ 0)
    (hF₀ : HasOrdVal F₀ 0 1) (hF₁ : HasOrdVal F₁ v₁ c₁)
    (hF₂ : HasOrdVal F₂ v₂ c₂) (hF₃ : HasOrdVal F₃ v₃ 1)
    (hv1 : 0 ≤ v₁) (hv2 : v₂ = v₁) (hv3p : 0 < v₃) (hv3le : v₃ ≤ v₁) :
    B1NormGoal F₀ F₁ F₂ F₃ := by
  rcases lt_trichotomy (v₁ - 2 * v₃ + 1) 0 with hlt | heq | hgt
  · exact classB1_c2a_pos_lt_norm hc1 hc2 hF₀ hF₁ hF₂ hF₃ hv1 hv2 hv3p hv3le hlt
  · exact classB1_c2a_pos_eq_norm hc1 hc2 hF₀ hF₁ hF₂ hF₃ (by omega) (by omega) hv3p
  · exact classB1_c2a_pos_gt_norm hc1 hc2 hF₀ hF₁ hF₂ hF₃ hv1 hv2 hv3p hv3le hgt

end IntegrableSystems.Simplex.ThreeFold.ClassB1PlaneA2
