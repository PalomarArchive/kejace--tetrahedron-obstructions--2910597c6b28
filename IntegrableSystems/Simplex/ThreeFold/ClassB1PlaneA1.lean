module

public import IntegrableSystems.Simplex.ThreeFold.ClassB1Staged

@[expose] public section

namespace IntegrableSystems.Simplex.ThreeFold.ClassB1PlaneA1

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
private theorem c2a_neg_lt_M0_cond {K : Type u} [Field K] [CharZero K]
    (v₁ v₂ v₃ : ℤ) {c₁ c₂ s : K}
    (hc1 : c₁ ≠ 0) (hc2 : c₂ ≠ 0) (hs : s ≠ 0)
    (hv1 : 0 ≤ v₁)
    (hv2 : v₂ = v₁)
    (hv3n : v₃ < 0)
    (hcmp : v₁ + v₃ + 1 < 0)
    (hv_nz1 : ((v₁ : K) - (v₃ : K) + (1 : K)) ≠ 0)
    (hv_nz2 : (v₃ : K) ≠ 0)
    (hs_nz1 : ((c₂ * (v₃ : K)) + s) ≠ 0) :
    XTCondQ (.XL) (-v₁ + v₃ - 1) ((v₁) * 1 + (-v₁)) ⟨4, 1, [((c₁) / (c₂))]⟩ ⟨4, 0, [(c₁) * ((((1 : K)) / (c₂)))]⟩ ∧
    XTCondQ (.XE (.TE 0)) (match (.XL : XTMode) with | .XL => (-v₁ + v₃ - 1) | .XR => (v₁) * 1 + (-v₁) | .XE _ => (-v₁ + v₃ - 1)) ((v₁) * 1 + (-v₁) + (-v₁ + v₃ - 1))
      (xtAddJ (.XL) ⟨4, 1, [((c₁) / (c₂))]⟩ ⟨4, 0, [(c₁) * ((((1 : K)) / (c₂)))]⟩) ⟨4, 0 + 1, [c₂ * ((((1 : K)) / (c₂))) * (((c₁) / (c₂)))]⟩ ∧
    JPDivOK (jpNeg (xtAddJ (.XE (.TE 0)) (xtAddJ (.XL) ⟨4, 1, [((c₁) / (c₂))]⟩ ⟨4, 0, [(c₁) * ((((1 : K)) / (c₂)))]⟩) ⟨4, 0 + 1, [c₂ * ((((1 : K)) / (c₂))) * (((c₁) / (c₂)))]⟩)) ⟨4, 1, [((c₁) / (c₂))]⟩ ⟨2, 0, [(-(2 : K))]⟩ ∧
    JPDivOK (jpMul ⟨2, 0, [(-(2 : K))]⟩ ⟨4, 1, [((c₁) / (c₂))]⟩) ⟨4, 0, [(((1 : K)) / (c₂))]⟩ ⟨2, 1, [(-(2 : K) * c₁)]⟩ := by
  try generalize h__d1 : ((v₁ : K) - (v₃ : K) + (1 : K)) = d__1 at *
  try generalize h__d3 : ((c₂ * (v₃ : K)) + s) = d__3 at *
  refine ⟨(by b1_om), ⟨by b1_om, by b1_om, by b1_om, by b1_zto, by b1_nz_goal (div_ne_zero (mul_ne_zero ((by norm_num : (2 : K) ≠ 0)) hc1) (hc2))⟩,
    ⟨by b1_om, by b1_nz_goal (div_ne_zero (hc1) (hc2)), by b1_om, by b1_om, by b1_eq⟩,
    ⟨by b1_om, by b1_nz_goal (div_ne_zero ((by norm_num : (1 : K) ≠ 0)) (hc2)), by b1_om, by b1_om, by b1_eq⟩⟩

set_option linter.unusedVariables false in
private theorem c2a_neg_lt_M1_cond {K : Type u} [Field K] [CharZero K]
    (v₁ v₂ v₃ : ℤ) {c₁ c₂ s : K}
    (hc1 : c₁ ≠ 0) (hc2 : c₂ ≠ 0) (hs : s ≠ 0)
    (hv1 : 0 ≤ v₁)
    (hv2 : v₂ = v₁)
    (hv3n : v₃ < 0)
    (hcmp : v₁ + v₃ + 1 < 0)
    (hv_nz1 : ((v₁ : K) - (v₃ : K) + (1 : K)) ≠ 0)
    (hv_nz2 : (v₃ : K) ≠ 0)
    (hs_nz1 : ((c₂ * (v₃ : K)) + s) ≠ 0) :
    XTCondQ (.XL) (-v₁ + v₃ - 1) ((v₁) * 1 + (-v₁)) ⟨4, 1, [((c₁) / (c₂))]⟩ ⟨4, 0, [(c₁) * ((((2 : K)) / (c₂)))]⟩ ∧
    XTCondQ (.XE (.TE 0)) (match (.XL : XTMode) with | .XL => (-v₁ + v₃ - 1) | .XR => (v₁) * 1 + (-v₁) | .XE _ => (-v₁ + v₃ - 1)) ((v₁) * 1 + (-v₁) + (-v₁ + v₃ - 1))
      (xtAddJ (.XL) ⟨4, 1, [((c₁) / (c₂))]⟩ ⟨4, 0, [(c₁) * ((((2 : K)) / (c₂)))]⟩) ⟨4, 0 + 1, [c₂ * ((((2 : K)) / (c₂))) * (((c₁) / (c₂)))]⟩ ∧
    JPDivOK (jpNeg (xtAddJ (.XE (.TE 0)) (xtAddJ (.XL) ⟨4, 1, [((c₁) / (c₂))]⟩ ⟨4, 0, [(c₁) * ((((2 : K)) / (c₂)))]⟩) ⟨4, 0 + 1, [c₂ * ((((2 : K)) / (c₂))) * (((c₁) / (c₂)))]⟩)) ⟨4, 1, [((c₁) / (c₂))]⟩ ⟨2, 0, [(-(3 : K))]⟩ ∧
    JPDivOK (jpMul ⟨2, 0, [(-(3 : K))]⟩ ⟨4, 1, [((c₁) / (c₂))]⟩) ⟨4, 0, [(((2 : K)) / (c₂))]⟩ ⟨2, 1, [(((-(3 : K) * c₁)) / ((2 : K)))]⟩ := by
  try generalize h__d1 : ((v₁ : K) - (v₃ : K) + (1 : K)) = d__1 at *
  try generalize h__d3 : ((c₂ * (v₃ : K)) + s) = d__3 at *
  refine ⟨(by b1_om), ⟨by b1_om, by b1_om, by b1_om, by b1_zto, by b1_nz_goal (div_ne_zero (mul_ne_zero ((by norm_num : (3 : K) ≠ 0)) hc1) (hc2))⟩,
    ⟨by b1_om, by b1_nz_goal (div_ne_zero (hc1) (hc2)), by b1_om, by b1_om, by b1_eq⟩,
    ⟨by b1_om, by b1_nz_goal (div_ne_zero ((by norm_num : (2 : K) ≠ 0)) (hc2)), by b1_om, by b1_om, by b1_eq⟩⟩

set_option linter.unusedVariables false in
private theorem c2a_neg_lt_M2_cond {K : Type u} [Field K] [CharZero K]
    (v₁ v₂ v₃ : ℤ) {c₁ c₂ s : K}
    (hc1 : c₁ ≠ 0) (hc2 : c₂ ≠ 0) (hs : s ≠ 0)
    (hv1 : 0 ≤ v₁)
    (hv2 : v₂ = v₁)
    (hv3n : v₃ < 0)
    (hcmp : v₁ + v₃ + 1 < 0)
    (hv_nz1 : ((v₁ : K) - (v₃ : K) + (1 : K)) ≠ 0)
    (hv_nz2 : (v₃ : K) ≠ 0)
    (hs_nz1 : ((c₂ * (v₃ : K)) + s) ≠ 0) :
    XTCondQ (.XL) (-v₁ + v₃ - 1) ((v₁) * 1 + (-v₁)) ⟨4, 1, [((((2 : K) * c₁)) / (c₂))]⟩ ⟨4, 0, [(c₁) * ((((1 : K)) / (c₂)))]⟩ ∧
    XTCondQ (.XE (.TE 0)) (match (.XL : XTMode) with | .XL => (-v₁ + v₃ - 1) | .XR => (v₁) * 1 + (-v₁) | .XE _ => (-v₁ + v₃ - 1)) ((v₁) * 1 + (-v₁) + (-v₁ + v₃ - 1))
      (xtAddJ (.XL) ⟨4, 1, [((((2 : K) * c₁)) / (c₂))]⟩ ⟨4, 0, [(c₁) * ((((1 : K)) / (c₂)))]⟩) ⟨4, 0 + 1, [c₂ * ((((1 : K)) / (c₂))) * (((((2 : K) * c₁)) / (c₂)))]⟩ ∧
    JPDivOK (jpNeg (xtAddJ (.XE (.TE 0)) (xtAddJ (.XL) ⟨4, 1, [((((2 : K) * c₁)) / (c₂))]⟩ ⟨4, 0, [(c₁) * ((((1 : K)) / (c₂)))]⟩) ⟨4, 0 + 1, [c₂ * ((((1 : K)) / (c₂))) * (((((2 : K) * c₁)) / (c₂)))]⟩)) ⟨4, 1, [((((2 : K) * c₁)) / (c₂))]⟩ ⟨2, 0, [(-(2 : K))]⟩ ∧
    JPDivOK (jpMul ⟨2, 0, [(-(2 : K))]⟩ ⟨4, 1, [((((2 : K) * c₁)) / (c₂))]⟩) ⟨4, 0, [(((1 : K)) / (c₂))]⟩ ⟨2, 1, [(-(4 : K) * c₁)]⟩ := by
  try generalize h__d1 : ((v₁ : K) - (v₃ : K) + (1 : K)) = d__1 at *
  try generalize h__d3 : ((c₂ * (v₃ : K)) + s) = d__3 at *
  refine ⟨(by b1_om), ⟨by b1_om, by b1_om, by b1_om, by b1_zto, by b1_nz_goal (div_ne_zero (mul_ne_zero ((by norm_num : (4 : K) ≠ 0)) hc1) (hc2))⟩,
    ⟨by b1_om, by b1_nz_goal (div_ne_zero ((by have h_fac : ((2 : K) * c₁) = (2 : K) * c₁ := (by ring); rw [h_fac]; exact mul_ne_zero ((by norm_num : (2 : K) ≠ 0)) hc1 : ((2 : K) * c₁) ≠ 0)) (hc2)), by b1_om, by b1_om, by b1_eq⟩,
    ⟨by b1_om, by b1_nz_goal (div_ne_zero ((by norm_num : (1 : K) ≠ 0)) (hc2)), by b1_om, by b1_om, by b1_eq⟩⟩

set_option linter.unusedVariables false in
private theorem c2a_neg_lt_M3_cond {K : Type u} [Field K] [CharZero K]
    (v₁ v₂ v₃ : ℤ) {c₁ c₂ s : K}
    (hc1 : c₁ ≠ 0) (hc2 : c₂ ≠ 0) (hs : s ≠ 0)
    (hv1 : 0 ≤ v₁)
    (hv2 : v₂ = v₁)
    (hv3n : v₃ < 0)
    (hcmp : v₁ + v₃ + 1 < 0)
    (hv_nz1 : ((v₁ : K) - (v₃ : K) + (1 : K)) ≠ 0)
    (hv_nz2 : (v₃ : K) ≠ 0)
    (hs_nz1 : ((c₂ * (v₃ : K)) + s) ≠ 0) :
    XTCondQ (.XL) (-v₁ + v₃ - 1) ((v₁) * 1 + (-v₁)) ⟨4, 1, [((c₁) / (c₂))]⟩ ⟨4, 0, [(c₁) * ((((3 : K)) / (c₂)))]⟩ ∧
    XTCondQ (.XE (.TE 0)) (match (.XL : XTMode) with | .XL => (-v₁ + v₃ - 1) | .XR => (v₁) * 1 + (-v₁) | .XE _ => (-v₁ + v₃ - 1)) ((v₁) * 1 + (-v₁) + (-v₁ + v₃ - 1))
      (xtAddJ (.XL) ⟨4, 1, [((c₁) / (c₂))]⟩ ⟨4, 0, [(c₁) * ((((3 : K)) / (c₂)))]⟩) ⟨4, 0 + 1, [c₂ * ((((3 : K)) / (c₂))) * (((c₁) / (c₂)))]⟩ ∧
    JPDivOK (jpNeg (xtAddJ (.XE (.TE 0)) (xtAddJ (.XL) ⟨4, 1, [((c₁) / (c₂))]⟩ ⟨4, 0, [(c₁) * ((((3 : K)) / (c₂)))]⟩) ⟨4, 0 + 1, [c₂ * ((((3 : K)) / (c₂))) * (((c₁) / (c₂)))]⟩)) ⟨4, 1, [((c₁) / (c₂))]⟩ ⟨2, 0, [(-(4 : K))]⟩ ∧
    JPDivOK (jpMul ⟨2, 0, [(-(4 : K))]⟩ ⟨4, 1, [((c₁) / (c₂))]⟩) ⟨4, 0, [(((3 : K)) / (c₂))]⟩ ⟨2, 1, [(((-(4 : K) * c₁)) / ((3 : K)))]⟩ := by
  try generalize h__d1 : ((v₁ : K) - (v₃ : K) + (1 : K)) = d__1 at *
  try generalize h__d3 : ((c₂ * (v₃ : K)) + s) = d__3 at *
  refine ⟨(by b1_om), ⟨by b1_om, by b1_om, by b1_om, by b1_zto, by b1_nz_goal (div_ne_zero (mul_ne_zero ((by norm_num : (4 : K) ≠ 0)) hc1) (hc2))⟩,
    ⟨by b1_om, by b1_nz_goal (div_ne_zero (hc1) (hc2)), by b1_om, by b1_om, by b1_eq⟩,
    ⟨by b1_om, by b1_nz_goal (div_ne_zero ((by norm_num : (3 : K) ≠ 0)) (hc2)), by b1_om, by b1_om, by b1_eq⟩⟩

set_option linter.unusedVariables false in
private theorem c2a_neg_lt_M4_cond {K : Type u} [Field K] [CharZero K]
    (v₁ v₂ v₃ : ℤ) {c₁ c₂ s : K}
    (hc1 : c₁ ≠ 0) (hc2 : c₂ ≠ 0) (hs : s ≠ 0)
    (hv1 : 0 ≤ v₁)
    (hv2 : v₂ = v₁)
    (hv3n : v₃ < 0)
    (hcmp : v₁ + v₃ + 1 < 0)
    (hv_nz1 : ((v₁ : K) - (v₃ : K) + (1 : K)) ≠ 0)
    (hv_nz2 : (v₃ : K) ≠ 0)
    (hs_nz1 : ((c₂ * (v₃ : K)) + s) ≠ 0) :
    XTCondQ (.XL) (-v₁ + v₃ - 1) ((v₁) * 1 + (-v₁)) ⟨4, 1, [((((3 : K) * c₁)) / (c₂))]⟩ ⟨4, 0, [(c₁) * ((((1 : K)) / (c₂)))]⟩ ∧
    XTCondQ (.XE (.TE 0)) (match (.XL : XTMode) with | .XL => (-v₁ + v₃ - 1) | .XR => (v₁) * 1 + (-v₁) | .XE _ => (-v₁ + v₃ - 1)) ((v₁) * 1 + (-v₁) + (-v₁ + v₃ - 1))
      (xtAddJ (.XL) ⟨4, 1, [((((3 : K) * c₁)) / (c₂))]⟩ ⟨4, 0, [(c₁) * ((((1 : K)) / (c₂)))]⟩) ⟨4, 0 + 1, [c₂ * ((((1 : K)) / (c₂))) * (((((3 : K) * c₁)) / (c₂)))]⟩ ∧
    JPDivOK (jpNeg (xtAddJ (.XE (.TE 0)) (xtAddJ (.XL) ⟨4, 1, [((((3 : K) * c₁)) / (c₂))]⟩ ⟨4, 0, [(c₁) * ((((1 : K)) / (c₂)))]⟩) ⟨4, 0 + 1, [c₂ * ((((1 : K)) / (c₂))) * (((((3 : K) * c₁)) / (c₂)))]⟩)) ⟨4, 1, [((((3 : K) * c₁)) / (c₂))]⟩ ⟨2, 0, [(-(2 : K))]⟩ ∧
    JPDivOK (jpMul ⟨2, 0, [(-(2 : K))]⟩ ⟨4, 1, [((((3 : K) * c₁)) / (c₂))]⟩) ⟨4, 0, [(((1 : K)) / (c₂))]⟩ ⟨2, 1, [(-(6 : K) * c₁)]⟩ := by
  try generalize h__d1 : ((v₁ : K) - (v₃ : K) + (1 : K)) = d__1 at *
  try generalize h__d3 : ((c₂ * (v₃ : K)) + s) = d__3 at *
  refine ⟨(by b1_om), ⟨by b1_om, by b1_om, by b1_om, by b1_zto, by b1_nz_goal (div_ne_zero (mul_ne_zero ((by norm_num : (6 : K) ≠ 0)) hc1) (hc2))⟩,
    ⟨by b1_om, by b1_nz_goal (div_ne_zero ((by have h_fac : ((3 : K) * c₁) = (3 : K) * c₁ := (by ring); rw [h_fac]; exact mul_ne_zero ((by norm_num : (3 : K) ≠ 0)) hc1 : ((3 : K) * c₁) ≠ 0)) (hc2)), by b1_om, by b1_om, by b1_eq⟩,
    ⟨by b1_om, by b1_nz_goal (div_ne_zero ((by norm_num : (1 : K) ≠ 0)) (hc2)), by b1_om, by b1_om, by b1_eq⟩⟩

set_option linter.unusedVariables false in
private theorem c2a_neg_lt_M5_cond {K : Type u} [Field K] [CharZero K]
    (v₁ v₂ v₃ : ℤ) {c₁ c₂ s : K}
    (hc1 : c₁ ≠ 0) (hc2 : c₂ ≠ 0) (hs : s ≠ 0)
    (hv1 : 0 ≤ v₁)
    (hv2 : v₂ = v₁)
    (hv3n : v₃ < 0)
    (hcmp : v₁ + v₃ + 1 < 0)
    (hv_nz1 : ((v₁ : K) - (v₃ : K) + (1 : K)) ≠ 0)
    (hv_nz2 : (v₃ : K) ≠ 0)
    (hs_nz1 : ((c₂ * (v₃ : K)) + s) ≠ 0) :
    XTCondQ (.XL) v₃ ((v₁) * 1 + 1) ⟨4, 1, [((((3 : K) * c₁)) / (c₂))]⟩ ⟨4, 0, [(c₁) * (((s) / (c₂)))]⟩ ∧
    XTCondQ (.XL) (match (.XL : XTMode) with | .XL => v₃ | .XR => (v₁) * 1 + 1 | .XE _ => v₃) ((v₁) * 1 + 1 + v₃)
      (xtAddJ (.XL) ⟨4, 1, [((((3 : K) * c₁)) / (c₂))]⟩ ⟨4, 0, [(c₁) * (((s) / (c₂)))]⟩) ⟨4, 0 + 1, [c₂ * (((s) / (c₂))) * (((((3 : K) * c₁)) / (c₂)))]⟩ ∧
    JPDivOK (jpNeg (xtAddJ (.XL) (xtAddJ (.XL) ⟨4, 1, [((((3 : K) * c₁)) / (c₂))]⟩ ⟨4, 0, [(c₁) * (((s) / (c₂)))]⟩) ⟨4, 0 + 1, [c₂ * (((s) / (c₂))) * (((((3 : K) * c₁)) / (c₂)))]⟩)) ⟨4, 1, [((((3 : K) * c₁)) / (c₂))]⟩ ⟨2, 0, [(-(1 : K))]⟩ ∧
    JPDivOK (jpMul ⟨2, 0, [(-(1 : K))]⟩ ⟨4, 1, [((((3 : K) * c₁)) / (c₂))]⟩) ⟨4, 0, [((s) / (c₂))]⟩ ⟨2, 1, [(((-(3 : K) * c₁)) / (s))]⟩ := by
  try generalize h__d1 : ((v₁ : K) - (v₃ : K) + (1 : K)) = d__1 at *
  try generalize h__d3 : ((c₂ * (v₃ : K)) + s) = d__3 at *
  refine ⟨(by b1_om), (by b1_om),
    ⟨by b1_om, by b1_nz_goal (div_ne_zero ((by have h_fac : ((3 : K) * c₁) = (3 : K) * c₁ := (by ring); rw [h_fac]; exact mul_ne_zero ((by norm_num : (3 : K) ≠ 0)) hc1 : ((3 : K) * c₁) ≠ 0)) (hc2)), by b1_om, by b1_om, by b1_eq⟩,
    ⟨by b1_om, by b1_nz_goal (div_ne_zero (hs) (hc2)), by b1_om, by b1_om, by b1_eq⟩⟩

set_option linter.unusedVariables false in
set_option maxHeartbeats 2400000 in
private theorem c2a_neg_lt_L0_cond {K : Type u} [Field K] [CharZero K]
    (v₁ v₂ v₃ : ℤ) {c₁ c₂ s : K}
    (hc1 : c₁ ≠ 0) (hc2 : c₂ ≠ 0) (hs : s ≠ 0)
    (hv1 : 0 ≤ v₁)
    (hv2 : v₂ = v₁)
    (hv3n : v₃ < 0)
    (hcmp : v₁ + v₃ + 1 < 0)
    (hv_nz1 : ((v₁ : K) - (v₃ : K) + (1 : K)) ≠ 0)
    (hv_nz2 : (v₃ : K) ≠ 0)
    (hs_nz1 : ((c₂ * (v₃ : K)) + s) ≠ 0) :
    B1StepStgCond ⟨.XE (.TL), .XR, .XE (.TL), .XL, .XL, .XE (.TR), .XL, .XE (.TE 0), .XR, .XL, .XL, .XL, .XE (.TE 0), .XL, .XL, .XL⟩ (v₁) (v₁) (v₃) (c₁) c₂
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
  try generalize h__d1 : ((v₁ : K) - (v₃ : K) + (1 : K)) = d__1 at *
  try generalize h__d3 : ((c₂ * (v₃ : K)) + s) = d__3 at *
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
private theorem c2a_neg_lt_L1_cond {K : Type u} [Field K] [CharZero K]
    (v₁ v₂ v₃ : ℤ) {c₁ c₂ s : K}
    (hc1 : c₁ ≠ 0) (hc2 : c₂ ≠ 0) (hs : s ≠ 0)
    (hv1 : 0 ≤ v₁)
    (hv2 : v₂ = v₁)
    (hv3n : v₃ < 0)
    (hcmp : v₁ + v₃ + 1 < 0)
    (hv_nz1 : ((v₁ : K) - (v₃ : K) + (1 : K)) ≠ 0)
    (hv_nz2 : (v₃ : K) ≠ 0)
    (hs_nz1 : ((c₂ * (v₃ : K)) + s) ≠ 0) :
    B1StepStgCond ⟨.XE (.TL), .XR, .XE (.TL), .XL, .XL, .XE (.TR), .XL, .XE (.TE 0), .XR, .XL, .XE (.TE 0), .XL, .XE (.TE 0), .XL, .XL, .XL⟩ (v₁) (v₁) (v₃) (c₁) c₂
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
  try generalize h__d1 : ((v₁ : K) - (v₃ : K) + (1 : K)) = d__1 at *
  try generalize h__d3 : ((c₂ * (v₃ : K)) + s) = d__3 at *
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
private theorem c2a_neg_lt_L2_cond {K : Type u} [Field K] [CharZero K]
    (v₁ v₂ v₃ : ℤ) {c₁ c₂ s : K}
    (hc1 : c₁ ≠ 0) (hc2 : c₂ ≠ 0) (hs : s ≠ 0)
    (hv1 : 0 ≤ v₁)
    (hv2 : v₂ = v₁)
    (hv3n : v₃ < 0)
    (hcmp : v₁ + v₃ + 1 < 0)
    (hv_nz1 : ((v₁ : K) - (v₃ : K) + (1 : K)) ≠ 0)
    (hv_nz2 : (v₃ : K) ≠ 0)
    (hs_nz1 : ((c₂ * (v₃ : K)) + s) ≠ 0) :
    B1StepStgCond ⟨.XE (.TL), .XR, .XE (.TL), .XL, .XL, .XE (.TR), .XL, .XL, .XR, .XL, .XR, .XL, .XE (.TE 1), .XL, .XE (.TR), .XE (.TE 1)⟩ (v₁) (v₁) (v₃) (c₁) c₂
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
  try generalize h__d1 : ((v₁ : K) - (v₃ : K) + (1 : K)) = d__1 at *
  try generalize h__d3 : ((c₂ * (v₃ : K)) + s) = d__3 at *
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
      ⟨by b1_om, by b1_om, by b1_om, by b1_zto, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (78732 : K) ≠ 0)) hv_nz2) hc1) hc1) hc1) hc1) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hs) hc2) hc2) hc2) hc2) hc2) hc2) hc2))⟩, by b1_jp,
      (by b1_om), by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-24 : K) ≠ 0)) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2) hc2))⟩, by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_zto, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-486 : K) ≠ 0)) hc1) hc1) hc1) hc1) hc1) hs_nz1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hs) hc2) hc2) hc2) hc2) hc2))⟩, by b1_jp⟩,
     ⟨⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (486 : K) ≠ 0)) hc1) hc1) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (486 : K) ≠ 0)) hc1) hc1) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (486 : K) ≠ 0)) hc1) hc1) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (162 : K) ≠ 0)) hv_nz2) hc1) hc1) (mul_ne_zero (hc2) hs)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (by norm_num : (-1 : K) ≠ 0), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-1 : K) ≠ 0)) hc2) hs_nz1) (mul_ne_zero (hc1) hs)), by b1_om, by b1_om, by b1_eq⟩,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp⟩⟩

set_option linter.unusedVariables false in
set_option maxHeartbeats 2400000 in
private theorem c2a_neg_lt_L3_cond {K : Type u} [Field K] [CharZero K]
    (v₁ v₂ v₃ : ℤ) {c₁ c₂ s : K}
    (hc1 : c₁ ≠ 0) (hc2 : c₂ ≠ 0) (hs : s ≠ 0)
    (hv1 : 0 ≤ v₁)
    (hv2 : v₂ = v₁)
    (hv3n : v₃ < 0)
    (hcmp : v₁ + v₃ + 1 < 0)
    (hv_nz1 : ((v₁ : K) - (v₃ : K) + (1 : K)) ≠ 0)
    (hv_nz2 : (v₃ : K) ≠ 0)
    (hs_nz1 : ((c₂ * (v₃ : K)) + s) ≠ 0) :
    B1StepStgCond ⟨.XE (.TL), .XR, .XE (.TL), .XL, .XL, .XE (.TR), .XL, .XE (.TE 0), .XR, .XL, .XL, .XL, .XL, .XE (.TR), .XL, .XE (.TR)⟩ (v₁) (v₁) (v₃) (c₁) c₂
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
  try generalize h__d1 : ((v₁ : K) - (v₃ : K) + (1 : K)) = d__1 at *
  try generalize h__d3 : ((c₂ * (v₃ : K)) + s) = d__3 at *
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
private theorem c2a_neg_lt_R0_cond {K : Type u} [Field K] [CharZero K]
    (v₁ v₂ v₃ : ℤ) {c₁ c₂ s : K}
    (hc1 : c₁ ≠ 0) (hc2 : c₂ ≠ 0) (hs : s ≠ 0)
    (hv1 : 0 ≤ v₁)
    (hv2 : v₂ = v₁)
    (hv3n : v₃ < 0)
    (hcmp : v₁ + v₃ + 1 < 0)
    (hv_nz1 : ((v₁ : K) - (v₃ : K) + (1 : K)) ≠ 0)
    (hv_nz2 : (v₃ : K) ≠ 0)
    (hs_nz1 : ((c₂ * (v₃ : K)) + s) ≠ 0) :
    B1StepStgCond ⟨.XE (.TL), .XR, .XE (.TL), .XL, .XL, .XE (.TR), .XL, .XE (.TE 0), .XE (.TL), .XL, .XL, .XL, .XL, .XE (.TE 0), .XL, .XE (.TE 0)⟩ (v₁) (v₁) (v₃) (c₁) c₂
      ⟨(-v₃), 0, (-v₁), (-v₁ + v₃ - 1)⟩ ⟨(-v₃), 0, (-v₁), (-v₁ + v₃ - 1)⟩ ⟨(-v₃), 0, 1, v₃⟩
      ⟨⟨2, 0, [(-(2 : K))]⟩, ⟨2, 1, [(-(4 : K) * c₁)]⟩, ⟨4, 0, [(((1 : K)) / (c₂))]⟩, ⟨4, 1, [((((2 : K) * c₁)) / (c₂))]⟩⟩
      ⟨⟨2, 0, [(-(2 : K))]⟩, ⟨2, 1, [(-(6 : K) * c₁)]⟩, ⟨4, 0, [(((1 : K)) / (c₂))]⟩, ⟨4, 1, [((((3 : K) * c₁)) / (c₂))]⟩⟩
      ⟨⟨2, 0, [(-(1 : K))]⟩, ⟨2, 1, [(((-(3 : K) * c₁)) / (s))]⟩, ⟨4, 0, [((s) / (c₂))]⟩, ⟨4, 1, [((((3 : K) * c₁)) / (c₂))]⟩⟩
      ⟨(v₁ - v₂ - v₃), (v₁ - v₂ - v₃), (-v₂), (-v₂ - 1)⟩ ⟨(-v₁ + v₂ - v₃), (v₂ - v₃ + 1), (-v₁), 0⟩ ⟨(-v₁ + v₂), (-v₁ + v₂ + v₃), (-v₁ + v₃), (-v₁ + 2 * v₃ - 1)⟩
      ⟨⟨2, 1, [(((-(4 : K) * c₁)) / (c₂))]⟩,
       ⟨2, 1, [(((-(6 : K) * c₁)) / (c₂))]⟩,
       ⟨2, 1, [(((-(3 : K) * c₁)) / (c₂))]⟩,
       ⟨2, 0, [(4 : K)]⟩,
       ⟨2, 0, [(((-(1 : K))) / (c₂)), ((((6 : K) * c₁)) / (c₂ * s))]⟩,
       ⟨2, 1, [(((-(6 : K) * c₁)) / (c₂ * c₂))]⟩,
       ⟨2, 1, [((((2 : K) * c₁ * s)) / (c₂ * c₂)), (((-(12 : K) * c₁ * c₁)) / (c₂ * c₂))]⟩,
       ⟨2, 2, [((((9 : K) * c₁ * c₁)) / (c₂ * c₂))]⟩,
       ⟨2, 1, [(((-(8 : K) * c₁)) / (c₂))]⟩,
       ⟨2, 3, [(((-(18 : K) * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂))]⟩,
       ⟨2, 3, [((((72 : K) * c₁ * c₁ * c₁)) / (c₂ * c₂))]⟩,
       ⟨2, 2, [(((-(36 : K) * c₁ * c₁)) / (c₂ * s))]⟩,
       ⟨2, 2, [(((-(12 : K) * c₁ * c₁)) / (c₂)), (((-(72 : K) * c₁ * c₁ * c₁)) / (c₂ * s))]⟩,
       ⟨2, 3, [(((-(72 : K) * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂))]⟩,
       ⟨2, 1, [((8 : K) * c₁)]⟩,
       ⟨2, 1, [(((-(2 : K) * c₁)) / (c₂))]⟩,
       ⟨2, -1, [(((-c₂ * c₂)) / ((6 : K) * c₁)), (((-c₂ * c₂)) / (s))]⟩,
       ⟨2, 1, [((((9 : K) * c₁)) / ((2 : K) * s))]⟩,
       ⟨2, 0, [(1 : K), (((-(6 : K) * c₁)) / (s))]⟩,
       ⟨2, 0, [(1 : K), ((((6 : K) * c₁)) / (s))]⟩,
       ⟨2, 0, [(1 : K), (((-(6 : K) * c₁)) / (s))]⟩,
       ⟨1, 0, [c₁]⟩,
       ⟨2, 0, [c₂, (((-(6 : K) * (v₁ : K) * c₁ * c₂)) / (s))]⟩,
       ⟨2, 0, [(1 : K), (((-(6 : K) * (v₃ : K) * c₁)) / (s))]⟩,
       ⟨2, 0, [c₁, ((((6 : K) * (v₁ : K) * c₁ * c₁)) / (s))]⟩,
       ⟨1, 0, [c₂]⟩,
       ⟨2, 0, [(1 : K), ((((6 : K) * (v₃ : K) * c₁)) / (s))]⟩,
       ⟨1, 0, [c₁]⟩,
       ⟨2, 0, [c₂, (((-(6 : K) * (v₁ : K) * c₁ * c₂)) / (s))]⟩,
       ⟨2, 0, [(1 : K), (((-(6 : K) * (v₃ : K) * c₁)) / (s))]⟩,
       ⟨1, 0, [(((-c₁)) / (c₂))]⟩,
       ⟨2, 0, [(3 : K), ((((6 : K) * (v₁ : K) * c₁ - (24 : K) * (v₃ : K) * c₁ + (6 : K) * c₁)) / (s))]⟩,
       ⟨2, 1, [((((6 : K) * c₁)) / (c₂)), ((((12 : K) * (v₁ : K) * c₁ * c₁ - (48 : K) * (v₃ : K) * c₁ * c₁ + (12 : K) * c₁ * c₁)) / (c₂ * s))]⟩,
       ⟨2, 1, [(((-(6 : K) * c₁ * c₁)) / (c₂ * c₂)), (((-(36 : K) * (v₁ : K) * c₁ * c₁ * c₁)) / (s * c₂ * c₂))]⟩,
       ⟨2, 0, [(1 : K), (((-(6 : K) * c₁)) / (c₂))]⟩,
       ⟨2, 2, [((((9 : K) * c₁ * c₁)) / (c₂ * c₂)), (((-(54 : K) * (v₃ : K) * c₁ * c₁ * c₁)) / (s * c₂ * c₂))]⟩,
       ⟨2, 3, [((((18 : K) * c₁ * c₁ * c₁ * s)) / (c₂ * c₂ * c₂)), (((-(108 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ - (108 : K) * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂))]⟩,
       ⟨1, 2, [((((9 : K) * c₁ * c₁)) / (c₂ * c₂))]⟩,
       ⟨2, 3, [(((-(18 : K) * c₁ * c₁ * c₁ * s)) / (c₂ * c₂ * c₂)), ((((108 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₂ + (108 : K) * c₁ * c₁ * c₁ * c₁ * c₂ + (108 : K) * c₁ * c₁ * c₁ * c₁ * s)) / (c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨2, 4, [((((108 : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂ * c₂ * c₂)), ((((648 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (648 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / (s * c₂ * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 4, [((((324 : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨2, 4, [(((-(72 : K) * c₁ * c₁ * c₁ * c₁ * s)) / (c₂ * c₂ * c₂ * c₂)), ((((216 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ + (216 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ + (216 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ - (216 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s)) / (c₂ * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨2, 3, [(((-(18 : K) * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂)), ((((108 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₂ + (108 : K) * c₁ * c₁ * c₁ * c₁ * s)) / (s * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨2, 3, [((((36 : K) * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂)), ((((108 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₂ - (324 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₂ + (108 : K) * c₁ * c₁ * c₁ * c₁ * c₂ + (108 : K) * c₁ * c₁ * c₁ * c₁ * s)) / (s * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 0, [(-(3 : K))]⟩,
       ⟨2, 0, [((((2 : K) * c₂ * s)) / ((3 : K) * c₁)), (-(6 : K) * (v₁ : K) * c₂ + (2 : K) * (v₃ : K) * c₂ - (2 : K) * c₂ + (2 : K) * s)]⟩,
       ⟨2, -1, [(((-c₂ * c₂)) / ((3 : K) * c₁ * c₁)), ((((v₁ : K) * c₂ * c₂ + (v₃ : K) * c₂ * c₂ - c₂ * c₂ - c₂ * s)) / (c₁ * s))]⟩,
       ⟨1, 0, [(((-(1 : K))) / ((3 : K)))]⟩,
       ⟨1, 0, [((((3 : K) * c₁)) / ((2 : K) * c₂ * s))]⟩,
       ⟨1, 1, [(((-(3 : K) * c₁ * c₁)) / (c₂ * c₂))]⟩,
       ⟨⟨1, 0, [(((-(4 : K))) / ((3 : K)))]⟩, ⟨1, 1, [((((12 : K) * c₁ * c₁)) / (c₂ * s))]⟩, ⟨1, 0, [(((1 : K)) / ((3 : K) * c₂))]⟩, ⟨1, 1, [(((-(3 : K) * c₁ * c₁)) / (s * c₂ * c₂))]⟩⟩,
       ⟨⟨1, 0, [(-(3 : K))]⟩, ⟨1, 0, [(((-(3 : K) * c₁)) / ((2 : K)))]⟩, ⟨1, 1, [(((-(6 : K) * c₁)) / (c₂ * c₂))]⟩, ⟨1, 1, [(((-(3 : K) * c₁ * c₁)) / (c₂ * c₂))]⟩⟩,
       ⟨⟨2, 0, [((((2 : K) * c₂ * s)) / ((3 : K) * c₁)), (-(6 : K) * (v₁ : K) * c₂ + (2 : K) * (v₃ : K) * c₂ - (2 : K) * c₂ + (2 : K) * s)]⟩, ⟨2, 1, [((3 : K) * c₂), (((-(27 : K) * (v₁ : K) * c₁ * c₂ + (9 : K) * (v₃ : K) * c₁ * c₂ - (9 : K) * c₁ * c₂ + (9 : K) * c₁ * s)) / (s))]⟩, ⟨2, 0, [(((-(2 : K) * s)) / ((3 : K) * c₁)), ((((2 : K) * (v₁ : K) * c₂ + (2 : K) * (v₃ : K) * c₂ + (2 : K) * c₂ - (2 : K) * s)) / (c₂))]⟩, ⟨2, 1, [(-(3 : K)), ((((9 : K) * (v₁ : K) * c₁ * c₂ + (9 : K) * (v₃ : K) * c₁ * c₂ - (9 : K) * c₁ * c₂ - (9 : K) * c₁ * s)) / (c₂ * s))]⟩⟩⟩ := by
  dsimp (config := { zeta := true, beta := true, iota := true, proj := true }) only [B1StepStgCond]
  try generalize h__d1 : ((v₁ : K) - (v₃ : K) + (1 : K)) = d__1 at *
  try generalize h__d3 : ((c₂ * (v₃ : K)) + s) = d__3 at *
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
      ⟨by b1_om, by b1_om, by b1_om, by b1_zto, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-72 : K) ≠ 0)) hs) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2) hc2))⟩, by b1_jp,
      (by b1_om), by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_zto, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (36 : K) ≠ 0)) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2))⟩, by b1_jp⟩,
     ⟨⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-108 : K) ≠ 0)) hc1) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-108 : K) ≠ 0)) hc1) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-108 : K) ≠ 0)) hc1) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (by norm_num : (-3 : K) ≠ 0), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (2 : K) ≠ 0)) hc2) hs) (mul_ne_zero ((by norm_num : (3 : K) ≠ 0)) hc1)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-1 : K) ≠ 0)) hc2) hc2) (mul_ne_zero (mul_ne_zero ((by norm_num : (3 : K) ≠ 0)) hc1) hc1)), by b1_om, by b1_om, by b1_eq⟩,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp⟩⟩

set_option linter.unusedVariables false in
set_option maxHeartbeats 2400000 in
private theorem c2a_neg_lt_R1_cond {K : Type u} [Field K] [CharZero K]
    (v₁ v₂ v₃ : ℤ) {c₁ c₂ s : K}
    (hc1 : c₁ ≠ 0) (hc2 : c₂ ≠ 0) (hs : s ≠ 0)
    (hv1 : 0 ≤ v₁)
    (hv2 : v₂ = v₁)
    (hv3n : v₃ < 0)
    (hcmp : v₁ + v₃ + 1 < 0)
    (hv_nz1 : ((v₁ : K) - (v₃ : K) + (1 : K)) ≠ 0)
    (hv_nz2 : (v₃ : K) ≠ 0)
    (hs_nz1 : ((c₂ * (v₃ : K)) + s) ≠ 0) :
    B1StepStgCond ⟨.XE (.TL), .XR, .XE (.TL), .XL, .XL, .XE (.TR), .XL, .XL, .XR, .XL, .XL, .XL, .XE (.TE 1), .XL, .XL, .XL⟩ (v₁) (v₁) (v₃) (c₁) c₂
      ⟨(-v₃), 0, (-v₁), (-v₁ + v₃ - 1)⟩ ⟨(-v₃), 0, (-v₁), (-v₁ + v₃ - 1)⟩ ⟨(-v₁ + v₂), (-v₁ + v₂ + v₃), (-v₁ + v₃), (-v₁ + 2 * v₃ - 1)⟩
      ⟨⟨2, 0, [(-(3 : K))]⟩, ⟨2, 1, [(((-(3 : K) * c₁)) / ((2 : K)))]⟩, ⟨4, 0, [(((2 : K)) / (c₂))]⟩, ⟨4, 1, [((c₁) / (c₂))]⟩⟩
      ⟨⟨2, 0, [(-(4 : K))]⟩, ⟨2, 1, [(((-(4 : K) * c₁)) / ((3 : K)))]⟩, ⟨4, 0, [(((3 : K)) / (c₂))]⟩, ⟨4, 1, [((c₁) / (c₂))]⟩⟩
      ⟨⟨2, 0, [((((2 : K) * c₂ * s)) / ((3 : K) * c₁)), (-(6 : K) * (v₁ : K) * c₂ + (2 : K) * (v₃ : K) * c₂ - (2 : K) * c₂ + (2 : K) * s)]⟩, ⟨2, 1, [((3 : K) * c₂), (((-(27 : K) * (v₁ : K) * c₁ * c₂ + (9 : K) * (v₃ : K) * c₁ * c₂ - (9 : K) * c₁ * c₂ + (9 : K) * c₁ * s)) / (s))]⟩, ⟨2, 0, [(((-(2 : K) * s)) / ((3 : K) * c₁)), ((((2 : K) * (v₁ : K) * c₂ + (2 : K) * (v₃ : K) * c₂ + (2 : K) * c₂ - (2 : K) * s)) / (c₂))]⟩, ⟨2, 1, [(-(3 : K)), ((((9 : K) * (v₁ : K) * c₁ * c₂ + (9 : K) * (v₃ : K) * c₁ * c₂ - (9 : K) * c₁ * c₂ - (9 : K) * c₁ * s)) / (c₂ * s))]⟩⟩
      ⟨(2 * v₁ - 2 * v₂ - 2 * v₃), (3 * v₁ - 2 * v₂ - 2 * v₃ + 1), (-v₂), (v₁ - v₂)⟩ ⟨(-2 * v₁ + 2 * v₂), (v₁ + v₂ - v₃ + 2), (-2 * v₁ + v₃ - 1), (v₁ - v₂)⟩ ⟨(-3 * v₁ + 2 * v₂ + v₃ - 1), (-3 * v₁ + 2 * v₂ + 2 * v₃ - 1), (-3 * v₁ + v₂ + 2 * v₃ - 1), (-3 * v₁ + v₂ + 3 * v₃ - 2)⟩
      ⟨⟨2, 1, [(((-(3 : K) * c₁)) / (c₂))]⟩,
       ⟨2, 1, [(((-(4 : K) * c₁)) / (c₂))]⟩,
       ⟨2, 1, [(((-(2 : K) * c₂ * s)) / (c₁)), ((24 : K) * (v₁ : K) * c₂ - (12 : K) * s)]⟩,
       ⟨2, 0, [(12 : K)]⟩,
       ⟨2, 0, [((((4 : K) * s)) / ((3 : K) * c₁)), (((-(12 : K) * (v₁ : K) * c₂ + (4 : K) * (v₃ : K) * c₂ - (31 : K) * c₂ + (4 : K) * s)) / (c₂))]⟩,
       ⟨2, 1, [(((27 : K)) / (c₂)), (((-(81 : K) * (v₁ : K) * c₁ * c₂ - (81 : K) * (v₃ : K) * c₁ * c₂ + (81 : K) * c₁ * c₂ + (81 : K) * c₁ * s)) / (s * c₂ * c₂))]⟩,
       ⟨2, 1, [(((-(2 : K) * s)) / ((3 : K) * c₂)), ((((4 : K) * (v₁ : K) * c₁ * c₂ + (4 : K) * (v₃ : K) * c₁ * c₂ + (31 : K) * c₁ * c₂ - (4 : K) * c₁ * s)) / ((2 : K) * c₂ * c₂))]⟩,
       ⟨2, 2, [(((-(3 : K) * c₁)) / (c₂)), ((((9 : K) * (v₁ : K) * c₁ * c₁ * c₂ + (9 : K) * (v₃ : K) * c₁ * c₁ * c₂ - (9 : K) * c₁ * c₁ * c₂ - (9 : K) * c₁ * c₁ * s)) / (s * c₂ * c₂))]⟩,
       ⟨2, 1, [((8 : K) * s), (((-(72 : K) * (v₁ : K) * c₁ * c₂ + (24 : K) * (v₃ : K) * c₁ * c₂ - (24 : K) * c₁ * c₂ + (24 : K) * c₁ * s)) / (c₂))]⟩,
       ⟨2, 3, [(((-(2 : K) * c₁ * s)) / (c₂)), ((((24 : K) * (v₁ : K) * c₁ * c₁ * c₂ - (12 : K) * c₁ * c₁ * s)) / (c₂ * c₂))]⟩,
       ⟨2, 3, [(((-(18 : K) * c₁ * c₁)) / (c₂)), ((((54 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₂ + (54 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₂ - (54 : K) * c₁ * c₁ * c₁ * c₂ - (54 : K) * c₁ * c₁ * c₁ * s)) / (s * c₂ * c₂))]⟩,
       ⟨2, 2, [((36 : K) * c₁), (((-(324 : K) * (v₁ : K) * c₁ * c₁ * c₂ + (108 : K) * (v₃ : K) * c₁ * c₁ * c₂ - (108 : K) * c₁ * c₁ * c₂ + (108 : K) * c₁ * c₁ * s)) / (c₂ * s))]⟩,
       ⟨2, 2, [((((8 : K) * c₁ * s)) / ((9 : K))), (((-(24 : K) * (v₁ : K) * c₁ * c₁ * c₂ + (8 : K) * (v₃ : K) * c₁ * c₁ * c₂ + (46 : K) * c₁ * c₁ * c₂ + (8 : K) * c₁ * c₁ * s)) / ((3 : K) * c₂))]⟩,
       ⟨2, 3, [(((-(24 : K) * c₁ * s)) / (c₂)), ((((288 : K) * (v₁ : K) * c₁ * c₁ * c₂ - (144 : K) * c₁ * c₁ * s)) / (c₂ * c₂))]⟩,
       ⟨2, 1, [((6 : K) * c₁)]⟩,
       ⟨2, 1, [((((2 : K) * s)) / ((3 : K))), (((-(6 : K) * (v₁ : K) * c₁ * c₂ + (2 : K) * (v₃ : K) * c₁ * c₂ - (2 : K) * c₁ * c₂ + (2 : K) * c₁ * s)) / (c₂))]⟩,
       ⟨2, -1, [((c₂) / ((27 : K))), ((((4 : K) * (v₁ : K) * c₁ * c₂ + (4 : K) * (v₃ : K) * c₁ * c₂ + (23 : K) * c₁ * c₂ - (4 : K) * c₁ * s)) / ((36 : K) * s))]⟩,
       ⟨2, 1, [((((9 : K) * c₁)) / ((2 : K) * s))]⟩,
       ⟨2, 0, [(1 : K), (((-(81 : K) * c₁)) / ((4 : K) * s))]⟩,
       ⟨2, 0, [(1 : K), ((((81 : K) * c₁)) / ((4 : K) * s))]⟩,
       ⟨2, 0, [(1 : K), (((-(105 : K) * c₁)) / ((4 : K) * s))]⟩,
       ⟨2, 0, [c₁, (((-(81 : K) * (v₁ : K) * c₁ * c₁)) / ((4 : K) * s))]⟩,
       ⟨2, 0, [c₂, (((-(81 : K) * (v₁ : K) * c₁ * c₂)) / ((4 : K) * s))]⟩,
       ⟨1, 0, [(1 : K)]⟩,
       ⟨2, 0, [c₁, ((((81 : K) * (v₁ : K) * c₁ * c₁)) / ((4 : K) * s))]⟩,
       ⟨2, 0, [c₂, ((((81 : K) * (v₁ : K) * c₁ * c₂)) / ((4 : K) * s))]⟩,
       ⟨1, 0, [(1 : K)]⟩,
       ⟨1, 0, [c₁]⟩,
       ⟨2, 0, [c₂, (((-(105 : K) * (v₁ : K) * c₁ * c₂)) / ((4 : K) * s))]⟩,
       ⟨2, 0, [(1 : K), (((-(105 : K) * (v₃ : K) * c₁)) / ((4 : K) * s))]⟩,
       ⟨2, 0, [((((4 : K) * s)) / ((3 : K))), (((-(39 : K) * (v₁ : K) * c₁ * c₂ + (4 : K) * (v₃ : K) * c₁ * c₂ - (31 : K) * c₁ * c₂ + (4 : K) * c₁ * s)) / (c₂))]⟩,
       ⟨2, 0, [((((4 : K) * c₂ * s)) / ((3 : K) * c₁)), (-(39 : K) * (v₁ : K) * c₂ + (4 : K) * (v₃ : K) * c₂ - (31 : K) * c₂ + (4 : K) * s)]⟩,
       ⟨2, 1, [(((-(8 : K) * c₂ * s * s)) / ((9 : K) * c₁)), ((((102 : K) * (v₁ : K) * c₂ * s - (16 : K) * (v₃ : K) * c₂ * s + (70 : K) * c₂ * s - (16 : K) * s * s)) / ((3 : K)))]⟩,
       ⟨2, 1, [((((27 : K) * c₁)) / (c₂)), ((((1863 : K) * (v₁ : K) * c₁ * c₁ * c₂ - (324 : K) * (v₃ : K) * c₁ * c₁ * c₂ + (324 : K) * c₁ * c₁ * c₂ + (324 : K) * c₁ * c₁ * s)) / ((4 : K) * s * c₂ * c₂))]⟩,
       ⟨2, 1, [(27 : K), ((((1863 : K) * (v₁ : K) * c₁ * c₂ - (324 : K) * (v₃ : K) * c₁ * c₂ + (324 : K) * c₁ * c₂ + (324 : K) * c₁ * s)) / ((4 : K) * c₂ * s))]⟩,
       ⟨2, 2, [(((-(3 : K) * c₁)) / (c₂)), ((((36 : K) * (v₁ : K) * c₁ * c₁ * c₂ + (351 : K) * (v₃ : K) * c₁ * c₁ * c₂ - (36 : K) * c₁ * c₁ * c₂ - (36 : K) * c₁ * c₁ * s)) / ((4 : K) * s * c₂ * c₂))]⟩,
       ⟨2, 3, [((((2 : K) * c₁ * s)) / (c₂)), (((-(129 : K) * (v₁ : K) * c₁ * c₁ * c₂ - (24 : K) * (v₃ : K) * c₁ * c₁ * c₂ - (81 : K) * c₁ * c₁ * c₂ + (24 : K) * c₁ * c₁ * s)) / ((2 : K) * c₂ * c₂))]⟩,
       ⟨1, 2, [(((-(3 : K) * c₁)) / (c₂))]⟩,
       ⟨2, 4, [(((-(54 : K) * c₁ * s)) / (c₂)), ((((1620 : K) * (v₁ : K) * c₁ * c₁ * c₂ + (972 : K) * (v₃ : K) * c₁ * c₁ * c₂ + (1863 : K) * c₁ * c₁ * c₂ - (972 : K) * c₁ * c₁ * s)) / ((2 : K) * c₂ * c₂))]⟩,
       ⟨1, 4, [(((-(54 : K) * c₁ * c₁ * s)) / (c₂ * c₂))]⟩,
       ⟨1, 5, [(((-(1458 : K) * (v₁ : K) * c₁ * c₁ * s + (1458 : K) * (v₃ : K) * c₁ * c₁ * s - (1458 : K) * c₁ * c₁ * s)) / (c₂))]⟩,
       ⟨1, 5, [(((-(36 : K) * c₁ * s * s)) / (c₂))]⟩,
       ⟨1, 4, [(((-(54 : K) * c₁ * s)) / (c₂))]⟩,
       ⟨1, 4, [(((-(54 : K) * c₁ * s)) / (c₂))]⟩,
       ⟨1, 1, [(-(27 : K) * (v₁ : K) * c₂ + (27 : K) * (v₃ : K) * c₂ - (27 : K) * c₂)]⟩,
       ⟨1, 1, [(((-(2 : K) * c₂ * s)) / ((3 : K) * c₁))]⟩,
       ⟨1, 0, [(((-c₂)) / (c₁))]⟩,
       ⟨1, -1, [(((-(1 : K))) / ((27 : K) * c₂ * ((v₁ : K) - (v₃ : K) + (1 : K))))]⟩,
       ⟨1, -1, [(((-(3 : K) * c₁)) / ((2 : K) * c₂ * s))]⟩,
       ⟨1, 0, [(((-c₁)) / (c₂))]⟩,
       ⟨⟨1, -1, [(((-(4 : K))) / ((9 : K) * c₂ * ((v₁ : K) - (v₃ : K) + (1 : K))))]⟩, ⟨1, 0, [(((-(9 : K) * c₁ * c₁)) / (c₂ * s))]⟩, ⟨1, -1, [(((-(4 : K) * s)) / ((81 : K) * c₁ * c₂ * ((v₁ : K) - (v₃ : K) + (1 : K))))]⟩, ⟨1, 0, [(((-c₁)) / (c₂))]⟩⟩,
       ⟨⟨1, 1, [(-(27 : K) * (v₁ : K) * c₂ + (27 : K) * (v₃ : K) * c₂ - (27 : K) * c₂)]⟩, ⟨1, 0, [((v₁ : K) * c₁ * c₂ - (v₃ : K) * c₁ * c₂ + c₁ * c₂)]⟩, ⟨1, 1, [(((27 : K)) / (c₂))]⟩, ⟨1, 0, [(((-c₁)) / (c₂))]⟩⟩,
       ⟨⟨1, 1, [(((-(2 : K) * c₂ * s)) / ((3 : K) * c₁))]⟩, ⟨1, 2, [(-(3 : K) * c₂)]⟩, ⟨1, 1, [((((2 : K) * s)) / ((3 : K) * c₁))]⟩, ⟨1, 2, [(3 : K)]⟩⟩⟩ := by
  dsimp (config := { zeta := true, beta := true, iota := true, proj := true }) only [B1StepStgCond]
  try generalize h__d1 : ((v₁ : K) - (v₃ : K) + (1 : K)) = d__1 at *
  try generalize h__d3 : ((c₂ * (v₃ : K)) + s) = d__3 at *
  refine ⟨⟨by omega, by omega, by omega, by omega, by omega, by omega,
      by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
      by omega, by omega, by omega, by omega⟩,
     ⟨by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero ((by norm_num : (4 : K) ≠ 0)) hs) (mul_ne_zero ((by norm_num : (3 : K) ≠ 0)) hc1))⟩, by b1_jp,
      (by b1_om), by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero ((by norm_num : (-2 : K) ≠ 0)) hs) (mul_ne_zero ((by norm_num : (3 : K) ≠ 0)) hc2))⟩, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (8 : K) ≠ 0)) hc1) hs) ((by norm_num : (9 : K) ≠ 0)))⟩, by b1_jp,
      (by b1_om), by b1_jp⟩,
     ⟨⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-24 : K) ≠ 0)) hc1) hs) (hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-24 : K) ≠ 0)) hc1) hs) (hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-24 : K) ≠ 0)) hc1) hs) (hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal mul_ne_zero ((by norm_num : (8 : K) ≠ 0)) hs, by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal mul_ne_zero ((by norm_num : (8 : K) ≠ 0)) hs, by b1_om, by b1_om, by b1_eq⟩,
      by b1_jp,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero ((by norm_num : (-3 : K) ≠ 0)) hc1) (hc2)), by b1_om, by b1_om, by b1_eq⟩⟩,
     ⟨by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev⟩,
     ⟨by b1_jp, (by b1_om), by b1_jp, by b1_jp,
      by b1_jp, (by b1_om), by b1_jp,
      by b1_jp, by b1_jp, (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_zto, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-1458 : K) ≠ 0)) hs) hc1) hc1) hv_nz1) (hc2))⟩, by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp⟩,
     ⟨⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (54 : K) ≠ 0)) hs) hc1) hc1) (mul_ne_zero (hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (54 : K) ≠ 0)) hs) hc1) hc1) (mul_ne_zero (hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (54 : K) ≠ 0)) hs) hc1) hc1) (mul_ne_zero (hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal mul_ne_zero (mul_ne_zero ((by norm_num : (-27 : K) ≠ 0)) hc2) hv_nz1, by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-2 : K) ≠ 0)) hc2) hs) (mul_ne_zero ((by norm_num : (3 : K) ≠ 0)) hc1)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero ((by norm_num : (-1 : K) ≠ 0)) hc2) (hc1)), by b1_om, by b1_om, by b1_eq⟩,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp⟩⟩

set_option linter.unusedVariables false in
set_option maxHeartbeats 2400000 in
private theorem c2a_neg_lt_R2_cond {K : Type u} [Field K] [CharZero K]
    (v₁ v₂ v₃ : ℤ) {c₁ c₂ s : K}
    (hc1 : c₁ ≠ 0) (hc2 : c₂ ≠ 0) (hs : s ≠ 0)
    (hv1 : 0 ≤ v₁)
    (hv2 : v₂ = v₁)
    (hv3n : v₃ < 0)
    (hcmp : v₁ + v₃ + 1 < 0)
    (hv_nz1 : ((v₁ : K) - (v₃ : K) + (1 : K)) ≠ 0)
    (hv_nz2 : (v₃ : K) ≠ 0)
    (hs_nz1 : ((c₂ * (v₃ : K)) + s) ≠ 0) :
    B1StepStgCond ⟨.XE (.TL), .XR, .XE (.TL), .XL, .XL, .XE (.TR), .XL, .XR, .XR, .XR, .XE (.TR), .XL, .XL, .XR, .XL, .XR⟩ (v₁) (v₁) (v₃) (c₁) c₂
      ⟨(-v₃), 0, (-v₁), (-v₁ + v₃ - 1)⟩ ⟨(-2 * v₁ + 2 * v₂), (v₁ + v₂ - v₃ + 2), (-2 * v₁ + v₃ - 1), (v₁ - v₂)⟩ ⟨(-v₁ + v₂ - v₃), (v₂ - v₃ + 1), (-v₁), 0⟩
      ⟨⟨2, 0, [(-(2 : K))]⟩, ⟨2, 1, [(-(2 : K) * c₁)]⟩, ⟨4, 0, [(((1 : K)) / (c₂))]⟩, ⟨4, 1, [((c₁) / (c₂))]⟩⟩
      ⟨⟨1, 1, [(-(27 : K) * (v₁ : K) * c₂ + (27 : K) * (v₃ : K) * c₂ - (27 : K) * c₂)]⟩, ⟨1, 0, [((v₁ : K) * c₁ * c₂ - (v₃ : K) * c₁ * c₂ + c₁ * c₂)]⟩, ⟨1, 1, [(((27 : K)) / (c₂))]⟩, ⟨1, 0, [(((-c₁)) / (c₂))]⟩⟩
      ⟨⟨1, 0, [(-(3 : K))]⟩, ⟨1, 0, [(((-(3 : K) * c₁)) / ((2 : K)))]⟩, ⟨1, 1, [(((-(6 : K) * c₁)) / (c₂ * c₂))]⟩, ⟨1, 1, [(((-(3 : K) * c₁ * c₁)) / (c₂ * c₂))]⟩⟩
      ⟨(-v₃), (v₁ - v₂ - v₃), (-v₂ - v₃), (v₁ - 2 * v₂ - v₃ - 1)⟩ ⟨(-2 * v₁ + 2 * v₂), (v₁ - v₃ + 1), (-2 * v₁ - 1), (v₁ - 2 * v₂ - v₃ - 1)⟩ ⟨(-3 * v₁ + 3 * v₂ + v₃), (2 * v₂ + 2), (-3 * v₁ + 2 * v₂ + 2 * v₃), (v₂ + v₃ + 1)⟩
      ⟨⟨1, 1, [(((-(2 : K) * c₁)) / (c₂))]⟩,
       ⟨1, 1, [((27 : K) * (v₁ : K) * c₁ - (27 : K) * (v₃ : K) * c₁ + (27 : K) * c₁)]⟩,
       ⟨1, 1, [((((9 : K) * c₁ * c₁)) / (c₂ * c₂))]⟩,
       ⟨1, 1, [((54 : K) * (v₁ : K) * c₂ - (54 : K) * (v₃ : K) * c₂ + (54 : K) * c₂)]⟩,
       ⟨1, 0, [(((-(3 : K))) / (c₂))]⟩,
       ⟨1, 2, [((((162 : K) * c₁ * c₁)) / (c₂ * c₂ * c₂))]⟩,
       ⟨1, 2, [(((-(6 : K) * c₁ * c₁)) / (c₂ * c₂ * c₂))]⟩,
       ⟨1, 1, [((((3 : K) * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂))]⟩,
       ⟨1, 2, [(-(162 : K) * (v₁ : K) * c₁ + (162 : K) * (v₃ : K) * c₁ - (162 : K) * c₁)]⟩,
       ⟨1, 2, [(((-(9 : K) * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 3, [((((162 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ - (162 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ + (162 : K) * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂))]⟩,
       ⟨1, 1, [((81 : K) * (v₁ : K) * c₁ * c₁ - (81 : K) * (v₃ : K) * c₁ * c₁ + (81 : K) * c₁ * c₁)]⟩,
       ⟨1, 1, [((3 : K) * (v₁ : K) * c₁ * c₁ - (3 : K) * (v₃ : K) * c₁ * c₁ + (3 : K) * c₁ * c₁)]⟩,
       ⟨1, 3, [(((-(486 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ + (486 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ - (486 : K) * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂))]⟩,
       ⟨1, 2, [((54 : K) * (v₁ : K) * c₁ * c₂ - (54 : K) * (v₃ : K) * c₁ * c₂ + (54 : K) * c₁ * c₂)]⟩,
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
       ⟨1, 1, [((54 : K) * (v₁ : K) * c₂ - (54 : K) * (v₃ : K) * c₂ + (54 : K) * c₂)]⟩,
       ⟨1, 2, [((162 : K) * (v₁ : K) * c₁ - (162 : K) * (v₃ : K) * c₁ + (162 : K) * c₁)]⟩,
       ⟨1, 2, [((((162 : K) * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂))]⟩,
       ⟨1, 2, [((((162 : K) * c₁ * c₁)) / (c₂ * c₂))]⟩,
       ⟨1, 1, [((((3 : K) * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂))]⟩,
       ⟨1, 3, [(((-(18 : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 2, [(((-(6 : K) * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂))]⟩,
       ⟨1, 4, [(((-(972 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 4, [(((-(1458 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂ * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 5, [(((-(78732 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (78732 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (78732 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 5, [((((2916 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (2916 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (2916 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 4, [(((-(1458 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 3, [((((486 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ - (486 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ + (486 : K) * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂))]⟩,
       ⟨1, 1, [(-(54 : K) * (v₁ : K) * c₂ + (54 : K) * (v₃ : K) * c₂ - (54 : K) * c₂)]⟩,
       ⟨1, 1, [((((2 : K) * (v₁ : K) * c₂ * c₂ - (2 : K) * (v₃ : K) * c₂ * c₂ + (2 : K) * c₂ * c₂)) / (c₁))]⟩,
       ⟨1, -1, [((((v₁ : K) * c₂ * c₂ * c₂ * c₂ - (v₃ : K) * c₂ * c₂ * c₂ * c₂ + c₂ * c₂ * c₂ * c₂)) / ((3 : K) * c₁ * c₁ * c₁))]⟩,
       ⟨1, -1, [(((-(1 : K))) / ((54 : K) * c₂ * ((v₁ : K) - (v₃ : K) + (1 : K))))]⟩,
       ⟨1, -1, [((c₁) / ((2 : K) * c₂ * c₂ * ((v₁ : K) - (v₃ : K) + (1 : K))))]⟩,
       ⟨1, 1, [((((3 : K) * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂ * c₂ * ((v₁ : K) - (v₃ : K) + (1 : K))))]⟩,
       ⟨⟨1, 0, [(-(1 : K))]⟩, ⟨1, 1, [((((27 : K) * c₁ * c₁)) / (c₂))]⟩, ⟨1, -1, [(((1 : K)) / ((18 : K) * c₂ * c₂ * ((v₁ : K) - (v₃ : K) + (1 : K))))]⟩, ⟨1, 0, [(((-(3 : K) * c₁ * c₁)) / ((2 : K) * c₂ * c₂ * c₂ * ((v₁ : K) - (v₃ : K) + (1 : K))))]⟩⟩,
       ⟨⟨1, 1, [(-(54 : K) * (v₁ : K) * c₂ + (54 : K) * (v₃ : K) * c₂ - (54 : K) * c₂)]⟩, ⟨1, 0, [(-c₁)]⟩, ⟨1, 2, [((((162 : K) * c₁ * c₁)) / (c₂ * c₂ * c₂))]⟩, ⟨1, 1, [((((3 : K) * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂ * c₂ * ((v₁ : K) - (v₃ : K) + (1 : K))))]⟩⟩,
       ⟨⟨1, 1, [((((2 : K) * (v₁ : K) * c₂ * c₂ - (2 : K) * (v₃ : K) * c₂ * c₂ + (2 : K) * c₂ * c₂)) / (c₁))]⟩, ⟨1, 0, [(-(v₁ : K) * c₂ * c₂ + (v₃ : K) * c₂ * c₂ - c₂ * c₂)]⟩, ⟨1, 1, [(((-(2 : K) * (v₁ : K) * c₂ + (2 : K) * (v₃ : K) * c₂ - (2 : K) * c₂)) / (c₁))]⟩, ⟨1, 0, [((v₁ : K) * c₂ - (v₃ : K) * c₂ + c₂)]⟩⟩⟩ := by
  dsimp (config := { zeta := true, beta := true, iota := true, proj := true }) only [B1StepStgCond]
  try generalize h__d1 : ((v₁ : K) - (v₃ : K) + (1 : K)) = d__1 at *
  try generalize h__d3 : ((c₂ * (v₃ : K)) + s) = d__3 at *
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
      ⟨by b1_om, by b1_nz_goal mul_ne_zero (mul_ne_zero ((by norm_num : (-162 : K) ≠ 0)) hc1) hv_nz1, by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal mul_ne_zero (mul_ne_zero ((by norm_num : (-162 : K) ≠ 0)) hc1) hv_nz1, by b1_om, by b1_om, by b1_eq⟩,
      by b1_jp,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (3 : K) ≠ 0)) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩⟩,
     ⟨by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev⟩,
     ⟨by b1_jp, (by b1_om), by b1_jp, by b1_jp,
      by b1_jp, (by b1_om), by b1_jp,
      by b1_jp, by b1_jp, (by b1_om), by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-972 : K) ≠ 0)) hc1) hc1) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2) hc2) hc2) hc2))⟩, by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp⟩,
     ⟨⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (1458 : K) ≠ 0)) hc1) hc1) hc1) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2) hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (1458 : K) ≠ 0)) hc1) hc1) hc1) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2) hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (1458 : K) ≠ 0)) hc1) hc1) hc1) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2) hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal mul_ne_zero (mul_ne_zero ((by norm_num : (-54 : K) ≠ 0)) hc2) hv_nz1, by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (2 : K) ≠ 0)) hc2) hc2) hv_nz1) (hc1)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2) hc2) hv_nz1) (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (3 : K) ≠ 0)) hc1) hc1) hc1)), by b1_om, by b1_om, by b1_eq⟩,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp⟩⟩

set_option linter.unusedVariables false in
set_option maxHeartbeats 2400000 in
private theorem c2a_neg_lt_R3_cond {K : Type u} [Field K] [CharZero K]
    (v₁ v₂ v₃ : ℤ) {c₁ c₂ s : K}
    (hc1 : c₁ ≠ 0) (hc2 : c₂ ≠ 0) (hs : s ≠ 0)
    (hv1 : 0 ≤ v₁)
    (hv2 : v₂ = v₁)
    (hv3n : v₃ < 0)
    (hcmp : v₁ + v₃ + 1 < 0)
    (hv_nz1 : ((v₁ : K) - (v₃ : K) + (1 : K)) ≠ 0)
    (hv_nz2 : (v₃ : K) ≠ 0)
    (hs_nz1 : ((c₂ * (v₃ : K)) + s) ≠ 0) :
    B1StepStgCond ⟨.XE (.TL), .XR, .XE (.TL), .XL, .XL, .XE (.TR), .XL, .XE (.TE 0), .XL, .XL, .XE (.TE 0), .XL, .XR, .XL, .XL, .XL⟩ (v₁) (v₁) (v₃) (c₁) c₂
      ⟨(-v₃), (v₁ - v₂ - v₃), (-v₂ - v₃), (v₁ - 2 * v₂ - v₃ - 1)⟩ ⟨(2 * v₁ - 2 * v₂ - 2 * v₃), (3 * v₁ - 2 * v₂ - 2 * v₃ + 1), (-v₂), (v₁ - v₂)⟩ ⟨(v₁ - v₂ - v₃), (v₁ - v₂ - v₃), (-v₂), (-v₂ - 1)⟩
      ⟨⟨1, 0, [(-(1 : K))]⟩, ⟨1, 1, [((((27 : K) * c₁ * c₁)) / (c₂))]⟩, ⟨1, -1, [(((1 : K)) / ((18 : K) * c₂ * c₂ * ((v₁ : K) - (v₃ : K) + (1 : K))))]⟩, ⟨1, 0, [(((-(3 : K) * c₁ * c₁)) / ((2 : K) * c₂ * c₂ * c₂ * ((v₁ : K) - (v₃ : K) + (1 : K))))]⟩⟩
      ⟨⟨1, -1, [(((-(4 : K))) / ((9 : K) * c₂ * ((v₁ : K) - (v₃ : K) + (1 : K))))]⟩, ⟨1, 0, [(((-(9 : K) * c₁ * c₁)) / (c₂ * s))]⟩, ⟨1, -1, [(((-(4 : K) * s)) / ((81 : K) * c₁ * c₂ * ((v₁ : K) - (v₃ : K) + (1 : K))))]⟩, ⟨1, 0, [(((-c₁)) / (c₂))]⟩⟩
      ⟨⟨1, 0, [(((-(4 : K))) / ((3 : K)))]⟩, ⟨1, 1, [((((12 : K) * c₁ * c₁)) / (c₂ * s))]⟩, ⟨1, 0, [(((1 : K)) / ((3 : K) * c₂))]⟩, ⟨1, 1, [(((-(3 : K) * c₁ * c₁)) / (s * c₂ * c₂))]⟩⟩
      ⟨(2 * v₁ - 3 * v₂ - 2 * v₃ - 1), (3 * v₁ - 3 * v₂ - 2 * v₃), (v₁ - 3 * v₂ - v₃ - 1), (2 * v₁ - 3 * v₂ - v₃ - 1)⟩ ⟨(v₂ - v₃ + 1), (v₁ + v₂ - v₃ + 2), (-2 * v₂ - v₃ - 1), (v₁ - 2 * v₂ - v₃ - 1)⟩ ⟨(-v₃), (v₂ + 1), (-v₂), v₃⟩
      ⟨⟨1, 0, [((((3 : K) * c₁ * c₁)) / ((2 : K) * c₂ * c₂ * c₂ * ((v₁ : K) - (v₃ : K) + (1 : K))))]⟩,
       ⟨1, -1, [((((4 : K) * c₁)) / ((9 : K) * c₂ * c₂ * ((v₁ : K) - (v₃ : K) + (1 : K))))]⟩,
       ⟨1, 1, [((((4 : K) * c₁ * c₁)) / (s * c₂ * c₂))]⟩,
       ⟨1, -1, [(((4 : K)) / ((9 : K) * c₂ * ((v₁ : K) - (v₃ : K) + (1 : K))))]⟩,
       ⟨1, -1, [(((-(2 : K))) / ((27 : K) * c₂ * c₂ * ((v₁ : K) - (v₃ : K) + (1 : K))))]⟩,
       ⟨1, 0, [(((-(4 : K) * c₁)) / ((27 : K) * c₂ * c₂ * c₂ * ((v₁ : K) - (v₃ : K) + (1 : K))))]⟩,
       ⟨1, 0, [(((-c₁ * c₁)) / ((2 : K) * c₂ * c₂ * c₂ * c₂ * ((v₁ : K) - (v₃ : K) + (1 : K))))]⟩,
       ⟨1, 1, [((((3 : K) * c₁ * c₁ * c₁)) / (s * c₂ * c₂ * c₂))]⟩,
       ⟨1, -1, [((((8 : K) * c₁ * c₁)) / ((9 : K) * c₂ * c₂ * c₂ * c₂ * ((v₁ : K) - (v₃ : K) + (1 : K)) * ((v₁ : K) - (v₃ : K) + (1 : K))))]⟩,
       ⟨1, 1, [((((6 : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / (s * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ * ((v₁ : K) - (v₃ : K) + (1 : K))))]⟩,
       ⟨1, 1, [(((-(36 : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / (s * c₂ * c₂ * c₂ * c₂ * c₂ * ((v₁ : K) - (v₃ : K) + (1 : K))))]⟩,
       ⟨1, 0, [(((-(16 : K) * c₁ * c₁ * c₁)) / ((3 : K) * s * c₂ * c₂ * c₂ * ((v₁ : K) - (v₃ : K) + (1 : K))))]⟩,
       ⟨1, 0, [((((18 : K) * c₁ * c₁ * c₁ * c₁)) / (s * c₂ * c₂ * c₂ * c₂ * ((v₁ : K) - (v₃ : K) + (1 : K))))]⟩,
       ⟨1, 0, [((((8 : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / ((3 : K) * s * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ * ((v₁ : K) - (v₃ : K) + (1 : K)) * ((v₁ : K) - (v₃ : K) + (1 : K))))]⟩,
       ⟨1, 0, [(((-(12 : K) * c₁ * c₁)) / (c₂ * c₂ * ((v₁ : K) - (v₃ : K) + (1 : K))))]⟩,
       ⟨1, 0, [((((2 : K) * c₁ * c₁)) / (c₂ * c₂ * c₂ * ((v₁ : K) - (v₃ : K) + (1 : K))))]⟩,
       ⟨1, 0, [(((-(27 : K) * (v₁ : K) * c₂ * c₂ * c₂ + (27 : K) * (v₃ : K) * c₂ * c₂ * c₂ - (27 : K) * c₂ * c₂ * c₂)) / ((4 : K) * c₁))]⟩,
       ⟨1, 1, [(((-(6 : K) * (v₁ : K) * c₁ * c₂ + (6 : K) * (v₃ : K) * c₁ * c₂ - (6 : K) * c₁ * c₂)) / (s))]⟩,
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
       ⟨1, -1, [(((-(2 : K) * c₁)) / ((27 : K) * c₂ * c₂ * ((v₁ : K) - (v₃ : K) + (1 : K))))]⟩,
       ⟨1, -1, [(((10 : K)) / ((27 : K) * c₂ * ((v₁ : K) - (v₃ : K) + (1 : K))))]⟩,
       ⟨1, -1, [(((-(20 : K) * c₁ * c₁)) / ((27 : K) * c₂ * c₂ * c₂ * c₂ * ((v₁ : K) - (v₃ : K) + (1 : K)) * ((v₁ : K) - (v₃ : K) + (1 : K))))]⟩,
       ⟨1, 0, [(((-(4 : K) * c₁ * c₁)) / ((27 : K) * c₂ * c₂ * c₂ * ((v₁ : K) - (v₃ : K) + (1 : K))))]⟩,
       ⟨1, 0, [(1 : K)]⟩,
       ⟨1, 1, [((((3 : K) * c₁ * c₁ * c₁)) / (s * c₂ * c₂ * c₂))]⟩,
       ⟨1, 1, [(((-(3 : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / ((2 : K) * s * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ * ((v₁ : K) - (v₃ : K) + (1 : K))))]⟩,
       ⟨1, 1, [((((3 : K) * c₁ * c₁ * c₁)) / (s * c₂ * c₂ * c₂))]⟩,
       ⟨1, 1, [((((19 : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / ((18 : K) * s * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ * ((v₁ : K) - (v₃ : K) + (1 : K))))]⟩,
       ⟨1, 1, [(((-(8 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / ((9 : K) * s * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ * ((v₁ : K) - (v₃ : K) + (1 : K)) * ((v₁ : K) - (v₃ : K) + (1 : K))))]⟩,
       ⟨1, 0, [((((19 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / ((243 : K) * s * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ * ((v₁ : K) - (v₃ : K) + (1 : K)) * ((v₁ : K) - (v₃ : K) + (1 : K))))]⟩,
       ⟨1, 1, [((((19 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / ((9 : K) * s * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ * ((v₁ : K) - (v₃ : K) + (1 : K)) * ((v₁ : K) - (v₃ : K) + (1 : K))))]⟩,
       ⟨1, 1, [((((6 : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / (s * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ * ((v₁ : K) - (v₃ : K) + (1 : K))))]⟩,
       ⟨1, 1, [((((6 : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / (s * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ * ((v₁ : K) - (v₃ : K) + (1 : K))))]⟩,
       ⟨1, -1, [((((19 : K) * c₂)) / ((216 : K) * c₁))]⟩,
       ⟨1, 0, [(((19 : K)) / ((8 : K)))]⟩,
       ⟨1, 0, [((((27 : K) * (v₁ : K) * c₂ * c₂ * c₂ - (27 : K) * (v₃ : K) * c₂ * c₂ * c₂ + (27 : K) * c₂ * c₂ * c₂)) / ((4 : K) * c₁ * c₁))]⟩,
       ⟨1, 1, [((((216 : K) * c₁)) / ((19 : K) * c₂))]⟩,
       ⟨1, 0, [(((8 : K)) / ((19 : K)))]⟩,
       ⟨1, 0, [((((4 : K) * c₁ * c₁)) / ((27 : K) * c₂ * c₂ * c₂ * ((v₁ : K) - (v₃ : K) + (1 : K))))]⟩,
       ⟨⟨1, 0, [((((96 : K) * c₁)) / ((19 : K) * c₂ * c₂ * ((v₁ : K) - (v₃ : K) + (1 : K))))]⟩, ⟨1, 0, [(((-(96 : K) * c₁ * c₁)) / ((19 : K) * c₂ * c₂ * ((v₁ : K) - (v₃ : K) + (1 : K))))]⟩, ⟨1, 0, [(((-(16 : K) * c₁)) / ((19 : K) * c₂ * c₂ * c₂ * ((v₁ : K) - (v₃ : K) + (1 : K))))]⟩, ⟨1, 0, [((((16 : K) * c₁ * c₁)) / ((19 : K) * c₂ * c₂ * c₂ * ((v₁ : K) - (v₃ : K) + (1 : K))))]⟩⟩,
       ⟨⟨1, -1, [((((19 : K) * c₂)) / ((216 : K) * c₁))]⟩, ⟨1, -1, [(((-(19 : K) * c₂)) / ((216 : K)))]⟩, ⟨1, 0, [(((-(4 : K) * c₁)) / ((27 : K) * c₂ * c₂ * c₂ * ((v₁ : K) - (v₃ : K) + (1 : K))))]⟩, ⟨1, 0, [((((4 : K) * c₁ * c₁)) / ((27 : K) * c₂ * c₂ * c₂ * ((v₁ : K) - (v₃ : K) + (1 : K))))]⟩⟩,
       ⟨⟨1, 0, [(((19 : K)) / ((8 : K)))]⟩, ⟨1, 1, [(((-(57 : K) * (v₁ : K) * c₁ * c₂ + (57 : K) * (v₃ : K) * c₁ * c₂ - (57 : K) * c₁ * c₂)) / ((4 : K) * s))]⟩, ⟨1, 0, [(((-(27 : K))) / ((8 : K) * c₂))]⟩, ⟨1, 1, [((((81 : K) * (v₁ : K) * c₁ - (81 : K) * (v₃ : K) * c₁ + (81 : K) * c₁)) / ((4 : K) * s))]⟩⟩⟩ := by
  dsimp (config := { zeta := true, beta := true, iota := true, proj := true }) only [B1StepStgCond]
  try generalize h__d1 : ((v₁ : K) - (v₃ : K) + (1 : K)) = d__1 at *
  try generalize h__d3 : ((c₂ * (v₃ : K)) + s) = d__3 at *
  refine ⟨⟨by omega, by omega, by omega, by omega, by omega, by omega,
      by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
      by omega, by omega, by omega, by omega⟩,
     ⟨by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero ((by norm_num : (-2 : K) ≠ 0)) (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (27 : K) ≠ 0)) hc2) hc2) hv_nz1))⟩, by b1_jp,
      (by b1_om), by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-1 : K) ≠ 0)) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (2 : K) ≠ 0)) hc2) hc2) hc2) hc2) hv_nz1))⟩, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (18 : K) ≠ 0)) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hs) hc2) hc2) hc2) hc2) hv_nz1))⟩, by b1_jp,
      (by b1_om), by b1_jp⟩,
     ⟨⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (8 : K) ≠ 0)) hc1) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (3 : K) ≠ 0)) hs) hc2) hc2) hc2) hc2) hc2) hc2) hc2) hv_nz1) hv_nz1)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (8 : K) ≠ 0)) hc1) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (3 : K) ≠ 0)) hs) hc2) hc2) hc2) hc2) hc2) hc2) hc2) hv_nz1) hv_nz1)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (8 : K) ≠ 0)) hc1) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (3 : K) ≠ 0)) hs) hc2) hc2) hc2) hc2) hc2) hc2) hc2) hv_nz1) hv_nz1)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (8 : K) ≠ 0)) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (9 : K) ≠ 0)) hc2) hc2) hc2) hc2) hv_nz1) hv_nz1)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (8 : K) ≠ 0)) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (9 : K) ≠ 0)) hc2) hc2) hc2) hc2) hv_nz1) hv_nz1)), by b1_om, by b1_om, by b1_eq⟩,
      by b1_jp,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (3 : K) ≠ 0)) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (hs) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩⟩,
     ⟨by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev⟩,
     ⟨by b1_jp, ⟨by b1_om, by b1_om, by b1_om, by b1_zto, by b1_nz_goal (div_ne_zero ((by norm_num : (10 : K) ≠ 0)) (mul_ne_zero (mul_ne_zero ((by norm_num : (27 : K) ≠ 0)) hc2) hv_nz1))⟩, by b1_jp, by b1_jp,
      by b1_jp, (by b1_om), by b1_jp,
      by b1_jp, by b1_jp, (by b1_om), by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_zto, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (19 : K) ≠ 0)) hc1) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (18 : K) ≠ 0)) hs) hc2) hc2) hc2) hc2) hc2) hc2) hv_nz1))⟩, by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp⟩,
     ⟨⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (8 : K) ≠ 0)) hc1) hc1) hc1) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (9 : K) ≠ 0)) hs) hc2) hc2) hc2) hc2) hc2) hc2) hc2) hc2) hc2) hv_nz1) hv_nz1)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (8 : K) ≠ 0)) hc1) hc1) hc1) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (9 : K) ≠ 0)) hs) hc2) hc2) hc2) hc2) hc2) hc2) hc2) hc2) hc2) hv_nz1) hv_nz1)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (8 : K) ≠ 0)) hc1) hc1) hc1) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (9 : K) ≠ 0)) hs) hc2) hc2) hc2) hc2) hc2) hc2) hc2) hc2) hc2) hv_nz1) hv_nz1)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero ((by norm_num : (19 : K) ≠ 0)) hc2) (mul_ne_zero ((by norm_num : (216 : K) ≠ 0)) hc1)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero ((by norm_num : (19 : K) ≠ 0)) ((by norm_num : (8 : K) ≠ 0))), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (27 : K) ≠ 0)) hc2) hc2) hc2) hv_nz1) (mul_ne_zero (mul_ne_zero ((by norm_num : (4 : K) ≠ 0)) hc1) hc1)), by b1_om, by b1_om, by b1_eq⟩,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp⟩⟩

set_option maxHeartbeats 1600000 in
theorem classB1_c2a_neg_lt_norm {K : Type u} [Field K] [CharZero K]
    {F₀ F₁ F₂ F₃ : RatFunc K} {v₁ v₂ v₃ : ℤ} {c₁ c₂ : K}
    (hc1 : c₁ ≠ 0) (hc2 : c₂ ≠ 0)
    (hF₀ : HasOrdVal F₀ 0 1) (hF₁ : HasOrdVal F₁ v₁ c₁)
    (hF₂ : HasOrdVal F₂ v₂ c₂) (hF₃ : HasOrdVal F₃ v₃ 1)
    (hv1 : 0 ≤ v₁) (hv2 : v₂ = v₁) (hv3n : v₃ < 0) (hcmp : v₁ + v₃ + 1 < 0) :
    B1NormGoal F₀ F₁ F₂ F₃ := by
  rw [hv2] at hF₂
  have hv_nz1 : ((v₁ : K) - (v₃ : K) + (1 : K)) ≠ 0 := by
    have heq : ((v₁ : K) - (v₃ : K) + (1 : K)) = (((v₁ - v₃ + (1 : ℤ)) : ℤ) : K) := by push_cast; ring
    rw [heq]; exact Int.cast_ne_zero.mpr (by omega)
  have hv_nz2 : (v₃ : K) ≠ 0 := by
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
  have hcM0 := c2a_neg_lt_M0_cond v₁ v₂ v₃ hc1 hc2 hs hv1 hv2 hv3n hcmp hv_nz1 hv_nz2 hs_nz1
  have hM0 := mkB1CurveBlockA_xtK hF₀ hF₁ hF₂ hF₃ 4 (by b1_om) (-v₁) (-v₁ + v₃ - 1) 1 (by b1_om) 0 1
    (C_k := (((1 : K)) / (c₂))) (D_k := ((c₁) / (c₂))) (div_ne_zero ((by norm_num : (1 : K) ≠ 0)) (hc2)) (div_ne_zero (hc1) (hc2)) (.XL) (.XE (.TE 0)) hcM0.1 hcM0.2.1
    (-v₃) 0 _ _ (by b1_om) (by b1_om) hcM0.2.2.1 hcM0.2.2.2
  have hcM1 := c2a_neg_lt_M1_cond v₁ v₂ v₃ hc1 hc2 hs hv1 hv2 hv3n hcmp hv_nz1 hv_nz2 hs_nz1
  have hM1 := mkB1CurveBlockA_xtK hF₀ hF₁ hF₂ hF₃ 4 (by b1_om) (-v₁) (-v₁ + v₃ - 1) 1 (by b1_om) 0 1
    (C_k := (((2 : K)) / (c₂))) (D_k := ((c₁) / (c₂))) (div_ne_zero ((by norm_num : (2 : K) ≠ 0)) (hc2)) (div_ne_zero (hc1) (hc2)) (.XL) (.XE (.TE 0)) hcM1.1 hcM1.2.1
    (-v₃) 0 _ _ (by b1_om) (by b1_om) hcM1.2.2.1 hcM1.2.2.2
  have hcM2 := c2a_neg_lt_M2_cond v₁ v₂ v₃ hc1 hc2 hs hv1 hv2 hv3n hcmp hv_nz1 hv_nz2 hs_nz1
  have hM2 := mkB1CurveBlockA_xtK hF₀ hF₁ hF₂ hF₃ 4 (by b1_om) (-v₁) (-v₁ + v₃ - 1) 1 (by b1_om) 0 1
    (C_k := (((1 : K)) / (c₂))) (D_k := ((((2 : K) * c₁)) / (c₂))) (div_ne_zero ((by norm_num : (1 : K) ≠ 0)) (hc2)) (div_ne_zero ((by have h_fac : ((2 : K) * c₁) = (2 : K) * c₁ := (by ring); rw [h_fac]; exact mul_ne_zero ((by norm_num : (2 : K) ≠ 0)) hc1 : ((2 : K) * c₁) ≠ 0)) (hc2)) (.XL) (.XE (.TE 0)) hcM2.1 hcM2.2.1
    (-v₃) 0 _ _ (by b1_om) (by b1_om) hcM2.2.2.1 hcM2.2.2.2
  have hcM3 := c2a_neg_lt_M3_cond v₁ v₂ v₃ hc1 hc2 hs hv1 hv2 hv3n hcmp hv_nz1 hv_nz2 hs_nz1
  have hM3 := mkB1CurveBlockA_xtK hF₀ hF₁ hF₂ hF₃ 4 (by b1_om) (-v₁) (-v₁ + v₃ - 1) 1 (by b1_om) 0 1
    (C_k := (((3 : K)) / (c₂))) (D_k := ((c₁) / (c₂))) (div_ne_zero ((by norm_num : (3 : K) ≠ 0)) (hc2)) (div_ne_zero (hc1) (hc2)) (.XL) (.XE (.TE 0)) hcM3.1 hcM3.2.1
    (-v₃) 0 _ _ (by b1_om) (by b1_om) hcM3.2.2.1 hcM3.2.2.2
  have hcM4 := c2a_neg_lt_M4_cond v₁ v₂ v₃ hc1 hc2 hs hv1 hv2 hv3n hcmp hv_nz1 hv_nz2 hs_nz1
  have hM4 := mkB1CurveBlockA_xtK hF₀ hF₁ hF₂ hF₃ 4 (by b1_om) (-v₁) (-v₁ + v₃ - 1) 1 (by b1_om) 0 1
    (C_k := (((1 : K)) / (c₂))) (D_k := ((((3 : K) * c₁)) / (c₂))) (div_ne_zero ((by norm_num : (1 : K) ≠ 0)) (hc2)) (div_ne_zero ((by have h_fac : ((3 : K) * c₁) = (3 : K) * c₁ := (by ring); rw [h_fac]; exact mul_ne_zero ((by norm_num : (3 : K) ≠ 0)) hc1 : ((3 : K) * c₁) ≠ 0)) (hc2)) (.XL) (.XE (.TE 0)) hcM4.1 hcM4.2.1
    (-v₃) 0 _ _ (by b1_om) (by b1_om) hcM4.2.2.1 hcM4.2.2.2
  have hcM5 := c2a_neg_lt_M5_cond v₁ v₂ v₃ hc1 hc2 hs hv1 hv2 hv3n hcmp hv_nz1 hv_nz2 hs_nz1
  have hM5 := mkB1CurveBlockA_xtK hF₀ hF₁ hF₂ hF₃ 4 (by b1_om) 1 v₃ 1 (by b1_om) 0 1
    (C_k := ((s) / (c₂))) (D_k := ((((3 : K) * c₁)) / (c₂))) (div_ne_zero (hs) (hc2)) (div_ne_zero ((by have h_fac : ((3 : K) * c₁) = (3 : K) * c₁ := (by ring); rw [h_fac]; exact mul_ne_zero ((by norm_num : (3 : K) ≠ 0)) hc1 : ((3 : K) * c₁) ≠ 0)) (hc2)) (.XL) (.XL) hcM5.1 hcM5.2.1
    (-v₃) 0 _ _ (by b1_om) (by b1_om) hcM5.2.2.1 hcM5.2.2.2
  have hL0 := b1_step_ord_xt_staged hF₀ hF₁ hF₂ hF₃ hM0.2.2 hM1.2.2 hM2.2.2 _ _ _ _ _ (c2a_neg_lt_L0_cond v₁ v₂ v₃ hc1 hc2 hs hv1 hv2 hv3n hcmp hv_nz1 hv_nz2 hs_nz1)
  have hL1 := b1_step_ord_xt_staged hF₀ hF₁ hF₂ hF₃ hL0.2.1 hM3.2.2 hM4.2.2 _ _ _ _ _ (c2a_neg_lt_L1_cond v₁ v₂ v₃ hc1 hc2 hs hv1 hv2 hv3n hcmp hv_nz1 hv_nz2 hs_nz1)
  have hL2 := b1_step_ord_xt_staged hF₀ hF₁ hF₂ hF₃ hL0.2.2.1 hL1.2.2.1 hM5.2.2 _ _ _ _ _ (c2a_neg_lt_L2_cond v₁ v₂ v₃ hc1 hc2 hs hv1 hv2 hv3n hcmp hv_nz1 hv_nz2 hs_nz1)
  have hL3 := b1_step_ord_xt_staged hF₀ hF₁ hF₂ hF₃ hL0.2.2.2 hL1.2.2.2 hL2.2.2.2 _ _ _ _ _ (c2a_neg_lt_L3_cond v₁ v₂ v₃ hc1 hc2 hs hv1 hv2 hv3n hcmp hv_nz1 hv_nz2 hs_nz1)
  have hR0 := b1_step_ord_xt_staged hF₀ hF₁ hF₂ hF₃ hM2.2.2 hM4.2.2 hM5.2.2 _ _ _ _ _ (c2a_neg_lt_R0_cond v₁ v₂ v₃ hc1 hc2 hs hv1 hv2 hv3n hcmp hv_nz1 hv_nz2 hs_nz1)
  have hR1 := b1_step_ord_xt_staged hF₀ hF₁ hF₂ hF₃ hM1.2.2 hM3.2.2 hR0.2.2.2 _ _ _ _ _ (c2a_neg_lt_R1_cond v₁ v₂ v₃ hc1 hc2 hs hv1 hv2 hv3n hcmp hv_nz1 hv_nz2 hs_nz1)
  have hR2 := b1_step_ord_xt_staged hF₀ hF₁ hF₂ hF₃ hM0.2.2 hR1.2.2.1 hR0.2.2.1 _ _ _ _ _ (c2a_neg_lt_R2_cond v₁ v₂ v₃ hc1 hc2 hs hv1 hv2 hv3n hcmp hv_nz1 hv_nz2 hs_nz1)
  have hR3 := b1_step_ord_xt_staged hF₀ hF₁ hF₂ hF₃ hR2.2.1 hR1.2.1 hR0.2.1 _ _ _ _ _ (c2a_neg_lt_R3_cond v₁ v₂ v₃ hc1 hc2 hs hv1 hv2 hv3n hcmp hv_nz1 hv_nz2 hs_nz1)
  refine finish_xt_chamber ⟨hM0.1, hM0.2.1⟩ ⟨hM1.1, hM1.2.1⟩ ⟨hM2.1, hM2.2.1⟩
    ⟨hM3.1, hM3.2.1⟩ ⟨hM4.1, hM4.2.1⟩ ⟨hM5.1, hM5.2.1⟩
    hL0.1 hL1.1 hL2.1 hL3.1 hR0.1 hR1.1 hR2.1 hR3.1 1 1 0 ?_
  simp only [leftPath, rightPath, step₁₂₃, step₁₂₄, step₁₃₄, step₂₃₄, onTriple, readTriple,
    Function.update_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Fin.isValue, Fin.reduceEq, ↓reduceIte]
  exact pgl2_of_ord_neK hL2.2.1 hR3.2.2.1 1 0 (by dsimp; omega)

set_option linter.unusedVariables false in
private theorem c2a_neg_eq_ne_M0_cond {K : Type u} [Field K] [CharZero K]
    (v₁ v₂ v₃ : ℤ) {c₁ c₂ s : K}
    (hc1 : c₁ ≠ 0) (hc2 : c₂ ≠ 0) (hs : s ≠ 0)
    (hv1 : 0 ≤ v₁)
    (hv2 : v₂ = v₁)
    (hv3 : v₃ = -v₁ - 1)
    (hc_nz : (c₁ + ((2 : K) * (c₂ * c₂) * (v₁ : K)) + ((2 : K) * (c₂ * c₂))) ≠ 0)
    (hv_nz1 : ((v₁ : K) + (1 : K)) ≠ 0)
    (hs_nz1 : (-((2 : K) * c₁) + ((27 : K) * (c₂ * c₂) * s * (v₁ : K)) + ((27 : K) * (c₂ * c₂) * s)) ≠ 0)
    (hs_nz2 : (-((46 : K) * c₁) + ((27 : K) * (c₂ * c₂) * s * (v₁ : K)) + ((27 : K) * (c₂ * c₂) * s) - ((8 : K) * (c₂ * c₂) * (v₁ : K)) - ((8 : K) * (c₂ * c₂))) ≠ 0)
    (hs_nz3 : (-((6 : K) * c₁) + ((27 : K) * (c₂ * c₂) * s * (v₁ : K)) + ((27 : K) * (c₂ * c₂) * s) - ((8 : K) * (c₂ * c₂) * (v₁ : K)) - ((8 : K) * (c₂ * c₂))) ≠ 0)
    (hs_nz4 : ((c₂ * (v₁ : K)) + c₂ - ((2 : K) * s)) ≠ 0) :
    XTCondQ (.XL) (-v₁ + v₃ - 1) ((v₁) * 1 + (-v₁)) ⟨4, 1, [((c₁) / (c₂))]⟩ ⟨4, 0, [(c₁) * ((((1 : K)) / (c₂)))]⟩ ∧
    XTCondQ (.XE (.TE 0)) (match (.XL : XTMode) with | .XL => (-v₁ + v₃ - 1) | .XR => (v₁) * 1 + (-v₁) | .XE _ => (-v₁ + v₃ - 1)) ((v₁) * 1 + (-v₁) + (-v₁ + v₃ - 1))
      (xtAddJ (.XL) ⟨4, 1, [((c₁) / (c₂))]⟩ ⟨4, 0, [(c₁) * ((((1 : K)) / (c₂)))]⟩) ⟨4, 0 + 1, [c₂ * ((((1 : K)) / (c₂))) * (((c₁) / (c₂)))]⟩ ∧
    JPDivOK (jpNeg (xtAddJ (.XE (.TE 0)) (xtAddJ (.XL) ⟨4, 1, [((c₁) / (c₂))]⟩ ⟨4, 0, [(c₁) * ((((1 : K)) / (c₂)))]⟩) ⟨4, 0 + 1, [c₂ * ((((1 : K)) / (c₂))) * (((c₁) / (c₂)))]⟩)) ⟨4, 1, [((c₁) / (c₂))]⟩ ⟨2, 0, [(-(2 : K))]⟩ ∧
    JPDivOK (jpMul ⟨2, 0, [(-(2 : K))]⟩ ⟨4, 1, [((c₁) / (c₂))]⟩) ⟨4, 0, [(((1 : K)) / (c₂))]⟩ ⟨2, 1, [(-(2 : K) * c₁)]⟩ := by
  try generalize h__d4 : (-((46 : K) * c₁) + ((27 : K) * (c₂ * c₂) * s * (v₁ : K)) + ((27 : K) * (c₂ * c₂) * s) - ((8 : K) * (c₂ * c₂) * (v₁ : K)) - ((8 : K) * (c₂ * c₂))) = d__4 at *
  try generalize h__d5 : (-((6 : K) * c₁) + ((27 : K) * (c₂ * c₂) * s * (v₁ : K)) + ((27 : K) * (c₂ * c₂) * s) - ((8 : K) * (c₂ * c₂) * (v₁ : K)) - ((8 : K) * (c₂ * c₂))) = d__5 at *
  try generalize h__d3 : (-((2 : K) * c₁) + ((27 : K) * (c₂ * c₂) * s * (v₁ : K)) + ((27 : K) * (c₂ * c₂) * s)) = d__3 at *
  try generalize h__d1 : (c₁ + ((2 : K) * (c₂ * c₂) * (v₁ : K)) + ((2 : K) * (c₂ * c₂))) = d__1 at *
  try generalize h__d6 : ((c₂ * (v₁ : K)) + c₂ - ((2 : K) * s)) = d__6 at *
  try generalize h__d2 : ((v₁ : K) + (1 : K)) = d__2 at *
  refine ⟨(by b1_om), ⟨by b1_om, by b1_om, by b1_om, by b1_zto, by b1_nz_goal (div_ne_zero (mul_ne_zero ((by norm_num : (2 : K) ≠ 0)) hc1) (hc2))⟩,
    ⟨by b1_om, by b1_nz_goal (div_ne_zero (hc1) (hc2)), by b1_om, by b1_om, by b1_eq⟩,
    ⟨by b1_om, by b1_nz_goal (div_ne_zero ((by norm_num : (1 : K) ≠ 0)) (hc2)), by b1_om, by b1_om, by b1_eq⟩⟩

set_option linter.unusedVariables false in
private theorem c2a_neg_eq_ne_M1_cond {K : Type u} [Field K] [CharZero K]
    (v₁ v₂ v₃ : ℤ) {c₁ c₂ s : K}
    (hc1 : c₁ ≠ 0) (hc2 : c₂ ≠ 0) (hs : s ≠ 0)
    (hv1 : 0 ≤ v₁)
    (hv2 : v₂ = v₁)
    (hv3 : v₃ = -v₁ - 1)
    (hc_nz : (c₁ + ((2 : K) * (c₂ * c₂) * (v₁ : K)) + ((2 : K) * (c₂ * c₂))) ≠ 0)
    (hv_nz1 : ((v₁ : K) + (1 : K)) ≠ 0)
    (hs_nz1 : (-((2 : K) * c₁) + ((27 : K) * (c₂ * c₂) * s * (v₁ : K)) + ((27 : K) * (c₂ * c₂) * s)) ≠ 0)
    (hs_nz2 : (-((46 : K) * c₁) + ((27 : K) * (c₂ * c₂) * s * (v₁ : K)) + ((27 : K) * (c₂ * c₂) * s) - ((8 : K) * (c₂ * c₂) * (v₁ : K)) - ((8 : K) * (c₂ * c₂))) ≠ 0)
    (hs_nz3 : (-((6 : K) * c₁) + ((27 : K) * (c₂ * c₂) * s * (v₁ : K)) + ((27 : K) * (c₂ * c₂) * s) - ((8 : K) * (c₂ * c₂) * (v₁ : K)) - ((8 : K) * (c₂ * c₂))) ≠ 0)
    (hs_nz4 : ((c₂ * (v₁ : K)) + c₂ - ((2 : K) * s)) ≠ 0) :
    XTCondQ (.XL) (-v₁ + v₃ - 1) ((v₁) * 1 + (-v₁)) ⟨4, 1, [((c₁) / (c₂))]⟩ ⟨4, 0, [(c₁) * ((((2 : K)) / (c₂)))]⟩ ∧
    XTCondQ (.XE (.TE 0)) (match (.XL : XTMode) with | .XL => (-v₁ + v₃ - 1) | .XR => (v₁) * 1 + (-v₁) | .XE _ => (-v₁ + v₃ - 1)) ((v₁) * 1 + (-v₁) + (-v₁ + v₃ - 1))
      (xtAddJ (.XL) ⟨4, 1, [((c₁) / (c₂))]⟩ ⟨4, 0, [(c₁) * ((((2 : K)) / (c₂)))]⟩) ⟨4, 0 + 1, [c₂ * ((((2 : K)) / (c₂))) * (((c₁) / (c₂)))]⟩ ∧
    JPDivOK (jpNeg (xtAddJ (.XE (.TE 0)) (xtAddJ (.XL) ⟨4, 1, [((c₁) / (c₂))]⟩ ⟨4, 0, [(c₁) * ((((2 : K)) / (c₂)))]⟩) ⟨4, 0 + 1, [c₂ * ((((2 : K)) / (c₂))) * (((c₁) / (c₂)))]⟩)) ⟨4, 1, [((c₁) / (c₂))]⟩ ⟨2, 0, [(-(3 : K))]⟩ ∧
    JPDivOK (jpMul ⟨2, 0, [(-(3 : K))]⟩ ⟨4, 1, [((c₁) / (c₂))]⟩) ⟨4, 0, [(((2 : K)) / (c₂))]⟩ ⟨2, 1, [(((-(3 : K) * c₁)) / ((2 : K)))]⟩ := by
  try generalize h__d4 : (-((46 : K) * c₁) + ((27 : K) * (c₂ * c₂) * s * (v₁ : K)) + ((27 : K) * (c₂ * c₂) * s) - ((8 : K) * (c₂ * c₂) * (v₁ : K)) - ((8 : K) * (c₂ * c₂))) = d__4 at *
  try generalize h__d5 : (-((6 : K) * c₁) + ((27 : K) * (c₂ * c₂) * s * (v₁ : K)) + ((27 : K) * (c₂ * c₂) * s) - ((8 : K) * (c₂ * c₂) * (v₁ : K)) - ((8 : K) * (c₂ * c₂))) = d__5 at *
  try generalize h__d3 : (-((2 : K) * c₁) + ((27 : K) * (c₂ * c₂) * s * (v₁ : K)) + ((27 : K) * (c₂ * c₂) * s)) = d__3 at *
  try generalize h__d1 : (c₁ + ((2 : K) * (c₂ * c₂) * (v₁ : K)) + ((2 : K) * (c₂ * c₂))) = d__1 at *
  try generalize h__d6 : ((c₂ * (v₁ : K)) + c₂ - ((2 : K) * s)) = d__6 at *
  try generalize h__d2 : ((v₁ : K) + (1 : K)) = d__2 at *
  refine ⟨(by b1_om), ⟨by b1_om, by b1_om, by b1_om, by b1_zto, by b1_nz_goal (div_ne_zero (mul_ne_zero ((by norm_num : (3 : K) ≠ 0)) hc1) (hc2))⟩,
    ⟨by b1_om, by b1_nz_goal (div_ne_zero (hc1) (hc2)), by b1_om, by b1_om, by b1_eq⟩,
    ⟨by b1_om, by b1_nz_goal (div_ne_zero ((by norm_num : (2 : K) ≠ 0)) (hc2)), by b1_om, by b1_om, by b1_eq⟩⟩

set_option linter.unusedVariables false in
private theorem c2a_neg_eq_ne_M2_cond {K : Type u} [Field K] [CharZero K]
    (v₁ v₂ v₃ : ℤ) {c₁ c₂ s : K}
    (hc1 : c₁ ≠ 0) (hc2 : c₂ ≠ 0) (hs : s ≠ 0)
    (hv1 : 0 ≤ v₁)
    (hv2 : v₂ = v₁)
    (hv3 : v₃ = -v₁ - 1)
    (hc_nz : (c₁ + ((2 : K) * (c₂ * c₂) * (v₁ : K)) + ((2 : K) * (c₂ * c₂))) ≠ 0)
    (hv_nz1 : ((v₁ : K) + (1 : K)) ≠ 0)
    (hs_nz1 : (-((2 : K) * c₁) + ((27 : K) * (c₂ * c₂) * s * (v₁ : K)) + ((27 : K) * (c₂ * c₂) * s)) ≠ 0)
    (hs_nz2 : (-((46 : K) * c₁) + ((27 : K) * (c₂ * c₂) * s * (v₁ : K)) + ((27 : K) * (c₂ * c₂) * s) - ((8 : K) * (c₂ * c₂) * (v₁ : K)) - ((8 : K) * (c₂ * c₂))) ≠ 0)
    (hs_nz3 : (-((6 : K) * c₁) + ((27 : K) * (c₂ * c₂) * s * (v₁ : K)) + ((27 : K) * (c₂ * c₂) * s) - ((8 : K) * (c₂ * c₂) * (v₁ : K)) - ((8 : K) * (c₂ * c₂))) ≠ 0)
    (hs_nz4 : ((c₂ * (v₁ : K)) + c₂ - ((2 : K) * s)) ≠ 0) :
    XTCondQ (.XL) (-v₁ + v₃ - 1) ((v₁) * 1 + (-v₁)) ⟨4, 1, [((((2 : K) * c₁)) / (c₂))]⟩ ⟨4, 0, [(c₁) * ((((1 : K)) / (c₂)))]⟩ ∧
    XTCondQ (.XE (.TE 0)) (match (.XL : XTMode) with | .XL => (-v₁ + v₃ - 1) | .XR => (v₁) * 1 + (-v₁) | .XE _ => (-v₁ + v₃ - 1)) ((v₁) * 1 + (-v₁) + (-v₁ + v₃ - 1))
      (xtAddJ (.XL) ⟨4, 1, [((((2 : K) * c₁)) / (c₂))]⟩ ⟨4, 0, [(c₁) * ((((1 : K)) / (c₂)))]⟩) ⟨4, 0 + 1, [c₂ * ((((1 : K)) / (c₂))) * (((((2 : K) * c₁)) / (c₂)))]⟩ ∧
    JPDivOK (jpNeg (xtAddJ (.XE (.TE 0)) (xtAddJ (.XL) ⟨4, 1, [((((2 : K) * c₁)) / (c₂))]⟩ ⟨4, 0, [(c₁) * ((((1 : K)) / (c₂)))]⟩) ⟨4, 0 + 1, [c₂ * ((((1 : K)) / (c₂))) * (((((2 : K) * c₁)) / (c₂)))]⟩)) ⟨4, 1, [((((2 : K) * c₁)) / (c₂))]⟩ ⟨2, 0, [(-(2 : K))]⟩ ∧
    JPDivOK (jpMul ⟨2, 0, [(-(2 : K))]⟩ ⟨4, 1, [((((2 : K) * c₁)) / (c₂))]⟩) ⟨4, 0, [(((1 : K)) / (c₂))]⟩ ⟨2, 1, [(-(4 : K) * c₁)]⟩ := by
  try generalize h__d4 : (-((46 : K) * c₁) + ((27 : K) * (c₂ * c₂) * s * (v₁ : K)) + ((27 : K) * (c₂ * c₂) * s) - ((8 : K) * (c₂ * c₂) * (v₁ : K)) - ((8 : K) * (c₂ * c₂))) = d__4 at *
  try generalize h__d5 : (-((6 : K) * c₁) + ((27 : K) * (c₂ * c₂) * s * (v₁ : K)) + ((27 : K) * (c₂ * c₂) * s) - ((8 : K) * (c₂ * c₂) * (v₁ : K)) - ((8 : K) * (c₂ * c₂))) = d__5 at *
  try generalize h__d3 : (-((2 : K) * c₁) + ((27 : K) * (c₂ * c₂) * s * (v₁ : K)) + ((27 : K) * (c₂ * c₂) * s)) = d__3 at *
  try generalize h__d1 : (c₁ + ((2 : K) * (c₂ * c₂) * (v₁ : K)) + ((2 : K) * (c₂ * c₂))) = d__1 at *
  try generalize h__d6 : ((c₂ * (v₁ : K)) + c₂ - ((2 : K) * s)) = d__6 at *
  try generalize h__d2 : ((v₁ : K) + (1 : K)) = d__2 at *
  refine ⟨(by b1_om), ⟨by b1_om, by b1_om, by b1_om, by b1_zto, by b1_nz_goal (div_ne_zero (mul_ne_zero ((by norm_num : (4 : K) ≠ 0)) hc1) (hc2))⟩,
    ⟨by b1_om, by b1_nz_goal (div_ne_zero ((by have h_fac : ((2 : K) * c₁) = (2 : K) * c₁ := (by ring); rw [h_fac]; exact mul_ne_zero ((by norm_num : (2 : K) ≠ 0)) hc1 : ((2 : K) * c₁) ≠ 0)) (hc2)), by b1_om, by b1_om, by b1_eq⟩,
    ⟨by b1_om, by b1_nz_goal (div_ne_zero ((by norm_num : (1 : K) ≠ 0)) (hc2)), by b1_om, by b1_om, by b1_eq⟩⟩

set_option linter.unusedVariables false in
private theorem c2a_neg_eq_ne_M3_cond {K : Type u} [Field K] [CharZero K]
    (v₁ v₂ v₃ : ℤ) {c₁ c₂ s : K}
    (hc1 : c₁ ≠ 0) (hc2 : c₂ ≠ 0) (hs : s ≠ 0)
    (hv1 : 0 ≤ v₁)
    (hv2 : v₂ = v₁)
    (hv3 : v₃ = -v₁ - 1)
    (hc_nz : (c₁ + ((2 : K) * (c₂ * c₂) * (v₁ : K)) + ((2 : K) * (c₂ * c₂))) ≠ 0)
    (hv_nz1 : ((v₁ : K) + (1 : K)) ≠ 0)
    (hs_nz1 : (-((2 : K) * c₁) + ((27 : K) * (c₂ * c₂) * s * (v₁ : K)) + ((27 : K) * (c₂ * c₂) * s)) ≠ 0)
    (hs_nz2 : (-((46 : K) * c₁) + ((27 : K) * (c₂ * c₂) * s * (v₁ : K)) + ((27 : K) * (c₂ * c₂) * s) - ((8 : K) * (c₂ * c₂) * (v₁ : K)) - ((8 : K) * (c₂ * c₂))) ≠ 0)
    (hs_nz3 : (-((6 : K) * c₁) + ((27 : K) * (c₂ * c₂) * s * (v₁ : K)) + ((27 : K) * (c₂ * c₂) * s) - ((8 : K) * (c₂ * c₂) * (v₁ : K)) - ((8 : K) * (c₂ * c₂))) ≠ 0)
    (hs_nz4 : ((c₂ * (v₁ : K)) + c₂ - ((2 : K) * s)) ≠ 0) :
    XTCondQ (.XL) (-v₁ + v₃ - 1) ((v₁) * 1 + (-v₁)) ⟨4, 1, [((c₁) / (c₂))]⟩ ⟨4, 0, [(c₁) * ((((3 : K)) / (c₂)))]⟩ ∧
    XTCondQ (.XE (.TE 0)) (match (.XL : XTMode) with | .XL => (-v₁ + v₃ - 1) | .XR => (v₁) * 1 + (-v₁) | .XE _ => (-v₁ + v₃ - 1)) ((v₁) * 1 + (-v₁) + (-v₁ + v₃ - 1))
      (xtAddJ (.XL) ⟨4, 1, [((c₁) / (c₂))]⟩ ⟨4, 0, [(c₁) * ((((3 : K)) / (c₂)))]⟩) ⟨4, 0 + 1, [c₂ * ((((3 : K)) / (c₂))) * (((c₁) / (c₂)))]⟩ ∧
    JPDivOK (jpNeg (xtAddJ (.XE (.TE 0)) (xtAddJ (.XL) ⟨4, 1, [((c₁) / (c₂))]⟩ ⟨4, 0, [(c₁) * ((((3 : K)) / (c₂)))]⟩) ⟨4, 0 + 1, [c₂ * ((((3 : K)) / (c₂))) * (((c₁) / (c₂)))]⟩)) ⟨4, 1, [((c₁) / (c₂))]⟩ ⟨2, 0, [(-(4 : K))]⟩ ∧
    JPDivOK (jpMul ⟨2, 0, [(-(4 : K))]⟩ ⟨4, 1, [((c₁) / (c₂))]⟩) ⟨4, 0, [(((3 : K)) / (c₂))]⟩ ⟨2, 1, [(((-(4 : K) * c₁)) / ((3 : K)))]⟩ := by
  try generalize h__d4 : (-((46 : K) * c₁) + ((27 : K) * (c₂ * c₂) * s * (v₁ : K)) + ((27 : K) * (c₂ * c₂) * s) - ((8 : K) * (c₂ * c₂) * (v₁ : K)) - ((8 : K) * (c₂ * c₂))) = d__4 at *
  try generalize h__d5 : (-((6 : K) * c₁) + ((27 : K) * (c₂ * c₂) * s * (v₁ : K)) + ((27 : K) * (c₂ * c₂) * s) - ((8 : K) * (c₂ * c₂) * (v₁ : K)) - ((8 : K) * (c₂ * c₂))) = d__5 at *
  try generalize h__d3 : (-((2 : K) * c₁) + ((27 : K) * (c₂ * c₂) * s * (v₁ : K)) + ((27 : K) * (c₂ * c₂) * s)) = d__3 at *
  try generalize h__d1 : (c₁ + ((2 : K) * (c₂ * c₂) * (v₁ : K)) + ((2 : K) * (c₂ * c₂))) = d__1 at *
  try generalize h__d6 : ((c₂ * (v₁ : K)) + c₂ - ((2 : K) * s)) = d__6 at *
  try generalize h__d2 : ((v₁ : K) + (1 : K)) = d__2 at *
  refine ⟨(by b1_om), ⟨by b1_om, by b1_om, by b1_om, by b1_zto, by b1_nz_goal (div_ne_zero (mul_ne_zero ((by norm_num : (4 : K) ≠ 0)) hc1) (hc2))⟩,
    ⟨by b1_om, by b1_nz_goal (div_ne_zero (hc1) (hc2)), by b1_om, by b1_om, by b1_eq⟩,
    ⟨by b1_om, by b1_nz_goal (div_ne_zero ((by norm_num : (3 : K) ≠ 0)) (hc2)), by b1_om, by b1_om, by b1_eq⟩⟩

set_option linter.unusedVariables false in
private theorem c2a_neg_eq_ne_M4_cond {K : Type u} [Field K] [CharZero K]
    (v₁ v₂ v₃ : ℤ) {c₁ c₂ s : K}
    (hc1 : c₁ ≠ 0) (hc2 : c₂ ≠ 0) (hs : s ≠ 0)
    (hv1 : 0 ≤ v₁)
    (hv2 : v₂ = v₁)
    (hv3 : v₃ = -v₁ - 1)
    (hc_nz : (c₁ + ((2 : K) * (c₂ * c₂) * (v₁ : K)) + ((2 : K) * (c₂ * c₂))) ≠ 0)
    (hv_nz1 : ((v₁ : K) + (1 : K)) ≠ 0)
    (hs_nz1 : (-((2 : K) * c₁) + ((27 : K) * (c₂ * c₂) * s * (v₁ : K)) + ((27 : K) * (c₂ * c₂) * s)) ≠ 0)
    (hs_nz2 : (-((46 : K) * c₁) + ((27 : K) * (c₂ * c₂) * s * (v₁ : K)) + ((27 : K) * (c₂ * c₂) * s) - ((8 : K) * (c₂ * c₂) * (v₁ : K)) - ((8 : K) * (c₂ * c₂))) ≠ 0)
    (hs_nz3 : (-((6 : K) * c₁) + ((27 : K) * (c₂ * c₂) * s * (v₁ : K)) + ((27 : K) * (c₂ * c₂) * s) - ((8 : K) * (c₂ * c₂) * (v₁ : K)) - ((8 : K) * (c₂ * c₂))) ≠ 0)
    (hs_nz4 : ((c₂ * (v₁ : K)) + c₂ - ((2 : K) * s)) ≠ 0) :
    XTCondQ (.XL) (-v₁ + v₃ - 1) ((v₁) * 1 + (-v₁)) ⟨4, 1, [((((3 : K) * c₁ * s)) / (c₂))]⟩ ⟨4, 0, [(c₁) * ((((1 : K)) / (c₂)))]⟩ ∧
    XTCondQ (.XE (.TE 0)) (match (.XL : XTMode) with | .XL => (-v₁ + v₃ - 1) | .XR => (v₁) * 1 + (-v₁) | .XE _ => (-v₁ + v₃ - 1)) ((v₁) * 1 + (-v₁) + (-v₁ + v₃ - 1))
      (xtAddJ (.XL) ⟨4, 1, [((((3 : K) * c₁ * s)) / (c₂))]⟩ ⟨4, 0, [(c₁) * ((((1 : K)) / (c₂)))]⟩) ⟨4, 0 + 1, [c₂ * ((((1 : K)) / (c₂))) * (((((3 : K) * c₁ * s)) / (c₂)))]⟩ ∧
    JPDivOK (jpNeg (xtAddJ (.XE (.TE 0)) (xtAddJ (.XL) ⟨4, 1, [((((3 : K) * c₁ * s)) / (c₂))]⟩ ⟨4, 0, [(c₁) * ((((1 : K)) / (c₂)))]⟩) ⟨4, 0 + 1, [c₂ * ((((1 : K)) / (c₂))) * (((((3 : K) * c₁ * s)) / (c₂)))]⟩)) ⟨4, 1, [((((3 : K) * c₁ * s)) / (c₂))]⟩ ⟨2, 0, [(-(2 : K))]⟩ ∧
    JPDivOK (jpMul ⟨2, 0, [(-(2 : K))]⟩ ⟨4, 1, [((((3 : K) * c₁ * s)) / (c₂))]⟩) ⟨4, 0, [(((1 : K)) / (c₂))]⟩ ⟨2, 1, [(-(6 : K) * c₁ * s)]⟩ := by
  try generalize h__d4 : (-((46 : K) * c₁) + ((27 : K) * (c₂ * c₂) * s * (v₁ : K)) + ((27 : K) * (c₂ * c₂) * s) - ((8 : K) * (c₂ * c₂) * (v₁ : K)) - ((8 : K) * (c₂ * c₂))) = d__4 at *
  try generalize h__d5 : (-((6 : K) * c₁) + ((27 : K) * (c₂ * c₂) * s * (v₁ : K)) + ((27 : K) * (c₂ * c₂) * s) - ((8 : K) * (c₂ * c₂) * (v₁ : K)) - ((8 : K) * (c₂ * c₂))) = d__5 at *
  try generalize h__d3 : (-((2 : K) * c₁) + ((27 : K) * (c₂ * c₂) * s * (v₁ : K)) + ((27 : K) * (c₂ * c₂) * s)) = d__3 at *
  try generalize h__d1 : (c₁ + ((2 : K) * (c₂ * c₂) * (v₁ : K)) + ((2 : K) * (c₂ * c₂))) = d__1 at *
  try generalize h__d6 : ((c₂ * (v₁ : K)) + c₂ - ((2 : K) * s)) = d__6 at *
  try generalize h__d2 : ((v₁ : K) + (1 : K)) = d__2 at *
  refine ⟨(by b1_om), ⟨by b1_om, by b1_om, by b1_om, by b1_zto, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (6 : K) ≠ 0)) hc1) hs) (hc2))⟩,
    ⟨by b1_om, by b1_nz_goal (div_ne_zero ((by have h_fac : ((3 : K) * c₁ * s) = (3 : K) * c₁ * s := (by ring); rw [h_fac]; exact mul_ne_zero (mul_ne_zero ((by norm_num : (3 : K) ≠ 0)) hc1) hs : ((3 : K) * c₁ * s) ≠ 0)) (hc2)), by b1_om, by b1_om, by b1_eq⟩,
    ⟨by b1_om, by b1_nz_goal (div_ne_zero ((by norm_num : (1 : K) ≠ 0)) (hc2)), by b1_om, by b1_om, by b1_eq⟩⟩

set_option linter.unusedVariables false in
private theorem c2a_neg_eq_ne_M5_cond {K : Type u} [Field K] [CharZero K]
    (v₁ v₂ v₃ : ℤ) {c₁ c₂ s : K}
    (hc1 : c₁ ≠ 0) (hc2 : c₂ ≠ 0) (hs : s ≠ 0)
    (hv1 : 0 ≤ v₁)
    (hv2 : v₂ = v₁)
    (hv3 : v₃ = -v₁ - 1)
    (hc_nz : (c₁ + ((2 : K) * (c₂ * c₂) * (v₁ : K)) + ((2 : K) * (c₂ * c₂))) ≠ 0)
    (hv_nz1 : ((v₁ : K) + (1 : K)) ≠ 0)
    (hs_nz1 : (-((2 : K) * c₁) + ((27 : K) * (c₂ * c₂) * s * (v₁ : K)) + ((27 : K) * (c₂ * c₂) * s)) ≠ 0)
    (hs_nz2 : (-((46 : K) * c₁) + ((27 : K) * (c₂ * c₂) * s * (v₁ : K)) + ((27 : K) * (c₂ * c₂) * s) - ((8 : K) * (c₂ * c₂) * (v₁ : K)) - ((8 : K) * (c₂ * c₂))) ≠ 0)
    (hs_nz3 : (-((6 : K) * c₁) + ((27 : K) * (c₂ * c₂) * s * (v₁ : K)) + ((27 : K) * (c₂ * c₂) * s) - ((8 : K) * (c₂ * c₂) * (v₁ : K)) - ((8 : K) * (c₂ * c₂))) ≠ 0)
    (hs_nz4 : ((c₂ * (v₁ : K)) + c₂ - ((2 : K) * s)) ≠ 0) :
    XTCondQ (.XL) v₃ ((v₁) * 1 + 1) ⟨4, 1, [((((3 : K) * c₁)) / (c₂))]⟩ ⟨4, 0, [(c₁) * (((((2 : K) * s)) / (c₂)))]⟩ ∧
    XTCondQ (.XL) (match (.XL : XTMode) with | .XL => v₃ | .XR => (v₁) * 1 + 1 | .XE _ => v₃) ((v₁) * 1 + 1 + v₃)
      (xtAddJ (.XL) ⟨4, 1, [((((3 : K) * c₁)) / (c₂))]⟩ ⟨4, 0, [(c₁) * (((((2 : K) * s)) / (c₂)))]⟩) ⟨4, 0 + 1, [c₂ * (((((2 : K) * s)) / (c₂))) * (((((3 : K) * c₁)) / (c₂)))]⟩ ∧
    JPDivOK (jpNeg (xtAddJ (.XL) (xtAddJ (.XL) ⟨4, 1, [((((3 : K) * c₁)) / (c₂))]⟩ ⟨4, 0, [(c₁) * (((((2 : K) * s)) / (c₂)))]⟩) ⟨4, 0 + 1, [c₂ * (((((2 : K) * s)) / (c₂))) * (((((3 : K) * c₁)) / (c₂)))]⟩)) ⟨4, 1, [((((3 : K) * c₁)) / (c₂))]⟩ ⟨2, 0, [(-(1 : K))]⟩ ∧
    JPDivOK (jpMul ⟨2, 0, [(-(1 : K))]⟩ ⟨4, 1, [((((3 : K) * c₁)) / (c₂))]⟩) ⟨4, 0, [((((2 : K) * s)) / (c₂))]⟩ ⟨2, 1, [(((-(3 : K) * c₁)) / ((2 : K) * s))]⟩ := by
  try generalize h__d4 : (-((46 : K) * c₁) + ((27 : K) * (c₂ * c₂) * s * (v₁ : K)) + ((27 : K) * (c₂ * c₂) * s) - ((8 : K) * (c₂ * c₂) * (v₁ : K)) - ((8 : K) * (c₂ * c₂))) = d__4 at *
  try generalize h__d5 : (-((6 : K) * c₁) + ((27 : K) * (c₂ * c₂) * s * (v₁ : K)) + ((27 : K) * (c₂ * c₂) * s) - ((8 : K) * (c₂ * c₂) * (v₁ : K)) - ((8 : K) * (c₂ * c₂))) = d__5 at *
  try generalize h__d3 : (-((2 : K) * c₁) + ((27 : K) * (c₂ * c₂) * s * (v₁ : K)) + ((27 : K) * (c₂ * c₂) * s)) = d__3 at *
  try generalize h__d1 : (c₁ + ((2 : K) * (c₂ * c₂) * (v₁ : K)) + ((2 : K) * (c₂ * c₂))) = d__1 at *
  try generalize h__d6 : ((c₂ * (v₁ : K)) + c₂ - ((2 : K) * s)) = d__6 at *
  try generalize h__d2 : ((v₁ : K) + (1 : K)) = d__2 at *
  refine ⟨(by b1_om), (by b1_om),
    ⟨by b1_om, by b1_nz_goal (div_ne_zero ((by have h_fac : ((3 : K) * c₁) = (3 : K) * c₁ := (by ring); rw [h_fac]; exact mul_ne_zero ((by norm_num : (3 : K) ≠ 0)) hc1 : ((3 : K) * c₁) ≠ 0)) (hc2)), by b1_om, by b1_om, by b1_eq⟩,
    ⟨by b1_om, by b1_nz_goal (div_ne_zero ((by have h_fac : ((2 : K) * s) = (2 : K) * s := (by ring); rw [h_fac]; exact mul_ne_zero ((by norm_num : (2 : K) ≠ 0)) hs : ((2 : K) * s) ≠ 0)) (hc2)), by b1_om, by b1_om, by b1_eq⟩⟩

set_option linter.unusedVariables false in
set_option maxHeartbeats 2400000 in
private theorem c2a_neg_eq_ne_L0_cond {K : Type u} [Field K] [CharZero K]
    (v₁ v₂ v₃ : ℤ) {c₁ c₂ s : K}
    (hc1 : c₁ ≠ 0) (hc2 : c₂ ≠ 0) (hs : s ≠ 0)
    (hv1 : 0 ≤ v₁)
    (hv2 : v₂ = v₁)
    (hv3 : v₃ = -v₁ - 1)
    (hc_nz : (c₁ + ((2 : K) * (c₂ * c₂) * (v₁ : K)) + ((2 : K) * (c₂ * c₂))) ≠ 0)
    (hv_nz1 : ((v₁ : K) + (1 : K)) ≠ 0)
    (hs_nz1 : (-((2 : K) * c₁) + ((27 : K) * (c₂ * c₂) * s * (v₁ : K)) + ((27 : K) * (c₂ * c₂) * s)) ≠ 0)
    (hs_nz2 : (-((46 : K) * c₁) + ((27 : K) * (c₂ * c₂) * s * (v₁ : K)) + ((27 : K) * (c₂ * c₂) * s) - ((8 : K) * (c₂ * c₂) * (v₁ : K)) - ((8 : K) * (c₂ * c₂))) ≠ 0)
    (hs_nz3 : (-((6 : K) * c₁) + ((27 : K) * (c₂ * c₂) * s * (v₁ : K)) + ((27 : K) * (c₂ * c₂) * s) - ((8 : K) * (c₂ * c₂) * (v₁ : K)) - ((8 : K) * (c₂ * c₂))) ≠ 0)
    (hs_nz4 : ((c₂ * (v₁ : K)) + c₂ - ((2 : K) * s)) ≠ 0) :
    B1StepStgCond ⟨.XE (.TL), .XR, .XE (.TL), .XL, .XL, .XE (.TR), .XL, .XE (.TE 0), .XR, .XL, .XL, .XL, .XE (.TE 0), .XL, .XL, .XL⟩ (v₁) (v₁) (-v₁ - 1) (c₁) c₂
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
       ⟨2, 0, [(1 : K), ((8 : K) * (v₁ : K) * c₁ + (8 : K) * c₁)]⟩,
       ⟨2, 0, [c₁, ((8 : K) * (v₁ : K) * c₁ * c₁)]⟩,
       ⟨2, 0, [c₂, ((8 : K) * (v₁ : K) * c₁ * c₂)]⟩,
       ⟨1, 0, [(1 : K)]⟩,
       ⟨1, 0, [c₁]⟩,
       ⟨2, 0, [c₂, (-(8 : K) * (v₁ : K) * c₁ * c₂)]⟩,
       ⟨2, 0, [(1 : K), ((8 : K) * (v₁ : K) * c₁ + (8 : K) * c₁)]⟩,
       ⟨2, 0, [(((-(2 : K) * c₁)) / (c₂)), ((((16 : K) * (v₁ : K) * c₁ * c₁ + (16 : K) * c₁ * c₁)) / (c₂))]⟩,
       ⟨2, 0, [(4 : K), ((64 : K) * (v₁ : K) * c₁ + (64 : K) * c₁)]⟩,
       ⟨2, 1, [((((8 : K) * c₁)) / (c₂)), ((((128 : K) * (v₁ : K) * c₁ * c₁ + (128 : K) * c₁ * c₁)) / (c₂))]⟩,
       ⟨2, 1, [(((-(8 : K) * c₁ * c₁)) / (c₂ * c₂)), (((-(64 : K) * (v₁ : K) * c₁ * c₁ * c₁)) / (c₂ * c₂))]⟩,
       ⟨2, 1, [(((-(8 : K) * c₁)) / (c₂)), (((-(64 : K) * (v₁ : K) * c₁ * c₁)) / (c₂))]⟩,
       ⟨2, 2, [((((2 : K) * c₁ * c₁)) / (c₂ * c₂)), ((((16 : K) * (v₁ : K) * c₁ * c₁ * c₁ + (16 : K) * c₁ * c₁ * c₁)) / (c₂ * c₂))]⟩,
       ⟨2, 3, [((((2 : K) * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂)), (((-(16 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ - (16 : K) * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂))]⟩,
       ⟨1, 2, [((((2 : K) * c₁ * c₁)) / (c₂ * c₂))]⟩,
       ⟨2, 4, [((((16 : K) * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂ * c₂)), (((-(128 : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨2, 4, [((((32 : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂ * c₂ * c₂)), ((((512 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (256 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨2, 4, [((((160 : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂ * c₂ * c₂)), ((((3840 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (2560 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨2, 5, [(((-(32 : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂ * c₂ * c₂)), ((((256 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨2, 4, [((((32 : K) * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂ * c₂)), ((((512 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (256 : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨2, 4, [((((32 : K) * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂ * c₂)), ((((512 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (256 : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨2, 0, [(-(5 : K)), (-(40 : K) * (v₁ : K) * c₁ - (40 : K) * c₁)]⟩,
       ⟨2, 1, [(1 : K), (-(16 : K) * (v₁ : K) * c₁ - (16 : K) * c₁)]⟩,
       ⟨2, 0, [(((-c₂)) / (c₁))]⟩,
       ⟨2, 0, [(((-(1 : K))) / ((5 : K))), ((((8 : K) * (v₁ : K) * c₁ + (8 : K) * c₁)) / ((5 : K)))]⟩,
       ⟨2, -1, [(1 : K), ((16 : K) * (v₁ : K) * c₁ + (16 : K) * c₁)]⟩,
       ⟨2, 0, [(((-c₁)) / (c₂))]⟩,
       ⟨⟨2, 0, [(((-(6 : K))) / ((5 : K))), ((((48 : K) * (v₁ : K) * c₁ + (48 : K) * c₁)) / ((5 : K)))]⟩, ⟨2, 0, [((6 : K) * c₁), ((96 : K) * (v₁ : K) * c₁ * c₁ + (96 : K) * c₁ * c₁)]⟩, ⟨2, 0, [(((2 : K)) / ((5 : K) * c₂)), (((-(16 : K) * (v₁ : K) * c₁ - (32 : K) * c₁)) / ((5 : K) * c₂))]⟩, ⟨2, 0, [(((-(2 : K) * c₁)) / (c₂)), (((-(32 : K) * (v₁ : K) * c₁ * c₁ - (32 : K) * c₁ * c₁)) / (c₂))]⟩⟩,
       ⟨⟨2, 0, [(-(5 : K)), (-(40 : K) * (v₁ : K) * c₁ - (40 : K) * c₁)]⟩, ⟨2, -1, [(((-(5 : K) * c₂)) / ((8 : K))), (-(5 : K) * (v₁ : K) * c₁ * c₂ - (10 : K) * c₁ * c₂)]⟩, ⟨2, 1, [(((-(8 : K) * c₁)) / (c₂ * c₂))]⟩, ⟨2, 0, [(((-c₁)) / (c₂))]⟩⟩,
       ⟨⟨1, 1, [(1 : K)]⟩, ⟨1, 2, [((2 : K) * c₁)]⟩, ⟨1, 1, [(((-(1 : K))) / (c₂))]⟩, ⟨1, 2, [(((-(2 : K) * c₁)) / (c₂))]⟩⟩⟩ := by
  dsimp (config := { zeta := true, beta := true, iota := true, proj := true }) only [B1StepStgCond]
  try generalize h__d4 : (-((46 : K) * c₁) + ((27 : K) * (c₂ * c₂) * s * (v₁ : K)) + ((27 : K) * (c₂ * c₂) * s) - ((8 : K) * (c₂ * c₂) * (v₁ : K)) - ((8 : K) * (c₂ * c₂))) = d__4 at *
  try generalize h__d5 : (-((6 : K) * c₁) + ((27 : K) * (c₂ * c₂) * s * (v₁ : K)) + ((27 : K) * (c₂ * c₂) * s) - ((8 : K) * (c₂ * c₂) * (v₁ : K)) - ((8 : K) * (c₂ * c₂))) = d__5 at *
  try generalize h__d3 : (-((2 : K) * c₁) + ((27 : K) * (c₂ * c₂) * s * (v₁ : K)) + ((27 : K) * (c₂ * c₂) * s)) = d__3 at *
  try generalize h__d1 : (c₁ + ((2 : K) * (c₂ * c₂) * (v₁ : K)) + ((2 : K) * (c₂ * c₂))) = d__1 at *
  try generalize h__d6 : ((c₂ * (v₁ : K)) + c₂ - ((2 : K) * s)) = d__6 at *
  try generalize h__d2 : ((v₁ : K) + (1 : K)) = d__2 at *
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
private theorem c2a_neg_eq_ne_L1_cond {K : Type u} [Field K] [CharZero K]
    (v₁ v₂ v₃ : ℤ) {c₁ c₂ s : K}
    (hc1 : c₁ ≠ 0) (hc2 : c₂ ≠ 0) (hs : s ≠ 0)
    (hv1 : 0 ≤ v₁)
    (hv2 : v₂ = v₁)
    (hv3 : v₃ = -v₁ - 1)
    (hc_nz : (c₁ + ((2 : K) * (c₂ * c₂) * (v₁ : K)) + ((2 : K) * (c₂ * c₂))) ≠ 0)
    (hv_nz1 : ((v₁ : K) + (1 : K)) ≠ 0)
    (hs_nz1 : (-((2 : K) * c₁) + ((27 : K) * (c₂ * c₂) * s * (v₁ : K)) + ((27 : K) * (c₂ * c₂) * s)) ≠ 0)
    (hs_nz2 : (-((46 : K) * c₁) + ((27 : K) * (c₂ * c₂) * s * (v₁ : K)) + ((27 : K) * (c₂ * c₂) * s) - ((8 : K) * (c₂ * c₂) * (v₁ : K)) - ((8 : K) * (c₂ * c₂))) ≠ 0)
    (hs_nz3 : (-((6 : K) * c₁) + ((27 : K) * (c₂ * c₂) * s * (v₁ : K)) + ((27 : K) * (c₂ * c₂) * s) - ((8 : K) * (c₂ * c₂) * (v₁ : K)) - ((8 : K) * (c₂ * c₂))) ≠ 0)
    (hs_nz4 : ((c₂ * (v₁ : K)) + c₂ - ((2 : K) * s)) ≠ 0) :
    B1StepStgCond ⟨.XE (.TL), .XR, .XE (.TL), .XL, .XL, .XE (.TR), .XL, .XE (.TE 0), .XR, .XL, .XE (.TE 0), .XL, .XE (.TE 0), .XL, .XL, .XL⟩ (v₁) (v₁) (-v₁ - 1) (c₁) c₂
      ⟨(v₁ - v₂ - v₃), (3 * v₁ - 2 * v₂ - v₃ + 1), (-v₂), (2 * v₁ - 2 * v₂)⟩ ⟨(-v₃), 0, (-v₁), (-v₁ + v₃ - 1)⟩ ⟨(-v₃), 0, (-v₁), (-v₁ + v₃ - 1)⟩
      ⟨⟨2, 0, [(((-(6 : K))) / ((5 : K))), ((((48 : K) * (v₁ : K) * c₁ + (48 : K) * c₁)) / ((5 : K)))]⟩, ⟨2, 0, [((6 : K) * c₁), ((96 : K) * (v₁ : K) * c₁ * c₁ + (96 : K) * c₁ * c₁)]⟩, ⟨2, 0, [(((2 : K)) / ((5 : K) * c₂)), (((-(16 : K) * (v₁ : K) * c₁ - (32 : K) * c₁)) / ((5 : K) * c₂))]⟩, ⟨2, 0, [(((-(2 : K) * c₁)) / (c₂)), (((-(32 : K) * (v₁ : K) * c₁ * c₁ - (32 : K) * c₁ * c₁)) / (c₂))]⟩⟩
      ⟨⟨2, 0, [(-(4 : K))]⟩, ⟨2, 1, [(((-(4 : K) * c₁)) / ((3 : K)))]⟩, ⟨4, 0, [(((3 : K)) / (c₂))]⟩, ⟨4, 1, [((c₁) / (c₂))]⟩⟩
      ⟨⟨2, 0, [(-(2 : K))]⟩, ⟨2, 1, [(-(6 : K) * c₁ * s)]⟩, ⟨4, 0, [(((1 : K)) / (c₂))]⟩, ⟨4, 1, [((((3 : K) * c₁ * s)) / (c₂))]⟩⟩
      ⟨(v₁ - v₂ - v₃), (3 * v₁ - 2 * v₂ - v₃ + 1), (-v₂), (2 * v₁ - 2 * v₂)⟩ ⟨(-v₃), (2 * v₁ - v₃ + 2), (-v₁ - v₂ - 1), (v₁ - v₂)⟩ ⟨(-v₃), (-3 * v₁ + 2 * v₂ + v₃ - 1), (-v₂), (-3 * v₁ + v₂ + 2 * v₃ - 2)⟩
      ⟨⟨2, 0, [((((12 : K) * c₁)) / ((5 : K) * c₂)), ((((96 : K) * (v₁ : K) * c₁ * c₁ + (96 : K) * c₁ * c₁)) / ((5 : K) * c₂))]⟩,
       ⟨2, 1, [(((-(4 : K) * c₁)) / (c₂))]⟩,
       ⟨2, 1, [(((-(6 : K) * c₁ * s)) / (c₂))]⟩,
       ⟨2, 0, [(((24 : K)) / ((5 : K))), (((-(192 : K) * (v₁ : K) * c₁ - (192 : K) * c₁)) / ((5 : K)))]⟩,
       ⟨2, 0, [(((-(4 : K))) / ((5 : K) * c₂)), ((((32 : K) * (v₁ : K) * c₁ + (108 : K) * c₁ * s + (64 : K) * c₁)) / ((5 : K) * c₂))]⟩,
       ⟨2, 1, [(((-(54 : K) * c₁ * s)) / ((5 : K) * c₂ * c₂)), ((((432 : K) * (v₁ : K) * c₁ * c₁ * s + (432 : K) * c₁ * c₁ * s)) / ((5 : K) * c₂ * c₂))]⟩,
       ⟨2, 0, [(((-(2 : K) * c₁)) / (c₂ * c₂)), (((-(32 : K) * (v₁ : K) * c₁ * c₁ + (54 : K) * c₁ * c₁ * s - (32 : K) * c₁ * c₁)) / (c₂ * c₂))]⟩,
       ⟨2, 2, [((((3 : K) * c₁ * c₁ * s)) / (c₂ * c₂))]⟩,
       ⟨2, 0, [((((96 : K) * c₁)) / ((5 : K) * c₂)), ((((768 : K) * (v₁ : K) * c₁ * c₁ + (768 : K) * c₁ * c₁)) / ((5 : K) * c₂))]⟩,
       ⟨2, 2, [((((12 : K) * c₁ * c₁ * c₁ * s)) / (c₂ * c₂ * c₂)), ((((192 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * s + (192 : K) * c₁ * c₁ * c₁ * c₁ * s)) / (c₂ * c₂ * c₂))]⟩,
       ⟨2, 2, [(((-(72 : K) * c₁ * c₁ * c₁ * s)) / (c₂ * c₂)), (((-(1152 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * s - (1152 : K) * c₁ * c₁ * c₁ * c₁ * s)) / (c₂ * c₂))]⟩,
       ⟨2, 2, [(((-(144 : K) * c₁ * c₁ * s)) / ((5 : K) * c₂)), ((((1152 : K) * (v₁ : K) * c₁ * c₁ * c₁ * s + (1152 : K) * c₁ * c₁ * c₁ * s)) / ((5 : K) * c₂))]⟩,
       ⟨2, 1, [((((16 : K) * c₁ * c₁)) / ((3 : K) * c₂)), ((((256 : K) * (v₁ : K) * c₁ * c₁ * c₁ + (432 : K) * c₁ * c₁ * c₁ * s + (256 : K) * c₁ * c₁ * c₁)) / ((3 : K) * c₂))]⟩,
       ⟨2, 2, [((((288 : K) * c₁ * c₁ * c₁ * s)) / ((5 : K) * c₂ * c₂ * c₂)), ((((2304 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * s + (2304 : K) * c₁ * c₁ * c₁ * c₁ * s)) / ((5 : K) * c₂ * c₂ * c₂))]⟩,
       ⟨2, 0, [(-(24 : K) * c₁), (-(384 : K) * (v₁ : K) * c₁ * c₁ - (384 : K) * c₁ * c₁)]⟩,
       ⟨2, 0, [((((4 : K) * c₁)) / (c₂)), ((((64 : K) * (v₁ : K) * c₁ * c₁ + (64 : K) * c₁ * c₁)) / (c₂))]⟩,
       ⟨2, -1, [(((-(5 : K) * c₂ * c₂)) / ((54 : K) * c₁ * s)), (((-(40 : K) * (v₁ : K) * c₂ * c₂ - (135 : K) * c₂ * c₂ * s - (40 : K) * c₂ * c₂)) / ((54 : K) * s))]⟩,
       ⟨2, 2, [(((-(3 : K) * c₁ * s)) / ((2 : K))), ((24 : K) * (v₁ : K) * c₁ * c₁ * s + (24 : K) * c₁ * c₁ * s)]⟩,
       ⟨2, 0, [(1 : K), (-(27 : K) * c₁ * s - (8 : K) * c₁)]⟩,
       ⟨2, 0, [(1 : K), ((27 : K) * c₁ * s)]⟩,
       ⟨2, 0, [(1 : K), (-(27 : K) * c₁ * s)]⟩,
       ⟨2, 0, [c₁, (-(27 : K) * (v₁ : K) * c₁ * c₁ * s - (8 : K) * (v₁ : K) * c₁ * c₁)]⟩,
       ⟨2, 0, [c₂, (-(27 : K) * (v₁ : K) * c₁ * c₂ * s - (8 : K) * (v₁ : K) * c₁ * c₂)]⟩,
       ⟨2, 0, [(1 : K), ((27 : K) * (v₁ : K) * c₁ * s + (8 : K) * (v₁ : K) * c₁ + (27 : K) * c₁ * s + (8 : K) * c₁)]⟩,
       ⟨2, 0, [c₁, ((27 : K) * (v₁ : K) * c₁ * c₁ * s)]⟩,
       ⟨2, 0, [c₂, ((27 : K) * (v₁ : K) * c₁ * c₂ * s)]⟩,
       ⟨1, 0, [(1 : K)]⟩,
       ⟨1, 0, [c₁]⟩,
       ⟨2, 0, [c₂, (-(27 : K) * (v₁ : K) * c₁ * c₂ * s)]⟩,
       ⟨2, 0, [(1 : K), ((27 : K) * (v₁ : K) * c₁ * s + (27 : K) * c₁ * s)]⟩,
       ⟨2, 0, [(((-(4 : K) * c₁)) / ((5 : K) * c₂)), ((((108 : K) * (v₁ : K) * c₁ * c₁ * s + (64 : K) * (v₁ : K) * c₁ * c₁ + (108 : K) * c₁ * c₁ * s + (64 : K) * c₁ * c₁)) / ((5 : K) * c₂))]⟩,
       ⟨2, 0, [(4 : K), ((((756 : K) * (v₁ : K) * c₁ * s + (64 : K) * (v₁ : K) * c₁ + (756 : K) * c₁ * s + (64 : K) * c₁)) / ((5 : K)))]⟩,
       ⟨2, 0, [(((-(16 : K) * c₁)) / (c₂)), (((-(3024 : K) * (v₁ : K) * c₁ * c₁ * s - (1536 : K) * (v₁ : K) * c₁ * c₁ - (3024 : K) * c₁ * c₁ * s - (1536 : K) * c₁ * c₁)) / ((5 : K) * c₂))]⟩,
       ⟨2, 1, [(((-(54 : K) * c₁ * c₁ * s)) / ((5 : K) * c₂ * c₂)), (((-(1458 : K) * (v₁ : K) * c₁ * c₁ * c₁ * s * s + (432 : K) * (v₁ : K) * c₁ * c₁ * c₁ * s + (432 : K) * c₁ * c₁ * c₁ * s)) / ((5 : K) * c₂ * c₂))]⟩,
       ⟨2, 1, [(((-(54 : K) * c₁ * s)) / ((5 : K) * c₂)), (((-(1458 : K) * (v₁ : K) * c₁ * c₁ * s * s + (432 : K) * (v₁ : K) * c₁ * c₁ * s + (432 : K) * c₁ * c₁ * s)) / ((5 : K) * c₂))]⟩,
       ⟨2, 2, [((((3 : K) * c₁ * c₁ * s)) / (c₂ * c₂)), ((((81 : K) * (v₁ : K) * c₁ * c₁ * c₁ * s * s + (81 : K) * c₁ * c₁ * c₁ * s * s)) / (c₂ * c₂))]⟩,
       ⟨2, 2, [(((-(6 : K) * c₁ * c₁ * c₁ * s)) / (c₂ * c₂ * c₂)), ((((162 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * s * s - (96 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * s + (162 : K) * c₁ * c₁ * c₁ * c₁ * s * s - (96 : K) * c₁ * c₁ * c₁ * c₁ * s)) / (c₂ * c₂ * c₂))]⟩,
       ⟨2, 2, [((((3 : K) * c₁ * c₁ * s)) / (c₂ * c₂))]⟩,
       ⟨2, 3, [(((-(486 : K) * c₁ * c₁ * c₁ * c₁ * s * s)) / ((5 : K) * c₂ * c₂ * c₂ * c₂)), (((-(4374 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s - (1296 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s + (8748 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s - (1296 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s)) / ((5 : K) * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨2, 3, [(((-(648 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s)) / ((5 : K) * c₂ * c₂ * c₂ * c₂ * c₂)), (((-(34992 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s - (5184 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (17496 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s - (5184 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s)) / ((5 : K) * c₂ * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨2, 3, [(((-(14904 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s)) / ((25 : K) * c₂ * c₂ * c₂ * c₂ * c₂)), (((-(1154736 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s - (119232 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (752328 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s - (119232 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s)) / ((25 : K) * c₂ * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 3, [(((-(1944 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s)) / ((5 : K) * c₂ * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨2, 3, [(((-(648 : K) * c₁ * c₁ * c₁ * c₁ * s * s)) / ((5 : K) * c₂ * c₂ * c₂ * c₂)), (((-(34992 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s - (5184 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (17496 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s - (5184 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s)) / ((5 : K) * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨2, 3, [(((-(648 : K) * c₁ * c₁ * c₁ * c₁ * s * s)) / ((5 : K) * c₂ * c₂ * c₂ * c₂)), (((-(34992 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s - (5184 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (17496 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s - (5184 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s)) / ((5 : K) * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨2, 0, [(((-(23 : K))) / ((5 : K))), (-(108 : K) * (v₁ : K) * c₁ * s - (108 : K) * c₁ * s)]⟩,
       ⟨1, 0, [(-(3 : K))]⟩,
       ⟨2, 0, [(((-c₂)) / (c₁))]⟩,
       ⟨1, 0, [(((-(5 : K))) / ((23 : K)))]⟩,
       ⟨1, 0, [(((-(1 : K))) / ((3 : K)))]⟩,
       ⟨2, 0, [(((-c₁)) / (c₂))]⟩,
       ⟨⟨1, 0, [(((-(24 : K))) / ((23 : K)))]⟩, ⟨1, 0, [((8 : K) * c₁)]⟩, ⟨1, 0, [(((4 : K)) / ((23 : K) * c₂))]⟩, ⟨1, 0, [(((-(4 : K) * c₁)) / ((3 : K) * c₂))]⟩⟩,
       ⟨⟨2, 0, [(((-(23 : K))) / ((5 : K))), (-(108 : K) * (v₁ : K) * c₁ * s - (108 : K) * c₁ * s)]⟩, ⟨2, -1, [(((-(23 : K) * c₂)) / ((54 : K) * s)), (((-(540 : K) * (v₁ : K) * c₁ * c₂ * s - (184 : K) * (v₁ : K) * c₁ * c₂ - (1161 : K) * c₁ * c₂ * s - (184 : K) * c₁ * c₂)) / ((54 : K) * s))]⟩, ⟨2, 1, [(((-(54 : K) * c₁ * s)) / ((5 : K) * c₂ * c₂)), ((((432 : K) * (v₁ : K) * c₁ * c₁ * s + (432 : K) * c₁ * c₁ * s)) / ((5 : K) * c₂ * c₂))]⟩, ⟨2, 0, [(((-c₁)) / (c₂))]⟩⟩,
       ⟨⟨1, 0, [(-(3 : K))]⟩, ⟨1, 2, [((((9 : K) * c₁ * s)) / ((2 : K)))]⟩, ⟨1, 0, [(((2 : K)) / (c₂))]⟩, ⟨1, 2, [(((-(3 : K) * c₁ * s)) / (c₂))]⟩⟩⟩ := by
  dsimp (config := { zeta := true, beta := true, iota := true, proj := true }) only [B1StepStgCond]
  try generalize h__d4 : (-((46 : K) * c₁) + ((27 : K) * (c₂ * c₂) * s * (v₁ : K)) + ((27 : K) * (c₂ * c₂) * s) - ((8 : K) * (c₂ * c₂) * (v₁ : K)) - ((8 : K) * (c₂ * c₂))) = d__4 at *
  try generalize h__d5 : (-((6 : K) * c₁) + ((27 : K) * (c₂ * c₂) * s * (v₁ : K)) + ((27 : K) * (c₂ * c₂) * s) - ((8 : K) * (c₂ * c₂) * (v₁ : K)) - ((8 : K) * (c₂ * c₂))) = d__5 at *
  try generalize h__d3 : (-((2 : K) * c₁) + ((27 : K) * (c₂ * c₂) * s * (v₁ : K)) + ((27 : K) * (c₂ * c₂) * s)) = d__3 at *
  try generalize h__d1 : (c₁ + ((2 : K) * (c₂ * c₂) * (v₁ : K)) + ((2 : K) * (c₂ * c₂))) = d__1 at *
  try generalize h__d6 : ((c₂ * (v₁ : K)) + c₂ - ((2 : K) * s)) = d__6 at *
  try generalize h__d2 : ((v₁ : K) + (1 : K)) = d__2 at *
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
     ⟨⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (288 : K) ≠ 0)) hs) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (5 : K) ≠ 0)) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (288 : K) ≠ 0)) hs) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (5 : K) ≠ 0)) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (288 : K) ≠ 0)) hs) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (5 : K) ≠ 0)) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero ((by norm_num : (96 : K) ≠ 0)) hc1) (mul_ne_zero ((by norm_num : (5 : K) ≠ 0)) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero ((by norm_num : (96 : K) ≠ 0)) hc1) (mul_ne_zero ((by norm_num : (5 : K) ≠ 0)) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      by b1_jp,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (3 : K) ≠ 0)) hs) hc1) hc1) (mul_ne_zero (hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩⟩,
     ⟨by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev⟩,
     ⟨by b1_jp, ⟨by b1_om, by b1_om, by b1_om, by b1_zto, by b1_nz_goal (by norm_num : (4 : K) ≠ 0)⟩, by b1_jp, by b1_jp,
      by b1_jp, (by b1_om), by b1_jp,
      by b1_jp, by b1_jp, (by b1_om), by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_zto, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-486 : K) ≠ 0)) hs) hs) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (5 : K) ≠ 0)) hc2) hc2) hc2) hc2))⟩, by b1_jp,
      (by b1_om), by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_zto, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-14904 : K) ≠ 0)) hs) hs) hc1) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (25 : K) ≠ 0)) hc2) hc2) hc2) hc2) hc2))⟩, by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp⟩,
     ⟨⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (648 : K) ≠ 0)) hs) hs) hc1) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (5 : K) ≠ 0)) hc2) hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (648 : K) ≠ 0)) hs) hs) hc1) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (5 : K) ≠ 0)) hc2) hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (648 : K) ≠ 0)) hs) hs) hc1) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (5 : K) ≠ 0)) hc2) hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero ((by norm_num : (-23 : K) ≠ 0)) ((by norm_num : (5 : K) ≠ 0))), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (by norm_num : (-3 : K) ≠ 0), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero ((by norm_num : (-1 : K) ≠ 0)) hc2) (hc1)), by b1_om, by b1_om, by b1_eq⟩,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp⟩⟩

set_option linter.unusedVariables false in
set_option maxHeartbeats 2400000 in
private theorem c2a_neg_eq_ne_L2_cond {K : Type u} [Field K] [CharZero K]
    (v₁ v₂ v₃ : ℤ) {c₁ c₂ s : K}
    (hc1 : c₁ ≠ 0) (hc2 : c₂ ≠ 0) (hs : s ≠ 0)
    (hv1 : 0 ≤ v₁)
    (hv2 : v₂ = v₁)
    (hv3 : v₃ = -v₁ - 1)
    (hc_nz : (c₁ + ((2 : K) * (c₂ * c₂) * (v₁ : K)) + ((2 : K) * (c₂ * c₂))) ≠ 0)
    (hv_nz1 : ((v₁ : K) + (1 : K)) ≠ 0)
    (hs_nz1 : (-((2 : K) * c₁) + ((27 : K) * (c₂ * c₂) * s * (v₁ : K)) + ((27 : K) * (c₂ * c₂) * s)) ≠ 0)
    (hs_nz2 : (-((46 : K) * c₁) + ((27 : K) * (c₂ * c₂) * s * (v₁ : K)) + ((27 : K) * (c₂ * c₂) * s) - ((8 : K) * (c₂ * c₂) * (v₁ : K)) - ((8 : K) * (c₂ * c₂))) ≠ 0)
    (hs_nz3 : (-((6 : K) * c₁) + ((27 : K) * (c₂ * c₂) * s * (v₁ : K)) + ((27 : K) * (c₂ * c₂) * s) - ((8 : K) * (c₂ * c₂) * (v₁ : K)) - ((8 : K) * (c₂ * c₂))) ≠ 0)
    (hs_nz4 : ((c₂ * (v₁ : K)) + c₂ - ((2 : K) * s)) ≠ 0) :
    B1StepStgCond ⟨.XE (.TL), .XR, .XE (.TL), .XL, .XL, .XE (.TR), .XL, .XL, .XR, .XL, .XR, .XL, .XE (.TE 1), .XL, .XE (.TR), .XE (.TE 1)⟩ (v₁) (v₁) (-v₁ - 1) (c₁) c₂
      ⟨(-v₁ + v₂ - v₃), (2 * v₁ - v₃ + 2), (-2 * v₁ - 1), (v₁ - v₂)⟩ ⟨(-v₃), (2 * v₁ - v₃ + 2), (-v₁ - v₂ - 1), (v₁ - v₂)⟩ ⟨(-v₃), 0, 1, v₃⟩
      ⟨⟨2, 0, [(-(5 : K)), (-(40 : K) * (v₁ : K) * c₁ - (40 : K) * c₁)]⟩, ⟨2, -1, [(((-(5 : K) * c₂)) / ((8 : K))), (-(5 : K) * (v₁ : K) * c₁ * c₂ - (10 : K) * c₁ * c₂)]⟩, ⟨2, 1, [(((-(8 : K) * c₁)) / (c₂ * c₂))]⟩, ⟨2, 0, [(((-c₁)) / (c₂))]⟩⟩
      ⟨⟨2, 0, [(((-(23 : K))) / ((5 : K))), (-(108 : K) * (v₁ : K) * c₁ * s - (108 : K) * c₁ * s)]⟩, ⟨2, -1, [(((-(23 : K) * c₂)) / ((54 : K) * s)), (((-(540 : K) * (v₁ : K) * c₁ * c₂ * s - (184 : K) * (v₁ : K) * c₁ * c₂ - (1161 : K) * c₁ * c₂ * s - (184 : K) * c₁ * c₂)) / ((54 : K) * s))]⟩, ⟨2, 1, [(((-(54 : K) * c₁ * s)) / ((5 : K) * c₂ * c₂)), ((((432 : K) * (v₁ : K) * c₁ * c₁ * s + (432 : K) * c₁ * c₁ * s)) / ((5 : K) * c₂ * c₂))]⟩, ⟨2, 0, [(((-c₁)) / (c₂))]⟩⟩
      ⟨⟨2, 0, [(-(1 : K))]⟩, ⟨2, 1, [(((-(3 : K) * c₁)) / ((2 : K) * s))]⟩, ⟨4, 0, [((((2 : K) * s)) / (c₂))]⟩, ⟨4, 1, [((((3 : K) * c₁)) / (c₂))]⟩⟩
      ⟨(v₁ - v₃ + 1), (2 * v₁ - v₃ + 2), (-v₂), (v₁ - v₂)⟩ ⟨(-2 * v₁ + v₂ - v₃ - 1), (v₁ - v₃ + 1), (-2 * v₁ - 1), (v₁ - v₂)⟩ ⟨(-v₃), 0, 1, v₃⟩
      ⟨⟨2, 0, [((((5 : K) * c₁)) / (c₂)), ((((40 : K) * (v₁ : K) * c₁ * c₁ + (40 : K) * c₁ * c₁)) / (c₂))]⟩,
       ⟨2, 0, [((((23 : K) * c₁)) / ((5 : K) * c₂)), ((((108 : K) * (v₁ : K) * c₁ * c₁ * s + (108 : K) * c₁ * c₁ * s)) / (c₂))]⟩,
       ⟨2, 1, [(((-(3 : K) * c₁)) / (c₂))]⟩,
       ⟨2, 0, [(23 : K), ((540 : K) * (v₁ : K) * c₁ * s + (184 : K) * (v₁ : K) * c₁ + (540 : K) * c₁ * s + (184 : K) * c₁)]⟩,
       ⟨2, 1, [((((8 : K) * c₁)) / (c₂ * c₂)), (((-(81 : K) * c₁ * c₁)) / (c₂ * c₂))]⟩,
       ⟨2, 2, [((((162 : K) * c₁ * c₁ * s)) / (c₂ * c₂ * c₂))]⟩,
       ⟨2, 0, [(((-(2 : K) * c₁ * s)) / (c₂ * c₂)), ((((81 : K) * c₁ * c₁ * s)) / ((4 : K) * c₂ * c₂))]⟩,
       ⟨2, 1, [(((-(3 : K) * c₁ * c₁)) / (c₂ * c₂))]⟩,
       ⟨2, 0, [((((23 : K) * c₁)) / (c₂)), ((((540 : K) * (v₁ : K) * c₁ * c₁ * s + (184 : K) * (v₁ : K) * c₁ * c₁ + (540 : K) * c₁ * c₁ * s + (184 : K) * c₁ * c₁)) / (c₂))]⟩,
       ⟨2, 1, [(((-(3 : K) * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂))]⟩,
       ⟨2, 0, [(((-(69 : K) * c₁ * c₁)) / ((8 : K) * c₂)), (((-(405 : K) * (v₁ : K) * c₁ * c₁ * c₁ * s - (138 : K) * (v₁ : K) * c₁ * c₁ * c₁ - (405 : K) * c₁ * c₁ * c₁ * s - (276 : K) * c₁ * c₁ * c₁)) / ((2 : K) * c₂))]⟩,
       ⟨2, 1, [((((69 : K) * c₁ * c₁)) / ((2 : K) * c₂ * s)), ((((810 : K) * (v₁ : K) * c₁ * c₁ * c₁ * s + (276 : K) * (v₁ : K) * c₁ * c₁ * c₁ + (810 : K) * c₁ * c₁ * c₁ * s + (276 : K) * c₁ * c₁ * c₁)) / (c₂ * s))]⟩,
       ⟨2, -1, [((((23 : K) * c₁)) / ((54 : K) * s)), ((((4320 : K) * (v₁ : K) * c₁ * c₁ * s + (1472 : K) * (v₁ : K) * c₁ * c₁ + (9288 : K) * c₁ * c₁ * s + (3335 : K) * c₁ * c₁)) / ((432 : K) * s))]⟩,
       ⟨2, 1, [(((-(69 : K) * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂)), (((-(1620 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * s - (552 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ - (1620 : K) * c₁ * c₁ * c₁ * c₁ * s - (552 : K) * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂))]⟩,
       ⟨2, -1, [((((23 : K) * c₂)) / ((8 : K))), ((((135 : K) * (v₁ : K) * c₁ * c₂ * s + (46 : K) * (v₁ : K) * c₁ * c₂ + (135 : K) * c₁ * c₂ * s + (92 : K) * c₁ * c₂)) / ((2 : K)))]⟩,
       ⟨2, 0, [((c₁) / (c₂))]⟩,
       ⟨2, -2, [(((c₂ * c₂ * c₂)) / ((162 : K) * s * c₁ * c₁)), ((((8 : K) * c₂ * c₂ * c₂ * s + (3 : K) * c₂ * c₂ * c₂)) / ((48 : K) * c₁ * s))]⟩,
       ⟨2, 1, [((((3 : K) * c₁)) / ((2 : K) * s))]⟩,
       ⟨2, 0, [(1 : K), (((-(17 : K) * c₁)) / ((8 : K)))]⟩,
       ⟨2, 0, [(1 : K), ((((216 : K) * c₁ * s + (81 : K) * c₁)) / ((8 : K)))]⟩,
       ⟨2, 0, [(1 : K), (((-(81 : K) * c₁)) / ((8 : K)))]⟩,
       ⟨2, 0, [c₁, (((-(17 : K) * (v₁ : K) * c₁ * c₁)) / ((8 : K)))]⟩,
       ⟨2, 0, [c₂, (((-(17 : K) * (v₁ : K) * c₁ * c₂)) / ((8 : K)))]⟩,
       ⟨1, 0, [(1 : K)]⟩,
       ⟨2, 0, [c₁, ((((216 : K) * (v₁ : K) * c₁ * c₁ * s + (81 : K) * (v₁ : K) * c₁ * c₁)) / ((8 : K)))]⟩,
       ⟨1, 0, [c₂]⟩,
       ⟨2, 0, [(1 : K), (((-(216 : K) * (v₁ : K) * c₁ * s - (81 : K) * (v₁ : K) * c₁ - (216 : K) * c₁ * s - (81 : K) * c₁)) / ((8 : K)))]⟩,
       ⟨1, 0, [c₁]⟩,
       ⟨1, 0, [c₂]⟩,
       ⟨2, 0, [(1 : K), ((((81 : K) * (v₁ : K) * c₁ + (81 : K) * c₁)) / ((8 : K)))]⟩,
       ⟨2, 1, [((((8 : K) * c₁ * c₁)) / (c₂ * c₂)), (((-(17 : K) * (v₁ : K) * c₁ * c₁ * c₁ - (81 : K) * c₁ * c₁ * c₁)) / (c₂ * c₂))]⟩,
       ⟨2, 1, [((((8 : K) * c₁)) / (c₂)), (((-(17 : K) * (v₁ : K) * c₁ * c₁ - (81 : K) * c₁ * c₁)) / (c₂))]⟩,
       ⟨2, 1, [(((-(8 : K) * c₁ * c₁)) / (c₂ * c₂)), ((((17 : K) * (v₁ : K) * c₁ * c₁ * c₁ + (81 : K) * c₁ * c₁ * c₁)) / (c₂ * c₂))]⟩,
       ⟨2, 2, [((((162 : K) * c₁ * c₁ * c₁ * s)) / (c₂ * c₂ * c₂)), ((((17496 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * s * s + (6561 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * s)) / ((4 : K) * c₂ * c₂ * c₂))]⟩,
       ⟨1, 2, [((((162 : K) * c₁ * c₁ * s)) / (c₂ * c₂))]⟩,
       ⟨2, 1, [(((-(3 : K) * c₁ * c₁)) / (c₂ * c₂)), (((-(243 : K) * (v₁ : K) * c₁ * c₁ * c₁ - (243 : K) * c₁ * c₁ * c₁)) / ((8 : K) * c₂ * c₂))]⟩,
       ⟨1, 1, [((((6 : K) * c₁ * c₁ * c₁ * s)) / (c₂ * c₂ * c₂))]⟩,
       ⟨2, 1, [(((-(3 : K) * c₁ * c₁)) / (c₂ * c₂))]⟩,
       ⟨2, 3, [(((-(486 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s)) / (c₂ * c₂ * c₂ * c₂ * c₂)), (((-(52488 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (19683 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s)) / ((4 : K) * c₂ * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 3, [(((-(486 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s)) / (c₂ * c₂ * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 5, [(((-(39366 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s - (39366 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s)) / (c₂ * c₂ * c₂ * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 3, [(((-(486 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s)) / (c₂ * c₂ * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨2, 2, [(((-(24 : K) * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂ * c₂)), ((((648 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ * s + (294 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ + (648 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ * s + (486 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ - (486 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s)) / (c₂ * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 3, [((((243 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ + (243 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ - (486 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s)) / (c₂ * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 2, [(((-(81 : K) * (v₁ : K) * c₁ * c₁ - (81 : K) * c₁ * c₁)) / (c₂))]⟩,
       ⟨1, 0, [(-(1 : K))]⟩,
       ⟨1, 0, [((((v₁ : K) * c₂ * c₂ + c₂ * c₂ - (2 : K) * c₂ * s)) / ((2 : K) * c₁ * s))]⟩,
       ⟨1, -2, [(((-c₂)) / ((81 : K) * ((v₁ : K) + (1 : K)) * c₁ * c₁))]⟩,
       ⟨1, 0, [(-(1 : K))]⟩,
       ⟨1, 0, [((((2 : K) * c₁ * s)) / (c₂ * ((c₂ * (v₁ : K)) + c₂ - ((2 : K) * s))))]⟩,
       ⟨⟨1, -2, [(((-(23 : K) * c₂)) / ((81 : K) * ((v₁ : K) + (1 : K)) * c₁ * c₁))]⟩, ⟨1, -1, [(((-(23 : K) * c₂)) / ((8 : K)))]⟩, ⟨1, -1, [(((-(8 : K))) / ((81 : K) * c₁ * c₂ * ((v₁ : K) + (1 : K))))]⟩, ⟨1, 0, [(((-c₁)) / (c₂))]⟩⟩,
       ⟨⟨1, 2, [(((-(81 : K) * (v₁ : K) * c₁ * c₁ - (81 : K) * c₁ * c₁)) / (c₂))]⟩, ⟨1, 0, [(((-(v₁ : K) * c₁ * c₂ - c₁ * c₂)) / (((c₂ * (v₁ : K)) + c₂ - ((2 : K) * s))))]⟩, ⟨1, 2, [((((162 : K) * c₁ * c₁ * s)) / (c₂ * c₂ * c₂))]⟩, ⟨1, 0, [((((2 : K) * c₁ * s)) / (c₂ * ((c₂ * (v₁ : K)) + c₂ - ((2 : K) * s))))]⟩⟩,
       ⟨⟨1, 0, [(-(1 : K))]⟩, ⟨1, 1, [(((-(3 : K) * c₁)) / ((2 : K) * s))]⟩, ⟨1, 0, [(((-(v₁ : K) * c₂ - c₂ + (2 : K) * s)) / (c₂))]⟩, ⟨1, 1, [(((-(3 : K) * (v₁ : K) * c₁ * c₂ - (3 : K) * c₁ * c₂ + (6 : K) * c₁ * s)) / ((2 : K) * c₂ * s))]⟩⟩⟩ := by
  dsimp (config := { zeta := true, beta := true, iota := true, proj := true }) only [B1StepStgCond]
  try generalize h__d4 : (-((46 : K) * c₁) + ((27 : K) * (c₂ * c₂) * s * (v₁ : K)) + ((27 : K) * (c₂ * c₂) * s) - ((8 : K) * (c₂ * c₂) * (v₁ : K)) - ((8 : K) * (c₂ * c₂))) = d__4 at *
  try generalize h__d5 : (-((6 : K) * c₁) + ((27 : K) * (c₂ * c₂) * s * (v₁ : K)) + ((27 : K) * (c₂ * c₂) * s) - ((8 : K) * (c₂ * c₂) * (v₁ : K)) - ((8 : K) * (c₂ * c₂))) = d__5 at *
  try generalize h__d3 : (-((2 : K) * c₁) + ((27 : K) * (c₂ * c₂) * s * (v₁ : K)) + ((27 : K) * (c₂ * c₂) * s)) = d__3 at *
  try generalize h__d1 : (c₁ + ((2 : K) * (c₂ * c₂) * (v₁ : K)) + ((2 : K) * (c₂ * c₂))) = d__1 at *
  try generalize h__d6 : ((c₂ * (v₁ : K)) + c₂ - ((2 : K) * s)) = d__6 at *
  try generalize h__d2 : ((v₁ : K) + (1 : K)) = d__2 at *
  refine ⟨⟨by omega, by omega, by omega, by omega, by omega, by omega,
      by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
      by omega, by omega, by omega, by omega⟩,
     ⟨by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero ((by norm_num : (8 : K) ≠ 0)) hc1) (mul_ne_zero (hc2) hc2))⟩, by b1_jp,
      (by b1_om), by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-2 : K) ≠ 0)) hc1) hs) (mul_ne_zero (hc2) hc2))⟩, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero ((by norm_num : (23 : K) ≠ 0)) hc1) (mul_ne_zero ((by norm_num : (54 : K) ≠ 0)) hs))⟩, by b1_jp,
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
      ⟨by b1_om, by b1_om, by b1_om, by b1_zto, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-39366 : K) ≠ 0)) hs) hv_nz1) hc1) hc1) hc1) hc1) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2) hc2) hc2) hc2) hc2))⟩, by b1_jp,
      (by b1_om), by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-24 : K) ≠ 0)) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2) hc2))⟩, by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_zto, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (243 : K) ≠ 0)) hc1) hc1) hc1) hc1) hc1) hs_nz4) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2) hc2) hc2))⟩, by b1_jp⟩,
     ⟨⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (486 : K) ≠ 0)) hs) hc1) hc1) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (486 : K) ≠ 0)) hs) hc1) hc1) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (486 : K) ≠ 0)) hs) hc1) hc1) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-81 : K) ≠ 0)) hv_nz1) hc1) hc1) (hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (by norm_num : (-1 : K) ≠ 0), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (hc2) hs_nz4) (mul_ne_zero (mul_ne_zero ((by norm_num : (2 : K) ≠ 0)) hc1) hs)), by b1_om, by b1_om, by b1_eq⟩,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp⟩⟩

set_option linter.unusedVariables false in
set_option maxHeartbeats 2400000 in
private theorem c2a_neg_eq_ne_L3_cond {K : Type u} [Field K] [CharZero K]
    (v₁ v₂ v₃ : ℤ) {c₁ c₂ s : K}
    (hc1 : c₁ ≠ 0) (hc2 : c₂ ≠ 0) (hs : s ≠ 0)
    (hv1 : 0 ≤ v₁)
    (hv2 : v₂ = v₁)
    (hv3 : v₃ = -v₁ - 1)
    (hc_nz : (c₁ + ((2 : K) * (c₂ * c₂) * (v₁ : K)) + ((2 : K) * (c₂ * c₂))) ≠ 0)
    (hv_nz1 : ((v₁ : K) + (1 : K)) ≠ 0)
    (hs_nz1 : (-((2 : K) * c₁) + ((27 : K) * (c₂ * c₂) * s * (v₁ : K)) + ((27 : K) * (c₂ * c₂) * s)) ≠ 0)
    (hs_nz2 : (-((46 : K) * c₁) + ((27 : K) * (c₂ * c₂) * s * (v₁ : K)) + ((27 : K) * (c₂ * c₂) * s) - ((8 : K) * (c₂ * c₂) * (v₁ : K)) - ((8 : K) * (c₂ * c₂))) ≠ 0)
    (hs_nz3 : (-((6 : K) * c₁) + ((27 : K) * (c₂ * c₂) * s * (v₁ : K)) + ((27 : K) * (c₂ * c₂) * s) - ((8 : K) * (c₂ * c₂) * (v₁ : K)) - ((8 : K) * (c₂ * c₂))) ≠ 0)
    (hs_nz4 : ((c₂ * (v₁ : K)) + c₂ - ((2 : K) * s)) ≠ 0) :
    B1StepStgCond ⟨.XE (.TL), .XR, .XE (.TL), .XL, .XL, .XE (.TR), .XL, .XE (.TE 0), .XR, .XL, .XL, .XL, .XL, .XE (.TR), .XL, .XE (.TR)⟩ (v₁) (v₁) (-v₁ - 1) (c₁) c₂
      ⟨(-3 * v₁ + 2 * v₂ - 1), (-3 * v₁ + 2 * v₂ + v₃ - 1), (-3 * v₁ + v₂ + v₃ - 1), (-3 * v₁ + v₂ + 2 * v₃ - 2)⟩ ⟨(-v₃), (-3 * v₁ + 2 * v₂ + v₃ - 1), (-v₂), (-3 * v₁ + v₂ + 2 * v₃ - 2)⟩ ⟨(-v₃), 0, 1, v₃⟩
      ⟨⟨1, 1, [(1 : K)]⟩, ⟨1, 2, [((2 : K) * c₁)]⟩, ⟨1, 1, [(((-(1 : K))) / (c₂))]⟩, ⟨1, 2, [(((-(2 : K) * c₁)) / (c₂))]⟩⟩
      ⟨⟨1, 0, [(-(3 : K))]⟩, ⟨1, 2, [((((9 : K) * c₁ * s)) / ((2 : K)))]⟩, ⟨1, 0, [(((2 : K)) / (c₂))]⟩, ⟨1, 2, [(((-(3 : K) * c₁ * s)) / (c₂))]⟩⟩
      ⟨⟨1, 0, [(-(1 : K))]⟩, ⟨1, 1, [(((-(3 : K) * c₁)) / ((2 : K) * s))]⟩, ⟨1, 0, [(((-(v₁ : K) * c₂ - c₂ + (2 : K) * s)) / (c₂))]⟩, ⟨1, 1, [(((-(3 : K) * (v₁ : K) * c₁ * c₂ - (3 : K) * c₁ * c₂ + (6 : K) * c₁ * s)) / ((2 : K) * c₂ * s))]⟩⟩
      ⟨(-v₃), (v₁ - v₂ - v₃), (-v₂), (v₁ - 2 * v₂ - 1)⟩ ⟨(-3 * v₁ + 2 * v₂ - 1), (v₁ - v₃ + 1), (-3 * v₁ + v₂ + v₃ - 1), (v₁ - v₂)⟩ ⟨(-4 * v₁ + 3 * v₂ + v₃ - 1), (-4 * v₁ + 3 * v₂ + 2 * v₃ - 1), (-4 * v₁ + 2 * v₂ + 2 * v₃ - 1), (-4 * v₁ + 2 * v₂ + 3 * v₃ - 2)⟩
      ⟨⟨1, 3, [(((-(2 : K) * c₁)) / (c₂))]⟩,
       ⟨1, 2, [((((9 : K) * c₁ * s)) / (c₂))]⟩,
       ⟨1, 1, [((((3 : K) * (v₁ : K) * c₁ * c₂ + (3 : K) * c₁ * c₂ - (6 : K) * c₁ * s)) / ((2 : K) * c₂ * s))]⟩,
       ⟨1, 1, [(-(3 : K))]⟩,
       ⟨1, 1, [(((1 : K)) / (c₂))]⟩,
       ⟨1, 2, [(((-(3 : K) * (v₁ : K) * c₁ * c₂ - (3 : K) * c₁ * c₂ + (6 : K) * c₁ * s)) / (s * c₂ * c₂))]⟩,
       ⟨1, 2, [((((2 : K) * (v₁ : K) * c₁ * c₂ + (2 : K) * c₁ * c₂ - (4 : K) * c₁ * s)) / (c₂ * c₂))]⟩,
       ⟨1, 3, [((((9 : K) * (v₁ : K) * c₁ * c₁ * c₂ + (9 : K) * c₁ * c₁ * c₂ - (18 : K) * c₁ * c₁ * s)) / ((2 : K) * c₂ * c₂))]⟩,
       ⟨1, 3, [(((-(6 : K) * c₁)) / (c₂))]⟩,
       ⟨1, 5, [((((9 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₂ + (9 : K) * c₁ * c₁ * c₁ * c₂ - (18 : K) * c₁ * c₁ * c₁ * s)) / (c₂ * c₂ * c₂))]⟩,
       ⟨1, 5, [(((-(27 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₂ - (27 : K) * c₁ * c₁ * c₁ * c₂ + (54 : K) * c₁ * c₁ * c₁ * s)) / (c₂ * c₂))]⟩,
       ⟨1, 4, [(((-(27 : K) * c₁ * c₁)) / ((2 : K) * c₂))]⟩,
       ⟨1, 4, [(((-(9 : K) * c₁ * c₁ * s)) / (c₂))]⟩,
       ⟨1, 6, [(((-(27 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₂ - (27 : K) * c₁ * c₁ * c₁ * c₂ + (54 : K) * c₁ * c₁ * c₁ * s)) / (c₂ * c₂ * c₂))]⟩,
       ⟨1, 2, [(-(6 : K) * c₁)]⟩,
       ⟨1, 2, [((((2 : K) * c₁)) / (c₂))]⟩,
       ⟨1, -2, [(((-c₂ * c₂ * s)) / ((3 : K) * c₁ * ((c₂ * (v₁ : K)) + c₂ - ((2 : K) * s))))]⟩,
       ⟨1, 1, [((((9 : K) * c₁)) / ((4 : K)))]⟩,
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
       ⟨1, 2, [(((-(3 : K) * (v₁ : K) * c₁ * c₁ * c₂ - (3 : K) * c₁ * c₁ * c₂ + (6 : K) * c₁ * c₁ * s)) / (s * c₂ * c₂))]⟩,
       ⟨1, 2, [(((-(3 : K) * (v₁ : K) * c₁ * c₂ - (3 : K) * c₁ * c₂ + (6 : K) * c₁ * s)) / (c₂ * s))]⟩,
       ⟨1, 3, [((((9 : K) * (v₁ : K) * c₁ * c₁ * c₂ + (9 : K) * c₁ * c₁ * c₂ - (18 : K) * c₁ * c₁ * s)) / ((2 : K) * c₂ * c₂))]⟩,
       ⟨1, 5, [((((9 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₂ * c₂ + (18 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₂ * c₂ - (36 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₂ * s + (9 : K) * c₁ * c₁ * c₁ * c₂ * c₂ - (36 : K) * c₁ * c₁ * c₁ * c₂ * s + (36 : K) * c₁ * c₁ * c₁ * s * s)) / (c₂ * c₂ * c₂))]⟩,
       ⟨1, 3, [((((9 : K) * (v₁ : K) * c₁ * c₁ * c₂ + (9 : K) * c₁ * c₁ * c₂ - (18 : K) * c₁ * c₁ * s)) / ((2 : K) * c₂ * c₂))]⟩,
       ⟨1, 7, [((((27 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₂ * c₂ * c₂ + (81 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₂ * c₂ * c₂ - (162 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₂ * c₂ * s + (81 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₂ * c₂ * c₂ - (324 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₂ * c₂ * s + (324 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₂ * s * s + (27 : K) * c₁ * c₁ * c₁ * c₁ * c₂ * c₂ * c₂ - (162 : K) * c₁ * c₁ * c₁ * c₁ * c₂ * c₂ * s + (324 : K) * c₁ * c₁ * c₁ * c₁ * c₂ * s * s - (216 : K) * c₁ * c₁ * c₁ * c₁ * s * s * s)) / (s * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 7, [(((-(27 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ * c₂ - (54 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ * c₂ + (108 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ * s - (27 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ * c₂ + (108 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ * s - (108 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s)) / (s * c₂ * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 8, [((((54 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ * c₂ + (108 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ * c₂ - (216 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ * s + (54 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ * c₂ - (216 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ * s + (216 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s)) / (s * c₂ * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 8, [(((-(36 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₂ * c₂ - (72 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₂ * c₂ + (144 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₂ * s - (36 : K) * c₁ * c₁ * c₁ * c₁ * c₂ * c₂ + (144 : K) * c₁ * c₁ * c₁ * c₁ * c₂ * s - (144 : K) * c₁ * c₁ * c₁ * c₁ * s * s)) / (c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 7, [(((-(27 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₂ * c₂ - (54 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₂ * c₂ + (108 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₂ * s - (27 : K) * c₁ * c₁ * c₁ * c₁ * c₂ * c₂ + (108 : K) * c₁ * c₁ * c₁ * c₁ * c₂ * s - (108 : K) * c₁ * c₁ * c₁ * c₁ * s * s)) / (s * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 6, [((((18 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₂ + (18 : K) * c₁ * c₁ * c₁ * c₂ - (36 : K) * c₁ * c₁ * c₁ * s)) / (c₂ * c₂ * c₂))]⟩,
       ⟨1, 1, [(2 : K)]⟩,
       ⟨1, 1, [(((-(4 : K) * c₂ * s)) / ((3 : K) * c₁))]⟩,
       ⟨1, -1, [((((2 : K) * c₂ * c₂ * s)) / ((3 : K) * c₁ * c₁ * ((c₂ * (v₁ : K)) + c₂ - ((2 : K) * s))))]⟩,
       ⟨1, -1, [(((1 : K)) / ((2 : K)))]⟩,
       ⟨1, -1, [(((-(3 : K) * c₁)) / ((4 : K) * c₂ * s))]⟩,
       ⟨1, 1, [((((3 : K) * (v₁ : K) * c₁ * c₁ * c₂ + (3 : K) * c₁ * c₁ * c₂ - (6 : K) * c₁ * c₁ * s)) / ((2 : K) * s * c₂ * c₂))]⟩,
       ⟨⟨1, 0, [(((-(3 : K))) / ((2 : K)))]⟩, ⟨1, 1, [((((9 : K) * c₁ * c₁)) / ((2 : K) * c₂ * s))]⟩, ⟨1, 0, [(((1 : K)) / ((2 : K) * c₂))]⟩, ⟨1, 1, [(((-(3 : K) * c₁ * c₁)) / ((2 : K) * s * c₂ * c₂))]⟩⟩,
       ⟨⟨1, 1, [(2 : K)]⟩, ⟨1, 0, [(-c₁)]⟩, ⟨1, 2, [(((-(3 : K) * (v₁ : K) * c₁ * c₂ - (3 : K) * c₁ * c₂ + (6 : K) * c₁ * s)) / (s * c₂ * c₂))]⟩, ⟨1, 1, [((((3 : K) * (v₁ : K) * c₁ * c₁ * c₂ + (3 : K) * c₁ * c₁ * c₂ - (6 : K) * c₁ * c₁ * s)) / ((2 : K) * s * c₂ * c₂))]⟩⟩,
       ⟨⟨1, 1, [(((-(4 : K) * c₂ * s)) / ((3 : K) * c₁))]⟩, ⟨1, 2, [(-(3 : K) * c₂ * s)]⟩, ⟨1, 1, [((((4 : K) * s)) / ((3 : K) * c₁))]⟩, ⟨1, 2, [((3 : K) * s)]⟩⟩⟩ := by
  dsimp (config := { zeta := true, beta := true, iota := true, proj := true }) only [B1StepStgCond]
  try generalize h__d4 : (-((46 : K) * c₁) + ((27 : K) * (c₂ * c₂) * s * (v₁ : K)) + ((27 : K) * (c₂ * c₂) * s) - ((8 : K) * (c₂ * c₂) * (v₁ : K)) - ((8 : K) * (c₂ * c₂))) = d__4 at *
  try generalize h__d5 : (-((6 : K) * c₁) + ((27 : K) * (c₂ * c₂) * s * (v₁ : K)) + ((27 : K) * (c₂ * c₂) * s) - ((8 : K) * (c₂ * c₂) * (v₁ : K)) - ((8 : K) * (c₂ * c₂))) = d__5 at *
  try generalize h__d3 : (-((2 : K) * c₁) + ((27 : K) * (c₂ * c₂) * s * (v₁ : K)) + ((27 : K) * (c₂ * c₂) * s)) = d__3 at *
  try generalize h__d1 : (c₁ + ((2 : K) * (c₂ * c₂) * (v₁ : K)) + ((2 : K) * (c₂ * c₂))) = d__1 at *
  try generalize h__d6 : ((c₂ * (v₁ : K)) + c₂ - ((2 : K) * s)) = d__6 at *
  try generalize h__d2 : ((v₁ : K) + (1 : K)) = d__2 at *
  refine ⟨⟨by omega, by omega, by omega, by omega, by omega, by omega,
      by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
      by omega, by omega, by omega, by omega⟩,
     ⟨by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero ((by norm_num : (1 : K) ≠ 0)) (hc2))⟩, by b1_jp,
      (by b1_om), by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (2 : K) ≠ 0)) hc1) hs_nz4) (mul_ne_zero (hc2) hc2))⟩, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-9 : K) ≠ 0)) hs) hc1) hc1) (hc2))⟩, by b1_jp,
      (by b1_om), by b1_jp⟩,
     ⟨⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-27 : K) ≠ 0)) hc1) hc1) hc1) hs_nz4) (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-27 : K) ≠ 0)) hc1) hc1) hc1) hs_nz4) (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-27 : K) ≠ 0)) hc1) hc1) hc1) hs_nz4) (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero ((by norm_num : (-6 : K) ≠ 0)) hc1) (hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero ((by norm_num : (-6 : K) ≠ 0)) hc1) (hc2)), by b1_om, by b1_om, by b1_eq⟩,
      by b1_jp,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (9 : K) ≠ 0)) hc1) hc1) hs_nz4) (mul_ne_zero (mul_ne_zero ((by norm_num : (2 : K) ≠ 0)) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩⟩,
     ⟨by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev⟩,
     ⟨by b1_jp, ⟨by b1_om, by b1_om, by b1_om, by b1_zto, by b1_nz_goal (by norm_num : (-2 : K) ≠ 0)⟩, by b1_jp, by b1_jp,
      by b1_jp, (by b1_om), by b1_jp,
      by b1_jp, by b1_jp, (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-36 : K) ≠ 0)) hc1) hc1) hc1) hc1) hs_nz4) hs_nz4) (mul_ne_zero (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2) hc2))⟩, by b1_jp,
      (by b1_om), by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (18 : K) ≠ 0)) hc1) hc1) hc1) hs_nz4) (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2))⟩, by b1_jp⟩,
     ⟨⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (27 : K) ≠ 0)) hc1) hc1) hc1) hc1) hc1) hs_nz4) hs_nz4) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hs) hc2) hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (27 : K) ≠ 0)) hc1) hc1) hc1) hc1) hc1) hs_nz4) hs_nz4) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hs) hc2) hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (27 : K) ≠ 0)) hc1) hc1) hc1) hc1) hc1) hs_nz4) hs_nz4) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hs) hc2) hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (by norm_num : (2 : K) ≠ 0), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-4 : K) ≠ 0)) hc2) hs) (mul_ne_zero ((by norm_num : (3 : K) ≠ 0)) hc1)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (2 : K) ≠ 0)) hs) hc2) hc2) (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (3 : K) ≠ 0)) hc1) hc1) hs_nz4)), by b1_om, by b1_om, by b1_eq⟩,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp⟩⟩

set_option linter.unusedVariables false in
set_option maxHeartbeats 2400000 in
private theorem c2a_neg_eq_ne_R0_cond {K : Type u} [Field K] [CharZero K]
    (v₁ v₂ v₃ : ℤ) {c₁ c₂ s : K}
    (hc1 : c₁ ≠ 0) (hc2 : c₂ ≠ 0) (hs : s ≠ 0)
    (hv1 : 0 ≤ v₁)
    (hv2 : v₂ = v₁)
    (hv3 : v₃ = -v₁ - 1)
    (hc_nz : (c₁ + ((2 : K) * (c₂ * c₂) * (v₁ : K)) + ((2 : K) * (c₂ * c₂))) ≠ 0)
    (hv_nz1 : ((v₁ : K) + (1 : K)) ≠ 0)
    (hs_nz1 : (-((2 : K) * c₁) + ((27 : K) * (c₂ * c₂) * s * (v₁ : K)) + ((27 : K) * (c₂ * c₂) * s)) ≠ 0)
    (hs_nz2 : (-((46 : K) * c₁) + ((27 : K) * (c₂ * c₂) * s * (v₁ : K)) + ((27 : K) * (c₂ * c₂) * s) - ((8 : K) * (c₂ * c₂) * (v₁ : K)) - ((8 : K) * (c₂ * c₂))) ≠ 0)
    (hs_nz3 : (-((6 : K) * c₁) + ((27 : K) * (c₂ * c₂) * s * (v₁ : K)) + ((27 : K) * (c₂ * c₂) * s) - ((8 : K) * (c₂ * c₂) * (v₁ : K)) - ((8 : K) * (c₂ * c₂))) ≠ 0)
    (hs_nz4 : ((c₂ * (v₁ : K)) + c₂ - ((2 : K) * s)) ≠ 0) :
    B1StepStgCond ⟨.XE (.TL), .XR, .XE (.TL), .XL, .XL, .XE (.TR), .XL, .XE (.TE 0), .XE (.TL), .XL, .XL, .XL, .XL, .XE (.TE 0), .XL, .XE (.TE 0)⟩ (v₁) (v₁) (-v₁ - 1) (c₁) c₂
      ⟨(-v₃), 0, (-v₁), (-v₁ + v₃ - 1)⟩ ⟨(-v₃), 0, (-v₁), (-v₁ + v₃ - 1)⟩ ⟨(-v₃), 0, 1, v₃⟩
      ⟨⟨2, 0, [(-(2 : K))]⟩, ⟨2, 1, [(-(4 : K) * c₁)]⟩, ⟨4, 0, [(((1 : K)) / (c₂))]⟩, ⟨4, 1, [((((2 : K) * c₁)) / (c₂))]⟩⟩
      ⟨⟨2, 0, [(-(2 : K))]⟩, ⟨2, 1, [(-(6 : K) * c₁ * s)]⟩, ⟨4, 0, [(((1 : K)) / (c₂))]⟩, ⟨4, 1, [((((3 : K) * c₁ * s)) / (c₂))]⟩⟩
      ⟨⟨2, 0, [(-(1 : K))]⟩, ⟨2, 1, [(((-(3 : K) * c₁)) / ((2 : K) * s))]⟩, ⟨4, 0, [((((2 : K) * s)) / (c₂))]⟩, ⟨4, 1, [((((3 : K) * c₁)) / (c₂))]⟩⟩
      ⟨(v₁ - v₂ - v₃), (v₁ - v₂ - v₃), (-v₂), (-v₂ - 1)⟩ ⟨(-v₁ + v₂ - v₃), (v₂ - v₃ + 1), (-v₁), 0⟩ ⟨(-v₁ + v₂), (-v₁ + v₂ + v₃), (-v₁ + v₃), (-v₁ + 2 * v₃ - 1)⟩
      ⟨⟨2, 1, [(((-(4 : K) * c₁)) / (c₂))]⟩,
       ⟨2, 1, [(((-(6 : K) * c₁ * s)) / (c₂))]⟩,
       ⟨2, 1, [(((-(3 : K) * c₁)) / (c₂))]⟩,
       ⟨2, 0, [(4 : K)]⟩,
       ⟨2, 0, [(((-(1 : K))) / (c₂)), ((((3 : K) * c₁)) / (c₂ * s))]⟩,
       ⟨2, 1, [(((-(6 : K) * c₁)) / (c₂ * c₂))]⟩,
       ⟨2, 1, [((((4 : K) * c₁ * s)) / (c₂ * c₂)), (((-(12 : K) * c₁ * c₁)) / (c₂ * c₂))]⟩,
       ⟨2, 2, [((((9 : K) * c₁ * c₁ * s)) / (c₂ * c₂))]⟩,
       ⟨2, 1, [(((-(8 : K) * c₁)) / (c₂))]⟩,
       ⟨2, 3, [(((-(18 : K) * c₁ * c₁ * c₁ * s)) / (c₂ * c₂ * c₂))]⟩,
       ⟨2, 3, [((((72 : K) * c₁ * c₁ * c₁ * s)) / (c₂ * c₂))]⟩,
       ⟨2, 2, [(((-(18 : K) * c₁ * c₁)) / (c₂))]⟩,
       ⟨2, 2, [(((-(12 : K) * c₁ * c₁ * s)) / (c₂)), (((-(36 : K) * c₁ * c₁ * c₁)) / (c₂))]⟩,
       ⟨2, 3, [(((-(72 : K) * c₁ * c₁ * c₁ * s)) / (c₂ * c₂ * c₂))]⟩,
       ⟨2, 1, [((8 : K) * c₁)]⟩,
       ⟨2, 1, [(((-(2 : K) * c₁)) / (c₂))]⟩,
       ⟨2, -1, [(((-c₂ * c₂)) / ((6 : K) * c₁)), (((-c₂ * c₂)) / ((2 : K) * s))]⟩,
       ⟨2, 1, [((((9 : K) * c₁)) / ((4 : K)))]⟩,
       ⟨2, 0, [(1 : K), (((-(3 : K) * c₁)) / (s))]⟩,
       ⟨2, 0, [(1 : K), ((((3 : K) * c₁)) / (s))]⟩,
       ⟨2, 0, [(1 : K), (((-(3 : K) * c₁)) / (s))]⟩,
       ⟨1, 0, [c₁]⟩,
       ⟨2, 0, [c₂, (((-(3 : K) * (v₁ : K) * c₁ * c₂)) / (s))]⟩,
       ⟨2, 0, [(1 : K), ((((3 : K) * (v₁ : K) * c₁ + (3 : K) * c₁)) / (s))]⟩,
       ⟨2, 0, [c₁, ((((3 : K) * (v₁ : K) * c₁ * c₁)) / (s))]⟩,
       ⟨1, 0, [c₂]⟩,
       ⟨2, 0, [(1 : K), (((-(3 : K) * (v₁ : K) * c₁ - (3 : K) * c₁)) / (s))]⟩,
       ⟨1, 0, [c₁]⟩,
       ⟨2, 0, [c₂, (((-(3 : K) * (v₁ : K) * c₁ * c₂)) / (s))]⟩,
       ⟨2, 0, [(1 : K), ((((3 : K) * (v₁ : K) * c₁ + (3 : K) * c₁)) / (s))]⟩,
       ⟨1, 0, [(((-c₁)) / (c₂))]⟩,
       ⟨2, 0, [(3 : K), ((((15 : K) * (v₁ : K) * c₁ + (15 : K) * c₁)) / (s))]⟩,
       ⟨2, 1, [((((6 : K) * c₁)) / (c₂)), ((((30 : K) * (v₁ : K) * c₁ * c₁ + (30 : K) * c₁ * c₁)) / (c₂ * s))]⟩,
       ⟨2, 1, [(((-(6 : K) * c₁ * c₁)) / (c₂ * c₂)), (((-(18 : K) * (v₁ : K) * c₁ * c₁ * c₁)) / (s * c₂ * c₂))]⟩,
       ⟨2, 0, [(1 : K), (((-(6 : K) * c₁)) / (c₂))]⟩,
       ⟨2, 2, [((((9 : K) * c₁ * c₁ * s)) / (c₂ * c₂)), ((((27 : K) * (v₁ : K) * c₁ * c₁ * c₁ + (27 : K) * c₁ * c₁ * c₁)) / (c₂ * c₂))]⟩,
       ⟨2, 3, [((((36 : K) * c₁ * c₁ * c₁ * s * s)) / (c₂ * c₂ * c₂)), (((-(108 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * s - (108 : K) * c₁ * c₁ * c₁ * c₁ * s)) / (c₂ * c₂ * c₂))]⟩,
       ⟨1, 2, [((((9 : K) * c₁ * c₁ * s)) / (c₂ * c₂))]⟩,
       ⟨2, 3, [(((-(36 : K) * c₁ * c₁ * c₁ * s * s)) / (c₂ * c₂ * c₂)), ((((108 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₂ * s + (108 : K) * c₁ * c₁ * c₁ * c₁ * c₂ * s + (216 : K) * c₁ * c₁ * c₁ * c₁ * s * s)) / (c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨2, 4, [((((108 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s)) / (c₂ * c₂ * c₂ * c₂ * c₂)), ((((648 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (324 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 4, [((((324 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s)) / (c₂ * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨2, 4, [(((-(144 : K) * c₁ * c₁ * c₁ * c₁ * s * s)) / (c₂ * c₂ * c₂ * c₂)), (((-(432 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s)) / (c₂ * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨2, 3, [(((-(18 : K) * c₁ * c₁ * c₁ * s)) / (c₂ * c₂ * c₂)), (((-(54 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₂ - (54 : K) * c₁ * c₁ * c₁ * c₁ * c₂ + (108 : K) * c₁ * c₁ * c₁ * c₁ * s)) / (c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨2, 3, [((((36 : K) * c₁ * c₁ * c₁ * s)) / (c₂ * c₂ * c₂)), ((((216 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₂ + (216 : K) * c₁ * c₁ * c₁ * c₁ * c₂ + (108 : K) * c₁ * c₁ * c₁ * c₁ * s)) / (c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 0, [(-(3 : K))]⟩,
       ⟨2, 0, [((((4 : K) * c₂ * s)) / ((3 : K) * c₁)), (-(8 : K) * (v₁ : K) * c₂ - (4 : K) * c₂ + (4 : K) * s)]⟩,
       ⟨2, -1, [(((-c₂ * c₂)) / ((3 : K) * c₁ * c₁)), (((-c₂ * c₂ - c₂ * s)) / (c₁ * s))]⟩,
       ⟨1, 0, [(((-(1 : K))) / ((3 : K)))]⟩,
       ⟨1, 0, [((((3 : K) * c₁)) / ((4 : K) * c₂ * s))]⟩,
       ⟨1, 1, [(((-(3 : K) * c₁ * c₁)) / (c₂ * c₂))]⟩,
       ⟨⟨1, 0, [(((-(4 : K))) / ((3 : K)))]⟩, ⟨1, 1, [((((6 : K) * c₁ * c₁)) / (c₂ * s))]⟩, ⟨1, 0, [(((1 : K)) / ((3 : K) * c₂))]⟩, ⟨1, 1, [(((-(3 : K) * c₁ * c₁)) / ((2 : K) * s * c₂ * c₂))]⟩⟩,
       ⟨⟨1, 0, [(-(3 : K))]⟩, ⟨1, 0, [(((-(3 : K) * c₁)) / ((2 : K)))]⟩, ⟨1, 1, [(((-(6 : K) * c₁)) / (c₂ * c₂))]⟩, ⟨1, 1, [(((-(3 : K) * c₁ * c₁)) / (c₂ * c₂))]⟩⟩,
       ⟨⟨2, 0, [((((4 : K) * c₂ * s)) / ((3 : K) * c₁)), (-(8 : K) * (v₁ : K) * c₂ - (4 : K) * c₂ + (4 : K) * s)]⟩, ⟨2, 1, [((3 : K) * c₂ * s), (-(18 : K) * (v₁ : K) * c₁ * c₂ - (9 : K) * c₁ * c₂ + (9 : K) * c₁ * s)]⟩, ⟨2, 0, [(((-(4 : K) * s)) / ((3 : K) * c₁)), (((-(4 : K) * s)) / (c₂))]⟩, ⟨2, 1, [(-(3 : K) * s), (((-(9 : K) * c₁ * c₂ - (9 : K) * c₁ * s)) / (c₂))]⟩⟩⟩ := by
  dsimp (config := { zeta := true, beta := true, iota := true, proj := true }) only [B1StepStgCond]
  try generalize h__d4 : (-((46 : K) * c₁) + ((27 : K) * (c₂ * c₂) * s * (v₁ : K)) + ((27 : K) * (c₂ * c₂) * s) - ((8 : K) * (c₂ * c₂) * (v₁ : K)) - ((8 : K) * (c₂ * c₂))) = d__4 at *
  try generalize h__d5 : (-((6 : K) * c₁) + ((27 : K) * (c₂ * c₂) * s * (v₁ : K)) + ((27 : K) * (c₂ * c₂) * s) - ((8 : K) * (c₂ * c₂) * (v₁ : K)) - ((8 : K) * (c₂ * c₂))) = d__5 at *
  try generalize h__d3 : (-((2 : K) * c₁) + ((27 : K) * (c₂ * c₂) * s * (v₁ : K)) + ((27 : K) * (c₂ * c₂) * s)) = d__3 at *
  try generalize h__d1 : (c₁ + ((2 : K) * (c₂ * c₂) * (v₁ : K)) + ((2 : K) * (c₂ * c₂))) = d__1 at *
  try generalize h__d6 : ((c₂ * (v₁ : K)) + c₂ - ((2 : K) * s)) = d__6 at *
  try generalize h__d2 : ((v₁ : K) + (1 : K)) = d__2 at *
  refine ⟨⟨by omega, by omega, by omega, by omega, by omega, by omega,
      by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
      by omega, by omega, by omega, by omega⟩,
     ⟨by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero ((by norm_num : (-1 : K) ≠ 0)) (hc2))⟩, by b1_jp,
      (by b1_om), by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (4 : K) ≠ 0)) hc1) hs) (mul_ne_zero (hc2) hc2))⟩, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-12 : K) ≠ 0)) hs) hc1) hc1) (hc2))⟩, by b1_jp,
      (by b1_om), by b1_jp⟩,
     ⟨⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-72 : K) ≠ 0)) hs) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-72 : K) ≠ 0)) hs) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-72 : K) ≠ 0)) hs) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero ((by norm_num : (-8 : K) ≠ 0)) hc1) (hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero ((by norm_num : (-8 : K) ≠ 0)) hc1) (hc2)), by b1_om, by b1_om, by b1_eq⟩,
      by b1_jp,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (9 : K) ≠ 0)) hs) hc1) hc1) (mul_ne_zero (hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩⟩,
     ⟨by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev⟩,
     ⟨by b1_jp, ⟨by b1_om, by b1_om, by b1_om, by b1_zto, by b1_nz_goal (by norm_num : (3 : K) ≠ 0)⟩, by b1_jp, by b1_jp,
      by b1_jp, ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (by norm_num : (1 : K) ≠ 0)⟩, by b1_jp,
      by b1_jp, by b1_jp, (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_zto, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-144 : K) ≠ 0)) hs) hs) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2) hc2))⟩, by b1_jp,
      (by b1_om), by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_zto, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (36 : K) ≠ 0)) hs) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2))⟩, by b1_jp⟩,
     ⟨⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-108 : K) ≠ 0)) hs) hc1) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-108 : K) ≠ 0)) hs) hc1) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-108 : K) ≠ 0)) hs) hc1) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (by norm_num : (-3 : K) ≠ 0), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (4 : K) ≠ 0)) hc2) hs) (mul_ne_zero ((by norm_num : (3 : K) ≠ 0)) hc1)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-1 : K) ≠ 0)) hc2) hc2) (mul_ne_zero (mul_ne_zero ((by norm_num : (3 : K) ≠ 0)) hc1) hc1)), by b1_om, by b1_om, by b1_eq⟩,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp⟩⟩

set_option linter.unusedVariables false in
set_option maxHeartbeats 2400000 in
private theorem c2a_neg_eq_ne_R1_cond {K : Type u} [Field K] [CharZero K]
    (v₁ v₂ v₃ : ℤ) {c₁ c₂ s : K}
    (hc1 : c₁ ≠ 0) (hc2 : c₂ ≠ 0) (hs : s ≠ 0)
    (hv1 : 0 ≤ v₁)
    (hv2 : v₂ = v₁)
    (hv3 : v₃ = -v₁ - 1)
    (hc_nz : (c₁ + ((2 : K) * (c₂ * c₂) * (v₁ : K)) + ((2 : K) * (c₂ * c₂))) ≠ 0)
    (hv_nz1 : ((v₁ : K) + (1 : K)) ≠ 0)
    (hs_nz1 : (-((2 : K) * c₁) + ((27 : K) * (c₂ * c₂) * s * (v₁ : K)) + ((27 : K) * (c₂ * c₂) * s)) ≠ 0)
    (hs_nz2 : (-((46 : K) * c₁) + ((27 : K) * (c₂ * c₂) * s * (v₁ : K)) + ((27 : K) * (c₂ * c₂) * s) - ((8 : K) * (c₂ * c₂) * (v₁ : K)) - ((8 : K) * (c₂ * c₂))) ≠ 0)
    (hs_nz3 : (-((6 : K) * c₁) + ((27 : K) * (c₂ * c₂) * s * (v₁ : K)) + ((27 : K) * (c₂ * c₂) * s) - ((8 : K) * (c₂ * c₂) * (v₁ : K)) - ((8 : K) * (c₂ * c₂))) ≠ 0)
    (hs_nz4 : ((c₂ * (v₁ : K)) + c₂ - ((2 : K) * s)) ≠ 0) :
    B1StepStgCond ⟨.XE (.TL), .XR, .XE (.TL), .XL, .XL, .XE (.TR), .XL, .XL, .XR, .XL, .XL, .XL, .XE (.TE 1), .XL, .XL, .XL⟩ (v₁) (v₁) (-v₁ - 1) (c₁) c₂
      ⟨(-v₃), 0, (-v₁), (-v₁ + v₃ - 1)⟩ ⟨(-v₃), 0, (-v₁), (-v₁ + v₃ - 1)⟩ ⟨(-v₁ + v₂), (-v₁ + v₂ + v₃), (-v₁ + v₃), (-v₁ + 2 * v₃ - 1)⟩
      ⟨⟨2, 0, [(-(3 : K))]⟩, ⟨2, 1, [(((-(3 : K) * c₁)) / ((2 : K)))]⟩, ⟨4, 0, [(((2 : K)) / (c₂))]⟩, ⟨4, 1, [((c₁) / (c₂))]⟩⟩
      ⟨⟨2, 0, [(-(4 : K))]⟩, ⟨2, 1, [(((-(4 : K) * c₁)) / ((3 : K)))]⟩, ⟨4, 0, [(((3 : K)) / (c₂))]⟩, ⟨4, 1, [((c₁) / (c₂))]⟩⟩
      ⟨⟨2, 0, [((((4 : K) * c₂ * s)) / ((3 : K) * c₁)), (-(8 : K) * (v₁ : K) * c₂ - (4 : K) * c₂ + (4 : K) * s)]⟩, ⟨2, 1, [((3 : K) * c₂ * s), (-(18 : K) * (v₁ : K) * c₁ * c₂ - (9 : K) * c₁ * c₂ + (9 : K) * c₁ * s)]⟩, ⟨2, 0, [(((-(4 : K) * s)) / ((3 : K) * c₁)), (((-(4 : K) * s)) / (c₂))]⟩, ⟨2, 1, [(-(3 : K) * s), (((-(9 : K) * c₁ * c₂ - (9 : K) * c₁ * s)) / (c₂))]⟩⟩
      ⟨(2 * v₁ - 2 * v₂ - 2 * v₃), (3 * v₁ - 2 * v₂ - 2 * v₃ + 1), (-v₂), (v₁ - v₂)⟩ ⟨(-2 * v₁ + 2 * v₂), (v₁ + v₂ - v₃ + 2), (-2 * v₁ + v₃ - 1), (v₁ - v₂)⟩ ⟨(-3 * v₁ + 2 * v₂ + v₃ - 1), (-3 * v₁ + 2 * v₂ + 2 * v₃ - 1), (-3 * v₁ + v₂ + 2 * v₃ - 1), (-3 * v₁ + v₂ + 3 * v₃ - 2)⟩
      ⟨⟨2, 1, [(((-(3 : K) * c₁)) / (c₂))]⟩,
       ⟨2, 1, [(((-(4 : K) * c₁)) / (c₂))]⟩,
       ⟨2, 1, [(((-(4 : K) * c₂ * s * s)) / (c₁)), ((24 : K) * (v₁ : K) * c₂ * s - (24 : K) * s * s)]⟩,
       ⟨2, 0, [(12 : K)]⟩,
       ⟨2, 0, [((((8 : K) * s)) / ((3 : K) * c₁)), (((-(16 : K) * (v₁ : K) * c₂ - (27 : K) * c₂ * s - (8 : K) * c₂ + (8 : K) * s)) / (c₂))]⟩,
       ⟨2, 1, [((((27 : K) * s)) / (c₂)), ((((81 : K) * c₁ * c₂ + (81 : K) * c₁ * s)) / (c₂ * c₂))]⟩,
       ⟨2, 1, [(((-(4 : K) * s)) / ((3 : K) * c₂)), ((((27 : K) * c₁ * c₂ * s - (8 : K) * c₁ * s)) / ((2 : K) * c₂ * c₂))]⟩,
       ⟨2, 2, [(((-(3 : K) * c₁ * s)) / (c₂)), (((-(9 : K) * c₁ * c₁ * c₂ - (9 : K) * c₁ * c₁ * s)) / (c₂ * c₂))]⟩,
       ⟨2, 1, [((16 : K) * s), (((-(96 : K) * (v₁ : K) * c₁ * c₂ - (48 : K) * c₁ * c₂ + (48 : K) * c₁ * s)) / (c₂))]⟩,
       ⟨2, 3, [(((-(4 : K) * c₁ * s * s)) / (c₂)), ((((24 : K) * (v₁ : K) * c₁ * c₁ * c₂ * s - (24 : K) * c₁ * c₁ * s * s)) / (c₂ * c₂))]⟩,
       ⟨2, 3, [(((-(18 : K) * c₁ * c₁ * s)) / (c₂)), (((-(54 : K) * c₁ * c₁ * c₁ * c₂ - (54 : K) * c₁ * c₁ * c₁ * s)) / (c₂ * c₂))]⟩,
       ⟨2, 2, [((36 : K) * c₁ * s), (((-(216 : K) * (v₁ : K) * c₁ * c₁ * c₂ - (108 : K) * c₁ * c₁ * c₂ + (108 : K) * c₁ * c₁ * s)) / (c₂))]⟩,
       ⟨2, 2, [((((16 : K) * c₁ * s)) / ((9 : K))), (((-(32 : K) * (v₁ : K) * c₁ * c₁ * c₂ + (54 : K) * c₁ * c₁ * c₂ * s - (16 : K) * c₁ * c₁ * c₂ + (16 : K) * c₁ * c₁ * s)) / ((3 : K) * c₂))]⟩,
       ⟨2, 3, [(((-(48 : K) * c₁ * s * s)) / (c₂)), ((((288 : K) * (v₁ : K) * c₁ * c₁ * c₂ * s - (288 : K) * c₁ * c₁ * s * s)) / (c₂ * c₂))]⟩,
       ⟨2, 1, [((6 : K) * c₁)]⟩,
       ⟨2, 1, [((((4 : K) * s)) / ((3 : K))), (((-(8 : K) * (v₁ : K) * c₁ * c₂ - (4 : K) * c₁ * c₂ + (4 : K) * c₁ * s)) / (c₂))]⟩,
       ⟨2, -1, [((c₂) / ((27 : K) * s)), ((((27 : K) * c₁ * c₂ * s - (8 : K) * c₁ * c₂ - (8 : K) * c₁ * s)) / ((72 : K) * s * s))]⟩,
       ⟨2, 1, [((((9 : K) * c₁)) / ((4 : K)))]⟩,
       ⟨2, 0, [(1 : K), (((-(81 : K) * c₁)) / ((8 : K)))]⟩,
       ⟨2, 0, [(1 : K), ((((81 : K) * c₁)) / ((8 : K)))]⟩,
       ⟨2, 0, [(1 : K), (((-(81 : K) * c₁ * s - (24 : K) * c₁)) / ((8 : K) * s))]⟩,
       ⟨2, 0, [c₁, (((-(81 : K) * (v₁ : K) * c₁ * c₁)) / ((8 : K)))]⟩,
       ⟨2, 0, [c₂, (((-(81 : K) * (v₁ : K) * c₁ * c₂)) / ((8 : K)))]⟩,
       ⟨1, 0, [(1 : K)]⟩,
       ⟨2, 0, [c₁, ((((81 : K) * (v₁ : K) * c₁ * c₁)) / ((8 : K)))]⟩,
       ⟨2, 0, [c₂, ((((81 : K) * (v₁ : K) * c₁ * c₂)) / ((8 : K)))]⟩,
       ⟨1, 0, [(1 : K)]⟩,
       ⟨1, 0, [c₁]⟩,
       ⟨2, 0, [c₂, (((-(81 : K) * (v₁ : K) * c₁ * c₂ * s - (24 : K) * (v₁ : K) * c₁ * c₂)) / ((8 : K) * s))]⟩,
       ⟨2, 0, [(1 : K), ((((81 : K) * (v₁ : K) * c₁ * s + (24 : K) * (v₁ : K) * c₁ + (81 : K) * c₁ * s + (24 : K) * c₁)) / ((8 : K) * s))]⟩,
       ⟨2, 0, [((((8 : K) * s)) / ((3 : K))), (((-(27 : K) * (v₁ : K) * c₁ * c₂ * s - (16 : K) * (v₁ : K) * c₁ * c₂ - (27 : K) * c₁ * c₂ * s - (8 : K) * c₁ * c₂ + (8 : K) * c₁ * s)) / (c₂))]⟩,
       ⟨2, 0, [((((8 : K) * c₂ * s)) / ((3 : K) * c₁)), (-(27 : K) * (v₁ : K) * c₂ * s - (16 : K) * (v₁ : K) * c₂ - (27 : K) * c₂ * s - (8 : K) * c₂ + (8 : K) * s)]⟩,
       ⟨2, 1, [(((-(32 : K) * c₂ * s * s)) / ((9 : K) * c₁)), ((((108 : K) * (v₁ : K) * c₂ * s * s + (128 : K) * (v₁ : K) * c₂ * s + (108 : K) * c₂ * s * s + (64 : K) * c₂ * s - (64 : K) * s * s)) / ((3 : K)))]⟩,
       ⟨2, 1, [((((27 : K) * c₁ * s)) / (c₂)), ((((2187 : K) * (v₁ : K) * c₁ * c₁ * c₂ * s + (648 : K) * c₁ * c₁ * c₂ + (648 : K) * c₁ * c₁ * s)) / ((8 : K) * c₂ * c₂))]⟩,
       ⟨2, 1, [((27 : K) * s), ((((2187 : K) * (v₁ : K) * c₁ * c₂ * s + (648 : K) * c₁ * c₂ + (648 : K) * c₁ * s)) / ((8 : K) * c₂))]⟩,
       ⟨2, 2, [(((-(3 : K) * c₁ * s)) / (c₂)), (((-(243 : K) * (v₁ : K) * c₁ * c₁ * c₂ * s - (72 : K) * (v₁ : K) * c₁ * c₁ * c₂ - (243 : K) * c₁ * c₁ * c₂ * s - (144 : K) * c₁ * c₁ * c₂ - (72 : K) * c₁ * c₁ * s)) / ((8 : K) * c₂ * c₂))]⟩,
       ⟨2, 3, [((((4 : K) * c₁ * s * s)) / (c₂)), (((-(81 : K) * (v₁ : K) * c₁ * c₁ * c₂ * s * s - (24 : K) * (v₁ : K) * c₁ * c₁ * c₂ * s - (81 : K) * c₁ * c₁ * c₂ * s * s + (24 : K) * c₁ * c₁ * c₂ * s + (48 : K) * c₁ * c₁ * s * s)) / ((2 : K) * c₂ * c₂))]⟩,
       ⟨1, 2, [(((-(3 : K) * c₁ * s)) / (c₂))]⟩,
       ⟨2, 4, [(((-(108 : K) * c₁ * s * s * s)) / (c₂)), ((((648 : K) * (v₁ : K) * c₁ * c₁ * c₂ * s * s + (2187 : K) * c₁ * c₁ * c₂ * s * s * s - (1296 : K) * c₁ * c₁ * c₂ * s * s - (1944 : K) * c₁ * c₁ * s * s * s)) / ((2 : K) * c₂ * c₂))]⟩,
       ⟨1, 4, [(((-(108 : K) * c₁ * c₁ * s * s * s)) / (c₂ * c₂))]⟩,
       ⟨1, 5, [(((-(5832 : K) * (v₁ : K) * c₁ * c₁ * s * s * s * s - (5832 : K) * c₁ * c₁ * s * s * s * s)) / (c₂))]⟩,
       ⟨1, 5, [(((-(144 : K) * c₁ * s * s * s * s)) / (c₂))]⟩,
       ⟨1, 4, [(((-(108 : K) * c₁ * s * s * s)) / (c₂))]⟩,
       ⟨1, 4, [(((-(108 : K) * c₁ * s * s * s)) / (c₂))]⟩,
       ⟨1, 1, [(-(54 : K) * (v₁ : K) * c₂ * s - (54 : K) * c₂ * s)]⟩,
       ⟨1, 1, [(((-(4 : K) * c₂ * s)) / ((3 : K) * c₁))]⟩,
       ⟨1, 0, [(((-c₂)) / (c₁))]⟩,
       ⟨1, -1, [(((-(1 : K))) / ((54 : K) * c₂ * s * ((v₁ : K) + (1 : K))))]⟩,
       ⟨1, -1, [(((-(3 : K) * c₁)) / ((4 : K) * c₂ * s))]⟩,
       ⟨1, 0, [(((-c₁)) / (c₂))]⟩,
       ⟨⟨1, -1, [(((-(2 : K))) / ((9 : K) * c₂ * s * ((v₁ : K) + (1 : K))))]⟩, ⟨1, 0, [(((-(9 : K) * c₁ * c₁)) / ((2 : K) * c₂ * s))]⟩, ⟨1, -1, [(((-(4 : K))) / ((81 : K) * c₁ * c₂ * ((v₁ : K) + (1 : K))))]⟩, ⟨1, 0, [(((-c₁)) / (c₂))]⟩⟩,
       ⟨⟨1, 1, [(-(54 : K) * (v₁ : K) * c₂ * s - (54 : K) * c₂ * s)]⟩, ⟨1, 0, [((2 : K) * (v₁ : K) * c₁ * c₂ + (2 : K) * c₁ * c₂)]⟩, ⟨1, 1, [((((27 : K) * s)) / (c₂))]⟩, ⟨1, 0, [(((-c₁)) / (c₂))]⟩⟩,
       ⟨⟨1, 1, [(((-(4 : K) * c₂ * s)) / ((3 : K) * c₁))]⟩, ⟨1, 2, [(-(3 : K) * c₂ * s)]⟩, ⟨1, 1, [((((4 : K) * s)) / ((3 : K) * c₁))]⟩, ⟨1, 2, [((3 : K) * s)]⟩⟩⟩ := by
  dsimp (config := { zeta := true, beta := true, iota := true, proj := true }) only [B1StepStgCond]
  try generalize h__d4 : (-((46 : K) * c₁) + ((27 : K) * (c₂ * c₂) * s * (v₁ : K)) + ((27 : K) * (c₂ * c₂) * s) - ((8 : K) * (c₂ * c₂) * (v₁ : K)) - ((8 : K) * (c₂ * c₂))) = d__4 at *
  try generalize h__d5 : (-((6 : K) * c₁) + ((27 : K) * (c₂ * c₂) * s * (v₁ : K)) + ((27 : K) * (c₂ * c₂) * s) - ((8 : K) * (c₂ * c₂) * (v₁ : K)) - ((8 : K) * (c₂ * c₂))) = d__5 at *
  try generalize h__d3 : (-((2 : K) * c₁) + ((27 : K) * (c₂ * c₂) * s * (v₁ : K)) + ((27 : K) * (c₂ * c₂) * s)) = d__3 at *
  try generalize h__d1 : (c₁ + ((2 : K) * (c₂ * c₂) * (v₁ : K)) + ((2 : K) * (c₂ * c₂))) = d__1 at *
  try generalize h__d6 : ((c₂ * (v₁ : K)) + c₂ - ((2 : K) * s)) = d__6 at *
  try generalize h__d2 : ((v₁ : K) + (1 : K)) = d__2 at *
  refine ⟨⟨by omega, by omega, by omega, by omega, by omega, by omega,
      by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
      by omega, by omega, by omega, by omega⟩,
     ⟨by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero ((by norm_num : (8 : K) ≠ 0)) hs) (mul_ne_zero ((by norm_num : (3 : K) ≠ 0)) hc1))⟩, by b1_jp,
      (by b1_om), by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero ((by norm_num : (-4 : K) ≠ 0)) hs) (mul_ne_zero ((by norm_num : (3 : K) ≠ 0)) hc2))⟩, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (16 : K) ≠ 0)) hc1) hs) ((by norm_num : (9 : K) ≠ 0)))⟩, by b1_jp,
      (by b1_om), by b1_jp⟩,
     ⟨⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-48 : K) ≠ 0)) hc1) hs) hs) (hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-48 : K) ≠ 0)) hc1) hs) hs) (hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-48 : K) ≠ 0)) hc1) hs) hs) (hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal mul_ne_zero ((by norm_num : (16 : K) ≠ 0)) hs, by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal mul_ne_zero ((by norm_num : (16 : K) ≠ 0)) hs, by b1_om, by b1_om, by b1_eq⟩,
      by b1_jp,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-3 : K) ≠ 0)) hc1) hs) (hc2)), by b1_om, by b1_om, by b1_eq⟩⟩,
     ⟨by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev⟩,
     ⟨by b1_jp, (by b1_om), by b1_jp, by b1_jp,
      by b1_jp, (by b1_om), by b1_jp,
      by b1_jp, by b1_jp, (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_zto, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-5832 : K) ≠ 0)) hv_nz1) hc1) hc1) hs) hs) hs) hs) (hc2))⟩, by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp⟩,
     ⟨⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (108 : K) ≠ 0)) hc1) hc1) hs) hs) hs) (mul_ne_zero (hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (108 : K) ≠ 0)) hc1) hc1) hs) hs) hs) (mul_ne_zero (hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (108 : K) ≠ 0)) hc1) hc1) hs) hs) hs) (mul_ne_zero (hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-54 : K) ≠ 0)) hc2) hs) hv_nz1, by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-4 : K) ≠ 0)) hc2) hs) (mul_ne_zero ((by norm_num : (3 : K) ≠ 0)) hc1)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero ((by norm_num : (-1 : K) ≠ 0)) hc2) (hc1)), by b1_om, by b1_om, by b1_eq⟩,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp⟩⟩

set_option linter.unusedVariables false in
set_option maxHeartbeats 2400000 in
private theorem c2a_neg_eq_ne_R2_cond {K : Type u} [Field K] [CharZero K]
    (v₁ v₂ v₃ : ℤ) {c₁ c₂ s : K}
    (hc1 : c₁ ≠ 0) (hc2 : c₂ ≠ 0) (hs : s ≠ 0)
    (hv1 : 0 ≤ v₁)
    (hv2 : v₂ = v₁)
    (hv3 : v₃ = -v₁ - 1)
    (hc_nz : (c₁ + ((2 : K) * (c₂ * c₂) * (v₁ : K)) + ((2 : K) * (c₂ * c₂))) ≠ 0)
    (hv_nz1 : ((v₁ : K) + (1 : K)) ≠ 0)
    (hs_nz1 : (-((2 : K) * c₁) + ((27 : K) * (c₂ * c₂) * s * (v₁ : K)) + ((27 : K) * (c₂ * c₂) * s)) ≠ 0)
    (hs_nz2 : (-((46 : K) * c₁) + ((27 : K) * (c₂ * c₂) * s * (v₁ : K)) + ((27 : K) * (c₂ * c₂) * s) - ((8 : K) * (c₂ * c₂) * (v₁ : K)) - ((8 : K) * (c₂ * c₂))) ≠ 0)
    (hs_nz3 : (-((6 : K) * c₁) + ((27 : K) * (c₂ * c₂) * s * (v₁ : K)) + ((27 : K) * (c₂ * c₂) * s) - ((8 : K) * (c₂ * c₂) * (v₁ : K)) - ((8 : K) * (c₂ * c₂))) ≠ 0)
    (hs_nz4 : ((c₂ * (v₁ : K)) + c₂ - ((2 : K) * s)) ≠ 0) :
    B1StepStgCond ⟨.XE (.TL), .XR, .XE (.TL), .XL, .XL, .XE (.TR), .XL, .XR, .XR, .XR, .XE (.TR), .XL, .XL, .XE (.TE 0), .XL, .XE (.TR)⟩ (v₁) (v₁) (-v₁ - 1) (c₁) c₂
      ⟨(-v₃), 0, (-v₁), (-v₁ + v₃ - 1)⟩ ⟨(-2 * v₁ + 2 * v₂), (v₁ + v₂ - v₃ + 2), (-2 * v₁ + v₃ - 1), (v₁ - v₂)⟩ ⟨(-v₁ + v₂ - v₃), (v₂ - v₃ + 1), (-v₁), 0⟩
      ⟨⟨2, 0, [(-(2 : K))]⟩, ⟨2, 1, [(-(2 : K) * c₁)]⟩, ⟨4, 0, [(((1 : K)) / (c₂))]⟩, ⟨4, 1, [((c₁) / (c₂))]⟩⟩
      ⟨⟨1, 1, [(-(54 : K) * (v₁ : K) * c₂ * s - (54 : K) * c₂ * s)]⟩, ⟨1, 0, [((2 : K) * (v₁ : K) * c₁ * c₂ + (2 : K) * c₁ * c₂)]⟩, ⟨1, 1, [((((27 : K) * s)) / (c₂))]⟩, ⟨1, 0, [(((-c₁)) / (c₂))]⟩⟩
      ⟨⟨1, 0, [(-(3 : K))]⟩, ⟨1, 0, [(((-(3 : K) * c₁)) / ((2 : K)))]⟩, ⟨1, 1, [(((-(6 : K) * c₁)) / (c₂ * c₂))]⟩, ⟨1, 1, [(((-(3 : K) * c₁ * c₁)) / (c₂ * c₂))]⟩⟩
      ⟨(-v₃), (v₁ + 1), (-v₂ - v₃), (v₁ - v₂)⟩ ⟨(-2 * v₁ + 2 * v₂), (v₁ + v₂ + 2), (-2 * v₁ - 1), (v₁ - v₂)⟩ ⟨(-3 * v₁ + 2 * v₂ - 1), (v₂ - v₃ + 1), (-3 * v₁ + v₂ + v₃ - 1), 0⟩
      ⟨⟨1, 1, [(((-(2 : K) * c₁)) / (c₂))]⟩,
       ⟨1, 1, [((54 : K) * (v₁ : K) * c₁ * s + (54 : K) * c₁ * s)]⟩,
       ⟨1, 1, [((((9 : K) * c₁ * c₁)) / (c₂ * c₂))]⟩,
       ⟨1, 1, [((108 : K) * (v₁ : K) * c₂ * s + (108 : K) * c₂ * s)]⟩,
       ⟨1, 0, [(((-(3 : K))) / (c₂))]⟩,
       ⟨1, 2, [((((162 : K) * c₁ * c₁ * s)) / (c₂ * c₂ * c₂))]⟩,
       ⟨1, 2, [(((-(6 : K) * c₁ * c₁)) / (c₂ * c₂ * c₂))]⟩,
       ⟨1, 1, [((((3 : K) * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂))]⟩,
       ⟨1, 2, [(-(324 : K) * (v₁ : K) * c₁ * s - (324 : K) * c₁ * s)]⟩,
       ⟨1, 2, [(((-(9 : K) * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 3, [((((324 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * s + (324 : K) * c₁ * c₁ * c₁ * c₁ * s)) / (c₂ * c₂))]⟩,
       ⟨1, 1, [((162 : K) * (v₁ : K) * c₁ * c₁ * s + (162 : K) * c₁ * c₁ * s)]⟩,
       ⟨1, 1, [((6 : K) * (v₁ : K) * c₁ * c₁ + (6 : K) * c₁ * c₁)]⟩,
       ⟨1, 3, [(((-(972 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * s - (972 : K) * c₁ * c₁ * c₁ * c₁ * s)) / (c₂ * c₂ * c₂))]⟩,
       ⟨1, 2, [((108 : K) * (v₁ : K) * c₁ * c₂ * s + (108 : K) * c₁ * c₂ * s)]⟩,
       ⟨1, 1, [(((-(3 : K) * c₁)) / (c₂))]⟩,
       ⟨1, -2, [(((c₂ * c₂ * c₂)) / ((162 : K) * s * c₁ * c₁))]⟩,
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
       ⟨1, 1, [((108 : K) * (v₁ : K) * c₂ * s + (108 : K) * c₂ * s)]⟩,
       ⟨1, 2, [((324 : K) * (v₁ : K) * c₁ * s + (324 : K) * c₁ * s)]⟩,
       ⟨1, 2, [((((162 : K) * c₁ * c₁ * c₁ * s)) / (c₂ * c₂ * c₂))]⟩,
       ⟨1, 2, [((((162 : K) * c₁ * c₁ * s)) / (c₂ * c₂))]⟩,
       ⟨1, 1, [((((3 : K) * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂))]⟩,
       ⟨1, 3, [(((-(18 : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 2, [(((-(6 : K) * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂))]⟩,
       ⟨1, 4, [(((-(972 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s)) / (c₂ * c₂ * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 4, [(((-(1458 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s)) / (c₂ * c₂ * c₂ * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 5, [(((-(157464 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (157464 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s)) / (c₂ * c₂ * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 5, [((((5832 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ * c₂ * s + (2916 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s + (5832 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ * c₂ * s)) / (c₂ * c₂ * c₂ * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 4, [(((-(1458 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s)) / (c₂ * c₂ * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 3, [((((972 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * s + (972 : K) * c₁ * c₁ * c₁ * c₁ * s)) / (c₂ * c₂ * c₂))]⟩,
       ⟨1, 1, [(-(108 : K) * (v₁ : K) * c₂ * s - (108 : K) * c₂ * s)]⟩,
       ⟨1, 1, [((((4 : K) * (v₁ : K) * c₂ * c₂ + (2 : K) * c₁ + (4 : K) * c₂ * c₂)) / (c₁))]⟩,
       ⟨1, -1, [((((2 : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ + (2 : K) * c₂ * c₂ * c₂ * c₂)) / ((3 : K) * c₁ * c₁ * c₁))]⟩,
       ⟨1, -1, [(((-(1 : K))) / ((108 : K) * c₂ * s * ((v₁ : K) + (1 : K))))]⟩,
       ⟨1, -1, [((c₁) / ((2 : K) * (c₁ + ((2 : K) * (c₂ * c₂) * (v₁ : K)) + ((2 : K) * (c₂ * c₂)))))]⟩,
       ⟨1, 1, [((((3 : K) * c₁ * c₁ * c₁)) / ((2 : K) * ((v₁ : K) + (1 : K)) * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨⟨1, 0, [(-(1 : K))]⟩, ⟨1, 1, [((((54 : K) * (v₁ : K) * c₁ * c₁ * c₂ * s + (54 : K) * c₁ * c₁ * c₂ * s)) / ((c₁ + ((2 : K) * (c₂ * c₂) * (v₁ : K)) + ((2 : K) * (c₂ * c₂)))))]⟩, ⟨1, -1, [(((1 : K)) / ((36 : K) * s * ((v₁ : K) + (1 : K)) * c₂ * c₂))]⟩, ⟨1, 0, [(((-(3 : K) * c₁ * c₁)) / ((2 : K) * c₂ * (c₁ + ((2 : K) * (c₂ * c₂) * (v₁ : K)) + ((2 : K) * (c₂ * c₂)))))]⟩⟩,
       ⟨⟨1, 1, [(-(108 : K) * (v₁ : K) * c₂ * s - (108 : K) * c₂ * s)]⟩, ⟨1, 0, [(-c₁)]⟩, ⟨1, 2, [((((162 : K) * c₁ * c₁ * s)) / (c₂ * c₂ * c₂))]⟩, ⟨1, 1, [((((3 : K) * c₁ * c₁ * c₁)) / ((2 : K) * ((v₁ : K) + (1 : K)) * c₂ * c₂ * c₂ * c₂))]⟩⟩,
       ⟨⟨1, 1, [((((4 : K) * (v₁ : K) * c₂ * c₂ + (2 : K) * c₁ + (4 : K) * c₂ * c₂)) / (c₁))]⟩, ⟨1, 0, [(-(2 : K) * (v₁ : K) * c₂ * c₂ - c₁ - (2 : K) * c₂ * c₂)]⟩, ⟨1, 1, [(((-(4 : K) * (v₁ : K) * c₂ - (4 : K) * c₂)) / (c₁))]⟩, ⟨1, 0, [((2 : K) * (v₁ : K) * c₂ + (2 : K) * c₂)]⟩⟩⟩ := by
  dsimp (config := { zeta := true, beta := true, iota := true, proj := true }) only [B1StepStgCond]
  try generalize h__d4 : (-((46 : K) * c₁) + ((27 : K) * (c₂ * c₂) * s * (v₁ : K)) + ((27 : K) * (c₂ * c₂) * s) - ((8 : K) * (c₂ * c₂) * (v₁ : K)) - ((8 : K) * (c₂ * c₂))) = d__4 at *
  try generalize h__d5 : (-((6 : K) * c₁) + ((27 : K) * (c₂ * c₂) * s * (v₁ : K)) + ((27 : K) * (c₂ * c₂) * s) - ((8 : K) * (c₂ * c₂) * (v₁ : K)) - ((8 : K) * (c₂ * c₂))) = d__5 at *
  try generalize h__d3 : (-((2 : K) * c₁) + ((27 : K) * (c₂ * c₂) * s * (v₁ : K)) + ((27 : K) * (c₂ * c₂) * s)) = d__3 at *
  try generalize h__d1 : (c₁ + ((2 : K) * (c₂ * c₂) * (v₁ : K)) + ((2 : K) * (c₂ * c₂))) = d__1 at *
  try generalize h__d6 : ((c₂ * (v₁ : K)) + c₂ - ((2 : K) * s)) = d__6 at *
  try generalize h__d2 : ((v₁ : K) + (1 : K)) = d__2 at *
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
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (6 : K) ≠ 0)) hv_nz1) hc1) hc1⟩, by b1_jp,
      (by b1_om), by b1_jp⟩,
     ⟨⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-972 : K) ≠ 0)) hs) hv_nz1) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-972 : K) ≠ 0)) hs) hv_nz1) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-972 : K) ≠ 0)) hs) hv_nz1) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-324 : K) ≠ 0)) hc1) hs) hv_nz1, by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-324 : K) ≠ 0)) hc1) hs) hv_nz1, by b1_om, by b1_om, by b1_eq⟩,
      by b1_jp,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (3 : K) ≠ 0)) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩⟩,
     ⟨by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev⟩,
     ⟨by b1_jp, (by b1_om), by b1_jp, by b1_jp,
      by b1_jp, (by b1_om), by b1_jp,
      by b1_jp, by b1_jp, (by b1_om), by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-972 : K) ≠ 0)) hs) hc1) hc1) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2) hc2) hc2) hc2))⟩, by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_zto, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (2916 : K) ≠ 0)) hs) hc1) hc1) hc1) hc1) hc1) hc1) hc_nz) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2) hc2) hc2) hc2) hc2))⟩, by b1_jp,
      (by b1_om), by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (972 : K) ≠ 0)) hs) hv_nz1) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2))⟩, by b1_jp⟩,
     ⟨⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (1458 : K) ≠ 0)) hs) hc1) hc1) hc1) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2) hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (1458 : K) ≠ 0)) hs) hc1) hc1) hc1) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2) hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (1458 : K) ≠ 0)) hs) hc1) hc1) hc1) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2) hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-108 : K) ≠ 0)) hc2) hs) hv_nz1, by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero ((by norm_num : (2 : K) ≠ 0)) hc_nz) (hc1)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (2 : K) ≠ 0)) hv_nz1) hc2) hc2) hc2) hc2) (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (3 : K) ≠ 0)) hc1) hc1) hc1)), by b1_om, by b1_om, by b1_eq⟩,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp⟩⟩

set_option linter.unusedVariables false in
set_option maxHeartbeats 2400000 in
private theorem c2a_neg_eq_ne_R3_cond {K : Type u} [Field K] [CharZero K]
    (v₁ v₂ v₃ : ℤ) {c₁ c₂ s : K}
    (hc1 : c₁ ≠ 0) (hc2 : c₂ ≠ 0) (hs : s ≠ 0)
    (hv1 : 0 ≤ v₁)
    (hv2 : v₂ = v₁)
    (hv3 : v₃ = -v₁ - 1)
    (hc_nz : (c₁ + ((2 : K) * (c₂ * c₂) * (v₁ : K)) + ((2 : K) * (c₂ * c₂))) ≠ 0)
    (hv_nz1 : ((v₁ : K) + (1 : K)) ≠ 0)
    (hs_nz1 : (-((2 : K) * c₁) + ((27 : K) * (c₂ * c₂) * s * (v₁ : K)) + ((27 : K) * (c₂ * c₂) * s)) ≠ 0)
    (hs_nz2 : (-((46 : K) * c₁) + ((27 : K) * (c₂ * c₂) * s * (v₁ : K)) + ((27 : K) * (c₂ * c₂) * s) - ((8 : K) * (c₂ * c₂) * (v₁ : K)) - ((8 : K) * (c₂ * c₂))) ≠ 0)
    (hs_nz3 : (-((6 : K) * c₁) + ((27 : K) * (c₂ * c₂) * s * (v₁ : K)) + ((27 : K) * (c₂ * c₂) * s) - ((8 : K) * (c₂ * c₂) * (v₁ : K)) - ((8 : K) * (c₂ * c₂))) ≠ 0)
    (hs_nz4 : ((c₂ * (v₁ : K)) + c₂ - ((2 : K) * s)) ≠ 0) :
    B1StepStgCond ⟨.XE (.TL), .XR, .XE (.TL), .XL, .XL, .XE (.TR), .XL, .XE (.TE 0), .XE (.TE 0), .XL, .XE (.TE 0), .XL, .XE (.TE 0), .XL, .XL, .XL⟩ (v₁) (v₁) (-v₁ - 1) (c₁) c₂
      ⟨(-v₃), (v₁ + 1), (-v₂ - v₃), (v₁ - v₂)⟩ ⟨(2 * v₁ - 2 * v₂ - 2 * v₃), (3 * v₁ - 2 * v₂ - 2 * v₃ + 1), (-v₂), (v₁ - v₂)⟩ ⟨(v₁ - v₂ - v₃), (v₁ - v₂ - v₃), (-v₂), (-v₂ - 1)⟩
      ⟨⟨1, 0, [(-(1 : K))]⟩, ⟨1, 1, [((((54 : K) * (v₁ : K) * c₁ * c₁ * c₂ * s + (54 : K) * c₁ * c₁ * c₂ * s)) / ((c₁ + ((2 : K) * (c₂ * c₂) * (v₁ : K)) + ((2 : K) * (c₂ * c₂)))))]⟩, ⟨1, -1, [(((1 : K)) / ((36 : K) * s * ((v₁ : K) + (1 : K)) * c₂ * c₂))]⟩, ⟨1, 0, [(((-(3 : K) * c₁ * c₁)) / ((2 : K) * c₂ * (c₁ + ((2 : K) * (c₂ * c₂) * (v₁ : K)) + ((2 : K) * (c₂ * c₂)))))]⟩⟩
      ⟨⟨1, -1, [(((-(2 : K))) / ((9 : K) * c₂ * s * ((v₁ : K) + (1 : K))))]⟩, ⟨1, 0, [(((-(9 : K) * c₁ * c₁)) / ((2 : K) * c₂ * s))]⟩, ⟨1, -1, [(((-(4 : K))) / ((81 : K) * c₁ * c₂ * ((v₁ : K) + (1 : K))))]⟩, ⟨1, 0, [(((-c₁)) / (c₂))]⟩⟩
      ⟨⟨1, 0, [(((-(4 : K))) / ((3 : K)))]⟩, ⟨1, 1, [((((6 : K) * c₁ * c₁)) / (c₂ * s))]⟩, ⟨1, 0, [(((1 : K)) / ((3 : K) * c₂))]⟩, ⟨1, 1, [(((-(3 : K) * c₁ * c₁)) / ((2 : K) * s * c₂ * c₂))]⟩⟩
      ⟨(v₁ - v₂ - v₃), (3 * v₁ - 3 * v₂ - 2 * v₃), (-v₂), (2 * v₁ - 3 * v₂ - v₃ - 1)⟩ ⟨(v₁ - v₂ - 2 * v₃), (2 * v₁ - v₂ - 2 * v₃ + 1), (-2 * v₂ - v₃ - 1), (v₁ - 2 * v₂ - v₃ - 1)⟩ ⟨(v₂ + 1), (v₂ + 1), (v₃ + 1), v₃⟩
      ⟨⟨1, 0, [((((3 : K) * c₁ * c₁)) / ((2 : K) * c₂ * (c₁ + ((2 : K) * (c₂ * c₂) * (v₁ : K)) + ((2 : K) * (c₂ * c₂)))))]⟩,
       ⟨1, -1, [((((2 : K) * c₁)) / ((9 : K) * s * ((v₁ : K) + (1 : K)) * c₂ * c₂))]⟩,
       ⟨1, 1, [((((2 : K) * c₁ * c₁)) / (s * c₂ * c₂))]⟩,
       ⟨1, -1, [(((2 : K)) / ((9 : K) * c₂ * s * ((v₁ : K) + (1 : K))))]⟩,
       ⟨1, -1, [(((-(1 : K))) / ((27 : K) * s * ((v₁ : K) + (1 : K)) * c₂ * c₂))]⟩,
       ⟨1, 0, [(((-(2 : K) * c₁)) / ((27 : K) * s * ((v₁ : K) + (1 : K)) * c₂ * c₂ * c₂))]⟩,
       ⟨1, 0, [(((-c₁ * c₁)) / ((2 : K) * c₂ * c₂ * (c₁ + ((2 : K) * (c₂ * c₂) * (v₁ : K)) + ((2 : K) * (c₂ * c₂)))))]⟩,
       ⟨1, 1, [((((3 : K) * c₁ * c₁ * c₁)) / ((2 : K) * s * c₂ * c₂ * c₂))]⟩,
       ⟨1, -1, [((((4 : K) * c₁ * c₁)) / ((9 : K) * s * c₂ * c₂ * ((v₁ : K) + (1 : K)) * (c₁ + ((2 : K) * (c₂ * c₂) * (v₁ : K)) + ((2 : K) * (c₂ * c₂)))))]⟩,
       ⟨1, 1, [((((3 : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / (s * c₂ * c₂ * c₂ * c₂ * (c₁ + ((2 : K) * (c₂ * c₂) * (v₁ : K)) + ((2 : K) * (c₂ * c₂)))))]⟩,
       ⟨1, 1, [(((-(18 : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / (s * c₂ * c₂ * c₂ * (c₁ + ((2 : K) * (c₂ * c₂) * (v₁ : K)) + ((2 : K) * (c₂ * c₂)))))]⟩,
       ⟨1, 0, [(((-(4 : K) * c₁ * c₁ * c₁)) / ((3 : K) * ((v₁ : K) + (1 : K)) * s * s * c₂ * c₂ * c₂))]⟩,
       ⟨1, 0, [((((9 : K) * c₁ * c₁ * c₁ * c₁)) / (s * c₂ * c₂ * (c₁ + ((2 : K) * (c₂ * c₂) * (v₁ : K)) + ((2 : K) * (c₂ * c₂)))))]⟩,
       ⟨1, 0, [((((2 : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / ((3 : K) * s * s * c₂ * c₂ * c₂ * c₂ * c₂ * ((v₁ : K) + (1 : K)) * (c₁ + ((2 : K) * (c₂ * c₂) * (v₁ : K)) + ((2 : K) * (c₂ * c₂)))))]⟩,
       ⟨1, 0, [(((-(12 : K) * c₁ * c₁)) / ((c₁ + ((2 : K) * (c₂ * c₂) * (v₁ : K)) + ((2 : K) * (c₂ * c₂)))))]⟩,
       ⟨1, 0, [((((2 : K) * c₁ * c₁)) / (c₂ * (c₁ + ((2 : K) * (c₂ * c₂) * (v₁ : K)) + ((2 : K) * (c₂ * c₂)))))]⟩,
       ⟨1, 0, [(((-(27 : K) * (v₁ : K) * c₂ * c₂ * c₂ * s - (27 : K) * c₂ * c₂ * c₂ * s)) / ((2 : K) * c₁))]⟩,
       ⟨1, 1, [(((-(6 : K) * (v₁ : K) * c₁ * c₂ * c₂ - (3 : K) * c₁ * c₁ - (6 : K) * c₁ * c₂ * c₂)) / (c₂ * s))]⟩,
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
       ⟨1, -1, [(((-c₁)) / ((27 : K) * s * ((v₁ : K) + (1 : K)) * c₂ * c₂))]⟩,
       ⟨1, -1, [(((5 : K)) / ((27 : K) * c₂ * s * ((v₁ : K) + (1 : K))))]⟩,
       ⟨1, -1, [(((-(10 : K) * c₁ * c₁)) / ((27 : K) * s * c₂ * c₂ * ((v₁ : K) + (1 : K)) * (c₁ + ((2 : K) * (c₂ * c₂) * (v₁ : K)) + ((2 : K) * (c₂ * c₂)))))]⟩,
       ⟨1, 0, [(((-(2 : K) * c₁ * c₁)) / ((27 : K) * s * ((v₁ : K) + (1 : K)) * c₂ * c₂ * c₂))]⟩,
       ⟨1, 0, [((((27 : K) * (v₁ : K) * c₂ * c₂ * s - (2 : K) * c₁ + (27 : K) * c₂ * c₂ * s)) / ((27 : K) * s * ((v₁ : K) + (1 : K)) * c₂ * c₂))]⟩,
       ⟨1, 1, [((((3 : K) * c₁ * c₁ * c₁)) / ((2 : K) * s * c₂ * c₂ * c₂))]⟩,
       ⟨1, 1, [(((-(3 : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / ((4 : K) * s * c₂ * c₂ * c₂ * c₂ * (c₁ + ((2 : K) * (c₂ * c₂) * (v₁ : K)) + ((2 : K) * (c₂ * c₂)))))]⟩,
       ⟨1, 1, [((((3 : K) * c₁ * c₁ * c₁)) / ((2 : K) * s * c₂ * c₂ * c₂))]⟩,
       ⟨1, 1, [((((27 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ * c₂ * s - (8 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ * c₂ - (6 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (27 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ * c₂ * s - (8 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ * c₂)) / ((36 : K) * s * s * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ * ((v₁ : K) + (1 : K)) * (c₁ + ((2 : K) * (c₂ * c₂) * (v₁ : K)) + ((2 : K) * (c₂ * c₂)))))]⟩,
       ⟨1, 1, [(((-(2 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / ((9 : K) * s * s * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ * ((v₁ : K) + (1 : K)) * (c₁ + ((2 : K) * (c₂ * c₂) * (v₁ : K)) + ((2 : K) * (c₂ * c₂)))))]⟩,
       ⟨1, 0, [((((27 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ * c₂ * s - (8 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ * c₂ - (46 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (27 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ * c₂ * s - (8 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ * c₂)) / ((972 : K) * s * s * s * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ * (c₁ + ((2 : K) * (c₂ * c₂) * (v₁ : K)) + ((2 : K) * (c₂ * c₂))) * ((v₁ : K) + (1 : K)) * ((v₁ : K) + (1 : K))))]⟩,
       ⟨1, 1, [((((27 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ * c₂ * s - (8 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ * c₂ - (6 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (27 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ * c₂ * s - (8 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ * c₂)) / ((18 : K) * s * s * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ * ((v₁ : K) + (1 : K)) * (c₁ + ((2 : K) * (c₂ * c₂) * (v₁ : K)) + ((2 : K) * (c₂ * c₂))) * (c₁ + ((2 : K) * (c₂ * c₂) * (v₁ : K)) + ((2 : K) * (c₂ * c₂)))))]⟩,
       ⟨1, 1, [((((27 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ * c₂ * s - (2 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (27 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ * c₂ * s)) / ((9 : K) * s * s * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ * ((v₁ : K) + (1 : K)) * (c₁ + ((2 : K) * (c₂ * c₂) * (v₁ : K)) + ((2 : K) * (c₂ * c₂)))))]⟩,
       ⟨1, 1, [((((27 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ * c₂ * s - (2 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (27 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ * c₂ * s)) / ((9 : K) * s * s * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ * ((v₁ : K) + (1 : K)) * (c₁ + ((2 : K) * (c₂ * c₂) * (v₁ : K)) + ((2 : K) * (c₂ * c₂)))))]⟩,
       ⟨1, -1, [((((27 : K) * (v₁ : K) * c₂ * c₂ * s - (8 : K) * (v₁ : K) * c₂ * c₂ - (46 : K) * c₁ + (27 : K) * c₂ * c₂ * s - (8 : K) * c₂ * c₂)) / ((216 : K) * c₁ * c₂ * s * ((v₁ : K) + (1 : K))))]⟩,
       ⟨1, 0, [((((27 : K) * (v₁ : K) * c₂ * c₂ * s - (8 : K) * (v₁ : K) * c₂ * c₂ - (6 : K) * c₁ + (27 : K) * c₂ * c₂ * s - (8 : K) * c₂ * c₂)) / ((4 : K) * (c₁ + ((2 : K) * (c₂ * c₂) * (v₁ : K)) + ((2 : K) * (c₂ * c₂)))))]⟩,
       ⟨1, 0, [((((27 : K) * (v₁ : K) * c₂ * c₂ * c₂ * s - (2 : K) * c₁ * c₂ + (27 : K) * c₂ * c₂ * c₂ * s)) / ((2 : K) * c₁ * c₁))]⟩,
       ⟨1, 1, [((((216 : K) * (v₁ : K) * c₁ * c₂ * s + (216 : K) * c₁ * c₂ * s)) / ((-((46 : K) * c₁) + ((27 : K) * (c₂ * c₂) * s * (v₁ : K)) + ((27 : K) * (c₂ * c₂) * s) - ((8 : K) * (c₂ * c₂) * (v₁ : K)) - ((8 : K) * (c₂ * c₂)))))]⟩,
       ⟨1, 0, [((((8 : K) * (v₁ : K) * c₂ * c₂ + (4 : K) * c₁ + (8 : K) * c₂ * c₂)) / ((-((6 : K) * c₁) + ((27 : K) * (c₂ * c₂) * s * (v₁ : K)) + ((27 : K) * (c₂ * c₂) * s) - ((8 : K) * (c₂ * c₂) * (v₁ : K)) - ((8 : K) * (c₂ * c₂)))))]⟩,
       ⟨1, 0, [((((2 : K) * c₁ * c₁)) / (c₂ * (-((2 : K) * c₁) + ((27 : K) * (c₂ * c₂) * s * (v₁ : K)) + ((27 : K) * (c₂ * c₂) * s))))]⟩,
       ⟨⟨1, 0, [((((48 : K) * c₁)) / ((-((46 : K) * c₁) + ((27 : K) * (c₂ * c₂) * s * (v₁ : K)) + ((27 : K) * (c₂ * c₂) * s) - ((8 : K) * (c₂ * c₂) * (v₁ : K)) - ((8 : K) * (c₂ * c₂)))))]⟩, ⟨1, 0, [(((-(48 : K) * c₁ * c₁)) / ((-((6 : K) * c₁) + ((27 : K) * (c₂ * c₂) * s * (v₁ : K)) + ((27 : K) * (c₂ * c₂) * s) - ((8 : K) * (c₂ * c₂) * (v₁ : K)) - ((8 : K) * (c₂ * c₂)))))]⟩, ⟨1, 0, [(((-(8 : K) * c₁)) / (c₂ * (-((46 : K) * c₁) + ((27 : K) * (c₂ * c₂) * s * (v₁ : K)) + ((27 : K) * (c₂ * c₂) * s) - ((8 : K) * (c₂ * c₂) * (v₁ : K)) - ((8 : K) * (c₂ * c₂)))))]⟩, ⟨1, 0, [((((8 : K) * c₁ * c₁)) / (c₂ * (-((6 : K) * c₁) + ((27 : K) * (c₂ * c₂) * s * (v₁ : K)) + ((27 : K) * (c₂ * c₂) * s) - ((8 : K) * (c₂ * c₂) * (v₁ : K)) - ((8 : K) * (c₂ * c₂)))))]⟩⟩,
       ⟨⟨1, -1, [((((27 : K) * (v₁ : K) * c₂ * c₂ * s - (8 : K) * (v₁ : K) * c₂ * c₂ - (46 : K) * c₁ + (27 : K) * c₂ * c₂ * s - (8 : K) * c₂ * c₂)) / ((216 : K) * c₁ * c₂ * s * ((v₁ : K) + (1 : K))))]⟩, ⟨1, -1, [(((-(27 : K) * (v₁ : K) * c₂ * c₂ * c₂ * s + (8 : K) * (v₁ : K) * c₂ * c₂ * c₂ + (46 : K) * c₁ * c₂ - (27 : K) * c₂ * c₂ * c₂ * s + (8 : K) * c₂ * c₂ * c₂)) / ((8 : K) * (-((2 : K) * c₁) + ((27 : K) * (c₂ * c₂) * s * (v₁ : K)) + ((27 : K) * (c₂ * c₂) * s))))]⟩, ⟨1, 0, [(((-(2 : K) * c₁)) / ((27 : K) * s * ((v₁ : K) + (1 : K)) * c₂ * c₂ * c₂))]⟩, ⟨1, 0, [((((2 : K) * c₁ * c₁)) / (c₂ * (-((2 : K) * c₁) + ((27 : K) * (c₂ * c₂) * s * (v₁ : K)) + ((27 : K) * (c₂ * c₂) * s))))]⟩⟩,
       ⟨⟨1, 0, [((((27 : K) * (v₁ : K) * c₂ * c₂ * s - (8 : K) * (v₁ : K) * c₂ * c₂ - (6 : K) * c₁ + (27 : K) * c₂ * c₂ * s - (8 : K) * c₂ * c₂)) / ((4 : K) * (c₁ + ((2 : K) * (c₂ * c₂) * (v₁ : K)) + ((2 : K) * (c₂ * c₂)))))]⟩, ⟨1, 1, [(((-(81 : K) * (v₁ : K) * c₁ * c₂ * c₂ * s + (24 : K) * (v₁ : K) * c₁ * c₂ * c₂ + (18 : K) * c₁ * c₁ - (81 : K) * c₁ * c₂ * c₂ * s + (24 : K) * c₁ * c₂ * c₂)) / ((4 : K) * c₂ * s))]⟩, ⟨1, 0, [(((-(27 : K) * (v₁ : K) * c₂ * c₂ * s + (2 : K) * c₁ - (27 : K) * c₂ * c₂ * s)) / ((4 : K) * c₂ * (c₁ + ((2 : K) * (c₂ * c₂) * (v₁ : K)) + ((2 : K) * (c₂ * c₂)))))]⟩, ⟨1, 1, [((((81 : K) * (v₁ : K) * c₁ * c₂ * c₂ * s - (6 : K) * c₁ * c₁ + (81 : K) * c₁ * c₂ * c₂ * s)) / ((4 : K) * s * c₂ * c₂))]⟩⟩⟩ := by
  dsimp (config := { zeta := true, beta := true, iota := true, proj := true }) only [B1StepStgCond]
  try generalize h__d4 : (-((46 : K) * c₁) + ((27 : K) * (c₂ * c₂) * s * (v₁ : K)) + ((27 : K) * (c₂ * c₂) * s) - ((8 : K) * (c₂ * c₂) * (v₁ : K)) - ((8 : K) * (c₂ * c₂))) = d__4 at *
  try generalize h__d5 : (-((6 : K) * c₁) + ((27 : K) * (c₂ * c₂) * s * (v₁ : K)) + ((27 : K) * (c₂ * c₂) * s) - ((8 : K) * (c₂ * c₂) * (v₁ : K)) - ((8 : K) * (c₂ * c₂))) = d__5 at *
  try generalize h__d3 : (-((2 : K) * c₁) + ((27 : K) * (c₂ * c₂) * s * (v₁ : K)) + ((27 : K) * (c₂ * c₂) * s)) = d__3 at *
  try generalize h__d1 : (c₁ + ((2 : K) * (c₂ * c₂) * (v₁ : K)) + ((2 : K) * (c₂ * c₂))) = d__1 at *
  try generalize h__d6 : ((c₂ * (v₁ : K)) + c₂ - ((2 : K) * s)) = d__6 at *
  try generalize h__d2 : ((v₁ : K) + (1 : K)) = d__2 at *
  refine ⟨⟨by omega, by omega, by omega, by omega, by omega, by omega,
      by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
      by omega, by omega, by omega, by omega⟩,
     ⟨by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero ((by norm_num : (-1 : K) ≠ 0)) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (27 : K) ≠ 0)) hs) hv_nz1) hc2) hc2))⟩, by b1_jp,
      (by b1_om), by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-1 : K) ≠ 0)) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (2 : K) ≠ 0)) hc2) hc2) hc_nz))⟩, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (9 : K) ≠ 0)) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (hs) hc2) hc2) hc_nz))⟩, by b1_jp,
      (by b1_om), by b1_jp⟩,
     ⟨⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (2 : K) ≠ 0)) hc1) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (3 : K) ≠ 0)) hs) hs) hc2) hc2) hc2) hc2) hc2) hv_nz1) hc_nz)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (2 : K) ≠ 0)) hc1) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (3 : K) ≠ 0)) hs) hs) hc2) hc2) hc2) hc2) hc2) hv_nz1) hc_nz)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (2 : K) ≠ 0)) hc1) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (3 : K) ≠ 0)) hs) hs) hc2) hc2) hc2) hc2) hc2) hv_nz1) hc_nz)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (4 : K) ≠ 0)) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (9 : K) ≠ 0)) hs) hc2) hc2) hv_nz1) hc_nz)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (4 : K) ≠ 0)) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (9 : K) ≠ 0)) hs) hc2) hc2) hv_nz1) hc_nz)), by b1_om, by b1_om, by b1_eq⟩,
      by b1_jp,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (3 : K) ≠ 0)) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (2 : K) ≠ 0)) hs) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩⟩,
     ⟨by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev⟩,
     ⟨by b1_jp, ⟨by b1_om, by b1_om, by b1_om, by b1_zto, by b1_nz_goal (div_ne_zero ((by norm_num : (5 : K) ≠ 0)) (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (27 : K) ≠ 0)) hc2) hs) hv_nz1))⟩, by b1_jp, by b1_jp,
      by b1_jp, ⟨by b1_om, by b1_om, by b1_om, by b1_zto, by b1_nz_goal (div_ne_zero (hs_nz1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (27 : K) ≠ 0)) hs) hv_nz1) hc2) hc2))⟩, by b1_jp,
      by b1_jp, by b1_jp, (by b1_om), by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_zto, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hc1) hc1) hc1) hc1) hc1) hs_nz3) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (36 : K) ≠ 0)) hs) hs) hc2) hc2) hc2) hc2) hc2) hc2) hv_nz1) hc_nz))⟩, by b1_jp,
      (by b1_om), by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_zto, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hc1) hc1) hc1) hc1) hc1) hc1) hs_nz2) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (972 : K) ≠ 0)) hs) hs) hs) hc2) hc2) hc2) hc2) hc2) hc2) hc2) hc2) hc_nz) hv_nz1) hv_nz1))⟩, by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp⟩,
     ⟨⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (2 : K) ≠ 0)) hc1) hc1) hc1) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (9 : K) ≠ 0)) hs) hs) hc2) hc2) hc2) hc2) hc2) hc2) hc2) hv_nz1) hc_nz)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (2 : K) ≠ 0)) hc1) hc1) hc1) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (9 : K) ≠ 0)) hs) hs) hc2) hc2) hc2) hc2) hc2) hc2) hc2) hv_nz1) hc_nz)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (2 : K) ≠ 0)) hc1) hc1) hc1) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (9 : K) ≠ 0)) hs) hs) hc2) hc2) hc2) hc2) hc2) hc2) hc2) hv_nz1) hc_nz)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (hs_nz2) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (216 : K) ≠ 0)) hc1) hc2) hs) hv_nz1)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (hs_nz3) (mul_ne_zero ((by norm_num : (4 : K) ≠ 0)) hc_nz)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (hc2) hs_nz1) (mul_ne_zero (mul_ne_zero ((by norm_num : (2 : K) ≠ 0)) hc1) hc1)), by b1_om, by b1_om, by b1_eq⟩,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp⟩⟩

set_option maxHeartbeats 1600000 in
theorem classB1_c2a_neg_eq_ne_norm {K : Type u} [Field K] [CharZero K]
    {F₀ F₁ F₂ F₃ : RatFunc K} {v₁ v₂ v₃ : ℤ} {c₁ c₂ : K}
    (hc1 : c₁ ≠ 0) (hc2 : c₂ ≠ 0)
    (hF₀ : HasOrdVal F₀ 0 1) (hF₁ : HasOrdVal F₁ v₁ c₁)
    (hF₂ : HasOrdVal F₂ v₂ c₂) (hF₃ : HasOrdVal F₃ v₃ 1)
    (hv1 : 0 ≤ v₁) (hv2 : v₂ = v₁) (hv3 : v₃ = -v₁ - 1) (hc_nz : (c₁ + ((2 : K) * (c₂ * c₂) * (v₁ : K)) + ((2 : K) * (c₂ * c₂))) ≠ 0) :
    B1NormGoal F₀ F₁ F₂ F₃ := by
  rw [hv2] at hF₂
  rw [hv3] at hF₃
  have hv_nz1 : ((v₁ : K) + (1 : K)) ≠ 0 := by
    have heq : ((v₁ : K) + (1 : K)) = (((v₁ + (1 : ℤ)) : ℤ) : K) := by push_cast; ring
    rw [heq]; exact Int.cast_ne_zero.mpr (by omega)
  let sP0 : Polynomial K := polyOfList [(-(2 : K) * c₁), (((27 : K) * (c₂ * c₂) * (v₁ : K)) + ((27 : K) * (c₂ * c₂)))]
  let sP1 : Polynomial K := polyOfList [(-((46 : K) * c₁) - ((8 : K) * (c₂ * c₂) * (v₁ : K)) - ((8 : K) * (c₂ * c₂))), (((27 : K) * (c₂ * c₂) * (v₁ : K)) + ((27 : K) * (c₂ * c₂)))]
  let sP2 : Polynomial K := polyOfList [(-((6 : K) * c₁) - ((8 : K) * (c₂ * c₂) * (v₁ : K)) - ((8 : K) * (c₂ * c₂))), (((27 : K) * (c₂ * c₂) * (v₁ : K)) + ((27 : K) * (c₂ * c₂)))]
  let sP3 : Polynomial K := polyOfList [((c₂ * (v₁ : K)) + c₂), (-2 : K)]
  obtain ⟨s, hs, hs_all⟩ := exists_ne_zero_eval_ne_zero [sP0, sP1, sP2, sP3] (by
    intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl
    · exact poly_ne_zero_of_coeff 0 (by rw [polyOfList_coeff]; dsimp [listCoeff, List.getD]; exact (by have h_fac : (-(2 : K) * c₁) = (-2 : K) * c₁ := (by ring); rw [h_fac]; exact mul_ne_zero ((by norm_num : (-2 : K) ≠ 0)) hc1 : (-(2 : K) * c₁) ≠ 0))
    · exact poly_ne_zero_of_coeff 1 (by rw [polyOfList_coeff]; dsimp [listCoeff, List.getD]; exact (by have h_fac : (((27 : K) * (c₂ * c₂) * (v₁ : K)) + ((27 : K) * (c₂ * c₂))) = (27 : K) * ((v₁ : K) + (1 : K)) * c₂ * c₂ := (by ring); rw [h_fac]; exact mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (27 : K) ≠ 0)) hv_nz1) hc2) hc2 : (((27 : K) * (c₂ * c₂) * (v₁ : K)) + ((27 : K) * (c₂ * c₂))) ≠ 0))
    · exact poly_ne_zero_of_coeff 1 (by rw [polyOfList_coeff]; dsimp [listCoeff, List.getD]; exact (by have h_fac : (((27 : K) * (c₂ * c₂) * (v₁ : K)) + ((27 : K) * (c₂ * c₂))) = (27 : K) * ((v₁ : K) + (1 : K)) * c₂ * c₂ := (by ring); rw [h_fac]; exact mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (27 : K) ≠ 0)) hv_nz1) hc2) hc2 : (((27 : K) * (c₂ * c₂) * (v₁ : K)) + ((27 : K) * (c₂ * c₂))) ≠ 0))
    · exact poly_ne_zero_of_coeff 1 (by rw [polyOfList_coeff]; dsimp [listCoeff, List.getD]; exact (by norm_num : (-2 : K) ≠ 0))
  )
  have hs_nz1 : (-((2 : K) * c₁) + ((27 : K) * (c₂ * c₂) * s * (v₁ : K)) + ((27 : K) * (c₂ * c₂) * s)) ≠ 0 := by
    have hev := hs_all sP0 (by simp)
    convert hev using 1; simp only [sP0, polyOfList, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_zero]; ring
  have hs_nz2 : (-((46 : K) * c₁) + ((27 : K) * (c₂ * c₂) * s * (v₁ : K)) + ((27 : K) * (c₂ * c₂) * s) - ((8 : K) * (c₂ * c₂) * (v₁ : K)) - ((8 : K) * (c₂ * c₂))) ≠ 0 := by
    have hev := hs_all sP1 (by simp)
    convert hev using 1; simp only [sP1, polyOfList, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_zero]; ring
  have hs_nz3 : (-((6 : K) * c₁) + ((27 : K) * (c₂ * c₂) * s * (v₁ : K)) + ((27 : K) * (c₂ * c₂) * s) - ((8 : K) * (c₂ * c₂) * (v₁ : K)) - ((8 : K) * (c₂ * c₂))) ≠ 0 := by
    have hev := hs_all sP2 (by simp)
    convert hev using 1; simp only [sP2, polyOfList, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_zero]; ring
  have hs_nz4 : ((c₂ * (v₁ : K)) + c₂ - ((2 : K) * s)) ≠ 0 := by
    have hev := hs_all sP3 (by simp)
    convert hev using 1; simp only [sP3, polyOfList, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_zero]; ring
  have hcM0 := c2a_neg_eq_ne_M0_cond v₁ v₂ v₃ hc1 hc2 hs hv1 hv2 hv3 hc_nz hv_nz1 hs_nz1 hs_nz2 hs_nz3 hs_nz4
  have hM0 := mkB1CurveBlockA_xtK hF₀ hF₁ hF₂ hF₃ 4 (by b1_om) (-v₁) (-v₁ + v₃ - 1) 1 (by b1_om) 0 1
    (C_k := (((1 : K)) / (c₂))) (D_k := ((c₁) / (c₂))) (div_ne_zero ((by norm_num : (1 : K) ≠ 0)) (hc2)) (div_ne_zero (hc1) (hc2)) (.XL) (.XE (.TE 0)) hcM0.1 hcM0.2.1
    (-v₃) 0 _ _ (by b1_om) (by b1_om) hcM0.2.2.1 hcM0.2.2.2
  have hcM1 := c2a_neg_eq_ne_M1_cond v₁ v₂ v₃ hc1 hc2 hs hv1 hv2 hv3 hc_nz hv_nz1 hs_nz1 hs_nz2 hs_nz3 hs_nz4
  have hM1 := mkB1CurveBlockA_xtK hF₀ hF₁ hF₂ hF₃ 4 (by b1_om) (-v₁) (-v₁ + v₃ - 1) 1 (by b1_om) 0 1
    (C_k := (((2 : K)) / (c₂))) (D_k := ((c₁) / (c₂))) (div_ne_zero ((by norm_num : (2 : K) ≠ 0)) (hc2)) (div_ne_zero (hc1) (hc2)) (.XL) (.XE (.TE 0)) hcM1.1 hcM1.2.1
    (-v₃) 0 _ _ (by b1_om) (by b1_om) hcM1.2.2.1 hcM1.2.2.2
  have hcM2 := c2a_neg_eq_ne_M2_cond v₁ v₂ v₃ hc1 hc2 hs hv1 hv2 hv3 hc_nz hv_nz1 hs_nz1 hs_nz2 hs_nz3 hs_nz4
  have hM2 := mkB1CurveBlockA_xtK hF₀ hF₁ hF₂ hF₃ 4 (by b1_om) (-v₁) (-v₁ + v₃ - 1) 1 (by b1_om) 0 1
    (C_k := (((1 : K)) / (c₂))) (D_k := ((((2 : K) * c₁)) / (c₂))) (div_ne_zero ((by norm_num : (1 : K) ≠ 0)) (hc2)) (div_ne_zero ((by have h_fac : ((2 : K) * c₁) = (2 : K) * c₁ := (by ring); rw [h_fac]; exact mul_ne_zero ((by norm_num : (2 : K) ≠ 0)) hc1 : ((2 : K) * c₁) ≠ 0)) (hc2)) (.XL) (.XE (.TE 0)) hcM2.1 hcM2.2.1
    (-v₃) 0 _ _ (by b1_om) (by b1_om) hcM2.2.2.1 hcM2.2.2.2
  have hcM3 := c2a_neg_eq_ne_M3_cond v₁ v₂ v₃ hc1 hc2 hs hv1 hv2 hv3 hc_nz hv_nz1 hs_nz1 hs_nz2 hs_nz3 hs_nz4
  have hM3 := mkB1CurveBlockA_xtK hF₀ hF₁ hF₂ hF₃ 4 (by b1_om) (-v₁) (-v₁ + v₃ - 1) 1 (by b1_om) 0 1
    (C_k := (((3 : K)) / (c₂))) (D_k := ((c₁) / (c₂))) (div_ne_zero ((by norm_num : (3 : K) ≠ 0)) (hc2)) (div_ne_zero (hc1) (hc2)) (.XL) (.XE (.TE 0)) hcM3.1 hcM3.2.1
    (-v₃) 0 _ _ (by b1_om) (by b1_om) hcM3.2.2.1 hcM3.2.2.2
  have hcM4 := c2a_neg_eq_ne_M4_cond v₁ v₂ v₃ hc1 hc2 hs hv1 hv2 hv3 hc_nz hv_nz1 hs_nz1 hs_nz2 hs_nz3 hs_nz4
  have hM4 := mkB1CurveBlockA_xtK hF₀ hF₁ hF₂ hF₃ 4 (by b1_om) (-v₁) (-v₁ + v₃ - 1) 1 (by b1_om) 0 1
    (C_k := (((1 : K)) / (c₂))) (D_k := ((((3 : K) * c₁ * s)) / (c₂))) (div_ne_zero ((by norm_num : (1 : K) ≠ 0)) (hc2)) (div_ne_zero ((by have h_fac : ((3 : K) * c₁ * s) = (3 : K) * c₁ * s := (by ring); rw [h_fac]; exact mul_ne_zero (mul_ne_zero ((by norm_num : (3 : K) ≠ 0)) hc1) hs : ((3 : K) * c₁ * s) ≠ 0)) (hc2)) (.XL) (.XE (.TE 0)) hcM4.1 hcM4.2.1
    (-v₃) 0 _ _ (by b1_om) (by b1_om) hcM4.2.2.1 hcM4.2.2.2
  have hcM5 := c2a_neg_eq_ne_M5_cond v₁ v₂ v₃ hc1 hc2 hs hv1 hv2 hv3 hc_nz hv_nz1 hs_nz1 hs_nz2 hs_nz3 hs_nz4
  have hM5 := mkB1CurveBlockA_xtK hF₀ hF₁ hF₂ hF₃ 4 (by b1_om) 1 v₃ 1 (by b1_om) 0 1
    (C_k := ((((2 : K) * s)) / (c₂))) (D_k := ((((3 : K) * c₁)) / (c₂))) (div_ne_zero ((by have h_fac : ((2 : K) * s) = (2 : K) * s := (by ring); rw [h_fac]; exact mul_ne_zero ((by norm_num : (2 : K) ≠ 0)) hs : ((2 : K) * s) ≠ 0)) (hc2)) (div_ne_zero ((by have h_fac : ((3 : K) * c₁) = (3 : K) * c₁ := (by ring); rw [h_fac]; exact mul_ne_zero ((by norm_num : (3 : K) ≠ 0)) hc1 : ((3 : K) * c₁) ≠ 0)) (hc2)) (.XL) (.XL) hcM5.1 hcM5.2.1
    (-v₃) 0 _ _ (by b1_om) (by b1_om) hcM5.2.2.1 hcM5.2.2.2
  have hL0 := b1_step_ord_xt_staged hF₀ hF₁ hF₂ hF₃ hM0.2.2 hM1.2.2 hM2.2.2 _ _ _ _ _ (c2a_neg_eq_ne_L0_cond v₁ v₂ v₃ hc1 hc2 hs hv1 hv2 hv3 hc_nz hv_nz1 hs_nz1 hs_nz2 hs_nz3 hs_nz4)
  have hL1 := b1_step_ord_xt_staged hF₀ hF₁ hF₂ hF₃ hL0.2.1 hM3.2.2 hM4.2.2 _ _ _ _ _ (c2a_neg_eq_ne_L1_cond v₁ v₂ v₃ hc1 hc2 hs hv1 hv2 hv3 hc_nz hv_nz1 hs_nz1 hs_nz2 hs_nz3 hs_nz4)
  have hL2 := b1_step_ord_xt_staged hF₀ hF₁ hF₂ hF₃ hL0.2.2.1 hL1.2.2.1 hM5.2.2 _ _ _ _ _ (c2a_neg_eq_ne_L2_cond v₁ v₂ v₃ hc1 hc2 hs hv1 hv2 hv3 hc_nz hv_nz1 hs_nz1 hs_nz2 hs_nz3 hs_nz4)
  have hL3 := b1_step_ord_xt_staged hF₀ hF₁ hF₂ hF₃ hL0.2.2.2 hL1.2.2.2 hL2.2.2.2 _ _ _ _ _ (c2a_neg_eq_ne_L3_cond v₁ v₂ v₃ hc1 hc2 hs hv1 hv2 hv3 hc_nz hv_nz1 hs_nz1 hs_nz2 hs_nz3 hs_nz4)
  have hR0 := b1_step_ord_xt_staged hF₀ hF₁ hF₂ hF₃ hM2.2.2 hM4.2.2 hM5.2.2 _ _ _ _ _ (c2a_neg_eq_ne_R0_cond v₁ v₂ v₃ hc1 hc2 hs hv1 hv2 hv3 hc_nz hv_nz1 hs_nz1 hs_nz2 hs_nz3 hs_nz4)
  have hR1 := b1_step_ord_xt_staged hF₀ hF₁ hF₂ hF₃ hM1.2.2 hM3.2.2 hR0.2.2.2 _ _ _ _ _ (c2a_neg_eq_ne_R1_cond v₁ v₂ v₃ hc1 hc2 hs hv1 hv2 hv3 hc_nz hv_nz1 hs_nz1 hs_nz2 hs_nz3 hs_nz4)
  have hR2 := b1_step_ord_xt_staged hF₀ hF₁ hF₂ hF₃ hM0.2.2 hR1.2.2.1 hR0.2.2.1 _ _ _ _ _ (c2a_neg_eq_ne_R2_cond v₁ v₂ v₃ hc1 hc2 hs hv1 hv2 hv3 hc_nz hv_nz1 hs_nz1 hs_nz2 hs_nz3 hs_nz4)
  have hR3 := b1_step_ord_xt_staged hF₀ hF₁ hF₂ hF₃ hR2.2.1 hR1.2.1 hR0.2.1 _ _ _ _ _ (c2a_neg_eq_ne_R3_cond v₁ v₂ v₃ hc1 hc2 hs hv1 hv2 hv3 hc_nz hv_nz1 hs_nz1 hs_nz2 hs_nz3 hs_nz4)
  refine finish_xt_chamber ⟨hM0.1, hM0.2.1⟩ ⟨hM1.1, hM1.2.1⟩ ⟨hM2.1, hM2.2.1⟩
    ⟨hM3.1, hM3.2.1⟩ ⟨hM4.1, hM4.2.1⟩ ⟨hM5.1, hM5.2.1⟩
    hL0.1 hL1.1 hL2.1 hL3.1 hR0.1 hR1.1 hR2.1 hR3.1 3 1 0 ?_
  simp only [leftPath, rightPath, step₁₂₃, step₁₂₄, step₁₃₄, step₂₃₄, onTriple, readTriple,
    Function.update_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Fin.isValue, Fin.reduceEq, ↓reduceIte]
  exact pgl2_of_jet_neK hL2.2.2.1 hR2.2.2.1 1 0 (.TR) (by b1_om) (by
    clear hM0 hM1 hM2 hM3 hM4 hM5 hL0 hL1 hL2 hL3 hR0 hR1 hR2 hR3 hcM0 hcM1 hcM2 hcM3 hcM4 hcM5
    try generalize h__d4 : (-((46 : K) * c₁) + ((27 : K) * (c₂ * c₂) * s * (v₁ : K)) + ((27 : K) * (c₂ * c₂) * s) - ((8 : K) * (c₂ * c₂) * (v₁ : K)) - ((8 : K) * (c₂ * c₂))) = d__4 at *
    try generalize h__d5 : (-((6 : K) * c₁) + ((27 : K) * (c₂ * c₂) * s * (v₁ : K)) + ((27 : K) * (c₂ * c₂) * s) - ((8 : K) * (c₂ * c₂) * (v₁ : K)) - ((8 : K) * (c₂ * c₂))) = d__5 at *
    try generalize h__d3 : (-((2 : K) * c₁) + ((27 : K) * (c₂ * c₂) * s * (v₁ : K)) + ((27 : K) * (c₂ * c₂) * s)) = d__3 at *
    try generalize h__d1 : (c₁ + ((2 : K) * (c₂ * c₂) * (v₁ : K)) + ((2 : K) * (c₂ * c₂))) = d__1 at *
    try generalize h__d6 : ((c₂ * (v₁ : K)) + c₂ - ((2 : K) * s)) = d__6 at *
    try generalize h__d2 : ((v₁ : K) + (1 : K)) = d__2 at *
    exact ⟨by b1_om, by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (17496 : K) ≠ 0)) hv_nz1) hc1) hc1) hs) hs) (mul_ne_zero (hc2) hc2))⟩)

set_option linter.unusedVariables false in
private theorem c2a_neg_eq_eq_M0_cond {K : Type u} [Field K] [CharZero K]
    (v₁ v₂ v₃ : ℤ) {c₁ c₂ s : K}
    (hc1 : c₁ ≠ 0) (hc2 : c₂ ≠ 0) (hs : s ≠ 0)
    (hv1 : 0 ≤ v₁)
    (hv2 : v₂ = v₁)
    (hv3 : v₃ = -v₁ - 1)
    (hc1_eq : c₁ = -(2 : K) * c₂ * c₂ * ((v₁ : K) + (1 : K)))
    (hv_nz1 : ((v₁ : K) + (1 : K)) ≠ 0)
    (hv_nz2 : (((248 : K) * (v₁ : K)) + (151 : K)) ≠ 0)
    (hs_nz1 : (((72 : K) * c₂ * s * (v₁ : K)) + ((248 : K) * c₂ * (v₁ : K)) + ((151 : K) * c₂) - ((8 : K) * s)) ≠ 0)
    (hs_nz2 : ((c₂ * (v₁ : K)) + c₂ - s) ≠ 0) :
    XTCondQ (.XL) (-v₁ + v₃ - 1) ((v₁) * 1 + (-v₁)) ⟨5, 1, [(-(2 : K) * (v₁ : K) * c₂ - (2 : K) * c₂)]⟩ ⟨5, 0, [(-(2 : K) * c₂ * c₂ * ((v₁ : K) + (1 : K))) * ((((1 : K)) / (c₂)))]⟩ ∧
    XTCondQ (.XE (.TE 0)) (match (.XL : XTMode) with | .XL => (-v₁ + v₃ - 1) | .XR => (v₁) * 1 + (-v₁) | .XE _ => (-v₁ + v₃ - 1)) ((v₁) * 1 + (-v₁) + (-v₁ + v₃ - 1))
      (xtAddJ (.XL) ⟨5, 1, [(-(2 : K) * (v₁ : K) * c₂ - (2 : K) * c₂)]⟩ ⟨5, 0, [(-(2 : K) * c₂ * c₂ * ((v₁ : K) + (1 : K))) * ((((1 : K)) / (c₂)))]⟩) ⟨5, 0 + 1, [c₂ * ((((1 : K)) / (c₂))) * ((-(2 : K) * (v₁ : K) * c₂ - (2 : K) * c₂))]⟩ ∧
    JPDivOK (jpNeg (xtAddJ (.XE (.TE 0)) (xtAddJ (.XL) ⟨5, 1, [(-(2 : K) * (v₁ : K) * c₂ - (2 : K) * c₂)]⟩ ⟨5, 0, [(-(2 : K) * c₂ * c₂ * ((v₁ : K) + (1 : K))) * ((((1 : K)) / (c₂)))]⟩) ⟨5, 0 + 1, [c₂ * ((((1 : K)) / (c₂))) * ((-(2 : K) * (v₁ : K) * c₂ - (2 : K) * c₂))]⟩)) ⟨5, 1, [(-(2 : K) * (v₁ : K) * c₂ - (2 : K) * c₂)]⟩ ⟨2, 0, [(-(2 : K))]⟩ ∧
    JPDivOK (jpMul ⟨2, 0, [(-(2 : K))]⟩ ⟨5, 1, [(-(2 : K) * (v₁ : K) * c₂ - (2 : K) * c₂)]⟩) ⟨5, 0, [(((1 : K)) / (c₂))]⟩ ⟨2, 1, [((4 : K) * (v₁ : K) * c₂ * c₂ + (4 : K) * c₂ * c₂)]⟩ := by
  try generalize h__d3 : (((72 : K) * c₂ * s * (v₁ : K)) + ((248 : K) * c₂ * (v₁ : K)) + ((151 : K) * c₂) - ((8 : K) * s)) = d__3 at *
  try generalize h__d2 : (((248 : K) * (v₁ : K)) + (151 : K)) = d__2 at *
  try generalize h__d4 : ((c₂ * (v₁ : K)) + c₂ - s) = d__4 at *
  refine ⟨(by b1_om), ⟨by b1_om, by b1_om, by b1_om, by b1_zto, by b1_nz_goal mul_ne_zero (mul_ne_zero ((by norm_num : (-4 : K) ≠ 0)) hc2) hv_nz1⟩,
    ⟨by b1_om, by b1_nz_goal (by have h_fac : (-(2 : K) * (v₁ : K) * c₂ - (2 : K) * c₂) = (-2 : K) * c₂ * ((v₁ : K) + (1 : K)) := (by ring); rw [h_fac]; exact mul_ne_zero (mul_ne_zero ((by norm_num : (-2 : K) ≠ 0)) hc2) hv_nz1 : (-(2 : K) * (v₁ : K) * c₂ - (2 : K) * c₂) ≠ 0), by b1_om, by b1_om, by b1_eq⟩,
    ⟨by b1_om, by b1_nz_goal (div_ne_zero ((by norm_num : (1 : K) ≠ 0)) (hc2)), by b1_om, by b1_om, by b1_eq⟩⟩

set_option linter.unusedVariables false in
private theorem c2a_neg_eq_eq_M1_cond {K : Type u} [Field K] [CharZero K]
    (v₁ v₂ v₃ : ℤ) {c₁ c₂ s : K}
    (hc1 : c₁ ≠ 0) (hc2 : c₂ ≠ 0) (hs : s ≠ 0)
    (hv1 : 0 ≤ v₁)
    (hv2 : v₂ = v₁)
    (hv3 : v₃ = -v₁ - 1)
    (hc1_eq : c₁ = -(2 : K) * c₂ * c₂ * ((v₁ : K) + (1 : K)))
    (hv_nz1 : ((v₁ : K) + (1 : K)) ≠ 0)
    (hv_nz2 : (((248 : K) * (v₁ : K)) + (151 : K)) ≠ 0)
    (hs_nz1 : (((72 : K) * c₂ * s * (v₁ : K)) + ((248 : K) * c₂ * (v₁ : K)) + ((151 : K) * c₂) - ((8 : K) * s)) ≠ 0)
    (hs_nz2 : ((c₂ * (v₁ : K)) + c₂ - s) ≠ 0) :
    XTCondQ (.XL) (-v₁ + v₃ - 1) ((v₁) * 1 + (-v₁)) ⟨5, 1, [(-(2 : K) * (v₁ : K) * c₂ - (2 : K) * c₂)]⟩ ⟨5, 0, [(-(2 : K) * c₂ * c₂ * ((v₁ : K) + (1 : K))) * ((((2 : K)) / (c₂)))]⟩ ∧
    XTCondQ (.XE (.TE 0)) (match (.XL : XTMode) with | .XL => (-v₁ + v₃ - 1) | .XR => (v₁) * 1 + (-v₁) | .XE _ => (-v₁ + v₃ - 1)) ((v₁) * 1 + (-v₁) + (-v₁ + v₃ - 1))
      (xtAddJ (.XL) ⟨5, 1, [(-(2 : K) * (v₁ : K) * c₂ - (2 : K) * c₂)]⟩ ⟨5, 0, [(-(2 : K) * c₂ * c₂ * ((v₁ : K) + (1 : K))) * ((((2 : K)) / (c₂)))]⟩) ⟨5, 0 + 1, [c₂ * ((((2 : K)) / (c₂))) * ((-(2 : K) * (v₁ : K) * c₂ - (2 : K) * c₂))]⟩ ∧
    JPDivOK (jpNeg (xtAddJ (.XE (.TE 0)) (xtAddJ (.XL) ⟨5, 1, [(-(2 : K) * (v₁ : K) * c₂ - (2 : K) * c₂)]⟩ ⟨5, 0, [(-(2 : K) * c₂ * c₂ * ((v₁ : K) + (1 : K))) * ((((2 : K)) / (c₂)))]⟩) ⟨5, 0 + 1, [c₂ * ((((2 : K)) / (c₂))) * ((-(2 : K) * (v₁ : K) * c₂ - (2 : K) * c₂))]⟩)) ⟨5, 1, [(-(2 : K) * (v₁ : K) * c₂ - (2 : K) * c₂)]⟩ ⟨3, 0, [(-(3 : K))]⟩ ∧
    JPDivOK (jpMul ⟨3, 0, [(-(3 : K))]⟩ ⟨5, 1, [(-(2 : K) * (v₁ : K) * c₂ - (2 : K) * c₂)]⟩) ⟨5, 0, [(((2 : K)) / (c₂))]⟩ ⟨3, 1, [((3 : K) * (v₁ : K) * c₂ * c₂ + (3 : K) * c₂ * c₂)]⟩ := by
  try generalize h__d3 : (((72 : K) * c₂ * s * (v₁ : K)) + ((248 : K) * c₂ * (v₁ : K)) + ((151 : K) * c₂) - ((8 : K) * s)) = d__3 at *
  try generalize h__d2 : (((248 : K) * (v₁ : K)) + (151 : K)) = d__2 at *
  try generalize h__d4 : ((c₂ * (v₁ : K)) + c₂ - s) = d__4 at *
  refine ⟨(by b1_om), ⟨by b1_om, by b1_om, by b1_om, by b1_zto, by b1_nz_goal mul_ne_zero (mul_ne_zero ((by norm_num : (-6 : K) ≠ 0)) hc2) hv_nz1⟩,
    ⟨by b1_om, by b1_nz_goal (by have h_fac : (-(2 : K) * (v₁ : K) * c₂ - (2 : K) * c₂) = (-2 : K) * c₂ * ((v₁ : K) + (1 : K)) := (by ring); rw [h_fac]; exact mul_ne_zero (mul_ne_zero ((by norm_num : (-2 : K) ≠ 0)) hc2) hv_nz1 : (-(2 : K) * (v₁ : K) * c₂ - (2 : K) * c₂) ≠ 0), by b1_om, by b1_om, by b1_eq⟩,
    ⟨by b1_om, by b1_nz_goal (div_ne_zero ((by norm_num : (2 : K) ≠ 0)) (hc2)), by b1_om, by b1_om, by b1_eq⟩⟩

set_option linter.unusedVariables false in
private theorem c2a_neg_eq_eq_M2_cond {K : Type u} [Field K] [CharZero K]
    (v₁ v₂ v₃ : ℤ) {c₁ c₂ s : K}
    (hc1 : c₁ ≠ 0) (hc2 : c₂ ≠ 0) (hs : s ≠ 0)
    (hv1 : 0 ≤ v₁)
    (hv2 : v₂ = v₁)
    (hv3 : v₃ = -v₁ - 1)
    (hc1_eq : c₁ = -(2 : K) * c₂ * c₂ * ((v₁ : K) + (1 : K)))
    (hv_nz1 : ((v₁ : K) + (1 : K)) ≠ 0)
    (hv_nz2 : (((248 : K) * (v₁ : K)) + (151 : K)) ≠ 0)
    (hs_nz1 : (((72 : K) * c₂ * s * (v₁ : K)) + ((248 : K) * c₂ * (v₁ : K)) + ((151 : K) * c₂) - ((8 : K) * s)) ≠ 0)
    (hs_nz2 : ((c₂ * (v₁ : K)) + c₂ - s) ≠ 0) :
    XTCondQ (.XL) (-v₁ + v₃ - 1) ((v₁) * 1 + (-v₁)) ⟨5, 1, [(-(4 : K) * (v₁ : K) * c₂ - (4 : K) * c₂)]⟩ ⟨5, 0, [(-(2 : K) * c₂ * c₂ * ((v₁ : K) + (1 : K))) * ((((1 : K)) / (c₂)))]⟩ ∧
    XTCondQ (.XE (.TE 0)) (match (.XL : XTMode) with | .XL => (-v₁ + v₃ - 1) | .XR => (v₁) * 1 + (-v₁) | .XE _ => (-v₁ + v₃ - 1)) ((v₁) * 1 + (-v₁) + (-v₁ + v₃ - 1))
      (xtAddJ (.XL) ⟨5, 1, [(-(4 : K) * (v₁ : K) * c₂ - (4 : K) * c₂)]⟩ ⟨5, 0, [(-(2 : K) * c₂ * c₂ * ((v₁ : K) + (1 : K))) * ((((1 : K)) / (c₂)))]⟩) ⟨5, 0 + 1, [c₂ * ((((1 : K)) / (c₂))) * ((-(4 : K) * (v₁ : K) * c₂ - (4 : K) * c₂))]⟩ ∧
    JPDivOK (jpNeg (xtAddJ (.XE (.TE 0)) (xtAddJ (.XL) ⟨5, 1, [(-(4 : K) * (v₁ : K) * c₂ - (4 : K) * c₂)]⟩ ⟨5, 0, [(-(2 : K) * c₂ * c₂ * ((v₁ : K) + (1 : K))) * ((((1 : K)) / (c₂)))]⟩) ⟨5, 0 + 1, [c₂ * ((((1 : K)) / (c₂))) * ((-(4 : K) * (v₁ : K) * c₂ - (4 : K) * c₂))]⟩)) ⟨5, 1, [(-(4 : K) * (v₁ : K) * c₂ - (4 : K) * c₂)]⟩ ⟨3, 0, [(-(2 : K))]⟩ ∧
    JPDivOK (jpMul ⟨3, 0, [(-(2 : K))]⟩ ⟨5, 1, [(-(4 : K) * (v₁ : K) * c₂ - (4 : K) * c₂)]⟩) ⟨5, 0, [(((1 : K)) / (c₂))]⟩ ⟨3, 1, [((8 : K) * (v₁ : K) * c₂ * c₂ + (8 : K) * c₂ * c₂)]⟩ := by
  try generalize h__d3 : (((72 : K) * c₂ * s * (v₁ : K)) + ((248 : K) * c₂ * (v₁ : K)) + ((151 : K) * c₂) - ((8 : K) * s)) = d__3 at *
  try generalize h__d2 : (((248 : K) * (v₁ : K)) + (151 : K)) = d__2 at *
  try generalize h__d4 : ((c₂ * (v₁ : K)) + c₂ - s) = d__4 at *
  refine ⟨(by b1_om), ⟨by b1_om, by b1_om, by b1_om, by b1_zto, by b1_nz_goal mul_ne_zero (mul_ne_zero ((by norm_num : (-8 : K) ≠ 0)) hc2) hv_nz1⟩,
    ⟨by b1_om, by b1_nz_goal (by have h_fac : (-(4 : K) * (v₁ : K) * c₂ - (4 : K) * c₂) = (-4 : K) * c₂ * ((v₁ : K) + (1 : K)) := (by ring); rw [h_fac]; exact mul_ne_zero (mul_ne_zero ((by norm_num : (-4 : K) ≠ 0)) hc2) hv_nz1 : (-(4 : K) * (v₁ : K) * c₂ - (4 : K) * c₂) ≠ 0), by b1_om, by b1_om, by b1_eq⟩,
    ⟨by b1_om, by b1_nz_goal (div_ne_zero ((by norm_num : (1 : K) ≠ 0)) (hc2)), by b1_om, by b1_om, by b1_eq⟩⟩

set_option linter.unusedVariables false in
private theorem c2a_neg_eq_eq_M3_cond {K : Type u} [Field K] [CharZero K]
    (v₁ v₂ v₃ : ℤ) {c₁ c₂ s : K}
    (hc1 : c₁ ≠ 0) (hc2 : c₂ ≠ 0) (hs : s ≠ 0)
    (hv1 : 0 ≤ v₁)
    (hv2 : v₂ = v₁)
    (hv3 : v₃ = -v₁ - 1)
    (hc1_eq : c₁ = -(2 : K) * c₂ * c₂ * ((v₁ : K) + (1 : K)))
    (hv_nz1 : ((v₁ : K) + (1 : K)) ≠ 0)
    (hv_nz2 : (((248 : K) * (v₁ : K)) + (151 : K)) ≠ 0)
    (hs_nz1 : (((72 : K) * c₂ * s * (v₁ : K)) + ((248 : K) * c₂ * (v₁ : K)) + ((151 : K) * c₂) - ((8 : K) * s)) ≠ 0)
    (hs_nz2 : ((c₂ * (v₁ : K)) + c₂ - s) ≠ 0) :
    XTCondQ (.XL) (-v₁ + v₃ - 1) ((v₁) * 1 + (-v₁)) ⟨5, 1, [(-(2 : K) * (v₁ : K) * c₂ - (2 : K) * c₂)]⟩ ⟨5, 0, [(-(2 : K) * c₂ * c₂ * ((v₁ : K) + (1 : K))) * ((((3 : K)) / (c₂)))]⟩ ∧
    XTCondQ (.XE (.TE 0)) (match (.XL : XTMode) with | .XL => (-v₁ + v₃ - 1) | .XR => (v₁) * 1 + (-v₁) | .XE _ => (-v₁ + v₃ - 1)) ((v₁) * 1 + (-v₁) + (-v₁ + v₃ - 1))
      (xtAddJ (.XL) ⟨5, 1, [(-(2 : K) * (v₁ : K) * c₂ - (2 : K) * c₂)]⟩ ⟨5, 0, [(-(2 : K) * c₂ * c₂ * ((v₁ : K) + (1 : K))) * ((((3 : K)) / (c₂)))]⟩) ⟨5, 0 + 1, [c₂ * ((((3 : K)) / (c₂))) * ((-(2 : K) * (v₁ : K) * c₂ - (2 : K) * c₂))]⟩ ∧
    JPDivOK (jpNeg (xtAddJ (.XE (.TE 0)) (xtAddJ (.XL) ⟨5, 1, [(-(2 : K) * (v₁ : K) * c₂ - (2 : K) * c₂)]⟩ ⟨5, 0, [(-(2 : K) * c₂ * c₂ * ((v₁ : K) + (1 : K))) * ((((3 : K)) / (c₂)))]⟩) ⟨5, 0 + 1, [c₂ * ((((3 : K)) / (c₂))) * ((-(2 : K) * (v₁ : K) * c₂ - (2 : K) * c₂))]⟩)) ⟨5, 1, [(-(2 : K) * (v₁ : K) * c₂ - (2 : K) * c₂)]⟩ ⟨3, 0, [(-(4 : K))]⟩ ∧
    JPDivOK (jpMul ⟨3, 0, [(-(4 : K))]⟩ ⟨5, 1, [(-(2 : K) * (v₁ : K) * c₂ - (2 : K) * c₂)]⟩) ⟨5, 0, [(((3 : K)) / (c₂))]⟩ ⟨3, 1, [((((8 : K) * (v₁ : K) * c₂ * c₂ + (8 : K) * c₂ * c₂)) / ((3 : K)))]⟩ := by
  try generalize h__d3 : (((72 : K) * c₂ * s * (v₁ : K)) + ((248 : K) * c₂ * (v₁ : K)) + ((151 : K) * c₂) - ((8 : K) * s)) = d__3 at *
  try generalize h__d2 : (((248 : K) * (v₁ : K)) + (151 : K)) = d__2 at *
  try generalize h__d4 : ((c₂ * (v₁ : K)) + c₂ - s) = d__4 at *
  refine ⟨(by b1_om), ⟨by b1_om, by b1_om, by b1_om, by b1_zto, by b1_nz_goal mul_ne_zero (mul_ne_zero ((by norm_num : (-8 : K) ≠ 0)) hc2) hv_nz1⟩,
    ⟨by b1_om, by b1_nz_goal (by have h_fac : (-(2 : K) * (v₁ : K) * c₂ - (2 : K) * c₂) = (-2 : K) * c₂ * ((v₁ : K) + (1 : K)) := (by ring); rw [h_fac]; exact mul_ne_zero (mul_ne_zero ((by norm_num : (-2 : K) ≠ 0)) hc2) hv_nz1 : (-(2 : K) * (v₁ : K) * c₂ - (2 : K) * c₂) ≠ 0), by b1_om, by b1_om, by b1_eq⟩,
    ⟨by b1_om, by b1_nz_goal (div_ne_zero ((by norm_num : (3 : K) ≠ 0)) (hc2)), by b1_om, by b1_om, by b1_eq⟩⟩

set_option linter.unusedVariables false in
private theorem c2a_neg_eq_eq_M4_cond {K : Type u} [Field K] [CharZero K]
    (v₁ v₂ v₃ : ℤ) {c₁ c₂ s : K}
    (hc1 : c₁ ≠ 0) (hc2 : c₂ ≠ 0) (hs : s ≠ 0)
    (hv1 : 0 ≤ v₁)
    (hv2 : v₂ = v₁)
    (hv3 : v₃ = -v₁ - 1)
    (hc1_eq : c₁ = -(2 : K) * c₂ * c₂ * ((v₁ : K) + (1 : K)))
    (hv_nz1 : ((v₁ : K) + (1 : K)) ≠ 0)
    (hv_nz2 : (((248 : K) * (v₁ : K)) + (151 : K)) ≠ 0)
    (hs_nz1 : (((72 : K) * c₂ * s * (v₁ : K)) + ((248 : K) * c₂ * (v₁ : K)) + ((151 : K) * c₂) - ((8 : K) * s)) ≠ 0)
    (hs_nz2 : ((c₂ * (v₁ : K)) + c₂ - s) ≠ 0) :
    XTCondQ (.XL) (-v₁ + v₃ - 1) ((v₁) * 1 + (-v₁)) ⟨5, 1, [(-(6 : K) * (v₁ : K) * c₂ - (6 : K) * c₂)]⟩ ⟨5, 0, [(-(2 : K) * c₂ * c₂ * ((v₁ : K) + (1 : K))) * ((((1 : K)) / (c₂)))]⟩ ∧
    XTCondQ (.XE (.TE 0)) (match (.XL : XTMode) with | .XL => (-v₁ + v₃ - 1) | .XR => (v₁) * 1 + (-v₁) | .XE _ => (-v₁ + v₃ - 1)) ((v₁) * 1 + (-v₁) + (-v₁ + v₃ - 1))
      (xtAddJ (.XL) ⟨5, 1, [(-(6 : K) * (v₁ : K) * c₂ - (6 : K) * c₂)]⟩ ⟨5, 0, [(-(2 : K) * c₂ * c₂ * ((v₁ : K) + (1 : K))) * ((((1 : K)) / (c₂)))]⟩) ⟨5, 0 + 1, [c₂ * ((((1 : K)) / (c₂))) * ((-(6 : K) * (v₁ : K) * c₂ - (6 : K) * c₂))]⟩ ∧
    JPDivOK (jpNeg (xtAddJ (.XE (.TE 0)) (xtAddJ (.XL) ⟨5, 1, [(-(6 : K) * (v₁ : K) * c₂ - (6 : K) * c₂)]⟩ ⟨5, 0, [(-(2 : K) * c₂ * c₂ * ((v₁ : K) + (1 : K))) * ((((1 : K)) / (c₂)))]⟩) ⟨5, 0 + 1, [c₂ * ((((1 : K)) / (c₂))) * ((-(6 : K) * (v₁ : K) * c₂ - (6 : K) * c₂))]⟩)) ⟨5, 1, [(-(6 : K) * (v₁ : K) * c₂ - (6 : K) * c₂)]⟩ ⟨3, 0, [(-(2 : K))]⟩ ∧
    JPDivOK (jpMul ⟨3, 0, [(-(2 : K))]⟩ ⟨5, 1, [(-(6 : K) * (v₁ : K) * c₂ - (6 : K) * c₂)]⟩) ⟨5, 0, [(((1 : K)) / (c₂))]⟩ ⟨3, 1, [((12 : K) * (v₁ : K) * c₂ * c₂ + (12 : K) * c₂ * c₂)]⟩ := by
  try generalize h__d3 : (((72 : K) * c₂ * s * (v₁ : K)) + ((248 : K) * c₂ * (v₁ : K)) + ((151 : K) * c₂) - ((8 : K) * s)) = d__3 at *
  try generalize h__d2 : (((248 : K) * (v₁ : K)) + (151 : K)) = d__2 at *
  try generalize h__d4 : ((c₂ * (v₁ : K)) + c₂ - s) = d__4 at *
  refine ⟨(by b1_om), ⟨by b1_om, by b1_om, by b1_om, by b1_zto, by b1_nz_goal mul_ne_zero (mul_ne_zero ((by norm_num : (-12 : K) ≠ 0)) hc2) hv_nz1⟩,
    ⟨by b1_om, by b1_nz_goal (by have h_fac : (-(6 : K) * (v₁ : K) * c₂ - (6 : K) * c₂) = (-6 : K) * c₂ * ((v₁ : K) + (1 : K)) := (by ring); rw [h_fac]; exact mul_ne_zero (mul_ne_zero ((by norm_num : (-6 : K) ≠ 0)) hc2) hv_nz1 : (-(6 : K) * (v₁ : K) * c₂ - (6 : K) * c₂) ≠ 0), by b1_om, by b1_om, by b1_eq⟩,
    ⟨by b1_om, by b1_nz_goal (div_ne_zero ((by norm_num : (1 : K) ≠ 0)) (hc2)), by b1_om, by b1_om, by b1_eq⟩⟩

set_option linter.unusedVariables false in
private theorem c2a_neg_eq_eq_M5_cond {K : Type u} [Field K] [CharZero K]
    (v₁ v₂ v₃ : ℤ) {c₁ c₂ s : K}
    (hc1 : c₁ ≠ 0) (hc2 : c₂ ≠ 0) (hs : s ≠ 0)
    (hv1 : 0 ≤ v₁)
    (hv2 : v₂ = v₁)
    (hv3 : v₃ = -v₁ - 1)
    (hc1_eq : c₁ = -(2 : K) * c₂ * c₂ * ((v₁ : K) + (1 : K)))
    (hv_nz1 : ((v₁ : K) + (1 : K)) ≠ 0)
    (hv_nz2 : (((248 : K) * (v₁ : K)) + (151 : K)) ≠ 0)
    (hs_nz1 : (((72 : K) * c₂ * s * (v₁ : K)) + ((248 : K) * c₂ * (v₁ : K)) + ((151 : K) * c₂) - ((8 : K) * s)) ≠ 0)
    (hs_nz2 : ((c₂ * (v₁ : K)) + c₂ - s) ≠ 0) :
    XTCondQ (.XL) v₃ ((v₁) * 1 + 1) ⟨5, 1, [(-(6 : K) * (v₁ : K) * c₂ - (6 : K) * c₂)]⟩ ⟨5, 0, [(-(2 : K) * c₂ * c₂ * ((v₁ : K) + (1 : K))) * (((s) / (c₂)))]⟩ ∧
    XTCondQ (.XL) (match (.XL : XTMode) with | .XL => v₃ | .XR => (v₁) * 1 + 1 | .XE _ => v₃) ((v₁) * 1 + 1 + v₃)
      (xtAddJ (.XL) ⟨5, 1, [(-(6 : K) * (v₁ : K) * c₂ - (6 : K) * c₂)]⟩ ⟨5, 0, [(-(2 : K) * c₂ * c₂ * ((v₁ : K) + (1 : K))) * (((s) / (c₂)))]⟩) ⟨5, 0 + 1, [c₂ * (((s) / (c₂))) * ((-(6 : K) * (v₁ : K) * c₂ - (6 : K) * c₂))]⟩ ∧
    JPDivOK (jpNeg (xtAddJ (.XL) (xtAddJ (.XL) ⟨5, 1, [(-(6 : K) * (v₁ : K) * c₂ - (6 : K) * c₂)]⟩ ⟨5, 0, [(-(2 : K) * c₂ * c₂ * ((v₁ : K) + (1 : K))) * (((s) / (c₂)))]⟩) ⟨5, 0 + 1, [c₂ * (((s) / (c₂))) * ((-(6 : K) * (v₁ : K) * c₂ - (6 : K) * c₂))]⟩)) ⟨5, 1, [(-(6 : K) * (v₁ : K) * c₂ - (6 : K) * c₂)]⟩ ⟨3, 0, [(-(1 : K))]⟩ ∧
    JPDivOK (jpMul ⟨3, 0, [(-(1 : K))]⟩ ⟨5, 1, [(-(6 : K) * (v₁ : K) * c₂ - (6 : K) * c₂)]⟩) ⟨5, 0, [((s) / (c₂))]⟩ ⟨3, 1, [((((6 : K) * (v₁ : K) * c₂ * c₂ + (6 : K) * c₂ * c₂)) / (s))]⟩ := by
  try generalize h__d3 : (((72 : K) * c₂ * s * (v₁ : K)) + ((248 : K) * c₂ * (v₁ : K)) + ((151 : K) * c₂) - ((8 : K) * s)) = d__3 at *
  try generalize h__d2 : (((248 : K) * (v₁ : K)) + (151 : K)) = d__2 at *
  try generalize h__d4 : ((c₂ * (v₁ : K)) + c₂ - s) = d__4 at *
  refine ⟨(by b1_om), (by b1_om),
    ⟨by b1_om, by b1_nz_goal (by have h_fac : (-(6 : K) * (v₁ : K) * c₂ - (6 : K) * c₂) = (-6 : K) * c₂ * ((v₁ : K) + (1 : K)) := (by ring); rw [h_fac]; exact mul_ne_zero (mul_ne_zero ((by norm_num : (-6 : K) ≠ 0)) hc2) hv_nz1 : (-(6 : K) * (v₁ : K) * c₂ - (6 : K) * c₂) ≠ 0), by b1_om, by b1_om, by b1_eq⟩,
    ⟨by b1_om, by b1_nz_goal (div_ne_zero (hs) (hc2)), by b1_om, by b1_om, by b1_eq⟩⟩

set_option linter.unusedVariables false in
set_option maxHeartbeats 2400000 in
private theorem c2a_neg_eq_eq_L0_cond {K : Type u} [Field K] [CharZero K]
    (v₁ v₂ v₃ : ℤ) {c₁ c₂ s : K}
    (hc1 : c₁ ≠ 0) (hc2 : c₂ ≠ 0) (hs : s ≠ 0)
    (hv1 : 0 ≤ v₁)
    (hv2 : v₂ = v₁)
    (hv3 : v₃ = -v₁ - 1)
    (hc1_eq : c₁ = -(2 : K) * c₂ * c₂ * ((v₁ : K) + (1 : K)))
    (hv_nz1 : ((v₁ : K) + (1 : K)) ≠ 0)
    (hv_nz2 : (((248 : K) * (v₁ : K)) + (151 : K)) ≠ 0)
    (hs_nz1 : (((72 : K) * c₂ * s * (v₁ : K)) + ((248 : K) * c₂ * (v₁ : K)) + ((151 : K) * c₂) - ((8 : K) * s)) ≠ 0)
    (hs_nz2 : ((c₂ * (v₁ : K)) + c₂ - s) ≠ 0) :
    B1StepStgCond ⟨.XE (.TL), .XR, .XE (.TL), .XL, .XL, .XE (.TR), .XL, .XE (.TE 0), .XR, .XL, .XL, .XL, .XE (.TE 0), .XL, .XL, .XL⟩ (v₁) (v₁) (-v₁ - 1) (-(2 : K) * c₂ * c₂ * ((v₁ : K) + (1 : K))) c₂
      ⟨(-v₃), 0, (-v₁), (-v₁ + v₃ - 1)⟩ ⟨(-v₃), 0, (-v₁), (-v₁ + v₃ - 1)⟩ ⟨(-v₃), 0, (-v₁), (-v₁ + v₃ - 1)⟩
      ⟨⟨2, 0, [(-(2 : K))]⟩, ⟨2, 1, [((4 : K) * (v₁ : K) * c₂ * c₂ + (4 : K) * c₂ * c₂)]⟩, ⟨5, 0, [(((1 : K)) / (c₂))]⟩, ⟨5, 1, [(-(2 : K) * (v₁ : K) * c₂ - (2 : K) * c₂)]⟩⟩
      ⟨⟨3, 0, [(-(3 : K))]⟩, ⟨3, 1, [((3 : K) * (v₁ : K) * c₂ * c₂ + (3 : K) * c₂ * c₂)]⟩, ⟨5, 0, [(((2 : K)) / (c₂))]⟩, ⟨5, 1, [(-(2 : K) * (v₁ : K) * c₂ - (2 : K) * c₂)]⟩⟩
      ⟨⟨3, 0, [(-(2 : K))]⟩, ⟨3, 1, [((8 : K) * (v₁ : K) * c₂ * c₂ + (8 : K) * c₂ * c₂)]⟩, ⟨5, 0, [(((1 : K)) / (c₂))]⟩, ⟨5, 1, [(-(4 : K) * (v₁ : K) * c₂ - (4 : K) * c₂)]⟩⟩
      ⟨(v₁ - v₂ - v₃), (3 * v₁ - 2 * v₂ - v₃ + 1), (-v₂), (2 * v₁ - 2 * v₂)⟩ ⟨(-v₁ + v₂ - v₃), (2 * v₁ - v₃ + 2), (-2 * v₁ - 1), (v₁ - v₂)⟩ ⟨(-3 * v₁ + 2 * v₂ - 1), (-3 * v₁ + 2 * v₂ + v₃ - 1), (-3 * v₁ + v₂ + v₃ - 1), (-3 * v₁ + v₂ + 2 * v₃ - 2)⟩
      ⟨⟨2, 1, [((4 : K) * (v₁ : K) * c₂ + (4 : K) * c₂)]⟩,
       ⟨2, 1, [((6 : K) * (v₁ : K) * c₂ + (6 : K) * c₂)]⟩,
       ⟨2, 1, [((8 : K) * (v₁ : K) * c₂ + (8 : K) * c₂)]⟩,
       ⟨2, 0, [(6 : K)]⟩,
       ⟨2, 0, [(((-(2 : K))) / (c₂)), (-(32 : K) * (v₁ : K) * c₂ - (32 : K) * c₂)]⟩,
       ⟨2, 1, [((16 : K) * (v₁ : K) + (16 : K))]⟩,
       ⟨2, 1, [(-(2 : K) * (v₁ : K) - (2 : K)), (-(32 : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ - (64 : K) * (v₁ : K) * c₂ * c₂ - (32 : K) * c₂ * c₂)]⟩,
       ⟨2, 2, [((8 : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ + (16 : K) * (v₁ : K) * c₂ * c₂ + (8 : K) * c₂ * c₂)]⟩,
       ⟨2, 1, [((24 : K) * (v₁ : K) * c₂ + (24 : K) * c₂)]⟩,
       ⟨2, 3, [((32 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ + (96 : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ + (96 : K) * (v₁ : K) * c₂ * c₂ * c₂ + (32 : K) * c₂ * c₂ * c₂)]⟩,
       ⟨2, 3, [(-(96 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ - (288 : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ - (288 : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ - (96 : K) * c₂ * c₂ * c₂ * c₂)]⟩,
       ⟨2, 2, [(-(96 : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ - (192 : K) * (v₁ : K) * c₂ * c₂ * c₂ - (96 : K) * c₂ * c₂ * c₂)]⟩,
       ⟨2, 2, [(-(12 : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ - (24 : K) * (v₁ : K) * c₂ * c₂ * c₂ - (12 : K) * c₂ * c₂ * c₂), ((192 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ + (576 : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ + (576 : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ + (192 : K) * c₂ * c₂ * c₂ * c₂ * c₂)]⟩,
       ⟨2, 3, [((192 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ + (576 : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ + (576 : K) * (v₁ : K) * c₂ * c₂ * c₂ + (192 : K) * c₂ * c₂ * c₂)]⟩,
       ⟨2, 1, [(-(12 : K) * (v₁ : K) * c₂ * c₂ - (12 : K) * c₂ * c₂)]⟩,
       ⟨2, 1, [((4 : K) * (v₁ : K) * c₂ + (4 : K) * c₂)]⟩,
       ⟨2, -1, [(((1 : K)) / ((16 : K) * ((v₁ : K) + (1 : K)))), (-c₂ * c₂)]⟩,
       ⟨2, 1, [(-(4 : K) * (v₁ : K) * c₂ * c₂ - (4 : K) * c₂ * c₂)]⟩,
       ⟨2, 0, [(1 : K), ((16 : K) * (v₁ : K) * c₂ * c₂ + (16 : K) * c₂ * c₂)]⟩,
       ⟨2, 0, [(1 : K), (-(16 : K) * (v₁ : K) * c₂ * c₂ - (16 : K) * c₂ * c₂)]⟩,
       ⟨2, 0, [(1 : K), ((16 : K) * (v₁ : K) * c₂ * c₂ + (16 : K) * c₂ * c₂)]⟩,
       ⟨2, 0, [(-(2 : K) * (v₁ : K) * c₂ * c₂ - (2 : K) * c₂ * c₂), (-(32 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ - (64 : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ - (32 : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂)]⟩,
       ⟨2, 0, [c₂, ((16 : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ + (16 : K) * (v₁ : K) * c₂ * c₂ * c₂)]⟩,
       ⟨2, 0, [(1 : K), (-(16 : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ - (32 : K) * (v₁ : K) * c₂ * c₂ - (16 : K) * c₂ * c₂)]⟩,
       ⟨2, 0, [(-(2 : K) * (v₁ : K) * c₂ * c₂ - (2 : K) * c₂ * c₂), ((32 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ + (64 : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ + (32 : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂)]⟩,
       ⟨2, 0, [c₂, (-(16 : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ - (16 : K) * (v₁ : K) * c₂ * c₂ * c₂)]⟩,
       ⟨1, 0, [(1 : K)]⟩,
       ⟨1, 0, [(-(2 : K) * (v₁ : K) * c₂ * c₂ - (2 : K) * c₂ * c₂)]⟩,
       ⟨2, 0, [c₂, ((16 : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ + (16 : K) * (v₁ : K) * c₂ * c₂ * c₂)]⟩,
       ⟨2, 0, [(1 : K), (-(16 : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ - (32 : K) * (v₁ : K) * c₂ * c₂ - (16 : K) * c₂ * c₂)]⟩,
       ⟨2, 0, [((4 : K) * (v₁ : K) * c₂ + (4 : K) * c₂), ((64 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ + (192 : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ + (192 : K) * (v₁ : K) * c₂ * c₂ * c₂ + (64 : K) * c₂ * c₂ * c₂)]⟩,
       ⟨2, 0, [(4 : K), (-(128 : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ - (256 : K) * (v₁ : K) * c₂ * c₂ - (128 : K) * c₂ * c₂)]⟩,
       ⟨2, 1, [(-(16 : K) * (v₁ : K) * c₂ - (16 : K) * c₂), ((512 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ + (1536 : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ + (1536 : K) * (v₁ : K) * c₂ * c₂ * c₂ + (512 : K) * c₂ * c₂ * c₂)]⟩,
       ⟨2, 1, [(-(32 : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ - (64 : K) * (v₁ : K) * c₂ * c₂ - (32 : K) * c₂ * c₂), ((512 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ + (1536 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ + (1536 : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ + (512 : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂)]⟩,
       ⟨2, 1, [((16 : K) * (v₁ : K) * c₂ + (16 : K) * c₂), (-(256 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ - (512 : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ - (256 : K) * (v₁ : K) * c₂ * c₂ * c₂)]⟩,
       ⟨2, 2, [((8 : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ + (16 : K) * (v₁ : K) * c₂ * c₂ + (8 : K) * c₂ * c₂), (-(128 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ - (512 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ - (768 : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ - (512 : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ - (128 : K) * c₂ * c₂ * c₂ * c₂)]⟩,
       ⟨2, 3, [(-(16 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ - (48 : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ - (48 : K) * (v₁ : K) * c₂ * c₂ * c₂ - (16 : K) * c₂ * c₂ * c₂), (-(256 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ - (1280 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ - (2560 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ - (2560 : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ - (1280 : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ - (256 : K) * c₂ * c₂ * c₂ * c₂ * c₂)]⟩,
       ⟨1, 2, [((8 : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ + (16 : K) * (v₁ : K) * c₂ * c₂ + (8 : K) * c₂ * c₂)]⟩,
       ⟨2, 4, [((256 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ + (1024 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ + (1536 : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ + (1024 : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ + (256 : K) * c₂ * c₂ * c₂ * c₂), ((4096 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ + (20480 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ + (40960 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ + (40960 : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ + (20480 : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ + (4096 : K) * c₂ * c₂ * c₂ * c₂ * c₂ * c₂)]⟩,
       ⟨2, 4, [(-(1024 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ - (5120 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ - (10240 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ - (10240 : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ - (5120 : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ - (1024 : K) * c₂ * c₂ * c₂ * c₂ * c₂), ((32768 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ + (212992 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ + (589824 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ + (901120 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ + (819200 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ + (442368 : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ + (131072 : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ + (16384 : K) * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ * c₂)]⟩,
       ⟨2, 4, [(-(5120 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ - (25600 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ - (51200 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ - (51200 : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ - (25600 : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ - (5120 : K) * c₂ * c₂ * c₂ * c₂ * c₂), ((245760 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ + (1638400 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ + (4669440 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ + (7372800 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ + (6963200 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ + (3932160 : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ + (1228800 : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ + (163840 : K) * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ * c₂)]⟩,
       ⟨2, 5, [((1024 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ + (5120 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ + (10240 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ + (10240 : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ + (5120 : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ + (1024 : K) * c₂ * c₂ * c₂ * c₂ * c₂), ((16384 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ + (98304 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ + (245760 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ + (327680 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ + (245760 : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ + (98304 : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ + (16384 : K) * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ * c₂)]⟩,
       ⟨2, 4, [((512 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ + (2048 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ + (3072 : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ + (2048 : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ + (512 : K) * c₂ * c₂ * c₂ * c₂), (-(16384 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ - (90112 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ - (204800 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ - (245760 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ - (163840 : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ - (57344 : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ - (8192 : K) * c₂ * c₂ * c₂ * c₂ * c₂ * c₂)]⟩,
       ⟨2, 4, [((512 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ + (2048 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ + (3072 : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ + (2048 : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ + (512 : K) * c₂ * c₂ * c₂ * c₂), (-(16384 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ - (90112 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ - (204800 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ - (245760 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ - (163840 : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ - (57344 : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ - (8192 : K) * c₂ * c₂ * c₂ * c₂ * c₂ * c₂)]⟩,
       ⟨2, 0, [(-(5 : K)), ((80 : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ + (160 : K) * (v₁ : K) * c₂ * c₂ + (80 : K) * c₂ * c₂)]⟩,
       ⟨2, 1, [(1 : K), ((32 : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ + (64 : K) * (v₁ : K) * c₂ * c₂ + (32 : K) * c₂ * c₂)]⟩,
       ⟨2, 0, [(((1 : K)) / ((2 : K) * c₂ * ((v₁ : K) + (1 : K))))]⟩,
       ⟨2, 0, [(((-(1 : K))) / ((5 : K))), (((-(16 : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ - (32 : K) * (v₁ : K) * c₂ * c₂ - (16 : K) * c₂ * c₂)) / ((5 : K)))]⟩,
       ⟨2, -1, [(1 : K), (-(32 : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ - (64 : K) * (v₁ : K) * c₂ * c₂ - (32 : K) * c₂ * c₂)]⟩,
       ⟨2, 0, [((2 : K) * (v₁ : K) * c₂ + (2 : K) * c₂)]⟩,
       ⟨⟨2, 0, [(((-(6 : K))) / ((5 : K))), (((-(96 : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ - (192 : K) * (v₁ : K) * c₂ * c₂ - (96 : K) * c₂ * c₂)) / ((5 : K)))]⟩, ⟨2, 0, [(-(12 : K) * (v₁ : K) * c₂ * c₂ - (12 : K) * c₂ * c₂), ((384 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ + (1152 : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ + (1152 : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ + (384 : K) * c₂ * c₂ * c₂ * c₂)]⟩, ⟨2, 0, [(((2 : K)) / ((5 : K) * c₂)), ((((32 : K) * (v₁ : K) * (v₁ : K) * c₂ + (96 : K) * (v₁ : K) * c₂ + (64 : K) * c₂)) / ((5 : K)))]⟩, ⟨2, 0, [((4 : K) * (v₁ : K) * c₂ + (4 : K) * c₂), (-(128 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ - (384 : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ - (384 : K) * (v₁ : K) * c₂ * c₂ * c₂ - (128 : K) * c₂ * c₂ * c₂)]⟩⟩,
       ⟨⟨2, 0, [(-(5 : K)), ((80 : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ + (160 : K) * (v₁ : K) * c₂ * c₂ + (80 : K) * c₂ * c₂)]⟩, ⟨2, -1, [(((-(5 : K) * c₂)) / ((8 : K))), ((10 : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ + (30 : K) * (v₁ : K) * c₂ * c₂ * c₂ + (20 : K) * c₂ * c₂ * c₂)]⟩, ⟨2, 1, [((16 : K) * (v₁ : K) + (16 : K))]⟩, ⟨2, 0, [((2 : K) * (v₁ : K) * c₂ + (2 : K) * c₂)]⟩⟩,
       ⟨⟨1, 1, [(1 : K)]⟩, ⟨1, 2, [(-(4 : K) * (v₁ : K) * c₂ * c₂ - (4 : K) * c₂ * c₂)]⟩, ⟨1, 1, [(((-(1 : K))) / (c₂))]⟩, ⟨1, 2, [((4 : K) * (v₁ : K) * c₂ + (4 : K) * c₂)]⟩⟩⟩ := by
  dsimp (config := { zeta := true, beta := true, iota := true, proj := true }) only [B1StepStgCond]
  try generalize h__d3 : (((72 : K) * c₂ * s * (v₁ : K)) + ((248 : K) * c₂ * (v₁ : K)) + ((151 : K) * c₂) - ((8 : K) * s)) = d__3 at *
  try generalize h__d2 : (((248 : K) * (v₁ : K)) + (151 : K)) = d__2 at *
  try generalize h__d4 : ((c₂ * (v₁ : K)) + c₂ - s) = d__4 at *
  try generalize h__d1 : ((v₁ : K) + (1 : K)) = d__1 at *
  refine ⟨⟨by omega, by omega, by omega, by omega, by omega, by omega,
      by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
      by omega, by omega, by omega, by omega⟩,
     ⟨by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero ((by norm_num : (-2 : K) ≠ 0)) (hc2))⟩, by b1_jp,
      (by b1_om), by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal mul_ne_zero ((by norm_num : (-2 : K) ≠ 0)) hv_nz1⟩, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-12 : K) ≠ 0)) hv_nz1) hv_nz1) hc2) hc2) hc2⟩, by b1_jp,
      (by b1_om), by b1_jp⟩,
     ⟨⟨by b1_om, by b1_nz_goal mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (192 : K) ≠ 0)) hc2) hc2) hc2) hv_nz1) hv_nz1) hv_nz1, by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (192 : K) ≠ 0)) hc2) hc2) hc2) hv_nz1) hv_nz1) hv_nz1, by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (192 : K) ≠ 0)) hc2) hc2) hc2) hv_nz1) hv_nz1) hv_nz1, by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal mul_ne_zero (mul_ne_zero ((by norm_num : (24 : K) ≠ 0)) hc2) hv_nz1, by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal mul_ne_zero (mul_ne_zero ((by norm_num : (24 : K) ≠ 0)) hc2) hv_nz1, by b1_om, by b1_om, by b1_eq⟩,
      by b1_jp,
      ⟨by b1_om, by b1_nz_goal mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (8 : K) ≠ 0)) hc2) hc2) hv_nz1) hv_nz1, by b1_om, by b1_om, by b1_eq⟩⟩,
     ⟨by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev⟩,
     ⟨by b1_jp, ⟨by b1_om, by b1_om, by b1_om, by b1_zto, by b1_nz_goal (by norm_num : (4 : K) ≠ 0)⟩, by b1_jp, by b1_jp,
      by b1_jp, (by b1_om), by b1_jp,
      by b1_jp, by b1_jp, (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_zto, by b1_nz_goal mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-5120 : K) ≠ 0)) hc2) hc2) hc2) hc2) hc2) hv_nz1) hv_nz1) hv_nz1) hv_nz1) hv_nz1⟩, by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp⟩,
     ⟨⟨by b1_om, by b1_nz_goal mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (1024 : K) ≠ 0)) hc2) hc2) hc2) hc2) hc2) hv_nz1) hv_nz1) hv_nz1) hv_nz1) hv_nz1, by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (1024 : K) ≠ 0)) hc2) hc2) hc2) hc2) hc2) hv_nz1) hv_nz1) hv_nz1) hv_nz1) hv_nz1, by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (1024 : K) ≠ 0)) hc2) hc2) hc2) hc2) hc2) hv_nz1) hv_nz1) hv_nz1) hv_nz1) hv_nz1, by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (by norm_num : (-5 : K) ≠ 0), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (by norm_num : (1 : K) ≠ 0), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero ((by norm_num : (1 : K) ≠ 0)) (mul_ne_zero (mul_ne_zero ((by norm_num : (2 : K) ≠ 0)) hc2) hv_nz1)), by b1_om, by b1_om, by b1_eq⟩,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp⟩⟩

set_option linter.unusedVariables false in
set_option maxHeartbeats 2400000 in
private theorem c2a_neg_eq_eq_L1_cond {K : Type u} [Field K] [CharZero K]
    (v₁ v₂ v₃ : ℤ) {c₁ c₂ s : K}
    (hc1 : c₁ ≠ 0) (hc2 : c₂ ≠ 0) (hs : s ≠ 0)
    (hv1 : 0 ≤ v₁)
    (hv2 : v₂ = v₁)
    (hv3 : v₃ = -v₁ - 1)
    (hc1_eq : c₁ = -(2 : K) * c₂ * c₂ * ((v₁ : K) + (1 : K)))
    (hv_nz1 : ((v₁ : K) + (1 : K)) ≠ 0)
    (hv_nz2 : (((248 : K) * (v₁ : K)) + (151 : K)) ≠ 0)
    (hs_nz1 : (((72 : K) * c₂ * s * (v₁ : K)) + ((248 : K) * c₂ * (v₁ : K)) + ((151 : K) * c₂) - ((8 : K) * s)) ≠ 0)
    (hs_nz2 : ((c₂ * (v₁ : K)) + c₂ - s) ≠ 0) :
    B1StepStgCond ⟨.XE (.TL), .XR, .XE (.TL), .XL, .XL, .XE (.TR), .XL, .XE (.TE 0), .XR, .XL, .XE (.TE 0), .XL, .XE (.TE 0), .XL, .XL, .XL⟩ (v₁) (v₁) (-v₁ - 1) (-(2 : K) * c₂ * c₂ * ((v₁ : K) + (1 : K))) c₂
      ⟨(v₁ - v₂ - v₃), (3 * v₁ - 2 * v₂ - v₃ + 1), (-v₂), (2 * v₁ - 2 * v₂)⟩ ⟨(-v₃), 0, (-v₁), (-v₁ + v₃ - 1)⟩ ⟨(-v₃), 0, (-v₁), (-v₁ + v₃ - 1)⟩
      ⟨⟨2, 0, [(((-(6 : K))) / ((5 : K))), (((-(96 : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ - (192 : K) * (v₁ : K) * c₂ * c₂ - (96 : K) * c₂ * c₂)) / ((5 : K)))]⟩, ⟨2, 0, [(-(12 : K) * (v₁ : K) * c₂ * c₂ - (12 : K) * c₂ * c₂), ((384 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ + (1152 : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ + (1152 : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ + (384 : K) * c₂ * c₂ * c₂ * c₂)]⟩, ⟨2, 0, [(((2 : K)) / ((5 : K) * c₂)), ((((32 : K) * (v₁ : K) * (v₁ : K) * c₂ + (96 : K) * (v₁ : K) * c₂ + (64 : K) * c₂)) / ((5 : K)))]⟩, ⟨2, 0, [((4 : K) * (v₁ : K) * c₂ + (4 : K) * c₂), (-(128 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ - (384 : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ - (384 : K) * (v₁ : K) * c₂ * c₂ * c₂ - (128 : K) * c₂ * c₂ * c₂)]⟩⟩
      ⟨⟨3, 0, [(-(4 : K))]⟩, ⟨3, 1, [((((8 : K) * (v₁ : K) * c₂ * c₂ + (8 : K) * c₂ * c₂)) / ((3 : K)))]⟩, ⟨5, 0, [(((3 : K)) / (c₂))]⟩, ⟨5, 1, [(-(2 : K) * (v₁ : K) * c₂ - (2 : K) * c₂)]⟩⟩
      ⟨⟨3, 0, [(-(2 : K))]⟩, ⟨3, 1, [((12 : K) * (v₁ : K) * c₂ * c₂ + (12 : K) * c₂ * c₂)]⟩, ⟨5, 0, [(((1 : K)) / (c₂))]⟩, ⟨5, 1, [(-(6 : K) * (v₁ : K) * c₂ - (6 : K) * c₂)]⟩⟩
      ⟨(v₁ - v₂ - v₃), (3 * v₁ - 2 * v₂ - v₃ + 1), (-v₂), (2 * v₁ - 2 * v₂)⟩ ⟨(-v₃), (2 * v₁ - v₃ + 2), (-v₁ - v₂ - 1), (v₁ - v₂)⟩ ⟨(-v₃), (-3 * v₁ + 2 * v₂ + v₃ - 1), (-v₂), (-3 * v₁ + v₂ + 2 * v₃ - 2)⟩
      ⟨⟨2, 0, [(((-(24 : K) * (v₁ : K) * c₂ - (24 : K) * c₂)) / ((5 : K))), ((((384 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ + (1152 : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ + (1152 : K) * (v₁ : K) * c₂ * c₂ * c₂ + (384 : K) * c₂ * c₂ * c₂)) / ((5 : K)))]⟩,
       ⟨2, 1, [((8 : K) * (v₁ : K) * c₂ + (8 : K) * c₂)]⟩,
       ⟨2, 1, [((12 : K) * (v₁ : K) * c₂ + (12 : K) * c₂)]⟩,
       ⟨2, 0, [(((24 : K)) / ((5 : K))), ((((384 : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ + (768 : K) * (v₁ : K) * c₂ * c₂ + (384 : K) * c₂ * c₂)) / ((5 : K)))]⟩,
       ⟨2, 0, [(((-(4 : K))) / ((5 : K) * c₂)), (((-(64 : K) * (v₁ : K) * (v₁ : K) * c₂ - (408 : K) * (v₁ : K) * c₂ - (344 : K) * c₂)) / ((5 : K)))]⟩,
       ⟨2, 1, [((((108 : K) * (v₁ : K) + (108 : K))) / ((5 : K))), ((((1728 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ + (5184 : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ + (5184 : K) * (v₁ : K) * c₂ * c₂ + (1728 : K) * c₂ * c₂)) / ((5 : K)))]⟩,
       ⟨2, 0, [((4 : K) * (v₁ : K) + (4 : K)), (-(128 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ - (168 : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ + (48 : K) * (v₁ : K) * c₂ * c₂ + (88 : K) * c₂ * c₂)]⟩,
       ⟨2, 2, [((12 : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ + (24 : K) * (v₁ : K) * c₂ * c₂ + (12 : K) * c₂ * c₂)]⟩,
       ⟨2, 0, [(((-(192 : K) * (v₁ : K) * c₂ - (192 : K) * c₂)) / ((5 : K))), ((((3072 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ + (9216 : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ + (9216 : K) * (v₁ : K) * c₂ * c₂ * c₂ + (3072 : K) * c₂ * c₂ * c₂)) / ((5 : K)))]⟩,
       ⟨2, 2, [(-(96 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ - (288 : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ - (288 : K) * (v₁ : K) * c₂ * c₂ * c₂ - (96 : K) * c₂ * c₂ * c₂), ((3072 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ + (15360 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ + (30720 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ + (30720 : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ + (15360 : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ + (3072 : K) * c₂ * c₂ * c₂ * c₂ * c₂)]⟩,
       ⟨2, 2, [((576 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ + (1728 : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ + (1728 : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ + (576 : K) * c₂ * c₂ * c₂ * c₂), (-(18432 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ - (92160 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ - (184320 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ - (184320 : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ - (92160 : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ - (18432 : K) * c₂ * c₂ * c₂ * c₂ * c₂ * c₂)]⟩,
       ⟨2, 2, [(((-(576 : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ - (1152 : K) * (v₁ : K) * c₂ * c₂ * c₂ - (576 : K) * c₂ * c₂ * c₂)) / ((5 : K))), (((-(9216 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ - (36864 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ - (55296 : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ - (36864 : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ - (9216 : K) * c₂ * c₂ * c₂ * c₂ * c₂)) / ((5 : K)))]⟩,
       ⟨2, 1, [((((64 : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ + (128 : K) * (v₁ : K) * c₂ * c₂ * c₂ + (64 : K) * c₂ * c₂ * c₂)) / ((3 : K))), (((-(2048 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ - (11648 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ - (22656 : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ - (18560 : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ - (5504 : K) * c₂ * c₂ * c₂ * c₂ * c₂)) / ((3 : K)))]⟩,
       ⟨2, 2, [(((-(2304 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ - (6912 : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ - (6912 : K) * (v₁ : K) * c₂ * c₂ * c₂ - (2304 : K) * c₂ * c₂ * c₂)) / ((5 : K))), ((((36864 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ + (184320 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ + (368640 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ + (368640 : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ + (184320 : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ + (36864 : K) * c₂ * c₂ * c₂ * c₂ * c₂)) / ((5 : K)))]⟩,
       ⟨2, 0, [((48 : K) * (v₁ : K) * c₂ * c₂ + (48 : K) * c₂ * c₂), (-(1536 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ - (4608 : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ - (4608 : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ - (1536 : K) * c₂ * c₂ * c₂ * c₂)]⟩,
       ⟨2, 0, [(-(8 : K) * (v₁ : K) * c₂ - (8 : K) * c₂), ((256 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ + (768 : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ + (768 : K) * (v₁ : K) * c₂ * c₂ * c₂ + (256 : K) * c₂ * c₂ * c₂)]⟩,
       ⟨2, -1, [(((5 : K)) / ((108 : K) * ((v₁ : K) + (1 : K)))), (((-(40 : K) * (v₁ : K) * c₂ * c₂ - (175 : K) * c₂ * c₂)) / ((54 : K)))]⟩,
       ⟨2, 2, [((3 : K) * (v₁ : K) * c₂ * c₂ + (3 : K) * c₂ * c₂), ((96 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ + (288 : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ + (288 : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ + (96 : K) * c₂ * c₂ * c₂ * c₂)]⟩,
       ⟨2, 0, [(1 : K), ((70 : K) * (v₁ : K) * c₂ * c₂ + (70 : K) * c₂ * c₂)]⟩,
       ⟨2, 0, [(1 : K), (-(54 : K) * (v₁ : K) * c₂ * c₂ - (54 : K) * c₂ * c₂)]⟩,
       ⟨2, 0, [(1 : K), ((54 : K) * (v₁ : K) * c₂ * c₂ + (54 : K) * c₂ * c₂)]⟩,
       ⟨2, 0, [(-(2 : K) * (v₁ : K) * c₂ * c₂ - (2 : K) * c₂ * c₂), (-(140 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ - (280 : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ - (140 : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂)]⟩,
       ⟨2, 0, [c₂, ((70 : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ + (70 : K) * (v₁ : K) * c₂ * c₂ * c₂)]⟩,
       ⟨2, 0, [(1 : K), (-(70 : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ - (140 : K) * (v₁ : K) * c₂ * c₂ - (70 : K) * c₂ * c₂)]⟩,
       ⟨2, 0, [(-(2 : K) * (v₁ : K) * c₂ * c₂ - (2 : K) * c₂ * c₂), ((108 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ + (216 : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ + (108 : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂)]⟩,
       ⟨2, 0, [c₂, (-(54 : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ - (54 : K) * (v₁ : K) * c₂ * c₂ * c₂)]⟩,
       ⟨1, 0, [(1 : K)]⟩,
       ⟨1, 0, [(-(2 : K) * (v₁ : K) * c₂ * c₂ - (2 : K) * c₂ * c₂)]⟩,
       ⟨2, 0, [c₂, ((54 : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ + (54 : K) * (v₁ : K) * c₂ * c₂ * c₂)]⟩,
       ⟨2, 0, [(1 : K), (-(54 : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ - (108 : K) * (v₁ : K) * c₂ * c₂ - (54 : K) * c₂ * c₂)]⟩,
       ⟨2, 0, [((((8 : K) * (v₁ : K) * c₂ + (8 : K) * c₂)) / ((5 : K))), ((((688 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ + (2064 : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ + (2064 : K) * (v₁ : K) * c₂ * c₂ * c₂ + (688 : K) * c₂ * c₂ * c₂)) / ((5 : K)))]⟩,
       ⟨2, 0, [(4 : K), (-(328 : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ - (656 : K) * (v₁ : K) * c₂ * c₂ - (328 : K) * c₂ * c₂)]⟩,
       ⟨2, 0, [((32 : K) * (v₁ : K) * c₂ + (32 : K) * c₂), (-(3648 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ - (10944 : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ - (10944 : K) * (v₁ : K) * c₂ * c₂ * c₂ - (3648 : K) * c₂ * c₂ * c₂)]⟩,
       ⟨2, 1, [(((-(216 : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ - (432 : K) * (v₁ : K) * c₂ * c₂ - (216 : K) * c₂ * c₂)) / ((5 : K))), ((((8208 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ + (21168 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ + (14256 : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ - (2160 : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ - (3456 : K) * c₂ * c₂ * c₂ * c₂)) / ((5 : K)))]⟩,
       ⟨2, 1, [((((108 : K) * (v₁ : K) * c₂ + (108 : K) * c₂)) / ((5 : K))), (((-(4104 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ - (6480 : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ - (648 : K) * (v₁ : K) * c₂ * c₂ * c₂ + (1728 : K) * c₂ * c₂ * c₂)) / ((5 : K)))]⟩,
       ⟨2, 2, [((12 : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ + (24 : K) * (v₁ : K) * c₂ * c₂ + (12 : K) * c₂ * c₂), (-(648 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ - (2592 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ - (3888 : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ - (2592 : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ - (648 : K) * c₂ * c₂ * c₂ * c₂)]⟩,
       ⟨2, 2, [((48 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ + (144 : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ + (144 : K) * (v₁ : K) * c₂ * c₂ * c₂ + (48 : K) * c₂ * c₂ * c₂), ((1056 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ + (5280 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ + (10560 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ + (10560 : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ + (5280 : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ + (1056 : K) * c₂ * c₂ * c₂ * c₂ * c₂)]⟩,
       ⟨2, 2, [((12 : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ + (24 : K) * (v₁ : K) * c₂ * c₂ + (12 : K) * c₂ * c₂)]⟩,
       ⟨2, 3, [(((-(7776 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ - (31104 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ - (46656 : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ - (31104 : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ - (7776 : K) * c₂ * c₂ * c₂ * c₂)) / ((5 : K))), ((((181440 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ + (668736 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ + (622080 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ - (570240 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ - (1477440 : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ - (1010880 : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ - (238464 : K) * c₂ * c₂ * c₂ * c₂ * c₂ * c₂)) / ((5 : K)))]⟩,
       ⟨2, 3, [((((20736 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ + (103680 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ + (207360 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ + (207360 : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ + (103680 : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ + (20736 : K) * c₂ * c₂ * c₂ * c₂ * c₂)) / ((5 : K))), (((-(2571264 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ - (16879104 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ - (47278080 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ - (73198080 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ - (67599360 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ - (37200384 : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ - (11280384 : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ - (1451520 : K) * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ * c₂)) / ((5 : K)))]⟩,
       ⟨2, 3, [((((476928 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ + (2384640 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ + (4769280 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ + (4769280 : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ + (2384640 : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ + (476928 : K) * c₂ * c₂ * c₂ * c₂ * c₂)) / ((25 : K))), (((-(81533952 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ - (544983552 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ - (1557688320 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ - (2467376640 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ - (2338606080 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ - (1325901312 : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ - (416212992 : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ - (55779840 : K) * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ * c₂)) / ((25 : K)))]⟩,
       ⟨1, 3, [((((62208 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ + (311040 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ + (622080 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ + (622080 : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ + (311040 : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ + (62208 : K) * c₂ * c₂ * c₂ * c₂ * c₂)) / ((5 : K)))]⟩,
       ⟨2, 3, [(((-(10368 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ - (41472 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ - (62208 : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ - (41472 : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ - (10368 : K) * c₂ * c₂ * c₂ * c₂)) / ((5 : K))), ((((1285632 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ + (7153920 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ + (16485120 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ + (20113920 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ + (13685760 : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ + (4914432 : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ + (725760 : K) * c₂ * c₂ * c₂ * c₂ * c₂ * c₂)) / ((5 : K)))]⟩,
       ⟨2, 3, [(((-(10368 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ - (41472 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ - (62208 : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ - (41472 : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ - (10368 : K) * c₂ * c₂ * c₂ * c₂)) / ((5 : K))), ((((1285632 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ + (7153920 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ + (16485120 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ + (20113920 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ + (13685760 : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ + (4914432 : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ + (725760 : K) * c₂ * c₂ * c₂ * c₂ * c₂ * c₂)) / ((5 : K)))]⟩,
       ⟨2, 0, [(((-(23 : K))) / ((5 : K))), ((216 : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ + (432 : K) * (v₁ : K) * c₂ * c₂ + (216 : K) * c₂ * c₂)]⟩,
       ⟨1, 0, [(-(3 : K))]⟩,
       ⟨2, 0, [(((1 : K)) / ((2 : K) * c₂ * ((v₁ : K) + (1 : K))))]⟩,
       ⟨1, 0, [(((-(5 : K))) / ((23 : K)))]⟩,
       ⟨1, 0, [(((-(1 : K))) / ((3 : K)))]⟩,
       ⟨2, 0, [((2 : K) * (v₁ : K) * c₂ + (2 : K) * c₂)]⟩,
       ⟨⟨1, 0, [(((-(24 : K))) / ((23 : K)))]⟩, ⟨1, 0, [(-(16 : K) * (v₁ : K) * c₂ * c₂ - (16 : K) * c₂ * c₂)]⟩, ⟨1, 0, [(((4 : K)) / ((23 : K) * c₂))]⟩, ⟨1, 0, [((((8 : K) * (v₁ : K) * c₂ + (8 : K) * c₂)) / ((3 : K)))]⟩⟩,
       ⟨⟨2, 0, [(((-(23 : K))) / ((5 : K))), ((216 : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ + (432 : K) * (v₁ : K) * c₂ * c₂ + (216 : K) * c₂ * c₂)]⟩, ⟨2, -1, [(((-(23 : K) * c₂)) / ((54 : K))), ((((724 : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ + (2069 : K) * (v₁ : K) * c₂ * c₂ * c₂ + (1345 : K) * c₂ * c₂ * c₂)) / ((27 : K)))]⟩, ⟨2, 1, [((((108 : K) * (v₁ : K) + (108 : K))) / ((5 : K))), ((((1728 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ + (5184 : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ + (5184 : K) * (v₁ : K) * c₂ * c₂ + (1728 : K) * c₂ * c₂)) / ((5 : K)))]⟩, ⟨2, 0, [((2 : K) * (v₁ : K) * c₂ + (2 : K) * c₂)]⟩⟩,
       ⟨⟨1, 0, [(-(3 : K))]⟩, ⟨1, 2, [(-(9 : K) * (v₁ : K) * c₂ * c₂ - (9 : K) * c₂ * c₂)]⟩, ⟨1, 0, [(((2 : K)) / (c₂))]⟩, ⟨1, 2, [((6 : K) * (v₁ : K) * c₂ + (6 : K) * c₂)]⟩⟩⟩ := by
  dsimp (config := { zeta := true, beta := true, iota := true, proj := true }) only [B1StepStgCond]
  try generalize h__d3 : (((72 : K) * c₂ * s * (v₁ : K)) + ((248 : K) * c₂ * (v₁ : K)) + ((151 : K) * c₂) - ((8 : K) * s)) = d__3 at *
  try generalize h__d2 : (((248 : K) * (v₁ : K)) + (151 : K)) = d__2 at *
  try generalize h__d4 : ((c₂ * (v₁ : K)) + c₂ - s) = d__4 at *
  try generalize h__d1 : ((v₁ : K) + (1 : K)) = d__1 at *
  refine ⟨⟨by omega, by omega, by omega, by omega, by omega, by omega,
      by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
      by omega, by omega, by omega, by omega⟩,
     ⟨by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero ((by norm_num : (-4 : K) ≠ 0)) (mul_ne_zero ((by norm_num : (5 : K) ≠ 0)) hc2))⟩, by b1_jp,
      (by b1_om), by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal mul_ne_zero ((by norm_num : (4 : K) ≠ 0)) hv_nz1⟩, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (64 : K) ≠ 0)) hv_nz1) hv_nz1) hc2) hc2) hc2) ((by norm_num : (3 : K) ≠ 0)))⟩, by b1_jp,
      (by b1_om), by b1_jp⟩,
     ⟨⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-2304 : K) ≠ 0)) hc2) hc2) hc2) hv_nz1) hv_nz1) hv_nz1) ((by norm_num : (5 : K) ≠ 0))), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-2304 : K) ≠ 0)) hc2) hc2) hc2) hv_nz1) hv_nz1) hv_nz1) ((by norm_num : (5 : K) ≠ 0))), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-2304 : K) ≠ 0)) hc2) hc2) hc2) hv_nz1) hv_nz1) hv_nz1) ((by norm_num : (5 : K) ≠ 0))), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-192 : K) ≠ 0)) hc2) hv_nz1) ((by norm_num : (5 : K) ≠ 0))), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-192 : K) ≠ 0)) hc2) hv_nz1) ((by norm_num : (5 : K) ≠ 0))), by b1_om, by b1_om, by b1_eq⟩,
      by b1_jp,
      ⟨by b1_om, by b1_nz_goal mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (12 : K) ≠ 0)) hc2) hc2) hv_nz1) hv_nz1, by b1_om, by b1_om, by b1_eq⟩⟩,
     ⟨by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev⟩,
     ⟨by b1_jp, ⟨by b1_om, by b1_om, by b1_om, by b1_zto, by b1_nz_goal (by norm_num : (4 : K) ≠ 0)⟩, by b1_jp, by b1_jp,
      by b1_jp, (by b1_om), by b1_jp,
      by b1_jp, by b1_jp, (by b1_om), by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_zto, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-7776 : K) ≠ 0)) hc2) hc2) hc2) hc2) hv_nz1) hv_nz1) hv_nz1) hv_nz1) ((by norm_num : (5 : K) ≠ 0)))⟩, by b1_jp,
      (by b1_om), by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_zto, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (476928 : K) ≠ 0)) hc2) hc2) hc2) hc2) hc2) hv_nz1) hv_nz1) hv_nz1) hv_nz1) hv_nz1) ((by norm_num : (25 : K) ≠ 0)))⟩, by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp⟩,
     ⟨⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-20736 : K) ≠ 0)) hc2) hc2) hc2) hc2) hc2) hv_nz1) hv_nz1) hv_nz1) hv_nz1) hv_nz1) ((by norm_num : (5 : K) ≠ 0))), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-20736 : K) ≠ 0)) hc2) hc2) hc2) hc2) hc2) hv_nz1) hv_nz1) hv_nz1) hv_nz1) hv_nz1) ((by norm_num : (5 : K) ≠ 0))), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-20736 : K) ≠ 0)) hc2) hc2) hc2) hc2) hc2) hv_nz1) hv_nz1) hv_nz1) hv_nz1) hv_nz1) ((by norm_num : (5 : K) ≠ 0))), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero ((by norm_num : (-23 : K) ≠ 0)) ((by norm_num : (5 : K) ≠ 0))), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (by norm_num : (-3 : K) ≠ 0), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero ((by norm_num : (1 : K) ≠ 0)) (mul_ne_zero (mul_ne_zero ((by norm_num : (2 : K) ≠ 0)) hc2) hv_nz1)), by b1_om, by b1_om, by b1_eq⟩,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp⟩⟩

set_option linter.unusedVariables false in
set_option maxHeartbeats 2400000 in
private theorem c2a_neg_eq_eq_L2_cond {K : Type u} [Field K] [CharZero K]
    (v₁ v₂ v₃ : ℤ) {c₁ c₂ s : K}
    (hc1 : c₁ ≠ 0) (hc2 : c₂ ≠ 0) (hs : s ≠ 0)
    (hv1 : 0 ≤ v₁)
    (hv2 : v₂ = v₁)
    (hv3 : v₃ = -v₁ - 1)
    (hc1_eq : c₁ = -(2 : K) * c₂ * c₂ * ((v₁ : K) + (1 : K)))
    (hv_nz1 : ((v₁ : K) + (1 : K)) ≠ 0)
    (hv_nz2 : (((248 : K) * (v₁ : K)) + (151 : K)) ≠ 0)
    (hs_nz1 : (((72 : K) * c₂ * s * (v₁ : K)) + ((248 : K) * c₂ * (v₁ : K)) + ((151 : K) * c₂) - ((8 : K) * s)) ≠ 0)
    (hs_nz2 : ((c₂ * (v₁ : K)) + c₂ - s) ≠ 0) :
    B1StepStgCond ⟨.XE (.TL), .XR, .XE (.TL), .XL, .XL, .XE (.TR), .XL, .XL, .XR, .XL, .XR, .XL, .XE (.TE 1), .XL, .XE (.TR), .XE (.TE 1)⟩ (v₁) (v₁) (-v₁ - 1) (-(2 : K) * c₂ * c₂ * ((v₁ : K) + (1 : K))) c₂
      ⟨(-v₁ + v₂ - v₃), (2 * v₁ - v₃ + 2), (-2 * v₁ - 1), (v₁ - v₂)⟩ ⟨(-v₃), (2 * v₁ - v₃ + 2), (-v₁ - v₂ - 1), (v₁ - v₂)⟩ ⟨(-v₃), 0, 1, v₃⟩
      ⟨⟨2, 0, [(-(5 : K)), ((80 : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ + (160 : K) * (v₁ : K) * c₂ * c₂ + (80 : K) * c₂ * c₂)]⟩, ⟨2, -1, [(((-(5 : K) * c₂)) / ((8 : K))), ((10 : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ + (30 : K) * (v₁ : K) * c₂ * c₂ * c₂ + (20 : K) * c₂ * c₂ * c₂)]⟩, ⟨2, 1, [((16 : K) * (v₁ : K) + (16 : K))]⟩, ⟨2, 0, [((2 : K) * (v₁ : K) * c₂ + (2 : K) * c₂)]⟩⟩
      ⟨⟨2, 0, [(((-(23 : K))) / ((5 : K))), ((216 : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ + (432 : K) * (v₁ : K) * c₂ * c₂ + (216 : K) * c₂ * c₂)]⟩, ⟨2, -1, [(((-(23 : K) * c₂)) / ((54 : K))), ((((724 : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ + (2069 : K) * (v₁ : K) * c₂ * c₂ * c₂ + (1345 : K) * c₂ * c₂ * c₂)) / ((27 : K)))]⟩, ⟨2, 1, [((((108 : K) * (v₁ : K) + (108 : K))) / ((5 : K))), ((((1728 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ + (5184 : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ + (5184 : K) * (v₁ : K) * c₂ * c₂ + (1728 : K) * c₂ * c₂)) / ((5 : K)))]⟩, ⟨2, 0, [((2 : K) * (v₁ : K) * c₂ + (2 : K) * c₂)]⟩⟩
      ⟨⟨3, 0, [(-(1 : K))]⟩, ⟨3, 1, [((((6 : K) * (v₁ : K) * c₂ * c₂ + (6 : K) * c₂ * c₂)) / (s))]⟩, ⟨5, 0, [((s) / (c₂))]⟩, ⟨5, 1, [(-(6 : K) * (v₁ : K) * c₂ - (6 : K) * c₂)]⟩⟩
      ⟨(v₁ - v₃ + 1), (2 * v₁ - v₃ + 2), (-v₂), (v₁ - v₂)⟩ ⟨(-2 * v₁ + v₂ - v₃ - 1), (v₁ - v₃ + 1), (-2 * v₁ - 1), (v₁ - v₂)⟩ ⟨(-v₃), 0, 1, v₃⟩
      ⟨⟨2, 0, [(-(10 : K) * (v₁ : K) * c₂ - (10 : K) * c₂), ((160 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ + (480 : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ + (480 : K) * (v₁ : K) * c₂ * c₂ * c₂ + (160 : K) * c₂ * c₂ * c₂)]⟩,
       ⟨2, 0, [(((-(46 : K) * (v₁ : K) * c₂ - (46 : K) * c₂)) / ((5 : K))), ((432 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ + (1296 : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ + (1296 : K) * (v₁ : K) * c₂ * c₂ * c₂ + (432 : K) * c₂ * c₂ * c₂)]⟩,
       ⟨2, 1, [((6 : K) * (v₁ : K) * c₂ + (6 : K) * c₂)]⟩,
       ⟨2, 0, [(23 : K), (-(1448 : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ - (2896 : K) * (v₁ : K) * c₂ * c₂ - (1448 : K) * c₂ * c₂)]⟩,
       ⟨2, 1, [(-(16 : K) * (v₁ : K) - (16 : K)), (((-(648 : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ - (1296 : K) * (v₁ : K) * c₂ * c₂ - (648 : K) * c₂ * c₂)) / (s))]⟩,
       ⟨2, 2, [((648 : K) * (v₁ : K) * (v₁ : K) * c₂ + (1296 : K) * (v₁ : K) * c₂ + (648 : K) * c₂)]⟩,
       ⟨2, 0, [((2 : K) * (v₁ : K) * s + (2 : K) * s), ((81 : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ + (162 : K) * (v₁ : K) * c₂ * c₂ + (81 : K) * c₂ * c₂)]⟩,
       ⟨2, 1, [(-(12 : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ - (24 : K) * (v₁ : K) * c₂ * c₂ - (12 : K) * c₂ * c₂)]⟩,
       ⟨2, 0, [(-(46 : K) * (v₁ : K) * c₂ - (46 : K) * c₂), ((2896 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ + (8688 : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ + (8688 : K) * (v₁ : K) * c₂ * c₂ * c₂ + (2896 : K) * c₂ * c₂ * c₂)]⟩,
       ⟨2, 1, [((24 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ + (72 : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ + (72 : K) * (v₁ : K) * c₂ * c₂ * c₂ + (24 : K) * c₂ * c₂ * c₂)]⟩,
       ⟨2, 0, [(((-(69 : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ - (138 : K) * (v₁ : K) * c₂ * c₂ * c₂ - (69 : K) * c₂ * c₂ * c₂)) / ((2 : K))), ((2172 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ + (9240 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ + (14688 : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ + (10344 : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ + (2724 : K) * c₂ * c₂ * c₂ * c₂ * c₂)]⟩,
       ⟨2, 1, [((((276 : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ + (552 : K) * (v₁ : K) * c₂ * c₂ * c₂ + (276 : K) * c₂ * c₂ * c₂)) / (s)), (((-(17376 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ - (69504 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ - (104256 : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ - (69504 : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ - (17376 : K) * c₂ * c₂ * c₂ * c₂ * c₂)) / (s))]⟩,
       ⟨2, -1, [(((-(23 : K) * (v₁ : K) * c₂ * c₂ - (23 : K) * c₂ * c₂)) / ((27 : K))), ((((2896 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * s + (11172 : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * s + (1863 : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ + (13656 : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * s + (3726 : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ + (5380 : K) * c₂ * c₂ * c₂ * c₂ * s + (1863 : K) * c₂ * c₂ * c₂ * c₂)) / ((54 : K) * s))]⟩,
       ⟨2, 1, [((552 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ + (1656 : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ + (1656 : K) * (v₁ : K) * c₂ * c₂ * c₂ + (552 : K) * c₂ * c₂ * c₂), (-(34752 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ - (173760 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ - (347520 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ - (347520 : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ - (173760 : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ - (34752 : K) * c₂ * c₂ * c₂ * c₂ * c₂)]⟩,
       ⟨2, -1, [((((23 : K) * c₂)) / ((8 : K))), (-(181 : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ - (408 : K) * (v₁ : K) * c₂ * c₂ * c₂ - (227 : K) * c₂ * c₂ * c₂)]⟩,
       ⟨2, 0, [(-(2 : K) * (v₁ : K) * c₂ - (2 : K) * c₂)]⟩,
       ⟨2, -2, [(((1 : K)) / ((648 : K) * c₂ * ((v₁ : K) + (1 : K)) * ((v₁ : K) + (1 : K)))), (((-(4 : K) * c₂ * s - (3 : K) * c₂)) / ((48 : K) * s * ((v₁ : K) + (1 : K))))]⟩,
       ⟨2, 1, [(((-(6 : K) * (v₁ : K) * c₂ * c₂ - (6 : K) * c₂ * c₂)) / (s))]⟩,
       ⟨2, 0, [(1 : K), (((-(32 : K) * (v₁ : K) * c₂ * c₂ * s + (81 : K) * (v₁ : K) * c₂ * c₂ - (32 : K) * c₂ * c₂ * s + (81 : K) * c₂ * c₂)) / ((2 : K) * s))]⟩,
       ⟨2, 0, [(1 : K), (((-(108 : K) * (v₁ : K) * c₂ * c₂ * s - (81 : K) * (v₁ : K) * c₂ * c₂ - (108 : K) * c₂ * c₂ * s - (81 : K) * c₂ * c₂)) / ((2 : K) * s))]⟩,
       ⟨2, 0, [(1 : K), ((((81 : K) * (v₁ : K) * c₂ * c₂ + (81 : K) * c₂ * c₂)) / ((2 : K) * s))]⟩,
       ⟨2, 0, [(-(2 : K) * (v₁ : K) * c₂ * c₂ - (2 : K) * c₂ * c₂), ((((32 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * s - (81 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ + (64 : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * s - (162 : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ + (32 : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * s - (81 : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂)) / (s))]⟩,
       ⟨2, 0, [c₂, (((-(32 : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * s + (81 : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ - (32 : K) * (v₁ : K) * c₂ * c₂ * c₂ * s + (81 : K) * (v₁ : K) * c₂ * c₂ * c₂)) / ((2 : K) * s))]⟩,
       ⟨1, 0, [(1 : K)]⟩,
       ⟨2, 0, [(-(2 : K) * (v₁ : K) * c₂ * c₂ - (2 : K) * c₂ * c₂), ((((108 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * s + (81 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ + (216 : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * s + (162 : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ + (108 : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * s + (81 : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂)) / (s))]⟩,
       ⟨1, 0, [c₂]⟩,
       ⟨2, 0, [(1 : K), ((((108 : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * s + (81 : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ + (216 : K) * (v₁ : K) * c₂ * c₂ * s + (162 : K) * (v₁ : K) * c₂ * c₂ + (108 : K) * c₂ * c₂ * s + (81 : K) * c₂ * c₂)) / ((2 : K) * s))]⟩,
       ⟨1, 0, [(-(2 : K) * (v₁ : K) * c₂ * c₂ - (2 : K) * c₂ * c₂)]⟩,
       ⟨1, 0, [c₂]⟩,
       ⟨2, 0, [(1 : K), (((-(81 : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ - (162 : K) * (v₁ : K) * c₂ * c₂ - (81 : K) * c₂ * c₂)) / ((2 : K) * s))]⟩,
       ⟨2, 1, [((32 : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ + (64 : K) * (v₁ : K) * c₂ * c₂ + (32 : K) * c₂ * c₂), (((-(512 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * s + (1296 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ - (1536 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * s + (5184 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ - (1536 : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * s + (7776 : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ - (512 : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * s + (5184 : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ + (1296 : K) * c₂ * c₂ * c₂ * c₂)) / (s))]⟩,
       ⟨2, 1, [(-(16 : K) * (v₁ : K) * c₂ - (16 : K) * c₂), ((((256 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * s - (648 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ + (512 : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * s - (1944 : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ + (256 : K) * (v₁ : K) * c₂ * c₂ * c₂ * s - (1944 : K) * (v₁ : K) * c₂ * c₂ * c₂ - (648 : K) * c₂ * c₂ * c₂)) / (s))]⟩,
       ⟨2, 1, [(-(32 : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ - (64 : K) * (v₁ : K) * c₂ * c₂ - (32 : K) * c₂ * c₂), ((((512 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * s - (1296 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ + (1536 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * s - (5184 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ + (1536 : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * s - (7776 : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ + (512 : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * s - (5184 : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ - (1296 : K) * c₂ * c₂ * c₂ * c₂)) / (s))]⟩,
       ⟨2, 2, [(-(1296 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ - (3888 : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ - (3888 : K) * (v₁ : K) * c₂ * c₂ * c₂ - (1296 : K) * c₂ * c₂ * c₂), ((((69984 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ * s + (52488 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ + (279936 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ * s + (209952 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ + (419904 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ * s + (314928 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ + (279936 : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ * s + (209952 : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ + (69984 : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ * s + (52488 : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂)) / (s))]⟩,
       ⟨1, 2, [((648 : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ + (1296 : K) * (v₁ : K) * c₂ * c₂ + (648 : K) * c₂ * c₂)]⟩,
       ⟨2, 1, [(-(12 : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ - (24 : K) * (v₁ : K) * c₂ * c₂ - (12 : K) * c₂ * c₂), ((((486 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ + (1944 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ + (2916 : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ + (1944 : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ + (486 : K) * c₂ * c₂ * c₂ * c₂)) / (s))]⟩,
       ⟨1, 1, [(-(24 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * s - (72 : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * s - (72 : K) * (v₁ : K) * c₂ * c₂ * c₂ * s - (24 : K) * c₂ * c₂ * c₂ * s)]⟩,
       ⟨2, 1, [(-(12 : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ - (24 : K) * (v₁ : K) * c₂ * c₂ - (12 : K) * c₂ * c₂)]⟩,
       ⟨2, 3, [((15552 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ + (77760 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ + (155520 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ + (155520 : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ + (77760 : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ + (15552 : K) * c₂ * c₂ * c₂ * c₂ * c₂), (((-(839808 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ * s - (629856 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ - (5038848 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ * s - (3779136 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ - (12597120 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ * s - (9447840 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ - (16796160 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ * s - (12597120 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ - (12597120 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ * s - (9447840 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ - (5038848 : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ * s - (3779136 : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ - (839808 : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ * s - (629856 : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ * c₂)) / (s))]⟩,
       ⟨1, 3, [(-(31104 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ - (186624 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ - (466560 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ - (622080 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ - (466560 : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ - (186624 : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ - (31104 : K) * c₂ * c₂ * c₂ * c₂ * c₂ * c₂)]⟩,
       ⟨1, 5, [(((-(20155392 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ - (181398528 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ - (725594112 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ - (1693052928 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ - (2539579392 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ - (2539579392 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ - (1693052928 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ - (725594112 : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ - (181398528 : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ - (20155392 : K) * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ * c₂)) / (s))]⟩,
       ⟨1, 3, [(-(31104 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ - (186624 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ - (466560 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ - (622080 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ - (466560 : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ - (186624 : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ - (31104 : K) * c₂ * c₂ * c₂ * c₂ * c₂ * c₂)]⟩,
       ⟨2, 2, [(-(384 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ - (1536 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ - (2304 : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ - (1536 : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ - (384 : K) * c₂ * c₂ * c₂ * c₂), (((-(14592 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ * s - (31104 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ - (93696 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ * s - (186624 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ + (15552 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ * s - (249600 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ * s - (466560 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ + (77760 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ * s - (353280 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ * s - (622080 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ + (155520 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ * s - (280320 : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ * s - (466560 : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ + (155520 : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ * s - (118272 : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ * s - (186624 : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ + (77760 : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ * s - (20736 : K) * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ * s - (31104 : K) * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ + (15552 : K) * c₂ * c₂ * c₂ * c₂ * c₂ * s)) / (s))]⟩,
       ⟨1, 3, [(((-(15552 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ - (93312 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ + (15552 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ * s - (233280 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ + (77760 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ * s - (311040 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ + (155520 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ * s - (233280 : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ + (155520 : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ * s - (93312 : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ + (77760 : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ * s - (15552 : K) * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ + (15552 : K) * c₂ * c₂ * c₂ * c₂ * c₂ * s)) / (s))]⟩,
       ⟨1, 2, [(((-(648 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ - (1944 : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ - (1944 : K) * (v₁ : K) * c₂ * c₂ * c₂ - (648 : K) * c₂ * c₂ * c₂)) / (s))]⟩,
       ⟨1, 0, [(-(1 : K))]⟩,
       ⟨1, 0, [(((-(v₁ : K) * c₂ - c₂ + s)) / ((2 : K) * c₂ * s * ((v₁ : K) + (1 : K))))]⟩,
       ⟨1, -2, [(((-s)) / ((648 : K) * c₂ * c₂ * c₂ * ((v₁ : K) + (1 : K)) * ((v₁ : K) + (1 : K)) * ((v₁ : K) + (1 : K))))]⟩,
       ⟨1, 0, [(-(1 : K))]⟩,
       ⟨1, 0, [(((-(2 : K) * (v₁ : K) * c₂ * s - (2 : K) * c₂ * s)) / (((c₂ * (v₁ : K)) + c₂ - s)))]⟩,
       ⟨⟨1, -2, [(((-(23 : K) * s)) / ((648 : K) * c₂ * c₂ * c₂ * ((v₁ : K) + (1 : K)) * ((v₁ : K) + (1 : K)) * ((v₁ : K) + (1 : K))))]⟩, ⟨1, -1, [(((-(23 : K) * c₂)) / ((8 : K)))]⟩, ⟨1, -1, [((((2 : K) * s)) / ((81 : K) * ((v₁ : K) + (1 : K)) * ((v₁ : K) + (1 : K)) * c₂ * c₂ * c₂))]⟩, ⟨1, 0, [((2 : K) * (v₁ : K) * c₂ + (2 : K) * c₂)]⟩⟩,
       ⟨⟨1, 2, [(((-(648 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ - (1944 : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ - (1944 : K) * (v₁ : K) * c₂ * c₂ * c₂ - (648 : K) * c₂ * c₂ * c₂)) / (s))]⟩, ⟨1, 0, [((((2 : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ + (4 : K) * (v₁ : K) * c₂ * c₂ * c₂ + (2 : K) * c₂ * c₂ * c₂)) / (((c₂ * (v₁ : K)) + c₂ - s)))]⟩, ⟨1, 2, [((648 : K) * (v₁ : K) * (v₁ : K) * c₂ + (1296 : K) * (v₁ : K) * c₂ + (648 : K) * c₂)]⟩, ⟨1, 0, [(((-(2 : K) * (v₁ : K) * c₂ * s - (2 : K) * c₂ * s)) / (((c₂ * (v₁ : K)) + c₂ - s)))]⟩⟩,
       ⟨⟨1, 0, [(-(1 : K))]⟩, ⟨1, 1, [((((6 : K) * (v₁ : K) * c₂ * c₂ + (6 : K) * c₂ * c₂)) / (s))]⟩, ⟨1, 0, [(((-(v₁ : K) * c₂ - c₂ + s)) / (c₂))]⟩, ⟨1, 1, [((((6 : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ + (12 : K) * (v₁ : K) * c₂ * c₂ - (6 : K) * (v₁ : K) * c₂ * s + (6 : K) * c₂ * c₂ - (6 : K) * c₂ * s)) / (s))]⟩⟩⟩ := by
  dsimp (config := { zeta := true, beta := true, iota := true, proj := true }) only [B1StepStgCond]
  try generalize h__d3 : (((72 : K) * c₂ * s * (v₁ : K)) + ((248 : K) * c₂ * (v₁ : K)) + ((151 : K) * c₂) - ((8 : K) * s)) = d__3 at *
  try generalize h__d2 : (((248 : K) * (v₁ : K)) + (151 : K)) = d__2 at *
  try generalize h__d4 : ((c₂ * (v₁ : K)) + c₂ - s) = d__4 at *
  try generalize h__d1 : ((v₁ : K) + (1 : K)) = d__1 at *
  refine ⟨⟨by omega, by omega, by omega, by omega, by omega, by omega,
      by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
      by omega, by omega, by omega, by omega⟩,
     ⟨by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal mul_ne_zero ((by norm_num : (-16 : K) ≠ 0)) hv_nz1⟩, by b1_jp,
      (by b1_om), by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal mul_ne_zero (mul_ne_zero ((by norm_num : (2 : K) ≠ 0)) hs) hv_nz1⟩, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-23 : K) ≠ 0)) hv_nz1) hc2) hc2) ((by norm_num : (27 : K) ≠ 0)))⟩, by b1_jp,
      (by b1_om), by b1_jp⟩,
     ⟨⟨by b1_om, by b1_nz_goal mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (552 : K) ≠ 0)) hc2) hc2) hc2) hv_nz1) hv_nz1) hv_nz1, by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (552 : K) ≠ 0)) hc2) hc2) hc2) hv_nz1) hv_nz1) hv_nz1, by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (552 : K) ≠ 0)) hc2) hc2) hc2) hv_nz1) hv_nz1) hv_nz1, by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal mul_ne_zero (mul_ne_zero ((by norm_num : (-46 : K) ≠ 0)) hc2) hv_nz1, by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal mul_ne_zero (mul_ne_zero ((by norm_num : (-46 : K) ≠ 0)) hc2) hv_nz1, by b1_om, by b1_om, by b1_eq⟩,
      by b1_jp,
      ⟨by b1_om, by b1_nz_goal mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-12 : K) ≠ 0)) hc2) hc2) hv_nz1) hv_nz1, by b1_om, by b1_om, by b1_eq⟩⟩,
     ⟨by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev⟩,
     ⟨by b1_jp, (by b1_om), by b1_jp, by b1_jp,
      by b1_jp, (by b1_om), by b1_jp,
      by b1_jp, by b1_jp, (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_zto, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-20155392 : K) ≠ 0)) hc2) hc2) hc2) hc2) hc2) hc2) hc2) hc2) hc2) hv_nz1) hv_nz1) hv_nz1) hv_nz1) hv_nz1) hv_nz1) hv_nz1) hv_nz1) hv_nz1) (hs))⟩, by b1_jp,
      (by b1_om), by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-384 : K) ≠ 0)) hc2) hc2) hc2) hc2) hv_nz1) hv_nz1) hv_nz1) hv_nz1⟩, by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_zto, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-15552 : K) ≠ 0)) hv_nz1) hv_nz1) hv_nz1) hv_nz1) hv_nz1) hc2) hc2) hc2) hc2) hc2) hs_nz2) (hs))⟩, by b1_jp⟩,
     ⟨⟨by b1_om, by b1_nz_goal mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (31104 : K) ≠ 0)) hc2) hc2) hc2) hc2) hc2) hc2) hv_nz1) hv_nz1) hv_nz1) hv_nz1) hv_nz1) hv_nz1, by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (31104 : K) ≠ 0)) hc2) hc2) hc2) hc2) hc2) hc2) hv_nz1) hv_nz1) hv_nz1) hv_nz1) hv_nz1) hv_nz1, by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (31104 : K) ≠ 0)) hc2) hc2) hc2) hc2) hc2) hc2) hv_nz1) hv_nz1) hv_nz1) hv_nz1) hv_nz1) hv_nz1, by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-648 : K) ≠ 0)) hc2) hc2) hc2) hv_nz1) hv_nz1) hv_nz1) (hs)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (by norm_num : (-1 : K) ≠ 0), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero ((by norm_num : (-1 : K) ≠ 0)) hs_nz2) (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (2 : K) ≠ 0)) hc2) hs) hv_nz1)), by b1_om, by b1_om, by b1_eq⟩,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp⟩⟩

set_option linter.unusedVariables false in
set_option maxHeartbeats 2400000 in
private theorem c2a_neg_eq_eq_L3_cond {K : Type u} [Field K] [CharZero K]
    (v₁ v₂ v₃ : ℤ) {c₁ c₂ s : K}
    (hc1 : c₁ ≠ 0) (hc2 : c₂ ≠ 0) (hs : s ≠ 0)
    (hv1 : 0 ≤ v₁)
    (hv2 : v₂ = v₁)
    (hv3 : v₃ = -v₁ - 1)
    (hc1_eq : c₁ = -(2 : K) * c₂ * c₂ * ((v₁ : K) + (1 : K)))
    (hv_nz1 : ((v₁ : K) + (1 : K)) ≠ 0)
    (hv_nz2 : (((248 : K) * (v₁ : K)) + (151 : K)) ≠ 0)
    (hs_nz1 : (((72 : K) * c₂ * s * (v₁ : K)) + ((248 : K) * c₂ * (v₁ : K)) + ((151 : K) * c₂) - ((8 : K) * s)) ≠ 0)
    (hs_nz2 : ((c₂ * (v₁ : K)) + c₂ - s) ≠ 0) :
    B1StepStgCond ⟨.XE (.TL), .XR, .XE (.TL), .XL, .XL, .XE (.TR), .XL, .XE (.TE 0), .XR, .XL, .XL, .XL, .XL, .XE (.TR), .XL, .XE (.TR)⟩ (v₁) (v₁) (-v₁ - 1) (-(2 : K) * c₂ * c₂ * ((v₁ : K) + (1 : K))) c₂
      ⟨(-3 * v₁ + 2 * v₂ - 1), (-3 * v₁ + 2 * v₂ + v₃ - 1), (-3 * v₁ + v₂ + v₃ - 1), (-3 * v₁ + v₂ + 2 * v₃ - 2)⟩ ⟨(-v₃), (-3 * v₁ + 2 * v₂ + v₃ - 1), (-v₂), (-3 * v₁ + v₂ + 2 * v₃ - 2)⟩ ⟨(-v₃), 0, 1, v₃⟩
      ⟨⟨1, 1, [(1 : K)]⟩, ⟨1, 2, [(-(4 : K) * (v₁ : K) * c₂ * c₂ - (4 : K) * c₂ * c₂)]⟩, ⟨1, 1, [(((-(1 : K))) / (c₂))]⟩, ⟨1, 2, [((4 : K) * (v₁ : K) * c₂ + (4 : K) * c₂)]⟩⟩
      ⟨⟨1, 0, [(-(3 : K))]⟩, ⟨1, 2, [(-(9 : K) * (v₁ : K) * c₂ * c₂ - (9 : K) * c₂ * c₂)]⟩, ⟨1, 0, [(((2 : K)) / (c₂))]⟩, ⟨1, 2, [((6 : K) * (v₁ : K) * c₂ + (6 : K) * c₂)]⟩⟩
      ⟨⟨1, 0, [(-(1 : K))]⟩, ⟨1, 1, [((((6 : K) * (v₁ : K) * c₂ * c₂ + (6 : K) * c₂ * c₂)) / (s))]⟩, ⟨1, 0, [(((-(v₁ : K) * c₂ - c₂ + s)) / (c₂))]⟩, ⟨1, 1, [((((6 : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ + (12 : K) * (v₁ : K) * c₂ * c₂ - (6 : K) * (v₁ : K) * c₂ * s + (6 : K) * c₂ * c₂ - (6 : K) * c₂ * s)) / (s))]⟩⟩
      ⟨(-v₃), (v₁ - v₂ - v₃), (-v₂), (v₁ - 2 * v₂ - 1)⟩ ⟨(-3 * v₁ + 2 * v₂ - 1), (v₁ - v₃ + 1), (-3 * v₁ + v₂ + v₃ - 1), (v₁ - v₂)⟩ ⟨(-4 * v₁ + 3 * v₂ + v₃ - 1), (-4 * v₁ + 3 * v₂ + 2 * v₃ - 1), (-4 * v₁ + 2 * v₂ + 2 * v₃ - 1), (-4 * v₁ + 2 * v₂ + 3 * v₃ - 2)⟩
      ⟨⟨1, 3, [((4 : K) * (v₁ : K) * c₂ + (4 : K) * c₂)]⟩,
       ⟨1, 2, [(-(18 : K) * (v₁ : K) * c₂ - (18 : K) * c₂)]⟩,
       ⟨1, 1, [(((-(6 : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ - (12 : K) * (v₁ : K) * c₂ * c₂ + (6 : K) * (v₁ : K) * c₂ * s - (6 : K) * c₂ * c₂ + (6 : K) * c₂ * s)) / (s))]⟩,
       ⟨1, 1, [(-(3 : K))]⟩,
       ⟨1, 1, [(((1 : K)) / (c₂))]⟩,
       ⟨1, 2, [((((12 : K) * (v₁ : K) * (v₁ : K) * c₂ + (24 : K) * (v₁ : K) * c₂ - (12 : K) * (v₁ : K) * s + (12 : K) * c₂ - (12 : K) * s)) / (s))]⟩,
       ⟨1, 2, [(-(4 : K) * (v₁ : K) * (v₁ : K) * c₂ - (8 : K) * (v₁ : K) * c₂ + (4 : K) * (v₁ : K) * s - (4 : K) * c₂ + (4 : K) * s)]⟩,
       ⟨1, 3, [((((36 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ + (108 : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ - (36 : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * s + (108 : K) * (v₁ : K) * c₂ * c₂ * c₂ - (72 : K) * (v₁ : K) * c₂ * c₂ * s + (36 : K) * c₂ * c₂ * c₂ - (36 : K) * c₂ * c₂ * s)) / (s))]⟩,
       ⟨1, 3, [((12 : K) * (v₁ : K) * c₂ + (12 : K) * c₂)]⟩,
       ⟨1, 5, [(((-(144 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ - (576 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ + (144 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * s - (864 : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ + (432 : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * s - (576 : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ + (432 : K) * (v₁ : K) * c₂ * c₂ * c₂ * s - (144 : K) * c₂ * c₂ * c₂ * c₂ + (144 : K) * c₂ * c₂ * c₂ * s)) / (s))]⟩,
       ⟨1, 5, [((((432 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ + (1728 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ - (432 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * s + (2592 : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ - (1296 : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * s + (1728 : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ - (1296 : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * s + (432 : K) * c₂ * c₂ * c₂ * c₂ * c₂ - (432 : K) * c₂ * c₂ * c₂ * c₂ * s)) / (s))]⟩,
       ⟨1, 4, [(((-(108 : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ - (216 : K) * (v₁ : K) * c₂ * c₂ * c₂ - (108 : K) * c₂ * c₂ * c₂)) / (s))]⟩,
       ⟨1, 4, [(-(36 : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ - (72 : K) * (v₁ : K) * c₂ * c₂ * c₂ - (36 : K) * c₂ * c₂ * c₂)]⟩,
       ⟨1, 6, [((((432 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ + (1728 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ - (432 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * s + (2592 : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ - (1296 : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * s + (1728 : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ - (1296 : K) * (v₁ : K) * c₂ * c₂ * c₂ * s + (432 : K) * c₂ * c₂ * c₂ * c₂ - (432 : K) * c₂ * c₂ * c₂ * s)) / (s))]⟩,
       ⟨1, 2, [((12 : K) * (v₁ : K) * c₂ * c₂ + (12 : K) * c₂ * c₂)]⟩,
       ⟨1, 2, [(-(4 : K) * (v₁ : K) * c₂ - (4 : K) * c₂)]⟩,
       ⟨1, -2, [((s) / ((12 : K) * ((v₁ : K) + (1 : K)) * ((c₂ * (v₁ : K)) + c₂ - s)))]⟩,
       ⟨1, 1, [(((-(9 : K) * (v₁ : K) * c₂ * c₂ - (9 : K) * c₂ * c₂)) / (s))]⟩,
       ⟨1, 0, [(1 : K)]⟩,
       ⟨1, 0, [(1 : K)]⟩,
       ⟨1, 0, [(1 : K)]⟩,
       ⟨1, 0, [(-(2 : K) * (v₁ : K) * c₂ * c₂ - (2 : K) * c₂ * c₂)]⟩,
       ⟨1, 0, [c₂]⟩,
       ⟨1, 0, [(1 : K)]⟩,
       ⟨1, 0, [(-(2 : K) * (v₁ : K) * c₂ * c₂ - (2 : K) * c₂ * c₂)]⟩,
       ⟨1, 0, [c₂]⟩,
       ⟨1, 0, [(1 : K)]⟩,
       ⟨1, 0, [(-(2 : K) * (v₁ : K) * c₂ * c₂ - (2 : K) * c₂ * c₂)]⟩,
       ⟨1, 0, [c₂]⟩,
       ⟨1, 0, [(1 : K)]⟩,
       ⟨1, 1, [(-(2 : K) * (v₁ : K) * c₂ - (2 : K) * c₂)]⟩,
       ⟨1, 1, [(-(2 : K))]⟩,
       ⟨1, 3, [(-(8 : K) * (v₁ : K) * c₂ - (8 : K) * c₂)]⟩,
       ⟨1, 2, [(((-(24 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ - (72 : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ + (24 : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * s - (72 : K) * (v₁ : K) * c₂ * c₂ * c₂ + (48 : K) * (v₁ : K) * c₂ * c₂ * s - (24 : K) * c₂ * c₂ * c₂ + (24 : K) * c₂ * c₂ * s)) / (s))]⟩,
       ⟨1, 2, [((((12 : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ + (24 : K) * (v₁ : K) * c₂ * c₂ - (12 : K) * (v₁ : K) * c₂ * s + (12 : K) * c₂ * c₂ - (12 : K) * c₂ * s)) / (s))]⟩,
       ⟨1, 3, [((((36 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ + (108 : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ - (36 : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * s + (108 : K) * (v₁ : K) * c₂ * c₂ * c₂ - (72 : K) * (v₁ : K) * c₂ * c₂ * s + (36 : K) * c₂ * c₂ * c₂ - (36 : K) * c₂ * c₂ * s)) / (s))]⟩,
       ⟨1, 5, [(((-(144 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ - (720 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ + (288 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * s - (1440 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ + (1152 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * s - (144 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * s * s - (1440 : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ + (1728 : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * s - (432 : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * s * s - (720 : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ + (1152 : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * s - (432 : K) * (v₁ : K) * c₂ * c₂ * c₂ * s * s - (144 : K) * c₂ * c₂ * c₂ * c₂ * c₂ + (288 : K) * c₂ * c₂ * c₂ * c₂ * s - (144 : K) * c₂ * c₂ * c₂ * s * s)) / (s))]⟩,
       ⟨1, 3, [((((36 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ + (108 : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ - (36 : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * s + (108 : K) * (v₁ : K) * c₂ * c₂ * c₂ - (72 : K) * (v₁ : K) * c₂ * c₂ * s + (36 : K) * c₂ * c₂ * c₂ - (36 : K) * c₂ * c₂ * s)) / (s))]⟩,
       ⟨1, 7, [((((1728 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ + (12096 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ - (5184 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ * s + (36288 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ - (31104 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ * s + (5184 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ * s * s + (60480 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ - (77760 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ * s + (25920 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ * s * s - (1728 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * s * s * s + (60480 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ - (103680 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ * s + (51840 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ * s * s - (6912 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * s * s * s + (36288 : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ - (77760 : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ * s + (51840 : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ * s * s - (10368 : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * s * s * s + (12096 : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ - (31104 : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ * s + (25920 : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ * s * s - (6912 : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * s * s * s + (1728 : K) * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ - (5184 : K) * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ * s + (5184 : K) * c₂ * c₂ * c₂ * c₂ * c₂ * s * s - (1728 : K) * c₂ * c₂ * c₂ * c₂ * s * s * s)) / (s * s))]⟩,
       ⟨1, 7, [((((3456 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ + (24192 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ - (6912 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ * s + (72576 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ - (41472 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ * s + (3456 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ * s * s + (120960 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ - (103680 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ * s + (17280 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ * s * s + (120960 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ - (138240 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ * s + (34560 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ * s * s + (72576 : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ - (103680 : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ * s + (34560 : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ * s * s + (24192 : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ - (41472 : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ * s + (17280 : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ * s * s + (3456 : K) * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ - (6912 : K) * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ * s + (3456 : K) * c₂ * c₂ * c₂ * c₂ * c₂ * s * s)) / (s * s))]⟩,
       ⟨1, 8, [(((-(6912 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ - (48384 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ + (13824 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ * s - (145152 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ + (82944 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ * s - (6912 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ * s * s - (241920 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ + (207360 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ * s - (34560 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ * s * s - (241920 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ + (276480 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ * s - (69120 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ * s * s - (145152 : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ + (207360 : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ * s - (69120 : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ * s * s - (48384 : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ + (82944 : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ * s - (34560 : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ * s * s - (6912 : K) * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ + (13824 : K) * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ * s - (6912 : K) * c₂ * c₂ * c₂ * c₂ * c₂ * s * s)) / (s * s))]⟩,
       ⟨1, 8, [(((-(1152 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ - (6912 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ + (2304 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ * s - (17280 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ + (11520 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ * s - (1152 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * s * s - (23040 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ + (23040 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ * s - (4608 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * s * s - (17280 : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ + (23040 : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ * s - (6912 : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * s * s - (6912 : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ + (11520 : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ * s - (4608 : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * s * s - (1152 : K) * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ + (2304 : K) * c₂ * c₂ * c₂ * c₂ * c₂ * s - (1152 : K) * c₂ * c₂ * c₂ * c₂ * s * s)) / (s))]⟩,
       ⟨1, 7, [(((-(1728 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ - (10368 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ + (3456 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ * s - (25920 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ + (17280 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ * s - (1728 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * s * s - (34560 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ + (34560 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ * s - (6912 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * s * s - (25920 : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ + (34560 : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ * s - (10368 : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * s * s - (10368 : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ + (17280 : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ * s - (6912 : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * s * s - (1728 : K) * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ + (3456 : K) * c₂ * c₂ * c₂ * c₂ * c₂ * s - (1728 : K) * c₂ * c₂ * c₂ * c₂ * s * s)) / (s * s))]⟩,
       ⟨1, 6, [(((-(288 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ - (1152 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ + (288 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * s - (1728 : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ + (864 : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * s - (1152 : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ + (864 : K) * (v₁ : K) * c₂ * c₂ * c₂ * s - (288 : K) * c₂ * c₂ * c₂ * c₂ + (288 : K) * c₂ * c₂ * c₂ * s)) / (s))]⟩,
       ⟨1, 1, [(2 : K)]⟩,
       ⟨1, 1, [((s) / ((3 : K) * c₂ * ((v₁ : K) + (1 : K))))]⟩,
       ⟨1, -1, [((s) / ((12 : K) * ((v₁ : K) + (1 : K)) * ((v₁ : K) + (1 : K)) * c₂ * c₂ * ((c₂ * (v₁ : K)) + c₂ - s)))]⟩,
       ⟨1, -1, [(((1 : K)) / ((2 : K)))]⟩,
       ⟨1, -1, [((((3 : K) * (v₁ : K) * c₂ + (3 : K) * c₂)) / (s))]⟩,
       ⟨1, 1, [((((12 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ + (36 : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ - (12 : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * s + (36 : K) * (v₁ : K) * c₂ * c₂ * c₂ - (24 : K) * (v₁ : K) * c₂ * c₂ * s + (12 : K) * c₂ * c₂ * c₂ - (12 : K) * c₂ * c₂ * s)) / (s))]⟩,
       ⟨⟨1, 0, [(((-(3 : K))) / ((2 : K)))]⟩, ⟨1, 1, [((((36 : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ + (72 : K) * (v₁ : K) * c₂ * c₂ * c₂ + (36 : K) * c₂ * c₂ * c₂)) / (s))]⟩, ⟨1, 0, [(((1 : K)) / ((2 : K) * c₂))]⟩, ⟨1, 1, [(((-(12 : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ - (24 : K) * (v₁ : K) * c₂ * c₂ - (12 : K) * c₂ * c₂)) / (s))]⟩⟩,
       ⟨⟨1, 1, [(2 : K)]⟩, ⟨1, 0, [((2 : K) * (v₁ : K) * c₂ * c₂ + (2 : K) * c₂ * c₂)]⟩, ⟨1, 2, [((((12 : K) * (v₁ : K) * (v₁ : K) * c₂ + (24 : K) * (v₁ : K) * c₂ - (12 : K) * (v₁ : K) * s + (12 : K) * c₂ - (12 : K) * s)) / (s))]⟩, ⟨1, 1, [((((12 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ + (36 : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ - (12 : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * s + (36 : K) * (v₁ : K) * c₂ * c₂ * c₂ - (24 : K) * (v₁ : K) * c₂ * c₂ * s + (12 : K) * c₂ * c₂ * c₂ - (12 : K) * c₂ * c₂ * s)) / (s))]⟩⟩,
       ⟨⟨1, 1, [((s) / ((3 : K) * c₂ * ((v₁ : K) + (1 : K))))]⟩, ⟨1, 2, [(-(3 : K) * c₂)]⟩, ⟨1, 1, [(((-s)) / ((3 : K) * ((v₁ : K) + (1 : K)) * c₂ * c₂))]⟩, ⟨1, 2, [(3 : K)]⟩⟩⟩ := by
  dsimp (config := { zeta := true, beta := true, iota := true, proj := true }) only [B1StepStgCond]
  try generalize h__d3 : (((72 : K) * c₂ * s * (v₁ : K)) + ((248 : K) * c₂ * (v₁ : K)) + ((151 : K) * c₂) - ((8 : K) * s)) = d__3 at *
  try generalize h__d2 : (((248 : K) * (v₁ : K)) + (151 : K)) = d__2 at *
  try generalize h__d4 : ((c₂ * (v₁ : K)) + c₂ - s) = d__4 at *
  try generalize h__d1 : ((v₁ : K) + (1 : K)) = d__1 at *
  refine ⟨⟨by omega, by omega, by omega, by omega, by omega, by omega,
      by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
      by omega, by omega, by omega, by omega⟩,
     ⟨by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero ((by norm_num : (1 : K) ≠ 0)) (hc2))⟩, by b1_jp,
      (by b1_om), by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal mul_ne_zero (mul_ne_zero ((by norm_num : (-4 : K) ≠ 0)) hv_nz1) hs_nz2⟩, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-36 : K) ≠ 0)) hv_nz1) hv_nz1) hc2) hc2) hc2⟩, by b1_jp,
      (by b1_om), by b1_jp⟩,
     ⟨⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (432 : K) ≠ 0)) hv_nz1) hv_nz1) hv_nz1) hc2) hc2) hc2) hs_nz2) (hs)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (432 : K) ≠ 0)) hv_nz1) hv_nz1) hv_nz1) hc2) hc2) hc2) hs_nz2) (hs)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (432 : K) ≠ 0)) hv_nz1) hv_nz1) hv_nz1) hc2) hc2) hc2) hs_nz2) (hs)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal mul_ne_zero (mul_ne_zero ((by norm_num : (12 : K) ≠ 0)) hc2) hv_nz1, by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal mul_ne_zero (mul_ne_zero ((by norm_num : (12 : K) ≠ 0)) hc2) hv_nz1, by b1_om, by b1_om, by b1_eq⟩,
      by b1_jp,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (36 : K) ≠ 0)) hv_nz1) hv_nz1) hc2) hc2) hs_nz2) (hs)), by b1_om, by b1_om, by b1_eq⟩⟩,
     ⟨by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev⟩,
     ⟨by b1_jp, ⟨by b1_om, by b1_om, by b1_om, by b1_zto, by b1_nz_goal (by norm_num : (-2 : K) ≠ 0)⟩, by b1_jp, by b1_jp,
      by b1_jp, (by b1_om), by b1_jp,
      by b1_jp, by b1_jp, (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-1152 : K) ≠ 0)) hv_nz1) hv_nz1) hv_nz1) hv_nz1) hc2) hc2) hc2) hc2) hs_nz2) hs_nz2) (hs))⟩, by b1_jp,
      (by b1_om), by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-288 : K) ≠ 0)) hv_nz1) hv_nz1) hv_nz1) hc2) hc2) hc2) hs_nz2) (hs))⟩, by b1_jp⟩,
     ⟨⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-3456 : K) ≠ 0)) hv_nz1) hv_nz1) hv_nz1) hv_nz1) hv_nz1) hc2) hc2) hc2) hc2) hc2) hs_nz2) hs_nz2) (mul_ne_zero (hs) hs)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-3456 : K) ≠ 0)) hv_nz1) hv_nz1) hv_nz1) hv_nz1) hv_nz1) hc2) hc2) hc2) hc2) hc2) hs_nz2) hs_nz2) (mul_ne_zero (hs) hs)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-3456 : K) ≠ 0)) hv_nz1) hv_nz1) hv_nz1) hv_nz1) hv_nz1) hc2) hc2) hc2) hc2) hc2) hs_nz2) hs_nz2) (mul_ne_zero (hs) hs)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (by norm_num : (2 : K) ≠ 0), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (hs) (mul_ne_zero (mul_ne_zero ((by norm_num : (3 : K) ≠ 0)) hc2) hv_nz1)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (hs) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (12 : K) ≠ 0)) hv_nz1) hv_nz1) hc2) hc2) hs_nz2)), by b1_om, by b1_om, by b1_eq⟩,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp⟩⟩

set_option linter.unusedVariables false in
set_option maxHeartbeats 2400000 in
private theorem c2a_neg_eq_eq_R0_cond {K : Type u} [Field K] [CharZero K]
    (v₁ v₂ v₃ : ℤ) {c₁ c₂ s : K}
    (hc1 : c₁ ≠ 0) (hc2 : c₂ ≠ 0) (hs : s ≠ 0)
    (hv1 : 0 ≤ v₁)
    (hv2 : v₂ = v₁)
    (hv3 : v₃ = -v₁ - 1)
    (hc1_eq : c₁ = -(2 : K) * c₂ * c₂ * ((v₁ : K) + (1 : K)))
    (hv_nz1 : ((v₁ : K) + (1 : K)) ≠ 0)
    (hv_nz2 : (((248 : K) * (v₁ : K)) + (151 : K)) ≠ 0)
    (hs_nz1 : (((72 : K) * c₂ * s * (v₁ : K)) + ((248 : K) * c₂ * (v₁ : K)) + ((151 : K) * c₂) - ((8 : K) * s)) ≠ 0)
    (hs_nz2 : ((c₂ * (v₁ : K)) + c₂ - s) ≠ 0) :
    B1StepStgCond ⟨.XE (.TL), .XR, .XE (.TL), .XL, .XL, .XE (.TR), .XL, .XE (.TE 0), .XE (.TL), .XL, .XL, .XL, .XL, .XE (.TE 0), .XL, .XE (.TE 0)⟩ (v₁) (v₁) (-v₁ - 1) (-(2 : K) * c₂ * c₂ * ((v₁ : K) + (1 : K))) c₂
      ⟨(-v₃), 0, (-v₁), (-v₁ + v₃ - 1)⟩ ⟨(-v₃), 0, (-v₁), (-v₁ + v₃ - 1)⟩ ⟨(-v₃), 0, 1, v₃⟩
      ⟨⟨3, 0, [(-(2 : K))]⟩, ⟨3, 1, [((8 : K) * (v₁ : K) * c₂ * c₂ + (8 : K) * c₂ * c₂)]⟩, ⟨5, 0, [(((1 : K)) / (c₂))]⟩, ⟨5, 1, [(-(4 : K) * (v₁ : K) * c₂ - (4 : K) * c₂)]⟩⟩
      ⟨⟨3, 0, [(-(2 : K))]⟩, ⟨3, 1, [((12 : K) * (v₁ : K) * c₂ * c₂ + (12 : K) * c₂ * c₂)]⟩, ⟨5, 0, [(((1 : K)) / (c₂))]⟩, ⟨5, 1, [(-(6 : K) * (v₁ : K) * c₂ - (6 : K) * c₂)]⟩⟩
      ⟨⟨3, 0, [(-(1 : K))]⟩, ⟨3, 1, [((((6 : K) * (v₁ : K) * c₂ * c₂ + (6 : K) * c₂ * c₂)) / (s))]⟩, ⟨5, 0, [((s) / (c₂))]⟩, ⟨5, 1, [(-(6 : K) * (v₁ : K) * c₂ - (6 : K) * c₂)]⟩⟩
      ⟨(v₁ - v₂ - v₃), (v₁ - v₂ - v₃), (-v₂), (-v₂ - 1)⟩ ⟨(-v₁ + v₂ - v₃), (v₂ - v₃ + 1), (-v₁), 0⟩ ⟨(-v₁ + v₂), (-v₁ + v₂ + v₃), (-v₁ + v₃), (-v₁ + 2 * v₃ - 1)⟩
      ⟨⟨3, 1, [((8 : K) * (v₁ : K) * c₂ + (8 : K) * c₂)]⟩,
       ⟨3, 1, [((12 : K) * (v₁ : K) * c₂ + (12 : K) * c₂)]⟩,
       ⟨3, 1, [((6 : K) * (v₁ : K) * c₂ + (6 : K) * c₂)]⟩,
       ⟨3, 0, [(4 : K)]⟩,
       ⟨3, 0, [(((-(1 : K))) / (c₂)), (((-(12 : K) * (v₁ : K) * c₂ - (12 : K) * c₂)) / (s))]⟩,
       ⟨3, 1, [((12 : K) * (v₁ : K) + (12 : K))]⟩,
       ⟨3, 1, [(-(4 : K) * (v₁ : K) * s - (4 : K) * s), (-(48 : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ - (96 : K) * (v₁ : K) * c₂ * c₂ - (48 : K) * c₂ * c₂)]⟩,
       ⟨3, 2, [((36 : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ + (72 : K) * (v₁ : K) * c₂ * c₂ + (36 : K) * c₂ * c₂)]⟩,
       ⟨3, 1, [((16 : K) * (v₁ : K) * c₂ + (16 : K) * c₂)]⟩,
       ⟨3, 3, [((144 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ + (432 : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ + (432 : K) * (v₁ : K) * c₂ * c₂ * c₂ + (144 : K) * c₂ * c₂ * c₂)]⟩,
       ⟨3, 3, [(-(576 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ - (1728 : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ - (1728 : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ - (576 : K) * c₂ * c₂ * c₂ * c₂)]⟩,
       ⟨3, 2, [(((-(144 : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ - (288 : K) * (v₁ : K) * c₂ * c₂ * c₂ - (144 : K) * c₂ * c₂ * c₂)) / (s))]⟩,
       ⟨3, 2, [(-(48 : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ - (96 : K) * (v₁ : K) * c₂ * c₂ * c₂ - (48 : K) * c₂ * c₂ * c₂), ((((576 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ + (1728 : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ + (1728 : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ + (576 : K) * c₂ * c₂ * c₂ * c₂ * c₂)) / (s))]⟩,
       ⟨3, 3, [((576 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ + (1728 : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ + (1728 : K) * (v₁ : K) * c₂ * c₂ * c₂ + (576 : K) * c₂ * c₂ * c₂)]⟩,
       ⟨3, 1, [(-(16 : K) * (v₁ : K) * c₂ * c₂ - (16 : K) * c₂ * c₂)]⟩,
       ⟨3, 1, [((4 : K) * (v₁ : K) * c₂ + (4 : K) * c₂)]⟩,
       ⟨3, -1, [(((1 : K)) / ((12 : K) * ((v₁ : K) + (1 : K)))), (((-c₂ * c₂)) / (s))]⟩,
       ⟨3, 1, [(((-(9 : K) * (v₁ : K) * c₂ * c₂ - (9 : K) * c₂ * c₂)) / (s))]⟩,
       ⟨3, 0, [(1 : K), ((((12 : K) * (v₁ : K) * c₂ * c₂ + (12 : K) * c₂ * c₂)) / (s))]⟩,
       ⟨3, 0, [(1 : K), (((-(12 : K) * (v₁ : K) * c₂ * c₂ - (12 : K) * c₂ * c₂)) / (s))]⟩,
       ⟨3, 0, [(1 : K), ((((12 : K) * (v₁ : K) * c₂ * c₂ + (12 : K) * c₂ * c₂)) / (s))]⟩,
       ⟨1, 0, [(-(2 : K) * (v₁ : K) * c₂ * c₂ - (2 : K) * c₂ * c₂)]⟩,
       ⟨3, 0, [c₂, ((((12 : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ + (12 : K) * (v₁ : K) * c₂ * c₂ * c₂)) / (s)), ((((72 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ + (72 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ - (72 : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ - (72 : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂)) / (s * s))]⟩,
       ⟨3, 0, [(1 : K), (((-(12 : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ - (24 : K) * (v₁ : K) * c₂ * c₂ - (12 : K) * c₂ * c₂)) / (s)), ((((72 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ + (360 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ + (648 : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ + (504 : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ + (144 : K) * c₂ * c₂ * c₂ * c₂)) / (s * s))]⟩,
       ⟨3, 0, [(-(2 : K) * (v₁ : K) * c₂ * c₂ - (2 : K) * c₂ * c₂), ((((24 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ + (48 : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ + (24 : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂)) / (s)), (((-(144 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ - (288 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ + (288 : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ + (144 : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ * c₂)) / (s * s))]⟩,
       ⟨2, 0, [c₂, (((-(12 : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ - (12 : K) * (v₁ : K) * c₂ * c₂ * c₂)) / (s))]⟩,
       ⟨3, 0, [(1 : K), ((((12 : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ + (24 : K) * (v₁ : K) * c₂ * c₂ + (12 : K) * c₂ * c₂)) / (s)), ((((72 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ + (360 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ + (648 : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ + (504 : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ + (144 : K) * c₂ * c₂ * c₂ * c₂)) / (s * s))]⟩,
       ⟨1, 0, [(-(2 : K) * (v₁ : K) * c₂ * c₂ - (2 : K) * c₂ * c₂)]⟩,
       ⟨3, 0, [c₂, ((((12 : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ + (12 : K) * (v₁ : K) * c₂ * c₂ * c₂)) / (s)), ((((72 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ + (72 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ - (72 : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ - (72 : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂)) / (s * s))]⟩,
       ⟨3, 0, [(1 : K), (((-(12 : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ - (24 : K) * (v₁ : K) * c₂ * c₂ - (12 : K) * c₂ * c₂)) / (s)), ((((72 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ + (360 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ + (648 : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ + (504 : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ + (144 : K) * c₂ * c₂ * c₂ * c₂)) / (s * s))]⟩,
       ⟨1, 0, [((2 : K) * (v₁ : K) * c₂ + (2 : K) * c₂)]⟩,
       ⟨3, 0, [(3 : K), (((-(60 : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ - (120 : K) * (v₁ : K) * c₂ * c₂ - (60 : K) * c₂ * c₂)) / (s)), ((((216 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ + (1224 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ + (2376 : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ + (1944 : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ + (576 : K) * c₂ * c₂ * c₂ * c₂)) / (s * s))]⟩,
       ⟨3, 1, [(-(12 : K) * (v₁ : K) * c₂ - (12 : K) * c₂), ((((240 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ + (720 : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ + (720 : K) * (v₁ : K) * c₂ * c₂ * c₂ + (240 : K) * c₂ * c₂ * c₂)) / (s)), (((-(864 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ - (5760 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ - (14400 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ - (17280 : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ - (10080 : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ - (2304 : K) * c₂ * c₂ * c₂ * c₂ * c₂)) / (s * s))]⟩,
       ⟨3, 1, [(-(24 : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ - (48 : K) * (v₁ : K) * c₂ * c₂ - (24 : K) * c₂ * c₂), ((((288 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ + (864 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ + (864 : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ + (288 : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂)) / (s)), (((-(1728 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ - (5184 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ - (3456 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ + (3456 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ + (5184 : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ + (1728 : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ * c₂)) / (s * s))]⟩,
       ⟨3, 0, [(1 : K), ((12 : K) * (v₁ : K) * c₂ + (12 : K) * c₂), (((-(144 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ - (288 : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ - (144 : K) * (v₁ : K) * c₂ * c₂ * c₂)) / (s))]⟩,
       ⟨3, 2, [((36 : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ + (72 : K) * (v₁ : K) * c₂ * c₂ + (36 : K) * c₂ * c₂), (((-(432 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ - (1728 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ - (2592 : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ - (1728 : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ - (432 : K) * c₂ * c₂ * c₂ * c₂)) / (s)), ((((2592 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ + (18144 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ + (51840 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ + (77760 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ + (64800 : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ + (28512 : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ + (5184 : K) * c₂ * c₂ * c₂ * c₂ * c₂ * c₂)) / (s * s))]⟩,
       ⟨3, 3, [(-(144 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * s - (432 : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * s - (432 : K) * (v₁ : K) * c₂ * c₂ * c₂ * s - (144 : K) * c₂ * c₂ * c₂ * s), (-(1728 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ - (8640 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ - (17280 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ - (17280 : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ - (8640 : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ - (1728 : K) * c₂ * c₂ * c₂ * c₂ * c₂), (((-(10368 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ - (62208 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ - (155520 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ - (207360 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ - (155520 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ - (62208 : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ - (10368 : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ * c₂)) / (s))]⟩,
       ⟨1, 2, [((36 : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ + (72 : K) * (v₁ : K) * c₂ * c₂ + (36 : K) * c₂ * c₂)]⟩,
       ⟨3, 3, [((144 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * s + (432 : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * s + (432 : K) * (v₁ : K) * c₂ * c₂ * c₂ * s + (144 : K) * c₂ * c₂ * c₂ * s), ((1728 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ + (8640 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ + (1728 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * s + (17280 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ + (6912 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * s + (17280 : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ + (10368 : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * s + (8640 : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ + (6912 : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * s + (1728 : K) * c₂ * c₂ * c₂ * c₂ * c₂ + (1728 : K) * c₂ * c₂ * c₂ * c₂ * s), ((((10368 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ + (62208 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ + (155520 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ + (20736 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ * s + (207360 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ + (103680 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ * s + (155520 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ + (207360 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ * s + (62208 : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ + (207360 : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ * s + (10368 : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ + (103680 : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ * s + (20736 : K) * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ * s)) / (s))]⟩,
       ⟨3, 4, [(-(3456 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ - (17280 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ - (34560 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ - (34560 : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ - (17280 : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ - (3456 : K) * c₂ * c₂ * c₂ * c₂ * c₂), ((((82944 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ + (539136 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ + (1492992 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ + (2280960 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ + (2073600 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ + (1119744 : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ + (331776 : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ + (41472 : K) * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ * c₂)) / (s)), (((-(995328 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ - (7962624 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ - (28366848 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ - (59222016 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ - (80123904 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ - (73156608 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ - (45287424 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ - (18413568 : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ - (4478976 : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ - (497664 : K) * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ * c₂)) / (s * s))]⟩,
       ⟨2, 4, [(-(10368 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ - (51840 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ - (103680 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ - (103680 : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ - (51840 : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ - (10368 : K) * c₂ * c₂ * c₂ * c₂ * c₂), ((((456192 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ + (3068928 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ + (8833536 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ + (14100480 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ + (13478400 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ + (7713792 : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ + (2446848 : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ + (331776 : K) * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ * c₂)) / (s))]⟩,
       ⟨3, 4, [(-(1152 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * s - (4608 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * s - (6912 : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * s - (4608 : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * s - (1152 : K) * c₂ * c₂ * c₂ * c₂ * s), ((6912 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ * s + (34560 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ * s + (69120 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ * s + (69120 : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ * s + (34560 : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ * s + (6912 : K) * c₂ * c₂ * c₂ * c₂ * c₂ * s), ((((248832 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ + (1741824 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ + (5225472 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ + (82944 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ * s + (8709120 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ + (497664 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ * s + (8709120 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ + (1244160 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ * s + (5225472 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ + (1658880 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ * s + (1741824 : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ + (1244160 : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ * s + (248832 : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ + (497664 : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ * s + (82944 : K) * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ * s)) / (s))]⟩,
       ⟨3, 3, [((144 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ + (432 : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ + (432 : K) * (v₁ : K) * c₂ * c₂ * c₂ + (144 : K) * c₂ * c₂ * c₂), (((-(1728 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ - (8640 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ + (1728 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * s - (17280 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ + (6912 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * s - (17280 : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ + (10368 : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * s - (8640 : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ + (6912 : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * s - (1728 : K) * c₂ * c₂ * c₂ * c₂ * c₂ + (1728 : K) * c₂ * c₂ * c₂ * c₂ * s)) / (s)), ((((10368 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ + (82944 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ - (41472 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ * s + (279936 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ - (228096 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ * s + (518400 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ - (518400 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ * s + (570240 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ - (622080 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ * s + (373248 : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ - (414720 : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ * s + (134784 : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ - (145152 : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ * s + (20736 : K) * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ - (20736 : K) * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ * s)) / (s * s))]⟩,
       ⟨3, 3, [(-(288 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ - (864 : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ - (864 : K) * (v₁ : K) * c₂ * c₂ * c₂ - (288 : K) * c₂ * c₂ * c₂), ((((6912 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ + (34560 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ + (1728 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * s + (69120 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ + (6912 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * s + (69120 : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ + (10368 : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * s + (34560 : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ + (6912 : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * s + (6912 : K) * c₂ * c₂ * c₂ * c₂ * c₂ + (1728 : K) * c₂ * c₂ * c₂ * c₂ * s)) / (s)), (((-(20736 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ - (248832 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ - (41472 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ * s - (1057536 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ - (228096 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ * s - (2280960 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ - (518400 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ * s - (2799360 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ - (622080 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ * s - (1990656 : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ - (414720 : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ * s - (767232 : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ - (145152 : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ * s - (124416 : K) * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ - (20736 : K) * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ * s)) / (s * s))]⟩,
       ⟨2, 0, [(-(3 : K)), ((((60 : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ + (120 : K) * (v₁ : K) * c₂ * c₂ + (60 : K) * c₂ * c₂)) / (s))]⟩,
       ⟨3, 0, [(((-s)) / ((3 : K) * c₂ * ((v₁ : K) + (1 : K)))), (-(8 : K) * (v₁ : K) * c₂ - (4 : K) * c₂ + (2 : K) * s), (((-(24 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ - (48 : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ + (48 : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * s - (24 : K) * (v₁ : K) * c₂ * c₂ * c₂ + (96 : K) * (v₁ : K) * c₂ * c₂ * s + (48 : K) * c₂ * c₂ * s)) / (s))]⟩,
       ⟨3, -1, [(((-(1 : K))) / ((12 : K) * c₂ * c₂ * ((v₁ : K) + (1 : K)) * ((v₁ : K) + (1 : K)))), ((((2 : K) * c₂ + s)) / ((2 : K) * c₂ * s * ((v₁ : K) + (1 : K)))), ((((18 : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ + (6 : K) * (v₁ : K) * c₂ * c₂ - (12 : K) * c₂ * c₂)) / (s * s))]⟩,
       ⟨1, 0, [(((-(1 : K))) / ((3 : K)))]⟩,
       ⟨1, 0, [(((-(3 : K) * (v₁ : K) * c₂ - (3 : K) * c₂)) / (s))]⟩,
       ⟨2, 1, [(-(12 : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ - (24 : K) * (v₁ : K) * c₂ * c₂ - (12 : K) * c₂ * c₂), (((-(144 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ - (72 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * s - (432 : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ - (216 : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * s - (432 : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ - (216 : K) * (v₁ : K) * c₂ * c₂ * c₂ * s - (144 : K) * c₂ * c₂ * c₂ * c₂ - (72 : K) * c₂ * c₂ * c₂ * s)) / (s))]⟩,
       ⟨⟨1, 0, [(((-(4 : K))) / ((3 : K)))]⟩, ⟨1, 1, [((((48 : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ + (96 : K) * (v₁ : K) * c₂ * c₂ * c₂ + (48 : K) * c₂ * c₂ * c₂)) / (s))]⟩, ⟨1, 0, [(((1 : K)) / ((3 : K) * c₂))]⟩, ⟨1, 1, [(((-(12 : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ - (24 : K) * (v₁ : K) * c₂ * c₂ - (12 : K) * c₂ * c₂)) / (s))]⟩⟩,
       ⟨⟨2, 0, [(-(3 : K)), ((((60 : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ + (120 : K) * (v₁ : K) * c₂ * c₂ + (60 : K) * c₂ * c₂)) / (s))]⟩, ⟨2, 0, [((3 : K) * (v₁ : K) * c₂ * c₂ + (3 : K) * c₂ * c₂), (((-(60 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ - (180 : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ + (18 : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * s - (180 : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ + (36 : K) * (v₁ : K) * c₂ * c₂ * c₂ * s - (60 : K) * c₂ * c₂ * c₂ * c₂ + (18 : K) * c₂ * c₂ * c₂ * s)) / (s))]⟩, ⟨2, 1, [((12 : K) * (v₁ : K) + (12 : K))]⟩, ⟨2, 1, [(-(12 : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ - (24 : K) * (v₁ : K) * c₂ * c₂ - (12 : K) * c₂ * c₂), (((-(144 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ - (72 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * s - (432 : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ - (216 : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * s - (432 : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ - (216 : K) * (v₁ : K) * c₂ * c₂ * c₂ * s - (144 : K) * c₂ * c₂ * c₂ * c₂ - (72 : K) * c₂ * c₂ * c₂ * s)) / (s))]⟩⟩,
       ⟨⟨3, 0, [(((-s)) / ((3 : K) * c₂ * ((v₁ : K) + (1 : K)))), (-(8 : K) * (v₁ : K) * c₂ - (4 : K) * c₂ + (2 : K) * s), (((-(24 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ - (48 : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ + (48 : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * s - (24 : K) * (v₁ : K) * c₂ * c₂ * c₂ + (96 : K) * (v₁ : K) * c₂ * c₂ * s + (48 : K) * c₂ * c₂ * s)) / (s))]⟩, ⟨3, 1, [((3 : K) * c₂), ((((72 : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ + (108 : K) * (v₁ : K) * c₂ * c₂ * c₂ - (18 : K) * (v₁ : K) * c₂ * c₂ * s + (36 : K) * c₂ * c₂ * c₂ - (18 : K) * c₂ * c₂ * s)) / (s)), ((((216 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ + (648 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ - (432 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * s + (648 : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ - (1296 : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * s + (216 : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ - (1296 : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * s - (432 : K) * c₂ * c₂ * c₂ * c₂ * s)) / (s * s))]⟩, ⟨3, 0, [((s) / ((3 : K) * ((v₁ : K) + (1 : K)) * c₂ * c₂)), (((-(2 : K) * s)) / (c₂)), (((-(72 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ - (96 : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ - (24 : K) * (v₁ : K) * c₂ * c₂ - (24 : K) * (v₁ : K) * c₂ * s - (24 : K) * c₂ * s)) / (s))]⟩, ⟨3, 1, [(-(3 : K)), ((((36 : K) * (v₁ : K) * c₂ * c₂ + (18 : K) * (v₁ : K) * c₂ * s + (36 : K) * c₂ * c₂ + (18 : K) * c₂ * s)) / (s)), ((((648 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ + (1512 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ + (648 : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ - (648 : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ - (432 : K) * c₂ * c₂ * c₂ * c₂)) / (s * s))]⟩⟩⟩ := by
  dsimp (config := { zeta := true, beta := true, iota := true, proj := true }) only [B1StepStgCond]
  try generalize h__d3 : (((72 : K) * c₂ * s * (v₁ : K)) + ((248 : K) * c₂ * (v₁ : K)) + ((151 : K) * c₂) - ((8 : K) * s)) = d__3 at *
  try generalize h__d2 : (((248 : K) * (v₁ : K)) + (151 : K)) = d__2 at *
  try generalize h__d4 : ((c₂ * (v₁ : K)) + c₂ - s) = d__4 at *
  try generalize h__d1 : ((v₁ : K) + (1 : K)) = d__1 at *
  refine ⟨⟨by omega, by omega, by omega, by omega, by omega, by omega,
      by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
      by omega, by omega, by omega, by omega⟩,
     ⟨by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero ((by norm_num : (-1 : K) ≠ 0)) (hc2))⟩, by b1_jp,
      (by b1_om), by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal mul_ne_zero (mul_ne_zero ((by norm_num : (-4 : K) ≠ 0)) hs) hv_nz1⟩, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-48 : K) ≠ 0)) hv_nz1) hv_nz1) hc2) hc2) hc2⟩, by b1_jp,
      (by b1_om), by b1_jp⟩,
     ⟨⟨by b1_om, by b1_nz_goal mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (576 : K) ≠ 0)) hc2) hc2) hc2) hv_nz1) hv_nz1) hv_nz1, by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (576 : K) ≠ 0)) hc2) hc2) hc2) hv_nz1) hv_nz1) hv_nz1, by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (576 : K) ≠ 0)) hc2) hc2) hc2) hv_nz1) hv_nz1) hv_nz1, by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal mul_ne_zero (mul_ne_zero ((by norm_num : (16 : K) ≠ 0)) hc2) hv_nz1, by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal mul_ne_zero (mul_ne_zero ((by norm_num : (16 : K) ≠ 0)) hc2) hv_nz1, by b1_om, by b1_om, by b1_eq⟩,
      by b1_jp,
      ⟨by b1_om, by b1_nz_goal mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (36 : K) ≠ 0)) hc2) hc2) hv_nz1) hv_nz1, by b1_om, by b1_om, by b1_eq⟩⟩,
     ⟨by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev⟩,
     ⟨by b1_jp, ⟨by b1_om, by b1_om, by b1_om, by b1_zto, by b1_nz_goal (by norm_num : (3 : K) ≠ 0)⟩, by b1_jp, by b1_jp,
      by b1_jp, ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (by norm_num : (1 : K) ≠ 0)⟩, by b1_jp,
      by b1_jp, by b1_jp, (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_zto, by b1_nz_goal mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-1152 : K) ≠ 0)) hs) hc2) hc2) hc2) hc2) hv_nz1) hv_nz1) hv_nz1) hv_nz1⟩, by b1_jp,
      (by b1_om), by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_zto, by b1_nz_goal mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-288 : K) ≠ 0)) hc2) hc2) hc2) hv_nz1) hv_nz1) hv_nz1⟩, by b1_jp⟩,
     ⟨⟨by b1_om, by b1_nz_goal mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (3456 : K) ≠ 0)) hc2) hc2) hc2) hc2) hc2) hv_nz1) hv_nz1) hv_nz1) hv_nz1) hv_nz1, by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (3456 : K) ≠ 0)) hc2) hc2) hc2) hc2) hc2) hv_nz1) hv_nz1) hv_nz1) hv_nz1) hv_nz1, by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (3456 : K) ≠ 0)) hc2) hc2) hc2) hc2) hc2) hv_nz1) hv_nz1) hv_nz1) hv_nz1) hv_nz1, by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (by norm_num : (-3 : K) ≠ 0), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero ((by norm_num : (-1 : K) ≠ 0)) hs) (mul_ne_zero (mul_ne_zero ((by norm_num : (3 : K) ≠ 0)) hc2) hv_nz1)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero ((by norm_num : (-1 : K) ≠ 0)) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (12 : K) ≠ 0)) hc2) hc2) hv_nz1) hv_nz1)), by b1_om, by b1_om, by b1_eq⟩,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp⟩⟩

set_option linter.unusedVariables false in
set_option maxHeartbeats 2400000 in
private theorem c2a_neg_eq_eq_R1_cond {K : Type u} [Field K] [CharZero K]
    (v₁ v₂ v₃ : ℤ) {c₁ c₂ s : K}
    (hc1 : c₁ ≠ 0) (hc2 : c₂ ≠ 0) (hs : s ≠ 0)
    (hv1 : 0 ≤ v₁)
    (hv2 : v₂ = v₁)
    (hv3 : v₃ = -v₁ - 1)
    (hc1_eq : c₁ = -(2 : K) * c₂ * c₂ * ((v₁ : K) + (1 : K)))
    (hv_nz1 : ((v₁ : K) + (1 : K)) ≠ 0)
    (hv_nz2 : (((248 : K) * (v₁ : K)) + (151 : K)) ≠ 0)
    (hs_nz1 : (((72 : K) * c₂ * s * (v₁ : K)) + ((248 : K) * c₂ * (v₁ : K)) + ((151 : K) * c₂) - ((8 : K) * s)) ≠ 0)
    (hs_nz2 : ((c₂ * (v₁ : K)) + c₂ - s) ≠ 0) :
    B1StepStgCond ⟨.XE (.TL), .XR, .XE (.TL), .XL, .XL, .XE (.TR), .XL, .XL, .XR, .XL, .XL, .XL, .XE (.TE 1), .XL, .XL, .XL⟩ (v₁) (v₁) (-v₁ - 1) (-(2 : K) * c₂ * c₂ * ((v₁ : K) + (1 : K))) c₂
      ⟨(-v₃), 0, (-v₁), (-v₁ + v₃ - 1)⟩ ⟨(-v₃), 0, (-v₁), (-v₁ + v₃ - 1)⟩ ⟨(-v₁ + v₂), (-v₁ + v₂ + v₃), (-v₁ + v₃), (-v₁ + 2 * v₃ - 1)⟩
      ⟨⟨3, 0, [(-(3 : K))]⟩, ⟨3, 1, [((3 : K) * (v₁ : K) * c₂ * c₂ + (3 : K) * c₂ * c₂)]⟩, ⟨5, 0, [(((2 : K)) / (c₂))]⟩, ⟨5, 1, [(-(2 : K) * (v₁ : K) * c₂ - (2 : K) * c₂)]⟩⟩
      ⟨⟨3, 0, [(-(4 : K))]⟩, ⟨3, 1, [((((8 : K) * (v₁ : K) * c₂ * c₂ + (8 : K) * c₂ * c₂)) / ((3 : K)))]⟩, ⟨5, 0, [(((3 : K)) / (c₂))]⟩, ⟨5, 1, [(-(2 : K) * (v₁ : K) * c₂ - (2 : K) * c₂)]⟩⟩
      ⟨⟨3, 0, [(((-s)) / ((3 : K) * c₂ * ((v₁ : K) + (1 : K)))), (-(8 : K) * (v₁ : K) * c₂ - (4 : K) * c₂ + (2 : K) * s), (((-(24 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ - (48 : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ + (48 : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * s - (24 : K) * (v₁ : K) * c₂ * c₂ * c₂ + (96 : K) * (v₁ : K) * c₂ * c₂ * s + (48 : K) * c₂ * c₂ * s)) / (s))]⟩, ⟨3, 1, [((3 : K) * c₂), ((((72 : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ + (108 : K) * (v₁ : K) * c₂ * c₂ * c₂ - (18 : K) * (v₁ : K) * c₂ * c₂ * s + (36 : K) * c₂ * c₂ * c₂ - (18 : K) * c₂ * c₂ * s)) / (s)), ((((216 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ + (648 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ - (432 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * s + (648 : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ - (1296 : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * s + (216 : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ - (1296 : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * s - (432 : K) * c₂ * c₂ * c₂ * c₂ * s)) / (s * s))]⟩, ⟨3, 0, [((s) / ((3 : K) * ((v₁ : K) + (1 : K)) * c₂ * c₂)), (((-(2 : K) * s)) / (c₂)), (((-(72 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ - (96 : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ - (24 : K) * (v₁ : K) * c₂ * c₂ - (24 : K) * (v₁ : K) * c₂ * s - (24 : K) * c₂ * s)) / (s))]⟩, ⟨3, 1, [(-(3 : K)), ((((36 : K) * (v₁ : K) * c₂ * c₂ + (18 : K) * (v₁ : K) * c₂ * s + (36 : K) * c₂ * c₂ + (18 : K) * c₂ * s)) / (s)), ((((648 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ + (1512 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ + (648 : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ - (648 : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ - (432 : K) * c₂ * c₂ * c₂ * c₂)) / (s * s))]⟩⟩
      ⟨(2 * v₁ - 2 * v₂ - 2 * v₃), (3 * v₁ - 2 * v₂ - 2 * v₃ + 1), (-v₂), (v₁ - v₂)⟩ ⟨(-2 * v₁ + 2 * v₂), (v₁ + v₂ - v₃ + 2), (-2 * v₁ + v₃ - 1), (v₁ - v₂)⟩ ⟨(-3 * v₁ + 2 * v₂ + v₃ - 1), (-3 * v₁ + 2 * v₂ + 2 * v₃ - 1), (-3 * v₁ + v₂ + 2 * v₃ - 1), (-3 * v₁ + v₂ + 3 * v₃ - 2)⟩
      ⟨⟨3, 1, [((6 : K) * (v₁ : K) * c₂ + (6 : K) * c₂)]⟩,
       ⟨3, 1, [((8 : K) * (v₁ : K) * c₂ + (8 : K) * c₂)]⟩,
       ⟨3, 1, [((s) / (c₂ * ((v₁ : K) + (1 : K)))), ((24 : K) * (v₁ : K) * c₂ - (12 : K) * s), (((-(144 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ - (432 : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ - (288 : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * s - (288 : K) * (v₁ : K) * c₂ * c₂ * c₂ - (432 : K) * (v₁ : K) * c₂ * c₂ * s + (36 : K) * (v₁ : K) * c₂ * s * s - (144 : K) * c₂ * c₂ * s + (36 : K) * c₂ * s * s)) / (s))]⟩,
       ⟨3, 0, [(12 : K)]⟩,
       ⟨3, 0, [(((-(2 : K) * s)) / ((3 : K) * ((v₁ : K) + (1 : K)) * c₂ * c₂)), (((-(16 : K) * (v₁ : K) * c₂ - (35 : K) * c₂ + (4 : K) * s)) / (c₂)), (((-(48 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ - (744 : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ + (96 : K) * (v₁ : K) * (v₁ : K) * c₂ * s - (1020 : K) * (v₁ : K) * c₂ * c₂ + (354 : K) * (v₁ : K) * c₂ * s - (324 : K) * c₂ * c₂ + (258 : K) * c₂ * s)) / (s))]⟩,
       ⟨3, 1, [(((27 : K)) / (c₂)), (((-(324 : K) * (v₁ : K) * c₂ - (162 : K) * (v₁ : K) * s - (324 : K) * c₂ - (162 : K) * s)) / (s)), (((-(5832 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ - (13608 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ - (5832 : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ + (5832 : K) * (v₁ : K) * c₂ * c₂ * c₂ + (3888 : K) * c₂ * c₂ * c₂)) / (s * s))]⟩,
       ⟨3, 1, [(((-(2 : K) * s)) / ((3 : K) * c₂)), (-(27 : K) * (v₁ : K) * c₂ + (4 : K) * (v₁ : K) * s - (27 : K) * c₂ + (4 : K) * s), ((((144 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ + (336 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ + (564 : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ + (210 : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * s + (696 : K) * (v₁ : K) * c₂ * c₂ * c₂ + (420 : K) * (v₁ : K) * c₂ * c₂ * s + (324 : K) * c₂ * c₂ * c₂ + (210 : K) * c₂ * c₂ * s)) / (s))]⟩,
       ⟨3, 2, [((6 : K) * (v₁ : K) * c₂ + (6 : K) * c₂), (((-(72 : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ - (36 : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * s - (144 : K) * (v₁ : K) * c₂ * c₂ * c₂ - (72 : K) * (v₁ : K) * c₂ * c₂ * s - (72 : K) * c₂ * c₂ * c₂ - (36 : K) * c₂ * c₂ * s)) / (s)), (((-(1296 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ - (4320 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ - (4320 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ + (2160 : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ + (864 : K) * c₂ * c₂ * c₂ * c₂ * c₂)) / (s * s))]⟩,
       ⟨3, 1, [((8 : K) * s), ((192 : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ + (288 : K) * (v₁ : K) * c₂ * c₂ - (48 : K) * (v₁ : K) * c₂ * s + (96 : K) * c₂ * c₂ - (48 : K) * c₂ * s), ((((576 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ + (1728 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ - (1152 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * s + (1728 : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ - (3456 : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * s + (576 : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ - (3456 : K) * (v₁ : K) * c₂ * c₂ * c₂ * s - (1152 : K) * c₂ * c₂ * c₂ * s)) / (s))]⟩,
       ⟨3, 3, [((4 : K) * (v₁ : K) * c₂ * s + (4 : K) * c₂ * s), ((96 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ + (192 : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ - (48 : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * s + (96 : K) * (v₁ : K) * c₂ * c₂ * c₂ - (96 : K) * (v₁ : K) * c₂ * c₂ * s - (48 : K) * c₂ * c₂ * s), (((-(576 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ - (2880 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ - (1152 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * s - (5184 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ - (4032 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * s + (144 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * s * s - (4032 : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ - (5184 : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * s + (432 : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * s * s - (1152 : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ - (2880 : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * s + (432 : K) * (v₁ : K) * c₂ * c₂ * c₂ * s * s - (576 : K) * c₂ * c₂ * c₂ * c₂ * s + (144 : K) * c₂ * c₂ * c₂ * s * s)) / (s))]⟩,
       ⟨3, 3, [(-(72 : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ - (144 : K) * (v₁ : K) * c₂ * c₂ * c₂ - (72 : K) * c₂ * c₂ * c₂), ((((864 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ + (432 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * s + (2592 : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ + (1296 : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * s + (2592 : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ + (1296 : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * s + (864 : K) * c₂ * c₂ * c₂ * c₂ * c₂ + (432 : K) * c₂ * c₂ * c₂ * c₂ * s)) / (s)), ((((15552 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ + (67392 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ + (103680 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ + (51840 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ - (25920 : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ - (36288 : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ - (10368 : K) * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ * c₂)) / (s * s))]⟩,
       ⟨3, 2, [(-(72 : K) * (v₁ : K) * c₂ * c₂ - (72 : K) * c₂ * c₂), (((-(1728 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ - (4320 : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ + (432 : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * s - (3456 : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ + (864 : K) * (v₁ : K) * c₂ * c₂ * c₂ * s - (864 : K) * c₂ * c₂ * c₂ * c₂ + (432 : K) * c₂ * c₂ * c₂ * s)) / (s)), (((-(5184 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ - (20736 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ + (10368 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ * s - (31104 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ + (41472 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ * s - (20736 : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ + (62208 : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ * s - (5184 : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ + (41472 : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ * s + (10368 : K) * c₂ * c₂ * c₂ * c₂ * c₂ * s)) / (s * s))]⟩,
       ⟨3, 2, [(((-(16 : K) * (v₁ : K) * c₂ * c₂ * s - (16 : K) * c₂ * c₂ * s)) / ((9 : K))), (((-(128 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ - (104 : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ + (32 : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * s + (176 : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ + (64 : K) * (v₁ : K) * c₂ * c₂ * c₂ * s + (152 : K) * c₂ * c₂ * c₂ * c₂ + (32 : K) * c₂ * c₂ * c₂ * s)) / ((3 : K))), (((-(128 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ + (1216 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ + (256 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ * s + (5280 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ + (592 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ * s + (7264 : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ + (240 : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ * s + (4192 : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ - (272 : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ * s + (864 : K) * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ - (176 : K) * c₂ * c₂ * c₂ * c₂ * c₂ * s)) / (s))]⟩,
       ⟨3, 3, [((48 : K) * (v₁ : K) * c₂ * s + (48 : K) * c₂ * s), ((1152 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ + (2304 : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ - (576 : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * s + (1152 : K) * (v₁ : K) * c₂ * c₂ * c₂ - (1152 : K) * (v₁ : K) * c₂ * c₂ * s - (576 : K) * c₂ * c₂ * s), (((-(6912 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ - (34560 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ - (13824 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * s - (62208 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ - (48384 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * s + (1728 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * s * s - (48384 : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ - (62208 : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * s + (5184 : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * s * s - (13824 : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ - (34560 : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * s + (5184 : K) * (v₁ : K) * c₂ * c₂ * c₂ * s * s - (6912 : K) * c₂ * c₂ * c₂ * c₂ * s + (1728 : K) * c₂ * c₂ * c₂ * s * s)) / (s))]⟩,
       ⟨3, 1, [(-(12 : K) * (v₁ : K) * c₂ * c₂ - (12 : K) * c₂ * c₂)]⟩,
       ⟨3, 1, [((((2 : K) * s)) / ((3 : K))), ((16 : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ + (24 : K) * (v₁ : K) * c₂ * c₂ - (4 : K) * (v₁ : K) * c₂ * s + (8 : K) * c₂ * c₂ - (4 : K) * c₂ * s), ((((48 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ + (144 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ - (96 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * s + (144 : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ - (288 : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * s + (48 : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ - (288 : K) * (v₁ : K) * c₂ * c₂ * c₂ * s - (96 : K) * c₂ * c₂ * c₂ * s)) / (s))]⟩,
       ⟨3, -1, [((c₂) / ((27 : K))), (((-(19 : K) * (v₁ : K) * c₂ * c₂ * c₂ + (4 : K) * (v₁ : K) * c₂ * c₂ * s - (19 : K) * c₂ * c₂ * c₂ + (4 : K) * c₂ * c₂ * s)) / ((18 : K) * s)), ((((24 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ + (56 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ - (14 : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ - (11 : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * s + (4 : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * s * s - (100 : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ - (22 : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * s + (8 : K) * (v₁ : K) * c₂ * c₂ * c₂ * s * s - (54 : K) * c₂ * c₂ * c₂ * c₂ * c₂ - (11 : K) * c₂ * c₂ * c₂ * c₂ * s + (4 : K) * c₂ * c₂ * c₂ * s * s)) / ((3 : K) * s * s))]⟩,
       ⟨3, 1, [(((-(9 : K) * (v₁ : K) * c₂ * c₂ - (9 : K) * c₂ * c₂)) / (s))]⟩,
       ⟨3, 0, [(1 : K), ((((81 : K) * (v₁ : K) * c₂ * c₂ + (81 : K) * c₂ * c₂)) / ((2 : K) * s))]⟩,
       ⟨3, 0, [(1 : K), (((-(81 : K) * (v₁ : K) * c₂ * c₂ - (81 : K) * c₂ * c₂)) / ((2 : K) * s))]⟩,
       ⟨3, 0, [(1 : K), ((((105 : K) * (v₁ : K) * c₂ * c₂ + (105 : K) * c₂ * c₂)) / ((2 : K) * s))]⟩,
       ⟨3, 0, [(-(2 : K) * (v₁ : K) * c₂ * c₂ - (2 : K) * c₂ * c₂), (((-(81 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ - (162 : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ - (81 : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂)) / (s)), (((-(6561 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ - (13122 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ + (13122 : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ + (6561 : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ * c₂)) / ((4 : K) * s * s))]⟩,
       ⟨3, 0, [c₂, ((((81 : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ + (81 : K) * (v₁ : K) * c₂ * c₂ * c₂)) / ((2 : K) * s)), ((((6561 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ + (6561 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ - (6561 : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ - (6561 : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂)) / ((8 : K) * s * s))]⟩,
       ⟨1, 0, [(1 : K)]⟩,
       ⟨3, 0, [(-(2 : K) * (v₁ : K) * c₂ * c₂ - (2 : K) * c₂ * c₂), ((((81 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ + (162 : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ + (81 : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂)) / (s)), (((-(6561 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ - (13122 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ + (13122 : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ + (6561 : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ * c₂)) / ((4 : K) * s * s))]⟩,
       ⟨3, 0, [c₂, (((-(81 : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ - (81 : K) * (v₁ : K) * c₂ * c₂ * c₂)) / ((2 : K) * s)), ((((6561 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ + (6561 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ - (6561 : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ - (6561 : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂)) / ((8 : K) * s * s))]⟩,
       ⟨1, 0, [(1 : K)]⟩,
       ⟨1, 0, [(-(2 : K) * (v₁ : K) * c₂ * c₂ - (2 : K) * c₂ * c₂)]⟩,
       ⟨3, 0, [c₂, ((((105 : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ + (105 : K) * (v₁ : K) * c₂ * c₂ * c₂)) / ((2 : K) * s)), ((((11025 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ + (11025 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ - (11025 : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ - (11025 : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂)) / ((8 : K) * s * s))]⟩,
       ⟨3, 0, [(1 : K), (((-(105 : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ - (210 : K) * (v₁ : K) * c₂ * c₂ - (105 : K) * c₂ * c₂)) / ((2 : K) * s)), ((((11025 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ + (55125 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ + (99225 : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ + (77175 : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ + (22050 : K) * c₂ * c₂ * c₂ * c₂)) / ((8 : K) * s * s))]⟩,
       ⟨3, 0, [((((4 : K) * s)) / ((3 : K))), ((86 : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ + (156 : K) * (v₁ : K) * c₂ * c₂ - (8 : K) * (v₁ : K) * c₂ * s + (70 : K) * c₂ * c₂ - (8 : K) * c₂ * s), ((((4971 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ + (16209 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ - (1032 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * s + (18801 : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ - (3096 : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * s + (8859 : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ - (3096 : K) * (v₁ : K) * c₂ * c₂ * c₂ * s + (1296 : K) * c₂ * c₂ * c₂ * c₂ - (1032 : K) * c₂ * c₂ * c₂ * s)) / ((2 : K) * s))]⟩,
       ⟨3, 0, [(((-(2 : K) * s)) / ((3 : K) * c₂ * ((v₁ : K) + (1 : K)))), (-(43 : K) * (v₁ : K) * c₂ - (35 : K) * c₂ + (4 : K) * s), (((-(4971 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ - (11238 : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ + (1032 : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * s - (7563 : K) * (v₁ : K) * c₂ * c₂ * c₂ + (2064 : K) * (v₁ : K) * c₂ * c₂ * s - (1296 : K) * c₂ * c₂ * c₂ + (1032 : K) * c₂ * c₂ * s)) / ((4 : K) * s))]⟩,
       ⟨3, 1, [((((4 : K) * s * s)) / ((9 : K) * c₂ * ((v₁ : K) + (1 : K)))), ((((118 : K) * (v₁ : K) * c₂ * s + (86 : K) * c₂ * s - (16 : K) * s * s)) / ((3 : K))), ((((3097 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ + (7058 : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ - (944 : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * s + (4953 : K) * (v₁ : K) * c₂ * c₂ * c₂ - (1760 : K) * (v₁ : K) * c₂ * c₂ * s + (32 : K) * (v₁ : K) * c₂ * s * s + (992 : K) * c₂ * c₂ * c₂ - (816 : K) * c₂ * c₂ * s + (32 : K) * c₂ * s * s)) / ((2 : K)))]⟩,
       ⟨3, 1, [(-(54 : K) * (v₁ : K) * c₂ - (54 : K) * c₂), ((((2187 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ + (5022 : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ + (324 : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * s + (3483 : K) * (v₁ : K) * c₂ * c₂ * c₂ + (648 : K) * (v₁ : K) * c₂ * c₂ * s + (648 : K) * c₂ * c₂ * c₂ + (324 : K) * c₂ * c₂ * s)) / (s)), (((-(130491 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ - (303750 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ - (52488 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * s - (159408 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ - (157464 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * s + (39366 : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ - (157464 : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * s - (5589 : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ - (52488 : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * s - (31104 : K) * c₂ * c₂ * c₂ * c₂ * c₂)) / ((4 : K) * s * s))]⟩,
       ⟨3, 1, [(27 : K), (((-(2187 : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ - (2835 : K) * (v₁ : K) * c₂ * c₂ - (324 : K) * (v₁ : K) * c₂ * s - (648 : K) * c₂ * c₂ - (324 : K) * c₂ * s)) / ((2 : K) * s)), ((((130491 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ + (173259 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ + (52488 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * s - (13851 : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ + (104976 : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * s - (25515 : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ + (52488 : K) * (v₁ : K) * c₂ * c₂ * c₂ * s + (31104 : K) * c₂ * c₂ * c₂ * c₂)) / ((8 : K) * s * s))]⟩,
       ⟨3, 2, [((6 : K) * (v₁ : K) * c₂ + (6 : K) * c₂), (((-(315 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ - (1017 : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ - (36 : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * s - (1089 : K) * (v₁ : K) * c₂ * c₂ * c₂ - (72 : K) * (v₁ : K) * c₂ * c₂ * s - (387 : K) * c₂ * c₂ * c₂ - (36 : K) * c₂ * c₂ * s)) / (s)), ((((27891 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ + (196290 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ + (7560 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * s + (506250 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ + (30240 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * s + (619920 : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ + (45360 : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * s + (366795 : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ + (30240 : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * s + (84726 : K) * c₂ * c₂ * c₂ * c₂ * c₂ + (7560 : K) * c₂ * c₂ * c₂ * c₂ * s)) / ((4 : K) * s * s))]⟩,
       ⟨3, 3, [(-(4 : K) * (v₁ : K) * c₂ * s - (4 : K) * c₂ * s), (-(210 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ - (534 : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ + (48 : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * s - (438 : K) * (v₁ : K) * c₂ * c₂ * c₂ + (96 : K) * (v₁ : K) * c₂ * c₂ * s - (114 : K) * c₂ * c₂ * c₂ + (48 : K) * c₂ * c₂ * s), (((-(7569 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ - (22500 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ + (5040 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * s - (15462 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ + (19008 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * s - (288 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * s * s + (12924 : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ + (26784 : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * s - (864 : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * s * s + (20079 : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ + (16704 : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * s - (864 : K) * (v₁ : K) * c₂ * c₂ * c₂ * s * s + (6624 : K) * c₂ * c₂ * c₂ * c₂ * c₂ + (3888 : K) * c₂ * c₂ * c₂ * c₂ * s - (288 : K) * c₂ * c₂ * c₂ * s * s)) / ((2 : K) * s))]⟩,
       ⟨1, 2, [((6 : K) * (v₁ : K) * c₂ + (6 : K) * c₂)]⟩,
       ⟨3, 4, [((108 : K) * (v₁ : K) * c₂ * s + (108 : K) * c₂ * s), ((1296 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ + (4374 : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ - (1944 : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * s + (4860 : K) * (v₁ : K) * c₂ * c₂ * c₂ - (3888 : K) * (v₁ : K) * c₂ * c₂ * s + (1782 : K) * c₂ * c₂ * c₂ - (1944 : K) * c₂ * c₂ * s), (((-(62208 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ - (425979 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ - (23328 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * s - (1015497 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ - (125388 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * s + (11664 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * s * s - (1112697 : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ - (236196 : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * s + (34992 : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * s * s - (571779 : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ - (189540 : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * s + (34992 : K) * (v₁ : K) * c₂ * c₂ * c₂ * s * s - (110808 : K) * c₂ * c₂ * c₂ * c₂ * c₂ - (55404 : K) * c₂ * c₂ * c₂ * c₂ * s + (11664 : K) * c₂ * c₂ * c₂ * s * s)) / (s))]⟩,
       ⟨2, 4, [(-(216 : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * s - (432 : K) * (v₁ : K) * c₂ * c₂ * s - (216 : K) * c₂ * c₂ * s), ((14904 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ + (58644 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ + (3888 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * s + (86508 : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ + (11664 : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * s + (56700 : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ + (11664 : K) * (v₁ : K) * c₂ * c₂ * c₂ * s + (13932 : K) * c₂ * c₂ * c₂ * c₂ + (3888 : K) * c₂ * c₂ * c₂ * s)]⟩,
       ⟨2, 5, [(-(11664 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * s - (34992 : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * s - (34992 : K) * (v₁ : K) * c₂ * c₂ * c₂ * s - (11664 : K) * c₂ * c₂ * c₂ * s), (-(419904 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ - (1635876 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ + (279936 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * s - (2344464 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ + (1119744 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * s - (1417176 : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ + (1679616 : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * s - (244944 : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ + (1119744 : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * s + (43740 : K) * c₂ * c₂ * c₂ * c₂ * c₂ + (279936 : K) * c₂ * c₂ * c₂ * c₂ * s)]⟩,
       ⟨1, 5, [((72 : K) * (v₁ : K) * c₂ * s * s + (72 : K) * c₂ * s * s)]⟩,
       ⟨2, 4, [((108 : K) * (v₁ : K) * c₂ * s + (108 : K) * c₂ * s), (-(7452 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ - (21870 : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ - (1944 : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * s - (21384 : K) * (v₁ : K) * c₂ * c₂ * c₂ - (3888 : K) * (v₁ : K) * c₂ * c₂ * s - (6966 : K) * c₂ * c₂ * c₂ - (1944 : K) * c₂ * c₂ * s)]⟩,
       ⟨2, 4, [((108 : K) * (v₁ : K) * c₂ * s + (108 : K) * c₂ * s), (-(7452 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ - (21870 : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ - (1944 : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * s - (21384 : K) * (v₁ : K) * c₂ * c₂ * c₂ - (3888 : K) * (v₁ : K) * c₂ * c₂ * s - (6966 : K) * c₂ * c₂ * c₂ - (1944 : K) * c₂ * c₂ * s)]⟩,
       ⟨2, 1, [(-(54 : K) * (v₁ : K) * c₂ - (54 : K) * c₂), (((-(11340 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ - (29241 : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ + (648 : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * s - (24462 : K) * (v₁ : K) * c₂ * c₂ * c₂ + (1296 : K) * (v₁ : K) * c₂ * c₂ * s - (6561 : K) * c₂ * c₂ * c₂ + (648 : K) * c₂ * c₂ * s)) / ((2 : K) * s))]⟩,
       ⟨1, 1, [((s) / ((3 : K) * c₂ * ((v₁ : K) + (1 : K))))]⟩,
       ⟨2, 0, [(((1 : K)) / ((2 : K) * c₂ * ((v₁ : K) + (1 : K))))]⟩,
       ⟨1, -1, [(((-(1 : K))) / ((54 : K) * c₂ * ((v₁ : K) + (1 : K))))]⟩,
       ⟨1, -1, [((((3 : K) * (v₁ : K) * c₂ + (3 : K) * c₂)) / (s))]⟩,
       ⟨2, 0, [((2 : K) * (v₁ : K) * c₂ + (2 : K) * c₂)]⟩,
       ⟨⟨1, -1, [(((-(2 : K))) / ((9 : K) * c₂ * ((v₁ : K) + (1 : K))))]⟩, ⟨1, 0, [(((-(36 : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ - (72 : K) * (v₁ : K) * c₂ * c₂ * c₂ - (36 : K) * c₂ * c₂ * c₂)) / (s))]⟩, ⟨1, -1, [((s) / ((81 : K) * ((v₁ : K) + (1 : K)) * ((v₁ : K) + (1 : K)) * c₂ * c₂ * c₂))]⟩, ⟨1, 0, [((2 : K) * (v₁ : K) * c₂ + (2 : K) * c₂)]⟩⟩,
       ⟨⟨2, 1, [(-(54 : K) * (v₁ : K) * c₂ - (54 : K) * c₂), (((-(11340 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ - (29241 : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ + (648 : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * s - (24462 : K) * (v₁ : K) * c₂ * c₂ * c₂ + (1296 : K) * (v₁ : K) * c₂ * c₂ * s - (6561 : K) * c₂ * c₂ * c₂ + (648 : K) * c₂ * c₂ * s)) / ((2 : K) * s))]⟩, ⟨2, 0, [(-(4 : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ - (8 : K) * (v₁ : K) * c₂ * c₂ * c₂ - (4 : K) * c₂ * c₂ * c₂), (((-(420 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ - (1389 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ - (1647 : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ - (807 : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ - (129 : K) * c₂ * c₂ * c₂ * c₂ * c₂)) / (s))]⟩, ⟨2, 1, [(((27 : K)) / (c₂)), (((-(324 : K) * (v₁ : K) * c₂ - (162 : K) * (v₁ : K) * s - (324 : K) * c₂ - (162 : K) * s)) / (s))]⟩, ⟨2, 0, [((2 : K) * (v₁ : K) * c₂ + (2 : K) * c₂)]⟩⟩,
       ⟨⟨1, 1, [((s) / ((3 : K) * c₂ * ((v₁ : K) + (1 : K))))]⟩, ⟨1, 2, [(-(3 : K) * c₂)]⟩, ⟨1, 1, [(((-s)) / ((3 : K) * ((v₁ : K) + (1 : K)) * c₂ * c₂))]⟩, ⟨1, 2, [(3 : K)]⟩⟩⟩ := by
  dsimp (config := { zeta := true, beta := true, iota := true, proj := true }) only [B1StepStgCond]
  try generalize h__d3 : (((72 : K) * c₂ * s * (v₁ : K)) + ((248 : K) * c₂ * (v₁ : K)) + ((151 : K) * c₂) - ((8 : K) * s)) = d__3 at *
  try generalize h__d2 : (((248 : K) * (v₁ : K)) + (151 : K)) = d__2 at *
  try generalize h__d4 : ((c₂ * (v₁ : K)) + c₂ - s) = d__4 at *
  try generalize h__d1 : ((v₁ : K) + (1 : K)) = d__1 at *
  refine ⟨⟨by omega, by omega, by omega, by omega, by omega, by omega,
      by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
      by omega, by omega, by omega, by omega⟩,
     ⟨by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero ((by norm_num : (-2 : K) ≠ 0)) hs) (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (3 : K) ≠ 0)) hv_nz1) hc2) hc2))⟩, by b1_jp,
      (by b1_om), by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero ((by norm_num : (-2 : K) ≠ 0)) hs) (mul_ne_zero ((by norm_num : (3 : K) ≠ 0)) hc2))⟩, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-16 : K) ≠ 0)) hs) hv_nz1) hc2) hc2) ((by norm_num : (9 : K) ≠ 0)))⟩, by b1_jp,
      (by b1_om), by b1_jp⟩,
     ⟨⟨by b1_om, by b1_nz_goal mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (48 : K) ≠ 0)) hc2) hs) hv_nz1, by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (48 : K) ≠ 0)) hc2) hs) hv_nz1, by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (48 : K) ≠ 0)) hc2) hs) hv_nz1, by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal mul_ne_zero ((by norm_num : (8 : K) ≠ 0)) hs, by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal mul_ne_zero ((by norm_num : (8 : K) ≠ 0)) hs, by b1_om, by b1_om, by b1_eq⟩,
      by b1_jp,
      ⟨by b1_om, by b1_nz_goal mul_ne_zero (mul_ne_zero ((by norm_num : (6 : K) ≠ 0)) hc2) hv_nz1, by b1_om, by b1_om, by b1_eq⟩⟩,
     ⟨by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev⟩,
     ⟨by b1_jp, (by b1_om), by b1_jp, by b1_jp,
      by b1_jp, (by b1_om), by b1_jp,
      by b1_jp, by b1_jp, (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_zto, by b1_nz_goal mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-11664 : K) ≠ 0)) hs) hc2) hc2) hc2) hv_nz1) hv_nz1) hv_nz1⟩, by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp⟩,
     ⟨⟨by b1_om, by b1_nz_goal mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (216 : K) ≠ 0)) hs) hc2) hc2) hv_nz1) hv_nz1, by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (216 : K) ≠ 0)) hs) hc2) hc2) hv_nz1) hv_nz1, by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (216 : K) ≠ 0)) hs) hc2) hc2) hv_nz1) hv_nz1, by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal mul_ne_zero (mul_ne_zero ((by norm_num : (-54 : K) ≠ 0)) hc2) hv_nz1, by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (hs) (mul_ne_zero (mul_ne_zero ((by norm_num : (3 : K) ≠ 0)) hc2) hv_nz1)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero ((by norm_num : (1 : K) ≠ 0)) (mul_ne_zero (mul_ne_zero ((by norm_num : (2 : K) ≠ 0)) hc2) hv_nz1)), by b1_om, by b1_om, by b1_eq⟩,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp⟩⟩

set_option linter.unusedVariables false in
set_option maxHeartbeats 2400000 in
private theorem c2a_neg_eq_eq_R2_cond {K : Type u} [Field K] [CharZero K]
    (v₁ v₂ v₃ : ℤ) {c₁ c₂ s : K}
    (hc1 : c₁ ≠ 0) (hc2 : c₂ ≠ 0) (hs : s ≠ 0)
    (hv1 : 0 ≤ v₁)
    (hv2 : v₂ = v₁)
    (hv3 : v₃ = -v₁ - 1)
    (hc1_eq : c₁ = -(2 : K) * c₂ * c₂ * ((v₁ : K) + (1 : K)))
    (hv_nz1 : ((v₁ : K) + (1 : K)) ≠ 0)
    (hv_nz2 : (((248 : K) * (v₁ : K)) + (151 : K)) ≠ 0)
    (hs_nz1 : (((72 : K) * c₂ * s * (v₁ : K)) + ((248 : K) * c₂ * (v₁ : K)) + ((151 : K) * c₂) - ((8 : K) * s)) ≠ 0)
    (hs_nz2 : ((c₂ * (v₁ : K)) + c₂ - s) ≠ 0) :
    B1StepStgCond ⟨.XE (.TL), .XR, .XE (.TL), .XL, .XL, .XE (.TR), .XL, .XR, .XR, .XR, .XE (.TR), .XL, .XL, .XE (.TE 1), .XL, .XE (.TR)⟩ (v₁) (v₁) (-v₁ - 1) (-(2 : K) * c₂ * c₂ * ((v₁ : K) + (1 : K))) c₂
      ⟨(-v₃), 0, (-v₁), (-v₁ + v₃ - 1)⟩ ⟨(-2 * v₁ + 2 * v₂), (v₁ + v₂ - v₃ + 2), (-2 * v₁ + v₃ - 1), (v₁ - v₂)⟩ ⟨(-v₁ + v₂ - v₃), (v₂ - v₃ + 1), (-v₁), 0⟩
      ⟨⟨2, 0, [(-(2 : K))]⟩, ⟨2, 1, [((4 : K) * (v₁ : K) * c₂ * c₂ + (4 : K) * c₂ * c₂)]⟩, ⟨5, 0, [(((1 : K)) / (c₂))]⟩, ⟨5, 1, [(-(2 : K) * (v₁ : K) * c₂ - (2 : K) * c₂)]⟩⟩
      ⟨⟨2, 1, [(-(54 : K) * (v₁ : K) * c₂ - (54 : K) * c₂), (((-(11340 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ - (29241 : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ + (648 : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * s - (24462 : K) * (v₁ : K) * c₂ * c₂ * c₂ + (1296 : K) * (v₁ : K) * c₂ * c₂ * s - (6561 : K) * c₂ * c₂ * c₂ + (648 : K) * c₂ * c₂ * s)) / ((2 : K) * s))]⟩, ⟨2, 0, [(-(4 : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ - (8 : K) * (v₁ : K) * c₂ * c₂ * c₂ - (4 : K) * c₂ * c₂ * c₂), (((-(420 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ - (1389 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ - (1647 : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ - (807 : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ - (129 : K) * c₂ * c₂ * c₂ * c₂ * c₂)) / (s))]⟩, ⟨2, 1, [(((27 : K)) / (c₂)), (((-(324 : K) * (v₁ : K) * c₂ - (162 : K) * (v₁ : K) * s - (324 : K) * c₂ - (162 : K) * s)) / (s))]⟩, ⟨2, 0, [((2 : K) * (v₁ : K) * c₂ + (2 : K) * c₂)]⟩⟩
      ⟨⟨2, 0, [(-(3 : K)), ((((60 : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ + (120 : K) * (v₁ : K) * c₂ * c₂ + (60 : K) * c₂ * c₂)) / (s))]⟩, ⟨2, 0, [((3 : K) * (v₁ : K) * c₂ * c₂ + (3 : K) * c₂ * c₂), (((-(60 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ - (180 : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ + (18 : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * s - (180 : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ + (36 : K) * (v₁ : K) * c₂ * c₂ * c₂ * s - (60 : K) * c₂ * c₂ * c₂ * c₂ + (18 : K) * c₂ * c₂ * c₂ * s)) / (s))]⟩, ⟨2, 1, [((12 : K) * (v₁ : K) + (12 : K))]⟩, ⟨2, 1, [(-(12 : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ - (24 : K) * (v₁ : K) * c₂ * c₂ - (12 : K) * c₂ * c₂), (((-(144 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ - (72 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * s - (432 : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ - (216 : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * s - (432 : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ - (216 : K) * (v₁ : K) * c₂ * c₂ * c₂ * s - (144 : K) * c₂ * c₂ * c₂ * c₂ - (72 : K) * c₂ * c₂ * c₂ * s)) / (s))]⟩⟩
      ⟨(-v₃), (v₁ + 1), (-v₂ - v₃), (v₁ - v₂)⟩ ⟨(-2 * v₁ + 2 * v₂), (v₁ + v₂ + 2), (-2 * v₁ - 1), (v₁ - v₂)⟩ ⟨(-3 * v₁ + 2 * v₂ - 1), (v₂ - v₃ + 1), (-3 * v₁ + v₂ + v₃ - 1), 0⟩
      ⟨⟨2, 1, [((4 : K) * (v₁ : K) * c₂ + (4 : K) * c₂)]⟩,
       ⟨2, 1, [(-(108 : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ - (216 : K) * (v₁ : K) * c₂ * c₂ - (108 : K) * c₂ * c₂), (((-(11340 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ - (40581 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ + (648 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * s - (53703 : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ + (1944 : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * s - (31023 : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ + (1944 : K) * (v₁ : K) * c₂ * c₂ * c₂ * s - (6561 : K) * c₂ * c₂ * c₂ * c₂ + (648 : K) * c₂ * c₂ * c₂ * s)) / (s))]⟩,
       ⟨2, 1, [((36 : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ + (72 : K) * (v₁ : K) * c₂ * c₂ + (36 : K) * c₂ * c₂), (((-(720 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ - (2448 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ + (216 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * s - (3024 : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ + (648 : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * s - (1584 : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ + (648 : K) * (v₁ : K) * c₂ * c₂ * c₂ * s - (288 : K) * c₂ * c₂ * c₂ * c₂ + (216 : K) * c₂ * c₂ * c₂ * s)) / (s))]⟩,
       ⟨2, 1, [((108 : K) * (v₁ : K) * c₂ + (108 : K) * c₂), ((((11340 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ + (29241 : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ - (648 : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * s + (24462 : K) * (v₁ : K) * c₂ * c₂ * c₂ - (1296 : K) * (v₁ : K) * c₂ * c₂ * s + (6561 : K) * c₂ * c₂ * c₂ - (648 : K) * c₂ * c₂ * s)) / (s))]⟩,
       ⟨2, 0, [(((-(3 : K))) / (c₂)), ((((60 : K) * (v₁ : K) * (v₁ : K) * c₂ - (162 : K) * (v₁ : K) * c₂ * s + (120 : K) * (v₁ : K) * c₂ - (162 : K) * c₂ * s + (60 : K) * c₂)) / (s))]⟩,
       ⟨2, 2, [((648 : K) * (v₁ : K) * (v₁ : K) * c₂ + (1296 : K) * (v₁ : K) * c₂ + (648 : K) * c₂)]⟩,
       ⟨2, 2, [(-(24 : K) * (v₁ : K) * (v₁ : K) * c₂ - (48 : K) * (v₁ : K) * c₂ - (24 : K) * c₂), (-(1296 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ - (3888 : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ - (3888 : K) * (v₁ : K) * c₂ * c₂ * c₂ - (1296 : K) * c₂ * c₂ * c₂)]⟩,
       ⟨2, 1, [(-(24 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ - (72 : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ - (72 : K) * (v₁ : K) * c₂ * c₂ * c₂ - (24 : K) * c₂ * c₂ * c₂), (((-(288 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ - (144 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * s - (1152 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ - (576 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * s - (1728 : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ - (864 : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * s - (1152 : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ - (576 : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * s - (288 : K) * c₂ * c₂ * c₂ * c₂ * c₂ - (144 : K) * c₂ * c₂ * c₂ * c₂ * s)) / (s))]⟩,
       ⟨2, 2, [((648 : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ + (1296 : K) * (v₁ : K) * c₂ * c₂ + (648 : K) * c₂ * c₂), ((((55080 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ + (191646 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ - (3888 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * s + (244458 : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ - (11664 : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * s + (134298 : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ - (11664 : K) * (v₁ : K) * c₂ * c₂ * c₂ * s + (26406 : K) * c₂ * c₂ * c₂ * c₂ - (3888 : K) * c₂ * c₂ * c₂ * s)) / (s))]⟩,
       ⟨2, 2, [(-(144 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ - (576 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ - (864 : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ - (576 : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ - (144 : K) * c₂ * c₂ * c₂ * c₂), ((((2880 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ + (15552 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ - (864 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ * s + (34560 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ - (4320 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ * s + (40320 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ - (8640 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ * s + (25920 : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ - (8640 : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ * s + (8640 : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ - (4320 : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ * s + (1152 : K) * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ - (864 : K) * c₂ * c₂ * c₂ * c₂ * c₂ * s)) / (s))]⟩,
       ⟨2, 3, [((5184 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ + (25920 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ + (51840 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ + (51840 : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ + (25920 : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ + (5184 : K) * c₂ * c₂ * c₂ * c₂ * c₂ * c₂), ((((544320 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ + (3643056 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ + (10427616 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ + (16543440 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ + (15707520 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ + (8922960 : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ + (2807136 : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ + (377136 : K) * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ * c₂)) / (s))]⟩,
       ⟨2, 1, [((648 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ + (1944 : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ + (1944 : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ + (648 : K) * c₂ * c₂ * c₂ * c₂), ((((55080 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ + (246726 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ + (436104 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ + (378756 : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ + (160704 : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ + (26406 : K) * c₂ * c₂ * c₂ * c₂ * c₂ * c₂)) / (s))]⟩,
       ⟨2, 1, [((24 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ + (72 : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ + (72 : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ + (24 : K) * c₂ * c₂ * c₂ * c₂), ((((2040 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ - (1296 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ * s + (8454 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ - (5184 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ * s + (13416 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ - (7776 : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ * s + (9924 : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ - (5184 : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ * s + (3216 : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ - (1296 : K) * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ * s + (294 : K) * c₂ * c₂ * c₂ * c₂ * c₂ * c₂)) / (s))]⟩,
       ⟨2, 3, [(-(15552 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ - (77760 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ - (155520 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ - (155520 : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ - (77760 : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ - (15552 : K) * c₂ * c₂ * c₂ * c₂ * c₂), (((-(1321920 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ - (8751888 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ - (24751008 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ - (38743920 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ - (36236160 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ - (20237040 : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ - (6244128 : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ - (820368 : K) * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ * c₂)) / (s))]⟩,
       ⟨2, 2, [(-(216 : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ - (432 : K) * (v₁ : K) * c₂ * c₂ * c₂ - (216 : K) * c₂ * c₂ * c₂), (((-(22680 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ - (81162 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ + (1296 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * s - (107406 : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ + (3888 : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * s - (62046 : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ + (3888 : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * s - (13122 : K) * c₂ * c₂ * c₂ * c₂ * c₂ + (1296 : K) * c₂ * c₂ * c₂ * c₂ * s)) / (s))]⟩,
       ⟨2, 1, [((6 : K) * (v₁ : K) * c₂ + (6 : K) * c₂), (((-(120 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ - (360 : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ - (360 : K) * (v₁ : K) * c₂ * c₂ * c₂ - (120 : K) * c₂ * c₂ * c₂)) / (s))]⟩,
       ⟨2, -2, [(((1 : K)) / ((648 : K) * c₂ * ((v₁ : K) + (1 : K)) * ((v₁ : K) + (1 : K)))), (((-(4 : K) * c₂ * s - (3 : K) * c₂)) / ((48 : K) * s * ((v₁ : K) + (1 : K))))]⟩,
       ⟨2, -1, [((v₁ : K) * c₂ * c₂ + c₂ * c₂), ((6 : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ + (12 : K) * (v₁ : K) * c₂ * c₂ * c₂ + (6 : K) * c₂ * c₂ * c₂)]⟩,
       ⟨2, 0, [(1 : K), ((54 : K) * (v₁ : K) * c₂ * c₂ + (54 : K) * c₂ * c₂)]⟩,
       ⟨2, 0, [(1 : K), (((-(108 : K) * (v₁ : K) * c₂ * c₂ * s - (81 : K) * (v₁ : K) * c₂ * c₂ - (108 : K) * c₂ * c₂ * s - (81 : K) * c₂ * c₂)) / ((2 : K) * s))]⟩,
       ⟨2, 0, [(1 : K), ((((54 : K) * (v₁ : K) * c₂ * c₂ * s - (12 : K) * (v₁ : K) * c₂ * c₂ + (54 : K) * c₂ * c₂ * s - (12 : K) * c₂ * c₂)) / (s))]⟩,
       ⟨1, 0, [(-(2 : K) * (v₁ : K) * c₂ * c₂ - (2 : K) * c₂ * c₂)]⟩,
       ⟨1, 0, [c₂]⟩,
       ⟨2, 0, [(1 : K), (-(54 : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ - (108 : K) * (v₁ : K) * c₂ * c₂ - (54 : K) * c₂ * c₂)]⟩,
       ⟨2, 0, [(-(2 : K) * (v₁ : K) * c₂ * c₂ - (2 : K) * c₂ * c₂), ((((108 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * s + (81 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ + (216 : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * s + (162 : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ + (108 : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * s + (81 : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂)) / (s))]⟩,
       ⟨1, 0, [c₂]⟩,
       ⟨2, 0, [(1 : K), ((((108 : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * s + (81 : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ + (216 : K) * (v₁ : K) * c₂ * c₂ * s + (162 : K) * (v₁ : K) * c₂ * c₂ + (108 : K) * c₂ * c₂ * s + (81 : K) * c₂ * c₂)) / ((2 : K) * s))]⟩,
       ⟨2, 0, [(-(2 : K) * (v₁ : K) * c₂ * c₂ - (2 : K) * c₂ * c₂), (((-(108 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * s + (24 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ - (216 : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * s + (48 : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ - (108 : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * s + (24 : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂)) / (s))]⟩,
       ⟨2, 0, [c₂, ((((54 : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * s - (12 : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ + (54 : K) * (v₁ : K) * c₂ * c₂ * c₂ * s - (12 : K) * (v₁ : K) * c₂ * c₂ * c₂)) / (s))]⟩,
       ⟨1, 0, [(1 : K)]⟩,
       ⟨1, 0, [((6 : K) * (v₁ : K) * c₂ + (6 : K) * c₂)]⟩,
       ⟨2, 1, [((108 : K) * (v₁ : K) * c₂ + (108 : K) * c₂), (((-(5832 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * s + (11340 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ - (17496 : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * s + (29241 : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ - (648 : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * s - (17496 : K) * (v₁ : K) * c₂ * c₂ * c₂ * s + (24462 : K) * (v₁ : K) * c₂ * c₂ * c₂ - (1296 : K) * (v₁ : K) * c₂ * c₂ * s - (5832 : K) * c₂ * c₂ * c₂ * s + (6561 : K) * c₂ * c₂ * c₂ - (648 : K) * c₂ * c₂ * s)) / (s))]⟩,
       ⟨2, 2, [(-(648 : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ - (1296 : K) * (v₁ : K) * c₂ * c₂ - (648 : K) * c₂ * c₂), ((((34992 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * s - (55080 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ + (139968 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * s - (191646 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ + (3888 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * s + (209952 : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * s - (244458 : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ + (11664 : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * s + (139968 : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * s - (134298 : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ + (11664 : K) * (v₁ : K) * c₂ * c₂ * c₂ * s + (34992 : K) * c₂ * c₂ * c₂ * c₂ * s - (26406 : K) * c₂ * c₂ * c₂ * c₂ + (3888 : K) * c₂ * c₂ * c₂ * s)) / (s))]⟩,
       ⟨2, 2, [(-(1296 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ - (3888 : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ - (3888 : K) * (v₁ : K) * c₂ * c₂ * c₂ - (1296 : K) * c₂ * c₂ * c₂), ((((69984 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ * s + (52488 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ + (279936 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ * s + (209952 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ + (419904 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ * s + (314928 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ + (279936 : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ * s + (209952 : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ + (69984 : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ * s + (52488 : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂)) / (s))]⟩,
       ⟨1, 2, [((648 : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ + (1296 : K) * (v₁ : K) * c₂ * c₂ + (648 : K) * c₂ * c₂)]⟩,
       ⟨1, 1, [(-(24 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ - (72 : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ - (72 : K) * (v₁ : K) * c₂ * c₂ * c₂ - (24 : K) * c₂ * c₂ * c₂)]⟩,
       ⟨2, 3, [((576 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ + (2880 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ + (5760 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ + (5760 : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ + (2880 : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ + (576 : K) * c₂ * c₂ * c₂ * c₂ * c₂), ((((31104 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ * s - (6912 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ + (217728 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ * s - (34560 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ + (3456 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ * s + (653184 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ * s - (62208 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ + (20736 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ * s + (1088640 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ * s - (34560 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ + (51840 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ * s + (1088640 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ * s + (34560 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ + (69120 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ * s + (653184 : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ * s + (62208 : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ + (51840 : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ * s + (217728 : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ * s + (34560 : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ + (20736 : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ * s + (31104 : K) * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ * s + (6912 : K) * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ + (3456 : K) * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ * s)) / (s))]⟩,
       ⟨2, 2, [((48 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ + (144 : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ + (144 : K) * (v₁ : K) * c₂ * c₂ * c₂ + (48 : K) * c₂ * c₂ * c₂), ((((2592 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ * s - (576 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ + (12960 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ * s - (2304 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ + (25920 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ * s - (3456 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ + (25920 : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ * s - (2304 : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ + (12960 : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ * s - (576 : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ + (2592 : K) * c₂ * c₂ * c₂ * c₂ * c₂ * s)) / (s))]⟩,
       ⟨2, 4, [(-(62208 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ - (373248 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ - (933120 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ - (1244160 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ - (933120 : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ - (373248 : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ - (62208 : K) * c₂ * c₂ * c₂ * c₂ * c₂ * c₂), ((((3265920 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ - (3359232 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ * s + (22861440 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ - (373248 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ * s - (23514624 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ * s + (68584320 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ - (2612736 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ * s - (70543872 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ * s + (114307200 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ - (7838208 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ * s - (117573120 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ * s + (114307200 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ - (13063680 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ * s - (117573120 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ * s + (68584320 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ - (13063680 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ * s - (70543872 : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ * s + (22861440 : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ - (7838208 : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ * s - (23514624 : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ * s + (3265920 : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ - (2612736 : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ * s - (3359232 : K) * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ * s - (373248 : K) * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ * s)) / (s))]⟩,
       ⟨1, 4, [((186624 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ + (1306368 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ + (3919104 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ + (6531840 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ + (6531840 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ + (3919104 : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ + (1306368 : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ + (186624 : K) * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ * c₂)]⟩,
       ⟨1, 5, [((20155392 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ + (161243136 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ + (564350976 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ + (1128701952 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ + (1410877440 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ + (1128701952 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ + (564350976 : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ + (161243136 : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ + (20155392 : K) * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ * c₂)]⟩,
       ⟨1, 6, [((((20155392 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ * s + (69424128 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ + (161243136 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ * s + (597663360 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ - (2239488 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ * s + (564350976 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ * s + (2282038272 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ - (17915904 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ * s + (1128701952 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ * s + (5071320576 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ - (62705664 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ * s + (1410877440 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ * s + (7226827776 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ - (125411328 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ * s + (1128701952 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ * s + (6846674688 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ - (156764160 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ * s + (564350976 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ * s + (4311014400 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ - (125411328 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ * s + (161243136 : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ * s + (1738962432 : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ - (62705664 : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ * s + (20155392 : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ * s + (407586816 : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ - (17915904 : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ * s + (42270336 : K) * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ - (2239488 : K) * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ * s)) / (s))]⟩,
       ⟨1, 4, [(-(93312 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ - (559872 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ - (1399680 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ - (1866240 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ - (1399680 : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ - (559872 : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ - (93312 : K) * c₂ * c₂ * c₂ * c₂ * c₂ * c₂)]⟩,
       ⟨1, 3, [((15552 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ + (77760 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ + (155520 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ + (155520 : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ + (77760 : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ + (15552 : K) * c₂ * c₂ * c₂ * c₂ * c₂)]⟩,
       ⟨1, 1, [(-(108 : K) * (v₁ : K) * c₂ - (108 : K) * c₂)]⟩,
       ⟨1, 2, [(((-(216 : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * s - (744 : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ - (216 : K) * (v₁ : K) * c₂ * c₂ * s - (1197 : K) * (v₁ : K) * c₂ * c₂ + (24 : K) * (v₁ : K) * c₂ * s - (453 : K) * c₂ * c₂ + (24 : K) * c₂ * s)) / ((2 : K) * s))]⟩,
       ⟨1, -1, [(((-(1 : K))) / ((12 : K) * c₂ * c₂ * ((v₁ : K) + (1 : K)) * ((v₁ : K) + (1 : K))))]⟩,
       ⟨1, -1, [(((-(1 : K))) / ((108 : K) * c₂ * ((v₁ : K) + (1 : K))))]⟩,
       ⟨1, -2, [(((-(2 : K) * s)) / ((3 : K) * ((v₁ : K) + (1 : K)) * c₂ * (((72 : K) * c₂ * s * (v₁ : K)) + ((248 : K) * c₂ * (v₁ : K)) + ((151 : K) * c₂) - ((8 : K) * s))))]⟩,
       ⟨1, 1, [(-(12 : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ - (24 : K) * (v₁ : K) * c₂ * c₂ - (12 : K) * c₂ * c₂)]⟩,
       ⟨⟨1, 0, [(-(1 : K))]⟩, ⟨1, 0, [((((144 : K) * (v₁ : K) * c₂ * c₂ * s + (144 : K) * c₂ * c₂ * s)) / ((((72 : K) * c₂ * s * (v₁ : K)) + ((248 : K) * c₂ * (v₁ : K)) + ((151 : K) * c₂) - ((8 : K) * s))))]⟩, ⟨1, -1, [(((1 : K)) / ((36 : K) * ((v₁ : K) + (1 : K)) * c₂ * c₂))]⟩, ⟨1, -1, [(((-(4 : K) * s)) / ((((72 : K) * c₂ * s * (v₁ : K)) + ((248 : K) * c₂ * (v₁ : K)) + ((151 : K) * c₂) - ((8 : K) * s))))]⟩⟩,
       ⟨⟨1, 1, [(-(108 : K) * (v₁ : K) * c₂ - (108 : K) * c₂)]⟩, ⟨1, 0, [((2 : K) * (v₁ : K) * c₂ * c₂ + (2 : K) * c₂ * c₂)]⟩, ⟨1, 2, [((648 : K) * (v₁ : K) * (v₁ : K) * c₂ + (1296 : K) * (v₁ : K) * c₂ + (648 : K) * c₂)]⟩, ⟨1, 1, [(-(12 : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ - (24 : K) * (v₁ : K) * c₂ * c₂ - (12 : K) * c₂ * c₂)]⟩⟩,
       ⟨⟨1, 2, [(((-(216 : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * s - (744 : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ - (216 : K) * (v₁ : K) * c₂ * c₂ * s - (1197 : K) * (v₁ : K) * c₂ * c₂ + (24 : K) * (v₁ : K) * c₂ * s - (453 : K) * c₂ * c₂ + (24 : K) * c₂ * s)) / ((2 : K) * s))]⟩, ⟨1, 1, [(((-(216 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * s - (744 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ - (432 : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * s - (1941 : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ + (24 : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * s - (216 : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * s - (1650 : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ + (48 : K) * (v₁ : K) * c₂ * c₂ * c₂ * s - (453 : K) * c₂ * c₂ * c₂ * c₂ + (24 : K) * c₂ * c₂ * c₂ * s)) / ((2 : K) * s))]⟩, ⟨1, 1, [(((2 : K)) / (c₂))]⟩, ⟨1, 0, [((2 : K) * (v₁ : K) * c₂ + (2 : K) * c₂)]⟩⟩⟩ := by
  dsimp (config := { zeta := true, beta := true, iota := true, proj := true }) only [B1StepStgCond]
  try generalize h__d3 : (((72 : K) * c₂ * s * (v₁ : K)) + ((248 : K) * c₂ * (v₁ : K)) + ((151 : K) * c₂) - ((8 : K) * s)) = d__3 at *
  try generalize h__d2 : (((248 : K) * (v₁ : K)) + (151 : K)) = d__2 at *
  try generalize h__d4 : ((c₂ * (v₁ : K)) + c₂ - s) = d__4 at *
  try generalize h__d1 : ((v₁ : K) + (1 : K)) = d__1 at *
  refine ⟨⟨by omega, by omega, by omega, by omega, by omega, by omega,
      by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
      by omega, by omega, by omega, by omega⟩,
     ⟨by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero ((by norm_num : (-3 : K) ≠ 0)) (hc2))⟩, by b1_jp,
      (by b1_om), by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-24 : K) ≠ 0)) hc2) hv_nz1) hv_nz1⟩, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (24 : K) ≠ 0)) hv_nz1) hv_nz1) hv_nz1) hc2) hc2) hc2) hc2⟩, by b1_jp,
      (by b1_om), by b1_jp⟩,
     ⟨⟨by b1_om, by b1_nz_goal mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-15552 : K) ≠ 0)) hc2) hc2) hc2) hc2) hc2) hv_nz1) hv_nz1) hv_nz1) hv_nz1) hv_nz1, by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-15552 : K) ≠ 0)) hc2) hc2) hc2) hc2) hc2) hv_nz1) hv_nz1) hv_nz1) hv_nz1) hv_nz1, by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-15552 : K) ≠ 0)) hc2) hc2) hc2) hc2) hc2) hv_nz1) hv_nz1) hv_nz1) hv_nz1) hv_nz1, by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (648 : K) ≠ 0)) hc2) hc2) hv_nz1) hv_nz1, by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (648 : K) ≠ 0)) hc2) hc2) hv_nz1) hv_nz1, by b1_om, by b1_om, by b1_eq⟩,
      by b1_jp,
      ⟨by b1_om, by b1_nz_goal mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-24 : K) ≠ 0)) hc2) hc2) hc2) hv_nz1) hv_nz1) hv_nz1, by b1_om, by b1_om, by b1_eq⟩⟩,
     ⟨by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev⟩,
     ⟨by b1_jp, (by b1_om), by b1_jp, by b1_jp,
      by b1_jp, (by b1_om), by b1_jp,
      by b1_jp, by b1_jp, (by b1_om), by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-62208 : K) ≠ 0)) hc2) hc2) hc2) hc2) hc2) hc2) hv_nz1) hv_nz1) hv_nz1) hv_nz1) hv_nz1) hv_nz1⟩, by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_zto, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (279936 : K) ≠ 0)) hv_nz1) hv_nz1) hv_nz1) hv_nz1) hv_nz1) hv_nz1) hv_nz1) hv_nz1) hc2) hc2) hc2) hc2) hc2) hc2) hc2) hc2) hs_nz1) (hs))⟩, by b1_jp,
      (by b1_om), by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (15552 : K) ≠ 0)) hc2) hc2) hc2) hc2) hc2) hv_nz1) hv_nz1) hv_nz1) hv_nz1) hv_nz1⟩, by b1_jp⟩,
     ⟨⟨by b1_om, by b1_nz_goal mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-186624 : K) ≠ 0)) hc2) hc2) hc2) hc2) hc2) hc2) hc2) hv_nz1) hv_nz1) hv_nz1) hv_nz1) hv_nz1) hv_nz1) hv_nz1, by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-186624 : K) ≠ 0)) hc2) hc2) hc2) hc2) hc2) hc2) hc2) hv_nz1) hv_nz1) hv_nz1) hv_nz1) hv_nz1) hv_nz1) hv_nz1, by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-186624 : K) ≠ 0)) hc2) hc2) hc2) hc2) hc2) hc2) hc2) hv_nz1) hv_nz1) hv_nz1) hv_nz1) hv_nz1) hv_nz1) hv_nz1, by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal mul_ne_zero (mul_ne_zero ((by norm_num : (-108 : K) ≠ 0)) hc2) hv_nz1, by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-3 : K) ≠ 0)) hv_nz1) hc2) hs_nz1) (mul_ne_zero ((by norm_num : (2 : K) ≠ 0)) hs)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero ((by norm_num : (-1 : K) ≠ 0)) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (12 : K) ≠ 0)) hc2) hc2) hv_nz1) hv_nz1)), by b1_om, by b1_om, by b1_eq⟩,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp⟩⟩

set_option linter.unusedVariables false in
set_option maxHeartbeats 2400000 in
private theorem c2a_neg_eq_eq_R3_cond {K : Type u} [Field K] [CharZero K]
    (v₁ v₂ v₃ : ℤ) {c₁ c₂ s : K}
    (hc1 : c₁ ≠ 0) (hc2 : c₂ ≠ 0) (hs : s ≠ 0)
    (hv1 : 0 ≤ v₁)
    (hv2 : v₂ = v₁)
    (hv3 : v₃ = -v₁ - 1)
    (hc1_eq : c₁ = -(2 : K) * c₂ * c₂ * ((v₁ : K) + (1 : K)))
    (hv_nz1 : ((v₁ : K) + (1 : K)) ≠ 0)
    (hv_nz2 : (((248 : K) * (v₁ : K)) + (151 : K)) ≠ 0)
    (hs_nz1 : (((72 : K) * c₂ * s * (v₁ : K)) + ((248 : K) * c₂ * (v₁ : K)) + ((151 : K) * c₂) - ((8 : K) * s)) ≠ 0)
    (hs_nz2 : ((c₂ * (v₁ : K)) + c₂ - s) ≠ 0) :
    B1StepStgCond ⟨.XE (.TL), .XR, .XE (.TL), .XL, .XL, .XE (.TR), .XL, .XE (.TE 0), .XE (.TE 0), .XL, .XE (.TL), .XL, .XE (.TE 0), .XL, .XL, .XL⟩ (v₁) (v₁) (-v₁ - 1) (-(2 : K) * c₂ * c₂ * ((v₁ : K) + (1 : K))) c₂
      ⟨(-v₃), (v₁ + 1), (-v₂ - v₃), (v₁ - v₂)⟩ ⟨(2 * v₁ - 2 * v₂ - 2 * v₃), (3 * v₁ - 2 * v₂ - 2 * v₃ + 1), (-v₂), (v₁ - v₂)⟩ ⟨(v₁ - v₂ - v₃), (v₁ - v₂ - v₃), (-v₂), (-v₂ - 1)⟩
      ⟨⟨1, 0, [(-(1 : K))]⟩, ⟨1, 0, [((((144 : K) * (v₁ : K) * c₂ * c₂ * s + (144 : K) * c₂ * c₂ * s)) / ((((72 : K) * c₂ * s * (v₁ : K)) + ((248 : K) * c₂ * (v₁ : K)) + ((151 : K) * c₂) - ((8 : K) * s))))]⟩, ⟨1, -1, [(((1 : K)) / ((36 : K) * ((v₁ : K) + (1 : K)) * c₂ * c₂))]⟩, ⟨1, -1, [(((-(4 : K) * s)) / ((((72 : K) * c₂ * s * (v₁ : K)) + ((248 : K) * c₂ * (v₁ : K)) + ((151 : K) * c₂) - ((8 : K) * s))))]⟩⟩
      ⟨⟨1, -1, [(((-(2 : K))) / ((9 : K) * c₂ * ((v₁ : K) + (1 : K))))]⟩, ⟨1, 0, [(((-(36 : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ - (72 : K) * (v₁ : K) * c₂ * c₂ * c₂ - (36 : K) * c₂ * c₂ * c₂)) / (s))]⟩, ⟨1, -1, [((s) / ((81 : K) * ((v₁ : K) + (1 : K)) * ((v₁ : K) + (1 : K)) * c₂ * c₂ * c₂))]⟩, ⟨1, 0, [((2 : K) * (v₁ : K) * c₂ + (2 : K) * c₂)]⟩⟩
      ⟨⟨1, 0, [(((-(4 : K))) / ((3 : K)))]⟩, ⟨1, 1, [((((48 : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ + (96 : K) * (v₁ : K) * c₂ * c₂ * c₂ + (48 : K) * c₂ * c₂ * c₂)) / (s))]⟩, ⟨1, 0, [(((1 : K)) / ((3 : K) * c₂))]⟩, ⟨1, 1, [(((-(12 : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ - (24 : K) * (v₁ : K) * c₂ * c₂ - (12 : K) * c₂ * c₂)) / (s))]⟩⟩
      ⟨(v₁ - v₂ - v₃), (3 * v₁ - 3 * v₂ - 2 * v₃), (-v₂), (2 * v₁ - 3 * v₂ - v₃ - 1)⟩ ⟨(v₁ - v₂ - 2 * v₃), (2 * v₁ - v₂ - 2 * v₃ + 1), (-2 * v₂ - v₃ - 1), (v₁ - 2 * v₂ - v₃ - 1)⟩ ⟨(v₂ + 1), (v₂ + 1), (v₃ + 1), v₃⟩
      ⟨⟨1, -1, [((((4 : K) * s)) / ((((72 : K) * c₂ * s * (v₁ : K)) + ((248 : K) * c₂ * (v₁ : K)) + ((151 : K) * c₂) - ((8 : K) * s))))]⟩,
       ⟨1, -1, [(((-(4 : K))) / ((9 : K)))]⟩,
       ⟨1, 1, [((((16 : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ + (32 : K) * (v₁ : K) * c₂ * c₂ + (16 : K) * c₂ * c₂)) / (s))]⟩,
       ⟨1, -1, [(((2 : K)) / ((9 : K) * c₂ * ((v₁ : K) + (1 : K))))]⟩,
       ⟨1, -1, [(((-(1 : K))) / ((27 : K) * ((v₁ : K) + (1 : K)) * c₂ * c₂))]⟩,
       ⟨1, 0, [(((4 : K)) / ((27 : K) * c₂))]⟩,
       ⟨1, -1, [(((-(4 : K) * s)) / ((3 : K) * c₂ * (((72 : K) * c₂ * s * (v₁ : K)) + ((248 : K) * c₂ * (v₁ : K)) + ((151 : K) * c₂) - ((8 : K) * s))))]⟩,
       ⟨1, 1, [(((-(24 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ - (72 : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ - (72 : K) * (v₁ : K) * c₂ * c₂ * c₂ - (24 : K) * c₂ * c₂ * c₂)) / (s))]⟩,
       ⟨1, -2, [((((32 : K) * s)) / ((27 : K) * ((v₁ : K) + (1 : K)) * c₂ * (((72 : K) * c₂ * s * (v₁ : K)) + ((248 : K) * c₂ * (v₁ : K)) + ((151 : K) * c₂) - ((8 : K) * s))))]⟩,
       ⟨1, 0, [(((-(128 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ - (384 : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ - (384 : K) * (v₁ : K) * c₂ * c₂ * c₂ - (128 : K) * c₂ * c₂ * c₂)) / ((((72 : K) * c₂ * s * (v₁ : K)) + ((248 : K) * c₂ * (v₁ : K)) + ((151 : K) * c₂) - ((8 : K) * s))))]⟩,
       ⟨1, 0, [((((768 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ + (2304 : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ + (2304 : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ + (768 : K) * c₂ * c₂ * c₂ * c₂)) / ((((72 : K) * c₂ * s * (v₁ : K)) + ((248 : K) * c₂ * (v₁ : K)) + ((151 : K) * c₂) - ((8 : K) * s))))]⟩,
       ⟨1, 0, [((((64 : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ + (128 : K) * (v₁ : K) * c₂ * c₂ * c₂ + (64 : K) * c₂ * c₂ * c₂)) / ((3 : K) * s))]⟩,
       ⟨1, -1, [((((192 : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ + (384 : K) * (v₁ : K) * c₂ * c₂ * c₂ + (192 : K) * c₂ * c₂ * c₂)) / ((((72 : K) * c₂ * s * (v₁ : K)) + ((248 : K) * c₂ * (v₁ : K)) + ((151 : K) * c₂) - ((8 : K) * s))))]⟩,
       ⟨1, -1, [(((-(256 : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ - (512 : K) * (v₁ : K) * c₂ * c₂ - (256 : K) * c₂ * c₂)) / ((9 : K) * (((72 : K) * c₂ * s * (v₁ : K)) + ((248 : K) * c₂ * (v₁ : K)) + ((151 : K) * c₂) - ((8 : K) * s))))]⟩,
       ⟨1, -1, [(((-(32 : K) * c₂ * s)) / ((((72 : K) * c₂ * s * (v₁ : K)) + ((248 : K) * c₂ * (v₁ : K)) + ((151 : K) * c₂) - ((8 : K) * s))))]⟩,
       ⟨1, -1, [((((16 : K) * s)) / ((3 : K) * (((72 : K) * c₂ * s * (v₁ : K)) + ((248 : K) * c₂ * (v₁ : K)) + ((151 : K) * c₂) - ((8 : K) * s))))]⟩,
       ⟨1, 0, [((((27 : K) * c₂)) / ((4 : K)))]⟩,
       ⟨1, 2, [((((1296 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ * s + (4464 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ + (3888 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ * s + (16110 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ - (144 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * s + (3888 : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ * s + (21546 : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ - (432 : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * s + (1296 : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ * s + (12618 : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * c₂ - (432 : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ * s + (2718 : K) * c₂ * c₂ * c₂ * c₂ * c₂ - (144 : K) * c₂ * c₂ * c₂ * c₂ * s)) / (s * s))]⟩,
       ⟨1, 0, [(1 : K)]⟩,
       ⟨1, 0, [(1 : K)]⟩,
       ⟨1, 0, [(1 : K)]⟩,
       ⟨1, 0, [(-(2 : K) * (v₁ : K) * c₂ * c₂ - (2 : K) * c₂ * c₂)]⟩,
       ⟨1, 0, [c₂]⟩,
       ⟨1, 0, [(1 : K)]⟩,
       ⟨1, 0, [(-(2 : K) * (v₁ : K) * c₂ * c₂ - (2 : K) * c₂ * c₂)]⟩,
       ⟨1, 0, [c₂]⟩,
       ⟨1, 0, [(1 : K)]⟩,
       ⟨1, 0, [(-(2 : K) * (v₁ : K) * c₂ * c₂ - (2 : K) * c₂ * c₂)]⟩,
       ⟨1, 0, [c₂]⟩,
       ⟨1, 0, [(1 : K)]⟩,
       ⟨1, -1, [(((2 : K)) / ((27 : K)))]⟩,
       ⟨1, -1, [(((5 : K)) / ((27 : K) * c₂ * ((v₁ : K) + (1 : K))))]⟩,
       ⟨1, -2, [(((-(80 : K) * s)) / ((81 : K) * ((v₁ : K) + (1 : K)) * c₂ * (((72 : K) * c₂ * s * (v₁ : K)) + ((248 : K) * c₂ * (v₁ : K)) + ((151 : K) * c₂) - ((8 : K) * s))))]⟩,
       ⟨1, 0, [(((-(8 : K) * (v₁ : K) * c₂ - (8 : K) * c₂)) / ((27 : K)))]⟩,
       ⟨1, 0, [(((31 : K)) / ((27 : K)))]⟩,
       ⟨1, 1, [(((-(24 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ - (72 : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ - (72 : K) * (v₁ : K) * c₂ * c₂ * c₂ - (24 : K) * c₂ * c₂ * c₂)) / (s))]⟩,
       ⟨1, 0, [((((32 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ + (96 : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ + (96 : K) * (v₁ : K) * c₂ * c₂ * c₂ + (32 : K) * c₂ * c₂ * c₂)) / ((((72 : K) * c₂ * s * (v₁ : K)) + ((248 : K) * c₂ * (v₁ : K)) + ((151 : K) * c₂) - ((8 : K) * s))))]⟩,
       ⟨1, 1, [(((-(24 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ - (72 : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ - (72 : K) * (v₁ : K) * c₂ * c₂ * c₂ - (24 : K) * c₂ * c₂ * c₂)) / (s))]⟩,
       ⟨1, 0, [(((-(992 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ - (2976 : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ - (2976 : K) * (v₁ : K) * c₂ * c₂ * c₂ - (992 : K) * c₂ * c₂ * c₂)) / ((27 : K) * (((72 : K) * c₂ * s * (v₁ : K)) + ((248 : K) * c₂ * (v₁ : K)) + ((151 : K) * c₂) - ((8 : K) * s))))]⟩,
       ⟨1, 0, [((((1024 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ + (4096 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ + (6144 : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ + (4096 : K) * (v₁ : K) * c₂ * c₂ * c₂ * c₂ + (1024 : K) * c₂ * c₂ * c₂ * c₂)) / ((27 : K) * (((72 : K) * c₂ * s * (v₁ : K)) + ((248 : K) * c₂ * (v₁ : K)) + ((151 : K) * c₂) - ((8 : K) * s))))]⟩,
       ⟨1, -1, [((((2368 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ + (7104 : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ + (7104 : K) * (v₁ : K) * c₂ * c₂ * c₂ + (2368 : K) * c₂ * c₂ * c₂)) / ((243 : K) * (((72 : K) * c₂ * s * (v₁ : K)) + ((248 : K) * c₂ * (v₁ : K)) + ((151 : K) * c₂) - ((8 : K) * s))))]⟩,
       ⟨1, -1, [(((-(15872 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * s - (47616 : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * s - (47616 : K) * (v₁ : K) * c₂ * c₂ * c₂ * s - (15872 : K) * c₂ * c₂ * c₂ * s)) / ((81 : K) * (((72 : K) * c₂ * s * (v₁ : K)) + ((248 : K) * c₂ * (v₁ : K)) + ((151 : K) * c₂) - ((8 : K) * s)) * (((72 : K) * c₂ * s * (v₁ : K)) + ((248 : K) * c₂ * (v₁ : K)) + ((151 : K) * c₂) - ((8 : K) * s))))]⟩,
       ⟨1, 0, [(((-(3968 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ - (11904 : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ - (11904 : K) * (v₁ : K) * c₂ * c₂ * c₂ - (3968 : K) * c₂ * c₂ * c₂)) / ((27 : K) * (((72 : K) * c₂ * s * (v₁ : K)) + ((248 : K) * c₂ * (v₁ : K)) + ((151 : K) * c₂) - ((8 : K) * s))))]⟩,
       ⟨1, 0, [(((-(3968 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ - (11904 : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ - (11904 : K) * (v₁ : K) * c₂ * c₂ * c₂ - (3968 : K) * c₂ * c₂ * c₂)) / ((27 : K) * (((72 : K) * c₂ * s * (v₁ : K)) + ((248 : K) * c₂ * (v₁ : K)) + ((151 : K) * c₂) - ((8 : K) * s))))]⟩,
       ⟨1, -1, [(((-(37 : K))) / ((144 : K) * c₂ * ((v₁ : K) + (1 : K))))]⟩,
       ⟨1, -1, [((((31 : K) * s)) / ((6 : K) * ((v₁ : K) + (1 : K)) * c₂ * (((72 : K) * c₂ * s * (v₁ : K)) + ((248 : K) * c₂ * (v₁ : K)) + ((151 : K) * c₂) - ((8 : K) * s))))]⟩,
       ⟨1, 0, [(((31 : K)) / ((8 : K) * c₂ * ((v₁ : K) + (1 : K))))]⟩,
       ⟨1, 1, [(((-(144 : K) * (v₁ : K) * c₂ - (144 : K) * c₂)) / ((37 : K)))]⟩,
       ⟨1, 1, [((((432 : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * s + (1488 : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ + (432 : K) * (v₁ : K) * c₂ * c₂ * s + (2394 : K) * (v₁ : K) * c₂ * c₂ - (48 : K) * (v₁ : K) * c₂ * s + (906 : K) * c₂ * c₂ - (48 : K) * c₂ * s)) / ((31 : K) * s))]⟩,
       ⟨1, 0, [((((8 : K) * (v₁ : K) * c₂ + (8 : K) * c₂)) / ((31 : K)))]⟩,
       ⟨⟨1, 0, [(((-(32 : K))) / ((37 : K)))]⟩, ⟨1, 0, [(((-(192 : K) * (v₁ : K) * c₂ * c₂ - (192 : K) * c₂ * c₂)) / ((31 : K)))]⟩, ⟨1, 0, [(((16 : K)) / ((111 : K) * c₂))]⟩, ⟨1, 0, [((((32 : K) * (v₁ : K) * c₂ + (32 : K) * c₂)) / ((31 : K)))]⟩⟩,
       ⟨⟨1, -1, [(((-(37 : K))) / ((144 : K) * c₂ * ((v₁ : K) + (1 : K))))]⟩, ⟨1, -1, [(((-(111 : K) * c₂)) / ((248 : K)))]⟩, ⟨1, 0, [(((4 : K)) / ((27 : K) * c₂))]⟩, ⟨1, 0, [((((8 : K) * (v₁ : K) * c₂ + (8 : K) * c₂)) / ((31 : K)))]⟩⟩,
       ⟨⟨1, -1, [((((31 : K) * s)) / ((6 : K) * ((v₁ : K) + (1 : K)) * c₂ * (((72 : K) * c₂ * s * (v₁ : K)) + ((248 : K) * c₂ * (v₁ : K)) + ((151 : K) * c₂) - ((8 : K) * s))))]⟩, ⟨1, 1, [((((93 : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ + (186 : K) * (v₁ : K) * c₂ * c₂ * c₂ + (93 : K) * c₂ * c₂ * c₂)) / (s))]⟩, ⟨1, -1, [(((-(31 : K) * s)) / ((6 : K) * ((v₁ : K) + (1 : K)) * c₂ * c₂ * (((72 : K) * c₂ * s * (v₁ : K)) + ((248 : K) * c₂ * (v₁ : K)) + ((151 : K) * c₂) - ((8 : K) * s))))]⟩, ⟨1, 1, [(((-(93 : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ - (186 : K) * (v₁ : K) * c₂ * c₂ - (93 : K) * c₂ * c₂)) / (s))]⟩⟩⟩ := by
  dsimp (config := { zeta := true, beta := true, iota := true, proj := true }) only [B1StepStgCond]
  try generalize h__d3 : (((72 : K) * c₂ * s * (v₁ : K)) + ((248 : K) * c₂ * (v₁ : K)) + ((151 : K) * c₂) - ((8 : K) * s)) = d__3 at *
  try generalize h__d2 : (((248 : K) * (v₁ : K)) + (151 : K)) = d__2 at *
  try generalize h__d4 : ((c₂ * (v₁ : K)) + c₂ - s) = d__4 at *
  try generalize h__d1 : ((v₁ : K) + (1 : K)) = d__1 at *
  refine ⟨⟨by omega, by omega, by omega, by omega, by omega, by omega,
      by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
      by omega, by omega, by omega, by omega⟩,
     ⟨by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero ((by norm_num : (-1 : K) ≠ 0)) (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (27 : K) ≠ 0)) hv_nz1) hc2) hc2))⟩, by b1_jp,
      (by b1_om), by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero ((by norm_num : (-4 : K) ≠ 0)) hs) (mul_ne_zero (mul_ne_zero ((by norm_num : (3 : K) ≠ 0)) hc2) hs_nz1))⟩, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (192 : K) ≠ 0)) hv_nz1) hv_nz1) hc2) hc2) hc2) (hs_nz1))⟩, by b1_jp,
      (by b1_om), by b1_jp⟩,
     ⟨⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-256 : K) ≠ 0)) hc2) hc2) hv_nz1) hv_nz1) (mul_ne_zero ((by norm_num : (9 : K) ≠ 0)) hs_nz1)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-256 : K) ≠ 0)) hc2) hc2) hv_nz1) hv_nz1) (mul_ne_zero ((by norm_num : (9 : K) ≠ 0)) hs_nz1)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-256 : K) ≠ 0)) hc2) hc2) hv_nz1) hv_nz1) (mul_ne_zero ((by norm_num : (9 : K) ≠ 0)) hs_nz1)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero ((by norm_num : (32 : K) ≠ 0)) hs) (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (27 : K) ≠ 0)) hv_nz1) hc2) hs_nz1)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero ((by norm_num : (32 : K) ≠ 0)) hs) (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (27 : K) ≠ 0)) hv_nz1) hc2) hs_nz1)), by b1_om, by b1_om, by b1_eq⟩,
      by b1_jp,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-24 : K) ≠ 0)) hc2) hc2) hc2) hv_nz1) hv_nz1) hv_nz1) (hs)), by b1_om, by b1_om, by b1_eq⟩⟩,
     ⟨by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev⟩,
     ⟨by b1_jp, ⟨by b1_om, by b1_om, by b1_om, by b1_zto, by b1_nz_goal (div_ne_zero ((by norm_num : (5 : K) ≠ 0)) (mul_ne_zero (mul_ne_zero ((by norm_num : (27 : K) ≠ 0)) hc2) hv_nz1))⟩, by b1_jp, by b1_jp,
      by b1_jp, ⟨by b1_om, by b1_om, by b1_om, by b1_zto, by b1_nz_goal (div_ne_zero ((by norm_num : (31 : K) ≠ 0)) ((by norm_num : (27 : K) ≠ 0)))⟩, by b1_jp,
      by b1_jp, by b1_jp, (by b1_om), by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-992 : K) ≠ 0)) hc2) hc2) hc2) hv_nz1) hv_nz1) hv_nz1) (mul_ne_zero ((by norm_num : (27 : K) ≠ 0)) hs_nz1))⟩, by b1_jp,
      (by b1_om), by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_zto, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (2368 : K) ≠ 0)) hc2) hc2) hc2) hv_nz1) hv_nz1) hv_nz1) (mul_ne_zero ((by norm_num : (243 : K) ≠ 0)) hs_nz1))⟩, by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp⟩,
     ⟨⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-1024 : K) ≠ 0)) hc2) hc2) hc2) hc2) hv_nz1) hv_nz1) hv_nz1) hv_nz1) (mul_ne_zero ((by norm_num : (27 : K) ≠ 0)) hs_nz1)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-1024 : K) ≠ 0)) hc2) hc2) hc2) hc2) hv_nz1) hv_nz1) hv_nz1) hv_nz1) (mul_ne_zero ((by norm_num : (27 : K) ≠ 0)) hs_nz1)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-1024 : K) ≠ 0)) hc2) hc2) hc2) hc2) hv_nz1) hv_nz1) hv_nz1) hv_nz1) (mul_ne_zero ((by norm_num : (27 : K) ≠ 0)) hs_nz1)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero ((by norm_num : (-37 : K) ≠ 0)) (mul_ne_zero (mul_ne_zero ((by norm_num : (144 : K) ≠ 0)) hc2) hv_nz1)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero ((by norm_num : (31 : K) ≠ 0)) hs) (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (6 : K) ≠ 0)) hv_nz1) hc2) hs_nz1)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero ((by norm_num : (31 : K) ≠ 0)) (mul_ne_zero (mul_ne_zero ((by norm_num : (8 : K) ≠ 0)) hc2) hv_nz1)), by b1_om, by b1_om, by b1_eq⟩,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp⟩⟩

set_option maxHeartbeats 1600000 in
theorem classB1_c2a_neg_eq_eq_norm {K : Type u} [Field K] [CharZero K]
    {F₀ F₁ F₂ F₃ : RatFunc K} {v₁ v₂ v₃ : ℤ} {c₁ c₂ : K}
    (hc1 : c₁ ≠ 0) (hc2 : c₂ ≠ 0)
    (hF₀ : HasOrdVal F₀ 0 1) (hF₁ : HasOrdVal F₁ v₁ c₁)
    (hF₂ : HasOrdVal F₂ v₂ c₂) (hF₃ : HasOrdVal F₃ v₃ 1)
    (hv1 : 0 ≤ v₁) (hv2 : v₂ = v₁) (hv3 : v₃ = -v₁ - 1) (hc1_eq : c₁ = -(2 : K) * c₂ * c₂ * ((v₁ : K) + (1 : K))) :
    B1NormGoal F₀ F₁ F₂ F₃ := by
  rw [hv2] at hF₂
  rw [hv3] at hF₃
  rw [hc1_eq] at hF₁
  have hv_nz1 : ((v₁ : K) + (1 : K)) ≠ 0 := by
    have heq : ((v₁ : K) + (1 : K)) = (((v₁ + (1 : ℤ)) : ℤ) : K) := by push_cast; ring
    rw [heq]; exact Int.cast_ne_zero.mpr (by omega)
  have hv_nz2 : (((248 : K) * (v₁ : K)) + (151 : K)) ≠ 0 := by
    have heq : (((248 : K) * (v₁ : K)) + (151 : K)) = (((((248 : ℤ) * v₁) + (151 : ℤ)) : ℤ) : K) := by push_cast; ring
    rw [heq]; exact Int.cast_ne_zero.mpr (by omega)
  let sP0 : Polynomial K := polyOfList [(((248 : K) * c₂ * (v₁ : K)) + ((151 : K) * c₂)), (((72 : K) * c₂ * (v₁ : K)) - (8 : K))]
  let sP1 : Polynomial K := polyOfList [((c₂ * (v₁ : K)) + c₂), (-1 : K)]
  obtain ⟨s, hs, hs_all⟩ := exists_ne_zero_eval_ne_zero [sP0, sP1] (by
    intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · exact poly_ne_zero_of_coeff 0 (by rw [polyOfList_coeff]; dsimp [listCoeff, List.getD]; exact (by have h_fac : (((248 : K) * c₂ * (v₁ : K)) + ((151 : K) * c₂)) = c₂ * (((248 : K) * (v₁ : K)) + (151 : K)) := (by ring); rw [h_fac]; exact mul_ne_zero (hc2) hv_nz2 : (((248 : K) * c₂ * (v₁ : K)) + ((151 : K) * c₂)) ≠ 0))
    · exact poly_ne_zero_of_coeff 1 (by rw [polyOfList_coeff]; dsimp [listCoeff, List.getD]; exact (by norm_num : (-1 : K) ≠ 0))
  )
  have hs_nz1 : (((72 : K) * c₂ * s * (v₁ : K)) + ((248 : K) * c₂ * (v₁ : K)) + ((151 : K) * c₂) - ((8 : K) * s)) ≠ 0 := by
    have hev := hs_all sP0 (by simp)
    convert hev using 1; simp only [sP0, polyOfList, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_zero]; ring
  have hs_nz2 : ((c₂ * (v₁ : K)) + c₂ - s) ≠ 0 := by
    have hev := hs_all sP1 (by simp)
    convert hev using 1; simp only [sP1, polyOfList, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_zero]; ring
  have hcM0 := c2a_neg_eq_eq_M0_cond v₁ v₂ v₃ hc1 hc2 hs hv1 hv2 hv3 hc1_eq hv_nz1 hv_nz2 hs_nz1 hs_nz2
  have hM0 := mkB1CurveBlockA_xtK hF₀ hF₁ hF₂ hF₃ 5 (by b1_om) (-v₁) (-v₁ + v₃ - 1) 1 (by b1_om) 0 1
    (C_k := (((1 : K)) / (c₂))) (D_k := (-(2 : K) * (v₁ : K) * c₂ - (2 : K) * c₂)) (div_ne_zero ((by norm_num : (1 : K) ≠ 0)) (hc2)) (by have h_fac : (-(2 : K) * (v₁ : K) * c₂ - (2 : K) * c₂) = (-2 : K) * c₂ * ((v₁ : K) + (1 : K)) := (by ring); rw [h_fac]; exact mul_ne_zero (mul_ne_zero ((by norm_num : (-2 : K) ≠ 0)) hc2) hv_nz1 : (-(2 : K) * (v₁ : K) * c₂ - (2 : K) * c₂) ≠ 0) (.XL) (.XE (.TE 0)) hcM0.1 hcM0.2.1
    (-v₃) 0 _ _ (by b1_om) (by b1_om) hcM0.2.2.1 hcM0.2.2.2
  have hcM1 := c2a_neg_eq_eq_M1_cond v₁ v₂ v₃ hc1 hc2 hs hv1 hv2 hv3 hc1_eq hv_nz1 hv_nz2 hs_nz1 hs_nz2
  have hM1 := mkB1CurveBlockA_xtK hF₀ hF₁ hF₂ hF₃ 5 (by b1_om) (-v₁) (-v₁ + v₃ - 1) 1 (by b1_om) 0 1
    (C_k := (((2 : K)) / (c₂))) (D_k := (-(2 : K) * (v₁ : K) * c₂ - (2 : K) * c₂)) (div_ne_zero ((by norm_num : (2 : K) ≠ 0)) (hc2)) (by have h_fac : (-(2 : K) * (v₁ : K) * c₂ - (2 : K) * c₂) = (-2 : K) * c₂ * ((v₁ : K) + (1 : K)) := (by ring); rw [h_fac]; exact mul_ne_zero (mul_ne_zero ((by norm_num : (-2 : K) ≠ 0)) hc2) hv_nz1 : (-(2 : K) * (v₁ : K) * c₂ - (2 : K) * c₂) ≠ 0) (.XL) (.XE (.TE 0)) hcM1.1 hcM1.2.1
    (-v₃) 0 _ _ (by b1_om) (by b1_om) hcM1.2.2.1 hcM1.2.2.2
  have hcM2 := c2a_neg_eq_eq_M2_cond v₁ v₂ v₃ hc1 hc2 hs hv1 hv2 hv3 hc1_eq hv_nz1 hv_nz2 hs_nz1 hs_nz2
  have hM2 := mkB1CurveBlockA_xtK hF₀ hF₁ hF₂ hF₃ 5 (by b1_om) (-v₁) (-v₁ + v₃ - 1) 1 (by b1_om) 0 1
    (C_k := (((1 : K)) / (c₂))) (D_k := (-(4 : K) * (v₁ : K) * c₂ - (4 : K) * c₂)) (div_ne_zero ((by norm_num : (1 : K) ≠ 0)) (hc2)) (by have h_fac : (-(4 : K) * (v₁ : K) * c₂ - (4 : K) * c₂) = (-4 : K) * c₂ * ((v₁ : K) + (1 : K)) := (by ring); rw [h_fac]; exact mul_ne_zero (mul_ne_zero ((by norm_num : (-4 : K) ≠ 0)) hc2) hv_nz1 : (-(4 : K) * (v₁ : K) * c₂ - (4 : K) * c₂) ≠ 0) (.XL) (.XE (.TE 0)) hcM2.1 hcM2.2.1
    (-v₃) 0 _ _ (by b1_om) (by b1_om) hcM2.2.2.1 hcM2.2.2.2
  have hcM3 := c2a_neg_eq_eq_M3_cond v₁ v₂ v₃ hc1 hc2 hs hv1 hv2 hv3 hc1_eq hv_nz1 hv_nz2 hs_nz1 hs_nz2
  have hM3 := mkB1CurveBlockA_xtK hF₀ hF₁ hF₂ hF₃ 5 (by b1_om) (-v₁) (-v₁ + v₃ - 1) 1 (by b1_om) 0 1
    (C_k := (((3 : K)) / (c₂))) (D_k := (-(2 : K) * (v₁ : K) * c₂ - (2 : K) * c₂)) (div_ne_zero ((by norm_num : (3 : K) ≠ 0)) (hc2)) (by have h_fac : (-(2 : K) * (v₁ : K) * c₂ - (2 : K) * c₂) = (-2 : K) * c₂ * ((v₁ : K) + (1 : K)) := (by ring); rw [h_fac]; exact mul_ne_zero (mul_ne_zero ((by norm_num : (-2 : K) ≠ 0)) hc2) hv_nz1 : (-(2 : K) * (v₁ : K) * c₂ - (2 : K) * c₂) ≠ 0) (.XL) (.XE (.TE 0)) hcM3.1 hcM3.2.1
    (-v₃) 0 _ _ (by b1_om) (by b1_om) hcM3.2.2.1 hcM3.2.2.2
  have hcM4 := c2a_neg_eq_eq_M4_cond v₁ v₂ v₃ hc1 hc2 hs hv1 hv2 hv3 hc1_eq hv_nz1 hv_nz2 hs_nz1 hs_nz2
  have hM4 := mkB1CurveBlockA_xtK hF₀ hF₁ hF₂ hF₃ 5 (by b1_om) (-v₁) (-v₁ + v₃ - 1) 1 (by b1_om) 0 1
    (C_k := (((1 : K)) / (c₂))) (D_k := (-(6 : K) * (v₁ : K) * c₂ - (6 : K) * c₂)) (div_ne_zero ((by norm_num : (1 : K) ≠ 0)) (hc2)) (by have h_fac : (-(6 : K) * (v₁ : K) * c₂ - (6 : K) * c₂) = (-6 : K) * c₂ * ((v₁ : K) + (1 : K)) := (by ring); rw [h_fac]; exact mul_ne_zero (mul_ne_zero ((by norm_num : (-6 : K) ≠ 0)) hc2) hv_nz1 : (-(6 : K) * (v₁ : K) * c₂ - (6 : K) * c₂) ≠ 0) (.XL) (.XE (.TE 0)) hcM4.1 hcM4.2.1
    (-v₃) 0 _ _ (by b1_om) (by b1_om) hcM4.2.2.1 hcM4.2.2.2
  have hcM5 := c2a_neg_eq_eq_M5_cond v₁ v₂ v₃ hc1 hc2 hs hv1 hv2 hv3 hc1_eq hv_nz1 hv_nz2 hs_nz1 hs_nz2
  have hM5 := mkB1CurveBlockA_xtK hF₀ hF₁ hF₂ hF₃ 5 (by b1_om) 1 v₃ 1 (by b1_om) 0 1
    (C_k := ((s) / (c₂))) (D_k := (-(6 : K) * (v₁ : K) * c₂ - (6 : K) * c₂)) (div_ne_zero (hs) (hc2)) (by have h_fac : (-(6 : K) * (v₁ : K) * c₂ - (6 : K) * c₂) = (-6 : K) * c₂ * ((v₁ : K) + (1 : K)) := (by ring); rw [h_fac]; exact mul_ne_zero (mul_ne_zero ((by norm_num : (-6 : K) ≠ 0)) hc2) hv_nz1 : (-(6 : K) * (v₁ : K) * c₂ - (6 : K) * c₂) ≠ 0) (.XL) (.XL) hcM5.1 hcM5.2.1
    (-v₃) 0 _ _ (by b1_om) (by b1_om) hcM5.2.2.1 hcM5.2.2.2
  have hL0 := b1_step_ord_xt_staged hF₀ hF₁ hF₂ hF₃ hM0.2.2 hM1.2.2 hM2.2.2 _ _ _ _ _ (c2a_neg_eq_eq_L0_cond v₁ v₂ v₃ hc1 hc2 hs hv1 hv2 hv3 hc1_eq hv_nz1 hv_nz2 hs_nz1 hs_nz2)
  have hL1 := b1_step_ord_xt_staged hF₀ hF₁ hF₂ hF₃ hL0.2.1 hM3.2.2 hM4.2.2 _ _ _ _ _ (c2a_neg_eq_eq_L1_cond v₁ v₂ v₃ hc1 hc2 hs hv1 hv2 hv3 hc1_eq hv_nz1 hv_nz2 hs_nz1 hs_nz2)
  have hL2 := b1_step_ord_xt_staged hF₀ hF₁ hF₂ hF₃ hL0.2.2.1 hL1.2.2.1 hM5.2.2 _ _ _ _ _ (c2a_neg_eq_eq_L2_cond v₁ v₂ v₃ hc1 hc2 hs hv1 hv2 hv3 hc1_eq hv_nz1 hv_nz2 hs_nz1 hs_nz2)
  have hL3 := b1_step_ord_xt_staged hF₀ hF₁ hF₂ hF₃ hL0.2.2.2 hL1.2.2.2 hL2.2.2.2 _ _ _ _ _ (c2a_neg_eq_eq_L3_cond v₁ v₂ v₃ hc1 hc2 hs hv1 hv2 hv3 hc1_eq hv_nz1 hv_nz2 hs_nz1 hs_nz2)
  have hR0 := b1_step_ord_xt_staged hF₀ hF₁ hF₂ hF₃ hM2.2.2 hM4.2.2 hM5.2.2 _ _ _ _ _ (c2a_neg_eq_eq_R0_cond v₁ v₂ v₃ hc1 hc2 hs hv1 hv2 hv3 hc1_eq hv_nz1 hv_nz2 hs_nz1 hs_nz2)
  have hR1 := b1_step_ord_xt_staged hF₀ hF₁ hF₂ hF₃ hM1.2.2 hM3.2.2 hR0.2.2.2 _ _ _ _ _ (c2a_neg_eq_eq_R1_cond v₁ v₂ v₃ hc1 hc2 hs hv1 hv2 hv3 hc1_eq hv_nz1 hv_nz2 hs_nz1 hs_nz2)
  have hR2 := b1_step_ord_xt_staged hF₀ hF₁ hF₂ hF₃ hM0.2.2 hR1.2.2.1 hR0.2.2.1 _ _ _ _ _ (c2a_neg_eq_eq_R2_cond v₁ v₂ v₃ hc1 hc2 hs hv1 hv2 hv3 hc1_eq hv_nz1 hv_nz2 hs_nz1 hs_nz2)
  have hR3 := b1_step_ord_xt_staged hF₀ hF₁ hF₂ hF₃ hR2.2.1 hR1.2.1 hR0.2.1 _ _ _ _ _ (c2a_neg_eq_eq_R3_cond v₁ v₂ v₃ hc1 hc2 hs hv1 hv2 hv3 hc1_eq hv_nz1 hv_nz2 hs_nz1 hs_nz2)
  refine finish_xt_chamber ⟨hM0.1, hM0.2.1⟩ ⟨hM1.1, hM1.2.1⟩ ⟨hM2.1, hM2.2.1⟩
    ⟨hM3.1, hM3.2.1⟩ ⟨hM4.1, hM4.2.1⟩ ⟨hM5.1, hM5.2.1⟩
    hL0.1 hL1.1 hL2.1 hL3.1 hR0.1 hR1.1 hR2.1 hR3.1 4 1 0 ?_
  simp only [leftPath, rightPath, step₁₂₃, step₁₂₄, step₁₃₄, step₂₃₄, onTriple, readTriple,
    Function.update_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Fin.isValue, Fin.reduceEq, ↓reduceIte]
  exact pgl2_of_jet_neK hL3.2.2.1 hR2.2.2.2 1 0 (.TL) (by b1_om) (by
    clear hM0 hM1 hM2 hM3 hM4 hM5 hL0 hL1 hL2 hL3 hR0 hR1 hR2 hR3 hcM0 hcM1 hcM2 hcM3 hcM4 hcM5
    try generalize h__d3 : (((72 : K) * c₂ * s * (v₁ : K)) + ((248 : K) * c₂ * (v₁ : K)) + ((151 : K) * c₂) - ((8 : K) * s)) = d__3 at *
    try generalize h__d2 : (((248 : K) * (v₁ : K)) + (151 : K)) = d__2 at *
    try generalize h__d4 : ((c₂ * (v₁ : K)) + c₂ - s) = d__4 at *
    try generalize h__d1 : ((v₁ : K) + (1 : K)) = d__1 at *
    exact ⟨by b1_om, by b1_om, by b1_nz_goal (div_ne_zero ((by norm_num : (4 : K) ≠ 0)) (hc2))⟩)

set_option linter.unusedVariables false in
private theorem c2a_neg_gt_M0_cond {K : Type u} [Field K] [CharZero K]
    (v₁ v₂ v₃ : ℤ) {c₁ c₂ s : K}
    (hc1 : c₁ ≠ 0) (hc2 : c₂ ≠ 0) (hs : s ≠ 0)
    (hv1 : 0 ≤ v₁)
    (hv2 : v₂ = v₁)
    (hv3n : v₃ < 0)
    (hcmp : 0 < v₁ + v₃ + 1)
    (hv_nz1 : ((v₁ : K) - (v₃ : K) + (1 : K)) ≠ 0)
    (hv_nz2 : (v₃ : K) ≠ 0)
    (hs_nz1 : ((c₂ * (v₃ : K)) + s) ≠ 0) :
    XTCondQ (.XL) (-v₁ + v₃ - 1) ((v₁) * 1 + (-v₁)) ⟨4, 1, [((c₁) / (c₂))]⟩ ⟨4, 0, [(c₁) * ((((1 : K)) / (c₂)))]⟩ ∧
    XTCondQ (.XE (.TE 0)) (match (.XL : XTMode) with | .XL => (-v₁ + v₃ - 1) | .XR => (v₁) * 1 + (-v₁) | .XE _ => (-v₁ + v₃ - 1)) ((v₁) * 1 + (-v₁) + (-v₁ + v₃ - 1))
      (xtAddJ (.XL) ⟨4, 1, [((c₁) / (c₂))]⟩ ⟨4, 0, [(c₁) * ((((1 : K)) / (c₂)))]⟩) ⟨4, 0 + 1, [c₂ * ((((1 : K)) / (c₂))) * (((c₁) / (c₂)))]⟩ ∧
    JPDivOK (jpNeg (xtAddJ (.XE (.TE 0)) (xtAddJ (.XL) ⟨4, 1, [((c₁) / (c₂))]⟩ ⟨4, 0, [(c₁) * ((((1 : K)) / (c₂)))]⟩) ⟨4, 0 + 1, [c₂ * ((((1 : K)) / (c₂))) * (((c₁) / (c₂)))]⟩)) ⟨4, 1, [((c₁) / (c₂))]⟩ ⟨2, 0, [(-(2 : K))]⟩ ∧
    JPDivOK (jpMul ⟨2, 0, [(-(2 : K))]⟩ ⟨4, 1, [((c₁) / (c₂))]⟩) ⟨4, 0, [(((1 : K)) / (c₂))]⟩ ⟨2, 1, [(-(2 : K) * c₁)]⟩ := by
  try generalize h__d1 : ((v₁ : K) - (v₃ : K) + (1 : K)) = d__1 at *
  try generalize h__d3 : ((c₂ * (v₃ : K)) + s) = d__3 at *
  refine ⟨(by b1_om), ⟨by b1_om, by b1_om, by b1_om, by b1_zto, by b1_nz_goal (div_ne_zero (mul_ne_zero ((by norm_num : (2 : K) ≠ 0)) hc1) (hc2))⟩,
    ⟨by b1_om, by b1_nz_goal (div_ne_zero (hc1) (hc2)), by b1_om, by b1_om, by b1_eq⟩,
    ⟨by b1_om, by b1_nz_goal (div_ne_zero ((by norm_num : (1 : K) ≠ 0)) (hc2)), by b1_om, by b1_om, by b1_eq⟩⟩

set_option linter.unusedVariables false in
private theorem c2a_neg_gt_M1_cond {K : Type u} [Field K] [CharZero K]
    (v₁ v₂ v₃ : ℤ) {c₁ c₂ s : K}
    (hc1 : c₁ ≠ 0) (hc2 : c₂ ≠ 0) (hs : s ≠ 0)
    (hv1 : 0 ≤ v₁)
    (hv2 : v₂ = v₁)
    (hv3n : v₃ < 0)
    (hcmp : 0 < v₁ + v₃ + 1)
    (hv_nz1 : ((v₁ : K) - (v₃ : K) + (1 : K)) ≠ 0)
    (hv_nz2 : (v₃ : K) ≠ 0)
    (hs_nz1 : ((c₂ * (v₃ : K)) + s) ≠ 0) :
    XTCondQ (.XL) (-v₁ + v₃ - 1) ((v₁) * 1 + (-v₁)) ⟨4, 1, [((c₁) / (c₂))]⟩ ⟨4, 0, [(c₁) * ((((2 : K)) / (c₂)))]⟩ ∧
    XTCondQ (.XE (.TE 0)) (match (.XL : XTMode) with | .XL => (-v₁ + v₃ - 1) | .XR => (v₁) * 1 + (-v₁) | .XE _ => (-v₁ + v₃ - 1)) ((v₁) * 1 + (-v₁) + (-v₁ + v₃ - 1))
      (xtAddJ (.XL) ⟨4, 1, [((c₁) / (c₂))]⟩ ⟨4, 0, [(c₁) * ((((2 : K)) / (c₂)))]⟩) ⟨4, 0 + 1, [c₂ * ((((2 : K)) / (c₂))) * (((c₁) / (c₂)))]⟩ ∧
    JPDivOK (jpNeg (xtAddJ (.XE (.TE 0)) (xtAddJ (.XL) ⟨4, 1, [((c₁) / (c₂))]⟩ ⟨4, 0, [(c₁) * ((((2 : K)) / (c₂)))]⟩) ⟨4, 0 + 1, [c₂ * ((((2 : K)) / (c₂))) * (((c₁) / (c₂)))]⟩)) ⟨4, 1, [((c₁) / (c₂))]⟩ ⟨2, 0, [(-(3 : K))]⟩ ∧
    JPDivOK (jpMul ⟨2, 0, [(-(3 : K))]⟩ ⟨4, 1, [((c₁) / (c₂))]⟩) ⟨4, 0, [(((2 : K)) / (c₂))]⟩ ⟨2, 1, [(((-(3 : K) * c₁)) / ((2 : K)))]⟩ := by
  try generalize h__d1 : ((v₁ : K) - (v₃ : K) + (1 : K)) = d__1 at *
  try generalize h__d3 : ((c₂ * (v₃ : K)) + s) = d__3 at *
  refine ⟨(by b1_om), ⟨by b1_om, by b1_om, by b1_om, by b1_zto, by b1_nz_goal (div_ne_zero (mul_ne_zero ((by norm_num : (3 : K) ≠ 0)) hc1) (hc2))⟩,
    ⟨by b1_om, by b1_nz_goal (div_ne_zero (hc1) (hc2)), by b1_om, by b1_om, by b1_eq⟩,
    ⟨by b1_om, by b1_nz_goal (div_ne_zero ((by norm_num : (2 : K) ≠ 0)) (hc2)), by b1_om, by b1_om, by b1_eq⟩⟩

set_option linter.unusedVariables false in
private theorem c2a_neg_gt_M2_cond {K : Type u} [Field K] [CharZero K]
    (v₁ v₂ v₃ : ℤ) {c₁ c₂ s : K}
    (hc1 : c₁ ≠ 0) (hc2 : c₂ ≠ 0) (hs : s ≠ 0)
    (hv1 : 0 ≤ v₁)
    (hv2 : v₂ = v₁)
    (hv3n : v₃ < 0)
    (hcmp : 0 < v₁ + v₃ + 1)
    (hv_nz1 : ((v₁ : K) - (v₃ : K) + (1 : K)) ≠ 0)
    (hv_nz2 : (v₃ : K) ≠ 0)
    (hs_nz1 : ((c₂ * (v₃ : K)) + s) ≠ 0) :
    XTCondQ (.XL) (-v₁ + v₃ - 1) ((v₁) * 1 + (-v₁)) ⟨4, 1, [((((2 : K) * c₁)) / (c₂))]⟩ ⟨4, 0, [(c₁) * ((((1 : K)) / (c₂)))]⟩ ∧
    XTCondQ (.XE (.TE 0)) (match (.XL : XTMode) with | .XL => (-v₁ + v₃ - 1) | .XR => (v₁) * 1 + (-v₁) | .XE _ => (-v₁ + v₃ - 1)) ((v₁) * 1 + (-v₁) + (-v₁ + v₃ - 1))
      (xtAddJ (.XL) ⟨4, 1, [((((2 : K) * c₁)) / (c₂))]⟩ ⟨4, 0, [(c₁) * ((((1 : K)) / (c₂)))]⟩) ⟨4, 0 + 1, [c₂ * ((((1 : K)) / (c₂))) * (((((2 : K) * c₁)) / (c₂)))]⟩ ∧
    JPDivOK (jpNeg (xtAddJ (.XE (.TE 0)) (xtAddJ (.XL) ⟨4, 1, [((((2 : K) * c₁)) / (c₂))]⟩ ⟨4, 0, [(c₁) * ((((1 : K)) / (c₂)))]⟩) ⟨4, 0 + 1, [c₂ * ((((1 : K)) / (c₂))) * (((((2 : K) * c₁)) / (c₂)))]⟩)) ⟨4, 1, [((((2 : K) * c₁)) / (c₂))]⟩ ⟨2, 0, [(-(2 : K))]⟩ ∧
    JPDivOK (jpMul ⟨2, 0, [(-(2 : K))]⟩ ⟨4, 1, [((((2 : K) * c₁)) / (c₂))]⟩) ⟨4, 0, [(((1 : K)) / (c₂))]⟩ ⟨2, 1, [(-(4 : K) * c₁)]⟩ := by
  try generalize h__d1 : ((v₁ : K) - (v₃ : K) + (1 : K)) = d__1 at *
  try generalize h__d3 : ((c₂ * (v₃ : K)) + s) = d__3 at *
  refine ⟨(by b1_om), ⟨by b1_om, by b1_om, by b1_om, by b1_zto, by b1_nz_goal (div_ne_zero (mul_ne_zero ((by norm_num : (4 : K) ≠ 0)) hc1) (hc2))⟩,
    ⟨by b1_om, by b1_nz_goal (div_ne_zero ((by have h_fac : ((2 : K) * c₁) = (2 : K) * c₁ := (by ring); rw [h_fac]; exact mul_ne_zero ((by norm_num : (2 : K) ≠ 0)) hc1 : ((2 : K) * c₁) ≠ 0)) (hc2)), by b1_om, by b1_om, by b1_eq⟩,
    ⟨by b1_om, by b1_nz_goal (div_ne_zero ((by norm_num : (1 : K) ≠ 0)) (hc2)), by b1_om, by b1_om, by b1_eq⟩⟩

set_option linter.unusedVariables false in
private theorem c2a_neg_gt_M3_cond {K : Type u} [Field K] [CharZero K]
    (v₁ v₂ v₃ : ℤ) {c₁ c₂ s : K}
    (hc1 : c₁ ≠ 0) (hc2 : c₂ ≠ 0) (hs : s ≠ 0)
    (hv1 : 0 ≤ v₁)
    (hv2 : v₂ = v₁)
    (hv3n : v₃ < 0)
    (hcmp : 0 < v₁ + v₃ + 1)
    (hv_nz1 : ((v₁ : K) - (v₃ : K) + (1 : K)) ≠ 0)
    (hv_nz2 : (v₃ : K) ≠ 0)
    (hs_nz1 : ((c₂ * (v₃ : K)) + s) ≠ 0) :
    XTCondQ (.XL) (-v₁ + v₃ - 1) ((v₁) * 1 + (-v₁)) ⟨4, 1, [((c₁) / (c₂))]⟩ ⟨4, 0, [(c₁) * ((((3 : K)) / (c₂)))]⟩ ∧
    XTCondQ (.XE (.TE 0)) (match (.XL : XTMode) with | .XL => (-v₁ + v₃ - 1) | .XR => (v₁) * 1 + (-v₁) | .XE _ => (-v₁ + v₃ - 1)) ((v₁) * 1 + (-v₁) + (-v₁ + v₃ - 1))
      (xtAddJ (.XL) ⟨4, 1, [((c₁) / (c₂))]⟩ ⟨4, 0, [(c₁) * ((((3 : K)) / (c₂)))]⟩) ⟨4, 0 + 1, [c₂ * ((((3 : K)) / (c₂))) * (((c₁) / (c₂)))]⟩ ∧
    JPDivOK (jpNeg (xtAddJ (.XE (.TE 0)) (xtAddJ (.XL) ⟨4, 1, [((c₁) / (c₂))]⟩ ⟨4, 0, [(c₁) * ((((3 : K)) / (c₂)))]⟩) ⟨4, 0 + 1, [c₂ * ((((3 : K)) / (c₂))) * (((c₁) / (c₂)))]⟩)) ⟨4, 1, [((c₁) / (c₂))]⟩ ⟨2, 0, [(-(4 : K))]⟩ ∧
    JPDivOK (jpMul ⟨2, 0, [(-(4 : K))]⟩ ⟨4, 1, [((c₁) / (c₂))]⟩) ⟨4, 0, [(((3 : K)) / (c₂))]⟩ ⟨2, 1, [(((-(4 : K) * c₁)) / ((3 : K)))]⟩ := by
  try generalize h__d1 : ((v₁ : K) - (v₃ : K) + (1 : K)) = d__1 at *
  try generalize h__d3 : ((c₂ * (v₃ : K)) + s) = d__3 at *
  refine ⟨(by b1_om), ⟨by b1_om, by b1_om, by b1_om, by b1_zto, by b1_nz_goal (div_ne_zero (mul_ne_zero ((by norm_num : (4 : K) ≠ 0)) hc1) (hc2))⟩,
    ⟨by b1_om, by b1_nz_goal (div_ne_zero (hc1) (hc2)), by b1_om, by b1_om, by b1_eq⟩,
    ⟨by b1_om, by b1_nz_goal (div_ne_zero ((by norm_num : (3 : K) ≠ 0)) (hc2)), by b1_om, by b1_om, by b1_eq⟩⟩

set_option linter.unusedVariables false in
private theorem c2a_neg_gt_M4_cond {K : Type u} [Field K] [CharZero K]
    (v₁ v₂ v₃ : ℤ) {c₁ c₂ s : K}
    (hc1 : c₁ ≠ 0) (hc2 : c₂ ≠ 0) (hs : s ≠ 0)
    (hv1 : 0 ≤ v₁)
    (hv2 : v₂ = v₁)
    (hv3n : v₃ < 0)
    (hcmp : 0 < v₁ + v₃ + 1)
    (hv_nz1 : ((v₁ : K) - (v₃ : K) + (1 : K)) ≠ 0)
    (hv_nz2 : (v₃ : K) ≠ 0)
    (hs_nz1 : ((c₂ * (v₃ : K)) + s) ≠ 0) :
    XTCondQ (.XL) (-v₁ + v₃ - 1) ((v₁) * 1 + (-v₁)) ⟨4, 1, [((((3 : K) * c₁)) / (c₂))]⟩ ⟨4, 0, [(c₁) * ((((1 : K)) / (c₂)))]⟩ ∧
    XTCondQ (.XE (.TE 0)) (match (.XL : XTMode) with | .XL => (-v₁ + v₃ - 1) | .XR => (v₁) * 1 + (-v₁) | .XE _ => (-v₁ + v₃ - 1)) ((v₁) * 1 + (-v₁) + (-v₁ + v₃ - 1))
      (xtAddJ (.XL) ⟨4, 1, [((((3 : K) * c₁)) / (c₂))]⟩ ⟨4, 0, [(c₁) * ((((1 : K)) / (c₂)))]⟩) ⟨4, 0 + 1, [c₂ * ((((1 : K)) / (c₂))) * (((((3 : K) * c₁)) / (c₂)))]⟩ ∧
    JPDivOK (jpNeg (xtAddJ (.XE (.TE 0)) (xtAddJ (.XL) ⟨4, 1, [((((3 : K) * c₁)) / (c₂))]⟩ ⟨4, 0, [(c₁) * ((((1 : K)) / (c₂)))]⟩) ⟨4, 0 + 1, [c₂ * ((((1 : K)) / (c₂))) * (((((3 : K) * c₁)) / (c₂)))]⟩)) ⟨4, 1, [((((3 : K) * c₁)) / (c₂))]⟩ ⟨2, 0, [(-(2 : K))]⟩ ∧
    JPDivOK (jpMul ⟨2, 0, [(-(2 : K))]⟩ ⟨4, 1, [((((3 : K) * c₁)) / (c₂))]⟩) ⟨4, 0, [(((1 : K)) / (c₂))]⟩ ⟨2, 1, [(-(6 : K) * c₁)]⟩ := by
  try generalize h__d1 : ((v₁ : K) - (v₃ : K) + (1 : K)) = d__1 at *
  try generalize h__d3 : ((c₂ * (v₃ : K)) + s) = d__3 at *
  refine ⟨(by b1_om), ⟨by b1_om, by b1_om, by b1_om, by b1_zto, by b1_nz_goal (div_ne_zero (mul_ne_zero ((by norm_num : (6 : K) ≠ 0)) hc1) (hc2))⟩,
    ⟨by b1_om, by b1_nz_goal (div_ne_zero ((by have h_fac : ((3 : K) * c₁) = (3 : K) * c₁ := (by ring); rw [h_fac]; exact mul_ne_zero ((by norm_num : (3 : K) ≠ 0)) hc1 : ((3 : K) * c₁) ≠ 0)) (hc2)), by b1_om, by b1_om, by b1_eq⟩,
    ⟨by b1_om, by b1_nz_goal (div_ne_zero ((by norm_num : (1 : K) ≠ 0)) (hc2)), by b1_om, by b1_om, by b1_eq⟩⟩

set_option linter.unusedVariables false in
private theorem c2a_neg_gt_M5_cond {K : Type u} [Field K] [CharZero K]
    (v₁ v₂ v₃ : ℤ) {c₁ c₂ s : K}
    (hc1 : c₁ ≠ 0) (hc2 : c₂ ≠ 0) (hs : s ≠ 0)
    (hv1 : 0 ≤ v₁)
    (hv2 : v₂ = v₁)
    (hv3n : v₃ < 0)
    (hcmp : 0 < v₁ + v₃ + 1)
    (hv_nz1 : ((v₁ : K) - (v₃ : K) + (1 : K)) ≠ 0)
    (hv_nz2 : (v₃ : K) ≠ 0)
    (hs_nz1 : ((c₂ * (v₃ : K)) + s) ≠ 0) :
    XTCondQ (.XL) v₃ ((v₁) * 1 + 1) ⟨4, 1, [((((3 : K) * c₁)) / (c₂))]⟩ ⟨4, 0, [(c₁) * (((s) / (c₂)))]⟩ ∧
    XTCondQ (.XL) (match (.XL : XTMode) with | .XL => v₃ | .XR => (v₁) * 1 + 1 | .XE _ => v₃) ((v₁) * 1 + 1 + v₃)
      (xtAddJ (.XL) ⟨4, 1, [((((3 : K) * c₁)) / (c₂))]⟩ ⟨4, 0, [(c₁) * (((s) / (c₂)))]⟩) ⟨4, 0 + 1, [c₂ * (((s) / (c₂))) * (((((3 : K) * c₁)) / (c₂)))]⟩ ∧
    JPDivOK (jpNeg (xtAddJ (.XL) (xtAddJ (.XL) ⟨4, 1, [((((3 : K) * c₁)) / (c₂))]⟩ ⟨4, 0, [(c₁) * (((s) / (c₂)))]⟩) ⟨4, 0 + 1, [c₂ * (((s) / (c₂))) * (((((3 : K) * c₁)) / (c₂)))]⟩)) ⟨4, 1, [((((3 : K) * c₁)) / (c₂))]⟩ ⟨2, 0, [(-(1 : K))]⟩ ∧
    JPDivOK (jpMul ⟨2, 0, [(-(1 : K))]⟩ ⟨4, 1, [((((3 : K) * c₁)) / (c₂))]⟩) ⟨4, 0, [((s) / (c₂))]⟩ ⟨2, 1, [(((-(3 : K) * c₁)) / (s))]⟩ := by
  try generalize h__d1 : ((v₁ : K) - (v₃ : K) + (1 : K)) = d__1 at *
  try generalize h__d3 : ((c₂ * (v₃ : K)) + s) = d__3 at *
  refine ⟨(by b1_om), (by b1_om),
    ⟨by b1_om, by b1_nz_goal (div_ne_zero ((by have h_fac : ((3 : K) * c₁) = (3 : K) * c₁ := (by ring); rw [h_fac]; exact mul_ne_zero ((by norm_num : (3 : K) ≠ 0)) hc1 : ((3 : K) * c₁) ≠ 0)) (hc2)), by b1_om, by b1_om, by b1_eq⟩,
    ⟨by b1_om, by b1_nz_goal (div_ne_zero (hs) (hc2)), by b1_om, by b1_om, by b1_eq⟩⟩

set_option linter.unusedVariables false in
set_option maxHeartbeats 2400000 in
private theorem c2a_neg_gt_L0_cond {K : Type u} [Field K] [CharZero K]
    (v₁ v₂ v₃ : ℤ) {c₁ c₂ s : K}
    (hc1 : c₁ ≠ 0) (hc2 : c₂ ≠ 0) (hs : s ≠ 0)
    (hv1 : 0 ≤ v₁)
    (hv2 : v₂ = v₁)
    (hv3n : v₃ < 0)
    (hcmp : 0 < v₁ + v₃ + 1)
    (hv_nz1 : ((v₁ : K) - (v₃ : K) + (1 : K)) ≠ 0)
    (hv_nz2 : (v₃ : K) ≠ 0)
    (hs_nz1 : ((c₂ * (v₃ : K)) + s) ≠ 0) :
    B1StepStgCond ⟨.XE (.TL), .XR, .XE (.TL), .XL, .XL, .XE (.TR), .XL, .XE (.TE 0), .XR, .XL, .XL, .XL, .XE (.TE 0), .XL, .XL, .XL⟩ (v₁) (v₁) (v₃) (c₁) c₂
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
  try generalize h__d1 : ((v₁ : K) - (v₃ : K) + (1 : K)) = d__1 at *
  try generalize h__d3 : ((c₂ * (v₃ : K)) + s) = d__3 at *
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
private theorem c2a_neg_gt_L1_cond {K : Type u} [Field K] [CharZero K]
    (v₁ v₂ v₃ : ℤ) {c₁ c₂ s : K}
    (hc1 : c₁ ≠ 0) (hc2 : c₂ ≠ 0) (hs : s ≠ 0)
    (hv1 : 0 ≤ v₁)
    (hv2 : v₂ = v₁)
    (hv3n : v₃ < 0)
    (hcmp : 0 < v₁ + v₃ + 1)
    (hv_nz1 : ((v₁ : K) - (v₃ : K) + (1 : K)) ≠ 0)
    (hv_nz2 : (v₃ : K) ≠ 0)
    (hs_nz1 : ((c₂ * (v₃ : K)) + s) ≠ 0) :
    B1StepStgCond ⟨.XE (.TL), .XR, .XE (.TL), .XL, .XL, .XE (.TR), .XL, .XE (.TE 0), .XR, .XL, .XE (.TE 0), .XL, .XE (.TE 0), .XL, .XL, .XL⟩ (v₁) (v₁) (v₃) (c₁) c₂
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
  try generalize h__d1 : ((v₁ : K) - (v₃ : K) + (1 : K)) = d__1 at *
  try generalize h__d3 : ((c₂ * (v₃ : K)) + s) = d__3 at *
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
private theorem c2a_neg_gt_L2_cond {K : Type u} [Field K] [CharZero K]
    (v₁ v₂ v₃ : ℤ) {c₁ c₂ s : K}
    (hc1 : c₁ ≠ 0) (hc2 : c₂ ≠ 0) (hs : s ≠ 0)
    (hv1 : 0 ≤ v₁)
    (hv2 : v₂ = v₁)
    (hv3n : v₃ < 0)
    (hcmp : 0 < v₁ + v₃ + 1)
    (hv_nz1 : ((v₁ : K) - (v₃ : K) + (1 : K)) ≠ 0)
    (hv_nz2 : (v₃ : K) ≠ 0)
    (hs_nz1 : ((c₂ * (v₃ : K)) + s) ≠ 0) :
    B1StepStgCond ⟨.XE (.TL), .XR, .XE (.TL), .XL, .XL, .XE (.TR), .XL, .XL, .XR, .XL, .XR, .XL, .XE (.TE 1), .XL, .XE (.TR), .XE (.TE 1)⟩ (v₁) (v₁) (v₃) (c₁) c₂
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
  try generalize h__d1 : ((v₁ : K) - (v₃ : K) + (1 : K)) = d__1 at *
  try generalize h__d3 : ((c₂ * (v₃ : K)) + s) = d__3 at *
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
      ⟨by b1_om, by b1_om, by b1_om, by b1_zto, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (78732 : K) ≠ 0)) hv_nz2) hc1) hc1) hc1) hc1) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hs) hc2) hc2) hc2) hc2) hc2) hc2) hc2))⟩, by b1_jp,
      (by b1_om), by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-24 : K) ≠ 0)) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2) hc2))⟩, by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_zto, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-486 : K) ≠ 0)) hc1) hc1) hc1) hc1) hc1) hs_nz1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hs) hc2) hc2) hc2) hc2) hc2))⟩, by b1_jp⟩,
     ⟨⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (486 : K) ≠ 0)) hc1) hc1) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (486 : K) ≠ 0)) hc1) hc1) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (486 : K) ≠ 0)) hc1) hc1) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (162 : K) ≠ 0)) hv_nz2) hc1) hc1) (mul_ne_zero (hc2) hs)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (by norm_num : (-1 : K) ≠ 0), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-1 : K) ≠ 0)) hc2) hs_nz1) (mul_ne_zero (hc1) hs)), by b1_om, by b1_om, by b1_eq⟩,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp⟩⟩

set_option linter.unusedVariables false in
set_option maxHeartbeats 2400000 in
private theorem c2a_neg_gt_L3_cond {K : Type u} [Field K] [CharZero K]
    (v₁ v₂ v₃ : ℤ) {c₁ c₂ s : K}
    (hc1 : c₁ ≠ 0) (hc2 : c₂ ≠ 0) (hs : s ≠ 0)
    (hv1 : 0 ≤ v₁)
    (hv2 : v₂ = v₁)
    (hv3n : v₃ < 0)
    (hcmp : 0 < v₁ + v₃ + 1)
    (hv_nz1 : ((v₁ : K) - (v₃ : K) + (1 : K)) ≠ 0)
    (hv_nz2 : (v₃ : K) ≠ 0)
    (hs_nz1 : ((c₂ * (v₃ : K)) + s) ≠ 0) :
    B1StepStgCond ⟨.XE (.TL), .XR, .XE (.TL), .XL, .XL, .XE (.TR), .XL, .XE (.TE 0), .XR, .XL, .XL, .XL, .XL, .XE (.TR), .XL, .XE (.TR)⟩ (v₁) (v₁) (v₃) (c₁) c₂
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
  try generalize h__d1 : ((v₁ : K) - (v₃ : K) + (1 : K)) = d__1 at *
  try generalize h__d3 : ((c₂ * (v₃ : K)) + s) = d__3 at *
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
private theorem c2a_neg_gt_R0_cond {K : Type u} [Field K] [CharZero K]
    (v₁ v₂ v₃ : ℤ) {c₁ c₂ s : K}
    (hc1 : c₁ ≠ 0) (hc2 : c₂ ≠ 0) (hs : s ≠ 0)
    (hv1 : 0 ≤ v₁)
    (hv2 : v₂ = v₁)
    (hv3n : v₃ < 0)
    (hcmp : 0 < v₁ + v₃ + 1)
    (hv_nz1 : ((v₁ : K) - (v₃ : K) + (1 : K)) ≠ 0)
    (hv_nz2 : (v₃ : K) ≠ 0)
    (hs_nz1 : ((c₂ * (v₃ : K)) + s) ≠ 0) :
    B1StepStgCond ⟨.XE (.TL), .XR, .XE (.TL), .XL, .XL, .XE (.TR), .XL, .XE (.TE 0), .XE (.TL), .XL, .XL, .XL, .XL, .XE (.TE 0), .XL, .XE (.TE 0)⟩ (v₁) (v₁) (v₃) (c₁) c₂
      ⟨(-v₃), 0, (-v₁), (-v₁ + v₃ - 1)⟩ ⟨(-v₃), 0, (-v₁), (-v₁ + v₃ - 1)⟩ ⟨(-v₃), 0, 1, v₃⟩
      ⟨⟨2, 0, [(-(2 : K))]⟩, ⟨2, 1, [(-(4 : K) * c₁)]⟩, ⟨4, 0, [(((1 : K)) / (c₂))]⟩, ⟨4, 1, [((((2 : K) * c₁)) / (c₂))]⟩⟩
      ⟨⟨2, 0, [(-(2 : K))]⟩, ⟨2, 1, [(-(6 : K) * c₁)]⟩, ⟨4, 0, [(((1 : K)) / (c₂))]⟩, ⟨4, 1, [((((3 : K) * c₁)) / (c₂))]⟩⟩
      ⟨⟨2, 0, [(-(1 : K))]⟩, ⟨2, 1, [(((-(3 : K) * c₁)) / (s))]⟩, ⟨4, 0, [((s) / (c₂))]⟩, ⟨4, 1, [((((3 : K) * c₁)) / (c₂))]⟩⟩
      ⟨(v₁ - v₂ - v₃), (v₁ - v₂ - v₃), (-v₂), (-v₂ - 1)⟩ ⟨(-v₁ + v₂ - v₃), (v₂ - v₃ + 1), (-v₁), 0⟩ ⟨(-v₁ + v₂), (-v₁ + v₂ + v₃), (-v₁ + v₃), (-v₁ + 2 * v₃ - 1)⟩
      ⟨⟨2, 1, [(((-(4 : K) * c₁)) / (c₂))]⟩,
       ⟨2, 1, [(((-(6 : K) * c₁)) / (c₂))]⟩,
       ⟨2, 1, [(((-(3 : K) * c₁)) / (c₂))]⟩,
       ⟨2, 0, [(4 : K)]⟩,
       ⟨2, 0, [(((-(1 : K))) / (c₂)), ((((6 : K) * c₁)) / (c₂ * s))]⟩,
       ⟨2, 1, [(((-(6 : K) * c₁)) / (c₂ * c₂))]⟩,
       ⟨2, 1, [((((2 : K) * c₁ * s)) / (c₂ * c₂)), (((-(12 : K) * c₁ * c₁)) / (c₂ * c₂))]⟩,
       ⟨2, 2, [((((9 : K) * c₁ * c₁)) / (c₂ * c₂))]⟩,
       ⟨2, 1, [(((-(8 : K) * c₁)) / (c₂))]⟩,
       ⟨2, 3, [(((-(18 : K) * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂))]⟩,
       ⟨2, 3, [((((72 : K) * c₁ * c₁ * c₁)) / (c₂ * c₂))]⟩,
       ⟨2, 2, [(((-(36 : K) * c₁ * c₁)) / (c₂ * s))]⟩,
       ⟨2, 2, [(((-(12 : K) * c₁ * c₁)) / (c₂)), (((-(72 : K) * c₁ * c₁ * c₁)) / (c₂ * s))]⟩,
       ⟨2, 3, [(((-(72 : K) * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂))]⟩,
       ⟨2, 1, [((8 : K) * c₁)]⟩,
       ⟨2, 1, [(((-(2 : K) * c₁)) / (c₂))]⟩,
       ⟨2, -1, [(((-c₂ * c₂)) / ((6 : K) * c₁)), (((-c₂ * c₂)) / (s))]⟩,
       ⟨2, 1, [((((9 : K) * c₁)) / ((2 : K) * s))]⟩,
       ⟨2, 0, [(1 : K), (((-(6 : K) * c₁)) / (s))]⟩,
       ⟨2, 0, [(1 : K), ((((6 : K) * c₁)) / (s))]⟩,
       ⟨2, 0, [(1 : K), (((-(6 : K) * c₁)) / (s))]⟩,
       ⟨1, 0, [c₁]⟩,
       ⟨2, 0, [c₂, (((-(6 : K) * (v₁ : K) * c₁ * c₂)) / (s))]⟩,
       ⟨2, 0, [(1 : K), (((-(6 : K) * (v₃ : K) * c₁)) / (s))]⟩,
       ⟨2, 0, [c₁, ((((6 : K) * (v₁ : K) * c₁ * c₁)) / (s))]⟩,
       ⟨1, 0, [c₂]⟩,
       ⟨2, 0, [(1 : K), ((((6 : K) * (v₃ : K) * c₁)) / (s))]⟩,
       ⟨1, 0, [c₁]⟩,
       ⟨2, 0, [c₂, (((-(6 : K) * (v₁ : K) * c₁ * c₂)) / (s))]⟩,
       ⟨2, 0, [(1 : K), (((-(6 : K) * (v₃ : K) * c₁)) / (s))]⟩,
       ⟨1, 0, [(((-c₁)) / (c₂))]⟩,
       ⟨2, 0, [(3 : K), ((((6 : K) * (v₁ : K) * c₁ - (24 : K) * (v₃ : K) * c₁ + (6 : K) * c₁)) / (s))]⟩,
       ⟨2, 1, [((((6 : K) * c₁)) / (c₂)), ((((12 : K) * (v₁ : K) * c₁ * c₁ - (48 : K) * (v₃ : K) * c₁ * c₁ + (12 : K) * c₁ * c₁)) / (c₂ * s))]⟩,
       ⟨2, 1, [(((-(6 : K) * c₁ * c₁)) / (c₂ * c₂)), (((-(36 : K) * (v₁ : K) * c₁ * c₁ * c₁)) / (s * c₂ * c₂))]⟩,
       ⟨2, 0, [(1 : K), (((-(6 : K) * c₁)) / (c₂))]⟩,
       ⟨2, 2, [((((9 : K) * c₁ * c₁)) / (c₂ * c₂)), (((-(54 : K) * (v₃ : K) * c₁ * c₁ * c₁)) / (s * c₂ * c₂))]⟩,
       ⟨2, 3, [((((18 : K) * c₁ * c₁ * c₁ * s)) / (c₂ * c₂ * c₂)), (((-(108 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ - (108 : K) * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂))]⟩,
       ⟨1, 2, [((((9 : K) * c₁ * c₁)) / (c₂ * c₂))]⟩,
       ⟨2, 3, [(((-(18 : K) * c₁ * c₁ * c₁ * s)) / (c₂ * c₂ * c₂)), ((((108 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₂ + (108 : K) * c₁ * c₁ * c₁ * c₁ * c₂ + (108 : K) * c₁ * c₁ * c₁ * c₁ * s)) / (c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨2, 4, [((((108 : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂ * c₂ * c₂)), ((((648 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (648 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / (s * c₂ * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 4, [((((324 : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨2, 4, [(((-(72 : K) * c₁ * c₁ * c₁ * c₁ * s)) / (c₂ * c₂ * c₂ * c₂)), ((((216 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ + (216 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ + (216 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ - (216 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s)) / (c₂ * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨2, 3, [(((-(18 : K) * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂)), ((((108 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₂ + (108 : K) * c₁ * c₁ * c₁ * c₁ * s)) / (s * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨2, 3, [((((36 : K) * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂)), ((((108 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₂ - (324 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₂ + (108 : K) * c₁ * c₁ * c₁ * c₁ * c₂ + (108 : K) * c₁ * c₁ * c₁ * c₁ * s)) / (s * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 0, [(-(3 : K))]⟩,
       ⟨2, 0, [((((2 : K) * c₂ * s)) / ((3 : K) * c₁)), (-(6 : K) * (v₁ : K) * c₂ + (2 : K) * (v₃ : K) * c₂ - (2 : K) * c₂ + (2 : K) * s)]⟩,
       ⟨2, -1, [(((-c₂ * c₂)) / ((3 : K) * c₁ * c₁)), ((((v₁ : K) * c₂ * c₂ + (v₃ : K) * c₂ * c₂ - c₂ * c₂ - c₂ * s)) / (c₁ * s))]⟩,
       ⟨1, 0, [(((-(1 : K))) / ((3 : K)))]⟩,
       ⟨1, 0, [((((3 : K) * c₁)) / ((2 : K) * c₂ * s))]⟩,
       ⟨1, 1, [(((-(3 : K) * c₁ * c₁)) / (c₂ * c₂))]⟩,
       ⟨⟨1, 0, [(((-(4 : K))) / ((3 : K)))]⟩, ⟨1, 1, [((((12 : K) * c₁ * c₁)) / (c₂ * s))]⟩, ⟨1, 0, [(((1 : K)) / ((3 : K) * c₂))]⟩, ⟨1, 1, [(((-(3 : K) * c₁ * c₁)) / (s * c₂ * c₂))]⟩⟩,
       ⟨⟨1, 0, [(-(3 : K))]⟩, ⟨1, 0, [(((-(3 : K) * c₁)) / ((2 : K)))]⟩, ⟨1, 1, [(((-(6 : K) * c₁)) / (c₂ * c₂))]⟩, ⟨1, 1, [(((-(3 : K) * c₁ * c₁)) / (c₂ * c₂))]⟩⟩,
       ⟨⟨2, 0, [((((2 : K) * c₂ * s)) / ((3 : K) * c₁)), (-(6 : K) * (v₁ : K) * c₂ + (2 : K) * (v₃ : K) * c₂ - (2 : K) * c₂ + (2 : K) * s)]⟩, ⟨2, 1, [((3 : K) * c₂), (((-(27 : K) * (v₁ : K) * c₁ * c₂ + (9 : K) * (v₃ : K) * c₁ * c₂ - (9 : K) * c₁ * c₂ + (9 : K) * c₁ * s)) / (s))]⟩, ⟨2, 0, [(((-(2 : K) * s)) / ((3 : K) * c₁)), ((((2 : K) * (v₁ : K) * c₂ + (2 : K) * (v₃ : K) * c₂ + (2 : K) * c₂ - (2 : K) * s)) / (c₂))]⟩, ⟨2, 1, [(-(3 : K)), ((((9 : K) * (v₁ : K) * c₁ * c₂ + (9 : K) * (v₃ : K) * c₁ * c₂ - (9 : K) * c₁ * c₂ - (9 : K) * c₁ * s)) / (c₂ * s))]⟩⟩⟩ := by
  dsimp (config := { zeta := true, beta := true, iota := true, proj := true }) only [B1StepStgCond]
  try generalize h__d1 : ((v₁ : K) - (v₃ : K) + (1 : K)) = d__1 at *
  try generalize h__d3 : ((c₂ * (v₃ : K)) + s) = d__3 at *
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
      ⟨by b1_om, by b1_om, by b1_om, by b1_zto, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-72 : K) ≠ 0)) hs) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2) hc2))⟩, by b1_jp,
      (by b1_om), by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_zto, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (36 : K) ≠ 0)) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2))⟩, by b1_jp⟩,
     ⟨⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-108 : K) ≠ 0)) hc1) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-108 : K) ≠ 0)) hc1) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-108 : K) ≠ 0)) hc1) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (by norm_num : (-3 : K) ≠ 0), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (2 : K) ≠ 0)) hc2) hs) (mul_ne_zero ((by norm_num : (3 : K) ≠ 0)) hc1)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-1 : K) ≠ 0)) hc2) hc2) (mul_ne_zero (mul_ne_zero ((by norm_num : (3 : K) ≠ 0)) hc1) hc1)), by b1_om, by b1_om, by b1_eq⟩,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp⟩⟩

set_option linter.unusedVariables false in
set_option maxHeartbeats 2400000 in
private theorem c2a_neg_gt_R1_cond {K : Type u} [Field K] [CharZero K]
    (v₁ v₂ v₃ : ℤ) {c₁ c₂ s : K}
    (hc1 : c₁ ≠ 0) (hc2 : c₂ ≠ 0) (hs : s ≠ 0)
    (hv1 : 0 ≤ v₁)
    (hv2 : v₂ = v₁)
    (hv3n : v₃ < 0)
    (hcmp : 0 < v₁ + v₃ + 1)
    (hv_nz1 : ((v₁ : K) - (v₃ : K) + (1 : K)) ≠ 0)
    (hv_nz2 : (v₃ : K) ≠ 0)
    (hs_nz1 : ((c₂ * (v₃ : K)) + s) ≠ 0) :
    B1StepStgCond ⟨.XE (.TL), .XR, .XE (.TL), .XL, .XL, .XE (.TR), .XL, .XL, .XR, .XL, .XL, .XL, .XE (.TE 1), .XL, .XL, .XL⟩ (v₁) (v₁) (v₃) (c₁) c₂
      ⟨(-v₃), 0, (-v₁), (-v₁ + v₃ - 1)⟩ ⟨(-v₃), 0, (-v₁), (-v₁ + v₃ - 1)⟩ ⟨(-v₁ + v₂), (-v₁ + v₂ + v₃), (-v₁ + v₃), (-v₁ + 2 * v₃ - 1)⟩
      ⟨⟨2, 0, [(-(3 : K))]⟩, ⟨2, 1, [(((-(3 : K) * c₁)) / ((2 : K)))]⟩, ⟨4, 0, [(((2 : K)) / (c₂))]⟩, ⟨4, 1, [((c₁) / (c₂))]⟩⟩
      ⟨⟨2, 0, [(-(4 : K))]⟩, ⟨2, 1, [(((-(4 : K) * c₁)) / ((3 : K)))]⟩, ⟨4, 0, [(((3 : K)) / (c₂))]⟩, ⟨4, 1, [((c₁) / (c₂))]⟩⟩
      ⟨⟨2, 0, [((((2 : K) * c₂ * s)) / ((3 : K) * c₁)), (-(6 : K) * (v₁ : K) * c₂ + (2 : K) * (v₃ : K) * c₂ - (2 : K) * c₂ + (2 : K) * s)]⟩, ⟨2, 1, [((3 : K) * c₂), (((-(27 : K) * (v₁ : K) * c₁ * c₂ + (9 : K) * (v₃ : K) * c₁ * c₂ - (9 : K) * c₁ * c₂ + (9 : K) * c₁ * s)) / (s))]⟩, ⟨2, 0, [(((-(2 : K) * s)) / ((3 : K) * c₁)), ((((2 : K) * (v₁ : K) * c₂ + (2 : K) * (v₃ : K) * c₂ + (2 : K) * c₂ - (2 : K) * s)) / (c₂))]⟩, ⟨2, 1, [(-(3 : K)), ((((9 : K) * (v₁ : K) * c₁ * c₂ + (9 : K) * (v₃ : K) * c₁ * c₂ - (9 : K) * c₁ * c₂ - (9 : K) * c₁ * s)) / (c₂ * s))]⟩⟩
      ⟨(2 * v₁ - 2 * v₂ - 2 * v₃), (3 * v₁ - 2 * v₂ - 2 * v₃ + 1), (-v₂), (v₁ - v₂)⟩ ⟨(-2 * v₁ + 2 * v₂), (v₁ + v₂ - v₃ + 2), (-2 * v₁ + v₃ - 1), (v₁ - v₂)⟩ ⟨(-3 * v₁ + 2 * v₂ + v₃ - 1), (-3 * v₁ + 2 * v₂ + 2 * v₃ - 1), (-3 * v₁ + v₂ + 2 * v₃ - 1), (-3 * v₁ + v₂ + 3 * v₃ - 2)⟩
      ⟨⟨2, 1, [(((-(3 : K) * c₁)) / (c₂))]⟩,
       ⟨2, 1, [(((-(4 : K) * c₁)) / (c₂))]⟩,
       ⟨2, 1, [(((-(2 : K) * c₂ * s)) / (c₁)), ((24 : K) * (v₁ : K) * c₂ - (12 : K) * s)]⟩,
       ⟨2, 0, [(12 : K)]⟩,
       ⟨2, 0, [((((4 : K) * s)) / ((3 : K) * c₁)), (((-(12 : K) * (v₁ : K) * c₂ + (4 : K) * (v₃ : K) * c₂ - (31 : K) * c₂ + (4 : K) * s)) / (c₂))]⟩,
       ⟨2, 1, [(((27 : K)) / (c₂)), (((-(81 : K) * (v₁ : K) * c₁ * c₂ - (81 : K) * (v₃ : K) * c₁ * c₂ + (81 : K) * c₁ * c₂ + (81 : K) * c₁ * s)) / (s * c₂ * c₂))]⟩,
       ⟨2, 1, [(((-(2 : K) * s)) / ((3 : K) * c₂)), ((((4 : K) * (v₁ : K) * c₁ * c₂ + (4 : K) * (v₃ : K) * c₁ * c₂ + (31 : K) * c₁ * c₂ - (4 : K) * c₁ * s)) / ((2 : K) * c₂ * c₂))]⟩,
       ⟨2, 2, [(((-(3 : K) * c₁)) / (c₂)), ((((9 : K) * (v₁ : K) * c₁ * c₁ * c₂ + (9 : K) * (v₃ : K) * c₁ * c₁ * c₂ - (9 : K) * c₁ * c₁ * c₂ - (9 : K) * c₁ * c₁ * s)) / (s * c₂ * c₂))]⟩,
       ⟨2, 1, [((8 : K) * s), (((-(72 : K) * (v₁ : K) * c₁ * c₂ + (24 : K) * (v₃ : K) * c₁ * c₂ - (24 : K) * c₁ * c₂ + (24 : K) * c₁ * s)) / (c₂))]⟩,
       ⟨2, 3, [(((-(2 : K) * c₁ * s)) / (c₂)), ((((24 : K) * (v₁ : K) * c₁ * c₁ * c₂ - (12 : K) * c₁ * c₁ * s)) / (c₂ * c₂))]⟩,
       ⟨2, 3, [(((-(18 : K) * c₁ * c₁)) / (c₂)), ((((54 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₂ + (54 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₂ - (54 : K) * c₁ * c₁ * c₁ * c₂ - (54 : K) * c₁ * c₁ * c₁ * s)) / (s * c₂ * c₂))]⟩,
       ⟨2, 2, [((36 : K) * c₁), (((-(324 : K) * (v₁ : K) * c₁ * c₁ * c₂ + (108 : K) * (v₃ : K) * c₁ * c₁ * c₂ - (108 : K) * c₁ * c₁ * c₂ + (108 : K) * c₁ * c₁ * s)) / (c₂ * s))]⟩,
       ⟨2, 2, [((((8 : K) * c₁ * s)) / ((9 : K))), (((-(24 : K) * (v₁ : K) * c₁ * c₁ * c₂ + (8 : K) * (v₃ : K) * c₁ * c₁ * c₂ + (46 : K) * c₁ * c₁ * c₂ + (8 : K) * c₁ * c₁ * s)) / ((3 : K) * c₂))]⟩,
       ⟨2, 3, [(((-(24 : K) * c₁ * s)) / (c₂)), ((((288 : K) * (v₁ : K) * c₁ * c₁ * c₂ - (144 : K) * c₁ * c₁ * s)) / (c₂ * c₂))]⟩,
       ⟨2, 1, [((6 : K) * c₁)]⟩,
       ⟨2, 1, [((((2 : K) * s)) / ((3 : K))), (((-(6 : K) * (v₁ : K) * c₁ * c₂ + (2 : K) * (v₃ : K) * c₁ * c₂ - (2 : K) * c₁ * c₂ + (2 : K) * c₁ * s)) / (c₂))]⟩,
       ⟨2, -1, [((c₂) / ((27 : K))), ((((4 : K) * (v₁ : K) * c₁ * c₂ + (4 : K) * (v₃ : K) * c₁ * c₂ + (23 : K) * c₁ * c₂ - (4 : K) * c₁ * s)) / ((36 : K) * s))]⟩,
       ⟨2, 1, [((((9 : K) * c₁)) / ((2 : K) * s))]⟩,
       ⟨2, 0, [(1 : K), (((-(81 : K) * c₁)) / ((4 : K) * s))]⟩,
       ⟨2, 0, [(1 : K), ((((81 : K) * c₁)) / ((4 : K) * s))]⟩,
       ⟨2, 0, [(1 : K), (((-(105 : K) * c₁)) / ((4 : K) * s))]⟩,
       ⟨2, 0, [c₁, (((-(81 : K) * (v₁ : K) * c₁ * c₁)) / ((4 : K) * s))]⟩,
       ⟨2, 0, [c₂, (((-(81 : K) * (v₁ : K) * c₁ * c₂)) / ((4 : K) * s))]⟩,
       ⟨1, 0, [(1 : K)]⟩,
       ⟨2, 0, [c₁, ((((81 : K) * (v₁ : K) * c₁ * c₁)) / ((4 : K) * s))]⟩,
       ⟨2, 0, [c₂, ((((81 : K) * (v₁ : K) * c₁ * c₂)) / ((4 : K) * s))]⟩,
       ⟨1, 0, [(1 : K)]⟩,
       ⟨1, 0, [c₁]⟩,
       ⟨2, 0, [c₂, (((-(105 : K) * (v₁ : K) * c₁ * c₂)) / ((4 : K) * s))]⟩,
       ⟨2, 0, [(1 : K), (((-(105 : K) * (v₃ : K) * c₁)) / ((4 : K) * s))]⟩,
       ⟨2, 0, [((((4 : K) * s)) / ((3 : K))), (((-(39 : K) * (v₁ : K) * c₁ * c₂ + (4 : K) * (v₃ : K) * c₁ * c₂ - (31 : K) * c₁ * c₂ + (4 : K) * c₁ * s)) / (c₂))]⟩,
       ⟨2, 0, [((((4 : K) * c₂ * s)) / ((3 : K) * c₁)), (-(39 : K) * (v₁ : K) * c₂ + (4 : K) * (v₃ : K) * c₂ - (31 : K) * c₂ + (4 : K) * s)]⟩,
       ⟨2, 1, [(((-(8 : K) * c₂ * s * s)) / ((9 : K) * c₁)), ((((102 : K) * (v₁ : K) * c₂ * s - (16 : K) * (v₃ : K) * c₂ * s + (70 : K) * c₂ * s - (16 : K) * s * s)) / ((3 : K)))]⟩,
       ⟨2, 1, [((((27 : K) * c₁)) / (c₂)), ((((1863 : K) * (v₁ : K) * c₁ * c₁ * c₂ - (324 : K) * (v₃ : K) * c₁ * c₁ * c₂ + (324 : K) * c₁ * c₁ * c₂ + (324 : K) * c₁ * c₁ * s)) / ((4 : K) * s * c₂ * c₂))]⟩,
       ⟨2, 1, [(27 : K), ((((1863 : K) * (v₁ : K) * c₁ * c₂ - (324 : K) * (v₃ : K) * c₁ * c₂ + (324 : K) * c₁ * c₂ + (324 : K) * c₁ * s)) / ((4 : K) * c₂ * s))]⟩,
       ⟨2, 2, [(((-(3 : K) * c₁)) / (c₂)), ((((36 : K) * (v₁ : K) * c₁ * c₁ * c₂ + (351 : K) * (v₃ : K) * c₁ * c₁ * c₂ - (36 : K) * c₁ * c₁ * c₂ - (36 : K) * c₁ * c₁ * s)) / ((4 : K) * s * c₂ * c₂))]⟩,
       ⟨2, 3, [((((2 : K) * c₁ * s)) / (c₂)), (((-(129 : K) * (v₁ : K) * c₁ * c₁ * c₂ - (24 : K) * (v₃ : K) * c₁ * c₁ * c₂ - (81 : K) * c₁ * c₁ * c₂ + (24 : K) * c₁ * c₁ * s)) / ((2 : K) * c₂ * c₂))]⟩,
       ⟨1, 2, [(((-(3 : K) * c₁)) / (c₂))]⟩,
       ⟨2, 4, [(((-(54 : K) * c₁ * s)) / (c₂)), ((((1620 : K) * (v₁ : K) * c₁ * c₁ * c₂ + (972 : K) * (v₃ : K) * c₁ * c₁ * c₂ + (1863 : K) * c₁ * c₁ * c₂ - (972 : K) * c₁ * c₁ * s)) / ((2 : K) * c₂ * c₂))]⟩,
       ⟨1, 4, [(((-(54 : K) * c₁ * c₁ * s)) / (c₂ * c₂))]⟩,
       ⟨1, 5, [(((-(1458 : K) * (v₁ : K) * c₁ * c₁ * s + (1458 : K) * (v₃ : K) * c₁ * c₁ * s - (1458 : K) * c₁ * c₁ * s)) / (c₂))]⟩,
       ⟨1, 5, [(((-(36 : K) * c₁ * s * s)) / (c₂))]⟩,
       ⟨1, 4, [(((-(54 : K) * c₁ * s)) / (c₂))]⟩,
       ⟨1, 4, [(((-(54 : K) * c₁ * s)) / (c₂))]⟩,
       ⟨1, 1, [(-(27 : K) * (v₁ : K) * c₂ + (27 : K) * (v₃ : K) * c₂ - (27 : K) * c₂)]⟩,
       ⟨1, 1, [(((-(2 : K) * c₂ * s)) / ((3 : K) * c₁))]⟩,
       ⟨1, 0, [(((-c₂)) / (c₁))]⟩,
       ⟨1, -1, [(((-(1 : K))) / ((27 : K) * c₂ * ((v₁ : K) - (v₃ : K) + (1 : K))))]⟩,
       ⟨1, -1, [(((-(3 : K) * c₁)) / ((2 : K) * c₂ * s))]⟩,
       ⟨1, 0, [(((-c₁)) / (c₂))]⟩,
       ⟨⟨1, -1, [(((-(4 : K))) / ((9 : K) * c₂ * ((v₁ : K) - (v₃ : K) + (1 : K))))]⟩, ⟨1, 0, [(((-(9 : K) * c₁ * c₁)) / (c₂ * s))]⟩, ⟨1, -1, [(((-(4 : K) * s)) / ((81 : K) * c₁ * c₂ * ((v₁ : K) - (v₃ : K) + (1 : K))))]⟩, ⟨1, 0, [(((-c₁)) / (c₂))]⟩⟩,
       ⟨⟨1, 1, [(-(27 : K) * (v₁ : K) * c₂ + (27 : K) * (v₃ : K) * c₂ - (27 : K) * c₂)]⟩, ⟨1, 0, [((v₁ : K) * c₁ * c₂ - (v₃ : K) * c₁ * c₂ + c₁ * c₂)]⟩, ⟨1, 1, [(((27 : K)) / (c₂))]⟩, ⟨1, 0, [(((-c₁)) / (c₂))]⟩⟩,
       ⟨⟨1, 1, [(((-(2 : K) * c₂ * s)) / ((3 : K) * c₁))]⟩, ⟨1, 2, [(-(3 : K) * c₂)]⟩, ⟨1, 1, [((((2 : K) * s)) / ((3 : K) * c₁))]⟩, ⟨1, 2, [(3 : K)]⟩⟩⟩ := by
  dsimp (config := { zeta := true, beta := true, iota := true, proj := true }) only [B1StepStgCond]
  try generalize h__d1 : ((v₁ : K) - (v₃ : K) + (1 : K)) = d__1 at *
  try generalize h__d3 : ((c₂ * (v₃ : K)) + s) = d__3 at *
  refine ⟨⟨by omega, by omega, by omega, by omega, by omega, by omega,
      by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
      by omega, by omega, by omega, by omega⟩,
     ⟨by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero ((by norm_num : (4 : K) ≠ 0)) hs) (mul_ne_zero ((by norm_num : (3 : K) ≠ 0)) hc1))⟩, by b1_jp,
      (by b1_om), by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero ((by norm_num : (-2 : K) ≠ 0)) hs) (mul_ne_zero ((by norm_num : (3 : K) ≠ 0)) hc2))⟩, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (8 : K) ≠ 0)) hc1) hs) ((by norm_num : (9 : K) ≠ 0)))⟩, by b1_jp,
      (by b1_om), by b1_jp⟩,
     ⟨⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-24 : K) ≠ 0)) hc1) hs) (hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-24 : K) ≠ 0)) hc1) hs) (hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-24 : K) ≠ 0)) hc1) hs) (hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal mul_ne_zero ((by norm_num : (8 : K) ≠ 0)) hs, by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal mul_ne_zero ((by norm_num : (8 : K) ≠ 0)) hs, by b1_om, by b1_om, by b1_eq⟩,
      by b1_jp,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero ((by norm_num : (-3 : K) ≠ 0)) hc1) (hc2)), by b1_om, by b1_om, by b1_eq⟩⟩,
     ⟨by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev⟩,
     ⟨by b1_jp, (by b1_om), by b1_jp, by b1_jp,
      by b1_jp, (by b1_om), by b1_jp,
      by b1_jp, by b1_jp, (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_zto, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-1458 : K) ≠ 0)) hs) hc1) hc1) hv_nz1) (hc2))⟩, by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp⟩,
     ⟨⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (54 : K) ≠ 0)) hs) hc1) hc1) (mul_ne_zero (hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (54 : K) ≠ 0)) hs) hc1) hc1) (mul_ne_zero (hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (54 : K) ≠ 0)) hs) hc1) hc1) (mul_ne_zero (hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal mul_ne_zero (mul_ne_zero ((by norm_num : (-27 : K) ≠ 0)) hc2) hv_nz1, by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-2 : K) ≠ 0)) hc2) hs) (mul_ne_zero ((by norm_num : (3 : K) ≠ 0)) hc1)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero ((by norm_num : (-1 : K) ≠ 0)) hc2) (hc1)), by b1_om, by b1_om, by b1_eq⟩,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp⟩⟩

set_option linter.unusedVariables false in
set_option maxHeartbeats 2400000 in
private theorem c2a_neg_gt_R2_cond {K : Type u} [Field K] [CharZero K]
    (v₁ v₂ v₃ : ℤ) {c₁ c₂ s : K}
    (hc1 : c₁ ≠ 0) (hc2 : c₂ ≠ 0) (hs : s ≠ 0)
    (hv1 : 0 ≤ v₁)
    (hv2 : v₂ = v₁)
    (hv3n : v₃ < 0)
    (hcmp : 0 < v₁ + v₃ + 1)
    (hv_nz1 : ((v₁ : K) - (v₃ : K) + (1 : K)) ≠ 0)
    (hv_nz2 : (v₃ : K) ≠ 0)
    (hs_nz1 : ((c₂ * (v₃ : K)) + s) ≠ 0) :
    B1StepStgCond ⟨.XE (.TL), .XR, .XE (.TL), .XL, .XL, .XE (.TR), .XL, .XR, .XR, .XR, .XE (.TR), .XL, .XL, .XL, .XL, .XL⟩ (v₁) (v₁) (v₃) (c₁) c₂
      ⟨(-v₃), 0, (-v₁), (-v₁ + v₃ - 1)⟩ ⟨(-2 * v₁ + 2 * v₂), (v₁ + v₂ - v₃ + 2), (-2 * v₁ + v₃ - 1), (v₁ - v₂)⟩ ⟨(-v₁ + v₂ - v₃), (v₂ - v₃ + 1), (-v₁), 0⟩
      ⟨⟨2, 0, [(-(2 : K))]⟩, ⟨2, 1, [(-(2 : K) * c₁)]⟩, ⟨4, 0, [(((1 : K)) / (c₂))]⟩, ⟨4, 1, [((c₁) / (c₂))]⟩⟩
      ⟨⟨1, 1, [(-(27 : K) * (v₁ : K) * c₂ + (27 : K) * (v₃ : K) * c₂ - (27 : K) * c₂)]⟩, ⟨1, 0, [((v₁ : K) * c₁ * c₂ - (v₃ : K) * c₁ * c₂ + c₁ * c₂)]⟩, ⟨1, 1, [(((27 : K)) / (c₂))]⟩, ⟨1, 0, [(((-c₁)) / (c₂))]⟩⟩
      ⟨⟨1, 0, [(-(3 : K))]⟩, ⟨1, 0, [(((-(3 : K) * c₁)) / ((2 : K)))]⟩, ⟨1, 1, [(((-(6 : K) * c₁)) / (c₂ * c₂))]⟩, ⟨1, 1, [(((-(3 : K) * c₁ * c₁)) / (c₂ * c₂))]⟩⟩
      ⟨(-v₃), (v₁ + 1), (-v₂ - v₃), (v₁ - v₂)⟩ ⟨(-2 * v₁ + 2 * v₂), (v₁ + v₂ + 2), (-2 * v₁ - 1), (v₁ - v₂)⟩ ⟨(-3 * v₁ + 2 * v₂ - 1), (v₂ - v₃ + 1), (-3 * v₁ + v₂ + v₃ - 1), 0⟩
      ⟨⟨1, 1, [(((-(2 : K) * c₁)) / (c₂))]⟩,
       ⟨1, 1, [((27 : K) * (v₁ : K) * c₁ - (27 : K) * (v₃ : K) * c₁ + (27 : K) * c₁)]⟩,
       ⟨1, 1, [((((9 : K) * c₁ * c₁)) / (c₂ * c₂))]⟩,
       ⟨1, 1, [((54 : K) * (v₁ : K) * c₂ - (54 : K) * (v₃ : K) * c₂ + (54 : K) * c₂)]⟩,
       ⟨1, 0, [(((-(3 : K))) / (c₂))]⟩,
       ⟨1, 2, [((((162 : K) * c₁ * c₁)) / (c₂ * c₂ * c₂))]⟩,
       ⟨1, 2, [(((-(6 : K) * c₁ * c₁)) / (c₂ * c₂ * c₂))]⟩,
       ⟨1, 1, [((((3 : K) * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂))]⟩,
       ⟨1, 2, [(-(162 : K) * (v₁ : K) * c₁ + (162 : K) * (v₃ : K) * c₁ - (162 : K) * c₁)]⟩,
       ⟨1, 2, [(((-(9 : K) * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 3, [((((162 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ - (162 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ + (162 : K) * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂))]⟩,
       ⟨1, 1, [((81 : K) * (v₁ : K) * c₁ * c₁ - (81 : K) * (v₃ : K) * c₁ * c₁ + (81 : K) * c₁ * c₁)]⟩,
       ⟨1, 1, [((3 : K) * (v₁ : K) * c₁ * c₁ - (3 : K) * (v₃ : K) * c₁ * c₁ + (3 : K) * c₁ * c₁)]⟩,
       ⟨1, 3, [(((-(486 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ + (486 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ - (486 : K) * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂))]⟩,
       ⟨1, 2, [((54 : K) * (v₁ : K) * c₁ * c₂ - (54 : K) * (v₃ : K) * c₁ * c₂ + (54 : K) * c₁ * c₂)]⟩,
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
       ⟨1, 1, [((54 : K) * (v₁ : K) * c₂ - (54 : K) * (v₃ : K) * c₂ + (54 : K) * c₂)]⟩,
       ⟨1, 2, [((162 : K) * (v₁ : K) * c₁ - (162 : K) * (v₃ : K) * c₁ + (162 : K) * c₁)]⟩,
       ⟨1, 2, [((((162 : K) * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂))]⟩,
       ⟨1, 2, [((((162 : K) * c₁ * c₁)) / (c₂ * c₂))]⟩,
       ⟨1, 1, [((((3 : K) * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂))]⟩,
       ⟨1, 3, [(((-(18 : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 2, [(((-(6 : K) * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂))]⟩,
       ⟨1, 4, [(((-(972 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 4, [(((-(1458 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂ * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 5, [(((-(78732 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (78732 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (78732 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 5, [((((2916 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂ * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 4, [(((-(1458 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 4, [(((-(1458 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 1, [(-(54 : K) * (v₁ : K) * c₂ + (54 : K) * (v₃ : K) * c₂ - (54 : K) * c₂)]⟩,
       ⟨1, 1, [(2 : K)]⟩,
       ⟨1, 0, [(((-c₂)) / (c₁))]⟩,
       ⟨1, -1, [(((-(1 : K))) / ((54 : K) * c₂ * ((v₁ : K) - (v₃ : K) + (1 : K))))]⟩,
       ⟨1, -1, [(((1 : K)) / ((2 : K)))]⟩,
       ⟨1, 0, [(((-c₁)) / (c₂))]⟩,
       ⟨⟨1, 0, [(-(1 : K))]⟩, ⟨1, 1, [((27 : K) * (v₁ : K) * c₁ * c₂ - (27 : K) * (v₃ : K) * c₁ * c₂ + (27 : K) * c₁ * c₂)]⟩, ⟨1, -1, [(((1 : K)) / ((18 : K) * c₂ * c₂ * ((v₁ : K) - (v₃ : K) + (1 : K))))]⟩, ⟨1, 0, [(((-(3 : K) * c₁)) / ((2 : K) * c₂))]⟩⟩,
       ⟨⟨1, 1, [(-(54 : K) * (v₁ : K) * c₂ + (54 : K) * (v₃ : K) * c₂ - (54 : K) * c₂)]⟩, ⟨1, -1, [((((v₁ : K) * c₂ * c₂ * c₂ - (v₃ : K) * c₂ * c₂ * c₂ + c₂ * c₂ * c₂)) / ((3 : K) * c₁))]⟩, ⟨1, 2, [((((162 : K) * c₁ * c₁)) / (c₂ * c₂ * c₂))]⟩, ⟨1, 0, [(((-c₁)) / (c₂))]⟩⟩,
       ⟨⟨1, 1, [(2 : K)]⟩, ⟨1, 0, [(-c₁)]⟩, ⟨1, 2, [((((6 : K) * c₁)) / (c₂ * c₂))]⟩, ⟨1, 1, [(((-(3 : K) * c₁ * c₁)) / (c₂ * c₂))]⟩⟩⟩ := by
  dsimp (config := { zeta := true, beta := true, iota := true, proj := true }) only [B1StepStgCond]
  try generalize h__d1 : ((v₁ : K) - (v₃ : K) + (1 : K)) = d__1 at *
  try generalize h__d3 : ((c₂ * (v₃ : K)) + s) = d__3 at *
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
      ⟨by b1_om, by b1_nz_goal mul_ne_zero (mul_ne_zero ((by norm_num : (-162 : K) ≠ 0)) hc1) hv_nz1, by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal mul_ne_zero (mul_ne_zero ((by norm_num : (-162 : K) ≠ 0)) hc1) hv_nz1, by b1_om, by b1_om, by b1_eq⟩,
      by b1_jp,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (3 : K) ≠ 0)) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩⟩,
     ⟨by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev⟩,
     ⟨by b1_jp, (by b1_om), by b1_jp, by b1_jp,
      by b1_jp, (by b1_om), by b1_jp,
      by b1_jp, by b1_jp, (by b1_om), by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-972 : K) ≠ 0)) hc1) hc1) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2) hc2) hc2) hc2))⟩, by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp⟩,
     ⟨⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (1458 : K) ≠ 0)) hc1) hc1) hc1) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2) hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (1458 : K) ≠ 0)) hc1) hc1) hc1) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2) hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (1458 : K) ≠ 0)) hc1) hc1) hc1) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2) hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal mul_ne_zero (mul_ne_zero ((by norm_num : (-54 : K) ≠ 0)) hc2) hv_nz1, by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (by norm_num : (2 : K) ≠ 0), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero ((by norm_num : (-1 : K) ≠ 0)) hc2) (hc1)), by b1_om, by b1_om, by b1_eq⟩,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp⟩⟩

set_option linter.unusedVariables false in
set_option maxHeartbeats 2400000 in
private theorem c2a_neg_gt_R3_cond {K : Type u} [Field K] [CharZero K]
    (v₁ v₂ v₃ : ℤ) {c₁ c₂ s : K}
    (hc1 : c₁ ≠ 0) (hc2 : c₂ ≠ 0) (hs : s ≠ 0)
    (hv1 : 0 ≤ v₁)
    (hv2 : v₂ = v₁)
    (hv3n : v₃ < 0)
    (hcmp : 0 < v₁ + v₃ + 1)
    (hv_nz1 : ((v₁ : K) - (v₃ : K) + (1 : K)) ≠ 0)
    (hv_nz2 : (v₃ : K) ≠ 0)
    (hs_nz1 : ((c₂ * (v₃ : K)) + s) ≠ 0) :
    B1StepStgCond ⟨.XE (.TL), .XR, .XE (.TL), .XL, .XL, .XE (.TR), .XL, .XE (.TE 0), .XR, .XL, .XE (.TE 0), .XL, .XE (.TE 0), .XL, .XL, .XL⟩ (v₁) (v₁) (v₃) (c₁) c₂
      ⟨(-v₃), (v₁ + 1), (-v₂ - v₃), (v₁ - v₂)⟩ ⟨(2 * v₁ - 2 * v₂ - 2 * v₃), (3 * v₁ - 2 * v₂ - 2 * v₃ + 1), (-v₂), (v₁ - v₂)⟩ ⟨(v₁ - v₂ - v₃), (v₁ - v₂ - v₃), (-v₂), (-v₂ - 1)⟩
      ⟨⟨1, 0, [(-(1 : K))]⟩, ⟨1, 1, [((27 : K) * (v₁ : K) * c₁ * c₂ - (27 : K) * (v₃ : K) * c₁ * c₂ + (27 : K) * c₁ * c₂)]⟩, ⟨1, -1, [(((1 : K)) / ((18 : K) * c₂ * c₂ * ((v₁ : K) - (v₃ : K) + (1 : K))))]⟩, ⟨1, 0, [(((-(3 : K) * c₁)) / ((2 : K) * c₂))]⟩⟩
      ⟨⟨1, -1, [(((-(4 : K))) / ((9 : K) * c₂ * ((v₁ : K) - (v₃ : K) + (1 : K))))]⟩, ⟨1, 0, [(((-(9 : K) * c₁ * c₁)) / (c₂ * s))]⟩, ⟨1, -1, [(((-(4 : K) * s)) / ((81 : K) * c₁ * c₂ * ((v₁ : K) - (v₃ : K) + (1 : K))))]⟩, ⟨1, 0, [(((-c₁)) / (c₂))]⟩⟩
      ⟨⟨1, 0, [(((-(4 : K))) / ((3 : K)))]⟩, ⟨1, 1, [((((12 : K) * c₁ * c₁)) / (c₂ * s))]⟩, ⟨1, 0, [(((1 : K)) / ((3 : K) * c₂))]⟩, ⟨1, 1, [(((-(3 : K) * c₁ * c₁)) / (s * c₂ * c₂))]⟩⟩
      ⟨(v₁ - v₂ - v₃), (3 * v₁ - 2 * v₂ - v₃ + 1), (-v₂), (2 * v₁ - 2 * v₂)⟩ ⟨(v₁ - v₂ - 2 * v₃), (2 * v₁ - v₃ + 2), (-2 * v₂ - v₃ - 1), (v₁ - v₂)⟩ ⟨(-v₃), (-v₃), (-v₂), (-v₂ - 1)⟩
      ⟨⟨1, 0, [((((3 : K) * c₁)) / ((2 : K) * c₂))]⟩,
       ⟨1, -1, [((((4 : K) * c₁)) / ((9 : K) * c₂ * c₂ * ((v₁ : K) - (v₃ : K) + (1 : K))))]⟩,
       ⟨1, 1, [((((4 : K) * c₁ * c₁)) / (s * c₂ * c₂))]⟩,
       ⟨1, -1, [(((4 : K)) / ((9 : K) * c₂ * ((v₁ : K) - (v₃ : K) + (1 : K))))]⟩,
       ⟨1, -1, [(((-(2 : K))) / ((27 : K) * c₂ * c₂ * ((v₁ : K) - (v₃ : K) + (1 : K))))]⟩,
       ⟨1, 0, [(((-(4 : K) * c₁)) / ((27 : K) * c₂ * c₂ * c₂ * ((v₁ : K) - (v₃ : K) + (1 : K))))]⟩,
       ⟨1, 0, [(((-c₁)) / ((2 : K) * c₂ * c₂))]⟩,
       ⟨1, 1, [((((3 : K) * c₁ * c₁ * c₁)) / (s * c₂ * c₂ * c₂))]⟩,
       ⟨1, -1, [((((8 : K) * c₁)) / ((9 : K) * c₂ * c₂ * ((v₁ : K) - (v₃ : K) + (1 : K))))]⟩,
       ⟨1, 1, [((((6 : K) * c₁ * c₁ * c₁ * c₁)) / (s * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 1, [(((-(36 : K) * c₁ * c₁ * c₁ * c₁)) / (s * c₂ * c₂ * c₂))]⟩,
       ⟨1, 0, [(((-(16 : K) * c₁ * c₁ * c₁)) / ((3 : K) * s * c₂ * c₂ * c₂ * ((v₁ : K) - (v₃ : K) + (1 : K))))]⟩,
       ⟨1, 0, [((((18 : K) * c₁ * c₁ * c₁)) / (s * c₂ * c₂))]⟩,
       ⟨1, 0, [((((8 : K) * c₁ * c₁ * c₁ * c₁)) / ((3 : K) * s * c₂ * c₂ * c₂ * c₂ * c₂ * ((v₁ : K) - (v₃ : K) + (1 : K))))]⟩,
       ⟨1, 0, [(-(12 : K) * c₁)]⟩,
       ⟨1, 0, [((((2 : K) * c₁)) / (c₂))]⟩,
       ⟨1, 0, [(((-(27 : K) * (v₁ : K) * c₂ * c₂ * c₂ + (27 : K) * (v₃ : K) * c₂ * c₂ * c₂ - (27 : K) * c₂ * c₂ * c₂)) / ((4 : K) * c₁))]⟩,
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
       ⟨1, -1, [(((-(2 : K) * c₁)) / ((27 : K) * c₂ * c₂ * ((v₁ : K) - (v₃ : K) + (1 : K))))]⟩,
       ⟨1, -1, [(((10 : K)) / ((27 : K) * c₂ * ((v₁ : K) - (v₃ : K) + (1 : K))))]⟩,
       ⟨1, -1, [(((-(20 : K) * c₁)) / ((27 : K) * c₂ * c₂ * ((v₁ : K) - (v₃ : K) + (1 : K))))]⟩,
       ⟨1, 0, [(((-(4 : K) * c₁ * c₁)) / ((27 : K) * c₂ * c₂ * c₂ * ((v₁ : K) - (v₃ : K) + (1 : K))))]⟩,
       ⟨1, 0, [(((-(4 : K) * c₁)) / ((27 : K) * c₂ * c₂ * ((v₁ : K) - (v₃ : K) + (1 : K))))]⟩,
       ⟨1, 1, [((((3 : K) * c₁ * c₁ * c₁)) / (s * c₂ * c₂ * c₂))]⟩,
       ⟨1, 1, [(((-(3 : K) * c₁ * c₁ * c₁ * c₁)) / ((2 : K) * s * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 1, [((((3 : K) * c₁ * c₁ * c₁)) / (s * c₂ * c₂ * c₂))]⟩,
       ⟨1, 1, [(((-(2 : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / ((3 : K) * s * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ * ((v₁ : K) - (v₃ : K) + (1 : K))))]⟩,
       ⟨1, 1, [(((-(8 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / ((9 : K) * s * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ * ((v₁ : K) - (v₃ : K) + (1 : K))))]⟩,
       ⟨1, 0, [(((-(92 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / ((243 : K) * s * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ * ((v₁ : K) - (v₃ : K) + (1 : K)) * ((v₁ : K) - (v₃ : K) + (1 : K))))]⟩,
       ⟨1, 1, [(((-(4 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / ((3 : K) * s * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ * ((v₁ : K) - (v₃ : K) + (1 : K))))]⟩,
       ⟨1, 1, [(((-(8 : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / ((9 : K) * s * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ * ((v₁ : K) - (v₃ : K) + (1 : K))))]⟩,
       ⟨1, 1, [(((-(8 : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / ((9 : K) * s * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ * ((v₁ : K) - (v₃ : K) + (1 : K))))]⟩,
       ⟨1, -1, [(((-(23 : K))) / ((54 : K) * c₂ * ((v₁ : K) - (v₃ : K) + (1 : K))))]⟩,
       ⟨1, 0, [(((-(3 : K))) / ((2 : K)))]⟩,
       ⟨1, 0, [(((-c₂)) / (c₁))]⟩,
       ⟨1, 1, [(((-(54 : K) * (v₁ : K) * c₂ + (54 : K) * (v₃ : K) * c₂ - (54 : K) * c₂)) / ((23 : K)))]⟩,
       ⟨1, 0, [(((-(2 : K))) / ((3 : K)))]⟩,
       ⟨1, 0, [(((-c₁)) / (c₂))]⟩,
       ⟨⟨1, 0, [(((-(24 : K))) / ((23 : K)))]⟩, ⟨1, 0, [((8 : K) * c₁)]⟩, ⟨1, 0, [(((4 : K)) / ((23 : K) * c₂))]⟩, ⟨1, 0, [(((-(4 : K) * c₁)) / ((3 : K) * c₂))]⟩⟩,
       ⟨⟨1, -1, [(((-(23 : K))) / ((54 : K) * c₂ * ((v₁ : K) - (v₃ : K) + (1 : K))))]⟩, ⟨1, -1, [(((-(23 : K) * c₂)) / ((8 : K)))]⟩, ⟨1, 0, [(((-(4 : K) * c₁)) / ((27 : K) * c₂ * c₂ * c₂ * ((v₁ : K) - (v₃ : K) + (1 : K))))]⟩, ⟨1, 0, [(((-c₁)) / (c₂))]⟩⟩,
       ⟨⟨1, 0, [(((-(3 : K))) / ((2 : K)))]⟩, ⟨1, 1, [((((9 : K) * c₁ * c₁)) / (c₂ * s))]⟩, ⟨1, 0, [(((1 : K)) / ((2 : K) * c₂))]⟩, ⟨1, 1, [(((-(3 : K) * c₁ * c₁)) / (s * c₂ * c₂))]⟩⟩⟩ := by
  dsimp (config := { zeta := true, beta := true, iota := true, proj := true }) only [B1StepStgCond]
  try generalize h__d1 : ((v₁ : K) - (v₃ : K) + (1 : K)) = d__1 at *
  try generalize h__d3 : ((c₂ * (v₃ : K)) + s) = d__3 at *
  refine ⟨⟨by omega, by omega, by omega, by omega, by omega, by omega,
      by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
      by omega, by omega, by omega, by omega⟩,
     ⟨by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero ((by norm_num : (-2 : K) ≠ 0)) (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (27 : K) ≠ 0)) hc2) hc2) hv_nz1))⟩, by b1_jp,
      (by b1_om), by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero ((by norm_num : (-1 : K) ≠ 0)) hc1) (mul_ne_zero (mul_ne_zero ((by norm_num : (2 : K) ≠ 0)) hc2) hc2))⟩, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (18 : K) ≠ 0)) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (hs) hc2) hc2))⟩, by b1_jp,
      (by b1_om), by b1_jp⟩,
     ⟨⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (8 : K) ≠ 0)) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (3 : K) ≠ 0)) hs) hc2) hc2) hc2) hc2) hc2) hv_nz1)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (8 : K) ≠ 0)) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (3 : K) ≠ 0)) hs) hc2) hc2) hc2) hc2) hc2) hv_nz1)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (8 : K) ≠ 0)) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (3 : K) ≠ 0)) hs) hc2) hc2) hc2) hc2) hc2) hv_nz1)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero ((by norm_num : (8 : K) ≠ 0)) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (9 : K) ≠ 0)) hc2) hc2) hv_nz1)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero ((by norm_num : (8 : K) ≠ 0)) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (9 : K) ≠ 0)) hc2) hc2) hv_nz1)), by b1_om, by b1_om, by b1_eq⟩,
      by b1_jp,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (3 : K) ≠ 0)) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (hs) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩⟩,
     ⟨by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev⟩,
     ⟨by b1_jp, ⟨by b1_om, by b1_om, by b1_om, by b1_zto, by b1_nz_goal (div_ne_zero ((by norm_num : (10 : K) ≠ 0)) (mul_ne_zero (mul_ne_zero ((by norm_num : (27 : K) ≠ 0)) hc2) hv_nz1))⟩, by b1_jp, by b1_jp,
      by b1_jp, (by b1_om), by b1_jp,
      by b1_jp, by b1_jp, (by b1_om), by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_zto, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-2 : K) ≠ 0)) hc1) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (3 : K) ≠ 0)) hs) hc2) hc2) hc2) hc2) hc2) hc2) hv_nz1))⟩, by b1_jp,
      (by b1_om), by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_zto, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-92 : K) ≠ 0)) hc1) hc1) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (243 : K) ≠ 0)) hs) hc2) hc2) hc2) hc2) hc2) hc2) hc2) hc2) hv_nz1) hv_nz1))⟩, by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp⟩,
     ⟨⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (8 : K) ≠ 0)) hc1) hc1) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (9 : K) ≠ 0)) hs) hc2) hc2) hc2) hc2) hc2) hc2) hc2) hv_nz1)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (8 : K) ≠ 0)) hc1) hc1) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (9 : K) ≠ 0)) hs) hc2) hc2) hc2) hc2) hc2) hc2) hc2) hv_nz1)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (8 : K) ≠ 0)) hc1) hc1) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (9 : K) ≠ 0)) hs) hc2) hc2) hc2) hc2) hc2) hc2) hc2) hv_nz1)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero ((by norm_num : (-23 : K) ≠ 0)) (mul_ne_zero (mul_ne_zero ((by norm_num : (54 : K) ≠ 0)) hc2) hv_nz1)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero ((by norm_num : (-3 : K) ≠ 0)) ((by norm_num : (2 : K) ≠ 0))), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero ((by norm_num : (-1 : K) ≠ 0)) hc2) (hc1)), by b1_om, by b1_om, by b1_eq⟩,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp⟩⟩

set_option maxHeartbeats 1600000 in
theorem classB1_c2a_neg_gt_norm {K : Type u} [Field K] [CharZero K]
    {F₀ F₁ F₂ F₃ : RatFunc K} {v₁ v₂ v₃ : ℤ} {c₁ c₂ : K}
    (hc1 : c₁ ≠ 0) (hc2 : c₂ ≠ 0)
    (hF₀ : HasOrdVal F₀ 0 1) (hF₁ : HasOrdVal F₁ v₁ c₁)
    (hF₂ : HasOrdVal F₂ v₂ c₂) (hF₃ : HasOrdVal F₃ v₃ 1)
    (hv1 : 0 ≤ v₁) (hv2 : v₂ = v₁) (hv3n : v₃ < 0) (hcmp : 0 < v₁ + v₃ + 1) :
    B1NormGoal F₀ F₁ F₂ F₃ := by
  rw [hv2] at hF₂
  have hv_nz1 : ((v₁ : K) - (v₃ : K) + (1 : K)) ≠ 0 := by
    have heq : ((v₁ : K) - (v₃ : K) + (1 : K)) = (((v₁ - v₃ + (1 : ℤ)) : ℤ) : K) := by push_cast; ring
    rw [heq]; exact Int.cast_ne_zero.mpr (by omega)
  have hv_nz2 : (v₃ : K) ≠ 0 := by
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
  have hcM0 := c2a_neg_gt_M0_cond v₁ v₂ v₃ hc1 hc2 hs hv1 hv2 hv3n hcmp hv_nz1 hv_nz2 hs_nz1
  have hM0 := mkB1CurveBlockA_xtK hF₀ hF₁ hF₂ hF₃ 4 (by b1_om) (-v₁) (-v₁ + v₃ - 1) 1 (by b1_om) 0 1
    (C_k := (((1 : K)) / (c₂))) (D_k := ((c₁) / (c₂))) (div_ne_zero ((by norm_num : (1 : K) ≠ 0)) (hc2)) (div_ne_zero (hc1) (hc2)) (.XL) (.XE (.TE 0)) hcM0.1 hcM0.2.1
    (-v₃) 0 _ _ (by b1_om) (by b1_om) hcM0.2.2.1 hcM0.2.2.2
  have hcM1 := c2a_neg_gt_M1_cond v₁ v₂ v₃ hc1 hc2 hs hv1 hv2 hv3n hcmp hv_nz1 hv_nz2 hs_nz1
  have hM1 := mkB1CurveBlockA_xtK hF₀ hF₁ hF₂ hF₃ 4 (by b1_om) (-v₁) (-v₁ + v₃ - 1) 1 (by b1_om) 0 1
    (C_k := (((2 : K)) / (c₂))) (D_k := ((c₁) / (c₂))) (div_ne_zero ((by norm_num : (2 : K) ≠ 0)) (hc2)) (div_ne_zero (hc1) (hc2)) (.XL) (.XE (.TE 0)) hcM1.1 hcM1.2.1
    (-v₃) 0 _ _ (by b1_om) (by b1_om) hcM1.2.2.1 hcM1.2.2.2
  have hcM2 := c2a_neg_gt_M2_cond v₁ v₂ v₃ hc1 hc2 hs hv1 hv2 hv3n hcmp hv_nz1 hv_nz2 hs_nz1
  have hM2 := mkB1CurveBlockA_xtK hF₀ hF₁ hF₂ hF₃ 4 (by b1_om) (-v₁) (-v₁ + v₃ - 1) 1 (by b1_om) 0 1
    (C_k := (((1 : K)) / (c₂))) (D_k := ((((2 : K) * c₁)) / (c₂))) (div_ne_zero ((by norm_num : (1 : K) ≠ 0)) (hc2)) (div_ne_zero ((by have h_fac : ((2 : K) * c₁) = (2 : K) * c₁ := (by ring); rw [h_fac]; exact mul_ne_zero ((by norm_num : (2 : K) ≠ 0)) hc1 : ((2 : K) * c₁) ≠ 0)) (hc2)) (.XL) (.XE (.TE 0)) hcM2.1 hcM2.2.1
    (-v₃) 0 _ _ (by b1_om) (by b1_om) hcM2.2.2.1 hcM2.2.2.2
  have hcM3 := c2a_neg_gt_M3_cond v₁ v₂ v₃ hc1 hc2 hs hv1 hv2 hv3n hcmp hv_nz1 hv_nz2 hs_nz1
  have hM3 := mkB1CurveBlockA_xtK hF₀ hF₁ hF₂ hF₃ 4 (by b1_om) (-v₁) (-v₁ + v₃ - 1) 1 (by b1_om) 0 1
    (C_k := (((3 : K)) / (c₂))) (D_k := ((c₁) / (c₂))) (div_ne_zero ((by norm_num : (3 : K) ≠ 0)) (hc2)) (div_ne_zero (hc1) (hc2)) (.XL) (.XE (.TE 0)) hcM3.1 hcM3.2.1
    (-v₃) 0 _ _ (by b1_om) (by b1_om) hcM3.2.2.1 hcM3.2.2.2
  have hcM4 := c2a_neg_gt_M4_cond v₁ v₂ v₃ hc1 hc2 hs hv1 hv2 hv3n hcmp hv_nz1 hv_nz2 hs_nz1
  have hM4 := mkB1CurveBlockA_xtK hF₀ hF₁ hF₂ hF₃ 4 (by b1_om) (-v₁) (-v₁ + v₃ - 1) 1 (by b1_om) 0 1
    (C_k := (((1 : K)) / (c₂))) (D_k := ((((3 : K) * c₁)) / (c₂))) (div_ne_zero ((by norm_num : (1 : K) ≠ 0)) (hc2)) (div_ne_zero ((by have h_fac : ((3 : K) * c₁) = (3 : K) * c₁ := (by ring); rw [h_fac]; exact mul_ne_zero ((by norm_num : (3 : K) ≠ 0)) hc1 : ((3 : K) * c₁) ≠ 0)) (hc2)) (.XL) (.XE (.TE 0)) hcM4.1 hcM4.2.1
    (-v₃) 0 _ _ (by b1_om) (by b1_om) hcM4.2.2.1 hcM4.2.2.2
  have hcM5 := c2a_neg_gt_M5_cond v₁ v₂ v₃ hc1 hc2 hs hv1 hv2 hv3n hcmp hv_nz1 hv_nz2 hs_nz1
  have hM5 := mkB1CurveBlockA_xtK hF₀ hF₁ hF₂ hF₃ 4 (by b1_om) 1 v₃ 1 (by b1_om) 0 1
    (C_k := ((s) / (c₂))) (D_k := ((((3 : K) * c₁)) / (c₂))) (div_ne_zero (hs) (hc2)) (div_ne_zero ((by have h_fac : ((3 : K) * c₁) = (3 : K) * c₁ := (by ring); rw [h_fac]; exact mul_ne_zero ((by norm_num : (3 : K) ≠ 0)) hc1 : ((3 : K) * c₁) ≠ 0)) (hc2)) (.XL) (.XL) hcM5.1 hcM5.2.1
    (-v₃) 0 _ _ (by b1_om) (by b1_om) hcM5.2.2.1 hcM5.2.2.2
  have hL0 := b1_step_ord_xt_staged hF₀ hF₁ hF₂ hF₃ hM0.2.2 hM1.2.2 hM2.2.2 _ _ _ _ _ (c2a_neg_gt_L0_cond v₁ v₂ v₃ hc1 hc2 hs hv1 hv2 hv3n hcmp hv_nz1 hv_nz2 hs_nz1)
  have hL1 := b1_step_ord_xt_staged hF₀ hF₁ hF₂ hF₃ hL0.2.1 hM3.2.2 hM4.2.2 _ _ _ _ _ (c2a_neg_gt_L1_cond v₁ v₂ v₃ hc1 hc2 hs hv1 hv2 hv3n hcmp hv_nz1 hv_nz2 hs_nz1)
  have hL2 := b1_step_ord_xt_staged hF₀ hF₁ hF₂ hF₃ hL0.2.2.1 hL1.2.2.1 hM5.2.2 _ _ _ _ _ (c2a_neg_gt_L2_cond v₁ v₂ v₃ hc1 hc2 hs hv1 hv2 hv3n hcmp hv_nz1 hv_nz2 hs_nz1)
  have hL3 := b1_step_ord_xt_staged hF₀ hF₁ hF₂ hF₃ hL0.2.2.2 hL1.2.2.2 hL2.2.2.2 _ _ _ _ _ (c2a_neg_gt_L3_cond v₁ v₂ v₃ hc1 hc2 hs hv1 hv2 hv3n hcmp hv_nz1 hv_nz2 hs_nz1)
  have hR0 := b1_step_ord_xt_staged hF₀ hF₁ hF₂ hF₃ hM2.2.2 hM4.2.2 hM5.2.2 _ _ _ _ _ (c2a_neg_gt_R0_cond v₁ v₂ v₃ hc1 hc2 hs hv1 hv2 hv3n hcmp hv_nz1 hv_nz2 hs_nz1)
  have hR1 := b1_step_ord_xt_staged hF₀ hF₁ hF₂ hF₃ hM1.2.2 hM3.2.2 hR0.2.2.2 _ _ _ _ _ (c2a_neg_gt_R1_cond v₁ v₂ v₃ hc1 hc2 hs hv1 hv2 hv3n hcmp hv_nz1 hv_nz2 hs_nz1)
  have hR2 := b1_step_ord_xt_staged hF₀ hF₁ hF₂ hF₃ hM0.2.2 hR1.2.2.1 hR0.2.2.1 _ _ _ _ _ (c2a_neg_gt_R2_cond v₁ v₂ v₃ hc1 hc2 hs hv1 hv2 hv3n hcmp hv_nz1 hv_nz2 hs_nz1)
  have hR3 := b1_step_ord_xt_staged hF₀ hF₁ hF₂ hF₃ hR2.2.1 hR1.2.1 hR0.2.1 _ _ _ _ _ (c2a_neg_gt_R3_cond v₁ v₂ v₃ hc1 hc2 hs hv1 hv2 hv3n hcmp hv_nz1 hv_nz2 hs_nz1)
  refine finish_xt_chamber ⟨hM0.1, hM0.2.1⟩ ⟨hM1.1, hM1.2.1⟩ ⟨hM2.1, hM2.2.1⟩
    ⟨hM3.1, hM3.2.1⟩ ⟨hM4.1, hM4.2.1⟩ ⟨hM5.1, hM5.2.1⟩
    hL0.1 hL1.1 hL2.1 hL3.1 hR0.1 hR1.1 hR2.1 hR3.1 1 0 1 ?_
  simp only [leftPath, rightPath, step₁₂₃, step₁₂₄, step₁₃₄, step₂₃₄, onTriple, readTriple,
    Function.update_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Fin.isValue, Fin.reduceEq, ↓reduceIte]
  exact pgl2_of_ord_neK hL2.2.1 hR3.2.2.1 0 1 (by dsimp; omega)

theorem classB1_planeAneg_norm {K : Type u} [Field K] [CharZero K]
    {F₀ F₁ F₂ F₃ : RatFunc K} {v₁ v₂ v₃ : ℤ} {c₁ c₂ : K}
    (hc1 : c₁ ≠ 0) (hc2 : c₂ ≠ 0)
    (hF₀ : HasOrdVal F₀ 0 1) (hF₁ : HasOrdVal F₁ v₁ c₁)
    (hF₂ : HasOrdVal F₂ v₂ c₂) (hF₃ : HasOrdVal F₃ v₃ 1)
    (hv1 : 0 ≤ v₁) (hv2 : v₂ = v₁) (hv3n : v₃ < 0) :
    B1NormGoal F₀ F₁ F₂ F₃ := by
  rcases lt_trichotomy (v₁ + v₃ + 1) 0 with hlt | heq | hgt
  · exact classB1_c2a_neg_lt_norm hc1 hc2 hF₀ hF₁ hF₂ hF₃ hv1 hv2 hv3n hlt
  · by_cases hc : c₁ + (2 : K) * c₂ * c₂ * (v₁ : K) + (2 : K) * c₂ * c₂ = 0
    · exact classB1_c2a_neg_eq_eq_norm hc1 hc2 hF₀ hF₁ hF₂ hF₃ hv1 hv2 (by omega) (by linear_combination hc)
    · exact classB1_c2a_neg_eq_ne_norm hc1 hc2 hF₀ hF₁ hF₂ hF₃ hv1 hv2 (by omega) (by intro h0; apply hc; linear_combination h0)
  · exact classB1_c2a_neg_gt_norm hc1 hc2 hF₀ hF₁ hF₂ hF₃ hv1 hv2 hv3n hgt

end IntegrableSystems.Simplex.ThreeFold.ClassB1PlaneA1
