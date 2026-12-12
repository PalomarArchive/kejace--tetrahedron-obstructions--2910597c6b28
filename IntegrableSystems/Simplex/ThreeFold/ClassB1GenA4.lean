module

public import IntegrableSystems.Simplex.ThreeFold.ClassB1Staged

@[expose] public section

namespace IntegrableSystems.Simplex.ThreeFold.ClassB1GenA4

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
private theorem c1a_B0_M0_cond {K : Type u} [Field K] [CharZero K]
    (v₁ v₂ v₃ : ℤ) {c₁ c₂ s : K}
    (hc1 : c₁ ≠ 0) (hc2 : c₂ ≠ 0) (hs : s ≠ 0)
    (hv2 : v₂ = -1)
    (hd : v₃ ≤ v₁)
    (hha : 2 * v₁ - v₃ + 2 ≠ 0)
    (hv_nz1 : (((2 : K) * (v₁ : K)) - (v₃ : K) + (2 : K)) ≠ 0)
    (hs_nz1 : (((4 : K) * s) - (179 : K)) ≠ 0)
    (hs_nz2 : (((4 : K) * s) - (243 : K)) ≠ 0)
    (hs_nz3 : (((4 : K) * s) - (255 : K)) ≠ 0)
    (hs_nz4 : (s + (1 : K)) ≠ 0)
    (hs_nz5 : (s - (2 : K)) ≠ 0)
    (hs_nz6 : (s - (3 : K)) ≠ 0) :
    XTCondQ (.XL) (-v₂ + v₃ - 1) ((v₁) * 1 + (-v₂)) ⟨4, 1, [((c₁) / (c₂))]⟩ ⟨4, 0, [(c₁) * ((((1 : K)) / (c₂)))]⟩ ∧
    XTCondQ (.XE (.TE 0)) (match (.XL : XTMode) with | .XL => (-v₂ + v₃ - 1) | .XR => (v₁) * 1 + (-v₂) | .XE _ => (-v₂ + v₃ - 1)) ((-1) * 1 + (-v₂) + (-v₂ + v₃ - 1))
      (xtAddJ (.XL) ⟨4, 1, [((c₁) / (c₂))]⟩ ⟨4, 0, [(c₁) * ((((1 : K)) / (c₂)))]⟩) ⟨4, 0 + 1, [c₂ * ((((1 : K)) / (c₂))) * (((c₁) / (c₂)))]⟩ ∧
    JPDivOK (jpNeg (xtAddJ (.XE (.TE 0)) (xtAddJ (.XL) ⟨4, 1, [((c₁) / (c₂))]⟩ ⟨4, 0, [(c₁) * ((((1 : K)) / (c₂)))]⟩) ⟨4, 0 + 1, [c₂ * ((((1 : K)) / (c₂))) * (((c₁) / (c₂)))]⟩)) ⟨4, 1, [((c₁) / (c₂))]⟩ ⟨2, 0, [(-(2 : K))]⟩ ∧
    JPDivOK (jpMul ⟨2, 0, [(-(2 : K))]⟩ ⟨4, 1, [((c₁) / (c₂))]⟩) ⟨4, 0, [(((1 : K)) / (c₂))]⟩ ⟨2, 1, [(-(2 : K) * c₁)]⟩ := by
  try generalize h__d1 : (((2 : K) * (v₁ : K)) - (v₃ : K) + (2 : K)) = d__1 at *
  try generalize h__d2 : (((4 : K) * s) - (179 : K)) = d__2 at *
  try generalize h__d3 : (((4 : K) * s) - (243 : K)) = d__3 at *
  try generalize h__d4 : (((4 : K) * s) - (255 : K)) = d__4 at *
  try generalize h__d5 : (s + (1 : K)) = d__5 at *
  try generalize h__d6 : (s - (2 : K)) = d__6 at *
  try generalize h__d7 : (s - (3 : K)) = d__7 at *
  refine ⟨(by b1_om), ⟨by b1_om, by b1_om, by b1_om, by b1_zto, by b1_nz_goal (div_ne_zero (mul_ne_zero ((by norm_num : (2 : K) ≠ 0)) hc1) (hc2))⟩,
    ⟨by b1_om, by b1_nz_goal (div_ne_zero (hc1) (hc2)), by b1_om, by b1_om, by b1_eq⟩,
    ⟨by b1_om, by b1_nz_goal (div_ne_zero ((by norm_num : (1 : K) ≠ 0)) (hc2)), by b1_om, by b1_om, by b1_eq⟩⟩

set_option linter.unusedVariables false in
private theorem c1a_B0_M1_cond {K : Type u} [Field K] [CharZero K]
    (v₁ v₂ v₃ : ℤ) {c₁ c₂ s : K}
    (hc1 : c₁ ≠ 0) (hc2 : c₂ ≠ 0) (hs : s ≠ 0)
    (hv2 : v₂ = -1)
    (hd : v₃ ≤ v₁)
    (hha : 2 * v₁ - v₃ + 2 ≠ 0)
    (hv_nz1 : (((2 : K) * (v₁ : K)) - (v₃ : K) + (2 : K)) ≠ 0)
    (hs_nz1 : (((4 : K) * s) - (179 : K)) ≠ 0)
    (hs_nz2 : (((4 : K) * s) - (243 : K)) ≠ 0)
    (hs_nz3 : (((4 : K) * s) - (255 : K)) ≠ 0)
    (hs_nz4 : (s + (1 : K)) ≠ 0)
    (hs_nz5 : (s - (2 : K)) ≠ 0)
    (hs_nz6 : (s - (3 : K)) ≠ 0) :
    XTCondQ (.XL) (-v₂ + v₃ - 1) ((v₁) * 1 + (-v₂)) ⟨4, 1, [((c₁) / (c₂))]⟩ ⟨4, 0, [(c₁) * ((((2 : K)) / (c₂)))]⟩ ∧
    XTCondQ (.XE (.TE 0)) (match (.XL : XTMode) with | .XL => (-v₂ + v₃ - 1) | .XR => (v₁) * 1 + (-v₂) | .XE _ => (-v₂ + v₃ - 1)) ((-1) * 1 + (-v₂) + (-v₂ + v₃ - 1))
      (xtAddJ (.XL) ⟨4, 1, [((c₁) / (c₂))]⟩ ⟨4, 0, [(c₁) * ((((2 : K)) / (c₂)))]⟩) ⟨4, 0 + 1, [c₂ * ((((2 : K)) / (c₂))) * (((c₁) / (c₂)))]⟩ ∧
    JPDivOK (jpNeg (xtAddJ (.XE (.TE 0)) (xtAddJ (.XL) ⟨4, 1, [((c₁) / (c₂))]⟩ ⟨4, 0, [(c₁) * ((((2 : K)) / (c₂)))]⟩) ⟨4, 0 + 1, [c₂ * ((((2 : K)) / (c₂))) * (((c₁) / (c₂)))]⟩)) ⟨4, 1, [((c₁) / (c₂))]⟩ ⟨2, 0, [(-(3 : K))]⟩ ∧
    JPDivOK (jpMul ⟨2, 0, [(-(3 : K))]⟩ ⟨4, 1, [((c₁) / (c₂))]⟩) ⟨4, 0, [(((2 : K)) / (c₂))]⟩ ⟨2, 1, [(((-(3 : K) * c₁)) / ((2 : K)))]⟩ := by
  try generalize h__d1 : (((2 : K) * (v₁ : K)) - (v₃ : K) + (2 : K)) = d__1 at *
  try generalize h__d2 : (((4 : K) * s) - (179 : K)) = d__2 at *
  try generalize h__d3 : (((4 : K) * s) - (243 : K)) = d__3 at *
  try generalize h__d4 : (((4 : K) * s) - (255 : K)) = d__4 at *
  try generalize h__d5 : (s + (1 : K)) = d__5 at *
  try generalize h__d6 : (s - (2 : K)) = d__6 at *
  try generalize h__d7 : (s - (3 : K)) = d__7 at *
  refine ⟨(by b1_om), ⟨by b1_om, by b1_om, by b1_om, by b1_zto, by b1_nz_goal (div_ne_zero (mul_ne_zero ((by norm_num : (3 : K) ≠ 0)) hc1) (hc2))⟩,
    ⟨by b1_om, by b1_nz_goal (div_ne_zero (hc1) (hc2)), by b1_om, by b1_om, by b1_eq⟩,
    ⟨by b1_om, by b1_nz_goal (div_ne_zero ((by norm_num : (2 : K) ≠ 0)) (hc2)), by b1_om, by b1_om, by b1_eq⟩⟩

set_option linter.unusedVariables false in
private theorem c1a_B0_M2_cond {K : Type u} [Field K] [CharZero K]
    (v₁ v₂ v₃ : ℤ) {c₁ c₂ s : K}
    (hc1 : c₁ ≠ 0) (hc2 : c₂ ≠ 0) (hs : s ≠ 0)
    (hv2 : v₂ = -1)
    (hd : v₃ ≤ v₁)
    (hha : 2 * v₁ - v₃ + 2 ≠ 0)
    (hv_nz1 : (((2 : K) * (v₁ : K)) - (v₃ : K) + (2 : K)) ≠ 0)
    (hs_nz1 : (((4 : K) * s) - (179 : K)) ≠ 0)
    (hs_nz2 : (((4 : K) * s) - (243 : K)) ≠ 0)
    (hs_nz3 : (((4 : K) * s) - (255 : K)) ≠ 0)
    (hs_nz4 : (s + (1 : K)) ≠ 0)
    (hs_nz5 : (s - (2 : K)) ≠ 0)
    (hs_nz6 : (s - (3 : K)) ≠ 0) :
    XTCondQ (.XL) (-v₂ + v₃ - 1) ((v₁) * 1 + (-v₂)) ⟨4, 1, [((((2 : K) * c₁)) / (c₂))]⟩ ⟨4, 0, [(c₁) * ((((1 : K)) / (c₂)))]⟩ ∧
    XTCondQ (.XE (.TE 0)) (match (.XL : XTMode) with | .XL => (-v₂ + v₃ - 1) | .XR => (v₁) * 1 + (-v₂) | .XE _ => (-v₂ + v₃ - 1)) ((-1) * 1 + (-v₂) + (-v₂ + v₃ - 1))
      (xtAddJ (.XL) ⟨4, 1, [((((2 : K) * c₁)) / (c₂))]⟩ ⟨4, 0, [(c₁) * ((((1 : K)) / (c₂)))]⟩) ⟨4, 0 + 1, [c₂ * ((((1 : K)) / (c₂))) * (((((2 : K) * c₁)) / (c₂)))]⟩ ∧
    JPDivOK (jpNeg (xtAddJ (.XE (.TE 0)) (xtAddJ (.XL) ⟨4, 1, [((((2 : K) * c₁)) / (c₂))]⟩ ⟨4, 0, [(c₁) * ((((1 : K)) / (c₂)))]⟩) ⟨4, 0 + 1, [c₂ * ((((1 : K)) / (c₂))) * (((((2 : K) * c₁)) / (c₂)))]⟩)) ⟨4, 1, [((((2 : K) * c₁)) / (c₂))]⟩ ⟨2, 0, [(-(2 : K))]⟩ ∧
    JPDivOK (jpMul ⟨2, 0, [(-(2 : K))]⟩ ⟨4, 1, [((((2 : K) * c₁)) / (c₂))]⟩) ⟨4, 0, [(((1 : K)) / (c₂))]⟩ ⟨2, 1, [(-(4 : K) * c₁)]⟩ := by
  try generalize h__d1 : (((2 : K) * (v₁ : K)) - (v₃ : K) + (2 : K)) = d__1 at *
  try generalize h__d2 : (((4 : K) * s) - (179 : K)) = d__2 at *
  try generalize h__d3 : (((4 : K) * s) - (243 : K)) = d__3 at *
  try generalize h__d4 : (((4 : K) * s) - (255 : K)) = d__4 at *
  try generalize h__d5 : (s + (1 : K)) = d__5 at *
  try generalize h__d6 : (s - (2 : K)) = d__6 at *
  try generalize h__d7 : (s - (3 : K)) = d__7 at *
  refine ⟨(by b1_om), ⟨by b1_om, by b1_om, by b1_om, by b1_zto, by b1_nz_goal (div_ne_zero (mul_ne_zero ((by norm_num : (4 : K) ≠ 0)) hc1) (hc2))⟩,
    ⟨by b1_om, by b1_nz_goal (div_ne_zero ((by have h_fac : ((2 : K) * c₁) = (2 : K) * c₁ := (by ring); rw [h_fac]; exact mul_ne_zero ((by norm_num : (2 : K) ≠ 0)) hc1 : ((2 : K) * c₁) ≠ 0)) (hc2)), by b1_om, by b1_om, by b1_eq⟩,
    ⟨by b1_om, by b1_nz_goal (div_ne_zero ((by norm_num : (1 : K) ≠ 0)) (hc2)), by b1_om, by b1_om, by b1_eq⟩⟩

set_option linter.unusedVariables false in
private theorem c1a_B0_M3_cond {K : Type u} [Field K] [CharZero K]
    (v₁ v₂ v₃ : ℤ) {c₁ c₂ s : K}
    (hc1 : c₁ ≠ 0) (hc2 : c₂ ≠ 0) (hs : s ≠ 0)
    (hv2 : v₂ = -1)
    (hd : v₃ ≤ v₁)
    (hha : 2 * v₁ - v₃ + 2 ≠ 0)
    (hv_nz1 : (((2 : K) * (v₁ : K)) - (v₃ : K) + (2 : K)) ≠ 0)
    (hs_nz1 : (((4 : K) * s) - (179 : K)) ≠ 0)
    (hs_nz2 : (((4 : K) * s) - (243 : K)) ≠ 0)
    (hs_nz3 : (((4 : K) * s) - (255 : K)) ≠ 0)
    (hs_nz4 : (s + (1 : K)) ≠ 0)
    (hs_nz5 : (s - (2 : K)) ≠ 0)
    (hs_nz6 : (s - (3 : K)) ≠ 0) :
    XTCondQ (.XL) (-v₂ + v₃ - 1) ((v₁) * 1 + (-v₂)) ⟨4, 1, [((c₁) / (c₂))]⟩ ⟨4, 0, [(c₁) * ((((3 : K)) / (c₂)))]⟩ ∧
    XTCondQ (.XE (.TE 0)) (match (.XL : XTMode) with | .XL => (-v₂ + v₃ - 1) | .XR => (v₁) * 1 + (-v₂) | .XE _ => (-v₂ + v₃ - 1)) ((-1) * 1 + (-v₂) + (-v₂ + v₃ - 1))
      (xtAddJ (.XL) ⟨4, 1, [((c₁) / (c₂))]⟩ ⟨4, 0, [(c₁) * ((((3 : K)) / (c₂)))]⟩) ⟨4, 0 + 1, [c₂ * ((((3 : K)) / (c₂))) * (((c₁) / (c₂)))]⟩ ∧
    JPDivOK (jpNeg (xtAddJ (.XE (.TE 0)) (xtAddJ (.XL) ⟨4, 1, [((c₁) / (c₂))]⟩ ⟨4, 0, [(c₁) * ((((3 : K)) / (c₂)))]⟩) ⟨4, 0 + 1, [c₂ * ((((3 : K)) / (c₂))) * (((c₁) / (c₂)))]⟩)) ⟨4, 1, [((c₁) / (c₂))]⟩ ⟨2, 0, [(-(4 : K))]⟩ ∧
    JPDivOK (jpMul ⟨2, 0, [(-(4 : K))]⟩ ⟨4, 1, [((c₁) / (c₂))]⟩) ⟨4, 0, [(((3 : K)) / (c₂))]⟩ ⟨2, 1, [(((-(4 : K) * c₁)) / ((3 : K)))]⟩ := by
  try generalize h__d1 : (((2 : K) * (v₁ : K)) - (v₃ : K) + (2 : K)) = d__1 at *
  try generalize h__d2 : (((4 : K) * s) - (179 : K)) = d__2 at *
  try generalize h__d3 : (((4 : K) * s) - (243 : K)) = d__3 at *
  try generalize h__d4 : (((4 : K) * s) - (255 : K)) = d__4 at *
  try generalize h__d5 : (s + (1 : K)) = d__5 at *
  try generalize h__d6 : (s - (2 : K)) = d__6 at *
  try generalize h__d7 : (s - (3 : K)) = d__7 at *
  refine ⟨(by b1_om), ⟨by b1_om, by b1_om, by b1_om, by b1_zto, by b1_nz_goal (div_ne_zero (mul_ne_zero ((by norm_num : (4 : K) ≠ 0)) hc1) (hc2))⟩,
    ⟨by b1_om, by b1_nz_goal (div_ne_zero (hc1) (hc2)), by b1_om, by b1_om, by b1_eq⟩,
    ⟨by b1_om, by b1_nz_goal (div_ne_zero ((by norm_num : (3 : K) ≠ 0)) (hc2)), by b1_om, by b1_om, by b1_eq⟩⟩

set_option linter.unusedVariables false in
private theorem c1a_B0_M4_cond {K : Type u} [Field K] [CharZero K]
    (v₁ v₂ v₃ : ℤ) {c₁ c₂ s : K}
    (hc1 : c₁ ≠ 0) (hc2 : c₂ ≠ 0) (hs : s ≠ 0)
    (hv2 : v₂ = -1)
    (hd : v₃ ≤ v₁)
    (hha : 2 * v₁ - v₃ + 2 ≠ 0)
    (hv_nz1 : (((2 : K) * (v₁ : K)) - (v₃ : K) + (2 : K)) ≠ 0)
    (hs_nz1 : (((4 : K) * s) - (179 : K)) ≠ 0)
    (hs_nz2 : (((4 : K) * s) - (243 : K)) ≠ 0)
    (hs_nz3 : (((4 : K) * s) - (255 : K)) ≠ 0)
    (hs_nz4 : (s + (1 : K)) ≠ 0)
    (hs_nz5 : (s - (2 : K)) ≠ 0)
    (hs_nz6 : (s - (3 : K)) ≠ 0) :
    XTCondQ (.XL) (-v₂ + v₃ - 1) ((v₁) * 1 + (-v₂)) ⟨4, 1, [((((3 : K) * c₁)) / (c₂))]⟩ ⟨4, 0, [(c₁) * ((((1 : K)) / (c₂)))]⟩ ∧
    XTCondQ (.XE (.TE 0)) (match (.XL : XTMode) with | .XL => (-v₂ + v₃ - 1) | .XR => (v₁) * 1 + (-v₂) | .XE _ => (-v₂ + v₃ - 1)) ((-1) * 1 + (-v₂) + (-v₂ + v₃ - 1))
      (xtAddJ (.XL) ⟨4, 1, [((((3 : K) * c₁)) / (c₂))]⟩ ⟨4, 0, [(c₁) * ((((1 : K)) / (c₂)))]⟩) ⟨4, 0 + 1, [c₂ * ((((1 : K)) / (c₂))) * (((((3 : K) * c₁)) / (c₂)))]⟩ ∧
    JPDivOK (jpNeg (xtAddJ (.XE (.TE 0)) (xtAddJ (.XL) ⟨4, 1, [((((3 : K) * c₁)) / (c₂))]⟩ ⟨4, 0, [(c₁) * ((((1 : K)) / (c₂)))]⟩) ⟨4, 0 + 1, [c₂ * ((((1 : K)) / (c₂))) * (((((3 : K) * c₁)) / (c₂)))]⟩)) ⟨4, 1, [((((3 : K) * c₁)) / (c₂))]⟩ ⟨2, 0, [(-(2 : K))]⟩ ∧
    JPDivOK (jpMul ⟨2, 0, [(-(2 : K))]⟩ ⟨4, 1, [((((3 : K) * c₁)) / (c₂))]⟩) ⟨4, 0, [(((1 : K)) / (c₂))]⟩ ⟨2, 1, [(-(6 : K) * c₁)]⟩ := by
  try generalize h__d1 : (((2 : K) * (v₁ : K)) - (v₃ : K) + (2 : K)) = d__1 at *
  try generalize h__d2 : (((4 : K) * s) - (179 : K)) = d__2 at *
  try generalize h__d3 : (((4 : K) * s) - (243 : K)) = d__3 at *
  try generalize h__d4 : (((4 : K) * s) - (255 : K)) = d__4 at *
  try generalize h__d5 : (s + (1 : K)) = d__5 at *
  try generalize h__d6 : (s - (2 : K)) = d__6 at *
  try generalize h__d7 : (s - (3 : K)) = d__7 at *
  refine ⟨(by b1_om), ⟨by b1_om, by b1_om, by b1_om, by b1_zto, by b1_nz_goal (div_ne_zero (mul_ne_zero ((by norm_num : (6 : K) ≠ 0)) hc1) (hc2))⟩,
    ⟨by b1_om, by b1_nz_goal (div_ne_zero ((by have h_fac : ((3 : K) * c₁) = (3 : K) * c₁ := (by ring); rw [h_fac]; exact mul_ne_zero ((by norm_num : (3 : K) ≠ 0)) hc1 : ((3 : K) * c₁) ≠ 0)) (hc2)), by b1_om, by b1_om, by b1_eq⟩,
    ⟨by b1_om, by b1_nz_goal (div_ne_zero ((by norm_num : (1 : K) ≠ 0)) (hc2)), by b1_om, by b1_om, by b1_eq⟩⟩

set_option linter.unusedVariables false in
private theorem c1a_B0_M5_cond {K : Type u} [Field K] [CharZero K]
    (v₁ v₂ v₃ : ℤ) {c₁ c₂ s : K}
    (hc1 : c₁ ≠ 0) (hc2 : c₂ ≠ 0) (hs : s ≠ 0)
    (hv2 : v₂ = -1)
    (hd : v₃ ≤ v₁)
    (hha : 2 * v₁ - v₃ + 2 ≠ 0)
    (hv_nz1 : (((2 : K) * (v₁ : K)) - (v₃ : K) + (2 : K)) ≠ 0)
    (hs_nz1 : (((4 : K) * s) - (179 : K)) ≠ 0)
    (hs_nz2 : (((4 : K) * s) - (243 : K)) ≠ 0)
    (hs_nz3 : (((4 : K) * s) - (255 : K)) ≠ 0)
    (hs_nz4 : (s + (1 : K)) ≠ 0)
    (hs_nz5 : (s - (2 : K)) ≠ 0)
    (hs_nz6 : (s - (3 : K)) ≠ 0) :
    XTCondQ (.XL) (-v₂ + v₃ - 1) ((v₁) * 1 + (-v₂)) ⟨4, 1, [((((3 : K) * c₁)) / (c₂))]⟩ ⟨4, 0, [(c₁) * (((s) / (c₂)))]⟩ ∧
    XTCondQ (.XE (.TE 0)) (match (.XL : XTMode) with | .XL => (-v₂ + v₃ - 1) | .XR => (v₁) * 1 + (-v₂) | .XE _ => (-v₂ + v₃ - 1)) ((-1) * 1 + (-v₂) + (-v₂ + v₃ - 1))
      (xtAddJ (.XL) ⟨4, 1, [((((3 : K) * c₁)) / (c₂))]⟩ ⟨4, 0, [(c₁) * (((s) / (c₂)))]⟩) ⟨4, 0 + 1, [c₂ * (((s) / (c₂))) * (((((3 : K) * c₁)) / (c₂)))]⟩ ∧
    JPDivOK (jpNeg (xtAddJ (.XE (.TE 0)) (xtAddJ (.XL) ⟨4, 1, [((((3 : K) * c₁)) / (c₂))]⟩ ⟨4, 0, [(c₁) * (((s) / (c₂)))]⟩) ⟨4, 0 + 1, [c₂ * (((s) / (c₂))) * (((((3 : K) * c₁)) / (c₂)))]⟩)) ⟨4, 1, [((((3 : K) * c₁)) / (c₂))]⟩ ⟨2, 0, [(-s - (1 : K))]⟩ ∧
    JPDivOK (jpMul ⟨2, 0, [(-s - (1 : K))]⟩ ⟨4, 1, [((((3 : K) * c₁)) / (c₂))]⟩) ⟨4, 0, [((s) / (c₂))]⟩ ⟨2, 1, [(((-(3 : K) * c₁ * s - (3 : K) * c₁)) / (s))]⟩ := by
  try generalize h__d1 : (((2 : K) * (v₁ : K)) - (v₃ : K) + (2 : K)) = d__1 at *
  try generalize h__d2 : (((4 : K) * s) - (179 : K)) = d__2 at *
  try generalize h__d3 : (((4 : K) * s) - (243 : K)) = d__3 at *
  try generalize h__d4 : (((4 : K) * s) - (255 : K)) = d__4 at *
  try generalize h__d5 : (s + (1 : K)) = d__5 at *
  try generalize h__d6 : (s - (2 : K)) = d__6 at *
  try generalize h__d7 : (s - (3 : K)) = d__7 at *
  refine ⟨(by b1_om), ⟨by b1_om, by b1_om, by b1_om, by b1_zto, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (3 : K) ≠ 0)) hc1) hs_nz4) (hc2))⟩,
    ⟨by b1_om, by b1_nz_goal (div_ne_zero ((by have h_fac : ((3 : K) * c₁) = (3 : K) * c₁ := (by ring); rw [h_fac]; exact mul_ne_zero ((by norm_num : (3 : K) ≠ 0)) hc1 : ((3 : K) * c₁) ≠ 0)) (hc2)), by b1_om, by b1_om, by b1_eq⟩,
    ⟨by b1_om, by b1_nz_goal (div_ne_zero (hs) (hc2)), by b1_om, by b1_om, by b1_eq⟩⟩

set_option linter.unusedVariables false in
set_option maxHeartbeats 6000000 in
private theorem c1a_B0_L0_cond {K : Type u} [Field K] [CharZero K]
    (v₁ v₂ v₃ : ℤ) {c₁ c₂ s : K}
    (hc1 : c₁ ≠ 0) (hc2 : c₂ ≠ 0) (hs : s ≠ 0)
    (hv2 : v₂ = -1)
    (hd : v₃ ≤ v₁)
    (hha : 2 * v₁ - v₃ + 2 ≠ 0)
    (hv_nz1 : (((2 : K) * (v₁ : K)) - (v₃ : K) + (2 : K)) ≠ 0)
    (hs_nz1 : (((4 : K) * s) - (179 : K)) ≠ 0)
    (hs_nz2 : (((4 : K) * s) - (243 : K)) ≠ 0)
    (hs_nz3 : (((4 : K) * s) - (255 : K)) ≠ 0)
    (hs_nz4 : (s + (1 : K)) ≠ 0)
    (hs_nz5 : (s - (2 : K)) ≠ 0)
    (hs_nz6 : (s - (3 : K)) ≠ 0) :
    B1StepStgCond ⟨.XE (.TL), .XR, .XE (.TL), .XL, .XL, .XE (.TR), .XL, .XE (.TE 0), .XE (.TL), .XL, .XL, .XE (.TR), .XE (.TR), .XE (.TE 0), .XL, .XE (.TE 0)⟩ (v₁) (-1) (v₃) (c₁) c₂
      ⟨(-v₃), 0, (-v₂), (-v₂ + v₃ - 1)⟩ ⟨(-v₃), 0, (-v₂), (-v₂ + v₃ - 1)⟩ ⟨(-v₃), 0, (-v₂), (-v₂ + v₃ - 1)⟩
      ⟨⟨2, 0, [(-(2 : K))]⟩, ⟨2, 1, [(-(2 : K) * c₁)]⟩, ⟨4, 0, [(((1 : K)) / (c₂))]⟩, ⟨4, 1, [((c₁) / (c₂))]⟩⟩
      ⟨⟨2, 0, [(-(3 : K))]⟩, ⟨2, 1, [(((-(3 : K) * c₁)) / ((2 : K)))]⟩, ⟨4, 0, [(((2 : K)) / (c₂))]⟩, ⟨4, 1, [((c₁) / (c₂))]⟩⟩
      ⟨⟨2, 0, [(-(2 : K))]⟩, ⟨2, 1, [(-(4 : K) * c₁)]⟩, ⟨4, 0, [(((1 : K)) / (c₂))]⟩, ⟨4, 1, [((((2 : K) * c₁)) / (c₂))]⟩⟩
      ⟨(v₂ - v₃ + 1), (v₁ - v₃ + 1), 1, (v₁ - v₂)⟩ ⟨(-v₂ - v₃ - 1), (v₁ - v₂ - v₃), (-2 * v₂ - 1), (v₁ - 2 * v₂ - 1)⟩ ⟨(-v₁ - 1), (-v₁ + v₃ - 1), (-v₁ + v₃), (-v₁ + 2 * v₃ - 1)⟩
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
       ⟨2, 0, [c₂, ((8 : K) * c₁ * c₂)]⟩,
       ⟨2, 0, [(1 : K), (-(8 : K) * (v₃ : K) * c₁)]⟩,
       ⟨1, 0, [c₁]⟩,
       ⟨1, 0, [c₂]⟩,
       ⟨2, 0, [(1 : K), ((8 : K) * (v₃ : K) * c₁)]⟩,
       ⟨1, 0, [c₁]⟩,
       ⟨2, 0, [c₂, ((8 : K) * c₁ * c₂)]⟩,
       ⟨2, 0, [(1 : K), (-(8 : K) * (v₃ : K) * c₁)]⟩,
       ⟨2, 0, [(((-(2 : K) * c₁)) / (c₂)), ((((16 : K) * (v₁ : K) * c₁ * c₁ + (16 : K) * c₁ * c₁)) / (c₂))]⟩,
       ⟨2, 0, [(4 : K), (-(48 : K) * (v₃ : K) * c₁)]⟩,
       ⟨2, 1, [((((8 : K) * c₁)) / (c₂)), (((-(96 : K) * (v₃ : K) * c₁ * c₁)) / (c₂))]⟩,
       ⟨1, 1, [(((-(8 : K) * c₁ * c₁)) / (c₂ * c₂))]⟩,
       ⟨2, 0, [(1 : K), (((-(8 : K) * c₁)) / (c₂))]⟩,
       ⟨2, 2, [((((2 : K) * c₁ * c₁)) / (c₂ * c₂)), (((-(16 : K) * (v₃ : K) * c₁ * c₁ * c₁)) / (c₂ * c₂))]⟩,
       ⟨2, 3, [((((2 : K) * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂))]⟩,
       ⟨1, 2, [((((2 : K) * c₁ * c₁)) / (c₂ * c₂))]⟩,
       ⟨2, 3, [(((-(2 : K) * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂)), ((((16 : K) * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨2, 3, [(((-(4 : K) * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂ * c₂)), ((((32 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ - (32 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ + (32 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ + (32 : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨2, 3, [(((-(4 : K) * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂ * c₂)), ((((32 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ + (32 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ + (160 : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨2, 4, [(((-(12 : K) * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂ * c₂)), ((((64 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ - (32 : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨2, 3, [(((-(4 : K) * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂)), ((((32 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₂ + (32 : K) * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨2, 3, [((((12 : K) * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂)), (((-(160 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₂ + (32 : K) * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨2, 0, [(-(1 : K)), ((((8 : K) * (v₃ : K) * c₁ * c₂ + (32 : K) * c₁)) / (c₂))]⟩,
       ⟨2, 1, [(-(3 : K)), (((-(24 : K) * (v₁ : K) * c₁ * c₂ + (40 : K) * (v₃ : K) * c₁ * c₂ - (24 : K) * c₁ * c₂ - (32 : K) * c₁)) / (c₂))]⟩,
       ⟨2, 0, [((((3 : K) * c₂)) / (c₁)), ((24 : K) * (v₁ : K) * c₂ - (64 : K) * (v₃ : K) * c₂ + (24 : K) * c₂ + (32 : K))]⟩,
       ⟨2, 0, [(-(1 : K)), (((-(8 : K) * (v₃ : K) * c₁ * c₂ - (32 : K) * c₁)) / (c₂))]⟩,
       ⟨2, -1, [(((-(1 : K))) / ((3 : K))), ((((24 : K) * (v₁ : K) * c₁ * c₂ - (40 : K) * (v₃ : K) * c₁ * c₂ + (24 : K) * c₁ * c₂ + (32 : K) * c₁)) / ((9 : K) * c₂))]⟩,
       ⟨2, 0, [((c₁) / ((3 : K) * c₂)), (((-(24 : K) * (v₁ : K) * c₁ * c₁ * c₂ + (64 : K) * (v₃ : K) * c₁ * c₁ * c₂ - (24 : K) * c₁ * c₁ * c₂ - (32 : K) * c₁ * c₁)) / ((9 : K) * c₂ * c₂))]⟩,
       ⟨⟨2, 0, [(-(6 : K)), (((-(48 : K) * (v₃ : K) * c₁ * c₂ - (192 : K) * c₁)) / (c₂))]⟩, ⟨2, 0, [(-(2 : K) * c₁), ((((48 : K) * (v₁ : K) * c₁ * c₁ * c₂ - (80 : K) * (v₃ : K) * c₁ * c₁ * c₂ + (48 : K) * c₁ * c₁ * c₂ + (64 : K) * c₁ * c₁)) / ((3 : K) * c₂))]⟩, ⟨2, 0, [(((2 : K)) / (c₂)), ((((16 : K) * (v₃ : K) * c₁ * c₂ - (16 : K) * c₁ * c₂ + (64 : K) * c₁)) / (c₂ * c₂))]⟩, ⟨2, 0, [((((2 : K) * c₁)) / ((3 : K) * c₂)), (((-(48 : K) * (v₁ : K) * c₁ * c₁ * c₂ + (80 : K) * (v₃ : K) * c₁ * c₁ * c₂ - (48 : K) * c₁ * c₁ * c₂ - (64 : K) * c₁ * c₁)) / ((9 : K) * c₂ * c₂))]⟩⟩,
       ⟨⟨2, 0, [(-(1 : K)), ((((8 : K) * (v₃ : K) * c₁ * c₂ + (32 : K) * c₁)) / (c₂))]⟩, ⟨2, -1, [((c₂) / ((24 : K))), (((-(3 : K) * (v₁ : K) * c₁ * c₂ + (5 : K) * (v₃ : K) * c₁ * c₂ - (16 : K) * c₁)) / ((9 : K)))]⟩, ⟨2, 1, [(((-(8 : K) * c₁)) / (c₂ * c₂))]⟩, ⟨2, 0, [((c₁) / ((3 : K) * c₂)), (((-(24 : K) * (v₁ : K) * c₁ * c₁ * c₂ + (64 : K) * (v₃ : K) * c₁ * c₁ * c₂ - (24 : K) * c₁ * c₁ * c₂ - (32 : K) * c₁ * c₁)) / ((9 : K) * c₂ * c₂))]⟩⟩,
       ⟨⟨1, 1, [(-(3 : K))]⟩, ⟨1, 2, [(-(6 : K) * c₁)]⟩, ⟨1, 1, [(((3 : K)) / (c₂))]⟩, ⟨1, 2, [((((6 : K) * c₁)) / (c₂))]⟩⟩⟩ := by
  dsimp (config := { zeta := true, beta := true, iota := true, proj := true }) only [B1StepStgCond]
  try generalize h__d1 : (((2 : K) * (v₁ : K)) - (v₃ : K) + (2 : K)) = d__1 at *
  try generalize h__d2 : (((4 : K) * s) - (179 : K)) = d__2 at *
  try generalize h__d3 : (((4 : K) * s) - (243 : K)) = d__3 at *
  try generalize h__d4 : (((4 : K) * s) - (255 : K)) = d__4 at *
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
      by b1_jp, ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (by norm_num : (1 : K) ≠ 0)⟩, by b1_jp,
      by b1_jp, by b1_jp, (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-4 : K) ≠ 0)) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2) hc2))⟩, by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-4 : K) ≠ 0)) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2) hc2))⟩, by b1_jp,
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
set_option maxHeartbeats 6000000 in
private theorem c1a_B0_L1_cond {K : Type u} [Field K] [CharZero K]
    (v₁ v₂ v₃ : ℤ) {c₁ c₂ s : K}
    (hc1 : c₁ ≠ 0) (hc2 : c₂ ≠ 0) (hs : s ≠ 0)
    (hv2 : v₂ = -1)
    (hd : v₃ ≤ v₁)
    (hha : 2 * v₁ - v₃ + 2 ≠ 0)
    (hv_nz1 : (((2 : K) * (v₁ : K)) - (v₃ : K) + (2 : K)) ≠ 0)
    (hs_nz1 : (((4 : K) * s) - (179 : K)) ≠ 0)
    (hs_nz2 : (((4 : K) * s) - (243 : K)) ≠ 0)
    (hs_nz3 : (((4 : K) * s) - (255 : K)) ≠ 0)
    (hs_nz4 : (s + (1 : K)) ≠ 0)
    (hs_nz5 : (s - (2 : K)) ≠ 0)
    (hs_nz6 : (s - (3 : K)) ≠ 0) :
    B1StepStgCond ⟨.XE (.TL), .XR, .XE (.TL), .XL, .XL, .XE (.TR), .XL, .XE (.TE 0), .XE (.TL), .XL, .XE (.TL), .XE (.TR), .XE (.TR), .XE (.TE 0), .XE (.TE 0), .XE (.TE 0)⟩ (v₁) (-1) (v₃) (c₁) c₂
      ⟨(v₂ - v₃ + 1), (v₁ - v₃ + 1), 1, (v₁ - v₂)⟩ ⟨(-v₃), 0, (-v₂), (-v₂ + v₃ - 1)⟩ ⟨(-v₃), 0, (-v₂), (-v₂ + v₃ - 1)⟩
      ⟨⟨2, 0, [(-(6 : K)), (((-(48 : K) * (v₃ : K) * c₁ * c₂ - (192 : K) * c₁)) / (c₂))]⟩, ⟨2, 0, [(-(2 : K) * c₁), ((((48 : K) * (v₁ : K) * c₁ * c₁ * c₂ - (80 : K) * (v₃ : K) * c₁ * c₁ * c₂ + (48 : K) * c₁ * c₁ * c₂ + (64 : K) * c₁ * c₁)) / ((3 : K) * c₂))]⟩, ⟨2, 0, [(((2 : K)) / (c₂)), ((((16 : K) * (v₃ : K) * c₁ * c₂ - (16 : K) * c₁ * c₂ + (64 : K) * c₁)) / (c₂ * c₂))]⟩, ⟨2, 0, [((((2 : K) * c₁)) / ((3 : K) * c₂)), (((-(48 : K) * (v₁ : K) * c₁ * c₁ * c₂ + (80 : K) * (v₃ : K) * c₁ * c₁ * c₂ - (48 : K) * c₁ * c₁ * c₂ - (64 : K) * c₁ * c₁)) / ((9 : K) * c₂ * c₂))]⟩⟩
      ⟨⟨2, 0, [(-(4 : K))]⟩, ⟨2, 1, [(((-(4 : K) * c₁)) / ((3 : K)))]⟩, ⟨4, 0, [(((3 : K)) / (c₂))]⟩, ⟨4, 1, [((c₁) / (c₂))]⟩⟩
      ⟨⟨2, 0, [(-(2 : K))]⟩, ⟨2, 1, [(-(6 : K) * c₁)]⟩, ⟨4, 0, [(((1 : K)) / (c₂))]⟩, ⟨4, 1, [((((3 : K) * c₁)) / (c₂))]⟩⟩
      ⟨(v₂ - v₃ + 1), (v₁ + v₂ - v₃ + 2), 1, (v₁ + 1)⟩ ⟨(-v₃), (v₁ - v₃ + 1), (-v₂), (v₁ - v₂)⟩ ⟨(-v₂ - v₃ - 1), (-v₁ - v₂ + v₃ - 2), (-v₂), (-v₁ - v₂ + 2 * v₃ - 2)⟩
      ⟨⟨2, 0, [(((-(4 : K) * c₁)) / (c₂)), ((((96 : K) * (v₁ : K) * c₁ * c₁ * c₂ - (256 : K) * (v₃ : K) * c₁ * c₁ * c₂ + (96 : K) * c₁ * c₁ * c₂ - (256 : K) * c₁ * c₁)) / ((3 : K) * c₂ * c₂))]⟩,
       ⟨2, 1, [(((-(4 : K) * c₁)) / (c₂))]⟩,
       ⟨2, 1, [(((-(6 : K) * c₁)) / (c₂))]⟩,
       ⟨2, 0, [(24 : K), ((((192 : K) * (v₃ : K) * c₁ * c₂ + (768 : K) * c₁)) / (c₂))]⟩,
       ⟨2, 0, [(((-(4 : K))) / (c₂)), (((-(32 : K) * (v₃ : K) * c₁ * c₂ + (140 : K) * c₁ * c₂ - (128 : K) * c₁)) / (c₂ * c₂))]⟩,
       ⟨2, 1, [(((-(54 : K) * c₁)) / (c₂ * c₂)), (((-(432 : K) * (v₃ : K) * c₁ * c₁ * c₂ - (1728 : K) * c₁ * c₁)) / (c₂ * c₂ * c₂))]⟩,
       ⟨2, 0, [((((2 : K) * c₁)) / ((3 : K) * c₂ * c₂)), (((-(48 : K) * (v₁ : K) * c₁ * c₁ * c₂ + (80 : K) * (v₃ : K) * c₁ * c₁ * c₂ - (210 : K) * c₁ * c₁ * c₂ - (64 : K) * c₁ * c₁)) / ((9 : K) * c₂ * c₂ * c₂))]⟩,
       ⟨2, 2, [((((3 : K) * c₁ * c₁)) / (c₂ * c₂))]⟩,
       ⟨2, 0, [(((-(32 : K) * c₁)) / (c₂)), ((((768 : K) * (v₁ : K) * c₁ * c₁ * c₂ - (2048 : K) * (v₃ : K) * c₁ * c₁ * c₂ + (768 : K) * c₁ * c₁ * c₂ - (2048 : K) * c₁ * c₁)) / ((3 : K) * c₂ * c₂))]⟩,
       ⟨2, 2, [(((-(4 : K) * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂)), ((((96 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₂ - (160 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₂ + (96 : K) * c₁ * c₁ * c₁ * c₁ * c₂ + (128 : K) * c₁ * c₁ * c₁ * c₁)) / ((3 : K) * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨2, 2, [((((24 : K) * c₁ * c₁ * c₁)) / (c₂ * c₂)), (((-(192 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₂ + (320 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₂ - (192 : K) * c₁ * c₁ * c₁ * c₁ * c₂ - (256 : K) * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂))]⟩,
       ⟨2, 2, [(((-(144 : K) * c₁ * c₁)) / (c₂)), (((-(1152 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₂ - (4608 : K) * c₁ * c₁ * c₁)) / (c₂ * c₂))]⟩,
       ⟨2, 1, [(((-(16 : K) * c₁ * c₁)) / ((9 : K) * c₂)), ((((384 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₂ - (640 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₂ - (912 : K) * c₁ * c₁ * c₁ * c₂ + (512 : K) * c₁ * c₁ * c₁)) / ((27 : K) * c₂ * c₂))]⟩,
       ⟨2, 2, [(((-(96 : K) * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂)), ((((768 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₂ - (2048 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₂ + (768 : K) * c₁ * c₁ * c₁ * c₁ * c₂ - (2048 : K) * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨2, 0, [((8 : K) * c₁), (((-(192 : K) * (v₁ : K) * c₁ * c₁ * c₂ + (320 : K) * (v₃ : K) * c₁ * c₁ * c₂ - (192 : K) * c₁ * c₁ * c₂ - (256 : K) * c₁ * c₁)) / ((3 : K) * c₂))]⟩,
       ⟨2, 0, [(((-(4 : K) * c₁)) / ((3 : K) * c₂)), ((((96 : K) * (v₁ : K) * c₁ * c₁ * c₂ - (160 : K) * (v₃ : K) * c₁ * c₁ * c₂ + (96 : K) * c₁ * c₁ * c₂ + (128 : K) * c₁ * c₁)) / ((9 : K) * c₂ * c₂))]⟩,
       ⟨2, -1, [(((-c₂ * c₂)) / ((54 : K) * c₁)), ((((8 : K) * (v₃ : K) * c₂ * c₂ - (27 : K) * c₂ * c₂ + (32 : K) * c₂)) / ((54 : K)))]⟩,
       ⟨2, 2, [((((9 : K) * c₁)) / ((2 : K))), ((((36 : K) * (v₁ : K) * c₁ * c₁ * c₂ - (60 : K) * (v₃ : K) * c₁ * c₁ * c₂ + (36 : K) * c₁ * c₁ * c₂ + (48 : K) * c₁ * c₁)) / (c₂))]⟩,
       ⟨2, 0, [(1 : K), (-(35 : K) * c₁)]⟩,
       ⟨2, 0, [(1 : K), ((27 : K) * c₁)]⟩,
       ⟨2, 0, [(1 : K), (-(27 : K) * c₁)]⟩,
       ⟨2, 0, [c₁, (-(35 : K) * (v₁ : K) * c₁ * c₁)]⟩,
       ⟨2, 0, [c₂, ((35 : K) * c₁ * c₂)]⟩,
       ⟨2, 0, [(1 : K), (-(35 : K) * (v₃ : K) * c₁)]⟩,
       ⟨1, 0, [c₁]⟩,
       ⟨1, 0, [c₂]⟩,
       ⟨2, 0, [(1 : K), ((27 : K) * (v₃ : K) * c₁)]⟩,
       ⟨1, 0, [c₁]⟩,
       ⟨2, 0, [c₂, ((27 : K) * c₁ * c₂)]⟩,
       ⟨2, 0, [(1 : K), (-(27 : K) * (v₃ : K) * c₁)]⟩,
       ⟨2, 0, [(((-(4 : K) * c₁)) / (c₂)), ((((140 : K) * (v₁ : K) * c₁ * c₁ * c₂ - (32 : K) * (v₃ : K) * c₁ * c₁ * c₂ + (140 : K) * c₁ * c₁ * c₂ - (128 : K) * c₁ * c₁)) / (c₂ * c₂))]⟩,
       ⟨2, 0, [(20 : K), (((-(680 : K) * (v₃ : K) * c₁ * c₂ + (640 : K) * c₁)) / (c₂))]⟩,
       ⟨2, 0, [((((80 : K) * c₁)) / ((3 : K) * c₂)), (((-(1920 : K) * (v₁ : K) * c₁ * c₁ * c₂ - (4960 : K) * (v₃ : K) * c₁ * c₁ * c₂ - (1920 : K) * c₁ * c₁ * c₂ + (5120 : K) * c₁ * c₁)) / ((9 : K) * c₂ * c₂))]⟩,
       ⟨1, 1, [(((-(54 : K) * c₁ * c₁)) / (c₂ * c₂))]⟩,
       ⟨2, 0, [(1 : K), (((-(54 : K) * c₁)) / (c₂))]⟩,
       ⟨2, 2, [((((3 : K) * c₁ * c₁)) / (c₂ * c₂)), (((-(81 : K) * (v₃ : K) * c₁ * c₁ * c₁)) / (c₂ * c₂))]⟩,
       ⟨2, 2, [((((2 : K) * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂)), (((-(48 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₂ + (80 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₂ - (48 : K) * c₁ * c₁ * c₁ * c₁ * c₂ - (64 : K) * c₁ * c₁ * c₁ * c₁)) / ((3 : K) * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨2, 2, [((((3 : K) * c₁ * c₁)) / (c₂ * c₂))]⟩,
       ⟨2, 2, [(((-(2 : K) * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂)), ((((48 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₂ - (80 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₂ + (48 : K) * c₁ * c₁ * c₁ * c₁ * c₂ - (98 : K) * c₁ * c₁ * c₁ * c₁)) / ((3 : K) * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨2, 2, [(((-(8 : K) * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂ * c₂)), ((((1032 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ - (1160 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ + (1032 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ + (136 : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / ((3 : K) * c₂ * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨2, 2, [(((-(8 : K) * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂ * c₂)), ((((1032 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ - (512 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ + (1032 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ + (11800 : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / ((3 : K) * c₂ * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 2, [(((-(152 : K) * c₁ * c₁ * c₁ * c₁)) / ((3 : K) * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨2, 2, [(((-(16 : K) * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂)), ((((1356 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₂ - (1096 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₂ + (1356 : K) * c₁ * c₁ * c₁ * c₁ * c₂ - (376 : K) * c₁ * c₁ * c₁ * c₁)) / ((3 : K) * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨2, 2, [((((64 : K) * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂)), (((-(564 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₂ - (6056 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₂ - (564 : K) * c₁ * c₁ * c₁ * c₁ * c₂ + (4744 : K) * c₁ * c₁ * c₁ * c₁)) / ((3 : K) * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨2, 0, [(-(1 : K)), ((((27 : K) * (v₃ : K) * c₁ * c₂ + (486 : K) * c₁)) / (c₂))]⟩,
       ⟨1, 0, [(((-(19 : K))) / ((3 : K)))]⟩,
       ⟨2, 0, [((((8 : K) * c₂)) / (c₁)), ((((641 : K) * (v₁ : K) * c₂ - (1278 : K) * (v₃ : K) * c₂ + (641 : K) * c₂ + (486 : K))) / ((2 : K)))]⟩,
       ⟨1, 0, [(-(1 : K))]⟩,
       ⟨1, 0, [(((-(3 : K))) / ((19 : K)))]⟩,
       ⟨2, 0, [((c₁) / ((8 : K) * c₂)), (((-(641 : K) * (v₁ : K) * c₁ * c₁ * c₂ + (1278 : K) * (v₃ : K) * c₁ * c₁ * c₂ - (641 : K) * c₁ * c₁ * c₂ - (486 : K) * c₁ * c₁)) / ((128 : K) * c₂ * c₂))]⟩,
       ⟨⟨1, 0, [(-(24 : K))]⟩, ⟨1, 0, [(((-(24 : K) * c₁)) / ((19 : K)))]⟩, ⟨1, 0, [(((4 : K)) / (c₂))]⟩, ⟨1, 0, [((((4 : K) * c₁)) / ((19 : K) * c₂))]⟩⟩,
       ⟨⟨2, 0, [(-(1 : K)), ((((27 : K) * (v₃ : K) * c₁ * c₂ + (486 : K) * c₁)) / (c₂))]⟩, ⟨2, -1, [((c₂) / ((432 : K))), (((-(641 : K) * (v₁ : K) * c₁ * c₂ + (718 : K) * (v₃ : K) * c₁ * c₂ - (209 : K) * c₁ * c₂ - (8774 : K) * c₁)) / ((6912 : K)))]⟩, ⟨2, 1, [(((-(54 : K) * c₁)) / (c₂ * c₂)), (((-(432 : K) * (v₃ : K) * c₁ * c₁ * c₂ - (1728 : K) * c₁ * c₁)) / (c₂ * c₂ * c₂))]⟩, ⟨2, 0, [((c₁) / ((8 : K) * c₂)), (((-(641 : K) * (v₁ : K) * c₁ * c₁ * c₂ + (1278 : K) * (v₃ : K) * c₁ * c₁ * c₂ - (641 : K) * c₁ * c₁ * c₂ - (486 : K) * c₁ * c₁)) / ((128 : K) * c₂ * c₂))]⟩⟩,
       ⟨⟨1, 0, [(((-(19 : K))) / ((3 : K)))]⟩, ⟨1, 2, [(((-(57 : K) * c₁)) / ((2 : K)))]⟩, ⟨1, 0, [(((16 : K)) / ((3 : K) * c₂))]⟩, ⟨1, 2, [((((24 : K) * c₁)) / (c₂))]⟩⟩⟩ := by
  dsimp (config := { zeta := true, beta := true, iota := true, proj := true }) only [B1StepStgCond]
  try generalize h__d1 : (((2 : K) * (v₁ : K)) - (v₃ : K) + (2 : K)) = d__1 at *
  try generalize h__d2 : (((4 : K) * s) - (179 : K)) = d__2 at *
  try generalize h__d3 : (((4 : K) * s) - (243 : K)) = d__3 at *
  try generalize h__d4 : (((4 : K) * s) - (255 : K)) = d__4 at *
  try generalize h__d5 : (s + (1 : K)) = d__5 at *
  try generalize h__d6 : (s - (2 : K)) = d__6 at *
  try generalize h__d7 : (s - (3 : K)) = d__7 at *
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
      by b1_jp, ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (by norm_num : (1 : K) ≠ 0)⟩, by b1_jp,
      by b1_jp, by b1_jp, (by b1_om), by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-2 : K) ≠ 0)) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2))⟩, by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-8 : K) ≠ 0)) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2) hc2))⟩, by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-8 : K) ≠ 0)) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2) hc2))⟩, by b1_jp,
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
set_option maxHeartbeats 6000000 in
private theorem c1a_B0_L2_cond {K : Type u} [Field K] [CharZero K]
    (v₁ v₂ v₃ : ℤ) {c₁ c₂ s : K}
    (hc1 : c₁ ≠ 0) (hc2 : c₂ ≠ 0) (hs : s ≠ 0)
    (hv2 : v₂ = -1)
    (hd : v₃ ≤ v₁)
    (hha : 2 * v₁ - v₃ + 2 ≠ 0)
    (hv_nz1 : (((2 : K) * (v₁ : K)) - (v₃ : K) + (2 : K)) ≠ 0)
    (hs_nz1 : (((4 : K) * s) - (179 : K)) ≠ 0)
    (hs_nz2 : (((4 : K) * s) - (243 : K)) ≠ 0)
    (hs_nz3 : (((4 : K) * s) - (255 : K)) ≠ 0)
    (hs_nz4 : (s + (1 : K)) ≠ 0)
    (hs_nz5 : (s - (2 : K)) ≠ 0)
    (hs_nz6 : (s - (3 : K)) ≠ 0) :
    B1StepStgCond ⟨.XE (.TL), .XR, .XE (.TL), .XL, .XL, .XE (.TR), .XL, .XE (.TR), .XE (.TL), .XL, .XE (.TL), .XE (.TR), .XE (.TR), .XE (.TE 1), .XE (.TL), .XE (.TE 1)⟩ (v₁) (-1) (v₃) (c₁) c₂
      ⟨(-v₂ - v₃ - 1), (v₁ - v₂ - v₃), (-2 * v₂ - 1), (v₁ - 2 * v₂ - 1)⟩ ⟨(-v₃), (v₁ - v₃ + 1), (-v₂), (v₁ - v₂)⟩ ⟨(-v₃), 0, (-v₂), (-v₂ + v₃ - 1)⟩
      ⟨⟨2, 0, [(-(1 : K)), ((((8 : K) * (v₃ : K) * c₁ * c₂ + (32 : K) * c₁)) / (c₂))]⟩, ⟨2, -1, [((c₂) / ((24 : K))), (((-(3 : K) * (v₁ : K) * c₁ * c₂ + (5 : K) * (v₃ : K) * c₁ * c₂ - (16 : K) * c₁)) / ((9 : K)))]⟩, ⟨2, 1, [(((-(8 : K) * c₁)) / (c₂ * c₂))]⟩, ⟨2, 0, [((c₁) / ((3 : K) * c₂)), (((-(24 : K) * (v₁ : K) * c₁ * c₁ * c₂ + (64 : K) * (v₃ : K) * c₁ * c₁ * c₂ - (24 : K) * c₁ * c₁ * c₂ - (32 : K) * c₁ * c₁)) / ((9 : K) * c₂ * c₂))]⟩⟩
      ⟨⟨2, 0, [(-(1 : K)), ((((27 : K) * (v₃ : K) * c₁ * c₂ + (486 : K) * c₁)) / (c₂))]⟩, ⟨2, -1, [((c₂) / ((432 : K))), (((-(641 : K) * (v₁ : K) * c₁ * c₂ + (718 : K) * (v₃ : K) * c₁ * c₂ - (209 : K) * c₁ * c₂ - (8774 : K) * c₁)) / ((6912 : K)))]⟩, ⟨2, 1, [(((-(54 : K) * c₁)) / (c₂ * c₂)), (((-(432 : K) * (v₃ : K) * c₁ * c₁ * c₂ - (1728 : K) * c₁ * c₁)) / (c₂ * c₂ * c₂))]⟩, ⟨2, 0, [((c₁) / ((8 : K) * c₂)), (((-(641 : K) * (v₁ : K) * c₁ * c₁ * c₂ + (1278 : K) * (v₃ : K) * c₁ * c₁ * c₂ - (641 : K) * c₁ * c₁ * c₂ - (486 : K) * c₁ * c₁)) / ((128 : K) * c₂ * c₂))]⟩⟩
      ⟨⟨2, 0, [(-s - (1 : K))]⟩, ⟨2, 1, [(((-(3 : K) * c₁ * s - (3 : K) * c₁)) / (s))]⟩, ⟨4, 0, [((s) / (c₂))]⟩, ⟨4, 1, [((((3 : K) * c₁)) / (c₂))]⟩⟩
      ⟨(v₂ - v₃ + 1), (v₁ - v₂ - v₃), 1, (v₁ - 2 * v₂ - 1)⟩ ⟨(-2 * v₂ - v₃ - 2), (v₁ - 2 * v₂ - v₃ - 1), (-3 * v₂ - 2), (v₁ - 3 * v₂ - 2)⟩ ⟨(-v₃), (v₂ + 1), 1, (v₂ + v₃ + 1)⟩
      ⟨⟨2, 0, [(((-c₁)) / ((3 : K) * c₂)), ((((24 : K) * (v₁ : K) * c₁ * c₁ * c₂ - (40 : K) * (v₃ : K) * c₁ * c₁ * c₂ + (24 : K) * c₁ * c₁ * c₂ + (128 : K) * c₁ * c₁)) / ((9 : K) * c₂ * c₂))]⟩,
       ⟨2, 0, [(((-c₁)) / ((8 : K) * c₂)), ((((641 : K) * (v₁ : K) * c₁ * c₁ * c₂ - (846 : K) * (v₃ : K) * c₁ * c₁ * c₂ + (641 : K) * c₁ * c₁ * c₂ + (8262 : K) * c₁ * c₁)) / ((128 : K) * c₂ * c₂))]⟩,
       ⟨2, 1, [(((-(3 : K) * c₁ * s - (3 : K) * c₁)) / (c₂))]⟩,
       ⟨2, 0, [(1 : K), (((-(35 : K) * (v₃ : K) * c₁ * c₂ - (518 : K) * c₁)) / (c₂))]⟩,
       ⟨2, 1, [((((8 : K) * c₁ * s + (8 : K) * c₁)) / (c₂ * c₂)), (((-(162 : K) * c₁ * c₁ * s - (162 : K) * c₁ * c₁)) / (s * c₂ * c₂))]⟩,
       ⟨2, 2, [((((162 : K) * c₁ * c₁)) / (c₂ * c₂ * c₂))]⟩,
       ⟨2, 0, [(((c₁ * s)) / ((3 : K) * c₂ * c₂)), (((-(96 : K) * (v₁ : K) * c₁ * c₁ * c₂ * s + (256 : K) * (v₃ : K) * c₁ * c₁ * c₂ * s - (96 : K) * c₁ * c₁ * c₂ * s - (243 : K) * c₁ * c₁ * c₂ - (128 : K) * c₁ * c₁ * s)) / ((36 : K) * c₂ * c₂ * c₂))]⟩,
       ⟨2, 1, [((((3 : K) * c₁ * c₁)) / ((8 : K) * c₂ * c₂)), (((-(1923 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₂ + (3834 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₂ - (1923 : K) * c₁ * c₁ * c₁ * c₂ - (1458 : K) * c₁ * c₁ * c₁)) / ((128 : K) * c₂ * c₂ * c₂))]⟩,
       ⟨2, 0, [(((-c₁ * s - c₁)) / ((3 : K) * c₂)), ((((24 : K) * (v₁ : K) * c₁ * c₁ * c₂ * s + (24 : K) * (v₁ : K) * c₁ * c₁ * c₂ + (41 : K) * (v₃ : K) * c₁ * c₁ * c₂ * s + (41 : K) * (v₃ : K) * c₁ * c₁ * c₂ + (24 : K) * c₁ * c₁ * c₂ * s + (24 : K) * c₁ * c₁ * c₂ + (1586 : K) * c₁ * c₁ * s + (1586 : K) * c₁ * c₁)) / ((9 : K) * c₂ * c₂))]⟩,
       ⟨2, 1, [(((-c₁ * c₁ * c₁ * s - c₁ * c₁ * c₁)) / ((8 : K) * c₂ * c₂ * c₂)), ((((2307 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₂ * s + (2307 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₂ - (4858 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₂ * s - (4858 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₂ + (2307 : K) * c₁ * c₁ * c₁ * c₁ * c₂ * s + (2307 : K) * c₁ * c₁ * c₁ * c₁ * c₂ + (1970 : K) * c₁ * c₁ * c₁ * c₁ * s + (1970 : K) * c₁ * c₁ * c₁ * c₁)) / ((384 : K) * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨2, 0, [(((-c₁ * c₁)) / ((64 : K) * c₂)), ((((2307 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₂ - (3178 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₂ + (1923 : K) * c₁ * c₁ * c₁ * c₂ + (26834 : K) * c₁ * c₁ * c₁)) / ((3072 : K) * c₂ * c₂))]⟩,
       ⟨2, 1, [(((-(3 : K) * c₁ * c₁ * s - (3 : K) * c₁ * c₁)) / ((8 : K) * c₂ * s)), ((((1923 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₂ * s + (1923 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₂ - (2154 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₂ * s - (2154 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₂ + (1923 : K) * c₁ * c₁ * c₁ * c₂ * s + (1923 : K) * c₁ * c₁ * c₁ * c₂ + (26322 : K) * c₁ * c₁ * c₁ * s + (26322 : K) * c₁ * c₁ * c₁)) / ((128 : K) * s * c₂ * c₂))]⟩,
       ⟨2, -1, [(((c₁ * s + c₁)) / ((1296 : K))), (((-(2307 : K) * (v₁ : K) * c₁ * c₁ * c₂ * s * s - (2307 : K) * (v₁ : K) * c₁ * c₁ * c₂ * s + (3178 : K) * (v₃ : K) * c₁ * c₁ * c₂ * s * s + (3178 : K) * (v₃ : K) * c₁ * c₁ * c₂ * s - (1011 : K) * c₁ * c₁ * c₂ * s * s - (39 : K) * c₁ * c₁ * c₂ * s + (972 : K) * c₁ * c₁ * c₂ - (26834 : K) * c₁ * c₁ * s * s - (26834 : K) * c₁ * c₁ * s)) / ((62208 : K) * c₂ * s))]⟩,
       ⟨2, 1, [(((-c₁ * c₁ * c₁ * s - c₁ * c₁ * c₁)) / ((8 : K) * c₂ * c₂ * c₂)), ((((2307 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₂ * s + (2307 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₂ - (3178 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₂ * s - (3178 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₂ + (2307 : K) * c₁ * c₁ * c₁ * c₁ * c₂ * s + (2307 : K) * c₁ * c₁ * c₁ * c₁ * c₂ + (26834 : K) * c₁ * c₁ * c₁ * c₁ * s + (26834 : K) * c₁ * c₁ * c₁ * c₁)) / ((384 : K) * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨2, -1, [(((-c₂)) / ((24 : K))), ((((24 : K) * (v₁ : K) * c₁ * c₂ + (41 : K) * (v₃ : K) * c₁ * c₂ + (1586 : K) * c₁)) / ((72 : K)))]⟩,
       ⟨2, 0, [(((-c₁ * s - c₁)) / ((3 : K) * c₂)), ((((24 : K) * (v₁ : K) * c₁ * c₁ * c₂ * s + (24 : K) * (v₁ : K) * c₁ * c₁ * c₂ - (64 : K) * (v₃ : K) * c₁ * c₁ * c₂ * s - (64 : K) * (v₃ : K) * c₁ * c₁ * c₂ + (24 : K) * c₁ * c₁ * c₂ * s + (24 : K) * c₁ * c₁ * c₂ + (32 : K) * c₁ * c₁ * s + (32 : K) * c₁ * c₁)) / ((9 : K) * c₂ * c₂))]⟩,
       ⟨2, -2, [(((c₂ * c₂ * c₂)) / ((162 : K) * c₁ * c₁)), ((((4 : K) * c₂ * c₂ * c₂ * s + (3 : K) * c₂ * c₂ * c₂)) / ((24 : K) * c₁ * s))]⟩,
       ⟨2, 1, [((((9 : K) * c₁)) / ((8 : K) * s)), (((-(4617 : K) * (v₁ : K) * c₁ * c₁ * c₂ + (8430 : K) * (v₃ : K) * c₁ * c₁ * c₂ - (4617 : K) * c₁ * c₁ * c₂ - (2838 : K) * c₁ * c₁)) / ((128 : K) * c₂ * s))]⟩,
       ⟨2, 0, [(1 : K), ((((32 : K) * c₁ * s - (81 : K) * c₁)) / ((4 : K) * s))]⟩,
       ⟨2, 0, [(1 : K), ((((108 : K) * c₁ * s + (81 : K) * c₁)) / ((4 : K) * s))]⟩,
       ⟨2, 0, [(1 : K), (((-(81 : K) * c₁)) / ((4 : K) * s))]⟩,
       ⟨1, 0, [c₁]⟩,
       ⟨1, 0, [c₂]⟩,
       ⟨2, 0, [(1 : K), ((((32 : K) * (v₃ : K) * c₁ * s - (81 : K) * (v₃ : K) * c₁)) / ((4 : K) * s))]⟩,
       ⟨1, 0, [c₁]⟩,
       ⟨1, 0, [c₂]⟩,
       ⟨2, 0, [(1 : K), ((((108 : K) * (v₃ : K) * c₁ * s + (81 : K) * (v₃ : K) * c₁)) / ((4 : K) * s))]⟩,
       ⟨1, 0, [c₁]⟩,
       ⟨2, 0, [c₂, ((((81 : K) * c₁ * c₂)) / ((4 : K) * s))]⟩,
       ⟨2, 0, [(1 : K), (((-(81 : K) * (v₃ : K) * c₁)) / ((4 : K) * s))]⟩,
       ⟨1, 1, [((((8 : K) * c₁ * c₁ * s + (8 : K) * c₁ * c₁)) / (c₂ * c₂))]⟩,
       ⟨2, 0, [(1 : K), (((-(108 : K) * (v₃ : K) * c₁ * c₂ * s - (81 : K) * (v₃ : K) * c₁ * c₂ + (32 : K) * c₁ * s * s - (2040 : K) * c₁ * s)) / ((4 : K) * c₂ * s))]⟩,
       ⟨2, 0, [(((c₁ * s + c₁)) / ((3 : K) * c₂)), (((-(96 : K) * (v₁ : K) * c₁ * c₁ * c₂ * s * s - (96 : K) * (v₁ : K) * c₁ * c₁ * c₂ * s - (68 : K) * (v₃ : K) * c₁ * c₁ * c₂ * s * s - (311 : K) * (v₃ : K) * c₁ * c₁ * c₂ * s - (243 : K) * (v₃ : K) * c₁ * c₁ * c₂ - (96 : K) * c₁ * c₁ * c₂ * s * s - (96 : K) * c₁ * c₁ * c₂ * s + (96 : K) * c₁ * c₁ * s * s * s - (6152 : K) * c₁ * c₁ * s * s - (6248 : K) * c₁ * c₁ * s)) / ((36 : K) * s * c₂ * c₂))]⟩,
       ⟨1, 2, [((((162 : K) * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂))]⟩,
       ⟨2, 0, [(1 : K)]⟩,
       ⟨2, 1, [((((3 : K) * c₁ * c₁)) / ((8 : K) * c₂ * c₂)), (((-(1923 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₂ * s + (3834 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₂ * s - (972 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₂ - (1923 : K) * c₁ * c₁ * c₁ * c₂ * s - (1458 : K) * c₁ * c₁ * c₁ * s)) / ((128 : K) * s * c₂ * c₂ * c₂))]⟩,
       ⟨2, 1, [(((c₁ * c₁ * c₁ * s)) / ((8 : K) * c₂ * c₂ * c₂)), (((-(2307 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₂ * s + (4858 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₂ * s - (2307 : K) * c₁ * c₁ * c₁ * c₁ * c₂ * s - (1970 : K) * c₁ * c₁ * c₁ * c₁ * s)) / ((384 : K) * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 1, [((((3 : K) * c₁ * c₁)) / ((8 : K) * c₂ * c₂))]⟩,
       ⟨2, 1, [(((-c₁ * c₁ * c₁ * s)) / ((8 : K) * c₂ * c₂ * c₂)), ((((2307 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₂ * s - (4858 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₂ * s + (2307 : K) * c₁ * c₁ * c₁ * c₁ * c₂ * s + (1970 : K) * c₁ * c₁ * c₁ * c₁ * s)) / ((384 : K) * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 2, [(((c₁ * c₁ * c₁ * c₁ * c₁ * s * s + c₁ * c₁ * c₁ * c₁ * c₁ * s)) / (c₂ * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 2, [(((c₁ * c₁ * c₁ * c₁ * c₁ * s * s + c₁ * c₁ * c₁ * c₁ * c₁ * s)) / (c₂ * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 2, [(((-(4 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s + (251 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s + (255 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s)) / ((12 : K) * c₂ * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨2, 1, [(((-c₁ * c₁ * c₁ * s - c₁ * c₁ * c₁)) / ((8 : K) * c₂ * c₂ * c₂)), ((((2307 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₂ * s * s + (2307 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₂ * s - (4858 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₂ * s * s - (3886 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₂ * s + (972 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₂ + (2307 : K) * c₁ * c₁ * c₁ * c₁ * c₂ * s * s + (2307 : K) * c₁ * c₁ * c₁ * c₁ * c₂ * s + (3122 : K) * c₁ * c₁ * c₁ * c₁ * s * s + (3122 : K) * c₁ * c₁ * c₁ * c₁ * s)) / ((384 : K) * s * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 2, [((((4 : K) * c₁ * c₁ * c₁ * c₁ * s * s - (239 : K) * c₁ * c₁ * c₁ * c₁ * s - (243 : K) * c₁ * c₁ * c₁ * c₁)) / ((4 : K) * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 0, [(-(1 : K))]⟩,
       ⟨1, 0, [((((4 : K) * s - (255 : K))) / ((12 : K)))]⟩,
       ⟨1, 0, [(((-(4 : K) * c₂ * s + (243 : K) * c₂)) / ((4 : K) * c₁ * s))]⟩,
       ⟨1, 0, [(-(1 : K))]⟩,
       ⟨1, 0, [(((12 : K)) / ((((4 : K) * s) - (255 : K))))]⟩,
       ⟨1, 0, [(((-(4 : K) * c₁ * s)) / (c₂ * (((4 : K) * s) - (243 : K))))]⟩,
       ⟨⟨1, 0, [(-(1 : K))]⟩, ⟨1, -1, [(((-c₂)) / ((2 : K) * (((4 : K) * s) - (255 : K))))]⟩, ⟨1, 1, [(((-(8 : K) * c₁ * s - (8 : K) * c₁)) / (c₂ * c₂))]⟩, ⟨1, 0, [(((-(4 : K) * c₁ * s - (4 : K) * c₁)) / (c₂ * (((4 : K) * s) - (255 : K))))]⟩⟩,
       ⟨⟨1, 0, [(-(1 : K))]⟩, ⟨1, -2, [((((2 : K) * c₂ * c₂ * s)) / ((81 : K) * c₁ * (((4 : K) * s) - (243 : K))))]⟩, ⟨1, 2, [((((162 : K) * c₁ * c₁)) / (c₂ * c₂ * c₂))]⟩, ⟨1, 0, [(((-(4 : K) * c₁ * s)) / (c₂ * (((4 : K) * s) - (243 : K))))]⟩⟩,
       ⟨⟨1, 0, [((((4 : K) * s - (255 : K))) / ((12 : K)))]⟩, ⟨1, 1, [((((12 : K) * c₁ * s - (765 : K) * c₁)) / ((32 : K) * s))]⟩, ⟨1, 0, [(((-(4 : K) * s + (243 : K))) / ((12 : K) * c₂))]⟩, ⟨1, 1, [(((-(12 : K) * c₁ * s + (729 : K) * c₁)) / ((32 : K) * c₂ * s))]⟩⟩⟩ := by
  dsimp (config := { zeta := true, beta := true, iota := true, proj := true }) only [B1StepStgCond]
  try generalize h__d1 : (((2 : K) * (v₁ : K)) - (v₃ : K) + (2 : K)) = d__1 at *
  try generalize h__d2 : (((4 : K) * s) - (179 : K)) = d__2 at *
  try generalize h__d3 : (((4 : K) * s) - (243 : K)) = d__3 at *
  try generalize h__d4 : (((4 : K) * s) - (255 : K)) = d__4 at *
  try generalize h__d5 : (s + (1 : K)) = d__5 at *
  try generalize h__d6 : (s - (2 : K)) = d__6 at *
  try generalize h__d7 : (s - (3 : K)) = d__7 at *
  refine ⟨⟨by omega, by omega, by omega, by omega, by omega, by omega,
      by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
      by omega, by omega, by omega, by omega⟩,
     ⟨by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (8 : K) ≠ 0)) hc1) hs_nz4) (mul_ne_zero (hc2) hc2))⟩, by b1_jp,
      (by b1_om), by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (hc1) hs) (mul_ne_zero (mul_ne_zero ((by norm_num : (3 : K) ≠ 0)) hc2) hc2))⟩, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (hc1) hs_nz4) ((by norm_num : (1296 : K) ≠ 0)))⟩, by b1_jp,
      (by b1_om), by b1_jp⟩,
     ⟨⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-1 : K) ≠ 0)) hs_nz4) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (8 : K) ≠ 0)) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-1 : K) ≠ 0)) hs_nz4) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (8 : K) ≠ 0)) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-1 : K) ≠ 0)) hs_nz4) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (8 : K) ≠ 0)) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-1 : K) ≠ 0)) hc1) hs_nz4) (mul_ne_zero ((by norm_num : (3 : K) ≠ 0)) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-1 : K) ≠ 0)) hc1) hs_nz4) (mul_ne_zero ((by norm_num : (3 : K) ≠ 0)) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      by b1_jp,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (3 : K) ≠ 0)) hc1) hc1) (mul_ne_zero (mul_ne_zero ((by norm_num : (8 : K) ≠ 0)) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩⟩,
     ⟨by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev⟩,
     ⟨by b1_jp, ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (by norm_num : (1 : K) ≠ 0)⟩, by b1_jp, by b1_jp,
      by b1_jp, ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (by norm_num : (1 : K) ≠ 0)⟩, by b1_jp,
      by b1_jp, by b1_jp, (by b1_om), by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-1 : K) ≠ 0)) hs) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (8 : K) ≠ 0)) hc2) hc2) hc2))⟩, by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hs) hs_nz4) hc1) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2) hc2) hc2))⟩, by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hs) hs_nz4) hc1) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2) hc2) hc2))⟩, by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_zto, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-1 : K) ≠ 0)) hs) hs_nz4) hs_nz3) hc1) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (12 : K) ≠ 0)) hc2) hc2) hc2) hc2) hc2))⟩, by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-1 : K) ≠ 0)) hs_nz4) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (8 : K) ≠ 0)) hc2) hc2) hc2))⟩, by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_zto, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hs_nz4) hs_nz2) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (4 : K) ≠ 0)) hc2) hc2) hc2) hc2))⟩, by b1_jp⟩,
     ⟨⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-1 : K) ≠ 0)) hs) hs_nz4) hc1) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-1 : K) ≠ 0)) hs) hs_nz4) hc1) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-1 : K) ≠ 0)) hs) hs_nz4) hc1) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (by norm_num : (-1 : K) ≠ 0), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (hs_nz3) ((by norm_num : (12 : K) ≠ 0))), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-1 : K) ≠ 0)) hc2) hs_nz2) (mul_ne_zero (mul_ne_zero ((by norm_num : (4 : K) ≠ 0)) hc1) hs)), by b1_om, by b1_om, by b1_eq⟩,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp⟩⟩

set_option linter.unusedVariables false in
set_option maxHeartbeats 6000000 in
private theorem c1a_B0_L3_cond {K : Type u} [Field K] [CharZero K]
    (v₁ v₂ v₃ : ℤ) {c₁ c₂ s : K}
    (hc1 : c₁ ≠ 0) (hc2 : c₂ ≠ 0) (hs : s ≠ 0)
    (hv2 : v₂ = -1)
    (hd : v₃ ≤ v₁)
    (hha : 2 * v₁ - v₃ + 2 ≠ 0)
    (hv_nz1 : (((2 : K) * (v₁ : K)) - (v₃ : K) + (2 : K)) ≠ 0)
    (hs_nz1 : (((4 : K) * s) - (179 : K)) ≠ 0)
    (hs_nz2 : (((4 : K) * s) - (243 : K)) ≠ 0)
    (hs_nz3 : (((4 : K) * s) - (255 : K)) ≠ 0)
    (hs_nz4 : (s + (1 : K)) ≠ 0)
    (hs_nz5 : (s - (2 : K)) ≠ 0)
    (hs_nz6 : (s - (3 : K)) ≠ 0) :
    B1StepStgCond ⟨.XE (.TL), .XR, .XE (.TL), .XL, .XL, .XE (.TR), .XL, .XE (.TE 0), .XR, .XL, .XL, .XE (.TR), .XE (.TE 0), .XE (.TR), .XL, .XE (.TR)⟩ (v₁) (-1) (v₃) (c₁) c₂
      ⟨(-v₁ - 1), (-v₁ + v₃ - 1), (-v₁ + v₃), (-v₁ + 2 * v₃ - 1)⟩ ⟨(-v₂ - v₃ - 1), (-v₁ - v₂ + v₃ - 2), (-v₂), (-v₁ - v₂ + 2 * v₃ - 2)⟩ ⟨(-v₃), (v₂ + 1), 1, (v₂ + v₃ + 1)⟩
      ⟨⟨1, 1, [(-(3 : K))]⟩, ⟨1, 2, [(-(6 : K) * c₁)]⟩, ⟨1, 1, [(((3 : K)) / (c₂))]⟩, ⟨1, 2, [((((6 : K) * c₁)) / (c₂))]⟩⟩
      ⟨⟨1, 0, [(((-(19 : K))) / ((3 : K)))]⟩, ⟨1, 2, [(((-(57 : K) * c₁)) / ((2 : K)))]⟩, ⟨1, 0, [(((16 : K)) / ((3 : K) * c₂))]⟩, ⟨1, 2, [((((24 : K) * c₁)) / (c₂))]⟩⟩
      ⟨⟨1, 0, [((((4 : K) * s - (255 : K))) / ((12 : K)))]⟩, ⟨1, 1, [((((12 : K) * c₁ * s - (765 : K) * c₁)) / ((32 : K) * s))]⟩, ⟨1, 0, [(((-(4 : K) * s + (243 : K))) / ((12 : K) * c₂))]⟩, ⟨1, 1, [(((-(12 : K) * c₁ * s + (729 : K) * c₁)) / ((32 : K) * c₂ * s))]⟩⟩
      ⟨(-v₂ - v₃ - 1), (v₁ - v₂ - v₃), 1, (v₁ + 1)⟩ ⟨(-v₁ - 1), (v₁ - v₃ + 1), (-v₁ + v₃), (v₁ + 1)⟩ ⟨(-2 * v₁ + v₃ - 2), (-2 * v₁ + 2 * v₃ - 2), (-2 * v₁ + 2 * v₃ - 1), (-2 * v₁ + 3 * v₃ - 2)⟩
      ⟨⟨1, 3, [(((-(18 : K) * c₁)) / (c₂))]⟩,
       ⟨1, 2, [(((-(152 : K) * c₁)) / (c₂))]⟩,
       ⟨1, 1, [(((-(16 : K) * c₁ * s * s + (1992 : K) * c₁ * s - (61965 : K) * c₁)) / ((128 : K) * c₂ * s))]⟩,
       ⟨1, 1, [(19 : K)]⟩,
       ⟨1, 1, [((((4 : K) * s - (255 : K))) / ((4 : K) * c₂))]⟩,
       ⟨1, 2, [((((12 : K) * c₁ * s - (729 : K) * c₁)) / ((2 : K) * s * c₂ * c₂))]⟩,
       ⟨1, 2, [(((-(4 : K) * c₁ * s + (243 : K) * c₁)) / ((2 : K) * c₂ * c₂))]⟩,
       ⟨1, 3, [(((-(36 : K) * c₁ * c₁ * s + (2187 : K) * c₁ * c₁)) / ((4 : K) * s * c₂ * c₂))]⟩,
       ⟨1, 3, [((((76 : K) * c₁ * s - (4845 : K) * c₁)) / ((2 : K) * c₂))]⟩,
       ⟨1, 5, [(((-(144 : K) * c₁ * c₁ * c₁ * s * s + (17928 : K) * c₁ * c₁ * c₁ * s - (557685 : K) * c₁ * c₁ * c₁)) / ((8 : K) * s * c₂ * c₂ * c₂))]⟩,
       ⟨1, 5, [(((-(684 : K) * c₁ * c₁ * c₁ * s + (41553 : K) * c₁ * c₁ * c₁)) / ((2 : K) * s * c₂ * c₂))]⟩,
       ⟨1, 4, [((((684 : K) * c₁ * c₁ * s - (43605 : K) * c₁ * c₁)) / ((4 : K) * c₂ * s))]⟩,
       ⟨1, 4, [((((228 : K) * c₁ * c₁ * s - (14535 : K) * c₁ * c₁)) / ((4 : K) * c₂))]⟩,
       ⟨1, 6, [(((-(2736 : K) * c₁ * c₁ * c₁ * s * s + (340632 : K) * c₁ * c₁ * c₁ * s - (10596015 : K) * c₁ * c₁ * c₁)) / ((8 : K) * s * c₂ * c₂ * c₂))]⟩,
       ⟨1, 2, [((38 : K) * c₁)]⟩,
       ⟨1, 2, [((((4 : K) * c₁ * s - (255 : K) * c₁)) / ((2 : K) * c₂))]⟩,
       ⟨1, -2, [((((2 : K) * c₂ * c₂ * s)) / ((3 : K) * c₁ * (((4 : K) * s) - (243 : K))))]⟩,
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
       ⟨1, 1, [((((4 : K) * c₁ * s - (255 : K) * c₁)) / ((4 : K) * c₂))]⟩,
       ⟨1, 1, [((((4 : K) * s - (179 : K))) / ((4 : K)))]⟩,
       ⟨1, 3, [(((-(16 : K) * c₁ * s * s + (1736 : K) * c₁ * s - (45645 : K) * c₁)) / ((8 : K) * c₂))]⟩,
       ⟨1, 2, [((((12 : K) * c₁ * c₁ * s - (729 : K) * c₁ * c₁)) / ((2 : K) * s * c₂ * c₂))]⟩,
       ⟨1, 2, [((((12 : K) * c₁ * s - (729 : K) * c₁)) / ((2 : K) * c₂ * s))]⟩,
       ⟨1, 3, [(((-(36 : K) * c₁ * c₁ * s + (2187 : K) * c₁ * c₁)) / ((4 : K) * s * c₂ * c₂))]⟩,
       ⟨1, 5, [((((144 : K) * c₁ * c₁ * c₁ * s * s - (17496 : K) * c₁ * c₁ * c₁ * s + (531441 : K) * c₁ * c₁ * c₁)) / ((8 : K) * s * c₂ * c₂ * c₂))]⟩,
       ⟨1, 3, [(((-(36 : K) * c₁ * c₁ * s + (2187 : K) * c₁ * c₁)) / ((4 : K) * s * c₂ * c₂))]⟩,
       ⟨1, 7, [(((-(1728 : K) * c₁ * c₁ * c₁ * c₁ * s * s * s + (314928 : K) * c₁ * c₁ * c₁ * c₁ * s * s - (19131876 : K) * c₁ * c₁ * c₁ * c₁ * s + (387420489 : K) * c₁ * c₁ * c₁ * c₁)) / ((16 : K) * s * s * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 6, [((((576 : K) * c₁ * c₁ * c₁ * c₁ * s * s * s - (106704 : K) * c₁ * c₁ * c₁ * c₁ * s * s + (6587244 : K) * c₁ * c₁ * c₁ * c₁ * s - (135517455 : K) * c₁ * c₁ * c₁ * c₁)) / ((32 : K) * s * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 8, [(((-(1728 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s + (320112 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (19761732 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s + (406552365 : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / (s * s * c₂ * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 8, [((((2304 : K) * c₁ * c₁ * c₁ * c₁ * s * s * s * s - (529920 : K) * c₁ * c₁ * c₁ * c₁ * s * s * s + (45448992 : K) * c₁ * c₁ * c₁ * c₁ * s * s - (1721186496 : K) * c₁ * c₁ * c₁ * c₁ * s + (24257624445 : K) * c₁ * c₁ * c₁ * c₁)) / ((64 : K) * s * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 7, [(((-(1728 : K) * c₁ * c₁ * c₁ * c₁ * s * s * s + (320112 : K) * c₁ * c₁ * c₁ * c₁ * s * s - (19761732 : K) * c₁ * c₁ * c₁ * c₁ * s + (406552365 : K) * c₁ * c₁ * c₁ * c₁)) / ((16 : K) * s * s * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 6, [((((576 : K) * c₁ * c₁ * c₁ * s * s * s - (97488 : K) * c₁ * c₁ * c₁ * s * s + (5439852 : K) * c₁ * c₁ * c₁ * s - (99825615 : K) * c₁ * c₁ * c₁)) / ((32 : K) * s * c₂ * c₂ * c₂))]⟩,
       ⟨1, 2, [((((96 : K) * c₁)) / (c₂ * s))]⟩,
       ⟨1, 2, [(((-(4 : K) * s + (179 : K))) / ((2 : K)))]⟩,
       ⟨1, 0, [(((-(4 : K) * c₂ * s + (179 : K) * c₂)) / (c₁ * (((4 : K) * s) - (243 : K))))]⟩,
       ⟨1, -2, [(((c₂ * s)) / ((96 : K) * c₁))]⟩,
       ⟨1, -2, [(((-(2 : K))) / ((((4 : K) * s) - (179 : K))))]⟩,
       ⟨1, 0, [(((-(4 : K) * c₁ * s + (243 : K) * c₁)) / (c₂ * (((4 : K) * s) - (179 : K))))]⟩,
       ⟨⟨1, -1, [((((19 : K) * c₂ * s)) / ((96 : K) * c₁))]⟩, ⟨1, 0, [(((-(76 : K) * c₁)) / ((((4 : K) * s) - (179 : K))))]⟩, ⟨1, -1, [((((4 : K) * s * s - (255 : K) * s)) / ((384 : K) * c₁))]⟩, ⟨1, 0, [(((-(4 : K) * c₁ * s + (255 : K) * c₁)) / (c₂ * (((4 : K) * s) - (179 : K))))]⟩⟩,
       ⟨⟨1, 2, [((((96 : K) * c₁)) / (c₂ * s))]⟩, ⟨1, 0, [(((-(64 : K) * c₁)) / ((((4 : K) * s) - (179 : K))))]⟩, ⟨1, 2, [((((12 : K) * c₁ * s - (729 : K) * c₁)) / ((2 : K) * s * c₂ * c₂))]⟩, ⟨1, 0, [(((-(4 : K) * c₁ * s + (243 : K) * c₁)) / (c₂ * (((4 : K) * s) - (179 : K))))]⟩⟩,
       ⟨⟨1, 2, [(((-(4 : K) * s + (179 : K))) / ((2 : K)))]⟩, ⟨1, 3, [(((-(36 : K) * c₁ * s + (1611 : K) * c₁)) / ((4 : K) * s))]⟩, ⟨1, 2, [((((4 : K) * s - (179 : K))) / ((2 : K) * c₂))]⟩, ⟨1, 3, [((((36 : K) * c₁ * s - (1611 : K) * c₁)) / ((4 : K) * c₂ * s))]⟩⟩⟩ := by
  dsimp (config := { zeta := true, beta := true, iota := true, proj := true }) only [B1StepStgCond]
  try generalize h__d1 : (((2 : K) * (v₁ : K)) - (v₃ : K) + (2 : K)) = d__1 at *
  try generalize h__d2 : (((4 : K) * s) - (179 : K)) = d__2 at *
  try generalize h__d3 : (((4 : K) * s) - (243 : K)) = d__3 at *
  try generalize h__d4 : (((4 : K) * s) - (255 : K)) = d__4 at *
  try generalize h__d5 : (s + (1 : K)) = d__5 at *
  try generalize h__d6 : (s - (2 : K)) = d__6 at *
  try generalize h__d7 : (s - (3 : K)) = d__7 at *
  refine ⟨⟨by omega, by omega, by omega, by omega, by omega, by omega,
      by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
      by omega, by omega, by omega, by omega⟩,
     ⟨by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero (hs_nz3) (mul_ne_zero ((by norm_num : (4 : K) ≠ 0)) hc2))⟩, by b1_jp,
      (by b1_om), by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-1 : K) ≠ 0)) hc1) hs_nz2) (mul_ne_zero (mul_ne_zero ((by norm_num : (2 : K) ≠ 0)) hc2) hc2))⟩, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (57 : K) ≠ 0)) hs_nz3) hc1) hc1) (mul_ne_zero ((by norm_num : (4 : K) ≠ 0)) hc2))⟩, by b1_jp,
      (by b1_om), by b1_jp⟩,
     ⟨⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-171 : K) ≠ 0)) hs_nz3) hs_nz2) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (8 : K) ≠ 0)) hs) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-171 : K) ≠ 0)) hs_nz3) hs_nz2) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (8 : K) ≠ 0)) hs) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-171 : K) ≠ 0)) hs_nz3) hs_nz2) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (8 : K) ≠ 0)) hs) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (19 : K) ≠ 0)) hc1) hs_nz3) (mul_ne_zero ((by norm_num : (2 : K) ≠ 0)) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (19 : K) ≠ 0)) hc1) hs_nz3) (mul_ne_zero ((by norm_num : (2 : K) ≠ 0)) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      by b1_jp,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-9 : K) ≠ 0)) hs_nz2) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (4 : K) ≠ 0)) hs) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩⟩,
     ⟨by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev⟩,
     ⟨by b1_jp, ⟨by b1_om, by b1_om, by b1_om, by b1_zto, by b1_nz_goal (div_ne_zero (hs_nz1) ((by norm_num : (4 : K) ≠ 0)))⟩, by b1_jp, by b1_jp,
      by b1_jp, (by b1_om), by b1_jp,
      by b1_jp, by b1_jp, (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (9 : K) ≠ 0)) hs_nz3) hs_nz2) hs_nz2) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (32 : K) ≠ 0)) hs) hc2) hc2) hc2) hc2))⟩, by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_zto, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-27 : K) ≠ 0)) hs_nz3) hs_nz2) hs_nz2) hc1) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hs) hs) hc2) hc2) hc2) hc2) hc2))⟩, by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (9 : K) ≠ 0)) hs_nz3) hs_nz1) hs_nz2) hs_nz2) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (64 : K) ≠ 0)) hs) hc2) hc2) hc2) hc2))⟩, by b1_jp,
      (by b1_om), by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (9 : K) ≠ 0)) hs_nz3) hs_nz2) hs_nz1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (32 : K) ≠ 0)) hs) hc2) hc2) hc2))⟩, by b1_jp⟩,
     ⟨⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-9 : K) ≠ 0)) hs_nz3) hs_nz2) hs_nz2) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (32 : K) ≠ 0)) hs) hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-9 : K) ≠ 0)) hs_nz3) hs_nz2) hs_nz2) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (32 : K) ≠ 0)) hs) hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-9 : K) ≠ 0)) hs_nz3) hs_nz2) hs_nz2) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (32 : K) ≠ 0)) hs) hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero ((by norm_num : (96 : K) ≠ 0)) hc1) (mul_ne_zero (hc2) hs)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero ((by norm_num : (-1 : K) ≠ 0)) hs_nz1) ((by norm_num : (2 : K) ≠ 0))), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-1 : K) ≠ 0)) hc2) hs_nz1) (mul_ne_zero (hc1) hs_nz2)), by b1_om, by b1_om, by b1_eq⟩,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp⟩⟩

set_option linter.unusedVariables false in
set_option maxHeartbeats 6000000 in
private theorem c1a_B0_R0_cond {K : Type u} [Field K] [CharZero K]
    (v₁ v₂ v₃ : ℤ) {c₁ c₂ s : K}
    (hc1 : c₁ ≠ 0) (hc2 : c₂ ≠ 0) (hs : s ≠ 0)
    (hv2 : v₂ = -1)
    (hd : v₃ ≤ v₁)
    (hha : 2 * v₁ - v₃ + 2 ≠ 0)
    (hv_nz1 : (((2 : K) * (v₁ : K)) - (v₃ : K) + (2 : K)) ≠ 0)
    (hs_nz1 : (((4 : K) * s) - (179 : K)) ≠ 0)
    (hs_nz2 : (((4 : K) * s) - (243 : K)) ≠ 0)
    (hs_nz3 : (((4 : K) * s) - (255 : K)) ≠ 0)
    (hs_nz4 : (s + (1 : K)) ≠ 0)
    (hs_nz5 : (s - (2 : K)) ≠ 0)
    (hs_nz6 : (s - (3 : K)) ≠ 0) :
    B1StepStgCond ⟨.XE (.TL), .XR, .XE (.TL), .XL, .XL, .XE (.TR), .XL, .XE (.TE 0), .XE (.TL), .XL, .XL, .XE (.TR), .XE (.TR), .XE (.TE 0), .XL, .XE (.TE 0)⟩ (v₁) (-1) (v₃) (c₁) c₂
      ⟨(-v₃), 0, (-v₂), (-v₂ + v₃ - 1)⟩ ⟨(-v₃), 0, (-v₂), (-v₂ + v₃ - 1)⟩ ⟨(-v₃), 0, (-v₂), (-v₂ + v₃ - 1)⟩
      ⟨⟨2, 0, [(-(2 : K))]⟩, ⟨2, 1, [(-(4 : K) * c₁)]⟩, ⟨4, 0, [(((1 : K)) / (c₂))]⟩, ⟨4, 1, [((((2 : K) * c₁)) / (c₂))]⟩⟩
      ⟨⟨2, 0, [(-(2 : K))]⟩, ⟨2, 1, [(-(6 : K) * c₁)]⟩, ⟨4, 0, [(((1 : K)) / (c₂))]⟩, ⟨4, 1, [((((3 : K) * c₁)) / (c₂))]⟩⟩
      ⟨⟨2, 0, [(-s - (1 : K))]⟩, ⟨2, 1, [(((-(3 : K) * c₁ * s - (3 : K) * c₁)) / (s))]⟩, ⟨4, 0, [((s) / (c₂))]⟩, ⟨4, 1, [((((3 : K) * c₁)) / (c₂))]⟩⟩
      ⟨(v₂ - v₃ + 1), (v₁ - v₃ + 1), 1, (v₁ - v₂)⟩ ⟨(-v₂ - v₃ - 1), (v₁ - v₂ - v₃), (-2 * v₂ - 1), (v₁ - 2 * v₂ - 1)⟩ ⟨(-v₁ - 1), (-v₁ + v₃ - 1), (-v₁ + v₃), (-v₁ + 2 * v₃ - 1)⟩
      ⟨⟨2, 1, [(((-(4 : K) * c₁)) / (c₂))]⟩,
       ⟨2, 1, [(((-(6 : K) * c₁)) / (c₂))]⟩,
       ⟨2, 1, [(((-(3 : K) * c₁ * s - (3 : K) * c₁)) / (c₂))]⟩,
       ⟨2, 0, [(4 : K)]⟩,
       ⟨2, 0, [(((-s - (1 : K))) / (c₂)), ((((6 : K) * c₁ * s + (6 : K) * c₁)) / (c₂ * s))]⟩,
       ⟨2, 1, [(((-(6 : K) * c₁)) / (c₂ * c₂))]⟩,
       ⟨2, 1, [((((2 : K) * c₁ * s)) / (c₂ * c₂)), (((-(12 : K) * c₁ * c₁)) / (c₂ * c₂))]⟩,
       ⟨2, 2, [((((9 : K) * c₁ * c₁)) / (c₂ * c₂))]⟩,
       ⟨2, 1, [(((-(8 : K) * c₁ * s - (8 : K) * c₁)) / (c₂))]⟩,
       ⟨2, 3, [(((-(18 : K) * c₁ * c₁ * c₁ * s - (18 : K) * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂))]⟩,
       ⟨2, 3, [((((72 : K) * c₁ * c₁ * c₁)) / (c₂ * c₂))]⟩,
       ⟨2, 2, [(((-(36 : K) * c₁ * c₁ * s - (36 : K) * c₁ * c₁)) / (c₂ * s))]⟩,
       ⟨2, 2, [(((-(12 : K) * c₁ * c₁ * s - (12 : K) * c₁ * c₁)) / (c₂)), (((-(72 : K) * c₁ * c₁ * c₁ * s - (72 : K) * c₁ * c₁ * c₁)) / (c₂ * s))]⟩,
       ⟨2, 3, [(((-(72 : K) * c₁ * c₁ * c₁ * s - (72 : K) * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂))]⟩,
       ⟨2, 1, [((8 : K) * c₁)]⟩,
       ⟨2, 1, [(((-(2 : K) * c₁ * s - (2 : K) * c₁)) / (c₂))]⟩,
       ⟨2, -1, [(((-c₂ * c₂)) / ((6 : K) * c₁)), (((-c₂ * c₂)) / (s))]⟩,
       ⟨2, 1, [((((9 : K) * c₁)) / ((2 : K) * s))]⟩,
       ⟨2, 0, [(1 : K), (((-(6 : K) * c₁)) / (s))]⟩,
       ⟨2, 0, [(1 : K), ((((6 : K) * c₁)) / (s))]⟩,
       ⟨2, 0, [(1 : K), (((-(6 : K) * c₁)) / (s))]⟩,
       ⟨2, 0, [c₁, (((-(6 : K) * (v₁ : K) * c₁ * c₁)) / (s))]⟩,
       ⟨2, 0, [c₂, ((((6 : K) * c₁ * c₂)) / (s))]⟩,
       ⟨2, 0, [(1 : K), (((-(6 : K) * (v₃ : K) * c₁)) / (s))]⟩,
       ⟨1, 0, [c₁]⟩,
       ⟨1, 0, [c₂]⟩,
       ⟨2, 0, [(1 : K), ((((6 : K) * (v₃ : K) * c₁)) / (s))]⟩,
       ⟨1, 0, [c₁]⟩,
       ⟨2, 0, [c₂, ((((6 : K) * c₁ * c₂)) / (s))]⟩,
       ⟨2, 0, [(1 : K), (((-(6 : K) * (v₃ : K) * c₁)) / (s))]⟩,
       ⟨2, 0, [(((-c₁ * s - c₁)) / (c₂)), ((((6 : K) * (v₁ : K) * c₁ * c₁ * s + (6 : K) * (v₁ : K) * c₁ * c₁ + (6 : K) * c₁ * c₁ * s + (6 : K) * c₁ * c₁)) / (c₂ * s))]⟩,
       ⟨2, 0, [(-s + (3 : K)), (((-(24 : K) * (v₃ : K) * c₁)) / (s))]⟩,
       ⟨2, 1, [(((-(2 : K) * c₁ * s * s + (4 : K) * c₁ * s + (6 : K) * c₁)) / (c₂)), (((-(48 : K) * (v₃ : K) * c₁ * c₁ * s - (48 : K) * (v₃ : K) * c₁ * c₁)) / (c₂ * s))]⟩,
       ⟨1, 1, [(((-(6 : K) * c₁ * c₁)) / (c₂ * c₂))]⟩,
       ⟨2, 0, [(1 : K), (((-(6 : K) * c₁)) / (c₂))]⟩,
       ⟨2, 2, [((((9 : K) * c₁ * c₁)) / (c₂ * c₂)), (((-(54 : K) * (v₃ : K) * c₁ * c₁ * c₁)) / (s * c₂ * c₂))]⟩,
       ⟨2, 3, [((((18 : K) * c₁ * c₁ * c₁ * s)) / (c₂ * c₂ * c₂))]⟩,
       ⟨1, 2, [((((9 : K) * c₁ * c₁)) / (c₂ * c₂))]⟩,
       ⟨2, 3, [(((-(18 : K) * c₁ * c₁ * c₁ * s)) / (c₂ * c₂ * c₂)), ((((108 : K) * c₁ * c₁ * c₁ * c₁ * s)) / (c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨2, 3, [(((-(18 : K) * c₁ * c₁ * c₁ * c₁ * s * s - (18 : K) * c₁ * c₁ * c₁ * c₁ * s)) / (c₂ * c₂ * c₂ * c₂)), ((((108 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ * s + (108 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ - (108 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ * s - (108 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ + (108 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ * s + (108 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ + (108 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s + (108 : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 3, [(((-(18 : K) * c₁ * c₁ * c₁ * c₁ * s * s - (18 : K) * c₁ * c₁ * c₁ * c₁ * s)) / (c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨2, 4, [((((36 : K) * c₁ * c₁ * c₁ * c₁ * s * s * s - (36 : K) * c₁ * c₁ * c₁ * c₁ * s * s - (72 : K) * c₁ * c₁ * c₁ * c₁ * s)) / (c₂ * c₂ * c₂ * c₂)), ((((216 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ * s * s + (432 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ * s + (216 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ - (216 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (216 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s)) / (c₂ * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨2, 3, [(((-(18 : K) * c₁ * c₁ * c₁ * s - (18 : K) * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂)), ((((108 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₂ * s + (108 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₂ + (108 : K) * c₁ * c₁ * c₁ * c₁ * s * s + (108 : K) * c₁ * c₁ * c₁ * c₁ * s)) / (s * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨2, 3, [(((-(18 : K) * c₁ * c₁ * c₁ * s * s + (18 : K) * c₁ * c₁ * c₁ * s + (36 : K) * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂)), (((-(324 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₂ * s - (324 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₂ + (108 : K) * c₁ * c₁ * c₁ * c₁ * s * s + (108 : K) * c₁ * c₁ * c₁ * c₁ * s)) / (s * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 0, [(-(1 : K))]⟩,
       ⟨2, 1, [((2 : K) * s - (4 : K)), ((((12 : K) * (v₁ : K) * c₁ * c₂ * s - (24 : K) * (v₁ : K) * c₁ * c₂ + (36 : K) * (v₃ : K) * c₁ * c₂ + (12 : K) * c₁ * c₂ * s - (24 : K) * c₁ * c₂ - (24 : K) * c₁)) / (c₂ * s))]⟩,
       ⟨2, 0, [(((-c₂ * s + (2 : K) * c₂)) / (c₁ * s)), (((-(6 : K) * (v₁ : K) * c₂ * s + (12 : K) * (v₁ : K) * c₂ + (6 : K) * (v₃ : K) * c₂ * s - (30 : K) * (v₃ : K) * c₂ - (6 : K) * c₂ * s + (12 : K) * c₂ + (12 : K))) / (s * s))]⟩,
       ⟨1, 0, [(-(1 : K))]⟩,
       ⟨1, -1, [(((1 : K)) / ((2 : K) * (s - (2 : K))))]⟩,
       ⟨1, 0, [(((-c₁ * s)) / ((s - (2 : K)) * c₂))]⟩,
       ⟨⟨1, 0, [(-(4 : K))]⟩, ⟨1, 0, [((((4 : K) * c₁)) / ((s - (2 : K))))]⟩, ⟨1, 0, [(((s + (1 : K))) / (c₂))]⟩, ⟨1, 0, [(((-c₁ * s - c₁)) / ((s - (2 : K)) * c₂))]⟩⟩,
       ⟨⟨1, 0, [(-(1 : K))]⟩, ⟨1, -1, [(((-c₂ * s)) / ((6 : K) * (s - (2 : K))))]⟩, ⟨1, 1, [(((-(6 : K) * c₁)) / (c₂ * c₂))]⟩, ⟨1, 0, [(((-c₁ * s)) / ((s - (2 : K)) * c₂))]⟩⟩,
       ⟨⟨2, 1, [((2 : K) * s - (4 : K)), ((((12 : K) * (v₁ : K) * c₁ * c₂ * s - (24 : K) * (v₁ : K) * c₁ * c₂ + (36 : K) * (v₃ : K) * c₁ * c₂ + (12 : K) * c₁ * c₂ * s - (24 : K) * c₁ * c₂ - (24 : K) * c₁)) / (c₂ * s))]⟩, ⟨2, 2, [((((9 : K) * c₁ * s - (18 : K) * c₁)) / (s)), ((((54 : K) * (v₁ : K) * c₁ * c₁ * c₂ * s - (108 : K) * (v₁ : K) * c₁ * c₁ * c₂ + (162 : K) * (v₃ : K) * c₁ * c₁ * c₂ + (54 : K) * c₁ * c₁ * c₂ * s - (108 : K) * c₁ * c₁ * c₂ - (108 : K) * c₁ * c₁)) / (c₂ * s * s))]⟩, ⟨2, 1, [(((-(2 : K) * s + (4 : K))) / (c₂)), (((-(12 : K) * (v₁ : K) * c₁ * c₂ * s + (24 : K) * (v₁ : K) * c₁ * c₂ + (12 : K) * (v₃ : K) * c₁ * c₂ * s - (60 : K) * (v₃ : K) * c₁ * c₂ + (24 : K) * c₁)) / (s * c₂ * c₂))]⟩, ⟨2, 2, [(((-(9 : K) * c₁ * s + (18 : K) * c₁)) / (c₂ * s)), (((-(54 : K) * (v₁ : K) * c₁ * c₁ * c₂ * s + (108 : K) * (v₁ : K) * c₁ * c₁ * c₂ + (54 : K) * (v₃ : K) * c₁ * c₁ * c₂ * s - (270 : K) * (v₃ : K) * c₁ * c₁ * c₂ - (54 : K) * c₁ * c₁ * c₂ * s + (108 : K) * c₁ * c₁ * c₂ + (108 : K) * c₁ * c₁)) / (c₂ * c₂ * s * s))]⟩⟩⟩ := by
  dsimp (config := { zeta := true, beta := true, iota := true, proj := true }) only [B1StepStgCond]
  try generalize h__d1 : (((2 : K) * (v₁ : K)) - (v₃ : K) + (2 : K)) = d__1 at *
  try generalize h__d2 : (((4 : K) * s) - (179 : K)) = d__2 at *
  try generalize h__d3 : (((4 : K) * s) - (243 : K)) = d__3 at *
  try generalize h__d4 : (((4 : K) * s) - (255 : K)) = d__4 at *
  try generalize h__d5 : (s + (1 : K)) = d__5 at *
  try generalize h__d6 : (s - (2 : K)) = d__6 at *
  try generalize h__d7 : (s - (3 : K)) = d__7 at *
  refine ⟨⟨by omega, by omega, by omega, by omega, by omega, by omega,
      by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
      by omega, by omega, by omega, by omega⟩,
     ⟨by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero ((by norm_num : (-1 : K) ≠ 0)) hs_nz4) (hc2))⟩, by b1_jp,
      (by b1_om), by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (2 : K) ≠ 0)) hc1) hs) (mul_ne_zero (hc2) hc2))⟩, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-12 : K) ≠ 0)) hs_nz4) hc1) hc1) (hc2))⟩, by b1_jp,
      (by b1_om), by b1_jp⟩,
     ⟨⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-72 : K) ≠ 0)) hs_nz4) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-72 : K) ≠ 0)) hs_nz4) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-72 : K) ≠ 0)) hs_nz4) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-8 : K) ≠ 0)) hc1) hs_nz4) (hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-8 : K) ≠ 0)) hc1) hs_nz4) (hc2)), by b1_om, by b1_om, by b1_eq⟩,
      by b1_jp,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (9 : K) ≠ 0)) hc1) hc1) (mul_ne_zero (hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩⟩,
     ⟨by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev⟩,
     ⟨by b1_jp, ⟨by b1_om, by b1_om, by b1_om, by b1_zto, by b1_nz_goal mul_ne_zero ((by norm_num : (-1 : K) ≠ 0)) hs_nz6⟩, by b1_jp, by b1_jp,
      by b1_jp, ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (by norm_num : (1 : K) ≠ 0)⟩, by b1_jp,
      by b1_jp, by b1_jp, (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-18 : K) ≠ 0)) hs) hs_nz4) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2) hc2))⟩, by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-18 : K) ≠ 0)) hs) hs_nz4) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2) hc2))⟩, by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_zto, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (36 : K) ≠ 0)) hs_nz5) hs) hs_nz4) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2) hc2))⟩, by b1_jp,
      (by b1_om), by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_zto, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-18 : K) ≠ 0)) hs_nz5) hs_nz4) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2))⟩, by b1_jp⟩,
     ⟨⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (18 : K) ≠ 0)) hs) hs_nz4) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (18 : K) ≠ 0)) hs) hs_nz4) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (18 : K) ≠ 0)) hs) hs_nz4) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (by norm_num : (-1 : K) ≠ 0), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal mul_ne_zero ((by norm_num : (2 : K) ≠ 0)) hs_nz5, by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-1 : K) ≠ 0)) hs_nz5) hc2) (mul_ne_zero (hc1) hs)), by b1_om, by b1_om, by b1_eq⟩,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp⟩⟩

set_option linter.unusedVariables false in
set_option maxHeartbeats 6000000 in
private theorem c1a_B0_R1_cond {K : Type u} [Field K] [CharZero K]
    (v₁ v₂ v₃ : ℤ) {c₁ c₂ s : K}
    (hc1 : c₁ ≠ 0) (hc2 : c₂ ≠ 0) (hs : s ≠ 0)
    (hv2 : v₂ = -1)
    (hd : v₃ ≤ v₁)
    (hha : 2 * v₁ - v₃ + 2 ≠ 0)
    (hv_nz1 : (((2 : K) * (v₁ : K)) - (v₃ : K) + (2 : K)) ≠ 0)
    (hs_nz1 : (((4 : K) * s) - (179 : K)) ≠ 0)
    (hs_nz2 : (((4 : K) * s) - (243 : K)) ≠ 0)
    (hs_nz3 : (((4 : K) * s) - (255 : K)) ≠ 0)
    (hs_nz4 : (s + (1 : K)) ≠ 0)
    (hs_nz5 : (s - (2 : K)) ≠ 0)
    (hs_nz6 : (s - (3 : K)) ≠ 0) :
    B1StepStgCond ⟨.XE (.TL), .XR, .XE (.TL), .XL, .XL, .XE (.TR), .XL, .XL, .XR, .XL, .XL, .XE (.TR), .XE (.TE 1), .XE (.TR), .XL, .XE (.TR)⟩ (v₁) (-1) (v₃) (c₁) c₂
      ⟨(-v₃), 0, (-v₂), (-v₂ + v₃ - 1)⟩ ⟨(-v₃), 0, (-v₂), (-v₂ + v₃ - 1)⟩ ⟨(-v₁ - 1), (-v₁ + v₃ - 1), (-v₁ + v₃), (-v₁ + 2 * v₃ - 1)⟩
      ⟨⟨2, 0, [(-(3 : K))]⟩, ⟨2, 1, [(((-(3 : K) * c₁)) / ((2 : K)))]⟩, ⟨4, 0, [(((2 : K)) / (c₂))]⟩, ⟨4, 1, [((c₁) / (c₂))]⟩⟩
      ⟨⟨2, 0, [(-(4 : K))]⟩, ⟨2, 1, [(((-(4 : K) * c₁)) / ((3 : K)))]⟩, ⟨4, 0, [(((3 : K)) / (c₂))]⟩, ⟨4, 1, [((c₁) / (c₂))]⟩⟩
      ⟨⟨2, 1, [((2 : K) * s - (4 : K)), ((((12 : K) * (v₁ : K) * c₁ * c₂ * s - (24 : K) * (v₁ : K) * c₁ * c₂ + (36 : K) * (v₃ : K) * c₁ * c₂ + (12 : K) * c₁ * c₂ * s - (24 : K) * c₁ * c₂ - (24 : K) * c₁)) / (c₂ * s))]⟩, ⟨2, 2, [((((9 : K) * c₁ * s - (18 : K) * c₁)) / (s)), ((((54 : K) * (v₁ : K) * c₁ * c₁ * c₂ * s - (108 : K) * (v₁ : K) * c₁ * c₁ * c₂ + (162 : K) * (v₃ : K) * c₁ * c₁ * c₂ + (54 : K) * c₁ * c₁ * c₂ * s - (108 : K) * c₁ * c₁ * c₂ - (108 : K) * c₁ * c₁)) / (c₂ * s * s))]⟩, ⟨2, 1, [(((-(2 : K) * s + (4 : K))) / (c₂)), (((-(12 : K) * (v₁ : K) * c₁ * c₂ * s + (24 : K) * (v₁ : K) * c₁ * c₂ + (12 : K) * (v₃ : K) * c₁ * c₂ * s - (60 : K) * (v₃ : K) * c₁ * c₂ + (24 : K) * c₁)) / (s * c₂ * c₂))]⟩, ⟨2, 2, [(((-(9 : K) * c₁ * s + (18 : K) * c₁)) / (c₂ * s)), (((-(54 : K) * (v₁ : K) * c₁ * c₁ * c₂ * s + (108 : K) * (v₁ : K) * c₁ * c₁ * c₂ + (54 : K) * (v₃ : K) * c₁ * c₁ * c₂ * s - (270 : K) * (v₃ : K) * c₁ * c₁ * c₂ - (54 : K) * c₁ * c₁ * c₂ * s + (108 : K) * c₁ * c₁ * c₂ + (108 : K) * c₁ * c₁)) / (c₂ * c₂ * s * s))]⟩⟩
      ⟨(v₁ + v₂ - 2 * v₃ + 2), (2 * v₁ + v₂ - 2 * v₃ + 3), 1, (v₁ + 1)⟩ ⟨(-v₁ - v₂ - 2), (v₁ - v₃ + 1), (-v₁ - v₂ + v₃ - 1), (v₁ + 1)⟩ ⟨(-2 * v₁ - v₂ + v₃ - 3), (-2 * v₁ - v₂ + 2 * v₃ - 3), (-2 * v₁ - v₂ + 2 * v₃ - 2), (-2 * v₁ - v₂ + 3 * v₃ - 3)⟩
      ⟨⟨2, 1, [(((-(3 : K) * c₁)) / (c₂))]⟩,
       ⟨2, 1, [(((-(4 : K) * c₁)) / (c₂))]⟩,
       ⟨2, 3, [(((-(18 : K) * c₁ * s * s + (72 : K) * c₁ * s - (72 : K) * c₁)) / (c₂ * s)), (((-(216 : K) * (v₁ : K) * c₁ * c₁ * c₂ * s * s + (864 : K) * (v₁ : K) * c₁ * c₁ * c₂ * s - (864 : K) * (v₁ : K) * c₁ * c₁ * c₂ + (108 : K) * (v₃ : K) * c₁ * c₁ * c₂ * s * s - (1080 : K) * (v₃ : K) * c₁ * c₁ * c₂ * s + (1728 : K) * (v₃ : K) * c₁ * c₁ * c₂ - (216 : K) * c₁ * c₁ * c₂ * s * s + (864 : K) * c₁ * c₁ * c₂ * s - (864 : K) * c₁ * c₁ * c₂ + (432 : K) * c₁ * c₁ * s - (864 : K) * c₁ * c₁)) / (c₂ * c₂ * s * s))]⟩,
       ⟨2, 0, [(12 : K)]⟩,
       ⟨2, 1, [((((4 : K) * s - (8 : K))) / (c₂)), ((((24 : K) * (v₁ : K) * c₁ * c₂ * s - (48 : K) * (v₁ : K) * c₁ * c₂ + (72 : K) * (v₃ : K) * c₁ * c₂ - (57 : K) * c₁ * c₂ * s + (114 : K) * c₁ * c₂ - (48 : K) * c₁)) / (s * c₂ * c₂))]⟩,
       ⟨2, 2, [((((81 : K) * c₁ * s - (162 : K) * c₁)) / (s * c₂ * c₂)), ((((486 : K) * (v₁ : K) * c₁ * c₁ * c₂ * s - (972 : K) * (v₁ : K) * c₁ * c₁ * c₂ - (486 : K) * (v₃ : K) * c₁ * c₁ * c₂ * s + (2430 : K) * (v₃ : K) * c₁ * c₁ * c₂ + (486 : K) * c₁ * c₁ * c₂ * s - (972 : K) * c₁ * c₁ * c₂ - (972 : K) * c₁ * c₁)) / (s * s * c₂ * c₂ * c₂))]⟩,
       ⟨2, 2, [(((-(2 : K) * c₁ * s + (4 : K) * c₁)) / (c₂ * c₂)), (((-(24 : K) * (v₁ : K) * c₁ * c₁ * c₂ * s + (48 : K) * (v₁ : K) * c₁ * c₁ * c₂ + (24 : K) * (v₃ : K) * c₁ * c₁ * c₂ * s - (120 : K) * (v₃ : K) * c₁ * c₁ * c₂ + (81 : K) * c₁ * c₁ * c₂ * s - (162 : K) * c₁ * c₁ * c₂ + (48 : K) * c₁ * c₁)) / ((2 : K) * s * c₂ * c₂ * c₂))]⟩,
       ⟨2, 3, [(((-(9 : K) * c₁ * c₁ * s + (18 : K) * c₁ * c₁)) / (s * c₂ * c₂)), (((-(54 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₂ * s + (108 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₂ + (54 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₂ * s - (270 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₂ - (54 : K) * c₁ * c₁ * c₁ * c₂ * s + (108 : K) * c₁ * c₁ * c₁ * c₂ + (108 : K) * c₁ * c₁ * c₁)) / (s * s * c₂ * c₂ * c₂))]⟩,
       ⟨2, 2, [((((24 : K) * c₁ * s - (48 : K) * c₁)) / (c₂)), ((((144 : K) * (v₁ : K) * c₁ * c₁ * c₂ * s - (288 : K) * (v₁ : K) * c₁ * c₁ * c₂ + (432 : K) * (v₃ : K) * c₁ * c₁ * c₂ + (144 : K) * c₁ * c₁ * c₂ * s - (288 : K) * c₁ * c₁ * c₂ - (288 : K) * c₁ * c₁)) / (s * c₂ * c₂))]⟩,
       ⟨2, 5, [(((-(18 : K) * c₁ * c₁ * c₁ * s * s + (72 : K) * c₁ * c₁ * c₁ * s - (72 : K) * c₁ * c₁ * c₁)) / (s * c₂ * c₂ * c₂)), (((-(216 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₂ * s * s + (864 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₂ * s - (864 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₂ + (108 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₂ * s * s - (1080 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₂ * s + (1728 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₂ - (216 : K) * c₁ * c₁ * c₁ * c₁ * c₂ * s * s + (864 : K) * c₁ * c₁ * c₁ * c₁ * c₂ * s - (864 : K) * c₁ * c₁ * c₁ * c₁ * c₂ + (432 : K) * c₁ * c₁ * c₁ * c₁ * s - (864 : K) * c₁ * c₁ * c₁ * c₁)) / (s * s * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨2, 4, [(((-(54 : K) * c₁ * c₁ * c₁ * s + (108 : K) * c₁ * c₁ * c₁)) / (s * c₂ * c₂)), (((-(324 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₂ * s + (648 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₂ + (324 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₂ * s - (1620 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₂ - (324 : K) * c₁ * c₁ * c₁ * c₁ * c₂ * s + (648 : K) * c₁ * c₁ * c₁ * c₁ * c₂ + (648 : K) * c₁ * c₁ * c₁ * c₁)) / (s * s * c₂ * c₂ * c₂))]⟩,
       ⟨2, 3, [((((108 : K) * c₁ * c₁ * s - (216 : K) * c₁ * c₁)) / (c₂ * s)), ((((648 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₂ * s - (1296 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₂ + (1944 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₂ + (648 : K) * c₁ * c₁ * c₁ * c₂ * s - (1296 : K) * c₁ * c₁ * c₁ * c₂ - (1296 : K) * c₁ * c₁ * c₁)) / (c₂ * c₂ * s * s))]⟩,
       ⟨2, 3, [((((8 : K) * c₁ * c₁ * s - (16 : K) * c₁ * c₁)) / ((3 : K) * c₂)), ((((16 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₂ * s - (32 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₂ + (48 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₂ + (70 : K) * c₁ * c₁ * c₁ * c₂ * s - (140 : K) * c₁ * c₁ * c₁ * c₂ - (32 : K) * c₁ * c₁ * c₁)) / (s * c₂ * c₂))]⟩,
       ⟨2, 5, [(((-(216 : K) * c₁ * c₁ * c₁ * s * s + (864 : K) * c₁ * c₁ * c₁ * s - (864 : K) * c₁ * c₁ * c₁)) / (s * c₂ * c₂ * c₂)), (((-(2592 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₂ * s * s + (10368 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₂ * s - (10368 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₂ + (1296 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₂ * s * s - (12960 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₂ * s + (20736 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₂ - (2592 : K) * c₁ * c₁ * c₁ * c₁ * c₂ * s * s + (10368 : K) * c₁ * c₁ * c₁ * c₁ * c₂ * s - (10368 : K) * c₁ * c₁ * c₁ * c₁ * c₂ + (5184 : K) * c₁ * c₁ * c₁ * c₁ * s - (10368 : K) * c₁ * c₁ * c₁ * c₁)) / (s * s * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨2, 1, [((6 : K) * c₁)]⟩,
       ⟨2, 2, [((((2 : K) * c₁ * s - (4 : K) * c₁)) / (c₂)), ((((12 : K) * (v₁ : K) * c₁ * c₁ * c₂ * s - (24 : K) * (v₁ : K) * c₁ * c₁ * c₂ + (36 : K) * (v₃ : K) * c₁ * c₁ * c₂ + (12 : K) * c₁ * c₁ * c₂ * s - (24 : K) * c₁ * c₁ * c₂ - (24 : K) * c₁ * c₁)) / (s * c₂ * c₂))]⟩,
       ⟨2, -2, [(((c₂ * c₂ * s)) / ((81 : K) * (s - (2 : K)) * c₁)), (((-(8 : K) * (v₁ : K) * c₂ * c₂ * s + (16 : K) * (v₁ : K) * c₂ * c₂ + (8 : K) * (v₃ : K) * c₂ * c₂ * s - (40 : K) * (v₃ : K) * c₂ * c₂ + (19 : K) * c₂ * c₂ * s - (38 : K) * c₂ * c₂ + (16 : K) * c₂)) / ((108 : K) * (s - (2 : K)) * (s - (2 : K))))]⟩,
       ⟨2, 1, [((((9 : K) * c₁)) / ((2 : K) * s))]⟩,
       ⟨2, 0, [(1 : K), (((-(81 : K) * c₁)) / ((4 : K) * s))]⟩,
       ⟨2, 0, [(1 : K), ((((81 : K) * c₁)) / ((4 : K) * s))]⟩,
       ⟨2, 0, [(1 : K), (((-(105 : K) * c₁)) / ((4 : K) * s))]⟩,
       ⟨2, 0, [c₁, (((-(81 : K) * (v₁ : K) * c₁ * c₁)) / ((4 : K) * s))]⟩,
       ⟨2, 0, [c₂, ((((81 : K) * c₁ * c₂)) / ((4 : K) * s))]⟩,
       ⟨1, 0, [(1 : K)]⟩,
       ⟨2, 0, [c₁, ((((81 : K) * (v₁ : K) * c₁ * c₁)) / ((4 : K) * s))]⟩,
       ⟨2, 0, [c₂, (((-(81 : K) * c₁ * c₂)) / ((4 : K) * s))]⟩,
       ⟨1, 0, [(1 : K)]⟩,
       ⟨1, 0, [c₁]⟩,
       ⟨2, 0, [c₂, ((((105 : K) * c₁ * c₂)) / ((4 : K) * s))]⟩,
       ⟨2, 0, [(1 : K), (((-(105 : K) * (v₃ : K) * c₁)) / ((4 : K) * s))]⟩,
       ⟨2, 1, [((((4 : K) * c₁ * s - (8 : K) * c₁)) / (c₂)), (((-(57 : K) * (v₁ : K) * c₁ * c₁ * c₂ * s + (114 : K) * (v₁ : K) * c₁ * c₁ * c₂ + (72 : K) * (v₃ : K) * c₁ * c₁ * c₂ - (57 : K) * c₁ * c₁ * c₂ * s + (114 : K) * c₁ * c₁ * c₂ - (48 : K) * c₁ * c₁)) / (s * c₂ * c₂))]⟩,
       ⟨2, 1, [((4 : K) * s - (8 : K)), ((((24 : K) * (v₁ : K) * c₁ * c₂ * s - (48 : K) * (v₁ : K) * c₁ * c₂ + (72 : K) * (v₃ : K) * c₁ * c₂ + (24 : K) * c₁ * c₂ * s - (48 : K) * c₁ * c₂ - (48 : K) * c₁)) / (c₂ * s))]⟩,
       ⟨2, 3, [(((-(8 : K) * c₁ * s * s + (32 : K) * c₁ * s - (32 : K) * c₁)) / (c₂)), (((-(96 : K) * (v₁ : K) * c₁ * c₁ * c₂ * s * s + (384 : K) * (v₁ : K) * c₁ * c₁ * c₂ * s - (384 : K) * (v₁ : K) * c₁ * c₁ * c₂ - (288 : K) * (v₃ : K) * c₁ * c₁ * c₂ * s + (576 : K) * (v₃ : K) * c₁ * c₁ * c₂ - (96 : K) * c₁ * c₁ * c₂ * s * s + (384 : K) * c₁ * c₁ * c₂ * s - (384 : K) * c₁ * c₁ * c₂ + (192 : K) * c₁ * c₁ * s - (384 : K) * c₁ * c₁)) / (s * c₂ * c₂))]⟩,
       ⟨2, 2, [((((81 : K) * c₁ * c₁ * s - (162 : K) * c₁ * c₁)) / (s * c₂ * c₂)), ((((8505 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₂ * s - (17010 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₂ - (1944 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₂ * s + (9720 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₂ + (1944 : K) * c₁ * c₁ * c₁ * c₂ * s - (3888 : K) * c₁ * c₁ * c₁ * c₂ - (3888 : K) * c₁ * c₁ * c₁)) / ((4 : K) * s * s * c₂ * c₂ * c₂))]⟩,
       ⟨2, 2, [((((81 : K) * c₁ * s - (162 : K) * c₁)) / (c₂ * s)), ((((1944 : K) * (v₁ : K) * c₁ * c₁ * c₂ * s - (3888 : K) * (v₁ : K) * c₁ * c₁ * c₂ - (1944 : K) * (v₃ : K) * c₁ * c₁ * c₂ * s + (9720 : K) * (v₃ : K) * c₁ * c₁ * c₂ - (4617 : K) * c₁ * c₁ * c₂ * s + (9234 : K) * c₁ * c₁ * c₂ - (3888 : K) * c₁ * c₁)) / ((4 : K) * c₂ * c₂ * s * s))]⟩,
       ⟨2, 3, [(((-(9 : K) * c₁ * c₁ * s + (18 : K) * c₁ * c₁)) / (s * c₂ * c₂)), (((-(216 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₂ * s + (432 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₂ + (1161 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₂ * s - (2970 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₂ - (216 : K) * c₁ * c₁ * c₁ * c₂ * s + (432 : K) * c₁ * c₁ * c₁ * c₂ + (432 : K) * c₁ * c₁ * c₁)) / ((4 : K) * s * s * c₂ * c₂ * c₂))]⟩,
       ⟨2, 5, [((((18 : K) * c₁ * c₁ * c₁ * s * s - (72 : K) * c₁ * c₁ * c₁ * s + (72 : K) * c₁ * c₁ * c₁)) / (s * c₂ * c₂ * c₂)), ((((216 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₂ * s * s - (864 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₂ * s + (864 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₂ - (216 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₂ * s * s + (1512 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₂ * s - (2160 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₂ + (216 : K) * c₁ * c₁ * c₁ * c₁ * c₂ * s * s - (864 : K) * c₁ * c₁ * c₁ * c₁ * c₂ * s + (864 : K) * c₁ * c₁ * c₁ * c₁ * c₂ - (432 : K) * c₁ * c₁ * c₁ * c₁ * s + (864 : K) * c₁ * c₁ * c₁ * c₁)) / (s * s * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 3, [(((-(9 : K) * c₁ * c₁ * s + (18 : K) * c₁ * c₁)) / (s * c₂ * c₂))]⟩,
       ⟨2, 7, [(((-(1458 : K) * c₁ * c₁ * c₁ * c₁ * s * s * s + (8748 : K) * c₁ * c₁ * c₁ * c₁ * s * s - (17496 : K) * c₁ * c₁ * c₁ * c₁ * s + (11664 : K) * c₁ * c₁ * c₁ * c₁)) / (s * s * c₂ * c₂ * c₂ * c₂)), (((-(52488 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ * s * s * s + (314928 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ * s * s - (629856 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ * s + (419904 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ + (52488 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ * s * s * s - (472392 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ * s * s + (1259712 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ * s - (1049760 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ + (6561 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ * s * s * s - (39366 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ * s * s + (78732 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ * s - (52488 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ + (104976 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (419904 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s + (419904 : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / ((2 : K) * s * s * s * c₂ * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 6, [((((72 : K) * c₁ * c₁ * c₁ * c₁ * s * s * s - (432 : K) * c₁ * c₁ * c₁ * c₁ * s * s + (864 : K) * c₁ * c₁ * c₁ * c₁ * s - (576 : K) * c₁ * c₁ * c₁ * c₁)) / (s * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 9, [(((-(236196 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s + (1889568 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s - (5668704 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s + (7558272 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s - (3779136 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (118098 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s - (944784 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s + (2834352 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (3779136 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s + (1889568 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (236196 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s + (1889568 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s - (5668704 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s + (7558272 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s - (3779136 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / (s * s * s * c₂ * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 8, [((((144 : K) * c₁ * c₁ * c₁ * c₁ * s * s * s * s - (1152 : K) * c₁ * c₁ * c₁ * c₁ * s * s * s + (3456 : K) * c₁ * c₁ * c₁ * c₁ * s * s - (4608 : K) * c₁ * c₁ * c₁ * c₁ * s + (2304 : K) * c₁ * c₁ * c₁ * c₁)) / (s * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 7, [(((-(1458 : K) * c₁ * c₁ * c₁ * c₁ * s * s * s + (8748 : K) * c₁ * c₁ * c₁ * c₁ * s * s - (17496 : K) * c₁ * c₁ * c₁ * c₁ * s + (11664 : K) * c₁ * c₁ * c₁ * c₁)) / (s * s * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 6, [((((72 : K) * c₁ * c₁ * c₁ * s * s * s - (432 : K) * c₁ * c₁ * c₁ * s * s + (864 : K) * c₁ * c₁ * c₁ * s - (576 : K) * c₁ * c₁ * c₁)) / (s * c₂ * c₂ * c₂))]⟩,
       ⟨1, 3, [((((13122 : K) * (v₁ : K) * c₁ * c₁ * s - (26244 : K) * (v₁ : K) * c₁ * c₁ - (6561 : K) * (v₃ : K) * c₁ * c₁ * s + (13122 : K) * (v₃ : K) * c₁ * c₁ + (13122 : K) * c₁ * c₁ * s - (26244 : K) * c₁ * c₁)) / ((4 : K) * c₂ * s * s))]⟩,
       ⟨1, 2, [(-(2 : K) * s + (4 : K))]⟩,
       ⟨1, 0, [(((-c₂)) / (c₁))]⟩,
       ⟨1, -3, [((((4 : K) * c₂ * s * s)) / ((6561 : K) * (((2 : K) * (v₁ : K)) - (v₃ : K) + (2 : K)) * c₁ * c₁ * (s - (2 : K))))]⟩,
       ⟨1, -2, [(((-(1 : K))) / ((2 : K) * (s - (2 : K))))]⟩,
       ⟨1, 0, [(((-c₁)) / (c₂))]⟩,
       ⟨⟨1, -3, [((((16 : K) * c₂ * s * s)) / ((2187 : K) * (((2 : K) * (v₁ : K)) - (v₃ : K) + (2 : K)) * c₁ * c₁ * (s - (2 : K))))]⟩, ⟨1, -1, [(((-(3 : K) * c₁)) / ((s - (2 : K))))]⟩, ⟨1, -2, [((((16 : K) * s * s)) / ((6561 : K) * c₁ * c₁ * (((2 : K) * (v₁ : K)) - (v₃ : K) + (2 : K))))]⟩, ⟨1, 0, [(((-c₁)) / (c₂))]⟩⟩,
       ⟨⟨1, 3, [((((13122 : K) * (v₁ : K) * c₁ * c₁ * s - (26244 : K) * (v₁ : K) * c₁ * c₁ - (6561 : K) * (v₃ : K) * c₁ * c₁ * s + (13122 : K) * (v₃ : K) * c₁ * c₁ + (13122 : K) * c₁ * c₁ * s - (26244 : K) * c₁ * c₁)) / ((4 : K) * c₂ * s * s))]⟩, ⟨1, 1, [(((-(162 : K) * (v₁ : K) * c₁ * c₁ + (81 : K) * (v₃ : K) * c₁ * c₁ - (162 : K) * c₁ * c₁)) / ((4 : K) * s))]⟩, ⟨1, 2, [((((81 : K) * c₁ * s - (162 : K) * c₁)) / (s * c₂ * c₂))]⟩, ⟨1, 0, [(((-c₁)) / (c₂))]⟩⟩,
       ⟨⟨1, 2, [(-(2 : K) * s + (4 : K))]⟩, ⟨1, 3, [(((-(9 : K) * c₁ * s + (18 : K) * c₁)) / (s))]⟩, ⟨1, 2, [((((2 : K) * s - (4 : K))) / (c₂))]⟩, ⟨1, 3, [((((9 : K) * c₁ * s - (18 : K) * c₁)) / (c₂ * s))]⟩⟩⟩ := by
  dsimp (config := { zeta := true, beta := true, iota := true, proj := true }) only [B1StepStgCond]
  try generalize h__d1 : (((2 : K) * (v₁ : K)) - (v₃ : K) + (2 : K)) = d__1 at *
  try generalize h__d2 : (((4 : K) * s) - (179 : K)) = d__2 at *
  try generalize h__d3 : (((4 : K) * s) - (243 : K)) = d__3 at *
  try generalize h__d4 : (((4 : K) * s) - (255 : K)) = d__4 at *
  try generalize h__d5 : (s + (1 : K)) = d__5 at *
  try generalize h__d6 : (s - (2 : K)) = d__6 at *
  try generalize h__d7 : (s - (3 : K)) = d__7 at *
  refine ⟨⟨by omega, by omega, by omega, by omega, by omega, by omega,
      by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
      by omega, by omega, by omega, by omega⟩,
     ⟨by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero ((by norm_num : (4 : K) ≠ 0)) hs_nz5) (hc2))⟩, by b1_jp,
      (by b1_om), by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-2 : K) ≠ 0)) hs_nz5) hc1) (mul_ne_zero (hc2) hc2))⟩, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (8 : K) ≠ 0)) hs_nz5) hc1) hc1) (mul_ne_zero ((by norm_num : (3 : K) ≠ 0)) hc2))⟩, by b1_jp,
      (by b1_om), by b1_jp⟩,
     ⟨⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-216 : K) ≠ 0)) hs_nz5) hs_nz5) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (hs) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-216 : K) ≠ 0)) hs_nz5) hs_nz5) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (hs) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-216 : K) ≠ 0)) hs_nz5) hs_nz5) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (hs) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (24 : K) ≠ 0)) hs_nz5) hc1) (hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (24 : K) ≠ 0)) hs_nz5) hc1) (hc2)), by b1_om, by b1_om, by b1_eq⟩,
      by b1_jp,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-9 : K) ≠ 0)) hs_nz5) hc1) hc1) (mul_ne_zero (mul_ne_zero (hs) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩⟩,
     ⟨by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev⟩,
     ⟨by b1_jp, (by b1_om), by b1_jp, by b1_jp,
      by b1_jp, (by b1_om), by b1_jp,
      by b1_jp, by b1_jp, (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (72 : K) ≠ 0)) hs_nz5) hs_nz5) hs_nz5) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hs) hc2) hc2) hc2) hc2))⟩, by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_zto, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-118098 : K) ≠ 0)) hv_nz1) hc1) hc1) hc1) hc1) hc1) hc1) hs_nz5) hs_nz5) hs_nz5) hs_nz5) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hs) hs) hs) hc2) hc2) hc2) hc2) hc2))⟩, by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (144 : K) ≠ 0)) hs_nz5) hs_nz5) hs_nz5) hs_nz5) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hs) hc2) hc2) hc2) hc2))⟩, by b1_jp,
      (by b1_om), by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (72 : K) ≠ 0)) hs_nz5) hs_nz5) hs_nz5) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (hs) hc2) hc2) hc2))⟩, by b1_jp⟩,
     ⟨⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-72 : K) ≠ 0)) hs_nz5) hs_nz5) hs_nz5) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hs) hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-72 : K) ≠ 0)) hs_nz5) hs_nz5) hs_nz5) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hs) hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-72 : K) ≠ 0)) hs_nz5) hs_nz5) hs_nz5) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hs) hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (6561 : K) ≠ 0)) hv_nz1) hc1) hc1) hs_nz5) (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (4 : K) ≠ 0)) hc2) hs) hs)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal mul_ne_zero ((by norm_num : (-2 : K) ≠ 0)) hs_nz5, by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero ((by norm_num : (-1 : K) ≠ 0)) hc2) (hc1)), by b1_om, by b1_om, by b1_eq⟩,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp⟩⟩

set_option linter.unusedVariables false in
set_option maxHeartbeats 6000000 in
private theorem c1a_B0_R2_cond {K : Type u} [Field K] [CharZero K]
    (v₁ v₂ v₃ : ℤ) {c₁ c₂ s : K}
    (hc1 : c₁ ≠ 0) (hc2 : c₂ ≠ 0) (hs : s ≠ 0)
    (hv2 : v₂ = -1)
    (hd : v₃ ≤ v₁)
    (hha : 2 * v₁ - v₃ + 2 ≠ 0)
    (hv_nz1 : (((2 : K) * (v₁ : K)) - (v₃ : K) + (2 : K)) ≠ 0)
    (hs_nz1 : (((4 : K) * s) - (179 : K)) ≠ 0)
    (hs_nz2 : (((4 : K) * s) - (243 : K)) ≠ 0)
    (hs_nz3 : (((4 : K) * s) - (255 : K)) ≠ 0)
    (hs_nz4 : (s + (1 : K)) ≠ 0)
    (hs_nz5 : (s - (2 : K)) ≠ 0)
    (hs_nz6 : (s - (3 : K)) ≠ 0) :
    B1StepStgCond ⟨.XE (.TL), .XR, .XE (.TL), .XL, .XL, .XE (.TR), .XL, .XR, .XE (.TL), .XR, .XE (.TL), .XE (.TR), .XL, .XR, .XE (.TL), .XR⟩ (v₁) (-1) (v₃) (c₁) c₂
      ⟨(-v₃), 0, (-v₂), (-v₂ + v₃ - 1)⟩ ⟨(-v₁ - v₂ - 2), (v₁ - v₃ + 1), (-v₁ - v₂ + v₃ - 1), (v₁ + 1)⟩ ⟨(-v₂ - v₃ - 1), (v₁ - v₂ - v₃), (-2 * v₂ - 1), (v₁ - 2 * v₂ - 1)⟩
      ⟨⟨2, 0, [(-(2 : K))]⟩, ⟨2, 1, [(-(2 : K) * c₁)]⟩, ⟨4, 0, [(((1 : K)) / (c₂))]⟩, ⟨4, 1, [((c₁) / (c₂))]⟩⟩
      ⟨⟨1, 3, [((((13122 : K) * (v₁ : K) * c₁ * c₁ * s - (26244 : K) * (v₁ : K) * c₁ * c₁ - (6561 : K) * (v₃ : K) * c₁ * c₁ * s + (13122 : K) * (v₃ : K) * c₁ * c₁ + (13122 : K) * c₁ * c₁ * s - (26244 : K) * c₁ * c₁)) / ((4 : K) * c₂ * s * s))]⟩, ⟨1, 1, [(((-(162 : K) * (v₁ : K) * c₁ * c₁ + (81 : K) * (v₃ : K) * c₁ * c₁ - (162 : K) * c₁ * c₁)) / ((4 : K) * s))]⟩, ⟨1, 2, [((((81 : K) * c₁ * s - (162 : K) * c₁)) / (s * c₂ * c₂))]⟩, ⟨1, 0, [(((-c₁)) / (c₂))]⟩⟩
      ⟨⟨1, 0, [(-(1 : K))]⟩, ⟨1, -1, [(((-c₂ * s)) / ((6 : K) * (s - (2 : K))))]⟩, ⟨1, 1, [(((-(6 : K) * c₁)) / (c₂ * c₂))]⟩, ⟨1, 0, [(((-c₁ * s)) / ((s - (2 : K)) * c₂))]⟩⟩
      ⟨(-v₃), (v₁ - v₃ + 1), (v₁ - v₂ - v₃ + 1), (2 * v₁ - v₂ - v₃ + 1)⟩ ⟨(-v₁ - v₂ - 2), (v₁ - v₃ + 1), (-3 * v₂ - 2), (2 * v₁ - 2 * v₂ - v₃)⟩ ⟨(-2 * v₁ - v₂ + v₃ - 3), 0, (-2 * v₁ - v₂ + 2 * v₃ - 2), v₃⟩
      ⟨⟨1, 1, [(((-(2 : K) * c₁)) / (c₂))]⟩,
       ⟨1, 3, [(((-(13122 : K) * (v₁ : K) * c₁ * c₁ * c₁ * s + (26244 : K) * (v₁ : K) * c₁ * c₁ * c₁ + (6561 : K) * (v₃ : K) * c₁ * c₁ * c₁ * s - (13122 : K) * (v₃ : K) * c₁ * c₁ * c₁ - (13122 : K) * c₁ * c₁ * c₁ * s + (26244 : K) * c₁ * c₁ * c₁)) / ((4 : K) * c₂ * c₂ * s * s))]⟩,
       ⟨1, 0, [(((c₁ * s)) / ((s - (2 : K)) * c₂))]⟩,
       ⟨1, 3, [(((-(13122 : K) * (v₁ : K) * c₁ * c₁ * s + (26244 : K) * (v₁ : K) * c₁ * c₁ + (6561 : K) * (v₃ : K) * c₁ * c₁ * s - (13122 : K) * (v₃ : K) * c₁ * c₁ - (13122 : K) * c₁ * c₁ * s + (26244 : K) * c₁ * c₁)) / ((2 : K) * c₂ * s * s))]⟩,
       ⟨1, 0, [(((-(1 : K))) / (c₂))]⟩,
       ⟨1, 2, [((((162 : K) * c₁ * c₁)) / (c₂ * c₂ * c₂))]⟩,
       ⟨1, 2, [(((-(6 : K) * c₁ * c₁)) / (c₂ * c₂ * c₂))]⟩,
       ⟨1, 0, [(((c₁ * c₁ * s)) / ((s - (2 : K)) * c₂ * c₂))]⟩,
       ⟨1, 4, [((((13122 : K) * (v₁ : K) * c₁ * c₁ * c₁ * s - (26244 : K) * (v₁ : K) * c₁ * c₁ * c₁ - (6561 : K) * (v₃ : K) * c₁ * c₁ * c₁ * s + (13122 : K) * (v₃ : K) * c₁ * c₁ * c₁ + (13122 : K) * c₁ * c₁ * c₁ * s - (26244 : K) * c₁ * c₁ * c₁)) / ((2 : K) * c₂ * c₂ * s * s))]⟩,
       ⟨1, 1, [(((-c₁ * c₁ * c₁ * s)) / ((s - (2 : K)) * c₂ * c₂ * c₂))]⟩,
       ⟨1, 4, [(((-(13122 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (6561 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (13122 : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / ((2 : K) * s * c₂ * c₂ * c₂))]⟩,
       ⟨1, 2, [(((-(4374 : K) * (v₁ : K) * c₁ * c₁ * c₁ + (2187 : K) * (v₃ : K) * c₁ * c₁ * c₁ - (4374 : K) * c₁ * c₁ * c₁)) / ((4 : K) * c₂ * s))]⟩,
       ⟨1, 2, [(((-(162 : K) * (v₁ : K) * c₁ * c₁ * c₁ + (81 : K) * (v₃ : K) * c₁ * c₁ * c₁ - (162 : K) * c₁ * c₁ * c₁)) / ((4 : K) * c₂ * s))]⟩,
       ⟨1, 4, [((((13122 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (6561 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (13122 : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / ((2 : K) * s * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 4, [(((-(13122 : K) * (v₁ : K) * c₁ * c₁ * c₁ * s + (26244 : K) * (v₁ : K) * c₁ * c₁ * c₁ + (6561 : K) * (v₃ : K) * c₁ * c₁ * c₁ * s - (13122 : K) * (v₃ : K) * c₁ * c₁ * c₁ - (13122 : K) * c₁ * c₁ * c₁ * s + (26244 : K) * c₁ * c₁ * c₁)) / ((2 : K) * c₂ * s * s))]⟩,
       ⟨1, 1, [(((-c₁)) / (c₂))]⟩,
       ⟨1, -2, [(((c₂ * c₂ * c₂)) / ((162 : K) * c₁ * c₁))]⟩,
       ⟨1, -2, [(((-c₂ * s)) / ((6 : K) * (s - (2 : K))))]⟩,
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
       ⟨1, 3, [(((-(13122 : K) * (v₁ : K) * c₁ * c₁ * s + (26244 : K) * (v₁ : K) * c₁ * c₁ + (6561 : K) * (v₃ : K) * c₁ * c₁ * s - (13122 : K) * (v₃ : K) * c₁ * c₁ - (13122 : K) * c₁ * c₁ * s + (26244 : K) * c₁ * c₁)) / ((2 : K) * c₂ * s * s))]⟩,
       ⟨1, 4, [(((-(13122 : K) * (v₁ : K) * c₁ * c₁ * c₁ * s + (26244 : K) * (v₁ : K) * c₁ * c₁ * c₁ + (6561 : K) * (v₃ : K) * c₁ * c₁ * c₁ * s - (13122 : K) * (v₃ : K) * c₁ * c₁ * c₁ - (13122 : K) * c₁ * c₁ * c₁ * s + (26244 : K) * c₁ * c₁ * c₁)) / ((2 : K) * c₂ * c₂ * s * s))]⟩,
       ⟨1, 2, [((((162 : K) * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂))]⟩,
       ⟨1, 0, [(1 : K)]⟩,
       ⟨1, 0, [(((c₁ * c₁ * s)) / ((s - (2 : K)) * c₂ * c₂))]⟩,
       ⟨1, 2, [(((-(6 : K) * c₁ * c₁ * c₁ * c₁ * s)) / ((s - (2 : K)) * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 2, [(((-(6 : K) * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂))]⟩,
       ⟨1, 2, [((((6 : K) * c₁ * c₁ * c₁ * c₁ * s)) / ((s - (2 : K)) * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 2, [((((6 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s)) / ((s - (2 : K)) * c₂ * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 6, [((((1062882 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (531441 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (1062882 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / (s * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 6, [(((-(39366 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (19683 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (39366 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / (s * c₂ * c₂ * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 1, [(((-c₁ * c₁ * c₁ * s)) / ((s - (2 : K)) * c₂ * c₂ * c₂))]⟩,
       ⟨1, 4, [(((-(13122 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (6561 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (13122 : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / ((2 : K) * s * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 4, [(((-(354294 : K) * (v₁ : K) * c₁ * c₁ * c₁ * s + (708588 : K) * (v₁ : K) * c₁ * c₁ * c₁ + (177147 : K) * (v₃ : K) * c₁ * c₁ * c₁ * s - (354294 : K) * (v₃ : K) * c₁ * c₁ * c₁ - (354294 : K) * c₁ * c₁ * c₁ * s + (708588 : K) * c₁ * c₁ * c₁)) / ((2 : K) * c₂ * c₂ * s * s))]⟩,
       ⟨1, 4, [((((13122 : K) * (v₁ : K) * c₁ * c₁ * s - (26244 : K) * (v₁ : K) * c₁ * c₁ - (6561 : K) * (v₃ : K) * c₁ * c₁ * s + (13122 : K) * (v₃ : K) * c₁ * c₁ + (13122 : K) * c₁ * c₁ * s - (26244 : K) * c₁ * c₁)) / ((2 : K) * c₂ * s * s))]⟩,
       ⟨1, 2, [((((4374 : K) * (v₁ : K) * c₂ * s - (8748 : K) * (v₁ : K) * c₂ - (2187 : K) * (v₃ : K) * c₂ * s + (4374 : K) * (v₃ : K) * c₂ + (4374 : K) * c₂ * s - (8748 : K) * c₂)) / ((4 : K) * s * s))]⟩,
       ⟨1, -4, [(((-(2 : K) * c₂ * c₂ * s * s)) / ((177147 : K) * (((2 : K) * (v₁ : K)) - (v₃ : K) + (2 : K)) * c₁ * c₁ * c₁ * (s - (2 : K))))]⟩,
       ⟨1, -4, [((((2 : K) * c₂ * s * s)) / ((6561 : K) * (((2 : K) * (v₁ : K)) - (v₃ : K) + (2 : K)) * c₁ * c₁ * (s - (2 : K))))]⟩,
       ⟨1, -2, [((((4 : K) * s * s)) / ((2187 : K) * (((2 : K) * (v₁ : K)) - (v₃ : K) + (2 : K)) * c₂ * (s - (2 : K))))]⟩,
       ⟨⟨1, -1, [((c₂) / ((27 : K) * c₁))]⟩, ⟨1, 0, [(-c₁)]⟩, ⟨1, -4, [((((2 : K) * c₂ * s * s)) / ((177147 : K) * (((2 : K) * (v₁ : K)) - (v₃ : K) + (2 : K)) * c₁ * c₁ * c₁ * (s - (2 : K))))]⟩, ⟨1, -3, [(((-(2 : K) * s * s)) / ((6561 : K) * (((2 : K) * (v₁ : K)) - (v₃ : K) + (2 : K)) * c₁ * (s - (2 : K))))]⟩⟩,
       ⟨⟨1, 4, [(((-(354294 : K) * (v₁ : K) * c₁ * c₁ * c₁ * s + (708588 : K) * (v₁ : K) * c₁ * c₁ * c₁ + (177147 : K) * (v₃ : K) * c₁ * c₁ * c₁ * s - (354294 : K) * (v₃ : K) * c₁ * c₁ * c₁ - (354294 : K) * c₁ * c₁ * c₁ * s + (708588 : K) * c₁ * c₁ * c₁)) / ((2 : K) * c₂ * c₂ * s * s))]⟩, ⟨1, 0, [(-c₁)]⟩, ⟨1, 2, [((((162 : K) * c₁ * c₁)) / (c₂ * c₂ * c₂))]⟩, ⟨1, -2, [((((4 : K) * s * s)) / ((2187 : K) * (((2 : K) * (v₁ : K)) - (v₃ : K) + (2 : K)) * c₂ * (s - (2 : K))))]⟩⟩,
       ⟨⟨1, 4, [((((13122 : K) * (v₁ : K) * c₁ * c₁ * s - (26244 : K) * (v₁ : K) * c₁ * c₁ - (6561 : K) * (v₃ : K) * c₁ * c₁ * s + (13122 : K) * (v₃ : K) * c₁ * c₁ + (13122 : K) * c₁ * c₁ * s - (26244 : K) * c₁ * c₁)) / ((2 : K) * c₂ * s * s))]⟩, ⟨1, 2, [(((-(4374 : K) * (v₁ : K) * c₁ * c₁ + (2187 : K) * (v₃ : K) * c₁ * c₁ - (4374 : K) * c₁ * c₁)) / ((4 : K) * s))]⟩, ⟨1, 4, [(((-(13122 : K) * (v₁ : K) * c₁ * c₁ * s + (26244 : K) * (v₁ : K) * c₁ * c₁ + (6561 : K) * (v₃ : K) * c₁ * c₁ * s - (13122 : K) * (v₃ : K) * c₁ * c₁ - (13122 : K) * c₁ * c₁ * s + (26244 : K) * c₁ * c₁)) / ((2 : K) * c₂ * c₂ * s * s))]⟩, ⟨1, 2, [((((4374 : K) * (v₁ : K) * c₁ * c₁ - (2187 : K) * (v₃ : K) * c₁ * c₁ + (4374 : K) * c₁ * c₁)) / ((4 : K) * c₂ * s))]⟩⟩⟩ := by
  dsimp (config := { zeta := true, beta := true, iota := true, proj := true }) only [B1StepStgCond]
  try generalize h__d1 : (((2 : K) * (v₁ : K)) - (v₃ : K) + (2 : K)) = d__1 at *
  try generalize h__d2 : (((4 : K) * s) - (179 : K)) = d__2 at *
  try generalize h__d3 : (((4 : K) * s) - (243 : K)) = d__3 at *
  try generalize h__d4 : (((4 : K) * s) - (255 : K)) = d__4 at *
  try generalize h__d5 : (s + (1 : K)) = d__5 at *
  try generalize h__d6 : (s - (2 : K)) = d__6 at *
  try generalize h__d7 : (s - (3 : K)) = d__7 at *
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
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-81 : K) ≠ 0)) hc1) hc1) hc1) hv_nz1) (mul_ne_zero (mul_ne_zero ((by norm_num : (4 : K) ≠ 0)) hc2) hs))⟩, by b1_jp,
      (by b1_om), by b1_jp⟩,
     ⟨⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (6561 : K) ≠ 0)) hc1) hc1) hc1) hc1) hc1) hv_nz1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (2 : K) ≠ 0)) hs) hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (6561 : K) ≠ 0)) hc1) hc1) hc1) hc1) hc1) hv_nz1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (2 : K) ≠ 0)) hs) hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (6561 : K) ≠ 0)) hc1) hc1) hc1) hc1) hc1) hv_nz1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (2 : K) ≠ 0)) hs) hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (6561 : K) ≠ 0)) hv_nz1) hc1) hc1) hc1) hs_nz5) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (2 : K) ≠ 0)) hc2) hc2) hs) hs)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (6561 : K) ≠ 0)) hv_nz1) hc1) hc1) hc1) hs_nz5) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (2 : K) ≠ 0)) hc2) hc2) hs) hs)), by b1_om, by b1_om, by b1_eq⟩,
      by b1_jp,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (hs) hc1) hc1) (mul_ne_zero (mul_ne_zero (hs_nz5) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩⟩,
     ⟨by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev⟩,
     ⟨by b1_jp, (by b1_om), by b1_jp, by b1_jp,
      by b1_jp, ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (by norm_num : (1 : K) ≠ 0)⟩, by b1_jp,
      by b1_jp, by b1_jp, (by b1_om), by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (6 : K) ≠ 0)) hs) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hs_nz5) hc2) hc2) hc2) hc2))⟩, by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (6 : K) ≠ 0)) hs) hc1) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hs_nz5) hc2) hc2) hc2) hc2) hc2))⟩, by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-1 : K) ≠ 0)) hs) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (hs_nz5) hc2) hc2) hc2))⟩, by b1_jp,
      (by b1_om), by b1_jp⟩,
     ⟨⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-6 : K) ≠ 0)) hs) hc1) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hs_nz5) hc2) hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-6 : K) ≠ 0)) hs) hc1) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hs_nz5) hc2) hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-6 : K) ≠ 0)) hs) hc1) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hs_nz5) hc2) hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-177147 : K) ≠ 0)) hv_nz1) hc1) hc1) hc1) hs_nz5) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (2 : K) ≠ 0)) hc2) hc2) hs) hs)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (6561 : K) ≠ 0)) hv_nz1) hc1) hc1) hs_nz5) (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (2 : K) ≠ 0)) hc2) hs) hs)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (2187 : K) ≠ 0)) hv_nz1) hc2) hs_nz5) (mul_ne_zero (mul_ne_zero ((by norm_num : (4 : K) ≠ 0)) hs) hs)), by b1_om, by b1_om, by b1_eq⟩,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp⟩⟩

set_option linter.unusedVariables false in
set_option maxHeartbeats 6000000 in
private theorem c1a_B0_R3_cond {K : Type u} [Field K] [CharZero K]
    (v₁ v₂ v₃ : ℤ) {c₁ c₂ s : K}
    (hc1 : c₁ ≠ 0) (hc2 : c₂ ≠ 0) (hs : s ≠ 0)
    (hv2 : v₂ = -1)
    (hd : v₃ ≤ v₁)
    (hha : 2 * v₁ - v₃ + 2 ≠ 0)
    (hv_nz1 : (((2 : K) * (v₁ : K)) - (v₃ : K) + (2 : K)) ≠ 0)
    (hs_nz1 : (((4 : K) * s) - (179 : K)) ≠ 0)
    (hs_nz2 : (((4 : K) * s) - (243 : K)) ≠ 0)
    (hs_nz3 : (((4 : K) * s) - (255 : K)) ≠ 0)
    (hs_nz4 : (s + (1 : K)) ≠ 0)
    (hs_nz5 : (s - (2 : K)) ≠ 0)
    (hs_nz6 : (s - (3 : K)) ≠ 0) :
    B1StepStgCond ⟨.XE (.TL), .XR, .XE (.TL), .XL, .XL, .XE (.TR), .XL, .XE (.TE 0), .XL, .XL, .XE (.TE 0), .XE (.TR), .XR, .XL, .XE (.TR), .XL⟩ (v₁) (-1) (v₃) (c₁) c₂
      ⟨(-v₃), (v₁ - v₃ + 1), (v₁ - v₂ - v₃ + 1), (2 * v₁ - v₂ - v₃ + 1)⟩ ⟨(v₁ + v₂ - 2 * v₃ + 2), (2 * v₁ + v₂ - 2 * v₃ + 3), 1, (v₁ + 1)⟩ ⟨(v₂ - v₃ + 1), (v₁ - v₃ + 1), 1, (v₁ - v₂)⟩
      ⟨⟨1, -1, [((c₂) / ((27 : K) * c₁))]⟩, ⟨1, 0, [(-c₁)]⟩, ⟨1, -4, [((((2 : K) * c₂ * s * s)) / ((177147 : K) * (((2 : K) * (v₁ : K)) - (v₃ : K) + (2 : K)) * c₁ * c₁ * c₁ * (s - (2 : K))))]⟩, ⟨1, -3, [(((-(2 : K) * s * s)) / ((6561 : K) * (((2 : K) * (v₁ : K)) - (v₃ : K) + (2 : K)) * c₁ * (s - (2 : K))))]⟩⟩
      ⟨⟨1, -3, [((((16 : K) * c₂ * s * s)) / ((2187 : K) * (((2 : K) * (v₁ : K)) - (v₃ : K) + (2 : K)) * c₁ * c₁ * (s - (2 : K))))]⟩, ⟨1, -1, [(((-(3 : K) * c₁)) / ((s - (2 : K))))]⟩, ⟨1, -2, [((((16 : K) * s * s)) / ((6561 : K) * c₁ * c₁ * (((2 : K) * (v₁ : K)) - (v₃ : K) + (2 : K))))]⟩, ⟨1, 0, [(((-c₁)) / (c₂))]⟩⟩
      ⟨⟨1, 0, [(-(4 : K))]⟩, ⟨1, 0, [((((4 : K) * c₁)) / ((s - (2 : K))))]⟩, ⟨1, 0, [(((s + (1 : K))) / (c₂))]⟩, ⟨1, 0, [(((-c₁ * s - c₁)) / ((s - (2 : K)) * c₂))]⟩⟩
      ⟨(v₁ + v₂ - 2 * v₃ + 2), (2 * v₁ + v₂ - 2 * v₃ + 3), (v₁ - v₃ + 2), (2 * v₁ - v₃ + 2)⟩ ⟨(-v₃), (v₁ - v₃ + 1), (v₁ - v₂ - v₃ + 1), (2 * v₁ - v₂ - v₃ + 1)⟩ ⟨(-v₃), 0, 1, v₃⟩
      ⟨⟨1, -4, [(((-(2 : K) * c₂ * s * s)) / ((177147 : K) * (((2 : K) * (v₁ : K)) - (v₃ : K) + (2 : K)) * c₁ * c₁ * (s - (2 : K))))]⟩,
       ⟨1, -3, [(((-(16 : K) * s * s)) / ((2187 : K) * (((2 : K) * (v₁ : K)) - (v₃ : K) + (2 : K)) * c₁ * (s - (2 : K))))]⟩,
       ⟨1, 0, [((((4 : K) * c₁ * s + (4 : K) * c₁)) / ((s - (2 : K)) * c₂))]⟩,
       ⟨1, -4, [((((16 : K) * c₂ * c₂ * s * s)) / ((59049 : K) * (((2 : K) * (v₁ : K)) - (v₃ : K) + (2 : K)) * c₁ * c₁ * c₁ * (s - (2 : K))))]⟩,
       ⟨1, -4, [(((-(8 : K) * c₂ * s * s)) / ((177147 : K) * (((2 : K) * (v₁ : K)) - (v₃ : K) + (2 : K)) * c₁ * c₁ * c₁ * (s - (2 : K))))]⟩,
       ⟨1, -3, [(((-(16 : K) * s * s * s - (16 : K) * s * s)) / ((177147 : K) * (((2 : K) * (v₁ : K)) - (v₃ : K) + (2 : K)) * c₁ * c₁ * (s - (2 : K))))]⟩,
       ⟨1, -3, [(((-(2 : K) * s * s * s - (2 : K) * s * s)) / ((6561 : K) * (((2 : K) * (v₁ : K)) - (v₃ : K) + (2 : K)) * c₁ * c₂ * (s - (2 : K))))]⟩,
       ⟨1, 0, [(((c₁ * c₁ * s + c₁ * c₁)) / ((s - (2 : K)) * c₂ * c₂))]⟩,
       ⟨1, -7, [((((128 : K) * c₂ * c₂ * s * s * s * s)) / ((387420489 : K) * (((2 : K) * (v₁ : K)) - (v₃ : K) + (2 : K)) * (((2 : K) * (v₁ : K)) - (v₃ : K) + (2 : K)) * c₁ * c₁ * c₁ * c₁ * (s - (2 : K)) * (s - (2 : K))))]⟩,
       ⟨1, -3, [((((8 : K) * c₁ * s * s * s + (8 : K) * c₁ * s * s)) / ((6561 : K) * (((2 : K) * (v₁ : K)) - (v₃ : K) + (2 : K)) * c₂ * c₂ * (s - (2 : K)) * (s - (2 : K))))]⟩,
       ⟨1, -3, [(((-(16 : K) * c₁ * s * s * s - (16 : K) * c₁ * s * s)) / ((2187 : K) * (((2 : K) * (v₁ : K)) - (v₃ : K) + (2 : K)) * c₂ * (s - (2 : K)) * (s - (2 : K))))]⟩,
       ⟨1, -4, [(((-(64 : K) * c₂ * s * s)) / ((59049 : K) * (((2 : K) * (v₁ : K)) - (v₃ : K) + (2 : K)) * c₁ * (s - (2 : K)) * (s - (2 : K))))]⟩,
       ⟨1, -4, [((((8 : K) * s * s)) / ((2187 : K) * (((2 : K) * (v₁ : K)) - (v₃ : K) + (2 : K)) * (s - (2 : K)) * (s - (2 : K))))]⟩,
       ⟨1, -7, [((((128 : K) * s * s * s * s * s + (128 : K) * s * s * s * s)) / ((387420489 : K) * (((2 : K) * (v₁ : K)) - (v₃ : K) + (2 : K)) * (((2 : K) * (v₁ : K)) - (v₃ : K) + (2 : K)) * c₁ * c₁ * (s - (2 : K)) * (s - (2 : K)) * (s - (2 : K))))]⟩,
       ⟨1, -3, [(((-(16 : K) * c₂ * s * s)) / ((2187 : K) * (((2 : K) * (v₁ : K)) - (v₃ : K) + (2 : K)) * c₁ * (s - (2 : K))))]⟩,
       ⟨1, -3, [((((8 : K) * s * s)) / ((6561 : K) * (((2 : K) * (v₁ : K)) - (v₃ : K) + (2 : K)) * c₁ * (s - (2 : K))))]⟩,
       ⟨1, 3, [(((-(354294 : K) * (v₁ : K) * c₁ * c₁ * s + (708588 : K) * (v₁ : K) * c₁ * c₁ + (177147 : K) * (v₃ : K) * c₁ * c₁ * s - (354294 : K) * (v₃ : K) * c₁ * c₁ - (354294 : K) * c₁ * c₁ * s + (708588 : K) * c₁ * c₁)) / ((16 : K) * (s + (1 : K)) * s * s))]⟩,
       ⟨1, 3, [(((-(13122 : K) * (v₁ : K) * c₁ * c₁ * c₁ + (6561 : K) * (v₃ : K) * c₁ * c₁ * c₁ - (13122 : K) * c₁ * c₁ * c₁)) / ((2 : K) * c₂ * s * s))]⟩,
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
       ⟨1, -4, [(((-(8 : K) * c₂ * s * s)) / ((177147 : K) * (((2 : K) * (v₁ : K)) - (v₃ : K) + (2 : K)) * c₁ * c₁ * (s - (2 : K))))]⟩,
       ⟨1, -4, [((((40 : K) * c₂ * c₂ * s * s)) / ((177147 : K) * (((2 : K) * (v₁ : K)) - (v₃ : K) + (2 : K)) * c₁ * c₁ * c₁ * (s - (2 : K))))]⟩,
       ⟨1, -7, [(((-(320 : K) * c₂ * c₂ * s * s * s * s)) / ((1162261467 : K) * (((2 : K) * (v₁ : K)) - (v₃ : K) + (2 : K)) * (((2 : K) * (v₁ : K)) - (v₃ : K) + (2 : K)) * c₁ * c₁ * c₁ * c₁ * (s - (2 : K)) * (s - (2 : K))))]⟩,
       ⟨1, -3, [(((-(16 : K) * s * s * s - (16 : K) * s * s)) / ((177147 : K) * (((2 : K) * (v₁ : K)) - (v₃ : K) + (2 : K)) * c₁ * (s - (2 : K))))]⟩,
       ⟨1, 0, [(1 : K)]⟩,
       ⟨1, 0, [(((c₁ * c₁ * s + c₁ * c₁)) / ((s - (2 : K)) * c₂ * c₂))]⟩,
       ⟨1, -3, [(((-(2 : K) * c₁ * s * s * s * s - (4 : K) * c₁ * s * s * s - (2 : K) * c₁ * s * s)) / ((6561 : K) * (((2 : K) * (v₁ : K)) - (v₃ : K) + (2 : K)) * c₂ * c₂ * (s - (2 : K)) * (s - (2 : K))))]⟩,
       ⟨1, 0, [(((c₁ * c₁ * s + c₁ * c₁)) / ((s - (2 : K)) * c₂ * c₂))]⟩,
       ⟨1, -3, [((((38 : K) * c₁ * s * s * s * s + (76 : K) * c₁ * s * s * s + (38 : K) * c₁ * s * s)) / ((177147 : K) * (((2 : K) * (v₁ : K)) - (v₃ : K) + (2 : K)) * c₂ * c₂ * (s - (2 : K)) * (s - (2 : K))))]⟩,
       ⟨1, -7, [((((16 : K) * s * s * s * s * s * s + (32 : K) * s * s * s * s * s + (16 : K) * s * s * s * s)) / ((1162261467 : K) * (((2 : K) * (v₁ : K)) - (v₃ : K) + (2 : K)) * (((2 : K) * (v₁ : K)) - (v₃ : K) + (2 : K)) * c₁ * c₂ * (s - (2 : K)) * (s - (2 : K)) * (s - (2 : K))))]⟩,
       ⟨1, -7, [((((304 : K) * s * s * s * s * s * s + (608 : K) * s * s * s * s * s + (304 : K) * s * s * s * s)) / ((31381059609 : K) * (((2 : K) * (v₁ : K)) - (v₃ : K) + (2 : K)) * (((2 : K) * (v₁ : K)) - (v₃ : K) + (2 : K)) * c₁ * c₂ * (s - (2 : K)) * (s - (2 : K)) * (s - (2 : K))))]⟩,
       ⟨1, -6, [((((304 : K) * s * s * s * s * s * s + (608 : K) * s * s * s * s * s + (304 : K) * s * s * s * s)) / ((1162261467 : K) * (((2 : K) * (v₁ : K)) - (v₃ : K) + (2 : K)) * (((2 : K) * (v₁ : K)) - (v₃ : K) + (2 : K)) * c₂ * c₂ * (s - (2 : K)) * (s - (2 : K)) * (s - (2 : K))))]⟩,
       ⟨1, -4, [(((-(8 : K) * s * s * s - (8 : K) * s * s)) / ((177147 : K) * (((2 : K) * (v₁ : K)) - (v₃ : K) + (2 : K)) * c₂ * (s - (2 : K)) * (s - (2 : K))))]⟩,
       ⟨1, -4, [(((-(8 : K) * s * s * s - (8 : K) * s * s)) / ((177147 : K) * (((2 : K) * (v₁ : K)) - (v₃ : K) + (2 : K)) * c₂ * (s - (2 : K)) * (s - (2 : K))))]⟩,
       ⟨1, 0, [(((-(19 : K))) / ((27 : K)))]⟩,
       ⟨1, 1, [(((-(19 : K) * c₁)) / (c₂))]⟩,
       ⟨1, 3, [((((13122 : K) * (v₁ : K) * c₁ * s - (26244 : K) * (v₁ : K) * c₁ - (6561 : K) * (v₃ : K) * c₁ * s + (13122 : K) * (v₃ : K) * c₁ + (13122 : K) * c₁ * s - (26244 : K) * c₁)) / ((2 : K) * (s + (1 : K)) * s * s))]⟩,
       ⟨1, 0, [(((-(27 : K))) / ((19 : K)))]⟩,
       ⟨1, -1, [(((-c₂)) / ((19 : K) * c₁))]⟩,
       ⟨1, -3, [((((2 : K) * s * s * s + (2 : K) * s * s)) / ((6561 : K) * (((2 : K) * (v₁ : K)) - (v₃ : K) + (2 : K)) * c₁ * (s - (2 : K))))]⟩,
       ⟨⟨1, -4, [(((-(16 : K) * c₂ * c₂ * s * s)) / ((41553 : K) * (((2 : K) * (v₁ : K)) - (v₃ : K) + (2 : K)) * c₁ * c₁ * c₁ * (s - (2 : K))))]⟩, ⟨1, -4, [((((16 : K) * c₂ * c₂ * s * s)) / ((41553 : K) * (((2 : K) * (v₁ : K)) - (v₃ : K) + (2 : K)) * c₁ * c₁ * (s - (2 : K))))]⟩, ⟨1, -4, [((((8 : K) * c₂ * s * s)) / ((124659 : K) * (((2 : K) * (v₁ : K)) - (v₃ : K) + (2 : K)) * c₁ * c₁ * c₁ * (s - (2 : K))))]⟩, ⟨1, -4, [(((-(8 : K) * c₂ * s * s)) / ((124659 : K) * (((2 : K) * (v₁ : K)) - (v₃ : K) + (2 : K)) * c₁ * c₁ * (s - (2 : K))))]⟩⟩,
       ⟨⟨1, 0, [(((-(19 : K))) / ((27 : K)))]⟩, ⟨1, 0, [((((19 : K) * c₁)) / ((8 : K)))]⟩, ⟨1, -3, [(((-(16 : K) * s * s * s - (16 : K) * s * s)) / ((177147 : K) * (((2 : K) * (v₁ : K)) - (v₃ : K) + (2 : K)) * c₁ * c₁ * (s - (2 : K))))]⟩, ⟨1, -3, [((((2 : K) * s * s * s + (2 : K) * s * s)) / ((6561 : K) * (((2 : K) * (v₁ : K)) - (v₃ : K) + (2 : K)) * c₁ * (s - (2 : K))))]⟩⟩,
       ⟨⟨1, 1, [(((-(19 : K) * c₁)) / (c₂))]⟩, ⟨1, 4, [((((249318 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ - (124659 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ + (249318 : K) * c₁ * c₁ * c₁ * c₁)) / ((2 : K) * c₂ * c₂ * s * s))]⟩, ⟨1, 0, [(((-(1 : K))) / (c₂))]⟩, ⟨1, 3, [((((13122 : K) * (v₁ : K) * c₁ * c₁ * c₁ - (6561 : K) * (v₃ : K) * c₁ * c₁ * c₁ + (13122 : K) * c₁ * c₁ * c₁)) / ((2 : K) * c₂ * c₂ * s * s))]⟩⟩⟩ := by
  dsimp (config := { zeta := true, beta := true, iota := true, proj := true }) only [B1StepStgCond]
  try generalize h__d1 : (((2 : K) * (v₁ : K)) - (v₃ : K) + (2 : K)) = d__1 at *
  try generalize h__d2 : (((4 : K) * s) - (179 : K)) = d__2 at *
  try generalize h__d3 : (((4 : K) * s) - (243 : K)) = d__3 at *
  try generalize h__d4 : (((4 : K) * s) - (255 : K)) = d__4 at *
  try generalize h__d5 : (s + (1 : K)) = d__5 at *
  try generalize h__d6 : (s - (2 : K)) = d__6 at *
  try generalize h__d7 : (s - (3 : K)) = d__7 at *
  refine ⟨⟨by omega, by omega, by omega, by omega, by omega, by omega,
      by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
      by omega, by omega, by omega, by omega⟩,
     ⟨by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-8 : K) ≠ 0)) hc2) hs) hs) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (177147 : K) ≠ 0)) hv_nz1) hc1) hc1) hc1) hs_nz5))⟩, by b1_jp,
      (by b1_om), by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-2 : K) ≠ 0)) hs_nz4) hs) hs) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (6561 : K) ≠ 0)) hv_nz1) hc1) hc2) hs_nz5))⟩, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (8 : K) ≠ 0)) hs) hs) (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (2187 : K) ≠ 0)) hv_nz1) hs_nz5) hs_nz5))⟩, by b1_jp,
      (by b1_om), by b1_jp⟩,
     ⟨⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (128 : K) ≠ 0)) hs_nz4) hs) hs) hs) hs) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (387420489 : K) ≠ 0)) hv_nz1) hv_nz1) hc1) hc1) hs_nz5) hs_nz5) hs_nz5)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (128 : K) ≠ 0)) hs_nz4) hs) hs) hs) hs) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (387420489 : K) ≠ 0)) hv_nz1) hv_nz1) hc1) hc1) hs_nz5) hs_nz5) hs_nz5)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (128 : K) ≠ 0)) hs_nz4) hs) hs) hs) hs) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (387420489 : K) ≠ 0)) hv_nz1) hv_nz1) hc1) hc1) hs_nz5) hs_nz5) hs_nz5)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (128 : K) ≠ 0)) hc2) hc2) hs) hs) hs) hs) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (387420489 : K) ≠ 0)) hv_nz1) hv_nz1) hc1) hc1) hc1) hc1) hs_nz5) hs_nz5)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (128 : K) ≠ 0)) hc2) hc2) hs) hs) hs) hs) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (387420489 : K) ≠ 0)) hv_nz1) hv_nz1) hc1) hc1) hc1) hc1) hs_nz5) hs_nz5)), by b1_om, by b1_om, by b1_eq⟩,
      by b1_jp,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (hs_nz4) hc1) hc1) (mul_ne_zero (mul_ne_zero (hs_nz5) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩⟩,
     ⟨by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev⟩,
     ⟨by b1_jp, ⟨by b1_om, by b1_om, by b1_om, by b1_zto, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (40 : K) ≠ 0)) hc2) hc2) hs) hs) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (177147 : K) ≠ 0)) hv_nz1) hc1) hc1) hc1) hs_nz5))⟩, by b1_jp, by b1_jp,
      by b1_jp, (by b1_om), by b1_jp,
      by b1_jp, by b1_jp, (by b1_om), by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_zto, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (38 : K) ≠ 0)) hc1) hs) hs) hs_nz4) hs_nz4) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (177147 : K) ≠ 0)) hv_nz1) hc2) hc2) hs_nz5) hs_nz5))⟩, by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (16 : K) ≠ 0)) hs_nz4) hs_nz4) hs) hs) hs) hs) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (1162261467 : K) ≠ 0)) hv_nz1) hv_nz1) hc1) hc2) hs_nz5) hs_nz5) hs_nz5))⟩, by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-8 : K) ≠ 0)) hs_nz4) hs) hs) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (177147 : K) ≠ 0)) hv_nz1) hc2) hs_nz5) hs_nz5))⟩, by b1_jp,
      (by b1_om), by b1_jp⟩,
     ⟨⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-16 : K) ≠ 0)) hs_nz4) hs_nz4) hs) hs) hs) hs) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (1162261467 : K) ≠ 0)) hv_nz1) hv_nz1) hc1) hc2) hs_nz5) hs_nz5) hs_nz5)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-16 : K) ≠ 0)) hs_nz4) hs_nz4) hs) hs) hs) hs) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (1162261467 : K) ≠ 0)) hv_nz1) hv_nz1) hc1) hc2) hs_nz5) hs_nz5) hs_nz5)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-16 : K) ≠ 0)) hs_nz4) hs_nz4) hs) hs) hs) hs) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (1162261467 : K) ≠ 0)) hv_nz1) hv_nz1) hc1) hc2) hs_nz5) hs_nz5) hs_nz5)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero ((by norm_num : (-19 : K) ≠ 0)) ((by norm_num : (27 : K) ≠ 0))), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero ((by norm_num : (-19 : K) ≠ 0)) hc1) (hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (6561 : K) ≠ 0)) hv_nz1) hc1) hs_nz5) (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (2 : K) ≠ 0)) hs_nz4) hs) hs)), by b1_om, by b1_om, by b1_eq⟩,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp⟩⟩

set_option maxHeartbeats 1600000 in
theorem classB1_c1a_B0_norm {K : Type u} [Field K] [CharZero K]
    {F₀ F₁ F₂ F₃ : RatFunc K} {v₁ v₂ v₃ : ℤ} {c₁ c₂ : K}
    (hc1 : c₁ ≠ 0) (hc2 : c₂ ≠ 0)
    (hF₀ : HasOrdVal F₀ 0 1) (hF₁ : HasOrdVal F₁ v₁ c₁)
    (hF₂ : HasOrdVal F₂ v₂ c₂) (hF₃ : HasOrdVal F₃ v₃ 1)
    (hv2 : v₂ = -1) (hd : v₃ ≤ v₁) (hha : 2 * v₁ - v₃ + 2 ≠ 0) :
    B1NormGoal F₀ F₁ F₂ F₃ := by
  rw [hv2] at hF₂
  have hv_nz1 : (((2 : K) * (v₁ : K)) - (v₃ : K) + (2 : K)) ≠ 0 := by
    have heq : (((2 : K) * (v₁ : K)) - (v₃ : K) + (2 : K)) = (((((2 : ℤ) * v₁) - v₃ + (2 : ℤ)) : ℤ) : K) := by push_cast; ring
    rw [heq]; exact Int.cast_ne_zero.mpr (by omega)
  let sP0 : Polynomial K := polyOfList [(-179 : K), (4 : K)]
  let sP1 : Polynomial K := polyOfList [(-243 : K), (4 : K)]
  let sP2 : Polynomial K := polyOfList [(-255 : K), (4 : K)]
  let sP3 : Polynomial K := polyOfList [(1 : K), (1 : K)]
  let sP4 : Polynomial K := polyOfList [(-2 : K), (1 : K)]
  let sP5 : Polynomial K := polyOfList [(-3 : K), (1 : K)]
  obtain ⟨s, hs, hs_all⟩ := exists_ne_zero_eval_ne_zero [sP0, sP1, sP2, sP3, sP4, sP5] (by
    intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
    · exact poly_ne_zero_of_coeff 0 (by rw [polyOfList_coeff]; dsimp [listCoeff, List.getD]; exact (by norm_num : (-179 : K) ≠ 0))
    · exact poly_ne_zero_of_coeff 0 (by rw [polyOfList_coeff]; dsimp [listCoeff, List.getD]; exact (by norm_num : (-243 : K) ≠ 0))
    · exact poly_ne_zero_of_coeff 0 (by rw [polyOfList_coeff]; dsimp [listCoeff, List.getD]; exact (by norm_num : (-255 : K) ≠ 0))
    · exact poly_ne_zero_of_coeff 0 (by rw [polyOfList_coeff]; dsimp [listCoeff, List.getD]; exact (by norm_num : (1 : K) ≠ 0))
    · exact poly_ne_zero_of_coeff 0 (by rw [polyOfList_coeff]; dsimp [listCoeff, List.getD]; exact (by norm_num : (-2 : K) ≠ 0))
    · exact poly_ne_zero_of_coeff 0 (by rw [polyOfList_coeff]; dsimp [listCoeff, List.getD]; exact (by norm_num : (-3 : K) ≠ 0))
  )
  have hs_nz1 : (((4 : K) * s) - (179 : K)) ≠ 0 := by
    have hev := hs_all sP0 (by simp)
    convert hev using 1; simp only [sP0, polyOfList, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_zero]; ring
  have hs_nz2 : (((4 : K) * s) - (243 : K)) ≠ 0 := by
    have hev := hs_all sP1 (by simp)
    convert hev using 1; simp only [sP1, polyOfList, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_zero]; ring
  have hs_nz3 : (((4 : K) * s) - (255 : K)) ≠ 0 := by
    have hev := hs_all sP2 (by simp)
    convert hev using 1; simp only [sP2, polyOfList, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_zero]; ring
  have hs_nz4 : (s + (1 : K)) ≠ 0 := by
    have hev := hs_all sP3 (by simp)
    convert hev using 1; simp only [sP3, polyOfList, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_zero]; ring
  have hs_nz5 : (s - (2 : K)) ≠ 0 := by
    have hev := hs_all sP4 (by simp)
    convert hev using 1; simp only [sP4, polyOfList, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_zero]; ring
  have hs_nz6 : (s - (3 : K)) ≠ 0 := by
    have hev := hs_all sP5 (by simp)
    convert hev using 1; simp only [sP5, polyOfList, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_zero]; ring
  have hcM0 := c1a_B0_M0_cond v₁ v₂ v₃ hc1 hc2 hs hv2 hd hha hv_nz1 hs_nz1 hs_nz2 hs_nz3 hs_nz4 hs_nz5 hs_nz6
  have hM0 := mkB1CurveBlockA_xtK hF₀ hF₁ hF₂ hF₃ 4 (by b1_om) (-v₂) (-v₂ + v₃ - 1) 1 (by b1_om) 0 1
    (C_k := (((1 : K)) / (c₂))) (D_k := ((c₁) / (c₂))) (div_ne_zero ((by norm_num : (1 : K) ≠ 0)) (hc2)) (div_ne_zero (hc1) (hc2)) (.XL) (.XE (.TE 0)) hcM0.1 hcM0.2.1
    (-v₃) 0 _ _ (by b1_om) (by b1_om) hcM0.2.2.1 hcM0.2.2.2
  have hcM1 := c1a_B0_M1_cond v₁ v₂ v₃ hc1 hc2 hs hv2 hd hha hv_nz1 hs_nz1 hs_nz2 hs_nz3 hs_nz4 hs_nz5 hs_nz6
  have hM1 := mkB1CurveBlockA_xtK hF₀ hF₁ hF₂ hF₃ 4 (by b1_om) (-v₂) (-v₂ + v₃ - 1) 1 (by b1_om) 0 1
    (C_k := (((2 : K)) / (c₂))) (D_k := ((c₁) / (c₂))) (div_ne_zero ((by norm_num : (2 : K) ≠ 0)) (hc2)) (div_ne_zero (hc1) (hc2)) (.XL) (.XE (.TE 0)) hcM1.1 hcM1.2.1
    (-v₃) 0 _ _ (by b1_om) (by b1_om) hcM1.2.2.1 hcM1.2.2.2
  have hcM2 := c1a_B0_M2_cond v₁ v₂ v₃ hc1 hc2 hs hv2 hd hha hv_nz1 hs_nz1 hs_nz2 hs_nz3 hs_nz4 hs_nz5 hs_nz6
  have hM2 := mkB1CurveBlockA_xtK hF₀ hF₁ hF₂ hF₃ 4 (by b1_om) (-v₂) (-v₂ + v₃ - 1) 1 (by b1_om) 0 1
    (C_k := (((1 : K)) / (c₂))) (D_k := ((((2 : K) * c₁)) / (c₂))) (div_ne_zero ((by norm_num : (1 : K) ≠ 0)) (hc2)) (div_ne_zero ((by have h_fac : ((2 : K) * c₁) = (2 : K) * c₁ := (by ring); rw [h_fac]; exact mul_ne_zero ((by norm_num : (2 : K) ≠ 0)) hc1 : ((2 : K) * c₁) ≠ 0)) (hc2)) (.XL) (.XE (.TE 0)) hcM2.1 hcM2.2.1
    (-v₃) 0 _ _ (by b1_om) (by b1_om) hcM2.2.2.1 hcM2.2.2.2
  have hcM3 := c1a_B0_M3_cond v₁ v₂ v₃ hc1 hc2 hs hv2 hd hha hv_nz1 hs_nz1 hs_nz2 hs_nz3 hs_nz4 hs_nz5 hs_nz6
  have hM3 := mkB1CurveBlockA_xtK hF₀ hF₁ hF₂ hF₃ 4 (by b1_om) (-v₂) (-v₂ + v₃ - 1) 1 (by b1_om) 0 1
    (C_k := (((3 : K)) / (c₂))) (D_k := ((c₁) / (c₂))) (div_ne_zero ((by norm_num : (3 : K) ≠ 0)) (hc2)) (div_ne_zero (hc1) (hc2)) (.XL) (.XE (.TE 0)) hcM3.1 hcM3.2.1
    (-v₃) 0 _ _ (by b1_om) (by b1_om) hcM3.2.2.1 hcM3.2.2.2
  have hcM4 := c1a_B0_M4_cond v₁ v₂ v₃ hc1 hc2 hs hv2 hd hha hv_nz1 hs_nz1 hs_nz2 hs_nz3 hs_nz4 hs_nz5 hs_nz6
  have hM4 := mkB1CurveBlockA_xtK hF₀ hF₁ hF₂ hF₃ 4 (by b1_om) (-v₂) (-v₂ + v₃ - 1) 1 (by b1_om) 0 1
    (C_k := (((1 : K)) / (c₂))) (D_k := ((((3 : K) * c₁)) / (c₂))) (div_ne_zero ((by norm_num : (1 : K) ≠ 0)) (hc2)) (div_ne_zero ((by have h_fac : ((3 : K) * c₁) = (3 : K) * c₁ := (by ring); rw [h_fac]; exact mul_ne_zero ((by norm_num : (3 : K) ≠ 0)) hc1 : ((3 : K) * c₁) ≠ 0)) (hc2)) (.XL) (.XE (.TE 0)) hcM4.1 hcM4.2.1
    (-v₃) 0 _ _ (by b1_om) (by b1_om) hcM4.2.2.1 hcM4.2.2.2
  have hcM5 := c1a_B0_M5_cond v₁ v₂ v₃ hc1 hc2 hs hv2 hd hha hv_nz1 hs_nz1 hs_nz2 hs_nz3 hs_nz4 hs_nz5 hs_nz6
  have hM5 := mkB1CurveBlockA_xtK hF₀ hF₁ hF₂ hF₃ 4 (by b1_om) (-v₂) (-v₂ + v₃ - 1) 1 (by b1_om) 0 1
    (C_k := ((s) / (c₂))) (D_k := ((((3 : K) * c₁)) / (c₂))) (div_ne_zero (hs) (hc2)) (div_ne_zero ((by have h_fac : ((3 : K) * c₁) = (3 : K) * c₁ := (by ring); rw [h_fac]; exact mul_ne_zero ((by norm_num : (3 : K) ≠ 0)) hc1 : ((3 : K) * c₁) ≠ 0)) (hc2)) (.XL) (.XE (.TE 0)) hcM5.1 hcM5.2.1
    (-v₃) 0 _ _ (by b1_om) (by b1_om) hcM5.2.2.1 hcM5.2.2.2
  have hL0 := b1_step_ord_xt_staged hF₀ hF₁ hF₂ hF₃ hM0.2.2 hM1.2.2 hM2.2.2 _ _ _ _ _ (c1a_B0_L0_cond v₁ v₂ v₃ hc1 hc2 hs hv2 hd hha hv_nz1 hs_nz1 hs_nz2 hs_nz3 hs_nz4 hs_nz5 hs_nz6)
  have hL1 := b1_step_ord_xt_staged hF₀ hF₁ hF₂ hF₃ hL0.2.1 hM3.2.2 hM4.2.2 _ _ _ _ _ (c1a_B0_L1_cond v₁ v₂ v₃ hc1 hc2 hs hv2 hd hha hv_nz1 hs_nz1 hs_nz2 hs_nz3 hs_nz4 hs_nz5 hs_nz6)
  have hL2 := b1_step_ord_xt_staged hF₀ hF₁ hF₂ hF₃ hL0.2.2.1 hL1.2.2.1 hM5.2.2 _ _ _ _ _ (c1a_B0_L2_cond v₁ v₂ v₃ hc1 hc2 hs hv2 hd hha hv_nz1 hs_nz1 hs_nz2 hs_nz3 hs_nz4 hs_nz5 hs_nz6)
  have hL3 := b1_step_ord_xt_staged hF₀ hF₁ hF₂ hF₃ hL0.2.2.2 hL1.2.2.2 hL2.2.2.2 _ _ _ _ _ (c1a_B0_L3_cond v₁ v₂ v₃ hc1 hc2 hs hv2 hd hha hv_nz1 hs_nz1 hs_nz2 hs_nz3 hs_nz4 hs_nz5 hs_nz6)
  have hR0 := b1_step_ord_xt_staged hF₀ hF₁ hF₂ hF₃ hM2.2.2 hM4.2.2 hM5.2.2 _ _ _ _ _ (c1a_B0_R0_cond v₁ v₂ v₃ hc1 hc2 hs hv2 hd hha hv_nz1 hs_nz1 hs_nz2 hs_nz3 hs_nz4 hs_nz5 hs_nz6)
  have hR1 := b1_step_ord_xt_staged hF₀ hF₁ hF₂ hF₃ hM1.2.2 hM3.2.2 hR0.2.2.2 _ _ _ _ _ (c1a_B0_R1_cond v₁ v₂ v₃ hc1 hc2 hs hv2 hd hha hv_nz1 hs_nz1 hs_nz2 hs_nz3 hs_nz4 hs_nz5 hs_nz6)
  have hR2 := b1_step_ord_xt_staged hF₀ hF₁ hF₂ hF₃ hM0.2.2 hR1.2.2.1 hR0.2.2.1 _ _ _ _ _ (c1a_B0_R2_cond v₁ v₂ v₃ hc1 hc2 hs hv2 hd hha hv_nz1 hs_nz1 hs_nz2 hs_nz3 hs_nz4 hs_nz5 hs_nz6)
  have hR3 := b1_step_ord_xt_staged hF₀ hF₁ hF₂ hF₃ hR2.2.1 hR1.2.1 hR0.2.1 _ _ _ _ _ (c1a_B0_R3_cond v₁ v₂ v₃ hc1 hc2 hs hv2 hd hha hv_nz1 hs_nz1 hs_nz2 hs_nz3 hs_nz4 hs_nz5 hs_nz6)
  refine finish_xt_chamber ⟨hM0.1, hM0.2.1⟩ ⟨hM1.1, hM1.2.1⟩ ⟨hM2.1, hM2.2.1⟩
    ⟨hM3.1, hM3.2.1⟩ ⟨hM4.1, hM4.2.1⟩ ⟨hM5.1, hM5.2.1⟩
    hL0.1 hL1.1 hL2.1 hL3.1 hR0.1 hR1.1 hR2.1 hR3.1 1 1 0 ?_
  simp only [leftPath, rightPath, step₁₂₃, step₁₂₄, step₁₃₄, step₂₃₄, onTriple, readTriple,
    Function.update_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Fin.isValue, Fin.reduceEq, ↓reduceIte]
  exact pgl2_of_ord_neK hL2.2.1 hR3.2.2.1 1 0 (by dsimp; omega)

set_option linter.unusedVariables false in
private theorem c1a_Bm_lt1_M0_cond {K : Type u} [Field K] [CharZero K]
    (v₁ v₂ v₃ : ℤ) {c₁ c₂ s : K}
    (hc1 : c₁ ≠ 0) (hc2 : c₂ ≠ 0) (hs : s ≠ 0)
    (hv2 : v₂ ≤ -2)
    (hv3 : v₃ ≠ 0)
    (hd : v₃ ≤ v₁)
    (hcmp : v₁ - v₃ < -v₂ - 2)
    (hha : 2 * v₁ - v₂ - v₃ + 1 ≠ 0)
    (hv_nz1 : (v₃ : K) ≠ 0)
    (hv_nz2 : (((2 : K) * (v₁ : K)) - (v₂ : K) - (v₃ : K) + (1 : K)) ≠ 0)
    (hs_nz1 : (((19 : K) * s * (v₁ : K)) - ((19 : K) * s * (v₂ : K)) - ((12 : K) * (v₁ : K)) + ((6 : K) * (v₂ : K)) + ((6 : K) * (v₃ : K)) - (6 : K)) ≠ 0)
    (hs_nz2 : (((36 : K) * s * (v₂ : K)) - ((36 : K) * s * (v₃ : K)) + ((36 : K) * s) - ((19 : K) * (v₃ : K))) ≠ 0)
    (hs_nz3 : (((76 : K) * s) + (81 : K)) ≠ 0)
    (hs_nz4 : (s + (1 : K)) ≠ 0)
    (hs_nz5 : (s - (1 : K)) ≠ 0)
    (hs_nz6 : (s - (2 : K)) ≠ 0)
    (hs_nz7 : (s - (21 : K)) ≠ 0)
    (hs_nz8 : (s - (3 : K)) ≠ 0) :
    XTCondQ (.XL) (-v₂ + v₃ - 1) ((v₁) * 1 + (-v₂)) ⟨4, 1, [((c₁) / (c₂))]⟩ ⟨4, 0, [(c₁) * ((((1 : K)) / (c₂)))]⟩ ∧
    XTCondQ (.XE (.TE 0)) (match (.XL : XTMode) with | .XL => (-v₂ + v₃ - 1) | .XR => (v₁) * 1 + (-v₂) | .XE _ => (-v₂ + v₃ - 1)) ((v₂) * 1 + (-v₂) + (-v₂ + v₃ - 1))
      (xtAddJ (.XL) ⟨4, 1, [((c₁) / (c₂))]⟩ ⟨4, 0, [(c₁) * ((((1 : K)) / (c₂)))]⟩) ⟨4, 0 + 1, [c₂ * ((((1 : K)) / (c₂))) * (((c₁) / (c₂)))]⟩ ∧
    JPDivOK (jpNeg (xtAddJ (.XE (.TE 0)) (xtAddJ (.XL) ⟨4, 1, [((c₁) / (c₂))]⟩ ⟨4, 0, [(c₁) * ((((1 : K)) / (c₂)))]⟩) ⟨4, 0 + 1, [c₂ * ((((1 : K)) / (c₂))) * (((c₁) / (c₂)))]⟩)) ⟨4, 1, [((c₁) / (c₂))]⟩ ⟨4, 0, [(-(2 : K))]⟩ ∧
    JPDivOK (jpMul ⟨4, 0, [(-(2 : K))]⟩ ⟨4, 1, [((c₁) / (c₂))]⟩) ⟨4, 0, [(((1 : K)) / (c₂))]⟩ ⟨4, 1, [(-(2 : K) * c₁)]⟩ := by
  try generalize h__d3 : (((19 : K) * s * (v₁ : K)) - ((19 : K) * s * (v₂ : K)) - ((12 : K) * (v₁ : K)) + ((6 : K) * (v₂ : K)) + ((6 : K) * (v₃ : K)) - (6 : K)) = d__3 at *
  try generalize h__d4 : (((36 : K) * s * (v₂ : K)) - ((36 : K) * s * (v₃ : K)) + ((36 : K) * s) - ((19 : K) * (v₃ : K))) = d__4 at *
  try generalize h__d2 : (((2 : K) * (v₁ : K)) - (v₂ : K) - (v₃ : K) + (1 : K)) = d__2 at *
  try generalize h__d5 : (((76 : K) * s) + (81 : K)) = d__5 at *
  try generalize h__d9 : (s - (21 : K)) = d__9 at *
  try generalize h__d10 : (s - (3 : K)) = d__10 at *
  try generalize h__d6 : (s + (1 : K)) = d__6 at *
  try generalize h__d7 : (s - (1 : K)) = d__7 at *
  try generalize h__d8 : (s - (2 : K)) = d__8 at *
  refine ⟨(by b1_om), ⟨by b1_om, by b1_om, by b1_om, by b1_zto, by b1_nz_goal (div_ne_zero (mul_ne_zero ((by norm_num : (2 : K) ≠ 0)) hc1) (hc2))⟩,
    ⟨by b1_om, by b1_nz_goal (div_ne_zero (hc1) (hc2)), by b1_om, by b1_om, by b1_eq⟩,
    ⟨by b1_om, by b1_nz_goal (div_ne_zero ((by norm_num : (1 : K) ≠ 0)) (hc2)), by b1_om, by b1_om, by b1_eq⟩⟩

set_option linter.unusedVariables false in
private theorem c1a_Bm_lt1_M1_cond {K : Type u} [Field K] [CharZero K]
    (v₁ v₂ v₃ : ℤ) {c₁ c₂ s : K}
    (hc1 : c₁ ≠ 0) (hc2 : c₂ ≠ 0) (hs : s ≠ 0)
    (hv2 : v₂ ≤ -2)
    (hv3 : v₃ ≠ 0)
    (hd : v₃ ≤ v₁)
    (hcmp : v₁ - v₃ < -v₂ - 2)
    (hha : 2 * v₁ - v₂ - v₃ + 1 ≠ 0)
    (hv_nz1 : (v₃ : K) ≠ 0)
    (hv_nz2 : (((2 : K) * (v₁ : K)) - (v₂ : K) - (v₃ : K) + (1 : K)) ≠ 0)
    (hs_nz1 : (((19 : K) * s * (v₁ : K)) - ((19 : K) * s * (v₂ : K)) - ((12 : K) * (v₁ : K)) + ((6 : K) * (v₂ : K)) + ((6 : K) * (v₃ : K)) - (6 : K)) ≠ 0)
    (hs_nz2 : (((36 : K) * s * (v₂ : K)) - ((36 : K) * s * (v₃ : K)) + ((36 : K) * s) - ((19 : K) * (v₃ : K))) ≠ 0)
    (hs_nz3 : (((76 : K) * s) + (81 : K)) ≠ 0)
    (hs_nz4 : (s + (1 : K)) ≠ 0)
    (hs_nz5 : (s - (1 : K)) ≠ 0)
    (hs_nz6 : (s - (2 : K)) ≠ 0)
    (hs_nz7 : (s - (21 : K)) ≠ 0)
    (hs_nz8 : (s - (3 : K)) ≠ 0) :
    XTCondQ (.XL) (-v₂ + v₃ - 1) ((v₁) * 1 + (-v₂)) ⟨4, 1, [((c₁) / (c₂))]⟩ ⟨4, 0, [(c₁) * ((((2 : K)) / (c₂)))]⟩ ∧
    XTCondQ (.XE (.TE 0)) (match (.XL : XTMode) with | .XL => (-v₂ + v₃ - 1) | .XR => (v₁) * 1 + (-v₂) | .XE _ => (-v₂ + v₃ - 1)) ((v₂) * 1 + (-v₂) + (-v₂ + v₃ - 1))
      (xtAddJ (.XL) ⟨4, 1, [((c₁) / (c₂))]⟩ ⟨4, 0, [(c₁) * ((((2 : K)) / (c₂)))]⟩) ⟨4, 0 + 1, [c₂ * ((((2 : K)) / (c₂))) * (((c₁) / (c₂)))]⟩ ∧
    JPDivOK (jpNeg (xtAddJ (.XE (.TE 0)) (xtAddJ (.XL) ⟨4, 1, [((c₁) / (c₂))]⟩ ⟨4, 0, [(c₁) * ((((2 : K)) / (c₂)))]⟩) ⟨4, 0 + 1, [c₂ * ((((2 : K)) / (c₂))) * (((c₁) / (c₂)))]⟩)) ⟨4, 1, [((c₁) / (c₂))]⟩ ⟨4, 0, [(-(3 : K))]⟩ ∧
    JPDivOK (jpMul ⟨4, 0, [(-(3 : K))]⟩ ⟨4, 1, [((c₁) / (c₂))]⟩) ⟨4, 0, [(((2 : K)) / (c₂))]⟩ ⟨4, 1, [(((-(3 : K) * c₁)) / ((2 : K)))]⟩ := by
  try generalize h__d3 : (((19 : K) * s * (v₁ : K)) - ((19 : K) * s * (v₂ : K)) - ((12 : K) * (v₁ : K)) + ((6 : K) * (v₂ : K)) + ((6 : K) * (v₃ : K)) - (6 : K)) = d__3 at *
  try generalize h__d4 : (((36 : K) * s * (v₂ : K)) - ((36 : K) * s * (v₃ : K)) + ((36 : K) * s) - ((19 : K) * (v₃ : K))) = d__4 at *
  try generalize h__d2 : (((2 : K) * (v₁ : K)) - (v₂ : K) - (v₃ : K) + (1 : K)) = d__2 at *
  try generalize h__d5 : (((76 : K) * s) + (81 : K)) = d__5 at *
  try generalize h__d9 : (s - (21 : K)) = d__9 at *
  try generalize h__d10 : (s - (3 : K)) = d__10 at *
  try generalize h__d6 : (s + (1 : K)) = d__6 at *
  try generalize h__d7 : (s - (1 : K)) = d__7 at *
  try generalize h__d8 : (s - (2 : K)) = d__8 at *
  refine ⟨(by b1_om), ⟨by b1_om, by b1_om, by b1_om, by b1_zto, by b1_nz_goal (div_ne_zero (mul_ne_zero ((by norm_num : (3 : K) ≠ 0)) hc1) (hc2))⟩,
    ⟨by b1_om, by b1_nz_goal (div_ne_zero (hc1) (hc2)), by b1_om, by b1_om, by b1_eq⟩,
    ⟨by b1_om, by b1_nz_goal (div_ne_zero ((by norm_num : (2 : K) ≠ 0)) (hc2)), by b1_om, by b1_om, by b1_eq⟩⟩

set_option linter.unusedVariables false in
private theorem c1a_Bm_lt1_M2_cond {K : Type u} [Field K] [CharZero K]
    (v₁ v₂ v₃ : ℤ) {c₁ c₂ s : K}
    (hc1 : c₁ ≠ 0) (hc2 : c₂ ≠ 0) (hs : s ≠ 0)
    (hv2 : v₂ ≤ -2)
    (hv3 : v₃ ≠ 0)
    (hd : v₃ ≤ v₁)
    (hcmp : v₁ - v₃ < -v₂ - 2)
    (hha : 2 * v₁ - v₂ - v₃ + 1 ≠ 0)
    (hv_nz1 : (v₃ : K) ≠ 0)
    (hv_nz2 : (((2 : K) * (v₁ : K)) - (v₂ : K) - (v₃ : K) + (1 : K)) ≠ 0)
    (hs_nz1 : (((19 : K) * s * (v₁ : K)) - ((19 : K) * s * (v₂ : K)) - ((12 : K) * (v₁ : K)) + ((6 : K) * (v₂ : K)) + ((6 : K) * (v₃ : K)) - (6 : K)) ≠ 0)
    (hs_nz2 : (((36 : K) * s * (v₂ : K)) - ((36 : K) * s * (v₃ : K)) + ((36 : K) * s) - ((19 : K) * (v₃ : K))) ≠ 0)
    (hs_nz3 : (((76 : K) * s) + (81 : K)) ≠ 0)
    (hs_nz4 : (s + (1 : K)) ≠ 0)
    (hs_nz5 : (s - (1 : K)) ≠ 0)
    (hs_nz6 : (s - (2 : K)) ≠ 0)
    (hs_nz7 : (s - (21 : K)) ≠ 0)
    (hs_nz8 : (s - (3 : K)) ≠ 0) :
    XTCondQ (.XL) (-v₂ + v₃ - 1) ((v₁) * 1 + (-v₂)) ⟨4, 1, [((((2 : K) * c₁)) / (c₂))]⟩ ⟨4, 0, [(c₁) * ((((1 : K)) / (c₂)))]⟩ ∧
    XTCondQ (.XE (.TE 0)) (match (.XL : XTMode) with | .XL => (-v₂ + v₃ - 1) | .XR => (v₁) * 1 + (-v₂) | .XE _ => (-v₂ + v₃ - 1)) ((v₂) * 1 + (-v₂) + (-v₂ + v₃ - 1))
      (xtAddJ (.XL) ⟨4, 1, [((((2 : K) * c₁)) / (c₂))]⟩ ⟨4, 0, [(c₁) * ((((1 : K)) / (c₂)))]⟩) ⟨4, 0 + 1, [c₂ * ((((1 : K)) / (c₂))) * (((((2 : K) * c₁)) / (c₂)))]⟩ ∧
    JPDivOK (jpNeg (xtAddJ (.XE (.TE 0)) (xtAddJ (.XL) ⟨4, 1, [((((2 : K) * c₁)) / (c₂))]⟩ ⟨4, 0, [(c₁) * ((((1 : K)) / (c₂)))]⟩) ⟨4, 0 + 1, [c₂ * ((((1 : K)) / (c₂))) * (((((2 : K) * c₁)) / (c₂)))]⟩)) ⟨4, 1, [((((2 : K) * c₁)) / (c₂))]⟩ ⟨4, 0, [(-(2 : K))]⟩ ∧
    JPDivOK (jpMul ⟨4, 0, [(-(2 : K))]⟩ ⟨4, 1, [((((2 : K) * c₁)) / (c₂))]⟩) ⟨4, 0, [(((1 : K)) / (c₂))]⟩ ⟨4, 1, [(-(4 : K) * c₁)]⟩ := by
  try generalize h__d3 : (((19 : K) * s * (v₁ : K)) - ((19 : K) * s * (v₂ : K)) - ((12 : K) * (v₁ : K)) + ((6 : K) * (v₂ : K)) + ((6 : K) * (v₃ : K)) - (6 : K)) = d__3 at *
  try generalize h__d4 : (((36 : K) * s * (v₂ : K)) - ((36 : K) * s * (v₃ : K)) + ((36 : K) * s) - ((19 : K) * (v₃ : K))) = d__4 at *
  try generalize h__d2 : (((2 : K) * (v₁ : K)) - (v₂ : K) - (v₃ : K) + (1 : K)) = d__2 at *
  try generalize h__d5 : (((76 : K) * s) + (81 : K)) = d__5 at *
  try generalize h__d9 : (s - (21 : K)) = d__9 at *
  try generalize h__d10 : (s - (3 : K)) = d__10 at *
  try generalize h__d6 : (s + (1 : K)) = d__6 at *
  try generalize h__d7 : (s - (1 : K)) = d__7 at *
  try generalize h__d8 : (s - (2 : K)) = d__8 at *
  refine ⟨(by b1_om), ⟨by b1_om, by b1_om, by b1_om, by b1_zto, by b1_nz_goal (div_ne_zero (mul_ne_zero ((by norm_num : (4 : K) ≠ 0)) hc1) (hc2))⟩,
    ⟨by b1_om, by b1_nz_goal (div_ne_zero ((by have h_fac : ((2 : K) * c₁) = (2 : K) * c₁ := (by ring); rw [h_fac]; exact mul_ne_zero ((by norm_num : (2 : K) ≠ 0)) hc1 : ((2 : K) * c₁) ≠ 0)) (hc2)), by b1_om, by b1_om, by b1_eq⟩,
    ⟨by b1_om, by b1_nz_goal (div_ne_zero ((by norm_num : (1 : K) ≠ 0)) (hc2)), by b1_om, by b1_om, by b1_eq⟩⟩

set_option linter.unusedVariables false in
private theorem c1a_Bm_lt1_M3_cond {K : Type u} [Field K] [CharZero K]
    (v₁ v₂ v₃ : ℤ) {c₁ c₂ s : K}
    (hc1 : c₁ ≠ 0) (hc2 : c₂ ≠ 0) (hs : s ≠ 0)
    (hv2 : v₂ ≤ -2)
    (hv3 : v₃ ≠ 0)
    (hd : v₃ ≤ v₁)
    (hcmp : v₁ - v₃ < -v₂ - 2)
    (hha : 2 * v₁ - v₂ - v₃ + 1 ≠ 0)
    (hv_nz1 : (v₃ : K) ≠ 0)
    (hv_nz2 : (((2 : K) * (v₁ : K)) - (v₂ : K) - (v₃ : K) + (1 : K)) ≠ 0)
    (hs_nz1 : (((19 : K) * s * (v₁ : K)) - ((19 : K) * s * (v₂ : K)) - ((12 : K) * (v₁ : K)) + ((6 : K) * (v₂ : K)) + ((6 : K) * (v₃ : K)) - (6 : K)) ≠ 0)
    (hs_nz2 : (((36 : K) * s * (v₂ : K)) - ((36 : K) * s * (v₃ : K)) + ((36 : K) * s) - ((19 : K) * (v₃ : K))) ≠ 0)
    (hs_nz3 : (((76 : K) * s) + (81 : K)) ≠ 0)
    (hs_nz4 : (s + (1 : K)) ≠ 0)
    (hs_nz5 : (s - (1 : K)) ≠ 0)
    (hs_nz6 : (s - (2 : K)) ≠ 0)
    (hs_nz7 : (s - (21 : K)) ≠ 0)
    (hs_nz8 : (s - (3 : K)) ≠ 0) :
    XTCondQ (.XL) (-v₂ + v₃ - 1) ((v₁) * 1 + (-v₂)) ⟨4, 1, [((c₁) / (c₂))]⟩ ⟨4, 0, [(c₁) * ((((3 : K)) / (c₂)))]⟩ ∧
    XTCondQ (.XE (.TE 0)) (match (.XL : XTMode) with | .XL => (-v₂ + v₃ - 1) | .XR => (v₁) * 1 + (-v₂) | .XE _ => (-v₂ + v₃ - 1)) ((v₂) * 1 + (-v₂) + (-v₂ + v₃ - 1))
      (xtAddJ (.XL) ⟨4, 1, [((c₁) / (c₂))]⟩ ⟨4, 0, [(c₁) * ((((3 : K)) / (c₂)))]⟩) ⟨4, 0 + 1, [c₂ * ((((3 : K)) / (c₂))) * (((c₁) / (c₂)))]⟩ ∧
    JPDivOK (jpNeg (xtAddJ (.XE (.TE 0)) (xtAddJ (.XL) ⟨4, 1, [((c₁) / (c₂))]⟩ ⟨4, 0, [(c₁) * ((((3 : K)) / (c₂)))]⟩) ⟨4, 0 + 1, [c₂ * ((((3 : K)) / (c₂))) * (((c₁) / (c₂)))]⟩)) ⟨4, 1, [((c₁) / (c₂))]⟩ ⟨4, 0, [(-(4 : K))]⟩ ∧
    JPDivOK (jpMul ⟨4, 0, [(-(4 : K))]⟩ ⟨4, 1, [((c₁) / (c₂))]⟩) ⟨4, 0, [(((3 : K)) / (c₂))]⟩ ⟨4, 1, [(((-(4 : K) * c₁)) / ((3 : K)))]⟩ := by
  try generalize h__d3 : (((19 : K) * s * (v₁ : K)) - ((19 : K) * s * (v₂ : K)) - ((12 : K) * (v₁ : K)) + ((6 : K) * (v₂ : K)) + ((6 : K) * (v₃ : K)) - (6 : K)) = d__3 at *
  try generalize h__d4 : (((36 : K) * s * (v₂ : K)) - ((36 : K) * s * (v₃ : K)) + ((36 : K) * s) - ((19 : K) * (v₃ : K))) = d__4 at *
  try generalize h__d2 : (((2 : K) * (v₁ : K)) - (v₂ : K) - (v₃ : K) + (1 : K)) = d__2 at *
  try generalize h__d5 : (((76 : K) * s) + (81 : K)) = d__5 at *
  try generalize h__d9 : (s - (21 : K)) = d__9 at *
  try generalize h__d10 : (s - (3 : K)) = d__10 at *
  try generalize h__d6 : (s + (1 : K)) = d__6 at *
  try generalize h__d7 : (s - (1 : K)) = d__7 at *
  try generalize h__d8 : (s - (2 : K)) = d__8 at *
  refine ⟨(by b1_om), ⟨by b1_om, by b1_om, by b1_om, by b1_zto, by b1_nz_goal (div_ne_zero (mul_ne_zero ((by norm_num : (4 : K) ≠ 0)) hc1) (hc2))⟩,
    ⟨by b1_om, by b1_nz_goal (div_ne_zero (hc1) (hc2)), by b1_om, by b1_om, by b1_eq⟩,
    ⟨by b1_om, by b1_nz_goal (div_ne_zero ((by norm_num : (3 : K) ≠ 0)) (hc2)), by b1_om, by b1_om, by b1_eq⟩⟩

set_option linter.unusedVariables false in
private theorem c1a_Bm_lt1_M4_cond {K : Type u} [Field K] [CharZero K]
    (v₁ v₂ v₃ : ℤ) {c₁ c₂ s : K}
    (hc1 : c₁ ≠ 0) (hc2 : c₂ ≠ 0) (hs : s ≠ 0)
    (hv2 : v₂ ≤ -2)
    (hv3 : v₃ ≠ 0)
    (hd : v₃ ≤ v₁)
    (hcmp : v₁ - v₃ < -v₂ - 2)
    (hha : 2 * v₁ - v₂ - v₃ + 1 ≠ 0)
    (hv_nz1 : (v₃ : K) ≠ 0)
    (hv_nz2 : (((2 : K) * (v₁ : K)) - (v₂ : K) - (v₃ : K) + (1 : K)) ≠ 0)
    (hs_nz1 : (((19 : K) * s * (v₁ : K)) - ((19 : K) * s * (v₂ : K)) - ((12 : K) * (v₁ : K)) + ((6 : K) * (v₂ : K)) + ((6 : K) * (v₃ : K)) - (6 : K)) ≠ 0)
    (hs_nz2 : (((36 : K) * s * (v₂ : K)) - ((36 : K) * s * (v₃ : K)) + ((36 : K) * s) - ((19 : K) * (v₃ : K))) ≠ 0)
    (hs_nz3 : (((76 : K) * s) + (81 : K)) ≠ 0)
    (hs_nz4 : (s + (1 : K)) ≠ 0)
    (hs_nz5 : (s - (1 : K)) ≠ 0)
    (hs_nz6 : (s - (2 : K)) ≠ 0)
    (hs_nz7 : (s - (21 : K)) ≠ 0)
    (hs_nz8 : (s - (3 : K)) ≠ 0) :
    XTCondQ (.XL) (-v₂ + v₃ - 1) ((v₁) * 1 + (-v₂)) ⟨4, 1, [((((3 : K) * c₁)) / (c₂))]⟩ ⟨4, 0, [(c₁) * ((((1 : K)) / (c₂)))]⟩ ∧
    XTCondQ (.XE (.TE 0)) (match (.XL : XTMode) with | .XL => (-v₂ + v₃ - 1) | .XR => (v₁) * 1 + (-v₂) | .XE _ => (-v₂ + v₃ - 1)) ((v₂) * 1 + (-v₂) + (-v₂ + v₃ - 1))
      (xtAddJ (.XL) ⟨4, 1, [((((3 : K) * c₁)) / (c₂))]⟩ ⟨4, 0, [(c₁) * ((((1 : K)) / (c₂)))]⟩) ⟨4, 0 + 1, [c₂ * ((((1 : K)) / (c₂))) * (((((3 : K) * c₁)) / (c₂)))]⟩ ∧
    JPDivOK (jpNeg (xtAddJ (.XE (.TE 0)) (xtAddJ (.XL) ⟨4, 1, [((((3 : K) * c₁)) / (c₂))]⟩ ⟨4, 0, [(c₁) * ((((1 : K)) / (c₂)))]⟩) ⟨4, 0 + 1, [c₂ * ((((1 : K)) / (c₂))) * (((((3 : K) * c₁)) / (c₂)))]⟩)) ⟨4, 1, [((((3 : K) * c₁)) / (c₂))]⟩ ⟨4, 0, [(-(2 : K))]⟩ ∧
    JPDivOK (jpMul ⟨4, 0, [(-(2 : K))]⟩ ⟨4, 1, [((((3 : K) * c₁)) / (c₂))]⟩) ⟨4, 0, [(((1 : K)) / (c₂))]⟩ ⟨4, 1, [(-(6 : K) * c₁)]⟩ := by
  try generalize h__d3 : (((19 : K) * s * (v₁ : K)) - ((19 : K) * s * (v₂ : K)) - ((12 : K) * (v₁ : K)) + ((6 : K) * (v₂ : K)) + ((6 : K) * (v₃ : K)) - (6 : K)) = d__3 at *
  try generalize h__d4 : (((36 : K) * s * (v₂ : K)) - ((36 : K) * s * (v₃ : K)) + ((36 : K) * s) - ((19 : K) * (v₃ : K))) = d__4 at *
  try generalize h__d2 : (((2 : K) * (v₁ : K)) - (v₂ : K) - (v₃ : K) + (1 : K)) = d__2 at *
  try generalize h__d5 : (((76 : K) * s) + (81 : K)) = d__5 at *
  try generalize h__d9 : (s - (21 : K)) = d__9 at *
  try generalize h__d10 : (s - (3 : K)) = d__10 at *
  try generalize h__d6 : (s + (1 : K)) = d__6 at *
  try generalize h__d7 : (s - (1 : K)) = d__7 at *
  try generalize h__d8 : (s - (2 : K)) = d__8 at *
  refine ⟨(by b1_om), ⟨by b1_om, by b1_om, by b1_om, by b1_zto, by b1_nz_goal (div_ne_zero (mul_ne_zero ((by norm_num : (6 : K) ≠ 0)) hc1) (hc2))⟩,
    ⟨by b1_om, by b1_nz_goal (div_ne_zero ((by have h_fac : ((3 : K) * c₁) = (3 : K) * c₁ := (by ring); rw [h_fac]; exact mul_ne_zero ((by norm_num : (3 : K) ≠ 0)) hc1 : ((3 : K) * c₁) ≠ 0)) (hc2)), by b1_om, by b1_om, by b1_eq⟩,
    ⟨by b1_om, by b1_nz_goal (div_ne_zero ((by norm_num : (1 : K) ≠ 0)) (hc2)), by b1_om, by b1_om, by b1_eq⟩⟩

set_option linter.unusedVariables false in
private theorem c1a_Bm_lt1_M5_cond {K : Type u} [Field K] [CharZero K]
    (v₁ v₂ v₃ : ℤ) {c₁ c₂ s : K}
    (hc1 : c₁ ≠ 0) (hc2 : c₂ ≠ 0) (hs : s ≠ 0)
    (hv2 : v₂ ≤ -2)
    (hv3 : v₃ ≠ 0)
    (hd : v₃ ≤ v₁)
    (hcmp : v₁ - v₃ < -v₂ - 2)
    (hha : 2 * v₁ - v₂ - v₃ + 1 ≠ 0)
    (hv_nz1 : (v₃ : K) ≠ 0)
    (hv_nz2 : (((2 : K) * (v₁ : K)) - (v₂ : K) - (v₃ : K) + (1 : K)) ≠ 0)
    (hs_nz1 : (((19 : K) * s * (v₁ : K)) - ((19 : K) * s * (v₂ : K)) - ((12 : K) * (v₁ : K)) + ((6 : K) * (v₂ : K)) + ((6 : K) * (v₃ : K)) - (6 : K)) ≠ 0)
    (hs_nz2 : (((36 : K) * s * (v₂ : K)) - ((36 : K) * s * (v₃ : K)) + ((36 : K) * s) - ((19 : K) * (v₃ : K))) ≠ 0)
    (hs_nz3 : (((76 : K) * s) + (81 : K)) ≠ 0)
    (hs_nz4 : (s + (1 : K)) ≠ 0)
    (hs_nz5 : (s - (1 : K)) ≠ 0)
    (hs_nz6 : (s - (2 : K)) ≠ 0)
    (hs_nz7 : (s - (21 : K)) ≠ 0)
    (hs_nz8 : (s - (3 : K)) ≠ 0) :
    XTCondQ (.XL) (-v₂ + v₃ - 1) ((v₁) * 1 + (-v₂)) ⟨4, 1, [((((3 : K) * c₁)) / (c₂))]⟩ ⟨4, 0, [(c₁) * (((s) / (c₂)))]⟩ ∧
    XTCondQ (.XE (.TE 0)) (match (.XL : XTMode) with | .XL => (-v₂ + v₃ - 1) | .XR => (v₁) * 1 + (-v₂) | .XE _ => (-v₂ + v₃ - 1)) ((v₂) * 1 + (-v₂) + (-v₂ + v₃ - 1))
      (xtAddJ (.XL) ⟨4, 1, [((((3 : K) * c₁)) / (c₂))]⟩ ⟨4, 0, [(c₁) * (((s) / (c₂)))]⟩) ⟨4, 0 + 1, [c₂ * (((s) / (c₂))) * (((((3 : K) * c₁)) / (c₂)))]⟩ ∧
    JPDivOK (jpNeg (xtAddJ (.XE (.TE 0)) (xtAddJ (.XL) ⟨4, 1, [((((3 : K) * c₁)) / (c₂))]⟩ ⟨4, 0, [(c₁) * (((s) / (c₂)))]⟩) ⟨4, 0 + 1, [c₂ * (((s) / (c₂))) * (((((3 : K) * c₁)) / (c₂)))]⟩)) ⟨4, 1, [((((3 : K) * c₁)) / (c₂))]⟩ ⟨4, 0, [(-s - (1 : K))]⟩ ∧
    JPDivOK (jpMul ⟨4, 0, [(-s - (1 : K))]⟩ ⟨4, 1, [((((3 : K) * c₁)) / (c₂))]⟩) ⟨4, 0, [((s) / (c₂))]⟩ ⟨4, 1, [(((-(3 : K) * c₁ * s - (3 : K) * c₁)) / (s))]⟩ := by
  try generalize h__d3 : (((19 : K) * s * (v₁ : K)) - ((19 : K) * s * (v₂ : K)) - ((12 : K) * (v₁ : K)) + ((6 : K) * (v₂ : K)) + ((6 : K) * (v₃ : K)) - (6 : K)) = d__3 at *
  try generalize h__d4 : (((36 : K) * s * (v₂ : K)) - ((36 : K) * s * (v₃ : K)) + ((36 : K) * s) - ((19 : K) * (v₃ : K))) = d__4 at *
  try generalize h__d2 : (((2 : K) * (v₁ : K)) - (v₂ : K) - (v₃ : K) + (1 : K)) = d__2 at *
  try generalize h__d5 : (((76 : K) * s) + (81 : K)) = d__5 at *
  try generalize h__d9 : (s - (21 : K)) = d__9 at *
  try generalize h__d10 : (s - (3 : K)) = d__10 at *
  try generalize h__d6 : (s + (1 : K)) = d__6 at *
  try generalize h__d7 : (s - (1 : K)) = d__7 at *
  try generalize h__d8 : (s - (2 : K)) = d__8 at *
  refine ⟨(by b1_om), ⟨by b1_om, by b1_om, by b1_om, by b1_zto, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (3 : K) ≠ 0)) hc1) hs_nz4) (hc2))⟩,
    ⟨by b1_om, by b1_nz_goal (div_ne_zero ((by have h_fac : ((3 : K) * c₁) = (3 : K) * c₁ := (by ring); rw [h_fac]; exact mul_ne_zero ((by norm_num : (3 : K) ≠ 0)) hc1 : ((3 : K) * c₁) ≠ 0)) (hc2)), by b1_om, by b1_om, by b1_eq⟩,
    ⟨by b1_om, by b1_nz_goal (div_ne_zero (hs) (hc2)), by b1_om, by b1_om, by b1_eq⟩⟩

set_option linter.unusedVariables false in
set_option maxHeartbeats 6000000 in
private theorem c1a_Bm_lt1_L0_cond {K : Type u} [Field K] [CharZero K]
    (v₁ v₂ v₃ : ℤ) {c₁ c₂ s : K}
    (hc1 : c₁ ≠ 0) (hc2 : c₂ ≠ 0) (hs : s ≠ 0)
    (hv2 : v₂ ≤ -2)
    (hv3 : v₃ ≠ 0)
    (hd : v₃ ≤ v₁)
    (hcmp : v₁ - v₃ < -v₂ - 2)
    (hha : 2 * v₁ - v₂ - v₃ + 1 ≠ 0)
    (hv_nz1 : (v₃ : K) ≠ 0)
    (hv_nz2 : (((2 : K) * (v₁ : K)) - (v₂ : K) - (v₃ : K) + (1 : K)) ≠ 0)
    (hs_nz1 : (((19 : K) * s * (v₁ : K)) - ((19 : K) * s * (v₂ : K)) - ((12 : K) * (v₁ : K)) + ((6 : K) * (v₂ : K)) + ((6 : K) * (v₃ : K)) - (6 : K)) ≠ 0)
    (hs_nz2 : (((36 : K) * s * (v₂ : K)) - ((36 : K) * s * (v₃ : K)) + ((36 : K) * s) - ((19 : K) * (v₃ : K))) ≠ 0)
    (hs_nz3 : (((76 : K) * s) + (81 : K)) ≠ 0)
    (hs_nz4 : (s + (1 : K)) ≠ 0)
    (hs_nz5 : (s - (1 : K)) ≠ 0)
    (hs_nz6 : (s - (2 : K)) ≠ 0)
    (hs_nz7 : (s - (21 : K)) ≠ 0)
    (hs_nz8 : (s - (3 : K)) ≠ 0) :
    B1StepStgCond ⟨.XE (.TL), .XR, .XE (.TL), .XL, .XL, .XE (.TR), .XL, .XE (.TE 0), .XL, .XL, .XL, .XR, .XR, .XE (.TE 0), .XL, .XE (.TE 0)⟩ (v₁) (v₂) (v₃) (c₁) c₂
      ⟨(-v₃), 0, (-v₂), (-v₂ + v₃ - 1)⟩ ⟨(-v₃), 0, (-v₂), (-v₂ + v₃ - 1)⟩ ⟨(-v₃), 0, (-v₂), (-v₂ + v₃ - 1)⟩
      ⟨⟨4, 0, [(-(2 : K))]⟩, ⟨4, 1, [(-(2 : K) * c₁)]⟩, ⟨4, 0, [(((1 : K)) / (c₂))]⟩, ⟨4, 1, [((c₁) / (c₂))]⟩⟩
      ⟨⟨4, 0, [(-(3 : K))]⟩, ⟨4, 1, [(((-(3 : K) * c₁)) / ((2 : K)))]⟩, ⟨4, 0, [(((2 : K)) / (c₂))]⟩, ⟨4, 1, [((c₁) / (c₂))]⟩⟩
      ⟨⟨4, 0, [(-(2 : K))]⟩, ⟨4, 1, [(-(4 : K) * c₁)]⟩, ⟨4, 0, [(((1 : K)) / (c₂))]⟩, ⟨4, 1, [((((2 : K) * c₁)) / (c₂))]⟩⟩
      ⟨(-v₃), (v₁ - v₃ + 1), (-v₂), (v₁ - v₂)⟩ ⟨(-v₃), (v₁ + v₂ - v₃ + 2), (-2 * v₂ - 1), (v₁ - v₂)⟩ ⟨(-v₁ - 1), (-v₁ + v₃ - 1), (-v₁ - v₂ + v₃ - 1), (-v₁ - v₂ + 2 * v₃ - 2)⟩
      ⟨⟨4, 1, [(((-(2 : K) * c₁)) / (c₂))]⟩,
       ⟨4, 1, [(((-(3 : K) * c₁)) / (c₂))]⟩,
       ⟨4, 1, [(((-(4 : K) * c₁)) / (c₂))]⟩,
       ⟨4, 0, [(6 : K)]⟩,
       ⟨4, 0, [(((-(2 : K))) / (c₂)), ((((16 : K) * c₁)) / (c₂))]⟩,
       ⟨4, 1, [(((-(8 : K) * c₁)) / (c₂ * c₂))]⟩,
       ⟨4, 1, [((c₁) / (c₂ * c₂)), (((-(8 : K) * c₁ * c₁)) / (c₂ * c₂))]⟩,
       ⟨4, 2, [((((2 : K) * c₁ * c₁)) / (c₂ * c₂))]⟩,
       ⟨4, 1, [(((-(12 : K) * c₁)) / (c₂))]⟩,
       ⟨4, 3, [(((-(4 : K) * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂))]⟩,
       ⟨4, 3, [((((12 : K) * c₁ * c₁ * c₁)) / (c₂ * c₂))]⟩,
       ⟨4, 2, [(((-(24 : K) * c₁ * c₁)) / (c₂))]⟩,
       ⟨4, 2, [(((-(3 : K) * c₁ * c₁)) / (c₂)), (((-(24 : K) * c₁ * c₁ * c₁)) / (c₂))]⟩,
       ⟨4, 3, [(((-(24 : K) * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂))]⟩,
       ⟨4, 1, [((6 : K) * c₁)]⟩,
       ⟨4, 1, [(((-(2 : K) * c₁)) / (c₂))]⟩,
       ⟨4, -1, [(((-c₂ * c₂)) / ((8 : K) * c₁)), (-c₂ * c₂)]⟩,
       ⟨4, 1, [((2 : K) * c₁)]⟩,
       ⟨4, 0, [(1 : K), (-(8 : K) * c₁)]⟩,
       ⟨4, 0, [(1 : K), ((8 : K) * c₁)]⟩,
       ⟨4, 0, [(1 : K), (-(8 : K) * c₁)]⟩,
       ⟨4, 0, [c₁, (-(8 : K) * (v₁ : K) * c₁ * c₁), ((32 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ - (32 : K) * (v₁ : K) * c₁ * c₁ * c₁), (((-(256 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ + (768 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ - (512 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁)) / ((3 : K)))]⟩,
       ⟨4, 0, [c₂, (-(8 : K) * (v₂ : K) * c₁ * c₂), ((32 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₂ - (32 : K) * (v₂ : K) * c₁ * c₁ * c₂), (((-(256 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂ + (768 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂ - (512 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂)) / ((3 : K)))]⟩,
       ⟨4, 0, [(1 : K), (-(8 : K) * (v₃ : K) * c₁), ((32 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ - (32 : K) * (v₃ : K) * c₁ * c₁), (((-(256 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ + (768 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ - (512 : K) * (v₃ : K) * c₁ * c₁ * c₁)) / ((3 : K)))]⟩,
       ⟨1, 0, [c₁]⟩,
       ⟨1, 0, [c₂]⟩,
       ⟨4, 0, [(1 : K), ((8 : K) * (v₃ : K) * c₁), ((32 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ - (32 : K) * (v₃ : K) * c₁ * c₁), ((((256 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ - (768 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ + (512 : K) * (v₃ : K) * c₁ * c₁ * c₁)) / ((3 : K)))]⟩,
       ⟨1, 0, [c₁]⟩,
       ⟨4, 0, [c₂, (-(8 : K) * (v₂ : K) * c₁ * c₂), ((32 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₂ - (32 : K) * (v₂ : K) * c₁ * c₁ * c₂), (((-(256 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂ + (768 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂ - (512 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂)) / ((3 : K)))]⟩,
       ⟨4, 0, [(1 : K), (-(8 : K) * (v₃ : K) * c₁), ((32 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ - (32 : K) * (v₃ : K) * c₁ * c₁), (((-(256 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ + (768 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ - (512 : K) * (v₃ : K) * c₁ * c₁ * c₁)) / ((3 : K)))]⟩,
       ⟨4, 0, [(((-(2 : K) * c₁)) / (c₂)), ((((16 : K) * (v₁ : K) * c₁ * c₁ + (16 : K) * c₁ * c₁)) / (c₂)), (((-(64 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ - (64 : K) * (v₁ : K) * c₁ * c₁ * c₁)) / (c₂)), ((((512 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ - (512 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁)) / ((3 : K) * c₂))]⟩,
       ⟨4, 0, [(4 : K), ((16 : K) * (v₂ : K) * c₁ - (48 : K) * (v₃ : K) * c₁ + (16 : K) * c₁), (-(64 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ - (64 : K) * (v₂ : K) * c₁ * c₁ + (192 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ - (192 : K) * (v₃ : K) * c₁ * c₁), ((((512 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ - (512 : K) * (v₂ : K) * c₁ * c₁ * c₁ - (1536 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ + (4608 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ - (3072 : K) * (v₃ : K) * c₁ * c₁ * c₁)) / ((3 : K)))]⟩,
       ⟨4, 1, [((((8 : K) * c₁)) / (c₂)), ((((32 : K) * (v₂ : K) * c₁ * c₁ - (96 : K) * (v₃ : K) * c₁ * c₁ + (32 : K) * c₁ * c₁)) / (c₂)), (((-(128 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ - (128 : K) * (v₂ : K) * c₁ * c₁ * c₁ + (384 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ - (384 : K) * (v₃ : K) * c₁ * c₁ * c₁)) / (c₂)), ((((1024 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (1024 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (3072 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ + (9216 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ - (6144 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁)) / ((3 : K) * c₂))]⟩,
       ⟨1, 1, [(((-(8 : K) * c₁ * c₁)) / (c₂ * c₂))]⟩,
       ⟨4, 0, [(1 : K)]⟩,
       ⟨4, 2, [((((2 : K) * c₁ * c₁)) / (c₂ * c₂)), (((-(16 : K) * (v₃ : K) * c₁ * c₁ * c₁)) / (c₂ * c₂)), ((((64 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ - (64 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂)), (((-(512 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (1536 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (1024 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / ((3 : K) * c₂ * c₂))]⟩,
       ⟨4, 3, [((((2 : K) * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂)), (((-(16 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (16 : K) * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂)), ((((64 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (64 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂)), (((-(512 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (512 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / ((3 : K) * c₂ * c₂ * c₂))]⟩,
       ⟨1, 2, [((((2 : K) * c₁ * c₁)) / (c₂ * c₂))]⟩,
       ⟨4, 3, [(((-(2 : K) * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂)), ((((16 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (16 : K) * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂)), (((-(64 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (64 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂)), ((((512 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (512 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / ((3 : K) * c₂ * c₂ * c₂))]⟩,
       ⟨4, 3, [(((-(4 : K) * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂ * c₂)), ((((32 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (32 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (32 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (64 : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂ * c₂)), (((-(128 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (256 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (256 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (384 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (128 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (256 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (384 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (128 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (640 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (256 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂ * c₂)), ((((1024 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (3072 : K) * (v₁ : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (3072 : K) * (v₁ : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (3072 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (3072 : K) * (v₁ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (6144 : K) * (v₁ : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (6144 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (3072 : K) * (v₁ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (12288 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (2048 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (1024 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (3072 : K) * (v₂ : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (3072 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (3072 : K) * (v₂ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (12288 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (2048 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (1024 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (9216 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (14336 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / ((3 : K) * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨4, 3, [(((-(4 : K) * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂ * c₂)), ((((32 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (32 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (64 : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂ * c₂)), (((-(128 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (256 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (384 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (128 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (384 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (256 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂ * c₂)), ((((1024 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (3072 : K) * (v₁ : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (3072 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (3072 : K) * (v₁ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (6144 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (2048 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (1024 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (3072 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (2048 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / ((3 : K) * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨4, 4, [(((-(12 : K) * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂ * c₂)), ((((32 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (64 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (32 : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂ * c₂)), ((((384 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (1024 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (896 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (256 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (256 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (512 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂ * c₂)), (((-(11264 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (24576 : K) * (v₂ : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (24576 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (12288 : K) * (v₂ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (12288 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (13312 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (2048 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (18432 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (8192 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / ((3 : K) * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨4, 3, [(((-(4 : K) * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂)), ((((32 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂)), (((-(128 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (128 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂)), ((((1024 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (3072 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (2048 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / ((3 : K) * c₂ * c₂ * c₂))]⟩,
       ⟨4, 3, [((((12 : K) * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂)), ((((64 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (160 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ + (64 : K) * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂)), (((-(256 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (256 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (640 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (1664 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂)), ((((2048 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (12288 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (2048 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (5120 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (52224 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (22528 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / ((3 : K) * c₂ * c₂ * c₂))]⟩,
       ⟨4, 0, [(-(1 : K)), ((8 : K) * (v₃ : K) * c₁), (-(32 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ - (32 : K) * (v₃ : K) * c₁ * c₁), ((((256 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ + (768 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ + (512 : K) * (v₃ : K) * c₁ * c₁ * c₁)) / ((3 : K)))]⟩,
       ⟨4, 1, [(-(3 : K)), (-(24 : K) * (v₁ : K) * c₁ - (16 : K) * (v₂ : K) * c₁ + (40 : K) * (v₃ : K) * c₁ - (40 : K) * c₁), (-(96 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ - (128 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ + (320 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ - (416 : K) * (v₁ : K) * c₁ * c₁ + (64 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ - (64 : K) * (v₂ : K) * c₁ * c₁ - (160 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ + (544 : K) * (v₃ : K) * c₁ * c₁ - (320 : K) * c₁ * c₁), (((-(768 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ - (1536 : K) * (v₁ : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ + (3840 : K) * (v₁ : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ - (6144 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ + (1536 : K) * (v₁ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ - (3072 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ - (3840 : K) * (v₁ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ + (16896 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ - (13056 : K) * (v₁ : K) * c₁ * c₁ * c₁ - (512 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ + (1536 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ - (1024 : K) * (v₂ : K) * c₁ * c₁ * c₁ + (1280 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ - (9216 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ + (15616 : K) * (v₃ : K) * c₁ * c₁ * c₁ - (7680 : K) * c₁ * c₁ * c₁)) / ((3 : K)))]⟩,
       ⟨4, 0, [((((3 : K) * c₂)) / (c₁)), ((24 : K) * (v₁ : K) * c₂ + (40 : K) * (v₂ : K) * c₂ - (64 : K) * (v₃ : K) * c₂ + (64 : K) * c₂), ((96 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₂ + (320 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₂ - (512 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₂ + (608 : K) * (v₁ : K) * c₁ * c₂ + (160 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₂ - (640 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₂ + (800 : K) * (v₂ : K) * c₁ * c₂ + (576 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₂ - (1472 : K) * (v₃ : K) * c₁ * c₂ + (832 : K) * c₁ * c₂), ((((768 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₂ + (3840 : K) * (v₁ : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₂ - (6144 : K) * (v₁ : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₂ + (8448 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₂ + (3840 : K) * (v₁ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₂ - (15360 : K) * (v₁ : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₂ + (23040 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₂ + (13824 : K) * (v₁ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₂ - (41472 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₂ + (27648 : K) * (v₁ : K) * c₁ * c₁ * c₂ + (1280 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₂ - (7680 : K) * (v₂ : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₂ + (11520 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₂ + (15360 : K) * (v₂ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₂ - (47616 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₂ + (33280 : K) * (v₂ : K) * c₁ * c₁ * c₂ - (9728 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₂ + (46080 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₂ - (64000 : K) * (v₃ : K) * c₁ * c₁ * c₂ + (27648 : K) * c₁ * c₁ * c₂)) / ((3 : K)))]⟩,
       ⟨4, 0, [(-(1 : K)), (-(8 : K) * (v₃ : K) * c₁), (-(32 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ + (32 : K) * (v₃ : K) * c₁ * c₁), (((-(256 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ + (768 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ - (512 : K) * (v₃ : K) * c₁ * c₁ * c₁)) / ((3 : K)))]⟩,
       ⟨4, -1, [(((-(1 : K))) / ((3 : K))), ((((24 : K) * (v₁ : K) * c₁ + (16 : K) * (v₂ : K) * c₁ - (40 : K) * (v₃ : K) * c₁ + (40 : K) * c₁)) / ((9 : K))), (((-(288 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ - (384 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ + (960 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ - (672 : K) * (v₁ : K) * c₁ * c₁ - (448 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ + (1280 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ - (1088 : K) * (v₂ : K) * c₁ * c₁ - (1120 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ + (1568 : K) * (v₃ : K) * c₁ * c₁ - (640 : K) * c₁ * c₁)) / ((27 : K))), ((((2304 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ + (4608 : K) * (v₁ : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ - (11520 : K) * (v₁ : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ + (4608 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ + (10752 : K) * (v₁ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ - (30720 : K) * (v₁ : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ + (21504 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ + (26880 : K) * (v₁ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ - (26112 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ + (8448 : K) * (v₁ : K) * c₁ * c₁ * c₁ + (11776 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ - (46080 : K) * (v₂ : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ + (35328 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ + (61440 : K) * (v₂ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ - (86016 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ + (33792 : K) * (v₂ : K) * c₁ * c₁ * c₁ - (29440 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ + (50688 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ - (31488 : K) * (v₃ : K) * c₁ * c₁ * c₁ + (10240 : K) * c₁ * c₁ * c₁)) / ((81 : K)))]⟩,
       ⟨4, 0, [((c₁) / ((3 : K) * c₂)), (((-(24 : K) * (v₁ : K) * c₁ * c₁ - (40 : K) * (v₂ : K) * c₁ * c₁ + (64 : K) * (v₃ : K) * c₁ * c₁ - (64 : K) * c₁ * c₁)) / ((9 : K) * c₂)), ((((288 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ + (960 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ - (1536 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ + (1248 : K) * (v₁ : K) * c₁ * c₁ * c₁ + (1120 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ - (3200 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ + (2720 : K) * (v₂ : K) * c₁ * c₁ * c₁ + (2368 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ - (3776 : K) * (v₃ : K) * c₁ * c₁ * c₁ + (1600 : K) * c₁ * c₁ * c₁)) / ((27 : K) * c₂)), (((-(2304 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ - (11520 : K) * (v₁ : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (18432 : K) * (v₁ : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ - (11520 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ - (26880 : K) * (v₁ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (76800 : K) * (v₁ : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ - (53760 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (56832 : K) * (v₁ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ + (72192 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ - (24576 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ - (29440 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (115200 : K) * (v₂ : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ - (88320 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (153600 : K) * (v₂ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ + (219648 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ - (84480 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (70144 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ - (138240 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ + (93696 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ - (25600 : K) * c₁ * c₁ * c₁ * c₁)) / ((81 : K) * c₂))]⟩,
       ⟨⟨4, 0, [(-(6 : K)), (-(48 : K) * (v₃ : K) * c₁), (-(192 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ + (192 : K) * (v₃ : K) * c₁ * c₁), (-(512 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ + (1536 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ - (1024 : K) * (v₃ : K) * c₁ * c₁ * c₁)]⟩, ⟨4, 0, [(-(2 : K) * c₁), ((((48 : K) * (v₁ : K) * c₁ * c₁ + (32 : K) * (v₂ : K) * c₁ * c₁ - (80 : K) * (v₃ : K) * c₁ * c₁ + (80 : K) * c₁ * c₁)) / ((3 : K))), (((-(576 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ - (768 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ + (1920 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ - (1344 : K) * (v₁ : K) * c₁ * c₁ * c₁ - (896 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ + (2560 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ - (2176 : K) * (v₂ : K) * c₁ * c₁ * c₁ - (2240 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ + (3136 : K) * (v₃ : K) * c₁ * c₁ * c₁ - (1280 : K) * c₁ * c₁ * c₁)) / ((9 : K))), ((((4608 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ + (9216 : K) * (v₁ : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (23040 : K) * (v₁ : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ + (9216 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ + (21504 : K) * (v₁ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (61440 : K) * (v₁ : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ + (43008 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (53760 : K) * (v₁ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ - (52224 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ + (16896 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ + (23552 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (92160 : K) * (v₂ : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ + (70656 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (122880 : K) * (v₂ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ - (172032 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ + (67584 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (58880 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ + (101376 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ - (62976 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ + (20480 : K) * c₁ * c₁ * c₁ * c₁)) / ((27 : K)))]⟩, ⟨4, 0, [(((2 : K)) / (c₂)), ((((16 : K) * (v₃ : K) * c₁ - (16 : K) * c₁)) / (c₂)), ((((64 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ - (192 : K) * (v₃ : K) * c₁ * c₁)) / (c₂)), ((((512 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ - (3072 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ + (2560 : K) * (v₃ : K) * c₁ * c₁ * c₁)) / ((3 : K) * c₂))]⟩, ⟨4, 0, [((((2 : K) * c₁)) / ((3 : K) * c₂)), (((-(48 : K) * (v₁ : K) * c₁ * c₁ - (32 : K) * (v₂ : K) * c₁ * c₁ + (80 : K) * (v₃ : K) * c₁ * c₁ - (80 : K) * c₁ * c₁)) / ((9 : K) * c₂)), ((((576 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ + (768 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ - (1920 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ + (1344 : K) * (v₁ : K) * c₁ * c₁ * c₁ + (896 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ - (2560 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ + (2176 : K) * (v₂ : K) * c₁ * c₁ * c₁ + (2240 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ - (3136 : K) * (v₃ : K) * c₁ * c₁ * c₁ + (1280 : K) * c₁ * c₁ * c₁)) / ((27 : K) * c₂)), (((-(4608 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ - (9216 : K) * (v₁ : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (23040 : K) * (v₁ : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ - (9216 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ - (21504 : K) * (v₁ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (61440 : K) * (v₁ : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ - (43008 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (53760 : K) * (v₁ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ + (52224 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ - (16896 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ - (23552 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (92160 : K) * (v₂ : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ - (70656 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (122880 : K) * (v₂ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ + (172032 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ - (67584 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (58880 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ - (101376 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ + (62976 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ - (20480 : K) * c₁ * c₁ * c₁ * c₁)) / ((81 : K) * c₂))]⟩⟩,
       ⟨⟨4, 0, [(-(1 : K)), ((8 : K) * (v₃ : K) * c₁), (-(32 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ - (32 : K) * (v₃ : K) * c₁ * c₁), ((((256 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ + (768 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ + (512 : K) * (v₃ : K) * c₁ * c₁ * c₁)) / ((3 : K)))]⟩, ⟨4, -1, [((c₂) / ((24 : K))), (((-(3 : K) * (v₁ : K) * c₁ * c₂ - (5 : K) * (v₂ : K) * c₁ * c₂ + (5 : K) * (v₃ : K) * c₁ * c₂ - (5 : K) * c₁ * c₂)) / ((9 : K))), ((((36 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₂ + (120 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₂ - (120 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₂ + (84 : K) * (v₁ : K) * c₁ * c₁ * c₂ + (140 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₂ - (280 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₂ + (220 : K) * (v₂ : K) * c₁ * c₁ * c₂ + (140 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₂ - (124 : K) * (v₃ : K) * c₁ * c₁ * c₂ + (8 : K) * c₁ * c₁ * c₂)) / ((27 : K))), (((-(288 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₂ - (1440 : K) * (v₁ : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂ + (1440 : K) * (v₁ : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₂ - (576 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₂ - (3360 : K) * (v₁ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂ + (6720 : K) * (v₁ : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₂ - (3840 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂ - (3360 : K) * (v₁ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₂ + (1536 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₂ + (672 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₂ - (3680 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂ + (11040 : K) * (v₂ : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₂ - (7680 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂ - (11040 : K) * (v₂ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₂ + (11136 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₂ - (2400 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂ + (3680 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₂ - (3456 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₂ - (1824 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₂ + (1600 : K) * c₁ * c₁ * c₁ * c₂)) / ((81 : K)))]⟩, ⟨4, 1, [(((-(8 : K) * c₁)) / (c₂ * c₂))]⟩, ⟨4, 0, [((c₁) / ((3 : K) * c₂)), (((-(24 : K) * (v₁ : K) * c₁ * c₁ - (40 : K) * (v₂ : K) * c₁ * c₁ + (64 : K) * (v₃ : K) * c₁ * c₁ - (64 : K) * c₁ * c₁)) / ((9 : K) * c₂)), ((((288 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ + (960 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ - (1536 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ + (1248 : K) * (v₁ : K) * c₁ * c₁ * c₁ + (1120 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ - (3200 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ + (2720 : K) * (v₂ : K) * c₁ * c₁ * c₁ + (2368 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ - (3776 : K) * (v₃ : K) * c₁ * c₁ * c₁ + (1600 : K) * c₁ * c₁ * c₁)) / ((27 : K) * c₂)), (((-(2304 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ - (11520 : K) * (v₁ : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (18432 : K) * (v₁ : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ - (11520 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ - (26880 : K) * (v₁ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (76800 : K) * (v₁ : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ - (53760 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (56832 : K) * (v₁ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ + (72192 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ - (24576 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ - (29440 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (115200 : K) * (v₂ : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ - (88320 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (153600 : K) * (v₂ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ + (219648 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ - (84480 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (70144 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ - (138240 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ + (93696 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ - (25600 : K) * c₁ * c₁ * c₁ * c₁)) / ((81 : K) * c₂))]⟩⟩,
       ⟨⟨2, 1, [(-(3 : K)), (-(24 : K) * (v₁ : K) * c₁ - (16 : K) * (v₂ : K) * c₁ + (40 : K) * (v₃ : K) * c₁ - (40 : K) * c₁)]⟩, ⟨2, 2, [(-(6 : K) * c₁), (-(48 : K) * (v₁ : K) * c₁ * c₁ - (32 : K) * (v₂ : K) * c₁ * c₁ + (80 : K) * (v₃ : K) * c₁ * c₁ - (80 : K) * c₁ * c₁)]⟩, ⟨2, 1, [(((3 : K)) / (c₂)), ((((24 : K) * (v₁ : K) * c₁ + (40 : K) * (v₂ : K) * c₁ - (64 : K) * (v₃ : K) * c₁ + (40 : K) * c₁)) / (c₂))]⟩, ⟨2, 2, [((((6 : K) * c₁)) / (c₂)), ((((48 : K) * (v₁ : K) * c₁ * c₁ + (80 : K) * (v₂ : K) * c₁ * c₁ - (128 : K) * (v₃ : K) * c₁ * c₁ + (128 : K) * c₁ * c₁)) / (c₂))]⟩⟩⟩ := by
  dsimp (config := { zeta := true, beta := true, iota := true, proj := true }) only [B1StepStgCond]
  try generalize h__d3 : (((19 : K) * s * (v₁ : K)) - ((19 : K) * s * (v₂ : K)) - ((12 : K) * (v₁ : K)) + ((6 : K) * (v₂ : K)) + ((6 : K) * (v₃ : K)) - (6 : K)) = d__3 at *
  try generalize h__d4 : (((36 : K) * s * (v₂ : K)) - ((36 : K) * s * (v₃ : K)) + ((36 : K) * s) - ((19 : K) * (v₃ : K))) = d__4 at *
  try generalize h__d2 : (((2 : K) * (v₁ : K)) - (v₂ : K) - (v₃ : K) + (1 : K)) = d__2 at *
  try generalize h__d5 : (((76 : K) * s) + (81 : K)) = d__5 at *
  try generalize h__d9 : (s - (21 : K)) = d__9 at *
  try generalize h__d10 : (s - (3 : K)) = d__10 at *
  try generalize h__d6 : (s + (1 : K)) = d__6 at *
  try generalize h__d7 : (s - (1 : K)) = d__7 at *
  try generalize h__d8 : (s - (2 : K)) = d__8 at *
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
set_option maxHeartbeats 6000000 in
private theorem c1a_Bm_lt1_L1_cond {K : Type u} [Field K] [CharZero K]
    (v₁ v₂ v₃ : ℤ) {c₁ c₂ s : K}
    (hc1 : c₁ ≠ 0) (hc2 : c₂ ≠ 0) (hs : s ≠ 0)
    (hv2 : v₂ ≤ -2)
    (hv3 : v₃ ≠ 0)
    (hd : v₃ ≤ v₁)
    (hcmp : v₁ - v₃ < -v₂ - 2)
    (hha : 2 * v₁ - v₂ - v₃ + 1 ≠ 0)
    (hv_nz1 : (v₃ : K) ≠ 0)
    (hv_nz2 : (((2 : K) * (v₁ : K)) - (v₂ : K) - (v₃ : K) + (1 : K)) ≠ 0)
    (hs_nz1 : (((19 : K) * s * (v₁ : K)) - ((19 : K) * s * (v₂ : K)) - ((12 : K) * (v₁ : K)) + ((6 : K) * (v₂ : K)) + ((6 : K) * (v₃ : K)) - (6 : K)) ≠ 0)
    (hs_nz2 : (((36 : K) * s * (v₂ : K)) - ((36 : K) * s * (v₃ : K)) + ((36 : K) * s) - ((19 : K) * (v₃ : K))) ≠ 0)
    (hs_nz3 : (((76 : K) * s) + (81 : K)) ≠ 0)
    (hs_nz4 : (s + (1 : K)) ≠ 0)
    (hs_nz5 : (s - (1 : K)) ≠ 0)
    (hs_nz6 : (s - (2 : K)) ≠ 0)
    (hs_nz7 : (s - (21 : K)) ≠ 0)
    (hs_nz8 : (s - (3 : K)) ≠ 0) :
    B1StepStgCond ⟨.XE (.TL), .XR, .XE (.TL), .XL, .XL, .XE (.TR), .XL, .XE (.TE 0), .XL, .XL, .XL, .XR, .XR, .XE (.TE 0), .XE (.TE 0), .XE (.TE 0)⟩ (v₁) (v₂) (v₃) (c₁) c₂
      ⟨(-v₃), (v₁ - v₃ + 1), (-v₂), (v₁ - v₂)⟩ ⟨(-v₃), 0, (-v₂), (-v₂ + v₃ - 1)⟩ ⟨(-v₃), 0, (-v₂), (-v₂ + v₃ - 1)⟩
      ⟨⟨4, 0, [(-(6 : K)), (-(48 : K) * (v₃ : K) * c₁), (-(192 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ + (192 : K) * (v₃ : K) * c₁ * c₁), (-(512 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ + (1536 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ - (1024 : K) * (v₃ : K) * c₁ * c₁ * c₁)]⟩, ⟨4, 0, [(-(2 : K) * c₁), ((((48 : K) * (v₁ : K) * c₁ * c₁ + (32 : K) * (v₂ : K) * c₁ * c₁ - (80 : K) * (v₃ : K) * c₁ * c₁ + (80 : K) * c₁ * c₁)) / ((3 : K))), (((-(576 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ - (768 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ + (1920 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ - (1344 : K) * (v₁ : K) * c₁ * c₁ * c₁ - (896 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ + (2560 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ - (2176 : K) * (v₂ : K) * c₁ * c₁ * c₁ - (2240 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ + (3136 : K) * (v₃ : K) * c₁ * c₁ * c₁ - (1280 : K) * c₁ * c₁ * c₁)) / ((9 : K))), ((((4608 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ + (9216 : K) * (v₁ : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (23040 : K) * (v₁ : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ + (9216 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ + (21504 : K) * (v₁ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (61440 : K) * (v₁ : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ + (43008 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (53760 : K) * (v₁ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ - (52224 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ + (16896 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ + (23552 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (92160 : K) * (v₂ : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ + (70656 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (122880 : K) * (v₂ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ - (172032 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ + (67584 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (58880 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ + (101376 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ - (62976 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ + (20480 : K) * c₁ * c₁ * c₁ * c₁)) / ((27 : K)))]⟩, ⟨4, 0, [(((2 : K)) / (c₂)), ((((16 : K) * (v₃ : K) * c₁ - (16 : K) * c₁)) / (c₂)), ((((64 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ - (192 : K) * (v₃ : K) * c₁ * c₁)) / (c₂)), ((((512 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ - (3072 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ + (2560 : K) * (v₃ : K) * c₁ * c₁ * c₁)) / ((3 : K) * c₂))]⟩, ⟨4, 0, [((((2 : K) * c₁)) / ((3 : K) * c₂)), (((-(48 : K) * (v₁ : K) * c₁ * c₁ - (32 : K) * (v₂ : K) * c₁ * c₁ + (80 : K) * (v₃ : K) * c₁ * c₁ - (80 : K) * c₁ * c₁)) / ((9 : K) * c₂)), ((((576 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ + (768 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ - (1920 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ + (1344 : K) * (v₁ : K) * c₁ * c₁ * c₁ + (896 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ - (2560 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ + (2176 : K) * (v₂ : K) * c₁ * c₁ * c₁ + (2240 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ - (3136 : K) * (v₃ : K) * c₁ * c₁ * c₁ + (1280 : K) * c₁ * c₁ * c₁)) / ((27 : K) * c₂)), (((-(4608 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ - (9216 : K) * (v₁ : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (23040 : K) * (v₁ : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ - (9216 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ - (21504 : K) * (v₁ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (61440 : K) * (v₁ : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ - (43008 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (53760 : K) * (v₁ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ + (52224 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ - (16896 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ - (23552 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (92160 : K) * (v₂ : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ - (70656 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (122880 : K) * (v₂ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ + (172032 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ - (67584 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (58880 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ - (101376 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ + (62976 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ - (20480 : K) * c₁ * c₁ * c₁ * c₁)) / ((81 : K) * c₂))]⟩⟩
      ⟨⟨4, 0, [(-(4 : K))]⟩, ⟨4, 1, [(((-(4 : K) * c₁)) / ((3 : K)))]⟩, ⟨4, 0, [(((3 : K)) / (c₂))]⟩, ⟨4, 1, [((c₁) / (c₂))]⟩⟩
      ⟨⟨4, 0, [(-(2 : K))]⟩, ⟨4, 1, [(-(6 : K) * c₁)]⟩, ⟨4, 0, [(((1 : K)) / (c₂))]⟩, ⟨4, 1, [((((3 : K) * c₁)) / (c₂))]⟩⟩
      ⟨(-v₃), (v₁ - v₃ + 1), (-v₂), (v₁ - v₂)⟩ ⟨(-v₃), (v₁ + v₂ - v₃ + 2), (-2 * v₂ - 1), (v₁ - v₂)⟩ ⟨(-v₃), (-v₁ + v₃ - 1), (-v₂), (-v₁ - v₂ + 2 * v₃ - 2)⟩
      ⟨⟨4, 0, [(((-(4 : K) * c₁)) / (c₂)), ((((96 : K) * (v₁ : K) * c₁ * c₁ + (64 : K) * (v₂ : K) * c₁ * c₁ - (256 : K) * (v₃ : K) * c₁ * c₁ + (160 : K) * c₁ * c₁)) / ((3 : K) * c₂)), (((-(1152 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ - (1536 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ + (6144 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ - (2688 : K) * (v₁ : K) * c₁ * c₁ * c₁ - (1792 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ + (6656 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ - (4352 : K) * (v₂ : K) * c₁ * c₁ * c₁ - (9472 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ + (11264 : K) * (v₃ : K) * c₁ * c₁ * c₁ - (2560 : K) * c₁ * c₁ * c₁)) / ((9 : K) * c₂)), ((((9216 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ + (18432 : K) * (v₁ : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (73728 : K) * (v₁ : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ + (18432 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ + (43008 : K) * (v₁ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (159744 : K) * (v₁ : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ + (86016 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (227328 : K) * (v₁ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ - (196608 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ + (33792 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ + (47104 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (227328 : K) * (v₂ : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ + (141312 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (387072 : K) * (v₂ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ - (466944 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ + (135168 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (280576 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ + (473088 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ - (251904 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ + (40960 : K) * c₁ * c₁ * c₁ * c₁)) / ((27 : K) * c₂))]⟩,
       ⟨4, 1, [(((-(4 : K) * c₁)) / (c₂))]⟩,
       ⟨4, 1, [(((-(6 : K) * c₁)) / (c₂))]⟩,
       ⟨4, 0, [(24 : K), ((192 : K) * (v₃ : K) * c₁), ((768 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ - (768 : K) * (v₃ : K) * c₁ * c₁), ((2048 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ - (6144 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ + (4096 : K) * (v₃ : K) * c₁ * c₁ * c₁)]⟩,
       ⟨4, 0, [(((-(4 : K))) / (c₂)), (((-(32 : K) * (v₃ : K) * c₁ + (140 : K) * c₁)) / (c₂)), (((-(128 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ + (1248 : K) * (v₃ : K) * c₁ * c₁)) / (c₂)), (((-(1024 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ + (16512 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ - (15488 : K) * (v₃ : K) * c₁ * c₁ * c₁)) / ((3 : K) * c₂))]⟩,
       ⟨4, 1, [(((-(54 : K) * c₁)) / (c₂ * c₂)), (((-(432 : K) * (v₃ : K) * c₁ * c₁)) / (c₂ * c₂)), (((-(1728 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ + (1728 : K) * (v₃ : K) * c₁ * c₁ * c₁)) / (c₂ * c₂)), (((-(4608 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ + (13824 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ - (9216 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂))]⟩,
       ⟨4, 0, [((((2 : K) * c₁)) / ((3 : K) * c₂ * c₂)), (((-(48 : K) * (v₁ : K) * c₁ * c₁ - (32 : K) * (v₂ : K) * c₁ * c₁ + (80 : K) * (v₃ : K) * c₁ * c₁ - (242 : K) * c₁ * c₁)) / ((9 : K) * c₂ * c₂)), ((((576 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ + (768 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ - (1920 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ + (5232 : K) * (v₁ : K) * c₁ * c₁ * c₁ + (896 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ - (2560 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ + (4768 : K) * (v₂ : K) * c₁ * c₁ * c₁ + (2240 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ - (9616 : K) * (v₃ : K) * c₁ * c₁ * c₁ + (7760 : K) * c₁ * c₁ * c₁)) / ((27 : K) * c₂ * c₂)), (((-(4608 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ - (9216 : K) * (v₁ : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (23040 : K) * (v₁ : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ - (55872 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ - (21504 : K) * (v₁ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (61440 : K) * (v₁ : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ - (105216 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (53760 : K) * (v₁ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ + (207744 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ - (125760 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ - (23552 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (92160 : K) * (v₂ : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ - (143232 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (122880 : K) * (v₂ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ + (379392 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ - (243840 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (58880 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ - (282816 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ + (316992 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ - (124160 : K) * c₁ * c₁ * c₁ * c₁)) / ((81 : K) * c₂ * c₂))]⟩,
       ⟨4, 2, [((((3 : K) * c₁ * c₁)) / (c₂ * c₂))]⟩,
       ⟨4, 0, [(((-(32 : K) * c₁)) / (c₂)), ((((768 : K) * (v₁ : K) * c₁ * c₁ + (512 : K) * (v₂ : K) * c₁ * c₁ - (2048 : K) * (v₃ : K) * c₁ * c₁ + (1280 : K) * c₁ * c₁)) / ((3 : K) * c₂)), (((-(9216 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ - (12288 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ + (49152 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ - (21504 : K) * (v₁ : K) * c₁ * c₁ * c₁ - (14336 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ + (53248 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ - (34816 : K) * (v₂ : K) * c₁ * c₁ * c₁ - (75776 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ + (90112 : K) * (v₃ : K) * c₁ * c₁ * c₁ - (20480 : K) * c₁ * c₁ * c₁)) / ((9 : K) * c₂)), ((((73728 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ + (147456 : K) * (v₁ : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (589824 : K) * (v₁ : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ + (147456 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ + (344064 : K) * (v₁ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (1277952 : K) * (v₁ : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ + (688128 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (1818624 : K) * (v₁ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ - (1572864 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ + (270336 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ + (376832 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (1818624 : K) * (v₂ : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ + (1130496 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (3096576 : K) * (v₂ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ - (3735552 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ + (1081344 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (2244608 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ + (3784704 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ - (2015232 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ + (327680 : K) * c₁ * c₁ * c₁ * c₁)) / ((27 : K) * c₂))]⟩,
       ⟨4, 2, [(((-(4 : K) * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂)), ((((96 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ + (64 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (160 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ + (160 : K) * c₁ * c₁ * c₁ * c₁)) / ((3 : K) * c₂ * c₂ * c₂)), (((-(1152 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (1536 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (3840 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (2688 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (1792 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (5120 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (4352 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (4480 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (6272 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (2560 : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / ((9 : K) * c₂ * c₂ * c₂)), ((((9216 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (18432 : K) * (v₁ : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (46080 : K) * (v₁ : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (18432 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (43008 : K) * (v₁ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (122880 : K) * (v₁ : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (86016 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (107520 : K) * (v₁ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (104448 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (33792 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (47104 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (184320 : K) * (v₂ : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (141312 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (245760 : K) * (v₂ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (344064 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (135168 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (117760 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (202752 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (125952 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (40960 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / ((27 : K) * c₂ * c₂ * c₂))]⟩,
       ⟨4, 2, [((((24 : K) * c₁ * c₁ * c₁)) / (c₂ * c₂)), (((-(192 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ - (128 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (320 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ - (320 : K) * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂)), ((((2304 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (3072 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (7680 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (5376 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (3584 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (10240 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (8704 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (8960 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (12544 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (5120 : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / ((3 : K) * c₂ * c₂)), (((-(18432 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (36864 : K) * (v₁ : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (92160 : K) * (v₁ : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (36864 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (86016 : K) * (v₁ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (245760 : K) * (v₁ : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (172032 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (215040 : K) * (v₁ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (208896 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (67584 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (94208 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (368640 : K) * (v₂ : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (282624 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (491520 : K) * (v₂ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (688128 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (270336 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (235520 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (405504 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (251904 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (81920 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / ((9 : K) * c₂ * c₂))]⟩,
       ⟨4, 2, [(((-(144 : K) * c₁ * c₁)) / (c₂)), (((-(1152 : K) * (v₃ : K) * c₁ * c₁ * c₁)) / (c₂)), (((-(4608 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ + (4608 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁)) / (c₂)), (((-(12288 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (36864 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (24576 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / (c₂))]⟩,
       ⟨4, 1, [(((-(16 : K) * c₁ * c₁)) / ((9 : K) * c₂)), ((((384 : K) * (v₁ : K) * c₁ * c₁ * c₁ + (256 : K) * (v₂ : K) * c₁ * c₁ * c₁ - (640 : K) * (v₃ : K) * c₁ * c₁ * c₁ - (656 : K) * c₁ * c₁ * c₁)) / ((27 : K) * c₂)), (((-(4608 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ - (6144 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (15360 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ + (20352 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ - (7168 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (20480 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ + (3328 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (17920 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ - (26752 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ + (41600 : K) * c₁ * c₁ * c₁ * c₁)) / ((81 : K) * c₂)), ((((36864 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (73728 : K) * (v₁ : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (184320 : K) * (v₁ : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (299520 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (172032 : K) * (v₁ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (491520 : K) * (v₁ : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (153600 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (430080 : K) * (v₁ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (826368 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (735744 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (188416 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (737280 : K) * (v₂ : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (15360 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (983040 : K) * (v₂ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (282624 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (869376 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (471040 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (640512 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (1528320 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (665600 : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / ((243 : K) * c₂))]⟩,
       ⟨4, 2, [(((-(96 : K) * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂)), ((((768 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ + (512 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (2048 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ + (1280 : K) * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂)), (((-(9216 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (12288 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (49152 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (21504 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (14336 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (53248 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (34816 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (75776 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (90112 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (20480 : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / ((3 : K) * c₂ * c₂ * c₂)), ((((73728 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (147456 : K) * (v₁ : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (589824 : K) * (v₁ : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (147456 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (344064 : K) * (v₁ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (1277952 : K) * (v₁ : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (688128 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (1818624 : K) * (v₁ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (1572864 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (270336 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (376832 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (1818624 : K) * (v₂ : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (1130496 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (3096576 : K) * (v₂ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (3735552 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (1081344 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (2244608 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (3784704 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (2015232 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (327680 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / ((9 : K) * c₂ * c₂ * c₂))]⟩,
       ⟨4, 0, [((8 : K) * c₁), (((-(192 : K) * (v₁ : K) * c₁ * c₁ - (128 : K) * (v₂ : K) * c₁ * c₁ + (320 : K) * (v₃ : K) * c₁ * c₁ - (320 : K) * c₁ * c₁)) / ((3 : K))), ((((2304 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ + (3072 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ - (7680 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ + (5376 : K) * (v₁ : K) * c₁ * c₁ * c₁ + (3584 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ - (10240 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ + (8704 : K) * (v₂ : K) * c₁ * c₁ * c₁ + (8960 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ - (12544 : K) * (v₃ : K) * c₁ * c₁ * c₁ + (5120 : K) * c₁ * c₁ * c₁)) / ((9 : K))), (((-(18432 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ - (36864 : K) * (v₁ : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (92160 : K) * (v₁ : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ - (36864 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ - (86016 : K) * (v₁ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (245760 : K) * (v₁ : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ - (172032 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (215040 : K) * (v₁ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ + (208896 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ - (67584 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ - (94208 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (368640 : K) * (v₂ : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ - (282624 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (491520 : K) * (v₂ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ + (688128 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ - (270336 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (235520 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ - (405504 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ + (251904 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ - (81920 : K) * c₁ * c₁ * c₁ * c₁)) / ((27 : K)))]⟩,
       ⟨4, 0, [(((-(4 : K) * c₁)) / ((3 : K) * c₂)), ((((96 : K) * (v₁ : K) * c₁ * c₁ + (64 : K) * (v₂ : K) * c₁ * c₁ - (160 : K) * (v₃ : K) * c₁ * c₁ + (160 : K) * c₁ * c₁)) / ((9 : K) * c₂)), (((-(1152 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ - (1536 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ + (3840 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ - (2688 : K) * (v₁ : K) * c₁ * c₁ * c₁ - (1792 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ + (5120 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ - (4352 : K) * (v₂ : K) * c₁ * c₁ * c₁ - (4480 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ + (6272 : K) * (v₃ : K) * c₁ * c₁ * c₁ - (2560 : K) * c₁ * c₁ * c₁)) / ((27 : K) * c₂)), ((((9216 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ + (18432 : K) * (v₁ : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (46080 : K) * (v₁ : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ + (18432 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ + (43008 : K) * (v₁ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (122880 : K) * (v₁ : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ + (86016 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (107520 : K) * (v₁ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ - (104448 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ + (33792 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ + (47104 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (184320 : K) * (v₂ : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ + (141312 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (245760 : K) * (v₂ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ - (344064 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ + (135168 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (117760 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ + (202752 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ - (125952 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ + (40960 : K) * c₁ * c₁ * c₁ * c₁)) / ((81 : K) * c₂))]⟩,
       ⟨4, -1, [(((-c₂ * c₂)) / ((54 : K) * c₁)), ((((8 : K) * (v₃ : K) * c₂ * c₂ - (27 : K) * c₂ * c₂)) / ((54 : K))), (((-(16 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₂ * c₂ + (92 : K) * (v₃ : K) * c₁ * c₂ * c₂)) / ((27 : K))), ((((128 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₂ * c₂ - (912 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₂ * c₂ - (1040 : K) * (v₃ : K) * c₁ * c₁ * c₂ * c₂)) / ((81 : K)))]⟩,
       ⟨4, 2, [((((9 : K) * c₁)) / ((2 : K))), ((36 : K) * (v₁ : K) * c₁ * c₁ + (24 : K) * (v₂ : K) * c₁ * c₁ - (60 : K) * (v₃ : K) * c₁ * c₁ + (60 : K) * c₁ * c₁), ((144 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ + (192 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ - (480 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ + (624 : K) * (v₁ : K) * c₁ * c₁ * c₁ - (96 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ + (96 : K) * (v₂ : K) * c₁ * c₁ * c₁ + (240 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ - (816 : K) * (v₃ : K) * c₁ * c₁ * c₁ + (480 : K) * c₁ * c₁ * c₁), ((384 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ + (768 : K) * (v₁ : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (1920 : K) * (v₁ : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ + (3072 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ - (768 : K) * (v₁ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (1536 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (1920 : K) * (v₁ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ - (8448 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ + (6528 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ + (256 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (768 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (512 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (640 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ + (4608 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ - (7808 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ + (3840 : K) * c₁ * c₁ * c₁ * c₁)]⟩,
       ⟨4, 0, [(1 : K), (-(35 : K) * c₁)]⟩,
       ⟨4, 0, [(1 : K), ((27 : K) * c₁)]⟩,
       ⟨4, 0, [(1 : K), (-(27 : K) * c₁)]⟩,
       ⟨4, 0, [c₁, (-(35 : K) * (v₁ : K) * c₁ * c₁), ((((1225 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ - (1225 : K) * (v₁ : K) * c₁ * c₁ * c₁)) / ((2 : K))), (((-(42875 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ + (128625 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ - (85750 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁)) / ((6 : K)))]⟩,
       ⟨4, 0, [c₂, (-(35 : K) * (v₂ : K) * c₁ * c₂), ((((1225 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₂ - (1225 : K) * (v₂ : K) * c₁ * c₁ * c₂)) / ((2 : K))), (((-(42875 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂ + (128625 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂ - (85750 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂)) / ((6 : K)))]⟩,
       ⟨4, 0, [(1 : K), (-(35 : K) * (v₃ : K) * c₁), ((((1225 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ - (1225 : K) * (v₃ : K) * c₁ * c₁)) / ((2 : K))), (((-(42875 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ + (128625 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ - (85750 : K) * (v₃ : K) * c₁ * c₁ * c₁)) / ((6 : K)))]⟩,
       ⟨1, 0, [c₁]⟩,
       ⟨1, 0, [c₂]⟩,
       ⟨4, 0, [(1 : K), ((27 : K) * (v₃ : K) * c₁), ((((729 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ - (729 : K) * (v₃ : K) * c₁ * c₁)) / ((2 : K))), ((((6561 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ - (19683 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ + (13122 : K) * (v₃ : K) * c₁ * c₁ * c₁)) / ((2 : K)))]⟩,
       ⟨1, 0, [c₁]⟩,
       ⟨4, 0, [c₂, (-(27 : K) * (v₂ : K) * c₁ * c₂), ((((729 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₂ - (729 : K) * (v₂ : K) * c₁ * c₁ * c₂)) / ((2 : K))), (((-(6561 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂ + (19683 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂ - (13122 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂)) / ((2 : K)))]⟩,
       ⟨4, 0, [(1 : K), (-(27 : K) * (v₃ : K) * c₁), ((((729 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ - (729 : K) * (v₃ : K) * c₁ * c₁)) / ((2 : K))), (((-(6561 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ + (19683 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ - (13122 : K) * (v₃ : K) * c₁ * c₁ * c₁)) / ((2 : K)))]⟩,
       ⟨4, 0, [(((-(4 : K) * c₁)) / (c₂)), ((((140 : K) * (v₁ : K) * c₁ * c₁ - (32 : K) * (v₃ : K) * c₁ * c₁ + (140 : K) * c₁ * c₁)) / (c₂)), (((-(2450 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ + (1120 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ - (2450 : K) * (v₁ : K) * c₁ * c₁ * c₁ - (128 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ + (1248 : K) * (v₃ : K) * c₁ * c₁ * c₁)) / (c₂)), ((((85750 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ - (58800 : K) * (v₁ : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ + (13440 : K) * (v₁ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ - (72240 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ - (85750 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ - (1024 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ + (16512 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ - (15488 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁)) / ((3 : K) * c₂))]⟩,
       ⟨4, 0, [(20 : K), ((140 : K) * (v₂ : K) * c₁ - (680 : K) * (v₃ : K) * c₁ + (140 : K) * c₁), (-(2450 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ + (1120 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ - (2450 : K) * (v₂ : K) * c₁ * c₁ + (8620 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ - (14220 : K) * (v₃ : K) * c₁ * c₁), ((((85750 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ - (58800 : K) * (v₂ : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ + (13440 : K) * (v₂ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ - (72240 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ - (85750 : K) * (v₂ : K) * c₁ * c₁ * c₁ - (237220 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ + (1269420 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ - (1032200 : K) * (v₃ : K) * c₁ * c₁ * c₁)) / ((3 : K)))]⟩,
       ⟨4, 0, [((((80 : K) * c₁)) / ((3 : K) * c₂)), (((-(1920 : K) * (v₁ : K) * c₁ * c₁ + (400 : K) * (v₂ : K) * c₁ * c₁ - (4960 : K) * (v₃ : K) * c₁ * c₁ - (1520 : K) * c₁ * c₁)) / ((9 : K) * c₂)), ((((23040 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ - (9600 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ + (119040 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ + (13440 : K) * (v₁ : K) * c₁ * c₁ * c₁ - (79240 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ + (135680 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ - (95240 : K) * (v₂ : K) * c₁ * c₁ * c₁ + (73520 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ - (243760 : K) * (v₃ : K) * c₁ * c₁ * c₁ - (16000 : K) * c₁ * c₁ * c₁)) / ((27 : K) * c₂)), (((-(184320 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ + (115200 : K) * (v₁ : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (1428480 : K) * (v₁ : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ + (115200 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ + (1901760 : K) * (v₁ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (3256320 : K) * (v₁ : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ + (2170560 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (1764480 : K) * (v₁ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ + (7278720 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ + (453120 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ + (4308760 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (8409600 : K) * (v₂ : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ + (4693440 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (4542720 : K) * (v₂ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ - (6332160 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ + (640680 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (2911120 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ + (23430960 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ - (22020000 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ + (256000 : K) * c₁ * c₁ * c₁ * c₁)) / ((81 : K) * c₂))]⟩,
       ⟨1, 1, [(((-(54 : K) * c₁ * c₁)) / (c₂ * c₂))]⟩,
       ⟨4, 0, [(1 : K)]⟩,
       ⟨4, 2, [((((3 : K) * c₁ * c₁)) / (c₂ * c₂)), (((-(81 : K) * (v₃ : K) * c₁ * c₁ * c₁)) / (c₂ * c₂)), ((((2187 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ - (2187 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁)) / ((2 : K) * c₂ * c₂)), (((-(19683 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (59049 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (39366 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / ((2 : K) * c₂ * c₂))]⟩,
       ⟨4, 2, [((((2 : K) * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂)), (((-(48 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ - (194 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (80 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ - (242 : K) * c₁ * c₁ * c₁ * c₁)) / ((3 : K) * c₂ * c₂ * c₂)), ((((576 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (4656 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (1920 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (5232 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (10049 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (9040 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (17809 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (2240 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (9616 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (7760 : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / ((9 : K) * c₂ * c₂ * c₂)), (((-(4608 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (55872 : K) * (v₁ : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (23040 : K) * (v₁ : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (55872 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (241176 : K) * (v₁ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (216960 : K) * (v₁ : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (371544 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (53760 : K) * (v₁ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (207744 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (125760 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (378251 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (561960 : K) * (v₂ : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (686904 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (304320 : K) * (v₂ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (895848 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (432813 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (58880 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (282816 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (316992 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (124160 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / ((27 : K) * c₂ * c₂ * c₂))]⟩,
       ⟨4, 2, [((((3 : K) * c₁ * c₁)) / (c₂ * c₂))]⟩,
       ⟨4, 2, [(((-(2 : K) * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂)), ((((48 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ + (194 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (80 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ + (242 : K) * c₁ * c₁ * c₁ * c₁)) / ((3 : K) * c₂ * c₂ * c₂)), (((-(576 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (4656 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (1920 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (5232 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (10049 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (9040 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (17809 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (2240 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (9616 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (7760 : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / ((9 : K) * c₂ * c₂ * c₂)), ((((4608 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (55872 : K) * (v₁ : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (23040 : K) * (v₁ : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (55872 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (241176 : K) * (v₁ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (216960 : K) * (v₁ : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (371544 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (53760 : K) * (v₁ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (207744 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (125760 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (378251 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (561960 : K) * (v₂ : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (686904 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (304320 : K) * (v₂ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (895848 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (432813 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (58880 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (282816 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (316992 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (124160 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / ((27 : K) * c₂ * c₂ * c₂))]⟩,
       ⟨4, 2, [(((-(8 : K) * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂ * c₂)), ((((1032 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (776 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (1160 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (1808 : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / ((3 : K) * c₂ * c₂ * c₂ * c₂)), (((-(66564 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (100104 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (149640 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (186828 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (40196 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (117640 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (152716 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (86660 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (290452 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (132680 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / ((9 : K) * c₂ * c₂ * c₂ * c₂)), ((((2862252 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (6456708 : K) * (v₁ : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (9651780 : K) * (v₁ : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (9057348 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (5185284 : K) * (v₁ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (15175560 : K) * (v₁ : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (15199176 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (11179140 : K) * (v₁ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (30739728 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (9752280 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (1513004 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (6468420 : K) * (v₂ : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (6968196 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (9291780 : K) * (v₂ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (26184528 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (9211032 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (4483820 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (23744844 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (27143976 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (3755840 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / ((27 : K) * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨4, 2, [(((-(8 : K) * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂ * c₂)), ((((1032 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (776 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (512 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (1808 : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / ((3 : K) * c₂ * c₂ * c₂ * c₂)), (((-(66564 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (100104 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (66048 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (186828 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (40196 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (54784 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (152716 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (18944 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (117760 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (132680 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / ((9 : K) * c₂ * c₂ * c₂ * c₂)), ((((2862252 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (6456708 : K) * (v₁ : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (4260096 : K) * (v₁ : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (9057348 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (5185284 : K) * (v₁ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (7067136 : K) * (v₁ : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (15199176 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (2443776 : K) * (v₁ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (12221184 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (9752280 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (1513004 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (3212544 : K) * (v₂ : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (6968196 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (2308608 : K) * (v₂ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (11268864 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (9211032 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (561152 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (4469760 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (9048576 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (3755840 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / ((27 : K) * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨2, 2, [(((-(152 : K) * c₁ * c₁ * c₁ * c₁)) / ((3 : K) * c₂ * c₂ * c₂ * c₂)), ((((7296 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (13816 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (8800 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (21112 : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / ((9 : K) * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨4, 2, [(((-(16 : K) * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂)), ((((1356 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ + (64 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (1096 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ + (1420 : K) * c₁ * c₁ * c₁ * c₁)) / ((3 : K) * c₂ * c₂ * c₂)), (((-(67302 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (1536 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (128364 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (68838 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (1792 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (64 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (4352 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (70792 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (181556 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (2560 : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / ((9 : K) * c₂ * c₂ * c₂)), ((((2324466 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (18432 : K) * (v₁ : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (6898518 : K) * (v₁ : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (18432 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (43008 : K) * (v₁ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (1536 : K) * (v₁ : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (86016 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (7057158 : K) * (v₁ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (11643708 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (2281458 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (47104 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (39168 : K) * (v₂ : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (141312 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (40992 : K) * (v₂ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (201504 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (135168 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (2240716 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (11123658 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (6412254 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (40960 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / ((27 : K) * c₂ * c₂ * c₂))]⟩,
       ⟨4, 2, [((((64 : K) * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂)), (((-(564 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ + (464 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (6056 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ - (100 : K) * c₁ * c₁ * c₁ * c₁)) / ((3 : K) * c₂ * c₂ * c₂)), (((-(44262 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (11136 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (247404 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (55398 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (81032 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (135616 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (99592 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (2728 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (587084 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (18560 : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / ((9 : K) * c₂ * c₂ * c₂)), ((((2140146 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (133632 : K) * (v₁ : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (8326998 : K) * (v₁ : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (133632 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (1944768 : K) * (v₁ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (3254784 : K) * (v₁ : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (2256576 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (5292678 : K) * (v₁ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (8232132 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (1828338 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (4355864 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (8448768 : K) * (v₂ : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (4834752 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (4583712 : K) * (v₂ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (9158064 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (775848 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (5151836 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (67097178 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (18459534 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (296960 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / ((27 : K) * c₂ * c₂ * c₂))]⟩,
       ⟨4, 0, [(-(1 : K)), ((27 : K) * (v₃ : K) * c₁), (((-(729 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ - (729 : K) * (v₃ : K) * c₁ * c₁)) / ((2 : K))), ((((6561 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ + (19683 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ + (13122 : K) * (v₃ : K) * c₁ * c₁ * c₁)) / ((2 : K)))]⟩,
       ⟨2, 0, [(((-(19 : K))) / ((3 : K))), (((-(1539 : K) * (v₁ : K) * c₁ - (116 : K) * (v₂ : K) * c₁ + (1655 : K) * (v₃ : K) * c₁ - (1655 : K) * c₁)) / ((9 : K)))]⟩,
       ⟨4, 0, [((((8 : K) * c₂)) / (c₁)), ((((641 : K) * (v₁ : K) * c₂ + (556 : K) * (v₂ : K) * c₂ - (1278 : K) * (v₃ : K) * c₂ + (1197 : K) * c₂)) / ((2 : K))), ((((23083 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₂ + (44158 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₂ - (91620 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₂ + (113407 : K) * (v₁ : K) * c₁ * c₂ + (13588 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₂ - (76572 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₂ + (87770 : K) * (v₂ : K) * c₁ * c₂ + (85176 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₂ - (211788 : K) * (v₃ : K) * c₁ * c₂ + (120348 : K) * c₁ * c₂)) / ((4 : K))), ((((813089 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₂ + (2381151 : K) * (v₁ : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₂ - (4835970 : K) * (v₁ : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₂ + (7259685 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₂ + (1663503 : K) * (v₁ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₂ - (8215020 : K) * (v₁ : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₂ + (12383754 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₂ + (8969400 : K) * (v₁ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₂ - (27336798 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₂ + (19664230 : K) * (v₁ : K) * c₁ * c₁ * c₂ + (370060 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₂ - (3010446 : K) * (v₂ : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₂ + (3864759 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₂ + (7205436 : K) * (v₂ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₂ - (21265254 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₂ + (14265743 : K) * (v₂ : K) * c₁ * c₁ * c₂ - (5400252 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₂ + (24662448 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₂ - (35301060 : K) * (v₃ : K) * c₁ * c₁ * c₂ + (15649578 : K) * c₁ * c₁ * c₂)) / ((12 : K)))]⟩,
       ⟨1, 0, [(-(1 : K))]⟩,
       ⟨1, 0, [(((-(3 : K))) / ((19 : K)))]⟩,
       ⟨4, 0, [((c₁) / ((8 : K) * c₂)), (((-(641 : K) * (v₁ : K) * c₁ * c₁ - (556 : K) * (v₂ : K) * c₁ * c₁ + (1278 : K) * (v₃ : K) * c₁ * c₁ - (1197 : K) * c₁ * c₁)) / ((128 : K) * c₂)), ((((226217 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ + (359528 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ - (905436 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ + (627298 : K) * (v₁ : K) * c₁ * c₁ * c₁ + (200432 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ - (808560 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ + (628904 : K) * (v₂ : K) * c₁ * c₁ * c₁ + (951876 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ - (1365228 : K) * (v₃ : K) * c₁ * c₁ * c₁ + (470025 : K) * c₁ * c₁ * c₁)) / ((2048 : K) * c₂)), (((-(183981811 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ - (386143404 : K) * (v₁ : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (1109989710 : K) * (v₁ : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ - (540097269 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ - (399769680 : K) * (v₁ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (1740105936 : K) * (v₁ : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ - (999773304 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (2329466148 : K) * (v₁ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ + (2412299340 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ - (564116705 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ - (200369984 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (1063923552 : K) * (v₂ : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ - (701893392 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (2124839088 : K) * (v₂ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ + (2595968784 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ - (741030796 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (1728206568 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ - (2866366548 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ + (1447585758 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ - (233648415 : K) * c₁ * c₁ * c₁ * c₁)) / ((98304 : K) * c₂))]⟩,
       ⟨⟨1, 0, [(-(24 : K))]⟩, ⟨1, 0, [(((-(24 : K) * c₁)) / ((19 : K)))]⟩, ⟨1, 0, [(((4 : K)) / (c₂))]⟩, ⟨1, 0, [((((4 : K) * c₁)) / ((19 : K) * c₂))]⟩⟩,
       ⟨⟨4, 0, [(-(1 : K)), ((27 : K) * (v₃ : K) * c₁), (((-(729 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ - (729 : K) * (v₃ : K) * c₁ * c₁)) / ((2 : K))), ((((6561 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ + (19683 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ + (13122 : K) * (v₃ : K) * c₁ * c₁ * c₁)) / ((2 : K)))]⟩, ⟨4, -1, [((c₂) / ((432 : K))), (((-(641 : K) * (v₁ : K) * c₁ * c₂ - (556 : K) * (v₂ : K) * c₁ * c₂ + (718 : K) * (v₃ : K) * c₁ * c₂ - (765 : K) * c₁ * c₂)) / ((6912 : K))), ((((226217 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₂ + (359528 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₂ - (546476 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₂ + (350386 : K) * (v₁ : K) * c₁ * c₁ * c₂ + (200432 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₂ - (497200 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₂ + (388712 : K) * (v₂ : K) * c₁ * c₁ * c₂ + (392996 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₂ - (283228 : K) * (v₃ : K) * c₁ * c₁ * c₂ - (47079 : K) * c₁ * c₁ * c₂)) / ((110592 : K))), (((-(183981811 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₂ - (386143404 : K) * (v₁ : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂ + (729945150 : K) * (v₁ : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₂ - (246920037 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₂ - (399769680 : K) * (v₁ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂ + (1136098896 : K) * (v₁ : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₂ - (533825016 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂ - (1109860068 : K) * (v₁ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₂ + (455013612 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₂ + (248861503 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₂ - (200369984 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂ + (727197792 : K) * (v₂ : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₂ - (442133520 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂ - (1028000688 : K) * (v₂ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₂ + (725730192 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₂ + (74028788 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂ + (642418088 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₂ - (407889876 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₂ - (558327410 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₂ + (375503985 : K) * c₁ * c₁ * c₁ * c₂)) / ((5308416 : K)))]⟩, ⟨4, 1, [(((-(54 : K) * c₁)) / (c₂ * c₂)), (((-(432 : K) * (v₃ : K) * c₁ * c₁)) / (c₂ * c₂)), (((-(1728 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ + (1728 : K) * (v₃ : K) * c₁ * c₁ * c₁)) / (c₂ * c₂)), (((-(4608 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ + (13824 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ - (9216 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂))]⟩, ⟨4, 0, [((c₁) / ((8 : K) * c₂)), (((-(641 : K) * (v₁ : K) * c₁ * c₁ - (556 : K) * (v₂ : K) * c₁ * c₁ + (1278 : K) * (v₃ : K) * c₁ * c₁ - (1197 : K) * c₁ * c₁)) / ((128 : K) * c₂)), ((((226217 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ + (359528 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ - (905436 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ + (627298 : K) * (v₁ : K) * c₁ * c₁ * c₁ + (200432 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ - (808560 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ + (628904 : K) * (v₂ : K) * c₁ * c₁ * c₁ + (951876 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ - (1365228 : K) * (v₃ : K) * c₁ * c₁ * c₁ + (470025 : K) * c₁ * c₁ * c₁)) / ((2048 : K) * c₂)), (((-(183981811 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ - (386143404 : K) * (v₁ : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (1109989710 : K) * (v₁ : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ - (540097269 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ - (399769680 : K) * (v₁ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (1740105936 : K) * (v₁ : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ - (999773304 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (2329466148 : K) * (v₁ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ + (2412299340 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ - (564116705 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ - (200369984 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (1063923552 : K) * (v₂ : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ - (701893392 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (2124839088 : K) * (v₂ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ + (2595968784 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ - (741030796 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (1728206568 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ - (2866366548 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ + (1447585758 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ - (233648415 : K) * c₁ * c₁ * c₁ * c₁)) / ((98304 : K) * c₂))]⟩⟩,
       ⟨⟨2, 0, [(((-(19 : K))) / ((3 : K))), (((-(1539 : K) * (v₁ : K) * c₁ - (116 : K) * (v₂ : K) * c₁ + (1655 : K) * (v₃ : K) * c₁ - (1655 : K) * c₁)) / ((9 : K)))]⟩, ⟨2, 2, [(((-(57 : K) * c₁)) / ((2 : K))), (((-(1995 : K) * (v₁ : K) * c₁ * c₁ - (420 : K) * (v₂ : K) * c₁ * c₁ + (2415 : K) * (v₃ : K) * c₁ * c₁ - (2415 : K) * c₁ * c₁)) / ((2 : K)))]⟩, ⟨2, 0, [(((16 : K)) / ((3 : K) * c₂)), ((((1539 : K) * (v₁ : K) * c₁ + (1412 : K) * (v₂ : K) * c₁ - (3194 : K) * (v₃ : K) * c₁ + (1655 : K) * c₁)) / ((9 : K) * c₂))]⟩, ⟨2, 2, [((((24 : K) * c₁)) / (c₂)), ((((1923 : K) * (v₁ : K) * c₁ * c₁ + (1668 : K) * (v₂ : K) * c₁ * c₁ - (3834 : K) * (v₃ : K) * c₁ * c₁ + (3591 : K) * c₁ * c₁)) / ((2 : K) * c₂))]⟩⟩⟩ := by
  dsimp (config := { zeta := true, beta := true, iota := true, proj := true }) only [B1StepStgCond]
  try generalize h__d3 : (((19 : K) * s * (v₁ : K)) - ((19 : K) * s * (v₂ : K)) - ((12 : K) * (v₁ : K)) + ((6 : K) * (v₂ : K)) + ((6 : K) * (v₃ : K)) - (6 : K)) = d__3 at *
  try generalize h__d4 : (((36 : K) * s * (v₂ : K)) - ((36 : K) * s * (v₃ : K)) + ((36 : K) * s) - ((19 : K) * (v₃ : K))) = d__4 at *
  try generalize h__d2 : (((2 : K) * (v₁ : K)) - (v₂ : K) - (v₃ : K) + (1 : K)) = d__2 at *
  try generalize h__d5 : (((76 : K) * s) + (81 : K)) = d__5 at *
  try generalize h__d9 : (s - (21 : K)) = d__9 at *
  try generalize h__d10 : (s - (3 : K)) = d__10 at *
  try generalize h__d6 : (s + (1 : K)) = d__6 at *
  try generalize h__d7 : (s - (1 : K)) = d__7 at *
  try generalize h__d8 : (s - (2 : K)) = d__8 at *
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
set_option maxHeartbeats 6000000 in
private theorem c1a_Bm_lt1_L2_cond {K : Type u} [Field K] [CharZero K]
    (v₁ v₂ v₃ : ℤ) {c₁ c₂ s : K}
    (hc1 : c₁ ≠ 0) (hc2 : c₂ ≠ 0) (hs : s ≠ 0)
    (hv2 : v₂ ≤ -2)
    (hv3 : v₃ ≠ 0)
    (hd : v₃ ≤ v₁)
    (hcmp : v₁ - v₃ < -v₂ - 2)
    (hha : 2 * v₁ - v₂ - v₃ + 1 ≠ 0)
    (hv_nz1 : (v₃ : K) ≠ 0)
    (hv_nz2 : (((2 : K) * (v₁ : K)) - (v₂ : K) - (v₃ : K) + (1 : K)) ≠ 0)
    (hs_nz1 : (((19 : K) * s * (v₁ : K)) - ((19 : K) * s * (v₂ : K)) - ((12 : K) * (v₁ : K)) + ((6 : K) * (v₂ : K)) + ((6 : K) * (v₃ : K)) - (6 : K)) ≠ 0)
    (hs_nz2 : (((36 : K) * s * (v₂ : K)) - ((36 : K) * s * (v₃ : K)) + ((36 : K) * s) - ((19 : K) * (v₃ : K))) ≠ 0)
    (hs_nz3 : (((76 : K) * s) + (81 : K)) ≠ 0)
    (hs_nz4 : (s + (1 : K)) ≠ 0)
    (hs_nz5 : (s - (1 : K)) ≠ 0)
    (hs_nz6 : (s - (2 : K)) ≠ 0)
    (hs_nz7 : (s - (21 : K)) ≠ 0)
    (hs_nz8 : (s - (3 : K)) ≠ 0) :
    B1StepStgCond ⟨.XE (.TL), .XR, .XE (.TL), .XL, .XL, .XE (.TR), .XL, .XR, .XL, .XL, .XL, .XR, .XR, .XE (.TE 2), .XL, .XE (.TE 2)⟩ (v₁) (v₂) (v₃) (c₁) c₂
      ⟨(-v₃), (v₁ + v₂ - v₃ + 2), (-2 * v₂ - 1), (v₁ - v₂)⟩ ⟨(-v₃), (v₁ + v₂ - v₃ + 2), (-2 * v₂ - 1), (v₁ - v₂)⟩ ⟨(-v₃), 0, (-v₂), (-v₂ + v₃ - 1)⟩
      ⟨⟨4, 0, [(-(1 : K)), ((8 : K) * (v₃ : K) * c₁), (-(32 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ - (32 : K) * (v₃ : K) * c₁ * c₁), ((((256 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ + (768 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ + (512 : K) * (v₃ : K) * c₁ * c₁ * c₁)) / ((3 : K)))]⟩, ⟨4, -1, [((c₂) / ((24 : K))), (((-(3 : K) * (v₁ : K) * c₁ * c₂ - (5 : K) * (v₂ : K) * c₁ * c₂ + (5 : K) * (v₃ : K) * c₁ * c₂ - (5 : K) * c₁ * c₂)) / ((9 : K))), ((((36 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₂ + (120 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₂ - (120 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₂ + (84 : K) * (v₁ : K) * c₁ * c₁ * c₂ + (140 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₂ - (280 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₂ + (220 : K) * (v₂ : K) * c₁ * c₁ * c₂ + (140 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₂ - (124 : K) * (v₃ : K) * c₁ * c₁ * c₂ + (8 : K) * c₁ * c₁ * c₂)) / ((27 : K))), (((-(288 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₂ - (1440 : K) * (v₁ : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂ + (1440 : K) * (v₁ : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₂ - (576 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₂ - (3360 : K) * (v₁ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂ + (6720 : K) * (v₁ : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₂ - (3840 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂ - (3360 : K) * (v₁ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₂ + (1536 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₂ + (672 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₂ - (3680 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂ + (11040 : K) * (v₂ : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₂ - (7680 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂ - (11040 : K) * (v₂ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₂ + (11136 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₂ - (2400 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂ + (3680 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₂ - (3456 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₂ - (1824 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₂ + (1600 : K) * c₁ * c₁ * c₁ * c₂)) / ((81 : K)))]⟩, ⟨4, 1, [(((-(8 : K) * c₁)) / (c₂ * c₂))]⟩, ⟨4, 0, [((c₁) / ((3 : K) * c₂)), (((-(24 : K) * (v₁ : K) * c₁ * c₁ - (40 : K) * (v₂ : K) * c₁ * c₁ + (64 : K) * (v₃ : K) * c₁ * c₁ - (64 : K) * c₁ * c₁)) / ((9 : K) * c₂)), ((((288 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ + (960 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ - (1536 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ + (1248 : K) * (v₁ : K) * c₁ * c₁ * c₁ + (1120 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ - (3200 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ + (2720 : K) * (v₂ : K) * c₁ * c₁ * c₁ + (2368 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ - (3776 : K) * (v₃ : K) * c₁ * c₁ * c₁ + (1600 : K) * c₁ * c₁ * c₁)) / ((27 : K) * c₂)), (((-(2304 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ - (11520 : K) * (v₁ : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (18432 : K) * (v₁ : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ - (11520 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ - (26880 : K) * (v₁ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (76800 : K) * (v₁ : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ - (53760 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (56832 : K) * (v₁ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ + (72192 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ - (24576 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ - (29440 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (115200 : K) * (v₂ : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ - (88320 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (153600 : K) * (v₂ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ + (219648 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ - (84480 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (70144 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ - (138240 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ + (93696 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ - (25600 : K) * c₁ * c₁ * c₁ * c₁)) / ((81 : K) * c₂))]⟩⟩
      ⟨⟨4, 0, [(-(1 : K)), ((27 : K) * (v₃ : K) * c₁), (((-(729 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ - (729 : K) * (v₃ : K) * c₁ * c₁)) / ((2 : K))), ((((6561 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ + (19683 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ + (13122 : K) * (v₃ : K) * c₁ * c₁ * c₁)) / ((2 : K)))]⟩, ⟨4, -1, [((c₂) / ((432 : K))), (((-(641 : K) * (v₁ : K) * c₁ * c₂ - (556 : K) * (v₂ : K) * c₁ * c₂ + (718 : K) * (v₃ : K) * c₁ * c₂ - (765 : K) * c₁ * c₂)) / ((6912 : K))), ((((226217 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₂ + (359528 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₂ - (546476 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₂ + (350386 : K) * (v₁ : K) * c₁ * c₁ * c₂ + (200432 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₂ - (497200 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₂ + (388712 : K) * (v₂ : K) * c₁ * c₁ * c₂ + (392996 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₂ - (283228 : K) * (v₃ : K) * c₁ * c₁ * c₂ - (47079 : K) * c₁ * c₁ * c₂)) / ((110592 : K))), (((-(183981811 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₂ - (386143404 : K) * (v₁ : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂ + (729945150 : K) * (v₁ : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₂ - (246920037 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₂ - (399769680 : K) * (v₁ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂ + (1136098896 : K) * (v₁ : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₂ - (533825016 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂ - (1109860068 : K) * (v₁ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₂ + (455013612 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₂ + (248861503 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₂ - (200369984 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂ + (727197792 : K) * (v₂ : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₂ - (442133520 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂ - (1028000688 : K) * (v₂ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₂ + (725730192 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₂ + (74028788 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂ + (642418088 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₂ - (407889876 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₂ - (558327410 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₂ + (375503985 : K) * c₁ * c₁ * c₁ * c₂)) / ((5308416 : K)))]⟩, ⟨4, 1, [(((-(54 : K) * c₁)) / (c₂ * c₂)), (((-(432 : K) * (v₃ : K) * c₁ * c₁)) / (c₂ * c₂)), (((-(1728 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ + (1728 : K) * (v₃ : K) * c₁ * c₁ * c₁)) / (c₂ * c₂)), (((-(4608 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ + (13824 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ - (9216 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂))]⟩, ⟨4, 0, [((c₁) / ((8 : K) * c₂)), (((-(641 : K) * (v₁ : K) * c₁ * c₁ - (556 : K) * (v₂ : K) * c₁ * c₁ + (1278 : K) * (v₃ : K) * c₁ * c₁ - (1197 : K) * c₁ * c₁)) / ((128 : K) * c₂)), ((((226217 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ + (359528 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ - (905436 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ + (627298 : K) * (v₁ : K) * c₁ * c₁ * c₁ + (200432 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ - (808560 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ + (628904 : K) * (v₂ : K) * c₁ * c₁ * c₁ + (951876 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ - (1365228 : K) * (v₃ : K) * c₁ * c₁ * c₁ + (470025 : K) * c₁ * c₁ * c₁)) / ((2048 : K) * c₂)), (((-(183981811 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ - (386143404 : K) * (v₁ : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (1109989710 : K) * (v₁ : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ - (540097269 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ - (399769680 : K) * (v₁ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (1740105936 : K) * (v₁ : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ - (999773304 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (2329466148 : K) * (v₁ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ + (2412299340 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ - (564116705 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ - (200369984 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (1063923552 : K) * (v₂ : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ - (701893392 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (2124839088 : K) * (v₂ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ + (2595968784 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ - (741030796 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (1728206568 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ - (2866366548 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ + (1447585758 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ - (233648415 : K) * c₁ * c₁ * c₁ * c₁)) / ((98304 : K) * c₂))]⟩⟩
      ⟨⟨4, 0, [(-s - (1 : K))]⟩, ⟨4, 1, [(((-(3 : K) * c₁ * s - (3 : K) * c₁)) / (s))]⟩, ⟨4, 0, [((s) / (c₂))]⟩, ⟨4, 1, [((((3 : K) * c₁)) / (c₂))]⟩⟩
      ⟨(-v₃), (v₁ - v₃ + 1), (-2 * v₂ - 1), (v₁ - 2 * v₂ - 1)⟩ ⟨(-v₃), (v₁ + v₂ - v₃ + 2), (-3 * v₂ - 2), (v₁ - 2 * v₂ - 1)⟩ ⟨(v₂ - v₃ + 1), (v₂ + 1), 1, v₃⟩
      ⟨⟨4, 0, [(((-c₁)) / ((3 : K) * c₂)), ((((24 : K) * (v₁ : K) * c₁ * c₁ + (40 : K) * (v₂ : K) * c₁ * c₁ - (40 : K) * (v₃ : K) * c₁ * c₁ + (64 : K) * c₁ * c₁)) / ((9 : K) * c₂)), (((-(288 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ - (960 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ + (960 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ - (1248 : K) * (v₁ : K) * c₁ * c₁ * c₁ - (1120 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ + (2240 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ - (2720 : K) * (v₂ : K) * c₁ * c₁ * c₁ - (1120 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ + (1952 : K) * (v₃ : K) * c₁ * c₁ * c₁ - (1600 : K) * c₁ * c₁ * c₁)) / ((27 : K) * c₂)), ((((2304 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ + (11520 : K) * (v₁ : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (11520 : K) * (v₁ : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ + (11520 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ + (26880 : K) * (v₁ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (53760 : K) * (v₁ : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ + (53760 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (26880 : K) * (v₁ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ - (35328 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ + (24576 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ + (29440 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (88320 : K) * (v₂ : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ + (88320 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (88320 : K) * (v₂ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ - (142848 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ + (84480 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (29440 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ + (54528 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ - (32256 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ + (25600 : K) * c₁ * c₁ * c₁ * c₁)) / ((81 : K) * c₂))]⟩,
       ⟨4, 0, [(((-c₁)) / ((8 : K) * c₂)), ((((641 : K) * (v₁ : K) * c₁ * c₁ + (556 : K) * (v₂ : K) * c₁ * c₁ - (846 : K) * (v₃ : K) * c₁ * c₁ + (1197 : K) * c₁ * c₁)) / ((128 : K) * c₂)), (((-(226217 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ - (359528 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ + (628524 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ - (627298 : K) * (v₁ : K) * c₁ * c₁ * c₁ - (200432 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ + (568368 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ - (628904 : K) * (v₂ : K) * c₁ * c₁ * c₁ - (493092 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ + (754812 : K) * (v₃ : K) * c₁ * c₁ * c₁ - (470025 : K) * c₁ * c₁ * c₁)) / ((2048 : K) * c₂)), ((((183981811 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ + (386143404 : K) * (v₁ : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (816812478 : K) * (v₁ : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ + (540097269 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ + (399769680 : K) * (v₁ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (1274157648 : K) * (v₁ : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ + (999773304 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (1335460068 : K) * (v₁ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ - (1419882156 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ + (564116705 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ + (200369984 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (804163680 : K) * (v₂ : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ + (701893392 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (1232589744 : K) * (v₂ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ - (1625264784 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ + (741030796 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (812022696 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ + (1195288596 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ - (422728398 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ + (233648415 : K) * c₁ * c₁ * c₁ * c₁)) / ((98304 : K) * c₂))]⟩,
       ⟨4, 1, [(((-(3 : K) * c₁ * s - (3 : K) * c₁)) / (c₂))]⟩,
       ⟨4, 0, [(1 : K), (-(35 : K) * (v₃ : K) * c₁), ((((1225 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ + (793 : K) * (v₃ : K) * c₁ * c₁)) / ((2 : K))), (((-(42875 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ - (83265 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ - (40390 : K) * (v₃ : K) * c₁ * c₁ * c₁)) / ((6 : K)))]⟩,
       ⟨4, 1, [((((8 : K) * c₁ * s + (8 : K) * c₁)) / (c₂ * c₂)), (((-(162 : K) * c₁ * c₁ * s - (162 : K) * c₁ * c₁)) / (s * c₂ * c₂))]⟩,
       ⟨4, 2, [((((162 : K) * c₁ * c₁)) / (c₂ * c₂ * c₂))]⟩,
       ⟨4, 0, [(((c₁ * s)) / ((3 : K) * c₂ * c₂)), (((-(96 : K) * (v₁ : K) * c₁ * c₁ * s - (160 : K) * (v₂ : K) * c₁ * c₁ * s + (256 : K) * (v₃ : K) * c₁ * c₁ * s - (256 : K) * c₁ * c₁ * s - (243 : K) * c₁ * c₁)) / ((36 : K) * c₂ * c₂)), ((((288 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * s + (960 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * s - (1536 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * s + (1248 : K) * (v₁ : K) * c₁ * c₁ * c₁ * s + (1458 : K) * (v₁ : K) * c₁ * c₁ * c₁ + (1120 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * s - (3200 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * s + (2720 : K) * (v₂ : K) * c₁ * c₁ * c₁ * s + (2430 : K) * (v₂ : K) * c₁ * c₁ * c₁ + (2368 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * s - (3776 : K) * (v₃ : K) * c₁ * c₁ * c₁ * s - (3888 : K) * (v₃ : K) * c₁ * c₁ * c₁ + (1600 : K) * c₁ * c₁ * c₁ * s + (2430 : K) * c₁ * c₁ * c₁)) / ((27 : K) * c₂ * c₂)), (((-(2304 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * s - (11520 : K) * (v₁ : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s + (18432 : K) * (v₁ : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s - (11520 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * s - (17496 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ - (26880 : K) * (v₁ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s + (76800 : K) * (v₁ : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s - (53760 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s - (58320 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (56832 : K) * (v₁ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s + (72192 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s + (93312 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ - (24576 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * s - (40824 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ - (29440 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s + (115200 : K) * (v₂ : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s - (88320 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s - (68040 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (153600 : K) * (v₂ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s + (219648 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s + (194400 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ - (84480 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s - (106920 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (70144 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s - (138240 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s - (143856 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ + (93696 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s + (136080 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ - (25600 : K) * c₁ * c₁ * c₁ * c₁ * s - (3888 : K) * c₁ * c₁ * c₁ * c₁)) / ((81 : K) * c₂ * c₂))]⟩,
       ⟨4, 1, [((((3 : K) * c₁ * c₁)) / ((8 : K) * c₂ * c₂)), (((-(1923 : K) * (v₁ : K) * c₁ * c₁ * c₁ - (1668 : K) * (v₂ : K) * c₁ * c₁ * c₁ + (3834 : K) * (v₃ : K) * c₁ * c₁ * c₁ - (3591 : K) * c₁ * c₁ * c₁)) / ((128 : K) * c₂ * c₂)), ((((678651 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ + (1078584 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (2716308 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ + (1881894 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ + (601296 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (2425680 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ + (1886712 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (2855628 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ - (4095684 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ + (1410075 : K) * c₁ * c₁ * c₁ * c₁)) / ((2048 : K) * c₂ * c₂)), (((-(183981811 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (386143404 : K) * (v₁ : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (1109989710 : K) * (v₁ : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (540097269 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (399769680 : K) * (v₁ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (1740105936 : K) * (v₁ : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (999773304 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (2329466148 : K) * (v₁ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (2412299340 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (564116705 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (200369984 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (1063923552 : K) * (v₂ : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (701893392 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (2124839088 : K) * (v₂ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (2595968784 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (741030796 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (1728206568 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (2866366548 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (1447585758 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (233648415 : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / ((32768 : K) * c₂ * c₂))]⟩,
       ⟨4, 0, [(((-c₁ * s - c₁)) / ((3 : K) * c₂)), ((((24 : K) * (v₁ : K) * c₁ * c₁ * s + (24 : K) * (v₁ : K) * c₁ * c₁ + (40 : K) * (v₂ : K) * c₁ * c₁ * s + (40 : K) * (v₂ : K) * c₁ * c₁ + (41 : K) * (v₃ : K) * c₁ * c₁ * s + (41 : K) * (v₃ : K) * c₁ * c₁ + (64 : K) * c₁ * c₁ * s + (64 : K) * c₁ * c₁)) / ((9 : K) * c₂)), (((-(576 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * s - (576 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ - (1920 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * s - (1920 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ - (1968 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * s - (1968 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ - (2496 : K) * (v₁ : K) * c₁ * c₁ * c₁ * s - (2496 : K) * (v₁ : K) * c₁ * c₁ * c₁ - (2240 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * s - (2240 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ - (2000 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * s - (2000 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ - (5440 : K) * (v₂ : K) * c₁ * c₁ * c₁ * s - (5440 : K) * (v₂ : K) * c₁ * c₁ * c₁ - (2321 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * s - (2321 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ - (13025 : K) * (v₃ : K) * c₁ * c₁ * c₁ * s - (13025 : K) * (v₃ : K) * c₁ * c₁ * c₁ - (3200 : K) * c₁ * c₁ * c₁ * s - (3200 : K) * c₁ * c₁ * c₁)) / ((54 : K) * c₂)), ((((4608 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * s + (4608 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ + (23040 : K) * (v₁ : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s + (23040 : K) * (v₁ : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (23616 : K) * (v₁ : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s + (23616 : K) * (v₁ : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ + (23040 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * s + (23040 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ + (53760 : K) * (v₁ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s + (53760 : K) * (v₁ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (48000 : K) * (v₁ : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s + (48000 : K) * (v₁ : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ + (107520 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s + (107520 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (55704 : K) * (v₁ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s + (55704 : K) * (v₁ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ + (288984 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s + (288984 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ + (49152 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * s + (49152 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ + (58880 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s + (58880 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (4800 : K) * (v₂ : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s + (4800 : K) * (v₂ : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ + (176640 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s + (176640 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (76200 : K) * (v₂ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s + (76200 : K) * (v₂ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ + (417384 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s + (417384 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ + (168960 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s + (168960 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (37267 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s + (37267 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ + (481737 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s + (481737 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ + (968886 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s + (968886 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ + (51200 : K) * c₁ * c₁ * c₁ * c₁ * s + (51200 : K) * c₁ * c₁ * c₁ * c₁)) / ((162 : K) * c₂))]⟩,
       ⟨4, 1, [(((-c₁ * c₁ * c₁ * s - c₁ * c₁ * c₁)) / ((8 : K) * c₂ * c₂ * c₂)), ((((2307 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * s + (2307 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ + (2308 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s + (2308 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (4858 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s - (4858 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ + (4615 : K) * c₁ * c₁ * c₁ * c₁ * s + (4615 : K) * c₁ * c₁ * c₁ * c₁)) / ((384 : K) * c₂ * c₂ * c₂)), (((-(2848113 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s - (2848113 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (5352744 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s - (5352744 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (11983548 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s + (11983548 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (9313266 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s - (9313266 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (3158128 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s - (3158128 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (12258032 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s + (12258032 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (10362728 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s - (10362728 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (13099108 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s - (13099108 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (20856908 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s + (20856908 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (8317009 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s - (8317009 : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / ((18432 : K) * c₂ * c₂ * c₂)), ((((2588858379 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s + (2588858379 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (6663590028 : K) * (v₁ : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s + (6663590028 : K) * (v₁ : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (16318235070 : K) * (v₁ : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s - (16318235070 : K) * (v₁ : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (10039951773 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s + (10039951773 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (7432892112 : K) * (v₁ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s + (7432892112 : K) * (v₁ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (30472080720 : K) * (v₁ : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s - (30472080720 : K) * (v₁ : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (21072752952 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s + (21072752952 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (35505488964 : K) * (v₁ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s + (35505488964 : K) * (v₁ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (45346132140 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s - (45346132140 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (14518240617 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s + (14518240617 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (3556653376 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s + (3556653376 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (19017368160 : K) * (v₂ : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s - (19017368160 : K) * (v₂ : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (14339540880 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s + (14339540880 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (36839159856 : K) * (v₂ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s + (36839159856 : K) * (v₂ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (52598599056 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s - (52598599056 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (18702328428 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s + (18702328428 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (26937859624 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s - (26937859624 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (53601012468 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s + (53601012468 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (35367410382 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s - (35367410382 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (8010317335 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s + (8010317335 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / ((884736 : K) * c₂ * c₂ * c₂))]⟩,
       ⟨4, 0, [(((-c₁ * c₁)) / ((64 : K) * c₂)), ((((2307 : K) * (v₁ : K) * c₁ * c₁ * c₁ + (2308 : K) * (v₂ : K) * c₁ * c₁ * c₁ - (3178 : K) * (v₃ : K) * c₁ * c₁ * c₁ + (4231 : K) * c₁ * c₁ * c₁)) / ((3072 : K) * c₂)), (((-(2848113 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ - (5352744 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (8107788 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ - (8427378 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ - (3158128 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (8380592 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ - (9476456 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (6348868 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ + (10969820 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ - (6544849 : K) * c₁ * c₁ * c₁ * c₁)) / ((147456 : K) * c₂)), ((((2588858379 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (6663590028 : K) * (v₁ : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (11533405230 : K) * (v₁ : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (8946276381 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (7432892112 : K) * (v₁ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (21479470800 : K) * (v₁ : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (19017299256 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (18628766724 : K) * (v₁ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (24478927116 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (10941946473 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (3556653376 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (13711713120 : K) * (v₂ : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (13126819728 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (19502715696 : K) * (v₂ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (29862627600 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (14723040876 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (10996695784 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (19732912308 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (11753372094 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (4816585879 : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / ((7077888 : K) * c₂))]⟩,
       ⟨4, 1, [(((-(3 : K) * c₁ * c₁ * s - (3 : K) * c₁ * c₁)) / ((8 : K) * c₂ * s)), ((((1923 : K) * (v₁ : K) * c₁ * c₁ * c₁ * s + (1923 : K) * (v₁ : K) * c₁ * c₁ * c₁ + (1668 : K) * (v₂ : K) * c₁ * c₁ * c₁ * s + (1668 : K) * (v₂ : K) * c₁ * c₁ * c₁ - (2154 : K) * (v₃ : K) * c₁ * c₁ * c₁ * s - (2154 : K) * (v₃ : K) * c₁ * c₁ * c₁ + (3591 : K) * c₁ * c₁ * c₁ * s + (3591 : K) * c₁ * c₁ * c₁)) / ((128 : K) * c₂ * s)), (((-(678651 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * s - (678651 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ - (1078584 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s - (1078584 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (1639428 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s + (1639428 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ - (1881894 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * s - (1881894 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ - (601296 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s - (601296 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (1491600 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s + (1491600 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ - (1886712 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s - (1886712 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (1178988 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s - (1178988 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ + (1780212 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s + (1780212 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ - (1410075 : K) * c₁ * c₁ * c₁ * c₁ * s - (1410075 : K) * c₁ * c₁ * c₁ * c₁)) / ((2048 : K) * c₂ * s)), ((((183981811 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s + (183981811 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (386143404 : K) * (v₁ : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s + (386143404 : K) * (v₁ : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (729945150 : K) * (v₁ : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s - (729945150 : K) * (v₁ : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (540097269 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s + (540097269 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (399769680 : K) * (v₁ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s + (399769680 : K) * (v₁ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (1136098896 : K) * (v₁ : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s - (1136098896 : K) * (v₁ : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (999773304 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s + (999773304 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (1109860068 : K) * (v₁ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s + (1109860068 : K) * (v₁ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (1163246508 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s - (1163246508 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (564116705 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s + (564116705 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (200369984 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s + (200369984 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (727197792 : K) * (v₂ : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s - (727197792 : K) * (v₂ : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (701893392 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s + (701893392 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (1028000688 : K) * (v₂ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s + (1028000688 : K) * (v₂ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (1370101392 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s - (1370101392 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (741030796 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s + (741030796 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (642418088 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s - (642418088 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (917212692 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s + (917212692 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (210724174 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s - (210724174 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (233648415 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s + (233648415 : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / ((32768 : K) * c₂ * s))]⟩,
       ⟨4, -1, [(((c₁ * s + c₁)) / ((1296 : K))), (((-(2307 : K) * (v₁ : K) * c₁ * c₁ * s * s - (2307 : K) * (v₁ : K) * c₁ * c₁ * s - (2308 : K) * (v₂ : K) * c₁ * c₁ * s * s - (2308 : K) * (v₂ : K) * c₁ * c₁ * s + (3178 : K) * (v₃ : K) * c₁ * c₁ * s * s + (3178 : K) * (v₃ : K) * c₁ * c₁ * s - (3319 : K) * c₁ * c₁ * s * s - (2347 : K) * c₁ * c₁ * s + (972 : K) * c₁ * c₁)) / ((62208 : K) * s)), ((((2848113 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * s * s + (2848113 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * s + (5352744 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * s * s + (5352744 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * s - (8107788 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * s * s - (8107788 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * s + (6323394 : K) * (v₁ : K) * c₁ * c₁ * c₁ * s * s + (4080990 : K) * (v₁ : K) * c₁ * c₁ * c₁ * s - (2242404 : K) * (v₁ : K) * c₁ * c₁ * c₁ + (3158128 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * s * s + (3158128 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * s - (8380592 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * s * s - (8380592 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * s + (7371560 : K) * (v₂ : K) * c₁ * c₁ * c₁ * s * s + (5128184 : K) * (v₂ : K) * c₁ * c₁ * c₁ * s - (2243376 : K) * (v₂ : K) * c₁ * c₁ * c₁ + (6348868 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * s * s + (6348868 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * s - (8071484 : K) * (v₃ : K) * c₁ * c₁ * c₁ * s * s - (4982468 : K) * (v₃ : K) * c₁ * c₁ * c₁ * s + (3089016 : K) * (v₃ : K) * c₁ * c₁ * c₁ + (2335969 : K) * c₁ * c₁ * c₁ * s * s - (1776563 : K) * c₁ * c₁ * c₁ * s - (4112532 : K) * c₁ * c₁ * c₁)) / ((2985984 : K) * s)), (((-(2588858379 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * s * s - (2588858379 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * s - (6663590028 : K) * (v₁ : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s * s - (6663590028 : K) * (v₁ : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s + (11533405230 : K) * (v₁ : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s * s + (11533405230 : K) * (v₁ : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s - (6348797325 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * s * s - (3580431489 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * s + (2768365836 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ - (7432892112 : K) * (v₁ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s * s - (7432892112 : K) * (v₁ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s + (21479470800 : K) * (v₁ : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s * s + (21479470800 : K) * (v₁ : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s - (14135596728 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s * s - (8932729560 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s + (5202867168 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (18628766724 : K) * (v₁ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s * s - (18628766724 : K) * (v₁ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s + (17084624460 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s * s + (9203854524 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s - (7880769936 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ - (2448247881 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * s * s + (5743163535 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * s + (8191411416 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ - (3556653376 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s * s - (3556653376 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s + (13711713120 : K) * (v₂ : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s * s + (13711713120 : K) * (v₂ : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s - (10246606992 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s * s - (7176906576 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s + (3069700416 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (19502715696 : K) * (v₂ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s * s - (19502715696 : K) * (v₂ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s + (22219527696 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s * s + (14073592272 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s - (8145935424 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ - (5272232940 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s * s + (3938882292 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s + (9211115232 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (10996695784 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s * s + (10996695784 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s - (13942744692 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s * s - (7771644996 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s + (6171099696 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ + (635935230 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s * s - (10026729810 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s - (10662665040 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ + (2768526329 : K) * c₁ * c₁ * c₁ * c₁ * s * s + (9130119557 : K) * c₁ * c₁ * c₁ * c₁ * s + (6361593228 : K) * c₁ * c₁ * c₁ * c₁)) / ((143327232 : K) * s))]⟩,
       ⟨4, 1, [(((-c₁ * c₁ * c₁ * s - c₁ * c₁ * c₁)) / ((8 : K) * c₂ * c₂ * c₂)), ((((2307 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * s + (2307 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ + (2308 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s + (2308 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (3178 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s - (3178 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ + (4615 : K) * c₁ * c₁ * c₁ * c₁ * s + (4615 : K) * c₁ * c₁ * c₁ * c₁)) / ((384 : K) * c₂ * c₂ * c₂)), (((-(2848113 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s - (2848113 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (5352744 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s - (5352744 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (8107788 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s + (8107788 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (9313266 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s - (9313266 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (3158128 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s - (3158128 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (8380592 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s + (8380592 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (10362728 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s - (10362728 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (6348868 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s - (6348868 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (12190172 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s + (12190172 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (8317009 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s - (8317009 : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / ((18432 : K) * c₂ * c₂ * c₂)), ((((2588858379 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s + (2588858379 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (6663590028 : K) * (v₁ : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s + (6663590028 : K) * (v₁ : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (11533405230 : K) * (v₁ : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s - (11533405230 : K) * (v₁ : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (10039951773 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s + (10039951773 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (7432892112 : K) * (v₁ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s + (7432892112 : K) * (v₁ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (21479470800 : K) * (v₁ : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s - (21479470800 : K) * (v₁ : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (21072752952 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s + (21072752952 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (18628766724 : K) * (v₁ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s + (18628766724 : K) * (v₁ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (27592317708 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s - (27592317708 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (14518240617 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s + (14518240617 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (3556653376 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s + (3556653376 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (13711713120 : K) * (v₂ : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s - (13711713120 : K) * (v₂ : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (14339540880 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s + (14339540880 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (19502715696 : K) * (v₂ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s + (19502715696 : K) * (v₂ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (33080774928 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s - (33080774928 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (18702328428 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s + (18702328428 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (10996695784 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s - (10996695784 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (22170877620 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s + (22170877620 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (16434398142 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s - (16434398142 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (8010317335 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s + (8010317335 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / ((884736 : K) * c₂ * c₂ * c₂))]⟩,
       ⟨4, -1, [(((-c₂)) / ((24 : K))), ((((24 : K) * (v₁ : K) * c₁ * c₂ + (40 : K) * (v₂ : K) * c₁ * c₂ + (41 : K) * (v₃ : K) * c₁ * c₂ + (40 : K) * c₁ * c₂)) / ((72 : K))), (((-(576 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₂ - (1920 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₂ - (1968 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₂ - (1344 : K) * (v₁ : K) * c₁ * c₁ * c₂ - (2240 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₂ - (2000 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₂ - (3520 : K) * (v₂ : K) * c₁ * c₁ * c₂ - (2321 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₂ - (11057 : K) * (v₃ : K) * c₁ * c₁ * c₂ - (128 : K) * c₁ * c₁ * c₂)) / ((432 : K))), ((((4608 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₂ + (23040 : K) * (v₁ : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂ + (23616 : K) * (v₁ : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₂ + (9216 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₂ + (53760 : K) * (v₁ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂ + (48000 : K) * (v₁ : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₂ + (61440 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂ + (55704 : K) * (v₁ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₂ + (241752 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₂ - (10752 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₂ + (58880 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂ + (4800 : K) * (v₂ : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₂ + (122880 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂ + (76200 : K) * (v₂ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₂ + (369384 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₂ + (38400 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂ + (37267 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₂ + (426033 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₂ + (656286 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₂ - (25600 : K) * c₁ * c₁ * c₁ * c₂)) / ((1296 : K)))]⟩,
       ⟨4, 0, [(((-c₁ * s - c₁)) / ((3 : K) * c₂)), ((((24 : K) * (v₁ : K) * c₁ * c₁ * s + (24 : K) * (v₁ : K) * c₁ * c₁ + (40 : K) * (v₂ : K) * c₁ * c₁ * s + (40 : K) * (v₂ : K) * c₁ * c₁ - (64 : K) * (v₃ : K) * c₁ * c₁ * s - (64 : K) * (v₃ : K) * c₁ * c₁ + (64 : K) * c₁ * c₁ * s + (64 : K) * c₁ * c₁)) / ((9 : K) * c₂)), (((-(288 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * s - (288 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ - (960 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * s - (960 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ + (1536 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * s + (1536 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ - (1248 : K) * (v₁ : K) * c₁ * c₁ * c₁ * s - (1248 : K) * (v₁ : K) * c₁ * c₁ * c₁ - (1120 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * s - (1120 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ + (3200 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * s + (3200 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ - (2720 : K) * (v₂ : K) * c₁ * c₁ * c₁ * s - (2720 : K) * (v₂ : K) * c₁ * c₁ * c₁ - (2368 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * s - (2368 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ + (3776 : K) * (v₃ : K) * c₁ * c₁ * c₁ * s + (3776 : K) * (v₃ : K) * c₁ * c₁ * c₁ - (1600 : K) * c₁ * c₁ * c₁ * s - (1600 : K) * c₁ * c₁ * c₁)) / ((27 : K) * c₂)), ((((2304 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * s + (2304 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ + (11520 : K) * (v₁ : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s + (11520 : K) * (v₁ : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (18432 : K) * (v₁ : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s - (18432 : K) * (v₁ : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ + (11520 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * s + (11520 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ + (26880 : K) * (v₁ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s + (26880 : K) * (v₁ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (76800 : K) * (v₁ : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s - (76800 : K) * (v₁ : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ + (53760 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s + (53760 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (56832 : K) * (v₁ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s + (56832 : K) * (v₁ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ - (72192 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s - (72192 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ + (24576 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * s + (24576 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ + (29440 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s + (29440 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (115200 : K) * (v₂ : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s - (115200 : K) * (v₂ : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ + (88320 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s + (88320 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (153600 : K) * (v₂ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s + (153600 : K) * (v₂ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ - (219648 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s - (219648 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ + (84480 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s + (84480 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (70144 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s - (70144 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ + (138240 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s + (138240 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ - (93696 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s - (93696 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ + (25600 : K) * c₁ * c₁ * c₁ * c₁ * s + (25600 : K) * c₁ * c₁ * c₁ * c₁)) / ((81 : K) * c₂))]⟩,
       ⟨4, -2, [(((c₂ * c₂ * c₂)) / ((162 : K) * c₁ * c₁)), ((((4 : K) * c₂ * c₂ * c₂ * s + (3 : K) * c₂ * c₂ * c₂)) / ((24 : K) * c₁ * s)), (((c₂ * c₂ * c₂)) / (s))]⟩,
       ⟨4, 1, [((((9 : K) * c₁)) / ((8 : K) * s)), (((-(4617 : K) * (v₁ : K) * c₁ * c₁ - (3084 : K) * (v₂ : K) * c₁ * c₁ + (8430 : K) * (v₃ : K) * c₁ * c₁ - (7701 : K) * c₁ * c₁)) / ((128 : K) * s)), ((((1371249 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ + (1610280 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ - (5100732 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ + (2764530 : K) * (v₁ : K) * c₁ * c₁ * c₁ + (859248 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ - (3606768 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ + (2268264 : K) * (v₂ : K) * c₁ * c₁ * c₁ + (5083236 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ - (5814348 : K) * (v₃ : K) * c₁ * c₁ * c₁ + (1192017 : K) * c₁ * c₁ * c₁)) / ((2048 : K) * s)), (((-(335457369 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ - (492713604 : K) * (v₁ : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (1913078250 : K) * (v₁ : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ - (555666399 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ - (477797616 : K) * (v₁ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (2230808688 : K) * (v₁ : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ - (819194472 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (3839802732 : K) * (v₁ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ + (2577809124 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ - (79091235 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ - (279358912 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (1422476832 : K) * (v₂ : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ - (723965232 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (2874223632 : K) * (v₂ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ + (2557852464 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ - (343043876 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (2785957048 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ - (3266500860 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ + (612531098 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ + (91363491 : K) * c₁ * c₁ * c₁ * c₁)) / ((32768 : K) * s))]⟩,
       ⟨4, 0, [(1 : K), ((((32 : K) * c₁ * s - (81 : K) * c₁)) / ((4 : K) * s)), (((-(162 : K) * c₁ * c₁)) / (s))]⟩,
       ⟨4, 0, [(1 : K), ((((108 : K) * c₁ * s + (81 : K) * c₁)) / ((4 : K) * s)), ((((162 : K) * c₁ * c₁)) / (s))]⟩,
       ⟨4, 0, [(1 : K), (((-(81 : K) * c₁)) / ((4 : K) * s)), (((-(162 : K) * c₁ * c₁)) / (s))]⟩,
       ⟨2, 0, [c₁, ((((32 : K) * (v₁ : K) * c₁ * c₁ * s - (81 : K) * (v₁ : K) * c₁ * c₁)) / ((4 : K) * s))]⟩,
       ⟨1, 0, [c₂]⟩,
       ⟨4, 0, [(1 : K), ((((32 : K) * (v₃ : K) * c₁ * s - (81 : K) * (v₃ : K) * c₁)) / ((4 : K) * s)), ((((1024 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * s * s - (5184 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * s + (6561 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ - (1024 : K) * (v₃ : K) * c₁ * c₁ * s * s - (6561 : K) * (v₃ : K) * c₁ * c₁)) / ((32 : K) * s * s)), ((((32768 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * s * s * s - (248832 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * s * s + (629856 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * s - (531441 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ - (98304 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * s * s * s + (248832 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * s * s - (629856 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * s + (1594323 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ + (65536 : K) * (v₃ : K) * c₁ * c₁ * c₁ * s * s * s - (1062882 : K) * (v₃ : K) * c₁ * c₁ * c₁)) / ((384 : K) * s * s * s))]⟩,
       ⟨1, 0, [c₁]⟩,
       ⟨1, 0, [c₂]⟩,
       ⟨4, 0, [(1 : K), ((((108 : K) * (v₃ : K) * c₁ * s + (81 : K) * (v₃ : K) * c₁)) / ((4 : K) * s)), ((((11664 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * s * s + (17496 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * s + (6561 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ - (11664 : K) * (v₃ : K) * c₁ * c₁ * s * s - (12312 : K) * (v₃ : K) * c₁ * c₁ * s - (6561 : K) * (v₃ : K) * c₁ * c₁)) / ((32 : K) * s * s)), ((((419904 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * s * s * s + (944784 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * s * s + (708588 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * s + (177147 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ - (1259712 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * s * s * s - (2274480 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * s * s - (1705860 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * s - (531441 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ + (839808 : K) * (v₃ : K) * c₁ * c₁ * c₁ * s * s * s + (1329696 : K) * (v₃ : K) * c₁ * c₁ * c₁ * s * s + (997272 : K) * (v₃ : K) * c₁ * c₁ * c₁ * s + (354294 : K) * (v₃ : K) * c₁ * c₁ * c₁)) / ((128 : K) * s * s * s))]⟩,
       ⟨1, 0, [c₁]⟩,
       ⟨4, 0, [c₂, (((-(81 : K) * (v₂ : K) * c₁ * c₂)) / ((4 : K) * s)), ((((6561 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₂ - (5184 : K) * (v₂ : K) * c₁ * c₁ * c₂ * s - (6561 : K) * (v₂ : K) * c₁ * c₁ * c₂)) / ((32 : K) * s * s)), (((-(177147 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂ + (419904 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂ * s + (531441 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂ - (419904 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂ * s - (354294 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂)) / ((128 : K) * s * s * s))]⟩,
       ⟨4, 0, [(1 : K), (((-(81 : K) * (v₃ : K) * c₁)) / ((4 : K) * s)), ((((6561 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ - (5184 : K) * (v₃ : K) * c₁ * c₁ * s - (6561 : K) * (v₃ : K) * c₁ * c₁)) / ((32 : K) * s * s)), (((-(177147 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ + (419904 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * s + (531441 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ - (419904 : K) * (v₃ : K) * c₁ * c₁ * c₁ * s - (354294 : K) * (v₃ : K) * c₁ * c₁ * c₁)) / ((128 : K) * s * s * s))]⟩,
       ⟨2, 1, [((((8 : K) * c₁ * c₁ * s + (8 : K) * c₁ * c₁)) / (c₂ * c₂)), ((((64 : K) * (v₁ : K) * c₁ * c₁ * c₁ * s * s - (98 : K) * (v₁ : K) * c₁ * c₁ * c₁ * s - (162 : K) * (v₁ : K) * c₁ * c₁ * c₁ - (162 : K) * c₁ * c₁ * c₁ * s - (162 : K) * c₁ * c₁ * c₁)) / (s * c₂ * c₂))]⟩,
       ⟨4, 0, [(1 : K), (((-(108 : K) * (v₃ : K) * c₁ * s - (81 : K) * (v₃ : K) * c₁)) / ((4 : K) * s)), ((((11664 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * s * s + (17496 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * s + (6561 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ + (11664 : K) * (v₃ : K) * c₁ * c₁ * s * s - (6561 : K) * (v₃ : K) * c₁ * c₁)) / ((32 : K) * s * s)), (((-(419904 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * s * s * s - (944784 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * s * s - (708588 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * s - (177147 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ - (1259712 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * s * s * s - (944784 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * s * s + (708588 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * s + (531441 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ - (839808 : K) * (v₃ : K) * c₁ * c₁ * c₁ * s * s * s - (354294 : K) * (v₃ : K) * c₁ * c₁ * c₁)) / ((128 : K) * s * s * s))]⟩,
       ⟨4, 0, [(((c₁ * s + c₁)) / ((3 : K) * c₂)), (((-(96 : K) * (v₁ : K) * c₁ * c₁ * s * s - (96 : K) * (v₁ : K) * c₁ * c₁ * s - (160 : K) * (v₂ : K) * c₁ * c₁ * s * s - (160 : K) * (v₂ : K) * c₁ * c₁ * s - (68 : K) * (v₃ : K) * c₁ * c₁ * s * s - (311 : K) * (v₃ : K) * c₁ * c₁ * s - (243 : K) * (v₃ : K) * c₁ * c₁ - (256 : K) * c₁ * c₁ * s * s - (256 : K) * c₁ * c₁ * s)) / ((36 : K) * c₂ * s)), ((((9216 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * s * s * s + (9216 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * s * s + (30720 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * s * s * s + (30720 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * s * s + (13056 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * s * s * s + (59712 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * s * s + (46656 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * s + (39936 : K) * (v₁ : K) * c₁ * c₁ * c₁ * s * s * s + (39936 : K) * (v₁ : K) * c₁ * c₁ * c₁ * s * s + (35840 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * s * s * s + (35840 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * s * s + (1280 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * s * s * s + (79040 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * s * s + (77760 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * s + (87040 : K) * (v₂ : K) * c₁ * c₁ * c₁ * s * s * s + (87040 : K) * (v₂ : K) * c₁ * c₁ * c₁ * s * s + (14864 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * s * s * s + (47912 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * s * s + (92097 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * s + (59049 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ + (150032 : K) * (v₃ : K) * c₁ * c₁ * c₁ * s * s * s + (274448 : K) * (v₃ : K) * c₁ * c₁ * c₁ * s * s + (65367 : K) * (v₃ : K) * c₁ * c₁ * c₁ * s - (59049 : K) * (v₃ : K) * c₁ * c₁ * c₁ + (51200 : K) * c₁ * c₁ * c₁ * s * s * s + (51200 : K) * c₁ * c₁ * c₁ * s * s)) / ((864 : K) * c₂ * s * s)), (((-(294912 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * s * s * s * s - (294912 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * s * s * s - (1474560 : K) * (v₁ : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s * s * s * s - (1474560 : K) * (v₁ : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s * s * s - (626688 : K) * (v₁ : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s * s * s * s - (2866176 : K) * (v₁ : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s * s * s - (2239488 : K) * (v₁ : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s * s - (1474560 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * s * s * s * s - (1474560 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * s * s * s - (3440640 : K) * (v₁ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s * s * s * s - (3440640 : K) * (v₁ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s * s * s - (122880 : K) * (v₁ : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s * s * s * s - (7587840 : K) * (v₁ : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s * s * s - (7464960 : K) * (v₁ : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s * s - (6881280 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s * s * s * s - (6881280 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s * s * s - (1426944 : K) * (v₁ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s * s * s * s - (4599552 : K) * (v₁ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s * s * s - (8841312 : K) * (v₁ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s * s - (5668704 : K) * (v₁ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s - (13776384 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s * s * s * s - (23480832 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s * s * s - (4035744 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s * s + (5668704 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s - (3145728 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * s * s * s * s - (3145728 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * s * s * s - (3768320 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s * s * s * s - (3768320 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s * s * s + (3133440 : K) * (v₂ : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s * s * s * s - (5575680 : K) * (v₂ : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s * s * s - (8709120 : K) * (v₂ : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s * s - (11304960 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s * s * s * s - (11304960 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s * s * s - (3279360 : K) * (v₂ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s * s * s * s - (3590400 : K) * (v₂ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s * s * s - (9758880 : K) * (v₂ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s * s - (9447840 : K) * (v₂ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s - (16882176 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s * s * s * s - (38032896 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s * s * s - (11702880 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s * s + (9447840 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s - (10813440 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s * s * s * s - (10813440 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s * s * s - (36544 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s * s * s * s - (3648496 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s * s * s - (7627284 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s * s - (8798301 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s - (4782969 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ - (12557376 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s * s * s * s - (49015152 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s * s * s - (47558988 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s * s + (3247695 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s + (14348907 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ - (54144384 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s * s * s * s - (66585984 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s * s * s + (2674944 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s * s + (5550606 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s - (9565938 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ - (3276800 : K) * c₁ * c₁ * c₁ * c₁ * s * s * s * s - (3276800 : K) * c₁ * c₁ * c₁ * c₁ * s * s * s)) / ((10368 : K) * c₂ * s * s * s))]⟩,
       ⟨1, 2, [((((162 : K) * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂))]⟩,
       ⟨4, 0, [(1 : K)]⟩,
       ⟨4, 1, [((((3 : K) * c₁ * c₁)) / ((8 : K) * c₂ * c₂)), (((-(1923 : K) * (v₁ : K) * c₁ * c₁ * c₁ * s - (1668 : K) * (v₂ : K) * c₁ * c₁ * c₁ * s + (3834 : K) * (v₃ : K) * c₁ * c₁ * c₁ * s - (972 : K) * (v₃ : K) * c₁ * c₁ * c₁ - (3591 : K) * c₁ * c₁ * c₁ * s)) / ((128 : K) * s * c₂ * c₂)), ((((678651 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * s * s + (1078584 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s * s - (2716308 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s * s + (623052 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s + (1881894 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * s * s + (601296 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s * s - (2425680 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s * s + (540432 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s + (1886712 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s * s + (2855628 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s * s - (1242216 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s + (157464 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ - (4095684 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s * s + (1039068 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s - (157464 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ + (1410075 : K) * c₁ * c₁ * c₁ * c₁ * s * s)) / ((2048 : K) * c₂ * c₂ * s * s)), (((-(183981811 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s - (386143404 : K) * (v₁ : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s + (1109989710 : K) * (v₁ : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s - (219882924 : K) * (v₁ : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (540097269 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s - (399769680 : K) * (v₁ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s + (1740105936 : K) * (v₁ : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s - (349461216 : K) * (v₁ : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (999773304 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s - (2329466148 : K) * (v₁ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s + (880083792 : K) * (v₁ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (100934424 : K) * (v₁ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s + (2412299340 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s - (529983000 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s + (100934424 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s - (564116705 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s - (200369984 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s + (1063923552 : K) * (v₂ : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s - (194819904 : K) * (v₂ : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (701893392 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s - (2124839088 : K) * (v₂ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s + (785920320 : K) * (v₂ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (87549984 : K) * (v₂ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s + (2595968784 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s - (542119392 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s + (87549984 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s - (741030796 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s + (1728206568 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s - (925223472 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s + (201238992 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s - (17006112 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (2866366548 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s + (1167997968 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (349412616 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s + (51018336 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (1447585758 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s - (307938348 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s + (148173624 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s - (34012224 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (233648415 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s)) / ((32768 : K) * c₂ * c₂ * s * s * s))]⟩,
       ⟨4, 1, [(((c₁ * c₁ * c₁ * s)) / ((8 : K) * c₂ * c₂ * c₂)), (((-(2307 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * s - (2308 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s - (972 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (4858 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s - (4615 : K) * c₁ * c₁ * c₁ * c₁ * s - (972 : K) * c₁ * c₁ * c₁ * c₁)) / ((384 : K) * c₂ * c₂ * c₂)), ((((2848113 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s + (5352744 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s + (2242404 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s - (11983548 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s + (9313266 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s + (2242404 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s + (3158128 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s + (2243376 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s + (472392 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (12258032 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (4721976 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s + (10362728 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s + (6355908 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s + (472392 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (13099108 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (20856908 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (4721976 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s + (8317009 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s + (4112532 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s)) / ((18432 : K) * s * c₂ * c₂ * c₂)), (((-(2588858379 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s - (6663590028 : K) * (v₁ : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s - (2768365836 : K) * (v₁ : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s + (16318235070 : K) * (v₁ : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s - (10039951773 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s - (2768365836 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (7432892112 : K) * (v₁ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s - (5202867168 : K) * (v₁ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (1089808344 : K) * (v₁ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s + (30472080720 : K) * (v₁ : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s + (11648008656 : K) * (v₁ : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (21072752952 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s - (13394278584 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (1089808344 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s - (35505488964 : K) * (v₁ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s + (45346132140 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s + (11648008656 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (14518240617 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s - (8191411416 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (3556653376 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s - (3069700416 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (1090280736 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s - (153055008 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (19017368160 : K) * (v₂ : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s + (11914807104 : K) * (v₂ : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s + (2294880336 : K) * (v₂ : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s - (14339540880 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s - (12280815648 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (2907572760 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s - (36839159856 : K) * (v₂ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s - (12732332976 : K) * (v₂ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s + (52598599056 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s + (30374482896 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s + (2294880336 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s - (18702328428 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s - (15572708460 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (1817292024 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s + (153055008 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (26937859624 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s - (53601012468 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s - (12732332976 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s + (35367410382 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s + (18459675792 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (8010317335 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s - (6361593228 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s)) / ((884736 : K) * s * s * c₂ * c₂ * c₂))]⟩,
       ⟨1, 1, [((((3 : K) * c₁ * c₁)) / ((8 : K) * c₂ * c₂))]⟩,
       ⟨4, 1, [(((-c₁ * c₁ * c₁ * s)) / ((8 : K) * c₂ * c₂ * c₂)), ((((2307 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * s + (2308 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s + (972 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (4858 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s + (4615 : K) * c₁ * c₁ * c₁ * c₁ * s + (972 : K) * c₁ * c₁ * c₁ * c₁)) / ((384 : K) * c₂ * c₂ * c₂)), (((-(2848113 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (5352744 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (2242404 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s + (11983548 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (9313266 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (2242404 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s - (3158128 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (2243376 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s - (472392 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (12258032 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s + (4721976 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s - (10362728 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (6355908 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s - (472392 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (13099108 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s + (20856908 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s + (4721976 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s - (8317009 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (4112532 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s)) / ((18432 : K) * s * c₂ * c₂ * c₂)), ((((2588858379 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s + (6663590028 : K) * (v₁ : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s + (2768365836 : K) * (v₁ : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (16318235070 : K) * (v₁ : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s + (10039951773 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s + (2768365836 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s + (7432892112 : K) * (v₁ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s + (5202867168 : K) * (v₁ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s + (1089808344 : K) * (v₁ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s - (30472080720 : K) * (v₁ : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s - (11648008656 : K) * (v₁ : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s + (21072752952 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s + (13394278584 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s + (1089808344 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s + (35505488964 : K) * (v₁ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s - (45346132140 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s - (11648008656 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s + (14518240617 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s + (8191411416 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s + (3556653376 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s + (3069700416 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s + (1090280736 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s + (153055008 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (19017368160 : K) * (v₂ : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s - (11914807104 : K) * (v₂ : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (2294880336 : K) * (v₂ : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s + (14339540880 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s + (12280815648 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s + (2907572760 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s + (36839159856 : K) * (v₂ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s + (12732332976 : K) * (v₂ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (52598599056 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s - (30374482896 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (2294880336 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s + (18702328428 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s + (15572708460 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s + (1817292024 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s - (153055008 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (26937859624 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s + (53601012468 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s + (12732332976 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (35367410382 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s - (18459675792 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s + (8010317335 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s + (6361593228 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s)) / ((884736 : K) * s * s * c₂ * c₂ * c₂))]⟩,
       ⟨2, 2, [(((c₁ * c₁ * c₁ * c₁ * c₁ * s * s + c₁ * c₁ * c₁ * c₁ * c₁ * s)) / (c₂ * c₂ * c₂ * c₂ * c₂)), (((-(1923 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (2895 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s - (972 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (2308 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (3280 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s - (972 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (6154 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s + (7126 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s + (972 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (4615 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (6559 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s - (1944 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / ((48 : K) * c₂ * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 2, [(((c₁ * c₁ * c₁ * c₁ * c₁ * s * s + c₁ * c₁ * c₁ * c₁ * c₁ * s)) / (c₂ * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨2, 3, [((((2052 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s + (4239 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s + (2187 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / ((128 : K) * s * c₂ * c₂ * c₂ * c₂)), (((-(1840644 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s - (3802383 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (1961739 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s - (2016432 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s - (4830372 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (3522528 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s - (708588 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (4023288 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s + (8311266 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s + (4287978 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s - (4743540 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s - (10184067 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (6149115 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s - (708588 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / ((2048 : K) * s * s * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨4, 1, [(((-c₁ * c₁ * c₁ * s - c₁ * c₁ * c₁)) / ((8 : K) * c₂ * c₂ * c₂)), ((((2307 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * s * s + (2307 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * s + (2308 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s * s + (2308 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s - (4858 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s * s - (3886 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s + (972 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ + (4615 : K) * c₁ * c₁ * c₁ * c₁ * s * s + (4615 : K) * c₁ * c₁ * c₁ * c₁ * s)) / ((384 : K) * s * c₂ * c₂ * c₂)), (((-(2848113 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s - (2848113 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (5352744 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s - (5352744 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s + (11983548 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s + (9741144 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (2242404 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s - (9313266 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s - (9313266 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (3158128 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s - (3158128 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s + (12258032 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s + (10014656 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (2243376 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s - (10362728 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s - (10362728 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (13099108 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s - (8377132 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s + (4249584 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s - (472392 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (20856908 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s + (16744376 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (3640140 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s + (472392 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (8317009 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s - (8317009 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s)) / ((18432 : K) * s * s * c₂ * c₂ * c₂)), ((((2588858379 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s + (2588858379 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s + (6663590028 : K) * (v₁ : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s + (6663590028 : K) * (v₁ : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s - (16318235070 : K) * (v₁ : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s - (13549869234 : K) * (v₁ : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s + (2768365836 : K) * (v₁ : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s + (10039951773 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s + (10039951773 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s + (7432892112 : K) * (v₁ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s + (7432892112 : K) * (v₁ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s - (30472080720 : K) * (v₁ : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s - (25269213552 : K) * (v₁ : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s + (5202867168 : K) * (v₁ : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s + (21072752952 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s + (21072752952 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s + (35505488964 : K) * (v₁ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s + (23857480308 : K) * (v₁ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s - (10558200312 : K) * (v₁ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s + (1089808344 : K) * (v₁ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s - (45346132140 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s - (37154720724 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s + (7101603072 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (1089808344 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s + (14518240617 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s + (14518240617 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s + (3556653376 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s + (3556653376 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s - (19017368160 : K) * (v₂ : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s - (15947667744 : K) * (v₂ : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s + (3069700416 : K) * (v₂ : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s + (14339540880 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s + (14339540880 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s + (36839159856 : K) * (v₂ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s + (24924352752 : K) * (v₂ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s - (10824526368 : K) * (v₂ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s + (1090280736 : K) * (v₂ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s - (52598599056 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s - (43387483824 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s + (8120834496 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (1090280736 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s + (18702328428 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s + (18702328428 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s - (26937859624 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s - (14205526648 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s + (10437452640 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (2141825328 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s + (153055008 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (53601012468 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s + (35141336676 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s - (14347503432 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s + (3653007336 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s - (459165024 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (35367410382 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s - (29005817154 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s + (4544301204 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (1511182008 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s + (306110016 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (8010317335 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s + (8010317335 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s)) / ((884736 : K) * c₂ * c₂ * c₂ * s * s * s))]⟩,
       ⟨2, 3, [(((-(6156 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (12717 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s - (6561 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / ((128 : K) * s * s * c₂ * c₂ * c₂)), ((((4733964 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s + (9779373 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s + (5045409 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s + (4736016 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s + (9783612 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s + (5047596 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s - (9968616 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s - (18598518 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (6504138 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s + (2125764 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (12129372 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s + (24216921 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s + (12087549 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s)) / ((2048 : K) * c₂ * c₂ * c₂ * s * s * s))]⟩,
       ⟨1, 0, [(-(1 : K))]⟩,
       ⟨2, 1, [(((-(2052 : K) * (v₃ : K) * c₁ * c₂ * s - (2187 : K) * (v₃ : K) * c₁ * c₂)) / ((128 : K) * s * s)), ((((131328 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₂ * s * s - (26244 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₂ * s - (177147 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₂ + (109440 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₂ * s * s + (116640 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₂ * s + (46512 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₂ * s * s + (215784 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₂ * s + (177147 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₂ + (396720 : K) * (v₃ : K) * c₁ * c₁ * c₂ * s * s + (186624 : K) * (v₃ : K) * c₁ * c₁ * c₂ * s - (177147 : K) * (v₃ : K) * c₁ * c₁ * c₂)) / ((512 : K) * s * s * s))]⟩,
       ⟨2, 1, [((((6156 : K) * (v₃ : K) * c₂ * c₂ * s + (6561 : K) * (v₃ : K) * c₂ * c₂)) / ((128 : K) * s * s * s)), (((-(196992 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₂ * c₂ * s * s + (288684 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₂ * c₂ * s + (531441 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₂ * c₂ + (498636 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₂ * c₂ * s + (531441 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₂ * c₂ - (664848 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₂ * c₂ * s * s - (1705860 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₂ * c₂ * s - (1062882 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₂ * c₂ - (664848 : K) * (v₃ : K) * c₁ * c₂ * c₂ * s * s + (498636 : K) * (v₃ : K) * c₁ * c₂ * c₂ * s + (1062882 : K) * (v₃ : K) * c₁ * c₂ * c₂)) / ((512 : K) * s * s * s * s))]⟩,
       ⟨1, 0, [(-(1 : K))]⟩,
       ⟨1, -1, [(((-(128 : K) * s * s)) / ((27 : K) * c₁ * c₂ * (v₃ : K) * (((76 : K) * s) + (81 : K))))]⟩,
       ⟨1, -1, [((((128 : K) * s * s * s)) / ((81 : K) * (v₃ : K) * (((76 : K) * s) + (81 : K)) * c₂ * c₂))]⟩,
       ⟨⟨1, 0, [(-(1 : K))]⟩, ⟨1, -2, [((((16 : K) * s * s)) / ((81 : K) * c₁ * (v₃ : K) * (((76 : K) * s) + (81 : K))))]⟩, ⟨1, 1, [(((-(8 : K) * c₁ * s - (8 : K) * c₁)) / (c₂ * c₂))]⟩, ⟨1, -1, [((((128 : K) * s * s * s + (128 : K) * s * s)) / ((81 : K) * (v₃ : K) * (((76 : K) * s) + (81 : K)) * c₂ * c₂))]⟩⟩,
       ⟨⟨1, 0, [(-(1 : K))]⟩, ⟨1, -3, [(((-(64 : K) * c₂ * s * s * s)) / ((6561 : K) * (v₃ : K) * (((76 : K) * s) + (81 : K)) * c₁ * c₁))]⟩, ⟨1, 2, [((((162 : K) * c₁ * c₁)) / (c₂ * c₂ * c₂))]⟩, ⟨1, -1, [((((128 : K) * s * s * s)) / ((81 : K) * (v₃ : K) * (((76 : K) * s) + (81 : K)) * c₂ * c₂))]⟩⟩,
       ⟨⟨2, 1, [(((-(2052 : K) * (v₃ : K) * c₁ * c₂ * s - (2187 : K) * (v₃ : K) * c₁ * c₂)) / ((128 : K) * s * s)), ((((131328 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₂ * s * s - (26244 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₂ * s - (177147 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₂ + (109440 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₂ * s * s + (116640 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₂ * s + (46512 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₂ * s * s + (215784 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₂ * s + (177147 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₂ + (396720 : K) * (v₃ : K) * c₁ * c₁ * c₂ * s * s + (186624 : K) * (v₃ : K) * c₁ * c₁ * c₂ * s - (177147 : K) * (v₃ : K) * c₁ * c₁ * c₂)) / ((512 : K) * s * s * s))]⟩, ⟨2, 2, [(((-(18468 : K) * (v₃ : K) * c₁ * c₁ * c₂ * s - (19683 : K) * (v₃ : K) * c₁ * c₁ * c₂)) / ((1024 : K) * s * s * s)), ((((14201892 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₂ * s * s + (9152595 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₂ * s - (6377292 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₂ + (10268208 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₂ * s * s + (10943748 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₂ * s - (15623928 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₂ * s * s - (10668186 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₂ * s + (6377292 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₂ + (30084372 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₂ * s * s + (23560551 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₂ * s - (6377292 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₂)) / ((16384 : K) * s * s * s * s))]⟩, ⟨2, 1, [((((2052 : K) * (v₃ : K) * c₁ * s + (2187 : K) * (v₃ : K) * c₁)) / ((128 : K) * s * s)), (((-(131328 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * s * s + (26244 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * s + (177147 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ - (109440 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * s * s + (49572 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * s + (177147 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ - (46512 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * s * s - (381996 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * s - (354294 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ - (396720 : K) * (v₃ : K) * c₁ * c₁ * s * s - (186624 : K) * (v₃ : K) * c₁ * c₁ * s + (177147 : K) * (v₃ : K) * c₁ * c₁)) / ((512 : K) * s * s * s))]⟩, ⟨2, 2, [((((18468 : K) * (v₃ : K) * c₁ * c₁ * s + (19683 : K) * (v₃ : K) * c₁ * c₁)) / ((1024 : K) * s * s * s)), (((-(14201892 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * s * s - (9152595 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * s + (6377292 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ - (10268208 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * s * s - (4960116 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * s + (6377292 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ + (15623928 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * s * s + (4684554 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * s - (12754584 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ - (30084372 : K) * (v₃ : K) * c₁ * c₁ * c₁ * s * s - (17576919 : K) * (v₃ : K) * c₁ * c₁ * c₁ * s + (12754584 : K) * (v₃ : K) * c₁ * c₁ * c₁)) / ((16384 : K) * s * s * s * s))]⟩⟩⟩ := by
  dsimp (config := { zeta := true, beta := true, iota := true, proj := true }) only [B1StepStgCond]
  try generalize h__d3 : (((19 : K) * s * (v₁ : K)) - ((19 : K) * s * (v₂ : K)) - ((12 : K) * (v₁ : K)) + ((6 : K) * (v₂ : K)) + ((6 : K) * (v₃ : K)) - (6 : K)) = d__3 at *
  try generalize h__d4 : (((36 : K) * s * (v₂ : K)) - ((36 : K) * s * (v₃ : K)) + ((36 : K) * s) - ((19 : K) * (v₃ : K))) = d__4 at *
  try generalize h__d2 : (((2 : K) * (v₁ : K)) - (v₂ : K) - (v₃ : K) + (1 : K)) = d__2 at *
  try generalize h__d5 : (((76 : K) * s) + (81 : K)) = d__5 at *
  try generalize h__d9 : (s - (21 : K)) = d__9 at *
  try generalize h__d10 : (s - (3 : K)) = d__10 at *
  try generalize h__d6 : (s + (1 : K)) = d__6 at *
  try generalize h__d7 : (s - (1 : K)) = d__7 at *
  try generalize h__d8 : (s - (2 : K)) = d__8 at *
  refine ⟨⟨by omega, by omega, by omega, by omega, by omega, by omega,
      by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
      by omega, by omega, by omega, by omega⟩,
     ⟨by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (8 : K) ≠ 0)) hc1) hs_nz4) (mul_ne_zero (hc2) hc2))⟩, by b1_jp,
      (by b1_om), by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (hc1) hs) (mul_ne_zero (mul_ne_zero ((by norm_num : (3 : K) ≠ 0)) hc2) hc2))⟩, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (hc1) hs_nz4) ((by norm_num : (1296 : K) ≠ 0)))⟩, by b1_jp,
      (by b1_om), by b1_jp⟩,
     ⟨⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-1 : K) ≠ 0)) hs_nz4) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (8 : K) ≠ 0)) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-1 : K) ≠ 0)) hs_nz4) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (8 : K) ≠ 0)) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-1 : K) ≠ 0)) hs_nz4) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (8 : K) ≠ 0)) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-1 : K) ≠ 0)) hc1) hs_nz4) (mul_ne_zero ((by norm_num : (3 : K) ≠ 0)) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-1 : K) ≠ 0)) hc1) hs_nz4) (mul_ne_zero ((by norm_num : (3 : K) ≠ 0)) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      by b1_jp,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (3 : K) ≠ 0)) hc1) hc1) (mul_ne_zero (mul_ne_zero ((by norm_num : (8 : K) ≠ 0)) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩⟩,
     ⟨by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev⟩,
     ⟨by b1_jp, (by b1_om), by b1_jp, by b1_jp,
      by b1_jp, (by b1_om), by b1_jp,
      by b1_jp, by b1_jp, (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_zto, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (27 : K) ≠ 0)) hv_nz1) hs_nz4) hs_nz3) hc1) hc1) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (128 : K) ≠ 0)) hs) hc2) hc2) hc2) hc2))⟩, by b1_jp,
      (by b1_om), by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_zto, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-81 : K) ≠ 0)) hv_nz1) hs_nz4) hs_nz3) hc1) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (128 : K) ≠ 0)) hs) hs) hc2) hc2) hc2))⟩, by b1_jp⟩,
     ⟨⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-1 : K) ≠ 0)) hs) hs_nz4) hc1) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-1 : K) ≠ 0)) hs) hs_nz4) hc1) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-1 : K) ≠ 0)) hs) hs_nz4) hc1) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (by norm_num : (-1 : K) ≠ 0), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-27 : K) ≠ 0)) hc1) hc2) hv_nz1) hs_nz3) (mul_ne_zero (mul_ne_zero ((by norm_num : (128 : K) ≠ 0)) hs) hs)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (81 : K) ≠ 0)) hv_nz1) hs_nz3) hc2) hc2) (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (128 : K) ≠ 0)) hs) hs) hs)), by b1_om, by b1_om, by b1_eq⟩,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp⟩⟩

set_option linter.unusedVariables false in
set_option maxHeartbeats 6000000 in
private theorem c1a_Bm_lt1_L3_cond {K : Type u} [Field K] [CharZero K]
    (v₁ v₂ v₃ : ℤ) {c₁ c₂ s : K}
    (hc1 : c₁ ≠ 0) (hc2 : c₂ ≠ 0) (hs : s ≠ 0)
    (hv2 : v₂ ≤ -2)
    (hv3 : v₃ ≠ 0)
    (hd : v₃ ≤ v₁)
    (hcmp : v₁ - v₃ < -v₂ - 2)
    (hha : 2 * v₁ - v₂ - v₃ + 1 ≠ 0)
    (hv_nz1 : (v₃ : K) ≠ 0)
    (hv_nz2 : (((2 : K) * (v₁ : K)) - (v₂ : K) - (v₃ : K) + (1 : K)) ≠ 0)
    (hs_nz1 : (((19 : K) * s * (v₁ : K)) - ((19 : K) * s * (v₂ : K)) - ((12 : K) * (v₁ : K)) + ((6 : K) * (v₂ : K)) + ((6 : K) * (v₃ : K)) - (6 : K)) ≠ 0)
    (hs_nz2 : (((36 : K) * s * (v₂ : K)) - ((36 : K) * s * (v₃ : K)) + ((36 : K) * s) - ((19 : K) * (v₃ : K))) ≠ 0)
    (hs_nz3 : (((76 : K) * s) + (81 : K)) ≠ 0)
    (hs_nz4 : (s + (1 : K)) ≠ 0)
    (hs_nz5 : (s - (1 : K)) ≠ 0)
    (hs_nz6 : (s - (2 : K)) ≠ 0)
    (hs_nz7 : (s - (21 : K)) ≠ 0)
    (hs_nz8 : (s - (3 : K)) ≠ 0) :
    B1StepStgCond ⟨.XE (.TL), .XR, .XE (.TL), .XL, .XL, .XE (.TR), .XL, .XL, .XR, .XL, .XL, .XR, .XE (.TE 1), .XR, .XL, .XR⟩ (v₁) (v₂) (v₃) (c₁) c₂
      ⟨(-v₁ - 1), (-v₁ + v₃ - 1), (-v₁ - v₂ + v₃ - 1), (-v₁ - v₂ + 2 * v₃ - 2)⟩ ⟨(-v₃), (-v₁ + v₃ - 1), (-v₂), (-v₁ - v₂ + 2 * v₃ - 2)⟩ ⟨(v₂ - v₃ + 1), (v₂ + 1), 1, v₃⟩
      ⟨⟨2, 1, [(-(3 : K)), (-(24 : K) * (v₁ : K) * c₁ - (16 : K) * (v₂ : K) * c₁ + (40 : K) * (v₃ : K) * c₁ - (40 : K) * c₁)]⟩, ⟨2, 2, [(-(6 : K) * c₁), (-(48 : K) * (v₁ : K) * c₁ * c₁ - (32 : K) * (v₂ : K) * c₁ * c₁ + (80 : K) * (v₃ : K) * c₁ * c₁ - (80 : K) * c₁ * c₁)]⟩, ⟨2, 1, [(((3 : K)) / (c₂)), ((((24 : K) * (v₁ : K) * c₁ + (40 : K) * (v₂ : K) * c₁ - (64 : K) * (v₃ : K) * c₁ + (40 : K) * c₁)) / (c₂))]⟩, ⟨2, 2, [((((6 : K) * c₁)) / (c₂)), ((((48 : K) * (v₁ : K) * c₁ * c₁ + (80 : K) * (v₂ : K) * c₁ * c₁ - (128 : K) * (v₃ : K) * c₁ * c₁ + (128 : K) * c₁ * c₁)) / (c₂))]⟩⟩
      ⟨⟨2, 0, [(((-(19 : K))) / ((3 : K))), (((-(1539 : K) * (v₁ : K) * c₁ - (116 : K) * (v₂ : K) * c₁ + (1655 : K) * (v₃ : K) * c₁ - (1655 : K) * c₁)) / ((9 : K)))]⟩, ⟨2, 2, [(((-(57 : K) * c₁)) / ((2 : K))), (((-(1995 : K) * (v₁ : K) * c₁ * c₁ - (420 : K) * (v₂ : K) * c₁ * c₁ + (2415 : K) * (v₃ : K) * c₁ * c₁ - (2415 : K) * c₁ * c₁)) / ((2 : K)))]⟩, ⟨2, 0, [(((16 : K)) / ((3 : K) * c₂)), ((((1539 : K) * (v₁ : K) * c₁ + (1412 : K) * (v₂ : K) * c₁ - (3194 : K) * (v₃ : K) * c₁ + (1655 : K) * c₁)) / ((9 : K) * c₂))]⟩, ⟨2, 2, [((((24 : K) * c₁)) / (c₂)), ((((1923 : K) * (v₁ : K) * c₁ * c₁ + (1668 : K) * (v₂ : K) * c₁ * c₁ - (3834 : K) * (v₃ : K) * c₁ * c₁ + (3591 : K) * c₁ * c₁)) / ((2 : K) * c₂))]⟩⟩
      ⟨⟨2, 1, [(((-(2052 : K) * (v₃ : K) * c₁ * c₂ * s - (2187 : K) * (v₃ : K) * c₁ * c₂)) / ((128 : K) * s * s)), ((((131328 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₂ * s * s - (26244 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₂ * s - (177147 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₂ + (109440 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₂ * s * s + (116640 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₂ * s + (46512 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₂ * s * s + (215784 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₂ * s + (177147 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₂ + (396720 : K) * (v₃ : K) * c₁ * c₁ * c₂ * s * s + (186624 : K) * (v₃ : K) * c₁ * c₁ * c₂ * s - (177147 : K) * (v₃ : K) * c₁ * c₁ * c₂)) / ((512 : K) * s * s * s))]⟩, ⟨2, 2, [(((-(18468 : K) * (v₃ : K) * c₁ * c₁ * c₂ * s - (19683 : K) * (v₃ : K) * c₁ * c₁ * c₂)) / ((1024 : K) * s * s * s)), ((((14201892 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₂ * s * s + (9152595 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₂ * s - (6377292 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₂ + (10268208 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₂ * s * s + (10943748 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₂ * s - (15623928 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₂ * s * s - (10668186 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₂ * s + (6377292 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₂ + (30084372 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₂ * s * s + (23560551 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₂ * s - (6377292 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₂)) / ((16384 : K) * s * s * s * s))]⟩, ⟨2, 1, [((((2052 : K) * (v₃ : K) * c₁ * s + (2187 : K) * (v₃ : K) * c₁)) / ((128 : K) * s * s)), (((-(131328 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * s * s + (26244 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * s + (177147 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ - (109440 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * s * s + (49572 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * s + (177147 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ - (46512 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * s * s - (381996 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * s - (354294 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ - (396720 : K) * (v₃ : K) * c₁ * c₁ * s * s - (186624 : K) * (v₃ : K) * c₁ * c₁ * s + (177147 : K) * (v₃ : K) * c₁ * c₁)) / ((512 : K) * s * s * s))]⟩, ⟨2, 2, [((((18468 : K) * (v₃ : K) * c₁ * c₁ * s + (19683 : K) * (v₃ : K) * c₁ * c₁)) / ((1024 : K) * s * s * s)), (((-(14201892 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * s * s - (9152595 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * s + (6377292 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ - (10268208 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * s * s - (4960116 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * s + (6377292 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ + (15623928 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * s * s + (4684554 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * s - (12754584 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ - (30084372 : K) * (v₃ : K) * c₁ * c₁ * c₁ * s * s - (17576919 : K) * (v₃ : K) * c₁ * c₁ * c₁ * s + (12754584 : K) * (v₃ : K) * c₁ * c₁ * c₁)) / ((16384 : K) * s * s * s * s))]⟩⟩
      ⟨(-v₃), (v₁ - v₂ - v₃), 1, (v₁ - v₂)⟩ ⟨(-v₁ - 1), (v₁ - v₃ + 1), (-v₁ - v₂ + v₃ - 1), (v₁ - v₂)⟩ ⟨(-2 * v₁ + v₂ + v₃ - 1), (-2 * v₁ + v₂ + 2 * v₃ - 1), (-2 * v₁ + 2 * v₃ - 1), (-2 * v₁ + 3 * v₃ - 2)⟩
      ⟨⟨2, 3, [(((-(18 : K) * c₁)) / (c₂)), (((-(288 : K) * (v₁ : K) * c₁ * c₁ - (336 : K) * (v₂ : K) * c₁ * c₁ + (624 : K) * (v₃ : K) * c₁ * c₁ - (624 : K) * c₁ * c₁)) / (c₂))]⟩,
       ⟨2, 2, [(((-(152 : K) * c₁)) / (c₂)), (((-(61161 : K) * (v₁ : K) * c₁ * c₁ - (33548 : K) * (v₂ : K) * c₁ * c₁ + (99326 : K) * (v₃ : K) * c₁ * c₁ - (94709 : K) * c₁ * c₁)) / ((6 : K) * c₂))]⟩,
       ⟨2, 3, [(((-(37896336 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₂ * s * s - (80779032 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₂ * s - (43046721 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₂)) / ((131072 : K) * s * s * s * s * s)), ((((38843744400 : K) * (v₁ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₂ * s * s * s + (58241682072 : K) * (v₁ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₂ * s * s - (8221923711 : K) * (v₁ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₂ * s - (27894275208 : K) * (v₁ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₂ + (29154914496 : K) * (v₂ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₂ * s * s * s + (49867589088 : K) * (v₂ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₂ * s * s + (6944870988 : K) * (v₂ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₂ * s - (13947137604 : K) * (v₂ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₂ - (28624365792 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₂ * s * s * s - (24179856912 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₂ * s * s + (46002595842 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₂ * s + (41841412812 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₂ + (91039631184 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₂ * s * s * s + (146883206520 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₂ * s * s + (13875393069 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₂ * s - (41841412812 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₂)) / ((2097152 : K) * s * s * s * s * s * s))]⟩,
       ⟨2, 1, [(19 : K), ((665 : K) * (v₁ : K) * c₁ + (140 : K) * (v₂ : K) * c₁ - (805 : K) * (v₃ : K) * c₁ + (805 : K) * c₁)]⟩,
       ⟨2, 2, [(((-(6156 : K) * (v₃ : K) * c₁ * s - (6561 : K) * (v₃ : K) * c₁)) / ((128 : K) * s * s)), ((((196992 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * s * s - (288684 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * s - (531441 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ + (664848 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * s * s + (1207224 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * s + (531441 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ + (861840 : K) * (v₃ : K) * c₁ * c₁ * s * s + (357696 : K) * (v₃ : K) * c₁ * c₁ * s - (373977 : K) * (v₃ : K) * c₁ * c₁)) / ((512 : K) * s * s * s))]⟩,
       ⟨2, 3, [(((-(18468 : K) * (v₃ : K) * c₁ * c₁ * s - (19683 : K) * (v₃ : K) * c₁ * c₁)) / ((64 : K) * c₂ * s * s * s)), ((((590976 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * s * s - (866052 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * s - (1594323 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ - (1495908 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * s - (1594323 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ + (1994544 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * s * s + (5117580 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * s + (3188646 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ + (3989088 : K) * (v₃ : K) * c₁ * c₁ * c₁ * s * s + (629856 : K) * (v₃ : K) * c₁ * c₁ * c₁ * s - (3188646 : K) * (v₃ : K) * c₁ * c₁ * c₁)) / ((256 : K) * c₂ * s * s * s * s))]⟩,
       ⟨2, 3, [((((6156 : K) * (v₃ : K) * c₁ * c₁ * s + (6561 : K) * (v₃ : K) * c₁ * c₁)) / ((64 : K) * c₂ * s * s)), (((-(196992 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * s * s + (288684 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * s + (531441 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ + (498636 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * s + (531441 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ - (664848 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * s * s - (1705860 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * s - (1062882 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ - (664848 : K) * (v₃ : K) * c₁ * c₁ * c₁ * s * s - (147744 : K) * (v₃ : K) * c₁ * c₁ * c₁ * s + (373977 : K) * (v₃ : K) * c₁ * c₁ * c₁)) / ((256 : K) * c₂ * s * s * s))]⟩,
       ⟨2, 4, [((((55404 : K) * (v₃ : K) * c₁ * c₁ * c₁ * s + (59049 : K) * (v₃ : K) * c₁ * c₁ * c₁)) / ((128 : K) * c₂ * s * s * s)), (((-(1772928 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s * s + (2598156 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s + (4782969 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ + (4487724 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s + (4782969 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ - (5983632 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s * s - (15352740 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s - (9565938 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ - (5983632 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s * s + (4487724 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s + (9565938 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁)) / ((512 : K) * c₂ * s * s * s * s))]⟩,
       ⟨2, 4, [(((-(116964 : K) * (v₃ : K) * c₁ * c₁ * s - (124659 : K) * (v₃ : K) * c₁ * c₁)) / ((64 : K) * s * s)), (((-(12632112 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * s * s - (22937256 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * s - (10097379 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ - (3447360 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * s * s - (3674160 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * s + (32454432 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * s * s + (44063676 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * s + (10097379 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ - (7190208 : K) * (v₃ : K) * c₁ * c₁ * c₁ * s * s - (21126420 : K) * (v₃ : K) * c₁ * c₁ * c₁ * s - (10097379 : K) * (v₃ : K) * c₁ * c₁ * c₁)) / ((256 : K) * s * s * s))]⟩,
       ⟨2, 7, [(((-(341067024 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (727011288 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s - (387420489 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / ((8192 : K) * c₂ * s * s * s * s * s)), ((((21828289536 : K) * (v₁ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s - (8724135456 : K) * (v₁ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (92980917360 : K) * (v₁ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s - (62762119218 : K) * (v₁ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (27626428944 : K) * (v₂ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (58887914328 : K) * (v₂ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s - (31381059609 : K) * (v₂ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (73670477184 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s + (239913725040 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s + (260346568608 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s + (94143178827 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (73670477184 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s + (50890790160 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (117775828656 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s - (94143178827 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / ((32768 : K) * c₂ * s * s * s * s * s * s))]⟩,
       ⟨2, 6, [((((1052676 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s + (1121931 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁)) / ((64 : K) * c₂ * s * s * s)), ((((113689008 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s + (206435304 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s + (90876411 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (31026240 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s + (118334196 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s + (90876411 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (292089888 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (481839840 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s - (181752822 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (64711872 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s + (275404536 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s + (181752822 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / ((256 : K) * c₂ * s * s * s * s))]⟩,
       ⟨2, 5, [(((-(1052676 : K) * (v₃ : K) * c₁ * c₁ * c₁ * s - (1121931 : K) * (v₃ : K) * c₁ * c₁ * c₁)) / ((128 : K) * s * s * s)), (((-(113689008 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s * s - (206435304 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s - (90876411 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ - (31026240 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s * s - (33067440 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s + (292089888 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s * s + (396573084 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s + (90876411 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ - (64711872 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s * s - (190137780 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s - (90876411 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁)) / ((512 : K) * s * s * s * s))]⟩,
       ⟨2, 5, [(((-(350892 : K) * (v₃ : K) * c₁ * c₁ * c₁ * s - (373977 : K) * (v₃ : K) * c₁ * c₁ * c₁)) / ((128 : K) * s * s)), (((-(37896336 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s * s - (68811768 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s - (30292137 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ - (10342080 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s * s - (11022480 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s + (97363296 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s * s + (132191028 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s + (30292137 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ - (21570624 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s * s - (71800668 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s - (39267585 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁)) / ((512 : K) * s * s * s))]⟩,
       ⟨2, 8, [(((-(6480273456 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (13813214472 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s - (7360989291 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / ((8192 : K) * c₂ * s * s * s * s * s)), (((-(492500782656 : K) * (v₁ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s - (2099608599744 : K) * (v₁ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (2797175930580 : K) * (v₁ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s - (1192480265142 : K) * (v₁ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (190997533440 : K) * (v₂ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s - (932028471216 : K) * (v₂ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (1335825846072 : K) * (v₂ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s - (596240132571 : K) * (v₂ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (2497974883776 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s + (6899337123120 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s + (6194078778132 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s + (1788720397713 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (301503249216 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s - (1374051334320 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (3485234719044 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s - (1788720397713 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / ((32768 : K) * c₂ * s * s * s * s * s * s))]⟩,
       ⟨2, 2, [((38 : K) * c₁), ((1330 : K) * (v₁ : K) * c₁ * c₁ + (280 : K) * (v₂ : K) * c₁ * c₁ - (1610 : K) * (v₃ : K) * c₁ * c₁ + (1610 : K) * c₁ * c₁)]⟩,
       ⟨2, 3, [(((-(6156 : K) * (v₃ : K) * c₁ * c₁ * s - (6561 : K) * (v₃ : K) * c₁ * c₁)) / ((64 : K) * s * s)), ((((196992 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * s * s - (288684 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * s - (531441 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ + (664848 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * s * s + (1207224 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * s + (531441 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ + (664848 : K) * (v₃ : K) * c₁ * c₁ * c₁ * s * s - (531441 : K) * (v₃ : K) * c₁ * c₁ * c₁)) / ((256 : K) * s * s * s))]⟩,
       ⟨2, -3, [(((-(64 : K) * c₂ * s * s * s)) / ((243 : K) * (v₃ : K) * (((76 : K) * s) + (81 : K)) * c₁ * c₁)), (((-(38912 : K) * (v₁ : K) * c₂ * s * s * s * s + (57024 : K) * (v₁ : K) * c₂ * s * s * s + (104976 : K) * (v₁ : K) * c₂ * s * s + (98496 : K) * (v₂ : K) * c₂ * s * s * s + (104976 : K) * (v₂ : K) * c₂ * s * s - (131328 : K) * (v₃ : K) * c₂ * s * s * s * s - (336960 : K) * (v₃ : K) * c₂ * s * s * s - (209952 : K) * (v₃ : K) * c₂ * s * s - (131328 : K) * c₂ * s * s * s * s + (69312 : K) * c₂ * s * s * s + (178848 : K) * c₂ * s * s)) / ((243 : K) * c₁ * (v₃ : K) * (((76 : K) * s) + (81 : K)) * (((76 : K) * s) + (81 : K))))]⟩,
       ⟨2, 1, [((((9 : K) * c₁)) / ((2 : K) * s))]⟩,
       ⟨2, 0, [(1 : K), (((-(8 : K) * c₁ * s - (6 : K) * c₁)) / (s))]⟩,
       ⟨2, 0, [(1 : K), (((-(27 : K) * c₁ * s + (6 : K) * c₁)) / (s))]⟩,
       ⟨2, 0, [(1 : K), (((-(105 : K) * c₁)) / ((4 : K) * s))]⟩,
       ⟨2, 0, [c₁, (((-(8 : K) * (v₁ : K) * c₁ * c₁ * s - (6 : K) * (v₁ : K) * c₁ * c₁)) / (s))]⟩,
       ⟨2, 0, [c₂, (((-(8 : K) * (v₂ : K) * c₁ * c₂ * s - (6 : K) * (v₂ : K) * c₁ * c₂)) / (s))]⟩,
       ⟨1, 0, [(1 : K)]⟩,
       ⟨2, 0, [c₁, (((-(27 : K) * (v₁ : K) * c₁ * c₁ * s + (6 : K) * (v₁ : K) * c₁ * c₁)) / (s))]⟩,
       ⟨2, 0, [c₂, (((-(27 : K) * (v₂ : K) * c₁ * c₂ * s + (6 : K) * (v₂ : K) * c₁ * c₂)) / (s))]⟩,
       ⟨1, 0, [(1 : K)]⟩,
       ⟨1, 0, [c₁]⟩,
       ⟨2, 0, [c₂, (((-(105 : K) * (v₂ : K) * c₁ * c₂)) / ((4 : K) * s))]⟩,
       ⟨2, 0, [(1 : K), (((-(105 : K) * (v₃ : K) * c₁)) / ((4 : K) * s))]⟩,
       ⟨2, 2, [(((-(6156 : K) * (v₃ : K) * c₁ * c₁ * s - (6561 : K) * (v₃ : K) * c₁ * c₁)) / ((128 : K) * s * s)), ((((393984 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * s * s + (69012 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * s - (373977 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ + (664848 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * s * s + (1207224 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * s + (531441 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ + (861840 : K) * (v₃ : K) * c₁ * c₁ * c₁ * s * s + (357696 : K) * (v₃ : K) * c₁ * c₁ * c₁ * s - (373977 : K) * (v₃ : K) * c₁ * c₁ * c₁)) / ((512 : K) * s * s * s))]⟩,
       ⟨2, 2, [(((-(6156 : K) * (v₃ : K) * c₁ * c₂ * s - (6561 : K) * (v₃ : K) * c₁ * c₂)) / ((128 : K) * s * s)), ((((196992 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₂ * s * s - (288684 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₂ * s - (531441 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₂ + (196992 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₂ * s * s + (357696 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₂ * s + (157464 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₂ + (664848 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₂ * s * s + (1207224 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₂ * s + (531441 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₂ + (861840 : K) * (v₃ : K) * c₁ * c₁ * c₂ * s * s + (357696 : K) * (v₃ : K) * c₁ * c₁ * c₂ * s - (373977 : K) * (v₃ : K) * c₁ * c₁ * c₂)) / ((512 : K) * s * s * s))]⟩,
       ⟨2, 5, [(((-(37896336 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₂ * s * s - (80779032 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₂ * s - (43046721 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₂)) / ((8192 : K) * s * s * s * s)), ((((1212682752 : K) * (v₁ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₂ * s * s * s - (484674192 : K) * (v₁ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₂ * s * s - (5165606520 : K) * (v₁ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₂ * s - (3486784401 : K) * (v₁ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₂ + (606341376 : K) * (v₂ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₂ * s * s * s + (1747220544 : K) * (v₂ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₂ * s * s + (1658095920 : K) * (v₂ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₂ * s + (516560652 : K) * (v₂ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₂ + (4092804288 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₂ * s * s * s + (11793738672 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₂ * s * s + (11192147460 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₂ * s + (3486784401 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₂ + (4699145664 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₂ * s * s * s + (6109288272 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₂ * s * s - (1613454876 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₂ * s - (2970223749 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₂)) / ((16384 : K) * s * s * s * s * s))]⟩,
       ⟨2, 3, [(((-(18468 : K) * (v₃ : K) * c₁ * c₁ * c₁ * s - (19683 : K) * (v₃ : K) * c₁ * c₁ * c₁)) / ((64 : K) * c₂ * s * s * s)), ((((2585520 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s * s + (816480 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s - (2066715 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ - (1495908 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s - (1594323 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ + (1994544 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s * s + (5117580 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s + (3188646 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ + (3989088 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s * s + (629856 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s - (3188646 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁)) / ((256 : K) * c₂ * s * s * s * s))]⟩,
       ⟨2, 3, [(((-(18468 : K) * (v₃ : K) * c₁ * c₁ * s - (19683 : K) * (v₃ : K) * c₁ * c₁)) / ((64 : K) * s * s * s)), ((((590976 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * s * s - (866052 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * s - (1594323 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ + (1994544 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * s * s + (186624 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * s - (2066715 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ + (1994544 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * s * s + (5117580 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * s + (3188646 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ + (3989088 : K) * (v₃ : K) * c₁ * c₁ * c₁ * s * s + (629856 : K) * (v₃ : K) * c₁ * c₁ * c₁ * s - (3188646 : K) * (v₃ : K) * c₁ * c₁ * c₁)) / ((256 : K) * s * s * s * s))]⟩,
       ⟨2, 4, [((((55404 : K) * (v₃ : K) * c₁ * c₁ * c₁ * s + (59049 : K) * (v₃ : K) * c₁ * c₁ * c₁)) / ((128 : K) * c₂ * s * s * s)), (((-(1772928 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s * s + (2598156 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s + (4782969 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ + (4487724 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s + (4782969 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ - (5983632 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s * s - (21170160 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s - (15766083 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ - (5983632 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s * s + (4487724 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s + (9565938 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁)) / ((512 : K) * c₂ * s * s * s * s))]⟩,
       ⟨2, 7, [((((341067024 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s + (727011288 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s + (387420489 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / ((8192 : K) * c₂ * s * s * s * s * s)), (((-(21828289536 : K) * (v₁ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s + (8724135456 : K) * (v₁ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s + (92980917360 : K) * (v₁ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s + (62762119218 : K) * (v₁ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (19440820368 : K) * (v₂ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s + (41439643416 : K) * (v₂ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s + (22082967873 : K) * (v₂ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (73670477184 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s - (267540153984 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (319234482936 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s - (125524238436 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (73670477184 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s - (59076398736 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s + (100327557744 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s + (84845087091 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / ((32768 : K) * c₂ * s * s * s * s * s * s))]⟩,
       ⟨1, 4, [((((55404 : K) * (v₃ : K) * c₁ * c₁ * c₁ * s + (59049 : K) * (v₃ : K) * c₁ * c₁ * c₁)) / ((128 : K) * c₂ * s * s * s))]⟩,
       ⟨2, 10, [((((6298825799232 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s + (20139666700176 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s + (21464644772556 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s + (7625597484987 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / ((524288 : K) * c₂ * s * s * s * s * s * s * s * s)), (((-(604687276726272 : K) * (v₁ : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s - (402793334003520 : K) * (v₁ : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s + (2833333109977392 : K) * (v₁ : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s + (4483851321172356 : K) * (v₁ : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s + (1853020188851841 : K) * (v₁ : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (680273186317056 : K) * (v₂ : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s - (1154674224143424 : K) * (v₂ : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s + (944444369992464 : K) * (v₂ : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s + (2653707924775476 : K) * (v₂ : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s + (1235346792567894 : K) * (v₂ : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (2040819558951168 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s - (9586481349283776 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s - (16742422922593680 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (12902510944598004 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s - (3706040377703682 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (2721092745268224 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s - (5656014050563008 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s - (225776263533552 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s + (5615828903388204 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s + (2905352641780047 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / ((2097152 : K) * c₂ * s * s * s * s * s * s * s * s * s))]⟩,
       ⟨1, 9, [(((-(2099608599744 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s - (6713222233392 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (7154881590852 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s - (2541865828329 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / ((1048576 : K) * c₂ * s * s * s * s * s * s * s))]⟩,
       ⟨1, 13, [((((736735860781371648 : K) * (v₁ : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s * s + (2675514441784981248 : K) * (v₁ : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s + (3037504811053944672 : K) * (v₁ : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s + (396409059659564208 : K) * (v₁ : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (1302673192762844223 : K) * (v₁ : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s - (600378541187996484 : K) * (v₁ : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (736735860781371648 : K) * (v₂ : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s * s - (2908167871505414400 : K) * (v₂ : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s - (4029343116704212320 : K) * (v₂ : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s - (1982045298297821040 : K) * (v₂ : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s + (176036917940924895 : K) * (v₂ : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s + (300189270593998242 : K) * (v₂ : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (232653429720433152 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s + (991838305650267648 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s + (1585636238638256832 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s + (1126636274821919328 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s + (300189270593998242 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (232653429720433152 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s - (991838305650267648 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s - (1585636238638256832 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (1126636274821919328 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s - (300189270593998242 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / ((67108864 : K) * c₂ * s * s * s * s * s * s * s * s * s * s * s))]⟩,
       ⟨1, 12, [((((12925190540024064 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s + (55102128091681536 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s + (88090902146569824 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s + (62590904156773296 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s + (16677181699666569 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / ((67108864 : K) * s * s * s * s * s * s * s * s * s))]⟩,
       ⟨1, 10, [((((6298825799232 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s + (20139666700176 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s + (21464644772556 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s + (7625597484987 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / ((524288 : K) * c₂ * s * s * s * s * s * s * s * s))]⟩,
       ⟨1, 9, [(((-(2099608599744 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s - (6713222233392 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (7154881590852 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s - (2541865828329 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / ((1048576 : K) * s * s * s * s * s * s * s))]⟩,
       ⟨1, 4, [((((350892 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * s * s + (152361 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * s - (236196 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ - (350892 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * s * s - (263169 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * s + (118098 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ + (110808 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * s + (118098 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ - (110808 : K) * (v₃ : K) * c₁ * c₁ * c₁ * s - (118098 : K) * (v₃ : K) * c₁ * c₁ * c₁)) / ((64 : K) * s * s * s * s))]⟩,
       ⟨1, 3, [((((6156 : K) * (v₃ : K) * c₁ * c₂ * s + (6561 : K) * (v₃ : K) * c₁ * c₂)) / ((64 : K) * s * s))]⟩,
       ⟨1, 0, [(((-c₂)) / (c₁))]⟩,
       ⟨1, -4, [((((64 : K) * s * s * s * s)) / ((243 : K) * (v₃ : K) * c₁ * c₁ * c₁ * (((19 : K) * s * (v₁ : K)) - ((19 : K) * s * (v₂ : K)) - ((12 : K) * (v₁ : K)) + ((6 : K) * (v₂ : K)) + ((6 : K) * (v₃ : K)) - (6 : K)) * (((76 : K) * s) + (81 : K))))]⟩,
       ⟨1, -3, [((((64 : K) * s * s)) / ((81 : K) * c₁ * c₂ * (v₃ : K) * (((76 : K) * s) + (81 : K))))]⟩,
       ⟨1, 0, [(((-c₁)) / (c₂))]⟩,
       ⟨⟨1, -3, [((((1216 : K) * s * s * s * s)) / ((243 : K) * (v₃ : K) * c₁ * c₁ * c₁ * (((19 : K) * s * (v₁ : K)) - ((19 : K) * s * (v₂ : K)) - ((12 : K) * (v₁ : K)) + ((6 : K) * (v₂ : K)) + ((6 : K) * (v₃ : K)) - (6 : K)) * (((76 : K) * s) + (81 : K))))]⟩, ⟨1, -1, [((((2432 : K) * s * s)) / ((81 : K) * c₂ * (v₃ : K) * (((76 : K) * s) + (81 : K))))]⟩, ⟨1, -2, [(((-s * s)) / ((6 : K) * c₁ * c₁ * (((19 : K) * s * (v₁ : K)) - ((19 : K) * s * (v₂ : K)) - ((12 : K) * (v₁ : K)) + ((6 : K) * (v₂ : K)) + ((6 : K) * (v₃ : K)) - (6 : K))))]⟩, ⟨1, 0, [(((-c₁)) / (c₂))]⟩⟩,
       ⟨⟨1, 4, [((((350892 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * s * s + (152361 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * s - (236196 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ - (350892 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * s * s - (263169 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * s + (118098 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ + (110808 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * s + (118098 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ - (110808 : K) * (v₃ : K) * c₁ * c₁ * c₁ * s - (118098 : K) * (v₃ : K) * c₁ * c₁ * c₁)) / ((64 : K) * s * s * s * s))]⟩, ⟨1, 1, [((((19 : K) * (v₁ : K) * c₁ * c₁ * s - (12 : K) * (v₁ : K) * c₁ * c₁ - (19 : K) * (v₂ : K) * c₁ * c₁ * s + (6 : K) * (v₂ : K) * c₁ * c₁ + (6 : K) * (v₃ : K) * c₁ * c₁ - (6 : K) * c₁ * c₁)) / (s))]⟩, ⟨1, 3, [(((-(18468 : K) * (v₃ : K) * c₁ * c₁ * s - (19683 : K) * (v₃ : K) * c₁ * c₁)) / ((64 : K) * c₂ * s * s * s))]⟩, ⟨1, 0, [(((-c₁)) / (c₂))]⟩⟩,
       ⟨⟨1, 3, [((((6156 : K) * (v₃ : K) * c₁ * c₂ * s + (6561 : K) * (v₃ : K) * c₁ * c₂)) / ((64 : K) * s * s))]⟩, ⟨1, 4, [((((55404 : K) * (v₃ : K) * c₁ * c₁ * c₂ * s + (59049 : K) * (v₃ : K) * c₁ * c₁ * c₂)) / ((128 : K) * s * s * s))]⟩, ⟨1, 3, [(((-(6156 : K) * (v₃ : K) * c₁ * s - (6561 : K) * (v₃ : K) * c₁)) / ((64 : K) * s * s))]⟩, ⟨1, 4, [(((-(55404 : K) * (v₃ : K) * c₁ * c₁ * s - (59049 : K) * (v₃ : K) * c₁ * c₁)) / ((128 : K) * s * s * s))]⟩⟩⟩ := by
  dsimp (config := { zeta := true, beta := true, iota := true, proj := true }) only [B1StepStgCond]
  try generalize h__d3 : (((19 : K) * s * (v₁ : K)) - ((19 : K) * s * (v₂ : K)) - ((12 : K) * (v₁ : K)) + ((6 : K) * (v₂ : K)) + ((6 : K) * (v₃ : K)) - (6 : K)) = d__3 at *
  try generalize h__d4 : (((36 : K) * s * (v₂ : K)) - ((36 : K) * s * (v₃ : K)) + ((36 : K) * s) - ((19 : K) * (v₃ : K))) = d__4 at *
  try generalize h__d2 : (((2 : K) * (v₁ : K)) - (v₂ : K) - (v₃ : K) + (1 : K)) = d__2 at *
  try generalize h__d5 : (((76 : K) * s) + (81 : K)) = d__5 at *
  try generalize h__d9 : (s - (21 : K)) = d__9 at *
  try generalize h__d10 : (s - (3 : K)) = d__10 at *
  try generalize h__d6 : (s + (1 : K)) = d__6 at *
  try generalize h__d7 : (s - (1 : K)) = d__7 at *
  try generalize h__d8 : (s - (2 : K)) = d__8 at *
  refine ⟨⟨by omega, by omega, by omega, by omega, by omega, by omega,
      by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
      by omega, by omega, by omega, by omega⟩,
     ⟨by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-81 : K) ≠ 0)) hc1) hv_nz1) hs_nz3) (mul_ne_zero (mul_ne_zero ((by norm_num : (128 : K) ≠ 0)) hs) hs))⟩, by b1_jp,
      (by b1_om), by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (81 : K) ≠ 0)) hv_nz1) hs_nz3) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (64 : K) ≠ 0)) hc2) hs) hs))⟩, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-4617 : K) ≠ 0)) hv_nz1) hs_nz3) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero ((by norm_num : (128 : K) ≠ 0)) hs) hs))⟩, by b1_jp,
      (by b1_om), by b1_jp⟩,
     ⟨⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-1121931 : K) ≠ 0)) hv_nz1) hv_nz1) hs_nz3) hs_nz3) hc1) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (8192 : K) ≠ 0)) hc2) hs) hs) hs) hs) hs)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-1121931 : K) ≠ 0)) hv_nz1) hv_nz1) hs_nz3) hs_nz3) hc1) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (8192 : K) ≠ 0)) hc2) hs) hs) hs) hs) hs)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-1121931 : K) ≠ 0)) hv_nz1) hv_nz1) hs_nz3) hs_nz3) hc1) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (8192 : K) ≠ 0)) hc2) hs) hs) hs) hs) hs)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-1539 : K) ≠ 0)) hv_nz1) hs_nz3) hc1) hc1) (mul_ne_zero (mul_ne_zero ((by norm_num : (64 : K) ≠ 0)) hs) hs)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-1539 : K) ≠ 0)) hv_nz1) hs_nz3) hc1) hc1) (mul_ne_zero (mul_ne_zero ((by norm_num : (64 : K) ≠ 0)) hs) hs)), by b1_om, by b1_om, by b1_eq⟩,
      by b1_jp,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (729 : K) ≠ 0)) hv_nz1) hs_nz3) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (128 : K) ≠ 0)) hc2) hs) hs) hs)), by b1_om, by b1_om, by b1_eq⟩⟩,
     ⟨by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev⟩,
     ⟨by b1_jp, (by b1_om), by b1_jp, by b1_jp,
      by b1_jp, (by b1_om), by b1_jp,
      by b1_jp, by b1_jp, (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_zto, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (1162261467 : K) ≠ 0)) hv_nz1) hv_nz1) hv_nz1) hv_nz1) hc1) hc1) hc1) hc1) hc1) hc1) hc1) hc1) hc1) hc1) hs_nz1) hs_nz3) hs_nz3) hs_nz3) hs_nz3) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (67108864 : K) ≠ 0)) hc2) hs) hs) hs) hs) hs) hs) hs) hs) hs) hs) hs))⟩, by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp⟩,
     ⟨⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (4782969 : K) ≠ 0)) hv_nz1) hv_nz1) hv_nz1) hs_nz3) hs_nz3) hs_nz3) hc1) hc1) hc1) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (1048576 : K) ≠ 0)) hc2) hs) hs) hs) hs) hs) hs) hs)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (4782969 : K) ≠ 0)) hv_nz1) hv_nz1) hv_nz1) hs_nz3) hs_nz3) hs_nz3) hc1) hc1) hc1) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (1048576 : K) ≠ 0)) hc2) hs) hs) hs) hs) hs) hs) hs)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (4782969 : K) ≠ 0)) hv_nz1) hv_nz1) hv_nz1) hs_nz3) hs_nz3) hs_nz3) hc1) hc1) hc1) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (1048576 : K) ≠ 0)) hc2) hs) hs) hs) hs) hs) hs) hs)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (243 : K) ≠ 0)) hv_nz1) hc1) hc1) hc1) hs_nz1) hs_nz3) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (64 : K) ≠ 0)) hs) hs) hs) hs)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (81 : K) ≠ 0)) hc1) hc2) hv_nz1) hs_nz3) (mul_ne_zero (mul_ne_zero ((by norm_num : (64 : K) ≠ 0)) hs) hs)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero ((by norm_num : (-1 : K) ≠ 0)) hc2) (hc1)), by b1_om, by b1_om, by b1_eq⟩,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp⟩⟩

set_option linter.unusedVariables false in
set_option maxHeartbeats 6000000 in
private theorem c1a_Bm_lt1_R0_cond {K : Type u} [Field K] [CharZero K]
    (v₁ v₂ v₃ : ℤ) {c₁ c₂ s : K}
    (hc1 : c₁ ≠ 0) (hc2 : c₂ ≠ 0) (hs : s ≠ 0)
    (hv2 : v₂ ≤ -2)
    (hv3 : v₃ ≠ 0)
    (hd : v₃ ≤ v₁)
    (hcmp : v₁ - v₃ < -v₂ - 2)
    (hha : 2 * v₁ - v₂ - v₃ + 1 ≠ 0)
    (hv_nz1 : (v₃ : K) ≠ 0)
    (hv_nz2 : (((2 : K) * (v₁ : K)) - (v₂ : K) - (v₃ : K) + (1 : K)) ≠ 0)
    (hs_nz1 : (((19 : K) * s * (v₁ : K)) - ((19 : K) * s * (v₂ : K)) - ((12 : K) * (v₁ : K)) + ((6 : K) * (v₂ : K)) + ((6 : K) * (v₃ : K)) - (6 : K)) ≠ 0)
    (hs_nz2 : (((36 : K) * s * (v₂ : K)) - ((36 : K) * s * (v₃ : K)) + ((36 : K) * s) - ((19 : K) * (v₃ : K))) ≠ 0)
    (hs_nz3 : (((76 : K) * s) + (81 : K)) ≠ 0)
    (hs_nz4 : (s + (1 : K)) ≠ 0)
    (hs_nz5 : (s - (1 : K)) ≠ 0)
    (hs_nz6 : (s - (2 : K)) ≠ 0)
    (hs_nz7 : (s - (21 : K)) ≠ 0)
    (hs_nz8 : (s - (3 : K)) ≠ 0) :
    B1StepStgCond ⟨.XE (.TL), .XR, .XE (.TL), .XL, .XL, .XE (.TR), .XL, .XE (.TE 0), .XL, .XL, .XL, .XR, .XR, .XE (.TE 0), .XL, .XE (.TE 0)⟩ (v₁) (v₂) (v₃) (c₁) c₂
      ⟨(-v₃), 0, (-v₂), (-v₂ + v₃ - 1)⟩ ⟨(-v₃), 0, (-v₂), (-v₂ + v₃ - 1)⟩ ⟨(-v₃), 0, (-v₂), (-v₂ + v₃ - 1)⟩
      ⟨⟨4, 0, [(-(2 : K))]⟩, ⟨4, 1, [(-(4 : K) * c₁)]⟩, ⟨4, 0, [(((1 : K)) / (c₂))]⟩, ⟨4, 1, [((((2 : K) * c₁)) / (c₂))]⟩⟩
      ⟨⟨4, 0, [(-(2 : K))]⟩, ⟨4, 1, [(-(6 : K) * c₁)]⟩, ⟨4, 0, [(((1 : K)) / (c₂))]⟩, ⟨4, 1, [((((3 : K) * c₁)) / (c₂))]⟩⟩
      ⟨⟨4, 0, [(-s - (1 : K))]⟩, ⟨4, 1, [(((-(3 : K) * c₁ * s - (3 : K) * c₁)) / (s))]⟩, ⟨4, 0, [((s) / (c₂))]⟩, ⟨4, 1, [((((3 : K) * c₁)) / (c₂))]⟩⟩
      ⟨(-v₃), (v₁ - v₃ + 1), (-v₂), (v₁ - v₂)⟩ ⟨(-v₃), (v₁ + v₂ - v₃ + 2), (-2 * v₂ - 1), (v₁ - v₂)⟩ ⟨(-v₁ - 1), (-v₁ + v₃ - 1), (-v₁ - v₂ + v₃ - 1), (-v₁ - v₂ + 2 * v₃ - 2)⟩
      ⟨⟨2, 1, [(((-(4 : K) * c₁)) / (c₂))]⟩,
       ⟨2, 1, [(((-(6 : K) * c₁)) / (c₂))]⟩,
       ⟨2, 1, [(((-(3 : K) * c₁ * s - (3 : K) * c₁)) / (c₂))]⟩,
       ⟨2, 0, [(4 : K)]⟩,
       ⟨2, 0, [(((-s - (1 : K))) / (c₂)), ((((6 : K) * c₁ * s + (6 : K) * c₁)) / (c₂ * s))]⟩,
       ⟨2, 1, [(((-(6 : K) * c₁)) / (c₂ * c₂))]⟩,
       ⟨2, 1, [((((2 : K) * c₁ * s)) / (c₂ * c₂)), (((-(12 : K) * c₁ * c₁)) / (c₂ * c₂))]⟩,
       ⟨2, 2, [((((9 : K) * c₁ * c₁)) / (c₂ * c₂))]⟩,
       ⟨2, 1, [(((-(8 : K) * c₁ * s - (8 : K) * c₁)) / (c₂))]⟩,
       ⟨2, 3, [(((-(18 : K) * c₁ * c₁ * c₁ * s - (18 : K) * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂))]⟩,
       ⟨2, 3, [((((72 : K) * c₁ * c₁ * c₁)) / (c₂ * c₂))]⟩,
       ⟨2, 2, [(((-(36 : K) * c₁ * c₁ * s - (36 : K) * c₁ * c₁)) / (c₂ * s))]⟩,
       ⟨2, 2, [(((-(12 : K) * c₁ * c₁ * s - (12 : K) * c₁ * c₁)) / (c₂)), (((-(72 : K) * c₁ * c₁ * c₁ * s - (72 : K) * c₁ * c₁ * c₁)) / (c₂ * s))]⟩,
       ⟨2, 3, [(((-(72 : K) * c₁ * c₁ * c₁ * s - (72 : K) * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂))]⟩,
       ⟨2, 1, [((8 : K) * c₁)]⟩,
       ⟨2, 1, [(((-(2 : K) * c₁ * s - (2 : K) * c₁)) / (c₂))]⟩,
       ⟨2, -1, [(((-c₂ * c₂)) / ((6 : K) * c₁)), (((-c₂ * c₂)) / (s))]⟩,
       ⟨2, 1, [((((9 : K) * c₁)) / ((2 : K) * s))]⟩,
       ⟨2, 0, [(1 : K), (((-(6 : K) * c₁)) / (s))]⟩,
       ⟨2, 0, [(1 : K), ((((6 : K) * c₁)) / (s))]⟩,
       ⟨2, 0, [(1 : K), (((-(6 : K) * c₁)) / (s))]⟩,
       ⟨2, 0, [c₁, (((-(6 : K) * (v₁ : K) * c₁ * c₁)) / (s))]⟩,
       ⟨2, 0, [c₂, (((-(6 : K) * (v₂ : K) * c₁ * c₂)) / (s))]⟩,
       ⟨2, 0, [(1 : K), (((-(6 : K) * (v₃ : K) * c₁)) / (s))]⟩,
       ⟨1, 0, [c₁]⟩,
       ⟨1, 0, [c₂]⟩,
       ⟨2, 0, [(1 : K), ((((6 : K) * (v₃ : K) * c₁)) / (s))]⟩,
       ⟨1, 0, [c₁]⟩,
       ⟨2, 0, [c₂, (((-(6 : K) * (v₂ : K) * c₁ * c₂)) / (s))]⟩,
       ⟨2, 0, [(1 : K), (((-(6 : K) * (v₃ : K) * c₁)) / (s))]⟩,
       ⟨2, 0, [(((-c₁ * s - c₁)) / (c₂)), ((((6 : K) * (v₁ : K) * c₁ * c₁ * s + (6 : K) * (v₁ : K) * c₁ * c₁ + (6 : K) * c₁ * c₁ * s + (6 : K) * c₁ * c₁)) / (c₂ * s))]⟩,
       ⟨2, 0, [(-s + (3 : K)), ((((6 : K) * (v₂ : K) * c₁ * s + (6 : K) * (v₂ : K) * c₁ - (24 : K) * (v₃ : K) * c₁ + (6 : K) * c₁ * s + (6 : K) * c₁)) / (s))]⟩,
       ⟨2, 1, [(((-(2 : K) * c₁ * s * s + (4 : K) * c₁ * s + (6 : K) * c₁)) / (c₂)), ((((12 : K) * (v₂ : K) * c₁ * c₁ * s * s + (24 : K) * (v₂ : K) * c₁ * c₁ * s + (12 : K) * (v₂ : K) * c₁ * c₁ - (48 : K) * (v₃ : K) * c₁ * c₁ * s - (48 : K) * (v₃ : K) * c₁ * c₁ + (12 : K) * c₁ * c₁ * s * s + (24 : K) * c₁ * c₁ * s + (12 : K) * c₁ * c₁)) / (c₂ * s))]⟩,
       ⟨1, 1, [(((-(6 : K) * c₁ * c₁)) / (c₂ * c₂))]⟩,
       ⟨2, 0, [(1 : K)]⟩,
       ⟨2, 2, [((((9 : K) * c₁ * c₁)) / (c₂ * c₂)), (((-(54 : K) * (v₃ : K) * c₁ * c₁ * c₁)) / (s * c₂ * c₂))]⟩,
       ⟨2, 3, [((((18 : K) * c₁ * c₁ * c₁ * s)) / (c₂ * c₂ * c₂)), (((-(108 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (108 : K) * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂))]⟩,
       ⟨1, 2, [((((9 : K) * c₁ * c₁)) / (c₂ * c₂))]⟩,
       ⟨2, 3, [(((-(18 : K) * c₁ * c₁ * c₁ * s)) / (c₂ * c₂ * c₂)), ((((108 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (108 : K) * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂))]⟩,
       ⟨2, 3, [(((-(18 : K) * c₁ * c₁ * c₁ * c₁ * s * s - (18 : K) * c₁ * c₁ * c₁ * c₁ * s)) / (c₂ * c₂ * c₂ * c₂)), ((((108 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s + (108 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (108 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s + (108 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (108 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s - (108 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (216 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s + (216 : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨2, 3, [(((-(18 : K) * c₁ * c₁ * c₁ * c₁ * s * s - (18 : K) * c₁ * c₁ * c₁ * c₁ * s)) / (c₂ * c₂ * c₂ * c₂)), ((((108 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s + (108 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (108 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s + (108 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (216 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s + (216 : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨2, 4, [((((36 : K) * c₁ * c₁ * c₁ * c₁ * s * s * s - (36 : K) * c₁ * c₁ * c₁ * c₁ * s * s - (72 : K) * c₁ * c₁ * c₁ * c₁ * s)) / (c₂ * c₂ * c₂ * c₂)), (((-(432 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (216 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s + (216 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (216 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s + (432 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s + (216 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (432 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (216 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s + (216 : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨2, 3, [(((-(18 : K) * c₁ * c₁ * c₁ * s - (18 : K) * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂)), ((((108 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s + (108 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁)) / (s * c₂ * c₂ * c₂))]⟩,
       ⟨2, 3, [(((-(18 : K) * c₁ * c₁ * c₁ * s * s + (18 : K) * c₁ * c₁ * c₁ * s + (36 : K) * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂)), ((((108 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s * s + (216 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s + (108 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (324 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s - (324 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ + (108 : K) * c₁ * c₁ * c₁ * c₁ * s * s + (216 : K) * c₁ * c₁ * c₁ * c₁ * s + (108 : K) * c₁ * c₁ * c₁ * c₁)) / (s * c₂ * c₂ * c₂))]⟩,
       ⟨2, 0, [(-(1 : K)), ((((6 : K) * (v₃ : K) * c₁)) / (s))]⟩,
       ⟨2, 1, [((2 : K) * s - (4 : K)), ((((12 : K) * (v₁ : K) * c₁ * s - (24 : K) * (v₁ : K) * c₁ - (12 : K) * (v₂ : K) * c₁ * s - (12 : K) * (v₂ : K) * c₁ + (36 : K) * (v₃ : K) * c₁ - (36 : K) * c₁)) / (s))]⟩,
       ⟨2, 0, [(((-c₂ * s + (2 : K) * c₂)) / (c₁ * s)), (((-(6 : K) * (v₁ : K) * c₂ * s + (12 : K) * (v₁ : K) * c₂ + (18 : K) * (v₂ : K) * c₂ + (6 : K) * (v₃ : K) * c₂ * s - (30 : K) * (v₃ : K) * c₂ - (6 : K) * c₂ * s + (30 : K) * c₂)) / (s * s))]⟩,
       ⟨1, 0, [(-(1 : K))]⟩,
       ⟨1, -1, [(((1 : K)) / ((2 : K) * (s - (2 : K))))]⟩,
       ⟨2, 0, [(((-c₁ * s)) / ((s - (2 : K)) * c₂)), ((((6 : K) * (v₁ : K) * c₁ * c₁ * s - (12 : K) * (v₁ : K) * c₁ * c₁ - (18 : K) * (v₂ : K) * c₁ * c₁ - (6 : K) * (v₃ : K) * c₁ * c₁ * s + (30 : K) * (v₃ : K) * c₁ * c₁ + (6 : K) * c₁ * c₁ * s - (30 : K) * c₁ * c₁)) / (c₂ * (s - (2 : K)) * (s - (2 : K))))]⟩,
       ⟨⟨1, 0, [(-(4 : K))]⟩, ⟨1, 0, [((((4 : K) * c₁)) / ((s - (2 : K))))]⟩, ⟨1, 0, [(((s + (1 : K))) / (c₂))]⟩, ⟨1, 0, [(((-c₁ * s - c₁)) / ((s - (2 : K)) * c₂))]⟩⟩,
       ⟨⟨2, 0, [(-(1 : K)), ((((6 : K) * (v₃ : K) * c₁)) / (s))]⟩, ⟨2, -1, [(((-c₂ * s)) / ((6 : K) * (s - (2 : K)))), ((((v₁ : K) * c₁ * c₂ * s - (2 : K) * (v₁ : K) * c₁ * c₂ - (3 : K) * (v₂ : K) * c₁ * c₂ + (3 : K) * (v₃ : K) * c₁ * c₂ - (3 : K) * c₁ * c₂)) / ((s - (2 : K)) * (s - (2 : K))))]⟩, ⟨2, 1, [(((-(6 : K) * c₁)) / (c₂ * c₂))]⟩, ⟨2, 0, [(((-c₁ * s)) / ((s - (2 : K)) * c₂)), ((((6 : K) * (v₁ : K) * c₁ * c₁ * s - (12 : K) * (v₁ : K) * c₁ * c₁ - (18 : K) * (v₂ : K) * c₁ * c₁ - (6 : K) * (v₃ : K) * c₁ * c₁ * s + (30 : K) * (v₃ : K) * c₁ * c₁ + (6 : K) * c₁ * c₁ * s - (30 : K) * c₁ * c₁)) / (c₂ * (s - (2 : K)) * (s - (2 : K))))]⟩⟩,
       ⟨⟨2, 1, [((2 : K) * s - (4 : K)), ((((12 : K) * (v₁ : K) * c₁ * s - (24 : K) * (v₁ : K) * c₁ - (12 : K) * (v₂ : K) * c₁ * s - (12 : K) * (v₂ : K) * c₁ + (36 : K) * (v₃ : K) * c₁ - (36 : K) * c₁)) / (s))]⟩, ⟨2, 2, [((((9 : K) * c₁ * s - (18 : K) * c₁)) / (s)), ((((54 : K) * (v₁ : K) * c₁ * c₁ * s - (108 : K) * (v₁ : K) * c₁ * c₁ - (54 : K) * (v₂ : K) * c₁ * c₁ * s - (54 : K) * (v₂ : K) * c₁ * c₁ + (162 : K) * (v₃ : K) * c₁ * c₁ - (162 : K) * c₁ * c₁)) / (s * s))]⟩, ⟨2, 1, [(((-(2 : K) * s + (4 : K))) / (c₂)), (((-(12 : K) * (v₁ : K) * c₁ * s + (24 : K) * (v₁ : K) * c₁ + (36 : K) * (v₂ : K) * c₁ + (12 : K) * (v₃ : K) * c₁ * s - (60 : K) * (v₃ : K) * c₁ + (36 : K) * c₁)) / (c₂ * s))]⟩, ⟨2, 2, [(((-(9 : K) * c₁ * s + (18 : K) * c₁)) / (c₂ * s)), (((-(54 : K) * (v₁ : K) * c₁ * c₁ * s + (108 : K) * (v₁ : K) * c₁ * c₁ + (162 : K) * (v₂ : K) * c₁ * c₁ + (54 : K) * (v₃ : K) * c₁ * c₁ * s - (270 : K) * (v₃ : K) * c₁ * c₁ - (54 : K) * c₁ * c₁ * s + (270 : K) * c₁ * c₁)) / (c₂ * s * s))]⟩⟩⟩ := by
  dsimp (config := { zeta := true, beta := true, iota := true, proj := true }) only [B1StepStgCond]
  try generalize h__d3 : (((19 : K) * s * (v₁ : K)) - ((19 : K) * s * (v₂ : K)) - ((12 : K) * (v₁ : K)) + ((6 : K) * (v₂ : K)) + ((6 : K) * (v₃ : K)) - (6 : K)) = d__3 at *
  try generalize h__d4 : (((36 : K) * s * (v₂ : K)) - ((36 : K) * s * (v₃ : K)) + ((36 : K) * s) - ((19 : K) * (v₃ : K))) = d__4 at *
  try generalize h__d2 : (((2 : K) * (v₁ : K)) - (v₂ : K) - (v₃ : K) + (1 : K)) = d__2 at *
  try generalize h__d5 : (((76 : K) * s) + (81 : K)) = d__5 at *
  try generalize h__d9 : (s - (21 : K)) = d__9 at *
  try generalize h__d10 : (s - (3 : K)) = d__10 at *
  try generalize h__d6 : (s + (1 : K)) = d__6 at *
  try generalize h__d7 : (s - (1 : K)) = d__7 at *
  try generalize h__d8 : (s - (2 : K)) = d__8 at *
  refine ⟨⟨by omega, by omega, by omega, by omega, by omega, by omega,
      by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
      by omega, by omega, by omega, by omega⟩,
     ⟨by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero ((by norm_num : (-1 : K) ≠ 0)) hs_nz4) (hc2))⟩, by b1_jp,
      (by b1_om), by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (2 : K) ≠ 0)) hc1) hs) (mul_ne_zero (hc2) hc2))⟩, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-12 : K) ≠ 0)) hs_nz4) hc1) hc1) (hc2))⟩, by b1_jp,
      (by b1_om), by b1_jp⟩,
     ⟨⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-72 : K) ≠ 0)) hs_nz4) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-72 : K) ≠ 0)) hs_nz4) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-72 : K) ≠ 0)) hs_nz4) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-8 : K) ≠ 0)) hc1) hs_nz4) (hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-8 : K) ≠ 0)) hc1) hs_nz4) (hc2)), by b1_om, by b1_om, by b1_eq⟩,
      by b1_jp,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (9 : K) ≠ 0)) hc1) hc1) (mul_ne_zero (hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩⟩,
     ⟨by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev⟩,
     ⟨by b1_jp, ⟨by b1_om, by b1_om, by b1_om, by b1_zto, by b1_nz_goal mul_ne_zero ((by norm_num : (-1 : K) ≠ 0)) hs_nz8⟩, by b1_jp, by b1_jp,
      by b1_jp, (by b1_om), by b1_jp,
      by b1_jp, by b1_jp, (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_zto, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (36 : K) ≠ 0)) hs_nz6) hs) hs_nz4) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2) hc2))⟩, by b1_jp,
      (by b1_om), by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_zto, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-18 : K) ≠ 0)) hs_nz6) hs_nz4) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2))⟩, by b1_jp⟩,
     ⟨⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (18 : K) ≠ 0)) hs) hs_nz4) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (18 : K) ≠ 0)) hs) hs_nz4) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (18 : K) ≠ 0)) hs) hs_nz4) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (by norm_num : (-1 : K) ≠ 0), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal mul_ne_zero ((by norm_num : (2 : K) ≠ 0)) hs_nz6, by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-1 : K) ≠ 0)) hs_nz6) hc2) (mul_ne_zero (hc1) hs)), by b1_om, by b1_om, by b1_eq⟩,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp⟩⟩

set_option linter.unusedVariables false in
set_option maxHeartbeats 6000000 in
private theorem c1a_Bm_lt1_R1_cond {K : Type u} [Field K] [CharZero K]
    (v₁ v₂ v₃ : ℤ) {c₁ c₂ s : K}
    (hc1 : c₁ ≠ 0) (hc2 : c₂ ≠ 0) (hs : s ≠ 0)
    (hv2 : v₂ ≤ -2)
    (hv3 : v₃ ≠ 0)
    (hd : v₃ ≤ v₁)
    (hcmp : v₁ - v₃ < -v₂ - 2)
    (hha : 2 * v₁ - v₂ - v₃ + 1 ≠ 0)
    (hv_nz1 : (v₃ : K) ≠ 0)
    (hv_nz2 : (((2 : K) * (v₁ : K)) - (v₂ : K) - (v₃ : K) + (1 : K)) ≠ 0)
    (hs_nz1 : (((19 : K) * s * (v₁ : K)) - ((19 : K) * s * (v₂ : K)) - ((12 : K) * (v₁ : K)) + ((6 : K) * (v₂ : K)) + ((6 : K) * (v₃ : K)) - (6 : K)) ≠ 0)
    (hs_nz2 : (((36 : K) * s * (v₂ : K)) - ((36 : K) * s * (v₃ : K)) + ((36 : K) * s) - ((19 : K) * (v₃ : K))) ≠ 0)
    (hs_nz3 : (((76 : K) * s) + (81 : K)) ≠ 0)
    (hs_nz4 : (s + (1 : K)) ≠ 0)
    (hs_nz5 : (s - (1 : K)) ≠ 0)
    (hs_nz6 : (s - (2 : K)) ≠ 0)
    (hs_nz7 : (s - (21 : K)) ≠ 0)
    (hs_nz8 : (s - (3 : K)) ≠ 0) :
    B1StepStgCond ⟨.XE (.TL), .XR, .XE (.TL), .XL, .XL, .XE (.TR), .XL, .XL, .XL, .XL, .XL, .XR, .XR, .XR, .XL, .XR⟩ (v₁) (v₂) (v₃) (c₁) c₂
      ⟨(-v₃), 0, (-v₂), (-v₂ + v₃ - 1)⟩ ⟨(-v₃), 0, (-v₂), (-v₂ + v₃ - 1)⟩ ⟨(-v₁ - 1), (-v₁ + v₃ - 1), (-v₁ - v₂ + v₃ - 1), (-v₁ - v₂ + 2 * v₃ - 2)⟩
      ⟨⟨4, 0, [(-(3 : K))]⟩, ⟨4, 1, [(((-(3 : K) * c₁)) / ((2 : K)))]⟩, ⟨4, 0, [(((2 : K)) / (c₂))]⟩, ⟨4, 1, [((c₁) / (c₂))]⟩⟩
      ⟨⟨4, 0, [(-(4 : K))]⟩, ⟨4, 1, [(((-(4 : K) * c₁)) / ((3 : K)))]⟩, ⟨4, 0, [(((3 : K)) / (c₂))]⟩, ⟨4, 1, [((c₁) / (c₂))]⟩⟩
      ⟨⟨2, 1, [((2 : K) * s - (4 : K)), ((((12 : K) * (v₁ : K) * c₁ * s - (24 : K) * (v₁ : K) * c₁ - (12 : K) * (v₂ : K) * c₁ * s - (12 : K) * (v₂ : K) * c₁ + (36 : K) * (v₃ : K) * c₁ - (36 : K) * c₁)) / (s))]⟩, ⟨2, 2, [((((9 : K) * c₁ * s - (18 : K) * c₁)) / (s)), ((((54 : K) * (v₁ : K) * c₁ * c₁ * s - (108 : K) * (v₁ : K) * c₁ * c₁ - (54 : K) * (v₂ : K) * c₁ * c₁ * s - (54 : K) * (v₂ : K) * c₁ * c₁ + (162 : K) * (v₃ : K) * c₁ * c₁ - (162 : K) * c₁ * c₁)) / (s * s))]⟩, ⟨2, 1, [(((-(2 : K) * s + (4 : K))) / (c₂)), (((-(12 : K) * (v₁ : K) * c₁ * s + (24 : K) * (v₁ : K) * c₁ + (36 : K) * (v₂ : K) * c₁ + (12 : K) * (v₃ : K) * c₁ * s - (60 : K) * (v₃ : K) * c₁ + (36 : K) * c₁)) / (c₂ * s))]⟩, ⟨2, 2, [(((-(9 : K) * c₁ * s + (18 : K) * c₁)) / (c₂ * s)), (((-(54 : K) * (v₁ : K) * c₁ * c₁ * s + (108 : K) * (v₁ : K) * c₁ * c₁ + (162 : K) * (v₂ : K) * c₁ * c₁ + (54 : K) * (v₃ : K) * c₁ * c₁ * s - (270 : K) * (v₃ : K) * c₁ * c₁ - (54 : K) * c₁ * c₁ * s + (270 : K) * c₁ * c₁)) / (c₂ * s * s))]⟩⟩
      ⟨(-v₃), (2 * v₁ - 2 * v₃ + 2), (-v₁ - v₂ + v₃ - 1), (v₁ - v₂)⟩ ⟨(-v₃), (2 * v₁ + v₂ - 2 * v₃ + 3), (-v₁ - 2 * v₂ + v₃ - 2), (v₁ - v₂)⟩ ⟨(-2 * v₁ + v₃ - 2), (-2 * v₁ + 2 * v₃ - 2), (-2 * v₁ - v₂ + 2 * v₃ - 2), (-2 * v₁ - v₂ + 3 * v₃ - 3)⟩
      ⟨⟨2, 1, [(((-(3 : K) * c₁)) / (c₂))]⟩,
       ⟨2, 1, [(((-(4 : K) * c₁)) / (c₂))]⟩,
       ⟨2, 3, [(((-(18 : K) * c₁ * s * s + (72 : K) * c₁ * s - (72 : K) * c₁)) / (c₂ * s)), (((-(216 : K) * (v₁ : K) * c₁ * c₁ * s * s + (864 : K) * (v₁ : K) * c₁ * c₁ * s - (864 : K) * (v₁ : K) * c₁ * c₁ + (108 : K) * (v₂ : K) * c₁ * c₁ * s * s + (216 : K) * (v₂ : K) * c₁ * c₁ * s - (864 : K) * (v₂ : K) * c₁ * c₁ + (108 : K) * (v₃ : K) * c₁ * c₁ * s * s - (1080 : K) * (v₃ : K) * c₁ * c₁ * s + (1728 : K) * (v₃ : K) * c₁ * c₁ - (108 : K) * c₁ * c₁ * s * s + (1080 : K) * c₁ * c₁ * s - (1728 : K) * c₁ * c₁)) / (c₂ * s * s))]⟩,
       ⟨2, 0, [(12 : K)]⟩,
       ⟨2, 1, [((((4 : K) * s - (8 : K))) / (c₂)), ((((24 : K) * (v₁ : K) * c₁ * s - (48 : K) * (v₁ : K) * c₁ - (24 : K) * (v₂ : K) * c₁ * s - (24 : K) * (v₂ : K) * c₁ + (72 : K) * (v₃ : K) * c₁ - (81 : K) * c₁ * s + (90 : K) * c₁)) / (c₂ * s))]⟩,
       ⟨2, 2, [((((81 : K) * c₁ * s - (162 : K) * c₁)) / (s * c₂ * c₂)), ((((486 : K) * (v₁ : K) * c₁ * c₁ * s - (972 : K) * (v₁ : K) * c₁ * c₁ - (1458 : K) * (v₂ : K) * c₁ * c₁ - (486 : K) * (v₃ : K) * c₁ * c₁ * s + (2430 : K) * (v₃ : K) * c₁ * c₁ + (486 : K) * c₁ * c₁ * s - (2430 : K) * c₁ * c₁)) / (c₂ * c₂ * s * s))]⟩,
       ⟨2, 2, [(((-(2 : K) * c₁ * s + (4 : K) * c₁)) / (c₂ * c₂)), (((-(24 : K) * (v₁ : K) * c₁ * c₁ * s + (48 : K) * (v₁ : K) * c₁ * c₁ + (72 : K) * (v₂ : K) * c₁ * c₁ + (24 : K) * (v₃ : K) * c₁ * c₁ * s - (120 : K) * (v₃ : K) * c₁ * c₁ + (81 : K) * c₁ * c₁ * s - (90 : K) * c₁ * c₁)) / ((2 : K) * s * c₂ * c₂))]⟩,
       ⟨2, 3, [(((-(9 : K) * c₁ * c₁ * s + (18 : K) * c₁ * c₁)) / (s * c₂ * c₂)), (((-(54 : K) * (v₁ : K) * c₁ * c₁ * c₁ * s + (108 : K) * (v₁ : K) * c₁ * c₁ * c₁ + (162 : K) * (v₂ : K) * c₁ * c₁ * c₁ + (54 : K) * (v₃ : K) * c₁ * c₁ * c₁ * s - (270 : K) * (v₃ : K) * c₁ * c₁ * c₁ - (54 : K) * c₁ * c₁ * c₁ * s + (270 : K) * c₁ * c₁ * c₁)) / (c₂ * c₂ * s * s))]⟩,
       ⟨2, 2, [((((24 : K) * c₁ * s - (48 : K) * c₁)) / (c₂)), ((((144 : K) * (v₁ : K) * c₁ * c₁ * s - (288 : K) * (v₁ : K) * c₁ * c₁ - (144 : K) * (v₂ : K) * c₁ * c₁ * s - (144 : K) * (v₂ : K) * c₁ * c₁ + (432 : K) * (v₃ : K) * c₁ * c₁ - (432 : K) * c₁ * c₁)) / (c₂ * s))]⟩,
       ⟨2, 5, [(((-(18 : K) * c₁ * c₁ * c₁ * s * s + (72 : K) * c₁ * c₁ * c₁ * s - (72 : K) * c₁ * c₁ * c₁)) / (s * c₂ * c₂ * c₂)), (((-(216 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * s * s + (864 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * s - (864 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ + (108 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s * s + (216 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s - (864 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (108 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s * s - (1080 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s + (1728 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ - (108 : K) * c₁ * c₁ * c₁ * c₁ * s * s + (1080 : K) * c₁ * c₁ * c₁ * c₁ * s - (1728 : K) * c₁ * c₁ * c₁ * c₁)) / (s * s * c₂ * c₂ * c₂))]⟩,
       ⟨2, 4, [(((-(54 : K) * c₁ * c₁ * c₁ * s + (108 : K) * c₁ * c₁ * c₁)) / (s * c₂ * c₂)), (((-(324 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * s + (648 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ + (972 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (324 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s - (1620 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ - (324 : K) * c₁ * c₁ * c₁ * c₁ * s + (1620 : K) * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * s * s))]⟩,
       ⟨2, 3, [((((108 : K) * c₁ * c₁ * s - (216 : K) * c₁ * c₁)) / (c₂ * s)), ((((648 : K) * (v₁ : K) * c₁ * c₁ * c₁ * s - (1296 : K) * (v₁ : K) * c₁ * c₁ * c₁ - (648 : K) * (v₂ : K) * c₁ * c₁ * c₁ * s - (648 : K) * (v₂ : K) * c₁ * c₁ * c₁ + (1944 : K) * (v₃ : K) * c₁ * c₁ * c₁ - (1944 : K) * c₁ * c₁ * c₁)) / (c₂ * s * s))]⟩,
       ⟨2, 3, [((((8 : K) * c₁ * c₁ * s - (16 : K) * c₁ * c₁)) / ((3 : K) * c₂)), ((((16 : K) * (v₁ : K) * c₁ * c₁ * c₁ * s - (32 : K) * (v₁ : K) * c₁ * c₁ * c₁ - (16 : K) * (v₂ : K) * c₁ * c₁ * c₁ * s - (16 : K) * (v₂ : K) * c₁ * c₁ * c₁ + (48 : K) * (v₃ : K) * c₁ * c₁ * c₁ + (54 : K) * c₁ * c₁ * c₁ * s - (156 : K) * c₁ * c₁ * c₁)) / (c₂ * s))]⟩,
       ⟨2, 5, [(((-(216 : K) * c₁ * c₁ * c₁ * s * s + (864 : K) * c₁ * c₁ * c₁ * s - (864 : K) * c₁ * c₁ * c₁)) / (s * c₂ * c₂ * c₂)), (((-(2592 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * s * s + (10368 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * s - (10368 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ + (1296 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s * s + (2592 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s - (10368 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (1296 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s * s - (12960 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s + (20736 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ - (1296 : K) * c₁ * c₁ * c₁ * c₁ * s * s + (12960 : K) * c₁ * c₁ * c₁ * c₁ * s - (20736 : K) * c₁ * c₁ * c₁ * c₁)) / (s * s * c₂ * c₂ * c₂))]⟩,
       ⟨2, 1, [((6 : K) * c₁)]⟩,
       ⟨2, 2, [((((2 : K) * c₁ * s - (4 : K) * c₁)) / (c₂)), ((((12 : K) * (v₁ : K) * c₁ * c₁ * s - (24 : K) * (v₁ : K) * c₁ * c₁ - (12 : K) * (v₂ : K) * c₁ * c₁ * s - (12 : K) * (v₂ : K) * c₁ * c₁ + (36 : K) * (v₃ : K) * c₁ * c₁ - (36 : K) * c₁ * c₁)) / (c₂ * s))]⟩,
       ⟨2, -2, [(((c₂ * c₂ * s)) / ((81 : K) * (s - (2 : K)) * c₁)), (((-(8 : K) * (v₁ : K) * c₂ * c₂ * s + (16 : K) * (v₁ : K) * c₂ * c₂ + (24 : K) * (v₂ : K) * c₂ * c₂ + (8 : K) * (v₃ : K) * c₂ * c₂ * s - (40 : K) * (v₃ : K) * c₂ * c₂ + (19 : K) * c₂ * c₂ * s - (14 : K) * c₂ * c₂)) / ((108 : K) * (s - (2 : K)) * (s - (2 : K))))]⟩,
       ⟨2, 1, [((((9 : K) * c₁)) / ((2 : K) * s))]⟩,
       ⟨2, 0, [(1 : K), (((-(81 : K) * c₁)) / ((4 : K) * s))]⟩,
       ⟨2, 0, [(1 : K), ((((81 : K) * c₁)) / ((4 : K) * s))]⟩,
       ⟨2, 0, [(1 : K), (((-(105 : K) * c₁)) / ((4 : K) * s))]⟩,
       ⟨2, 0, [c₁, (((-(81 : K) * (v₁ : K) * c₁ * c₁)) / ((4 : K) * s))]⟩,
       ⟨2, 0, [c₂, (((-(81 : K) * (v₂ : K) * c₁ * c₂)) / ((4 : K) * s))]⟩,
       ⟨1, 0, [(1 : K)]⟩,
       ⟨1, 0, [c₁]⟩,
       ⟨1, 0, [c₂]⟩,
       ⟨2, 0, [(1 : K), ((((81 : K) * (v₃ : K) * c₁)) / ((4 : K) * s))]⟩,
       ⟨1, 0, [c₁]⟩,
       ⟨2, 0, [c₂, (((-(105 : K) * (v₂ : K) * c₁ * c₂)) / ((4 : K) * s))]⟩,
       ⟨2, 0, [(1 : K), (((-(105 : K) * (v₃ : K) * c₁)) / ((4 : K) * s))]⟩,
       ⟨2, 1, [((((4 : K) * c₁ * s - (8 : K) * c₁)) / (c₂)), (((-(57 : K) * (v₁ : K) * c₁ * c₁ * s + (114 : K) * (v₁ : K) * c₁ * c₁ - (24 : K) * (v₂ : K) * c₁ * c₁ * s - (24 : K) * (v₂ : K) * c₁ * c₁ + (72 : K) * (v₃ : K) * c₁ * c₁ - (81 : K) * c₁ * c₁ * s + (90 : K) * c₁ * c₁)) / (c₂ * s))]⟩,
       ⟨2, 1, [((4 : K) * s - (8 : K)), ((((24 : K) * (v₁ : K) * c₁ * s - (48 : K) * (v₁ : K) * c₁ - (105 : K) * (v₂ : K) * c₁ * s + (138 : K) * (v₂ : K) * c₁ + (72 : K) * (v₃ : K) * c₁ - (81 : K) * c₁ * s + (90 : K) * c₁)) / (s))]⟩,
       ⟨2, 3, [(((-(8 : K) * c₁ * s * s + (32 : K) * c₁ * s - (32 : K) * c₁)) / (c₂)), (((-(96 : K) * (v₁ : K) * c₁ * c₁ * s * s + (384 : K) * (v₁ : K) * c₁ * c₁ * s - (384 : K) * (v₁ : K) * c₁ * c₁ + (258 : K) * (v₂ : K) * c₁ * c₁ * s * s - (744 : K) * (v₂ : K) * c₁ * c₁ * s + (456 : K) * (v₂ : K) * c₁ * c₁ - (288 : K) * (v₃ : K) * c₁ * c₁ * s + (576 : K) * (v₃ : K) * c₁ * c₁ + (162 : K) * c₁ * c₁ * s * s - (360 : K) * c₁ * c₁ * s + (72 : K) * c₁ * c₁)) / (c₂ * s))]⟩,
       ⟨1, 2, [((((81 : K) * c₁ * c₁ * s - (162 : K) * c₁ * c₁)) / (s * c₂ * c₂))]⟩,
       ⟨2, 0, [(1 : K)]⟩,
       ⟨2, 3, [(((-(9 : K) * c₁ * c₁ * s + (18 : K) * c₁ * c₁)) / (s * c₂ * c₂)), (((-(216 : K) * (v₁ : K) * c₁ * c₁ * c₁ * s + (432 : K) * (v₁ : K) * c₁ * c₁ * c₁ + (648 : K) * (v₂ : K) * c₁ * c₁ * c₁ + (1161 : K) * (v₃ : K) * c₁ * c₁ * c₁ * s - (2970 : K) * (v₃ : K) * c₁ * c₁ * c₁ - (216 : K) * c₁ * c₁ * c₁ * s + (1080 : K) * c₁ * c₁ * c₁)) / ((4 : K) * c₂ * c₂ * s * s))]⟩,
       ⟨2, 5, [((((18 : K) * c₁ * c₁ * c₁ * s * s - (72 : K) * c₁ * c₁ * c₁ * s + (72 : K) * c₁ * c₁ * c₁)) / (s * c₂ * c₂ * c₂)), ((((432 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * s * s - (1728 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * s + (1728 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ - (945 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s * s + (2484 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s - (1188 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (432 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s * s + (3024 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s - (4320 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ - (513 : K) * c₁ * c₁ * c₁ * c₁ * s * s + (756 : K) * c₁ * c₁ * c₁ * c₁ * s + (540 : K) * c₁ * c₁ * c₁ * c₁)) / ((2 : K) * s * s * c₂ * c₂ * c₂))]⟩,
       ⟨1, 3, [(((-(9 : K) * c₁ * c₁ * s + (18 : K) * c₁ * c₁)) / (s * c₂ * c₂))]⟩,
       ⟨2, 5, [(((-(18 : K) * c₁ * c₁ * c₁ * s * s + (72 : K) * c₁ * c₁ * c₁ * s - (72 : K) * c₁ * c₁ * c₁)) / (s * c₂ * c₂ * c₂)), (((-(432 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * s * s + (1728 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * s - (1728 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ + (945 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s * s - (2484 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s + (1188 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (432 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s * s - (3024 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s + (4320 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ + (513 : K) * c₁ * c₁ * c₁ * c₁ * s * s - (756 : K) * c₁ * c₁ * c₁ * c₁ * s - (540 : K) * c₁ * c₁ * c₁ * c₁)) / ((2 : K) * s * s * c₂ * c₂ * c₂))]⟩,
       ⟨2, 6, [((((72 : K) * c₁ * c₁ * c₁ * c₁ * s * s * s - (432 : K) * c₁ * c₁ * c₁ * c₁ * s * s + (864 : K) * c₁ * c₁ * c₁ * c₁ * s - (576 : K) * c₁ * c₁ * c₁ * c₁)) / (s * c₂ * c₂ * c₂ * c₂)), (((-(162 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s + (972 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (1944 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s + (1296 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (2322 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s + (10044 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (12312 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s + (3024 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (594 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s + (324 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (8424 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s + (10800 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (2484 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s + (11016 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (14256 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s + (4320 : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / (s * s * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨2, 6, [((((72 : K) * c₁ * c₁ * c₁ * c₁ * s * s * s - (432 : K) * c₁ * c₁ * c₁ * c₁ * s * s + (864 : K) * c₁ * c₁ * c₁ * c₁ * s - (576 : K) * c₁ * c₁ * c₁ * c₁)) / (s * c₂ * c₂ * c₂ * c₂)), (((-(162 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s + (972 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (1944 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s + (1296 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (2322 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s + (10044 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (12312 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s + (3024 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (864 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s + (9072 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (25920 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s + (22464 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (2484 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s + (11016 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (14256 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s + (4320 : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / (s * s * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 8, [((((144 : K) * c₁ * c₁ * c₁ * c₁ * s * s * s * s - (1152 : K) * c₁ * c₁ * c₁ * c₁ * s * s * s + (3456 : K) * c₁ * c₁ * c₁ * c₁ * s * s - (4608 : K) * c₁ * c₁ * c₁ * c₁ * s + (2304 : K) * c₁ * c₁ * c₁ * c₁)) / (s * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 5, [(((-(18 : K) * c₁ * c₁ * c₁ * s * s + (72 : K) * c₁ * c₁ * c₁ * s - (72 : K) * c₁ * c₁ * c₁)) / (s * c₂ * c₂ * c₂))]⟩,
       ⟨2, 6, [((((72 : K) * c₁ * c₁ * c₁ * s * s * s - (432 : K) * c₁ * c₁ * c₁ * s * s + (864 : K) * c₁ * c₁ * c₁ * s - (576 : K) * c₁ * c₁ * c₁)) / (s * c₂ * c₂ * c₂)), ((((1296 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * s * s * s - (7776 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * s * s + (15552 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * s - (10368 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ - (2322 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s * s * s + (10044 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s * s - (12312 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s + (3024 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (864 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s * s * s + (9072 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s * s - (25920 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s + (22464 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ - (1026 : K) * c₁ * c₁ * c₁ * c₁ * s * s * s + (2268 : K) * c₁ * c₁ * c₁ * c₁ * s * s + (3240 : K) * c₁ * c₁ * c₁ * c₁ * s - (7344 : K) * c₁ * c₁ * c₁ * c₁)) / (s * s * c₂ * c₂ * c₂))]⟩,
       ⟨2, 0, [(-(1 : K)), ((((81 : K) * (v₃ : K) * c₁)) / ((4 : K) * s))]⟩,
       ⟨1, 2, [(-(2 : K) * s + (4 : K))]⟩,
       ⟨2, 0, [(((-c₂)) / (c₁)), (((-(81 : K) * (v₁ : K) * c₂ + (81 : K) * (v₃ : K) * c₂ - (81 : K) * c₂)) / ((4 : K) * s))]⟩,
       ⟨1, 0, [(-(1 : K))]⟩,
       ⟨1, -2, [(((-(1 : K))) / ((2 : K) * (s - (2 : K))))]⟩,
       ⟨2, 0, [(((-c₁)) / (c₂)), ((((81 : K) * (v₁ : K) * c₁ * c₁ - (81 : K) * (v₃ : K) * c₁ * c₁ + (81 : K) * c₁ * c₁)) / ((4 : K) * c₂ * s))]⟩,
       ⟨⟨1, 0, [(-(12 : K))]⟩, ⟨1, -1, [(((-(3 : K) * c₁)) / ((s - (2 : K))))]⟩, ⟨1, 1, [(((-(4 : K) * s + (8 : K))) / (c₂))]⟩, ⟨1, 0, [(((-c₁)) / (c₂))]⟩⟩,
       ⟨⟨2, 0, [(-(1 : K)), ((((81 : K) * (v₃ : K) * c₁)) / ((4 : K) * s))]⟩, ⟨2, -2, [(((c₂ * s)) / ((81 : K) * (s - (2 : K)))), (((-(35 : K) * (v₁ : K) * c₁ * c₂ * s + (70 : K) * (v₁ : K) * c₁ * c₂ + (24 : K) * (v₂ : K) * c₁ * c₂ + (8 : K) * (v₃ : K) * c₁ * c₂ * s - (40 : K) * (v₃ : K) * c₁ * c₂ - (8 : K) * c₁ * c₂ * s + (40 : K) * c₁ * c₂)) / ((108 : K) * (s - (2 : K)) * (s - (2 : K))))]⟩, ⟨2, 2, [((((81 : K) * c₁ * s - (162 : K) * c₁)) / (s * c₂ * c₂)), ((((486 : K) * (v₁ : K) * c₁ * c₁ * s - (972 : K) * (v₁ : K) * c₁ * c₁ - (1458 : K) * (v₂ : K) * c₁ * c₁ - (486 : K) * (v₃ : K) * c₁ * c₁ * s + (2430 : K) * (v₃ : K) * c₁ * c₁ + (486 : K) * c₁ * c₁ * s - (2430 : K) * c₁ * c₁)) / (c₂ * c₂ * s * s))]⟩, ⟨2, 0, [(((-c₁)) / (c₂)), ((((81 : K) * (v₁ : K) * c₁ * c₁ - (81 : K) * (v₃ : K) * c₁ * c₁ + (81 : K) * c₁ * c₁)) / ((4 : K) * c₂ * s))]⟩⟩,
       ⟨⟨1, 2, [(-(2 : K) * s + (4 : K))]⟩, ⟨1, 3, [(((-(9 : K) * c₁ * s + (18 : K) * c₁)) / (s))]⟩, ⟨1, 2, [((((2 : K) * s - (4 : K))) / (c₂))]⟩, ⟨1, 3, [((((9 : K) * c₁ * s - (18 : K) * c₁)) / (c₂ * s))]⟩⟩⟩ := by
  dsimp (config := { zeta := true, beta := true, iota := true, proj := true }) only [B1StepStgCond]
  try generalize h__d3 : (((19 : K) * s * (v₁ : K)) - ((19 : K) * s * (v₂ : K)) - ((12 : K) * (v₁ : K)) + ((6 : K) * (v₂ : K)) + ((6 : K) * (v₃ : K)) - (6 : K)) = d__3 at *
  try generalize h__d4 : (((36 : K) * s * (v₂ : K)) - ((36 : K) * s * (v₃ : K)) + ((36 : K) * s) - ((19 : K) * (v₃ : K))) = d__4 at *
  try generalize h__d2 : (((2 : K) * (v₁ : K)) - (v₂ : K) - (v₃ : K) + (1 : K)) = d__2 at *
  try generalize h__d5 : (((76 : K) * s) + (81 : K)) = d__5 at *
  try generalize h__d9 : (s - (21 : K)) = d__9 at *
  try generalize h__d10 : (s - (3 : K)) = d__10 at *
  try generalize h__d6 : (s + (1 : K)) = d__6 at *
  try generalize h__d7 : (s - (1 : K)) = d__7 at *
  try generalize h__d8 : (s - (2 : K)) = d__8 at *
  refine ⟨⟨by omega, by omega, by omega, by omega, by omega, by omega,
      by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
      by omega, by omega, by omega, by omega⟩,
     ⟨by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero ((by norm_num : (4 : K) ≠ 0)) hs_nz6) (hc2))⟩, by b1_jp,
      (by b1_om), by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-2 : K) ≠ 0)) hs_nz6) hc1) (mul_ne_zero (hc2) hc2))⟩, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (8 : K) ≠ 0)) hs_nz6) hc1) hc1) (mul_ne_zero ((by norm_num : (3 : K) ≠ 0)) hc2))⟩, by b1_jp,
      (by b1_om), by b1_jp⟩,
     ⟨⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-216 : K) ≠ 0)) hs_nz6) hs_nz6) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (hs) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-216 : K) ≠ 0)) hs_nz6) hs_nz6) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (hs) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-216 : K) ≠ 0)) hs_nz6) hs_nz6) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (hs) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (24 : K) ≠ 0)) hs_nz6) hc1) (hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (24 : K) ≠ 0)) hs_nz6) hc1) (hc2)), by b1_om, by b1_om, by b1_eq⟩,
      by b1_jp,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-9 : K) ≠ 0)) hs_nz6) hc1) hc1) (mul_ne_zero (mul_ne_zero (hs) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩⟩,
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
     ⟨⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-72 : K) ≠ 0)) hs_nz6) hs_nz6) hs_nz6) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hs) hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-72 : K) ≠ 0)) hs_nz6) hs_nz6) hs_nz6) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hs) hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-72 : K) ≠ 0)) hs_nz6) hs_nz6) hs_nz6) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hs) hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (by norm_num : (-1 : K) ≠ 0), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal mul_ne_zero ((by norm_num : (-2 : K) ≠ 0)) hs_nz6, by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero ((by norm_num : (-1 : K) ≠ 0)) hc2) (hc1)), by b1_om, by b1_om, by b1_eq⟩,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp⟩⟩

set_option linter.unusedVariables false in
set_option maxHeartbeats 6000000 in
private theorem c1a_Bm_lt1_R2_cond {K : Type u} [Field K] [CharZero K]
    (v₁ v₂ v₃ : ℤ) {c₁ c₂ s : K}
    (hc1 : c₁ ≠ 0) (hc2 : c₂ ≠ 0) (hs : s ≠ 0)
    (hv2 : v₂ ≤ -2)
    (hv3 : v₃ ≠ 0)
    (hd : v₃ ≤ v₁)
    (hcmp : v₁ - v₃ < -v₂ - 2)
    (hha : 2 * v₁ - v₂ - v₃ + 1 ≠ 0)
    (hv_nz1 : (v₃ : K) ≠ 0)
    (hv_nz2 : (((2 : K) * (v₁ : K)) - (v₂ : K) - (v₃ : K) + (1 : K)) ≠ 0)
    (hs_nz1 : (((19 : K) * s * (v₁ : K)) - ((19 : K) * s * (v₂ : K)) - ((12 : K) * (v₁ : K)) + ((6 : K) * (v₂ : K)) + ((6 : K) * (v₃ : K)) - (6 : K)) ≠ 0)
    (hs_nz2 : (((36 : K) * s * (v₂ : K)) - ((36 : K) * s * (v₃ : K)) + ((36 : K) * s) - ((19 : K) * (v₃ : K))) ≠ 0)
    (hs_nz3 : (((76 : K) * s) + (81 : K)) ≠ 0)
    (hs_nz4 : (s + (1 : K)) ≠ 0)
    (hs_nz5 : (s - (1 : K)) ≠ 0)
    (hs_nz6 : (s - (2 : K)) ≠ 0)
    (hs_nz7 : (s - (21 : K)) ≠ 0)
    (hs_nz8 : (s - (3 : K)) ≠ 0) :
    B1StepStgCond ⟨.XE (.TL), .XR, .XE (.TL), .XL, .XL, .XE (.TR), .XL, .XE (.TE 0), .XL, .XL, .XL, .XR, .XR, .XE (.TE 1), .XL, .XE (.TE 1)⟩ (v₁) (v₂) (v₃) (c₁) c₂
      ⟨(-v₃), 0, (-v₂), (-v₂ + v₃ - 1)⟩ ⟨(-v₃), (2 * v₁ + v₂ - 2 * v₃ + 3), (-v₁ - 2 * v₂ + v₃ - 2), (v₁ - v₂)⟩ ⟨(-v₃), (v₁ + v₂ - v₃ + 2), (-2 * v₂ - 1), (v₁ - v₂)⟩
      ⟨⟨4, 0, [(-(2 : K))]⟩, ⟨4, 1, [(-(2 : K) * c₁)]⟩, ⟨4, 0, [(((1 : K)) / (c₂))]⟩, ⟨4, 1, [((c₁) / (c₂))]⟩⟩
      ⟨⟨2, 0, [(-(1 : K)), ((((81 : K) * (v₃ : K) * c₁)) / ((4 : K) * s))]⟩, ⟨2, -2, [(((c₂ * s)) / ((81 : K) * (s - (2 : K)))), (((-(35 : K) * (v₁ : K) * c₁ * c₂ * s + (70 : K) * (v₁ : K) * c₁ * c₂ + (24 : K) * (v₂ : K) * c₁ * c₂ + (8 : K) * (v₃ : K) * c₁ * c₂ * s - (40 : K) * (v₃ : K) * c₁ * c₂ - (8 : K) * c₁ * c₂ * s + (40 : K) * c₁ * c₂)) / ((108 : K) * (s - (2 : K)) * (s - (2 : K))))]⟩, ⟨2, 2, [((((81 : K) * c₁ * s - (162 : K) * c₁)) / (s * c₂ * c₂)), ((((486 : K) * (v₁ : K) * c₁ * c₁ * s - (972 : K) * (v₁ : K) * c₁ * c₁ - (1458 : K) * (v₂ : K) * c₁ * c₁ - (486 : K) * (v₃ : K) * c₁ * c₁ * s + (2430 : K) * (v₃ : K) * c₁ * c₁ + (486 : K) * c₁ * c₁ * s - (2430 : K) * c₁ * c₁)) / (c₂ * c₂ * s * s))]⟩, ⟨2, 0, [(((-c₁)) / (c₂)), ((((81 : K) * (v₁ : K) * c₁ * c₁ - (81 : K) * (v₃ : K) * c₁ * c₁ + (81 : K) * c₁ * c₁)) / ((4 : K) * c₂ * s))]⟩⟩
      ⟨⟨2, 0, [(-(1 : K)), ((((6 : K) * (v₃ : K) * c₁)) / (s))]⟩, ⟨2, -1, [(((-c₂ * s)) / ((6 : K) * (s - (2 : K)))), ((((v₁ : K) * c₁ * c₂ * s - (2 : K) * (v₁ : K) * c₁ * c₂ - (3 : K) * (v₂ : K) * c₁ * c₂ + (3 : K) * (v₃ : K) * c₁ * c₂ - (3 : K) * c₁ * c₂)) / ((s - (2 : K)) * (s - (2 : K))))]⟩, ⟨2, 1, [(((-(6 : K) * c₁)) / (c₂ * c₂))]⟩, ⟨2, 0, [(((-c₁ * s)) / ((s - (2 : K)) * c₂)), ((((6 : K) * (v₁ : K) * c₁ * c₁ * s - (12 : K) * (v₁ : K) * c₁ * c₁ - (18 : K) * (v₂ : K) * c₁ * c₁ - (6 : K) * (v₃ : K) * c₁ * c₁ * s + (30 : K) * (v₃ : K) * c₁ * c₁ + (6 : K) * c₁ * c₁ * s - (30 : K) * c₁ * c₁)) / (c₂ * (s - (2 : K)) * (s - (2 : K))))]⟩⟩
      ⟨(-v₃), (v₁ - v₃ + 1), (-v₂), (v₁ - v₂)⟩ ⟨(-v₃), (v₁ + v₂ - v₃ + 2), (-3 * v₂ - 2), (v₁ - 2 * v₂ - 1)⟩ ⟨(-v₁ - 1), (v₁ + v₂ - v₃ + 2), (-v₁ - v₂ + v₃ - 1), (v₁ + 1)⟩
      ⟨⟨2, 1, [(((-(2 : K) * c₁)) / (c₂))]⟩,
       ⟨2, 0, [((c₁) / (c₂)), (((-(81 : K) * (v₁ : K) * c₁ * c₁ - (81 : K) * c₁ * c₁)) / ((4 : K) * c₂ * s))]⟩,
       ⟨2, 0, [(((c₁ * s)) / ((s - (2 : K)) * c₂)), (((-(6 : K) * (v₁ : K) * c₁ * c₁ * s + (12 : K) * (v₁ : K) * c₁ * c₁ + (18 : K) * (v₂ : K) * c₁ * c₁ - (18 : K) * (v₃ : K) * c₁ * c₁ - (6 : K) * c₁ * c₁ * s + (30 : K) * c₁ * c₁)) / (c₂ * (s - (2 : K)) * (s - (2 : K))))]⟩,
       ⟨2, 0, [(2 : K), (((-(81 : K) * (v₃ : K) * c₁)) / ((2 : K) * s))]⟩,
       ⟨2, 0, [(((-(1 : K))) / (c₂)), ((((6 : K) * (v₃ : K) * c₁ + (27 : K) * c₁ * s)) / (c₂ * s))]⟩,
       ⟨2, 2, [((((162 : K) * c₁ * c₁)) / (c₂ * c₂ * c₂))]⟩,
       ⟨2, 2, [(((-(6 : K) * c₁ * c₁)) / (c₂ * c₂ * c₂)), ((((162 : K) * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂))]⟩,
       ⟨2, 0, [(((c₁ * c₁ * s)) / ((s - (2 : K)) * c₂ * c₂)), (((-(105 : K) * (v₁ : K) * c₁ * c₁ * c₁ * s + (210 : K) * (v₁ : K) * c₁ * c₁ * c₁ + (72 : K) * (v₂ : K) * c₁ * c₁ * c₁ + (105 : K) * (v₃ : K) * c₁ * c₁ * c₁ * s - (282 : K) * (v₃ : K) * c₁ * c₁ * c₁ - (105 : K) * c₁ * c₁ * c₁ * s + (282 : K) * c₁ * c₁ * c₁)) / ((4 : K) * (s - (2 : K)) * (s - (2 : K)) * c₂ * c₂))]⟩,
       ⟨2, 1, [(((-(2 : K) * c₁)) / (c₂)), ((((105 : K) * (v₃ : K) * c₁ * c₁)) / ((2 : K) * c₂ * s))]⟩,
       ⟨2, 1, [(((-c₁ * c₁ * c₁ * s)) / ((s - (2 : K)) * c₂ * c₂ * c₂)), ((((105 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * s - (210 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ - (72 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (81 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s + (234 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ + (105 : K) * c₁ * c₁ * c₁ * c₁ * s - (282 : K) * c₁ * c₁ * c₁ * c₁)) / ((4 : K) * (s - (2 : K)) * (s - (2 : K)) * c₂ * c₂ * c₂))]⟩,
       ⟨2, 1, [((((2 : K) * c₁ * c₁ * c₁ * s)) / ((s - (2 : K)) * c₂ * c₂)), (((-(105 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * s + (210 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ + (72 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (24 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s - (120 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ - (105 : K) * c₁ * c₁ * c₁ * c₁ * s + (282 : K) * c₁ * c₁ * c₁ * c₁)) / ((2 : K) * (s - (2 : K)) * (s - (2 : K)) * c₂ * c₂))]⟩,
       ⟨2, -1, [(((c₁ * s)) / ((3 : K) * (s - (2 : K)))), (((-(35 : K) * (v₁ : K) * c₁ * c₁ * s + (70 : K) * (v₁ : K) * c₁ * c₁ + (24 : K) * (v₂ : K) * c₁ * c₁ - (24 : K) * (v₃ : K) * c₁ * c₁ - (27 : K) * c₁ * c₁ * s + (78 : K) * c₁ * c₁)) / ((4 : K) * (s - (2 : K)) * (s - (2 : K))))]⟩,
       ⟨2, -1, [(((c₁ * s)) / ((81 : K) * (s - (2 : K)))), (((-(35 : K) * (v₁ : K) * c₁ * c₁ * s + (70 : K) * (v₁ : K) * c₁ * c₁ + (24 : K) * (v₂ : K) * c₁ * c₁ - (24 : K) * (v₃ : K) * c₁ * c₁ + (36 : K) * c₁ * c₁ * s * s - (80 : K) * c₁ * c₁ * s + (40 : K) * c₁ * c₁)) / ((108 : K) * (s - (2 : K)) * (s - (2 : K))))]⟩,
       ⟨2, 1, [(((-(2 : K) * c₁ * c₁ * c₁ * s)) / ((s - (2 : K)) * c₂ * c₂ * c₂)), ((((105 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * s - (210 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ - (72 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (72 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ + (105 : K) * c₁ * c₁ * c₁ * c₁ * s - (282 : K) * c₁ * c₁ * c₁ * c₁)) / ((2 : K) * (s - (2 : K)) * (s - (2 : K)) * c₂ * c₂ * c₂))]⟩,
       ⟨2, 1, [((2 : K) * c₁), (((-(81 : K) * (v₃ : K) * c₁ * c₁)) / ((2 : K) * s))]⟩,
       ⟨2, 1, [(((-c₁)) / (c₂)), ((((6 : K) * (v₃ : K) * c₁ * c₁)) / (c₂ * s))]⟩,
       ⟨2, -2, [(((c₂ * c₂ * c₂)) / ((162 : K) * c₁ * c₁)), ((((4 : K) * c₂ * c₂ * c₂ * s + (3 : K) * c₂ * c₂ * c₂)) / ((24 : K) * c₁ * s))]⟩,
       ⟨2, -2, [(((-c₂ * s)) / ((6 : K) * (s - (2 : K)))), ((((35 : K) * (v₁ : K) * c₁ * c₂ * s - (70 : K) * (v₁ : K) * c₁ * c₂ - (24 : K) * (v₂ : K) * c₁ * c₂ - (35 : K) * (v₃ : K) * c₁ * c₂ * s + (94 : K) * (v₃ : K) * c₁ * c₂ + (27 : K) * c₁ * c₂ * s - (78 : K) * c₁ * c₂)) / ((8 : K) * (s - (2 : K)) * (s - (2 : K))))]⟩,
       ⟨2, 0, [(1 : K), (-(27 : K) * c₁)]⟩,
       ⟨2, 0, [(1 : K), ((((108 : K) * c₁ * s + (81 : K) * c₁)) / ((4 : K) * s))]⟩,
       ⟨2, 0, [(1 : K), (((-(27 : K) * c₁ * s + (6 : K) * c₁)) / (s))]⟩,
       ⟨1, 0, [c₁]⟩,
       ⟨2, 0, [c₂, (-(27 : K) * (v₂ : K) * c₁ * c₂)]⟩,
       ⟨2, 0, [(1 : K), (-(27 : K) * (v₃ : K) * c₁)]⟩,
       ⟨1, 0, [c₁]⟩,
       ⟨1, 0, [c₂]⟩,
       ⟨2, 0, [(1 : K), ((((108 : K) * (v₃ : K) * c₁ * s + (81 : K) * (v₃ : K) * c₁)) / ((4 : K) * s))]⟩,
       ⟨1, 0, [c₁]⟩,
       ⟨2, 0, [c₂, (((-(27 : K) * (v₂ : K) * c₁ * c₂ * s + (6 : K) * (v₂ : K) * c₁ * c₂)) / (s))]⟩,
       ⟨2, 0, [(1 : K), (((-(27 : K) * (v₃ : K) * c₁ * s + (6 : K) * (v₃ : K) * c₁)) / (s))]⟩,
       ⟨1, 0, [(((-c₁)) / (c₂))]⟩,
       ⟨2, 0, [(1 : K), ((((54 : K) * (v₂ : K) * c₁ * s - (108 : K) * (v₃ : K) * c₁ * s - (69 : K) * (v₃ : K) * c₁ + (54 : K) * c₁ * s)) / ((2 : K) * s))]⟩,
       ⟨2, 1, [((c₁) / (c₂)), ((((54 : K) * (v₂ : K) * c₁ * c₁ * s - (108 : K) * (v₃ : K) * c₁ * c₁ * s - (81 : K) * (v₃ : K) * c₁ * c₁ + (54 : K) * c₁ * c₁ * s)) / ((2 : K) * c₂ * s))]⟩,
       ⟨1, 2, [((((162 : K) * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂))]⟩,
       ⟨2, 0, [(1 : K)]⟩,
       ⟨2, 0, [(((c₁ * c₁ * s)) / ((s - (2 : K)) * c₂ * c₂)), (((-(105 : K) * (v₁ : K) * c₁ * c₁ * c₁ * s + (210 : K) * (v₁ : K) * c₁ * c₁ * c₁ + (72 : K) * (v₂ : K) * c₁ * c₁ * c₁ - (108 : K) * (v₃ : K) * c₁ * c₁ * c₁ * s * s + (345 : K) * (v₃ : K) * c₁ * c₁ * c₁ * s - (330 : K) * (v₃ : K) * c₁ * c₁ * c₁ - (105 : K) * c₁ * c₁ * c₁ * s + (282 : K) * c₁ * c₁ * c₁)) / ((4 : K) * (s - (2 : K)) * (s - (2 : K)) * c₂ * c₂))]⟩,
       ⟨2, 2, [(((-(6 : K) * c₁ * c₁ * c₁ * c₁ * s)) / ((s - (2 : K)) * c₂ * c₂ * c₂ * c₂)), ((((315 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s - (630 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (324 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (720 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s - (72 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (315 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s + (846 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (324 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (333 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s - (846 : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / ((2 : K) * (s - (2 : K)) * (s - (2 : K)) * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 0, [(((c₁ * c₁ * s)) / ((s - (2 : K)) * c₂ * c₂))]⟩,
       ⟨2, 2, [((((6 : K) * c₁ * c₁ * c₁ * c₁ * s)) / ((s - (2 : K)) * c₂ * c₂ * c₂ * c₂)), (((-(315 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s + (630 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (324 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s + (720 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s + (72 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (315 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s - (846 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (324 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s + (333 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s + (846 : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / ((2 : K) * (s - (2 : K)) * (s - (2 : K)) * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 2, [((((6 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s)) / ((s - (2 : K)) * c₂ * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 2, [((((6 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s)) / ((s - (2 : K)) * c₂ * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 4, [((((324 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s - (324 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s - (171 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (324 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s)) / ((2 : K) * (s - (2 : K)) * c₂ * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨2, 1, [(((-c₁ * c₁ * c₁ * s)) / ((s - (2 : K)) * c₂ * c₂ * c₂)), ((((105 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * s - (210 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ - (72 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (108 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s * s - (321 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s + (282 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ + (105 : K) * c₁ * c₁ * c₁ * c₁ * s - (282 : K) * c₁ * c₁ * c₁ * c₁)) / ((4 : K) * (s - (2 : K)) * (s - (2 : K)) * c₂ * c₂ * c₂))]⟩,
       ⟨1, 2, [((((108 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s - (108 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s - (57 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ + (108 : K) * c₁ * c₁ * c₁ * c₁ * s)) / ((4 : K) * (s - (2 : K)) * c₂ * c₂ * c₂))]⟩,
       ⟨1, 0, [(-(1 : K))]⟩,
       ⟨1, 2, [(((-(108 : K) * (v₂ : K) * c₁ * s + (108 : K) * (v₃ : K) * c₁ * s + (57 : K) * (v₃ : K) * c₁ - (108 : K) * c₁ * s)) / ((4 : K) * s))]⟩,
       ⟨1, 0, [(((-(36 : K) * (v₂ : K) * c₂ * c₂ * s + (36 : K) * (v₃ : K) * c₂ * c₂ * s + (19 : K) * (v₃ : K) * c₂ * c₂ - (36 : K) * c₂ * c₂ * s)) / ((8 : K) * c₁ * s))]⟩,
       ⟨1, 0, [(-(1 : K))]⟩,
       ⟨1, -2, [(((-(4 : K) * s)) / ((3 : K) * c₁ * (((36 : K) * s * (v₂ : K)) - ((36 : K) * s * (v₃ : K)) + ((36 : K) * s) - ((19 : K) * (v₃ : K)))))]⟩,
       ⟨1, 0, [(((-(8 : K) * c₁ * s)) / (c₂ * c₂ * (((36 : K) * s * (v₂ : K)) - ((36 : K) * s * (v₃ : K)) + ((36 : K) * s) - ((19 : K) * (v₃ : K)))))]⟩,
       ⟨⟨1, 0, [(-(2 : K))]⟩, ⟨1, -1, [(((-(8 : K) * s)) / ((3 : K) * (((36 : K) * s * (v₂ : K)) - ((36 : K) * s * (v₃ : K)) + ((36 : K) * s) - ((19 : K) * (v₃ : K)))))]⟩, ⟨1, 0, [(((1 : K)) / (c₂))]⟩, ⟨1, -1, [((((4 : K) * s)) / ((3 : K) * c₂ * (((36 : K) * s * (v₂ : K)) - ((36 : K) * s * (v₃ : K)) + ((36 : K) * s) - ((19 : K) * (v₃ : K)))))]⟩⟩,
       ⟨⟨1, 0, [(-(1 : K))]⟩, ⟨1, -2, [((((4 : K) * c₂ * s)) / ((81 : K) * c₁ * (((36 : K) * s * (v₂ : K)) - ((36 : K) * s * (v₃ : K)) + ((36 : K) * s) - ((19 : K) * (v₃ : K)))))]⟩, ⟨1, 2, [((((162 : K) * c₁ * c₁)) / (c₂ * c₂ * c₂))]⟩, ⟨1, 0, [(((-(8 : K) * c₁ * s)) / (c₂ * c₂ * (((36 : K) * s * (v₂ : K)) - ((36 : K) * s * (v₃ : K)) + ((36 : K) * s) - ((19 : K) * (v₃ : K)))))]⟩⟩,
       ⟨⟨1, 2, [(((-(108 : K) * (v₂ : K) * c₁ * s + (108 : K) * (v₃ : K) * c₁ * s + (57 : K) * (v₃ : K) * c₁ - (108 : K) * c₁ * s)) / ((4 : K) * s))]⟩, ⟨1, 0, [((((36 : K) * (v₂ : K) * c₁ * c₂ * s - (36 : K) * (v₃ : K) * c₁ * c₂ * s - (19 : K) * (v₃ : K) * c₁ * c₂ + (36 : K) * c₁ * c₂ * s)) / ((8 : K) * (s - (2 : K))))]⟩, ⟨1, 2, [((((108 : K) * (v₂ : K) * c₁ * s - (108 : K) * (v₃ : K) * c₁ * s - (57 : K) * (v₃ : K) * c₁ + (108 : K) * c₁ * s)) / ((4 : K) * c₂ * s))]⟩, ⟨1, 0, [(((-(36 : K) * (v₂ : K) * c₁ * s + (36 : K) * (v₃ : K) * c₁ * s + (19 : K) * (v₃ : K) * c₁ - (36 : K) * c₁ * s)) / ((8 : K) * (s - (2 : K))))]⟩⟩⟩ := by
  dsimp (config := { zeta := true, beta := true, iota := true, proj := true }) only [B1StepStgCond]
  try generalize h__d3 : (((19 : K) * s * (v₁ : K)) - ((19 : K) * s * (v₂ : K)) - ((12 : K) * (v₁ : K)) + ((6 : K) * (v₂ : K)) + ((6 : K) * (v₃ : K)) - (6 : K)) = d__3 at *
  try generalize h__d4 : (((36 : K) * s * (v₂ : K)) - ((36 : K) * s * (v₃ : K)) + ((36 : K) * s) - ((19 : K) * (v₃ : K))) = d__4 at *
  try generalize h__d2 : (((2 : K) * (v₁ : K)) - (v₂ : K) - (v₃ : K) + (1 : K)) = d__2 at *
  try generalize h__d5 : (((76 : K) * s) + (81 : K)) = d__5 at *
  try generalize h__d9 : (s - (21 : K)) = d__9 at *
  try generalize h__d10 : (s - (3 : K)) = d__10 at *
  try generalize h__d6 : (s + (1 : K)) = d__6 at *
  try generalize h__d7 : (s - (1 : K)) = d__7 at *
  try generalize h__d8 : (s - (2 : K)) = d__8 at *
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
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (hc1) hs) (mul_ne_zero ((by norm_num : (81 : K) ≠ 0)) hs_nz6))⟩, by b1_jp,
      (by b1_om), by b1_jp⟩,
     ⟨⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-2 : K) ≠ 0)) hs) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (hs_nz6) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-2 : K) ≠ 0)) hs) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (hs_nz6) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-2 : K) ≠ 0)) hs) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (hs_nz6) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero ((by norm_num : (-2 : K) ≠ 0)) hc1) (hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero ((by norm_num : (-2 : K) ≠ 0)) hc1) (hc2)), by b1_om, by b1_om, by b1_eq⟩,
      by b1_jp,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (hs) hc1) hc1) (mul_ne_zero (mul_ne_zero (hs_nz6) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩⟩,
     ⟨by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev⟩,
     ⟨by b1_jp, ⟨by b1_om, by b1_om, by b1_om, by b1_zto, by b1_nz_goal (by norm_num : (1 : K) ≠ 0)⟩, by b1_jp, by b1_jp,
      by b1_jp, (by b1_om), by b1_jp,
      by b1_jp, by b1_jp, (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_zto, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (9 : K) ≠ 0)) hc1) hc1) hc1) hc1) hc1) hc1) hs_nz2) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (2 : K) ≠ 0)) hs_nz6) hc2) hc2) hc2) hc2) hc2))⟩, by b1_jp,
      (by b1_om), by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_zto, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (3 : K) ≠ 0)) hc1) hc1) hc1) hc1) hs_nz2) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (4 : K) ≠ 0)) hs_nz6) hc2) hc2) hc2))⟩, by b1_jp⟩,
     ⟨⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-6 : K) ≠ 0)) hs) hc1) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hs_nz6) hc2) hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-6 : K) ≠ 0)) hs) hc1) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hs_nz6) hc2) hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-6 : K) ≠ 0)) hs) hc1) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hs_nz6) hc2) hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (by norm_num : (-1 : K) ≠ 0), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-3 : K) ≠ 0)) hc1) hs_nz2) (mul_ne_zero ((by norm_num : (4 : K) ≠ 0)) hs)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-1 : K) ≠ 0)) hc2) hc2) hs_nz2) (mul_ne_zero (mul_ne_zero ((by norm_num : (8 : K) ≠ 0)) hc1) hs)), by b1_om, by b1_om, by b1_eq⟩,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp⟩⟩

set_option linter.unusedVariables false in
set_option maxHeartbeats 6000000 in
private theorem c1a_Bm_lt1_R3_cond {K : Type u} [Field K] [CharZero K]
    (v₁ v₂ v₃ : ℤ) {c₁ c₂ s : K}
    (hc1 : c₁ ≠ 0) (hc2 : c₂ ≠ 0) (hs : s ≠ 0)
    (hv2 : v₂ ≤ -2)
    (hv3 : v₃ ≠ 0)
    (hd : v₃ ≤ v₁)
    (hcmp : v₁ - v₃ < -v₂ - 2)
    (hha : 2 * v₁ - v₂ - v₃ + 1 ≠ 0)
    (hv_nz1 : (v₃ : K) ≠ 0)
    (hv_nz2 : (((2 : K) * (v₁ : K)) - (v₂ : K) - (v₃ : K) + (1 : K)) ≠ 0)
    (hs_nz1 : (((19 : K) * s * (v₁ : K)) - ((19 : K) * s * (v₂ : K)) - ((12 : K) * (v₁ : K)) + ((6 : K) * (v₂ : K)) + ((6 : K) * (v₃ : K)) - (6 : K)) ≠ 0)
    (hs_nz2 : (((36 : K) * s * (v₂ : K)) - ((36 : K) * s * (v₃ : K)) + ((36 : K) * s) - ((19 : K) * (v₃ : K))) ≠ 0)
    (hs_nz3 : (((76 : K) * s) + (81 : K)) ≠ 0)
    (hs_nz4 : (s + (1 : K)) ≠ 0)
    (hs_nz5 : (s - (1 : K)) ≠ 0)
    (hs_nz6 : (s - (2 : K)) ≠ 0)
    (hs_nz7 : (s - (21 : K)) ≠ 0)
    (hs_nz8 : (s - (3 : K)) ≠ 0) :
    B1StepStgCond ⟨.XE (.TL), .XR, .XE (.TL), .XL, .XL, .XE (.TR), .XL, .XE (.TE 0), .XL, .XE (.TR), .XL, .XR, .XR, .XE (.TE 0), .XE (.TE 0), .XE (.TE 0)⟩ (v₁) (v₂) (v₃) (c₁) c₂
      ⟨(-v₃), (v₁ - v₃ + 1), (-v₂), (v₁ - v₂)⟩ ⟨(-v₃), (2 * v₁ - 2 * v₃ + 2), (-v₁ - v₂ + v₃ - 1), (v₁ - v₂)⟩ ⟨(-v₃), (v₁ - v₃ + 1), (-v₂), (v₁ - v₂)⟩
      ⟨⟨1, 0, [(-(2 : K))]⟩, ⟨1, -1, [(((-(8 : K) * s)) / ((3 : K) * (((36 : K) * s * (v₂ : K)) - ((36 : K) * s * (v₃ : K)) + ((36 : K) * s) - ((19 : K) * (v₃ : K)))))]⟩, ⟨1, 0, [(((1 : K)) / (c₂))]⟩, ⟨1, -1, [((((4 : K) * s)) / ((3 : K) * c₂ * (((36 : K) * s * (v₂ : K)) - ((36 : K) * s * (v₃ : K)) + ((36 : K) * s) - ((19 : K) * (v₃ : K)))))]⟩⟩
      ⟨⟨1, 0, [(-(12 : K))]⟩, ⟨1, -1, [(((-(3 : K) * c₁)) / ((s - (2 : K))))]⟩, ⟨1, 1, [(((-(4 : K) * s + (8 : K))) / (c₂))]⟩, ⟨1, 0, [(((-c₁)) / (c₂))]⟩⟩
      ⟨⟨1, 0, [(-(4 : K))]⟩, ⟨1, 0, [((((4 : K) * c₁)) / ((s - (2 : K))))]⟩, ⟨1, 0, [(((s + (1 : K))) / (c₂))]⟩, ⟨1, 0, [(((-c₁ * s - c₁)) / ((s - (2 : K)) * c₂))]⟩⟩
      ⟨(-v₃), (v₁ - v₃ + 1), (-v₂), (v₁ - v₂)⟩ ⟨(-v₃), (v₁ + v₂ - v₃ + 2), (-2 * v₂ - 1), (v₁ - v₂)⟩ ⟨(-v₃), (v₁ - v₃ + 1), (-v₂), (v₁ - v₂)⟩
      ⟨⟨1, -1, [(((-(8 : K) * s)) / ((3 : K) * c₂ * (((36 : K) * s * (v₂ : K)) - ((36 : K) * s * (v₃ : K)) + ((36 : K) * s) - ((19 : K) * (v₃ : K)))))]⟩,
       ⟨1, 0, [((((12 : K) * c₁)) / (c₂))]⟩,
       ⟨1, 0, [((((4 : K) * c₁ * s + (4 : K) * c₁)) / ((s - (2 : K)) * c₂))]⟩,
       ⟨1, 0, [(24 : K)]⟩,
       ⟨1, 0, [(((-(4 : K))) / (c₂))]⟩,
       ⟨1, 1, [(((-(8 : K) * c₁ * s - (8 : K) * c₁)) / (c₂ * c₂))]⟩,
       ⟨1, -1, [((((4 : K) * s * s + (4 : K) * s)) / ((3 : K) * c₂ * c₂ * (((36 : K) * s * (v₂ : K)) - ((36 : K) * s * (v₃ : K)) + ((36 : K) * s) - ((19 : K) * (v₃ : K)))))]⟩,
       ⟨1, 0, [(((c₁ * c₁ * s + c₁ * c₁)) / ((s - (2 : K)) * c₂ * c₂))]⟩,
       ⟨1, -1, [(((-(128 : K) * s)) / (c₂ * (((36 : K) * s * (v₂ : K)) - ((36 : K) * s * (v₃ : K)) + ((36 : K) * s) - ((19 : K) * (v₃ : K)))))]⟩,
       ⟨1, -1, [(((-(16 : K) * c₁ * c₁ * s * s - (16 : K) * c₁ * c₁ * s)) / ((3 : K) * c₂ * c₂ * c₂ * (s - (2 : K)) * (((36 : K) * s * (v₂ : K)) - ((36 : K) * s * (v₃ : K)) + ((36 : K) * s) - ((19 : K) * (v₃ : K)))))]⟩,
       ⟨1, -1, [((((32 : K) * c₁ * c₁ * s * s + (32 : K) * c₁ * c₁ * s)) / (c₂ * c₂ * (s - (2 : K)) * (((36 : K) * s * (v₂ : K)) - ((36 : K) * s * (v₃ : K)) + ((36 : K) * s) - ((19 : K) * (v₃ : K)))))]⟩,
       ⟨1, 0, [(((-(96 : K) * c₁ * c₁)) / ((s - (2 : K)) * c₂))]⟩,
       ⟨1, -2, [(((-(16 : K) * c₁ * s)) / (c₂ * (s - (2 : K)) * (((36 : K) * s * (v₂ : K)) - ((36 : K) * s * (v₃ : K)) + ((36 : K) * s) - ((19 : K) * (v₃ : K)))))]⟩,
       ⟨1, -1, [(((-(128 : K) * c₁ * c₁ * s * s - (128 : K) * c₁ * c₁ * s)) / (c₂ * c₂ * c₂ * (s - (2 : K)) * (((36 : K) * s * (v₂ : K)) - ((36 : K) * s * (v₃ : K)) + ((36 : K) * s) - ((19 : K) * (v₃ : K)))))]⟩,
       ⟨1, -1, [((((32 : K) * s)) / ((((36 : K) * s * (v₂ : K)) - ((36 : K) * s * (v₃ : K)) + ((36 : K) * s) - ((19 : K) * (v₃ : K)))))]⟩,
       ⟨1, -1, [(((-(16 : K) * s)) / ((3 : K) * c₂ * (((36 : K) * s * (v₂ : K)) - ((36 : K) * s * (v₃ : K)) + ((36 : K) * s) - ((19 : K) * (v₃ : K)))))]⟩,
       ⟨1, -1, [(((-c₂ * c₂)) / ((8 : K) * c₁ * (s + (1 : K))))]⟩,
       ⟨1, 1, [((((108 : K) * (v₂ : K) * c₁ * c₁ * s - (108 : K) * (v₃ : K) * c₁ * c₁ * s - (57 : K) * (v₃ : K) * c₁ * c₁ + (108 : K) * c₁ * c₁ * s)) / ((4 : K) * (s - (2 : K)) * s))]⟩,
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
       ⟨1, -1, [((((320 : K) * s)) / ((3 : K) * c₂ * (((36 : K) * s * (v₂ : K)) - ((36 : K) * s * (v₃ : K)) + ((36 : K) * s) - ((19 : K) * (v₃ : K)))))]⟩,
       ⟨1, 1, [(((-(8 : K) * c₁ * c₁ * s - (8 : K) * c₁ * c₁)) / (c₂ * c₂))]⟩,
       ⟨1, 0, [(1 : K)]⟩,
       ⟨1, 0, [(((c₁ * c₁ * s + c₁ * c₁)) / ((s - (2 : K)) * c₂ * c₂))]⟩,
       ⟨1, -1, [((((4 : K) * c₁ * c₁ * s * s * s + (8 : K) * c₁ * c₁ * s * s + (4 : K) * c₁ * c₁ * s)) / ((3 : K) * c₂ * c₂ * c₂ * (s - (2 : K)) * (((36 : K) * s * (v₂ : K)) - ((36 : K) * s * (v₃ : K)) + ((36 : K) * s) - ((19 : K) * (v₃ : K)))))]⟩,
       ⟨1, -1, [((((4 : K) * c₁ * s * s + (4 : K) * c₁ * s)) / ((3 : K) * c₂ * c₂ * (((36 : K) * s * (v₂ : K)) - ((36 : K) * s * (v₃ : K)) + ((36 : K) * s) - ((19 : K) * (v₃ : K)))))]⟩,
       ⟨1, -1, [(((-(4 : K) * c₁ * c₁ * s * s * s - (8 : K) * c₁ * c₁ * s * s - (4 : K) * c₁ * c₁ * s)) / ((3 : K) * c₂ * c₂ * c₂ * (s - (2 : K)) * (((36 : K) * s * (v₂ : K)) - ((36 : K) * s * (v₃ : K)) + ((36 : K) * s) - ((19 : K) * (v₃ : K)))))]⟩,
       ⟨1, -1, [(((-(16 : K) * c₁ * c₁ * c₁ * s * s * s - (32 : K) * c₁ * c₁ * c₁ * s * s - (16 : K) * c₁ * c₁ * c₁ * s)) / ((3 : K) * c₂ * c₂ * c₂ * c₂ * (s - (2 : K)) * (((36 : K) * s * (v₂ : K)) - ((36 : K) * s * (v₃ : K)) + ((36 : K) * s) - ((19 : K) * (v₃ : K)))))]⟩,
       ⟨1, -1, [(((-(16 : K) * c₁ * c₁ * c₁ * s * s * s - (32 : K) * c₁ * c₁ * c₁ * s * s - (16 : K) * c₁ * c₁ * c₁ * s)) / ((3 : K) * c₂ * c₂ * c₂ * c₂ * (s - (2 : K)) * (((36 : K) * s * (v₂ : K)) - ((36 : K) * s * (v₃ : K)) + ((36 : K) * s) - ((19 : K) * (v₃ : K)))))]⟩,
       ⟨1, -2, [(((-(1216 : K) * c₁ * c₁ * s * s * s * s - (2432 : K) * c₁ * c₁ * s * s * s - (1216 : K) * c₁ * c₁ * s * s)) / ((9 : K) * c₂ * c₂ * c₂ * c₂ * (s - (2 : K)) * (((36 : K) * s * (v₂ : K)) - ((36 : K) * s * (v₃ : K)) + ((36 : K) * s) - ((19 : K) * (v₃ : K))) * (((36 : K) * s * (v₂ : K)) - ((36 : K) * s * (v₃ : K)) + ((36 : K) * s) - ((19 : K) * (v₃ : K)))))]⟩,
       ⟨1, -1, [(((-(16 : K) * c₁ * c₁ * s * s * s + (16 : K) * c₁ * c₁ * s)) / ((3 : K) * c₂ * c₂ * c₂ * (s - (2 : K)) * (((36 : K) * s * (v₂ : K)) - ((36 : K) * s * (v₃ : K)) + ((36 : K) * s) - ((19 : K) * (v₃ : K)))))]⟩,
       ⟨1, -1, [(((-(16 : K) * c₁ * c₁ * s * s * s + (320 : K) * c₁ * c₁ * s * s + (336 : K) * c₁ * c₁ * s)) / ((3 : K) * c₂ * c₂ * c₂ * (s - (2 : K)) * (((36 : K) * s * (v₂ : K)) - ((36 : K) * s * (v₃ : K)) + ((36 : K) * s) - ((19 : K) * (v₃ : K)))))]⟩,
       ⟨1, 0, [(-(1 : K))]⟩,
       ⟨1, -1, [(((-(76 : K) * s)) / ((3 : K) * c₁ * (((36 : K) * s * (v₂ : K)) - ((36 : K) * s * (v₃ : K)) + ((36 : K) * s) - ((19 : K) * (v₃ : K)))))]⟩,
       ⟨1, 0, [(((-c₂ * s + (21 : K) * c₂)) / (c₁ * (s + (1 : K))))]⟩,
       ⟨1, 0, [(-(1 : K))]⟩,
       ⟨1, 1, [(((-(108 : K) * (v₂ : K) * c₁ * s + (108 : K) * (v₃ : K) * c₁ * s + (57 : K) * (v₃ : K) * c₁ - (108 : K) * c₁ * s)) / ((76 : K) * s))]⟩,
       ⟨1, 0, [(((-c₁ * s - c₁)) / ((s - (21 : K)) * c₂))]⟩,
       ⟨⟨1, 0, [(-(24 : K))]⟩, ⟨1, 0, [(((-(24 : K) * c₁)) / ((19 : K)))]⟩, ⟨1, 0, [(((4 : K)) / (c₂))]⟩, ⟨1, 0, [((((4 : K) * c₁)) / ((19 : K) * c₂))]⟩⟩,
       ⟨⟨1, 0, [(-(1 : K))]⟩, ⟨1, -1, [(((-c₂)) / ((8 : K) * (s - (21 : K))))]⟩, ⟨1, 1, [(((-(8 : K) * c₁ * s - (8 : K) * c₁)) / (c₂ * c₂))]⟩, ⟨1, 0, [(((-c₁ * s - c₁)) / ((s - (21 : K)) * c₂))]⟩⟩,
       ⟨⟨1, -1, [(((-(76 : K) * s)) / ((3 : K) * c₁ * (((36 : K) * s * (v₂ : K)) - ((36 : K) * s * (v₃ : K)) + ((36 : K) * s) - ((19 : K) * (v₃ : K)))))]⟩, ⟨1, 0, [(((-(19 : K) * c₁)) / ((s - (2 : K))))]⟩, ⟨1, -1, [(((-(4 : K) * s * s + (84 : K) * s)) / ((3 : K) * c₁ * c₂ * (((36 : K) * s * (v₂ : K)) - ((36 : K) * s * (v₃ : K)) + ((36 : K) * s) - ((19 : K) * (v₃ : K)))))]⟩, ⟨1, 0, [(((-c₁ * s + (21 : K) * c₁)) / ((s - (2 : K)) * c₂))]⟩⟩⟩ := by
  dsimp (config := { zeta := true, beta := true, iota := true, proj := true }) only [B1StepStgCond]
  try generalize h__d3 : (((19 : K) * s * (v₁ : K)) - ((19 : K) * s * (v₂ : K)) - ((12 : K) * (v₁ : K)) + ((6 : K) * (v₂ : K)) + ((6 : K) * (v₃ : K)) - (6 : K)) = d__3 at *
  try generalize h__d4 : (((36 : K) * s * (v₂ : K)) - ((36 : K) * s * (v₃ : K)) + ((36 : K) * s) - ((19 : K) * (v₃ : K))) = d__4 at *
  try generalize h__d2 : (((2 : K) * (v₁ : K)) - (v₂ : K) - (v₃ : K) + (1 : K)) = d__2 at *
  try generalize h__d5 : (((76 : K) * s) + (81 : K)) = d__5 at *
  try generalize h__d9 : (s - (21 : K)) = d__9 at *
  try generalize h__d10 : (s - (3 : K)) = d__10 at *
  try generalize h__d6 : (s + (1 : K)) = d__6 at *
  try generalize h__d7 : (s - (1 : K)) = d__7 at *
  try generalize h__d8 : (s - (2 : K)) = d__8 at *
  refine ⟨⟨by omega, by omega, by omega, by omega, by omega, by omega,
      by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
      by omega, by omega, by omega, by omega⟩,
     ⟨by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero ((by norm_num : (-4 : K) ≠ 0)) (hc2))⟩, by b1_jp,
      (by b1_om), by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (4 : K) ≠ 0)) hs) hs_nz4) (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (3 : K) ≠ 0)) hc2) hc2) hs_nz2))⟩, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-16 : K) ≠ 0)) hc1) hs) (mul_ne_zero (mul_ne_zero (hc2) hs_nz6) hs_nz2))⟩, by b1_jp,
      (by b1_om), by b1_jp⟩,
     ⟨⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-128 : K) ≠ 0)) hs) hs_nz4) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2) hs_nz6) hs_nz2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-128 : K) ≠ 0)) hs) hs_nz4) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2) hs_nz6) hs_nz2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-128 : K) ≠ 0)) hs) hs_nz4) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2) hs_nz6) hs_nz2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero ((by norm_num : (-128 : K) ≠ 0)) hs) (mul_ne_zero (hc2) hs_nz2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero ((by norm_num : (-128 : K) ≠ 0)) hs) (mul_ne_zero (hc2) hs_nz2)), by b1_om, by b1_om, by b1_eq⟩,
      by b1_jp,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (hs_nz4) hc1) hc1) (mul_ne_zero (mul_ne_zero (hs_nz6) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩⟩,
     ⟨by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev⟩,
     ⟨by b1_jp, ⟨by b1_om, by b1_om, by b1_om, by b1_zto, by b1_nz_goal (by norm_num : (20 : K) ≠ 0)⟩, by b1_jp, by b1_jp,
      by b1_jp, (by b1_om), by b1_jp,
      by b1_jp, by b1_jp, ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (4 : K) ≠ 0)) hc1) hs) hs_nz4) (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (3 : K) ≠ 0)) hc2) hc2) hs_nz2))⟩, by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_zto, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-1216 : K) ≠ 0)) hc1) hc1) hs) hs) hs_nz4) hs_nz4) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (9 : K) ≠ 0)) hc2) hc2) hc2) hc2) hs_nz6) hs_nz2) hs_nz2))⟩, by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_zto, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-16 : K) ≠ 0)) hs_nz5) hs) hs_nz4) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (3 : K) ≠ 0)) hc2) hc2) hc2) hs_nz6) hs_nz2))⟩, by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_zto, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-16 : K) ≠ 0)) hs_nz7) hs) hs_nz4) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (3 : K) ≠ 0)) hc2) hc2) hc2) hs_nz6) hs_nz2))⟩, by b1_jp⟩,
     ⟨⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (16 : K) ≠ 0)) hs) hs_nz4) hs_nz4) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (3 : K) ≠ 0)) hc2) hc2) hc2) hc2) hs_nz6) hs_nz2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (16 : K) ≠ 0)) hs) hs_nz4) hs_nz4) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (3 : K) ≠ 0)) hc2) hc2) hc2) hc2) hs_nz6) hs_nz2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (16 : K) ≠ 0)) hs) hs_nz4) hs_nz4) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (3 : K) ≠ 0)) hc2) hc2) hc2) hc2) hs_nz6) hs_nz2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (by norm_num : (-1 : K) ≠ 0), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero ((by norm_num : (-76 : K) ≠ 0)) hs) (mul_ne_zero (mul_ne_zero ((by norm_num : (3 : K) ≠ 0)) hc1) hs_nz2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-1 : K) ≠ 0)) hs_nz7) hc2) (mul_ne_zero (hc1) hs_nz4)), by b1_om, by b1_om, by b1_eq⟩,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp⟩⟩

set_option maxHeartbeats 1600000 in
theorem classB1_c1a_Bm_lt1_norm {K : Type u} [Field K] [CharZero K]
    {F₀ F₁ F₂ F₃ : RatFunc K} {v₁ v₂ v₃ : ℤ} {c₁ c₂ : K}
    (hc1 : c₁ ≠ 0) (hc2 : c₂ ≠ 0)
    (hF₀ : HasOrdVal F₀ 0 1) (hF₁ : HasOrdVal F₁ v₁ c₁)
    (hF₂ : HasOrdVal F₂ v₂ c₂) (hF₃ : HasOrdVal F₃ v₃ 1)
    (hv2 : v₂ ≤ -2) (hv3 : v₃ ≠ 0) (hd : v₃ ≤ v₁) (hcmp : v₁ - v₃ < -v₂ - 2) (hha : 2 * v₁ - v₂ - v₃ + 1 ≠ 0) :
    B1NormGoal F₀ F₁ F₂ F₃ := by
  have hv_nz1 : (v₃ : K) ≠ 0 := by
    have heq : (v₃ : K) = ((v₃ : ℤ) : K) := rfl
    rw [heq]; exact Int.cast_ne_zero.mpr (by omega)
  have hv_nz2 : (((2 : K) * (v₁ : K)) - (v₂ : K) - (v₃ : K) + (1 : K)) ≠ 0 := by
    have heq : (((2 : K) * (v₁ : K)) - (v₂ : K) - (v₃ : K) + (1 : K)) = (((((2 : ℤ) * v₁) - v₂ - v₃ + (1 : ℤ)) : ℤ) : K) := by push_cast; ring
    rw [heq]; exact Int.cast_ne_zero.mpr (by omega)
  let sP0 : Polynomial K := polyOfList [(-((12 : K) * (v₁ : K)) + ((6 : K) * (v₂ : K)) + ((6 : K) * (v₃ : K)) - (6 : K)), (((19 : K) * (v₁ : K)) - ((19 : K) * (v₂ : K)))]
  let sP1 : Polynomial K := polyOfList [(-(19 : K) * (v₃ : K)), (((36 : K) * (v₂ : K)) - ((36 : K) * (v₃ : K)) + (36 : K))]
  let sP2 : Polynomial K := polyOfList [(81 : K), (76 : K)]
  let sP3 : Polynomial K := polyOfList [(1 : K), (1 : K)]
  let sP4 : Polynomial K := polyOfList [(-1 : K), (1 : K)]
  let sP5 : Polynomial K := polyOfList [(-2 : K), (1 : K)]
  let sP6 : Polynomial K := polyOfList [(-21 : K), (1 : K)]
  let sP7 : Polynomial K := polyOfList [(-3 : K), (1 : K)]
  obtain ⟨s, hs, hs_all⟩ := exists_ne_zero_eval_ne_zero [sP0, sP1, sP2, sP3, sP4, sP5, sP6, sP7] (by
    intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact poly_ne_zero_of_coeff 0 (by rw [polyOfList_coeff]; dsimp [listCoeff, List.getD]; exact (by have h_fac : (-((12 : K) * (v₁ : K)) + ((6 : K) * (v₂ : K)) + ((6 : K) * (v₃ : K)) - (6 : K)) = (-6 : K) * (((2 : K) * (v₁ : K)) - (v₂ : K) - (v₃ : K) + (1 : K)) := (by ring); rw [h_fac]; exact mul_ne_zero ((by norm_num : (-6 : K) ≠ 0)) hv_nz2 : (-((12 : K) * (v₁ : K)) + ((6 : K) * (v₂ : K)) + ((6 : K) * (v₃ : K)) - (6 : K)) ≠ 0))
    · exact poly_ne_zero_of_coeff 0 (by rw [polyOfList_coeff]; dsimp [listCoeff, List.getD]; exact (by have h_fac : (-(19 : K) * (v₃ : K)) = (-19 : K) * (v₃ : K) := (by ring); rw [h_fac]; exact mul_ne_zero ((by norm_num : (-19 : K) ≠ 0)) hv_nz1 : (-(19 : K) * (v₃ : K)) ≠ 0))
    · exact poly_ne_zero_of_coeff 0 (by rw [polyOfList_coeff]; dsimp [listCoeff, List.getD]; exact (by norm_num : (81 : K) ≠ 0))
    · exact poly_ne_zero_of_coeff 0 (by rw [polyOfList_coeff]; dsimp [listCoeff, List.getD]; exact (by norm_num : (1 : K) ≠ 0))
    · exact poly_ne_zero_of_coeff 0 (by rw [polyOfList_coeff]; dsimp [listCoeff, List.getD]; exact (by norm_num : (-1 : K) ≠ 0))
    · exact poly_ne_zero_of_coeff 0 (by rw [polyOfList_coeff]; dsimp [listCoeff, List.getD]; exact (by norm_num : (-2 : K) ≠ 0))
    · exact poly_ne_zero_of_coeff 0 (by rw [polyOfList_coeff]; dsimp [listCoeff, List.getD]; exact (by norm_num : (-21 : K) ≠ 0))
    · exact poly_ne_zero_of_coeff 0 (by rw [polyOfList_coeff]; dsimp [listCoeff, List.getD]; exact (by norm_num : (-3 : K) ≠ 0))
  )
  have hs_nz1 : (((19 : K) * s * (v₁ : K)) - ((19 : K) * s * (v₂ : K)) - ((12 : K) * (v₁ : K)) + ((6 : K) * (v₂ : K)) + ((6 : K) * (v₃ : K)) - (6 : K)) ≠ 0 := by
    have hev := hs_all sP0 (by simp)
    convert hev using 1; simp only [sP0, polyOfList, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_zero]; ring
  have hs_nz2 : (((36 : K) * s * (v₂ : K)) - ((36 : K) * s * (v₃ : K)) + ((36 : K) * s) - ((19 : K) * (v₃ : K))) ≠ 0 := by
    have hev := hs_all sP1 (by simp)
    convert hev using 1; simp only [sP1, polyOfList, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_zero]; ring
  have hs_nz3 : (((76 : K) * s) + (81 : K)) ≠ 0 := by
    have hev := hs_all sP2 (by simp)
    convert hev using 1; simp only [sP2, polyOfList, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_zero]; ring
  have hs_nz4 : (s + (1 : K)) ≠ 0 := by
    have hev := hs_all sP3 (by simp)
    convert hev using 1; simp only [sP3, polyOfList, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_zero]; ring
  have hs_nz5 : (s - (1 : K)) ≠ 0 := by
    have hev := hs_all sP4 (by simp)
    convert hev using 1; simp only [sP4, polyOfList, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_zero]; ring
  have hs_nz6 : (s - (2 : K)) ≠ 0 := by
    have hev := hs_all sP5 (by simp)
    convert hev using 1; simp only [sP5, polyOfList, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_zero]; ring
  have hs_nz7 : (s - (21 : K)) ≠ 0 := by
    have hev := hs_all sP6 (by simp)
    convert hev using 1; simp only [sP6, polyOfList, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_zero]; ring
  have hs_nz8 : (s - (3 : K)) ≠ 0 := by
    have hev := hs_all sP7 (by simp)
    convert hev using 1; simp only [sP7, polyOfList, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_zero]; ring
  have hcM0 := c1a_Bm_lt1_M0_cond v₁ v₂ v₃ hc1 hc2 hs hv2 hv3 hd hcmp hha hv_nz1 hv_nz2 hs_nz1 hs_nz2 hs_nz3 hs_nz4 hs_nz5 hs_nz6 hs_nz7 hs_nz8
  have hM0 := mkB1CurveBlockA_xtK hF₀ hF₁ hF₂ hF₃ 4 (by b1_om) (-v₂) (-v₂ + v₃ - 1) 1 (by b1_om) 0 1
    (C_k := (((1 : K)) / (c₂))) (D_k := ((c₁) / (c₂))) (div_ne_zero ((by norm_num : (1 : K) ≠ 0)) (hc2)) (div_ne_zero (hc1) (hc2)) (.XL) (.XE (.TE 0)) hcM0.1 hcM0.2.1
    (-v₃) 0 _ _ (by b1_om) (by b1_om) hcM0.2.2.1 hcM0.2.2.2
  have hcM1 := c1a_Bm_lt1_M1_cond v₁ v₂ v₃ hc1 hc2 hs hv2 hv3 hd hcmp hha hv_nz1 hv_nz2 hs_nz1 hs_nz2 hs_nz3 hs_nz4 hs_nz5 hs_nz6 hs_nz7 hs_nz8
  have hM1 := mkB1CurveBlockA_xtK hF₀ hF₁ hF₂ hF₃ 4 (by b1_om) (-v₂) (-v₂ + v₃ - 1) 1 (by b1_om) 0 1
    (C_k := (((2 : K)) / (c₂))) (D_k := ((c₁) / (c₂))) (div_ne_zero ((by norm_num : (2 : K) ≠ 0)) (hc2)) (div_ne_zero (hc1) (hc2)) (.XL) (.XE (.TE 0)) hcM1.1 hcM1.2.1
    (-v₃) 0 _ _ (by b1_om) (by b1_om) hcM1.2.2.1 hcM1.2.2.2
  have hcM2 := c1a_Bm_lt1_M2_cond v₁ v₂ v₃ hc1 hc2 hs hv2 hv3 hd hcmp hha hv_nz1 hv_nz2 hs_nz1 hs_nz2 hs_nz3 hs_nz4 hs_nz5 hs_nz6 hs_nz7 hs_nz8
  have hM2 := mkB1CurveBlockA_xtK hF₀ hF₁ hF₂ hF₃ 4 (by b1_om) (-v₂) (-v₂ + v₃ - 1) 1 (by b1_om) 0 1
    (C_k := (((1 : K)) / (c₂))) (D_k := ((((2 : K) * c₁)) / (c₂))) (div_ne_zero ((by norm_num : (1 : K) ≠ 0)) (hc2)) (div_ne_zero ((by have h_fac : ((2 : K) * c₁) = (2 : K) * c₁ := (by ring); rw [h_fac]; exact mul_ne_zero ((by norm_num : (2 : K) ≠ 0)) hc1 : ((2 : K) * c₁) ≠ 0)) (hc2)) (.XL) (.XE (.TE 0)) hcM2.1 hcM2.2.1
    (-v₃) 0 _ _ (by b1_om) (by b1_om) hcM2.2.2.1 hcM2.2.2.2
  have hcM3 := c1a_Bm_lt1_M3_cond v₁ v₂ v₃ hc1 hc2 hs hv2 hv3 hd hcmp hha hv_nz1 hv_nz2 hs_nz1 hs_nz2 hs_nz3 hs_nz4 hs_nz5 hs_nz6 hs_nz7 hs_nz8
  have hM3 := mkB1CurveBlockA_xtK hF₀ hF₁ hF₂ hF₃ 4 (by b1_om) (-v₂) (-v₂ + v₃ - 1) 1 (by b1_om) 0 1
    (C_k := (((3 : K)) / (c₂))) (D_k := ((c₁) / (c₂))) (div_ne_zero ((by norm_num : (3 : K) ≠ 0)) (hc2)) (div_ne_zero (hc1) (hc2)) (.XL) (.XE (.TE 0)) hcM3.1 hcM3.2.1
    (-v₃) 0 _ _ (by b1_om) (by b1_om) hcM3.2.2.1 hcM3.2.2.2
  have hcM4 := c1a_Bm_lt1_M4_cond v₁ v₂ v₃ hc1 hc2 hs hv2 hv3 hd hcmp hha hv_nz1 hv_nz2 hs_nz1 hs_nz2 hs_nz3 hs_nz4 hs_nz5 hs_nz6 hs_nz7 hs_nz8
  have hM4 := mkB1CurveBlockA_xtK hF₀ hF₁ hF₂ hF₃ 4 (by b1_om) (-v₂) (-v₂ + v₃ - 1) 1 (by b1_om) 0 1
    (C_k := (((1 : K)) / (c₂))) (D_k := ((((3 : K) * c₁)) / (c₂))) (div_ne_zero ((by norm_num : (1 : K) ≠ 0)) (hc2)) (div_ne_zero ((by have h_fac : ((3 : K) * c₁) = (3 : K) * c₁ := (by ring); rw [h_fac]; exact mul_ne_zero ((by norm_num : (3 : K) ≠ 0)) hc1 : ((3 : K) * c₁) ≠ 0)) (hc2)) (.XL) (.XE (.TE 0)) hcM4.1 hcM4.2.1
    (-v₃) 0 _ _ (by b1_om) (by b1_om) hcM4.2.2.1 hcM4.2.2.2
  have hcM5 := c1a_Bm_lt1_M5_cond v₁ v₂ v₃ hc1 hc2 hs hv2 hv3 hd hcmp hha hv_nz1 hv_nz2 hs_nz1 hs_nz2 hs_nz3 hs_nz4 hs_nz5 hs_nz6 hs_nz7 hs_nz8
  have hM5 := mkB1CurveBlockA_xtK hF₀ hF₁ hF₂ hF₃ 4 (by b1_om) (-v₂) (-v₂ + v₃ - 1) 1 (by b1_om) 0 1
    (C_k := ((s) / (c₂))) (D_k := ((((3 : K) * c₁)) / (c₂))) (div_ne_zero (hs) (hc2)) (div_ne_zero ((by have h_fac : ((3 : K) * c₁) = (3 : K) * c₁ := (by ring); rw [h_fac]; exact mul_ne_zero ((by norm_num : (3 : K) ≠ 0)) hc1 : ((3 : K) * c₁) ≠ 0)) (hc2)) (.XL) (.XE (.TE 0)) hcM5.1 hcM5.2.1
    (-v₃) 0 _ _ (by b1_om) (by b1_om) hcM5.2.2.1 hcM5.2.2.2
  have hL0 := b1_step_ord_xt_staged hF₀ hF₁ hF₂ hF₃ hM0.2.2 hM1.2.2 hM2.2.2 _ _ _ _ _ (c1a_Bm_lt1_L0_cond v₁ v₂ v₃ hc1 hc2 hs hv2 hv3 hd hcmp hha hv_nz1 hv_nz2 hs_nz1 hs_nz2 hs_nz3 hs_nz4 hs_nz5 hs_nz6 hs_nz7 hs_nz8)
  have hL1 := b1_step_ord_xt_staged hF₀ hF₁ hF₂ hF₃ hL0.2.1 hM3.2.2 hM4.2.2 _ _ _ _ _ (c1a_Bm_lt1_L1_cond v₁ v₂ v₃ hc1 hc2 hs hv2 hv3 hd hcmp hha hv_nz1 hv_nz2 hs_nz1 hs_nz2 hs_nz3 hs_nz4 hs_nz5 hs_nz6 hs_nz7 hs_nz8)
  have hL2 := b1_step_ord_xt_staged hF₀ hF₁ hF₂ hF₃ hL0.2.2.1 hL1.2.2.1 hM5.2.2 _ _ _ _ _ (c1a_Bm_lt1_L2_cond v₁ v₂ v₃ hc1 hc2 hs hv2 hv3 hd hcmp hha hv_nz1 hv_nz2 hs_nz1 hs_nz2 hs_nz3 hs_nz4 hs_nz5 hs_nz6 hs_nz7 hs_nz8)
  have hL3 := b1_step_ord_xt_staged hF₀ hF₁ hF₂ hF₃ hL0.2.2.2 hL1.2.2.2 hL2.2.2.2 _ _ _ _ _ (c1a_Bm_lt1_L3_cond v₁ v₂ v₃ hc1 hc2 hs hv2 hv3 hd hcmp hha hv_nz1 hv_nz2 hs_nz1 hs_nz2 hs_nz3 hs_nz4 hs_nz5 hs_nz6 hs_nz7 hs_nz8)
  have hR0 := b1_step_ord_xt_staged hF₀ hF₁ hF₂ hF₃ hM2.2.2 hM4.2.2 hM5.2.2 _ _ _ _ _ (c1a_Bm_lt1_R0_cond v₁ v₂ v₃ hc1 hc2 hs hv2 hv3 hd hcmp hha hv_nz1 hv_nz2 hs_nz1 hs_nz2 hs_nz3 hs_nz4 hs_nz5 hs_nz6 hs_nz7 hs_nz8)
  have hR1 := b1_step_ord_xt_staged hF₀ hF₁ hF₂ hF₃ hM1.2.2 hM3.2.2 hR0.2.2.2 _ _ _ _ _ (c1a_Bm_lt1_R1_cond v₁ v₂ v₃ hc1 hc2 hs hv2 hv3 hd hcmp hha hv_nz1 hv_nz2 hs_nz1 hs_nz2 hs_nz3 hs_nz4 hs_nz5 hs_nz6 hs_nz7 hs_nz8)
  have hR2 := b1_step_ord_xt_staged hF₀ hF₁ hF₂ hF₃ hM0.2.2 hR1.2.2.1 hR0.2.2.1 _ _ _ _ _ (c1a_Bm_lt1_R2_cond v₁ v₂ v₃ hc1 hc2 hs hv2 hv3 hd hcmp hha hv_nz1 hv_nz2 hs_nz1 hs_nz2 hs_nz3 hs_nz4 hs_nz5 hs_nz6 hs_nz7 hs_nz8)
  have hR3 := b1_step_ord_xt_staged hF₀ hF₁ hF₂ hF₃ hR2.2.1 hR1.2.1 hR0.2.1 _ _ _ _ _ (c1a_Bm_lt1_R3_cond v₁ v₂ v₃ hc1 hc2 hs hv2 hv3 hd hcmp hha hv_nz1 hv_nz2 hs_nz1 hs_nz2 hs_nz3 hs_nz4 hs_nz5 hs_nz6 hs_nz7 hs_nz8)
  refine finish_xt_chamber ⟨hM0.1, hM0.2.1⟩ ⟨hM1.1, hM1.2.1⟩ ⟨hM2.1, hM2.2.1⟩
    ⟨hM3.1, hM3.2.1⟩ ⟨hM4.1, hM4.2.1⟩ ⟨hM5.1, hM5.2.1⟩
    hL0.1 hL1.1 hL2.1 hL3.1 hR0.1 hR1.1 hR2.1 hR3.1 1 0 1 ?_
  simp only [leftPath, rightPath, step₁₂₃, step₁₂₄, step₁₃₄, step₂₃₄, onTriple, readTriple,
    Function.update_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Fin.isValue, Fin.reduceEq, ↓reduceIte]
  exact pgl2_of_ord_neK hL2.2.1 hR3.2.2.1 0 1 (by dsimp; omega)

end IntegrableSystems.Simplex.ThreeFold.ClassB1GenA4
