module

public import IntegrableSystems.Simplex.ThreeFold.ClassB1Staged

@[expose] public section

namespace IntegrableSystems.Simplex.ThreeFold.ClassB1PlaneB4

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
private theorem c3a_eq21_M0_cond {K : Type u} [Field K] [CharZero K]
    (v₁ v₂ v₃ : ℤ) {c₁ c₂ s : K}
    (hc1 : c₁ ≠ 0) (hc2 : c₂ ≠ 0) (hs : s ≠ 0)
    (hv1 : v₁ ≤ -2)
    (hv2 : v₂ = 2 * v₁ - 1)
    (hv3 : v₃ = 0)
    (hv_nz1 : ((v₁ : K) - (1 : K)) ≠ 0)
    (hs_nz1 : (((3 : K) * c₂ * (v₁ : K)) - ((3 : K) * c₂) + ((4 : K) * (s * s))) ≠ 0)
    (hs_nz2 : (((4 : K) * s) + (5 : K)) ≠ 0) :
    XTCondQ (.XR) 0 ((2 * v₁ - 1) * 1 + (v₁ - v₂)) ⟨7, 0, [1]⟩ ⟨7, 0, [c₂ * ((((1 : K)) / (c₂)))]⟩ ∧
    XTCondQ (.XL) (match (.XR : XTMode) with | .XL => 0 | .XR => (2 * v₁ - 1) * 1 + (v₁ - v₂) | .XE _ => 0) ((0) * 1 + (-1))
      (xtAddJ (.XR) ⟨7, 0, [1]⟩ ⟨7, 0, [c₂ * ((((1 : K)) / (c₂)))]⟩) ⟨7, 1, [(1 : K)]⟩ ∧
    JPDivOK ⟨7, 0, [-(c₁ * ((((1 : K)) / (c₂))))]⟩ (xtAddJ (.XL) (xtAddJ (.XR) ⟨7, 0, [1]⟩ ⟨7, 0, [c₂ * ((((1 : K)) / (c₂)))]⟩) ⟨7, 1, [(1 : K)]⟩) ⟨3, 0, [(((-c₁)) / (c₂))]⟩ ∧
    JPDivOK (jpMul ⟨7, 1, [(1 : K)]⟩ ⟨3, 0, [(((-c₁)) / (c₂))]⟩) ⟨7, 0, [(((1 : K)) / (c₂))]⟩ ⟨3, 1, [(-c₁)]⟩ := by
  try generalize h__d1 : ((v₁ : K) - (1 : K)) = d__1 at *
  try generalize h__d2 : (((3 : K) * c₂ * (v₁ : K)) - ((3 : K) * c₂) + ((4 : K) * (s * s))) = d__2 at *
  try generalize h__d3 : (((4 : K) * s) + (5 : K)) = d__3 at *
  refine ⟨(by b1_om), (by b1_om),
    ⟨by b1_om, by b1_nz_goal (by norm_num : (1 : K) ≠ 0), by b1_om, by b1_om, by b1_eq⟩,
    ⟨by b1_om, by b1_nz_goal (div_ne_zero ((by norm_num : (1 : K) ≠ 0)) (hc2)), by b1_om, by b1_om, by b1_eq⟩⟩

set_option linter.unusedVariables false in
private theorem c3a_eq21_M1_cond {K : Type u} [Field K] [CharZero K]
    (v₁ v₂ v₃ : ℤ) {c₁ c₂ s : K}
    (hc1 : c₁ ≠ 0) (hc2 : c₂ ≠ 0) (hs : s ≠ 0)
    (hv1 : v₁ ≤ -2)
    (hv2 : v₂ = 2 * v₁ - 1)
    (hv3 : v₃ = 0)
    (hv_nz1 : ((v₁ : K) - (1 : K)) ≠ 0)
    (hs_nz1 : (((3 : K) * c₂ * (v₁ : K)) - ((3 : K) * c₂) + ((4 : K) * (s * s))) ≠ 0)
    (hs_nz2 : (((4 : K) * s) + (5 : K)) ≠ 0) :
    XTCondQ (.XR) 0 ((2 * v₁ - 1) * 1 + (v₁ - v₂)) ⟨7, 0, [1]⟩ ⟨7, 0, [c₂ * ((((2 : K)) / (c₂)))]⟩ ∧
    XTCondQ (.XL) (match (.XR : XTMode) with | .XL => 0 | .XR => (2 * v₁ - 1) * 1 + (v₁ - v₂) | .XE _ => 0) ((0) * 1 + (-1))
      (xtAddJ (.XR) ⟨7, 0, [1]⟩ ⟨7, 0, [c₂ * ((((2 : K)) / (c₂)))]⟩) ⟨7, 1, [(1 : K)]⟩ ∧
    JPDivOK ⟨7, 0, [-(c₁ * ((((2 : K)) / (c₂))))]⟩ (xtAddJ (.XL) (xtAddJ (.XR) ⟨7, 0, [1]⟩ ⟨7, 0, [c₂ * ((((2 : K)) / (c₂)))]⟩) ⟨7, 1, [(1 : K)]⟩) ⟨3, 0, [(((-c₁)) / (c₂))]⟩ ∧
    JPDivOK (jpMul ⟨7, 1, [(1 : K)]⟩ ⟨3, 0, [(((-c₁)) / (c₂))]⟩) ⟨7, 0, [(((2 : K)) / (c₂))]⟩ ⟨3, 1, [(((-c₁)) / ((2 : K)))]⟩ := by
  try generalize h__d1 : ((v₁ : K) - (1 : K)) = d__1 at *
  try generalize h__d2 : (((3 : K) * c₂ * (v₁ : K)) - ((3 : K) * c₂) + ((4 : K) * (s * s))) = d__2 at *
  try generalize h__d3 : (((4 : K) * s) + (5 : K)) = d__3 at *
  refine ⟨(by b1_om), (by b1_om),
    ⟨by b1_om, by b1_nz_goal (by norm_num : (2 : K) ≠ 0), by b1_om, by b1_om, by b1_eq⟩,
    ⟨by b1_om, by b1_nz_goal (div_ne_zero ((by norm_num : (2 : K) ≠ 0)) (hc2)), by b1_om, by b1_om, by b1_eq⟩⟩

set_option linter.unusedVariables false in
private theorem c3a_eq21_M2_cond {K : Type u} [Field K] [CharZero K]
    (v₁ v₂ v₃ : ℤ) {c₁ c₂ s : K}
    (hc1 : c₁ ≠ 0) (hc2 : c₂ ≠ 0) (hs : s ≠ 0)
    (hv1 : v₁ ≤ -2)
    (hv2 : v₂ = 2 * v₁ - 1)
    (hv3 : v₃ = 0)
    (hv_nz1 : ((v₁ : K) - (1 : K)) ≠ 0)
    (hs_nz1 : (((3 : K) * c₂ * (v₁ : K)) - ((3 : K) * c₂) + ((4 : K) * (s * s))) ≠ 0)
    (hs_nz2 : (((4 : K) * s) + (5 : K)) ≠ 0) :
    XTCondQ (.XR) 0 ((2 * v₁ - 1) * 1 + (v₁ - v₂)) ⟨7, 0, [1]⟩ ⟨7, 0, [c₂ * ((((1 : K)) / (c₂)))]⟩ ∧
    XTCondQ (.XL) (match (.XR : XTMode) with | .XL => 0 | .XR => (2 * v₁ - 1) * 1 + (v₁ - v₂) | .XE _ => 0) ((0) * 1 + (-1))
      (xtAddJ (.XR) ⟨7, 0, [1]⟩ ⟨7, 0, [c₂ * ((((1 : K)) / (c₂)))]⟩) ⟨7, 1, [(2 : K)]⟩ ∧
    JPDivOK ⟨7, 0, [-(c₁ * ((((1 : K)) / (c₂))))]⟩ (xtAddJ (.XL) (xtAddJ (.XR) ⟨7, 0, [1]⟩ ⟨7, 0, [c₂ * ((((1 : K)) / (c₂)))]⟩) ⟨7, 1, [(2 : K)]⟩) ⟨3, 0, [(((-c₁)) / (c₂))]⟩ ∧
    JPDivOK (jpMul ⟨7, 1, [(2 : K)]⟩ ⟨3, 0, [(((-c₁)) / (c₂))]⟩) ⟨7, 0, [(((1 : K)) / (c₂))]⟩ ⟨3, 1, [(-(2 : K) * c₁)]⟩ := by
  try generalize h__d1 : ((v₁ : K) - (1 : K)) = d__1 at *
  try generalize h__d2 : (((3 : K) * c₂ * (v₁ : K)) - ((3 : K) * c₂) + ((4 : K) * (s * s))) = d__2 at *
  try generalize h__d3 : (((4 : K) * s) + (5 : K)) = d__3 at *
  refine ⟨(by b1_om), (by b1_om),
    ⟨by b1_om, by b1_nz_goal (by norm_num : (1 : K) ≠ 0), by b1_om, by b1_om, by b1_eq⟩,
    ⟨by b1_om, by b1_nz_goal (div_ne_zero ((by norm_num : (1 : K) ≠ 0)) (hc2)), by b1_om, by b1_om, by b1_eq⟩⟩

set_option linter.unusedVariables false in
private theorem c3a_eq21_M3_cond {K : Type u} [Field K] [CharZero K]
    (v₁ v₂ v₃ : ℤ) {c₁ c₂ s : K}
    (hc1 : c₁ ≠ 0) (hc2 : c₂ ≠ 0) (hs : s ≠ 0)
    (hv1 : v₁ ≤ -2)
    (hv2 : v₂ = 2 * v₁ - 1)
    (hv3 : v₃ = 0)
    (hv_nz1 : ((v₁ : K) - (1 : K)) ≠ 0)
    (hs_nz1 : (((3 : K) * c₂ * (v₁ : K)) - ((3 : K) * c₂) + ((4 : K) * (s * s))) ≠ 0)
    (hs_nz2 : (((4 : K) * s) + (5 : K)) ≠ 0) :
    XTCondQ (.XR) 0 ((2 * v₁ - 1) * 1 + (v₁ - v₂)) ⟨7, 0, [1]⟩ ⟨7, 0, [c₂ * ((((3 : K)) / (c₂)))]⟩ ∧
    XTCondQ (.XL) (match (.XR : XTMode) with | .XL => 0 | .XR => (2 * v₁ - 1) * 1 + (v₁ - v₂) | .XE _ => 0) ((0) * 1 + (-1))
      (xtAddJ (.XR) ⟨7, 0, [1]⟩ ⟨7, 0, [c₂ * ((((3 : K)) / (c₂)))]⟩) ⟨7, 1, [(1 : K)]⟩ ∧
    JPDivOK ⟨7, 0, [-(c₁ * ((((3 : K)) / (c₂))))]⟩ (xtAddJ (.XL) (xtAddJ (.XR) ⟨7, 0, [1]⟩ ⟨7, 0, [c₂ * ((((3 : K)) / (c₂)))]⟩) ⟨7, 1, [(1 : K)]⟩) ⟨3, 0, [(((-c₁)) / (c₂))]⟩ ∧
    JPDivOK (jpMul ⟨7, 1, [(1 : K)]⟩ ⟨3, 0, [(((-c₁)) / (c₂))]⟩) ⟨7, 0, [(((3 : K)) / (c₂))]⟩ ⟨3, 1, [(((-c₁)) / ((3 : K)))]⟩ := by
  try generalize h__d1 : ((v₁ : K) - (1 : K)) = d__1 at *
  try generalize h__d2 : (((3 : K) * c₂ * (v₁ : K)) - ((3 : K) * c₂) + ((4 : K) * (s * s))) = d__2 at *
  try generalize h__d3 : (((4 : K) * s) + (5 : K)) = d__3 at *
  refine ⟨(by b1_om), (by b1_om),
    ⟨by b1_om, by b1_nz_goal (by norm_num : (3 : K) ≠ 0), by b1_om, by b1_om, by b1_eq⟩,
    ⟨by b1_om, by b1_nz_goal (div_ne_zero ((by norm_num : (3 : K) ≠ 0)) (hc2)), by b1_om, by b1_om, by b1_eq⟩⟩

set_option linter.unusedVariables false in
private theorem c3a_eq21_M4_cond {K : Type u} [Field K] [CharZero K]
    (v₁ v₂ v₃ : ℤ) {c₁ c₂ s : K}
    (hc1 : c₁ ≠ 0) (hc2 : c₂ ≠ 0) (hs : s ≠ 0)
    (hv1 : v₁ ≤ -2)
    (hv2 : v₂ = 2 * v₁ - 1)
    (hv3 : v₃ = 0)
    (hv_nz1 : ((v₁ : K) - (1 : K)) ≠ 0)
    (hs_nz1 : (((3 : K) * c₂ * (v₁ : K)) - ((3 : K) * c₂) + ((4 : K) * (s * s))) ≠ 0)
    (hs_nz2 : (((4 : K) * s) + (5 : K)) ≠ 0) :
    XTCondQ (.XR) 0 ((2 * v₁ - 1) * 1 + (v₁ - v₂)) ⟨7, 0, [1]⟩ ⟨7, 0, [c₂ * (((s) / (c₂)))]⟩ ∧
    XTCondQ (.XL) (match (.XR : XTMode) with | .XL => 0 | .XR => (2 * v₁ - 1) * 1 + (v₁ - v₂) | .XE _ => 0) ((0) * 1 + (-1))
      (xtAddJ (.XR) ⟨7, 0, [1]⟩ ⟨7, 0, [c₂ * (((s) / (c₂)))]⟩) ⟨7, 1, [(3 : K)]⟩ ∧
    JPDivOK ⟨7, 0, [-(c₁ * (((s) / (c₂))))]⟩ (xtAddJ (.XL) (xtAddJ (.XR) ⟨7, 0, [1]⟩ ⟨7, 0, [c₂ * (((s) / (c₂)))]⟩) ⟨7, 1, [(3 : K)]⟩) ⟨3, 0, [(((-c₁)) / (c₂))]⟩ ∧
    JPDivOK (jpMul ⟨7, 1, [(3 : K)]⟩ ⟨3, 0, [(((-c₁)) / (c₂))]⟩) ⟨7, 0, [((s) / (c₂))]⟩ ⟨3, 1, [(((-(3 : K) * c₁)) / (s))]⟩ := by
  try generalize h__d1 : ((v₁ : K) - (1 : K)) = d__1 at *
  try generalize h__d2 : (((3 : K) * c₂ * (v₁ : K)) - ((3 : K) * c₂) + ((4 : K) * (s * s))) = d__2 at *
  try generalize h__d3 : (((4 : K) * s) + (5 : K)) = d__3 at *
  refine ⟨(by b1_om), (by b1_om),
    ⟨by b1_om, by b1_nz_goal hs, by b1_om, by b1_om, by b1_eq⟩,
    ⟨by b1_om, by b1_nz_goal (div_ne_zero (hs) (hc2)), by b1_om, by b1_om, by b1_eq⟩⟩

set_option linter.unusedVariables false in
private theorem c3a_eq21_M5_cond {K : Type u} [Field K] [CharZero K]
    (v₁ v₂ v₃ : ℤ) {c₁ c₂ s : K}
    (hc1 : c₁ ≠ 0) (hc2 : c₂ ≠ 0) (hs : s ≠ 0)
    (hv1 : v₁ ≤ -2)
    (hv2 : v₂ = 2 * v₁ - 1)
    (hv3 : v₃ = 0)
    (hv_nz1 : ((v₁ : K) - (1 : K)) ≠ 0)
    (hs_nz1 : (((3 : K) * c₂ * (v₁ : K)) - ((3 : K) * c₂) + ((4 : K) * (s * s))) ≠ 0)
    (hs_nz2 : (((4 : K) * s) + (5 : K)) ≠ 0) :
    XTCondQ (.XR) 0 ((2 * v₁ - 1) * 1 + (v₁ - v₂)) ⟨7, 0, [1]⟩ ⟨7, 0, [c₂ * ((((2 : K)) / (c₂)))]⟩ ∧
    XTCondQ (.XL) (match (.XR : XTMode) with | .XL => 0 | .XR => (2 * v₁ - 1) * 1 + (v₁ - v₂) | .XE _ => 0) ((0) * 1 + (-1))
      (xtAddJ (.XR) ⟨7, 0, [1]⟩ ⟨7, 0, [c₂ * ((((2 : K)) / (c₂)))]⟩) ⟨7, 1, [(3 : K)]⟩ ∧
    JPDivOK ⟨7, 0, [-(c₁ * ((((2 : K)) / (c₂))))]⟩ (xtAddJ (.XL) (xtAddJ (.XR) ⟨7, 0, [1]⟩ ⟨7, 0, [c₂ * ((((2 : K)) / (c₂)))]⟩) ⟨7, 1, [(3 : K)]⟩) ⟨3, 0, [(((-c₁)) / (c₂))]⟩ ∧
    JPDivOK (jpMul ⟨7, 1, [(3 : K)]⟩ ⟨3, 0, [(((-c₁)) / (c₂))]⟩) ⟨7, 0, [(((2 : K)) / (c₂))]⟩ ⟨3, 1, [(((-(3 : K) * c₁)) / ((2 : K)))]⟩ := by
  try generalize h__d1 : ((v₁ : K) - (1 : K)) = d__1 at *
  try generalize h__d2 : (((3 : K) * c₂ * (v₁ : K)) - ((3 : K) * c₂) + ((4 : K) * (s * s))) = d__2 at *
  try generalize h__d3 : (((4 : K) * s) + (5 : K)) = d__3 at *
  refine ⟨(by b1_om), (by b1_om),
    ⟨by b1_om, by b1_nz_goal (by norm_num : (2 : K) ≠ 0), by b1_om, by b1_om, by b1_eq⟩,
    ⟨by b1_om, by b1_nz_goal (div_ne_zero ((by norm_num : (2 : K) ≠ 0)) (hc2)), by b1_om, by b1_om, by b1_eq⟩⟩

set_option linter.unusedVariables false in
set_option maxHeartbeats 1200000 in
private theorem c3a_eq21_L0_cond {K : Type u} [Field K] [CharZero K]
    (v₁ v₂ v₃ : ℤ) {c₁ c₂ s : K}
    (hc1 : c₁ ≠ 0) (hc2 : c₂ ≠ 0) (hs : s ≠ 0)
    (hv1 : v₁ ≤ -2)
    (hv2 : v₂ = 2 * v₁ - 1)
    (hv3 : v₃ = 0)
    (hv_nz1 : ((v₁ : K) - (1 : K)) ≠ 0)
    (hs_nz1 : (((3 : K) * c₂ * (v₁ : K)) - ((3 : K) * c₂) + ((4 : K) * (s * s))) ≠ 0)
    (hs_nz2 : (((4 : K) * s) + (5 : K)) ≠ 0) :
    B1StepStgCond ⟨.XE (.TL), .XR, .XE (.TL), .XL, .XL, .XE (.TR), .XL, .XL, .XE (.TL), .XR, .XE (.TL), .XR, .XR, .XR, .XR, .XL⟩ (v₁) (2 * v₁ - 1) (0) c₁ c₂
      ⟨(-1), 0, (v₁ - v₂), (v₁ - v₂)⟩ ⟨(-1), 0, (v₁ - v₂), (v₁ - v₂)⟩ ⟨(-1), 0, (v₁ - v₂), (v₁ - v₂)⟩
      ⟨⟨7, 1, [(1 : K)]⟩, ⟨3, 1, [(-c₁)]⟩, ⟨7, 0, [(((1 : K)) / (c₂))]⟩, ⟨3, 0, [(((-c₁)) / (c₂))]⟩⟩
      ⟨⟨7, 1, [(1 : K)]⟩, ⟨3, 1, [(((-c₁)) / ((2 : K)))]⟩, ⟨7, 0, [(((2 : K)) / (c₂))]⟩, ⟨3, 0, [(((-c₁)) / (c₂))]⟩⟩
      ⟨⟨7, 1, [(2 : K)]⟩, ⟨3, 1, [(-(2 : K) * c₁)]⟩, ⟨7, 0, [(((1 : K)) / (c₂))]⟩, ⟨3, 0, [(((-c₁)) / (c₂))]⟩⟩
      ⟨(-2), 0, (v₁ - v₂ - 1), (v₁ - v₂)⟩ ⟨0, (-v₁ + v₂ + 2), (2 * v₁ - 2 * v₂ - 1), (v₁ - v₂)⟩ ⟨(-1), 0, (v₁ - v₂), (v₁ - v₂)⟩
      ⟨⟨3, 1, [(((-c₁)) / (c₂))]⟩,
       ⟨3, 1, [(((-c₁)) / (c₂))]⟩,
       ⟨3, 1, [(((-(2 : K) * c₁)) / (c₂))]⟩,
       ⟨3, 2, [(1 : K)]⟩,
       ⟨3, 1, [(((2 : K)) / (c₂)), (((-(4 : K) * c₁)) / (c₂))]⟩,
       ⟨3, 1, [(((-(2 : K) * c₁)) / (c₂ * c₂))]⟩,
       ⟨3, 0, [(((-c₁)) / (c₂ * c₂)), ((((2 : K) * c₁ * c₁)) / (c₂ * c₂))]⟩,
       ⟨3, 0, [(((c₁ * c₁)) / (c₂ * c₂))]⟩,
       ⟨3, 3, [(((-(2 : K) * c₁)) / (c₂))]⟩,
       ⟨3, 1, [(((-(2 : K) * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂))]⟩,
       ⟨3, 2, [(((-c₁ * c₁ * c₁)) / (c₂ * c₂))]⟩,
       ⟨3, 3, [((((2 : K) * c₁ * c₁)) / (c₂))]⟩,
       ⟨3, 2, [(((-c₁ * c₁)) / (c₂)), (((-(2 : K) * c₁ * c₁ * c₁)) / (c₂))]⟩,
       ⟨3, 3, [(((-(2 : K) * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂))]⟩,
       ⟨3, 2, [(-c₁)]⟩,
       ⟨3, 1, [(((-(2 : K) * c₁)) / (c₂))]⟩,
       ⟨3, -1, [(((-c₂ * c₂)) / ((2 : K) * c₁)), (-c₂ * c₂)]⟩,
       ⟨3, 0, [(-c₁)]⟩,
       ⟨3, 0, [(1 : K), (-(2 : K) * c₁)]⟩,
       ⟨3, 0, [(1 : K), ((2 : K) * c₁)]⟩,
       ⟨3, 0, [(1 : K), (-(2 : K) * c₁)]⟩,
       ⟨3, 0, [c₁, (-(2 : K) * (v₁ : K) * c₁ * c₁), ((2 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ - (2 : K) * (v₁ : K) * c₁ * c₁ * c₁)]⟩,
       ⟨3, 0, [c₂, (-(4 : K) * (v₁ : K) * c₁ * c₂ + (2 : K) * c₁ * c₂), ((8 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₂ - (12 : K) * (v₁ : K) * c₁ * c₁ * c₂ + (4 : K) * c₁ * c₁ * c₂)]⟩,
       ⟨1, 0, [(1 : K)]⟩,
       ⟨2, 0, [c₁, ((2 : K) * (v₁ : K) * c₁ * c₁)]⟩,
       ⟨2, 0, [c₂, ((4 : K) * (v₁ : K) * c₁ * c₂ - (2 : K) * c₁ * c₂)]⟩,
       ⟨3, 0, [(1 : K)]⟩,
       ⟨2, 0, [c₁, (-(2 : K) * (v₁ : K) * c₁ * c₁)]⟩,
       ⟨3, 0, [c₂, (-(4 : K) * (v₁ : K) * c₁ * c₂ + (2 : K) * c₁ * c₂), ((8 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₂ - (12 : K) * (v₁ : K) * c₁ * c₁ * c₂ + (4 : K) * c₁ * c₁ * c₂)]⟩,
       ⟨1, 0, [(1 : K)]⟩,
       ⟨3, 1, [((((2 : K) * c₁)) / (c₂)), (((-(4 : K) * (v₁ : K) * c₁ * c₁ - (4 : K) * c₁ * c₁)) / (c₂)), ((((4 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ + (4 : K) * (v₁ : K) * c₁ * c₁ * c₁)) / (c₂))]⟩,
       ⟨3, 1, [(2 : K), (-(8 : K) * (v₁ : K) * c₁), ((16 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ - (8 : K) * (v₁ : K) * c₁ * c₁)]⟩,
       ⟨3, 2, [((((4 : K) * c₁)) / (c₂)), (((-(16 : K) * (v₁ : K) * c₁ * c₁)) / (c₂)), ((((32 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ - (16 : K) * (v₁ : K) * c₁ * c₁ * c₁)) / (c₂))]⟩,
       ⟨2, 1, [(((-(2 : K) * c₁ * c₁)) / (c₂ * c₂)), (((-(4 : K) * (v₁ : K) * c₁ * c₁ * c₁)) / (c₂ * c₂))]⟩,
       ⟨3, 0, [(1 : K), (((-(2 : K) * c₁)) / (c₂)), (((-(8 : K) * (v₁ : K) * c₁ * c₁ + (4 : K) * c₁ * c₁)) / (c₂))]⟩,
       ⟨1, 0, [(((c₁ * c₁)) / (c₂ * c₂))]⟩,
       ⟨3, 0, [(((-c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂)), ((((4 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂)), (((-(8 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (4 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂))]⟩,
       ⟨2, 0, [(((-c₁ * c₁)) / (c₂ * c₂)), ((((2 : K) * (v₁ : K) * c₁ * c₁ * c₁ + (2 : K) * c₁ * c₁ * c₁)) / (c₂ * c₂))]⟩,
       ⟨3, 0, [(((c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂)), (((-(4 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂)), ((((8 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (4 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂))]⟩,
       ⟨3, 1, [(((-(2 : K) * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂ * c₂)), ((((12 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (4 : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂ * c₂)), (((-(36 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (12 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨3, 1, [(((-(2 : K) * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂ * c₂)), ((((12 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (4 : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂ * c₂)), (((-(36 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (12 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨3, 2, [((((4 : K) * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂ * c₂)), (((-(32 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂ * c₂)), ((((128 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (32 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 1, [(((-(2 : K) * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂))]⟩,
       ⟨1, 1, [(((-(2 : K) * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂))]⟩,
       ⟨3, 0, [(-(1 : K))]⟩,
       ⟨3, 1, [(2 : K), (-(4 : K) * (v₁ : K) * c₁ + (4 : K) * c₁), ((4 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ - (12 : K) * (v₁ : K) * c₁ * c₁ + (8 : K) * c₁ * c₁)]⟩,
       ⟨1, 0, [(((-c₂)) / (c₁))]⟩,
       ⟨3, 0, [(-(1 : K))]⟩,
       ⟨3, -1, [(((1 : K)) / ((2 : K))), ((v₁ : K) * c₁ - c₁), ((v₁ : K) * (v₁ : K) * c₁ * c₁ - (v₁ : K) * c₁ * c₁)]⟩,
       ⟨1, 0, [(((-c₁)) / (c₂))]⟩,
       ⟨⟨3, 2, [(-(1 : K))]⟩, ⟨2, 1, [(((-c₁)) / ((2 : K))), (-(v₁ : K) * c₁ * c₁ + c₁ * c₁)]⟩, ⟨1, 1, [(((-(2 : K))) / (c₂))]⟩, ⟨3, 0, [(((-c₁)) / (c₂)), (((-(2 : K) * (v₁ : K) * c₁ * c₁ + (2 : K) * c₁ * c₁)) / (c₂)), (((-(2 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ + (2 : K) * (v₁ : K) * c₁ * c₁ * c₁)) / (c₂))]⟩⟩,
       ⟨⟨1, 0, [(-(1 : K))]⟩, ⟨1, -1, [(((-c₂)) / ((2 : K)))]⟩, ⟨1, 1, [(((-(2 : K) * c₁)) / (c₂ * c₂))]⟩, ⟨1, 0, [(((-c₁)) / (c₂))]⟩⟩,
       ⟨⟨1, 1, [(2 : K)]⟩, ⟨1, 1, [(-(2 : K) * c₁)]⟩, ⟨1, 0, [(((1 : K)) / (c₂))]⟩, ⟨1, 0, [(((-c₁)) / (c₂))]⟩⟩⟩ := by
  dsimp (config := { zeta := true, beta := true, iota := true, proj := true }) only [B1StepStgCond]
  try generalize h__d1 : ((v₁ : K) - (1 : K)) = d__1 at *
  try generalize h__d2 : (((3 : K) * c₂ * (v₁ : K)) - ((3 : K) * c₂) + ((4 : K) * (s * s))) = d__2 at *
  try generalize h__d3 : (((4 : K) * s) + (5 : K)) = d__3 at *
  refine ⟨⟨by omega, by omega, by omega, by omega, by omega, by omega,
      by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
      by omega, by omega, by omega, by omega⟩,
     ⟨by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero ((by norm_num : (2 : K) ≠ 0)) (hc2))⟩, by b1_jp,
      (by b1_om), by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero ((by norm_num : (-1 : K) ≠ 0)) hc1) (mul_ne_zero (hc2) hc2))⟩, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-1 : K) ≠ 0)) hc1) hc1) (hc2))⟩, by b1_jp,
      (by b1_om), by b1_jp⟩,
     ⟨⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-2 : K) ≠ 0)) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-2 : K) ≠ 0)) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-2 : K) ≠ 0)) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero ((by norm_num : (-2 : K) ≠ 0)) hc1) (hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero ((by norm_num : (-2 : K) ≠ 0)) hc1) (hc2)), by b1_om, by b1_om, by b1_eq⟩,
      by b1_jp,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (hc1) hc1) (mul_ne_zero (hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩⟩,
     ⟨by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev⟩,
     ⟨by b1_jp, (by b1_om), by b1_jp, by b1_jp,
      by b1_jp, ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (by norm_num : (1 : K) ≠ 0)⟩, by b1_jp,
      by b1_jp, by b1_jp, (by b1_om), by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2))⟩, by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp⟩,
     ⟨⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (2 : K) ≠ 0)) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (2 : K) ≠ 0)) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (2 : K) ≠ 0)) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (by norm_num : (-1 : K) ≠ 0), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (by norm_num : (2 : K) ≠ 0), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero ((by norm_num : (-1 : K) ≠ 0)) hc2) (hc1)), by b1_om, by b1_om, by b1_eq⟩,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp⟩⟩

set_option linter.unusedVariables false in
set_option maxHeartbeats 1200000 in
private theorem c3a_eq21_L1_cond {K : Type u} [Field K] [CharZero K]
    (v₁ v₂ v₃ : ℤ) {c₁ c₂ s : K}
    (hc1 : c₁ ≠ 0) (hc2 : c₂ ≠ 0) (hs : s ≠ 0)
    (hv1 : v₁ ≤ -2)
    (hv2 : v₂ = 2 * v₁ - 1)
    (hv3 : v₃ = 0)
    (hv_nz1 : ((v₁ : K) - (1 : K)) ≠ 0)
    (hs_nz1 : (((3 : K) * c₂ * (v₁ : K)) - ((3 : K) * c₂) + ((4 : K) * (s * s))) ≠ 0)
    (hs_nz2 : (((4 : K) * s) + (5 : K)) ≠ 0) :
    B1StepStgCond ⟨.XE (.TL), .XR, .XE (.TL), .XL, .XL, .XE (.TR), .XL, .XL, .XR, .XR, .XE (.TE 2), .XR, .XR, .XR, .XR, .XL⟩ (v₁) (2 * v₁ - 1) (0) c₁ c₂
      ⟨(-2), 0, (v₁ - v₂ - 1), (v₁ - v₂)⟩ ⟨(-1), 0, (v₁ - v₂), (v₁ - v₂)⟩ ⟨(-1), 0, (v₁ - v₂), (v₁ - v₂)⟩
      ⟨⟨3, 2, [(-(1 : K))]⟩, ⟨2, 1, [(((-c₁)) / ((2 : K))), (-(v₁ : K) * c₁ * c₁ + c₁ * c₁)]⟩, ⟨1, 1, [(((-(2 : K))) / (c₂))]⟩, ⟨3, 0, [(((-c₁)) / (c₂)), (((-(2 : K) * (v₁ : K) * c₁ * c₁ + (2 : K) * c₁ * c₁)) / (c₂)), (((-(2 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ + (2 : K) * (v₁ : K) * c₁ * c₁ * c₁)) / (c₂))]⟩⟩
      ⟨⟨7, 1, [(1 : K)]⟩, ⟨3, 1, [(((-c₁)) / ((3 : K)))]⟩, ⟨7, 0, [(((3 : K)) / (c₂))]⟩, ⟨3, 0, [(((-c₁)) / (c₂))]⟩⟩
      ⟨⟨7, 1, [(3 : K)]⟩, ⟨3, 1, [(((-(3 : K) * c₁)) / (s))]⟩, ⟨7, 0, [((s) / (c₂))]⟩, ⟨3, 0, [(((-c₁)) / (c₂))]⟩⟩
      ⟨(-2 * v₁ + v₂ - 1), 0, (-v₁), (v₁ - v₂)⟩ ⟨(2 * v₁ - v₂ - 2), (v₁ + 1), (2 * v₁ - 2 * v₂ - 2), (v₁ - v₂)⟩ ⟨(-1), 0, (v₁ - v₂), (v₁ - v₂)⟩
      ⟨⟨3, 2, [((c₁) / (c₂)), ((((2 : K) * (v₁ : K) * c₁ * c₁ - (2 : K) * c₁ * c₁)) / (c₂)), ((((2 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ - (2 : K) * (v₁ : K) * c₁ * c₁ * c₁)) / (c₂))]⟩,
       ⟨3, 1, [(((-c₁)) / (c₂))]⟩,
       ⟨3, 1, [(((-(3 : K) * c₁)) / (c₂))]⟩,
       ⟨1, 3, [(-(1 : K))]⟩,
       ⟨1, 2, [(((-(6 : K))) / (c₂))]⟩,
       ⟨3, 2, [((((3 : K) * c₁)) / (c₂ * c₂))]⟩,
       ⟨3, 0, [(((-c₁ * s)) / (c₂ * c₂)), (((-(4 : K) * (v₁ : K) * c₁ * c₁ * s + (4 : K) * c₁ * c₁ * s + (3 : K) * c₁ * c₁)) / ((2 : K) * c₂ * c₂)), (((-(2 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * s + (2 : K) * (v₁ : K) * c₁ * c₁ * c₁ * s + (3 : K) * (v₁ : K) * c₁ * c₁ * c₁ - (3 : K) * c₁ * c₁ * c₁)) / (c₂ * c₂))]⟩,
       ⟨3, 0, [(((c₁ * c₁)) / (c₂ * c₂))]⟩,
       ⟨3, 4, [((((3 : K) * c₁)) / (c₂)), ((((6 : K) * (v₁ : K) * c₁ * c₁ - (6 : K) * c₁ * c₁)) / (c₂)), ((((6 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ - (6 : K) * (v₁ : K) * c₁ * c₁ * c₁)) / (c₂))]⟩,
       ⟨1, 1, [(((-(3 : K) * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂))]⟩,
       ⟨1, 2, [(((-c₁ * c₁ * c₁)) / ((2 : K) * c₂ * c₂))]⟩,
       ⟨3, 4, [(((-(3 : K) * c₁ * c₁)) / (c₂ * s))]⟩,
       ⟨3, 2, [(((-c₁ * c₁)) / (c₂)), (((-(4 : K) * (v₁ : K) * c₁ * c₁ * c₁ * s + (4 : K) * c₁ * c₁ * c₁ * s - (3 : K) * c₁ * c₁ * c₁)) / ((2 : K) * c₂ * s)), (((-(2 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * s + (2 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * s - (3 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ + (3 : K) * c₁ * c₁ * c₁ * c₁)) / (c₂ * s))]⟩,
       ⟨3, 4, [((((3 : K) * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂)), ((((6 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ - (6 : K) * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂)), ((((6 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (6 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂))]⟩,
       ⟨1, 2, [(((-c₁)) / ((2 : K)))]⟩,
       ⟨1, 1, [(((-(3 : K) * c₁)) / (c₂))]⟩,
       ⟨3, -2, [(((c₂ * c₂)) / ((3 : K) * c₁)), (((c₂ * c₂)) / ((2 : K) * s))]⟩,
       ⟨3, 0, [(((-c₁)) / (s)), ((((2 : K) * (v₁ : K) * c₁ * c₁ - (2 : K) * c₁ * c₁)) / (s)), (((-(2 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ + (6 : K) * (v₁ : K) * c₁ * c₁ * c₁ - (4 : K) * c₁ * c₁ * c₁)) / (s))]⟩,
       ⟨1, 0, [(1 : K)]⟩,
       ⟨3, 0, [(1 : K), ((((3 : K) * c₁)) / ((2 : K) * s))]⟩,
       ⟨3, 0, [(1 : K), (((-(3 : K) * c₁)) / ((2 : K) * s))]⟩,
       ⟨1, 0, [c₁]⟩,
       ⟨1, 0, [c₂]⟩,
       ⟨1, 0, [(1 : K)]⟩,
       ⟨3, 0, [c₁, ((((3 : K) * (v₁ : K) * c₁ * c₁)) / ((2 : K) * s)), ((((9 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ - (9 : K) * (v₁ : K) * c₁ * c₁ * c₁)) / ((8 : K) * s * s))]⟩,
       ⟨3, 0, [c₂, ((((6 : K) * (v₁ : K) * c₁ * c₂ - (3 : K) * c₁ * c₂)) / ((2 : K) * s)), ((((18 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₂ - (27 : K) * (v₁ : K) * c₁ * c₁ * c₂ + (9 : K) * c₁ * c₁ * c₂)) / ((4 : K) * s * s))]⟩,
       ⟨1, 0, [(1 : K)]⟩,
       ⟨3, 0, [c₁, (((-(3 : K) * (v₁ : K) * c₁ * c₁)) / ((2 : K) * s)), ((((9 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ - (9 : K) * (v₁ : K) * c₁ * c₁ * c₁)) / ((8 : K) * s * s))]⟩,
       ⟨3, 0, [c₂, (((-(6 : K) * (v₁ : K) * c₁ * c₂ + (3 : K) * c₁ * c₂)) / ((2 : K) * s)), ((((18 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₂ - (27 : K) * (v₁ : K) * c₁ * c₁ * c₂ + (9 : K) * c₁ * c₁ * c₂)) / ((4 : K) * s * s))]⟩,
       ⟨1, 0, [(1 : K)]⟩,
       ⟨1, 2, [(((-(6 : K) * c₁)) / (c₂))]⟩,
       ⟨1, 2, [(-(6 : K))]⟩,
       ⟨1, 3, [(((-(18 : K) * c₁)) / (c₂))]⟩,
       ⟨3, 2, [((((3 : K) * c₁ * c₁)) / (c₂ * c₂)), ((((9 : K) * (v₁ : K) * c₁ * c₁ * c₁)) / ((2 : K) * s * c₂ * c₂)), ((((27 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ - (27 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁)) / ((8 : K) * c₂ * c₂ * s * s))]⟩,
       ⟨3, 2, [((((3 : K) * c₁)) / (c₂)), ((((18 : K) * (v₁ : K) * c₁ * c₁ - (9 : K) * c₁ * c₁)) / ((2 : K) * c₂ * s)), ((((54 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ - (81 : K) * (v₁ : K) * c₁ * c₁ * c₁ + (27 : K) * c₁ * c₁ * c₁)) / ((4 : K) * c₂ * s * s))]⟩,
       ⟨1, 0, [(((c₁ * c₁)) / (c₂ * c₂))]⟩,
       ⟨3, 0, [(((-c₁ * c₁ * c₁ * s)) / (c₂ * c₂ * c₂)), (((-(2 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * s + (3 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ + (2 : K) * c₁ * c₁ * c₁ * c₁ * s)) / (c₂ * c₂ * c₂)), (((-(8 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s + (24 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s - (18 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (8 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (24 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s + (9 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / ((4 : K) * s * c₂ * c₂ * c₂))]⟩,
       ⟨3, 0, [(((-c₁ * c₁ * s)) / (c₂ * c₂)), (((-(4 : K) * (v₁ : K) * c₁ * c₁ * c₁ * s + (3 : K) * (v₁ : K) * c₁ * c₁ * c₁ + (4 : K) * c₁ * c₁ * c₁ * s + (3 : K) * c₁ * c₁ * c₁)) / ((2 : K) * c₂ * c₂)), (((-(16 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * s * s + (24 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * s - (9 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ + (16 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * s * s - (9 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ - (24 : K) * c₁ * c₁ * c₁ * c₁ * s)) / ((8 : K) * s * c₂ * c₂))]⟩,
       ⟨1, 4, [(((-(27 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (27 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / ((4 : K) * s * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 2, [((((6 : K) * c₁ * c₁ * c₁ * c₁ * s)) / (c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 6, [(((-(81 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (81 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / ((2 : K) * s * c₂ * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 3, [(((-(18 : K) * c₁ * c₁ * c₁ * c₁ * s)) / (c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 2, [((((6 : K) * c₁ * c₁ * c₁ * s)) / (c₂ * c₂ * c₂))]⟩,
       ⟨1, 2, [((((6 : K) * c₁ * c₁ * c₁ * s)) / (c₂ * c₂ * c₂))]⟩,
       ⟨1, 4, [((((27 : K) * (v₁ : K) * c₁ * c₁ * c₁ - (27 : K) * c₁ * c₁ * c₁)) / ((4 : K) * c₂ * s * s))]⟩,
       ⟨1, 1, [(3 : K)]⟩,
       ⟨1, 0, [(((-c₂)) / (c₁))]⟩,
       ⟨1, -4, [((((4 : K) * c₂ * s * s)) / ((27 : K) * ((v₁ : K) - (1 : K)) * c₁ * c₁ * c₁))]⟩,
       ⟨1, -1, [(((1 : K)) / ((3 : K)))]⟩,
       ⟨1, 0, [(((-c₁)) / (c₂))]⟩,
       ⟨⟨1, -1, [(((-(4 : K) * c₂ * s * s)) / ((27 : K) * ((v₁ : K) - (1 : K)) * c₁ * c₁ * c₁))]⟩, ⟨1, 1, [(((-c₁)) / ((6 : K)))]⟩, ⟨1, -2, [(((-(8 : K) * s * s)) / ((9 : K) * ((v₁ : K) - (1 : K)) * c₁ * c₁ * c₁))]⟩, ⟨1, 0, [(((-c₁)) / (c₂))]⟩⟩,
       ⟨⟨1, 4, [((((27 : K) * (v₁ : K) * c₁ * c₁ * c₁ - (27 : K) * c₁ * c₁ * c₁)) / ((4 : K) * c₂ * s * s))]⟩, ⟨1, 2, [(((-(9 : K) * (v₁ : K) * c₁ * c₁ * c₁ + (9 : K) * c₁ * c₁ * c₁)) / ((4 : K) * s * s))]⟩, ⟨1, 2, [((((3 : K) * c₁)) / (c₂ * c₂))]⟩, ⟨1, 0, [(((-c₁)) / (c₂))]⟩⟩,
       ⟨⟨1, 1, [(3 : K)]⟩, ⟨1, 1, [(((-(3 : K) * c₁)) / (s))]⟩, ⟨1, 0, [((s) / (c₂))]⟩, ⟨1, 0, [(((-c₁)) / (c₂))]⟩⟩⟩ := by
  dsimp (config := { zeta := true, beta := true, iota := true, proj := true }) only [B1StepStgCond]
  try generalize h__d1 : ((v₁ : K) - (1 : K)) = d__1 at *
  try generalize h__d2 : (((3 : K) * c₂ * (v₁ : K)) - ((3 : K) * c₂) + ((4 : K) * (s * s))) = d__2 at *
  try generalize h__d3 : (((4 : K) * s) + (5 : K)) = d__3 at *
  refine ⟨⟨by omega, by omega, by omega, by omega, by omega, by omega,
      by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
      by omega, by omega, by omega, by omega⟩,
     ⟨by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero ((by norm_num : (-6 : K) ≠ 0)) (hc2))⟩, by b1_jp,
      (by b1_om), by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-1 : K) ≠ 0)) hc1) hs) (mul_ne_zero (hc2) hc2))⟩, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-1 : K) ≠ 0)) hc1) hc1) (hc2))⟩, by b1_jp,
      (by b1_om), by b1_jp⟩,
     ⟨⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (3 : K) ≠ 0)) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (3 : K) ≠ 0)) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (3 : K) ≠ 0)) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero ((by norm_num : (3 : K) ≠ 0)) hc1) (hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero ((by norm_num : (3 : K) ≠ 0)) hc1) (hc2)), by b1_om, by b1_om, by b1_eq⟩,
      by b1_jp,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (hc1) hc1) (mul_ne_zero (hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩⟩,
     ⟨by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev⟩,
     ⟨by b1_jp, (by b1_om), by b1_jp, by b1_jp,
      by b1_jp, (by b1_om), by b1_jp,
      by b1_jp, by b1_jp, (by b1_om), by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_zto, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-27 : K) ≠ 0)) hv_nz1) hc1) hc1) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (4 : K) ≠ 0)) hs) hc2) hc2) hc2) hc2))⟩, by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp⟩,
     ⟨⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-6 : K) ≠ 0)) hs) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-6 : K) ≠ 0)) hs) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-6 : K) ≠ 0)) hs) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (27 : K) ≠ 0)) hv_nz1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (4 : K) ≠ 0)) hc2) hs) hs)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (by norm_num : (3 : K) ≠ 0), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero ((by norm_num : (-1 : K) ≠ 0)) hc2) (hc1)), by b1_om, by b1_om, by b1_eq⟩,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp⟩⟩

set_option linter.unusedVariables false in
set_option maxHeartbeats 1200000 in
private theorem c3a_eq21_L2_cond {K : Type u} [Field K] [CharZero K]
    (v₁ v₂ v₃ : ℤ) {c₁ c₂ s : K}
    (hc1 : c₁ ≠ 0) (hc2 : c₂ ≠ 0) (hs : s ≠ 0)
    (hv1 : v₁ ≤ -2)
    (hv2 : v₂ = 2 * v₁ - 1)
    (hv3 : v₃ = 0)
    (hv_nz1 : ((v₁ : K) - (1 : K)) ≠ 0)
    (hs_nz1 : (((3 : K) * c₂ * (v₁ : K)) - ((3 : K) * c₂) + ((4 : K) * (s * s))) ≠ 0)
    (hs_nz2 : (((4 : K) * s) + (5 : K)) ≠ 0) :
    B1StepStgCond ⟨.XE (.TL), .XR, .XE (.TL), .XL, .XL, .XE (.TR), .XL, .XE (.TL), .XL, .XR, .XL, .XR, .XR, .XR, .XR, .XL⟩ (v₁) (2 * v₁ - 1) (0) c₁ c₂
      ⟨0, (-v₁ + v₂ + 2), (2 * v₁ - 2 * v₂ - 1), (v₁ - v₂)⟩ ⟨(2 * v₁ - v₂ - 2), (v₁ + 1), (2 * v₁ - 2 * v₂ - 2), (v₁ - v₂)⟩ ⟨(-1), 0, (v₁ - v₂), (v₁ - v₂)⟩
      ⟨⟨1, 0, [(-(1 : K))]⟩, ⟨1, -1, [(((-c₂)) / ((2 : K)))]⟩, ⟨1, 1, [(((-(2 : K) * c₁)) / (c₂ * c₂))]⟩, ⟨1, 0, [(((-c₁)) / (c₂))]⟩⟩
      ⟨⟨1, 4, [((((27 : K) * (v₁ : K) * c₁ * c₁ * c₁ - (27 : K) * c₁ * c₁ * c₁)) / ((4 : K) * c₂ * s * s))]⟩, ⟨1, 2, [(((-(9 : K) * (v₁ : K) * c₁ * c₁ * c₁ + (9 : K) * c₁ * c₁ * c₁)) / ((4 : K) * s * s))]⟩, ⟨1, 2, [((((3 : K) * c₁)) / (c₂ * c₂))]⟩, ⟨1, 0, [(((-c₁)) / (c₂))]⟩⟩
      ⟨⟨7, 1, [(3 : K)]⟩, ⟨3, 1, [(((-(3 : K) * c₁)) / ((2 : K)))]⟩, ⟨7, 0, [(((2 : K)) / (c₂))]⟩, ⟨3, 0, [(((-c₁)) / (c₂))]⟩⟩
      ⟨(2 * v₁ - v₂ - 2), (v₁ + 1), (2 * v₁ - 2 * v₂ - 2), (v₁ - v₂)⟩ ⟨0, (-2 * v₁ + 2 * v₂ + 3), (3 * v₁ - 3 * v₂ - 2), (v₁ - v₂)⟩ ⟨(-1), 0, (v₁ - v₂), (v₁ - v₂)⟩
      ⟨⟨1, 0, [((c₁) / (c₂))]⟩,
       ⟨1, 4, [(((-(27 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ + (27 : K) * c₁ * c₁ * c₁ * c₁)) / ((4 : K) * c₂ * c₂ * s * s))]⟩,
       ⟨1, 1, [(((-(3 : K) * c₁)) / (c₂))]⟩,
       ⟨1, 4, [(((-(27 : K) * (v₁ : K) * c₁ * c₁ * c₁ + (27 : K) * c₁ * c₁ * c₁)) / ((4 : K) * c₂ * s * s))]⟩,
       ⟨1, 2, [(((-(6 : K) * c₁)) / (c₂ * c₂))]⟩,
       ⟨1, 2, [((((3 : K) * c₁ * c₁)) / (c₂ * c₂ * c₂))]⟩,
       ⟨1, 0, [(((-(2 : K) * c₁)) / (c₂ * c₂))]⟩,
       ⟨1, 0, [(((c₁ * c₁)) / (c₂ * c₂))]⟩,
       ⟨1, 5, [((((81 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ - (81 : K) * c₁ * c₁ * c₁ * c₁)) / ((4 : K) * c₂ * c₂ * s * s))]⟩,
       ⟨1, 1, [(((-(3 : K) * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂))]⟩,
       ⟨1, 3, [(((-(27 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (27 : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / ((8 : K) * c₂ * c₂ * s * s))]⟩,
       ⟨1, 5, [(((-(81 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (81 : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / ((8 : K) * c₂ * c₂ * s * s))]⟩,
       ⟨1, 3, [(((-(27 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ + (27 : K) * c₁ * c₁ * c₁ * c₁)) / ((4 : K) * c₂ * s * s))]⟩,
       ⟨1, 5, [((((81 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (81 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / ((4 : K) * s * s * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 3, [(((-(27 : K) * (v₁ : K) * c₁ * c₁ * c₁ + (27 : K) * c₁ * c₁ * c₁)) / ((8 : K) * s * s))]⟩,
       ⟨1, 1, [(((-(3 : K) * c₁)) / (c₂))]⟩,
       ⟨1, -2, [(((c₂ * c₂ * c₂)) / ((3 : K) * c₁ * c₁))]⟩,
       ⟨1, 0, [(((-c₁)) / ((2 : K)))]⟩,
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
       ⟨1, 2, [(((-(6 : K) * c₁ * c₁)) / (c₂ * c₂))]⟩,
       ⟨1, 2, [(((-(6 : K) * c₁)) / (c₂))]⟩,
       ⟨1, 3, [(((-(18 : K) * c₁ * c₁)) / (c₂ * c₂))]⟩,
       ⟨1, 2, [((((3 : K) * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂))]⟩,
       ⟨1, 0, [(1 : K)]⟩,
       ⟨1, 0, [(((c₁ * c₁)) / (c₂ * c₂))]⟩,
       ⟨1, 0, [(((-(2 : K) * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂))]⟩,
       ⟨1, 0, [(((-(2 : K) * c₁ * c₁)) / (c₂ * c₂))]⟩,
       ⟨1, 0, [((((2 : K) * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂))]⟩,
       ⟨1, 2, [((((12 : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 2, [((((12 : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 3, [(((-(36 : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 2, [((((12 : K) * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 2, [((((12 : K) * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 0, [(-(1 : K))]⟩,
       ⟨1, 1, [(3 : K)]⟩,
       ⟨1, 0, [(((-c₂)) / (c₁))]⟩,
       ⟨1, 0, [(-(1 : K))]⟩,
       ⟨1, -1, [(((1 : K)) / ((3 : K)))]⟩,
       ⟨1, 0, [(((-c₁)) / (c₂))]⟩,
       ⟨⟨1, 4, [((((27 : K) * (v₁ : K) * c₁ * c₁ * c₁ - (27 : K) * c₁ * c₁ * c₁)) / ((4 : K) * c₂ * s * s))]⟩, ⟨1, 2, [(((-(9 : K) * (v₁ : K) * c₁ * c₁ * c₁ + (9 : K) * c₁ * c₁ * c₁)) / ((8 : K) * s * s))]⟩, ⟨1, 2, [((((6 : K) * c₁)) / (c₂ * c₂))]⟩, ⟨1, 0, [(((-c₁)) / (c₂))]⟩⟩,
       ⟨⟨1, 0, [(-(1 : K))]⟩, ⟨1, -2, [(((c₂ * c₂)) / ((3 : K) * c₁))]⟩, ⟨1, 2, [((((3 : K) * c₁ * c₁)) / (c₂ * c₂ * c₂))]⟩, ⟨1, 0, [(((-c₁)) / (c₂))]⟩⟩,
       ⟨⟨1, 1, [(3 : K)]⟩, ⟨1, 1, [(((-(3 : K) * c₁)) / ((2 : K)))]⟩, ⟨1, 0, [(((2 : K)) / (c₂))]⟩, ⟨1, 0, [(((-c₁)) / (c₂))]⟩⟩⟩ := by
  dsimp (config := { zeta := true, beta := true, iota := true, proj := true }) only [B1StepStgCond]
  try generalize h__d1 : ((v₁ : K) - (1 : K)) = d__1 at *
  try generalize h__d2 : (((3 : K) * c₂ * (v₁ : K)) - ((3 : K) * c₂) + ((4 : K) * (s * s))) = d__2 at *
  try generalize h__d3 : (((4 : K) * s) + (5 : K)) = d__3 at *
  refine ⟨⟨by omega, by omega, by omega, by omega, by omega, by omega,
      by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
      by omega, by omega, by omega, by omega⟩,
     ⟨by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero ((by norm_num : (-6 : K) ≠ 0)) hc1) (mul_ne_zero (hc2) hc2))⟩, by b1_jp,
      (by b1_om), by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero ((by norm_num : (-2 : K) ≠ 0)) hc1) (mul_ne_zero (hc2) hc2))⟩, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-27 : K) ≠ 0)) hv_nz1) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (4 : K) ≠ 0)) hc2) hs) hs))⟩, by b1_jp,
      (by b1_om), by b1_jp⟩,
     ⟨⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (81 : K) ≠ 0)) hv_nz1) hc1) hc1) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (4 : K) ≠ 0)) hs) hs) hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (81 : K) ≠ 0)) hv_nz1) hc1) hc1) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (4 : K) ≠ 0)) hs) hs) hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (81 : K) ≠ 0)) hv_nz1) hc1) hc1) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (4 : K) ≠ 0)) hs) hs) hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (81 : K) ≠ 0)) hv_nz1) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (4 : K) ≠ 0)) hc2) hc2) hs) hs)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (81 : K) ≠ 0)) hv_nz1) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (4 : K) ≠ 0)) hc2) hc2) hs) hs)), by b1_om, by b1_om, by b1_eq⟩,
      by b1_jp,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (hc1) hc1) (mul_ne_zero (hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩⟩,
     ⟨by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev⟩,
     ⟨by b1_jp, ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero ((by norm_num : (-6 : K) ≠ 0)) hc1) (hc2))⟩, by b1_jp, by b1_jp,
      by b1_jp, (by b1_om), by b1_jp,
      by b1_jp, by b1_jp, (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp⟩,
     ⟨⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-12 : K) ≠ 0)) hc1) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-12 : K) ≠ 0)) hc1) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-12 : K) ≠ 0)) hc1) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (by norm_num : (-1 : K) ≠ 0), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (by norm_num : (3 : K) ≠ 0), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero ((by norm_num : (-1 : K) ≠ 0)) hc2) (hc1)), by b1_om, by b1_om, by b1_eq⟩,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp⟩⟩

set_option linter.unusedVariables false in
set_option maxHeartbeats 1200000 in
private theorem c3a_eq21_L3_cond {K : Type u} [Field K] [CharZero K]
    (v₁ v₂ v₃ : ℤ) {c₁ c₂ s : K}
    (hc1 : c₁ ≠ 0) (hc2 : c₂ ≠ 0) (hs : s ≠ 0)
    (hv1 : v₁ ≤ -2)
    (hv2 : v₂ = 2 * v₁ - 1)
    (hv3 : v₃ = 0)
    (hv_nz1 : ((v₁ : K) - (1 : K)) ≠ 0)
    (hs_nz1 : (((3 : K) * c₂ * (v₁ : K)) - ((3 : K) * c₂) + ((4 : K) * (s * s))) ≠ 0)
    (hs_nz2 : (((4 : K) * s) + (5 : K)) ≠ 0) :
    B1StepStgCond ⟨.XE (.TL), .XR, .XE (.TL), .XL, .XL, .XE (.TR), .XL, .XL, .XE (.TL), .XR, .XE (.TL), .XR, .XR, .XR, .XR, .XL⟩ (v₁) (2 * v₁ - 1) (0) c₁ c₂
      ⟨(-1), 0, (v₁ - v₂), (v₁ - v₂)⟩ ⟨(-1), 0, (v₁ - v₂), (v₁ - v₂)⟩ ⟨(-1), 0, (v₁ - v₂), (v₁ - v₂)⟩
      ⟨⟨1, 1, [(2 : K)]⟩, ⟨1, 1, [(-(2 : K) * c₁)]⟩, ⟨1, 0, [(((1 : K)) / (c₂))]⟩, ⟨1, 0, [(((-c₁)) / (c₂))]⟩⟩
      ⟨⟨1, 1, [(3 : K)]⟩, ⟨1, 1, [(((-(3 : K) * c₁)) / (s))]⟩, ⟨1, 0, [((s) / (c₂))]⟩, ⟨1, 0, [(((-c₁)) / (c₂))]⟩⟩
      ⟨⟨1, 1, [(3 : K)]⟩, ⟨1, 1, [(((-(3 : K) * c₁)) / ((2 : K)))]⟩, ⟨1, 0, [(((2 : K)) / (c₂))]⟩, ⟨1, 0, [(((-c₁)) / (c₂))]⟩⟩
      ⟨(-2), 0, (v₁ - v₂ - 1), (v₁ - v₂)⟩ ⟨0, (-v₁ + v₂ + 2), (2 * v₁ - 2 * v₂ - 1), (v₁ - v₂)⟩ ⟨(-1), 0, (v₁ - v₂), (v₁ - v₂)⟩
      ⟨⟨1, 1, [(((-(2 : K) * c₁)) / (c₂))]⟩,
       ⟨1, 1, [(((-(3 : K) * c₁)) / (c₂))]⟩,
       ⟨1, 1, [(((-(3 : K) * c₁)) / (c₂))]⟩,
       ⟨1, 2, [(6 : K)]⟩,
       ⟨1, 1, [(((3 : K)) / (c₂))]⟩,
       ⟨1, 1, [(((-(2 : K) * c₁ * s)) / (c₂ * c₂))]⟩,
       ⟨1, 0, [(((-(2 : K) * c₁)) / (c₂ * c₂))]⟩,
       ⟨1, 0, [(((c₁ * c₁)) / (c₂ * c₂))]⟩,
       ⟨1, 3, [(((-(18 : K) * c₁)) / (c₂))]⟩,
       ⟨1, 1, [(((-(3 : K) * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂))]⟩,
       ⟨1, 2, [(((-(6 : K) * c₁ * c₁ * c₁)) / (c₂ * c₂))]⟩,
       ⟨1, 3, [((((9 : K) * c₁ * c₁)) / (c₂))]⟩,
       ⟨1, 2, [(((-(9 : K) * c₁ * c₁)) / (c₂ * s))]⟩,
       ⟨1, 3, [(((-(18 : K) * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂))]⟩,
       ⟨1, 2, [(-(6 : K) * c₁)]⟩,
       ⟨1, 1, [(((-(3 : K) * c₁)) / (c₂))]⟩,
       ⟨1, -1, [(((-c₂ * c₂)) / ((2 : K) * c₁ * s))]⟩,
       ⟨1, 0, [(((-c₁)) / ((2 : K)))]⟩,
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
       ⟨1, 1, [((((3 : K) * c₁)) / (c₂))]⟩,
       ⟨1, 1, [(3 : K)]⟩,
       ⟨1, 2, [((((9 : K) * c₁)) / (c₂))]⟩,
       ⟨1, 1, [(((-(2 : K) * c₁ * c₁ * s)) / (c₂ * c₂))]⟩,
       ⟨1, 0, [(1 : K)]⟩,
       ⟨1, 0, [(((c₁ * c₁)) / (c₂ * c₂))]⟩,
       ⟨1, 0, [(((-(2 : K) * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂))]⟩,
       ⟨1, 0, [(((-(2 : K) * c₁ * c₁)) / (c₂ * c₂))]⟩,
       ⟨1, 0, [((((2 : K) * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂))]⟩,
       ⟨1, 1, [(((-(6 : K) * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 1, [(((-(6 : K) * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 2, [((((18 : K) * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 1, [(((-(6 : K) * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂))]⟩,
       ⟨1, 1, [(((-(6 : K) * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂))]⟩,
       ⟨1, 0, [(-(1 : K))]⟩,
       ⟨1, 1, [(3 : K)]⟩,
       ⟨1, 0, [(((-c₂)) / (c₁))]⟩,
       ⟨1, 0, [(-(1 : K))]⟩,
       ⟨1, -1, [(((1 : K)) / ((3 : K)))]⟩,
       ⟨1, 0, [(((-c₁)) / (c₂))]⟩,
       ⟨⟨1, 2, [(-(6 : K))]⟩, ⟨1, 1, [(-(2 : K) * c₁)]⟩, ⟨1, 1, [(((-(3 : K))) / (c₂))]⟩, ⟨1, 0, [(((-c₁)) / (c₂))]⟩⟩,
       ⟨⟨1, 0, [(-(1 : K))]⟩, ⟨1, -1, [(((-c₂)) / ((2 : K) * s))]⟩, ⟨1, 1, [(((-(2 : K) * c₁ * s)) / (c₂ * c₂))]⟩, ⟨1, 0, [(((-c₁)) / (c₂))]⟩⟩,
       ⟨⟨1, 1, [(3 : K)]⟩, ⟨1, 1, [(((-(3 : K) * c₁)) / ((2 : K)))]⟩, ⟨1, 0, [(((2 : K)) / (c₂))]⟩, ⟨1, 0, [(((-c₁)) / (c₂))]⟩⟩⟩ := by
  dsimp (config := { zeta := true, beta := true, iota := true, proj := true }) only [B1StepStgCond]
  try generalize h__d1 : ((v₁ : K) - (1 : K)) = d__1 at *
  try generalize h__d2 : (((3 : K) * c₂ * (v₁ : K)) - ((3 : K) * c₂) + ((4 : K) * (s * s))) = d__2 at *
  try generalize h__d3 : (((4 : K) * s) + (5 : K)) = d__3 at *
  refine ⟨⟨by omega, by omega, by omega, by omega, by omega, by omega,
      by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
      by omega, by omega, by omega, by omega⟩,
     ⟨by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero ((by norm_num : (3 : K) ≠ 0)) (hc2))⟩, by b1_jp,
      (by b1_om), by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero ((by norm_num : (-2 : K) ≠ 0)) hc1) (mul_ne_zero (hc2) hc2))⟩, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-9 : K) ≠ 0)) hc1) hc1) (mul_ne_zero (hc2) hs))⟩, by b1_jp,
      (by b1_om), by b1_jp⟩,
     ⟨⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-18 : K) ≠ 0)) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-18 : K) ≠ 0)) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-18 : K) ≠ 0)) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero ((by norm_num : (-18 : K) ≠ 0)) hc1) (hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero ((by norm_num : (-18 : K) ≠ 0)) hc1) (hc2)), by b1_om, by b1_om, by b1_eq⟩,
      by b1_jp,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (hc1) hc1) (mul_ne_zero (hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩⟩,
     ⟨by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev⟩,
     ⟨by b1_jp, (by b1_om), by b1_jp, by b1_jp,
      by b1_jp, ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (by norm_num : (1 : K) ≠ 0)⟩, by b1_jp,
      by b1_jp, by b1_jp, (by b1_om), by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (2 : K) ≠ 0)) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2))⟩, by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp⟩,
     ⟨⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (6 : K) ≠ 0)) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (6 : K) ≠ 0)) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (6 : K) ≠ 0)) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (by norm_num : (-1 : K) ≠ 0), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (by norm_num : (3 : K) ≠ 0), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero ((by norm_num : (-1 : K) ≠ 0)) hc2) (hc1)), by b1_om, by b1_om, by b1_eq⟩,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp⟩⟩

set_option linter.unusedVariables false in
set_option maxHeartbeats 1200000 in
private theorem c3a_eq21_R0_cond {K : Type u} [Field K] [CharZero K]
    (v₁ v₂ v₃ : ℤ) {c₁ c₂ s : K}
    (hc1 : c₁ ≠ 0) (hc2 : c₂ ≠ 0) (hs : s ≠ 0)
    (hv1 : v₁ ≤ -2)
    (hv2 : v₂ = 2 * v₁ - 1)
    (hv3 : v₃ = 0)
    (hv_nz1 : ((v₁ : K) - (1 : K)) ≠ 0)
    (hs_nz1 : (((3 : K) * c₂ * (v₁ : K)) - ((3 : K) * c₂) + ((4 : K) * (s * s))) ≠ 0)
    (hs_nz2 : (((4 : K) * s) + (5 : K)) ≠ 0) :
    B1StepStgCond ⟨.XE (.TL), .XR, .XE (.TL), .XL, .XL, .XE (.TR), .XL, .XL, .XE (.TL), .XR, .XE (.TL), .XR, .XR, .XR, .XR, .XL⟩ (v₁) (2 * v₁ - 1) (0) c₁ c₂
      ⟨(-1), 0, (v₁ - v₂), (v₁ - v₂)⟩ ⟨(-1), 0, (v₁ - v₂), (v₁ - v₂)⟩ ⟨(-1), 0, (v₁ - v₂), (v₁ - v₂)⟩
      ⟨⟨7, 1, [(2 : K)]⟩, ⟨3, 1, [(-(2 : K) * c₁)]⟩, ⟨7, 0, [(((1 : K)) / (c₂))]⟩, ⟨3, 0, [(((-c₁)) / (c₂))]⟩⟩
      ⟨⟨7, 1, [(3 : K)]⟩, ⟨3, 1, [(((-(3 : K) * c₁)) / (s))]⟩, ⟨7, 0, [((s) / (c₂))]⟩, ⟨3, 0, [(((-c₁)) / (c₂))]⟩⟩
      ⟨⟨7, 1, [(3 : K)]⟩, ⟨3, 1, [(((-(3 : K) * c₁)) / ((2 : K)))]⟩, ⟨7, 0, [(((2 : K)) / (c₂))]⟩, ⟨3, 0, [(((-c₁)) / (c₂))]⟩⟩
      ⟨(-2), 0, (v₁ - v₂ - 1), (v₁ - v₂)⟩ ⟨0, (-v₁ + v₂ + 2), (2 * v₁ - 2 * v₂ - 1), (v₁ - v₂)⟩ ⟨(-1), 0, (v₁ - v₂), (v₁ - v₂)⟩
      ⟨⟨3, 1, [(((-(2 : K) * c₁)) / (c₂))]⟩,
       ⟨3, 1, [(((-(3 : K) * c₁)) / (c₂))]⟩,
       ⟨3, 1, [(((-(3 : K) * c₁)) / (c₂))]⟩,
       ⟨3, 2, [(6 : K)]⟩,
       ⟨3, 1, [(((3 : K)) / (c₂)), (((-(3 : K) * c₁ * s)) / (c₂))]⟩,
       ⟨3, 1, [(((-(2 : K) * c₁ * s)) / (c₂ * c₂))]⟩,
       ⟨3, 0, [(((-(2 : K) * c₁)) / (c₂ * c₂)), ((((2 : K) * c₁ * c₁ * s)) / (c₂ * c₂))]⟩,
       ⟨3, 0, [(((c₁ * c₁)) / (c₂ * c₂))]⟩,
       ⟨3, 3, [(((-(18 : K) * c₁)) / (c₂))]⟩,
       ⟨3, 1, [(((-(3 : K) * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂))]⟩,
       ⟨3, 2, [(((-(6 : K) * c₁ * c₁ * c₁)) / (c₂ * c₂))]⟩,
       ⟨3, 3, [((((9 : K) * c₁ * c₁)) / (c₂))]⟩,
       ⟨3, 2, [(((-(9 : K) * c₁ * c₁)) / (c₂ * s)), (((-(9 : K) * c₁ * c₁ * c₁)) / (c₂))]⟩,
       ⟨3, 3, [(((-(18 : K) * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂))]⟩,
       ⟨3, 2, [(-(6 : K) * c₁)]⟩,
       ⟨3, 1, [(((-(3 : K) * c₁)) / (c₂))]⟩,
       ⟨3, -1, [(((-c₂ * c₂)) / ((2 : K) * c₁ * s)), (((-c₂ * c₂)) / ((2 : K)))]⟩,
       ⟨3, 0, [(((-c₁)) / ((2 : K)))]⟩,
       ⟨3, 0, [(1 : K), (-c₁ * s)]⟩,
       ⟨3, 0, [(1 : K), (c₁ * s)]⟩,
       ⟨3, 0, [(1 : K), (-c₁ * s)]⟩,
       ⟨3, 0, [c₁, (-(v₁ : K) * c₁ * c₁ * s), ((((v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * s * s - (v₁ : K) * c₁ * c₁ * c₁ * s * s)) / ((2 : K)))]⟩,
       ⟨3, 0, [c₂, (-(2 : K) * (v₁ : K) * c₁ * c₂ * s + c₁ * c₂ * s), ((2 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₂ * s * s - (3 : K) * (v₁ : K) * c₁ * c₁ * c₂ * s * s + c₁ * c₁ * c₂ * s * s)]⟩,
       ⟨1, 0, [(1 : K)]⟩,
       ⟨2, 0, [c₁, ((v₁ : K) * c₁ * c₁ * s)]⟩,
       ⟨2, 0, [c₂, ((2 : K) * (v₁ : K) * c₁ * c₂ * s - c₁ * c₂ * s)]⟩,
       ⟨3, 0, [(1 : K)]⟩,
       ⟨3, 0, [c₁, (-(v₁ : K) * c₁ * c₁ * s), ((((v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * s * s - (v₁ : K) * c₁ * c₁ * c₁ * s * s)) / ((2 : K)))]⟩,
       ⟨3, 0, [c₂, (-(2 : K) * (v₁ : K) * c₁ * c₂ * s + c₁ * c₂ * s), ((2 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₂ * s * s - (3 : K) * (v₁ : K) * c₁ * c₁ * c₂ * s * s + c₁ * c₁ * c₂ * s * s)]⟩,
       ⟨1, 0, [(1 : K)]⟩,
       ⟨3, 1, [((((3 : K) * c₁)) / (c₂)), (((-(3 : K) * (v₁ : K) * c₁ * c₁ * s - (3 : K) * c₁ * c₁ * s)) / (c₂)), ((((3 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * s * s + (3 : K) * (v₁ : K) * c₁ * c₁ * c₁ * s * s)) / ((2 : K) * c₂))]⟩,
       ⟨3, 1, [(3 : K), (-(6 : K) * (v₁ : K) * c₁ * s), ((6 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * s * s - (3 : K) * (v₁ : K) * c₁ * c₁ * s * s)]⟩,
       ⟨3, 2, [((((9 : K) * c₁)) / (c₂)), (((-(18 : K) * (v₁ : K) * c₁ * c₁ * s)) / (c₂)), ((((18 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * s * s - (9 : K) * (v₁ : K) * c₁ * c₁ * c₁ * s * s)) / (c₂))]⟩,
       ⟨2, 1, [(((-(2 : K) * c₁ * c₁ * s)) / (c₂ * c₂)), (((-(2 : K) * (v₁ : K) * c₁ * c₁ * c₁ * s * s)) / (c₂ * c₂))]⟩,
       ⟨3, 0, [(1 : K), (((-(2 : K) * c₁ * s)) / (c₂)), (((-(4 : K) * (v₁ : K) * c₁ * c₁ * s * s + (2 : K) * c₁ * c₁ * s * s)) / (c₂))]⟩,
       ⟨1, 0, [(((c₁ * c₁)) / (c₂ * c₂))]⟩,
       ⟨3, 0, [(((-(2 : K) * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂)), ((((4 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * s)) / (c₂ * c₂ * c₂)), (((-(4 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s + (2 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s)) / (c₂ * c₂ * c₂))]⟩,
       ⟨3, 0, [(((-(2 : K) * c₁ * c₁)) / (c₂ * c₂)), ((((2 : K) * (v₁ : K) * c₁ * c₁ * c₁ * s + (2 : K) * c₁ * c₁ * c₁ * s)) / (c₂ * c₂)), (((-(v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * s * s - (v₁ : K) * c₁ * c₁ * c₁ * c₁ * s * s)) / (c₂ * c₂))]⟩,
       ⟨3, 0, [((((2 : K) * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂)), (((-(4 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * s)) / (c₂ * c₂ * c₂)), ((((4 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (2 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s)) / (c₂ * c₂ * c₂))]⟩,
       ⟨3, 1, [(((-(6 : K) * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂ * c₂)), ((((18 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s + (6 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s)) / (c₂ * c₂ * c₂ * c₂)), (((-(27 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (9 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s)) / (c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨3, 1, [(((-(6 : K) * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂ * c₂)), ((((18 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s + (6 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s)) / (c₂ * c₂ * c₂ * c₂)), (((-(27 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (9 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s)) / (c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨3, 2, [((((18 : K) * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂ * c₂)), (((-(72 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s)) / (c₂ * c₂ * c₂ * c₂)), ((((144 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (36 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s)) / (c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨3, 1, [(((-(6 : K) * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂)), ((((12 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * s + (12 : K) * c₁ * c₁ * c₁ * c₁ * s)) / (c₂ * c₂ * c₂)), (((-(12 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (18 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (6 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s)) / (c₂ * c₂ * c₂))]⟩,
       ⟨3, 1, [(((-(6 : K) * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂)), ((((12 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * s + (12 : K) * c₁ * c₁ * c₁ * c₁ * s)) / (c₂ * c₂ * c₂)), (((-(12 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (18 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (6 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s)) / (c₂ * c₂ * c₂))]⟩,
       ⟨3, 0, [(-(1 : K))]⟩,
       ⟨3, 1, [(3 : K), (-(3 : K) * (v₁ : K) * c₁ * s + (3 : K) * c₁ * s), ((((3 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * s * s - (9 : K) * (v₁ : K) * c₁ * c₁ * s * s + (6 : K) * c₁ * c₁ * s * s)) / ((2 : K)))]⟩,
       ⟨3, 0, [(((-c₂)) / (c₁)), (-(v₁ : K) * c₂ * s + c₂ * s), (((-(v₁ : K) * (v₁ : K) * c₁ * c₂ * s * s + (v₁ : K) * c₁ * c₂ * s * s)) / ((2 : K)))]⟩,
       ⟨3, 0, [(-(1 : K))]⟩,
       ⟨3, -1, [(((1 : K)) / ((3 : K))), ((((v₁ : K) * c₁ * s - c₁ * s)) / ((3 : K))), ((((v₁ : K) * (v₁ : K) * c₁ * c₁ * s * s - (v₁ : K) * c₁ * c₁ * s * s)) / ((6 : K)))]⟩,
       ⟨3, 0, [(((-c₁)) / (c₂)), ((((v₁ : K) * c₁ * c₁ * s - c₁ * c₁ * s)) / (c₂)), (((-(v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * s * s + (3 : K) * (v₁ : K) * c₁ * c₁ * c₁ * s * s - (2 : K) * c₁ * c₁ * c₁ * s * s)) / ((2 : K) * c₂))]⟩,
       ⟨⟨3, 2, [(-(6 : K))]⟩, ⟨3, 1, [(-(2 : K) * c₁), (-(2 : K) * (v₁ : K) * c₁ * c₁ * s + (2 : K) * c₁ * c₁ * s), (-(v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * s * s + (v₁ : K) * c₁ * c₁ * c₁ * s * s)]⟩, ⟨3, 1, [(((-(3 : K))) / (c₂)), ((((3 : K) * c₁ * s)) / (c₂))]⟩, ⟨3, 0, [(((-c₁)) / (c₂)), (((-(v₁ : K) * c₁ * c₁ * s + c₁ * c₁ * s)) / (c₂)), (((-(v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * s * s + (v₁ : K) * c₁ * c₁ * c₁ * s * s)) / ((2 : K) * c₂))]⟩⟩,
       ⟨⟨3, 0, [(-(1 : K))]⟩, ⟨3, -1, [(((-c₂)) / ((2 : K) * s)), ((((v₁ : K) * c₁ * c₂ - (2 : K) * c₁ * c₂)) / ((2 : K))), (((-(v₁ : K) * (v₁ : K) * c₁ * c₁ * c₂ * s + (5 : K) * (v₁ : K) * c₁ * c₁ * c₂ * s - (4 : K) * c₁ * c₁ * c₂ * s)) / ((4 : K)))]⟩, ⟨3, 1, [(((-(2 : K) * c₁ * s)) / (c₂ * c₂))]⟩, ⟨3, 0, [(((-c₁)) / (c₂)), ((((v₁ : K) * c₁ * c₁ * s - c₁ * c₁ * s)) / (c₂)), (((-(v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * s * s + (3 : K) * (v₁ : K) * c₁ * c₁ * c₁ * s * s - (2 : K) * c₁ * c₁ * c₁ * s * s)) / ((2 : K) * c₂))]⟩⟩,
       ⟨⟨3, 1, [(3 : K), (-(3 : K) * (v₁ : K) * c₁ * s + (3 : K) * c₁ * s), ((((3 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * s * s - (9 : K) * (v₁ : K) * c₁ * c₁ * s * s + (6 : K) * c₁ * c₁ * s * s)) / ((2 : K)))]⟩, ⟨3, 1, [(((-(3 : K) * c₁)) / ((2 : K))), ((((3 : K) * (v₁ : K) * c₁ * c₁ * s - (3 : K) * c₁ * c₁ * s)) / ((2 : K))), (((-(3 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * s * s + (9 : K) * (v₁ : K) * c₁ * c₁ * c₁ * s * s - (6 : K) * c₁ * c₁ * c₁ * s * s)) / ((4 : K)))]⟩, ⟨3, 0, [(((2 : K)) / (c₂)), ((((2 : K) * (v₁ : K) * c₁ * s - (4 : K) * c₁ * s)) / (c₂)), ((((v₁ : K) * (v₁ : K) * c₁ * c₁ * s * s - (3 : K) * (v₁ : K) * c₁ * c₁ * s * s + (2 : K) * c₁ * c₁ * s * s)) / (c₂))]⟩, ⟨3, 0, [(((-c₁)) / (c₂)), (((-(v₁ : K) * c₁ * c₁ * s + c₁ * c₁ * s)) / (c₂)), (((-(v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * s * s + (v₁ : K) * c₁ * c₁ * c₁ * s * s)) / ((2 : K) * c₂))]⟩⟩⟩ := by
  dsimp (config := { zeta := true, beta := true, iota := true, proj := true }) only [B1StepStgCond]
  try generalize h__d1 : ((v₁ : K) - (1 : K)) = d__1 at *
  try generalize h__d2 : (((3 : K) * c₂ * (v₁ : K)) - ((3 : K) * c₂) + ((4 : K) * (s * s))) = d__2 at *
  try generalize h__d3 : (((4 : K) * s) + (5 : K)) = d__3 at *
  refine ⟨⟨by omega, by omega, by omega, by omega, by omega, by omega,
      by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
      by omega, by omega, by omega, by omega⟩,
     ⟨by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero ((by norm_num : (3 : K) ≠ 0)) (hc2))⟩, by b1_jp,
      (by b1_om), by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero ((by norm_num : (-2 : K) ≠ 0)) hc1) (mul_ne_zero (hc2) hc2))⟩, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-9 : K) ≠ 0)) hc1) hc1) (mul_ne_zero (hc2) hs))⟩, by b1_jp,
      (by b1_om), by b1_jp⟩,
     ⟨⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-18 : K) ≠ 0)) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-18 : K) ≠ 0)) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-18 : K) ≠ 0)) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero ((by norm_num : (-18 : K) ≠ 0)) hc1) (hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero ((by norm_num : (-18 : K) ≠ 0)) hc1) (hc2)), by b1_om, by b1_om, by b1_eq⟩,
      by b1_jp,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (hc1) hc1) (mul_ne_zero (hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩⟩,
     ⟨by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev⟩,
     ⟨by b1_jp, (by b1_om), by b1_jp, by b1_jp,
      by b1_jp, ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (by norm_num : (1 : K) ≠ 0)⟩, by b1_jp,
      by b1_jp, by b1_jp, (by b1_om), by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (2 : K) ≠ 0)) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2))⟩, by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp⟩,
     ⟨⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (6 : K) ≠ 0)) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (6 : K) ≠ 0)) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (6 : K) ≠ 0)) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (by norm_num : (-1 : K) ≠ 0), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (by norm_num : (3 : K) ≠ 0), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero ((by norm_num : (-1 : K) ≠ 0)) hc2) (hc1)), by b1_om, by b1_om, by b1_eq⟩,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp⟩⟩

set_option linter.unusedVariables false in
set_option maxHeartbeats 1200000 in
private theorem c3a_eq21_R1_cond {K : Type u} [Field K] [CharZero K]
    (v₁ v₂ v₃ : ℤ) {c₁ c₂ s : K}
    (hc1 : c₁ ≠ 0) (hc2 : c₂ ≠ 0) (hs : s ≠ 0)
    (hv1 : v₁ ≤ -2)
    (hv2 : v₂ = 2 * v₁ - 1)
    (hv3 : v₃ = 0)
    (hv_nz1 : ((v₁ : K) - (1 : K)) ≠ 0)
    (hs_nz1 : (((3 : K) * c₂ * (v₁ : K)) - ((3 : K) * c₂) + ((4 : K) * (s * s))) ≠ 0)
    (hs_nz2 : (((4 : K) * s) + (5 : K)) ≠ 0) :
    B1StepStgCond ⟨.XE (.TL), .XR, .XE (.TL), .XL, .XL, .XE (.TR), .XL, .XL, .XE (.TL), .XR, .XE (.TL), .XR, .XR, .XR, .XR, .XL⟩ (v₁) (2 * v₁ - 1) (0) c₁ c₂
      ⟨(-1), 0, (v₁ - v₂), (v₁ - v₂)⟩ ⟨(-1), 0, (v₁ - v₂), (v₁ - v₂)⟩ ⟨(-1), 0, (v₁ - v₂), (v₁ - v₂)⟩
      ⟨⟨7, 1, [(1 : K)]⟩, ⟨3, 1, [(((-c₁)) / ((2 : K)))]⟩, ⟨7, 0, [(((2 : K)) / (c₂))]⟩, ⟨3, 0, [(((-c₁)) / (c₂))]⟩⟩
      ⟨⟨7, 1, [(1 : K)]⟩, ⟨3, 1, [(((-c₁)) / ((3 : K)))]⟩, ⟨7, 0, [(((3 : K)) / (c₂))]⟩, ⟨3, 0, [(((-c₁)) / (c₂))]⟩⟩
      ⟨⟨3, 1, [(3 : K), (-(3 : K) * (v₁ : K) * c₁ * s + (3 : K) * c₁ * s), ((((3 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * s * s - (9 : K) * (v₁ : K) * c₁ * c₁ * s * s + (6 : K) * c₁ * c₁ * s * s)) / ((2 : K)))]⟩, ⟨3, 1, [(((-(3 : K) * c₁)) / ((2 : K))), ((((3 : K) * (v₁ : K) * c₁ * c₁ * s - (3 : K) * c₁ * c₁ * s)) / ((2 : K))), (((-(3 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * s * s + (9 : K) * (v₁ : K) * c₁ * c₁ * c₁ * s * s - (6 : K) * c₁ * c₁ * c₁ * s * s)) / ((4 : K)))]⟩, ⟨3, 0, [(((2 : K)) / (c₂)), ((((2 : K) * (v₁ : K) * c₁ * s - (4 : K) * c₁ * s)) / (c₂)), ((((v₁ : K) * (v₁ : K) * c₁ * c₁ * s * s - (3 : K) * (v₁ : K) * c₁ * c₁ * s * s + (2 : K) * c₁ * c₁ * s * s)) / (c₂))]⟩, ⟨3, 0, [(((-c₁)) / (c₂)), (((-(v₁ : K) * c₁ * c₁ * s + c₁ * c₁ * s)) / (c₂)), (((-(v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * s * s + (v₁ : K) * c₁ * c₁ * c₁ * s * s)) / ((2 : K) * c₂))]⟩⟩
      ⟨(-2), 0, (v₁ - v₂ - 1), (v₁ - v₂)⟩ ⟨0, (-v₁ + v₂ + 2), (2 * v₁ - 2 * v₂ - 1), (v₁ - v₂)⟩ ⟨(-1), 0, (v₁ - v₂), (v₁ - v₂)⟩
      ⟨⟨3, 1, [(((-c₁)) / (c₂))]⟩,
       ⟨3, 1, [(((-c₁)) / (c₂))]⟩,
       ⟨3, 1, [(((-(3 : K) * c₁)) / (c₂))]⟩,
       ⟨3, 2, [(1 : K)]⟩,
       ⟨3, 1, [(((6 : K)) / (c₂)), (((-(12 : K) * (v₁ : K) * c₁ * s + (12 : K) * c₁ * s - (9 : K) * c₁)) / ((2 : K) * c₂)), ((((6 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * s * s - (18 : K) * (v₁ : K) * c₁ * c₁ * s * s + (9 : K) * (v₁ : K) * c₁ * c₁ * s + (12 : K) * c₁ * c₁ * s * s - (9 : K) * c₁ * c₁ * s)) / ((2 : K) * c₂))]⟩,
       ⟨3, 1, [(((-(3 : K) * c₁)) / (c₂ * c₂)), (((-(3 : K) * (v₁ : K) * c₁ * c₁ * s + (3 : K) * c₁ * c₁ * s)) / (c₂ * c₂)), (((-(3 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * s * s + (3 : K) * (v₁ : K) * c₁ * c₁ * c₁ * s * s)) / ((2 : K) * c₂ * c₂))]⟩,
       ⟨3, 0, [(((-(2 : K) * c₁)) / (c₂ * c₂)), (((-(4 : K) * (v₁ : K) * c₁ * c₁ * s + (8 : K) * c₁ * c₁ * s + (3 : K) * c₁ * c₁)) / ((2 : K) * c₂ * c₂)), (((-(2 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * s * s + (6 : K) * (v₁ : K) * c₁ * c₁ * c₁ * s * s + (3 : K) * (v₁ : K) * c₁ * c₁ * c₁ * s - (4 : K) * c₁ * c₁ * c₁ * s * s - (3 : K) * c₁ * c₁ * c₁ * s)) / ((2 : K) * c₂ * c₂))]⟩,
       ⟨3, 0, [(((c₁ * c₁)) / (c₂ * c₂)), ((((v₁ : K) * c₁ * c₁ * c₁ * s - c₁ * c₁ * c₁ * s)) / (c₂ * c₂)), ((((v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * s * s - (v₁ : K) * c₁ * c₁ * c₁ * c₁ * s * s)) / ((2 : K) * c₂ * c₂))]⟩,
       ⟨3, 3, [(((-(3 : K) * c₁)) / (c₂)), ((((3 : K) * (v₁ : K) * c₁ * c₁ * s - (3 : K) * c₁ * c₁ * s)) / (c₂)), (((-(3 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * s * s + (9 : K) * (v₁ : K) * c₁ * c₁ * c₁ * s * s - (6 : K) * c₁ * c₁ * c₁ * s * s)) / ((2 : K) * c₂))]⟩,
       ⟨3, 1, [(((-(3 : K) * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂))]⟩,
       ⟨3, 2, [(((-c₁ * c₁ * c₁)) / ((2 : K) * c₂ * c₂)), (((-(v₁ : K) * c₁ * c₁ * c₁ * c₁ * s + c₁ * c₁ * c₁ * c₁ * s)) / ((2 : K) * c₂ * c₂)), (((-(v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s + (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s)) / ((4 : K) * c₂ * c₂))]⟩,
       ⟨3, 3, [((((3 : K) * c₁ * c₁)) / ((2 : K) * c₂)), (((-(3 : K) * (v₁ : K) * c₁ * c₁ * c₁ * s + (3 : K) * c₁ * c₁ * c₁ * s)) / ((2 : K) * c₂)), ((((3 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * s * s - (9 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * s * s + (6 : K) * c₁ * c₁ * c₁ * c₁ * s * s)) / ((4 : K) * c₂))]⟩,
       ⟨3, 2, [(((-c₁ * c₁)) / (c₂)), ((((4 : K) * (v₁ : K) * c₁ * c₁ * c₁ * s - (4 : K) * c₁ * c₁ * c₁ * s - (3 : K) * c₁ * c₁ * c₁)) / ((4 : K) * c₂)), (((-(2 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * s * s + (6 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * s * s + (3 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * s - (4 : K) * c₁ * c₁ * c₁ * c₁ * s * s - (3 : K) * c₁ * c₁ * c₁ * c₁ * s)) / ((4 : K) * c₂))]⟩,
       ⟨3, 3, [(((-(3 : K) * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂))]⟩,
       ⟨3, 2, [(((-c₁)) / ((2 : K)))]⟩,
       ⟨3, 1, [(((-(3 : K) * c₁)) / (c₂)), ((((3 : K) * (v₁ : K) * c₁ * c₁ * s - (3 : K) * c₁ * c₁ * s)) / (c₂)), (((-(3 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * s * s + (9 : K) * (v₁ : K) * c₁ * c₁ * c₁ * s * s - (6 : K) * c₁ * c₁ * c₁ * s * s)) / ((2 : K) * c₂))]⟩,
       ⟨3, -1, [(((-c₂ * c₂)) / ((3 : K) * c₁)), ((((4 : K) * (v₁ : K) * c₂ * c₂ * s - (4 : K) * c₂ * c₂ * s - (3 : K) * c₂ * c₂)) / ((12 : K))), (((-(2 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₂ * c₂ * s * s + (6 : K) * (v₁ : K) * c₁ * c₂ * c₂ * s * s + (3 : K) * (v₁ : K) * c₁ * c₂ * c₂ * s - (4 : K) * c₁ * c₂ * c₂ * s * s - (3 : K) * c₁ * c₂ * c₂ * s)) / ((12 : K)))]⟩,
       ⟨3, 0, [(((-c₁)) / ((2 : K)))]⟩,
       ⟨3, 0, [(1 : K), (((-(3 : K) * c₁)) / ((4 : K)))]⟩,
       ⟨3, 0, [(1 : K), ((((3 : K) * c₁)) / ((4 : K)))]⟩,
       ⟨3, 0, [(1 : K), (((-(4 : K) * c₁ * s - (3 : K) * c₁)) / ((4 : K)))]⟩,
       ⟨3, 0, [c₁, (((-(3 : K) * (v₁ : K) * c₁ * c₁)) / ((4 : K))), ((((9 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ - (9 : K) * (v₁ : K) * c₁ * c₁ * c₁)) / ((32 : K)))]⟩,
       ⟨3, 0, [c₂, (((-(6 : K) * (v₁ : K) * c₁ * c₂ + (3 : K) * c₁ * c₂)) / ((4 : K))), ((((18 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₂ - (27 : K) * (v₁ : K) * c₁ * c₁ * c₂ + (9 : K) * c₁ * c₁ * c₂)) / ((16 : K)))]⟩,
       ⟨1, 0, [(1 : K)]⟩,
       ⟨2, 0, [c₁, ((((3 : K) * (v₁ : K) * c₁ * c₁)) / ((4 : K)))]⟩,
       ⟨2, 0, [c₂, ((((6 : K) * (v₁ : K) * c₁ * c₂ - (3 : K) * c₁ * c₂)) / ((4 : K)))]⟩,
       ⟨3, 0, [(1 : K)]⟩,
       ⟨3, 0, [c₁, (((-(4 : K) * (v₁ : K) * c₁ * c₁ * s - (3 : K) * (v₁ : K) * c₁ * c₁)) / ((4 : K))), ((((16 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * s * s + (24 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * s + (9 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ - (16 : K) * (v₁ : K) * c₁ * c₁ * c₁ * s * s - (24 : K) * (v₁ : K) * c₁ * c₁ * c₁ * s - (9 : K) * (v₁ : K) * c₁ * c₁ * c₁)) / ((32 : K)))]⟩,
       ⟨3, 0, [c₂, (((-(8 : K) * (v₁ : K) * c₁ * c₂ * s - (6 : K) * (v₁ : K) * c₁ * c₂ + (4 : K) * c₁ * c₂ * s + (3 : K) * c₁ * c₂)) / ((4 : K))), ((((32 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₂ * s * s + (48 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₂ * s + (18 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₂ - (48 : K) * (v₁ : K) * c₁ * c₁ * c₂ * s * s - (72 : K) * (v₁ : K) * c₁ * c₁ * c₂ * s - (27 : K) * (v₁ : K) * c₁ * c₁ * c₂ + (16 : K) * c₁ * c₁ * c₂ * s * s + (24 : K) * c₁ * c₁ * c₂ * s + (9 : K) * c₁ * c₁ * c₂)) / ((16 : K)))]⟩,
       ⟨1, 0, [(1 : K)]⟩,
       ⟨3, 1, [((((6 : K) * c₁)) / (c₂)), (((-(12 : K) * (v₁ : K) * c₁ * c₁ * s - (9 : K) * (v₁ : K) * c₁ * c₁ + (12 : K) * c₁ * c₁ * s - (9 : K) * c₁ * c₁)) / ((2 : K) * c₂)), ((((48 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * s * s + (72 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * s + (27 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ - (144 : K) * (v₁ : K) * c₁ * c₁ * c₁ * s * s + (27 : K) * (v₁ : K) * c₁ * c₁ * c₁ + (96 : K) * c₁ * c₁ * c₁ * s * s - (72 : K) * c₁ * c₁ * c₁ * s)) / ((16 : K) * c₂))]⟩,
       ⟨3, 1, [(6 : K), (-(6 : K) * (v₁ : K) * c₁ * s - (9 : K) * (v₁ : K) * c₁ + (6 : K) * c₁ * s), ((((24 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * s * s + (72 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * s + (54 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ - (72 : K) * (v₁ : K) * c₁ * c₁ * s * s - (72 : K) * (v₁ : K) * c₁ * c₁ * s - (27 : K) * (v₁ : K) * c₁ * c₁ + (48 : K) * c₁ * c₁ * s * s)) / ((8 : K)))]⟩,
       ⟨3, 2, [((((18 : K) * c₁)) / (c₂)), (((-(36 : K) * (v₁ : K) * c₁ * c₁ * s - (27 : K) * (v₁ : K) * c₁ * c₁ + (36 : K) * c₁ * c₁ * s)) / (c₂)), ((((288 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * s * s + (432 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * s + (162 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ - (720 : K) * (v₁ : K) * c₁ * c₁ * c₁ * s * s - (432 : K) * (v₁ : K) * c₁ * c₁ * c₁ * s - (81 : K) * (v₁ : K) * c₁ * c₁ * c₁ + (432 : K) * c₁ * c₁ * c₁ * s * s)) / ((8 : K) * c₂))]⟩,
       ⟨2, 1, [(((-(3 : K) * c₁ * c₁)) / (c₂ * c₂)), (((-(12 : K) * (v₁ : K) * c₁ * c₁ * c₁ * s - (9 : K) * (v₁ : K) * c₁ * c₁ * c₁ + (12 : K) * c₁ * c₁ * c₁ * s)) / ((4 : K) * c₂ * c₂))]⟩,
       ⟨3, 0, [(1 : K), (((-(3 : K) * c₁)) / (c₂)), (((-(12 : K) * (v₁ : K) * c₁ * c₁ * s - (18 : K) * (v₁ : K) * c₁ * c₁ + (12 : K) * c₁ * c₁ * s + (9 : K) * c₁ * c₁)) / ((4 : K) * c₂))]⟩,
       ⟨1, 0, [(((c₁ * c₁)) / (c₂ * c₂))]⟩,
       ⟨3, 0, [(((-(2 : K) * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂)), ((((3 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ + (4 : K) * c₁ * c₁ * c₁ * c₁ * s)) / (c₂ * c₂ * c₂)), (((-(18 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (24 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s + (9 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (16 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s)) / ((8 : K) * c₂ * c₂ * c₂))]⟩,
       ⟨3, 0, [(((-(2 : K) * c₁ * c₁)) / (c₂ * c₂)), ((((3 : K) * (v₁ : K) * c₁ * c₁ * c₁ + (8 : K) * c₁ * c₁ * c₁ * s + (3 : K) * c₁ * c₁ * c₁)) / ((2 : K) * c₂ * c₂)), (((-(9 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ - (24 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * s - (9 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ - (32 : K) * c₁ * c₁ * c₁ * c₁ * s * s - (24 : K) * c₁ * c₁ * c₁ * c₁ * s)) / ((16 : K) * c₂ * c₂))]⟩,
       ⟨3, 0, [((((2 : K) * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂)), (((-(3 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ - (4 : K) * c₁ * c₁ * c₁ * c₁ * s)) / (c₂ * c₂ * c₂)), ((((18 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (24 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s - (9 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (16 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s)) / ((8 : K) * c₂ * c₂ * c₂))]⟩,
       ⟨3, 1, [(((-(12 : K) * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂ * c₂)), ((((12 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s + (27 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (12 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s + (9 : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂ * c₂)), (((-(48 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (216 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s - (243 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (48 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (144 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s - (81 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (72 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s)) / ((8 : K) * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨3, 1, [(((-(12 : K) * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂ * c₂)), ((((12 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s + (27 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (12 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s + (9 : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂ * c₂)), (((-(48 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (216 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s - (243 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (48 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (144 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s - (81 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (72 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s)) / ((8 : K) * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨3, 2, [((((36 : K) * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂ * c₂)), (((-(72 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s - (108 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂ * c₂)), ((((144 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s + (432 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s + (324 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (72 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (108 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s - (81 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / ((2 : K) * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨3, 1, [(((-(12 : K) * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂)), ((((12 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * s + (18 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ + (12 : K) * c₁ * c₁ * c₁ * c₁ * s + (18 : K) * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂)), (((-(24 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (72 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s - (54 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (24 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (108 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s - (81 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (36 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s - (27 : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / ((4 : K) * c₂ * c₂ * c₂))]⟩,
       ⟨3, 1, [(((-(12 : K) * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂)), ((((12 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * s + (18 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ + (12 : K) * c₁ * c₁ * c₁ * c₁ * s + (18 : K) * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂)), (((-(24 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (72 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s - (54 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (24 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (108 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s - (81 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (36 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s - (27 : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / ((4 : K) * c₂ * c₂ * c₂))]⟩,
       ⟨3, 0, [(-(1 : K))]⟩,
       ⟨3, 1, [(3 : K), (((-(12 : K) * (v₁ : K) * c₁ * s - (9 : K) * (v₁ : K) * c₁ + (12 : K) * c₁ * s + (9 : K) * c₁)) / ((4 : K))), ((((48 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * s * s + (72 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * s + (27 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ - (144 : K) * (v₁ : K) * c₁ * c₁ * s * s - (144 : K) * (v₁ : K) * c₁ * c₁ * s - (81 : K) * (v₁ : K) * c₁ * c₁ + (96 : K) * c₁ * c₁ * s * s + (72 : K) * c₁ * c₁ * s + (54 : K) * c₁ * c₁)) / ((32 : K)))]⟩,
       ⟨3, 0, [(((-c₂)) / (c₁)), (((-(3 : K) * (v₁ : K) * c₂ + (3 : K) * c₂)) / ((4 : K))), (((-(9 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₂ - (24 : K) * (v₁ : K) * c₁ * c₂ * s + (9 : K) * (v₁ : K) * c₁ * c₂ + (24 : K) * c₁ * c₂ * s)) / ((32 : K)))]⟩,
       ⟨3, 0, [(-(1 : K))]⟩,
       ⟨3, -1, [(((1 : K)) / ((3 : K))), ((((4 : K) * (v₁ : K) * c₁ * s + (3 : K) * (v₁ : K) * c₁ - (4 : K) * c₁ * s - (3 : K) * c₁)) / ((12 : K))), ((((16 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * s * s + (24 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * s + (9 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ - (16 : K) * (v₁ : K) * c₁ * c₁ * s * s - (48 : K) * (v₁ : K) * c₁ * c₁ * s - (9 : K) * (v₁ : K) * c₁ * c₁ + (24 : K) * c₁ * c₁ * s)) / ((96 : K)))]⟩,
       ⟨3, 0, [(((-c₁)) / (c₂)), ((((3 : K) * (v₁ : K) * c₁ * c₁ - (3 : K) * c₁ * c₁)) / ((4 : K) * c₂)), (((-(9 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ + (24 : K) * (v₁ : K) * c₁ * c₁ * c₁ * s + (27 : K) * (v₁ : K) * c₁ * c₁ * c₁ - (24 : K) * c₁ * c₁ * c₁ * s - (18 : K) * c₁ * c₁ * c₁)) / ((32 : K) * c₂))]⟩,
       ⟨⟨3, 2, [(-(1 : K))]⟩, ⟨3, 1, [(((-c₁)) / ((6 : K))), (((-(4 : K) * (v₁ : K) * c₁ * c₁ * s - (3 : K) * (v₁ : K) * c₁ * c₁ + (4 : K) * c₁ * c₁ * s + (3 : K) * c₁ * c₁)) / ((24 : K))), (((-(16 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * s * s - (24 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * s - (9 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ + (16 : K) * (v₁ : K) * c₁ * c₁ * c₁ * s * s + (48 : K) * (v₁ : K) * c₁ * c₁ * c₁ * s + (9 : K) * (v₁ : K) * c₁ * c₁ * c₁ - (24 : K) * c₁ * c₁ * c₁ * s)) / ((192 : K)))]⟩, ⟨3, 1, [(((-(6 : K))) / (c₂)), ((((12 : K) * (v₁ : K) * c₁ * s - (12 : K) * c₁ * s + (9 : K) * c₁)) / ((2 : K) * c₂)), (((-(6 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * s * s + (18 : K) * (v₁ : K) * c₁ * c₁ * s * s - (9 : K) * (v₁ : K) * c₁ * c₁ * s - (12 : K) * c₁ * c₁ * s * s + (9 : K) * c₁ * c₁ * s)) / ((2 : K) * c₂))]⟩, ⟨3, 0, [(((-c₁)) / (c₂)), (((-(3 : K) * (v₁ : K) * c₁ * c₁ + (3 : K) * c₁ * c₁)) / ((4 : K) * c₂)), (((-(9 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ + (9 : K) * (v₁ : K) * c₁ * c₁ * c₁)) / ((32 : K) * c₂))]⟩⟩,
       ⟨⟨3, 0, [(-(1 : K))]⟩, ⟨3, -1, [(((-c₂)) / ((3 : K))), ((((4 : K) * (v₁ : K) * c₁ * c₂ * s + (3 : K) * (v₁ : K) * c₁ * c₂ - (4 : K) * c₁ * c₂ * s - (6 : K) * c₁ * c₂)) / ((12 : K))), (((-(16 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₂ * s * s - (24 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₂ * s - (9 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₂ + (48 : K) * (v₁ : K) * c₁ * c₁ * c₂ * s * s + (96 : K) * (v₁ : K) * c₁ * c₁ * c₂ * s + (45 : K) * (v₁ : K) * c₁ * c₁ * c₂ - (32 : K) * c₁ * c₁ * c₂ * s * s - (72 : K) * c₁ * c₁ * c₂ * s - (36 : K) * c₁ * c₁ * c₂)) / ((96 : K)))]⟩, ⟨3, 1, [(((-(3 : K) * c₁)) / (c₂ * c₂)), (((-(3 : K) * (v₁ : K) * c₁ * c₁ * s + (3 : K) * c₁ * c₁ * s)) / (c₂ * c₂)), (((-(3 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * s * s + (3 : K) * (v₁ : K) * c₁ * c₁ * c₁ * s * s)) / ((2 : K) * c₂ * c₂))]⟩, ⟨3, 0, [(((-c₁)) / (c₂)), ((((3 : K) * (v₁ : K) * c₁ * c₁ - (3 : K) * c₁ * c₁)) / ((4 : K) * c₂)), (((-(9 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ + (24 : K) * (v₁ : K) * c₁ * c₁ * c₁ * s + (27 : K) * (v₁ : K) * c₁ * c₁ * c₁ - (24 : K) * c₁ * c₁ * c₁ * s - (18 : K) * c₁ * c₁ * c₁)) / ((32 : K) * c₂))]⟩⟩,
       ⟨⟨1, 1, [(3 : K)]⟩, ⟨1, 1, [(((-(3 : K) * c₁)) / ((2 : K)))]⟩, ⟨1, 0, [(((2 : K)) / (c₂))]⟩, ⟨1, 0, [(((-c₁)) / (c₂))]⟩⟩⟩ := by
  dsimp (config := { zeta := true, beta := true, iota := true, proj := true }) only [B1StepStgCond]
  try generalize h__d1 : ((v₁ : K) - (1 : K)) = d__1 at *
  try generalize h__d2 : (((3 : K) * c₂ * (v₁ : K)) - ((3 : K) * c₂) + ((4 : K) * (s * s))) = d__2 at *
  try generalize h__d3 : (((4 : K) * s) + (5 : K)) = d__3 at *
  refine ⟨⟨by omega, by omega, by omega, by omega, by omega, by omega,
      by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
      by omega, by omega, by omega, by omega⟩,
     ⟨by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero ((by norm_num : (6 : K) ≠ 0)) (hc2))⟩, by b1_jp,
      (by b1_om), by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero ((by norm_num : (-2 : K) ≠ 0)) hc1) (mul_ne_zero (hc2) hc2))⟩, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-1 : K) ≠ 0)) hc1) hc1) (hc2))⟩, by b1_jp,
      (by b1_om), by b1_jp⟩,
     ⟨⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-3 : K) ≠ 0)) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-3 : K) ≠ 0)) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-3 : K) ≠ 0)) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero ((by norm_num : (-3 : K) ≠ 0)) hc1) (hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero ((by norm_num : (-3 : K) ≠ 0)) hc1) (hc2)), by b1_om, by b1_om, by b1_eq⟩,
      by b1_jp,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (hc1) hc1) (mul_ne_zero (hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩⟩,
     ⟨by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev⟩,
     ⟨by b1_jp, (by b1_om), by b1_jp, by b1_jp,
      by b1_jp, ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (by norm_num : (1 : K) ≠ 0)⟩, by b1_jp,
      by b1_jp, by b1_jp, (by b1_om), by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (2 : K) ≠ 0)) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2))⟩, by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp⟩,
     ⟨⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (12 : K) ≠ 0)) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (12 : K) ≠ 0)) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (12 : K) ≠ 0)) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (by norm_num : (-1 : K) ≠ 0), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (by norm_num : (3 : K) ≠ 0), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero ((by norm_num : (-1 : K) ≠ 0)) hc2) (hc1)), by b1_om, by b1_om, by b1_eq⟩,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp⟩⟩

set_option linter.unusedVariables false in
set_option maxHeartbeats 1200000 in
private theorem c3a_eq21_R2_cond {K : Type u} [Field K] [CharZero K]
    (v₁ v₂ v₃ : ℤ) {c₁ c₂ s : K}
    (hc1 : c₁ ≠ 0) (hc2 : c₂ ≠ 0) (hs : s ≠ 0)
    (hv1 : v₁ ≤ -2)
    (hv2 : v₂ = 2 * v₁ - 1)
    (hv3 : v₃ = 0)
    (hv_nz1 : ((v₁ : K) - (1 : K)) ≠ 0)
    (hs_nz1 : (((3 : K) * c₂ * (v₁ : K)) - ((3 : K) * c₂) + ((4 : K) * (s * s))) ≠ 0)
    (hs_nz2 : (((4 : K) * s) + (5 : K)) ≠ 0) :
    B1StepStgCond ⟨.XE (.TL), .XR, .XE (.TL), .XL, .XL, .XE (.TR), .XL, .XL, .XL, .XE (.TL), .XL, .XR, .XR, .XR, .XR, .XE (.TE 1)⟩ (v₁) (2 * v₁ - 1) (0) c₁ c₂
      ⟨(-1), 0, (v₁ - v₂), (v₁ - v₂)⟩ ⟨0, (-v₁ + v₂ + 2), (2 * v₁ - 2 * v₂ - 1), (v₁ - v₂)⟩ ⟨0, (-v₁ + v₂ + 2), (2 * v₁ - 2 * v₂ - 1), (v₁ - v₂)⟩
      ⟨⟨7, 1, [(1 : K)]⟩, ⟨3, 1, [(-c₁)]⟩, ⟨7, 0, [(((1 : K)) / (c₂))]⟩, ⟨3, 0, [(((-c₁)) / (c₂))]⟩⟩
      ⟨⟨3, 0, [(-(1 : K))]⟩, ⟨3, -1, [(((-c₂)) / ((3 : K))), ((((4 : K) * (v₁ : K) * c₁ * c₂ * s + (3 : K) * (v₁ : K) * c₁ * c₂ - (4 : K) * c₁ * c₂ * s - (6 : K) * c₁ * c₂)) / ((12 : K))), (((-(16 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₂ * s * s - (24 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₂ * s - (9 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₂ + (48 : K) * (v₁ : K) * c₁ * c₁ * c₂ * s * s + (96 : K) * (v₁ : K) * c₁ * c₁ * c₂ * s + (45 : K) * (v₁ : K) * c₁ * c₁ * c₂ - (32 : K) * c₁ * c₁ * c₂ * s * s - (72 : K) * c₁ * c₁ * c₂ * s - (36 : K) * c₁ * c₁ * c₂)) / ((96 : K)))]⟩, ⟨3, 1, [(((-(3 : K) * c₁)) / (c₂ * c₂)), (((-(3 : K) * (v₁ : K) * c₁ * c₁ * s + (3 : K) * c₁ * c₁ * s)) / (c₂ * c₂)), (((-(3 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * s * s + (3 : K) * (v₁ : K) * c₁ * c₁ * c₁ * s * s)) / ((2 : K) * c₂ * c₂))]⟩, ⟨3, 0, [(((-c₁)) / (c₂)), ((((3 : K) * (v₁ : K) * c₁ * c₁ - (3 : K) * c₁ * c₁)) / ((4 : K) * c₂)), (((-(9 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ + (24 : K) * (v₁ : K) * c₁ * c₁ * c₁ * s + (27 : K) * (v₁ : K) * c₁ * c₁ * c₁ - (24 : K) * c₁ * c₁ * c₁ * s - (18 : K) * c₁ * c₁ * c₁)) / ((32 : K) * c₂))]⟩⟩
      ⟨⟨3, 0, [(-(1 : K))]⟩, ⟨3, -1, [(((-c₂)) / ((2 : K) * s)), ((((v₁ : K) * c₁ * c₂ - (2 : K) * c₁ * c₂)) / ((2 : K))), (((-(v₁ : K) * (v₁ : K) * c₁ * c₁ * c₂ * s + (5 : K) * (v₁ : K) * c₁ * c₁ * c₂ * s - (4 : K) * c₁ * c₁ * c₂ * s)) / ((4 : K)))]⟩, ⟨3, 1, [(((-(2 : K) * c₁ * s)) / (c₂ * c₂))]⟩, ⟨3, 0, [(((-c₁)) / (c₂)), ((((v₁ : K) * c₁ * c₁ * s - c₁ * c₁ * s)) / (c₂)), (((-(v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * s * s + (3 : K) * (v₁ : K) * c₁ * c₁ * c₁ * s * s - (2 : K) * c₁ * c₁ * c₁ * s * s)) / ((2 : K) * c₂))]⟩⟩
      ⟨(-1), 0, (v₁ - v₂), (v₁ - v₂)⟩ ⟨0, (v₂ + 2), (3 * v₁ - 3 * v₂ - 2), (3 * v₁ - 2 * v₂ - 1)⟩ ⟨0, (-v₁ + v₂ + 2), (-v₂), (-v₁ + 1)⟩
      ⟨⟨3, 1, [(((-c₁)) / (c₂))]⟩,
       ⟨3, 0, [((c₁) / (c₂)), (((-(3 : K) * (v₁ : K) * c₁ * c₁ + (3 : K) * c₁ * c₁)) / ((4 : K) * c₂)), ((((9 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ - (24 : K) * (v₁ : K) * c₁ * c₁ * c₁ * s - (27 : K) * (v₁ : K) * c₁ * c₁ * c₁ + (24 : K) * c₁ * c₁ * c₁ * s + (18 : K) * c₁ * c₁ * c₁)) / ((32 : K) * c₂))]⟩,
       ⟨3, 0, [((c₁) / (c₂)), (((-(v₁ : K) * c₁ * c₁ * s + c₁ * c₁ * s)) / (c₂)), ((((v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * s * s - (3 : K) * (v₁ : K) * c₁ * c₁ * c₁ * s * s + (2 : K) * c₁ * c₁ * c₁ * s * s)) / ((2 : K) * c₂))]⟩,
       ⟨3, 1, [(-(1 : K))]⟩,
       ⟨3, 0, [(((-(1 : K))) / (c₂)), ((((3 : K) * c₁)) / ((2 : K) * c₂ * s)), ((((3 : K) * c₁ * c₁)) / ((2 : K) * c₂))]⟩,
       ⟨3, 2, [((((3 : K) * c₁ * c₁)) / (c₂ * c₂ * c₂))]⟩,
       ⟨3, 1, [((((2 : K) * c₁ * c₁ * s)) / (c₂ * c₂ * c₂)), (((-(3 : K) * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂))]⟩,
       ⟨3, 0, [(((c₁ * c₁)) / (c₂ * c₂)), (((-(4 : K) * (v₁ : K) * c₁ * c₁ * c₁ * s - (3 : K) * (v₁ : K) * c₁ * c₁ * c₁ + (4 : K) * c₁ * c₁ * c₁ * s + (3 : K) * c₁ * c₁ * c₁)) / ((4 : K) * c₂ * c₂)), ((((16 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * s * s + (24 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * s + (9 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ - (48 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * s * s - (72 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * s - (27 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ + (32 : K) * c₁ * c₁ * c₁ * c₁ * s * s + (48 : K) * c₁ * c₁ * c₁ * c₁ * s + (18 : K) * c₁ * c₁ * c₁ * c₁)) / ((32 : K) * c₂ * c₂))]⟩,
       ⟨3, 1, [(((-c₁)) / (c₂))]⟩,
       ⟨3, 0, [(((c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂)), (((-(4 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * s - (3 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ + (4 : K) * c₁ * c₁ * c₁ * c₁ * s + (3 : K) * c₁ * c₁ * c₁ * c₁)) / ((4 : K) * c₂ * c₂ * c₂)), ((((16 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s + (24 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s + (9 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (48 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (72 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s - (27 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (32 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s + (48 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s + (18 : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / ((32 : K) * c₂ * c₂ * c₂))]⟩,
       ⟨3, 1, [(((c₁ * c₁ * c₁)) / (c₂ * c₂)), (((-(4 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * s - (3 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ + (4 : K) * c₁ * c₁ * c₁ * c₁ * s + (3 : K) * c₁ * c₁ * c₁ * c₁)) / ((4 : K) * c₂ * c₂)), ((((16 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s + (24 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s + (9 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (48 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (72 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s - (27 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (32 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s + (48 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s + (18 : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / ((32 : K) * c₂ * c₂))]⟩,
       ⟨3, 0, [(((-c₁)) / ((2 : K) * s)), ((((4 : K) * (v₁ : K) * c₁ * c₁ * s + (3 : K) * (v₁ : K) * c₁ * c₁ - (8 : K) * c₁ * c₁ * s - (3 : K) * c₁ * c₁)) / ((8 : K) * s)), (((-(16 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * s * s - (24 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * s - (9 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ + (80 : K) * (v₁ : K) * c₁ * c₁ * c₁ * s * s + (96 : K) * (v₁ : K) * c₁ * c₁ * c₁ * s + (27 : K) * (v₁ : K) * c₁ * c₁ * c₁ - (64 : K) * c₁ * c₁ * c₁ * s * s - (72 : K) * c₁ * c₁ * c₁ * s - (18 : K) * c₁ * c₁ * c₁)) / ((64 : K) * s))]⟩,
       ⟨3, -1, [((c₁) / ((3 : K))), (((-(4 : K) * (v₁ : K) * c₁ * c₁ * s * s - (3 : K) * (v₁ : K) * c₁ * c₁ * s + (4 : K) * c₁ * c₁ * s * s + (6 : K) * c₁ * c₁ * s + (6 : K) * c₁ * c₁)) / ((12 : K) * s)), ((((16 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * s * s * s + (24 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * s * s + (9 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * s - (48 : K) * (v₁ : K) * c₁ * c₁ * c₁ * s * s * s - (96 : K) * (v₁ : K) * c₁ * c₁ * c₁ * s * s - (93 : K) * (v₁ : K) * c₁ * c₁ * c₁ * s - (36 : K) * (v₁ : K) * c₁ * c₁ * c₁ + (32 : K) * c₁ * c₁ * c₁ * s * s * s + (72 : K) * c₁ * c₁ * c₁ * s * s + (132 : K) * c₁ * c₁ * c₁ * s + (36 : K) * c₁ * c₁ * c₁)) / ((96 : K) * s))]⟩,
       ⟨3, 1, [(((-c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂)), ((((4 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * s + (3 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ - (4 : K) * c₁ * c₁ * c₁ * c₁ * s - (3 : K) * c₁ * c₁ * c₁ * c₁)) / ((4 : K) * c₂ * c₂ * c₂)), (((-(16 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (24 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s - (9 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (48 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s + (72 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s + (27 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (32 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (48 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s - (18 : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / ((32 : K) * c₂ * c₂ * c₂))]⟩,
       ⟨3, 1, [c₁]⟩,
       ⟨3, 0, [((c₁) / (c₂))]⟩,
       ⟨3, -2, [(((c₂ * c₂ * c₂)) / ((3 : K) * c₁ * c₁)), (((c₂ * c₂ * c₂ * s + (2 : K) * c₂ * c₂ * c₂)) / ((4 : K) * c₁ * s)), (((c₂ * c₂ * c₂)) / ((2 : K)))]⟩,
       ⟨3, -1, [((c₂) / ((2 : K) * s)), (((-(4 : K) * (v₁ : K) * c₁ * c₂ * s - (3 : K) * (v₁ : K) * c₁ * c₂ + (8 : K) * c₁ * c₂ * s + (3 : K) * c₁ * c₂)) / ((8 : K) * s)), ((((16 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₂ * s * s + (24 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₂ * s + (9 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₂ - (80 : K) * (v₁ : K) * c₁ * c₁ * c₂ * s * s - (96 : K) * (v₁ : K) * c₁ * c₁ * c₂ * s - (27 : K) * (v₁ : K) * c₁ * c₁ * c₂ + (64 : K) * c₁ * c₁ * c₂ * s * s + (72 : K) * c₁ * c₁ * c₂ * s + (18 : K) * c₁ * c₁ * c₂)) / ((64 : K) * s))]⟩,
       ⟨3, 0, [(1 : K), (((-(3 : K) * c₁)) / ((2 : K) * s)), (((-(3 : K) * c₁ * c₁)) / ((2 : K)))]⟩,
       ⟨3, 0, [(1 : K), ((((3 : K) * c₁ * s + (6 : K) * c₁)) / ((4 : K) * s)), ((((3 : K) * c₁ * c₁)) / ((2 : K)))]⟩,
       ⟨3, 0, [(1 : K), ((((2 : K) * c₁ * s * s - (3 : K) * c₁)) / ((2 : K) * s)), (((-(3 : K) * c₁ * c₁)) / ((2 : K)))]⟩,
       ⟨3, 0, [c₁, (((-(3 : K) * (v₁ : K) * c₁ * c₁)) / ((2 : K) * s)), ((((9 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ - (12 : K) * (v₁ : K) * c₁ * c₁ * c₁ * s * s - (9 : K) * (v₁ : K) * c₁ * c₁ * c₁)) / ((8 : K) * s * s))]⟩,
       ⟨3, 0, [c₂, (((-(6 : K) * (v₁ : K) * c₁ * c₂ + (3 : K) * c₁ * c₂)) / ((2 : K) * s)), ((((18 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₂ - (12 : K) * (v₁ : K) * c₁ * c₁ * c₂ * s * s - (27 : K) * (v₁ : K) * c₁ * c₁ * c₂ + (6 : K) * c₁ * c₁ * c₂ * s * s + (9 : K) * c₁ * c₁ * c₂)) / ((4 : K) * s * s))]⟩,
       ⟨1, 0, [(1 : K)]⟩,
       ⟨1, 0, [c₁]⟩,
       ⟨1, 0, [c₂]⟩,
       ⟨3, 0, [(1 : K)]⟩,
       ⟨1, 0, [c₁]⟩,
       ⟨3, 0, [c₂, ((((4 : K) * (v₁ : K) * c₁ * c₂ * s * s - (6 : K) * (v₁ : K) * c₁ * c₂ - (2 : K) * c₁ * c₂ * s * s + (3 : K) * c₁ * c₂)) / ((2 : K) * s)), ((((8 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₂ * s * s * s * s - (24 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₂ * s * s + (18 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₂ - (12 : K) * (v₁ : K) * c₁ * c₁ * c₂ * s * s * s * s + (24 : K) * (v₁ : K) * c₁ * c₁ * c₂ * s * s - (27 : K) * (v₁ : K) * c₁ * c₁ * c₂ + (4 : K) * c₁ * c₁ * c₂ * s * s * s * s - (6 : K) * c₁ * c₁ * c₂ * s * s + (9 : K) * c₁ * c₁ * c₂)) / ((4 : K) * s * s))]⟩,
       ⟨2, 0, [(1 : K)]⟩,
       ⟨3, 0, [(((-c₁)) / (c₂)), ((((3 : K) * (v₁ : K) * c₁ * c₁ + (3 : K) * c₁ * c₁)) / ((2 : K) * c₂ * s)), (((-(9 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ + (12 : K) * (v₁ : K) * c₁ * c₁ * c₁ * s * s - (9 : K) * (v₁ : K) * c₁ * c₁ * c₁ + (12 : K) * c₁ * c₁ * c₁ * s * s)) / ((8 : K) * c₂ * s * s))]⟩,
       ⟨3, 0, [(-(1 : K)), ((((3 : K) * (v₁ : K) * c₁)) / (s)), (((-(18 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ + (12 : K) * (v₁ : K) * c₁ * c₁ * s * s + (9 : K) * (v₁ : K) * c₁ * c₁)) / ((4 : K) * s * s))]⟩,
       ⟨3, 0, [((c₁) / (c₂)), (((-(3 : K) * (v₁ : K) * c₁ * c₁)) / (c₂ * s)), ((((18 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ - (12 : K) * (v₁ : K) * c₁ * c₁ * c₁ * s * s - (9 : K) * (v₁ : K) * c₁ * c₁ * c₁)) / ((4 : K) * c₂ * s * s))]⟩,
       ⟨1, 2, [((((3 : K) * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂))]⟩,
       ⟨3, 0, [(1 : K)]⟩,
       ⟨2, 0, [(((c₁ * c₁)) / (c₂ * c₂)), (((-(4 : K) * (v₁ : K) * c₁ * c₁ * c₁ * s - (3 : K) * (v₁ : K) * c₁ * c₁ * c₁ + (4 : K) * c₁ * c₁ * c₁ * s + (3 : K) * c₁ * c₁ * c₁)) / ((4 : K) * c₂ * c₂))]⟩,
       ⟨3, 1, [((((2 : K) * c₁ * c₁ * c₁ * c₁ * s)) / (c₂ * c₂ * c₂ * c₂)), ((((4 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (3 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s - (12 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (3 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s)) / ((2 : K) * c₂ * c₂ * c₂ * c₂)), ((((16 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s - (24 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s - (87 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s + (72 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s + (144 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (48 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s - (27 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (72 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s - (72 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (32 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s + (24 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s + (18 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s)) / ((16 : K) * s * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨2, 0, [(((c₁ * c₁)) / (c₂ * c₂)), (((-(4 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₂ * s - (3 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₂ + (4 : K) * c₁ * c₁ * c₁ * c₂ * s + (3 : K) * c₁ * c₁ * c₁ * c₂ + (8 : K) * c₁ * c₁ * c₁ * s)) / ((4 : K) * c₂ * c₂ * c₂))]⟩,
       ⟨3, 1, [(((-(2 : K) * c₁ * c₁ * c₁ * c₁ * s)) / (c₂ * c₂ * c₂ * c₂)), (((-(4 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s + (3 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s + (12 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (3 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s)) / ((2 : K) * c₂ * c₂ * c₂ * c₂)), (((-(16 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s + (24 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s + (87 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (72 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s - (144 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (48 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s + (27 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s + (72 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s + (72 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (32 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s - (24 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s - (18 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s)) / ((16 : K) * s * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨3, 1, [(((-(2 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s)) / (c₂ * c₂ * c₂ * c₂ * c₂)), (((-(4 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s + (3 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s + (18 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (3 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s + (6 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / ((2 : K) * c₂ * c₂ * c₂ * c₂ * c₂)), (((-(16 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s + (24 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s + (135 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (108 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s - (324 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (48 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s + (123 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s + (72 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s - (108 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (32 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s - (24 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s + (30 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s + (36 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s)) / ((16 : K) * s * c₂ * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨3, 1, [(((-(2 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s)) / (c₂ * c₂ * c₂ * c₂ * c₂)), (((-(4 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s + (3 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s + (18 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (3 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s + (6 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / ((2 : K) * c₂ * c₂ * c₂ * c₂ * c₂)), (((-(16 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s + (24 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s + (135 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (108 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s - (324 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (48 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s + (123 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s + (72 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s - (108 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (32 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s - (24 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s + (30 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s + (36 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s)) / ((16 : K) * s * c₂ * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨3, 1, [(((-(2 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s)) / (c₂ * c₂ * c₂ * c₂ * c₂)), (((-(4 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s + (3 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s + (24 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (3 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s)) / ((2 : K) * c₂ * c₂ * c₂ * c₂ * c₂)), (((-(16 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s + (24 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s + (183 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (144 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s - (576 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (48 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s + (123 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s + (144 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s + (144 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (32 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s - (24 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s - (18 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s)) / ((16 : K) * s * c₂ * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨2, 0, [(((-c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂)), ((((4 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₂ * s * s + (3 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₂ * s + (6 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₂ - (4 : K) * c₁ * c₁ * c₁ * c₁ * c₂ * s * s - (3 : K) * c₁ * c₁ * c₁ * c₁ * c₂ * s + (6 : K) * c₁ * c₁ * c₁ * c₁ * c₂ - (8 : K) * c₁ * c₁ * c₁ * c₁ * s * s)) / ((4 : K) * s * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 1, [(((-(3 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₂ + (3 : K) * c₁ * c₁ * c₁ * c₁ * c₂ - (4 : K) * c₁ * c₁ * c₁ * c₁ * s * s)) / ((2 : K) * s * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨3, 0, [(-(1 : K))]⟩,
       ⟨3, 0, [(-(1 : K)), ((((3 : K) * (v₁ : K) * c₁ - (3 : K) * c₁)) / ((2 : K) * s)), (((-(9 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ + (12 : K) * (v₁ : K) * c₁ * c₁ * s * s + (27 : K) * (v₁ : K) * c₁ * c₁ - (12 : K) * c₁ * c₁ * s * s - (18 : K) * c₁ * c₁)) / ((8 : K) * s * s))]⟩,
       ⟨1, 0, [(((-(3 : K) * (v₁ : K) * c₂ * c₂ + (3 : K) * c₂ * c₂ - (4 : K) * c₂ * s * s)) / ((4 : K) * c₁ * s * s))]⟩,
       ⟨3, 0, [(-(1 : K))]⟩,
       ⟨3, 0, [(-(1 : K)), (((-(3 : K) * (v₁ : K) * c₁ + (3 : K) * c₁)) / ((2 : K) * s)), (((-(9 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ - (12 : K) * (v₁ : K) * c₁ * c₁ * s * s + (9 : K) * (v₁ : K) * c₁ * c₁ + (12 : K) * c₁ * c₁ * s * s)) / ((8 : K) * s * s))]⟩,
       ⟨1, 0, [(((-(4 : K) * c₁ * s * s)) / (c₂ * (((3 : K) * c₂ * (v₁ : K)) - ((3 : K) * c₂) + ((4 : K) * (s * s)))))]⟩,
       ⟨⟨3, 1, [(1 : K)]⟩, ⟨2, 1, [(-c₁), (((-(3 : K) * (v₁ : K) * c₁ * c₁ + (3 : K) * c₁ * c₁)) / ((2 : K) * s))]⟩, ⟨1, 0, [(((1 : K)) / (c₂))]⟩, ⟨3, 0, [(((-c₁)) / (c₂)), (((-(3 : K) * (v₁ : K) * c₁ * c₁ + (3 : K) * c₁ * c₁)) / ((2 : K) * c₂ * s)), (((-(9 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ - (12 : K) * (v₁ : K) * c₁ * c₁ * c₁ * s * s + (9 : K) * (v₁ : K) * c₁ * c₁ * c₁ + (12 : K) * c₁ * c₁ * c₁ * s * s)) / ((8 : K) * c₂ * s * s))]⟩⟩,
       ⟨⟨1, 0, [(-(1 : K))]⟩, ⟨1, -2, [((((4 : K) * c₂ * c₂ * s * s)) / ((3 : K) * c₁ * (((3 : K) * c₂ * (v₁ : K)) - ((3 : K) * c₂) + ((4 : K) * (s * s)))))]⟩, ⟨1, 2, [((((3 : K) * c₁ * c₁)) / (c₂ * c₂ * c₂))]⟩, ⟨1, 0, [(((-(4 : K) * c₁ * s * s)) / (c₂ * (((3 : K) * c₂ * (v₁ : K)) - ((3 : K) * c₂) + ((4 : K) * (s * s)))))]⟩⟩,
       ⟨⟨1, 0, [(-(1 : K))]⟩, ⟨1, -1, [(((-c₂)) / ((2 : K) * s))]⟩, ⟨1, 1, [(((-(3 : K) * (v₁ : K) * c₁ * c₂ + (3 : K) * c₁ * c₂ - (4 : K) * c₁ * s * s)) / ((2 : K) * s * c₂ * c₂))]⟩, ⟨1, 0, [(((-(3 : K) * (v₁ : K) * c₁ * c₂ + (3 : K) * c₁ * c₂ - (4 : K) * c₁ * s * s)) / ((4 : K) * c₂ * s * s))]⟩⟩⟩ := by
  dsimp (config := { zeta := true, beta := true, iota := true, proj := true }) only [B1StepStgCond]
  try generalize h__d1 : ((v₁ : K) - (1 : K)) = d__1 at *
  try generalize h__d2 : (((3 : K) * c₂ * (v₁ : K)) - ((3 : K) * c₂) + ((4 : K) * (s * s))) = d__2 at *
  try generalize h__d3 : (((4 : K) * s) + (5 : K)) = d__3 at *
  refine ⟨⟨by omega, by omega, by omega, by omega, by omega, by omega,
      by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
      by omega, by omega, by omega, by omega⟩,
     ⟨by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero ((by norm_num : (-1 : K) ≠ 0)) (hc2))⟩, by b1_jp,
      (by b1_om), by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (2 : K) ≠ 0)) hs) hc1) hc1) (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2))⟩, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero (hc1) ((by norm_num : (3 : K) ≠ 0)))⟩, by b1_jp,
      (by b1_om), by b1_jp⟩,
     ⟨⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-1 : K) ≠ 0)) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-1 : K) ≠ 0)) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-1 : K) ≠ 0)) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero ((by norm_num : (-1 : K) ≠ 0)) hc1) (hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero ((by norm_num : (-1 : K) ≠ 0)) hc1) (hc2)), by b1_om, by b1_om, by b1_eq⟩,
      by b1_jp,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (hc1) hc1) (mul_ne_zero (hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩⟩,
     ⟨by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev⟩,
     ⟨by b1_jp, (by b1_om), by b1_jp, by b1_jp,
      by b1_jp, (by b1_om), by b1_jp,
      by b1_jp, by b1_jp, ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (hc1) hc1) (mul_ne_zero (hc2) hc2))⟩, by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_zto, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-1 : K) ≠ 0)) hc1) hc1) hc1) hc1) hs_nz1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (2 : K) ≠ 0)) hs) hc2) hc2) hc2) hc2))⟩, by b1_jp⟩,
     ⟨⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (2 : K) ≠ 0)) hs) hc1) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (2 : K) ≠ 0)) hs) hc1) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (2 : K) ≠ 0)) hs) hc1) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (by norm_num : (-1 : K) ≠ 0), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (by norm_num : (-1 : K) ≠ 0), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-1 : K) ≠ 0)) hc2) hs_nz1) (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (4 : K) ≠ 0)) hc1) hs) hs)), by b1_om, by b1_om, by b1_eq⟩,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp⟩⟩

set_option linter.unusedVariables false in
set_option maxHeartbeats 1200000 in
private theorem c3a_eq21_R3_cond {K : Type u} [Field K] [CharZero K]
    (v₁ v₂ v₃ : ℤ) {c₁ c₂ s : K}
    (hc1 : c₁ ≠ 0) (hc2 : c₂ ≠ 0) (hs : s ≠ 0)
    (hv1 : v₁ ≤ -2)
    (hv2 : v₂ = 2 * v₁ - 1)
    (hv3 : v₃ = 0)
    (hv_nz1 : ((v₁ : K) - (1 : K)) ≠ 0)
    (hs_nz1 : (((3 : K) * c₂ * (v₁ : K)) - ((3 : K) * c₂) + ((4 : K) * (s * s))) ≠ 0)
    (hs_nz2 : (((4 : K) * s) + (5 : K)) ≠ 0) :
    B1StepStgCond ⟨.XE (.TL), .XR, .XE (.TL), .XL, .XL, .XE (.TR), .XL, .XL, .XR, .XR, .XE (.TE 2), .XR, .XR, .XR, .XR, .XL⟩ (v₁) (2 * v₁ - 1) (0) c₁ c₂
      ⟨(-1), 0, (v₁ - v₂), (v₁ - v₂)⟩ ⟨(-2), 0, (v₁ - v₂ - 1), (v₁ - v₂)⟩ ⟨(-2), 0, (v₁ - v₂ - 1), (v₁ - v₂)⟩
      ⟨⟨3, 1, [(1 : K)]⟩, ⟨2, 1, [(-c₁), (((-(3 : K) * (v₁ : K) * c₁ * c₁ + (3 : K) * c₁ * c₁)) / ((2 : K) * s))]⟩, ⟨1, 0, [(((1 : K)) / (c₂))]⟩, ⟨3, 0, [(((-c₁)) / (c₂)), (((-(3 : K) * (v₁ : K) * c₁ * c₁ + (3 : K) * c₁ * c₁)) / ((2 : K) * c₂ * s)), (((-(9 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ - (12 : K) * (v₁ : K) * c₁ * c₁ * c₁ * s * s + (9 : K) * (v₁ : K) * c₁ * c₁ * c₁ + (12 : K) * c₁ * c₁ * c₁ * s * s)) / ((8 : K) * c₂ * s * s))]⟩⟩
      ⟨⟨3, 2, [(-(1 : K))]⟩, ⟨3, 1, [(((-c₁)) / ((6 : K))), (((-(4 : K) * (v₁ : K) * c₁ * c₁ * s - (3 : K) * (v₁ : K) * c₁ * c₁ + (4 : K) * c₁ * c₁ * s + (3 : K) * c₁ * c₁)) / ((24 : K))), (((-(16 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * s * s - (24 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * s - (9 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ + (16 : K) * (v₁ : K) * c₁ * c₁ * c₁ * s * s + (48 : K) * (v₁ : K) * c₁ * c₁ * c₁ * s + (9 : K) * (v₁ : K) * c₁ * c₁ * c₁ - (24 : K) * c₁ * c₁ * c₁ * s)) / ((192 : K)))]⟩, ⟨3, 1, [(((-(6 : K))) / (c₂)), ((((12 : K) * (v₁ : K) * c₁ * s - (12 : K) * c₁ * s + (9 : K) * c₁)) / ((2 : K) * c₂)), (((-(6 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * s * s + (18 : K) * (v₁ : K) * c₁ * c₁ * s * s - (9 : K) * (v₁ : K) * c₁ * c₁ * s - (12 : K) * c₁ * c₁ * s * s + (9 : K) * c₁ * c₁ * s)) / ((2 : K) * c₂))]⟩, ⟨3, 0, [(((-c₁)) / (c₂)), (((-(3 : K) * (v₁ : K) * c₁ * c₁ + (3 : K) * c₁ * c₁)) / ((4 : K) * c₂)), (((-(9 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ + (9 : K) * (v₁ : K) * c₁ * c₁ * c₁)) / ((32 : K) * c₂))]⟩⟩
      ⟨⟨3, 2, [(-(6 : K))]⟩, ⟨3, 1, [(-(2 : K) * c₁), (-(2 : K) * (v₁ : K) * c₁ * c₁ * s + (2 : K) * c₁ * c₁ * s), (-(v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * s * s + (v₁ : K) * c₁ * c₁ * c₁ * s * s)]⟩, ⟨3, 1, [(((-(3 : K))) / (c₂)), ((((3 : K) * c₁ * s)) / (c₂))]⟩, ⟨3, 0, [(((-c₁)) / (c₂)), (((-(v₁ : K) * c₁ * c₁ * s + c₁ * c₁ * s)) / (c₂)), (((-(v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * s * s + (v₁ : K) * c₁ * c₁ * c₁ * s * s)) / ((2 : K) * c₂))]⟩⟩
      ⟨(-2 * v₁ + v₂ - 1), 0, (-v₁), (v₁ - v₂)⟩ ⟨(2 * v₁ - v₂ - 2), (v₁ + 1), (2 * v₁ - 2 * v₂ - 2), (v₁ - v₂)⟩ ⟨(-2), 0, (v₁ - v₂ - 1), (v₁ - v₂)⟩
      ⟨⟨3, 1, [(((-c₁)) / (c₂)), (((-(3 : K) * (v₁ : K) * c₁ * c₁ + (3 : K) * c₁ * c₁)) / ((2 : K) * c₂ * s)), (((-(9 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ - (12 : K) * (v₁ : K) * c₁ * c₁ * c₁ * s * s + (9 : K) * (v₁ : K) * c₁ * c₁ * c₁ + (12 : K) * c₁ * c₁ * c₁ * s * s)) / ((8 : K) * c₂ * s * s))]⟩,
       ⟨3, 2, [((c₁) / (c₂)), ((((3 : K) * (v₁ : K) * c₁ * c₁ - (3 : K) * c₁ * c₁)) / ((4 : K) * c₂)), ((((9 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ - (9 : K) * (v₁ : K) * c₁ * c₁ * c₁)) / ((32 : K) * c₂))]⟩,
       ⟨3, 2, [((((6 : K) * c₁)) / (c₂)), ((((6 : K) * (v₁ : K) * c₁ * c₁ * s - (6 : K) * c₁ * c₁ * s)) / (c₂)), ((((3 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * s * s - (3 : K) * (v₁ : K) * c₁ * c₁ * c₁ * s * s)) / (c₂))]⟩,
       ⟨1, 3, [(-(1 : K))]⟩,
       ⟨1, 2, [(((-(6 : K))) / (c₂))]⟩,
       ⟨3, 2, [((((6 : K) * c₁)) / (c₂ * c₂)), (((-(9 : K) * c₁ * c₁)) / ((2 : K) * c₂ * c₂))]⟩,
       ⟨3, 1, [((((3 : K) * c₁)) / (c₂ * c₂)), ((((9 : K) * (v₁ : K) * c₁ * c₁ - (6 : K) * c₁ * c₁ * s * s - (12 : K) * c₁ * c₁ * s - (9 : K) * c₁ * c₁)) / ((2 : K) * s * c₂ * c₂)), ((((27 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ - (72 : K) * (v₁ : K) * c₁ * c₁ * c₁ * s - (27 : K) * (v₁ : K) * c₁ * c₁ * c₁ + (36 : K) * c₁ * c₁ * c₁ * s * s + (72 : K) * c₁ * c₁ * c₁ * s)) / ((8 : K) * c₂ * c₂ * s * s))]⟩,
       ⟨3, 0, [(((c₁ * c₁)) / (c₂ * c₂)), ((((4 : K) * (v₁ : K) * c₁ * c₁ * c₁ * s + (3 : K) * (v₁ : K) * c₁ * c₁ * c₁ - (4 : K) * c₁ * c₁ * c₁ * s - (3 : K) * c₁ * c₁ * c₁)) / ((4 : K) * c₂ * c₂)), ((((16 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * s * s + (24 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * s + (9 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ - (16 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * s * s - (48 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * s - (9 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ + (24 : K) * c₁ * c₁ * c₁ * c₁ * s)) / ((32 : K) * c₂ * c₂))]⟩,
       ⟨3, 5, [(((-(6 : K) * c₁)) / (c₂)), (((-(9 : K) * (v₁ : K) * c₁ * c₁ + (9 : K) * c₁ * c₁)) / (c₂ * s)), (((-(27 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ - (36 : K) * (v₁ : K) * c₁ * c₁ * c₁ * s * s + (27 : K) * (v₁ : K) * c₁ * c₁ * c₁ + (36 : K) * c₁ * c₁ * c₁ * s * s)) / ((4 : K) * c₂ * s * s))]⟩,
       ⟨1, 2, [((((6 : K) * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂))]⟩,
       ⟨1, 3, [(((c₁ * c₁ * c₁)) / (c₂ * c₂))]⟩,
       ⟨3, 4, [(((-(2 : K) * c₁ * c₁)) / (c₂)), (((-(4 : K) * (v₁ : K) * c₁ * c₁ * c₁ * s - (3 : K) * (v₁ : K) * c₁ * c₁ * c₁ + (4 : K) * c₁ * c₁ * c₁ * s + (3 : K) * c₁ * c₁ * c₁)) / ((2 : K) * c₂)), (((-(16 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * s * s - (24 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * s - (9 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ + (16 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * s * s + (48 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * s + (9 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ - (24 : K) * c₁ * c₁ * c₁ * c₁ * s)) / ((16 : K) * c₂))]⟩,
       ⟨3, 3, [(((c₁ * c₁)) / (c₂)), ((((4 : K) * (v₁ : K) * c₁ * c₁ * c₁ * s * s + (3 : K) * (v₁ : K) * c₁ * c₁ * c₁ * s + (6 : K) * (v₁ : K) * c₁ * c₁ * c₁ - (4 : K) * c₁ * c₁ * c₁ * s * s + (5 : K) * c₁ * c₁ * c₁ * s - (6 : K) * c₁ * c₁ * c₁)) / ((4 : K) * c₂ * s)), ((((16 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * s * s * s * s + (24 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * s * s * s + (57 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * s * s + (36 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * s + (36 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ - (16 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * s * s * s * s + (16 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * s * s * s - (9 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * s * s + (24 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * s - (36 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ - (40 : K) * c₁ * c₁ * c₁ * c₁ * s * s * s - (48 : K) * c₁ * c₁ * c₁ * c₁ * s * s - (60 : K) * c₁ * c₁ * c₁ * c₁ * s)) / ((32 : K) * c₂ * s * s))]⟩,
       ⟨3, 5, [(((-(6 : K) * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂)), (((-(12 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * s * s - (9 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * s - (18 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ + (12 : K) * c₁ * c₁ * c₁ * c₁ * s * s + (9 : K) * c₁ * c₁ * c₁ * c₁ * s + (18 : K) * c₁ * c₁ * c₁ * c₁)) / ((2 : K) * s * c₂ * c₂ * c₂)), (((-(48 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s - (72 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s - (171 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (108 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s - (108 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (48 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s + (144 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s + (171 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s + (216 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s + (108 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (72 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s - (108 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s)) / ((16 : K) * s * s * c₂ * c₂ * c₂))]⟩,
       ⟨1, 3, [c₁]⟩,
       ⟨1, 2, [((((6 : K) * c₁)) / (c₂))]⟩,
       ⟨3, -2, [(((c₂ * c₂)) / ((6 : K) * c₁)), (((c₂ * c₂)) / ((3 : K)))]⟩,
       ⟨3, -1, [((c₁) / ((3 : K))), ((((4 : K) * (v₁ : K) * c₁ * c₁ * s * s + (3 : K) * (v₁ : K) * c₁ * c₁ * s - (6 : K) * (v₁ : K) * c₁ * c₁ - (4 : K) * c₁ * c₁ * s * s - (3 : K) * c₁ * c₁ * s + (6 : K) * c₁ * c₁)) / ((12 : K) * s)), ((((16 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * s * s * s * s + (24 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * s * s * s - (39 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * s * s - (36 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * s + (36 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ - (16 : K) * (v₁ : K) * c₁ * c₁ * c₁ * s * s * s * s - (48 : K) * (v₁ : K) * c₁ * c₁ * c₁ * s * s * s + (39 : K) * (v₁ : K) * c₁ * c₁ * c₁ * s * s + (72 : K) * (v₁ : K) * c₁ * c₁ * c₁ * s - (108 : K) * (v₁ : K) * c₁ * c₁ * c₁ + (24 : K) * c₁ * c₁ * c₁ * s * s * s - (36 : K) * c₁ * c₁ * c₁ * s + (72 : K) * c₁ * c₁ * c₁)) / ((96 : K) * s * s))]⟩,
       ⟨1, 0, [(1 : K)]⟩,
       ⟨3, 0, [(1 : K), ((((5 : K) * c₁)) / ((4 : K))), (((-(3 : K) * c₁ * c₁)) / ((2 : K)))]⟩,
       ⟨3, 0, [(1 : K), (-c₁ * s - (2 : K) * c₁), ((((3 : K) * c₁ * c₁)) / ((2 : K)))]⟩,
       ⟨1, 0, [c₁]⟩,
       ⟨1, 0, [c₂]⟩,
       ⟨1, 0, [(1 : K)]⟩,
       ⟨3, 0, [c₁, ((((5 : K) * (v₁ : K) * c₁ * c₁)) / ((4 : K))), ((((25 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ - (73 : K) * (v₁ : K) * c₁ * c₁ * c₁)) / ((32 : K)))]⟩,
       ⟨3, 0, [c₂, ((((10 : K) * (v₁ : K) * c₁ * c₂ - (5 : K) * c₁ * c₂)) / ((4 : K))), ((((50 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₂ - (123 : K) * (v₁ : K) * c₁ * c₁ * c₂ + (49 : K) * c₁ * c₁ * c₂)) / ((16 : K)))]⟩,
       ⟨1, 0, [(1 : K)]⟩,
       ⟨3, 0, [c₁, (-(v₁ : K) * c₁ * c₁ * s - (2 : K) * (v₁ : K) * c₁ * c₁), ((((v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * s * s + (4 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * s + (4 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ - (v₁ : K) * c₁ * c₁ * c₁ * s * s - (4 : K) * (v₁ : K) * c₁ * c₁ * c₁ * s - (v₁ : K) * c₁ * c₁ * c₁)) / ((2 : K)))]⟩,
       ⟨3, 0, [c₂, (-(2 : K) * (v₁ : K) * c₁ * c₂ * s - (4 : K) * (v₁ : K) * c₁ * c₂ + c₁ * c₂ * s + (2 : K) * c₁ * c₂), ((((4 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₂ * s * s + (16 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₂ * s + (16 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₂ - (6 : K) * (v₁ : K) * c₁ * c₁ * c₂ * s * s - (24 : K) * (v₁ : K) * c₁ * c₁ * c₂ * s - (18 : K) * (v₁ : K) * c₁ * c₁ * c₂ + (2 : K) * c₁ * c₁ * c₂ * s * s + (8 : K) * c₁ * c₁ * c₂ * s + (5 : K) * c₁ * c₁ * c₂)) / ((2 : K)))]⟩,
       ⟨1, 0, [(1 : K)]⟩,
       ⟨1, 2, [(((-(6 : K) * c₁)) / (c₂))]⟩,
       ⟨1, 2, [(-(6 : K))]⟩,
       ⟨1, 4, [((((36 : K) * c₁)) / (c₂))]⟩,
       ⟨3, 2, [((((6 : K) * c₁ * c₁)) / (c₂ * c₂)), ((((15 : K) * (v₁ : K) * c₁ * c₁ * c₁ - (9 : K) * c₁ * c₁ * c₁)) / ((2 : K) * c₂ * c₂)), ((((75 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ - (309 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁)) / ((16 : K) * c₂ * c₂))]⟩,
       ⟨3, 2, [((((6 : K) * c₁)) / (c₂)), ((((15 : K) * (v₁ : K) * c₁ * c₁ - (12 : K) * c₁ * c₁)) / (c₂)), ((((150 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ - (459 : K) * (v₁ : K) * c₁ * c₁ * c₁ + (192 : K) * c₁ * c₁ * c₁)) / ((8 : K) * c₂))]⟩,
       ⟨1, 0, [(((c₁ * c₁)) / (c₂ * c₂))]⟩,
       ⟨3, 1, [((((3 : K) * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂)), (((-(12 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * s * s - (39 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * s + (18 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ - (12 : K) * c₁ * c₁ * c₁ * c₁ * s * s - (9 : K) * c₁ * c₁ * c₁ * c₁ * s - (18 : K) * c₁ * c₁ * c₁ * c₁)) / ((4 : K) * s * c₂ * c₂ * c₂)), ((((48 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s + (312 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s + (363 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (468 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s + (108 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (48 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s + (309 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s + (360 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s - (108 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (72 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s + (108 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s)) / ((32 : K) * s * s * c₂ * c₂ * c₂))]⟩,
       ⟨3, 1, [((((3 : K) * c₁ * c₁)) / (c₂ * c₂)), (((-(6 : K) * (v₁ : K) * c₁ * c₁ * c₁ * s * s - (12 : K) * (v₁ : K) * c₁ * c₁ * c₁ * s + (9 : K) * (v₁ : K) * c₁ * c₁ * c₁ - (6 : K) * c₁ * c₁ * c₁ * s * s - (12 : K) * c₁ * c₁ * c₁ * s - (9 : K) * c₁ * c₁ * c₁)) / ((2 : K) * s * c₂ * c₂)), ((((12 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * s * s * s * s + (48 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * s * s * s + (12 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * s * s - (72 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * s + (27 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ + (12 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * s * s * s * s + (48 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * s * s * s + (120 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * s * s - (27 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ + (36 : K) * c₁ * c₁ * c₁ * c₁ * s * s + (72 : K) * c₁ * c₁ * c₁ * c₁ * s)) / ((8 : K) * c₂ * c₂ * s * s))]⟩,
       ⟨1, 5, [((((36 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s + (45 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (36 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s - (45 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 3, [(((-(18 : K) * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 7, [((((216 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s + (270 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (216 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s - (270 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 5, [(((-(108 : K) * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 3, [(((-(18 : K) * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂))]⟩,
       ⟨1, 3, [(((-(18 : K) * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂))]⟩,
       ⟨1, 4, [((((12 : K) * (v₁ : K) * c₁ * c₁ * c₁ * s + (15 : K) * (v₁ : K) * c₁ * c₁ * c₁ - (12 : K) * c₁ * c₁ * c₁ * s - (15 : K) * c₁ * c₁ * c₁)) / (c₂))]⟩,
       ⟨1, 2, [(-(6 : K))]⟩,
       ⟨1, 0, [(((-c₂)) / (c₁))]⟩,
       ⟨1, -4, [((c₂) / ((3 : K) * ((v₁ : K) - (1 : K)) * c₁ * c₁ * c₁ * (((4 : K) * s) + (5 : K))))]⟩,
       ⟨1, -2, [(((-(1 : K))) / ((6 : K)))]⟩,
       ⟨1, 0, [(((-c₁)) / (c₂))]⟩,
       ⟨⟨1, -1, [(((-c₂)) / ((3 : K) * ((v₁ : K) - (1 : K)) * c₁ * c₁ * c₁ * (((4 : K) * s) + (5 : K))))]⟩, ⟨1, 1, [(((-c₁)) / ((6 : K)))]⟩, ⟨1, -2, [(((-(2 : K))) / (((v₁ : K) - (1 : K)) * c₁ * c₁ * c₁ * (((4 : K) * s) + (5 : K))))]⟩, ⟨1, 0, [(((-c₁)) / (c₂))]⟩⟩,
       ⟨⟨1, 4, [((((12 : K) * (v₁ : K) * c₁ * c₁ * c₁ * s + (15 : K) * (v₁ : K) * c₁ * c₁ * c₁ - (12 : K) * c₁ * c₁ * c₁ * s - (15 : K) * c₁ * c₁ * c₁)) / (c₂))]⟩, ⟨1, 2, [(((-(4 : K) * (v₁ : K) * c₁ * c₁ * c₁ * s - (5 : K) * (v₁ : K) * c₁ * c₁ * c₁ + (4 : K) * c₁ * c₁ * c₁ * s + (5 : K) * c₁ * c₁ * c₁)) / ((2 : K)))]⟩, ⟨1, 2, [((((6 : K) * c₁)) / (c₂ * c₂))]⟩, ⟨1, 0, [(((-c₁)) / (c₂))]⟩⟩,
       ⟨⟨1, 2, [(-(6 : K))]⟩, ⟨1, 1, [(-(2 : K) * c₁)]⟩, ⟨1, 1, [(((-(3 : K))) / (c₂))]⟩, ⟨1, 0, [(((-c₁)) / (c₂))]⟩⟩⟩ := by
  dsimp (config := { zeta := true, beta := true, iota := true, proj := true }) only [B1StepStgCond]
  try generalize h__d1 : ((v₁ : K) - (1 : K)) = d__1 at *
  try generalize h__d2 : (((3 : K) * c₂ * (v₁ : K)) - ((3 : K) * c₂) + ((4 : K) * (s * s))) = d__2 at *
  try generalize h__d3 : (((4 : K) * s) + (5 : K)) = d__3 at *
  refine ⟨⟨by omega, by omega, by omega, by omega, by omega, by omega,
      by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
      by omega, by omega, by omega, by omega⟩,
     ⟨by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero ((by norm_num : (-6 : K) ≠ 0)) (hc2))⟩, by b1_jp,
      (by b1_om), by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero ((by norm_num : (3 : K) ≠ 0)) hc1) (mul_ne_zero (hc2) hc2))⟩, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (hc1) hc1) (hc2))⟩, by b1_jp,
      (by b1_om), by b1_jp⟩,
     ⟨⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-6 : K) ≠ 0)) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-6 : K) ≠ 0)) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-6 : K) ≠ 0)) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero ((by norm_num : (-6 : K) ≠ 0)) hc1) (hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero ((by norm_num : (-6 : K) ≠ 0)) hc1) (hc2)), by b1_om, by b1_om, by b1_eq⟩,
      by b1_jp,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (hc1) hc1) (mul_ne_zero (hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩⟩,
     ⟨by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev⟩,
     ⟨by b1_jp, (by b1_om), by b1_jp, by b1_jp,
      by b1_jp, (by b1_om), by b1_jp,
      by b1_jp, by b1_jp, (by b1_om), by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_zto, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (9 : K) ≠ 0)) hv_nz1) hc1) hc1) hc1) hc1) hc1) hc1) hs_nz2) (mul_ne_zero (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2) hc2))⟩, by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp⟩,
     ⟨⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (18 : K) ≠ 0)) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (18 : K) ≠ 0)) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (18 : K) ≠ 0)) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (3 : K) ≠ 0)) hv_nz1) hc1) hc1) hc1) hs_nz2) (hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (by norm_num : (-6 : K) ≠ 0), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero ((by norm_num : (-1 : K) ≠ 0)) hc2) (hc1)), by b1_om, by b1_om, by b1_eq⟩,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp⟩⟩

set_option maxHeartbeats 1600000 in
theorem classB1_c3a_eq21_norm {K : Type u} [Field K] [CharZero K]
    {F₀ F₁ F₂ F₃ : RatFunc K} {v₁ v₂ v₃ : ℤ} {c₁ c₂ : K}
    (hc1 : c₁ ≠ 0) (hc2 : c₂ ≠ 0)
    (hF₀ : HasOrdVal F₀ 0 1) (hF₁ : HasOrdVal F₁ v₁ c₁)
    (hF₂ : HasOrdVal F₂ v₂ c₂) (hF₃ : HasOrdVal F₃ v₃ 1)
    (hv1 : v₁ ≤ -2) (hv2 : v₂ = 2 * v₁ - 1) (hv3 : v₃ = 0) :
    B1NormGoal F₀ F₁ F₂ F₃ := by
  rw [hv2] at hF₂
  rw [hv3] at hF₃
  have hv_nz1 : ((v₁ : K) - (1 : K)) ≠ 0 := by
    have heq : ((v₁ : K) - (1 : K)) = (((v₁ - (1 : ℤ)) : ℤ) : K) := by first | rfl | (push_cast; ring)
    rw [heq]; exact Int.cast_ne_zero.mpr (by omega)
  let sP0 : Polynomial K := polyOfList [(((3 : K) * c₂ * (v₁ : K)) - ((3 : K) * c₂)), (0 : K), (4 : K)]
  let sP1 : Polynomial K := polyOfList [(5 : K), (4 : K)]
  obtain ⟨s, hs, hs_all⟩ := exists_ne_zero_eval_ne_zero [sP0, sP1] (by
    intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · exact poly_ne_zero_of_coeff 2 (by rw [polyOfList_coeff]; dsimp [listCoeff, List.getD]; exact (by norm_num : (4 : K) ≠ 0))
    · exact poly_ne_zero_of_coeff 0 (by rw [polyOfList_coeff]; dsimp [listCoeff, List.getD]; exact (by norm_num : (5 : K) ≠ 0))
  )
  have hs_nz1 : (((3 : K) * c₂ * (v₁ : K)) - ((3 : K) * c₂) + ((4 : K) * (s * s))) ≠ 0 := by
    have hev := hs_all sP0 (by simp)
    convert hev using 1; simp only [sP0, polyOfList, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_zero]; ring
  have hs_nz2 : (((4 : K) * s) + (5 : K)) ≠ 0 := by
    have hev := hs_all sP1 (by simp)
    convert hev using 1; simp only [sP1, polyOfList, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_zero]; ring
  have hcM0 := c3a_eq21_M0_cond v₁ v₂ v₃ hc1 hc2 hs hv1 hv2 hv3 hv_nz1 hs_nz1 hs_nz2
  have hM0 := mkB1CurveBlockD_xtK hF₀ hF₁ hF₂ hF₃ 7 (by b1_om) (v₁ - v₂) (-1) 1 (by b1_om) 0 1
    (C_k := (((1 : K)) / (c₂))) (A_k := (1 : K)) (div_ne_zero ((by norm_num : (1 : K) ≠ 0)) (hc2)) (by norm_num : (1 : K) ≠ 0) (.XR) (.XL) hcM0.1 hcM0.2.1
    (v₁ - v₂) 0 _ _ (by b1_om) (by b1_om) hcM0.2.2.1 hcM0.2.2.2
  have hcM1 := c3a_eq21_M1_cond v₁ v₂ v₃ hc1 hc2 hs hv1 hv2 hv3 hv_nz1 hs_nz1 hs_nz2
  have hM1 := mkB1CurveBlockD_xtK hF₀ hF₁ hF₂ hF₃ 7 (by b1_om) (v₁ - v₂) (-1) 1 (by b1_om) 0 1
    (C_k := (((2 : K)) / (c₂))) (A_k := (1 : K)) (div_ne_zero ((by norm_num : (2 : K) ≠ 0)) (hc2)) (by norm_num : (1 : K) ≠ 0) (.XR) (.XL) hcM1.1 hcM1.2.1
    (v₁ - v₂) 0 _ _ (by b1_om) (by b1_om) hcM1.2.2.1 hcM1.2.2.2
  have hcM2 := c3a_eq21_M2_cond v₁ v₂ v₃ hc1 hc2 hs hv1 hv2 hv3 hv_nz1 hs_nz1 hs_nz2
  have hM2 := mkB1CurveBlockD_xtK hF₀ hF₁ hF₂ hF₃ 7 (by b1_om) (v₁ - v₂) (-1) 1 (by b1_om) 0 1
    (C_k := (((1 : K)) / (c₂))) (A_k := (2 : K)) (div_ne_zero ((by norm_num : (1 : K) ≠ 0)) (hc2)) (by norm_num : (2 : K) ≠ 0) (.XR) (.XL) hcM2.1 hcM2.2.1
    (v₁ - v₂) 0 _ _ (by b1_om) (by b1_om) hcM2.2.2.1 hcM2.2.2.2
  have hcM3 := c3a_eq21_M3_cond v₁ v₂ v₃ hc1 hc2 hs hv1 hv2 hv3 hv_nz1 hs_nz1 hs_nz2
  have hM3 := mkB1CurveBlockD_xtK hF₀ hF₁ hF₂ hF₃ 7 (by b1_om) (v₁ - v₂) (-1) 1 (by b1_om) 0 1
    (C_k := (((3 : K)) / (c₂))) (A_k := (1 : K)) (div_ne_zero ((by norm_num : (3 : K) ≠ 0)) (hc2)) (by norm_num : (1 : K) ≠ 0) (.XR) (.XL) hcM3.1 hcM3.2.1
    (v₁ - v₂) 0 _ _ (by b1_om) (by b1_om) hcM3.2.2.1 hcM3.2.2.2
  have hcM4 := c3a_eq21_M4_cond v₁ v₂ v₃ hc1 hc2 hs hv1 hv2 hv3 hv_nz1 hs_nz1 hs_nz2
  have hM4 := mkB1CurveBlockD_xtK hF₀ hF₁ hF₂ hF₃ 7 (by b1_om) (v₁ - v₂) (-1) 1 (by b1_om) 0 1
    (C_k := ((s) / (c₂))) (A_k := (3 : K)) (div_ne_zero (hs) (hc2)) (by norm_num : (3 : K) ≠ 0) (.XR) (.XL) hcM4.1 hcM4.2.1
    (v₁ - v₂) 0 _ _ (by b1_om) (by b1_om) hcM4.2.2.1 hcM4.2.2.2
  have hcM5 := c3a_eq21_M5_cond v₁ v₂ v₃ hc1 hc2 hs hv1 hv2 hv3 hv_nz1 hs_nz1 hs_nz2
  have hM5 := mkB1CurveBlockD_xtK hF₀ hF₁ hF₂ hF₃ 7 (by b1_om) (v₁ - v₂) (-1) 1 (by b1_om) 0 1
    (C_k := (((2 : K)) / (c₂))) (A_k := (3 : K)) (div_ne_zero ((by norm_num : (2 : K) ≠ 0)) (hc2)) (by norm_num : (3 : K) ≠ 0) (.XR) (.XL) hcM5.1 hcM5.2.1
    (v₁ - v₂) 0 _ _ (by b1_om) (by b1_om) hcM5.2.2.1 hcM5.2.2.2
  have hL0 := b1_step_ord_xt_staged hF₀ hF₁ hF₂ hF₃ hM0.2.2 hM1.2.2 hM2.2.2 _ _ _ _ _ (c3a_eq21_L0_cond v₁ v₂ v₃ hc1 hc2 hs hv1 hv2 hv3 hv_nz1 hs_nz1 hs_nz2)
  have hL1 := b1_step_ord_xt_staged hF₀ hF₁ hF₂ hF₃ hL0.2.1 hM3.2.2 hM4.2.2 _ _ _ _ _ (c3a_eq21_L1_cond v₁ v₂ v₃ hc1 hc2 hs hv1 hv2 hv3 hv_nz1 hs_nz1 hs_nz2)
  have hL2 := b1_step_ord_xt_staged hF₀ hF₁ hF₂ hF₃ hL0.2.2.1 hL1.2.2.1 hM5.2.2 _ _ _ _ _ (c3a_eq21_L2_cond v₁ v₂ v₃ hc1 hc2 hs hv1 hv2 hv3 hv_nz1 hs_nz1 hs_nz2)
  have hL3 := b1_step_ord_xt_staged hF₀ hF₁ hF₂ hF₃ hL0.2.2.2 hL1.2.2.2 hL2.2.2.2 _ _ _ _ _ (c3a_eq21_L3_cond v₁ v₂ v₃ hc1 hc2 hs hv1 hv2 hv3 hv_nz1 hs_nz1 hs_nz2)
  have hR0 := b1_step_ord_xt_staged hF₀ hF₁ hF₂ hF₃ hM2.2.2 hM4.2.2 hM5.2.2 _ _ _ _ _ (c3a_eq21_R0_cond v₁ v₂ v₃ hc1 hc2 hs hv1 hv2 hv3 hv_nz1 hs_nz1 hs_nz2)
  have hR1 := b1_step_ord_xt_staged hF₀ hF₁ hF₂ hF₃ hM1.2.2 hM3.2.2 hR0.2.2.2 _ _ _ _ _ (c3a_eq21_R1_cond v₁ v₂ v₃ hc1 hc2 hs hv1 hv2 hv3 hv_nz1 hs_nz1 hs_nz2)
  have hR2 := b1_step_ord_xt_staged hF₀ hF₁ hF₂ hF₃ hM0.2.2 hR1.2.2.1 hR0.2.2.1 _ _ _ _ _ (c3a_eq21_R2_cond v₁ v₂ v₃ hc1 hc2 hs hv1 hv2 hv3 hv_nz1 hs_nz1 hs_nz2)
  have hR3 := b1_step_ord_xt_staged hF₀ hF₁ hF₂ hF₃ hR2.2.1 hR1.2.1 hR0.2.1 _ _ _ _ _ (c3a_eq21_R3_cond v₁ v₂ v₃ hc1 hc2 hs hv1 hv2 hv3 hv_nz1 hs_nz1 hs_nz2)
  refine finish_xt_chamber ⟨hM0.1, hM0.2.1⟩ ⟨hM1.1, hM1.2.1⟩ ⟨hM2.1, hM2.2.1⟩
    ⟨hM3.1, hM3.2.1⟩ ⟨hM4.1, hM4.2.1⟩ ⟨hM5.1, hM5.2.1⟩
    hL0.1 hL1.1 hL2.1 hL3.1 hR0.1 hR1.1 hR2.1 hR3.1 4 1 0 ?_
  simp only [leftPath, rightPath, step₁₂₃, step₁₂₄, step₁₃₄, step₂₃₄, onTriple, readTriple,
    Function.update_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Fin.isValue, Fin.reduceEq, ↓reduceIte]
  exact pgl2_of_jet_neK hL3.2.2.1 hR2.2.2.2 1 0 (.TE 0) (by b1_om) (by
    clear hM0 hM1 hM2 hM3 hM4 hM5 hL0 hL1 hL2 hL3 hR0 hR1 hR2 hR3 hcM0 hcM1 hcM2 hcM3 hcM4 hcM5
    try generalize h__d1 : ((v₁ : K) - (1 : K)) = d__1 at *
    try generalize h__d2 : (((3 : K) * c₂ * (v₁ : K)) - ((3 : K) * c₂) + ((4 : K) * (s * s))) = d__2 at *
    try generalize h__d3 : (((4 : K) * s) + (5 : K)) = d__3 at *
    exact ⟨by b1_om, by b1_om, by b1_zto, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (3 : K) ≠ 0)) hv_nz1) hc1) (mul_ne_zero (mul_ne_zero ((by norm_num : (2 : K) ≠ 0)) hc2) hs))⟩)

set_option linter.unusedVariables false in
private theorem c3a_deep_eq_M0_cond {K : Type u} [Field K] [CharZero K]
    (v₁ v₂ v₃ : ℤ) {c₁ c₂ : K}
    (hc1 : c₁ ≠ 0) (hc2 : c₂ ≠ 0)
    (hv1 : v₁ ≤ -2)
    (hv2 : v₂ = 2 * v₁ - 2)
    (hv3 : v₃ = 0)
    (hv_nz1 : ((v₁ : K) - (2 : K)) ≠ 0) :
    XTCondQ (.XR) 0 ((2 * v₁ - 2) * 2 + (-v₂ + 2)) ⟨5, 0, [1]⟩ ⟨5, 0, [c₂ * ((((1 : K)) / (c₂)))]⟩ ∧
    XTCondQ (.XL) (match (.XR : XTMode) with | .XL => 0 | .XR => (2 * v₁ - 2) * 2 + (-v₂ + 2) | .XE _ => 0) ((0) * 2 + (-2 * v₁ + v₂))
      (xtAddJ (.XR) ⟨5, 0, [1]⟩ ⟨5, 0, [c₂ * ((((1 : K)) / (c₂)))]⟩) ⟨5, 1, [(1 : K)]⟩ ∧
    JPDivOK ⟨5, 0, [-(c₁ * ((((1 : K)) / (c₂))))]⟩ (xtAddJ (.XL) (xtAddJ (.XR) ⟨5, 0, [1]⟩ ⟨5, 0, [c₂ * ((((1 : K)) / (c₂)))]⟩) ⟨5, 1, [(1 : K)]⟩) ⟨3, 0, [(((-c₁)) / (c₂))]⟩ ∧
    JPDivOK (jpMul ⟨5, 1, [(1 : K)]⟩ ⟨3, 0, [(((-c₁)) / (c₂))]⟩) ⟨5, 0, [(((1 : K)) / (c₂))]⟩ ⟨3, 1, [(-c₁)]⟩ := by
  try generalize h__d1 : ((v₁ : K) - (2 : K)) = d__1 at *
  refine ⟨(by b1_om), (by b1_om),
    ⟨by b1_om, by b1_nz_goal (by norm_num : (1 : K) ≠ 0), by b1_om, by b1_om, by b1_eq⟩,
    ⟨by b1_om, by b1_nz_goal (div_ne_zero ((by norm_num : (1 : K) ≠ 0)) (hc2)), by b1_om, by b1_om, by b1_eq⟩⟩

set_option linter.unusedVariables false in
private theorem c3a_deep_eq_M1_cond {K : Type u} [Field K] [CharZero K]
    (v₁ v₂ v₃ : ℤ) {c₁ c₂ : K}
    (hc1 : c₁ ≠ 0) (hc2 : c₂ ≠ 0)
    (hv1 : v₁ ≤ -2)
    (hv2 : v₂ = 2 * v₁ - 2)
    (hv3 : v₃ = 0)
    (hv_nz1 : ((v₁ : K) - (2 : K)) ≠ 0) :
    XTCondQ (.XR) 0 ((2 * v₁ - 2) * 2 + (-v₂ + 2)) ⟨5, 0, [1]⟩ ⟨5, 0, [c₂ * ((((2 : K)) / (c₂)))]⟩ ∧
    XTCondQ (.XL) (match (.XR : XTMode) with | .XL => 0 | .XR => (2 * v₁ - 2) * 2 + (-v₂ + 2) | .XE _ => 0) ((0) * 2 + (-2 * v₁ + v₂))
      (xtAddJ (.XR) ⟨5, 0, [1]⟩ ⟨5, 0, [c₂ * ((((2 : K)) / (c₂)))]⟩) ⟨5, 1, [(1 : K)]⟩ ∧
    JPDivOK ⟨5, 0, [-(c₁ * ((((2 : K)) / (c₂))))]⟩ (xtAddJ (.XL) (xtAddJ (.XR) ⟨5, 0, [1]⟩ ⟨5, 0, [c₂ * ((((2 : K)) / (c₂)))]⟩) ⟨5, 1, [(1 : K)]⟩) ⟨3, 0, [(((-c₁)) / (c₂))]⟩ ∧
    JPDivOK (jpMul ⟨5, 1, [(1 : K)]⟩ ⟨3, 0, [(((-c₁)) / (c₂))]⟩) ⟨5, 0, [(((2 : K)) / (c₂))]⟩ ⟨3, 1, [(((-c₁)) / ((2 : K)))]⟩ := by
  try generalize h__d1 : ((v₁ : K) - (2 : K)) = d__1 at *
  refine ⟨(by b1_om), (by b1_om),
    ⟨by b1_om, by b1_nz_goal (by norm_num : (2 : K) ≠ 0), by b1_om, by b1_om, by b1_eq⟩,
    ⟨by b1_om, by b1_nz_goal (div_ne_zero ((by norm_num : (2 : K) ≠ 0)) (hc2)), by b1_om, by b1_om, by b1_eq⟩⟩

set_option linter.unusedVariables false in
private theorem c3a_deep_eq_M2_cond {K : Type u} [Field K] [CharZero K]
    (v₁ v₂ v₃ : ℤ) {c₁ c₂ : K}
    (hc1 : c₁ ≠ 0) (hc2 : c₂ ≠ 0)
    (hv1 : v₁ ≤ -2)
    (hv2 : v₂ = 2 * v₁ - 2)
    (hv3 : v₃ = 0)
    (hv_nz1 : ((v₁ : K) - (2 : K)) ≠ 0) :
    XTCondQ (.XR) 0 ((2 * v₁ - 2) * 2 + (-v₂ + 2)) ⟨5, 0, [1]⟩ ⟨5, 0, [c₂ * ((((1 : K)) / (c₂)))]⟩ ∧
    XTCondQ (.XL) (match (.XR : XTMode) with | .XL => 0 | .XR => (2 * v₁ - 2) * 2 + (-v₂ + 2) | .XE _ => 0) ((0) * 2 + (-2 * v₁ + v₂))
      (xtAddJ (.XR) ⟨5, 0, [1]⟩ ⟨5, 0, [c₂ * ((((1 : K)) / (c₂)))]⟩) ⟨5, 1, [(2 : K)]⟩ ∧
    JPDivOK ⟨5, 0, [-(c₁ * ((((1 : K)) / (c₂))))]⟩ (xtAddJ (.XL) (xtAddJ (.XR) ⟨5, 0, [1]⟩ ⟨5, 0, [c₂ * ((((1 : K)) / (c₂)))]⟩) ⟨5, 1, [(2 : K)]⟩) ⟨3, 0, [(((-c₁)) / (c₂))]⟩ ∧
    JPDivOK (jpMul ⟨5, 1, [(2 : K)]⟩ ⟨3, 0, [(((-c₁)) / (c₂))]⟩) ⟨5, 0, [(((1 : K)) / (c₂))]⟩ ⟨3, 1, [(-(2 : K) * c₁)]⟩ := by
  try generalize h__d1 : ((v₁ : K) - (2 : K)) = d__1 at *
  refine ⟨(by b1_om), (by b1_om),
    ⟨by b1_om, by b1_nz_goal (by norm_num : (1 : K) ≠ 0), by b1_om, by b1_om, by b1_eq⟩,
    ⟨by b1_om, by b1_nz_goal (div_ne_zero ((by norm_num : (1 : K) ≠ 0)) (hc2)), by b1_om, by b1_om, by b1_eq⟩⟩

set_option linter.unusedVariables false in
private theorem c3a_deep_eq_M3_cond {K : Type u} [Field K] [CharZero K]
    (v₁ v₂ v₃ : ℤ) {c₁ c₂ : K}
    (hc1 : c₁ ≠ 0) (hc2 : c₂ ≠ 0)
    (hv1 : v₁ ≤ -2)
    (hv2 : v₂ = 2 * v₁ - 2)
    (hv3 : v₃ = 0)
    (hv_nz1 : ((v₁ : K) - (2 : K)) ≠ 0) :
    XTCondQ (.XR) 0 ((2 * v₁ - 2) * 2 + (-v₂ + 2)) ⟨5, 0, [1]⟩ ⟨5, 0, [c₂ * ((((3 : K)) / (c₂)))]⟩ ∧
    XTCondQ (.XL) (match (.XR : XTMode) with | .XL => 0 | .XR => (2 * v₁ - 2) * 2 + (-v₂ + 2) | .XE _ => 0) ((0) * 2 + (-2 * v₁ + v₂))
      (xtAddJ (.XR) ⟨5, 0, [1]⟩ ⟨5, 0, [c₂ * ((((3 : K)) / (c₂)))]⟩) ⟨5, 1, [(1 : K)]⟩ ∧
    JPDivOK ⟨5, 0, [-(c₁ * ((((3 : K)) / (c₂))))]⟩ (xtAddJ (.XL) (xtAddJ (.XR) ⟨5, 0, [1]⟩ ⟨5, 0, [c₂ * ((((3 : K)) / (c₂)))]⟩) ⟨5, 1, [(1 : K)]⟩) ⟨3, 0, [(((-c₁)) / (c₂))]⟩ ∧
    JPDivOK (jpMul ⟨5, 1, [(1 : K)]⟩ ⟨3, 0, [(((-c₁)) / (c₂))]⟩) ⟨5, 0, [(((3 : K)) / (c₂))]⟩ ⟨3, 1, [(((-c₁)) / ((3 : K)))]⟩ := by
  try generalize h__d1 : ((v₁ : K) - (2 : K)) = d__1 at *
  refine ⟨(by b1_om), (by b1_om),
    ⟨by b1_om, by b1_nz_goal (by norm_num : (3 : K) ≠ 0), by b1_om, by b1_om, by b1_eq⟩,
    ⟨by b1_om, by b1_nz_goal (div_ne_zero ((by norm_num : (3 : K) ≠ 0)) (hc2)), by b1_om, by b1_om, by b1_eq⟩⟩

set_option linter.unusedVariables false in
private theorem c3a_deep_eq_M4_cond {K : Type u} [Field K] [CharZero K]
    (v₁ v₂ v₃ : ℤ) {c₁ c₂ : K}
    (hc1 : c₁ ≠ 0) (hc2 : c₂ ≠ 0)
    (hv1 : v₁ ≤ -2)
    (hv2 : v₂ = 2 * v₁ - 2)
    (hv3 : v₃ = 0)
    (hv_nz1 : ((v₁ : K) - (2 : K)) ≠ 0) :
    XTCondQ (.XR) 0 ((2 * v₁ - 2) * 2 + (-v₂ + 2)) ⟨5, 0, [1]⟩ ⟨5, 0, [c₂ * ((((1 : K)) / (c₂)))]⟩ ∧
    XTCondQ (.XL) (match (.XR : XTMode) with | .XL => 0 | .XR => (2 * v₁ - 2) * 2 + (-v₂ + 2) | .XE _ => 0) ((0) * 2 + (-2 * v₁ + v₂))
      (xtAddJ (.XR) ⟨5, 0, [1]⟩ ⟨5, 0, [c₂ * ((((1 : K)) / (c₂)))]⟩) ⟨5, 1, [(3 : K)]⟩ ∧
    JPDivOK ⟨5, 0, [-(c₁ * ((((1 : K)) / (c₂))))]⟩ (xtAddJ (.XL) (xtAddJ (.XR) ⟨5, 0, [1]⟩ ⟨5, 0, [c₂ * ((((1 : K)) / (c₂)))]⟩) ⟨5, 1, [(3 : K)]⟩) ⟨3, 0, [(((-c₁)) / (c₂))]⟩ ∧
    JPDivOK (jpMul ⟨5, 1, [(3 : K)]⟩ ⟨3, 0, [(((-c₁)) / (c₂))]⟩) ⟨5, 0, [(((1 : K)) / (c₂))]⟩ ⟨3, 1, [(-(3 : K) * c₁)]⟩ := by
  try generalize h__d1 : ((v₁ : K) - (2 : K)) = d__1 at *
  refine ⟨(by b1_om), (by b1_om),
    ⟨by b1_om, by b1_nz_goal (by norm_num : (1 : K) ≠ 0), by b1_om, by b1_om, by b1_eq⟩,
    ⟨by b1_om, by b1_nz_goal (div_ne_zero ((by norm_num : (1 : K) ≠ 0)) (hc2)), by b1_om, by b1_om, by b1_eq⟩⟩

set_option linter.unusedVariables false in
private theorem c3a_deep_eq_M5_cond {K : Type u} [Field K] [CharZero K]
    (v₁ v₂ v₃ : ℤ) {c₁ c₂ : K}
    (hc1 : c₁ ≠ 0) (hc2 : c₂ ≠ 0)
    (hv1 : v₁ ≤ -2)
    (hv2 : v₂ = 2 * v₁ - 2)
    (hv3 : v₃ = 0)
    (hv_nz1 : ((v₁ : K) - (2 : K)) ≠ 0) :
    XTCondQ (.XR) 0 ((2 * v₁ - 2) * 2 + (-v₂ + 2)) ⟨5, 0, [1]⟩ ⟨5, 0, [c₂ * ((((2 : K)) / (c₂)))]⟩ ∧
    XTCondQ (.XL) (match (.XR : XTMode) with | .XL => 0 | .XR => (2 * v₁ - 2) * 2 + (-v₂ + 2) | .XE _ => 0) ((0) * 2 + (-2 * v₁ + v₂))
      (xtAddJ (.XR) ⟨5, 0, [1]⟩ ⟨5, 0, [c₂ * ((((2 : K)) / (c₂)))]⟩) ⟨5, 1, [(3 : K)]⟩ ∧
    JPDivOK ⟨5, 0, [-(c₁ * ((((2 : K)) / (c₂))))]⟩ (xtAddJ (.XL) (xtAddJ (.XR) ⟨5, 0, [1]⟩ ⟨5, 0, [c₂ * ((((2 : K)) / (c₂)))]⟩) ⟨5, 1, [(3 : K)]⟩) ⟨3, 0, [(((-c₁)) / (c₂))]⟩ ∧
    JPDivOK (jpMul ⟨5, 1, [(3 : K)]⟩ ⟨3, 0, [(((-c₁)) / (c₂))]⟩) ⟨5, 0, [(((2 : K)) / (c₂))]⟩ ⟨3, 1, [(((-(3 : K) * c₁)) / ((2 : K)))]⟩ := by
  try generalize h__d1 : ((v₁ : K) - (2 : K)) = d__1 at *
  refine ⟨(by b1_om), (by b1_om),
    ⟨by b1_om, by b1_nz_goal (by norm_num : (2 : K) ≠ 0), by b1_om, by b1_om, by b1_eq⟩,
    ⟨by b1_om, by b1_nz_goal (div_ne_zero ((by norm_num : (2 : K) ≠ 0)) (hc2)), by b1_om, by b1_om, by b1_eq⟩⟩

set_option linter.unusedVariables false in
set_option maxHeartbeats 1200000 in
private theorem c3a_deep_eq_L0_cond {K : Type u} [Field K] [CharZero K]
    (v₁ v₂ v₃ : ℤ) {c₁ c₂ : K}
    (hc1 : c₁ ≠ 0) (hc2 : c₂ ≠ 0)
    (hv1 : v₁ ≤ -2)
    (hv2 : v₂ = 2 * v₁ - 2)
    (hv3 : v₃ = 0)
    (hv_nz1 : ((v₁ : K) - (2 : K)) ≠ 0) :
    B1StepStgCond ⟨.XE (.TL), .XR, .XE (.TL), .XL, .XL, .XE (.TR), .XL, .XL, .XL, .XR, .XL, .XR, .XR, .XR, .XR, .XL⟩ (v₁) (2 * v₁ - 2) (0) c₁ c₂
      ⟨(-2 * v₁ + v₂), 0, (-v₂ + 2), (2 * v₁ - 2 * v₂)⟩ ⟨(-2 * v₁ + v₂), 0, (-v₂ + 2), (2 * v₁ - 2 * v₂)⟩ ⟨(-2 * v₁ + v₂), 0, (-v₂ + 2), (2 * v₁ - 2 * v₂)⟩
      ⟨⟨5, 1, [(1 : K)]⟩, ⟨3, 1, [(-c₁)]⟩, ⟨5, 0, [(((1 : K)) / (c₂))]⟩, ⟨3, 0, [(((-c₁)) / (c₂))]⟩⟩
      ⟨⟨5, 1, [(1 : K)]⟩, ⟨3, 1, [(((-c₁)) / ((2 : K)))]⟩, ⟨5, 0, [(((2 : K)) / (c₂))]⟩, ⟨3, 0, [(((-c₁)) / (c₂))]⟩⟩
      ⟨⟨5, 1, [(2 : K)]⟩, ⟨3, 1, [(-(2 : K) * c₁)]⟩, ⟨5, 0, [(((1 : K)) / (c₂))]⟩, ⟨3, 0, [(((-c₁)) / (c₂))]⟩⟩
      ⟨(-4 * v₁ + 2 * v₂), 0, (-2 * v₁ + 2), (2 * v₁ - 2 * v₂)⟩ ⟨0, 2 * v₁, (-2 * v₂ + 2), (2 * v₁ - 2 * v₂)⟩ ⟨(-2 * v₁ + v₂), 0, (-v₂ + 2), (2 * v₁ - 2 * v₂)⟩
      ⟨⟨3, 1, [(((-c₁)) / (c₂))]⟩,
       ⟨3, 1, [(((-c₁)) / (c₂))]⟩,
       ⟨3, 1, [(((-(2 : K) * c₁)) / (c₂))]⟩,
       ⟨3, 2, [(1 : K)]⟩,
       ⟨3, 1, [(((2 : K)) / (c₂)), (((-(4 : K) * c₁)) / (c₂))]⟩,
       ⟨3, 1, [(((-(2 : K) * c₁)) / (c₂ * c₂))]⟩,
       ⟨3, 0, [(((-c₁)) / (c₂ * c₂)), ((((2 : K) * c₁ * c₁)) / (c₂ * c₂))]⟩,
       ⟨3, 0, [(((c₁ * c₁)) / (c₂ * c₂))]⟩,
       ⟨3, 3, [(((-(2 : K) * c₁)) / (c₂))]⟩,
       ⟨3, 1, [(((-(2 : K) * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂))]⟩,
       ⟨3, 2, [(((-c₁ * c₁ * c₁)) / (c₂ * c₂))]⟩,
       ⟨3, 3, [((((2 : K) * c₁ * c₁)) / (c₂))]⟩,
       ⟨3, 2, [(((-c₁ * c₁)) / (c₂)), (((-(2 : K) * c₁ * c₁ * c₁)) / (c₂))]⟩,
       ⟨3, 3, [(((-(2 : K) * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂))]⟩,
       ⟨3, 2, [(-c₁)]⟩,
       ⟨3, 1, [(((-(2 : K) * c₁)) / (c₂))]⟩,
       ⟨3, -1, [(((-c₂ * c₂)) / ((2 : K) * c₁)), (-c₂ * c₂)]⟩,
       ⟨3, 0, [(-c₁)]⟩,
       ⟨3, 0, [(1 : K), (-(2 : K) * c₁)]⟩,
       ⟨3, 0, [(1 : K), ((2 : K) * c₁)]⟩,
       ⟨3, 0, [(1 : K), (-(2 : K) * c₁)]⟩,
       ⟨3, 0, [c₁, (-(2 : K) * (v₁ : K) * c₁ * c₁), ((2 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ - (2 : K) * (v₁ : K) * c₁ * c₁ * c₁)]⟩,
       ⟨3, 0, [c₂, (-(4 : K) * (v₁ : K) * c₁ * c₂ + (4 : K) * c₁ * c₂), ((8 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₂ - (20 : K) * (v₁ : K) * c₁ * c₁ * c₂ + (12 : K) * c₁ * c₁ * c₂)]⟩,
       ⟨1, 0, [(1 : K)]⟩,
       ⟨1, 0, [c₁]⟩,
       ⟨1, 0, [c₂]⟩,
       ⟨3, 0, [(1 : K)]⟩,
       ⟨3, 0, [c₁, (-(2 : K) * (v₁ : K) * c₁ * c₁), ((2 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ - (2 : K) * (v₁ : K) * c₁ * c₁ * c₁)]⟩,
       ⟨3, 0, [c₂, (-(4 : K) * (v₁ : K) * c₁ * c₂ + (4 : K) * c₁ * c₂), ((8 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₂ - (20 : K) * (v₁ : K) * c₁ * c₁ * c₂ + (12 : K) * c₁ * c₁ * c₂)]⟩,
       ⟨1, 0, [(1 : K)]⟩,
       ⟨3, 1, [((((2 : K) * c₁)) / (c₂)), (((-(4 : K) * (v₁ : K) * c₁ * c₁ - (4 : K) * c₁ * c₁)) / (c₂)), ((((4 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ + (4 : K) * (v₁ : K) * c₁ * c₁ * c₁)) / (c₂))]⟩,
       ⟨3, 1, [(2 : K), (-(8 : K) * (v₁ : K) * c₁ + (4 : K) * c₁), ((16 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ - (24 : K) * (v₁ : K) * c₁ * c₁ + (8 : K) * c₁ * c₁)]⟩,
       ⟨3, 2, [((((4 : K) * c₁)) / (c₂)), (((-(16 : K) * (v₁ : K) * c₁ * c₁ + (8 : K) * c₁ * c₁)) / (c₂)), ((((32 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ - (48 : K) * (v₁ : K) * c₁ * c₁ * c₁ + (16 : K) * c₁ * c₁ * c₁)) / (c₂))]⟩,
       ⟨1, 1, [(((-(2 : K) * c₁ * c₁)) / (c₂ * c₂))]⟩,
       ⟨3, 0, [(1 : K)]⟩,
       ⟨1, 0, [(((c₁ * c₁)) / (c₂ * c₂))]⟩,
       ⟨3, 0, [(((-c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂)), ((((4 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ - (2 : K) * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂)), (((-(8 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (12 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (4 : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂))]⟩,
       ⟨3, 0, [(((-c₁ * c₁)) / (c₂ * c₂)), ((((2 : K) * (v₁ : K) * c₁ * c₁ * c₁ + (2 : K) * c₁ * c₁ * c₁)) / (c₂ * c₂)), (((-(2 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ - (2 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂))]⟩,
       ⟨3, 0, [(((c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂)), (((-(4 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ + (2 : K) * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂)), ((((8 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (12 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (4 : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂))]⟩,
       ⟨3, 1, [(((-(2 : K) * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂ * c₂)), ((((12 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂ * c₂)), (((-(36 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (12 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨3, 1, [(((-(2 : K) * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂ * c₂)), ((((12 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂ * c₂)), (((-(36 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (12 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨3, 2, [((((4 : K) * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂ * c₂)), (((-(32 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (16 : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂ * c₂)), ((((128 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (160 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (48 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨3, 1, [(((-(2 : K) * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂)), ((((8 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ + (8 : K) * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂)), (((-(16 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (24 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (8 : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂))]⟩,
       ⟨3, 1, [(((-(2 : K) * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂)), ((((8 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ + (8 : K) * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂)), (((-(16 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (24 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (8 : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂))]⟩,
       ⟨3, 0, [(-(1 : K))]⟩,
       ⟨3, 1, [(2 : K), (-(4 : K) * (v₁ : K) * c₁ + (8 : K) * c₁), ((4 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ - (20 : K) * (v₁ : K) * c₁ * c₁ + (24 : K) * c₁ * c₁)]⟩,
       ⟨3, 0, [(((-c₂)) / (c₁)), (-(2 : K) * (v₁ : K) * c₂ + (4 : K) * c₂), (-(2 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₂ + (6 : K) * (v₁ : K) * c₁ * c₂ - (4 : K) * c₁ * c₂)]⟩,
       ⟨3, 0, [(-(1 : K))]⟩,
       ⟨3, -1, [(((1 : K)) / ((2 : K))), ((v₁ : K) * c₁ - (2 : K) * c₁), ((v₁ : K) * (v₁ : K) * c₁ * c₁ - (3 : K) * (v₁ : K) * c₁ * c₁ + (2 : K) * c₁ * c₁)]⟩,
       ⟨3, 0, [(((-c₁)) / (c₂)), ((((2 : K) * (v₁ : K) * c₁ * c₁ - (4 : K) * c₁ * c₁)) / (c₂)), (((-(2 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ + (10 : K) * (v₁ : K) * c₁ * c₁ * c₁ - (12 : K) * c₁ * c₁ * c₁)) / (c₂))]⟩,
       ⟨⟨3, 2, [(-(1 : K))]⟩, ⟨3, 1, [(((-c₁)) / ((2 : K))), (-(v₁ : K) * c₁ * c₁ + (2 : K) * c₁ * c₁), (-(v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ + (3 : K) * (v₁ : K) * c₁ * c₁ * c₁ - (2 : K) * c₁ * c₁ * c₁)]⟩, ⟨3, 1, [(((-(2 : K))) / (c₂)), ((((4 : K) * c₁)) / (c₂))]⟩, ⟨3, 0, [(((-c₁)) / (c₂)), (((-(2 : K) * (v₁ : K) * c₁ * c₁ + (4 : K) * c₁ * c₁)) / (c₂)), (((-(2 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ + (6 : K) * (v₁ : K) * c₁ * c₁ * c₁ - (4 : K) * c₁ * c₁ * c₁)) / (c₂))]⟩⟩,
       ⟨⟨3, 0, [(-(1 : K))]⟩, ⟨3, -1, [(((-c₂)) / ((2 : K))), ((v₁ : K) * c₁ * c₂ - (3 : K) * c₁ * c₂), (-(v₁ : K) * (v₁ : K) * c₁ * c₁ * c₂ + (7 : K) * (v₁ : K) * c₁ * c₁ * c₂ - (10 : K) * c₁ * c₁ * c₂)]⟩, ⟨3, 1, [(((-(2 : K) * c₁)) / (c₂ * c₂))]⟩, ⟨3, 0, [(((-c₁)) / (c₂)), ((((2 : K) * (v₁ : K) * c₁ * c₁ - (4 : K) * c₁ * c₁)) / (c₂)), (((-(2 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ + (10 : K) * (v₁ : K) * c₁ * c₁ * c₁ - (12 : K) * c₁ * c₁ * c₁)) / (c₂))]⟩⟩,
       ⟨⟨1, 1, [(2 : K)]⟩, ⟨1, 1, [(-(2 : K) * c₁)]⟩, ⟨1, 0, [(((1 : K)) / (c₂))]⟩, ⟨1, 0, [(((-c₁)) / (c₂))]⟩⟩⟩ := by
  dsimp (config := { zeta := true, beta := true, iota := true, proj := true }) only [B1StepStgCond]
  try generalize h__d1 : ((v₁ : K) - (2 : K)) = d__1 at *
  refine ⟨⟨by omega, by omega, by omega, by omega, by omega, by omega,
      by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
      by omega, by omega, by omega, by omega⟩,
     ⟨by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero ((by norm_num : (2 : K) ≠ 0)) (hc2))⟩, by b1_jp,
      (by b1_om), by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero ((by norm_num : (-1 : K) ≠ 0)) hc1) (mul_ne_zero (hc2) hc2))⟩, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-1 : K) ≠ 0)) hc1) hc1) (hc2))⟩, by b1_jp,
      (by b1_om), by b1_jp⟩,
     ⟨⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-2 : K) ≠ 0)) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-2 : K) ≠ 0)) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-2 : K) ≠ 0)) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero ((by norm_num : (-2 : K) ≠ 0)) hc1) (hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero ((by norm_num : (-2 : K) ≠ 0)) hc1) (hc2)), by b1_om, by b1_om, by b1_eq⟩,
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
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp⟩,
     ⟨⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (2 : K) ≠ 0)) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (2 : K) ≠ 0)) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (2 : K) ≠ 0)) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (by norm_num : (-1 : K) ≠ 0), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (by norm_num : (2 : K) ≠ 0), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero ((by norm_num : (-1 : K) ≠ 0)) hc2) (hc1)), by b1_om, by b1_om, by b1_eq⟩,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp⟩⟩

set_option linter.unusedVariables false in
set_option maxHeartbeats 1200000 in
private theorem c3a_deep_eq_L1_cond {K : Type u} [Field K] [CharZero K]
    (v₁ v₂ v₃ : ℤ) {c₁ c₂ : K}
    (hc1 : c₁ ≠ 0) (hc2 : c₂ ≠ 0)
    (hv1 : v₁ ≤ -2)
    (hv2 : v₂ = 2 * v₁ - 2)
    (hv3 : v₃ = 0)
    (hv_nz1 : ((v₁ : K) - (2 : K)) ≠ 0) :
    B1StepStgCond ⟨.XE (.TL), .XR, .XE (.TL), .XL, .XL, .XE (.TR), .XL, .XL, .XE (.TL), .XR, .XE (.TL), .XR, .XR, .XR, .XR, .XL⟩ (v₁) (2 * v₁ - 2) (0) c₁ c₂
      ⟨(-4 * v₁ + 2 * v₂), 0, (-2 * v₁ + 2), (2 * v₁ - 2 * v₂)⟩ ⟨(-2 * v₁ + v₂), 0, (-v₂ + 2), (2 * v₁ - 2 * v₂)⟩ ⟨(-2 * v₁ + v₂), 0, (-v₂ + 2), (2 * v₁ - 2 * v₂)⟩
      ⟨⟨3, 2, [(-(1 : K))]⟩, ⟨3, 1, [(((-c₁)) / ((2 : K))), (-(v₁ : K) * c₁ * c₁ + (2 : K) * c₁ * c₁), (-(v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ + (3 : K) * (v₁ : K) * c₁ * c₁ * c₁ - (2 : K) * c₁ * c₁ * c₁)]⟩, ⟨3, 1, [(((-(2 : K))) / (c₂)), ((((4 : K) * c₁)) / (c₂))]⟩, ⟨3, 0, [(((-c₁)) / (c₂)), (((-(2 : K) * (v₁ : K) * c₁ * c₁ + (4 : K) * c₁ * c₁)) / (c₂)), (((-(2 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ + (6 : K) * (v₁ : K) * c₁ * c₁ * c₁ - (4 : K) * c₁ * c₁ * c₁)) / (c₂))]⟩⟩
      ⟨⟨5, 1, [(1 : K)]⟩, ⟨3, 1, [(((-c₁)) / ((3 : K)))]⟩, ⟨5, 0, [(((3 : K)) / (c₂))]⟩, ⟨3, 0, [(((-c₁)) / (c₂))]⟩⟩
      ⟨⟨5, 1, [(3 : K)]⟩, ⟨3, 1, [(-(3 : K) * c₁)]⟩, ⟨5, 0, [(((1 : K)) / (c₂))]⟩, ⟨3, 0, [(((-c₁)) / (c₂))]⟩⟩
      ⟨(-6 * v₁ + 3 * v₂), 0, (-4 * v₁ + v₂ + 2), (2 * v₁ - 2 * v₂)⟩ ⟨0, (4 * v₁ - v₂), (-2 * v₁ - v₂ + 2), (2 * v₁ - 2 * v₂)⟩ ⟨(-2 * v₁ + v₂), 0, (-v₂ + 2), (2 * v₁ - 2 * v₂)⟩
      ⟨⟨3, 2, [((c₁) / (c₂)), ((((2 : K) * (v₁ : K) * c₁ * c₁ - (4 : K) * c₁ * c₁)) / (c₂)), ((((2 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ - (6 : K) * (v₁ : K) * c₁ * c₁ * c₁ + (4 : K) * c₁ * c₁ * c₁)) / (c₂))]⟩,
       ⟨3, 1, [(((-c₁)) / (c₂))]⟩,
       ⟨3, 1, [(((-(3 : K) * c₁)) / (c₂))]⟩,
       ⟨3, 3, [(-(1 : K))]⟩,
       ⟨3, 2, [(((-(6 : K))) / (c₂)), ((((21 : K) * c₁)) / (c₂))]⟩,
       ⟨3, 2, [((((3 : K) * c₁)) / (c₂ * c₂))]⟩,
       ⟨3, 0, [(((-c₁)) / (c₂ * c₂)), (((-(4 : K) * (v₁ : K) * c₁ * c₁ + (11 : K) * c₁ * c₁)) / ((2 : K) * c₂ * c₂)), (((-(2 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ + (9 : K) * (v₁ : K) * c₁ * c₁ * c₁ - (10 : K) * c₁ * c₁ * c₁)) / (c₂ * c₂))]⟩,
       ⟨3, 0, [(((c₁ * c₁)) / (c₂ * c₂))]⟩,
       ⟨3, 4, [((((3 : K) * c₁)) / (c₂)), ((((6 : K) * (v₁ : K) * c₁ * c₁ - (12 : K) * c₁ * c₁)) / (c₂)), ((((6 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ - (18 : K) * (v₁ : K) * c₁ * c₁ * c₁ + (12 : K) * c₁ * c₁ * c₁)) / (c₂))]⟩,
       ⟨3, 1, [(((-(3 : K) * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂)), (((-(6 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ + (12 : K) * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂)), (((-(6 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (18 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (12 : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂))]⟩,
       ⟨3, 2, [(((-c₁ * c₁ * c₁)) / ((2 : K) * c₂ * c₂)), (((-(v₁ : K) * c₁ * c₁ * c₁ * c₁ + (2 : K) * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂)), (((-(v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (3 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (2 : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂))]⟩,
       ⟨3, 4, [(((-(3 : K) * c₁ * c₁)) / (c₂))]⟩,
       ⟨3, 2, [(((-c₁ * c₁)) / (c₂)), (((-(4 : K) * (v₁ : K) * c₁ * c₁ * c₁ + (5 : K) * c₁ * c₁ * c₁)) / ((2 : K) * c₂)), (((-(2 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ + (3 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ + (2 : K) * c₁ * c₁ * c₁ * c₁)) / (c₂))]⟩,
       ⟨3, 4, [((((3 : K) * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂)), ((((6 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ - (12 : K) * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂)), ((((6 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (18 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (12 : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂))]⟩,
       ⟨3, 2, [(((-c₁)) / ((2 : K))), (-(v₁ : K) * c₁ * c₁ + (2 : K) * c₁ * c₁), (-(v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ + (3 : K) * (v₁ : K) * c₁ * c₁ * c₁ - (2 : K) * c₁ * c₁ * c₁)]⟩,
       ⟨3, 1, [(((-(3 : K) * c₁)) / (c₂)), (((-(6 : K) * (v₁ : K) * c₁ * c₁ + (12 : K) * c₁ * c₁)) / (c₂)), (((-(6 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ + (18 : K) * (v₁ : K) * c₁ * c₁ * c₁ - (12 : K) * c₁ * c₁ * c₁)) / (c₂))]⟩,
       ⟨3, -2, [(((c₂ * c₂)) / ((3 : K) * c₁)), (((c₂ * c₂)) / ((2 : K)))]⟩,
       ⟨3, 0, [(-c₁), ((2 : K) * (v₁ : K) * c₁ * c₁ - (4 : K) * c₁ * c₁), (-(2 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ + (10 : K) * (v₁ : K) * c₁ * c₁ * c₁ - (12 : K) * c₁ * c₁ * c₁)]⟩,
       ⟨3, 0, [(1 : K), (((-(7 : K) * c₁)) / ((2 : K)))]⟩,
       ⟨3, 0, [(1 : K), ((((3 : K) * c₁)) / ((2 : K)))]⟩,
       ⟨3, 0, [(1 : K), (((-(3 : K) * c₁)) / ((2 : K)))]⟩,
       ⟨3, 0, [c₁, (((-(7 : K) * (v₁ : K) * c₁ * c₁)) / ((2 : K))), ((((49 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ - (49 : K) * (v₁ : K) * c₁ * c₁ * c₁)) / ((8 : K)))]⟩,
       ⟨1, 0, [c₂]⟩,
       ⟨1, 0, [(1 : K)]⟩,
       ⟨1, 0, [c₁]⟩,
       ⟨1, 0, [c₂]⟩,
       ⟨3, 0, [(1 : K)]⟩,
       ⟨3, 0, [c₁, (((-(3 : K) * (v₁ : K) * c₁ * c₁)) / ((2 : K))), ((((9 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ - (9 : K) * (v₁ : K) * c₁ * c₁ * c₁)) / ((8 : K)))]⟩,
       ⟨3, 0, [c₂, (-(3 : K) * (v₁ : K) * c₁ * c₂ + (3 : K) * c₁ * c₂), ((((18 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₂ - (45 : K) * (v₁ : K) * c₁ * c₁ * c₂ + (27 : K) * c₁ * c₁ * c₂)) / ((4 : K)))]⟩,
       ⟨1, 0, [(1 : K)]⟩,
       ⟨3, 2, [(((-(6 : K) * c₁)) / (c₂)), ((((21 : K) * (v₁ : K) * c₁ * c₁ + (21 : K) * c₁ * c₁)) / (c₂)), (((-(147 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ - (147 : K) * (v₁ : K) * c₁ * c₁ * c₁)) / ((4 : K) * c₂))]⟩,
       ⟨1, 2, [(-(6 : K))]⟩,
       ⟨1, 3, [(((-(18 : K) * c₁)) / (c₂))]⟩,
       ⟨1, 2, [((((3 : K) * c₁ * c₁)) / (c₂ * c₂))]⟩,
       ⟨3, 0, [(1 : K), (0 : K), ((((3 : K) * c₁)) / (c₂))]⟩,
       ⟨1, 0, [(((c₁ * c₁)) / (c₂ * c₂))]⟩,
       ⟨3, 0, [(((-c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂)), ((((2 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ + (5 : K) * c₁ * c₁ * c₁ * c₁)) / ((2 : K) * c₂ * c₂ * c₂)), (((-(2 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (9 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - c₁ * c₁ * c₁ * c₁ * c₁)) / ((4 : K) * c₂ * c₂ * c₂))]⟩,
       ⟨3, 0, [(((-c₁ * c₁)) / (c₂ * c₂)), (((-(v₁ : K) * c₁ * c₁ * c₁ + (11 : K) * c₁ * c₁ * c₁)) / ((2 : K) * c₂ * c₂)), (((-(v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ + (15 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ - (80 : K) * c₁ * c₁ * c₁ * c₁)) / ((8 : K) * c₂ * c₂))]⟩,
       ⟨3, 0, [(((c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂)), (((-(2 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ - (5 : K) * c₁ * c₁ * c₁ * c₁)) / ((2 : K) * c₂ * c₂ * c₂)), ((((2 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (9 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + c₁ * c₁ * c₁ * c₁ * c₁)) / ((4 : K) * c₂ * c₂ * c₂))]⟩,
       ⟨3, 2, [((((6 : K) * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂ * c₂)), (((-(27 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (36 : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂ * c₂)), ((((243 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (495 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (216 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / ((4 : K) * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨3, 2, [((((6 : K) * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂ * c₂)), (((-(27 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (36 : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂ * c₂)), ((((243 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (495 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (216 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / ((4 : K) * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 3, [(((-(18 : K) * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨3, 2, [((((6 : K) * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂)), (((-(18 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ - (54 : K) * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂)), ((((54 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (261 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (351 : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / ((2 : K) * c₂ * c₂ * c₂))]⟩,
       ⟨3, 2, [((((6 : K) * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂)), (((-(18 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ - (54 : K) * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂)), ((((54 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (261 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (351 : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / ((2 : K) * c₂ * c₂ * c₂))]⟩,
       ⟨3, 0, [(-(1 : K))]⟩,
       ⟨1, 1, [(3 : K)]⟩,
       ⟨3, 0, [(((-c₂)) / (c₁)), (((-(3 : K) * (v₁ : K) * c₂ + (6 : K) * c₂)) / ((2 : K))), (((-(9 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₂ + (27 : K) * (v₁ : K) * c₁ * c₂ - (18 : K) * c₁ * c₂)) / ((8 : K)))]⟩,
       ⟨1, 0, [(-(1 : K))]⟩,
       ⟨1, -1, [(((1 : K)) / ((3 : K)))]⟩,
       ⟨3, 0, [(((-c₁)) / (c₂)), ((((3 : K) * (v₁ : K) * c₁ * c₁ - (6 : K) * c₁ * c₁)) / ((2 : K) * c₂)), (((-(9 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ + (45 : K) * (v₁ : K) * c₁ * c₁ * c₁ - (54 : K) * c₁ * c₁ * c₁)) / ((8 : K) * c₂))]⟩,
       ⟨⟨1, 3, [(1 : K)]⟩, ⟨1, 1, [(((-c₁)) / ((6 : K)))]⟩, ⟨1, 2, [(((6 : K)) / (c₂))]⟩, ⟨1, 0, [(((-c₁)) / (c₂))]⟩⟩,
       ⟨⟨3, 0, [(-(1 : K))]⟩, ⟨3, -2, [((c₂) / ((3 : K))), (((-(v₁ : K) * c₁ * c₂ + (3 : K) * c₁ * c₂)) / ((2 : K))), ((((3 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₂ - (21 : K) * (v₁ : K) * c₁ * c₁ * c₂ + (30 : K) * c₁ * c₁ * c₂)) / ((8 : K)))]⟩, ⟨3, 2, [((((3 : K) * c₁)) / (c₂ * c₂))]⟩, ⟨3, 0, [(((-c₁)) / (c₂)), ((((3 : K) * (v₁ : K) * c₁ * c₁ - (6 : K) * c₁ * c₁)) / ((2 : K) * c₂)), (((-(9 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ + (45 : K) * (v₁ : K) * c₁ * c₁ * c₁ - (54 : K) * c₁ * c₁ * c₁)) / ((8 : K) * c₂))]⟩⟩,
       ⟨⟨1, 1, [(3 : K)]⟩, ⟨1, 1, [(-(3 : K) * c₁)]⟩, ⟨1, 0, [(((1 : K)) / (c₂))]⟩, ⟨1, 0, [(((-c₁)) / (c₂))]⟩⟩⟩ := by
  dsimp (config := { zeta := true, beta := true, iota := true, proj := true }) only [B1StepStgCond]
  try generalize h__d1 : ((v₁ : K) - (2 : K)) = d__1 at *
  refine ⟨⟨by omega, by omega, by omega, by omega, by omega, by omega,
      by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
      by omega, by omega, by omega, by omega⟩,
     ⟨by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero ((by norm_num : (-6 : K) ≠ 0)) (hc2))⟩, by b1_jp,
      (by b1_om), by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero ((by norm_num : (-1 : K) ≠ 0)) hc1) (mul_ne_zero (hc2) hc2))⟩, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-1 : K) ≠ 0)) hc1) hc1) (hc2))⟩, by b1_jp,
      (by b1_om), by b1_jp⟩,
     ⟨⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (3 : K) ≠ 0)) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (3 : K) ≠ 0)) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (3 : K) ≠ 0)) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero ((by norm_num : (3 : K) ≠ 0)) hc1) (hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero ((by norm_num : (3 : K) ≠ 0)) hc1) (hc2)), by b1_om, by b1_om, by b1_eq⟩,
      by b1_jp,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (hc1) hc1) (mul_ne_zero (hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩⟩,
     ⟨by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev⟩,
     ⟨by b1_jp, (by b1_om), by b1_jp, by b1_jp,
      by b1_jp, ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (by norm_num : (1 : K) ≠ 0)⟩, by b1_jp,
      by b1_jp, by b1_jp, (by b1_om), by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2))⟩, by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp⟩,
     ⟨⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-6 : K) ≠ 0)) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-6 : K) ≠ 0)) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-6 : K) ≠ 0)) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (by norm_num : (-1 : K) ≠ 0), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (by norm_num : (3 : K) ≠ 0), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero ((by norm_num : (-1 : K) ≠ 0)) hc2) (hc1)), by b1_om, by b1_om, by b1_eq⟩,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp⟩⟩

set_option linter.unusedVariables false in
set_option maxHeartbeats 1200000 in
private theorem c3a_deep_eq_L2_cond {K : Type u} [Field K] [CharZero K]
    (v₁ v₂ v₃ : ℤ) {c₁ c₂ : K}
    (hc1 : c₁ ≠ 0) (hc2 : c₂ ≠ 0)
    (hv1 : v₁ ≤ -2)
    (hv2 : v₂ = 2 * v₁ - 2)
    (hv3 : v₃ = 0)
    (hv_nz1 : ((v₁ : K) - (2 : K)) ≠ 0) :
    B1StepStgCond ⟨.XE (.TL), .XR, .XE (.TL), .XL, .XL, .XE (.TR), .XL, .XE (.TR), .XL, .XR, .XL, .XR, .XR, .XE (.TE 2), .XR, .XL⟩ (v₁) (2 * v₁ - 2) (0) c₁ c₂
      ⟨0, 2 * v₁, (-2 * v₂ + 2), (2 * v₁ - 2 * v₂)⟩ ⟨0, (4 * v₁ - v₂), (-2 * v₁ - v₂ + 2), (2 * v₁ - 2 * v₂)⟩ ⟨(-2 * v₁ + v₂), 0, (-v₂ + 2), (2 * v₁ - 2 * v₂)⟩
      ⟨⟨3, 0, [(-(1 : K))]⟩, ⟨3, -1, [(((-c₂)) / ((2 : K))), ((v₁ : K) * c₁ * c₂ - (3 : K) * c₁ * c₂), (-(v₁ : K) * (v₁ : K) * c₁ * c₁ * c₂ + (7 : K) * (v₁ : K) * c₁ * c₁ * c₂ - (10 : K) * c₁ * c₁ * c₂)]⟩, ⟨3, 1, [(((-(2 : K) * c₁)) / (c₂ * c₂))]⟩, ⟨3, 0, [(((-c₁)) / (c₂)), ((((2 : K) * (v₁ : K) * c₁ * c₁ - (4 : K) * c₁ * c₁)) / (c₂)), (((-(2 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ + (10 : K) * (v₁ : K) * c₁ * c₁ * c₁ - (12 : K) * c₁ * c₁ * c₁)) / (c₂))]⟩⟩
      ⟨⟨3, 0, [(-(1 : K))]⟩, ⟨3, -2, [((c₂) / ((3 : K))), (((-(v₁ : K) * c₁ * c₂ + (3 : K) * c₁ * c₂)) / ((2 : K))), ((((3 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₂ - (21 : K) * (v₁ : K) * c₁ * c₁ * c₂ + (30 : K) * c₁ * c₁ * c₂)) / ((8 : K)))]⟩, ⟨3, 2, [((((3 : K) * c₁)) / (c₂ * c₂))]⟩, ⟨3, 0, [(((-c₁)) / (c₂)), ((((3 : K) * (v₁ : K) * c₁ * c₁ - (6 : K) * c₁ * c₁)) / ((2 : K) * c₂)), (((-(9 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ + (45 : K) * (v₁ : K) * c₁ * c₁ * c₁ - (54 : K) * c₁ * c₁ * c₁)) / ((8 : K) * c₂))]⟩⟩
      ⟨⟨5, 1, [(3 : K)]⟩, ⟨3, 1, [(((-(3 : K) * c₁)) / ((2 : K)))]⟩, ⟨5, 0, [(((2 : K)) / (c₂))]⟩, ⟨3, 0, [(((-c₁)) / (c₂))]⟩⟩
      ⟨0, (2 * v₁ + 2), (-2 * v₁ - v₂ + 2), (-v₂ + 2)⟩ ⟨0, (2 * v₁ + v₂), (-3 * v₂ + 2), (2 * v₁ - 2 * v₂)⟩ ⟨(-2), (2 * v₁ - v₂ - 2), (-v₂ + 2), (2 * v₁ - 2 * v₂)⟩
      ⟨⟨3, 0, [((c₁) / (c₂)), (((-(2 : K) * (v₁ : K) * c₁ * c₁ + (4 : K) * c₁ * c₁)) / (c₂)), ((((2 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ - (10 : K) * (v₁ : K) * c₁ * c₁ * c₁ + (12 : K) * c₁ * c₁ * c₁)) / (c₂))]⟩,
       ⟨3, 0, [((c₁) / (c₂)), (((-(3 : K) * (v₁ : K) * c₁ * c₁ + (6 : K) * c₁ * c₁)) / ((2 : K) * c₂)), ((((9 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ - (45 : K) * (v₁ : K) * c₁ * c₁ * c₁ + (54 : K) * c₁ * c₁ * c₁)) / ((8 : K) * c₂))]⟩,
       ⟨3, 1, [(((-(3 : K) * c₁)) / (c₂))]⟩,
       ⟨3, 0, [(1 : K)]⟩,
       ⟨3, 2, [(((-(6 : K) * c₁)) / (c₂ * c₂)), ((((9 : K) * c₁ * c₁)) / ((2 : K) * c₂ * c₂))]⟩,
       ⟨3, 2, [((((3 : K) * c₁ * c₁)) / (c₂ * c₂ * c₂))]⟩,
       ⟨3, 0, [(((-(2 : K) * c₁)) / (c₂ * c₂)), ((((8 : K) * (v₁ : K) * c₁ * c₁ - (13 : K) * c₁ * c₁)) / ((2 : K) * c₂ * c₂)), (((-(4 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ + (17 : K) * (v₁ : K) * c₁ * c₁ * c₁ - (15 : K) * c₁ * c₁ * c₁)) / (c₂ * c₂))]⟩,
       ⟨3, 0, [(((c₁ * c₁)) / (c₂ * c₂)), (((-(3 : K) * (v₁ : K) * c₁ * c₁ * c₁ + (6 : K) * c₁ * c₁ * c₁)) / ((2 : K) * c₂ * c₂)), ((((9 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ - (45 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ + (54 : K) * c₁ * c₁ * c₁ * c₁)) / ((8 : K) * c₂ * c₂))]⟩,
       ⟨3, 1, [(((-(3 : K) * c₁)) / (c₂)), ((((6 : K) * (v₁ : K) * c₁ * c₁ - (12 : K) * c₁ * c₁)) / (c₂)), (((-(6 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ + (30 : K) * (v₁ : K) * c₁ * c₁ * c₁ - (36 : K) * c₁ * c₁ * c₁)) / (c₂))]⟩,
       ⟨3, 1, [(((-(3 : K) * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂)), ((((21 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ - (42 : K) * c₁ * c₁ * c₁ * c₁)) / ((2 : K) * c₂ * c₂ * c₂)), (((-(147 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (663 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (738 : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / ((8 : K) * c₂ * c₂ * c₂))]⟩,
       ⟨3, -1, [(((c₁ * c₁)) / ((2 : K) * c₂)), (((-(7 : K) * (v₁ : K) * c₁ * c₁ * c₁ + (18 : K) * c₁ * c₁ * c₁)) / ((4 : K) * c₂)), ((((49 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ - (277 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ + (358 : K) * c₁ * c₁ * c₁ * c₁)) / ((16 : K) * c₂))]⟩,
       ⟨3, 1, [((((3 : K) * c₁ * c₁)) / ((2 : K) * c₂)), (((-(9 : K) * (v₁ : K) * c₁ * c₁ * c₁ + (18 : K) * c₁ * c₁ * c₁)) / ((4 : K) * c₂)), ((((27 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ - (135 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ + (162 : K) * c₁ * c₁ * c₁ * c₁)) / ((16 : K) * c₂))]⟩,
       ⟨3, -1, [c₁, (((-(14 : K) * (v₁ : K) * c₁ * c₁ + (37 : K) * c₁ * c₁)) / ((4 : K))), ((((49 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ - (284 : K) * (v₁ : K) * c₁ * c₁ * c₁ + (384 : K) * c₁ * c₁ * c₁)) / ((8 : K)))]⟩,
       ⟨3, 1, [(((-(3 : K) * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂)), ((((21 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ - (42 : K) * c₁ * c₁ * c₁ * c₁)) / ((2 : K) * c₂ * c₂ * c₂)), (((-(147 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (663 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (738 : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / ((8 : K) * c₂ * c₂ * c₂))]⟩,
       ⟨3, -1, [((c₂) / ((2 : K))), (-(v₁ : K) * c₁ * c₂ + (3 : K) * c₁ * c₂), ((v₁ : K) * (v₁ : K) * c₁ * c₁ * c₂ - (7 : K) * (v₁ : K) * c₁ * c₁ * c₂ + (10 : K) * c₁ * c₁ * c₂)]⟩,
       ⟨3, 1, [(((-(3 : K) * c₁)) / (c₂)), ((((6 : K) * (v₁ : K) * c₁ * c₁ - (12 : K) * c₁ * c₁)) / (c₂)), (((-(6 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ + (30 : K) * (v₁ : K) * c₁ * c₁ * c₁ - (36 : K) * c₁ * c₁ * c₁)) / (c₂))]⟩,
       ⟨3, -2, [(((c₂ * c₂ * c₂)) / ((3 : K) * c₁ * c₁)), ((((3 : K) * c₂ * c₂ * c₂)) / ((4 : K) * c₁)), (((c₂ * c₂ * c₂)) / ((2 : K)))]⟩,
       ⟨3, 0, [(((-c₁)) / ((2 : K))), (((-(v₁ : K) * c₁ * c₁ + (2 : K) * c₁ * c₁)) / ((4 : K))), (((-(v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ - (3 : K) * (v₁ : K) * c₁ * c₁ * c₁ + (10 : K) * c₁ * c₁ * c₁)) / ((16 : K)))]⟩,
       ⟨3, 0, [(1 : K), ((((5 : K) * c₁)) / ((4 : K))), (((-(3 : K) * c₁ * c₁)) / ((2 : K)))]⟩,
       ⟨3, 0, [(1 : K), ((((9 : K) * c₁)) / ((4 : K))), ((((3 : K) * c₁ * c₁)) / ((2 : K)))]⟩,
       ⟨3, 0, [(1 : K), (((-(3 : K) * c₁)) / ((4 : K))), (((-(3 : K) * c₁ * c₁)) / ((2 : K)))]⟩,
       ⟨1, 0, [c₁]⟩,
       ⟨1, 0, [c₂]⟩,
       ⟨3, 0, [(1 : K)]⟩,
       ⟨1, 0, [c₁]⟩,
       ⟨1, 0, [c₂]⟩,
       ⟨3, 0, [(1 : K)]⟩,
       ⟨1, 0, [c₁]⟩,
       ⟨3, 0, [c₂, (((-(3 : K) * (v₁ : K) * c₁ * c₂ + (3 : K) * c₁ * c₂)) / ((2 : K))), ((((18 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₂ - (93 : K) * (v₁ : K) * c₁ * c₁ * c₂ + (75 : K) * c₁ * c₁ * c₂)) / ((16 : K)))]⟩,
       ⟨1, 0, [(1 : K)]⟩,
       ⟨1, 2, [(((-(6 : K) * c₁ * c₁)) / (c₂ * c₂))]⟩,
       ⟨3, 0, [(1 : K), (0 : K), (((-(6 : K) * c₁)) / (c₂))]⟩,
       ⟨3, 1, [((((3 : K) * c₁)) / (c₂)), (((-(6 : K) * (v₁ : K) * c₁ * c₁ + (12 : K) * c₁ * c₁)) / (c₂)), ((((6 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₂ - (30 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₂ + (36 : K) * c₁ * c₁ * c₁ * c₂ - (18 : K) * c₁ * c₁)) / (c₂ * c₂))]⟩,
       ⟨1, 2, [((((3 : K) * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂))]⟩,
       ⟨3, 0, [(1 : K)]⟩,
       ⟨1, 0, [(((c₁ * c₁)) / (c₂ * c₂))]⟩,
       ⟨3, 0, [(((-(2 : K) * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂)), ((((20 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ - (31 : K) * c₁ * c₁ * c₁ * c₁)) / ((2 : K) * c₂ * c₂ * c₂)), (((-(200 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (727 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (609 : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / ((8 : K) * c₂ * c₂ * c₂))]⟩,
       ⟨1, 0, [(((-(2 : K) * c₁ * c₁)) / (c₂ * c₂))]⟩,
       ⟨3, 0, [((((2 : K) * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂)), (((-(20 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ + (31 : K) * c₁ * c₁ * c₁ * c₁)) / ((2 : K) * c₂ * c₂ * c₂)), ((((200 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (727 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (609 : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / ((8 : K) * c₂ * c₂ * c₂))]⟩,
       ⟨1, 2, [((((12 : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 2, [((((12 : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 3, [(((-(36 : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 2, [((((12 : K) * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 2, [((((12 : K) * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 0, [(-(1 : K))]⟩,
       ⟨1, 1, [(3 : K)]⟩,
       ⟨1, 0, [(((-c₂)) / (c₁))]⟩,
       ⟨1, 0, [(-(1 : K))]⟩,
       ⟨1, -1, [(((1 : K)) / ((3 : K)))]⟩,
       ⟨1, 0, [(((-c₁)) / (c₂))]⟩,
       ⟨⟨1, 0, [(-(1 : K))]⟩, ⟨1, -2, [((c₂) / ((6 : K)))]⟩, ⟨1, 2, [((((6 : K) * c₁)) / (c₂ * c₂))]⟩, ⟨1, 0, [(((-c₁)) / (c₂))]⟩⟩,
       ⟨⟨1, 0, [(-(1 : K))]⟩, ⟨1, -2, [(((c₂ * c₂)) / ((3 : K) * c₁))]⟩, ⟨1, 2, [((((3 : K) * c₁ * c₁)) / (c₂ * c₂ * c₂))]⟩, ⟨1, 0, [(((-c₁)) / (c₂))]⟩⟩,
       ⟨⟨1, 1, [(3 : K)]⟩, ⟨1, 1, [(((-(3 : K) * c₁)) / ((2 : K)))]⟩, ⟨1, 0, [(((2 : K)) / (c₂))]⟩, ⟨1, 0, [(((-c₁)) / (c₂))]⟩⟩⟩ := by
  dsimp (config := { zeta := true, beta := true, iota := true, proj := true }) only [B1StepStgCond]
  try generalize h__d1 : ((v₁ : K) - (2 : K)) = d__1 at *
  refine ⟨⟨by omega, by omega, by omega, by omega, by omega, by omega,
      by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
      by omega, by omega, by omega, by omega⟩,
     ⟨by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero ((by norm_num : (-6 : K) ≠ 0)) hc1) (mul_ne_zero (hc2) hc2))⟩, by b1_jp,
      (by b1_om), by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero ((by norm_num : (-2 : K) ≠ 0)) hc1) (mul_ne_zero (hc2) hc2))⟩, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal hc1⟩, by b1_jp,
      (by b1_om), by b1_jp⟩,
     ⟨⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-3 : K) ≠ 0)) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-3 : K) ≠ 0)) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-3 : K) ≠ 0)) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero ((by norm_num : (-3 : K) ≠ 0)) hc1) (hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero ((by norm_num : (-3 : K) ≠ 0)) hc1) (hc2)), by b1_om, by b1_om, by b1_eq⟩,
      by b1_jp,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (hc1) hc1) (mul_ne_zero (hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩⟩,
     ⟨by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev⟩,
     ⟨by b1_jp, ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (by norm_num : (1 : K) ≠ 0)⟩, by b1_jp, by b1_jp,
      by b1_jp, (by b1_om), by b1_jp,
      by b1_jp, by b1_jp, (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_zto, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-36 : K) ≠ 0)) hc1) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2) hc2) hc2))⟩, by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp⟩,
     ⟨⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-12 : K) ≠ 0)) hc1) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-12 : K) ≠ 0)) hc1) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-12 : K) ≠ 0)) hc1) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (by norm_num : (-1 : K) ≠ 0), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (by norm_num : (3 : K) ≠ 0), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero ((by norm_num : (-1 : K) ≠ 0)) hc2) (hc1)), by b1_om, by b1_om, by b1_eq⟩,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp⟩⟩

set_option linter.unusedVariables false in
set_option maxHeartbeats 1200000 in
private theorem c3a_deep_eq_L3_cond {K : Type u} [Field K] [CharZero K]
    (v₁ v₂ v₃ : ℤ) {c₁ c₂ : K}
    (hc1 : c₁ ≠ 0) (hc2 : c₂ ≠ 0)
    (hv1 : v₁ ≤ -2)
    (hv2 : v₂ = 2 * v₁ - 2)
    (hv3 : v₃ = 0)
    (hv_nz1 : ((v₁ : K) - (2 : K)) ≠ 0) :
    B1StepStgCond ⟨.XE (.TL), .XR, .XE (.TL), .XL, .XL, .XE (.TR), .XL, .XL, .XL, .XR, .XL, .XR, .XR, .XR, .XR, .XL⟩ (v₁) (2 * v₁ - 2) (0) c₁ c₂
      ⟨(-2 * v₁ + v₂), 0, (-v₂ + 2), (2 * v₁ - 2 * v₂)⟩ ⟨(-2 * v₁ + v₂), 0, (-v₂ + 2), (2 * v₁ - 2 * v₂)⟩ ⟨(-2), (2 * v₁ - v₂ - 2), (-v₂ + 2), (2 * v₁ - 2 * v₂)⟩
      ⟨⟨1, 1, [(2 : K)]⟩, ⟨1, 1, [(-(2 : K) * c₁)]⟩, ⟨1, 0, [(((1 : K)) / (c₂))]⟩, ⟨1, 0, [(((-c₁)) / (c₂))]⟩⟩
      ⟨⟨1, 1, [(3 : K)]⟩, ⟨1, 1, [(-(3 : K) * c₁)]⟩, ⟨1, 0, [(((1 : K)) / (c₂))]⟩, ⟨1, 0, [(((-c₁)) / (c₂))]⟩⟩
      ⟨⟨1, 1, [(3 : K)]⟩, ⟨1, 1, [(((-(3 : K) * c₁)) / ((2 : K)))]⟩, ⟨1, 0, [(((2 : K)) / (c₂))]⟩, ⟨1, 0, [(((-c₁)) / (c₂))]⟩⟩
      ⟨(-4 * v₁ + 2 * v₂), (-2 * v₁ + v₂ + 2), (-v₂), (2 * v₁ - 2 * v₂)⟩ ⟨0, 2 * v₁, (-2 * v₂ + 2), (2 * v₁ - 2 * v₂)⟩ ⟨(-2), (2 * v₁ - v₂ - 2), (-v₂ + 2), (2 * v₁ - 2 * v₂)⟩
      ⟨⟨1, 1, [(((-(2 : K) * c₁)) / (c₂))]⟩,
       ⟨1, 1, [(((-(3 : K) * c₁)) / (c₂))]⟩,
       ⟨1, 1, [(((-(3 : K) * c₁)) / (c₂))]⟩,
       ⟨1, 2, [(6 : K)]⟩,
       ⟨1, 1, [(((3 : K)) / (c₂))]⟩,
       ⟨1, 1, [(((-(2 : K) * c₁)) / (c₂ * c₂))]⟩,
       ⟨1, 0, [(((-(2 : K) * c₁)) / (c₂ * c₂))]⟩,
       ⟨1, 0, [(((c₁ * c₁)) / (c₂ * c₂))]⟩,
       ⟨1, 3, [(((-(18 : K) * c₁)) / (c₂))]⟩,
       ⟨1, 1, [(((-(3 : K) * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂))]⟩,
       ⟨1, 2, [(((-(6 : K) * c₁ * c₁ * c₁)) / (c₂ * c₂))]⟩,
       ⟨1, 3, [((((9 : K) * c₁ * c₁)) / (c₂))]⟩,
       ⟨1, 2, [(((-(9 : K) * c₁ * c₁)) / (c₂))]⟩,
       ⟨1, 3, [(((-(18 : K) * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂))]⟩,
       ⟨1, 2, [(-(6 : K) * c₁)]⟩,
       ⟨1, 1, [(((-(3 : K) * c₁)) / (c₂))]⟩,
       ⟨1, -1, [(((-c₂ * c₂)) / ((2 : K) * c₁))]⟩,
       ⟨1, 0, [(((-c₁)) / ((2 : K)))]⟩,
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
       ⟨1, 1, [((((3 : K) * c₁)) / (c₂))]⟩,
       ⟨1, 1, [(3 : K)]⟩,
       ⟨1, 2, [((((9 : K) * c₁)) / (c₂))]⟩,
       ⟨1, 1, [(((-(2 : K) * c₁ * c₁)) / (c₂ * c₂))]⟩,
       ⟨1, 0, [(1 : K)]⟩,
       ⟨1, 0, [(((c₁ * c₁)) / (c₂ * c₂))]⟩,
       ⟨1, 0, [(((-(2 : K) * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂))]⟩,
       ⟨1, 0, [(((-(2 : K) * c₁ * c₁)) / (c₂ * c₂))]⟩,
       ⟨1, 0, [((((2 : K) * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂))]⟩,
       ⟨1, 1, [(((-(6 : K) * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 1, [(((-(6 : K) * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 2, [((((18 : K) * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 1, [(((-(6 : K) * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂))]⟩,
       ⟨1, 1, [(((-(6 : K) * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂))]⟩,
       ⟨1, 0, [(-(1 : K))]⟩,
       ⟨1, 1, [(3 : K)]⟩,
       ⟨1, 0, [(((-c₂)) / (c₁))]⟩,
       ⟨1, 0, [(-(1 : K))]⟩,
       ⟨1, -1, [(((1 : K)) / ((3 : K)))]⟩,
       ⟨1, 0, [(((-c₁)) / (c₂))]⟩,
       ⟨⟨1, 2, [(-(6 : K))]⟩, ⟨1, 1, [(-(2 : K) * c₁)]⟩, ⟨1, 1, [(((-(3 : K))) / (c₂))]⟩, ⟨1, 0, [(((-c₁)) / (c₂))]⟩⟩,
       ⟨⟨1, 0, [(-(1 : K))]⟩, ⟨1, -1, [(((-c₂)) / ((2 : K)))]⟩, ⟨1, 1, [(((-(2 : K) * c₁)) / (c₂ * c₂))]⟩, ⟨1, 0, [(((-c₁)) / (c₂))]⟩⟩,
       ⟨⟨1, 1, [(3 : K)]⟩, ⟨1, 1, [(((-(3 : K) * c₁)) / ((2 : K)))]⟩, ⟨1, 0, [(((2 : K)) / (c₂))]⟩, ⟨1, 0, [(((-c₁)) / (c₂))]⟩⟩⟩ := by
  dsimp (config := { zeta := true, beta := true, iota := true, proj := true }) only [B1StepStgCond]
  try generalize h__d1 : ((v₁ : K) - (2 : K)) = d__1 at *
  refine ⟨⟨by omega, by omega, by omega, by omega, by omega, by omega,
      by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
      by omega, by omega, by omega, by omega⟩,
     ⟨by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero ((by norm_num : (3 : K) ≠ 0)) (hc2))⟩, by b1_jp,
      (by b1_om), by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero ((by norm_num : (-2 : K) ≠ 0)) hc1) (mul_ne_zero (hc2) hc2))⟩, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-9 : K) ≠ 0)) hc1) hc1) (hc2))⟩, by b1_jp,
      (by b1_om), by b1_jp⟩,
     ⟨⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-18 : K) ≠ 0)) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-18 : K) ≠ 0)) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-18 : K) ≠ 0)) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero ((by norm_num : (-18 : K) ≠ 0)) hc1) (hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero ((by norm_num : (-18 : K) ≠ 0)) hc1) (hc2)), by b1_om, by b1_om, by b1_eq⟩,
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
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp⟩,
     ⟨⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (6 : K) ≠ 0)) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (6 : K) ≠ 0)) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (6 : K) ≠ 0)) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (by norm_num : (-1 : K) ≠ 0), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (by norm_num : (3 : K) ≠ 0), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero ((by norm_num : (-1 : K) ≠ 0)) hc2) (hc1)), by b1_om, by b1_om, by b1_eq⟩,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp⟩⟩

set_option linter.unusedVariables false in
set_option maxHeartbeats 1200000 in
private theorem c3a_deep_eq_R0_cond {K : Type u} [Field K] [CharZero K]
    (v₁ v₂ v₃ : ℤ) {c₁ c₂ : K}
    (hc1 : c₁ ≠ 0) (hc2 : c₂ ≠ 0)
    (hv1 : v₁ ≤ -2)
    (hv2 : v₂ = 2 * v₁ - 2)
    (hv3 : v₃ = 0)
    (hv_nz1 : ((v₁ : K) - (2 : K)) ≠ 0) :
    B1StepStgCond ⟨.XE (.TL), .XR, .XE (.TL), .XL, .XL, .XE (.TR), .XL, .XL, .XL, .XR, .XL, .XR, .XR, .XR, .XR, .XL⟩ (v₁) (2 * v₁ - 2) (0) c₁ c₂
      ⟨(-2 * v₁ + v₂), 0, (-v₂ + 2), (2 * v₁ - 2 * v₂)⟩ ⟨(-2 * v₁ + v₂), 0, (-v₂ + 2), (2 * v₁ - 2 * v₂)⟩ ⟨(-2 * v₁ + v₂), 0, (-v₂ + 2), (2 * v₁ - 2 * v₂)⟩
      ⟨⟨5, 1, [(2 : K)]⟩, ⟨3, 1, [(-(2 : K) * c₁)]⟩, ⟨5, 0, [(((1 : K)) / (c₂))]⟩, ⟨3, 0, [(((-c₁)) / (c₂))]⟩⟩
      ⟨⟨5, 1, [(3 : K)]⟩, ⟨3, 1, [(-(3 : K) * c₁)]⟩, ⟨5, 0, [(((1 : K)) / (c₂))]⟩, ⟨3, 0, [(((-c₁)) / (c₂))]⟩⟩
      ⟨⟨5, 1, [(3 : K)]⟩, ⟨3, 1, [(((-(3 : K) * c₁)) / ((2 : K)))]⟩, ⟨5, 0, [(((2 : K)) / (c₂))]⟩, ⟨3, 0, [(((-c₁)) / (c₂))]⟩⟩
      ⟨(-4 * v₁ + 2 * v₂), 0, (-2 * v₁ + 2), (2 * v₁ - 2 * v₂)⟩ ⟨0, 2 * v₁, (-2 * v₂ + 2), (2 * v₁ - 2 * v₂)⟩ ⟨(-2 * v₁ + v₂), 0, (-v₂ + 2), (2 * v₁ - 2 * v₂)⟩
      ⟨⟨2, 1, [(((-(2 : K) * c₁)) / (c₂))]⟩,
       ⟨2, 1, [(((-(3 : K) * c₁)) / (c₂))]⟩,
       ⟨2, 1, [(((-(3 : K) * c₁)) / (c₂))]⟩,
       ⟨2, 2, [(6 : K)]⟩,
       ⟨2, 1, [(((3 : K)) / (c₂)), (((-(3 : K) * c₁)) / (c₂))]⟩,
       ⟨2, 1, [(((-(2 : K) * c₁)) / (c₂ * c₂))]⟩,
       ⟨2, 0, [(((-(2 : K) * c₁)) / (c₂ * c₂)), ((((2 : K) * c₁ * c₁)) / (c₂ * c₂))]⟩,
       ⟨2, 0, [(((c₁ * c₁)) / (c₂ * c₂))]⟩,
       ⟨2, 3, [(((-(18 : K) * c₁)) / (c₂))]⟩,
       ⟨2, 1, [(((-(3 : K) * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂))]⟩,
       ⟨2, 2, [(((-(6 : K) * c₁ * c₁ * c₁)) / (c₂ * c₂))]⟩,
       ⟨2, 3, [((((9 : K) * c₁ * c₁)) / (c₂))]⟩,
       ⟨2, 2, [(((-(9 : K) * c₁ * c₁)) / (c₂)), (((-(9 : K) * c₁ * c₁ * c₁)) / (c₂))]⟩,
       ⟨2, 3, [(((-(18 : K) * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂))]⟩,
       ⟨2, 2, [(-(6 : K) * c₁)]⟩,
       ⟨2, 1, [(((-(3 : K) * c₁)) / (c₂))]⟩,
       ⟨2, -1, [(((-c₂ * c₂)) / ((2 : K) * c₁)), (((-c₂ * c₂)) / ((2 : K)))]⟩,
       ⟨2, 0, [(((-c₁)) / ((2 : K)))]⟩,
       ⟨2, 0, [(1 : K), (-c₁)]⟩,
       ⟨2, 0, [(1 : K), c₁]⟩,
       ⟨2, 0, [(1 : K), (-c₁)]⟩,
       ⟨2, 0, [c₁, (-(v₁ : K) * c₁ * c₁)]⟩,
       ⟨2, 0, [c₂, (-(2 : K) * (v₁ : K) * c₁ * c₂ + (2 : K) * c₁ * c₂)]⟩,
       ⟨1, 0, [(1 : K)]⟩,
       ⟨1, 0, [c₁]⟩,
       ⟨1, 0, [c₂]⟩,
       ⟨2, 0, [(1 : K)]⟩,
       ⟨2, 0, [c₁, (-(v₁ : K) * c₁ * c₁)]⟩,
       ⟨2, 0, [c₂, (-(2 : K) * (v₁ : K) * c₁ * c₂ + (2 : K) * c₁ * c₂)]⟩,
       ⟨1, 0, [(1 : K)]⟩,
       ⟨2, 1, [((((3 : K) * c₁)) / (c₂)), (((-(3 : K) * (v₁ : K) * c₁ * c₁ - (3 : K) * c₁ * c₁)) / (c₂))]⟩,
       ⟨2, 1, [(3 : K), (-(6 : K) * (v₁ : K) * c₁ + (3 : K) * c₁)]⟩,
       ⟨2, 2, [((((9 : K) * c₁)) / (c₂)), (((-(18 : K) * (v₁ : K) * c₁ * c₁ + (9 : K) * c₁ * c₁)) / (c₂))]⟩,
       ⟨1, 1, [(((-(2 : K) * c₁ * c₁)) / (c₂ * c₂))]⟩,
       ⟨2, 0, [(1 : K)]⟩,
       ⟨1, 0, [(((c₁ * c₁)) / (c₂ * c₂))]⟩,
       ⟨2, 0, [(((-(2 : K) * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂)), ((((4 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ - (2 : K) * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂))]⟩,
       ⟨2, 0, [(((-(2 : K) * c₁ * c₁)) / (c₂ * c₂)), ((((2 : K) * (v₁ : K) * c₁ * c₁ * c₁ + (2 : K) * c₁ * c₁ * c₁)) / (c₂ * c₂))]⟩,
       ⟨2, 0, [((((2 : K) * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂)), (((-(4 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ + (2 : K) * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂))]⟩,
       ⟨2, 1, [(((-(6 : K) * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂ * c₂)), ((((18 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨2, 1, [(((-(6 : K) * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂ * c₂)), ((((18 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨2, 2, [((((18 : K) * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂ * c₂)), (((-(72 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (36 : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨2, 1, [(((-(6 : K) * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂)), ((((12 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ + (12 : K) * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂))]⟩,
       ⟨2, 1, [(((-(6 : K) * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂)), ((((12 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ + (12 : K) * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂))]⟩,
       ⟨2, 0, [(-(1 : K))]⟩,
       ⟨2, 1, [(3 : K), (-(3 : K) * (v₁ : K) * c₁ + (6 : K) * c₁)]⟩,
       ⟨2, 0, [(((-c₂)) / (c₁)), (-(v₁ : K) * c₂ + (2 : K) * c₂)]⟩,
       ⟨1, 0, [(-(1 : K))]⟩,
       ⟨1, -1, [(((1 : K)) / ((3 : K)))]⟩,
       ⟨2, 0, [(((-c₁)) / (c₂)), ((((v₁ : K) * c₁ * c₁ - (2 : K) * c₁ * c₁)) / (c₂))]⟩,
       ⟨⟨1, 2, [(-(6 : K))]⟩, ⟨1, 1, [(-(2 : K) * c₁)]⟩, ⟨1, 1, [(((-(3 : K))) / (c₂))]⟩, ⟨1, 0, [(((-c₁)) / (c₂))]⟩⟩,
       ⟨⟨2, 0, [(-(1 : K))]⟩, ⟨2, -1, [(((-c₂)) / ((2 : K))), ((((v₁ : K) * c₁ * c₂ - (3 : K) * c₁ * c₂)) / ((2 : K)))]⟩, ⟨2, 1, [(((-(2 : K) * c₁)) / (c₂ * c₂))]⟩, ⟨2, 0, [(((-c₁)) / (c₂)), ((((v₁ : K) * c₁ * c₁ - (2 : K) * c₁ * c₁)) / (c₂))]⟩⟩,
       ⟨⟨2, 1, [(3 : K), (-(3 : K) * (v₁ : K) * c₁ + (6 : K) * c₁)]⟩, ⟨2, 1, [(((-(3 : K) * c₁)) / ((2 : K))), ((((3 : K) * (v₁ : K) * c₁ * c₁ - (6 : K) * c₁ * c₁)) / ((2 : K)))]⟩, ⟨2, 0, [(((2 : K)) / (c₂)), ((((2 : K) * (v₁ : K) * c₁ - (6 : K) * c₁)) / (c₂))]⟩, ⟨2, 0, [(((-c₁)) / (c₂)), (((-(v₁ : K) * c₁ * c₁ + (2 : K) * c₁ * c₁)) / (c₂))]⟩⟩⟩ := by
  dsimp (config := { zeta := true, beta := true, iota := true, proj := true }) only [B1StepStgCond]
  try generalize h__d1 : ((v₁ : K) - (2 : K)) = d__1 at *
  refine ⟨⟨by omega, by omega, by omega, by omega, by omega, by omega,
      by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
      by omega, by omega, by omega, by omega⟩,
     ⟨by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero ((by norm_num : (3 : K) ≠ 0)) (hc2))⟩, by b1_jp,
      (by b1_om), by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero ((by norm_num : (-2 : K) ≠ 0)) hc1) (mul_ne_zero (hc2) hc2))⟩, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-9 : K) ≠ 0)) hc1) hc1) (hc2))⟩, by b1_jp,
      (by b1_om), by b1_jp⟩,
     ⟨⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-18 : K) ≠ 0)) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-18 : K) ≠ 0)) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-18 : K) ≠ 0)) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero ((by norm_num : (-18 : K) ≠ 0)) hc1) (hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero ((by norm_num : (-18 : K) ≠ 0)) hc1) (hc2)), by b1_om, by b1_om, by b1_eq⟩,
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
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp⟩,
     ⟨⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (6 : K) ≠ 0)) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (6 : K) ≠ 0)) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (6 : K) ≠ 0)) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (by norm_num : (-1 : K) ≠ 0), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (by norm_num : (3 : K) ≠ 0), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero ((by norm_num : (-1 : K) ≠ 0)) hc2) (hc1)), by b1_om, by b1_om, by b1_eq⟩,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp⟩⟩

set_option linter.unusedVariables false in
set_option maxHeartbeats 1200000 in
private theorem c3a_deep_eq_R1_cond {K : Type u} [Field K] [CharZero K]
    (v₁ v₂ v₃ : ℤ) {c₁ c₂ : K}
    (hc1 : c₁ ≠ 0) (hc2 : c₂ ≠ 0)
    (hv1 : v₁ ≤ -2)
    (hv2 : v₂ = 2 * v₁ - 2)
    (hv3 : v₃ = 0)
    (hv_nz1 : ((v₁ : K) - (2 : K)) ≠ 0) :
    B1StepStgCond ⟨.XE (.TL), .XR, .XE (.TL), .XL, .XL, .XE (.TR), .XL, .XL, .XL, .XR, .XL, .XR, .XR, .XR, .XR, .XL⟩ (v₁) (2 * v₁ - 2) (0) c₁ c₂
      ⟨(-2 * v₁ + v₂), 0, (-v₂ + 2), (2 * v₁ - 2 * v₂)⟩ ⟨(-2 * v₁ + v₂), 0, (-v₂ + 2), (2 * v₁ - 2 * v₂)⟩ ⟨(-2 * v₁ + v₂), 0, (-v₂ + 2), (2 * v₁ - 2 * v₂)⟩
      ⟨⟨5, 1, [(1 : K)]⟩, ⟨3, 1, [(((-c₁)) / ((2 : K)))]⟩, ⟨5, 0, [(((2 : K)) / (c₂))]⟩, ⟨3, 0, [(((-c₁)) / (c₂))]⟩⟩
      ⟨⟨5, 1, [(1 : K)]⟩, ⟨3, 1, [(((-c₁)) / ((3 : K)))]⟩, ⟨5, 0, [(((3 : K)) / (c₂))]⟩, ⟨3, 0, [(((-c₁)) / (c₂))]⟩⟩
      ⟨⟨2, 1, [(3 : K), (-(3 : K) * (v₁ : K) * c₁ + (6 : K) * c₁)]⟩, ⟨2, 1, [(((-(3 : K) * c₁)) / ((2 : K))), ((((3 : K) * (v₁ : K) * c₁ * c₁ - (6 : K) * c₁ * c₁)) / ((2 : K)))]⟩, ⟨2, 0, [(((2 : K)) / (c₂)), ((((2 : K) * (v₁ : K) * c₁ - (6 : K) * c₁)) / (c₂))]⟩, ⟨2, 0, [(((-c₁)) / (c₂)), (((-(v₁ : K) * c₁ * c₁ + (2 : K) * c₁ * c₁)) / (c₂))]⟩⟩
      ⟨(-4 * v₁ + 2 * v₂), 0, (-2 * v₁ + 2), (2 * v₁ - 2 * v₂)⟩ ⟨0, 2 * v₁, (-2 * v₂ + 2), (2 * v₁ - 2 * v₂)⟩ ⟨(-2 * v₁ + v₂), 0, (-v₂ + 2), (2 * v₁ - 2 * v₂)⟩
      ⟨⟨2, 1, [(((-c₁)) / (c₂))]⟩,
       ⟨2, 1, [(((-c₁)) / (c₂))]⟩,
       ⟨2, 1, [(((-(3 : K) * c₁)) / (c₂))]⟩,
       ⟨2, 2, [(1 : K)]⟩,
       ⟨2, 1, [(((6 : K)) / (c₂)), (((-(12 : K) * (v₁ : K) * c₁ + (15 : K) * c₁)) / ((2 : K) * c₂))]⟩,
       ⟨2, 1, [(((-(3 : K) * c₁)) / (c₂ * c₂)), (((-(3 : K) * (v₁ : K) * c₁ * c₁ + (6 : K) * c₁ * c₁)) / (c₂ * c₂))]⟩,
       ⟨2, 0, [(((-(2 : K) * c₁)) / (c₂ * c₂)), (((-(4 : K) * (v₁ : K) * c₁ * c₁ + (15 : K) * c₁ * c₁)) / ((2 : K) * c₂ * c₂))]⟩,
       ⟨2, 0, [(((c₁ * c₁)) / (c₂ * c₂)), ((((v₁ : K) * c₁ * c₁ * c₁ - (2 : K) * c₁ * c₁ * c₁)) / (c₂ * c₂))]⟩,
       ⟨2, 3, [(((-(3 : K) * c₁)) / (c₂)), ((((3 : K) * (v₁ : K) * c₁ * c₁ - (6 : K) * c₁ * c₁)) / (c₂))]⟩,
       ⟨2, 1, [(((-(3 : K) * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂))]⟩,
       ⟨2, 2, [(((-c₁ * c₁ * c₁)) / ((2 : K) * c₂ * c₂)), (((-(v₁ : K) * c₁ * c₁ * c₁ * c₁ + (2 : K) * c₁ * c₁ * c₁ * c₁)) / ((2 : K) * c₂ * c₂))]⟩,
       ⟨2, 3, [((((3 : K) * c₁ * c₁)) / ((2 : K) * c₂)), (((-(3 : K) * (v₁ : K) * c₁ * c₁ * c₁ + (6 : K) * c₁ * c₁ * c₁)) / ((2 : K) * c₂))]⟩,
       ⟨2, 2, [(((-c₁ * c₁)) / (c₂)), ((((4 : K) * (v₁ : K) * c₁ * c₁ * c₁ - (11 : K) * c₁ * c₁ * c₁)) / ((4 : K) * c₂))]⟩,
       ⟨2, 3, [(((-(3 : K) * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂))]⟩,
       ⟨2, 2, [(((-c₁)) / ((2 : K)))]⟩,
       ⟨2, 1, [(((-(3 : K) * c₁)) / (c₂)), ((((3 : K) * (v₁ : K) * c₁ * c₁ - (6 : K) * c₁ * c₁)) / (c₂))]⟩,
       ⟨2, -1, [(((-c₂ * c₂)) / ((3 : K) * c₁)), ((((4 : K) * (v₁ : K) * c₂ * c₂ - (11 : K) * c₂ * c₂)) / ((12 : K)))]⟩,
       ⟨2, 0, [(((-c₁)) / ((2 : K)))]⟩,
       ⟨2, 0, [(1 : K), (((-(3 : K) * c₁)) / ((4 : K)))]⟩,
       ⟨2, 0, [(1 : K), ((((3 : K) * c₁)) / ((4 : K)))]⟩,
       ⟨2, 0, [(1 : K), (((-(7 : K) * c₁)) / ((4 : K)))]⟩,
       ⟨2, 0, [c₁, (((-(3 : K) * (v₁ : K) * c₁ * c₁)) / ((4 : K)))]⟩,
       ⟨1, 0, [c₂]⟩,
       ⟨1, 0, [(1 : K)]⟩,
       ⟨1, 0, [c₁]⟩,
       ⟨1, 0, [c₂]⟩,
       ⟨2, 0, [(1 : K)]⟩,
       ⟨2, 0, [c₁, (((-(7 : K) * (v₁ : K) * c₁ * c₁)) / ((4 : K)))]⟩,
       ⟨2, 0, [c₂, (((-(7 : K) * (v₁ : K) * c₁ * c₂ + (7 : K) * c₁ * c₂)) / ((2 : K)))]⟩,
       ⟨1, 0, [(1 : K)]⟩,
       ⟨2, 1, [((((6 : K) * c₁)) / (c₂)), (((-(21 : K) * (v₁ : K) * c₁ * c₁ + (15 : K) * c₁ * c₁)) / ((2 : K) * c₂))]⟩,
       ⟨1, 1, [(6 : K)]⟩,
       ⟨1, 2, [((((18 : K) * c₁)) / (c₂))]⟩,
       ⟨1, 1, [(((-(3 : K) * c₁ * c₁)) / (c₂ * c₂))]⟩,
       ⟨2, 0, [(1 : K)]⟩,
       ⟨1, 0, [(((c₁ * c₁)) / (c₂ * c₂))]⟩,
       ⟨2, 0, [(((-(2 : K) * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂)), ((((6 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ + (9 : K) * c₁ * c₁ * c₁ * c₁)) / ((2 : K) * c₂ * c₂ * c₂))]⟩,
       ⟨2, 0, [(((-(2 : K) * c₁ * c₁)) / (c₂ * c₂)), ((((3 : K) * (v₁ : K) * c₁ * c₁ * c₁ + (15 : K) * c₁ * c₁ * c₁)) / ((2 : K) * c₂ * c₂))]⟩,
       ⟨2, 0, [((((2 : K) * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂)), (((-(6 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ - (9 : K) * c₁ * c₁ * c₁ * c₁)) / ((2 : K) * c₂ * c₂ * c₂))]⟩,
       ⟨2, 1, [(((-(12 : K) * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂ * c₂)), ((((39 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (12 : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨2, 1, [(((-(12 : K) * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂ * c₂)), ((((39 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (12 : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 2, [((((36 : K) * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨2, 1, [(((-(12 : K) * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂)), ((((30 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ + (30 : K) * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂))]⟩,
       ⟨2, 1, [(((-(12 : K) * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂)), ((((30 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ + (30 : K) * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂))]⟩,
       ⟨2, 0, [(-(1 : K))]⟩,
       ⟨1, 1, [(3 : K)]⟩,
       ⟨2, 0, [(((-c₂)) / (c₁)), (((-(3 : K) * (v₁ : K) * c₂ + (6 : K) * c₂)) / ((4 : K)))]⟩,
       ⟨1, 0, [(-(1 : K))]⟩,
       ⟨1, -1, [(((1 : K)) / ((3 : K)))]⟩,
       ⟨2, 0, [(((-c₁)) / (c₂)), ((((3 : K) * (v₁ : K) * c₁ * c₁ - (6 : K) * c₁ * c₁)) / ((4 : K) * c₂))]⟩,
       ⟨⟨1, 2, [(-(1 : K))]⟩, ⟨1, 1, [(((-c₁)) / ((6 : K)))]⟩, ⟨1, 1, [(((-(6 : K))) / (c₂))]⟩, ⟨1, 0, [(((-c₁)) / (c₂))]⟩⟩,
       ⟨⟨2, 0, [(-(1 : K))]⟩, ⟨2, -1, [(((-c₂)) / ((3 : K))), ((((7 : K) * (v₁ : K) * c₁ * c₂ - (17 : K) * c₁ * c₂)) / ((12 : K)))]⟩, ⟨2, 1, [(((-(3 : K) * c₁)) / (c₂ * c₂)), (((-(3 : K) * (v₁ : K) * c₁ * c₁ + (6 : K) * c₁ * c₁)) / (c₂ * c₂))]⟩, ⟨2, 0, [(((-c₁)) / (c₂)), ((((3 : K) * (v₁ : K) * c₁ * c₁ - (6 : K) * c₁ * c₁)) / ((4 : K) * c₂))]⟩⟩,
       ⟨⟨1, 1, [(3 : K)]⟩, ⟨1, 1, [(((-(3 : K) * c₁)) / ((2 : K)))]⟩, ⟨1, 0, [(((2 : K)) / (c₂))]⟩, ⟨1, 0, [(((-c₁)) / (c₂))]⟩⟩⟩ := by
  dsimp (config := { zeta := true, beta := true, iota := true, proj := true }) only [B1StepStgCond]
  try generalize h__d1 : ((v₁ : K) - (2 : K)) = d__1 at *
  refine ⟨⟨by omega, by omega, by omega, by omega, by omega, by omega,
      by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
      by omega, by omega, by omega, by omega⟩,
     ⟨by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero ((by norm_num : (6 : K) ≠ 0)) (hc2))⟩, by b1_jp,
      (by b1_om), by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero ((by norm_num : (-2 : K) ≠ 0)) hc1) (mul_ne_zero (hc2) hc2))⟩, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-1 : K) ≠ 0)) hc1) hc1) (hc2))⟩, by b1_jp,
      (by b1_om), by b1_jp⟩,
     ⟨⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-3 : K) ≠ 0)) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-3 : K) ≠ 0)) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-3 : K) ≠ 0)) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero ((by norm_num : (-3 : K) ≠ 0)) hc1) (hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero ((by norm_num : (-3 : K) ≠ 0)) hc1) (hc2)), by b1_om, by b1_om, by b1_eq⟩,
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
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp⟩,
     ⟨⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (12 : K) ≠ 0)) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (12 : K) ≠ 0)) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (12 : K) ≠ 0)) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (by norm_num : (-1 : K) ≠ 0), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (by norm_num : (3 : K) ≠ 0), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero ((by norm_num : (-1 : K) ≠ 0)) hc2) (hc1)), by b1_om, by b1_om, by b1_eq⟩,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp⟩⟩

set_option linter.unusedVariables false in
set_option maxHeartbeats 1200000 in
private theorem c3a_deep_eq_R2_cond {K : Type u} [Field K] [CharZero K]
    (v₁ v₂ v₃ : ℤ) {c₁ c₂ : K}
    (hc1 : c₁ ≠ 0) (hc2 : c₂ ≠ 0)
    (hv1 : v₁ ≤ -2)
    (hv2 : v₂ = 2 * v₁ - 2)
    (hv3 : v₃ = 0)
    (hv_nz1 : ((v₁ : K) - (2 : K)) ≠ 0) :
    B1StepStgCond ⟨.XE (.TL), .XR, .XE (.TL), .XL, .XL, .XE (.TR), .XL, .XL, .XL, .XL, .XL, .XR, .XR, .XR, .XR, .XE (.TE 1)⟩ (v₁) (2 * v₁ - 2) (0) c₁ c₂
      ⟨(-2 * v₁ + v₂), 0, (-v₂ + 2), (2 * v₁ - 2 * v₂)⟩ ⟨0, 2 * v₁, (-2 * v₂ + 2), (2 * v₁ - 2 * v₂)⟩ ⟨0, 2 * v₁, (-2 * v₂ + 2), (2 * v₁ - 2 * v₂)⟩
      ⟨⟨5, 1, [(1 : K)]⟩, ⟨3, 1, [(-c₁)]⟩, ⟨5, 0, [(((1 : K)) / (c₂))]⟩, ⟨3, 0, [(((-c₁)) / (c₂))]⟩⟩
      ⟨⟨2, 0, [(-(1 : K))]⟩, ⟨2, -1, [(((-c₂)) / ((3 : K))), ((((7 : K) * (v₁ : K) * c₁ * c₂ - (17 : K) * c₁ * c₂)) / ((12 : K)))]⟩, ⟨2, 1, [(((-(3 : K) * c₁)) / (c₂ * c₂)), (((-(3 : K) * (v₁ : K) * c₁ * c₁ + (6 : K) * c₁ * c₁)) / (c₂ * c₂))]⟩, ⟨2, 0, [(((-c₁)) / (c₂)), ((((3 : K) * (v₁ : K) * c₁ * c₁ - (6 : K) * c₁ * c₁)) / ((4 : K) * c₂))]⟩⟩
      ⟨⟨2, 0, [(-(1 : K))]⟩, ⟨2, -1, [(((-c₂)) / ((2 : K))), ((((v₁ : K) * c₁ * c₂ - (3 : K) * c₁ * c₂)) / ((2 : K)))]⟩, ⟨2, 1, [(((-(2 : K) * c₁)) / (c₂ * c₂))]⟩, ⟨2, 0, [(((-c₁)) / (c₂)), ((((v₁ : K) * c₁ * c₁ - (2 : K) * c₁ * c₁)) / (c₂))]⟩⟩
      ⟨(-2 * v₁ + v₂), 0, (-v₂ + 2), (2 * v₁ - 2 * v₂)⟩ ⟨0, (2 * v₁ + v₂ + 2), (-3 * v₂ + 2), (2 * v₁ - 2 * v₂ + 2)⟩ ⟨0, 2 * v₁, (-2 * v₂), (2 * v₁ - 2 * v₂ - 2)⟩
      ⟨⟨2, 1, [(((-c₁)) / (c₂))]⟩,
       ⟨2, 0, [((c₁) / (c₂)), (((-(3 : K) * (v₁ : K) * c₁ * c₁ + (6 : K) * c₁ * c₁)) / ((4 : K) * c₂))]⟩,
       ⟨2, 0, [((c₁) / (c₂)), (((-(v₁ : K) * c₁ * c₁ + (2 : K) * c₁ * c₁)) / (c₂))]⟩,
       ⟨2, 1, [(-(1 : K))]⟩,
       ⟨2, 0, [(((-(1 : K))) / (c₂)), ((((3 : K) * c₁)) / ((2 : K) * c₂))]⟩,
       ⟨2, 2, [((((3 : K) * c₁ * c₁)) / (c₂ * c₂ * c₂))]⟩,
       ⟨2, 1, [((((2 : K) * c₁ * c₁)) / (c₂ * c₂ * c₂)), (((-(3 : K) * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂))]⟩,
       ⟨2, 0, [(((c₁ * c₁)) / (c₂ * c₂)), (((-(7 : K) * (v₁ : K) * c₁ * c₁ * c₁ + (14 : K) * c₁ * c₁ * c₁)) / ((4 : K) * c₂ * c₂))]⟩,
       ⟨2, 1, [(((-c₁)) / (c₂))]⟩,
       ⟨2, 0, [(((c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂)), (((-(7 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ + (14 : K) * c₁ * c₁ * c₁ * c₁)) / ((4 : K) * c₂ * c₂ * c₂))]⟩,
       ⟨2, 1, [(((c₁ * c₁ * c₁)) / (c₂ * c₂)), (((-(7 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ + (14 : K) * c₁ * c₁ * c₁ * c₁)) / ((4 : K) * c₂ * c₂))]⟩,
       ⟨2, 0, [(((-c₁)) / ((2 : K))), ((((7 : K) * (v₁ : K) * c₁ * c₁ - (18 : K) * c₁ * c₁)) / ((8 : K)))]⟩,
       ⟨2, -1, [((c₁) / ((3 : K))), (((-(7 : K) * (v₁ : K) * c₁ * c₁ + (23 : K) * c₁ * c₁)) / ((12 : K)))]⟩,
       ⟨2, 1, [(((-c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂)), ((((7 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ - (14 : K) * c₁ * c₁ * c₁ * c₁)) / ((4 : K) * c₂ * c₂ * c₂))]⟩,
       ⟨2, 1, [c₁]⟩,
       ⟨2, 0, [((c₁) / (c₂))]⟩,
       ⟨2, -2, [(((c₂ * c₂ * c₂)) / ((3 : K) * c₁ * c₁)), ((((3 : K) * c₂ * c₂ * c₂)) / ((4 : K) * c₁))]⟩,
       ⟨2, -1, [((c₂) / ((2 : K))), (((-(7 : K) * (v₁ : K) * c₁ * c₂ + (18 : K) * c₁ * c₂)) / ((8 : K)))]⟩,
       ⟨2, 0, [(1 : K), (((-(3 : K) * c₁)) / ((2 : K)))]⟩,
       ⟨2, 0, [(1 : K), ((((9 : K) * c₁)) / ((4 : K)))]⟩,
       ⟨2, 0, [(1 : K), (((-c₁)) / ((2 : K)))]⟩,
       ⟨2, 0, [c₁, (((-(3 : K) * (v₁ : K) * c₁ * c₁)) / ((2 : K)))]⟩,
       ⟨2, 0, [c₂, (-(3 : K) * (v₁ : K) * c₁ * c₂ + (3 : K) * c₁ * c₂)]⟩,
       ⟨1, 0, [(1 : K)]⟩,
       ⟨1, 0, [c₁]⟩,
       ⟨1, 0, [c₂]⟩,
       ⟨2, 0, [(1 : K)]⟩,
       ⟨1, 0, [c₁]⟩,
       ⟨1, 0, [c₂]⟩,
       ⟨2, 0, [(1 : K)]⟩,
       ⟨2, 0, [(((-c₁)) / (c₂)), ((((3 : K) * (v₁ : K) * c₁ * c₁ + (3 : K) * c₁ * c₁)) / ((2 : K) * c₂))]⟩,
       ⟨2, 0, [(-(1 : K)), ((((6 : K) * (v₁ : K) * c₁ - (3 : K) * c₁)) / ((2 : K)))]⟩,
       ⟨2, 0, [((c₁) / (c₂)), (((-(6 : K) * (v₁ : K) * c₁ * c₁ + (3 : K) * c₁ * c₁)) / ((2 : K) * c₂))]⟩,
       ⟨1, 2, [((((3 : K) * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂))]⟩,
       ⟨1, 0, [(1 : K)]⟩,
       ⟨2, 0, [(((c₁ * c₁)) / (c₂ * c₂)), (((-(7 : K) * (v₁ : K) * c₁ * c₁ * c₁ + (14 : K) * c₁ * c₁ * c₁)) / ((4 : K) * c₂ * c₂))]⟩,
       ⟨1, 1, [((((2 : K) * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨2, 0, [(((c₁ * c₁)) / (c₂ * c₂)), (((-(7 : K) * (v₁ : K) * c₁ * c₁ * c₁ + (14 : K) * c₁ * c₁ * c₁)) / ((4 : K) * c₂ * c₂))]⟩,
       ⟨1, 1, [(((-(2 : K) * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 1, [(((-(2 : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 1, [(((-(2 : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 1, [(((-(2 : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨2, 0, [(((-c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂)), ((((13 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ - (8 : K) * c₁ * c₁ * c₁ * c₁)) / ((4 : K) * c₂ * c₂ * c₂))]⟩,
       ⟨1, 1, [(((-(3 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ + (6 : K) * c₁ * c₁ * c₁ * c₁)) / ((2 : K) * c₂ * c₂ * c₂))]⟩,
       ⟨1, 0, [(-(1 : K))]⟩,
       ⟨1, 0, [(-(1 : K))]⟩,
       ⟨1, 0, [(((-(3 : K) * (v₁ : K) * c₂ * c₂ + (6 : K) * c₂ * c₂)) / ((4 : K) * c₁))]⟩,
       ⟨1, 0, [(-(1 : K))]⟩,
       ⟨1, 0, [(-(1 : K))]⟩,
       ⟨1, 0, [(((-(4 : K) * c₁)) / ((3 : K) * ((v₁ : K) - (2 : K)) * c₂ * c₂))]⟩,
       ⟨⟨1, 1, [(1 : K)]⟩, ⟨1, 1, [(-c₁)]⟩, ⟨1, 0, [(((1 : K)) / (c₂))]⟩, ⟨1, 0, [(((-c₁)) / (c₂))]⟩⟩,
       ⟨⟨1, 0, [(-(1 : K))]⟩, ⟨1, -2, [((((4 : K) * c₂)) / ((9 : K) * ((v₁ : K) - (2 : K)) * c₁))]⟩, ⟨1, 2, [((((3 : K) * c₁ * c₁)) / (c₂ * c₂ * c₂))]⟩, ⟨1, 0, [(((-(4 : K) * c₁)) / ((3 : K) * ((v₁ : K) - (2 : K)) * c₂ * c₂))]⟩⟩,
       ⟨⟨1, 0, [(-(1 : K))]⟩, ⟨1, -1, [(((-c₂)) / ((2 : K)))]⟩, ⟨1, 1, [(((-(3 : K) * (v₁ : K) * c₁ + (6 : K) * c₁)) / ((2 : K) * c₂))]⟩, ⟨1, 0, [(((-(3 : K) * (v₁ : K) * c₁ + (6 : K) * c₁)) / ((4 : K)))]⟩⟩⟩ := by
  dsimp (config := { zeta := true, beta := true, iota := true, proj := true }) only [B1StepStgCond]
  try generalize h__d1 : ((v₁ : K) - (2 : K)) = d__1 at *
  refine ⟨⟨by omega, by omega, by omega, by omega, by omega, by omega,
      by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
      by omega, by omega, by omega, by omega⟩,
     ⟨by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero ((by norm_num : (-1 : K) ≠ 0)) (hc2))⟩, by b1_jp,
      (by b1_om), by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (2 : K) ≠ 0)) hc1) hc1) (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2))⟩, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero (hc1) ((by norm_num : (3 : K) ≠ 0)))⟩, by b1_jp,
      (by b1_om), by b1_jp⟩,
     ⟨⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-1 : K) ≠ 0)) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-1 : K) ≠ 0)) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-1 : K) ≠ 0)) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero ((by norm_num : (-1 : K) ≠ 0)) hc1) (hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero ((by norm_num : (-1 : K) ≠ 0)) hc1) (hc2)), by b1_om, by b1_om, by b1_eq⟩,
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
      (by b1_om), by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_zto, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-3 : K) ≠ 0)) hv_nz1) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (2 : K) ≠ 0)) hc2) hc2) hc2))⟩, by b1_jp⟩,
     ⟨⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (2 : K) ≠ 0)) hc1) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (2 : K) ≠ 0)) hc1) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (2 : K) ≠ 0)) hc1) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (by norm_num : (-1 : K) ≠ 0), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (by norm_num : (-1 : K) ≠ 0), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-3 : K) ≠ 0)) hv_nz1) hc2) hc2) (mul_ne_zero ((by norm_num : (4 : K) ≠ 0)) hc1)), by b1_om, by b1_om, by b1_eq⟩,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp⟩⟩

set_option linter.unusedVariables false in
set_option maxHeartbeats 1200000 in
private theorem c3a_deep_eq_R3_cond {K : Type u} [Field K] [CharZero K]
    (v₁ v₂ v₃ : ℤ) {c₁ c₂ : K}
    (hc1 : c₁ ≠ 0) (hc2 : c₂ ≠ 0)
    (hv1 : v₁ ≤ -2)
    (hv2 : v₂ = 2 * v₁ - 2)
    (hv3 : v₃ = 0)
    (hv_nz1 : ((v₁ : K) - (2 : K)) ≠ 0) :
    B1StepStgCond ⟨.XE (.TL), .XR, .XE (.TL), .XL, .XL, .XE (.TR), .XL, .XL, .XE (.TL), .XR, .XE (.TL), .XR, .XR, .XR, .XR, .XL⟩ (v₁) (2 * v₁ - 2) (0) c₁ c₂
      ⟨(-2 * v₁ + v₂), 0, (-v₂ + 2), (2 * v₁ - 2 * v₂)⟩ ⟨(-4 * v₁ + 2 * v₂), 0, (-2 * v₁ + 2), (2 * v₁ - 2 * v₂)⟩ ⟨(-4 * v₁ + 2 * v₂), 0, (-2 * v₁ + 2), (2 * v₁ - 2 * v₂)⟩
      ⟨⟨1, 1, [(1 : K)]⟩, ⟨1, 1, [(-c₁)]⟩, ⟨1, 0, [(((1 : K)) / (c₂))]⟩, ⟨1, 0, [(((-c₁)) / (c₂))]⟩⟩
      ⟨⟨1, 2, [(-(1 : K))]⟩, ⟨1, 1, [(((-c₁)) / ((6 : K)))]⟩, ⟨1, 1, [(((-(6 : K))) / (c₂))]⟩, ⟨1, 0, [(((-c₁)) / (c₂))]⟩⟩
      ⟨⟨1, 2, [(-(6 : K))]⟩, ⟨1, 1, [(-(2 : K) * c₁)]⟩, ⟨1, 1, [(((-(3 : K))) / (c₂))]⟩, ⟨1, 0, [(((-c₁)) / (c₂))]⟩⟩
      ⟨(-6 * v₁ + 3 * v₂), 0, (-4 * v₁ + v₂ + 2), (2 * v₁ - 2 * v₂)⟩ ⟨0, (4 * v₁ - v₂), (-2 * v₁ - v₂ + 2), (2 * v₁ - 2 * v₂)⟩ ⟨(-4 * v₁ + 2 * v₂), 0, (-2 * v₁ + 2), (2 * v₁ - 2 * v₂)⟩
      ⟨⟨1, 1, [(((-c₁)) / (c₂))]⟩,
       ⟨1, 2, [((c₁) / (c₂))]⟩,
       ⟨1, 2, [((((6 : K) * c₁)) / (c₂))]⟩,
       ⟨1, 3, [(-(1 : K))]⟩,
       ⟨1, 2, [(((-(6 : K))) / (c₂))]⟩,
       ⟨1, 2, [((((6 : K) * c₁)) / (c₂ * c₂))]⟩,
       ⟨1, 1, [((((3 : K) * c₁)) / (c₂ * c₂))]⟩,
       ⟨1, 0, [(((c₁ * c₁)) / (c₂ * c₂))]⟩,
       ⟨1, 5, [(((-(6 : K) * c₁)) / (c₂))]⟩,
       ⟨1, 2, [((((6 : K) * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂))]⟩,
       ⟨1, 3, [(((c₁ * c₁ * c₁)) / (c₂ * c₂))]⟩,
       ⟨1, 4, [(((-(2 : K) * c₁ * c₁)) / (c₂))]⟩,
       ⟨1, 3, [(((c₁ * c₁)) / (c₂))]⟩,
       ⟨1, 5, [(((-(6 : K) * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂))]⟩,
       ⟨1, 3, [c₁]⟩,
       ⟨1, 2, [((((6 : K) * c₁)) / (c₂))]⟩,
       ⟨1, -2, [(((c₂ * c₂)) / ((6 : K) * c₁))]⟩,
       ⟨1, -1, [((c₁) / ((3 : K)))]⟩,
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
       ⟨1, 2, [(((-(6 : K) * c₁)) / (c₂))]⟩,
       ⟨1, 2, [(-(6 : K))]⟩,
       ⟨1, 4, [((((36 : K) * c₁)) / (c₂))]⟩,
       ⟨1, 2, [((((6 : K) * c₁ * c₁)) / (c₂ * c₂))]⟩,
       ⟨1, 0, [(1 : K)]⟩,
       ⟨1, 0, [(((c₁ * c₁)) / (c₂ * c₂))]⟩,
       ⟨1, 1, [((((3 : K) * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂))]⟩,
       ⟨1, 1, [((((3 : K) * c₁ * c₁)) / (c₂ * c₂))]⟩,
       ⟨1, 1, [(((-(3 : K) * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂))]⟩,
       ⟨1, 3, [(((-(18 : K) * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 3, [(((-(18 : K) * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 5, [(((-(108 : K) * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 3, [(((-(18 : K) * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂))]⟩,
       ⟨1, 3, [(((-(18 : K) * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂))]⟩,
       ⟨1, 0, [(-(1 : K))]⟩,
       ⟨1, 2, [(-(6 : K))]⟩,
       ⟨1, 0, [(((-c₂)) / (c₁))]⟩,
       ⟨1, 0, [(-(1 : K))]⟩,
       ⟨1, -2, [(((-(1 : K))) / ((6 : K)))]⟩,
       ⟨1, 0, [(((-c₁)) / (c₂))]⟩,
       ⟨⟨1, 3, [(1 : K)]⟩, ⟨1, 1, [(((-c₁)) / ((6 : K)))]⟩, ⟨1, 2, [(((6 : K)) / (c₂))]⟩, ⟨1, 0, [(((-c₁)) / (c₂))]⟩⟩,
       ⟨⟨1, 0, [(-(1 : K))]⟩, ⟨1, -2, [((c₂) / ((6 : K)))]⟩, ⟨1, 2, [((((6 : K) * c₁)) / (c₂ * c₂))]⟩, ⟨1, 0, [(((-c₁)) / (c₂))]⟩⟩,
       ⟨⟨1, 2, [(-(6 : K))]⟩, ⟨1, 1, [(-(2 : K) * c₁)]⟩, ⟨1, 1, [(((-(3 : K))) / (c₂))]⟩, ⟨1, 0, [(((-c₁)) / (c₂))]⟩⟩⟩ := by
  dsimp (config := { zeta := true, beta := true, iota := true, proj := true }) only [B1StepStgCond]
  try generalize h__d1 : ((v₁ : K) - (2 : K)) = d__1 at *
  refine ⟨⟨by omega, by omega, by omega, by omega, by omega, by omega,
      by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
      by omega, by omega, by omega, by omega⟩,
     ⟨by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero ((by norm_num : (-6 : K) ≠ 0)) (hc2))⟩, by b1_jp,
      (by b1_om), by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero ((by norm_num : (3 : K) ≠ 0)) hc1) (mul_ne_zero (hc2) hc2))⟩, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (hc1) hc1) (hc2))⟩, by b1_jp,
      (by b1_om), by b1_jp⟩,
     ⟨⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-6 : K) ≠ 0)) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-6 : K) ≠ 0)) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-6 : K) ≠ 0)) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero ((by norm_num : (-6 : K) ≠ 0)) hc1) (hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero ((by norm_num : (-6 : K) ≠ 0)) hc1) (hc2)), by b1_om, by b1_om, by b1_eq⟩,
      by b1_jp,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (hc1) hc1) (mul_ne_zero (hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩⟩,
     ⟨by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev⟩,
     ⟨by b1_jp, (by b1_om), by b1_jp, by b1_jp,
      by b1_jp, ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (by norm_num : (1 : K) ≠ 0)⟩, by b1_jp,
      by b1_jp, by b1_jp, (by b1_om), by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-3 : K) ≠ 0)) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2))⟩, by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp⟩,
     ⟨⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (18 : K) ≠ 0)) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (18 : K) ≠ 0)) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (18 : K) ≠ 0)) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (by norm_num : (-1 : K) ≠ 0), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (by norm_num : (-6 : K) ≠ 0), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero ((by norm_num : (-1 : K) ≠ 0)) hc2) (hc1)), by b1_om, by b1_om, by b1_eq⟩,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp⟩⟩

set_option maxHeartbeats 1600000 in
theorem classB1_c3a_deep_eq_norm {K : Type u} [Field K] [CharZero K]
    {F₀ F₁ F₂ F₃ : RatFunc K} {v₁ v₂ v₃ : ℤ} {c₁ c₂ : K}
    (hc1 : c₁ ≠ 0) (hc2 : c₂ ≠ 0)
    (hF₀ : HasOrdVal F₀ 0 1) (hF₁ : HasOrdVal F₁ v₁ c₁)
    (hF₂ : HasOrdVal F₂ v₂ c₂) (hF₃ : HasOrdVal F₃ v₃ 1)
    (hv1 : v₁ ≤ -2) (hv2 : v₂ = 2 * v₁ - 2) (hv3 : v₃ = 0) :
    B1NormGoal F₀ F₁ F₂ F₃ := by
  rw [hv2] at hF₂
  rw [hv3] at hF₃
  have hv_nz1 : ((v₁ : K) - (2 : K)) ≠ 0 := by
    have heq : ((v₁ : K) - (2 : K)) = (((v₁ - (2 : ℤ)) : ℤ) : K) := by first | rfl | (push_cast; ring)
    rw [heq]; exact Int.cast_ne_zero.mpr (by omega)
  have hcM0 := c3a_deep_eq_M0_cond v₁ v₂ v₃ hc1 hc2 hv1 hv2 hv3 hv_nz1
  have hM0 := mkB1CurveBlockD_xtK hF₀ hF₁ hF₂ hF₃ 5 (by b1_om) (-v₂ + 2) (-2 * v₁ + v₂) 2 (by b1_om) 0 1
    (C_k := (((1 : K)) / (c₂))) (A_k := (1 : K)) (div_ne_zero ((by norm_num : (1 : K) ≠ 0)) (hc2)) (by norm_num : (1 : K) ≠ 0) (.XR) (.XL) hcM0.1 hcM0.2.1
    (2 * v₁ - 2 * v₂) 0 _ _ (by b1_om) (by b1_om) hcM0.2.2.1 hcM0.2.2.2
  have hcM1 := c3a_deep_eq_M1_cond v₁ v₂ v₃ hc1 hc2 hv1 hv2 hv3 hv_nz1
  have hM1 := mkB1CurveBlockD_xtK hF₀ hF₁ hF₂ hF₃ 5 (by b1_om) (-v₂ + 2) (-2 * v₁ + v₂) 2 (by b1_om) 0 1
    (C_k := (((2 : K)) / (c₂))) (A_k := (1 : K)) (div_ne_zero ((by norm_num : (2 : K) ≠ 0)) (hc2)) (by norm_num : (1 : K) ≠ 0) (.XR) (.XL) hcM1.1 hcM1.2.1
    (2 * v₁ - 2 * v₂) 0 _ _ (by b1_om) (by b1_om) hcM1.2.2.1 hcM1.2.2.2
  have hcM2 := c3a_deep_eq_M2_cond v₁ v₂ v₃ hc1 hc2 hv1 hv2 hv3 hv_nz1
  have hM2 := mkB1CurveBlockD_xtK hF₀ hF₁ hF₂ hF₃ 5 (by b1_om) (-v₂ + 2) (-2 * v₁ + v₂) 2 (by b1_om) 0 1
    (C_k := (((1 : K)) / (c₂))) (A_k := (2 : K)) (div_ne_zero ((by norm_num : (1 : K) ≠ 0)) (hc2)) (by norm_num : (2 : K) ≠ 0) (.XR) (.XL) hcM2.1 hcM2.2.1
    (2 * v₁ - 2 * v₂) 0 _ _ (by b1_om) (by b1_om) hcM2.2.2.1 hcM2.2.2.2
  have hcM3 := c3a_deep_eq_M3_cond v₁ v₂ v₃ hc1 hc2 hv1 hv2 hv3 hv_nz1
  have hM3 := mkB1CurveBlockD_xtK hF₀ hF₁ hF₂ hF₃ 5 (by b1_om) (-v₂ + 2) (-2 * v₁ + v₂) 2 (by b1_om) 0 1
    (C_k := (((3 : K)) / (c₂))) (A_k := (1 : K)) (div_ne_zero ((by norm_num : (3 : K) ≠ 0)) (hc2)) (by norm_num : (1 : K) ≠ 0) (.XR) (.XL) hcM3.1 hcM3.2.1
    (2 * v₁ - 2 * v₂) 0 _ _ (by b1_om) (by b1_om) hcM3.2.2.1 hcM3.2.2.2
  have hcM4 := c3a_deep_eq_M4_cond v₁ v₂ v₃ hc1 hc2 hv1 hv2 hv3 hv_nz1
  have hM4 := mkB1CurveBlockD_xtK hF₀ hF₁ hF₂ hF₃ 5 (by b1_om) (-v₂ + 2) (-2 * v₁ + v₂) 2 (by b1_om) 0 1
    (C_k := (((1 : K)) / (c₂))) (A_k := (3 : K)) (div_ne_zero ((by norm_num : (1 : K) ≠ 0)) (hc2)) (by norm_num : (3 : K) ≠ 0) (.XR) (.XL) hcM4.1 hcM4.2.1
    (2 * v₁ - 2 * v₂) 0 _ _ (by b1_om) (by b1_om) hcM4.2.2.1 hcM4.2.2.2
  have hcM5 := c3a_deep_eq_M5_cond v₁ v₂ v₃ hc1 hc2 hv1 hv2 hv3 hv_nz1
  have hM5 := mkB1CurveBlockD_xtK hF₀ hF₁ hF₂ hF₃ 5 (by b1_om) (-v₂ + 2) (-2 * v₁ + v₂) 2 (by b1_om) 0 1
    (C_k := (((2 : K)) / (c₂))) (A_k := (3 : K)) (div_ne_zero ((by norm_num : (2 : K) ≠ 0)) (hc2)) (by norm_num : (3 : K) ≠ 0) (.XR) (.XL) hcM5.1 hcM5.2.1
    (2 * v₁ - 2 * v₂) 0 _ _ (by b1_om) (by b1_om) hcM5.2.2.1 hcM5.2.2.2
  have hL0 := b1_step_ord_xt_staged hF₀ hF₁ hF₂ hF₃ hM0.2.2 hM1.2.2 hM2.2.2 _ _ _ _ _ (c3a_deep_eq_L0_cond v₁ v₂ v₃ hc1 hc2 hv1 hv2 hv3 hv_nz1)
  have hL1 := b1_step_ord_xt_staged hF₀ hF₁ hF₂ hF₃ hL0.2.1 hM3.2.2 hM4.2.2 _ _ _ _ _ (c3a_deep_eq_L1_cond v₁ v₂ v₃ hc1 hc2 hv1 hv2 hv3 hv_nz1)
  have hL2 := b1_step_ord_xt_staged hF₀ hF₁ hF₂ hF₃ hL0.2.2.1 hL1.2.2.1 hM5.2.2 _ _ _ _ _ (c3a_deep_eq_L2_cond v₁ v₂ v₃ hc1 hc2 hv1 hv2 hv3 hv_nz1)
  have hL3 := b1_step_ord_xt_staged hF₀ hF₁ hF₂ hF₃ hL0.2.2.2 hL1.2.2.2 hL2.2.2.2 _ _ _ _ _ (c3a_deep_eq_L3_cond v₁ v₂ v₃ hc1 hc2 hv1 hv2 hv3 hv_nz1)
  have hR0 := b1_step_ord_xt_staged hF₀ hF₁ hF₂ hF₃ hM2.2.2 hM4.2.2 hM5.2.2 _ _ _ _ _ (c3a_deep_eq_R0_cond v₁ v₂ v₃ hc1 hc2 hv1 hv2 hv3 hv_nz1)
  have hR1 := b1_step_ord_xt_staged hF₀ hF₁ hF₂ hF₃ hM1.2.2 hM3.2.2 hR0.2.2.2 _ _ _ _ _ (c3a_deep_eq_R1_cond v₁ v₂ v₃ hc1 hc2 hv1 hv2 hv3 hv_nz1)
  have hR2 := b1_step_ord_xt_staged hF₀ hF₁ hF₂ hF₃ hM0.2.2 hR1.2.2.1 hR0.2.2.1 _ _ _ _ _ (c3a_deep_eq_R2_cond v₁ v₂ v₃ hc1 hc2 hv1 hv2 hv3 hv_nz1)
  have hR3 := b1_step_ord_xt_staged hF₀ hF₁ hF₂ hF₃ hR2.2.1 hR1.2.1 hR0.2.1 _ _ _ _ _ (c3a_deep_eq_R3_cond v₁ v₂ v₃ hc1 hc2 hv1 hv2 hv3 hv_nz1)
  refine finish_xt_chamber ⟨hM0.1, hM0.2.1⟩ ⟨hM1.1, hM1.2.1⟩ ⟨hM2.1, hM2.2.1⟩
    ⟨hM3.1, hM3.2.1⟩ ⟨hM4.1, hM4.2.1⟩ ⟨hM5.1, hM5.2.1⟩
    hL0.1 hL1.1 hL2.1 hL3.1 hR0.1 hR1.1 hR2.1 hR3.1 3 0 1 ?_
  simp only [leftPath, rightPath, step₁₂₃, step₁₂₄, step₁₃₄, step₂₃₄, onTriple, readTriple,
    Function.update_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Fin.isValue, Fin.reduceEq, ↓reduceIte]
  exact pgl2_of_ord_neK hL2.2.2.1 hR2.2.2.1 0 1 (by dsimp; omega)

set_option linter.unusedVariables false in
private theorem c3a_deep_lt_M0_cond {K : Type u} [Field K] [CharZero K]
    (v₁ v₂ v₃ : ℤ) {c₁ c₂ : K}
    (hc1 : c₁ ≠ 0) (hc2 : c₂ ≠ 0)
    (hv1 : v₁ ≤ -2)
    (hv2 : v₂ ≤ -2)
    (hv3 : v₃ = 0)
    (hcmp : 0 < 2 * v₁ - v₂ - 2)
    (hv_nz1 : ((v₁ : K) - (v₂ : K)) ≠ 0) :
    XTCondQ (.XR) 0 ((v₂) * 2 + (-v₂ + 2)) ⟨5, 0, [1]⟩ ⟨5, 0, [c₂ * ((((1 : K)) / (c₂)))]⟩ ∧
    XTCondQ (.XL) (match (.XR : XTMode) with | .XL => 0 | .XR => (v₂) * 2 + (-v₂ + 2) | .XE _ => 0) ((0) * 2 + (-2 * v₁ + v₂))
      (xtAddJ (.XR) ⟨5, 0, [1]⟩ ⟨5, 0, [c₂ * ((((1 : K)) / (c₂)))]⟩) ⟨5, 1, [(1 : K)]⟩ ∧
    JPDivOK ⟨5, 0, [-(c₁ * ((((1 : K)) / (c₂))))]⟩ (xtAddJ (.XL) (xtAddJ (.XR) ⟨5, 0, [1]⟩ ⟨5, 0, [c₂ * ((((1 : K)) / (c₂)))]⟩) ⟨5, 1, [(1 : K)]⟩) ⟨3, 0, [(((-c₁)) / (c₂))]⟩ ∧
    JPDivOK (jpMul ⟨5, 1, [(1 : K)]⟩ ⟨3, 0, [(((-c₁)) / (c₂))]⟩) ⟨5, 0, [(((1 : K)) / (c₂))]⟩ ⟨3, 1, [(-c₁)]⟩ := by
  try generalize h__d1 : ((v₁ : K) - (v₂ : K)) = d__1 at *
  refine ⟨(by b1_om), (by b1_om),
    ⟨by b1_om, by b1_nz_goal (by norm_num : (1 : K) ≠ 0), by b1_om, by b1_om, by b1_eq⟩,
    ⟨by b1_om, by b1_nz_goal (div_ne_zero ((by norm_num : (1 : K) ≠ 0)) (hc2)), by b1_om, by b1_om, by b1_eq⟩⟩

set_option linter.unusedVariables false in
private theorem c3a_deep_lt_M1_cond {K : Type u} [Field K] [CharZero K]
    (v₁ v₂ v₃ : ℤ) {c₁ c₂ : K}
    (hc1 : c₁ ≠ 0) (hc2 : c₂ ≠ 0)
    (hv1 : v₁ ≤ -2)
    (hv2 : v₂ ≤ -2)
    (hv3 : v₃ = 0)
    (hcmp : 0 < 2 * v₁ - v₂ - 2)
    (hv_nz1 : ((v₁ : K) - (v₂ : K)) ≠ 0) :
    XTCondQ (.XR) 0 ((v₂) * 2 + (-v₂ + 2)) ⟨5, 0, [1]⟩ ⟨5, 0, [c₂ * ((((2 : K)) / (c₂)))]⟩ ∧
    XTCondQ (.XL) (match (.XR : XTMode) with | .XL => 0 | .XR => (v₂) * 2 + (-v₂ + 2) | .XE _ => 0) ((0) * 2 + (-2 * v₁ + v₂))
      (xtAddJ (.XR) ⟨5, 0, [1]⟩ ⟨5, 0, [c₂ * ((((2 : K)) / (c₂)))]⟩) ⟨5, 1, [(1 : K)]⟩ ∧
    JPDivOK ⟨5, 0, [-(c₁ * ((((2 : K)) / (c₂))))]⟩ (xtAddJ (.XL) (xtAddJ (.XR) ⟨5, 0, [1]⟩ ⟨5, 0, [c₂ * ((((2 : K)) / (c₂)))]⟩) ⟨5, 1, [(1 : K)]⟩) ⟨3, 0, [(((-c₁)) / (c₂))]⟩ ∧
    JPDivOK (jpMul ⟨5, 1, [(1 : K)]⟩ ⟨3, 0, [(((-c₁)) / (c₂))]⟩) ⟨5, 0, [(((2 : K)) / (c₂))]⟩ ⟨3, 1, [(((-c₁)) / ((2 : K)))]⟩ := by
  try generalize h__d1 : ((v₁ : K) - (v₂ : K)) = d__1 at *
  refine ⟨(by b1_om), (by b1_om),
    ⟨by b1_om, by b1_nz_goal (by norm_num : (2 : K) ≠ 0), by b1_om, by b1_om, by b1_eq⟩,
    ⟨by b1_om, by b1_nz_goal (div_ne_zero ((by norm_num : (2 : K) ≠ 0)) (hc2)), by b1_om, by b1_om, by b1_eq⟩⟩

set_option linter.unusedVariables false in
private theorem c3a_deep_lt_M2_cond {K : Type u} [Field K] [CharZero K]
    (v₁ v₂ v₃ : ℤ) {c₁ c₂ : K}
    (hc1 : c₁ ≠ 0) (hc2 : c₂ ≠ 0)
    (hv1 : v₁ ≤ -2)
    (hv2 : v₂ ≤ -2)
    (hv3 : v₃ = 0)
    (hcmp : 0 < 2 * v₁ - v₂ - 2)
    (hv_nz1 : ((v₁ : K) - (v₂ : K)) ≠ 0) :
    XTCondQ (.XR) 0 ((v₂) * 2 + (-v₂ + 2)) ⟨5, 0, [1]⟩ ⟨5, 0, [c₂ * ((((1 : K)) / (c₂)))]⟩ ∧
    XTCondQ (.XL) (match (.XR : XTMode) with | .XL => 0 | .XR => (v₂) * 2 + (-v₂ + 2) | .XE _ => 0) ((0) * 2 + (-2 * v₁ + v₂))
      (xtAddJ (.XR) ⟨5, 0, [1]⟩ ⟨5, 0, [c₂ * ((((1 : K)) / (c₂)))]⟩) ⟨5, 1, [(2 : K)]⟩ ∧
    JPDivOK ⟨5, 0, [-(c₁ * ((((1 : K)) / (c₂))))]⟩ (xtAddJ (.XL) (xtAddJ (.XR) ⟨5, 0, [1]⟩ ⟨5, 0, [c₂ * ((((1 : K)) / (c₂)))]⟩) ⟨5, 1, [(2 : K)]⟩) ⟨3, 0, [(((-c₁)) / (c₂))]⟩ ∧
    JPDivOK (jpMul ⟨5, 1, [(2 : K)]⟩ ⟨3, 0, [(((-c₁)) / (c₂))]⟩) ⟨5, 0, [(((1 : K)) / (c₂))]⟩ ⟨3, 1, [(-(2 : K) * c₁)]⟩ := by
  try generalize h__d1 : ((v₁ : K) - (v₂ : K)) = d__1 at *
  refine ⟨(by b1_om), (by b1_om),
    ⟨by b1_om, by b1_nz_goal (by norm_num : (1 : K) ≠ 0), by b1_om, by b1_om, by b1_eq⟩,
    ⟨by b1_om, by b1_nz_goal (div_ne_zero ((by norm_num : (1 : K) ≠ 0)) (hc2)), by b1_om, by b1_om, by b1_eq⟩⟩

set_option linter.unusedVariables false in
private theorem c3a_deep_lt_M3_cond {K : Type u} [Field K] [CharZero K]
    (v₁ v₂ v₃ : ℤ) {c₁ c₂ : K}
    (hc1 : c₁ ≠ 0) (hc2 : c₂ ≠ 0)
    (hv1 : v₁ ≤ -2)
    (hv2 : v₂ ≤ -2)
    (hv3 : v₃ = 0)
    (hcmp : 0 < 2 * v₁ - v₂ - 2)
    (hv_nz1 : ((v₁ : K) - (v₂ : K)) ≠ 0) :
    XTCondQ (.XR) 0 ((v₂) * 2 + (-v₂ + 2)) ⟨5, 0, [1]⟩ ⟨5, 0, [c₂ * ((((3 : K)) / (c₂)))]⟩ ∧
    XTCondQ (.XL) (match (.XR : XTMode) with | .XL => 0 | .XR => (v₂) * 2 + (-v₂ + 2) | .XE _ => 0) ((0) * 2 + (-2 * v₁ + v₂))
      (xtAddJ (.XR) ⟨5, 0, [1]⟩ ⟨5, 0, [c₂ * ((((3 : K)) / (c₂)))]⟩) ⟨5, 1, [(1 : K)]⟩ ∧
    JPDivOK ⟨5, 0, [-(c₁ * ((((3 : K)) / (c₂))))]⟩ (xtAddJ (.XL) (xtAddJ (.XR) ⟨5, 0, [1]⟩ ⟨5, 0, [c₂ * ((((3 : K)) / (c₂)))]⟩) ⟨5, 1, [(1 : K)]⟩) ⟨3, 0, [(((-c₁)) / (c₂))]⟩ ∧
    JPDivOK (jpMul ⟨5, 1, [(1 : K)]⟩ ⟨3, 0, [(((-c₁)) / (c₂))]⟩) ⟨5, 0, [(((3 : K)) / (c₂))]⟩ ⟨3, 1, [(((-c₁)) / ((3 : K)))]⟩ := by
  try generalize h__d1 : ((v₁ : K) - (v₂ : K)) = d__1 at *
  refine ⟨(by b1_om), (by b1_om),
    ⟨by b1_om, by b1_nz_goal (by norm_num : (3 : K) ≠ 0), by b1_om, by b1_om, by b1_eq⟩,
    ⟨by b1_om, by b1_nz_goal (div_ne_zero ((by norm_num : (3 : K) ≠ 0)) (hc2)), by b1_om, by b1_om, by b1_eq⟩⟩

set_option linter.unusedVariables false in
private theorem c3a_deep_lt_M4_cond {K : Type u} [Field K] [CharZero K]
    (v₁ v₂ v₃ : ℤ) {c₁ c₂ : K}
    (hc1 : c₁ ≠ 0) (hc2 : c₂ ≠ 0)
    (hv1 : v₁ ≤ -2)
    (hv2 : v₂ ≤ -2)
    (hv3 : v₃ = 0)
    (hcmp : 0 < 2 * v₁ - v₂ - 2)
    (hv_nz1 : ((v₁ : K) - (v₂ : K)) ≠ 0) :
    XTCondQ (.XR) 0 ((v₂) * 2 + (-v₂ + 2)) ⟨5, 0, [1]⟩ ⟨5, 0, [c₂ * ((((1 : K)) / (c₂)))]⟩ ∧
    XTCondQ (.XL) (match (.XR : XTMode) with | .XL => 0 | .XR => (v₂) * 2 + (-v₂ + 2) | .XE _ => 0) ((0) * 2 + (-2 * v₁ + v₂))
      (xtAddJ (.XR) ⟨5, 0, [1]⟩ ⟨5, 0, [c₂ * ((((1 : K)) / (c₂)))]⟩) ⟨5, 1, [(3 : K)]⟩ ∧
    JPDivOK ⟨5, 0, [-(c₁ * ((((1 : K)) / (c₂))))]⟩ (xtAddJ (.XL) (xtAddJ (.XR) ⟨5, 0, [1]⟩ ⟨5, 0, [c₂ * ((((1 : K)) / (c₂)))]⟩) ⟨5, 1, [(3 : K)]⟩) ⟨3, 0, [(((-c₁)) / (c₂))]⟩ ∧
    JPDivOK (jpMul ⟨5, 1, [(3 : K)]⟩ ⟨3, 0, [(((-c₁)) / (c₂))]⟩) ⟨5, 0, [(((1 : K)) / (c₂))]⟩ ⟨3, 1, [(-(3 : K) * c₁)]⟩ := by
  try generalize h__d1 : ((v₁ : K) - (v₂ : K)) = d__1 at *
  refine ⟨(by b1_om), (by b1_om),
    ⟨by b1_om, by b1_nz_goal (by norm_num : (1 : K) ≠ 0), by b1_om, by b1_om, by b1_eq⟩,
    ⟨by b1_om, by b1_nz_goal (div_ne_zero ((by norm_num : (1 : K) ≠ 0)) (hc2)), by b1_om, by b1_om, by b1_eq⟩⟩

set_option linter.unusedVariables false in
private theorem c3a_deep_lt_M5_cond {K : Type u} [Field K] [CharZero K]
    (v₁ v₂ v₃ : ℤ) {c₁ c₂ : K}
    (hc1 : c₁ ≠ 0) (hc2 : c₂ ≠ 0)
    (hv1 : v₁ ≤ -2)
    (hv2 : v₂ ≤ -2)
    (hv3 : v₃ = 0)
    (hcmp : 0 < 2 * v₁ - v₂ - 2)
    (hv_nz1 : ((v₁ : K) - (v₂ : K)) ≠ 0) :
    XTCondQ (.XR) 0 ((v₂) * 2 + (-v₂ + 2)) ⟨5, 0, [1]⟩ ⟨5, 0, [c₂ * ((((2 : K)) / (c₂)))]⟩ ∧
    XTCondQ (.XL) (match (.XR : XTMode) with | .XL => 0 | .XR => (v₂) * 2 + (-v₂ + 2) | .XE _ => 0) ((0) * 2 + (-2 * v₁ + v₂))
      (xtAddJ (.XR) ⟨5, 0, [1]⟩ ⟨5, 0, [c₂ * ((((2 : K)) / (c₂)))]⟩) ⟨5, 1, [(3 : K)]⟩ ∧
    JPDivOK ⟨5, 0, [-(c₁ * ((((2 : K)) / (c₂))))]⟩ (xtAddJ (.XL) (xtAddJ (.XR) ⟨5, 0, [1]⟩ ⟨5, 0, [c₂ * ((((2 : K)) / (c₂)))]⟩) ⟨5, 1, [(3 : K)]⟩) ⟨3, 0, [(((-c₁)) / (c₂))]⟩ ∧
    JPDivOK (jpMul ⟨5, 1, [(3 : K)]⟩ ⟨3, 0, [(((-c₁)) / (c₂))]⟩) ⟨5, 0, [(((2 : K)) / (c₂))]⟩ ⟨3, 1, [(((-(3 : K) * c₁)) / ((2 : K)))]⟩ := by
  try generalize h__d1 : ((v₁ : K) - (v₂ : K)) = d__1 at *
  refine ⟨(by b1_om), (by b1_om),
    ⟨by b1_om, by b1_nz_goal (by norm_num : (2 : K) ≠ 0), by b1_om, by b1_om, by b1_eq⟩,
    ⟨by b1_om, by b1_nz_goal (div_ne_zero ((by norm_num : (2 : K) ≠ 0)) (hc2)), by b1_om, by b1_om, by b1_eq⟩⟩

set_option linter.unusedVariables false in
set_option maxHeartbeats 1200000 in
private theorem c3a_deep_lt_L0_cond {K : Type u} [Field K] [CharZero K]
    (v₁ v₂ v₃ : ℤ) {c₁ c₂ : K}
    (hc1 : c₁ ≠ 0) (hc2 : c₂ ≠ 0)
    (hv1 : v₁ ≤ -2)
    (hv2 : v₂ ≤ -2)
    (hv3 : v₃ = 0)
    (hcmp : 0 < 2 * v₁ - v₂ - 2)
    (hv_nz1 : ((v₁ : K) - (v₂ : K)) ≠ 0) :
    B1StepStgCond ⟨.XE (.TL), .XR, .XE (.TL), .XL, .XL, .XE (.TR), .XL, .XL, .XL, .XR, .XL, .XR, .XR, .XR, .XR, .XL⟩ (v₁) (v₂) (0) c₁ c₂
      ⟨(-2 * v₁ + v₂), 0, (-v₂ + 2), (2 * v₁ - 2 * v₂)⟩ ⟨(-2 * v₁ + v₂), 0, (-v₂ + 2), (2 * v₁ - 2 * v₂)⟩ ⟨(-2 * v₁ + v₂), 0, (-v₂ + 2), (2 * v₁ - 2 * v₂)⟩
      ⟨⟨5, 1, [(1 : K)]⟩, ⟨3, 1, [(-c₁)]⟩, ⟨5, 0, [(((1 : K)) / (c₂))]⟩, ⟨3, 0, [(((-c₁)) / (c₂))]⟩⟩
      ⟨⟨5, 1, [(1 : K)]⟩, ⟨3, 1, [(((-c₁)) / ((2 : K)))]⟩, ⟨5, 0, [(((2 : K)) / (c₂))]⟩, ⟨3, 0, [(((-c₁)) / (c₂))]⟩⟩
      ⟨⟨5, 1, [(2 : K)]⟩, ⟨3, 1, [(-(2 : K) * c₁)]⟩, ⟨5, 0, [(((1 : K)) / (c₂))]⟩, ⟨3, 0, [(((-c₁)) / (c₂))]⟩⟩
      ⟨(-4 * v₁ + 2 * v₂), 0, (-2 * v₁ + 2), (2 * v₁ - 2 * v₂)⟩ ⟨0, 2 * v₁, (-2 * v₂ + 2), (2 * v₁ - 2 * v₂)⟩ ⟨(-2 * v₁ + v₂), 0, (-v₂ + 2), (2 * v₁ - 2 * v₂)⟩
      ⟨⟨3, 1, [(((-c₁)) / (c₂))]⟩,
       ⟨3, 1, [(((-c₁)) / (c₂))]⟩,
       ⟨3, 1, [(((-(2 : K) * c₁)) / (c₂))]⟩,
       ⟨3, 2, [(1 : K)]⟩,
       ⟨3, 1, [(((2 : K)) / (c₂)), (((-(4 : K) * c₁)) / (c₂))]⟩,
       ⟨3, 1, [(((-(2 : K) * c₁)) / (c₂ * c₂))]⟩,
       ⟨3, 0, [(((-c₁)) / (c₂ * c₂)), ((((2 : K) * c₁ * c₁)) / (c₂ * c₂))]⟩,
       ⟨3, 0, [(((c₁ * c₁)) / (c₂ * c₂))]⟩,
       ⟨3, 3, [(((-(2 : K) * c₁)) / (c₂))]⟩,
       ⟨3, 1, [(((-(2 : K) * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂))]⟩,
       ⟨3, 2, [(((-c₁ * c₁ * c₁)) / (c₂ * c₂))]⟩,
       ⟨3, 3, [((((2 : K) * c₁ * c₁)) / (c₂))]⟩,
       ⟨3, 2, [(((-c₁ * c₁)) / (c₂)), (((-(2 : K) * c₁ * c₁ * c₁)) / (c₂))]⟩,
       ⟨3, 3, [(((-(2 : K) * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂))]⟩,
       ⟨3, 2, [(-c₁)]⟩,
       ⟨3, 1, [(((-(2 : K) * c₁)) / (c₂))]⟩,
       ⟨3, -1, [(((-c₂ * c₂)) / ((2 : K) * c₁)), (-c₂ * c₂)]⟩,
       ⟨3, 0, [(-c₁)]⟩,
       ⟨3, 0, [(1 : K), (-(2 : K) * c₁)]⟩,
       ⟨3, 0, [(1 : K), ((2 : K) * c₁)]⟩,
       ⟨3, 0, [(1 : K), (-(2 : K) * c₁)]⟩,
       ⟨3, 0, [c₁, (-(2 : K) * (v₁ : K) * c₁ * c₁), ((2 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ - (2 : K) * (v₁ : K) * c₁ * c₁ * c₁)]⟩,
       ⟨3, 0, [c₂, (-(2 : K) * (v₂ : K) * c₁ * c₂), ((2 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₂ - (2 : K) * (v₂ : K) * c₁ * c₁ * c₂)]⟩,
       ⟨1, 0, [(1 : K)]⟩,
       ⟨1, 0, [c₁]⟩,
       ⟨1, 0, [c₂]⟩,
       ⟨3, 0, [(1 : K)]⟩,
       ⟨1, 0, [c₁]⟩,
       ⟨3, 0, [c₂, (-(2 : K) * (v₂ : K) * c₁ * c₂), ((2 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₂ - (2 : K) * (v₂ : K) * c₁ * c₁ * c₂)]⟩,
       ⟨1, 0, [(1 : K)]⟩,
       ⟨3, 1, [((((2 : K) * c₁)) / (c₂)), (((-(4 : K) * (v₁ : K) * c₁ * c₁ - (4 : K) * c₁ * c₁)) / (c₂)), ((((4 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ + (4 : K) * (v₁ : K) * c₁ * c₁ * c₁)) / (c₂))]⟩,
       ⟨3, 1, [(2 : K), (-(4 : K) * (v₂ : K) * c₁ - (4 : K) * c₁), ((4 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ + (4 : K) * (v₂ : K) * c₁ * c₁)]⟩,
       ⟨3, 2, [((((4 : K) * c₁)) / (c₂)), (((-(8 : K) * (v₂ : K) * c₁ * c₁ - (8 : K) * c₁ * c₁)) / (c₂)), ((((8 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ + (8 : K) * (v₂ : K) * c₁ * c₁ * c₁)) / (c₂))]⟩,
       ⟨1, 1, [(((-(2 : K) * c₁ * c₁)) / (c₂ * c₂))]⟩,
       ⟨3, 0, [(1 : K)]⟩,
       ⟨1, 0, [(((c₁ * c₁)) / (c₂ * c₂))]⟩,
       ⟨3, 0, [(((-c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂)), ((((2 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (2 : K) * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂)), (((-(2 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (2 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂))]⟩,
       ⟨1, 0, [(((-c₁ * c₁)) / (c₂ * c₂))]⟩,
       ⟨3, 0, [(((c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂)), (((-(2 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (2 : K) * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂)), ((((2 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (2 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂))]⟩,
       ⟨3, 1, [(((-(2 : K) * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂ * c₂)), ((((4 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (4 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (8 : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂ * c₂)), (((-(4 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (8 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (12 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (4 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (12 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (8 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨3, 1, [(((-(2 : K) * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂ * c₂)), ((((4 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (4 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (8 : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂ * c₂)), (((-(4 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (8 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (12 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (4 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (12 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (8 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨3, 2, [((((4 : K) * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂ * c₂)), (((-(16 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (16 : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂ * c₂)), ((((32 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (48 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (16 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 1, [(((-(2 : K) * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂))]⟩,
       ⟨1, 1, [(((-(2 : K) * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂))]⟩,
       ⟨3, 0, [(-(1 : K))]⟩,
       ⟨3, 1, [(2 : K), ((4 : K) * (v₁ : K) * c₁ - (4 : K) * (v₂ : K) * c₁), ((4 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ - (8 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ + (4 : K) * (v₁ : K) * c₁ * c₁ + (4 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ - (4 : K) * (v₂ : K) * c₁ * c₁)]⟩,
       ⟨1, 0, [(((-c₂)) / (c₁))]⟩,
       ⟨3, 0, [(-(1 : K))]⟩,
       ⟨3, -1, [(((1 : K)) / ((2 : K))), (-(v₁ : K) * c₁ + (v₂ : K) * c₁), ((v₁ : K) * (v₁ : K) * c₁ * c₁ - (2 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ - (v₁ : K) * c₁ * c₁ + (v₂ : K) * (v₂ : K) * c₁ * c₁ + (v₂ : K) * c₁ * c₁)]⟩,
       ⟨1, 0, [(((-c₁)) / (c₂))]⟩,
       ⟨⟨3, 2, [(-(1 : K))]⟩, ⟨2, 1, [(((-c₁)) / ((2 : K))), ((v₁ : K) * c₁ * c₁ - (v₂ : K) * c₁ * c₁)]⟩, ⟨1, 1, [(((-(2 : K))) / (c₂))]⟩, ⟨3, 0, [(((-c₁)) / (c₂)), ((((2 : K) * (v₁ : K) * c₁ * c₁ - (2 : K) * (v₂ : K) * c₁ * c₁)) / (c₂)), (((-(2 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ + (4 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ + (2 : K) * (v₁ : K) * c₁ * c₁ * c₁ - (2 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ - (2 : K) * (v₂ : K) * c₁ * c₁ * c₁)) / (c₂))]⟩⟩,
       ⟨⟨1, 0, [(-(1 : K))]⟩, ⟨1, -1, [(((-c₂)) / ((2 : K)))]⟩, ⟨1, 1, [(((-(2 : K) * c₁)) / (c₂ * c₂))]⟩, ⟨1, 0, [(((-c₁)) / (c₂))]⟩⟩,
       ⟨⟨1, 1, [(2 : K)]⟩, ⟨1, 1, [(-(2 : K) * c₁)]⟩, ⟨1, 0, [(((1 : K)) / (c₂))]⟩, ⟨1, 0, [(((-c₁)) / (c₂))]⟩⟩⟩ := by
  dsimp (config := { zeta := true, beta := true, iota := true, proj := true }) only [B1StepStgCond]
  try generalize h__d1 : ((v₁ : K) - (v₂ : K)) = d__1 at *
  refine ⟨⟨by omega, by omega, by omega, by omega, by omega, by omega,
      by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
      by omega, by omega, by omega, by omega⟩,
     ⟨by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero ((by norm_num : (2 : K) ≠ 0)) (hc2))⟩, by b1_jp,
      (by b1_om), by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero ((by norm_num : (-1 : K) ≠ 0)) hc1) (mul_ne_zero (hc2) hc2))⟩, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-1 : K) ≠ 0)) hc1) hc1) (hc2))⟩, by b1_jp,
      (by b1_om), by b1_jp⟩,
     ⟨⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-2 : K) ≠ 0)) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-2 : K) ≠ 0)) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-2 : K) ≠ 0)) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero ((by norm_num : (-2 : K) ≠ 0)) hc1) (hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero ((by norm_num : (-2 : K) ≠ 0)) hc1) (hc2)), by b1_om, by b1_om, by b1_eq⟩,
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
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp⟩,
     ⟨⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (2 : K) ≠ 0)) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (2 : K) ≠ 0)) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (2 : K) ≠ 0)) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (by norm_num : (-1 : K) ≠ 0), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (by norm_num : (2 : K) ≠ 0), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero ((by norm_num : (-1 : K) ≠ 0)) hc2) (hc1)), by b1_om, by b1_om, by b1_eq⟩,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp⟩⟩

set_option linter.unusedVariables false in
set_option maxHeartbeats 1200000 in
private theorem c3a_deep_lt_L1_cond {K : Type u} [Field K] [CharZero K]
    (v₁ v₂ v₃ : ℤ) {c₁ c₂ : K}
    (hc1 : c₁ ≠ 0) (hc2 : c₂ ≠ 0)
    (hv1 : v₁ ≤ -2)
    (hv2 : v₂ ≤ -2)
    (hv3 : v₃ = 0)
    (hcmp : 0 < 2 * v₁ - v₂ - 2)
    (hv_nz1 : ((v₁ : K) - (v₂ : K)) ≠ 0) :
    B1StepStgCond ⟨.XE (.TL), .XR, .XE (.TL), .XL, .XL, .XE (.TR), .XL, .XL, .XR, .XR, .XE (.TE 2), .XR, .XR, .XR, .XR, .XL⟩ (v₁) (v₂) (0) c₁ c₂
      ⟨(-4 * v₁ + 2 * v₂), 0, (-2 * v₁ + 2), (2 * v₁ - 2 * v₂)⟩ ⟨(-2 * v₁ + v₂), 0, (-v₂ + 2), (2 * v₁ - 2 * v₂)⟩ ⟨(-2 * v₁ + v₂), 0, (-v₂ + 2), (2 * v₁ - 2 * v₂)⟩
      ⟨⟨3, 2, [(-(1 : K))]⟩, ⟨2, 1, [(((-c₁)) / ((2 : K))), ((v₁ : K) * c₁ * c₁ - (v₂ : K) * c₁ * c₁)]⟩, ⟨1, 1, [(((-(2 : K))) / (c₂))]⟩, ⟨3, 0, [(((-c₁)) / (c₂)), ((((2 : K) * (v₁ : K) * c₁ * c₁ - (2 : K) * (v₂ : K) * c₁ * c₁)) / (c₂)), (((-(2 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ + (4 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ + (2 : K) * (v₁ : K) * c₁ * c₁ * c₁ - (2 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ - (2 : K) * (v₂ : K) * c₁ * c₁ * c₁)) / (c₂))]⟩⟩
      ⟨⟨5, 1, [(1 : K)]⟩, ⟨3, 1, [(((-c₁)) / ((3 : K)))]⟩, ⟨5, 0, [(((3 : K)) / (c₂))]⟩, ⟨3, 0, [(((-c₁)) / (c₂))]⟩⟩
      ⟨⟨5, 1, [(3 : K)]⟩, ⟨3, 1, [(-(3 : K) * c₁)]⟩, ⟨5, 0, [(((1 : K)) / (c₂))]⟩, ⟨3, 0, [(((-c₁)) / (c₂))]⟩⟩
      ⟨(-4 * v₁ + 2 * v₂ - 2), 0, (-2 * v₁), (2 * v₁ - 2 * v₂)⟩ ⟨(-2 * v₁ + v₂ + 2), (2 * v₁ + 2), (-2 * v₁ - v₂ + 2), (2 * v₁ - 2 * v₂)⟩ ⟨(-2 * v₁ + v₂), 0, (-v₂ + 2), (2 * v₁ - 2 * v₂)⟩
      ⟨⟨3, 2, [((c₁) / (c₂)), (((-(2 : K) * (v₁ : K) * c₁ * c₁ + (2 : K) * (v₂ : K) * c₁ * c₁)) / (c₂)), ((((2 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ - (4 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ - (2 : K) * (v₁ : K) * c₁ * c₁ * c₁ + (2 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ + (2 : K) * (v₂ : K) * c₁ * c₁ * c₁)) / (c₂))]⟩,
       ⟨3, 1, [(((-c₁)) / (c₂))]⟩,
       ⟨3, 1, [(((-(3 : K) * c₁)) / (c₂))]⟩,
       ⟨1, 3, [(-(1 : K))]⟩,
       ⟨1, 2, [(((-(6 : K))) / (c₂))]⟩,
       ⟨3, 2, [((((3 : K) * c₁)) / (c₂ * c₂))]⟩,
       ⟨3, 0, [(((-c₁)) / (c₂ * c₂)), ((((4 : K) * (v₁ : K) * c₁ * c₁ - (4 : K) * (v₂ : K) * c₁ * c₁ + (3 : K) * c₁ * c₁)) / ((2 : K) * c₂ * c₂)), (((-(2 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ + (4 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ - (v₁ : K) * c₁ * c₁ * c₁ - (2 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ + (v₂ : K) * c₁ * c₁ * c₁)) / (c₂ * c₂))]⟩,
       ⟨3, 0, [(((c₁ * c₁)) / (c₂ * c₂))]⟩,
       ⟨3, 4, [((((3 : K) * c₁)) / (c₂)), (((-(6 : K) * (v₁ : K) * c₁ * c₁ + (6 : K) * (v₂ : K) * c₁ * c₁)) / (c₂)), ((((6 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ - (12 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ - (6 : K) * (v₁ : K) * c₁ * c₁ * c₁ + (6 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ + (6 : K) * (v₂ : K) * c₁ * c₁ * c₁)) / (c₂))]⟩,
       ⟨1, 1, [(((-(3 : K) * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂))]⟩,
       ⟨1, 2, [(((-c₁ * c₁ * c₁)) / ((2 : K) * c₂ * c₂))]⟩,
       ⟨3, 4, [(((-(3 : K) * c₁ * c₁)) / (c₂))]⟩,
       ⟨3, 2, [(((-c₁ * c₁)) / (c₂)), ((((4 : K) * (v₁ : K) * c₁ * c₁ * c₁ - (4 : K) * (v₂ : K) * c₁ * c₁ * c₁ - (3 : K) * c₁ * c₁ * c₁)) / ((2 : K) * c₂)), (((-(2 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ + (4 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (5 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ - (2 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (5 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁)) / (c₂))]⟩,
       ⟨3, 4, [((((3 : K) * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂)), (((-(6 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ + (6 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂)), ((((6 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (12 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (6 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (6 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (6 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂))]⟩,
       ⟨1, 2, [(((-c₁)) / ((2 : K)))]⟩,
       ⟨1, 1, [(((-(3 : K) * c₁)) / (c₂))]⟩,
       ⟨3, -2, [(((c₂ * c₂)) / ((3 : K) * c₁)), (((c₂ * c₂)) / ((2 : K)))]⟩,
       ⟨3, 0, [(-c₁), (-(2 : K) * (v₁ : K) * c₁ * c₁ + (2 : K) * (v₂ : K) * c₁ * c₁), (-(2 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ + (4 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ - (2 : K) * (v₁ : K) * c₁ * c₁ * c₁ - (2 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ + (2 : K) * (v₂ : K) * c₁ * c₁ * c₁)]⟩,
       ⟨1, 0, [(1 : K)]⟩,
       ⟨3, 0, [(1 : K), ((((3 : K) * c₁)) / ((2 : K)))]⟩,
       ⟨3, 0, [(1 : K), (((-(3 : K) * c₁)) / ((2 : K)))]⟩,
       ⟨1, 0, [c₁]⟩,
       ⟨1, 0, [c₂]⟩,
       ⟨1, 0, [(1 : K)]⟩,
       ⟨3, 0, [c₁, ((((3 : K) * (v₁ : K) * c₁ * c₁)) / ((2 : K))), ((((9 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ - (9 : K) * (v₁ : K) * c₁ * c₁ * c₁)) / ((8 : K)))]⟩,
       ⟨3, 0, [c₂, ((((3 : K) * (v₂ : K) * c₁ * c₂)) / ((2 : K))), ((((9 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₂ - (9 : K) * (v₂ : K) * c₁ * c₁ * c₂)) / ((8 : K)))]⟩,
       ⟨1, 0, [(1 : K)]⟩,
       ⟨3, 0, [c₁, (((-(3 : K) * (v₁ : K) * c₁ * c₁)) / ((2 : K))), ((((9 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ - (9 : K) * (v₁ : K) * c₁ * c₁ * c₁)) / ((8 : K)))]⟩,
       ⟨3, 0, [c₂, (((-(3 : K) * (v₂ : K) * c₁ * c₂)) / ((2 : K))), ((((9 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₂ - (9 : K) * (v₂ : K) * c₁ * c₁ * c₂)) / ((8 : K)))]⟩,
       ⟨1, 0, [(1 : K)]⟩,
       ⟨1, 2, [(((-(6 : K) * c₁)) / (c₂))]⟩,
       ⟨1, 2, [(-(6 : K))]⟩,
       ⟨1, 3, [(((-(18 : K) * c₁)) / (c₂))]⟩,
       ⟨3, 2, [((((3 : K) * c₁ * c₁)) / (c₂ * c₂)), ((((9 : K) * (v₁ : K) * c₁ * c₁ * c₁)) / ((2 : K) * c₂ * c₂)), ((((27 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ - (27 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁)) / ((8 : K) * c₂ * c₂))]⟩,
       ⟨3, 2, [((((3 : K) * c₁)) / (c₂)), ((((9 : K) * (v₂ : K) * c₁ * c₁)) / ((2 : K) * c₂)), ((((27 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ - (27 : K) * (v₂ : K) * c₁ * c₁ * c₁)) / ((8 : K) * c₂))]⟩,
       ⟨1, 0, [(((c₁ * c₁)) / (c₂ * c₂))]⟩,
       ⟨3, 0, [(((-c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂)), ((((4 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ - (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (3 : K) * c₁ * c₁ * c₁ * c₁)) / ((2 : K) * c₂ * c₂ * c₂)), (((-(16 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (8 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (8 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / ((8 : K) * c₂ * c₂ * c₂))]⟩,
       ⟨3, 0, [(((-c₁ * c₁)) / (c₂ * c₂)), ((((7 : K) * (v₁ : K) * c₁ * c₁ * c₁ - (4 : K) * (v₂ : K) * c₁ * c₁ * c₁ + (3 : K) * c₁ * c₁ * c₁)) / ((2 : K) * c₂ * c₂)), (((-(49 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ + (56 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (17 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ - (16 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (8 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁)) / ((8 : K) * c₂ * c₂))]⟩,
       ⟨1, 4, [((((27 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (27 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / ((4 : K) * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 2, [((((6 : K) * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 6, [((((81 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (81 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / ((2 : K) * c₂ * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 3, [(((-(18 : K) * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 2, [((((6 : K) * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂))]⟩,
       ⟨1, 2, [((((6 : K) * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂))]⟩,
       ⟨1, 4, [(((-(27 : K) * (v₁ : K) * c₁ * c₁ * c₁ + (27 : K) * (v₂ : K) * c₁ * c₁ * c₁)) / ((4 : K) * c₂))]⟩,
       ⟨1, 1, [(3 : K)]⟩,
       ⟨1, 0, [(((-c₂)) / (c₁))]⟩,
       ⟨1, -4, [(((-(4 : K) * c₂)) / ((27 : K) * c₁ * c₁ * c₁ * ((v₁ : K) - (v₂ : K))))]⟩,
       ⟨1, -1, [(((1 : K)) / ((3 : K)))]⟩,
       ⟨1, 0, [(((-c₁)) / (c₂))]⟩,
       ⟨⟨1, -1, [((((4 : K) * c₂)) / ((27 : K) * c₁ * c₁ * c₁ * ((v₁ : K) - (v₂ : K))))]⟩, ⟨1, 1, [(((-c₁)) / ((6 : K)))]⟩, ⟨1, -2, [(((8 : K)) / ((9 : K) * c₁ * c₁ * c₁ * ((v₁ : K) - (v₂ : K))))]⟩, ⟨1, 0, [(((-c₁)) / (c₂))]⟩⟩,
       ⟨⟨1, 4, [(((-(27 : K) * (v₁ : K) * c₁ * c₁ * c₁ + (27 : K) * (v₂ : K) * c₁ * c₁ * c₁)) / ((4 : K) * c₂))]⟩, ⟨1, 2, [((((9 : K) * (v₁ : K) * c₁ * c₁ * c₁ - (9 : K) * (v₂ : K) * c₁ * c₁ * c₁)) / ((4 : K)))]⟩, ⟨1, 2, [((((3 : K) * c₁)) / (c₂ * c₂))]⟩, ⟨1, 0, [(((-c₁)) / (c₂))]⟩⟩,
       ⟨⟨1, 1, [(3 : K)]⟩, ⟨1, 1, [(-(3 : K) * c₁)]⟩, ⟨1, 0, [(((1 : K)) / (c₂))]⟩, ⟨1, 0, [(((-c₁)) / (c₂))]⟩⟩⟩ := by
  dsimp (config := { zeta := true, beta := true, iota := true, proj := true }) only [B1StepStgCond]
  try generalize h__d1 : ((v₁ : K) - (v₂ : K)) = d__1 at *
  refine ⟨⟨by omega, by omega, by omega, by omega, by omega, by omega,
      by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
      by omega, by omega, by omega, by omega⟩,
     ⟨by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero ((by norm_num : (-6 : K) ≠ 0)) (hc2))⟩, by b1_jp,
      (by b1_om), by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero ((by norm_num : (-1 : K) ≠ 0)) hc1) (mul_ne_zero (hc2) hc2))⟩, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-1 : K) ≠ 0)) hc1) hc1) (hc2))⟩, by b1_jp,
      (by b1_om), by b1_jp⟩,
     ⟨⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (3 : K) ≠ 0)) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (3 : K) ≠ 0)) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (3 : K) ≠ 0)) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero ((by norm_num : (3 : K) ≠ 0)) hc1) (hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero ((by norm_num : (3 : K) ≠ 0)) hc1) (hc2)), by b1_om, by b1_om, by b1_eq⟩,
      by b1_jp,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (hc1) hc1) (mul_ne_zero (hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩⟩,
     ⟨by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev⟩,
     ⟨by b1_jp, (by b1_om), by b1_jp, by b1_jp,
      by b1_jp, (by b1_om), by b1_jp,
      by b1_jp, by b1_jp, (by b1_om), by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_zto, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (27 : K) ≠ 0)) hc1) hc1) hc1) hc1) hc1) hc1) hv_nz1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (4 : K) ≠ 0)) hc2) hc2) hc2) hc2))⟩, by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp⟩,
     ⟨⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-6 : K) ≠ 0)) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-6 : K) ≠ 0)) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-6 : K) ≠ 0)) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-27 : K) ≠ 0)) hc1) hc1) hc1) hv_nz1) (mul_ne_zero ((by norm_num : (4 : K) ≠ 0)) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (by norm_num : (3 : K) ≠ 0), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero ((by norm_num : (-1 : K) ≠ 0)) hc2) (hc1)), by b1_om, by b1_om, by b1_eq⟩,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp⟩⟩

set_option linter.unusedVariables false in
set_option maxHeartbeats 1200000 in
private theorem c3a_deep_lt_L2_cond {K : Type u} [Field K] [CharZero K]
    (v₁ v₂ v₃ : ℤ) {c₁ c₂ : K}
    (hc1 : c₁ ≠ 0) (hc2 : c₂ ≠ 0)
    (hv1 : v₁ ≤ -2)
    (hv2 : v₂ ≤ -2)
    (hv3 : v₃ = 0)
    (hcmp : 0 < 2 * v₁ - v₂ - 2)
    (hv_nz1 : ((v₁ : K) - (v₂ : K)) ≠ 0) :
    B1StepStgCond ⟨.XE (.TL), .XR, .XE (.TL), .XL, .XL, .XE (.TR), .XL, .XE (.TL), .XL, .XR, .XL, .XR, .XR, .XR, .XR, .XL⟩ (v₁) (v₂) (0) c₁ c₂
      ⟨0, 2 * v₁, (-2 * v₂ + 2), (2 * v₁ - 2 * v₂)⟩ ⟨(-2 * v₁ + v₂ + 2), (2 * v₁ + 2), (-2 * v₁ - v₂ + 2), (2 * v₁ - 2 * v₂)⟩ ⟨(-2 * v₁ + v₂), 0, (-v₂ + 2), (2 * v₁ - 2 * v₂)⟩
      ⟨⟨1, 0, [(-(1 : K))]⟩, ⟨1, -1, [(((-c₂)) / ((2 : K)))]⟩, ⟨1, 1, [(((-(2 : K) * c₁)) / (c₂ * c₂))]⟩, ⟨1, 0, [(((-c₁)) / (c₂))]⟩⟩
      ⟨⟨1, 4, [(((-(27 : K) * (v₁ : K) * c₁ * c₁ * c₁ + (27 : K) * (v₂ : K) * c₁ * c₁ * c₁)) / ((4 : K) * c₂))]⟩, ⟨1, 2, [((((9 : K) * (v₁ : K) * c₁ * c₁ * c₁ - (9 : K) * (v₂ : K) * c₁ * c₁ * c₁)) / ((4 : K)))]⟩, ⟨1, 2, [((((3 : K) * c₁)) / (c₂ * c₂))]⟩, ⟨1, 0, [(((-c₁)) / (c₂))]⟩⟩
      ⟨⟨5, 1, [(3 : K)]⟩, ⟨3, 1, [(((-(3 : K) * c₁)) / ((2 : K)))]⟩, ⟨5, 0, [(((2 : K)) / (c₂))]⟩, ⟨3, 0, [(((-c₁)) / (c₂))]⟩⟩
      ⟨(-2 * v₁ + v₂ + 2), (2 * v₁ + 2), (-2 * v₁ - v₂ + 2), (2 * v₁ - 2 * v₂)⟩ ⟨0, (2 * v₁ + v₂), (-3 * v₂ + 2), (2 * v₁ - 2 * v₂)⟩ ⟨(-2 * v₁ + v₂), 0, (-v₂ + 2), (2 * v₁ - 2 * v₂)⟩
      ⟨⟨1, 0, [((c₁) / (c₂))]⟩,
       ⟨1, 4, [((((27 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ - (27 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁)) / ((4 : K) * c₂ * c₂))]⟩,
       ⟨1, 1, [(((-(3 : K) * c₁)) / (c₂))]⟩,
       ⟨1, 4, [((((27 : K) * (v₁ : K) * c₁ * c₁ * c₁ - (27 : K) * (v₂ : K) * c₁ * c₁ * c₁)) / ((4 : K) * c₂))]⟩,
       ⟨1, 2, [(((-(6 : K) * c₁)) / (c₂ * c₂))]⟩,
       ⟨1, 2, [((((3 : K) * c₁ * c₁)) / (c₂ * c₂ * c₂))]⟩,
       ⟨1, 0, [(((-(2 : K) * c₁)) / (c₂ * c₂))]⟩,
       ⟨1, 0, [(((c₁ * c₁)) / (c₂ * c₂))]⟩,
       ⟨1, 5, [(((-(81 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ + (81 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁)) / ((4 : K) * c₂ * c₂))]⟩,
       ⟨1, 1, [(((-(3 : K) * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂))]⟩,
       ⟨1, 3, [((((27 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (27 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / ((8 : K) * c₂ * c₂))]⟩,
       ⟨1, 5, [((((81 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (81 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / ((8 : K) * c₂ * c₂))]⟩,
       ⟨1, 3, [((((27 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ - (27 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁)) / ((4 : K) * c₂))]⟩,
       ⟨1, 5, [(((-(81 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (81 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / ((4 : K) * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 3, [((((27 : K) * (v₁ : K) * c₁ * c₁ * c₁ - (27 : K) * (v₂ : K) * c₁ * c₁ * c₁)) / ((8 : K)))]⟩,
       ⟨1, 1, [(((-(3 : K) * c₁)) / (c₂))]⟩,
       ⟨1, -2, [(((c₂ * c₂ * c₂)) / ((3 : K) * c₁ * c₁))]⟩,
       ⟨1, 0, [(((-c₁)) / ((2 : K)))]⟩,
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
       ⟨1, 2, [(((-(6 : K) * c₁ * c₁)) / (c₂ * c₂))]⟩,
       ⟨1, 2, [(((-(6 : K) * c₁)) / (c₂))]⟩,
       ⟨1, 3, [(((-(18 : K) * c₁ * c₁)) / (c₂ * c₂))]⟩,
       ⟨1, 2, [((((3 : K) * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂))]⟩,
       ⟨1, 0, [(1 : K)]⟩,
       ⟨1, 0, [(((c₁ * c₁)) / (c₂ * c₂))]⟩,
       ⟨1, 0, [(((-(2 : K) * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂))]⟩,
       ⟨1, 0, [(((-(2 : K) * c₁ * c₁)) / (c₂ * c₂))]⟩,
       ⟨1, 0, [((((2 : K) * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂))]⟩,
       ⟨1, 2, [((((12 : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 2, [((((12 : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 3, [(((-(36 : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 2, [((((12 : K) * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 2, [((((12 : K) * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 0, [(-(1 : K))]⟩,
       ⟨1, 1, [(3 : K)]⟩,
       ⟨1, 0, [(((-c₂)) / (c₁))]⟩,
       ⟨1, 0, [(-(1 : K))]⟩,
       ⟨1, -1, [(((1 : K)) / ((3 : K)))]⟩,
       ⟨1, 0, [(((-c₁)) / (c₂))]⟩,
       ⟨⟨1, 4, [(((-(27 : K) * (v₁ : K) * c₁ * c₁ * c₁ + (27 : K) * (v₂ : K) * c₁ * c₁ * c₁)) / ((4 : K) * c₂))]⟩, ⟨1, 2, [((((9 : K) * (v₁ : K) * c₁ * c₁ * c₁ - (9 : K) * (v₂ : K) * c₁ * c₁ * c₁)) / ((8 : K)))]⟩, ⟨1, 2, [((((6 : K) * c₁)) / (c₂ * c₂))]⟩, ⟨1, 0, [(((-c₁)) / (c₂))]⟩⟩,
       ⟨⟨1, 0, [(-(1 : K))]⟩, ⟨1, -2, [(((c₂ * c₂)) / ((3 : K) * c₁))]⟩, ⟨1, 2, [((((3 : K) * c₁ * c₁)) / (c₂ * c₂ * c₂))]⟩, ⟨1, 0, [(((-c₁)) / (c₂))]⟩⟩,
       ⟨⟨1, 1, [(3 : K)]⟩, ⟨1, 1, [(((-(3 : K) * c₁)) / ((2 : K)))]⟩, ⟨1, 0, [(((2 : K)) / (c₂))]⟩, ⟨1, 0, [(((-c₁)) / (c₂))]⟩⟩⟩ := by
  dsimp (config := { zeta := true, beta := true, iota := true, proj := true }) only [B1StepStgCond]
  try generalize h__d1 : ((v₁ : K) - (v₂ : K)) = d__1 at *
  refine ⟨⟨by omega, by omega, by omega, by omega, by omega, by omega,
      by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
      by omega, by omega, by omega, by omega⟩,
     ⟨by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero ((by norm_num : (-6 : K) ≠ 0)) hc1) (mul_ne_zero (hc2) hc2))⟩, by b1_jp,
      (by b1_om), by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero ((by norm_num : (-2 : K) ≠ 0)) hc1) (mul_ne_zero (hc2) hc2))⟩, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (27 : K) ≠ 0)) hc1) hc1) hc1) hc1) hv_nz1) (mul_ne_zero ((by norm_num : (4 : K) ≠ 0)) hc2))⟩, by b1_jp,
      (by b1_om), by b1_jp⟩,
     ⟨⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-81 : K) ≠ 0)) hc1) hc1) hc1) hc1) hc1) hc1) hv_nz1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (4 : K) ≠ 0)) hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-81 : K) ≠ 0)) hc1) hc1) hc1) hc1) hc1) hc1) hv_nz1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (4 : K) ≠ 0)) hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-81 : K) ≠ 0)) hc1) hc1) hc1) hc1) hc1) hc1) hv_nz1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (4 : K) ≠ 0)) hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-81 : K) ≠ 0)) hc1) hc1) hc1) hc1) hv_nz1) (mul_ne_zero (mul_ne_zero ((by norm_num : (4 : K) ≠ 0)) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-81 : K) ≠ 0)) hc1) hc1) hc1) hc1) hv_nz1) (mul_ne_zero (mul_ne_zero ((by norm_num : (4 : K) ≠ 0)) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      by b1_jp,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (hc1) hc1) (mul_ne_zero (hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩⟩,
     ⟨by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev⟩,
     ⟨by b1_jp, ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero ((by norm_num : (-6 : K) ≠ 0)) hc1) (hc2))⟩, by b1_jp, by b1_jp,
      by b1_jp, (by b1_om), by b1_jp,
      by b1_jp, by b1_jp, (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp⟩,
     ⟨⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-12 : K) ≠ 0)) hc1) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-12 : K) ≠ 0)) hc1) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-12 : K) ≠ 0)) hc1) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (by norm_num : (-1 : K) ≠ 0), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (by norm_num : (3 : K) ≠ 0), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero ((by norm_num : (-1 : K) ≠ 0)) hc2) (hc1)), by b1_om, by b1_om, by b1_eq⟩,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp⟩⟩

set_option linter.unusedVariables false in
set_option maxHeartbeats 1200000 in
private theorem c3a_deep_lt_L3_cond {K : Type u} [Field K] [CharZero K]
    (v₁ v₂ v₃ : ℤ) {c₁ c₂ : K}
    (hc1 : c₁ ≠ 0) (hc2 : c₂ ≠ 0)
    (hv1 : v₁ ≤ -2)
    (hv2 : v₂ ≤ -2)
    (hv3 : v₃ = 0)
    (hcmp : 0 < 2 * v₁ - v₂ - 2)
    (hv_nz1 : ((v₁ : K) - (v₂ : K)) ≠ 0) :
    B1StepStgCond ⟨.XE (.TL), .XR, .XE (.TL), .XL, .XL, .XE (.TR), .XL, .XL, .XL, .XR, .XL, .XR, .XR, .XR, .XR, .XL⟩ (v₁) (v₂) (0) c₁ c₂
      ⟨(-2 * v₁ + v₂), 0, (-v₂ + 2), (2 * v₁ - 2 * v₂)⟩ ⟨(-2 * v₁ + v₂), 0, (-v₂ + 2), (2 * v₁ - 2 * v₂)⟩ ⟨(-2 * v₁ + v₂), 0, (-v₂ + 2), (2 * v₁ - 2 * v₂)⟩
      ⟨⟨1, 1, [(2 : K)]⟩, ⟨1, 1, [(-(2 : K) * c₁)]⟩, ⟨1, 0, [(((1 : K)) / (c₂))]⟩, ⟨1, 0, [(((-c₁)) / (c₂))]⟩⟩
      ⟨⟨1, 1, [(3 : K)]⟩, ⟨1, 1, [(-(3 : K) * c₁)]⟩, ⟨1, 0, [(((1 : K)) / (c₂))]⟩, ⟨1, 0, [(((-c₁)) / (c₂))]⟩⟩
      ⟨⟨1, 1, [(3 : K)]⟩, ⟨1, 1, [(((-(3 : K) * c₁)) / ((2 : K)))]⟩, ⟨1, 0, [(((2 : K)) / (c₂))]⟩, ⟨1, 0, [(((-c₁)) / (c₂))]⟩⟩
      ⟨(-4 * v₁ + 2 * v₂), 0, (-2 * v₁ + 2), (2 * v₁ - 2 * v₂)⟩ ⟨0, 2 * v₁, (-2 * v₂ + 2), (2 * v₁ - 2 * v₂)⟩ ⟨(-2 * v₁ + v₂), 0, (-v₂ + 2), (2 * v₁ - 2 * v₂)⟩
      ⟨⟨1, 1, [(((-(2 : K) * c₁)) / (c₂))]⟩,
       ⟨1, 1, [(((-(3 : K) * c₁)) / (c₂))]⟩,
       ⟨1, 1, [(((-(3 : K) * c₁)) / (c₂))]⟩,
       ⟨1, 2, [(6 : K)]⟩,
       ⟨1, 1, [(((3 : K)) / (c₂))]⟩,
       ⟨1, 1, [(((-(2 : K) * c₁)) / (c₂ * c₂))]⟩,
       ⟨1, 0, [(((-(2 : K) * c₁)) / (c₂ * c₂))]⟩,
       ⟨1, 0, [(((c₁ * c₁)) / (c₂ * c₂))]⟩,
       ⟨1, 3, [(((-(18 : K) * c₁)) / (c₂))]⟩,
       ⟨1, 1, [(((-(3 : K) * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂))]⟩,
       ⟨1, 2, [(((-(6 : K) * c₁ * c₁ * c₁)) / (c₂ * c₂))]⟩,
       ⟨1, 3, [((((9 : K) * c₁ * c₁)) / (c₂))]⟩,
       ⟨1, 2, [(((-(9 : K) * c₁ * c₁)) / (c₂))]⟩,
       ⟨1, 3, [(((-(18 : K) * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂))]⟩,
       ⟨1, 2, [(-(6 : K) * c₁)]⟩,
       ⟨1, 1, [(((-(3 : K) * c₁)) / (c₂))]⟩,
       ⟨1, -1, [(((-c₂ * c₂)) / ((2 : K) * c₁))]⟩,
       ⟨1, 0, [(((-c₁)) / ((2 : K)))]⟩,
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
       ⟨1, 1, [((((3 : K) * c₁)) / (c₂))]⟩,
       ⟨1, 1, [(3 : K)]⟩,
       ⟨1, 2, [((((9 : K) * c₁)) / (c₂))]⟩,
       ⟨1, 1, [(((-(2 : K) * c₁ * c₁)) / (c₂ * c₂))]⟩,
       ⟨1, 0, [(1 : K)]⟩,
       ⟨1, 0, [(((c₁ * c₁)) / (c₂ * c₂))]⟩,
       ⟨1, 0, [(((-(2 : K) * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂))]⟩,
       ⟨1, 0, [(((-(2 : K) * c₁ * c₁)) / (c₂ * c₂))]⟩,
       ⟨1, 0, [((((2 : K) * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂))]⟩,
       ⟨1, 1, [(((-(6 : K) * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 1, [(((-(6 : K) * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 2, [((((18 : K) * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 1, [(((-(6 : K) * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂))]⟩,
       ⟨1, 1, [(((-(6 : K) * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂))]⟩,
       ⟨1, 0, [(-(1 : K))]⟩,
       ⟨1, 1, [(3 : K)]⟩,
       ⟨1, 0, [(((-c₂)) / (c₁))]⟩,
       ⟨1, 0, [(-(1 : K))]⟩,
       ⟨1, -1, [(((1 : K)) / ((3 : K)))]⟩,
       ⟨1, 0, [(((-c₁)) / (c₂))]⟩,
       ⟨⟨1, 2, [(-(6 : K))]⟩, ⟨1, 1, [(-(2 : K) * c₁)]⟩, ⟨1, 1, [(((-(3 : K))) / (c₂))]⟩, ⟨1, 0, [(((-c₁)) / (c₂))]⟩⟩,
       ⟨⟨1, 0, [(-(1 : K))]⟩, ⟨1, -1, [(((-c₂)) / ((2 : K)))]⟩, ⟨1, 1, [(((-(2 : K) * c₁)) / (c₂ * c₂))]⟩, ⟨1, 0, [(((-c₁)) / (c₂))]⟩⟩,
       ⟨⟨1, 1, [(3 : K)]⟩, ⟨1, 1, [(((-(3 : K) * c₁)) / ((2 : K)))]⟩, ⟨1, 0, [(((2 : K)) / (c₂))]⟩, ⟨1, 0, [(((-c₁)) / (c₂))]⟩⟩⟩ := by
  dsimp (config := { zeta := true, beta := true, iota := true, proj := true }) only [B1StepStgCond]
  try generalize h__d1 : ((v₁ : K) - (v₂ : K)) = d__1 at *
  refine ⟨⟨by omega, by omega, by omega, by omega, by omega, by omega,
      by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
      by omega, by omega, by omega, by omega⟩,
     ⟨by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero ((by norm_num : (3 : K) ≠ 0)) (hc2))⟩, by b1_jp,
      (by b1_om), by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero ((by norm_num : (-2 : K) ≠ 0)) hc1) (mul_ne_zero (hc2) hc2))⟩, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-9 : K) ≠ 0)) hc1) hc1) (hc2))⟩, by b1_jp,
      (by b1_om), by b1_jp⟩,
     ⟨⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-18 : K) ≠ 0)) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-18 : K) ≠ 0)) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-18 : K) ≠ 0)) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero ((by norm_num : (-18 : K) ≠ 0)) hc1) (hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero ((by norm_num : (-18 : K) ≠ 0)) hc1) (hc2)), by b1_om, by b1_om, by b1_eq⟩,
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
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp⟩,
     ⟨⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (6 : K) ≠ 0)) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (6 : K) ≠ 0)) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (6 : K) ≠ 0)) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (by norm_num : (-1 : K) ≠ 0), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (by norm_num : (3 : K) ≠ 0), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero ((by norm_num : (-1 : K) ≠ 0)) hc2) (hc1)), by b1_om, by b1_om, by b1_eq⟩,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp⟩⟩

set_option linter.unusedVariables false in
set_option maxHeartbeats 1200000 in
private theorem c3a_deep_lt_R0_cond {K : Type u} [Field K] [CharZero K]
    (v₁ v₂ v₃ : ℤ) {c₁ c₂ : K}
    (hc1 : c₁ ≠ 0) (hc2 : c₂ ≠ 0)
    (hv1 : v₁ ≤ -2)
    (hv2 : v₂ ≤ -2)
    (hv3 : v₃ = 0)
    (hcmp : 0 < 2 * v₁ - v₂ - 2)
    (hv_nz1 : ((v₁ : K) - (v₂ : K)) ≠ 0) :
    B1StepStgCond ⟨.XE (.TL), .XR, .XE (.TL), .XL, .XL, .XE (.TR), .XL, .XL, .XL, .XR, .XL, .XR, .XR, .XR, .XR, .XL⟩ (v₁) (v₂) (0) c₁ c₂
      ⟨(-2 * v₁ + v₂), 0, (-v₂ + 2), (2 * v₁ - 2 * v₂)⟩ ⟨(-2 * v₁ + v₂), 0, (-v₂ + 2), (2 * v₁ - 2 * v₂)⟩ ⟨(-2 * v₁ + v₂), 0, (-v₂ + 2), (2 * v₁ - 2 * v₂)⟩
      ⟨⟨5, 1, [(2 : K)]⟩, ⟨3, 1, [(-(2 : K) * c₁)]⟩, ⟨5, 0, [(((1 : K)) / (c₂))]⟩, ⟨3, 0, [(((-c₁)) / (c₂))]⟩⟩
      ⟨⟨5, 1, [(3 : K)]⟩, ⟨3, 1, [(-(3 : K) * c₁)]⟩, ⟨5, 0, [(((1 : K)) / (c₂))]⟩, ⟨3, 0, [(((-c₁)) / (c₂))]⟩⟩
      ⟨⟨5, 1, [(3 : K)]⟩, ⟨3, 1, [(((-(3 : K) * c₁)) / ((2 : K)))]⟩, ⟨5, 0, [(((2 : K)) / (c₂))]⟩, ⟨3, 0, [(((-c₁)) / (c₂))]⟩⟩
      ⟨(-4 * v₁ + 2 * v₂), 0, (-2 * v₁ + 2), (2 * v₁ - 2 * v₂)⟩ ⟨0, 2 * v₁, (-2 * v₂ + 2), (2 * v₁ - 2 * v₂)⟩ ⟨(-2 * v₁ + v₂), 0, (-v₂ + 2), (2 * v₁ - 2 * v₂)⟩
      ⟨⟨3, 1, [(((-(2 : K) * c₁)) / (c₂))]⟩,
       ⟨3, 1, [(((-(3 : K) * c₁)) / (c₂))]⟩,
       ⟨3, 1, [(((-(3 : K) * c₁)) / (c₂))]⟩,
       ⟨3, 2, [(6 : K)]⟩,
       ⟨3, 1, [(((3 : K)) / (c₂)), (((-(3 : K) * c₁)) / (c₂))]⟩,
       ⟨3, 1, [(((-(2 : K) * c₁)) / (c₂ * c₂))]⟩,
       ⟨3, 0, [(((-(2 : K) * c₁)) / (c₂ * c₂)), ((((2 : K) * c₁ * c₁)) / (c₂ * c₂))]⟩,
       ⟨3, 0, [(((c₁ * c₁)) / (c₂ * c₂))]⟩,
       ⟨3, 3, [(((-(18 : K) * c₁)) / (c₂))]⟩,
       ⟨3, 1, [(((-(3 : K) * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂))]⟩,
       ⟨3, 2, [(((-(6 : K) * c₁ * c₁ * c₁)) / (c₂ * c₂))]⟩,
       ⟨3, 3, [((((9 : K) * c₁ * c₁)) / (c₂))]⟩,
       ⟨3, 2, [(((-(9 : K) * c₁ * c₁)) / (c₂)), (((-(9 : K) * c₁ * c₁ * c₁)) / (c₂))]⟩,
       ⟨3, 3, [(((-(18 : K) * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂))]⟩,
       ⟨3, 2, [(-(6 : K) * c₁)]⟩,
       ⟨3, 1, [(((-(3 : K) * c₁)) / (c₂))]⟩,
       ⟨3, -1, [(((-c₂ * c₂)) / ((2 : K) * c₁)), (((-c₂ * c₂)) / ((2 : K)))]⟩,
       ⟨3, 0, [(((-c₁)) / ((2 : K)))]⟩,
       ⟨3, 0, [(1 : K), (-c₁)]⟩,
       ⟨3, 0, [(1 : K), c₁]⟩,
       ⟨3, 0, [(1 : K), (-c₁)]⟩,
       ⟨3, 0, [c₁, (-(v₁ : K) * c₁ * c₁), ((((v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ - (v₁ : K) * c₁ * c₁ * c₁)) / ((2 : K)))]⟩,
       ⟨3, 0, [c₂, (-(v₂ : K) * c₁ * c₂), ((((v₂ : K) * (v₂ : K) * c₁ * c₁ * c₂ - (v₂ : K) * c₁ * c₁ * c₂)) / ((2 : K)))]⟩,
       ⟨1, 0, [(1 : K)]⟩,
       ⟨1, 0, [c₁]⟩,
       ⟨1, 0, [c₂]⟩,
       ⟨3, 0, [(1 : K)]⟩,
       ⟨3, 0, [c₁, (-(v₁ : K) * c₁ * c₁), ((((v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ - (v₁ : K) * c₁ * c₁ * c₁)) / ((2 : K)))]⟩,
       ⟨3, 0, [c₂, (-(v₂ : K) * c₁ * c₂), ((((v₂ : K) * (v₂ : K) * c₁ * c₁ * c₂ - (v₂ : K) * c₁ * c₁ * c₂)) / ((2 : K)))]⟩,
       ⟨1, 0, [(1 : K)]⟩,
       ⟨3, 1, [((((3 : K) * c₁)) / (c₂)), (((-(3 : K) * (v₁ : K) * c₁ * c₁ - (3 : K) * c₁ * c₁)) / (c₂)), ((((3 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ + (3 : K) * (v₁ : K) * c₁ * c₁ * c₁)) / ((2 : K) * c₂))]⟩,
       ⟨3, 1, [(3 : K), (-(3 : K) * (v₂ : K) * c₁ - (3 : K) * c₁), ((((3 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ + (3 : K) * (v₂ : K) * c₁ * c₁)) / ((2 : K)))]⟩,
       ⟨3, 2, [((((9 : K) * c₁)) / (c₂)), (((-(9 : K) * (v₂ : K) * c₁ * c₁ - (9 : K) * c₁ * c₁)) / (c₂)), ((((9 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ + (9 : K) * (v₂ : K) * c₁ * c₁ * c₁)) / ((2 : K) * c₂))]⟩,
       ⟨1, 1, [(((-(2 : K) * c₁ * c₁)) / (c₂ * c₂))]⟩,
       ⟨3, 0, [(1 : K)]⟩,
       ⟨1, 0, [(((c₁ * c₁)) / (c₂ * c₂))]⟩,
       ⟨3, 0, [(((-(2 : K) * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂)), ((((2 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (2 : K) * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂)), (((-(v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂))]⟩,
       ⟨3, 0, [(((-(2 : K) * c₁ * c₁)) / (c₂ * c₂)), ((((2 : K) * (v₁ : K) * c₁ * c₁ * c₁ + (2 : K) * c₁ * c₁ * c₁)) / (c₂ * c₂)), (((-(v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ - (v₁ : K) * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂))]⟩,
       ⟨3, 0, [((((2 : K) * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂)), (((-(2 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (2 : K) * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂)), ((((v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂))]⟩,
       ⟨3, 1, [(((-(6 : K) * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂ * c₂)), ((((6 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (6 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (12 : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂ * c₂)), (((-(3 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (6 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (9 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (3 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (9 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (6 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨3, 1, [(((-(6 : K) * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂ * c₂)), ((((6 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (6 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (12 : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂ * c₂)), (((-(3 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (6 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (9 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (3 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (9 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (6 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨3, 2, [((((18 : K) * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂ * c₂)), (((-(36 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (36 : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂ * c₂)), ((((36 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (54 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (18 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨3, 1, [(((-(6 : K) * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂)), ((((12 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ + (12 : K) * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂)), (((-(12 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (18 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (6 : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂))]⟩,
       ⟨3, 1, [(((-(6 : K) * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂)), ((((12 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ + (12 : K) * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂)), (((-(12 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (18 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (6 : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂))]⟩,
       ⟨3, 0, [(-(1 : K))]⟩,
       ⟨3, 1, [(3 : K), ((3 : K) * (v₁ : K) * c₁ - (3 : K) * (v₂ : K) * c₁), ((((3 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ - (6 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ + (3 : K) * (v₁ : K) * c₁ * c₁ + (3 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ - (3 : K) * (v₂ : K) * c₁ * c₁)) / ((2 : K)))]⟩,
       ⟨3, 0, [(((-c₂)) / (c₁)), ((v₁ : K) * c₂ - (v₂ : K) * c₂), (((-(v₁ : K) * (v₁ : K) * c₁ * c₂ + (2 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₂ + (v₁ : K) * c₁ * c₂ - (v₂ : K) * (v₂ : K) * c₁ * c₂ - (v₂ : K) * c₁ * c₂)) / ((2 : K)))]⟩,
       ⟨3, 0, [(-(1 : K))]⟩,
       ⟨3, -1, [(((1 : K)) / ((3 : K))), (((-(v₁ : K) * c₁ + (v₂ : K) * c₁)) / ((3 : K))), ((((v₁ : K) * (v₁ : K) * c₁ * c₁ - (2 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ - (v₁ : K) * c₁ * c₁ + (v₂ : K) * (v₂ : K) * c₁ * c₁ + (v₂ : K) * c₁ * c₁)) / ((6 : K)))]⟩,
       ⟨3, 0, [(((-c₁)) / (c₂)), (((-(v₁ : K) * c₁ * c₁ + (v₂ : K) * c₁ * c₁)) / (c₂)), (((-(v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ + (2 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ - (v₁ : K) * c₁ * c₁ * c₁ - (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ + (v₂ : K) * c₁ * c₁ * c₁)) / ((2 : K) * c₂))]⟩,
       ⟨⟨3, 2, [(-(6 : K))]⟩, ⟨3, 1, [(-(2 : K) * c₁), ((2 : K) * (v₁ : K) * c₁ * c₁ - (2 : K) * (v₂ : K) * c₁ * c₁), (-(v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ + (2 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ + (v₁ : K) * c₁ * c₁ * c₁ - (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ - (v₂ : K) * c₁ * c₁ * c₁)]⟩, ⟨3, 1, [(((-(3 : K))) / (c₂)), ((((3 : K) * c₁)) / (c₂))]⟩, ⟨3, 0, [(((-c₁)) / (c₂)), ((((v₁ : K) * c₁ * c₁ - (v₂ : K) * c₁ * c₁)) / (c₂)), (((-(v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ + (2 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ + (v₁ : K) * c₁ * c₁ * c₁ - (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ - (v₂ : K) * c₁ * c₁ * c₁)) / ((2 : K) * c₂))]⟩⟩,
       ⟨⟨3, 0, [(-(1 : K))]⟩, ⟨3, -1, [(((-c₂)) / ((2 : K))), (((-(v₁ : K) * c₁ * c₂ + (v₂ : K) * c₁ * c₂ - c₁ * c₂)) / ((2 : K))), (((-(v₁ : K) * (v₁ : K) * c₁ * c₁ * c₂ + (2 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₂ - (3 : K) * (v₁ : K) * c₁ * c₁ * c₂ - (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₂ + (3 : K) * (v₂ : K) * c₁ * c₁ * c₂)) / ((4 : K)))]⟩, ⟨3, 1, [(((-(2 : K) * c₁)) / (c₂ * c₂))]⟩, ⟨3, 0, [(((-c₁)) / (c₂)), (((-(v₁ : K) * c₁ * c₁ + (v₂ : K) * c₁ * c₁)) / (c₂)), (((-(v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ + (2 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ - (v₁ : K) * c₁ * c₁ * c₁ - (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ + (v₂ : K) * c₁ * c₁ * c₁)) / ((2 : K) * c₂))]⟩⟩,
       ⟨⟨3, 1, [(3 : K), ((3 : K) * (v₁ : K) * c₁ - (3 : K) * (v₂ : K) * c₁), ((((3 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ - (6 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ + (3 : K) * (v₁ : K) * c₁ * c₁ + (3 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ - (3 : K) * (v₂ : K) * c₁ * c₁)) / ((2 : K)))]⟩, ⟨3, 1, [(((-(3 : K) * c₁)) / ((2 : K))), (((-(3 : K) * (v₁ : K) * c₁ * c₁ + (3 : K) * (v₂ : K) * c₁ * c₁)) / ((2 : K))), (((-(3 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ + (6 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ - (3 : K) * (v₁ : K) * c₁ * c₁ * c₁ - (3 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ + (3 : K) * (v₂ : K) * c₁ * c₁ * c₁)) / ((4 : K)))]⟩, ⟨3, 0, [(((2 : K)) / (c₂)), (((-(2 : K) * (v₁ : K) * c₁ + (2 : K) * (v₂ : K) * c₁ - (2 : K) * c₁)) / (c₂)), ((((v₁ : K) * (v₁ : K) * c₁ * c₁ - (2 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ + (v₁ : K) * c₁ * c₁ + (v₂ : K) * (v₂ : K) * c₁ * c₁ - (v₂ : K) * c₁ * c₁)) / (c₂))]⟩, ⟨3, 0, [(((-c₁)) / (c₂)), ((((v₁ : K) * c₁ * c₁ - (v₂ : K) * c₁ * c₁)) / (c₂)), (((-(v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ + (2 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ + (v₁ : K) * c₁ * c₁ * c₁ - (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ - (v₂ : K) * c₁ * c₁ * c₁)) / ((2 : K) * c₂))]⟩⟩⟩ := by
  dsimp (config := { zeta := true, beta := true, iota := true, proj := true }) only [B1StepStgCond]
  try generalize h__d1 : ((v₁ : K) - (v₂ : K)) = d__1 at *
  refine ⟨⟨by omega, by omega, by omega, by omega, by omega, by omega,
      by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
      by omega, by omega, by omega, by omega⟩,
     ⟨by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero ((by norm_num : (3 : K) ≠ 0)) (hc2))⟩, by b1_jp,
      (by b1_om), by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero ((by norm_num : (-2 : K) ≠ 0)) hc1) (mul_ne_zero (hc2) hc2))⟩, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-9 : K) ≠ 0)) hc1) hc1) (hc2))⟩, by b1_jp,
      (by b1_om), by b1_jp⟩,
     ⟨⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-18 : K) ≠ 0)) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-18 : K) ≠ 0)) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-18 : K) ≠ 0)) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero ((by norm_num : (-18 : K) ≠ 0)) hc1) (hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero ((by norm_num : (-18 : K) ≠ 0)) hc1) (hc2)), by b1_om, by b1_om, by b1_eq⟩,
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
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp⟩,
     ⟨⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (6 : K) ≠ 0)) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (6 : K) ≠ 0)) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (6 : K) ≠ 0)) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (by norm_num : (-1 : K) ≠ 0), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (by norm_num : (3 : K) ≠ 0), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero ((by norm_num : (-1 : K) ≠ 0)) hc2) (hc1)), by b1_om, by b1_om, by b1_eq⟩,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp⟩⟩

set_option linter.unusedVariables false in
set_option maxHeartbeats 1200000 in
private theorem c3a_deep_lt_R1_cond {K : Type u} [Field K] [CharZero K]
    (v₁ v₂ v₃ : ℤ) {c₁ c₂ : K}
    (hc1 : c₁ ≠ 0) (hc2 : c₂ ≠ 0)
    (hv1 : v₁ ≤ -2)
    (hv2 : v₂ ≤ -2)
    (hv3 : v₃ = 0)
    (hcmp : 0 < 2 * v₁ - v₂ - 2)
    (hv_nz1 : ((v₁ : K) - (v₂ : K)) ≠ 0) :
    B1StepStgCond ⟨.XE (.TL), .XR, .XE (.TL), .XL, .XL, .XE (.TR), .XL, .XL, .XL, .XR, .XL, .XR, .XR, .XR, .XR, .XL⟩ (v₁) (v₂) (0) c₁ c₂
      ⟨(-2 * v₁ + v₂), 0, (-v₂ + 2), (2 * v₁ - 2 * v₂)⟩ ⟨(-2 * v₁ + v₂), 0, (-v₂ + 2), (2 * v₁ - 2 * v₂)⟩ ⟨(-2 * v₁ + v₂), 0, (-v₂ + 2), (2 * v₁ - 2 * v₂)⟩
      ⟨⟨5, 1, [(1 : K)]⟩, ⟨3, 1, [(((-c₁)) / ((2 : K)))]⟩, ⟨5, 0, [(((2 : K)) / (c₂))]⟩, ⟨3, 0, [(((-c₁)) / (c₂))]⟩⟩
      ⟨⟨5, 1, [(1 : K)]⟩, ⟨3, 1, [(((-c₁)) / ((3 : K)))]⟩, ⟨5, 0, [(((3 : K)) / (c₂))]⟩, ⟨3, 0, [(((-c₁)) / (c₂))]⟩⟩
      ⟨⟨3, 1, [(3 : K), ((3 : K) * (v₁ : K) * c₁ - (3 : K) * (v₂ : K) * c₁), ((((3 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ - (6 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ + (3 : K) * (v₁ : K) * c₁ * c₁ + (3 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ - (3 : K) * (v₂ : K) * c₁ * c₁)) / ((2 : K)))]⟩, ⟨3, 1, [(((-(3 : K) * c₁)) / ((2 : K))), (((-(3 : K) * (v₁ : K) * c₁ * c₁ + (3 : K) * (v₂ : K) * c₁ * c₁)) / ((2 : K))), (((-(3 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ + (6 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ - (3 : K) * (v₁ : K) * c₁ * c₁ * c₁ - (3 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ + (3 : K) * (v₂ : K) * c₁ * c₁ * c₁)) / ((4 : K)))]⟩, ⟨3, 0, [(((2 : K)) / (c₂)), (((-(2 : K) * (v₁ : K) * c₁ + (2 : K) * (v₂ : K) * c₁ - (2 : K) * c₁)) / (c₂)), ((((v₁ : K) * (v₁ : K) * c₁ * c₁ - (2 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ + (v₁ : K) * c₁ * c₁ + (v₂ : K) * (v₂ : K) * c₁ * c₁ - (v₂ : K) * c₁ * c₁)) / (c₂))]⟩, ⟨3, 0, [(((-c₁)) / (c₂)), ((((v₁ : K) * c₁ * c₁ - (v₂ : K) * c₁ * c₁)) / (c₂)), (((-(v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ + (2 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ + (v₁ : K) * c₁ * c₁ * c₁ - (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ - (v₂ : K) * c₁ * c₁ * c₁)) / ((2 : K) * c₂))]⟩⟩
      ⟨(-4 * v₁ + 2 * v₂), 0, (-2 * v₁ + 2), (2 * v₁ - 2 * v₂)⟩ ⟨0, 2 * v₁, (-2 * v₂ + 2), (2 * v₁ - 2 * v₂)⟩ ⟨(-2 * v₁ + v₂), 0, (-v₂ + 2), (2 * v₁ - 2 * v₂)⟩
      ⟨⟨3, 1, [(((-c₁)) / (c₂))]⟩,
       ⟨3, 1, [(((-c₁)) / (c₂))]⟩,
       ⟨3, 1, [(((-(3 : K) * c₁)) / (c₂))]⟩,
       ⟨3, 2, [(1 : K)]⟩,
       ⟨3, 1, [(((6 : K)) / (c₂)), ((((12 : K) * (v₁ : K) * c₁ - (12 : K) * (v₂ : K) * c₁ - (9 : K) * c₁)) / ((2 : K) * c₂)), ((((6 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ - (12 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ - (3 : K) * (v₁ : K) * c₁ * c₁ + (6 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ + (3 : K) * (v₂ : K) * c₁ * c₁)) / ((2 : K) * c₂))]⟩,
       ⟨3, 1, [(((-(3 : K) * c₁)) / (c₂ * c₂)), ((((3 : K) * (v₁ : K) * c₁ * c₁ - (3 : K) * (v₂ : K) * c₁ * c₁)) / (c₂ * c₂)), (((-(3 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ + (6 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ + (3 : K) * (v₁ : K) * c₁ * c₁ * c₁ - (3 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ - (3 : K) * (v₂ : K) * c₁ * c₁ * c₁)) / ((2 : K) * c₂ * c₂))]⟩,
       ⟨3, 0, [(((-(2 : K) * c₁)) / (c₂ * c₂)), ((((4 : K) * (v₁ : K) * c₁ * c₁ - (4 : K) * (v₂ : K) * c₁ * c₁ + (7 : K) * c₁ * c₁)) / ((2 : K) * c₂ * c₂)), (((-(2 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ + (4 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ - (5 : K) * (v₁ : K) * c₁ * c₁ * c₁ - (2 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ + (5 : K) * (v₂ : K) * c₁ * c₁ * c₁)) / ((2 : K) * c₂ * c₂))]⟩,
       ⟨3, 0, [(((c₁ * c₁)) / (c₂ * c₂)), (((-(v₁ : K) * c₁ * c₁ * c₁ + (v₂ : K) * c₁ * c₁ * c₁)) / (c₂ * c₂)), ((((v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ - (2 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (v₁ : K) * c₁ * c₁ * c₁ * c₁ + (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (v₂ : K) * c₁ * c₁ * c₁ * c₁)) / ((2 : K) * c₂ * c₂))]⟩,
       ⟨3, 3, [(((-(3 : K) * c₁)) / (c₂)), (((-(3 : K) * (v₁ : K) * c₁ * c₁ + (3 : K) * (v₂ : K) * c₁ * c₁)) / (c₂)), (((-(3 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ + (6 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ - (3 : K) * (v₁ : K) * c₁ * c₁ * c₁ - (3 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ + (3 : K) * (v₂ : K) * c₁ * c₁ * c₁)) / ((2 : K) * c₂))]⟩,
       ⟨3, 1, [(((-(3 : K) * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂))]⟩,
       ⟨3, 2, [(((-c₁ * c₁ * c₁)) / ((2 : K) * c₂ * c₂)), ((((v₁ : K) * c₁ * c₁ * c₁ * c₁ - (v₂ : K) * c₁ * c₁ * c₁ * c₁)) / ((2 : K) * c₂ * c₂)), (((-(v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (2 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / ((4 : K) * c₂ * c₂))]⟩,
       ⟨3, 3, [((((3 : K) * c₁ * c₁)) / ((2 : K) * c₂)), ((((3 : K) * (v₁ : K) * c₁ * c₁ * c₁ - (3 : K) * (v₂ : K) * c₁ * c₁ * c₁)) / ((2 : K) * c₂)), ((((3 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ - (6 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (3 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ + (3 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (3 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁)) / ((4 : K) * c₂))]⟩,
       ⟨3, 2, [(((-c₁ * c₁)) / (c₂)), (((-(4 : K) * (v₁ : K) * c₁ * c₁ * c₁ + (4 : K) * (v₂ : K) * c₁ * c₁ * c₁ - (3 : K) * c₁ * c₁ * c₁)) / ((4 : K) * c₂)), (((-(2 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ + (4 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (5 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ - (2 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (5 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁)) / ((4 : K) * c₂))]⟩,
       ⟨3, 3, [(((-(3 : K) * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂))]⟩,
       ⟨3, 2, [(((-c₁)) / ((2 : K)))]⟩,
       ⟨3, 1, [(((-(3 : K) * c₁)) / (c₂)), (((-(3 : K) * (v₁ : K) * c₁ * c₁ + (3 : K) * (v₂ : K) * c₁ * c₁)) / (c₂)), (((-(3 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ + (6 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ - (3 : K) * (v₁ : K) * c₁ * c₁ * c₁ - (3 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ + (3 : K) * (v₂ : K) * c₁ * c₁ * c₁)) / ((2 : K) * c₂))]⟩,
       ⟨3, -1, [(((-c₂ * c₂)) / ((3 : K) * c₁)), (((-(4 : K) * (v₁ : K) * c₂ * c₂ + (4 : K) * (v₂ : K) * c₂ * c₂ - (3 : K) * c₂ * c₂)) / ((12 : K))), (((-(2 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₂ * c₂ + (4 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₂ * c₂ - (5 : K) * (v₁ : K) * c₁ * c₂ * c₂ - (2 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₂ * c₂ + (5 : K) * (v₂ : K) * c₁ * c₂ * c₂)) / ((12 : K)))]⟩,
       ⟨3, 0, [(((-c₁)) / ((2 : K)))]⟩,
       ⟨3, 0, [(1 : K), (((-(3 : K) * c₁)) / ((4 : K)))]⟩,
       ⟨3, 0, [(1 : K), ((((3 : K) * c₁)) / ((4 : K)))]⟩,
       ⟨3, 0, [(1 : K), (((-(7 : K) * c₁)) / ((4 : K)))]⟩,
       ⟨3, 0, [c₁, (((-(3 : K) * (v₁ : K) * c₁ * c₁)) / ((4 : K))), ((((9 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ - (9 : K) * (v₁ : K) * c₁ * c₁ * c₁)) / ((32 : K)))]⟩,
       ⟨3, 0, [c₂, (((-(3 : K) * (v₂ : K) * c₁ * c₂)) / ((4 : K))), ((((9 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₂ - (9 : K) * (v₂ : K) * c₁ * c₁ * c₂)) / ((32 : K)))]⟩,
       ⟨1, 0, [(1 : K)]⟩,
       ⟨1, 0, [c₁]⟩,
       ⟨1, 0, [c₂]⟩,
       ⟨3, 0, [(1 : K)]⟩,
       ⟨3, 0, [c₁, (((-(7 : K) * (v₁ : K) * c₁ * c₁)) / ((4 : K))), ((((49 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ - (49 : K) * (v₁ : K) * c₁ * c₁ * c₁)) / ((32 : K)))]⟩,
       ⟨3, 0, [c₂, (((-(7 : K) * (v₂ : K) * c₁ * c₂)) / ((4 : K))), ((((49 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₂ - (49 : K) * (v₂ : K) * c₁ * c₁ * c₂)) / ((32 : K)))]⟩,
       ⟨1, 0, [(1 : K)]⟩,
       ⟨3, 1, [((((6 : K) * c₁)) / (c₂)), ((((3 : K) * (v₁ : K) * c₁ * c₁ - (12 : K) * (v₂ : K) * c₁ * c₁ - (9 : K) * c₁ * c₁)) / ((2 : K) * c₂)), ((((3 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ - (24 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ + (3 : K) * (v₁ : K) * c₁ * c₁ * c₁ + (48 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ + (24 : K) * (v₂ : K) * c₁ * c₁ * c₁)) / ((16 : K) * c₂))]⟩,
       ⟨3, 1, [(6 : K), ((((12 : K) * (v₁ : K) * c₁ - (21 : K) * (v₂ : K) * c₁ - (9 : K) * c₁)) / ((2 : K))), ((((48 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ - (168 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ - (24 : K) * (v₁ : K) * c₁ * c₁ + (147 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ + (51 : K) * (v₂ : K) * c₁ * c₁)) / ((16 : K)))]⟩,
       ⟨3, 2, [((((18 : K) * c₁)) / (c₂)), ((((72 : K) * (v₁ : K) * c₁ * c₁ - (99 : K) * (v₂ : K) * c₁ * c₁ - (27 : K) * c₁ * c₁)) / ((2 : K) * c₂)), ((((576 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ - (1584 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ - (144 : K) * (v₁ : K) * c₁ * c₁ * c₁ + (1089 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ + (225 : K) * (v₂ : K) * c₁ * c₁ * c₁)) / ((16 : K) * c₂))]⟩,
       ⟨1, 1, [(((-(3 : K) * c₁ * c₁)) / (c₂ * c₂))]⟩,
       ⟨3, 0, [(1 : K)]⟩,
       ⟨1, 0, [(((c₁ * c₁)) / (c₂ * c₂))]⟩,
       ⟨3, 0, [(((-(2 : K) * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂)), ((((8 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ - (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (7 : K) * c₁ * c₁ * c₁ * c₁)) / ((2 : K) * c₂ * c₂ * c₂)), (((-(64 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (16 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (80 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (31 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / ((16 : K) * c₂ * c₂ * c₂))]⟩,
       ⟨3, 0, [(((-(2 : K) * c₁ * c₁)) / (c₂ * c₂)), ((((11 : K) * (v₁ : K) * c₁ * c₁ * c₁ - (4 : K) * (v₂ : K) * c₁ * c₁ * c₁ + (7 : K) * c₁ * c₁ * c₁)) / ((2 : K) * c₂ * c₂)), (((-(121 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ + (88 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (89 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ - (16 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (40 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁)) / ((16 : K) * c₂ * c₂))]⟩,
       ⟨3, 0, [((((2 : K) * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂)), (((-(8 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ + (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (7 : K) * c₁ * c₁ * c₁ * c₁)) / ((2 : K) * c₂ * c₂ * c₂)), ((((64 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (16 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (80 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (31 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / ((16 : K) * c₂ * c₂ * c₂))]⟩,
       ⟨3, 1, [(((-(12 : K) * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂ * c₂)), ((((21 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (9 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (30 : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂ * c₂)), (((-(147 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (126 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (345 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (27 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (81 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (126 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / ((8 : K) * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨3, 1, [(((-(12 : K) * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂ * c₂)), ((((21 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (9 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (30 : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂ * c₂)), (((-(147 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (126 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (345 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (27 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (81 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (126 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / ((8 : K) * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨3, 2, [((((36 : K) * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂ * c₂)), (((-(90 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (90 : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂ * c₂)), ((((450 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (639 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (189 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / ((4 : K) * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨3, 1, [(((-(12 : K) * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂)), ((((30 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ + (30 : K) * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂)), (((-(150 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (213 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (63 : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / ((4 : K) * c₂ * c₂ * c₂))]⟩,
       ⟨3, 1, [(((-(12 : K) * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂)), ((((30 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ + (30 : K) * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂)), (((-(150 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (213 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (63 : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / ((4 : K) * c₂ * c₂ * c₂))]⟩,
       ⟨3, 0, [(-(1 : K))]⟩,
       ⟨3, 1, [(3 : K), ((((21 : K) * (v₁ : K) * c₁ - (21 : K) * (v₂ : K) * c₁)) / ((4 : K))), ((((147 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ - (294 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ + (75 : K) * (v₁ : K) * c₁ * c₁ + (147 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ - (75 : K) * (v₂ : K) * c₁ * c₁)) / ((32 : K)))]⟩,
       ⟨3, 0, [(((-c₂)) / (c₁)), ((((3 : K) * (v₁ : K) * c₂ - (3 : K) * (v₂ : K) * c₂)) / ((4 : K))), (((-(9 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₂ + (18 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₂ + (33 : K) * (v₁ : K) * c₁ * c₂ - (9 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₂ - (33 : K) * (v₂ : K) * c₁ * c₂)) / ((32 : K)))]⟩,
       ⟨3, 0, [(-(1 : K))]⟩,
       ⟨3, -1, [(((1 : K)) / ((3 : K))), (((-(7 : K) * (v₁ : K) * c₁ + (7 : K) * (v₂ : K) * c₁)) / ((12 : K))), ((((49 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ - (98 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ - (25 : K) * (v₁ : K) * c₁ * c₁ + (49 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ + (25 : K) * (v₂ : K) * c₁ * c₁)) / ((96 : K)))]⟩,
       ⟨3, 0, [(((-c₁)) / (c₂)), (((-(3 : K) * (v₁ : K) * c₁ * c₁ + (3 : K) * (v₂ : K) * c₁ * c₁)) / ((4 : K) * c₂)), (((-(9 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ + (18 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ - (33 : K) * (v₁ : K) * c₁ * c₁ * c₁ - (9 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ + (33 : K) * (v₂ : K) * c₁ * c₁ * c₁)) / ((32 : K) * c₂))]⟩,
       ⟨⟨3, 2, [(-(1 : K))]⟩, ⟨3, 1, [(((-c₁)) / ((6 : K))), ((((7 : K) * (v₁ : K) * c₁ * c₁ - (7 : K) * (v₂ : K) * c₁ * c₁)) / ((24 : K))), (((-(49 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ + (98 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ + (25 : K) * (v₁ : K) * c₁ * c₁ * c₁ - (49 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ - (25 : K) * (v₂ : K) * c₁ * c₁ * c₁)) / ((192 : K)))]⟩, ⟨3, 1, [(((-(6 : K))) / (c₂)), (((-(12 : K) * (v₁ : K) * c₁ + (12 : K) * (v₂ : K) * c₁ + (9 : K) * c₁)) / ((2 : K) * c₂)), (((-(6 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ + (12 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ + (3 : K) * (v₁ : K) * c₁ * c₁ - (6 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ - (3 : K) * (v₂ : K) * c₁ * c₁)) / ((2 : K) * c₂))]⟩, ⟨3, 0, [(((-c₁)) / (c₂)), ((((3 : K) * (v₁ : K) * c₁ * c₁ - (3 : K) * (v₂ : K) * c₁ * c₁)) / ((4 : K) * c₂)), (((-(9 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ + (18 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ + (9 : K) * (v₁ : K) * c₁ * c₁ * c₁ - (9 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ - (9 : K) * (v₂ : K) * c₁ * c₁ * c₁)) / ((32 : K) * c₂))]⟩⟩,
       ⟨⟨3, 0, [(-(1 : K))]⟩, ⟨3, -1, [(((-c₂)) / ((3 : K))), (((-(7 : K) * (v₁ : K) * c₁ * c₂ + (7 : K) * (v₂ : K) * c₁ * c₂ - (3 : K) * c₁ * c₂)) / ((12 : K))), (((-(49 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₂ + (98 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₂ - (91 : K) * (v₁ : K) * c₁ * c₁ * c₂ - (49 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₂ + (91 : K) * (v₂ : K) * c₁ * c₁ * c₂)) / ((96 : K)))]⟩, ⟨3, 1, [(((-(3 : K) * c₁)) / (c₂ * c₂)), ((((3 : K) * (v₁ : K) * c₁ * c₁ - (3 : K) * (v₂ : K) * c₁ * c₁)) / (c₂ * c₂)), (((-(3 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ + (6 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ + (3 : K) * (v₁ : K) * c₁ * c₁ * c₁ - (3 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ - (3 : K) * (v₂ : K) * c₁ * c₁ * c₁)) / ((2 : K) * c₂ * c₂))]⟩, ⟨3, 0, [(((-c₁)) / (c₂)), (((-(3 : K) * (v₁ : K) * c₁ * c₁ + (3 : K) * (v₂ : K) * c₁ * c₁)) / ((4 : K) * c₂)), (((-(9 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ + (18 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ - (33 : K) * (v₁ : K) * c₁ * c₁ * c₁ - (9 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ + (33 : K) * (v₂ : K) * c₁ * c₁ * c₁)) / ((32 : K) * c₂))]⟩⟩,
       ⟨⟨1, 1, [(3 : K)]⟩, ⟨1, 1, [(((-(3 : K) * c₁)) / ((2 : K)))]⟩, ⟨1, 0, [(((2 : K)) / (c₂))]⟩, ⟨1, 0, [(((-c₁)) / (c₂))]⟩⟩⟩ := by
  dsimp (config := { zeta := true, beta := true, iota := true, proj := true }) only [B1StepStgCond]
  try generalize h__d1 : ((v₁ : K) - (v₂ : K)) = d__1 at *
  refine ⟨⟨by omega, by omega, by omega, by omega, by omega, by omega,
      by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
      by omega, by omega, by omega, by omega⟩,
     ⟨by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero ((by norm_num : (6 : K) ≠ 0)) (hc2))⟩, by b1_jp,
      (by b1_om), by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero ((by norm_num : (-2 : K) ≠ 0)) hc1) (mul_ne_zero (hc2) hc2))⟩, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-1 : K) ≠ 0)) hc1) hc1) (hc2))⟩, by b1_jp,
      (by b1_om), by b1_jp⟩,
     ⟨⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-3 : K) ≠ 0)) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-3 : K) ≠ 0)) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-3 : K) ≠ 0)) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero ((by norm_num : (-3 : K) ≠ 0)) hc1) (hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero ((by norm_num : (-3 : K) ≠ 0)) hc1) (hc2)), by b1_om, by b1_om, by b1_eq⟩,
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
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp⟩,
     ⟨⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (12 : K) ≠ 0)) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (12 : K) ≠ 0)) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (12 : K) ≠ 0)) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (by norm_num : (-1 : K) ≠ 0), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (by norm_num : (3 : K) ≠ 0), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero ((by norm_num : (-1 : K) ≠ 0)) hc2) (hc1)), by b1_om, by b1_om, by b1_eq⟩,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp⟩⟩

set_option linter.unusedVariables false in
set_option maxHeartbeats 1200000 in
private theorem c3a_deep_lt_R2_cond {K : Type u} [Field K] [CharZero K]
    (v₁ v₂ v₃ : ℤ) {c₁ c₂ : K}
    (hc1 : c₁ ≠ 0) (hc2 : c₂ ≠ 0)
    (hv1 : v₁ ≤ -2)
    (hv2 : v₂ ≤ -2)
    (hv3 : v₃ = 0)
    (hcmp : 0 < 2 * v₁ - v₂ - 2)
    (hv_nz1 : ((v₁ : K) - (v₂ : K)) ≠ 0) :
    B1StepStgCond ⟨.XE (.TL), .XR, .XE (.TL), .XL, .XL, .XE (.TR), .XL, .XL, .XL, .XL, .XL, .XR, .XR, .XR, .XR, .XE (.TE 1)⟩ (v₁) (v₂) (0) c₁ c₂
      ⟨(-2 * v₁ + v₂), 0, (-v₂ + 2), (2 * v₁ - 2 * v₂)⟩ ⟨0, 2 * v₁, (-2 * v₂ + 2), (2 * v₁ - 2 * v₂)⟩ ⟨0, 2 * v₁, (-2 * v₂ + 2), (2 * v₁ - 2 * v₂)⟩
      ⟨⟨5, 1, [(1 : K)]⟩, ⟨3, 1, [(-c₁)]⟩, ⟨5, 0, [(((1 : K)) / (c₂))]⟩, ⟨3, 0, [(((-c₁)) / (c₂))]⟩⟩
      ⟨⟨3, 0, [(-(1 : K))]⟩, ⟨3, -1, [(((-c₂)) / ((3 : K))), (((-(7 : K) * (v₁ : K) * c₁ * c₂ + (7 : K) * (v₂ : K) * c₁ * c₂ - (3 : K) * c₁ * c₂)) / ((12 : K))), (((-(49 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₂ + (98 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₂ - (91 : K) * (v₁ : K) * c₁ * c₁ * c₂ - (49 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₂ + (91 : K) * (v₂ : K) * c₁ * c₁ * c₂)) / ((96 : K)))]⟩, ⟨3, 1, [(((-(3 : K) * c₁)) / (c₂ * c₂)), ((((3 : K) * (v₁ : K) * c₁ * c₁ - (3 : K) * (v₂ : K) * c₁ * c₁)) / (c₂ * c₂)), (((-(3 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ + (6 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ + (3 : K) * (v₁ : K) * c₁ * c₁ * c₁ - (3 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ - (3 : K) * (v₂ : K) * c₁ * c₁ * c₁)) / ((2 : K) * c₂ * c₂))]⟩, ⟨3, 0, [(((-c₁)) / (c₂)), (((-(3 : K) * (v₁ : K) * c₁ * c₁ + (3 : K) * (v₂ : K) * c₁ * c₁)) / ((4 : K) * c₂)), (((-(9 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ + (18 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ - (33 : K) * (v₁ : K) * c₁ * c₁ * c₁ - (9 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ + (33 : K) * (v₂ : K) * c₁ * c₁ * c₁)) / ((32 : K) * c₂))]⟩⟩
      ⟨⟨3, 0, [(-(1 : K))]⟩, ⟨3, -1, [(((-c₂)) / ((2 : K))), (((-(v₁ : K) * c₁ * c₂ + (v₂ : K) * c₁ * c₂ - c₁ * c₂)) / ((2 : K))), (((-(v₁ : K) * (v₁ : K) * c₁ * c₁ * c₂ + (2 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₂ - (3 : K) * (v₁ : K) * c₁ * c₁ * c₂ - (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₂ + (3 : K) * (v₂ : K) * c₁ * c₁ * c₂)) / ((4 : K)))]⟩, ⟨3, 1, [(((-(2 : K) * c₁)) / (c₂ * c₂))]⟩, ⟨3, 0, [(((-c₁)) / (c₂)), (((-(v₁ : K) * c₁ * c₁ + (v₂ : K) * c₁ * c₁)) / (c₂)), (((-(v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ + (2 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ - (v₁ : K) * c₁ * c₁ * c₁ - (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ + (v₂ : K) * c₁ * c₁ * c₁)) / ((2 : K) * c₂))]⟩⟩
      ⟨(-2 * v₁ + v₂), 0, (-v₂ + 2), (2 * v₁ - 2 * v₂)⟩ ⟨0, (2 * v₁ + v₂ + 2), (-3 * v₂ + 2), (2 * v₁ - 2 * v₂ + 2)⟩ ⟨0, 2 * v₁, (-2 * v₂), (2 * v₁ - 2 * v₂ - 2)⟩
      ⟨⟨3, 1, [(((-c₁)) / (c₂))]⟩,
       ⟨3, 0, [((c₁) / (c₂)), ((((3 : K) * (v₁ : K) * c₁ * c₁ - (3 : K) * (v₂ : K) * c₁ * c₁)) / ((4 : K) * c₂)), ((((9 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ - (18 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ + (33 : K) * (v₁ : K) * c₁ * c₁ * c₁ + (9 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ - (33 : K) * (v₂ : K) * c₁ * c₁ * c₁)) / ((32 : K) * c₂))]⟩,
       ⟨3, 0, [((c₁) / (c₂)), ((((v₁ : K) * c₁ * c₁ - (v₂ : K) * c₁ * c₁)) / (c₂)), ((((v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ - (2 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ + (v₁ : K) * c₁ * c₁ * c₁ + (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ - (v₂ : K) * c₁ * c₁ * c₁)) / ((2 : K) * c₂))]⟩,
       ⟨3, 1, [(-(1 : K))]⟩,
       ⟨3, 0, [(((-(1 : K))) / (c₂)), ((((3 : K) * c₁)) / ((2 : K) * c₂)), ((((3 : K) * c₁ * c₁)) / ((2 : K) * c₂))]⟩,
       ⟨3, 2, [((((3 : K) * c₁ * c₁)) / (c₂ * c₂ * c₂))]⟩,
       ⟨3, 1, [((((2 : K) * c₁ * c₁)) / (c₂ * c₂ * c₂)), (((-(3 : K) * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂))]⟩,
       ⟨3, 0, [(((c₁ * c₁)) / (c₂ * c₂)), ((((7 : K) * (v₁ : K) * c₁ * c₁ * c₁ - (7 : K) * (v₂ : K) * c₁ * c₁ * c₁)) / ((4 : K) * c₂ * c₂)), ((((49 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ - (98 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (49 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ + (49 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (49 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁)) / ((32 : K) * c₂ * c₂))]⟩,
       ⟨3, 1, [(((-c₁)) / (c₂))]⟩,
       ⟨3, 0, [(((c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂)), ((((7 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ - (7 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁)) / ((4 : K) * c₂ * c₂ * c₂)), ((((49 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (98 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (49 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (49 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (49 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / ((32 : K) * c₂ * c₂ * c₂))]⟩,
       ⟨3, 1, [(((c₁ * c₁ * c₁)) / (c₂ * c₂)), ((((7 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ - (7 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁)) / ((4 : K) * c₂ * c₂)), ((((49 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (98 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (49 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (49 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (49 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / ((32 : K) * c₂ * c₂))]⟩,
       ⟨3, 0, [(((-c₁)) / ((2 : K))), (((-(7 : K) * (v₁ : K) * c₁ * c₁ + (7 : K) * (v₂ : K) * c₁ * c₁ - (4 : K) * c₁ * c₁)) / ((8 : K))), (((-(49 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ + (98 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ - (105 : K) * (v₁ : K) * c₁ * c₁ * c₁ - (49 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ + (105 : K) * (v₂ : K) * c₁ * c₁ * c₁)) / ((64 : K)))]⟩,
       ⟨3, -1, [((c₁) / ((3 : K))), ((((7 : K) * (v₁ : K) * c₁ * c₁ - (7 : K) * (v₂ : K) * c₁ * c₁ + (9 : K) * c₁ * c₁)) / ((12 : K))), ((((49 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ - (98 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ + (175 : K) * (v₁ : K) * c₁ * c₁ * c₁ + (49 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ - (175 : K) * (v₂ : K) * c₁ * c₁ * c₁ + (48 : K) * c₁ * c₁ * c₁)) / ((96 : K)))]⟩,
       ⟨3, 1, [(((-c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂)), (((-(7 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ + (7 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁)) / ((4 : K) * c₂ * c₂ * c₂)), (((-(49 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (98 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (49 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (49 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (49 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / ((32 : K) * c₂ * c₂ * c₂))]⟩,
       ⟨3, 1, [c₁]⟩,
       ⟨3, 0, [((c₁) / (c₂))]⟩,
       ⟨3, -2, [(((c₂ * c₂ * c₂)) / ((3 : K) * c₁ * c₁)), ((((3 : K) * c₂ * c₂ * c₂)) / ((4 : K) * c₁)), (((c₂ * c₂ * c₂)) / ((2 : K)))]⟩,
       ⟨3, -1, [((c₂) / ((2 : K))), ((((7 : K) * (v₁ : K) * c₁ * c₂ - (7 : K) * (v₂ : K) * c₁ * c₂ + (4 : K) * c₁ * c₂)) / ((8 : K))), ((((49 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₂ - (98 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₂ + (105 : K) * (v₁ : K) * c₁ * c₁ * c₂ + (49 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₂ - (105 : K) * (v₂ : K) * c₁ * c₁ * c₂)) / ((64 : K)))]⟩,
       ⟨3, 0, [(1 : K), (((-(3 : K) * c₁)) / ((2 : K))), (((-(3 : K) * c₁ * c₁)) / ((2 : K)))]⟩,
       ⟨3, 0, [(1 : K), ((((9 : K) * c₁)) / ((4 : K))), ((((3 : K) * c₁ * c₁)) / ((2 : K)))]⟩,
       ⟨3, 0, [(1 : K), (((-c₁)) / ((2 : K))), (((-(3 : K) * c₁ * c₁)) / ((2 : K)))]⟩,
       ⟨3, 0, [c₁, (((-(3 : K) * (v₁ : K) * c₁ * c₁)) / ((2 : K))), ((((9 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ - (21 : K) * (v₁ : K) * c₁ * c₁ * c₁)) / ((8 : K)))]⟩,
       ⟨3, 0, [c₂, (((-(3 : K) * (v₂ : K) * c₁ * c₂)) / ((2 : K))), ((((9 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₂ - (21 : K) * (v₂ : K) * c₁ * c₁ * c₂)) / ((8 : K)))]⟩,
       ⟨1, 0, [(1 : K)]⟩,
       ⟨1, 0, [c₁]⟩,
       ⟨1, 0, [c₂]⟩,
       ⟨3, 0, [(1 : K)]⟩,
       ⟨1, 0, [c₁]⟩,
       ⟨3, 0, [c₂, (((-(v₂ : K) * c₁ * c₂)) / ((2 : K))), ((((v₂ : K) * (v₂ : K) * c₁ * c₁ * c₂ - (13 : K) * (v₂ : K) * c₁ * c₁ * c₂)) / ((8 : K)))]⟩,
       ⟨2, 0, [(1 : K)]⟩,
       ⟨3, 0, [(((-c₁)) / (c₂)), ((((3 : K) * (v₁ : K) * c₁ * c₁ + (3 : K) * c₁ * c₁)) / ((2 : K) * c₂)), (((-(9 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ + (3 : K) * (v₁ : K) * c₁ * c₁ * c₁ + (12 : K) * c₁ * c₁ * c₁)) / ((8 : K) * c₂))]⟩,
       ⟨3, 0, [(-(1 : K)), ((((3 : K) * (v₂ : K) * c₁ + (3 : K) * c₁)) / ((2 : K))), (((-(9 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ + (3 : K) * (v₂ : K) * c₁ * c₁ + (12 : K) * c₁ * c₁)) / ((8 : K)))]⟩,
       ⟨3, 0, [((c₁) / (c₂)), (((-(3 : K) * (v₂ : K) * c₁ * c₁ - (3 : K) * c₁ * c₁)) / ((2 : K) * c₂)), ((((9 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ - (3 : K) * (v₂ : K) * c₁ * c₁ * c₁ - (12 : K) * c₁ * c₁ * c₁)) / ((8 : K) * c₂))]⟩,
       ⟨1, 2, [((((3 : K) * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂))]⟩,
       ⟨3, 0, [(1 : K)]⟩,
       ⟨2, 0, [(((c₁ * c₁)) / (c₂ * c₂)), ((((7 : K) * (v₁ : K) * c₁ * c₁ * c₁ - (7 : K) * (v₂ : K) * c₁ * c₁ * c₁)) / ((4 : K) * c₂ * c₂))]⟩,
       ⟨3, 1, [((((2 : K) * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂ * c₂)), ((((7 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (9 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (6 : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / ((2 : K) * c₂ * c₂ * c₂ * c₂)), ((((49 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (126 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (35 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (81 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (7 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / ((16 : K) * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨2, 0, [(((c₁ * c₁)) / (c₂ * c₂)), ((((7 : K) * (v₁ : K) * c₁ * c₁ * c₁ - (7 : K) * (v₂ : K) * c₁ * c₁ * c₁)) / ((4 : K) * c₂ * c₂))]⟩,
       ⟨3, 1, [(((-(2 : K) * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂ * c₂)), (((-(7 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (9 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (6 : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / ((2 : K) * c₂ * c₂ * c₂ * c₂)), (((-(49 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (126 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (35 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (81 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (7 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / ((16 : K) * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨3, 1, [(((-(2 : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂ * c₂ * c₂)), (((-(v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (9 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (12 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / ((2 : K) * c₂ * c₂ * c₂ * c₂ * c₂)), (((-(v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (18 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (59 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (81 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (115 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (24 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / ((16 : K) * c₂ * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨3, 1, [(((-(2 : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂ * c₂ * c₂)), (((-(v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (9 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (12 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / ((2 : K) * c₂ * c₂ * c₂ * c₂ * c₂)), (((-(v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (18 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (59 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (81 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (115 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (24 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / ((16 : K) * c₂ * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨3, 1, [(((-(2 : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂ * c₂ * c₂)), (((-(7 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (15 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (12 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / ((2 : K) * c₂ * c₂ * c₂ * c₂ * c₂)), (((-(49 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (210 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (119 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (225 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (175 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (24 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / ((16 : K) * c₂ * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨2, 0, [(((-c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂)), (((-(v₁ : K) * c₁ * c₁ * c₁ * c₁ + (7 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (6 : K) * c₁ * c₁ * c₁ * c₁)) / ((4 : K) * c₂ * c₂ * c₂))]⟩,
       ⟨1, 1, [((((3 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ - (3 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁)) / ((2 : K) * c₂ * c₂ * c₂))]⟩,
       ⟨3, 0, [(-(1 : K))]⟩,
       ⟨3, 0, [(-(1 : K)), (((-(3 : K) * (v₁ : K) * c₁ + (3 : K) * (v₂ : K) * c₁)) / ((2 : K))), (((-(9 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ + (18 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ - (21 : K) * (v₁ : K) * c₁ * c₁ - (9 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ + (21 : K) * (v₂ : K) * c₁ * c₁)) / ((8 : K)))]⟩,
       ⟨1, 0, [((((3 : K) * (v₁ : K) * c₂ * c₂ - (3 : K) * (v₂ : K) * c₂ * c₂)) / ((4 : K) * c₁))]⟩,
       ⟨3, 0, [(-(1 : K))]⟩,
       ⟨3, 0, [(-(1 : K)), ((((3 : K) * (v₁ : K) * c₁ - (3 : K) * (v₂ : K) * c₁)) / ((2 : K))), (((-(9 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ + (18 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ + (21 : K) * (v₁ : K) * c₁ * c₁ - (9 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ - (21 : K) * (v₂ : K) * c₁ * c₁)) / ((8 : K)))]⟩,
       ⟨1, 0, [((((4 : K) * c₁)) / ((3 : K) * c₂ * c₂ * ((v₁ : K) - (v₂ : K))))]⟩,
       ⟨⟨3, 1, [(1 : K)]⟩, ⟨2, 1, [(-c₁), ((((3 : K) * (v₁ : K) * c₁ * c₁ - (3 : K) * (v₂ : K) * c₁ * c₁)) / ((2 : K)))]⟩, ⟨1, 0, [(((1 : K)) / (c₂))]⟩, ⟨3, 0, [(((-c₁)) / (c₂)), ((((3 : K) * (v₁ : K) * c₁ * c₁ - (3 : K) * (v₂ : K) * c₁ * c₁)) / ((2 : K) * c₂)), (((-(9 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ + (18 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ + (21 : K) * (v₁ : K) * c₁ * c₁ * c₁ - (9 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ - (21 : K) * (v₂ : K) * c₁ * c₁ * c₁)) / ((8 : K) * c₂))]⟩⟩,
       ⟨⟨1, 0, [(-(1 : K))]⟩, ⟨1, -2, [(((-(4 : K) * c₂)) / ((9 : K) * c₁ * ((v₁ : K) - (v₂ : K))))]⟩, ⟨1, 2, [((((3 : K) * c₁ * c₁)) / (c₂ * c₂ * c₂))]⟩, ⟨1, 0, [((((4 : K) * c₁)) / ((3 : K) * c₂ * c₂ * ((v₁ : K) - (v₂ : K))))]⟩⟩,
       ⟨⟨1, 0, [(-(1 : K))]⟩, ⟨1, -1, [(((-c₂)) / ((2 : K)))]⟩, ⟨1, 1, [((((3 : K) * (v₁ : K) * c₁ - (3 : K) * (v₂ : K) * c₁)) / ((2 : K) * c₂))]⟩, ⟨1, 0, [((((3 : K) * (v₁ : K) * c₁ - (3 : K) * (v₂ : K) * c₁)) / ((4 : K)))]⟩⟩⟩ := by
  dsimp (config := { zeta := true, beta := true, iota := true, proj := true }) only [B1StepStgCond]
  try generalize h__d1 : ((v₁ : K) - (v₂ : K)) = d__1 at *
  refine ⟨⟨by omega, by omega, by omega, by omega, by omega, by omega,
      by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
      by omega, by omega, by omega, by omega⟩,
     ⟨by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero ((by norm_num : (-1 : K) ≠ 0)) (hc2))⟩, by b1_jp,
      (by b1_om), by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (2 : K) ≠ 0)) hc1) hc1) (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2))⟩, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero (hc1) ((by norm_num : (3 : K) ≠ 0)))⟩, by b1_jp,
      (by b1_om), by b1_jp⟩,
     ⟨⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-1 : K) ≠ 0)) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-1 : K) ≠ 0)) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-1 : K) ≠ 0)) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero ((by norm_num : (-1 : K) ≠ 0)) hc1) (hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero ((by norm_num : (-1 : K) ≠ 0)) hc1) (hc2)), by b1_om, by b1_om, by b1_eq⟩,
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
      (by b1_om), by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_zto, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (3 : K) ≠ 0)) hc1) hc1) hc1) hc1) hv_nz1) (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (2 : K) ≠ 0)) hc2) hc2) hc2))⟩, by b1_jp⟩,
     ⟨⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (2 : K) ≠ 0)) hc1) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (2 : K) ≠ 0)) hc1) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (2 : K) ≠ 0)) hc1) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (by norm_num : (-1 : K) ≠ 0), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (by norm_num : (-1 : K) ≠ 0), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (3 : K) ≠ 0)) hc2) hc2) hv_nz1) (mul_ne_zero ((by norm_num : (4 : K) ≠ 0)) hc1)), by b1_om, by b1_om, by b1_eq⟩,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp⟩⟩

set_option linter.unusedVariables false in
set_option maxHeartbeats 1200000 in
private theorem c3a_deep_lt_R3_cond {K : Type u} [Field K] [CharZero K]
    (v₁ v₂ v₃ : ℤ) {c₁ c₂ : K}
    (hc1 : c₁ ≠ 0) (hc2 : c₂ ≠ 0)
    (hv1 : v₁ ≤ -2)
    (hv2 : v₂ ≤ -2)
    (hv3 : v₃ = 0)
    (hcmp : 0 < 2 * v₁ - v₂ - 2)
    (hv_nz1 : ((v₁ : K) - (v₂ : K)) ≠ 0) :
    B1StepStgCond ⟨.XE (.TL), .XR, .XE (.TL), .XL, .XL, .XE (.TR), .XL, .XL, .XR, .XR, .XE (.TE 2), .XR, .XR, .XR, .XR, .XL⟩ (v₁) (v₂) (0) c₁ c₂
      ⟨(-2 * v₁ + v₂), 0, (-v₂ + 2), (2 * v₁ - 2 * v₂)⟩ ⟨(-4 * v₁ + 2 * v₂), 0, (-2 * v₁ + 2), (2 * v₁ - 2 * v₂)⟩ ⟨(-4 * v₁ + 2 * v₂), 0, (-2 * v₁ + 2), (2 * v₁ - 2 * v₂)⟩
      ⟨⟨3, 1, [(1 : K)]⟩, ⟨2, 1, [(-c₁), ((((3 : K) * (v₁ : K) * c₁ * c₁ - (3 : K) * (v₂ : K) * c₁ * c₁)) / ((2 : K)))]⟩, ⟨1, 0, [(((1 : K)) / (c₂))]⟩, ⟨3, 0, [(((-c₁)) / (c₂)), ((((3 : K) * (v₁ : K) * c₁ * c₁ - (3 : K) * (v₂ : K) * c₁ * c₁)) / ((2 : K) * c₂)), (((-(9 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ + (18 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ + (21 : K) * (v₁ : K) * c₁ * c₁ * c₁ - (9 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ - (21 : K) * (v₂ : K) * c₁ * c₁ * c₁)) / ((8 : K) * c₂))]⟩⟩
      ⟨⟨3, 2, [(-(1 : K))]⟩, ⟨3, 1, [(((-c₁)) / ((6 : K))), ((((7 : K) * (v₁ : K) * c₁ * c₁ - (7 : K) * (v₂ : K) * c₁ * c₁)) / ((24 : K))), (((-(49 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ + (98 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ + (25 : K) * (v₁ : K) * c₁ * c₁ * c₁ - (49 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ - (25 : K) * (v₂ : K) * c₁ * c₁ * c₁)) / ((192 : K)))]⟩, ⟨3, 1, [(((-(6 : K))) / (c₂)), (((-(12 : K) * (v₁ : K) * c₁ + (12 : K) * (v₂ : K) * c₁ + (9 : K) * c₁)) / ((2 : K) * c₂)), (((-(6 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ + (12 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ + (3 : K) * (v₁ : K) * c₁ * c₁ - (6 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ - (3 : K) * (v₂ : K) * c₁ * c₁)) / ((2 : K) * c₂))]⟩, ⟨3, 0, [(((-c₁)) / (c₂)), ((((3 : K) * (v₁ : K) * c₁ * c₁ - (3 : K) * (v₂ : K) * c₁ * c₁)) / ((4 : K) * c₂)), (((-(9 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ + (18 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ + (9 : K) * (v₁ : K) * c₁ * c₁ * c₁ - (9 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ - (9 : K) * (v₂ : K) * c₁ * c₁ * c₁)) / ((32 : K) * c₂))]⟩⟩
      ⟨⟨3, 2, [(-(6 : K))]⟩, ⟨3, 1, [(-(2 : K) * c₁), ((2 : K) * (v₁ : K) * c₁ * c₁ - (2 : K) * (v₂ : K) * c₁ * c₁), (-(v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ + (2 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ + (v₁ : K) * c₁ * c₁ * c₁ - (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ - (v₂ : K) * c₁ * c₁ * c₁)]⟩, ⟨3, 1, [(((-(3 : K))) / (c₂)), ((((3 : K) * c₁)) / (c₂))]⟩, ⟨3, 0, [(((-c₁)) / (c₂)), ((((v₁ : K) * c₁ * c₁ - (v₂ : K) * c₁ * c₁)) / (c₂)), (((-(v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ + (2 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ + (v₁ : K) * c₁ * c₁ * c₁ - (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ - (v₂ : K) * c₁ * c₁ * c₁)) / ((2 : K) * c₂))]⟩⟩
      ⟨(-4 * v₁ + 2 * v₂ - 2), 0, (-2 * v₁), (2 * v₁ - 2 * v₂)⟩ ⟨(-2 * v₁ + v₂ + 2), (2 * v₁ + 2), (-2 * v₁ - v₂ + 2), (2 * v₁ - 2 * v₂)⟩ ⟨(-4 * v₁ + 2 * v₂), 0, (-2 * v₁ + 2), (2 * v₁ - 2 * v₂)⟩
      ⟨⟨3, 1, [(((-c₁)) / (c₂)), ((((3 : K) * (v₁ : K) * c₁ * c₁ - (3 : K) * (v₂ : K) * c₁ * c₁)) / ((2 : K) * c₂)), (((-(9 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ + (18 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ + (21 : K) * (v₁ : K) * c₁ * c₁ * c₁ - (9 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ - (21 : K) * (v₂ : K) * c₁ * c₁ * c₁)) / ((8 : K) * c₂))]⟩,
       ⟨3, 2, [((c₁) / (c₂)), (((-(3 : K) * (v₁ : K) * c₁ * c₁ + (3 : K) * (v₂ : K) * c₁ * c₁)) / ((4 : K) * c₂)), ((((9 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ - (18 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ - (9 : K) * (v₁ : K) * c₁ * c₁ * c₁ + (9 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ + (9 : K) * (v₂ : K) * c₁ * c₁ * c₁)) / ((32 : K) * c₂))]⟩,
       ⟨3, 2, [((((6 : K) * c₁)) / (c₂)), (((-(6 : K) * (v₁ : K) * c₁ * c₁ + (6 : K) * (v₂ : K) * c₁ * c₁)) / (c₂)), ((((3 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ - (6 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ - (3 : K) * (v₁ : K) * c₁ * c₁ * c₁ + (3 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ + (3 : K) * (v₂ : K) * c₁ * c₁ * c₁)) / (c₂))]⟩,
       ⟨1, 3, [(-(1 : K))]⟩,
       ⟨1, 2, [(((-(6 : K))) / (c₂))]⟩,
       ⟨3, 2, [((((6 : K) * c₁)) / (c₂ * c₂)), (((-(9 : K) * c₁ * c₁)) / ((2 : K) * c₂ * c₂))]⟩,
       ⟨3, 1, [((((3 : K) * c₁)) / (c₂ * c₂)), (((-(9 : K) * (v₁ : K) * c₁ * c₁ + (9 : K) * (v₂ : K) * c₁ * c₁ - (18 : K) * c₁ * c₁)) / ((2 : K) * c₂ * c₂)), ((((27 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ - (54 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ + (45 : K) * (v₁ : K) * c₁ * c₁ * c₁ + (27 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ - (45 : K) * (v₂ : K) * c₁ * c₁ * c₁ + (36 : K) * c₁ * c₁ * c₁)) / ((8 : K) * c₂ * c₂))]⟩,
       ⟨3, 0, [(((c₁ * c₁)) / (c₂ * c₂)), (((-(7 : K) * (v₁ : K) * c₁ * c₁ * c₁ + (7 : K) * (v₂ : K) * c₁ * c₁ * c₁)) / ((4 : K) * c₂ * c₂)), ((((49 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ - (98 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (25 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ + (49 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (25 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁)) / ((32 : K) * c₂ * c₂))]⟩,
       ⟨3, 5, [(((-(6 : K) * c₁)) / (c₂)), ((((9 : K) * (v₁ : K) * c₁ * c₁ - (9 : K) * (v₂ : K) * c₁ * c₁)) / (c₂)), (((-(27 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ + (54 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ + (63 : K) * (v₁ : K) * c₁ * c₁ * c₁ - (27 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ - (63 : K) * (v₂ : K) * c₁ * c₁ * c₁)) / ((4 : K) * c₂))]⟩,
       ⟨1, 2, [((((6 : K) * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂))]⟩,
       ⟨1, 3, [(((c₁ * c₁ * c₁)) / (c₂ * c₂))]⟩,
       ⟨3, 4, [(((-(2 : K) * c₁ * c₁)) / (c₂)), ((((7 : K) * (v₁ : K) * c₁ * c₁ * c₁ - (7 : K) * (v₂ : K) * c₁ * c₁ * c₁)) / ((2 : K) * c₂)), (((-(49 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ + (98 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (25 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ - (49 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (25 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁)) / ((16 : K) * c₂))]⟩,
       ⟨3, 3, [(((c₁ * c₁)) / (c₂)), (((-(13 : K) * (v₁ : K) * c₁ * c₁ * c₁ + (13 : K) * (v₂ : K) * c₁ * c₁ * c₁ + (8 : K) * c₁ * c₁ * c₁)) / ((4 : K) * c₂)), ((((169 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ - (338 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (317 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ + (169 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (317 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁)) / ((32 : K) * c₂))]⟩,
       ⟨3, 5, [(((-(6 : K) * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂)), ((((39 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ - (39 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁)) / ((2 : K) * c₂ * c₂ * c₂)), (((-(507 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (1014 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (327 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (507 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (327 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / ((16 : K) * c₂ * c₂ * c₂))]⟩,
       ⟨1, 3, [c₁]⟩,
       ⟨1, 2, [((((6 : K) * c₁)) / (c₂))]⟩,
       ⟨3, -2, [(((c₂ * c₂)) / ((6 : K) * c₁)), (((c₂ * c₂)) / ((3 : K)))]⟩,
       ⟨3, -1, [((c₁) / ((3 : K))), (((-(v₁ : K) * c₁ * c₁ + (v₂ : K) * c₁ * c₁)) / ((12 : K))), ((((v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ - (2 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ + (59 : K) * (v₁ : K) * c₁ * c₁ * c₁ + (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ - (59 : K) * (v₂ : K) * c₁ * c₁ * c₁)) / ((96 : K)))]⟩,
       ⟨1, 0, [(1 : K)]⟩,
       ⟨3, 0, [(1 : K), ((((5 : K) * c₁)) / ((4 : K))), (((-(3 : K) * c₁ * c₁)) / ((2 : K)))]⟩,
       ⟨3, 0, [(1 : K), (-(3 : K) * c₁), ((((3 : K) * c₁ * c₁)) / ((2 : K)))]⟩,
       ⟨1, 0, [c₁]⟩,
       ⟨1, 0, [c₂]⟩,
       ⟨1, 0, [(1 : K)]⟩,
       ⟨3, 0, [c₁, ((((5 : K) * (v₁ : K) * c₁ * c₁)) / ((4 : K))), ((((25 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ - (73 : K) * (v₁ : K) * c₁ * c₁ * c₁)) / ((32 : K)))]⟩,
       ⟨3, 0, [c₂, ((((5 : K) * (v₂ : K) * c₁ * c₂)) / ((4 : K))), ((((25 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₂ - (73 : K) * (v₂ : K) * c₁ * c₁ * c₂)) / ((32 : K)))]⟩,
       ⟨1, 0, [(1 : K)]⟩,
       ⟨3, 0, [c₁, (-(3 : K) * (v₁ : K) * c₁ * c₁), ((((9 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ - (6 : K) * (v₁ : K) * c₁ * c₁ * c₁)) / ((2 : K)))]⟩,
       ⟨3, 0, [c₂, (-(3 : K) * (v₂ : K) * c₁ * c₂), ((((9 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₂ - (6 : K) * (v₂ : K) * c₁ * c₁ * c₂)) / ((2 : K)))]⟩,
       ⟨1, 0, [(1 : K)]⟩,
       ⟨1, 2, [(((-(6 : K) * c₁)) / (c₂))]⟩,
       ⟨1, 2, [(-(6 : K))]⟩,
       ⟨1, 4, [((((36 : K) * c₁)) / (c₂))]⟩,
       ⟨3, 2, [((((6 : K) * c₁ * c₁)) / (c₂ * c₂)), ((((15 : K) * (v₁ : K) * c₁ * c₁ * c₁ - (9 : K) * c₁ * c₁ * c₁)) / ((2 : K) * c₂ * c₂)), ((((75 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ - (309 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁)) / ((16 : K) * c₂ * c₂))]⟩,
       ⟨3, 2, [((((6 : K) * c₁)) / (c₂)), ((((15 : K) * (v₂ : K) * c₁ * c₁ - (9 : K) * c₁ * c₁)) / ((2 : K) * c₂)), ((((75 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ - (309 : K) * (v₂ : K) * c₁ * c₁ * c₁)) / ((16 : K) * c₂))]⟩,
       ⟨1, 0, [(((c₁ * c₁)) / (c₂ * c₂))]⟩,
       ⟨3, 1, [((((3 : K) * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂)), (((-(39 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ + (3 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (36 : K) * c₁ * c₁ * c₁ * c₁)) / ((4 : K) * c₂ * c₂ * c₂)), ((((507 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (78 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (609 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (3 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (33 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (144 : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / ((32 : K) * c₂ * c₂ * c₂))]⟩,
       ⟨3, 1, [((((3 : K) * c₁ * c₁)) / (c₂ * c₂)), (((-(27 : K) * (v₁ : K) * c₁ * c₁ * c₁ + (9 : K) * (v₂ : K) * c₁ * c₁ * c₁ - (18 : K) * c₁ * c₁ * c₁)) / ((2 : K) * c₂ * c₂)), ((((243 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ - (162 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (189 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ + (27 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (45 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (36 : K) * c₁ * c₁ * c₁ * c₁)) / ((8 : K) * c₂ * c₂))]⟩,
       ⟨1, 5, [(((-(81 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (81 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 3, [(((-(18 : K) * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 7, [(((-(486 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (486 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 5, [(((-(108 : K) * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 3, [(((-(18 : K) * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂))]⟩,
       ⟨1, 3, [(((-(18 : K) * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂))]⟩,
       ⟨1, 4, [(((-(27 : K) * (v₁ : K) * c₁ * c₁ * c₁ + (27 : K) * (v₂ : K) * c₁ * c₁ * c₁)) / (c₂))]⟩,
       ⟨1, 2, [(-(6 : K))]⟩,
       ⟨1, 0, [(((-c₂)) / (c₁))]⟩,
       ⟨1, -4, [(((-c₂)) / ((27 : K) * c₁ * c₁ * c₁ * ((v₁ : K) - (v₂ : K))))]⟩,
       ⟨1, -2, [(((-(1 : K))) / ((6 : K)))]⟩,
       ⟨1, 0, [(((-c₁)) / (c₂))]⟩,
       ⟨⟨1, -1, [((c₂) / ((27 : K) * c₁ * c₁ * c₁ * ((v₁ : K) - (v₂ : K))))]⟩, ⟨1, 1, [(((-c₁)) / ((6 : K)))]⟩, ⟨1, -2, [(((2 : K)) / ((9 : K) * c₁ * c₁ * c₁ * ((v₁ : K) - (v₂ : K))))]⟩, ⟨1, 0, [(((-c₁)) / (c₂))]⟩⟩,
       ⟨⟨1, 4, [(((-(27 : K) * (v₁ : K) * c₁ * c₁ * c₁ + (27 : K) * (v₂ : K) * c₁ * c₁ * c₁)) / (c₂))]⟩, ⟨1, 2, [((((9 : K) * (v₁ : K) * c₁ * c₁ * c₁ - (9 : K) * (v₂ : K) * c₁ * c₁ * c₁)) / ((2 : K)))]⟩, ⟨1, 2, [((((6 : K) * c₁)) / (c₂ * c₂))]⟩, ⟨1, 0, [(((-c₁)) / (c₂))]⟩⟩,
       ⟨⟨1, 2, [(-(6 : K))]⟩, ⟨1, 1, [(-(2 : K) * c₁)]⟩, ⟨1, 1, [(((-(3 : K))) / (c₂))]⟩, ⟨1, 0, [(((-c₁)) / (c₂))]⟩⟩⟩ := by
  dsimp (config := { zeta := true, beta := true, iota := true, proj := true }) only [B1StepStgCond]
  try generalize h__d1 : ((v₁ : K) - (v₂ : K)) = d__1 at *
  refine ⟨⟨by omega, by omega, by omega, by omega, by omega, by omega,
      by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
      by omega, by omega, by omega, by omega⟩,
     ⟨by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero ((by norm_num : (-6 : K) ≠ 0)) (hc2))⟩, by b1_jp,
      (by b1_om), by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero ((by norm_num : (3 : K) ≠ 0)) hc1) (mul_ne_zero (hc2) hc2))⟩, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (hc1) hc1) (hc2))⟩, by b1_jp,
      (by b1_om), by b1_jp⟩,
     ⟨⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-6 : K) ≠ 0)) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-6 : K) ≠ 0)) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-6 : K) ≠ 0)) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero ((by norm_num : (-6 : K) ≠ 0)) hc1) (hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero ((by norm_num : (-6 : K) ≠ 0)) hc1) (hc2)), by b1_om, by b1_om, by b1_eq⟩,
      by b1_jp,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (hc1) hc1) (mul_ne_zero (hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩⟩,
     ⟨by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev⟩,
     ⟨by b1_jp, (by b1_om), by b1_jp, by b1_jp,
      by b1_jp, (by b1_om), by b1_jp,
      by b1_jp, by b1_jp, (by b1_om), by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_zto, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-81 : K) ≠ 0)) hc1) hc1) hc1) hc1) hc1) hc1) hv_nz1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2) hc2))⟩, by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp⟩,
     ⟨⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (18 : K) ≠ 0)) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (18 : K) ≠ 0)) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (18 : K) ≠ 0)) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-27 : K) ≠ 0)) hc1) hc1) hc1) hv_nz1) (hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (by norm_num : (-6 : K) ≠ 0), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero ((by norm_num : (-1 : K) ≠ 0)) hc2) (hc1)), by b1_om, by b1_om, by b1_eq⟩,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp⟩⟩

set_option maxHeartbeats 1600000 in
theorem classB1_c3a_deep_lt_norm {K : Type u} [Field K] [CharZero K]
    {F₀ F₁ F₂ F₃ : RatFunc K} {v₁ v₂ v₃ : ℤ} {c₁ c₂ : K}
    (hc1 : c₁ ≠ 0) (hc2 : c₂ ≠ 0)
    (hF₀ : HasOrdVal F₀ 0 1) (hF₁ : HasOrdVal F₁ v₁ c₁)
    (hF₂ : HasOrdVal F₂ v₂ c₂) (hF₃ : HasOrdVal F₃ v₃ 1)
    (hv1 : v₁ ≤ -2) (hv2 : v₂ ≤ -2) (hv3 : v₃ = 0) (hcmp : 0 < 2 * v₁ - v₂ - 2) :
    B1NormGoal F₀ F₁ F₂ F₃ := by
  rw [hv3] at hF₃
  have hv_nz1 : ((v₁ : K) - (v₂ : K)) ≠ 0 := by
    have heq : ((v₁ : K) - (v₂ : K)) = (((v₁ - v₂) : ℤ) : K) := by first | rfl | (push_cast; ring)
    rw [heq]; exact Int.cast_ne_zero.mpr (by omega)
  have hcM0 := c3a_deep_lt_M0_cond v₁ v₂ v₃ hc1 hc2 hv1 hv2 hv3 hcmp hv_nz1
  have hM0 := mkB1CurveBlockD_xtK hF₀ hF₁ hF₂ hF₃ 5 (by b1_om) (-v₂ + 2) (-2 * v₁ + v₂) 2 (by b1_om) 0 1
    (C_k := (((1 : K)) / (c₂))) (A_k := (1 : K)) (div_ne_zero ((by norm_num : (1 : K) ≠ 0)) (hc2)) (by norm_num : (1 : K) ≠ 0) (.XR) (.XL) hcM0.1 hcM0.2.1
    (2 * v₁ - 2 * v₂) 0 _ _ (by b1_om) (by b1_om) hcM0.2.2.1 hcM0.2.2.2
  have hcM1 := c3a_deep_lt_M1_cond v₁ v₂ v₃ hc1 hc2 hv1 hv2 hv3 hcmp hv_nz1
  have hM1 := mkB1CurveBlockD_xtK hF₀ hF₁ hF₂ hF₃ 5 (by b1_om) (-v₂ + 2) (-2 * v₁ + v₂) 2 (by b1_om) 0 1
    (C_k := (((2 : K)) / (c₂))) (A_k := (1 : K)) (div_ne_zero ((by norm_num : (2 : K) ≠ 0)) (hc2)) (by norm_num : (1 : K) ≠ 0) (.XR) (.XL) hcM1.1 hcM1.2.1
    (2 * v₁ - 2 * v₂) 0 _ _ (by b1_om) (by b1_om) hcM1.2.2.1 hcM1.2.2.2
  have hcM2 := c3a_deep_lt_M2_cond v₁ v₂ v₃ hc1 hc2 hv1 hv2 hv3 hcmp hv_nz1
  have hM2 := mkB1CurveBlockD_xtK hF₀ hF₁ hF₂ hF₃ 5 (by b1_om) (-v₂ + 2) (-2 * v₁ + v₂) 2 (by b1_om) 0 1
    (C_k := (((1 : K)) / (c₂))) (A_k := (2 : K)) (div_ne_zero ((by norm_num : (1 : K) ≠ 0)) (hc2)) (by norm_num : (2 : K) ≠ 0) (.XR) (.XL) hcM2.1 hcM2.2.1
    (2 * v₁ - 2 * v₂) 0 _ _ (by b1_om) (by b1_om) hcM2.2.2.1 hcM2.2.2.2
  have hcM3 := c3a_deep_lt_M3_cond v₁ v₂ v₃ hc1 hc2 hv1 hv2 hv3 hcmp hv_nz1
  have hM3 := mkB1CurveBlockD_xtK hF₀ hF₁ hF₂ hF₃ 5 (by b1_om) (-v₂ + 2) (-2 * v₁ + v₂) 2 (by b1_om) 0 1
    (C_k := (((3 : K)) / (c₂))) (A_k := (1 : K)) (div_ne_zero ((by norm_num : (3 : K) ≠ 0)) (hc2)) (by norm_num : (1 : K) ≠ 0) (.XR) (.XL) hcM3.1 hcM3.2.1
    (2 * v₁ - 2 * v₂) 0 _ _ (by b1_om) (by b1_om) hcM3.2.2.1 hcM3.2.2.2
  have hcM4 := c3a_deep_lt_M4_cond v₁ v₂ v₃ hc1 hc2 hv1 hv2 hv3 hcmp hv_nz1
  have hM4 := mkB1CurveBlockD_xtK hF₀ hF₁ hF₂ hF₃ 5 (by b1_om) (-v₂ + 2) (-2 * v₁ + v₂) 2 (by b1_om) 0 1
    (C_k := (((1 : K)) / (c₂))) (A_k := (3 : K)) (div_ne_zero ((by norm_num : (1 : K) ≠ 0)) (hc2)) (by norm_num : (3 : K) ≠ 0) (.XR) (.XL) hcM4.1 hcM4.2.1
    (2 * v₁ - 2 * v₂) 0 _ _ (by b1_om) (by b1_om) hcM4.2.2.1 hcM4.2.2.2
  have hcM5 := c3a_deep_lt_M5_cond v₁ v₂ v₃ hc1 hc2 hv1 hv2 hv3 hcmp hv_nz1
  have hM5 := mkB1CurveBlockD_xtK hF₀ hF₁ hF₂ hF₃ 5 (by b1_om) (-v₂ + 2) (-2 * v₁ + v₂) 2 (by b1_om) 0 1
    (C_k := (((2 : K)) / (c₂))) (A_k := (3 : K)) (div_ne_zero ((by norm_num : (2 : K) ≠ 0)) (hc2)) (by norm_num : (3 : K) ≠ 0) (.XR) (.XL) hcM5.1 hcM5.2.1
    (2 * v₁ - 2 * v₂) 0 _ _ (by b1_om) (by b1_om) hcM5.2.2.1 hcM5.2.2.2
  have hL0 := b1_step_ord_xt_staged hF₀ hF₁ hF₂ hF₃ hM0.2.2 hM1.2.2 hM2.2.2 _ _ _ _ _ (c3a_deep_lt_L0_cond v₁ v₂ v₃ hc1 hc2 hv1 hv2 hv3 hcmp hv_nz1)
  have hL1 := b1_step_ord_xt_staged hF₀ hF₁ hF₂ hF₃ hL0.2.1 hM3.2.2 hM4.2.2 _ _ _ _ _ (c3a_deep_lt_L1_cond v₁ v₂ v₃ hc1 hc2 hv1 hv2 hv3 hcmp hv_nz1)
  have hL2 := b1_step_ord_xt_staged hF₀ hF₁ hF₂ hF₃ hL0.2.2.1 hL1.2.2.1 hM5.2.2 _ _ _ _ _ (c3a_deep_lt_L2_cond v₁ v₂ v₃ hc1 hc2 hv1 hv2 hv3 hcmp hv_nz1)
  have hL3 := b1_step_ord_xt_staged hF₀ hF₁ hF₂ hF₃ hL0.2.2.2 hL1.2.2.2 hL2.2.2.2 _ _ _ _ _ (c3a_deep_lt_L3_cond v₁ v₂ v₃ hc1 hc2 hv1 hv2 hv3 hcmp hv_nz1)
  have hR0 := b1_step_ord_xt_staged hF₀ hF₁ hF₂ hF₃ hM2.2.2 hM4.2.2 hM5.2.2 _ _ _ _ _ (c3a_deep_lt_R0_cond v₁ v₂ v₃ hc1 hc2 hv1 hv2 hv3 hcmp hv_nz1)
  have hR1 := b1_step_ord_xt_staged hF₀ hF₁ hF₂ hF₃ hM1.2.2 hM3.2.2 hR0.2.2.2 _ _ _ _ _ (c3a_deep_lt_R1_cond v₁ v₂ v₃ hc1 hc2 hv1 hv2 hv3 hcmp hv_nz1)
  have hR2 := b1_step_ord_xt_staged hF₀ hF₁ hF₂ hF₃ hM0.2.2 hR1.2.2.1 hR0.2.2.1 _ _ _ _ _ (c3a_deep_lt_R2_cond v₁ v₂ v₃ hc1 hc2 hv1 hv2 hv3 hcmp hv_nz1)
  have hR3 := b1_step_ord_xt_staged hF₀ hF₁ hF₂ hF₃ hR2.2.1 hR1.2.1 hR0.2.1 _ _ _ _ _ (c3a_deep_lt_R3_cond v₁ v₂ v₃ hc1 hc2 hv1 hv2 hv3 hcmp hv_nz1)
  refine finish_xt_chamber ⟨hM0.1, hM0.2.1⟩ ⟨hM1.1, hM1.2.1⟩ ⟨hM2.1, hM2.2.1⟩
    ⟨hM3.1, hM3.2.1⟩ ⟨hM4.1, hM4.2.1⟩ ⟨hM5.1, hM5.2.1⟩
    hL0.1 hL1.1 hL2.1 hL3.1 hR0.1 hR1.1 hR2.1 hR3.1 3 0 1 ?_
  simp only [leftPath, rightPath, step₁₂₃, step₁₂₄, step₁₃₄, step₂₃₄, onTriple, readTriple,
    Function.update_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Fin.isValue, Fin.reduceEq, ↓reduceIte]
  exact pgl2_of_ord_neK hL2.2.2.1 hR2.2.2.1 0 1 (by dsimp; omega)

end IntegrableSystems.Simplex.ThreeFold.ClassB1PlaneB4
