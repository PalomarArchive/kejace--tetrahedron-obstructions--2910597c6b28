module

public import IntegrableSystems.Simplex.ThreeFold.ClassB1Staged

@[expose] public section

namespace IntegrableSystems.Simplex.ThreeFold.ClassB1PlaneA4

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
private theorem c2b_mid2_M0_cond {K : Type u} [Field K] [CharZero K]
    (v₁ v₂ v₃ : ℤ) {c₁ c₂ : K}
    (hc1 : c₁ ≠ 0) (hc2 : c₂ ≠ 0)
    (hv1 : 0 ≤ v₁)
    (hv2 : v₂ = v₁)
    (hlo : 2 * v₁ + 2 < v₃)
    (hhi : v₃ < 3 * v₁ + 3)
    (hv_nz1 : ((v₁ : K) + (1 : K)) ≠ 0)
    (hv_nz2 : ((v₁ : K) - ((2 : K) * (v₃ : K)) + (1 : K)) ≠ 0) :
    XTCondQ (.XE (.TE 0)) 0 ((v₁) * 1 + (-v₁)) ⟨4, 0, [1]⟩ ⟨4, 0, [c₂ * ((((1 : K)) / (c₂)))]⟩ ∧
    XTCondQ (.XL) (match (.XE (.TE 0) : XTMode) with | .XL => 0 | .XR => (v₁) * 1 + (-v₁) | .XE _ => 0) ((v₃) * 1 + (-v₁ - 1))
      (xtAddJ (.XE (.TE 0)) ⟨4, 0, [1]⟩ ⟨4, 0, [c₂ * ((((1 : K)) / (c₂)))]⟩) ⟨4, 1, [(1 : K)]⟩ ∧
    JPDivOK ⟨4, 0, [-(c₁ * ((((1 : K)) / (c₂))))]⟩ (xtAddJ (.XL) (xtAddJ (.XE (.TE 0)) ⟨4, 0, [1]⟩ ⟨4, 0, [c₂ * ((((1 : K)) / (c₂)))]⟩) ⟨4, 1, [(1 : K)]⟩) ⟨3, 0, [(((-c₁)) / ((2 : K) * c₂))]⟩ ∧
    JPDivOK (jpMul ⟨4, 1, [(1 : K)]⟩ ⟨3, 0, [(((-c₁)) / ((2 : K) * c₂))]⟩) ⟨4, 0, [(((1 : K)) / (c₂))]⟩ ⟨2, 1, [(((-c₁)) / ((2 : K)))]⟩ := by
  try generalize h__d1 : ((v₁ : K) + (1 : K)) = d__1 at *
  try generalize h__d2 : ((v₁ : K) - ((2 : K) * (v₃ : K)) + (1 : K)) = d__2 at *
  refine ⟨⟨by b1_om, by b1_om, by b1_om, by b1_zto, by b1_nz_goal (by norm_num : (2 : K) ≠ 0)⟩, (by b1_om),
    ⟨by b1_om, by b1_nz_goal (by norm_num : (2 : K) ≠ 0), by b1_om, by b1_om, by b1_eq⟩,
    ⟨by b1_om, by b1_nz_goal (div_ne_zero ((by norm_num : (1 : K) ≠ 0)) (hc2)), by b1_om, by b1_om, by b1_eq⟩⟩

set_option linter.unusedVariables false in
private theorem c2b_mid2_M1_cond {K : Type u} [Field K] [CharZero K]
    (v₁ v₂ v₃ : ℤ) {c₁ c₂ : K}
    (hc1 : c₁ ≠ 0) (hc2 : c₂ ≠ 0)
    (hv1 : 0 ≤ v₁)
    (hv2 : v₂ = v₁)
    (hlo : 2 * v₁ + 2 < v₃)
    (hhi : v₃ < 3 * v₁ + 3)
    (hv_nz1 : ((v₁ : K) + (1 : K)) ≠ 0)
    (hv_nz2 : ((v₁ : K) - ((2 : K) * (v₃ : K)) + (1 : K)) ≠ 0) :
    XTCondQ (.XE (.TE 0)) 0 ((v₁) * 1 + (-v₁)) ⟨4, 0, [1]⟩ ⟨4, 0, [c₂ * ((((2 : K)) / (c₂)))]⟩ ∧
    XTCondQ (.XL) (match (.XE (.TE 0) : XTMode) with | .XL => 0 | .XR => (v₁) * 1 + (-v₁) | .XE _ => 0) ((v₃) * 1 + (-v₁ - 1))
      (xtAddJ (.XE (.TE 0)) ⟨4, 0, [1]⟩ ⟨4, 0, [c₂ * ((((2 : K)) / (c₂)))]⟩) ⟨4, 1, [(1 : K)]⟩ ∧
    JPDivOK ⟨4, 0, [-(c₁ * ((((2 : K)) / (c₂))))]⟩ (xtAddJ (.XL) (xtAddJ (.XE (.TE 0)) ⟨4, 0, [1]⟩ ⟨4, 0, [c₂ * ((((2 : K)) / (c₂)))]⟩) ⟨4, 1, [(1 : K)]⟩) ⟨3, 0, [(((-(2 : K) * c₁)) / ((3 : K) * c₂))]⟩ ∧
    JPDivOK (jpMul ⟨4, 1, [(1 : K)]⟩ ⟨3, 0, [(((-(2 : K) * c₁)) / ((3 : K) * c₂))]⟩) ⟨4, 0, [(((2 : K)) / (c₂))]⟩ ⟨3, 1, [(((-c₁)) / ((3 : K)))]⟩ := by
  try generalize h__d1 : ((v₁ : K) + (1 : K)) = d__1 at *
  try generalize h__d2 : ((v₁ : K) - ((2 : K) * (v₃ : K)) + (1 : K)) = d__2 at *
  refine ⟨⟨by b1_om, by b1_om, by b1_om, by b1_zto, by b1_nz_goal (by norm_num : (3 : K) ≠ 0)⟩, (by b1_om),
    ⟨by b1_om, by b1_nz_goal (by norm_num : (3 : K) ≠ 0), by b1_om, by b1_om, by b1_eq⟩,
    ⟨by b1_om, by b1_nz_goal (div_ne_zero ((by norm_num : (2 : K) ≠ 0)) (hc2)), by b1_om, by b1_om, by b1_eq⟩⟩

set_option linter.unusedVariables false in
private theorem c2b_mid2_M2_cond {K : Type u} [Field K] [CharZero K]
    (v₁ v₂ v₃ : ℤ) {c₁ c₂ : K}
    (hc1 : c₁ ≠ 0) (hc2 : c₂ ≠ 0)
    (hv1 : 0 ≤ v₁)
    (hv2 : v₂ = v₁)
    (hlo : 2 * v₁ + 2 < v₃)
    (hhi : v₃ < 3 * v₁ + 3)
    (hv_nz1 : ((v₁ : K) + (1 : K)) ≠ 0)
    (hv_nz2 : ((v₁ : K) - ((2 : K) * (v₃ : K)) + (1 : K)) ≠ 0) :
    XTCondQ (.XE (.TE 0)) 0 ((v₁) * 1 + (-v₁)) ⟨4, 0, [1]⟩ ⟨4, 0, [c₂ * ((((1 : K)) / (c₂)))]⟩ ∧
    XTCondQ (.XL) (match (.XE (.TE 0) : XTMode) with | .XL => 0 | .XR => (v₁) * 1 + (-v₁) | .XE _ => 0) ((v₃) * 1 + (-v₁ - 1))
      (xtAddJ (.XE (.TE 0)) ⟨4, 0, [1]⟩ ⟨4, 0, [c₂ * ((((1 : K)) / (c₂)))]⟩) ⟨4, 1, [(2 : K)]⟩ ∧
    JPDivOK ⟨4, 0, [-(c₁ * ((((1 : K)) / (c₂))))]⟩ (xtAddJ (.XL) (xtAddJ (.XE (.TE 0)) ⟨4, 0, [1]⟩ ⟨4, 0, [c₂ * ((((1 : K)) / (c₂)))]⟩) ⟨4, 1, [(2 : K)]⟩) ⟨3, 0, [(((-c₁)) / ((2 : K) * c₂))]⟩ ∧
    JPDivOK (jpMul ⟨4, 1, [(2 : K)]⟩ ⟨3, 0, [(((-c₁)) / ((2 : K) * c₂))]⟩) ⟨4, 0, [(((1 : K)) / (c₂))]⟩ ⟨3, 1, [(-c₁)]⟩ := by
  try generalize h__d1 : ((v₁ : K) + (1 : K)) = d__1 at *
  try generalize h__d2 : ((v₁ : K) - ((2 : K) * (v₃ : K)) + (1 : K)) = d__2 at *
  refine ⟨⟨by b1_om, by b1_om, by b1_om, by b1_zto, by b1_nz_goal (by norm_num : (2 : K) ≠ 0)⟩, (by b1_om),
    ⟨by b1_om, by b1_nz_goal (by norm_num : (2 : K) ≠ 0), by b1_om, by b1_om, by b1_eq⟩,
    ⟨by b1_om, by b1_nz_goal (div_ne_zero ((by norm_num : (1 : K) ≠ 0)) (hc2)), by b1_om, by b1_om, by b1_eq⟩⟩

set_option linter.unusedVariables false in
private theorem c2b_mid2_M3_cond {K : Type u} [Field K] [CharZero K]
    (v₁ v₂ v₃ : ℤ) {c₁ c₂ : K}
    (hc1 : c₁ ≠ 0) (hc2 : c₂ ≠ 0)
    (hv1 : 0 ≤ v₁)
    (hv2 : v₂ = v₁)
    (hlo : 2 * v₁ + 2 < v₃)
    (hhi : v₃ < 3 * v₁ + 3)
    (hv_nz1 : ((v₁ : K) + (1 : K)) ≠ 0)
    (hv_nz2 : ((v₁ : K) - ((2 : K) * (v₃ : K)) + (1 : K)) ≠ 0) :
    XTCondQ (.XE (.TE 0)) 0 ((v₁) * 1 + (-v₁)) ⟨4, 0, [1]⟩ ⟨4, 0, [c₂ * ((((3 : K)) / (c₂)))]⟩ ∧
    XTCondQ (.XL) (match (.XE (.TE 0) : XTMode) with | .XL => 0 | .XR => (v₁) * 1 + (-v₁) | .XE _ => 0) ((v₃) * 1 + (-v₁ - 1))
      (xtAddJ (.XE (.TE 0)) ⟨4, 0, [1]⟩ ⟨4, 0, [c₂ * ((((3 : K)) / (c₂)))]⟩) ⟨4, 1, [(1 : K)]⟩ ∧
    JPDivOK ⟨4, 0, [-(c₁ * ((((3 : K)) / (c₂))))]⟩ (xtAddJ (.XL) (xtAddJ (.XE (.TE 0)) ⟨4, 0, [1]⟩ ⟨4, 0, [c₂ * ((((3 : K)) / (c₂)))]⟩) ⟨4, 1, [(1 : K)]⟩) ⟨2, 0, [(((-(3 : K) * c₁)) / ((4 : K) * c₂))]⟩ ∧
    JPDivOK (jpMul ⟨4, 1, [(1 : K)]⟩ ⟨2, 0, [(((-(3 : K) * c₁)) / ((4 : K) * c₂))]⟩) ⟨4, 0, [(((3 : K)) / (c₂))]⟩ ⟨2, 1, [(((-c₁)) / ((4 : K)))]⟩ := by
  try generalize h__d1 : ((v₁ : K) + (1 : K)) = d__1 at *
  try generalize h__d2 : ((v₁ : K) - ((2 : K) * (v₃ : K)) + (1 : K)) = d__2 at *
  refine ⟨⟨by b1_om, by b1_om, by b1_om, by b1_zto, by b1_nz_goal (by norm_num : (4 : K) ≠ 0)⟩, (by b1_om),
    ⟨by b1_om, by b1_nz_goal (by norm_num : (4 : K) ≠ 0), by b1_om, by b1_om, by b1_eq⟩,
    ⟨by b1_om, by b1_nz_goal (div_ne_zero ((by norm_num : (3 : K) ≠ 0)) (hc2)), by b1_om, by b1_om, by b1_eq⟩⟩

set_option linter.unusedVariables false in
private theorem c2b_mid2_M4_cond {K : Type u} [Field K] [CharZero K]
    (v₁ v₂ v₃ : ℤ) {c₁ c₂ : K}
    (hc1 : c₁ ≠ 0) (hc2 : c₂ ≠ 0)
    (hv1 : 0 ≤ v₁)
    (hv2 : v₂ = v₁)
    (hlo : 2 * v₁ + 2 < v₃)
    (hhi : v₃ < 3 * v₁ + 3)
    (hv_nz1 : ((v₁ : K) + (1 : K)) ≠ 0)
    (hv_nz2 : ((v₁ : K) - ((2 : K) * (v₃ : K)) + (1 : K)) ≠ 0) :
    XTCondQ (.XE (.TE 0)) 0 ((v₁) * 1 + (-v₁)) ⟨4, 0, [1]⟩ ⟨4, 0, [c₂ * ((((1 : K)) / (c₂)))]⟩ ∧
    XTCondQ (.XL) (match (.XE (.TE 0) : XTMode) with | .XL => 0 | .XR => (v₁) * 1 + (-v₁) | .XE _ => 0) ((v₃) * 1 + (-v₁ - 1))
      (xtAddJ (.XE (.TE 0)) ⟨4, 0, [1]⟩ ⟨4, 0, [c₂ * ((((1 : K)) / (c₂)))]⟩) ⟨4, 1, [(3 : K)]⟩ ∧
    JPDivOK ⟨4, 0, [-(c₁ * ((((1 : K)) / (c₂))))]⟩ (xtAddJ (.XL) (xtAddJ (.XE (.TE 0)) ⟨4, 0, [1]⟩ ⟨4, 0, [c₂ * ((((1 : K)) / (c₂)))]⟩) ⟨4, 1, [(3 : K)]⟩) ⟨2, 0, [(((-c₁)) / ((2 : K) * c₂))]⟩ ∧
    JPDivOK (jpMul ⟨4, 1, [(3 : K)]⟩ ⟨2, 0, [(((-c₁)) / ((2 : K) * c₂))]⟩) ⟨4, 0, [(((1 : K)) / (c₂))]⟩ ⟨2, 1, [(((-(3 : K) * c₁)) / ((2 : K)))]⟩ := by
  try generalize h__d1 : ((v₁ : K) + (1 : K)) = d__1 at *
  try generalize h__d2 : ((v₁ : K) - ((2 : K) * (v₃ : K)) + (1 : K)) = d__2 at *
  refine ⟨⟨by b1_om, by b1_om, by b1_om, by b1_zto, by b1_nz_goal (by norm_num : (2 : K) ≠ 0)⟩, (by b1_om),
    ⟨by b1_om, by b1_nz_goal (by norm_num : (2 : K) ≠ 0), by b1_om, by b1_om, by b1_eq⟩,
    ⟨by b1_om, by b1_nz_goal (div_ne_zero ((by norm_num : (1 : K) ≠ 0)) (hc2)), by b1_om, by b1_om, by b1_eq⟩⟩

set_option linter.unusedVariables false in
private theorem c2b_mid2_M5_cond {K : Type u} [Field K] [CharZero K]
    (v₁ v₂ v₃ : ℤ) {c₁ c₂ : K}
    (hc1 : c₁ ≠ 0) (hc2 : c₂ ≠ 0)
    (hv1 : 0 ≤ v₁)
    (hv2 : v₂ = v₁)
    (hlo : 2 * v₁ + 2 < v₃)
    (hhi : v₃ < 3 * v₁ + 3)
    (hv_nz1 : ((v₁ : K) + (1 : K)) ≠ 0)
    (hv_nz2 : ((v₁ : K) - ((2 : K) * (v₃ : K)) + (1 : K)) ≠ 0) :
    XTCondQ (.XL) 0 ((v₁) * 1 + 1) ⟨4, 0, [1]⟩ ⟨4, 0, [c₂ * ((((2 : K)) / (c₂)))]⟩ ∧
    XTCondQ (.XL) (match (.XL : XTMode) with | .XL => 0 | .XR => (v₁) * 1 + 1 | .XE _ => 0) ((v₃) * 1 + 0)
      (xtAddJ (.XL) ⟨4, 0, [1]⟩ ⟨4, 0, [c₂ * ((((2 : K)) / (c₂)))]⟩) ⟨4, 1, [(3 : K)]⟩ ∧
    JPDivOK ⟨4, 0, [-(c₁ * ((((2 : K)) / (c₂))))]⟩ (xtAddJ (.XL) (xtAddJ (.XL) ⟨4, 0, [1]⟩ ⟨4, 0, [c₂ * ((((2 : K)) / (c₂)))]⟩) ⟨4, 1, [(3 : K)]⟩) ⟨2, 0, [(((-(2 : K) * c₁)) / (c₂))]⟩ ∧
    JPDivOK (jpMul ⟨4, 1, [(3 : K)]⟩ ⟨2, 0, [(((-(2 : K) * c₁)) / (c₂))]⟩) ⟨4, 0, [(((2 : K)) / (c₂))]⟩ ⟨2, 1, [(-(3 : K) * c₁)]⟩ := by
  try generalize h__d1 : ((v₁ : K) + (1 : K)) = d__1 at *
  try generalize h__d2 : ((v₁ : K) - ((2 : K) * (v₃ : K)) + (1 : K)) = d__2 at *
  refine ⟨(by b1_om), (by b1_om),
    ⟨by b1_om, by b1_nz_goal (by norm_num : (1 : K) ≠ 0), by b1_om, by b1_om, by b1_eq⟩,
    ⟨by b1_om, by b1_nz_goal (div_ne_zero ((by norm_num : (2 : K) ≠ 0)) (hc2)), by b1_om, by b1_om, by b1_eq⟩⟩

set_option linter.unusedVariables false in
set_option maxHeartbeats 1200000 in
private theorem c2b_mid2_L0_cond {K : Type u} [Field K] [CharZero K]
    (v₁ v₂ v₃ : ℤ) {c₁ c₂ : K}
    (hc1 : c₁ ≠ 0) (hc2 : c₂ ≠ 0)
    (hv1 : 0 ≤ v₁)
    (hv2 : v₂ = v₁)
    (hlo : 2 * v₁ + 2 < v₃)
    (hhi : v₃ < 3 * v₁ + 3)
    (hv_nz1 : ((v₁ : K) + (1 : K)) ≠ 0)
    (hv_nz2 : ((v₁ : K) - ((2 : K) * (v₃ : K)) + (1 : K)) ≠ 0) :
    B1StepStgCond ⟨.XE (.TL), .XR, .XE (.TL), .XL, .XL, .XE (.TR), .XL, .XL, .XR, .XE (.TE 0), .XE (.TE 1), .XL, .XR, .XL, .XL, .XL⟩ (v₁) (v₁) (v₃) c₁ c₂
      ⟨(-v₁ - 1), 0, (-v₁), 0⟩ ⟨(-v₁ - 1), 0, (-v₁), 0⟩ ⟨(-v₁ - 1), 0, (-v₁), 0⟩
      ⟨⟨4, 1, [(1 : K)]⟩, ⟨2, 1, [(((-c₁)) / ((2 : K)))]⟩, ⟨4, 0, [(((1 : K)) / (c₂))]⟩, ⟨3, 0, [(((-c₁)) / ((2 : K) * c₂))]⟩⟩
      ⟨⟨4, 1, [(1 : K)]⟩, ⟨3, 1, [(((-c₁)) / ((3 : K)))]⟩, ⟨4, 0, [(((2 : K)) / (c₂))]⟩, ⟨3, 0, [(((-(2 : K) * c₁)) / ((3 : K) * c₂))]⟩⟩
      ⟨⟨4, 1, [(2 : K)]⟩, ⟨3, 1, [(-c₁)]⟩, ⟨4, 0, [(((1 : K)) / (c₂))]⟩, ⟨3, 0, [(((-c₁)) / ((2 : K) * c₂))]⟩⟩
      ⟨(-2 * v₂ + v₃ - 2), (v₁ - 2 * v₂ + v₃ - 1), (-2 * v₂ + v₃ - 1), (v₁ - 2 * v₂ + v₃ - 1)⟩ ⟨(-2 * v₁ + 2 * v₂ - v₃), (v₁ + v₂ - v₃ + 2), (-2 * v₁ - 1), (v₁ - v₂)⟩ ⟨(-2 * v₁ + 2 * v₂ - v₃), (-v₁ + 2 * v₂ - v₃ + 1), (-2 * v₁ + v₂), (-v₁ + v₂)⟩
      ⟨⟨3, 1, [(((-c₁)) / ((2 : K) * c₂))]⟩,
       ⟨3, 1, [(((-(2 : K) * c₁)) / ((3 : K) * c₂))]⟩,
       ⟨3, 1, [(((-c₁)) / (c₂))]⟩,
       ⟨2, 2, [(1 : K)]⟩,
       ⟨2, 1, [(((2 : K)) / (c₂)), (((-(2 : K) * c₁)) / (c₂))]⟩,
       ⟨3, 1, [(((-c₁)) / (c₂ * c₂))]⟩,
       ⟨3, 0, [(((-c₁)) / ((2 : K) * c₂ * c₂)), (((c₁ * c₁)) / ((2 : K) * c₂ * c₂))]⟩,
       ⟨3, 0, [(((c₁ * c₁)) / ((3 : K) * c₂ * c₂))]⟩,
       ⟨3, 3, [(((-c₁)) / (c₂))]⟩,
       ⟨2, 1, [(((-c₁ * c₁ * c₁)) / ((3 : K) * c₂ * c₂ * c₂))]⟩,
       ⟨2, 2, [(((-c₁ * c₁ * c₁)) / ((6 : K) * c₂ * c₂))]⟩,
       ⟨3, 3, [((((2 : K) * c₁ * c₁)) / ((3 : K) * c₂))]⟩,
       ⟨3, 2, [(((-c₁ * c₁)) / ((3 : K) * c₂)), (((-c₁ * c₁ * c₁)) / ((3 : K) * c₂))]⟩,
       ⟨3, 3, [(((-c₁ * c₁ * c₁)) / ((3 : K) * c₂ * c₂ * c₂))]⟩,
       ⟨2, 2, [(((-c₁)) / ((2 : K)))]⟩,
       ⟨2, 1, [(((-c₁)) / (c₂))]⟩,
       ⟨3, -1, [(((-c₂ * c₂)) / (c₁)), (-c₂ * c₂)]⟩,
       ⟨3, 0, [(((-(2 : K) * c₁)) / ((3 : K)))]⟩,
       ⟨2, 0, [(1 : K), (-c₁)]⟩,
       ⟨3, 0, [(1 : K), c₁]⟩,
       ⟨3, 0, [(1 : K), (-c₁)]⟩,
       ⟨2, 0, [c₁, (-(v₁ : K) * c₁ * c₁)]⟩,
       ⟨1, 0, [c₂]⟩,
       ⟨1, 0, [(1 : K)]⟩,
       ⟨3, 0, [c₁, ((v₁ : K) * c₁ * c₁), ((((v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ - (v₁ : K) * c₁ * c₁ * c₁)) / ((2 : K)))]⟩,
       ⟨3, 0, [c₂, ((v₁ : K) * c₁ * c₂), ((((v₁ : K) * (v₁ : K) * c₁ * c₁ * c₂ - (v₁ : K) * c₁ * c₁ * c₂)) / ((2 : K)))]⟩,
       ⟨1, 0, [(1 : K)]⟩,
       ⟨3, 0, [c₁, (-(v₁ : K) * c₁ * c₁), ((((v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ - (v₁ : K) * c₁ * c₁ * c₁)) / ((2 : K)))]⟩,
       ⟨3, 0, [c₂, (-(v₁ : K) * c₁ * c₂), ((((v₁ : K) * (v₁ : K) * c₁ * c₁ * c₂ - (v₁ : K) * c₁ * c₁ * c₂)) / ((2 : K)))]⟩,
       ⟨2, 0, [(1 : K), (-(v₃ : K) * c₁)]⟩,
       ⟨2, 1, [((((2 : K) * c₁)) / (c₂)), (((-(2 : K) * (v₁ : K) * c₁ * c₁ - (2 : K) * c₁ * c₁)) / (c₂))]⟩,
       ⟨1, 1, [(2 : K)]⟩,
       ⟨1, 2, [((((2 : K) * c₁)) / (c₂))]⟩,
       ⟨3, 1, [(((-c₁ * c₁)) / (c₂ * c₂)), (((-(v₁ : K) * c₁ * c₁ * c₁)) / (c₂ * c₂)), (((-(v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ + (v₁ : K) * c₁ * c₁ * c₁ * c₁)) / ((2 : K) * c₂ * c₂))]⟩,
       ⟨3, 1, [(((-c₁)) / (c₂)), (((-(v₁ : K) * c₁ * c₁)) / (c₂)), (((-(v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ + (v₁ : K) * c₁ * c₁ * c₁)) / ((2 : K) * c₂))]⟩,
       ⟨2, 0, [(((c₁ * c₁)) / ((3 : K) * c₂ * c₂)), (((-(v₃ : K) * c₁ * c₁ * c₁)) / ((3 : K) * c₂ * c₂))]⟩,
       ⟨3, 0, [(((-c₁ * c₁ * c₁)) / ((6 : K) * c₂ * c₂ * c₂)), ((((v₁ : K) * c₁ * c₁ * c₁ * c₁ + c₁ * c₁ * c₁ * c₁)) / ((6 : K) * c₂ * c₂ * c₂)), (((-(v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / ((12 : K) * c₂ * c₂ * c₂))]⟩,
       ⟨3, 0, [(((-c₁ * c₁)) / ((6 : K) * c₂ * c₂)), ((((v₁ : K) * c₁ * c₁ * c₁ + c₁ * c₁ * c₁)) / ((2 : K) * c₂ * c₂)), (((-(v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ - (v₁ : K) * c₁ * c₁ * c₁ * c₁)) / ((4 : K) * c₂ * c₂))]⟩,
       ⟨2, 2, [(((-(v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - c₁ * c₁ * c₁ * c₁ * c₁)) / ((3 : K) * c₂ * c₂ * c₂ * c₂)), (((-(v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / ((6 : K) * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨2, 2, [(((c₁ * c₁ * c₁ * c₁ * c₁)) / ((3 : K) * c₂ * c₂ * c₂ * c₂ * c₂)), ((((v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / ((3 : K) * c₂ * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨2, 3, [((((2 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (2 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / ((3 : K) * c₂ * c₂ * c₂ * c₂ * c₂)), (((-(v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (3 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (2 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / ((3 : K) * c₂ * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨2, 3, [((((v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / ((3 : K) * c₂ * c₂ * c₂ * c₂ * c₂)), ((((v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / ((6 : K) * c₂ * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 2, [(((c₁ * c₁ * c₁ * c₁)) / ((3 : K) * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 2, [(((c₁ * c₁ * c₁ * c₁)) / ((3 : K) * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨2, 1, [(-(2 : K) * (v₁ : K) * c₁ - (2 : K) * c₁), ((3 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ - (2 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ + (5 : K) * (v₁ : K) * c₁ * c₁ - (2 : K) * (v₃ : K) * c₁ * c₁ + (2 : K) * c₁ * c₁)]⟩,
       ⟨2, 1, [(-(v₁ : K) * c₁ - c₁), ((((v₁ : K) * (v₁ : K) * c₁ * c₁ - (2 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ + (v₁ : K) * c₁ * c₁ - (2 : K) * (v₃ : K) * c₁ * c₁)) / ((2 : K)))]⟩,
       ⟨1, 0, [(((-c₂)) / (c₁))]⟩,
       ⟨2, -1, [(((-(1 : K))) / ((2 : K) * c₁ * ((v₁ : K) + (1 : K)))), (((-(3 : K) * (v₁ : K) + (2 : K) * (v₃ : K) - (2 : K))) / ((4 : K) * ((v₁ : K) + (1 : K))))]⟩,
       ⟨2, -1, [(((-(1 : K))) / (c₁ * ((v₁ : K) + (1 : K)))), (((-(v₁ : K) + (2 : K) * (v₃ : K))) / ((2 : K) * ((v₁ : K) + (1 : K))))]⟩,
       ⟨1, 0, [(((-c₁)) / (c₂))]⟩,
       ⟨⟨2, 1, [(((-(1 : K))) / ((2 : K) * c₁ * ((v₁ : K) + (1 : K)))), (((-(3 : K) * (v₁ : K) + (2 : K) * (v₃ : K) - (2 : K))) / ((4 : K) * ((v₁ : K) + (1 : K))))]⟩, ⟨2, 1, [(((1 : K)) / ((2 : K) * ((v₁ : K) + (1 : K)))), ((((v₁ : K) * c₁ - (2 : K) * (v₃ : K) * c₁)) / ((4 : K) * ((v₁ : K) + (1 : K))))]⟩, ⟨2, 0, [(((-(1 : K))) / (c₁ * c₂ * ((v₁ : K) + (1 : K)))), (((-(3 : K) * (v₁ : K) + (2 : K) * (v₃ : K))) / ((2 : K) * c₂ * ((v₁ : K) + (1 : K))))]⟩, ⟨2, 0, [(((1 : K)) / (c₂ * ((v₁ : K) + (1 : K)))), ((((v₁ : K) * c₁ - (2 : K) * (v₃ : K) * c₁)) / ((2 : K) * c₂ * ((v₁ : K) + (1 : K))))]⟩⟩,
       ⟨⟨1, 1, [(-(2 : K) * (v₁ : K) * c₁ - (2 : K) * c₁)]⟩, ⟨1, 0, [(-(2 : K) * (v₁ : K) * c₁ * c₂ - (2 : K) * c₁ * c₂)]⟩, ⟨1, 1, [(((-c₁)) / (c₂ * c₂))]⟩, ⟨1, 0, [(((-c₁)) / (c₂))]⟩⟩,
       ⟨⟨1, 1, [(-(v₁ : K) * c₁ - c₁)]⟩, ⟨1, 1, [((((2 : K) * (v₁ : K) * c₁ * c₁ + (2 : K) * c₁ * c₁)) / ((3 : K)))]⟩, ⟨1, 0, [(((1 : K)) / ((2 : K) * c₂))]⟩, ⟨1, 0, [(((-c₁)) / ((3 : K) * c₂))]⟩⟩⟩ := by
  dsimp (config := { zeta := true, beta := true, iota := true, proj := true }) only [B1StepStgCond]
  try generalize h__d1 : ((v₁ : K) + (1 : K)) = d__1 at *
  try generalize h__d2 : ((v₁ : K) - ((2 : K) * (v₃ : K)) + (1 : K)) = d__2 at *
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
     ⟨⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-1 : K) ≠ 0)) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (3 : K) ≠ 0)) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-1 : K) ≠ 0)) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (3 : K) ≠ 0)) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-1 : K) ≠ 0)) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (3 : K) ≠ 0)) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero ((by norm_num : (-1 : K) ≠ 0)) hc1) (hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero ((by norm_num : (-1 : K) ≠ 0)) hc1) (hc2)), by b1_om, by b1_om, by b1_eq⟩,
      by b1_jp,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (hc1) hc1) (mul_ne_zero (mul_ne_zero ((by norm_num : (3 : K) ≠ 0)) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩⟩,
     ⟨by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev⟩,
     ⟨by b1_jp, (by b1_om), by b1_jp, by b1_jp,
      by b1_jp, (by b1_om), by b1_jp,
      by b1_jp, by b1_jp, ⟨by b1_om, by b1_om, by b1_om, by b1_zto, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-1 : K) ≠ 0)) hc1) hc1) (mul_ne_zero (mul_ne_zero ((by norm_num : (6 : K) ≠ 0)) hc2) hc2))⟩, by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_zto, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-1 : K) ≠ 0)) hv_nz1) hc1) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (3 : K) ≠ 0)) hc2) hc2) hc2) hc2))⟩, by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp⟩,
     ⟨⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-1 : K) ≠ 0)) hc1) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (3 : K) ≠ 0)) hc2) hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-1 : K) ≠ 0)) hc1) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (3 : K) ≠ 0)) hc2) hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-1 : K) ≠ 0)) hc1) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (3 : K) ≠ 0)) hc2) hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal mul_ne_zero (mul_ne_zero ((by norm_num : (-2 : K) ≠ 0)) hc1) hv_nz1, by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal mul_ne_zero (mul_ne_zero ((by norm_num : (-1 : K) ≠ 0)) hc1) hv_nz1, by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero ((by norm_num : (-1 : K) ≠ 0)) hc2) (hc1)), by b1_om, by b1_om, by b1_eq⟩,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp⟩⟩

set_option linter.unusedVariables false in
set_option maxHeartbeats 1200000 in
private theorem c2b_mid2_L1_cond {K : Type u} [Field K] [CharZero K]
    (v₁ v₂ v₃ : ℤ) {c₁ c₂ : K}
    (hc1 : c₁ ≠ 0) (hc2 : c₂ ≠ 0)
    (hv1 : 0 ≤ v₁)
    (hv2 : v₂ = v₁)
    (hlo : 2 * v₁ + 2 < v₃)
    (hhi : v₃ < 3 * v₁ + 3)
    (hv_nz1 : ((v₁ : K) + (1 : K)) ≠ 0)
    (hv_nz2 : ((v₁ : K) - ((2 : K) * (v₃ : K)) + (1 : K)) ≠ 0) :
    B1StepStgCond ⟨.XE (.TL), .XR, .XE (.TL), .XL, .XL, .XE (.TR), .XL, .XL, .XL, .XL, .XR, .XL, .XR, .XL, .XE (.TE 1), .XL⟩ (v₁) (v₁) (v₃) c₁ c₂
      ⟨(-2 * v₂ + v₃ - 2), (v₁ - 2 * v₂ + v₃ - 1), (-2 * v₂ + v₃ - 1), (v₁ - 2 * v₂ + v₃ - 1)⟩ ⟨(-v₁ - 1), 0, (-v₁), 0⟩ ⟨(-v₁ - 1), 0, (-v₁), 0⟩
      ⟨⟨2, 1, [(((-(1 : K))) / ((2 : K) * c₁ * ((v₁ : K) + (1 : K)))), (((-(3 : K) * (v₁ : K) + (2 : K) * (v₃ : K) - (2 : K))) / ((4 : K) * ((v₁ : K) + (1 : K))))]⟩, ⟨2, 1, [(((1 : K)) / ((2 : K) * ((v₁ : K) + (1 : K)))), ((((v₁ : K) * c₁ - (2 : K) * (v₃ : K) * c₁)) / ((4 : K) * ((v₁ : K) + (1 : K))))]⟩, ⟨2, 0, [(((-(1 : K))) / (c₁ * c₂ * ((v₁ : K) + (1 : K)))), (((-(3 : K) * (v₁ : K) + (2 : K) * (v₃ : K))) / ((2 : K) * c₂ * ((v₁ : K) + (1 : K))))]⟩, ⟨2, 0, [(((1 : K)) / (c₂ * ((v₁ : K) + (1 : K)))), ((((v₁ : K) * c₁ - (2 : K) * (v₃ : K) * c₁)) / ((2 : K) * c₂ * ((v₁ : K) + (1 : K))))]⟩⟩
      ⟨⟨4, 1, [(1 : K)]⟩, ⟨2, 1, [(((-c₁)) / ((4 : K)))]⟩, ⟨4, 0, [(((3 : K)) / (c₂))]⟩, ⟨2, 0, [(((-(3 : K) * c₁)) / ((4 : K) * c₂))]⟩⟩
      ⟨⟨4, 1, [(3 : K)]⟩, ⟨2, 1, [(((-(3 : K) * c₁)) / ((2 : K)))]⟩, ⟨4, 0, [(((1 : K)) / (c₂))]⟩, ⟨2, 0, [(((-c₁)) / ((2 : K) * c₂))]⟩⟩
      ⟨(-v₁ - 2 * v₂ + 2 * v₃ - 3), (-2 * v₂ + 2 * v₃ - 2), (-v₁ - 2 * v₂ + 2 * v₃ - 2), (-2 * v₂ + 2 * v₃ - 2)⟩ ⟨(-v₃), (v₁ - v₃ + 1), (-v₁ - 2 * v₂ + v₃ - 2), (-2 * v₂ + v₃ - 2)⟩ ⟨(-v₃), (2 * v₂ - 2 * v₃ + 2), 1, (2 * v₂ - v₃ + 2)⟩
      ⟨⟨2, 1, [(((-(1 : K))) / ((2 : K) * c₁ * c₂ * ((v₁ : K) + (1 : K)) * ((v₁ : K) + (1 : K)))), (((-(2 : K) * (v₁ : K) + (2 : K) * (v₃ : K) - (1 : K))) / ((2 : K) * c₂ * ((v₁ : K) + (1 : K)) * ((v₁ : K) + (1 : K))))]⟩,
       ⟨2, 1, [(((-(3 : K) * c₁)) / ((4 : K) * c₂))]⟩,
       ⟨2, 1, [(((-(3 : K) * c₁)) / ((2 : K) * c₂))]⟩,
       ⟨2, 2, [(((-(1 : K))) / ((2 : K) * c₁ * ((v₁ : K) + (1 : K)))), (((-(3 : K) * (v₁ : K) + (2 : K) * (v₃ : K) - (2 : K))) / ((4 : K) * ((v₁ : K) + (1 : K))))]⟩,
       ⟨2, 1, [(((-(3 : K))) / (c₁ * c₂ * ((v₁ : K) + (1 : K)))), (((-(18 : K) * (v₁ : K) + (12 : K) * (v₃ : K) + (9 : K))) / ((4 : K) * c₂ * ((v₁ : K) + (1 : K))))]⟩,
       ⟨2, 1, [(((3 : K)) / ((4 : K) * ((v₁ : K) + (1 : K)) * c₂ * c₂)), ((((9 : K) * (v₁ : K) * c₁ - (6 : K) * (v₃ : K) * c₁ + (6 : K) * c₁)) / ((8 : K) * ((v₁ : K) + (1 : K)) * c₂ * c₂))]⟩,
       ⟨2, 0, [(((1 : K)) / (((v₁ : K) + (1 : K)) * c₂ * c₂)), ((((2 : K) * (v₁ : K) * c₁ - (4 : K) * (v₃ : K) * c₁ - (3 : K) * c₁)) / ((4 : K) * ((v₁ : K) + (1 : K)) * c₂ * c₂))]⟩,
       ⟨2, 0, [((((3 : K) * c₁ * c₁)) / ((8 : K) * c₂ * c₂))]⟩,
       ⟨2, 3, [(((-(3 : K))) / ((2 : K) * c₁ * c₂ * ((v₁ : K) + (1 : K)) * ((v₁ : K) + (1 : K)))), (((-(6 : K) * (v₁ : K) + (6 : K) * (v₃ : K) - (3 : K))) / ((2 : K) * c₂ * ((v₁ : K) + (1 : K)) * ((v₁ : K) + (1 : K))))]⟩,
       ⟨2, 1, [((((9 : K) * c₁ * c₁)) / ((8 : K) * ((v₁ : K) + (1 : K)) * c₂ * c₂ * c₂)), ((((9 : K) * (v₁ : K) * c₁ * c₁ * c₁ - (18 : K) * (v₃ : K) * c₁ * c₁ * c₁)) / ((16 : K) * ((v₁ : K) + (1 : K)) * c₂ * c₂ * c₂))]⟩,
       ⟨2, 2, [((((3 : K) * c₁ * c₁)) / ((16 : K) * ((v₁ : K) + (1 : K)) * c₂ * c₂)), ((((3 : K) * (v₁ : K) * c₁ * c₁ * c₁ - (6 : K) * (v₃ : K) * c₁ * c₁ * c₁)) / ((32 : K) * ((v₁ : K) + (1 : K)) * c₂ * c₂))]⟩,
       ⟨2, 3, [(((-(9 : K) * c₁)) / ((16 : K) * c₂ * ((v₁ : K) + (1 : K)))), (((-(27 : K) * (v₁ : K) * c₁ * c₁ + (18 : K) * (v₃ : K) * c₁ * c₁ - (18 : K) * c₁ * c₁)) / ((32 : K) * c₂ * ((v₁ : K) + (1 : K))))]⟩,
       ⟨2, 2, [((((3 : K) * c₁)) / ((4 : K) * c₂ * ((v₁ : K) + (1 : K)))), ((((6 : K) * (v₁ : K) * c₁ * c₁ - (12 : K) * (v₃ : K) * c₁ * c₁ + (9 : K) * c₁ * c₁)) / ((16 : K) * c₂ * ((v₁ : K) + (1 : K))))]⟩,
       ⟨2, 3, [(((-(9 : K) * c₁)) / ((16 : K) * ((v₁ : K) + (1 : K)) * ((v₁ : K) + (1 : K)) * c₂ * c₂ * c₂)), (((-(18 : K) * (v₁ : K) * c₁ * c₁ + (18 : K) * (v₃ : K) * c₁ * c₁ - (9 : K) * c₁ * c₁)) / ((16 : K) * ((v₁ : K) + (1 : K)) * ((v₁ : K) + (1 : K)) * c₂ * c₂ * c₂))]⟩,
       ⟨2, 2, [(((1 : K)) / ((2 : K) * ((v₁ : K) + (1 : K)))), ((((v₁ : K) * c₁ - (2 : K) * (v₃ : K) * c₁)) / ((4 : K) * ((v₁ : K) + (1 : K))))]⟩,
       ⟨2, 1, [(((3 : K)) / (c₂ * ((v₁ : K) + (1 : K)))), ((((3 : K) * (v₁ : K) * c₁ - (6 : K) * (v₃ : K) * c₁)) / ((2 : K) * c₂ * ((v₁ : K) + (1 : K))))]⟩,
       ⟨2, -1, [((((4 : K) * (v₁ : K) * c₂ * c₂ + (4 : K) * c₂ * c₂)) / ((3 : K))), (((-(6 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₂ * c₂ + (4 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₂ * c₂ - (7 : K) * (v₁ : K) * c₁ * c₂ * c₂ + (4 : K) * (v₃ : K) * c₁ * c₂ * c₂ - c₁ * c₂ * c₂)) / ((3 : K)))]⟩,
       ⟨2, 0, [((((3 : K) * (v₁ : K) * c₁ * c₁ + (3 : K) * c₁ * c₁)) / ((8 : K))), (((-(3 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ + (6 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ - (3 : K) * (v₁ : K) * c₁ * c₁ * c₁ + (6 : K) * (v₃ : K) * c₁ * c₁ * c₁)) / ((16 : K)))]⟩,
       ⟨2, 0, [(1 : K), (((-(7 : K) * c₁)) / ((4 : K)))]⟩,
       ⟨2, 0, [(1 : K), ((((3 : K) * c₁)) / ((4 : K)))]⟩,
       ⟨2, 0, [(1 : K), (((-(3 : K) * c₁)) / ((4 : K)))]⟩,
       ⟨2, 0, [c₁, (((-(7 : K) * (v₁ : K) * c₁ * c₁)) / ((4 : K)))]⟩,
       ⟨1, 0, [c₂]⟩,
       ⟨1, 0, [(1 : K)]⟩,
       ⟨1, 0, [c₁]⟩,
       ⟨1, 0, [c₂]⟩,
       ⟨2, 0, [(1 : K), ((((3 : K) * (v₃ : K) * c₁)) / ((4 : K)))]⟩,
       ⟨1, 0, [c₁]⟩,
       ⟨1, 0, [c₂]⟩,
       ⟨2, 0, [(1 : K), (((-(3 : K) * (v₃ : K) * c₁)) / ((4 : K)))]⟩,
       ⟨2, 1, [(((-(3 : K))) / (c₂ * ((v₁ : K) + (1 : K)))), ((((3 : K) * (v₁ : K) * c₁ + (12 : K) * (v₃ : K) * c₁ + (9 : K) * c₁)) / ((4 : K) * c₂ * ((v₁ : K) + (1 : K))))]⟩,
       ⟨1, 1, [(((-(3 : K))) / (c₁ * ((v₁ : K) + (1 : K))))]⟩,
       ⟨1, 2, [(((9 : K)) / (c₁ * c₂ * ((v₁ : K) + (1 : K)) * ((v₁ : K) + (1 : K))))]⟩,
       ⟨1, 1, [((((3 : K) * c₁)) / ((4 : K) * ((v₁ : K) + (1 : K)) * c₂ * c₂))]⟩,
       ⟨2, 0, [(1 : K)]⟩,
       ⟨2, 0, [((((3 : K) * c₁ * c₁)) / ((8 : K) * c₂ * c₂)), (((-(9 : K) * (v₃ : K) * c₁ * c₁ * c₁)) / ((32 : K) * c₂ * c₂))]⟩,
       ⟨1, 0, [((((3 : K) * c₁ * c₁)) / ((8 : K) * ((v₁ : K) + (1 : K)) * c₂ * c₂ * c₂))]⟩,
       ⟨2, 0, [((((3 : K) * c₁ * c₁)) / ((8 : K) * c₂ * c₂))]⟩,
       ⟨1, 1, [((((9 : K) * c₁ * c₁ * c₁)) / ((32 : K) * ((v₁ : K) + (1 : K)) * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 2, [((((27 : K) * c₁ * c₁ * c₁)) / ((32 : K) * ((v₁ : K) + (1 : K)) * ((v₁ : K) + (1 : K)) * c₂ * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 2, [((((27 : K) * c₁ * c₁ * c₁)) / ((32 : K) * ((v₁ : K) + (1 : K)) * ((v₁ : K) + (1 : K)) * c₂ * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 2, [((((27 : K) * c₁ * c₁ * c₁)) / ((32 : K) * ((v₁ : K) + (1 : K)) * ((v₁ : K) + (1 : K)) * c₂ * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 2, [((((27 : K) * (v₁ : K) * c₁ * c₁ * c₁ - (54 : K) * (v₃ : K) * c₁ * c₁ * c₁ + (27 : K) * c₁ * c₁ * c₁)) / ((32 : K) * ((v₁ : K) + (1 : K)) * c₂ * c₂ * c₂))]⟩,
       ⟨1, 2, [((((27 : K) * (v₁ : K) * c₁ * c₁ * c₁ - (54 : K) * (v₃ : K) * c₁ * c₁ * c₁ + (27 : K) * c₁ * c₁ * c₁)) / ((32 : K) * ((v₁ : K) + (1 : K)) * c₂ * c₂ * c₂))]⟩,
       ⟨1, 0, [(-(1 : K))]⟩,
       ⟨1, 0, [(-(1 : K))]⟩,
       ⟨1, 0, [(-(v₁ : K) * (v₁ : K) * c₂ * c₂ + (2 : K) * (v₁ : K) * (v₃ : K) * c₂ * c₂ - (2 : K) * (v₁ : K) * c₂ * c₂ + (2 : K) * (v₃ : K) * c₂ * c₂ - c₂ * c₂)]⟩,
       ⟨1, 0, [(-(1 : K))]⟩,
       ⟨1, 0, [(-(1 : K))]⟩,
       ⟨1, 0, [(((-(1 : K))) / (c₂ * c₂ * ((v₁ : K) - ((2 : K) * (v₃ : K)) + (1 : K)) * ((v₁ : K) + (1 : K))))]⟩,
       ⟨⟨1, 2, [(((1 : K)) / ((2 : K) * c₁ * ((v₁ : K) + (1 : K))))]⟩, ⟨1, 2, [(((-(1 : K))) / ((2 : K) * ((v₁ : K) + (1 : K))))]⟩, ⟨1, 1, [(((3 : K)) / (c₁ * c₂ * ((v₁ : K) + (1 : K))))]⟩, ⟨1, 1, [(((-(3 : K))) / (c₂ * ((v₁ : K) + (1 : K))))]⟩⟩,
       ⟨⟨1, 0, [(-(1 : K))]⟩, ⟨1, -1, [(((4 : K)) / ((3 : K) * ((v₁ : K) - ((2 : K) * (v₃ : K)) + (1 : K))))]⟩, ⟨1, 1, [(((3 : K)) / ((4 : K) * ((v₁ : K) + (1 : K)) * c₂ * c₂))]⟩, ⟨1, 0, [(((-(1 : K))) / (c₂ * c₂ * ((v₁ : K) - ((2 : K) * (v₃ : K)) + (1 : K)) * ((v₁ : K) + (1 : K))))]⟩⟩,
       ⟨⟨1, 0, [(-(1 : K))]⟩, ⟨1, 0, [(((-(3 : K) * (v₁ : K) * c₁ * c₁ - (3 : K) * c₁ * c₁)) / ((8 : K)))]⟩, ⟨1, 0, [(-(v₁ : K) + (2 : K) * (v₃ : K) - (1 : K))]⟩, ⟨1, 0, [(((-(3 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ + (6 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ - (6 : K) * (v₁ : K) * c₁ * c₁ + (6 : K) * (v₃ : K) * c₁ * c₁ - (3 : K) * c₁ * c₁)) / ((8 : K)))]⟩⟩⟩ := by
  dsimp (config := { zeta := true, beta := true, iota := true, proj := true }) only [B1StepStgCond]
  try generalize h__d1 : ((v₁ : K) + (1 : K)) = d__1 at *
  try generalize h__d2 : ((v₁ : K) - ((2 : K) * (v₃ : K)) + (1 : K)) = d__2 at *
  refine ⟨⟨by omega, by omega, by omega, by omega, by omega, by omega,
      by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
      by omega, by omega, by omega, by omega⟩,
     ⟨by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero ((by norm_num : (-3 : K) ≠ 0)) (mul_ne_zero (mul_ne_zero (hc1) hc2) hv_nz1))⟩, by b1_jp,
      (by b1_om), by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero ((by norm_num : (1 : K) ≠ 0)) (mul_ne_zero (mul_ne_zero (hv_nz1) hc2) hc2))⟩, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero ((by norm_num : (3 : K) ≠ 0)) hc1) (mul_ne_zero (mul_ne_zero ((by norm_num : (4 : K) ≠ 0)) hc2) hv_nz1))⟩, by b1_jp,
      (by b1_om), by b1_jp⟩,
     ⟨⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero ((by norm_num : (-9 : K) ≠ 0)) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (16 : K) ≠ 0)) hv_nz1) hv_nz1) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero ((by norm_num : (-9 : K) ≠ 0)) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (16 : K) ≠ 0)) hv_nz1) hv_nz1) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero ((by norm_num : (-9 : K) ≠ 0)) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (16 : K) ≠ 0)) hv_nz1) hv_nz1) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero ((by norm_num : (-3 : K) ≠ 0)) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (2 : K) ≠ 0)) hc1) hc2) hv_nz1) hv_nz1)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero ((by norm_num : (-3 : K) ≠ 0)) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (2 : K) ≠ 0)) hc1) hc2) hv_nz1) hv_nz1)), by b1_om, by b1_om, by b1_eq⟩,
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
      ⟨by b1_om, by b1_om, by b1_om, by b1_zto, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (27 : K) ≠ 0)) hc1) hc1) hc1) hv_nz2) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (32 : K) ≠ 0)) hv_nz1) hc2) hc2) hc2))⟩, by b1_jp,
      (by b1_om), by b1_jp⟩,
     ⟨⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-27 : K) ≠ 0)) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (32 : K) ≠ 0)) hv_nz1) hv_nz1) hc2) hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-27 : K) ≠ 0)) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (32 : K) ≠ 0)) hv_nz1) hv_nz1) hc2) hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-27 : K) ≠ 0)) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (32 : K) ≠ 0)) hv_nz1) hv_nz1) hc2) hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (by norm_num : (-1 : K) ≠ 0), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (by norm_num : (-1 : K) ≠ 0), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-1 : K) ≠ 0)) hc2) hc2) hv_nz2) hv_nz1, by b1_om, by b1_om, by b1_eq⟩,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp⟩⟩

set_option linter.unusedVariables false in
set_option maxHeartbeats 1200000 in
private theorem c2b_mid2_L2_cond {K : Type u} [Field K] [CharZero K]
    (v₁ v₂ v₃ : ℤ) {c₁ c₂ : K}
    (hc1 : c₁ ≠ 0) (hc2 : c₂ ≠ 0)
    (hv1 : 0 ≤ v₁)
    (hv2 : v₂ = v₁)
    (hlo : 2 * v₁ + 2 < v₃)
    (hhi : v₃ < 3 * v₁ + 3)
    (hv_nz1 : ((v₁ : K) + (1 : K)) ≠ 0)
    (hv_nz2 : ((v₁ : K) - ((2 : K) * (v₃ : K)) + (1 : K)) ≠ 0) :
    B1StepStgCond ⟨.XE (.TL), .XR, .XE (.TL), .XL, .XL, .XE (.TR), .XL, .XR, .XR, .XR, .XR, .XL, .XR, .XL, .XR, .XL⟩ (v₁) (v₁) (v₃) c₁ c₂
      ⟨(-2 * v₁ + 2 * v₂ - v₃), (v₁ + v₂ - v₃ + 2), (-2 * v₁ - 1), (v₁ - v₂)⟩ ⟨(-v₃), (v₁ - v₃ + 1), (-v₁ - 2 * v₂ + v₃ - 2), (-2 * v₂ + v₃ - 2)⟩ ⟨0, (v₁ + 1), 1, (v₁ + 1)⟩
      ⟨⟨1, 1, [(-(2 : K) * (v₁ : K) * c₁ - (2 : K) * c₁)]⟩, ⟨1, 0, [(-(2 : K) * (v₁ : K) * c₁ * c₂ - (2 : K) * c₁ * c₂)]⟩, ⟨1, 1, [(((-c₁)) / (c₂ * c₂))]⟩, ⟨1, 0, [(((-c₁)) / (c₂))]⟩⟩
      ⟨⟨1, 0, [(-(1 : K))]⟩, ⟨1, -1, [(((4 : K)) / ((3 : K) * ((v₁ : K) - ((2 : K) * (v₃ : K)) + (1 : K))))]⟩, ⟨1, 1, [(((3 : K)) / ((4 : K) * ((v₁ : K) + (1 : K)) * c₂ * c₂))]⟩, ⟨1, 0, [(((-(1 : K))) / (c₂ * c₂ * ((v₁ : K) - ((2 : K) * (v₃ : K)) + (1 : K)) * ((v₁ : K) + (1 : K))))]⟩⟩
      ⟨⟨4, 1, [(3 : K)]⟩, ⟨2, 1, [(-(3 : K) * c₁)]⟩, ⟨4, 0, [(((2 : K)) / (c₂))]⟩, ⟨2, 0, [(((-(2 : K) * c₁)) / (c₂))]⟩⟩
      ⟨(-v₁ - 1), 0, (-v₁ - 2 * v₂ + 2 * v₃ - 2), (-2 * v₂ + 2 * v₃ - 2)⟩ ⟨(-v₁ + 2 * v₂ - 2 * v₃ + 1), (v₁ - v₃ + 1), (-2 * v₁ - 1), (-2 * v₂ + v₃ - 2)⟩ ⟨(v₁ + v₂ - 2 * v₃ + 2), (v₁ - v₃ + 1), (v₁ + v₂ - v₃ + 3), (v₁ + 1)⟩
      ⟨⟨1, 1, [((((2 : K) * (v₁ : K) * c₁ * c₁ + (2 : K) * c₁ * c₁)) / (c₂))]⟩,
       ⟨1, 0, [(((1 : K)) / (c₂ * c₂ * ((v₁ : K) - ((2 : K) * (v₃ : K)) + (1 : K)) * ((v₁ : K) + (1 : K))))]⟩,
       ⟨1, 1, [(((-(6 : K) * c₁)) / (c₂))]⟩,
       ⟨1, 1, [((2 : K) * (v₁ : K) * c₁ + (2 : K) * c₁)]⟩,
       ⟨1, 2, [(((-(3 : K) * c₁)) / (c₂ * c₂))]⟩,
       ⟨1, 2, [((((3 : K) * c₁ * c₁)) / (c₂ * c₂ * c₂))]⟩,
       ⟨1, 0, [(((-(2 : K) * c₁)) / (c₂ * c₂))]⟩,
       ⟨1, 0, [((((2 : K) * c₁)) / (c₂ * c₂ * c₂ * ((v₁ : K) - ((2 : K) * (v₃ : K)) + (1 : K)) * ((v₁ : K) + (1 : K))))]⟩,
       ⟨1, 2, [(((-(6 : K) * (v₁ : K) * c₁ * c₁ - (6 : K) * c₁ * c₁)) / (c₂))]⟩,
       ⟨1, 1, [(((-(6 : K) * c₁ * c₁)) / (c₂ * c₂ * c₂ * c₂ * ((v₁ : K) - ((2 : K) * (v₃ : K)) + (1 : K)) * ((v₁ : K) + (1 : K))))]⟩,
       ⟨1, 0, [((((4 : K) * c₁ * c₁)) / (c₂ * c₂ * ((v₁ : K) - ((2 : K) * (v₃ : K)) + (1 : K))))]⟩,
       ⟨1, 2, [((((6 : K) * c₁ * c₁)) / (c₂ * c₂ * ((v₁ : K) - ((2 : K) * (v₃ : K)) + (1 : K))))]⟩,
       ⟨1, 0, [((((4 : K) * c₁)) / (c₂ * ((v₁ : K) - ((2 : K) * (v₃ : K)) + (1 : K))))]⟩,
       ⟨1, 2, [(((-(12 : K) * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂ * c₂ * ((v₁ : K) - ((2 : K) * (v₃ : K)) + (1 : K))))]⟩,
       ⟨1, 0, [((2 : K) * (v₁ : K) * c₁ * c₂ + (2 : K) * c₁ * c₂)]⟩,
       ⟨1, 1, [(((-(3 : K) * c₁)) / (c₂))]⟩,
       ⟨1, -2, [(((c₂ * c₂ * c₂)) / ((3 : K) * c₁ * c₁))]⟩,
       ⟨1, 0, [(((-(1 : K))) / (c₂ * ((v₁ : K) - ((2 : K) * (v₃ : K)) + (1 : K)) * ((v₁ : K) + (1 : K))))]⟩,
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
       ⟨1, 2, [(((-(3 : K) * c₁ * c₁)) / (c₂ * c₂))]⟩,
       ⟨1, 1, [((2 : K) * (v₁ : K) * c₁ + (2 : K) * c₁)]⟩,
       ⟨1, 2, [((((6 : K) * (v₁ : K) * c₁ * c₁ + (6 : K) * c₁ * c₁)) / (c₂))]⟩,
       ⟨1, 2, [((((3 : K) * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂))]⟩,
       ⟨1, 2, [((((3 : K) * c₁ * c₁)) / (c₂ * c₂))]⟩,
       ⟨1, 0, [((((2 : K) * c₁)) / (c₂ * c₂ * c₂ * ((v₁ : K) - ((2 : K) * (v₃ : K)) + (1 : K)) * ((v₁ : K) + (1 : K))))]⟩,
       ⟨1, 0, [(((-(4 : K) * c₁ * c₁)) / (c₂ * c₂ * c₂ * c₂ * ((v₁ : K) - ((2 : K) * (v₃ : K)) + (1 : K)) * ((v₁ : K) + (1 : K))))]⟩,
       ⟨1, 0, [(((-(2 : K) * c₁ * c₁)) / (c₂ * c₂))]⟩,
       ⟨1, 2, [(((-(6 : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 3, [(((-(18 : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ * ((v₁ : K) - ((2 : K) * (v₃ : K)) + (1 : K)) * ((v₁ : K) + (1 : K))))]⟩,
       ⟨1, 4, [(((-(18 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂ * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 3, [((((18 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 2, [((((6 : K) * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 2, [((((6 : K) * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 1, [(-(v₁ : K) * (v₁ : K) * c₁ * c₁ + (2 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ - (2 : K) * (v₁ : K) * c₁ * c₁ + (2 : K) * (v₃ : K) * c₁ * c₁ - c₁ * c₁)]⟩,
       ⟨1, 0, [((v₁ : K) * (v₁ : K) * c₁ * c₂ - (2 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₂ + (2 : K) * (v₁ : K) * c₁ * c₂ - (2 : K) * (v₃ : K) * c₁ * c₂ + c₁ * c₂)]⟩,
       ⟨1, -1, [((((v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ - (2 : K) * (v₁ : K) * (v₃ : K) * c₂ * c₂ * c₂ + (2 : K) * (v₁ : K) * c₂ * c₂ * c₂ - (2 : K) * (v₃ : K) * c₂ * c₂ * c₂ + c₂ * c₂ * c₂)) / ((3 : K) * c₁))]⟩,
       ⟨1, -1, [(((-(1 : K))) / (c₁ * c₁ * ((v₁ : K) - ((2 : K) * (v₃ : K)) + (1 : K)) * ((v₁ : K) + (1 : K))))]⟩,
       ⟨1, 0, [(((1 : K)) / (c₁ * c₂ * ((v₁ : K) - ((2 : K) * (v₃ : K)) + (1 : K)) * ((v₁ : K) + (1 : K))))]⟩,
       ⟨1, 1, [((((3 : K) * c₁)) / (c₂ * c₂ * c₂ * ((v₁ : K) - ((2 : K) * (v₃ : K)) + (1 : K)) * ((v₁ : K) + (1 : K))))]⟩,
       ⟨⟨1, 0, [(((-(2 : K))) / (c₁ * ((v₁ : K) - ((2 : K) * (v₃ : K)) + (1 : K))))]⟩, ⟨1, 0, [(((2 : K)) / (((v₁ : K) - ((2 : K) * (v₃ : K)) + (1 : K))))]⟩, ⟨1, 1, [(((3 : K)) / (c₁ * c₂ * c₂ * ((v₁ : K) - ((2 : K) * (v₃ : K)) + (1 : K)) * ((v₁ : K) + (1 : K))))]⟩, ⟨1, 1, [(((-(3 : K))) / (c₂ * c₂ * ((v₁ : K) - ((2 : K) * (v₃ : K)) + (1 : K)) * ((v₁ : K) + (1 : K))))]⟩⟩,
       ⟨⟨1, 1, [(-(v₁ : K) * (v₁ : K) * c₁ * c₁ + (2 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ - (2 : K) * (v₁ : K) * c₁ * c₁ + (2 : K) * (v₃ : K) * c₁ * c₁ - c₁ * c₁)]⟩, ⟨1, 0, [(-c₁)]⟩, ⟨1, 2, [((((3 : K) * c₁ * c₁)) / (c₂ * c₂ * c₂))]⟩, ⟨1, 1, [((((3 : K) * c₁)) / (c₂ * c₂ * c₂ * ((v₁ : K) - ((2 : K) * (v₃ : K)) + (1 : K)) * ((v₁ : K) + (1 : K))))]⟩⟩,
       ⟨⟨1, 0, [((v₁ : K) * (v₁ : K) * c₁ * c₂ - (2 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₂ + (2 : K) * (v₁ : K) * c₁ * c₂ - (2 : K) * (v₃ : K) * c₁ * c₂ + c₁ * c₂)]⟩, ⟨1, 0, [(-c₁)]⟩, ⟨1, -1, [(((-(2 : K) * (v₁ : K) * (v₁ : K) * c₂ + (4 : K) * (v₁ : K) * (v₃ : K) * c₂ - (4 : K) * (v₁ : K) * c₂ + (4 : K) * (v₃ : K) * c₂ - (2 : K) * c₂)) / ((3 : K)))]⟩, ⟨1, -1, [(((2 : K)) / ((3 : K)))]⟩⟩⟩ := by
  dsimp (config := { zeta := true, beta := true, iota := true, proj := true }) only [B1StepStgCond]
  try generalize h__d1 : ((v₁ : K) + (1 : K)) = d__1 at *
  try generalize h__d2 : ((v₁ : K) - ((2 : K) * (v₃ : K)) + (1 : K)) = d__2 at *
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
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero ((by norm_num : (4 : K) ≠ 0)) hc1) (mul_ne_zero (hc2) hv_nz2))⟩, by b1_jp,
      (by b1_om), by b1_jp⟩,
     ⟨⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-12 : K) ≠ 0)) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2) hc2) hv_nz2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-12 : K) ≠ 0)) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2) hc2) hv_nz2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-12 : K) ≠ 0)) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2) hc2) hv_nz2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-6 : K) ≠ 0)) hv_nz1) hc1) hc1) (hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-6 : K) ≠ 0)) hv_nz1) hc1) hc1) (hc2)), by b1_om, by b1_om, by b1_eq⟩,
      by b1_jp,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero ((by norm_num : (2 : K) ≠ 0)) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2) hv_nz2) hv_nz1)), by b1_om, by b1_om, by b1_eq⟩⟩,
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
     ⟨⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (18 : K) ≠ 0)) hc1) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2) hc2) hc2) hc2) hc2) hv_nz2) hv_nz1)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (18 : K) ≠ 0)) hc1) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2) hc2) hc2) hc2) hc2) hv_nz2) hv_nz1)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (18 : K) ≠ 0)) hc1) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2) hc2) hc2) hc2) hc2) hv_nz2) hv_nz1)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-1 : K) ≠ 0)) hc1) hc1) hv_nz2) hv_nz1, by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal mul_ne_zero (mul_ne_zero (mul_ne_zero (hc1) hc2) hv_nz2) hv_nz1, by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2) hv_nz2) hv_nz1) (mul_ne_zero ((by norm_num : (3 : K) ≠ 0)) hc1)), by b1_om, by b1_om, by b1_eq⟩,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp⟩⟩

set_option linter.unusedVariables false in
set_option maxHeartbeats 1200000 in
private theorem c2b_mid2_L3_cond {K : Type u} [Field K] [CharZero K]
    (v₁ v₂ v₃ : ℤ) {c₁ c₂ : K}
    (hc1 : c₁ ≠ 0) (hc2 : c₂ ≠ 0)
    (hv1 : 0 ≤ v₁)
    (hv2 : v₂ = v₁)
    (hlo : 2 * v₁ + 2 < v₃)
    (hhi : v₃ < 3 * v₁ + 3)
    (hv_nz1 : ((v₁ : K) + (1 : K)) ≠ 0)
    (hv_nz2 : ((v₁ : K) - ((2 : K) * (v₃ : K)) + (1 : K)) ≠ 0) :
    B1StepStgCond ⟨.XE (.TL), .XR, .XE (.TL), .XL, .XL, .XE (.TR), .XL, .XL, .XR, .XE (.TE 0), .XR, .XL, .XL, .XL, .XL, .XE (.TE 0)⟩ (v₁) (v₁) (v₃) c₁ c₂
      ⟨(-2 * v₁ + 2 * v₂ - v₃), (-v₁ + 2 * v₂ - v₃ + 1), (-2 * v₁ + v₂), (-v₁ + v₂)⟩ ⟨(-v₃), (2 * v₂ - 2 * v₃ + 2), 1, (2 * v₂ - v₃ + 2)⟩ ⟨(v₁ + v₂ - 2 * v₃ + 2), (v₁ - v₃ + 1), (v₁ + v₂ - v₃ + 3), (v₁ + 1)⟩
      ⟨⟨1, 1, [(-(v₁ : K) * c₁ - c₁)]⟩, ⟨1, 1, [((((2 : K) * (v₁ : K) * c₁ * c₁ + (2 : K) * c₁ * c₁)) / ((3 : K)))]⟩, ⟨1, 0, [(((1 : K)) / ((2 : K) * c₂))]⟩, ⟨1, 0, [(((-c₁)) / ((3 : K) * c₂))]⟩⟩
      ⟨⟨1, 0, [(-(1 : K))]⟩, ⟨1, 0, [(((-(3 : K) * (v₁ : K) * c₁ * c₁ - (3 : K) * c₁ * c₁)) / ((8 : K)))]⟩, ⟨1, 0, [(-(v₁ : K) + (2 : K) * (v₃ : K) - (1 : K))]⟩, ⟨1, 0, [(((-(3 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ + (6 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ - (6 : K) * (v₁ : K) * c₁ * c₁ + (6 : K) * (v₃ : K) * c₁ * c₁ - (3 : K) * c₁ * c₁)) / ((8 : K)))]⟩⟩
      ⟨⟨1, 0, [((v₁ : K) * (v₁ : K) * c₁ * c₂ - (2 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₂ + (2 : K) * (v₁ : K) * c₁ * c₂ - (2 : K) * (v₃ : K) * c₁ * c₂ + c₁ * c₂)]⟩, ⟨1, 0, [(-c₁)]⟩, ⟨1, -1, [(((-(2 : K) * (v₁ : K) * (v₁ : K) * c₂ + (4 : K) * (v₁ : K) * (v₃ : K) * c₂ - (4 : K) * (v₁ : K) * c₂ + (4 : K) * (v₃ : K) * c₂ - (2 : K) * c₂)) / ((3 : K)))]⟩, ⟨1, -1, [(((2 : K)) / ((3 : K)))]⟩⟩
      ⟨(-v₁ - v₂ - 2), (-v₁ + 2 * v₂ - v₃ + 1), (-v₂), (2 * v₂ - v₃ + 2)⟩ ⟨(-v₁ + 3 * v₂ - 2 * v₃ + 2), (v₁ - v₃ + 1), (-v₁ + 2 * v₂ - v₃ + 2), (v₁ - v₂)⟩ ⟨(-v₃), (v₁ - v₃ + 1), (-v₁ + 3 * v₂ - v₃ + 3), (3 * v₂ - v₃ + 3)⟩
      ⟨⟨1, 1, [((((v₁ : K) * c₁ * c₁ + c₁ * c₁)) / ((3 : K) * c₂))]⟩,
       ⟨1, 0, [((((3 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ - (6 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ + (6 : K) * (v₁ : K) * c₁ * c₁ - (6 : K) * (v₃ : K) * c₁ * c₁ + (3 : K) * c₁ * c₁)) / ((8 : K)))]⟩,
       ⟨1, -1, [((((2 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₂ - (4 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₂ + (4 : K) * (v₁ : K) * c₁ * c₂ - (4 : K) * (v₃ : K) * c₁ * c₂ + (2 : K) * c₁ * c₂)) / ((3 : K)))]⟩,
       ⟨1, 1, [((v₁ : K) * c₁ + c₁)]⟩,
       ⟨1, 0, [((((v₁ : K) * (v₁ : K) * c₁ - (2 : K) * (v₁ : K) * (v₃ : K) * c₁ + (2 : K) * (v₁ : K) * c₁ - (2 : K) * (v₃ : K) * c₁ + c₁)) / ((2 : K)))]⟩,
       ⟨1, 0, [((((2 : K) * (v₁ : K) * (v₁ : K) * c₁ - (4 : K) * (v₁ : K) * (v₃ : K) * c₁ + (4 : K) * (v₁ : K) * c₁ - (4 : K) * (v₃ : K) * c₁ + (2 : K) * c₁)) / ((3 : K)))]⟩,
       ⟨1, -1, [((((2 : K) * (v₁ : K) * (v₁ : K) * c₁ - (4 : K) * (v₁ : K) * (v₃ : K) * c₁ + (4 : K) * (v₁ : K) * c₁ - (4 : K) * (v₃ : K) * c₁ + (2 : K) * c₁)) / ((9 : K)))]⟩,
       ⟨1, -1, [(((-(v₁ : K) * (v₁ : K) * c₁ * c₁ + (2 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ - (2 : K) * (v₁ : K) * c₁ * c₁ + (2 : K) * (v₃ : K) * c₁ * c₁ - c₁ * c₁)) / ((4 : K)))]⟩,
       ⟨1, 1, [(((-(v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ + (2 : K) * (v₁ : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ - (3 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ + (4 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ - (3 : K) * (v₁ : K) * c₁ * c₁ * c₁ + (2 : K) * (v₃ : K) * c₁ * c₁ * c₁ - c₁ * c₁ * c₁)) / ((3 : K)))]⟩,
       ⟨1, -1, [((((v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ - (4 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ + (4 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ + (4 : K) * (v₁ : K) * (v₁ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ - (12 : K) * (v₁ : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ + (6 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ + (8 : K) * (v₁ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ - (12 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ + (4 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ + (4 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ - (4 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ + c₁ * c₁ * c₁ * c₁)) / ((12 : K)))]⟩,
       ⟨1, 0, [((((v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ - (2 : K) * (v₁ : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ + (3 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ - (4 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ + (3 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ - (2 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ + c₁ * c₁ * c₁ * c₁)) / ((6 : K)))]⟩,
       ⟨1, 1, [((((3 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ - (6 : K) * (v₁ : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ + (9 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ - (12 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ + (9 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ - (6 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ + (3 : K) * c₁ * c₁ * c₁ * c₁)) / ((8 : K)))]⟩,
       ⟨1, 0, [(((-(v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ + (2 : K) * (v₁ : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ - (3 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ + (4 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ - (3 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ + (2 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ - c₁ * c₁ * c₁ * c₁)) / ((8 : K)))]⟩,
       ⟨1, 0, [((((v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (4 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (5 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (4 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (16 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (10 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (12 : K) * (v₁ : K) * (v₁ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (24 : K) * (v₁ : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (10 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (12 : K) * (v₁ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (16 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (5 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (4 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (4 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + c₁ * c₁ * c₁ * c₁ * c₁)) / ((12 : K)))]⟩,
       ⟨1, 1, [(((-(2 : K) * (v₁ : K) * c₁ * c₁ - (2 : K) * c₁ * c₁)) / ((3 : K)))]⟩,
       ⟨1, 0, [(((-(v₁ : K) * (v₁ : K) * c₁ * c₁ + (2 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ - (2 : K) * (v₁ : K) * c₁ * c₁ + (2 : K) * (v₃ : K) * c₁ * c₁ - c₁ * c₁)) / ((3 : K)))]⟩,
       ⟨1, 0, [(((3 : K)) / ((2 : K) * c₁ * ((v₁ : K) - ((2 : K) * (v₃ : K)) + (1 : K)) * ((v₁ : K) + (1 : K))))]⟩,
       ⟨1, 0, [(((-(9 : K) * c₁)) / ((8 : K)))]⟩,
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
       ⟨1, 0, [((((v₁ : K) * (v₁ : K) * c₁ * c₁ - (2 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ + (2 : K) * (v₁ : K) * c₁ * c₁ - (2 : K) * (v₃ : K) * c₁ * c₁ + c₁ * c₁)) / ((2 : K)))]⟩,
       ⟨1, 0, [((((v₁ : K) * (v₁ : K) * c₁ * c₂ - (2 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₂ + (2 : K) * (v₁ : K) * c₁ * c₂ - (2 : K) * (v₃ : K) * c₁ * c₂ + c₁ * c₂)) / ((2 : K)))]⟩,
       ⟨1, 0, [((((v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₂ - (4 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₂ + (4 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₂ + (4 : K) * (v₁ : K) * (v₁ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₂ - (12 : K) * (v₁ : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₂ + (6 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₂ + (8 : K) * (v₁ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₂ - (12 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₂ + (4 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₂ + (4 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₂ - (4 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₂ + c₁ * c₁ * c₁ * c₂)) / ((6 : K)))]⟩,
       ⟨1, 0, [((((2 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ - (4 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ + (4 : K) * (v₁ : K) * c₁ * c₁ - (4 : K) * (v₃ : K) * c₁ * c₁ + (2 : K) * c₁ * c₁)) / ((3 : K)))]⟩,
       ⟨1, 0, [((((2 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₂ - (4 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₂ + (4 : K) * (v₁ : K) * c₁ * c₂ - (4 : K) * (v₃ : K) * c₁ * c₂ + (2 : K) * c₁ * c₂)) / ((3 : K)))]⟩,
       ⟨1, -1, [(((-(v₁ : K) * (v₁ : K) * c₁ * c₁ + (2 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ - (2 : K) * (v₁ : K) * c₁ * c₁ + (2 : K) * (v₃ : K) * c₁ * c₁ - c₁ * c₁)) / ((4 : K)))]⟩,
       ⟨1, -2, [(((-(v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₂ + (4 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₂ - (4 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₂ - (4 : K) * (v₁ : K) * (v₁ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₂ + (12 : K) * (v₁ : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₂ - (6 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₂ - (8 : K) * (v₁ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₂ + (12 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₂ - (4 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₂ - (4 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₂ + (4 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₂ - c₁ * c₁ * c₁ * c₂)) / ((18 : K)))]⟩,
       ⟨1, -1, [(((-(v₁ : K) * (v₁ : K) * c₁ * c₁ + (2 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ - (2 : K) * (v₁ : K) * c₁ * c₁ + (2 : K) * (v₃ : K) * c₁ * c₁ - c₁ * c₁)) / ((36 : K)))]⟩,
       ⟨1, -1, [(((-(v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ + (4 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ - (4 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ - (4 : K) * (v₁ : K) * (v₁ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ + (12 : K) * (v₁ : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ - (6 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ - (8 : K) * (v₁ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ + (12 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ - (4 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ - (4 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ + (4 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ - c₁ * c₁ * c₁ * c₁)) / ((54 : K)))]⟩,
       ⟨1, -1, [((((v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (6 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (6 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (12 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (30 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (15 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (8 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (48 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (60 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (20 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (24 : K) * (v₁ : K) * (v₁ : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (72 : K) * (v₁ : K) * (v₁ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (60 : K) * (v₁ : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (15 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (24 : K) * (v₁ : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (48 : K) * (v₁ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (30 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (6 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (8 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (12 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (6 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / ((18 : K)))]⟩,
       ⟨1, -1, [((((v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ - (8 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ + (8 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ + (24 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ - (56 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ + (28 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ - (32 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ + (144 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ - (168 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ + (56 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ + (16 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ - (160 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ + (360 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ - (280 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ + (70 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ + (64 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ - (320 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ + (480 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ - (280 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ + (56 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ + (96 : K) * (v₁ : K) * (v₁ : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ - (320 : K) * (v₁ : K) * (v₁ : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ + (360 : K) * (v₁ : K) * (v₁ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ - (168 : K) * (v₁ : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ + (28 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ + (64 : K) * (v₁ : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ - (160 : K) * (v₁ : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ + (144 : K) * (v₁ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ - (56 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ + (8 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ + (16 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ - (32 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ + (24 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ - (8 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ + c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₂)) / ((36 : K)))]⟩,
       ⟨1, -1, [((((v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (6 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (6 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (12 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (30 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (15 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (8 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (48 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (60 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (20 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (24 : K) * (v₁ : K) * (v₁ : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (72 : K) * (v₁ : K) * (v₁ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (60 : K) * (v₁ : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (15 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (24 : K) * (v₁ : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (48 : K) * (v₁ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (30 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (6 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (8 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (12 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (6 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / ((162 : K)))]⟩,
       ⟨1, -1, [((((v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ - (6 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ + (6 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ + (12 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ - (30 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ + (15 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ - (8 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ + (48 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ - (60 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ + (20 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ - (24 : K) * (v₁ : K) * (v₁ : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ + (72 : K) * (v₁ : K) * (v₁ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ - (60 : K) * (v₁ : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ + (15 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ - (24 : K) * (v₁ : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ + (48 : K) * (v₁ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ - (30 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ + (6 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ - (8 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ + (12 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ - (6 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ + c₁ * c₁ * c₁ * c₁ * c₁ * c₂)) / ((18 : K)))]⟩,
       ⟨1, -1, [((((v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ - (6 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ + (6 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ + (12 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ - (30 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ + (15 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ - (8 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ + (48 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ - (60 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ + (20 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ - (24 : K) * (v₁ : K) * (v₁ : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ + (72 : K) * (v₁ : K) * (v₁ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ - (60 : K) * (v₁ : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ + (15 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ - (24 : K) * (v₁ : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ + (48 : K) * (v₁ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ - (30 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ + (6 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ - (8 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ + (12 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ - (6 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ + c₁ * c₁ * c₁ * c₁ * c₁ * c₂)) / ((72 : K)))]⟩,
       ⟨1, 0, [(((-(v₁ : K) * (v₁ : K) * c₁ * c₂ + (2 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₂ - (2 : K) * (v₁ : K) * c₁ * c₂ + (2 : K) * (v₃ : K) * c₁ * c₂ - c₁ * c₂)) / ((2 : K)))]⟩,
       ⟨1, 0, [(((-(1 : K))) / ((9 : K)))]⟩,
       ⟨1, 0, [(((-c₂)) / ((4 : K) * c₁))]⟩,
       ⟨1, 0, [(((-(2 : K))) / (c₁ * c₂ * ((v₁ : K) - ((2 : K) * (v₃ : K)) + (1 : K)) * ((v₁ : K) + (1 : K))))]⟩,
       ⟨1, 0, [(-(9 : K))]⟩,
       ⟨1, 0, [(((-(4 : K) * c₁)) / (c₂))]⟩,
       ⟨⟨1, 1, [(((-(2 : K))) / (c₂ * ((v₁ : K) - ((2 : K) * (v₃ : K)) + (1 : K))))]⟩, ⟨1, 1, [((6 : K) * (v₁ : K) * c₁ * c₁ + (6 : K) * c₁ * c₁)]⟩, ⟨1, 0, [(((-(1 : K))) / (c₂))]⟩, ⟨1, 0, [((3 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ - (6 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ + (6 : K) * (v₁ : K) * c₁ * c₁ - (6 : K) * (v₃ : K) * c₁ * c₁ + (3 : K) * c₁ * c₁)]⟩⟩,
       ⟨⟨1, 0, [(((-(v₁ : K) * (v₁ : K) * c₁ * c₂ + (2 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₂ - (2 : K) * (v₁ : K) * c₁ * c₂ + (2 : K) * (v₃ : K) * c₁ * c₂ - c₁ * c₂)) / ((2 : K)))]⟩, ⟨1, 0, [((3 : K) * c₁)]⟩, ⟨1, 0, [((((2 : K) * (v₁ : K) * (v₁ : K) * c₁ - (4 : K) * (v₁ : K) * (v₃ : K) * c₁ + (4 : K) * (v₁ : K) * c₁ - (4 : K) * (v₃ : K) * c₁ + (2 : K) * c₁)) / ((3 : K)))]⟩, ⟨1, 0, [(((-(4 : K) * c₁)) / (c₂))]⟩⟩,
       ⟨⟨1, 0, [(((-(1 : K))) / ((9 : K)))]⟩, ⟨1, 0, [((c₁) / ((8 : K)))]⟩, ⟨1, -1, [(((-(v₁ : K) * (v₁ : K) * c₂ + (2 : K) * (v₁ : K) * (v₃ : K) * c₂ - (2 : K) * (v₁ : K) * c₂ + (2 : K) * (v₃ : K) * c₂ - c₂)) / ((18 : K)))]⟩, ⟨1, -1, [((((v₁ : K) * (v₁ : K) * c₁ * c₂ - (2 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₂ + (2 : K) * (v₁ : K) * c₁ * c₂ - (2 : K) * (v₃ : K) * c₁ * c₂ + c₁ * c₂)) / ((16 : K)))]⟩⟩⟩ := by
  dsimp (config := { zeta := true, beta := true, iota := true, proj := true }) only [B1StepStgCond]
  try generalize h__d1 : ((v₁ : K) + (1 : K)) = d__1 at *
  try generalize h__d2 : ((v₁ : K) - ((2 : K) * (v₃ : K)) + (1 : K)) = d__2 at *
  refine ⟨⟨by omega, by omega, by omega, by omega, by omega, by omega,
      by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
      by omega, by omega, by omega, by omega⟩,
     ⟨by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (hc1) hv_nz2) hv_nz1) ((by norm_num : (2 : K) ≠ 0)))⟩, by b1_jp,
      (by b1_om), by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (2 : K) ≠ 0)) hc1) hv_nz2) hv_nz1) ((by norm_num : (9 : K) ≠ 0)))⟩, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-1 : K) ≠ 0)) hc1) hc1) hc1) hc1) hv_nz2) hv_nz1) hv_nz1) ((by norm_num : (8 : K) ≠ 0)))⟩, by b1_jp,
      (by b1_om), by b1_jp⟩,
     ⟨⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hc1) hc1) hc1) hc1) hc1) hv_nz2) hv_nz2) hv_nz1) hv_nz1) hv_nz1) ((by norm_num : (12 : K) ≠ 0))), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hc1) hc1) hc1) hc1) hc1) hv_nz2) hv_nz2) hv_nz1) hv_nz1) hv_nz1) ((by norm_num : (12 : K) ≠ 0))), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hc1) hc1) hc1) hc1) hc1) hv_nz2) hv_nz2) hv_nz1) hv_nz1) hv_nz1) ((by norm_num : (12 : K) ≠ 0))), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-1 : K) ≠ 0)) hc1) hc1) hc1) hv_nz2) hv_nz1) hv_nz1) ((by norm_num : (3 : K) ≠ 0))), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-1 : K) ≠ 0)) hc1) hc1) hc1) hv_nz2) hv_nz1) hv_nz1) ((by norm_num : (3 : K) ≠ 0))), by b1_om, by b1_om, by b1_eq⟩,
      by b1_jp,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-1 : K) ≠ 0)) hc1) hc1) hv_nz2) hv_nz1) ((by norm_num : (4 : K) ≠ 0))), by b1_om, by b1_om, by b1_eq⟩⟩,
     ⟨by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev⟩,
     ⟨by b1_jp, (by b1_om), by b1_jp, by b1_jp,
      by b1_jp, (by b1_om), by b1_jp,
      by b1_jp, by b1_jp, ⟨by b1_om, by b1_om, by b1_om, by b1_zto, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-1 : K) ≠ 0)) hc1) hc1) hv_nz2) hv_nz1) ((by norm_num : (36 : K) ≠ 0)))⟩, by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_zto, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hc2) hc1) hc1) hc1) hc1) hc1) hv_nz2) hv_nz2) hv_nz2) hv_nz1) hv_nz1) hv_nz1) ((by norm_num : (72 : K) ≠ 0)))⟩, by b1_jp⟩,
     ⟨⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-1 : K) ≠ 0)) hc1) hc1) hc1) hc1) hc1) hc1) hv_nz2) hv_nz2) hv_nz2) hv_nz1) hv_nz1) hv_nz1) ((by norm_num : (18 : K) ≠ 0))), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-1 : K) ≠ 0)) hc1) hc1) hc1) hc1) hc1) hc1) hv_nz2) hv_nz2) hv_nz2) hv_nz1) hv_nz1) hv_nz1) ((by norm_num : (18 : K) ≠ 0))), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-1 : K) ≠ 0)) hc1) hc1) hc1) hc1) hc1) hc1) hv_nz2) hv_nz2) hv_nz2) hv_nz1) hv_nz1) hv_nz1) ((by norm_num : (18 : K) ≠ 0))), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-1 : K) ≠ 0)) hc1) hc2) hv_nz2) hv_nz1) ((by norm_num : (2 : K) ≠ 0))), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero ((by norm_num : (-1 : K) ≠ 0)) ((by norm_num : (9 : K) ≠ 0))), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero ((by norm_num : (-1 : K) ≠ 0)) hc2) (mul_ne_zero ((by norm_num : (4 : K) ≠ 0)) hc1)), by b1_om, by b1_om, by b1_eq⟩,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp⟩⟩

set_option linter.unusedVariables false in
set_option maxHeartbeats 1200000 in
private theorem c2b_mid2_R0_cond {K : Type u} [Field K] [CharZero K]
    (v₁ v₂ v₃ : ℤ) {c₁ c₂ : K}
    (hc1 : c₁ ≠ 0) (hc2 : c₂ ≠ 0)
    (hv1 : 0 ≤ v₁)
    (hv2 : v₂ = v₁)
    (hlo : 2 * v₁ + 2 < v₃)
    (hhi : v₃ < 3 * v₁ + 3)
    (hv_nz1 : ((v₁ : K) + (1 : K)) ≠ 0)
    (hv_nz2 : ((v₁ : K) - ((2 : K) * (v₃ : K)) + (1 : K)) ≠ 0) :
    B1StepStgCond ⟨.XE (.TL), .XR, .XE (.TL), .XL, .XL, .XE (.TR), .XL, .XL, .XE (.TL), .XE (.TE 1), .XR, .XL, .XR, .XL, .XE (.TL), .XL⟩ (v₁) (v₁) (v₃) c₁ c₂
      ⟨(-v₁ - 1), 0, (-v₁), 0⟩ ⟨(-v₁ - 1), 0, (-v₁), 0⟩ ⟨0, (v₁ + 1), 1, (v₁ + 1)⟩
      ⟨⟨4, 1, [(2 : K)]⟩, ⟨3, 1, [(-c₁)]⟩, ⟨4, 0, [(((1 : K)) / (c₂))]⟩, ⟨3, 0, [(((-c₁)) / ((2 : K) * c₂))]⟩⟩
      ⟨⟨4, 1, [(3 : K)]⟩, ⟨2, 1, [(((-(3 : K) * c₁)) / ((2 : K)))]⟩, ⟨4, 0, [(((1 : K)) / (c₂))]⟩, ⟨2, 0, [(((-c₁)) / ((2 : K) * c₂))]⟩⟩
      ⟨⟨4, 1, [(3 : K)]⟩, ⟨2, 1, [(-(3 : K) * c₁)]⟩, ⟨4, 0, [(((2 : K)) / (c₂))]⟩, ⟨2, 0, [(((-(2 : K) * c₁)) / (c₂))]⟩⟩
      ⟨(-2 * v₁ + v₃ - 2), (-v₁ + v₃ - 1), (-v₁ + v₃), v₃⟩ ⟨(-v₃), (v₁ - v₃ + 1), (-v₁), 0⟩ ⟨(-v₃), (v₁ - v₃ + 1), 1, (v₁ + 1)⟩
      ⟨⟨2, 1, [(((-c₁)) / (c₂))]⟩,
       ⟨2, 1, [(((-(3 : K) * c₁)) / ((2 : K) * c₂))]⟩,
       ⟨1, 1, [(((-(6 : K) * c₁)) / (c₂))]⟩,
       ⟨1, 2, [(6 : K)]⟩,
       ⟨1, 1, [(((3 : K)) / (c₂))]⟩,
       ⟨1, 1, [(((-(4 : K) * c₁)) / (c₂ * c₂))]⟩,
       ⟨2, 0, [(((-c₁)) / (c₂ * c₂)), ((((2 : K) * c₁ * c₁)) / (c₂ * c₂))]⟩,
       ⟨2, 0, [(((c₁ * c₁)) / (c₂ * c₂))]⟩,
       ⟨2, 3, [(((-(9 : K) * c₁)) / (c₂))]⟩,
       ⟨1, 1, [(((-(3 : K) * c₁ * c₁ * c₁)) / ((2 : K) * c₂ * c₂ * c₂))]⟩,
       ⟨1, 2, [(((-(3 : K) * c₁ * c₁ * c₁)) / (c₂ * c₂))]⟩,
       ⟨2, 3, [((((9 : K) * c₁ * c₁)) / (c₂))]⟩,
       ⟨1, 2, [(((-(9 : K) * c₁ * c₁)) / ((4 : K) * c₂))]⟩,
       ⟨1, 3, [(((-(9 : K) * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂))]⟩,
       ⟨1, 2, [(-(3 : K) * c₁)]⟩,
       ⟨1, 1, [(((-(3 : K) * c₁)) / ((2 : K) * c₂))]⟩,
       ⟨1, -1, [(((-c₂ * c₂)) / ((4 : K) * c₁))]⟩,
       ⟨2, 0, [(-c₁)]⟩,
       ⟨1, 0, [(1 : K)]⟩,
       ⟨1, 0, [(1 : K)]⟩,
       ⟨2, 0, [(1 : K), (-(2 : K) * c₁)]⟩,
       ⟨1, 0, [c₁]⟩,
       ⟨1, 0, [c₂]⟩,
       ⟨1, 0, [(1 : K)]⟩,
       ⟨1, 0, [c₁]⟩,
       ⟨1, 0, [c₂]⟩,
       ⟨1, 0, [(1 : K)]⟩,
       ⟨2, 0, [c₁, (-(2 : K) * (v₁ : K) * c₁ * c₁)]⟩,
       ⟨1, 0, [c₂]⟩,
       ⟨1, 0, [(1 : K)]⟩,
       ⟨1, 1, [((((3 : K) * c₁)) / (c₂))]⟩,
       ⟨1, 1, [(3 : K)]⟩,
       ⟨1, 2, [((((9 : K) * c₁)) / ((2 : K) * c₂))]⟩,
       ⟨1, 1, [(((-(4 : K) * c₁ * c₁)) / (c₂ * c₂))]⟩,
       ⟨1, 0, [(1 : K)]⟩,
       ⟨1, 0, [(((c₁ * c₁)) / (c₂ * c₂))]⟩,
       ⟨1, 0, [(((-c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂))]⟩,
       ⟨1, 1, [((((2 : K) * (v₁ : K) * c₁ * c₁ * c₁ + (2 : K) * c₁ * c₁ * c₁)) / (c₂ * c₂))]⟩,
       ⟨1, 2, [(((-(8 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (8 : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 2, [((((6 : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 3, [((((24 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (24 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 3, [((((12 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (12 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 1, [(((-(3 : K) * c₁ * c₁ * c₁)) / ((2 : K) * c₂ * c₂ * c₂))]⟩,
       ⟨1, 1, [(((-(3 : K) * c₁ * c₁ * c₁)) / ((2 : K) * c₂ * c₂ * c₂))]⟩,
       ⟨1, 1, [(-(4 : K) * (v₁ : K) * c₁ - (4 : K) * c₁)]⟩,
       ⟨1, 1, [(-(2 : K) * (v₁ : K) * c₁ - (2 : K) * c₁)]⟩,
       ⟨1, -1, [(((c₂ * c₂)) / ((4 : K) * c₁ * c₁))]⟩,
       ⟨1, -1, [(((-(1 : K))) / ((4 : K) * c₁ * ((v₁ : K) + (1 : K))))]⟩,
       ⟨1, -1, [(((-(1 : K))) / ((2 : K) * c₁ * ((v₁ : K) + (1 : K))))]⟩,
       ⟨1, 1, [((((4 : K) * c₁ * c₁)) / (c₂ * c₂))]⟩,
       ⟨⟨1, 1, [(((-(3 : K))) / ((2 : K) * c₁ * ((v₁ : K) + (1 : K))))]⟩, ⟨1, 1, [(((3 : K)) / ((2 : K) * ((v₁ : K) + (1 : K))))]⟩, ⟨1, 0, [(((-(3 : K))) / ((4 : K) * c₁ * c₂ * ((v₁ : K) + (1 : K))))]⟩, ⟨1, 0, [(((3 : K)) / ((4 : K) * c₂ * ((v₁ : K) + (1 : K))))]⟩⟩,
       ⟨⟨1, 1, [(-(4 : K) * (v₁ : K) * c₁ - (4 : K) * c₁)]⟩, ⟨1, 1, [((4 : K) * (v₁ : K) * c₁ * c₁ + (4 : K) * c₁ * c₁)]⟩, ⟨1, 1, [(((-(4 : K) * c₁)) / (c₂ * c₂))]⟩, ⟨1, 1, [((((4 : K) * c₁ * c₁)) / (c₂ * c₂))]⟩⟩,
       ⟨⟨1, 1, [(-(2 : K) * (v₁ : K) * c₁ - (2 : K) * c₁)]⟩, ⟨1, 1, [((2 : K) * (v₁ : K) * c₁ * c₁ + (2 : K) * c₁ * c₁)]⟩, ⟨1, -1, [(((-(1 : K))) / ((4 : K) * c₁))]⟩, ⟨1, -1, [(((1 : K)) / ((4 : K)))]⟩⟩⟩ := by
  dsimp (config := { zeta := true, beta := true, iota := true, proj := true }) only [B1StepStgCond]
  try generalize h__d1 : ((v₁ : K) + (1 : K)) = d__1 at *
  try generalize h__d2 : ((v₁ : K) - ((2 : K) * (v₃ : K)) + (1 : K)) = d__2 at *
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
     ⟨⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-9 : K) ≠ 0)) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-9 : K) ≠ 0)) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-9 : K) ≠ 0)) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero ((by norm_num : (-9 : K) ≠ 0)) hc1) (hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero ((by norm_num : (-9 : K) ≠ 0)) hc1) (hc2)), by b1_om, by b1_om, by b1_eq⟩,
      by b1_jp,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (hc1) hc1) (mul_ne_zero (hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩⟩,
     ⟨by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev⟩,
     ⟨by b1_jp, (by b1_om), by b1_jp, by b1_jp,
      by b1_jp, ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (by norm_num : (1 : K) ≠ 0)⟩, by b1_jp,
      by b1_jp, by b1_jp, ⟨by b1_om, by b1_om, by b1_om, by b1_zto, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (2 : K) ≠ 0)) hv_nz1) hc1) hc1) hc1) (mul_ne_zero (hc2) hc2))⟩, by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-3 : K) ≠ 0)) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (2 : K) ≠ 0)) hc2) hc2) hc2))⟩, by b1_jp,
      (by b1_om), by b1_jp⟩,
     ⟨⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-6 : K) ≠ 0)) hc1) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-6 : K) ≠ 0)) hc1) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-6 : K) ≠ 0)) hc1) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal mul_ne_zero (mul_ne_zero ((by norm_num : (-4 : K) ≠ 0)) hc1) hv_nz1, by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal mul_ne_zero (mul_ne_zero ((by norm_num : (-2 : K) ≠ 0)) hc1) hv_nz1, by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (hc2) hc2) (mul_ne_zero (mul_ne_zero ((by norm_num : (4 : K) ≠ 0)) hc1) hc1)), by b1_om, by b1_om, by b1_eq⟩,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp⟩⟩

set_option linter.unusedVariables false in
set_option maxHeartbeats 1200000 in
private theorem c2b_mid2_R1_cond {K : Type u} [Field K] [CharZero K]
    (v₁ v₂ v₃ : ℤ) {c₁ c₂ : K}
    (hc1 : c₁ ≠ 0) (hc2 : c₂ ≠ 0)
    (hv1 : 0 ≤ v₁)
    (hv2 : v₂ = v₁)
    (hlo : 2 * v₁ + 2 < v₃)
    (hhi : v₃ < 3 * v₁ + 3)
    (hv_nz1 : ((v₁ : K) + (1 : K)) ≠ 0)
    (hv_nz2 : ((v₁ : K) - ((2 : K) * (v₃ : K)) + (1 : K)) ≠ 0) :
    B1StepStgCond ⟨.XE (.TL), .XR, .XE (.TL), .XL, .XL, .XE (.TR), .XL, .XL, .XE (.TE 0), .XE (.TE 0), .XR, .XL, .XE (.TR), .XL, .XE (.TE 0), .XE (.TL)⟩ (v₁) (v₁) (v₃) c₁ c₂
      ⟨(-v₁ - 1), 0, (-v₁), 0⟩ ⟨(-v₁ - 1), 0, (-v₁), 0⟩ ⟨(-v₃), (v₁ - v₃ + 1), 1, (v₁ + 1)⟩
      ⟨⟨4, 1, [(1 : K)]⟩, ⟨3, 1, [(((-c₁)) / ((3 : K)))]⟩, ⟨4, 0, [(((2 : K)) / (c₂))]⟩, ⟨3, 0, [(((-(2 : K) * c₁)) / ((3 : K) * c₂))]⟩⟩
      ⟨⟨4, 1, [(1 : K)]⟩, ⟨2, 1, [(((-c₁)) / ((4 : K)))]⟩, ⟨4, 0, [(((3 : K)) / (c₂))]⟩, ⟨2, 0, [(((-(3 : K) * c₁)) / ((4 : K) * c₂))]⟩⟩
      ⟨⟨1, 1, [(-(2 : K) * (v₁ : K) * c₁ - (2 : K) * c₁)]⟩, ⟨1, 1, [((2 : K) * (v₁ : K) * c₁ * c₁ + (2 : K) * c₁ * c₁)]⟩, ⟨1, -1, [(((-(1 : K))) / ((4 : K) * c₁))]⟩, ⟨1, -1, [(((1 : K)) / ((4 : K)))]⟩⟩
      ⟨(-v₁ - v₂ + v₃ - 2), (-v₁ + v₃ - 1), (-v₂), 0⟩ ⟨(-v₁ + v₂ - v₃), (v₂ - v₃ + 1), (-v₁), 0⟩ ⟨(-v₃), (v₁ - v₃ + 1), 1, (v₁ + 1)⟩
      ⟨⟨1, 1, [(((-(2 : K) * c₁)) / ((3 : K) * c₂))]⟩,
       ⟨1, 1, [(((-(3 : K) * c₁)) / ((4 : K) * c₂))]⟩,
       ⟨1, 0, [(((-(v₁ : K) * c₁ - c₁)) / ((2 : K)))]⟩,
       ⟨1, 2, [(1 : K)]⟩,
       ⟨1, 1, [(((-(4 : K) * (v₁ : K) * c₁ - (4 : K) * c₁)) / (c₂))]⟩,
       ⟨1, 0, [(((3 : K)) / ((4 : K) * c₂))]⟩,
       ⟨1, -1, [(((1 : K)) / ((6 : K) * c₂))]⟩,
       ⟨1, -1, [(((-(3 : K) * c₁)) / ((16 : K) * c₂))]⟩,
       ⟨1, 3, [((((4 : K) * (v₁ : K) * c₁ * c₁ + (4 : K) * c₁ * c₁)) / ((3 : K) * c₂))]⟩,
       ⟨1, 0, [(((-(v₁ : K) * c₁ * c₁ * c₁ - c₁ * c₁ * c₁)) / ((4 : K) * c₂ * c₂))]⟩,
       ⟨1, 1, [(((c₁ * c₁)) / ((16 : K) * c₂))]⟩,
       ⟨1, 3, [(((-(3 : K) * (v₁ : K) * c₁ * c₁ * c₁ - (3 : K) * c₁ * c₁ * c₁)) / ((2 : K) * c₂))]⟩,
       ⟨1, 2, [((((v₁ : K) * c₁ * c₁ * c₁ + c₁ * c₁ * c₁)) / ((3 : K) * c₂))]⟩,
       ⟨1, 2, [(((-(v₁ : K) * c₁ * c₁ * c₁ - c₁ * c₁ * c₁)) / ((4 : K) * c₂ * c₂))]⟩,
       ⟨1, 2, [(((-c₁)) / ((3 : K)))]⟩,
       ⟨1, 1, [((((4 : K) * (v₁ : K) * c₁ * c₁ + (4 : K) * c₁ * c₁)) / ((3 : K) * c₂))]⟩,
       ⟨1, 0, [((((4 : K) * c₂)) / ((3 : K)))]⟩,
       ⟨1, 0, [(((-(9 : K) * c₁)) / ((8 : K)))]⟩,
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
       ⟨1, 1, [(((-(4 : K) * (v₁ : K) * c₁ * c₁ - (4 : K) * c₁ * c₁)) / (c₂))]⟩,
       ⟨1, 1, [(-(4 : K) * (v₁ : K) * c₁ - (4 : K) * c₁)]⟩,
       ⟨1, 2, [((((16 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ + (32 : K) * (v₁ : K) * c₁ * c₁ * c₁ + (16 : K) * c₁ * c₁ * c₁)) / ((3 : K) * c₂))]⟩,
       ⟨1, 0, [((((3 : K) * c₁)) / ((4 : K) * c₂))]⟩,
       ⟨1, 0, [(((7 : K)) / ((4 : K)))]⟩,
       ⟨1, -1, [(((-(3 : K) * c₁)) / ((16 : K) * c₂))]⟩,
       ⟨1, -2, [(((-c₁)) / ((32 : K) * c₂))]⟩,
       ⟨1, -1, [(((-c₁)) / ((48 : K) * c₂))]⟩,
       ⟨1, -1, [(((-c₁ * c₁)) / ((64 : K) * c₂ * c₂))]⟩,
       ⟨1, 0, [(((-(3 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ - (3 : K) * c₁ * c₁ * c₁ * c₁)) / ((16 : K) * c₂ * c₂ * c₂))]⟩,
       ⟨1, 0, [(((-(v₁ : K) * c₁ * c₁ * c₁ * c₁ - c₁ * c₁ * c₁ * c₁)) / ((16 : K) * c₂ * c₂ * c₂))]⟩,
       ⟨1, 0, [(((-(v₁ : K) * c₁ * c₁ * c₁ * c₁ - c₁ * c₁ * c₁ * c₁)) / ((48 : K) * c₂ * c₂ * c₂))]⟩,
       ⟨1, 0, [(((-(17 : K) * (v₁ : K) * c₁ * c₁ * c₁ - (17 : K) * c₁ * c₁ * c₁)) / ((48 : K) * c₂ * c₂))]⟩,
       ⟨1, 0, [(((-(17 : K) * (v₁ : K) * c₁ * c₁ * c₁ - (17 : K) * c₁ * c₁ * c₁)) / ((48 : K) * c₂ * c₂))]⟩,
       ⟨1, 0, [(((-(1 : K))) / ((3 : K)))]⟩,
       ⟨1, 0, [(((-(1 : K))) / ((9 : K)))]⟩,
       ⟨1, 0, [(((-(17 : K) * c₂)) / ((9 : K) * c₁))]⟩,
       ⟨1, 0, [(-(3 : K))]⟩,
       ⟨1, 0, [(-(9 : K))]⟩,
       ⟨1, 0, [(((-(9 : K) * c₁)) / ((17 : K) * c₂))]⟩,
       ⟨⟨1, 2, [(-(3 : K))]⟩, ⟨1, 2, [((3 : K) * c₁)]⟩, ⟨1, 1, [((((12 : K) * (v₁ : K) * c₁ + (12 : K) * c₁)) / (c₂))]⟩, ⟨1, 1, [(((-(12 : K) * (v₁ : K) * c₁ * c₁ - (12 : K) * c₁ * c₁)) / (c₂))]⟩⟩,
       ⟨⟨1, 0, [(((-(1 : K))) / ((3 : K)))]⟩, ⟨1, 0, [((((4 : K) * c₁)) / ((17 : K)))]⟩, ⟨1, 0, [(((3 : K)) / ((4 : K) * c₂))]⟩, ⟨1, 0, [(((-(9 : K) * c₁)) / ((17 : K) * c₂))]⟩⟩,
       ⟨⟨1, 0, [(((-(1 : K))) / ((9 : K)))]⟩, ⟨1, 0, [((c₁) / ((8 : K)))]⟩, ⟨1, -1, [(((-(17 : K))) / ((54 : K) * c₁))]⟩, ⟨1, -1, [(((17 : K)) / ((48 : K)))]⟩⟩⟩ := by
  dsimp (config := { zeta := true, beta := true, iota := true, proj := true }) only [B1StepStgCond]
  try generalize h__d1 : ((v₁ : K) + (1 : K)) = d__1 at *
  try generalize h__d2 : ((v₁ : K) - ((2 : K) * (v₃ : K)) + (1 : K)) = d__2 at *
  refine ⟨⟨by omega, by omega, by omega, by omega, by omega, by omega,
      by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
      by omega, by omega, by omega, by omega⟩,
     ⟨by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-4 : K) ≠ 0)) hc1) hv_nz1) (hc2))⟩, by b1_jp,
      (by b1_om), by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero ((by norm_num : (1 : K) ≠ 0)) (mul_ne_zero ((by norm_num : (6 : K) ≠ 0)) hc2))⟩, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hv_nz1) hc1) hc1) hc1) (mul_ne_zero ((by norm_num : (3 : K) ≠ 0)) hc2))⟩, by b1_jp,
      (by b1_om), by b1_jp⟩,
     ⟨⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-1 : K) ≠ 0)) hv_nz1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero ((by norm_num : (4 : K) ≠ 0)) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-1 : K) ≠ 0)) hv_nz1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero ((by norm_num : (4 : K) ≠ 0)) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-1 : K) ≠ 0)) hv_nz1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero ((by norm_num : (4 : K) ≠ 0)) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (4 : K) ≠ 0)) hv_nz1) hc1) hc1) (mul_ne_zero ((by norm_num : (3 : K) ≠ 0)) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (4 : K) ≠ 0)) hv_nz1) hc1) hc1) (mul_ne_zero ((by norm_num : (3 : K) ≠ 0)) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      by b1_jp,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero ((by norm_num : (-3 : K) ≠ 0)) hc1) (mul_ne_zero ((by norm_num : (16 : K) ≠ 0)) hc2)), by b1_om, by b1_om, by b1_eq⟩⟩,
     ⟨by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev⟩,
     ⟨by b1_jp, (by b1_om), by b1_jp, by b1_jp,
      by b1_jp, ⟨by b1_om, by b1_om, by b1_om, by b1_zto, by b1_nz_goal (div_ne_zero ((by norm_num : (7 : K) ≠ 0)) ((by norm_num : (4 : K) ≠ 0)))⟩, by b1_jp,
      by b1_jp, by b1_jp, ⟨by b1_om, by b1_om, by b1_om, by b1_zto, by b1_nz_goal (div_ne_zero (mul_ne_zero ((by norm_num : (-1 : K) ≠ 0)) hc1) (mul_ne_zero ((by norm_num : (48 : K) ≠ 0)) hc2))⟩, by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-1 : K) ≠ 0)) hv_nz1) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (16 : K) ≠ 0)) hc2) hc2) hc2))⟩, by b1_jp,
      (by b1_om), by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_zto, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-17 : K) ≠ 0)) hv_nz1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero ((by norm_num : (48 : K) ≠ 0)) hc2) hc2))⟩, by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-17 : K) ≠ 0)) hv_nz1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero ((by norm_num : (48 : K) ≠ 0)) hc2) hc2))⟩, by b1_jp⟩,
     ⟨⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (3 : K) ≠ 0)) hv_nz1) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (16 : K) ≠ 0)) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (3 : K) ≠ 0)) hv_nz1) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (16 : K) ≠ 0)) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (3 : K) ≠ 0)) hv_nz1) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (16 : K) ≠ 0)) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero ((by norm_num : (-1 : K) ≠ 0)) ((by norm_num : (3 : K) ≠ 0))), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero ((by norm_num : (-1 : K) ≠ 0)) ((by norm_num : (9 : K) ≠ 0))), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero ((by norm_num : (-17 : K) ≠ 0)) hc2) (mul_ne_zero ((by norm_num : (9 : K) ≠ 0)) hc1)), by b1_om, by b1_om, by b1_eq⟩,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp⟩⟩

set_option linter.unusedVariables false in
set_option maxHeartbeats 1200000 in
private theorem c2b_mid2_R2_cond {K : Type u} [Field K] [CharZero K]
    (v₁ v₂ v₃ : ℤ) {c₁ c₂ : K}
    (hc1 : c₁ ≠ 0) (hc2 : c₂ ≠ 0)
    (hv1 : 0 ≤ v₁)
    (hv2 : v₂ = v₁)
    (hlo : 2 * v₁ + 2 < v₃)
    (hhi : v₃ < 3 * v₁ + 3)
    (hv_nz1 : ((v₁ : K) + (1 : K)) ≠ 0)
    (hv_nz2 : ((v₁ : K) - ((2 : K) * (v₃ : K)) + (1 : K)) ≠ 0) :
    B1StepStgCond ⟨.XE (.TL), .XR, .XE (.TL), .XL, .XL, .XE (.TR), .XL, .XL, .XR, .XE (.TE 0), .XE (.TR), .XL, .XE (.TR), .XL, .XL, .XL⟩ (v₁) (v₁) (v₃) c₁ c₂
      ⟨(-v₁ - 1), 0, (-v₁), 0⟩ ⟨(-v₁ + v₂ - v₃), (v₂ - v₃ + 1), (-v₁), 0⟩ ⟨(-v₃), (v₁ - v₃ + 1), (-v₁), 0⟩
      ⟨⟨4, 1, [(1 : K)]⟩, ⟨2, 1, [(((-c₁)) / ((2 : K)))]⟩, ⟨4, 0, [(((1 : K)) / (c₂))]⟩, ⟨3, 0, [(((-c₁)) / ((2 : K) * c₂))]⟩⟩
      ⟨⟨1, 0, [(((-(1 : K))) / ((3 : K)))]⟩, ⟨1, 0, [((((4 : K) * c₁)) / ((17 : K)))]⟩, ⟨1, 0, [(((3 : K)) / ((4 : K) * c₂))]⟩, ⟨1, 0, [(((-(9 : K) * c₁)) / ((17 : K) * c₂))]⟩⟩
      ⟨⟨1, 1, [(-(4 : K) * (v₁ : K) * c₁ - (4 : K) * c₁)]⟩, ⟨1, 1, [((4 : K) * (v₁ : K) * c₁ * c₁ + (4 : K) * c₁ * c₁)]⟩, ⟨1, 1, [(((-(4 : K) * c₁)) / (c₂ * c₂))]⟩, ⟨1, 1, [((((4 : K) * c₁ * c₁)) / (c₂ * c₂))]⟩⟩
      ⟨(-v₁ - 1), (v₁ - v₂), (-v₂), (2 * v₁ - 2 * v₂)⟩ ⟨(-v₁ + v₂ - v₃), (2 * v₁ - v₃ + 2), (-2 * v₁ - 1), (v₁ - v₂)⟩ ⟨(-2 * v₁ + 2 * v₂ - v₃), (-v₁ + 2 * v₂ - v₃ + 1), (-2 * v₁ + v₂), (-v₁ + v₂)⟩
      ⟨⟨1, 1, [(((-c₁)) / ((2 : K) * c₂))]⟩,
       ⟨1, 0, [((((3 : K) * c₁)) / ((17 : K) * c₂))]⟩,
       ⟨1, 2, [(((-(16 : K) * (v₁ : K) * c₁ * c₁ * c₁ - (16 : K) * c₁ * c₁ * c₁)) / (c₂ * c₂))]⟩,
       ⟨1, 1, [(((-(1 : K))) / ((3 : K)))]⟩,
       ⟨1, 1, [(((-(4 : K) * (v₁ : K) * c₁ - (4 : K) * c₁)) / (c₂))]⟩,
       ⟨1, 2, [((((3 : K) * c₁ * c₁)) / (c₂ * c₂ * c₂))]⟩,
       ⟨1, 1, [((((2 : K) * c₁ * c₁)) / (c₂ * c₂ * c₂))]⟩,
       ⟨1, 1, [(((-(36 : K) * c₁ * c₁ * c₁)) / ((17 : K) * c₂ * c₂ * c₂))]⟩,
       ⟨1, 2, [(((-(2 : K) * (v₁ : K) * c₁ * c₁ - (2 : K) * c₁ * c₁)) / ((3 : K) * c₂))]⟩,
       ⟨1, 2, [(((-(72 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (72 : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / ((17 : K) * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 2, [(((-(6 : K) * c₁ * c₁ * c₁ * c₁)) / ((17 : K) * c₂ * c₂ * c₂))]⟩,
       ⟨1, 2, [((((12 : K) * (v₁ : K) * c₁ * c₁ * c₁ + (12 : K) * c₁ * c₁ * c₁)) / ((17 : K) * c₂))]⟩,
       ⟨1, 1, [(((-(8 : K) * (v₁ : K) * c₁ * c₁ * c₁ - (8 : K) * c₁ * c₁ * c₁)) / ((17 : K) * c₂))]⟩,
       ⟨1, 3, [((((24 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (24 : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / ((17 : K) * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 1, [((c₁) / ((6 : K)))]⟩,
       ⟨1, 1, [((((2 : K) * (v₁ : K) * c₁ * c₁ + (2 : K) * c₁ * c₁)) / (c₂))]⟩,
       ⟨1, -2, [(((c₂ * c₂ * c₂)) / ((3 : K) * c₁ * c₁))]⟩,
       ⟨1, 0, [(((-(18 : K) * c₁)) / ((17 : K)))]⟩,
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
       ⟨1, 1, [(((-(4 : K) * (v₁ : K) * c₁ * c₁ - (4 : K) * c₁ * c₁)) / (c₂))]⟩,
       ⟨1, 1, [(-(4 : K) * (v₁ : K) * c₁ - (4 : K) * c₁)]⟩,
       ⟨1, 2, [((((8 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ + (16 : K) * (v₁ : K) * c₁ * c₁ * c₁ + (8 : K) * c₁ * c₁ * c₁)) / (c₂))]⟩,
       ⟨1, 2, [((((3 : K) * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂))]⟩,
       ⟨1, 2, [((((3 : K) * c₁ * c₁)) / (c₂ * c₂))]⟩,
       ⟨1, 1, [(((-(36 : K) * c₁ * c₁ * c₁)) / ((17 : K) * c₂ * c₂ * c₂))]⟩,
       ⟨1, 2, [(((-(72 : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / ((17 : K) * c₂ * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 1, [(((-(2 : K) * c₁ * c₁ * c₁)) / ((17 : K) * c₂ * c₂ * c₂))]⟩,
       ⟨1, 3, [(((-(6 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / ((17 : K) * c₂ * c₂ * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 4, [(((-(216 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (216 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / ((17 : K) * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 4, [(((-(24 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (24 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / ((17 : K) * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 4, [(((-(12 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (12 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / ((17 : K) * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 4, [(((-(216 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (216 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / ((17 : K) * c₂ * c₂ * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 4, [(((-(216 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (216 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / ((17 : K) * c₂ * c₂ * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 0, [(((-(1 : K))) / ((9 : K)))]⟩,
       ⟨1, 0, [(((-(1 : K))) / ((18 : K)))]⟩,
       ⟨1, 0, [(((-c₂)) / (c₁))]⟩,
       ⟨1, 0, [(-(9 : K))]⟩,
       ⟨1, 0, [(-(18 : K))]⟩,
       ⟨1, 0, [(((-c₁)) / (c₂))]⟩,
       ⟨⟨1, 1, [(3 : K)]⟩, ⟨1, 1, [(-(3 : K) * c₁)]⟩, ⟨1, 1, [((((36 : K) * (v₁ : K) * c₁ + (36 : K) * c₁)) / (c₂))]⟩, ⟨1, 1, [(((-(36 : K) * (v₁ : K) * c₁ * c₁ - (36 : K) * c₁ * c₁)) / (c₂))]⟩⟩,
       ⟨⟨1, 0, [(((-(1 : K))) / ((9 : K)))]⟩, ⟨1, -2, [(((c₂ * c₂)) / ((27 : K) * c₁))]⟩, ⟨1, 2, [((((3 : K) * c₁ * c₁)) / (c₂ * c₂ * c₂))]⟩, ⟨1, 0, [(((-c₁)) / (c₂))]⟩⟩,
       ⟨⟨1, 0, [(((-(1 : K))) / ((18 : K)))]⟩, ⟨1, 0, [((c₁) / ((17 : K)))]⟩, ⟨1, 1, [(((-(2 : K) * c₁)) / (c₂ * c₂))]⟩, ⟨1, 1, [((((36 : K) * c₁ * c₁)) / ((17 : K) * c₂ * c₂))]⟩⟩⟩ := by
  dsimp (config := { zeta := true, beta := true, iota := true, proj := true }) only [B1StepStgCond]
  try generalize h__d1 : ((v₁ : K) + (1 : K)) = d__1 at *
  try generalize h__d2 : ((v₁ : K) - ((2 : K) * (v₃ : K)) + (1 : K)) = d__2 at *
  refine ⟨⟨by omega, by omega, by omega, by omega, by omega, by omega,
      by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
      by omega, by omega, by omega, by omega⟩,
     ⟨by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-4 : K) ≠ 0)) hc1) hv_nz1) (hc2))⟩, by b1_jp,
      (by b1_om), by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (2 : K) ≠ 0)) hc1) hc1) (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2))⟩, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-8 : K) ≠ 0)) hv_nz1) hc1) hc1) hc1) (mul_ne_zero ((by norm_num : (17 : K) ≠ 0)) hc2))⟩, by b1_jp,
      (by b1_om), by b1_jp⟩,
     ⟨⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (24 : K) ≠ 0)) hv_nz1) hc1) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (17 : K) ≠ 0)) hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (24 : K) ≠ 0)) hv_nz1) hc1) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (17 : K) ≠ 0)) hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (24 : K) ≠ 0)) hv_nz1) hc1) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (17 : K) ≠ 0)) hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-2 : K) ≠ 0)) hv_nz1) hc1) hc1) (mul_ne_zero ((by norm_num : (3 : K) ≠ 0)) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-2 : K) ≠ 0)) hv_nz1) hc1) hc1) (mul_ne_zero ((by norm_num : (3 : K) ≠ 0)) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      by b1_jp,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-36 : K) ≠ 0)) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (17 : K) ≠ 0)) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩⟩,
     ⟨by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev⟩,
     ⟨by b1_jp, (by b1_om), by b1_jp, by b1_jp,
      by b1_jp, (by b1_om), by b1_jp,
      by b1_jp, by b1_jp, ⟨by b1_om, by b1_om, by b1_om, by b1_zto, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-2 : K) ≠ 0)) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (17 : K) ≠ 0)) hc2) hc2) hc2))⟩, by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-6 : K) ≠ 0)) hc1) hc1) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (17 : K) ≠ 0)) hc2) hc2) hc2) hc2) hc2) hc2))⟩, by b1_jp,
      (by b1_om), by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-24 : K) ≠ 0)) hv_nz1) hc1) hc1) hc1) hc1) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (17 : K) ≠ 0)) hc2) hc2) hc2) hc2) hc2) hc2) hc2))⟩, by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp⟩,
     ⟨⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (216 : K) ≠ 0)) hv_nz1) hc1) hc1) hc1) hc1) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (17 : K) ≠ 0)) hc2) hc2) hc2) hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (216 : K) ≠ 0)) hv_nz1) hc1) hc1) hc1) hc1) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (17 : K) ≠ 0)) hc2) hc2) hc2) hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (216 : K) ≠ 0)) hv_nz1) hc1) hc1) hc1) hc1) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (17 : K) ≠ 0)) hc2) hc2) hc2) hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero ((by norm_num : (-1 : K) ≠ 0)) ((by norm_num : (9 : K) ≠ 0))), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero ((by norm_num : (-1 : K) ≠ 0)) ((by norm_num : (18 : K) ≠ 0))), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero ((by norm_num : (-1 : K) ≠ 0)) hc2) (hc1)), by b1_om, by b1_om, by b1_eq⟩,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp⟩⟩

set_option linter.unusedVariables false in
set_option maxHeartbeats 1200000 in
private theorem c2b_mid2_R3_cond {K : Type u} [Field K] [CharZero K]
    (v₁ v₂ v₃ : ℤ) {c₁ c₂ : K}
    (hc1 : c₁ ≠ 0) (hc2 : c₂ ≠ 0)
    (hv1 : 0 ≤ v₁)
    (hv2 : v₂ = v₁)
    (hlo : 2 * v₁ + 2 < v₃)
    (hhi : v₃ < 3 * v₁ + 3)
    (hv_nz1 : ((v₁ : K) + (1 : K)) ≠ 0)
    (hv_nz2 : ((v₁ : K) - ((2 : K) * (v₃ : K)) + (1 : K)) ≠ 0) :
    B1StepStgCond ⟨.XE (.TL), .XR, .XE (.TL), .XL, .XL, .XE (.TR), .XL, .XL, .XL, .XE (.TE 0), .XR, .XL, .XR, .XL, .XE (.TE 0), .XL⟩ (v₁) (v₁) (v₃) c₁ c₂
      ⟨(-v₁ - 1), (v₁ - v₂), (-v₂), (2 * v₁ - 2 * v₂)⟩ ⟨(-v₁ - v₂ + v₃ - 2), (-v₁ + v₃ - 1), (-v₂), 0⟩ ⟨(-2 * v₁ + v₃ - 2), (-v₁ + v₃ - 1), (-v₁ + v₃), v₃⟩
      ⟨⟨1, 1, [(3 : K)]⟩, ⟨1, 1, [(-(3 : K) * c₁)]⟩, ⟨1, 1, [((((36 : K) * (v₁ : K) * c₁ + (36 : K) * c₁)) / (c₂))]⟩, ⟨1, 1, [(((-(36 : K) * (v₁ : K) * c₁ * c₁ - (36 : K) * c₁ * c₁)) / (c₂))]⟩⟩
      ⟨⟨1, 2, [(-(3 : K))]⟩, ⟨1, 2, [((3 : K) * c₁)]⟩, ⟨1, 1, [((((12 : K) * (v₁ : K) * c₁ + (12 : K) * c₁)) / (c₂))]⟩, ⟨1, 1, [(((-(12 : K) * (v₁ : K) * c₁ * c₁ - (12 : K) * c₁ * c₁)) / (c₂))]⟩⟩
      ⟨⟨1, 1, [(((-(3 : K))) / ((2 : K) * c₁ * ((v₁ : K) + (1 : K))))]⟩, ⟨1, 1, [(((3 : K)) / ((2 : K) * ((v₁ : K) + (1 : K))))]⟩, ⟨1, 0, [(((-(3 : K))) / ((4 : K) * c₁ * c₂ * ((v₁ : K) + (1 : K))))]⟩, ⟨1, 0, [(((3 : K)) / ((4 : K) * c₂ * ((v₁ : K) + (1 : K))))]⟩⟩
      ⟨(-v₁ - 2 * v₂ + 2 * v₃ - 3), (-2 * v₂ + 2 * v₃ - 2), (-v₁ - 2 * v₂ + 2 * v₃ - 2), (-2 * v₂ + 2 * v₃ - 2)⟩ ⟨(-v₁ + v₂ - v₃), (v₂ - v₃ + 1), (-v₁ - v₂ + v₃ - 1), (-v₂ + v₃ - 1)⟩ ⟨(-v₃), (-v₁ + 2 * v₂ - v₃ + 1), (v₁ - v₂ + 1), (v₂ + 1)⟩
      ⟨⟨1, 2, [(((-(108 : K) * (v₁ : K) * c₁ * c₁ - (108 : K) * c₁ * c₁)) / (c₂))]⟩,
       ⟨1, 3, [((((36 : K) * (v₁ : K) * c₁ * c₁ + (36 : K) * c₁ * c₁)) / (c₂))]⟩,
       ⟨1, 1, [(((-(9 : K))) / ((8 : K) * c₁ * c₂ * ((v₁ : K) + (1 : K)) * ((v₁ : K) + (1 : K))))]⟩,
       ⟨1, 3, [(-(9 : K))]⟩,
       ⟨1, 2, [(((-(54 : K))) / (c₂))]⟩,
       ⟨1, 2, [((((27 : K) * c₁)) / (c₂ * c₂))]⟩,
       ⟨1, 1, [((((27 : K) * c₁)) / (c₂ * c₂))]⟩,
       ⟨1, 1, [(((-(9 : K) * c₁ * c₁)) / (c₂ * c₂))]⟩,
       ⟨1, 5, [(((-(486 : K) * c₁)) / (c₂))]⟩,
       ⟨1, 3, [(((-(486 : K) * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂))]⟩,
       ⟨1, 4, [(((-(81 : K) * c₁ * c₁ * c₁)) / (c₂ * c₂))]⟩,
       ⟨1, 5, [((((162 : K) * c₁ * c₁)) / (c₂))]⟩,
       ⟨1, 4, [(((-(162 : K) * c₁ * c₁)) / (c₂))]⟩,
       ⟨1, 6, [((((4374 : K) * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂))]⟩,
       ⟨1, 3, [((9 : K) * c₁)]⟩,
       ⟨1, 2, [((((54 : K) * c₁)) / (c₂))]⟩,
       ⟨1, -2, [(((c₂ * c₂)) / ((27 : K) * c₁))]⟩,
       ⟨1, 0, [(((-c₁)) / ((3 : K)))]⟩,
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
       ⟨1, 2, [(((-(54 : K) * c₁)) / (c₂))]⟩,
       ⟨1, 2, [(-(54 : K))]⟩,
       ⟨1, 4, [((((2916 : K) * c₁)) / (c₂))]⟩,
       ⟨1, 2, [((((27 : K) * c₁ * c₁)) / (c₂ * c₂))]⟩,
       ⟨1, 0, [(1 : K)]⟩,
       ⟨1, 1, [(((-(9 : K) * c₁ * c₁)) / (c₂ * c₂))]⟩,
       ⟨1, 2, [(((-(243 : K) * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂))]⟩,
       ⟨1, 1, [((((18 : K) * c₁ * c₁)) / (c₂ * c₂))]⟩,
       ⟨1, 3, [((((486 : K) * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 5, [(((-(13122 : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 5, [((((26244 : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 5, [((((26244 : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 3, [(((-(1458 : K) * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂))]⟩,
       ⟨1, 3, [(((-(1458 : K) * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂))]⟩,
       ⟨1, 0, [(2 : K)]⟩,
       ⟨1, 0, [(2 : K)]⟩,
       ⟨1, -2, [(((-c₂ * c₂)) / ((9 : K) * c₁ * c₁))]⟩,
       ⟨1, 0, [(((1 : K)) / ((2 : K)))]⟩,
       ⟨1, 0, [(((1 : K)) / ((2 : K)))]⟩,
       ⟨1, 2, [(((-(9 : K) * c₁ * c₁)) / (c₂ * c₂))]⟩,
       ⟨⟨1, 3, [(((-(9 : K))) / ((2 : K)))]⟩, ⟨1, 3, [((((9 : K) * c₁)) / ((2 : K)))]⟩, ⟨1, 2, [(((-(27 : K))) / (c₂))]⟩, ⟨1, 2, [((((27 : K) * c₁)) / (c₂))]⟩⟩,
       ⟨⟨1, 0, [(2 : K)]⟩, ⟨1, 0, [(((-(2 : K) * c₁)) / ((3 : K)))]⟩, ⟨1, 2, [((((27 : K) * c₁)) / (c₂ * c₂))]⟩, ⟨1, 2, [(((-(9 : K) * c₁ * c₁)) / (c₂ * c₂))]⟩⟩,
       ⟨⟨1, 0, [(2 : K)]⟩, ⟨1, 0, [(((-(2 : K) * c₁)) / ((3 : K)))]⟩, ⟨1, -1, [(((-(3 : K))) / (c₁))]⟩, ⟨1, -1, [(1 : K)]⟩⟩⟩ := by
  dsimp (config := { zeta := true, beta := true, iota := true, proj := true }) only [B1StepStgCond]
  try generalize h__d1 : ((v₁ : K) + (1 : K)) = d__1 at *
  try generalize h__d2 : ((v₁ : K) - ((2 : K) * (v₃ : K)) + (1 : K)) = d__2 at *
  refine ⟨⟨by omega, by omega, by omega, by omega, by omega, by omega,
      by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
      by omega, by omega, by omega, by omega⟩,
     ⟨by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero ((by norm_num : (-54 : K) ≠ 0)) (hc2))⟩, by b1_jp,
      (by b1_om), by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero ((by norm_num : (27 : K) ≠ 0)) hc1) (mul_ne_zero (hc2) hc2))⟩, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-162 : K) ≠ 0)) hc1) hc1) (hc2))⟩, by b1_jp,
      (by b1_om), by b1_jp⟩,
     ⟨⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (4374 : K) ≠ 0)) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (4374 : K) ≠ 0)) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (4374 : K) ≠ 0)) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero ((by norm_num : (-486 : K) ≠ 0)) hc1) (hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero ((by norm_num : (-486 : K) ≠ 0)) hc1) (hc2)), by b1_om, by b1_om, by b1_eq⟩,
      by b1_jp,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-9 : K) ≠ 0)) hc1) hc1) (mul_ne_zero (hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩⟩,
     ⟨by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev⟩,
     ⟨by b1_jp, (by b1_om), by b1_jp, by b1_jp,
      by b1_jp, (by b1_om), by b1_jp,
      by b1_jp, by b1_jp, ⟨by b1_om, by b1_om, by b1_om, by b1_zto, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (18 : K) ≠ 0)) hc1) hc1) (mul_ne_zero (hc2) hc2))⟩, by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_zto, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-1458 : K) ≠ 0)) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2))⟩, by b1_jp,
      (by b1_om), by b1_jp⟩,
     ⟨⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (13122 : K) ≠ 0)) hc1) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (13122 : K) ≠ 0)) hc1) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (13122 : K) ≠ 0)) hc1) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (by norm_num : (2 : K) ≠ 0), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (by norm_num : (2 : K) ≠ 0), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-1 : K) ≠ 0)) hc2) hc2) (mul_ne_zero (mul_ne_zero ((by norm_num : (9 : K) ≠ 0)) hc1) hc1)), by b1_om, by b1_om, by b1_eq⟩,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp⟩⟩

set_option maxHeartbeats 1600000 in
theorem classB1_c2b_mid2_norm {K : Type u} [Field K] [CharZero K]
    {F₀ F₁ F₂ F₃ : RatFunc K} {v₁ v₂ v₃ : ℤ} {c₁ c₂ : K}
    (hc1 : c₁ ≠ 0) (hc2 : c₂ ≠ 0)
    (hF₀ : HasOrdVal F₀ 0 1) (hF₁ : HasOrdVal F₁ v₁ c₁)
    (hF₂ : HasOrdVal F₂ v₂ c₂) (hF₃ : HasOrdVal F₃ v₃ 1)
    (hv1 : 0 ≤ v₁) (hv2 : v₂ = v₁) (hlo : 2 * v₁ + 2 < v₃) (hhi : v₃ < 3 * v₁ + 3) :
    B1NormGoal F₀ F₁ F₂ F₃ := by
  rw [hv2] at hF₂
  have hv_nz1 : ((v₁ : K) + (1 : K)) ≠ 0 := by
    have heq : ((v₁ : K) + (1 : K)) = (((v₁ + (1 : ℤ)) : ℤ) : K) := by push_cast; all_goals ring
    rw [heq]; exact Int.cast_ne_zero.mpr (by omega)
  have hv_nz2 : ((v₁ : K) - ((2 : K) * (v₃ : K)) + (1 : K)) ≠ 0 := by
    have heq : ((v₁ : K) - ((2 : K) * (v₃ : K)) + (1 : K)) = (((v₁ - ((2 : ℤ) * v₃) + (1 : ℤ)) : ℤ) : K) := by push_cast; all_goals ring
    rw [heq]; exact Int.cast_ne_zero.mpr (by omega)
  have hcM0 := c2b_mid2_M0_cond v₁ v₂ v₃ hc1 hc2 hv1 hv2 hlo hhi hv_nz1 hv_nz2
  have hM0 := mkB1CurveBlockD_xtK hF₀ hF₁ hF₂ hF₃ 4 (by b1_om) (-v₁) (-v₁ - 1) 1 (by b1_om) 0 1
    (C_k := (((1 : K)) / (c₂))) (A_k := (1 : K)) (div_ne_zero ((by norm_num : (1 : K) ≠ 0)) (hc2)) (by norm_num : (1 : K) ≠ 0) (.XE (.TE 0)) (.XL) hcM0.1 hcM0.2.1
    0 0 _ _ (by b1_om) (by b1_om) hcM0.2.2.1 hcM0.2.2.2
  have hcM1 := c2b_mid2_M1_cond v₁ v₂ v₃ hc1 hc2 hv1 hv2 hlo hhi hv_nz1 hv_nz2
  have hM1 := mkB1CurveBlockD_xtK hF₀ hF₁ hF₂ hF₃ 4 (by b1_om) (-v₁) (-v₁ - 1) 1 (by b1_om) 0 1
    (C_k := (((2 : K)) / (c₂))) (A_k := (1 : K)) (div_ne_zero ((by norm_num : (2 : K) ≠ 0)) (hc2)) (by norm_num : (1 : K) ≠ 0) (.XE (.TE 0)) (.XL) hcM1.1 hcM1.2.1
    0 0 _ _ (by b1_om) (by b1_om) hcM1.2.2.1 hcM1.2.2.2
  have hcM2 := c2b_mid2_M2_cond v₁ v₂ v₃ hc1 hc2 hv1 hv2 hlo hhi hv_nz1 hv_nz2
  have hM2 := mkB1CurveBlockD_xtK hF₀ hF₁ hF₂ hF₃ 4 (by b1_om) (-v₁) (-v₁ - 1) 1 (by b1_om) 0 1
    (C_k := (((1 : K)) / (c₂))) (A_k := (2 : K)) (div_ne_zero ((by norm_num : (1 : K) ≠ 0)) (hc2)) (by norm_num : (2 : K) ≠ 0) (.XE (.TE 0)) (.XL) hcM2.1 hcM2.2.1
    0 0 _ _ (by b1_om) (by b1_om) hcM2.2.2.1 hcM2.2.2.2
  have hcM3 := c2b_mid2_M3_cond v₁ v₂ v₃ hc1 hc2 hv1 hv2 hlo hhi hv_nz1 hv_nz2
  have hM3 := mkB1CurveBlockD_xtK hF₀ hF₁ hF₂ hF₃ 4 (by b1_om) (-v₁) (-v₁ - 1) 1 (by b1_om) 0 1
    (C_k := (((3 : K)) / (c₂))) (A_k := (1 : K)) (div_ne_zero ((by norm_num : (3 : K) ≠ 0)) (hc2)) (by norm_num : (1 : K) ≠ 0) (.XE (.TE 0)) (.XL) hcM3.1 hcM3.2.1
    0 0 _ _ (by b1_om) (by b1_om) hcM3.2.2.1 hcM3.2.2.2
  have hcM4 := c2b_mid2_M4_cond v₁ v₂ v₃ hc1 hc2 hv1 hv2 hlo hhi hv_nz1 hv_nz2
  have hM4 := mkB1CurveBlockD_xtK hF₀ hF₁ hF₂ hF₃ 4 (by b1_om) (-v₁) (-v₁ - 1) 1 (by b1_om) 0 1
    (C_k := (((1 : K)) / (c₂))) (A_k := (3 : K)) (div_ne_zero ((by norm_num : (1 : K) ≠ 0)) (hc2)) (by norm_num : (3 : K) ≠ 0) (.XE (.TE 0)) (.XL) hcM4.1 hcM4.2.1
    0 0 _ _ (by b1_om) (by b1_om) hcM4.2.2.1 hcM4.2.2.2
  have hcM5 := c2b_mid2_M5_cond v₁ v₂ v₃ hc1 hc2 hv1 hv2 hlo hhi hv_nz1 hv_nz2
  have hM5 := mkB1CurveBlockD_xtK hF₀ hF₁ hF₂ hF₃ 4 (by b1_om) 1 0 1 (by b1_om) 0 1
    (C_k := (((2 : K)) / (c₂))) (A_k := (3 : K)) (div_ne_zero ((by norm_num : (2 : K) ≠ 0)) (hc2)) (by norm_num : (3 : K) ≠ 0) (.XL) (.XL) hcM5.1 hcM5.2.1
    (v₁ + 1) (v₁ + 1) _ _ (by b1_om) (by b1_om) hcM5.2.2.1 hcM5.2.2.2
  have hL0 := b1_step_ord_xt_staged hF₀ hF₁ hF₂ hF₃ hM0.2.2 hM1.2.2 hM2.2.2 _ _ _ _ _ (c2b_mid2_L0_cond v₁ v₂ v₃ hc1 hc2 hv1 hv2 hlo hhi hv_nz1 hv_nz2)
  have hL1 := b1_step_ord_xt_staged hF₀ hF₁ hF₂ hF₃ hL0.2.1 hM3.2.2 hM4.2.2 _ _ _ _ _ (c2b_mid2_L1_cond v₁ v₂ v₃ hc1 hc2 hv1 hv2 hlo hhi hv_nz1 hv_nz2)
  have hL2 := b1_step_ord_xt_staged hF₀ hF₁ hF₂ hF₃ hL0.2.2.1 hL1.2.2.1 hM5.2.2 _ _ _ _ _ (c2b_mid2_L2_cond v₁ v₂ v₃ hc1 hc2 hv1 hv2 hlo hhi hv_nz1 hv_nz2)
  have hL3 := b1_step_ord_xt_staged hF₀ hF₁ hF₂ hF₃ hL0.2.2.2 hL1.2.2.2 hL2.2.2.2 _ _ _ _ _ (c2b_mid2_L3_cond v₁ v₂ v₃ hc1 hc2 hv1 hv2 hlo hhi hv_nz1 hv_nz2)
  have hR0 := b1_step_ord_xt_staged hF₀ hF₁ hF₂ hF₃ hM2.2.2 hM4.2.2 hM5.2.2 _ _ _ _ _ (c2b_mid2_R0_cond v₁ v₂ v₃ hc1 hc2 hv1 hv2 hlo hhi hv_nz1 hv_nz2)
  have hR1 := b1_step_ord_xt_staged hF₀ hF₁ hF₂ hF₃ hM1.2.2 hM3.2.2 hR0.2.2.2 _ _ _ _ _ (c2b_mid2_R1_cond v₁ v₂ v₃ hc1 hc2 hv1 hv2 hlo hhi hv_nz1 hv_nz2)
  have hR2 := b1_step_ord_xt_staged hF₀ hF₁ hF₂ hF₃ hM0.2.2 hR1.2.2.1 hR0.2.2.1 _ _ _ _ _ (c2b_mid2_R2_cond v₁ v₂ v₃ hc1 hc2 hv1 hv2 hlo hhi hv_nz1 hv_nz2)
  have hR3 := b1_step_ord_xt_staged hF₀ hF₁ hF₂ hF₃ hR2.2.1 hR1.2.1 hR0.2.1 _ _ _ _ _ (c2b_mid2_R3_cond v₁ v₂ v₃ hc1 hc2 hv1 hv2 hlo hhi hv_nz1 hv_nz2)
  refine finish_xt_chamber ⟨hM0.1, hM0.2.1⟩ ⟨hM1.1, hM1.2.1⟩ ⟨hM2.1, hM2.2.1⟩
    ⟨hM3.1, hM3.2.1⟩ ⟨hM4.1, hM4.2.1⟩ ⟨hM5.1, hM5.2.1⟩
    hL0.1 hL1.1 hL2.1 hL3.1 hR0.1 hR1.1 hR2.1 hR3.1 2 0 1 ?_
  simp only [leftPath, rightPath, step₁₂₃, step₁₂₄, step₁₃₄, step₂₃₄, onTriple, readTriple,
    Function.update_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Fin.isValue, Fin.reduceEq, ↓reduceIte]
  exact pgl2_of_ord_neK hL3.2.1 hR3.2.2.2 0 1 (by dsimp; omega)

set_option linter.unusedVariables false in
private theorem c2b_eq3_M0_cond {K : Type u} [Field K] [CharZero K]
    (v₁ v₂ v₃ : ℤ) {c₁ c₂ : K}
    (hc1 : c₁ ≠ 0) (hc2 : c₂ ≠ 0)
    (hv1 : 0 ≤ v₁)
    (hv2 : v₂ = v₁)
    (hv3 : v₃ = 3 * v₁ + 3)
    (hv_nz1 : ((v₁ : K) + (1 : K)) ≠ 0) :
    XTCondQ (.XE (.TE 0)) 0 ((v₁) * 1 + (-v₁)) ⟨4, 0, [1]⟩ ⟨4, 0, [c₂ * ((((1 : K)) / (c₂)))]⟩ ∧
    XTCondQ (.XL) (match (.XE (.TE 0) : XTMode) with | .XL => 0 | .XR => (v₁) * 1 + (-v₁) | .XE _ => 0) ((3 * v₁ + 3) * 1 + (-v₁ - 1))
      (xtAddJ (.XE (.TE 0)) ⟨4, 0, [1]⟩ ⟨4, 0, [c₂ * ((((1 : K)) / (c₂)))]⟩) ⟨4, 1, [(1 : K)]⟩ ∧
    JPDivOK ⟨4, 0, [-(c₁ * ((((1 : K)) / (c₂))))]⟩ (xtAddJ (.XL) (xtAddJ (.XE (.TE 0)) ⟨4, 0, [1]⟩ ⟨4, 0, [c₂ * ((((1 : K)) / (c₂)))]⟩) ⟨4, 1, [(1 : K)]⟩) ⟨3, 0, [(((-c₁)) / ((2 : K) * c₂))]⟩ ∧
    JPDivOK (jpMul ⟨4, 1, [(1 : K)]⟩ ⟨3, 0, [(((-c₁)) / ((2 : K) * c₂))]⟩) ⟨4, 0, [(((1 : K)) / (c₂))]⟩ ⟨2, 1, [(((-c₁)) / ((2 : K)))]⟩ := by
  try generalize h__d1 : ((v₁ : K) + (1 : K)) = d__1 at *
  refine ⟨⟨by b1_om, by b1_om, by b1_om, by b1_zto, by b1_nz_goal (by norm_num : (2 : K) ≠ 0)⟩, (by b1_om),
    ⟨by b1_om, by b1_nz_goal (by norm_num : (2 : K) ≠ 0), by b1_om, by b1_om, by b1_eq⟩,
    ⟨by b1_om, by b1_nz_goal (div_ne_zero ((by norm_num : (1 : K) ≠ 0)) (hc2)), by b1_om, by b1_om, by b1_eq⟩⟩

set_option linter.unusedVariables false in
private theorem c2b_eq3_M1_cond {K : Type u} [Field K] [CharZero K]
    (v₁ v₂ v₃ : ℤ) {c₁ c₂ : K}
    (hc1 : c₁ ≠ 0) (hc2 : c₂ ≠ 0)
    (hv1 : 0 ≤ v₁)
    (hv2 : v₂ = v₁)
    (hv3 : v₃ = 3 * v₁ + 3)
    (hv_nz1 : ((v₁ : K) + (1 : K)) ≠ 0) :
    XTCondQ (.XE (.TE 0)) 0 ((v₁) * 1 + (-v₁)) ⟨4, 0, [1]⟩ ⟨4, 0, [c₂ * ((((2 : K)) / (c₂)))]⟩ ∧
    XTCondQ (.XL) (match (.XE (.TE 0) : XTMode) with | .XL => 0 | .XR => (v₁) * 1 + (-v₁) | .XE _ => 0) ((3 * v₁ + 3) * 1 + (-v₁ - 1))
      (xtAddJ (.XE (.TE 0)) ⟨4, 0, [1]⟩ ⟨4, 0, [c₂ * ((((2 : K)) / (c₂)))]⟩) ⟨4, 1, [(1 : K)]⟩ ∧
    JPDivOK ⟨4, 0, [-(c₁ * ((((2 : K)) / (c₂))))]⟩ (xtAddJ (.XL) (xtAddJ (.XE (.TE 0)) ⟨4, 0, [1]⟩ ⟨4, 0, [c₂ * ((((2 : K)) / (c₂)))]⟩) ⟨4, 1, [(1 : K)]⟩) ⟨3, 0, [(((-(2 : K) * c₁)) / ((3 : K) * c₂))]⟩ ∧
    JPDivOK (jpMul ⟨4, 1, [(1 : K)]⟩ ⟨3, 0, [(((-(2 : K) * c₁)) / ((3 : K) * c₂))]⟩) ⟨4, 0, [(((2 : K)) / (c₂))]⟩ ⟨3, 1, [(((-c₁)) / ((3 : K)))]⟩ := by
  try generalize h__d1 : ((v₁ : K) + (1 : K)) = d__1 at *
  refine ⟨⟨by b1_om, by b1_om, by b1_om, by b1_zto, by b1_nz_goal (by norm_num : (3 : K) ≠ 0)⟩, (by b1_om),
    ⟨by b1_om, by b1_nz_goal (by norm_num : (3 : K) ≠ 0), by b1_om, by b1_om, by b1_eq⟩,
    ⟨by b1_om, by b1_nz_goal (div_ne_zero ((by norm_num : (2 : K) ≠ 0)) (hc2)), by b1_om, by b1_om, by b1_eq⟩⟩

set_option linter.unusedVariables false in
private theorem c2b_eq3_M2_cond {K : Type u} [Field K] [CharZero K]
    (v₁ v₂ v₃ : ℤ) {c₁ c₂ : K}
    (hc1 : c₁ ≠ 0) (hc2 : c₂ ≠ 0)
    (hv1 : 0 ≤ v₁)
    (hv2 : v₂ = v₁)
    (hv3 : v₃ = 3 * v₁ + 3)
    (hv_nz1 : ((v₁ : K) + (1 : K)) ≠ 0) :
    XTCondQ (.XE (.TE 0)) 0 ((v₁) * 1 + (-v₁)) ⟨4, 0, [1]⟩ ⟨4, 0, [c₂ * ((((1 : K)) / (c₂)))]⟩ ∧
    XTCondQ (.XL) (match (.XE (.TE 0) : XTMode) with | .XL => 0 | .XR => (v₁) * 1 + (-v₁) | .XE _ => 0) ((3 * v₁ + 3) * 1 + (-v₁ - 1))
      (xtAddJ (.XE (.TE 0)) ⟨4, 0, [1]⟩ ⟨4, 0, [c₂ * ((((1 : K)) / (c₂)))]⟩) ⟨4, 1, [(2 : K)]⟩ ∧
    JPDivOK ⟨4, 0, [-(c₁ * ((((1 : K)) / (c₂))))]⟩ (xtAddJ (.XL) (xtAddJ (.XE (.TE 0)) ⟨4, 0, [1]⟩ ⟨4, 0, [c₂ * ((((1 : K)) / (c₂)))]⟩) ⟨4, 1, [(2 : K)]⟩) ⟨3, 0, [(((-c₁)) / ((2 : K) * c₂))]⟩ ∧
    JPDivOK (jpMul ⟨4, 1, [(2 : K)]⟩ ⟨3, 0, [(((-c₁)) / ((2 : K) * c₂))]⟩) ⟨4, 0, [(((1 : K)) / (c₂))]⟩ ⟨3, 1, [(-c₁)]⟩ := by
  try generalize h__d1 : ((v₁ : K) + (1 : K)) = d__1 at *
  refine ⟨⟨by b1_om, by b1_om, by b1_om, by b1_zto, by b1_nz_goal (by norm_num : (2 : K) ≠ 0)⟩, (by b1_om),
    ⟨by b1_om, by b1_nz_goal (by norm_num : (2 : K) ≠ 0), by b1_om, by b1_om, by b1_eq⟩,
    ⟨by b1_om, by b1_nz_goal (div_ne_zero ((by norm_num : (1 : K) ≠ 0)) (hc2)), by b1_om, by b1_om, by b1_eq⟩⟩

set_option linter.unusedVariables false in
private theorem c2b_eq3_M3_cond {K : Type u} [Field K] [CharZero K]
    (v₁ v₂ v₃ : ℤ) {c₁ c₂ : K}
    (hc1 : c₁ ≠ 0) (hc2 : c₂ ≠ 0)
    (hv1 : 0 ≤ v₁)
    (hv2 : v₂ = v₁)
    (hv3 : v₃ = 3 * v₁ + 3)
    (hv_nz1 : ((v₁ : K) + (1 : K)) ≠ 0) :
    XTCondQ (.XE (.TE 0)) 0 ((v₁) * 1 + (-v₁)) ⟨4, 0, [1]⟩ ⟨4, 0, [c₂ * ((((3 : K)) / (c₂)))]⟩ ∧
    XTCondQ (.XL) (match (.XE (.TE 0) : XTMode) with | .XL => 0 | .XR => (v₁) * 1 + (-v₁) | .XE _ => 0) ((3 * v₁ + 3) * 1 + (-v₁ - 1))
      (xtAddJ (.XE (.TE 0)) ⟨4, 0, [1]⟩ ⟨4, 0, [c₂ * ((((3 : K)) / (c₂)))]⟩) ⟨4, 1, [(1 : K)]⟩ ∧
    JPDivOK ⟨4, 0, [-(c₁ * ((((3 : K)) / (c₂))))]⟩ (xtAddJ (.XL) (xtAddJ (.XE (.TE 0)) ⟨4, 0, [1]⟩ ⟨4, 0, [c₂ * ((((3 : K)) / (c₂)))]⟩) ⟨4, 1, [(1 : K)]⟩) ⟨2, 0, [(((-(3 : K) * c₁)) / ((4 : K) * c₂))]⟩ ∧
    JPDivOK (jpMul ⟨4, 1, [(1 : K)]⟩ ⟨2, 0, [(((-(3 : K) * c₁)) / ((4 : K) * c₂))]⟩) ⟨4, 0, [(((3 : K)) / (c₂))]⟩ ⟨2, 1, [(((-c₁)) / ((4 : K)))]⟩ := by
  try generalize h__d1 : ((v₁ : K) + (1 : K)) = d__1 at *
  refine ⟨⟨by b1_om, by b1_om, by b1_om, by b1_zto, by b1_nz_goal (by norm_num : (4 : K) ≠ 0)⟩, (by b1_om),
    ⟨by b1_om, by b1_nz_goal (by norm_num : (4 : K) ≠ 0), by b1_om, by b1_om, by b1_eq⟩,
    ⟨by b1_om, by b1_nz_goal (div_ne_zero ((by norm_num : (3 : K) ≠ 0)) (hc2)), by b1_om, by b1_om, by b1_eq⟩⟩

set_option linter.unusedVariables false in
private theorem c2b_eq3_M4_cond {K : Type u} [Field K] [CharZero K]
    (v₁ v₂ v₃ : ℤ) {c₁ c₂ : K}
    (hc1 : c₁ ≠ 0) (hc2 : c₂ ≠ 0)
    (hv1 : 0 ≤ v₁)
    (hv2 : v₂ = v₁)
    (hv3 : v₃ = 3 * v₁ + 3)
    (hv_nz1 : ((v₁ : K) + (1 : K)) ≠ 0) :
    XTCondQ (.XE (.TE 0)) 0 ((v₁) * 1 + (-v₁)) ⟨4, 0, [1]⟩ ⟨4, 0, [c₂ * ((((1 : K)) / (c₂)))]⟩ ∧
    XTCondQ (.XL) (match (.XE (.TE 0) : XTMode) with | .XL => 0 | .XR => (v₁) * 1 + (-v₁) | .XE _ => 0) ((3 * v₁ + 3) * 1 + (-v₁ - 1))
      (xtAddJ (.XE (.TE 0)) ⟨4, 0, [1]⟩ ⟨4, 0, [c₂ * ((((1 : K)) / (c₂)))]⟩) ⟨4, 1, [(3 : K)]⟩ ∧
    JPDivOK ⟨4, 0, [-(c₁ * ((((1 : K)) / (c₂))))]⟩ (xtAddJ (.XL) (xtAddJ (.XE (.TE 0)) ⟨4, 0, [1]⟩ ⟨4, 0, [c₂ * ((((1 : K)) / (c₂)))]⟩) ⟨4, 1, [(3 : K)]⟩) ⟨2, 0, [(((-c₁)) / ((2 : K) * c₂))]⟩ ∧
    JPDivOK (jpMul ⟨4, 1, [(3 : K)]⟩ ⟨2, 0, [(((-c₁)) / ((2 : K) * c₂))]⟩) ⟨4, 0, [(((1 : K)) / (c₂))]⟩ ⟨2, 1, [(((-(3 : K) * c₁)) / ((2 : K)))]⟩ := by
  try generalize h__d1 : ((v₁ : K) + (1 : K)) = d__1 at *
  refine ⟨⟨by b1_om, by b1_om, by b1_om, by b1_zto, by b1_nz_goal (by norm_num : (2 : K) ≠ 0)⟩, (by b1_om),
    ⟨by b1_om, by b1_nz_goal (by norm_num : (2 : K) ≠ 0), by b1_om, by b1_om, by b1_eq⟩,
    ⟨by b1_om, by b1_nz_goal (div_ne_zero ((by norm_num : (1 : K) ≠ 0)) (hc2)), by b1_om, by b1_om, by b1_eq⟩⟩

set_option linter.unusedVariables false in
private theorem c2b_eq3_M5_cond {K : Type u} [Field K] [CharZero K]
    (v₁ v₂ v₃ : ℤ) {c₁ c₂ : K}
    (hc1 : c₁ ≠ 0) (hc2 : c₂ ≠ 0)
    (hv1 : 0 ≤ v₁)
    (hv2 : v₂ = v₁)
    (hv3 : v₃ = 3 * v₁ + 3)
    (hv_nz1 : ((v₁ : K) + (1 : K)) ≠ 0) :
    XTCondQ (.XL) 0 ((v₁) * 1 + 1) ⟨4, 0, [1]⟩ ⟨4, 0, [c₂ * ((((2 : K)) / (c₂)))]⟩ ∧
    XTCondQ (.XL) (match (.XL : XTMode) with | .XL => 0 | .XR => (v₁) * 1 + 1 | .XE _ => 0) ((3 * v₁ + 3) * 1 + 0)
      (xtAddJ (.XL) ⟨4, 0, [1]⟩ ⟨4, 0, [c₂ * ((((2 : K)) / (c₂)))]⟩) ⟨4, 1, [(3 : K)]⟩ ∧
    JPDivOK ⟨4, 0, [-(c₁ * ((((2 : K)) / (c₂))))]⟩ (xtAddJ (.XL) (xtAddJ (.XL) ⟨4, 0, [1]⟩ ⟨4, 0, [c₂ * ((((2 : K)) / (c₂)))]⟩) ⟨4, 1, [(3 : K)]⟩) ⟨2, 0, [(((-(2 : K) * c₁)) / (c₂))]⟩ ∧
    JPDivOK (jpMul ⟨4, 1, [(3 : K)]⟩ ⟨2, 0, [(((-(2 : K) * c₁)) / (c₂))]⟩) ⟨4, 0, [(((2 : K)) / (c₂))]⟩ ⟨2, 1, [(-(3 : K) * c₁)]⟩ := by
  try generalize h__d1 : ((v₁ : K) + (1 : K)) = d__1 at *
  refine ⟨(by b1_om), (by b1_om),
    ⟨by b1_om, by b1_nz_goal (by norm_num : (1 : K) ≠ 0), by b1_om, by b1_om, by b1_eq⟩,
    ⟨by b1_om, by b1_nz_goal (div_ne_zero ((by norm_num : (2 : K) ≠ 0)) (hc2)), by b1_om, by b1_om, by b1_eq⟩⟩

set_option linter.unusedVariables false in
set_option maxHeartbeats 1200000 in
private theorem c2b_eq3_L0_cond {K : Type u} [Field K] [CharZero K]
    (v₁ v₂ v₃ : ℤ) {c₁ c₂ : K}
    (hc1 : c₁ ≠ 0) (hc2 : c₂ ≠ 0)
    (hv1 : 0 ≤ v₁)
    (hv2 : v₂ = v₁)
    (hv3 : v₃ = 3 * v₁ + 3)
    (hv_nz1 : ((v₁ : K) + (1 : K)) ≠ 0) :
    B1StepStgCond ⟨.XE (.TL), .XR, .XE (.TL), .XL, .XL, .XE (.TR), .XL, .XL, .XR, .XE (.TE 0), .XE (.TE 1), .XL, .XR, .XL, .XL, .XL⟩ (v₁) (v₁) (3 * v₁ + 3) c₁ c₂
      ⟨(-v₁ - 1), 0, (-v₁), 0⟩ ⟨(-v₁ - 1), 0, (-v₁), 0⟩ ⟨(-v₁ - 1), 0, (-v₁), 0⟩
      ⟨⟨4, 1, [(1 : K)]⟩, ⟨2, 1, [(((-c₁)) / ((2 : K)))]⟩, ⟨4, 0, [(((1 : K)) / (c₂))]⟩, ⟨3, 0, [(((-c₁)) / ((2 : K) * c₂))]⟩⟩
      ⟨⟨4, 1, [(1 : K)]⟩, ⟨3, 1, [(((-c₁)) / ((3 : K)))]⟩, ⟨4, 0, [(((2 : K)) / (c₂))]⟩, ⟨3, 0, [(((-(2 : K) * c₁)) / ((3 : K) * c₂))]⟩⟩
      ⟨⟨4, 1, [(2 : K)]⟩, ⟨3, 1, [(-c₁)]⟩, ⟨4, 0, [(((1 : K)) / (c₂))]⟩, ⟨3, 0, [(((-c₁)) / ((2 : K) * c₂))]⟩⟩
      ⟨(-2 * v₂ + v₃ - 2), (v₁ - 2 * v₂ + v₃ - 1), (-2 * v₂ + v₃ - 1), (v₁ - 2 * v₂ + v₃ - 1)⟩ ⟨(-2 * v₁ + 2 * v₂ - v₃), (v₁ + v₂ - v₃ + 2), (-2 * v₁ - 1), (v₁ - v₂)⟩ ⟨(-2 * v₁ + 2 * v₂ - v₃), (-v₁ + 2 * v₂ - v₃ + 1), (-2 * v₁ + v₂), (-v₁ + v₂)⟩
      ⟨⟨3, 1, [(((-c₁)) / ((2 : K) * c₂))]⟩,
       ⟨3, 1, [(((-(2 : K) * c₁)) / ((3 : K) * c₂))]⟩,
       ⟨3, 1, [(((-c₁)) / (c₂))]⟩,
       ⟨2, 2, [(1 : K)]⟩,
       ⟨2, 1, [(((2 : K)) / (c₂)), (((-(2 : K) * c₁)) / (c₂))]⟩,
       ⟨3, 1, [(((-c₁)) / (c₂ * c₂))]⟩,
       ⟨3, 0, [(((-c₁)) / ((2 : K) * c₂ * c₂)), (((c₁ * c₁)) / ((2 : K) * c₂ * c₂))]⟩,
       ⟨3, 0, [(((c₁ * c₁)) / ((3 : K) * c₂ * c₂))]⟩,
       ⟨3, 3, [(((-c₁)) / (c₂))]⟩,
       ⟨2, 1, [(((-c₁ * c₁ * c₁)) / ((3 : K) * c₂ * c₂ * c₂))]⟩,
       ⟨2, 2, [(((-c₁ * c₁ * c₁)) / ((6 : K) * c₂ * c₂))]⟩,
       ⟨3, 3, [((((2 : K) * c₁ * c₁)) / ((3 : K) * c₂))]⟩,
       ⟨3, 2, [(((-c₁ * c₁)) / ((3 : K) * c₂)), (((-c₁ * c₁ * c₁)) / ((3 : K) * c₂))]⟩,
       ⟨3, 3, [(((-c₁ * c₁ * c₁)) / ((3 : K) * c₂ * c₂ * c₂))]⟩,
       ⟨2, 2, [(((-c₁)) / ((2 : K)))]⟩,
       ⟨2, 1, [(((-c₁)) / (c₂))]⟩,
       ⟨3, -1, [(((-c₂ * c₂)) / (c₁)), (-c₂ * c₂)]⟩,
       ⟨3, 0, [(((-(2 : K) * c₁)) / ((3 : K)))]⟩,
       ⟨2, 0, [(1 : K), (-c₁)]⟩,
       ⟨3, 0, [(1 : K), c₁]⟩,
       ⟨3, 0, [(1 : K), (-c₁)]⟩,
       ⟨2, 0, [c₁, (-(v₁ : K) * c₁ * c₁)]⟩,
       ⟨1, 0, [c₂]⟩,
       ⟨1, 0, [(1 : K)]⟩,
       ⟨3, 0, [c₁, ((v₁ : K) * c₁ * c₁), ((((v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ - (v₁ : K) * c₁ * c₁ * c₁)) / ((2 : K)))]⟩,
       ⟨3, 0, [c₂, ((v₁ : K) * c₁ * c₂), ((((v₁ : K) * (v₁ : K) * c₁ * c₁ * c₂ - (v₁ : K) * c₁ * c₁ * c₂)) / ((2 : K)))]⟩,
       ⟨1, 0, [(1 : K)]⟩,
       ⟨3, 0, [c₁, (-(v₁ : K) * c₁ * c₁), ((((v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ - (v₁ : K) * c₁ * c₁ * c₁)) / ((2 : K)))]⟩,
       ⟨3, 0, [c₂, (-(v₁ : K) * c₁ * c₂), ((((v₁ : K) * (v₁ : K) * c₁ * c₁ * c₂ - (v₁ : K) * c₁ * c₁ * c₂)) / ((2 : K)))]⟩,
       ⟨2, 0, [(1 : K), (-(3 : K) * (v₁ : K) * c₁ - (3 : K) * c₁)]⟩,
       ⟨2, 1, [((((2 : K) * c₁)) / (c₂)), (((-(2 : K) * (v₁ : K) * c₁ * c₁ - (2 : K) * c₁ * c₁)) / (c₂))]⟩,
       ⟨1, 1, [(2 : K)]⟩,
       ⟨1, 2, [((((2 : K) * c₁)) / (c₂))]⟩,
       ⟨3, 1, [(((-c₁ * c₁)) / (c₂ * c₂)), (((-(v₁ : K) * c₁ * c₁ * c₁)) / (c₂ * c₂)), (((-(v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ + (v₁ : K) * c₁ * c₁ * c₁ * c₁)) / ((2 : K) * c₂ * c₂))]⟩,
       ⟨3, 1, [(((-c₁)) / (c₂)), (((-(v₁ : K) * c₁ * c₁)) / (c₂)), (((-(v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ + (v₁ : K) * c₁ * c₁ * c₁)) / ((2 : K) * c₂))]⟩,
       ⟨2, 0, [(((c₁ * c₁)) / ((3 : K) * c₂ * c₂)), (((-(v₁ : K) * c₁ * c₁ * c₁ - c₁ * c₁ * c₁)) / (c₂ * c₂))]⟩,
       ⟨3, 0, [(((-c₁ * c₁ * c₁)) / ((6 : K) * c₂ * c₂ * c₂)), ((((v₁ : K) * c₁ * c₁ * c₁ * c₁ + c₁ * c₁ * c₁ * c₁)) / ((6 : K) * c₂ * c₂ * c₂)), (((-(v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / ((12 : K) * c₂ * c₂ * c₂))]⟩,
       ⟨3, 0, [(((-c₁ * c₁)) / ((6 : K) * c₂ * c₂)), ((((v₁ : K) * c₁ * c₁ * c₁ + c₁ * c₁ * c₁)) / ((2 : K) * c₂ * c₂)), (((-(v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ - (v₁ : K) * c₁ * c₁ * c₁ * c₁)) / ((4 : K) * c₂ * c₂))]⟩,
       ⟨2, 2, [(((-(v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - c₁ * c₁ * c₁ * c₁ * c₁)) / ((3 : K) * c₂ * c₂ * c₂ * c₂)), (((-(v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / ((6 : K) * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨2, 2, [(((c₁ * c₁ * c₁ * c₁ * c₁)) / ((3 : K) * c₂ * c₂ * c₂ * c₂ * c₂)), (((-(2 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (3 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / ((3 : K) * c₂ * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨2, 3, [((((2 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (2 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / ((3 : K) * c₂ * c₂ * c₂ * c₂ * c₂)), (((-(v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (3 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (2 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / ((3 : K) * c₂ * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨2, 3, [((((v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / ((3 : K) * c₂ * c₂ * c₂ * c₂ * c₂)), ((((v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / ((6 : K) * c₂ * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 2, [(((c₁ * c₁ * c₁ * c₁)) / ((3 : K) * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 2, [(((c₁ * c₁ * c₁ * c₁)) / ((3 : K) * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨2, 1, [(-(2 : K) * (v₁ : K) * c₁ - (2 : K) * c₁), (-(3 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ - (7 : K) * (v₁ : K) * c₁ * c₁ - (4 : K) * c₁ * c₁)]⟩,
       ⟨2, 1, [(-(v₁ : K) * c₁ - c₁), (((-(5 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ - (11 : K) * (v₁ : K) * c₁ * c₁ - (6 : K) * c₁ * c₁)) / ((2 : K)))]⟩,
       ⟨1, 0, [(((-c₂)) / (c₁))]⟩,
       ⟨2, -1, [(((-(1 : K))) / ((2 : K) * c₁ * ((v₁ : K) + (1 : K)))), ((((3 : K) * (v₁ : K) + (4 : K))) / ((4 : K) * ((v₁ : K) + (1 : K))))]⟩,
       ⟨2, -1, [(((-(1 : K))) / (c₁ * ((v₁ : K) + (1 : K)))), ((((5 : K) * (v₁ : K) + (6 : K))) / ((2 : K) * ((v₁ : K) + (1 : K))))]⟩,
       ⟨1, 0, [(((-c₁)) / (c₂))]⟩,
       ⟨⟨2, 1, [(((-(1 : K))) / ((2 : K) * c₁ * ((v₁ : K) + (1 : K)))), ((((3 : K) * (v₁ : K) + (4 : K))) / ((4 : K) * ((v₁ : K) + (1 : K))))]⟩, ⟨2, 1, [(((1 : K)) / ((2 : K) * ((v₁ : K) + (1 : K)))), (((-(5 : K) * (v₁ : K) * c₁ - (6 : K) * c₁)) / ((4 : K) * ((v₁ : K) + (1 : K))))]⟩, ⟨2, 0, [(((-(1 : K))) / (c₁ * c₂ * ((v₁ : K) + (1 : K)))), ((((3 : K) * (v₁ : K) + (6 : K))) / ((2 : K) * c₂ * ((v₁ : K) + (1 : K))))]⟩, ⟨2, 0, [(((1 : K)) / (c₂ * ((v₁ : K) + (1 : K)))), (((-(5 : K) * (v₁ : K) * c₁ - (6 : K) * c₁)) / ((2 : K) * c₂ * ((v₁ : K) + (1 : K))))]⟩⟩,
       ⟨⟨1, 1, [(-(2 : K) * (v₁ : K) * c₁ - (2 : K) * c₁)]⟩, ⟨1, 0, [(-(2 : K) * (v₁ : K) * c₁ * c₂ - (2 : K) * c₁ * c₂)]⟩, ⟨1, 1, [(((-c₁)) / (c₂ * c₂))]⟩, ⟨1, 0, [(((-c₁)) / (c₂))]⟩⟩,
       ⟨⟨1, 1, [(-(v₁ : K) * c₁ - c₁)]⟩, ⟨1, 1, [((((2 : K) * (v₁ : K) * c₁ * c₁ + (2 : K) * c₁ * c₁)) / ((3 : K)))]⟩, ⟨1, 0, [(((1 : K)) / ((2 : K) * c₂))]⟩, ⟨1, 0, [(((-c₁)) / ((3 : K) * c₂))]⟩⟩⟩ := by
  dsimp (config := { zeta := true, beta := true, iota := true, proj := true }) only [B1StepStgCond]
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
     ⟨⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-1 : K) ≠ 0)) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (3 : K) ≠ 0)) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-1 : K) ≠ 0)) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (3 : K) ≠ 0)) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-1 : K) ≠ 0)) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (3 : K) ≠ 0)) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero ((by norm_num : (-1 : K) ≠ 0)) hc1) (hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero ((by norm_num : (-1 : K) ≠ 0)) hc1) (hc2)), by b1_om, by b1_om, by b1_eq⟩,
      by b1_jp,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (hc1) hc1) (mul_ne_zero (mul_ne_zero ((by norm_num : (3 : K) ≠ 0)) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩⟩,
     ⟨by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev⟩,
     ⟨by b1_jp, (by b1_om), by b1_jp, by b1_jp,
      by b1_jp, (by b1_om), by b1_jp,
      by b1_jp, by b1_jp, ⟨by b1_om, by b1_om, by b1_om, by b1_zto, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-1 : K) ≠ 0)) hc1) hc1) (mul_ne_zero (mul_ne_zero ((by norm_num : (6 : K) ≠ 0)) hc2) hc2))⟩, by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_zto, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-1 : K) ≠ 0)) hv_nz1) hc1) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (3 : K) ≠ 0)) hc2) hc2) hc2) hc2))⟩, by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp⟩,
     ⟨⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-1 : K) ≠ 0)) hc1) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (3 : K) ≠ 0)) hc2) hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-1 : K) ≠ 0)) hc1) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (3 : K) ≠ 0)) hc2) hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-1 : K) ≠ 0)) hc1) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (3 : K) ≠ 0)) hc2) hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal mul_ne_zero (mul_ne_zero ((by norm_num : (-2 : K) ≠ 0)) hc1) hv_nz1, by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal mul_ne_zero (mul_ne_zero ((by norm_num : (-1 : K) ≠ 0)) hc1) hv_nz1, by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero ((by norm_num : (-1 : K) ≠ 0)) hc2) (hc1)), by b1_om, by b1_om, by b1_eq⟩,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp⟩⟩

set_option linter.unusedVariables false in
set_option maxHeartbeats 1200000 in
private theorem c2b_eq3_L1_cond {K : Type u} [Field K] [CharZero K]
    (v₁ v₂ v₃ : ℤ) {c₁ c₂ : K}
    (hc1 : c₁ ≠ 0) (hc2 : c₂ ≠ 0)
    (hv1 : 0 ≤ v₁)
    (hv2 : v₂ = v₁)
    (hv3 : v₃ = 3 * v₁ + 3)
    (hv_nz1 : ((v₁ : K) + (1 : K)) ≠ 0) :
    B1StepStgCond ⟨.XE (.TL), .XR, .XE (.TL), .XL, .XL, .XE (.TR), .XL, .XL, .XL, .XL, .XR, .XL, .XR, .XL, .XE (.TE 1), .XL⟩ (v₁) (v₁) (3 * v₁ + 3) c₁ c₂
      ⟨(-2 * v₂ + v₃ - 2), (v₁ - 2 * v₂ + v₃ - 1), (-2 * v₂ + v₃ - 1), (v₁ - 2 * v₂ + v₃ - 1)⟩ ⟨(-v₁ - 1), 0, (-v₁), 0⟩ ⟨(-v₁ - 1), 0, (-v₁), 0⟩
      ⟨⟨2, 1, [(((-(1 : K))) / ((2 : K) * c₁ * ((v₁ : K) + (1 : K)))), ((((3 : K) * (v₁ : K) + (4 : K))) / ((4 : K) * ((v₁ : K) + (1 : K))))]⟩, ⟨2, 1, [(((1 : K)) / ((2 : K) * ((v₁ : K) + (1 : K)))), (((-(5 : K) * (v₁ : K) * c₁ - (6 : K) * c₁)) / ((4 : K) * ((v₁ : K) + (1 : K))))]⟩, ⟨2, 0, [(((-(1 : K))) / (c₁ * c₂ * ((v₁ : K) + (1 : K)))), ((((3 : K) * (v₁ : K) + (6 : K))) / ((2 : K) * c₂ * ((v₁ : K) + (1 : K))))]⟩, ⟨2, 0, [(((1 : K)) / (c₂ * ((v₁ : K) + (1 : K)))), (((-(5 : K) * (v₁ : K) * c₁ - (6 : K) * c₁)) / ((2 : K) * c₂ * ((v₁ : K) + (1 : K))))]⟩⟩
      ⟨⟨4, 1, [(1 : K)]⟩, ⟨2, 1, [(((-c₁)) / ((4 : K)))]⟩, ⟨4, 0, [(((3 : K)) / (c₂))]⟩, ⟨2, 0, [(((-(3 : K) * c₁)) / ((4 : K) * c₂))]⟩⟩
      ⟨⟨4, 1, [(3 : K)]⟩, ⟨2, 1, [(((-(3 : K) * c₁)) / ((2 : K)))]⟩, ⟨4, 0, [(((1 : K)) / (c₂))]⟩, ⟨2, 0, [(((-c₁)) / ((2 : K) * c₂))]⟩⟩
      ⟨(-v₁ - 2 * v₂ + 2 * v₃ - 3), (-2 * v₂ + 2 * v₃ - 2), (-v₁ - 2 * v₂ + 2 * v₃ - 2), (-2 * v₂ + 2 * v₃ - 2)⟩ ⟨(-v₃), (v₁ - v₃ + 1), (-v₁ - 2 * v₂ + v₃ - 2), (-2 * v₂ + v₃ - 2)⟩ ⟨(-v₃), (2 * v₂ - 2 * v₃ + 2), 1, (2 * v₂ - v₃ + 2)⟩
      ⟨⟨2, 1, [(((-(1 : K))) / ((2 : K) * c₁ * c₂ * ((v₁ : K) + (1 : K)) * ((v₁ : K) + (1 : K)))), ((((4 : K) * (v₁ : K) + (5 : K))) / ((2 : K) * c₂ * ((v₁ : K) + (1 : K)) * ((v₁ : K) + (1 : K))))]⟩,
       ⟨2, 1, [(((-(3 : K) * c₁)) / ((4 : K) * c₂))]⟩,
       ⟨2, 1, [(((-(3 : K) * c₁)) / ((2 : K) * c₂))]⟩,
       ⟨2, 2, [(((-(1 : K))) / ((2 : K) * c₁ * ((v₁ : K) + (1 : K)))), ((((3 : K) * (v₁ : K) + (4 : K))) / ((4 : K) * ((v₁ : K) + (1 : K))))]⟩,
       ⟨2, 1, [(((-(3 : K))) / (c₁ * c₂ * ((v₁ : K) + (1 : K)))), ((((18 : K) * (v₁ : K) + (45 : K))) / ((4 : K) * c₂ * ((v₁ : K) + (1 : K))))]⟩,
       ⟨2, 1, [(((3 : K)) / ((4 : K) * ((v₁ : K) + (1 : K)) * c₂ * c₂)), (((-(9 : K) * (v₁ : K) * c₁ - (12 : K) * c₁)) / ((8 : K) * ((v₁ : K) + (1 : K)) * c₂ * c₂))]⟩,
       ⟨2, 0, [(((1 : K)) / (((v₁ : K) + (1 : K)) * c₂ * c₂)), (((-(10 : K) * (v₁ : K) * c₁ - (15 : K) * c₁)) / ((4 : K) * ((v₁ : K) + (1 : K)) * c₂ * c₂))]⟩,
       ⟨2, 0, [((((3 : K) * c₁ * c₁)) / ((8 : K) * c₂ * c₂))]⟩,
       ⟨2, 3, [(((-(3 : K))) / ((2 : K) * c₁ * c₂ * ((v₁ : K) + (1 : K)) * ((v₁ : K) + (1 : K)))), ((((12 : K) * (v₁ : K) + (15 : K))) / ((2 : K) * c₂ * ((v₁ : K) + (1 : K)) * ((v₁ : K) + (1 : K))))]⟩,
       ⟨2, 1, [((((9 : K) * c₁ * c₁)) / ((8 : K) * ((v₁ : K) + (1 : K)) * c₂ * c₂ * c₂)), (((-(45 : K) * (v₁ : K) * c₁ * c₁ * c₁ - (54 : K) * c₁ * c₁ * c₁)) / ((16 : K) * ((v₁ : K) + (1 : K)) * c₂ * c₂ * c₂))]⟩,
       ⟨2, 2, [((((3 : K) * c₁ * c₁)) / ((16 : K) * ((v₁ : K) + (1 : K)) * c₂ * c₂)), (((-(15 : K) * (v₁ : K) * c₁ * c₁ * c₁ - (18 : K) * c₁ * c₁ * c₁)) / ((32 : K) * ((v₁ : K) + (1 : K)) * c₂ * c₂))]⟩,
       ⟨2, 3, [(((-(9 : K) * c₁)) / ((16 : K) * c₂ * ((v₁ : K) + (1 : K)))), ((((27 : K) * (v₁ : K) * c₁ * c₁ + (36 : K) * c₁ * c₁)) / ((32 : K) * c₂ * ((v₁ : K) + (1 : K))))]⟩,
       ⟨2, 2, [((((3 : K) * c₁)) / ((4 : K) * c₂ * ((v₁ : K) + (1 : K)))), (((-(30 : K) * (v₁ : K) * c₁ * c₁ - (27 : K) * c₁ * c₁)) / ((16 : K) * c₂ * ((v₁ : K) + (1 : K))))]⟩,
       ⟨2, 3, [(((-(9 : K) * c₁)) / ((16 : K) * ((v₁ : K) + (1 : K)) * ((v₁ : K) + (1 : K)) * c₂ * c₂ * c₂)), ((((36 : K) * (v₁ : K) * c₁ * c₁ + (45 : K) * c₁ * c₁)) / ((16 : K) * ((v₁ : K) + (1 : K)) * ((v₁ : K) + (1 : K)) * c₂ * c₂ * c₂))]⟩,
       ⟨2, 2, [(((1 : K)) / ((2 : K) * ((v₁ : K) + (1 : K)))), (((-(5 : K) * (v₁ : K) * c₁ - (6 : K) * c₁)) / ((4 : K) * ((v₁ : K) + (1 : K))))]⟩,
       ⟨2, 1, [(((3 : K)) / (c₂ * ((v₁ : K) + (1 : K)))), (((-(15 : K) * (v₁ : K) * c₁ - (18 : K) * c₁)) / ((2 : K) * c₂ * ((v₁ : K) + (1 : K))))]⟩,
       ⟨2, -1, [((((4 : K) * (v₁ : K) * c₂ * c₂ + (4 : K) * c₂ * c₂)) / ((3 : K))), ((((6 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₂ * c₂ + (17 : K) * (v₁ : K) * c₁ * c₂ * c₂ + (11 : K) * c₁ * c₂ * c₂)) / ((3 : K)))]⟩,
       ⟨2, 0, [((((3 : K) * (v₁ : K) * c₁ * c₁ + (3 : K) * c₁ * c₁)) / ((8 : K))), ((((15 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ + (33 : K) * (v₁ : K) * c₁ * c₁ * c₁ + (18 : K) * c₁ * c₁ * c₁)) / ((16 : K)))]⟩,
       ⟨2, 0, [(1 : K), (((-(7 : K) * c₁)) / ((4 : K)))]⟩,
       ⟨2, 0, [(1 : K), ((((3 : K) * c₁)) / ((4 : K)))]⟩,
       ⟨2, 0, [(1 : K), (((-(3 : K) * c₁)) / ((4 : K)))]⟩,
       ⟨2, 0, [c₁, (((-(7 : K) * (v₁ : K) * c₁ * c₁)) / ((4 : K)))]⟩,
       ⟨1, 0, [c₂]⟩,
       ⟨1, 0, [(1 : K)]⟩,
       ⟨1, 0, [c₁]⟩,
       ⟨1, 0, [c₂]⟩,
       ⟨2, 0, [(1 : K), ((((9 : K) * (v₁ : K) * c₁ + (9 : K) * c₁)) / ((4 : K)))]⟩,
       ⟨1, 0, [c₁]⟩,
       ⟨1, 0, [c₂]⟩,
       ⟨2, 0, [(1 : K), (((-(9 : K) * (v₁ : K) * c₁ - (9 : K) * c₁)) / ((4 : K)))]⟩,
       ⟨2, 1, [(((-(3 : K))) / (c₂ * ((v₁ : K) + (1 : K)))), ((((39 : K) * (v₁ : K) * c₁ + (45 : K) * c₁)) / ((4 : K) * c₂ * ((v₁ : K) + (1 : K))))]⟩,
       ⟨1, 1, [(((-(3 : K))) / (c₁ * ((v₁ : K) + (1 : K))))]⟩,
       ⟨1, 2, [(((9 : K)) / (c₁ * c₂ * ((v₁ : K) + (1 : K)) * ((v₁ : K) + (1 : K))))]⟩,
       ⟨1, 1, [((((3 : K) * c₁)) / ((4 : K) * ((v₁ : K) + (1 : K)) * c₂ * c₂))]⟩,
       ⟨2, 0, [(1 : K)]⟩,
       ⟨2, 0, [((((3 : K) * c₁ * c₁)) / ((8 : K) * c₂ * c₂)), (((-(27 : K) * (v₁ : K) * c₁ * c₁ * c₁ - (27 : K) * c₁ * c₁ * c₁)) / ((32 : K) * c₂ * c₂))]⟩,
       ⟨1, 0, [((((3 : K) * c₁ * c₁)) / ((8 : K) * ((v₁ : K) + (1 : K)) * c₂ * c₂ * c₂))]⟩,
       ⟨2, 0, [((((3 : K) * c₁ * c₁)) / ((8 : K) * c₂ * c₂))]⟩,
       ⟨1, 1, [((((9 : K) * c₁ * c₁ * c₁)) / ((32 : K) * ((v₁ : K) + (1 : K)) * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 2, [((((27 : K) * c₁ * c₁ * c₁)) / ((32 : K) * ((v₁ : K) + (1 : K)) * ((v₁ : K) + (1 : K)) * c₂ * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 2, [((((27 : K) * c₁ * c₁ * c₁)) / ((32 : K) * ((v₁ : K) + (1 : K)) * ((v₁ : K) + (1 : K)) * c₂ * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 2, [((((27 : K) * c₁ * c₁ * c₁)) / ((32 : K) * ((v₁ : K) + (1 : K)) * ((v₁ : K) + (1 : K)) * c₂ * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 2, [(((-(135 : K) * c₁ * c₁ * c₁)) / ((32 : K) * c₂ * c₂ * c₂))]⟩,
       ⟨1, 2, [(((-(135 : K) * c₁ * c₁ * c₁)) / ((32 : K) * c₂ * c₂ * c₂))]⟩,
       ⟨1, 0, [(-(1 : K))]⟩,
       ⟨1, 0, [(-(1 : K))]⟩,
       ⟨1, 0, [((5 : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ + (10 : K) * (v₁ : K) * c₂ * c₂ + (5 : K) * c₂ * c₂)]⟩,
       ⟨1, 0, [(-(1 : K))]⟩,
       ⟨1, 0, [(-(1 : K))]⟩,
       ⟨1, 0, [(((1 : K)) / ((5 : K) * c₂ * c₂ * ((v₁ : K) + (1 : K)) * ((v₁ : K) + (1 : K))))]⟩,
       ⟨⟨1, 2, [(((1 : K)) / ((2 : K) * c₁ * ((v₁ : K) + (1 : K))))]⟩, ⟨1, 2, [(((-(1 : K))) / ((2 : K) * ((v₁ : K) + (1 : K))))]⟩, ⟨1, 1, [(((3 : K)) / (c₁ * c₂ * ((v₁ : K) + (1 : K))))]⟩, ⟨1, 1, [(((-(3 : K))) / (c₂ * ((v₁ : K) + (1 : K))))]⟩⟩,
       ⟨⟨1, 0, [(-(1 : K))]⟩, ⟨1, -1, [(((-(4 : K))) / ((15 : K) * ((v₁ : K) + (1 : K))))]⟩, ⟨1, 1, [(((3 : K)) / ((4 : K) * ((v₁ : K) + (1 : K)) * c₂ * c₂))]⟩, ⟨1, 0, [(((1 : K)) / ((5 : K) * c₂ * c₂ * ((v₁ : K) + (1 : K)) * ((v₁ : K) + (1 : K))))]⟩⟩,
       ⟨⟨1, 0, [(-(1 : K))]⟩, ⟨1, 0, [(((-(3 : K) * (v₁ : K) * c₁ * c₁ - (3 : K) * c₁ * c₁)) / ((8 : K)))]⟩, ⟨1, 0, [((5 : K) * (v₁ : K) + (5 : K))]⟩, ⟨1, 0, [((((15 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ + (30 : K) * (v₁ : K) * c₁ * c₁ + (15 : K) * c₁ * c₁)) / ((8 : K)))]⟩⟩⟩ := by
  dsimp (config := { zeta := true, beta := true, iota := true, proj := true }) only [B1StepStgCond]
  try generalize h__d1 : ((v₁ : K) + (1 : K)) = d__1 at *
  refine ⟨⟨by omega, by omega, by omega, by omega, by omega, by omega,
      by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
      by omega, by omega, by omega, by omega⟩,
     ⟨by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero ((by norm_num : (-3 : K) ≠ 0)) (mul_ne_zero (mul_ne_zero (hc1) hc2) hv_nz1))⟩, by b1_jp,
      (by b1_om), by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero ((by norm_num : (1 : K) ≠ 0)) (mul_ne_zero (mul_ne_zero (hv_nz1) hc2) hc2))⟩, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero ((by norm_num : (3 : K) ≠ 0)) hc1) (mul_ne_zero (mul_ne_zero ((by norm_num : (4 : K) ≠ 0)) hc2) hv_nz1))⟩, by b1_jp,
      (by b1_om), by b1_jp⟩,
     ⟨⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero ((by norm_num : (-9 : K) ≠ 0)) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (16 : K) ≠ 0)) hv_nz1) hv_nz1) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero ((by norm_num : (-9 : K) ≠ 0)) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (16 : K) ≠ 0)) hv_nz1) hv_nz1) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero ((by norm_num : (-9 : K) ≠ 0)) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (16 : K) ≠ 0)) hv_nz1) hv_nz1) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero ((by norm_num : (-3 : K) ≠ 0)) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (2 : K) ≠ 0)) hc1) hc2) hv_nz1) hv_nz1)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero ((by norm_num : (-3 : K) ≠ 0)) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (2 : K) ≠ 0)) hc1) hc2) hv_nz1) hv_nz1)), by b1_om, by b1_om, by b1_eq⟩,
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
      ⟨by b1_om, by b1_om, by b1_om, by b1_zto, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-135 : K) ≠ 0)) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (32 : K) ≠ 0)) hc2) hc2) hc2))⟩, by b1_jp,
      (by b1_om), by b1_jp⟩,
     ⟨⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-27 : K) ≠ 0)) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (32 : K) ≠ 0)) hv_nz1) hv_nz1) hc2) hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-27 : K) ≠ 0)) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (32 : K) ≠ 0)) hv_nz1) hv_nz1) hc2) hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-27 : K) ≠ 0)) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (32 : K) ≠ 0)) hv_nz1) hv_nz1) hc2) hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (by norm_num : (-1 : K) ≠ 0), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (by norm_num : (-1 : K) ≠ 0), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (5 : K) ≠ 0)) hc2) hc2) hv_nz1) hv_nz1, by b1_om, by b1_om, by b1_eq⟩,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp⟩⟩

set_option linter.unusedVariables false in
set_option maxHeartbeats 1200000 in
private theorem c2b_eq3_L2_cond {K : Type u} [Field K] [CharZero K]
    (v₁ v₂ v₃ : ℤ) {c₁ c₂ : K}
    (hc1 : c₁ ≠ 0) (hc2 : c₂ ≠ 0)
    (hv1 : 0 ≤ v₁)
    (hv2 : v₂ = v₁)
    (hv3 : v₃ = 3 * v₁ + 3)
    (hv_nz1 : ((v₁ : K) + (1 : K)) ≠ 0) :
    B1StepStgCond ⟨.XE (.TL), .XR, .XE (.TL), .XL, .XL, .XE (.TR), .XL, .XR, .XR, .XR, .XR, .XL, .XR, .XL, .XR, .XL⟩ (v₁) (v₁) (3 * v₁ + 3) c₁ c₂
      ⟨(-2 * v₁ + 2 * v₂ - v₃), (v₁ + v₂ - v₃ + 2), (-2 * v₁ - 1), (v₁ - v₂)⟩ ⟨(-v₃), (v₁ - v₃ + 1), (-v₁ - 2 * v₂ + v₃ - 2), (-2 * v₂ + v₃ - 2)⟩ ⟨0, (v₁ + 1), 1, (v₁ + 1)⟩
      ⟨⟨1, 1, [(-(2 : K) * (v₁ : K) * c₁ - (2 : K) * c₁)]⟩, ⟨1, 0, [(-(2 : K) * (v₁ : K) * c₁ * c₂ - (2 : K) * c₁ * c₂)]⟩, ⟨1, 1, [(((-c₁)) / (c₂ * c₂))]⟩, ⟨1, 0, [(((-c₁)) / (c₂))]⟩⟩
      ⟨⟨1, 0, [(-(1 : K))]⟩, ⟨1, -1, [(((-(4 : K))) / ((15 : K) * ((v₁ : K) + (1 : K))))]⟩, ⟨1, 1, [(((3 : K)) / ((4 : K) * ((v₁ : K) + (1 : K)) * c₂ * c₂))]⟩, ⟨1, 0, [(((1 : K)) / ((5 : K) * c₂ * c₂ * ((v₁ : K) + (1 : K)) * ((v₁ : K) + (1 : K))))]⟩⟩
      ⟨⟨4, 1, [(3 : K)]⟩, ⟨2, 1, [(-(3 : K) * c₁)]⟩, ⟨4, 0, [(((2 : K)) / (c₂))]⟩, ⟨2, 0, [(((-(2 : K) * c₁)) / (c₂))]⟩⟩
      ⟨(-v₁ - 1), 0, (-v₁ - 2 * v₂ + 2 * v₃ - 2), (-2 * v₂ + 2 * v₃ - 2)⟩ ⟨(-v₁ + 2 * v₂ - 2 * v₃ + 1), (v₁ - v₃ + 1), (-2 * v₁ - 1), (-2 * v₂ + v₃ - 2)⟩ ⟨(v₁ + v₂ - 2 * v₃ + 2), (v₁ - v₃ + 1), (v₁ + v₂ - v₃ + 3), (v₁ + 1)⟩
      ⟨⟨1, 1, [((((2 : K) * (v₁ : K) * c₁ * c₁ + (2 : K) * c₁ * c₁)) / (c₂))]⟩,
       ⟨1, 0, [(((-(1 : K))) / ((5 : K) * c₂ * c₂ * ((v₁ : K) + (1 : K)) * ((v₁ : K) + (1 : K))))]⟩,
       ⟨1, 1, [(((-(6 : K) * c₁)) / (c₂))]⟩,
       ⟨1, 1, [((2 : K) * (v₁ : K) * c₁ + (2 : K) * c₁)]⟩,
       ⟨1, 2, [(((-(3 : K) * c₁)) / (c₂ * c₂))]⟩,
       ⟨1, 2, [((((3 : K) * c₁ * c₁)) / (c₂ * c₂ * c₂))]⟩,
       ⟨1, 0, [(((-(2 : K) * c₁)) / (c₂ * c₂))]⟩,
       ⟨1, 0, [(((-(2 : K) * c₁)) / ((5 : K) * ((v₁ : K) + (1 : K)) * ((v₁ : K) + (1 : K)) * c₂ * c₂ * c₂))]⟩,
       ⟨1, 2, [(((-(6 : K) * (v₁ : K) * c₁ * c₁ - (6 : K) * c₁ * c₁)) / (c₂))]⟩,
       ⟨1, 1, [((((6 : K) * c₁ * c₁)) / ((5 : K) * ((v₁ : K) + (1 : K)) * ((v₁ : K) + (1 : K)) * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 0, [(((-(4 : K) * c₁ * c₁)) / ((5 : K) * ((v₁ : K) + (1 : K)) * c₂ * c₂))]⟩,
       ⟨1, 2, [(((-(6 : K) * c₁ * c₁)) / ((5 : K) * ((v₁ : K) + (1 : K)) * c₂ * c₂))]⟩,
       ⟨1, 0, [(((-(4 : K) * c₁)) / ((5 : K) * c₂ * ((v₁ : K) + (1 : K))))]⟩,
       ⟨1, 2, [((((12 : K) * c₁ * c₁ * c₁)) / ((5 : K) * ((v₁ : K) + (1 : K)) * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 0, [((2 : K) * (v₁ : K) * c₁ * c₂ + (2 : K) * c₁ * c₂)]⟩,
       ⟨1, 1, [(((-(3 : K) * c₁)) / (c₂))]⟩,
       ⟨1, -2, [(((c₂ * c₂ * c₂)) / ((3 : K) * c₁ * c₁))]⟩,
       ⟨1, 0, [(((1 : K)) / ((5 : K) * c₂ * ((v₁ : K) + (1 : K)) * ((v₁ : K) + (1 : K))))]⟩,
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
       ⟨1, 2, [(((-(3 : K) * c₁ * c₁)) / (c₂ * c₂))]⟩,
       ⟨1, 1, [((2 : K) * (v₁ : K) * c₁ + (2 : K) * c₁)]⟩,
       ⟨1, 2, [((((6 : K) * (v₁ : K) * c₁ * c₁ + (6 : K) * c₁ * c₁)) / (c₂))]⟩,
       ⟨1, 2, [((((3 : K) * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂))]⟩,
       ⟨1, 2, [((((3 : K) * c₁ * c₁)) / (c₂ * c₂))]⟩,
       ⟨1, 0, [(((-(2 : K) * c₁)) / ((5 : K) * ((v₁ : K) + (1 : K)) * ((v₁ : K) + (1 : K)) * c₂ * c₂ * c₂))]⟩,
       ⟨1, 0, [((((4 : K) * c₁ * c₁)) / ((5 : K) * ((v₁ : K) + (1 : K)) * ((v₁ : K) + (1 : K)) * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 0, [(((-(2 : K) * c₁ * c₁)) / (c₂ * c₂))]⟩,
       ⟨1, 2, [(((-(6 : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 3, [((((18 : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / ((5 : K) * ((v₁ : K) + (1 : K)) * ((v₁ : K) + (1 : K)) * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 4, [(((-(18 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂ * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 3, [((((18 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 2, [((((6 : K) * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 2, [((((6 : K) * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 1, [((5 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ + (10 : K) * (v₁ : K) * c₁ * c₁ + (5 : K) * c₁ * c₁)]⟩,
       ⟨1, 0, [(-(5 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₂ - (10 : K) * (v₁ : K) * c₁ * c₂ - (5 : K) * c₁ * c₂)]⟩,
       ⟨1, -1, [(((-(5 : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ - (10 : K) * (v₁ : K) * c₂ * c₂ * c₂ - (5 : K) * c₂ * c₂ * c₂)) / ((3 : K) * c₁))]⟩,
       ⟨1, -1, [(((1 : K)) / ((5 : K) * c₁ * c₁ * ((v₁ : K) + (1 : K)) * ((v₁ : K) + (1 : K))))]⟩,
       ⟨1, 0, [(((-(1 : K))) / ((5 : K) * c₁ * c₂ * ((v₁ : K) + (1 : K)) * ((v₁ : K) + (1 : K))))]⟩,
       ⟨1, 1, [(((-(3 : K) * c₁)) / ((5 : K) * ((v₁ : K) + (1 : K)) * ((v₁ : K) + (1 : K)) * c₂ * c₂ * c₂))]⟩,
       ⟨⟨1, 0, [(((2 : K)) / ((5 : K) * c₁ * ((v₁ : K) + (1 : K))))]⟩, ⟨1, 0, [(((-(2 : K))) / ((5 : K) * ((v₁ : K) + (1 : K))))]⟩, ⟨1, 1, [(((-(3 : K))) / ((5 : K) * c₁ * c₂ * c₂ * ((v₁ : K) + (1 : K)) * ((v₁ : K) + (1 : K))))]⟩, ⟨1, 1, [(((3 : K)) / ((5 : K) * c₂ * c₂ * ((v₁ : K) + (1 : K)) * ((v₁ : K) + (1 : K))))]⟩⟩,
       ⟨⟨1, 1, [((5 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ + (10 : K) * (v₁ : K) * c₁ * c₁ + (5 : K) * c₁ * c₁)]⟩, ⟨1, 0, [(-c₁)]⟩, ⟨1, 2, [((((3 : K) * c₁ * c₁)) / (c₂ * c₂ * c₂))]⟩, ⟨1, 1, [(((-(3 : K) * c₁)) / ((5 : K) * ((v₁ : K) + (1 : K)) * ((v₁ : K) + (1 : K)) * c₂ * c₂ * c₂))]⟩⟩,
       ⟨⟨1, 0, [(-(5 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₂ - (10 : K) * (v₁ : K) * c₁ * c₂ - (5 : K) * c₁ * c₂)]⟩, ⟨1, 0, [(-c₁)]⟩, ⟨1, -1, [((((10 : K) * (v₁ : K) * (v₁ : K) * c₂ + (20 : K) * (v₁ : K) * c₂ + (10 : K) * c₂)) / ((3 : K)))]⟩, ⟨1, -1, [(((2 : K)) / ((3 : K)))]⟩⟩⟩ := by
  dsimp (config := { zeta := true, beta := true, iota := true, proj := true }) only [B1StepStgCond]
  try generalize h__d1 : ((v₁ : K) + (1 : K)) = d__1 at *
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
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero ((by norm_num : (-4 : K) ≠ 0)) hc1) (mul_ne_zero (mul_ne_zero ((by norm_num : (5 : K) ≠ 0)) hc2) hv_nz1))⟩, by b1_jp,
      (by b1_om), by b1_jp⟩,
     ⟨⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (12 : K) ≠ 0)) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (5 : K) ≠ 0)) hv_nz1) hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (12 : K) ≠ 0)) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (5 : K) ≠ 0)) hv_nz1) hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (12 : K) ≠ 0)) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (5 : K) ≠ 0)) hv_nz1) hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-6 : K) ≠ 0)) hv_nz1) hc1) hc1) (hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-6 : K) ≠ 0)) hv_nz1) hc1) hc1) (hc2)), by b1_om, by b1_om, by b1_eq⟩,
      by b1_jp,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero ((by norm_num : (-2 : K) ≠ 0)) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (5 : K) ≠ 0)) hv_nz1) hv_nz1) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩⟩,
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
     ⟨⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-18 : K) ≠ 0)) hc1) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (5 : K) ≠ 0)) hv_nz1) hv_nz1) hc2) hc2) hc2) hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-18 : K) ≠ 0)) hc1) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (5 : K) ≠ 0)) hv_nz1) hv_nz1) hc2) hc2) hc2) hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-18 : K) ≠ 0)) hc1) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (5 : K) ≠ 0)) hv_nz1) hv_nz1) hc2) hc2) hc2) hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (5 : K) ≠ 0)) hc1) hc1) hv_nz1) hv_nz1, by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-5 : K) ≠ 0)) hc1) hc2) hv_nz1) hv_nz1, by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-5 : K) ≠ 0)) hv_nz1) hv_nz1) hc2) hc2) hc2) (mul_ne_zero ((by norm_num : (3 : K) ≠ 0)) hc1)), by b1_om, by b1_om, by b1_eq⟩,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp⟩⟩

set_option linter.unusedVariables false in
set_option maxHeartbeats 1200000 in
private theorem c2b_eq3_L3_cond {K : Type u} [Field K] [CharZero K]
    (v₁ v₂ v₃ : ℤ) {c₁ c₂ : K}
    (hc1 : c₁ ≠ 0) (hc2 : c₂ ≠ 0)
    (hv1 : 0 ≤ v₁)
    (hv2 : v₂ = v₁)
    (hv3 : v₃ = 3 * v₁ + 3)
    (hv_nz1 : ((v₁ : K) + (1 : K)) ≠ 0) :
    B1StepStgCond ⟨.XE (.TL), .XR, .XE (.TL), .XL, .XL, .XE (.TR), .XL, .XL, .XR, .XE (.TE 0), .XE (.TL), .XL, .XL, .XE (.TE 0), .XL, .XE (.TE 0)⟩ (v₁) (v₁) (3 * v₁ + 3) c₁ c₂
      ⟨(-2 * v₁ + 2 * v₂ - v₃), (-v₁ + 2 * v₂ - v₃ + 1), (-2 * v₁ + v₂), (-v₁ + v₂)⟩ ⟨(-v₃), (2 * v₂ - 2 * v₃ + 2), 1, (2 * v₂ - v₃ + 2)⟩ ⟨(v₁ + v₂ - 2 * v₃ + 2), (v₁ - v₃ + 1), (v₁ + v₂ - v₃ + 3), (v₁ + 1)⟩
      ⟨⟨1, 1, [(-(v₁ : K) * c₁ - c₁)]⟩, ⟨1, 1, [((((2 : K) * (v₁ : K) * c₁ * c₁ + (2 : K) * c₁ * c₁)) / ((3 : K)))]⟩, ⟨1, 0, [(((1 : K)) / ((2 : K) * c₂))]⟩, ⟨1, 0, [(((-c₁)) / ((3 : K) * c₂))]⟩⟩
      ⟨⟨1, 0, [(-(1 : K))]⟩, ⟨1, 0, [(((-(3 : K) * (v₁ : K) * c₁ * c₁ - (3 : K) * c₁ * c₁)) / ((8 : K)))]⟩, ⟨1, 0, [((5 : K) * (v₁ : K) + (5 : K))]⟩, ⟨1, 0, [((((15 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ + (30 : K) * (v₁ : K) * c₁ * c₁ + (15 : K) * c₁ * c₁)) / ((8 : K)))]⟩⟩
      ⟨⟨1, 0, [(-(5 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₂ - (10 : K) * (v₁ : K) * c₁ * c₂ - (5 : K) * c₁ * c₂)]⟩, ⟨1, 0, [(-c₁)]⟩, ⟨1, -1, [((((10 : K) * (v₁ : K) * (v₁ : K) * c₂ + (20 : K) * (v₁ : K) * c₂ + (10 : K) * c₂)) / ((3 : K)))]⟩, ⟨1, -1, [(((2 : K)) / ((3 : K)))]⟩⟩
      ⟨(-v₁ - v₂ - 2), (-2 * v₂ - 2), (-v₂), (v₁ - 2 * v₂ - 1)⟩ ⟨(-v₁ + 3 * v₂ - 2 * v₃ + 2), (v₁ - v₃ + 1), (-v₁ + 2 * v₂ - v₃ + 2), (v₁ - v₂)⟩ ⟨(-v₁ + 4 * v₂ - 2 * v₃ + 3), (4 * v₂ - 2 * v₃ + 4), (-v₁ + 3 * v₂ - v₃ + 3), (3 * v₂ - v₃ + 3)⟩
      ⟨⟨1, 1, [((((v₁ : K) * c₁ * c₁ + c₁ * c₁)) / ((3 : K) * c₂))]⟩,
       ⟨1, 0, [(((-(15 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ - (30 : K) * (v₁ : K) * c₁ * c₁ - (15 : K) * c₁ * c₁)) / ((8 : K)))]⟩,
       ⟨1, -1, [(((-(10 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₂ - (20 : K) * (v₁ : K) * c₁ * c₂ - (10 : K) * c₁ * c₂)) / ((3 : K)))]⟩,
       ⟨1, 1, [((v₁ : K) * c₁ + c₁)]⟩,
       ⟨1, 0, [(((-(5 : K) * (v₁ : K) * (v₁ : K) * c₁ - (10 : K) * (v₁ : K) * c₁ - (5 : K) * c₁)) / ((2 : K)))]⟩,
       ⟨1, 0, [(((-(10 : K) * (v₁ : K) * (v₁ : K) * c₁ - (20 : K) * (v₁ : K) * c₁ - (10 : K) * c₁)) / ((3 : K)))]⟩,
       ⟨1, -1, [(((-(10 : K) * (v₁ : K) * (v₁ : K) * c₁ - (20 : K) * (v₁ : K) * c₁ - (10 : K) * c₁)) / ((9 : K)))]⟩,
       ⟨1, -1, [((((5 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ + (10 : K) * (v₁ : K) * c₁ * c₁ + (5 : K) * c₁ * c₁)) / ((4 : K)))]⟩,
       ⟨1, 1, [((((5 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ + (15 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ + (15 : K) * (v₁ : K) * c₁ * c₁ * c₁ + (5 : K) * c₁ * c₁ * c₁)) / ((3 : K)))]⟩,
       ⟨1, -1, [((((25 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ + (100 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ + (150 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ + (100 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ + (25 : K) * c₁ * c₁ * c₁ * c₁)) / ((12 : K)))]⟩,
       ⟨1, 0, [(((-(5 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ - (15 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ - (15 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ - (5 : K) * c₁ * c₁ * c₁ * c₁)) / ((6 : K)))]⟩,
       ⟨1, 1, [(((-(15 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ - (45 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ - (45 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ - (15 : K) * c₁ * c₁ * c₁ * c₁)) / ((8 : K)))]⟩,
       ⟨1, 0, [((((5 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ + (15 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ + (15 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ + (5 : K) * c₁ * c₁ * c₁ * c₁)) / ((8 : K)))]⟩,
       ⟨1, 0, [((((25 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (125 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (250 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (250 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (125 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (25 : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / ((12 : K)))]⟩,
       ⟨1, 1, [(((-(2 : K) * (v₁ : K) * c₁ * c₁ - (2 : K) * c₁ * c₁)) / ((3 : K)))]⟩,
       ⟨1, 0, [((((5 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ + (10 : K) * (v₁ : K) * c₁ * c₁ + (5 : K) * c₁ * c₁)) / ((3 : K)))]⟩,
       ⟨1, 0, [(((-(3 : K))) / ((10 : K) * c₁ * ((v₁ : K) + (1 : K)) * ((v₁ : K) + (1 : K))))]⟩,
       ⟨1, 0, [(((-(9 : K) * c₁)) / ((8 : K)))]⟩,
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
       ⟨1, 0, [(((-(5 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ - (10 : K) * (v₁ : K) * c₁ * c₁ - (5 : K) * c₁ * c₁)) / ((2 : K)))]⟩,
       ⟨1, 0, [(((-(5 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₂ - (10 : K) * (v₁ : K) * c₁ * c₂ - (5 : K) * c₁ * c₂)) / ((2 : K)))]⟩,
       ⟨1, 0, [((((25 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₂ + (100 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₂ + (150 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₂ + (100 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₂ + (25 : K) * c₁ * c₁ * c₁ * c₂)) / ((6 : K)))]⟩,
       ⟨1, 0, [(((-(10 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ - (20 : K) * (v₁ : K) * c₁ * c₁ - (10 : K) * c₁ * c₁)) / ((3 : K)))]⟩,
       ⟨1, 0, [(((-(10 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₂ - (20 : K) * (v₁ : K) * c₁ * c₂ - (10 : K) * c₁ * c₂)) / ((3 : K)))]⟩,
       ⟨1, -1, [((((5 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ + (10 : K) * (v₁ : K) * c₁ * c₁ + (5 : K) * c₁ * c₁)) / ((4 : K)))]⟩,
       ⟨1, -2, [(((-(25 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₂ - (100 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₂ - (150 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₂ - (100 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₂ - (25 : K) * c₁ * c₁ * c₁ * c₂)) / ((18 : K)))]⟩,
       ⟨1, -1, [((((5 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ + (10 : K) * (v₁ : K) * c₁ * c₁ + (5 : K) * c₁ * c₁)) / ((36 : K)))]⟩,
       ⟨1, -2, [(((-(125 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₂ * c₂ - (750 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₂ * c₂ - (1875 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₂ * c₂ - (2500 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₂ * c₂ - (1875 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₂ * c₂ - (750 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₂ * c₂ - (125 : K) * c₁ * c₁ * c₁ * c₁ * c₂ * c₂)) / ((27 : K)))]⟩,
       ⟨1, -1, [(((-(125 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (750 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (1875 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (2500 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (1875 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (750 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (125 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / ((18 : K)))]⟩,
       ⟨1, -1, [((((625 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ + (5000 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ + (17500 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ + (35000 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ + (43750 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ + (35000 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ + (17500 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ + (5000 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ + (625 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₂)) / ((36 : K)))]⟩,
       ⟨1, -2, [(((-(625 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ * c₂ - (5000 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ * c₂ - (17500 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ * c₂ - (35000 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ * c₂ - (43750 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ * c₂ - (35000 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ * c₂ - (17500 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ * c₂ - (5000 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ * c₂ - (625 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ * c₂)) / ((324 : K)))]⟩,
       ⟨1, -1, [(((-(125 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ - (750 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ - (1875 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ - (2500 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ - (1875 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ - (750 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ - (125 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₂)) / ((18 : K)))]⟩,
       ⟨1, -1, [(((-(125 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ - (750 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ - (1875 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ - (2500 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ - (1875 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ - (750 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ - (125 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₂)) / ((72 : K)))]⟩,
       ⟨1, 0, [((((5 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₂ + (10 : K) * (v₁ : K) * c₁ * c₂ + (5 : K) * c₁ * c₂)) / ((2 : K)))]⟩,
       ⟨1, -1, [(((-(5 : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ - (10 : K) * (v₁ : K) * c₂ * c₂ - (5 : K) * c₂ * c₂)) / ((18 : K)))]⟩,
       ⟨1, 0, [(((-c₂)) / ((4 : K) * c₁))]⟩,
       ⟨1, 0, [(((2 : K)) / ((5 : K) * c₁ * c₂ * ((v₁ : K) + (1 : K)) * ((v₁ : K) + (1 : K))))]⟩,
       ⟨1, 1, [(((-(18 : K))) / ((5 : K) * c₂ * c₂ * ((v₁ : K) + (1 : K)) * ((v₁ : K) + (1 : K))))]⟩,
       ⟨1, 0, [(((-(4 : K) * c₁)) / (c₂))]⟩,
       ⟨⟨1, 1, [(((2 : K)) / ((5 : K) * c₂ * ((v₁ : K) + (1 : K))))]⟩, ⟨1, 2, [((((12 : K) * c₁ * c₁)) / ((5 : K) * ((v₁ : K) + (1 : K)) * c₂ * c₂))]⟩, ⟨1, 0, [(((-(1 : K))) / (c₂))]⟩, ⟨1, 1, [(((-(6 : K) * c₁ * c₁)) / (c₂ * c₂))]⟩⟩,
       ⟨⟨1, 0, [((((5 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₂ + (10 : K) * (v₁ : K) * c₁ * c₂ + (5 : K) * c₁ * c₂)) / ((2 : K)))]⟩, ⟨1, 0, [((3 : K) * c₁)]⟩, ⟨1, 0, [(((-(10 : K) * (v₁ : K) * (v₁ : K) * c₁ - (20 : K) * (v₁ : K) * c₁ - (10 : K) * c₁)) / ((3 : K)))]⟩, ⟨1, 0, [(((-(4 : K) * c₁)) / (c₂))]⟩⟩,
       ⟨⟨1, -1, [(((-(5 : K) * (v₁ : K) * (v₁ : K) * c₂ * c₂ - (10 : K) * (v₁ : K) * c₂ * c₂ - (5 : K) * c₂ * c₂)) / ((18 : K)))]⟩, ⟨1, -1, [((((5 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₂ * c₂ + (10 : K) * (v₁ : K) * c₁ * c₂ * c₂ + (5 : K) * c₁ * c₂ * c₂)) / ((16 : K)))]⟩, ⟨1, -1, [((((5 : K) * (v₁ : K) * (v₁ : K) * c₂ + (10 : K) * (v₁ : K) * c₂ + (5 : K) * c₂)) / ((18 : K)))]⟩, ⟨1, -1, [(((-(5 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₂ - (10 : K) * (v₁ : K) * c₁ * c₂ - (5 : K) * c₁ * c₂)) / ((16 : K)))]⟩⟩⟩ := by
  dsimp (config := { zeta := true, beta := true, iota := true, proj := true }) only [B1StepStgCond]
  try generalize h__d1 : ((v₁ : K) + (1 : K)) = d__1 at *
  refine ⟨⟨by omega, by omega, by omega, by omega, by omega, by omega,
      by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
      by omega, by omega, by omega, by omega⟩,
     ⟨by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-5 : K) ≠ 0)) hc1) hv_nz1) hv_nz1) ((by norm_num : (2 : K) ≠ 0)))⟩, by b1_jp,
      (by b1_om), by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-10 : K) ≠ 0)) hc1) hv_nz1) hv_nz1) ((by norm_num : (9 : K) ≠ 0)))⟩, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (5 : K) ≠ 0)) hv_nz1) hv_nz1) hv_nz1) hc1) hc1) hc1) hc1) ((by norm_num : (8 : K) ≠ 0)))⟩, by b1_jp,
      (by b1_om), by b1_jp⟩,
     ⟨⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (25 : K) ≠ 0)) hc1) hc1) hc1) hc1) hc1) hv_nz1) hv_nz1) hv_nz1) hv_nz1) hv_nz1) ((by norm_num : (12 : K) ≠ 0))), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (25 : K) ≠ 0)) hc1) hc1) hc1) hc1) hc1) hv_nz1) hv_nz1) hv_nz1) hv_nz1) hv_nz1) ((by norm_num : (12 : K) ≠ 0))), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (25 : K) ≠ 0)) hc1) hc1) hc1) hc1) hc1) hv_nz1) hv_nz1) hv_nz1) hv_nz1) hv_nz1) ((by norm_num : (12 : K) ≠ 0))), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (5 : K) ≠ 0)) hc1) hc1) hc1) hv_nz1) hv_nz1) hv_nz1) ((by norm_num : (3 : K) ≠ 0))), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (5 : K) ≠ 0)) hc1) hc1) hc1) hv_nz1) hv_nz1) hv_nz1) ((by norm_num : (3 : K) ≠ 0))), by b1_om, by b1_om, by b1_eq⟩,
      by b1_jp,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (5 : K) ≠ 0)) hc1) hc1) hv_nz1) hv_nz1) ((by norm_num : (4 : K) ≠ 0))), by b1_om, by b1_om, by b1_eq⟩⟩,
     ⟨by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev⟩,
     ⟨by b1_jp, (by b1_om), by b1_jp, by b1_jp,
      by b1_jp, (by b1_om), by b1_jp,
      by b1_jp, by b1_jp, ⟨by b1_om, by b1_om, by b1_om, by b1_zto, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (5 : K) ≠ 0)) hc1) hc1) hv_nz1) hv_nz1) ((by norm_num : (36 : K) ≠ 0)))⟩, by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-125 : K) ≠ 0)) hc2) hc2) hc1) hc1) hc1) hc1) hv_nz1) hv_nz1) hv_nz1) hv_nz1) hv_nz1) hv_nz1) ((by norm_num : (27 : K) ≠ 0)))⟩, by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_zto, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-625 : K) ≠ 0)) hc2) hc2) hc1) hc1) hc1) hc1) hc1) hc1) hv_nz1) hv_nz1) hv_nz1) hv_nz1) hv_nz1) hv_nz1) hv_nz1) hv_nz1) ((by norm_num : (324 : K) ≠ 0)))⟩, by b1_jp,
      (by b1_om), by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_zto, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-125 : K) ≠ 0)) hc2) hc1) hc1) hc1) hc1) hc1) hv_nz1) hv_nz1) hv_nz1) hv_nz1) hv_nz1) hv_nz1) ((by norm_num : (72 : K) ≠ 0)))⟩, by b1_jp⟩,
     ⟨⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (125 : K) ≠ 0)) hc1) hc1) hc1) hc1) hc1) hc1) hv_nz1) hv_nz1) hv_nz1) hv_nz1) hv_nz1) hv_nz1) ((by norm_num : (18 : K) ≠ 0))), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (125 : K) ≠ 0)) hc1) hc1) hc1) hc1) hc1) hc1) hv_nz1) hv_nz1) hv_nz1) hv_nz1) hv_nz1) hv_nz1) ((by norm_num : (18 : K) ≠ 0))), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (125 : K) ≠ 0)) hc1) hc1) hc1) hc1) hc1) hc1) hv_nz1) hv_nz1) hv_nz1) hv_nz1) hv_nz1) hv_nz1) ((by norm_num : (18 : K) ≠ 0))), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (5 : K) ≠ 0)) hc1) hc2) hv_nz1) hv_nz1) ((by norm_num : (2 : K) ≠ 0))), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-5 : K) ≠ 0)) hc2) hc2) hv_nz1) hv_nz1) ((by norm_num : (18 : K) ≠ 0))), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero ((by norm_num : (-1 : K) ≠ 0)) hc2) (mul_ne_zero ((by norm_num : (4 : K) ≠ 0)) hc1)), by b1_om, by b1_om, by b1_eq⟩,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp⟩⟩

set_option linter.unusedVariables false in
set_option maxHeartbeats 1200000 in
private theorem c2b_eq3_R0_cond {K : Type u} [Field K] [CharZero K]
    (v₁ v₂ v₃ : ℤ) {c₁ c₂ : K}
    (hc1 : c₁ ≠ 0) (hc2 : c₂ ≠ 0)
    (hv1 : 0 ≤ v₁)
    (hv2 : v₂ = v₁)
    (hv3 : v₃ = 3 * v₁ + 3)
    (hv_nz1 : ((v₁ : K) + (1 : K)) ≠ 0) :
    B1StepStgCond ⟨.XE (.TL), .XR, .XE (.TL), .XL, .XL, .XE (.TR), .XL, .XL, .XE (.TL), .XE (.TE 1), .XR, .XL, .XR, .XL, .XE (.TL), .XL⟩ (v₁) (v₁) (3 * v₁ + 3) c₁ c₂
      ⟨(-v₁ - 1), 0, (-v₁), 0⟩ ⟨(-v₁ - 1), 0, (-v₁), 0⟩ ⟨0, (v₁ + 1), 1, (v₁ + 1)⟩
      ⟨⟨4, 1, [(2 : K)]⟩, ⟨3, 1, [(-c₁)]⟩, ⟨4, 0, [(((1 : K)) / (c₂))]⟩, ⟨3, 0, [(((-c₁)) / ((2 : K) * c₂))]⟩⟩
      ⟨⟨4, 1, [(3 : K)]⟩, ⟨2, 1, [(((-(3 : K) * c₁)) / ((2 : K)))]⟩, ⟨4, 0, [(((1 : K)) / (c₂))]⟩, ⟨2, 0, [(((-c₁)) / ((2 : K) * c₂))]⟩⟩
      ⟨⟨4, 1, [(3 : K)]⟩, ⟨2, 1, [(-(3 : K) * c₁)]⟩, ⟨4, 0, [(((2 : K)) / (c₂))]⟩, ⟨2, 0, [(((-(2 : K) * c₁)) / (c₂))]⟩⟩
      ⟨(-2 * v₁ + v₃ - 2), (-v₁ + v₃ - 1), (-v₁ + v₃), v₃⟩ ⟨(-v₃), (v₁ - v₃ + 1), (-v₁), 0⟩ ⟨(-v₃), (v₁ - v₃ + 1), 1, (v₁ + 1)⟩
      ⟨⟨2, 1, [(((-c₁)) / (c₂))]⟩,
       ⟨2, 1, [(((-(3 : K) * c₁)) / ((2 : K) * c₂))]⟩,
       ⟨1, 1, [(((-(6 : K) * c₁)) / (c₂))]⟩,
       ⟨1, 2, [(6 : K)]⟩,
       ⟨1, 1, [(((3 : K)) / (c₂))]⟩,
       ⟨1, 1, [(((-(4 : K) * c₁)) / (c₂ * c₂))]⟩,
       ⟨2, 0, [(((-c₁)) / (c₂ * c₂)), ((((2 : K) * c₁ * c₁)) / (c₂ * c₂))]⟩,
       ⟨2, 0, [(((c₁ * c₁)) / (c₂ * c₂))]⟩,
       ⟨2, 3, [(((-(9 : K) * c₁)) / (c₂))]⟩,
       ⟨1, 1, [(((-(3 : K) * c₁ * c₁ * c₁)) / ((2 : K) * c₂ * c₂ * c₂))]⟩,
       ⟨1, 2, [(((-(3 : K) * c₁ * c₁ * c₁)) / (c₂ * c₂))]⟩,
       ⟨2, 3, [((((9 : K) * c₁ * c₁)) / (c₂))]⟩,
       ⟨1, 2, [(((-(9 : K) * c₁ * c₁)) / ((4 : K) * c₂))]⟩,
       ⟨1, 3, [(((-(9 : K) * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂))]⟩,
       ⟨1, 2, [(-(3 : K) * c₁)]⟩,
       ⟨1, 1, [(((-(3 : K) * c₁)) / ((2 : K) * c₂))]⟩,
       ⟨1, -1, [(((-c₂ * c₂)) / ((4 : K) * c₁))]⟩,
       ⟨2, 0, [(-c₁)]⟩,
       ⟨1, 0, [(1 : K)]⟩,
       ⟨1, 0, [(1 : K)]⟩,
       ⟨2, 0, [(1 : K), (-(2 : K) * c₁)]⟩,
       ⟨1, 0, [c₁]⟩,
       ⟨1, 0, [c₂]⟩,
       ⟨1, 0, [(1 : K)]⟩,
       ⟨1, 0, [c₁]⟩,
       ⟨1, 0, [c₂]⟩,
       ⟨1, 0, [(1 : K)]⟩,
       ⟨2, 0, [c₁, (-(2 : K) * (v₁ : K) * c₁ * c₁)]⟩,
       ⟨1, 0, [c₂]⟩,
       ⟨1, 0, [(1 : K)]⟩,
       ⟨1, 1, [((((3 : K) * c₁)) / (c₂))]⟩,
       ⟨1, 1, [(3 : K)]⟩,
       ⟨1, 2, [((((9 : K) * c₁)) / ((2 : K) * c₂))]⟩,
       ⟨1, 1, [(((-(4 : K) * c₁ * c₁)) / (c₂ * c₂))]⟩,
       ⟨1, 0, [(1 : K)]⟩,
       ⟨1, 0, [(((c₁ * c₁)) / (c₂ * c₂))]⟩,
       ⟨1, 0, [(((-c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂))]⟩,
       ⟨1, 1, [((((2 : K) * (v₁ : K) * c₁ * c₁ * c₁ + (2 : K) * c₁ * c₁ * c₁)) / (c₂ * c₂))]⟩,
       ⟨1, 2, [(((-(8 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (8 : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 2, [((((6 : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 3, [((((24 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (24 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 3, [((((12 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (12 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 1, [(((-(3 : K) * c₁ * c₁ * c₁)) / ((2 : K) * c₂ * c₂ * c₂))]⟩,
       ⟨1, 1, [(((-(3 : K) * c₁ * c₁ * c₁)) / ((2 : K) * c₂ * c₂ * c₂))]⟩,
       ⟨1, 1, [(-(4 : K) * (v₁ : K) * c₁ - (4 : K) * c₁)]⟩,
       ⟨1, 1, [(-(2 : K) * (v₁ : K) * c₁ - (2 : K) * c₁)]⟩,
       ⟨1, -1, [(((c₂ * c₂)) / ((4 : K) * c₁ * c₁))]⟩,
       ⟨1, -1, [(((-(1 : K))) / ((4 : K) * c₁ * ((v₁ : K) + (1 : K))))]⟩,
       ⟨1, -1, [(((-(1 : K))) / ((2 : K) * c₁ * ((v₁ : K) + (1 : K))))]⟩,
       ⟨1, 1, [((((4 : K) * c₁ * c₁)) / (c₂ * c₂))]⟩,
       ⟨⟨1, 1, [(((-(3 : K))) / ((2 : K) * c₁ * ((v₁ : K) + (1 : K))))]⟩, ⟨1, 1, [(((3 : K)) / ((2 : K) * ((v₁ : K) + (1 : K))))]⟩, ⟨1, 0, [(((-(3 : K))) / ((4 : K) * c₁ * c₂ * ((v₁ : K) + (1 : K))))]⟩, ⟨1, 0, [(((3 : K)) / ((4 : K) * c₂ * ((v₁ : K) + (1 : K))))]⟩⟩,
       ⟨⟨1, 1, [(-(4 : K) * (v₁ : K) * c₁ - (4 : K) * c₁)]⟩, ⟨1, 1, [((4 : K) * (v₁ : K) * c₁ * c₁ + (4 : K) * c₁ * c₁)]⟩, ⟨1, 1, [(((-(4 : K) * c₁)) / (c₂ * c₂))]⟩, ⟨1, 1, [((((4 : K) * c₁ * c₁)) / (c₂ * c₂))]⟩⟩,
       ⟨⟨1, 1, [(-(2 : K) * (v₁ : K) * c₁ - (2 : K) * c₁)]⟩, ⟨1, 1, [((2 : K) * (v₁ : K) * c₁ * c₁ + (2 : K) * c₁ * c₁)]⟩, ⟨1, -1, [(((-(1 : K))) / ((4 : K) * c₁))]⟩, ⟨1, -1, [(((1 : K)) / ((4 : K)))]⟩⟩⟩ := by
  dsimp (config := { zeta := true, beta := true, iota := true, proj := true }) only [B1StepStgCond]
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
     ⟨⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-9 : K) ≠ 0)) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-9 : K) ≠ 0)) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-9 : K) ≠ 0)) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero ((by norm_num : (-9 : K) ≠ 0)) hc1) (hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero ((by norm_num : (-9 : K) ≠ 0)) hc1) (hc2)), by b1_om, by b1_om, by b1_eq⟩,
      by b1_jp,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (hc1) hc1) (mul_ne_zero (hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩⟩,
     ⟨by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev⟩,
     ⟨by b1_jp, (by b1_om), by b1_jp, by b1_jp,
      by b1_jp, ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (by norm_num : (1 : K) ≠ 0)⟩, by b1_jp,
      by b1_jp, by b1_jp, ⟨by b1_om, by b1_om, by b1_om, by b1_zto, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (2 : K) ≠ 0)) hv_nz1) hc1) hc1) hc1) (mul_ne_zero (hc2) hc2))⟩, by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-3 : K) ≠ 0)) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (2 : K) ≠ 0)) hc2) hc2) hc2))⟩, by b1_jp,
      (by b1_om), by b1_jp⟩,
     ⟨⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-6 : K) ≠ 0)) hc1) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-6 : K) ≠ 0)) hc1) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-6 : K) ≠ 0)) hc1) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal mul_ne_zero (mul_ne_zero ((by norm_num : (-4 : K) ≠ 0)) hc1) hv_nz1, by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal mul_ne_zero (mul_ne_zero ((by norm_num : (-2 : K) ≠ 0)) hc1) hv_nz1, by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (hc2) hc2) (mul_ne_zero (mul_ne_zero ((by norm_num : (4 : K) ≠ 0)) hc1) hc1)), by b1_om, by b1_om, by b1_eq⟩,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp⟩⟩

set_option linter.unusedVariables false in
set_option maxHeartbeats 1200000 in
private theorem c2b_eq3_R1_cond {K : Type u} [Field K] [CharZero K]
    (v₁ v₂ v₃ : ℤ) {c₁ c₂ : K}
    (hc1 : c₁ ≠ 0) (hc2 : c₂ ≠ 0)
    (hv1 : 0 ≤ v₁)
    (hv2 : v₂ = v₁)
    (hv3 : v₃ = 3 * v₁ + 3)
    (hv_nz1 : ((v₁ : K) + (1 : K)) ≠ 0) :
    B1StepStgCond ⟨.XE (.TL), .XR, .XE (.TL), .XL, .XL, .XE (.TR), .XL, .XL, .XE (.TE 0), .XE (.TE 0), .XR, .XL, .XE (.TR), .XL, .XE (.TE 0), .XE (.TL)⟩ (v₁) (v₁) (3 * v₁ + 3) c₁ c₂
      ⟨(-v₁ - 1), 0, (-v₁), 0⟩ ⟨(-v₁ - 1), 0, (-v₁), 0⟩ ⟨(-v₃), (v₁ - v₃ + 1), 1, (v₁ + 1)⟩
      ⟨⟨4, 1, [(1 : K)]⟩, ⟨3, 1, [(((-c₁)) / ((3 : K)))]⟩, ⟨4, 0, [(((2 : K)) / (c₂))]⟩, ⟨3, 0, [(((-(2 : K) * c₁)) / ((3 : K) * c₂))]⟩⟩
      ⟨⟨4, 1, [(1 : K)]⟩, ⟨2, 1, [(((-c₁)) / ((4 : K)))]⟩, ⟨4, 0, [(((3 : K)) / (c₂))]⟩, ⟨2, 0, [(((-(3 : K) * c₁)) / ((4 : K) * c₂))]⟩⟩
      ⟨⟨1, 1, [(-(2 : K) * (v₁ : K) * c₁ - (2 : K) * c₁)]⟩, ⟨1, 1, [((2 : K) * (v₁ : K) * c₁ * c₁ + (2 : K) * c₁ * c₁)]⟩, ⟨1, -1, [(((-(1 : K))) / ((4 : K) * c₁))]⟩, ⟨1, -1, [(((1 : K)) / ((4 : K)))]⟩⟩
      ⟨(-v₁ - v₂ + v₃ - 2), (-v₁ + v₃ - 1), (-v₂), 0⟩ ⟨(-v₁ + v₂ - v₃), (v₂ - v₃ + 1), (-v₁), 0⟩ ⟨(-v₃), (v₁ - v₃ + 1), 1, (v₁ + 1)⟩
      ⟨⟨1, 1, [(((-(2 : K) * c₁)) / ((3 : K) * c₂))]⟩,
       ⟨1, 1, [(((-(3 : K) * c₁)) / ((4 : K) * c₂))]⟩,
       ⟨1, 0, [(((-(v₁ : K) * c₁ - c₁)) / ((2 : K)))]⟩,
       ⟨1, 2, [(1 : K)]⟩,
       ⟨1, 1, [(((-(4 : K) * (v₁ : K) * c₁ - (4 : K) * c₁)) / (c₂))]⟩,
       ⟨1, 0, [(((3 : K)) / ((4 : K) * c₂))]⟩,
       ⟨1, -1, [(((1 : K)) / ((6 : K) * c₂))]⟩,
       ⟨1, -1, [(((-(3 : K) * c₁)) / ((16 : K) * c₂))]⟩,
       ⟨1, 3, [((((4 : K) * (v₁ : K) * c₁ * c₁ + (4 : K) * c₁ * c₁)) / ((3 : K) * c₂))]⟩,
       ⟨1, 0, [(((-(v₁ : K) * c₁ * c₁ * c₁ - c₁ * c₁ * c₁)) / ((4 : K) * c₂ * c₂))]⟩,
       ⟨1, 1, [(((c₁ * c₁)) / ((16 : K) * c₂))]⟩,
       ⟨1, 3, [(((-(3 : K) * (v₁ : K) * c₁ * c₁ * c₁ - (3 : K) * c₁ * c₁ * c₁)) / ((2 : K) * c₂))]⟩,
       ⟨1, 2, [((((v₁ : K) * c₁ * c₁ * c₁ + c₁ * c₁ * c₁)) / ((3 : K) * c₂))]⟩,
       ⟨1, 2, [(((-(v₁ : K) * c₁ * c₁ * c₁ - c₁ * c₁ * c₁)) / ((4 : K) * c₂ * c₂))]⟩,
       ⟨1, 2, [(((-c₁)) / ((3 : K)))]⟩,
       ⟨1, 1, [((((4 : K) * (v₁ : K) * c₁ * c₁ + (4 : K) * c₁ * c₁)) / ((3 : K) * c₂))]⟩,
       ⟨1, 0, [((((4 : K) * c₂)) / ((3 : K)))]⟩,
       ⟨1, 0, [(((-(9 : K) * c₁)) / ((8 : K)))]⟩,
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
       ⟨1, 1, [(((-(4 : K) * (v₁ : K) * c₁ * c₁ - (4 : K) * c₁ * c₁)) / (c₂))]⟩,
       ⟨1, 1, [(-(4 : K) * (v₁ : K) * c₁ - (4 : K) * c₁)]⟩,
       ⟨1, 2, [((((16 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ + (32 : K) * (v₁ : K) * c₁ * c₁ * c₁ + (16 : K) * c₁ * c₁ * c₁)) / ((3 : K) * c₂))]⟩,
       ⟨1, 0, [((((3 : K) * c₁)) / ((4 : K) * c₂))]⟩,
       ⟨1, 0, [(((7 : K)) / ((4 : K)))]⟩,
       ⟨1, -1, [(((-(3 : K) * c₁)) / ((16 : K) * c₂))]⟩,
       ⟨1, -2, [(((-c₁)) / ((32 : K) * c₂))]⟩,
       ⟨1, -1, [(((-c₁)) / ((48 : K) * c₂))]⟩,
       ⟨1, -1, [(((-c₁ * c₁)) / ((64 : K) * c₂ * c₂))]⟩,
       ⟨1, 0, [(((-(3 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ - (3 : K) * c₁ * c₁ * c₁ * c₁)) / ((16 : K) * c₂ * c₂ * c₂))]⟩,
       ⟨1, 0, [(((-(v₁ : K) * c₁ * c₁ * c₁ * c₁ - c₁ * c₁ * c₁ * c₁)) / ((16 : K) * c₂ * c₂ * c₂))]⟩,
       ⟨1, 0, [(((-(v₁ : K) * c₁ * c₁ * c₁ * c₁ - c₁ * c₁ * c₁ * c₁)) / ((48 : K) * c₂ * c₂ * c₂))]⟩,
       ⟨1, 0, [(((-(17 : K) * (v₁ : K) * c₁ * c₁ * c₁ - (17 : K) * c₁ * c₁ * c₁)) / ((48 : K) * c₂ * c₂))]⟩,
       ⟨1, 0, [(((-(17 : K) * (v₁ : K) * c₁ * c₁ * c₁ - (17 : K) * c₁ * c₁ * c₁)) / ((48 : K) * c₂ * c₂))]⟩,
       ⟨1, 0, [(((-(1 : K))) / ((3 : K)))]⟩,
       ⟨1, 0, [(((-(1 : K))) / ((9 : K)))]⟩,
       ⟨1, 0, [(((-(17 : K) * c₂)) / ((9 : K) * c₁))]⟩,
       ⟨1, 0, [(-(3 : K))]⟩,
       ⟨1, 0, [(-(9 : K))]⟩,
       ⟨1, 0, [(((-(9 : K) * c₁)) / ((17 : K) * c₂))]⟩,
       ⟨⟨1, 2, [(-(3 : K))]⟩, ⟨1, 2, [((3 : K) * c₁)]⟩, ⟨1, 1, [((((12 : K) * (v₁ : K) * c₁ + (12 : K) * c₁)) / (c₂))]⟩, ⟨1, 1, [(((-(12 : K) * (v₁ : K) * c₁ * c₁ - (12 : K) * c₁ * c₁)) / (c₂))]⟩⟩,
       ⟨⟨1, 0, [(((-(1 : K))) / ((3 : K)))]⟩, ⟨1, 0, [((((4 : K) * c₁)) / ((17 : K)))]⟩, ⟨1, 0, [(((3 : K)) / ((4 : K) * c₂))]⟩, ⟨1, 0, [(((-(9 : K) * c₁)) / ((17 : K) * c₂))]⟩⟩,
       ⟨⟨1, 0, [(((-(1 : K))) / ((9 : K)))]⟩, ⟨1, 0, [((c₁) / ((8 : K)))]⟩, ⟨1, -1, [(((-(17 : K))) / ((54 : K) * c₁))]⟩, ⟨1, -1, [(((17 : K)) / ((48 : K)))]⟩⟩⟩ := by
  dsimp (config := { zeta := true, beta := true, iota := true, proj := true }) only [B1StepStgCond]
  try generalize h__d1 : ((v₁ : K) + (1 : K)) = d__1 at *
  refine ⟨⟨by omega, by omega, by omega, by omega, by omega, by omega,
      by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
      by omega, by omega, by omega, by omega⟩,
     ⟨by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-4 : K) ≠ 0)) hc1) hv_nz1) (hc2))⟩, by b1_jp,
      (by b1_om), by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero ((by norm_num : (1 : K) ≠ 0)) (mul_ne_zero ((by norm_num : (6 : K) ≠ 0)) hc2))⟩, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hv_nz1) hc1) hc1) hc1) (mul_ne_zero ((by norm_num : (3 : K) ≠ 0)) hc2))⟩, by b1_jp,
      (by b1_om), by b1_jp⟩,
     ⟨⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-1 : K) ≠ 0)) hv_nz1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero ((by norm_num : (4 : K) ≠ 0)) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-1 : K) ≠ 0)) hv_nz1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero ((by norm_num : (4 : K) ≠ 0)) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-1 : K) ≠ 0)) hv_nz1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero ((by norm_num : (4 : K) ≠ 0)) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (4 : K) ≠ 0)) hv_nz1) hc1) hc1) (mul_ne_zero ((by norm_num : (3 : K) ≠ 0)) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (4 : K) ≠ 0)) hv_nz1) hc1) hc1) (mul_ne_zero ((by norm_num : (3 : K) ≠ 0)) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      by b1_jp,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero ((by norm_num : (-3 : K) ≠ 0)) hc1) (mul_ne_zero ((by norm_num : (16 : K) ≠ 0)) hc2)), by b1_om, by b1_om, by b1_eq⟩⟩,
     ⟨by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev⟩,
     ⟨by b1_jp, (by b1_om), by b1_jp, by b1_jp,
      by b1_jp, ⟨by b1_om, by b1_om, by b1_om, by b1_zto, by b1_nz_goal (div_ne_zero ((by norm_num : (7 : K) ≠ 0)) ((by norm_num : (4 : K) ≠ 0)))⟩, by b1_jp,
      by b1_jp, by b1_jp, ⟨by b1_om, by b1_om, by b1_om, by b1_zto, by b1_nz_goal (div_ne_zero (mul_ne_zero ((by norm_num : (-1 : K) ≠ 0)) hc1) (mul_ne_zero ((by norm_num : (48 : K) ≠ 0)) hc2))⟩, by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-1 : K) ≠ 0)) hv_nz1) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (16 : K) ≠ 0)) hc2) hc2) hc2))⟩, by b1_jp,
      (by b1_om), by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_zto, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-17 : K) ≠ 0)) hv_nz1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero ((by norm_num : (48 : K) ≠ 0)) hc2) hc2))⟩, by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-17 : K) ≠ 0)) hv_nz1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero ((by norm_num : (48 : K) ≠ 0)) hc2) hc2))⟩, by b1_jp⟩,
     ⟨⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (3 : K) ≠ 0)) hv_nz1) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (16 : K) ≠ 0)) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (3 : K) ≠ 0)) hv_nz1) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (16 : K) ≠ 0)) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (3 : K) ≠ 0)) hv_nz1) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (16 : K) ≠ 0)) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero ((by norm_num : (-1 : K) ≠ 0)) ((by norm_num : (3 : K) ≠ 0))), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero ((by norm_num : (-1 : K) ≠ 0)) ((by norm_num : (9 : K) ≠ 0))), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero ((by norm_num : (-17 : K) ≠ 0)) hc2) (mul_ne_zero ((by norm_num : (9 : K) ≠ 0)) hc1)), by b1_om, by b1_om, by b1_eq⟩,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp⟩⟩

set_option linter.unusedVariables false in
set_option maxHeartbeats 1200000 in
private theorem c2b_eq3_R2_cond {K : Type u} [Field K] [CharZero K]
    (v₁ v₂ v₃ : ℤ) {c₁ c₂ : K}
    (hc1 : c₁ ≠ 0) (hc2 : c₂ ≠ 0)
    (hv1 : 0 ≤ v₁)
    (hv2 : v₂ = v₁)
    (hv3 : v₃ = 3 * v₁ + 3)
    (hv_nz1 : ((v₁ : K) + (1 : K)) ≠ 0) :
    B1StepStgCond ⟨.XE (.TL), .XR, .XE (.TL), .XL, .XL, .XE (.TR), .XL, .XL, .XR, .XE (.TE 0), .XE (.TR), .XL, .XE (.TR), .XL, .XL, .XL⟩ (v₁) (v₁) (3 * v₁ + 3) c₁ c₂
      ⟨(-v₁ - 1), 0, (-v₁), 0⟩ ⟨(-v₁ + v₂ - v₃), (v₂ - v₃ + 1), (-v₁), 0⟩ ⟨(-v₃), (v₁ - v₃ + 1), (-v₁), 0⟩
      ⟨⟨4, 1, [(1 : K)]⟩, ⟨2, 1, [(((-c₁)) / ((2 : K)))]⟩, ⟨4, 0, [(((1 : K)) / (c₂))]⟩, ⟨3, 0, [(((-c₁)) / ((2 : K) * c₂))]⟩⟩
      ⟨⟨1, 0, [(((-(1 : K))) / ((3 : K)))]⟩, ⟨1, 0, [((((4 : K) * c₁)) / ((17 : K)))]⟩, ⟨1, 0, [(((3 : K)) / ((4 : K) * c₂))]⟩, ⟨1, 0, [(((-(9 : K) * c₁)) / ((17 : K) * c₂))]⟩⟩
      ⟨⟨1, 1, [(-(4 : K) * (v₁ : K) * c₁ - (4 : K) * c₁)]⟩, ⟨1, 1, [((4 : K) * (v₁ : K) * c₁ * c₁ + (4 : K) * c₁ * c₁)]⟩, ⟨1, 1, [(((-(4 : K) * c₁)) / (c₂ * c₂))]⟩, ⟨1, 1, [((((4 : K) * c₁ * c₁)) / (c₂ * c₂))]⟩⟩
      ⟨(-v₁ - 1), (v₁ - v₂), (-v₂), (2 * v₁ - 2 * v₂)⟩ ⟨(-v₁ + v₂ - v₃), (2 * v₁ - v₃ + 2), (-2 * v₁ - 1), (v₁ - v₂)⟩ ⟨(-2 * v₁ + 2 * v₂ - v₃), (-v₁ + 2 * v₂ - v₃ + 1), (-2 * v₁ + v₂), (-v₁ + v₂)⟩
      ⟨⟨1, 1, [(((-c₁)) / ((2 : K) * c₂))]⟩,
       ⟨1, 0, [((((3 : K) * c₁)) / ((17 : K) * c₂))]⟩,
       ⟨1, 2, [(((-(16 : K) * (v₁ : K) * c₁ * c₁ * c₁ - (16 : K) * c₁ * c₁ * c₁)) / (c₂ * c₂))]⟩,
       ⟨1, 1, [(((-(1 : K))) / ((3 : K)))]⟩,
       ⟨1, 1, [(((-(4 : K) * (v₁ : K) * c₁ - (4 : K) * c₁)) / (c₂))]⟩,
       ⟨1, 2, [((((3 : K) * c₁ * c₁)) / (c₂ * c₂ * c₂))]⟩,
       ⟨1, 1, [((((2 : K) * c₁ * c₁)) / (c₂ * c₂ * c₂))]⟩,
       ⟨1, 1, [(((-(36 : K) * c₁ * c₁ * c₁)) / ((17 : K) * c₂ * c₂ * c₂))]⟩,
       ⟨1, 2, [(((-(2 : K) * (v₁ : K) * c₁ * c₁ - (2 : K) * c₁ * c₁)) / ((3 : K) * c₂))]⟩,
       ⟨1, 2, [(((-(72 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (72 : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / ((17 : K) * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 2, [(((-(6 : K) * c₁ * c₁ * c₁ * c₁)) / ((17 : K) * c₂ * c₂ * c₂))]⟩,
       ⟨1, 2, [((((12 : K) * (v₁ : K) * c₁ * c₁ * c₁ + (12 : K) * c₁ * c₁ * c₁)) / ((17 : K) * c₂))]⟩,
       ⟨1, 1, [(((-(8 : K) * (v₁ : K) * c₁ * c₁ * c₁ - (8 : K) * c₁ * c₁ * c₁)) / ((17 : K) * c₂))]⟩,
       ⟨1, 3, [((((24 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (24 : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / ((17 : K) * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 1, [((c₁) / ((6 : K)))]⟩,
       ⟨1, 1, [((((2 : K) * (v₁ : K) * c₁ * c₁ + (2 : K) * c₁ * c₁)) / (c₂))]⟩,
       ⟨1, -2, [(((c₂ * c₂ * c₂)) / ((3 : K) * c₁ * c₁))]⟩,
       ⟨1, 0, [(((-(18 : K) * c₁)) / ((17 : K)))]⟩,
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
       ⟨1, 1, [(((-(4 : K) * (v₁ : K) * c₁ * c₁ - (4 : K) * c₁ * c₁)) / (c₂))]⟩,
       ⟨1, 1, [(-(4 : K) * (v₁ : K) * c₁ - (4 : K) * c₁)]⟩,
       ⟨1, 2, [((((8 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ + (16 : K) * (v₁ : K) * c₁ * c₁ * c₁ + (8 : K) * c₁ * c₁ * c₁)) / (c₂))]⟩,
       ⟨1, 2, [((((3 : K) * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂))]⟩,
       ⟨1, 2, [((((3 : K) * c₁ * c₁)) / (c₂ * c₂))]⟩,
       ⟨1, 1, [(((-(36 : K) * c₁ * c₁ * c₁)) / ((17 : K) * c₂ * c₂ * c₂))]⟩,
       ⟨1, 2, [(((-(72 : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / ((17 : K) * c₂ * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 1, [(((-(2 : K) * c₁ * c₁ * c₁)) / ((17 : K) * c₂ * c₂ * c₂))]⟩,
       ⟨1, 3, [(((-(6 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / ((17 : K) * c₂ * c₂ * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 4, [(((-(216 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (216 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / ((17 : K) * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 4, [(((-(24 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (24 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / ((17 : K) * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 4, [(((-(12 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (12 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / ((17 : K) * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 4, [(((-(216 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (216 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / ((17 : K) * c₂ * c₂ * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 4, [(((-(216 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (216 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / ((17 : K) * c₂ * c₂ * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 0, [(((-(1 : K))) / ((9 : K)))]⟩,
       ⟨1, 0, [(((-(1 : K))) / ((18 : K)))]⟩,
       ⟨1, 0, [(((-c₂)) / (c₁))]⟩,
       ⟨1, 0, [(-(9 : K))]⟩,
       ⟨1, 0, [(-(18 : K))]⟩,
       ⟨1, 0, [(((-c₁)) / (c₂))]⟩,
       ⟨⟨1, 1, [(3 : K)]⟩, ⟨1, 1, [(-(3 : K) * c₁)]⟩, ⟨1, 1, [((((36 : K) * (v₁ : K) * c₁ + (36 : K) * c₁)) / (c₂))]⟩, ⟨1, 1, [(((-(36 : K) * (v₁ : K) * c₁ * c₁ - (36 : K) * c₁ * c₁)) / (c₂))]⟩⟩,
       ⟨⟨1, 0, [(((-(1 : K))) / ((9 : K)))]⟩, ⟨1, -2, [(((c₂ * c₂)) / ((27 : K) * c₁))]⟩, ⟨1, 2, [((((3 : K) * c₁ * c₁)) / (c₂ * c₂ * c₂))]⟩, ⟨1, 0, [(((-c₁)) / (c₂))]⟩⟩,
       ⟨⟨1, 0, [(((-(1 : K))) / ((18 : K)))]⟩, ⟨1, 0, [((c₁) / ((17 : K)))]⟩, ⟨1, 1, [(((-(2 : K) * c₁)) / (c₂ * c₂))]⟩, ⟨1, 1, [((((36 : K) * c₁ * c₁)) / ((17 : K) * c₂ * c₂))]⟩⟩⟩ := by
  dsimp (config := { zeta := true, beta := true, iota := true, proj := true }) only [B1StepStgCond]
  try generalize h__d1 : ((v₁ : K) + (1 : K)) = d__1 at *
  refine ⟨⟨by omega, by omega, by omega, by omega, by omega, by omega,
      by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
      by omega, by omega, by omega, by omega⟩,
     ⟨by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-4 : K) ≠ 0)) hc1) hv_nz1) (hc2))⟩, by b1_jp,
      (by b1_om), by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (2 : K) ≠ 0)) hc1) hc1) (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2))⟩, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-8 : K) ≠ 0)) hv_nz1) hc1) hc1) hc1) (mul_ne_zero ((by norm_num : (17 : K) ≠ 0)) hc2))⟩, by b1_jp,
      (by b1_om), by b1_jp⟩,
     ⟨⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (24 : K) ≠ 0)) hv_nz1) hc1) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (17 : K) ≠ 0)) hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (24 : K) ≠ 0)) hv_nz1) hc1) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (17 : K) ≠ 0)) hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (24 : K) ≠ 0)) hv_nz1) hc1) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (17 : K) ≠ 0)) hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-2 : K) ≠ 0)) hv_nz1) hc1) hc1) (mul_ne_zero ((by norm_num : (3 : K) ≠ 0)) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-2 : K) ≠ 0)) hv_nz1) hc1) hc1) (mul_ne_zero ((by norm_num : (3 : K) ≠ 0)) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      by b1_jp,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-36 : K) ≠ 0)) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (17 : K) ≠ 0)) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩⟩,
     ⟨by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev⟩,
     ⟨by b1_jp, (by b1_om), by b1_jp, by b1_jp,
      by b1_jp, (by b1_om), by b1_jp,
      by b1_jp, by b1_jp, ⟨by b1_om, by b1_om, by b1_om, by b1_zto, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-2 : K) ≠ 0)) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (17 : K) ≠ 0)) hc2) hc2) hc2))⟩, by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-6 : K) ≠ 0)) hc1) hc1) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (17 : K) ≠ 0)) hc2) hc2) hc2) hc2) hc2) hc2))⟩, by b1_jp,
      (by b1_om), by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-24 : K) ≠ 0)) hv_nz1) hc1) hc1) hc1) hc1) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (17 : K) ≠ 0)) hc2) hc2) hc2) hc2) hc2) hc2) hc2))⟩, by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp⟩,
     ⟨⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (216 : K) ≠ 0)) hv_nz1) hc1) hc1) hc1) hc1) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (17 : K) ≠ 0)) hc2) hc2) hc2) hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (216 : K) ≠ 0)) hv_nz1) hc1) hc1) hc1) hc1) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (17 : K) ≠ 0)) hc2) hc2) hc2) hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (216 : K) ≠ 0)) hv_nz1) hc1) hc1) hc1) hc1) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (17 : K) ≠ 0)) hc2) hc2) hc2) hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero ((by norm_num : (-1 : K) ≠ 0)) ((by norm_num : (9 : K) ≠ 0))), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero ((by norm_num : (-1 : K) ≠ 0)) ((by norm_num : (18 : K) ≠ 0))), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero ((by norm_num : (-1 : K) ≠ 0)) hc2) (hc1)), by b1_om, by b1_om, by b1_eq⟩,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp⟩⟩

set_option linter.unusedVariables false in
set_option maxHeartbeats 1200000 in
private theorem c2b_eq3_R3_cond {K : Type u} [Field K] [CharZero K]
    (v₁ v₂ v₃ : ℤ) {c₁ c₂ : K}
    (hc1 : c₁ ≠ 0) (hc2 : c₂ ≠ 0)
    (hv1 : 0 ≤ v₁)
    (hv2 : v₂ = v₁)
    (hv3 : v₃ = 3 * v₁ + 3)
    (hv_nz1 : ((v₁ : K) + (1 : K)) ≠ 0) :
    B1StepStgCond ⟨.XE (.TL), .XR, .XE (.TL), .XL, .XL, .XE (.TR), .XL, .XL, .XL, .XE (.TE 0), .XR, .XL, .XR, .XL, .XE (.TE 0), .XL⟩ (v₁) (v₁) (3 * v₁ + 3) c₁ c₂
      ⟨(-v₁ - 1), (v₁ - v₂), (-v₂), (2 * v₁ - 2 * v₂)⟩ ⟨(-v₁ - v₂ + v₃ - 2), (-v₁ + v₃ - 1), (-v₂), 0⟩ ⟨(-2 * v₁ + v₃ - 2), (-v₁ + v₃ - 1), (-v₁ + v₃), v₃⟩
      ⟨⟨1, 1, [(3 : K)]⟩, ⟨1, 1, [(-(3 : K) * c₁)]⟩, ⟨1, 1, [((((36 : K) * (v₁ : K) * c₁ + (36 : K) * c₁)) / (c₂))]⟩, ⟨1, 1, [(((-(36 : K) * (v₁ : K) * c₁ * c₁ - (36 : K) * c₁ * c₁)) / (c₂))]⟩⟩
      ⟨⟨1, 2, [(-(3 : K))]⟩, ⟨1, 2, [((3 : K) * c₁)]⟩, ⟨1, 1, [((((12 : K) * (v₁ : K) * c₁ + (12 : K) * c₁)) / (c₂))]⟩, ⟨1, 1, [(((-(12 : K) * (v₁ : K) * c₁ * c₁ - (12 : K) * c₁ * c₁)) / (c₂))]⟩⟩
      ⟨⟨1, 1, [(((-(3 : K))) / ((2 : K) * c₁ * ((v₁ : K) + (1 : K))))]⟩, ⟨1, 1, [(((3 : K)) / ((2 : K) * ((v₁ : K) + (1 : K))))]⟩, ⟨1, 0, [(((-(3 : K))) / ((4 : K) * c₁ * c₂ * ((v₁ : K) + (1 : K))))]⟩, ⟨1, 0, [(((3 : K)) / ((4 : K) * c₂ * ((v₁ : K) + (1 : K))))]⟩⟩
      ⟨(-v₁ - 2 * v₂ + 2 * v₃ - 3), (-2 * v₂ + 2 * v₃ - 2), (-v₁ - 2 * v₂ + 2 * v₃ - 2), (-2 * v₂ + 2 * v₃ - 2)⟩ ⟨(-v₁ + v₂ - v₃), (v₂ - v₃ + 1), (-v₁ - v₂ + v₃ - 1), (-v₂ + v₃ - 1)⟩ ⟨(-v₃), (-v₁ + 2 * v₂ - v₃ + 1), (v₁ - v₂ + 1), (v₂ + 1)⟩
      ⟨⟨1, 2, [(((-(108 : K) * (v₁ : K) * c₁ * c₁ - (108 : K) * c₁ * c₁)) / (c₂))]⟩,
       ⟨1, 3, [((((36 : K) * (v₁ : K) * c₁ * c₁ + (36 : K) * c₁ * c₁)) / (c₂))]⟩,
       ⟨1, 1, [(((-(9 : K))) / ((8 : K) * c₁ * c₂ * ((v₁ : K) + (1 : K)) * ((v₁ : K) + (1 : K))))]⟩,
       ⟨1, 3, [(-(9 : K))]⟩,
       ⟨1, 2, [(((-(54 : K))) / (c₂))]⟩,
       ⟨1, 2, [((((27 : K) * c₁)) / (c₂ * c₂))]⟩,
       ⟨1, 1, [((((27 : K) * c₁)) / (c₂ * c₂))]⟩,
       ⟨1, 1, [(((-(9 : K) * c₁ * c₁)) / (c₂ * c₂))]⟩,
       ⟨1, 5, [(((-(486 : K) * c₁)) / (c₂))]⟩,
       ⟨1, 3, [(((-(486 : K) * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂))]⟩,
       ⟨1, 4, [(((-(81 : K) * c₁ * c₁ * c₁)) / (c₂ * c₂))]⟩,
       ⟨1, 5, [((((162 : K) * c₁ * c₁)) / (c₂))]⟩,
       ⟨1, 4, [(((-(162 : K) * c₁ * c₁)) / (c₂))]⟩,
       ⟨1, 6, [((((4374 : K) * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂))]⟩,
       ⟨1, 3, [((9 : K) * c₁)]⟩,
       ⟨1, 2, [((((54 : K) * c₁)) / (c₂))]⟩,
       ⟨1, -2, [(((c₂ * c₂)) / ((27 : K) * c₁))]⟩,
       ⟨1, 0, [(((-c₁)) / ((3 : K)))]⟩,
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
       ⟨1, 2, [(((-(54 : K) * c₁)) / (c₂))]⟩,
       ⟨1, 2, [(-(54 : K))]⟩,
       ⟨1, 4, [((((2916 : K) * c₁)) / (c₂))]⟩,
       ⟨1, 2, [((((27 : K) * c₁ * c₁)) / (c₂ * c₂))]⟩,
       ⟨1, 0, [(1 : K)]⟩,
       ⟨1, 1, [(((-(9 : K) * c₁ * c₁)) / (c₂ * c₂))]⟩,
       ⟨1, 2, [(((-(243 : K) * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂))]⟩,
       ⟨1, 1, [((((18 : K) * c₁ * c₁)) / (c₂ * c₂))]⟩,
       ⟨1, 3, [((((486 : K) * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 5, [(((-(13122 : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 5, [((((26244 : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 5, [((((26244 : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 3, [(((-(1458 : K) * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂))]⟩,
       ⟨1, 3, [(((-(1458 : K) * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂))]⟩,
       ⟨1, 0, [(2 : K)]⟩,
       ⟨1, 0, [(2 : K)]⟩,
       ⟨1, -2, [(((-c₂ * c₂)) / ((9 : K) * c₁ * c₁))]⟩,
       ⟨1, 0, [(((1 : K)) / ((2 : K)))]⟩,
       ⟨1, 0, [(((1 : K)) / ((2 : K)))]⟩,
       ⟨1, 2, [(((-(9 : K) * c₁ * c₁)) / (c₂ * c₂))]⟩,
       ⟨⟨1, 3, [(((-(9 : K))) / ((2 : K)))]⟩, ⟨1, 3, [((((9 : K) * c₁)) / ((2 : K)))]⟩, ⟨1, 2, [(((-(27 : K))) / (c₂))]⟩, ⟨1, 2, [((((27 : K) * c₁)) / (c₂))]⟩⟩,
       ⟨⟨1, 0, [(2 : K)]⟩, ⟨1, 0, [(((-(2 : K) * c₁)) / ((3 : K)))]⟩, ⟨1, 2, [((((27 : K) * c₁)) / (c₂ * c₂))]⟩, ⟨1, 2, [(((-(9 : K) * c₁ * c₁)) / (c₂ * c₂))]⟩⟩,
       ⟨⟨1, 0, [(2 : K)]⟩, ⟨1, 0, [(((-(2 : K) * c₁)) / ((3 : K)))]⟩, ⟨1, -1, [(((-(3 : K))) / (c₁))]⟩, ⟨1, -1, [(1 : K)]⟩⟩⟩ := by
  dsimp (config := { zeta := true, beta := true, iota := true, proj := true }) only [B1StepStgCond]
  try generalize h__d1 : ((v₁ : K) + (1 : K)) = d__1 at *
  refine ⟨⟨by omega, by omega, by omega, by omega, by omega, by omega,
      by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
      by omega, by omega, by omega, by omega⟩,
     ⟨by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero ((by norm_num : (-54 : K) ≠ 0)) (hc2))⟩, by b1_jp,
      (by b1_om), by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero ((by norm_num : (27 : K) ≠ 0)) hc1) (mul_ne_zero (hc2) hc2))⟩, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-162 : K) ≠ 0)) hc1) hc1) (hc2))⟩, by b1_jp,
      (by b1_om), by b1_jp⟩,
     ⟨⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (4374 : K) ≠ 0)) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (4374 : K) ≠ 0)) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (4374 : K) ≠ 0)) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero ((by norm_num : (-486 : K) ≠ 0)) hc1) (hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero ((by norm_num : (-486 : K) ≠ 0)) hc1) (hc2)), by b1_om, by b1_om, by b1_eq⟩,
      by b1_jp,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-9 : K) ≠ 0)) hc1) hc1) (mul_ne_zero (hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩⟩,
     ⟨by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev⟩,
     ⟨by b1_jp, (by b1_om), by b1_jp, by b1_jp,
      by b1_jp, (by b1_om), by b1_jp,
      by b1_jp, by b1_jp, ⟨by b1_om, by b1_om, by b1_om, by b1_zto, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (18 : K) ≠ 0)) hc1) hc1) (mul_ne_zero (hc2) hc2))⟩, by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_zto, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-1458 : K) ≠ 0)) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2))⟩, by b1_jp,
      (by b1_om), by b1_jp⟩,
     ⟨⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (13122 : K) ≠ 0)) hc1) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (13122 : K) ≠ 0)) hc1) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (13122 : K) ≠ 0)) hc1) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (by norm_num : (2 : K) ≠ 0), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (by norm_num : (2 : K) ≠ 0), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-1 : K) ≠ 0)) hc2) hc2) (mul_ne_zero (mul_ne_zero ((by norm_num : (9 : K) ≠ 0)) hc1) hc1)), by b1_om, by b1_om, by b1_eq⟩,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp⟩⟩

set_option maxHeartbeats 1600000 in
theorem classB1_c2b_eq3_norm {K : Type u} [Field K] [CharZero K]
    {F₀ F₁ F₂ F₃ : RatFunc K} {v₁ v₂ v₃ : ℤ} {c₁ c₂ : K}
    (hc1 : c₁ ≠ 0) (hc2 : c₂ ≠ 0)
    (hF₀ : HasOrdVal F₀ 0 1) (hF₁ : HasOrdVal F₁ v₁ c₁)
    (hF₂ : HasOrdVal F₂ v₂ c₂) (hF₃ : HasOrdVal F₃ v₃ 1)
    (hv1 : 0 ≤ v₁) (hv2 : v₂ = v₁) (hv3 : v₃ = 3 * v₁ + 3) :
    B1NormGoal F₀ F₁ F₂ F₃ := by
  rw [hv2] at hF₂
  rw [hv3] at hF₃
  have hv_nz1 : ((v₁ : K) + (1 : K)) ≠ 0 := by
    have heq : ((v₁ : K) + (1 : K)) = (((v₁ + (1 : ℤ)) : ℤ) : K) := by push_cast; all_goals ring
    rw [heq]; exact Int.cast_ne_zero.mpr (by omega)
  have hcM0 := c2b_eq3_M0_cond v₁ v₂ v₃ hc1 hc2 hv1 hv2 hv3 hv_nz1
  have hM0 := mkB1CurveBlockD_xtK hF₀ hF₁ hF₂ hF₃ 4 (by b1_om) (-v₁) (-v₁ - 1) 1 (by b1_om) 0 1
    (C_k := (((1 : K)) / (c₂))) (A_k := (1 : K)) (div_ne_zero ((by norm_num : (1 : K) ≠ 0)) (hc2)) (by norm_num : (1 : K) ≠ 0) (.XE (.TE 0)) (.XL) hcM0.1 hcM0.2.1
    0 0 _ _ (by b1_om) (by b1_om) hcM0.2.2.1 hcM0.2.2.2
  have hcM1 := c2b_eq3_M1_cond v₁ v₂ v₃ hc1 hc2 hv1 hv2 hv3 hv_nz1
  have hM1 := mkB1CurveBlockD_xtK hF₀ hF₁ hF₂ hF₃ 4 (by b1_om) (-v₁) (-v₁ - 1) 1 (by b1_om) 0 1
    (C_k := (((2 : K)) / (c₂))) (A_k := (1 : K)) (div_ne_zero ((by norm_num : (2 : K) ≠ 0)) (hc2)) (by norm_num : (1 : K) ≠ 0) (.XE (.TE 0)) (.XL) hcM1.1 hcM1.2.1
    0 0 _ _ (by b1_om) (by b1_om) hcM1.2.2.1 hcM1.2.2.2
  have hcM2 := c2b_eq3_M2_cond v₁ v₂ v₃ hc1 hc2 hv1 hv2 hv3 hv_nz1
  have hM2 := mkB1CurveBlockD_xtK hF₀ hF₁ hF₂ hF₃ 4 (by b1_om) (-v₁) (-v₁ - 1) 1 (by b1_om) 0 1
    (C_k := (((1 : K)) / (c₂))) (A_k := (2 : K)) (div_ne_zero ((by norm_num : (1 : K) ≠ 0)) (hc2)) (by norm_num : (2 : K) ≠ 0) (.XE (.TE 0)) (.XL) hcM2.1 hcM2.2.1
    0 0 _ _ (by b1_om) (by b1_om) hcM2.2.2.1 hcM2.2.2.2
  have hcM3 := c2b_eq3_M3_cond v₁ v₂ v₃ hc1 hc2 hv1 hv2 hv3 hv_nz1
  have hM3 := mkB1CurveBlockD_xtK hF₀ hF₁ hF₂ hF₃ 4 (by b1_om) (-v₁) (-v₁ - 1) 1 (by b1_om) 0 1
    (C_k := (((3 : K)) / (c₂))) (A_k := (1 : K)) (div_ne_zero ((by norm_num : (3 : K) ≠ 0)) (hc2)) (by norm_num : (1 : K) ≠ 0) (.XE (.TE 0)) (.XL) hcM3.1 hcM3.2.1
    0 0 _ _ (by b1_om) (by b1_om) hcM3.2.2.1 hcM3.2.2.2
  have hcM4 := c2b_eq3_M4_cond v₁ v₂ v₃ hc1 hc2 hv1 hv2 hv3 hv_nz1
  have hM4 := mkB1CurveBlockD_xtK hF₀ hF₁ hF₂ hF₃ 4 (by b1_om) (-v₁) (-v₁ - 1) 1 (by b1_om) 0 1
    (C_k := (((1 : K)) / (c₂))) (A_k := (3 : K)) (div_ne_zero ((by norm_num : (1 : K) ≠ 0)) (hc2)) (by norm_num : (3 : K) ≠ 0) (.XE (.TE 0)) (.XL) hcM4.1 hcM4.2.1
    0 0 _ _ (by b1_om) (by b1_om) hcM4.2.2.1 hcM4.2.2.2
  have hcM5 := c2b_eq3_M5_cond v₁ v₂ v₃ hc1 hc2 hv1 hv2 hv3 hv_nz1
  have hM5 := mkB1CurveBlockD_xtK hF₀ hF₁ hF₂ hF₃ 4 (by b1_om) 1 0 1 (by b1_om) 0 1
    (C_k := (((2 : K)) / (c₂))) (A_k := (3 : K)) (div_ne_zero ((by norm_num : (2 : K) ≠ 0)) (hc2)) (by norm_num : (3 : K) ≠ 0) (.XL) (.XL) hcM5.1 hcM5.2.1
    (v₁ + 1) (v₁ + 1) _ _ (by b1_om) (by b1_om) hcM5.2.2.1 hcM5.2.2.2
  have hL0 := b1_step_ord_xt_staged hF₀ hF₁ hF₂ hF₃ hM0.2.2 hM1.2.2 hM2.2.2 _ _ _ _ _ (c2b_eq3_L0_cond v₁ v₂ v₃ hc1 hc2 hv1 hv2 hv3 hv_nz1)
  have hL1 := b1_step_ord_xt_staged hF₀ hF₁ hF₂ hF₃ hL0.2.1 hM3.2.2 hM4.2.2 _ _ _ _ _ (c2b_eq3_L1_cond v₁ v₂ v₃ hc1 hc2 hv1 hv2 hv3 hv_nz1)
  have hL2 := b1_step_ord_xt_staged hF₀ hF₁ hF₂ hF₃ hL0.2.2.1 hL1.2.2.1 hM5.2.2 _ _ _ _ _ (c2b_eq3_L2_cond v₁ v₂ v₃ hc1 hc2 hv1 hv2 hv3 hv_nz1)
  have hL3 := b1_step_ord_xt_staged hF₀ hF₁ hF₂ hF₃ hL0.2.2.2 hL1.2.2.2 hL2.2.2.2 _ _ _ _ _ (c2b_eq3_L3_cond v₁ v₂ v₃ hc1 hc2 hv1 hv2 hv3 hv_nz1)
  have hR0 := b1_step_ord_xt_staged hF₀ hF₁ hF₂ hF₃ hM2.2.2 hM4.2.2 hM5.2.2 _ _ _ _ _ (c2b_eq3_R0_cond v₁ v₂ v₃ hc1 hc2 hv1 hv2 hv3 hv_nz1)
  have hR1 := b1_step_ord_xt_staged hF₀ hF₁ hF₂ hF₃ hM1.2.2 hM3.2.2 hR0.2.2.2 _ _ _ _ _ (c2b_eq3_R1_cond v₁ v₂ v₃ hc1 hc2 hv1 hv2 hv3 hv_nz1)
  have hR2 := b1_step_ord_xt_staged hF₀ hF₁ hF₂ hF₃ hM0.2.2 hR1.2.2.1 hR0.2.2.1 _ _ _ _ _ (c2b_eq3_R2_cond v₁ v₂ v₃ hc1 hc2 hv1 hv2 hv3 hv_nz1)
  have hR3 := b1_step_ord_xt_staged hF₀ hF₁ hF₂ hF₃ hR2.2.1 hR1.2.1 hR0.2.1 _ _ _ _ _ (c2b_eq3_R3_cond v₁ v₂ v₃ hc1 hc2 hv1 hv2 hv3 hv_nz1)
  refine finish_xt_chamber ⟨hM0.1, hM0.2.1⟩ ⟨hM1.1, hM1.2.1⟩ ⟨hM2.1, hM2.2.1⟩
    ⟨hM3.1, hM3.2.1⟩ ⟨hM4.1, hM4.2.1⟩ ⟨hM5.1, hM5.2.1⟩
    hL0.1 hL1.1 hL2.1 hL3.1 hR0.1 hR1.1 hR2.1 hR3.1 2 0 1 ?_
  simp only [leftPath, rightPath, step₁₂₃, step₁₂₄, step₁₃₄, step₂₃₄, onTriple, readTriple,
    Function.update_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Fin.isValue, Fin.reduceEq, ↓reduceIte]
  exact pgl2_of_ord_neK hL3.2.1 hR3.2.2.2 0 1 (by dsimp; omega)

set_option linter.unusedVariables false in
private theorem c2b_gt3_M0_cond {K : Type u} [Field K] [CharZero K]
    (v₁ v₂ v₃ : ℤ) {c₁ c₂ : K}
    (hc1 : c₁ ≠ 0) (hc2 : c₂ ≠ 0)
    (hv1 : 0 ≤ v₁)
    (hv2 : v₂ = v₁)
    (hlo : 3 * v₁ + 3 < v₃)
    (hv_nz1 : ((v₁ : K) + (1 : K)) ≠ 0)
    (hv_nz2 : ((v₁ : K) - ((2 : K) * (v₃ : K)) + (1 : K)) ≠ 0) :
    XTCondQ (.XE (.TE 0)) 0 ((v₁) * 1 + (-v₁)) ⟨4, 0, [1]⟩ ⟨4, 0, [c₂ * ((((1 : K)) / (c₂)))]⟩ ∧
    XTCondQ (.XL) (match (.XE (.TE 0) : XTMode) with | .XL => 0 | .XR => (v₁) * 1 + (-v₁) | .XE _ => 0) ((v₃) * 1 + (-v₁ - 1))
      (xtAddJ (.XE (.TE 0)) ⟨4, 0, [1]⟩ ⟨4, 0, [c₂ * ((((1 : K)) / (c₂)))]⟩) ⟨4, 1, [(1 : K)]⟩ ∧
    JPDivOK ⟨4, 0, [-(c₁ * ((((1 : K)) / (c₂))))]⟩ (xtAddJ (.XL) (xtAddJ (.XE (.TE 0)) ⟨4, 0, [1]⟩ ⟨4, 0, [c₂ * ((((1 : K)) / (c₂)))]⟩) ⟨4, 1, [(1 : K)]⟩) ⟨3, 0, [(((-c₁)) / ((2 : K) * c₂))]⟩ ∧
    JPDivOK (jpMul ⟨4, 1, [(1 : K)]⟩ ⟨3, 0, [(((-c₁)) / ((2 : K) * c₂))]⟩) ⟨4, 0, [(((1 : K)) / (c₂))]⟩ ⟨2, 1, [(((-c₁)) / ((2 : K)))]⟩ := by
  try generalize h__d1 : ((v₁ : K) + (1 : K)) = d__1 at *
  try generalize h__d2 : ((v₁ : K) - ((2 : K) * (v₃ : K)) + (1 : K)) = d__2 at *
  refine ⟨⟨by b1_om, by b1_om, by b1_om, by b1_zto, by b1_nz_goal (by norm_num : (2 : K) ≠ 0)⟩, (by b1_om),
    ⟨by b1_om, by b1_nz_goal (by norm_num : (2 : K) ≠ 0), by b1_om, by b1_om, by b1_eq⟩,
    ⟨by b1_om, by b1_nz_goal (div_ne_zero ((by norm_num : (1 : K) ≠ 0)) (hc2)), by b1_om, by b1_om, by b1_eq⟩⟩

set_option linter.unusedVariables false in
private theorem c2b_gt3_M1_cond {K : Type u} [Field K] [CharZero K]
    (v₁ v₂ v₃ : ℤ) {c₁ c₂ : K}
    (hc1 : c₁ ≠ 0) (hc2 : c₂ ≠ 0)
    (hv1 : 0 ≤ v₁)
    (hv2 : v₂ = v₁)
    (hlo : 3 * v₁ + 3 < v₃)
    (hv_nz1 : ((v₁ : K) + (1 : K)) ≠ 0)
    (hv_nz2 : ((v₁ : K) - ((2 : K) * (v₃ : K)) + (1 : K)) ≠ 0) :
    XTCondQ (.XE (.TE 0)) 0 ((v₁) * 1 + (-v₁)) ⟨4, 0, [1]⟩ ⟨4, 0, [c₂ * ((((2 : K)) / (c₂)))]⟩ ∧
    XTCondQ (.XL) (match (.XE (.TE 0) : XTMode) with | .XL => 0 | .XR => (v₁) * 1 + (-v₁) | .XE _ => 0) ((v₃) * 1 + (-v₁ - 1))
      (xtAddJ (.XE (.TE 0)) ⟨4, 0, [1]⟩ ⟨4, 0, [c₂ * ((((2 : K)) / (c₂)))]⟩) ⟨4, 1, [(1 : K)]⟩ ∧
    JPDivOK ⟨4, 0, [-(c₁ * ((((2 : K)) / (c₂))))]⟩ (xtAddJ (.XL) (xtAddJ (.XE (.TE 0)) ⟨4, 0, [1]⟩ ⟨4, 0, [c₂ * ((((2 : K)) / (c₂)))]⟩) ⟨4, 1, [(1 : K)]⟩) ⟨3, 0, [(((-(2 : K) * c₁)) / ((3 : K) * c₂))]⟩ ∧
    JPDivOK (jpMul ⟨4, 1, [(1 : K)]⟩ ⟨3, 0, [(((-(2 : K) * c₁)) / ((3 : K) * c₂))]⟩) ⟨4, 0, [(((2 : K)) / (c₂))]⟩ ⟨3, 1, [(((-c₁)) / ((3 : K)))]⟩ := by
  try generalize h__d1 : ((v₁ : K) + (1 : K)) = d__1 at *
  try generalize h__d2 : ((v₁ : K) - ((2 : K) * (v₃ : K)) + (1 : K)) = d__2 at *
  refine ⟨⟨by b1_om, by b1_om, by b1_om, by b1_zto, by b1_nz_goal (by norm_num : (3 : K) ≠ 0)⟩, (by b1_om),
    ⟨by b1_om, by b1_nz_goal (by norm_num : (3 : K) ≠ 0), by b1_om, by b1_om, by b1_eq⟩,
    ⟨by b1_om, by b1_nz_goal (div_ne_zero ((by norm_num : (2 : K) ≠ 0)) (hc2)), by b1_om, by b1_om, by b1_eq⟩⟩

set_option linter.unusedVariables false in
private theorem c2b_gt3_M2_cond {K : Type u} [Field K] [CharZero K]
    (v₁ v₂ v₃ : ℤ) {c₁ c₂ : K}
    (hc1 : c₁ ≠ 0) (hc2 : c₂ ≠ 0)
    (hv1 : 0 ≤ v₁)
    (hv2 : v₂ = v₁)
    (hlo : 3 * v₁ + 3 < v₃)
    (hv_nz1 : ((v₁ : K) + (1 : K)) ≠ 0)
    (hv_nz2 : ((v₁ : K) - ((2 : K) * (v₃ : K)) + (1 : K)) ≠ 0) :
    XTCondQ (.XE (.TE 0)) 0 ((v₁) * 1 + (-v₁)) ⟨4, 0, [1]⟩ ⟨4, 0, [c₂ * ((((1 : K)) / (c₂)))]⟩ ∧
    XTCondQ (.XL) (match (.XE (.TE 0) : XTMode) with | .XL => 0 | .XR => (v₁) * 1 + (-v₁) | .XE _ => 0) ((v₃) * 1 + (-v₁ - 1))
      (xtAddJ (.XE (.TE 0)) ⟨4, 0, [1]⟩ ⟨4, 0, [c₂ * ((((1 : K)) / (c₂)))]⟩) ⟨4, 1, [(2 : K)]⟩ ∧
    JPDivOK ⟨4, 0, [-(c₁ * ((((1 : K)) / (c₂))))]⟩ (xtAddJ (.XL) (xtAddJ (.XE (.TE 0)) ⟨4, 0, [1]⟩ ⟨4, 0, [c₂ * ((((1 : K)) / (c₂)))]⟩) ⟨4, 1, [(2 : K)]⟩) ⟨3, 0, [(((-c₁)) / ((2 : K) * c₂))]⟩ ∧
    JPDivOK (jpMul ⟨4, 1, [(2 : K)]⟩ ⟨3, 0, [(((-c₁)) / ((2 : K) * c₂))]⟩) ⟨4, 0, [(((1 : K)) / (c₂))]⟩ ⟨3, 1, [(-c₁)]⟩ := by
  try generalize h__d1 : ((v₁ : K) + (1 : K)) = d__1 at *
  try generalize h__d2 : ((v₁ : K) - ((2 : K) * (v₃ : K)) + (1 : K)) = d__2 at *
  refine ⟨⟨by b1_om, by b1_om, by b1_om, by b1_zto, by b1_nz_goal (by norm_num : (2 : K) ≠ 0)⟩, (by b1_om),
    ⟨by b1_om, by b1_nz_goal (by norm_num : (2 : K) ≠ 0), by b1_om, by b1_om, by b1_eq⟩,
    ⟨by b1_om, by b1_nz_goal (div_ne_zero ((by norm_num : (1 : K) ≠ 0)) (hc2)), by b1_om, by b1_om, by b1_eq⟩⟩

set_option linter.unusedVariables false in
private theorem c2b_gt3_M3_cond {K : Type u} [Field K] [CharZero K]
    (v₁ v₂ v₃ : ℤ) {c₁ c₂ : K}
    (hc1 : c₁ ≠ 0) (hc2 : c₂ ≠ 0)
    (hv1 : 0 ≤ v₁)
    (hv2 : v₂ = v₁)
    (hlo : 3 * v₁ + 3 < v₃)
    (hv_nz1 : ((v₁ : K) + (1 : K)) ≠ 0)
    (hv_nz2 : ((v₁ : K) - ((2 : K) * (v₃ : K)) + (1 : K)) ≠ 0) :
    XTCondQ (.XE (.TE 0)) 0 ((v₁) * 1 + (-v₁)) ⟨4, 0, [1]⟩ ⟨4, 0, [c₂ * ((((3 : K)) / (c₂)))]⟩ ∧
    XTCondQ (.XL) (match (.XE (.TE 0) : XTMode) with | .XL => 0 | .XR => (v₁) * 1 + (-v₁) | .XE _ => 0) ((v₃) * 1 + (-v₁ - 1))
      (xtAddJ (.XE (.TE 0)) ⟨4, 0, [1]⟩ ⟨4, 0, [c₂ * ((((3 : K)) / (c₂)))]⟩) ⟨4, 1, [(1 : K)]⟩ ∧
    JPDivOK ⟨4, 0, [-(c₁ * ((((3 : K)) / (c₂))))]⟩ (xtAddJ (.XL) (xtAddJ (.XE (.TE 0)) ⟨4, 0, [1]⟩ ⟨4, 0, [c₂ * ((((3 : K)) / (c₂)))]⟩) ⟨4, 1, [(1 : K)]⟩) ⟨2, 0, [(((-(3 : K) * c₁)) / ((4 : K) * c₂))]⟩ ∧
    JPDivOK (jpMul ⟨4, 1, [(1 : K)]⟩ ⟨2, 0, [(((-(3 : K) * c₁)) / ((4 : K) * c₂))]⟩) ⟨4, 0, [(((3 : K)) / (c₂))]⟩ ⟨2, 1, [(((-c₁)) / ((4 : K)))]⟩ := by
  try generalize h__d1 : ((v₁ : K) + (1 : K)) = d__1 at *
  try generalize h__d2 : ((v₁ : K) - ((2 : K) * (v₃ : K)) + (1 : K)) = d__2 at *
  refine ⟨⟨by b1_om, by b1_om, by b1_om, by b1_zto, by b1_nz_goal (by norm_num : (4 : K) ≠ 0)⟩, (by b1_om),
    ⟨by b1_om, by b1_nz_goal (by norm_num : (4 : K) ≠ 0), by b1_om, by b1_om, by b1_eq⟩,
    ⟨by b1_om, by b1_nz_goal (div_ne_zero ((by norm_num : (3 : K) ≠ 0)) (hc2)), by b1_om, by b1_om, by b1_eq⟩⟩

set_option linter.unusedVariables false in
private theorem c2b_gt3_M4_cond {K : Type u} [Field K] [CharZero K]
    (v₁ v₂ v₃ : ℤ) {c₁ c₂ : K}
    (hc1 : c₁ ≠ 0) (hc2 : c₂ ≠ 0)
    (hv1 : 0 ≤ v₁)
    (hv2 : v₂ = v₁)
    (hlo : 3 * v₁ + 3 < v₃)
    (hv_nz1 : ((v₁ : K) + (1 : K)) ≠ 0)
    (hv_nz2 : ((v₁ : K) - ((2 : K) * (v₃ : K)) + (1 : K)) ≠ 0) :
    XTCondQ (.XE (.TE 0)) 0 ((v₁) * 1 + (-v₁)) ⟨4, 0, [1]⟩ ⟨4, 0, [c₂ * ((((1 : K)) / (c₂)))]⟩ ∧
    XTCondQ (.XL) (match (.XE (.TE 0) : XTMode) with | .XL => 0 | .XR => (v₁) * 1 + (-v₁) | .XE _ => 0) ((v₃) * 1 + (-v₁ - 1))
      (xtAddJ (.XE (.TE 0)) ⟨4, 0, [1]⟩ ⟨4, 0, [c₂ * ((((1 : K)) / (c₂)))]⟩) ⟨4, 1, [(3 : K)]⟩ ∧
    JPDivOK ⟨4, 0, [-(c₁ * ((((1 : K)) / (c₂))))]⟩ (xtAddJ (.XL) (xtAddJ (.XE (.TE 0)) ⟨4, 0, [1]⟩ ⟨4, 0, [c₂ * ((((1 : K)) / (c₂)))]⟩) ⟨4, 1, [(3 : K)]⟩) ⟨2, 0, [(((-c₁)) / ((2 : K) * c₂))]⟩ ∧
    JPDivOK (jpMul ⟨4, 1, [(3 : K)]⟩ ⟨2, 0, [(((-c₁)) / ((2 : K) * c₂))]⟩) ⟨4, 0, [(((1 : K)) / (c₂))]⟩ ⟨2, 1, [(((-(3 : K) * c₁)) / ((2 : K)))]⟩ := by
  try generalize h__d1 : ((v₁ : K) + (1 : K)) = d__1 at *
  try generalize h__d2 : ((v₁ : K) - ((2 : K) * (v₃ : K)) + (1 : K)) = d__2 at *
  refine ⟨⟨by b1_om, by b1_om, by b1_om, by b1_zto, by b1_nz_goal (by norm_num : (2 : K) ≠ 0)⟩, (by b1_om),
    ⟨by b1_om, by b1_nz_goal (by norm_num : (2 : K) ≠ 0), by b1_om, by b1_om, by b1_eq⟩,
    ⟨by b1_om, by b1_nz_goal (div_ne_zero ((by norm_num : (1 : K) ≠ 0)) (hc2)), by b1_om, by b1_om, by b1_eq⟩⟩

set_option linter.unusedVariables false in
private theorem c2b_gt3_M5_cond {K : Type u} [Field K] [CharZero K]
    (v₁ v₂ v₃ : ℤ) {c₁ c₂ : K}
    (hc1 : c₁ ≠ 0) (hc2 : c₂ ≠ 0)
    (hv1 : 0 ≤ v₁)
    (hv2 : v₂ = v₁)
    (hlo : 3 * v₁ + 3 < v₃)
    (hv_nz1 : ((v₁ : K) + (1 : K)) ≠ 0)
    (hv_nz2 : ((v₁ : K) - ((2 : K) * (v₃ : K)) + (1 : K)) ≠ 0) :
    XTCondQ (.XL) 0 ((v₁) * 1 + 1) ⟨4, 0, [1]⟩ ⟨4, 0, [c₂ * ((((2 : K)) / (c₂)))]⟩ ∧
    XTCondQ (.XL) (match (.XL : XTMode) with | .XL => 0 | .XR => (v₁) * 1 + 1 | .XE _ => 0) ((v₃) * 1 + 0)
      (xtAddJ (.XL) ⟨4, 0, [1]⟩ ⟨4, 0, [c₂ * ((((2 : K)) / (c₂)))]⟩) ⟨4, 1, [(3 : K)]⟩ ∧
    JPDivOK ⟨4, 0, [-(c₁ * ((((2 : K)) / (c₂))))]⟩ (xtAddJ (.XL) (xtAddJ (.XL) ⟨4, 0, [1]⟩ ⟨4, 0, [c₂ * ((((2 : K)) / (c₂)))]⟩) ⟨4, 1, [(3 : K)]⟩) ⟨2, 0, [(((-(2 : K) * c₁)) / (c₂))]⟩ ∧
    JPDivOK (jpMul ⟨4, 1, [(3 : K)]⟩ ⟨2, 0, [(((-(2 : K) * c₁)) / (c₂))]⟩) ⟨4, 0, [(((2 : K)) / (c₂))]⟩ ⟨2, 1, [(-(3 : K) * c₁)]⟩ := by
  try generalize h__d1 : ((v₁ : K) + (1 : K)) = d__1 at *
  try generalize h__d2 : ((v₁ : K) - ((2 : K) * (v₃ : K)) + (1 : K)) = d__2 at *
  refine ⟨(by b1_om), (by b1_om),
    ⟨by b1_om, by b1_nz_goal (by norm_num : (1 : K) ≠ 0), by b1_om, by b1_om, by b1_eq⟩,
    ⟨by b1_om, by b1_nz_goal (div_ne_zero ((by norm_num : (2 : K) ≠ 0)) (hc2)), by b1_om, by b1_om, by b1_eq⟩⟩

set_option linter.unusedVariables false in
set_option maxHeartbeats 1200000 in
private theorem c2b_gt3_L0_cond {K : Type u} [Field K] [CharZero K]
    (v₁ v₂ v₃ : ℤ) {c₁ c₂ : K}
    (hc1 : c₁ ≠ 0) (hc2 : c₂ ≠ 0)
    (hv1 : 0 ≤ v₁)
    (hv2 : v₂ = v₁)
    (hlo : 3 * v₁ + 3 < v₃)
    (hv_nz1 : ((v₁ : K) + (1 : K)) ≠ 0)
    (hv_nz2 : ((v₁ : K) - ((2 : K) * (v₃ : K)) + (1 : K)) ≠ 0) :
    B1StepStgCond ⟨.XE (.TL), .XR, .XE (.TL), .XL, .XL, .XE (.TR), .XL, .XL, .XR, .XE (.TE 0), .XE (.TE 1), .XL, .XR, .XL, .XL, .XL⟩ (v₁) (v₁) (v₃) c₁ c₂
      ⟨(-v₁ - 1), 0, (-v₁), 0⟩ ⟨(-v₁ - 1), 0, (-v₁), 0⟩ ⟨(-v₁ - 1), 0, (-v₁), 0⟩
      ⟨⟨4, 1, [(1 : K)]⟩, ⟨2, 1, [(((-c₁)) / ((2 : K)))]⟩, ⟨4, 0, [(((1 : K)) / (c₂))]⟩, ⟨3, 0, [(((-c₁)) / ((2 : K) * c₂))]⟩⟩
      ⟨⟨4, 1, [(1 : K)]⟩, ⟨3, 1, [(((-c₁)) / ((3 : K)))]⟩, ⟨4, 0, [(((2 : K)) / (c₂))]⟩, ⟨3, 0, [(((-(2 : K) * c₁)) / ((3 : K) * c₂))]⟩⟩
      ⟨⟨4, 1, [(2 : K)]⟩, ⟨3, 1, [(-c₁)]⟩, ⟨4, 0, [(((1 : K)) / (c₂))]⟩, ⟨3, 0, [(((-c₁)) / ((2 : K) * c₂))]⟩⟩
      ⟨(-2 * v₂ + v₃ - 2), (v₁ - 2 * v₂ + v₃ - 1), (-2 * v₂ + v₃ - 1), (v₁ - 2 * v₂ + v₃ - 1)⟩ ⟨(-2 * v₁ + 2 * v₂ - v₃), (v₁ + v₂ - v₃ + 2), (-2 * v₁ - 1), (v₁ - v₂)⟩ ⟨(-2 * v₁ + 2 * v₂ - v₃), (-v₁ + 2 * v₂ - v₃ + 1), (-2 * v₁ + v₂), (-v₁ + v₂)⟩
      ⟨⟨3, 1, [(((-c₁)) / ((2 : K) * c₂))]⟩,
       ⟨3, 1, [(((-(2 : K) * c₁)) / ((3 : K) * c₂))]⟩,
       ⟨3, 1, [(((-c₁)) / (c₂))]⟩,
       ⟨2, 2, [(1 : K)]⟩,
       ⟨2, 1, [(((2 : K)) / (c₂)), (((-(2 : K) * c₁)) / (c₂))]⟩,
       ⟨3, 1, [(((-c₁)) / (c₂ * c₂))]⟩,
       ⟨3, 0, [(((-c₁)) / ((2 : K) * c₂ * c₂)), (((c₁ * c₁)) / ((2 : K) * c₂ * c₂))]⟩,
       ⟨3, 0, [(((c₁ * c₁)) / ((3 : K) * c₂ * c₂))]⟩,
       ⟨3, 3, [(((-c₁)) / (c₂))]⟩,
       ⟨2, 1, [(((-c₁ * c₁ * c₁)) / ((3 : K) * c₂ * c₂ * c₂))]⟩,
       ⟨2, 2, [(((-c₁ * c₁ * c₁)) / ((6 : K) * c₂ * c₂))]⟩,
       ⟨3, 3, [((((2 : K) * c₁ * c₁)) / ((3 : K) * c₂))]⟩,
       ⟨3, 2, [(((-c₁ * c₁)) / ((3 : K) * c₂)), (((-c₁ * c₁ * c₁)) / ((3 : K) * c₂))]⟩,
       ⟨3, 3, [(((-c₁ * c₁ * c₁)) / ((3 : K) * c₂ * c₂ * c₂))]⟩,
       ⟨2, 2, [(((-c₁)) / ((2 : K)))]⟩,
       ⟨2, 1, [(((-c₁)) / (c₂))]⟩,
       ⟨3, -1, [(((-c₂ * c₂)) / (c₁)), (-c₂ * c₂)]⟩,
       ⟨3, 0, [(((-(2 : K) * c₁)) / ((3 : K)))]⟩,
       ⟨2, 0, [(1 : K), (-c₁)]⟩,
       ⟨3, 0, [(1 : K), c₁]⟩,
       ⟨3, 0, [(1 : K), (-c₁)]⟩,
       ⟨2, 0, [c₁, (-(v₁ : K) * c₁ * c₁)]⟩,
       ⟨1, 0, [c₂]⟩,
       ⟨1, 0, [(1 : K)]⟩,
       ⟨3, 0, [c₁, ((v₁ : K) * c₁ * c₁), ((((v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ - (v₁ : K) * c₁ * c₁ * c₁)) / ((2 : K)))]⟩,
       ⟨3, 0, [c₂, ((v₁ : K) * c₁ * c₂), ((((v₁ : K) * (v₁ : K) * c₁ * c₁ * c₂ - (v₁ : K) * c₁ * c₁ * c₂)) / ((2 : K)))]⟩,
       ⟨1, 0, [(1 : K)]⟩,
       ⟨3, 0, [c₁, (-(v₁ : K) * c₁ * c₁), ((((v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ - (v₁ : K) * c₁ * c₁ * c₁)) / ((2 : K)))]⟩,
       ⟨3, 0, [c₂, (-(v₁ : K) * c₁ * c₂), ((((v₁ : K) * (v₁ : K) * c₁ * c₁ * c₂ - (v₁ : K) * c₁ * c₁ * c₂)) / ((2 : K)))]⟩,
       ⟨2, 0, [(1 : K), (-(v₃ : K) * c₁)]⟩,
       ⟨2, 1, [((((2 : K) * c₁)) / (c₂)), (((-(2 : K) * (v₁ : K) * c₁ * c₁ - (2 : K) * c₁ * c₁)) / (c₂))]⟩,
       ⟨1, 1, [(2 : K)]⟩,
       ⟨1, 2, [((((2 : K) * c₁)) / (c₂))]⟩,
       ⟨3, 1, [(((-c₁ * c₁)) / (c₂ * c₂)), (((-(v₁ : K) * c₁ * c₁ * c₁)) / (c₂ * c₂)), (((-(v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ + (v₁ : K) * c₁ * c₁ * c₁ * c₁)) / ((2 : K) * c₂ * c₂))]⟩,
       ⟨3, 1, [(((-c₁)) / (c₂)), (((-(v₁ : K) * c₁ * c₁)) / (c₂)), (((-(v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ + (v₁ : K) * c₁ * c₁ * c₁)) / ((2 : K) * c₂))]⟩,
       ⟨2, 0, [(((c₁ * c₁)) / ((3 : K) * c₂ * c₂)), (((-(v₃ : K) * c₁ * c₁ * c₁)) / ((3 : K) * c₂ * c₂))]⟩,
       ⟨3, 0, [(((-c₁ * c₁ * c₁)) / ((6 : K) * c₂ * c₂ * c₂)), ((((v₁ : K) * c₁ * c₁ * c₁ * c₁ + c₁ * c₁ * c₁ * c₁)) / ((6 : K) * c₂ * c₂ * c₂)), (((-(v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / ((12 : K) * c₂ * c₂ * c₂))]⟩,
       ⟨3, 0, [(((-c₁ * c₁)) / ((6 : K) * c₂ * c₂)), ((((v₁ : K) * c₁ * c₁ * c₁ + c₁ * c₁ * c₁)) / ((2 : K) * c₂ * c₂)), (((-(v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ - (v₁ : K) * c₁ * c₁ * c₁ * c₁)) / ((4 : K) * c₂ * c₂))]⟩,
       ⟨2, 2, [(((-(v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - c₁ * c₁ * c₁ * c₁ * c₁)) / ((3 : K) * c₂ * c₂ * c₂ * c₂)), (((-(v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / ((6 : K) * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨2, 2, [(((c₁ * c₁ * c₁ * c₁ * c₁)) / ((3 : K) * c₂ * c₂ * c₂ * c₂ * c₂)), ((((v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / ((3 : K) * c₂ * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨2, 3, [((((2 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (2 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / ((3 : K) * c₂ * c₂ * c₂ * c₂ * c₂)), (((-(v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (3 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (2 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / ((3 : K) * c₂ * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨2, 3, [((((v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / ((3 : K) * c₂ * c₂ * c₂ * c₂ * c₂)), ((((v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / ((6 : K) * c₂ * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 2, [(((c₁ * c₁ * c₁ * c₁)) / ((3 : K) * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 2, [(((c₁ * c₁ * c₁ * c₁)) / ((3 : K) * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨2, 1, [(-(2 : K) * (v₁ : K) * c₁ - (2 : K) * c₁), ((3 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ - (2 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ + (5 : K) * (v₁ : K) * c₁ * c₁ - (2 : K) * (v₃ : K) * c₁ * c₁ + (2 : K) * c₁ * c₁)]⟩,
       ⟨2, 1, [(-(v₁ : K) * c₁ - c₁), ((((v₁ : K) * (v₁ : K) * c₁ * c₁ - (2 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ + (v₁ : K) * c₁ * c₁ - (2 : K) * (v₃ : K) * c₁ * c₁)) / ((2 : K)))]⟩,
       ⟨1, 0, [(((-c₂)) / (c₁))]⟩,
       ⟨2, -1, [(((-(1 : K))) / ((2 : K) * c₁ * ((v₁ : K) + (1 : K)))), (((-(3 : K) * (v₁ : K) + (2 : K) * (v₃ : K) - (2 : K))) / ((4 : K) * ((v₁ : K) + (1 : K))))]⟩,
       ⟨2, -1, [(((-(1 : K))) / (c₁ * ((v₁ : K) + (1 : K)))), (((-(v₁ : K) + (2 : K) * (v₃ : K))) / ((2 : K) * ((v₁ : K) + (1 : K))))]⟩,
       ⟨1, 0, [(((-c₁)) / (c₂))]⟩,
       ⟨⟨2, 1, [(((-(1 : K))) / ((2 : K) * c₁ * ((v₁ : K) + (1 : K)))), (((-(3 : K) * (v₁ : K) + (2 : K) * (v₃ : K) - (2 : K))) / ((4 : K) * ((v₁ : K) + (1 : K))))]⟩, ⟨2, 1, [(((1 : K)) / ((2 : K) * ((v₁ : K) + (1 : K)))), ((((v₁ : K) * c₁ - (2 : K) * (v₃ : K) * c₁)) / ((4 : K) * ((v₁ : K) + (1 : K))))]⟩, ⟨2, 0, [(((-(1 : K))) / (c₁ * c₂ * ((v₁ : K) + (1 : K)))), (((-(3 : K) * (v₁ : K) + (2 : K) * (v₃ : K))) / ((2 : K) * c₂ * ((v₁ : K) + (1 : K))))]⟩, ⟨2, 0, [(((1 : K)) / (c₂ * ((v₁ : K) + (1 : K)))), ((((v₁ : K) * c₁ - (2 : K) * (v₃ : K) * c₁)) / ((2 : K) * c₂ * ((v₁ : K) + (1 : K))))]⟩⟩,
       ⟨⟨1, 1, [(-(2 : K) * (v₁ : K) * c₁ - (2 : K) * c₁)]⟩, ⟨1, 0, [(-(2 : K) * (v₁ : K) * c₁ * c₂ - (2 : K) * c₁ * c₂)]⟩, ⟨1, 1, [(((-c₁)) / (c₂ * c₂))]⟩, ⟨1, 0, [(((-c₁)) / (c₂))]⟩⟩,
       ⟨⟨1, 1, [(-(v₁ : K) * c₁ - c₁)]⟩, ⟨1, 1, [((((2 : K) * (v₁ : K) * c₁ * c₁ + (2 : K) * c₁ * c₁)) / ((3 : K)))]⟩, ⟨1, 0, [(((1 : K)) / ((2 : K) * c₂))]⟩, ⟨1, 0, [(((-c₁)) / ((3 : K) * c₂))]⟩⟩⟩ := by
  dsimp (config := { zeta := true, beta := true, iota := true, proj := true }) only [B1StepStgCond]
  try generalize h__d1 : ((v₁ : K) + (1 : K)) = d__1 at *
  try generalize h__d2 : ((v₁ : K) - ((2 : K) * (v₃ : K)) + (1 : K)) = d__2 at *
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
     ⟨⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-1 : K) ≠ 0)) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (3 : K) ≠ 0)) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-1 : K) ≠ 0)) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (3 : K) ≠ 0)) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-1 : K) ≠ 0)) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (3 : K) ≠ 0)) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero ((by norm_num : (-1 : K) ≠ 0)) hc1) (hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero ((by norm_num : (-1 : K) ≠ 0)) hc1) (hc2)), by b1_om, by b1_om, by b1_eq⟩,
      by b1_jp,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (hc1) hc1) (mul_ne_zero (mul_ne_zero ((by norm_num : (3 : K) ≠ 0)) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩⟩,
     ⟨by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev⟩,
     ⟨by b1_jp, (by b1_om), by b1_jp, by b1_jp,
      by b1_jp, (by b1_om), by b1_jp,
      by b1_jp, by b1_jp, ⟨by b1_om, by b1_om, by b1_om, by b1_zto, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-1 : K) ≠ 0)) hc1) hc1) (mul_ne_zero (mul_ne_zero ((by norm_num : (6 : K) ≠ 0)) hc2) hc2))⟩, by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_zto, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-1 : K) ≠ 0)) hv_nz1) hc1) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (3 : K) ≠ 0)) hc2) hc2) hc2) hc2))⟩, by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp⟩,
     ⟨⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-1 : K) ≠ 0)) hc1) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (3 : K) ≠ 0)) hc2) hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-1 : K) ≠ 0)) hc1) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (3 : K) ≠ 0)) hc2) hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-1 : K) ≠ 0)) hc1) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (3 : K) ≠ 0)) hc2) hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal mul_ne_zero (mul_ne_zero ((by norm_num : (-2 : K) ≠ 0)) hc1) hv_nz1, by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal mul_ne_zero (mul_ne_zero ((by norm_num : (-1 : K) ≠ 0)) hc1) hv_nz1, by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero ((by norm_num : (-1 : K) ≠ 0)) hc2) (hc1)), by b1_om, by b1_om, by b1_eq⟩,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp⟩⟩

set_option linter.unusedVariables false in
set_option maxHeartbeats 1200000 in
private theorem c2b_gt3_L1_cond {K : Type u} [Field K] [CharZero K]
    (v₁ v₂ v₃ : ℤ) {c₁ c₂ : K}
    (hc1 : c₁ ≠ 0) (hc2 : c₂ ≠ 0)
    (hv1 : 0 ≤ v₁)
    (hv2 : v₂ = v₁)
    (hlo : 3 * v₁ + 3 < v₃)
    (hv_nz1 : ((v₁ : K) + (1 : K)) ≠ 0)
    (hv_nz2 : ((v₁ : K) - ((2 : K) * (v₃ : K)) + (1 : K)) ≠ 0) :
    B1StepStgCond ⟨.XE (.TL), .XR, .XE (.TL), .XL, .XL, .XE (.TR), .XL, .XL, .XL, .XL, .XR, .XL, .XR, .XL, .XE (.TE 1), .XL⟩ (v₁) (v₁) (v₃) c₁ c₂
      ⟨(-2 * v₂ + v₃ - 2), (v₁ - 2 * v₂ + v₃ - 1), (-2 * v₂ + v₃ - 1), (v₁ - 2 * v₂ + v₃ - 1)⟩ ⟨(-v₁ - 1), 0, (-v₁), 0⟩ ⟨(-v₁ - 1), 0, (-v₁), 0⟩
      ⟨⟨2, 1, [(((-(1 : K))) / ((2 : K) * c₁ * ((v₁ : K) + (1 : K)))), (((-(3 : K) * (v₁ : K) + (2 : K) * (v₃ : K) - (2 : K))) / ((4 : K) * ((v₁ : K) + (1 : K))))]⟩, ⟨2, 1, [(((1 : K)) / ((2 : K) * ((v₁ : K) + (1 : K)))), ((((v₁ : K) * c₁ - (2 : K) * (v₃ : K) * c₁)) / ((4 : K) * ((v₁ : K) + (1 : K))))]⟩, ⟨2, 0, [(((-(1 : K))) / (c₁ * c₂ * ((v₁ : K) + (1 : K)))), (((-(3 : K) * (v₁ : K) + (2 : K) * (v₃ : K))) / ((2 : K) * c₂ * ((v₁ : K) + (1 : K))))]⟩, ⟨2, 0, [(((1 : K)) / (c₂ * ((v₁ : K) + (1 : K)))), ((((v₁ : K) * c₁ - (2 : K) * (v₃ : K) * c₁)) / ((2 : K) * c₂ * ((v₁ : K) + (1 : K))))]⟩⟩
      ⟨⟨4, 1, [(1 : K)]⟩, ⟨2, 1, [(((-c₁)) / ((4 : K)))]⟩, ⟨4, 0, [(((3 : K)) / (c₂))]⟩, ⟨2, 0, [(((-(3 : K) * c₁)) / ((4 : K) * c₂))]⟩⟩
      ⟨⟨4, 1, [(3 : K)]⟩, ⟨2, 1, [(((-(3 : K) * c₁)) / ((2 : K)))]⟩, ⟨4, 0, [(((1 : K)) / (c₂))]⟩, ⟨2, 0, [(((-c₁)) / ((2 : K) * c₂))]⟩⟩
      ⟨(-v₁ - 2 * v₂ + 2 * v₃ - 3), (-2 * v₂ + 2 * v₃ - 2), (-v₁ - 2 * v₂ + 2 * v₃ - 2), (-2 * v₂ + 2 * v₃ - 2)⟩ ⟨(-v₃), (v₁ - v₃ + 1), (-v₁ - 2 * v₂ + v₃ - 2), (-2 * v₂ + v₃ - 2)⟩ ⟨(-v₃), (2 * v₂ - 2 * v₃ + 2), 1, (2 * v₂ - v₃ + 2)⟩
      ⟨⟨2, 1, [(((-(1 : K))) / ((2 : K) * c₁ * c₂ * ((v₁ : K) + (1 : K)) * ((v₁ : K) + (1 : K)))), (((-(2 : K) * (v₁ : K) + (2 : K) * (v₃ : K) - (1 : K))) / ((2 : K) * c₂ * ((v₁ : K) + (1 : K)) * ((v₁ : K) + (1 : K))))]⟩,
       ⟨2, 1, [(((-(3 : K) * c₁)) / ((4 : K) * c₂))]⟩,
       ⟨2, 1, [(((-(3 : K) * c₁)) / ((2 : K) * c₂))]⟩,
       ⟨2, 2, [(((-(1 : K))) / ((2 : K) * c₁ * ((v₁ : K) + (1 : K)))), (((-(3 : K) * (v₁ : K) + (2 : K) * (v₃ : K) - (2 : K))) / ((4 : K) * ((v₁ : K) + (1 : K))))]⟩,
       ⟨2, 1, [(((-(3 : K))) / (c₁ * c₂ * ((v₁ : K) + (1 : K)))), (((-(18 : K) * (v₁ : K) + (12 : K) * (v₃ : K) + (9 : K))) / ((4 : K) * c₂ * ((v₁ : K) + (1 : K))))]⟩,
       ⟨2, 1, [(((3 : K)) / ((4 : K) * ((v₁ : K) + (1 : K)) * c₂ * c₂)), ((((9 : K) * (v₁ : K) * c₁ - (6 : K) * (v₃ : K) * c₁ + (6 : K) * c₁)) / ((8 : K) * ((v₁ : K) + (1 : K)) * c₂ * c₂))]⟩,
       ⟨2, 0, [(((1 : K)) / (((v₁ : K) + (1 : K)) * c₂ * c₂)), ((((2 : K) * (v₁ : K) * c₁ - (4 : K) * (v₃ : K) * c₁ - (3 : K) * c₁)) / ((4 : K) * ((v₁ : K) + (1 : K)) * c₂ * c₂))]⟩,
       ⟨2, 0, [((((3 : K) * c₁ * c₁)) / ((8 : K) * c₂ * c₂))]⟩,
       ⟨2, 3, [(((-(3 : K))) / ((2 : K) * c₁ * c₂ * ((v₁ : K) + (1 : K)) * ((v₁ : K) + (1 : K)))), (((-(6 : K) * (v₁ : K) + (6 : K) * (v₃ : K) - (3 : K))) / ((2 : K) * c₂ * ((v₁ : K) + (1 : K)) * ((v₁ : K) + (1 : K))))]⟩,
       ⟨2, 1, [((((9 : K) * c₁ * c₁)) / ((8 : K) * ((v₁ : K) + (1 : K)) * c₂ * c₂ * c₂)), ((((9 : K) * (v₁ : K) * c₁ * c₁ * c₁ - (18 : K) * (v₃ : K) * c₁ * c₁ * c₁)) / ((16 : K) * ((v₁ : K) + (1 : K)) * c₂ * c₂ * c₂))]⟩,
       ⟨2, 2, [((((3 : K) * c₁ * c₁)) / ((16 : K) * ((v₁ : K) + (1 : K)) * c₂ * c₂)), ((((3 : K) * (v₁ : K) * c₁ * c₁ * c₁ - (6 : K) * (v₃ : K) * c₁ * c₁ * c₁)) / ((32 : K) * ((v₁ : K) + (1 : K)) * c₂ * c₂))]⟩,
       ⟨2, 3, [(((-(9 : K) * c₁)) / ((16 : K) * c₂ * ((v₁ : K) + (1 : K)))), (((-(27 : K) * (v₁ : K) * c₁ * c₁ + (18 : K) * (v₃ : K) * c₁ * c₁ - (18 : K) * c₁ * c₁)) / ((32 : K) * c₂ * ((v₁ : K) + (1 : K))))]⟩,
       ⟨2, 2, [((((3 : K) * c₁)) / ((4 : K) * c₂ * ((v₁ : K) + (1 : K)))), ((((6 : K) * (v₁ : K) * c₁ * c₁ - (12 : K) * (v₃ : K) * c₁ * c₁ + (9 : K) * c₁ * c₁)) / ((16 : K) * c₂ * ((v₁ : K) + (1 : K))))]⟩,
       ⟨2, 3, [(((-(9 : K) * c₁)) / ((16 : K) * ((v₁ : K) + (1 : K)) * ((v₁ : K) + (1 : K)) * c₂ * c₂ * c₂)), (((-(18 : K) * (v₁ : K) * c₁ * c₁ + (18 : K) * (v₃ : K) * c₁ * c₁ - (9 : K) * c₁ * c₁)) / ((16 : K) * ((v₁ : K) + (1 : K)) * ((v₁ : K) + (1 : K)) * c₂ * c₂ * c₂))]⟩,
       ⟨2, 2, [(((1 : K)) / ((2 : K) * ((v₁ : K) + (1 : K)))), ((((v₁ : K) * c₁ - (2 : K) * (v₃ : K) * c₁)) / ((4 : K) * ((v₁ : K) + (1 : K))))]⟩,
       ⟨2, 1, [(((3 : K)) / (c₂ * ((v₁ : K) + (1 : K)))), ((((3 : K) * (v₁ : K) * c₁ - (6 : K) * (v₃ : K) * c₁)) / ((2 : K) * c₂ * ((v₁ : K) + (1 : K))))]⟩,
       ⟨2, -1, [((((4 : K) * (v₁ : K) * c₂ * c₂ + (4 : K) * c₂ * c₂)) / ((3 : K))), (((-(6 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₂ * c₂ + (4 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₂ * c₂ - (7 : K) * (v₁ : K) * c₁ * c₂ * c₂ + (4 : K) * (v₃ : K) * c₁ * c₂ * c₂ - c₁ * c₂ * c₂)) / ((3 : K)))]⟩,
       ⟨2, 0, [((((3 : K) * (v₁ : K) * c₁ * c₁ + (3 : K) * c₁ * c₁)) / ((8 : K))), (((-(3 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ + (6 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ - (3 : K) * (v₁ : K) * c₁ * c₁ * c₁ + (6 : K) * (v₃ : K) * c₁ * c₁ * c₁)) / ((16 : K)))]⟩,
       ⟨2, 0, [(1 : K), (((-(7 : K) * c₁)) / ((4 : K)))]⟩,
       ⟨2, 0, [(1 : K), ((((3 : K) * c₁)) / ((4 : K)))]⟩,
       ⟨2, 0, [(1 : K), (((-(3 : K) * c₁)) / ((4 : K)))]⟩,
       ⟨2, 0, [c₁, (((-(7 : K) * (v₁ : K) * c₁ * c₁)) / ((4 : K)))]⟩,
       ⟨1, 0, [c₂]⟩,
       ⟨1, 0, [(1 : K)]⟩,
       ⟨1, 0, [c₁]⟩,
       ⟨1, 0, [c₂]⟩,
       ⟨2, 0, [(1 : K), ((((3 : K) * (v₃ : K) * c₁)) / ((4 : K)))]⟩,
       ⟨1, 0, [c₁]⟩,
       ⟨1, 0, [c₂]⟩,
       ⟨2, 0, [(1 : K), (((-(3 : K) * (v₃ : K) * c₁)) / ((4 : K)))]⟩,
       ⟨2, 1, [(((-(3 : K))) / (c₂ * ((v₁ : K) + (1 : K)))), ((((3 : K) * (v₁ : K) * c₁ + (12 : K) * (v₃ : K) * c₁ + (9 : K) * c₁)) / ((4 : K) * c₂ * ((v₁ : K) + (1 : K))))]⟩,
       ⟨1, 1, [(((-(3 : K))) / (c₁ * ((v₁ : K) + (1 : K))))]⟩,
       ⟨1, 2, [(((9 : K)) / (c₁ * c₂ * ((v₁ : K) + (1 : K)) * ((v₁ : K) + (1 : K))))]⟩,
       ⟨1, 1, [((((3 : K) * c₁)) / ((4 : K) * ((v₁ : K) + (1 : K)) * c₂ * c₂))]⟩,
       ⟨2, 0, [(1 : K)]⟩,
       ⟨2, 0, [((((3 : K) * c₁ * c₁)) / ((8 : K) * c₂ * c₂)), (((-(9 : K) * (v₃ : K) * c₁ * c₁ * c₁)) / ((32 : K) * c₂ * c₂))]⟩,
       ⟨1, 0, [((((3 : K) * c₁ * c₁)) / ((8 : K) * ((v₁ : K) + (1 : K)) * c₂ * c₂ * c₂))]⟩,
       ⟨2, 0, [((((3 : K) * c₁ * c₁)) / ((8 : K) * c₂ * c₂))]⟩,
       ⟨1, 1, [((((9 : K) * c₁ * c₁ * c₁)) / ((32 : K) * ((v₁ : K) + (1 : K)) * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 2, [((((27 : K) * c₁ * c₁ * c₁)) / ((32 : K) * ((v₁ : K) + (1 : K)) * ((v₁ : K) + (1 : K)) * c₂ * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 2, [((((27 : K) * c₁ * c₁ * c₁)) / ((32 : K) * ((v₁ : K) + (1 : K)) * ((v₁ : K) + (1 : K)) * c₂ * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 2, [((((27 : K) * c₁ * c₁ * c₁)) / ((32 : K) * ((v₁ : K) + (1 : K)) * ((v₁ : K) + (1 : K)) * c₂ * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 2, [((((27 : K) * (v₁ : K) * c₁ * c₁ * c₁ - (54 : K) * (v₃ : K) * c₁ * c₁ * c₁ + (27 : K) * c₁ * c₁ * c₁)) / ((32 : K) * ((v₁ : K) + (1 : K)) * c₂ * c₂ * c₂))]⟩,
       ⟨1, 2, [((((27 : K) * (v₁ : K) * c₁ * c₁ * c₁ - (54 : K) * (v₃ : K) * c₁ * c₁ * c₁ + (27 : K) * c₁ * c₁ * c₁)) / ((32 : K) * ((v₁ : K) + (1 : K)) * c₂ * c₂ * c₂))]⟩,
       ⟨1, 0, [(-(1 : K))]⟩,
       ⟨1, 0, [(-(1 : K))]⟩,
       ⟨1, 0, [(-(v₁ : K) * (v₁ : K) * c₂ * c₂ + (2 : K) * (v₁ : K) * (v₃ : K) * c₂ * c₂ - (2 : K) * (v₁ : K) * c₂ * c₂ + (2 : K) * (v₃ : K) * c₂ * c₂ - c₂ * c₂)]⟩,
       ⟨1, 0, [(-(1 : K))]⟩,
       ⟨1, 0, [(-(1 : K))]⟩,
       ⟨1, 0, [(((-(1 : K))) / (c₂ * c₂ * ((v₁ : K) - ((2 : K) * (v₃ : K)) + (1 : K)) * ((v₁ : K) + (1 : K))))]⟩,
       ⟨⟨1, 2, [(((1 : K)) / ((2 : K) * c₁ * ((v₁ : K) + (1 : K))))]⟩, ⟨1, 2, [(((-(1 : K))) / ((2 : K) * ((v₁ : K) + (1 : K))))]⟩, ⟨1, 1, [(((3 : K)) / (c₁ * c₂ * ((v₁ : K) + (1 : K))))]⟩, ⟨1, 1, [(((-(3 : K))) / (c₂ * ((v₁ : K) + (1 : K))))]⟩⟩,
       ⟨⟨1, 0, [(-(1 : K))]⟩, ⟨1, -1, [(((4 : K)) / ((3 : K) * ((v₁ : K) - ((2 : K) * (v₃ : K)) + (1 : K))))]⟩, ⟨1, 1, [(((3 : K)) / ((4 : K) * ((v₁ : K) + (1 : K)) * c₂ * c₂))]⟩, ⟨1, 0, [(((-(1 : K))) / (c₂ * c₂ * ((v₁ : K) - ((2 : K) * (v₃ : K)) + (1 : K)) * ((v₁ : K) + (1 : K))))]⟩⟩,
       ⟨⟨1, 0, [(-(1 : K))]⟩, ⟨1, 0, [(((-(3 : K) * (v₁ : K) * c₁ * c₁ - (3 : K) * c₁ * c₁)) / ((8 : K)))]⟩, ⟨1, 0, [(-(v₁ : K) + (2 : K) * (v₃ : K) - (1 : K))]⟩, ⟨1, 0, [(((-(3 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ + (6 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ - (6 : K) * (v₁ : K) * c₁ * c₁ + (6 : K) * (v₃ : K) * c₁ * c₁ - (3 : K) * c₁ * c₁)) / ((8 : K)))]⟩⟩⟩ := by
  dsimp (config := { zeta := true, beta := true, iota := true, proj := true }) only [B1StepStgCond]
  try generalize h__d1 : ((v₁ : K) + (1 : K)) = d__1 at *
  try generalize h__d2 : ((v₁ : K) - ((2 : K) * (v₃ : K)) + (1 : K)) = d__2 at *
  refine ⟨⟨by omega, by omega, by omega, by omega, by omega, by omega,
      by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
      by omega, by omega, by omega, by omega⟩,
     ⟨by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero ((by norm_num : (-3 : K) ≠ 0)) (mul_ne_zero (mul_ne_zero (hc1) hc2) hv_nz1))⟩, by b1_jp,
      (by b1_om), by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero ((by norm_num : (1 : K) ≠ 0)) (mul_ne_zero (mul_ne_zero (hv_nz1) hc2) hc2))⟩, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero ((by norm_num : (3 : K) ≠ 0)) hc1) (mul_ne_zero (mul_ne_zero ((by norm_num : (4 : K) ≠ 0)) hc2) hv_nz1))⟩, by b1_jp,
      (by b1_om), by b1_jp⟩,
     ⟨⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero ((by norm_num : (-9 : K) ≠ 0)) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (16 : K) ≠ 0)) hv_nz1) hv_nz1) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero ((by norm_num : (-9 : K) ≠ 0)) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (16 : K) ≠ 0)) hv_nz1) hv_nz1) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero ((by norm_num : (-9 : K) ≠ 0)) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (16 : K) ≠ 0)) hv_nz1) hv_nz1) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero ((by norm_num : (-3 : K) ≠ 0)) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (2 : K) ≠ 0)) hc1) hc2) hv_nz1) hv_nz1)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero ((by norm_num : (-3 : K) ≠ 0)) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (2 : K) ≠ 0)) hc1) hc2) hv_nz1) hv_nz1)), by b1_om, by b1_om, by b1_eq⟩,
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
      ⟨by b1_om, by b1_om, by b1_om, by b1_zto, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (27 : K) ≠ 0)) hc1) hc1) hc1) hv_nz2) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (32 : K) ≠ 0)) hv_nz1) hc2) hc2) hc2))⟩, by b1_jp,
      (by b1_om), by b1_jp⟩,
     ⟨⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-27 : K) ≠ 0)) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (32 : K) ≠ 0)) hv_nz1) hv_nz1) hc2) hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-27 : K) ≠ 0)) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (32 : K) ≠ 0)) hv_nz1) hv_nz1) hc2) hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-27 : K) ≠ 0)) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (32 : K) ≠ 0)) hv_nz1) hv_nz1) hc2) hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (by norm_num : (-1 : K) ≠ 0), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (by norm_num : (-1 : K) ≠ 0), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-1 : K) ≠ 0)) hc2) hc2) hv_nz2) hv_nz1, by b1_om, by b1_om, by b1_eq⟩,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp⟩⟩

set_option linter.unusedVariables false in
set_option maxHeartbeats 1200000 in
private theorem c2b_gt3_L2_cond {K : Type u} [Field K] [CharZero K]
    (v₁ v₂ v₃ : ℤ) {c₁ c₂ : K}
    (hc1 : c₁ ≠ 0) (hc2 : c₂ ≠ 0)
    (hv1 : 0 ≤ v₁)
    (hv2 : v₂ = v₁)
    (hlo : 3 * v₁ + 3 < v₃)
    (hv_nz1 : ((v₁ : K) + (1 : K)) ≠ 0)
    (hv_nz2 : ((v₁ : K) - ((2 : K) * (v₃ : K)) + (1 : K)) ≠ 0) :
    B1StepStgCond ⟨.XE (.TL), .XR, .XE (.TL), .XL, .XL, .XE (.TR), .XL, .XR, .XR, .XR, .XR, .XL, .XR, .XL, .XR, .XL⟩ (v₁) (v₁) (v₃) c₁ c₂
      ⟨(-2 * v₁ + 2 * v₂ - v₃), (v₁ + v₂ - v₃ + 2), (-2 * v₁ - 1), (v₁ - v₂)⟩ ⟨(-v₃), (v₁ - v₃ + 1), (-v₁ - 2 * v₂ + v₃ - 2), (-2 * v₂ + v₃ - 2)⟩ ⟨0, (v₁ + 1), 1, (v₁ + 1)⟩
      ⟨⟨1, 1, [(-(2 : K) * (v₁ : K) * c₁ - (2 : K) * c₁)]⟩, ⟨1, 0, [(-(2 : K) * (v₁ : K) * c₁ * c₂ - (2 : K) * c₁ * c₂)]⟩, ⟨1, 1, [(((-c₁)) / (c₂ * c₂))]⟩, ⟨1, 0, [(((-c₁)) / (c₂))]⟩⟩
      ⟨⟨1, 0, [(-(1 : K))]⟩, ⟨1, -1, [(((4 : K)) / ((3 : K) * ((v₁ : K) - ((2 : K) * (v₃ : K)) + (1 : K))))]⟩, ⟨1, 1, [(((3 : K)) / ((4 : K) * ((v₁ : K) + (1 : K)) * c₂ * c₂))]⟩, ⟨1, 0, [(((-(1 : K))) / (c₂ * c₂ * ((v₁ : K) - ((2 : K) * (v₃ : K)) + (1 : K)) * ((v₁ : K) + (1 : K))))]⟩⟩
      ⟨⟨4, 1, [(3 : K)]⟩, ⟨2, 1, [(-(3 : K) * c₁)]⟩, ⟨4, 0, [(((2 : K)) / (c₂))]⟩, ⟨2, 0, [(((-(2 : K) * c₁)) / (c₂))]⟩⟩
      ⟨(-v₁ - 1), 0, (-v₁ - 2 * v₂ + 2 * v₃ - 2), (-2 * v₂ + 2 * v₃ - 2)⟩ ⟨(-v₁ + 2 * v₂ - 2 * v₃ + 1), (v₁ - v₃ + 1), (-2 * v₁ - 1), (-2 * v₂ + v₃ - 2)⟩ ⟨(v₁ + v₂ - 2 * v₃ + 2), (v₁ - v₃ + 1), (v₁ + v₂ - v₃ + 3), (v₁ + 1)⟩
      ⟨⟨1, 1, [((((2 : K) * (v₁ : K) * c₁ * c₁ + (2 : K) * c₁ * c₁)) / (c₂))]⟩,
       ⟨1, 0, [(((1 : K)) / (c₂ * c₂ * ((v₁ : K) - ((2 : K) * (v₃ : K)) + (1 : K)) * ((v₁ : K) + (1 : K))))]⟩,
       ⟨1, 1, [(((-(6 : K) * c₁)) / (c₂))]⟩,
       ⟨1, 1, [((2 : K) * (v₁ : K) * c₁ + (2 : K) * c₁)]⟩,
       ⟨1, 2, [(((-(3 : K) * c₁)) / (c₂ * c₂))]⟩,
       ⟨1, 2, [((((3 : K) * c₁ * c₁)) / (c₂ * c₂ * c₂))]⟩,
       ⟨1, 0, [(((-(2 : K) * c₁)) / (c₂ * c₂))]⟩,
       ⟨1, 0, [((((2 : K) * c₁)) / (c₂ * c₂ * c₂ * ((v₁ : K) - ((2 : K) * (v₃ : K)) + (1 : K)) * ((v₁ : K) + (1 : K))))]⟩,
       ⟨1, 2, [(((-(6 : K) * (v₁ : K) * c₁ * c₁ - (6 : K) * c₁ * c₁)) / (c₂))]⟩,
       ⟨1, 1, [(((-(6 : K) * c₁ * c₁)) / (c₂ * c₂ * c₂ * c₂ * ((v₁ : K) - ((2 : K) * (v₃ : K)) + (1 : K)) * ((v₁ : K) + (1 : K))))]⟩,
       ⟨1, 0, [((((4 : K) * c₁ * c₁)) / (c₂ * c₂ * ((v₁ : K) - ((2 : K) * (v₃ : K)) + (1 : K))))]⟩,
       ⟨1, 2, [((((6 : K) * c₁ * c₁)) / (c₂ * c₂ * ((v₁ : K) - ((2 : K) * (v₃ : K)) + (1 : K))))]⟩,
       ⟨1, 0, [((((4 : K) * c₁)) / (c₂ * ((v₁ : K) - ((2 : K) * (v₃ : K)) + (1 : K))))]⟩,
       ⟨1, 2, [(((-(12 : K) * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂ * c₂ * ((v₁ : K) - ((2 : K) * (v₃ : K)) + (1 : K))))]⟩,
       ⟨1, 0, [((2 : K) * (v₁ : K) * c₁ * c₂ + (2 : K) * c₁ * c₂)]⟩,
       ⟨1, 1, [(((-(3 : K) * c₁)) / (c₂))]⟩,
       ⟨1, -2, [(((c₂ * c₂ * c₂)) / ((3 : K) * c₁ * c₁))]⟩,
       ⟨1, 0, [(((-(1 : K))) / (c₂ * ((v₁ : K) - ((2 : K) * (v₃ : K)) + (1 : K)) * ((v₁ : K) + (1 : K))))]⟩,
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
       ⟨1, 2, [(((-(3 : K) * c₁ * c₁)) / (c₂ * c₂))]⟩,
       ⟨1, 1, [((2 : K) * (v₁ : K) * c₁ + (2 : K) * c₁)]⟩,
       ⟨1, 2, [((((6 : K) * (v₁ : K) * c₁ * c₁ + (6 : K) * c₁ * c₁)) / (c₂))]⟩,
       ⟨1, 2, [((((3 : K) * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂))]⟩,
       ⟨1, 2, [((((3 : K) * c₁ * c₁)) / (c₂ * c₂))]⟩,
       ⟨1, 0, [((((2 : K) * c₁)) / (c₂ * c₂ * c₂ * ((v₁ : K) - ((2 : K) * (v₃ : K)) + (1 : K)) * ((v₁ : K) + (1 : K))))]⟩,
       ⟨1, 0, [(((-(4 : K) * c₁ * c₁)) / (c₂ * c₂ * c₂ * c₂ * ((v₁ : K) - ((2 : K) * (v₃ : K)) + (1 : K)) * ((v₁ : K) + (1 : K))))]⟩,
       ⟨1, 0, [(((-(2 : K) * c₁ * c₁)) / (c₂ * c₂))]⟩,
       ⟨1, 2, [(((-(6 : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 3, [(((-(18 : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ * ((v₁ : K) - ((2 : K) * (v₃ : K)) + (1 : K)) * ((v₁ : K) + (1 : K))))]⟩,
       ⟨1, 4, [(((-(18 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂ * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 3, [((((18 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 2, [((((6 : K) * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 2, [((((6 : K) * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 1, [(-(v₁ : K) * (v₁ : K) * c₁ * c₁ + (2 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ - (2 : K) * (v₁ : K) * c₁ * c₁ + (2 : K) * (v₃ : K) * c₁ * c₁ - c₁ * c₁)]⟩,
       ⟨1, 0, [((v₁ : K) * (v₁ : K) * c₁ * c₂ - (2 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₂ + (2 : K) * (v₁ : K) * c₁ * c₂ - (2 : K) * (v₃ : K) * c₁ * c₂ + c₁ * c₂)]⟩,
       ⟨1, -1, [((((v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ - (2 : K) * (v₁ : K) * (v₃ : K) * c₂ * c₂ * c₂ + (2 : K) * (v₁ : K) * c₂ * c₂ * c₂ - (2 : K) * (v₃ : K) * c₂ * c₂ * c₂ + c₂ * c₂ * c₂)) / ((3 : K) * c₁))]⟩,
       ⟨1, -1, [(((-(1 : K))) / (c₁ * c₁ * ((v₁ : K) - ((2 : K) * (v₃ : K)) + (1 : K)) * ((v₁ : K) + (1 : K))))]⟩,
       ⟨1, 0, [(((1 : K)) / (c₁ * c₂ * ((v₁ : K) - ((2 : K) * (v₃ : K)) + (1 : K)) * ((v₁ : K) + (1 : K))))]⟩,
       ⟨1, 1, [((((3 : K) * c₁)) / (c₂ * c₂ * c₂ * ((v₁ : K) - ((2 : K) * (v₃ : K)) + (1 : K)) * ((v₁ : K) + (1 : K))))]⟩,
       ⟨⟨1, 0, [(((-(2 : K))) / (c₁ * ((v₁ : K) - ((2 : K) * (v₃ : K)) + (1 : K))))]⟩, ⟨1, 0, [(((2 : K)) / (((v₁ : K) - ((2 : K) * (v₃ : K)) + (1 : K))))]⟩, ⟨1, 1, [(((3 : K)) / (c₁ * c₂ * c₂ * ((v₁ : K) - ((2 : K) * (v₃ : K)) + (1 : K)) * ((v₁ : K) + (1 : K))))]⟩, ⟨1, 1, [(((-(3 : K))) / (c₂ * c₂ * ((v₁ : K) - ((2 : K) * (v₃ : K)) + (1 : K)) * ((v₁ : K) + (1 : K))))]⟩⟩,
       ⟨⟨1, 1, [(-(v₁ : K) * (v₁ : K) * c₁ * c₁ + (2 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ - (2 : K) * (v₁ : K) * c₁ * c₁ + (2 : K) * (v₃ : K) * c₁ * c₁ - c₁ * c₁)]⟩, ⟨1, 0, [(-c₁)]⟩, ⟨1, 2, [((((3 : K) * c₁ * c₁)) / (c₂ * c₂ * c₂))]⟩, ⟨1, 1, [((((3 : K) * c₁)) / (c₂ * c₂ * c₂ * ((v₁ : K) - ((2 : K) * (v₃ : K)) + (1 : K)) * ((v₁ : K) + (1 : K))))]⟩⟩,
       ⟨⟨1, 0, [((v₁ : K) * (v₁ : K) * c₁ * c₂ - (2 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₂ + (2 : K) * (v₁ : K) * c₁ * c₂ - (2 : K) * (v₃ : K) * c₁ * c₂ + c₁ * c₂)]⟩, ⟨1, 0, [(-c₁)]⟩, ⟨1, -1, [(((-(2 : K) * (v₁ : K) * (v₁ : K) * c₂ + (4 : K) * (v₁ : K) * (v₃ : K) * c₂ - (4 : K) * (v₁ : K) * c₂ + (4 : K) * (v₃ : K) * c₂ - (2 : K) * c₂)) / ((3 : K)))]⟩, ⟨1, -1, [(((2 : K)) / ((3 : K)))]⟩⟩⟩ := by
  dsimp (config := { zeta := true, beta := true, iota := true, proj := true }) only [B1StepStgCond]
  try generalize h__d1 : ((v₁ : K) + (1 : K)) = d__1 at *
  try generalize h__d2 : ((v₁ : K) - ((2 : K) * (v₃ : K)) + (1 : K)) = d__2 at *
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
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero ((by norm_num : (4 : K) ≠ 0)) hc1) (mul_ne_zero (hc2) hv_nz2))⟩, by b1_jp,
      (by b1_om), by b1_jp⟩,
     ⟨⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-12 : K) ≠ 0)) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2) hc2) hv_nz2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-12 : K) ≠ 0)) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2) hc2) hv_nz2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-12 : K) ≠ 0)) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2) hc2) hv_nz2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-6 : K) ≠ 0)) hv_nz1) hc1) hc1) (hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-6 : K) ≠ 0)) hv_nz1) hc1) hc1) (hc2)), by b1_om, by b1_om, by b1_eq⟩,
      by b1_jp,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero ((by norm_num : (2 : K) ≠ 0)) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2) hv_nz2) hv_nz1)), by b1_om, by b1_om, by b1_eq⟩⟩,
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
     ⟨⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (18 : K) ≠ 0)) hc1) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2) hc2) hc2) hc2) hc2) hv_nz2) hv_nz1)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (18 : K) ≠ 0)) hc1) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2) hc2) hc2) hc2) hc2) hv_nz2) hv_nz1)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (18 : K) ≠ 0)) hc1) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2) hc2) hc2) hc2) hc2) hv_nz2) hv_nz1)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-1 : K) ≠ 0)) hc1) hc1) hv_nz2) hv_nz1, by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal mul_ne_zero (mul_ne_zero (mul_ne_zero (hc1) hc2) hv_nz2) hv_nz1, by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2) hv_nz2) hv_nz1) (mul_ne_zero ((by norm_num : (3 : K) ≠ 0)) hc1)), by b1_om, by b1_om, by b1_eq⟩,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp⟩⟩

set_option linter.unusedVariables false in
set_option maxHeartbeats 1200000 in
private theorem c2b_gt3_L3_cond {K : Type u} [Field K] [CharZero K]
    (v₁ v₂ v₃ : ℤ) {c₁ c₂ : K}
    (hc1 : c₁ ≠ 0) (hc2 : c₂ ≠ 0)
    (hv1 : 0 ≤ v₁)
    (hv2 : v₂ = v₁)
    (hlo : 3 * v₁ + 3 < v₃)
    (hv_nz1 : ((v₁ : K) + (1 : K)) ≠ 0)
    (hv_nz2 : ((v₁ : K) - ((2 : K) * (v₃ : K)) + (1 : K)) ≠ 0) :
    B1StepStgCond ⟨.XE (.TL), .XR, .XE (.TL), .XL, .XL, .XE (.TR), .XL, .XL, .XR, .XE (.TE 0), .XL, .XL, .XL, .XE (.TE 0), .XL, .XE (.TE 0)⟩ (v₁) (v₁) (v₃) c₁ c₂
      ⟨(-2 * v₁ + 2 * v₂ - v₃), (-v₁ + 2 * v₂ - v₃ + 1), (-2 * v₁ + v₂), (-v₁ + v₂)⟩ ⟨(-v₃), (2 * v₂ - 2 * v₃ + 2), 1, (2 * v₂ - v₃ + 2)⟩ ⟨(v₁ + v₂ - 2 * v₃ + 2), (v₁ - v₃ + 1), (v₁ + v₂ - v₃ + 3), (v₁ + 1)⟩
      ⟨⟨1, 1, [(-(v₁ : K) * c₁ - c₁)]⟩, ⟨1, 1, [((((2 : K) * (v₁ : K) * c₁ * c₁ + (2 : K) * c₁ * c₁)) / ((3 : K)))]⟩, ⟨1, 0, [(((1 : K)) / ((2 : K) * c₂))]⟩, ⟨1, 0, [(((-c₁)) / ((3 : K) * c₂))]⟩⟩
      ⟨⟨1, 0, [(-(1 : K))]⟩, ⟨1, 0, [(((-(3 : K) * (v₁ : K) * c₁ * c₁ - (3 : K) * c₁ * c₁)) / ((8 : K)))]⟩, ⟨1, 0, [(-(v₁ : K) + (2 : K) * (v₃ : K) - (1 : K))]⟩, ⟨1, 0, [(((-(3 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ + (6 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ - (6 : K) * (v₁ : K) * c₁ * c₁ + (6 : K) * (v₃ : K) * c₁ * c₁ - (3 : K) * c₁ * c₁)) / ((8 : K)))]⟩⟩
      ⟨⟨1, 0, [((v₁ : K) * (v₁ : K) * c₁ * c₂ - (2 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₂ + (2 : K) * (v₁ : K) * c₁ * c₂ - (2 : K) * (v₃ : K) * c₁ * c₂ + c₁ * c₂)]⟩, ⟨1, 0, [(-c₁)]⟩, ⟨1, -1, [(((-(2 : K) * (v₁ : K) * (v₁ : K) * c₂ + (4 : K) * (v₁ : K) * (v₃ : K) * c₂ - (4 : K) * (v₁ : K) * c₂ + (4 : K) * (v₃ : K) * c₂ - (2 : K) * c₂)) / ((3 : K)))]⟩, ⟨1, -1, [(((2 : K)) / ((3 : K)))]⟩⟩
      ⟨(-v₁ - v₂ - 2), (-2 * v₂ - 2), (-v₂), (v₁ - 2 * v₂ - 1)⟩ ⟨(-v₁ + 3 * v₂ - 2 * v₃ + 2), (v₁ - v₃ + 1), (-v₁ + 2 * v₂ - v₃ + 2), (v₁ - v₂)⟩ ⟨(-v₁ + 4 * v₂ - 2 * v₃ + 3), (4 * v₂ - 2 * v₃ + 4), (-v₁ + 3 * v₂ - v₃ + 3), (3 * v₂ - v₃ + 3)⟩
      ⟨⟨1, 1, [((((v₁ : K) * c₁ * c₁ + c₁ * c₁)) / ((3 : K) * c₂))]⟩,
       ⟨1, 0, [((((3 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ - (6 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ + (6 : K) * (v₁ : K) * c₁ * c₁ - (6 : K) * (v₃ : K) * c₁ * c₁ + (3 : K) * c₁ * c₁)) / ((8 : K)))]⟩,
       ⟨1, -1, [((((2 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₂ - (4 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₂ + (4 : K) * (v₁ : K) * c₁ * c₂ - (4 : K) * (v₃ : K) * c₁ * c₂ + (2 : K) * c₁ * c₂)) / ((3 : K)))]⟩,
       ⟨1, 1, [((v₁ : K) * c₁ + c₁)]⟩,
       ⟨1, 0, [((((v₁ : K) * (v₁ : K) * c₁ - (2 : K) * (v₁ : K) * (v₃ : K) * c₁ + (2 : K) * (v₁ : K) * c₁ - (2 : K) * (v₃ : K) * c₁ + c₁)) / ((2 : K)))]⟩,
       ⟨1, 0, [((((2 : K) * (v₁ : K) * (v₁ : K) * c₁ - (4 : K) * (v₁ : K) * (v₃ : K) * c₁ + (4 : K) * (v₁ : K) * c₁ - (4 : K) * (v₃ : K) * c₁ + (2 : K) * c₁)) / ((3 : K)))]⟩,
       ⟨1, -1, [((((2 : K) * (v₁ : K) * (v₁ : K) * c₁ - (4 : K) * (v₁ : K) * (v₃ : K) * c₁ + (4 : K) * (v₁ : K) * c₁ - (4 : K) * (v₃ : K) * c₁ + (2 : K) * c₁)) / ((9 : K)))]⟩,
       ⟨1, -1, [(((-(v₁ : K) * (v₁ : K) * c₁ * c₁ + (2 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ - (2 : K) * (v₁ : K) * c₁ * c₁ + (2 : K) * (v₃ : K) * c₁ * c₁ - c₁ * c₁)) / ((4 : K)))]⟩,
       ⟨1, 1, [(((-(v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ + (2 : K) * (v₁ : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ - (3 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ + (4 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ - (3 : K) * (v₁ : K) * c₁ * c₁ * c₁ + (2 : K) * (v₃ : K) * c₁ * c₁ * c₁ - c₁ * c₁ * c₁)) / ((3 : K)))]⟩,
       ⟨1, -1, [((((v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ - (4 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ + (4 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ + (4 : K) * (v₁ : K) * (v₁ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ - (12 : K) * (v₁ : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ + (6 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ + (8 : K) * (v₁ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ - (12 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ + (4 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ + (4 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ - (4 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ + c₁ * c₁ * c₁ * c₁)) / ((12 : K)))]⟩,
       ⟨1, 0, [((((v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ - (2 : K) * (v₁ : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ + (3 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ - (4 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ + (3 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ - (2 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ + c₁ * c₁ * c₁ * c₁)) / ((6 : K)))]⟩,
       ⟨1, 1, [((((3 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ - (6 : K) * (v₁ : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ + (9 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ - (12 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ + (9 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ - (6 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ + (3 : K) * c₁ * c₁ * c₁ * c₁)) / ((8 : K)))]⟩,
       ⟨1, 0, [(((-(v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ + (2 : K) * (v₁ : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ - (3 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ + (4 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ - (3 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ + (2 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ - c₁ * c₁ * c₁ * c₁)) / ((8 : K)))]⟩,
       ⟨1, 0, [((((v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (4 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (5 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (4 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (16 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (10 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (12 : K) * (v₁ : K) * (v₁ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (24 : K) * (v₁ : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (10 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (12 : K) * (v₁ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (16 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (5 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (4 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (4 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + c₁ * c₁ * c₁ * c₁ * c₁)) / ((12 : K)))]⟩,
       ⟨1, 1, [(((-(2 : K) * (v₁ : K) * c₁ * c₁ - (2 : K) * c₁ * c₁)) / ((3 : K)))]⟩,
       ⟨1, 0, [(((-(v₁ : K) * (v₁ : K) * c₁ * c₁ + (2 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ - (2 : K) * (v₁ : K) * c₁ * c₁ + (2 : K) * (v₃ : K) * c₁ * c₁ - c₁ * c₁)) / ((3 : K)))]⟩,
       ⟨1, 0, [(((3 : K)) / ((2 : K) * c₁ * ((v₁ : K) - ((2 : K) * (v₃ : K)) + (1 : K)) * ((v₁ : K) + (1 : K))))]⟩,
       ⟨1, 0, [(((-(9 : K) * c₁)) / ((8 : K)))]⟩,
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
       ⟨1, 0, [((((v₁ : K) * (v₁ : K) * c₁ * c₁ - (2 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ + (2 : K) * (v₁ : K) * c₁ * c₁ - (2 : K) * (v₃ : K) * c₁ * c₁ + c₁ * c₁)) / ((2 : K)))]⟩,
       ⟨1, 0, [((((v₁ : K) * (v₁ : K) * c₁ * c₂ - (2 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₂ + (2 : K) * (v₁ : K) * c₁ * c₂ - (2 : K) * (v₃ : K) * c₁ * c₂ + c₁ * c₂)) / ((2 : K)))]⟩,
       ⟨1, 0, [((((v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₂ - (4 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₂ + (4 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₂ + (4 : K) * (v₁ : K) * (v₁ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₂ - (12 : K) * (v₁ : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₂ + (6 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₂ + (8 : K) * (v₁ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₂ - (12 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₂ + (4 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₂ + (4 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₂ - (4 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₂ + c₁ * c₁ * c₁ * c₂)) / ((6 : K)))]⟩,
       ⟨1, 0, [((((2 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ - (4 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ + (4 : K) * (v₁ : K) * c₁ * c₁ - (4 : K) * (v₃ : K) * c₁ * c₁ + (2 : K) * c₁ * c₁)) / ((3 : K)))]⟩,
       ⟨1, 0, [((((2 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₂ - (4 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₂ + (4 : K) * (v₁ : K) * c₁ * c₂ - (4 : K) * (v₃ : K) * c₁ * c₂ + (2 : K) * c₁ * c₂)) / ((3 : K)))]⟩,
       ⟨1, -1, [(((-(v₁ : K) * (v₁ : K) * c₁ * c₁ + (2 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ - (2 : K) * (v₁ : K) * c₁ * c₁ + (2 : K) * (v₃ : K) * c₁ * c₁ - c₁ * c₁)) / ((4 : K)))]⟩,
       ⟨1, -2, [(((-(v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₂ + (4 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₂ - (4 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₂ - (4 : K) * (v₁ : K) * (v₁ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₂ + (12 : K) * (v₁ : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₂ - (6 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₂ - (8 : K) * (v₁ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₂ + (12 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₂ - (4 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₂ - (4 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₂ + (4 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₂ - c₁ * c₁ * c₁ * c₂)) / ((18 : K)))]⟩,
       ⟨1, -1, [(((-(v₁ : K) * (v₁ : K) * c₁ * c₁ + (2 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ - (2 : K) * (v₁ : K) * c₁ * c₁ + (2 : K) * (v₃ : K) * c₁ * c₁ - c₁ * c₁)) / ((36 : K)))]⟩,
       ⟨1, -2, [((((v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₂ * c₂ - (6 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₂ * c₂ + (6 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₂ * c₂ + (12 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₂ * c₂ - (30 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₂ * c₂ + (15 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₂ * c₂ - (8 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₂ * c₂ + (48 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₂ * c₂ - (60 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₂ * c₂ + (20 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₂ * c₂ - (24 : K) * (v₁ : K) * (v₁ : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₂ * c₂ + (72 : K) * (v₁ : K) * (v₁ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₂ * c₂ - (60 : K) * (v₁ : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₂ * c₂ + (15 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₂ * c₂ - (24 : K) * (v₁ : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₂ * c₂ + (48 : K) * (v₁ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₂ * c₂ - (30 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₂ * c₂ + (6 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₂ * c₂ - (8 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₂ * c₂ + (12 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₂ * c₂ - (6 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₂ * c₂ + c₁ * c₁ * c₁ * c₁ * c₂ * c₂)) / ((27 : K)))]⟩,
       ⟨1, -1, [((((v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (6 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (6 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (12 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (30 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (15 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (8 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (48 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (60 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (20 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (24 : K) * (v₁ : K) * (v₁ : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (72 : K) * (v₁ : K) * (v₁ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (60 : K) * (v₁ : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (15 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (24 : K) * (v₁ : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (48 : K) * (v₁ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (30 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (6 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (8 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (12 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (6 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / ((18 : K)))]⟩,
       ⟨1, -1, [((((v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ - (8 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ + (8 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ + (24 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ - (56 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ + (28 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ - (32 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ + (144 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ - (168 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ + (56 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ + (16 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ - (160 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ + (360 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ - (280 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ + (70 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ + (64 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ - (320 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ + (480 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ - (280 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ + (56 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ + (96 : K) * (v₁ : K) * (v₁ : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ - (320 : K) * (v₁ : K) * (v₁ : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ + (360 : K) * (v₁ : K) * (v₁ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ - (168 : K) * (v₁ : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ + (28 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ + (64 : K) * (v₁ : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ - (160 : K) * (v₁ : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ + (144 : K) * (v₁ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ - (56 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ + (8 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ + (16 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ - (32 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ + (24 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ - (8 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ + c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₂)) / ((36 : K)))]⟩,
       ⟨1, -2, [(((-(v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ * c₂ + (8 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ * c₂ - (8 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ * c₂ - (24 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ * c₂ + (56 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ * c₂ - (28 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ * c₂ + (32 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ * c₂ - (144 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ * c₂ + (168 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ * c₂ - (56 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ * c₂ - (16 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ * c₂ + (160 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ * c₂ - (360 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ * c₂ + (280 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ * c₂ - (70 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ * c₂ - (64 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ * c₂ + (320 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ * c₂ - (480 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ * c₂ + (280 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ * c₂ - (56 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ * c₂ - (96 : K) * (v₁ : K) * (v₁ : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ * c₂ + (320 : K) * (v₁ : K) * (v₁ : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ * c₂ - (360 : K) * (v₁ : K) * (v₁ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ * c₂ + (168 : K) * (v₁ : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ * c₂ - (28 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ * c₂ - (64 : K) * (v₁ : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ * c₂ + (160 : K) * (v₁ : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ * c₂ - (144 : K) * (v₁ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ * c₂ + (56 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ * c₂ - (8 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ * c₂ - (16 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ * c₂ + (32 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ * c₂ - (24 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ * c₂ + (8 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ * c₂ - c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ * c₂)) / ((324 : K)))]⟩,
       ⟨1, -1, [((((v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ - (6 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ + (6 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ + (12 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ - (30 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ + (15 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ - (8 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ + (48 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ - (60 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ + (20 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ - (24 : K) * (v₁ : K) * (v₁ : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ + (72 : K) * (v₁ : K) * (v₁ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ - (60 : K) * (v₁ : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ + (15 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ - (24 : K) * (v₁ : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ + (48 : K) * (v₁ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ - (30 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ + (6 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ - (8 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ + (12 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ - (6 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ + c₁ * c₁ * c₁ * c₁ * c₁ * c₂)) / ((18 : K)))]⟩,
       ⟨1, -1, [((((v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ - (6 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ + (6 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ + (12 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ - (30 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ + (15 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ - (8 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ + (48 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ - (60 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ + (20 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ - (24 : K) * (v₁ : K) * (v₁ : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ + (72 : K) * (v₁ : K) * (v₁ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ - (60 : K) * (v₁ : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ + (15 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ - (24 : K) * (v₁ : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ + (48 : K) * (v₁ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ - (30 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ + (6 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ - (8 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ + (12 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ - (6 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ + c₁ * c₁ * c₁ * c₁ * c₁ * c₂)) / ((72 : K)))]⟩,
       ⟨1, 0, [(((-(v₁ : K) * (v₁ : K) * c₁ * c₂ + (2 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₂ - (2 : K) * (v₁ : K) * c₁ * c₂ + (2 : K) * (v₃ : K) * c₁ * c₂ - c₁ * c₂)) / ((2 : K)))]⟩,
       ⟨1, -1, [((((v₁ : K) * (v₁ : K) * c₂ * c₂ - (2 : K) * (v₁ : K) * (v₃ : K) * c₂ * c₂ + (2 : K) * (v₁ : K) * c₂ * c₂ - (2 : K) * (v₃ : K) * c₂ * c₂ + c₂ * c₂)) / ((18 : K)))]⟩,
       ⟨1, 0, [(((-c₂)) / ((4 : K) * c₁))]⟩,
       ⟨1, 0, [(((-(2 : K))) / (c₁ * c₂ * ((v₁ : K) - ((2 : K) * (v₃ : K)) + (1 : K)) * ((v₁ : K) + (1 : K))))]⟩,
       ⟨1, 1, [(((18 : K)) / (c₂ * c₂ * ((v₁ : K) - ((2 : K) * (v₃ : K)) + (1 : K)) * ((v₁ : K) + (1 : K))))]⟩,
       ⟨1, 0, [(((-(4 : K) * c₁)) / (c₂))]⟩,
       ⟨⟨1, 1, [(((-(2 : K))) / (c₂ * ((v₁ : K) - ((2 : K) * (v₃ : K)) + (1 : K))))]⟩, ⟨1, 2, [(((-(12 : K) * c₁ * c₁)) / (c₂ * c₂ * ((v₁ : K) - ((2 : K) * (v₃ : K)) + (1 : K))))]⟩, ⟨1, 0, [(((-(1 : K))) / (c₂))]⟩, ⟨1, 1, [(((-(6 : K) * c₁ * c₁)) / (c₂ * c₂))]⟩⟩,
       ⟨⟨1, 0, [(((-(v₁ : K) * (v₁ : K) * c₁ * c₂ + (2 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₂ - (2 : K) * (v₁ : K) * c₁ * c₂ + (2 : K) * (v₃ : K) * c₁ * c₂ - c₁ * c₂)) / ((2 : K)))]⟩, ⟨1, 0, [((3 : K) * c₁)]⟩, ⟨1, 0, [((((2 : K) * (v₁ : K) * (v₁ : K) * c₁ - (4 : K) * (v₁ : K) * (v₃ : K) * c₁ + (4 : K) * (v₁ : K) * c₁ - (4 : K) * (v₃ : K) * c₁ + (2 : K) * c₁)) / ((3 : K)))]⟩, ⟨1, 0, [(((-(4 : K) * c₁)) / (c₂))]⟩⟩,
       ⟨⟨1, -1, [((((v₁ : K) * (v₁ : K) * c₂ * c₂ - (2 : K) * (v₁ : K) * (v₃ : K) * c₂ * c₂ + (2 : K) * (v₁ : K) * c₂ * c₂ - (2 : K) * (v₃ : K) * c₂ * c₂ + c₂ * c₂)) / ((18 : K)))]⟩, ⟨1, -1, [(((-(v₁ : K) * (v₁ : K) * c₁ * c₂ * c₂ + (2 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₂ * c₂ - (2 : K) * (v₁ : K) * c₁ * c₂ * c₂ + (2 : K) * (v₃ : K) * c₁ * c₂ * c₂ - c₁ * c₂ * c₂)) / ((16 : K)))]⟩, ⟨1, -1, [(((-(v₁ : K) * (v₁ : K) * c₂ + (2 : K) * (v₁ : K) * (v₃ : K) * c₂ - (2 : K) * (v₁ : K) * c₂ + (2 : K) * (v₃ : K) * c₂ - c₂)) / ((18 : K)))]⟩, ⟨1, -1, [((((v₁ : K) * (v₁ : K) * c₁ * c₂ - (2 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₂ + (2 : K) * (v₁ : K) * c₁ * c₂ - (2 : K) * (v₃ : K) * c₁ * c₂ + c₁ * c₂)) / ((16 : K)))]⟩⟩⟩ := by
  dsimp (config := { zeta := true, beta := true, iota := true, proj := true }) only [B1StepStgCond]
  try generalize h__d1 : ((v₁ : K) + (1 : K)) = d__1 at *
  try generalize h__d2 : ((v₁ : K) - ((2 : K) * (v₃ : K)) + (1 : K)) = d__2 at *
  refine ⟨⟨by omega, by omega, by omega, by omega, by omega, by omega,
      by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
      by omega, by omega, by omega, by omega⟩,
     ⟨by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (hc1) hv_nz2) hv_nz1) ((by norm_num : (2 : K) ≠ 0)))⟩, by b1_jp,
      (by b1_om), by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (2 : K) ≠ 0)) hc1) hv_nz2) hv_nz1) ((by norm_num : (9 : K) ≠ 0)))⟩, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-1 : K) ≠ 0)) hc1) hc1) hc1) hc1) hv_nz2) hv_nz1) hv_nz1) ((by norm_num : (8 : K) ≠ 0)))⟩, by b1_jp,
      (by b1_om), by b1_jp⟩,
     ⟨⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hc1) hc1) hc1) hc1) hc1) hv_nz2) hv_nz2) hv_nz1) hv_nz1) hv_nz1) ((by norm_num : (12 : K) ≠ 0))), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hc1) hc1) hc1) hc1) hc1) hv_nz2) hv_nz2) hv_nz1) hv_nz1) hv_nz1) ((by norm_num : (12 : K) ≠ 0))), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hc1) hc1) hc1) hc1) hc1) hv_nz2) hv_nz2) hv_nz1) hv_nz1) hv_nz1) ((by norm_num : (12 : K) ≠ 0))), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-1 : K) ≠ 0)) hc1) hc1) hc1) hv_nz2) hv_nz1) hv_nz1) ((by norm_num : (3 : K) ≠ 0))), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-1 : K) ≠ 0)) hc1) hc1) hc1) hv_nz2) hv_nz1) hv_nz1) ((by norm_num : (3 : K) ≠ 0))), by b1_om, by b1_om, by b1_eq⟩,
      by b1_jp,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-1 : K) ≠ 0)) hc1) hc1) hv_nz2) hv_nz1) ((by norm_num : (4 : K) ≠ 0))), by b1_om, by b1_om, by b1_eq⟩⟩,
     ⟨by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev⟩,
     ⟨by b1_jp, (by b1_om), by b1_jp, by b1_jp,
      by b1_jp, (by b1_om), by b1_jp,
      by b1_jp, by b1_jp, ⟨by b1_om, by b1_om, by b1_om, by b1_zto, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-1 : K) ≠ 0)) hc1) hc1) hv_nz2) hv_nz1) ((by norm_num : (36 : K) ≠ 0)))⟩, by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_zto, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-1 : K) ≠ 0)) hc2) hc2) hc1) hc1) hc1) hc1) hc1) hc1) hv_nz2) hv_nz2) hv_nz2) hv_nz2) hv_nz1) hv_nz1) hv_nz1) hv_nz1) ((by norm_num : (324 : K) ≠ 0)))⟩, by b1_jp,
      (by b1_om), by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_zto, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hc2) hc1) hc1) hc1) hc1) hc1) hv_nz2) hv_nz2) hv_nz2) hv_nz1) hv_nz1) hv_nz1) ((by norm_num : (72 : K) ≠ 0)))⟩, by b1_jp⟩,
     ⟨⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-1 : K) ≠ 0)) hc1) hc1) hc1) hc1) hc1) hc1) hv_nz2) hv_nz2) hv_nz2) hv_nz1) hv_nz1) hv_nz1) ((by norm_num : (18 : K) ≠ 0))), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-1 : K) ≠ 0)) hc1) hc1) hc1) hc1) hc1) hc1) hv_nz2) hv_nz2) hv_nz2) hv_nz1) hv_nz1) hv_nz1) ((by norm_num : (18 : K) ≠ 0))), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-1 : K) ≠ 0)) hc1) hc1) hc1) hc1) hc1) hc1) hv_nz2) hv_nz2) hv_nz2) hv_nz1) hv_nz1) hv_nz1) ((by norm_num : (18 : K) ≠ 0))), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-1 : K) ≠ 0)) hc1) hc2) hv_nz2) hv_nz1) ((by norm_num : (2 : K) ≠ 0))), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hc2) hc2) hv_nz2) hv_nz1) ((by norm_num : (18 : K) ≠ 0))), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero ((by norm_num : (-1 : K) ≠ 0)) hc2) (mul_ne_zero ((by norm_num : (4 : K) ≠ 0)) hc1)), by b1_om, by b1_om, by b1_eq⟩,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp⟩⟩

set_option linter.unusedVariables false in
set_option maxHeartbeats 1200000 in
private theorem c2b_gt3_R0_cond {K : Type u} [Field K] [CharZero K]
    (v₁ v₂ v₃ : ℤ) {c₁ c₂ : K}
    (hc1 : c₁ ≠ 0) (hc2 : c₂ ≠ 0)
    (hv1 : 0 ≤ v₁)
    (hv2 : v₂ = v₁)
    (hlo : 3 * v₁ + 3 < v₃)
    (hv_nz1 : ((v₁ : K) + (1 : K)) ≠ 0)
    (hv_nz2 : ((v₁ : K) - ((2 : K) * (v₃ : K)) + (1 : K)) ≠ 0) :
    B1StepStgCond ⟨.XE (.TL), .XR, .XE (.TL), .XL, .XL, .XE (.TR), .XL, .XL, .XE (.TL), .XE (.TE 1), .XR, .XL, .XR, .XL, .XE (.TL), .XL⟩ (v₁) (v₁) (v₃) c₁ c₂
      ⟨(-v₁ - 1), 0, (-v₁), 0⟩ ⟨(-v₁ - 1), 0, (-v₁), 0⟩ ⟨0, (v₁ + 1), 1, (v₁ + 1)⟩
      ⟨⟨4, 1, [(2 : K)]⟩, ⟨3, 1, [(-c₁)]⟩, ⟨4, 0, [(((1 : K)) / (c₂))]⟩, ⟨3, 0, [(((-c₁)) / ((2 : K) * c₂))]⟩⟩
      ⟨⟨4, 1, [(3 : K)]⟩, ⟨2, 1, [(((-(3 : K) * c₁)) / ((2 : K)))]⟩, ⟨4, 0, [(((1 : K)) / (c₂))]⟩, ⟨2, 0, [(((-c₁)) / ((2 : K) * c₂))]⟩⟩
      ⟨⟨4, 1, [(3 : K)]⟩, ⟨2, 1, [(-(3 : K) * c₁)]⟩, ⟨4, 0, [(((2 : K)) / (c₂))]⟩, ⟨2, 0, [(((-(2 : K) * c₁)) / (c₂))]⟩⟩
      ⟨(-2 * v₁ + v₃ - 2), (-v₁ + v₃ - 1), (-v₁ + v₃), v₃⟩ ⟨(-v₃), (v₁ - v₃ + 1), (-v₁), 0⟩ ⟨(-v₃), (v₁ - v₃ + 1), 1, (v₁ + 1)⟩
      ⟨⟨2, 1, [(((-c₁)) / (c₂))]⟩,
       ⟨2, 1, [(((-(3 : K) * c₁)) / ((2 : K) * c₂))]⟩,
       ⟨1, 1, [(((-(6 : K) * c₁)) / (c₂))]⟩,
       ⟨1, 2, [(6 : K)]⟩,
       ⟨1, 1, [(((3 : K)) / (c₂))]⟩,
       ⟨1, 1, [(((-(4 : K) * c₁)) / (c₂ * c₂))]⟩,
       ⟨2, 0, [(((-c₁)) / (c₂ * c₂)), ((((2 : K) * c₁ * c₁)) / (c₂ * c₂))]⟩,
       ⟨2, 0, [(((c₁ * c₁)) / (c₂ * c₂))]⟩,
       ⟨2, 3, [(((-(9 : K) * c₁)) / (c₂))]⟩,
       ⟨1, 1, [(((-(3 : K) * c₁ * c₁ * c₁)) / ((2 : K) * c₂ * c₂ * c₂))]⟩,
       ⟨1, 2, [(((-(3 : K) * c₁ * c₁ * c₁)) / (c₂ * c₂))]⟩,
       ⟨2, 3, [((((9 : K) * c₁ * c₁)) / (c₂))]⟩,
       ⟨1, 2, [(((-(9 : K) * c₁ * c₁)) / ((4 : K) * c₂))]⟩,
       ⟨1, 3, [(((-(9 : K) * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂))]⟩,
       ⟨1, 2, [(-(3 : K) * c₁)]⟩,
       ⟨1, 1, [(((-(3 : K) * c₁)) / ((2 : K) * c₂))]⟩,
       ⟨1, -1, [(((-c₂ * c₂)) / ((4 : K) * c₁))]⟩,
       ⟨2, 0, [(-c₁)]⟩,
       ⟨1, 0, [(1 : K)]⟩,
       ⟨1, 0, [(1 : K)]⟩,
       ⟨2, 0, [(1 : K), (-(2 : K) * c₁)]⟩,
       ⟨1, 0, [c₁]⟩,
       ⟨1, 0, [c₂]⟩,
       ⟨1, 0, [(1 : K)]⟩,
       ⟨1, 0, [c₁]⟩,
       ⟨1, 0, [c₂]⟩,
       ⟨1, 0, [(1 : K)]⟩,
       ⟨2, 0, [c₁, (-(2 : K) * (v₁ : K) * c₁ * c₁)]⟩,
       ⟨1, 0, [c₂]⟩,
       ⟨1, 0, [(1 : K)]⟩,
       ⟨1, 1, [((((3 : K) * c₁)) / (c₂))]⟩,
       ⟨1, 1, [(3 : K)]⟩,
       ⟨1, 2, [((((9 : K) * c₁)) / ((2 : K) * c₂))]⟩,
       ⟨1, 1, [(((-(4 : K) * c₁ * c₁)) / (c₂ * c₂))]⟩,
       ⟨1, 0, [(1 : K)]⟩,
       ⟨1, 0, [(((c₁ * c₁)) / (c₂ * c₂))]⟩,
       ⟨1, 0, [(((-c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂))]⟩,
       ⟨1, 1, [((((2 : K) * (v₁ : K) * c₁ * c₁ * c₁ + (2 : K) * c₁ * c₁ * c₁)) / (c₂ * c₂))]⟩,
       ⟨1, 2, [(((-(8 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (8 : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 2, [((((6 : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 3, [((((24 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (24 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 3, [((((12 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (12 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 1, [(((-(3 : K) * c₁ * c₁ * c₁)) / ((2 : K) * c₂ * c₂ * c₂))]⟩,
       ⟨1, 1, [(((-(3 : K) * c₁ * c₁ * c₁)) / ((2 : K) * c₂ * c₂ * c₂))]⟩,
       ⟨1, 1, [(-(4 : K) * (v₁ : K) * c₁ - (4 : K) * c₁)]⟩,
       ⟨1, 1, [(-(2 : K) * (v₁ : K) * c₁ - (2 : K) * c₁)]⟩,
       ⟨1, -1, [(((c₂ * c₂)) / ((4 : K) * c₁ * c₁))]⟩,
       ⟨1, -1, [(((-(1 : K))) / ((4 : K) * c₁ * ((v₁ : K) + (1 : K))))]⟩,
       ⟨1, -1, [(((-(1 : K))) / ((2 : K) * c₁ * ((v₁ : K) + (1 : K))))]⟩,
       ⟨1, 1, [((((4 : K) * c₁ * c₁)) / (c₂ * c₂))]⟩,
       ⟨⟨1, 1, [(((-(3 : K))) / ((2 : K) * c₁ * ((v₁ : K) + (1 : K))))]⟩, ⟨1, 1, [(((3 : K)) / ((2 : K) * ((v₁ : K) + (1 : K))))]⟩, ⟨1, 0, [(((-(3 : K))) / ((4 : K) * c₁ * c₂ * ((v₁ : K) + (1 : K))))]⟩, ⟨1, 0, [(((3 : K)) / ((4 : K) * c₂ * ((v₁ : K) + (1 : K))))]⟩⟩,
       ⟨⟨1, 1, [(-(4 : K) * (v₁ : K) * c₁ - (4 : K) * c₁)]⟩, ⟨1, 1, [((4 : K) * (v₁ : K) * c₁ * c₁ + (4 : K) * c₁ * c₁)]⟩, ⟨1, 1, [(((-(4 : K) * c₁)) / (c₂ * c₂))]⟩, ⟨1, 1, [((((4 : K) * c₁ * c₁)) / (c₂ * c₂))]⟩⟩,
       ⟨⟨1, 1, [(-(2 : K) * (v₁ : K) * c₁ - (2 : K) * c₁)]⟩, ⟨1, 1, [((2 : K) * (v₁ : K) * c₁ * c₁ + (2 : K) * c₁ * c₁)]⟩, ⟨1, -1, [(((-(1 : K))) / ((4 : K) * c₁))]⟩, ⟨1, -1, [(((1 : K)) / ((4 : K)))]⟩⟩⟩ := by
  dsimp (config := { zeta := true, beta := true, iota := true, proj := true }) only [B1StepStgCond]
  try generalize h__d1 : ((v₁ : K) + (1 : K)) = d__1 at *
  try generalize h__d2 : ((v₁ : K) - ((2 : K) * (v₃ : K)) + (1 : K)) = d__2 at *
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
     ⟨⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-9 : K) ≠ 0)) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-9 : K) ≠ 0)) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-9 : K) ≠ 0)) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero ((by norm_num : (-9 : K) ≠ 0)) hc1) (hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero ((by norm_num : (-9 : K) ≠ 0)) hc1) (hc2)), by b1_om, by b1_om, by b1_eq⟩,
      by b1_jp,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (hc1) hc1) (mul_ne_zero (hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩⟩,
     ⟨by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev⟩,
     ⟨by b1_jp, (by b1_om), by b1_jp, by b1_jp,
      by b1_jp, ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (by norm_num : (1 : K) ≠ 0)⟩, by b1_jp,
      by b1_jp, by b1_jp, ⟨by b1_om, by b1_om, by b1_om, by b1_zto, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (2 : K) ≠ 0)) hv_nz1) hc1) hc1) hc1) (mul_ne_zero (hc2) hc2))⟩, by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-3 : K) ≠ 0)) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (2 : K) ≠ 0)) hc2) hc2) hc2))⟩, by b1_jp,
      (by b1_om), by b1_jp⟩,
     ⟨⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-6 : K) ≠ 0)) hc1) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-6 : K) ≠ 0)) hc1) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-6 : K) ≠ 0)) hc1) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal mul_ne_zero (mul_ne_zero ((by norm_num : (-4 : K) ≠ 0)) hc1) hv_nz1, by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal mul_ne_zero (mul_ne_zero ((by norm_num : (-2 : K) ≠ 0)) hc1) hv_nz1, by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (hc2) hc2) (mul_ne_zero (mul_ne_zero ((by norm_num : (4 : K) ≠ 0)) hc1) hc1)), by b1_om, by b1_om, by b1_eq⟩,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp⟩⟩

set_option linter.unusedVariables false in
set_option maxHeartbeats 1200000 in
private theorem c2b_gt3_R1_cond {K : Type u} [Field K] [CharZero K]
    (v₁ v₂ v₃ : ℤ) {c₁ c₂ : K}
    (hc1 : c₁ ≠ 0) (hc2 : c₂ ≠ 0)
    (hv1 : 0 ≤ v₁)
    (hv2 : v₂ = v₁)
    (hlo : 3 * v₁ + 3 < v₃)
    (hv_nz1 : ((v₁ : K) + (1 : K)) ≠ 0)
    (hv_nz2 : ((v₁ : K) - ((2 : K) * (v₃ : K)) + (1 : K)) ≠ 0) :
    B1StepStgCond ⟨.XE (.TL), .XR, .XE (.TL), .XL, .XL, .XE (.TR), .XL, .XL, .XE (.TE 0), .XE (.TE 0), .XR, .XL, .XE (.TR), .XL, .XE (.TE 0), .XE (.TL)⟩ (v₁) (v₁) (v₃) c₁ c₂
      ⟨(-v₁ - 1), 0, (-v₁), 0⟩ ⟨(-v₁ - 1), 0, (-v₁), 0⟩ ⟨(-v₃), (v₁ - v₃ + 1), 1, (v₁ + 1)⟩
      ⟨⟨4, 1, [(1 : K)]⟩, ⟨3, 1, [(((-c₁)) / ((3 : K)))]⟩, ⟨4, 0, [(((2 : K)) / (c₂))]⟩, ⟨3, 0, [(((-(2 : K) * c₁)) / ((3 : K) * c₂))]⟩⟩
      ⟨⟨4, 1, [(1 : K)]⟩, ⟨2, 1, [(((-c₁)) / ((4 : K)))]⟩, ⟨4, 0, [(((3 : K)) / (c₂))]⟩, ⟨2, 0, [(((-(3 : K) * c₁)) / ((4 : K) * c₂))]⟩⟩
      ⟨⟨1, 1, [(-(2 : K) * (v₁ : K) * c₁ - (2 : K) * c₁)]⟩, ⟨1, 1, [((2 : K) * (v₁ : K) * c₁ * c₁ + (2 : K) * c₁ * c₁)]⟩, ⟨1, -1, [(((-(1 : K))) / ((4 : K) * c₁))]⟩, ⟨1, -1, [(((1 : K)) / ((4 : K)))]⟩⟩
      ⟨(-v₁ - v₂ + v₃ - 2), (-v₁ + v₃ - 1), (-v₂), 0⟩ ⟨(-v₁ + v₂ - v₃), (v₂ - v₃ + 1), (-v₁), 0⟩ ⟨(-v₃), (v₁ - v₃ + 1), 1, (v₁ + 1)⟩
      ⟨⟨1, 1, [(((-(2 : K) * c₁)) / ((3 : K) * c₂))]⟩,
       ⟨1, 1, [(((-(3 : K) * c₁)) / ((4 : K) * c₂))]⟩,
       ⟨1, 0, [(((-(v₁ : K) * c₁ - c₁)) / ((2 : K)))]⟩,
       ⟨1, 2, [(1 : K)]⟩,
       ⟨1, 1, [(((-(4 : K) * (v₁ : K) * c₁ - (4 : K) * c₁)) / (c₂))]⟩,
       ⟨1, 0, [(((3 : K)) / ((4 : K) * c₂))]⟩,
       ⟨1, -1, [(((1 : K)) / ((6 : K) * c₂))]⟩,
       ⟨1, -1, [(((-(3 : K) * c₁)) / ((16 : K) * c₂))]⟩,
       ⟨1, 3, [((((4 : K) * (v₁ : K) * c₁ * c₁ + (4 : K) * c₁ * c₁)) / ((3 : K) * c₂))]⟩,
       ⟨1, 0, [(((-(v₁ : K) * c₁ * c₁ * c₁ - c₁ * c₁ * c₁)) / ((4 : K) * c₂ * c₂))]⟩,
       ⟨1, 1, [(((c₁ * c₁)) / ((16 : K) * c₂))]⟩,
       ⟨1, 3, [(((-(3 : K) * (v₁ : K) * c₁ * c₁ * c₁ - (3 : K) * c₁ * c₁ * c₁)) / ((2 : K) * c₂))]⟩,
       ⟨1, 2, [((((v₁ : K) * c₁ * c₁ * c₁ + c₁ * c₁ * c₁)) / ((3 : K) * c₂))]⟩,
       ⟨1, 2, [(((-(v₁ : K) * c₁ * c₁ * c₁ - c₁ * c₁ * c₁)) / ((4 : K) * c₂ * c₂))]⟩,
       ⟨1, 2, [(((-c₁)) / ((3 : K)))]⟩,
       ⟨1, 1, [((((4 : K) * (v₁ : K) * c₁ * c₁ + (4 : K) * c₁ * c₁)) / ((3 : K) * c₂))]⟩,
       ⟨1, 0, [((((4 : K) * c₂)) / ((3 : K)))]⟩,
       ⟨1, 0, [(((-(9 : K) * c₁)) / ((8 : K)))]⟩,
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
       ⟨1, 1, [(((-(4 : K) * (v₁ : K) * c₁ * c₁ - (4 : K) * c₁ * c₁)) / (c₂))]⟩,
       ⟨1, 1, [(-(4 : K) * (v₁ : K) * c₁ - (4 : K) * c₁)]⟩,
       ⟨1, 2, [((((16 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ + (32 : K) * (v₁ : K) * c₁ * c₁ * c₁ + (16 : K) * c₁ * c₁ * c₁)) / ((3 : K) * c₂))]⟩,
       ⟨1, 0, [((((3 : K) * c₁)) / ((4 : K) * c₂))]⟩,
       ⟨1, 0, [(((7 : K)) / ((4 : K)))]⟩,
       ⟨1, -1, [(((-(3 : K) * c₁)) / ((16 : K) * c₂))]⟩,
       ⟨1, -2, [(((-c₁)) / ((32 : K) * c₂))]⟩,
       ⟨1, -1, [(((-c₁)) / ((48 : K) * c₂))]⟩,
       ⟨1, -1, [(((-c₁ * c₁)) / ((64 : K) * c₂ * c₂))]⟩,
       ⟨1, 0, [(((-(3 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ - (3 : K) * c₁ * c₁ * c₁ * c₁)) / ((16 : K) * c₂ * c₂ * c₂))]⟩,
       ⟨1, 0, [(((-(v₁ : K) * c₁ * c₁ * c₁ * c₁ - c₁ * c₁ * c₁ * c₁)) / ((16 : K) * c₂ * c₂ * c₂))]⟩,
       ⟨1, 0, [(((-(v₁ : K) * c₁ * c₁ * c₁ * c₁ - c₁ * c₁ * c₁ * c₁)) / ((48 : K) * c₂ * c₂ * c₂))]⟩,
       ⟨1, 0, [(((-(17 : K) * (v₁ : K) * c₁ * c₁ * c₁ - (17 : K) * c₁ * c₁ * c₁)) / ((48 : K) * c₂ * c₂))]⟩,
       ⟨1, 0, [(((-(17 : K) * (v₁ : K) * c₁ * c₁ * c₁ - (17 : K) * c₁ * c₁ * c₁)) / ((48 : K) * c₂ * c₂))]⟩,
       ⟨1, 0, [(((-(1 : K))) / ((3 : K)))]⟩,
       ⟨1, 0, [(((-(1 : K))) / ((9 : K)))]⟩,
       ⟨1, 0, [(((-(17 : K) * c₂)) / ((9 : K) * c₁))]⟩,
       ⟨1, 0, [(-(3 : K))]⟩,
       ⟨1, 0, [(-(9 : K))]⟩,
       ⟨1, 0, [(((-(9 : K) * c₁)) / ((17 : K) * c₂))]⟩,
       ⟨⟨1, 2, [(-(3 : K))]⟩, ⟨1, 2, [((3 : K) * c₁)]⟩, ⟨1, 1, [((((12 : K) * (v₁ : K) * c₁ + (12 : K) * c₁)) / (c₂))]⟩, ⟨1, 1, [(((-(12 : K) * (v₁ : K) * c₁ * c₁ - (12 : K) * c₁ * c₁)) / (c₂))]⟩⟩,
       ⟨⟨1, 0, [(((-(1 : K))) / ((3 : K)))]⟩, ⟨1, 0, [((((4 : K) * c₁)) / ((17 : K)))]⟩, ⟨1, 0, [(((3 : K)) / ((4 : K) * c₂))]⟩, ⟨1, 0, [(((-(9 : K) * c₁)) / ((17 : K) * c₂))]⟩⟩,
       ⟨⟨1, 0, [(((-(1 : K))) / ((9 : K)))]⟩, ⟨1, 0, [((c₁) / ((8 : K)))]⟩, ⟨1, -1, [(((-(17 : K))) / ((54 : K) * c₁))]⟩, ⟨1, -1, [(((17 : K)) / ((48 : K)))]⟩⟩⟩ := by
  dsimp (config := { zeta := true, beta := true, iota := true, proj := true }) only [B1StepStgCond]
  try generalize h__d1 : ((v₁ : K) + (1 : K)) = d__1 at *
  try generalize h__d2 : ((v₁ : K) - ((2 : K) * (v₃ : K)) + (1 : K)) = d__2 at *
  refine ⟨⟨by omega, by omega, by omega, by omega, by omega, by omega,
      by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
      by omega, by omega, by omega, by omega⟩,
     ⟨by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-4 : K) ≠ 0)) hc1) hv_nz1) (hc2))⟩, by b1_jp,
      (by b1_om), by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero ((by norm_num : (1 : K) ≠ 0)) (mul_ne_zero ((by norm_num : (6 : K) ≠ 0)) hc2))⟩, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hv_nz1) hc1) hc1) hc1) (mul_ne_zero ((by norm_num : (3 : K) ≠ 0)) hc2))⟩, by b1_jp,
      (by b1_om), by b1_jp⟩,
     ⟨⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-1 : K) ≠ 0)) hv_nz1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero ((by norm_num : (4 : K) ≠ 0)) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-1 : K) ≠ 0)) hv_nz1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero ((by norm_num : (4 : K) ≠ 0)) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-1 : K) ≠ 0)) hv_nz1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero ((by norm_num : (4 : K) ≠ 0)) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (4 : K) ≠ 0)) hv_nz1) hc1) hc1) (mul_ne_zero ((by norm_num : (3 : K) ≠ 0)) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (4 : K) ≠ 0)) hv_nz1) hc1) hc1) (mul_ne_zero ((by norm_num : (3 : K) ≠ 0)) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      by b1_jp,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero ((by norm_num : (-3 : K) ≠ 0)) hc1) (mul_ne_zero ((by norm_num : (16 : K) ≠ 0)) hc2)), by b1_om, by b1_om, by b1_eq⟩⟩,
     ⟨by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev⟩,
     ⟨by b1_jp, (by b1_om), by b1_jp, by b1_jp,
      by b1_jp, ⟨by b1_om, by b1_om, by b1_om, by b1_zto, by b1_nz_goal (div_ne_zero ((by norm_num : (7 : K) ≠ 0)) ((by norm_num : (4 : K) ≠ 0)))⟩, by b1_jp,
      by b1_jp, by b1_jp, ⟨by b1_om, by b1_om, by b1_om, by b1_zto, by b1_nz_goal (div_ne_zero (mul_ne_zero ((by norm_num : (-1 : K) ≠ 0)) hc1) (mul_ne_zero ((by norm_num : (48 : K) ≠ 0)) hc2))⟩, by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-1 : K) ≠ 0)) hv_nz1) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (16 : K) ≠ 0)) hc2) hc2) hc2))⟩, by b1_jp,
      (by b1_om), by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_zto, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-17 : K) ≠ 0)) hv_nz1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero ((by norm_num : (48 : K) ≠ 0)) hc2) hc2))⟩, by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-17 : K) ≠ 0)) hv_nz1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero ((by norm_num : (48 : K) ≠ 0)) hc2) hc2))⟩, by b1_jp⟩,
     ⟨⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (3 : K) ≠ 0)) hv_nz1) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (16 : K) ≠ 0)) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (3 : K) ≠ 0)) hv_nz1) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (16 : K) ≠ 0)) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (3 : K) ≠ 0)) hv_nz1) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (16 : K) ≠ 0)) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero ((by norm_num : (-1 : K) ≠ 0)) ((by norm_num : (3 : K) ≠ 0))), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero ((by norm_num : (-1 : K) ≠ 0)) ((by norm_num : (9 : K) ≠ 0))), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero ((by norm_num : (-17 : K) ≠ 0)) hc2) (mul_ne_zero ((by norm_num : (9 : K) ≠ 0)) hc1)), by b1_om, by b1_om, by b1_eq⟩,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp⟩⟩

set_option linter.unusedVariables false in
set_option maxHeartbeats 1200000 in
private theorem c2b_gt3_R2_cond {K : Type u} [Field K] [CharZero K]
    (v₁ v₂ v₃ : ℤ) {c₁ c₂ : K}
    (hc1 : c₁ ≠ 0) (hc2 : c₂ ≠ 0)
    (hv1 : 0 ≤ v₁)
    (hv2 : v₂ = v₁)
    (hlo : 3 * v₁ + 3 < v₃)
    (hv_nz1 : ((v₁ : K) + (1 : K)) ≠ 0)
    (hv_nz2 : ((v₁ : K) - ((2 : K) * (v₃ : K)) + (1 : K)) ≠ 0) :
    B1StepStgCond ⟨.XE (.TL), .XR, .XE (.TL), .XL, .XL, .XE (.TR), .XL, .XL, .XR, .XE (.TE 0), .XE (.TR), .XL, .XE (.TR), .XL, .XL, .XL⟩ (v₁) (v₁) (v₃) c₁ c₂
      ⟨(-v₁ - 1), 0, (-v₁), 0⟩ ⟨(-v₁ + v₂ - v₃), (v₂ - v₃ + 1), (-v₁), 0⟩ ⟨(-v₃), (v₁ - v₃ + 1), (-v₁), 0⟩
      ⟨⟨4, 1, [(1 : K)]⟩, ⟨2, 1, [(((-c₁)) / ((2 : K)))]⟩, ⟨4, 0, [(((1 : K)) / (c₂))]⟩, ⟨3, 0, [(((-c₁)) / ((2 : K) * c₂))]⟩⟩
      ⟨⟨1, 0, [(((-(1 : K))) / ((3 : K)))]⟩, ⟨1, 0, [((((4 : K) * c₁)) / ((17 : K)))]⟩, ⟨1, 0, [(((3 : K)) / ((4 : K) * c₂))]⟩, ⟨1, 0, [(((-(9 : K) * c₁)) / ((17 : K) * c₂))]⟩⟩
      ⟨⟨1, 1, [(-(4 : K) * (v₁ : K) * c₁ - (4 : K) * c₁)]⟩, ⟨1, 1, [((4 : K) * (v₁ : K) * c₁ * c₁ + (4 : K) * c₁ * c₁)]⟩, ⟨1, 1, [(((-(4 : K) * c₁)) / (c₂ * c₂))]⟩, ⟨1, 1, [((((4 : K) * c₁ * c₁)) / (c₂ * c₂))]⟩⟩
      ⟨(-v₁ - 1), (v₁ - v₂), (-v₂), (2 * v₁ - 2 * v₂)⟩ ⟨(-v₁ + v₂ - v₃), (2 * v₁ - v₃ + 2), (-2 * v₁ - 1), (v₁ - v₂)⟩ ⟨(-2 * v₁ + 2 * v₂ - v₃), (-v₁ + 2 * v₂ - v₃ + 1), (-2 * v₁ + v₂), (-v₁ + v₂)⟩
      ⟨⟨1, 1, [(((-c₁)) / ((2 : K) * c₂))]⟩,
       ⟨1, 0, [((((3 : K) * c₁)) / ((17 : K) * c₂))]⟩,
       ⟨1, 2, [(((-(16 : K) * (v₁ : K) * c₁ * c₁ * c₁ - (16 : K) * c₁ * c₁ * c₁)) / (c₂ * c₂))]⟩,
       ⟨1, 1, [(((-(1 : K))) / ((3 : K)))]⟩,
       ⟨1, 1, [(((-(4 : K) * (v₁ : K) * c₁ - (4 : K) * c₁)) / (c₂))]⟩,
       ⟨1, 2, [((((3 : K) * c₁ * c₁)) / (c₂ * c₂ * c₂))]⟩,
       ⟨1, 1, [((((2 : K) * c₁ * c₁)) / (c₂ * c₂ * c₂))]⟩,
       ⟨1, 1, [(((-(36 : K) * c₁ * c₁ * c₁)) / ((17 : K) * c₂ * c₂ * c₂))]⟩,
       ⟨1, 2, [(((-(2 : K) * (v₁ : K) * c₁ * c₁ - (2 : K) * c₁ * c₁)) / ((3 : K) * c₂))]⟩,
       ⟨1, 2, [(((-(72 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (72 : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / ((17 : K) * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 2, [(((-(6 : K) * c₁ * c₁ * c₁ * c₁)) / ((17 : K) * c₂ * c₂ * c₂))]⟩,
       ⟨1, 2, [((((12 : K) * (v₁ : K) * c₁ * c₁ * c₁ + (12 : K) * c₁ * c₁ * c₁)) / ((17 : K) * c₂))]⟩,
       ⟨1, 1, [(((-(8 : K) * (v₁ : K) * c₁ * c₁ * c₁ - (8 : K) * c₁ * c₁ * c₁)) / ((17 : K) * c₂))]⟩,
       ⟨1, 3, [((((24 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (24 : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / ((17 : K) * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 1, [((c₁) / ((6 : K)))]⟩,
       ⟨1, 1, [((((2 : K) * (v₁ : K) * c₁ * c₁ + (2 : K) * c₁ * c₁)) / (c₂))]⟩,
       ⟨1, -2, [(((c₂ * c₂ * c₂)) / ((3 : K) * c₁ * c₁))]⟩,
       ⟨1, 0, [(((-(18 : K) * c₁)) / ((17 : K)))]⟩,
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
       ⟨1, 1, [(((-(4 : K) * (v₁ : K) * c₁ * c₁ - (4 : K) * c₁ * c₁)) / (c₂))]⟩,
       ⟨1, 1, [(-(4 : K) * (v₁ : K) * c₁ - (4 : K) * c₁)]⟩,
       ⟨1, 2, [((((8 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ + (16 : K) * (v₁ : K) * c₁ * c₁ * c₁ + (8 : K) * c₁ * c₁ * c₁)) / (c₂))]⟩,
       ⟨1, 2, [((((3 : K) * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂))]⟩,
       ⟨1, 2, [((((3 : K) * c₁ * c₁)) / (c₂ * c₂))]⟩,
       ⟨1, 1, [(((-(36 : K) * c₁ * c₁ * c₁)) / ((17 : K) * c₂ * c₂ * c₂))]⟩,
       ⟨1, 2, [(((-(72 : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / ((17 : K) * c₂ * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 1, [(((-(2 : K) * c₁ * c₁ * c₁)) / ((17 : K) * c₂ * c₂ * c₂))]⟩,
       ⟨1, 3, [(((-(6 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / ((17 : K) * c₂ * c₂ * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 4, [(((-(216 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (216 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / ((17 : K) * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 4, [(((-(24 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (24 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / ((17 : K) * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 4, [(((-(12 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (12 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / ((17 : K) * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 4, [(((-(216 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (216 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / ((17 : K) * c₂ * c₂ * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 4, [(((-(216 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (216 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / ((17 : K) * c₂ * c₂ * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 0, [(((-(1 : K))) / ((9 : K)))]⟩,
       ⟨1, 0, [(((-(1 : K))) / ((18 : K)))]⟩,
       ⟨1, 0, [(((-c₂)) / (c₁))]⟩,
       ⟨1, 0, [(-(9 : K))]⟩,
       ⟨1, 0, [(-(18 : K))]⟩,
       ⟨1, 0, [(((-c₁)) / (c₂))]⟩,
       ⟨⟨1, 1, [(3 : K)]⟩, ⟨1, 1, [(-(3 : K) * c₁)]⟩, ⟨1, 1, [((((36 : K) * (v₁ : K) * c₁ + (36 : K) * c₁)) / (c₂))]⟩, ⟨1, 1, [(((-(36 : K) * (v₁ : K) * c₁ * c₁ - (36 : K) * c₁ * c₁)) / (c₂))]⟩⟩,
       ⟨⟨1, 0, [(((-(1 : K))) / ((9 : K)))]⟩, ⟨1, -2, [(((c₂ * c₂)) / ((27 : K) * c₁))]⟩, ⟨1, 2, [((((3 : K) * c₁ * c₁)) / (c₂ * c₂ * c₂))]⟩, ⟨1, 0, [(((-c₁)) / (c₂))]⟩⟩,
       ⟨⟨1, 0, [(((-(1 : K))) / ((18 : K)))]⟩, ⟨1, 0, [((c₁) / ((17 : K)))]⟩, ⟨1, 1, [(((-(2 : K) * c₁)) / (c₂ * c₂))]⟩, ⟨1, 1, [((((36 : K) * c₁ * c₁)) / ((17 : K) * c₂ * c₂))]⟩⟩⟩ := by
  dsimp (config := { zeta := true, beta := true, iota := true, proj := true }) only [B1StepStgCond]
  try generalize h__d1 : ((v₁ : K) + (1 : K)) = d__1 at *
  try generalize h__d2 : ((v₁ : K) - ((2 : K) * (v₃ : K)) + (1 : K)) = d__2 at *
  refine ⟨⟨by omega, by omega, by omega, by omega, by omega, by omega,
      by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
      by omega, by omega, by omega, by omega⟩,
     ⟨by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-4 : K) ≠ 0)) hc1) hv_nz1) (hc2))⟩, by b1_jp,
      (by b1_om), by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (2 : K) ≠ 0)) hc1) hc1) (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2))⟩, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-8 : K) ≠ 0)) hv_nz1) hc1) hc1) hc1) (mul_ne_zero ((by norm_num : (17 : K) ≠ 0)) hc2))⟩, by b1_jp,
      (by b1_om), by b1_jp⟩,
     ⟨⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (24 : K) ≠ 0)) hv_nz1) hc1) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (17 : K) ≠ 0)) hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (24 : K) ≠ 0)) hv_nz1) hc1) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (17 : K) ≠ 0)) hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (24 : K) ≠ 0)) hv_nz1) hc1) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (17 : K) ≠ 0)) hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-2 : K) ≠ 0)) hv_nz1) hc1) hc1) (mul_ne_zero ((by norm_num : (3 : K) ≠ 0)) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-2 : K) ≠ 0)) hv_nz1) hc1) hc1) (mul_ne_zero ((by norm_num : (3 : K) ≠ 0)) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      by b1_jp,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-36 : K) ≠ 0)) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (17 : K) ≠ 0)) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩⟩,
     ⟨by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev⟩,
     ⟨by b1_jp, (by b1_om), by b1_jp, by b1_jp,
      by b1_jp, (by b1_om), by b1_jp,
      by b1_jp, by b1_jp, ⟨by b1_om, by b1_om, by b1_om, by b1_zto, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-2 : K) ≠ 0)) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (17 : K) ≠ 0)) hc2) hc2) hc2))⟩, by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-6 : K) ≠ 0)) hc1) hc1) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (17 : K) ≠ 0)) hc2) hc2) hc2) hc2) hc2) hc2))⟩, by b1_jp,
      (by b1_om), by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-24 : K) ≠ 0)) hv_nz1) hc1) hc1) hc1) hc1) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (17 : K) ≠ 0)) hc2) hc2) hc2) hc2) hc2) hc2) hc2))⟩, by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp⟩,
     ⟨⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (216 : K) ≠ 0)) hv_nz1) hc1) hc1) hc1) hc1) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (17 : K) ≠ 0)) hc2) hc2) hc2) hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (216 : K) ≠ 0)) hv_nz1) hc1) hc1) hc1) hc1) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (17 : K) ≠ 0)) hc2) hc2) hc2) hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (216 : K) ≠ 0)) hv_nz1) hc1) hc1) hc1) hc1) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (17 : K) ≠ 0)) hc2) hc2) hc2) hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero ((by norm_num : (-1 : K) ≠ 0)) ((by norm_num : (9 : K) ≠ 0))), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero ((by norm_num : (-1 : K) ≠ 0)) ((by norm_num : (18 : K) ≠ 0))), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero ((by norm_num : (-1 : K) ≠ 0)) hc2) (hc1)), by b1_om, by b1_om, by b1_eq⟩,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp⟩⟩

set_option linter.unusedVariables false in
set_option maxHeartbeats 1200000 in
private theorem c2b_gt3_R3_cond {K : Type u} [Field K] [CharZero K]
    (v₁ v₂ v₃ : ℤ) {c₁ c₂ : K}
    (hc1 : c₁ ≠ 0) (hc2 : c₂ ≠ 0)
    (hv1 : 0 ≤ v₁)
    (hv2 : v₂ = v₁)
    (hlo : 3 * v₁ + 3 < v₃)
    (hv_nz1 : ((v₁ : K) + (1 : K)) ≠ 0)
    (hv_nz2 : ((v₁ : K) - ((2 : K) * (v₃ : K)) + (1 : K)) ≠ 0) :
    B1StepStgCond ⟨.XE (.TL), .XR, .XE (.TL), .XL, .XL, .XE (.TR), .XL, .XL, .XL, .XE (.TE 0), .XR, .XL, .XR, .XL, .XE (.TE 0), .XL⟩ (v₁) (v₁) (v₃) c₁ c₂
      ⟨(-v₁ - 1), (v₁ - v₂), (-v₂), (2 * v₁ - 2 * v₂)⟩ ⟨(-v₁ - v₂ + v₃ - 2), (-v₁ + v₃ - 1), (-v₂), 0⟩ ⟨(-2 * v₁ + v₃ - 2), (-v₁ + v₃ - 1), (-v₁ + v₃), v₃⟩
      ⟨⟨1, 1, [(3 : K)]⟩, ⟨1, 1, [(-(3 : K) * c₁)]⟩, ⟨1, 1, [((((36 : K) * (v₁ : K) * c₁ + (36 : K) * c₁)) / (c₂))]⟩, ⟨1, 1, [(((-(36 : K) * (v₁ : K) * c₁ * c₁ - (36 : K) * c₁ * c₁)) / (c₂))]⟩⟩
      ⟨⟨1, 2, [(-(3 : K))]⟩, ⟨1, 2, [((3 : K) * c₁)]⟩, ⟨1, 1, [((((12 : K) * (v₁ : K) * c₁ + (12 : K) * c₁)) / (c₂))]⟩, ⟨1, 1, [(((-(12 : K) * (v₁ : K) * c₁ * c₁ - (12 : K) * c₁ * c₁)) / (c₂))]⟩⟩
      ⟨⟨1, 1, [(((-(3 : K))) / ((2 : K) * c₁ * ((v₁ : K) + (1 : K))))]⟩, ⟨1, 1, [(((3 : K)) / ((2 : K) * ((v₁ : K) + (1 : K))))]⟩, ⟨1, 0, [(((-(3 : K))) / ((4 : K) * c₁ * c₂ * ((v₁ : K) + (1 : K))))]⟩, ⟨1, 0, [(((3 : K)) / ((4 : K) * c₂ * ((v₁ : K) + (1 : K))))]⟩⟩
      ⟨(-v₁ - 2 * v₂ + 2 * v₃ - 3), (-2 * v₂ + 2 * v₃ - 2), (-v₁ - 2 * v₂ + 2 * v₃ - 2), (-2 * v₂ + 2 * v₃ - 2)⟩ ⟨(-v₁ + v₂ - v₃), (v₂ - v₃ + 1), (-v₁ - v₂ + v₃ - 1), (-v₂ + v₃ - 1)⟩ ⟨(-v₃), (-v₁ + 2 * v₂ - v₃ + 1), (v₁ - v₂ + 1), (v₂ + 1)⟩
      ⟨⟨1, 2, [(((-(108 : K) * (v₁ : K) * c₁ * c₁ - (108 : K) * c₁ * c₁)) / (c₂))]⟩,
       ⟨1, 3, [((((36 : K) * (v₁ : K) * c₁ * c₁ + (36 : K) * c₁ * c₁)) / (c₂))]⟩,
       ⟨1, 1, [(((-(9 : K))) / ((8 : K) * c₁ * c₂ * ((v₁ : K) + (1 : K)) * ((v₁ : K) + (1 : K))))]⟩,
       ⟨1, 3, [(-(9 : K))]⟩,
       ⟨1, 2, [(((-(54 : K))) / (c₂))]⟩,
       ⟨1, 2, [((((27 : K) * c₁)) / (c₂ * c₂))]⟩,
       ⟨1, 1, [((((27 : K) * c₁)) / (c₂ * c₂))]⟩,
       ⟨1, 1, [(((-(9 : K) * c₁ * c₁)) / (c₂ * c₂))]⟩,
       ⟨1, 5, [(((-(486 : K) * c₁)) / (c₂))]⟩,
       ⟨1, 3, [(((-(486 : K) * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂))]⟩,
       ⟨1, 4, [(((-(81 : K) * c₁ * c₁ * c₁)) / (c₂ * c₂))]⟩,
       ⟨1, 5, [((((162 : K) * c₁ * c₁)) / (c₂))]⟩,
       ⟨1, 4, [(((-(162 : K) * c₁ * c₁)) / (c₂))]⟩,
       ⟨1, 6, [((((4374 : K) * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂))]⟩,
       ⟨1, 3, [((9 : K) * c₁)]⟩,
       ⟨1, 2, [((((54 : K) * c₁)) / (c₂))]⟩,
       ⟨1, -2, [(((c₂ * c₂)) / ((27 : K) * c₁))]⟩,
       ⟨1, 0, [(((-c₁)) / ((3 : K)))]⟩,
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
       ⟨1, 2, [(((-(54 : K) * c₁)) / (c₂))]⟩,
       ⟨1, 2, [(-(54 : K))]⟩,
       ⟨1, 4, [((((2916 : K) * c₁)) / (c₂))]⟩,
       ⟨1, 2, [((((27 : K) * c₁ * c₁)) / (c₂ * c₂))]⟩,
       ⟨1, 0, [(1 : K)]⟩,
       ⟨1, 1, [(((-(9 : K) * c₁ * c₁)) / (c₂ * c₂))]⟩,
       ⟨1, 2, [(((-(243 : K) * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂))]⟩,
       ⟨1, 1, [((((18 : K) * c₁ * c₁)) / (c₂ * c₂))]⟩,
       ⟨1, 3, [((((486 : K) * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 5, [(((-(13122 : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 5, [((((26244 : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 5, [((((26244 : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 3, [(((-(1458 : K) * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂))]⟩,
       ⟨1, 3, [(((-(1458 : K) * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂))]⟩,
       ⟨1, 0, [(2 : K)]⟩,
       ⟨1, 0, [(2 : K)]⟩,
       ⟨1, -2, [(((-c₂ * c₂)) / ((9 : K) * c₁ * c₁))]⟩,
       ⟨1, 0, [(((1 : K)) / ((2 : K)))]⟩,
       ⟨1, 0, [(((1 : K)) / ((2 : K)))]⟩,
       ⟨1, 2, [(((-(9 : K) * c₁ * c₁)) / (c₂ * c₂))]⟩,
       ⟨⟨1, 3, [(((-(9 : K))) / ((2 : K)))]⟩, ⟨1, 3, [((((9 : K) * c₁)) / ((2 : K)))]⟩, ⟨1, 2, [(((-(27 : K))) / (c₂))]⟩, ⟨1, 2, [((((27 : K) * c₁)) / (c₂))]⟩⟩,
       ⟨⟨1, 0, [(2 : K)]⟩, ⟨1, 0, [(((-(2 : K) * c₁)) / ((3 : K)))]⟩, ⟨1, 2, [((((27 : K) * c₁)) / (c₂ * c₂))]⟩, ⟨1, 2, [(((-(9 : K) * c₁ * c₁)) / (c₂ * c₂))]⟩⟩,
       ⟨⟨1, 0, [(2 : K)]⟩, ⟨1, 0, [(((-(2 : K) * c₁)) / ((3 : K)))]⟩, ⟨1, -1, [(((-(3 : K))) / (c₁))]⟩, ⟨1, -1, [(1 : K)]⟩⟩⟩ := by
  dsimp (config := { zeta := true, beta := true, iota := true, proj := true }) only [B1StepStgCond]
  try generalize h__d1 : ((v₁ : K) + (1 : K)) = d__1 at *
  try generalize h__d2 : ((v₁ : K) - ((2 : K) * (v₃ : K)) + (1 : K)) = d__2 at *
  refine ⟨⟨by omega, by omega, by omega, by omega, by omega, by omega,
      by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
      by omega, by omega, by omega, by omega⟩,
     ⟨by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero ((by norm_num : (-54 : K) ≠ 0)) (hc2))⟩, by b1_jp,
      (by b1_om), by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero ((by norm_num : (27 : K) ≠ 0)) hc1) (mul_ne_zero (hc2) hc2))⟩, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-162 : K) ≠ 0)) hc1) hc1) (hc2))⟩, by b1_jp,
      (by b1_om), by b1_jp⟩,
     ⟨⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (4374 : K) ≠ 0)) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (4374 : K) ≠ 0)) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (4374 : K) ≠ 0)) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero ((by norm_num : (-486 : K) ≠ 0)) hc1) (hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero ((by norm_num : (-486 : K) ≠ 0)) hc1) (hc2)), by b1_om, by b1_om, by b1_eq⟩,
      by b1_jp,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-9 : K) ≠ 0)) hc1) hc1) (mul_ne_zero (hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩⟩,
     ⟨by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev⟩,
     ⟨by b1_jp, (by b1_om), by b1_jp, by b1_jp,
      by b1_jp, (by b1_om), by b1_jp,
      by b1_jp, by b1_jp, ⟨by b1_om, by b1_om, by b1_om, by b1_zto, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (18 : K) ≠ 0)) hc1) hc1) (mul_ne_zero (hc2) hc2))⟩, by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_zto, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-1458 : K) ≠ 0)) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2))⟩, by b1_jp,
      (by b1_om), by b1_jp⟩,
     ⟨⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (13122 : K) ≠ 0)) hc1) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (13122 : K) ≠ 0)) hc1) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (13122 : K) ≠ 0)) hc1) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (by norm_num : (2 : K) ≠ 0), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (by norm_num : (2 : K) ≠ 0), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-1 : K) ≠ 0)) hc2) hc2) (mul_ne_zero (mul_ne_zero ((by norm_num : (9 : K) ≠ 0)) hc1) hc1)), by b1_om, by b1_om, by b1_eq⟩,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp⟩⟩

set_option maxHeartbeats 1600000 in
theorem classB1_c2b_gt3_norm {K : Type u} [Field K] [CharZero K]
    {F₀ F₁ F₂ F₃ : RatFunc K} {v₁ v₂ v₃ : ℤ} {c₁ c₂ : K}
    (hc1 : c₁ ≠ 0) (hc2 : c₂ ≠ 0)
    (hF₀ : HasOrdVal F₀ 0 1) (hF₁ : HasOrdVal F₁ v₁ c₁)
    (hF₂ : HasOrdVal F₂ v₂ c₂) (hF₃ : HasOrdVal F₃ v₃ 1)
    (hv1 : 0 ≤ v₁) (hv2 : v₂ = v₁) (hlo : 3 * v₁ + 3 < v₃) :
    B1NormGoal F₀ F₁ F₂ F₃ := by
  rw [hv2] at hF₂
  have hv_nz1 : ((v₁ : K) + (1 : K)) ≠ 0 := by
    have heq : ((v₁ : K) + (1 : K)) = (((v₁ + (1 : ℤ)) : ℤ) : K) := by push_cast; all_goals ring
    rw [heq]; exact Int.cast_ne_zero.mpr (by omega)
  have hv_nz2 : ((v₁ : K) - ((2 : K) * (v₃ : K)) + (1 : K)) ≠ 0 := by
    have heq : ((v₁ : K) - ((2 : K) * (v₃ : K)) + (1 : K)) = (((v₁ - ((2 : ℤ) * v₃) + (1 : ℤ)) : ℤ) : K) := by push_cast; all_goals ring
    rw [heq]; exact Int.cast_ne_zero.mpr (by omega)
  have hcM0 := c2b_gt3_M0_cond v₁ v₂ v₃ hc1 hc2 hv1 hv2 hlo hv_nz1 hv_nz2
  have hM0 := mkB1CurveBlockD_xtK hF₀ hF₁ hF₂ hF₃ 4 (by b1_om) (-v₁) (-v₁ - 1) 1 (by b1_om) 0 1
    (C_k := (((1 : K)) / (c₂))) (A_k := (1 : K)) (div_ne_zero ((by norm_num : (1 : K) ≠ 0)) (hc2)) (by norm_num : (1 : K) ≠ 0) (.XE (.TE 0)) (.XL) hcM0.1 hcM0.2.1
    0 0 _ _ (by b1_om) (by b1_om) hcM0.2.2.1 hcM0.2.2.2
  have hcM1 := c2b_gt3_M1_cond v₁ v₂ v₃ hc1 hc2 hv1 hv2 hlo hv_nz1 hv_nz2
  have hM1 := mkB1CurveBlockD_xtK hF₀ hF₁ hF₂ hF₃ 4 (by b1_om) (-v₁) (-v₁ - 1) 1 (by b1_om) 0 1
    (C_k := (((2 : K)) / (c₂))) (A_k := (1 : K)) (div_ne_zero ((by norm_num : (2 : K) ≠ 0)) (hc2)) (by norm_num : (1 : K) ≠ 0) (.XE (.TE 0)) (.XL) hcM1.1 hcM1.2.1
    0 0 _ _ (by b1_om) (by b1_om) hcM1.2.2.1 hcM1.2.2.2
  have hcM2 := c2b_gt3_M2_cond v₁ v₂ v₃ hc1 hc2 hv1 hv2 hlo hv_nz1 hv_nz2
  have hM2 := mkB1CurveBlockD_xtK hF₀ hF₁ hF₂ hF₃ 4 (by b1_om) (-v₁) (-v₁ - 1) 1 (by b1_om) 0 1
    (C_k := (((1 : K)) / (c₂))) (A_k := (2 : K)) (div_ne_zero ((by norm_num : (1 : K) ≠ 0)) (hc2)) (by norm_num : (2 : K) ≠ 0) (.XE (.TE 0)) (.XL) hcM2.1 hcM2.2.1
    0 0 _ _ (by b1_om) (by b1_om) hcM2.2.2.1 hcM2.2.2.2
  have hcM3 := c2b_gt3_M3_cond v₁ v₂ v₃ hc1 hc2 hv1 hv2 hlo hv_nz1 hv_nz2
  have hM3 := mkB1CurveBlockD_xtK hF₀ hF₁ hF₂ hF₃ 4 (by b1_om) (-v₁) (-v₁ - 1) 1 (by b1_om) 0 1
    (C_k := (((3 : K)) / (c₂))) (A_k := (1 : K)) (div_ne_zero ((by norm_num : (3 : K) ≠ 0)) (hc2)) (by norm_num : (1 : K) ≠ 0) (.XE (.TE 0)) (.XL) hcM3.1 hcM3.2.1
    0 0 _ _ (by b1_om) (by b1_om) hcM3.2.2.1 hcM3.2.2.2
  have hcM4 := c2b_gt3_M4_cond v₁ v₂ v₃ hc1 hc2 hv1 hv2 hlo hv_nz1 hv_nz2
  have hM4 := mkB1CurveBlockD_xtK hF₀ hF₁ hF₂ hF₃ 4 (by b1_om) (-v₁) (-v₁ - 1) 1 (by b1_om) 0 1
    (C_k := (((1 : K)) / (c₂))) (A_k := (3 : K)) (div_ne_zero ((by norm_num : (1 : K) ≠ 0)) (hc2)) (by norm_num : (3 : K) ≠ 0) (.XE (.TE 0)) (.XL) hcM4.1 hcM4.2.1
    0 0 _ _ (by b1_om) (by b1_om) hcM4.2.2.1 hcM4.2.2.2
  have hcM5 := c2b_gt3_M5_cond v₁ v₂ v₃ hc1 hc2 hv1 hv2 hlo hv_nz1 hv_nz2
  have hM5 := mkB1CurveBlockD_xtK hF₀ hF₁ hF₂ hF₃ 4 (by b1_om) 1 0 1 (by b1_om) 0 1
    (C_k := (((2 : K)) / (c₂))) (A_k := (3 : K)) (div_ne_zero ((by norm_num : (2 : K) ≠ 0)) (hc2)) (by norm_num : (3 : K) ≠ 0) (.XL) (.XL) hcM5.1 hcM5.2.1
    (v₁ + 1) (v₁ + 1) _ _ (by b1_om) (by b1_om) hcM5.2.2.1 hcM5.2.2.2
  have hL0 := b1_step_ord_xt_staged hF₀ hF₁ hF₂ hF₃ hM0.2.2 hM1.2.2 hM2.2.2 _ _ _ _ _ (c2b_gt3_L0_cond v₁ v₂ v₃ hc1 hc2 hv1 hv2 hlo hv_nz1 hv_nz2)
  have hL1 := b1_step_ord_xt_staged hF₀ hF₁ hF₂ hF₃ hL0.2.1 hM3.2.2 hM4.2.2 _ _ _ _ _ (c2b_gt3_L1_cond v₁ v₂ v₃ hc1 hc2 hv1 hv2 hlo hv_nz1 hv_nz2)
  have hL2 := b1_step_ord_xt_staged hF₀ hF₁ hF₂ hF₃ hL0.2.2.1 hL1.2.2.1 hM5.2.2 _ _ _ _ _ (c2b_gt3_L2_cond v₁ v₂ v₃ hc1 hc2 hv1 hv2 hlo hv_nz1 hv_nz2)
  have hL3 := b1_step_ord_xt_staged hF₀ hF₁ hF₂ hF₃ hL0.2.2.2 hL1.2.2.2 hL2.2.2.2 _ _ _ _ _ (c2b_gt3_L3_cond v₁ v₂ v₃ hc1 hc2 hv1 hv2 hlo hv_nz1 hv_nz2)
  have hR0 := b1_step_ord_xt_staged hF₀ hF₁ hF₂ hF₃ hM2.2.2 hM4.2.2 hM5.2.2 _ _ _ _ _ (c2b_gt3_R0_cond v₁ v₂ v₃ hc1 hc2 hv1 hv2 hlo hv_nz1 hv_nz2)
  have hR1 := b1_step_ord_xt_staged hF₀ hF₁ hF₂ hF₃ hM1.2.2 hM3.2.2 hR0.2.2.2 _ _ _ _ _ (c2b_gt3_R1_cond v₁ v₂ v₃ hc1 hc2 hv1 hv2 hlo hv_nz1 hv_nz2)
  have hR2 := b1_step_ord_xt_staged hF₀ hF₁ hF₂ hF₃ hM0.2.2 hR1.2.2.1 hR0.2.2.1 _ _ _ _ _ (c2b_gt3_R2_cond v₁ v₂ v₃ hc1 hc2 hv1 hv2 hlo hv_nz1 hv_nz2)
  have hR3 := b1_step_ord_xt_staged hF₀ hF₁ hF₂ hF₃ hR2.2.1 hR1.2.1 hR0.2.1 _ _ _ _ _ (c2b_gt3_R3_cond v₁ v₂ v₃ hc1 hc2 hv1 hv2 hlo hv_nz1 hv_nz2)
  refine finish_xt_chamber ⟨hM0.1, hM0.2.1⟩ ⟨hM1.1, hM1.2.1⟩ ⟨hM2.1, hM2.2.1⟩
    ⟨hM3.1, hM3.2.1⟩ ⟨hM4.1, hM4.2.1⟩ ⟨hM5.1, hM5.2.1⟩
    hL0.1 hL1.1 hL2.1 hL3.1 hR0.1 hR1.1 hR2.1 hR3.1 2 0 1 ?_
  simp only [leftPath, rightPath, step₁₂₃, step₁₂₄, step₁₃₄, step₂₃₄, onTriple, readTriple,
    Function.update_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Fin.isValue, Fin.reduceEq, ↓reduceIte]
  exact pgl2_of_ord_neK hL3.2.1 hR3.2.2.2 0 1 (by dsimp; omega)

end IntegrableSystems.Simplex.ThreeFold.ClassB1PlaneA4
