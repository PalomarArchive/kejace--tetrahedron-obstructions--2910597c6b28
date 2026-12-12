module

public import IntegrableSystems.Simplex.ThreeFold.ClassB1Staged

@[expose] public section

namespace IntegrableSystems.Simplex.ThreeFold.ClassB1PlaneB2c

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
private theorem c3a_eq32_M0_cond {K : Type u} [Field K] [CharZero K]
    (v₁ v₂ v₃ : ℤ) {c₁ c₂ : K}
    (hc1 : c₁ ≠ 0) (hc2 : c₂ ≠ 0)
    (hv1 : v₁ ≤ -1)
    (hv3 : v₃ = 0)
    (hv_nz1 : ((v₁ : K) - (1 : K)) ≠ 0) :
    XTCondQ (.XR) 0 ((3 * v₁ - 1) * 1 + (-v₁ + 1)) ⟨7, 0, [1]⟩ ⟨7, 0, [c₂ * ((((1 : K)) / (c₂)))]⟩ ∧
    XTCondQ (.XL) (match (.XR : XTMode) with | .XL => 0 | .XR => (3 * v₁ - 1) * 1 + (-v₁ + 1) | .XE _ => 0) ((0) * 1 + (-1))
      (xtAddJ (.XR) ⟨7, 0, [1]⟩ ⟨7, 0, [c₂ * ((((1 : K)) / (c₂)))]⟩) ⟨7, 1, [(1 : K)]⟩ ∧
    JPDivOK ⟨7, 0, [-((c₁) * ((((1 : K)) / (c₂))))]⟩ (xtAddJ (.XL) (xtAddJ (.XR) ⟨7, 0, [1]⟩ ⟨7, 0, [c₂ * ((((1 : K)) / (c₂)))]⟩) ⟨7, 1, [(1 : K)]⟩) ⟨7, 0, [(((-c₁)) / (c₂))]⟩ ∧
    JPDivOK (jpMul ⟨7, 1, [(1 : K)]⟩ ⟨7, 0, [(((-c₁)) / (c₂))]⟩) ⟨7, 0, [(((1 : K)) / (c₂))]⟩ ⟨6, 1, [(-c₁)]⟩ := by
  try generalize h__d1 : ((v₁ : K) - (1 : K)) = d__1 at *
  refine ⟨(by b1_om), (by b1_om),
    ⟨by b1_om, by b1_nz_goal (by norm_num : (1 : K) ≠ 0), by b1_om, by b1_om, by b1_eq⟩,
    ⟨by b1_om, by b1_nz_goal (div_ne_zero ((by norm_num : (1 : K) ≠ 0)) (hc2)), by b1_om, by b1_om, by b1_eq⟩⟩

set_option linter.unusedVariables false in
private theorem c3a_eq32_M1_cond {K : Type u} [Field K] [CharZero K]
    (v₁ v₂ v₃ : ℤ) {c₁ c₂ : K}
    (hc1 : c₁ ≠ 0) (hc2 : c₂ ≠ 0)
    (hv1 : v₁ ≤ -1)
    (hv3 : v₃ = 0)
    (hv_nz1 : ((v₁ : K) - (1 : K)) ≠ 0) :
    XTCondQ (.XR) 0 ((3 * v₁ - 1) * 1 + (-v₁ + 1)) ⟨7, 0, [1]⟩ ⟨7, 0, [c₂ * ((((2 : K)) / (c₂)))]⟩ ∧
    XTCondQ (.XL) (match (.XR : XTMode) with | .XL => 0 | .XR => (3 * v₁ - 1) * 1 + (-v₁ + 1) | .XE _ => 0) ((0) * 1 + (-1))
      (xtAddJ (.XR) ⟨7, 0, [1]⟩ ⟨7, 0, [c₂ * ((((2 : K)) / (c₂)))]⟩) ⟨7, 1, [(1 : K)]⟩ ∧
    JPDivOK ⟨7, 0, [-((c₁) * ((((2 : K)) / (c₂))))]⟩ (xtAddJ (.XL) (xtAddJ (.XR) ⟨7, 0, [1]⟩ ⟨7, 0, [c₂ * ((((2 : K)) / (c₂)))]⟩) ⟨7, 1, [(1 : K)]⟩) ⟨7, 0, [(((-c₁)) / (c₂))]⟩ ∧
    JPDivOK (jpMul ⟨7, 1, [(1 : K)]⟩ ⟨7, 0, [(((-c₁)) / (c₂))]⟩) ⟨7, 0, [(((2 : K)) / (c₂))]⟩ ⟨7, 1, [(((-c₁)) / ((2 : K)))]⟩ := by
  try generalize h__d1 : ((v₁ : K) - (1 : K)) = d__1 at *
  refine ⟨(by b1_om), (by b1_om),
    ⟨by b1_om, by b1_nz_goal (by norm_num : (2 : K) ≠ 0), by b1_om, by b1_om, by b1_eq⟩,
    ⟨by b1_om, by b1_nz_goal (div_ne_zero ((by norm_num : (2 : K) ≠ 0)) (hc2)), by b1_om, by b1_om, by b1_eq⟩⟩

set_option linter.unusedVariables false in
private theorem c3a_eq32_M2_cond {K : Type u} [Field K] [CharZero K]
    (v₁ v₂ v₃ : ℤ) {c₁ c₂ : K}
    (hc1 : c₁ ≠ 0) (hc2 : c₂ ≠ 0)
    (hv1 : v₁ ≤ -1)
    (hv3 : v₃ = 0)
    (hv_nz1 : ((v₁ : K) - (1 : K)) ≠ 0) :
    XTCondQ (.XR) 0 ((3 * v₁ - 1) * 1 + (-v₁ + 1)) ⟨7, 0, [1]⟩ ⟨7, 0, [c₂ * ((((1 : K)) / (c₂)))]⟩ ∧
    XTCondQ (.XL) (match (.XR : XTMode) with | .XL => 0 | .XR => (3 * v₁ - 1) * 1 + (-v₁ + 1) | .XE _ => 0) ((0) * 1 + (-1))
      (xtAddJ (.XR) ⟨7, 0, [1]⟩ ⟨7, 0, [c₂ * ((((1 : K)) / (c₂)))]⟩) ⟨7, 1, [(2 : K)]⟩ ∧
    JPDivOK ⟨7, 0, [-((c₁) * ((((1 : K)) / (c₂))))]⟩ (xtAddJ (.XL) (xtAddJ (.XR) ⟨7, 0, [1]⟩ ⟨7, 0, [c₂ * ((((1 : K)) / (c₂)))]⟩) ⟨7, 1, [(2 : K)]⟩) ⟨7, 0, [(((-c₁)) / (c₂))]⟩ ∧
    JPDivOK (jpMul ⟨7, 1, [(2 : K)]⟩ ⟨7, 0, [(((-c₁)) / (c₂))]⟩) ⟨7, 0, [(((1 : K)) / (c₂))]⟩ ⟨7, 1, [(-(2 : K) * c₁)]⟩ := by
  try generalize h__d1 : ((v₁ : K) - (1 : K)) = d__1 at *
  refine ⟨(by b1_om), (by b1_om),
    ⟨by b1_om, by b1_nz_goal (by norm_num : (1 : K) ≠ 0), by b1_om, by b1_om, by b1_eq⟩,
    ⟨by b1_om, by b1_nz_goal (div_ne_zero ((by norm_num : (1 : K) ≠ 0)) (hc2)), by b1_om, by b1_om, by b1_eq⟩⟩

set_option linter.unusedVariables false in
private theorem c3a_eq32_M3_cond {K : Type u} [Field K] [CharZero K]
    (v₁ v₂ v₃ : ℤ) {c₁ c₂ : K}
    (hc1 : c₁ ≠ 0) (hc2 : c₂ ≠ 0)
    (hv1 : v₁ ≤ -1)
    (hv3 : v₃ = 0)
    (hv_nz1 : ((v₁ : K) - (1 : K)) ≠ 0) :
    XTCondQ (.XR) 0 ((3 * v₁ - 1) * 1 + (-v₁ + 1)) ⟨7, 0, [1]⟩ ⟨7, 0, [c₂ * ((((3 : K)) / (c₂)))]⟩ ∧
    XTCondQ (.XL) (match (.XR : XTMode) with | .XL => 0 | .XR => (3 * v₁ - 1) * 1 + (-v₁ + 1) | .XE _ => 0) ((0) * 1 + (-1))
      (xtAddJ (.XR) ⟨7, 0, [1]⟩ ⟨7, 0, [c₂ * ((((3 : K)) / (c₂)))]⟩) ⟨7, 1, [(1 : K)]⟩ ∧
    JPDivOK ⟨7, 0, [-((c₁) * ((((3 : K)) / (c₂))))]⟩ (xtAddJ (.XL) (xtAddJ (.XR) ⟨7, 0, [1]⟩ ⟨7, 0, [c₂ * ((((3 : K)) / (c₂)))]⟩) ⟨7, 1, [(1 : K)]⟩) ⟨5, 0, [(((-c₁)) / (c₂))]⟩ ∧
    JPDivOK (jpMul ⟨7, 1, [(1 : K)]⟩ ⟨5, 0, [(((-c₁)) / (c₂))]⟩) ⟨7, 0, [(((3 : K)) / (c₂))]⟩ ⟨5, 1, [(((-c₁)) / ((3 : K)))]⟩ := by
  try generalize h__d1 : ((v₁ : K) - (1 : K)) = d__1 at *
  refine ⟨(by b1_om), (by b1_om),
    ⟨by b1_om, by b1_nz_goal (by norm_num : (3 : K) ≠ 0), by b1_om, by b1_om, by b1_eq⟩,
    ⟨by b1_om, by b1_nz_goal (div_ne_zero ((by norm_num : (3 : K) ≠ 0)) (hc2)), by b1_om, by b1_om, by b1_eq⟩⟩

set_option linter.unusedVariables false in
private theorem c3a_eq32_M4_cond {K : Type u} [Field K] [CharZero K]
    (v₁ v₂ v₃ : ℤ) {c₁ c₂ : K}
    (hc1 : c₁ ≠ 0) (hc2 : c₂ ≠ 0)
    (hv1 : v₁ ≤ -1)
    (hv3 : v₃ = 0)
    (hv_nz1 : ((v₁ : K) - (1 : K)) ≠ 0) :
    XTCondQ (.XR) 0 ((3 * v₁ - 1) * 1 + (-v₁ + 1)) ⟨7, 0, [1]⟩ ⟨7, 0, [c₂ * ((((1 : K)) / (c₂)))]⟩ ∧
    XTCondQ (.XL) (match (.XR : XTMode) with | .XL => 0 | .XR => (3 * v₁ - 1) * 1 + (-v₁ + 1) | .XE _ => 0) ((0) * 1 + (-1))
      (xtAddJ (.XR) ⟨7, 0, [1]⟩ ⟨7, 0, [c₂ * ((((1 : K)) / (c₂)))]⟩) ⟨7, 1, [(3 : K)]⟩ ∧
    JPDivOK ⟨7, 0, [-((c₁) * ((((1 : K)) / (c₂))))]⟩ (xtAddJ (.XL) (xtAddJ (.XR) ⟨7, 0, [1]⟩ ⟨7, 0, [c₂ * ((((1 : K)) / (c₂)))]⟩) ⟨7, 1, [(3 : K)]⟩) ⟨5, 0, [(((-c₁)) / (c₂))]⟩ ∧
    JPDivOK (jpMul ⟨7, 1, [(3 : K)]⟩ ⟨5, 0, [(((-c₁)) / (c₂))]⟩) ⟨7, 0, [(((1 : K)) / (c₂))]⟩ ⟨5, 1, [(-(3 : K) * c₁)]⟩ := by
  try generalize h__d1 : ((v₁ : K) - (1 : K)) = d__1 at *
  refine ⟨(by b1_om), (by b1_om),
    ⟨by b1_om, by b1_nz_goal (by norm_num : (1 : K) ≠ 0), by b1_om, by b1_om, by b1_eq⟩,
    ⟨by b1_om, by b1_nz_goal (div_ne_zero ((by norm_num : (1 : K) ≠ 0)) (hc2)), by b1_om, by b1_om, by b1_eq⟩⟩

set_option linter.unusedVariables false in
private theorem c3a_eq32_M5_cond {K : Type u} [Field K] [CharZero K]
    (v₁ v₂ v₃ : ℤ) {c₁ c₂ : K}
    (hc1 : c₁ ≠ 0) (hc2 : c₂ ≠ 0)
    (hv1 : v₁ ≤ -1)
    (hv3 : v₃ = 0)
    (hv_nz1 : ((v₁ : K) - (1 : K)) ≠ 0) :
    XTCondQ (.XR) 0 ((3 * v₁ - 1) * 1 + (-v₁ + 1)) ⟨7, 0, [1]⟩ ⟨7, 0, [c₂ * ((((2 : K)) / (c₂)))]⟩ ∧
    XTCondQ (.XL) (match (.XR : XTMode) with | .XL => 0 | .XR => (3 * v₁ - 1) * 1 + (-v₁ + 1) | .XE _ => 0) ((0) * 1 + (-1))
      (xtAddJ (.XR) ⟨7, 0, [1]⟩ ⟨7, 0, [c₂ * ((((2 : K)) / (c₂)))]⟩) ⟨7, 1, [(3 : K)]⟩ ∧
    JPDivOK ⟨7, 0, [-((c₁) * ((((2 : K)) / (c₂))))]⟩ (xtAddJ (.XL) (xtAddJ (.XR) ⟨7, 0, [1]⟩ ⟨7, 0, [c₂ * ((((2 : K)) / (c₂)))]⟩) ⟨7, 1, [(3 : K)]⟩) ⟨5, 0, [(((-c₁)) / (c₂))]⟩ ∧
    JPDivOK (jpMul ⟨7, 1, [(3 : K)]⟩ ⟨5, 0, [(((-c₁)) / (c₂))]⟩) ⟨7, 0, [(((2 : K)) / (c₂))]⟩ ⟨5, 1, [(((-(3 : K) * c₁)) / ((2 : K)))]⟩ := by
  try generalize h__d1 : ((v₁ : K) - (1 : K)) = d__1 at *
  refine ⟨(by b1_om), (by b1_om),
    ⟨by b1_om, by b1_nz_goal (by norm_num : (2 : K) ≠ 0), by b1_om, by b1_om, by b1_eq⟩,
    ⟨by b1_om, by b1_nz_goal (div_ne_zero ((by norm_num : (2 : K) ≠ 0)) (hc2)), by b1_om, by b1_om, by b1_eq⟩⟩

set_option linter.unusedVariables false in
set_option maxHeartbeats 2400000 in
private theorem c3a_eq32_L0_cond {K : Type u} [Field K] [CharZero K]
    (v₁ v₂ v₃ : ℤ) {c₁ c₂ : K}
    (hc1 : c₁ ≠ 0) (hc2 : c₂ ≠ 0)
    (hv1 : v₁ ≤ -1)
    (hv3 : v₃ = 0)
    (hv_nz1 : ((v₁ : K) - (1 : K)) ≠ 0) :
    B1StepStgCond ⟨.XE (.TL), .XR, .XE (.TL), .XL, .XL, .XE (.TR), .XL, .XL, .XR, .XR, .XE (.TE 2), .XR, .XR, .XR, .XR, .XL⟩ (2 * v₁) (3 * v₁ - 1) (0) (c₁) c₂
      ⟨(-1), 0, (-v₁ + 1), (-v₁ + 1)⟩ ⟨(-1), 0, (-v₁ + 1), (-v₁ + 1)⟩ ⟨(-1), 0, (-v₁ + 1), (-v₁ + 1)⟩
      ⟨⟨7, 1, [(1 : K)]⟩, ⟨6, 1, [(-c₁)]⟩, ⟨7, 0, [(((1 : K)) / (c₂))]⟩, ⟨7, 0, [(((-c₁)) / (c₂))]⟩⟩
      ⟨⟨7, 1, [(1 : K)]⟩, ⟨7, 1, [(((-c₁)) / ((2 : K)))]⟩, ⟨7, 0, [(((2 : K)) / (c₂))]⟩, ⟨7, 0, [(((-c₁)) / (c₂))]⟩⟩
      ⟨⟨7, 1, [(2 : K)]⟩, ⟨7, 1, [(-(2 : K) * c₁)]⟩, ⟨7, 0, [(((1 : K)) / (c₂))]⟩, ⟨7, 0, [(((-c₁)) / (c₂))]⟩⟩
      ⟨(-v₁ - 2), 0, (-2 * v₁), (-v₁ + 1)⟩ ⟨v₁, (2 * v₁ + 1), (-2 * v₁ + 1), (-v₁ + 1)⟩ ⟨(-1), 0, (-v₁ + 1), (-v₁ + 1)⟩
      ⟨⟨7, 1, [(((-c₁)) / (c₂))]⟩,
       ⟨7, 1, [(((-c₁)) / (c₂))]⟩,
       ⟨7, 1, [(((-(2 : K) * c₁)) / (c₂))]⟩,
       ⟨5, 2, [(1 : K)]⟩,
       ⟨5, 1, [(((2 : K)) / (c₂)), (((-(4 : K) * c₁)) / (c₂))]⟩,
       ⟨7, 1, [(((-(2 : K) * c₁)) / (c₂ * c₂))]⟩,
       ⟨7, 0, [(((-c₁)) / (c₂ * c₂)), ((((2 : K) * c₁ * c₁)) / (c₂ * c₂))]⟩,
       ⟨7, 0, [(((c₁ * c₁)) / (c₂ * c₂))]⟩,
       ⟨7, 3, [(((-(2 : K) * c₁)) / (c₂))]⟩,
       ⟨5, 1, [(((-(2 : K) * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂))]⟩,
       ⟨5, 2, [(((-c₁ * c₁ * c₁)) / (c₂ * c₂))]⟩,
       ⟨7, 3, [((((2 : K) * c₁ * c₁)) / (c₂))]⟩,
       ⟨7, 2, [(((-c₁ * c₁)) / (c₂)), (((-(2 : K) * c₁ * c₁ * c₁)) / (c₂))]⟩,
       ⟨7, 3, [(((-(2 : K) * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂))]⟩,
       ⟨5, 2, [(-c₁)]⟩,
       ⟨5, 1, [(((-(2 : K) * c₁)) / (c₂))]⟩,
       ⟨7, -1, [(((-c₂ * c₂)) / ((2 : K) * c₁)), (-c₂ * c₂)]⟩,
       ⟨7, 0, [(-c₁)]⟩,
       ⟨5, 0, [(1 : K), (-(2 : K) * c₁)]⟩,
       ⟨7, 0, [(1 : K), ((2 : K) * c₁)]⟩,
       ⟨7, 0, [(1 : K), (-(2 : K) * c₁)]⟩,
       ⟨5, 0, [c₁, (-(4 : K) * (v₁ : K) * c₁ * c₁), ((8 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ - (4 : K) * (v₁ : K) * c₁ * c₁ * c₁), (((-(32 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ + (48 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ - (16 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁)) / ((3 : K))), ((((32 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (96 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (88 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (24 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / ((3 : K)))]⟩,
       ⟨5, 0, [c₂, (-(6 : K) * (v₁ : K) * c₁ * c₂ + (2 : K) * c₁ * c₂), ((18 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₂ - (18 : K) * (v₁ : K) * c₁ * c₁ * c₂ + (4 : K) * c₁ * c₁ * c₂), (-(36 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₂ + (72 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₂ - (44 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₂ + (8 : K) * c₁ * c₁ * c₁ * c₂), ((54 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₂ - (180 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₂ + (210 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₂ - (100 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₂ + (16 : K) * c₁ * c₁ * c₁ * c₁ * c₂)]⟩,
       ⟨1, 0, [(1 : K)]⟩,
       ⟨7, 0, [c₁, ((4 : K) * (v₁ : K) * c₁ * c₁), ((8 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ - (4 : K) * (v₁ : K) * c₁ * c₁ * c₁), ((((32 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ - (48 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ + (16 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁)) / ((3 : K))), ((((32 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (96 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (88 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (24 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / ((3 : K))), ((((128 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (640 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (1120 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (800 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (192 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / ((15 : K))), ((((256 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (1920 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (5440 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (7200 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (4384 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (960 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / ((45 : K)))]⟩,
       ⟨7, 0, [c₂, ((6 : K) * (v₁ : K) * c₁ * c₂ - (2 : K) * c₁ * c₂), ((18 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₂ - (18 : K) * (v₁ : K) * c₁ * c₁ * c₂ + (4 : K) * c₁ * c₁ * c₂), ((36 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₂ - (72 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₂ + (44 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₂ - (8 : K) * c₁ * c₁ * c₁ * c₂), ((54 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₂ - (180 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₂ + (210 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₂ - (100 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₂ + (16 : K) * c₁ * c₁ * c₁ * c₁ * c₂), ((((324 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ - (1620 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ + (3060 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ - (2700 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ + (1096 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ - (160 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₂)) / ((5 : K))), ((((324 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ - (2268 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ + (6300 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ - (8820 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ + (6496 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ - (2352 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ + (320 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₂)) / ((5 : K)))]⟩,
       ⟨5, 0, [(1 : K)]⟩,
       ⟨7, 0, [c₁, (-(4 : K) * (v₁ : K) * c₁ * c₁), ((8 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ - (4 : K) * (v₁ : K) * c₁ * c₁ * c₁), (((-(32 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ + (48 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ - (16 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁)) / ((3 : K))), ((((32 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (96 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (88 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (24 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / ((3 : K))), (((-(128 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (640 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (1120 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (800 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (192 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / ((15 : K))), ((((256 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (1920 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (5440 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (7200 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (4384 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (960 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / ((45 : K)))]⟩,
       ⟨7, 0, [c₂, (-(6 : K) * (v₁ : K) * c₁ * c₂ + (2 : K) * c₁ * c₂), ((18 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₂ - (18 : K) * (v₁ : K) * c₁ * c₁ * c₂ + (4 : K) * c₁ * c₁ * c₂), (-(36 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₂ + (72 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₂ - (44 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₂ + (8 : K) * c₁ * c₁ * c₁ * c₂), ((54 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₂ - (180 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₂ + (210 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₂ - (100 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₂ + (16 : K) * c₁ * c₁ * c₁ * c₁ * c₂), (((-(324 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ + (1620 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ - (3060 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ + (2700 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ - (1096 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ + (160 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₂)) / ((5 : K))), ((((324 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ - (2268 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ + (6300 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ - (8820 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ + (6496 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ - (2352 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ + (320 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₂)) / ((5 : K)))]⟩,
       ⟨1, 0, [(1 : K)]⟩,
       ⟨5, 1, [((((2 : K) * c₁)) / (c₂)), (((-(8 : K) * (v₁ : K) * c₁ * c₁ - (4 : K) * c₁ * c₁)) / (c₂)), ((((16 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ + (8 : K) * (v₁ : K) * c₁ * c₁ * c₁)) / (c₂)), (((-(64 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ + (16 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁)) / ((3 : K) * c₂)), ((((64 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (64 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (16 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (16 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / ((3 : K) * c₂))]⟩,
       ⟨5, 1, [(2 : K), (-(12 : K) * (v₁ : K) * c₁), ((36 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ - (12 : K) * (v₁ : K) * c₁ * c₁), (-(72 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ + (72 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ - (16 : K) * (v₁ : K) * c₁ * c₁ * c₁), ((108 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ - (216 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ + (132 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ - (24 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁)]⟩,
       ⟨5, 2, [((((4 : K) * c₁)) / (c₂)), (((-(24 : K) * (v₁ : K) * c₁ * c₁)) / (c₂)), ((((72 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ - (24 : K) * (v₁ : K) * c₁ * c₁ * c₁)) / (c₂)), (((-(144 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ + (144 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ - (32 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁)) / (c₂)), ((((216 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (432 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (264 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (48 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / (c₂))]⟩,
       ⟨7, 1, [(((-(2 : K) * c₁ * c₁)) / (c₂ * c₂)), (((-(8 : K) * (v₁ : K) * c₁ * c₁ * c₁)) / (c₂ * c₂)), (((-(16 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ + (8 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂)), (((-(64 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (96 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (32 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / ((3 : K) * c₂ * c₂)), (((-(64 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (192 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (176 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (48 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / ((3 : K) * c₂ * c₂)), (((-(256 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (1280 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (2240 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (1600 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (384 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / ((15 : K) * c₂ * c₂)), (((-(512 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (3840 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (10880 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (14400 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (8768 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (1920 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / ((45 : K) * c₂ * c₂))]⟩,
       ⟨7, 1, [(((-(2 : K) * c₁)) / (c₂)), (((-(12 : K) * (v₁ : K) * c₁ * c₁ + (4 : K) * c₁ * c₁)) / (c₂)), (((-(36 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ + (36 : K) * (v₁ : K) * c₁ * c₁ * c₁ - (8 : K) * c₁ * c₁ * c₁)) / (c₂)), (((-(72 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ + (144 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ - (88 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ + (16 : K) * c₁ * c₁ * c₁ * c₁)) / (c₂)), (((-(108 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (360 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (420 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (200 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (32 : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / (c₂)), (((-(648 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (3240 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (6120 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (5400 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (2192 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (320 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / ((5 : K) * c₂)), (((-(648 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (4536 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (12600 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (17640 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (12992 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (4704 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (640 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / ((5 : K) * c₂))]⟩,
       ⟨1, 0, [(((c₁ * c₁)) / (c₂ * c₂))]⟩,
       ⟨7, 0, [(((-c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂)), ((((6 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂)), (((-(18 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (6 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂)), ((((36 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (36 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (8 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂)), (((-(54 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (108 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (66 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (12 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂)), ((((324 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (1080 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (1260 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (600 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (96 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / ((5 : K) * c₂ * c₂ * c₂)), (((-(324 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (1620 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (3060 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (2700 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (1096 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (160 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / ((5 : K) * c₂ * c₂ * c₂))]⟩,
       ⟨7, 0, [(((-c₁ * c₁)) / (c₂ * c₂)), ((((4 : K) * (v₁ : K) * c₁ * c₁ * c₁ + (2 : K) * c₁ * c₁ * c₁)) / (c₂ * c₂)), (((-(8 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ - (4 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂)), ((((32 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (8 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / ((3 : K) * c₂ * c₂)), (((-(32 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (32 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (8 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (8 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / ((3 : K) * c₂ * c₂)), ((((128 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (320 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (160 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (80 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (48 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / ((15 : K) * c₂ * c₂)), (((-(256 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (1152 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (1600 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (480 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (416 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (192 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / ((45 : K) * c₂ * c₂))]⟩,
       ⟨5, 3, [((((8 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (8 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂ * c₂)), (((-(16 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (16 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂ * c₂)), (((-(80 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (112 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (32 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂ * c₂)), ((((160 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (224 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (64 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂ * c₂)), ((((1216 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (2688 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (1856 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (384 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / ((3 : K) * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨5, 1, [(((-(2 : K) * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂ * c₂)), ((((20 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (4 : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂ * c₂)), (((-(100 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (20 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂ * c₂)), ((((1000 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (40 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / ((3 : K) * c₂ * c₂ * c₂ * c₂)), (((-(2500 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (1000 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (100 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (40 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / ((3 : K) * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨5, 4, [(((-(16 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (16 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂ * c₂ * c₂)), ((((64 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (64 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂ * c₂ * c₂)), (((-(128 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (96 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (96 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (128 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂ * c₂ * c₂)), ((((512 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (1664 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (256 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (1664 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (768 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / ((3 : K) * c₂ * c₂ * c₂ * c₂ * c₂)), (((-(512 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (3840 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (1408 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (768 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (4224 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (1536 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / ((3 : K) * c₂ * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨5, 2, [((((4 : K) * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂ * c₂)), (((-(48 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂ * c₂)), ((((288 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (48 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂ * c₂)), (((-(1152 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (576 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (64 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂ * c₂)), ((((3456 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (3456 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (1056 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (96 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨3, 1, [(((-(2 : K) * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂)), ((((16 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ + (8 : K) * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂)), (((-(64 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (48 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (8 : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂))]⟩,
       ⟨3, 1, [(((-(2 : K) * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂)), ((((16 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ + (8 : K) * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂)), (((-(64 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (48 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (8 : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂))]⟩,
       ⟨5, 3, [(((-(8 : K) * (v₁ : K) * c₁ * c₁ * c₁ + (8 : K) * c₁ * c₁ * c₁)) / (c₂)), (((-(48 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ + (64 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ - (16 : K) * c₁ * c₁ * c₁ * c₁)) / (c₂)), (((-(144 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (272 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (160 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (32 : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / (c₂)), (((-(288 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (768 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (800 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (384 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (64 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / (c₂)), (((-(1296 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (4752 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (7696 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (6384 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (2528 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (384 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / ((3 : K) * c₂))]⟩,
       ⟨5, 1, [(2 : K), (-(4 : K) * (v₁ : K) * c₁ + (4 : K) * c₁), ((4 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ - (12 : K) * (v₁ : K) * c₁ * c₁ + (8 : K) * c₁ * c₁), (((-(8 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ + (48 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ - (88 : K) * (v₁ : K) * c₁ * c₁ * c₁ + (48 : K) * c₁ * c₁ * c₁)) / ((3 : K))), ((((4 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ - (40 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ + (140 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ - (200 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ + (96 : K) * c₁ * c₁ * c₁ * c₁)) / ((3 : K)))]⟩,
       ⟨3, 0, [(((-c₂)) / (c₁)), (-(2 : K) * (v₁ : K) * c₂ + (2 : K) * c₂), (-(2 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₂ + (2 : K) * (v₁ : K) * c₁ * c₂)]⟩,
       ⟨5, -3, [(((-c₂)) / ((8 : K) * ((v₁ : K) - (1 : K)) * c₁ * c₁ * c₁)), ((((3 : K) * (v₁ : K) * c₂ - c₂)) / ((4 : K) * ((v₁ : K) - (1 : K)) * c₁ * c₁)), (((-(9 : K) * (v₁ : K) * (v₁ : K) * c₂ + (4 : K) * (v₁ : K) * c₂)) / ((4 : K) * ((v₁ : K) - (1 : K)) * c₁)), ((((9 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ - (3 : K) * (v₁ : K) * (v₁ : K) * c₂)) / ((2 : K) * ((v₁ : K) - (1 : K)))), (((-(81 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₂ - (11 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₂ + (10 : K) * (v₁ : K) * c₁ * c₂)) / ((12 : K) * ((v₁ : K) - (1 : K))))]⟩,
       ⟨5, -1, [(((1 : K)) / ((2 : K))), ((v₁ : K) * c₁ - c₁), ((v₁ : K) * (v₁ : K) * c₁ * c₁ - (v₁ : K) * c₁ * c₁), ((((2 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ - (2 : K) * (v₁ : K) * c₁ * c₁ * c₁)) / ((3 : K))), ((((v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ + (2 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ - (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ - (2 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁)) / ((3 : K)))]⟩,
       ⟨3, 0, [(((-c₁)) / (c₂)), ((((2 : K) * (v₁ : K) * c₁ * c₁ - (2 : K) * c₁ * c₁)) / (c₂)), (((-(2 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ + (6 : K) * (v₁ : K) * c₁ * c₁ * c₁ - (4 : K) * c₁ * c₁ * c₁)) / (c₂))]⟩,
       ⟨⟨5, -1, [(((-c₂)) / ((8 : K) * ((v₁ : K) - (1 : K)) * c₁ * c₁ * c₁)), ((((3 : K) * (v₁ : K) * c₂ - c₂)) / ((4 : K) * ((v₁ : K) - (1 : K)) * c₁ * c₁)), (((-(9 : K) * (v₁ : K) * (v₁ : K) * c₂ + (4 : K) * (v₁ : K) * c₂)) / ((4 : K) * ((v₁ : K) - (1 : K)) * c₁)), ((((9 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ - (3 : K) * (v₁ : K) * (v₁ : K) * c₂)) / ((2 : K) * ((v₁ : K) - (1 : K)))), (((-(81 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₂ - (11 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₂ + (10 : K) * (v₁ : K) * c₁ * c₂)) / ((12 : K) * ((v₁ : K) - (1 : K))))]⟩, ⟨4, 1, [(((-c₁)) / ((2 : K))), (-(v₁ : K) * c₁ * c₁ + c₁ * c₁), (-(v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ + (v₁ : K) * c₁ * c₁ * c₁), (((-(2 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ + (2 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁)) / ((3 : K)))]⟩, ⟨3, -2, [(((-(1 : K))) / ((4 : K) * ((v₁ : K) - (1 : K)) * c₁ * c₁ * c₁)), ((((3 : K) * (v₁ : K))) / ((2 : K) * ((v₁ : K) - (1 : K)) * c₁ * c₁)), (((-(9 : K) * (v₁ : K) * (v₁ : K) - (2 : K) * (v₁ : K) + (2 : K))) / ((2 : K) * ((v₁ : K) - (1 : K)) * c₁))]⟩, ⟨5, 0, [(((-c₁)) / (c₂)), (((-(2 : K) * (v₁ : K) * c₁ * c₁ + (2 : K) * c₁ * c₁)) / (c₂)), (((-(2 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ + (2 : K) * (v₁ : K) * c₁ * c₁ * c₁)) / (c₂)), (((-(4 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ + (4 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁)) / ((3 : K) * c₂)), (((-(2 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (4 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (2 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (4 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / ((3 : K) * c₂))]⟩⟩,
       ⟨⟨3, 3, [(((-(8 : K) * (v₁ : K) * c₁ * c₁ * c₁ + (8 : K) * c₁ * c₁ * c₁)) / (c₂)), (((-(48 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ + (64 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ - (16 : K) * c₁ * c₁ * c₁ * c₁)) / (c₂)), (((-(144 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (272 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (160 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (32 : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / (c₂))]⟩, ⟨3, 2, [(-(4 : K) * (v₁ : K) * c₁ * c₁ * c₁ + (4 : K) * c₁ * c₁ * c₁), (-(16 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ + (8 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ + (8 : K) * c₁ * c₁ * c₁ * c₁), (-(32 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (24 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (8 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (16 : K) * c₁ * c₁ * c₁ * c₁ * c₁)]⟩, ⟨3, 1, [(((-(2 : K) * c₁)) / (c₂ * c₂))]⟩, ⟨3, 0, [(((-c₁)) / (c₂)), ((((2 : K) * (v₁ : K) * c₁ * c₁ - (2 : K) * c₁ * c₁)) / (c₂)), (((-(2 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ + (6 : K) * (v₁ : K) * c₁ * c₁ * c₁ - (4 : K) * c₁ * c₁ * c₁)) / (c₂))]⟩⟩,
       ⟨⟨3, 1, [(2 : K), (-(4 : K) * (v₁ : K) * c₁ + (4 : K) * c₁), ((4 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ - (12 : K) * (v₁ : K) * c₁ * c₁ + (8 : K) * c₁ * c₁)]⟩, ⟨2, 1, [(-(2 : K) * c₁), ((4 : K) * (v₁ : K) * c₁ * c₁ - (4 : K) * c₁ * c₁)]⟩, ⟨1, 0, [(((1 : K)) / (c₂))]⟩, ⟨3, 0, [(((-c₁)) / (c₂)), (((-(2 : K) * (v₁ : K) * c₁ * c₁ + (2 : K) * c₁ * c₁)) / (c₂)), (((-(2 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ + (2 : K) * (v₁ : K) * c₁ * c₁ * c₁)) / (c₂))]⟩⟩⟩ := by
  dsimp (config := { zeta := true, beta := true, iota := true, proj := true }) only [B1StepStgCond]
  try generalize h__d1 : ((v₁ : K) - (1 : K)) = d__1 at *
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
      ⟨by b1_om, by b1_om, by b1_om, by b1_zto, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (8 : K) ≠ 0)) hv_nz1) hc1) hc1) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2) hc2))⟩, by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp⟩,
     ⟨⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (2 : K) ≠ 0)) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (2 : K) ≠ 0)) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (2 : K) ≠ 0)) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-8 : K) ≠ 0)) hv_nz1) hc1) hc1) hc1) (hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (by norm_num : (2 : K) ≠ 0), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero ((by norm_num : (-1 : K) ≠ 0)) hc2) (hc1)), by b1_om, by b1_om, by b1_eq⟩,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp⟩⟩

set_option linter.unusedVariables false in
set_option maxHeartbeats 2400000 in
private theorem c3a_eq32_L1_cond {K : Type u} [Field K] [CharZero K]
    (v₁ v₂ v₃ : ℤ) {c₁ c₂ : K}
    (hc1 : c₁ ≠ 0) (hc2 : c₂ ≠ 0)
    (hv1 : v₁ ≤ -1)
    (hv3 : v₃ = 0)
    (hv_nz1 : ((v₁ : K) - (1 : K)) ≠ 0) :
    B1StepStgCond ⟨.XE (.TL), .XR, .XE (.TL), .XL, .XL, .XE (.TR), .XL, .XL, .XR, .XR, .XE (.TE 2), .XR, .XR, .XR, .XR, .XL⟩ (2 * v₁) (3 * v₁ - 1) (0) (c₁) c₂
      ⟨(-v₁ - 2), 0, (-2 * v₁), (-v₁ + 1)⟩ ⟨(-1), 0, (-v₁ + 1), (-v₁ + 1)⟩ ⟨(-1), 0, (-v₁ + 1), (-v₁ + 1)⟩
      ⟨⟨5, -1, [(((-c₂)) / ((8 : K) * ((v₁ : K) - (1 : K)) * c₁ * c₁ * c₁)), ((((3 : K) * (v₁ : K) * c₂ - c₂)) / ((4 : K) * ((v₁ : K) - (1 : K)) * c₁ * c₁)), (((-(9 : K) * (v₁ : K) * (v₁ : K) * c₂ + (4 : K) * (v₁ : K) * c₂)) / ((4 : K) * ((v₁ : K) - (1 : K)) * c₁)), ((((9 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₂ - (3 : K) * (v₁ : K) * (v₁ : K) * c₂)) / ((2 : K) * ((v₁ : K) - (1 : K)))), (((-(81 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₂ - (11 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₂ + (10 : K) * (v₁ : K) * c₁ * c₂)) / ((12 : K) * ((v₁ : K) - (1 : K))))]⟩, ⟨4, 1, [(((-c₁)) / ((2 : K))), (-(v₁ : K) * c₁ * c₁ + c₁ * c₁), (-(v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ + (v₁ : K) * c₁ * c₁ * c₁), (((-(2 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ + (2 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁)) / ((3 : K)))]⟩, ⟨3, -2, [(((-(1 : K))) / ((4 : K) * ((v₁ : K) - (1 : K)) * c₁ * c₁ * c₁)), ((((3 : K) * (v₁ : K))) / ((2 : K) * ((v₁ : K) - (1 : K)) * c₁ * c₁)), (((-(9 : K) * (v₁ : K) * (v₁ : K) - (2 : K) * (v₁ : K) + (2 : K))) / ((2 : K) * ((v₁ : K) - (1 : K)) * c₁))]⟩, ⟨5, 0, [(((-c₁)) / (c₂)), (((-(2 : K) * (v₁ : K) * c₁ * c₁ + (2 : K) * c₁ * c₁)) / (c₂)), (((-(2 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ + (2 : K) * (v₁ : K) * c₁ * c₁ * c₁)) / (c₂)), (((-(4 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ + (4 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁)) / ((3 : K) * c₂)), (((-(2 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (4 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (2 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (4 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / ((3 : K) * c₂))]⟩⟩
      ⟨⟨7, 1, [(1 : K)]⟩, ⟨5, 1, [(((-c₁)) / ((3 : K)))]⟩, ⟨7, 0, [(((3 : K)) / (c₂))]⟩, ⟨5, 0, [(((-c₁)) / (c₂))]⟩⟩
      ⟨⟨7, 1, [(3 : K)]⟩, ⟨5, 1, [(-(3 : K) * c₁)]⟩, ⟨7, 0, [(((1 : K)) / (c₂))]⟩, ⟨5, 0, [(((-c₁)) / (c₂))]⟩⟩
      ⟨(-v₁ - 2), 0, (-2 * v₁), (-v₁ + 1)⟩ ⟨(-1), (2 * v₁ + 1), (-3 * v₁), (-v₁ + 1)⟩ ⟨(-1), 0, (-v₁ + 1), (-v₁ + 1)⟩
      ⟨⟨5, -1, [(((1 : K)) / ((8 : K) * ((v₁ : K) - (1 : K)) * c₁ * c₁)), (((-(v₁ : K))) / ((2 : K) * ((v₁ : K) - (1 : K)) * c₁)), ((((4 : K) * (v₁ : K) * (v₁ : K) + (3 : K) * (v₁ : K) - (2 : K))) / ((4 : K) * ((v₁ : K) - (1 : K)))), (((-(4 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ - (9 : K) * (v₁ : K) * (v₁ : K) * c₁ + (4 : K) * (v₁ : K) * c₁)) / ((3 : K) * ((v₁ : K) - (1 : K)))), ((((8 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ + (36 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ + (5 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ - (8 : K) * (v₁ : K) * c₁ * c₁)) / ((6 : K) * ((v₁ : K) - (1 : K))))]⟩,
       ⟨5, 1, [(((-c₁)) / (c₂))]⟩,
       ⟨5, 1, [(((-(3 : K) * c₁)) / (c₂))]⟩,
       ⟨3, 0, [(((-c₂)) / ((8 : K) * ((v₁ : K) - (1 : K)) * c₁ * c₁ * c₁)), ((((3 : K) * (v₁ : K) * c₂ - c₂)) / ((4 : K) * ((v₁ : K) - (1 : K)) * c₁ * c₁)), (((-(9 : K) * (v₁ : K) * (v₁ : K) * c₂ + (4 : K) * (v₁ : K) * c₂)) / ((4 : K) * ((v₁ : K) - (1 : K)) * c₁))]⟩,
       ⟨3, -1, [(((-(3 : K))) / ((4 : K) * ((v₁ : K) - (1 : K)) * c₁ * c₁ * c₁)), ((((36 : K) * (v₁ : K) + (9 : K))) / ((8 : K) * ((v₁ : K) - (1 : K)) * c₁ * c₁)), (((-(54 : K) * (v₁ : K) * (v₁ : K) - (39 : K) * (v₁ : K) + (21 : K))) / ((4 : K) * ((v₁ : K) - (1 : K)) * c₁))]⟩,
       ⟨5, -1, [(((3 : K)) / ((8 : K) * ((v₁ : K) - (1 : K)) * c₂ * c₁ * c₁)), (((-(9 : K) * (v₁ : K) + (3 : K))) / ((4 : K) * ((v₁ : K) - (1 : K)) * c₁ * c₂)), ((((27 : K) * (v₁ : K) * (v₁ : K) - (12 : K) * (v₁ : K))) / ((4 : K) * ((v₁ : K) - (1 : K)) * c₂)), (((-(27 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ + (9 : K) * (v₁ : K) * (v₁ : K) * c₁)) / ((2 : K) * ((v₁ : K) - (1 : K)) * c₂)), ((((81 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ + (11 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ - (10 : K) * (v₁ : K) * c₁ * c₁)) / ((4 : K) * ((v₁ : K) - (1 : K)) * c₂))]⟩,
       ⟨5, 0, [(((-c₁)) / (c₂ * c₂)), (((-(4 : K) * (v₁ : K) * c₁ * c₁ + (7 : K) * c₁ * c₁)) / ((2 : K) * c₂ * c₂)), (((-(2 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ + (5 : K) * (v₁ : K) * c₁ * c₁ * c₁ - (3 : K) * c₁ * c₁ * c₁)) / (c₂ * c₂)), (((-(4 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ + (9 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ - (5 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁)) / ((3 : K) * c₂ * c₂)), (((-(2 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (2 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (2 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (2 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / ((3 : K) * c₂ * c₂))]⟩,
       ⟨5, 0, [(((c₁ * c₁)) / (c₂ * c₂))]⟩,
       ⟨5, 1, [(((3 : K)) / ((8 : K) * ((v₁ : K) - (1 : K)) * c₁ * c₁)), (((-(3 : K) * (v₁ : K))) / ((2 : K) * ((v₁ : K) - (1 : K)) * c₁)), ((((12 : K) * (v₁ : K) * (v₁ : K) + (9 : K) * (v₁ : K) - (6 : K))) / ((4 : K) * ((v₁ : K) - (1 : K)))), (((-(4 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ - (9 : K) * (v₁ : K) * (v₁ : K) * c₁ + (4 : K) * (v₁ : K) * c₁)) / (((v₁ : K) - (1 : K)))), ((((8 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ + (36 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ + (5 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ - (8 : K) * (v₁ : K) * c₁ * c₁)) / ((2 : K) * ((v₁ : K) - (1 : K))))]⟩,
       ⟨3, 1, [(((-(3 : K) * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂)), (((-(6 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ + (6 : K) * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂)), (((-(6 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (6 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂))]⟩,
       ⟨3, 2, [(((-c₁ * c₁ * c₁)) / ((2 : K) * c₂ * c₂)), (((-(v₁ : K) * c₁ * c₁ * c₁ * c₁ + c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂)), (((-(v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂))]⟩,
       ⟨5, 1, [(((-(3 : K))) / ((8 : K) * ((v₁ : K) - (1 : K)) * c₁)), ((((9 : K) * (v₁ : K) - (3 : K))) / ((4 : K) * ((v₁ : K) - (1 : K)))), (((-(27 : K) * (v₁ : K) * (v₁ : K) * c₁ + (12 : K) * (v₁ : K) * c₁)) / ((4 : K) * ((v₁ : K) - (1 : K)))), ((((27 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ - (9 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁)) / ((2 : K) * ((v₁ : K) - (1 : K)))), (((-(81 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ - (11 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ + (10 : K) * (v₁ : K) * c₁ * c₁ * c₁)) / ((4 : K) * ((v₁ : K) - (1 : K))))]⟩,
       ⟨5, 2, [(((-c₁ * c₁)) / (c₂)), (((-(4 : K) * (v₁ : K) * c₁ * c₁ * c₁ + c₁ * c₁ * c₁)) / ((2 : K) * c₂)), (((-(2 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ - (v₁ : K) * c₁ * c₁ * c₁ * c₁ + (3 : K) * c₁ * c₁ * c₁ * c₁)) / (c₂)), (((-(4 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (9 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (13 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / ((3 : K) * c₂)), (((-(2 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (10 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (2 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (10 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / ((3 : K) * c₂))]⟩,
       ⟨5, 1, [(((3 : K)) / ((8 : K) * ((v₁ : K) - (1 : K)) * c₂ * c₂)), (((-(3 : K) * (v₁ : K) * c₁)) / ((2 : K) * ((v₁ : K) - (1 : K)) * c₂ * c₂)), ((((12 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ + (9 : K) * (v₁ : K) * c₁ * c₁ - (6 : K) * c₁ * c₁)) / ((4 : K) * ((v₁ : K) - (1 : K)) * c₂ * c₂)), (((-(4 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ - (9 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ + (4 : K) * (v₁ : K) * c₁ * c₁ * c₁)) / (((v₁ : K) - (1 : K)) * c₂ * c₂)), ((((8 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ + (36 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ + (5 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ - (8 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁)) / ((2 : K) * ((v₁ : K) - (1 : K)) * c₂ * c₂))]⟩,
       ⟨3, 2, [(((-c₁)) / ((2 : K))), (-(v₁ : K) * c₁ * c₁ + c₁ * c₁), (-(v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ + (v₁ : K) * c₁ * c₁ * c₁)]⟩,
       ⟨3, 1, [(((-(3 : K) * c₁)) / (c₂)), (((-(6 : K) * (v₁ : K) * c₁ * c₁ + (6 : K) * c₁ * c₁)) / (c₂)), (((-(6 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ + (6 : K) * (v₁ : K) * c₁ * c₁ * c₁)) / (c₂))]⟩,
       ⟨5, 1, [((((8 : K) * (v₁ : K) * c₁ * c₁ * c₂ - (8 : K) * c₁ * c₁ * c₂)) / ((3 : K))), ((((48 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₂ - (52 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₂ + (4 : K) * c₁ * c₁ * c₁ * c₂)) / ((3 : K))), ((((144 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₂ - (200 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₂ + (64 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₂ - (8 : K) * c₁ * c₁ * c₁ * c₁ * c₂)) / ((3 : K))), ((((288 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ - (552 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ + (392 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ - (144 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ + (16 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₂)) / ((3 : K))), ((((1296 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ - (3456 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ + (4240 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ - (2784 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ + (800 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ - (96 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₂)) / ((9 : K)))]⟩,
       ⟨5, 0, [(-c₁), ((2 : K) * (v₁ : K) * c₁ * c₁ - (2 : K) * c₁ * c₁), (-(2 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ + (6 : K) * (v₁ : K) * c₁ * c₁ * c₁ - (4 : K) * c₁ * c₁ * c₁), ((((4 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ - (24 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ + (44 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ - (24 : K) * c₁ * c₁ * c₁ * c₁)) / ((3 : K))), (((-(2 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (20 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (70 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (100 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (48 : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / ((3 : K)))]⟩,
       ⟨3, 0, [(1 : K), (((-(7 : K) * c₁)) / ((2 : K)))]⟩,
       ⟨5, 0, [(1 : K), ((((3 : K) * c₁)) / ((2 : K)))]⟩,
       ⟨5, 0, [(1 : K), (((-(3 : K) * c₁)) / ((2 : K)))]⟩,
       ⟨3, 0, [c₁, (-(7 : K) * (v₁ : K) * c₁ * c₁), ((((98 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ - (49 : K) * (v₁ : K) * c₁ * c₁ * c₁)) / ((4 : K)))]⟩,
       ⟨3, 0, [c₂, (((-(21 : K) * (v₁ : K) * c₁ * c₂ + (7 : K) * c₁ * c₂)) / ((2 : K))), ((((441 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₂ - (441 : K) * (v₁ : K) * c₁ * c₁ * c₂ + (98 : K) * c₁ * c₁ * c₂)) / ((8 : K)))]⟩,
       ⟨1, 0, [(1 : K)]⟩,
       ⟨5, 0, [c₁, ((3 : K) * (v₁ : K) * c₁ * c₁), ((((18 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ - (9 : K) * (v₁ : K) * c₁ * c₁ * c₁)) / ((4 : K))), ((((18 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ - (27 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ + (9 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁)) / ((4 : K))), ((((108 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (324 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (297 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (81 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / ((32 : K)))]⟩,
       ⟨5, 0, [c₂, ((((9 : K) * (v₁ : K) * c₁ * c₂ - (3 : K) * c₁ * c₂)) / ((2 : K))), ((((81 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₂ - (81 : K) * (v₁ : K) * c₁ * c₁ * c₂ + (18 : K) * c₁ * c₁ * c₂)) / ((8 : K))), ((((243 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₂ - (486 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₂ + (297 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₂ - (54 : K) * c₁ * c₁ * c₁ * c₂)) / ((16 : K))), ((((2187 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₂ - (7290 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₂ + (8505 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₂ - (4050 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₂ + (648 : K) * c₁ * c₁ * c₁ * c₁ * c₂)) / ((128 : K)))]⟩,
       ⟨3, 0, [(1 : K)]⟩,
       ⟨5, 0, [c₁, (-(3 : K) * (v₁ : K) * c₁ * c₁), ((((18 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ - (9 : K) * (v₁ : K) * c₁ * c₁ * c₁)) / ((4 : K))), (((-(18 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ + (27 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ - (9 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁)) / ((4 : K))), ((((108 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (324 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (297 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (81 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / ((32 : K)))]⟩,
       ⟨5, 0, [c₂, (((-(9 : K) * (v₁ : K) * c₁ * c₂ + (3 : K) * c₁ * c₂)) / ((2 : K))), ((((81 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₂ - (81 : K) * (v₁ : K) * c₁ * c₁ * c₂ + (18 : K) * c₁ * c₁ * c₂)) / ((8 : K))), (((-(243 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₂ + (486 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₂ - (297 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₂ + (54 : K) * c₁ * c₁ * c₁ * c₂)) / ((16 : K))), ((((2187 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₂ - (7290 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₂ + (8505 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₂ - (4050 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₂ + (648 : K) * c₁ * c₁ * c₁ * c₁ * c₂)) / ((128 : K)))]⟩,
       ⟨1, 0, [(1 : K)]⟩,
       ⟨3, -1, [(((-(3 : K))) / ((4 : K) * ((v₁ : K) - (1 : K)) * c₁ * c₁)), ((((78 : K) * (v₁ : K) + (9 : K))) / ((8 : K) * ((v₁ : K) - (1 : K)) * c₁)), (((-(1014 : K) * (v₁ : K) * (v₁ : K) - (135 : K) * (v₁ : K) + (84 : K))) / ((16 : K) * ((v₁ : K) - (1 : K))))]⟩,
       ⟨3, -1, [(((-(3 : K) * c₂)) / ((4 : K) * ((v₁ : K) - (1 : K)) * c₁ * c₁ * c₁)), ((((99 : K) * (v₁ : K) * c₂ - (12 : K) * c₂)) / ((8 : K) * ((v₁ : K) - (1 : K)) * c₁ * c₁)), (((-(3267 : K) * (v₁ : K) * (v₁ : K) * c₂ + (1137 : K) * (v₁ : K) * c₂)) / ((32 : K) * ((v₁ : K) - (1 : K)) * c₁))]⟩,
       ⟨3, 0, [(((-(9 : K))) / ((4 : K) * ((v₁ : K) - (1 : K)) * c₁ * c₁)), ((((261 : K) * (v₁ : K))) / ((8 : K) * ((v₁ : K) - (1 : K)) * c₁)), (((-(7569 : K) * (v₁ : K) * (v₁ : K) + (891 : K) * (v₁ : K) + (288 : K))) / ((32 : K) * ((v₁ : K) - (1 : K))))]⟩,
       ⟨5, -1, [(((3 : K)) / ((8 : K) * ((v₁ : K) - (1 : K)) * c₁ * c₂)), (((-(9 : K) * (v₁ : K) + (6 : K))) / ((8 : K) * ((v₁ : K) - (1 : K)) * c₂)), ((((54 : K) * (v₁ : K) * (v₁ : K) * c₁ - (51 : K) * (v₁ : K) * c₁)) / ((32 : K) * ((v₁ : K) - (1 : K)) * c₂)), (((-(54 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ + (45 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ - (27 : K) * (v₁ : K) * c₁ * c₁)) / ((32 : K) * ((v₁ : K) - (1 : K)) * c₂)), ((((324 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ - (108 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ + (731 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ - (451 : K) * (v₁ : K) * c₁ * c₁ * c₁)) / ((256 : K) * ((v₁ : K) - (1 : K)) * c₂))]⟩,
       ⟨5, -1, [(((3 : K)) / ((8 : K) * ((v₁ : K) - (1 : K)) * c₁ * c₁)), (((-(9 : K) * (v₁ : K) + (3 : K))) / ((16 : K) * ((v₁ : K) - (1 : K)) * c₁)), ((((27 : K) * (v₁ : K) * (v₁ : K) - (3 : K) * (v₁ : K) - (18 : K))) / ((64 : K) * ((v₁ : K) - (1 : K)))), (((-(27 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ - (18 : K) * (v₁ : K) * (v₁ : K) * c₁ - (153 : K) * (v₁ : K) * c₁ + (54 : K) * c₁)) / ((128 : K) * ((v₁ : K) - (1 : K)))), ((((81 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ + (162 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ + (1979 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ + (410 : K) * (v₁ : K) * c₁ * c₁ - (648 : K) * c₁ * c₁)) / ((1024 : K) * ((v₁ : K) - (1 : K))))]⟩,
       ⟨1, 0, [(((c₁ * c₁)) / (c₂ * c₂))]⟩,
       ⟨5, 0, [(((-c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂)), ((((5 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ + (4 : K) * c₁ * c₁ * c₁ * c₁)) / ((2 : K) * c₂ * c₂ * c₂)), (((-(25 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (29 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / ((8 : K) * c₂ * c₂ * c₂)), ((((125 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (135 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (98 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / ((48 : K) * c₂ * c₂ * c₂)), (((-(625 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (350 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (1597 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (622 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / ((384 : K) * c₂ * c₂ * c₂))]⟩,
       ⟨5, 0, [(((-c₁ * c₁)) / (c₂ * c₂)), ((((2 : K) * (v₁ : K) * c₁ * c₁ * c₁ + (7 : K) * c₁ * c₁ * c₁)) / ((2 : K) * c₂ * c₂)), (((-(2 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ - (13 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ - (12 : K) * c₁ * c₁ * c₁ * c₁)) / ((4 : K) * c₂ * c₂)), ((((4 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (36 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (41 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / ((24 : K) * c₂ * c₂)), (((-(4 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (44 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (23 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (71 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / ((96 : K) * c₂ * c₂))]⟩,
       ⟨3, 1, [(((-(27 : K) * c₁ * c₁ * c₁)) / ((32 : K) * c₂ * c₂ * c₂)), ((((216 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ + (81 : K) * c₁ * c₁ * c₁ * c₁)) / ((64 : K) * c₂ * c₂ * c₂)), (((-(1728 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (1377 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (378 : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / ((256 : K) * c₂ * c₂ * c₂))]⟩,
       ⟨3, -1, [((((3 : K) * c₁)) / ((4 : K) * ((v₁ : K) - (1 : K)) * c₂ * c₂ * c₂)), (((-(93 : K) * (v₁ : K) * c₁ * c₁ - (21 : K) * c₁ * c₁)) / ((8 : K) * ((v₁ : K) - (1 : K)) * c₂ * c₂ * c₂)), ((((2883 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ + (1071 : K) * (v₁ : K) * c₁ * c₁ * c₁ - (96 : K) * c₁ * c₁ * c₁)) / ((32 : K) * ((v₁ : K) - (1 : K)) * c₂ * c₂ * c₂))]⟩,
       ⟨3, 0, [(((-(81 : K) * c₁)) / ((128 : K) * ((v₁ : K) - (1 : K)) * c₂ * c₂ * c₂)), ((((1377 : K) * (v₁ : K) * c₁ * c₁ + (243 : K) * c₁ * c₁)) / ((128 : K) * ((v₁ : K) - (1 : K)) * c₂ * c₂ * c₂)), (((-(93636 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ - (27945 : K) * (v₁ : K) * c₁ * c₁ * c₁ + (4212 : K) * c₁ * c₁ * c₁)) / ((1024 : K) * ((v₁ : K) - (1 : K)) * c₂ * c₂ * c₂))]⟩,
       ⟨3, 0, [(((-(9 : K) * c₁)) / ((4 : K) * ((v₁ : K) - (1 : K)) * c₂ * c₂ * c₂)), ((((153 : K) * (v₁ : K) * c₁ * c₁ + (18 : K) * c₁ * c₁)) / ((4 : K) * ((v₁ : K) - (1 : K)) * c₂ * c₂ * c₂)), (((-(5202 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ - (729 : K) * (v₁ : K) * c₁ * c₁ * c₁ + (144 : K) * c₁ * c₁ * c₁)) / ((16 : K) * ((v₁ : K) - (1 : K)) * c₂ * c₂ * c₂))]⟩,
       ⟨3, -1, [(((3 : K)) / ((4 : K) * ((v₁ : K) - (1 : K)) * c₂ * c₂)), (((-(42 : K) * (v₁ : K) * c₁ - (15 : K) * c₁)) / ((4 : K) * ((v₁ : K) - (1 : K)) * c₂ * c₂)), ((((1176 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ + (738 : K) * (v₁ : K) * c₁ * c₁ + (15 : K) * c₁ * c₁)) / ((16 : K) * ((v₁ : K) - (1 : K)) * c₂ * c₂))]⟩,
       ⟨3, -1, [(((3 : K)) / ((4 : K) * ((v₁ : K) - (1 : K)) * c₂ * c₂)), (((-(42 : K) * (v₁ : K) * c₁ - (15 : K) * c₁)) / ((4 : K) * ((v₁ : K) - (1 : K)) * c₂ * c₂)), ((((1176 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ + (738 : K) * (v₁ : K) * c₁ * c₁ + (15 : K) * c₁ * c₁)) / ((16 : K) * ((v₁ : K) - (1 : K)) * c₂ * c₂))]⟩,
       ⟨3, 1, [(((27 : K)) / ((32 : K))), (((-(81 : K) * (v₁ : K) * c₁ + (27 : K) * c₁)) / ((64 : K))), ((((243 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ + (216 : K) * (v₁ : K) * c₁ * c₁ - (162 : K) * c₁ * c₁)) / ((256 : K)))]⟩,
       ⟨3, 1, [(3 : K), (((-(9 : K) * (v₁ : K) * c₁ + (9 : K) * c₁)) / ((2 : K))), ((((27 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ - (153 : K) * (v₁ : K) * c₁ * c₁ + (126 : K) * c₁ * c₁)) / ((8 : K)))]⟩,
       ⟨3, 0, [(((-c₂)) / (c₁)), (((-(3 : K) * (v₁ : K) * c₂ + (3 : K) * c₂)) / ((2 : K))), (((-(9 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₂ + (9 : K) * (v₁ : K) * c₁ * c₂)) / ((8 : K)))]⟩,
       ⟨1, -1, [(((32 : K)) / ((27 : K)))]⟩,
       ⟨1, -1, [(((1 : K)) / ((3 : K)))]⟩,
       ⟨3, 0, [(((-c₁)) / (c₂)), ((((3 : K) * (v₁ : K) * c₁ * c₁ - (3 : K) * c₁ * c₁)) / ((2 : K) * c₂)), (((-(9 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ + (27 : K) * (v₁ : K) * c₁ * c₁ * c₁ - (18 : K) * c₁ * c₁ * c₁)) / ((8 : K) * c₂))]⟩,
       ⟨⟨1, -1, [(((-(4 : K) * c₂)) / ((27 : K) * ((v₁ : K) - (1 : K)) * c₁ * c₁ * c₁))]⟩, ⟨1, 1, [(((-c₁)) / ((6 : K)))]⟩, ⟨1, -2, [(((-(8 : K))) / ((9 : K) * ((v₁ : K) - (1 : K)) * c₁ * c₁ * c₁))]⟩, ⟨1, 0, [(((-c₁)) / (c₂))]⟩⟩,
       ⟨⟨3, 1, [(((27 : K)) / ((32 : K))), (((-(81 : K) * (v₁ : K) * c₁ + (27 : K) * c₁)) / ((64 : K))), ((((243 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ + (216 : K) * (v₁ : K) * c₁ * c₁ - (162 : K) * c₁ * c₁)) / ((256 : K)))]⟩, ⟨3, 2, [(((-(9 : K) * (v₁ : K) * c₁ * c₁ * c₁ + (9 : K) * c₁ * c₁ * c₁)) / ((4 : K))), (((-(54 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ + (27 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ + (27 : K) * c₁ * c₁ * c₁ * c₁)) / ((8 : K))), (((-(324 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (243 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (81 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (162 : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / ((32 : K)))]⟩, ⟨3, -1, [(((3 : K)) / ((8 : K) * ((v₁ : K) - (1 : K)) * c₂ * c₁ * c₁)), (((-(9 : K) * (v₁ : K) + (3 : K))) / ((4 : K) * ((v₁ : K) - (1 : K)) * c₁ * c₂)), ((((27 : K) * (v₁ : K) * (v₁ : K) - (12 : K) * (v₁ : K))) / ((4 : K) * ((v₁ : K) - (1 : K)) * c₂))]⟩, ⟨3, 0, [(((-c₁)) / (c₂)), ((((3 : K) * (v₁ : K) * c₁ * c₁ - (3 : K) * c₁ * c₁)) / ((2 : K) * c₂)), (((-(9 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ + (27 : K) * (v₁ : K) * c₁ * c₁ * c₁ - (18 : K) * c₁ * c₁ * c₁)) / ((8 : K) * c₂))]⟩⟩,
       ⟨⟨3, 1, [(3 : K), (((-(9 : K) * (v₁ : K) * c₁ + (9 : K) * c₁)) / ((2 : K))), ((((27 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ - (153 : K) * (v₁ : K) * c₁ * c₁ + (126 : K) * c₁ * c₁)) / ((8 : K)))]⟩, ⟨3, 1, [(-(3 : K) * c₁), ((((21 : K) * (v₁ : K) * c₁ * c₁ - (21 : K) * c₁ * c₁)) / ((2 : K))), (((-(147 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ + (441 : K) * (v₁ : K) * c₁ * c₁ * c₁ - (294 : K) * c₁ * c₁ * c₁)) / ((8 : K)))]⟩, ⟨3, 0, [(((1 : K)) / (c₂)), ((((7 : K) * (v₁ : K) * c₁ - (10 : K) * c₁)) / ((2 : K) * c₂)), ((((49 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ - (115 : K) * (v₁ : K) * c₁ * c₁ + (66 : K) * c₁ * c₁)) / ((8 : K) * c₂))]⟩, ⟨3, 0, [(((-c₁)) / (c₂)), (((-(3 : K) * (v₁ : K) * c₁ * c₁ + (3 : K) * c₁ * c₁)) / ((2 : K) * c₂)), (((-(9 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ + (9 : K) * (v₁ : K) * c₁ * c₁ * c₁)) / ((8 : K) * c₂))]⟩⟩⟩ := by
  dsimp (config := { zeta := true, beta := true, iota := true, proj := true }) only [B1StepStgCond]
  try generalize h__d1 : ((v₁ : K) - (1 : K)) = d__1 at *
  refine ⟨⟨by omega, by omega, by omega, by omega, by omega, by omega,
      by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
      by omega, by omega, by omega, by omega⟩,
     ⟨by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero ((by norm_num : (-3 : K) ≠ 0)) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (4 : K) ≠ 0)) hv_nz1) hc1) hc1) hc1))⟩, by b1_jp,
      (by b1_om), by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero ((by norm_num : (-1 : K) ≠ 0)) hc1) (mul_ne_zero (hc2) hc2))⟩, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-1 : K) ≠ 0)) hc1) hc1) (hc2))⟩, by b1_jp,
      (by b1_om), by b1_jp⟩,
     ⟨⟨by b1_om, by b1_nz_goal (div_ne_zero ((by norm_num : (3 : K) ≠ 0)) (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (8 : K) ≠ 0)) hv_nz1) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero ((by norm_num : (3 : K) ≠ 0)) (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (8 : K) ≠ 0)) hv_nz1) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero ((by norm_num : (3 : K) ≠ 0)) (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (8 : K) ≠ 0)) hv_nz1) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero ((by norm_num : (3 : K) ≠ 0)) (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (8 : K) ≠ 0)) hv_nz1) hc1) hc1)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero ((by norm_num : (3 : K) ≠ 0)) (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (8 : K) ≠ 0)) hv_nz1) hc1) hc1)), by b1_om, by b1_om, by b1_eq⟩,
      by b1_jp,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (hc1) hc1) (mul_ne_zero (hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩⟩,
     ⟨by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev⟩,
     ⟨by b1_jp, (by b1_om), by b1_jp, by b1_jp,
      by b1_jp, (by b1_om), by b1_jp,
      by b1_jp, by b1_jp, (by b1_om), by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_zto, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-27 : K) ≠ 0)) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (32 : K) ≠ 0)) hc2) hc2) hc2))⟩, by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp⟩,
     ⟨⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero ((by norm_num : (-3 : K) ≠ 0)) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (4 : K) ≠ 0)) hv_nz1) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero ((by norm_num : (-3 : K) ≠ 0)) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (4 : K) ≠ 0)) hv_nz1) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero ((by norm_num : (-3 : K) ≠ 0)) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (4 : K) ≠ 0)) hv_nz1) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero ((by norm_num : (27 : K) ≠ 0)) ((by norm_num : (32 : K) ≠ 0))), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (by norm_num : (3 : K) ≠ 0), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero ((by norm_num : (-1 : K) ≠ 0)) hc2) (hc1)), by b1_om, by b1_om, by b1_eq⟩,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp⟩⟩

set_option linter.unusedVariables false in
set_option maxHeartbeats 2400000 in
private theorem c3a_eq32_L2_cond {K : Type u} [Field K] [CharZero K]
    (v₁ v₂ v₃ : ℤ) {c₁ c₂ : K}
    (hc1 : c₁ ≠ 0) (hc2 : c₂ ≠ 0)
    (hv1 : v₁ ≤ -1)
    (hv3 : v₃ = 0)
    (hv_nz1 : ((v₁ : K) - (1 : K)) ≠ 0) :
    B1StepStgCond ⟨.XE (.TL), .XR, .XE (.TL), .XL, .XL, .XE (.TR), .XL, .XE (.TL), .XE (.TL), .XR, .XE (.TL), .XR, .XR, .XR, .XR, .XL⟩ (2 * v₁) (3 * v₁ - 1) (0) (c₁) c₂
      ⟨v₁, (2 * v₁ + 1), (-2 * v₁ + 1), (-v₁ + 1)⟩ ⟨(-1), (2 * v₁ + 1), (-3 * v₁), (-v₁ + 1)⟩ ⟨(-1), 0, (-v₁ + 1), (-v₁ + 1)⟩
      ⟨⟨3, 3, [(((-(8 : K) * (v₁ : K) * c₁ * c₁ * c₁ + (8 : K) * c₁ * c₁ * c₁)) / (c₂)), (((-(48 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ + (64 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ - (16 : K) * c₁ * c₁ * c₁ * c₁)) / (c₂)), (((-(144 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (272 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (160 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (32 : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / (c₂))]⟩, ⟨3, 2, [(-(4 : K) * (v₁ : K) * c₁ * c₁ * c₁ + (4 : K) * c₁ * c₁ * c₁), (-(16 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ + (8 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ + (8 : K) * c₁ * c₁ * c₁ * c₁), (-(32 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (24 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (8 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (16 : K) * c₁ * c₁ * c₁ * c₁ * c₁)]⟩, ⟨3, 1, [(((-(2 : K) * c₁)) / (c₂ * c₂))]⟩, ⟨3, 0, [(((-c₁)) / (c₂)), ((((2 : K) * (v₁ : K) * c₁ * c₁ - (2 : K) * c₁ * c₁)) / (c₂)), (((-(2 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ + (6 : K) * (v₁ : K) * c₁ * c₁ * c₁ - (4 : K) * c₁ * c₁ * c₁)) / (c₂))]⟩⟩
      ⟨⟨3, 1, [(((27 : K)) / ((32 : K))), (((-(81 : K) * (v₁ : K) * c₁ + (27 : K) * c₁)) / ((64 : K))), ((((243 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ + (216 : K) * (v₁ : K) * c₁ * c₁ - (162 : K) * c₁ * c₁)) / ((256 : K)))]⟩, ⟨3, 2, [(((-(9 : K) * (v₁ : K) * c₁ * c₁ * c₁ + (9 : K) * c₁ * c₁ * c₁)) / ((4 : K))), (((-(54 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ + (27 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ + (27 : K) * c₁ * c₁ * c₁ * c₁)) / ((8 : K))), (((-(324 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (243 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (81 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (162 : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / ((32 : K)))]⟩, ⟨3, -1, [(((3 : K)) / ((8 : K) * ((v₁ : K) - (1 : K)) * c₂ * c₁ * c₁)), (((-(9 : K) * (v₁ : K) + (3 : K))) / ((4 : K) * ((v₁ : K) - (1 : K)) * c₁ * c₂)), ((((27 : K) * (v₁ : K) * (v₁ : K) - (12 : K) * (v₁ : K))) / ((4 : K) * ((v₁ : K) - (1 : K)) * c₂))]⟩, ⟨3, 0, [(((-c₁)) / (c₂)), ((((3 : K) * (v₁ : K) * c₁ * c₁ - (3 : K) * c₁ * c₁)) / ((2 : K) * c₂)), (((-(9 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ + (27 : K) * (v₁ : K) * c₁ * c₁ * c₁ - (18 : K) * c₁ * c₁ * c₁)) / ((8 : K) * c₂))]⟩⟩
      ⟨⟨7, 1, [(3 : K)]⟩, ⟨5, 1, [(((-(3 : K) * c₁)) / ((2 : K)))]⟩, ⟨7, 0, [(((2 : K)) / (c₂))]⟩, ⟨5, 0, [(((-c₁)) / (c₂))]⟩⟩
      ⟨(v₁ - 1), (2 * v₁ + 1), (-2 * v₁), (-v₁ + 1)⟩ ⟨0, (2 * v₁ + 1), (-3 * v₁ + 1), (-v₁ + 1)⟩ ⟨(-1), 0, (-v₁ + 1), (-v₁ + 1)⟩
      ⟨⟨3, 3, [((((8 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ - (8 : K) * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂)), ((((32 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (32 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂)), ((((64 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (112 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (80 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (32 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂))]⟩,
       ⟨3, 1, [(((-(27 : K) * c₁)) / ((32 : K) * c₂)), ((((81 : K) * (v₁ : K) * c₁ * c₁ - (54 : K) * c₁ * c₁)) / ((32 : K) * c₂)), (((-(972 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ + (1161 : K) * (v₁ : K) * c₁ * c₁ * c₁ - (486 : K) * c₁ * c₁ * c₁)) / ((256 : K) * c₂))]⟩,
       ⟨3, 1, [(((-(3 : K) * c₁)) / (c₂))]⟩,
       ⟨3, 4, [(((-(27 : K) * (v₁ : K) * c₁ * c₁ * c₁ + (27 : K) * c₁ * c₁ * c₁)) / ((4 : K) * c₂)), (((-(243 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ + (324 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ - (81 : K) * c₁ * c₁ * c₁ * c₁)) / ((8 : K) * c₂)), (((-(2187 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (4131 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (2430 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (486 : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / ((32 : K) * c₂))]⟩,
       ⟨3, 2, [(((-(6 : K) * c₁)) / (c₂ * c₂)), ((((9 : K) * c₁ * c₁)) / ((2 : K) * c₂ * c₂))]⟩,
       ⟨3, 2, [((((3 : K) * c₁ * c₁)) / (c₂ * c₂ * c₂))]⟩,
       ⟨3, 0, [(((-(2 : K) * c₁)) / (c₂ * c₂)), ((((8 : K) * (v₁ : K) * c₁ * c₁ - (5 : K) * c₁ * c₁)) / ((2 : K) * c₂ * c₂)), (((-(4 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ + (9 : K) * (v₁ : K) * c₁ * c₁ * c₁ - (2 : K) * c₁ * c₁ * c₁)) / (c₂ * c₂))]⟩,
       ⟨3, 0, [(((c₁ * c₁)) / (c₂ * c₂)), (((-(3 : K) * (v₁ : K) * c₁ * c₁ * c₁ + (3 : K) * c₁ * c₁ * c₁)) / ((2 : K) * c₂ * c₂)), ((((9 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ - (27 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ + (18 : K) * c₁ * c₁ * c₁ * c₁)) / ((8 : K) * c₂ * c₂))]⟩,
       ⟨3, 5, [((((81 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ - (81 : K) * c₁ * c₁ * c₁ * c₁)) / ((4 : K) * c₂ * c₂)), ((((405 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (324 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (81 : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / ((8 : K) * c₂ * c₂)), ((((2025 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (3969 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (4050 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (2106 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / ((32 : K) * c₂ * c₂))]⟩,
       ⟨3, 1, [(((-(3 : K) * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂)), ((((21 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ - (21 : K) * c₁ * c₁ * c₁ * c₁)) / ((2 : K) * c₂ * c₂ * c₂)), (((-(147 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (369 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (222 : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / ((8 : K) * c₂ * c₂ * c₂))]⟩,
       ⟨3, 3, [(((-(27 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (27 : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / ((8 : K) * c₂ * c₂)), (((-(27 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (81 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (108 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / ((8 : K) * c₂ * c₂)), (((-(108 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (405 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (2511 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (2214 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / ((64 : K) * c₂ * c₂))]⟩,
       ⟨3, 5, [(((-(81 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (81 : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / ((8 : K) * c₂ * c₂)), (((-(243 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (243 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / ((8 : K) * c₂ * c₂)), (((-(2916 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (5103 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (3645 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (1458 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / ((64 : K) * c₂ * c₂))]⟩,
       ⟨3, 3, [(((-(27 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ + (27 : K) * c₁ * c₁ * c₁ * c₁)) / ((4 : K) * c₂)), (((-(108 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (351 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (459 : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / ((16 : K) * c₂)), (((-(108 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (351 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (2889 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (2646 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / ((32 : K) * c₂))]⟩,
       ⟨3, 5, [((((81 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (81 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / ((4 : K) * c₂ * c₂ * c₂ * c₂)), ((((81 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (81 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (162 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / ((4 : K) * c₂ * c₂ * c₂ * c₂)), ((((324 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (2511 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (6237 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (4050 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / ((32 : K) * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨3, 3, [(((-(27 : K) * (v₁ : K) * c₁ * c₁ * c₁ + (27 : K) * c₁ * c₁ * c₁)) / ((8 : K))), (((-(135 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ + (135 : K) * c₁ * c₁ * c₁ * c₁)) / ((16 : K))), (((-(675 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (243 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (486 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (918 : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / ((64 : K)))]⟩,
       ⟨3, 1, [(((-(3 : K) * c₁)) / (c₂)), ((((6 : K) * (v₁ : K) * c₁ * c₁ - (6 : K) * c₁ * c₁)) / (c₂)), (((-(6 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ + (18 : K) * (v₁ : K) * c₁ * c₁ * c₁ - (12 : K) * c₁ * c₁ * c₁)) / (c₂))]⟩,
       ⟨3, -2, [(((c₂ * c₂ * c₂)) / ((3 : K) * c₁ * c₁)), ((((3 : K) * c₂ * c₂ * c₂)) / ((4 : K) * c₁)), (((c₂ * c₂ * c₂)) / ((2 : K)))]⟩,
       ⟨3, 0, [(((-c₁)) / ((2 : K))), (((-(v₁ : K) * c₁ * c₁ + c₁ * c₁)) / ((4 : K))), (((-(v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ - (5 : K) * (v₁ : K) * c₁ * c₁ * c₁ + (6 : K) * c₁ * c₁ * c₁)) / ((16 : K)))]⟩,
       ⟨3, 0, [(1 : K), ((((5 : K) * c₁)) / ((4 : K))), (((-(3 : K) * c₁ * c₁)) / ((2 : K)))]⟩,
       ⟨3, 0, [(1 : K), ((((9 : K) * c₁)) / ((4 : K))), ((((3 : K) * c₁ * c₁)) / ((2 : K)))]⟩,
       ⟨3, 0, [(1 : K), (((-(3 : K) * c₁)) / ((4 : K))), (((-(3 : K) * c₁ * c₁)) / ((2 : K)))]⟩,
       ⟨3, 0, [c₁, ((((5 : K) * (v₁ : K) * c₁ * c₁)) / ((2 : K))), ((((50 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ - (73 : K) * (v₁ : K) * c₁ * c₁ * c₁)) / ((16 : K)))]⟩,
       ⟨3, 0, [c₂, ((((15 : K) * (v₁ : K) * c₁ * c₂ - (5 : K) * c₁ * c₂)) / ((4 : K))), ((((225 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₂ - (369 : K) * (v₁ : K) * c₁ * c₁ * c₂ + (98 : K) * c₁ * c₁ * c₂)) / ((32 : K)))]⟩,
       ⟨1, 0, [(1 : K)]⟩,
       ⟨1, 0, [c₁]⟩,
       ⟨1, 0, [c₂]⟩,
       ⟨3, 0, [(1 : K)]⟩,
       ⟨3, 0, [c₁, (((-(3 : K) * (v₁ : K) * c₁ * c₁)) / ((2 : K))), ((((18 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ - (57 : K) * (v₁ : K) * c₁ * c₁ * c₁)) / ((16 : K)))]⟩,
       ⟨3, 0, [c₂, (((-(9 : K) * (v₁ : K) * c₁ * c₂ + (3 : K) * c₁ * c₂)) / ((4 : K))), ((((81 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₂ - (225 : K) * (v₁ : K) * c₁ * c₁ * c₂ + (66 : K) * c₁ * c₁ * c₂)) / ((32 : K)))]⟩,
       ⟨1, 0, [(1 : K)]⟩,
       ⟨3, 2, [(((-(6 : K) * c₁ * c₁)) / (c₂ * c₂)), (((-(30 : K) * (v₁ : K) * c₁ * c₁ * c₁ + (9 : K) * c₁ * c₁ * c₁)) / ((2 : K) * c₂ * c₂)), (((-(150 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ + (309 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁)) / ((8 : K) * c₂ * c₂))]⟩,
       ⟨3, 2, [(((-(6 : K) * c₁)) / (c₂)), (((-(45 : K) * (v₁ : K) * c₁ * c₁ + (24 : K) * c₁ * c₁)) / ((2 : K) * c₂)), (((-(675 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ + (1269 : K) * (v₁ : K) * c₁ * c₁ * c₁ - (276 : K) * c₁ * c₁ * c₁)) / ((16 : K) * c₂))]⟩,
       ⟨3, 3, [(((-(18 : K) * c₁ * c₁)) / (c₂ * c₂)), (((-(63 : K) * (v₁ : K) * c₁ * c₁ * c₁)) / ((2 : K) * c₂ * c₂)), (((-(441 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ + (2223 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ - (828 : K) * c₁ * c₁ * c₁ * c₁)) / ((16 : K) * c₂ * c₂))]⟩,
       ⟨1, 2, [((((3 : K) * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂))]⟩,
       ⟨1, 0, [(1 : K)]⟩,
       ⟨1, 0, [(((c₁ * c₁)) / (c₂ * c₂))]⟩,
       ⟨3, 0, [(((-(2 : K) * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂)), ((((23 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ - (14 : K) * c₁ * c₁ * c₁ * c₁)) / ((2 : K) * c₂ * c₂ * c₂)), (((-(529 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (915 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (296 : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / ((16 : K) * c₂ * c₂ * c₂))]⟩,
       ⟨3, 0, [(((-(2 : K) * c₁ * c₁)) / (c₂ * c₂)), ((((14 : K) * (v₁ : K) * c₁ * c₁ * c₁ - (5 : K) * c₁ * c₁ * c₁)) / ((2 : K) * c₂ * c₂)), (((-(98 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ + (159 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ - (16 : K) * c₁ * c₁ * c₁ * c₁)) / ((8 : K) * c₂ * c₂))]⟩,
       ⟨1, 0, [((((2 : K) * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂))]⟩,
       ⟨3, 2, [((((12 : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂ * c₂ * c₂)), (((-(39 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (33 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂ * c₂ * c₂)), ((((507 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (2109 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (636 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / ((8 : K) * c₂ * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 2, [((((12 : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨3, 3, [(((-(36 : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂ * c₂ * c₂)), ((((144 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (126 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂ * c₂ * c₂)), (((-(1152 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (4347 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (1746 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / ((4 : K) * c₂ * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨3, 2, [((((12 : K) * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂ * c₂)), (((-(12 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (6 : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂ * c₂)), ((((24 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (510 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (3 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / ((4 : K) * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨3, 2, [((((12 : K) * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂ * c₂)), (((-(12 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (6 : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂ * c₂)), ((((24 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (510 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (3 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / ((4 : K) * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 0, [(-(1 : K))]⟩,
       ⟨3, 1, [(3 : K), (((-(9 : K) * (v₁ : K) * c₁ + (9 : K) * c₁)) / ((4 : K))), ((((27 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ - (357 : K) * (v₁ : K) * c₁ * c₁ + (330 : K) * c₁ * c₁)) / ((32 : K)))]⟩,
       ⟨3, 0, [(((-c₂)) / (c₁)), (((-(9 : K) * (v₁ : K) * c₂ + (9 : K) * c₂)) / ((4 : K))), (((-(81 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₂ + (69 : K) * (v₁ : K) * c₁ * c₂ + (12 : K) * c₁ * c₂)) / ((32 : K)))]⟩,
       ⟨1, 0, [(-(1 : K))]⟩,
       ⟨1, -1, [(((1 : K)) / ((3 : K)))]⟩,
       ⟨1, 0, [(((-c₁)) / (c₂))]⟩,
       ⟨⟨1, 4, [((((27 : K) * (v₁ : K) * c₁ * c₁ * c₁ - (27 : K) * c₁ * c₁ * c₁)) / ((4 : K) * c₂))]⟩, ⟨1, 2, [(((-(9 : K) * (v₁ : K) * c₁ * c₁ * c₁ + (9 : K) * c₁ * c₁ * c₁)) / ((8 : K)))]⟩, ⟨1, 2, [((((6 : K) * c₁)) / (c₂ * c₂))]⟩, ⟨1, 0, [(((-c₁)) / (c₂))]⟩⟩,
       ⟨⟨1, 0, [(-(1 : K))]⟩, ⟨1, -2, [(((c₂ * c₂)) / ((3 : K) * c₁))]⟩, ⟨1, 2, [((((3 : K) * c₁ * c₁)) / (c₂ * c₂ * c₂))]⟩, ⟨1, 0, [(((-c₁)) / (c₂))]⟩⟩,
       ⟨⟨3, 1, [(3 : K), (((-(9 : K) * (v₁ : K) * c₁ + (9 : K) * c₁)) / ((4 : K))), ((((27 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ - (357 : K) * (v₁ : K) * c₁ * c₁ + (330 : K) * c₁ * c₁)) / ((32 : K)))]⟩, ⟨3, 1, [(((-(3 : K) * c₁)) / ((2 : K))), ((((3 : K) * (v₁ : K) * c₁ * c₁ - (3 : K) * c₁ * c₁)) / ((8 : K))), (((-(3 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ + (225 : K) * (v₁ : K) * c₁ * c₁ * c₁ - (222 : K) * c₁ * c₁ * c₁)) / ((64 : K)))]⟩, ⟨3, 0, [(((2 : K)) / (c₂)), ((((v₁ : K) * c₁ - (4 : K) * c₁)) / ((2 : K) * c₂)), ((((v₁ : K) * (v₁ : K) * c₁ * c₁ + (21 : K) * (v₁ : K) * c₁ * c₁ - (70 : K) * c₁ * c₁)) / ((16 : K) * c₂))]⟩, ⟨3, 0, [(((-c₁)) / (c₂)), (((-(3 : K) * (v₁ : K) * c₁ * c₁ + (3 : K) * c₁ * c₁)) / ((4 : K) * c₂)), (((-(9 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ - (39 : K) * (v₁ : K) * c₁ * c₁ * c₁ + (48 : K) * c₁ * c₁ * c₁)) / ((32 : K) * c₂))]⟩⟩⟩ := by
  dsimp (config := { zeta := true, beta := true, iota := true, proj := true }) only [B1StepStgCond]
  try generalize h__d1 : ((v₁ : K) - (1 : K)) = d__1 at *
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
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-27 : K) ≠ 0)) hv_nz1) hc1) hc1) hc1) hc1) (mul_ne_zero ((by norm_num : (4 : K) ≠ 0)) hc2))⟩, by b1_jp,
      (by b1_om), by b1_jp⟩,
     ⟨⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (81 : K) ≠ 0)) hv_nz1) hc1) hc1) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (4 : K) ≠ 0)) hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (81 : K) ≠ 0)) hv_nz1) hc1) hc1) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (4 : K) ≠ 0)) hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (81 : K) ≠ 0)) hv_nz1) hc1) hc1) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (4 : K) ≠ 0)) hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (81 : K) ≠ 0)) hv_nz1) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero ((by norm_num : (4 : K) ≠ 0)) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (81 : K) ≠ 0)) hv_nz1) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero ((by norm_num : (4 : K) ≠ 0)) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      by b1_jp,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (hc1) hc1) (mul_ne_zero (hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩⟩,
     ⟨by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev⟩,
     ⟨by b1_jp, ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero ((by norm_num : (-6 : K) ≠ 0)) hc1) (hc2))⟩, by b1_jp, by b1_jp,
      by b1_jp, ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (by norm_num : (1 : K) ≠ 0)⟩, by b1_jp,
      by b1_jp, by b1_jp, (by b1_om), by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (2 : K) ≠ 0)) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2))⟩, by b1_jp,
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
set_option maxHeartbeats 2400000 in
private theorem c3a_eq32_L3_cond {K : Type u} [Field K] [CharZero K]
    (v₁ v₂ v₃ : ℤ) {c₁ c₂ : K}
    (hc1 : c₁ ≠ 0) (hc2 : c₂ ≠ 0)
    (hv1 : v₁ ≤ -1)
    (hv3 : v₃ = 0)
    (hv_nz1 : ((v₁ : K) - (1 : K)) ≠ 0) :
    B1StepStgCond ⟨.XE (.TL), .XR, .XE (.TL), .XL, .XL, .XE (.TR), .XL, .XL, .XR, .XR, .XE (.TE 2), .XR, .XR, .XR, .XR, .XL⟩ (2 * v₁) (3 * v₁ - 1) (0) (c₁) c₂
      ⟨(-1), 0, (-v₁ + 1), (-v₁ + 1)⟩ ⟨(-1), 0, (-v₁ + 1), (-v₁ + 1)⟩ ⟨(-1), 0, (-v₁ + 1), (-v₁ + 1)⟩
      ⟨⟨3, 1, [(2 : K), (-(4 : K) * (v₁ : K) * c₁ + (4 : K) * c₁), ((4 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ - (12 : K) * (v₁ : K) * c₁ * c₁ + (8 : K) * c₁ * c₁)]⟩, ⟨2, 1, [(-(2 : K) * c₁), ((4 : K) * (v₁ : K) * c₁ * c₁ - (4 : K) * c₁ * c₁)]⟩, ⟨1, 0, [(((1 : K)) / (c₂))]⟩, ⟨3, 0, [(((-c₁)) / (c₂)), (((-(2 : K) * (v₁ : K) * c₁ * c₁ + (2 : K) * c₁ * c₁)) / (c₂)), (((-(2 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ + (2 : K) * (v₁ : K) * c₁ * c₁ * c₁)) / (c₂))]⟩⟩
      ⟨⟨3, 1, [(3 : K), (((-(9 : K) * (v₁ : K) * c₁ + (9 : K) * c₁)) / ((2 : K))), ((((27 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ - (153 : K) * (v₁ : K) * c₁ * c₁ + (126 : K) * c₁ * c₁)) / ((8 : K)))]⟩, ⟨3, 1, [(-(3 : K) * c₁), ((((21 : K) * (v₁ : K) * c₁ * c₁ - (21 : K) * c₁ * c₁)) / ((2 : K))), (((-(147 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ + (441 : K) * (v₁ : K) * c₁ * c₁ * c₁ - (294 : K) * c₁ * c₁ * c₁)) / ((8 : K)))]⟩, ⟨3, 0, [(((1 : K)) / (c₂)), ((((7 : K) * (v₁ : K) * c₁ - (10 : K) * c₁)) / ((2 : K) * c₂)), ((((49 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ - (115 : K) * (v₁ : K) * c₁ * c₁ + (66 : K) * c₁ * c₁)) / ((8 : K) * c₂))]⟩, ⟨3, 0, [(((-c₁)) / (c₂)), (((-(3 : K) * (v₁ : K) * c₁ * c₁ + (3 : K) * c₁ * c₁)) / ((2 : K) * c₂)), (((-(9 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ + (9 : K) * (v₁ : K) * c₁ * c₁ * c₁)) / ((8 : K) * c₂))]⟩⟩
      ⟨⟨3, 1, [(3 : K), (((-(9 : K) * (v₁ : K) * c₁ + (9 : K) * c₁)) / ((4 : K))), ((((27 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ - (357 : K) * (v₁ : K) * c₁ * c₁ + (330 : K) * c₁ * c₁)) / ((32 : K)))]⟩, ⟨3, 1, [(((-(3 : K) * c₁)) / ((2 : K))), ((((3 : K) * (v₁ : K) * c₁ * c₁ - (3 : K) * c₁ * c₁)) / ((8 : K))), (((-(3 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ + (225 : K) * (v₁ : K) * c₁ * c₁ * c₁ - (222 : K) * c₁ * c₁ * c₁)) / ((64 : K)))]⟩, ⟨3, 0, [(((2 : K)) / (c₂)), ((((v₁ : K) * c₁ - (4 : K) * c₁)) / ((2 : K) * c₂)), ((((v₁ : K) * (v₁ : K) * c₁ * c₁ + (21 : K) * (v₁ : K) * c₁ * c₁ - (70 : K) * c₁ * c₁)) / ((16 : K) * c₂))]⟩, ⟨3, 0, [(((-c₁)) / (c₂)), (((-(3 : K) * (v₁ : K) * c₁ * c₁ + (3 : K) * c₁ * c₁)) / ((4 : K) * c₂)), (((-(9 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ - (39 : K) * (v₁ : K) * c₁ * c₁ * c₁ + (48 : K) * c₁ * c₁ * c₁)) / ((32 : K) * c₂))]⟩⟩
      ⟨(-v₁ - 2), 0, (-2 * v₁), (-v₁ + 1)⟩ ⟨v₁, (2 * v₁ + 1), (-2 * v₁ + 1), (-v₁ + 1)⟩ ⟨(-1), 0, (-v₁ + 1), (-v₁ + 1)⟩
      ⟨⟨3, 1, [(((-(2 : K) * c₁)) / (c₂))]⟩,
       ⟨3, 1, [(((-(3 : K) * c₁)) / (c₂)), (0 : K), ((((9 : K) * (v₁ : K) * c₁ * c₁ * c₁ - (9 : K) * c₁ * c₁ * c₁)) / (c₂))]⟩,
       ⟨3, 1, [(((-(3 : K) * c₁)) / (c₂)), (0 : K), ((((33 : K) * (v₁ : K) * c₁ * c₁ * c₁ - (33 : K) * c₁ * c₁ * c₁)) / ((8 : K) * c₂))]⟩,
       ⟨1, 2, [(6 : K)]⟩,
       ⟨1, 1, [(((3 : K)) / (c₂))]⟩,
       ⟨3, 1, [(((-(2 : K) * c₁)) / (c₂ * c₂)), (((-(9 : K) * (v₁ : K) * c₁ * c₁ + (15 : K) * c₁ * c₁)) / ((2 : K) * c₂ * c₂)), (((-(81 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ + (177 : K) * (v₁ : K) * c₁ * c₁ * c₁ - (96 : K) * c₁ * c₁ * c₁)) / ((16 : K) * c₂ * c₂))]⟩,
       ⟨3, 0, [(((-(2 : K) * c₁)) / (c₂ * c₂)), (((-(9 : K) * (v₁ : K) * c₁ * c₁ + (16 : K) * c₁ * c₁)) / ((2 : K) * c₂ * c₂)), (((-(81 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ + (195 : K) * (v₁ : K) * c₁ * c₁ * c₁ - (114 : K) * c₁ * c₁ * c₁)) / ((16 : K) * c₂ * c₂))]⟩,
       ⟨3, 0, [(((c₁ * c₁)) / (c₂ * c₂)), ((((9 : K) * (v₁ : K) * c₁ * c₁ * c₁ - (9 : K) * c₁ * c₁ * c₁)) / ((4 : K) * c₂ * c₂)), ((((81 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ - (69 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ - (12 : K) * c₁ * c₁ * c₁ * c₁)) / ((32 : K) * c₂ * c₂))]⟩,
       ⟨3, 3, [(((-(18 : K) * c₁)) / (c₂)), ((((81 : K) * (v₁ : K) * c₁ * c₁ - (81 : K) * c₁ * c₁)) / ((2 : K) * c₂)), (((-(729 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ + (3555 : K) * (v₁ : K) * c₁ * c₁ * c₁ - (2826 : K) * c₁ * c₁ * c₁)) / ((16 : K) * c₂))]⟩,
       ⟨1, 1, [(((-(3 : K) * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂))]⟩,
       ⟨1, 2, [(((-(6 : K) * c₁ * c₁ * c₁)) / (c₂ * c₂))]⟩,
       ⟨3, 3, [((((9 : K) * c₁ * c₁)) / (c₂)), (((-(81 : K) * (v₁ : K) * c₁ * c₁ * c₁ + (81 : K) * c₁ * c₁ * c₁)) / ((4 : K) * c₂)), ((((729 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ - (3555 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ + (2826 : K) * c₁ * c₁ * c₁ * c₁)) / ((32 : K) * c₂))]⟩,
       ⟨3, 2, [(((-(9 : K) * c₁ * c₁)) / (c₂)), ((((81 : K) * (v₁ : K) * c₁ * c₁ * c₁ - (117 : K) * c₁ * c₁ * c₁)) / ((4 : K) * c₂)), (((-(729 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ + (4203 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ - (3474 : K) * c₁ * c₁ * c₁ * c₁)) / ((32 : K) * c₂))]⟩,
       ⟨3, 3, [(((-(18 : K) * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂)), (0 : K), ((((315 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (315 : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / ((4 : K) * c₂ * c₂ * c₂))]⟩,
       ⟨1, 2, [(-(6 : K) * c₁)]⟩,
       ⟨1, 1, [(((-(3 : K) * c₁)) / (c₂))]⟩,
       ⟨3, -1, [(((-c₂ * c₂)) / ((2 : K) * c₁)), ((((9 : K) * (v₁ : K) * c₂ * c₂ - (13 : K) * c₂ * c₂)) / ((8 : K))), (((-(81 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₂ * c₂ + (327 : K) * (v₁ : K) * c₁ * c₂ * c₂ - (246 : K) * c₁ * c₂ * c₂)) / ((64 : K)))]⟩,
       ⟨3, 0, [(((-c₁)) / ((2 : K)))]⟩,
       ⟨1, 0, [(1 : K)]⟩,
       ⟨3, 0, [(1 : K), (((-c₁)) / ((2 : K))), (((-(3 : K) * c₁ * c₁)) / ((2 : K)))]⟩,
       ⟨3, 0, [(1 : K), (((-(7 : K) * c₁)) / ((4 : K)))]⟩,
       ⟨1, 0, [c₁]⟩,
       ⟨1, 0, [c₂]⟩,
       ⟨1, 0, [(1 : K)]⟩,
       ⟨3, 0, [c₁, (-(v₁ : K) * c₁ * c₁), ((((2 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ - (13 : K) * (v₁ : K) * c₁ * c₁ * c₁)) / ((4 : K)))]⟩,
       ⟨3, 0, [c₂, (((-(3 : K) * (v₁ : K) * c₁ * c₂ + c₁ * c₂)) / ((2 : K))), ((((9 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₂ - (45 : K) * (v₁ : K) * c₁ * c₁ * c₂ + (14 : K) * c₁ * c₁ * c₂)) / ((8 : K)))]⟩,
       ⟨1, 0, [(1 : K)]⟩,
       ⟨3, 0, [c₁, (((-(7 : K) * (v₁ : K) * c₁ * c₁)) / ((2 : K))), ((((98 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ - (49 : K) * (v₁ : K) * c₁ * c₁ * c₁)) / ((16 : K)))]⟩,
       ⟨3, 0, [c₂, (((-(21 : K) * (v₁ : K) * c₁ * c₂ + (7 : K) * c₁ * c₂)) / ((4 : K))), ((((441 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₂ - (441 : K) * (v₁ : K) * c₁ * c₁ * c₂ + (98 : K) * c₁ * c₁ * c₂)) / ((32 : K)))]⟩,
       ⟨1, 0, [(1 : K)]⟩,
       ⟨1, 1, [((((3 : K) * c₁)) / (c₂))]⟩,
       ⟨1, 1, [(3 : K)]⟩,
       ⟨1, 2, [((((9 : K) * c₁)) / (c₂))]⟩,
       ⟨3, 1, [(((-(2 : K) * c₁ * c₁)) / (c₂ * c₂)), (((-(5 : K) * (v₁ : K) * c₁ * c₁ * c₁ + (15 : K) * c₁ * c₁ * c₁)) / ((2 : K) * c₂ * c₂)), (((-(25 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ + (161 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ - (96 : K) * c₁ * c₁ * c₁ * c₁)) / ((16 : K) * c₂ * c₂))]⟩,
       ⟨3, 1, [(((-(2 : K) * c₁)) / (c₂)), (((-(3 : K) * (v₁ : K) * c₁ * c₁ + (13 : K) * c₁ * c₁)) / ((2 : K) * c₂)), (((-(9 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ + (141 : K) * (v₁ : K) * c₁ * c₁ * c₁ - (92 : K) * c₁ * c₁ * c₁)) / ((16 : K) * c₂))]⟩,
       ⟨1, 0, [(((c₁ * c₁)) / (c₂ * c₂))]⟩,
       ⟨3, 0, [(((-(2 : K) * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂)), ((((3 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ + (18 : K) * c₁ * c₁ * c₁ * c₁)) / ((2 : K) * c₂ * c₂ * c₂)), (((-(9 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (147 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (138 : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / ((16 : K) * c₂ * c₂ * c₂))]⟩,
       ⟨3, 0, [(((-(2 : K) * c₁ * c₁)) / (c₂ * c₂)), ((((5 : K) * (v₁ : K) * c₁ * c₁ * c₁ + (16 : K) * c₁ * c₁ * c₁)) / ((2 : K) * c₂ * c₂)), (((-(25 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ - (155 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ - (114 : K) * c₁ * c₁ * c₁ * c₁)) / ((16 : K) * c₂ * c₂))]⟩,
       ⟨1, 3, [((((v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 1, [(((-(6 : K) * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 4, [(((-(3 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (3 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 2, [((((18 : K) * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 1, [(((-(6 : K) * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂))]⟩,
       ⟨1, 1, [(((-(6 : K) * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂))]⟩,
       ⟨1, 3, [(((-(v₁ : K) * c₁ * c₁ * c₁ + c₁ * c₁ * c₁)) / ((2 : K) * c₂))]⟩,
       ⟨1, 1, [(3 : K)]⟩,
       ⟨1, 0, [(((-c₂)) / (c₁))]⟩,
       ⟨1, -3, [(((-(2 : K) * c₂)) / (((v₁ : K) - (1 : K)) * c₁ * c₁ * c₁))]⟩,
       ⟨1, -1, [(((1 : K)) / ((3 : K)))]⟩,
       ⟨1, 0, [(((-c₁)) / (c₂))]⟩,
       ⟨⟨1, -1, [(((-(12 : K) * c₂)) / (((v₁ : K) - (1 : K)) * c₁ * c₁ * c₁))]⟩, ⟨1, 1, [(-(2 : K) * c₁)]⟩, ⟨1, -2, [(((-(6 : K))) / (((v₁ : K) - (1 : K)) * c₁ * c₁ * c₁))]⟩, ⟨1, 0, [(((-c₁)) / (c₂))]⟩⟩,
       ⟨⟨1, 3, [(((-(v₁ : K) * c₁ * c₁ * c₁ + c₁ * c₁ * c₁)) / ((2 : K) * c₂))]⟩, ⟨1, 2, [(((-(v₁ : K) * c₁ * c₁ * c₁ + c₁ * c₁ * c₁)) / ((4 : K)))]⟩, ⟨1, 1, [(((-(2 : K) * c₁)) / (c₂ * c₂))]⟩, ⟨1, 0, [(((-c₁)) / (c₂))]⟩⟩,
       ⟨⟨1, 1, [(3 : K)]⟩, ⟨1, 1, [(((-(3 : K) * c₁)) / ((2 : K)))]⟩, ⟨1, 0, [(((2 : K)) / (c₂))]⟩, ⟨1, 0, [(((-c₁)) / (c₂))]⟩⟩⟩ := by
  dsimp (config := { zeta := true, beta := true, iota := true, proj := true }) only [B1StepStgCond]
  try generalize h__d1 : ((v₁ : K) - (1 : K)) = d__1 at *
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
      ⟨by b1_om, by b1_om, by b1_om, by b1_zto, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hv_nz1) hc1) hc1) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2) hc2))⟩, by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp⟩,
     ⟨⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (6 : K) ≠ 0)) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (6 : K) ≠ 0)) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (6 : K) ≠ 0)) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-1 : K) ≠ 0)) hv_nz1) hc1) hc1) hc1) (mul_ne_zero ((by norm_num : (2 : K) ≠ 0)) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (by norm_num : (3 : K) ≠ 0), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero ((by norm_num : (-1 : K) ≠ 0)) hc2) (hc1)), by b1_om, by b1_om, by b1_eq⟩,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp⟩⟩

set_option linter.unusedVariables false in
set_option maxHeartbeats 2400000 in
private theorem c3a_eq32_R0_cond {K : Type u} [Field K] [CharZero K]
    (v₁ v₂ v₃ : ℤ) {c₁ c₂ : K}
    (hc1 : c₁ ≠ 0) (hc2 : c₂ ≠ 0)
    (hv1 : v₁ ≤ -1)
    (hv3 : v₃ = 0)
    (hv_nz1 : ((v₁ : K) - (1 : K)) ≠ 0) :
    B1StepStgCond ⟨.XE (.TL), .XR, .XE (.TL), .XL, .XL, .XE (.TR), .XL, .XL, .XR, .XR, .XE (.TE 2), .XR, .XR, .XR, .XR, .XL⟩ (2 * v₁) (3 * v₁ - 1) (0) (c₁) c₂
      ⟨(-1), 0, (-v₁ + 1), (-v₁ + 1)⟩ ⟨(-1), 0, (-v₁ + 1), (-v₁ + 1)⟩ ⟨(-1), 0, (-v₁ + 1), (-v₁ + 1)⟩
      ⟨⟨7, 1, [(2 : K)]⟩, ⟨7, 1, [(-(2 : K) * c₁)]⟩, ⟨7, 0, [(((1 : K)) / (c₂))]⟩, ⟨7, 0, [(((-c₁)) / (c₂))]⟩⟩
      ⟨⟨7, 1, [(3 : K)]⟩, ⟨5, 1, [(-(3 : K) * c₁)]⟩, ⟨7, 0, [(((1 : K)) / (c₂))]⟩, ⟨5, 0, [(((-c₁)) / (c₂))]⟩⟩
      ⟨⟨7, 1, [(3 : K)]⟩, ⟨5, 1, [(((-(3 : K) * c₁)) / ((2 : K)))]⟩, ⟨7, 0, [(((2 : K)) / (c₂))]⟩, ⟨5, 0, [(((-c₁)) / (c₂))]⟩⟩
      ⟨(-v₁ - 2), 0, (-2 * v₁), (-v₁ + 1)⟩ ⟨v₁, (2 * v₁ + 1), (-2 * v₁ + 1), (-v₁ + 1)⟩ ⟨(-1), 0, (-v₁ + 1), (-v₁ + 1)⟩
      ⟨⟨5, 1, [(((-(2 : K) * c₁)) / (c₂))]⟩,
       ⟨5, 1, [(((-(3 : K) * c₁)) / (c₂))]⟩,
       ⟨5, 1, [(((-(3 : K) * c₁)) / (c₂))]⟩,
       ⟨5, 2, [(6 : K)]⟩,
       ⟨5, 1, [(((3 : K)) / (c₂)), (((-(3 : K) * c₁)) / (c₂))]⟩,
       ⟨5, 1, [(((-(2 : K) * c₁)) / (c₂ * c₂))]⟩,
       ⟨5, 0, [(((-(2 : K) * c₁)) / (c₂ * c₂)), ((((2 : K) * c₁ * c₁)) / (c₂ * c₂))]⟩,
       ⟨5, 0, [(((c₁ * c₁)) / (c₂ * c₂))]⟩,
       ⟨5, 3, [(((-(18 : K) * c₁)) / (c₂))]⟩,
       ⟨5, 1, [(((-(3 : K) * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂))]⟩,
       ⟨5, 2, [(((-(6 : K) * c₁ * c₁ * c₁)) / (c₂ * c₂))]⟩,
       ⟨5, 3, [((((9 : K) * c₁ * c₁)) / (c₂))]⟩,
       ⟨5, 2, [(((-(9 : K) * c₁ * c₁)) / (c₂)), (((-(9 : K) * c₁ * c₁ * c₁)) / (c₂))]⟩,
       ⟨5, 3, [(((-(18 : K) * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂))]⟩,
       ⟨5, 2, [(-(6 : K) * c₁)]⟩,
       ⟨5, 1, [(((-(3 : K) * c₁)) / (c₂))]⟩,
       ⟨5, -1, [(((-c₂ * c₂)) / ((2 : K) * c₁)), (((-c₂ * c₂)) / ((2 : K)))]⟩,
       ⟨5, 0, [(((-c₁)) / ((2 : K)))]⟩,
       ⟨5, 0, [(1 : K), (-c₁)]⟩,
       ⟨5, 0, [(1 : K), c₁]⟩,
       ⟨5, 0, [(1 : K), (-c₁)]⟩,
       ⟨5, 0, [c₁, (-(2 : K) * (v₁ : K) * c₁ * c₁), ((2 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ - (v₁ : K) * c₁ * c₁ * c₁), (((-(4 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ + (6 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ - (2 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁)) / ((3 : K))), ((((4 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (12 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (11 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (3 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / ((6 : K)))]⟩,
       ⟨5, 0, [c₂, (-(3 : K) * (v₁ : K) * c₁ * c₂ + c₁ * c₂), ((((9 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₂ - (9 : K) * (v₁ : K) * c₁ * c₁ * c₂ + (2 : K) * c₁ * c₁ * c₂)) / ((2 : K))), (((-(9 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₂ + (18 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₂ - (11 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₂ + (2 : K) * c₁ * c₁ * c₁ * c₂)) / ((2 : K))), ((((27 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₂ - (90 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₂ + (105 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₂ - (50 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₂ + (8 : K) * c₁ * c₁ * c₁ * c₁ * c₂)) / ((8 : K)))]⟩,
       ⟨1, 0, [(1 : K)]⟩,
       ⟨5, 0, [c₁, ((2 : K) * (v₁ : K) * c₁ * c₁), ((2 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ - (v₁ : K) * c₁ * c₁ * c₁), ((((4 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ - (6 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ + (2 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁)) / ((3 : K))), ((((4 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (12 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (11 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (3 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / ((6 : K)))]⟩,
       ⟨5, 0, [c₂, ((3 : K) * (v₁ : K) * c₁ * c₂ - c₁ * c₂), ((((9 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₂ - (9 : K) * (v₁ : K) * c₁ * c₁ * c₂ + (2 : K) * c₁ * c₁ * c₂)) / ((2 : K))), ((((9 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₂ - (18 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₂ + (11 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₂ - (2 : K) * c₁ * c₁ * c₁ * c₂)) / ((2 : K))), ((((27 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₂ - (90 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₂ + (105 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₂ - (50 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₂ + (8 : K) * c₁ * c₁ * c₁ * c₁ * c₂)) / ((8 : K)))]⟩,
       ⟨5, 0, [(1 : K)]⟩,
       ⟨5, 0, [c₁, (-(2 : K) * (v₁ : K) * c₁ * c₁), ((2 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ - (v₁ : K) * c₁ * c₁ * c₁), (((-(4 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ + (6 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ - (2 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁)) / ((3 : K))), ((((4 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (12 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (11 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (3 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / ((6 : K)))]⟩,
       ⟨5, 0, [c₂, (-(3 : K) * (v₁ : K) * c₁ * c₂ + c₁ * c₂), ((((9 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₂ - (9 : K) * (v₁ : K) * c₁ * c₁ * c₂ + (2 : K) * c₁ * c₁ * c₂)) / ((2 : K))), (((-(9 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₂ + (18 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₂ - (11 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₂ + (2 : K) * c₁ * c₁ * c₁ * c₂)) / ((2 : K))), ((((27 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₂ - (90 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₂ + (105 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₂ - (50 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₂ + (8 : K) * c₁ * c₁ * c₁ * c₁ * c₂)) / ((8 : K)))]⟩,
       ⟨1, 0, [(1 : K)]⟩,
       ⟨5, 1, [((((3 : K) * c₁)) / (c₂)), (((-(6 : K) * (v₁ : K) * c₁ * c₁ - (3 : K) * c₁ * c₁)) / (c₂)), ((((6 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ + (3 : K) * (v₁ : K) * c₁ * c₁ * c₁)) / (c₂)), (((-(4 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ + (v₁ : K) * c₁ * c₁ * c₁ * c₁)) / (c₂)), ((((4 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (4 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / ((2 : K) * c₂))]⟩,
       ⟨5, 1, [(3 : K), (-(9 : K) * (v₁ : K) * c₁), ((((27 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ - (9 : K) * (v₁ : K) * c₁ * c₁)) / ((2 : K))), (((-(27 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ + (27 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ - (6 : K) * (v₁ : K) * c₁ * c₁ * c₁)) / ((2 : K))), ((((81 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ - (162 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ + (99 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ - (18 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁)) / ((8 : K)))]⟩,
       ⟨5, 2, [((((9 : K) * c₁)) / (c₂)), (((-(27 : K) * (v₁ : K) * c₁ * c₁)) / (c₂)), ((((81 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ - (27 : K) * (v₁ : K) * c₁ * c₁ * c₁)) / ((2 : K) * c₂)), (((-(81 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ + (81 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ - (18 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁)) / ((2 : K) * c₂)), ((((243 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (486 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (297 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (54 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / ((8 : K) * c₂))]⟩,
       ⟨5, 1, [(((-(2 : K) * c₁ * c₁)) / (c₂ * c₂)), (((-(4 : K) * (v₁ : K) * c₁ * c₁ * c₁)) / (c₂ * c₂)), (((-(4 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ + (2 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂)), (((-(8 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (12 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (4 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / ((3 : K) * c₂ * c₂)), (((-(4 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (12 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (11 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (3 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / ((3 : K) * c₂ * c₂))]⟩,
       ⟨5, 1, [(((-(2 : K) * c₁)) / (c₂)), (((-(6 : K) * (v₁ : K) * c₁ * c₁ + (2 : K) * c₁ * c₁)) / (c₂)), (((-(9 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ + (9 : K) * (v₁ : K) * c₁ * c₁ * c₁ - (2 : K) * c₁ * c₁ * c₁)) / (c₂)), (((-(9 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ + (18 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ - (11 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ + (2 : K) * c₁ * c₁ * c₁ * c₁)) / (c₂)), (((-(27 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (90 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (105 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (50 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (8 : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / ((4 : K) * c₂))]⟩,
       ⟨1, 0, [(((c₁ * c₁)) / (c₂ * c₂))]⟩,
       ⟨5, 0, [(((-(2 : K) * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂)), ((((6 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂)), (((-(9 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (3 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂)), ((((9 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (9 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (2 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂)), (((-(27 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (54 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (33 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (6 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / ((4 : K) * c₂ * c₂ * c₂))]⟩,
       ⟨5, 0, [(((-(2 : K) * c₁ * c₁)) / (c₂ * c₂)), ((((4 : K) * (v₁ : K) * c₁ * c₁ * c₁ + (2 : K) * c₁ * c₁ * c₁)) / (c₂ * c₂)), (((-(4 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ - (2 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂)), ((((8 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (2 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / ((3 : K) * c₂ * c₂)), (((-(4 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (4 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / ((3 : K) * c₂ * c₂))]⟩,
       ⟨3, 3, [((((4 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (4 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂ * c₂)), (((-(4 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (4 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂ * c₂)), (((-(10 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (14 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (4 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨5, 1, [(((-(6 : K) * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂ * c₂)), ((((30 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (6 : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂ * c₂)), (((-(75 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (15 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂ * c₂)), ((((125 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (5 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂ * c₂)), (((-(625 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (250 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (25 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (10 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / ((4 : K) * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨3, 4, [(((-(12 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (12 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂ * c₂ * c₂)), ((((24 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (24 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂ * c₂ * c₂)), (((-(24 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (18 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (18 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (24 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨5, 2, [((((18 : K) * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂ * c₂)), (((-(108 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂ * c₂)), ((((324 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (54 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂ * c₂)), (((-(648 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (324 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (36 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂ * c₂)), ((((972 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (972 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (297 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (27 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨5, 1, [(((-(6 : K) * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂)), ((((24 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ + (12 : K) * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂)), (((-(48 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (36 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (6 : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂)), ((((64 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (48 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (8 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂)), (((-(64 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (32 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (4 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (2 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂))]⟩,
       ⟨5, 1, [(((-(6 : K) * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂)), ((((24 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ + (12 : K) * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂)), (((-(48 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (36 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (6 : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂)), ((((64 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (48 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (8 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂)), (((-(64 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (32 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (4 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (2 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂))]⟩,
       ⟨3, 3, [(((-(2 : K) * (v₁ : K) * c₁ * c₁ * c₁ + (2 : K) * c₁ * c₁ * c₁)) / (c₂)), (((-(6 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ + (8 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ - (2 : K) * c₁ * c₁ * c₁ * c₁)) / (c₂)), (((-(9 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (17 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (10 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (2 : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / (c₂))]⟩,
       ⟨5, 1, [(3 : K), (-(3 : K) * (v₁ : K) * c₁ + (3 : K) * c₁), ((((3 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ - (9 : K) * (v₁ : K) * c₁ * c₁ + (6 : K) * c₁ * c₁)) / ((2 : K))), (((-(v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ + (6 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ - (11 : K) * (v₁ : K) * c₁ * c₁ * c₁ + (6 : K) * c₁ * c₁ * c₁)) / ((2 : K))), ((((v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ - (10 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ + (35 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ - (50 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ + (24 : K) * c₁ * c₁ * c₁ * c₁)) / ((8 : K)))]⟩,
       ⟨5, 0, [(((-c₂)) / (c₁)), (-(v₁ : K) * c₂ + c₂), (((-(v₁ : K) * (v₁ : K) * c₁ * c₂ + (v₁ : K) * c₁ * c₂)) / ((2 : K))), (((-(v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₂ + (v₁ : K) * c₁ * c₁ * c₂)) / ((6 : K))), (((-(v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₂ - (2 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₂ + (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₂ + (2 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₂)) / ((24 : K)))]⟩,
       ⟨3, -3, [(((-c₂)) / ((2 : K) * ((v₁ : K) - (1 : K)) * c₁ * c₁ * c₁)), ((((3 : K) * (v₁ : K) * c₂ - c₂)) / ((2 : K) * ((v₁ : K) - (1 : K)) * c₁ * c₁)), (((-(9 : K) * (v₁ : K) * (v₁ : K) * c₂ + (4 : K) * (v₁ : K) * c₂)) / ((4 : K) * ((v₁ : K) - (1 : K)) * c₁))]⟩,
       ⟨3, -1, [(((1 : K)) / ((3 : K))), ((((v₁ : K) * c₁ - c₁)) / ((3 : K))), ((((v₁ : K) * (v₁ : K) * c₁ * c₁ - (v₁ : K) * c₁ * c₁)) / ((6 : K)))]⟩,
       ⟨3, 0, [(((-c₁)) / (c₂)), ((((v₁ : K) * c₁ * c₁ - c₁ * c₁)) / (c₂)), (((-(v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ + (3 : K) * (v₁ : K) * c₁ * c₁ * c₁ - (2 : K) * c₁ * c₁ * c₁)) / ((2 : K) * c₂))]⟩,
       ⟨⟨3, -1, [(((-(3 : K) * c₂)) / (((v₁ : K) - (1 : K)) * c₁ * c₁ * c₁)), ((((9 : K) * (v₁ : K) * c₂ - (3 : K) * c₂)) / (((v₁ : K) - (1 : K)) * c₁ * c₁)), (((-(27 : K) * (v₁ : K) * (v₁ : K) * c₂ + (12 : K) * (v₁ : K) * c₂)) / ((2 : K) * ((v₁ : K) - (1 : K)) * c₁))]⟩, ⟨3, 1, [(-(2 : K) * c₁), (-(2 : K) * (v₁ : K) * c₁ * c₁ + (2 : K) * c₁ * c₁), (-(v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ + (v₁ : K) * c₁ * c₁ * c₁)]⟩, ⟨3, -2, [(((-(3 : K))) / ((2 : K) * ((v₁ : K) - (1 : K)) * c₁ * c₁ * c₁)), ((((9 : K) * (v₁ : K))) / ((2 : K) * ((v₁ : K) - (1 : K)) * c₁ * c₁)), (((-(27 : K) * (v₁ : K) * (v₁ : K) - (6 : K) * (v₁ : K) + (6 : K))) / ((4 : K) * ((v₁ : K) - (1 : K)) * c₁))]⟩, ⟨3, 0, [(((-c₁)) / (c₂)), (((-(v₁ : K) * c₁ * c₁ + c₁ * c₁)) / (c₂)), (((-(v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ + (v₁ : K) * c₁ * c₁ * c₁)) / ((2 : K) * c₂))]⟩⟩,
       ⟨⟨3, 3, [(((-(2 : K) * (v₁ : K) * c₁ * c₁ * c₁ + (2 : K) * c₁ * c₁ * c₁)) / (c₂)), (((-(6 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ + (8 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ - (2 : K) * c₁ * c₁ * c₁ * c₁)) / (c₂)), (((-(9 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (17 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (10 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (2 : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / (c₂))]⟩, ⟨3, 2, [(-(v₁ : K) * c₁ * c₁ * c₁ + c₁ * c₁ * c₁), (-(2 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ + (v₁ : K) * c₁ * c₁ * c₁ * c₁ + c₁ * c₁ * c₁ * c₁), (((-(4 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (3 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (2 : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / ((2 : K)))]⟩, ⟨3, 1, [(((-(2 : K) * c₁)) / (c₂ * c₂))]⟩, ⟨3, 0, [(((-c₁)) / (c₂)), ((((v₁ : K) * c₁ * c₁ - c₁ * c₁)) / (c₂)), (((-(v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ + (3 : K) * (v₁ : K) * c₁ * c₁ * c₁ - (2 : K) * c₁ * c₁ * c₁)) / ((2 : K) * c₂))]⟩⟩,
       ⟨⟨5, 1, [(3 : K), (-(3 : K) * (v₁ : K) * c₁ + (3 : K) * c₁), ((((3 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ - (9 : K) * (v₁ : K) * c₁ * c₁ + (6 : K) * c₁ * c₁)) / ((2 : K))), (((-(v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ + (6 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ - (11 : K) * (v₁ : K) * c₁ * c₁ * c₁ + (6 : K) * c₁ * c₁ * c₁)) / ((2 : K))), ((((v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ - (10 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ + (35 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ - (50 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ + (24 : K) * c₁ * c₁ * c₁ * c₁)) / ((8 : K)))]⟩, ⟨5, 1, [(((-(3 : K) * c₁)) / ((2 : K))), ((((3 : K) * (v₁ : K) * c₁ * c₁ - (3 : K) * c₁ * c₁)) / ((2 : K))), (((-(3 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ + (9 : K) * (v₁ : K) * c₁ * c₁ * c₁ - (6 : K) * c₁ * c₁ * c₁)) / ((4 : K))), ((((v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ - (6 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ + (11 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ - (6 : K) * c₁ * c₁ * c₁ * c₁)) / ((4 : K))), (((-(v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (10 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (35 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (50 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (24 : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / ((16 : K)))]⟩, ⟨5, 0, [(((2 : K)) / (c₂)), ((((2 : K) * (v₁ : K) * c₁ - (4 : K) * c₁)) / (c₂)), ((((v₁ : K) * (v₁ : K) * c₁ * c₁ - (3 : K) * (v₁ : K) * c₁ * c₁ + (2 : K) * c₁ * c₁)) / (c₂)), ((((v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ - (3 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ + (2 : K) * (v₁ : K) * c₁ * c₁ * c₁)) / ((3 : K) * c₂)), ((((v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ - (2 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ - (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ + (2 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁)) / ((12 : K) * c₂))]⟩, ⟨5, 0, [(((-c₁)) / (c₂)), (((-(v₁ : K) * c₁ * c₁ + c₁ * c₁)) / (c₂)), (((-(v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ + (v₁ : K) * c₁ * c₁ * c₁)) / ((2 : K) * c₂)), (((-(v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ + (v₁ : K) * c₁ * c₁ * c₁ * c₁)) / ((6 : K) * c₂)), (((-(v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (2 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (2 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / ((24 : K) * c₂))]⟩⟩⟩ := by
  dsimp (config := { zeta := true, beta := true, iota := true, proj := true }) only [B1StepStgCond]
  try generalize h__d1 : ((v₁ : K) - (1 : K)) = d__1 at *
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
      ⟨by b1_om, by b1_om, by b1_om, by b1_zto, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (4 : K) ≠ 0)) hv_nz1) hc1) hc1) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2) hc2))⟩, by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp⟩,
     ⟨⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (6 : K) ≠ 0)) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (6 : K) ≠ 0)) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (6 : K) ≠ 0)) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-2 : K) ≠ 0)) hv_nz1) hc1) hc1) hc1) (hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (by norm_num : (3 : K) ≠ 0), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero ((by norm_num : (-1 : K) ≠ 0)) hc2) (hc1)), by b1_om, by b1_om, by b1_eq⟩,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp⟩⟩

set_option linter.unusedVariables false in
set_option maxHeartbeats 2400000 in
private theorem c3a_eq32_R1_cond {K : Type u} [Field K] [CharZero K]
    (v₁ v₂ v₃ : ℤ) {c₁ c₂ : K}
    (hc1 : c₁ ≠ 0) (hc2 : c₂ ≠ 0)
    (hv1 : v₁ ≤ -1)
    (hv3 : v₃ = 0)
    (hv_nz1 : ((v₁ : K) - (1 : K)) ≠ 0) :
    B1StepStgCond ⟨.XE (.TL), .XR, .XE (.TL), .XL, .XL, .XE (.TR), .XL, .XL, .XR, .XR, .XE (.TE 2), .XR, .XR, .XR, .XR, .XL⟩ (2 * v₁) (3 * v₁ - 1) (0) (c₁) c₂
      ⟨(-1), 0, (-v₁ + 1), (-v₁ + 1)⟩ ⟨(-1), 0, (-v₁ + 1), (-v₁ + 1)⟩ ⟨(-1), 0, (-v₁ + 1), (-v₁ + 1)⟩
      ⟨⟨7, 1, [(1 : K)]⟩, ⟨7, 1, [(((-c₁)) / ((2 : K)))]⟩, ⟨7, 0, [(((2 : K)) / (c₂))]⟩, ⟨7, 0, [(((-c₁)) / (c₂))]⟩⟩
      ⟨⟨7, 1, [(1 : K)]⟩, ⟨5, 1, [(((-c₁)) / ((3 : K)))]⟩, ⟨7, 0, [(((3 : K)) / (c₂))]⟩, ⟨5, 0, [(((-c₁)) / (c₂))]⟩⟩
      ⟨⟨5, 1, [(3 : K), (-(3 : K) * (v₁ : K) * c₁ + (3 : K) * c₁), ((((3 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ - (9 : K) * (v₁ : K) * c₁ * c₁ + (6 : K) * c₁ * c₁)) / ((2 : K))), (((-(v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ + (6 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ - (11 : K) * (v₁ : K) * c₁ * c₁ * c₁ + (6 : K) * c₁ * c₁ * c₁)) / ((2 : K))), ((((v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ - (10 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ + (35 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ - (50 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ + (24 : K) * c₁ * c₁ * c₁ * c₁)) / ((8 : K)))]⟩, ⟨5, 1, [(((-(3 : K) * c₁)) / ((2 : K))), ((((3 : K) * (v₁ : K) * c₁ * c₁ - (3 : K) * c₁ * c₁)) / ((2 : K))), (((-(3 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ + (9 : K) * (v₁ : K) * c₁ * c₁ * c₁ - (6 : K) * c₁ * c₁ * c₁)) / ((4 : K))), ((((v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ - (6 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ + (11 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ - (6 : K) * c₁ * c₁ * c₁ * c₁)) / ((4 : K))), (((-(v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (10 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (35 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (50 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (24 : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / ((16 : K)))]⟩, ⟨5, 0, [(((2 : K)) / (c₂)), ((((2 : K) * (v₁ : K) * c₁ - (4 : K) * c₁)) / (c₂)), ((((v₁ : K) * (v₁ : K) * c₁ * c₁ - (3 : K) * (v₁ : K) * c₁ * c₁ + (2 : K) * c₁ * c₁)) / (c₂)), ((((v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ - (3 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ + (2 : K) * (v₁ : K) * c₁ * c₁ * c₁)) / ((3 : K) * c₂)), ((((v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ - (2 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ - (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ + (2 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁)) / ((12 : K) * c₂))]⟩, ⟨5, 0, [(((-c₁)) / (c₂)), (((-(v₁ : K) * c₁ * c₁ + c₁ * c₁)) / (c₂)), (((-(v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ + (v₁ : K) * c₁ * c₁ * c₁)) / ((2 : K) * c₂)), (((-(v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ + (v₁ : K) * c₁ * c₁ * c₁ * c₁)) / ((6 : K) * c₂)), (((-(v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (2 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (2 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / ((24 : K) * c₂))]⟩⟩
      ⟨(-v₁ - 2), 0, (-2 * v₁), (-v₁ + 1)⟩ ⟨v₁, (2 * v₁ + 1), (-2 * v₁ + 1), (-v₁ + 1)⟩ ⟨(-1), 0, (-v₁ + 1), (-v₁ + 1)⟩
      ⟨⟨5, 1, [(((-c₁)) / (c₂))]⟩,
       ⟨5, 1, [(((-c₁)) / (c₂))]⟩,
       ⟨5, 1, [(((-(3 : K) * c₁)) / (c₂))]⟩,
       ⟨3, 2, [(1 : K)]⟩,
       ⟨3, 1, [(((6 : K)) / (c₂)), (((-(12 : K) * (v₁ : K) * c₁ + (3 : K) * c₁)) / ((2 : K) * c₂)), ((((6 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ - (9 : K) * (v₁ : K) * c₁ * c₁ + (3 : K) * c₁ * c₁)) / ((2 : K) * c₂))]⟩,
       ⟨5, 1, [(((-(3 : K) * c₁)) / (c₂ * c₂)), (((-(3 : K) * (v₁ : K) * c₁ * c₁ + (3 : K) * c₁ * c₁)) / (c₂ * c₂)), (((-(3 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ + (3 : K) * (v₁ : K) * c₁ * c₁ * c₁)) / ((2 : K) * c₂ * c₂)), (((-(v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ + (v₁ : K) * c₁ * c₁ * c₁ * c₁)) / ((2 : K) * c₂ * c₂)), (((-(v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (2 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (2 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / ((8 : K) * c₂ * c₂))]⟩,
       ⟨5, 0, [(((-(2 : K) * c₁)) / (c₂ * c₂)), (((-(4 : K) * (v₁ : K) * c₁ * c₁ + (11 : K) * c₁ * c₁)) / ((2 : K) * c₂ * c₂)), (((-(2 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ + (9 : K) * (v₁ : K) * c₁ * c₁ * c₁ - (7 : K) * c₁ * c₁ * c₁)) / ((2 : K) * c₂ * c₂)), (((-(4 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ + (21 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ - (17 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁)) / ((12 : K) * c₂ * c₂)), (((-(v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (5 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (5 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / ((12 : K) * c₂ * c₂))]⟩,
       ⟨5, 0, [(((c₁ * c₁)) / (c₂ * c₂)), ((((v₁ : K) * c₁ * c₁ * c₁ - c₁ * c₁ * c₁)) / (c₂ * c₂)), ((((v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ - (v₁ : K) * c₁ * c₁ * c₁ * c₁)) / ((2 : K) * c₂ * c₂)), ((((v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / ((6 : K) * c₂ * c₂)), ((((v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (2 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (2 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / ((24 : K) * c₂ * c₂))]⟩,
       ⟨5, 3, [(((-(3 : K) * c₁)) / (c₂)), ((((3 : K) * (v₁ : K) * c₁ * c₁ - (3 : K) * c₁ * c₁)) / (c₂)), (((-(3 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ + (9 : K) * (v₁ : K) * c₁ * c₁ * c₁ - (6 : K) * c₁ * c₁ * c₁)) / ((2 : K) * c₂)), ((((v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ - (6 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ + (11 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ - (6 : K) * c₁ * c₁ * c₁ * c₁)) / ((2 : K) * c₂)), (((-(v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (10 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (35 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (50 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (24 : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / ((8 : K) * c₂))]⟩,
       ⟨3, 1, [(((-(3 : K) * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂))]⟩,
       ⟨3, 2, [(((-c₁ * c₁ * c₁)) / ((2 : K) * c₂ * c₂)), (((-(v₁ : K) * c₁ * c₁ * c₁ * c₁ + c₁ * c₁ * c₁ * c₁)) / ((2 : K) * c₂ * c₂)), (((-(v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / ((4 : K) * c₂ * c₂))]⟩,
       ⟨5, 3, [((((3 : K) * c₁ * c₁)) / ((2 : K) * c₂)), (((-(3 : K) * (v₁ : K) * c₁ * c₁ * c₁ + (3 : K) * c₁ * c₁ * c₁)) / ((2 : K) * c₂)), ((((3 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ - (9 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ + (6 : K) * c₁ * c₁ * c₁ * c₁)) / ((4 : K) * c₂)), (((-(v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (6 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (11 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (6 : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / ((4 : K) * c₂)), ((((v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (10 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (35 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (50 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (24 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / ((16 : K) * c₂))]⟩,
       ⟨5, 2, [(((-c₁ * c₁)) / (c₂)), ((((4 : K) * (v₁ : K) * c₁ * c₁ * c₁ - (7 : K) * c₁ * c₁ * c₁)) / ((4 : K) * c₂)), (((-(2 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ + (9 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ - (7 : K) * c₁ * c₁ * c₁ * c₁)) / ((4 : K) * c₂)), ((((4 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (33 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (71 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (42 : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / ((24 : K) * c₂)), (((-(v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (13 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (53 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (83 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (42 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / ((24 : K) * c₂))]⟩,
       ⟨5, 3, [(((-(3 : K) * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂))]⟩,
       ⟨3, 2, [(((-c₁)) / ((2 : K)))]⟩,
       ⟨3, 1, [(((-(3 : K) * c₁)) / (c₂)), ((((3 : K) * (v₁ : K) * c₁ * c₁ - (3 : K) * c₁ * c₁)) / (c₂)), (((-(3 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ + (9 : K) * (v₁ : K) * c₁ * c₁ * c₁ - (6 : K) * c₁ * c₁ * c₁)) / ((2 : K) * c₂))]⟩,
       ⟨5, -1, [(((-c₂ * c₂)) / ((3 : K) * c₁)), ((((4 : K) * (v₁ : K) * c₂ * c₂ - (7 : K) * c₂ * c₂)) / ((12 : K))), (((-(2 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₂ * c₂ + (9 : K) * (v₁ : K) * c₁ * c₂ * c₂ - (7 : K) * c₁ * c₂ * c₂)) / ((12 : K))), ((((4 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₂ * c₂ - (33 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₂ * c₂ + (71 : K) * (v₁ : K) * c₁ * c₁ * c₂ * c₂ - (42 : K) * c₁ * c₁ * c₂ * c₂)) / ((72 : K))), (((-(v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₂ * c₂ + (13 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₂ * c₂ - (53 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₂ * c₂ + (83 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₂ * c₂ - (42 : K) * c₁ * c₁ * c₁ * c₂ * c₂)) / ((72 : K)))]⟩,
       ⟨5, 0, [(((-c₁)) / ((2 : K)))]⟩,
       ⟨3, 0, [(1 : K), (((-(3 : K) * c₁)) / ((4 : K)))]⟩,
       ⟨5, 0, [(1 : K), ((((3 : K) * c₁)) / ((4 : K)))]⟩,
       ⟨5, 0, [(1 : K), (((-(7 : K) * c₁)) / ((4 : K)))]⟩,
       ⟨3, 0, [c₁, (((-(3 : K) * (v₁ : K) * c₁ * c₁)) / ((2 : K))), ((((18 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ - (9 : K) * (v₁ : K) * c₁ * c₁ * c₁)) / ((16 : K)))]⟩,
       ⟨3, 0, [c₂, (((-(9 : K) * (v₁ : K) * c₁ * c₂ + (3 : K) * c₁ * c₂)) / ((4 : K))), ((((81 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₂ - (81 : K) * (v₁ : K) * c₁ * c₁ * c₂ + (18 : K) * c₁ * c₁ * c₂)) / ((32 : K)))]⟩,
       ⟨1, 0, [(1 : K)]⟩,
       ⟨5, 0, [c₁, ((((3 : K) * (v₁ : K) * c₁ * c₁)) / ((2 : K))), ((((18 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ - (9 : K) * (v₁ : K) * c₁ * c₁ * c₁)) / ((16 : K))), ((((18 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ - (27 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ + (9 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁)) / ((32 : K))), ((((108 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (324 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (297 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (81 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / ((512 : K)))]⟩,
       ⟨5, 0, [c₂, ((((9 : K) * (v₁ : K) * c₁ * c₂ - (3 : K) * c₁ * c₂)) / ((4 : K))), ((((81 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₂ - (81 : K) * (v₁ : K) * c₁ * c₁ * c₂ + (18 : K) * c₁ * c₁ * c₂)) / ((32 : K))), ((((243 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₂ - (486 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₂ + (297 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₂ - (54 : K) * c₁ * c₁ * c₁ * c₂)) / ((128 : K))), ((((2187 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₂ - (7290 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₂ + (8505 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₂ - (4050 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₂ + (648 : K) * c₁ * c₁ * c₁ * c₁ * c₂)) / ((2048 : K)))]⟩,
       ⟨3, 0, [(1 : K)]⟩,
       ⟨5, 0, [c₁, (((-(7 : K) * (v₁ : K) * c₁ * c₁)) / ((2 : K))), ((((98 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ - (49 : K) * (v₁ : K) * c₁ * c₁ * c₁)) / ((16 : K))), (((-(686 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ + (1029 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ - (343 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁)) / ((96 : K))), ((((9604 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (28812 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (26411 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (7203 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / ((1536 : K)))]⟩,
       ⟨5, 0, [c₂, (((-(21 : K) * (v₁ : K) * c₁ * c₂ + (7 : K) * c₁ * c₂)) / ((4 : K))), ((((441 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₂ - (441 : K) * (v₁ : K) * c₁ * c₁ * c₂ + (98 : K) * c₁ * c₁ * c₂)) / ((32 : K))), (((-(3087 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₂ + (6174 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₂ - (3773 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₂ + (686 : K) * c₁ * c₁ * c₁ * c₂)) / ((128 : K))), ((((64827 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₂ - (216090 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₂ + (252105 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₂ - (120050 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₂ + (19208 : K) * c₁ * c₁ * c₁ * c₁ * c₂)) / ((2048 : K)))]⟩,
       ⟨1, 0, [(1 : K)]⟩,
       ⟨3, 1, [((((6 : K) * c₁)) / (c₂)), (((-(30 : K) * (v₁ : K) * c₁ * c₁ + (3 : K) * c₁ * c₁)) / ((2 : K) * c₂)), ((((150 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ - (81 : K) * (v₁ : K) * c₁ * c₁ * c₁ + (12 : K) * c₁ * c₁ * c₁)) / ((8 : K) * c₂))]⟩,
       ⟨3, 1, [(6 : K), (((-(39 : K) * (v₁ : K) * c₁ + (12 : K) * c₁)) / ((2 : K))), ((((507 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ - (441 : K) * (v₁ : K) * c₁ * c₁ + (96 : K) * c₁ * c₁)) / ((16 : K)))]⟩,
       ⟨3, 2, [((((18 : K) * c₁)) / (c₂)), (((-(153 : K) * (v₁ : K) * c₁ * c₁ + (72 : K) * c₁ * c₁)) / ((2 : K) * c₂)), ((((2601 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ - (2979 : K) * (v₁ : K) * c₁ * c₁ * c₁ + (864 : K) * c₁ * c₁ * c₁)) / ((16 : K) * c₂))]⟩,
       ⟨5, 1, [(((-(3 : K) * c₁ * c₁)) / (c₂ * c₂)), (((-(15 : K) * (v₁ : K) * c₁ * c₁ * c₁ + (6 : K) * c₁ * c₁ * c₁)) / ((2 : K) * c₂ * c₂)), (((-(150 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ + (123 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁)) / ((16 : K) * c₂ * c₂)), (((-(250 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (315 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (65 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / ((32 : K) * c₂ * c₂)), (((-(2500 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (4300 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (2603 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (803 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / ((512 : K) * c₂ * c₂))]⟩,
       ⟨5, 1, [(((-(3 : K) * c₁)) / (c₂)), (((-(39 : K) * (v₁ : K) * c₁ * c₁ + (21 : K) * c₁ * c₁)) / ((4 : K) * c₂)), (((-(507 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ + (579 : K) * (v₁ : K) * c₁ * c₁ * c₁ - (126 : K) * c₁ * c₁ * c₁)) / ((32 : K) * c₂)), (((-(2197 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ + (3978 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ - (2159 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ + (378 : K) * c₁ * c₁ * c₁ * c₁)) / ((128 : K) * c₂)), (((-(28561 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (72670 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (70043 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (30470 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (4536 : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / ((2048 : K) * c₂))]⟩,
       ⟨1, 0, [(((c₁ * c₁)) / (c₂ * c₂))]⟩,
       ⟨5, 0, [(((-(2 : K) * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂)), ((((13 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ + (8 : K) * c₁ * c₁ * c₁ * c₁)) / ((2 : K) * c₂ * c₂ * c₂)), (((-(169 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (93 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (32 : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / ((16 : K) * c₂ * c₂ * c₂)), ((((2197 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (429 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (290 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / ((192 : K) * c₂ * c₂ * c₂)), (((-(28561 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (46306 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (22307 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (4562 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / ((3072 : K) * c₂ * c₂ * c₂))]⟩,
       ⟨5, 0, [(((-(2 : K) * c₁ * c₁)) / (c₂ * c₂)), ((((10 : K) * (v₁ : K) * c₁ * c₁ * c₁ + (11 : K) * c₁ * c₁ * c₁)) / ((2 : K) * c₂ * c₂)), (((-(50 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ - (69 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ - (28 : K) * c₁ * c₁ * c₁ * c₁)) / ((8 : K) * c₂ * c₂)), ((((500 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (420 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (109 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / ((96 : K) * c₂ * c₂)), (((-(2500 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (1300 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (1177 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (23 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / ((768 : K) * c₂ * c₂))]⟩,
       ⟨3, 3, [((((63 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (63 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / ((8 : K) * c₂ * c₂ * c₂ * c₂)), (((-(693 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (693 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / ((32 : K) * c₂ * c₂ * c₂ * c₂)), (((-(6615 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (12789 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (6174 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / ((256 : K) * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨3, 1, [(((-(12 : K) * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂ * c₂)), ((((69 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (21 : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂ * c₂)), (((-(1587 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (519 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (72 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / ((8 : K) * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨3, 4, [(((-(189 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (189 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / ((4 : K) * c₂ * c₂ * c₂ * c₂ * c₂)), ((((945 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (945 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / ((8 : K) * c₂ * c₂ * c₂ * c₂ * c₂)), (((-(18900 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (7371 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (4347 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (15876 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / ((128 : K) * c₂ * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨3, 2, [((((36 : K) * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂ * c₂)), (((-(270 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂ * c₂)), ((((4050 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (783 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / ((4 : K) * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨3, 1, [(((-(12 : K) * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂)), ((((60 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ + (30 : K) * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂)), (((-(600 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (426 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (63 : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / ((4 : K) * c₂ * c₂ * c₂))]⟩,
       ⟨3, 1, [(((-(12 : K) * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂)), ((((60 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ + (30 : K) * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂)), (((-(600 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (426 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (63 : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / ((4 : K) * c₂ * c₂ * c₂))]⟩,
       ⟨3, 3, [(((-(63 : K) * (v₁ : K) * c₁ * c₁ * c₁ + (63 : K) * c₁ * c₁ * c₁)) / ((16 : K) * c₂)), (((-(819 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ + (1008 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ - (189 : K) * c₁ * c₁ * c₁ * c₁)) / ((64 : K) * c₂)), (((-(10647 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (14931 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (5418 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (1134 : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / ((512 : K) * c₂))]⟩,
       ⟨3, 1, [(3 : K), (((-(21 : K) * (v₁ : K) * c₁ + (21 : K) * c₁)) / ((4 : K))), ((((147 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ - (369 : K) * (v₁ : K) * c₁ * c₁ + (222 : K) * c₁ * c₁)) / ((32 : K)))]⟩,
       ⟨3, 0, [(((-c₂)) / (c₁)), (((-(3 : K) * (v₁ : K) * c₂ + (3 : K) * c₂)) / ((4 : K))), (((-(9 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₂ - (15 : K) * (v₁ : K) * c₁ * c₂ + (24 : K) * c₁ * c₂)) / ((32 : K)))]⟩,
       ⟨3, -3, [(((-(16 : K) * c₂)) / ((63 : K) * ((v₁ : K) - (1 : K)) * c₁ * c₁ * c₁)), ((((52 : K) * (v₁ : K) * c₂ - (12 : K) * c₂)) / ((63 : K) * ((v₁ : K) - (1 : K)) * c₁ * c₁)), (((-(169 : K) * (v₁ : K) * (v₁ : K) * c₂ + (88 : K) * (v₁ : K) * c₂)) / ((126 : K) * ((v₁ : K) - (1 : K)) * c₁))]⟩,
       ⟨3, -1, [(((1 : K)) / ((3 : K))), ((((7 : K) * (v₁ : K) * c₁ - (7 : K) * c₁)) / ((12 : K))), ((((49 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ - (73 : K) * (v₁ : K) * c₁ * c₁ + (24 : K) * c₁ * c₁)) / ((96 : K)))]⟩,
       ⟨3, 0, [(((-c₁)) / (c₂)), ((((3 : K) * (v₁ : K) * c₁ * c₁ - (3 : K) * c₁ * c₁)) / ((4 : K) * c₂)), (((-(9 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ + (51 : K) * (v₁ : K) * c₁ * c₁ * c₁ - (42 : K) * c₁ * c₁ * c₁)) / ((32 : K) * c₂))]⟩,
       ⟨⟨3, -1, [(((-(16 : K) * c₂)) / ((63 : K) * ((v₁ : K) - (1 : K)) * c₁ * c₁ * c₁)), ((((52 : K) * (v₁ : K) * c₂ - (12 : K) * c₂)) / ((63 : K) * ((v₁ : K) - (1 : K)) * c₁ * c₁)), (((-(169 : K) * (v₁ : K) * (v₁ : K) * c₂ + (88 : K) * (v₁ : K) * c₂)) / ((126 : K) * ((v₁ : K) - (1 : K)) * c₁))]⟩, ⟨3, 1, [(((-c₁)) / ((6 : K))), (((-(7 : K) * (v₁ : K) * c₁ * c₁ + (7 : K) * c₁ * c₁)) / ((24 : K))), (((-(49 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ + (73 : K) * (v₁ : K) * c₁ * c₁ * c₁ - (24 : K) * c₁ * c₁ * c₁)) / ((192 : K)))]⟩, ⟨3, -2, [(((-(32 : K))) / ((21 : K) * ((v₁ : K) - (1 : K)) * c₁ * c₁ * c₁)), ((((136 : K) * (v₁ : K) - (32 : K))) / ((21 : K) * ((v₁ : K) - (1 : K)) * c₁ * c₁)), (((-(289 : K) * (v₁ : K) * (v₁ : K) + (162 : K) * (v₁ : K) - (14 : K))) / ((21 : K) * ((v₁ : K) - (1 : K)) * c₁))]⟩, ⟨3, 0, [(((-c₁)) / (c₂)), (((-(3 : K) * (v₁ : K) * c₁ * c₁ + (3 : K) * c₁ * c₁)) / ((4 : K) * c₂)), (((-(9 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ + (9 : K) * (v₁ : K) * c₁ * c₁ * c₁)) / ((32 : K) * c₂))]⟩⟩,
       ⟨⟨3, 3, [(((-(63 : K) * (v₁ : K) * c₁ * c₁ * c₁ + (63 : K) * c₁ * c₁ * c₁)) / ((16 : K) * c₂)), (((-(819 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ + (1008 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ - (189 : K) * c₁ * c₁ * c₁ * c₁)) / ((64 : K) * c₂)), (((-(10647 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (14931 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (5418 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (1134 : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / ((512 : K) * c₂))]⟩, ⟨3, 2, [(((-(21 : K) * (v₁ : K) * c₁ * c₁ * c₁ + (21 : K) * c₁ * c₁ * c₁)) / ((16 : K))), (((-(126 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ - (21 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ + (147 : K) * c₁ * c₁ * c₁ * c₁)) / ((64 : K))), (((-(756 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (189 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (1113 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (2058 : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / ((512 : K)))]⟩, ⟨3, 1, [(((-(3 : K) * c₁)) / (c₂ * c₂)), (((-(3 : K) * (v₁ : K) * c₁ * c₁ + (3 : K) * c₁ * c₁)) / (c₂ * c₂)), (((-(3 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ + (3 : K) * (v₁ : K) * c₁ * c₁ * c₁)) / ((2 : K) * c₂ * c₂))]⟩, ⟨3, 0, [(((-c₁)) / (c₂)), ((((3 : K) * (v₁ : K) * c₁ * c₁ - (3 : K) * c₁ * c₁)) / ((4 : K) * c₂)), (((-(9 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ + (51 : K) * (v₁ : K) * c₁ * c₁ * c₁ - (42 : K) * c₁ * c₁ * c₁)) / ((32 : K) * c₂))]⟩⟩,
       ⟨⟨1, 1, [(3 : K)]⟩, ⟨1, 1, [(((-(3 : K) * c₁)) / ((2 : K)))]⟩, ⟨1, 0, [(((2 : K)) / (c₂))]⟩, ⟨1, 0, [(((-c₁)) / (c₂))]⟩⟩⟩ := by
  dsimp (config := { zeta := true, beta := true, iota := true, proj := true }) only [B1StepStgCond]
  try generalize h__d1 : ((v₁ : K) - (1 : K)) = d__1 at *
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
      ⟨by b1_om, by b1_om, by b1_om, by b1_zto, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (63 : K) ≠ 0)) hv_nz1) hc1) hc1) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (8 : K) ≠ 0)) hc2) hc2) hc2) hc2))⟩, by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp⟩,
     ⟨⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (12 : K) ≠ 0)) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (12 : K) ≠ 0)) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (12 : K) ≠ 0)) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-63 : K) ≠ 0)) hv_nz1) hc1) hc1) hc1) (mul_ne_zero ((by norm_num : (16 : K) ≠ 0)) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (by norm_num : (3 : K) ≠ 0), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero ((by norm_num : (-1 : K) ≠ 0)) hc2) (hc1)), by b1_om, by b1_om, by b1_eq⟩,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp⟩⟩

set_option linter.unusedVariables false in
set_option maxHeartbeats 2400000 in
private theorem c3a_eq32_R2_cond {K : Type u} [Field K] [CharZero K]
    (v₁ v₂ v₃ : ℤ) {c₁ c₂ : K}
    (hc1 : c₁ ≠ 0) (hc2 : c₂ ≠ 0)
    (hv1 : v₁ ≤ -1)
    (hv3 : v₃ = 0)
    (hv_nz1 : ((v₁ : K) - (1 : K)) ≠ 0) :
    B1StepStgCond ⟨.XE (.TL), .XR, .XE (.TL), .XL, .XL, .XE (.TR), .XL, .XL, .XE (.TL), .XR, .XE (.TL), .XR, .XE (.TR), .XR, .XR, .XE (.TL)⟩ (2 * v₁) (3 * v₁ - 1) (0) (c₁) c₂
      ⟨(-1), 0, (-v₁ + 1), (-v₁ + 1)⟩ ⟨v₁, (2 * v₁ + 1), (-2 * v₁ + 1), (-v₁ + 1)⟩ ⟨v₁, (2 * v₁ + 1), (-2 * v₁ + 1), (-v₁ + 1)⟩
      ⟨⟨7, 1, [(1 : K)]⟩, ⟨6, 1, [(-c₁)]⟩, ⟨7, 0, [(((1 : K)) / (c₂))]⟩, ⟨7, 0, [(((-c₁)) / (c₂))]⟩⟩
      ⟨⟨3, 3, [(((-(63 : K) * (v₁ : K) * c₁ * c₁ * c₁ + (63 : K) * c₁ * c₁ * c₁)) / ((16 : K) * c₂)), (((-(819 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ + (1008 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ - (189 : K) * c₁ * c₁ * c₁ * c₁)) / ((64 : K) * c₂)), (((-(10647 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (14931 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (5418 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (1134 : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / ((512 : K) * c₂))]⟩, ⟨3, 2, [(((-(21 : K) * (v₁ : K) * c₁ * c₁ * c₁ + (21 : K) * c₁ * c₁ * c₁)) / ((16 : K))), (((-(126 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ - (21 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ + (147 : K) * c₁ * c₁ * c₁ * c₁)) / ((64 : K))), (((-(756 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (189 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (1113 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (2058 : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / ((512 : K)))]⟩, ⟨3, 1, [(((-(3 : K) * c₁)) / (c₂ * c₂)), (((-(3 : K) * (v₁ : K) * c₁ * c₁ + (3 : K) * c₁ * c₁)) / (c₂ * c₂)), (((-(3 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ + (3 : K) * (v₁ : K) * c₁ * c₁ * c₁)) / ((2 : K) * c₂ * c₂))]⟩, ⟨3, 0, [(((-c₁)) / (c₂)), ((((3 : K) * (v₁ : K) * c₁ * c₁ - (3 : K) * c₁ * c₁)) / ((4 : K) * c₂)), (((-(9 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ + (51 : K) * (v₁ : K) * c₁ * c₁ * c₁ - (42 : K) * c₁ * c₁ * c₁)) / ((32 : K) * c₂))]⟩⟩
      ⟨⟨3, 3, [(((-(2 : K) * (v₁ : K) * c₁ * c₁ * c₁ + (2 : K) * c₁ * c₁ * c₁)) / (c₂)), (((-(6 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ + (8 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ - (2 : K) * c₁ * c₁ * c₁ * c₁)) / (c₂)), (((-(9 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (17 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (10 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (2 : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / (c₂))]⟩, ⟨3, 2, [(-(v₁ : K) * c₁ * c₁ * c₁ + c₁ * c₁ * c₁), (-(2 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ + (v₁ : K) * c₁ * c₁ * c₁ * c₁ + c₁ * c₁ * c₁ * c₁), (((-(4 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (3 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (2 : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / ((2 : K)))]⟩, ⟨3, 1, [(((-(2 : K) * c₁)) / (c₂ * c₂))]⟩, ⟨3, 0, [(((-c₁)) / (c₂)), ((((v₁ : K) * c₁ * c₁ - c₁ * c₁)) / (c₂)), (((-(v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ + (3 : K) * (v₁ : K) * c₁ * c₁ * c₁ - (2 : K) * c₁ * c₁ * c₁)) / ((2 : K) * c₂))]⟩⟩
      ⟨(v₁ - 1), 0, 1, (-v₁ + 1)⟩ ⟨0, (2 * v₁ + 1), (-3 * v₁ + 1), (-v₁ + 1)⟩ ⟨v₁, (2 * v₁ + 1), (-2 * v₁ + 1), (-v₁ + 1)⟩
      ⟨⟨3, 1, [(((-c₁)) / (c₂))]⟩,
       ⟨3, 3, [((((63 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ - (63 : K) * c₁ * c₁ * c₁ * c₁)) / ((16 : K) * c₂ * c₂)), ((((315 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (315 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / ((32 : K) * c₂ * c₂)), ((((6300 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (7749 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (4095 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (2646 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / ((512 : K) * c₂ * c₂))]⟩,
       ⟨3, 3, [((((2 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ - (2 : K) * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂)), ((((4 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (4 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂)), ((((4 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (7 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (5 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (2 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂))]⟩,
       ⟨3, 4, [(((-(63 : K) * (v₁ : K) * c₁ * c₁ * c₁ + (63 : K) * c₁ * c₁ * c₁)) / ((16 : K) * c₂)), (((-(819 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ + (1008 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ - (189 : K) * c₁ * c₁ * c₁ * c₁)) / ((64 : K) * c₂)), (((-(10647 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (14931 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (5418 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (1134 : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / ((512 : K) * c₂))]⟩,
       ⟨3, 3, [(((-(2 : K) * (v₁ : K) * c₁ * c₁ * c₁ + (2 : K) * c₁ * c₁ * c₁)) / (c₂ * c₂)), (((-(6 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ + (11 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ - (5 : K) * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂)), (((-(9 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (26 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (19 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (2 : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂))]⟩,
       ⟨3, 2, [((((3 : K) * c₁ * c₁)) / (c₂ * c₂ * c₂))]⟩,
       ⟨3, 1, [((((2 : K) * c₁ * c₁)) / (c₂ * c₂ * c₂)), (((-(3 : K) * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂))]⟩,
       ⟨3, 0, [(((c₁ * c₁)) / (c₂ * c₂)), (((-(7 : K) * (v₁ : K) * c₁ * c₁ * c₁ + (7 : K) * c₁ * c₁ * c₁)) / ((4 : K) * c₂ * c₂)), ((((49 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ - (147 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ + (98 : K) * c₁ * c₁ * c₁ * c₁)) / ((32 : K) * c₂ * c₂))]⟩,
       ⟨3, 7, [(((-(63 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (126 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (63 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / ((8 : K) * c₂ * c₂ * c₂)), (((-(1575 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (3591 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (2457 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (441 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / ((32 : K) * c₂ * c₂ * c₂)), (((-(39375 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (102186 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (90909 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (32760 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (4662 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / ((256 : K) * c₂ * c₂ * c₂))]⟩,
       ⟨3, 3, [((((2 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (2 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂ * c₂)), ((((5 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (2 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (3 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / ((2 : K) * c₂ * c₂ * c₂ * c₂)), ((((25 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (76 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (125 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (74 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / ((16 : K) * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨3, 4, [((((63 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (63 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / ((16 : K) * c₂ * c₂ * c₂)), ((((189 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (63 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (126 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / ((32 : K) * c₂ * c₂ * c₂)), ((((2268 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (1701 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (4095 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (4662 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / ((512 : K) * c₂ * c₂ * c₂))]⟩,
       ⟨3, 6, [(((-(63 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (126 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (63 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / ((16 : K) * c₂ * c₂)), (((-(567 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (1008 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (315 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (126 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / ((32 : K) * c₂ * c₂)), (((-(20412 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (36225 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (15876 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (4725 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (4662 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / ((512 : K) * c₂ * c₂))]⟩,
       ⟨3, 5, [((((21 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (42 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (21 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / ((8 : K) * c₂ * c₂)), ((((378 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (567 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (189 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / ((32 : K) * c₂ * c₂)), ((((6804 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (8295 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (1260 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (189 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (2562 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / ((256 : K) * c₂ * c₂))]⟩,
       ⟨3, 7, [(((-(63 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (126 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (63 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / ((8 : K) * c₂ * c₂ * c₂ * c₂ * c₂)), (((-(567 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (1134 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (567 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / ((16 : K) * c₂ * c₂ * c₂ * c₂ * c₂)), (((-(20412 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (45297 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (34020 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (13797 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (4662 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / ((256 : K) * c₂ * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨3, 4, [((((63 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ - (63 : K) * c₁ * c₁ * c₁ * c₁)) / ((16 : K) * c₂)), ((((819 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (1008 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (189 : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / ((64 : K) * c₂)), ((((10647 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (14931 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (5418 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (1134 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / ((512 : K) * c₂))]⟩,
       ⟨3, 3, [((((2 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ - (2 : K) * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂)), ((((6 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (8 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (2 : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂)), ((((9 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (17 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (10 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (2 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂))]⟩,
       ⟨3, -2, [(((c₂ * c₂ * c₂)) / ((3 : K) * c₁ * c₁)), ((((3 : K) * c₂ * c₂ * c₂)) / ((4 : K) * c₁)), (((c₂ * c₂ * c₂)) / ((2 : K)))]⟩,
       ⟨3, -1, [((c₂) / ((2 : K))), (((-(7 : K) * (v₁ : K) * c₁ * c₂ + (11 : K) * c₁ * c₂)) / ((8 : K))), ((((49 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₂ - (203 : K) * (v₁ : K) * c₁ * c₁ * c₂ + (154 : K) * c₁ * c₁ * c₂)) / ((64 : K)))]⟩,
       ⟨3, 0, [(1 : K), (((-(3 : K) * c₁)) / ((2 : K))), (((-(3 : K) * c₁ * c₁)) / ((2 : K)))]⟩,
       ⟨3, 0, [(1 : K), ((((9 : K) * c₁)) / ((4 : K))), ((((3 : K) * c₁ * c₁)) / ((2 : K)))]⟩,
       ⟨3, 0, [(1 : K), (((-c₁)) / ((2 : K))), (((-(3 : K) * c₁ * c₁)) / ((2 : K)))]⟩,
       ⟨3, 0, [c₁, (-(3 : K) * (v₁ : K) * c₁ * c₁), ((((18 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ - (21 : K) * (v₁ : K) * c₁ * c₁ * c₁)) / ((4 : K)))]⟩,
       ⟨3, 0, [c₂, (((-(9 : K) * (v₁ : K) * c₁ * c₂ + (3 : K) * c₁ * c₂)) / ((2 : K))), ((((81 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₂ - (117 : K) * (v₁ : K) * c₁ * c₁ * c₂ + (30 : K) * c₁ * c₁ * c₂)) / ((8 : K)))]⟩,
       ⟨1, 0, [(1 : K)]⟩,
       ⟨1, 0, [c₁]⟩,
       ⟨1, 0, [c₂]⟩,
       ⟨3, 0, [(1 : K)]⟩,
       ⟨1, 0, [c₁]⟩,
       ⟨3, 0, [c₂, (((-(3 : K) * (v₁ : K) * c₁ * c₂ + c₁ * c₂)) / ((2 : K))), ((((9 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₂ - (45 : K) * (v₁ : K) * c₁ * c₁ * c₂ + (14 : K) * c₁ * c₁ * c₂)) / ((8 : K)))]⟩,
       ⟨1, 0, [(1 : K)]⟩,
       ⟨3, 3, [(((-(2 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ + (2 : K) * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂)), ((((5 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (5 : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂)), ((((25 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (29 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (4 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / ((2 : K) * c₂ * c₂))]⟩,
       ⟨3, 3, [(((-(2 : K) * (v₁ : K) * c₁ * c₁ * c₁ + (2 : K) * c₁ * c₁ * c₁)) / (c₂)), ((((3 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ - (v₁ : K) * c₁ * c₁ * c₁ * c₁ - (2 : K) * c₁ * c₁ * c₁ * c₁)) / (c₂)), (((-(9 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (68 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (67 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (8 : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / ((4 : K) * c₂))]⟩,
       ⟨3, 6, [((((4 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (8 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (4 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂)), ((((6 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (20 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (22 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (8 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂)), ((((9 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (121 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (239 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (151 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (24 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / ((2 : K) * c₂ * c₂ * c₂))]⟩,
       ⟨1, 2, [((((3 : K) * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂))]⟩,
       ⟨3, 0, [(1 : K), (0 : K), ((((3 : K) * c₁ * c₁)) / (c₂ * c₂))]⟩,
       ⟨1, 0, [(((c₁ * c₁)) / (c₂ * c₂))]⟩,
       ⟨3, 1, [((((2 : K) * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂ * c₂)), (((-(13 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (3 : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / ((2 : K) * c₂ * c₂ * c₂ * c₂)), ((((169 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (283 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (74 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / ((16 : K) * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 1, [((((2 : K) * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂))]⟩,
       ⟨3, 1, [(((-(2 : K) * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂ * c₂)), ((((13 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (3 : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / ((2 : K) * c₂ * c₂ * c₂ * c₂)), (((-(169 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (283 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (74 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / ((16 : K) * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨3, 4, [(((-(4 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (4 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂ * c₂ * c₂ * c₂)), ((((13 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (6 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (7 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂ * c₂ * c₂ * c₂)), (((-(169 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (392 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (269 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (46 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / ((8 : K) * c₂ * c₂ * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨3, 4, [(((-(4 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (4 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂ * c₂ * c₂ * c₂)), ((((13 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (6 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (7 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂ * c₂ * c₂ * c₂)), (((-(169 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (392 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (269 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (46 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / ((8 : K) * c₂ * c₂ * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨3, 7, [(((-(8 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (16 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (8 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂ * c₂ * c₂ * c₂ * c₂)), ((((14 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (18 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (6 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (10 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂ * c₂ * c₂ * c₂ * c₂)), (((-(49 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (549 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (1073 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (695 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (122 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / ((4 : K) * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 4, [(((-(4 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (4 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 4, [(((-(4 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (4 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨3, 0, [(-(1 : K))]⟩,
       ⟨3, 3, [(((-(2 : K) * (v₁ : K) * c₁ * c₁ * c₁ + (2 : K) * c₁ * c₁ * c₁)) / (c₂)), (((-(3 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ + (2 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ + c₁ * c₁ * c₁ * c₁)) / (c₂)), (((-(9 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (32 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (49 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (26 : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / ((4 : K) * c₂))]⟩,
       ⟨1, 0, [(((-c₂)) / (c₁))]⟩,
       ⟨3, 0, [(-(1 : K))]⟩,
       ⟨3, -3, [(((-c₂)) / ((2 : K) * ((v₁ : K) - (1 : K)) * c₁ * c₁ * c₁)), ((((3 : K) * (v₁ : K) * c₂ + c₂)) / ((4 : K) * ((v₁ : K) - (1 : K)) * c₁ * c₁)), (((-(9 : K) * (v₁ : K) * (v₁ : K) * c₂ - (35 : K) * (v₁ : K) * c₂ + (24 : K) * c₂)) / ((16 : K) * ((v₁ : K) - (1 : K)) * c₁))]⟩,
       ⟨1, 0, [(((-c₁)) / (c₂))]⟩,
       ⟨⟨3, 4, [((((63 : K) * (v₁ : K) * c₁ * c₁ * c₁ - (63 : K) * c₁ * c₁ * c₁)) / ((16 : K) * c₂)), ((((819 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ - (1008 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ + (189 : K) * c₁ * c₁ * c₁ * c₁)) / ((64 : K) * c₂)), ((((10647 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (14931 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (5418 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (1134 : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / ((512 : K) * c₂))]⟩, ⟨2, 1, [(((-(63 : K) * c₁)) / ((32 : K))), (((-(441 : K) * (v₁ : K) * c₁ * c₁ + (315 : K) * c₁ * c₁)) / ((128 : K)))]⟩, ⟨1, 3, [((((2 : K) * (v₁ : K) * c₁ * c₁ * c₁ - (2 : K) * c₁ * c₁ * c₁)) / (c₂ * c₂))]⟩, ⟨3, 0, [(((-c₁)) / (c₂)), (((-(3 : K) * (v₁ : K) * c₁ * c₁ + (3 : K) * c₁ * c₁)) / ((2 : K) * c₂)), (((-(9 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ - (3 : K) * (v₁ : K) * c₁ * c₁ * c₁ + (12 : K) * c₁ * c₁ * c₁)) / ((8 : K) * c₂))]⟩⟩,
       ⟨⟨1, 0, [(-(1 : K))]⟩, ⟨1, -2, [(((c₂ * c₂)) / ((3 : K) * c₁))]⟩, ⟨1, 2, [((((3 : K) * c₁ * c₁)) / (c₂ * c₂ * c₂))]⟩, ⟨1, 0, [(((-c₁)) / (c₂))]⟩⟩,
       ⟨⟨1, 3, [(((-(2 : K) * (v₁ : K) * c₁ * c₁ * c₁ + (2 : K) * c₁ * c₁ * c₁)) / (c₂))]⟩, ⟨1, 2, [(-(v₁ : K) * c₁ * c₁ * c₁ + c₁ * c₁ * c₁)]⟩, ⟨1, 1, [(((-(2 : K) * c₁)) / (c₂ * c₂))]⟩, ⟨1, 0, [(((-c₁)) / (c₂))]⟩⟩⟩ := by
  dsimp (config := { zeta := true, beta := true, iota := true, proj := true }) only [B1StepStgCond]
  try generalize h__d1 : ((v₁ : K) - (1 : K)) = d__1 at *
  refine ⟨⟨by omega, by omega, by omega, by omega, by omega, by omega,
      by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
      by omega, by omega, by omega, by omega⟩,
     ⟨by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-2 : K) ≠ 0)) hv_nz1) hc1) hc1) hc1) (mul_ne_zero (hc2) hc2))⟩, by b1_jp,
      (by b1_om), by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (2 : K) ≠ 0)) hc1) hc1) (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2))⟩, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (21 : K) ≠ 0)) hv_nz1) hv_nz1) hc1) hc1) hc1) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero ((by norm_num : (8 : K) ≠ 0)) hc2) hc2))⟩, by b1_jp,
      (by b1_om), by b1_jp⟩,
     ⟨⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-63 : K) ≠ 0)) hv_nz1) hv_nz1) hc1) hc1) hc1) hc1) hc1) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (8 : K) ≠ 0)) hc2) hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-63 : K) ≠ 0)) hv_nz1) hv_nz1) hc1) hc1) hc1) hc1) hc1) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (8 : K) ≠ 0)) hc2) hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-63 : K) ≠ 0)) hv_nz1) hv_nz1) hc1) hc1) hc1) hc1) hc1) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (8 : K) ≠ 0)) hc2) hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-63 : K) ≠ 0)) hv_nz1) hv_nz1) hc1) hc1) hc1) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (8 : K) ≠ 0)) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-63 : K) ≠ 0)) hv_nz1) hv_nz1) hc1) hc1) hc1) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (8 : K) ≠ 0)) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      by b1_jp,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (hc1) hc1) (mul_ne_zero (hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩⟩,
     ⟨by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev⟩,
     ⟨by b1_jp, (by b1_om), by b1_jp, by b1_jp,
      by b1_jp, ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (by norm_num : (1 : K) ≠ 0)⟩, by b1_jp,
      by b1_jp, by b1_jp, (by b1_om), by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-2 : K) ≠ 0)) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2) hc2))⟩, by b1_jp,
      (by b1_om), by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-4 : K) ≠ 0)) hv_nz1) hc1) hc1) hc1) hc1) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2) hc2) hc2) hc2))⟩, by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-4 : K) ≠ 0)) hv_nz1) hc1) hc1) hc1) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2) hc2) hc2))⟩, by b1_jp⟩,
     ⟨⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (4 : K) ≠ 0)) hv_nz1) hc1) hc1) hc1) hc1) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (4 : K) ≠ 0)) hv_nz1) hc1) hc1) hc1) hc1) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (4 : K) ≠ 0)) hv_nz1) hc1) hc1) hc1) hc1) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (by norm_num : (-1 : K) ≠ 0), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-2 : K) ≠ 0)) hv_nz1) hc1) hc1) hc1) (hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero ((by norm_num : (-1 : K) ≠ 0)) hc2) (hc1)), by b1_om, by b1_om, by b1_eq⟩,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp⟩⟩

set_option linter.unusedVariables false in
set_option maxHeartbeats 2400000 in
private theorem c3a_eq32_R3_cond {K : Type u} [Field K] [CharZero K]
    (v₁ v₂ v₃ : ℤ) {c₁ c₂ : K}
    (hc1 : c₁ ≠ 0) (hc2 : c₂ ≠ 0)
    (hv1 : v₁ ≤ -1)
    (hv3 : v₃ = 0)
    (hv_nz1 : ((v₁ : K) - (1 : K)) ≠ 0) :
    B1StepStgCond ⟨.XE (.TL), .XR, .XE (.TL), .XL, .XL, .XE (.TR), .XL, .XL, .XR, .XR, .XE (.TE 2), .XR, .XR, .XR, .XR, .XL⟩ (2 * v₁) (3 * v₁ - 1) (0) (c₁) c₂
      ⟨(v₁ - 1), 0, 1, (-v₁ + 1)⟩ ⟨(-v₁ - 2), 0, (-2 * v₁), (-v₁ + 1)⟩ ⟨(-v₁ - 2), 0, (-2 * v₁), (-v₁ + 1)⟩
      ⟨⟨3, 4, [((((63 : K) * (v₁ : K) * c₁ * c₁ * c₁ - (63 : K) * c₁ * c₁ * c₁)) / ((16 : K) * c₂)), ((((819 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ - (1008 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ + (189 : K) * c₁ * c₁ * c₁ * c₁)) / ((64 : K) * c₂)), ((((10647 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (14931 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (5418 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (1134 : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / ((512 : K) * c₂))]⟩, ⟨2, 1, [(((-(63 : K) * c₁)) / ((32 : K))), (((-(441 : K) * (v₁ : K) * c₁ * c₁ + (315 : K) * c₁ * c₁)) / ((128 : K)))]⟩, ⟨1, 3, [((((2 : K) * (v₁ : K) * c₁ * c₁ * c₁ - (2 : K) * c₁ * c₁ * c₁)) / (c₂ * c₂))]⟩, ⟨3, 0, [(((-c₁)) / (c₂)), (((-(3 : K) * (v₁ : K) * c₁ * c₁ + (3 : K) * c₁ * c₁)) / ((2 : K) * c₂)), (((-(9 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ - (3 : K) * (v₁ : K) * c₁ * c₁ * c₁ + (12 : K) * c₁ * c₁ * c₁)) / ((8 : K) * c₂))]⟩⟩
      ⟨⟨3, -1, [(((-(16 : K) * c₂)) / ((63 : K) * ((v₁ : K) - (1 : K)) * c₁ * c₁ * c₁)), ((((52 : K) * (v₁ : K) * c₂ - (12 : K) * c₂)) / ((63 : K) * ((v₁ : K) - (1 : K)) * c₁ * c₁)), (((-(169 : K) * (v₁ : K) * (v₁ : K) * c₂ + (88 : K) * (v₁ : K) * c₂)) / ((126 : K) * ((v₁ : K) - (1 : K)) * c₁))]⟩, ⟨3, 1, [(((-c₁)) / ((6 : K))), (((-(7 : K) * (v₁ : K) * c₁ * c₁ + (7 : K) * c₁ * c₁)) / ((24 : K))), (((-(49 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ + (73 : K) * (v₁ : K) * c₁ * c₁ * c₁ - (24 : K) * c₁ * c₁ * c₁)) / ((192 : K)))]⟩, ⟨3, -2, [(((-(32 : K))) / ((21 : K) * ((v₁ : K) - (1 : K)) * c₁ * c₁ * c₁)), ((((136 : K) * (v₁ : K) - (32 : K))) / ((21 : K) * ((v₁ : K) - (1 : K)) * c₁ * c₁)), (((-(289 : K) * (v₁ : K) * (v₁ : K) + (162 : K) * (v₁ : K) - (14 : K))) / ((21 : K) * ((v₁ : K) - (1 : K)) * c₁))]⟩, ⟨3, 0, [(((-c₁)) / (c₂)), (((-(3 : K) * (v₁ : K) * c₁ * c₁ + (3 : K) * c₁ * c₁)) / ((4 : K) * c₂)), (((-(9 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ + (9 : K) * (v₁ : K) * c₁ * c₁ * c₁)) / ((32 : K) * c₂))]⟩⟩
      ⟨⟨3, -1, [(((-(3 : K) * c₂)) / (((v₁ : K) - (1 : K)) * c₁ * c₁ * c₁)), ((((9 : K) * (v₁ : K) * c₂ - (3 : K) * c₂)) / (((v₁ : K) - (1 : K)) * c₁ * c₁)), (((-(27 : K) * (v₁ : K) * (v₁ : K) * c₂ + (12 : K) * (v₁ : K) * c₂)) / ((2 : K) * ((v₁ : K) - (1 : K)) * c₁))]⟩, ⟨3, 1, [(-(2 : K) * c₁), (-(2 : K) * (v₁ : K) * c₁ * c₁ + (2 : K) * c₁ * c₁), (-(v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ + (v₁ : K) * c₁ * c₁ * c₁)]⟩, ⟨3, -2, [(((-(3 : K))) / ((2 : K) * ((v₁ : K) - (1 : K)) * c₁ * c₁ * c₁)), ((((9 : K) * (v₁ : K))) / ((2 : K) * ((v₁ : K) - (1 : K)) * c₁ * c₁)), (((-(27 : K) * (v₁ : K) * (v₁ : K) - (6 : K) * (v₁ : K) + (6 : K))) / ((4 : K) * ((v₁ : K) - (1 : K)) * c₁))]⟩, ⟨3, 0, [(((-c₁)) / (c₂)), (((-(v₁ : K) * c₁ * c₁ + c₁ * c₁)) / (c₂)), (((-(v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ + (v₁ : K) * c₁ * c₁ * c₁)) / ((2 : K) * c₂))]⟩⟩
      ⟨(-v₁ - 2), 0, (-2 * v₁), (-v₁ + 1)⟩ ⟨(v₁ - 1), (2 * v₁ + 1), (-2 * v₁), (-v₁ + 1)⟩ ⟨(-v₁ - 2), 0, (-2 * v₁), (-v₁ + 1)⟩
      ⟨⟨3, 4, [(((-(63 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ + (63 : K) * c₁ * c₁ * c₁ * c₁)) / ((16 : K) * c₂ * c₂)), (((-(1197 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (1764 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (567 : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / ((64 : K) * c₂ * c₂)), (((-(22743 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (38367 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (16002 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (378 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / ((512 : K) * c₂ * c₂))]⟩,
       ⟨3, -1, [(((16 : K)) / ((63 : K) * ((v₁ : K) - (1 : K)) * c₁ * c₁)), (((-(40 : K) * (v₁ : K))) / ((63 : K) * ((v₁ : K) - (1 : K)) * c₁)), ((((100 : K) * (v₁ : K) * (v₁ : K) - (v₁ : K) - (18 : K))) / ((126 : K) * ((v₁ : K) - (1 : K))))]⟩,
       ⟨3, -1, [(((3 : K)) / (((v₁ : K) - (1 : K)) * c₁ * c₁)), (((-(6 : K) * (v₁ : K))) / (((v₁ : K) - (1 : K)) * c₁)), ((((12 : K) * (v₁ : K) * (v₁ : K) + (9 : K) * (v₁ : K) - (6 : K))) / ((2 : K) * ((v₁ : K) - (1 : K))))]⟩,
       ⟨1, 3, [(-(1 : K))]⟩,
       ⟨1, 2, [(((-(6 : K))) / (c₂))]⟩,
       ⟨3, 2, [((((6 : K) * c₁)) / (c₂ * c₂)), (((-(9 : K) * c₁ * c₁)) / ((2 : K) * c₂ * c₂))]⟩,
       ⟨3, -2, [(((3 : K)) / ((2 : K) * ((v₁ : K) - (1 : K)) * c₂ * c₁ * c₁)), (((-(9 : K) * (v₁ : K) - (21 : K))) / ((4 : K) * ((v₁ : K) - (1 : K)) * c₁ * c₂)), ((((27 : K) * (v₁ : K) * (v₁ : K) + (213 : K) * (v₁ : K))) / ((16 : K) * ((v₁ : K) - (1 : K)) * c₂))]⟩,
       ⟨3, 0, [(((c₁ * c₁)) / (c₂ * c₂)), ((((7 : K) * (v₁ : K) * c₁ * c₁ * c₁ - (7 : K) * c₁ * c₁ * c₁)) / ((4 : K) * c₂ * c₂)), ((((49 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ - (73 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ + (24 : K) * c₁ * c₁ * c₁ * c₁)) / ((32 : K) * c₂ * c₂))]⟩,
       ⟨3, 2, [(((-(3 : K))) / (((v₁ : K) - (1 : K)) * c₁ * c₁)), ((((9 : K) * (v₁ : K) + (3 : K))) / ((2 : K) * ((v₁ : K) - (1 : K)) * c₁)), (((-(27 : K) * (v₁ : K) * (v₁ : K) - (105 : K) * (v₁ : K) + (72 : K))) / ((8 : K) * ((v₁ : K) - (1 : K))))]⟩,
       ⟨1, -1, [(((3 : K)) / (((v₁ : K) - (1 : K)) * c₂ * c₂))]⟩,
       ⟨1, 0, [(((1 : K)) / ((2 : K) * ((v₁ : K) - (1 : K)) * c₂))]⟩,
       ⟨3, 4, [(((-(2 : K) * c₁ * c₁)) / (c₂)), (((-(7 : K) * (v₁ : K) * c₁ * c₁ * c₁ + (7 : K) * c₁ * c₁ * c₁)) / ((2 : K) * c₂)), (((-(49 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ + (73 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ - (24 : K) * c₁ * c₁ * c₁ * c₁)) / ((16 : K) * c₂))]⟩,
       ⟨3, 0, [(((1 : K)) / ((2 : K) * ((v₁ : K) - (1 : K)) * c₁)), (((1 : K)) / ((8 : K))), ((((v₁ : K) * (v₁ : K) * c₁ + (139 : K) * (v₁ : K) * c₁ - (188 : K) * c₁)) / ((64 : K) * ((v₁ : K) - (1 : K))))]⟩,
       ⟨3, 2, [(((-(3 : K))) / (((v₁ : K) - (1 : K)) * c₂ * c₂)), (((-(3 : K) * (v₁ : K) * c₁ + (27 : K) * c₁)) / ((4 : K) * ((v₁ : K) - (1 : K)) * c₂ * c₂)), (((-(3 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ - (369 : K) * (v₁ : K) * c₁ * c₁ + (132 : K) * c₁ * c₁)) / ((32 : K) * ((v₁ : K) - (1 : K)) * c₂ * c₂))]⟩,
       ⟨1, 0, [((c₂) / ((2 : K) * ((v₁ : K) - (1 : K)) * c₁ * c₁))]⟩,
       ⟨1, -1, [(((3 : K)) / (((v₁ : K) - (1 : K)) * c₁ * c₁))]⟩,
       ⟨3, -2, [(((c₂ * c₂)) / ((6 : K) * c₁)), (((c₂ * c₂)) / ((3 : K)))]⟩,
       ⟨3, 2, [((((2 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ - (2 : K) * c₁ * c₁ * c₁ * c₁)) / ((3 : K) * c₂)), ((((13 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (18 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (5 : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / ((6 : K) * c₂)), ((((169 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (390 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (321 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (100 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / ((48 : K) * c₂))]⟩,
       ⟨1, 0, [(1 : K)]⟩,
       ⟨3, 0, [(1 : K), ((((5 : K) * c₁)) / ((4 : K))), (((-(3 : K) * c₁ * c₁)) / ((2 : K)))]⟩,
       ⟨3, 0, [(1 : K), (-(3 : K) * c₁), ((((3 : K) * c₁ * c₁)) / ((2 : K)))]⟩,
       ⟨1, 0, [c₁]⟩,
       ⟨1, 0, [c₂]⟩,
       ⟨1, 0, [(1 : K)]⟩,
       ⟨3, 0, [c₁, ((((5 : K) * (v₁ : K) * c₁ * c₁)) / ((2 : K))), ((((50 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ - (73 : K) * (v₁ : K) * c₁ * c₁ * c₁)) / ((16 : K)))]⟩,
       ⟨3, 0, [c₂, ((((15 : K) * (v₁ : K) * c₁ * c₂ - (5 : K) * c₁ * c₂)) / ((4 : K))), ((((225 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₂ - (369 : K) * (v₁ : K) * c₁ * c₁ * c₂ + (98 : K) * c₁ * c₁ * c₂)) / ((32 : K)))]⟩,
       ⟨1, 0, [(1 : K)]⟩,
       ⟨3, 0, [c₁, (-(6 : K) * (v₁ : K) * c₁ * c₁), ((18 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ - (6 : K) * (v₁ : K) * c₁ * c₁ * c₁)]⟩,
       ⟨3, 0, [c₂, (-(9 : K) * (v₁ : K) * c₁ * c₂ + (3 : K) * c₁ * c₂), ((((81 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₂ - (72 : K) * (v₁ : K) * c₁ * c₁ * c₂ + (15 : K) * c₁ * c₁ * c₂)) / ((2 : K)))]⟩,
       ⟨1, 0, [(1 : K)]⟩,
       ⟨1, 2, [(((-(6 : K) * c₁)) / (c₂))]⟩,
       ⟨1, 2, [(-(6 : K))]⟩,
       ⟨1, 1, [(((18 : K)) / (((v₁ : K) - (1 : K)) * c₁ * c₁))]⟩,
       ⟨3, 2, [((((6 : K) * c₁ * c₁)) / (c₂ * c₂)), ((((30 : K) * (v₁ : K) * c₁ * c₁ * c₁ - (9 : K) * c₁ * c₁ * c₁)) / ((2 : K) * c₂ * c₂)), ((((150 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ - (309 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁)) / ((8 : K) * c₂ * c₂))]⟩,
       ⟨3, 2, [((((6 : K) * c₁)) / (c₂)), ((((45 : K) * (v₁ : K) * c₁ * c₁ - (24 : K) * c₁ * c₁)) / ((2 : K) * c₂)), ((((675 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ - (1377 : K) * (v₁ : K) * c₁ * c₁ * c₁ + (384 : K) * c₁ * c₁ * c₁)) / ((16 : K) * c₂))]⟩,
       ⟨1, 0, [(((c₁ * c₁)) / (c₂ * c₂))]⟩,
       ⟨3, -2, [(((3 : K)) / ((2 : K) * ((v₁ : K) - (1 : K)) * c₂ * c₂)), (((-(105 : K) * (v₁ : K) * c₁ - (27 : K) * c₁)) / ((8 : K) * ((v₁ : K) - (1 : K)) * c₂ * c₂)), ((((3675 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ + (1449 : K) * (v₁ : K) * c₁ * c₁ - (132 : K) * c₁ * c₁)) / ((64 : K) * ((v₁ : K) - (1 : K)) * c₂ * c₂))]⟩,
       ⟨3, -2, [(((3 : K)) / ((2 : K) * ((v₁ : K) - (1 : K)) * c₁ * c₂)), (((-(45 : K) * (v₁ : K) - (21 : K))) / ((4 : K) * ((v₁ : K) - (1 : K)) * c₂)), ((((675 : K) * (v₁ : K) * (v₁ : K) * c₁ + (573 : K) * (v₁ : K) * c₁)) / ((16 : K) * ((v₁ : K) - (1 : K)) * c₂))]⟩,
       ⟨1, 2, [((((81 : K) * c₁ * c₁ * c₁)) / ((2 : K) * c₂ * c₂ * c₂))]⟩,
       ⟨1, 0, [(((-(9 : K) * c₁)) / (((v₁ : K) - (1 : K)) * c₂ * c₂ * c₂))]⟩,
       ⟨1, 4, [((((243 : K) * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, -1, [(((-(27 : K))) / (((v₁ : K) - (1 : K)) * ((v₁ : K) - (1 : K)) * c₁ * c₁ * c₂ * c₂))]⟩,
       ⟨1, 0, [(((-(9 : K))) / (((v₁ : K) - (1 : K)) * c₂ * c₂))]⟩,
       ⟨1, 0, [(((-(9 : K))) / (((v₁ : K) - (1 : K)) * c₂ * c₂))]⟩,
       ⟨1, 4, [((((27 : K) * (v₁ : K) * c₁ * c₁ * c₁ - (27 : K) * c₁ * c₁ * c₁)) / (c₂))]⟩,
       ⟨1, -1, [(((-(3 : K) * c₂)) / (((v₁ : K) - (1 : K)) * c₁ * c₁ * c₁))]⟩,
       ⟨1, 0, [(((-c₂)) / (c₁))]⟩,
       ⟨1, -4, [((c₂) / ((27 : K) * ((v₁ : K) - (1 : K)) * c₁ * c₁ * c₁))]⟩,
       ⟨1, 1, [(((-(v₁ : K) * c₁ * c₁ * c₁ + c₁ * c₁ * c₁)) / ((3 : K) * c₂))]⟩,
       ⟨1, 0, [(((-c₁)) / (c₂))]⟩,
       ⟨⟨1, -1, [(((-c₂)) / ((27 : K) * ((v₁ : K) - (1 : K)) * c₁ * c₁ * c₁))]⟩, ⟨1, 1, [(((-c₁)) / ((6 : K)))]⟩, ⟨1, -2, [(((-(2 : K))) / ((9 : K) * ((v₁ : K) - (1 : K)) * c₁ * c₁ * c₁))]⟩, ⟨1, 0, [(((-c₁)) / (c₂))]⟩⟩,
       ⟨⟨1, 4, [((((27 : K) * (v₁ : K) * c₁ * c₁ * c₁ - (27 : K) * c₁ * c₁ * c₁)) / (c₂))]⟩, ⟨1, 2, [(((-(9 : K) * (v₁ : K) * c₁ * c₁ * c₁ + (9 : K) * c₁ * c₁ * c₁)) / ((2 : K)))]⟩, ⟨1, 2, [((((6 : K) * c₁)) / (c₂ * c₂))]⟩, ⟨1, 0, [(((-c₁)) / (c₂))]⟩⟩,
       ⟨⟨1, -1, [(((-(3 : K) * c₂)) / (((v₁ : K) - (1 : K)) * c₁ * c₁ * c₁))]⟩, ⟨1, 1, [(-(2 : K) * c₁)]⟩, ⟨1, -2, [(((-(3 : K))) / ((2 : K) * ((v₁ : K) - (1 : K)) * c₁ * c₁ * c₁))]⟩, ⟨1, 0, [(((-c₁)) / (c₂))]⟩⟩⟩ := by
  dsimp (config := { zeta := true, beta := true, iota := true, proj := true }) only [B1StepStgCond]
  try generalize h__d1 : ((v₁ : K) - (1 : K)) = d__1 at *
  refine ⟨⟨by omega, by omega, by omega, by omega, by omega, by omega,
      by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
      by omega, by omega, by omega, by omega⟩,
     ⟨by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero ((by norm_num : (-6 : K) ≠ 0)) (hc2))⟩, by b1_jp,
      (by b1_om), by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero ((by norm_num : (3 : K) ≠ 0)) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (2 : K) ≠ 0)) hv_nz1) hc2) hc1) hc1))⟩, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero ((by norm_num : (1 : K) ≠ 0)) (mul_ne_zero (mul_ne_zero ((by norm_num : (2 : K) ≠ 0)) hv_nz1) hc1))⟩, by b1_jp,
      (by b1_om), by b1_jp⟩,
     ⟨⟨by b1_om, by b1_nz_goal (div_ne_zero ((by norm_num : (-3 : K) ≠ 0)) (mul_ne_zero (mul_ne_zero (hv_nz1) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero ((by norm_num : (-3 : K) ≠ 0)) (mul_ne_zero (mul_ne_zero (hv_nz1) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero ((by norm_num : (-3 : K) ≠ 0)) (mul_ne_zero (mul_ne_zero (hv_nz1) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero ((by norm_num : (-3 : K) ≠ 0)) (mul_ne_zero (mul_ne_zero (hv_nz1) hc1) hc1)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero ((by norm_num : (-3 : K) ≠ 0)) (mul_ne_zero (mul_ne_zero (hv_nz1) hc1) hc1)), by b1_om, by b1_om, by b1_eq⟩,
      by b1_jp,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (hc1) hc1) (mul_ne_zero (hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩⟩,
     ⟨by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev⟩,
     ⟨by b1_jp, (by b1_om), by b1_jp, by b1_jp,
      by b1_jp, (by b1_om), by b1_jp,
      by b1_jp, by b1_jp, (by b1_om), by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_zto, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (81 : K) ≠ 0)) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (2 : K) ≠ 0)) hc2) hc2) hc2))⟩, by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp⟩,
     ⟨⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero ((by norm_num : (9 : K) ≠ 0)) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (hv_nz1) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero ((by norm_num : (9 : K) ≠ 0)) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (hv_nz1) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero ((by norm_num : (9 : K) ≠ 0)) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (hv_nz1) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (27 : K) ≠ 0)) hv_nz1) hc1) hc1) hc1) (hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero ((by norm_num : (-3 : K) ≠ 0)) hc2) (mul_ne_zero (mul_ne_zero (mul_ne_zero (hv_nz1) hc1) hc1) hc1)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero ((by norm_num : (-1 : K) ≠ 0)) hc2) (hc1)), by b1_om, by b1_om, by b1_eq⟩,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp⟩⟩

set_option maxHeartbeats 1600000 in
theorem classB1_c3a_eq32_norm {K : Type u} [Field K] [CharZero K]
    {F₀ F₁ F₂ F₃ : RatFunc K} {v₁ v₂ v₃ : ℤ} {c₁ c₂ : K}
    (hc1 : c₁ ≠ 0) (hc2 : c₂ ≠ 0)
    (hF₀ : HasOrdVal F₀ 0 1) (hF₁ : HasOrdVal F₁ (2 * v₁) c₁)
    (hF₂ : HasOrdVal F₂ (3 * v₁ - 1) c₂) (hF₃ : HasOrdVal F₃ v₃ 1)
    (hv1 : v₁ ≤ -1) (hv3 : v₃ = 0) :
    B1NormGoal F₀ F₁ F₂ F₃ := by
  rw [hv3] at hF₃
  have hv_nz1 : ((v₁ : K) - (1 : K)) ≠ 0 := by
    have heq : ((v₁ : K) - (1 : K)) = (((v₁ - (1 : ℤ)) : ℤ) : K) := by first | rfl | (push_cast; ring)
    rw [heq]; exact Int.cast_ne_zero.mpr (by omega)
  have hcM0 := c3a_eq32_M0_cond v₁ v₂ v₃ hc1 hc2 hv1 hv3 hv_nz1
  have hM0 := mkB1CurveBlockD_xtK hF₀ hF₁ hF₂ hF₃ 7 (by b1_om) (-v₁ + 1) (-1) 1 (by b1_om) 0 1
    (C_k := (((1 : K)) / (c₂))) (A_k := (1 : K)) (div_ne_zero ((by norm_num : (1 : K) ≠ 0)) (hc2)) (by norm_num : (1 : K) ≠ 0) (.XR) (.XL) hcM0.1 hcM0.2.1
    (-v₁ + 1) 0 _ _ (by b1_om) (by b1_om) hcM0.2.2.1 hcM0.2.2.2
  have hcM1 := c3a_eq32_M1_cond v₁ v₂ v₃ hc1 hc2 hv1 hv3 hv_nz1
  have hM1 := mkB1CurveBlockD_xtK hF₀ hF₁ hF₂ hF₃ 7 (by b1_om) (-v₁ + 1) (-1) 1 (by b1_om) 0 1
    (C_k := (((2 : K)) / (c₂))) (A_k := (1 : K)) (div_ne_zero ((by norm_num : (2 : K) ≠ 0)) (hc2)) (by norm_num : (1 : K) ≠ 0) (.XR) (.XL) hcM1.1 hcM1.2.1
    (-v₁ + 1) 0 _ _ (by b1_om) (by b1_om) hcM1.2.2.1 hcM1.2.2.2
  have hcM2 := c3a_eq32_M2_cond v₁ v₂ v₃ hc1 hc2 hv1 hv3 hv_nz1
  have hM2 := mkB1CurveBlockD_xtK hF₀ hF₁ hF₂ hF₃ 7 (by b1_om) (-v₁ + 1) (-1) 1 (by b1_om) 0 1
    (C_k := (((1 : K)) / (c₂))) (A_k := (2 : K)) (div_ne_zero ((by norm_num : (1 : K) ≠ 0)) (hc2)) (by norm_num : (2 : K) ≠ 0) (.XR) (.XL) hcM2.1 hcM2.2.1
    (-v₁ + 1) 0 _ _ (by b1_om) (by b1_om) hcM2.2.2.1 hcM2.2.2.2
  have hcM3 := c3a_eq32_M3_cond v₁ v₂ v₃ hc1 hc2 hv1 hv3 hv_nz1
  have hM3 := mkB1CurveBlockD_xtK hF₀ hF₁ hF₂ hF₃ 7 (by b1_om) (-v₁ + 1) (-1) 1 (by b1_om) 0 1
    (C_k := (((3 : K)) / (c₂))) (A_k := (1 : K)) (div_ne_zero ((by norm_num : (3 : K) ≠ 0)) (hc2)) (by norm_num : (1 : K) ≠ 0) (.XR) (.XL) hcM3.1 hcM3.2.1
    (-v₁ + 1) 0 _ _ (by b1_om) (by b1_om) hcM3.2.2.1 hcM3.2.2.2
  have hcM4 := c3a_eq32_M4_cond v₁ v₂ v₃ hc1 hc2 hv1 hv3 hv_nz1
  have hM4 := mkB1CurveBlockD_xtK hF₀ hF₁ hF₂ hF₃ 7 (by b1_om) (-v₁ + 1) (-1) 1 (by b1_om) 0 1
    (C_k := (((1 : K)) / (c₂))) (A_k := (3 : K)) (div_ne_zero ((by norm_num : (1 : K) ≠ 0)) (hc2)) (by norm_num : (3 : K) ≠ 0) (.XR) (.XL) hcM4.1 hcM4.2.1
    (-v₁ + 1) 0 _ _ (by b1_om) (by b1_om) hcM4.2.2.1 hcM4.2.2.2
  have hcM5 := c3a_eq32_M5_cond v₁ v₂ v₃ hc1 hc2 hv1 hv3 hv_nz1
  have hM5 := mkB1CurveBlockD_xtK hF₀ hF₁ hF₂ hF₃ 7 (by b1_om) (-v₁ + 1) (-1) 1 (by b1_om) 0 1
    (C_k := (((2 : K)) / (c₂))) (A_k := (3 : K)) (div_ne_zero ((by norm_num : (2 : K) ≠ 0)) (hc2)) (by norm_num : (3 : K) ≠ 0) (.XR) (.XL) hcM5.1 hcM5.2.1
    (-v₁ + 1) 0 _ _ (by b1_om) (by b1_om) hcM5.2.2.1 hcM5.2.2.2
  have hL0 := b1_step_ord_xt_staged hF₀ hF₁ hF₂ hF₃ hM0.2.2 hM1.2.2 hM2.2.2 _ _ _ _ _ (c3a_eq32_L0_cond v₁ v₂ v₃ hc1 hc2 hv1 hv3 hv_nz1)
  have hL1 := b1_step_ord_xt_staged hF₀ hF₁ hF₂ hF₃ hL0.2.1 hM3.2.2 hM4.2.2 _ _ _ _ _ (c3a_eq32_L1_cond v₁ v₂ v₃ hc1 hc2 hv1 hv3 hv_nz1)
  have hL2 := b1_step_ord_xt_staged hF₀ hF₁ hF₂ hF₃ hL0.2.2.1 hL1.2.2.1 hM5.2.2 _ _ _ _ _ (c3a_eq32_L2_cond v₁ v₂ v₃ hc1 hc2 hv1 hv3 hv_nz1)
  have hL3 := b1_step_ord_xt_staged hF₀ hF₁ hF₂ hF₃ hL0.2.2.2 hL1.2.2.2 hL2.2.2.2 _ _ _ _ _ (c3a_eq32_L3_cond v₁ v₂ v₃ hc1 hc2 hv1 hv3 hv_nz1)
  have hR0 := b1_step_ord_xt_staged hF₀ hF₁ hF₂ hF₃ hM2.2.2 hM4.2.2 hM5.2.2 _ _ _ _ _ (c3a_eq32_R0_cond v₁ v₂ v₃ hc1 hc2 hv1 hv3 hv_nz1)
  have hR1 := b1_step_ord_xt_staged hF₀ hF₁ hF₂ hF₃ hM1.2.2 hM3.2.2 hR0.2.2.2 _ _ _ _ _ (c3a_eq32_R1_cond v₁ v₂ v₃ hc1 hc2 hv1 hv3 hv_nz1)
  have hR2 := b1_step_ord_xt_staged hF₀ hF₁ hF₂ hF₃ hM0.2.2 hR1.2.2.1 hR0.2.2.1 _ _ _ _ _ (c3a_eq32_R2_cond v₁ v₂ v₃ hc1 hc2 hv1 hv3 hv_nz1)
  have hR3 := b1_step_ord_xt_staged hF₀ hF₁ hF₂ hF₃ hR2.2.1 hR1.2.1 hR0.2.1 _ _ _ _ _ (c3a_eq32_R3_cond v₁ v₂ v₃ hc1 hc2 hv1 hv3 hv_nz1)
  refine finish_xt_chamber ⟨hM0.1, hM0.2.1⟩ ⟨hM1.1, hM1.2.1⟩ ⟨hM2.1, hM2.2.1⟩
    ⟨hM3.1, hM3.2.1⟩ ⟨hM4.1, hM4.2.1⟩ ⟨hM5.1, hM5.2.1⟩
    hL0.1 hL1.1 hL2.1 hL3.1 hR0.1 hR1.1 hR2.1 hR3.1 0 0 1 ?_
  simp only [leftPath, rightPath, step₁₂₃, step₁₂₄, step₁₃₄, step₂₃₄, onTriple, readTriple,
    Function.update_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Fin.isValue, Fin.reduceEq, ↓reduceIte]
  exact pgl2_of_jet_neK hL1.2.1 hR3.2.1 0 1 (.TE 0) (by b1_om) (by
    clear hM0 hM1 hM2 hM3 hM4 hM5 hL0 hL1 hL2 hL3 hR0 hR1 hR2 hR3 hcM0 hcM1 hcM2 hcM3 hcM4 hcM5
    try generalize h__d1 : ((v₁ : K) - (1 : K)) = d__1 at *
    exact ⟨by b1_om, by b1_om, by b1_zto, by b1_nz_goal (div_ne_zero (hc2) (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (54 : K) ≠ 0)) hv_nz1) hc1) hc1))⟩)

end IntegrableSystems.Simplex.ThreeFold.ClassB1PlaneB2c
