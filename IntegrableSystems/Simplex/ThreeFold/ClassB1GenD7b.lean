module

public import IntegrableSystems.Simplex.ThreeFold.ClassB1Staged

@[expose] public section

namespace IntegrableSystems.Simplex.ThreeFold.ClassB1GenD7b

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
private theorem c1b_Bm_gt2_s0b_M0_cond {K : Type u} [Field K] [CharZero K]
    (v₁ v₂ v₃ : ℤ) {c₁ c₂ s : K}
    (hc1 : c₁ ≠ 0) (hc2 : c₂ ≠ 0) (hs : s ≠ 0)
    (hv2 : v₂ ≤ -2)
    (hv3 : v₃ ≠ 0)
    (hlo : -2 * v₂ - 1 < v₃ - v₁)
    (hd3 : v₁ - 2 * v₃ + 1 ≠ 0)
    (hacc : 2 * v₁ - 3 * v₂ - 1 ≠ 0)
    (hv_nz1 : ((v₁ : K) - ((2 : K) * (v₃ : K)) + (1 : K)) ≠ 0)
    (hv_nz2 : (v₃ : K) ≠ 0)
    (hv_nz3 : (((2 : K) * (v₁ : K)) - ((3 : K) * (v₂ : K)) - (1 : K)) ≠ 0)
    (hs_nz1 : (((18 : K) * s * (v₁ : K)) - ((9 : K) * s * (v₂ : K)) - ((27 : K) * s * (v₃ : K)) + ((9 : K) * s) + ((2 : K) * (v₃ : K))) ≠ 0)
    (hs_nz2 : (((42 : K) * s * (v₁ : K)) - ((9 : K) * s * (v₂ : K)) - ((9 : K) * s * (v₃ : K)) + ((33 : K) * s) - ((4 : K) * (v₁ : K)) + ((6 : K) * (v₂ : K)) + (2 : K)) ≠ 0) :
    XTCondQ (.XE (.TE 0)) 0 ((v₂) * 1 + (-v₂)) ⟨4, 0, [1]⟩ ⟨4, 0, [c₂ * ((((1 : K)) / (c₂)))]⟩ ∧
    XTCondQ (.XL) (match (.XE (.TE 0) : XTMode) with | .XL => 0 | .XR => (v₂) * 1 + (-v₂) | .XE _ => 0) ((v₃) * 1 + (-v₁ - 1))
      (xtAddJ (.XE (.TE 0)) ⟨4, 0, [1]⟩ ⟨4, 0, [c₂ * ((((1 : K)) / (c₂)))]⟩) ⟨4, 1, [s]⟩ ∧
    JPDivOK ⟨4, 0, [-((c₁) * ((((1 : K)) / (c₂))))]⟩ (xtAddJ (.XL) (xtAddJ (.XE (.TE 0)) ⟨4, 0, [1]⟩ ⟨4, 0, [c₂ * ((((1 : K)) / (c₂)))]⟩) ⟨4, 1, [s]⟩) ⟨2, 0, [(((-c₁)) / ((2 : K) * c₂))]⟩ ∧
    JPDivOK (jpMul ⟨4, 1, [s]⟩ ⟨2, 0, [(((-c₁)) / ((2 : K) * c₂))]⟩) ⟨4, 0, [(((1 : K)) / (c₂))]⟩ ⟨2, 1, [(((-c₁ * s)) / ((2 : K)))]⟩ := by
  try generalize h__d5 : (((42 : K) * s * (v₁ : K)) - ((9 : K) * s * (v₂ : K)) - ((9 : K) * s * (v₃ : K)) + ((33 : K) * s) - ((4 : K) * (v₁ : K)) + ((6 : K) * (v₂ : K)) + (2 : K)) = d__5 at *
  try generalize h__d4 : (((18 : K) * s * (v₁ : K)) - ((9 : K) * s * (v₂ : K)) - ((27 : K) * s * (v₃ : K)) + ((9 : K) * s) + ((2 : K) * (v₃ : K))) = d__4 at *
  try generalize h__d3 : (((2 : K) * (v₁ : K)) - ((3 : K) * (v₂ : K)) - (1 : K)) = d__3 at *
  try generalize h__d1 : ((v₁ : K) - ((2 : K) * (v₃ : K)) + (1 : K)) = d__1 at *
  refine ⟨⟨by b1_om, by b1_om, by b1_om, by b1_zto, by b1_nz_goal (by norm_num : (2 : K) ≠ 0)⟩, (by b1_om),
    ⟨by b1_om, by b1_nz_goal (by norm_num : (2 : K) ≠ 0), by b1_om, by b1_om, by b1_eq⟩,
    ⟨by b1_om, by b1_nz_goal (div_ne_zero ((by norm_num : (1 : K) ≠ 0)) (hc2)), by b1_om, by b1_om, by b1_eq⟩⟩

set_option linter.unusedVariables false in
private theorem c1b_Bm_gt2_s0b_M1_cond {K : Type u} [Field K] [CharZero K]
    (v₁ v₂ v₃ : ℤ) {c₁ c₂ s : K}
    (hc1 : c₁ ≠ 0) (hc2 : c₂ ≠ 0) (hs : s ≠ 0)
    (hv2 : v₂ ≤ -2)
    (hv3 : v₃ ≠ 0)
    (hlo : -2 * v₂ - 1 < v₃ - v₁)
    (hd3 : v₁ - 2 * v₃ + 1 ≠ 0)
    (hacc : 2 * v₁ - 3 * v₂ - 1 ≠ 0)
    (hv_nz1 : ((v₁ : K) - ((2 : K) * (v₃ : K)) + (1 : K)) ≠ 0)
    (hv_nz2 : (v₃ : K) ≠ 0)
    (hv_nz3 : (((2 : K) * (v₁ : K)) - ((3 : K) * (v₂ : K)) - (1 : K)) ≠ 0)
    (hs_nz1 : (((18 : K) * s * (v₁ : K)) - ((9 : K) * s * (v₂ : K)) - ((27 : K) * s * (v₃ : K)) + ((9 : K) * s) + ((2 : K) * (v₃ : K))) ≠ 0)
    (hs_nz2 : (((42 : K) * s * (v₁ : K)) - ((9 : K) * s * (v₂ : K)) - ((9 : K) * s * (v₃ : K)) + ((33 : K) * s) - ((4 : K) * (v₁ : K)) + ((6 : K) * (v₂ : K)) + (2 : K)) ≠ 0) :
    XTCondQ (.XE (.TE 0)) 0 ((v₂) * 1 + (-v₂)) ⟨4, 0, [1]⟩ ⟨4, 0, [c₂ * ((((2 : K)) / (c₂)))]⟩ ∧
    XTCondQ (.XL) (match (.XE (.TE 0) : XTMode) with | .XL => 0 | .XR => (v₂) * 1 + (-v₂) | .XE _ => 0) ((v₃) * 1 + (-v₁ - 1))
      (xtAddJ (.XE (.TE 0)) ⟨4, 0, [1]⟩ ⟨4, 0, [c₂ * ((((2 : K)) / (c₂)))]⟩) ⟨4, 1, [(1 : K)]⟩ ∧
    JPDivOK ⟨4, 0, [-((c₁) * ((((2 : K)) / (c₂))))]⟩ (xtAddJ (.XL) (xtAddJ (.XE (.TE 0)) ⟨4, 0, [1]⟩ ⟨4, 0, [c₂ * ((((2 : K)) / (c₂)))]⟩) ⟨4, 1, [(1 : K)]⟩) ⟨2, 0, [(((-(2 : K) * c₁)) / ((3 : K) * c₂))]⟩ ∧
    JPDivOK (jpMul ⟨4, 1, [(1 : K)]⟩ ⟨2, 0, [(((-(2 : K) * c₁)) / ((3 : K) * c₂))]⟩) ⟨4, 0, [(((2 : K)) / (c₂))]⟩ ⟨2, 1, [(((-c₁)) / ((3 : K)))]⟩ := by
  try generalize h__d5 : (((42 : K) * s * (v₁ : K)) - ((9 : K) * s * (v₂ : K)) - ((9 : K) * s * (v₃ : K)) + ((33 : K) * s) - ((4 : K) * (v₁ : K)) + ((6 : K) * (v₂ : K)) + (2 : K)) = d__5 at *
  try generalize h__d4 : (((18 : K) * s * (v₁ : K)) - ((9 : K) * s * (v₂ : K)) - ((27 : K) * s * (v₃ : K)) + ((9 : K) * s) + ((2 : K) * (v₃ : K))) = d__4 at *
  try generalize h__d3 : (((2 : K) * (v₁ : K)) - ((3 : K) * (v₂ : K)) - (1 : K)) = d__3 at *
  try generalize h__d1 : ((v₁ : K) - ((2 : K) * (v₃ : K)) + (1 : K)) = d__1 at *
  refine ⟨⟨by b1_om, by b1_om, by b1_om, by b1_zto, by b1_nz_goal (by norm_num : (3 : K) ≠ 0)⟩, (by b1_om),
    ⟨by b1_om, by b1_nz_goal (by norm_num : (3 : K) ≠ 0), by b1_om, by b1_om, by b1_eq⟩,
    ⟨by b1_om, by b1_nz_goal (div_ne_zero ((by norm_num : (2 : K) ≠ 0)) (hc2)), by b1_om, by b1_om, by b1_eq⟩⟩

set_option linter.unusedVariables false in
private theorem c1b_Bm_gt2_s0b_M2_cond {K : Type u} [Field K] [CharZero K]
    (v₁ v₂ v₃ : ℤ) {c₁ c₂ s : K}
    (hc1 : c₁ ≠ 0) (hc2 : c₂ ≠ 0) (hs : s ≠ 0)
    (hv2 : v₂ ≤ -2)
    (hv3 : v₃ ≠ 0)
    (hlo : -2 * v₂ - 1 < v₃ - v₁)
    (hd3 : v₁ - 2 * v₃ + 1 ≠ 0)
    (hacc : 2 * v₁ - 3 * v₂ - 1 ≠ 0)
    (hv_nz1 : ((v₁ : K) - ((2 : K) * (v₃ : K)) + (1 : K)) ≠ 0)
    (hv_nz2 : (v₃ : K) ≠ 0)
    (hv_nz3 : (((2 : K) * (v₁ : K)) - ((3 : K) * (v₂ : K)) - (1 : K)) ≠ 0)
    (hs_nz1 : (((18 : K) * s * (v₁ : K)) - ((9 : K) * s * (v₂ : K)) - ((27 : K) * s * (v₃ : K)) + ((9 : K) * s) + ((2 : K) * (v₃ : K))) ≠ 0)
    (hs_nz2 : (((42 : K) * s * (v₁ : K)) - ((9 : K) * s * (v₂ : K)) - ((9 : K) * s * (v₃ : K)) + ((33 : K) * s) - ((4 : K) * (v₁ : K)) + ((6 : K) * (v₂ : K)) + (2 : K)) ≠ 0) :
    XTCondQ (.XE (.TE 0)) 0 ((v₂) * 1 + (-v₂)) ⟨4, 0, [1]⟩ ⟨4, 0, [c₂ * ((((1 : K)) / (c₂)))]⟩ ∧
    XTCondQ (.XL) (match (.XE (.TE 0) : XTMode) with | .XL => 0 | .XR => (v₂) * 1 + (-v₂) | .XE _ => 0) ((v₃) * 1 + (-v₁ - 1))
      (xtAddJ (.XE (.TE 0)) ⟨4, 0, [1]⟩ ⟨4, 0, [c₂ * ((((1 : K)) / (c₂)))]⟩) ⟨4, 1, [(2 : K)]⟩ ∧
    JPDivOK ⟨4, 0, [-((c₁) * ((((1 : K)) / (c₂))))]⟩ (xtAddJ (.XL) (xtAddJ (.XE (.TE 0)) ⟨4, 0, [1]⟩ ⟨4, 0, [c₂ * ((((1 : K)) / (c₂)))]⟩) ⟨4, 1, [(2 : K)]⟩) ⟨2, 0, [(((-c₁)) / ((2 : K) * c₂))]⟩ ∧
    JPDivOK (jpMul ⟨4, 1, [(2 : K)]⟩ ⟨2, 0, [(((-c₁)) / ((2 : K) * c₂))]⟩) ⟨4, 0, [(((1 : K)) / (c₂))]⟩ ⟨2, 1, [(-c₁)]⟩ := by
  try generalize h__d5 : (((42 : K) * s * (v₁ : K)) - ((9 : K) * s * (v₂ : K)) - ((9 : K) * s * (v₃ : K)) + ((33 : K) * s) - ((4 : K) * (v₁ : K)) + ((6 : K) * (v₂ : K)) + (2 : K)) = d__5 at *
  try generalize h__d4 : (((18 : K) * s * (v₁ : K)) - ((9 : K) * s * (v₂ : K)) - ((27 : K) * s * (v₃ : K)) + ((9 : K) * s) + ((2 : K) * (v₃ : K))) = d__4 at *
  try generalize h__d3 : (((2 : K) * (v₁ : K)) - ((3 : K) * (v₂ : K)) - (1 : K)) = d__3 at *
  try generalize h__d1 : ((v₁ : K) - ((2 : K) * (v₃ : K)) + (1 : K)) = d__1 at *
  refine ⟨⟨by b1_om, by b1_om, by b1_om, by b1_zto, by b1_nz_goal (by norm_num : (2 : K) ≠ 0)⟩, (by b1_om),
    ⟨by b1_om, by b1_nz_goal (by norm_num : (2 : K) ≠ 0), by b1_om, by b1_om, by b1_eq⟩,
    ⟨by b1_om, by b1_nz_goal (div_ne_zero ((by norm_num : (1 : K) ≠ 0)) (hc2)), by b1_om, by b1_om, by b1_eq⟩⟩

set_option linter.unusedVariables false in
private theorem c1b_Bm_gt2_s0b_M3_cond {K : Type u} [Field K] [CharZero K]
    (v₁ v₂ v₃ : ℤ) {c₁ c₂ s : K}
    (hc1 : c₁ ≠ 0) (hc2 : c₂ ≠ 0) (hs : s ≠ 0)
    (hv2 : v₂ ≤ -2)
    (hv3 : v₃ ≠ 0)
    (hlo : -2 * v₂ - 1 < v₃ - v₁)
    (hd3 : v₁ - 2 * v₃ + 1 ≠ 0)
    (hacc : 2 * v₁ - 3 * v₂ - 1 ≠ 0)
    (hv_nz1 : ((v₁ : K) - ((2 : K) * (v₃ : K)) + (1 : K)) ≠ 0)
    (hv_nz2 : (v₃ : K) ≠ 0)
    (hv_nz3 : (((2 : K) * (v₁ : K)) - ((3 : K) * (v₂ : K)) - (1 : K)) ≠ 0)
    (hs_nz1 : (((18 : K) * s * (v₁ : K)) - ((9 : K) * s * (v₂ : K)) - ((27 : K) * s * (v₃ : K)) + ((9 : K) * s) + ((2 : K) * (v₃ : K))) ≠ 0)
    (hs_nz2 : (((42 : K) * s * (v₁ : K)) - ((9 : K) * s * (v₂ : K)) - ((9 : K) * s * (v₃ : K)) + ((33 : K) * s) - ((4 : K) * (v₁ : K)) + ((6 : K) * (v₂ : K)) + (2 : K)) ≠ 0) :
    XTCondQ (.XE (.TE 0)) 0 ((v₂) * 1 + (-v₂)) ⟨4, 0, [1]⟩ ⟨4, 0, [c₂ * ((((3 : K)) / (c₂)))]⟩ ∧
    XTCondQ (.XL) (match (.XE (.TE 0) : XTMode) with | .XL => 0 | .XR => (v₂) * 1 + (-v₂) | .XE _ => 0) ((v₃) * 1 + (-v₁ - 1))
      (xtAddJ (.XE (.TE 0)) ⟨4, 0, [1]⟩ ⟨4, 0, [c₂ * ((((3 : K)) / (c₂)))]⟩) ⟨4, 1, [(1 : K)]⟩ ∧
    JPDivOK ⟨4, 0, [-((c₁) * ((((3 : K)) / (c₂))))]⟩ (xtAddJ (.XL) (xtAddJ (.XE (.TE 0)) ⟨4, 0, [1]⟩ ⟨4, 0, [c₂ * ((((3 : K)) / (c₂)))]⟩) ⟨4, 1, [(1 : K)]⟩) ⟨2, 0, [(((-(3 : K) * c₁)) / ((4 : K) * c₂))]⟩ ∧
    JPDivOK (jpMul ⟨4, 1, [(1 : K)]⟩ ⟨2, 0, [(((-(3 : K) * c₁)) / ((4 : K) * c₂))]⟩) ⟨4, 0, [(((3 : K)) / (c₂))]⟩ ⟨2, 1, [(((-c₁)) / ((4 : K)))]⟩ := by
  try generalize h__d5 : (((42 : K) * s * (v₁ : K)) - ((9 : K) * s * (v₂ : K)) - ((9 : K) * s * (v₃ : K)) + ((33 : K) * s) - ((4 : K) * (v₁ : K)) + ((6 : K) * (v₂ : K)) + (2 : K)) = d__5 at *
  try generalize h__d4 : (((18 : K) * s * (v₁ : K)) - ((9 : K) * s * (v₂ : K)) - ((27 : K) * s * (v₃ : K)) + ((9 : K) * s) + ((2 : K) * (v₃ : K))) = d__4 at *
  try generalize h__d3 : (((2 : K) * (v₁ : K)) - ((3 : K) * (v₂ : K)) - (1 : K)) = d__3 at *
  try generalize h__d1 : ((v₁ : K) - ((2 : K) * (v₃ : K)) + (1 : K)) = d__1 at *
  refine ⟨⟨by b1_om, by b1_om, by b1_om, by b1_zto, by b1_nz_goal (by norm_num : (4 : K) ≠ 0)⟩, (by b1_om),
    ⟨by b1_om, by b1_nz_goal (by norm_num : (4 : K) ≠ 0), by b1_om, by b1_om, by b1_eq⟩,
    ⟨by b1_om, by b1_nz_goal (div_ne_zero ((by norm_num : (3 : K) ≠ 0)) (hc2)), by b1_om, by b1_om, by b1_eq⟩⟩

set_option linter.unusedVariables false in
private theorem c1b_Bm_gt2_s0b_M4_cond {K : Type u} [Field K] [CharZero K]
    (v₁ v₂ v₃ : ℤ) {c₁ c₂ s : K}
    (hc1 : c₁ ≠ 0) (hc2 : c₂ ≠ 0) (hs : s ≠ 0)
    (hv2 : v₂ ≤ -2)
    (hv3 : v₃ ≠ 0)
    (hlo : -2 * v₂ - 1 < v₃ - v₁)
    (hd3 : v₁ - 2 * v₃ + 1 ≠ 0)
    (hacc : 2 * v₁ - 3 * v₂ - 1 ≠ 0)
    (hv_nz1 : ((v₁ : K) - ((2 : K) * (v₃ : K)) + (1 : K)) ≠ 0)
    (hv_nz2 : (v₃ : K) ≠ 0)
    (hv_nz3 : (((2 : K) * (v₁ : K)) - ((3 : K) * (v₂ : K)) - (1 : K)) ≠ 0)
    (hs_nz1 : (((18 : K) * s * (v₁ : K)) - ((9 : K) * s * (v₂ : K)) - ((27 : K) * s * (v₃ : K)) + ((9 : K) * s) + ((2 : K) * (v₃ : K))) ≠ 0)
    (hs_nz2 : (((42 : K) * s * (v₁ : K)) - ((9 : K) * s * (v₂ : K)) - ((9 : K) * s * (v₃ : K)) + ((33 : K) * s) - ((4 : K) * (v₁ : K)) + ((6 : K) * (v₂ : K)) + (2 : K)) ≠ 0) :
    XTCondQ (.XE (.TE 0)) 0 ((v₂) * 1 + (-v₂)) ⟨4, 0, [1]⟩ ⟨4, 0, [c₂ * ((((1 : K)) / (c₂)))]⟩ ∧
    XTCondQ (.XL) (match (.XE (.TE 0) : XTMode) with | .XL => 0 | .XR => (v₂) * 1 + (-v₂) | .XE _ => 0) ((v₃) * 1 + (-v₁ - 1))
      (xtAddJ (.XE (.TE 0)) ⟨4, 0, [1]⟩ ⟨4, 0, [c₂ * ((((1 : K)) / (c₂)))]⟩) ⟨4, 1, [(3 : K)]⟩ ∧
    JPDivOK ⟨4, 0, [-((c₁) * ((((1 : K)) / (c₂))))]⟩ (xtAddJ (.XL) (xtAddJ (.XE (.TE 0)) ⟨4, 0, [1]⟩ ⟨4, 0, [c₂ * ((((1 : K)) / (c₂)))]⟩) ⟨4, 1, [(3 : K)]⟩) ⟨2, 0, [(((-c₁)) / ((2 : K) * c₂))]⟩ ∧
    JPDivOK (jpMul ⟨4, 1, [(3 : K)]⟩ ⟨2, 0, [(((-c₁)) / ((2 : K) * c₂))]⟩) ⟨4, 0, [(((1 : K)) / (c₂))]⟩ ⟨2, 1, [(((-(3 : K) * c₁)) / ((2 : K)))]⟩ := by
  try generalize h__d5 : (((42 : K) * s * (v₁ : K)) - ((9 : K) * s * (v₂ : K)) - ((9 : K) * s * (v₃ : K)) + ((33 : K) * s) - ((4 : K) * (v₁ : K)) + ((6 : K) * (v₂ : K)) + (2 : K)) = d__5 at *
  try generalize h__d4 : (((18 : K) * s * (v₁ : K)) - ((9 : K) * s * (v₂ : K)) - ((27 : K) * s * (v₃ : K)) + ((9 : K) * s) + ((2 : K) * (v₃ : K))) = d__4 at *
  try generalize h__d3 : (((2 : K) * (v₁ : K)) - ((3 : K) * (v₂ : K)) - (1 : K)) = d__3 at *
  try generalize h__d1 : ((v₁ : K) - ((2 : K) * (v₃ : K)) + (1 : K)) = d__1 at *
  refine ⟨⟨by b1_om, by b1_om, by b1_om, by b1_zto, by b1_nz_goal (by norm_num : (2 : K) ≠ 0)⟩, (by b1_om),
    ⟨by b1_om, by b1_nz_goal (by norm_num : (2 : K) ≠ 0), by b1_om, by b1_om, by b1_eq⟩,
    ⟨by b1_om, by b1_nz_goal (div_ne_zero ((by norm_num : (1 : K) ≠ 0)) (hc2)), by b1_om, by b1_om, by b1_eq⟩⟩

set_option linter.unusedVariables false in
private theorem c1b_Bm_gt2_s0b_M5_cond {K : Type u} [Field K] [CharZero K]
    (v₁ v₂ v₃ : ℤ) {c₁ c₂ s : K}
    (hc1 : c₁ ≠ 0) (hc2 : c₂ ≠ 0) (hs : s ≠ 0)
    (hv2 : v₂ ≤ -2)
    (hv3 : v₃ ≠ 0)
    (hlo : -2 * v₂ - 1 < v₃ - v₁)
    (hd3 : v₁ - 2 * v₃ + 1 ≠ 0)
    (hacc : 2 * v₁ - 3 * v₂ - 1 ≠ 0)
    (hv_nz1 : ((v₁ : K) - ((2 : K) * (v₃ : K)) + (1 : K)) ≠ 0)
    (hv_nz2 : (v₃ : K) ≠ 0)
    (hv_nz3 : (((2 : K) * (v₁ : K)) - ((3 : K) * (v₂ : K)) - (1 : K)) ≠ 0)
    (hs_nz1 : (((18 : K) * s * (v₁ : K)) - ((9 : K) * s * (v₂ : K)) - ((27 : K) * s * (v₃ : K)) + ((9 : K) * s) + ((2 : K) * (v₃ : K))) ≠ 0)
    (hs_nz2 : (((42 : K) * s * (v₁ : K)) - ((9 : K) * s * (v₂ : K)) - ((9 : K) * s * (v₃ : K)) + ((33 : K) * s) - ((4 : K) * (v₁ : K)) + ((6 : K) * (v₂ : K)) + (2 : K)) ≠ 0) :
    XTCondQ (.XE (.TE 0)) 0 ((v₂) * 1 + (-v₂)) ⟨4, 0, [1]⟩ ⟨4, 0, [c₂ * ((((2 : K)) / (c₂)))]⟩ ∧
    XTCondQ (.XL) (match (.XE (.TE 0) : XTMode) with | .XL => 0 | .XR => (v₂) * 1 + (-v₂) | .XE _ => 0) ((v₃) * 1 + (-v₁ - 1))
      (xtAddJ (.XE (.TE 0)) ⟨4, 0, [1]⟩ ⟨4, 0, [c₂ * ((((2 : K)) / (c₂)))]⟩) ⟨4, 1, [(3 : K)]⟩ ∧
    JPDivOK ⟨4, 0, [-((c₁) * ((((2 : K)) / (c₂))))]⟩ (xtAddJ (.XL) (xtAddJ (.XE (.TE 0)) ⟨4, 0, [1]⟩ ⟨4, 0, [c₂ * ((((2 : K)) / (c₂)))]⟩) ⟨4, 1, [(3 : K)]⟩) ⟨2, 0, [(((-(2 : K) * c₁)) / ((3 : K) * c₂))]⟩ ∧
    JPDivOK (jpMul ⟨4, 1, [(3 : K)]⟩ ⟨2, 0, [(((-(2 : K) * c₁)) / ((3 : K) * c₂))]⟩) ⟨4, 0, [(((2 : K)) / (c₂))]⟩ ⟨2, 1, [(-c₁)]⟩ := by
  try generalize h__d5 : (((42 : K) * s * (v₁ : K)) - ((9 : K) * s * (v₂ : K)) - ((9 : K) * s * (v₃ : K)) + ((33 : K) * s) - ((4 : K) * (v₁ : K)) + ((6 : K) * (v₂ : K)) + (2 : K)) = d__5 at *
  try generalize h__d4 : (((18 : K) * s * (v₁ : K)) - ((9 : K) * s * (v₂ : K)) - ((27 : K) * s * (v₃ : K)) + ((9 : K) * s) + ((2 : K) * (v₃ : K))) = d__4 at *
  try generalize h__d3 : (((2 : K) * (v₁ : K)) - ((3 : K) * (v₂ : K)) - (1 : K)) = d__3 at *
  try generalize h__d1 : ((v₁ : K) - ((2 : K) * (v₃ : K)) + (1 : K)) = d__1 at *
  refine ⟨⟨by b1_om, by b1_om, by b1_om, by b1_zto, by b1_nz_goal (by norm_num : (3 : K) ≠ 0)⟩, (by b1_om),
    ⟨by b1_om, by b1_nz_goal (by norm_num : (3 : K) ≠ 0), by b1_om, by b1_om, by b1_eq⟩,
    ⟨by b1_om, by b1_nz_goal (div_ne_zero ((by norm_num : (2 : K) ≠ 0)) (hc2)), by b1_om, by b1_om, by b1_eq⟩⟩

set_option linter.unusedVariables false in
set_option maxHeartbeats 2400000 in
private theorem c1b_Bm_gt2_s0b_L0_cond {K : Type u} [Field K] [CharZero K]
    (v₁ v₂ v₃ : ℤ) {c₁ c₂ s : K}
    (hc1 : c₁ ≠ 0) (hc2 : c₂ ≠ 0) (hs : s ≠ 0)
    (hv2 : v₂ ≤ -2)
    (hv3 : v₃ ≠ 0)
    (hlo : -2 * v₂ - 1 < v₃ - v₁)
    (hd3 : v₁ - 2 * v₃ + 1 ≠ 0)
    (hacc : 2 * v₁ - 3 * v₂ - 1 ≠ 0)
    (hv_nz1 : ((v₁ : K) - ((2 : K) * (v₃ : K)) + (1 : K)) ≠ 0)
    (hv_nz2 : (v₃ : K) ≠ 0)
    (hv_nz3 : (((2 : K) * (v₁ : K)) - ((3 : K) * (v₂ : K)) - (1 : K)) ≠ 0)
    (hs_nz1 : (((18 : K) * s * (v₁ : K)) - ((9 : K) * s * (v₂ : K)) - ((27 : K) * s * (v₃ : K)) + ((9 : K) * s) + ((2 : K) * (v₃ : K))) ≠ 0)
    (hs_nz2 : (((42 : K) * s * (v₁ : K)) - ((9 : K) * s * (v₂ : K)) - ((9 : K) * s * (v₃ : K)) + ((33 : K) * s) - ((4 : K) * (v₁ : K)) + ((6 : K) * (v₂ : K)) + (2 : K)) ≠ 0) :
    B1StepStgCond ⟨.XE (.TL), .XR, .XE (.TL), .XL, .XL, .XE (.TR), .XL, .XL, .XL, .XE (.TE 0), .XL, .XR, .XR, .XL, .XE (.TE 0), .XL⟩ (v₁) (v₂) (v₃) (c₁) c₂
      ⟨(-v₁ - 1), 0, (-v₂), (v₁ - v₂)⟩ ⟨(-v₁ - 1), 0, (-v₂), (v₁ - v₂)⟩ ⟨(-v₁ - 1), 0, (-v₂), (v₁ - v₂)⟩
      ⟨⟨4, 1, [s]⟩, ⟨2, 1, [(((-c₁ * s)) / ((2 : K)))]⟩, ⟨4, 0, [(((1 : K)) / (c₂))]⟩, ⟨2, 0, [(((-c₁)) / ((2 : K) * c₂))]⟩⟩
      ⟨⟨4, 1, [(1 : K)]⟩, ⟨2, 1, [(((-c₁)) / ((3 : K)))]⟩, ⟨4, 0, [(((2 : K)) / (c₂))]⟩, ⟨2, 0, [(((-(2 : K) * c₁)) / ((3 : K) * c₂))]⟩⟩
      ⟨⟨4, 1, [(2 : K)]⟩, ⟨2, 1, [(-c₁)]⟩, ⟨4, 0, [(((1 : K)) / (c₂))]⟩, ⟨2, 0, [(((-c₁)) / ((2 : K) * c₂))]⟩⟩
      ⟨(-2 * v₁ + v₃ - 2), (-v₁ + v₃ - 1), (-v₁ - v₂ + v₃ - 1), (-v₂ + v₃ - 1)⟩ ⟨(-v₃), (v₁ + v₂ - v₃ + 2), (-2 * v₂ - 1), (v₁ - v₂)⟩ ⟨(-v₃), (v₁ - v₃ + 1), (-v₂), (v₁ - v₂)⟩
      ⟨⟨2, 1, [(((-c₁ * s)) / ((2 : K) * c₂))]⟩,
       ⟨2, 1, [(((-(2 : K) * c₁)) / ((3 : K) * c₂))]⟩,
       ⟨2, 1, [(((-c₁)) / (c₂))]⟩,
       ⟨2, 2, [s]⟩,
       ⟨2, 1, [(((2 : K)) / (c₂)), (((-(2 : K) * c₁ * s)) / (c₂))]⟩,
       ⟨2, 1, [(((-c₁ * s)) / (c₂ * c₂))]⟩,
       ⟨2, 0, [(((-c₁)) / ((2 : K) * c₂ * c₂)), (((c₁ * c₁ * s)) / ((2 : K) * c₂ * c₂))]⟩,
       ⟨2, 0, [(((c₁ * c₁)) / ((3 : K) * c₂ * c₂))]⟩,
       ⟨2, 3, [(((-c₁ * s)) / (c₂))]⟩,
       ⟨2, 1, [(((-c₁ * c₁ * c₁)) / ((3 : K) * c₂ * c₂ * c₂))]⟩,
       ⟨2, 2, [(((-c₁ * c₁ * c₁ * s)) / ((6 : K) * c₂ * c₂))]⟩,
       ⟨2, 3, [((((2 : K) * c₁ * c₁ * s)) / ((3 : K) * c₂))]⟩,
       ⟨2, 2, [(((-c₁ * c₁)) / ((3 : K) * c₂)), (((-c₁ * c₁ * c₁ * s)) / ((3 : K) * c₂))]⟩,
       ⟨2, 3, [(((-c₁ * c₁ * c₁ * s)) / ((3 : K) * c₂ * c₂ * c₂))]⟩,
       ⟨2, 2, [(((-c₁ * s)) / ((2 : K)))]⟩,
       ⟨2, 1, [(((-c₁)) / (c₂))]⟩,
       ⟨2, -1, [(((-c₂ * c₂)) / (c₁ * s)), (-c₂ * c₂)]⟩,
       ⟨2, 0, [(((-(2 : K) * c₁)) / ((3 : K)))]⟩,
       ⟨2, 0, [(1 : K), (-c₁ * s)]⟩,
       ⟨2, 0, [(1 : K), (c₁ * s)]⟩,
       ⟨2, 0, [(1 : K), (-c₁ * s)]⟩,
       ⟨2, 0, [c₁, (-(v₁ : K) * c₁ * c₁ * s)]⟩,
       ⟨1, 0, [c₂]⟩,
       ⟨1, 0, [(1 : K)]⟩,
       ⟨1, 0, [c₁]⟩,
       ⟨1, 0, [c₂]⟩,
       ⟨2, 0, [(1 : K), ((v₃ : K) * c₁ * s)]⟩,
       ⟨1, 0, [c₁]⟩,
       ⟨2, 0, [c₂, (-(v₂ : K) * c₁ * c₂ * s)]⟩,
       ⟨1, 0, [(1 : K)]⟩,
       ⟨2, 1, [((((2 : K) * c₁)) / (c₂)), (((-(2 : K) * (v₁ : K) * c₁ * c₁ * s - (2 : K) * c₁ * c₁ * s)) / (c₂))]⟩,
       ⟨1, 1, [(2 : K)]⟩,
       ⟨1, 2, [((((2 : K) * c₁)) / (c₂))]⟩,
       ⟨1, 1, [(((-c₁ * c₁ * s)) / (c₂ * c₂))]⟩,
       ⟨2, 0, [(1 : K)]⟩,
       ⟨1, 0, [(((c₁ * c₁)) / ((3 : K) * c₂ * c₂))]⟩,
       ⟨2, 0, [(((-c₁ * c₁ * c₁)) / ((6 : K) * c₂ * c₂ * c₂)), ((((v₂ : K) * c₁ * c₁ * c₁ * c₁ * s + c₁ * c₁ * c₁ * c₁ * s)) / ((6 : K) * c₂ * c₂ * c₂))]⟩,
       ⟨1, 0, [(((-c₁ * c₁)) / ((6 : K) * c₂ * c₂))]⟩,
       ⟨2, 0, [(((c₁ * c₁ * c₁)) / ((6 : K) * c₂ * c₂ * c₂)), (((-(v₂ : K) * c₁ * c₁ * c₁ * c₁ * s - c₁ * c₁ * c₁ * c₁ * s)) / ((6 : K) * c₂ * c₂ * c₂))]⟩,
       ⟨2, 1, [(((-c₁ * c₁ * c₁ * c₁)) / ((3 : K) * c₂ * c₂ * c₂ * c₂)), ((((v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s + (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s - (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s + (2 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s)) / ((3 : K) * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨2, 1, [(((-c₁ * c₁ * c₁ * c₁)) / ((3 : K) * c₂ * c₂ * c₂ * c₂)), ((((v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s + (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s + (2 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s)) / ((3 : K) * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨2, 1, [(((-c₁ * c₁ * c₁ * c₁)) / ((6 : K) * c₂ * c₂ * c₂ * c₂)), ((((v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s + c₁ * c₁ * c₁ * c₁ * c₁ * s)) / ((6 : K) * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 1, [(((-(2 : K) * c₁ * c₁ * c₁)) / ((3 : K) * c₂ * c₂ * c₂))]⟩,
       ⟨1, 1, [(((-(2 : K) * c₁ * c₁ * c₁)) / ((3 : K) * c₂ * c₂ * c₂))]⟩,
       ⟨2, 0, [(-(1 : K)), ((v₃ : K) * c₁ * s)]⟩,
       ⟨2, 0, [(((-(1 : K))) / ((2 : K))), (((-(v₁ : K) * c₁ * s + (v₃ : K) * c₁ * s - c₁ * s)) / ((2 : K)))]⟩,
       ⟨1, 0, [(((-(2 : K) * c₂)) / (c₁))]⟩,
       ⟨2, 0, [(-(1 : K)), (-(v₃ : K) * c₁ * s)]⟩,
       ⟨2, 0, [(-(2 : K)), ((2 : K) * (v₁ : K) * c₁ * s - (2 : K) * (v₃ : K) * c₁ * s + (2 : K) * c₁ * s)]⟩,
       ⟨1, 0, [(((-c₁)) / ((2 : K) * c₂))]⟩,
       ⟨⟨2, 2, [(-s), (-(v₃ : K) * c₁ * s * s)]⟩, ⟨2, 2, [(c₁ * s), (-(v₁ : K) * c₁ * c₁ * s * s + (v₃ : K) * c₁ * c₁ * s * s - c₁ * c₁ * s * s)]⟩, ⟨2, 1, [(((-(2 : K))) / (c₂)), (((-(2 : K) * (v₃ : K) * c₁ * s + (2 : K) * c₁ * s)) / (c₂))]⟩, ⟨2, 1, [((((2 : K) * c₁)) / (c₂)), (((-(2 : K) * (v₁ : K) * c₁ * c₁ * s + (2 : K) * (v₃ : K) * c₁ * c₁ * s - (2 : K) * c₁ * c₁ * s)) / (c₂))]⟩⟩,
       ⟨⟨1, 0, [(-(1 : K))]⟩, ⟨1, -1, [(((-c₂)) / ((2 : K) * s))]⟩, ⟨1, 1, [(((-c₁ * s)) / (c₂ * c₂))]⟩, ⟨1, 0, [(((-c₁)) / ((2 : K) * c₂))]⟩⟩,
       ⟨⟨1, 0, [(((-(1 : K))) / ((2 : K)))]⟩, ⟨1, 0, [((c₁) / ((3 : K)))]⟩, ⟨1, 0, [(((1 : K)) / (c₂))]⟩, ⟨1, 0, [(((-(2 : K) * c₁)) / ((3 : K) * c₂))]⟩⟩⟩ := by
  dsimp (config := { zeta := true, beta := true, iota := true, proj := true }) only [B1StepStgCond]
  try generalize h__d5 : (((42 : K) * s * (v₁ : K)) - ((9 : K) * s * (v₂ : K)) - ((9 : K) * s * (v₃ : K)) + ((33 : K) * s) - ((4 : K) * (v₁ : K)) + ((6 : K) * (v₂ : K)) + (2 : K)) = d__5 at *
  try generalize h__d4 : (((18 : K) * s * (v₁ : K)) - ((9 : K) * s * (v₂ : K)) - ((27 : K) * s * (v₃ : K)) + ((9 : K) * s) + ((2 : K) * (v₃ : K))) = d__4 at *
  try generalize h__d3 : (((2 : K) * (v₁ : K)) - ((3 : K) * (v₂ : K)) - (1 : K)) = d__3 at *
  try generalize h__d1 : ((v₁ : K) - ((2 : K) * (v₃ : K)) + (1 : K)) = d__1 at *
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
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_zto, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-2 : K) ≠ 0)) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (3 : K) ≠ 0)) hc2) hc2) hc2))⟩, by b1_jp,
      (by b1_om), by b1_jp⟩,
     ⟨⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (3 : K) ≠ 0)) hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (3 : K) ≠ 0)) hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (3 : K) ≠ 0)) hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (by norm_num : (-1 : K) ≠ 0), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero ((by norm_num : (-1 : K) ≠ 0)) ((by norm_num : (2 : K) ≠ 0))), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero ((by norm_num : (-2 : K) ≠ 0)) hc2) (hc1)), by b1_om, by b1_om, by b1_eq⟩,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp⟩⟩

set_option linter.unusedVariables false in
set_option maxHeartbeats 2400000 in
private theorem c1b_Bm_gt2_s0b_L1_cond {K : Type u} [Field K] [CharZero K]
    (v₁ v₂ v₃ : ℤ) {c₁ c₂ s : K}
    (hc1 : c₁ ≠ 0) (hc2 : c₂ ≠ 0) (hs : s ≠ 0)
    (hv2 : v₂ ≤ -2)
    (hv3 : v₃ ≠ 0)
    (hlo : -2 * v₂ - 1 < v₃ - v₁)
    (hd3 : v₁ - 2 * v₃ + 1 ≠ 0)
    (hacc : 2 * v₁ - 3 * v₂ - 1 ≠ 0)
    (hv_nz1 : ((v₁ : K) - ((2 : K) * (v₃ : K)) + (1 : K)) ≠ 0)
    (hv_nz2 : (v₃ : K) ≠ 0)
    (hv_nz3 : (((2 : K) * (v₁ : K)) - ((3 : K) * (v₂ : K)) - (1 : K)) ≠ 0)
    (hs_nz1 : (((18 : K) * s * (v₁ : K)) - ((9 : K) * s * (v₂ : K)) - ((27 : K) * s * (v₃ : K)) + ((9 : K) * s) + ((2 : K) * (v₃ : K))) ≠ 0)
    (hs_nz2 : (((42 : K) * s * (v₁ : K)) - ((9 : K) * s * (v₂ : K)) - ((9 : K) * s * (v₃ : K)) + ((33 : K) * s) - ((4 : K) * (v₁ : K)) + ((6 : K) * (v₂ : K)) + (2 : K)) ≠ 0) :
    B1StepStgCond ⟨.XE (.TL), .XR, .XE (.TL), .XL, .XL, .XE (.TR), .XL, .XL, .XL, .XL, .XL, .XR, .XR, .XL, .XE (.TE 1), .XL⟩ (v₁) (v₂) (v₃) (c₁) c₂
      ⟨(-2 * v₁ + v₃ - 2), (-v₁ + v₃ - 1), (-v₁ - v₂ + v₃ - 1), (-v₂ + v₃ - 1)⟩ ⟨(-v₁ - 1), 0, (-v₂), (v₁ - v₂)⟩ ⟨(-v₁ - 1), 0, (-v₂), (v₁ - v₂)⟩
      ⟨⟨2, 2, [(-s), (-(v₃ : K) * c₁ * s * s)]⟩, ⟨2, 2, [(c₁ * s), (-(v₁ : K) * c₁ * c₁ * s * s + (v₃ : K) * c₁ * c₁ * s * s - c₁ * c₁ * s * s)]⟩, ⟨2, 1, [(((-(2 : K))) / (c₂)), (((-(2 : K) * (v₃ : K) * c₁ * s + (2 : K) * c₁ * s)) / (c₂))]⟩, ⟨2, 1, [((((2 : K) * c₁)) / (c₂)), (((-(2 : K) * (v₁ : K) * c₁ * c₁ * s + (2 : K) * (v₃ : K) * c₁ * c₁ * s - (2 : K) * c₁ * c₁ * s)) / (c₂))]⟩⟩
      ⟨⟨4, 1, [(1 : K)]⟩, ⟨2, 1, [(((-c₁)) / ((4 : K)))]⟩, ⟨4, 0, [(((3 : K)) / (c₂))]⟩, ⟨2, 0, [(((-(3 : K) * c₁)) / ((4 : K) * c₂))]⟩⟩
      ⟨⟨4, 1, [(3 : K)]⟩, ⟨2, 1, [(((-(3 : K) * c₁)) / ((2 : K)))]⟩, ⟨4, 0, [(((1 : K)) / (c₂))]⟩, ⟨2, 0, [(((-c₁)) / ((2 : K) * c₂))]⟩⟩
      ⟨(-3 * v₁ + 2 * v₃ - 3), (-2 * v₁ + 2 * v₃ - 2), (-2 * v₁ - v₂ + 2 * v₃ - 2), (-v₁ - v₂ + 2 * v₃ - 2)⟩ ⟨(-v₃), (v₁ + v₂ - v₃ + 2), (-v₁ - 2 * v₂ + v₃ - 2), (-v₂ + v₃ - 1)⟩ ⟨(-v₃), (2 * v₁ - 2 * v₃ + 2), (-v₂), (2 * v₁ - v₂ - v₃ + 1)⟩
      ⟨⟨2, 3, [(((-(2 : K) * c₁ * s)) / (c₂)), ((((2 : K) * (v₁ : K) * c₁ * c₁ * s * s - (4 : K) * (v₃ : K) * c₁ * c₁ * s * s + (2 : K) * c₁ * c₁ * s * s)) / (c₂))]⟩,
       ⟨2, 1, [(((-(3 : K) * c₁)) / ((4 : K) * c₂))]⟩,
       ⟨2, 1, [(((-(3 : K) * c₁)) / ((2 : K) * c₂))]⟩,
       ⟨2, 3, [(-s), (-(v₃ : K) * c₁ * s * s)]⟩,
       ⟨2, 2, [(((-(6 : K))) / (c₂)), (((-(12 : K) * (v₃ : K) * c₁ * s + (21 : K) * c₁ * s)) / ((2 : K) * c₂))]⟩,
       ⟨2, 2, [((((3 : K) * c₁ * s)) / ((2 : K) * c₂ * c₂)), ((((3 : K) * (v₃ : K) * c₁ * c₁ * s * s)) / ((2 : K) * c₂ * c₂))]⟩,
       ⟨2, 1, [((((2 : K) * c₁)) / (c₂ * c₂)), (((-(4 : K) * (v₁ : K) * c₁ * c₁ * s + (4 : K) * (v₃ : K) * c₁ * c₁ * s - (7 : K) * c₁ * c₁ * s)) / ((2 : K) * c₂ * c₂))]⟩,
       ⟨2, 0, [((((3 : K) * c₁ * c₁)) / ((8 : K) * c₂ * c₂))]⟩,
       ⟨2, 5, [(((-(6 : K) * c₁ * s)) / (c₂)), ((((6 : K) * (v₁ : K) * c₁ * c₁ * s * s - (12 : K) * (v₃ : K) * c₁ * c₁ * s * s + (6 : K) * c₁ * c₁ * s * s)) / (c₂))]⟩,
       ⟨2, 2, [((((9 : K) * c₁ * c₁ * c₁)) / ((4 : K) * c₂ * c₂ * c₂)), (((-(9 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * s + (9 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s - (9 : K) * c₁ * c₁ * c₁ * c₁ * s)) / ((4 : K) * c₂ * c₂ * c₂))]⟩,
       ⟨2, 3, [((((3 : K) * c₁ * c₁ * c₁ * s)) / ((8 : K) * c₂ * c₂)), (((-(3 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * s * s + (3 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s * s - (3 : K) * c₁ * c₁ * c₁ * c₁ * s * s)) / ((8 : K) * c₂ * c₂))]⟩,
       ⟨2, 4, [(((-(9 : K) * c₁ * c₁ * s)) / ((8 : K) * c₂)), (((-(9 : K) * (v₃ : K) * c₁ * c₁ * c₁ * s * s)) / ((8 : K) * c₂))]⟩,
       ⟨2, 3, [((((3 : K) * c₁ * c₁)) / ((2 : K) * c₂)), (((-(12 : K) * (v₁ : K) * c₁ * c₁ * c₁ * s + (12 : K) * (v₃ : K) * c₁ * c₁ * c₁ * s - (3 : K) * c₁ * c₁ * c₁ * s)) / ((8 : K) * c₂))]⟩,
       ⟨2, 5, [(((-(9 : K) * c₁ * c₁ * c₁ * s)) / ((4 : K) * c₂ * c₂ * c₂)), ((((9 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * s * s - (18 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s * s + (9 : K) * c₁ * c₁ * c₁ * c₁ * s * s)) / ((4 : K) * c₂ * c₂ * c₂))]⟩,
       ⟨2, 3, [(c₁ * s), (-(v₁ : K) * c₁ * c₁ * s * s + (v₃ : K) * c₁ * c₁ * s * s - c₁ * c₁ * s * s)]⟩,
       ⟨2, 2, [((((6 : K) * c₁)) / (c₂)), (((-(6 : K) * (v₁ : K) * c₁ * c₁ * s + (6 : K) * (v₃ : K) * c₁ * c₁ * s - (6 : K) * c₁ * c₁ * s)) / (c₂))]⟩,
       ⟨2, -2, [((((2 : K) * c₂ * c₂)) / ((3 : K) * c₁ * s)), (((-(4 : K) * (v₃ : K) * c₂ * c₂ + (3 : K) * c₂ * c₂)) / ((6 : K)))]⟩,
       ⟨2, -1, [((((3 : K) * c₁)) / ((16 : K))), ((((3 : K) * (v₁ : K) * c₁ * c₁ * s - (3 : K) * (v₃ : K) * c₁ * c₁ * s + (3 : K) * c₁ * c₁ * s)) / ((16 : K)))]⟩,
       ⟨2, 0, [(1 : K), (((-(7 : K) * c₁ * s)) / ((4 : K)))]⟩,
       ⟨2, 0, [(1 : K), ((((3 : K) * c₁ * s)) / ((4 : K)))]⟩,
       ⟨2, 0, [(1 : K), (((-(3 : K) * c₁ * s)) / ((4 : K)))]⟩,
       ⟨2, 0, [c₁, (((-(7 : K) * (v₁ : K) * c₁ * c₁ * s)) / ((4 : K)))]⟩,
       ⟨1, 0, [c₂]⟩,
       ⟨1, 0, [(1 : K)]⟩,
       ⟨1, 0, [c₁]⟩,
       ⟨1, 0, [c₂]⟩,
       ⟨2, 0, [(1 : K), ((((3 : K) * (v₃ : K) * c₁ * s)) / ((4 : K)))]⟩,
       ⟨1, 0, [c₁]⟩,
       ⟨1, 0, [c₂]⟩,
       ⟨2, 0, [(1 : K), (((-(3 : K) * (v₃ : K) * c₁ * s)) / ((4 : K)))]⟩,
       ⟨2, 2, [(((-(6 : K) * c₁)) / (c₂)), ((((21 : K) * (v₁ : K) * c₁ * c₁ * s - (12 : K) * (v₃ : K) * c₁ * c₁ * s + (21 : K) * c₁ * c₁ * s)) / ((2 : K) * c₂))]⟩,
       ⟨1, 2, [(-(6 : K))]⟩,
       ⟨1, 4, [((((36 : K) * c₁)) / (c₂))]⟩,
       ⟨1, 2, [((((3 : K) * c₁ * c₁ * s)) / ((2 : K) * c₂ * c₂))]⟩,
       ⟨2, 0, [(1 : K)]⟩,
       ⟨2, 0, [((((3 : K) * c₁ * c₁)) / ((8 : K) * c₂ * c₂)), (((-(9 : K) * (v₃ : K) * c₁ * c₁ * c₁ * s)) / ((32 : K) * c₂ * c₂))]⟩,
       ⟨1, 1, [((((3 : K) * c₁ * c₁ * c₁)) / ((4 : K) * c₂ * c₂ * c₂))]⟩,
       ⟨2, 0, [((((3 : K) * c₁ * c₁)) / ((8 : K) * c₂ * c₂))]⟩,
       ⟨1, 1, [(((-(3 : K) * c₁ * c₁ * c₁)) / ((4 : K) * c₂ * c₂ * c₂))]⟩,
       ⟨1, 3, [(((-(9 : K) * c₁ * c₁ * c₁ * c₁)) / ((2 : K) * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 3, [(((-(9 : K) * c₁ * c₁ * c₁ * c₁)) / ((2 : K) * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 3, [(((-(9 : K) * c₁ * c₁ * c₁ * c₁)) / ((2 : K) * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 3, [((((27 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * s - (54 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s + (27 : K) * c₁ * c₁ * c₁ * c₁ * s)) / ((16 : K) * c₂ * c₂ * c₂))]⟩,
       ⟨1, 3, [((((27 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * s - (54 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s + (27 : K) * c₁ * c₁ * c₁ * c₁ * s)) / ((16 : K) * c₂ * c₂ * c₂))]⟩,
       ⟨1, 0, [(-(1 : K))]⟩,
       ⟨1, 0, [(-(1 : K))]⟩,
       ⟨1, 0, [((((3 : K) * (v₁ : K) * c₂ * s - (6 : K) * (v₃ : K) * c₂ * s + (3 : K) * c₂ * s)) / ((8 : K)))]⟩,
       ⟨1, 0, [(-(1 : K))]⟩,
       ⟨1, 0, [(-(1 : K))]⟩,
       ⟨1, 0, [(((8 : K)) / ((3 : K) * c₂ * s * ((v₁ : K) - ((2 : K) * (v₃ : K)) + (1 : K))))]⟩,
       ⟨⟨1, 3, [s]⟩, ⟨1, 3, [(-c₁ * s)]⟩, ⟨1, 2, [(((6 : K)) / (c₂))]⟩, ⟨1, 2, [(((-(6 : K) * c₁)) / (c₂))]⟩⟩,
       ⟨⟨1, 0, [(-(1 : K))]⟩, ⟨1, -2, [(((-(16 : K) * c₂)) / ((9 : K) * c₁ * s * s * ((v₁ : K) - ((2 : K) * (v₃ : K)) + (1 : K))))]⟩, ⟨1, 2, [((((3 : K) * c₁ * s)) / ((2 : K) * c₂ * c₂))]⟩, ⟨1, 0, [(((8 : K)) / ((3 : K) * c₂ * s * ((v₁ : K) - ((2 : K) * (v₃ : K)) + (1 : K))))]⟩⟩,
       ⟨⟨1, 0, [(-(1 : K))]⟩, ⟨1, -1, [(((-(3 : K) * c₁)) / ((16 : K)))]⟩, ⟨1, 1, [((((3 : K) * (v₁ : K) * c₁ * s - (6 : K) * (v₃ : K) * c₁ * s + (3 : K) * c₁ * s)) / ((4 : K) * c₂))]⟩, ⟨1, 0, [((((9 : K) * (v₁ : K) * c₁ * c₁ * s - (18 : K) * (v₃ : K) * c₁ * c₁ * s + (9 : K) * c₁ * c₁ * s)) / ((64 : K) * c₂))]⟩⟩⟩ := by
  dsimp (config := { zeta := true, beta := true, iota := true, proj := true }) only [B1StepStgCond]
  try generalize h__d5 : (((42 : K) * s * (v₁ : K)) - ((9 : K) * s * (v₂ : K)) - ((9 : K) * s * (v₃ : K)) + ((33 : K) * s) - ((4 : K) * (v₁ : K)) + ((6 : K) * (v₂ : K)) + (2 : K)) = d__5 at *
  try generalize h__d4 : (((18 : K) * s * (v₁ : K)) - ((9 : K) * s * (v₂ : K)) - ((27 : K) * s * (v₃ : K)) + ((9 : K) * s) + ((2 : K) * (v₃ : K))) = d__4 at *
  try generalize h__d3 : (((2 : K) * (v₁ : K)) - ((3 : K) * (v₂ : K)) - (1 : K)) = d__3 at *
  try generalize h__d1 : ((v₁ : K) - ((2 : K) * (v₃ : K)) + (1 : K)) = d__1 at *
  refine ⟨⟨by omega, by omega, by omega, by omega, by omega, by omega,
      by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
      by omega, by omega, by omega, by omega⟩,
     ⟨by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero ((by norm_num : (-6 : K) ≠ 0)) (hc2))⟩, by b1_jp,
      (by b1_om), by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero ((by norm_num : (2 : K) ≠ 0)) hc1) (mul_ne_zero (hc2) hc2))⟩, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (3 : K) ≠ 0)) hc1) hc1) (mul_ne_zero ((by norm_num : (2 : K) ≠ 0)) hc2))⟩, by b1_jp,
      (by b1_om), by b1_jp⟩,
     ⟨⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-9 : K) ≠ 0)) hs) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (4 : K) ≠ 0)) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-9 : K) ≠ 0)) hs) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (4 : K) ≠ 0)) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-9 : K) ≠ 0)) hs) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (4 : K) ≠ 0)) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-6 : K) ≠ 0)) hc1) hs) (hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-6 : K) ≠ 0)) hc1) hs) (hc2)), by b1_om, by b1_om, by b1_eq⟩,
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
      ⟨by b1_om, by b1_om, by b1_om, by b1_zto, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (27 : K) ≠ 0)) hs) hc1) hc1) hc1) hc1) hv_nz1) (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (16 : K) ≠ 0)) hc2) hc2) hc2))⟩, by b1_jp,
      (by b1_om), by b1_jp⟩,
     ⟨⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (9 : K) ≠ 0)) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (2 : K) ≠ 0)) hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (9 : K) ≠ 0)) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (2 : K) ≠ 0)) hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (9 : K) ≠ 0)) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (2 : K) ≠ 0)) hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (by norm_num : (-1 : K) ≠ 0), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (by norm_num : (-1 : K) ≠ 0), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (3 : K) ≠ 0)) hc2) hs) hv_nz1) ((by norm_num : (8 : K) ≠ 0))), by b1_om, by b1_om, by b1_eq⟩,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp⟩⟩

set_option linter.unusedVariables false in
set_option maxHeartbeats 6000000 in
private theorem c1b_Bm_gt2_s0b_L2_cond {K : Type u} [Field K] [CharZero K]
    (v₁ v₂ v₃ : ℤ) {c₁ c₂ s : K}
    (hc1 : c₁ ≠ 0) (hc2 : c₂ ≠ 0) (hs : s ≠ 0)
    (hv2 : v₂ ≤ -2)
    (hv3 : v₃ ≠ 0)
    (hlo : -2 * v₂ - 1 < v₃ - v₁)
    (hd3 : v₁ - 2 * v₃ + 1 ≠ 0)
    (hacc : 2 * v₁ - 3 * v₂ - 1 ≠ 0)
    (hv_nz1 : ((v₁ : K) - ((2 : K) * (v₃ : K)) + (1 : K)) ≠ 0)
    (hv_nz2 : (v₃ : K) ≠ 0)
    (hv_nz3 : (((2 : K) * (v₁ : K)) - ((3 : K) * (v₂ : K)) - (1 : K)) ≠ 0)
    (hs_nz1 : (((18 : K) * s * (v₁ : K)) - ((9 : K) * s * (v₂ : K)) - ((27 : K) * s * (v₃ : K)) + ((9 : K) * s) + ((2 : K) * (v₃ : K))) ≠ 0)
    (hs_nz2 : (((42 : K) * s * (v₁ : K)) - ((9 : K) * s * (v₂ : K)) - ((9 : K) * s * (v₃ : K)) + ((33 : K) * s) - ((4 : K) * (v₁ : K)) + ((6 : K) * (v₂ : K)) + (2 : K)) ≠ 0) :
    B1StepStgCond ⟨.XE (.TL), .XR, .XE (.TL), .XL, .XL, .XE (.TR), .XL, .XR, .XL, .XR, .XR, .XR, .XR, .XL, .XR, .XL⟩ (v₁) (v₂) (v₃) (c₁) c₂
      ⟨(-v₃), (v₁ + v₂ - v₃ + 2), (-2 * v₂ - 1), (v₁ - v₂)⟩ ⟨(-v₃), (v₁ + v₂ - v₃ + 2), (-v₁ - 2 * v₂ + v₃ - 2), (-v₂ + v₃ - 1)⟩ ⟨(-v₁ - 1), 0, (-v₂), (v₁ - v₂)⟩
      ⟨⟨1, 0, [(-(1 : K))]⟩, ⟨1, -1, [(((-c₂)) / ((2 : K) * s))]⟩, ⟨1, 1, [(((-c₁ * s)) / (c₂ * c₂))]⟩, ⟨1, 0, [(((-c₁)) / ((2 : K) * c₂))]⟩⟩
      ⟨⟨1, 0, [(-(1 : K))]⟩, ⟨1, -2, [(((-(16 : K) * c₂)) / ((9 : K) * c₁ * s * s * ((v₁ : K) - ((2 : K) * (v₃ : K)) + (1 : K))))]⟩, ⟨1, 2, [((((3 : K) * c₁ * s)) / ((2 : K) * c₂ * c₂))]⟩, ⟨1, 0, [(((8 : K)) / ((3 : K) * c₂ * s * ((v₁ : K) - ((2 : K) * (v₃ : K)) + (1 : K))))]⟩⟩
      ⟨⟨4, 1, [(3 : K)]⟩, ⟨2, 1, [(-c₁)]⟩, ⟨4, 0, [(((2 : K)) / (c₂))]⟩, ⟨2, 0, [(((-(2 : K) * c₁)) / ((3 : K) * c₂))]⟩⟩
      ⟨(-v₁ + 2 * v₂ + 1), (2 * v₂ + 2), (-2 * v₁ + 2 * v₃ - 1), (-v₁ + 2 * v₃ - 1)⟩ ⟨(v₁ - 2 * v₂ - 2 * v₃ - 1), (v₁ - v₃ + 1), (-3 * v₂ - 2), (-v₂ + v₃ - 1)⟩ ⟨(v₁ - v₂ - 2 * v₃), (v₁ - v₂ - v₃), (v₁ - v₂ - v₃ + 1), (v₁ - v₂)⟩
      ⟨⟨1, 0, [((c₁) / ((2 : K) * c₂))]⟩,
       ⟨1, 0, [(((-(8 : K))) / ((3 : K) * c₂ * s * ((v₁ : K) - ((2 : K) * (v₃ : K)) + (1 : K))))]⟩,
       ⟨1, 1, [(((-(2 : K) * c₁)) / (c₂))]⟩,
       ⟨1, 0, [(1 : K)]⟩,
       ⟨1, 2, [(((-(3 : K) * c₁ * s)) / (c₂ * c₂))]⟩,
       ⟨1, 2, [(((c₁ * c₁ * s)) / (c₂ * c₂ * c₂))]⟩,
       ⟨1, 0, [(((-c₁)) / (c₂ * c₂))]⟩,
       ⟨1, 0, [(((-(16 : K) * c₁)) / ((9 : K) * s * c₂ * c₂ * ((v₁ : K) - ((2 : K) * (v₃ : K)) + (1 : K))))]⟩,
       ⟨1, 1, [(((-(3 : K) * c₁)) / ((2 : K) * c₂))]⟩,
       ⟨1, 1, [((((8 : K) * c₁ * c₁)) / ((3 : K) * s * c₂ * c₂ * c₂ * ((v₁ : K) - ((2 : K) * (v₃ : K)) + (1 : K))))]⟩,
       ⟨1, -1, [(((-(8 : K) * c₁)) / ((9 : K) * c₂ * s * s * ((v₁ : K) - ((2 : K) * (v₃ : K)) + (1 : K))))]⟩,
       ⟨1, 1, [(((-(8 : K) * c₁)) / ((3 : K) * c₂ * s * ((v₁ : K) - ((2 : K) * (v₃ : K)) + (1 : K))))]⟩,
       ⟨1, -1, [(((-(8 : K))) / ((3 : K) * s * s * ((v₁ : K) - ((2 : K) * (v₃ : K)) + (1 : K))))]⟩,
       ⟨1, 1, [((((8 : K) * c₁ * c₁)) / ((3 : K) * s * c₂ * c₂ * c₂ * ((v₁ : K) - ((2 : K) * (v₃ : K)) + (1 : K))))]⟩,
       ⟨1, -1, [((c₂) / ((2 : K) * s))]⟩,
       ⟨1, 1, [(((-(3 : K) * c₁)) / ((2 : K) * c₂))]⟩,
       ⟨1, -2, [(((c₂ * c₂ * c₂)) / (s * c₁ * c₁))]⟩,
       ⟨1, 0, [(((16 : K)) / ((9 : K) * s * ((v₁ : K) - ((2 : K) * (v₃ : K)) + (1 : K))))]⟩,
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
       ⟨1, 0, [(1 : K)]⟩,
       ⟨1, 1, [((((3 : K) * c₁)) / ((2 : K) * c₂))]⟩,
       ⟨1, 2, [(((c₁ * c₁ * c₁ * s)) / (c₂ * c₂ * c₂))]⟩,
       ⟨1, 0, [(1 : K)]⟩,
       ⟨1, 0, [(((-(16 : K) * c₁)) / ((9 : K) * s * c₂ * c₂ * ((v₁ : K) - ((2 : K) * (v₃ : K)) + (1 : K))))]⟩,
       ⟨1, 0, [((((16 : K) * c₁ * c₁)) / ((9 : K) * s * c₂ * c₂ * c₂ * ((v₁ : K) - ((2 : K) * (v₃ : K)) + (1 : K))))]⟩,
       ⟨1, 0, [(((-c₁ * c₁)) / (c₂ * c₂))]⟩,
       ⟨1, 2, [(((-c₁ * c₁ * c₁ * c₁ * c₁ * s)) / (c₂ * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 2, [(((-(16 : K) * c₁ * c₁ * c₁ * c₁)) / ((3 : K) * c₂ * c₂ * c₂ * c₂ * c₂ * ((v₁ : K) - ((2 : K) * (v₃ : K)) + (1 : K))))]⟩,
       ⟨1, 4, [(((-(3 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s)) / (c₂ * c₂ * c₂ * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 3, [((((3 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s)) / ((2 : K) * c₂ * c₂ * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 2, [((((3 : K) * c₁ * c₁ * c₁ * c₁ * s)) / (c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 2, [((((3 : K) * c₁ * c₁ * c₁ * c₁ * s)) / (c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 2, [(((-(9 : K) * (v₁ : K) * c₁ * c₁ * c₁ * s * s + (18 : K) * (v₃ : K) * c₁ * c₁ * c₁ * s * s - (9 : K) * c₁ * c₁ * c₁ * s * s)) / ((16 : K) * c₂ * c₂))]⟩,
       ⟨1, 1, [((((9 : K) * (v₁ : K) * c₁ * c₁ * s - (18 : K) * (v₃ : K) * c₁ * c₁ * s + (9 : K) * c₁ * c₁ * s)) / ((32 : K) * c₂))]⟩,
       ⟨1, 0, [((((9 : K) * (v₁ : K) * c₂ * s - (18 : K) * (v₃ : K) * c₂ * s + (9 : K) * c₂ * s)) / ((16 : K)))]⟩,
       ⟨1, -2, [(((-(16 : K) * c₂ * c₂)) / ((9 : K) * s * s * c₁ * c₁ * c₁ * ((v₁ : K) - ((2 : K) * (v₃ : K)) + (1 : K))))]⟩,
       ⟨1, -1, [((((32 : K) * c₂)) / ((9 : K) * s * c₁ * c₁ * ((v₁ : K) - ((2 : K) * (v₃ : K)) + (1 : K))))]⟩,
       ⟨1, 0, [(((16 : K)) / ((9 : K) * c₂ * s * ((v₁ : K) - ((2 : K) * (v₃ : K)) + (1 : K))))]⟩,
       ⟨⟨1, -2, [(((-(16 : K) * c₂ * c₂)) / ((9 : K) * s * s * c₁ * c₁ * c₁ * ((v₁ : K) - ((2 : K) * (v₃ : K)) + (1 : K))))]⟩, ⟨1, -2, [((((16 : K) * c₂ * c₂)) / ((9 : K) * c₁ * c₁ * s * s * ((v₁ : K) - ((2 : K) * (v₃ : K)) + (1 : K))))]⟩, ⟨1, 0, [(((16 : K)) / ((3 : K) * s * c₁ * c₁ * ((v₁ : K) - ((2 : K) * (v₃ : K)) + (1 : K))))]⟩, ⟨1, 0, [(((-(16 : K))) / ((3 : K) * c₁ * s * ((v₁ : K) - ((2 : K) * (v₃ : K)) + (1 : K))))]⟩⟩,
       ⟨⟨1, 2, [(((-(9 : K) * (v₁ : K) * c₁ * c₁ * c₁ * s * s + (18 : K) * (v₃ : K) * c₁ * c₁ * c₁ * s * s - (9 : K) * c₁ * c₁ * c₁ * s * s)) / ((16 : K) * c₂ * c₂))]⟩, ⟨1, 0, [(-c₁)]⟩, ⟨1, 2, [(((c₁ * c₁ * s)) / (c₂ * c₂ * c₂))]⟩, ⟨1, 0, [(((16 : K)) / ((9 : K) * c₂ * s * ((v₁ : K) - ((2 : K) * (v₃ : K)) + (1 : K))))]⟩⟩,
       ⟨⟨1, 1, [((((9 : K) * (v₁ : K) * c₁ * c₁ * s - (18 : K) * (v₃ : K) * c₁ * c₁ * s + (9 : K) * c₁ * c₁ * s)) / ((32 : K) * c₂))]⟩, ⟨1, 1, [(((c₁ * c₁)) / ((2 : K) * c₂))]⟩, ⟨1, 0, [(((-(9 : K) * (v₁ : K) * c₁ * s + (18 : K) * (v₃ : K) * c₁ * s - (9 : K) * c₁ * s)) / ((16 : K) * c₂))]⟩, ⟨1, 0, [(((-c₁)) / (c₂))]⟩⟩⟩ := by
  dsimp (config := { zeta := true, beta := true, iota := true, proj := true }) only [B1StepStgCond]
  try generalize h__d5 : (((42 : K) * s * (v₁ : K)) - ((9 : K) * s * (v₂ : K)) - ((9 : K) * s * (v₃ : K)) + ((33 : K) * s) - ((4 : K) * (v₁ : K)) + ((6 : K) * (v₂ : K)) + (2 : K)) = d__5 at *
  try generalize h__d4 : (((18 : K) * s * (v₁ : K)) - ((9 : K) * s * (v₂ : K)) - ((27 : K) * s * (v₃ : K)) + ((9 : K) * s) + ((2 : K) * (v₃ : K))) = d__4 at *
  try generalize h__d3 : (((2 : K) * (v₁ : K)) - ((3 : K) * (v₂ : K)) - (1 : K)) = d__3 at *
  try generalize h__d1 : ((v₁ : K) - ((2 : K) * (v₃ : K)) + (1 : K)) = d__1 at *
  refine ⟨⟨by omega, by omega, by omega, by omega, by omega, by omega,
      by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
      by omega, by omega, by omega, by omega⟩,
     ⟨by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-3 : K) ≠ 0)) hc1) hs) (mul_ne_zero (hc2) hc2))⟩, by b1_jp,
      (by b1_om), by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero ((by norm_num : (-1 : K) ≠ 0)) hc1) (mul_ne_zero (hc2) hc2))⟩, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero ((by norm_num : (-8 : K) ≠ 0)) (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (3 : K) ≠ 0)) hs) hs) hv_nz1))⟩, by b1_jp,
      (by b1_om), by b1_jp⟩,
     ⟨⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (8 : K) ≠ 0)) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (3 : K) ≠ 0)) hs) hc2) hc2) hc2) hv_nz1)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (8 : K) ≠ 0)) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (3 : K) ≠ 0)) hs) hc2) hc2) hc2) hv_nz1)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (8 : K) ≠ 0)) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (3 : K) ≠ 0)) hs) hc2) hc2) hc2) hv_nz1)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero ((by norm_num : (-3 : K) ≠ 0)) hc1) (mul_ne_zero ((by norm_num : (2 : K) ≠ 0)) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero ((by norm_num : (-3 : K) ≠ 0)) hc1) (mul_ne_zero ((by norm_num : (2 : K) ≠ 0)) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      by b1_jp,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero ((by norm_num : (-16 : K) ≠ 0)) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (9 : K) ≠ 0)) hs) hc2) hc2) hv_nz1)), by b1_om, by b1_om, by b1_eq⟩⟩,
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
     ⟨⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (16 : K) ≠ 0)) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (3 : K) ≠ 0)) hc2) hc2) hc2) hc2) hc2) hv_nz1)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (16 : K) ≠ 0)) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (3 : K) ≠ 0)) hc2) hc2) hc2) hc2) hc2) hv_nz1)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (16 : K) ≠ 0)) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (3 : K) ≠ 0)) hc2) hc2) hc2) hc2) hc2) hv_nz1)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-9 : K) ≠ 0)) hs) hs) hc1) hc1) hc1) hv_nz1) (mul_ne_zero (mul_ne_zero ((by norm_num : (16 : K) ≠ 0)) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (9 : K) ≠ 0)) hs) hc1) hc1) hv_nz1) (mul_ne_zero ((by norm_num : (32 : K) ≠ 0)) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (9 : K) ≠ 0)) hc2) hs) hv_nz1) ((by norm_num : (16 : K) ≠ 0))), by b1_om, by b1_om, by b1_eq⟩,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp⟩⟩

set_option linter.unusedVariables false in
set_option maxHeartbeats 2400000 in
private theorem c1b_Bm_gt2_s0b_L3_cond {K : Type u} [Field K] [CharZero K]
    (v₁ v₂ v₃ : ℤ) {c₁ c₂ s : K}
    (hc1 : c₁ ≠ 0) (hc2 : c₂ ≠ 0) (hs : s ≠ 0)
    (hv2 : v₂ ≤ -2)
    (hv3 : v₃ ≠ 0)
    (hlo : -2 * v₂ - 1 < v₃ - v₁)
    (hd3 : v₁ - 2 * v₃ + 1 ≠ 0)
    (hacc : 2 * v₁ - 3 * v₂ - 1 ≠ 0)
    (hv_nz1 : ((v₁ : K) - ((2 : K) * (v₃ : K)) + (1 : K)) ≠ 0)
    (hv_nz2 : (v₃ : K) ≠ 0)
    (hv_nz3 : (((2 : K) * (v₁ : K)) - ((3 : K) * (v₂ : K)) - (1 : K)) ≠ 0)
    (hs_nz1 : (((18 : K) * s * (v₁ : K)) - ((9 : K) * s * (v₂ : K)) - ((27 : K) * s * (v₃ : K)) + ((9 : K) * s) + ((2 : K) * (v₃ : K))) ≠ 0)
    (hs_nz2 : (((42 : K) * s * (v₁ : K)) - ((9 : K) * s * (v₂ : K)) - ((9 : K) * s * (v₃ : K)) + ((33 : K) * s) - ((4 : K) * (v₁ : K)) + ((6 : K) * (v₂ : K)) + (2 : K)) ≠ 0) :
    B1StepStgCond ⟨.XE (.TL), .XR, .XE (.TL), .XL, .XL, .XE (.TR), .XL, .XL, .XR, .XE (.TE 0), .XL, .XR, .XR, .XE (.TE 0), .XL, .XE (.TE 0)⟩ (v₁) (v₂) (v₃) (c₁) c₂
      ⟨(-v₃), (v₁ - v₃ + 1), (-v₂), (v₁ - v₂)⟩ ⟨(-v₃), (2 * v₁ - 2 * v₃ + 2), (-v₂), (2 * v₁ - v₂ - v₃ + 1)⟩ ⟨(v₁ - v₂ - 2 * v₃), (v₁ - v₂ - v₃), (v₁ - v₂ - v₃ + 1), (v₁ - v₂)⟩
      ⟨⟨1, 0, [(((-(1 : K))) / ((2 : K)))]⟩, ⟨1, 0, [((c₁) / ((3 : K)))]⟩, ⟨1, 0, [(((1 : K)) / (c₂))]⟩, ⟨1, 0, [(((-(2 : K) * c₁)) / ((3 : K) * c₂))]⟩⟩
      ⟨⟨1, 0, [(-(1 : K))]⟩, ⟨1, -1, [(((-(3 : K) * c₁)) / ((16 : K)))]⟩, ⟨1, 1, [((((3 : K) * (v₁ : K) * c₁ * s - (6 : K) * (v₃ : K) * c₁ * s + (3 : K) * c₁ * s)) / ((4 : K) * c₂))]⟩, ⟨1, 0, [((((9 : K) * (v₁ : K) * c₁ * c₁ * s - (18 : K) * (v₃ : K) * c₁ * c₁ * s + (9 : K) * c₁ * c₁ * s)) / ((64 : K) * c₂))]⟩⟩
      ⟨⟨1, 1, [((((9 : K) * (v₁ : K) * c₁ * c₁ * s - (18 : K) * (v₃ : K) * c₁ * c₁ * s + (9 : K) * c₁ * c₁ * s)) / ((32 : K) * c₂))]⟩, ⟨1, 1, [(((c₁ * c₁)) / ((2 : K) * c₂))]⟩, ⟨1, 0, [(((-(9 : K) * (v₁ : K) * c₁ * s + (18 : K) * (v₃ : K) * c₁ * s - (9 : K) * c₁ * s)) / ((16 : K) * c₂))]⟩, ⟨1, 0, [(((-c₁)) / (c₂))]⟩⟩
      ⟨(-v₁ + v₂), (v₂ + 1), (-v₂), (v₁ - v₂)⟩ ⟨(v₁ - v₂ - 2 * v₃), (v₁ + v₂ - v₃ + 2), (v₁ - 2 * v₂ - v₃), (v₁ + 1)⟩ ⟨(v₁ - v₂ - 2 * v₃), (2 * v₁ - v₂ - 2 * v₃ + 1), (v₁ - 2 * v₂ - v₃), (2 * v₁ - 2 * v₂ - v₃)⟩
      ⟨⟨1, 0, [((c₁) / ((3 : K) * c₂))]⟩,
       ⟨1, 0, [(((-(9 : K) * (v₁ : K) * c₁ * c₁ * s + (18 : K) * (v₃ : K) * c₁ * c₁ * s - (9 : K) * c₁ * c₁ * s)) / ((64 : K) * c₂))]⟩,
       ⟨1, 1, [(((-(9 : K) * (v₁ : K) * c₁ * c₁ * c₁ * s + (18 : K) * (v₃ : K) * c₁ * c₁ * c₁ * s - (9 : K) * c₁ * c₁ * c₁ * s)) / ((32 : K) * c₂ * c₂))]⟩,
       ⟨1, 0, [(((1 : K)) / ((2 : K)))]⟩,
       ⟨1, 1, [((((9 : K) * (v₁ : K) * c₁ * c₁ * s - (18 : K) * (v₃ : K) * c₁ * c₁ * s + (9 : K) * c₁ * c₁ * s)) / ((32 : K) * c₂ * c₂))]⟩,
       ⟨1, 1, [((((3 : K) * (v₁ : K) * c₁ * c₁ * s - (6 : K) * (v₃ : K) * c₁ * c₁ * s + (3 : K) * c₁ * c₁ * s)) / ((8 : K) * c₂ * c₂))]⟩,
       ⟨1, 0, [((((3 : K) * (v₁ : K) * c₁ * c₁ * s - (6 : K) * (v₃ : K) * c₁ * c₁ * s + (3 : K) * c₁ * c₁ * s)) / ((8 : K) * c₂ * c₂))]⟩,
       ⟨1, 0, [(((-(9 : K) * (v₁ : K) * c₁ * c₁ * c₁ * s + (18 : K) * (v₃ : K) * c₁ * c₁ * c₁ * s - (9 : K) * c₁ * c₁ * c₁ * s)) / ((64 : K) * c₂ * c₂))]⟩,
       ⟨1, 1, [(((-(3 : K) * (v₁ : K) * c₁ * c₁ * c₁ * s + (6 : K) * (v₃ : K) * c₁ * c₁ * c₁ * s - (3 : K) * c₁ * c₁ * c₁ * s)) / ((32 : K) * c₂ * c₂))]⟩,
       ⟨1, 1, [((((27 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (108 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s + (54 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s + (108 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (108 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s + (27 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s)) / ((1024 : K) * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 0, [((((3 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * s - (6 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s + (3 : K) * c₁ * c₁ * c₁ * c₁ * s)) / ((64 : K) * c₂ * c₂))]⟩,
       ⟨1, 1, [((((9 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * s - (18 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s + (9 : K) * c₁ * c₁ * c₁ * c₁ * s)) / ((256 : K) * c₂ * c₂))]⟩,
       ⟨1, 0, [(((-(9 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * s + (18 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s - (9 : K) * c₁ * c₁ * c₁ * c₁ * s)) / ((256 : K) * c₂ * c₂))]⟩,
       ⟨1, 1, [((((27 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (108 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s + (54 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s + (108 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (108 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s + (27 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s)) / ((2048 : K) * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 0, [(((-c₁)) / ((3 : K)))]⟩,
       ⟨1, 1, [(((-(3 : K) * (v₁ : K) * c₁ * c₁ * c₁ * s + (6 : K) * (v₃ : K) * c₁ * c₁ * c₁ * s - (3 : K) * c₁ * c₁ * c₁ * s)) / ((16 : K) * c₂ * c₂))]⟩,
       ⟨1, -1, [((((8 : K) * c₂ * c₂)) / ((3 : K) * s * c₁ * c₁ * ((v₁ : K) - ((2 : K) * (v₃ : K)) + (1 : K))))]⟩,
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
       ⟨1, 1, [((((9 : K) * (v₁ : K) * c₁ * c₁ * c₁ * s - (18 : K) * (v₃ : K) * c₁ * c₁ * c₁ * s + (9 : K) * c₁ * c₁ * c₁ * s)) / ((32 : K) * c₂ * c₂))]⟩,
       ⟨1, 1, [((((9 : K) * (v₁ : K) * c₁ * c₁ * s - (18 : K) * (v₃ : K) * c₁ * c₁ * s + (9 : K) * c₁ * c₁ * s)) / ((32 : K) * c₂))]⟩,
       ⟨1, 2, [((((27 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (108 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s + (54 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s + (108 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (108 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s + (27 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s)) / ((512 : K) * c₂ * c₂ * c₂))]⟩,
       ⟨1, 1, [((((3 : K) * (v₁ : K) * c₁ * c₁ * c₁ * s - (6 : K) * (v₃ : K) * c₁ * c₁ * c₁ * s + (3 : K) * c₁ * c₁ * c₁ * s)) / ((8 : K) * c₂ * c₂))]⟩,
       ⟨1, 1, [((((3 : K) * (v₁ : K) * c₁ * c₁ * s - (6 : K) * (v₃ : K) * c₁ * c₁ * s + (3 : K) * c₁ * c₁ * s)) / ((8 : K) * c₂))]⟩,
       ⟨1, 0, [(((-(9 : K) * (v₁ : K) * c₁ * c₁ * c₁ * s + (18 : K) * (v₃ : K) * c₁ * c₁ * c₁ * s - (9 : K) * c₁ * c₁ * c₁ * s)) / ((64 : K) * c₂ * c₂))]⟩,
       ⟨1, 0, [(((-(27 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s + (108 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (54 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (108 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s + (108 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (27 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s)) / ((512 : K) * c₂ * c₂ * c₂))]⟩,
       ⟨1, 0, [((((15 : K) * (v₁ : K) * c₁ * c₁ * c₁ * s - (30 : K) * (v₃ : K) * c₁ * c₁ * c₁ * s + (15 : K) * c₁ * c₁ * c₁ * s)) / ((64 : K) * c₂ * c₂))]⟩,
       ⟨1, 1, [((((81 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s - (486 : K) * (v₁ : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s + (243 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s + (972 : K) * (v₁ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s - (972 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s + (243 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s - (648 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s + (972 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s - (486 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s + (81 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s)) / ((4096 : K) * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 1, [(((-(243 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s + (1458 : K) * (v₁ : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s - (729 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s - (2916 : K) * (v₁ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s + (2916 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s - (729 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s + (1944 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s - (2916 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s + (1458 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s - (243 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s)) / ((16384 : K) * c₂ * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 2, [(((-(729 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s + (5832 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s - (2916 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s - (17496 : K) * (v₁ : K) * (v₁ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s + (17496 : K) * (v₁ : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s - (4374 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s + (23328 : K) * (v₁ : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s - (34992 : K) * (v₁ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s + (17496 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s - (2916 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s - (11664 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s + (23328 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s - (17496 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s + (5832 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s - (729 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s)) / ((131072 : K) * c₂ * c₂ * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 2, [(((-(243 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s + (1944 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s - (972 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s - (5832 : K) * (v₁ : K) * (v₁ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s + (5832 : K) * (v₁ : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s - (1458 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s + (7776 : K) * (v₁ : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s - (11664 : K) * (v₁ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s + (5832 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s - (972 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s - (3888 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s + (7776 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s - (5832 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s + (1944 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s - (243 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s)) / ((262144 : K) * c₂ * c₂ * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 2, [((((81 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s - (486 : K) * (v₁ : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s + (243 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s + (972 : K) * (v₁ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s - (972 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s + (243 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s - (648 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s + (972 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s - (486 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s + (81 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s)) / ((8192 : K) * c₂ * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 2, [((((81 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s - (486 : K) * (v₁ : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s + (243 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s + (972 : K) * (v₁ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s - (972 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s + (243 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s - (648 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s + (972 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s - (486 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s + (81 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s)) / ((32768 : K) * c₂ * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 1, [(((-(3 : K) * (v₁ : K) * c₁ * c₁ * s + (6 : K) * (v₃ : K) * c₁ * c₁ * s - (3 : K) * c₁ * c₁ * s)) / ((8 : K) * c₂))]⟩,
       ⟨1, 1, [(((-(v₁ : K) * c₁ * c₁ * s + (2 : K) * (v₃ : K) * c₁ * c₁ * s - c₁ * c₁ * s)) / ((16 : K) * c₂))]⟩,
       ⟨1, 1, [(((1 : K)) / ((6 : K)))]⟩,
       ⟨1, -1, [(((-(8 : K) * c₂)) / ((3 : K) * s * c₁ * c₁ * ((v₁ : K) - ((2 : K) * (v₃ : K)) + (1 : K))))]⟩,
       ⟨1, -1, [(((-(16 : K) * c₂)) / (s * c₁ * c₁ * ((v₁ : K) - ((2 : K) * (v₃ : K)) + (1 : K))))]⟩,
       ⟨1, -1, [(6 : K)]⟩,
       ⟨⟨1, -1, [(((-(4 : K) * c₂)) / ((3 : K) * s * c₁ * c₁ * ((v₁ : K) - ((2 : K) * (v₃ : K)) + (1 : K))))]⟩, ⟨1, -1, [((((16 : K) * c₂)) / ((3 : K) * c₁ * s * ((v₁ : K) - ((2 : K) * (v₃ : K)) + (1 : K))))]⟩, ⟨1, 0, [(((-(3 : K))) / ((4 : K) * c₂))]⟩, ⟨1, 0, [((((3 : K) * c₁)) / (c₂))]⟩⟩,
       ⟨⟨1, 1, [(((-(3 : K) * (v₁ : K) * c₁ * c₁ * s + (6 : K) * (v₃ : K) * c₁ * c₁ * s - (3 : K) * c₁ * c₁ * s)) / ((8 : K) * c₂))]⟩, ⟨1, -1, [(-(6 : K) * c₂)]⟩, ⟨1, 1, [((((3 : K) * (v₁ : K) * c₁ * c₁ * s - (6 : K) * (v₃ : K) * c₁ * c₁ * s + (3 : K) * c₁ * c₁ * s)) / ((8 : K) * c₂ * c₂))]⟩, ⟨1, -1, [(6 : K)]⟩⟩,
       ⟨⟨1, 1, [(((-(v₁ : K) * c₁ * c₁ * s + (2 : K) * (v₃ : K) * c₁ * c₁ * s - c₁ * c₁ * s)) / ((16 : K) * c₂))]⟩, ⟨1, 1, [((((3 : K) * (v₁ : K) * c₁ * c₁ * c₁ * s - (6 : K) * (v₃ : K) * c₁ * c₁ * c₁ * s + (3 : K) * c₁ * c₁ * c₁ * s)) / ((128 : K) * c₂))]⟩, ⟨1, 1, [((((v₁ : K) * c₁ * c₁ * s - (2 : K) * (v₃ : K) * c₁ * c₁ * s + c₁ * c₁ * s)) / ((16 : K) * c₂ * c₂))]⟩, ⟨1, 1, [(((-(3 : K) * (v₁ : K) * c₁ * c₁ * c₁ * s + (6 : K) * (v₃ : K) * c₁ * c₁ * c₁ * s - (3 : K) * c₁ * c₁ * c₁ * s)) / ((128 : K) * c₂ * c₂))]⟩⟩⟩ := by
  dsimp (config := { zeta := true, beta := true, iota := true, proj := true }) only [B1StepStgCond]
  try generalize h__d5 : (((42 : K) * s * (v₁ : K)) - ((9 : K) * s * (v₂ : K)) - ((9 : K) * s * (v₃ : K)) + ((33 : K) * s) - ((4 : K) * (v₁ : K)) + ((6 : K) * (v₂ : K)) + (2 : K)) = d__5 at *
  try generalize h__d4 : (((18 : K) * s * (v₁ : K)) - ((9 : K) * s * (v₂ : K)) - ((27 : K) * s * (v₃ : K)) + ((9 : K) * s) + ((2 : K) * (v₃ : K))) = d__4 at *
  try generalize h__d3 : (((2 : K) * (v₁ : K)) - ((3 : K) * (v₂ : K)) - (1 : K)) = d__3 at *
  try generalize h__d1 : ((v₁ : K) - ((2 : K) * (v₃ : K)) + (1 : K)) = d__1 at *
  refine ⟨⟨by omega, by omega, by omega, by omega, by omega, by omega,
      by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
      by omega, by omega, by omega, by omega⟩,
     ⟨by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (9 : K) ≠ 0)) hs) hc1) hc1) hv_nz1) (mul_ne_zero (mul_ne_zero ((by norm_num : (32 : K) ≠ 0)) hc2) hc2))⟩, by b1_jp,
      (by b1_om), by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (3 : K) ≠ 0)) hs) hc1) hc1) hv_nz1) (mul_ne_zero (mul_ne_zero ((by norm_num : (8 : K) ≠ 0)) hc2) hc2))⟩, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-9 : K) ≠ 0)) hs) hc1) hc1) hc1) hc1) hv_nz1) (mul_ne_zero (mul_ne_zero ((by norm_num : (256 : K) ≠ 0)) hc2) hc2))⟩, by b1_jp,
      (by b1_om), by b1_jp⟩,
     ⟨⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (27 : K) ≠ 0)) hs) hs) hc1) hc1) hc1) hc1) hc1) hc1) hv_nz1) hv_nz1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (2048 : K) ≠ 0)) hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (27 : K) ≠ 0)) hs) hs) hc1) hc1) hc1) hc1) hc1) hc1) hv_nz1) hv_nz1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (2048 : K) ≠ 0)) hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (27 : K) ≠ 0)) hs) hs) hc1) hc1) hc1) hc1) hc1) hc1) hv_nz1) hv_nz1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (2048 : K) ≠ 0)) hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-3 : K) ≠ 0)) hs) hc1) hc1) hc1) hv_nz1) (mul_ne_zero (mul_ne_zero ((by norm_num : (32 : K) ≠ 0)) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-3 : K) ≠ 0)) hs) hc1) hc1) hc1) hv_nz1) (mul_ne_zero (mul_ne_zero ((by norm_num : (32 : K) ≠ 0)) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      by b1_jp,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-9 : K) ≠ 0)) hs) hc1) hc1) hc1) hv_nz1) (mul_ne_zero (mul_ne_zero ((by norm_num : (64 : K) ≠ 0)) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩⟩,
     ⟨by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev⟩,
     ⟨by b1_jp, (by b1_om), by b1_jp, by b1_jp,
      by b1_jp, (by b1_om), by b1_jp,
      by b1_jp, by b1_jp, ⟨by b1_om, by b1_om, by b1_om, by b1_zto, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (15 : K) ≠ 0)) hs) hc1) hc1) hc1) hv_nz1) (mul_ne_zero (mul_ne_zero ((by norm_num : (64 : K) ≠ 0)) hc2) hc2))⟩, by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_zto, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-243 : K) ≠ 0)) hs) hs) hs) hs) hc1) hc1) hc1) hc1) hc1) hc1) hc1) hc1) hc1) hc1) hv_nz1) hv_nz1) hv_nz1) hv_nz1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (262144 : K) ≠ 0)) hc2) hc2) hc2) hc2) hc2) hc2))⟩, by b1_jp,
      (by b1_om), by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_zto, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (81 : K) ≠ 0)) hs) hs) hs) hc1) hc1) hc1) hc1) hc1) hc1) hc1) hc1) hv_nz1) hv_nz1) hv_nz1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (32768 : K) ≠ 0)) hc2) hc2) hc2) hc2) hc2))⟩, by b1_jp⟩,
     ⟨⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (243 : K) ≠ 0)) hs) hs) hs) hc1) hc1) hc1) hc1) hc1) hc1) hc1) hc1) hv_nz1) hv_nz1) hv_nz1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (16384 : K) ≠ 0)) hc2) hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (243 : K) ≠ 0)) hs) hs) hs) hc1) hc1) hc1) hc1) hc1) hc1) hc1) hc1) hv_nz1) hv_nz1) hv_nz1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (16384 : K) ≠ 0)) hc2) hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (243 : K) ≠ 0)) hs) hs) hs) hc1) hc1) hc1) hc1) hc1) hc1) hc1) hc1) hv_nz1) hv_nz1) hv_nz1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (16384 : K) ≠ 0)) hc2) hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-3 : K) ≠ 0)) hs) hc1) hc1) hv_nz1) (mul_ne_zero ((by norm_num : (8 : K) ≠ 0)) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-1 : K) ≠ 0)) hs) hc1) hc1) hv_nz1) (mul_ne_zero ((by norm_num : (16 : K) ≠ 0)) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero ((by norm_num : (1 : K) ≠ 0)) ((by norm_num : (6 : K) ≠ 0))), by b1_om, by b1_om, by b1_eq⟩,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp⟩⟩

set_option linter.unusedVariables false in
set_option maxHeartbeats 2400000 in
private theorem c1b_Bm_gt2_s0b_R0_cond {K : Type u} [Field K] [CharZero K]
    (v₁ v₂ v₃ : ℤ) {c₁ c₂ s : K}
    (hc1 : c₁ ≠ 0) (hc2 : c₂ ≠ 0) (hs : s ≠ 0)
    (hv2 : v₂ ≤ -2)
    (hv3 : v₃ ≠ 0)
    (hlo : -2 * v₂ - 1 < v₃ - v₁)
    (hd3 : v₁ - 2 * v₃ + 1 ≠ 0)
    (hacc : 2 * v₁ - 3 * v₂ - 1 ≠ 0)
    (hv_nz1 : ((v₁ : K) - ((2 : K) * (v₃ : K)) + (1 : K)) ≠ 0)
    (hv_nz2 : (v₃ : K) ≠ 0)
    (hv_nz3 : (((2 : K) * (v₁ : K)) - ((3 : K) * (v₂ : K)) - (1 : K)) ≠ 0)
    (hs_nz1 : (((18 : K) * s * (v₁ : K)) - ((9 : K) * s * (v₂ : K)) - ((27 : K) * s * (v₃ : K)) + ((9 : K) * s) + ((2 : K) * (v₃ : K))) ≠ 0)
    (hs_nz2 : (((42 : K) * s * (v₁ : K)) - ((9 : K) * s * (v₂ : K)) - ((9 : K) * s * (v₃ : K)) + ((33 : K) * s) - ((4 : K) * (v₁ : K)) + ((6 : K) * (v₂ : K)) + (2 : K)) ≠ 0) :
    B1StepStgCond ⟨.XE (.TL), .XR, .XE (.TL), .XL, .XL, .XE (.TR), .XL, .XL, .XL, .XE (.TE 0), .XL, .XR, .XR, .XL, .XE (.TE 0), .XL⟩ (v₁) (v₂) (v₃) (c₁) c₂
      ⟨(-v₁ - 1), 0, (-v₂), (v₁ - v₂)⟩ ⟨(-v₁ - 1), 0, (-v₂), (v₁ - v₂)⟩ ⟨(-v₁ - 1), 0, (-v₂), (v₁ - v₂)⟩
      ⟨⟨4, 1, [(2 : K)]⟩, ⟨2, 1, [(-c₁)]⟩, ⟨4, 0, [(((1 : K)) / (c₂))]⟩, ⟨2, 0, [(((-c₁)) / ((2 : K) * c₂))]⟩⟩
      ⟨⟨4, 1, [(3 : K)]⟩, ⟨2, 1, [(((-(3 : K) * c₁)) / ((2 : K)))]⟩, ⟨4, 0, [(((1 : K)) / (c₂))]⟩, ⟨2, 0, [(((-c₁)) / ((2 : K) * c₂))]⟩⟩
      ⟨⟨4, 1, [(3 : K)]⟩, ⟨2, 1, [(-c₁)]⟩, ⟨4, 0, [(((2 : K)) / (c₂))]⟩, ⟨2, 0, [(((-(2 : K) * c₁)) / ((3 : K) * c₂))]⟩⟩
      ⟨(-2 * v₁ + v₃ - 2), (-v₁ + v₃ - 1), (-v₁ - v₂ + v₃ - 1), (-v₂ + v₃ - 1)⟩ ⟨(-v₃), (v₁ + v₂ - v₃ + 2), (-2 * v₂ - 1), (v₁ - v₂)⟩ ⟨(-v₃), (v₁ - v₃ + 1), (-v₂), (v₁ - v₂)⟩
      ⟨⟨2, 1, [(((-c₁)) / (c₂))]⟩,
       ⟨2, 1, [(((-(3 : K) * c₁)) / ((2 : K) * c₂))]⟩,
       ⟨2, 1, [(((-(2 : K) * c₁)) / (c₂))]⟩,
       ⟨2, 2, [(6 : K)]⟩,
       ⟨2, 1, [(((3 : K)) / (c₂)), (((-(2 : K) * c₁)) / (c₂))]⟩,
       ⟨2, 1, [(((-(4 : K) * c₁)) / ((3 : K) * c₂ * c₂))]⟩,
       ⟨2, 0, [(((-c₁)) / (c₂ * c₂)), ((((2 : K) * c₁ * c₁)) / ((3 : K) * c₂ * c₂))]⟩,
       ⟨2, 0, [(((c₁ * c₁)) / ((3 : K) * c₂ * c₂))]⟩,
       ⟨2, 3, [(((-(9 : K) * c₁)) / (c₂))]⟩,
       ⟨2, 1, [(((-c₁ * c₁ * c₁)) / ((2 : K) * c₂ * c₂ * c₂))]⟩,
       ⟨2, 2, [(((-c₁ * c₁ * c₁)) / (c₂ * c₂))]⟩,
       ⟨2, 3, [((((3 : K) * c₁ * c₁)) / (c₂))]⟩,
       ⟨2, 2, [(((-(9 : K) * c₁ * c₁)) / ((4 : K) * c₂)), (((-(3 : K) * c₁ * c₁ * c₁)) / ((2 : K) * c₂))]⟩,
       ⟨2, 3, [(((-(3 : K) * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂))]⟩,
       ⟨2, 2, [(-(3 : K) * c₁)]⟩,
       ⟨2, 1, [(((-(3 : K) * c₁)) / ((2 : K) * c₂))]⟩,
       ⟨2, -1, [(((-(3 : K) * c₂ * c₂)) / ((4 : K) * c₁)), (((-c₂ * c₂)) / ((2 : K)))]⟩,
       ⟨2, 0, [(((-c₁)) / ((3 : K)))]⟩,
       ⟨2, 0, [(1 : K), (((-(2 : K) * c₁)) / ((3 : K)))]⟩,
       ⟨2, 0, [(1 : K), ((((2 : K) * c₁)) / ((3 : K)))]⟩,
       ⟨2, 0, [(1 : K), (((-(2 : K) * c₁)) / ((3 : K)))]⟩,
       ⟨2, 0, [c₁, (((-(2 : K) * (v₁ : K) * c₁ * c₁)) / ((3 : K)))]⟩,
       ⟨1, 0, [c₂]⟩,
       ⟨1, 0, [(1 : K)]⟩,
       ⟨1, 0, [c₁]⟩,
       ⟨1, 0, [c₂]⟩,
       ⟨2, 0, [(1 : K), ((((2 : K) * (v₃ : K) * c₁)) / ((3 : K)))]⟩,
       ⟨2, 0, [c₁, (((-(2 : K) * (v₁ : K) * c₁ * c₁)) / ((3 : K)))]⟩,
       ⟨2, 0, [c₂, (((-(2 : K) * (v₂ : K) * c₁ * c₂)) / ((3 : K)))]⟩,
       ⟨2, 0, [(1 : K), (((-(2 : K) * (v₃ : K) * c₁)) / ((3 : K)))]⟩,
       ⟨2, 1, [((((3 : K) * c₁)) / (c₂)), (((-(2 : K) * (v₁ : K) * c₁ * c₁ - (2 : K) * c₁ * c₁)) / (c₂))]⟩,
       ⟨1, 1, [(3 : K)]⟩,
       ⟨1, 2, [((((9 : K) * c₁)) / ((2 : K) * c₂))]⟩,
       ⟨1, 1, [(((-(4 : K) * c₁ * c₁)) / ((3 : K) * c₂ * c₂))]⟩,
       ⟨2, 0, [(1 : K)]⟩,
       ⟨2, 0, [(((c₁ * c₁)) / ((3 : K) * c₂ * c₂)), (((-(2 : K) * (v₃ : K) * c₁ * c₁ * c₁)) / ((9 : K) * c₂ * c₂))]⟩,
       ⟨2, 0, [(((-c₁ * c₁ * c₁)) / ((3 : K) * c₂ * c₂ * c₂)), ((((2 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (2 : K) * c₁ * c₁ * c₁ * c₁)) / ((9 : K) * c₂ * c₂ * c₂))]⟩,
       ⟨2, 0, [(((-(2 : K) * c₁ * c₁)) / ((3 : K) * c₂ * c₂)), ((((2 : K) * (v₁ : K) * c₁ * c₁ * c₁ + (2 : K) * c₁ * c₁ * c₁)) / ((3 : K) * c₂ * c₂))]⟩,
       ⟨2, 0, [(((c₁ * c₁ * c₁)) / ((3 : K) * c₂ * c₂ * c₂)), (((-(2 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (2 : K) * c₁ * c₁ * c₁ * c₁)) / ((9 : K) * c₂ * c₂ * c₂))]⟩,
       ⟨2, 1, [(((-c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂ * c₂)), ((((2 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (2 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (2 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (4 : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / ((3 : K) * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨2, 1, [(((-c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂ * c₂)), ((((2 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (2 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (4 : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / ((3 : K) * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨2, 1, [(((-c₁ * c₁ * c₁ * c₁)) / ((2 : K) * c₂ * c₂ * c₂ * c₂)), ((((v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + c₁ * c₁ * c₁ * c₁ * c₁)) / ((3 : K) * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨2, 1, [(((-(5 : K) * c₁ * c₁ * c₁)) / ((2 : K) * c₂ * c₂ * c₂)), ((((10 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ - (3 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ + (10 : K) * c₁ * c₁ * c₁ * c₁)) / ((3 : K) * c₂ * c₂ * c₂))]⟩,
       ⟨2, 1, [(((-(5 : K) * c₁ * c₁ * c₁)) / ((2 : K) * c₂ * c₂ * c₂)), ((((10 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ - (3 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ + (10 : K) * c₁ * c₁ * c₁ * c₁)) / ((3 : K) * c₂ * c₂ * c₂))]⟩,
       ⟨2, 0, [(-(1 : K)), ((((2 : K) * (v₃ : K) * c₁)) / ((3 : K)))]⟩,
       ⟨2, 0, [(((-(1 : K))) / ((2 : K))), (((-(v₁ : K) * c₁ + (v₃ : K) * c₁ - c₁)) / ((3 : K)))]⟩,
       ⟨2, 0, [(((-(5 : K) * c₂)) / ((2 : K) * c₁)), ((((5 : K) * (v₁ : K) * c₂ - (5 : K) * (v₂ : K) * c₂ + (2 : K) * (v₃ : K) * c₂)) / ((3 : K)))]⟩,
       ⟨2, 0, [(-(1 : K)), (((-(2 : K) * (v₃ : K) * c₁)) / ((3 : K)))]⟩,
       ⟨2, 0, [(-(2 : K)), ((((4 : K) * (v₁ : K) * c₁ - (4 : K) * (v₃ : K) * c₁ + (4 : K) * c₁)) / ((3 : K)))]⟩,
       ⟨2, 0, [(((-(2 : K) * c₁)) / ((5 : K) * c₂)), (((-(20 : K) * (v₁ : K) * c₁ * c₁ + (20 : K) * (v₂ : K) * c₁ * c₁ - (8 : K) * (v₃ : K) * c₁ * c₁)) / ((75 : K) * c₂))]⟩,
       ⟨⟨2, 2, [(-(6 : K)), (-(4 : K) * (v₃ : K) * c₁)]⟩, ⟨2, 2, [((6 : K) * c₁), (-(4 : K) * (v₁ : K) * c₁ * c₁ + (4 : K) * (v₃ : K) * c₁ * c₁ - (4 : K) * c₁ * c₁)]⟩, ⟨2, 1, [(((-(3 : K))) / (c₂)), (((-(2 : K) * (v₃ : K) * c₁ + (2 : K) * c₁)) / (c₂))]⟩, ⟨2, 1, [((((3 : K) * c₁)) / (c₂)), (((-(2 : K) * (v₁ : K) * c₁ * c₁ + (2 : K) * (v₃ : K) * c₁ * c₁ - (2 : K) * c₁ * c₁)) / (c₂))]⟩⟩,
       ⟨⟨2, 0, [(-(1 : K)), ((((2 : K) * (v₃ : K) * c₁)) / ((3 : K)))]⟩, ⟨2, -1, [(((-(3 : K) * c₂)) / ((10 : K))), (((-(5 : K) * (v₁ : K) * c₁ * c₂ + (5 : K) * (v₂ : K) * c₁ * c₂ + (3 : K) * (v₃ : K) * c₁ * c₂ - (5 : K) * c₁ * c₂)) / ((25 : K)))]⟩, ⟨2, 1, [(((-(4 : K) * c₁)) / ((3 : K) * c₂ * c₂))]⟩, ⟨2, 0, [(((-(2 : K) * c₁)) / ((5 : K) * c₂)), (((-(20 : K) * (v₁ : K) * c₁ * c₁ + (20 : K) * (v₂ : K) * c₁ * c₁ - (8 : K) * (v₃ : K) * c₁ * c₁)) / ((75 : K) * c₂))]⟩⟩,
       ⟨⟨2, 0, [(((-(1 : K))) / ((2 : K))), (((-(v₁ : K) * c₁ + (v₃ : K) * c₁ - c₁)) / ((3 : K)))]⟩, ⟨2, 0, [((c₁) / ((6 : K))), ((((v₁ : K) * c₁ * c₁ - (v₃ : K) * c₁ * c₁ + c₁ * c₁)) / ((9 : K)))]⟩, ⟨2, 0, [(((5 : K)) / ((2 : K) * c₂)), (((-(5 : K) * (v₁ : K) * c₁ + (5 : K) * (v₂ : K) * c₁ - (2 : K) * (v₃ : K) * c₁ - (5 : K) * c₁)) / ((3 : K) * c₂))]⟩, ⟨2, 0, [(((-(5 : K) * c₁)) / ((6 : K) * c₂)), ((((5 : K) * (v₁ : K) * c₁ * c₁ - (5 : K) * (v₂ : K) * c₁ * c₁ + (2 : K) * (v₃ : K) * c₁ * c₁)) / ((9 : K) * c₂))]⟩⟩⟩ := by
  dsimp (config := { zeta := true, beta := true, iota := true, proj := true }) only [B1StepStgCond]
  try generalize h__d5 : (((42 : K) * s * (v₁ : K)) - ((9 : K) * s * (v₂ : K)) - ((9 : K) * s * (v₃ : K)) + ((33 : K) * s) - ((4 : K) * (v₁ : K)) + ((6 : K) * (v₂ : K)) + (2 : K)) = d__5 at *
  try generalize h__d4 : (((18 : K) * s * (v₁ : K)) - ((9 : K) * s * (v₂ : K)) - ((27 : K) * s * (v₃ : K)) + ((9 : K) * s) + ((2 : K) * (v₃ : K))) = d__4 at *
  try generalize h__d3 : (((2 : K) * (v₁ : K)) - ((3 : K) * (v₂ : K)) - (1 : K)) = d__3 at *
  try generalize h__d1 : ((v₁ : K) - ((2 : K) * (v₃ : K)) + (1 : K)) = d__1 at *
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
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_zto, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-5 : K) ≠ 0)) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (2 : K) ≠ 0)) hc2) hc2) hc2))⟩, by b1_jp,
      (by b1_om), by b1_jp⟩,
     ⟨⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (by norm_num : (-1 : K) ≠ 0), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero ((by norm_num : (-1 : K) ≠ 0)) ((by norm_num : (2 : K) ≠ 0))), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero ((by norm_num : (-5 : K) ≠ 0)) hc2) (mul_ne_zero ((by norm_num : (2 : K) ≠ 0)) hc1)), by b1_om, by b1_om, by b1_eq⟩,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp⟩⟩

set_option linter.unusedVariables false in
set_option maxHeartbeats 2400000 in
private theorem c1b_Bm_gt2_s0b_R1_cond {K : Type u} [Field K] [CharZero K]
    (v₁ v₂ v₃ : ℤ) {c₁ c₂ s : K}
    (hc1 : c₁ ≠ 0) (hc2 : c₂ ≠ 0) (hs : s ≠ 0)
    (hv2 : v₂ ≤ -2)
    (hv3 : v₃ ≠ 0)
    (hlo : -2 * v₂ - 1 < v₃ - v₁)
    (hd3 : v₁ - 2 * v₃ + 1 ≠ 0)
    (hacc : 2 * v₁ - 3 * v₂ - 1 ≠ 0)
    (hv_nz1 : ((v₁ : K) - ((2 : K) * (v₃ : K)) + (1 : K)) ≠ 0)
    (hv_nz2 : (v₃ : K) ≠ 0)
    (hv_nz3 : (((2 : K) * (v₁ : K)) - ((3 : K) * (v₂ : K)) - (1 : K)) ≠ 0)
    (hs_nz1 : (((18 : K) * s * (v₁ : K)) - ((9 : K) * s * (v₂ : K)) - ((27 : K) * s * (v₃ : K)) + ((9 : K) * s) + ((2 : K) * (v₃ : K))) ≠ 0)
    (hs_nz2 : (((42 : K) * s * (v₁ : K)) - ((9 : K) * s * (v₂ : K)) - ((9 : K) * s * (v₃ : K)) + ((33 : K) * s) - ((4 : K) * (v₁ : K)) + ((6 : K) * (v₂ : K)) + (2 : K)) ≠ 0) :
    B1StepStgCond ⟨.XE (.TL), .XR, .XE (.TL), .XL, .XL, .XE (.TR), .XL, .XL, .XL, .XE (.TE 0), .XL, .XR, .XR, .XE (.TE 0), .XE (.TE 0), .XE (.TE 0)⟩ (v₁) (v₂) (v₃) (c₁) c₂
      ⟨(-v₁ - 1), 0, (-v₂), (v₁ - v₂)⟩ ⟨(-v₁ - 1), 0, (-v₂), (v₁ - v₂)⟩ ⟨(-v₃), (v₁ - v₃ + 1), (-v₂), (v₁ - v₂)⟩
      ⟨⟨4, 1, [(1 : K)]⟩, ⟨2, 1, [(((-c₁)) / ((3 : K)))]⟩, ⟨4, 0, [(((2 : K)) / (c₂))]⟩, ⟨2, 0, [(((-(2 : K) * c₁)) / ((3 : K) * c₂))]⟩⟩
      ⟨⟨4, 1, [(1 : K)]⟩, ⟨2, 1, [(((-c₁)) / ((4 : K)))]⟩, ⟨4, 0, [(((3 : K)) / (c₂))]⟩, ⟨2, 0, [(((-(3 : K) * c₁)) / ((4 : K) * c₂))]⟩⟩
      ⟨⟨2, 0, [(((-(1 : K))) / ((2 : K))), (((-(v₁ : K) * c₁ + (v₃ : K) * c₁ - c₁)) / ((3 : K)))]⟩, ⟨2, 0, [((c₁) / ((6 : K))), ((((v₁ : K) * c₁ * c₁ - (v₃ : K) * c₁ * c₁ + c₁ * c₁)) / ((9 : K)))]⟩, ⟨2, 0, [(((5 : K)) / ((2 : K) * c₂)), (((-(5 : K) * (v₁ : K) * c₁ + (5 : K) * (v₂ : K) * c₁ - (2 : K) * (v₃ : K) * c₁ - (5 : K) * c₁)) / ((3 : K) * c₂))]⟩, ⟨2, 0, [(((-(5 : K) * c₁)) / ((6 : K) * c₂)), ((((5 : K) * (v₁ : K) * c₁ * c₁ - (5 : K) * (v₂ : K) * c₁ * c₁ + (2 : K) * (v₃ : K) * c₁ * c₁)) / ((9 : K) * c₂))]⟩⟩
      ⟨(-2 * v₁ + v₃ - 2), (-v₁ + v₃ - 1), (-v₂), (v₁ - v₂)⟩ ⟨(-v₃), (v₁ + v₂ - v₃ + 2), (-2 * v₂ - 1), (v₁ - v₂)⟩ ⟨(-v₃), (v₁ - v₃ + 1), (-v₂), (v₁ - v₂)⟩
      ⟨⟨2, 1, [(((-(2 : K) * c₁)) / ((3 : K) * c₂))]⟩,
       ⟨2, 1, [(((-(3 : K) * c₁)) / ((4 : K) * c₂))]⟩,
       ⟨2, 0, [((((5 : K) * c₁)) / ((12 : K) * c₂)), ((((5 : K) * (v₂ : K) * c₁ * c₁ - (7 : K) * (v₃ : K) * c₁ * c₁ + (5 : K) * c₁ * c₁)) / ((18 : K) * c₂))]⟩,
       ⟨2, 2, [(1 : K)]⟩,
       ⟨2, 0, [(((-(1 : K))) / (c₂)), (((-(4 : K) * (v₁ : K) * c₁ + (4 : K) * (v₃ : K) * c₁ - c₁)) / ((6 : K) * c₂))]⟩,
       ⟨2, 1, [(((-(5 : K) * c₁)) / ((2 : K) * c₂ * c₂)), ((((5 : K) * (v₁ : K) * c₁ * c₁ - (5 : K) * (v₂ : K) * c₁ * c₁ + (2 : K) * (v₃ : K) * c₁ * c₁)) / ((3 : K) * c₂ * c₂))]⟩,
       ⟨2, 0, [(((-(5 : K) * c₁)) / ((3 : K) * c₂ * c₂)), ((((20 : K) * (v₁ : K) * c₁ * c₁ - (20 : K) * (v₂ : K) * c₁ * c₁ + (8 : K) * (v₃ : K) * c₁ * c₁ + (35 : K) * c₁ * c₁)) / ((18 : K) * c₂ * c₂))]⟩,
       ⟨2, 0, [((((5 : K) * c₁ * c₁)) / ((8 : K) * c₂ * c₂)), (((-(5 : K) * (v₁ : K) * c₁ * c₁ * c₁ + (5 : K) * (v₂ : K) * c₁ * c₁ * c₁ - (2 : K) * (v₃ : K) * c₁ * c₁ * c₁)) / ((12 : K) * c₂ * c₂))]⟩,
       ⟨2, 2, [((c₁) / ((3 : K) * c₂)), ((((2 : K) * (v₁ : K) * c₁ * c₁ - (2 : K) * (v₃ : K) * c₁ * c₁ + (2 : K) * c₁ * c₁)) / ((9 : K) * c₂))]⟩,
       ⟨2, 0, [((((5 : K) * c₁ * c₁ * c₁)) / ((24 : K) * c₂ * c₂ * c₂)), ((((5 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (7 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ + (5 : K) * c₁ * c₁ * c₁ * c₁)) / ((36 : K) * c₂ * c₂ * c₂))]⟩,
       ⟨2, 2, [(((-(5 : K) * c₁ * c₁ * c₁)) / ((24 : K) * c₂ * c₂)), ((((5 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ - (5 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (2 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁)) / ((36 : K) * c₂ * c₂))]⟩,
       ⟨2, 2, [(((-c₁ * c₁)) / ((8 : K) * c₂)), (((-(v₁ : K) * c₁ * c₁ * c₁ + (v₃ : K) * c₁ * c₁ * c₁ - c₁ * c₁ * c₁)) / ((12 : K) * c₂))]⟩,
       ⟨2, 1, [(((c₁ * c₁)) / ((12 : K) * c₂)), ((((4 : K) * (v₁ : K) * c₁ * c₁ * c₁ - (4 : K) * (v₃ : K) * c₁ * c₁ * c₁ + (7 : K) * c₁ * c₁ * c₁)) / ((72 : K) * c₂))]⟩,
       ⟨2, 2, [((((5 : K) * c₁ * c₁ * c₁)) / ((24 : K) * c₂ * c₂ * c₂)), ((((5 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (7 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ + (5 : K) * c₁ * c₁ * c₁ * c₁)) / ((36 : K) * c₂ * c₂ * c₂))]⟩,
       ⟨2, 2, [(((-c₁)) / ((3 : K)))]⟩,
       ⟨2, 0, [((c₁) / ((3 : K) * c₂)), ((((2 : K) * (v₁ : K) * c₁ * c₁ - (2 : K) * (v₃ : K) * c₁ * c₁ + (2 : K) * c₁ * c₁)) / ((9 : K) * c₂))]⟩,
       ⟨2, -1, [(((-(2 : K) * c₂ * c₂)) / ((5 : K) * c₁)), (((-(20 : K) * (v₁ : K) * c₂ * c₂ + (20 : K) * (v₂ : K) * c₂ * c₂ - (8 : K) * (v₃ : K) * c₂ * c₂ - (15 : K) * c₂ * c₂)) / ((75 : K)))]⟩,
       ⟨2, 0, [(((-(3 : K) * c₁)) / ((8 : K)))]⟩,
       ⟨2, 0, [(1 : K), (((-c₁)) / ((2 : K)))]⟩,
       ⟨2, 0, [(1 : K), ((c₁) / ((2 : K)))]⟩,
       ⟨2, 0, [(1 : K), (((-(7 : K) * c₁)) / ((6 : K)))]⟩,
       ⟨2, 0, [c₁, (((-(v₁ : K) * c₁ * c₁)) / ((2 : K)))]⟩,
       ⟨2, 0, [c₂, (((-(v₂ : K) * c₁ * c₂)) / ((2 : K)))]⟩,
       ⟨1, 0, [(1 : K)]⟩,
       ⟨1, 0, [c₁]⟩,
       ⟨1, 0, [c₂]⟩,
       ⟨2, 0, [(1 : K), ((((v₃ : K) * c₁)) / ((2 : K)))]⟩,
       ⟨2, 0, [c₁, (((-(7 : K) * (v₁ : K) * c₁ * c₁)) / ((6 : K)))]⟩,
       ⟨2, 0, [c₂, (((-(7 : K) * (v₂ : K) * c₁ * c₂)) / ((6 : K)))]⟩,
       ⟨2, 0, [(1 : K), (((-(7 : K) * (v₃ : K) * c₁)) / ((6 : K)))]⟩,
       ⟨2, 0, [(((-c₁)) / (c₂)), (((-(v₁ : K) * c₁ * c₁ + (4 : K) * (v₃ : K) * c₁ * c₁ - c₁ * c₁)) / ((6 : K) * c₂))]⟩,
       ⟨2, 0, [(-(1 : K)), (((-(4 : K) * (v₁ : K) * c₁ + (3 : K) * (v₂ : K) * c₁ + (4 : K) * (v₃ : K) * c₁ - c₁)) / ((6 : K)))]⟩,
       ⟨2, 0, [((c₁) / ((3 : K) * c₂)), ((((8 : K) * (v₁ : K) * c₁ * c₁ - (3 : K) * (v₂ : K) * c₁ * c₁ - (8 : K) * (v₃ : K) * c₁ * c₁ + (5 : K) * c₁ * c₁)) / ((18 : K) * c₂))]⟩,
       ⟨1, 1, [(((-(5 : K) * c₁ * c₁)) / ((2 : K) * c₂ * c₂))]⟩,
       ⟨2, 0, [(1 : K)]⟩,
       ⟨2, 0, [((((5 : K) * c₁ * c₁)) / ((8 : K) * c₂ * c₂)), (((-(20 : K) * (v₁ : K) * c₁ * c₁ * c₁ + (20 : K) * (v₂ : K) * c₁ * c₁ * c₁ - (43 : K) * (v₃ : K) * c₁ * c₁ * c₁)) / ((48 : K) * c₂ * c₂))]⟩,
       ⟨2, 0, [(((-(25 : K) * c₁ * c₁ * c₁)) / ((24 : K) * c₂ * c₂ * c₂)), ((((200 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ - (25 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (80 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ + (175 : K) * c₁ * c₁ * c₁ * c₁)) / ((144 : K) * c₂ * c₂ * c₂))]⟩,
       ⟨2, 0, [(((-(25 : K) * c₁ * c₁)) / ((24 : K) * c₂ * c₂)), ((((95 : K) * (v₁ : K) * c₁ * c₁ * c₁ - (25 : K) * (v₂ : K) * c₁ * c₁ * c₁ + (10 : K) * (v₃ : K) * c₁ * c₁ * c₁ + (70 : K) * c₁ * c₁ * c₁)) / ((36 : K) * c₂ * c₂))]⟩,
       ⟨2, 0, [((((25 : K) * c₁ * c₁ * c₁)) / ((24 : K) * c₂ * c₂ * c₂)), (((-(200 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ + (25 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (80 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ - (175 : K) * c₁ * c₁ * c₁ * c₁)) / ((144 : K) * c₂ * c₂ * c₂))]⟩,
       ⟨2, 0, [((((25 : K) * c₁ * c₁ * c₁ * c₁)) / ((24 : K) * c₂ * c₂ * c₂ * c₂)), (((-(175 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (25 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (105 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (150 : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / ((144 : K) * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨2, 0, [((((25 : K) * c₁ * c₁ * c₁ * c₁)) / ((24 : K) * c₂ * c₂ * c₂ * c₂)), (((-(175 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (25 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (180 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (150 : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / ((144 : K) * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨2, 0, [((((25 : K) * c₁ * c₁ * c₁ * c₁)) / ((36 : K) * c₂ * c₂ * c₂ * c₂)), (((-(100 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (25 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (385 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (125 : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / ((432 : K) * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨2, 0, [((((5 : K) * c₁ * c₁ * c₁)) / ((4 : K) * c₂ * c₂ * c₂)), (((-(355 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ + (120 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (128 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ - (235 : K) * c₁ * c₁ * c₁ * c₁)) / ((144 : K) * c₂ * c₂ * c₂))]⟩,
       ⟨2, 0, [((((35 : K) * c₁ * c₁ * c₁)) / ((24 : K) * c₂ * c₂ * c₂)), (((-(335 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ + (125 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (196 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ - (210 : K) * c₁ * c₁ * c₁ * c₁)) / ((144 : K) * c₂ * c₂ * c₂))]⟩,
       ⟨2, 0, [(-(1 : K)), ((((v₃ : K) * c₁)) / ((2 : K)))]⟩,
       ⟨2, 0, [(((-(2 : K))) / ((3 : K))), (((-(10 : K) * (v₁ : K) * c₁ + (3 : K) * (v₂ : K) * c₁ + (7 : K) * (v₃ : K) * c₁ - (7 : K) * c₁)) / ((18 : K)))]⟩,
       ⟨2, 0, [(((-(7 : K) * c₂)) / ((5 : K) * c₁)), ((((90 : K) * (v₁ : K) * c₂ - (90 : K) * (v₂ : K) * c₂ + (49 : K) * (v₃ : K) * c₂)) / ((150 : K)))]⟩,
       ⟨2, 0, [(-(1 : K)), (((-(v₃ : K) * c₁)) / ((2 : K)))]⟩,
       ⟨2, 0, [(((-(3 : K))) / ((2 : K))), ((((10 : K) * (v₁ : K) * c₁ - (3 : K) * (v₂ : K) * c₁ - (7 : K) * (v₃ : K) * c₁ + (7 : K) * c₁)) / ((8 : K)))]⟩,
       ⟨2, 0, [(((-(5 : K) * c₁)) / ((7 : K) * c₂)), (((-(90 : K) * (v₁ : K) * c₁ * c₁ + (90 : K) * (v₂ : K) * c₁ * c₁ - (49 : K) * (v₃ : K) * c₁ * c₁)) / ((294 : K) * c₂))]⟩,
       ⟨⟨2, 2, [(-(1 : K)), (((-(v₃ : K) * c₁)) / ((2 : K)))]⟩, ⟨1, 2, [((c₁) / ((2 : K)))]⟩, ⟨1, 0, [(((1 : K)) / (c₂))]⟩, ⟨2, 0, [(((-c₁)) / ((2 : K) * c₂)), ((((2 : K) * (v₁ : K) * c₁ * c₁ - (3 : K) * (v₂ : K) * c₁ * c₁ + (v₃ : K) * c₁ * c₁ - c₁ * c₁)) / ((24 : K) * c₂))]⟩⟩,
       ⟨⟨2, 0, [(-(1 : K)), ((((v₃ : K) * c₁)) / ((2 : K)))]⟩, ⟨2, -1, [(((-(2 : K) * c₂)) / ((7 : K))), (((-(46 : K) * (v₁ : K) * c₁ * c₂ + (46 : K) * (v₂ : K) * c₁ * c₂ - (21 : K) * c₁ * c₂)) / ((147 : K)))]⟩, ⟨2, 1, [(((-(5 : K) * c₁)) / ((2 : K) * c₂ * c₂)), ((((5 : K) * (v₁ : K) * c₁ * c₁ - (5 : K) * (v₂ : K) * c₁ * c₁ + (2 : K) * (v₃ : K) * c₁ * c₁)) / ((3 : K) * c₂ * c₂))]⟩, ⟨2, 0, [(((-(5 : K) * c₁)) / ((7 : K) * c₂)), (((-(90 : K) * (v₁ : K) * c₁ * c₁ + (90 : K) * (v₂ : K) * c₁ * c₁ - (49 : K) * (v₃ : K) * c₁ * c₁)) / ((294 : K) * c₂))]⟩⟩,
       ⟨⟨1, 0, [(((-(2 : K))) / ((3 : K)))]⟩, ⟨1, 0, [((c₁) / ((4 : K)))]⟩, ⟨1, 0, [(((7 : K)) / ((3 : K) * c₂))]⟩, ⟨1, 0, [(((-(7 : K) * c₁)) / ((8 : K) * c₂))]⟩⟩⟩ := by
  dsimp (config := { zeta := true, beta := true, iota := true, proj := true }) only [B1StepStgCond]
  try generalize h__d5 : (((42 : K) * s * (v₁ : K)) - ((9 : K) * s * (v₂ : K)) - ((9 : K) * s * (v₃ : K)) + ((33 : K) * s) - ((4 : K) * (v₁ : K)) + ((6 : K) * (v₂ : K)) + (2 : K)) = d__5 at *
  try generalize h__d4 : (((18 : K) * s * (v₁ : K)) - ((9 : K) * s * (v₂ : K)) - ((27 : K) * s * (v₃ : K)) + ((9 : K) * s) + ((2 : K) * (v₃ : K))) = d__4 at *
  try generalize h__d3 : (((2 : K) * (v₁ : K)) - ((3 : K) * (v₂ : K)) - (1 : K)) = d__3 at *
  try generalize h__d1 : ((v₁ : K) - ((2 : K) * (v₃ : K)) + (1 : K)) = d__1 at *
  refine ⟨⟨by omega, by omega, by omega, by omega, by omega, by omega,
      by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
      by omega, by omega, by omega, by omega⟩,
     ⟨by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero ((by norm_num : (-1 : K) ≠ 0)) (hc2))⟩, by b1_jp,
      (by b1_om), by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero ((by norm_num : (-5 : K) ≠ 0)) hc1) (mul_ne_zero (mul_ne_zero ((by norm_num : (3 : K) ≠ 0)) hc2) hc2))⟩, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (hc1) hc1) (mul_ne_zero ((by norm_num : (12 : K) ≠ 0)) hc2))⟩, by b1_jp,
      (by b1_om), by b1_jp⟩,
     ⟨⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (5 : K) ≠ 0)) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (24 : K) ≠ 0)) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (5 : K) ≠ 0)) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (24 : K) ≠ 0)) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (5 : K) ≠ 0)) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (24 : K) ≠ 0)) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (hc1) (mul_ne_zero ((by norm_num : (3 : K) ≠ 0)) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (hc1) (mul_ne_zero ((by norm_num : (3 : K) ≠ 0)) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      by b1_jp,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (5 : K) ≠ 0)) hc1) hc1) (mul_ne_zero (mul_ne_zero ((by norm_num : (8 : K) ≠ 0)) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩⟩,
     ⟨by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev⟩,
     ⟨by b1_jp, (by b1_om), by b1_jp, by b1_jp,
      by b1_jp, (by b1_om), by b1_jp,
      by b1_jp, by b1_jp, ⟨by b1_om, by b1_om, by b1_om, by b1_zto, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-25 : K) ≠ 0)) hc1) hc1) (mul_ne_zero (mul_ne_zero ((by norm_num : (24 : K) ≠ 0)) hc2) hc2))⟩, by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_zto, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (25 : K) ≠ 0)) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (36 : K) ≠ 0)) hc2) hc2) hc2) hc2))⟩, by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_zto, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (5 : K) ≠ 0)) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (4 : K) ≠ 0)) hc2) hc2) hc2))⟩, by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_zto, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (35 : K) ≠ 0)) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (24 : K) ≠ 0)) hc2) hc2) hc2))⟩, by b1_jp⟩,
     ⟨⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-25 : K) ≠ 0)) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (24 : K) ≠ 0)) hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-25 : K) ≠ 0)) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (24 : K) ≠ 0)) hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-25 : K) ≠ 0)) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (24 : K) ≠ 0)) hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (by norm_num : (-1 : K) ≠ 0), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero ((by norm_num : (-2 : K) ≠ 0)) ((by norm_num : (3 : K) ≠ 0))), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero ((by norm_num : (-7 : K) ≠ 0)) hc2) (mul_ne_zero ((by norm_num : (5 : K) ≠ 0)) hc1)), by b1_om, by b1_om, by b1_eq⟩,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp⟩⟩

set_option linter.unusedVariables false in
set_option maxHeartbeats 6000000 in
private theorem c1b_Bm_gt2_s0b_R2_cond {K : Type u} [Field K] [CharZero K]
    (v₁ v₂ v₃ : ℤ) {c₁ c₂ s : K}
    (hc1 : c₁ ≠ 0) (hc2 : c₂ ≠ 0) (hs : s ≠ 0)
    (hv2 : v₂ ≤ -2)
    (hv3 : v₃ ≠ 0)
    (hlo : -2 * v₂ - 1 < v₃ - v₁)
    (hd3 : v₁ - 2 * v₃ + 1 ≠ 0)
    (hacc : 2 * v₁ - 3 * v₂ - 1 ≠ 0)
    (hv_nz1 : ((v₁ : K) - ((2 : K) * (v₃ : K)) + (1 : K)) ≠ 0)
    (hv_nz2 : (v₃ : K) ≠ 0)
    (hv_nz3 : (((2 : K) * (v₁ : K)) - ((3 : K) * (v₂ : K)) - (1 : K)) ≠ 0)
    (hs_nz1 : (((18 : K) * s * (v₁ : K)) - ((9 : K) * s * (v₂ : K)) - ((27 : K) * s * (v₃ : K)) + ((9 : K) * s) + ((2 : K) * (v₃ : K))) ≠ 0)
    (hs_nz2 : (((42 : K) * s * (v₁ : K)) - ((9 : K) * s * (v₂ : K)) - ((9 : K) * s * (v₃ : K)) + ((33 : K) * s) - ((4 : K) * (v₁ : K)) + ((6 : K) * (v₂ : K)) + (2 : K)) ≠ 0) :
    B1StepStgCond ⟨.XE (.TL), .XR, .XE (.TL), .XL, .XL, .XE (.TR), .XL, .XL, .XL, .XL, .XL, .XR, .XR, .XE (.TE 0), .XE (.TE 0), .XE (.TE 1)⟩ (v₁) (v₂) (v₃) (c₁) c₂
      ⟨(-v₁ - 1), 0, (-v₂), (v₁ - v₂)⟩ ⟨(-v₃), (v₁ + v₂ - v₃ + 2), (-2 * v₂ - 1), (v₁ - v₂)⟩ ⟨(-v₃), (v₁ + v₂ - v₃ + 2), (-2 * v₂ - 1), (v₁ - v₂)⟩
      ⟨⟨4, 1, [s]⟩, ⟨2, 1, [(((-c₁ * s)) / ((2 : K)))]⟩, ⟨4, 0, [(((1 : K)) / (c₂))]⟩, ⟨2, 0, [(((-c₁)) / ((2 : K) * c₂))]⟩⟩
      ⟨⟨2, 0, [(-(1 : K)), ((((v₃ : K) * c₁)) / ((2 : K)))]⟩, ⟨2, -1, [(((-(2 : K) * c₂)) / ((7 : K))), (((-(46 : K) * (v₁ : K) * c₁ * c₂ + (46 : K) * (v₂ : K) * c₁ * c₂ - (21 : K) * c₁ * c₂)) / ((147 : K)))]⟩, ⟨2, 1, [(((-(5 : K) * c₁)) / ((2 : K) * c₂ * c₂)), ((((5 : K) * (v₁ : K) * c₁ * c₁ - (5 : K) * (v₂ : K) * c₁ * c₁ + (2 : K) * (v₃ : K) * c₁ * c₁)) / ((3 : K) * c₂ * c₂))]⟩, ⟨2, 0, [(((-(5 : K) * c₁)) / ((7 : K) * c₂)), (((-(90 : K) * (v₁ : K) * c₁ * c₁ + (90 : K) * (v₂ : K) * c₁ * c₁ - (49 : K) * (v₃ : K) * c₁ * c₁)) / ((294 : K) * c₂))]⟩⟩
      ⟨⟨2, 0, [(-(1 : K)), ((((2 : K) * (v₃ : K) * c₁)) / ((3 : K)))]⟩, ⟨2, -1, [(((-(3 : K) * c₂)) / ((10 : K))), (((-(5 : K) * (v₁ : K) * c₁ * c₂ + (5 : K) * (v₂ : K) * c₁ * c₂ + (3 : K) * (v₃ : K) * c₁ * c₂ - (5 : K) * c₁ * c₂)) / ((25 : K)))]⟩, ⟨2, 1, [(((-(4 : K) * c₁)) / ((3 : K) * c₂ * c₂))]⟩, ⟨2, 0, [(((-(2 : K) * c₁)) / ((5 : K) * c₂)), (((-(20 : K) * (v₁ : K) * c₁ * c₁ + (20 : K) * (v₂ : K) * c₁ * c₁ - (8 : K) * (v₃ : K) * c₁ * c₁)) / ((75 : K) * c₂))]⟩⟩
      ⟨(-v₁ - 1), 0, (-v₂), (v₁ - v₂)⟩ ⟨(-v₃), (v₁ + v₂ - v₃ + 2), (-3 * v₂ - 2), (v₁ - 2 * v₂ - 1)⟩ ⟨(-v₃), (v₁ + v₂ - v₃ + 2), (-v₂), (v₁ + 1)⟩
      ⟨⟨2, 1, [(((-c₁ * s)) / ((2 : K) * c₂))]⟩,
       ⟨2, 0, [((((5 : K) * c₁)) / ((7 : K) * c₂)), ((((45 : K) * (v₁ : K) * c₁ * c₁ - (45 : K) * (v₂ : K) * c₁ * c₁ - (28 : K) * (v₃ : K) * c₁ * c₁)) / ((147 : K) * c₂))]⟩,
       ⟨2, 0, [((((2 : K) * c₁)) / ((5 : K) * c₂)), ((((20 : K) * (v₁ : K) * c₁ * c₁ - (20 : K) * (v₂ : K) * c₁ * c₁ - (12 : K) * (v₃ : K) * c₁ * c₁)) / ((75 : K) * c₂))]⟩,
       ⟨2, 1, [(-s), ((((v₃ : K) * c₁ * s)) / ((2 : K)))]⟩,
       ⟨2, 0, [(((-(1 : K))) / (c₂)), ((((8 : K) * (v₃ : K) * c₁ + (9 : K) * c₁ * s)) / ((12 : K) * c₂))]⟩,
       ⟨2, 2, [(((c₁ * c₁ * s)) / (c₂ * c₂ * c₂))]⟩,
       ⟨2, 1, [((((2 : K) * c₁ * c₁)) / ((3 : K) * c₂ * c₂ * c₂)), (((-c₁ * c₁ * c₁ * s)) / ((2 : K) * c₂ * c₂ * c₂))]⟩,
       ⟨2, 0, [((((2 : K) * c₁ * c₁)) / ((7 : K) * c₂ * c₂)), ((((46 : K) * (v₁ : K) * c₁ * c₁ * c₁ - (46 : K) * (v₂ : K) * c₁ * c₁ * c₁ + (21 : K) * (v₃ : K) * c₁ * c₁ * c₁)) / ((147 : K) * c₂ * c₂))]⟩,
       ⟨2, 1, [(((-c₁ * s)) / ((2 : K) * c₂)), ((((7 : K) * (v₃ : K) * c₁ * c₁ * s)) / ((12 : K) * c₂))]⟩,
       ⟨2, 0, [(((c₁ * c₁ * c₁)) / ((7 : K) * c₂ * c₂ * c₂)), ((((46 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ - (46 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (7 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁)) / ((294 : K) * c₂ * c₂ * c₂))]⟩,
       ⟨2, 1, [(((c₁ * c₁ * c₁ * s)) / ((7 : K) * c₂ * c₂)), ((((23 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * s - (23 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s)) / ((147 : K) * c₂ * c₂))]⟩,
       ⟨2, 0, [(((-(3 : K) * c₁ * s)) / ((14 : K))), (((-(23 : K) * (v₁ : K) * c₁ * c₁ * s + (23 : K) * (v₂ : K) * c₁ * c₁ * s + (14 : K) * (v₃ : K) * c₁ * c₁ * s - (14 : K) * c₁ * c₁ * s)) / ((98 : K)))]⟩,
       ⟨2, -1, [((c₁) / ((7 : K))), ((((92 : K) * (v₁ : K) * c₁ * c₁ - (92 : K) * (v₂ : K) * c₁ * c₁ - (56 : K) * (v₃ : K) * c₁ * c₁ + (63 : K) * c₁ * c₁ * s + (42 : K) * c₁ * c₁)) / ((588 : K)))]⟩,
       ⟨2, 1, [(((-c₁ * c₁ * c₁ * s)) / ((7 : K) * c₂ * c₂ * c₂)), (((-(23 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * s + (23 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s + (14 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s)) / ((147 : K) * c₂ * c₂ * c₂))]⟩,
       ⟨2, 1, [(((c₁ * s)) / ((2 : K))), (((-(v₃ : K) * c₁ * c₁ * s)) / ((4 : K)))]⟩,
       ⟨2, 0, [((c₁) / ((2 : K) * c₂)), (((-(v₃ : K) * c₁ * c₁)) / ((3 : K) * c₂))]⟩,
       ⟨2, -2, [(((c₂ * c₂ * c₂)) / (s * c₁ * c₁)), ((((3 : K) * c₂ * c₂ * c₂ * s + (2 : K) * c₂ * c₂ * c₂)) / ((4 : K) * c₁ * s))]⟩,
       ⟨2, -1, [((((3 : K) * c₂)) / ((7 : K))), ((((46 : K) * (v₁ : K) * c₁ * c₂ - (46 : K) * (v₂ : K) * c₁ * c₂ + (21 : K) * (v₃ : K) * c₁ * c₂ + (28 : K) * c₁ * c₂)) / ((98 : K)))]⟩,
       ⟨2, 0, [(1 : K), (((-(3 : K) * c₁ * s)) / ((4 : K)))]⟩,
       ⟨2, 0, [(1 : K), ((((3 : K) * c₁ * s + (2 : K) * c₁)) / ((4 : K)))]⟩,
       ⟨2, 0, [(1 : K), (((-(9 : K) * c₁ * s + (8 : K) * c₁)) / ((12 : K)))]⟩,
       ⟨2, 0, [c₁, (((-(3 : K) * (v₁ : K) * c₁ * c₁ * s)) / ((4 : K)))]⟩,
       ⟨2, 0, [c₂, (((-(3 : K) * (v₂ : K) * c₁ * c₂ * s)) / ((4 : K)))]⟩,
       ⟨1, 0, [(1 : K)]⟩,
       ⟨1, 0, [c₁]⟩,
       ⟨1, 0, [c₂]⟩,
       ⟨2, 0, [(1 : K), ((((3 : K) * (v₃ : K) * c₁ * s + (2 : K) * (v₃ : K) * c₁)) / ((4 : K)))]⟩,
       ⟨1, 0, [c₁]⟩,
       ⟨2, 0, [c₂, (((-(9 : K) * (v₂ : K) * c₁ * c₂ * s + (8 : K) * (v₂ : K) * c₁ * c₂)) / ((12 : K)))]⟩,
       ⟨2, 0, [(1 : K), (((-(9 : K) * (v₃ : K) * c₁ * s + (8 : K) * (v₃ : K) * c₁)) / ((12 : K)))]⟩,
       ⟨2, 0, [(((-c₁)) / (c₂)), ((((9 : K) * (v₁ : K) * c₁ * c₁ * s + (8 : K) * (v₃ : K) * c₁ * c₁ + (9 : K) * c₁ * c₁ * s)) / ((12 : K) * c₂))]⟩,
       ⟨2, 0, [(-(1 : K)), ((((9 : K) * (v₂ : K) * c₁ * s + (8 : K) * (v₃ : K) * c₁ + (9 : K) * c₁ * s)) / ((12 : K)))]⟩,
       ⟨2, 0, [((c₁) / ((2 : K) * c₂)), (((-(9 : K) * (v₂ : K) * c₁ * c₁ * s - (16 : K) * (v₃ : K) * c₁ * c₁ - (9 : K) * c₁ * c₁ * s)) / ((24 : K) * c₂))]⟩,
       ⟨1, 2, [(((c₁ * c₁ * c₁ * s)) / (c₂ * c₂ * c₂))]⟩,
       ⟨2, 0, [(1 : K)]⟩,
       ⟨2, 0, [((((2 : K) * c₁ * c₁)) / ((7 : K) * c₂ * c₂)), ((((92 : K) * (v₁ : K) * c₁ * c₁ * c₁ - (92 : K) * (v₂ : K) * c₁ * c₁ * c₁ - (63 : K) * (v₃ : K) * c₁ * c₁ * c₁ * s + (98 : K) * (v₃ : K) * c₁ * c₁ * c₁)) / ((294 : K) * c₂ * c₂))]⟩,
       ⟨2, 1, [((((4 : K) * c₁ * c₁ * c₁ * c₁)) / ((21 : K) * c₂ * c₂ * c₂ * c₂)), ((((92 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (63 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s - (36 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (42 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (63 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s)) / ((441 : K) * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨2, 0, [((((2 : K) * c₁ * c₁)) / ((7 : K) * c₂ * c₂)), ((((46 : K) * (v₁ : K) * c₁ * c₁ * c₁ - (46 : K) * (v₂ : K) * c₁ * c₁ * c₁ + (21 : K) * (v₃ : K) * c₁ * c₁ * c₁)) / ((147 : K) * c₂ * c₂))]⟩,
       ⟨2, 1, [(((-(4 : K) * c₁ * c₁ * c₁ * c₁)) / ((21 : K) * c₂ * c₂ * c₂ * c₂)), (((-(92 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (63 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s + (36 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (42 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (63 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s)) / ((441 : K) * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨2, 1, [(((-(4 : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / ((21 : K) * c₂ * c₂ * c₂ * c₂ * c₂)), ((((63 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s - (92 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (63 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s + (36 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (63 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s - (28 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (126 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s)) / ((441 : K) * c₂ * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨2, 1, [(((-(4 : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / ((21 : K) * c₂ * c₂ * c₂ * c₂ * c₂)), ((((63 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s - (92 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (63 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s + (36 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (14 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (126 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s)) / ((441 : K) * c₂ * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨2, 1, [(((-(4 : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / ((21 : K) * c₂ * c₂ * c₂ * c₂ * c₂)), (((-(184 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (189 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s + (72 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (63 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s + (42 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (189 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s)) / ((882 : K) * c₂ * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨2, 0, [(((-c₁ * c₁ * c₁)) / ((7 : K) * c₂ * c₂ * c₂)), ((((126 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * s - (92 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ + (92 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (189 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s - (14 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ + (126 : K) * c₁ * c₁ * c₁ * c₁ * s)) / ((588 : K) * c₂ * c₂ * c₂))]⟩,
       ⟨1, 1, [((((18 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * s - (9 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s - (27 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s + (2 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ + (9 : K) * c₁ * c₁ * c₁ * c₁ * s)) / ((84 : K) * c₂ * c₂ * c₂))]⟩,
       ⟨2, 0, [(-(1 : K)), ((((3 : K) * (v₃ : K) * c₁ * s + (2 : K) * (v₃ : K) * c₁)) / ((4 : K)))]⟩,
       ⟨2, 0, [(-(1 : K)), (((-(18 : K) * (v₁ : K) * c₁ * s + (9 : K) * (v₂ : K) * c₁ * s + (9 : K) * (v₃ : K) * c₁ * s + (14 : K) * (v₃ : K) * c₁ - (9 : K) * c₁ * s)) / ((24 : K)))]⟩,
       ⟨1, 0, [((((18 : K) * (v₁ : K) * c₂ * c₂ * s - (9 : K) * (v₂ : K) * c₂ * c₂ * s - (27 : K) * (v₃ : K) * c₂ * c₂ * s + (2 : K) * (v₃ : K) * c₂ * c₂ + (9 : K) * c₂ * c₂ * s)) / ((16 : K) * c₁))]⟩,
       ⟨2, 0, [(-(1 : K)), (((-(3 : K) * (v₃ : K) * c₁ * s - (2 : K) * (v₃ : K) * c₁)) / ((4 : K)))]⟩,
       ⟨2, 0, [(-(1 : K)), ((((18 : K) * (v₁ : K) * c₁ * s - (9 : K) * (v₂ : K) * c₁ * s - (9 : K) * (v₃ : K) * c₁ * s - (14 : K) * (v₃ : K) * c₁ + (9 : K) * c₁ * s)) / ((24 : K)))]⟩,
       ⟨1, 0, [((((16 : K) * c₁)) / (c₂ * c₂ * (((18 : K) * s * (v₁ : K)) - ((9 : K) * s * (v₂ : K)) - ((27 : K) * s * (v₃ : K)) + ((9 : K) * s) + ((2 : K) * (v₃ : K)))))]⟩,
       ⟨⟨2, 1, [s, ((((3 : K) * (v₃ : K) * c₁ * s * s)) / ((4 : K)))]⟩, ⟨1, 1, [(((-c₁ * s)) / ((2 : K)))]⟩, ⟨1, 0, [(((1 : K)) / (c₂))]⟩, ⟨2, 0, [(((-c₁)) / ((2 : K) * c₂)), ((((18 : K) * (v₁ : K) * c₁ * c₁ * s - (9 : K) * (v₂ : K) * c₁ * c₁ * s - (9 : K) * (v₃ : K) * c₁ * c₁ * s + (2 : K) * (v₃ : K) * c₁ * c₁ + (9 : K) * c₁ * c₁ * s)) / ((48 : K) * c₂))]⟩⟩,
       ⟨⟨1, 0, [(-(1 : K))]⟩, ⟨1, -2, [(((-(16 : K) * c₂)) / (c₁ * s * (((18 : K) * s * (v₁ : K)) - ((9 : K) * s * (v₂ : K)) - ((27 : K) * s * (v₃ : K)) + ((9 : K) * s) + ((2 : K) * (v₃ : K)))))]⟩, ⟨1, 2, [(((c₁ * c₁ * s)) / (c₂ * c₂ * c₂))]⟩, ⟨1, 0, [((((16 : K) * c₁)) / (c₂ * c₂ * (((18 : K) * s * (v₁ : K)) - ((9 : K) * s * (v₂ : K)) - ((27 : K) * s * (v₃ : K)) + ((9 : K) * s) + ((2 : K) * (v₃ : K)))))]⟩⟩,
       ⟨⟨1, 0, [(-(1 : K))]⟩, ⟨1, -1, [(((-(3 : K) * c₂)) / ((7 : K)))]⟩, ⟨1, 1, [((((18 : K) * (v₁ : K) * c₁ * s - (9 : K) * (v₂ : K) * c₁ * s - (27 : K) * (v₃ : K) * c₁ * s + (2 : K) * (v₃ : K) * c₁ + (9 : K) * c₁ * s)) / ((24 : K) * c₂))]⟩, ⟨1, 0, [((((18 : K) * (v₁ : K) * c₁ * s - (9 : K) * (v₂ : K) * c₁ * s - (27 : K) * (v₃ : K) * c₁ * s + (2 : K) * (v₃ : K) * c₁ + (9 : K) * c₁ * s)) / ((56 : K)))]⟩⟩⟩ := by
  dsimp (config := { zeta := true, beta := true, iota := true, proj := true }) only [B1StepStgCond]
  try generalize h__d5 : (((42 : K) * s * (v₁ : K)) - ((9 : K) * s * (v₂ : K)) - ((9 : K) * s * (v₃ : K)) + ((33 : K) * s) - ((4 : K) * (v₁ : K)) + ((6 : K) * (v₂ : K)) + (2 : K)) = d__5 at *
  try generalize h__d4 : (((18 : K) * s * (v₁ : K)) - ((9 : K) * s * (v₂ : K)) - ((27 : K) * s * (v₃ : K)) + ((9 : K) * s) + ((2 : K) * (v₃ : K))) = d__4 at *
  try generalize h__d3 : (((2 : K) * (v₁ : K)) - ((3 : K) * (v₂ : K)) - (1 : K)) = d__3 at *
  try generalize h__d1 : ((v₁ : K) - ((2 : K) * (v₃ : K)) + (1 : K)) = d__1 at *
  refine ⟨⟨by omega, by omega, by omega, by omega, by omega, by omega,
      by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
      by omega, by omega, by omega, by omega⟩,
     ⟨by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero ((by norm_num : (-1 : K) ≠ 0)) (hc2))⟩, by b1_jp,
      (by b1_om), by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (2 : K) ≠ 0)) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (3 : K) ≠ 0)) hc2) hc2) hc2))⟩, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero (hc1) ((by norm_num : (7 : K) ≠ 0)))⟩, by b1_jp,
      (by b1_om), by b1_jp⟩,
     ⟨⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-1 : K) ≠ 0)) hs) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (7 : K) ≠ 0)) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-1 : K) ≠ 0)) hs) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (7 : K) ≠ 0)) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-1 : K) ≠ 0)) hs) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (7 : K) ≠ 0)) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-1 : K) ≠ 0)) hc1) hs) (mul_ne_zero ((by norm_num : (2 : K) ≠ 0)) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-1 : K) ≠ 0)) hc1) hs) (mul_ne_zero ((by norm_num : (2 : K) ≠ 0)) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      by b1_jp,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (2 : K) ≠ 0)) hc1) hc1) (mul_ne_zero (mul_ne_zero ((by norm_num : (7 : K) ≠ 0)) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩⟩,
     ⟨by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev⟩,
     ⟨by b1_jp, (by b1_om), by b1_jp, by b1_jp,
      by b1_jp, (by b1_om), by b1_jp,
      by b1_jp, by b1_jp, (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_zto, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-4 : K) ≠ 0)) hc1) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (21 : K) ≠ 0)) hc2) hc2) hc2) hc2) hc2))⟩, by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_zto, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-1 : K) ≠ 0)) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (7 : K) ≠ 0)) hc2) hc2) hc2))⟩, by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_zto, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hc1) hc1) hc1) hc1) hs_nz1) (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (84 : K) ≠ 0)) hc2) hc2) hc2))⟩, by b1_jp⟩,
     ⟨⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (4 : K) ≠ 0)) hc1) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (21 : K) ≠ 0)) hc2) hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (4 : K) ≠ 0)) hc1) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (21 : K) ≠ 0)) hc2) hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (4 : K) ≠ 0)) hc1) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (21 : K) ≠ 0)) hc2) hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (by norm_num : (-1 : K) ≠ 0), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (by norm_num : (-1 : K) ≠ 0), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (hc2) hc2) hs_nz1) (mul_ne_zero ((by norm_num : (16 : K) ≠ 0)) hc1)), by b1_om, by b1_om, by b1_eq⟩,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp⟩⟩

set_option linter.unusedVariables false in
set_option maxHeartbeats 2400000 in
private theorem c1b_Bm_gt2_s0b_R3_cond {K : Type u} [Field K] [CharZero K]
    (v₁ v₂ v₃ : ℤ) {c₁ c₂ s : K}
    (hc1 : c₁ ≠ 0) (hc2 : c₂ ≠ 0) (hs : s ≠ 0)
    (hv2 : v₂ ≤ -2)
    (hv3 : v₃ ≠ 0)
    (hlo : -2 * v₂ - 1 < v₃ - v₁)
    (hd3 : v₁ - 2 * v₃ + 1 ≠ 0)
    (hacc : 2 * v₁ - 3 * v₂ - 1 ≠ 0)
    (hv_nz1 : ((v₁ : K) - ((2 : K) * (v₃ : K)) + (1 : K)) ≠ 0)
    (hv_nz2 : (v₃ : K) ≠ 0)
    (hv_nz3 : (((2 : K) * (v₁ : K)) - ((3 : K) * (v₂ : K)) - (1 : K)) ≠ 0)
    (hs_nz1 : (((18 : K) * s * (v₁ : K)) - ((9 : K) * s * (v₂ : K)) - ((27 : K) * s * (v₃ : K)) + ((9 : K) * s) + ((2 : K) * (v₃ : K))) ≠ 0)
    (hs_nz2 : (((42 : K) * s * (v₁ : K)) - ((9 : K) * s * (v₂ : K)) - ((9 : K) * s * (v₃ : K)) + ((33 : K) * s) - ((4 : K) * (v₁ : K)) + ((6 : K) * (v₂ : K)) + (2 : K)) ≠ 0) :
    B1StepStgCond ⟨.XE (.TL), .XR, .XE (.TL), .XL, .XL, .XE (.TR), .XL, .XL, .XL, .XE (.TE 1), .XL, .XR, .XR, .XL, .XE (.TL), .XL⟩ (v₁) (v₂) (v₃) (c₁) c₂
      ⟨(-v₁ - 1), 0, (-v₂), (v₁ - v₂)⟩ ⟨(-2 * v₁ + v₃ - 2), (-v₁ + v₃ - 1), (-v₂), (v₁ - v₂)⟩ ⟨(-2 * v₁ + v₃ - 2), (-v₁ + v₃ - 1), (-v₁ - v₂ + v₃ - 1), (-v₂ + v₃ - 1)⟩
      ⟨⟨2, 1, [s, ((((3 : K) * (v₃ : K) * c₁ * s * s)) / ((4 : K)))]⟩, ⟨1, 1, [(((-c₁ * s)) / ((2 : K)))]⟩, ⟨1, 0, [(((1 : K)) / (c₂))]⟩, ⟨2, 0, [(((-c₁)) / ((2 : K) * c₂)), ((((18 : K) * (v₁ : K) * c₁ * c₁ * s - (9 : K) * (v₂ : K) * c₁ * c₁ * s - (9 : K) * (v₃ : K) * c₁ * c₁ * s + (2 : K) * (v₃ : K) * c₁ * c₁ + (9 : K) * c₁ * c₁ * s)) / ((48 : K) * c₂))]⟩⟩
      ⟨⟨2, 2, [(-(1 : K)), (((-(v₃ : K) * c₁)) / ((2 : K)))]⟩, ⟨1, 2, [((c₁) / ((2 : K)))]⟩, ⟨1, 0, [(((1 : K)) / (c₂))]⟩, ⟨2, 0, [(((-c₁)) / ((2 : K) * c₂)), ((((2 : K) * (v₁ : K) * c₁ * c₁ - (3 : K) * (v₂ : K) * c₁ * c₁ + (v₃ : K) * c₁ * c₁ - c₁ * c₁)) / ((24 : K) * c₂))]⟩⟩
      ⟨⟨2, 2, [(-(6 : K)), (-(4 : K) * (v₃ : K) * c₁)]⟩, ⟨2, 2, [((6 : K) * c₁), (-(4 : K) * (v₁ : K) * c₁ * c₁ + (4 : K) * (v₃ : K) * c₁ * c₁ - (4 : K) * c₁ * c₁)]⟩, ⟨2, 1, [(((-(3 : K))) / (c₂)), (((-(2 : K) * (v₃ : K) * c₁ + (2 : K) * c₁)) / (c₂))]⟩, ⟨2, 1, [((((3 : K) * c₁)) / (c₂)), (((-(2 : K) * (v₁ : K) * c₁ * c₁ + (2 : K) * (v₃ : K) * c₁ * c₁ - (2 : K) * c₁ * c₁)) / (c₂))]⟩⟩
      ⟨(-3 * v₁ + 2 * v₃ - 3), (-2 * v₁ + 2 * v₃ - 2), (-2 * v₁ - v₂ + 2 * v₃ - 2), (-v₁ - v₂ + 2 * v₃ - 2)⟩ ⟨(-v₃), (v₁ + v₂ - v₃ + 2), (-v₁ - 2 * v₂ + v₃ - 2), (-v₂ + v₃ - 1)⟩ ⟨(-v₃), (v₁ - v₃ + 1), (-v₂), (v₁ - v₂)⟩
      ⟨⟨2, 1, [(((-c₁ * s)) / ((2 : K) * c₂)), ((((18 : K) * (v₁ : K) * c₁ * c₁ * s * s - (9 : K) * (v₂ : K) * c₁ * c₁ * s * s - (27 : K) * (v₃ : K) * c₁ * c₁ * s * s + (2 : K) * (v₃ : K) * c₁ * c₁ * s + (9 : K) * c₁ * c₁ * s * s)) / ((48 : K) * c₂))]⟩,
       ⟨2, 2, [((c₁) / ((2 : K) * c₂)), (((-(2 : K) * (v₁ : K) * c₁ * c₁ + (3 : K) * (v₂ : K) * c₁ * c₁ + (5 : K) * (v₃ : K) * c₁ * c₁ + c₁ * c₁)) / ((24 : K) * c₂))]⟩,
       ⟨1, 3, [(((-(18 : K) * c₁)) / (c₂))]⟩,
       ⟨1, 3, [(-s)]⟩,
       ⟨1, 2, [(((-(6 : K))) / (c₂))]⟩,
       ⟨1, 2, [((((3 : K) * c₁ * s)) / (c₂ * c₂))]⟩,
       ⟨2, 1, [((((3 : K) * c₁)) / ((2 : K) * c₂ * c₂)), (((-(18 : K) * (v₁ : K) * c₁ * c₁ * s + (9 : K) * (v₂ : K) * c₁ * c₁ * s + (9 : K) * (v₃ : K) * c₁ * c₁ * s + (14 : K) * (v₃ : K) * c₁ * c₁ - (33 : K) * c₁ * c₁ * s - (16 : K) * c₁ * c₁)) / ((16 : K) * c₂ * c₂))]⟩,
       ⟨2, 1, [(((-(3 : K) * c₁ * c₁)) / ((2 : K) * c₂ * c₂)), ((((10 : K) * (v₁ : K) * c₁ * c₁ * c₁ - (3 : K) * (v₂ : K) * c₁ * c₁ * c₁ - (7 : K) * (v₃ : K) * c₁ * c₁ * c₁ + (7 : K) * c₁ * c₁ * c₁)) / ((8 : K) * c₂ * c₂))]⟩,
       ⟨2, 5, [(((-(3 : K) * c₁ * s)) / (c₂)), ((((18 : K) * (v₁ : K) * c₁ * c₁ * s * s - (9 : K) * (v₂ : K) * c₁ * c₁ * s * s - (27 : K) * (v₃ : K) * c₁ * c₁ * s * s - (26 : K) * (v₃ : K) * c₁ * c₁ * s + (9 : K) * c₁ * c₁ * s * s)) / ((8 : K) * c₂))]⟩,
       ⟨1, 3, [(((-(9 : K) * c₁ * c₁ * c₁)) / ((2 : K) * c₂ * c₂ * c₂))]⟩,
       ⟨1, 4, [(((-(3 : K) * c₁ * c₁ * c₁ * s)) / ((4 : K) * c₂ * c₂))]⟩,
       ⟨2, 5, [((((3 : K) * c₁ * c₁ * s)) / (c₂)), (((-(10 : K) * (v₁ : K) * c₁ * c₁ * c₁ * s + (3 : K) * (v₂ : K) * c₁ * c₁ * c₁ * s + (9 : K) * (v₃ : K) * c₁ * c₁ * c₁ * s * s + (13 : K) * (v₃ : K) * c₁ * c₁ * c₁ * s - (7 : K) * c₁ * c₁ * c₁ * s)) / ((4 : K) * c₂))]⟩,
       ⟨1, 4, [(((-(3 : K) * c₁ * c₁)) / ((2 : K) * c₂))]⟩,
       ⟨1, 6, [((((9 : K) * c₁ * c₁ * c₁ * s)) / ((2 : K) * c₂ * c₂ * c₂))]⟩,
       ⟨1, 3, [(((c₁ * s)) / ((2 : K)))]⟩,
       ⟨1, 2, [((((3 : K) * c₁)) / (c₂))]⟩,
       ⟨1, -2, [(((c₂ * c₂)) / ((3 : K) * c₁ * s))]⟩,
       ⟨2, 0, [(-c₁), (((-(18 : K) * (v₁ : K) * c₁ * c₁ * s + (20 : K) * (v₁ : K) * c₁ * c₁ + (9 : K) * (v₂ : K) * c₁ * c₁ * s - (6 : K) * (v₂ : K) * c₁ * c₁ + (9 : K) * (v₃ : K) * c₁ * c₁ * s - (9 : K) * c₁ * c₁ * s + (14 : K) * c₁ * c₁)) / ((24 : K)))]⟩,
       ⟨1, 0, [(1 : K)]⟩,
       ⟨1, 0, [(1 : K)]⟩,
       ⟨2, 0, [(1 : K), (((-(3 : K) * c₁ * s - (2 : K) * c₁)) / ((3 : K)))]⟩,
       ⟨1, 0, [c₁]⟩,
       ⟨1, 0, [c₂]⟩,
       ⟨1, 0, [(1 : K)]⟩,
       ⟨1, 0, [c₁]⟩,
       ⟨1, 0, [c₂]⟩,
       ⟨1, 0, [(1 : K)]⟩,
       ⟨2, 0, [c₁, (((-(3 : K) * (v₁ : K) * c₁ * c₁ * s - (2 : K) * (v₁ : K) * c₁ * c₁)) / ((3 : K)))]⟩,
       ⟨1, 0, [c₂]⟩,
       ⟨1, 0, [(1 : K)]⟩,
       ⟨1, 2, [(((-(6 : K) * c₁)) / (c₂))]⟩,
       ⟨1, 2, [(-(6 : K))]⟩,
       ⟨1, 4, [((((18 : K) * c₁)) / (c₂))]⟩,
       ⟨1, 2, [((((3 : K) * c₁ * c₁ * s)) / (c₂ * c₂))]⟩,
       ⟨1, 0, [(1 : K)]⟩,
       ⟨1, 1, [(((-(3 : K) * c₁ * c₁)) / ((2 : K) * c₂ * c₂))]⟩,
       ⟨1, 2, [(((-(9 : K) * c₁ * c₁ * c₁)) / ((4 : K) * c₂ * c₂ * c₂))]⟩,
       ⟨1, 2, [(((-(42 : K) * (v₁ : K) * c₁ * c₁ * c₁ * s + (4 : K) * (v₁ : K) * c₁ * c₁ * c₁ + (9 : K) * (v₂ : K) * c₁ * c₁ * c₁ * s - (6 : K) * (v₂ : K) * c₁ * c₁ * c₁ + (9 : K) * (v₃ : K) * c₁ * c₁ * c₁ * s - (33 : K) * c₁ * c₁ * c₁ * s - (2 : K) * c₁ * c₁ * c₁)) / ((16 : K) * c₂ * c₂))]⟩,
       ⟨1, 2, [((((9 : K) * c₁ * c₁ * c₁)) / ((4 : K) * c₂ * c₂ * c₂))]⟩,
       ⟨1, 4, [((((27 : K) * c₁ * c₁ * c₁ * c₁)) / ((2 : K) * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 4, [((((27 : K) * c₁ * c₁ * c₁ * c₁)) / ((2 : K) * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 4, [((((27 : K) * c₁ * c₁ * c₁ * c₁)) / ((4 : K) * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 3, [(((-(9 : K) * c₁ * c₁ * c₁)) / ((2 : K) * c₂ * c₂ * c₂))]⟩,
       ⟨1, 3, [(((-(9 : K) * c₁ * c₁ * c₁)) / ((2 : K) * c₂ * c₂ * c₂))]⟩,
       ⟨1, 0, [(-(1 : K))]⟩,
       ⟨1, 0, [(((-(1 : K))) / ((2 : K)))]⟩,
       ⟨1, -1, [((c₂) / ((3 : K) * c₁))]⟩,
       ⟨1, 0, [(-(1 : K))]⟩,
       ⟨1, 0, [(-(2 : K))]⟩,
       ⟨1, 1, [((((3 : K) * c₁)) / (c₂))]⟩,
       ⟨⟨1, 3, [s]⟩, ⟨1, 3, [(-c₁ * s)]⟩, ⟨1, 2, [(((6 : K)) / (c₂))]⟩, ⟨1, 2, [(((-(6 : K) * c₁)) / (c₂))]⟩⟩,
       ⟨⟨1, 0, [(-(1 : K))]⟩, ⟨1, -1, [(((-c₂)) / (s))]⟩, ⟨1, 2, [((((3 : K) * c₁ * s)) / (c₂ * c₂))]⟩, ⟨1, 1, [((((3 : K) * c₁)) / (c₂))]⟩⟩,
       ⟨⟨1, 0, [(((-(1 : K))) / ((2 : K)))]⟩, ⟨1, 0, [((c₁) / ((2 : K)))]⟩, ⟨1, 0, [(((1 : K)) / ((2 : K) * c₂))]⟩, ⟨1, 0, [(((-c₁)) / ((2 : K) * c₂))]⟩⟩⟩ := by
  dsimp (config := { zeta := true, beta := true, iota := true, proj := true }) only [B1StepStgCond]
  try generalize h__d5 : (((42 : K) * s * (v₁ : K)) - ((9 : K) * s * (v₂ : K)) - ((9 : K) * s * (v₃ : K)) + ((33 : K) * s) - ((4 : K) * (v₁ : K)) + ((6 : K) * (v₂ : K)) + (2 : K)) = d__5 at *
  try generalize h__d4 : (((18 : K) * s * (v₁ : K)) - ((9 : K) * s * (v₂ : K)) - ((27 : K) * s * (v₃ : K)) + ((9 : K) * s) + ((2 : K) * (v₃ : K))) = d__4 at *
  try generalize h__d3 : (((2 : K) * (v₁ : K)) - ((3 : K) * (v₂ : K)) - (1 : K)) = d__3 at *
  try generalize h__d1 : ((v₁ : K) - ((2 : K) * (v₃ : K)) + (1 : K)) = d__1 at *
  refine ⟨⟨by omega, by omega, by omega, by omega, by omega, by omega,
      by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
      by omega, by omega, by omega, by omega⟩,
     ⟨by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero ((by norm_num : (-6 : K) ≠ 0)) (hc2))⟩, by b1_jp,
      (by b1_om), by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero ((by norm_num : (3 : K) ≠ 0)) hc1) (mul_ne_zero (mul_ne_zero ((by norm_num : (2 : K) ≠ 0)) hc2) hc2))⟩, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-3 : K) ≠ 0)) hc1) hc1) (mul_ne_zero ((by norm_num : (2 : K) ≠ 0)) hc2))⟩, by b1_jp,
      (by b1_om), by b1_jp⟩,
     ⟨⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (9 : K) ≠ 0)) hs) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (2 : K) ≠ 0)) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (9 : K) ≠ 0)) hs) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (2 : K) ≠ 0)) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (9 : K) ≠ 0)) hs) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (2 : K) ≠ 0)) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-3 : K) ≠ 0)) hc1) hs) (hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-3 : K) ≠ 0)) hc1) hs) (hc2)), by b1_om, by b1_om, by b1_eq⟩,
      by b1_jp,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-3 : K) ≠ 0)) hc1) hc1) (mul_ne_zero (mul_ne_zero ((by norm_num : (2 : K) ≠ 0)) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩⟩,
     ⟨by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev⟩,
     ⟨by b1_jp, (by b1_om), by b1_jp, by b1_jp,
      by b1_jp, (by b1_om), by b1_jp,
      by b1_jp, by b1_jp, ⟨by b1_om, by b1_om, by b1_om, by b1_zto, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-1 : K) ≠ 0)) hc1) hc1) hc1) hs_nz2) (mul_ne_zero (mul_ne_zero ((by norm_num : (16 : K) ≠ 0)) hc2) hc2))⟩, by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-9 : K) ≠ 0)) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (2 : K) ≠ 0)) hc2) hc2) hc2))⟩, by b1_jp,
      (by b1_om), by b1_jp⟩,
     ⟨⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-27 : K) ≠ 0)) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (2 : K) ≠ 0)) hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-27 : K) ≠ 0)) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (2 : K) ≠ 0)) hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-27 : K) ≠ 0)) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (2 : K) ≠ 0)) hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (by norm_num : (-1 : K) ≠ 0), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero ((by norm_num : (-1 : K) ≠ 0)) ((by norm_num : (2 : K) ≠ 0))), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (hc2) (mul_ne_zero ((by norm_num : (3 : K) ≠ 0)) hc1)), by b1_om, by b1_om, by b1_eq⟩,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp⟩⟩

set_option maxHeartbeats 6000000 in
theorem classB1_c1b_Bm_gt2_s0b_norm {K : Type u} [Field K] [CharZero K]
    {F₀ F₁ F₂ F₃ : RatFunc K} {v₁ v₂ v₃ : ℤ} {c₁ c₂ : K}
    (hc1 : c₁ ≠ 0) (hc2 : c₂ ≠ 0)
    (hF₀ : HasOrdVal F₀ 0 1) (hF₁ : HasOrdVal F₁ v₁ c₁)
    (hF₂ : HasOrdVal F₂ v₂ c₂) (hF₃ : HasOrdVal F₃ v₃ 1)
    (hv2 : v₂ ≤ -2) (hv3 : v₃ ≠ 0) (hlo : -2 * v₂ - 1 < v₃ - v₁) (hd3 : v₁ - 2 * v₃ + 1 ≠ 0) (hacc : 2 * v₁ - 3 * v₂ - 1 ≠ 0) :
    B1NormGoal F₀ F₁ F₂ F₃ := by
  have hv_nz1 : ((v₁ : K) - ((2 : K) * (v₃ : K)) + (1 : K)) ≠ 0 := by
    have heq : ((v₁ : K) - ((2 : K) * (v₃ : K)) + (1 : K)) = (((v₁ - ((2 : ℤ) * v₃) + (1 : ℤ)) : ℤ) : K) := by push_cast; ring
    rw [heq]; exact Int.cast_ne_zero.mpr (by omega)
  have hv_nz2 : (v₃ : K) ≠ 0 := by
    have heq : (v₃ : K) = ((v₃ : ℤ) : K) := rfl
    rw [heq]; exact Int.cast_ne_zero.mpr (by omega)
  have hv_nz3 : (((2 : K) * (v₁ : K)) - ((3 : K) * (v₂ : K)) - (1 : K)) ≠ 0 := by
    have heq : (((2 : K) * (v₁ : K)) - ((3 : K) * (v₂ : K)) - (1 : K)) = (((((2 : ℤ) * v₁) - ((3 : ℤ) * v₂) - (1 : ℤ)) : ℤ) : K) := by push_cast; ring
    rw [heq]; exact Int.cast_ne_zero.mpr (by omega)
  let sP0 : Polynomial K := polyOfList [((2 : K) * (v₃ : K)), (((18 : K) * (v₁ : K)) - ((9 : K) * (v₂ : K)) - ((27 : K) * (v₃ : K)) + (9 : K))]
  let sP1 : Polynomial K := polyOfList [(-((4 : K) * (v₁ : K)) + ((6 : K) * (v₂ : K)) + (2 : K)), (((42 : K) * (v₁ : K)) - ((9 : K) * (v₂ : K)) - ((9 : K) * (v₃ : K)) + (33 : K))]
  obtain ⟨s, hs, hs_all⟩ := exists_ne_zero_eval_ne_zero [sP0, sP1] (by
    intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · exact poly_ne_zero_of_coeff 0 (by rw [polyOfList_coeff]; dsimp [listCoeff, List.getD]; exact (by have h_fac : ((2 : K) * (v₃ : K)) = (2 : K) * (v₃ : K) := (by ring); rw [h_fac]; exact mul_ne_zero ((by norm_num : (2 : K) ≠ 0)) hv_nz2 : ((2 : K) * (v₃ : K)) ≠ 0))
    · exact poly_ne_zero_of_coeff 0 (by rw [polyOfList_coeff]; dsimp [listCoeff, List.getD]; exact (by have h_fac : (-((4 : K) * (v₁ : K)) + ((6 : K) * (v₂ : K)) + (2 : K)) = (-2 : K) * (((2 : K) * (v₁ : K)) - ((3 : K) * (v₂ : K)) - (1 : K)) := (by ring); rw [h_fac]; exact mul_ne_zero ((by norm_num : (-2 : K) ≠ 0)) hv_nz3 : (-((4 : K) * (v₁ : K)) + ((6 : K) * (v₂ : K)) + (2 : K)) ≠ 0))
  )
  have hs_nz1 : (((18 : K) * s * (v₁ : K)) - ((9 : K) * s * (v₂ : K)) - ((27 : K) * s * (v₃ : K)) + ((9 : K) * s) + ((2 : K) * (v₃ : K))) ≠ 0 := by
    have hev := hs_all sP0 (by simp)
    convert hev using 1; simp only [sP0, polyOfList, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_zero]; ring
  have hs_nz2 : (((42 : K) * s * (v₁ : K)) - ((9 : K) * s * (v₂ : K)) - ((9 : K) * s * (v₃ : K)) + ((33 : K) * s) - ((4 : K) * (v₁ : K)) + ((6 : K) * (v₂ : K)) + (2 : K)) ≠ 0 := by
    have hev := hs_all sP1 (by simp)
    convert hev using 1; simp only [sP1, polyOfList, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_zero]; ring
  have hcM0 := c1b_Bm_gt2_s0b_M0_cond v₁ v₂ v₃ hc1 hc2 hs hv2 hv3 hlo hd3 hacc hv_nz1 hv_nz2 hv_nz3 hs_nz1 hs_nz2
  have hM0 := mkB1CurveBlockD_xtK hF₀ hF₁ hF₂ hF₃ 4 (by b1_om) (-v₂) (-v₁ - 1) 1 (by b1_om) 0 1
    (C_k := (((1 : K)) / (c₂))) (A_k := s) (div_ne_zero ((by norm_num : (1 : K) ≠ 0)) (hc2)) hs (.XE (.TE 0)) (.XL) hcM0.1 hcM0.2.1
    (v₁ - v₂) 0 _ _ (by b1_om) (by b1_om) hcM0.2.2.1 hcM0.2.2.2
  have hcM1 := c1b_Bm_gt2_s0b_M1_cond v₁ v₂ v₃ hc1 hc2 hs hv2 hv3 hlo hd3 hacc hv_nz1 hv_nz2 hv_nz3 hs_nz1 hs_nz2
  have hM1 := mkB1CurveBlockD_xtK hF₀ hF₁ hF₂ hF₃ 4 (by b1_om) (-v₂) (-v₁ - 1) 1 (by b1_om) 0 1
    (C_k := (((2 : K)) / (c₂))) (A_k := (1 : K)) (div_ne_zero ((by norm_num : (2 : K) ≠ 0)) (hc2)) (by norm_num : (1 : K) ≠ 0) (.XE (.TE 0)) (.XL) hcM1.1 hcM1.2.1
    (v₁ - v₂) 0 _ _ (by b1_om) (by b1_om) hcM1.2.2.1 hcM1.2.2.2
  have hcM2 := c1b_Bm_gt2_s0b_M2_cond v₁ v₂ v₃ hc1 hc2 hs hv2 hv3 hlo hd3 hacc hv_nz1 hv_nz2 hv_nz3 hs_nz1 hs_nz2
  have hM2 := mkB1CurveBlockD_xtK hF₀ hF₁ hF₂ hF₃ 4 (by b1_om) (-v₂) (-v₁ - 1) 1 (by b1_om) 0 1
    (C_k := (((1 : K)) / (c₂))) (A_k := (2 : K)) (div_ne_zero ((by norm_num : (1 : K) ≠ 0)) (hc2)) (by norm_num : (2 : K) ≠ 0) (.XE (.TE 0)) (.XL) hcM2.1 hcM2.2.1
    (v₁ - v₂) 0 _ _ (by b1_om) (by b1_om) hcM2.2.2.1 hcM2.2.2.2
  have hcM3 := c1b_Bm_gt2_s0b_M3_cond v₁ v₂ v₃ hc1 hc2 hs hv2 hv3 hlo hd3 hacc hv_nz1 hv_nz2 hv_nz3 hs_nz1 hs_nz2
  have hM3 := mkB1CurveBlockD_xtK hF₀ hF₁ hF₂ hF₃ 4 (by b1_om) (-v₂) (-v₁ - 1) 1 (by b1_om) 0 1
    (C_k := (((3 : K)) / (c₂))) (A_k := (1 : K)) (div_ne_zero ((by norm_num : (3 : K) ≠ 0)) (hc2)) (by norm_num : (1 : K) ≠ 0) (.XE (.TE 0)) (.XL) hcM3.1 hcM3.2.1
    (v₁ - v₂) 0 _ _ (by b1_om) (by b1_om) hcM3.2.2.1 hcM3.2.2.2
  have hcM4 := c1b_Bm_gt2_s0b_M4_cond v₁ v₂ v₃ hc1 hc2 hs hv2 hv3 hlo hd3 hacc hv_nz1 hv_nz2 hv_nz3 hs_nz1 hs_nz2
  have hM4 := mkB1CurveBlockD_xtK hF₀ hF₁ hF₂ hF₃ 4 (by b1_om) (-v₂) (-v₁ - 1) 1 (by b1_om) 0 1
    (C_k := (((1 : K)) / (c₂))) (A_k := (3 : K)) (div_ne_zero ((by norm_num : (1 : K) ≠ 0)) (hc2)) (by norm_num : (3 : K) ≠ 0) (.XE (.TE 0)) (.XL) hcM4.1 hcM4.2.1
    (v₁ - v₂) 0 _ _ (by b1_om) (by b1_om) hcM4.2.2.1 hcM4.2.2.2
  have hcM5 := c1b_Bm_gt2_s0b_M5_cond v₁ v₂ v₃ hc1 hc2 hs hv2 hv3 hlo hd3 hacc hv_nz1 hv_nz2 hv_nz3 hs_nz1 hs_nz2
  have hM5 := mkB1CurveBlockD_xtK hF₀ hF₁ hF₂ hF₃ 4 (by b1_om) (-v₂) (-v₁ - 1) 1 (by b1_om) 0 1
    (C_k := (((2 : K)) / (c₂))) (A_k := (3 : K)) (div_ne_zero ((by norm_num : (2 : K) ≠ 0)) (hc2)) (by norm_num : (3 : K) ≠ 0) (.XE (.TE 0)) (.XL) hcM5.1 hcM5.2.1
    (v₁ - v₂) 0 _ _ (by b1_om) (by b1_om) hcM5.2.2.1 hcM5.2.2.2
  have hL0 := b1_step_ord_xt_staged hF₀ hF₁ hF₂ hF₃ hM0.2.2 hM1.2.2 hM2.2.2 _ _ _ _ _ (c1b_Bm_gt2_s0b_L0_cond v₁ v₂ v₃ hc1 hc2 hs hv2 hv3 hlo hd3 hacc hv_nz1 hv_nz2 hv_nz3 hs_nz1 hs_nz2)
  have hL1 := b1_step_ord_xt_staged hF₀ hF₁ hF₂ hF₃ hL0.2.1 hM3.2.2 hM4.2.2 _ _ _ _ _ (c1b_Bm_gt2_s0b_L1_cond v₁ v₂ v₃ hc1 hc2 hs hv2 hv3 hlo hd3 hacc hv_nz1 hv_nz2 hv_nz3 hs_nz1 hs_nz2)
  have hL2 := b1_step_ord_xt_staged hF₀ hF₁ hF₂ hF₃ hL0.2.2.1 hL1.2.2.1 hM5.2.2 _ _ _ _ _ (c1b_Bm_gt2_s0b_L2_cond v₁ v₂ v₃ hc1 hc2 hs hv2 hv3 hlo hd3 hacc hv_nz1 hv_nz2 hv_nz3 hs_nz1 hs_nz2)
  have hL3 := b1_step_ord_xt_staged hF₀ hF₁ hF₂ hF₃ hL0.2.2.2 hL1.2.2.2 hL2.2.2.2 _ _ _ _ _ (c1b_Bm_gt2_s0b_L3_cond v₁ v₂ v₃ hc1 hc2 hs hv2 hv3 hlo hd3 hacc hv_nz1 hv_nz2 hv_nz3 hs_nz1 hs_nz2)
  have hR0 := b1_step_ord_xt_staged hF₀ hF₁ hF₂ hF₃ hM2.2.2 hM4.2.2 hM5.2.2 _ _ _ _ _ (c1b_Bm_gt2_s0b_R0_cond v₁ v₂ v₃ hc1 hc2 hs hv2 hv3 hlo hd3 hacc hv_nz1 hv_nz2 hv_nz3 hs_nz1 hs_nz2)
  have hR1 := b1_step_ord_xt_staged hF₀ hF₁ hF₂ hF₃ hM1.2.2 hM3.2.2 hR0.2.2.2 _ _ _ _ _ (c1b_Bm_gt2_s0b_R1_cond v₁ v₂ v₃ hc1 hc2 hs hv2 hv3 hlo hd3 hacc hv_nz1 hv_nz2 hv_nz3 hs_nz1 hs_nz2)
  have hR2 := b1_step_ord_xt_staged hF₀ hF₁ hF₂ hF₃ hM0.2.2 hR1.2.2.1 hR0.2.2.1 _ _ _ _ _ (c1b_Bm_gt2_s0b_R2_cond v₁ v₂ v₃ hc1 hc2 hs hv2 hv3 hlo hd3 hacc hv_nz1 hv_nz2 hv_nz3 hs_nz1 hs_nz2)
  have hR3 := b1_step_ord_xt_staged hF₀ hF₁ hF₂ hF₃ hR2.2.1 hR1.2.1 hR0.2.1 _ _ _ _ _ (c1b_Bm_gt2_s0b_R3_cond v₁ v₂ v₃ hc1 hc2 hs hv2 hv3 hlo hd3 hacc hv_nz1 hv_nz2 hv_nz3 hs_nz1 hs_nz2)
  refine finish_xt_chamber ⟨hM0.1, hM0.2.1⟩ ⟨hM1.1, hM1.2.1⟩ ⟨hM2.1, hM2.2.1⟩
    ⟨hM3.1, hM3.2.1⟩ ⟨hM4.1, hM4.2.1⟩ ⟨hM5.1, hM5.2.1⟩
    hL0.1 hL1.1 hL2.1 hL3.1 hR0.1 hR1.1 hR2.1 hR3.1 1 0 1 ?_
  simp only [leftPath, rightPath, step₁₂₃, step₁₂₄, step₁₃₄, step₂₃₄, onTriple, readTriple,
    Function.update_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Fin.isValue, Fin.reduceEq, ↓reduceIte]
  exact pgl2_of_ord_neK hL2.2.1 hR3.2.2.1 0 1 (by dsimp; omega)

set_option linter.unusedVariables false in
private theorem c1b_Bm_gt2_s1b_M0_cond {K : Type u} [Field K] [CharZero K]
    (v₁ v₂ v₃ : ℤ) {c₁ c₂ s : K}
    (hc1 : c₁ ≠ 0) (hc2 : c₂ ≠ 0) (hs : s ≠ 0)
    (hv2 : v₂ ≤ -2)
    (hv3 : v₃ ≠ 0)
    (hlo : -2 * v₂ - 1 < v₃ - v₁)
    (hd3 : v₁ - 2 * v₃ + 1 ≠ 0)
    (hv1ne : v₁ ≠ -1)
    (hv_nz1 : ((v₁ : K) - ((2 : K) * (v₃ : K)) + (1 : K)) ≠ 0)
    (hv_nz2 : (v₃ : K) ≠ 0)
    (hv_nz3 : ((v₁ : K) + (1 : K)) ≠ 0)
    (hs_nz1 : (((18 : K) * s * (v₁ : K)) - ((9 : K) * s * (v₂ : K)) - ((33 : K) * s * (v₃ : K)) + ((9 : K) * s) + ((8 : K) * (v₃ : K))) ≠ 0)
    (hs_nz2 : (((3 : K) * s) - (4 : K)) ≠ 0)
    (hs_nz3 : (((6 : K) * s * (v₁ : K)) - ((3 : K) * s * (v₂ : K)) - ((9 : K) * s * (v₃ : K)) + ((3 : K) * s) + ((32 : K) * (v₁ : K)) + (32 : K)) ≠ 0) :
    XTCondQ (.XE (.TE 0)) 0 ((v₂) * 1 + (-v₂)) ⟨4, 0, [1]⟩ ⟨4, 0, [c₂ * ((((1 : K)) / (c₂)))]⟩ ∧
    XTCondQ (.XL) (match (.XE (.TE 0) : XTMode) with | .XL => 0 | .XR => (v₂) * 1 + (-v₂) | .XE _ => 0) ((v₃) * 1 + (-v₁ - 1))
      (xtAddJ (.XE (.TE 0)) ⟨4, 0, [1]⟩ ⟨4, 0, [c₂ * ((((1 : K)) / (c₂)))]⟩) ⟨4, 1, [(1 : K)]⟩ ∧
    JPDivOK ⟨4, 0, [-((c₁) * ((((1 : K)) / (c₂))))]⟩ (xtAddJ (.XL) (xtAddJ (.XE (.TE 0)) ⟨4, 0, [1]⟩ ⟨4, 0, [c₂ * ((((1 : K)) / (c₂)))]⟩) ⟨4, 1, [(1 : K)]⟩) ⟨2, 0, [(((-c₁)) / ((2 : K) * c₂))]⟩ ∧
    JPDivOK (jpMul ⟨4, 1, [(1 : K)]⟩ ⟨2, 0, [(((-c₁)) / ((2 : K) * c₂))]⟩) ⟨4, 0, [(((1 : K)) / (c₂))]⟩ ⟨2, 1, [(((-c₁)) / ((2 : K)))]⟩ := by
  try generalize h__d6 : (((6 : K) * s * (v₁ : K)) - ((3 : K) * s * (v₂ : K)) - ((9 : K) * s * (v₃ : K)) + ((3 : K) * s) + ((32 : K) * (v₁ : K)) + (32 : K)) = d__6 at *
  try generalize h__d4 : (((18 : K) * s * (v₁ : K)) - ((9 : K) * s * (v₂ : K)) - ((33 : K) * s * (v₃ : K)) + ((9 : K) * s) + ((8 : K) * (v₃ : K))) = d__4 at *
  try generalize h__d1 : ((v₁ : K) - ((2 : K) * (v₃ : K)) + (1 : K)) = d__1 at *
  try generalize h__d5 : (((3 : K) * s) - (4 : K)) = d__5 at *
  try generalize h__d3 : ((v₁ : K) + (1 : K)) = d__3 at *
  refine ⟨⟨by b1_om, by b1_om, by b1_om, by b1_zto, by b1_nz_goal (by norm_num : (2 : K) ≠ 0)⟩, (by b1_om),
    ⟨by b1_om, by b1_nz_goal (by norm_num : (2 : K) ≠ 0), by b1_om, by b1_om, by b1_eq⟩,
    ⟨by b1_om, by b1_nz_goal (div_ne_zero ((by norm_num : (1 : K) ≠ 0)) (hc2)), by b1_om, by b1_om, by b1_eq⟩⟩

set_option linter.unusedVariables false in
private theorem c1b_Bm_gt2_s1b_M1_cond {K : Type u} [Field K] [CharZero K]
    (v₁ v₂ v₃ : ℤ) {c₁ c₂ s : K}
    (hc1 : c₁ ≠ 0) (hc2 : c₂ ≠ 0) (hs : s ≠ 0)
    (hv2 : v₂ ≤ -2)
    (hv3 : v₃ ≠ 0)
    (hlo : -2 * v₂ - 1 < v₃ - v₁)
    (hd3 : v₁ - 2 * v₃ + 1 ≠ 0)
    (hv1ne : v₁ ≠ -1)
    (hv_nz1 : ((v₁ : K) - ((2 : K) * (v₃ : K)) + (1 : K)) ≠ 0)
    (hv_nz2 : (v₃ : K) ≠ 0)
    (hv_nz3 : ((v₁ : K) + (1 : K)) ≠ 0)
    (hs_nz1 : (((18 : K) * s * (v₁ : K)) - ((9 : K) * s * (v₂ : K)) - ((33 : K) * s * (v₃ : K)) + ((9 : K) * s) + ((8 : K) * (v₃ : K))) ≠ 0)
    (hs_nz2 : (((3 : K) * s) - (4 : K)) ≠ 0)
    (hs_nz3 : (((6 : K) * s * (v₁ : K)) - ((3 : K) * s * (v₂ : K)) - ((9 : K) * s * (v₃ : K)) + ((3 : K) * s) + ((32 : K) * (v₁ : K)) + (32 : K)) ≠ 0) :
    XTCondQ (.XE (.TE 0)) 0 ((v₂) * 1 + (-v₂)) ⟨4, 0, [1]⟩ ⟨4, 0, [c₂ * ((((2 : K)) / (c₂)))]⟩ ∧
    XTCondQ (.XL) (match (.XE (.TE 0) : XTMode) with | .XL => 0 | .XR => (v₂) * 1 + (-v₂) | .XE _ => 0) ((v₃) * 1 + (-v₁ - 1))
      (xtAddJ (.XE (.TE 0)) ⟨4, 0, [1]⟩ ⟨4, 0, [c₂ * ((((2 : K)) / (c₂)))]⟩) ⟨4, 1, [s]⟩ ∧
    JPDivOK ⟨4, 0, [-((c₁) * ((((2 : K)) / (c₂))))]⟩ (xtAddJ (.XL) (xtAddJ (.XE (.TE 0)) ⟨4, 0, [1]⟩ ⟨4, 0, [c₂ * ((((2 : K)) / (c₂)))]⟩) ⟨4, 1, [s]⟩) ⟨2, 0, [(((-(2 : K) * c₁)) / ((3 : K) * c₂))]⟩ ∧
    JPDivOK (jpMul ⟨4, 1, [s]⟩ ⟨2, 0, [(((-(2 : K) * c₁)) / ((3 : K) * c₂))]⟩) ⟨4, 0, [(((2 : K)) / (c₂))]⟩ ⟨2, 1, [(((-c₁ * s)) / ((3 : K)))]⟩ := by
  try generalize h__d6 : (((6 : K) * s * (v₁ : K)) - ((3 : K) * s * (v₂ : K)) - ((9 : K) * s * (v₃ : K)) + ((3 : K) * s) + ((32 : K) * (v₁ : K)) + (32 : K)) = d__6 at *
  try generalize h__d4 : (((18 : K) * s * (v₁ : K)) - ((9 : K) * s * (v₂ : K)) - ((33 : K) * s * (v₃ : K)) + ((9 : K) * s) + ((8 : K) * (v₃ : K))) = d__4 at *
  try generalize h__d1 : ((v₁ : K) - ((2 : K) * (v₃ : K)) + (1 : K)) = d__1 at *
  try generalize h__d5 : (((3 : K) * s) - (4 : K)) = d__5 at *
  try generalize h__d3 : ((v₁ : K) + (1 : K)) = d__3 at *
  refine ⟨⟨by b1_om, by b1_om, by b1_om, by b1_zto, by b1_nz_goal (by norm_num : (3 : K) ≠ 0)⟩, (by b1_om),
    ⟨by b1_om, by b1_nz_goal (by norm_num : (3 : K) ≠ 0), by b1_om, by b1_om, by b1_eq⟩,
    ⟨by b1_om, by b1_nz_goal (div_ne_zero ((by norm_num : (2 : K) ≠ 0)) (hc2)), by b1_om, by b1_om, by b1_eq⟩⟩

set_option linter.unusedVariables false in
private theorem c1b_Bm_gt2_s1b_M2_cond {K : Type u} [Field K] [CharZero K]
    (v₁ v₂ v₃ : ℤ) {c₁ c₂ s : K}
    (hc1 : c₁ ≠ 0) (hc2 : c₂ ≠ 0) (hs : s ≠ 0)
    (hv2 : v₂ ≤ -2)
    (hv3 : v₃ ≠ 0)
    (hlo : -2 * v₂ - 1 < v₃ - v₁)
    (hd3 : v₁ - 2 * v₃ + 1 ≠ 0)
    (hv1ne : v₁ ≠ -1)
    (hv_nz1 : ((v₁ : K) - ((2 : K) * (v₃ : K)) + (1 : K)) ≠ 0)
    (hv_nz2 : (v₃ : K) ≠ 0)
    (hv_nz3 : ((v₁ : K) + (1 : K)) ≠ 0)
    (hs_nz1 : (((18 : K) * s * (v₁ : K)) - ((9 : K) * s * (v₂ : K)) - ((33 : K) * s * (v₃ : K)) + ((9 : K) * s) + ((8 : K) * (v₃ : K))) ≠ 0)
    (hs_nz2 : (((3 : K) * s) - (4 : K)) ≠ 0)
    (hs_nz3 : (((6 : K) * s * (v₁ : K)) - ((3 : K) * s * (v₂ : K)) - ((9 : K) * s * (v₃ : K)) + ((3 : K) * s) + ((32 : K) * (v₁ : K)) + (32 : K)) ≠ 0) :
    XTCondQ (.XE (.TE 0)) 0 ((v₂) * 1 + (-v₂)) ⟨4, 0, [1]⟩ ⟨4, 0, [c₂ * ((((1 : K)) / (c₂)))]⟩ ∧
    XTCondQ (.XL) (match (.XE (.TE 0) : XTMode) with | .XL => 0 | .XR => (v₂) * 1 + (-v₂) | .XE _ => 0) ((v₃) * 1 + (-v₁ - 1))
      (xtAddJ (.XE (.TE 0)) ⟨4, 0, [1]⟩ ⟨4, 0, [c₂ * ((((1 : K)) / (c₂)))]⟩) ⟨4, 1, [(2 : K)]⟩ ∧
    JPDivOK ⟨4, 0, [-((c₁) * ((((1 : K)) / (c₂))))]⟩ (xtAddJ (.XL) (xtAddJ (.XE (.TE 0)) ⟨4, 0, [1]⟩ ⟨4, 0, [c₂ * ((((1 : K)) / (c₂)))]⟩) ⟨4, 1, [(2 : K)]⟩) ⟨2, 0, [(((-c₁)) / ((2 : K) * c₂))]⟩ ∧
    JPDivOK (jpMul ⟨4, 1, [(2 : K)]⟩ ⟨2, 0, [(((-c₁)) / ((2 : K) * c₂))]⟩) ⟨4, 0, [(((1 : K)) / (c₂))]⟩ ⟨2, 1, [(-c₁)]⟩ := by
  try generalize h__d6 : (((6 : K) * s * (v₁ : K)) - ((3 : K) * s * (v₂ : K)) - ((9 : K) * s * (v₃ : K)) + ((3 : K) * s) + ((32 : K) * (v₁ : K)) + (32 : K)) = d__6 at *
  try generalize h__d4 : (((18 : K) * s * (v₁ : K)) - ((9 : K) * s * (v₂ : K)) - ((33 : K) * s * (v₃ : K)) + ((9 : K) * s) + ((8 : K) * (v₃ : K))) = d__4 at *
  try generalize h__d1 : ((v₁ : K) - ((2 : K) * (v₃ : K)) + (1 : K)) = d__1 at *
  try generalize h__d5 : (((3 : K) * s) - (4 : K)) = d__5 at *
  try generalize h__d3 : ((v₁ : K) + (1 : K)) = d__3 at *
  refine ⟨⟨by b1_om, by b1_om, by b1_om, by b1_zto, by b1_nz_goal (by norm_num : (2 : K) ≠ 0)⟩, (by b1_om),
    ⟨by b1_om, by b1_nz_goal (by norm_num : (2 : K) ≠ 0), by b1_om, by b1_om, by b1_eq⟩,
    ⟨by b1_om, by b1_nz_goal (div_ne_zero ((by norm_num : (1 : K) ≠ 0)) (hc2)), by b1_om, by b1_om, by b1_eq⟩⟩

set_option linter.unusedVariables false in
private theorem c1b_Bm_gt2_s1b_M3_cond {K : Type u} [Field K] [CharZero K]
    (v₁ v₂ v₃ : ℤ) {c₁ c₂ s : K}
    (hc1 : c₁ ≠ 0) (hc2 : c₂ ≠ 0) (hs : s ≠ 0)
    (hv2 : v₂ ≤ -2)
    (hv3 : v₃ ≠ 0)
    (hlo : -2 * v₂ - 1 < v₃ - v₁)
    (hd3 : v₁ - 2 * v₃ + 1 ≠ 0)
    (hv1ne : v₁ ≠ -1)
    (hv_nz1 : ((v₁ : K) - ((2 : K) * (v₃ : K)) + (1 : K)) ≠ 0)
    (hv_nz2 : (v₃ : K) ≠ 0)
    (hv_nz3 : ((v₁ : K) + (1 : K)) ≠ 0)
    (hs_nz1 : (((18 : K) * s * (v₁ : K)) - ((9 : K) * s * (v₂ : K)) - ((33 : K) * s * (v₃ : K)) + ((9 : K) * s) + ((8 : K) * (v₃ : K))) ≠ 0)
    (hs_nz2 : (((3 : K) * s) - (4 : K)) ≠ 0)
    (hs_nz3 : (((6 : K) * s * (v₁ : K)) - ((3 : K) * s * (v₂ : K)) - ((9 : K) * s * (v₃ : K)) + ((3 : K) * s) + ((32 : K) * (v₁ : K)) + (32 : K)) ≠ 0) :
    XTCondQ (.XE (.TE 0)) 0 ((v₂) * 1 + (-v₂)) ⟨4, 0, [1]⟩ ⟨4, 0, [c₂ * ((((3 : K)) / (c₂)))]⟩ ∧
    XTCondQ (.XL) (match (.XE (.TE 0) : XTMode) with | .XL => 0 | .XR => (v₂) * 1 + (-v₂) | .XE _ => 0) ((v₃) * 1 + (-v₁ - 1))
      (xtAddJ (.XE (.TE 0)) ⟨4, 0, [1]⟩ ⟨4, 0, [c₂ * ((((3 : K)) / (c₂)))]⟩) ⟨4, 1, [(1 : K)]⟩ ∧
    JPDivOK ⟨4, 0, [-((c₁) * ((((3 : K)) / (c₂))))]⟩ (xtAddJ (.XL) (xtAddJ (.XE (.TE 0)) ⟨4, 0, [1]⟩ ⟨4, 0, [c₂ * ((((3 : K)) / (c₂)))]⟩) ⟨4, 1, [(1 : K)]⟩) ⟨2, 0, [(((-(3 : K) * c₁)) / ((4 : K) * c₂))]⟩ ∧
    JPDivOK (jpMul ⟨4, 1, [(1 : K)]⟩ ⟨2, 0, [(((-(3 : K) * c₁)) / ((4 : K) * c₂))]⟩) ⟨4, 0, [(((3 : K)) / (c₂))]⟩ ⟨2, 1, [(((-c₁)) / ((4 : K)))]⟩ := by
  try generalize h__d6 : (((6 : K) * s * (v₁ : K)) - ((3 : K) * s * (v₂ : K)) - ((9 : K) * s * (v₃ : K)) + ((3 : K) * s) + ((32 : K) * (v₁ : K)) + (32 : K)) = d__6 at *
  try generalize h__d4 : (((18 : K) * s * (v₁ : K)) - ((9 : K) * s * (v₂ : K)) - ((33 : K) * s * (v₃ : K)) + ((9 : K) * s) + ((8 : K) * (v₃ : K))) = d__4 at *
  try generalize h__d1 : ((v₁ : K) - ((2 : K) * (v₃ : K)) + (1 : K)) = d__1 at *
  try generalize h__d5 : (((3 : K) * s) - (4 : K)) = d__5 at *
  try generalize h__d3 : ((v₁ : K) + (1 : K)) = d__3 at *
  refine ⟨⟨by b1_om, by b1_om, by b1_om, by b1_zto, by b1_nz_goal (by norm_num : (4 : K) ≠ 0)⟩, (by b1_om),
    ⟨by b1_om, by b1_nz_goal (by norm_num : (4 : K) ≠ 0), by b1_om, by b1_om, by b1_eq⟩,
    ⟨by b1_om, by b1_nz_goal (div_ne_zero ((by norm_num : (3 : K) ≠ 0)) (hc2)), by b1_om, by b1_om, by b1_eq⟩⟩

set_option linter.unusedVariables false in
private theorem c1b_Bm_gt2_s1b_M4_cond {K : Type u} [Field K] [CharZero K]
    (v₁ v₂ v₃ : ℤ) {c₁ c₂ s : K}
    (hc1 : c₁ ≠ 0) (hc2 : c₂ ≠ 0) (hs : s ≠ 0)
    (hv2 : v₂ ≤ -2)
    (hv3 : v₃ ≠ 0)
    (hlo : -2 * v₂ - 1 < v₃ - v₁)
    (hd3 : v₁ - 2 * v₃ + 1 ≠ 0)
    (hv1ne : v₁ ≠ -1)
    (hv_nz1 : ((v₁ : K) - ((2 : K) * (v₃ : K)) + (1 : K)) ≠ 0)
    (hv_nz2 : (v₃ : K) ≠ 0)
    (hv_nz3 : ((v₁ : K) + (1 : K)) ≠ 0)
    (hs_nz1 : (((18 : K) * s * (v₁ : K)) - ((9 : K) * s * (v₂ : K)) - ((33 : K) * s * (v₃ : K)) + ((9 : K) * s) + ((8 : K) * (v₃ : K))) ≠ 0)
    (hs_nz2 : (((3 : K) * s) - (4 : K)) ≠ 0)
    (hs_nz3 : (((6 : K) * s * (v₁ : K)) - ((3 : K) * s * (v₂ : K)) - ((9 : K) * s * (v₃ : K)) + ((3 : K) * s) + ((32 : K) * (v₁ : K)) + (32 : K)) ≠ 0) :
    XTCondQ (.XE (.TE 0)) 0 ((v₂) * 1 + (-v₂)) ⟨4, 0, [1]⟩ ⟨4, 0, [c₂ * ((((1 : K)) / (c₂)))]⟩ ∧
    XTCondQ (.XL) (match (.XE (.TE 0) : XTMode) with | .XL => 0 | .XR => (v₂) * 1 + (-v₂) | .XE _ => 0) ((v₃) * 1 + (-v₁ - 1))
      (xtAddJ (.XE (.TE 0)) ⟨4, 0, [1]⟩ ⟨4, 0, [c₂ * ((((1 : K)) / (c₂)))]⟩) ⟨4, 1, [(3 : K)]⟩ ∧
    JPDivOK ⟨4, 0, [-((c₁) * ((((1 : K)) / (c₂))))]⟩ (xtAddJ (.XL) (xtAddJ (.XE (.TE 0)) ⟨4, 0, [1]⟩ ⟨4, 0, [c₂ * ((((1 : K)) / (c₂)))]⟩) ⟨4, 1, [(3 : K)]⟩) ⟨2, 0, [(((-c₁)) / ((2 : K) * c₂))]⟩ ∧
    JPDivOK (jpMul ⟨4, 1, [(3 : K)]⟩ ⟨2, 0, [(((-c₁)) / ((2 : K) * c₂))]⟩) ⟨4, 0, [(((1 : K)) / (c₂))]⟩ ⟨2, 1, [(((-(3 : K) * c₁)) / ((2 : K)))]⟩ := by
  try generalize h__d6 : (((6 : K) * s * (v₁ : K)) - ((3 : K) * s * (v₂ : K)) - ((9 : K) * s * (v₃ : K)) + ((3 : K) * s) + ((32 : K) * (v₁ : K)) + (32 : K)) = d__6 at *
  try generalize h__d4 : (((18 : K) * s * (v₁ : K)) - ((9 : K) * s * (v₂ : K)) - ((33 : K) * s * (v₃ : K)) + ((9 : K) * s) + ((8 : K) * (v₃ : K))) = d__4 at *
  try generalize h__d1 : ((v₁ : K) - ((2 : K) * (v₃ : K)) + (1 : K)) = d__1 at *
  try generalize h__d5 : (((3 : K) * s) - (4 : K)) = d__5 at *
  try generalize h__d3 : ((v₁ : K) + (1 : K)) = d__3 at *
  refine ⟨⟨by b1_om, by b1_om, by b1_om, by b1_zto, by b1_nz_goal (by norm_num : (2 : K) ≠ 0)⟩, (by b1_om),
    ⟨by b1_om, by b1_nz_goal (by norm_num : (2 : K) ≠ 0), by b1_om, by b1_om, by b1_eq⟩,
    ⟨by b1_om, by b1_nz_goal (div_ne_zero ((by norm_num : (1 : K) ≠ 0)) (hc2)), by b1_om, by b1_om, by b1_eq⟩⟩

set_option linter.unusedVariables false in
private theorem c1b_Bm_gt2_s1b_M5_cond {K : Type u} [Field K] [CharZero K]
    (v₁ v₂ v₃ : ℤ) {c₁ c₂ s : K}
    (hc1 : c₁ ≠ 0) (hc2 : c₂ ≠ 0) (hs : s ≠ 0)
    (hv2 : v₂ ≤ -2)
    (hv3 : v₃ ≠ 0)
    (hlo : -2 * v₂ - 1 < v₃ - v₁)
    (hd3 : v₁ - 2 * v₃ + 1 ≠ 0)
    (hv1ne : v₁ ≠ -1)
    (hv_nz1 : ((v₁ : K) - ((2 : K) * (v₃ : K)) + (1 : K)) ≠ 0)
    (hv_nz2 : (v₃ : K) ≠ 0)
    (hv_nz3 : ((v₁ : K) + (1 : K)) ≠ 0)
    (hs_nz1 : (((18 : K) * s * (v₁ : K)) - ((9 : K) * s * (v₂ : K)) - ((33 : K) * s * (v₃ : K)) + ((9 : K) * s) + ((8 : K) * (v₃ : K))) ≠ 0)
    (hs_nz2 : (((3 : K) * s) - (4 : K)) ≠ 0)
    (hs_nz3 : (((6 : K) * s * (v₁ : K)) - ((3 : K) * s * (v₂ : K)) - ((9 : K) * s * (v₃ : K)) + ((3 : K) * s) + ((32 : K) * (v₁ : K)) + (32 : K)) ≠ 0) :
    XTCondQ (.XE (.TE 0)) 0 ((v₂) * 1 + (-v₂)) ⟨4, 0, [1]⟩ ⟨4, 0, [c₂ * ((((2 : K)) / (c₂)))]⟩ ∧
    XTCondQ (.XL) (match (.XE (.TE 0) : XTMode) with | .XL => 0 | .XR => (v₂) * 1 + (-v₂) | .XE _ => 0) ((v₃) * 1 + (-v₁ - 1))
      (xtAddJ (.XE (.TE 0)) ⟨4, 0, [1]⟩ ⟨4, 0, [c₂ * ((((2 : K)) / (c₂)))]⟩) ⟨4, 1, [(3 : K)]⟩ ∧
    JPDivOK ⟨4, 0, [-((c₁) * ((((2 : K)) / (c₂))))]⟩ (xtAddJ (.XL) (xtAddJ (.XE (.TE 0)) ⟨4, 0, [1]⟩ ⟨4, 0, [c₂ * ((((2 : K)) / (c₂)))]⟩) ⟨4, 1, [(3 : K)]⟩) ⟨2, 0, [(((-(2 : K) * c₁)) / ((3 : K) * c₂))]⟩ ∧
    JPDivOK (jpMul ⟨4, 1, [(3 : K)]⟩ ⟨2, 0, [(((-(2 : K) * c₁)) / ((3 : K) * c₂))]⟩) ⟨4, 0, [(((2 : K)) / (c₂))]⟩ ⟨2, 1, [(-c₁)]⟩ := by
  try generalize h__d6 : (((6 : K) * s * (v₁ : K)) - ((3 : K) * s * (v₂ : K)) - ((9 : K) * s * (v₃ : K)) + ((3 : K) * s) + ((32 : K) * (v₁ : K)) + (32 : K)) = d__6 at *
  try generalize h__d4 : (((18 : K) * s * (v₁ : K)) - ((9 : K) * s * (v₂ : K)) - ((33 : K) * s * (v₃ : K)) + ((9 : K) * s) + ((8 : K) * (v₃ : K))) = d__4 at *
  try generalize h__d1 : ((v₁ : K) - ((2 : K) * (v₃ : K)) + (1 : K)) = d__1 at *
  try generalize h__d5 : (((3 : K) * s) - (4 : K)) = d__5 at *
  try generalize h__d3 : ((v₁ : K) + (1 : K)) = d__3 at *
  refine ⟨⟨by b1_om, by b1_om, by b1_om, by b1_zto, by b1_nz_goal (by norm_num : (3 : K) ≠ 0)⟩, (by b1_om),
    ⟨by b1_om, by b1_nz_goal (by norm_num : (3 : K) ≠ 0), by b1_om, by b1_om, by b1_eq⟩,
    ⟨by b1_om, by b1_nz_goal (div_ne_zero ((by norm_num : (2 : K) ≠ 0)) (hc2)), by b1_om, by b1_om, by b1_eq⟩⟩

set_option linter.unusedVariables false in
set_option maxHeartbeats 2400000 in
private theorem c1b_Bm_gt2_s1b_L0_cond {K : Type u} [Field K] [CharZero K]
    (v₁ v₂ v₃ : ℤ) {c₁ c₂ s : K}
    (hc1 : c₁ ≠ 0) (hc2 : c₂ ≠ 0) (hs : s ≠ 0)
    (hv2 : v₂ ≤ -2)
    (hv3 : v₃ ≠ 0)
    (hlo : -2 * v₂ - 1 < v₃ - v₁)
    (hd3 : v₁ - 2 * v₃ + 1 ≠ 0)
    (hv1ne : v₁ ≠ -1)
    (hv_nz1 : ((v₁ : K) - ((2 : K) * (v₃ : K)) + (1 : K)) ≠ 0)
    (hv_nz2 : (v₃ : K) ≠ 0)
    (hv_nz3 : ((v₁ : K) + (1 : K)) ≠ 0)
    (hs_nz1 : (((18 : K) * s * (v₁ : K)) - ((9 : K) * s * (v₂ : K)) - ((33 : K) * s * (v₃ : K)) + ((9 : K) * s) + ((8 : K) * (v₃ : K))) ≠ 0)
    (hs_nz2 : (((3 : K) * s) - (4 : K)) ≠ 0)
    (hs_nz3 : (((6 : K) * s * (v₁ : K)) - ((3 : K) * s * (v₂ : K)) - ((9 : K) * s * (v₃ : K)) + ((3 : K) * s) + ((32 : K) * (v₁ : K)) + (32 : K)) ≠ 0) :
    B1StepStgCond ⟨.XE (.TL), .XR, .XE (.TL), .XL, .XL, .XE (.TR), .XL, .XL, .XL, .XE (.TE 0), .XL, .XR, .XR, .XL, .XE (.TE 0), .XL⟩ (v₁) (v₂) (v₃) (c₁) c₂
      ⟨(-v₁ - 1), 0, (-v₂), (v₁ - v₂)⟩ ⟨(-v₁ - 1), 0, (-v₂), (v₁ - v₂)⟩ ⟨(-v₁ - 1), 0, (-v₂), (v₁ - v₂)⟩
      ⟨⟨4, 1, [(1 : K)]⟩, ⟨2, 1, [(((-c₁)) / ((2 : K)))]⟩, ⟨4, 0, [(((1 : K)) / (c₂))]⟩, ⟨2, 0, [(((-c₁)) / ((2 : K) * c₂))]⟩⟩
      ⟨⟨4, 1, [s]⟩, ⟨2, 1, [(((-c₁ * s)) / ((3 : K)))]⟩, ⟨4, 0, [(((2 : K)) / (c₂))]⟩, ⟨2, 0, [(((-(2 : K) * c₁)) / ((3 : K) * c₂))]⟩⟩
      ⟨⟨4, 1, [(2 : K)]⟩, ⟨2, 1, [(-c₁)]⟩, ⟨4, 0, [(((1 : K)) / (c₂))]⟩, ⟨2, 0, [(((-c₁)) / ((2 : K) * c₂))]⟩⟩
      ⟨(-2 * v₁ + v₃ - 2), (-v₁ + v₃ - 1), (-v₁ - v₂ + v₃ - 1), (-v₂ + v₃ - 1)⟩ ⟨(-v₃), (v₁ + v₂ - v₃ + 2), (-2 * v₂ - 1), (v₁ - v₂)⟩ ⟨(-v₃), (v₁ - v₃ + 1), (-v₂), (v₁ - v₂)⟩
      ⟨⟨2, 1, [(((-c₁)) / ((2 : K) * c₂))]⟩,
       ⟨2, 1, [(((-(2 : K) * c₁ * s)) / ((3 : K) * c₂))]⟩,
       ⟨2, 1, [(((-c₁)) / (c₂))]⟩,
       ⟨2, 2, [s]⟩,
       ⟨2, 1, [(((2 : K)) / (c₂)), (((-(2 : K) * c₁)) / (c₂))]⟩,
       ⟨2, 1, [(((-c₁)) / (c₂ * c₂))]⟩,
       ⟨2, 0, [(((-c₁)) / ((2 : K) * c₂ * c₂)), (((c₁ * c₁)) / ((2 : K) * c₂ * c₂))]⟩,
       ⟨2, 0, [(((c₁ * c₁)) / ((3 : K) * c₂ * c₂))]⟩,
       ⟨2, 3, [(((-c₁ * s)) / (c₂))]⟩,
       ⟨2, 1, [(((-c₁ * c₁ * c₁)) / ((3 : K) * c₂ * c₂ * c₂))]⟩,
       ⟨2, 2, [(((-c₁ * c₁ * c₁ * s)) / ((6 : K) * c₂ * c₂))]⟩,
       ⟨2, 3, [((((2 : K) * c₁ * c₁ * s)) / ((3 : K) * c₂))]⟩,
       ⟨2, 2, [(((-c₁ * c₁ * s)) / ((3 : K) * c₂)), (((-c₁ * c₁ * c₁ * s)) / ((3 : K) * c₂))]⟩,
       ⟨2, 3, [(((-c₁ * c₁ * c₁ * s)) / ((3 : K) * c₂ * c₂ * c₂))]⟩,
       ⟨2, 2, [(((-c₁ * s)) / ((2 : K)))]⟩,
       ⟨2, 1, [(((-c₁)) / (c₂))]⟩,
       ⟨2, -1, [(((-c₂ * c₂)) / (c₁)), (-c₂ * c₂)]⟩,
       ⟨2, 0, [(((-(2 : K) * c₁)) / ((3 : K)))]⟩,
       ⟨2, 0, [(1 : K), (-c₁)]⟩,
       ⟨2, 0, [(1 : K), c₁]⟩,
       ⟨2, 0, [(1 : K), (-c₁)]⟩,
       ⟨2, 0, [c₁, (-(v₁ : K) * c₁ * c₁)]⟩,
       ⟨1, 0, [c₂]⟩,
       ⟨1, 0, [(1 : K)]⟩,
       ⟨1, 0, [c₁]⟩,
       ⟨1, 0, [c₂]⟩,
       ⟨2, 0, [(1 : K), ((v₃ : K) * c₁)]⟩,
       ⟨1, 0, [c₁]⟩,
       ⟨2, 0, [c₂, (-(v₂ : K) * c₁ * c₂)]⟩,
       ⟨1, 0, [(1 : K)]⟩,
       ⟨2, 1, [((((2 : K) * c₁)) / (c₂)), (((-(2 : K) * (v₁ : K) * c₁ * c₁ - (2 : K) * c₁ * c₁)) / (c₂))]⟩,
       ⟨1, 1, [(2 : K)]⟩,
       ⟨1, 2, [((((2 : K) * c₁)) / (c₂))]⟩,
       ⟨1, 1, [(((-c₁ * c₁)) / (c₂ * c₂))]⟩,
       ⟨2, 0, [(1 : K)]⟩,
       ⟨1, 0, [(((c₁ * c₁)) / ((3 : K) * c₂ * c₂))]⟩,
       ⟨2, 0, [(((-c₁ * c₁ * c₁)) / ((6 : K) * c₂ * c₂ * c₂)), ((((v₂ : K) * c₁ * c₁ * c₁ * c₁ + c₁ * c₁ * c₁ * c₁)) / ((6 : K) * c₂ * c₂ * c₂))]⟩,
       ⟨1, 0, [(((-c₁ * c₁)) / ((6 : K) * c₂ * c₂))]⟩,
       ⟨2, 0, [(((c₁ * c₁ * c₁)) / ((6 : K) * c₂ * c₂ * c₂)), (((-(v₂ : K) * c₁ * c₁ * c₁ * c₁ - c₁ * c₁ * c₁ * c₁)) / ((6 : K) * c₂ * c₂ * c₂))]⟩,
       ⟨2, 1, [(((-c₁ * c₁ * c₁ * c₁)) / ((3 : K) * c₂ * c₂ * c₂ * c₂)), ((((v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (2 : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / ((3 : K) * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨2, 1, [(((-c₁ * c₁ * c₁ * c₁)) / ((3 : K) * c₂ * c₂ * c₂ * c₂)), ((((v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (2 : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / ((3 : K) * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨2, 1, [(((-c₁ * c₁ * c₁ * c₁)) / ((6 : K) * c₂ * c₂ * c₂ * c₂)), ((((v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + c₁ * c₁ * c₁ * c₁ * c₁)) / ((6 : K) * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 1, [(((-(2 : K) * c₁ * c₁ * c₁)) / ((3 : K) * c₂ * c₂ * c₂))]⟩,
       ⟨1, 1, [(((-(2 : K) * c₁ * c₁ * c₁)) / ((3 : K) * c₂ * c₂ * c₂))]⟩,
       ⟨2, 0, [(-(1 : K)), ((v₃ : K) * c₁)]⟩,
       ⟨2, 0, [(((-(1 : K))) / ((2 : K))), (((-(v₁ : K) * c₁ + (v₃ : K) * c₁ - c₁)) / ((2 : K)))]⟩,
       ⟨1, 0, [(((-(2 : K) * c₂)) / (c₁))]⟩,
       ⟨2, 0, [(-(1 : K)), (-(v₃ : K) * c₁)]⟩,
       ⟨2, 0, [(-(2 : K)), ((2 : K) * (v₁ : K) * c₁ - (2 : K) * (v₃ : K) * c₁ + (2 : K) * c₁)]⟩,
       ⟨1, 0, [(((-c₁)) / ((2 : K) * c₂))]⟩,
       ⟨⟨2, 2, [(-s), (-(v₃ : K) * c₁ * s)]⟩, ⟨2, 2, [(c₁ * s), (-(v₁ : K) * c₁ * c₁ * s + (v₃ : K) * c₁ * c₁ * s - c₁ * c₁ * s)]⟩, ⟨2, 1, [(((-(2 : K))) / (c₂)), (((-(2 : K) * (v₃ : K) * c₁ + (2 : K) * c₁)) / (c₂))]⟩, ⟨2, 1, [((((2 : K) * c₁)) / (c₂)), (((-(2 : K) * (v₁ : K) * c₁ * c₁ + (2 : K) * (v₃ : K) * c₁ * c₁ - (2 : K) * c₁ * c₁)) / (c₂))]⟩⟩,
       ⟨⟨1, 0, [(-(1 : K))]⟩, ⟨1, -1, [(((-c₂)) / ((2 : K)))]⟩, ⟨1, 1, [(((-c₁)) / (c₂ * c₂))]⟩, ⟨1, 0, [(((-c₁)) / ((2 : K) * c₂))]⟩⟩,
       ⟨⟨1, 0, [(((-(1 : K))) / ((2 : K)))]⟩, ⟨1, 0, [((c₁) / ((3 : K)))]⟩, ⟨1, 0, [(((1 : K)) / (c₂))]⟩, ⟨1, 0, [(((-(2 : K) * c₁)) / ((3 : K) * c₂))]⟩⟩⟩ := by
  dsimp (config := { zeta := true, beta := true, iota := true, proj := true }) only [B1StepStgCond]
  try generalize h__d6 : (((6 : K) * s * (v₁ : K)) - ((3 : K) * s * (v₂ : K)) - ((9 : K) * s * (v₃ : K)) + ((3 : K) * s) + ((32 : K) * (v₁ : K)) + (32 : K)) = d__6 at *
  try generalize h__d4 : (((18 : K) * s * (v₁ : K)) - ((9 : K) * s * (v₂ : K)) - ((33 : K) * s * (v₃ : K)) + ((9 : K) * s) + ((8 : K) * (v₃ : K))) = d__4 at *
  try generalize h__d1 : ((v₁ : K) - ((2 : K) * (v₃ : K)) + (1 : K)) = d__1 at *
  try generalize h__d5 : (((3 : K) * s) - (4 : K)) = d__5 at *
  try generalize h__d3 : ((v₁ : K) + (1 : K)) = d__3 at *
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
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-1 : K) ≠ 0)) hs) hc1) hc1) (mul_ne_zero ((by norm_num : (3 : K) ≠ 0)) hc2))⟩, by b1_jp,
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
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_zto, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-2 : K) ≠ 0)) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (3 : K) ≠ 0)) hc2) hc2) hc2))⟩, by b1_jp,
      (by b1_om), by b1_jp⟩,
     ⟨⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (3 : K) ≠ 0)) hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (3 : K) ≠ 0)) hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (3 : K) ≠ 0)) hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (by norm_num : (-1 : K) ≠ 0), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero ((by norm_num : (-1 : K) ≠ 0)) ((by norm_num : (2 : K) ≠ 0))), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero ((by norm_num : (-2 : K) ≠ 0)) hc2) (hc1)), by b1_om, by b1_om, by b1_eq⟩,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp⟩⟩

set_option linter.unusedVariables false in
set_option maxHeartbeats 2400000 in
private theorem c1b_Bm_gt2_s1b_L1_cond {K : Type u} [Field K] [CharZero K]
    (v₁ v₂ v₃ : ℤ) {c₁ c₂ s : K}
    (hc1 : c₁ ≠ 0) (hc2 : c₂ ≠ 0) (hs : s ≠ 0)
    (hv2 : v₂ ≤ -2)
    (hv3 : v₃ ≠ 0)
    (hlo : -2 * v₂ - 1 < v₃ - v₁)
    (hd3 : v₁ - 2 * v₃ + 1 ≠ 0)
    (hv1ne : v₁ ≠ -1)
    (hv_nz1 : ((v₁ : K) - ((2 : K) * (v₃ : K)) + (1 : K)) ≠ 0)
    (hv_nz2 : (v₃ : K) ≠ 0)
    (hv_nz3 : ((v₁ : K) + (1 : K)) ≠ 0)
    (hs_nz1 : (((18 : K) * s * (v₁ : K)) - ((9 : K) * s * (v₂ : K)) - ((33 : K) * s * (v₃ : K)) + ((9 : K) * s) + ((8 : K) * (v₃ : K))) ≠ 0)
    (hs_nz2 : (((3 : K) * s) - (4 : K)) ≠ 0)
    (hs_nz3 : (((6 : K) * s * (v₁ : K)) - ((3 : K) * s * (v₂ : K)) - ((9 : K) * s * (v₃ : K)) + ((3 : K) * s) + ((32 : K) * (v₁ : K)) + (32 : K)) ≠ 0) :
    B1StepStgCond ⟨.XE (.TL), .XR, .XE (.TL), .XL, .XL, .XE (.TR), .XL, .XL, .XL, .XL, .XL, .XR, .XR, .XL, .XE (.TE 1), .XL⟩ (v₁) (v₂) (v₃) (c₁) c₂
      ⟨(-2 * v₁ + v₃ - 2), (-v₁ + v₃ - 1), (-v₁ - v₂ + v₃ - 1), (-v₂ + v₃ - 1)⟩ ⟨(-v₁ - 1), 0, (-v₂), (v₁ - v₂)⟩ ⟨(-v₁ - 1), 0, (-v₂), (v₁ - v₂)⟩
      ⟨⟨2, 2, [(-s), (-(v₃ : K) * c₁ * s)]⟩, ⟨2, 2, [(c₁ * s), (-(v₁ : K) * c₁ * c₁ * s + (v₃ : K) * c₁ * c₁ * s - c₁ * c₁ * s)]⟩, ⟨2, 1, [(((-(2 : K))) / (c₂)), (((-(2 : K) * (v₃ : K) * c₁ + (2 : K) * c₁)) / (c₂))]⟩, ⟨2, 1, [((((2 : K) * c₁)) / (c₂)), (((-(2 : K) * (v₁ : K) * c₁ * c₁ + (2 : K) * (v₃ : K) * c₁ * c₁ - (2 : K) * c₁ * c₁)) / (c₂))]⟩⟩
      ⟨⟨4, 1, [(1 : K)]⟩, ⟨2, 1, [(((-c₁)) / ((4 : K)))]⟩, ⟨4, 0, [(((3 : K)) / (c₂))]⟩, ⟨2, 0, [(((-(3 : K) * c₁)) / ((4 : K) * c₂))]⟩⟩
      ⟨⟨4, 1, [(3 : K)]⟩, ⟨2, 1, [(((-(3 : K) * c₁)) / ((2 : K)))]⟩, ⟨4, 0, [(((1 : K)) / (c₂))]⟩, ⟨2, 0, [(((-c₁)) / ((2 : K) * c₂))]⟩⟩
      ⟨(-3 * v₁ + 2 * v₃ - 3), (-2 * v₁ + 2 * v₃ - 2), (-2 * v₁ - v₂ + 2 * v₃ - 2), (-v₁ - v₂ + 2 * v₃ - 2)⟩ ⟨(-v₃), (v₁ + v₂ - v₃ + 2), (-v₁ - 2 * v₂ + v₃ - 2), (-v₂ + v₃ - 1)⟩ ⟨(-v₃), (2 * v₁ - 2 * v₃ + 2), (-v₂), (2 * v₁ - v₂ - v₃ + 1)⟩
      ⟨⟨2, 3, [(((-(2 : K) * c₁ * s)) / (c₂)), ((((2 : K) * (v₁ : K) * c₁ * c₁ * s - (4 : K) * (v₃ : K) * c₁ * c₁ * s + (2 : K) * c₁ * c₁ * s)) / (c₂))]⟩,
       ⟨2, 1, [(((-(3 : K) * c₁)) / ((4 : K) * c₂))]⟩,
       ⟨2, 1, [(((-(3 : K) * c₁)) / ((2 : K) * c₂))]⟩,
       ⟨2, 3, [(-s), (-(v₃ : K) * c₁ * s)]⟩,
       ⟨2, 2, [(((-(6 : K))) / (c₂)), (((-(12 : K) * (v₃ : K) * c₁ + (9 : K) * c₁ * s + (12 : K) * c₁)) / ((2 : K) * c₂))]⟩,
       ⟨2, 2, [((((3 : K) * c₁ * s)) / ((2 : K) * c₂ * c₂)), ((((3 : K) * (v₃ : K) * c₁ * c₁ * s)) / ((2 : K) * c₂ * c₂))]⟩,
       ⟨2, 1, [((((2 : K) * c₁)) / (c₂ * c₂)), (((-(4 : K) * (v₁ : K) * c₁ * c₁ + (4 : K) * (v₃ : K) * c₁ * c₁ - (3 : K) * c₁ * c₁ * s - (4 : K) * c₁ * c₁)) / ((2 : K) * c₂ * c₂))]⟩,
       ⟨2, 0, [((((3 : K) * c₁ * c₁)) / ((8 : K) * c₂ * c₂))]⟩,
       ⟨2, 5, [(((-(6 : K) * c₁ * s)) / (c₂)), ((((6 : K) * (v₁ : K) * c₁ * c₁ * s - (12 : K) * (v₃ : K) * c₁ * c₁ * s + (6 : K) * c₁ * c₁ * s)) / (c₂))]⟩,
       ⟨2, 2, [((((9 : K) * c₁ * c₁ * c₁)) / ((4 : K) * c₂ * c₂ * c₂)), (((-(9 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ + (9 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ - (9 : K) * c₁ * c₁ * c₁ * c₁)) / ((4 : K) * c₂ * c₂ * c₂))]⟩,
       ⟨2, 3, [((((3 : K) * c₁ * c₁ * c₁ * s)) / ((8 : K) * c₂ * c₂)), (((-(3 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * s + (3 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s - (3 : K) * c₁ * c₁ * c₁ * c₁ * s)) / ((8 : K) * c₂ * c₂))]⟩,
       ⟨2, 4, [(((-(9 : K) * c₁ * c₁ * s)) / ((8 : K) * c₂)), (((-(9 : K) * (v₃ : K) * c₁ * c₁ * c₁ * s)) / ((8 : K) * c₂))]⟩,
       ⟨2, 3, [((((3 : K) * c₁ * c₁)) / ((2 : K) * c₂)), (((-(12 : K) * (v₁ : K) * c₁ * c₁ * c₁ + (12 : K) * (v₃ : K) * c₁ * c₁ * c₁ + (9 : K) * c₁ * c₁ * c₁ * s - (12 : K) * c₁ * c₁ * c₁)) / ((8 : K) * c₂))]⟩,
       ⟨2, 5, [(((-(9 : K) * c₁ * c₁ * c₁ * s)) / ((4 : K) * c₂ * c₂ * c₂)), ((((9 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * s - (18 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s + (9 : K) * c₁ * c₁ * c₁ * c₁ * s)) / ((4 : K) * c₂ * c₂ * c₂))]⟩,
       ⟨2, 3, [(c₁ * s), (-(v₁ : K) * c₁ * c₁ * s + (v₃ : K) * c₁ * c₁ * s - c₁ * c₁ * s)]⟩,
       ⟨2, 2, [((((6 : K) * c₁)) / (c₂)), (((-(6 : K) * (v₁ : K) * c₁ * c₁ + (6 : K) * (v₃ : K) * c₁ * c₁ - (6 : K) * c₁ * c₁)) / (c₂))]⟩,
       ⟨2, -2, [((((2 : K) * c₂ * c₂)) / ((3 : K) * c₁ * s)), (((-(4 : K) * (v₃ : K) * c₂ * c₂ + (3 : K) * c₂ * c₂ * s)) / ((6 : K) * s))]⟩,
       ⟨2, -1, [((((3 : K) * c₁)) / ((16 : K))), ((((3 : K) * (v₁ : K) * c₁ * c₁ - (3 : K) * (v₃ : K) * c₁ * c₁ + (3 : K) * c₁ * c₁)) / ((16 : K)))]⟩,
       ⟨2, 0, [(1 : K), (((-(3 : K) * c₁ * s - (4 : K) * c₁)) / ((4 : K)))]⟩,
       ⟨2, 0, [(1 : K), ((((3 : K) * c₁ * s)) / ((4 : K)))]⟩,
       ⟨2, 0, [(1 : K), (((-(3 : K) * c₁ * s)) / ((4 : K)))]⟩,
       ⟨2, 0, [c₁, (((-(3 : K) * (v₁ : K) * c₁ * c₁ * s - (4 : K) * (v₁ : K) * c₁ * c₁)) / ((4 : K)))]⟩,
       ⟨1, 0, [c₂]⟩,
       ⟨1, 0, [(1 : K)]⟩,
       ⟨1, 0, [c₁]⟩,
       ⟨1, 0, [c₂]⟩,
       ⟨2, 0, [(1 : K), ((((3 : K) * (v₃ : K) * c₁ * s)) / ((4 : K)))]⟩,
       ⟨1, 0, [c₁]⟩,
       ⟨1, 0, [c₂]⟩,
       ⟨2, 0, [(1 : K), (((-(3 : K) * (v₃ : K) * c₁ * s)) / ((4 : K)))]⟩,
       ⟨2, 2, [(((-(6 : K) * c₁)) / (c₂)), ((((9 : K) * (v₁ : K) * c₁ * c₁ * s + (12 : K) * (v₁ : K) * c₁ * c₁ - (12 : K) * (v₃ : K) * c₁ * c₁ + (9 : K) * c₁ * c₁ * s + (12 : K) * c₁ * c₁)) / ((2 : K) * c₂))]⟩,
       ⟨1, 2, [(-(6 : K))]⟩,
       ⟨1, 4, [((((36 : K) * c₁)) / (c₂))]⟩,
       ⟨1, 2, [((((3 : K) * c₁ * c₁ * s)) / ((2 : K) * c₂ * c₂))]⟩,
       ⟨2, 0, [(1 : K)]⟩,
       ⟨2, 0, [((((3 : K) * c₁ * c₁)) / ((8 : K) * c₂ * c₂)), (((-(9 : K) * (v₃ : K) * c₁ * c₁ * c₁ * s)) / ((32 : K) * c₂ * c₂))]⟩,
       ⟨1, 1, [((((3 : K) * c₁ * c₁ * c₁)) / ((4 : K) * c₂ * c₂ * c₂))]⟩,
       ⟨2, 0, [((((3 : K) * c₁ * c₁)) / ((8 : K) * c₂ * c₂))]⟩,
       ⟨1, 1, [(((-(3 : K) * c₁ * c₁ * c₁)) / ((4 : K) * c₂ * c₂ * c₂))]⟩,
       ⟨1, 3, [(((-(9 : K) * c₁ * c₁ * c₁ * c₁)) / ((2 : K) * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 3, [(((-(9 : K) * c₁ * c₁ * c₁ * c₁)) / ((2 : K) * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 3, [(((-(9 : K) * c₁ * c₁ * c₁ * c₁)) / ((2 : K) * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 3, [((((27 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * s - (54 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s + (27 : K) * c₁ * c₁ * c₁ * c₁ * s)) / ((16 : K) * c₂ * c₂ * c₂))]⟩,
       ⟨1, 3, [((((27 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * s - (54 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s + (27 : K) * c₁ * c₁ * c₁ * c₁ * s)) / ((16 : K) * c₂ * c₂ * c₂))]⟩,
       ⟨1, 0, [(-(1 : K))]⟩,
       ⟨1, 0, [(-(1 : K))]⟩,
       ⟨1, 0, [((((3 : K) * (v₁ : K) * c₂ * s - (6 : K) * (v₃ : K) * c₂ * s + (3 : K) * c₂ * s)) / ((8 : K)))]⟩,
       ⟨1, 0, [(-(1 : K))]⟩,
       ⟨1, 0, [(-(1 : K))]⟩,
       ⟨1, 0, [(((8 : K)) / ((3 : K) * c₂ * s * ((v₁ : K) - ((2 : K) * (v₃ : K)) + (1 : K))))]⟩,
       ⟨⟨1, 3, [s]⟩, ⟨1, 3, [(-c₁ * s)]⟩, ⟨1, 2, [(((6 : K)) / (c₂))]⟩, ⟨1, 2, [(((-(6 : K) * c₁)) / (c₂))]⟩⟩,
       ⟨⟨1, 0, [(-(1 : K))]⟩, ⟨1, -2, [(((-(16 : K) * c₂)) / ((9 : K) * c₁ * s * s * ((v₁ : K) - ((2 : K) * (v₃ : K)) + (1 : K))))]⟩, ⟨1, 2, [((((3 : K) * c₁ * s)) / ((2 : K) * c₂ * c₂))]⟩, ⟨1, 0, [(((8 : K)) / ((3 : K) * c₂ * s * ((v₁ : K) - ((2 : K) * (v₃ : K)) + (1 : K))))]⟩⟩,
       ⟨⟨1, 0, [(-(1 : K))]⟩, ⟨1, -1, [(((-(3 : K) * c₁)) / ((16 : K)))]⟩, ⟨1, 1, [((((3 : K) * (v₁ : K) * c₁ * s - (6 : K) * (v₃ : K) * c₁ * s + (3 : K) * c₁ * s)) / ((4 : K) * c₂))]⟩, ⟨1, 0, [((((9 : K) * (v₁ : K) * c₁ * c₁ * s - (18 : K) * (v₃ : K) * c₁ * c₁ * s + (9 : K) * c₁ * c₁ * s)) / ((64 : K) * c₂))]⟩⟩⟩ := by
  dsimp (config := { zeta := true, beta := true, iota := true, proj := true }) only [B1StepStgCond]
  try generalize h__d6 : (((6 : K) * s * (v₁ : K)) - ((3 : K) * s * (v₂ : K)) - ((9 : K) * s * (v₃ : K)) + ((3 : K) * s) + ((32 : K) * (v₁ : K)) + (32 : K)) = d__6 at *
  try generalize h__d4 : (((18 : K) * s * (v₁ : K)) - ((9 : K) * s * (v₂ : K)) - ((33 : K) * s * (v₃ : K)) + ((9 : K) * s) + ((8 : K) * (v₃ : K))) = d__4 at *
  try generalize h__d1 : ((v₁ : K) - ((2 : K) * (v₃ : K)) + (1 : K)) = d__1 at *
  try generalize h__d5 : (((3 : K) * s) - (4 : K)) = d__5 at *
  try generalize h__d3 : ((v₁ : K) + (1 : K)) = d__3 at *
  refine ⟨⟨by omega, by omega, by omega, by omega, by omega, by omega,
      by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
      by omega, by omega, by omega, by omega⟩,
     ⟨by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero ((by norm_num : (-6 : K) ≠ 0)) (hc2))⟩, by b1_jp,
      (by b1_om), by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero ((by norm_num : (2 : K) ≠ 0)) hc1) (mul_ne_zero (hc2) hc2))⟩, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (3 : K) ≠ 0)) hc1) hc1) (mul_ne_zero ((by norm_num : (2 : K) ≠ 0)) hc2))⟩, by b1_jp,
      (by b1_om), by b1_jp⟩,
     ⟨⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-9 : K) ≠ 0)) hs) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (4 : K) ≠ 0)) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-9 : K) ≠ 0)) hs) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (4 : K) ≠ 0)) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-9 : K) ≠ 0)) hs) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (4 : K) ≠ 0)) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-6 : K) ≠ 0)) hc1) hs) (hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-6 : K) ≠ 0)) hc1) hs) (hc2)), by b1_om, by b1_om, by b1_eq⟩,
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
      ⟨by b1_om, by b1_om, by b1_om, by b1_zto, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (27 : K) ≠ 0)) hs) hc1) hc1) hc1) hc1) hv_nz1) (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (16 : K) ≠ 0)) hc2) hc2) hc2))⟩, by b1_jp,
      (by b1_om), by b1_jp⟩,
     ⟨⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (9 : K) ≠ 0)) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (2 : K) ≠ 0)) hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (9 : K) ≠ 0)) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (2 : K) ≠ 0)) hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (9 : K) ≠ 0)) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (2 : K) ≠ 0)) hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (by norm_num : (-1 : K) ≠ 0), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (by norm_num : (-1 : K) ≠ 0), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (3 : K) ≠ 0)) hc2) hs) hv_nz1) ((by norm_num : (8 : K) ≠ 0))), by b1_om, by b1_om, by b1_eq⟩,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp⟩⟩

set_option linter.unusedVariables false in
set_option maxHeartbeats 6000000 in
private theorem c1b_Bm_gt2_s1b_L2_cond {K : Type u} [Field K] [CharZero K]
    (v₁ v₂ v₃ : ℤ) {c₁ c₂ s : K}
    (hc1 : c₁ ≠ 0) (hc2 : c₂ ≠ 0) (hs : s ≠ 0)
    (hv2 : v₂ ≤ -2)
    (hv3 : v₃ ≠ 0)
    (hlo : -2 * v₂ - 1 < v₃ - v₁)
    (hd3 : v₁ - 2 * v₃ + 1 ≠ 0)
    (hv1ne : v₁ ≠ -1)
    (hv_nz1 : ((v₁ : K) - ((2 : K) * (v₃ : K)) + (1 : K)) ≠ 0)
    (hv_nz2 : (v₃ : K) ≠ 0)
    (hv_nz3 : ((v₁ : K) + (1 : K)) ≠ 0)
    (hs_nz1 : (((18 : K) * s * (v₁ : K)) - ((9 : K) * s * (v₂ : K)) - ((33 : K) * s * (v₃ : K)) + ((9 : K) * s) + ((8 : K) * (v₃ : K))) ≠ 0)
    (hs_nz2 : (((3 : K) * s) - (4 : K)) ≠ 0)
    (hs_nz3 : (((6 : K) * s * (v₁ : K)) - ((3 : K) * s * (v₂ : K)) - ((9 : K) * s * (v₃ : K)) + ((3 : K) * s) + ((32 : K) * (v₁ : K)) + (32 : K)) ≠ 0) :
    B1StepStgCond ⟨.XE (.TL), .XR, .XE (.TL), .XL, .XL, .XE (.TR), .XL, .XR, .XL, .XR, .XR, .XR, .XR, .XL, .XR, .XL⟩ (v₁) (v₂) (v₃) (c₁) c₂
      ⟨(-v₃), (v₁ + v₂ - v₃ + 2), (-2 * v₂ - 1), (v₁ - v₂)⟩ ⟨(-v₃), (v₁ + v₂ - v₃ + 2), (-v₁ - 2 * v₂ + v₃ - 2), (-v₂ + v₃ - 1)⟩ ⟨(-v₁ - 1), 0, (-v₂), (v₁ - v₂)⟩
      ⟨⟨1, 0, [(-(1 : K))]⟩, ⟨1, -1, [(((-c₂)) / ((2 : K)))]⟩, ⟨1, 1, [(((-c₁)) / (c₂ * c₂))]⟩, ⟨1, 0, [(((-c₁)) / ((2 : K) * c₂))]⟩⟩
      ⟨⟨1, 0, [(-(1 : K))]⟩, ⟨1, -2, [(((-(16 : K) * c₂)) / ((9 : K) * c₁ * s * s * ((v₁ : K) - ((2 : K) * (v₃ : K)) + (1 : K))))]⟩, ⟨1, 2, [((((3 : K) * c₁ * s)) / ((2 : K) * c₂ * c₂))]⟩, ⟨1, 0, [(((8 : K)) / ((3 : K) * c₂ * s * ((v₁ : K) - ((2 : K) * (v₃ : K)) + (1 : K))))]⟩⟩
      ⟨⟨4, 1, [(3 : K)]⟩, ⟨2, 1, [(-c₁)]⟩, ⟨4, 0, [(((2 : K)) / (c₂))]⟩, ⟨2, 0, [(((-(2 : K) * c₁)) / ((3 : K) * c₂))]⟩⟩
      ⟨(-v₁ + 2 * v₂ + 1), (2 * v₂ + 2), (-2 * v₁ + 2 * v₃ - 1), (-v₁ + 2 * v₃ - 1)⟩ ⟨(v₁ - 2 * v₂ - 2 * v₃ - 1), (v₁ - v₃ + 1), (-3 * v₂ - 2), (-v₂ + v₃ - 1)⟩ ⟨(v₁ - v₂ - 2 * v₃), (v₁ - v₂ - v₃), (v₁ - v₂ - v₃ + 1), (v₁ - v₂)⟩
      ⟨⟨1, 0, [((c₁) / ((2 : K) * c₂))]⟩,
       ⟨1, 0, [(((-(8 : K))) / ((3 : K) * c₂ * s * ((v₁ : K) - ((2 : K) * (v₃ : K)) + (1 : K))))]⟩,
       ⟨1, 1, [(((-(2 : K) * c₁)) / (c₂))]⟩,
       ⟨1, 0, [(1 : K)]⟩,
       ⟨1, 2, [(((-(3 : K) * c₁)) / (c₂ * c₂))]⟩,
       ⟨1, 2, [(((c₁ * c₁ * s)) / (c₂ * c₂ * c₂))]⟩,
       ⟨1, 0, [(((-c₁)) / (c₂ * c₂))]⟩,
       ⟨1, 0, [(((-(16 : K) * c₁)) / ((9 : K) * s * c₂ * c₂ * ((v₁ : K) - ((2 : K) * (v₃ : K)) + (1 : K))))]⟩,
       ⟨1, 1, [(((-(3 : K) * c₁)) / ((2 : K) * c₂))]⟩,
       ⟨1, 1, [((((8 : K) * c₁ * c₁)) / ((3 : K) * s * c₂ * c₂ * c₂ * ((v₁ : K) - ((2 : K) * (v₃ : K)) + (1 : K))))]⟩,
       ⟨1, -1, [(((-(8 : K) * c₁)) / ((9 : K) * c₂ * s * ((v₁ : K) - ((2 : K) * (v₃ : K)) + (1 : K))))]⟩,
       ⟨1, 1, [(((-(8 : K) * c₁)) / ((3 : K) * c₂ * s * ((v₁ : K) - ((2 : K) * (v₃ : K)) + (1 : K))))]⟩,
       ⟨1, -1, [(((-(8 : K))) / ((3 : K) * s * s * ((v₁ : K) - ((2 : K) * (v₃ : K)) + (1 : K))))]⟩,
       ⟨1, 1, [((((8 : K) * c₁ * c₁)) / ((3 : K) * s * c₂ * c₂ * c₂ * ((v₁ : K) - ((2 : K) * (v₃ : K)) + (1 : K))))]⟩,
       ⟨1, -1, [((c₂) / ((2 : K)))]⟩,
       ⟨1, 1, [(((-(3 : K) * c₁)) / ((2 : K) * c₂))]⟩,
       ⟨1, -2, [(((c₂ * c₂ * c₂)) / (s * c₁ * c₁))]⟩,
       ⟨1, 0, [(((16 : K)) / ((9 : K) * s * ((v₁ : K) - ((2 : K) * (v₃ : K)) + (1 : K))))]⟩,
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
       ⟨1, 0, [(1 : K)]⟩,
       ⟨1, 1, [((((3 : K) * c₁)) / ((2 : K) * c₂))]⟩,
       ⟨1, 2, [(((c₁ * c₁ * c₁ * s)) / (c₂ * c₂ * c₂))]⟩,
       ⟨1, 0, [(1 : K)]⟩,
       ⟨1, 0, [(((-(16 : K) * c₁)) / ((9 : K) * s * c₂ * c₂ * ((v₁ : K) - ((2 : K) * (v₃ : K)) + (1 : K))))]⟩,
       ⟨1, 0, [((((16 : K) * c₁ * c₁)) / ((9 : K) * s * c₂ * c₂ * c₂ * ((v₁ : K) - ((2 : K) * (v₃ : K)) + (1 : K))))]⟩,
       ⟨1, 0, [(((-c₁ * c₁)) / (c₂ * c₂))]⟩,
       ⟨1, 2, [(((-c₁ * c₁ * c₁ * c₁ * c₁ * s)) / (c₂ * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 2, [(((-(16 : K) * c₁ * c₁ * c₁ * c₁)) / ((3 : K) * s * c₂ * c₂ * c₂ * c₂ * c₂ * ((v₁ : K) - ((2 : K) * (v₃ : K)) + (1 : K))))]⟩,
       ⟨1, 4, [(((-(3 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s)) / (c₂ * c₂ * c₂ * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 3, [((((3 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s)) / ((2 : K) * c₂ * c₂ * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 2, [((((3 : K) * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 2, [((((3 : K) * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 2, [(((-(9 : K) * (v₁ : K) * c₁ * c₁ * c₁ * s * s + (18 : K) * (v₃ : K) * c₁ * c₁ * c₁ * s * s - (9 : K) * c₁ * c₁ * c₁ * s * s)) / ((16 : K) * c₂ * c₂))]⟩,
       ⟨1, 1, [((((9 : K) * (v₁ : K) * c₁ * c₁ * s * s - (18 : K) * (v₃ : K) * c₁ * c₁ * s * s + (9 : K) * c₁ * c₁ * s * s)) / ((32 : K) * c₂))]⟩,
       ⟨1, 0, [((((9 : K) * (v₁ : K) * c₂ * s - (18 : K) * (v₃ : K) * c₂ * s + (9 : K) * c₂ * s)) / ((16 : K)))]⟩,
       ⟨1, -2, [(((-(16 : K) * c₂ * c₂)) / ((9 : K) * s * s * c₁ * c₁ * c₁ * ((v₁ : K) - ((2 : K) * (v₃ : K)) + (1 : K))))]⟩,
       ⟨1, -1, [((((32 : K) * c₂)) / ((9 : K) * c₁ * c₁ * s * s * ((v₁ : K) - ((2 : K) * (v₃ : K)) + (1 : K))))]⟩,
       ⟨1, 0, [(((16 : K)) / ((9 : K) * c₂ * s * ((v₁ : K) - ((2 : K) * (v₃ : K)) + (1 : K))))]⟩,
       ⟨⟨1, -2, [(((-(16 : K) * c₂ * c₂)) / ((9 : K) * s * s * c₁ * c₁ * c₁ * ((v₁ : K) - ((2 : K) * (v₃ : K)) + (1 : K))))]⟩, ⟨1, -2, [((((16 : K) * c₂ * c₂)) / ((9 : K) * c₁ * c₁ * s * s * ((v₁ : K) - ((2 : K) * (v₃ : K)) + (1 : K))))]⟩, ⟨1, 0, [(((16 : K)) / ((3 : K) * c₁ * c₁ * s * s * ((v₁ : K) - ((2 : K) * (v₃ : K)) + (1 : K))))]⟩, ⟨1, 0, [(((-(16 : K))) / ((3 : K) * c₁ * s * s * ((v₁ : K) - ((2 : K) * (v₃ : K)) + (1 : K))))]⟩⟩,
       ⟨⟨1, 2, [(((-(9 : K) * (v₁ : K) * c₁ * c₁ * c₁ * s * s + (18 : K) * (v₃ : K) * c₁ * c₁ * c₁ * s * s - (9 : K) * c₁ * c₁ * c₁ * s * s)) / ((16 : K) * c₂ * c₂))]⟩, ⟨1, 0, [(-c₁)]⟩, ⟨1, 2, [(((c₁ * c₁ * s)) / (c₂ * c₂ * c₂))]⟩, ⟨1, 0, [(((16 : K)) / ((9 : K) * c₂ * s * ((v₁ : K) - ((2 : K) * (v₃ : K)) + (1 : K))))]⟩⟩,
       ⟨⟨1, 1, [((((9 : K) * (v₁ : K) * c₁ * c₁ * s * s - (18 : K) * (v₃ : K) * c₁ * c₁ * s * s + (9 : K) * c₁ * c₁ * s * s)) / ((32 : K) * c₂))]⟩, ⟨1, 1, [(((c₁ * c₁ * s)) / ((2 : K) * c₂))]⟩, ⟨1, 0, [(((-(9 : K) * (v₁ : K) * c₁ * s + (18 : K) * (v₃ : K) * c₁ * s - (9 : K) * c₁ * s)) / ((16 : K) * c₂))]⟩, ⟨1, 0, [(((-c₁)) / (c₂))]⟩⟩⟩ := by
  dsimp (config := { zeta := true, beta := true, iota := true, proj := true }) only [B1StepStgCond]
  try generalize h__d6 : (((6 : K) * s * (v₁ : K)) - ((3 : K) * s * (v₂ : K)) - ((9 : K) * s * (v₃ : K)) + ((3 : K) * s) + ((32 : K) * (v₁ : K)) + (32 : K)) = d__6 at *
  try generalize h__d4 : (((18 : K) * s * (v₁ : K)) - ((9 : K) * s * (v₂ : K)) - ((33 : K) * s * (v₃ : K)) + ((9 : K) * s) + ((8 : K) * (v₃ : K))) = d__4 at *
  try generalize h__d1 : ((v₁ : K) - ((2 : K) * (v₃ : K)) + (1 : K)) = d__1 at *
  try generalize h__d5 : (((3 : K) * s) - (4 : K)) = d__5 at *
  try generalize h__d3 : ((v₁ : K) + (1 : K)) = d__3 at *
  refine ⟨⟨by omega, by omega, by omega, by omega, by omega, by omega,
      by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
      by omega, by omega, by omega, by omega⟩,
     ⟨by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero ((by norm_num : (-3 : K) ≠ 0)) hc1) (mul_ne_zero (hc2) hc2))⟩, by b1_jp,
      (by b1_om), by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero ((by norm_num : (-1 : K) ≠ 0)) hc1) (mul_ne_zero (hc2) hc2))⟩, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero ((by norm_num : (-8 : K) ≠ 0)) (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (3 : K) ≠ 0)) hs) hs) hv_nz1))⟩, by b1_jp,
      (by b1_om), by b1_jp⟩,
     ⟨⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (8 : K) ≠ 0)) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (3 : K) ≠ 0)) hs) hc2) hc2) hc2) hv_nz1)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (8 : K) ≠ 0)) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (3 : K) ≠ 0)) hs) hc2) hc2) hc2) hv_nz1)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (8 : K) ≠ 0)) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (3 : K) ≠ 0)) hs) hc2) hc2) hc2) hv_nz1)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero ((by norm_num : (-3 : K) ≠ 0)) hc1) (mul_ne_zero ((by norm_num : (2 : K) ≠ 0)) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero ((by norm_num : (-3 : K) ≠ 0)) hc1) (mul_ne_zero ((by norm_num : (2 : K) ≠ 0)) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      by b1_jp,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero ((by norm_num : (-16 : K) ≠ 0)) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (9 : K) ≠ 0)) hs) hc2) hc2) hv_nz1)), by b1_om, by b1_om, by b1_eq⟩⟩,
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
     ⟨⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (16 : K) ≠ 0)) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (3 : K) ≠ 0)) hs) hc2) hc2) hc2) hc2) hc2) hv_nz1)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (16 : K) ≠ 0)) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (3 : K) ≠ 0)) hs) hc2) hc2) hc2) hc2) hc2) hv_nz1)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (16 : K) ≠ 0)) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (3 : K) ≠ 0)) hs) hc2) hc2) hc2) hc2) hc2) hv_nz1)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-9 : K) ≠ 0)) hs) hs) hc1) hc1) hc1) hv_nz1) (mul_ne_zero (mul_ne_zero ((by norm_num : (16 : K) ≠ 0)) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (9 : K) ≠ 0)) hc1) hc1) hs) hs) hv_nz1) (mul_ne_zero ((by norm_num : (32 : K) ≠ 0)) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (9 : K) ≠ 0)) hc2) hs) hv_nz1) ((by norm_num : (16 : K) ≠ 0))), by b1_om, by b1_om, by b1_eq⟩,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp⟩⟩

set_option linter.unusedVariables false in
set_option maxHeartbeats 2400000 in
private theorem c1b_Bm_gt2_s1b_L3_cond {K : Type u} [Field K] [CharZero K]
    (v₁ v₂ v₃ : ℤ) {c₁ c₂ s : K}
    (hc1 : c₁ ≠ 0) (hc2 : c₂ ≠ 0) (hs : s ≠ 0)
    (hv2 : v₂ ≤ -2)
    (hv3 : v₃ ≠ 0)
    (hlo : -2 * v₂ - 1 < v₃ - v₁)
    (hd3 : v₁ - 2 * v₃ + 1 ≠ 0)
    (hv1ne : v₁ ≠ -1)
    (hv_nz1 : ((v₁ : K) - ((2 : K) * (v₃ : K)) + (1 : K)) ≠ 0)
    (hv_nz2 : (v₃ : K) ≠ 0)
    (hv_nz3 : ((v₁ : K) + (1 : K)) ≠ 0)
    (hs_nz1 : (((18 : K) * s * (v₁ : K)) - ((9 : K) * s * (v₂ : K)) - ((33 : K) * s * (v₃ : K)) + ((9 : K) * s) + ((8 : K) * (v₃ : K))) ≠ 0)
    (hs_nz2 : (((3 : K) * s) - (4 : K)) ≠ 0)
    (hs_nz3 : (((6 : K) * s * (v₁ : K)) - ((3 : K) * s * (v₂ : K)) - ((9 : K) * s * (v₃ : K)) + ((3 : K) * s) + ((32 : K) * (v₁ : K)) + (32 : K)) ≠ 0) :
    B1StepStgCond ⟨.XE (.TL), .XR, .XE (.TL), .XL, .XL, .XE (.TR), .XL, .XL, .XR, .XE (.TE 0), .XL, .XR, .XR, .XE (.TE 0), .XL, .XE (.TE 0)⟩ (v₁) (v₂) (v₃) (c₁) c₂
      ⟨(-v₃), (v₁ - v₃ + 1), (-v₂), (v₁ - v₂)⟩ ⟨(-v₃), (2 * v₁ - 2 * v₃ + 2), (-v₂), (2 * v₁ - v₂ - v₃ + 1)⟩ ⟨(v₁ - v₂ - 2 * v₃), (v₁ - v₂ - v₃), (v₁ - v₂ - v₃ + 1), (v₁ - v₂)⟩
      ⟨⟨1, 0, [(((-(1 : K))) / ((2 : K)))]⟩, ⟨1, 0, [((c₁) / ((3 : K)))]⟩, ⟨1, 0, [(((1 : K)) / (c₂))]⟩, ⟨1, 0, [(((-(2 : K) * c₁)) / ((3 : K) * c₂))]⟩⟩
      ⟨⟨1, 0, [(-(1 : K))]⟩, ⟨1, -1, [(((-(3 : K) * c₁)) / ((16 : K)))]⟩, ⟨1, 1, [((((3 : K) * (v₁ : K) * c₁ * s - (6 : K) * (v₃ : K) * c₁ * s + (3 : K) * c₁ * s)) / ((4 : K) * c₂))]⟩, ⟨1, 0, [((((9 : K) * (v₁ : K) * c₁ * c₁ * s - (18 : K) * (v₃ : K) * c₁ * c₁ * s + (9 : K) * c₁ * c₁ * s)) / ((64 : K) * c₂))]⟩⟩
      ⟨⟨1, 1, [((((9 : K) * (v₁ : K) * c₁ * c₁ * s * s - (18 : K) * (v₃ : K) * c₁ * c₁ * s * s + (9 : K) * c₁ * c₁ * s * s)) / ((32 : K) * c₂))]⟩, ⟨1, 1, [(((c₁ * c₁ * s)) / ((2 : K) * c₂))]⟩, ⟨1, 0, [(((-(9 : K) * (v₁ : K) * c₁ * s + (18 : K) * (v₃ : K) * c₁ * s - (9 : K) * c₁ * s)) / ((16 : K) * c₂))]⟩, ⟨1, 0, [(((-c₁)) / (c₂))]⟩⟩
      ⟨(-v₁ + v₂), (v₂ + 1), (-v₂), (v₁ - v₂)⟩ ⟨(v₁ - v₂ - 2 * v₃), (v₁ + v₂ - v₃ + 2), (v₁ - 2 * v₂ - v₃), (v₁ + 1)⟩ ⟨(v₁ - v₂ - 2 * v₃), (2 * v₁ - v₂ - 2 * v₃ + 1), (v₁ - 2 * v₂ - v₃), (2 * v₁ - 2 * v₂ - v₃)⟩
      ⟨⟨1, 0, [((c₁) / ((3 : K) * c₂))]⟩,
       ⟨1, 0, [(((-(9 : K) * (v₁ : K) * c₁ * c₁ * s + (18 : K) * (v₃ : K) * c₁ * c₁ * s - (9 : K) * c₁ * c₁ * s)) / ((64 : K) * c₂))]⟩,
       ⟨1, 1, [(((-(9 : K) * (v₁ : K) * c₁ * c₁ * c₁ * s * s + (18 : K) * (v₃ : K) * c₁ * c₁ * c₁ * s * s - (9 : K) * c₁ * c₁ * c₁ * s * s)) / ((32 : K) * c₂ * c₂))]⟩,
       ⟨1, 0, [(((1 : K)) / ((2 : K)))]⟩,
       ⟨1, 1, [((((9 : K) * (v₁ : K) * c₁ * c₁ * s * s - (18 : K) * (v₃ : K) * c₁ * c₁ * s * s + (9 : K) * c₁ * c₁ * s * s)) / ((32 : K) * c₂ * c₂))]⟩,
       ⟨1, 1, [((((3 : K) * (v₁ : K) * c₁ * c₁ * s - (6 : K) * (v₃ : K) * c₁ * c₁ * s + (3 : K) * c₁ * c₁ * s)) / ((8 : K) * c₂ * c₂))]⟩,
       ⟨1, 0, [((((3 : K) * (v₁ : K) * c₁ * c₁ * s - (6 : K) * (v₃ : K) * c₁ * c₁ * s + (3 : K) * c₁ * c₁ * s)) / ((8 : K) * c₂ * c₂))]⟩,
       ⟨1, 0, [(((-(9 : K) * (v₁ : K) * c₁ * c₁ * c₁ * s + (18 : K) * (v₃ : K) * c₁ * c₁ * c₁ * s - (9 : K) * c₁ * c₁ * c₁ * s)) / ((64 : K) * c₂ * c₂))]⟩,
       ⟨1, 1, [(((-(3 : K) * (v₁ : K) * c₁ * c₁ * c₁ * s * s + (6 : K) * (v₃ : K) * c₁ * c₁ * c₁ * s * s - (3 : K) * c₁ * c₁ * c₁ * s * s)) / ((32 : K) * c₂ * c₂))]⟩,
       ⟨1, 1, [((((27 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s - (108 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s + (54 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s + (108 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s - (108 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s + (27 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s)) / ((1024 : K) * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 0, [((((3 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * s - (6 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s + (3 : K) * c₁ * c₁ * c₁ * c₁ * s)) / ((64 : K) * c₂ * c₂))]⟩,
       ⟨1, 1, [((((9 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * s * s - (18 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s * s + (9 : K) * c₁ * c₁ * c₁ * c₁ * s * s)) / ((256 : K) * c₂ * c₂))]⟩,
       ⟨1, 0, [(((-(9 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * s * s + (18 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s * s - (9 : K) * c₁ * c₁ * c₁ * c₁ * s * s)) / ((256 : K) * c₂ * c₂))]⟩,
       ⟨1, 1, [((((27 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s - (108 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s + (54 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s + (108 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s - (108 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s + (27 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s)) / ((2048 : K) * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 0, [(((-c₁)) / ((3 : K)))]⟩,
       ⟨1, 1, [(((-(3 : K) * (v₁ : K) * c₁ * c₁ * c₁ * s * s + (6 : K) * (v₃ : K) * c₁ * c₁ * c₁ * s * s - (3 : K) * c₁ * c₁ * c₁ * s * s)) / ((16 : K) * c₂ * c₂))]⟩,
       ⟨1, -1, [((((8 : K) * c₂ * c₂)) / ((3 : K) * s * c₁ * c₁ * ((v₁ : K) - ((2 : K) * (v₃ : K)) + (1 : K))))]⟩,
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
       ⟨1, 1, [((((9 : K) * (v₁ : K) * c₁ * c₁ * c₁ * s * s - (18 : K) * (v₃ : K) * c₁ * c₁ * c₁ * s * s + (9 : K) * c₁ * c₁ * c₁ * s * s)) / ((32 : K) * c₂ * c₂))]⟩,
       ⟨1, 1, [((((9 : K) * (v₁ : K) * c₁ * c₁ * s * s - (18 : K) * (v₃ : K) * c₁ * c₁ * s * s + (9 : K) * c₁ * c₁ * s * s)) / ((32 : K) * c₂))]⟩,
       ⟨1, 2, [((((27 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s - (108 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s + (54 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s + (108 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s - (108 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s + (27 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s)) / ((512 : K) * c₂ * c₂ * c₂))]⟩,
       ⟨1, 1, [((((3 : K) * (v₁ : K) * c₁ * c₁ * c₁ * s - (6 : K) * (v₃ : K) * c₁ * c₁ * c₁ * s + (3 : K) * c₁ * c₁ * c₁ * s)) / ((8 : K) * c₂ * c₂))]⟩,
       ⟨1, 1, [((((3 : K) * (v₁ : K) * c₁ * c₁ * s - (6 : K) * (v₃ : K) * c₁ * c₁ * s + (3 : K) * c₁ * c₁ * s)) / ((8 : K) * c₂))]⟩,
       ⟨1, 0, [(((-(9 : K) * (v₁ : K) * c₁ * c₁ * c₁ * s + (18 : K) * (v₃ : K) * c₁ * c₁ * c₁ * s - (9 : K) * c₁ * c₁ * c₁ * s)) / ((64 : K) * c₂ * c₂))]⟩,
       ⟨1, 0, [(((-(27 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s + (108 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (54 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (108 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s + (108 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (27 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s)) / ((512 : K) * c₂ * c₂ * c₂))]⟩,
       ⟨1, 0, [((((15 : K) * (v₁ : K) * c₁ * c₁ * c₁ * s - (30 : K) * (v₃ : K) * c₁ * c₁ * c₁ * s + (15 : K) * c₁ * c₁ * c₁ * s)) / ((64 : K) * c₂ * c₂))]⟩,
       ⟨1, 1, [((((81 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s - (486 : K) * (v₁ : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s + (243 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s + (972 : K) * (v₁ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s - (972 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s + (243 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s - (648 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s + (972 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s - (486 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s + (81 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s)) / ((4096 : K) * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 1, [(((-(243 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s + (1458 : K) * (v₁ : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s - (729 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s - (2916 : K) * (v₁ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s + (2916 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s - (729 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s + (1944 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s - (2916 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s + (1458 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s - (243 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s)) / ((16384 : K) * c₂ * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 2, [(((-(729 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s * s + (5832 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s * s - (2916 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s * s - (17496 : K) * (v₁ : K) * (v₁ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s * s + (17496 : K) * (v₁ : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s * s - (4374 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s * s + (23328 : K) * (v₁ : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s * s - (34992 : K) * (v₁ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s * s + (17496 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s * s - (2916 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s * s - (11664 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s * s + (23328 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s * s - (17496 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s * s + (5832 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s * s - (729 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s * s)) / ((131072 : K) * c₂ * c₂ * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 2, [((((729 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s * s * s - (972 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s * s - (5832 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s * s * s + (7776 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s * s + (2916 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s * s * s - (3888 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s * s + (17496 : K) * (v₁ : K) * (v₁ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s * s * s - (23328 : K) * (v₁ : K) * (v₁ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s * s - (17496 : K) * (v₁ : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s * s * s + (23328 : K) * (v₁ : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s * s + (4374 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s * s * s - (5832 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s * s - (23328 : K) * (v₁ : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s * s * s + (31104 : K) * (v₁ : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s * s + (34992 : K) * (v₁ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s * s * s - (46656 : K) * (v₁ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s * s - (17496 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s * s * s + (23328 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s * s + (2916 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s * s * s - (3888 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s * s + (11664 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s * s * s - (15552 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s * s - (23328 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s * s * s + (31104 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s * s + (17496 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s * s * s - (23328 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s * s - (5832 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s * s * s + (7776 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s * s + (729 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s * s * s - (972 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s * s)) / ((262144 : K) * c₂ * c₂ * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 2, [((((81 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s - (486 : K) * (v₁ : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s + (243 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s + (972 : K) * (v₁ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s - (972 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s + (243 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s - (648 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s + (972 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s - (486 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s + (81 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s)) / ((8192 : K) * c₂ * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 2, [(((-(243 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s * s + (324 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s + (1458 : K) * (v₁ : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s * s - (1944 : K) * (v₁ : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s - (729 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s * s + (972 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s - (2916 : K) * (v₁ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s * s + (3888 : K) * (v₁ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s + (2916 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s * s - (3888 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s - (729 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s * s + (972 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s + (1944 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s * s - (2592 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s - (2916 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s * s + (3888 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s + (1458 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s * s - (1944 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s - (243 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s * s + (324 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s)) / ((32768 : K) * c₂ * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 1, [(((-(3 : K) * (v₁ : K) * c₁ * c₁ * s + (6 : K) * (v₃ : K) * c₁ * c₁ * s - (3 : K) * c₁ * c₁ * s)) / ((8 : K) * c₂))]⟩,
       ⟨1, 1, [((((3 : K) * (v₁ : K) * c₁ * c₁ * s * s - (4 : K) * (v₁ : K) * c₁ * c₁ * s - (6 : K) * (v₃ : K) * c₁ * c₁ * s * s + (8 : K) * (v₃ : K) * c₁ * c₁ * s + (3 : K) * c₁ * c₁ * s * s - (4 : K) * c₁ * c₁ * s)) / ((16 : K) * c₂))]⟩,
       ⟨1, 1, [(((-(3 : K) * s + (4 : K))) / ((6 : K)))]⟩,
       ⟨1, -1, [(((-(8 : K) * c₂)) / ((3 : K) * s * c₁ * c₁ * ((v₁ : K) - ((2 : K) * (v₃ : K)) + (1 : K))))]⟩,
       ⟨1, -1, [((((16 : K) * c₂)) / (((v₁ : K) - ((2 : K) * (v₃ : K)) + (1 : K)) * s * c₁ * c₁ * (((3 : K) * s) - (4 : K))))]⟩,
       ⟨1, -1, [(((-(6 : K))) / ((((3 : K) * s) - (4 : K))))]⟩,
       ⟨⟨1, -1, [(((-(4 : K) * c₂)) / ((3 : K) * s * c₁ * c₁ * ((v₁ : K) - ((2 : K) * (v₃ : K)) + (1 : K))))]⟩, ⟨1, -1, [(((-(16 : K) * c₂)) / ((3 : K) * ((v₁ : K) - ((2 : K) * (v₃ : K)) + (1 : K)) * c₁ * s * (((3 : K) * s) - (4 : K))))]⟩, ⟨1, 0, [(((-(3 : K) * s)) / ((4 : K) * c₂))]⟩, ⟨1, 0, [(((-(3 : K) * c₁ * s)) / (c₂ * (((3 : K) * s) - (4 : K))))]⟩⟩,
       ⟨⟨1, 1, [(((-(3 : K) * (v₁ : K) * c₁ * c₁ * s + (6 : K) * (v₃ : K) * c₁ * c₁ * s - (3 : K) * c₁ * c₁ * s)) / ((8 : K) * c₂))]⟩, ⟨1, -1, [((((6 : K) * c₂)) / ((((3 : K) * s) - (4 : K))))]⟩, ⟨1, 1, [((((3 : K) * (v₁ : K) * c₁ * c₁ * s - (6 : K) * (v₃ : K) * c₁ * c₁ * s + (3 : K) * c₁ * c₁ * s)) / ((8 : K) * c₂ * c₂))]⟩, ⟨1, -1, [(((-(6 : K))) / ((((3 : K) * s) - (4 : K))))]⟩⟩,
       ⟨⟨1, 1, [((((3 : K) * (v₁ : K) * c₁ * c₁ * s * s - (4 : K) * (v₁ : K) * c₁ * c₁ * s - (6 : K) * (v₃ : K) * c₁ * c₁ * s * s + (8 : K) * (v₃ : K) * c₁ * c₁ * s + (3 : K) * c₁ * c₁ * s * s - (4 : K) * c₁ * c₁ * s)) / ((16 : K) * c₂))]⟩, ⟨1, 1, [(((-(9 : K) * (v₁ : K) * c₁ * c₁ * c₁ * s * s + (12 : K) * (v₁ : K) * c₁ * c₁ * c₁ * s + (18 : K) * (v₃ : K) * c₁ * c₁ * c₁ * s * s - (24 : K) * (v₃ : K) * c₁ * c₁ * c₁ * s - (9 : K) * c₁ * c₁ * c₁ * s * s + (12 : K) * c₁ * c₁ * c₁ * s)) / ((128 : K) * c₂))]⟩, ⟨1, 1, [(((-(3 : K) * (v₁ : K) * c₁ * c₁ * s * s + (4 : K) * (v₁ : K) * c₁ * c₁ * s + (6 : K) * (v₃ : K) * c₁ * c₁ * s * s - (8 : K) * (v₃ : K) * c₁ * c₁ * s - (3 : K) * c₁ * c₁ * s * s + (4 : K) * c₁ * c₁ * s)) / ((16 : K) * c₂ * c₂))]⟩, ⟨1, 1, [((((9 : K) * (v₁ : K) * c₁ * c₁ * c₁ * s * s - (12 : K) * (v₁ : K) * c₁ * c₁ * c₁ * s - (18 : K) * (v₃ : K) * c₁ * c₁ * c₁ * s * s + (24 : K) * (v₃ : K) * c₁ * c₁ * c₁ * s + (9 : K) * c₁ * c₁ * c₁ * s * s - (12 : K) * c₁ * c₁ * c₁ * s)) / ((128 : K) * c₂ * c₂))]⟩⟩⟩ := by
  dsimp (config := { zeta := true, beta := true, iota := true, proj := true }) only [B1StepStgCond]
  try generalize h__d6 : (((6 : K) * s * (v₁ : K)) - ((3 : K) * s * (v₂ : K)) - ((9 : K) * s * (v₃ : K)) + ((3 : K) * s) + ((32 : K) * (v₁ : K)) + (32 : K)) = d__6 at *
  try generalize h__d4 : (((18 : K) * s * (v₁ : K)) - ((9 : K) * s * (v₂ : K)) - ((33 : K) * s * (v₃ : K)) + ((9 : K) * s) + ((8 : K) * (v₃ : K))) = d__4 at *
  try generalize h__d1 : ((v₁ : K) - ((2 : K) * (v₃ : K)) + (1 : K)) = d__1 at *
  try generalize h__d5 : (((3 : K) * s) - (4 : K)) = d__5 at *
  try generalize h__d3 : ((v₁ : K) + (1 : K)) = d__3 at *
  refine ⟨⟨by omega, by omega, by omega, by omega, by omega, by omega,
      by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
      by omega, by omega, by omega, by omega⟩,
     ⟨by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (9 : K) ≠ 0)) hc1) hc1) hs) hs) hv_nz1) (mul_ne_zero (mul_ne_zero ((by norm_num : (32 : K) ≠ 0)) hc2) hc2))⟩, by b1_jp,
      (by b1_om), by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (3 : K) ≠ 0)) hs) hc1) hc1) hv_nz1) (mul_ne_zero (mul_ne_zero ((by norm_num : (8 : K) ≠ 0)) hc2) hc2))⟩, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-9 : K) ≠ 0)) hs) hs) hc1) hc1) hc1) hc1) hv_nz1) (mul_ne_zero (mul_ne_zero ((by norm_num : (256 : K) ≠ 0)) hc2) hc2))⟩, by b1_jp,
      (by b1_om), by b1_jp⟩,
     ⟨⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (27 : K) ≠ 0)) hs) hs) hs) hc1) hc1) hc1) hc1) hc1) hc1) hv_nz1) hv_nz1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (2048 : K) ≠ 0)) hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (27 : K) ≠ 0)) hs) hs) hs) hc1) hc1) hc1) hc1) hc1) hc1) hv_nz1) hv_nz1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (2048 : K) ≠ 0)) hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (27 : K) ≠ 0)) hs) hs) hs) hc1) hc1) hc1) hc1) hc1) hc1) hv_nz1) hv_nz1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (2048 : K) ≠ 0)) hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-3 : K) ≠ 0)) hs) hs) hc1) hc1) hc1) hv_nz1) (mul_ne_zero (mul_ne_zero ((by norm_num : (32 : K) ≠ 0)) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-3 : K) ≠ 0)) hs) hs) hc1) hc1) hc1) hv_nz1) (mul_ne_zero (mul_ne_zero ((by norm_num : (32 : K) ≠ 0)) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      by b1_jp,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-9 : K) ≠ 0)) hs) hc1) hc1) hc1) hv_nz1) (mul_ne_zero (mul_ne_zero ((by norm_num : (64 : K) ≠ 0)) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩⟩,
     ⟨by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev⟩,
     ⟨by b1_jp, (by b1_om), by b1_jp, by b1_jp,
      by b1_jp, (by b1_om), by b1_jp,
      by b1_jp, by b1_jp, ⟨by b1_om, by b1_om, by b1_om, by b1_zto, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (15 : K) ≠ 0)) hs) hc1) hc1) hc1) hv_nz1) (mul_ne_zero (mul_ne_zero ((by norm_num : (64 : K) ≠ 0)) hc2) hc2))⟩, by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_zto, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (243 : K) ≠ 0)) hv_nz1) hv_nz1) hv_nz1) hv_nz1) hs) hs) hs) hs) hs) hc1) hc1) hc1) hc1) hc1) hc1) hc1) hc1) hc1) hc1) hs_nz2) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (262144 : K) ≠ 0)) hc2) hc2) hc2) hc2) hc2) hc2))⟩, by b1_jp,
      (by b1_om), by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_zto, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-81 : K) ≠ 0)) hv_nz1) hv_nz1) hv_nz1) hs) hs) hs) hs) hc1) hc1) hc1) hc1) hc1) hc1) hc1) hc1) hs_nz2) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (32768 : K) ≠ 0)) hc2) hc2) hc2) hc2) hc2))⟩, by b1_jp⟩,
     ⟨⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (243 : K) ≠ 0)) hs) hs) hs) hs) hc1) hc1) hc1) hc1) hc1) hc1) hc1) hc1) hv_nz1) hv_nz1) hv_nz1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (16384 : K) ≠ 0)) hc2) hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (243 : K) ≠ 0)) hs) hs) hs) hs) hc1) hc1) hc1) hc1) hc1) hc1) hc1) hc1) hv_nz1) hv_nz1) hv_nz1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (16384 : K) ≠ 0)) hc2) hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (243 : K) ≠ 0)) hs) hs) hs) hs) hc1) hc1) hc1) hc1) hc1) hc1) hc1) hc1) hv_nz1) hv_nz1) hv_nz1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (16384 : K) ≠ 0)) hc2) hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-3 : K) ≠ 0)) hs) hc1) hc1) hv_nz1) (mul_ne_zero ((by norm_num : (8 : K) ≠ 0)) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hv_nz1) hs) hc1) hc1) hs_nz2) (mul_ne_zero ((by norm_num : (16 : K) ≠ 0)) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero ((by norm_num : (-1 : K) ≠ 0)) hs_nz2) ((by norm_num : (6 : K) ≠ 0))), by b1_om, by b1_om, by b1_eq⟩,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp⟩⟩

set_option linter.unusedVariables false in
set_option maxHeartbeats 2400000 in
private theorem c1b_Bm_gt2_s1b_R0_cond {K : Type u} [Field K] [CharZero K]
    (v₁ v₂ v₃ : ℤ) {c₁ c₂ s : K}
    (hc1 : c₁ ≠ 0) (hc2 : c₂ ≠ 0) (hs : s ≠ 0)
    (hv2 : v₂ ≤ -2)
    (hv3 : v₃ ≠ 0)
    (hlo : -2 * v₂ - 1 < v₃ - v₁)
    (hd3 : v₁ - 2 * v₃ + 1 ≠ 0)
    (hv1ne : v₁ ≠ -1)
    (hv_nz1 : ((v₁ : K) - ((2 : K) * (v₃ : K)) + (1 : K)) ≠ 0)
    (hv_nz2 : (v₃ : K) ≠ 0)
    (hv_nz3 : ((v₁ : K) + (1 : K)) ≠ 0)
    (hs_nz1 : (((18 : K) * s * (v₁ : K)) - ((9 : K) * s * (v₂ : K)) - ((33 : K) * s * (v₃ : K)) + ((9 : K) * s) + ((8 : K) * (v₃ : K))) ≠ 0)
    (hs_nz2 : (((3 : K) * s) - (4 : K)) ≠ 0)
    (hs_nz3 : (((6 : K) * s * (v₁ : K)) - ((3 : K) * s * (v₂ : K)) - ((9 : K) * s * (v₃ : K)) + ((3 : K) * s) + ((32 : K) * (v₁ : K)) + (32 : K)) ≠ 0) :
    B1StepStgCond ⟨.XE (.TL), .XR, .XE (.TL), .XL, .XL, .XE (.TR), .XL, .XL, .XL, .XE (.TE 0), .XL, .XR, .XR, .XL, .XE (.TE 0), .XL⟩ (v₁) (v₂) (v₃) (c₁) c₂
      ⟨(-v₁ - 1), 0, (-v₂), (v₁ - v₂)⟩ ⟨(-v₁ - 1), 0, (-v₂), (v₁ - v₂)⟩ ⟨(-v₁ - 1), 0, (-v₂), (v₁ - v₂)⟩
      ⟨⟨4, 1, [(2 : K)]⟩, ⟨2, 1, [(-c₁)]⟩, ⟨4, 0, [(((1 : K)) / (c₂))]⟩, ⟨2, 0, [(((-c₁)) / ((2 : K) * c₂))]⟩⟩
      ⟨⟨4, 1, [(3 : K)]⟩, ⟨2, 1, [(((-(3 : K) * c₁)) / ((2 : K)))]⟩, ⟨4, 0, [(((1 : K)) / (c₂))]⟩, ⟨2, 0, [(((-c₁)) / ((2 : K) * c₂))]⟩⟩
      ⟨⟨4, 1, [(3 : K)]⟩, ⟨2, 1, [(-c₁)]⟩, ⟨4, 0, [(((2 : K)) / (c₂))]⟩, ⟨2, 0, [(((-(2 : K) * c₁)) / ((3 : K) * c₂))]⟩⟩
      ⟨(-2 * v₁ + v₃ - 2), (-v₁ + v₃ - 1), (-v₁ - v₂ + v₃ - 1), (-v₂ + v₃ - 1)⟩ ⟨(-v₃), (v₁ + v₂ - v₃ + 2), (-2 * v₂ - 1), (v₁ - v₂)⟩ ⟨(-v₃), (v₁ - v₃ + 1), (-v₂), (v₁ - v₂)⟩
      ⟨⟨2, 1, [(((-c₁)) / (c₂))]⟩,
       ⟨2, 1, [(((-(3 : K) * c₁)) / ((2 : K) * c₂))]⟩,
       ⟨2, 1, [(((-(2 : K) * c₁)) / (c₂))]⟩,
       ⟨2, 2, [(6 : K)]⟩,
       ⟨2, 1, [(((3 : K)) / (c₂)), (((-(2 : K) * c₁)) / (c₂))]⟩,
       ⟨2, 1, [(((-(4 : K) * c₁)) / ((3 : K) * c₂ * c₂))]⟩,
       ⟨2, 0, [(((-c₁)) / (c₂ * c₂)), ((((2 : K) * c₁ * c₁)) / ((3 : K) * c₂ * c₂))]⟩,
       ⟨2, 0, [(((c₁ * c₁)) / ((3 : K) * c₂ * c₂))]⟩,
       ⟨2, 3, [(((-(9 : K) * c₁)) / (c₂))]⟩,
       ⟨2, 1, [(((-c₁ * c₁ * c₁)) / ((2 : K) * c₂ * c₂ * c₂))]⟩,
       ⟨2, 2, [(((-c₁ * c₁ * c₁)) / (c₂ * c₂))]⟩,
       ⟨2, 3, [((((3 : K) * c₁ * c₁)) / (c₂))]⟩,
       ⟨2, 2, [(((-(9 : K) * c₁ * c₁)) / ((4 : K) * c₂)), (((-(3 : K) * c₁ * c₁ * c₁)) / ((2 : K) * c₂))]⟩,
       ⟨2, 3, [(((-(3 : K) * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂))]⟩,
       ⟨2, 2, [(-(3 : K) * c₁)]⟩,
       ⟨2, 1, [(((-(3 : K) * c₁)) / ((2 : K) * c₂))]⟩,
       ⟨2, -1, [(((-(3 : K) * c₂ * c₂)) / ((4 : K) * c₁)), (((-c₂ * c₂)) / ((2 : K)))]⟩,
       ⟨2, 0, [(((-c₁)) / ((3 : K)))]⟩,
       ⟨2, 0, [(1 : K), (((-(2 : K) * c₁)) / ((3 : K)))]⟩,
       ⟨2, 0, [(1 : K), ((((2 : K) * c₁)) / ((3 : K)))]⟩,
       ⟨2, 0, [(1 : K), (((-(2 : K) * c₁)) / ((3 : K)))]⟩,
       ⟨2, 0, [c₁, (((-(2 : K) * (v₁ : K) * c₁ * c₁)) / ((3 : K)))]⟩,
       ⟨1, 0, [c₂]⟩,
       ⟨1, 0, [(1 : K)]⟩,
       ⟨1, 0, [c₁]⟩,
       ⟨1, 0, [c₂]⟩,
       ⟨2, 0, [(1 : K), ((((2 : K) * (v₃ : K) * c₁)) / ((3 : K)))]⟩,
       ⟨2, 0, [c₁, (((-(2 : K) * (v₁ : K) * c₁ * c₁)) / ((3 : K)))]⟩,
       ⟨2, 0, [c₂, (((-(2 : K) * (v₂ : K) * c₁ * c₂)) / ((3 : K)))]⟩,
       ⟨2, 0, [(1 : K), (((-(2 : K) * (v₃ : K) * c₁)) / ((3 : K)))]⟩,
       ⟨2, 1, [((((3 : K) * c₁)) / (c₂)), (((-(2 : K) * (v₁ : K) * c₁ * c₁ - (2 : K) * c₁ * c₁)) / (c₂))]⟩,
       ⟨1, 1, [(3 : K)]⟩,
       ⟨1, 2, [((((9 : K) * c₁)) / ((2 : K) * c₂))]⟩,
       ⟨1, 1, [(((-(4 : K) * c₁ * c₁)) / ((3 : K) * c₂ * c₂))]⟩,
       ⟨2, 0, [(1 : K)]⟩,
       ⟨2, 0, [(((c₁ * c₁)) / ((3 : K) * c₂ * c₂)), (((-(2 : K) * (v₃ : K) * c₁ * c₁ * c₁)) / ((9 : K) * c₂ * c₂))]⟩,
       ⟨2, 0, [(((-c₁ * c₁ * c₁)) / ((3 : K) * c₂ * c₂ * c₂)), ((((2 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (2 : K) * c₁ * c₁ * c₁ * c₁)) / ((9 : K) * c₂ * c₂ * c₂))]⟩,
       ⟨2, 0, [(((-(2 : K) * c₁ * c₁)) / ((3 : K) * c₂ * c₂)), ((((2 : K) * (v₁ : K) * c₁ * c₁ * c₁ + (2 : K) * c₁ * c₁ * c₁)) / ((3 : K) * c₂ * c₂))]⟩,
       ⟨2, 0, [(((c₁ * c₁ * c₁)) / ((3 : K) * c₂ * c₂ * c₂)), (((-(2 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (2 : K) * c₁ * c₁ * c₁ * c₁)) / ((9 : K) * c₂ * c₂ * c₂))]⟩,
       ⟨2, 1, [(((-c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂ * c₂)), ((((2 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (2 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (2 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (4 : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / ((3 : K) * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨2, 1, [(((-c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂ * c₂)), ((((2 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (2 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (4 : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / ((3 : K) * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨2, 1, [(((-c₁ * c₁ * c₁ * c₁)) / ((2 : K) * c₂ * c₂ * c₂ * c₂)), ((((v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + c₁ * c₁ * c₁ * c₁ * c₁)) / ((3 : K) * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨2, 1, [(((-(5 : K) * c₁ * c₁ * c₁)) / ((2 : K) * c₂ * c₂ * c₂)), ((((10 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ - (3 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ + (10 : K) * c₁ * c₁ * c₁ * c₁)) / ((3 : K) * c₂ * c₂ * c₂))]⟩,
       ⟨2, 1, [(((-(5 : K) * c₁ * c₁ * c₁)) / ((2 : K) * c₂ * c₂ * c₂)), ((((10 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ - (3 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ + (10 : K) * c₁ * c₁ * c₁ * c₁)) / ((3 : K) * c₂ * c₂ * c₂))]⟩,
       ⟨2, 0, [(-(1 : K)), ((((2 : K) * (v₃ : K) * c₁)) / ((3 : K)))]⟩,
       ⟨2, 0, [(((-(1 : K))) / ((2 : K))), (((-(v₁ : K) * c₁ + (v₃ : K) * c₁ - c₁)) / ((3 : K)))]⟩,
       ⟨2, 0, [(((-(5 : K) * c₂)) / ((2 : K) * c₁)), ((((5 : K) * (v₁ : K) * c₂ - (5 : K) * (v₂ : K) * c₂ + (2 : K) * (v₃ : K) * c₂)) / ((3 : K)))]⟩,
       ⟨2, 0, [(-(1 : K)), (((-(2 : K) * (v₃ : K) * c₁)) / ((3 : K)))]⟩,
       ⟨2, 0, [(-(2 : K)), ((((4 : K) * (v₁ : K) * c₁ - (4 : K) * (v₃ : K) * c₁ + (4 : K) * c₁)) / ((3 : K)))]⟩,
       ⟨2, 0, [(((-(2 : K) * c₁)) / ((5 : K) * c₂)), (((-(20 : K) * (v₁ : K) * c₁ * c₁ + (20 : K) * (v₂ : K) * c₁ * c₁ - (8 : K) * (v₃ : K) * c₁ * c₁)) / ((75 : K) * c₂))]⟩,
       ⟨⟨2, 2, [(-(6 : K)), (-(4 : K) * (v₃ : K) * c₁)]⟩, ⟨2, 2, [((6 : K) * c₁), (-(4 : K) * (v₁ : K) * c₁ * c₁ + (4 : K) * (v₃ : K) * c₁ * c₁ - (4 : K) * c₁ * c₁)]⟩, ⟨2, 1, [(((-(3 : K))) / (c₂)), (((-(2 : K) * (v₃ : K) * c₁ + (2 : K) * c₁)) / (c₂))]⟩, ⟨2, 1, [((((3 : K) * c₁)) / (c₂)), (((-(2 : K) * (v₁ : K) * c₁ * c₁ + (2 : K) * (v₃ : K) * c₁ * c₁ - (2 : K) * c₁ * c₁)) / (c₂))]⟩⟩,
       ⟨⟨2, 0, [(-(1 : K)), ((((2 : K) * (v₃ : K) * c₁)) / ((3 : K)))]⟩, ⟨2, -1, [(((-(3 : K) * c₂)) / ((10 : K))), (((-(5 : K) * (v₁ : K) * c₁ * c₂ + (5 : K) * (v₂ : K) * c₁ * c₂ + (3 : K) * (v₃ : K) * c₁ * c₂ - (5 : K) * c₁ * c₂)) / ((25 : K)))]⟩, ⟨2, 1, [(((-(4 : K) * c₁)) / ((3 : K) * c₂ * c₂))]⟩, ⟨2, 0, [(((-(2 : K) * c₁)) / ((5 : K) * c₂)), (((-(20 : K) * (v₁ : K) * c₁ * c₁ + (20 : K) * (v₂ : K) * c₁ * c₁ - (8 : K) * (v₃ : K) * c₁ * c₁)) / ((75 : K) * c₂))]⟩⟩,
       ⟨⟨2, 0, [(((-(1 : K))) / ((2 : K))), (((-(v₁ : K) * c₁ + (v₃ : K) * c₁ - c₁)) / ((3 : K)))]⟩, ⟨2, 0, [((c₁) / ((6 : K))), ((((v₁ : K) * c₁ * c₁ - (v₃ : K) * c₁ * c₁ + c₁ * c₁)) / ((9 : K)))]⟩, ⟨2, 0, [(((5 : K)) / ((2 : K) * c₂)), (((-(5 : K) * (v₁ : K) * c₁ + (5 : K) * (v₂ : K) * c₁ - (2 : K) * (v₃ : K) * c₁ - (5 : K) * c₁)) / ((3 : K) * c₂))]⟩, ⟨2, 0, [(((-(5 : K) * c₁)) / ((6 : K) * c₂)), ((((5 : K) * (v₁ : K) * c₁ * c₁ - (5 : K) * (v₂ : K) * c₁ * c₁ + (2 : K) * (v₃ : K) * c₁ * c₁)) / ((9 : K) * c₂))]⟩⟩⟩ := by
  dsimp (config := { zeta := true, beta := true, iota := true, proj := true }) only [B1StepStgCond]
  try generalize h__d6 : (((6 : K) * s * (v₁ : K)) - ((3 : K) * s * (v₂ : K)) - ((9 : K) * s * (v₃ : K)) + ((3 : K) * s) + ((32 : K) * (v₁ : K)) + (32 : K)) = d__6 at *
  try generalize h__d4 : (((18 : K) * s * (v₁ : K)) - ((9 : K) * s * (v₂ : K)) - ((33 : K) * s * (v₃ : K)) + ((9 : K) * s) + ((8 : K) * (v₃ : K))) = d__4 at *
  try generalize h__d1 : ((v₁ : K) - ((2 : K) * (v₃ : K)) + (1 : K)) = d__1 at *
  try generalize h__d5 : (((3 : K) * s) - (4 : K)) = d__5 at *
  try generalize h__d3 : ((v₁ : K) + (1 : K)) = d__3 at *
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
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_zto, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-5 : K) ≠ 0)) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (2 : K) ≠ 0)) hc2) hc2) hc2))⟩, by b1_jp,
      (by b1_om), by b1_jp⟩,
     ⟨⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (by norm_num : (-1 : K) ≠ 0), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero ((by norm_num : (-1 : K) ≠ 0)) ((by norm_num : (2 : K) ≠ 0))), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero ((by norm_num : (-5 : K) ≠ 0)) hc2) (mul_ne_zero ((by norm_num : (2 : K) ≠ 0)) hc1)), by b1_om, by b1_om, by b1_eq⟩,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp⟩⟩

set_option linter.unusedVariables false in
set_option maxHeartbeats 2400000 in
private theorem c1b_Bm_gt2_s1b_R1_cond {K : Type u} [Field K] [CharZero K]
    (v₁ v₂ v₃ : ℤ) {c₁ c₂ s : K}
    (hc1 : c₁ ≠ 0) (hc2 : c₂ ≠ 0) (hs : s ≠ 0)
    (hv2 : v₂ ≤ -2)
    (hv3 : v₃ ≠ 0)
    (hlo : -2 * v₂ - 1 < v₃ - v₁)
    (hd3 : v₁ - 2 * v₃ + 1 ≠ 0)
    (hv1ne : v₁ ≠ -1)
    (hv_nz1 : ((v₁ : K) - ((2 : K) * (v₃ : K)) + (1 : K)) ≠ 0)
    (hv_nz2 : (v₃ : K) ≠ 0)
    (hv_nz3 : ((v₁ : K) + (1 : K)) ≠ 0)
    (hs_nz1 : (((18 : K) * s * (v₁ : K)) - ((9 : K) * s * (v₂ : K)) - ((33 : K) * s * (v₃ : K)) + ((9 : K) * s) + ((8 : K) * (v₃ : K))) ≠ 0)
    (hs_nz2 : (((3 : K) * s) - (4 : K)) ≠ 0)
    (hs_nz3 : (((6 : K) * s * (v₁ : K)) - ((3 : K) * s * (v₂ : K)) - ((9 : K) * s * (v₃ : K)) + ((3 : K) * s) + ((32 : K) * (v₁ : K)) + (32 : K)) ≠ 0) :
    B1StepStgCond ⟨.XE (.TL), .XR, .XE (.TL), .XL, .XL, .XE (.TR), .XL, .XL, .XL, .XE (.TE 0), .XL, .XR, .XR, .XE (.TE 0), .XE (.TE 0), .XE (.TE 0)⟩ (v₁) (v₂) (v₃) (c₁) c₂
      ⟨(-v₁ - 1), 0, (-v₂), (v₁ - v₂)⟩ ⟨(-v₁ - 1), 0, (-v₂), (v₁ - v₂)⟩ ⟨(-v₃), (v₁ - v₃ + 1), (-v₂), (v₁ - v₂)⟩
      ⟨⟨4, 1, [s]⟩, ⟨2, 1, [(((-c₁ * s)) / ((3 : K)))]⟩, ⟨4, 0, [(((2 : K)) / (c₂))]⟩, ⟨2, 0, [(((-(2 : K) * c₁)) / ((3 : K) * c₂))]⟩⟩
      ⟨⟨4, 1, [(1 : K)]⟩, ⟨2, 1, [(((-c₁)) / ((4 : K)))]⟩, ⟨4, 0, [(((3 : K)) / (c₂))]⟩, ⟨2, 0, [(((-(3 : K) * c₁)) / ((4 : K) * c₂))]⟩⟩
      ⟨⟨2, 0, [(((-(1 : K))) / ((2 : K))), (((-(v₁ : K) * c₁ + (v₃ : K) * c₁ - c₁)) / ((3 : K)))]⟩, ⟨2, 0, [((c₁) / ((6 : K))), ((((v₁ : K) * c₁ * c₁ - (v₃ : K) * c₁ * c₁ + c₁ * c₁)) / ((9 : K)))]⟩, ⟨2, 0, [(((5 : K)) / ((2 : K) * c₂)), (((-(5 : K) * (v₁ : K) * c₁ + (5 : K) * (v₂ : K) * c₁ - (2 : K) * (v₃ : K) * c₁ - (5 : K) * c₁)) / ((3 : K) * c₂))]⟩, ⟨2, 0, [(((-(5 : K) * c₁)) / ((6 : K) * c₂)), ((((5 : K) * (v₁ : K) * c₁ * c₁ - (5 : K) * (v₂ : K) * c₁ * c₁ + (2 : K) * (v₃ : K) * c₁ * c₁)) / ((9 : K) * c₂))]⟩⟩
      ⟨(-2 * v₁ + v₃ - 2), (-v₁ + v₃ - 1), (-v₂), (v₁ - v₂)⟩ ⟨(-v₃), (v₁ + v₂ - v₃ + 2), (-2 * v₂ - 1), (v₁ - v₂)⟩ ⟨(-v₃), (v₁ - v₃ + 1), (-v₂), (v₁ - v₂)⟩
      ⟨⟨2, 1, [(((-(2 : K) * c₁ * s)) / ((3 : K) * c₂))]⟩,
       ⟨2, 1, [(((-(3 : K) * c₁)) / ((4 : K) * c₂))]⟩,
       ⟨2, 0, [((((5 : K) * c₁)) / ((12 : K) * c₂)), ((((5 : K) * (v₂ : K) * c₁ * c₁ - (7 : K) * (v₃ : K) * c₁ * c₁ + (5 : K) * c₁ * c₁)) / ((18 : K) * c₂))]⟩,
       ⟨2, 2, [s]⟩,
       ⟨2, 0, [(((-(1 : K))) / (c₂)), (((-(4 : K) * (v₁ : K) * c₁ + (4 : K) * (v₃ : K) * c₁ + (3 : K) * c₁ * s - (4 : K) * c₁)) / ((6 : K) * c₂))]⟩,
       ⟨2, 1, [(((-(5 : K) * c₁ * s)) / ((2 : K) * c₂ * c₂)), ((((5 : K) * (v₁ : K) * c₁ * c₁ * s - (5 : K) * (v₂ : K) * c₁ * c₁ * s + (2 : K) * (v₃ : K) * c₁ * c₁ * s)) / ((3 : K) * c₂ * c₂))]⟩,
       ⟨2, 0, [(((-(5 : K) * c₁)) / ((3 : K) * c₂ * c₂)), ((((20 : K) * (v₁ : K) * c₁ * c₁ - (20 : K) * (v₂ : K) * c₁ * c₁ + (8 : K) * (v₃ : K) * c₁ * c₁ + (15 : K) * c₁ * c₁ * s + (20 : K) * c₁ * c₁)) / ((18 : K) * c₂ * c₂))]⟩,
       ⟨2, 0, [((((5 : K) * c₁ * c₁)) / ((8 : K) * c₂ * c₂)), (((-(5 : K) * (v₁ : K) * c₁ * c₁ * c₁ + (5 : K) * (v₂ : K) * c₁ * c₁ * c₁ - (2 : K) * (v₃ : K) * c₁ * c₁ * c₁)) / ((12 : K) * c₂ * c₂))]⟩,
       ⟨2, 2, [(((c₁ * s)) / ((3 : K) * c₂)), ((((2 : K) * (v₁ : K) * c₁ * c₁ * s - (2 : K) * (v₃ : K) * c₁ * c₁ * s + (2 : K) * c₁ * c₁ * s)) / ((9 : K) * c₂))]⟩,
       ⟨2, 0, [((((5 : K) * c₁ * c₁ * c₁)) / ((24 : K) * c₂ * c₂ * c₂)), ((((5 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (7 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ + (5 : K) * c₁ * c₁ * c₁ * c₁)) / ((36 : K) * c₂ * c₂ * c₂))]⟩,
       ⟨2, 2, [(((-(5 : K) * c₁ * c₁ * c₁ * s)) / ((24 : K) * c₂ * c₂)), ((((5 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * s - (5 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s + (2 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s)) / ((36 : K) * c₂ * c₂))]⟩,
       ⟨2, 2, [(((-c₁ * c₁ * s)) / ((8 : K) * c₂)), (((-(v₁ : K) * c₁ * c₁ * c₁ * s + (v₃ : K) * c₁ * c₁ * c₁ * s - c₁ * c₁ * c₁ * s)) / ((12 : K) * c₂))]⟩,
       ⟨2, 1, [(((c₁ * c₁)) / ((12 : K) * c₂)), ((((4 : K) * (v₁ : K) * c₁ * c₁ * c₁ - (4 : K) * (v₃ : K) * c₁ * c₁ * c₁ + (3 : K) * c₁ * c₁ * c₁ * s + (4 : K) * c₁ * c₁ * c₁)) / ((72 : K) * c₂))]⟩,
       ⟨2, 2, [((((5 : K) * c₁ * c₁ * c₁ * s)) / ((24 : K) * c₂ * c₂ * c₂)), ((((5 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s - (7 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s + (5 : K) * c₁ * c₁ * c₁ * c₁ * s)) / ((36 : K) * c₂ * c₂ * c₂))]⟩,
       ⟨2, 2, [(((-c₁ * s)) / ((3 : K)))]⟩,
       ⟨2, 0, [((c₁) / ((3 : K) * c₂)), ((((2 : K) * (v₁ : K) * c₁ * c₁ - (2 : K) * (v₃ : K) * c₁ * c₁ + (2 : K) * c₁ * c₁)) / ((9 : K) * c₂))]⟩,
       ⟨2, -1, [(((-(2 : K) * c₂ * c₂)) / ((5 : K) * c₁ * s)), (((-(20 : K) * (v₁ : K) * c₂ * c₂ + (20 : K) * (v₂ : K) * c₂ * c₂ - (8 : K) * (v₃ : K) * c₂ * c₂ - (15 : K) * c₂ * c₂ * s)) / ((75 : K) * s))]⟩,
       ⟨2, 0, [(((-(3 : K) * c₁)) / ((8 : K)))]⟩,
       ⟨2, 0, [(1 : K), (((-c₁ * s)) / ((2 : K)))]⟩,
       ⟨2, 0, [(1 : K), (((c₁ * s)) / ((2 : K)))]⟩,
       ⟨2, 0, [(1 : K), (((-(3 : K) * c₁ * s - (4 : K) * c₁)) / ((6 : K)))]⟩,
       ⟨2, 0, [c₁, (((-(v₁ : K) * c₁ * c₁ * s)) / ((2 : K)))]⟩,
       ⟨2, 0, [c₂, (((-(v₂ : K) * c₁ * c₂ * s)) / ((2 : K)))]⟩,
       ⟨1, 0, [(1 : K)]⟩,
       ⟨1, 0, [c₁]⟩,
       ⟨1, 0, [c₂]⟩,
       ⟨2, 0, [(1 : K), ((((v₃ : K) * c₁ * s)) / ((2 : K)))]⟩,
       ⟨2, 0, [c₁, (((-(3 : K) * (v₁ : K) * c₁ * c₁ * s - (4 : K) * (v₁ : K) * c₁ * c₁)) / ((6 : K)))]⟩,
       ⟨2, 0, [c₂, (((-(3 : K) * (v₂ : K) * c₁ * c₂ * s - (4 : K) * (v₂ : K) * c₁ * c₂)) / ((6 : K)))]⟩,
       ⟨2, 0, [(1 : K), (((-(3 : K) * (v₃ : K) * c₁ * s - (4 : K) * (v₃ : K) * c₁)) / ((6 : K)))]⟩,
       ⟨2, 0, [(((-c₁)) / (c₂)), ((((3 : K) * (v₁ : K) * c₁ * c₁ * s - (4 : K) * (v₁ : K) * c₁ * c₁ + (4 : K) * (v₃ : K) * c₁ * c₁ + (3 : K) * c₁ * c₁ * s - (4 : K) * c₁ * c₁)) / ((6 : K) * c₂))]⟩,
       ⟨2, 0, [(-(1 : K)), (((-(4 : K) * (v₁ : K) * c₁ + (3 : K) * (v₂ : K) * c₁ * s + (4 : K) * (v₃ : K) * c₁ + (3 : K) * c₁ * s - (4 : K) * c₁)) / ((6 : K)))]⟩,
       ⟨2, 0, [((c₁) / ((3 : K) * c₂)), ((((8 : K) * (v₁ : K) * c₁ * c₁ - (3 : K) * (v₂ : K) * c₁ * c₁ * s - (8 : K) * (v₃ : K) * c₁ * c₁ - (3 : K) * c₁ * c₁ * s + (8 : K) * c₁ * c₁)) / ((18 : K) * c₂))]⟩,
       ⟨1, 1, [(((-(5 : K) * c₁ * c₁ * s)) / ((2 : K) * c₂ * c₂))]⟩,
       ⟨2, 0, [(1 : K)]⟩,
       ⟨2, 0, [((((5 : K) * c₁ * c₁)) / ((8 : K) * c₂ * c₂)), (((-(20 : K) * (v₁ : K) * c₁ * c₁ * c₁ + (20 : K) * (v₂ : K) * c₁ * c₁ * c₁ - (15 : K) * (v₃ : K) * c₁ * c₁ * c₁ * s - (28 : K) * (v₃ : K) * c₁ * c₁ * c₁)) / ((48 : K) * c₂ * c₂))]⟩,
       ⟨2, 0, [(((-(25 : K) * c₁ * c₁ * c₁)) / ((24 : K) * c₂ * c₂ * c₂)), ((((200 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ + (75 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s - (100 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (80 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ + (75 : K) * c₁ * c₁ * c₁ * c₁ * s + (100 : K) * c₁ * c₁ * c₁ * c₁)) / ((144 : K) * c₂ * c₂ * c₂))]⟩,
       ⟨2, 0, [(((-(25 : K) * c₁ * c₁)) / ((24 : K) * c₂ * c₂)), ((((30 : K) * (v₁ : K) * c₁ * c₁ * c₁ * s + (65 : K) * (v₁ : K) * c₁ * c₁ * c₁ - (25 : K) * (v₂ : K) * c₁ * c₁ * c₁ + (10 : K) * (v₃ : K) * c₁ * c₁ * c₁ + (30 : K) * c₁ * c₁ * c₁ * s + (40 : K) * c₁ * c₁ * c₁)) / ((36 : K) * c₂ * c₂))]⟩,
       ⟨2, 0, [((((25 : K) * c₁ * c₁ * c₁)) / ((24 : K) * c₂ * c₂ * c₂)), (((-(200 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ - (75 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s + (100 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (80 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ - (75 : K) * c₁ * c₁ * c₁ * c₁ * s - (100 : K) * c₁ * c₁ * c₁ * c₁)) / ((144 : K) * c₂ * c₂ * c₂))]⟩,
       ⟨2, 0, [((((25 : K) * c₁ * c₁ * c₁ * c₁)) / ((24 : K) * c₂ * c₂ * c₂ * c₂)), (((-(75 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s - (100 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (75 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s + (100 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (75 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s - (180 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (150 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s)) / ((144 : K) * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨2, 0, [((((25 : K) * c₁ * c₁ * c₁ * c₁)) / ((24 : K) * c₂ * c₂ * c₂ * c₂)), (((-(75 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s - (100 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (75 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s + (100 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (180 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (150 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s)) / ((144 : K) * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨2, 0, [((((25 : K) * c₁ * c₁ * c₁ * c₁)) / ((36 : K) * c₂ * c₂ * c₂ * c₂)), (((-(100 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (225 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s + (200 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (75 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s - (460 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (225 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s + (100 : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / ((432 : K) * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨2, 0, [((((5 : K) * c₁ * c₁ * c₁)) / ((4 : K) * c₂ * c₂ * c₂)), (((-(195 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * s - (160 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ + (120 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (60 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s - (188 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ - (195 : K) * c₁ * c₁ * c₁ * c₁ * s - (40 : K) * c₁ * c₁ * c₁ * c₁)) / ((144 : K) * c₂ * c₂ * c₂))]⟩,
       ⟨2, 0, [((((35 : K) * c₁ * c₁ * c₁)) / ((24 : K) * c₂ * c₂ * c₂)), (((-(195 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * s - (140 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ - (15 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s + (140 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (60 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s - (256 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ - (210 : K) * c₁ * c₁ * c₁ * c₁ * s)) / ((144 : K) * c₂ * c₂ * c₂))]⟩,
       ⟨2, 0, [(-(1 : K)), ((((v₃ : K) * c₁ * s)) / ((2 : K)))]⟩,
       ⟨2, 0, [(((-(2 : K))) / ((3 : K))), (((-(6 : K) * (v₁ : K) * c₁ * s - (4 : K) * (v₁ : K) * c₁ + (3 : K) * (v₂ : K) * c₁ * s + (3 : K) * (v₃ : K) * c₁ * s + (4 : K) * (v₃ : K) * c₁ - (3 : K) * c₁ * s - (4 : K) * c₁)) / ((18 : K)))]⟩,
       ⟨2, 0, [(((-(7 : K) * c₂)) / ((5 : K) * c₁)), ((((90 : K) * (v₁ : K) * c₂ * s - (90 : K) * (v₂ : K) * c₂ * s + (45 : K) * (v₃ : K) * c₂ * s + (4 : K) * (v₃ : K) * c₂)) / ((150 : K)))]⟩,
       ⟨2, 0, [(-(1 : K)), (((-(v₃ : K) * c₁ * s)) / ((2 : K)))]⟩,
       ⟨2, 0, [(((-(3 : K))) / ((2 : K))), ((((6 : K) * (v₁ : K) * c₁ * s + (4 : K) * (v₁ : K) * c₁ - (3 : K) * (v₂ : K) * c₁ * s - (3 : K) * (v₃ : K) * c₁ * s - (4 : K) * (v₃ : K) * c₁ + (3 : K) * c₁ * s + (4 : K) * c₁)) / ((8 : K)))]⟩,
       ⟨2, 0, [(((-(5 : K) * c₁)) / ((7 : K) * c₂)), (((-(90 : K) * (v₁ : K) * c₁ * c₁ * s + (90 : K) * (v₂ : K) * c₁ * c₁ * s - (45 : K) * (v₃ : K) * c₁ * c₁ * s - (4 : K) * (v₃ : K) * c₁ * c₁)) / ((294 : K) * c₂))]⟩,
       ⟨⟨2, 2, [(-s), (((-(v₃ : K) * c₁ * s * s)) / ((2 : K)))]⟩, ⟨1, 2, [(((c₁ * s)) / ((2 : K)))]⟩, ⟨1, 0, [(((1 : K)) / (c₂))]⟩, ⟨2, 0, [(((-c₁)) / ((2 : K) * c₂)), ((((6 : K) * (v₁ : K) * c₁ * c₁ * s - (4 : K) * (v₁ : K) * c₁ * c₁ - (3 : K) * (v₂ : K) * c₁ * c₁ * s - (3 : K) * (v₃ : K) * c₁ * c₁ * s + (4 : K) * (v₃ : K) * c₁ * c₁ + (3 : K) * c₁ * c₁ * s - (4 : K) * c₁ * c₁)) / ((24 : K) * c₂))]⟩⟩,
       ⟨⟨2, 0, [(-(1 : K)), ((((v₃ : K) * c₁ * s)) / ((2 : K)))]⟩, ⟨2, -1, [(((-(2 : K) * c₂)) / ((7 : K) * s)), (((-(18 : K) * (v₁ : K) * c₁ * c₂ * s - (28 : K) * (v₁ : K) * c₁ * c₂ + (18 : K) * (v₂ : K) * c₁ * c₂ * s + (28 : K) * (v₂ : K) * c₁ * c₂ + (12 : K) * (v₃ : K) * c₁ * c₂ * s - (12 : K) * (v₃ : K) * c₁ * c₂ - (21 : K) * c₁ * c₂ * s)) / ((147 : K) * s))]⟩, ⟨2, 1, [(((-(5 : K) * c₁ * s)) / ((2 : K) * c₂ * c₂)), ((((5 : K) * (v₁ : K) * c₁ * c₁ * s - (5 : K) * (v₂ : K) * c₁ * c₁ * s + (2 : K) * (v₃ : K) * c₁ * c₁ * s)) / ((3 : K) * c₂ * c₂))]⟩, ⟨2, 0, [(((-(5 : K) * c₁)) / ((7 : K) * c₂)), (((-(90 : K) * (v₁ : K) * c₁ * c₁ * s + (90 : K) * (v₂ : K) * c₁ * c₁ * s - (45 : K) * (v₃ : K) * c₁ * c₁ * s - (4 : K) * (v₃ : K) * c₁ * c₁)) / ((294 : K) * c₂))]⟩⟩,
       ⟨⟨1, 0, [(((-(2 : K))) / ((3 : K)))]⟩, ⟨1, 0, [((c₁) / ((4 : K)))]⟩, ⟨1, 0, [(((7 : K)) / ((3 : K) * c₂))]⟩, ⟨1, 0, [(((-(7 : K) * c₁)) / ((8 : K) * c₂))]⟩⟩⟩ := by
  dsimp (config := { zeta := true, beta := true, iota := true, proj := true }) only [B1StepStgCond]
  try generalize h__d6 : (((6 : K) * s * (v₁ : K)) - ((3 : K) * s * (v₂ : K)) - ((9 : K) * s * (v₃ : K)) + ((3 : K) * s) + ((32 : K) * (v₁ : K)) + (32 : K)) = d__6 at *
  try generalize h__d4 : (((18 : K) * s * (v₁ : K)) - ((9 : K) * s * (v₂ : K)) - ((33 : K) * s * (v₃ : K)) + ((9 : K) * s) + ((8 : K) * (v₃ : K))) = d__4 at *
  try generalize h__d1 : ((v₁ : K) - ((2 : K) * (v₃ : K)) + (1 : K)) = d__1 at *
  try generalize h__d5 : (((3 : K) * s) - (4 : K)) = d__5 at *
  try generalize h__d3 : ((v₁ : K) + (1 : K)) = d__3 at *
  refine ⟨⟨by omega, by omega, by omega, by omega, by omega, by omega,
      by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
      by omega, by omega, by omega, by omega⟩,
     ⟨by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero ((by norm_num : (-1 : K) ≠ 0)) (hc2))⟩, by b1_jp,
      (by b1_om), by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero ((by norm_num : (-5 : K) ≠ 0)) hc1) (mul_ne_zero (mul_ne_zero ((by norm_num : (3 : K) ≠ 0)) hc2) hc2))⟩, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (hc1) hc1) (mul_ne_zero ((by norm_num : (12 : K) ≠ 0)) hc2))⟩, by b1_jp,
      (by b1_om), by b1_jp⟩,
     ⟨⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (5 : K) ≠ 0)) hs) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (24 : K) ≠ 0)) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (5 : K) ≠ 0)) hs) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (24 : K) ≠ 0)) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (5 : K) ≠ 0)) hs) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (24 : K) ≠ 0)) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (hc1) hs) (mul_ne_zero ((by norm_num : (3 : K) ≠ 0)) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (hc1) hs) (mul_ne_zero ((by norm_num : (3 : K) ≠ 0)) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      by b1_jp,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (5 : K) ≠ 0)) hc1) hc1) (mul_ne_zero (mul_ne_zero ((by norm_num : (8 : K) ≠ 0)) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩⟩,
     ⟨by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev⟩,
     ⟨by b1_jp, (by b1_om), by b1_jp, by b1_jp,
      by b1_jp, (by b1_om), by b1_jp,
      by b1_jp, by b1_jp, ⟨by b1_om, by b1_om, by b1_om, by b1_zto, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-25 : K) ≠ 0)) hc1) hc1) (mul_ne_zero (mul_ne_zero ((by norm_num : (24 : K) ≠ 0)) hc2) hc2))⟩, by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_zto, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (25 : K) ≠ 0)) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (36 : K) ≠ 0)) hc2) hc2) hc2) hc2))⟩, by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_zto, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (5 : K) ≠ 0)) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (4 : K) ≠ 0)) hc2) hc2) hc2))⟩, by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_zto, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (35 : K) ≠ 0)) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (24 : K) ≠ 0)) hc2) hc2) hc2))⟩, by b1_jp⟩,
     ⟨⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-25 : K) ≠ 0)) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (24 : K) ≠ 0)) hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-25 : K) ≠ 0)) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (24 : K) ≠ 0)) hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-25 : K) ≠ 0)) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (24 : K) ≠ 0)) hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (by norm_num : (-1 : K) ≠ 0), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero ((by norm_num : (-2 : K) ≠ 0)) ((by norm_num : (3 : K) ≠ 0))), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero ((by norm_num : (-7 : K) ≠ 0)) hc2) (mul_ne_zero ((by norm_num : (5 : K) ≠ 0)) hc1)), by b1_om, by b1_om, by b1_eq⟩,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp⟩⟩

set_option linter.unusedVariables false in
set_option maxHeartbeats 6000000 in
private theorem c1b_Bm_gt2_s1b_R2_cond {K : Type u} [Field K] [CharZero K]
    (v₁ v₂ v₃ : ℤ) {c₁ c₂ s : K}
    (hc1 : c₁ ≠ 0) (hc2 : c₂ ≠ 0) (hs : s ≠ 0)
    (hv2 : v₂ ≤ -2)
    (hv3 : v₃ ≠ 0)
    (hlo : -2 * v₂ - 1 < v₃ - v₁)
    (hd3 : v₁ - 2 * v₃ + 1 ≠ 0)
    (hv1ne : v₁ ≠ -1)
    (hv_nz1 : ((v₁ : K) - ((2 : K) * (v₃ : K)) + (1 : K)) ≠ 0)
    (hv_nz2 : (v₃ : K) ≠ 0)
    (hv_nz3 : ((v₁ : K) + (1 : K)) ≠ 0)
    (hs_nz1 : (((18 : K) * s * (v₁ : K)) - ((9 : K) * s * (v₂ : K)) - ((33 : K) * s * (v₃ : K)) + ((9 : K) * s) + ((8 : K) * (v₃ : K))) ≠ 0)
    (hs_nz2 : (((3 : K) * s) - (4 : K)) ≠ 0)
    (hs_nz3 : (((6 : K) * s * (v₁ : K)) - ((3 : K) * s * (v₂ : K)) - ((9 : K) * s * (v₃ : K)) + ((3 : K) * s) + ((32 : K) * (v₁ : K)) + (32 : K)) ≠ 0) :
    B1StepStgCond ⟨.XE (.TL), .XR, .XE (.TL), .XL, .XL, .XE (.TR), .XL, .XL, .XL, .XL, .XL, .XR, .XR, .XE (.TE 0), .XE (.TE 0), .XE (.TE 1)⟩ (v₁) (v₂) (v₃) (c₁) c₂
      ⟨(-v₁ - 1), 0, (-v₂), (v₁ - v₂)⟩ ⟨(-v₃), (v₁ + v₂ - v₃ + 2), (-2 * v₂ - 1), (v₁ - v₂)⟩ ⟨(-v₃), (v₁ + v₂ - v₃ + 2), (-2 * v₂ - 1), (v₁ - v₂)⟩
      ⟨⟨4, 1, [(1 : K)]⟩, ⟨2, 1, [(((-c₁)) / ((2 : K)))]⟩, ⟨4, 0, [(((1 : K)) / (c₂))]⟩, ⟨2, 0, [(((-c₁)) / ((2 : K) * c₂))]⟩⟩
      ⟨⟨2, 0, [(-(1 : K)), ((((v₃ : K) * c₁ * s)) / ((2 : K)))]⟩, ⟨2, -1, [(((-(2 : K) * c₂)) / ((7 : K) * s)), (((-(18 : K) * (v₁ : K) * c₁ * c₂ * s - (28 : K) * (v₁ : K) * c₁ * c₂ + (18 : K) * (v₂ : K) * c₁ * c₂ * s + (28 : K) * (v₂ : K) * c₁ * c₂ + (12 : K) * (v₃ : K) * c₁ * c₂ * s - (12 : K) * (v₃ : K) * c₁ * c₂ - (21 : K) * c₁ * c₂ * s)) / ((147 : K) * s))]⟩, ⟨2, 1, [(((-(5 : K) * c₁ * s)) / ((2 : K) * c₂ * c₂)), ((((5 : K) * (v₁ : K) * c₁ * c₁ * s - (5 : K) * (v₂ : K) * c₁ * c₁ * s + (2 : K) * (v₃ : K) * c₁ * c₁ * s)) / ((3 : K) * c₂ * c₂))]⟩, ⟨2, 0, [(((-(5 : K) * c₁)) / ((7 : K) * c₂)), (((-(90 : K) * (v₁ : K) * c₁ * c₁ * s + (90 : K) * (v₂ : K) * c₁ * c₁ * s - (45 : K) * (v₃ : K) * c₁ * c₁ * s - (4 : K) * (v₃ : K) * c₁ * c₁)) / ((294 : K) * c₂))]⟩⟩
      ⟨⟨2, 0, [(-(1 : K)), ((((2 : K) * (v₃ : K) * c₁)) / ((3 : K)))]⟩, ⟨2, -1, [(((-(3 : K) * c₂)) / ((10 : K))), (((-(5 : K) * (v₁ : K) * c₁ * c₂ + (5 : K) * (v₂ : K) * c₁ * c₂ + (3 : K) * (v₃ : K) * c₁ * c₂ - (5 : K) * c₁ * c₂)) / ((25 : K)))]⟩, ⟨2, 1, [(((-(4 : K) * c₁)) / ((3 : K) * c₂ * c₂))]⟩, ⟨2, 0, [(((-(2 : K) * c₁)) / ((5 : K) * c₂)), (((-(20 : K) * (v₁ : K) * c₁ * c₁ + (20 : K) * (v₂ : K) * c₁ * c₁ - (8 : K) * (v₃ : K) * c₁ * c₁)) / ((75 : K) * c₂))]⟩⟩
      ⟨(-v₁ - 1), 0, (-v₂), (v₁ - v₂)⟩ ⟨(-v₃), (v₁ + v₂ - v₃ + 2), (-3 * v₂ - 2), (v₁ - 2 * v₂ - 1)⟩ ⟨(-v₃), (v₁ + v₂ - v₃ + 2), (-v₂), (v₁ + 1)⟩
      ⟨⟨2, 1, [(((-c₁)) / ((2 : K) * c₂))]⟩,
       ⟨2, 0, [((((5 : K) * c₁)) / ((7 : K) * c₂)), ((((45 : K) * (v₁ : K) * c₁ * c₁ * s - (45 : K) * (v₂ : K) * c₁ * c₁ * s - (30 : K) * (v₃ : K) * c₁ * c₁ * s + (2 : K) * (v₃ : K) * c₁ * c₁)) / ((147 : K) * c₂))]⟩,
       ⟨2, 0, [((((2 : K) * c₁)) / ((5 : K) * c₂)), ((((20 : K) * (v₁ : K) * c₁ * c₁ - (20 : K) * (v₂ : K) * c₁ * c₁ - (12 : K) * (v₃ : K) * c₁ * c₁)) / ((75 : K) * c₂))]⟩,
       ⟨2, 1, [(-(1 : K)), ((((v₃ : K) * c₁ * s)) / ((2 : K)))]⟩,
       ⟨2, 0, [(((-(1 : K))) / (c₂)), ((((8 : K) * (v₃ : K) * c₁ + (9 : K) * c₁ * s)) / ((12 : K) * c₂))]⟩,
       ⟨2, 2, [(((c₁ * c₁ * s)) / (c₂ * c₂ * c₂))]⟩,
       ⟨2, 1, [((((2 : K) * c₁ * c₁)) / ((3 : K) * c₂ * c₂ * c₂)), (((-c₁ * c₁ * c₁ * s)) / ((2 : K) * c₂ * c₂ * c₂))]⟩,
       ⟨2, 0, [((((2 : K) * c₁ * c₁)) / ((7 : K) * c₂ * c₂)), ((((18 : K) * (v₁ : K) * c₁ * c₁ * c₁ * s + (28 : K) * (v₁ : K) * c₁ * c₁ * c₁ - (18 : K) * (v₂ : K) * c₁ * c₁ * c₁ * s - (28 : K) * (v₂ : K) * c₁ * c₁ * c₁ + (9 : K) * (v₃ : K) * c₁ * c₁ * c₁ * s + (12 : K) * (v₃ : K) * c₁ * c₁ * c₁)) / ((147 : K) * c₂ * c₂))]⟩,
       ⟨2, 1, [(((-c₁)) / ((2 : K) * c₂)), ((((3 : K) * (v₃ : K) * c₁ * c₁ * s + (4 : K) * (v₃ : K) * c₁ * c₁)) / ((12 : K) * c₂))]⟩,
       ⟨2, 0, [(((c₁ * c₁ * c₁)) / ((7 : K) * c₂ * c₂ * c₂)), ((((18 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * s + (28 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ - (18 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s - (28 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (9 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s - (16 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁)) / ((294 : K) * c₂ * c₂ * c₂))]⟩,
       ⟨2, 1, [(((c₁ * c₁ * c₁)) / ((7 : K) * c₂ * c₂)), ((((9 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * s + (14 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ - (9 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s - (14 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (6 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s + (6 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁)) / ((147 : K) * c₂ * c₂))]⟩,
       ⟨2, 0, [(((-(3 : K) * c₁)) / ((14 : K))), (((-(9 : K) * (v₁ : K) * c₁ * c₁ * s - (14 : K) * (v₁ : K) * c₁ * c₁ + (9 : K) * (v₂ : K) * c₁ * c₁ * s + (14 : K) * (v₂ : K) * c₁ * c₁ + (6 : K) * (v₃ : K) * c₁ * c₁ * s + (8 : K) * (v₃ : K) * c₁ * c₁ - (14 : K) * c₁ * c₁)) / ((98 : K)))]⟩,
       ⟨2, -1, [((c₁) / ((7 : K) * s)), ((((36 : K) * (v₁ : K) * c₁ * c₁ * s + (56 : K) * (v₁ : K) * c₁ * c₁ - (36 : K) * (v₂ : K) * c₁ * c₁ * s - (56 : K) * (v₂ : K) * c₁ * c₁ - (24 : K) * (v₃ : K) * c₁ * c₁ * s - (32 : K) * (v₃ : K) * c₁ * c₁ + (105 : K) * c₁ * c₁ * s)) / ((588 : K) * s))]⟩,
       ⟨2, 1, [(((-c₁ * c₁ * c₁)) / ((7 : K) * c₂ * c₂ * c₂)), (((-(9 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * s - (14 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ + (9 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s + (14 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (6 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s + (8 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁)) / ((147 : K) * c₂ * c₂ * c₂))]⟩,
       ⟨2, 1, [((c₁) / ((2 : K))), (((-(v₃ : K) * c₁ * c₁ * s)) / ((4 : K)))]⟩,
       ⟨2, 0, [((c₁) / ((2 : K) * c₂)), (((-(v₃ : K) * c₁ * c₁)) / ((3 : K) * c₂))]⟩,
       ⟨2, -2, [(((c₂ * c₂ * c₂)) / (s * c₁ * c₁)), ((((5 : K) * c₂ * c₂ * c₂)) / ((4 : K) * c₁))]⟩,
       ⟨2, -1, [((((3 : K) * c₂)) / ((7 : K))), ((((18 : K) * (v₁ : K) * c₁ * c₂ * s + (28 : K) * (v₁ : K) * c₁ * c₂ - (18 : K) * (v₂ : K) * c₁ * c₂ * s - (28 : K) * (v₂ : K) * c₁ * c₂ + (9 : K) * (v₃ : K) * c₁ * c₂ * s + (12 : K) * (v₃ : K) * c₁ * c₂ + (28 : K) * c₁ * c₂)) / ((98 : K)))]⟩,
       ⟨2, 0, [(1 : K), (((-(3 : K) * c₁ * s)) / ((4 : K)))]⟩,
       ⟨2, 0, [(1 : K), ((((5 : K) * c₁ * s)) / ((4 : K)))]⟩,
       ⟨2, 0, [(1 : K), (((-(9 : K) * c₁ * s + (8 : K) * c₁)) / ((12 : K)))]⟩,
       ⟨2, 0, [c₁, (((-(3 : K) * (v₁ : K) * c₁ * c₁ * s)) / ((4 : K)))]⟩,
       ⟨2, 0, [c₂, (((-(3 : K) * (v₂ : K) * c₁ * c₂ * s)) / ((4 : K)))]⟩,
       ⟨1, 0, [(1 : K)]⟩,
       ⟨1, 0, [c₁]⟩,
       ⟨1, 0, [c₂]⟩,
       ⟨2, 0, [(1 : K), ((((5 : K) * (v₃ : K) * c₁ * s)) / ((4 : K)))]⟩,
       ⟨1, 0, [c₁]⟩,
       ⟨2, 0, [c₂, (((-(9 : K) * (v₂ : K) * c₁ * c₂ * s + (8 : K) * (v₂ : K) * c₁ * c₂)) / ((12 : K)))]⟩,
       ⟨2, 0, [(1 : K), (((-(9 : K) * (v₃ : K) * c₁ * s + (8 : K) * (v₃ : K) * c₁)) / ((12 : K)))]⟩,
       ⟨2, 0, [(((-c₁)) / (c₂)), ((((9 : K) * (v₁ : K) * c₁ * c₁ * s + (8 : K) * (v₃ : K) * c₁ * c₁ + (9 : K) * c₁ * c₁ * s)) / ((12 : K) * c₂))]⟩,
       ⟨2, 0, [(-(1 : K)), ((((9 : K) * (v₂ : K) * c₁ * s + (8 : K) * (v₃ : K) * c₁ + (9 : K) * c₁ * s)) / ((12 : K)))]⟩,
       ⟨2, 0, [((c₁) / ((2 : K) * c₂)), (((-(9 : K) * (v₂ : K) * c₁ * c₁ * s - (16 : K) * (v₃ : K) * c₁ * c₁ - (9 : K) * c₁ * c₁ * s)) / ((24 : K) * c₂))]⟩,
       ⟨1, 2, [(((c₁ * c₁ * c₁ * s)) / (c₂ * c₂ * c₂))]⟩,
       ⟨2, 0, [(1 : K)]⟩,
       ⟨2, 0, [((((2 : K) * c₁ * c₁)) / ((7 : K) * c₂ * c₂)), ((((36 : K) * (v₁ : K) * c₁ * c₁ * c₁ * s + (56 : K) * (v₁ : K) * c₁ * c₁ * c₁ - (36 : K) * (v₂ : K) * c₁ * c₁ * c₁ * s - (56 : K) * (v₂ : K) * c₁ * c₁ * c₁ - (45 : K) * (v₃ : K) * c₁ * c₁ * c₁ * s + (80 : K) * (v₃ : K) * c₁ * c₁ * c₁)) / ((294 : K) * c₂ * c₂))]⟩,
       ⟨2, 1, [((((4 : K) * c₁ * c₁ * c₁ * c₁)) / ((21 : K) * c₂ * c₂ * c₂ * c₂)), ((((36 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s + (56 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (99 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s + (18 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s + (24 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (63 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s)) / ((441 : K) * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨2, 0, [((((2 : K) * c₁ * c₁)) / ((7 : K) * c₂ * c₂)), ((((18 : K) * (v₁ : K) * c₁ * c₁ * c₁ * s + (28 : K) * (v₁ : K) * c₁ * c₁ * c₁ - (18 : K) * (v₂ : K) * c₁ * c₁ * c₁ * s - (28 : K) * (v₂ : K) * c₁ * c₁ * c₁ + (9 : K) * (v₃ : K) * c₁ * c₁ * c₁ * s + (12 : K) * (v₃ : K) * c₁ * c₁ * c₁)) / ((147 : K) * c₂ * c₂))]⟩,
       ⟨2, 1, [(((-(4 : K) * c₁ * c₁ * c₁ * c₁)) / ((21 : K) * c₂ * c₂ * c₂ * c₂)), (((-(36 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s - (56 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (99 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s - (18 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s - (24 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (63 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s)) / ((441 : K) * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨2, 1, [(((-(4 : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / ((21 : K) * c₂ * c₂ * c₂ * c₂ * c₂)), ((((27 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s - (56 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (99 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s - (123 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s + (32 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (126 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s)) / ((441 : K) * c₂ * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨2, 1, [(((-(4 : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / ((21 : K) * c₂ * c₂ * c₂ * c₂ * c₂)), ((((27 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s - (56 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (99 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s - (18 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s + (32 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (126 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s)) / ((441 : K) * c₂ * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨2, 1, [(((-(4 : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / ((21 : K) * c₂ * c₂ * c₂ * c₂ * c₂)), (((-(72 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s - (112 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (261 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s - (141 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s + (120 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (189 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s)) / ((882 : K) * c₂ * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨2, 0, [(((-c₁ * c₁ * c₁)) / ((7 : K) * c₂ * c₂ * c₂)), ((((90 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * s - (56 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ + (36 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s + (56 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (291 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s + (88 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ + (126 : K) * c₁ * c₁ * c₁ * c₁ * s)) / ((588 : K) * c₂ * c₂ * c₂))]⟩,
       ⟨1, 1, [((((18 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * s - (9 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s - (33 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s + (8 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ + (9 : K) * c₁ * c₁ * c₁ * c₁ * s)) / ((84 : K) * c₂ * c₂ * c₂))]⟩,
       ⟨2, 0, [(-(1 : K)), ((((5 : K) * (v₃ : K) * c₁ * s)) / ((4 : K)))]⟩,
       ⟨2, 0, [(-(1 : K)), (((-(18 : K) * (v₁ : K) * c₁ * s + (9 : K) * (v₂ : K) * c₁ * s + (15 : K) * (v₃ : K) * c₁ * s + (8 : K) * (v₃ : K) * c₁ - (9 : K) * c₁ * s)) / ((24 : K)))]⟩,
       ⟨1, 0, [((((18 : K) * (v₁ : K) * c₂ * c₂ * s - (9 : K) * (v₂ : K) * c₂ * c₂ * s - (33 : K) * (v₃ : K) * c₂ * c₂ * s + (8 : K) * (v₃ : K) * c₂ * c₂ + (9 : K) * c₂ * c₂ * s)) / ((16 : K) * c₁))]⟩,
       ⟨2, 0, [(-(1 : K)), (((-(5 : K) * (v₃ : K) * c₁ * s)) / ((4 : K)))]⟩,
       ⟨2, 0, [(-(1 : K)), ((((18 : K) * (v₁ : K) * c₁ * s - (9 : K) * (v₂ : K) * c₁ * s - (15 : K) * (v₃ : K) * c₁ * s - (8 : K) * (v₃ : K) * c₁ + (9 : K) * c₁ * s)) / ((24 : K)))]⟩,
       ⟨1, 0, [((((16 : K) * c₁)) / (c₂ * c₂ * (((18 : K) * s * (v₁ : K)) - ((9 : K) * s * (v₂ : K)) - ((33 : K) * s * (v₃ : K)) + ((9 : K) * s) + ((8 : K) * (v₃ : K)))))]⟩,
       ⟨⟨2, 1, [(1 : K), ((((3 : K) * (v₃ : K) * c₁ * s)) / ((4 : K)))]⟩, ⟨1, 1, [(((-c₁)) / ((2 : K)))]⟩, ⟨1, 0, [(((1 : K)) / (c₂))]⟩, ⟨2, 0, [(((-c₁)) / ((2 : K) * c₂)), ((((18 : K) * (v₁ : K) * c₁ * c₁ * s - (9 : K) * (v₂ : K) * c₁ * c₁ * s - (15 : K) * (v₃ : K) * c₁ * c₁ * s + (8 : K) * (v₃ : K) * c₁ * c₁ + (9 : K) * c₁ * c₁ * s)) / ((48 : K) * c₂))]⟩⟩,
       ⟨⟨1, 0, [(-(1 : K))]⟩, ⟨1, -2, [(((-(16 : K) * c₂)) / (c₁ * s * (((18 : K) * s * (v₁ : K)) - ((9 : K) * s * (v₂ : K)) - ((33 : K) * s * (v₃ : K)) + ((9 : K) * s) + ((8 : K) * (v₃ : K)))))]⟩, ⟨1, 2, [(((c₁ * c₁ * s)) / (c₂ * c₂ * c₂))]⟩, ⟨1, 0, [((((16 : K) * c₁)) / (c₂ * c₂ * (((18 : K) * s * (v₁ : K)) - ((9 : K) * s * (v₂ : K)) - ((33 : K) * s * (v₃ : K)) + ((9 : K) * s) + ((8 : K) * (v₃ : K)))))]⟩⟩,
       ⟨⟨1, 0, [(-(1 : K))]⟩, ⟨1, -1, [(((-(3 : K) * c₂)) / ((7 : K)))]⟩, ⟨1, 1, [((((18 : K) * (v₁ : K) * c₁ * s - (9 : K) * (v₂ : K) * c₁ * s - (33 : K) * (v₃ : K) * c₁ * s + (8 : K) * (v₃ : K) * c₁ + (9 : K) * c₁ * s)) / ((24 : K) * c₂))]⟩, ⟨1, 0, [((((18 : K) * (v₁ : K) * c₁ * s - (9 : K) * (v₂ : K) * c₁ * s - (33 : K) * (v₃ : K) * c₁ * s + (8 : K) * (v₃ : K) * c₁ + (9 : K) * c₁ * s)) / ((56 : K)))]⟩⟩⟩ := by
  dsimp (config := { zeta := true, beta := true, iota := true, proj := true }) only [B1StepStgCond]
  try generalize h__d6 : (((6 : K) * s * (v₁ : K)) - ((3 : K) * s * (v₂ : K)) - ((9 : K) * s * (v₃ : K)) + ((3 : K) * s) + ((32 : K) * (v₁ : K)) + (32 : K)) = d__6 at *
  try generalize h__d4 : (((18 : K) * s * (v₁ : K)) - ((9 : K) * s * (v₂ : K)) - ((33 : K) * s * (v₃ : K)) + ((9 : K) * s) + ((8 : K) * (v₃ : K))) = d__4 at *
  try generalize h__d1 : ((v₁ : K) - ((2 : K) * (v₃ : K)) + (1 : K)) = d__1 at *
  try generalize h__d5 : (((3 : K) * s) - (4 : K)) = d__5 at *
  try generalize h__d3 : ((v₁ : K) + (1 : K)) = d__3 at *
  refine ⟨⟨by omega, by omega, by omega, by omega, by omega, by omega,
      by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
      by omega, by omega, by omega, by omega⟩,
     ⟨by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero ((by norm_num : (-1 : K) ≠ 0)) (hc2))⟩, by b1_jp,
      (by b1_om), by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (2 : K) ≠ 0)) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (3 : K) ≠ 0)) hc2) hc2) hc2))⟩, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero (hc1) (mul_ne_zero ((by norm_num : (7 : K) ≠ 0)) hs))⟩, by b1_jp,
      (by b1_om), by b1_jp⟩,
     ⟨⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-1 : K) ≠ 0)) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (7 : K) ≠ 0)) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-1 : K) ≠ 0)) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (7 : K) ≠ 0)) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-1 : K) ≠ 0)) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (7 : K) ≠ 0)) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero ((by norm_num : (-1 : K) ≠ 0)) hc1) (mul_ne_zero ((by norm_num : (2 : K) ≠ 0)) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero ((by norm_num : (-1 : K) ≠ 0)) hc1) (mul_ne_zero ((by norm_num : (2 : K) ≠ 0)) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      by b1_jp,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (2 : K) ≠ 0)) hc1) hc1) (mul_ne_zero (mul_ne_zero ((by norm_num : (7 : K) ≠ 0)) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩⟩,
     ⟨by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev⟩,
     ⟨by b1_jp, (by b1_om), by b1_jp, by b1_jp,
      by b1_jp, (by b1_om), by b1_jp,
      by b1_jp, by b1_jp, (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_zto, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-4 : K) ≠ 0)) hc1) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (21 : K) ≠ 0)) hc2) hc2) hc2) hc2) hc2))⟩, by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_zto, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-1 : K) ≠ 0)) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (7 : K) ≠ 0)) hc2) hc2) hc2))⟩, by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_zto, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hc1) hc1) hc1) hc1) hs_nz1) (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (84 : K) ≠ 0)) hc2) hc2) hc2))⟩, by b1_jp⟩,
     ⟨⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (4 : K) ≠ 0)) hc1) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (21 : K) ≠ 0)) hc2) hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (4 : K) ≠ 0)) hc1) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (21 : K) ≠ 0)) hc2) hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (4 : K) ≠ 0)) hc1) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (21 : K) ≠ 0)) hc2) hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (by norm_num : (-1 : K) ≠ 0), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (by norm_num : (-1 : K) ≠ 0), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (hc2) hc2) hs_nz1) (mul_ne_zero ((by norm_num : (16 : K) ≠ 0)) hc1)), by b1_om, by b1_om, by b1_eq⟩,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp⟩⟩

set_option linter.unusedVariables false in
set_option maxHeartbeats 2400000 in
private theorem c1b_Bm_gt2_s1b_R3_cond {K : Type u} [Field K] [CharZero K]
    (v₁ v₂ v₃ : ℤ) {c₁ c₂ s : K}
    (hc1 : c₁ ≠ 0) (hc2 : c₂ ≠ 0) (hs : s ≠ 0)
    (hv2 : v₂ ≤ -2)
    (hv3 : v₃ ≠ 0)
    (hlo : -2 * v₂ - 1 < v₃ - v₁)
    (hd3 : v₁ - 2 * v₃ + 1 ≠ 0)
    (hv1ne : v₁ ≠ -1)
    (hv_nz1 : ((v₁ : K) - ((2 : K) * (v₃ : K)) + (1 : K)) ≠ 0)
    (hv_nz2 : (v₃ : K) ≠ 0)
    (hv_nz3 : ((v₁ : K) + (1 : K)) ≠ 0)
    (hs_nz1 : (((18 : K) * s * (v₁ : K)) - ((9 : K) * s * (v₂ : K)) - ((33 : K) * s * (v₃ : K)) + ((9 : K) * s) + ((8 : K) * (v₃ : K))) ≠ 0)
    (hs_nz2 : (((3 : K) * s) - (4 : K)) ≠ 0)
    (hs_nz3 : (((6 : K) * s * (v₁ : K)) - ((3 : K) * s * (v₂ : K)) - ((9 : K) * s * (v₃ : K)) + ((3 : K) * s) + ((32 : K) * (v₁ : K)) + (32 : K)) ≠ 0) :
    B1StepStgCond ⟨.XE (.TL), .XR, .XE (.TL), .XL, .XL, .XE (.TR), .XL, .XL, .XL, .XE (.TE 1), .XL, .XR, .XR, .XL, .XE (.TL), .XL⟩ (v₁) (v₂) (v₃) (c₁) c₂
      ⟨(-v₁ - 1), 0, (-v₂), (v₁ - v₂)⟩ ⟨(-2 * v₁ + v₃ - 2), (-v₁ + v₃ - 1), (-v₂), (v₁ - v₂)⟩ ⟨(-2 * v₁ + v₃ - 2), (-v₁ + v₃ - 1), (-v₁ - v₂ + v₃ - 1), (-v₂ + v₃ - 1)⟩
      ⟨⟨2, 1, [(1 : K), ((((3 : K) * (v₃ : K) * c₁ * s)) / ((4 : K)))]⟩, ⟨1, 1, [(((-c₁)) / ((2 : K)))]⟩, ⟨1, 0, [(((1 : K)) / (c₂))]⟩, ⟨2, 0, [(((-c₁)) / ((2 : K) * c₂)), ((((18 : K) * (v₁ : K) * c₁ * c₁ * s - (9 : K) * (v₂ : K) * c₁ * c₁ * s - (15 : K) * (v₃ : K) * c₁ * c₁ * s + (8 : K) * (v₃ : K) * c₁ * c₁ + (9 : K) * c₁ * c₁ * s)) / ((48 : K) * c₂))]⟩⟩
      ⟨⟨2, 2, [(-s), (((-(v₃ : K) * c₁ * s * s)) / ((2 : K)))]⟩, ⟨1, 2, [(((c₁ * s)) / ((2 : K)))]⟩, ⟨1, 0, [(((1 : K)) / (c₂))]⟩, ⟨2, 0, [(((-c₁)) / ((2 : K) * c₂)), ((((6 : K) * (v₁ : K) * c₁ * c₁ * s - (4 : K) * (v₁ : K) * c₁ * c₁ - (3 : K) * (v₂ : K) * c₁ * c₁ * s - (3 : K) * (v₃ : K) * c₁ * c₁ * s + (4 : K) * (v₃ : K) * c₁ * c₁ + (3 : K) * c₁ * c₁ * s - (4 : K) * c₁ * c₁)) / ((24 : K) * c₂))]⟩⟩
      ⟨⟨2, 2, [(-(6 : K)), (-(4 : K) * (v₃ : K) * c₁)]⟩, ⟨2, 2, [((6 : K) * c₁), (-(4 : K) * (v₁ : K) * c₁ * c₁ + (4 : K) * (v₃ : K) * c₁ * c₁ - (4 : K) * c₁ * c₁)]⟩, ⟨2, 1, [(((-(3 : K))) / (c₂)), (((-(2 : K) * (v₃ : K) * c₁ + (2 : K) * c₁)) / (c₂))]⟩, ⟨2, 1, [((((3 : K) * c₁)) / (c₂)), (((-(2 : K) * (v₁ : K) * c₁ * c₁ + (2 : K) * (v₃ : K) * c₁ * c₁ - (2 : K) * c₁ * c₁)) / (c₂))]⟩⟩
      ⟨(-3 * v₁ + 2 * v₃ - 3), (-2 * v₁ + 2 * v₃ - 2), (-2 * v₁ - v₂ + 2 * v₃ - 2), (-v₁ - v₂ + 2 * v₃ - 2)⟩ ⟨(-v₃), (v₁ + v₂ - v₃ + 2), (-v₁ - 2 * v₂ + v₃ - 2), (-v₂ + v₃ - 1)⟩ ⟨(-v₃), (v₁ - v₃ + 1), (-v₂), (v₁ - v₂)⟩
      ⟨⟨2, 1, [(((-c₁)) / ((2 : K) * c₂)), ((((18 : K) * (v₁ : K) * c₁ * c₁ * s - (9 : K) * (v₂ : K) * c₁ * c₁ * s - (33 : K) * (v₃ : K) * c₁ * c₁ * s + (8 : K) * (v₃ : K) * c₁ * c₁ + (9 : K) * c₁ * c₁ * s)) / ((48 : K) * c₂))]⟩,
       ⟨2, 2, [(((c₁ * s)) / ((2 : K) * c₂)), (((-(6 : K) * (v₁ : K) * c₁ * c₁ * s * s + (4 : K) * (v₁ : K) * c₁ * c₁ * s + (3 : K) * (v₂ : K) * c₁ * c₁ * s * s + (9 : K) * (v₃ : K) * c₁ * c₁ * s * s - (4 : K) * (v₃ : K) * c₁ * c₁ * s - (3 : K) * c₁ * c₁ * s * s + (4 : K) * c₁ * c₁ * s)) / ((24 : K) * c₂))]⟩,
       ⟨1, 3, [(((-(18 : K) * c₁)) / (c₂))]⟩,
       ⟨1, 3, [(-s)]⟩,
       ⟨1, 2, [(((-(6 : K))) / (c₂))]⟩,
       ⟨1, 2, [((((3 : K) * c₁)) / (c₂ * c₂))]⟩,
       ⟨2, 1, [((((3 : K) * c₁)) / ((2 : K) * c₂ * c₂)), (((-(18 : K) * (v₁ : K) * c₁ * c₁ * s + (9 : K) * (v₂ : K) * c₁ * c₁ * s + (15 : K) * (v₃ : K) * c₁ * c₁ * s + (8 : K) * (v₃ : K) * c₁ * c₁ - (9 : K) * c₁ * c₁ * s - (40 : K) * c₁ * c₁)) / ((16 : K) * c₂ * c₂))]⟩,
       ⟨2, 1, [(((-(3 : K) * c₁ * c₁)) / ((2 : K) * c₂ * c₂)), ((((6 : K) * (v₁ : K) * c₁ * c₁ * c₁ * s + (4 : K) * (v₁ : K) * c₁ * c₁ * c₁ - (3 : K) * (v₂ : K) * c₁ * c₁ * c₁ * s - (3 : K) * (v₃ : K) * c₁ * c₁ * c₁ * s - (4 : K) * (v₃ : K) * c₁ * c₁ * c₁ + (3 : K) * c₁ * c₁ * c₁ * s + (4 : K) * c₁ * c₁ * c₁)) / ((8 : K) * c₂ * c₂))]⟩,
       ⟨2, 5, [(((-(3 : K) * c₁ * s)) / (c₂)), ((((18 : K) * (v₁ : K) * c₁ * c₁ * s * s - (9 : K) * (v₂ : K) * c₁ * c₁ * s * s - (45 : K) * (v₃ : K) * c₁ * c₁ * s * s - (8 : K) * (v₃ : K) * c₁ * c₁ * s + (9 : K) * c₁ * c₁ * s * s)) / ((8 : K) * c₂))]⟩,
       ⟨1, 3, [(((-(9 : K) * c₁ * c₁ * c₁)) / ((2 : K) * c₂ * c₂ * c₂))]⟩,
       ⟨1, 4, [(((-(3 : K) * c₁ * c₁ * c₁ * s)) / ((4 : K) * c₂ * c₂))]⟩,
       ⟨2, 5, [((((3 : K) * c₁ * c₁ * s)) / (c₂)), (((-(6 : K) * (v₁ : K) * c₁ * c₁ * c₁ * s * s - (4 : K) * (v₁ : K) * c₁ * c₁ * c₁ * s + (3 : K) * (v₂ : K) * c₁ * c₁ * c₁ * s * s + (18 : K) * (v₃ : K) * c₁ * c₁ * c₁ * s * s + (4 : K) * (v₃ : K) * c₁ * c₁ * c₁ * s - (3 : K) * c₁ * c₁ * c₁ * s * s - (4 : K) * c₁ * c₁ * c₁ * s)) / ((4 : K) * c₂))]⟩,
       ⟨1, 4, [(((-(3 : K) * c₁ * c₁ * s)) / ((2 : K) * c₂))]⟩,
       ⟨1, 6, [((((9 : K) * c₁ * c₁ * c₁ * s)) / ((2 : K) * c₂ * c₂ * c₂))]⟩,
       ⟨1, 3, [(((c₁ * s)) / ((2 : K)))]⟩,
       ⟨1, 2, [((((3 : K) * c₁)) / (c₂))]⟩,
       ⟨1, -2, [(((c₂ * c₂)) / ((3 : K) * c₁))]⟩,
       ⟨2, 0, [(-c₁), (((-(6 : K) * (v₁ : K) * c₁ * c₁ * s + (8 : K) * (v₁ : K) * c₁ * c₁ + (3 : K) * (v₂ : K) * c₁ * c₁ * s + (9 : K) * (v₃ : K) * c₁ * c₁ * s - (3 : K) * c₁ * c₁ * s + (8 : K) * c₁ * c₁)) / ((24 : K)))]⟩,
       ⟨1, 0, [(1 : K)]⟩,
       ⟨1, 0, [(1 : K)]⟩,
       ⟨2, 0, [(1 : K), (((-(5 : K) * c₁)) / ((3 : K)))]⟩,
       ⟨1, 0, [c₁]⟩,
       ⟨1, 0, [c₂]⟩,
       ⟨1, 0, [(1 : K)]⟩,
       ⟨1, 0, [c₁]⟩,
       ⟨1, 0, [c₂]⟩,
       ⟨1, 0, [(1 : K)]⟩,
       ⟨2, 0, [c₁, (((-(5 : K) * (v₁ : K) * c₁ * c₁)) / ((3 : K)))]⟩,
       ⟨1, 0, [c₂]⟩,
       ⟨1, 0, [(1 : K)]⟩,
       ⟨1, 2, [(((-(6 : K) * c₁)) / (c₂))]⟩,
       ⟨1, 2, [(-(6 : K))]⟩,
       ⟨1, 4, [((((18 : K) * c₁)) / (c₂))]⟩,
       ⟨1, 2, [((((3 : K) * c₁ * c₁)) / (c₂ * c₂))]⟩,
       ⟨1, 0, [(1 : K)]⟩,
       ⟨1, 1, [(((-(3 : K) * c₁ * c₁)) / ((2 : K) * c₂ * c₂))]⟩,
       ⟨1, 2, [(((-(9 : K) * c₁ * c₁ * c₁)) / ((4 : K) * c₂ * c₂ * c₂))]⟩,
       ⟨1, 2, [(((-(6 : K) * (v₁ : K) * c₁ * c₁ * c₁ * s - (32 : K) * (v₁ : K) * c₁ * c₁ * c₁ + (3 : K) * (v₂ : K) * c₁ * c₁ * c₁ * s + (9 : K) * (v₃ : K) * c₁ * c₁ * c₁ * s - (3 : K) * c₁ * c₁ * c₁ * s - (32 : K) * c₁ * c₁ * c₁)) / ((16 : K) * c₂ * c₂))]⟩,
       ⟨1, 2, [((((9 : K) * c₁ * c₁ * c₁)) / ((4 : K) * c₂ * c₂ * c₂))]⟩,
       ⟨1, 4, [((((27 : K) * c₁ * c₁ * c₁ * c₁)) / ((2 : K) * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 4, [((((27 : K) * c₁ * c₁ * c₁ * c₁)) / ((2 : K) * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 4, [((((27 : K) * c₁ * c₁ * c₁ * c₁)) / ((4 : K) * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 3, [(((-(9 : K) * c₁ * c₁ * c₁)) / ((2 : K) * c₂ * c₂ * c₂))]⟩,
       ⟨1, 3, [(((-(9 : K) * c₁ * c₁ * c₁)) / ((2 : K) * c₂ * c₂ * c₂))]⟩,
       ⟨1, 0, [(-(1 : K))]⟩,
       ⟨1, 0, [(((-(1 : K))) / ((2 : K)))]⟩,
       ⟨1, -1, [((c₂) / ((3 : K) * c₁))]⟩,
       ⟨1, 0, [(-(1 : K))]⟩,
       ⟨1, 0, [(-(2 : K))]⟩,
       ⟨1, 1, [((((3 : K) * c₁)) / (c₂))]⟩,
       ⟨⟨1, 3, [s]⟩, ⟨1, 3, [(-c₁ * s)]⟩, ⟨1, 2, [(((6 : K)) / (c₂))]⟩, ⟨1, 2, [(((-(6 : K) * c₁)) / (c₂))]⟩⟩,
       ⟨⟨1, 0, [(-(1 : K))]⟩, ⟨1, -1, [(-c₂)]⟩, ⟨1, 2, [((((3 : K) * c₁)) / (c₂ * c₂))]⟩, ⟨1, 1, [((((3 : K) * c₁)) / (c₂))]⟩⟩,
       ⟨⟨1, 0, [(((-(1 : K))) / ((2 : K)))]⟩, ⟨1, 0, [((c₁) / ((2 : K)))]⟩, ⟨1, 0, [(((1 : K)) / ((2 : K) * c₂))]⟩, ⟨1, 0, [(((-c₁)) / ((2 : K) * c₂))]⟩⟩⟩ := by
  dsimp (config := { zeta := true, beta := true, iota := true, proj := true }) only [B1StepStgCond]
  try generalize h__d6 : (((6 : K) * s * (v₁ : K)) - ((3 : K) * s * (v₂ : K)) - ((9 : K) * s * (v₃ : K)) + ((3 : K) * s) + ((32 : K) * (v₁ : K)) + (32 : K)) = d__6 at *
  try generalize h__d4 : (((18 : K) * s * (v₁ : K)) - ((9 : K) * s * (v₂ : K)) - ((33 : K) * s * (v₃ : K)) + ((9 : K) * s) + ((8 : K) * (v₃ : K))) = d__4 at *
  try generalize h__d1 : ((v₁ : K) - ((2 : K) * (v₃ : K)) + (1 : K)) = d__1 at *
  try generalize h__d5 : (((3 : K) * s) - (4 : K)) = d__5 at *
  try generalize h__d3 : ((v₁ : K) + (1 : K)) = d__3 at *
  refine ⟨⟨by omega, by omega, by omega, by omega, by omega, by omega,
      by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
      by omega, by omega, by omega, by omega⟩,
     ⟨by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero ((by norm_num : (-6 : K) ≠ 0)) (hc2))⟩, by b1_jp,
      (by b1_om), by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero ((by norm_num : (3 : K) ≠ 0)) hc1) (mul_ne_zero (mul_ne_zero ((by norm_num : (2 : K) ≠ 0)) hc2) hc2))⟩, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-3 : K) ≠ 0)) hs) hc1) hc1) (mul_ne_zero ((by norm_num : (2 : K) ≠ 0)) hc2))⟩, by b1_jp,
      (by b1_om), by b1_jp⟩,
     ⟨⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (9 : K) ≠ 0)) hs) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (2 : K) ≠ 0)) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (9 : K) ≠ 0)) hs) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (2 : K) ≠ 0)) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (9 : K) ≠ 0)) hs) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (2 : K) ≠ 0)) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-3 : K) ≠ 0)) hc1) hs) (hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-3 : K) ≠ 0)) hc1) hs) (hc2)), by b1_om, by b1_om, by b1_eq⟩,
      by b1_jp,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-3 : K) ≠ 0)) hc1) hc1) (mul_ne_zero (mul_ne_zero ((by norm_num : (2 : K) ≠ 0)) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩⟩,
     ⟨by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev⟩,
     ⟨by b1_jp, (by b1_om), by b1_jp, by b1_jp,
      by b1_jp, (by b1_om), by b1_jp,
      by b1_jp, by b1_jp, ⟨by b1_om, by b1_om, by b1_om, by b1_zto, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-1 : K) ≠ 0)) hc1) hc1) hc1) hs_nz3) (mul_ne_zero (mul_ne_zero ((by norm_num : (16 : K) ≠ 0)) hc2) hc2))⟩, by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-9 : K) ≠ 0)) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (2 : K) ≠ 0)) hc2) hc2) hc2))⟩, by b1_jp,
      (by b1_om), by b1_jp⟩,
     ⟨⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-27 : K) ≠ 0)) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (2 : K) ≠ 0)) hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-27 : K) ≠ 0)) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (2 : K) ≠ 0)) hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-27 : K) ≠ 0)) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (2 : K) ≠ 0)) hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (by norm_num : (-1 : K) ≠ 0), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero ((by norm_num : (-1 : K) ≠ 0)) ((by norm_num : (2 : K) ≠ 0))), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (hc2) (mul_ne_zero ((by norm_num : (3 : K) ≠ 0)) hc1)), by b1_om, by b1_om, by b1_eq⟩,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp⟩⟩

set_option maxHeartbeats 6000000 in
theorem classB1_c1b_Bm_gt2_s1b_norm {K : Type u} [Field K] [CharZero K]
    {F₀ F₁ F₂ F₃ : RatFunc K} {v₁ v₂ v₃ : ℤ} {c₁ c₂ : K}
    (hc1 : c₁ ≠ 0) (hc2 : c₂ ≠ 0)
    (hF₀ : HasOrdVal F₀ 0 1) (hF₁ : HasOrdVal F₁ v₁ c₁)
    (hF₂ : HasOrdVal F₂ v₂ c₂) (hF₃ : HasOrdVal F₃ v₃ 1)
    (hv2 : v₂ ≤ -2) (hv3 : v₃ ≠ 0) (hlo : -2 * v₂ - 1 < v₃ - v₁) (hd3 : v₁ - 2 * v₃ + 1 ≠ 0) (hv1ne : v₁ ≠ -1) :
    B1NormGoal F₀ F₁ F₂ F₃ := by
  have hv_nz1 : ((v₁ : K) - ((2 : K) * (v₃ : K)) + (1 : K)) ≠ 0 := by
    have heq : ((v₁ : K) - ((2 : K) * (v₃ : K)) + (1 : K)) = (((v₁ - ((2 : ℤ) * v₃) + (1 : ℤ)) : ℤ) : K) := by push_cast; ring
    rw [heq]; exact Int.cast_ne_zero.mpr (by omega)
  have hv_nz2 : (v₃ : K) ≠ 0 := by
    have heq : (v₃ : K) = ((v₃ : ℤ) : K) := rfl
    rw [heq]; exact Int.cast_ne_zero.mpr (by omega)
  have hv_nz3 : ((v₁ : K) + (1 : K)) ≠ 0 := by
    have heq : ((v₁ : K) + (1 : K)) = (((v₁ + (1 : ℤ)) : ℤ) : K) := by push_cast; ring
    rw [heq]; exact Int.cast_ne_zero.mpr (by omega)
  let sP0 : Polynomial K := polyOfList [((8 : K) * (v₃ : K)), (((18 : K) * (v₁ : K)) - ((9 : K) * (v₂ : K)) - ((33 : K) * (v₃ : K)) + (9 : K))]
  let sP1 : Polynomial K := polyOfList [(-4 : K), (3 : K)]
  let sP2 : Polynomial K := polyOfList [(((32 : K) * (v₁ : K)) + (32 : K)), (((6 : K) * (v₁ : K)) - ((3 : K) * (v₂ : K)) - ((9 : K) * (v₃ : K)) + (3 : K))]
  obtain ⟨s, hs, hs_all⟩ := exists_ne_zero_eval_ne_zero [sP0, sP1, sP2] (by
    intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl
    · exact poly_ne_zero_of_coeff 0 (by rw [polyOfList_coeff]; dsimp [listCoeff, List.getD]; exact (by have h_fac : ((8 : K) * (v₃ : K)) = (8 : K) * (v₃ : K) := (by ring); rw [h_fac]; exact mul_ne_zero ((by norm_num : (8 : K) ≠ 0)) hv_nz2 : ((8 : K) * (v₃ : K)) ≠ 0))
    · exact poly_ne_zero_of_coeff 0 (by rw [polyOfList_coeff]; dsimp [listCoeff, List.getD]; exact (by norm_num : (-4 : K) ≠ 0))
    · exact poly_ne_zero_of_coeff 0 (by rw [polyOfList_coeff]; dsimp [listCoeff, List.getD]; exact (by have h_fac : (((32 : K) * (v₁ : K)) + (32 : K)) = (32 : K) * ((v₁ : K) + (1 : K)) := (by ring); rw [h_fac]; exact mul_ne_zero ((by norm_num : (32 : K) ≠ 0)) hv_nz3 : (((32 : K) * (v₁ : K)) + (32 : K)) ≠ 0))
  )
  have hs_nz1 : (((18 : K) * s * (v₁ : K)) - ((9 : K) * s * (v₂ : K)) - ((33 : K) * s * (v₃ : K)) + ((9 : K) * s) + ((8 : K) * (v₃ : K))) ≠ 0 := by
    have hev := hs_all sP0 (by simp)
    convert hev using 1; simp only [sP0, polyOfList, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_zero]; ring
  have hs_nz2 : (((3 : K) * s) - (4 : K)) ≠ 0 := by
    have hev := hs_all sP1 (by simp)
    convert hev using 1; simp only [sP1, polyOfList, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_zero]; ring
  have hs_nz3 : (((6 : K) * s * (v₁ : K)) - ((3 : K) * s * (v₂ : K)) - ((9 : K) * s * (v₃ : K)) + ((3 : K) * s) + ((32 : K) * (v₁ : K)) + (32 : K)) ≠ 0 := by
    have hev := hs_all sP2 (by simp)
    convert hev using 1; simp only [sP2, polyOfList, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_zero]; ring
  have hcM0 := c1b_Bm_gt2_s1b_M0_cond v₁ v₂ v₃ hc1 hc2 hs hv2 hv3 hlo hd3 hv1ne hv_nz1 hv_nz2 hv_nz3 hs_nz1 hs_nz2 hs_nz3
  have hM0 := mkB1CurveBlockD_xtK hF₀ hF₁ hF₂ hF₃ 4 (by b1_om) (-v₂) (-v₁ - 1) 1 (by b1_om) 0 1
    (C_k := (((1 : K)) / (c₂))) (A_k := (1 : K)) (div_ne_zero ((by norm_num : (1 : K) ≠ 0)) (hc2)) (by norm_num : (1 : K) ≠ 0) (.XE (.TE 0)) (.XL) hcM0.1 hcM0.2.1
    (v₁ - v₂) 0 _ _ (by b1_om) (by b1_om) hcM0.2.2.1 hcM0.2.2.2
  have hcM1 := c1b_Bm_gt2_s1b_M1_cond v₁ v₂ v₃ hc1 hc2 hs hv2 hv3 hlo hd3 hv1ne hv_nz1 hv_nz2 hv_nz3 hs_nz1 hs_nz2 hs_nz3
  have hM1 := mkB1CurveBlockD_xtK hF₀ hF₁ hF₂ hF₃ 4 (by b1_om) (-v₂) (-v₁ - 1) 1 (by b1_om) 0 1
    (C_k := (((2 : K)) / (c₂))) (A_k := s) (div_ne_zero ((by norm_num : (2 : K) ≠ 0)) (hc2)) hs (.XE (.TE 0)) (.XL) hcM1.1 hcM1.2.1
    (v₁ - v₂) 0 _ _ (by b1_om) (by b1_om) hcM1.2.2.1 hcM1.2.2.2
  have hcM2 := c1b_Bm_gt2_s1b_M2_cond v₁ v₂ v₃ hc1 hc2 hs hv2 hv3 hlo hd3 hv1ne hv_nz1 hv_nz2 hv_nz3 hs_nz1 hs_nz2 hs_nz3
  have hM2 := mkB1CurveBlockD_xtK hF₀ hF₁ hF₂ hF₃ 4 (by b1_om) (-v₂) (-v₁ - 1) 1 (by b1_om) 0 1
    (C_k := (((1 : K)) / (c₂))) (A_k := (2 : K)) (div_ne_zero ((by norm_num : (1 : K) ≠ 0)) (hc2)) (by norm_num : (2 : K) ≠ 0) (.XE (.TE 0)) (.XL) hcM2.1 hcM2.2.1
    (v₁ - v₂) 0 _ _ (by b1_om) (by b1_om) hcM2.2.2.1 hcM2.2.2.2
  have hcM3 := c1b_Bm_gt2_s1b_M3_cond v₁ v₂ v₃ hc1 hc2 hs hv2 hv3 hlo hd3 hv1ne hv_nz1 hv_nz2 hv_nz3 hs_nz1 hs_nz2 hs_nz3
  have hM3 := mkB1CurveBlockD_xtK hF₀ hF₁ hF₂ hF₃ 4 (by b1_om) (-v₂) (-v₁ - 1) 1 (by b1_om) 0 1
    (C_k := (((3 : K)) / (c₂))) (A_k := (1 : K)) (div_ne_zero ((by norm_num : (3 : K) ≠ 0)) (hc2)) (by norm_num : (1 : K) ≠ 0) (.XE (.TE 0)) (.XL) hcM3.1 hcM3.2.1
    (v₁ - v₂) 0 _ _ (by b1_om) (by b1_om) hcM3.2.2.1 hcM3.2.2.2
  have hcM4 := c1b_Bm_gt2_s1b_M4_cond v₁ v₂ v₃ hc1 hc2 hs hv2 hv3 hlo hd3 hv1ne hv_nz1 hv_nz2 hv_nz3 hs_nz1 hs_nz2 hs_nz3
  have hM4 := mkB1CurveBlockD_xtK hF₀ hF₁ hF₂ hF₃ 4 (by b1_om) (-v₂) (-v₁ - 1) 1 (by b1_om) 0 1
    (C_k := (((1 : K)) / (c₂))) (A_k := (3 : K)) (div_ne_zero ((by norm_num : (1 : K) ≠ 0)) (hc2)) (by norm_num : (3 : K) ≠ 0) (.XE (.TE 0)) (.XL) hcM4.1 hcM4.2.1
    (v₁ - v₂) 0 _ _ (by b1_om) (by b1_om) hcM4.2.2.1 hcM4.2.2.2
  have hcM5 := c1b_Bm_gt2_s1b_M5_cond v₁ v₂ v₃ hc1 hc2 hs hv2 hv3 hlo hd3 hv1ne hv_nz1 hv_nz2 hv_nz3 hs_nz1 hs_nz2 hs_nz3
  have hM5 := mkB1CurveBlockD_xtK hF₀ hF₁ hF₂ hF₃ 4 (by b1_om) (-v₂) (-v₁ - 1) 1 (by b1_om) 0 1
    (C_k := (((2 : K)) / (c₂))) (A_k := (3 : K)) (div_ne_zero ((by norm_num : (2 : K) ≠ 0)) (hc2)) (by norm_num : (3 : K) ≠ 0) (.XE (.TE 0)) (.XL) hcM5.1 hcM5.2.1
    (v₁ - v₂) 0 _ _ (by b1_om) (by b1_om) hcM5.2.2.1 hcM5.2.2.2
  have hL0 := b1_step_ord_xt_staged hF₀ hF₁ hF₂ hF₃ hM0.2.2 hM1.2.2 hM2.2.2 _ _ _ _ _ (c1b_Bm_gt2_s1b_L0_cond v₁ v₂ v₃ hc1 hc2 hs hv2 hv3 hlo hd3 hv1ne hv_nz1 hv_nz2 hv_nz3 hs_nz1 hs_nz2 hs_nz3)
  have hL1 := b1_step_ord_xt_staged hF₀ hF₁ hF₂ hF₃ hL0.2.1 hM3.2.2 hM4.2.2 _ _ _ _ _ (c1b_Bm_gt2_s1b_L1_cond v₁ v₂ v₃ hc1 hc2 hs hv2 hv3 hlo hd3 hv1ne hv_nz1 hv_nz2 hv_nz3 hs_nz1 hs_nz2 hs_nz3)
  have hL2 := b1_step_ord_xt_staged hF₀ hF₁ hF₂ hF₃ hL0.2.2.1 hL1.2.2.1 hM5.2.2 _ _ _ _ _ (c1b_Bm_gt2_s1b_L2_cond v₁ v₂ v₃ hc1 hc2 hs hv2 hv3 hlo hd3 hv1ne hv_nz1 hv_nz2 hv_nz3 hs_nz1 hs_nz2 hs_nz3)
  have hL3 := b1_step_ord_xt_staged hF₀ hF₁ hF₂ hF₃ hL0.2.2.2 hL1.2.2.2 hL2.2.2.2 _ _ _ _ _ (c1b_Bm_gt2_s1b_L3_cond v₁ v₂ v₃ hc1 hc2 hs hv2 hv3 hlo hd3 hv1ne hv_nz1 hv_nz2 hv_nz3 hs_nz1 hs_nz2 hs_nz3)
  have hR0 := b1_step_ord_xt_staged hF₀ hF₁ hF₂ hF₃ hM2.2.2 hM4.2.2 hM5.2.2 _ _ _ _ _ (c1b_Bm_gt2_s1b_R0_cond v₁ v₂ v₃ hc1 hc2 hs hv2 hv3 hlo hd3 hv1ne hv_nz1 hv_nz2 hv_nz3 hs_nz1 hs_nz2 hs_nz3)
  have hR1 := b1_step_ord_xt_staged hF₀ hF₁ hF₂ hF₃ hM1.2.2 hM3.2.2 hR0.2.2.2 _ _ _ _ _ (c1b_Bm_gt2_s1b_R1_cond v₁ v₂ v₃ hc1 hc2 hs hv2 hv3 hlo hd3 hv1ne hv_nz1 hv_nz2 hv_nz3 hs_nz1 hs_nz2 hs_nz3)
  have hR2 := b1_step_ord_xt_staged hF₀ hF₁ hF₂ hF₃ hM0.2.2 hR1.2.2.1 hR0.2.2.1 _ _ _ _ _ (c1b_Bm_gt2_s1b_R2_cond v₁ v₂ v₃ hc1 hc2 hs hv2 hv3 hlo hd3 hv1ne hv_nz1 hv_nz2 hv_nz3 hs_nz1 hs_nz2 hs_nz3)
  have hR3 := b1_step_ord_xt_staged hF₀ hF₁ hF₂ hF₃ hR2.2.1 hR1.2.1 hR0.2.1 _ _ _ _ _ (c1b_Bm_gt2_s1b_R3_cond v₁ v₂ v₃ hc1 hc2 hs hv2 hv3 hlo hd3 hv1ne hv_nz1 hv_nz2 hv_nz3 hs_nz1 hs_nz2 hs_nz3)
  refine finish_xt_chamber ⟨hM0.1, hM0.2.1⟩ ⟨hM1.1, hM1.2.1⟩ ⟨hM2.1, hM2.2.1⟩
    ⟨hM3.1, hM3.2.1⟩ ⟨hM4.1, hM4.2.1⟩ ⟨hM5.1, hM5.2.1⟩
    hL0.1 hL1.1 hL2.1 hL3.1 hR0.1 hR1.1 hR2.1 hR3.1 1 0 1 ?_
  simp only [leftPath, rightPath, step₁₂₃, step₁₂₄, step₁₃₄, step₂₃₄, onTriple, readTriple,
    Function.update_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Fin.isValue, Fin.reduceEq, ↓reduceIte]
  exact pgl2_of_ord_neK hL2.2.1 hR3.2.2.1 0 1 (by dsimp; omega)

end IntegrableSystems.Simplex.ThreeFold.ClassB1GenD7b
