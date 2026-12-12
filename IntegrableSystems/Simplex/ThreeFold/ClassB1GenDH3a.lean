module

public import IntegrableSystems.Simplex.ThreeFold.ClassB1Staged

@[expose] public section

namespace IntegrableSystems.Simplex.ThreeFold.ClassB1GenDH3a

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
private theorem cHD2_lt1_M0_cond {K : Type u} [Field K] [CharZero K]
    (v₁ v₂ v₃ : ℤ) {c₁ c₂ s : K}
    (hc1 : c₁ ≠ 0) (hc2 : c₂ ≠ 0) (hs : s ≠ 0)
    (hv1 : v₁ ≤ -2)
    (hv2 : 0 ≤ v₂)
    (hv3 : v₃ = 0)
    (hcmp : 0 < v₁ + v₂ + 2)
    (hv_nz1 : ((v₁ : K) + (1 : K)) ≠ 0)
    (hv_nz2 : ((v₁ : K) - (v₂ : K)) ≠ 0)
    (hs_nz1 : (((9 : K) * s) - (2 : K)) ≠ 0)
    (hs_nz2 : (((9 : K) * s * (v₁ : K)) - (s * (v₂ : K)) + ((8 : K) * s) - ((2 : K) * (v₁ : K)) - (2 : K)) ≠ 0)
    (hs_nz3 : ((s * (v₁ : K)) - (s * (v₂ : K)) - ((2 : K) * (v₁ : K)) - (2 : K)) ≠ 0) :
    XTCondQ (.XE (.TE 0)) 0 ((v₂) * 1 + (-v₂)) ⟨5, 0, [1]⟩ ⟨5, 0, [c₂ * ((((1 : K)) / (c₂)))]⟩ ∧
    XTCondQ (.XL) (match (.XE (.TE 0) : XTMode) with | .XL => 0 | .XR => (v₂) * 1 + (-v₂) | .XE _ => 0) ((0) * 1 + (-v₁ - 1))
      (xtAddJ (.XE (.TE 0)) ⟨5, 0, [1]⟩ ⟨5, 0, [c₂ * ((((1 : K)) / (c₂)))]⟩) ⟨5, 1, [s]⟩ ∧
    JPDivOK ⟨5, 0, [-((c₁) * ((((1 : K)) / (c₂))))]⟩ (xtAddJ (.XL) (xtAddJ (.XE (.TE 0)) ⟨5, 0, [1]⟩ ⟨5, 0, [c₂ * ((((1 : K)) / (c₂)))]⟩) ⟨5, 1, [s]⟩) ⟨4, 0, [(((-c₁)) / ((2 : K) * c₂))]⟩ ∧
    JPDivOK (jpMul ⟨5, 1, [s]⟩ ⟨4, 0, [(((-c₁)) / ((2 : K) * c₂))]⟩) ⟨5, 0, [(((1 : K)) / (c₂))]⟩ ⟨3, 1, [(((-c₁ * s)) / ((2 : K)))]⟩ := by
  try generalize h__d4 : (((9 : K) * s * (v₁ : K)) - (s * (v₂ : K)) + ((8 : K) * s) - ((2 : K) * (v₁ : K)) - (2 : K)) = d__4 at *
  try generalize h__d5 : ((s * (v₁ : K)) - (s * (v₂ : K)) - ((2 : K) * (v₁ : K)) - (2 : K)) = d__5 at *
  try generalize h__d3 : (((9 : K) * s) - (2 : K)) = d__3 at *
  try generalize h__d2 : ((v₁ : K) - (v₂ : K)) = d__2 at *
  try generalize h__d1 : ((v₁ : K) + (1 : K)) = d__1 at *
  refine ⟨⟨by b1_om, by b1_om, by b1_om, by b1_zto, by b1_nz_goal (by norm_num : (2 : K) ≠ 0)⟩, (by b1_om),
    ⟨by b1_om, by b1_nz_goal (by norm_num : (2 : K) ≠ 0), by b1_om, by b1_om, by b1_eq⟩,
    ⟨by b1_om, by b1_nz_goal (div_ne_zero ((by norm_num : (1 : K) ≠ 0)) (hc2)), by b1_om, by b1_om, by b1_eq⟩⟩

set_option linter.unusedVariables false in
private theorem cHD2_lt1_M1_cond {K : Type u} [Field K] [CharZero K]
    (v₁ v₂ v₃ : ℤ) {c₁ c₂ s : K}
    (hc1 : c₁ ≠ 0) (hc2 : c₂ ≠ 0) (hs : s ≠ 0)
    (hv1 : v₁ ≤ -2)
    (hv2 : 0 ≤ v₂)
    (hv3 : v₃ = 0)
    (hcmp : 0 < v₁ + v₂ + 2)
    (hv_nz1 : ((v₁ : K) + (1 : K)) ≠ 0)
    (hv_nz2 : ((v₁ : K) - (v₂ : K)) ≠ 0)
    (hs_nz1 : (((9 : K) * s) - (2 : K)) ≠ 0)
    (hs_nz2 : (((9 : K) * s * (v₁ : K)) - (s * (v₂ : K)) + ((8 : K) * s) - ((2 : K) * (v₁ : K)) - (2 : K)) ≠ 0)
    (hs_nz3 : ((s * (v₁ : K)) - (s * (v₂ : K)) - ((2 : K) * (v₁ : K)) - (2 : K)) ≠ 0) :
    XTCondQ (.XE (.TE 0)) 0 ((v₂) * 1 + (-v₂)) ⟨5, 0, [1]⟩ ⟨5, 0, [c₂ * ((((2 : K)) / (c₂)))]⟩ ∧
    XTCondQ (.XL) (match (.XE (.TE 0) : XTMode) with | .XL => 0 | .XR => (v₂) * 1 + (-v₂) | .XE _ => 0) ((0) * 1 + (-v₁ - 1))
      (xtAddJ (.XE (.TE 0)) ⟨5, 0, [1]⟩ ⟨5, 0, [c₂ * ((((2 : K)) / (c₂)))]⟩) ⟨5, 1, [(1 : K)]⟩ ∧
    JPDivOK ⟨5, 0, [-((c₁) * ((((2 : K)) / (c₂))))]⟩ (xtAddJ (.XL) (xtAddJ (.XE (.TE 0)) ⟨5, 0, [1]⟩ ⟨5, 0, [c₂ * ((((2 : K)) / (c₂)))]⟩) ⟨5, 1, [(1 : K)]⟩) ⟨4, 0, [(((-(2 : K) * c₁)) / ((3 : K) * c₂))]⟩ ∧
    JPDivOK (jpMul ⟨5, 1, [(1 : K)]⟩ ⟨4, 0, [(((-(2 : K) * c₁)) / ((3 : K) * c₂))]⟩) ⟨5, 0, [(((2 : K)) / (c₂))]⟩ ⟨4, 1, [(((-c₁)) / ((3 : K)))]⟩ := by
  try generalize h__d4 : (((9 : K) * s * (v₁ : K)) - (s * (v₂ : K)) + ((8 : K) * s) - ((2 : K) * (v₁ : K)) - (2 : K)) = d__4 at *
  try generalize h__d5 : ((s * (v₁ : K)) - (s * (v₂ : K)) - ((2 : K) * (v₁ : K)) - (2 : K)) = d__5 at *
  try generalize h__d3 : (((9 : K) * s) - (2 : K)) = d__3 at *
  try generalize h__d2 : ((v₁ : K) - (v₂ : K)) = d__2 at *
  try generalize h__d1 : ((v₁ : K) + (1 : K)) = d__1 at *
  refine ⟨⟨by b1_om, by b1_om, by b1_om, by b1_zto, by b1_nz_goal (by norm_num : (3 : K) ≠ 0)⟩, (by b1_om),
    ⟨by b1_om, by b1_nz_goal (by norm_num : (3 : K) ≠ 0), by b1_om, by b1_om, by b1_eq⟩,
    ⟨by b1_om, by b1_nz_goal (div_ne_zero ((by norm_num : (2 : K) ≠ 0)) (hc2)), by b1_om, by b1_om, by b1_eq⟩⟩

set_option linter.unusedVariables false in
private theorem cHD2_lt1_M2_cond {K : Type u} [Field K] [CharZero K]
    (v₁ v₂ v₃ : ℤ) {c₁ c₂ s : K}
    (hc1 : c₁ ≠ 0) (hc2 : c₂ ≠ 0) (hs : s ≠ 0)
    (hv1 : v₁ ≤ -2)
    (hv2 : 0 ≤ v₂)
    (hv3 : v₃ = 0)
    (hcmp : 0 < v₁ + v₂ + 2)
    (hv_nz1 : ((v₁ : K) + (1 : K)) ≠ 0)
    (hv_nz2 : ((v₁ : K) - (v₂ : K)) ≠ 0)
    (hs_nz1 : (((9 : K) * s) - (2 : K)) ≠ 0)
    (hs_nz2 : (((9 : K) * s * (v₁ : K)) - (s * (v₂ : K)) + ((8 : K) * s) - ((2 : K) * (v₁ : K)) - (2 : K)) ≠ 0)
    (hs_nz3 : ((s * (v₁ : K)) - (s * (v₂ : K)) - ((2 : K) * (v₁ : K)) - (2 : K)) ≠ 0) :
    XTCondQ (.XE (.TE 0)) 0 ((v₂) * 1 + (-v₂)) ⟨5, 0, [1]⟩ ⟨5, 0, [c₂ * ((((1 : K)) / (c₂)))]⟩ ∧
    XTCondQ (.XL) (match (.XE (.TE 0) : XTMode) with | .XL => 0 | .XR => (v₂) * 1 + (-v₂) | .XE _ => 0) ((0) * 1 + (-v₁ - 1))
      (xtAddJ (.XE (.TE 0)) ⟨5, 0, [1]⟩ ⟨5, 0, [c₂ * ((((1 : K)) / (c₂)))]⟩) ⟨5, 1, [(2 : K)]⟩ ∧
    JPDivOK ⟨5, 0, [-((c₁) * ((((1 : K)) / (c₂))))]⟩ (xtAddJ (.XL) (xtAddJ (.XE (.TE 0)) ⟨5, 0, [1]⟩ ⟨5, 0, [c₂ * ((((1 : K)) / (c₂)))]⟩) ⟨5, 1, [(2 : K)]⟩) ⟨4, 0, [(((-c₁)) / ((2 : K) * c₂))]⟩ ∧
    JPDivOK (jpMul ⟨5, 1, [(2 : K)]⟩ ⟨4, 0, [(((-c₁)) / ((2 : K) * c₂))]⟩) ⟨5, 0, [(((1 : K)) / (c₂))]⟩ ⟨4, 1, [(-c₁)]⟩ := by
  try generalize h__d4 : (((9 : K) * s * (v₁ : K)) - (s * (v₂ : K)) + ((8 : K) * s) - ((2 : K) * (v₁ : K)) - (2 : K)) = d__4 at *
  try generalize h__d5 : ((s * (v₁ : K)) - (s * (v₂ : K)) - ((2 : K) * (v₁ : K)) - (2 : K)) = d__5 at *
  try generalize h__d3 : (((9 : K) * s) - (2 : K)) = d__3 at *
  try generalize h__d2 : ((v₁ : K) - (v₂ : K)) = d__2 at *
  try generalize h__d1 : ((v₁ : K) + (1 : K)) = d__1 at *
  refine ⟨⟨by b1_om, by b1_om, by b1_om, by b1_zto, by b1_nz_goal (by norm_num : (2 : K) ≠ 0)⟩, (by b1_om),
    ⟨by b1_om, by b1_nz_goal (by norm_num : (2 : K) ≠ 0), by b1_om, by b1_om, by b1_eq⟩,
    ⟨by b1_om, by b1_nz_goal (div_ne_zero ((by norm_num : (1 : K) ≠ 0)) (hc2)), by b1_om, by b1_om, by b1_eq⟩⟩

set_option linter.unusedVariables false in
private theorem cHD2_lt1_M3_cond {K : Type u} [Field K] [CharZero K]
    (v₁ v₂ v₃ : ℤ) {c₁ c₂ s : K}
    (hc1 : c₁ ≠ 0) (hc2 : c₂ ≠ 0) (hs : s ≠ 0)
    (hv1 : v₁ ≤ -2)
    (hv2 : 0 ≤ v₂)
    (hv3 : v₃ = 0)
    (hcmp : 0 < v₁ + v₂ + 2)
    (hv_nz1 : ((v₁ : K) + (1 : K)) ≠ 0)
    (hv_nz2 : ((v₁ : K) - (v₂ : K)) ≠ 0)
    (hs_nz1 : (((9 : K) * s) - (2 : K)) ≠ 0)
    (hs_nz2 : (((9 : K) * s * (v₁ : K)) - (s * (v₂ : K)) + ((8 : K) * s) - ((2 : K) * (v₁ : K)) - (2 : K)) ≠ 0)
    (hs_nz3 : ((s * (v₁ : K)) - (s * (v₂ : K)) - ((2 : K) * (v₁ : K)) - (2 : K)) ≠ 0) :
    XTCondQ (.XE (.TE 0)) 0 ((v₂) * 1 + (-v₂)) ⟨5, 0, [1]⟩ ⟨5, 0, [c₂ * ((((3 : K)) / (c₂)))]⟩ ∧
    XTCondQ (.XL) (match (.XE (.TE 0) : XTMode) with | .XL => 0 | .XR => (v₂) * 1 + (-v₂) | .XE _ => 0) ((0) * 1 + (-v₁ - 1))
      (xtAddJ (.XE (.TE 0)) ⟨5, 0, [1]⟩ ⟨5, 0, [c₂ * ((((3 : K)) / (c₂)))]⟩) ⟨5, 1, [(1 : K)]⟩ ∧
    JPDivOK ⟨5, 0, [-((c₁) * ((((3 : K)) / (c₂))))]⟩ (xtAddJ (.XL) (xtAddJ (.XE (.TE 0)) ⟨5, 0, [1]⟩ ⟨5, 0, [c₂ * ((((3 : K)) / (c₂)))]⟩) ⟨5, 1, [(1 : K)]⟩) ⟨4, 0, [(((-(3 : K) * c₁)) / ((4 : K) * c₂))]⟩ ∧
    JPDivOK (jpMul ⟨5, 1, [(1 : K)]⟩ ⟨4, 0, [(((-(3 : K) * c₁)) / ((4 : K) * c₂))]⟩) ⟨5, 0, [(((3 : K)) / (c₂))]⟩ ⟨4, 1, [(((-c₁)) / ((4 : K)))]⟩ := by
  try generalize h__d4 : (((9 : K) * s * (v₁ : K)) - (s * (v₂ : K)) + ((8 : K) * s) - ((2 : K) * (v₁ : K)) - (2 : K)) = d__4 at *
  try generalize h__d5 : ((s * (v₁ : K)) - (s * (v₂ : K)) - ((2 : K) * (v₁ : K)) - (2 : K)) = d__5 at *
  try generalize h__d3 : (((9 : K) * s) - (2 : K)) = d__3 at *
  try generalize h__d2 : ((v₁ : K) - (v₂ : K)) = d__2 at *
  try generalize h__d1 : ((v₁ : K) + (1 : K)) = d__1 at *
  refine ⟨⟨by b1_om, by b1_om, by b1_om, by b1_zto, by b1_nz_goal (by norm_num : (4 : K) ≠ 0)⟩, (by b1_om),
    ⟨by b1_om, by b1_nz_goal (by norm_num : (4 : K) ≠ 0), by b1_om, by b1_om, by b1_eq⟩,
    ⟨by b1_om, by b1_nz_goal (div_ne_zero ((by norm_num : (3 : K) ≠ 0)) (hc2)), by b1_om, by b1_om, by b1_eq⟩⟩

set_option linter.unusedVariables false in
private theorem cHD2_lt1_M4_cond {K : Type u} [Field K] [CharZero K]
    (v₁ v₂ v₃ : ℤ) {c₁ c₂ s : K}
    (hc1 : c₁ ≠ 0) (hc2 : c₂ ≠ 0) (hs : s ≠ 0)
    (hv1 : v₁ ≤ -2)
    (hv2 : 0 ≤ v₂)
    (hv3 : v₃ = 0)
    (hcmp : 0 < v₁ + v₂ + 2)
    (hv_nz1 : ((v₁ : K) + (1 : K)) ≠ 0)
    (hv_nz2 : ((v₁ : K) - (v₂ : K)) ≠ 0)
    (hs_nz1 : (((9 : K) * s) - (2 : K)) ≠ 0)
    (hs_nz2 : (((9 : K) * s * (v₁ : K)) - (s * (v₂ : K)) + ((8 : K) * s) - ((2 : K) * (v₁ : K)) - (2 : K)) ≠ 0)
    (hs_nz3 : ((s * (v₁ : K)) - (s * (v₂ : K)) - ((2 : K) * (v₁ : K)) - (2 : K)) ≠ 0) :
    XTCondQ (.XE (.TE 0)) 0 ((v₂) * 1 + (-v₂)) ⟨5, 0, [1]⟩ ⟨5, 0, [c₂ * ((((1 : K)) / (c₂)))]⟩ ∧
    XTCondQ (.XL) (match (.XE (.TE 0) : XTMode) with | .XL => 0 | .XR => (v₂) * 1 + (-v₂) | .XE _ => 0) ((0) * 1 + (-v₁ - 1))
      (xtAddJ (.XE (.TE 0)) ⟨5, 0, [1]⟩ ⟨5, 0, [c₂ * ((((1 : K)) / (c₂)))]⟩) ⟨5, 1, [(3 : K)]⟩ ∧
    JPDivOK ⟨5, 0, [-((c₁) * ((((1 : K)) / (c₂))))]⟩ (xtAddJ (.XL) (xtAddJ (.XE (.TE 0)) ⟨5, 0, [1]⟩ ⟨5, 0, [c₂ * ((((1 : K)) / (c₂)))]⟩) ⟨5, 1, [(3 : K)]⟩) ⟨4, 0, [(((-c₁)) / ((2 : K) * c₂))]⟩ ∧
    JPDivOK (jpMul ⟨5, 1, [(3 : K)]⟩ ⟨4, 0, [(((-c₁)) / ((2 : K) * c₂))]⟩) ⟨5, 0, [(((1 : K)) / (c₂))]⟩ ⟨4, 1, [(((-(3 : K) * c₁)) / ((2 : K)))]⟩ := by
  try generalize h__d4 : (((9 : K) * s * (v₁ : K)) - (s * (v₂ : K)) + ((8 : K) * s) - ((2 : K) * (v₁ : K)) - (2 : K)) = d__4 at *
  try generalize h__d5 : ((s * (v₁ : K)) - (s * (v₂ : K)) - ((2 : K) * (v₁ : K)) - (2 : K)) = d__5 at *
  try generalize h__d3 : (((9 : K) * s) - (2 : K)) = d__3 at *
  try generalize h__d2 : ((v₁ : K) - (v₂ : K)) = d__2 at *
  try generalize h__d1 : ((v₁ : K) + (1 : K)) = d__1 at *
  refine ⟨⟨by b1_om, by b1_om, by b1_om, by b1_zto, by b1_nz_goal (by norm_num : (2 : K) ≠ 0)⟩, (by b1_om),
    ⟨by b1_om, by b1_nz_goal (by norm_num : (2 : K) ≠ 0), by b1_om, by b1_om, by b1_eq⟩,
    ⟨by b1_om, by b1_nz_goal (div_ne_zero ((by norm_num : (1 : K) ≠ 0)) (hc2)), by b1_om, by b1_om, by b1_eq⟩⟩

set_option linter.unusedVariables false in
private theorem cHD2_lt1_M5_cond {K : Type u} [Field K] [CharZero K]
    (v₁ v₂ v₃ : ℤ) {c₁ c₂ s : K}
    (hc1 : c₁ ≠ 0) (hc2 : c₂ ≠ 0) (hs : s ≠ 0)
    (hv1 : v₁ ≤ -2)
    (hv2 : 0 ≤ v₂)
    (hv3 : v₃ = 0)
    (hcmp : 0 < v₁ + v₂ + 2)
    (hv_nz1 : ((v₁ : K) + (1 : K)) ≠ 0)
    (hv_nz2 : ((v₁ : K) - (v₂ : K)) ≠ 0)
    (hs_nz1 : (((9 : K) * s) - (2 : K)) ≠ 0)
    (hs_nz2 : (((9 : K) * s * (v₁ : K)) - (s * (v₂ : K)) + ((8 : K) * s) - ((2 : K) * (v₁ : K)) - (2 : K)) ≠ 0)
    (hs_nz3 : ((s * (v₁ : K)) - (s * (v₂ : K)) - ((2 : K) * (v₁ : K)) - (2 : K)) ≠ 0) :
    XTCondQ (.XE (.TE 0)) 0 ((v₂) * 1 + (-v₂)) ⟨5, 0, [1]⟩ ⟨5, 0, [c₂ * ((((2 : K)) / (c₂)))]⟩ ∧
    XTCondQ (.XL) (match (.XE (.TE 0) : XTMode) with | .XL => 0 | .XR => (v₂) * 1 + (-v₂) | .XE _ => 0) ((0) * 1 + (-v₁ - 1))
      (xtAddJ (.XE (.TE 0)) ⟨5, 0, [1]⟩ ⟨5, 0, [c₂ * ((((2 : K)) / (c₂)))]⟩) ⟨5, 1, [(3 : K)]⟩ ∧
    JPDivOK ⟨5, 0, [-((c₁) * ((((2 : K)) / (c₂))))]⟩ (xtAddJ (.XL) (xtAddJ (.XE (.TE 0)) ⟨5, 0, [1]⟩ ⟨5, 0, [c₂ * ((((2 : K)) / (c₂)))]⟩) ⟨5, 1, [(3 : K)]⟩) ⟨4, 0, [(((-(2 : K) * c₁)) / ((3 : K) * c₂))]⟩ ∧
    JPDivOK (jpMul ⟨5, 1, [(3 : K)]⟩ ⟨4, 0, [(((-(2 : K) * c₁)) / ((3 : K) * c₂))]⟩) ⟨5, 0, [(((2 : K)) / (c₂))]⟩ ⟨4, 1, [(-c₁)]⟩ := by
  try generalize h__d4 : (((9 : K) * s * (v₁ : K)) - (s * (v₂ : K)) + ((8 : K) * s) - ((2 : K) * (v₁ : K)) - (2 : K)) = d__4 at *
  try generalize h__d5 : ((s * (v₁ : K)) - (s * (v₂ : K)) - ((2 : K) * (v₁ : K)) - (2 : K)) = d__5 at *
  try generalize h__d3 : (((9 : K) * s) - (2 : K)) = d__3 at *
  try generalize h__d2 : ((v₁ : K) - (v₂ : K)) = d__2 at *
  try generalize h__d1 : ((v₁ : K) + (1 : K)) = d__1 at *
  refine ⟨⟨by b1_om, by b1_om, by b1_om, by b1_zto, by b1_nz_goal (by norm_num : (3 : K) ≠ 0)⟩, (by b1_om),
    ⟨by b1_om, by b1_nz_goal (by norm_num : (3 : K) ≠ 0), by b1_om, by b1_om, by b1_eq⟩,
    ⟨by b1_om, by b1_nz_goal (div_ne_zero ((by norm_num : (2 : K) ≠ 0)) (hc2)), by b1_om, by b1_om, by b1_eq⟩⟩

set_option linter.unusedVariables false in
set_option maxHeartbeats 2400000 in
private theorem cHD2_lt1_L0_cond {K : Type u} [Field K] [CharZero K]
    (v₁ v₂ v₃ : ℤ) {c₁ c₂ s : K}
    (hc1 : c₁ ≠ 0) (hc2 : c₂ ≠ 0) (hs : s ≠ 0)
    (hv1 : v₁ ≤ -2)
    (hv2 : 0 ≤ v₂)
    (hv3 : v₃ = 0)
    (hcmp : 0 < v₁ + v₂ + 2)
    (hv_nz1 : ((v₁ : K) + (1 : K)) ≠ 0)
    (hv_nz2 : ((v₁ : K) - (v₂ : K)) ≠ 0)
    (hs_nz1 : (((9 : K) * s) - (2 : K)) ≠ 0)
    (hs_nz2 : (((9 : K) * s * (v₁ : K)) - (s * (v₂ : K)) + ((8 : K) * s) - ((2 : K) * (v₁ : K)) - (2 : K)) ≠ 0)
    (hs_nz3 : ((s * (v₁ : K)) - (s * (v₂ : K)) - ((2 : K) * (v₁ : K)) - (2 : K)) ≠ 0) :
    B1StepStgCond ⟨.XE (.TL), .XR, .XE (.TL), .XL, .XL, .XE (.TR), .XL, .XL, .XR, .XE (.TE 0), .XE (.TE 1), .XL, .XR, .XL, .XL, .XL⟩ (v₁) (v₂) (0) (c₁) c₂
      ⟨(-v₁ - 1), 0, (-v₂), (v₁ - v₂)⟩ ⟨(-v₁ - 1), 0, (-v₂), (v₁ - v₂)⟩ ⟨(-v₁ - 1), 0, (-v₂), (v₁ - v₂)⟩
      ⟨⟨5, 1, [s]⟩, ⟨3, 1, [(((-c₁ * s)) / ((2 : K)))]⟩, ⟨5, 0, [(((1 : K)) / (c₂))]⟩, ⟨4, 0, [(((-c₁)) / ((2 : K) * c₂))]⟩⟩
      ⟨⟨5, 1, [(1 : K)]⟩, ⟨4, 1, [(((-c₁)) / ((3 : K)))]⟩, ⟨5, 0, [(((2 : K)) / (c₂))]⟩, ⟨4, 0, [(((-(2 : K) * c₁)) / ((3 : K) * c₂))]⟩⟩
      ⟨⟨5, 1, [(2 : K)]⟩, ⟨4, 1, [(-c₁)]⟩, ⟨5, 0, [(((1 : K)) / (c₂))]⟩, ⟨4, 0, [(((-c₁)) / ((2 : K) * c₂))]⟩⟩
      ⟨(-2 * v₁ - 2), (-v₁ - 1), (-v₁ - v₂ - 1), (-v₂ - 1)⟩ ⟨0, (v₁ + v₂ + 2), (-2 * v₂ - 1), (v₁ - v₂)⟩ ⟨0, (v₁ + 1), (-v₂), (v₁ - v₂)⟩
      ⟨⟨3, 1, [(((-c₁ * s)) / ((2 : K) * c₂))]⟩,
       ⟨3, 1, [(((-(2 : K) * c₁)) / ((3 : K) * c₂))]⟩,
       ⟨3, 1, [(((-c₁)) / (c₂))]⟩,
       ⟨2, 2, [s]⟩,
       ⟨2, 1, [(((2 : K)) / (c₂)), (((-(2 : K) * c₁ * s)) / (c₂))]⟩,
       ⟨3, 1, [(((-c₁ * s)) / (c₂ * c₂))]⟩,
       ⟨3, 0, [(((-c₁)) / ((2 : K) * c₂ * c₂)), (((c₁ * c₁ * s)) / ((2 : K) * c₂ * c₂))]⟩,
       ⟨3, 0, [(((c₁ * c₁)) / ((3 : K) * c₂ * c₂))]⟩,
       ⟨3, 3, [(((-c₁ * s)) / (c₂))]⟩,
       ⟨2, 1, [(((-c₁ * c₁ * c₁)) / ((3 : K) * c₂ * c₂ * c₂))]⟩,
       ⟨2, 2, [(((-c₁ * c₁ * c₁ * s)) / ((6 : K) * c₂ * c₂))]⟩,
       ⟨3, 3, [((((2 : K) * c₁ * c₁ * s)) / ((3 : K) * c₂))]⟩,
       ⟨3, 2, [(((-c₁ * c₁)) / ((3 : K) * c₂)), (((-c₁ * c₁ * c₁ * s)) / ((3 : K) * c₂))]⟩,
       ⟨3, 3, [(((-c₁ * c₁ * c₁ * s)) / ((3 : K) * c₂ * c₂ * c₂))]⟩,
       ⟨2, 2, [(((-c₁ * s)) / ((2 : K)))]⟩,
       ⟨2, 1, [(((-c₁)) / (c₂))]⟩,
       ⟨3, -1, [(((-c₂ * c₂)) / (c₁ * s)), (-c₂ * c₂)]⟩,
       ⟨3, 0, [(((-(2 : K) * c₁)) / ((3 : K)))]⟩,
       ⟨2, 0, [(1 : K), (-c₁ * s)]⟩,
       ⟨3, 0, [(1 : K), (c₁ * s)]⟩,
       ⟨3, 0, [(1 : K), (-c₁ * s)]⟩,
       ⟨2, 0, [c₁, (-(v₁ : K) * c₁ * c₁ * s)]⟩,
       ⟨1, 0, [c₂]⟩,
       ⟨1, 0, [(1 : K)]⟩,
       ⟨3, 0, [c₁, ((v₁ : K) * c₁ * c₁ * s), ((((v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * s * s - (v₁ : K) * c₁ * c₁ * c₁ * s * s)) / ((2 : K)))]⟩,
       ⟨3, 0, [c₂, ((v₂ : K) * c₁ * c₂ * s), ((((v₂ : K) * (v₂ : K) * c₁ * c₁ * c₂ * s * s - (v₂ : K) * c₁ * c₁ * c₂ * s * s)) / ((2 : K)))]⟩,
       ⟨1, 0, [(1 : K)]⟩,
       ⟨3, 0, [c₁, (-(v₁ : K) * c₁ * c₁ * s), ((((v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * s * s - (v₁ : K) * c₁ * c₁ * c₁ * s * s)) / ((2 : K)))]⟩,
       ⟨3, 0, [c₂, (-(v₂ : K) * c₁ * c₂ * s), ((((v₂ : K) * (v₂ : K) * c₁ * c₁ * c₂ * s * s - (v₂ : K) * c₁ * c₁ * c₂ * s * s)) / ((2 : K)))]⟩,
       ⟨2, 0, [(1 : K)]⟩,
       ⟨2, 1, [((((2 : K) * c₁)) / (c₂)), (((-(2 : K) * (v₁ : K) * c₁ * c₁ * s - (2 : K) * c₁ * c₁ * s)) / (c₂))]⟩,
       ⟨1, 1, [(2 : K)]⟩,
       ⟨1, 2, [((((2 : K) * c₁)) / (c₂))]⟩,
       ⟨3, 1, [(((-c₁ * c₁ * s)) / (c₂ * c₂)), (((-(v₁ : K) * c₁ * c₁ * c₁ * s * s)) / (c₂ * c₂)), (((-(v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * s * s * s + (v₁ : K) * c₁ * c₁ * c₁ * c₁ * s * s * s)) / ((2 : K) * c₂ * c₂))]⟩,
       ⟨3, 1, [(((-c₁ * s)) / (c₂)), (((-(v₂ : K) * c₁ * c₁ * s * s)) / (c₂)), (((-(v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * s * s * s + (v₂ : K) * c₁ * c₁ * c₁ * s * s * s)) / ((2 : K) * c₂))]⟩,
       ⟨2, 0, [(((c₁ * c₁)) / ((3 : K) * c₂ * c₂))]⟩,
       ⟨3, 0, [(((-c₁ * c₁ * c₁)) / ((6 : K) * c₂ * c₂ * c₂)), ((((v₂ : K) * c₁ * c₁ * c₁ * c₁ * s + c₁ * c₁ * c₁ * c₁ * s)) / ((6 : K) * c₂ * c₂ * c₂)), (((-(v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s)) / ((12 : K) * c₂ * c₂ * c₂))]⟩,
       ⟨3, 0, [(((-c₁ * c₁)) / ((6 : K) * c₂ * c₂)), ((((v₁ : K) * c₁ * c₁ * c₁ * s + c₁ * c₁ * c₁ * s)) / ((2 : K) * c₂ * c₂)), (((-(v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * s * s - (v₁ : K) * c₁ * c₁ * c₁ * c₁ * s * s)) / ((4 : K) * c₂ * c₂))]⟩,
       ⟨2, 2, [(((-(v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - c₁ * c₁ * c₁ * c₁ * c₁ * s * s)) / ((3 : K) * c₂ * c₂ * c₂ * c₂)), (((-(v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s - (2 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s + (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s)) / ((6 : K) * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨2, 2, [(((c₁ * c₁ * c₁ * c₁ * c₁ * s)) / ((3 : K) * c₂ * c₂ * c₂ * c₂ * c₂)), ((((v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s)) / ((3 : K) * c₂ * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨2, 3, [((((2 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s + (2 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s)) / ((3 : K) * c₂ * c₂ * c₂ * c₂ * c₂)), (((-(v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s - (2 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s - (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s - (2 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s)) / ((3 : K) * c₂ * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨2, 3, [((((v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s + c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s)) / ((3 : K) * c₂ * c₂ * c₂ * c₂ * c₂)), ((((v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s + (2 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s - (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s)) / ((6 : K) * c₂ * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨2, 2, [(((c₁ * c₁ * c₁ * c₁ * s)) / ((3 : K) * c₂ * c₂ * c₂ * c₂)), ((((v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s)) / ((3 : K) * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨2, 2, [(((c₁ * c₁ * c₁ * c₁ * s)) / ((3 : K) * c₂ * c₂ * c₂ * c₂)), ((((v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s)) / ((3 : K) * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨2, 1, [(-(2 : K) * (v₁ : K) * c₁ * s - (2 : K) * c₁ * s), ((3 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * s * s + (4 : K) * (v₁ : K) * c₁ * c₁ * s * s + (v₂ : K) * c₁ * c₁ * s * s + (2 : K) * c₁ * c₁ * s * s)]⟩,
       ⟨2, 1, [(-(v₁ : K) * c₁ * s - c₁ * s), ((((v₁ : K) * (v₁ : K) * c₁ * c₁ * s * s + (v₂ : K) * c₁ * c₁ * s * s)) / ((2 : K)))]⟩,
       ⟨2, 0, [(((-c₂)) / (c₁)), ((v₁ : K) * c₂ * s - (v₂ : K) * c₂ * s)]⟩,
       ⟨2, -1, [(((-(1 : K))) / ((2 : K) * c₁ * s * ((v₁ : K) + (1 : K)))), (((-(3 : K) * (v₁ : K) * (v₁ : K) - (4 : K) * (v₁ : K) - (v₂ : K) - (2 : K))) / ((4 : K) * ((v₁ : K) + (1 : K)) * ((v₁ : K) + (1 : K))))]⟩,
       ⟨2, -1, [(((-(1 : K))) / (c₁ * s * ((v₁ : K) + (1 : K)))), (((-(v₁ : K) * (v₁ : K) - (v₂ : K))) / ((2 : K) * ((v₁ : K) + (1 : K)) * ((v₁ : K) + (1 : K))))]⟩,
       ⟨2, 0, [(((-c₁)) / (c₂)), (((-(v₁ : K) * c₁ * c₁ * s + (v₂ : K) * c₁ * c₁ * s)) / (c₂))]⟩,
       ⟨⟨2, 1, [(((-(1 : K))) / ((2 : K) * c₁ * ((v₁ : K) + (1 : K)))), (((-(3 : K) * (v₁ : K) * (v₁ : K) * s - (4 : K) * (v₁ : K) * s - (v₂ : K) * s - (2 : K) * s)) / ((4 : K) * ((v₁ : K) + (1 : K)) * ((v₁ : K) + (1 : K))))]⟩, ⟨2, 1, [(((1 : K)) / ((2 : K) * ((v₁ : K) + (1 : K)))), ((((v₁ : K) * (v₁ : K) * c₁ * s + (v₂ : K) * c₁ * s)) / ((4 : K) * ((v₁ : K) + (1 : K)) * ((v₁ : K) + (1 : K))))]⟩, ⟨2, 0, [(((-(1 : K))) / (c₁ * c₂ * s * ((v₁ : K) + (1 : K)))), (((-(3 : K) * (v₁ : K) * (v₁ : K) - (2 : K) * (v₁ : K) - (v₂ : K))) / ((2 : K) * c₂ * ((v₁ : K) + (1 : K)) * ((v₁ : K) + (1 : K))))]⟩, ⟨2, 0, [(((1 : K)) / (c₂ * s * ((v₁ : K) + (1 : K)))), ((((v₁ : K) * (v₁ : K) * c₁ + (v₂ : K) * c₁)) / ((2 : K) * c₂ * ((v₁ : K) + (1 : K)) * ((v₁ : K) + (1 : K))))]⟩⟩,
       ⟨⟨2, 1, [(-(2 : K) * (v₁ : K) * c₁ * s - (2 : K) * c₁ * s), ((3 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * s * s + (4 : K) * (v₁ : K) * c₁ * c₁ * s * s + (v₂ : K) * c₁ * c₁ * s * s + (2 : K) * c₁ * c₁ * s * s)]⟩, ⟨1, 0, [(-(2 : K) * (v₁ : K) * c₁ * c₂ - (2 : K) * c₁ * c₂)]⟩, ⟨1, 1, [(((-c₁ * s)) / (c₂ * c₂))]⟩, ⟨2, 0, [(((-c₁)) / (c₂)), (((-(v₁ : K) * c₁ * c₁ * s + (v₂ : K) * c₁ * c₁ * s)) / (c₂))]⟩⟩,
       ⟨⟨1, 1, [(-(v₁ : K) * c₁ * s - c₁ * s)]⟩, ⟨1, 1, [((((2 : K) * (v₁ : K) * c₁ * c₁ * s + (2 : K) * c₁ * c₁ * s)) / ((3 : K)))]⟩, ⟨1, 0, [(((1 : K)) / ((2 : K) * c₂))]⟩, ⟨1, 0, [(((-c₁)) / ((3 : K) * c₂))]⟩⟩⟩ := by
  dsimp (config := { zeta := true, beta := true, iota := true, proj := true }) only [B1StepStgCond]
  try generalize h__d4 : (((9 : K) * s * (v₁ : K)) - (s * (v₂ : K)) + ((8 : K) * s) - ((2 : K) * (v₁ : K)) - (2 : K)) = d__4 at *
  try generalize h__d5 : ((s * (v₁ : K)) - (s * (v₂ : K)) - ((2 : K) * (v₁ : K)) - (2 : K)) = d__5 at *
  try generalize h__d3 : (((9 : K) * s) - (2 : K)) = d__3 at *
  try generalize h__d2 : ((v₁ : K) - (v₂ : K)) = d__2 at *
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
      ⟨by b1_om, by b1_om, by b1_om, by b1_zto, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-1 : K) ≠ 0)) hv_nz1) hs) hs) hc1) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (3 : K) ≠ 0)) hc2) hc2) hc2) hc2))⟩, by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp⟩,
     ⟨⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-1 : K) ≠ 0)) hs) hc1) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (3 : K) ≠ 0)) hc2) hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-1 : K) ≠ 0)) hs) hc1) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (3 : K) ≠ 0)) hc2) hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-1 : K) ≠ 0)) hs) hc1) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (3 : K) ≠ 0)) hc2) hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-2 : K) ≠ 0)) hc1) hs) hv_nz1, by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-1 : K) ≠ 0)) hc1) hs) hv_nz1, by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero ((by norm_num : (-1 : K) ≠ 0)) hc2) (hc1)), by b1_om, by b1_om, by b1_eq⟩,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp⟩⟩

set_option linter.unusedVariables false in
set_option maxHeartbeats 2400000 in
private theorem cHD2_lt1_L1_cond {K : Type u} [Field K] [CharZero K]
    (v₁ v₂ v₃ : ℤ) {c₁ c₂ s : K}
    (hc1 : c₁ ≠ 0) (hc2 : c₂ ≠ 0) (hs : s ≠ 0)
    (hv1 : v₁ ≤ -2)
    (hv2 : 0 ≤ v₂)
    (hv3 : v₃ = 0)
    (hcmp : 0 < v₁ + v₂ + 2)
    (hv_nz1 : ((v₁ : K) + (1 : K)) ≠ 0)
    (hv_nz2 : ((v₁ : K) - (v₂ : K)) ≠ 0)
    (hs_nz1 : (((9 : K) * s) - (2 : K)) ≠ 0)
    (hs_nz2 : (((9 : K) * s * (v₁ : K)) - (s * (v₂ : K)) + ((8 : K) * s) - ((2 : K) * (v₁ : K)) - (2 : K)) ≠ 0)
    (hs_nz3 : ((s * (v₁ : K)) - (s * (v₂ : K)) - ((2 : K) * (v₁ : K)) - (2 : K)) ≠ 0) :
    B1StepStgCond ⟨.XE (.TL), .XR, .XE (.TL), .XL, .XL, .XE (.TR), .XL, .XL, .XR, .XL, .XR, .XL, .XR, .XL, .XL, .XL⟩ (v₁) (v₂) (0) (c₁) c₂
      ⟨(-2 * v₁ - 2), (-v₁ - 1), (-v₁ - v₂ - 1), (-v₂ - 1)⟩ ⟨(-v₁ - 1), 0, (-v₂), (v₁ - v₂)⟩ ⟨(-v₁ - 1), 0, (-v₂), (v₁ - v₂)⟩
      ⟨⟨2, 1, [(((-(1 : K))) / ((2 : K) * c₁ * ((v₁ : K) + (1 : K)))), (((-(3 : K) * (v₁ : K) * (v₁ : K) * s - (4 : K) * (v₁ : K) * s - (v₂ : K) * s - (2 : K) * s)) / ((4 : K) * ((v₁ : K) + (1 : K)) * ((v₁ : K) + (1 : K))))]⟩, ⟨2, 1, [(((1 : K)) / ((2 : K) * ((v₁ : K) + (1 : K)))), ((((v₁ : K) * (v₁ : K) * c₁ * s + (v₂ : K) * c₁ * s)) / ((4 : K) * ((v₁ : K) + (1 : K)) * ((v₁ : K) + (1 : K))))]⟩, ⟨2, 0, [(((-(1 : K))) / (c₁ * c₂ * s * ((v₁ : K) + (1 : K)))), (((-(3 : K) * (v₁ : K) * (v₁ : K) - (2 : K) * (v₁ : K) - (v₂ : K))) / ((2 : K) * c₂ * ((v₁ : K) + (1 : K)) * ((v₁ : K) + (1 : K))))]⟩, ⟨2, 0, [(((1 : K)) / (c₂ * s * ((v₁ : K) + (1 : K)))), ((((v₁ : K) * (v₁ : K) * c₁ + (v₂ : K) * c₁)) / ((2 : K) * c₂ * ((v₁ : K) + (1 : K)) * ((v₁ : K) + (1 : K))))]⟩⟩
      ⟨⟨5, 1, [(1 : K)]⟩, ⟨4, 1, [(((-c₁)) / ((4 : K)))]⟩, ⟨5, 0, [(((3 : K)) / (c₂))]⟩, ⟨4, 0, [(((-(3 : K) * c₁)) / ((4 : K) * c₂))]⟩⟩
      ⟨⟨5, 1, [(3 : K)]⟩, ⟨4, 1, [(((-(3 : K) * c₁)) / ((2 : K)))]⟩, ⟨5, 0, [(((1 : K)) / (c₂))]⟩, ⟨4, 0, [(((-c₁)) / ((2 : K) * c₂))]⟩⟩
      ⟨(-3 * v₁ - 3), (-2 * v₁ - 2), (-2 * v₁ - v₂ - 2), (-v₁ - v₂ - 2)⟩ ⟨0, (2 * v₁ + v₂ + 3), (-v₁ - 2 * v₂ - 2), (v₁ - v₂)⟩ ⟨0, (2 * v₁ + 2), (-v₁ - v₂ - 1), (v₁ - v₂)⟩
      ⟨⟨2, 1, [(((-(1 : K))) / ((2 : K) * c₁ * c₂ * s * ((v₁ : K) + (1 : K)) * ((v₁ : K) + (1 : K)))), (((-(2 : K) * (v₁ : K) * (v₁ : K) - (2 : K) * (v₁ : K) - (v₂ : K) - (1 : K))) / ((2 : K) * c₂ * ((v₁ : K) + (1 : K)) * ((v₁ : K) + (1 : K)) * ((v₁ : K) + (1 : K))))]⟩,
       ⟨2, 1, [(((-(3 : K) * c₁)) / ((4 : K) * c₂))]⟩,
       ⟨2, 1, [(((-(3 : K) * c₁)) / ((2 : K) * c₂))]⟩,
       ⟨2, 2, [(((-(1 : K))) / ((2 : K) * c₁ * ((v₁ : K) + (1 : K)))), (((-(3 : K) * (v₁ : K) * (v₁ : K) * s - (4 : K) * (v₁ : K) * s - (v₂ : K) * s - (2 : K) * s)) / ((4 : K) * ((v₁ : K) + (1 : K)) * ((v₁ : K) + (1 : K))))]⟩,
       ⟨2, 1, [(((-(3 : K))) / (c₁ * c₂ * s * ((v₁ : K) + (1 : K)))), (((-(18 : K) * (v₁ : K) * (v₁ : K) - (3 : K) * (v₁ : K) - (6 : K) * (v₂ : K) + (9 : K))) / ((4 : K) * c₂ * ((v₁ : K) + (1 : K)) * ((v₁ : K) + (1 : K))))]⟩,
       ⟨2, 1, [(((3 : K)) / ((4 : K) * ((v₁ : K) + (1 : K)) * c₂ * c₂)), ((((9 : K) * (v₁ : K) * (v₁ : K) * c₁ * s + (12 : K) * (v₁ : K) * c₁ * s + (3 : K) * (v₂ : K) * c₁ * s + (6 : K) * c₁ * s)) / ((8 : K) * c₂ * c₂ * ((v₁ : K) + (1 : K)) * ((v₁ : K) + (1 : K))))]⟩,
       ⟨2, 0, [(((1 : K)) / (s * ((v₁ : K) + (1 : K)) * c₂ * c₂)), ((((2 : K) * (v₁ : K) * (v₁ : K) * c₁ - (3 : K) * (v₁ : K) * c₁ + (2 : K) * (v₂ : K) * c₁ - (3 : K) * c₁)) / ((4 : K) * c₂ * c₂ * ((v₁ : K) + (1 : K)) * ((v₁ : K) + (1 : K))))]⟩,
       ⟨2, 0, [((((3 : K) * c₁ * c₁)) / ((8 : K) * c₂ * c₂))]⟩,
       ⟨2, 3, [(((-(3 : K))) / ((2 : K) * c₁ * c₂ * s * ((v₁ : K) + (1 : K)) * ((v₁ : K) + (1 : K)))), (((-(6 : K) * (v₁ : K) * (v₁ : K) - (6 : K) * (v₁ : K) - (3 : K) * (v₂ : K) - (3 : K))) / ((2 : K) * c₂ * ((v₁ : K) + (1 : K)) * ((v₁ : K) + (1 : K)) * ((v₁ : K) + (1 : K))))]⟩,
       ⟨2, 1, [((((9 : K) * c₁ * c₁)) / ((8 : K) * s * ((v₁ : K) + (1 : K)) * c₂ * c₂ * c₂)), ((((9 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ + (9 : K) * (v₂ : K) * c₁ * c₁ * c₁)) / ((16 : K) * ((v₁ : K) + (1 : K)) * ((v₁ : K) + (1 : K)) * c₂ * c₂ * c₂))]⟩,
       ⟨2, 2, [((((3 : K) * c₁ * c₁)) / ((16 : K) * ((v₁ : K) + (1 : K)) * c₂ * c₂)), ((((3 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * s + (3 : K) * (v₂ : K) * c₁ * c₁ * c₁ * s)) / ((32 : K) * c₂ * c₂ * ((v₁ : K) + (1 : K)) * ((v₁ : K) + (1 : K))))]⟩,
       ⟨2, 3, [(((-(9 : K) * c₁)) / ((16 : K) * c₂ * ((v₁ : K) + (1 : K)))), (((-(27 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * s - (36 : K) * (v₁ : K) * c₁ * c₁ * s - (9 : K) * (v₂ : K) * c₁ * c₁ * s - (18 : K) * c₁ * c₁ * s)) / ((32 : K) * c₂ * ((v₁ : K) + (1 : K)) * ((v₁ : K) + (1 : K))))]⟩,
       ⟨2, 2, [((((3 : K) * c₁)) / ((4 : K) * c₂ * s * ((v₁ : K) + (1 : K)))), ((((6 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ + (9 : K) * (v₁ : K) * c₁ * c₁ + (6 : K) * (v₂ : K) * c₁ * c₁ + (9 : K) * c₁ * c₁)) / ((16 : K) * c₂ * ((v₁ : K) + (1 : K)) * ((v₁ : K) + (1 : K))))]⟩,
       ⟨2, 3, [(((-(9 : K) * c₁)) / ((16 : K) * s * ((v₁ : K) + (1 : K)) * ((v₁ : K) + (1 : K)) * c₂ * c₂ * c₂)), (((-(18 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ - (18 : K) * (v₁ : K) * c₁ * c₁ - (9 : K) * (v₂ : K) * c₁ * c₁ - (9 : K) * c₁ * c₁)) / ((16 : K) * c₂ * c₂ * c₂ * ((v₁ : K) + (1 : K)) * ((v₁ : K) + (1 : K)) * ((v₁ : K) + (1 : K))))]⟩,
       ⟨2, 2, [(((1 : K)) / ((2 : K) * ((v₁ : K) + (1 : K)))), ((((v₁ : K) * (v₁ : K) * c₁ * s + (v₂ : K) * c₁ * s)) / ((4 : K) * ((v₁ : K) + (1 : K)) * ((v₁ : K) + (1 : K))))]⟩,
       ⟨2, 1, [(((3 : K)) / (c₂ * s * ((v₁ : K) + (1 : K)))), ((((3 : K) * (v₁ : K) * (v₁ : K) * c₁ + (3 : K) * (v₂ : K) * c₁)) / ((2 : K) * c₂ * ((v₁ : K) + (1 : K)) * ((v₁ : K) + (1 : K))))]⟩,
       ⟨2, -1, [((((4 : K) * (v₁ : K) * c₂ * c₂ + (4 : K) * c₂ * c₂)) / ((3 : K))), (((-(6 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₂ * c₂ * s - (5 : K) * (v₁ : K) * c₁ * c₂ * c₂ * s - (2 : K) * (v₂ : K) * c₁ * c₂ * c₂ * s - c₁ * c₂ * c₂ * s)) / ((3 : K)))]⟩,
       ⟨2, 0, [((((3 : K) * (v₁ : K) * c₁ * c₁ * s + (3 : K) * c₁ * c₁ * s)) / ((8 : K))), (((-(3 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * s * s - (3 : K) * (v₂ : K) * c₁ * c₁ * c₁ * s * s)) / ((16 : K)))]⟩,
       ⟨2, 0, [(1 : K), (((-(7 : K) * c₁ * s)) / ((4 : K)))]⟩,
       ⟨2, 0, [(1 : K), ((((3 : K) * c₁ * s)) / ((4 : K)))]⟩,
       ⟨2, 0, [(1 : K), (((-(3 : K) * c₁ * s)) / ((4 : K)))]⟩,
       ⟨2, 0, [c₁, (((-(7 : K) * (v₁ : K) * c₁ * c₁ * s)) / ((4 : K)))]⟩,
       ⟨1, 0, [c₂]⟩,
       ⟨1, 0, [(1 : K)]⟩,
       ⟨2, 0, [c₁, ((((3 : K) * (v₁ : K) * c₁ * c₁ * s)) / ((4 : K)))]⟩,
       ⟨2, 0, [c₂, ((((3 : K) * (v₂ : K) * c₁ * c₂ * s)) / ((4 : K)))]⟩,
       ⟨1, 0, [(1 : K)]⟩,
       ⟨1, 0, [c₁]⟩,
       ⟨1, 0, [c₂]⟩,
       ⟨2, 0, [(1 : K)]⟩,
       ⟨2, 1, [(((-(3 : K))) / (c₂ * s * ((v₁ : K) + (1 : K)))), ((((3 : K) * (v₁ : K) * (v₁ : K) * c₁ + (18 : K) * (v₁ : K) * c₁ - (6 : K) * (v₂ : K) * c₁ + (9 : K) * c₁)) / ((4 : K) * c₂ * ((v₁ : K) + (1 : K)) * ((v₁ : K) + (1 : K))))]⟩,
       ⟨1, 1, [(((-(3 : K))) / (c₁ * s * ((v₁ : K) + (1 : K))))]⟩,
       ⟨1, 2, [(((9 : K)) / (c₁ * c₂ * s * s * ((v₁ : K) + (1 : K)) * ((v₁ : K) + (1 : K))))]⟩,
       ⟨2, 1, [((((3 : K) * c₁)) / ((4 : K) * ((v₁ : K) + (1 : K)) * c₂ * c₂)), ((((27 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * s + (33 : K) * (v₁ : K) * c₁ * c₁ * s + (6 : K) * (v₂ : K) * c₁ * c₁ * s + (12 : K) * c₁ * c₁ * s)) / ((16 : K) * c₂ * c₂ * ((v₁ : K) + (1 : K)) * ((v₁ : K) + (1 : K))))]⟩,
       ⟨2, 1, [(((3 : K)) / ((4 : K) * c₂ * ((v₁ : K) + (1 : K)))), ((((18 : K) * (v₁ : K) * (v₁ : K) * c₁ * s + (9 : K) * (v₁ : K) * (v₂ : K) * c₁ * s + (24 : K) * (v₁ : K) * c₁ * s + (15 : K) * (v₂ : K) * c₁ * s + (12 : K) * c₁ * s)) / ((16 : K) * c₂ * ((v₁ : K) + (1 : K)) * ((v₁ : K) + (1 : K))))]⟩,
       ⟨2, 0, [((((3 : K) * c₁ * c₁)) / ((8 : K) * c₂ * c₂))]⟩,
       ⟨1, 0, [((((3 : K) * c₁ * c₁)) / ((8 : K) * s * ((v₁ : K) + (1 : K)) * c₂ * c₂ * c₂))]⟩,
       ⟨2, 0, [((((3 : K) * c₁ * c₁)) / ((8 : K) * c₂ * c₂))]⟩,
       ⟨2, 1, [((((9 : K) * c₁ * c₁ * c₁)) / ((32 : K) * ((v₁ : K) + (1 : K)) * c₂ * c₂ * c₂ * c₂)), ((((81 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * s + (99 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * s + (18 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s + (36 : K) * c₁ * c₁ * c₁ * c₁ * s)) / ((128 : K) * ((v₁ : K) + (1 : K)) * ((v₁ : K) + (1 : K)) * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨2, 2, [((((27 : K) * c₁ * c₁ * c₁)) / ((32 : K) * s * ((v₁ : K) + (1 : K)) * ((v₁ : K) + (1 : K)) * c₂ * c₂ * c₂ * c₂ * c₂)), ((((297 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ + (297 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ + (108 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (108 : K) * c₁ * c₁ * c₁ * c₁)) / ((128 : K) * ((v₁ : K) + (1 : K)) * ((v₁ : K) + (1 : K)) * ((v₁ : K) + (1 : K)) * c₂ * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨2, 2, [((((27 : K) * c₁ * c₁ * c₁)) / ((32 : K) * s * ((v₁ : K) + (1 : K)) * ((v₁ : K) + (1 : K)) * c₂ * c₂ * c₂ * c₂ * c₂)), ((((216 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ + (135 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ + (108 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (27 : K) * c₁ * c₁ * c₁ * c₁)) / ((128 : K) * ((v₁ : K) + (1 : K)) * ((v₁ : K) + (1 : K)) * ((v₁ : K) + (1 : K)) * c₂ * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 2, [((((27 : K) * c₁ * c₁ * c₁)) / ((32 : K) * s * ((v₁ : K) + (1 : K)) * ((v₁ : K) + (1 : K)) * c₂ * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨2, 2, [((((27 : K) * c₁ * c₁)) / ((32 : K) * s * ((v₁ : K) + (1 : K)) * ((v₁ : K) + (1 : K)) * c₂ * c₂ * c₂ * c₂)), ((((216 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ + (81 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ + (216 : K) * (v₁ : K) * c₁ * c₁ * c₁ + (189 : K) * (v₂ : K) * c₁ * c₁ * c₁ + (108 : K) * c₁ * c₁ * c₁)) / ((128 : K) * ((v₁ : K) + (1 : K)) * ((v₁ : K) + (1 : K)) * ((v₁ : K) + (1 : K)) * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨2, 2, [((((27 : K) * c₁ * c₁)) / ((32 : K) * s * ((v₁ : K) + (1 : K)) * ((v₁ : K) + (1 : K)) * c₂ * c₂ * c₂ * c₂)), ((((216 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ + (81 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ + (216 : K) * (v₁ : K) * c₁ * c₁ * c₁ + (189 : K) * (v₂ : K) * c₁ * c₁ * c₁ + (108 : K) * c₁ * c₁ * c₁)) / ((128 : K) * ((v₁ : K) + (1 : K)) * ((v₁ : K) + (1 : K)) * ((v₁ : K) + (1 : K)) * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨2, 0, [(-(1 : K)), ((((3 : K) * (v₁ : K) * c₁ * s + (3 : K) * c₁ * s)) / ((4 : K)))]⟩,
       ⟨1, 0, [(-(1 : K))]⟩,
       ⟨2, 0, [(((-c₂)) / (c₁)), ((((3 : K) * (v₁ : K) * c₂ * s - (3 : K) * (v₂ : K) * c₂ * s)) / ((4 : K)))]⟩,
       ⟨1, 0, [(-(1 : K))]⟩,
       ⟨1, 0, [(-(1 : K))]⟩,
       ⟨2, 0, [(((-c₁)) / (c₂)), (((-(3 : K) * (v₁ : K) * c₁ * c₁ * s + (3 : K) * (v₂ : K) * c₁ * c₁ * s)) / ((4 : K) * c₂))]⟩,
       ⟨⟨1, 2, [(((1 : K)) / ((2 : K) * c₁ * ((v₁ : K) + (1 : K))))]⟩, ⟨1, 2, [(((-(1 : K))) / ((2 : K) * ((v₁ : K) + (1 : K))))]⟩, ⟨1, 1, [(((3 : K)) / (c₁ * c₂ * s * ((v₁ : K) + (1 : K))))]⟩, ⟨1, 1, [(((-(3 : K))) / (c₂ * s * ((v₁ : K) + (1 : K))))]⟩⟩,
       ⟨⟨2, 0, [(-(1 : K)), ((((3 : K) * (v₁ : K) * c₁ * s + (3 : K) * c₁ * s)) / ((4 : K)))]⟩, ⟨2, -1, [((((4 : K) * (v₁ : K) * c₁ * c₂ + (4 : K) * c₁ * c₂)) / ((3 : K))), (((-(6 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₂ * s - (3 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₂ * s - (8 : K) * (v₁ : K) * c₁ * c₁ * c₂ * s - (5 : K) * (v₂ : K) * c₁ * c₁ * c₂ * s - (4 : K) * c₁ * c₁ * c₂ * s)) / ((3 : K)))]⟩, ⟨2, 1, [(((3 : K)) / ((4 : K) * ((v₁ : K) + (1 : K)) * c₂ * c₂)), ((((9 : K) * (v₁ : K) * (v₁ : K) * c₁ * s + (12 : K) * (v₁ : K) * c₁ * s + (3 : K) * (v₂ : K) * c₁ * s + (6 : K) * c₁ * s)) / ((8 : K) * c₂ * c₂ * ((v₁ : K) + (1 : K)) * ((v₁ : K) + (1 : K))))]⟩, ⟨2, 0, [(((-c₁)) / (c₂)), (((-(3 : K) * (v₁ : K) * c₁ * c₁ * s + (3 : K) * (v₂ : K) * c₁ * c₁ * s)) / ((4 : K) * c₂))]⟩⟩,
       ⟨⟨1, 0, [(-(1 : K))]⟩, ⟨1, 0, [(((-(3 : K) * (v₁ : K) * c₁ * c₁ * s - (3 : K) * c₁ * c₁ * s)) / ((8 : K)))]⟩, ⟨1, 0, [(((-(1 : K))) / (c₁ * c₂ * s * ((v₁ : K) + (1 : K))))]⟩, ⟨1, 0, [(((-(3 : K) * c₁)) / ((8 : K) * c₂))]⟩⟩⟩ := by
  dsimp (config := { zeta := true, beta := true, iota := true, proj := true }) only [B1StepStgCond]
  try generalize h__d4 : (((9 : K) * s * (v₁ : K)) - (s * (v₂ : K)) + ((8 : K) * s) - ((2 : K) * (v₁ : K)) - (2 : K)) = d__4 at *
  try generalize h__d5 : ((s * (v₁ : K)) - (s * (v₂ : K)) - ((2 : K) * (v₁ : K)) - (2 : K)) = d__5 at *
  try generalize h__d3 : (((9 : K) * s) - (2 : K)) = d__3 at *
  try generalize h__d2 : ((v₁ : K) - (v₂ : K)) = d__2 at *
  try generalize h__d1 : ((v₁ : K) + (1 : K)) = d__1 at *
  refine ⟨⟨by omega, by omega, by omega, by omega, by omega, by omega,
      by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
      by omega, by omega, by omega, by omega⟩,
     ⟨by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero ((by norm_num : (-3 : K) ≠ 0)) (mul_ne_zero (mul_ne_zero (mul_ne_zero (hc1) hc2) hs) hv_nz1))⟩, by b1_jp,
      (by b1_om), by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero ((by norm_num : (1 : K) ≠ 0)) (mul_ne_zero (mul_ne_zero (mul_ne_zero (hs) hv_nz1) hc2) hc2))⟩, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero ((by norm_num : (3 : K) ≠ 0)) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (4 : K) ≠ 0)) hc2) hs) hv_nz1))⟩, by b1_jp,
      (by b1_om), by b1_jp⟩,
     ⟨⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero ((by norm_num : (-9 : K) ≠ 0)) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (16 : K) ≠ 0)) hs) hv_nz1) hv_nz1) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero ((by norm_num : (-9 : K) ≠ 0)) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (16 : K) ≠ 0)) hs) hv_nz1) hv_nz1) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero ((by norm_num : (-9 : K) ≠ 0)) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (16 : K) ≠ 0)) hs) hv_nz1) hv_nz1) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero ((by norm_num : (-3 : K) ≠ 0)) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (2 : K) ≠ 0)) hc1) hc2) hs) hv_nz1) hv_nz1)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero ((by norm_num : (-3 : K) ≠ 0)) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (2 : K) ≠ 0)) hc1) hc2) hs) hv_nz1) hv_nz1)), by b1_om, by b1_om, by b1_eq⟩,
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
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp⟩,
     ⟨⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-27 : K) ≠ 0)) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (32 : K) ≠ 0)) hs) hv_nz1) hv_nz1) hc2) hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-27 : K) ≠ 0)) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (32 : K) ≠ 0)) hs) hv_nz1) hv_nz1) hc2) hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-27 : K) ≠ 0)) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (32 : K) ≠ 0)) hs) hv_nz1) hv_nz1) hc2) hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (by norm_num : (-1 : K) ≠ 0), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (by norm_num : (-1 : K) ≠ 0), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero ((by norm_num : (-1 : K) ≠ 0)) hc2) (hc1)), by b1_om, by b1_om, by b1_eq⟩,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp⟩⟩

set_option linter.unusedVariables false in
set_option maxHeartbeats 6000000 in
private theorem cHD2_lt1_L2_cond {K : Type u} [Field K] [CharZero K]
    (v₁ v₂ v₃ : ℤ) {c₁ c₂ s : K}
    (hc1 : c₁ ≠ 0) (hc2 : c₂ ≠ 0) (hs : s ≠ 0)
    (hv1 : v₁ ≤ -2)
    (hv2 : 0 ≤ v₂)
    (hv3 : v₃ = 0)
    (hcmp : 0 < v₁ + v₂ + 2)
    (hv_nz1 : ((v₁ : K) + (1 : K)) ≠ 0)
    (hv_nz2 : ((v₁ : K) - (v₂ : K)) ≠ 0)
    (hs_nz1 : (((9 : K) * s) - (2 : K)) ≠ 0)
    (hs_nz2 : (((9 : K) * s * (v₁ : K)) - (s * (v₂ : K)) + ((8 : K) * s) - ((2 : K) * (v₁ : K)) - (2 : K)) ≠ 0)
    (hs_nz3 : ((s * (v₁ : K)) - (s * (v₂ : K)) - ((2 : K) * (v₁ : K)) - (2 : K)) ≠ 0) :
    B1StepStgCond ⟨.XE (.TL), .XR, .XE (.TL), .XL, .XL, .XE (.TR), .XL, .XL, .XR, .XE (.TE 0), .XE (.TE 1), .XL, .XR, .XL, .XL, .XL⟩ (v₁) (v₂) (0) (c₁) c₂
      ⟨0, (v₁ + v₂ + 2), (-2 * v₂ - 1), (v₁ - v₂)⟩ ⟨0, (2 * v₁ + v₂ + 3), (-v₁ - 2 * v₂ - 2), (v₁ - v₂)⟩ ⟨(-v₁ - 1), 0, (-v₂), (v₁ - v₂)⟩
      ⟨⟨2, 1, [(-(2 : K) * (v₁ : K) * c₁ * s - (2 : K) * c₁ * s), ((3 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * s * s + (4 : K) * (v₁ : K) * c₁ * c₁ * s * s + (v₂ : K) * c₁ * c₁ * s * s + (2 : K) * c₁ * c₁ * s * s)]⟩, ⟨1, 0, [(-(2 : K) * (v₁ : K) * c₁ * c₂ - (2 : K) * c₁ * c₂)]⟩, ⟨1, 1, [(((-c₁ * s)) / (c₂ * c₂))]⟩, ⟨2, 0, [(((-c₁)) / (c₂)), (((-(v₁ : K) * c₁ * c₁ * s + (v₂ : K) * c₁ * c₁ * s)) / (c₂))]⟩⟩
      ⟨⟨2, 0, [(-(1 : K)), ((((3 : K) * (v₁ : K) * c₁ * s + (3 : K) * c₁ * s)) / ((4 : K)))]⟩, ⟨2, -1, [((((4 : K) * (v₁ : K) * c₁ * c₂ + (4 : K) * c₁ * c₂)) / ((3 : K))), (((-(6 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₂ * s - (3 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₂ * s - (8 : K) * (v₁ : K) * c₁ * c₁ * c₂ * s - (5 : K) * (v₂ : K) * c₁ * c₁ * c₂ * s - (4 : K) * c₁ * c₁ * c₂ * s)) / ((3 : K)))]⟩, ⟨2, 1, [(((3 : K)) / ((4 : K) * ((v₁ : K) + (1 : K)) * c₂ * c₂)), ((((9 : K) * (v₁ : K) * (v₁ : K) * c₁ * s + (12 : K) * (v₁ : K) * c₁ * s + (3 : K) * (v₂ : K) * c₁ * s + (6 : K) * c₁ * s)) / ((8 : K) * c₂ * c₂ * ((v₁ : K) + (1 : K)) * ((v₁ : K) + (1 : K))))]⟩, ⟨2, 0, [(((-c₁)) / (c₂)), (((-(3 : K) * (v₁ : K) * c₁ * c₁ * s + (3 : K) * (v₂ : K) * c₁ * c₁ * s)) / ((4 : K) * c₂))]⟩⟩
      ⟨⟨5, 1, [(3 : K)]⟩, ⟨4, 1, [(-c₁)]⟩, ⟨5, 0, [(((2 : K)) / (c₂))]⟩, ⟨4, 0, [(((-(2 : K) * c₁)) / ((3 : K) * c₂))]⟩⟩
      ⟨(v₂ + 1), (v₁ + v₂ + 2), (-v₁ - v₂ - 1), (-v₂ - 1)⟩ ⟨(-v₂ - 1), (v₁ + v₂ + 2), (-3 * v₂ - 2), (v₁ - v₂)⟩ ⟨0, (v₁ + 1), (-v₂), (v₁ - v₂)⟩
      ⟨⟨2, 1, [((((2 : K) * (v₁ : K) * c₁ * c₁ * s + (2 : K) * c₁ * c₁ * s)) / (c₂)), (((-(v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * s * s - (2 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * s * s - (2 : K) * (v₁ : K) * c₁ * c₁ * c₁ * s * s - (3 : K) * (v₂ : K) * c₁ * c₁ * c₁ * s * s - (2 : K) * c₁ * c₁ * c₁ * s * s)) / (c₂))]⟩,
       ⟨2, 0, [((c₁) / (c₂)), (((-(3 : K) * (v₂ : K) * c₁ * c₁ * s - (3 : K) * c₁ * c₁ * s)) / ((4 : K) * c₂))]⟩,
       ⟨2, 1, [(((-(2 : K) * c₁)) / (c₂))]⟩,
       ⟨1, 1, [((2 : K) * (v₁ : K) * c₁ * s + (2 : K) * c₁ * s)]⟩,
       ⟨1, 2, [(((-(3 : K) * c₁ * s)) / (c₂ * c₂))]⟩,
       ⟨2, 2, [(((c₁ * c₁ * s)) / (c₂ * c₂ * c₂))]⟩,
       ⟨2, 0, [(((-(2 : K) * c₁)) / (c₂ * c₂)), (((-(2 : K) * (v₁ : K) * c₁ * c₁ * s + (2 : K) * (v₂ : K) * c₁ * c₁ * s + c₁ * c₁)) / (c₂ * c₂))]⟩,
       ⟨2, 0, [((((2 : K) * c₁ * c₁)) / ((3 : K) * c₂ * c₂)), ((((v₁ : K) * c₁ * c₁ * c₁ * s - (v₂ : K) * c₁ * c₁ * c₁ * s)) / ((2 : K) * c₂ * c₂))]⟩,
       ⟨2, 2, [(((-(6 : K) * (v₁ : K) * c₁ * c₁ * s - (6 : K) * c₁ * c₁ * s)) / (c₂)), ((((15 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * s * s + (12 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * s * s + (30 : K) * (v₁ : K) * c₁ * c₁ * c₁ * s * s + (18 : K) * (v₂ : K) * c₁ * c₁ * c₁ * s * s + (21 : K) * c₁ * c₁ * c₁ * s * s)) / ((2 : K) * c₂))]⟩,
       ⟨1, 1, [(((-(2 : K) * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂))]⟩,
       ⟨1, 0, [((((4 : K) * (v₁ : K) * c₁ * c₁ * c₁ + (4 : K) * c₁ * c₁ * c₁)) / ((3 : K) * c₂))]⟩,
       ⟨2, 2, [((((2 : K) * (v₁ : K) * c₁ * c₁ * c₁ * s + (2 : K) * c₁ * c₁ * c₁ * s)) / (c₂)), (((-(6 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * s * s - (3 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s * s - (11 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * s * s - (5 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s * s - (7 : K) * c₁ * c₁ * c₁ * c₁ * s * s)) / ((2 : K) * c₂))]⟩,
       ⟨2, 0, [((4 : K) * (v₁ : K) * c₁ * c₁ + (4 : K) * c₁ * c₁), (-(2 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * s - (7 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * s - (4 : K) * (v₁ : K) * c₁ * c₁ * c₁ * s + (2 : K) * (v₁ : K) * c₁ * c₁ * c₁ - (9 : K) * (v₂ : K) * c₁ * c₁ * c₁ * s - (4 : K) * c₁ * c₁ * c₁ * s + (2 : K) * c₁ * c₁ * c₁)]⟩,
       ⟨2, 2, [(((-(4 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * s - (4 : K) * c₁ * c₁ * c₁ * c₁ * s)) / (c₂ * c₂ * c₂)), ((((2 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s + (7 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s + (7 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s + (9 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s + (7 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s)) / (c₂ * c₂ * c₂))]⟩,
       ⟨1, 0, [((2 : K) * (v₁ : K) * c₁ * c₂ + (2 : K) * c₁ * c₂)]⟩,
       ⟨1, 1, [(((-(3 : K) * c₁)) / (c₂))]⟩,
       ⟨2, -2, [(((c₂ * c₂ * c₂)) / (s * c₁ * c₁)), ((((3 : K) * c₂ * c₂ * c₂ * s + (2 : K) * c₂ * c₂ * c₂)) / ((4 : K) * c₁ * s))]⟩,
       ⟨2, 0, [(((-c₁)) / ((3 : K))), ((((v₁ : K) * c₁ * c₁ * s - (v₂ : K) * c₁ * c₁ * s)) / ((12 : K)))]⟩,
       ⟨1, 0, [(1 : K)]⟩,
       ⟨2, 0, [(1 : K), ((((3 : K) * c₁ * s + (2 : K) * c₁)) / ((4 : K)))]⟩,
       ⟨2, 0, [(1 : K), (((-c₁)) / ((2 : K)))]⟩,
       ⟨1, 0, [c₁]⟩,
       ⟨1, 0, [c₂]⟩,
       ⟨1, 0, [(1 : K)]⟩,
       ⟨2, 0, [c₁, ((((3 : K) * (v₁ : K) * c₁ * c₁ * s + (2 : K) * (v₁ : K) * c₁ * c₁)) / ((4 : K)))]⟩,
       ⟨2, 0, [c₂, ((((3 : K) * (v₂ : K) * c₁ * c₂ * s + (2 : K) * (v₂ : K) * c₁ * c₂)) / ((4 : K)))]⟩,
       ⟨1, 0, [(1 : K)]⟩,
       ⟨2, 0, [c₁, (((-(v₁ : K) * c₁ * c₁)) / ((2 : K)))]⟩,
       ⟨2, 0, [c₂, (((-(v₂ : K) * c₁ * c₂)) / ((2 : K)))]⟩,
       ⟨1, 0, [(1 : K)]⟩,
       ⟨1, 2, [(((-(3 : K) * c₁ * c₁ * s)) / (c₂ * c₂))]⟩,
       ⟨1, 2, [(((-(3 : K) * c₁ * s)) / (c₂))]⟩,
       ⟨1, 3, [(((-(9 : K) * c₁ * c₁ * s)) / (c₂ * c₂))]⟩,
       ⟨2, 2, [(((c₁ * c₁ * c₁ * s)) / (c₂ * c₂ * c₂)), ((((3 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * s * s + (2 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * s)) / ((4 : K) * c₂ * c₂ * c₂))]⟩,
       ⟨2, 2, [(((c₁ * c₁ * s)) / (c₂ * c₂)), ((((3 : K) * (v₂ : K) * c₁ * c₁ * c₁ * s * s + (2 : K) * (v₂ : K) * c₁ * c₁ * c₁ * s)) / ((4 : K) * c₂ * c₂))]⟩,
       ⟨1, 0, [((((2 : K) * c₁ * c₁)) / ((3 : K) * c₂ * c₂))]⟩,
       ⟨2, 0, [(((-(4 : K) * c₁ * c₁ * c₁)) / ((3 : K) * c₂ * c₂ * c₂)), (((-(7 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * s + (7 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s + (2 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (2 : K) * c₁ * c₁ * c₁ * c₁)) / ((3 : K) * c₂ * c₂ * c₂))]⟩,
       ⟨2, 0, [(((-(4 : K) * c₁ * c₁)) / ((3 : K) * c₂ * c₂)), (((-(3 : K) * (v₁ : K) * c₁ * c₁ * c₁ * s + (2 : K) * (v₁ : K) * c₁ * c₁ * c₁ + (3 : K) * (v₂ : K) * c₁ * c₁ * c₁ * s + (2 : K) * c₁ * c₁ * c₁)) / ((2 : K) * c₂ * c₂))]⟩,
       ⟨1, 3, [(((-(v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s + (2 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s + (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s + (2 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s)) / ((6 : K) * c₂ * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 3, [(((-(2 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s)) / (c₂ * c₂ * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 5, [(((-(v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s + (2 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s + (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s + (2 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s)) / ((2 : K) * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 4, [((((v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (2 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s - (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (2 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s)) / ((2 : K) * c₂ * c₂ * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 3, [(((-(2 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s)) / (c₂ * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 3, [(((-(2 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s)) / (c₂ * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 2, [(((-(v₁ : K) * c₁ * c₁ * s * s + (2 : K) * (v₁ : K) * c₁ * c₁ * s + (v₂ : K) * c₁ * c₁ * s * s + (2 : K) * c₁ * c₁ * s)) / ((4 : K) * c₂))]⟩,
       ⟨1, 1, [((((v₁ : K) * c₁ * s - (2 : K) * (v₁ : K) * c₁ - (v₂ : K) * c₁ * s - (2 : K) * c₁)) / ((4 : K)))]⟩,
       ⟨1, 0, [(((-c₂)) / (c₁))]⟩,
       ⟨1, -2, [(((-(4 : K) * c₂)) / (s * c₁ * c₁ * ((s * (v₁ : K)) - (s * (v₂ : K)) - ((2 : K) * (v₁ : K)) - (2 : K))))]⟩,
       ⟨1, -1, [(((4 : K)) / (c₁ * ((s * (v₁ : K)) - (s * (v₂ : K)) - ((2 : K) * (v₁ : K)) - (2 : K))))]⟩,
       ⟨1, 0, [(((-c₁)) / (c₂))]⟩,
       ⟨⟨1, -1, [(((-(8 : K) * (v₁ : K) * c₂ - (8 : K) * c₂)) / (c₁ * ((s * (v₁ : K)) - (s * (v₂ : K)) - ((2 : K) * (v₁ : K)) - (2 : K))))]⟩, ⟨1, -1, [((((8 : K) * (v₁ : K) * c₂ + (8 : K) * c₂)) / (((s * (v₁ : K)) - (s * (v₂ : K)) - ((2 : K) * (v₁ : K)) - (2 : K))))]⟩, ⟨1, 0, [(((12 : K)) / (c₁ * c₂ * ((s * (v₁ : K)) - (s * (v₂ : K)) - ((2 : K) * (v₁ : K)) - (2 : K))))]⟩, ⟨1, 0, [(((-(12 : K))) / (c₂ * ((s * (v₁ : K)) - (s * (v₂ : K)) - ((2 : K) * (v₁ : K)) - (2 : K))))]⟩⟩,
       ⟨⟨1, 2, [(((-(v₁ : K) * c₁ * c₁ * s * s + (2 : K) * (v₁ : K) * c₁ * c₁ * s + (v₂ : K) * c₁ * c₁ * s * s + (2 : K) * c₁ * c₁ * s)) / ((4 : K) * c₂))]⟩, ⟨1, 0, [((((v₁ : K) * c₁ * c₂ * s - (2 : K) * (v₁ : K) * c₁ * c₂ - (v₂ : K) * c₁ * c₂ * s - (2 : K) * c₁ * c₂)) / ((4 : K)))]⟩, ⟨1, 2, [(((c₁ * c₁ * s)) / (c₂ * c₂ * c₂))]⟩, ⟨1, 0, [(((-c₁)) / (c₂))]⟩⟩,
       ⟨⟨1, 1, [((((v₁ : K) * c₁ * s - (2 : K) * (v₁ : K) * c₁ - (v₂ : K) * c₁ * s - (2 : K) * c₁)) / ((4 : K)))]⟩, ⟨1, 1, [(((-(v₁ : K) * c₁ * c₁ * s + (2 : K) * (v₁ : K) * c₁ * c₁ + (v₂ : K) * c₁ * c₁ * s + (2 : K) * c₁ * c₁)) / ((12 : K)))]⟩, ⟨1, 0, [(((2 : K)) / (c₂))]⟩, ⟨1, 0, [(((-(2 : K) * c₁)) / ((3 : K) * c₂))]⟩⟩⟩ := by
  dsimp (config := { zeta := true, beta := true, iota := true, proj := true }) only [B1StepStgCond]
  try generalize h__d4 : (((9 : K) * s * (v₁ : K)) - (s * (v₂ : K)) + ((8 : K) * s) - ((2 : K) * (v₁ : K)) - (2 : K)) = d__4 at *
  try generalize h__d5 : ((s * (v₁ : K)) - (s * (v₂ : K)) - ((2 : K) * (v₁ : K)) - (2 : K)) = d__5 at *
  try generalize h__d3 : (((9 : K) * s) - (2 : K)) = d__3 at *
  try generalize h__d2 : ((v₁ : K) - (v₂ : K)) = d__2 at *
  try generalize h__d1 : ((v₁ : K) + (1 : K)) = d__1 at *
  refine ⟨⟨by omega, by omega, by omega, by omega, by omega, by omega,
      by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
      by omega, by omega, by omega, by omega⟩,
     ⟨by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-3 : K) ≠ 0)) hc1) hs) (mul_ne_zero (hc2) hc2))⟩, by b1_jp,
      (by b1_om), by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero ((by norm_num : (-2 : K) ≠ 0)) hc1) (mul_ne_zero (hc2) hc2))⟩, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (4 : K) ≠ 0)) hv_nz1) hc1) hc1⟩, by b1_jp,
      (by b1_om), by b1_jp⟩,
     ⟨⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-4 : K) ≠ 0)) hs) hv_nz1) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-4 : K) ≠ 0)) hs) hv_nz1) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-4 : K) ≠ 0)) hs) hv_nz1) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-6 : K) ≠ 0)) hs) hv_nz1) hc1) hc1) (hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-6 : K) ≠ 0)) hs) hv_nz1) hc1) hc1) (hc2)), by b1_om, by b1_om, by b1_eq⟩,
      by b1_jp,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (2 : K) ≠ 0)) hc1) hc1) (mul_ne_zero (mul_ne_zero ((by norm_num : (3 : K) ≠ 0)) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩⟩,
     ⟨by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev⟩,
     ⟨by b1_jp, (by b1_om), by b1_jp, by b1_jp,
      by b1_jp, (by b1_om), by b1_jp,
      by b1_jp, by b1_jp, ⟨by b1_om, by b1_om, by b1_om, by b1_zto, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-4 : K) ≠ 0)) hc1) hc1) (mul_ne_zero (mul_ne_zero ((by norm_num : (3 : K) ≠ 0)) hc2) hc2))⟩, by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_zto, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-1 : K) ≠ 0)) hs) hc1) hc1) hc1) hc1) hc1) hc1) hs_nz3) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (6 : K) ≠ 0)) hc2) hc2) hc2) hc2) hc2))⟩, by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp⟩,
     ⟨⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (2 : K) ≠ 0)) hs) hc1) hc1) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (2 : K) ≠ 0)) hs) hc1) hc1) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (2 : K) ≠ 0)) hs) hc1) hc1) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-1 : K) ≠ 0)) hs) hc1) hc1) hs_nz3) (mul_ne_zero ((by norm_num : (4 : K) ≠ 0)) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (hc1) hs_nz3) ((by norm_num : (4 : K) ≠ 0))), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero ((by norm_num : (-1 : K) ≠ 0)) hc2) (hc1)), by b1_om, by b1_om, by b1_eq⟩,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp⟩⟩

set_option linter.unusedVariables false in
set_option maxHeartbeats 2400000 in
private theorem cHD2_lt1_L3_cond {K : Type u} [Field K] [CharZero K]
    (v₁ v₂ v₃ : ℤ) {c₁ c₂ s : K}
    (hc1 : c₁ ≠ 0) (hc2 : c₂ ≠ 0) (hs : s ≠ 0)
    (hv1 : v₁ ≤ -2)
    (hv2 : 0 ≤ v₂)
    (hv3 : v₃ = 0)
    (hcmp : 0 < v₁ + v₂ + 2)
    (hv_nz1 : ((v₁ : K) + (1 : K)) ≠ 0)
    (hv_nz2 : ((v₁ : K) - (v₂ : K)) ≠ 0)
    (hs_nz1 : (((9 : K) * s) - (2 : K)) ≠ 0)
    (hs_nz2 : (((9 : K) * s * (v₁ : K)) - (s * (v₂ : K)) + ((8 : K) * s) - ((2 : K) * (v₁ : K)) - (2 : K)) ≠ 0)
    (hs_nz3 : ((s * (v₁ : K)) - (s * (v₂ : K)) - ((2 : K) * (v₁ : K)) - (2 : K)) ≠ 0) :
    B1StepStgCond ⟨.XE (.TL), .XR, .XE (.TL), .XL, .XL, .XE (.TR), .XL, .XE (.TE 0), .XR, .XE (.TE 0), .XE (.TE 0), .XL, .XE (.TR), .XL, .XL, .XL⟩ (v₁) (v₂) (0) (c₁) c₂
      ⟨0, (v₁ + 1), (-v₂), (v₁ - v₂)⟩ ⟨0, (2 * v₁ + 2), (-v₁ - v₂ - 1), (v₁ - v₂)⟩ ⟨0, (v₁ + 1), (-v₂), (v₁ - v₂)⟩
      ⟨⟨1, 1, [(-(v₁ : K) * c₁ * s - c₁ * s)]⟩, ⟨1, 1, [((((2 : K) * (v₁ : K) * c₁ * c₁ * s + (2 : K) * c₁ * c₁ * s)) / ((3 : K)))]⟩, ⟨1, 0, [(((1 : K)) / ((2 : K) * c₂))]⟩, ⟨1, 0, [(((-c₁)) / ((3 : K) * c₂))]⟩⟩
      ⟨⟨1, 0, [(-(1 : K))]⟩, ⟨1, 0, [(((-(3 : K) * (v₁ : K) * c₁ * c₁ * s - (3 : K) * c₁ * c₁ * s)) / ((8 : K)))]⟩, ⟨1, 0, [(((-(1 : K))) / (c₁ * c₂ * s * ((v₁ : K) + (1 : K))))]⟩, ⟨1, 0, [(((-(3 : K) * c₁)) / ((8 : K) * c₂))]⟩⟩
      ⟨⟨1, 1, [((((v₁ : K) * c₁ * s - (2 : K) * (v₁ : K) * c₁ - (v₂ : K) * c₁ * s - (2 : K) * c₁)) / ((4 : K)))]⟩, ⟨1, 1, [(((-(v₁ : K) * c₁ * c₁ * s + (2 : K) * (v₁ : K) * c₁ * c₁ + (v₂ : K) * c₁ * c₁ * s + (2 : K) * c₁ * c₁)) / ((12 : K)))]⟩, ⟨1, 0, [(((2 : K)) / (c₂))]⟩, ⟨1, 0, [(((-(2 : K) * c₁)) / ((3 : K) * c₂))]⟩⟩
      ⟨0, (v₁ + 1), (-v₂), (v₁ - v₂)⟩ ⟨0, (v₁ + v₂ + 2), (-2 * v₂ - 1), (v₁ - v₂)⟩ ⟨0, (v₁ + 1), (-v₂), (v₁ - v₂)⟩
      ⟨⟨1, 1, [((((v₁ : K) * c₁ * c₁ * s + c₁ * c₁ * s)) / ((3 : K) * c₂))]⟩,
       ⟨1, 0, [((((3 : K) * c₁)) / ((8 : K) * c₂))]⟩,
       ⟨1, 1, [(((-(v₁ : K) * c₁ * c₁ * s + (2 : K) * (v₁ : K) * c₁ * c₁ + (v₂ : K) * c₁ * c₁ * s + (2 : K) * c₁ * c₁)) / ((6 : K) * c₂))]⟩,
       ⟨1, 1, [((v₁ : K) * c₁ * s + c₁ * s)]⟩,
       ⟨1, 1, [((((v₁ : K) * c₁ * s - (2 : K) * (v₁ : K) * c₁ - (v₂ : K) * c₁ * s - (2 : K) * c₁)) / ((8 : K) * c₂))]⟩,
       ⟨1, 1, [(((-(2 : K) * c₁)) / ((3 : K) * c₂ * c₂))]⟩,
       ⟨1, 0, [(((-(2 : K) * c₁)) / ((3 : K) * c₂ * c₂))]⟩,
       ⟨1, 0, [(((c₁ * c₁)) / ((4 : K) * c₂ * c₂))]⟩,
       ⟨1, 2, [(((-(v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * s * s + (2 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * s + (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * s * s - (v₁ : K) * c₁ * c₁ * c₁ * s * s + (4 : K) * (v₁ : K) * c₁ * c₁ * c₁ * s + (v₂ : K) * c₁ * c₁ * c₁ * s * s + (2 : K) * c₁ * c₁ * c₁ * s)) / ((12 : K) * c₂))]⟩,
       ⟨1, 1, [(((-(v₁ : K) * c₁ * c₁ * c₁ * c₁ * s + (2 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ + (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s + (2 : K) * c₁ * c₁ * c₁ * c₁)) / ((48 : K) * c₂ * c₂ * c₂))]⟩,
       ⟨1, 1, [(((-(v₁ : K) * c₁ * c₁ * c₁ * c₁ * s - c₁ * c₁ * c₁ * c₁ * s)) / ((6 : K) * c₂ * c₂))]⟩,
       ⟨1, 2, [((((v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * s * s - (2 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * s - (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s * s + (v₁ : K) * c₁ * c₁ * c₁ * c₁ * s * s - (4 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * s - (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s * s - (2 : K) * c₁ * c₁ * c₁ * c₁ * s)) / ((32 : K) * c₂))]⟩,
       ⟨1, 1, [(((-(v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * s * s + (2 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * s + (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s * s - (v₁ : K) * c₁ * c₁ * c₁ * c₁ * s * s + (4 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * s + (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s * s + (2 : K) * c₁ * c₁ * c₁ * c₁ * s)) / ((32 : K) * c₂))]⟩,
       ⟨1, 2, [(((-(v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s + (2 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s + (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s + (4 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s + (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s + (2 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s)) / ((48 : K) * c₂ * c₂ * c₂))]⟩,
       ⟨1, 1, [(((-(2 : K) * (v₁ : K) * c₁ * c₁ * s - (2 : K) * c₁ * c₁ * s)) / ((3 : K)))]⟩,
       ⟨1, 1, [(((-(v₁ : K) * c₁ * c₁ * s + (2 : K) * (v₁ : K) * c₁ * c₁ + (v₂ : K) * c₁ * c₁ * s + (2 : K) * c₁ * c₁)) / ((12 : K) * c₂))]⟩,
       ⟨1, -1, [(((-(3 : K) * c₂ * c₂)) / ((2 : K) * c₁))]⟩,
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
       ⟨1, 1, [((((v₁ : K) * c₁ * c₁ * s - (2 : K) * (v₁ : K) * c₁ * c₁ - (v₂ : K) * c₁ * c₁ * s - (2 : K) * c₁ * c₁)) / ((8 : K) * c₂))]⟩,
       ⟨1, 1, [((((9 : K) * (v₁ : K) * c₁ * s - (2 : K) * (v₁ : K) * c₁ - (v₂ : K) * c₁ * s + (8 : K) * c₁ * s - (2 : K) * c₁)) / ((8 : K)))]⟩,
       ⟨1, 2, [((((9 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * s * s - (20 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * s + (4 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ - (10 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * s * s + (4 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * s + (8 : K) * (v₁ : K) * c₁ * c₁ * c₁ * s * s - (36 : K) * (v₁ : K) * c₁ * c₁ * c₁ * s + (8 : K) * (v₁ : K) * c₁ * c₁ * c₁ + (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * s * s - (8 : K) * (v₂ : K) * c₁ * c₁ * c₁ * s * s + (4 : K) * (v₂ : K) * c₁ * c₁ * c₁ * s - (16 : K) * c₁ * c₁ * c₁ * s + (4 : K) * c₁ * c₁ * c₁)) / ((96 : K) * c₂))]⟩,
       ⟨1, 1, [(((-(2 : K) * c₁ * c₁)) / ((3 : K) * c₂ * c₂))]⟩,
       ⟨1, 1, [(((-(2 : K) * c₁)) / ((3 : K) * c₂))]⟩,
       ⟨1, 0, [(((c₁ * c₁)) / ((4 : K) * c₂ * c₂))]⟩,
       ⟨1, 0, [(((-c₁ * c₁ * c₁)) / ((6 : K) * c₂ * c₂ * c₂))]⟩,
       ⟨1, 0, [(((-(5 : K) * c₁ * c₁)) / ((12 : K) * c₂ * c₂))]⟩,
       ⟨1, 1, [(((c₁ * c₁ * c₁ * c₁)) / ((6 : K) * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 2, [((((v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s - (2 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s - (2 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / ((72 : K) * c₂ * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 2, [(((-(v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s + (2 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s + (2 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / ((48 : K) * c₂ * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 2, [(((-(v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s + (2 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s + (2 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / ((72 : K) * c₂ * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 2, [((((v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s - (2 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s - (2 : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / ((72 : K) * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 2, [((((v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s - (2 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s - (2 : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / ((72 : K) * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 0, [(((3 : K)) / ((2 : K)))]⟩,
       ⟨1, 0, [(1 : K)]⟩,
       ⟨1, 0, [(((-c₂)) / (c₁))]⟩,
       ⟨1, 0, [(((2 : K)) / ((3 : K)))]⟩,
       ⟨1, 0, [(1 : K)]⟩,
       ⟨1, 0, [(((-c₁)) / (c₂))]⟩,
       ⟨⟨1, 1, [((((2 : K) * (v₁ : K) * c₁ * s + (2 : K) * c₁ * s)) / ((3 : K)))]⟩, ⟨1, 1, [(((-(2 : K) * (v₁ : K) * c₁ * c₁ * s - (2 : K) * c₁ * c₁ * s)) / ((3 : K)))]⟩, ⟨1, 1, [((((v₁ : K) * c₁ * s - (2 : K) * (v₁ : K) * c₁ - (v₂ : K) * c₁ * s - (2 : K) * c₁)) / ((12 : K) * c₂))]⟩, ⟨1, 1, [(((-(v₁ : K) * c₁ * c₁ * s + (2 : K) * (v₁ : K) * c₁ * c₁ + (v₂ : K) * c₁ * c₁ * s + (2 : K) * c₁ * c₁)) / ((12 : K) * c₂))]⟩⟩,
       ⟨⟨1, 0, [(((3 : K)) / ((2 : K)))]⟩, ⟨1, -1, [((((9 : K) * c₂)) / ((4 : K)))]⟩, ⟨1, 1, [(((-(2 : K) * c₁)) / ((3 : K) * c₂ * c₂))]⟩, ⟨1, 0, [(((-c₁)) / (c₂))]⟩⟩,
       ⟨⟨1, 0, [(1 : K)]⟩, ⟨1, 0, [(((-(3 : K) * c₁)) / ((8 : K)))]⟩, ⟨1, 0, [(((2 : K)) / ((3 : K) * c₂))]⟩, ⟨1, 0, [(((-c₁)) / ((4 : K) * c₂))]⟩⟩⟩ := by
  dsimp (config := { zeta := true, beta := true, iota := true, proj := true }) only [B1StepStgCond]
  try generalize h__d4 : (((9 : K) * s * (v₁ : K)) - (s * (v₂ : K)) + ((8 : K) * s) - ((2 : K) * (v₁ : K)) - (2 : K)) = d__4 at *
  try generalize h__d5 : ((s * (v₁ : K)) - (s * (v₂ : K)) - ((2 : K) * (v₁ : K)) - (2 : K)) = d__5 at *
  try generalize h__d3 : (((9 : K) * s) - (2 : K)) = d__3 at *
  try generalize h__d2 : ((v₁ : K) - (v₂ : K)) = d__2 at *
  try generalize h__d1 : ((v₁ : K) + (1 : K)) = d__1 at *
  refine ⟨⟨by omega, by omega, by omega, by omega, by omega, by omega,
      by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
      by omega, by omega, by omega, by omega⟩,
     ⟨by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (hc1) hs_nz3) (mul_ne_zero ((by norm_num : (8 : K) ≠ 0)) hc2))⟩, by b1_jp,
      (by b1_om), by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero ((by norm_num : (-2 : K) ≠ 0)) hc1) (mul_ne_zero (mul_ne_zero ((by norm_num : (3 : K) ≠ 0)) hc2) hc2))⟩, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-1 : K) ≠ 0)) hv_nz1) hs) hc1) hc1) hc1) hc1) hs_nz3) (mul_ne_zero ((by norm_num : (32 : K) ≠ 0)) hc2))⟩, by b1_jp,
      (by b1_om), by b1_jp⟩,
     ⟨⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-1 : K) ≠ 0)) hv_nz1) hs) hc1) hc1) hc1) hc1) hc1) hs_nz3) (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (48 : K) ≠ 0)) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-1 : K) ≠ 0)) hv_nz1) hs) hc1) hc1) hc1) hc1) hc1) hs_nz3) (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (48 : K) ≠ 0)) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-1 : K) ≠ 0)) hv_nz1) hs) hc1) hc1) hc1) hc1) hc1) hs_nz3) (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (48 : K) ≠ 0)) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-1 : K) ≠ 0)) hv_nz1) hs) hc1) hc1) hc1) hs_nz3) (mul_ne_zero ((by norm_num : (12 : K) ≠ 0)) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-1 : K) ≠ 0)) hv_nz1) hs) hc1) hc1) hc1) hs_nz3) (mul_ne_zero ((by norm_num : (12 : K) ≠ 0)) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      by b1_jp,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (hc1) hc1) (mul_ne_zero (mul_ne_zero ((by norm_num : (4 : K) ≠ 0)) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩⟩,
     ⟨by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev⟩,
     ⟨by b1_jp, ⟨by b1_om, by b1_om, by b1_om, by b1_zto, by b1_nz_goal (div_ne_zero (mul_ne_zero (hc1) hs_nz2) ((by norm_num : (8 : K) ≠ 0)))⟩, by b1_jp, by b1_jp,
      by b1_jp, (by b1_om), by b1_jp,
      by b1_jp, by b1_jp, ⟨by b1_om, by b1_om, by b1_om, by b1_zto, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-5 : K) ≠ 0)) hc1) hc1) (mul_ne_zero (mul_ne_zero ((by norm_num : (12 : K) ≠ 0)) hc2) hc2))⟩, by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_zto, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (6 : K) ≠ 0)) hc2) hc2) hc2) hc2))⟩, by b1_jp,
      (by b1_om), by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-1 : K) ≠ 0)) hc1) hc1) hc1) hc1) hc1) hc1) hs_nz3) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (48 : K) ≠ 0)) hc2) hc2) hc2) hc2) hc2))⟩, by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp⟩,
     ⟨⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-1 : K) ≠ 0)) hc1) hc1) hc1) hc1) hc1) hc1) hs_nz3) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (72 : K) ≠ 0)) hc2) hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-1 : K) ≠ 0)) hc1) hc1) hc1) hc1) hc1) hc1) hs_nz3) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (72 : K) ≠ 0)) hc2) hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-1 : K) ≠ 0)) hc1) hc1) hc1) hc1) hc1) hc1) hs_nz3) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (72 : K) ≠ 0)) hc2) hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero ((by norm_num : (3 : K) ≠ 0)) ((by norm_num : (2 : K) ≠ 0))), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (by norm_num : (1 : K) ≠ 0), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero ((by norm_num : (-1 : K) ≠ 0)) hc2) (hc1)), by b1_om, by b1_om, by b1_eq⟩,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp⟩⟩

set_option linter.unusedVariables false in
set_option maxHeartbeats 2400000 in
private theorem cHD2_lt1_R0_cond {K : Type u} [Field K] [CharZero K]
    (v₁ v₂ v₃ : ℤ) {c₁ c₂ s : K}
    (hc1 : c₁ ≠ 0) (hc2 : c₂ ≠ 0) (hs : s ≠ 0)
    (hv1 : v₁ ≤ -2)
    (hv2 : 0 ≤ v₂)
    (hv3 : v₃ = 0)
    (hcmp : 0 < v₁ + v₂ + 2)
    (hv_nz1 : ((v₁ : K) + (1 : K)) ≠ 0)
    (hv_nz2 : ((v₁ : K) - (v₂ : K)) ≠ 0)
    (hs_nz1 : (((9 : K) * s) - (2 : K)) ≠ 0)
    (hs_nz2 : (((9 : K) * s * (v₁ : K)) - (s * (v₂ : K)) + ((8 : K) * s) - ((2 : K) * (v₁ : K)) - (2 : K)) ≠ 0)
    (hs_nz3 : ((s * (v₁ : K)) - (s * (v₂ : K)) - ((2 : K) * (v₁ : K)) - (2 : K)) ≠ 0) :
    B1StepStgCond ⟨.XE (.TL), .XR, .XE (.TL), .XL, .XL, .XE (.TR), .XL, .XL, .XR, .XE (.TE 0), .XE (.TE 0), .XL, .XR, .XL, .XL, .XL⟩ (v₁) (v₂) (0) (c₁) c₂
      ⟨(-v₁ - 1), 0, (-v₂), (v₁ - v₂)⟩ ⟨(-v₁ - 1), 0, (-v₂), (v₁ - v₂)⟩ ⟨(-v₁ - 1), 0, (-v₂), (v₁ - v₂)⟩
      ⟨⟨5, 1, [(2 : K)]⟩, ⟨4, 1, [(-c₁)]⟩, ⟨5, 0, [(((1 : K)) / (c₂))]⟩, ⟨4, 0, [(((-c₁)) / ((2 : K) * c₂))]⟩⟩
      ⟨⟨5, 1, [(3 : K)]⟩, ⟨4, 1, [(((-(3 : K) * c₁)) / ((2 : K)))]⟩, ⟨5, 0, [(((1 : K)) / (c₂))]⟩, ⟨4, 0, [(((-c₁)) / ((2 : K) * c₂))]⟩⟩
      ⟨⟨5, 1, [(3 : K)]⟩, ⟨4, 1, [(-c₁)]⟩, ⟨5, 0, [(((2 : K)) / (c₂))]⟩, ⟨4, 0, [(((-(2 : K) * c₁)) / ((3 : K) * c₂))]⟩⟩
      ⟨(-2 * v₁ - 2), (-v₁ - 1), (-v₁ - v₂ - 1), (-v₂ - 1)⟩ ⟨0, (v₁ + v₂ + 2), (-2 * v₂ - 1), (v₁ - v₂)⟩ ⟨0, (v₁ + 1), (-v₂), (v₁ - v₂)⟩
      ⟨⟨4, 1, [(((-c₁)) / (c₂))]⟩,
       ⟨4, 1, [(((-(3 : K) * c₁)) / ((2 : K) * c₂))]⟩,
       ⟨4, 1, [(((-(2 : K) * c₁)) / (c₂))]⟩,
       ⟨4, 2, [(6 : K)]⟩,
       ⟨4, 1, [(((3 : K)) / (c₂)), (((-(2 : K) * c₁)) / (c₂))]⟩,
       ⟨4, 1, [(((-(4 : K) * c₁)) / ((3 : K) * c₂ * c₂))]⟩,
       ⟨4, 0, [(((-c₁)) / (c₂ * c₂)), ((((2 : K) * c₁ * c₁)) / ((3 : K) * c₂ * c₂))]⟩,
       ⟨4, 0, [(((c₁ * c₁)) / ((3 : K) * c₂ * c₂))]⟩,
       ⟨4, 3, [(((-(9 : K) * c₁)) / (c₂))]⟩,
       ⟨4, 1, [(((-c₁ * c₁ * c₁)) / ((2 : K) * c₂ * c₂ * c₂))]⟩,
       ⟨4, 2, [(((-c₁ * c₁ * c₁)) / (c₂ * c₂))]⟩,
       ⟨4, 3, [((((3 : K) * c₁ * c₁)) / (c₂))]⟩,
       ⟨4, 2, [(((-(9 : K) * c₁ * c₁)) / ((4 : K) * c₂)), (((-(3 : K) * c₁ * c₁ * c₁)) / ((2 : K) * c₂))]⟩,
       ⟨4, 3, [(((-(3 : K) * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂))]⟩,
       ⟨4, 2, [(-(3 : K) * c₁)]⟩,
       ⟨4, 1, [(((-(3 : K) * c₁)) / ((2 : K) * c₂))]⟩,
       ⟨4, -1, [(((-(3 : K) * c₂ * c₂)) / ((4 : K) * c₁)), (((-c₂ * c₂)) / ((2 : K)))]⟩,
       ⟨4, 0, [(((-c₁)) / ((3 : K)))]⟩,
       ⟨4, 0, [(1 : K), (((-(2 : K) * c₁)) / ((3 : K)))]⟩,
       ⟨4, 0, [(1 : K), ((((2 : K) * c₁)) / ((3 : K)))]⟩,
       ⟨4, 0, [(1 : K), (((-(2 : K) * c₁)) / ((3 : K)))]⟩,
       ⟨4, 0, [c₁, (((-(2 : K) * (v₁ : K) * c₁ * c₁)) / ((3 : K))), ((((2 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ - (2 : K) * (v₁ : K) * c₁ * c₁ * c₁)) / ((9 : K))), (((-(4 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ + (12 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ - (8 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁)) / ((81 : K)))]⟩,
       ⟨1, 0, [c₂]⟩,
       ⟨1, 0, [(1 : K)]⟩,
       ⟨4, 0, [c₁, ((((2 : K) * (v₁ : K) * c₁ * c₁)) / ((3 : K))), ((((2 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ - (2 : K) * (v₁ : K) * c₁ * c₁ * c₁)) / ((9 : K))), ((((4 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ - (12 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ + (8 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁)) / ((81 : K)))]⟩,
       ⟨4, 0, [c₂, ((((2 : K) * (v₂ : K) * c₁ * c₂)) / ((3 : K))), ((((2 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₂ - (2 : K) * (v₂ : K) * c₁ * c₁ * c₂)) / ((9 : K))), ((((4 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂ - (12 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂ + (8 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂)) / ((81 : K)))]⟩,
       ⟨1, 0, [(1 : K)]⟩,
       ⟨4, 0, [c₁, (((-(2 : K) * (v₁ : K) * c₁ * c₁)) / ((3 : K))), ((((2 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ - (2 : K) * (v₁ : K) * c₁ * c₁ * c₁)) / ((9 : K))), (((-(4 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ + (12 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ - (8 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁)) / ((81 : K)))]⟩,
       ⟨4, 0, [c₂, (((-(2 : K) * (v₂ : K) * c₁ * c₂)) / ((3 : K))), ((((2 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₂ - (2 : K) * (v₂ : K) * c₁ * c₁ * c₂)) / ((9 : K))), (((-(4 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂ + (12 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂ - (8 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂)) / ((81 : K)))]⟩,
       ⟨4, 0, [(1 : K)]⟩,
       ⟨4, 1, [((((3 : K) * c₁)) / (c₂)), (((-(2 : K) * (v₁ : K) * c₁ * c₁ - (2 : K) * c₁ * c₁)) / (c₂)), ((((2 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ + (2 : K) * (v₁ : K) * c₁ * c₁ * c₁)) / ((3 : K) * c₂)), (((-(4 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ + (4 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁)) / ((27 : K) * c₂))]⟩,
       ⟨1, 1, [(3 : K)]⟩,
       ⟨1, 2, [((((9 : K) * c₁)) / ((2 : K) * c₂))]⟩,
       ⟨4, 1, [(((-(4 : K) * c₁ * c₁)) / ((3 : K) * c₂ * c₂)), (((-(8 : K) * (v₁ : K) * c₁ * c₁ * c₁)) / ((9 : K) * c₂ * c₂)), (((-(8 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ + (8 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁)) / ((27 : K) * c₂ * c₂)), (((-(16 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (48 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (32 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / ((243 : K) * c₂ * c₂))]⟩,
       ⟨4, 1, [(((-(4 : K) * c₁)) / ((3 : K) * c₂)), (((-(8 : K) * (v₂ : K) * c₁ * c₁)) / ((9 : K) * c₂)), (((-(8 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ + (8 : K) * (v₂ : K) * c₁ * c₁ * c₁)) / ((27 : K) * c₂)), (((-(16 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (48 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (32 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁)) / ((243 : K) * c₂))]⟩,
       ⟨4, 0, [(((c₁ * c₁)) / ((3 : K) * c₂ * c₂))]⟩,
       ⟨4, 0, [(((-c₁ * c₁ * c₁)) / ((3 : K) * c₂ * c₂ * c₂)), ((((2 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (2 : K) * c₁ * c₁ * c₁ * c₁)) / ((9 : K) * c₂ * c₂ * c₂)), (((-(2 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (2 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / ((27 : K) * c₂ * c₂ * c₂)), ((((4 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (4 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / ((243 : K) * c₂ * c₂ * c₂))]⟩,
       ⟨4, 0, [(((-(2 : K) * c₁ * c₁)) / ((3 : K) * c₂ * c₂)), ((((2 : K) * (v₁ : K) * c₁ * c₁ * c₁ + (2 : K) * c₁ * c₁ * c₁)) / ((3 : K) * c₂ * c₂)), (((-(2 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ - (2 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁)) / ((9 : K) * c₂ * c₂)), ((((4 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (4 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / ((81 : K) * c₂ * c₂))]⟩,
       ⟨4, 1, [((((4 : K) * c₁ * c₁ * c₁ * c₁)) / ((9 : K) * c₂ * c₂ * c₂ * c₂)), (((-(8 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (16 : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / ((27 : K) * c₂ * c₂ * c₂ * c₂)), (((-(8 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (40 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (16 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / ((81 : K) * c₂ * c₂ * c₂ * c₂)), (((-(16 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (48 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (256 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (96 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / ((729 : K) * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨4, 2, [((((2 : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / ((3 : K) * c₂ * c₂ * c₂ * c₂ * c₂)), ((((4 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / ((9 : K) * c₂ * c₂ * c₂ * c₂ * c₂)), ((((4 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (4 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / ((27 : K) * c₂ * c₂ * c₂ * c₂ * c₂)), ((((8 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (24 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (16 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / ((243 : K) * c₂ * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨4, 2, [(((-(4 : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / ((3 : K) * c₂ * c₂ * c₂ * c₂ * c₂)), ((((16 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (24 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / ((9 : K) * c₂ * c₂ * c₂ * c₂ * c₂)), (((-(16 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (16 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (16 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (32 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / ((27 : K) * c₂ * c₂ * c₂ * c₂ * c₂)), ((((32 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (192 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (96 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (416 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (192 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / ((243 : K) * c₂ * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨4, 2, [(((-(2 : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / ((3 : K) * c₂ * c₂ * c₂ * c₂ * c₂)), ((((4 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (8 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / ((9 : K) * c₂ * c₂ * c₂ * c₂ * c₂)), ((((4 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (20 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (8 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / ((27 : K) * c₂ * c₂ * c₂ * c₂ * c₂)), ((((8 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (24 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (128 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (48 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / ((243 : K) * c₂ * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨4, 2, [((((2 : K) * c₁ * c₁ * c₁ * c₁)) / ((3 : K) * c₂ * c₂ * c₂ * c₂)), ((((4 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / ((9 : K) * c₂ * c₂ * c₂ * c₂)), ((((4 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (4 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / ((27 : K) * c₂ * c₂ * c₂ * c₂)), ((((8 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (24 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (16 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / ((243 : K) * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨4, 2, [((((2 : K) * c₁ * c₁ * c₁ * c₁)) / ((3 : K) * c₂ * c₂ * c₂ * c₂)), ((((4 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / ((9 : K) * c₂ * c₂ * c₂ * c₂)), ((((4 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (4 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / ((27 : K) * c₂ * c₂ * c₂ * c₂)), ((((8 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (24 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (16 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / ((243 : K) * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨4, 0, [(2 : K), (-(4 : K) * (v₁ : K) * c₁ - (4 : K) * c₁), ((((28 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ + (36 : K) * (v₁ : K) * c₁ * c₁ + (8 : K) * (v₂ : K) * c₁ * c₁ + (16 : K) * c₁ * c₁)) / ((9 : K))), (((-(40 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ - (32 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ - (32 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ + (8 : K) * (v₁ : K) * c₁ * c₁ * c₁ - (32 : K) * (v₂ : K) * c₁ * c₁ * c₁)) / ((27 : K)))]⟩,
       ⟨4, 0, [(1 : K), (((-(4 : K) * (v₁ : K) * c₁ - (4 : K) * c₁)) / ((3 : K))), ((((4 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ + (4 : K) * (v₂ : K) * c₁ * c₁)) / ((9 : K))), (((-(8 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ + (24 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ - (24 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ + (32 : K) * (v₁ : K) * c₁ * c₁ * c₁ - (24 : K) * (v₂ : K) * c₁ * c₁ * c₁)) / ((81 : K)))]⟩,
       ⟨4, 0, [(((-c₂)) / (c₁)), ((((2 : K) * (v₁ : K) * c₂ - (2 : K) * (v₂ : K) * c₂)) / ((3 : K))), (((-(2 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₂ + (4 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₂ - (2 : K) * (v₁ : K) * c₁ * c₂ - (2 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₂ + (2 : K) * (v₂ : K) * c₁ * c₂)) / ((9 : K))), ((((4 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₂ - (12 : K) * (v₁ : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₂ + (12 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₂ + (12 : K) * (v₁ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₂ - (24 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₂ + (8 : K) * (v₁ : K) * c₁ * c₁ * c₂ - (4 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₂ + (12 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₂ - (8 : K) * (v₂ : K) * c₁ * c₁ * c₂)) / ((81 : K)))]⟩,
       ⟨2, 0, [(((1 : K)) / ((2 : K))), ((v₁ : K) * c₁ + c₁)]⟩,
       ⟨2, 0, [(1 : K), ((((4 : K) * (v₁ : K) * c₁ + (4 : K) * c₁)) / ((3 : K)))]⟩,
       ⟨4, 0, [(((-c₁)) / (c₂)), (((-(2 : K) * (v₁ : K) * c₁ * c₁ + (2 : K) * (v₂ : K) * c₁ * c₁)) / ((3 : K) * c₂)), (((-(2 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ + (4 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ + (2 : K) * (v₁ : K) * c₁ * c₁ * c₁ - (2 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ - (2 : K) * (v₂ : K) * c₁ * c₁ * c₁)) / ((9 : K) * c₂)), (((-(4 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ + (12 : K) * (v₁ : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (12 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ - (12 : K) * (v₁ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (24 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (8 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ + (4 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (12 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (8 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁)) / ((81 : K) * c₂))]⟩,
       ⟨⟨2, 2, [(3 : K), ((6 : K) * (v₁ : K) * c₁ + (6 : K) * c₁)]⟩, ⟨2, 2, [(-(3 : K) * c₁), (-(4 : K) * (v₁ : K) * c₁ * c₁ - (4 : K) * c₁ * c₁)]⟩, ⟨2, 1, [(((3 : K)) / ((2 : K) * c₂)), ((((3 : K) * (v₁ : K) * c₁ + (2 : K) * c₁)) / (c₂))]⟩, ⟨2, 1, [(((-(3 : K) * c₁)) / ((2 : K) * c₂)), (((-(2 : K) * (v₁ : K) * c₁ * c₁ - (2 : K) * c₁ * c₁)) / (c₂))]⟩⟩,
       ⟨⟨4, 0, [(2 : K), (-(4 : K) * (v₁ : K) * c₁ - (4 : K) * c₁), ((((28 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ + (36 : K) * (v₁ : K) * c₁ * c₁ + (8 : K) * (v₂ : K) * c₁ * c₁ + (16 : K) * c₁ * c₁)) / ((9 : K))), (((-(40 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ - (32 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ - (32 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ + (8 : K) * (v₁ : K) * c₁ * c₁ * c₁ - (32 : K) * (v₂ : K) * c₁ * c₁ * c₁)) / ((27 : K)))]⟩, ⟨4, -1, [((((3 : K) * c₂)) / ((2 : K))), (-(2 : K) * (v₁ : K) * c₁ * c₂ - (v₂ : K) * c₁ * c₂ - (2 : K) * c₁ * c₂), ((((2 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₂ + (4 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₂ - (2 : K) * (v₁ : K) * c₁ * c₁ * c₂ + (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₂ + (7 : K) * (v₂ : K) * c₁ * c₁ * c₂ - (2 : K) * c₁ * c₁ * c₂)) / ((3 : K))), (((-(4 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₂ - (12 : K) * (v₁ : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂ + (36 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₂ - (12 : K) * (v₁ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂ - (12 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂ + (64 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₂ - (2 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂ - (30 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂ - (16 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂ + (24 : K) * c₁ * c₁ * c₁ * c₂)) / ((27 : K)))]⟩, ⟨4, 1, [(((-(4 : K) * c₁)) / ((3 : K) * c₂ * c₂))]⟩, ⟨4, 0, [(((-c₁)) / (c₂)), (((-(2 : K) * (v₁ : K) * c₁ * c₁ + (2 : K) * (v₂ : K) * c₁ * c₁)) / ((3 : K) * c₂)), (((-(2 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ + (4 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ + (2 : K) * (v₁ : K) * c₁ * c₁ * c₁ - (2 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ - (2 : K) * (v₂ : K) * c₁ * c₁ * c₁)) / ((9 : K) * c₂)), (((-(4 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ + (12 : K) * (v₁ : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (12 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ - (12 : K) * (v₁ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (24 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (8 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ + (4 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (12 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (8 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁)) / ((81 : K) * c₂))]⟩⟩,
       ⟨⟨4, 0, [(1 : K), (((-(4 : K) * (v₁ : K) * c₁ - (4 : K) * c₁)) / ((3 : K))), ((((4 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ + (4 : K) * (v₂ : K) * c₁ * c₁)) / ((9 : K))), (((-(8 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ + (24 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ - (24 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ + (32 : K) * (v₁ : K) * c₁ * c₁ * c₁ - (24 : K) * (v₂ : K) * c₁ * c₁ * c₁)) / ((81 : K)))]⟩, ⟨4, 0, [(((-c₁)) / ((3 : K))), ((((4 : K) * (v₁ : K) * c₁ * c₁ + (4 : K) * c₁ * c₁)) / ((9 : K))), (((-(4 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ - (4 : K) * (v₂ : K) * c₁ * c₁ * c₁)) / ((27 : K))), ((((8 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ - (24 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ + (24 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (32 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ + (24 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁)) / ((243 : K)))]⟩, ⟨4, 0, [(((1 : K)) / (c₂)), (((-(2 : K) * (v₁ : K) * c₁ + (2 : K) * (v₂ : K) * c₁ - (2 : K) * c₁)) / ((3 : K) * c₂)), ((((2 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ - (4 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ + (6 : K) * (v₁ : K) * c₁ * c₁ + (2 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ - (6 : K) * (v₂ : K) * c₁ * c₁)) / ((9 : K) * c₂)), (((-(4 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ + (12 : K) * (v₁ : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ - (24 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ - (12 : K) * (v₁ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ + (48 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ - (20 : K) * (v₁ : K) * c₁ * c₁ * c₁ + (4 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ - (24 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ + (20 : K) * (v₂ : K) * c₁ * c₁ * c₁)) / ((81 : K) * c₂))]⟩, ⟨4, 0, [(((-c₁)) / ((3 : K) * c₂)), ((((2 : K) * (v₁ : K) * c₁ * c₁ - (2 : K) * (v₂ : K) * c₁ * c₁)) / ((9 : K) * c₂)), (((-(2 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ + (4 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ - (2 : K) * (v₁ : K) * c₁ * c₁ * c₁ - (2 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ + (2 : K) * (v₂ : K) * c₁ * c₁ * c₁)) / ((27 : K) * c₂)), ((((4 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ - (12 : K) * (v₁ : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (12 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ + (12 : K) * (v₁ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (24 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (8 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ - (4 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (12 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (8 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁)) / ((243 : K) * c₂))]⟩⟩⟩ := by
  dsimp (config := { zeta := true, beta := true, iota := true, proj := true }) only [B1StepStgCond]
  try generalize h__d4 : (((9 : K) * s * (v₁ : K)) - (s * (v₂ : K)) + ((8 : K) * s) - ((2 : K) * (v₁ : K)) - (2 : K)) = d__4 at *
  try generalize h__d5 : ((s * (v₁ : K)) - (s * (v₂ : K)) - ((2 : K) * (v₁ : K)) - (2 : K)) = d__5 at *
  try generalize h__d3 : (((9 : K) * s) - (2 : K)) = d__3 at *
  try generalize h__d2 : ((v₁ : K) - (v₂ : K)) = d__2 at *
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
      ⟨by b1_om, by b1_om, by b1_om, by b1_zto, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (4 : K) ≠ 0)) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (9 : K) ≠ 0)) hc2) hc2) hc2) hc2))⟩, by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp⟩,
     ⟨⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-2 : K) ≠ 0)) hc1) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (3 : K) ≠ 0)) hc2) hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-2 : K) ≠ 0)) hc1) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (3 : K) ≠ 0)) hc2) hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-2 : K) ≠ 0)) hc1) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (3 : K) ≠ 0)) hc2) hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (by norm_num : (2 : K) ≠ 0), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (by norm_num : (1 : K) ≠ 0), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero ((by norm_num : (-1 : K) ≠ 0)) hc2) (hc1)), by b1_om, by b1_om, by b1_eq⟩,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp⟩⟩

set_option linter.unusedVariables false in
set_option maxHeartbeats 2400000 in
private theorem cHD2_lt1_R1_cond {K : Type u} [Field K] [CharZero K]
    (v₁ v₂ v₃ : ℤ) {c₁ c₂ s : K}
    (hc1 : c₁ ≠ 0) (hc2 : c₂ ≠ 0) (hs : s ≠ 0)
    (hv1 : v₁ ≤ -2)
    (hv2 : 0 ≤ v₂)
    (hv3 : v₃ = 0)
    (hcmp : 0 < v₁ + v₂ + 2)
    (hv_nz1 : ((v₁ : K) + (1 : K)) ≠ 0)
    (hv_nz2 : ((v₁ : K) - (v₂ : K)) ≠ 0)
    (hs_nz1 : (((9 : K) * s) - (2 : K)) ≠ 0)
    (hs_nz2 : (((9 : K) * s * (v₁ : K)) - (s * (v₂ : K)) + ((8 : K) * s) - ((2 : K) * (v₁ : K)) - (2 : K)) ≠ 0)
    (hs_nz3 : ((s * (v₁ : K)) - (s * (v₂ : K)) - ((2 : K) * (v₁ : K)) - (2 : K)) ≠ 0) :
    B1StepStgCond ⟨.XE (.TL), .XR, .XE (.TL), .XL, .XL, .XE (.TR), .XL, .XL, .XR, .XE (.TE 0), .XE (.TE 0), .XL, .XE (.TE 0), .XL, .XL, .XL⟩ (v₁) (v₂) (0) (c₁) c₂
      ⟨(-v₁ - 1), 0, (-v₂), (v₁ - v₂)⟩ ⟨(-v₁ - 1), 0, (-v₂), (v₁ - v₂)⟩ ⟨0, (v₁ + 1), (-v₂), (v₁ - v₂)⟩
      ⟨⟨5, 1, [(1 : K)]⟩, ⟨4, 1, [(((-c₁)) / ((3 : K)))]⟩, ⟨5, 0, [(((2 : K)) / (c₂))]⟩, ⟨4, 0, [(((-(2 : K) * c₁)) / ((3 : K) * c₂))]⟩⟩
      ⟨⟨5, 1, [(1 : K)]⟩, ⟨4, 1, [(((-c₁)) / ((4 : K)))]⟩, ⟨5, 0, [(((3 : K)) / (c₂))]⟩, ⟨4, 0, [(((-(3 : K) * c₁)) / ((4 : K) * c₂))]⟩⟩
      ⟨⟨4, 0, [(1 : K), (((-(4 : K) * (v₁ : K) * c₁ - (4 : K) * c₁)) / ((3 : K))), ((((4 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ + (4 : K) * (v₂ : K) * c₁ * c₁)) / ((9 : K))), (((-(8 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ + (24 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ - (24 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ + (32 : K) * (v₁ : K) * c₁ * c₁ * c₁ - (24 : K) * (v₂ : K) * c₁ * c₁ * c₁)) / ((81 : K)))]⟩, ⟨4, 0, [(((-c₁)) / ((3 : K))), ((((4 : K) * (v₁ : K) * c₁ * c₁ + (4 : K) * c₁ * c₁)) / ((9 : K))), (((-(4 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ - (4 : K) * (v₂ : K) * c₁ * c₁ * c₁)) / ((27 : K))), ((((8 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ - (24 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ + (24 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (32 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ + (24 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁)) / ((243 : K)))]⟩, ⟨4, 0, [(((1 : K)) / (c₂)), (((-(2 : K) * (v₁ : K) * c₁ + (2 : K) * (v₂ : K) * c₁ - (2 : K) * c₁)) / ((3 : K) * c₂)), ((((2 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ - (4 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ + (6 : K) * (v₁ : K) * c₁ * c₁ + (2 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ - (6 : K) * (v₂ : K) * c₁ * c₁)) / ((9 : K) * c₂)), (((-(4 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ + (12 : K) * (v₁ : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ - (24 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ - (12 : K) * (v₁ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ + (48 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ - (20 : K) * (v₁ : K) * c₁ * c₁ * c₁ + (4 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ - (24 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ + (20 : K) * (v₂ : K) * c₁ * c₁ * c₁)) / ((81 : K) * c₂))]⟩, ⟨4, 0, [(((-c₁)) / ((3 : K) * c₂)), ((((2 : K) * (v₁ : K) * c₁ * c₁ - (2 : K) * (v₂ : K) * c₁ * c₁)) / ((9 : K) * c₂)), (((-(2 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ + (4 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ - (2 : K) * (v₁ : K) * c₁ * c₁ * c₁ - (2 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ + (2 : K) * (v₂ : K) * c₁ * c₁ * c₁)) / ((27 : K) * c₂)), ((((4 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ - (12 : K) * (v₁ : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (12 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ + (12 : K) * (v₁ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (24 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (8 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ - (4 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (12 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (8 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁)) / ((243 : K) * c₂))]⟩⟩
      ⟨(-2 * v₁ - 2), (-v₁ - 1), (-v₂), (v₁ - v₂)⟩ ⟨0, (v₁ + v₂ + 2), (-2 * v₂ - 1), (v₁ - v₂)⟩ ⟨0, (v₁ + 1), (-v₂), (v₁ - v₂)⟩
      ⟨⟨4, 1, [(((-(2 : K) * c₁)) / ((3 : K) * c₂))]⟩,
       ⟨4, 1, [(((-(3 : K) * c₁)) / ((4 : K) * c₂))]⟩,
       ⟨4, 0, [(((-c₁)) / ((3 : K) * c₂)), ((((6 : K) * (v₁ : K) * c₁ * c₁ - (2 : K) * (v₂ : K) * c₁ * c₁ + (4 : K) * c₁ * c₁)) / ((9 : K) * c₂)), (((-(14 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ + (12 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ - (10 : K) * (v₁ : K) * c₁ * c₁ * c₁ - (2 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ + (6 : K) * (v₂ : K) * c₁ * c₁ * c₁)) / ((27 : K) * c₂)), ((((60 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ - (84 : K) * (v₁ : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (36 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ + (36 : K) * (v₁ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (48 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (4 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (12 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (8 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁)) / ((243 : K) * c₂))]⟩,
       ⟨4, 2, [(1 : K)]⟩,
       ⟨4, 0, [(((2 : K)) / (c₂)), (((-(8 : K) * (v₁ : K) * c₁ - (11 : K) * c₁)) / ((3 : K) * c₂)), ((((8 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ + (12 : K) * (v₁ : K) * c₁ * c₁ + (8 : K) * (v₂ : K) * c₁ * c₁ + (12 : K) * c₁ * c₁)) / ((9 : K) * c₂)), (((-(16 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ + (12 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ - (48 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ + (64 : K) * (v₁ : K) * c₁ * c₁ * c₁ - (84 : K) * (v₂ : K) * c₁ * c₁ * c₁)) / ((81 : K) * c₂))]⟩,
       ⟨4, 1, [(((-c₁)) / (c₂ * c₂)), ((((2 : K) * (v₁ : K) * c₁ * c₁ - (2 : K) * (v₂ : K) * c₁ * c₁)) / ((3 : K) * c₂ * c₂)), (((-(2 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ + (4 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ - (2 : K) * (v₁ : K) * c₁ * c₁ * c₁ - (2 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ + (2 : K) * (v₂ : K) * c₁ * c₁ * c₁)) / ((9 : K) * c₂ * c₂)), ((((4 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ - (12 : K) * (v₁ : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (12 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ + (12 : K) * (v₁ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (24 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (8 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ - (4 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (12 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (8 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁)) / ((81 : K) * c₂ * c₂))]⟩,
       ⟨4, 0, [(((-(2 : K) * c₁)) / ((3 : K) * c₂ * c₂)), ((((4 : K) * (v₁ : K) * c₁ * c₁ - (4 : K) * (v₂ : K) * c₁ * c₁ + (7 : K) * c₁ * c₁)) / ((9 : K) * c₂ * c₂)), (((-(4 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ + (8 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ - (18 : K) * (v₁ : K) * c₁ * c₁ * c₁ - (4 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ + (18 : K) * (v₂ : K) * c₁ * c₁ * c₁)) / ((27 : K) * c₂ * c₂)), ((((8 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ - (24 : K) * (v₁ : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (66 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ + (24 : K) * (v₁ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (132 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (58 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ - (8 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (66 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (58 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁)) / ((243 : K) * c₂ * c₂))]⟩,
       ⟨4, 0, [(((c₁ * c₁)) / ((4 : K) * c₂ * c₂)), (((-(v₁ : K) * c₁ * c₁ * c₁ + (v₂ : K) * c₁ * c₁ * c₁)) / ((6 : K) * c₂ * c₂)), ((((v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ - (2 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (v₁ : K) * c₁ * c₁ * c₁ * c₁ + (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (v₂ : K) * c₁ * c₁ * c₁ * c₁)) / ((18 : K) * c₂ * c₂)), (((-(v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (3 : K) * (v₁ : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (3 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (3 : K) * (v₁ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (6 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (2 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (3 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (2 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / ((81 : K) * c₂ * c₂))]⟩,
       ⟨4, 2, [(((-(2 : K) * c₁)) / ((3 : K) * c₂)), ((((8 : K) * (v₁ : K) * c₁ * c₁ + (8 : K) * c₁ * c₁)) / ((9 : K) * c₂)), (((-(8 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ - (8 : K) * (v₂ : K) * c₁ * c₁ * c₁)) / ((27 : K) * c₂)), ((((16 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ - (48 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ + (48 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (64 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ + (48 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁)) / ((243 : K) * c₂))]⟩,
       ⟨4, 0, [(((-c₁ * c₁ * c₁)) / ((6 : K) * c₂ * c₂ * c₂)), ((((3 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ - (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (2 : K) * c₁ * c₁ * c₁ * c₁)) / ((9 : K) * c₂ * c₂ * c₂)), (((-(7 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (6 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (5 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (3 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / ((27 : K) * c₂ * c₂ * c₂)), ((((30 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (42 : K) * (v₁ : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (18 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (18 : K) * (v₁ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (24 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (2 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (6 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (4 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / ((243 : K) * c₂ * c₂ * c₂))]⟩,
       ⟨4, 2, [(((-c₁ * c₁ * c₁)) / ((12 : K) * c₂ * c₂)), ((((v₁ : K) * c₁ * c₁ * c₁ * c₁ - (v₂ : K) * c₁ * c₁ * c₁ * c₁)) / ((18 : K) * c₂ * c₂)), (((-(v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (2 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / ((54 : K) * c₂ * c₂)), ((((v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (3 : K) * (v₁ : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (3 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (3 : K) * (v₁ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (6 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (2 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (3 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (2 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / ((243 : K) * c₂ * c₂))]⟩,
       ⟨4, 2, [(((c₁ * c₁)) / ((4 : K) * c₂)), (((-(v₁ : K) * c₁ * c₁ * c₁ - c₁ * c₁ * c₁)) / ((3 : K) * c₂)), ((((v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ + (v₂ : K) * c₁ * c₁ * c₁ * c₁)) / ((9 : K) * c₂)), (((-(2 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (6 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (6 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (8 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (6 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / ((81 : K) * c₂))]⟩,
       ⟨4, 1, [(((-c₁ * c₁)) / ((6 : K) * c₂)), ((((8 : K) * (v₁ : K) * c₁ * c₁ * c₁ + (5 : K) * c₁ * c₁ * c₁)) / ((36 : K) * c₂)), (((-(2 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ + (3 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ - (2 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (3 : K) * c₁ * c₁ * c₁ * c₁)) / ((27 : K) * c₂)), ((((4 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (21 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (12 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (16 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (3 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / ((243 : K) * c₂))]⟩,
       ⟨4, 2, [(((-c₁ * c₁ * c₁)) / ((6 : K) * c₂ * c₂ * c₂)), ((((3 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ - (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (2 : K) * c₁ * c₁ * c₁ * c₁)) / ((9 : K) * c₂ * c₂ * c₂)), (((-(7 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (6 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (5 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (3 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / ((27 : K) * c₂ * c₂ * c₂)), ((((30 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (42 : K) * (v₁ : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (18 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (18 : K) * (v₁ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (24 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (2 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (6 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (4 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / ((243 : K) * c₂ * c₂ * c₂))]⟩,
       ⟨4, 2, [(((-c₁)) / ((3 : K)))]⟩,
       ⟨4, 0, [(((-(2 : K) * c₁)) / ((3 : K) * c₂)), ((((8 : K) * (v₁ : K) * c₁ * c₁ + (8 : K) * c₁ * c₁)) / ((9 : K) * c₂)), (((-(8 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ - (8 : K) * (v₂ : K) * c₁ * c₁ * c₁)) / ((27 : K) * c₂)), ((((16 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ - (48 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ + (48 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (64 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ + (48 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁)) / ((243 : K) * c₂))]⟩,
       ⟨4, -1, [(((-c₂ * c₂)) / (c₁)), (((-(4 : K) * (v₁ : K) * c₂ * c₂ + (4 : K) * (v₂ : K) * c₂ * c₂ - (3 : K) * c₂ * c₂)) / ((6 : K))), (((-(2 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₂ * c₂ + (4 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₂ * c₂ - (v₁ : K) * c₁ * c₂ * c₂ - (2 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₂ * c₂ + (v₂ : K) * c₁ * c₂ * c₂)) / ((9 : K))), (((-(4 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₂ * c₂ + (12 : K) * (v₁ : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₂ * c₂ + (3 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₂ * c₂ - (12 : K) * (v₁ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₂ * c₂ - (6 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₂ * c₂ + (v₁ : K) * c₁ * c₁ * c₂ * c₂ + (4 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₂ * c₂ + (3 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₂ * c₂ - (v₂ : K) * c₁ * c₁ * c₂ * c₂)) / ((81 : K)))]⟩,
       ⟨4, 0, [(((-(3 : K) * c₁)) / ((8 : K)))]⟩,
       ⟨4, 0, [(1 : K), (((-c₁)) / ((2 : K)))]⟩,
       ⟨4, 0, [(1 : K), ((c₁) / ((2 : K)))]⟩,
       ⟨4, 0, [(1 : K), (((-(7 : K) * c₁)) / ((6 : K)))]⟩,
       ⟨4, 0, [c₁, (((-(v₁ : K) * c₁ * c₁)) / ((2 : K))), ((((v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ - (v₁ : K) * c₁ * c₁ * c₁)) / ((8 : K))), (((-(v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ + (3 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ - (2 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁)) / ((48 : K)))]⟩,
       ⟨4, 0, [c₂, (((-(v₂ : K) * c₁ * c₂)) / ((2 : K))), ((((v₂ : K) * (v₂ : K) * c₁ * c₁ * c₂ - (v₂ : K) * c₁ * c₁ * c₂)) / ((8 : K))), (((-(v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂ + (3 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂ - (2 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂)) / ((48 : K)))]⟩,
       ⟨1, 0, [(1 : K)]⟩,
       ⟨4, 0, [c₁, ((((v₁ : K) * c₁ * c₁)) / ((2 : K))), ((((v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ - (v₁ : K) * c₁ * c₁ * c₁)) / ((8 : K))), ((((v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ - (3 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ + (2 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁)) / ((48 : K)))]⟩,
       ⟨4, 0, [c₂, ((((v₂ : K) * c₁ * c₂)) / ((2 : K))), ((((v₂ : K) * (v₂ : K) * c₁ * c₁ * c₂ - (v₂ : K) * c₁ * c₁ * c₂)) / ((8 : K))), ((((v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂ - (3 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂ + (2 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂)) / ((48 : K)))]⟩,
       ⟨1, 0, [(1 : K)]⟩,
       ⟨4, 0, [c₁, (((-(7 : K) * (v₁ : K) * c₁ * c₁)) / ((6 : K))), ((((49 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ - (49 : K) * (v₁ : K) * c₁ * c₁ * c₁)) / ((72 : K))), (((-(343 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ + (1029 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ - (686 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁)) / ((1296 : K)))]⟩,
       ⟨4, 0, [c₂, (((-(7 : K) * (v₂ : K) * c₁ * c₂)) / ((6 : K))), ((((49 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₂ - (49 : K) * (v₂ : K) * c₁ * c₁ * c₂)) / ((72 : K))), (((-(343 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂ + (1029 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂ - (686 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂)) / ((1296 : K)))]⟩,
       ⟨4, 0, [(1 : K)]⟩,
       ⟨4, 0, [((((2 : K) * c₁)) / (c₂)), (((-(11 : K) * (v₁ : K) * c₁ * c₁ - (11 : K) * c₁ * c₁)) / ((3 : K) * c₂)), ((((89 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ + (105 : K) * (v₁ : K) * c₁ * c₁ * c₁ + (32 : K) * (v₂ : K) * c₁ * c₁ * c₁ + (48 : K) * c₁ * c₁ * c₁)) / ((36 : K) * c₂)), (((-(659 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ - (336 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ - (672 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (323 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ - (672 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁)) / ((648 : K) * c₂))]⟩,
       ⟨4, 0, [(2 : K), (((-(8 : K) * (v₁ : K) * c₁ - (3 : K) * (v₂ : K) * c₁ - (11 : K) * c₁)) / ((3 : K))), ((((32 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ + (48 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ + (48 : K) * (v₁ : K) * c₁ * c₁ + (9 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ + (89 : K) * (v₂ : K) * c₁ * c₁ + (48 : K) * c₁ * c₁)) / ((36 : K))), (((-(128 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ - (288 : K) * (v₁ : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ + (96 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ - (216 : K) * (v₁ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ - (600 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ + (512 : K) * (v₁ : K) * c₁ * c₁ * c₁ - (27 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ - (504 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ - (861 : K) * (v₂ : K) * c₁ * c₁ * c₁)) / ((648 : K)))]⟩,
       ⟨4, 0, [((((4 : K) * c₁)) / ((3 : K) * c₂)), (((-(32 : K) * (v₁ : K) * c₁ * c₁ - (6 : K) * (v₂ : K) * c₁ * c₁ - (38 : K) * c₁ * c₁)) / ((9 : K) * c₂)), ((((192 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ + (96 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ + (352 : K) * (v₁ : K) * c₁ * c₁ * c₁ + (9 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ + (169 : K) * (v₂ : K) * c₁ * c₁ * c₁ + (224 : K) * c₁ * c₁ * c₁)) / ((54 : K) * c₂)), (((-(1792 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ - (1728 : K) * (v₁ : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (2496 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ - (432 : K) * (v₁ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (5040 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (1280 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ - (27 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (1008 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (4437 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (1152 : K) * c₁ * c₁ * c₁ * c₁)) / ((972 : K) * c₂))]⟩,
       ⟨4, 1, [(((-c₁ * c₁)) / (c₂ * c₂)), ((((v₁ : K) * c₁ * c₁ * c₁ - (4 : K) * (v₂ : K) * c₁ * c₁ * c₁)) / ((6 : K) * c₂ * c₂)), (((-(v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ + (8 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (7 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ - (16 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (16 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁)) / ((72 : K) * c₂ * c₂)), ((((v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (12 : K) * (v₁ : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (21 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (48 : K) * (v₁ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (132 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (74 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (64 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (192 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (128 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / ((1296 : K) * c₂ * c₂))]⟩,
       ⟨4, 1, [(((-c₁)) / (c₂)), ((((4 : K) * (v₁ : K) * c₁ * c₁ - (7 : K) * (v₂ : K) * c₁ * c₁)) / ((6 : K) * c₂)), (((-(16 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ + (56 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ - (16 : K) * (v₁ : K) * c₁ * c₁ * c₁ - (49 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ + (25 : K) * (v₂ : K) * c₁ * c₁ * c₁)) / ((72 : K) * c₂)), ((((64 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ - (336 : K) * (v₁ : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (192 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ + (588 : K) * (v₁ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (636 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (128 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ - (343 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (525 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (182 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁)) / ((1296 : K) * c₂))]⟩,
       ⟨4, 0, [(((c₁ * c₁)) / ((4 : K) * c₂ * c₂)), (((-(v₁ : K) * c₁ * c₁ * c₁ + (v₂ : K) * c₁ * c₁ * c₁)) / ((6 : K) * c₂ * c₂)), ((((v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ - (2 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (v₁ : K) * c₁ * c₁ * c₁ * c₁ + (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (v₂ : K) * c₁ * c₁ * c₁ * c₁)) / ((18 : K) * c₂ * c₂)), (((-(v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (3 : K) * (v₁ : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (3 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (3 : K) * (v₁ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (6 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (2 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (3 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (2 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / ((81 : K) * c₂ * c₂))]⟩,
       ⟨4, 0, [(((-c₁ * c₁ * c₁)) / ((6 : K) * c₂ * c₂ * c₂)), ((((8 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ - (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (7 : K) * c₁ * c₁ * c₁ * c₁)) / ((36 : K) * c₂ * c₂ * c₂)), (((-(64 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (16 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (144 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (95 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / ((432 : K) * c₂ * c₂ * c₂)), ((((512 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (192 : K) * (v₁ : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (2112 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (24 : K) * (v₁ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (2376 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (928 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (264 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (1271 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / ((7776 : K) * c₂ * c₂ * c₂))]⟩,
       ⟨4, 0, [(((-(5 : K) * c₁ * c₁)) / ((12 : K) * c₂ * c₂)), ((((19 : K) * (v₁ : K) * c₁ * c₁ * c₁ - (5 : K) * (v₂ : K) * c₁ * c₁ * c₁ + (14 : K) * c₁ * c₁ * c₁)) / ((18 : K) * c₂ * c₂)), (((-(115 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ + (76 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (115 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ - (10 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (66 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁)) / ((108 : K) * c₂ * c₂)), ((((1307 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (1380 : K) * (v₁ : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (1380 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (456 : K) * (v₁ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (1836 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (73 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (40 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (456 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (416 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / ((1944 : K) * c₂ * c₂))]⟩,
       ⟨4, 1, [(((c₁ * c₁ * c₁ * c₁)) / ((4 : K) * c₂ * c₂ * c₂ * c₂)), (((-(19 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (8 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (14 : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / ((24 : K) * c₂ * c₂ * c₂ * c₂)), ((((789 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (912 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (635 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (192 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (620 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / ((864 : K) * c₂ * c₂ * c₂ * c₂)), (((-(3331 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (6312 : K) * (v₁ : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (2055 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (3648 : K) * (v₁ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (5128 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (218 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (512 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (2272 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (900 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / ((5184 : K) * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨4, 1, [(((c₁ * c₁ * c₁ * c₁ * c₁)) / ((6 : K) * c₂ * c₂ * c₂ * c₂ * c₂)), (((-(13 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (8 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (8 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / ((36 : K) * c₂ * c₂ * c₂ * c₂ * c₂)), ((((137 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (208 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (103 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (64 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (128 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / ((432 : K) * c₂ * c₂ * c₂ * c₂ * c₂)), (((-(1333 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (3288 : K) * (v₁ : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (1113 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (2496 : K) * (v₁ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (2856 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (242 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (512 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (1536 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (640 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / ((7776 : K) * c₂ * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨4, 1, [(((-c₁ * c₁ * c₁ * c₁ * c₁)) / ((6 : K) * c₂ * c₂ * c₂ * c₂ * c₂)), ((((48 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (14 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (37 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / ((36 : K) * c₂ * c₂ * c₂ * c₂ * c₂)), (((-(778 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (510 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (999 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (71 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (359 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (310 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / ((216 : K) * c₂ * c₂ * c₂ * c₂ * c₂)), ((((20616 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (22065 : K) * (v₁ : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (31017 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (7065 : K) * (v₁ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (25212 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (14232 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (643 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (4344 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (7265 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (1872 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / ((3888 : K) * c₂ * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨2, 1, [(((-c₁ * c₁ * c₁ * c₁ * c₁)) / ((6 : K) * c₂ * c₂ * c₂ * c₂ * c₂)), ((((27 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (8 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (22 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / ((36 : K) * c₂ * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨4, 1, [(((c₁ * c₁ * c₁ * c₁)) / ((6 : K) * c₂ * c₂ * c₂ * c₂)), (((-(16 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (11 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (8 : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / ((36 : K) * c₂ * c₂ * c₂ * c₂)), ((((224 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (352 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (160 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (121 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (185 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / ((432 : K) * c₂ * c₂ * c₂ * c₂)), (((-(2944 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (7392 : K) * (v₁ : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (2688 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (5808 : K) * (v₁ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (6096 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (512 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (1331 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (3201 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (910 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / ((7776 : K) * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨4, 1, [(((c₁ * c₁ * c₁ * c₁)) / ((6 : K) * c₂ * c₂ * c₂ * c₂)), (((-(16 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (11 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (8 : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / ((36 : K) * c₂ * c₂ * c₂ * c₂)), ((((224 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (352 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (160 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (121 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (185 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / ((432 : K) * c₂ * c₂ * c₂ * c₂)), (((-(2944 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (7392 : K) * (v₁ : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (2688 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (5808 : K) * (v₁ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (6096 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (512 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (1331 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (3201 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (910 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / ((7776 : K) * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨4, 0, [(1 : K), (((-(35 : K) * (v₁ : K) * c₁ + (6 : K) * (v₂ : K) * c₁ - (29 : K) * c₁)) / ((6 : K))), ((((509 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ - (96 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ + (581 : K) * (v₁ : K) * c₁ * c₁ - (18 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ - (30 : K) * (v₂ : K) * c₁ * c₁ + (156 : K) * c₁ * c₁)) / ((72 : K))), (((-(5663 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ + (576 : K) * (v₁ : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ - (3312 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ + (432 : K) * (v₁ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ - (3240 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ + (767 : K) * (v₁ : K) * c₁ * c₁ * c₁ + (54 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ + (1008 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ - (1710 : K) * (v₂ : K) * c₁ * c₁ * c₁)) / ((1296 : K)))]⟩,
       ⟨2, 0, [(1 : K), (((-(7 : K) * (v₁ : K) * c₁ - (7 : K) * c₁)) / ((3 : K)))]⟩,
       ⟨4, 0, [(((-c₂)) / (c₁)), ((((v₁ : K) * c₂ - (v₂ : K) * c₂)) / ((2 : K))), (((-(v₁ : K) * (v₁ : K) * c₁ * c₂ + (2 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₂ - (v₁ : K) * c₁ * c₂ - (v₂ : K) * (v₂ : K) * c₁ * c₂ + (v₂ : K) * c₁ * c₂)) / ((8 : K))), ((((v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₂ - (3 : K) * (v₁ : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₂ + (3 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₂ + (3 : K) * (v₁ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₂ - (6 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₂ + (2 : K) * (v₁ : K) * c₁ * c₁ * c₂ - (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₂ + (3 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₂ - (2 : K) * (v₂ : K) * c₁ * c₁ * c₂)) / ((48 : K)))]⟩,
       ⟨2, 0, [(1 : K), ((((35 : K) * (v₁ : K) * c₁ - (6 : K) * (v₂ : K) * c₁ + (29 : K) * c₁)) / ((6 : K)))]⟩,
       ⟨2, 0, [(1 : K), ((((7 : K) * (v₁ : K) * c₁ + (7 : K) * c₁)) / ((3 : K)))]⟩,
       ⟨4, 0, [(((-c₁)) / (c₂)), (((-(v₁ : K) * c₁ * c₁ + (v₂ : K) * c₁ * c₁)) / ((2 : K) * c₂)), (((-(v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ + (2 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ + (v₁ : K) * c₁ * c₁ * c₁ - (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ - (v₂ : K) * c₁ * c₁ * c₁)) / ((8 : K) * c₂)), (((-(v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ + (3 : K) * (v₁ : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (3 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ - (3 : K) * (v₁ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (6 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (2 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ + (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (3 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (2 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁)) / ((48 : K) * c₂))]⟩,
       ⟨⟨2, 2, [(1 : K), ((((35 : K) * (v₁ : K) * c₁ - (6 : K) * (v₂ : K) * c₁ + (29 : K) * c₁)) / ((6 : K)))]⟩, ⟨2, 2, [(((-c₁)) / ((3 : K))), (((-(7 : K) * (v₁ : K) * c₁ * c₁ - (7 : K) * c₁ * c₁)) / ((9 : K)))]⟩, ⟨2, 0, [(((2 : K)) / (c₂)), ((((9 : K) * (v₁ : K) * c₁ - (2 : K) * (v₂ : K) * c₁ + (6 : K) * c₁)) / (c₂))]⟩, ⟨2, 0, [(((-(2 : K) * c₁)) / ((3 : K) * c₂)), (((-(2 : K) * (v₁ : K) * c₁ * c₁ - (2 : K) * c₁ * c₁)) / ((3 : K) * c₂))]⟩⟩,
       ⟨⟨4, 0, [(1 : K), (((-(35 : K) * (v₁ : K) * c₁ + (6 : K) * (v₂ : K) * c₁ - (29 : K) * c₁)) / ((6 : K))), ((((509 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ - (96 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ + (581 : K) * (v₁ : K) * c₁ * c₁ - (18 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ - (30 : K) * (v₂ : K) * c₁ * c₁ + (156 : K) * c₁ * c₁)) / ((72 : K))), (((-(5663 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ + (576 : K) * (v₁ : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ - (3312 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ + (432 : K) * (v₁ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ - (3240 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ + (767 : K) * (v₁ : K) * c₁ * c₁ * c₁ + (54 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ + (1008 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ - (1710 : K) * (v₂ : K) * c₁ * c₁ * c₁)) / ((1296 : K)))]⟩, ⟨4, -1, [c₂, (((-(28 : K) * (v₁ : K) * c₁ * c₂ - (v₂ : K) * c₁ * c₂ - (26 : K) * c₁ * c₂)) / ((6 : K))), ((((68 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₂ + (380 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₂ - (18 : K) * (v₁ : K) * c₁ * c₁ * c₂ - (53 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₂ + (395 : K) * (v₂ : K) * c₁ * c₁ * c₂ - (18 : K) * c₁ * c₁ * c₂)) / ((72 : K))), ((((224 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₂ - (1986 : K) * (v₁ : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂ + (7338 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₂ - (3810 : K) * (v₁ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂ - (6150 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂ + (7750 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₂ + (971 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂ - (3177 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂ - (3734 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂ + (1404 : K) * c₁ * c₁ * c₁ * c₂)) / ((1296 : K)))]⟩, ⟨4, 1, [(((-c₁)) / (c₂ * c₂)), ((((2 : K) * (v₁ : K) * c₁ * c₁ - (2 : K) * (v₂ : K) * c₁ * c₁)) / ((3 : K) * c₂ * c₂)), (((-(2 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ + (4 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ - (2 : K) * (v₁ : K) * c₁ * c₁ * c₁ - (2 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ + (2 : K) * (v₂ : K) * c₁ * c₁ * c₁)) / ((9 : K) * c₂ * c₂)), ((((4 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ - (12 : K) * (v₁ : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (12 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ + (12 : K) * (v₁ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (24 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (8 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ - (4 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (12 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (8 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁)) / ((81 : K) * c₂ * c₂))]⟩, ⟨4, 0, [(((-c₁)) / (c₂)), (((-(v₁ : K) * c₁ * c₁ + (v₂ : K) * c₁ * c₁)) / ((2 : K) * c₂)), (((-(v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ + (2 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ + (v₁ : K) * c₁ * c₁ * c₁ - (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ - (v₂ : K) * c₁ * c₁ * c₁)) / ((8 : K) * c₂)), (((-(v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ + (3 : K) * (v₁ : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (3 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ - (3 : K) * (v₁ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (6 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (2 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ + (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (3 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (2 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁)) / ((48 : K) * c₂))]⟩⟩,
       ⟨⟨1, 0, [(1 : K)]⟩, ⟨1, 0, [(((-(3 : K) * c₁)) / ((8 : K)))]⟩, ⟨1, 0, [(((2 : K)) / ((3 : K) * c₂))]⟩, ⟨1, 0, [(((-c₁)) / ((4 : K) * c₂))]⟩⟩⟩ := by
  dsimp (config := { zeta := true, beta := true, iota := true, proj := true }) only [B1StepStgCond]
  try generalize h__d4 : (((9 : K) * s * (v₁ : K)) - (s * (v₂ : K)) + ((8 : K) * s) - ((2 : K) * (v₁ : K)) - (2 : K)) = d__4 at *
  try generalize h__d5 : ((s * (v₁ : K)) - (s * (v₂ : K)) - ((2 : K) * (v₁ : K)) - (2 : K)) = d__5 at *
  try generalize h__d3 : (((9 : K) * s) - (2 : K)) = d__3 at *
  try generalize h__d2 : ((v₁ : K) - (v₂ : K)) = d__2 at *
  try generalize h__d1 : ((v₁ : K) + (1 : K)) = d__1 at *
  refine ⟨⟨by omega, by omega, by omega, by omega, by omega, by omega,
      by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
      by omega, by omega, by omega, by omega⟩,
     ⟨by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero ((by norm_num : (2 : K) ≠ 0)) (hc2))⟩, by b1_jp,
      (by b1_om), by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero ((by norm_num : (-2 : K) ≠ 0)) hc1) (mul_ne_zero (mul_ne_zero ((by norm_num : (3 : K) ≠ 0)) hc2) hc2))⟩, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-1 : K) ≠ 0)) hc1) hc1) (mul_ne_zero ((by norm_num : (6 : K) ≠ 0)) hc2))⟩, by b1_jp,
      (by b1_om), by b1_jp⟩,
     ⟨⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-1 : K) ≠ 0)) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (6 : K) ≠ 0)) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-1 : K) ≠ 0)) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (6 : K) ≠ 0)) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-1 : K) ≠ 0)) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (6 : K) ≠ 0)) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero ((by norm_num : (-2 : K) ≠ 0)) hc1) (mul_ne_zero ((by norm_num : (3 : K) ≠ 0)) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero ((by norm_num : (-2 : K) ≠ 0)) hc1) (mul_ne_zero ((by norm_num : (3 : K) ≠ 0)) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      by b1_jp,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (hc1) hc1) (mul_ne_zero (mul_ne_zero ((by norm_num : (4 : K) ≠ 0)) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩⟩,
     ⟨by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev⟩,
     ⟨by b1_jp, (by b1_om), by b1_jp, by b1_jp,
      by b1_jp, (by b1_om), by b1_jp,
      by b1_jp, by b1_jp, ⟨by b1_om, by b1_om, by b1_om, by b1_zto, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-5 : K) ≠ 0)) hc1) hc1) (mul_ne_zero (mul_ne_zero ((by norm_num : (12 : K) ≠ 0)) hc2) hc2))⟩, by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_zto, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (4 : K) ≠ 0)) hc2) hc2) hc2) hc2))⟩, by b1_jp,
      (by b1_om), by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_zto, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-1 : K) ≠ 0)) hc1) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (6 : K) ≠ 0)) hc2) hc2) hc2) hc2) hc2))⟩, by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp⟩,
     ⟨⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-1 : K) ≠ 0)) hc1) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (6 : K) ≠ 0)) hc2) hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-1 : K) ≠ 0)) hc1) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (6 : K) ≠ 0)) hc2) hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-1 : K) ≠ 0)) hc1) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (6 : K) ≠ 0)) hc2) hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (by norm_num : (1 : K) ≠ 0), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (by norm_num : (1 : K) ≠ 0), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero ((by norm_num : (-1 : K) ≠ 0)) hc2) (hc1)), by b1_om, by b1_om, by b1_eq⟩,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp⟩⟩

set_option linter.unusedVariables false in
set_option maxHeartbeats 6000000 in
private theorem cHD2_lt1_R2_cond {K : Type u} [Field K] [CharZero K]
    (v₁ v₂ v₃ : ℤ) {c₁ c₂ s : K}
    (hc1 : c₁ ≠ 0) (hc2 : c₂ ≠ 0) (hs : s ≠ 0)
    (hv1 : v₁ ≤ -2)
    (hv2 : 0 ≤ v₂)
    (hv3 : v₃ = 0)
    (hcmp : 0 < v₁ + v₂ + 2)
    (hv_nz1 : ((v₁ : K) + (1 : K)) ≠ 0)
    (hv_nz2 : ((v₁ : K) - (v₂ : K)) ≠ 0)
    (hs_nz1 : (((9 : K) * s) - (2 : K)) ≠ 0)
    (hs_nz2 : (((9 : K) * s * (v₁ : K)) - (s * (v₂ : K)) + ((8 : K) * s) - ((2 : K) * (v₁ : K)) - (2 : K)) ≠ 0)
    (hs_nz3 : ((s * (v₁ : K)) - (s * (v₂ : K)) - ((2 : K) * (v₁ : K)) - (2 : K)) ≠ 0) :
    B1StepStgCond ⟨.XE (.TL), .XR, .XE (.TL), .XL, .XL, .XE (.TR), .XL, .XL, .XR, .XR, .XE (.TE 2), .XL, .XR, .XL, .XL, .XL⟩ (v₁) (v₂) (0) (c₁) c₂
      ⟨(-v₁ - 1), 0, (-v₂), (v₁ - v₂)⟩ ⟨0, (v₁ + v₂ + 2), (-2 * v₂ - 1), (v₁ - v₂)⟩ ⟨0, (v₁ + v₂ + 2), (-2 * v₂ - 1), (v₁ - v₂)⟩
      ⟨⟨5, 1, [s]⟩, ⟨3, 1, [(((-c₁ * s)) / ((2 : K)))]⟩, ⟨5, 0, [(((1 : K)) / (c₂))]⟩, ⟨4, 0, [(((-c₁)) / ((2 : K) * c₂))]⟩⟩
      ⟨⟨4, 0, [(1 : K), (((-(35 : K) * (v₁ : K) * c₁ + (6 : K) * (v₂ : K) * c₁ - (29 : K) * c₁)) / ((6 : K))), ((((509 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ - (96 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ + (581 : K) * (v₁ : K) * c₁ * c₁ - (18 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ - (30 : K) * (v₂ : K) * c₁ * c₁ + (156 : K) * c₁ * c₁)) / ((72 : K))), (((-(5663 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ + (576 : K) * (v₁ : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ - (3312 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ + (432 : K) * (v₁ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ - (3240 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ + (767 : K) * (v₁ : K) * c₁ * c₁ * c₁ + (54 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ + (1008 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ - (1710 : K) * (v₂ : K) * c₁ * c₁ * c₁)) / ((1296 : K)))]⟩, ⟨4, -1, [c₂, (((-(28 : K) * (v₁ : K) * c₁ * c₂ - (v₂ : K) * c₁ * c₂ - (26 : K) * c₁ * c₂)) / ((6 : K))), ((((68 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₂ + (380 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₂ - (18 : K) * (v₁ : K) * c₁ * c₁ * c₂ - (53 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₂ + (395 : K) * (v₂ : K) * c₁ * c₁ * c₂ - (18 : K) * c₁ * c₁ * c₂)) / ((72 : K))), ((((224 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₂ - (1986 : K) * (v₁ : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂ + (7338 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₂ - (3810 : K) * (v₁ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂ - (6150 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂ + (7750 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₂ + (971 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂ - (3177 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂ - (3734 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂ + (1404 : K) * c₁ * c₁ * c₁ * c₂)) / ((1296 : K)))]⟩, ⟨4, 1, [(((-c₁)) / (c₂ * c₂)), ((((2 : K) * (v₁ : K) * c₁ * c₁ - (2 : K) * (v₂ : K) * c₁ * c₁)) / ((3 : K) * c₂ * c₂)), (((-(2 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ + (4 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ - (2 : K) * (v₁ : K) * c₁ * c₁ * c₁ - (2 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ + (2 : K) * (v₂ : K) * c₁ * c₁ * c₁)) / ((9 : K) * c₂ * c₂)), ((((4 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ - (12 : K) * (v₁ : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (12 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ + (12 : K) * (v₁ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (24 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (8 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ - (4 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (12 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (8 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁)) / ((81 : K) * c₂ * c₂))]⟩, ⟨4, 0, [(((-c₁)) / (c₂)), (((-(v₁ : K) * c₁ * c₁ + (v₂ : K) * c₁ * c₁)) / ((2 : K) * c₂)), (((-(v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ + (2 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ + (v₁ : K) * c₁ * c₁ * c₁ - (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ - (v₂ : K) * c₁ * c₁ * c₁)) / ((8 : K) * c₂)), (((-(v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ + (3 : K) * (v₁ : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (3 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ - (3 : K) * (v₁ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (6 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (2 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ + (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (3 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (2 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁)) / ((48 : K) * c₂))]⟩⟩
      ⟨⟨4, 0, [(2 : K), (-(4 : K) * (v₁ : K) * c₁ - (4 : K) * c₁), ((((28 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ + (36 : K) * (v₁ : K) * c₁ * c₁ + (8 : K) * (v₂ : K) * c₁ * c₁ + (16 : K) * c₁ * c₁)) / ((9 : K))), (((-(40 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ - (32 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ - (32 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ + (8 : K) * (v₁ : K) * c₁ * c₁ * c₁ - (32 : K) * (v₂ : K) * c₁ * c₁ * c₁)) / ((27 : K)))]⟩, ⟨4, -1, [((((3 : K) * c₂)) / ((2 : K))), (-(2 : K) * (v₁ : K) * c₁ * c₂ - (v₂ : K) * c₁ * c₂ - (2 : K) * c₁ * c₂), ((((2 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₂ + (4 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₂ - (2 : K) * (v₁ : K) * c₁ * c₁ * c₂ + (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₂ + (7 : K) * (v₂ : K) * c₁ * c₁ * c₂ - (2 : K) * c₁ * c₁ * c₂)) / ((3 : K))), (((-(4 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₂ - (12 : K) * (v₁ : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂ + (36 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₂ - (12 : K) * (v₁ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂ - (12 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂ + (64 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₂ - (2 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂ - (30 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂ - (16 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂ + (24 : K) * c₁ * c₁ * c₁ * c₂)) / ((27 : K)))]⟩, ⟨4, 1, [(((-(4 : K) * c₁)) / ((3 : K) * c₂ * c₂))]⟩, ⟨4, 0, [(((-c₁)) / (c₂)), (((-(2 : K) * (v₁ : K) * c₁ * c₁ + (2 : K) * (v₂ : K) * c₁ * c₁)) / ((3 : K) * c₂)), (((-(2 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ + (4 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ + (2 : K) * (v₁ : K) * c₁ * c₁ * c₁ - (2 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ - (2 : K) * (v₂ : K) * c₁ * c₁ * c₁)) / ((9 : K) * c₂)), (((-(4 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ + (12 : K) * (v₁ : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (12 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ - (12 : K) * (v₁ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (24 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (8 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ + (4 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (12 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (8 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁)) / ((81 : K) * c₂))]⟩⟩
      ⟨(-v₁ + v₂), (v₂ + 1), 1, (v₁ + 1)⟩ ⟨(-v₂ - 1), (v₁ + v₂ + 2), (-3 * v₂ - 2), (v₁ - v₂)⟩ ⟨(-v₂ - 1), (v₁ + 1), (-2 * v₂ - 1), (v₁ - v₂)⟩
      ⟨⟨4, 1, [(((-c₁ * s)) / ((2 : K) * c₂))]⟩,
       ⟨4, 0, [(((-c₁)) / (c₂)), ((((32 : K) * (v₁ : K) * c₁ * c₁ - (3 : K) * (v₂ : K) * c₁ * c₁ + (29 : K) * c₁ * c₁)) / ((6 : K) * c₂)), (((-(308 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ - (132 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ - (398 : K) * (v₁ : K) * c₁ * c₁ * c₁ + (45 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ - (153 : K) * (v₂ : K) * c₁ * c₁ * c₁ - (156 : K) * c₁ * c₁ * c₁)) / ((72 : K) * c₂)), ((((2000 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ + (2898 : K) * (v₁ : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (1998 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ + (54 : K) * (v₁ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (8118 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (3008 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ - (351 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (576 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (3951 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁)) / ((1296 : K) * c₂))]⟩,
       ⟨4, 0, [(((-(2 : K) * c₁)) / (c₂)), ((((8 : K) * (v₁ : K) * c₁ * c₁ + (4 : K) * (v₂ : K) * c₁ * c₁ + (12 : K) * c₁ * c₁)) / ((3 : K) * c₂)), (((-(8 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ - (16 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ - (8 : K) * (v₁ : K) * c₁ * c₁ * c₁ - (4 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ - (36 : K) * (v₂ : K) * c₁ * c₁ * c₁ - (16 : K) * c₁ * c₁ * c₁)) / ((9 : K) * c₂)), ((((16 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ + (48 : K) * (v₁ : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (96 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ + (48 : K) * (v₁ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (144 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (208 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ + (8 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (144 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (280 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁)) / ((81 : K) * c₂))]⟩,
       ⟨2, 1, [s, (((-(35 : K) * (v₁ : K) * c₁ * s + (6 : K) * (v₂ : K) * c₁ * s - (29 : K) * c₁ * s)) / ((6 : K)))]⟩,
       ⟨2, 0, [(((2 : K)) / (c₂)), (((-(8 : K) * (v₁ : K) * c₁ - (3 : K) * c₁ * s - (8 : K) * c₁)) / ((2 : K) * c₂))]⟩,
       ⟨4, 2, [(((c₁ * c₁ * s)) / (c₂ * c₂ * c₂))]⟩,
       ⟨4, 1, [((((2 : K) * c₁ * c₁)) / ((3 : K) * c₂ * c₂ * c₂)), (((-c₁ * c₁ * c₁ * s)) / ((2 : K) * c₂ * c₂ * c₂))]⟩,
       ⟨4, 0, [(((c₁ * c₁)) / (c₂ * c₂)), ((((7 : K) * (v₁ : K) * c₁ * c₁ * c₁ - (7 : K) * (v₂ : K) * c₁ * c₁ * c₁)) / ((6 : K) * c₂ * c₂)), ((((49 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ - (98 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (25 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ + (49 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (25 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁)) / ((72 : K) * c₂ * c₂)), ((((343 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (1029 : K) * (v₁ : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (525 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (1029 : K) * (v₁ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (1050 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (182 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (343 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (525 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (182 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / ((1296 : K) * c₂ * c₂))]⟩,
       ⟨4, 1, [(((-c₁ * s)) / (c₂)), ((((47 : K) * (v₁ : K) * c₁ * c₁ * s - (6 : K) * (v₂ : K) * c₁ * c₁ * s + (41 : K) * c₁ * c₁ * s)) / ((6 : K) * c₂)), (((-(1461 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * s + (240 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * s - (2261 : K) * (v₁ : K) * c₁ * c₁ * c₁ * s + (18 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * s + (142 : K) * (v₂ : K) * c₁ * c₁ * c₁ * s - (916 : K) * c₁ * c₁ * c₁ * s)) / ((72 : K) * c₂)), ((((36707 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * s - (6048 : K) * (v₁ : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s + (68184 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * s - (1080 : K) * (v₁ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s + (240 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s + (44821 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * s - (54 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s - (2232 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s + (3030 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s + (11184 : K) * c₁ * c₁ * c₁ * c₁ * s)) / ((1296 : K) * c₂))]⟩,
       ⟨2, 0, [(((-c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂)), ((((5 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ + (7 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (12 : K) * c₁ * c₁ * c₁ * c₁)) / ((6 : K) * c₂ * c₂ * c₂))]⟩,
       ⟨2, 1, [(((-c₁ * c₁ * c₁ * s)) / ((2 : K) * c₂ * c₂)), ((((28 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * s + (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s + (29 : K) * c₁ * c₁ * c₁ * c₁ * s)) / ((12 : K) * c₂ * c₂))]⟩,
       ⟨4, 0, [(((-(3 : K) * c₁ * s)) / ((2 : K))), ((((40 : K) * (v₁ : K) * c₁ * c₁ * s + (v₂ : K) * c₁ * c₁ * s + (37 : K) * c₁ * c₁ * s)) / ((4 : K))), (((-(852 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * s - (404 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * s - (1342 : K) * (v₁ : K) * c₁ * c₁ * c₁ * s + (53 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * s - (449 : K) * (v₂ : K) * c₁ * c₁ * c₁ * s - (588 : K) * c₁ * c₁ * c₁ * s)) / ((48 : K))), ((((12592 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * s + (16002 : K) * (v₁ : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s + (13506 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * s + (1902 : K) * (v₁ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s + (36726 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s + (2384 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * s - (971 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s + (1524 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s + (20039 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s + (192 : K) * c₁ * c₁ * c₁ * c₁ * s)) / ((864 : K)))]⟩,
       ⟨4, -1, [c₁, (((-(80 : K) * (v₁ : K) * c₁ * c₁ - (2 : K) * (v₂ : K) * c₁ * c₁ + (9 : K) * c₁ * c₁ * s - (76 : K) * c₁ * c₁)) / ((12 : K))), ((((852 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ + (404 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ - (360 : K) * (v₁ : K) * c₁ * c₁ * c₁ * s + (1422 : K) * (v₁ : K) * c₁ * c₁ * c₁ - (53 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ - (9 : K) * (v₂ : K) * c₁ * c₁ * c₁ * s + (451 : K) * (v₂ : K) * c₁ * c₁ * c₁ - (333 : K) * c₁ * c₁ * c₁ * s + (670 : K) * c₁ * c₁ * c₁)) / ((72 : K))), (((-(25184 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ - (32004 : K) * (v₁ : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (23004 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * s - (32124 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ - (3804 : K) * (v₁ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (10908 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s - (75876 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (36234 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * s - (14740 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ + (1942 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (1431 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s - (2730 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (12123 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s - (42820 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (15876 : K) * c₁ * c₁ * c₁ * c₁ * s - (5880 : K) * c₁ * c₁ * c₁ * c₁)) / ((2592 : K)))]⟩,
       ⟨4, 1, [(((-c₁ * c₁ * c₁ * s)) / (c₂ * c₂ * c₂)), ((((40 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * s + (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s + (41 : K) * c₁ * c₁ * c₁ * c₁ * s)) / ((6 : K) * c₂ * c₂ * c₂)), (((-(852 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s - (404 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s - (1662 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s + (53 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s - (457 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s - (916 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s)) / ((72 : K) * c₂ * c₂ * c₂)), ((((12592 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s + (16002 : K) * (v₁ : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s + (23730 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s + (1902 : K) * (v₁ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s + (41574 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s + (22328 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s - (971 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s + (888 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s + (25523 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s + (11184 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s)) / ((1296 : K) * c₂ * c₂ * c₂))]⟩,
       ⟨2, 1, [(((-c₁ * s)) / ((2 : K))), ((((35 : K) * (v₁ : K) * c₁ * c₁ * s - (6 : K) * (v₂ : K) * c₁ * c₁ * s + (29 : K) * c₁ * c₁ * s)) / ((12 : K)))]⟩,
       ⟨2, 0, [(((-c₁)) / (c₂)), ((((2 : K) * (v₁ : K) * c₁ * c₁ + (2 : K) * c₁ * c₁)) / (c₂))]⟩,
       ⟨4, -2, [(((c₂ * c₂ * c₂)) / (s * c₁ * c₁)), ((((3 : K) * c₂ * c₂ * c₂ * s + (2 : K) * c₂ * c₂ * c₂)) / ((4 : K) * c₁ * s)), (((c₂ * c₂ * c₂)) / ((2 : K)))]⟩,
       ⟨4, -1, [((((3 : K) * c₂)) / ((2 : K))), ((((7 : K) * (v₁ : K) * c₁ * c₂ - (7 : K) * (v₂ : K) * c₁ * c₂ + (4 : K) * c₁ * c₂)) / ((4 : K))), ((((49 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₂ - (98 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₂ + (31 : K) * (v₁ : K) * c₁ * c₁ * c₂ + (49 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₂ - (31 : K) * (v₂ : K) * c₁ * c₁ * c₂)) / ((48 : K))), ((((343 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₂ - (1029 : K) * (v₁ : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂ + (63 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₂ + (1029 : K) * (v₁ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂ - (126 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂ - (118 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₂ - (343 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂ + (63 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂ + (118 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂)) / ((864 : K)))]⟩,
       ⟨2, 0, [(1 : K), (((-(3 : K) * c₁ * s)) / ((4 : K)))]⟩,
       ⟨4, 0, [(1 : K), ((((3 : K) * c₁ * s + (2 : K) * c₁)) / ((4 : K))), (((c₁ * c₁ * s)) / ((2 : K)))]⟩,
       ⟨4, 0, [(1 : K), (((-(9 : K) * c₁ * s + (8 : K) * c₁)) / ((12 : K))), (((-c₁ * c₁ * s)) / ((2 : K)))]⟩,
       ⟨2, 0, [c₁, (((-(3 : K) * (v₁ : K) * c₁ * c₁ * s)) / ((4 : K)))]⟩,
       ⟨1, 0, [c₂]⟩,
       ⟨1, 0, [(1 : K)]⟩,
       ⟨4, 0, [c₁, ((((3 : K) * (v₁ : K) * c₁ * c₁ * s + (2 : K) * (v₁ : K) * c₁ * c₁)) / ((4 : K))), ((((9 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * s * s + (12 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * s + (4 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ - (9 : K) * (v₁ : K) * c₁ * c₁ * c₁ * s * s + (4 : K) * (v₁ : K) * c₁ * c₁ * c₁ * s - (4 : K) * (v₁ : K) * c₁ * c₁ * c₁)) / ((32 : K))), ((((27 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * s * s * s + (54 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * s * s + (36 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * s + (8 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ - (81 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * s * s * s - (18 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * s * s - (12 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * s - (24 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ + (54 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * s * s * s - (36 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * s * s - (24 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * s + (16 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁)) / ((384 : K)))]⟩,
       ⟨4, 0, [c₂, ((((3 : K) * (v₂ : K) * c₁ * c₂ * s + (2 : K) * (v₂ : K) * c₁ * c₂)) / ((4 : K))), ((((9 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₂ * s * s + (12 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₂ * s + (4 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₂ - (9 : K) * (v₂ : K) * c₁ * c₁ * c₂ * s * s + (4 : K) * (v₂ : K) * c₁ * c₁ * c₂ * s - (4 : K) * (v₂ : K) * c₁ * c₁ * c₂)) / ((32 : K))), ((((27 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂ * s * s * s + (54 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂ * s * s + (36 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂ * s + (8 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂ - (81 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂ * s * s * s - (18 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂ * s * s - (12 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂ * s - (24 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂ + (54 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂ * s * s * s - (36 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂ * s * s - (24 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂ * s + (16 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂)) / ((384 : K)))]⟩,
       ⟨1, 0, [(1 : K)]⟩,
       ⟨4, 0, [c₁, (((-(9 : K) * (v₁ : K) * c₁ * c₁ * s + (8 : K) * (v₁ : K) * c₁ * c₁)) / ((12 : K))), ((((81 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * s * s - (144 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * s + (64 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ - (81 : K) * (v₁ : K) * c₁ * c₁ * c₁ * s * s - (64 : K) * (v₁ : K) * c₁ * c₁ * c₁)) / ((288 : K))), (((-(729 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * s * s * s + (1944 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * s * s - (1728 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * s + (512 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ + (2187 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * s * s * s - (1944 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * s * s + (1728 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * s - (1536 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ - (1458 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * s * s * s + (1024 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁)) / ((10368 : K)))]⟩,
       ⟨4, 0, [c₂, (((-(9 : K) * (v₂ : K) * c₁ * c₂ * s + (8 : K) * (v₂ : K) * c₁ * c₂)) / ((12 : K))), ((((81 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₂ * s * s - (144 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₂ * s + (64 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₂ - (81 : K) * (v₂ : K) * c₁ * c₁ * c₂ * s * s - (64 : K) * (v₂ : K) * c₁ * c₁ * c₂)) / ((288 : K))), (((-(729 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂ * s * s * s + (1944 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂ * s * s - (1728 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂ * s + (512 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂ + (2187 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂ * s * s * s - (1944 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂ * s * s + (1728 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂ * s - (1536 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂ - (1458 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂ * s * s * s + (1024 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂)) / ((10368 : K)))]⟩,
       ⟨2, 0, [(1 : K)]⟩,
       ⟨2, 0, [((((2 : K) * c₁)) / (c₂)), (((-(3 : K) * (v₁ : K) * c₁ * c₁ * s - (8 : K) * (v₁ : K) * c₁ * c₁ - (3 : K) * c₁ * c₁ * s - (8 : K) * c₁ * c₁)) / ((2 : K) * c₂))]⟩,
       ⟨1, 0, [(2 : K)]⟩,
       ⟨1, 0, [((((2 : K) * c₁)) / (c₂))]⟩,
       ⟨4, 2, [(((c₁ * c₁ * c₁ * s)) / (c₂ * c₂ * c₂)), ((((3 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * s * s + (2 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * s)) / ((4 : K) * c₂ * c₂ * c₂)), ((((9 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s + (12 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s + (4 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s - (9 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s + (4 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (4 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s)) / ((32 : K) * c₂ * c₂ * c₂)), ((((27 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s + (54 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s + (36 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s + (8 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s - (81 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s - (18 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s - (12 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (24 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s + (54 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s - (36 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s - (24 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s + (16 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s)) / ((384 : K) * c₂ * c₂ * c₂))]⟩,
       ⟨4, 2, [(((c₁ * c₁ * s)) / (c₂ * c₂)), ((((3 : K) * (v₂ : K) * c₁ * c₁ * c₁ * s * s + (2 : K) * (v₂ : K) * c₁ * c₁ * c₁ * s)) / ((4 : K) * c₂ * c₂)), ((((9 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s * s * s + (12 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s * s + (4 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s - (9 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s * s * s + (4 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s * s - (4 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s)) / ((32 : K) * c₂ * c₂)), ((((27 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s + (54 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s + (36 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s + (8 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s - (81 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s - (18 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s - (12 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (24 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s + (54 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s - (36 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s - (24 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s + (16 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s)) / ((384 : K) * c₂ * c₂))]⟩,
       ⟨2, 0, [(((c₁ * c₁)) / (c₂ * c₂)), ((((7 : K) * (v₁ : K) * c₁ * c₁ * c₁ - (7 : K) * (v₂ : K) * c₁ * c₁ * c₁)) / ((6 : K) * c₂ * c₂))]⟩,
       ⟨4, 1, [((((2 : K) * c₁ * c₁ * c₁ * c₁)) / ((3 : K) * c₂ * c₂ * c₂ * c₂)), ((((14 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (9 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s - (6 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (9 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s)) / ((18 : K) * c₂ * c₂ * c₂ * c₂)), ((((196 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (252 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s - (168 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (252 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s - (100 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (81 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s + (108 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s + (36 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (81 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s + (108 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s + (36 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / ((432 : K) * c₂ * c₂ * c₂ * c₂)), ((((2744 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (5292 : K) * (v₁ : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s - (3528 : K) * (v₁ : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (5292 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s - (4200 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (3402 : K) * (v₁ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s + (4536 : K) * (v₁ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s + (1512 : K) * (v₁ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (3402 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s + (7236 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s + (3312 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (2700 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s + (1456 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (729 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s - (1458 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (972 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s - (216 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (1458 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (1944 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s - (648 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (729 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s - (972 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s - (432 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / ((15552 : K) * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨4, 1, [((((2 : K) * c₁ * c₁ * c₁)) / ((3 : K) * c₂ * c₂ * c₂)), (((-(9 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * s + (8 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ - (9 : K) * c₁ * c₁ * c₁ * c₁ * s)) / ((18 : K) * c₂ * c₂ * c₂)), ((((81 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (144 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s + (64 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (81 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (144 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s - (64 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / ((432 : K) * c₂ * c₂ * c₂)), (((-(729 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s + (1944 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (1728 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s + (512 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (1944 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (1536 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (729 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s + (1728 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s + (1024 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / ((15552 : K) * c₂ * c₂ * c₂))]⟩,
       ⟨2, 5, [(((-(9 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s + (2 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s + (9 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s - (2 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s)) / ((24 : K) * c₂ * c₂ * c₂ * c₂ * c₂ * c₂)), (((-(126 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s + (28 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s + (126 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s - (28 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s + (81 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s - (36 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s - (12 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (81 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s + (36 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s + (12 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s)) / ((288 : K) * c₂ * c₂ * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨2, 2, [(((-c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s)) / (c₂ * c₂ * c₂ * c₂ * c₂ * c₂)), (((-(9 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s + (4 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s + (14 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s + (24 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s)) / ((12 : K) * c₂ * c₂ * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨2, 5, [((((9 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s - (2 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (9 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s + (2 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s)) / ((12 : K) * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ * c₂)), (((-(81 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s - (72 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s + (20 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s + (81 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s + (72 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s - (20 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (162 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s - (162 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s + (60 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s + (162 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s + (162 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s - (60 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s)) / ((144 : K) * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨2, 5, [((((9 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s - (2 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (9 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s + (2 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s)) / ((24 : K) * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ * c₂)), (((-(90 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s + (20 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s + (90 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s - (20 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (81 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s - (180 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s + (60 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s + (81 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s + (180 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s - (60 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s)) / ((288 : K) * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 2, [(((-c₁ * c₁ * c₁ * c₁ * c₁ * s)) / (c₂ * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 2, [(((-c₁ * c₁ * c₁ * c₁ * c₁ * s)) / (c₂ * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨2, 3, [((((9 : K) * (v₁ : K) * c₁ * c₁ * c₁ * s * s - (2 : K) * (v₁ : K) * c₁ * c₁ * c₁ * s - (9 : K) * (v₂ : K) * c₁ * c₁ * c₁ * s * s + (2 : K) * (v₂ : K) * c₁ * c₁ * c₁ * s)) / ((12 : K) * c₂)), (((-(81 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * s * s * s - (9 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * s * s + (6 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * s + (81 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s * s * s + (72 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s * s - (20 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s - (81 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * s * s * s + (27 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * s * s + (6 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * s - (63 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s * s + (14 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s + (81 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s * s * s - (27 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s * s - (6 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s)) / ((72 : K) * c₂))]⟩,
       ⟨2, 3, [((((9 : K) * (v₁ : K) * c₁ * c₁ * c₁ * s * s - (2 : K) * (v₁ : K) * c₁ * c₁ * c₁ * s - (9 : K) * (v₂ : K) * c₁ * c₁ * c₁ * s * s + (2 : K) * (v₂ : K) * c₁ * c₁ * c₁ * s)) / ((24 : K) * c₂)), (((-(81 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * s * s * s - (36 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * s * s + (12 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * s + (81 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s * s * s + (162 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s * s - (40 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s - (81 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * s * s * s + (36 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * s * s + (12 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * s - (126 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s * s + (28 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s + (81 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s * s * s - (36 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s * s - (12 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s)) / ((288 : K) * c₂))]⟩,
       ⟨1, 0, [(((-c₂)) / (c₁))]⟩,
       ⟨2, -3, [((((12 : K) * c₂)) / (((v₁ : K) - (v₂ : K)) * s * c₁ * c₁ * c₁ * (((9 : K) * s) - (2 : K)))), ((((162 : K) * (v₁ : K) * c₂ * s * s + (18 : K) * (v₁ : K) * c₂ * s - (12 : K) * (v₁ : K) * c₂ - (126 : K) * (v₂ : K) * c₂ * s + (28 : K) * (v₂ : K) * c₂ + (162 : K) * c₂ * s * s - (54 : K) * c₂ * s - (12 : K) * c₂)) / (((v₁ : K) - (v₂ : K)) * s * c₁ * c₁ * (((9 : K) * s) - (2 : K)) * (((9 : K) * s) - (2 : K))))]⟩,
       ⟨2, -3, [((((24 : K) * c₂)) / (((v₁ : K) - (v₂ : K)) * s * c₁ * c₁ * c₁ * (((9 : K) * s) - (2 : K)))), ((((162 : K) * (v₁ : K) * c₂ * s * s + (72 : K) * (v₁ : K) * c₂ * s - (24 : K) * (v₁ : K) * c₂ - (252 : K) * (v₂ : K) * c₂ * s + (56 : K) * (v₂ : K) * c₂ + (162 : K) * c₂ * s * s - (72 : K) * c₂ * s - (24 : K) * c₂)) / (((v₁ : K) - (v₂ : K)) * s * c₁ * c₁ * (((9 : K) * s) - (2 : K)) * (((9 : K) * s) - (2 : K))))]⟩,
       ⟨1, 0, [(((-c₁)) / (c₂))]⟩,
       ⟨⟨2, -2, [((((12 : K) * c₂)) / (((v₁ : K) - (v₂ : K)) * c₁ * c₁ * c₁ * (((9 : K) * s) - (2 : K)))), ((((162 : K) * (v₁ : K) * c₂ * s * s - (612 : K) * (v₁ : K) * c₂ * s + (128 : K) * (v₁ : K) * c₂ - (18 : K) * (v₂ : K) * c₂ * s + (4 : K) * (v₂ : K) * c₂ + (162 : K) * c₂ * s * s - (576 : K) * c₂ * s + (104 : K) * c₂)) / (((v₁ : K) - (v₂ : K)) * c₁ * c₁ * (((9 : K) * s) - (2 : K)) * (((9 : K) * s) - (2 : K))))]⟩, ⟨2, -2, [(((-(12 : K) * c₂)) / (((v₁ : K) - (v₂ : K)) * c₁ * c₁ * (((9 : K) * s) - (2 : K)))), (((-(81 : K) * (v₁ : K) * c₂ * s * s + (594 : K) * (v₁ : K) * c₂ * s - (128 : K) * (v₁ : K) * c₂ + (18 : K) * (v₂ : K) * c₂ * s - (4 : K) * (v₂ : K) * c₂ - (81 : K) * c₂ * s * s + (558 : K) * c₂ * s - (104 : K) * c₂)) / (((v₁ : K) - (v₂ : K)) * c₁ * (((9 : K) * s) - (2 : K)) * (((9 : K) * s) - (2 : K))))]⟩, ⟨2, -3, [(((24 : K)) / (((v₁ : K) - (v₂ : K)) * s * c₁ * c₁ * c₁ * (((9 : K) * s) - (2 : K)))), ((((324 : K) * (v₁ : K) * s * s - (396 : K) * (v₁ : K) * s + (72 : K) * (v₁ : K) - (252 : K) * (v₂ : K) * s + (56 : K) * (v₂ : K) + (162 : K) * s * s - (504 : K) * s + (72 : K))) / (((v₁ : K) - (v₂ : K)) * s * c₁ * c₁ * (((9 : K) * s) - (2 : K)) * (((9 : K) * s) - (2 : K))))]⟩, ⟨2, -3, [(((-(24 : K))) / (((v₁ : K) - (v₂ : K)) * s * c₁ * c₁ * (((9 : K) * s) - (2 : K)))), (((-(162 : K) * (v₁ : K) * s * s + (360 : K) * (v₁ : K) * s - (72 : K) * (v₁ : K) + (252 : K) * (v₂ : K) * s - (56 : K) * (v₂ : K) - (162 : K) * s * s + (504 : K) * s - (72 : K))) / (((v₁ : K) - (v₂ : K)) * c₁ * s * (((9 : K) * s) - (2 : K)) * (((9 : K) * s) - (2 : K))))]⟩⟩,
       ⟨⟨1, 3, [((((9 : K) * (v₁ : K) * c₁ * c₁ * c₁ * s * s - (2 : K) * (v₁ : K) * c₁ * c₁ * c₁ * s - (9 : K) * (v₂ : K) * c₁ * c₁ * c₁ * s * s + (2 : K) * (v₂ : K) * c₁ * c₁ * c₁ * s)) / ((12 : K) * c₂))]⟩, ⟨1, 1, [(((-(9 : K) * (v₁ : K) * c₁ * c₁ * c₂ * s + (2 : K) * (v₁ : K) * c₁ * c₁ * c₂ + (9 : K) * (v₂ : K) * c₁ * c₁ * c₂ * s - (2 : K) * (v₂ : K) * c₁ * c₁ * c₂)) / ((12 : K)))]⟩, ⟨1, 2, [(((c₁ * c₁ * s)) / (c₂ * c₂ * c₂))]⟩, ⟨1, 0, [(((-c₁)) / (c₂))]⟩⟩,
       ⟨⟨1, 3, [((((9 : K) * (v₁ : K) * c₁ * c₁ * c₁ * s * s - (2 : K) * (v₁ : K) * c₁ * c₁ * c₁ * s - (9 : K) * (v₂ : K) * c₁ * c₁ * c₁ * s * s + (2 : K) * (v₂ : K) * c₁ * c₁ * c₁ * s)) / ((24 : K) * c₂))]⟩, ⟨1, 2, [((((9 : K) * (v₁ : K) * c₁ * c₁ * c₁ * s * s - (2 : K) * (v₁ : K) * c₁ * c₁ * c₁ * s - (9 : K) * (v₂ : K) * c₁ * c₁ * c₁ * s * s + (2 : K) * (v₂ : K) * c₁ * c₁ * c₁ * s)) / ((16 : K)))]⟩, ⟨1, 1, [(((-(2 : K) * c₁)) / ((3 : K) * c₂ * c₂))]⟩, ⟨1, 0, [(((-c₁)) / (c₂))]⟩⟩⟩ := by
  dsimp (config := { zeta := true, beta := true, iota := true, proj := true }) only [B1StepStgCond]
  try generalize h__d4 : (((9 : K) * s * (v₁ : K)) - (s * (v₂ : K)) + ((8 : K) * s) - ((2 : K) * (v₁ : K)) - (2 : K)) = d__4 at *
  try generalize h__d5 : ((s * (v₁ : K)) - (s * (v₂ : K)) - ((2 : K) * (v₁ : K)) - (2 : K)) = d__5 at *
  try generalize h__d3 : (((9 : K) * s) - (2 : K)) = d__3 at *
  try generalize h__d2 : ((v₁ : K) - (v₂ : K)) = d__2 at *
  try generalize h__d1 : ((v₁ : K) + (1 : K)) = d__1 at *
  refine ⟨⟨by omega, by omega, by omega, by omega, by omega, by omega,
      by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
      by omega, by omega, by omega, by omega⟩,
     ⟨by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero ((by norm_num : (2 : K) ≠ 0)) (hc2))⟩, by b1_jp,
      (by b1_om), by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (2 : K) ≠ 0)) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (3 : K) ≠ 0)) hc2) hc2) hc2))⟩, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal hc1⟩, by b1_jp,
      (by b1_om), by b1_jp⟩,
     ⟨⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-1 : K) ≠ 0)) hs) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-1 : K) ≠ 0)) hs) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-1 : K) ≠ 0)) hs) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-1 : K) ≠ 0)) hc1) hs) (hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-1 : K) ≠ 0)) hc1) hs) (hc2)), by b1_om, by b1_om, by b1_eq⟩,
      by b1_jp,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (hc1) hc1) (mul_ne_zero (hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩⟩,
     ⟨by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev⟩,
     ⟨by b1_jp, (by b1_om), by b1_jp, by b1_jp,
      by b1_jp, (by b1_om), by b1_jp,
      by b1_jp, by b1_jp, (by b1_om), by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_zto, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-1 : K) ≠ 0)) hv_nz2) hs) hs) hc1) hc1) hc1) hc1) hc1) hc1) hc1) hc1) hs_nz1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (24 : K) ≠ 0)) hc2) hc2) hc2) hc2) hc2) hc2))⟩, by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp⟩,
     ⟨⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hs) hc1) hc1) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hs) hc1) hc1) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hs) hc1) hc1) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hv_nz2) hs) hc1) hc1) hc1) hs_nz1) (mul_ne_zero ((by norm_num : (12 : K) ≠ 0)) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hv_nz2) hs) hc1) hc1) hc1) hs_nz1) (mul_ne_zero ((by norm_num : (24 : K) ≠ 0)) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero ((by norm_num : (-1 : K) ≠ 0)) hc2) (hc1)), by b1_om, by b1_om, by b1_eq⟩,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp⟩⟩

set_option linter.unusedVariables false in
set_option maxHeartbeats 2400000 in
private theorem cHD2_lt1_R3_cond {K : Type u} [Field K] [CharZero K]
    (v₁ v₂ v₃ : ℤ) {c₁ c₂ s : K}
    (hc1 : c₁ ≠ 0) (hc2 : c₂ ≠ 0) (hs : s ≠ 0)
    (hv1 : v₁ ≤ -2)
    (hv2 : 0 ≤ v₂)
    (hv3 : v₃ = 0)
    (hcmp : 0 < v₁ + v₂ + 2)
    (hv_nz1 : ((v₁ : K) + (1 : K)) ≠ 0)
    (hv_nz2 : ((v₁ : K) - (v₂ : K)) ≠ 0)
    (hs_nz1 : (((9 : K) * s) - (2 : K)) ≠ 0)
    (hs_nz2 : (((9 : K) * s * (v₁ : K)) - (s * (v₂ : K)) + ((8 : K) * s) - ((2 : K) * (v₁ : K)) - (2 : K)) ≠ 0)
    (hs_nz3 : ((s * (v₁ : K)) - (s * (v₂ : K)) - ((2 : K) * (v₁ : K)) - (2 : K)) ≠ 0) :
    B1StepStgCond ⟨.XE (.TL), .XR, .XE (.TL), .XL, .XL, .XE (.TR), .XL, .XL, .XL, .XL, .XR, .XL, .XR, .XL, .XE (.TE 1), .XL⟩ (v₁) (v₂) (0) (c₁) c₂
      ⟨(-v₁ + v₂), (v₂ + 1), 1, (v₁ + 1)⟩ ⟨(-2 * v₁ - 2), (-v₁ - 1), (-v₂), (v₁ - v₂)⟩ ⟨(-2 * v₁ - 2), (-v₁ - 1), (-v₁ - v₂ - 1), (-v₂ - 1)⟩
      ⟨⟨2, -2, [((((12 : K) * c₂)) / (((v₁ : K) - (v₂ : K)) * c₁ * c₁ * c₁ * (((9 : K) * s) - (2 : K)))), ((((162 : K) * (v₁ : K) * c₂ * s * s - (612 : K) * (v₁ : K) * c₂ * s + (128 : K) * (v₁ : K) * c₂ - (18 : K) * (v₂ : K) * c₂ * s + (4 : K) * (v₂ : K) * c₂ + (162 : K) * c₂ * s * s - (576 : K) * c₂ * s + (104 : K) * c₂)) / (((v₁ : K) - (v₂ : K)) * c₁ * c₁ * (((9 : K) * s) - (2 : K)) * (((9 : K) * s) - (2 : K))))]⟩, ⟨2, -2, [(((-(12 : K) * c₂)) / (((v₁ : K) - (v₂ : K)) * c₁ * c₁ * (((9 : K) * s) - (2 : K)))), (((-(81 : K) * (v₁ : K) * c₂ * s * s + (594 : K) * (v₁ : K) * c₂ * s - (128 : K) * (v₁ : K) * c₂ + (18 : K) * (v₂ : K) * c₂ * s - (4 : K) * (v₂ : K) * c₂ - (81 : K) * c₂ * s * s + (558 : K) * c₂ * s - (104 : K) * c₂)) / (((v₁ : K) - (v₂ : K)) * c₁ * (((9 : K) * s) - (2 : K)) * (((9 : K) * s) - (2 : K))))]⟩, ⟨2, -3, [(((24 : K)) / (((v₁ : K) - (v₂ : K)) * s * c₁ * c₁ * c₁ * (((9 : K) * s) - (2 : K)))), ((((324 : K) * (v₁ : K) * s * s - (396 : K) * (v₁ : K) * s + (72 : K) * (v₁ : K) - (252 : K) * (v₂ : K) * s + (56 : K) * (v₂ : K) + (162 : K) * s * s - (504 : K) * s + (72 : K))) / (((v₁ : K) - (v₂ : K)) * s * c₁ * c₁ * (((9 : K) * s) - (2 : K)) * (((9 : K) * s) - (2 : K))))]⟩, ⟨2, -3, [(((-(24 : K))) / (((v₁ : K) - (v₂ : K)) * s * c₁ * c₁ * (((9 : K) * s) - (2 : K)))), (((-(162 : K) * (v₁ : K) * s * s + (360 : K) * (v₁ : K) * s - (72 : K) * (v₁ : K) + (252 : K) * (v₂ : K) * s - (56 : K) * (v₂ : K) - (162 : K) * s * s + (504 : K) * s - (72 : K))) / (((v₁ : K) - (v₂ : K)) * c₁ * s * (((9 : K) * s) - (2 : K)) * (((9 : K) * s) - (2 : K))))]⟩⟩
      ⟨⟨2, 2, [(1 : K), ((((35 : K) * (v₁ : K) * c₁ - (6 : K) * (v₂ : K) * c₁ + (29 : K) * c₁)) / ((6 : K)))]⟩, ⟨2, 2, [(((-c₁)) / ((3 : K))), (((-(7 : K) * (v₁ : K) * c₁ * c₁ - (7 : K) * c₁ * c₁)) / ((9 : K)))]⟩, ⟨2, 0, [(((2 : K)) / (c₂)), ((((9 : K) * (v₁ : K) * c₁ - (2 : K) * (v₂ : K) * c₁ + (6 : K) * c₁)) / (c₂))]⟩, ⟨2, 0, [(((-(2 : K) * c₁)) / ((3 : K) * c₂)), (((-(2 : K) * (v₁ : K) * c₁ * c₁ - (2 : K) * c₁ * c₁)) / ((3 : K) * c₂))]⟩⟩
      ⟨⟨2, 2, [(3 : K), ((6 : K) * (v₁ : K) * c₁ + (6 : K) * c₁)]⟩, ⟨2, 2, [(-(3 : K) * c₁), (-(4 : K) * (v₁ : K) * c₁ * c₁ - (4 : K) * c₁ * c₁)]⟩, ⟨2, 1, [(((3 : K)) / ((2 : K) * c₂)), ((((3 : K) * (v₁ : K) * c₁ + (2 : K) * c₁)) / (c₂))]⟩, ⟨2, 1, [(((-(3 : K) * c₁)) / ((2 : K) * c₂)), (((-(2 : K) * (v₁ : K) * c₁ * c₁ - (2 : K) * c₁ * c₁)) / (c₂))]⟩⟩
      ⟨(-3 * v₁ + v₂ - 2), (-2 * v₁ + v₂ - 1), (-2 * v₁ - 1), (-v₁ - 1)⟩ ⟨0, (v₁ + 1), (-v₁ - v₂ - 1), (-v₂ - 1)⟩ ⟨0, (v₁ - v₂), 1, (v₁ - v₂)⟩
      ⟨⟨2, -5, [(((-(288 : K) * c₂)) / (((v₁ : K) - (v₂ : K)) * ((v₁ : K) - (v₂ : K)) * s * c₁ * c₁ * c₁ * c₁ * c₁ * (((9 : K) * s) - (2 : K)) * (((9 : K) * s) - (2 : K)))), (((-(5832 : K) * (v₁ : K) * c₂ * s * s + (19008 : K) * (v₁ : K) * c₂ * s - (3936 : K) * (v₁ : K) * c₂ + (3456 : K) * (v₂ : K) * c₂ * s - (768 : K) * (v₂ : K) * c₂ - (5832 : K) * c₂ * s * s + (19872 : K) * c₂ * s - (3360 : K) * c₂)) / (((v₁ : K) - (v₂ : K)) * ((v₁ : K) - (v₂ : K)) * s * c₁ * c₁ * c₁ * c₁ * (((9 : K) * s) - (2 : K)) * (((9 : K) * s) - (2 : K)) * (((9 : K) * s) - (2 : K))))]⟩,
       ⟨2, 2, [(((-(2 : K) * c₁)) / ((3 : K) * c₂)), (((-(41 : K) * (v₁ : K) * c₁ * c₁ + (6 : K) * (v₂ : K) * c₁ * c₁ - (35 : K) * c₁ * c₁)) / ((9 : K) * c₂))]⟩,
       ⟨2, 3, [(((-(9 : K) * c₁)) / ((2 : K) * c₂)), (((-(15 : K) * (v₁ : K) * c₁ * c₁ - (15 : K) * c₁ * c₁)) / (c₂))]⟩,
       ⟨2, 0, [((((12 : K) * c₂)) / (((v₁ : K) - (v₂ : K)) * c₁ * c₁ * c₁ * (((9 : K) * s) - (2 : K)))), ((((162 : K) * (v₁ : K) * c₂ * s * s + (18 : K) * (v₁ : K) * c₂ * s - (12 : K) * (v₁ : K) * c₂ - (126 : K) * (v₂ : K) * c₂ * s + (28 : K) * (v₂ : K) * c₂ + (162 : K) * c₂ * s * s - (54 : K) * c₂ * s - (12 : K) * c₂)) / (((v₁ : K) - (v₂ : K)) * c₁ * c₁ * (((9 : K) * s) - (2 : K)) * (((9 : K) * s) - (2 : K))))]⟩,
       ⟨2, -1, [(((72 : K)) / (((v₁ : K) - (v₂ : K)) * s * c₁ * c₁ * c₁ * (((9 : K) * s) - (2 : K)))), ((((972 : K) * (v₁ : K) * s * s + (108 : K) * (v₁ : K) * s - (72 : K) * (v₁ : K) - (756 : K) * (v₂ : K) * s + (168 : K) * (v₂ : K) - (162 : K) * s * s - (72 : K) * s - (72 : K))) / (((v₁ : K) - (v₂ : K)) * s * c₁ * c₁ * (((9 : K) * s) - (2 : K)) * (((9 : K) * s) - (2 : K))))]⟩,
       ⟨2, -1, [(((-(36 : K))) / (((v₁ : K) - (v₂ : K)) * c₂ * c₁ * c₁ * (((9 : K) * s) - (2 : K)))), (((-(486 : K) * (v₁ : K) * s * s - (54 : K) * (v₁ : K) * s + (36 : K) * (v₁ : K) + (378 : K) * (v₂ : K) * s - (84 : K) * (v₂ : K) - (486 : K) * s * s + (324 : K) * s)) / (((v₁ : K) - (v₂ : K)) * c₁ * c₂ * (((9 : K) * s) - (2 : K)) * (((9 : K) * s) - (2 : K))))]⟩,
       ⟨2, -2, [(((-(36 : K))) / (((v₁ : K) - (v₂ : K)) * c₂ * s * c₁ * c₁ * (((9 : K) * s) - (2 : K)))), (((-(243 : K) * (v₁ : K) * s * s - (108 : K) * (v₁ : K) * s + (36 : K) * (v₁ : K) + (378 : K) * (v₂ : K) * s - (84 : K) * (v₂ : K) + (81 : K) * s * s + (252 : K) * s - (12 : K))) / (((v₁ : K) - (v₂ : K)) * c₁ * c₂ * s * (((9 : K) * s) - (2 : K)) * (((9 : K) * s) - (2 : K))))]⟩,
       ⟨2, 1, [(((c₁ * c₁)) / (c₂ * c₂)), ((((7 : K) * (v₁ : K) * c₁ * c₁ * c₁ + (7 : K) * c₁ * c₁ * c₁)) / ((3 : K) * c₂ * c₂))]⟩,
       ⟨2, -1, [(((-(864 : K) * c₂)) / (((v₁ : K) - (v₂ : K)) * ((v₁ : K) - (v₂ : K)) * s * c₁ * c₁ * c₁ * c₁ * c₁ * (((9 : K) * s) - (2 : K)) * (((9 : K) * s) - (2 : K)))), (((-(17496 : K) * (v₁ : K) * c₂ * s * s - (3888 : K) * (v₁ : K) * c₂ * s + (1728 : K) * (v₁ : K) * c₂ + (18144 : K) * (v₂ : K) * c₂ * s - (4032 : K) * (v₂ : K) * c₂ - (17496 : K) * c₂ * s * s + (6480 : K) * c₂ * s + (1728 : K) * c₂)) / (((v₁ : K) - (v₂ : K)) * ((v₁ : K) - (v₂ : K)) * s * c₁ * c₁ * c₁ * c₁ * (((9 : K) * s) - (2 : K)) * (((9 : K) * s) - (2 : K)) * (((9 : K) * s) - (2 : K))))]⟩,
       ⟨2, 0, [(((-(72 : K))) / (((v₁ : K) - (v₂ : K)) * s * c₂ * c₂ * (((9 : K) * s) - (2 : K)))), (((-(486 : K) * (v₁ : K) * c₁ * s * s - (1728 : K) * (v₁ : K) * c₁ * s + (408 : K) * (v₁ : K) * c₁ + (756 : K) * (v₂ : K) * c₁ * s - (168 : K) * (v₂ : K) * c₁ - (486 : K) * c₁ * s * s - (1296 : K) * c₁ * s + (408 : K) * c₁)) / (((v₁ : K) - (v₂ : K)) * s * c₂ * c₂ * (((9 : K) * s) - (2 : K)) * (((9 : K) * s) - (2 : K))))]⟩,
       ⟨2, 1, [(((-(12 : K))) / (((v₁ : K) - (v₂ : K)) * c₂ * (((9 : K) * s) - (2 : K)))), (((-(81 : K) * (v₁ : K) * c₁ * s * s - (288 : K) * (v₁ : K) * c₁ * s + (68 : K) * (v₁ : K) * c₁ + (126 : K) * (v₂ : K) * c₁ * s - (28 : K) * (v₂ : K) * c₁ - (81 : K) * c₁ * s * s - (216 : K) * c₁ * s + (68 : K) * c₁)) / (((v₁ : K) - (v₂ : K)) * c₂ * (((9 : K) * s) - (2 : K)) * (((9 : K) * s) - (2 : K))))]⟩,
       ⟨2, 2, [(((24 : K)) / (((v₁ : K) - (v₂ : K)) * c₁ * (((9 : K) * s) - (2 : K)))), ((((324 : K) * (v₁ : K) * s * s + (540 : K) * (v₁ : K) * s - (136 : K) * (v₁ : K) - (252 : K) * (v₂ : K) * s + (56 : K) * (v₂ : K) + (324 : K) * s * s + (396 : K) * s - (136 : K))) / (((v₁ : K) - (v₂ : K)) * (((9 : K) * s) - (2 : K)) * (((9 : K) * s) - (2 : K))))]⟩,
       ⟨2, 1, [(((-(24 : K))) / (((v₁ : K) - (v₂ : K)) * c₁ * s * (((9 : K) * s) - (2 : K)))), (((-(162 : K) * (v₁ : K) * s * s - (576 : K) * (v₁ : K) * s + (136 : K) * (v₁ : K) + (252 : K) * (v₂ : K) * s - (56 : K) * (v₂ : K) - (378 : K) * s * s - (384 : K) * s + (136 : K))) / (((v₁ : K) - (v₂ : K)) * s * (((9 : K) * s) - (2 : K)) * (((9 : K) * s) - (2 : K))))]⟩,
       ⟨2, 0, [(((-(864 : K))) / (((v₁ : K) - (v₂ : K)) * ((v₁ : K) - (v₂ : K)) * c₂ * s * c₁ * c₁ * c₁ * (((9 : K) * s) - (2 : K)) * (((9 : K) * s) - (2 : K)))), (((-(17496 : K) * (v₁ : K) * s * s - (22032 : K) * (v₁ : K) * s + (5760 : K) * (v₁ : K) + (18144 : K) * (v₂ : K) * s - (4032 : K) * (v₂ : K) - (17496 : K) * s * s - (11664 : K) * s + (5760 : K))) / (((v₁ : K) - (v₂ : K)) * ((v₁ : K) - (v₂ : K)) * c₂ * s * c₁ * c₁ * (((9 : K) * s) - (2 : K)) * (((9 : K) * s) - (2 : K)) * (((9 : K) * s) - (2 : K))))]⟩,
       ⟨2, 0, [(((-(12 : K) * c₂)) / (((v₁ : K) - (v₂ : K)) * c₁ * c₁ * (((9 : K) * s) - (2 : K)))), (((-(81 : K) * (v₁ : K) * c₂ * s * s - (36 : K) * (v₁ : K) * c₂ * s + (12 : K) * (v₁ : K) * c₂ + (126 : K) * (v₂ : K) * c₂ * s - (28 : K) * (v₂ : K) * c₂ - (81 : K) * c₂ * s * s + (36 : K) * c₂ * s + (12 : K) * c₂)) / (((v₁ : K) - (v₂ : K)) * c₁ * (((9 : K) * s) - (2 : K)) * (((9 : K) * s) - (2 : K))))]⟩,
       ⟨2, -1, [(((-(72 : K))) / (((v₁ : K) - (v₂ : K)) * s * c₁ * c₁ * (((9 : K) * s) - (2 : K)))), (((-(486 : K) * (v₁ : K) * s * s - (216 : K) * (v₁ : K) * s + (72 : K) * (v₁ : K) + (756 : K) * (v₂ : K) * s - (168 : K) * (v₂ : K) - (486 : K) * s * s + (216 : K) * s + (72 : K))) / (((v₁ : K) - (v₂ : K)) * c₁ * s * (((9 : K) * s) - (2 : K)) * (((9 : K) * s) - (2 : K))))]⟩,
       ⟨2, 1, [(((-(9 : K) * (v₁ : K) * c₁ * c₁ * c₂ * s + (2 : K) * (v₁ : K) * c₁ * c₁ * c₂ + (9 : K) * (v₂ : K) * c₁ * c₁ * c₂ * s - (2 : K) * (v₂ : K) * c₁ * c₁ * c₂)) / ((36 : K))), ((((81 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₂ * s * s + (9 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₂ * s - (6 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₂ - (81 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂ * s * s - (72 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂ * s + (20 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂ + (27 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₂ * s * s - (15 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₂ * s - (6 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₂ + (63 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂ * s - (14 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂ - (27 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂ * s * s + (15 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂ * s + (6 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂)) / ((216 : K)))]⟩,
       ⟨2, 3, [(((-(9 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * s * s + (2 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * s + (9 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s * s - (2 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s)) / ((36 : K) * c₂)), ((((81 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s - (216 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s + (44 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s - (81 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s + (90 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (16 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s + (81 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s - (288 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s + (44 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s + (126 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (28 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s - (81 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s + (288 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (44 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s)) / ((432 : K) * c₂))]⟩,
       ⟨2, 0, [(1 : K), (((-(7 : K) * c₁ * s)) / ((4 : K)))]⟩,
       ⟨2, 0, [(1 : K), ((((2 : K) * c₁ * s - c₁)) / ((2 : K)))]⟩,
       ⟨2, 0, [(1 : K), (((-(3 : K) * c₁ * s - (2 : K) * c₁)) / ((3 : K)))]⟩,
       ⟨2, 0, [c₁, (((-(7 : K) * (v₁ : K) * c₁ * c₁ * s)) / ((4 : K)))]⟩,
       ⟨1, 0, [c₂]⟩,
       ⟨1, 0, [(1 : K)]⟩,
       ⟨1, 0, [c₁]⟩,
       ⟨1, 0, [c₂]⟩,
       ⟨2, 0, [(1 : K)]⟩,
       ⟨1, 0, [c₁]⟩,
       ⟨1, 0, [c₂]⟩,
       ⟨2, 0, [(1 : K)]⟩,
       ⟨2, -1, [(((72 : K)) / (((v₁ : K) - (v₂ : K)) * s * c₁ * c₁ * (((9 : K) * s) - (2 : K)))), (((-(162 : K) * (v₁ : K) * s * s + (360 : K) * (v₁ : K) * s - (72 : K) * (v₁ : K) - (756 : K) * (v₂ : K) * s + (168 : K) * (v₂ : K) - (162 : K) * s * s - (72 : K) * s - (72 : K))) / (((v₁ : K) - (v₂ : K)) * c₁ * s * (((9 : K) * s) - (2 : K)) * (((9 : K) * s) - (2 : K))))]⟩,
       ⟨1, -1, [((((72 : K) * c₂)) / (((v₁ : K) - (v₂ : K)) * s * c₁ * c₁ * c₁ * (((9 : K) * s) - (2 : K))))]⟩,
       ⟨1, -2, [((((5184 : K) * c₂)) / (((v₁ : K) - (v₂ : K)) * ((v₁ : K) - (v₂ : K)) * s * s * c₁ * c₁ * c₁ * c₁ * c₁ * (((9 : K) * s) - (2 : K)) * (((9 : K) * s) - (2 : K))))]⟩,
       ⟨1, -1, [(((-(36 : K))) / (((v₁ : K) - (v₂ : K)) * c₁ * c₂ * (((9 : K) * s) - (2 : K))))]⟩,
       ⟨2, 0, [(1 : K)]⟩,
       ⟨2, 1, [(((c₁ * c₁)) / (c₂ * c₂)), ((((7 : K) * (v₁ : K) * c₁ * c₁ * c₁ + (7 : K) * c₁ * c₁ * c₁)) / ((3 : K) * c₂ * c₂))]⟩,
       ⟨1, -1, [(((-(36 : K))) / (((v₁ : K) - (v₂ : K)) * s * c₂ * c₂ * (((9 : K) * s) - (2 : K))))]⟩,
       ⟨2, 1, [(((c₁ * c₁)) / (c₂ * c₂)), ((((7 : K) * (v₁ : K) * c₁ * c₁ * c₁ + (7 : K) * c₁ * c₁ * c₁)) / ((3 : K) * c₂ * c₂))]⟩,
       ⟨1, 0, [(((-(36 : K) * c₁)) / (((v₁ : K) - (v₂ : K)) * c₂ * c₂ * c₂ * (((9 : K) * s) - (2 : K))))]⟩,
       ⟨1, -1, [(((2592 : K)) / (((v₁ : K) - (v₂ : K)) * ((v₁ : K) - (v₂ : K)) * c₁ * s * c₂ * c₂ * c₂ * (((9 : K) * s) - (2 : K)) * (((9 : K) * s) - (2 : K))))]⟩,
       ⟨1, -1, [(((2592 : K)) / (((v₁ : K) - (v₂ : K)) * ((v₁ : K) - (v₂ : K)) * c₁ * s * c₂ * c₂ * c₂ * (((9 : K) * s) - (2 : K)) * (((9 : K) * s) - (2 : K))))]⟩,
       ⟨1, -1, [(((2592 : K)) / (((v₁ : K) - (v₂ : K)) * ((v₁ : K) - (v₂ : K)) * c₁ * s * c₂ * c₂ * c₂ * (((9 : K) * s) - (2 : K)) * (((9 : K) * s) - (2 : K))))]⟩,
       ⟨1, 1, [(((-(72 : K) * (v₁ : K) * c₁ - (72 : K) * c₁)) / (((v₁ : K) - (v₂ : K)) * c₂ * c₂ * (((9 : K) * s) - (2 : K))))]⟩,
       ⟨1, 1, [(((-(72 : K) * (v₁ : K) * c₁ - (72 : K) * c₁)) / (((v₁ : K) - (v₂ : K)) * c₂ * c₂ * (((9 : K) * s) - (2 : K))))]⟩,
       ⟨1, 0, [(-(1 : K))]⟩,
       ⟨1, 0, [(-(1 : K))]⟩,
       ⟨1, 2, [((((9 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₂ * s * s - (2 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₂ * s - (9 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₂ * s * s + (2 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₂ * s + (9 : K) * (v₁ : K) * c₁ * c₁ * c₂ * s * s - (2 : K) * (v₁ : K) * c₁ * c₁ * c₂ * s - (9 : K) * (v₂ : K) * c₁ * c₁ * c₂ * s * s + (2 : K) * (v₂ : K) * c₁ * c₁ * c₂ * s)) / ((36 : K)))]⟩,
       ⟨1, 0, [(-(1 : K))]⟩,
       ⟨1, 0, [(-(1 : K))]⟩,
       ⟨1, -2, [(((36 : K)) / (((v₁ : K) - (v₂ : K)) * ((v₁ : K) + (1 : K)) * c₂ * s * c₁ * c₁ * (((9 : K) * s) - (2 : K))))]⟩,
       ⟨⟨1, 0, [(((-(12 : K) * c₂)) / (((v₁ : K) - (v₂ : K)) * c₁ * c₁ * c₁ * (((9 : K) * s) - (2 : K))))]⟩, ⟨1, 0, [((((12 : K) * c₂)) / (((v₁ : K) - (v₂ : K)) * c₁ * c₁ * (((9 : K) * s) - (2 : K))))]⟩, ⟨1, -1, [(((-(72 : K))) / (((v₁ : K) - (v₂ : K)) * s * c₁ * c₁ * c₁ * (((9 : K) * s) - (2 : K))))]⟩, ⟨1, -1, [(((72 : K)) / (((v₁ : K) - (v₂ : K)) * s * c₁ * c₁ * (((9 : K) * s) - (2 : K))))]⟩⟩,
       ⟨⟨1, 0, [(-(1 : K))]⟩, ⟨1, -1, [(((1 : K)) / (s * ((v₁ : K) + (1 : K))))]⟩, ⟨1, -1, [(((-(36 : K))) / (((v₁ : K) - (v₂ : K)) * c₂ * c₁ * c₁ * (((9 : K) * s) - (2 : K))))]⟩, ⟨1, -2, [(((36 : K)) / (((v₁ : K) - (v₂ : K)) * ((v₁ : K) + (1 : K)) * c₂ * s * c₁ * c₁ * (((9 : K) * s) - (2 : K))))]⟩⟩,
       ⟨⟨1, 0, [(-(1 : K))]⟩, ⟨1, 3, [((((9 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * s * s - (2 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * s - (9 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s * s + (2 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s)) / ((36 : K) * c₂))]⟩, ⟨1, 0, [(-(v₁ : K) - (1 : K))]⟩, ⟨1, 3, [((((9 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * s * s - (2 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * s - (9 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s * s + (2 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s + (9 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * s * s - (2 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * s - (9 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s * s + (2 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s)) / ((36 : K) * c₂))]⟩⟩⟩ := by
  dsimp (config := { zeta := true, beta := true, iota := true, proj := true }) only [B1StepStgCond]
  try generalize h__d4 : (((9 : K) * s * (v₁ : K)) - (s * (v₂ : K)) + ((8 : K) * s) - ((2 : K) * (v₁ : K)) - (2 : K)) = d__4 at *
  try generalize h__d5 : ((s * (v₁ : K)) - (s * (v₂ : K)) - ((2 : K) * (v₁ : K)) - (2 : K)) = d__5 at *
  try generalize h__d3 : (((9 : K) * s) - (2 : K)) = d__3 at *
  try generalize h__d2 : ((v₁ : K) - (v₂ : K)) = d__2 at *
  try generalize h__d1 : ((v₁ : K) + (1 : K)) = d__1 at *
  refine ⟨⟨by omega, by omega, by omega, by omega, by omega, by omega,
      by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
      by omega, by omega, by omega, by omega⟩,
     ⟨by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero ((by norm_num : (72 : K) ≠ 0)) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hv_nz2) hs) hc1) hc1) hc1) hs_nz1))⟩, by b1_jp,
      (by b1_om), by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero ((by norm_num : (-36 : K) ≠ 0)) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hv_nz2) hc2) hs) hc1) hc1) hs_nz1))⟩, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero ((by norm_num : (-24 : K) ≠ 0)) (mul_ne_zero (mul_ne_zero (mul_ne_zero (hv_nz2) hc1) hs) hs_nz1))⟩, by b1_jp,
      (by b1_om), by b1_jp⟩,
     ⟨⟨by b1_om, by b1_nz_goal (div_ne_zero ((by norm_num : (-864 : K) ≠ 0)) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hv_nz2) hv_nz2) hc2) hs) hc1) hc1) hc1) hs_nz1) hs_nz1)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero ((by norm_num : (-864 : K) ≠ 0)) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hv_nz2) hv_nz2) hc2) hs) hc1) hc1) hc1) hs_nz1) hs_nz1)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero ((by norm_num : (-864 : K) ≠ 0)) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hv_nz2) hv_nz2) hc2) hs) hc1) hc1) hc1) hs_nz1) hs_nz1)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero ((by norm_num : (-864 : K) ≠ 0)) hc2) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hv_nz2) hv_nz2) hs) hc1) hc1) hc1) hc1) hc1) hs_nz1) hs_nz1)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero ((by norm_num : (-864 : K) ≠ 0)) hc2) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hv_nz2) hv_nz2) hs) hc1) hc1) hc1) hc1) hc1) hs_nz1) hs_nz1)), by b1_om, by b1_om, by b1_eq⟩,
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
      ⟨by b1_om, by b1_om, by b1_om, by b1_zto, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-72 : K) ≠ 0)) hc1) hv_nz1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (hv_nz2) hc2) hc2) hs_nz1))⟩, by b1_jp,
      (by b1_om), by b1_jp⟩,
     ⟨⟨by b1_om, by b1_nz_goal (div_ne_zero ((by norm_num : (-2592 : K) ≠ 0)) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hv_nz2) hv_nz2) hc1) hs) hc2) hc2) hc2) hs_nz1) hs_nz1)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero ((by norm_num : (-2592 : K) ≠ 0)) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hv_nz2) hv_nz2) hc1) hs) hc2) hc2) hc2) hs_nz1) hs_nz1)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero ((by norm_num : (-2592 : K) ≠ 0)) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hv_nz2) hv_nz2) hc1) hs) hc2) hc2) hc2) hs_nz1) hs_nz1)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (by norm_num : (-1 : K) ≠ 0), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (by norm_num : (-1 : K) ≠ 0), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hv_nz2) hv_nz1) hc2) hs) hc1) hc1) hs_nz1) ((by norm_num : (36 : K) ≠ 0))), by b1_om, by b1_om, by b1_eq⟩,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp⟩⟩

set_option maxHeartbeats 6000000 in
theorem classB1_cHD2_lt1_norm {K : Type u} [Field K] [CharZero K]
    {F₀ F₁ F₂ F₃ : RatFunc K} {v₁ v₂ v₃ : ℤ} {c₁ c₂ : K}
    (hc1 : c₁ ≠ 0) (hc2 : c₂ ≠ 0)
    (hF₀ : HasOrdVal F₀ 0 1) (hF₁ : HasOrdVal F₁ v₁ c₁)
    (hF₂ : HasOrdVal F₂ v₂ c₂) (hF₃ : HasOrdVal F₃ v₃ 1)
    (hv1 : v₁ ≤ -2) (hv2 : 0 ≤ v₂) (hv3 : v₃ = 0) (hcmp : 0 < v₁ + v₂ + 2) :
    B1NormGoal F₀ F₁ F₂ F₃ := by
  rw [hv3] at hF₃
  have hv_nz1 : ((v₁ : K) + (1 : K)) ≠ 0 := by
    have heq : ((v₁ : K) + (1 : K)) = (((v₁ + (1 : ℤ)) : ℤ) : K) := by push_cast; ring
    rw [heq]; exact Int.cast_ne_zero.mpr (by omega)
  have hv_nz2 : ((v₁ : K) - (v₂ : K)) ≠ 0 := by
    have heq : ((v₁ : K) - (v₂ : K)) = (((v₁ - v₂) : ℤ) : K) := by push_cast; ring
    rw [heq]; exact Int.cast_ne_zero.mpr (by omega)
  let sP0 : Polynomial K := polyOfList [(-2 : K), (9 : K)]
  let sP1 : Polynomial K := polyOfList [(-((2 : K) * (v₁ : K)) - (2 : K)), (((9 : K) * (v₁ : K)) - (v₂ : K) + (8 : K))]
  let sP2 : Polynomial K := polyOfList [(-((2 : K) * (v₁ : K)) - (2 : K)), ((v₁ : K) - (v₂ : K))]
  obtain ⟨s, hs, hs_all⟩ := exists_ne_zero_eval_ne_zero [sP0, sP1, sP2] (by
    intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl
    · exact poly_ne_zero_of_coeff 0 (by rw [polyOfList_coeff]; dsimp [listCoeff, List.getD]; exact (by norm_num : (-2 : K) ≠ 0))
    · exact poly_ne_zero_of_coeff 0 (by rw [polyOfList_coeff]; dsimp [listCoeff, List.getD]; exact (by have h_fac : (-((2 : K) * (v₁ : K)) - (2 : K)) = (-2 : K) * ((v₁ : K) + (1 : K)) := (by ring); rw [h_fac]; exact mul_ne_zero ((by norm_num : (-2 : K) ≠ 0)) hv_nz1 : (-((2 : K) * (v₁ : K)) - (2 : K)) ≠ 0))
    · exact poly_ne_zero_of_coeff 0 (by rw [polyOfList_coeff]; dsimp [listCoeff, List.getD]; exact (by have h_fac : (-((2 : K) * (v₁ : K)) - (2 : K)) = (-2 : K) * ((v₁ : K) + (1 : K)) := (by ring); rw [h_fac]; exact mul_ne_zero ((by norm_num : (-2 : K) ≠ 0)) hv_nz1 : (-((2 : K) * (v₁ : K)) - (2 : K)) ≠ 0))
  )
  have hs_nz1 : (((9 : K) * s) - (2 : K)) ≠ 0 := by
    have hev := hs_all sP0 (by simp)
    convert hev using 1; simp only [sP0, polyOfList, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_zero]; ring
  have hs_nz2 : (((9 : K) * s * (v₁ : K)) - (s * (v₂ : K)) + ((8 : K) * s) - ((2 : K) * (v₁ : K)) - (2 : K)) ≠ 0 := by
    have hev := hs_all sP1 (by simp)
    convert hev using 1; simp only [sP1, polyOfList, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_zero]; ring
  have hs_nz3 : ((s * (v₁ : K)) - (s * (v₂ : K)) - ((2 : K) * (v₁ : K)) - (2 : K)) ≠ 0 := by
    have hev := hs_all sP2 (by simp)
    convert hev using 1; simp only [sP2, polyOfList, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_zero]; ring
  have hcM0 := cHD2_lt1_M0_cond v₁ v₂ v₃ hc1 hc2 hs hv1 hv2 hv3 hcmp hv_nz1 hv_nz2 hs_nz1 hs_nz2 hs_nz3
  have hM0 := mkB1CurveBlockD_xtK hF₀ hF₁ hF₂ hF₃ 5 (by b1_om) (-v₂) (-v₁ - 1) 1 (by b1_om) 0 1
    (C_k := (((1 : K)) / (c₂))) (A_k := s) (div_ne_zero ((by norm_num : (1 : K) ≠ 0)) (hc2)) hs (.XE (.TE 0)) (.XL) hcM0.1 hcM0.2.1
    (v₁ - v₂) 0 _ _ (by b1_om) (by b1_om) hcM0.2.2.1 hcM0.2.2.2
  have hcM1 := cHD2_lt1_M1_cond v₁ v₂ v₃ hc1 hc2 hs hv1 hv2 hv3 hcmp hv_nz1 hv_nz2 hs_nz1 hs_nz2 hs_nz3
  have hM1 := mkB1CurveBlockD_xtK hF₀ hF₁ hF₂ hF₃ 5 (by b1_om) (-v₂) (-v₁ - 1) 1 (by b1_om) 0 1
    (C_k := (((2 : K)) / (c₂))) (A_k := (1 : K)) (div_ne_zero ((by norm_num : (2 : K) ≠ 0)) (hc2)) (by norm_num : (1 : K) ≠ 0) (.XE (.TE 0)) (.XL) hcM1.1 hcM1.2.1
    (v₁ - v₂) 0 _ _ (by b1_om) (by b1_om) hcM1.2.2.1 hcM1.2.2.2
  have hcM2 := cHD2_lt1_M2_cond v₁ v₂ v₃ hc1 hc2 hs hv1 hv2 hv3 hcmp hv_nz1 hv_nz2 hs_nz1 hs_nz2 hs_nz3
  have hM2 := mkB1CurveBlockD_xtK hF₀ hF₁ hF₂ hF₃ 5 (by b1_om) (-v₂) (-v₁ - 1) 1 (by b1_om) 0 1
    (C_k := (((1 : K)) / (c₂))) (A_k := (2 : K)) (div_ne_zero ((by norm_num : (1 : K) ≠ 0)) (hc2)) (by norm_num : (2 : K) ≠ 0) (.XE (.TE 0)) (.XL) hcM2.1 hcM2.2.1
    (v₁ - v₂) 0 _ _ (by b1_om) (by b1_om) hcM2.2.2.1 hcM2.2.2.2
  have hcM3 := cHD2_lt1_M3_cond v₁ v₂ v₃ hc1 hc2 hs hv1 hv2 hv3 hcmp hv_nz1 hv_nz2 hs_nz1 hs_nz2 hs_nz3
  have hM3 := mkB1CurveBlockD_xtK hF₀ hF₁ hF₂ hF₃ 5 (by b1_om) (-v₂) (-v₁ - 1) 1 (by b1_om) 0 1
    (C_k := (((3 : K)) / (c₂))) (A_k := (1 : K)) (div_ne_zero ((by norm_num : (3 : K) ≠ 0)) (hc2)) (by norm_num : (1 : K) ≠ 0) (.XE (.TE 0)) (.XL) hcM3.1 hcM3.2.1
    (v₁ - v₂) 0 _ _ (by b1_om) (by b1_om) hcM3.2.2.1 hcM3.2.2.2
  have hcM4 := cHD2_lt1_M4_cond v₁ v₂ v₃ hc1 hc2 hs hv1 hv2 hv3 hcmp hv_nz1 hv_nz2 hs_nz1 hs_nz2 hs_nz3
  have hM4 := mkB1CurveBlockD_xtK hF₀ hF₁ hF₂ hF₃ 5 (by b1_om) (-v₂) (-v₁ - 1) 1 (by b1_om) 0 1
    (C_k := (((1 : K)) / (c₂))) (A_k := (3 : K)) (div_ne_zero ((by norm_num : (1 : K) ≠ 0)) (hc2)) (by norm_num : (3 : K) ≠ 0) (.XE (.TE 0)) (.XL) hcM4.1 hcM4.2.1
    (v₁ - v₂) 0 _ _ (by b1_om) (by b1_om) hcM4.2.2.1 hcM4.2.2.2
  have hcM5 := cHD2_lt1_M5_cond v₁ v₂ v₃ hc1 hc2 hs hv1 hv2 hv3 hcmp hv_nz1 hv_nz2 hs_nz1 hs_nz2 hs_nz3
  have hM5 := mkB1CurveBlockD_xtK hF₀ hF₁ hF₂ hF₃ 5 (by b1_om) (-v₂) (-v₁ - 1) 1 (by b1_om) 0 1
    (C_k := (((2 : K)) / (c₂))) (A_k := (3 : K)) (div_ne_zero ((by norm_num : (2 : K) ≠ 0)) (hc2)) (by norm_num : (3 : K) ≠ 0) (.XE (.TE 0)) (.XL) hcM5.1 hcM5.2.1
    (v₁ - v₂) 0 _ _ (by b1_om) (by b1_om) hcM5.2.2.1 hcM5.2.2.2
  have hL0 := b1_step_ord_xt_staged hF₀ hF₁ hF₂ hF₃ hM0.2.2 hM1.2.2 hM2.2.2 _ _ _ _ _ (cHD2_lt1_L0_cond v₁ v₂ v₃ hc1 hc2 hs hv1 hv2 hv3 hcmp hv_nz1 hv_nz2 hs_nz1 hs_nz2 hs_nz3)
  have hL1 := b1_step_ord_xt_staged hF₀ hF₁ hF₂ hF₃ hL0.2.1 hM3.2.2 hM4.2.2 _ _ _ _ _ (cHD2_lt1_L1_cond v₁ v₂ v₃ hc1 hc2 hs hv1 hv2 hv3 hcmp hv_nz1 hv_nz2 hs_nz1 hs_nz2 hs_nz3)
  have hL2 := b1_step_ord_xt_staged hF₀ hF₁ hF₂ hF₃ hL0.2.2.1 hL1.2.2.1 hM5.2.2 _ _ _ _ _ (cHD2_lt1_L2_cond v₁ v₂ v₃ hc1 hc2 hs hv1 hv2 hv3 hcmp hv_nz1 hv_nz2 hs_nz1 hs_nz2 hs_nz3)
  have hL3 := b1_step_ord_xt_staged hF₀ hF₁ hF₂ hF₃ hL0.2.2.2 hL1.2.2.2 hL2.2.2.2 _ _ _ _ _ (cHD2_lt1_L3_cond v₁ v₂ v₃ hc1 hc2 hs hv1 hv2 hv3 hcmp hv_nz1 hv_nz2 hs_nz1 hs_nz2 hs_nz3)
  have hR0 := b1_step_ord_xt_staged hF₀ hF₁ hF₂ hF₃ hM2.2.2 hM4.2.2 hM5.2.2 _ _ _ _ _ (cHD2_lt1_R0_cond v₁ v₂ v₃ hc1 hc2 hs hv1 hv2 hv3 hcmp hv_nz1 hv_nz2 hs_nz1 hs_nz2 hs_nz3)
  have hR1 := b1_step_ord_xt_staged hF₀ hF₁ hF₂ hF₃ hM1.2.2 hM3.2.2 hR0.2.2.2 _ _ _ _ _ (cHD2_lt1_R1_cond v₁ v₂ v₃ hc1 hc2 hs hv1 hv2 hv3 hcmp hv_nz1 hv_nz2 hs_nz1 hs_nz2 hs_nz3)
  have hR2 := b1_step_ord_xt_staged hF₀ hF₁ hF₂ hF₃ hM0.2.2 hR1.2.2.1 hR0.2.2.1 _ _ _ _ _ (cHD2_lt1_R2_cond v₁ v₂ v₃ hc1 hc2 hs hv1 hv2 hv3 hcmp hv_nz1 hv_nz2 hs_nz1 hs_nz2 hs_nz3)
  have hR3 := b1_step_ord_xt_staged hF₀ hF₁ hF₂ hF₃ hR2.2.1 hR1.2.1 hR0.2.1 _ _ _ _ _ (cHD2_lt1_R3_cond v₁ v₂ v₃ hc1 hc2 hs hv1 hv2 hv3 hcmp hv_nz1 hv_nz2 hs_nz1 hs_nz2 hs_nz3)
  refine finish_xt_chamber ⟨hM0.1, hM0.2.1⟩ ⟨hM1.1, hM1.2.1⟩ ⟨hM2.1, hM2.2.1⟩
    ⟨hM3.1, hM3.2.1⟩ ⟨hM4.1, hM4.2.1⟩ ⟨hM5.1, hM5.2.1⟩
    hL0.1 hL1.1 hL2.1 hL3.1 hR0.1 hR1.1 hR2.1 hR3.1 1 1 0 ?_
  simp only [leftPath, rightPath, step₁₂₃, step₁₂₄, step₁₃₄, step₂₃₄, onTriple, readTriple,
    Function.update_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Fin.isValue, Fin.reduceEq, ↓reduceIte]
  exact pgl2_of_ord_neK hL2.2.1 hR3.2.2.1 1 0 (by dsimp; omega)

set_option linter.unusedVariables false in
private theorem cHD2_eq1_M0_cond {K : Type u} [Field K] [CharZero K]
    (v₁ v₂ v₃ : ℤ) {c₁ c₂ s : K}
    (hc1 : c₁ ≠ 0) (hc2 : c₂ ≠ 0) (hs : s ≠ 0)
    (hv1 : v₁ = -v₂ - 2)
    (hv2 : 0 ≤ v₂)
    (hv3 : v₃ = 0)
    (hv_nz1 : ((v₂ : K) + (1 : K)) ≠ 0)
    (hs_nz1 : (((3 : K) * c₁ * c₂ * s * ((v₂ : K) * (v₂ : K))) + ((6 : K) * c₁ * c₂ * s * (v₂ : K)) + ((3 : K) * c₁ * c₂ * s) + (2 : K)) ≠ 0)
    (hs_nz2 : (((9 : K) * s) - (2 : K)) ≠ 0)
    (hs_nz3 : ((c₁ * c₂ * s * ((v₂ : K) * (v₂ : K))) + ((2 : K) * c₁ * c₂ * s * (v₂ : K)) + (c₁ * c₂ * s) + (1 : K)) ≠ 0)
    (hs_nz4 : ((c₁ * c₂ * s * ((v₂ : K) * (v₂ : K))) + ((2 : K) * c₁ * c₂ * s * (v₂ : K)) + (c₁ * c₂ * s) - (1 : K)) ≠ 0) :
    XTCondQ (.XE (.TE 0)) 0 ((v₂) * 1 + (-v₂)) ⟨5, 0, [1]⟩ ⟨5, 0, [c₂ * ((((1 : K)) / (c₂)))]⟩ ∧
    XTCondQ (.XL) (match (.XE (.TE 0) : XTMode) with | .XL => 0 | .XR => (v₂) * 1 + (-v₂) | .XE _ => 0) ((0) * 1 + (-v₁ - 1))
      (xtAddJ (.XE (.TE 0)) ⟨5, 0, [1]⟩ ⟨5, 0, [c₂ * ((((1 : K)) / (c₂)))]⟩) ⟨5, 1, [s]⟩ ∧
    JPDivOK ⟨5, 0, [-((c₁) * ((((1 : K)) / (c₂))))]⟩ (xtAddJ (.XL) (xtAddJ (.XE (.TE 0)) ⟨5, 0, [1]⟩ ⟨5, 0, [c₂ * ((((1 : K)) / (c₂)))]⟩) ⟨5, 1, [s]⟩) ⟨4, 0, [(((-c₁)) / ((2 : K) * c₂))]⟩ ∧
    JPDivOK (jpMul ⟨5, 1, [s]⟩ ⟨4, 0, [(((-c₁)) / ((2 : K) * c₂))]⟩) ⟨5, 0, [(((1 : K)) / (c₂))]⟩ ⟨3, 1, [(((-c₁ * s)) / ((2 : K)))]⟩ := by
  try generalize h__d2 : (((3 : K) * c₁ * c₂ * s * ((v₂ : K) * (v₂ : K))) + ((6 : K) * c₁ * c₂ * s * (v₂ : K)) + ((3 : K) * c₁ * c₂ * s) + (2 : K)) = d__2 at *
  try generalize h__d4 : ((c₁ * c₂ * s * ((v₂ : K) * (v₂ : K))) + ((2 : K) * c₁ * c₂ * s * (v₂ : K)) + (c₁ * c₂ * s) + (1 : K)) = d__4 at *
  try generalize h__d5 : ((c₁ * c₂ * s * ((v₂ : K) * (v₂ : K))) + ((2 : K) * c₁ * c₂ * s * (v₂ : K)) + (c₁ * c₂ * s) - (1 : K)) = d__5 at *
  try generalize h__d3 : (((9 : K) * s) - (2 : K)) = d__3 at *
  try generalize h__d1 : ((v₂ : K) + (1 : K)) = d__1 at *
  refine ⟨⟨by b1_om, by b1_om, by b1_om, by b1_zto, by b1_nz_goal (by norm_num : (2 : K) ≠ 0)⟩, (by b1_om),
    ⟨by b1_om, by b1_nz_goal (by norm_num : (2 : K) ≠ 0), by b1_om, by b1_om, by b1_eq⟩,
    ⟨by b1_om, by b1_nz_goal (div_ne_zero ((by norm_num : (1 : K) ≠ 0)) (hc2)), by b1_om, by b1_om, by b1_eq⟩⟩

set_option linter.unusedVariables false in
private theorem cHD2_eq1_M1_cond {K : Type u} [Field K] [CharZero K]
    (v₁ v₂ v₃ : ℤ) {c₁ c₂ s : K}
    (hc1 : c₁ ≠ 0) (hc2 : c₂ ≠ 0) (hs : s ≠ 0)
    (hv1 : v₁ = -v₂ - 2)
    (hv2 : 0 ≤ v₂)
    (hv3 : v₃ = 0)
    (hv_nz1 : ((v₂ : K) + (1 : K)) ≠ 0)
    (hs_nz1 : (((3 : K) * c₁ * c₂ * s * ((v₂ : K) * (v₂ : K))) + ((6 : K) * c₁ * c₂ * s * (v₂ : K)) + ((3 : K) * c₁ * c₂ * s) + (2 : K)) ≠ 0)
    (hs_nz2 : (((9 : K) * s) - (2 : K)) ≠ 0)
    (hs_nz3 : ((c₁ * c₂ * s * ((v₂ : K) * (v₂ : K))) + ((2 : K) * c₁ * c₂ * s * (v₂ : K)) + (c₁ * c₂ * s) + (1 : K)) ≠ 0)
    (hs_nz4 : ((c₁ * c₂ * s * ((v₂ : K) * (v₂ : K))) + ((2 : K) * c₁ * c₂ * s * (v₂ : K)) + (c₁ * c₂ * s) - (1 : K)) ≠ 0) :
    XTCondQ (.XE (.TE 0)) 0 ((v₂) * 1 + (-v₂)) ⟨5, 0, [1]⟩ ⟨5, 0, [c₂ * ((((2 : K)) / (c₂)))]⟩ ∧
    XTCondQ (.XL) (match (.XE (.TE 0) : XTMode) with | .XL => 0 | .XR => (v₂) * 1 + (-v₂) | .XE _ => 0) ((0) * 1 + (-v₁ - 1))
      (xtAddJ (.XE (.TE 0)) ⟨5, 0, [1]⟩ ⟨5, 0, [c₂ * ((((2 : K)) / (c₂)))]⟩) ⟨5, 1, [(1 : K)]⟩ ∧
    JPDivOK ⟨5, 0, [-((c₁) * ((((2 : K)) / (c₂))))]⟩ (xtAddJ (.XL) (xtAddJ (.XE (.TE 0)) ⟨5, 0, [1]⟩ ⟨5, 0, [c₂ * ((((2 : K)) / (c₂)))]⟩) ⟨5, 1, [(1 : K)]⟩) ⟨4, 0, [(((-(2 : K) * c₁)) / ((3 : K) * c₂))]⟩ ∧
    JPDivOK (jpMul ⟨5, 1, [(1 : K)]⟩ ⟨4, 0, [(((-(2 : K) * c₁)) / ((3 : K) * c₂))]⟩) ⟨5, 0, [(((2 : K)) / (c₂))]⟩ ⟨4, 1, [(((-c₁)) / ((3 : K)))]⟩ := by
  try generalize h__d2 : (((3 : K) * c₁ * c₂ * s * ((v₂ : K) * (v₂ : K))) + ((6 : K) * c₁ * c₂ * s * (v₂ : K)) + ((3 : K) * c₁ * c₂ * s) + (2 : K)) = d__2 at *
  try generalize h__d4 : ((c₁ * c₂ * s * ((v₂ : K) * (v₂ : K))) + ((2 : K) * c₁ * c₂ * s * (v₂ : K)) + (c₁ * c₂ * s) + (1 : K)) = d__4 at *
  try generalize h__d5 : ((c₁ * c₂ * s * ((v₂ : K) * (v₂ : K))) + ((2 : K) * c₁ * c₂ * s * (v₂ : K)) + (c₁ * c₂ * s) - (1 : K)) = d__5 at *
  try generalize h__d3 : (((9 : K) * s) - (2 : K)) = d__3 at *
  try generalize h__d1 : ((v₂ : K) + (1 : K)) = d__1 at *
  refine ⟨⟨by b1_om, by b1_om, by b1_om, by b1_zto, by b1_nz_goal (by norm_num : (3 : K) ≠ 0)⟩, (by b1_om),
    ⟨by b1_om, by b1_nz_goal (by norm_num : (3 : K) ≠ 0), by b1_om, by b1_om, by b1_eq⟩,
    ⟨by b1_om, by b1_nz_goal (div_ne_zero ((by norm_num : (2 : K) ≠ 0)) (hc2)), by b1_om, by b1_om, by b1_eq⟩⟩

set_option linter.unusedVariables false in
private theorem cHD2_eq1_M2_cond {K : Type u} [Field K] [CharZero K]
    (v₁ v₂ v₃ : ℤ) {c₁ c₂ s : K}
    (hc1 : c₁ ≠ 0) (hc2 : c₂ ≠ 0) (hs : s ≠ 0)
    (hv1 : v₁ = -v₂ - 2)
    (hv2 : 0 ≤ v₂)
    (hv3 : v₃ = 0)
    (hv_nz1 : ((v₂ : K) + (1 : K)) ≠ 0)
    (hs_nz1 : (((3 : K) * c₁ * c₂ * s * ((v₂ : K) * (v₂ : K))) + ((6 : K) * c₁ * c₂ * s * (v₂ : K)) + ((3 : K) * c₁ * c₂ * s) + (2 : K)) ≠ 0)
    (hs_nz2 : (((9 : K) * s) - (2 : K)) ≠ 0)
    (hs_nz3 : ((c₁ * c₂ * s * ((v₂ : K) * (v₂ : K))) + ((2 : K) * c₁ * c₂ * s * (v₂ : K)) + (c₁ * c₂ * s) + (1 : K)) ≠ 0)
    (hs_nz4 : ((c₁ * c₂ * s * ((v₂ : K) * (v₂ : K))) + ((2 : K) * c₁ * c₂ * s * (v₂ : K)) + (c₁ * c₂ * s) - (1 : K)) ≠ 0) :
    XTCondQ (.XE (.TE 0)) 0 ((v₂) * 1 + (-v₂)) ⟨5, 0, [1]⟩ ⟨5, 0, [c₂ * ((((1 : K)) / (c₂)))]⟩ ∧
    XTCondQ (.XL) (match (.XE (.TE 0) : XTMode) with | .XL => 0 | .XR => (v₂) * 1 + (-v₂) | .XE _ => 0) ((0) * 1 + (-v₁ - 1))
      (xtAddJ (.XE (.TE 0)) ⟨5, 0, [1]⟩ ⟨5, 0, [c₂ * ((((1 : K)) / (c₂)))]⟩) ⟨5, 1, [(2 : K)]⟩ ∧
    JPDivOK ⟨5, 0, [-((c₁) * ((((1 : K)) / (c₂))))]⟩ (xtAddJ (.XL) (xtAddJ (.XE (.TE 0)) ⟨5, 0, [1]⟩ ⟨5, 0, [c₂ * ((((1 : K)) / (c₂)))]⟩) ⟨5, 1, [(2 : K)]⟩) ⟨4, 0, [(((-c₁)) / ((2 : K) * c₂))]⟩ ∧
    JPDivOK (jpMul ⟨5, 1, [(2 : K)]⟩ ⟨4, 0, [(((-c₁)) / ((2 : K) * c₂))]⟩) ⟨5, 0, [(((1 : K)) / (c₂))]⟩ ⟨4, 1, [(-c₁)]⟩ := by
  try generalize h__d2 : (((3 : K) * c₁ * c₂ * s * ((v₂ : K) * (v₂ : K))) + ((6 : K) * c₁ * c₂ * s * (v₂ : K)) + ((3 : K) * c₁ * c₂ * s) + (2 : K)) = d__2 at *
  try generalize h__d4 : ((c₁ * c₂ * s * ((v₂ : K) * (v₂ : K))) + ((2 : K) * c₁ * c₂ * s * (v₂ : K)) + (c₁ * c₂ * s) + (1 : K)) = d__4 at *
  try generalize h__d5 : ((c₁ * c₂ * s * ((v₂ : K) * (v₂ : K))) + ((2 : K) * c₁ * c₂ * s * (v₂ : K)) + (c₁ * c₂ * s) - (1 : K)) = d__5 at *
  try generalize h__d3 : (((9 : K) * s) - (2 : K)) = d__3 at *
  try generalize h__d1 : ((v₂ : K) + (1 : K)) = d__1 at *
  refine ⟨⟨by b1_om, by b1_om, by b1_om, by b1_zto, by b1_nz_goal (by norm_num : (2 : K) ≠ 0)⟩, (by b1_om),
    ⟨by b1_om, by b1_nz_goal (by norm_num : (2 : K) ≠ 0), by b1_om, by b1_om, by b1_eq⟩,
    ⟨by b1_om, by b1_nz_goal (div_ne_zero ((by norm_num : (1 : K) ≠ 0)) (hc2)), by b1_om, by b1_om, by b1_eq⟩⟩

set_option linter.unusedVariables false in
private theorem cHD2_eq1_M3_cond {K : Type u} [Field K] [CharZero K]
    (v₁ v₂ v₃ : ℤ) {c₁ c₂ s : K}
    (hc1 : c₁ ≠ 0) (hc2 : c₂ ≠ 0) (hs : s ≠ 0)
    (hv1 : v₁ = -v₂ - 2)
    (hv2 : 0 ≤ v₂)
    (hv3 : v₃ = 0)
    (hv_nz1 : ((v₂ : K) + (1 : K)) ≠ 0)
    (hs_nz1 : (((3 : K) * c₁ * c₂ * s * ((v₂ : K) * (v₂ : K))) + ((6 : K) * c₁ * c₂ * s * (v₂ : K)) + ((3 : K) * c₁ * c₂ * s) + (2 : K)) ≠ 0)
    (hs_nz2 : (((9 : K) * s) - (2 : K)) ≠ 0)
    (hs_nz3 : ((c₁ * c₂ * s * ((v₂ : K) * (v₂ : K))) + ((2 : K) * c₁ * c₂ * s * (v₂ : K)) + (c₁ * c₂ * s) + (1 : K)) ≠ 0)
    (hs_nz4 : ((c₁ * c₂ * s * ((v₂ : K) * (v₂ : K))) + ((2 : K) * c₁ * c₂ * s * (v₂ : K)) + (c₁ * c₂ * s) - (1 : K)) ≠ 0) :
    XTCondQ (.XE (.TE 0)) 0 ((v₂) * 1 + (-v₂)) ⟨5, 0, [1]⟩ ⟨5, 0, [c₂ * ((((3 : K)) / (c₂)))]⟩ ∧
    XTCondQ (.XL) (match (.XE (.TE 0) : XTMode) with | .XL => 0 | .XR => (v₂) * 1 + (-v₂) | .XE _ => 0) ((0) * 1 + (-v₁ - 1))
      (xtAddJ (.XE (.TE 0)) ⟨5, 0, [1]⟩ ⟨5, 0, [c₂ * ((((3 : K)) / (c₂)))]⟩) ⟨5, 1, [(1 : K)]⟩ ∧
    JPDivOK ⟨5, 0, [-((c₁) * ((((3 : K)) / (c₂))))]⟩ (xtAddJ (.XL) (xtAddJ (.XE (.TE 0)) ⟨5, 0, [1]⟩ ⟨5, 0, [c₂ * ((((3 : K)) / (c₂)))]⟩) ⟨5, 1, [(1 : K)]⟩) ⟨4, 0, [(((-(3 : K) * c₁)) / ((4 : K) * c₂))]⟩ ∧
    JPDivOK (jpMul ⟨5, 1, [(1 : K)]⟩ ⟨4, 0, [(((-(3 : K) * c₁)) / ((4 : K) * c₂))]⟩) ⟨5, 0, [(((3 : K)) / (c₂))]⟩ ⟨4, 1, [(((-c₁)) / ((4 : K)))]⟩ := by
  try generalize h__d2 : (((3 : K) * c₁ * c₂ * s * ((v₂ : K) * (v₂ : K))) + ((6 : K) * c₁ * c₂ * s * (v₂ : K)) + ((3 : K) * c₁ * c₂ * s) + (2 : K)) = d__2 at *
  try generalize h__d4 : ((c₁ * c₂ * s * ((v₂ : K) * (v₂ : K))) + ((2 : K) * c₁ * c₂ * s * (v₂ : K)) + (c₁ * c₂ * s) + (1 : K)) = d__4 at *
  try generalize h__d5 : ((c₁ * c₂ * s * ((v₂ : K) * (v₂ : K))) + ((2 : K) * c₁ * c₂ * s * (v₂ : K)) + (c₁ * c₂ * s) - (1 : K)) = d__5 at *
  try generalize h__d3 : (((9 : K) * s) - (2 : K)) = d__3 at *
  try generalize h__d1 : ((v₂ : K) + (1 : K)) = d__1 at *
  refine ⟨⟨by b1_om, by b1_om, by b1_om, by b1_zto, by b1_nz_goal (by norm_num : (4 : K) ≠ 0)⟩, (by b1_om),
    ⟨by b1_om, by b1_nz_goal (by norm_num : (4 : K) ≠ 0), by b1_om, by b1_om, by b1_eq⟩,
    ⟨by b1_om, by b1_nz_goal (div_ne_zero ((by norm_num : (3 : K) ≠ 0)) (hc2)), by b1_om, by b1_om, by b1_eq⟩⟩

set_option linter.unusedVariables false in
private theorem cHD2_eq1_M4_cond {K : Type u} [Field K] [CharZero K]
    (v₁ v₂ v₃ : ℤ) {c₁ c₂ s : K}
    (hc1 : c₁ ≠ 0) (hc2 : c₂ ≠ 0) (hs : s ≠ 0)
    (hv1 : v₁ = -v₂ - 2)
    (hv2 : 0 ≤ v₂)
    (hv3 : v₃ = 0)
    (hv_nz1 : ((v₂ : K) + (1 : K)) ≠ 0)
    (hs_nz1 : (((3 : K) * c₁ * c₂ * s * ((v₂ : K) * (v₂ : K))) + ((6 : K) * c₁ * c₂ * s * (v₂ : K)) + ((3 : K) * c₁ * c₂ * s) + (2 : K)) ≠ 0)
    (hs_nz2 : (((9 : K) * s) - (2 : K)) ≠ 0)
    (hs_nz3 : ((c₁ * c₂ * s * ((v₂ : K) * (v₂ : K))) + ((2 : K) * c₁ * c₂ * s * (v₂ : K)) + (c₁ * c₂ * s) + (1 : K)) ≠ 0)
    (hs_nz4 : ((c₁ * c₂ * s * ((v₂ : K) * (v₂ : K))) + ((2 : K) * c₁ * c₂ * s * (v₂ : K)) + (c₁ * c₂ * s) - (1 : K)) ≠ 0) :
    XTCondQ (.XE (.TE 0)) 0 ((v₂) * 1 + (-v₂)) ⟨5, 0, [1]⟩ ⟨5, 0, [c₂ * ((((1 : K)) / (c₂)))]⟩ ∧
    XTCondQ (.XL) (match (.XE (.TE 0) : XTMode) with | .XL => 0 | .XR => (v₂) * 1 + (-v₂) | .XE _ => 0) ((0) * 1 + (-v₁ - 1))
      (xtAddJ (.XE (.TE 0)) ⟨5, 0, [1]⟩ ⟨5, 0, [c₂ * ((((1 : K)) / (c₂)))]⟩) ⟨5, 1, [(3 : K)]⟩ ∧
    JPDivOK ⟨5, 0, [-((c₁) * ((((1 : K)) / (c₂))))]⟩ (xtAddJ (.XL) (xtAddJ (.XE (.TE 0)) ⟨5, 0, [1]⟩ ⟨5, 0, [c₂ * ((((1 : K)) / (c₂)))]⟩) ⟨5, 1, [(3 : K)]⟩) ⟨4, 0, [(((-c₁)) / ((2 : K) * c₂))]⟩ ∧
    JPDivOK (jpMul ⟨5, 1, [(3 : K)]⟩ ⟨4, 0, [(((-c₁)) / ((2 : K) * c₂))]⟩) ⟨5, 0, [(((1 : K)) / (c₂))]⟩ ⟨4, 1, [(((-(3 : K) * c₁)) / ((2 : K)))]⟩ := by
  try generalize h__d2 : (((3 : K) * c₁ * c₂ * s * ((v₂ : K) * (v₂ : K))) + ((6 : K) * c₁ * c₂ * s * (v₂ : K)) + ((3 : K) * c₁ * c₂ * s) + (2 : K)) = d__2 at *
  try generalize h__d4 : ((c₁ * c₂ * s * ((v₂ : K) * (v₂ : K))) + ((2 : K) * c₁ * c₂ * s * (v₂ : K)) + (c₁ * c₂ * s) + (1 : K)) = d__4 at *
  try generalize h__d5 : ((c₁ * c₂ * s * ((v₂ : K) * (v₂ : K))) + ((2 : K) * c₁ * c₂ * s * (v₂ : K)) + (c₁ * c₂ * s) - (1 : K)) = d__5 at *
  try generalize h__d3 : (((9 : K) * s) - (2 : K)) = d__3 at *
  try generalize h__d1 : ((v₂ : K) + (1 : K)) = d__1 at *
  refine ⟨⟨by b1_om, by b1_om, by b1_om, by b1_zto, by b1_nz_goal (by norm_num : (2 : K) ≠ 0)⟩, (by b1_om),
    ⟨by b1_om, by b1_nz_goal (by norm_num : (2 : K) ≠ 0), by b1_om, by b1_om, by b1_eq⟩,
    ⟨by b1_om, by b1_nz_goal (div_ne_zero ((by norm_num : (1 : K) ≠ 0)) (hc2)), by b1_om, by b1_om, by b1_eq⟩⟩

set_option linter.unusedVariables false in
private theorem cHD2_eq1_M5_cond {K : Type u} [Field K] [CharZero K]
    (v₁ v₂ v₃ : ℤ) {c₁ c₂ s : K}
    (hc1 : c₁ ≠ 0) (hc2 : c₂ ≠ 0) (hs : s ≠ 0)
    (hv1 : v₁ = -v₂ - 2)
    (hv2 : 0 ≤ v₂)
    (hv3 : v₃ = 0)
    (hv_nz1 : ((v₂ : K) + (1 : K)) ≠ 0)
    (hs_nz1 : (((3 : K) * c₁ * c₂ * s * ((v₂ : K) * (v₂ : K))) + ((6 : K) * c₁ * c₂ * s * (v₂ : K)) + ((3 : K) * c₁ * c₂ * s) + (2 : K)) ≠ 0)
    (hs_nz2 : (((9 : K) * s) - (2 : K)) ≠ 0)
    (hs_nz3 : ((c₁ * c₂ * s * ((v₂ : K) * (v₂ : K))) + ((2 : K) * c₁ * c₂ * s * (v₂ : K)) + (c₁ * c₂ * s) + (1 : K)) ≠ 0)
    (hs_nz4 : ((c₁ * c₂ * s * ((v₂ : K) * (v₂ : K))) + ((2 : K) * c₁ * c₂ * s * (v₂ : K)) + (c₁ * c₂ * s) - (1 : K)) ≠ 0) :
    XTCondQ (.XE (.TE 0)) 0 ((v₂) * 1 + (-v₂)) ⟨5, 0, [1]⟩ ⟨5, 0, [c₂ * ((((2 : K)) / (c₂)))]⟩ ∧
    XTCondQ (.XL) (match (.XE (.TE 0) : XTMode) with | .XL => 0 | .XR => (v₂) * 1 + (-v₂) | .XE _ => 0) ((0) * 1 + (-v₁ - 1))
      (xtAddJ (.XE (.TE 0)) ⟨5, 0, [1]⟩ ⟨5, 0, [c₂ * ((((2 : K)) / (c₂)))]⟩) ⟨5, 1, [(3 : K)]⟩ ∧
    JPDivOK ⟨5, 0, [-((c₁) * ((((2 : K)) / (c₂))))]⟩ (xtAddJ (.XL) (xtAddJ (.XE (.TE 0)) ⟨5, 0, [1]⟩ ⟨5, 0, [c₂ * ((((2 : K)) / (c₂)))]⟩) ⟨5, 1, [(3 : K)]⟩) ⟨4, 0, [(((-(2 : K) * c₁)) / ((3 : K) * c₂))]⟩ ∧
    JPDivOK (jpMul ⟨5, 1, [(3 : K)]⟩ ⟨4, 0, [(((-(2 : K) * c₁)) / ((3 : K) * c₂))]⟩) ⟨5, 0, [(((2 : K)) / (c₂))]⟩ ⟨4, 1, [(-c₁)]⟩ := by
  try generalize h__d2 : (((3 : K) * c₁ * c₂ * s * ((v₂ : K) * (v₂ : K))) + ((6 : K) * c₁ * c₂ * s * (v₂ : K)) + ((3 : K) * c₁ * c₂ * s) + (2 : K)) = d__2 at *
  try generalize h__d4 : ((c₁ * c₂ * s * ((v₂ : K) * (v₂ : K))) + ((2 : K) * c₁ * c₂ * s * (v₂ : K)) + (c₁ * c₂ * s) + (1 : K)) = d__4 at *
  try generalize h__d5 : ((c₁ * c₂ * s * ((v₂ : K) * (v₂ : K))) + ((2 : K) * c₁ * c₂ * s * (v₂ : K)) + (c₁ * c₂ * s) - (1 : K)) = d__5 at *
  try generalize h__d3 : (((9 : K) * s) - (2 : K)) = d__3 at *
  try generalize h__d1 : ((v₂ : K) + (1 : K)) = d__1 at *
  refine ⟨⟨by b1_om, by b1_om, by b1_om, by b1_zto, by b1_nz_goal (by norm_num : (3 : K) ≠ 0)⟩, (by b1_om),
    ⟨by b1_om, by b1_nz_goal (by norm_num : (3 : K) ≠ 0), by b1_om, by b1_om, by b1_eq⟩,
    ⟨by b1_om, by b1_nz_goal (div_ne_zero ((by norm_num : (2 : K) ≠ 0)) (hc2)), by b1_om, by b1_om, by b1_eq⟩⟩

set_option linter.unusedVariables false in
set_option maxHeartbeats 2400000 in
private theorem cHD2_eq1_L0_cond {K : Type u} [Field K] [CharZero K]
    (v₁ v₂ v₃ : ℤ) {c₁ c₂ s : K}
    (hc1 : c₁ ≠ 0) (hc2 : c₂ ≠ 0) (hs : s ≠ 0)
    (hv1 : v₁ = -v₂ - 2)
    (hv2 : 0 ≤ v₂)
    (hv3 : v₃ = 0)
    (hv_nz1 : ((v₂ : K) + (1 : K)) ≠ 0)
    (hs_nz1 : (((3 : K) * c₁ * c₂ * s * ((v₂ : K) * (v₂ : K))) + ((6 : K) * c₁ * c₂ * s * (v₂ : K)) + ((3 : K) * c₁ * c₂ * s) + (2 : K)) ≠ 0)
    (hs_nz2 : (((9 : K) * s) - (2 : K)) ≠ 0)
    (hs_nz3 : ((c₁ * c₂ * s * ((v₂ : K) * (v₂ : K))) + ((2 : K) * c₁ * c₂ * s * (v₂ : K)) + (c₁ * c₂ * s) + (1 : K)) ≠ 0)
    (hs_nz4 : ((c₁ * c₂ * s * ((v₂ : K) * (v₂ : K))) + ((2 : K) * c₁ * c₂ * s * (v₂ : K)) + (c₁ * c₂ * s) - (1 : K)) ≠ 0) :
    B1StepStgCond ⟨.XE (.TL), .XR, .XE (.TL), .XL, .XL, .XE (.TR), .XL, .XL, .XR, .XE (.TE 0), .XE (.TE 1), .XL, .XR, .XL, .XL, .XL⟩ (-v₂ - 2) (v₂) (0) (c₁) c₂
      ⟨(-v₁ - 1), 0, (-v₂), (v₁ - v₂)⟩ ⟨(-v₁ - 1), 0, (-v₂), (v₁ - v₂)⟩ ⟨(-v₁ - 1), 0, (-v₂), (v₁ - v₂)⟩
      ⟨⟨5, 1, [s]⟩, ⟨3, 1, [(((-c₁ * s)) / ((2 : K)))]⟩, ⟨5, 0, [(((1 : K)) / (c₂))]⟩, ⟨4, 0, [(((-c₁)) / ((2 : K) * c₂))]⟩⟩
      ⟨⟨5, 1, [(1 : K)]⟩, ⟨4, 1, [(((-c₁)) / ((3 : K)))]⟩, ⟨5, 0, [(((2 : K)) / (c₂))]⟩, ⟨4, 0, [(((-(2 : K) * c₁)) / ((3 : K) * c₂))]⟩⟩
      ⟨⟨5, 1, [(2 : K)]⟩, ⟨4, 1, [(-c₁)]⟩, ⟨5, 0, [(((1 : K)) / (c₂))]⟩, ⟨4, 0, [(((-c₁)) / ((2 : K) * c₂))]⟩⟩
      ⟨(-2 * v₁ - 2), (-v₁ - 1), (-v₁ - v₂ - 1), (-v₂ - 1)⟩ ⟨0, (v₁ + v₂ + 2), (-2 * v₂ - 1), (v₁ - v₂)⟩ ⟨0, (v₁ + 1), (-v₂), (v₁ - v₂)⟩
      ⟨⟨3, 1, [(((-c₁ * s)) / ((2 : K) * c₂))]⟩,
       ⟨3, 1, [(((-(2 : K) * c₁)) / ((3 : K) * c₂))]⟩,
       ⟨3, 1, [(((-c₁)) / (c₂))]⟩,
       ⟨2, 2, [s]⟩,
       ⟨2, 1, [(((2 : K)) / (c₂)), (((-(2 : K) * c₁ * s)) / (c₂))]⟩,
       ⟨3, 1, [(((-c₁ * s)) / (c₂ * c₂))]⟩,
       ⟨3, 0, [(((-c₁)) / ((2 : K) * c₂ * c₂)), (((c₁ * c₁ * s)) / ((2 : K) * c₂ * c₂))]⟩,
       ⟨3, 0, [(((c₁ * c₁)) / ((3 : K) * c₂ * c₂))]⟩,
       ⟨3, 3, [(((-c₁ * s)) / (c₂))]⟩,
       ⟨2, 1, [(((-c₁ * c₁ * c₁)) / ((3 : K) * c₂ * c₂ * c₂))]⟩,
       ⟨2, 2, [(((-c₁ * c₁ * c₁ * s)) / ((6 : K) * c₂ * c₂))]⟩,
       ⟨3, 3, [((((2 : K) * c₁ * c₁ * s)) / ((3 : K) * c₂))]⟩,
       ⟨3, 2, [(((-c₁ * c₁)) / ((3 : K) * c₂)), (((-c₁ * c₁ * c₁ * s)) / ((3 : K) * c₂))]⟩,
       ⟨3, 3, [(((-c₁ * c₁ * c₁ * s)) / ((3 : K) * c₂ * c₂ * c₂))]⟩,
       ⟨2, 2, [(((-c₁ * s)) / ((2 : K)))]⟩,
       ⟨2, 1, [(((-c₁)) / (c₂))]⟩,
       ⟨3, -1, [(((-c₂ * c₂)) / (c₁ * s)), (-c₂ * c₂)]⟩,
       ⟨3, 0, [(((-(2 : K) * c₁)) / ((3 : K)))]⟩,
       ⟨2, 0, [(1 : K), (-c₁ * s)]⟩,
       ⟨3, 0, [(1 : K), (c₁ * s)]⟩,
       ⟨3, 0, [(1 : K), (-c₁ * s)]⟩,
       ⟨2, 0, [c₁, ((v₂ : K) * c₁ * c₁ * s + (2 : K) * c₁ * c₁ * s)]⟩,
       ⟨1, 0, [c₂]⟩,
       ⟨1, 0, [(1 : K)]⟩,
       ⟨3, 0, [c₁, (-(v₂ : K) * c₁ * c₁ * s - (2 : K) * c₁ * c₁ * s), ((((v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * s * s + (5 : K) * (v₂ : K) * c₁ * c₁ * c₁ * s * s + (6 : K) * c₁ * c₁ * c₁ * s * s)) / ((2 : K)))]⟩,
       ⟨3, 0, [c₂, ((v₂ : K) * c₁ * c₂ * s), ((((v₂ : K) * (v₂ : K) * c₁ * c₁ * c₂ * s * s - (v₂ : K) * c₁ * c₁ * c₂ * s * s)) / ((2 : K)))]⟩,
       ⟨1, 0, [(1 : K)]⟩,
       ⟨3, 0, [c₁, ((v₂ : K) * c₁ * c₁ * s + (2 : K) * c₁ * c₁ * s), ((((v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * s * s + (5 : K) * (v₂ : K) * c₁ * c₁ * c₁ * s * s + (6 : K) * c₁ * c₁ * c₁ * s * s)) / ((2 : K)))]⟩,
       ⟨3, 0, [c₂, (-(v₂ : K) * c₁ * c₂ * s), ((((v₂ : K) * (v₂ : K) * c₁ * c₁ * c₂ * s * s - (v₂ : K) * c₁ * c₁ * c₂ * s * s)) / ((2 : K)))]⟩,
       ⟨2, 0, [(1 : K)]⟩,
       ⟨2, 1, [((((2 : K) * c₁)) / (c₂)), ((((2 : K) * (v₂ : K) * c₁ * c₁ * s + (2 : K) * c₁ * c₁ * s)) / (c₂))]⟩,
       ⟨1, 1, [(2 : K)]⟩,
       ⟨1, 2, [((((2 : K) * c₁)) / (c₂))]⟩,
       ⟨3, 1, [(((-c₁ * c₁ * s)) / (c₂ * c₂)), ((((v₂ : K) * c₁ * c₁ * c₁ * s * s + (2 : K) * c₁ * c₁ * c₁ * s * s)) / (c₂ * c₂)), (((-(v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s * s * s - (5 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s * s * s - (6 : K) * c₁ * c₁ * c₁ * c₁ * s * s * s)) / ((2 : K) * c₂ * c₂))]⟩,
       ⟨3, 1, [(((-c₁ * s)) / (c₂)), (((-(v₂ : K) * c₁ * c₁ * s * s)) / (c₂)), (((-(v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * s * s * s + (v₂ : K) * c₁ * c₁ * c₁ * s * s * s)) / ((2 : K) * c₂))]⟩,
       ⟨2, 0, [(((c₁ * c₁)) / ((3 : K) * c₂ * c₂))]⟩,
       ⟨3, 0, [(((-c₁ * c₁ * c₁)) / ((6 : K) * c₂ * c₂ * c₂)), ((((v₂ : K) * c₁ * c₁ * c₁ * c₁ * s + c₁ * c₁ * c₁ * c₁ * s)) / ((6 : K) * c₂ * c₂ * c₂)), (((-(v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s)) / ((12 : K) * c₂ * c₂ * c₂))]⟩,
       ⟨3, 0, [(((-c₁ * c₁)) / ((6 : K) * c₂ * c₂)), (((-(v₂ : K) * c₁ * c₁ * c₁ * s - c₁ * c₁ * c₁ * s)) / ((2 : K) * c₂ * c₂)), (((-(v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s * s - (3 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s * s - (2 : K) * c₁ * c₁ * c₁ * c₁ * s * s)) / ((4 : K) * c₂ * c₂))]⟩,
       ⟨2, 2, [((((v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s + c₁ * c₁ * c₁ * c₁ * c₁ * s * s)) / ((3 : K) * c₂ * c₂ * c₂ * c₂)), (((-(v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s - (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s)) / ((6 : K) * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨2, 2, [(((c₁ * c₁ * c₁ * c₁ * c₁ * s)) / ((3 : K) * c₂ * c₂ * c₂ * c₂ * c₂)), (((-(v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (2 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s)) / ((3 : K) * c₂ * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨2, 3, [(((-(2 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (2 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s)) / ((3 : K) * c₂ * c₂ * c₂ * c₂ * c₂)), (((-(v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s - (3 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s - (2 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s)) / ((3 : K) * c₂ * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨2, 3, [(((-(v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s)) / ((3 : K) * c₂ * c₂ * c₂ * c₂ * c₂)), ((((v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s + (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s)) / ((6 : K) * c₂ * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 2, [(((c₁ * c₁ * c₁ * c₁ * s)) / ((3 : K) * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 2, [(((c₁ * c₁ * c₁ * c₁ * s)) / ((3 : K) * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨2, 1, [((2 : K) * (v₂ : K) * c₁ * s + (2 : K) * c₁ * s), ((3 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * s * s + (9 : K) * (v₂ : K) * c₁ * c₁ * s * s + (6 : K) * c₁ * c₁ * s * s)]⟩,
       ⟨2, 1, [((v₂ : K) * c₁ * s + c₁ * s), ((((v₂ : K) * (v₂ : K) * c₁ * c₁ * s * s + (5 : K) * (v₂ : K) * c₁ * c₁ * s * s + (4 : K) * c₁ * c₁ * s * s)) / ((2 : K)))]⟩,
       ⟨1, 0, [(((-c₂)) / (c₁))]⟩,
       ⟨2, -1, [(((1 : K)) / ((2 : K) * c₁ * s * ((v₂ : K) + (1 : K)))), (((-(3 : K) * (v₂ : K) - (6 : K))) / ((4 : K) * ((v₂ : K) + (1 : K))))]⟩,
       ⟨2, -1, [(((1 : K)) / (c₁ * s * ((v₂ : K) + (1 : K)))), (((-(v₂ : K) - (4 : K))) / ((2 : K) * ((v₂ : K) + (1 : K))))]⟩,
       ⟨1, 0, [(((-c₁)) / (c₂))]⟩,
       ⟨⟨2, 1, [(((1 : K)) / ((2 : K) * c₁ * ((v₂ : K) + (1 : K)))), (((-(3 : K) * (v₂ : K) * s - (6 : K) * s)) / ((4 : K) * ((v₂ : K) + (1 : K))))]⟩, ⟨2, 1, [(((-(1 : K))) / ((2 : K) * ((v₂ : K) + (1 : K)))), ((((v₂ : K) * c₁ * s + (4 : K) * c₁ * s)) / ((4 : K) * ((v₂ : K) + (1 : K))))]⟩, ⟨2, 0, [(((1 : K)) / (c₁ * c₂ * s * ((v₂ : K) + (1 : K)))), (((-(3 : K) * (v₂ : K) - (8 : K))) / ((2 : K) * c₂ * ((v₂ : K) + (1 : K))))]⟩, ⟨2, 0, [(((-(1 : K))) / (c₂ * s * ((v₂ : K) + (1 : K)))), ((((v₂ : K) * c₁ + (4 : K) * c₁)) / ((2 : K) * c₂ * ((v₂ : K) + (1 : K))))]⟩⟩,
       ⟨⟨1, 1, [((2 : K) * (v₂ : K) * c₁ * s + (2 : K) * c₁ * s)]⟩, ⟨1, 0, [((2 : K) * (v₂ : K) * c₁ * c₂ + (2 : K) * c₁ * c₂)]⟩, ⟨1, 1, [(((-c₁ * s)) / (c₂ * c₂))]⟩, ⟨1, 0, [(((-c₁)) / (c₂))]⟩⟩,
       ⟨⟨1, 1, [((v₂ : K) * c₁ * s + c₁ * s)]⟩, ⟨1, 1, [(((-(2 : K) * (v₂ : K) * c₁ * c₁ * s - (2 : K) * c₁ * c₁ * s)) / ((3 : K)))]⟩, ⟨1, 0, [(((1 : K)) / ((2 : K) * c₂))]⟩, ⟨1, 0, [(((-c₁)) / ((3 : K) * c₂))]⟩⟩⟩ := by
  dsimp (config := { zeta := true, beta := true, iota := true, proj := true }) only [B1StepStgCond]
  try generalize h__d2 : (((3 : K) * c₁ * c₂ * s * ((v₂ : K) * (v₂ : K))) + ((6 : K) * c₁ * c₂ * s * (v₂ : K)) + ((3 : K) * c₁ * c₂ * s) + (2 : K)) = d__2 at *
  try generalize h__d4 : ((c₁ * c₂ * s * ((v₂ : K) * (v₂ : K))) + ((2 : K) * c₁ * c₂ * s * (v₂ : K)) + (c₁ * c₂ * s) + (1 : K)) = d__4 at *
  try generalize h__d5 : ((c₁ * c₂ * s * ((v₂ : K) * (v₂ : K))) + ((2 : K) * c₁ * c₂ * s * (v₂ : K)) + (c₁ * c₂ * s) - (1 : K)) = d__5 at *
  try generalize h__d3 : (((9 : K) * s) - (2 : K)) = d__3 at *
  try generalize h__d1 : ((v₂ : K) + (1 : K)) = d__1 at *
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
      ⟨by b1_om, by b1_om, by b1_om, by b1_zto, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hv_nz1) hs) hs) hc1) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (3 : K) ≠ 0)) hc2) hc2) hc2) hc2))⟩, by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp⟩,
     ⟨⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-1 : K) ≠ 0)) hs) hc1) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (3 : K) ≠ 0)) hc2) hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-1 : K) ≠ 0)) hs) hc1) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (3 : K) ≠ 0)) hc2) hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-1 : K) ≠ 0)) hs) hc1) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (3 : K) ≠ 0)) hc2) hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (2 : K) ≠ 0)) hc1) hs) hv_nz1, by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal mul_ne_zero (mul_ne_zero (hc1) hs) hv_nz1, by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero ((by norm_num : (-1 : K) ≠ 0)) hc2) (hc1)), by b1_om, by b1_om, by b1_eq⟩,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp⟩⟩

set_option linter.unusedVariables false in
set_option maxHeartbeats 2400000 in
private theorem cHD2_eq1_L1_cond {K : Type u} [Field K] [CharZero K]
    (v₁ v₂ v₃ : ℤ) {c₁ c₂ s : K}
    (hc1 : c₁ ≠ 0) (hc2 : c₂ ≠ 0) (hs : s ≠ 0)
    (hv1 : v₁ = -v₂ - 2)
    (hv2 : 0 ≤ v₂)
    (hv3 : v₃ = 0)
    (hv_nz1 : ((v₂ : K) + (1 : K)) ≠ 0)
    (hs_nz1 : (((3 : K) * c₁ * c₂ * s * ((v₂ : K) * (v₂ : K))) + ((6 : K) * c₁ * c₂ * s * (v₂ : K)) + ((3 : K) * c₁ * c₂ * s) + (2 : K)) ≠ 0)
    (hs_nz2 : (((9 : K) * s) - (2 : K)) ≠ 0)
    (hs_nz3 : ((c₁ * c₂ * s * ((v₂ : K) * (v₂ : K))) + ((2 : K) * c₁ * c₂ * s * (v₂ : K)) + (c₁ * c₂ * s) + (1 : K)) ≠ 0)
    (hs_nz4 : ((c₁ * c₂ * s * ((v₂ : K) * (v₂ : K))) + ((2 : K) * c₁ * c₂ * s * (v₂ : K)) + (c₁ * c₂ * s) - (1 : K)) ≠ 0) :
    B1StepStgCond ⟨.XE (.TL), .XR, .XE (.TL), .XL, .XL, .XE (.TR), .XL, .XL, .XE (.TL), .XL, .XR, .XL, .XR, .XL, .XE (.TE 1), .XL⟩ (-v₂ - 2) (v₂) (0) (c₁) c₂
      ⟨(-2 * v₁ - 2), (-v₁ - 1), (-v₁ - v₂ - 1), (-v₂ - 1)⟩ ⟨(-v₁ - 1), 0, (-v₂), (v₁ - v₂)⟩ ⟨(-v₁ - 1), 0, (-v₂), (v₁ - v₂)⟩
      ⟨⟨2, 1, [(((1 : K)) / ((2 : K) * c₁ * ((v₂ : K) + (1 : K)))), (((-(3 : K) * (v₂ : K) * s - (6 : K) * s)) / ((4 : K) * ((v₂ : K) + (1 : K))))]⟩, ⟨2, 1, [(((-(1 : K))) / ((2 : K) * ((v₂ : K) + (1 : K)))), ((((v₂ : K) * c₁ * s + (4 : K) * c₁ * s)) / ((4 : K) * ((v₂ : K) + (1 : K))))]⟩, ⟨2, 0, [(((1 : K)) / (c₁ * c₂ * s * ((v₂ : K) + (1 : K)))), (((-(3 : K) * (v₂ : K) - (8 : K))) / ((2 : K) * c₂ * ((v₂ : K) + (1 : K))))]⟩, ⟨2, 0, [(((-(1 : K))) / (c₂ * s * ((v₂ : K) + (1 : K)))), ((((v₂ : K) * c₁ + (4 : K) * c₁)) / ((2 : K) * c₂ * ((v₂ : K) + (1 : K))))]⟩⟩
      ⟨⟨5, 1, [(1 : K)]⟩, ⟨4, 1, [(((-c₁)) / ((4 : K)))]⟩, ⟨5, 0, [(((3 : K)) / (c₂))]⟩, ⟨4, 0, [(((-(3 : K) * c₁)) / ((4 : K) * c₂))]⟩⟩
      ⟨⟨5, 1, [(3 : K)]⟩, ⟨4, 1, [(((-(3 : K) * c₁)) / ((2 : K)))]⟩, ⟨5, 0, [(((1 : K)) / (c₂))]⟩, ⟨4, 0, [(((-c₁)) / ((2 : K) * c₂))]⟩⟩
      ⟨(-3 * v₁ - 3), (-2 * v₁ - 2), (-2 * v₁ - v₂ - 2), (-v₁ - v₂ - 2)⟩ ⟨0, (v₁ + 1), (-v₁ - 2 * v₂ - 2), (-2 * v₂ - 2)⟩ ⟨0, (2 * v₁ + 2), 1, (2 * v₁ + 2)⟩
      ⟨⟨2, 1, [(((-(1 : K))) / ((2 : K) * c₁ * c₂ * s * ((v₂ : K) + (1 : K)) * ((v₂ : K) + (1 : K)))), ((((2 : K) * (v₂ : K) + (5 : K))) / ((2 : K) * c₂ * ((v₂ : K) + (1 : K)) * ((v₂ : K) + (1 : K))))]⟩,
       ⟨2, 1, [(((-(3 : K) * c₁)) / ((4 : K) * c₂))]⟩,
       ⟨2, 1, [(((-(3 : K) * c₁)) / ((2 : K) * c₂))]⟩,
       ⟨2, 2, [(((1 : K)) / ((2 : K) * c₁ * ((v₂ : K) + (1 : K)))), (((-(3 : K) * (v₂ : K) * s - (6 : K) * s)) / ((4 : K) * ((v₂ : K) + (1 : K))))]⟩,
       ⟨2, 1, [(((3 : K)) / (c₁ * c₂ * s * ((v₂ : K) + (1 : K)))), (((-(18 : K) * (v₂ : K) - (57 : K))) / ((4 : K) * c₂ * ((v₂ : K) + (1 : K))))]⟩,
       ⟨2, 1, [(((-(3 : K))) / ((4 : K) * ((v₂ : K) + (1 : K)) * c₂ * c₂)), ((((9 : K) * (v₂ : K) * c₁ * s + (18 : K) * c₁ * s)) / ((8 : K) * ((v₂ : K) + (1 : K)) * c₂ * c₂))]⟩,
       ⟨2, 0, [(((-(1 : K))) / (s * ((v₂ : K) + (1 : K)) * c₂ * c₂)), ((((2 : K) * (v₂ : K) * c₁ + (11 : K) * c₁)) / ((4 : K) * ((v₂ : K) + (1 : K)) * c₂ * c₂))]⟩,
       ⟨2, 0, [((((3 : K) * c₁ * c₁)) / ((8 : K) * c₂ * c₂))]⟩,
       ⟨2, 3, [(((-(3 : K))) / ((2 : K) * c₁ * c₂ * s * ((v₂ : K) + (1 : K)) * ((v₂ : K) + (1 : K)))), ((((6 : K) * (v₂ : K) + (15 : K))) / ((2 : K) * c₂ * ((v₂ : K) + (1 : K)) * ((v₂ : K) + (1 : K))))]⟩,
       ⟨2, 1, [(((-(9 : K) * c₁ * c₁)) / ((8 : K) * s * ((v₂ : K) + (1 : K)) * c₂ * c₂ * c₂)), ((((9 : K) * (v₂ : K) * c₁ * c₁ * c₁ + (36 : K) * c₁ * c₁ * c₁)) / ((16 : K) * ((v₂ : K) + (1 : K)) * c₂ * c₂ * c₂))]⟩,
       ⟨2, 2, [(((-(3 : K) * c₁ * c₁)) / ((16 : K) * ((v₂ : K) + (1 : K)) * c₂ * c₂)), ((((3 : K) * (v₂ : K) * c₁ * c₁ * c₁ * s + (12 : K) * c₁ * c₁ * c₁ * s)) / ((32 : K) * ((v₂ : K) + (1 : K)) * c₂ * c₂))]⟩,
       ⟨2, 3, [((((9 : K) * c₁)) / ((16 : K) * c₂ * ((v₂ : K) + (1 : K)))), (((-(27 : K) * (v₂ : K) * c₁ * c₁ * s - (54 : K) * c₁ * c₁ * s)) / ((32 : K) * c₂ * ((v₂ : K) + (1 : K))))]⟩,
       ⟨2, 2, [(((-(3 : K) * c₁)) / ((4 : K) * c₂ * s * ((v₂ : K) + (1 : K)))), ((((6 : K) * (v₂ : K) * c₁ * c₁ + (15 : K) * c₁ * c₁)) / ((16 : K) * c₂ * ((v₂ : K) + (1 : K))))]⟩,
       ⟨2, 3, [(((-(9 : K) * c₁)) / ((16 : K) * s * ((v₂ : K) + (1 : K)) * ((v₂ : K) + (1 : K)) * c₂ * c₂ * c₂)), ((((18 : K) * (v₂ : K) * c₁ * c₁ + (45 : K) * c₁ * c₁)) / ((16 : K) * ((v₂ : K) + (1 : K)) * ((v₂ : K) + (1 : K)) * c₂ * c₂ * c₂))]⟩,
       ⟨2, 2, [(((-(1 : K))) / ((2 : K) * ((v₂ : K) + (1 : K)))), ((((v₂ : K) * c₁ * s + (4 : K) * c₁ * s)) / ((4 : K) * ((v₂ : K) + (1 : K))))]⟩,
       ⟨2, 1, [(((-(3 : K))) / (c₂ * s * ((v₂ : K) + (1 : K)))), ((((3 : K) * (v₂ : K) * c₁ + (12 : K) * c₁)) / ((2 : K) * c₂ * ((v₂ : K) + (1 : K))))]⟩,
       ⟨2, -1, [(((-(4 : K) * (v₂ : K) * c₂ * c₂ - (4 : K) * c₂ * c₂)) / ((3 : K))), (-(2 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₂ * c₂ * s - (7 : K) * (v₂ : K) * c₁ * c₂ * c₂ * s - (5 : K) * c₁ * c₂ * c₂ * s)]⟩,
       ⟨2, 0, [(((-(3 : K) * (v₂ : K) * c₁ * c₁ * s - (3 : K) * c₁ * c₁ * s)) / ((8 : K))), (((-(3 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * s * s - (15 : K) * (v₂ : K) * c₁ * c₁ * c₁ * s * s - (12 : K) * c₁ * c₁ * c₁ * s * s)) / ((16 : K)))]⟩,
       ⟨2, 0, [(1 : K), (((-(7 : K) * c₁ * s)) / ((4 : K)))]⟩,
       ⟨2, 0, [(1 : K), ((((3 : K) * c₁ * s)) / ((4 : K)))]⟩,
       ⟨2, 0, [(1 : K), (((-(3 : K) * c₁ * s)) / ((4 : K)))]⟩,
       ⟨2, 0, [c₁, ((((7 : K) * (v₂ : K) * c₁ * c₁ * s + (14 : K) * c₁ * c₁ * s)) / ((4 : K)))]⟩,
       ⟨1, 0, [c₂]⟩,
       ⟨1, 0, [(1 : K)]⟩,
       ⟨1, 0, [c₁]⟩,
       ⟨1, 0, [c₂]⟩,
       ⟨2, 0, [(1 : K)]⟩,
       ⟨1, 0, [c₁]⟩,
       ⟨1, 0, [c₂]⟩,
       ⟨2, 0, [(1 : K)]⟩,
       ⟨2, 1, [(((3 : K)) / (c₂ * s * ((v₂ : K) + (1 : K)))), ((((3 : K) * (v₂ : K) * c₁ - (15 : K) * c₁)) / ((4 : K) * c₂ * ((v₂ : K) + (1 : K))))]⟩,
       ⟨1, 1, [(((3 : K)) / (c₁ * s * ((v₂ : K) + (1 : K))))]⟩,
       ⟨1, 2, [(((9 : K)) / (c₁ * c₂ * s * s * ((v₂ : K) + (1 : K)) * ((v₂ : K) + (1 : K))))]⟩,
       ⟨1, 1, [(((-(3 : K) * c₁)) / ((4 : K) * ((v₂ : K) + (1 : K)) * c₂ * c₂))]⟩,
       ⟨2, 0, [(1 : K), (((-(3 : K))) / ((4 : K) * c₂ * ((v₂ : K) + (1 : K))))]⟩,
       ⟨2, 0, [((((3 : K) * c₁ * c₁)) / ((8 : K) * c₂ * c₂))]⟩,
       ⟨1, 0, [(((-(3 : K) * c₁ * c₁)) / ((8 : K) * s * ((v₂ : K) + (1 : K)) * c₂ * c₂ * c₂))]⟩,
       ⟨2, 0, [((((3 : K) * c₁ * c₁)) / ((8 : K) * c₂ * c₂))]⟩,
       ⟨1, 1, [(((-(9 : K) * c₁ * c₁ * c₁)) / ((32 : K) * ((v₂ : K) + (1 : K)) * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 2, [((((27 : K) * c₁ * c₁ * c₁)) / ((32 : K) * s * ((v₂ : K) + (1 : K)) * ((v₂ : K) + (1 : K)) * c₂ * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 2, [((((27 : K) * c₁ * c₁ * c₁)) / ((32 : K) * s * ((v₂ : K) + (1 : K)) * ((v₂ : K) + (1 : K)) * c₂ * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 2, [((((27 : K) * c₁ * c₁ * c₁)) / ((32 : K) * s * ((v₂ : K) + (1 : K)) * ((v₂ : K) + (1 : K)) * c₂ * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 2, [((((27 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂ * s + (54 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂ * s + (27 : K) * c₁ * c₁ * c₁ * c₂ * s + (27 : K) * c₁ * c₁)) / ((32 : K) * s * ((v₂ : K) + (1 : K)) * ((v₂ : K) + (1 : K)) * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 2, [((((27 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂ * s + (54 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂ * s + (27 : K) * c₁ * c₁ * c₁ * c₂ * s + (27 : K) * c₁ * c₁)) / ((32 : K) * s * ((v₂ : K) + (1 : K)) * ((v₂ : K) + (1 : K)) * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 0, [(-(1 : K))]⟩,
       ⟨1, 0, [(-(1 : K))]⟩,
       ⟨1, 0, [(((-(v₂ : K) * (v₂ : K) * c₁ * c₂ * c₂ * s - (2 : K) * (v₂ : K) * c₁ * c₂ * c₂ * s - c₁ * c₂ * c₂ * s - c₂)) / (c₁))]⟩,
       ⟨1, 0, [(-(1 : K))]⟩,
       ⟨1, 0, [(-(1 : K))]⟩,
       ⟨1, 0, [(((-c₁)) / (c₂ * ((c₁ * c₂ * s * ((v₂ : K) * (v₂ : K))) + ((2 : K) * c₁ * c₂ * s * (v₂ : K)) + (c₁ * c₂ * s) + (1 : K))))]⟩,
       ⟨⟨1, 2, [(((-(1 : K))) / ((2 : K) * c₁ * ((v₂ : K) + (1 : K))))]⟩, ⟨1, 2, [(((1 : K)) / ((2 : K) * ((v₂ : K) + (1 : K))))]⟩, ⟨1, 1, [(((-(3 : K))) / (c₁ * c₂ * s * ((v₂ : K) + (1 : K))))]⟩, ⟨1, 1, [(((3 : K)) / (c₂ * s * ((v₂ : K) + (1 : K))))]⟩⟩,
       ⟨⟨1, 0, [(-(1 : K))]⟩, ⟨1, -1, [(((-(4 : K) * (v₂ : K) * c₁ * c₂ - (4 : K) * c₁ * c₂)) / ((3 : K) * ((c₁ * c₂ * s * ((v₂ : K) * (v₂ : K))) + ((2 : K) * c₁ * c₂ * s * (v₂ : K)) + (c₁ * c₂ * s) + (1 : K))))]⟩, ⟨1, 1, [(((-(3 : K))) / ((4 : K) * ((v₂ : K) + (1 : K)) * c₂ * c₂))]⟩, ⟨1, 0, [(((-c₁)) / (c₂ * ((c₁ * c₂ * s * ((v₂ : K) * (v₂ : K))) + ((2 : K) * c₁ * c₂ * s * (v₂ : K)) + (c₁ * c₂ * s) + (1 : K))))]⟩⟩,
       ⟨⟨1, 0, [(-(1 : K))]⟩, ⟨1, 0, [((((3 : K) * (v₂ : K) * c₁ * c₁ * s + (3 : K) * c₁ * c₁ * s)) / ((8 : K)))]⟩, ⟨1, 0, [((((v₂ : K) * (v₂ : K) * c₁ * c₂ * s + (2 : K) * (v₂ : K) * c₁ * c₂ * s + c₁ * c₂ * s + (1 : K))) / (c₁ * c₂ * s * ((v₂ : K) + (1 : K))))]⟩, ⟨1, 0, [(((-(3 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₂ * s - (6 : K) * (v₂ : K) * c₁ * c₁ * c₂ * s - (3 : K) * c₁ * c₁ * c₂ * s - (3 : K) * c₁)) / ((8 : K) * c₂))]⟩⟩⟩ := by
  dsimp (config := { zeta := true, beta := true, iota := true, proj := true }) only [B1StepStgCond]
  try generalize h__d2 : (((3 : K) * c₁ * c₂ * s * ((v₂ : K) * (v₂ : K))) + ((6 : K) * c₁ * c₂ * s * (v₂ : K)) + ((3 : K) * c₁ * c₂ * s) + (2 : K)) = d__2 at *
  try generalize h__d4 : ((c₁ * c₂ * s * ((v₂ : K) * (v₂ : K))) + ((2 : K) * c₁ * c₂ * s * (v₂ : K)) + (c₁ * c₂ * s) + (1 : K)) = d__4 at *
  try generalize h__d5 : ((c₁ * c₂ * s * ((v₂ : K) * (v₂ : K))) + ((2 : K) * c₁ * c₂ * s * (v₂ : K)) + (c₁ * c₂ * s) - (1 : K)) = d__5 at *
  try generalize h__d3 : (((9 : K) * s) - (2 : K)) = d__3 at *
  try generalize h__d1 : ((v₂ : K) + (1 : K)) = d__1 at *
  refine ⟨⟨by omega, by omega, by omega, by omega, by omega, by omega,
      by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
      by omega, by omega, by omega, by omega⟩,
     ⟨by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero ((by norm_num : (3 : K) ≠ 0)) (mul_ne_zero (mul_ne_zero (mul_ne_zero (hc1) hc2) hs) hv_nz1))⟩, by b1_jp,
      (by b1_om), by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero ((by norm_num : (-1 : K) ≠ 0)) (mul_ne_zero (mul_ne_zero (mul_ne_zero (hs) hv_nz1) hc2) hc2))⟩, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero ((by norm_num : (-3 : K) ≠ 0)) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (4 : K) ≠ 0)) hc2) hs) hv_nz1))⟩, by b1_jp,
      (by b1_om), by b1_jp⟩,
     ⟨⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero ((by norm_num : (-9 : K) ≠ 0)) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (16 : K) ≠ 0)) hs) hv_nz1) hv_nz1) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero ((by norm_num : (-9 : K) ≠ 0)) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (16 : K) ≠ 0)) hs) hv_nz1) hv_nz1) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero ((by norm_num : (-9 : K) ≠ 0)) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (16 : K) ≠ 0)) hs) hv_nz1) hv_nz1) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero ((by norm_num : (-3 : K) ≠ 0)) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (2 : K) ≠ 0)) hc1) hc2) hs) hv_nz1) hv_nz1)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero ((by norm_num : (-3 : K) ≠ 0)) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (2 : K) ≠ 0)) hc1) hc2) hs) hv_nz1) hv_nz1)), by b1_om, by b1_om, by b1_eq⟩,
      by b1_jp,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (3 : K) ≠ 0)) hc1) hc1) (mul_ne_zero (mul_ne_zero ((by norm_num : (8 : K) ≠ 0)) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩⟩,
     ⟨by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev⟩,
     ⟨by b1_jp, (by b1_om), by b1_jp, by b1_jp,
      by b1_jp, ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (by norm_num : (1 : K) ≠ 0)⟩, by b1_jp,
      by b1_jp, by b1_jp, (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_zto, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (27 : K) ≠ 0)) hc1) hc1) hs_nz3) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (32 : K) ≠ 0)) hs) hv_nz1) hv_nz1) hc2) hc2) hc2) hc2))⟩, by b1_jp,
      (by b1_om), by b1_jp⟩,
     ⟨⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-27 : K) ≠ 0)) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (32 : K) ≠ 0)) hs) hv_nz1) hv_nz1) hc2) hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-27 : K) ≠ 0)) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (32 : K) ≠ 0)) hs) hv_nz1) hv_nz1) hc2) hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-27 : K) ≠ 0)) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (32 : K) ≠ 0)) hs) hv_nz1) hv_nz1) hc2) hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (by norm_num : (-1 : K) ≠ 0), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (by norm_num : (-1 : K) ≠ 0), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-1 : K) ≠ 0)) hc2) hs_nz3) (hc1)), by b1_om, by b1_om, by b1_eq⟩,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp⟩⟩

set_option linter.unusedVariables false in
set_option maxHeartbeats 6000000 in
private theorem cHD2_eq1_L2_cond {K : Type u} [Field K] [CharZero K]
    (v₁ v₂ v₃ : ℤ) {c₁ c₂ s : K}
    (hc1 : c₁ ≠ 0) (hc2 : c₂ ≠ 0) (hs : s ≠ 0)
    (hv1 : v₁ = -v₂ - 2)
    (hv2 : 0 ≤ v₂)
    (hv3 : v₃ = 0)
    (hv_nz1 : ((v₂ : K) + (1 : K)) ≠ 0)
    (hs_nz1 : (((3 : K) * c₁ * c₂ * s * ((v₂ : K) * (v₂ : K))) + ((6 : K) * c₁ * c₂ * s * (v₂ : K)) + ((3 : K) * c₁ * c₂ * s) + (2 : K)) ≠ 0)
    (hs_nz2 : (((9 : K) * s) - (2 : K)) ≠ 0)
    (hs_nz3 : ((c₁ * c₂ * s * ((v₂ : K) * (v₂ : K))) + ((2 : K) * c₁ * c₂ * s * (v₂ : K)) + (c₁ * c₂ * s) + (1 : K)) ≠ 0)
    (hs_nz4 : ((c₁ * c₂ * s * ((v₂ : K) * (v₂ : K))) + ((2 : K) * c₁ * c₂ * s * (v₂ : K)) + (c₁ * c₂ * s) - (1 : K)) ≠ 0) :
    B1StepStgCond ⟨.XE (.TL), .XR, .XE (.TL), .XL, .XL, .XE (.TR), .XL, .XE (.TR), .XR, .XE (.TE 0), .XE (.TE 0), .XL, .XR, .XL, .XL, .XL⟩ (-v₂ - 2) (v₂) (0) (c₁) c₂
      ⟨0, (v₁ + v₂ + 2), (-2 * v₂ - 1), (v₁ - v₂)⟩ ⟨0, (v₁ + 1), (-v₁ - 2 * v₂ - 2), (-2 * v₂ - 2)⟩ ⟨(-v₁ - 1), 0, (-v₂), (v₁ - v₂)⟩
      ⟨⟨1, 1, [((2 : K) * (v₂ : K) * c₁ * s + (2 : K) * c₁ * s)]⟩, ⟨1, 0, [((2 : K) * (v₂ : K) * c₁ * c₂ + (2 : K) * c₁ * c₂)]⟩, ⟨1, 1, [(((-c₁ * s)) / (c₂ * c₂))]⟩, ⟨1, 0, [(((-c₁)) / (c₂))]⟩⟩
      ⟨⟨1, 0, [(-(1 : K))]⟩, ⟨1, -1, [(((-(4 : K) * (v₂ : K) * c₁ * c₂ - (4 : K) * c₁ * c₂)) / ((3 : K) * ((c₁ * c₂ * s * ((v₂ : K) * (v₂ : K))) + ((2 : K) * c₁ * c₂ * s * (v₂ : K)) + (c₁ * c₂ * s) + (1 : K))))]⟩, ⟨1, 1, [(((-(3 : K))) / ((4 : K) * ((v₂ : K) + (1 : K)) * c₂ * c₂))]⟩, ⟨1, 0, [(((-c₁)) / (c₂ * ((c₁ * c₂ * s * ((v₂ : K) * (v₂ : K))) + ((2 : K) * c₁ * c₂ * s * (v₂ : K)) + (c₁ * c₂ * s) + (1 : K))))]⟩⟩
      ⟨⟨5, 1, [(3 : K)]⟩, ⟨4, 1, [(-c₁)]⟩, ⟨5, 0, [(((2 : K)) / (c₂))]⟩, ⟨4, 0, [(((-(2 : K) * c₁)) / ((3 : K) * c₂))]⟩⟩
      ⟨(v₂ + 1), (v₁ + v₂ + 2), (-v₁ - v₂ - 1), (-v₂ - 1)⟩ ⟨(-v₂ - 1), (v₁ + v₂ + 2), (-3 * v₂ - 2), (v₁ - v₂)⟩ ⟨0, (-v₂ - 1), (-v₂), (-2 * v₂ - 2)⟩
      ⟨⟨1, 1, [(((-(2 : K) * (v₂ : K) * c₁ * c₁ * s - (2 : K) * c₁ * c₁ * s)) / (c₂))]⟩,
       ⟨1, 0, [((c₁) / (c₂ * ((c₁ * c₂ * s * ((v₂ : K) * (v₂ : K))) + ((2 : K) * c₁ * c₂ * s * (v₂ : K)) + (c₁ * c₂ * s) + (1 : K))))]⟩,
       ⟨1, 1, [(((-(2 : K) * c₁)) / (c₂))]⟩,
       ⟨1, 1, [(-(2 : K) * (v₂ : K) * c₁ * s - (2 : K) * c₁ * s)]⟩,
       ⟨1, 2, [(((-(3 : K) * c₁ * s)) / (c₂ * c₂))]⟩,
       ⟨1, 2, [(((c₁ * c₁ * s)) / (c₂ * c₂ * c₂))]⟩,
       ⟨1, 0, [(((-(2 : K) * c₁)) / (c₂ * c₂))]⟩,
       ⟨1, 0, [((((2 : K) * c₁ * c₁)) / ((3 : K) * c₂ * c₂ * ((c₁ * c₂ * s * ((v₂ : K) * (v₂ : K))) + ((2 : K) * c₁ * c₂ * s * (v₂ : K)) + (c₁ * c₂ * s) + (1 : K))))]⟩,
       ⟨1, 2, [((((6 : K) * (v₂ : K) * c₁ * c₁ * s + (6 : K) * c₁ * c₁ * s)) / (c₂))]⟩,
       ⟨1, 1, [(((-(2 : K) * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂ * ((c₁ * c₂ * s * ((v₂ : K) * (v₂ : K))) + ((2 : K) * c₁ * c₂ * s * (v₂ : K)) + (c₁ * c₂ * s) + (1 : K))))]⟩,
       ⟨1, 0, [(((-(4 : K) * (v₂ : K) * c₁ * c₁ * c₁ - (4 : K) * c₁ * c₁ * c₁)) / ((3 : K) * c₂ * ((c₁ * c₂ * s * ((v₂ : K) * (v₂ : K))) + ((2 : K) * c₁ * c₂ * s * (v₂ : K)) + (c₁ * c₂ * s) + (1 : K))))]⟩,
       ⟨1, 2, [(((-(2 : K) * (v₂ : K) * c₁ * c₁ * c₁ * s - (2 : K) * c₁ * c₁ * c₁ * s)) / (c₂ * ((c₁ * c₂ * s * ((v₂ : K) * (v₂ : K))) + ((2 : K) * c₁ * c₂ * s * (v₂ : K)) + (c₁ * c₂ * s) + (1 : K))))]⟩,
       ⟨1, 0, [(((-(4 : K) * (v₂ : K) * c₁ * c₁ - (4 : K) * c₁ * c₁)) / (((c₁ * c₂ * s * ((v₂ : K) * (v₂ : K))) + ((2 : K) * c₁ * c₂ * s * (v₂ : K)) + (c₁ * c₂ * s) + (1 : K))))]⟩,
       ⟨1, 2, [((((4 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s + (4 : K) * c₁ * c₁ * c₁ * c₁ * s)) / (c₂ * c₂ * c₂ * ((c₁ * c₂ * s * ((v₂ : K) * (v₂ : K))) + ((2 : K) * c₁ * c₂ * s * (v₂ : K)) + (c₁ * c₂ * s) + (1 : K))))]⟩,
       ⟨1, 0, [(-(2 : K) * (v₂ : K) * c₁ * c₂ - (2 : K) * c₁ * c₂)]⟩,
       ⟨1, 1, [(((-(3 : K) * c₁)) / (c₂))]⟩,
       ⟨1, -2, [(((c₂ * c₂ * c₂)) / (s * c₁ * c₁))]⟩,
       ⟨1, 0, [(((-c₁)) / ((3 : K) * ((c₁ * c₂ * s * ((v₂ : K) * (v₂ : K))) + ((2 : K) * c₁ * c₂ * s * (v₂ : K)) + (c₁ * c₂ * s) + (1 : K))))]⟩,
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
       ⟨1, 1, [(-(2 : K) * (v₂ : K) * c₁ * s - (2 : K) * c₁ * s)]⟩,
       ⟨1, 2, [(((-(6 : K) * (v₂ : K) * c₁ * c₁ * s - (6 : K) * c₁ * c₁ * s)) / (c₂))]⟩,
       ⟨1, 2, [(((c₁ * c₁ * c₁ * s)) / (c₂ * c₂ * c₂))]⟩,
       ⟨1, 2, [(((c₁ * c₁ * s)) / (c₂ * c₂))]⟩,
       ⟨1, 0, [((((2 : K) * c₁ * c₁)) / ((3 : K) * c₂ * c₂ * ((c₁ * c₂ * s * ((v₂ : K) * (v₂ : K))) + ((2 : K) * c₁ * c₂ * s * (v₂ : K)) + (c₁ * c₂ * s) + (1 : K))))]⟩,
       ⟨1, 0, [(((-(4 : K) * c₁ * c₁ * c₁)) / ((3 : K) * c₂ * c₂ * c₂ * ((c₁ * c₂ * s * ((v₂ : K) * (v₂ : K))) + ((2 : K) * c₁ * c₂ * s * (v₂ : K)) + (c₁ * c₂ * s) + (1 : K))))]⟩,
       ⟨1, 0, [(((-(6 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂ * s - (12 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂ * s - (6 : K) * c₁ * c₁ * c₁ * c₂ * s - (4 : K) * c₁ * c₁)) / ((3 : K) * c₂ * c₂ * ((c₁ * c₂ * s * ((v₂ : K) * (v₂ : K))) + ((2 : K) * c₁ * c₂ * s * (v₂ : K)) + (c₁ * c₂ * s) + (1 : K))))]⟩,
       ⟨1, 2, [(((-(2 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (4 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (2 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s)) / (c₂ * c₂ * c₂ * c₂ * ((c₁ * c₂ * s * ((v₂ : K) * (v₂ : K))) + ((2 : K) * c₁ * c₂ * s * (v₂ : K)) + (c₁ * c₂ * s) + (1 : K))))]⟩,
       ⟨1, 3, [(((-(2 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s)) / (c₂ * c₂ * c₂ * c₂ * c₂ * c₂ * ((c₁ * c₂ * s * ((v₂ : K) * (v₂ : K))) + ((2 : K) * c₁ * c₂ * s * (v₂ : K)) + (c₁ * c₂ * s) + (1 : K))))]⟩,
       ⟨1, 4, [(((-(6 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s - (12 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s - (6 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s)) / (c₂ * c₂ * c₂ * c₂ * c₂ * c₂ * ((c₁ * c₂ * s * ((v₂ : K) * (v₂ : K))) + ((2 : K) * c₁ * c₂ * s * (v₂ : K)) + (c₁ * c₂ * s) + (1 : K))))]⟩,
       ⟨1, 3, [((((6 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s + (12 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s + (6 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s)) / (c₂ * c₂ * c₂ * c₂ * c₂ * ((c₁ * c₂ * s * ((v₂ : K) * (v₂ : K))) + ((2 : K) * c₁ * c₂ * s * (v₂ : K)) + (c₁ * c₂ * s) + (1 : K))))]⟩,
       ⟨1, 3, [(((-(2 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s)) / (c₂ * c₂ * c₂ * c₂ * c₂ * ((c₁ * c₂ * s * ((v₂ : K) * (v₂ : K))) + ((2 : K) * c₁ * c₂ * s * (v₂ : K)) + (c₁ * c₂ * s) + (1 : K))))]⟩,
       ⟨1, 3, [(((-(2 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s)) / (c₂ * c₂ * c₂ * c₂ * c₂ * ((c₁ * c₂ * s * ((v₂ : K) * (v₂ : K))) + ((2 : K) * c₁ * c₂ * s * (v₂ : K)) + (c₁ * c₂ * s) + (1 : K))))]⟩,
       ⟨1, 1, [(-(3 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * s * s - (6 : K) * (v₂ : K) * c₁ * c₁ * s * s - (3 : K) * c₁ * c₁ * s * s)]⟩,
       ⟨1, 0, [((3 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₂ * s + (6 : K) * (v₂ : K) * c₁ * c₂ * s + (3 : K) * c₁ * c₂ * s)]⟩,
       ⟨1, 0, [(((-c₂)) / (c₁))]⟩,
       ⟨1, -1, [(((-(1 : K))) / ((3 : K) * c₁ * c₁ * s * s * ((v₂ : K) + (1 : K)) * ((v₂ : K) + (1 : K))))]⟩,
       ⟨1, 0, [(((1 : K)) / ((3 : K) * c₁ * c₂ * s * ((v₂ : K) + (1 : K)) * ((v₂ : K) + (1 : K))))]⟩,
       ⟨1, 0, [(((-c₁)) / (c₂))]⟩,
       ⟨⟨1, 0, [(((2 : K)) / ((3 : K) * c₁ * s * ((v₂ : K) + (1 : K))))]⟩, ⟨1, 0, [(((-(2 : K))) / ((3 : K) * s * ((v₂ : K) + (1 : K))))]⟩, ⟨1, 1, [(((1 : K)) / (c₁ * s * c₂ * c₂ * ((v₂ : K) + (1 : K)) * ((v₂ : K) + (1 : K))))]⟩, ⟨1, 1, [(((-(1 : K))) / (s * c₂ * c₂ * ((v₂ : K) + (1 : K)) * ((v₂ : K) + (1 : K))))]⟩⟩,
       ⟨⟨1, 1, [(-(3 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * s * s - (6 : K) * (v₂ : K) * c₁ * c₁ * s * s - (3 : K) * c₁ * c₁ * s * s)]⟩, ⟨1, -1, [((3 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₂ * c₂ * s + (6 : K) * (v₂ : K) * c₁ * c₂ * c₂ * s + (3 : K) * c₁ * c₂ * c₂ * s)]⟩, ⟨1, 2, [(((c₁ * c₁ * s)) / (c₂ * c₂ * c₂))]⟩, ⟨1, 0, [(((-c₁)) / (c₂))]⟩⟩,
       ⟨⟨1, 0, [((3 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₂ * s + (6 : K) * (v₂ : K) * c₁ * c₂ * s + (3 : K) * c₁ * c₂ * s)]⟩, ⟨1, 0, [(((-(v₂ : K) * (v₂ : K) * c₁ * c₁ * c₂ * s - (2 : K) * (v₂ : K) * c₁ * c₁ * c₂ * s - c₁ * c₁ * c₂ * s)) / (((c₁ * c₂ * s * ((v₂ : K) * (v₂ : K))) + ((2 : K) * c₁ * c₂ * s * (v₂ : K)) + (c₁ * c₂ * s) + (1 : K))))]⟩, ⟨1, 0, [(((2 : K)) / (c₂))]⟩, ⟨1, 0, [(((-(2 : K) * c₁)) / ((3 : K) * c₂ * ((c₁ * c₂ * s * ((v₂ : K) * (v₂ : K))) + ((2 : K) * c₁ * c₂ * s * (v₂ : K)) + (c₁ * c₂ * s) + (1 : K))))]⟩⟩⟩ := by
  dsimp (config := { zeta := true, beta := true, iota := true, proj := true }) only [B1StepStgCond]
  try generalize h__d2 : (((3 : K) * c₁ * c₂ * s * ((v₂ : K) * (v₂ : K))) + ((6 : K) * c₁ * c₂ * s * (v₂ : K)) + ((3 : K) * c₁ * c₂ * s) + (2 : K)) = d__2 at *
  try generalize h__d4 : ((c₁ * c₂ * s * ((v₂ : K) * (v₂ : K))) + ((2 : K) * c₁ * c₂ * s * (v₂ : K)) + (c₁ * c₂ * s) + (1 : K)) = d__4 at *
  try generalize h__d5 : ((c₁ * c₂ * s * ((v₂ : K) * (v₂ : K))) + ((2 : K) * c₁ * c₂ * s * (v₂ : K)) + (c₁ * c₂ * s) - (1 : K)) = d__5 at *
  try generalize h__d3 : (((9 : K) * s) - (2 : K)) = d__3 at *
  try generalize h__d1 : ((v₂ : K) + (1 : K)) = d__1 at *
  refine ⟨⟨by omega, by omega, by omega, by omega, by omega, by omega,
      by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
      by omega, by omega, by omega, by omega⟩,
     ⟨by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-3 : K) ≠ 0)) hc1) hs) (mul_ne_zero (hc2) hc2))⟩, by b1_jp,
      (by b1_om), by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero ((by norm_num : (-2 : K) ≠ 0)) hc1) (mul_ne_zero (hc2) hc2))⟩, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-4 : K) ≠ 0)) hv_nz1) hc1) hc1) (hs_nz3))⟩, by b1_jp,
      (by b1_om), by b1_jp⟩,
     ⟨⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (4 : K) ≠ 0)) hs) hv_nz1) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2) hs_nz3)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (4 : K) ≠ 0)) hs) hv_nz1) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2) hs_nz3)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (4 : K) ≠ 0)) hs) hv_nz1) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2) hs_nz3)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (6 : K) ≠ 0)) hs) hv_nz1) hc1) hc1) (hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (6 : K) ≠ 0)) hs) hv_nz1) hc1) hc1) (hc2)), by b1_om, by b1_om, by b1_eq⟩,
      by b1_jp,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (2 : K) ≠ 0)) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (3 : K) ≠ 0)) hc2) hc2) hs_nz3)), by b1_om, by b1_om, by b1_eq⟩⟩,
     ⟨by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev⟩,
     ⟨by b1_jp, ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-2 : K) ≠ 0)) hc1) hs) hv_nz1⟩, by b1_jp, by b1_jp,
      by b1_jp, (by b1_om), by b1_jp,
      by b1_jp, by b1_jp, ⟨by b1_om, by b1_om, by b1_om, by b1_zto, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-2 : K) ≠ 0)) hc1) hc1) hs_nz1) (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (3 : K) ≠ 0)) hc2) hc2) hs_nz3))⟩, by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_zto, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-2 : K) ≠ 0)) hs) hs) hv_nz1) hv_nz1) hc1) hc1) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2) hc2) hs_nz3))⟩, by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp⟩,
     ⟨⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (2 : K) ≠ 0)) hs) hc1) hc1) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2) hc2) hc2) hc2) hs_nz3)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (2 : K) ≠ 0)) hs) hc1) hc1) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2) hc2) hc2) hc2) hs_nz3)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (2 : K) ≠ 0)) hs) hc1) hc1) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2) hc2) hc2) hc2) hs_nz3)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-3 : K) ≠ 0)) hc1) hc1) hs) hs) hv_nz1) hv_nz1, by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (3 : K) ≠ 0)) hc1) hc2) hs) hv_nz1) hv_nz1, by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero ((by norm_num : (-1 : K) ≠ 0)) hc2) (hc1)), by b1_om, by b1_om, by b1_eq⟩,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp⟩⟩

set_option linter.unusedVariables false in
set_option maxHeartbeats 2400000 in
private theorem cHD2_eq1_L3_cond {K : Type u} [Field K] [CharZero K]
    (v₁ v₂ v₃ : ℤ) {c₁ c₂ s : K}
    (hc1 : c₁ ≠ 0) (hc2 : c₂ ≠ 0) (hs : s ≠ 0)
    (hv1 : v₁ = -v₂ - 2)
    (hv2 : 0 ≤ v₂)
    (hv3 : v₃ = 0)
    (hv_nz1 : ((v₂ : K) + (1 : K)) ≠ 0)
    (hs_nz1 : (((3 : K) * c₁ * c₂ * s * ((v₂ : K) * (v₂ : K))) + ((6 : K) * c₁ * c₂ * s * (v₂ : K)) + ((3 : K) * c₁ * c₂ * s) + (2 : K)) ≠ 0)
    (hs_nz2 : (((9 : K) * s) - (2 : K)) ≠ 0)
    (hs_nz3 : ((c₁ * c₂ * s * ((v₂ : K) * (v₂ : K))) + ((2 : K) * c₁ * c₂ * s * (v₂ : K)) + (c₁ * c₂ * s) + (1 : K)) ≠ 0)
    (hs_nz4 : ((c₁ * c₂ * s * ((v₂ : K) * (v₂ : K))) + ((2 : K) * c₁ * c₂ * s * (v₂ : K)) + (c₁ * c₂ * s) - (1 : K)) ≠ 0) :
    B1StepStgCond ⟨.XE (.TL), .XR, .XE (.TL), .XL, .XL, .XE (.TR), .XL, .XE (.TL), .XR, .XE (.TE 0), .XE (.TE 0), .XL, .XE (.TE 0), .XL, .XL, .XL⟩ (-v₂ - 2) (v₂) (0) (c₁) c₂
      ⟨0, (v₁ + 1), (-v₂), (v₁ - v₂)⟩ ⟨0, (2 * v₁ + 2), 1, (2 * v₁ + 2)⟩ ⟨0, (-v₂ - 1), (-v₂), (-2 * v₂ - 2)⟩
      ⟨⟨1, 1, [((v₂ : K) * c₁ * s + c₁ * s)]⟩, ⟨1, 1, [(((-(2 : K) * (v₂ : K) * c₁ * c₁ * s - (2 : K) * c₁ * c₁ * s)) / ((3 : K)))]⟩, ⟨1, 0, [(((1 : K)) / ((2 : K) * c₂))]⟩, ⟨1, 0, [(((-c₁)) / ((3 : K) * c₂))]⟩⟩
      ⟨⟨1, 0, [(-(1 : K))]⟩, ⟨1, 0, [((((3 : K) * (v₂ : K) * c₁ * c₁ * s + (3 : K) * c₁ * c₁ * s)) / ((8 : K)))]⟩, ⟨1, 0, [((((v₂ : K) * (v₂ : K) * c₁ * c₂ * s + (2 : K) * (v₂ : K) * c₁ * c₂ * s + c₁ * c₂ * s + (1 : K))) / (c₁ * c₂ * s * ((v₂ : K) + (1 : K))))]⟩, ⟨1, 0, [(((-(3 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₂ * s - (6 : K) * (v₂ : K) * c₁ * c₁ * c₂ * s - (3 : K) * c₁ * c₁ * c₂ * s - (3 : K) * c₁)) / ((8 : K) * c₂))]⟩⟩
      ⟨⟨1, 0, [((3 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₂ * s + (6 : K) * (v₂ : K) * c₁ * c₂ * s + (3 : K) * c₁ * c₂ * s)]⟩, ⟨1, 0, [(((-(v₂ : K) * (v₂ : K) * c₁ * c₁ * c₂ * s - (2 : K) * (v₂ : K) * c₁ * c₁ * c₂ * s - c₁ * c₁ * c₂ * s)) / (((c₁ * c₂ * s * ((v₂ : K) * (v₂ : K))) + ((2 : K) * c₁ * c₂ * s * (v₂ : K)) + (c₁ * c₂ * s) + (1 : K))))]⟩, ⟨1, 0, [(((2 : K)) / (c₂))]⟩, ⟨1, 0, [(((-(2 : K) * c₁)) / ((3 : K) * c₂ * ((c₁ * c₂ * s * ((v₂ : K) * (v₂ : K))) + ((2 : K) * c₁ * c₂ * s * (v₂ : K)) + (c₁ * c₂ * s) + (1 : K))))]⟩⟩
      ⟨0, (v₁ + 1), (-v₂), (v₁ - v₂)⟩ ⟨0, (v₁ + v₂ + 2), (-2 * v₂ - 1), (v₁ - v₂)⟩ ⟨0, (v₁ + 1), (-v₂), (v₁ - v₂)⟩
      ⟨⟨1, 1, [(((-(v₂ : K) * c₁ * c₁ * s - c₁ * c₁ * s)) / ((3 : K) * c₂))]⟩,
       ⟨1, 0, [((((3 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₂ * s + (6 : K) * (v₂ : K) * c₁ * c₁ * c₂ * s + (3 : K) * c₁ * c₁ * c₂ * s + (3 : K) * c₁)) / ((8 : K) * c₂))]⟩,
       ⟨1, 0, [(((-(2 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * s - (4 : K) * (v₂ : K) * c₁ * c₁ * s - (2 : K) * c₁ * c₁ * s)) / (((c₁ * c₂ * s * ((v₂ : K) * (v₂ : K))) + ((2 : K) * c₁ * c₂ * s * (v₂ : K)) + (c₁ * c₂ * s) + (1 : K))))]⟩,
       ⟨1, 1, [(-(v₂ : K) * c₁ * s - c₁ * s)]⟩,
       ⟨1, 0, [((((3 : K) * (v₂ : K) * (v₂ : K) * c₁ * s + (6 : K) * (v₂ : K) * c₁ * s + (3 : K) * c₁ * s)) / ((2 : K)))]⟩,
       ⟨1, 1, [(((-(2 : K) * c₁)) / ((3 : K) * c₂ * c₂))]⟩,
       ⟨1, 0, [(((-(2 : K) * c₁)) / ((3 : K) * c₂ * c₂))]⟩,
       ⟨1, 0, [(((c₁ * c₁)) / ((4 : K) * c₂ * c₂))]⟩,
       ⟨1, 1, [((v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * s * s + (3 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * s * s + (3 : K) * (v₂ : K) * c₁ * c₁ * c₁ * s * s + c₁ * c₁ * c₁ * s * s)]⟩,
       ⟨1, 0, [(((-(v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s - (2 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s - c₁ * c₁ * c₁ * c₁ * s)) / ((4 : K) * c₂ * c₂))]⟩,
       ⟨1, 1, [((((v₂ : K) * c₁ * c₁ * c₁ * c₁ * s + c₁ * c₁ * c₁ * c₁ * s)) / ((6 : K) * c₂ * c₂))]⟩,
       ⟨1, 1, [(((-(3 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s * s - (9 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s * s - (9 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s * s - (3 : K) * c₁ * c₁ * c₁ * c₁ * s * s)) / ((8 : K)))]⟩,
       ⟨1, 0, [((((3 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s * s + (9 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s * s + (9 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s * s + (3 : K) * c₁ * c₁ * c₁ * c₁ * s * s)) / ((8 : K)))]⟩,
       ⟨1, 1, [((((v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s + (3 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s + (3 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s + c₁ * c₁ * c₁ * c₁ * c₁ * s * s)) / ((4 : K) * c₂ * c₂))]⟩,
       ⟨1, 1, [((((2 : K) * (v₂ : K) * c₁ * c₁ * s + (2 : K) * c₁ * c₁ * s)) / ((3 : K)))]⟩,
       ⟨1, 0, [(-(v₂ : K) * (v₂ : K) * c₁ * c₁ * s - (2 : K) * (v₂ : K) * c₁ * c₁ * s - c₁ * c₁ * s)]⟩,
       ⟨1, -1, [(((-(3 : K) * c₂ * c₂)) / ((2 : K) * c₁))]⟩,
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
       ⟨1, 0, [((((3 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * s + (6 : K) * (v₂ : K) * c₁ * c₁ * s + (3 : K) * c₁ * c₁ * s)) / ((2 : K)))]⟩,
       ⟨1, 0, [((((3 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₂ * s + (6 : K) * (v₂ : K) * c₁ * c₂ * s + (3 : K) * c₁ * c₂ * s)) / ((2 : K)))]⟩,
       ⟨1, 0, [((((3 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂ * s * s + (12 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂ * s * s + (18 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂ * s * s + (12 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂ * s * s + (3 : K) * c₁ * c₁ * c₁ * c₂ * s * s)) / ((2 : K)))]⟩,
       ⟨1, 1, [(((-(2 : K) * c₁ * c₁)) / ((3 : K) * c₂ * c₂))]⟩,
       ⟨1, 1, [(((-(2 : K) * c₁)) / ((3 : K) * c₂))]⟩,
       ⟨1, 0, [(((c₁ * c₁)) / ((4 : K) * c₂ * c₂))]⟩,
       ⟨1, 0, [(((-c₁ * c₁ * c₁)) / ((6 : K) * c₂ * c₂ * c₂))]⟩,
       ⟨1, 0, [(((-(5 : K) * c₁ * c₁)) / ((12 : K) * c₂ * c₂))]⟩,
       ⟨1, 1, [(((c₁ * c₁ * c₁ * c₁)) / ((6 : K) * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 1, [((((v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s + (2 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s + c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s)) / ((6 : K) * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 1, [((((v₂ : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ * s * s + (4 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ * s * s + (6 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ * s * s - (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s + (4 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ * s * s - (2 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s + c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ * s * s - c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s)) / ((4 : K) * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 1, [(((-(v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s - (2 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s - c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s)) / ((6 : K) * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 1, [((((v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s + (2 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s + c₁ * c₁ * c₁ * c₁ * c₁ * s)) / ((6 : K) * c₂ * c₂ * c₂))]⟩,
       ⟨1, 1, [((((v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s + (2 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s + c₁ * c₁ * c₁ * c₁ * c₁ * s)) / ((6 : K) * c₂ * c₂ * c₂))]⟩,
       ⟨1, 0, [(((-(3 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₂ * s - (6 : K) * (v₂ : K) * c₁ * c₂ * s - (3 : K) * c₁ * c₂ * s + (3 : K))) / ((2 : K)))]⟩,
       ⟨1, 0, [(1 : K)]⟩,
       ⟨1, 0, [(((-c₂)) / (c₁))]⟩,
       ⟨1, 0, [(((-(2 : K))) / ((3 : K) * ((c₁ * c₂ * s * ((v₂ : K) * (v₂ : K))) + ((2 : K) * c₁ * c₂ * s * (v₂ : K)) + (c₁ * c₂ * s) - (1 : K))))]⟩,
       ⟨1, 0, [(1 : K)]⟩,
       ⟨1, 0, [(((-c₁)) / (c₂))]⟩,
       ⟨⟨1, 1, [((((2 : K) * (v₂ : K) * c₁ * s + (2 : K) * c₁ * s)) / ((3 : K) * ((c₁ * c₂ * s * ((v₂ : K) * (v₂ : K))) + ((2 : K) * c₁ * c₂ * s * (v₂ : K)) + (c₁ * c₂ * s) - (1 : K))))]⟩, ⟨1, 1, [((((2 : K) * (v₂ : K) * c₁ * c₁ * s + (2 : K) * c₁ * c₁ * s)) / ((3 : K)))]⟩, ⟨1, 0, [(((-(v₂ : K) * (v₂ : K) * c₁ * s - (2 : K) * (v₂ : K) * c₁ * s - c₁ * s)) / (((c₁ * c₂ * s * ((v₂ : K) * (v₂ : K))) + ((2 : K) * c₁ * c₂ * s * (v₂ : K)) + (c₁ * c₂ * s) - (1 : K))))]⟩, ⟨1, 0, [(-(v₂ : K) * (v₂ : K) * c₁ * c₁ * s - (2 : K) * (v₂ : K) * c₁ * c₁ * s - c₁ * c₁ * s)]⟩⟩,
       ⟨⟨1, 0, [(((-(3 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₂ * s - (6 : K) * (v₂ : K) * c₁ * c₂ * s - (3 : K) * c₁ * c₂ * s + (3 : K))) / ((2 : K)))]⟩, ⟨1, -1, [(((-(9 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₂ * c₂ * s - (18 : K) * (v₂ : K) * c₁ * c₂ * c₂ * s - (9 : K) * c₁ * c₂ * c₂ * s + (9 : K) * c₂)) / ((4 : K)))]⟩, ⟨1, 1, [(((-(2 : K) * c₁)) / ((3 : K) * c₂ * c₂))]⟩, ⟨1, 0, [(((-c₁)) / (c₂))]⟩⟩,
       ⟨⟨1, 0, [(1 : K)]⟩, ⟨1, 0, [(((-(3 : K) * c₁)) / ((8 : K)))]⟩, ⟨1, 0, [(((2 : K)) / ((3 : K) * c₂))]⟩, ⟨1, 0, [(((-c₁)) / ((4 : K) * c₂))]⟩⟩⟩ := by
  dsimp (config := { zeta := true, beta := true, iota := true, proj := true }) only [B1StepStgCond]
  try generalize h__d2 : (((3 : K) * c₁ * c₂ * s * ((v₂ : K) * (v₂ : K))) + ((6 : K) * c₁ * c₂ * s * (v₂ : K)) + ((3 : K) * c₁ * c₂ * s) + (2 : K)) = d__2 at *
  try generalize h__d4 : ((c₁ * c₂ * s * ((v₂ : K) * (v₂ : K))) + ((2 : K) * c₁ * c₂ * s * (v₂ : K)) + (c₁ * c₂ * s) + (1 : K)) = d__4 at *
  try generalize h__d5 : ((c₁ * c₂ * s * ((v₂ : K) * (v₂ : K))) + ((2 : K) * c₁ * c₂ * s * (v₂ : K)) + (c₁ * c₂ * s) - (1 : K)) = d__5 at *
  try generalize h__d3 : (((9 : K) * s) - (2 : K)) = d__3 at *
  try generalize h__d1 : ((v₂ : K) + (1 : K)) = d__1 at *
  refine ⟨⟨by omega, by omega, by omega, by omega, by omega, by omega,
      by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
      by omega, by omega, by omega, by omega⟩,
     ⟨by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (3 : K) ≠ 0)) hc1) hs) hv_nz1) hv_nz1) ((by norm_num : (2 : K) ≠ 0)))⟩, by b1_jp,
      (by b1_om), by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero ((by norm_num : (-2 : K) ≠ 0)) hc1) (mul_ne_zero (mul_ne_zero ((by norm_num : (3 : K) ≠ 0)) hc2) hc2))⟩, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (3 : K) ≠ 0)) hs) hs) hv_nz1) hv_nz1) hv_nz1) hc1) hc1) hc1) hc1) ((by norm_num : (8 : K) ≠ 0)))⟩, by b1_jp,
      (by b1_om), by b1_jp⟩,
     ⟨⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hs) hs) hv_nz1) hv_nz1) hv_nz1) hc1) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero ((by norm_num : (4 : K) ≠ 0)) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hs) hs) hv_nz1) hv_nz1) hv_nz1) hc1) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero ((by norm_num : (4 : K) ≠ 0)) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hs) hs) hv_nz1) hv_nz1) hv_nz1) hc1) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero ((by norm_num : (4 : K) ≠ 0)) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hs) hs) hc1) hc1) hc1) hv_nz1) hv_nz1) hv_nz1, by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hs) hs) hc1) hc1) hc1) hv_nz1) hv_nz1) hv_nz1, by b1_om, by b1_om, by b1_eq⟩,
      by b1_jp,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (hc1) hc1) (mul_ne_zero (mul_ne_zero ((by norm_num : (4 : K) ≠ 0)) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩⟩,
     ⟨by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev⟩,
     ⟨by b1_jp, ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (3 : K) ≠ 0)) hc1) hc2) hs) hv_nz1) hv_nz1) ((by norm_num : (2 : K) ≠ 0)))⟩, by b1_jp, by b1_jp,
      by b1_jp, (by b1_om), by b1_jp,
      by b1_jp, by b1_jp, ⟨by b1_om, by b1_om, by b1_om, by b1_zto, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-5 : K) ≠ 0)) hc1) hc1) (mul_ne_zero (mul_ne_zero ((by norm_num : (12 : K) ≠ 0)) hc2) hc2))⟩, by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_zto, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (6 : K) ≠ 0)) hc2) hc2) hc2) hc2))⟩, by b1_jp,
      (by b1_om), by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_zto, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hv_nz1) hv_nz1) hs) hc1) hc1) hc1) hc1) hc1) hc1) hs_nz4) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (4 : K) ≠ 0)) hc2) hc2) hc2) hc2))⟩, by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp⟩,
     ⟨⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-1 : K) ≠ 0)) hs) hv_nz1) hv_nz1) hc1) hc1) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (6 : K) ≠ 0)) hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-1 : K) ≠ 0)) hs) hv_nz1) hv_nz1) hc1) hc1) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (6 : K) ≠ 0)) hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-1 : K) ≠ 0)) hs) hv_nz1) hv_nz1) hc1) hc1) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (6 : K) ≠ 0)) hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero ((by norm_num : (-3 : K) ≠ 0)) hs_nz4) ((by norm_num : (2 : K) ≠ 0))), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (by norm_num : (1 : K) ≠ 0), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero ((by norm_num : (-1 : K) ≠ 0)) hc2) (hc1)), by b1_om, by b1_om, by b1_eq⟩,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp⟩⟩

set_option linter.unusedVariables false in
set_option maxHeartbeats 2400000 in
private theorem cHD2_eq1_R0_cond {K : Type u} [Field K] [CharZero K]
    (v₁ v₂ v₃ : ℤ) {c₁ c₂ s : K}
    (hc1 : c₁ ≠ 0) (hc2 : c₂ ≠ 0) (hs : s ≠ 0)
    (hv1 : v₁ = -v₂ - 2)
    (hv2 : 0 ≤ v₂)
    (hv3 : v₃ = 0)
    (hv_nz1 : ((v₂ : K) + (1 : K)) ≠ 0)
    (hs_nz1 : (((3 : K) * c₁ * c₂ * s * ((v₂ : K) * (v₂ : K))) + ((6 : K) * c₁ * c₂ * s * (v₂ : K)) + ((3 : K) * c₁ * c₂ * s) + (2 : K)) ≠ 0)
    (hs_nz2 : (((9 : K) * s) - (2 : K)) ≠ 0)
    (hs_nz3 : ((c₁ * c₂ * s * ((v₂ : K) * (v₂ : K))) + ((2 : K) * c₁ * c₂ * s * (v₂ : K)) + (c₁ * c₂ * s) + (1 : K)) ≠ 0)
    (hs_nz4 : ((c₁ * c₂ * s * ((v₂ : K) * (v₂ : K))) + ((2 : K) * c₁ * c₂ * s * (v₂ : K)) + (c₁ * c₂ * s) - (1 : K)) ≠ 0) :
    B1StepStgCond ⟨.XE (.TL), .XR, .XE (.TL), .XL, .XL, .XE (.TR), .XL, .XL, .XR, .XE (.TE 0), .XE (.TE 0), .XL, .XR, .XL, .XL, .XL⟩ (-v₂ - 2) (v₂) (0) (c₁) c₂
      ⟨(-v₁ - 1), 0, (-v₂), (v₁ - v₂)⟩ ⟨(-v₁ - 1), 0, (-v₂), (v₁ - v₂)⟩ ⟨(-v₁ - 1), 0, (-v₂), (v₁ - v₂)⟩
      ⟨⟨5, 1, [(2 : K)]⟩, ⟨4, 1, [(-c₁)]⟩, ⟨5, 0, [(((1 : K)) / (c₂))]⟩, ⟨4, 0, [(((-c₁)) / ((2 : K) * c₂))]⟩⟩
      ⟨⟨5, 1, [(3 : K)]⟩, ⟨4, 1, [(((-(3 : K) * c₁)) / ((2 : K)))]⟩, ⟨5, 0, [(((1 : K)) / (c₂))]⟩, ⟨4, 0, [(((-c₁)) / ((2 : K) * c₂))]⟩⟩
      ⟨⟨5, 1, [(3 : K)]⟩, ⟨4, 1, [(-c₁)]⟩, ⟨5, 0, [(((2 : K)) / (c₂))]⟩, ⟨4, 0, [(((-(2 : K) * c₁)) / ((3 : K) * c₂))]⟩⟩
      ⟨(-2 * v₁ - 2), (-v₁ - 1), (-v₁ - v₂ - 1), (-v₂ - 1)⟩ ⟨0, (v₁ + v₂ + 2), (-2 * v₂ - 1), (v₁ - v₂)⟩ ⟨0, (v₁ + 1), (-v₂), (v₁ - v₂)⟩
      ⟨⟨4, 1, [(((-c₁)) / (c₂))]⟩,
       ⟨4, 1, [(((-(3 : K) * c₁)) / ((2 : K) * c₂))]⟩,
       ⟨4, 1, [(((-(2 : K) * c₁)) / (c₂))]⟩,
       ⟨4, 2, [(6 : K)]⟩,
       ⟨4, 1, [(((3 : K)) / (c₂)), (((-(2 : K) * c₁)) / (c₂))]⟩,
       ⟨4, 1, [(((-(4 : K) * c₁)) / ((3 : K) * c₂ * c₂))]⟩,
       ⟨4, 0, [(((-c₁)) / (c₂ * c₂)), ((((2 : K) * c₁ * c₁)) / ((3 : K) * c₂ * c₂))]⟩,
       ⟨4, 0, [(((c₁ * c₁)) / ((3 : K) * c₂ * c₂))]⟩,
       ⟨4, 3, [(((-(9 : K) * c₁)) / (c₂))]⟩,
       ⟨4, 1, [(((-c₁ * c₁ * c₁)) / ((2 : K) * c₂ * c₂ * c₂))]⟩,
       ⟨4, 2, [(((-c₁ * c₁ * c₁)) / (c₂ * c₂))]⟩,
       ⟨4, 3, [((((3 : K) * c₁ * c₁)) / (c₂))]⟩,
       ⟨4, 2, [(((-(9 : K) * c₁ * c₁)) / ((4 : K) * c₂)), (((-(3 : K) * c₁ * c₁ * c₁)) / ((2 : K) * c₂))]⟩,
       ⟨4, 3, [(((-(3 : K) * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂))]⟩,
       ⟨4, 2, [(-(3 : K) * c₁)]⟩,
       ⟨4, 1, [(((-(3 : K) * c₁)) / ((2 : K) * c₂))]⟩,
       ⟨4, -1, [(((-(3 : K) * c₂ * c₂)) / ((4 : K) * c₁)), (((-c₂ * c₂)) / ((2 : K)))]⟩,
       ⟨4, 0, [(((-c₁)) / ((3 : K)))]⟩,
       ⟨4, 0, [(1 : K), (((-(2 : K) * c₁)) / ((3 : K)))]⟩,
       ⟨4, 0, [(1 : K), ((((2 : K) * c₁)) / ((3 : K)))]⟩,
       ⟨4, 0, [(1 : K), (((-(2 : K) * c₁)) / ((3 : K)))]⟩,
       ⟨4, 0, [c₁, ((((2 : K) * (v₂ : K) * c₁ * c₁ + (4 : K) * c₁ * c₁)) / ((3 : K))), ((((2 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ + (10 : K) * (v₂ : K) * c₁ * c₁ * c₁ + (12 : K) * c₁ * c₁ * c₁)) / ((9 : K))), ((((4 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (36 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (104 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (96 : K) * c₁ * c₁ * c₁ * c₁)) / ((81 : K)))]⟩,
       ⟨1, 0, [c₂]⟩,
       ⟨1, 0, [(1 : K)]⟩,
       ⟨4, 0, [c₁, (((-(2 : K) * (v₂ : K) * c₁ * c₁ - (4 : K) * c₁ * c₁)) / ((3 : K))), ((((2 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ + (10 : K) * (v₂ : K) * c₁ * c₁ * c₁ + (12 : K) * c₁ * c₁ * c₁)) / ((9 : K))), (((-(4 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (36 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (104 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (96 : K) * c₁ * c₁ * c₁ * c₁)) / ((81 : K)))]⟩,
       ⟨4, 0, [c₂, ((((2 : K) * (v₂ : K) * c₁ * c₂)) / ((3 : K))), ((((2 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₂ - (2 : K) * (v₂ : K) * c₁ * c₁ * c₂)) / ((9 : K))), ((((4 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂ - (12 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂ + (8 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂)) / ((81 : K)))]⟩,
       ⟨1, 0, [(1 : K)]⟩,
       ⟨4, 0, [c₁, ((((2 : K) * (v₂ : K) * c₁ * c₁ + (4 : K) * c₁ * c₁)) / ((3 : K))), ((((2 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ + (10 : K) * (v₂ : K) * c₁ * c₁ * c₁ + (12 : K) * c₁ * c₁ * c₁)) / ((9 : K))), ((((4 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (36 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (104 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (96 : K) * c₁ * c₁ * c₁ * c₁)) / ((81 : K)))]⟩,
       ⟨4, 0, [c₂, (((-(2 : K) * (v₂ : K) * c₁ * c₂)) / ((3 : K))), ((((2 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₂ - (2 : K) * (v₂ : K) * c₁ * c₁ * c₂)) / ((9 : K))), (((-(4 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂ + (12 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂ - (8 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂)) / ((81 : K)))]⟩,
       ⟨4, 0, [(1 : K)]⟩,
       ⟨4, 1, [((((3 : K) * c₁)) / (c₂)), ((((2 : K) * (v₂ : K) * c₁ * c₁ + (2 : K) * c₁ * c₁)) / (c₂)), ((((2 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ + (6 : K) * (v₂ : K) * c₁ * c₁ * c₁ + (4 : K) * c₁ * c₁ * c₁)) / ((3 : K) * c₂)), ((((4 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (24 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (44 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (24 : K) * c₁ * c₁ * c₁ * c₁)) / ((27 : K) * c₂))]⟩,
       ⟨1, 1, [(3 : K)]⟩,
       ⟨1, 2, [((((9 : K) * c₁)) / ((2 : K) * c₂))]⟩,
       ⟨4, 1, [(((-(4 : K) * c₁ * c₁)) / ((3 : K) * c₂ * c₂)), ((((8 : K) * (v₂ : K) * c₁ * c₁ * c₁ + (16 : K) * c₁ * c₁ * c₁)) / ((9 : K) * c₂ * c₂)), (((-(8 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (40 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (48 : K) * c₁ * c₁ * c₁ * c₁)) / ((27 : K) * c₂ * c₂)), ((((16 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (144 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (416 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (384 : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / ((243 : K) * c₂ * c₂))]⟩,
       ⟨4, 1, [(((-(4 : K) * c₁)) / ((3 : K) * c₂)), (((-(8 : K) * (v₂ : K) * c₁ * c₁)) / ((9 : K) * c₂)), (((-(8 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ + (8 : K) * (v₂ : K) * c₁ * c₁ * c₁)) / ((27 : K) * c₂)), (((-(16 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (48 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (32 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁)) / ((243 : K) * c₂))]⟩,
       ⟨4, 0, [(((c₁ * c₁)) / ((3 : K) * c₂ * c₂))]⟩,
       ⟨4, 0, [(((-c₁ * c₁ * c₁)) / ((3 : K) * c₂ * c₂ * c₂)), ((((2 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (2 : K) * c₁ * c₁ * c₁ * c₁)) / ((9 : K) * c₂ * c₂ * c₂)), (((-(2 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (2 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / ((27 : K) * c₂ * c₂ * c₂)), ((((4 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (4 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / ((243 : K) * c₂ * c₂ * c₂))]⟩,
       ⟨4, 0, [(((-(2 : K) * c₁ * c₁)) / ((3 : K) * c₂ * c₂)), (((-(2 : K) * (v₂ : K) * c₁ * c₁ * c₁ - (2 : K) * c₁ * c₁ * c₁)) / ((3 : K) * c₂ * c₂)), (((-(2 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (6 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (4 : K) * c₁ * c₁ * c₁ * c₁)) / ((9 : K) * c₂ * c₂)), (((-(4 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (24 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (44 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (24 : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / ((81 : K) * c₂ * c₂))]⟩,
       ⟨4, 1, [((((4 : K) * c₁ * c₁ * c₁ * c₁)) / ((9 : K) * c₂ * c₂ * c₂ * c₂)), ((((8 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / ((27 : K) * c₂ * c₂ * c₂ * c₂)), (((-(8 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (24 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (48 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / ((81 : K) * c₂ * c₂ * c₂ * c₂)), ((((16 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (144 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (32 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (192 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / ((729 : K) * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨4, 2, [((((2 : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / ((3 : K) * c₂ * c₂ * c₂ * c₂ * c₂)), (((-(4 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (8 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / ((9 : K) * c₂ * c₂ * c₂ * c₂ * c₂)), ((((4 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (20 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (24 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / ((27 : K) * c₂ * c₂ * c₂ * c₂ * c₂)), (((-(8 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (72 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (208 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (192 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / ((243 : K) * c₂ * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨4, 2, [(((-(4 : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / ((3 : K) * c₂ * c₂ * c₂ * c₂ * c₂)), (((-(16 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (8 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / ((9 : K) * c₂ * c₂ * c₂ * c₂ * c₂)), (((-(16 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (64 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (64 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / ((27 : K) * c₂ * c₂ * c₂ * c₂ * c₂)), (((-(32 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (480 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (736 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (192 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / ((243 : K) * c₂ * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨4, 2, [(((-(2 : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / ((3 : K) * c₂ * c₂ * c₂ * c₂ * c₂)), (((-(4 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / ((9 : K) * c₂ * c₂ * c₂ * c₂ * c₂)), ((((4 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (12 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (24 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / ((27 : K) * c₂ * c₂ * c₂ * c₂ * c₂)), (((-(8 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (72 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (16 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (96 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / ((243 : K) * c₂ * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨4, 2, [((((2 : K) * c₁ * c₁ * c₁ * c₁)) / ((3 : K) * c₂ * c₂ * c₂ * c₂)), ((((4 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / ((9 : K) * c₂ * c₂ * c₂ * c₂)), ((((4 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (4 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / ((27 : K) * c₂ * c₂ * c₂ * c₂)), ((((8 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (24 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (16 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / ((243 : K) * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨4, 2, [((((2 : K) * c₁ * c₁ * c₁ * c₁)) / ((3 : K) * c₂ * c₂ * c₂ * c₂)), ((((4 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / ((9 : K) * c₂ * c₂ * c₂ * c₂)), ((((4 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (4 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / ((27 : K) * c₂ * c₂ * c₂ * c₂)), ((((8 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (24 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (16 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / ((243 : K) * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨4, 0, [(2 : K), ((4 : K) * (v₂ : K) * c₁ + (4 : K) * c₁), ((((28 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ + (84 : K) * (v₂ : K) * c₁ * c₁ + (56 : K) * c₁ * c₁)) / ((9 : K))), ((((40 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ + (240 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ + (376 : K) * (v₂ : K) * c₁ * c₁ * c₁ + (176 : K) * c₁ * c₁ * c₁)) / ((27 : K)))]⟩,
       ⟨4, 0, [(1 : K), ((((4 : K) * (v₂ : K) * c₁ + (4 : K) * c₁)) / ((3 : K))), ((((4 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ + (20 : K) * (v₂ : K) * c₁ * c₁ + (16 : K) * c₁ * c₁)) / ((9 : K))), ((((8 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ + (96 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ + (184 : K) * (v₂ : K) * c₁ * c₁ * c₁ + (96 : K) * c₁ * c₁ * c₁)) / ((81 : K)))]⟩,
       ⟨4, 0, [(((-c₂)) / (c₁)), (((-(4 : K) * (v₂ : K) * c₂ - (4 : K) * c₂)) / ((3 : K))), (((-(8 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₂ - (12 : K) * (v₂ : K) * c₁ * c₂ - (4 : K) * c₁ * c₂)) / ((9 : K))), (((-(32 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₂ - (48 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₂ - (16 : K) * (v₂ : K) * c₁ * c₁ * c₂)) / ((81 : K)))]⟩,
       ⟨2, 0, [(((1 : K)) / ((2 : K))), (-(v₂ : K) * c₁ - c₁)]⟩,
       ⟨2, 0, [(1 : K), (((-(4 : K) * (v₂ : K) * c₁ - (4 : K) * c₁)) / ((3 : K)))]⟩,
       ⟨4, 0, [(((-c₁)) / (c₂)), ((((4 : K) * (v₂ : K) * c₁ * c₁ + (4 : K) * c₁ * c₁)) / ((3 : K) * c₂)), (((-(8 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ - (20 : K) * (v₂ : K) * c₁ * c₁ * c₁ - (12 : K) * c₁ * c₁ * c₁)) / ((9 : K) * c₂)), ((((32 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (144 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (208 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (96 : K) * c₁ * c₁ * c₁ * c₁)) / ((81 : K) * c₂))]⟩,
       ⟨⟨2, 2, [(3 : K), (-(6 : K) * (v₂ : K) * c₁ - (6 : K) * c₁)]⟩, ⟨2, 2, [(-(3 : K) * c₁), ((4 : K) * (v₂ : K) * c₁ * c₁ + (4 : K) * c₁ * c₁)]⟩, ⟨2, 1, [(((3 : K)) / ((2 : K) * c₂)), (((-(3 : K) * (v₂ : K) * c₁ - (4 : K) * c₁)) / (c₂))]⟩, ⟨2, 1, [(((-(3 : K) * c₁)) / ((2 : K) * c₂)), ((((2 : K) * (v₂ : K) * c₁ * c₁ + (2 : K) * c₁ * c₁)) / (c₂))]⟩⟩,
       ⟨⟨4, 0, [(2 : K), ((4 : K) * (v₂ : K) * c₁ + (4 : K) * c₁), ((((28 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ + (84 : K) * (v₂ : K) * c₁ * c₁ + (56 : K) * c₁ * c₁)) / ((9 : K))), ((((40 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ + (240 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ + (376 : K) * (v₂ : K) * c₁ * c₁ * c₁ + (176 : K) * c₁ * c₁ * c₁)) / ((27 : K)))]⟩, ⟨4, -1, [((((3 : K) * c₂)) / ((2 : K))), ((v₂ : K) * c₁ * c₂ + (2 : K) * c₁ * c₂), (((-(v₂ : K) * (v₂ : K) * c₁ * c₁ * c₂ + (9 : K) * (v₂ : K) * c₁ * c₁ * c₂ + (10 : K) * c₁ * c₁ * c₂)) / ((3 : K))), ((((2 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂ + (18 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂ + (88 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂ + (72 : K) * c₁ * c₁ * c₁ * c₂)) / ((27 : K)))]⟩, ⟨4, 1, [(((-(4 : K) * c₁)) / ((3 : K) * c₂ * c₂))]⟩, ⟨4, 0, [(((-c₁)) / (c₂)), ((((4 : K) * (v₂ : K) * c₁ * c₁ + (4 : K) * c₁ * c₁)) / ((3 : K) * c₂)), (((-(8 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ - (20 : K) * (v₂ : K) * c₁ * c₁ * c₁ - (12 : K) * c₁ * c₁ * c₁)) / ((9 : K) * c₂)), ((((32 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (144 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (208 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (96 : K) * c₁ * c₁ * c₁ * c₁)) / ((81 : K) * c₂))]⟩⟩,
       ⟨⟨4, 0, [(1 : K), ((((4 : K) * (v₂ : K) * c₁ + (4 : K) * c₁)) / ((3 : K))), ((((4 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ + (20 : K) * (v₂ : K) * c₁ * c₁ + (16 : K) * c₁ * c₁)) / ((9 : K))), ((((8 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ + (96 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ + (184 : K) * (v₂ : K) * c₁ * c₁ * c₁ + (96 : K) * c₁ * c₁ * c₁)) / ((81 : K)))]⟩, ⟨4, 0, [(((-c₁)) / ((3 : K))), (((-(4 : K) * (v₂ : K) * c₁ * c₁ - (4 : K) * c₁ * c₁)) / ((9 : K))), (((-(4 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ - (20 : K) * (v₂ : K) * c₁ * c₁ * c₁ - (16 : K) * c₁ * c₁ * c₁)) / ((27 : K))), (((-(8 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (96 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (184 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (96 : K) * c₁ * c₁ * c₁ * c₁)) / ((243 : K)))]⟩, ⟨4, 0, [(((1 : K)) / (c₂)), ((((4 : K) * (v₂ : K) * c₁ + (2 : K) * c₁)) / ((3 : K) * c₂)), ((((8 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ + (4 : K) * (v₂ : K) * c₁ * c₁ - (4 : K) * c₁ * c₁)) / ((9 : K) * c₂)), ((((32 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ - (56 : K) * (v₂ : K) * c₁ * c₁ * c₁ - (24 : K) * c₁ * c₁ * c₁)) / ((81 : K) * c₂))]⟩, ⟨4, 0, [(((-c₁)) / ((3 : K) * c₂)), (((-(4 : K) * (v₂ : K) * c₁ * c₁ - (4 : K) * c₁ * c₁)) / ((9 : K) * c₂)), (((-(8 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ - (12 : K) * (v₂ : K) * c₁ * c₁ * c₁ - (4 : K) * c₁ * c₁ * c₁)) / ((27 : K) * c₂)), (((-(32 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (48 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (16 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁)) / ((243 : K) * c₂))]⟩⟩⟩ := by
  dsimp (config := { zeta := true, beta := true, iota := true, proj := true }) only [B1StepStgCond]
  try generalize h__d2 : (((3 : K) * c₁ * c₂ * s * ((v₂ : K) * (v₂ : K))) + ((6 : K) * c₁ * c₂ * s * (v₂ : K)) + ((3 : K) * c₁ * c₂ * s) + (2 : K)) = d__2 at *
  try generalize h__d4 : ((c₁ * c₂ * s * ((v₂ : K) * (v₂ : K))) + ((2 : K) * c₁ * c₂ * s * (v₂ : K)) + (c₁ * c₂ * s) + (1 : K)) = d__4 at *
  try generalize h__d5 : ((c₁ * c₂ * s * ((v₂ : K) * (v₂ : K))) + ((2 : K) * c₁ * c₂ * s * (v₂ : K)) + (c₁ * c₂ * s) - (1 : K)) = d__5 at *
  try generalize h__d3 : (((9 : K) * s) - (2 : K)) = d__3 at *
  try generalize h__d1 : ((v₂ : K) + (1 : K)) = d__1 at *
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
      ⟨by b1_om, by b1_om, by b1_om, by b1_zto, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (4 : K) ≠ 0)) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (9 : K) ≠ 0)) hc2) hc2) hc2) hc2))⟩, by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp⟩,
     ⟨⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-2 : K) ≠ 0)) hc1) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (3 : K) ≠ 0)) hc2) hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-2 : K) ≠ 0)) hc1) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (3 : K) ≠ 0)) hc2) hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-2 : K) ≠ 0)) hc1) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (3 : K) ≠ 0)) hc2) hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (by norm_num : (2 : K) ≠ 0), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (by norm_num : (1 : K) ≠ 0), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero ((by norm_num : (-1 : K) ≠ 0)) hc2) (hc1)), by b1_om, by b1_om, by b1_eq⟩,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp⟩⟩

set_option linter.unusedVariables false in
set_option maxHeartbeats 2400000 in
private theorem cHD2_eq1_R1_cond {K : Type u} [Field K] [CharZero K]
    (v₁ v₂ v₃ : ℤ) {c₁ c₂ s : K}
    (hc1 : c₁ ≠ 0) (hc2 : c₂ ≠ 0) (hs : s ≠ 0)
    (hv1 : v₁ = -v₂ - 2)
    (hv2 : 0 ≤ v₂)
    (hv3 : v₃ = 0)
    (hv_nz1 : ((v₂ : K) + (1 : K)) ≠ 0)
    (hs_nz1 : (((3 : K) * c₁ * c₂ * s * ((v₂ : K) * (v₂ : K))) + ((6 : K) * c₁ * c₂ * s * (v₂ : K)) + ((3 : K) * c₁ * c₂ * s) + (2 : K)) ≠ 0)
    (hs_nz2 : (((9 : K) * s) - (2 : K)) ≠ 0)
    (hs_nz3 : ((c₁ * c₂ * s * ((v₂ : K) * (v₂ : K))) + ((2 : K) * c₁ * c₂ * s * (v₂ : K)) + (c₁ * c₂ * s) + (1 : K)) ≠ 0)
    (hs_nz4 : ((c₁ * c₂ * s * ((v₂ : K) * (v₂ : K))) + ((2 : K) * c₁ * c₂ * s * (v₂ : K)) + (c₁ * c₂ * s) - (1 : K)) ≠ 0) :
    B1StepStgCond ⟨.XE (.TL), .XR, .XE (.TL), .XL, .XL, .XE (.TR), .XL, .XL, .XR, .XE (.TE 0), .XE (.TE 0), .XL, .XE (.TE 0), .XL, .XL, .XL⟩ (-v₂ - 2) (v₂) (0) (c₁) c₂
      ⟨(-v₁ - 1), 0, (-v₂), (v₁ - v₂)⟩ ⟨(-v₁ - 1), 0, (-v₂), (v₁ - v₂)⟩ ⟨0, (v₁ + 1), (-v₂), (v₁ - v₂)⟩
      ⟨⟨5, 1, [(1 : K)]⟩, ⟨4, 1, [(((-c₁)) / ((3 : K)))]⟩, ⟨5, 0, [(((2 : K)) / (c₂))]⟩, ⟨4, 0, [(((-(2 : K) * c₁)) / ((3 : K) * c₂))]⟩⟩
      ⟨⟨5, 1, [(1 : K)]⟩, ⟨4, 1, [(((-c₁)) / ((4 : K)))]⟩, ⟨5, 0, [(((3 : K)) / (c₂))]⟩, ⟨4, 0, [(((-(3 : K) * c₁)) / ((4 : K) * c₂))]⟩⟩
      ⟨⟨4, 0, [(1 : K), ((((4 : K) * (v₂ : K) * c₁ + (4 : K) * c₁)) / ((3 : K))), ((((4 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ + (20 : K) * (v₂ : K) * c₁ * c₁ + (16 : K) * c₁ * c₁)) / ((9 : K))), ((((8 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ + (96 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ + (184 : K) * (v₂ : K) * c₁ * c₁ * c₁ + (96 : K) * c₁ * c₁ * c₁)) / ((81 : K)))]⟩, ⟨4, 0, [(((-c₁)) / ((3 : K))), (((-(4 : K) * (v₂ : K) * c₁ * c₁ - (4 : K) * c₁ * c₁)) / ((9 : K))), (((-(4 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ - (20 : K) * (v₂ : K) * c₁ * c₁ * c₁ - (16 : K) * c₁ * c₁ * c₁)) / ((27 : K))), (((-(8 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (96 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (184 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (96 : K) * c₁ * c₁ * c₁ * c₁)) / ((243 : K)))]⟩, ⟨4, 0, [(((1 : K)) / (c₂)), ((((4 : K) * (v₂ : K) * c₁ + (2 : K) * c₁)) / ((3 : K) * c₂)), ((((8 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ + (4 : K) * (v₂ : K) * c₁ * c₁ - (4 : K) * c₁ * c₁)) / ((9 : K) * c₂)), ((((32 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ - (56 : K) * (v₂ : K) * c₁ * c₁ * c₁ - (24 : K) * c₁ * c₁ * c₁)) / ((81 : K) * c₂))]⟩, ⟨4, 0, [(((-c₁)) / ((3 : K) * c₂)), (((-(4 : K) * (v₂ : K) * c₁ * c₁ - (4 : K) * c₁ * c₁)) / ((9 : K) * c₂)), (((-(8 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ - (12 : K) * (v₂ : K) * c₁ * c₁ * c₁ - (4 : K) * c₁ * c₁ * c₁)) / ((27 : K) * c₂)), (((-(32 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (48 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (16 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁)) / ((243 : K) * c₂))]⟩⟩
      ⟨(-2 * v₁ - 2), (-v₁ - 1), (-v₂), (v₁ - v₂)⟩ ⟨0, (v₁ + v₂ + 2), (-2 * v₂ - 1), (v₁ - v₂)⟩ ⟨0, (v₁ + 1), (-v₂), (v₁ - v₂)⟩
      ⟨⟨4, 1, [(((-(2 : K) * c₁)) / ((3 : K) * c₂))]⟩,
       ⟨4, 1, [(((-(3 : K) * c₁)) / ((4 : K) * c₂))]⟩,
       ⟨4, 0, [(((-c₁)) / ((3 : K) * c₂)), (((-(8 : K) * (v₂ : K) * c₁ * c₁ - (8 : K) * c₁ * c₁)) / ((9 : K) * c₂)), (((-(28 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ - (64 : K) * (v₂ : K) * c₁ * c₁ * c₁ - (36 : K) * c₁ * c₁ * c₁)) / ((27 : K) * c₂)), (((-(184 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (672 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (824 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (336 : K) * c₁ * c₁ * c₁ * c₁)) / ((243 : K) * c₂))]⟩,
       ⟨4, 2, [(1 : K)]⟩,
       ⟨4, 0, [(((2 : K)) / (c₂)), ((((8 : K) * (v₂ : K) * c₁ + (5 : K) * c₁)) / ((3 : K) * c₂)), ((((8 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ + (28 : K) * (v₂ : K) * c₁ * c₁ + (20 : K) * c₁ * c₁)) / ((9 : K) * c₂)), ((((16 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ + (156 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ + (188 : K) * (v₂ : K) * c₁ * c₁ * c₁ + (48 : K) * c₁ * c₁ * c₁)) / ((81 : K) * c₂))]⟩,
       ⟨4, 1, [(((-c₁)) / (c₂ * c₂)), (((-(4 : K) * (v₂ : K) * c₁ * c₁ - (4 : K) * c₁ * c₁)) / ((3 : K) * c₂ * c₂)), (((-(8 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ - (12 : K) * (v₂ : K) * c₁ * c₁ * c₁ - (4 : K) * c₁ * c₁ * c₁)) / ((9 : K) * c₂ * c₂)), (((-(32 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (48 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (16 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁)) / ((81 : K) * c₂ * c₂))]⟩,
       ⟨4, 0, [(((-(2 : K) * c₁)) / ((3 : K) * c₂ * c₂)), (((-(8 : K) * (v₂ : K) * c₁ * c₁ - c₁ * c₁)) / ((9 : K) * c₂ * c₂)), (((-(16 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ + (4 : K) * (v₂ : K) * c₁ * c₁ * c₁ + (20 : K) * c₁ * c₁ * c₁)) / ((27 : K) * c₂ * c₂)), (((-(64 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (72 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (220 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (84 : K) * c₁ * c₁ * c₁ * c₁)) / ((243 : K) * c₂ * c₂))]⟩,
       ⟨4, 0, [(((c₁ * c₁)) / ((4 : K) * c₂ * c₂)), ((((v₂ : K) * c₁ * c₁ * c₁ + c₁ * c₁ * c₁)) / ((3 : K) * c₂ * c₂)), ((((2 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (3 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + c₁ * c₁ * c₁ * c₁)) / ((9 : K) * c₂ * c₂)), ((((8 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (12 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (4 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / ((81 : K) * c₂ * c₂))]⟩,
       ⟨4, 2, [(((-(2 : K) * c₁)) / ((3 : K) * c₂)), (((-(8 : K) * (v₂ : K) * c₁ * c₁ - (8 : K) * c₁ * c₁)) / ((9 : K) * c₂)), (((-(8 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ - (40 : K) * (v₂ : K) * c₁ * c₁ * c₁ - (32 : K) * c₁ * c₁ * c₁)) / ((27 : K) * c₂)), (((-(16 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (192 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (368 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (192 : K) * c₁ * c₁ * c₁ * c₁)) / ((243 : K) * c₂))]⟩,
       ⟨4, 0, [(((-c₁ * c₁ * c₁)) / ((6 : K) * c₂ * c₂ * c₂)), (((-(4 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (4 : K) * c₁ * c₁ * c₁ * c₁)) / ((9 : K) * c₂ * c₂ * c₂)), (((-(14 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (32 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (18 : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / ((27 : K) * c₂ * c₂ * c₂)), (((-(92 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (336 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (412 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (168 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / ((243 : K) * c₂ * c₂ * c₂))]⟩,
       ⟨4, 2, [(((-c₁ * c₁ * c₁)) / ((12 : K) * c₂ * c₂)), (((-(v₂ : K) * c₁ * c₁ * c₁ * c₁ - c₁ * c₁ * c₁ * c₁)) / ((9 : K) * c₂ * c₂)), (((-(2 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (3 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - c₁ * c₁ * c₁ * c₁ * c₁)) / ((27 : K) * c₂ * c₂)), (((-(8 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (12 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (4 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / ((243 : K) * c₂ * c₂))]⟩,
       ⟨4, 2, [(((c₁ * c₁)) / ((4 : K) * c₂)), ((((v₂ : K) * c₁ * c₁ * c₁ + c₁ * c₁ * c₁)) / ((3 : K) * c₂)), ((((v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (5 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (4 : K) * c₁ * c₁ * c₁ * c₁)) / ((9 : K) * c₂)), ((((2 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (24 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (46 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (24 : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / ((81 : K) * c₂))]⟩,
       ⟨4, 1, [(((-c₁ * c₁)) / ((6 : K) * c₂)), (((-(8 : K) * (v₂ : K) * c₁ * c₁ * c₁ - (11 : K) * c₁ * c₁ * c₁)) / ((36 : K) * c₂)), (((-(2 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (13 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (11 : K) * c₁ * c₁ * c₁ * c₁)) / ((27 : K) * c₂)), (((-(4 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (57 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (137 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (84 : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / ((243 : K) * c₂))]⟩,
       ⟨4, 2, [(((-c₁ * c₁ * c₁)) / ((6 : K) * c₂ * c₂ * c₂)), (((-(4 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (4 : K) * c₁ * c₁ * c₁ * c₁)) / ((9 : K) * c₂ * c₂ * c₂)), (((-(14 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (32 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (18 : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / ((27 : K) * c₂ * c₂ * c₂)), (((-(92 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (336 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (412 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (168 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / ((243 : K) * c₂ * c₂ * c₂))]⟩,
       ⟨4, 2, [(((-c₁)) / ((3 : K)))]⟩,
       ⟨4, 0, [(((-(2 : K) * c₁)) / ((3 : K) * c₂)), (((-(8 : K) * (v₂ : K) * c₁ * c₁ - (8 : K) * c₁ * c₁)) / ((9 : K) * c₂)), (((-(8 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ - (40 : K) * (v₂ : K) * c₁ * c₁ * c₁ - (32 : K) * c₁ * c₁ * c₁)) / ((27 : K) * c₂)), (((-(16 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (192 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (368 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (192 : K) * c₁ * c₁ * c₁ * c₁)) / ((243 : K) * c₂))]⟩,
       ⟨4, -1, [(((-c₂ * c₂)) / (c₁)), ((((8 : K) * (v₂ : K) * c₂ * c₂ + (5 : K) * c₂ * c₂)) / ((6 : K))), (((-(8 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₂ * c₂ - (14 : K) * (v₂ : K) * c₁ * c₂ * c₂ - (6 : K) * c₁ * c₂ * c₂)) / ((9 : K))), ((((32 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₂ * c₂ + (108 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₂ * c₂ + (118 : K) * (v₂ : K) * c₁ * c₁ * c₂ * c₂ + (42 : K) * c₁ * c₁ * c₂ * c₂)) / ((81 : K)))]⟩,
       ⟨4, 0, [(((-(3 : K) * c₁)) / ((8 : K)))]⟩,
       ⟨4, 0, [(1 : K), (((-c₁)) / ((2 : K)))]⟩,
       ⟨4, 0, [(1 : K), ((c₁) / ((2 : K)))]⟩,
       ⟨4, 0, [(1 : K), (((-(7 : K) * c₁)) / ((6 : K)))]⟩,
       ⟨4, 0, [c₁, ((((v₂ : K) * c₁ * c₁ + (2 : K) * c₁ * c₁)) / ((2 : K))), ((((v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ + (5 : K) * (v₂ : K) * c₁ * c₁ * c₁ + (6 : K) * c₁ * c₁ * c₁)) / ((8 : K))), ((((v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (9 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (26 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (24 : K) * c₁ * c₁ * c₁ * c₁)) / ((48 : K)))]⟩,
       ⟨4, 0, [c₂, (((-(v₂ : K) * c₁ * c₂)) / ((2 : K))), ((((v₂ : K) * (v₂ : K) * c₁ * c₁ * c₂ - (v₂ : K) * c₁ * c₁ * c₂)) / ((8 : K))), (((-(v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂ + (3 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂ - (2 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂)) / ((48 : K)))]⟩,
       ⟨1, 0, [(1 : K)]⟩,
       ⟨4, 0, [c₁, (((-(v₂ : K) * c₁ * c₁ - (2 : K) * c₁ * c₁)) / ((2 : K))), ((((v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ + (5 : K) * (v₂ : K) * c₁ * c₁ * c₁ + (6 : K) * c₁ * c₁ * c₁)) / ((8 : K))), (((-(v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (9 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (26 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (24 : K) * c₁ * c₁ * c₁ * c₁)) / ((48 : K)))]⟩,
       ⟨4, 0, [c₂, ((((v₂ : K) * c₁ * c₂)) / ((2 : K))), ((((v₂ : K) * (v₂ : K) * c₁ * c₁ * c₂ - (v₂ : K) * c₁ * c₁ * c₂)) / ((8 : K))), ((((v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂ - (3 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂ + (2 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂)) / ((48 : K)))]⟩,
       ⟨1, 0, [(1 : K)]⟩,
       ⟨4, 0, [c₁, ((((7 : K) * (v₂ : K) * c₁ * c₁ + (14 : K) * c₁ * c₁)) / ((6 : K))), ((((49 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ + (245 : K) * (v₂ : K) * c₁ * c₁ * c₁ + (294 : K) * c₁ * c₁ * c₁)) / ((72 : K))), ((((343 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (3087 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (8918 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (8232 : K) * c₁ * c₁ * c₁ * c₁)) / ((1296 : K)))]⟩,
       ⟨4, 0, [c₂, (((-(7 : K) * (v₂ : K) * c₁ * c₂)) / ((6 : K))), ((((49 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₂ - (49 : K) * (v₂ : K) * c₁ * c₁ * c₂)) / ((72 : K))), (((-(343 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂ + (1029 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂ - (686 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂)) / ((1296 : K)))]⟩,
       ⟨4, 0, [(1 : K)]⟩,
       ⟨4, 0, [((((2 : K) * c₁)) / (c₂)), ((((11 : K) * (v₂ : K) * c₁ * c₁ + (11 : K) * c₁ * c₁)) / ((3 : K) * c₂)), ((((89 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ + (283 : K) * (v₂ : K) * c₁ * c₁ * c₁ + (194 : K) * c₁ * c₁ * c₁)) / ((36 : K) * c₂)), ((((659 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (4290 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (6913 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (3282 : K) * c₁ * c₁ * c₁ * c₁)) / ((648 : K) * c₂))]⟩,
       ⟨4, 0, [(2 : K), ((((5 : K) * (v₂ : K) * c₁ + (5 : K) * c₁)) / ((3 : K))), (((-(7 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ + (73 : K) * (v₂ : K) * c₁ * c₁ + (80 : K) * c₁ * c₁)) / ((36 : K))), ((((29 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ + (240 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ + (595 : K) * (v₂ : K) * c₁ * c₁ * c₁ + (384 : K) * c₁ * c₁ * c₁)) / ((648 : K)))]⟩,
       ⟨4, 0, [((((4 : K) * c₁)) / ((3 : K) * c₂)), ((((26 : K) * (v₂ : K) * c₁ * c₁ + (26 : K) * c₁ * c₁)) / ((9 : K) * c₂)), ((((35 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ + (131 : K) * (v₂ : K) * c₁ * c₁ * c₁ + (96 : K) * c₁ * c₁ * c₁)) / ((18 : K) * c₂)), ((((469 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (6240 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (11531 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (5760 : K) * c₁ * c₁ * c₁ * c₁)) / ((972 : K) * c₂))]⟩,
       ⟨4, 1, [(((-c₁ * c₁)) / (c₂ * c₂)), (((-(5 : K) * (v₂ : K) * c₁ * c₁ * c₁ - (2 : K) * c₁ * c₁ * c₁)) / ((6 : K) * c₂ * c₂)), (((-(25 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (3 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (10 : K) * c₁ * c₁ * c₁ * c₁)) / ((72 : K) * c₂ * c₂)), (((-(125 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (195 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (86 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (72 : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / ((1296 : K) * c₂ * c₂))]⟩,
       ⟨4, 1, [(((-c₁)) / (c₂)), (((-(11 : K) * (v₂ : K) * c₁ * c₁ - (8 : K) * c₁ * c₁)) / ((6 : K) * c₂)), (((-(121 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ - (135 : K) * (v₂ : K) * c₁ * c₁ * c₁ - (32 : K) * c₁ * c₁ * c₁)) / ((72 : K) * c₂)), (((-(1331 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (1551 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (382 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁)) / ((1296 : K) * c₂))]⟩,
       ⟨4, 0, [(((c₁ * c₁)) / ((4 : K) * c₂ * c₂)), ((((v₂ : K) * c₁ * c₁ * c₁ + c₁ * c₁ * c₁)) / ((3 : K) * c₂ * c₂)), ((((2 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (3 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + c₁ * c₁ * c₁ * c₁)) / ((9 : K) * c₂ * c₂)), ((((8 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (12 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (4 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / ((81 : K) * c₂ * c₂))]⟩,
       ⟨4, 0, [(((-c₁ * c₁ * c₁)) / ((6 : K) * c₂ * c₂ * c₂)), (((-(v₂ : K) * c₁ * c₁ * c₁ * c₁ - c₁ * c₁ * c₁ * c₁)) / ((4 : K) * c₂ * c₂ * c₂)), (((-(81 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (49 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (32 : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / ((432 : K) * c₂ * c₂ * c₂)), (((-(243 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (288 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (1363 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (832 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / ((2592 : K) * c₂ * c₂ * c₂))]⟩,
       ⟨4, 0, [(((-(5 : K) * c₁ * c₁)) / ((12 : K) * c₂ * c₂)), (((-(4 : K) * (v₂ : K) * c₁ * c₁ * c₁ - (4 : K) * c₁ * c₁ * c₁)) / ((3 : K) * c₂ * c₂)), (((-(201 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (431 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (230 : K) * c₁ * c₁ * c₁ * c₁)) / ((108 : K) * c₂ * c₂)), (((-(1061 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (3534 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (4167 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (1694 : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / ((648 : K) * c₂ * c₂))]⟩,
       ⟨4, 1, [(((c₁ * c₁ * c₁ * c₁)) / ((4 : K) * c₂ * c₂ * c₂ * c₂)), ((((9 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (8 : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / ((8 : K) * c₂ * c₂ * c₂ * c₂)), ((((1893 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (3725 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (1886 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / ((864 : K) * c₂ * c₂ * c₂ * c₂)), ((((13803 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (43075 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (47426 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (17992 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / ((5184 : K) * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨4, 1, [(((c₁ * c₁ * c₁ * c₁ * c₁)) / ((6 : K) * c₂ * c₂ * c₂ * c₂ * c₂)), ((((7 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (6 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / ((12 : K) * c₂ * c₂ * c₂ * c₂ * c₂)), ((((409 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (733 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (342 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / ((432 : K) * c₂ * c₂ * c₂ * c₂ * c₂)), ((((2543 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (6879 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (6622 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (2232 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / ((2592 : K) * c₂ * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨4, 1, [(((-c₁ * c₁ * c₁ * c₁ * c₁)) / ((6 : K) * c₂ * c₂ * c₂ * c₂ * c₂)), (((-(62 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (59 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / ((36 : K) * c₂ * c₂ * c₂ * c₂ * c₂)), (((-(1359 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (2774 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (1424 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / ((216 : K) * c₂ * c₂ * c₂ * c₂ * c₂)), (((-(50389 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (165513 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (182657 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (67452 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / ((3888 : K) * c₂ * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨2, 1, [(((-c₁ * c₁ * c₁ * c₁ * c₁)) / ((6 : K) * c₂ * c₂ * c₂ * c₂ * c₂)), (((-(35 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (32 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / ((36 : K) * c₂ * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨4, 1, [(((c₁ * c₁ * c₁ * c₁)) / ((6 : K) * c₂ * c₂ * c₂ * c₂)), ((((9 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (8 : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / ((12 : K) * c₂ * c₂ * c₂ * c₂)), ((((697 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (1255 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (576 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / ((432 : K) * c₂ * c₂ * c₂ * c₂)), ((((5825 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (15621 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (14458 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (4608 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / ((2592 : K) * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨4, 1, [(((c₁ * c₁ * c₁ * c₁)) / ((6 : K) * c₂ * c₂ * c₂ * c₂)), ((((9 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (8 : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / ((12 : K) * c₂ * c₂ * c₂ * c₂)), ((((697 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (1255 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (576 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / ((432 : K) * c₂ * c₂ * c₂ * c₂)), ((((5825 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (15621 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (14458 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (4608 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / ((2592 : K) * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨4, 0, [(1 : K), ((((41 : K) * (v₂ : K) * c₁ + (41 : K) * c₁)) / ((6 : K))), ((((587 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ + (1617 : K) * (v₂ : K) * c₁ * c₁ + (1030 : K) * c₁ * c₁)) / ((72 : K))), ((((5861 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ + (36354 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ + (61015 : K) * (v₂ : K) * c₁ * c₁ * c₁ + (30522 : K) * c₁ * c₁ * c₁)) / ((1296 : K)))]⟩,
       ⟨2, 0, [(1 : K), ((((7 : K) * (v₂ : K) * c₁ + (7 : K) * c₁)) / ((3 : K)))]⟩,
       ⟨4, 0, [(((-c₂)) / (c₁)), (-(v₂ : K) * c₂ - c₂), (((-(2 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₂ - (3 : K) * (v₂ : K) * c₁ * c₂ - c₁ * c₂)) / ((4 : K))), (((-(2 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₂ - (3 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₂ - (v₂ : K) * c₁ * c₁ * c₂)) / ((12 : K)))]⟩,
       ⟨2, 0, [(1 : K), (((-(41 : K) * (v₂ : K) * c₁ - (41 : K) * c₁)) / ((6 : K)))]⟩,
       ⟨2, 0, [(1 : K), (((-(7 : K) * (v₂ : K) * c₁ - (7 : K) * c₁)) / ((3 : K)))]⟩,
       ⟨4, 0, [(((-c₁)) / (c₂)), ((((v₂ : K) * c₁ * c₁ + c₁ * c₁)) / (c₂)), (((-(2 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ - (5 : K) * (v₂ : K) * c₁ * c₁ * c₁ - (3 : K) * c₁ * c₁ * c₁)) / ((4 : K) * c₂)), ((((2 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (9 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (13 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (6 : K) * c₁ * c₁ * c₁ * c₁)) / ((12 : K) * c₂))]⟩,
       ⟨⟨2, 2, [(1 : K), (((-(41 : K) * (v₂ : K) * c₁ - (41 : K) * c₁)) / ((6 : K)))]⟩, ⟨2, 2, [(((-c₁)) / ((3 : K))), ((((7 : K) * (v₂ : K) * c₁ * c₁ + (7 : K) * c₁ * c₁)) / ((9 : K)))]⟩, ⟨2, 0, [(((2 : K)) / (c₂)), (((-(11 : K) * (v₂ : K) * c₁ - (12 : K) * c₁)) / (c₂))]⟩, ⟨2, 0, [(((-(2 : K) * c₁)) / ((3 : K) * c₂)), ((((2 : K) * (v₂ : K) * c₁ * c₁ + (2 : K) * c₁ * c₁)) / ((3 : K) * c₂))]⟩⟩,
       ⟨⟨4, 0, [(1 : K), ((((41 : K) * (v₂ : K) * c₁ + (41 : K) * c₁)) / ((6 : K))), ((((587 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ + (1617 : K) * (v₂ : K) * c₁ * c₁ + (1030 : K) * c₁ * c₁)) / ((72 : K))), ((((5861 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ + (36354 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ + (61015 : K) * (v₂ : K) * c₁ * c₁ * c₁ + (30522 : K) * c₁ * c₁ * c₁)) / ((1296 : K)))]⟩, ⟨4, -1, [c₂, ((((9 : K) * (v₂ : K) * c₁ * c₂ + (10 : K) * c₁ * c₂)) / ((2 : K))), (((-(365 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₂ - (75 : K) * (v₂ : K) * c₁ * c₁ * c₂ + (290 : K) * c₁ * c₁ * c₂)) / ((72 : K))), ((((857 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂ + (2881 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂ + (6512 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂ + (4488 : K) * c₁ * c₁ * c₁ * c₂)) / ((432 : K)))]⟩, ⟨4, 1, [(((-c₁)) / (c₂ * c₂)), (((-(4 : K) * (v₂ : K) * c₁ * c₁ - (4 : K) * c₁ * c₁)) / ((3 : K) * c₂ * c₂)), (((-(8 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ - (12 : K) * (v₂ : K) * c₁ * c₁ * c₁ - (4 : K) * c₁ * c₁ * c₁)) / ((9 : K) * c₂ * c₂)), (((-(32 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (48 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (16 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁)) / ((81 : K) * c₂ * c₂))]⟩, ⟨4, 0, [(((-c₁)) / (c₂)), ((((v₂ : K) * c₁ * c₁ + c₁ * c₁)) / (c₂)), (((-(2 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ - (5 : K) * (v₂ : K) * c₁ * c₁ * c₁ - (3 : K) * c₁ * c₁ * c₁)) / ((4 : K) * c₂)), ((((2 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (9 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (13 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (6 : K) * c₁ * c₁ * c₁ * c₁)) / ((12 : K) * c₂))]⟩⟩,
       ⟨⟨1, 0, [(1 : K)]⟩, ⟨1, 0, [(((-(3 : K) * c₁)) / ((8 : K)))]⟩, ⟨1, 0, [(((2 : K)) / ((3 : K) * c₂))]⟩, ⟨1, 0, [(((-c₁)) / ((4 : K) * c₂))]⟩⟩⟩ := by
  dsimp (config := { zeta := true, beta := true, iota := true, proj := true }) only [B1StepStgCond]
  try generalize h__d2 : (((3 : K) * c₁ * c₂ * s * ((v₂ : K) * (v₂ : K))) + ((6 : K) * c₁ * c₂ * s * (v₂ : K)) + ((3 : K) * c₁ * c₂ * s) + (2 : K)) = d__2 at *
  try generalize h__d4 : ((c₁ * c₂ * s * ((v₂ : K) * (v₂ : K))) + ((2 : K) * c₁ * c₂ * s * (v₂ : K)) + (c₁ * c₂ * s) + (1 : K)) = d__4 at *
  try generalize h__d5 : ((c₁ * c₂ * s * ((v₂ : K) * (v₂ : K))) + ((2 : K) * c₁ * c₂ * s * (v₂ : K)) + (c₁ * c₂ * s) - (1 : K)) = d__5 at *
  try generalize h__d3 : (((9 : K) * s) - (2 : K)) = d__3 at *
  try generalize h__d1 : ((v₂ : K) + (1 : K)) = d__1 at *
  refine ⟨⟨by omega, by omega, by omega, by omega, by omega, by omega,
      by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
      by omega, by omega, by omega, by omega⟩,
     ⟨by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero ((by norm_num : (2 : K) ≠ 0)) (hc2))⟩, by b1_jp,
      (by b1_om), by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero ((by norm_num : (-2 : K) ≠ 0)) hc1) (mul_ne_zero (mul_ne_zero ((by norm_num : (3 : K) ≠ 0)) hc2) hc2))⟩, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-1 : K) ≠ 0)) hc1) hc1) (mul_ne_zero ((by norm_num : (6 : K) ≠ 0)) hc2))⟩, by b1_jp,
      (by b1_om), by b1_jp⟩,
     ⟨⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-1 : K) ≠ 0)) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (6 : K) ≠ 0)) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-1 : K) ≠ 0)) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (6 : K) ≠ 0)) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-1 : K) ≠ 0)) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (6 : K) ≠ 0)) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero ((by norm_num : (-2 : K) ≠ 0)) hc1) (mul_ne_zero ((by norm_num : (3 : K) ≠ 0)) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero ((by norm_num : (-2 : K) ≠ 0)) hc1) (mul_ne_zero ((by norm_num : (3 : K) ≠ 0)) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      by b1_jp,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (hc1) hc1) (mul_ne_zero (mul_ne_zero ((by norm_num : (4 : K) ≠ 0)) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩⟩,
     ⟨by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev⟩,
     ⟨by b1_jp, (by b1_om), by b1_jp, by b1_jp,
      by b1_jp, (by b1_om), by b1_jp,
      by b1_jp, by b1_jp, ⟨by b1_om, by b1_om, by b1_om, by b1_zto, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-5 : K) ≠ 0)) hc1) hc1) (mul_ne_zero (mul_ne_zero ((by norm_num : (12 : K) ≠ 0)) hc2) hc2))⟩, by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_zto, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (4 : K) ≠ 0)) hc2) hc2) hc2) hc2))⟩, by b1_jp,
      (by b1_om), by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_zto, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-1 : K) ≠ 0)) hc1) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (6 : K) ≠ 0)) hc2) hc2) hc2) hc2) hc2))⟩, by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp⟩,
     ⟨⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-1 : K) ≠ 0)) hc1) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (6 : K) ≠ 0)) hc2) hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-1 : K) ≠ 0)) hc1) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (6 : K) ≠ 0)) hc2) hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-1 : K) ≠ 0)) hc1) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (6 : K) ≠ 0)) hc2) hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (by norm_num : (1 : K) ≠ 0), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (by norm_num : (1 : K) ≠ 0), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero ((by norm_num : (-1 : K) ≠ 0)) hc2) (hc1)), by b1_om, by b1_om, by b1_eq⟩,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp⟩⟩

set_option linter.unusedVariables false in
set_option maxHeartbeats 6000000 in
private theorem cHD2_eq1_R2_cond {K : Type u} [Field K] [CharZero K]
    (v₁ v₂ v₃ : ℤ) {c₁ c₂ s : K}
    (hc1 : c₁ ≠ 0) (hc2 : c₂ ≠ 0) (hs : s ≠ 0)
    (hv1 : v₁ = -v₂ - 2)
    (hv2 : 0 ≤ v₂)
    (hv3 : v₃ = 0)
    (hv_nz1 : ((v₂ : K) + (1 : K)) ≠ 0)
    (hs_nz1 : (((3 : K) * c₁ * c₂ * s * ((v₂ : K) * (v₂ : K))) + ((6 : K) * c₁ * c₂ * s * (v₂ : K)) + ((3 : K) * c₁ * c₂ * s) + (2 : K)) ≠ 0)
    (hs_nz2 : (((9 : K) * s) - (2 : K)) ≠ 0)
    (hs_nz3 : ((c₁ * c₂ * s * ((v₂ : K) * (v₂ : K))) + ((2 : K) * c₁ * c₂ * s * (v₂ : K)) + (c₁ * c₂ * s) + (1 : K)) ≠ 0)
    (hs_nz4 : ((c₁ * c₂ * s * ((v₂ : K) * (v₂ : K))) + ((2 : K) * c₁ * c₂ * s * (v₂ : K)) + (c₁ * c₂ * s) - (1 : K)) ≠ 0) :
    B1StepStgCond ⟨.XE (.TL), .XR, .XE (.TL), .XL, .XL, .XE (.TR), .XL, .XL, .XR, .XR, .XE (.TE 2), .XL, .XR, .XL, .XL, .XL⟩ (-v₂ - 2) (v₂) (0) (c₁) c₂
      ⟨(-v₁ - 1), 0, (-v₂), (v₁ - v₂)⟩ ⟨0, (v₁ + v₂ + 2), (-2 * v₂ - 1), (v₁ - v₂)⟩ ⟨0, (v₁ + v₂ + 2), (-2 * v₂ - 1), (v₁ - v₂)⟩
      ⟨⟨5, 1, [s]⟩, ⟨3, 1, [(((-c₁ * s)) / ((2 : K)))]⟩, ⟨5, 0, [(((1 : K)) / (c₂))]⟩, ⟨4, 0, [(((-c₁)) / ((2 : K) * c₂))]⟩⟩
      ⟨⟨4, 0, [(1 : K), ((((41 : K) * (v₂ : K) * c₁ + (41 : K) * c₁)) / ((6 : K))), ((((587 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ + (1617 : K) * (v₂ : K) * c₁ * c₁ + (1030 : K) * c₁ * c₁)) / ((72 : K))), ((((5861 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ + (36354 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ + (61015 : K) * (v₂ : K) * c₁ * c₁ * c₁ + (30522 : K) * c₁ * c₁ * c₁)) / ((1296 : K)))]⟩, ⟨4, -1, [c₂, ((((9 : K) * (v₂ : K) * c₁ * c₂ + (10 : K) * c₁ * c₂)) / ((2 : K))), (((-(365 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₂ - (75 : K) * (v₂ : K) * c₁ * c₁ * c₂ + (290 : K) * c₁ * c₁ * c₂)) / ((72 : K))), ((((857 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂ + (2881 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂ + (6512 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂ + (4488 : K) * c₁ * c₁ * c₁ * c₂)) / ((432 : K)))]⟩, ⟨4, 1, [(((-c₁)) / (c₂ * c₂)), (((-(4 : K) * (v₂ : K) * c₁ * c₁ - (4 : K) * c₁ * c₁)) / ((3 : K) * c₂ * c₂)), (((-(8 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ - (12 : K) * (v₂ : K) * c₁ * c₁ * c₁ - (4 : K) * c₁ * c₁ * c₁)) / ((9 : K) * c₂ * c₂)), (((-(32 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (48 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (16 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁)) / ((81 : K) * c₂ * c₂))]⟩, ⟨4, 0, [(((-c₁)) / (c₂)), ((((v₂ : K) * c₁ * c₁ + c₁ * c₁)) / (c₂)), (((-(2 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ - (5 : K) * (v₂ : K) * c₁ * c₁ * c₁ - (3 : K) * c₁ * c₁ * c₁)) / ((4 : K) * c₂)), ((((2 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (9 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (13 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (6 : K) * c₁ * c₁ * c₁ * c₁)) / ((12 : K) * c₂))]⟩⟩
      ⟨⟨4, 0, [(2 : K), ((4 : K) * (v₂ : K) * c₁ + (4 : K) * c₁), ((((28 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ + (84 : K) * (v₂ : K) * c₁ * c₁ + (56 : K) * c₁ * c₁)) / ((9 : K))), ((((40 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ + (240 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ + (376 : K) * (v₂ : K) * c₁ * c₁ * c₁ + (176 : K) * c₁ * c₁ * c₁)) / ((27 : K)))]⟩, ⟨4, -1, [((((3 : K) * c₂)) / ((2 : K))), ((v₂ : K) * c₁ * c₂ + (2 : K) * c₁ * c₂), (((-(v₂ : K) * (v₂ : K) * c₁ * c₁ * c₂ + (9 : K) * (v₂ : K) * c₁ * c₁ * c₂ + (10 : K) * c₁ * c₁ * c₂)) / ((3 : K))), ((((2 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂ + (18 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂ + (88 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂ + (72 : K) * c₁ * c₁ * c₁ * c₂)) / ((27 : K)))]⟩, ⟨4, 1, [(((-(4 : K) * c₁)) / ((3 : K) * c₂ * c₂))]⟩, ⟨4, 0, [(((-c₁)) / (c₂)), ((((4 : K) * (v₂ : K) * c₁ * c₁ + (4 : K) * c₁ * c₁)) / ((3 : K) * c₂)), (((-(8 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ - (20 : K) * (v₂ : K) * c₁ * c₁ * c₁ - (12 : K) * c₁ * c₁ * c₁)) / ((9 : K) * c₂)), ((((32 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (144 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (208 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (96 : K) * c₁ * c₁ * c₁ * c₁)) / ((81 : K) * c₂))]⟩⟩
      ⟨(-v₁ + v₂), (v₂ + 1), 1, (v₁ + 1)⟩ ⟨(-v₂ - 1), (v₁ + v₂ + 2), (-3 * v₂ - 2), (v₁ - v₂)⟩ ⟨(-v₂ - 1), (v₁ + 1), (-2 * v₂ - 1), (v₁ - v₂)⟩
      ⟨⟨4, 1, [(((-c₁ * s)) / ((2 : K) * c₂))]⟩,
       ⟨4, 0, [(((-c₁)) / (c₂)), (((-(35 : K) * (v₂ : K) * c₁ * c₁ - (35 : K) * c₁ * c₁)) / ((6 : K) * c₂)), (((-(131 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ - (723 : K) * (v₂ : K) * c₁ * c₁ * c₁ - (592 : K) * c₁ * c₁ * c₁)) / ((72 : K) * c₂)), ((((493 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (11208 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (29677 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (17976 : K) * c₁ * c₁ * c₁ * c₁)) / ((1296 : K) * c₂))]⟩,
       ⟨4, 0, [(((-(2 : K) * c₁)) / (c₂)), (((-(4 : K) * (v₂ : K) * c₁ * c₁ - (4 : K) * c₁ * c₁)) / ((3 : K) * c₂)), ((((4 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ - (28 : K) * (v₂ : K) * c₁ * c₁ * c₁ - (32 : K) * c₁ * c₁ * c₁)) / ((9 : K) * c₂)), (((-(8 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (96 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (184 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (96 : K) * c₁ * c₁ * c₁ * c₁)) / ((81 : K) * c₂))]⟩,
       ⟨2, 1, [s, ((((41 : K) * (v₂ : K) * c₁ * s + (41 : K) * c₁ * s)) / ((6 : K)))]⟩,
       ⟨2, 0, [(((2 : K)) / (c₂)), ((((8 : K) * (v₂ : K) * c₁ - (3 : K) * c₁ * s + (8 : K) * c₁)) / ((2 : K) * c₂))]⟩,
       ⟨4, 2, [(((c₁ * c₁ * s)) / (c₂ * c₂ * c₂))]⟩,
       ⟨4, 1, [((((2 : K) * c₁ * c₁)) / ((3 : K) * c₂ * c₂ * c₂)), (((-c₁ * c₁ * c₁ * s)) / ((2 : K) * c₂ * c₂ * c₂))]⟩,
       ⟨4, 0, [(((c₁ * c₁)) / (c₂ * c₂)), (((-(7 : K) * (v₂ : K) * c₁ * c₁ * c₁ - (7 : K) * c₁ * c₁ * c₁)) / ((3 : K) * c₂ * c₂)), ((((98 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (221 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (123 : K) * c₁ * c₁ * c₁ * c₁)) / ((36 : K) * c₂ * c₂)), (((-(686 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (2583 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (3199 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (1302 : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / ((324 : K) * c₂ * c₂))]⟩,
       ⟨4, 1, [(((-c₁ * s)) / (c₂)), (((-(53 : K) * (v₂ : K) * c₁ * c₁ * s - (53 : K) * c₁ * c₁ * s)) / ((6 : K) * c₂)), (((-(561 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * s - (1307 : K) * (v₂ : K) * c₁ * c₁ * c₁ * s - (746 : K) * c₁ * c₁ * c₁ * s)) / ((24 : K) * c₂)), (((-(41729 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s - (176562 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s - (234211 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s - (99378 : K) * c₁ * c₁ * c₁ * c₁ * s)) / ((1296 : K) * c₂))]⟩,
       ⟨2, 0, [(((-c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂)), ((((v₂ : K) * c₁ * c₁ * c₁ * c₁ + c₁ * c₁ * c₁ * c₁)) / ((3 : K) * c₂ * c₂ * c₂))]⟩,
       ⟨2, 1, [(((-c₁ * c₁ * c₁ * s)) / ((2 : K) * c₂ * c₂)), (((-(9 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s - (9 : K) * c₁ * c₁ * c₁ * c₁ * s)) / ((4 : K) * c₂ * c₂))]⟩,
       ⟨4, 0, [(((-(3 : K) * c₁ * s)) / ((2 : K))), (((-(39 : K) * (v₂ : K) * c₁ * c₁ * s - (43 : K) * c₁ * c₁ * s)) / ((4 : K))), (((-(395 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * s - (1707 : K) * (v₂ : K) * c₁ * c₁ * c₁ * s - (1312 : K) * c₁ * c₁ * c₁ * s)) / ((48 : K))), ((((179 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s - (12348 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s - (29623 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s - (17096 : K) * c₁ * c₁ * c₁ * c₁ * s)) / ((288 : K)))]⟩,
       ⟨4, -1, [c₁, ((((26 : K) * (v₂ : K) * c₁ * c₁ + (3 : K) * c₁ * c₁ * s + (28 : K) * c₁ * c₁)) / ((4 : K))), ((((395 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ + (351 : K) * (v₂ : K) * c₁ * c₁ * c₁ * s + (1629 : K) * (v₂ : K) * c₁ * c₁ * c₁ + (387 : K) * c₁ * c₁ * c₁ * s + (1234 : K) * c₁ * c₁ * c₁)) / ((72 : K))), (((-(358 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (3555 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s + (23906 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (15363 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s + (56456 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (11808 : K) * c₁ * c₁ * c₁ * c₁ * s + (32192 : K) * c₁ * c₁ * c₁ * c₁)) / ((864 : K)))]⟩,
       ⟨4, 1, [(((-c₁ * c₁ * c₁ * s)) / (c₂ * c₂ * c₂)), (((-(13 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s - (13 : K) * c₁ * c₁ * c₁ * c₁ * s)) / ((2 : K) * c₂ * c₂ * c₂)), (((-(395 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s - (1395 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s - (1000 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s)) / ((72 : K) * c₂ * c₂ * c₂)), ((((179 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s - (10768 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s - (24043 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s - (13096 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s)) / ((432 : K) * c₂ * c₂ * c₂))]⟩,
       ⟨2, 1, [(((-c₁ * s)) / ((2 : K))), (((-(41 : K) * (v₂ : K) * c₁ * c₁ * s - (41 : K) * c₁ * c₁ * s)) / ((12 : K)))]⟩,
       ⟨2, 0, [(((-c₁)) / (c₂)), (((-(2 : K) * (v₂ : K) * c₁ * c₁ - (2 : K) * c₁ * c₁)) / (c₂))]⟩,
       ⟨4, -2, [(((c₂ * c₂ * c₂)) / (s * c₁ * c₁)), ((((3 : K) * c₂ * c₂ * c₂ * s + (2 : K) * c₂ * c₂ * c₂)) / ((4 : K) * c₁ * s)), (((c₂ * c₂ * c₂)) / ((2 : K)))]⟩,
       ⟨4, -1, [((((3 : K) * c₂)) / ((2 : K))), (((-(7 : K) * (v₂ : K) * c₁ * c₂ - (5 : K) * c₁ * c₂)) / ((2 : K))), ((((98 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₂ + (165 : K) * (v₂ : K) * c₁ * c₁ * c₂ + (67 : K) * c₁ * c₁ * c₂)) / ((24 : K))), (((-(686 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂ - (1995 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂ - (1873 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂ - (564 : K) * c₁ * c₁ * c₁ * c₂)) / ((216 : K)))]⟩,
       ⟨2, 0, [(1 : K), (((-(3 : K) * c₁ * s)) / ((4 : K)))]⟩,
       ⟨4, 0, [(1 : K), ((((3 : K) * c₁ * s + (2 : K) * c₁)) / ((4 : K))), (((c₁ * c₁ * s)) / ((2 : K)))]⟩,
       ⟨4, 0, [(1 : K), (((-(9 : K) * c₁ * s + (8 : K) * c₁)) / ((12 : K))), (((-c₁ * c₁ * s)) / ((2 : K)))]⟩,
       ⟨2, 0, [c₁, ((((3 : K) * (v₂ : K) * c₁ * c₁ * s + (6 : K) * c₁ * c₁ * s)) / ((4 : K)))]⟩,
       ⟨1, 0, [c₂]⟩,
       ⟨1, 0, [(1 : K)]⟩,
       ⟨4, 0, [c₁, (((-(3 : K) * (v₂ : K) * c₁ * c₁ * s - (2 : K) * (v₂ : K) * c₁ * c₁ - (6 : K) * c₁ * c₁ * s - (4 : K) * c₁ * c₁)) / ((4 : K))), ((((9 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * s * s + (12 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * s + (4 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ + (45 : K) * (v₂ : K) * c₁ * c₁ * c₁ * s * s + (44 : K) * (v₂ : K) * c₁ * c₁ * c₁ * s + (20 : K) * (v₂ : K) * c₁ * c₁ * c₁ + (54 : K) * c₁ * c₁ * c₁ * s * s + (40 : K) * c₁ * c₁ * c₁ * s + (24 : K) * c₁ * c₁ * c₁)) / ((32 : K))), (((-(27 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s * s * s - (54 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s * s - (36 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s - (8 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (243 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s * s * s - (342 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s * s - (228 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s - (72 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (702 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s * s * s - (684 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s * s - (456 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s - (208 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (648 : K) * c₁ * c₁ * c₁ * c₁ * s * s * s - (432 : K) * c₁ * c₁ * c₁ * c₁ * s * s - (288 : K) * c₁ * c₁ * c₁ * c₁ * s - (192 : K) * c₁ * c₁ * c₁ * c₁)) / ((384 : K)))]⟩,
       ⟨4, 0, [c₂, ((((3 : K) * (v₂ : K) * c₁ * c₂ * s + (2 : K) * (v₂ : K) * c₁ * c₂)) / ((4 : K))), ((((9 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₂ * s * s + (12 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₂ * s + (4 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₂ - (9 : K) * (v₂ : K) * c₁ * c₁ * c₂ * s * s + (4 : K) * (v₂ : K) * c₁ * c₁ * c₂ * s - (4 : K) * (v₂ : K) * c₁ * c₁ * c₂)) / ((32 : K))), ((((27 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂ * s * s * s + (54 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂ * s * s + (36 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂ * s + (8 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂ - (81 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂ * s * s * s - (18 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂ * s * s - (12 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂ * s - (24 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂ + (54 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂ * s * s * s - (36 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂ * s * s - (24 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂ * s + (16 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂)) / ((384 : K)))]⟩,
       ⟨1, 0, [(1 : K)]⟩,
       ⟨4, 0, [c₁, ((((9 : K) * (v₂ : K) * c₁ * c₁ * s - (8 : K) * (v₂ : K) * c₁ * c₁ + (18 : K) * c₁ * c₁ * s - (16 : K) * c₁ * c₁)) / ((12 : K))), ((((81 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * s * s - (144 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * s + (64 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ + (405 : K) * (v₂ : K) * c₁ * c₁ * c₁ * s * s - (576 : K) * (v₂ : K) * c₁ * c₁ * c₁ * s + (320 : K) * (v₂ : K) * c₁ * c₁ * c₁ + (486 : K) * c₁ * c₁ * c₁ * s * s - (576 : K) * c₁ * c₁ * c₁ * s + (384 : K) * c₁ * c₁ * c₁)) / ((288 : K))), ((((729 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s * s * s - (1944 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s * s + (1728 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s - (512 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (6561 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s * s * s - (13608 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s * s + (12096 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s - (4608 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (18954 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s * s * s - (31104 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s * s + (27648 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s - (13312 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (17496 : K) * c₁ * c₁ * c₁ * c₁ * s * s * s - (23328 : K) * c₁ * c₁ * c₁ * c₁ * s * s + (20736 : K) * c₁ * c₁ * c₁ * c₁ * s - (12288 : K) * c₁ * c₁ * c₁ * c₁)) / ((10368 : K)))]⟩,
       ⟨4, 0, [c₂, (((-(9 : K) * (v₂ : K) * c₁ * c₂ * s + (8 : K) * (v₂ : K) * c₁ * c₂)) / ((12 : K))), ((((81 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₂ * s * s - (144 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₂ * s + (64 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₂ - (81 : K) * (v₂ : K) * c₁ * c₁ * c₂ * s * s - (64 : K) * (v₂ : K) * c₁ * c₁ * c₂)) / ((288 : K))), (((-(729 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂ * s * s * s + (1944 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂ * s * s - (1728 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂ * s + (512 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂ + (2187 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂ * s * s * s - (1944 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂ * s * s + (1728 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂ * s - (1536 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂ - (1458 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂ * s * s * s + (1024 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂)) / ((10368 : K)))]⟩,
       ⟨2, 0, [(1 : K)]⟩,
       ⟨2, 0, [((((2 : K) * c₁)) / (c₂)), ((((3 : K) * (v₂ : K) * c₁ * c₁ * s + (8 : K) * (v₂ : K) * c₁ * c₁ + (3 : K) * c₁ * c₁ * s + (8 : K) * c₁ * c₁)) / ((2 : K) * c₂))]⟩,
       ⟨1, 0, [(2 : K)]⟩,
       ⟨1, 0, [((((2 : K) * c₁)) / (c₂))]⟩,
       ⟨4, 2, [(((c₁ * c₁ * c₁ * s)) / (c₂ * c₂ * c₂)), (((-(3 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s * s - (2 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s - (6 : K) * c₁ * c₁ * c₁ * c₁ * s * s - (4 : K) * c₁ * c₁ * c₁ * c₁ * s)) / ((4 : K) * c₂ * c₂ * c₂)), ((((9 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s + (12 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s + (4 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s + (45 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s + (44 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s + (20 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s + (54 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s + (40 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s + (24 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s)) / ((32 : K) * c₂ * c₂ * c₂)), (((-(27 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s - (54 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s - (36 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (8 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s - (243 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s - (342 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s - (228 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (72 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s - (702 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s - (684 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s - (456 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (208 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s - (648 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s - (432 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s - (288 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (192 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s)) / ((384 : K) * c₂ * c₂ * c₂))]⟩,
       ⟨4, 2, [(((c₁ * c₁ * s)) / (c₂ * c₂)), ((((3 : K) * (v₂ : K) * c₁ * c₁ * c₁ * s * s + (2 : K) * (v₂ : K) * c₁ * c₁ * c₁ * s)) / ((4 : K) * c₂ * c₂)), ((((9 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s * s * s + (12 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s * s + (4 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s - (9 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s * s * s + (4 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s * s - (4 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s)) / ((32 : K) * c₂ * c₂)), ((((27 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s + (54 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s + (36 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s + (8 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s - (81 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s - (18 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s - (12 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (24 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s + (54 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s - (36 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s - (24 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s + (16 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s)) / ((384 : K) * c₂ * c₂))]⟩,
       ⟨2, 0, [(((c₁ * c₁)) / (c₂ * c₂)), (((-(7 : K) * (v₂ : K) * c₁ * c₁ * c₁ - (7 : K) * c₁ * c₁ * c₁)) / ((3 : K) * c₂ * c₂))]⟩,
       ⟨4, 1, [((((2 : K) * c₁ * c₁ * c₁ * c₁)) / ((3 : K) * c₂ * c₂ * c₂ * c₂)), (((-(9 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s - (20 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (9 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s - (28 : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / ((18 : K) * c₂ * c₂ * c₂ * c₂)), ((((81 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s + (360 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s + (400 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (81 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s + (864 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s + (1256 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (504 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s + (984 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / ((432 : K) * c₂ * c₂ * c₂ * c₂)), (((-(729 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s - (4860 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (10800 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s - (8000 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (11664 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (44712 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s - (41760 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (729 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s - (6804 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (60480 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s - (72352 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (26568 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s - (41664 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / ((15552 : K) * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨4, 1, [((((2 : K) * c₁ * c₁ * c₁)) / ((3 : K) * c₂ * c₂ * c₂)), ((((9 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s - (8 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (9 : K) * c₁ * c₁ * c₁ * c₁ * s - (16 : K) * c₁ * c₁ * c₁ * c₁)) / ((18 : K) * c₂ * c₂ * c₂)), ((((81 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (144 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s + (64 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (243 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (432 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s + (320 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (162 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (288 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s + (384 : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / ((432 : K) * c₂ * c₂ * c₂)), ((((729 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s - (1944 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s + (1728 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s - (512 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (4374 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s - (9720 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s + (10368 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s - (4608 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (8019 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s - (15552 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s + (19008 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s - (13312 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (4374 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s - (7776 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s + (10368 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s - (12288 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / ((15552 : K) * c₂ * c₂ * c₂))]⟩,
       ⟨2, 5, [((((9 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s - (2 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s + (9 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s - (2 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s)) / ((12 : K) * c₂ * c₂ * c₂ * c₂ * c₂ * c₂)), (((-(126 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s + (28 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (81 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s - (342 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s + (96 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (81 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s - (216 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s + (68 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s)) / ((144 : K) * c₂ * c₂ * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨2, 2, [(((-c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s)) / (c₂ * c₂ * c₂ * c₂ * c₂ * c₂)), ((((9 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s + (10 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s + (18 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s + (16 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s)) / ((12 : K) * c₂ * c₂ * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨2, 5, [(((-(9 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s + (2 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (9 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s + (2 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s)) / ((6 : K) * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ * c₂)), (((-(81 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s - (72 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s + (20 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (81 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s - (54 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s + (18 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s - (20 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s)) / ((72 : K) * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨2, 5, [(((-(9 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s + (2 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (9 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s + (2 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s)) / ((12 : K) * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ * c₂)), (((-(90 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s + (20 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s + (81 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s - (90 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s + (81 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s - (20 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s)) / ((144 : K) * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 2, [(((-c₁ * c₁ * c₁ * c₁ * c₁ * s)) / (c₂ * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 2, [(((-c₁ * c₁ * c₁ * c₁ * c₁ * s)) / (c₂ * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨2, 3, [(((-(9 : K) * (v₂ : K) * c₁ * c₁ * c₁ * s * s + (2 : K) * (v₂ : K) * c₁ * c₁ * c₁ * s - (9 : K) * c₁ * c₁ * c₁ * s * s + (2 : K) * c₁ * c₁ * c₁ * s)) / ((6 : K) * c₂)), (((-(81 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s * s * s - (72 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s * s + (20 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s - (162 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s * s * s - (117 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s * s + (26 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s - (81 : K) * c₁ * c₁ * c₁ * c₁ * s * s * s - (45 : K) * c₁ * c₁ * c₁ * c₁ * s * s + (6 : K) * c₁ * c₁ * c₁ * c₁ * s)) / ((36 : K) * c₂))]⟩,
       ⟨2, 3, [(((-(9 : K) * (v₂ : K) * c₁ * c₁ * c₁ * s * s + (2 : K) * (v₂ : K) * c₁ * c₁ * c₁ * s - (9 : K) * c₁ * c₁ * c₁ * s * s + (2 : K) * c₁ * c₁ * c₁ * s)) / ((12 : K) * c₂)), (((-(81 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s * s * s - (162 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s * s + (40 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s - (162 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s * s * s - (270 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s * s + (52 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s - (81 : K) * c₁ * c₁ * c₁ * c₁ * s * s * s - (108 : K) * c₁ * c₁ * c₁ * c₁ * s * s + (12 : K) * c₁ * c₁ * c₁ * c₁ * s)) / ((144 : K) * c₂))]⟩,
       ⟨1, 0, [(((-c₂)) / (c₁))]⟩,
       ⟨2, -3, [(((-(6 : K) * c₂)) / (((v₂ : K) + (1 : K)) * s * c₁ * c₁ * c₁ * (((9 : K) * s) - (2 : K)))), ((((81 : K) * (v₂ : K) * c₂ * s * s + (72 : K) * (v₂ : K) * c₂ * s - (20 : K) * (v₂ : K) * c₂ + (81 : K) * c₂ * s * s + (45 : K) * c₂ * s - (6 : K) * c₂)) / (((v₂ : K) + (1 : K)) * s * c₁ * c₁ * (((9 : K) * s) - (2 : K)) * (((9 : K) * s) - (2 : K))))]⟩,
       ⟨2, -3, [(((-(12 : K) * c₂)) / (((v₂ : K) + (1 : K)) * s * c₁ * c₁ * c₁ * (((9 : K) * s) - (2 : K)))), ((((81 : K) * (v₂ : K) * c₂ * s * s + (162 : K) * (v₂ : K) * c₂ * s - (40 : K) * (v₂ : K) * c₂ + (81 : K) * c₂ * s * s + (108 : K) * c₂ * s - (12 : K) * c₂)) / (((v₂ : K) + (1 : K)) * s * c₁ * c₁ * (((9 : K) * s) - (2 : K)) * (((9 : K) * s) - (2 : K))))]⟩,
       ⟨1, 0, [(((-c₁)) / (c₂))]⟩,
       ⟨⟨2, -2, [(((-(6 : K) * c₂)) / (((v₂ : K) + (1 : K)) * c₁ * c₁ * c₁ * (((9 : K) * s) - (2 : K)))), ((((81 : K) * (v₂ : K) * c₂ * s * s - (297 : K) * (v₂ : K) * c₂ * s + (62 : K) * (v₂ : K) * c₂ + (81 : K) * c₂ * s * s - (324 : K) * c₂ * s + (76 : K) * c₂)) / (((v₂ : K) + (1 : K)) * c₁ * c₁ * (((9 : K) * s) - (2 : K)) * (((9 : K) * s) - (2 : K))))]⟩, ⟨2, -2, [((((6 : K) * c₂)) / (((v₂ : K) + (1 : K)) * c₁ * c₁ * (((9 : K) * s) - (2 : K)))), (((-(81 : K) * (v₂ : K) * c₂ * s * s + (576 : K) * (v₂ : K) * c₂ * s - (124 : K) * (v₂ : K) * c₂ - (81 : K) * c₂ * s * s + (630 : K) * c₂ * s - (152 : K) * c₂)) / ((2 : K) * ((v₂ : K) + (1 : K)) * c₁ * (((9 : K) * s) - (2 : K)) * (((9 : K) * s) - (2 : K))))]⟩, ⟨2, -3, [(((-(12 : K))) / (((v₂ : K) + (1 : K)) * s * c₁ * c₁ * c₁ * (((9 : K) * s) - (2 : K)))), ((((162 : K) * (v₂ : K) * s * s - (72 : K) * (v₂ : K) * s + (8 : K) * (v₂ : K) + (243 : K) * s * s - (144 : K) * s + (36 : K))) / (((v₂ : K) + (1 : K)) * s * c₁ * c₁ * (((9 : K) * s) - (2 : K)) * (((9 : K) * s) - (2 : K))))]⟩, ⟨2, -3, [(((12 : K)) / (((v₂ : K) + (1 : K)) * s * c₁ * c₁ * (((9 : K) * s) - (2 : K)))), (((-(81 : K) * (v₂ : K) * s * s + (54 : K) * (v₂ : K) * s - (8 : K) * (v₂ : K) - (81 : K) * s * s + (108 : K) * s - (36 : K))) / (((v₂ : K) + (1 : K)) * c₁ * s * (((9 : K) * s) - (2 : K)) * (((9 : K) * s) - (2 : K))))]⟩⟩,
       ⟨⟨1, 3, [(((-(9 : K) * (v₂ : K) * c₁ * c₁ * c₁ * s * s + (2 : K) * (v₂ : K) * c₁ * c₁ * c₁ * s - (9 : K) * c₁ * c₁ * c₁ * s * s + (2 : K) * c₁ * c₁ * c₁ * s)) / ((6 : K) * c₂))]⟩, ⟨1, 1, [((((9 : K) * (v₂ : K) * c₁ * c₁ * c₂ * s - (2 : K) * (v₂ : K) * c₁ * c₁ * c₂ + (9 : K) * c₁ * c₁ * c₂ * s - (2 : K) * c₁ * c₁ * c₂)) / ((6 : K)))]⟩, ⟨1, 2, [(((c₁ * c₁ * s)) / (c₂ * c₂ * c₂))]⟩, ⟨1, 0, [(((-c₁)) / (c₂))]⟩⟩,
       ⟨⟨1, 3, [(((-(9 : K) * (v₂ : K) * c₁ * c₁ * c₁ * s * s + (2 : K) * (v₂ : K) * c₁ * c₁ * c₁ * s - (9 : K) * c₁ * c₁ * c₁ * s * s + (2 : K) * c₁ * c₁ * c₁ * s)) / ((12 : K) * c₂))]⟩, ⟨1, 2, [(((-(9 : K) * (v₂ : K) * c₁ * c₁ * c₁ * s * s + (2 : K) * (v₂ : K) * c₁ * c₁ * c₁ * s - (9 : K) * c₁ * c₁ * c₁ * s * s + (2 : K) * c₁ * c₁ * c₁ * s)) / ((8 : K)))]⟩, ⟨1, 1, [(((-(2 : K) * c₁)) / ((3 : K) * c₂ * c₂))]⟩, ⟨1, 0, [(((-c₁)) / (c₂))]⟩⟩⟩ := by
  dsimp (config := { zeta := true, beta := true, iota := true, proj := true }) only [B1StepStgCond]
  try generalize h__d2 : (((3 : K) * c₁ * c₂ * s * ((v₂ : K) * (v₂ : K))) + ((6 : K) * c₁ * c₂ * s * (v₂ : K)) + ((3 : K) * c₁ * c₂ * s) + (2 : K)) = d__2 at *
  try generalize h__d4 : ((c₁ * c₂ * s * ((v₂ : K) * (v₂ : K))) + ((2 : K) * c₁ * c₂ * s * (v₂ : K)) + (c₁ * c₂ * s) + (1 : K)) = d__4 at *
  try generalize h__d5 : ((c₁ * c₂ * s * ((v₂ : K) * (v₂ : K))) + ((2 : K) * c₁ * c₂ * s * (v₂ : K)) + (c₁ * c₂ * s) - (1 : K)) = d__5 at *
  try generalize h__d3 : (((9 : K) * s) - (2 : K)) = d__3 at *
  try generalize h__d1 : ((v₂ : K) + (1 : K)) = d__1 at *
  refine ⟨⟨by omega, by omega, by omega, by omega, by omega, by omega,
      by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
      by omega, by omega, by omega, by omega⟩,
     ⟨by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero ((by norm_num : (2 : K) ≠ 0)) (hc2))⟩, by b1_jp,
      (by b1_om), by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (2 : K) ≠ 0)) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (3 : K) ≠ 0)) hc2) hc2) hc2))⟩, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal hc1⟩, by b1_jp,
      (by b1_om), by b1_jp⟩,
     ⟨⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-1 : K) ≠ 0)) hs) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-1 : K) ≠ 0)) hs) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-1 : K) ≠ 0)) hs) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-1 : K) ≠ 0)) hc1) hs) (hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-1 : K) ≠ 0)) hc1) hs) (hc2)), by b1_om, by b1_om, by b1_eq⟩,
      by b1_jp,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (hc1) hc1) (mul_ne_zero (hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩⟩,
     ⟨by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev⟩,
     ⟨by b1_jp, (by b1_om), by b1_jp, by b1_jp,
      by b1_jp, (by b1_om), by b1_jp,
      by b1_jp, by b1_jp, (by b1_om), by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_zto, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hv_nz1) hs) hs) hc1) hc1) hc1) hc1) hc1) hc1) hc1) hc1) hs_nz2) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (12 : K) ≠ 0)) hc2) hc2) hc2) hc2) hc2) hc2))⟩, by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp⟩,
     ⟨⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hs) hc1) hc1) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hs) hc1) hc1) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hs) hc1) hc1) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-1 : K) ≠ 0)) hv_nz1) hs) hc1) hc1) hc1) hs_nz2) (mul_ne_zero ((by norm_num : (6 : K) ≠ 0)) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-1 : K) ≠ 0)) hv_nz1) hs) hc1) hc1) hc1) hs_nz2) (mul_ne_zero ((by norm_num : (12 : K) ≠ 0)) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero ((by norm_num : (-1 : K) ≠ 0)) hc2) (hc1)), by b1_om, by b1_om, by b1_eq⟩,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp⟩⟩

set_option linter.unusedVariables false in
set_option maxHeartbeats 2400000 in
private theorem cHD2_eq1_R3_cond {K : Type u} [Field K] [CharZero K]
    (v₁ v₂ v₃ : ℤ) {c₁ c₂ s : K}
    (hc1 : c₁ ≠ 0) (hc2 : c₂ ≠ 0) (hs : s ≠ 0)
    (hv1 : v₁ = -v₂ - 2)
    (hv2 : 0 ≤ v₂)
    (hv3 : v₃ = 0)
    (hv_nz1 : ((v₂ : K) + (1 : K)) ≠ 0)
    (hs_nz1 : (((3 : K) * c₁ * c₂ * s * ((v₂ : K) * (v₂ : K))) + ((6 : K) * c₁ * c₂ * s * (v₂ : K)) + ((3 : K) * c₁ * c₂ * s) + (2 : K)) ≠ 0)
    (hs_nz2 : (((9 : K) * s) - (2 : K)) ≠ 0)
    (hs_nz3 : ((c₁ * c₂ * s * ((v₂ : K) * (v₂ : K))) + ((2 : K) * c₁ * c₂ * s * (v₂ : K)) + (c₁ * c₂ * s) + (1 : K)) ≠ 0)
    (hs_nz4 : ((c₁ * c₂ * s * ((v₂ : K) * (v₂ : K))) + ((2 : K) * c₁ * c₂ * s * (v₂ : K)) + (c₁ * c₂ * s) - (1 : K)) ≠ 0) :
    B1StepStgCond ⟨.XE (.TL), .XR, .XE (.TL), .XL, .XL, .XE (.TR), .XL, .XL, .XL, .XL, .XR, .XL, .XR, .XL, .XE (.TE 1), .XL⟩ (-v₂ - 2) (v₂) (0) (c₁) c₂
      ⟨(-v₁ + v₂), (v₂ + 1), 1, (v₁ + 1)⟩ ⟨(-2 * v₁ - 2), (-v₁ - 1), (-v₂), (v₁ - v₂)⟩ ⟨(-2 * v₁ - 2), (-v₁ - 1), (-v₁ - v₂ - 1), (-v₂ - 1)⟩
      ⟨⟨2, -2, [(((-(6 : K) * c₂)) / (((v₂ : K) + (1 : K)) * c₁ * c₁ * c₁ * (((9 : K) * s) - (2 : K)))), ((((81 : K) * (v₂ : K) * c₂ * s * s - (297 : K) * (v₂ : K) * c₂ * s + (62 : K) * (v₂ : K) * c₂ + (81 : K) * c₂ * s * s - (324 : K) * c₂ * s + (76 : K) * c₂)) / (((v₂ : K) + (1 : K)) * c₁ * c₁ * (((9 : K) * s) - (2 : K)) * (((9 : K) * s) - (2 : K))))]⟩, ⟨2, -2, [((((6 : K) * c₂)) / (((v₂ : K) + (1 : K)) * c₁ * c₁ * (((9 : K) * s) - (2 : K)))), (((-(81 : K) * (v₂ : K) * c₂ * s * s + (576 : K) * (v₂ : K) * c₂ * s - (124 : K) * (v₂ : K) * c₂ - (81 : K) * c₂ * s * s + (630 : K) * c₂ * s - (152 : K) * c₂)) / ((2 : K) * ((v₂ : K) + (1 : K)) * c₁ * (((9 : K) * s) - (2 : K)) * (((9 : K) * s) - (2 : K))))]⟩, ⟨2, -3, [(((-(12 : K))) / (((v₂ : K) + (1 : K)) * s * c₁ * c₁ * c₁ * (((9 : K) * s) - (2 : K)))), ((((162 : K) * (v₂ : K) * s * s - (72 : K) * (v₂ : K) * s + (8 : K) * (v₂ : K) + (243 : K) * s * s - (144 : K) * s + (36 : K))) / (((v₂ : K) + (1 : K)) * s * c₁ * c₁ * (((9 : K) * s) - (2 : K)) * (((9 : K) * s) - (2 : K))))]⟩, ⟨2, -3, [(((12 : K)) / (((v₂ : K) + (1 : K)) * s * c₁ * c₁ * (((9 : K) * s) - (2 : K)))), (((-(81 : K) * (v₂ : K) * s * s + (54 : K) * (v₂ : K) * s - (8 : K) * (v₂ : K) - (81 : K) * s * s + (108 : K) * s - (36 : K))) / (((v₂ : K) + (1 : K)) * c₁ * s * (((9 : K) * s) - (2 : K)) * (((9 : K) * s) - (2 : K))))]⟩⟩
      ⟨⟨2, 2, [(1 : K), (((-(41 : K) * (v₂ : K) * c₁ - (41 : K) * c₁)) / ((6 : K)))]⟩, ⟨2, 2, [(((-c₁)) / ((3 : K))), ((((7 : K) * (v₂ : K) * c₁ * c₁ + (7 : K) * c₁ * c₁)) / ((9 : K)))]⟩, ⟨2, 0, [(((2 : K)) / (c₂)), (((-(11 : K) * (v₂ : K) * c₁ - (12 : K) * c₁)) / (c₂))]⟩, ⟨2, 0, [(((-(2 : K) * c₁)) / ((3 : K) * c₂)), ((((2 : K) * (v₂ : K) * c₁ * c₁ + (2 : K) * c₁ * c₁)) / ((3 : K) * c₂))]⟩⟩
      ⟨⟨2, 2, [(3 : K), (-(6 : K) * (v₂ : K) * c₁ - (6 : K) * c₁)]⟩, ⟨2, 2, [(-(3 : K) * c₁), ((4 : K) * (v₂ : K) * c₁ * c₁ + (4 : K) * c₁ * c₁)]⟩, ⟨2, 1, [(((3 : K)) / ((2 : K) * c₂)), (((-(3 : K) * (v₂ : K) * c₁ - (4 : K) * c₁)) / (c₂))]⟩, ⟨2, 1, [(((-(3 : K) * c₁)) / ((2 : K) * c₂)), ((((2 : K) * (v₂ : K) * c₁ * c₁ + (2 : K) * c₁ * c₁)) / (c₂))]⟩⟩
      ⟨(-3 * v₁ + v₂ - 2), (-2 * v₁ + v₂ - 1), (-2 * v₁ - 1), (-v₁ - 1)⟩ ⟨0, (v₁ + 1), (-v₁ - v₂ - 1), (-v₂ - 1)⟩ ⟨0, (v₁ - v₂), 1, (v₁ - v₂)⟩
      ⟨⟨2, -5, [(((-(72 : K) * c₂)) / (((v₂ : K) + (1 : K)) * ((v₂ : K) + (1 : K)) * s * c₁ * c₁ * c₁ * c₁ * c₁ * (((9 : K) * s) - (2 : K)) * (((9 : K) * s) - (2 : K)))), ((((1458 : K) * (v₂ : K) * c₂ * s * s - (3888 : K) * (v₂ : K) * c₂ * s + (792 : K) * (v₂ : K) * c₂ + (1458 : K) * c₂ * s * s - (4536 : K) * c₂ * s + (1128 : K) * c₂)) / (((v₂ : K) + (1 : K)) * ((v₂ : K) + (1 : K)) * s * c₁ * c₁ * c₁ * c₁ * (((9 : K) * s) - (2 : K)) * (((9 : K) * s) - (2 : K)) * (((9 : K) * s) - (2 : K))))]⟩,
       ⟨2, 2, [(((-(2 : K) * c₁)) / ((3 : K) * c₂)), ((((47 : K) * (v₂ : K) * c₁ * c₁ + (47 : K) * c₁ * c₁)) / ((9 : K) * c₂))]⟩,
       ⟨2, 3, [(((-(9 : K) * c₁)) / ((2 : K) * c₂)), ((((15 : K) * (v₂ : K) * c₁ * c₁ + (15 : K) * c₁ * c₁)) / (c₂))]⟩,
       ⟨2, 0, [(((-(6 : K) * c₂)) / (((v₂ : K) + (1 : K)) * c₁ * c₁ * c₁ * (((9 : K) * s) - (2 : K)))), ((((81 : K) * (v₂ : K) * c₂ * s * s + (72 : K) * (v₂ : K) * c₂ * s - (20 : K) * (v₂ : K) * c₂ + (81 : K) * c₂ * s * s + (45 : K) * c₂ * s - (6 : K) * c₂)) / (((v₂ : K) + (1 : K)) * c₁ * c₁ * (((9 : K) * s) - (2 : K)) * (((9 : K) * s) - (2 : K))))]⟩,
       ⟨2, -1, [(((-(36 : K))) / (((v₂ : K) + (1 : K)) * s * c₁ * c₁ * c₁ * (((9 : K) * s) - (2 : K)))), ((((486 : K) * (v₂ : K) * s * s + (432 : K) * (v₂ : K) * s - (120 : K) * (v₂ : K) + (1053 : K) * s * s + (144 : K) * s - (36 : K))) / (((v₂ : K) + (1 : K)) * s * c₁ * c₁ * (((9 : K) * s) - (2 : K)) * (((9 : K) * s) - (2 : K))))]⟩,
       ⟨2, -1, [(((18 : K)) / (((v₂ : K) + (1 : K)) * c₂ * c₁ * c₁ * (((9 : K) * s) - (2 : K)))), (((-(243 : K) * (v₂ : K) * s * s - (216 : K) * (v₂ : K) * s + (60 : K) * (v₂ : K) - (243 : K) * s * s - (216 : K) * s + (36 : K))) / (((v₂ : K) + (1 : K)) * c₁ * c₂ * (((9 : K) * s) - (2 : K)) * (((9 : K) * s) - (2 : K))))]⟩,
       ⟨2, -2, [(((18 : K)) / (((v₂ : K) + (1 : K)) * c₂ * s * c₁ * c₁ * (((9 : K) * s) - (2 : K)))), (((-(243 : K) * (v₂ : K) * s * s - (486 : K) * (v₂ : K) * s + (120 : K) * (v₂ : K) - (567 : K) * s * s - (468 : K) * s + (84 : K))) / ((2 : K) * ((v₂ : K) + (1 : K)) * c₁ * c₂ * s * (((9 : K) * s) - (2 : K)) * (((9 : K) * s) - (2 : K))))]⟩,
       ⟨2, 1, [(((c₁ * c₁)) / (c₂ * c₂)), (((-(7 : K) * (v₂ : K) * c₁ * c₁ * c₁ - (7 : K) * c₁ * c₁ * c₁)) / ((3 : K) * c₂ * c₂))]⟩,
       ⟨2, -1, [(((-(216 : K) * c₂)) / (((v₂ : K) + (1 : K)) * ((v₂ : K) + (1 : K)) * s * c₁ * c₁ * c₁ * c₁ * c₁ * (((9 : K) * s) - (2 : K)) * (((9 : K) * s) - (2 : K)))), ((((4374 : K) * (v₂ : K) * c₂ * s * s + (5508 : K) * (v₂ : K) * c₂ * s - (1440 : K) * (v₂ : K) * c₂ + (4374 : K) * c₂ * s * s + (3564 : K) * c₂ * s - (432 : K) * c₂)) / (((v₂ : K) + (1 : K)) * ((v₂ : K) + (1 : K)) * s * c₁ * c₁ * c₁ * c₁ * (((9 : K) * s) - (2 : K)) * (((9 : K) * s) - (2 : K)) * (((9 : K) * s) - (2 : K))))]⟩,
       ⟨2, 0, [(((36 : K)) / (((v₂ : K) + (1 : K)) * s * c₂ * c₂ * (((9 : K) * s) - (2 : K)))), (((-(243 : K) * (v₂ : K) * c₁ * s * s - (1242 : K) * (v₂ : K) * c₁ * s + (288 : K) * (v₂ : K) * c₁ - (243 : K) * c₁ * s * s - (1080 : K) * c₁ * s + (204 : K) * c₁)) / (((v₂ : K) + (1 : K)) * s * c₂ * c₂ * (((9 : K) * s) - (2 : K)) * (((9 : K) * s) - (2 : K))))]⟩,
       ⟨2, 1, [(((6 : K)) / (((v₂ : K) + (1 : K)) * c₂ * (((9 : K) * s) - (2 : K)))), (((-(81 : K) * (v₂ : K) * c₁ * s * s - (414 : K) * (v₂ : K) * c₁ * s + (96 : K) * (v₂ : K) * c₁ - (81 : K) * c₁ * s * s - (360 : K) * c₁ * s + (68 : K) * c₁)) / ((2 : K) * ((v₂ : K) + (1 : K)) * c₂ * (((9 : K) * s) - (2 : K)) * (((9 : K) * s) - (2 : K))))]⟩,
       ⟨2, 2, [(((-(12 : K))) / (((v₂ : K) + (1 : K)) * c₁ * (((9 : K) * s) - (2 : K)))), ((((162 : K) * (v₂ : K) * s * s + (396 : K) * (v₂ : K) * s - (96 : K) * (v₂ : K) + (162 : K) * s * s + (342 : K) * s - (68 : K))) / (((v₂ : K) + (1 : K)) * (((9 : K) * s) - (2 : K)) * (((9 : K) * s) - (2 : K))))]⟩,
       ⟨2, 1, [(((12 : K)) / (((v₂ : K) + (1 : K)) * c₁ * s * (((9 : K) * s) - (2 : K)))), (((-(81 : K) * (v₂ : K) * s * s - (414 : K) * (v₂ : K) * s + (96 : K) * (v₂ : K) + (27 : K) * s * s - (384 : K) * s + (68 : K))) / (((v₂ : K) + (1 : K)) * s * (((9 : K) * s) - (2 : K)) * (((9 : K) * s) - (2 : K))))]⟩,
       ⟨2, 0, [(((-(216 : K))) / (((v₂ : K) + (1 : K)) * ((v₂ : K) + (1 : K)) * c₂ * s * c₁ * c₁ * c₁ * (((9 : K) * s) - (2 : K)) * (((9 : K) * s) - (2 : K)))), ((((4374 : K) * (v₂ : K) * s * s + (10044 : K) * (v₂ : K) * s - (2448 : K) * (v₂ : K) + (4374 : K) * s * s + (8100 : K) * s - (1440 : K))) / (((v₂ : K) + (1 : K)) * ((v₂ : K) + (1 : K)) * c₂ * s * c₁ * c₁ * (((9 : K) * s) - (2 : K)) * (((9 : K) * s) - (2 : K)) * (((9 : K) * s) - (2 : K))))]⟩,
       ⟨2, 0, [((((6 : K) * c₂)) / (((v₂ : K) + (1 : K)) * c₁ * c₁ * (((9 : K) * s) - (2 : K)))), (((-(81 : K) * (v₂ : K) * c₂ * s * s - (162 : K) * (v₂ : K) * c₂ * s + (40 : K) * (v₂ : K) * c₂ - (81 : K) * c₂ * s * s - (108 : K) * c₂ * s + (12 : K) * c₂)) / ((2 : K) * ((v₂ : K) + (1 : K)) * c₁ * (((9 : K) * s) - (2 : K)) * (((9 : K) * s) - (2 : K))))]⟩,
       ⟨2, -1, [(((36 : K)) / (((v₂ : K) + (1 : K)) * s * c₁ * c₁ * (((9 : K) * s) - (2 : K)))), (((-(243 : K) * (v₂ : K) * s * s - (486 : K) * (v₂ : K) * s + (120 : K) * (v₂ : K) - (243 : K) * s * s - (324 : K) * s + (36 : K))) / (((v₂ : K) + (1 : K)) * c₁ * s * (((9 : K) * s) - (2 : K)) * (((9 : K) * s) - (2 : K))))]⟩,
       ⟨2, 1, [((((9 : K) * (v₂ : K) * c₁ * c₁ * c₂ * s - (2 : K) * (v₂ : K) * c₁ * c₁ * c₂ + (9 : K) * c₁ * c₁ * c₂ * s - (2 : K) * c₁ * c₁ * c₂)) / ((18 : K))), ((((81 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂ * s * s + (72 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂ * s - (20 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂ + (216 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂ * s * s + (105 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂ * s - (26 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂ + (135 : K) * c₁ * c₁ * c₁ * c₂ * s * s + (33 : K) * c₁ * c₁ * c₁ * c₂ * s - (6 : K) * c₁ * c₁ * c₁ * c₂)) / ((108 : K)))]⟩,
       ⟨2, 3, [((((9 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s * s - (2 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s + (9 : K) * c₁ * c₁ * c₁ * c₁ * s * s - (2 : K) * c₁ * c₁ * c₁ * c₁ * s)) / ((18 : K) * c₂)), ((((81 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s - (90 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s + (16 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s + (162 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s - (234 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s + (60 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s + (81 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s - (144 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s + (44 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s)) / ((216 : K) * c₂))]⟩,
       ⟨2, 0, [(1 : K), (((-(7 : K) * c₁ * s)) / ((4 : K)))]⟩,
       ⟨2, 0, [(1 : K), ((((2 : K) * c₁ * s - c₁)) / ((2 : K)))]⟩,
       ⟨2, 0, [(1 : K), (((-(3 : K) * c₁ * s - (2 : K) * c₁)) / ((3 : K)))]⟩,
       ⟨2, 0, [c₁, ((((7 : K) * (v₂ : K) * c₁ * c₁ * s + (14 : K) * c₁ * c₁ * s)) / ((4 : K)))]⟩,
       ⟨1, 0, [c₂]⟩,
       ⟨1, 0, [(1 : K)]⟩,
       ⟨1, 0, [c₁]⟩,
       ⟨1, 0, [c₂]⟩,
       ⟨2, 0, [(1 : K)]⟩,
       ⟨1, 0, [c₁]⟩,
       ⟨1, 0, [c₂]⟩,
       ⟨2, 0, [(1 : K)]⟩,
       ⟨2, -1, [(((-(36 : K))) / (((v₂ : K) + (1 : K)) * s * c₁ * c₁ * (((9 : K) * s) - (2 : K)))), (((-(81 : K) * (v₂ : K) * s * s + (558 : K) * (v₂ : K) * s - (120 : K) * (v₂ : K) - (81 : K) * s * s + (396 : K) * s - (36 : K))) / (((v₂ : K) + (1 : K)) * c₁ * s * (((9 : K) * s) - (2 : K)) * (((9 : K) * s) - (2 : K))))]⟩,
       ⟨1, -1, [(((-(36 : K) * c₂)) / (((v₂ : K) + (1 : K)) * s * c₁ * c₁ * c₁ * (((9 : K) * s) - (2 : K))))]⟩,
       ⟨1, -2, [((((1296 : K) * c₂)) / (((v₂ : K) + (1 : K)) * ((v₂ : K) + (1 : K)) * s * s * c₁ * c₁ * c₁ * c₁ * c₁ * (((9 : K) * s) - (2 : K)) * (((9 : K) * s) - (2 : K))))]⟩,
       ⟨1, -1, [(((18 : K)) / (((v₂ : K) + (1 : K)) * c₁ * c₂ * (((9 : K) * s) - (2 : K))))]⟩,
       ⟨2, 0, [(1 : K)]⟩,
       ⟨2, 1, [(((c₁ * c₁)) / (c₂ * c₂)), (((-(7 : K) * (v₂ : K) * c₁ * c₁ * c₁ - (7 : K) * c₁ * c₁ * c₁)) / ((3 : K) * c₂ * c₂))]⟩,
       ⟨1, -1, [(((18 : K)) / (((v₂ : K) + (1 : K)) * s * c₂ * c₂ * (((9 : K) * s) - (2 : K))))]⟩,
       ⟨2, 1, [(((c₁ * c₁)) / (c₂ * c₂)), (((-(7 : K) * (v₂ : K) * c₁ * c₁ * c₁ - (7 : K) * c₁ * c₁ * c₁)) / ((3 : K) * c₂ * c₂))]⟩,
       ⟨1, 0, [((((18 : K) * c₁)) / (((v₂ : K) + (1 : K)) * c₂ * c₂ * c₂ * (((9 : K) * s) - (2 : K))))]⟩,
       ⟨1, -1, [(((648 : K)) / (((v₂ : K) + (1 : K)) * ((v₂ : K) + (1 : K)) * c₁ * s * c₂ * c₂ * c₂ * (((9 : K) * s) - (2 : K)) * (((9 : K) * s) - (2 : K))))]⟩,
       ⟨1, -1, [(((648 : K)) / (((v₂ : K) + (1 : K)) * ((v₂ : K) + (1 : K)) * c₁ * s * c₂ * c₂ * c₂ * (((9 : K) * s) - (2 : K)) * (((9 : K) * s) - (2 : K))))]⟩,
       ⟨1, -1, [(((648 : K)) / (((v₂ : K) + (1 : K)) * ((v₂ : K) + (1 : K)) * c₁ * s * c₂ * c₂ * c₂ * (((9 : K) * s) - (2 : K)) * (((9 : K) * s) - (2 : K))))]⟩,
       ⟨1, 1, [(((-(36 : K) * c₁)) / ((((9 : K) * s) - (2 : K)) * c₂ * c₂))]⟩,
       ⟨1, 1, [(((-(36 : K) * c₁)) / ((((9 : K) * s) - (2 : K)) * c₂ * c₂))]⟩,
       ⟨1, 0, [(-(1 : K))]⟩,
       ⟨1, 0, [(-(1 : K))]⟩,
       ⟨1, 2, [((((9 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₂ * s * s - (2 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₂ * s + (18 : K) * (v₂ : K) * c₁ * c₁ * c₂ * s * s - (4 : K) * (v₂ : K) * c₁ * c₁ * c₂ * s + (9 : K) * c₁ * c₁ * c₂ * s * s - (2 : K) * c₁ * c₁ * c₂ * s)) / ((18 : K)))]⟩,
       ⟨1, 0, [(-(1 : K))]⟩,
       ⟨1, 0, [(-(1 : K))]⟩,
       ⟨1, -2, [(((18 : K)) / (((v₂ : K) + (1 : K)) * ((v₂ : K) + (1 : K)) * c₂ * s * c₁ * c₁ * (((9 : K) * s) - (2 : K))))]⟩,
       ⟨⟨1, 0, [((((6 : K) * c₂)) / (((v₂ : K) + (1 : K)) * c₁ * c₁ * c₁ * (((9 : K) * s) - (2 : K))))]⟩, ⟨1, 0, [(((-(6 : K) * c₂)) / (((v₂ : K) + (1 : K)) * c₁ * c₁ * (((9 : K) * s) - (2 : K))))]⟩, ⟨1, -1, [(((36 : K)) / (((v₂ : K) + (1 : K)) * s * c₁ * c₁ * c₁ * (((9 : K) * s) - (2 : K))))]⟩, ⟨1, -1, [(((-(36 : K))) / (((v₂ : K) + (1 : K)) * s * c₁ * c₁ * (((9 : K) * s) - (2 : K))))]⟩⟩,
       ⟨⟨1, 0, [(-(1 : K))]⟩, ⟨1, -1, [(((-(1 : K))) / (s * ((v₂ : K) + (1 : K))))]⟩, ⟨1, -1, [(((18 : K)) / (((v₂ : K) + (1 : K)) * c₂ * c₁ * c₁ * (((9 : K) * s) - (2 : K))))]⟩, ⟨1, -2, [(((18 : K)) / (((v₂ : K) + (1 : K)) * ((v₂ : K) + (1 : K)) * c₂ * s * c₁ * c₁ * (((9 : K) * s) - (2 : K))))]⟩⟩,
       ⟨⟨1, 0, [(-(1 : K))]⟩, ⟨1, 3, [(((-(9 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s * s + (2 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s - (9 : K) * c₁ * c₁ * c₁ * c₁ * s * s + (2 : K) * c₁ * c₁ * c₁ * c₁ * s)) / ((18 : K) * c₂))]⟩, ⟨1, 0, [((v₂ : K) + (1 : K))]⟩, ⟨1, 3, [((((9 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s * s - (2 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s + (18 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s * s - (4 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s + (9 : K) * c₁ * c₁ * c₁ * c₁ * s * s - (2 : K) * c₁ * c₁ * c₁ * c₁ * s)) / ((18 : K) * c₂))]⟩⟩⟩ := by
  dsimp (config := { zeta := true, beta := true, iota := true, proj := true }) only [B1StepStgCond]
  try generalize h__d2 : (((3 : K) * c₁ * c₂ * s * ((v₂ : K) * (v₂ : K))) + ((6 : K) * c₁ * c₂ * s * (v₂ : K)) + ((3 : K) * c₁ * c₂ * s) + (2 : K)) = d__2 at *
  try generalize h__d4 : ((c₁ * c₂ * s * ((v₂ : K) * (v₂ : K))) + ((2 : K) * c₁ * c₂ * s * (v₂ : K)) + (c₁ * c₂ * s) + (1 : K)) = d__4 at *
  try generalize h__d5 : ((c₁ * c₂ * s * ((v₂ : K) * (v₂ : K))) + ((2 : K) * c₁ * c₂ * s * (v₂ : K)) + (c₁ * c₂ * s) - (1 : K)) = d__5 at *
  try generalize h__d3 : (((9 : K) * s) - (2 : K)) = d__3 at *
  try generalize h__d1 : ((v₂ : K) + (1 : K)) = d__1 at *
  refine ⟨⟨by omega, by omega, by omega, by omega, by omega, by omega,
      by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
      by omega, by omega, by omega, by omega⟩,
     ⟨by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero ((by norm_num : (-36 : K) ≠ 0)) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hv_nz1) hs) hc1) hc1) hc1) hs_nz2))⟩, by b1_jp,
      (by b1_om), by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero ((by norm_num : (18 : K) ≠ 0)) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hv_nz1) hc2) hs) hc1) hc1) hs_nz2))⟩, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero ((by norm_num : (12 : K) ≠ 0)) (mul_ne_zero (mul_ne_zero (mul_ne_zero (hv_nz1) hc1) hs) hs_nz2))⟩, by b1_jp,
      (by b1_om), by b1_jp⟩,
     ⟨⟨by b1_om, by b1_nz_goal (div_ne_zero ((by norm_num : (-216 : K) ≠ 0)) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hv_nz1) hv_nz1) hc2) hs) hc1) hc1) hc1) hs_nz2) hs_nz2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero ((by norm_num : (-216 : K) ≠ 0)) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hv_nz1) hv_nz1) hc2) hs) hc1) hc1) hc1) hs_nz2) hs_nz2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero ((by norm_num : (-216 : K) ≠ 0)) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hv_nz1) hv_nz1) hc2) hs) hc1) hc1) hc1) hs_nz2) hs_nz2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero ((by norm_num : (-216 : K) ≠ 0)) hc2) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hv_nz1) hv_nz1) hs) hc1) hc1) hc1) hc1) hc1) hs_nz2) hs_nz2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero ((by norm_num : (-216 : K) ≠ 0)) hc2) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hv_nz1) hv_nz1) hs) hc1) hc1) hc1) hc1) hc1) hs_nz2) hs_nz2)), by b1_om, by b1_om, by b1_eq⟩,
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
      ⟨by b1_om, by b1_om, by b1_om, by b1_zto, by b1_nz_goal (div_ne_zero (mul_ne_zero ((by norm_num : (-36 : K) ≠ 0)) hc1) (mul_ne_zero (mul_ne_zero (hs_nz2) hc2) hc2))⟩, by b1_jp,
      (by b1_om), by b1_jp⟩,
     ⟨⟨by b1_om, by b1_nz_goal (div_ne_zero ((by norm_num : (-648 : K) ≠ 0)) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hv_nz1) hv_nz1) hc1) hs) hc2) hc2) hc2) hs_nz2) hs_nz2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero ((by norm_num : (-648 : K) ≠ 0)) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hv_nz1) hv_nz1) hc1) hs) hc2) hc2) hc2) hs_nz2) hs_nz2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero ((by norm_num : (-648 : K) ≠ 0)) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hv_nz1) hv_nz1) hc1) hs) hc2) hc2) hc2) hs_nz2) hs_nz2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (by norm_num : (-1 : K) ≠ 0), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (by norm_num : (-1 : K) ≠ 0), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hv_nz1) hv_nz1) hc2) hs) hc1) hc1) hs_nz2) ((by norm_num : (18 : K) ≠ 0))), by b1_om, by b1_om, by b1_eq⟩,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp⟩⟩

set_option maxHeartbeats 6000000 in
theorem classB1_cHD2_eq1_norm {K : Type u} [Field K] [CharZero K]
    {F₀ F₁ F₂ F₃ : RatFunc K} {v₁ v₂ v₃ : ℤ} {c₁ c₂ : K}
    (hc1 : c₁ ≠ 0) (hc2 : c₂ ≠ 0)
    (hF₀ : HasOrdVal F₀ 0 1) (hF₁ : HasOrdVal F₁ v₁ c₁)
    (hF₂ : HasOrdVal F₂ v₂ c₂) (hF₃ : HasOrdVal F₃ v₃ 1)
    (hv1 : v₁ = -v₂ - 2) (hv2 : 0 ≤ v₂) (hv3 : v₃ = 0) :
    B1NormGoal F₀ F₁ F₂ F₃ := by
  rw [hv1] at hF₁
  rw [hv3] at hF₃
  have hv_nz1 : ((v₂ : K) + (1 : K)) ≠ 0 := by
    have heq : ((v₂ : K) + (1 : K)) = (((v₂ + (1 : ℤ)) : ℤ) : K) := by push_cast; ring
    rw [heq]; exact Int.cast_ne_zero.mpr (by omega)
  let sP0 : Polynomial K := polyOfList [(2 : K), (((3 : K) * c₁ * c₂ * ((v₂ : K) * (v₂ : K))) + ((6 : K) * c₁ * c₂ * (v₂ : K)) + ((3 : K) * c₁ * c₂))]
  let sP1 : Polynomial K := polyOfList [(-2 : K), (9 : K)]
  let sP2 : Polynomial K := polyOfList [(1 : K), ((c₁ * c₂ * ((v₂ : K) * (v₂ : K))) + ((2 : K) * c₁ * c₂ * (v₂ : K)) + (c₁ * c₂))]
  let sP3 : Polynomial K := polyOfList [(-1 : K), ((c₁ * c₂ * ((v₂ : K) * (v₂ : K))) + ((2 : K) * c₁ * c₂ * (v₂ : K)) + (c₁ * c₂))]
  obtain ⟨s, hs, hs_all⟩ := exists_ne_zero_eval_ne_zero [sP0, sP1, sP2, sP3] (by
    intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl
    · exact poly_ne_zero_of_coeff 0 (by rw [polyOfList_coeff]; dsimp [listCoeff, List.getD]; exact (by norm_num : (2 : K) ≠ 0))
    · exact poly_ne_zero_of_coeff 0 (by rw [polyOfList_coeff]; dsimp [listCoeff, List.getD]; exact (by norm_num : (-2 : K) ≠ 0))
    · exact poly_ne_zero_of_coeff 0 (by rw [polyOfList_coeff]; dsimp [listCoeff, List.getD]; exact (by norm_num : (1 : K) ≠ 0))
    · exact poly_ne_zero_of_coeff 0 (by rw [polyOfList_coeff]; dsimp [listCoeff, List.getD]; exact (by norm_num : (-1 : K) ≠ 0))
  )
  have hs_nz1 : (((3 : K) * c₁ * c₂ * s * ((v₂ : K) * (v₂ : K))) + ((6 : K) * c₁ * c₂ * s * (v₂ : K)) + ((3 : K) * c₁ * c₂ * s) + (2 : K)) ≠ 0 := by
    have hev := hs_all sP0 (by simp)
    convert hev using 1; simp only [sP0, polyOfList, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_zero]; ring
  have hs_nz2 : (((9 : K) * s) - (2 : K)) ≠ 0 := by
    have hev := hs_all sP1 (by simp)
    convert hev using 1; simp only [sP1, polyOfList, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_zero]; ring
  have hs_nz3 : ((c₁ * c₂ * s * ((v₂ : K) * (v₂ : K))) + ((2 : K) * c₁ * c₂ * s * (v₂ : K)) + (c₁ * c₂ * s) + (1 : K)) ≠ 0 := by
    have hev := hs_all sP2 (by simp)
    convert hev using 1; simp only [sP2, polyOfList, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_zero]; ring
  have hs_nz4 : ((c₁ * c₂ * s * ((v₂ : K) * (v₂ : K))) + ((2 : K) * c₁ * c₂ * s * (v₂ : K)) + (c₁ * c₂ * s) - (1 : K)) ≠ 0 := by
    have hev := hs_all sP3 (by simp)
    convert hev using 1; simp only [sP3, polyOfList, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_zero]; ring
  have hcM0 := cHD2_eq1_M0_cond v₁ v₂ v₃ hc1 hc2 hs hv1 hv2 hv3 hv_nz1 hs_nz1 hs_nz2 hs_nz3 hs_nz4
  have hM0 := mkB1CurveBlockD_xtK hF₀ hF₁ hF₂ hF₃ 5 (by b1_om) (-v₂) (-v₁ - 1) 1 (by b1_om) 0 1
    (C_k := (((1 : K)) / (c₂))) (A_k := s) (div_ne_zero ((by norm_num : (1 : K) ≠ 0)) (hc2)) hs (.XE (.TE 0)) (.XL) hcM0.1 hcM0.2.1
    (v₁ - v₂) 0 _ _ (by b1_om) (by b1_om) hcM0.2.2.1 hcM0.2.2.2
  have hcM1 := cHD2_eq1_M1_cond v₁ v₂ v₃ hc1 hc2 hs hv1 hv2 hv3 hv_nz1 hs_nz1 hs_nz2 hs_nz3 hs_nz4
  have hM1 := mkB1CurveBlockD_xtK hF₀ hF₁ hF₂ hF₃ 5 (by b1_om) (-v₂) (-v₁ - 1) 1 (by b1_om) 0 1
    (C_k := (((2 : K)) / (c₂))) (A_k := (1 : K)) (div_ne_zero ((by norm_num : (2 : K) ≠ 0)) (hc2)) (by norm_num : (1 : K) ≠ 0) (.XE (.TE 0)) (.XL) hcM1.1 hcM1.2.1
    (v₁ - v₂) 0 _ _ (by b1_om) (by b1_om) hcM1.2.2.1 hcM1.2.2.2
  have hcM2 := cHD2_eq1_M2_cond v₁ v₂ v₃ hc1 hc2 hs hv1 hv2 hv3 hv_nz1 hs_nz1 hs_nz2 hs_nz3 hs_nz4
  have hM2 := mkB1CurveBlockD_xtK hF₀ hF₁ hF₂ hF₃ 5 (by b1_om) (-v₂) (-v₁ - 1) 1 (by b1_om) 0 1
    (C_k := (((1 : K)) / (c₂))) (A_k := (2 : K)) (div_ne_zero ((by norm_num : (1 : K) ≠ 0)) (hc2)) (by norm_num : (2 : K) ≠ 0) (.XE (.TE 0)) (.XL) hcM2.1 hcM2.2.1
    (v₁ - v₂) 0 _ _ (by b1_om) (by b1_om) hcM2.2.2.1 hcM2.2.2.2
  have hcM3 := cHD2_eq1_M3_cond v₁ v₂ v₃ hc1 hc2 hs hv1 hv2 hv3 hv_nz1 hs_nz1 hs_nz2 hs_nz3 hs_nz4
  have hM3 := mkB1CurveBlockD_xtK hF₀ hF₁ hF₂ hF₃ 5 (by b1_om) (-v₂) (-v₁ - 1) 1 (by b1_om) 0 1
    (C_k := (((3 : K)) / (c₂))) (A_k := (1 : K)) (div_ne_zero ((by norm_num : (3 : K) ≠ 0)) (hc2)) (by norm_num : (1 : K) ≠ 0) (.XE (.TE 0)) (.XL) hcM3.1 hcM3.2.1
    (v₁ - v₂) 0 _ _ (by b1_om) (by b1_om) hcM3.2.2.1 hcM3.2.2.2
  have hcM4 := cHD2_eq1_M4_cond v₁ v₂ v₃ hc1 hc2 hs hv1 hv2 hv3 hv_nz1 hs_nz1 hs_nz2 hs_nz3 hs_nz4
  have hM4 := mkB1CurveBlockD_xtK hF₀ hF₁ hF₂ hF₃ 5 (by b1_om) (-v₂) (-v₁ - 1) 1 (by b1_om) 0 1
    (C_k := (((1 : K)) / (c₂))) (A_k := (3 : K)) (div_ne_zero ((by norm_num : (1 : K) ≠ 0)) (hc2)) (by norm_num : (3 : K) ≠ 0) (.XE (.TE 0)) (.XL) hcM4.1 hcM4.2.1
    (v₁ - v₂) 0 _ _ (by b1_om) (by b1_om) hcM4.2.2.1 hcM4.2.2.2
  have hcM5 := cHD2_eq1_M5_cond v₁ v₂ v₃ hc1 hc2 hs hv1 hv2 hv3 hv_nz1 hs_nz1 hs_nz2 hs_nz3 hs_nz4
  have hM5 := mkB1CurveBlockD_xtK hF₀ hF₁ hF₂ hF₃ 5 (by b1_om) (-v₂) (-v₁ - 1) 1 (by b1_om) 0 1
    (C_k := (((2 : K)) / (c₂))) (A_k := (3 : K)) (div_ne_zero ((by norm_num : (2 : K) ≠ 0)) (hc2)) (by norm_num : (3 : K) ≠ 0) (.XE (.TE 0)) (.XL) hcM5.1 hcM5.2.1
    (v₁ - v₂) 0 _ _ (by b1_om) (by b1_om) hcM5.2.2.1 hcM5.2.2.2
  have hL0 := b1_step_ord_xt_staged hF₀ hF₁ hF₂ hF₃ hM0.2.2 hM1.2.2 hM2.2.2 _ _ _ _ _ (cHD2_eq1_L0_cond v₁ v₂ v₃ hc1 hc2 hs hv1 hv2 hv3 hv_nz1 hs_nz1 hs_nz2 hs_nz3 hs_nz4)
  have hL1 := b1_step_ord_xt_staged hF₀ hF₁ hF₂ hF₃ hL0.2.1 hM3.2.2 hM4.2.2 _ _ _ _ _ (cHD2_eq1_L1_cond v₁ v₂ v₃ hc1 hc2 hs hv1 hv2 hv3 hv_nz1 hs_nz1 hs_nz2 hs_nz3 hs_nz4)
  have hL2 := b1_step_ord_xt_staged hF₀ hF₁ hF₂ hF₃ hL0.2.2.1 hL1.2.2.1 hM5.2.2 _ _ _ _ _ (cHD2_eq1_L2_cond v₁ v₂ v₃ hc1 hc2 hs hv1 hv2 hv3 hv_nz1 hs_nz1 hs_nz2 hs_nz3 hs_nz4)
  have hL3 := b1_step_ord_xt_staged hF₀ hF₁ hF₂ hF₃ hL0.2.2.2 hL1.2.2.2 hL2.2.2.2 _ _ _ _ _ (cHD2_eq1_L3_cond v₁ v₂ v₃ hc1 hc2 hs hv1 hv2 hv3 hv_nz1 hs_nz1 hs_nz2 hs_nz3 hs_nz4)
  have hR0 := b1_step_ord_xt_staged hF₀ hF₁ hF₂ hF₃ hM2.2.2 hM4.2.2 hM5.2.2 _ _ _ _ _ (cHD2_eq1_R0_cond v₁ v₂ v₃ hc1 hc2 hs hv1 hv2 hv3 hv_nz1 hs_nz1 hs_nz2 hs_nz3 hs_nz4)
  have hR1 := b1_step_ord_xt_staged hF₀ hF₁ hF₂ hF₃ hM1.2.2 hM3.2.2 hR0.2.2.2 _ _ _ _ _ (cHD2_eq1_R1_cond v₁ v₂ v₃ hc1 hc2 hs hv1 hv2 hv3 hv_nz1 hs_nz1 hs_nz2 hs_nz3 hs_nz4)
  have hR2 := b1_step_ord_xt_staged hF₀ hF₁ hF₂ hF₃ hM0.2.2 hR1.2.2.1 hR0.2.2.1 _ _ _ _ _ (cHD2_eq1_R2_cond v₁ v₂ v₃ hc1 hc2 hs hv1 hv2 hv3 hv_nz1 hs_nz1 hs_nz2 hs_nz3 hs_nz4)
  have hR3 := b1_step_ord_xt_staged hF₀ hF₁ hF₂ hF₃ hR2.2.1 hR1.2.1 hR0.2.1 _ _ _ _ _ (cHD2_eq1_R3_cond v₁ v₂ v₃ hc1 hc2 hs hv1 hv2 hv3 hv_nz1 hs_nz1 hs_nz2 hs_nz3 hs_nz4)
  refine finish_xt_chamber ⟨hM0.1, hM0.2.1⟩ ⟨hM1.1, hM1.2.1⟩ ⟨hM2.1, hM2.2.1⟩
    ⟨hM3.1, hM3.2.1⟩ ⟨hM4.1, hM4.2.1⟩ ⟨hM5.1, hM5.2.1⟩
    hL0.1 hL1.1 hL2.1 hL3.1 hR0.1 hR1.1 hR2.1 hR3.1 1 1 0 ?_
  simp only [leftPath, rightPath, step₁₂₃, step₁₂₄, step₁₃₄, step₂₃₄, onTriple, readTriple,
    Function.update_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Fin.isValue, Fin.reduceEq, ↓reduceIte]
  exact pgl2_of_ord_neK hL2.2.1 hR3.2.2.1 1 0 (by dsimp; omega)

end IntegrableSystems.Simplex.ThreeFold.ClassB1GenDH3a
