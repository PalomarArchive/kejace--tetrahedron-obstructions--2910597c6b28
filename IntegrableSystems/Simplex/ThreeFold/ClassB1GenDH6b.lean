module

public import IntegrableSystems.Simplex.ThreeFold.ClassB1Staged

@[expose] public section

namespace IntegrableSystems.Simplex.ThreeFold.ClassB1GenDH6b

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
private theorem cHD3_B0_M0_cond {K : Type u} [Field K] [CharZero K]
    (v₁ v₂ v₃ : ℤ) {c₁ c₂ s : K}
    (hc1 : c₁ ≠ 0) (hc2 : c₂ ≠ 0) (hs : s ≠ 0)
    (hv1 : v₁ = 2 * v₃ - 1)
    (hv2 : v₂ = -1)
    (hv3 : v₃ ≤ -1)
    (hv_nz1 : (v₃ : K) ≠ 0)
    (hs_nz1 : (((3 : K) * c₂ * s * (v₃ : K)) + ((64 : K) * c₂ * (v₃ : K)) - ((12 : K) * s)) ≠ 0)
    (hs_nz2 : (((3 : K) * c₂ * s * (v₃ : K)) + ((8 : K) * c₂ * (v₃ : K)) - (32 : K)) ≠ 0)
    (hs_nz3 : (((3 : K) * s) + (8 : K)) ≠ 0)
    (hs_nz4 : (((3 : K) * s) - (4 : K)) ≠ 0) :
    XTCondQ (.XE (.TE 0)) 0 ((-1) * 1 + (-v₂)) ⟨5, 0, [1]⟩ ⟨5, 0, [c₂ * ((((1 : K)) / (c₂)))]⟩ ∧
    XTCondQ (.XL) (match (.XE (.TE 0) : XTMode) with | .XL => 0 | .XR => (-1) * 1 + (-v₂) | .XE _ => 0) ((v₃) * 1 + (-v₁ - 1))
      (xtAddJ (.XE (.TE 0)) ⟨5, 0, [1]⟩ ⟨5, 0, [c₂ * ((((1 : K)) / (c₂)))]⟩) ⟨5, 1, [(1 : K)]⟩ ∧
    JPDivOK ⟨5, 0, [-((c₁) * ((((1 : K)) / (c₂))))]⟩ (xtAddJ (.XL) (xtAddJ (.XE (.TE 0)) ⟨5, 0, [1]⟩ ⟨5, 0, [c₂ * ((((1 : K)) / (c₂)))]⟩) ⟨5, 1, [(1 : K)]⟩) ⟨3, 0, [(((-c₁)) / ((2 : K) * c₂))]⟩ ∧
    JPDivOK (jpMul ⟨5, 1, [(1 : K)]⟩ ⟨3, 0, [(((-c₁)) / ((2 : K) * c₂))]⟩) ⟨5, 0, [(((1 : K)) / (c₂))]⟩ ⟨3, 1, [(((-c₁)) / ((2 : K)))]⟩ := by
  try generalize h__d2 : (((3 : K) * c₂ * s * (v₃ : K)) + ((64 : K) * c₂ * (v₃ : K)) - ((12 : K) * s)) = d__2 at *
  try generalize h__d3 : (((3 : K) * c₂ * s * (v₃ : K)) + ((8 : K) * c₂ * (v₃ : K)) - (32 : K)) = d__3 at *
  try generalize h__d4 : (((3 : K) * s) + (8 : K)) = d__4 at *
  try generalize h__d5 : (((3 : K) * s) - (4 : K)) = d__5 at *
  refine ⟨⟨by b1_om, by b1_om, by b1_om, by b1_zto, by b1_nz_goal (by norm_num : (2 : K) ≠ 0)⟩, (by b1_om),
    ⟨by b1_om, by b1_nz_goal (by norm_num : (2 : K) ≠ 0), by b1_om, by b1_om, by b1_eq⟩,
    ⟨by b1_om, by b1_nz_goal (div_ne_zero ((by norm_num : (1 : K) ≠ 0)) (hc2)), by b1_om, by b1_om, by b1_eq⟩⟩

set_option linter.unusedVariables false in
private theorem cHD3_B0_M1_cond {K : Type u} [Field K] [CharZero K]
    (v₁ v₂ v₃ : ℤ) {c₁ c₂ s : K}
    (hc1 : c₁ ≠ 0) (hc2 : c₂ ≠ 0) (hs : s ≠ 0)
    (hv1 : v₁ = 2 * v₃ - 1)
    (hv2 : v₂ = -1)
    (hv3 : v₃ ≤ -1)
    (hv_nz1 : (v₃ : K) ≠ 0)
    (hs_nz1 : (((3 : K) * c₂ * s * (v₃ : K)) + ((64 : K) * c₂ * (v₃ : K)) - ((12 : K) * s)) ≠ 0)
    (hs_nz2 : (((3 : K) * c₂ * s * (v₃ : K)) + ((8 : K) * c₂ * (v₃ : K)) - (32 : K)) ≠ 0)
    (hs_nz3 : (((3 : K) * s) + (8 : K)) ≠ 0)
    (hs_nz4 : (((3 : K) * s) - (4 : K)) ≠ 0) :
    XTCondQ (.XE (.TE 0)) 0 ((-1) * 1 + (-v₂)) ⟨5, 0, [1]⟩ ⟨5, 0, [c₂ * ((((2 : K)) / (c₂)))]⟩ ∧
    XTCondQ (.XL) (match (.XE (.TE 0) : XTMode) with | .XL => 0 | .XR => (-1) * 1 + (-v₂) | .XE _ => 0) ((v₃) * 1 + (-v₁ - 1))
      (xtAddJ (.XE (.TE 0)) ⟨5, 0, [1]⟩ ⟨5, 0, [c₂ * ((((2 : K)) / (c₂)))]⟩) ⟨5, 1, [s]⟩ ∧
    JPDivOK ⟨5, 0, [-((c₁) * ((((2 : K)) / (c₂))))]⟩ (xtAddJ (.XL) (xtAddJ (.XE (.TE 0)) ⟨5, 0, [1]⟩ ⟨5, 0, [c₂ * ((((2 : K)) / (c₂)))]⟩) ⟨5, 1, [s]⟩) ⟨3, 0, [(((-(2 : K) * c₁)) / ((3 : K) * c₂))]⟩ ∧
    JPDivOK (jpMul ⟨5, 1, [s]⟩ ⟨3, 0, [(((-(2 : K) * c₁)) / ((3 : K) * c₂))]⟩) ⟨5, 0, [(((2 : K)) / (c₂))]⟩ ⟨3, 1, [(((-c₁ * s)) / ((3 : K)))]⟩ := by
  try generalize h__d2 : (((3 : K) * c₂ * s * (v₃ : K)) + ((64 : K) * c₂ * (v₃ : K)) - ((12 : K) * s)) = d__2 at *
  try generalize h__d3 : (((3 : K) * c₂ * s * (v₃ : K)) + ((8 : K) * c₂ * (v₃ : K)) - (32 : K)) = d__3 at *
  try generalize h__d4 : (((3 : K) * s) + (8 : K)) = d__4 at *
  try generalize h__d5 : (((3 : K) * s) - (4 : K)) = d__5 at *
  refine ⟨⟨by b1_om, by b1_om, by b1_om, by b1_zto, by b1_nz_goal (by norm_num : (3 : K) ≠ 0)⟩, (by b1_om),
    ⟨by b1_om, by b1_nz_goal (by norm_num : (3 : K) ≠ 0), by b1_om, by b1_om, by b1_eq⟩,
    ⟨by b1_om, by b1_nz_goal (div_ne_zero ((by norm_num : (2 : K) ≠ 0)) (hc2)), by b1_om, by b1_om, by b1_eq⟩⟩

set_option linter.unusedVariables false in
private theorem cHD3_B0_M2_cond {K : Type u} [Field K] [CharZero K]
    (v₁ v₂ v₃ : ℤ) {c₁ c₂ s : K}
    (hc1 : c₁ ≠ 0) (hc2 : c₂ ≠ 0) (hs : s ≠ 0)
    (hv1 : v₁ = 2 * v₃ - 1)
    (hv2 : v₂ = -1)
    (hv3 : v₃ ≤ -1)
    (hv_nz1 : (v₃ : K) ≠ 0)
    (hs_nz1 : (((3 : K) * c₂ * s * (v₃ : K)) + ((64 : K) * c₂ * (v₃ : K)) - ((12 : K) * s)) ≠ 0)
    (hs_nz2 : (((3 : K) * c₂ * s * (v₃ : K)) + ((8 : K) * c₂ * (v₃ : K)) - (32 : K)) ≠ 0)
    (hs_nz3 : (((3 : K) * s) + (8 : K)) ≠ 0)
    (hs_nz4 : (((3 : K) * s) - (4 : K)) ≠ 0) :
    XTCondQ (.XE (.TE 0)) 0 ((-1) * 1 + (-v₂)) ⟨5, 0, [1]⟩ ⟨5, 0, [c₂ * ((((1 : K)) / (c₂)))]⟩ ∧
    XTCondQ (.XL) (match (.XE (.TE 0) : XTMode) with | .XL => 0 | .XR => (-1) * 1 + (-v₂) | .XE _ => 0) ((v₃) * 1 + (-v₁ - 1))
      (xtAddJ (.XE (.TE 0)) ⟨5, 0, [1]⟩ ⟨5, 0, [c₂ * ((((1 : K)) / (c₂)))]⟩) ⟨5, 1, [(2 : K)]⟩ ∧
    JPDivOK ⟨5, 0, [-((c₁) * ((((1 : K)) / (c₂))))]⟩ (xtAddJ (.XL) (xtAddJ (.XE (.TE 0)) ⟨5, 0, [1]⟩ ⟨5, 0, [c₂ * ((((1 : K)) / (c₂)))]⟩) ⟨5, 1, [(2 : K)]⟩) ⟨3, 0, [(((-c₁)) / ((2 : K) * c₂))]⟩ ∧
    JPDivOK (jpMul ⟨5, 1, [(2 : K)]⟩ ⟨3, 0, [(((-c₁)) / ((2 : K) * c₂))]⟩) ⟨5, 0, [(((1 : K)) / (c₂))]⟩ ⟨3, 1, [(-c₁)]⟩ := by
  try generalize h__d2 : (((3 : K) * c₂ * s * (v₃ : K)) + ((64 : K) * c₂ * (v₃ : K)) - ((12 : K) * s)) = d__2 at *
  try generalize h__d3 : (((3 : K) * c₂ * s * (v₃ : K)) + ((8 : K) * c₂ * (v₃ : K)) - (32 : K)) = d__3 at *
  try generalize h__d4 : (((3 : K) * s) + (8 : K)) = d__4 at *
  try generalize h__d5 : (((3 : K) * s) - (4 : K)) = d__5 at *
  refine ⟨⟨by b1_om, by b1_om, by b1_om, by b1_zto, by b1_nz_goal (by norm_num : (2 : K) ≠ 0)⟩, (by b1_om),
    ⟨by b1_om, by b1_nz_goal (by norm_num : (2 : K) ≠ 0), by b1_om, by b1_om, by b1_eq⟩,
    ⟨by b1_om, by b1_nz_goal (div_ne_zero ((by norm_num : (1 : K) ≠ 0)) (hc2)), by b1_om, by b1_om, by b1_eq⟩⟩

set_option linter.unusedVariables false in
private theorem cHD3_B0_M3_cond {K : Type u} [Field K] [CharZero K]
    (v₁ v₂ v₃ : ℤ) {c₁ c₂ s : K}
    (hc1 : c₁ ≠ 0) (hc2 : c₂ ≠ 0) (hs : s ≠ 0)
    (hv1 : v₁ = 2 * v₃ - 1)
    (hv2 : v₂ = -1)
    (hv3 : v₃ ≤ -1)
    (hv_nz1 : (v₃ : K) ≠ 0)
    (hs_nz1 : (((3 : K) * c₂ * s * (v₃ : K)) + ((64 : K) * c₂ * (v₃ : K)) - ((12 : K) * s)) ≠ 0)
    (hs_nz2 : (((3 : K) * c₂ * s * (v₃ : K)) + ((8 : K) * c₂ * (v₃ : K)) - (32 : K)) ≠ 0)
    (hs_nz3 : (((3 : K) * s) + (8 : K)) ≠ 0)
    (hs_nz4 : (((3 : K) * s) - (4 : K)) ≠ 0) :
    XTCondQ (.XE (.TE 0)) 0 ((-1) * 1 + (-v₂)) ⟨5, 0, [1]⟩ ⟨5, 0, [c₂ * ((((3 : K)) / (c₂)))]⟩ ∧
    XTCondQ (.XL) (match (.XE (.TE 0) : XTMode) with | .XL => 0 | .XR => (-1) * 1 + (-v₂) | .XE _ => 0) ((v₃) * 1 + (-v₁ - 1))
      (xtAddJ (.XE (.TE 0)) ⟨5, 0, [1]⟩ ⟨5, 0, [c₂ * ((((3 : K)) / (c₂)))]⟩) ⟨5, 1, [(1 : K)]⟩ ∧
    JPDivOK ⟨5, 0, [-((c₁) * ((((3 : K)) / (c₂))))]⟩ (xtAddJ (.XL) (xtAddJ (.XE (.TE 0)) ⟨5, 0, [1]⟩ ⟨5, 0, [c₂ * ((((3 : K)) / (c₂)))]⟩) ⟨5, 1, [(1 : K)]⟩) ⟨3, 0, [(((-(3 : K) * c₁)) / ((4 : K) * c₂))]⟩ ∧
    JPDivOK (jpMul ⟨5, 1, [(1 : K)]⟩ ⟨3, 0, [(((-(3 : K) * c₁)) / ((4 : K) * c₂))]⟩) ⟨5, 0, [(((3 : K)) / (c₂))]⟩ ⟨3, 1, [(((-c₁)) / ((4 : K)))]⟩ := by
  try generalize h__d2 : (((3 : K) * c₂ * s * (v₃ : K)) + ((64 : K) * c₂ * (v₃ : K)) - ((12 : K) * s)) = d__2 at *
  try generalize h__d3 : (((3 : K) * c₂ * s * (v₃ : K)) + ((8 : K) * c₂ * (v₃ : K)) - (32 : K)) = d__3 at *
  try generalize h__d4 : (((3 : K) * s) + (8 : K)) = d__4 at *
  try generalize h__d5 : (((3 : K) * s) - (4 : K)) = d__5 at *
  refine ⟨⟨by b1_om, by b1_om, by b1_om, by b1_zto, by b1_nz_goal (by norm_num : (4 : K) ≠ 0)⟩, (by b1_om),
    ⟨by b1_om, by b1_nz_goal (by norm_num : (4 : K) ≠ 0), by b1_om, by b1_om, by b1_eq⟩,
    ⟨by b1_om, by b1_nz_goal (div_ne_zero ((by norm_num : (3 : K) ≠ 0)) (hc2)), by b1_om, by b1_om, by b1_eq⟩⟩

set_option linter.unusedVariables false in
private theorem cHD3_B0_M4_cond {K : Type u} [Field K] [CharZero K]
    (v₁ v₂ v₃ : ℤ) {c₁ c₂ s : K}
    (hc1 : c₁ ≠ 0) (hc2 : c₂ ≠ 0) (hs : s ≠ 0)
    (hv1 : v₁ = 2 * v₃ - 1)
    (hv2 : v₂ = -1)
    (hv3 : v₃ ≤ -1)
    (hv_nz1 : (v₃ : K) ≠ 0)
    (hs_nz1 : (((3 : K) * c₂ * s * (v₃ : K)) + ((64 : K) * c₂ * (v₃ : K)) - ((12 : K) * s)) ≠ 0)
    (hs_nz2 : (((3 : K) * c₂ * s * (v₃ : K)) + ((8 : K) * c₂ * (v₃ : K)) - (32 : K)) ≠ 0)
    (hs_nz3 : (((3 : K) * s) + (8 : K)) ≠ 0)
    (hs_nz4 : (((3 : K) * s) - (4 : K)) ≠ 0) :
    XTCondQ (.XE (.TE 0)) 0 ((-1) * 1 + (-v₂)) ⟨5, 0, [1]⟩ ⟨5, 0, [c₂ * ((((1 : K)) / (c₂)))]⟩ ∧
    XTCondQ (.XL) (match (.XE (.TE 0) : XTMode) with | .XL => 0 | .XR => (-1) * 1 + (-v₂) | .XE _ => 0) ((v₃) * 1 + (-v₁ - 1))
      (xtAddJ (.XE (.TE 0)) ⟨5, 0, [1]⟩ ⟨5, 0, [c₂ * ((((1 : K)) / (c₂)))]⟩) ⟨5, 1, [(3 : K)]⟩ ∧
    JPDivOK ⟨5, 0, [-((c₁) * ((((1 : K)) / (c₂))))]⟩ (xtAddJ (.XL) (xtAddJ (.XE (.TE 0)) ⟨5, 0, [1]⟩ ⟨5, 0, [c₂ * ((((1 : K)) / (c₂)))]⟩) ⟨5, 1, [(3 : K)]⟩) ⟨3, 0, [(((-c₁)) / ((2 : K) * c₂))]⟩ ∧
    JPDivOK (jpMul ⟨5, 1, [(3 : K)]⟩ ⟨3, 0, [(((-c₁)) / ((2 : K) * c₂))]⟩) ⟨5, 0, [(((1 : K)) / (c₂))]⟩ ⟨3, 1, [(((-(3 : K) * c₁)) / ((2 : K)))]⟩ := by
  try generalize h__d2 : (((3 : K) * c₂ * s * (v₃ : K)) + ((64 : K) * c₂ * (v₃ : K)) - ((12 : K) * s)) = d__2 at *
  try generalize h__d3 : (((3 : K) * c₂ * s * (v₃ : K)) + ((8 : K) * c₂ * (v₃ : K)) - (32 : K)) = d__3 at *
  try generalize h__d4 : (((3 : K) * s) + (8 : K)) = d__4 at *
  try generalize h__d5 : (((3 : K) * s) - (4 : K)) = d__5 at *
  refine ⟨⟨by b1_om, by b1_om, by b1_om, by b1_zto, by b1_nz_goal (by norm_num : (2 : K) ≠ 0)⟩, (by b1_om),
    ⟨by b1_om, by b1_nz_goal (by norm_num : (2 : K) ≠ 0), by b1_om, by b1_om, by b1_eq⟩,
    ⟨by b1_om, by b1_nz_goal (div_ne_zero ((by norm_num : (1 : K) ≠ 0)) (hc2)), by b1_om, by b1_om, by b1_eq⟩⟩

set_option linter.unusedVariables false in
private theorem cHD3_B0_M5_cond {K : Type u} [Field K] [CharZero K]
    (v₁ v₂ v₃ : ℤ) {c₁ c₂ s : K}
    (hc1 : c₁ ≠ 0) (hc2 : c₂ ≠ 0) (hs : s ≠ 0)
    (hv1 : v₁ = 2 * v₃ - 1)
    (hv2 : v₂ = -1)
    (hv3 : v₃ ≤ -1)
    (hv_nz1 : (v₃ : K) ≠ 0)
    (hs_nz1 : (((3 : K) * c₂ * s * (v₃ : K)) + ((64 : K) * c₂ * (v₃ : K)) - ((12 : K) * s)) ≠ 0)
    (hs_nz2 : (((3 : K) * c₂ * s * (v₃ : K)) + ((8 : K) * c₂ * (v₃ : K)) - (32 : K)) ≠ 0)
    (hs_nz3 : (((3 : K) * s) + (8 : K)) ≠ 0)
    (hs_nz4 : (((3 : K) * s) - (4 : K)) ≠ 0) :
    XTCondQ (.XE (.TE 0)) 0 ((-1) * 1 + (-v₂)) ⟨5, 0, [1]⟩ ⟨5, 0, [c₂ * ((((2 : K)) / (c₂)))]⟩ ∧
    XTCondQ (.XL) (match (.XE (.TE 0) : XTMode) with | .XL => 0 | .XR => (-1) * 1 + (-v₂) | .XE _ => 0) ((v₃) * 1 + (-v₁ - 1))
      (xtAddJ (.XE (.TE 0)) ⟨5, 0, [1]⟩ ⟨5, 0, [c₂ * ((((2 : K)) / (c₂)))]⟩) ⟨5, 1, [(3 : K)]⟩ ∧
    JPDivOK ⟨5, 0, [-((c₁) * ((((2 : K)) / (c₂))))]⟩ (xtAddJ (.XL) (xtAddJ (.XE (.TE 0)) ⟨5, 0, [1]⟩ ⟨5, 0, [c₂ * ((((2 : K)) / (c₂)))]⟩) ⟨5, 1, [(3 : K)]⟩) ⟨2, 0, [(((-(2 : K) * c₁)) / ((3 : K) * c₂))]⟩ ∧
    JPDivOK (jpMul ⟨5, 1, [(3 : K)]⟩ ⟨2, 0, [(((-(2 : K) * c₁)) / ((3 : K) * c₂))]⟩) ⟨5, 0, [(((2 : K)) / (c₂))]⟩ ⟨2, 1, [(-c₁)]⟩ := by
  try generalize h__d2 : (((3 : K) * c₂ * s * (v₃ : K)) + ((64 : K) * c₂ * (v₃ : K)) - ((12 : K) * s)) = d__2 at *
  try generalize h__d3 : (((3 : K) * c₂ * s * (v₃ : K)) + ((8 : K) * c₂ * (v₃ : K)) - (32 : K)) = d__3 at *
  try generalize h__d4 : (((3 : K) * s) + (8 : K)) = d__4 at *
  try generalize h__d5 : (((3 : K) * s) - (4 : K)) = d__5 at *
  refine ⟨⟨by b1_om, by b1_om, by b1_om, by b1_zto, by b1_nz_goal (by norm_num : (3 : K) ≠ 0)⟩, (by b1_om),
    ⟨by b1_om, by b1_nz_goal (by norm_num : (3 : K) ≠ 0), by b1_om, by b1_om, by b1_eq⟩,
    ⟨by b1_om, by b1_nz_goal (div_ne_zero ((by norm_num : (2 : K) ≠ 0)) (hc2)), by b1_om, by b1_om, by b1_eq⟩⟩

set_option linter.unusedVariables false in
set_option maxHeartbeats 2400000 in
private theorem cHD3_B0_L0_cond {K : Type u} [Field K] [CharZero K]
    (v₁ v₂ v₃ : ℤ) {c₁ c₂ s : K}
    (hc1 : c₁ ≠ 0) (hc2 : c₂ ≠ 0) (hs : s ≠ 0)
    (hv1 : v₁ = 2 * v₃ - 1)
    (hv2 : v₂ = -1)
    (hv3 : v₃ ≤ -1)
    (hv_nz1 : (v₃ : K) ≠ 0)
    (hs_nz1 : (((3 : K) * c₂ * s * (v₃ : K)) + ((64 : K) * c₂ * (v₃ : K)) - ((12 : K) * s)) ≠ 0)
    (hs_nz2 : (((3 : K) * c₂ * s * (v₃ : K)) + ((8 : K) * c₂ * (v₃ : K)) - (32 : K)) ≠ 0)
    (hs_nz3 : (((3 : K) * s) + (8 : K)) ≠ 0)
    (hs_nz4 : (((3 : K) * s) - (4 : K)) ≠ 0) :
    B1StepStgCond ⟨.XE (.TL), .XR, .XE (.TL), .XL, .XL, .XE (.TR), .XL, .XL, .XE (.TL), .XE (.TE 0), .XE (.TL), .XE (.TR), .XR, .XL, .XE (.TE 0), .XL⟩ (2 * v₃ - 1) (-1) (v₃) (c₁) c₂
      ⟨(-v₁ - 1), 0, (-v₂), (v₁ - v₂)⟩ ⟨(-v₁ - 1), 0, (-v₂), (v₁ - v₂)⟩ ⟨(-v₁ - 1), 0, (-v₂), (v₁ - v₂)⟩
      ⟨⟨5, 1, [(1 : K)]⟩, ⟨3, 1, [(((-c₁)) / ((2 : K)))]⟩, ⟨5, 0, [(((1 : K)) / (c₂))]⟩, ⟨3, 0, [(((-c₁)) / ((2 : K) * c₂))]⟩⟩
      ⟨⟨5, 1, [s]⟩, ⟨3, 1, [(((-c₁ * s)) / ((3 : K)))]⟩, ⟨5, 0, [(((2 : K)) / (c₂))]⟩, ⟨3, 0, [(((-(2 : K) * c₁)) / ((3 : K) * c₂))]⟩⟩
      ⟨⟨5, 1, [(2 : K)]⟩, ⟨3, 1, [(-c₁)]⟩, ⟨5, 0, [(((1 : K)) / (c₂))]⟩, ⟨3, 0, [(((-c₁)) / ((2 : K) * c₂))]⟩⟩
      ⟨(-2 * v₁ + v₃ - 2), (-v₁ + v₃ - 1), (-v₁ - v₂ + v₃ - 1), (-v₂ + v₃ - 1)⟩ ⟨(-v₃), (v₁ - v₃ + 1), (-2 * v₂ - 1), (v₁ - 2 * v₂ - 1)⟩ ⟨(-v₃), (v₁ - v₃ + 1), 1, (v₁ + 1)⟩
      ⟨⟨3, 1, [(((-c₁)) / ((2 : K) * c₂))]⟩,
       ⟨3, 1, [(((-(2 : K) * c₁ * s)) / ((3 : K) * c₂))]⟩,
       ⟨3, 1, [(((-c₁)) / (c₂))]⟩,
       ⟨3, 2, [s]⟩,
       ⟨3, 1, [(((2 : K)) / (c₂)), (((-(2 : K) * c₁)) / (c₂))]⟩,
       ⟨3, 1, [(((-c₁)) / (c₂ * c₂))]⟩,
       ⟨3, 0, [(((-c₁)) / ((2 : K) * c₂ * c₂)), (((c₁ * c₁)) / ((2 : K) * c₂ * c₂))]⟩,
       ⟨3, 0, [(((c₁ * c₁)) / ((3 : K) * c₂ * c₂))]⟩,
       ⟨3, 3, [(((-c₁ * s)) / (c₂))]⟩,
       ⟨3, 1, [(((-c₁ * c₁ * c₁)) / ((3 : K) * c₂ * c₂ * c₂))]⟩,
       ⟨3, 2, [(((-c₁ * c₁ * c₁ * s)) / ((6 : K) * c₂ * c₂))]⟩,
       ⟨3, 3, [((((2 : K) * c₁ * c₁ * s)) / ((3 : K) * c₂))]⟩,
       ⟨3, 2, [(((-c₁ * c₁ * s)) / ((3 : K) * c₂)), (((-c₁ * c₁ * c₁ * s)) / ((3 : K) * c₂))]⟩,
       ⟨3, 3, [(((-c₁ * c₁ * c₁ * s)) / ((3 : K) * c₂ * c₂ * c₂))]⟩,
       ⟨3, 2, [(((-c₁ * s)) / ((2 : K)))]⟩,
       ⟨3, 1, [(((-c₁)) / (c₂))]⟩,
       ⟨3, -1, [(((-c₂ * c₂)) / (c₁)), (-c₂ * c₂)]⟩,
       ⟨3, 0, [(((-(2 : K) * c₁)) / ((3 : K)))]⟩,
       ⟨3, 0, [(1 : K), (-c₁)]⟩,
       ⟨3, 0, [(1 : K), c₁]⟩,
       ⟨3, 0, [(1 : K), (-c₁)]⟩,
       ⟨3, 0, [c₁, (-(2 : K) * (v₃ : K) * c₁ * c₁ + c₁ * c₁), ((2 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ - (3 : K) * (v₃ : K) * c₁ * c₁ * c₁ + c₁ * c₁ * c₁)]⟩,
       ⟨1, 0, [c₂]⟩,
       ⟨1, 0, [(1 : K)]⟩,
       ⟨2, 0, [c₁, ((2 : K) * (v₃ : K) * c₁ * c₁ - c₁ * c₁)]⟩,
       ⟨2, 0, [c₂, (-c₁ * c₂)]⟩,
       ⟨3, 0, [(1 : K), ((v₃ : K) * c₁), ((((v₃ : K) * (v₃ : K) * c₁ * c₁ - (v₃ : K) * c₁ * c₁)) / ((2 : K)))]⟩,
       ⟨2, 0, [c₁, (-(2 : K) * (v₃ : K) * c₁ * c₁ + c₁ * c₁)]⟩,
       ⟨3, 0, [c₂, (c₁ * c₂), (c₁ * c₁ * c₂)]⟩,
       ⟨2, 0, [(1 : K), (-(v₃ : K) * c₁)]⟩,
       ⟨3, 1, [((((2 : K) * c₁)) / (c₂)), (((-(4 : K) * (v₃ : K) * c₁ * c₁)) / (c₂)), ((((4 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ - (2 : K) * (v₃ : K) * c₁ * c₁ * c₁)) / (c₂))]⟩,
       ⟨1, 1, [(2 : K)]⟩,
       ⟨1, 2, [((((2 : K) * c₁)) / (c₂))]⟩,
       ⟨2, 1, [(((-c₁ * c₁)) / (c₂ * c₂)), (((-(2 : K) * (v₃ : K) * c₁ * c₁ * c₁ + c₁ * c₁ * c₁)) / (c₂ * c₂))]⟩,
       ⟨3, 0, [(1 : K), (((-c₁)) / (c₂)), (((c₁ * c₁)) / (c₂))]⟩,
       ⟨2, 0, [(((c₁ * c₁)) / ((3 : K) * c₂ * c₂)), (((-(v₃ : K) * c₁ * c₁ * c₁)) / ((3 : K) * c₂ * c₂))]⟩,
       ⟨3, 0, [(((-c₁ * c₁ * c₁)) / ((6 : K) * c₂ * c₂ * c₂))]⟩,
       ⟨2, 0, [(((-c₁ * c₁)) / ((6 : K) * c₂ * c₂)), ((((v₃ : K) * c₁ * c₁ * c₁)) / (c₂ * c₂))]⟩,
       ⟨3, 0, [(((c₁ * c₁ * c₁)) / ((6 : K) * c₂ * c₂ * c₂)), (0 : K), (((-(2 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / ((3 : K) * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨3, 1, [(((-c₁ * c₁ * c₁ * c₁)) / ((3 : K) * c₂ * c₂ * c₂ * c₂)), ((((v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ + c₁ * c₁ * c₁ * c₁ * c₁)) / ((3 : K) * c₂ * c₂ * c₂ * c₂ * c₂)), (((-(v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ + (3 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ + (2 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (2 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / ((6 : K) * c₂ * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨3, 1, [(((-c₁ * c₁ * c₁ * c₁)) / ((3 : K) * c₂ * c₂ * c₂ * c₂)), ((((2 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / ((3 : K) * c₂ * c₂ * c₂ * c₂)), (((-(2 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ + (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ + (4 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / ((3 : K) * c₂ * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨3, 1, [(((-c₁ * c₁ * c₁ * c₁)) / ((6 : K) * c₂ * c₂ * c₂ * c₂)), (0 : K), ((((2 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / ((3 : K) * c₂ * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 1, [(((-(2 : K) * c₁ * c₁ * c₁)) / ((3 : K) * c₂ * c₂ * c₂))]⟩,
       ⟨1, 1, [(((-(2 : K) * c₁ * c₁ * c₁)) / ((3 : K) * c₂ * c₂ * c₂))]⟩,
       ⟨3, 0, [(-(1 : K)), ((((v₃ : K) * c₁ * c₂ - c₁)) / (c₂)), (((-(v₃ : K) * (v₃ : K) * c₁ * c₁ * c₂ * c₂ - (v₃ : K) * c₁ * c₁ * c₂ * c₂ + (6 : K) * (v₃ : K) * c₁ * c₁ * c₂ + (2 : K) * c₁ * c₁ * c₂ - (2 : K) * c₁ * c₁)) / ((2 : K) * c₂ * c₂))]⟩,
       ⟨3, 0, [(((-(1 : K))) / ((2 : K))), (((-(v₃ : K) * c₁ * c₂ - c₁)) / ((2 : K) * c₂)), (((-(v₃ : K) * (v₃ : K) * c₁ * c₁ * c₂ * c₂ - (3 : K) * (v₃ : K) * c₁ * c₁ * c₂ * c₂ + (2 : K) * (v₃ : K) * c₁ * c₁ * c₂ + (2 : K) * c₁ * c₁ * c₂ - (2 : K) * c₁ * c₁)) / ((4 : K) * c₂ * c₂))]⟩,
       ⟨1, 0, [(((-(2 : K) * c₂)) / (c₁))]⟩,
       ⟨3, 0, [(-(1 : K)), (((-(v₃ : K) * c₁ * c₂ + c₁)) / (c₂)), (((-(v₃ : K) * (v₃ : K) * c₁ * c₁ * c₂ + (v₃ : K) * c₁ * c₁ * c₂ - (2 : K) * (v₃ : K) * c₁ * c₁ - (2 : K) * c₁ * c₁)) / ((2 : K) * c₂))]⟩,
       ⟨3, 0, [(-(2 : K)), ((((2 : K) * (v₃ : K) * c₁ * c₂ + (2 : K) * c₁)) / (c₂)), (((-(v₃ : K) * (v₃ : K) * c₁ * c₁ * c₂ + (3 : K) * (v₃ : K) * c₁ * c₁ * c₂ - (6 : K) * (v₃ : K) * c₁ * c₁ - (2 : K) * c₁ * c₁)) / (c₂))]⟩,
       ⟨1, 0, [(((-c₁)) / ((2 : K) * c₂))]⟩,
       ⟨⟨3, 2, [(-s), (((-(v₃ : K) * c₁ * c₂ * s + c₁ * s)) / (c₂)), (((-(v₃ : K) * (v₃ : K) * c₁ * c₁ * c₂ * s + (v₃ : K) * c₁ * c₁ * c₂ * s - (2 : K) * (v₃ : K) * c₁ * c₁ * s - (2 : K) * c₁ * c₁ * s)) / ((2 : K) * c₂))]⟩, ⟨3, 2, [(c₁ * s), (((-(v₃ : K) * c₁ * c₁ * c₂ * s - c₁ * c₁ * s)) / (c₂)), ((((v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₂ * s - (3 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₂ * s + (6 : K) * (v₃ : K) * c₁ * c₁ * c₁ * s + (2 : K) * c₁ * c₁ * c₁ * s)) / ((2 : K) * c₂))]⟩, ⟨3, 1, [(((-(2 : K))) / (c₂)), (((-(2 : K) * (v₃ : K) * c₁ * c₂ + (2 : K) * c₁ * c₂ + (2 : K) * c₁)) / (c₂ * c₂)), (((-(v₃ : K) * (v₃ : K) * c₁ * c₁ * c₂ + (3 : K) * (v₃ : K) * c₁ * c₁ * c₂ - (2 : K) * (v₃ : K) * c₁ * c₁ - (4 : K) * c₁ * c₁)) / (c₂ * c₂))]⟩, ⟨3, 1, [((((2 : K) * c₁)) / (c₂)), (((-(2 : K) * (v₃ : K) * c₁ * c₁ * c₂ - (2 : K) * c₁ * c₁)) / (c₂ * c₂)), ((((v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₂ - (3 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₂ + (6 : K) * (v₃ : K) * c₁ * c₁ * c₁ + (2 : K) * c₁ * c₁ * c₁)) / (c₂ * c₂))]⟩⟩,
       ⟨⟨1, 0, [(-(1 : K))]⟩, ⟨1, -1, [(((-c₂)) / ((2 : K)))]⟩, ⟨1, 1, [(((-c₁)) / (c₂ * c₂))]⟩, ⟨1, 0, [(((-c₁)) / ((2 : K) * c₂))]⟩⟩,
       ⟨⟨1, 0, [(((-(1 : K))) / ((2 : K)))]⟩, ⟨1, 0, [((c₁) / ((3 : K)))]⟩, ⟨1, 0, [(((1 : K)) / (c₂))]⟩, ⟨1, 0, [(((-(2 : K) * c₁)) / ((3 : K) * c₂))]⟩⟩⟩ := by
  dsimp (config := { zeta := true, beta := true, iota := true, proj := true }) only [B1StepStgCond]
  try generalize h__d2 : (((3 : K) * c₂ * s * (v₃ : K)) + ((64 : K) * c₂ * (v₃ : K)) - ((12 : K) * s)) = d__2 at *
  try generalize h__d3 : (((3 : K) * c₂ * s * (v₃ : K)) + ((8 : K) * c₂ * (v₃ : K)) - (32 : K)) = d__3 at *
  try generalize h__d4 : (((3 : K) * s) + (8 : K)) = d__4 at *
  try generalize h__d5 : (((3 : K) * s) - (4 : K)) = d__5 at *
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
      by b1_jp, ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (by norm_num : (1 : K) ≠ 0)⟩, by b1_jp,
      by b1_jp, by b1_jp, ⟨by b1_om, by b1_om, by b1_om, by b1_zto, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-1 : K) ≠ 0)) hc1) hc1) (mul_ne_zero (mul_ne_zero ((by norm_num : (6 : K) ≠ 0)) hc2) hc2))⟩, by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (6 : K) ≠ 0)) hc2) hc2) hc2))⟩, by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-1 : K) ≠ 0)) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (3 : K) ≠ 0)) hc2) hc2) hc2) hc2))⟩, by b1_jp,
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
private theorem cHD3_B0_L1_cond {K : Type u} [Field K] [CharZero K]
    (v₁ v₂ v₃ : ℤ) {c₁ c₂ s : K}
    (hc1 : c₁ ≠ 0) (hc2 : c₂ ≠ 0) (hs : s ≠ 0)
    (hv1 : v₁ = 2 * v₃ - 1)
    (hv2 : v₂ = -1)
    (hv3 : v₃ ≤ -1)
    (hv_nz1 : (v₃ : K) ≠ 0)
    (hs_nz1 : (((3 : K) * c₂ * s * (v₃ : K)) + ((64 : K) * c₂ * (v₃ : K)) - ((12 : K) * s)) ≠ 0)
    (hs_nz2 : (((3 : K) * c₂ * s * (v₃ : K)) + ((8 : K) * c₂ * (v₃ : K)) - (32 : K)) ≠ 0)
    (hs_nz3 : (((3 : K) * s) + (8 : K)) ≠ 0)
    (hs_nz4 : (((3 : K) * s) - (4 : K)) ≠ 0) :
    B1StepStgCond ⟨.XE (.TL), .XR, .XE (.TL), .XL, .XL, .XE (.TR), .XL, .XL, .XL, .XL, .XE (.TL), .XE (.TR), .XR, .XL, .XE (.TE 2), .XL⟩ (2 * v₃ - 1) (-1) (v₃) (c₁) c₂
      ⟨(-2 * v₁ + v₃ - 2), (-v₁ + v₃ - 1), (-v₁ - v₂ + v₃ - 1), (-v₂ + v₃ - 1)⟩ ⟨(-v₁ - 1), 0, (-v₂), (v₁ - v₂)⟩ ⟨(-v₁ - 1), 0, (-v₂), (v₁ - v₂)⟩
      ⟨⟨3, 2, [(-s), (((-(v₃ : K) * c₁ * c₂ * s + c₁ * s)) / (c₂)), (((-(v₃ : K) * (v₃ : K) * c₁ * c₁ * c₂ * s + (v₃ : K) * c₁ * c₁ * c₂ * s - (2 : K) * (v₃ : K) * c₁ * c₁ * s - (2 : K) * c₁ * c₁ * s)) / ((2 : K) * c₂))]⟩, ⟨3, 2, [(c₁ * s), (((-(v₃ : K) * c₁ * c₁ * c₂ * s - c₁ * c₁ * s)) / (c₂)), ((((v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₂ * s - (3 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₂ * s + (6 : K) * (v₃ : K) * c₁ * c₁ * c₁ * s + (2 : K) * c₁ * c₁ * c₁ * s)) / ((2 : K) * c₂))]⟩, ⟨3, 1, [(((-(2 : K))) / (c₂)), (((-(2 : K) * (v₃ : K) * c₁ * c₂ + (2 : K) * c₁ * c₂ + (2 : K) * c₁)) / (c₂ * c₂)), (((-(v₃ : K) * (v₃ : K) * c₁ * c₁ * c₂ + (3 : K) * (v₃ : K) * c₁ * c₁ * c₂ - (2 : K) * (v₃ : K) * c₁ * c₁ - (4 : K) * c₁ * c₁)) / (c₂ * c₂))]⟩, ⟨3, 1, [((((2 : K) * c₁)) / (c₂)), (((-(2 : K) * (v₃ : K) * c₁ * c₁ * c₂ - (2 : K) * c₁ * c₁)) / (c₂ * c₂)), ((((v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₂ - (3 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₂ + (6 : K) * (v₃ : K) * c₁ * c₁ * c₁ + (2 : K) * c₁ * c₁ * c₁)) / (c₂ * c₂))]⟩⟩
      ⟨⟨5, 1, [(1 : K)]⟩, ⟨3, 1, [(((-c₁)) / ((4 : K)))]⟩, ⟨5, 0, [(((3 : K)) / (c₂))]⟩, ⟨3, 0, [(((-(3 : K) * c₁)) / ((4 : K) * c₂))]⟩⟩
      ⟨⟨5, 1, [(3 : K)]⟩, ⟨3, 1, [(((-(3 : K) * c₁)) / ((2 : K)))]⟩, ⟨5, 0, [(((1 : K)) / (c₂))]⟩, ⟨3, 0, [(((-c₁)) / ((2 : K) * c₂))]⟩⟩
      ⟨(-3 * v₁ + 2 * v₃ - 3), (-2 * v₁ + 2 * v₃ - 2), (-2 * v₁ - v₂ + 2 * v₃ - 2), (-v₁ - v₂ + 2 * v₃ - 2)⟩ ⟨(-v₃), (v₁ - v₃ + 1), (-v₁ - 2 * v₂ + v₃ - 2), (-2 * v₂ + v₃ - 2)⟩ ⟨(-v₃), (2 * v₁ - 2 * v₃ + 2), 1, (2 * v₁ - v₃ + 2)⟩
      ⟨⟨3, 3, [(((-(2 : K) * c₁ * s)) / (c₂)), ((((4 : K) * c₁ * c₁ * s)) / (c₂ * c₂)), ((((4 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₂ * c₂ * s - (8 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₂ * s - (4 : K) * c₁ * c₁ * c₁ * c₂ * s - (2 : K) * c₁ * c₁ * c₁ * s)) / (c₂ * c₂ * c₂))]⟩,
       ⟨3, 1, [(((-(3 : K) * c₁)) / ((4 : K) * c₂))]⟩,
       ⟨3, 1, [(((-(3 : K) * c₁)) / ((2 : K) * c₂))]⟩,
       ⟨3, 3, [(-s), (((-(v₃ : K) * c₁ * c₂ * s + c₁ * s)) / (c₂)), (((-(v₃ : K) * (v₃ : K) * c₁ * c₁ * c₂ * s + (v₃ : K) * c₁ * c₁ * c₂ * s - (2 : K) * (v₃ : K) * c₁ * c₁ * s - (2 : K) * c₁ * c₁ * s)) / ((2 : K) * c₂))]⟩,
       ⟨3, 2, [(((-(6 : K))) / (c₂)), (((-(12 : K) * (v₃ : K) * c₁ * c₂ + (9 : K) * c₁ * c₂ * s + (12 : K) * c₁ * c₂ + (12 : K) * c₁)) / ((2 : K) * c₂ * c₂)), (((-(6 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₂ + (9 : K) * (v₃ : K) * c₁ * c₁ * c₂ * s + (18 : K) * (v₃ : K) * c₁ * c₁ * c₂ - (12 : K) * (v₃ : K) * c₁ * c₁ - (9 : K) * c₁ * c₁ * s - (24 : K) * c₁ * c₁)) / ((2 : K) * c₂ * c₂))]⟩,
       ⟨3, 2, [((((3 : K) * c₁ * s)) / ((2 : K) * c₂ * c₂)), ((((3 : K) * (v₃ : K) * c₁ * c₁ * c₂ * s - (3 : K) * c₁ * c₁ * s)) / ((2 : K) * c₂ * c₂ * c₂)), ((((3 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₂ * s - (3 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₂ * s + (6 : K) * (v₃ : K) * c₁ * c₁ * c₁ * s + (6 : K) * c₁ * c₁ * c₁ * s)) / ((4 : K) * c₂ * c₂ * c₂))]⟩,
       ⟨3, 1, [((((2 : K) * c₁)) / (c₂ * c₂)), (((-(4 : K) * (v₃ : K) * c₁ * c₁ * c₂ - (3 : K) * c₁ * c₁ * c₂ * s - (4 : K) * c₁ * c₁)) / ((2 : K) * c₂ * c₂ * c₂)), ((((2 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₂ + (3 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₂ * s - (6 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₂ + (12 : K) * (v₃ : K) * c₁ * c₁ * c₁ + (3 : K) * c₁ * c₁ * c₁ * s + (4 : K) * c₁ * c₁ * c₁)) / ((2 : K) * c₂ * c₂ * c₂))]⟩,
       ⟨3, 0, [((((3 : K) * c₁ * c₁)) / ((8 : K) * c₂ * c₂))]⟩,
       ⟨3, 5, [(((-(6 : K) * c₁ * s)) / (c₂)), ((((12 : K) * c₁ * c₁ * s)) / (c₂ * c₂)), ((((12 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₂ * c₂ * s - (24 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₂ * s - (12 : K) * c₁ * c₁ * c₁ * c₂ * s - (6 : K) * c₁ * c₁ * c₁ * s)) / (c₂ * c₂ * c₂))]⟩,
       ⟨3, 2, [((((9 : K) * c₁ * c₁ * c₁)) / ((4 : K) * c₂ * c₂ * c₂)), (((-(9 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₂ - (9 : K) * c₁ * c₁ * c₁ * c₁)) / ((4 : K) * c₂ * c₂ * c₂ * c₂)), ((((9 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ - (27 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ + (54 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (18 : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / ((8 : K) * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨3, 3, [((((3 : K) * c₁ * c₁ * c₁ * s)) / ((8 : K) * c₂ * c₂)), (((-(3 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₂ * s - (3 : K) * c₁ * c₁ * c₁ * c₁ * s)) / ((8 : K) * c₂ * c₂ * c₂)), ((((3 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ * s - (9 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ * s + (18 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s + (6 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s)) / ((16 : K) * c₂ * c₂ * c₂))]⟩,
       ⟨3, 4, [(((-(9 : K) * c₁ * c₁ * s)) / ((8 : K) * c₂)), (((-(9 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₂ * s + (9 : K) * c₁ * c₁ * c₁ * s)) / ((8 : K) * c₂ * c₂)), (((-(9 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₂ * s + (9 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₂ * s - (18 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s - (18 : K) * c₁ * c₁ * c₁ * c₁ * s)) / ((16 : K) * c₂ * c₂))]⟩,
       ⟨3, 3, [((((3 : K) * c₁ * c₁)) / ((2 : K) * c₂)), (((-(12 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₂ + (9 : K) * c₁ * c₁ * c₁ * c₂ * s - (12 : K) * c₁ * c₁ * c₁)) / ((8 : K) * c₂ * c₂)), ((((6 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₂ - (9 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₂ * s - (18 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₂ + (36 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ - (9 : K) * c₁ * c₁ * c₁ * c₁ * s + (12 : K) * c₁ * c₁ * c₁ * c₁)) / ((8 : K) * c₂ * c₂))]⟩,
       ⟨3, 5, [(((-(9 : K) * c₁ * c₁ * c₁ * s)) / ((4 : K) * c₂ * c₂ * c₂)), ((((9 : K) * c₁ * c₁ * c₁ * c₁ * s)) / ((2 : K) * c₂ * c₂ * c₂ * c₂)), ((((18 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ * c₂ * s - (36 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ * s - (18 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ * s - (9 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s)) / ((4 : K) * c₂ * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨3, 3, [(c₁ * s), (((-(v₃ : K) * c₁ * c₁ * c₂ * s - c₁ * c₁ * s)) / (c₂)), ((((v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₂ * s - (3 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₂ * s + (6 : K) * (v₃ : K) * c₁ * c₁ * c₁ * s + (2 : K) * c₁ * c₁ * c₁ * s)) / ((2 : K) * c₂))]⟩,
       ⟨3, 2, [((((6 : K) * c₁)) / (c₂)), (((-(6 : K) * (v₃ : K) * c₁ * c₁ * c₂ - (6 : K) * c₁ * c₁)) / (c₂ * c₂)), ((((3 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₂ - (9 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₂ + (18 : K) * (v₃ : K) * c₁ * c₁ * c₁ + (6 : K) * c₁ * c₁ * c₁)) / (c₂ * c₂))]⟩,
       ⟨3, -2, [((((2 : K) * c₂ * c₂)) / ((3 : K) * c₁ * s)), (((-(4 : K) * (v₃ : K) * c₂ * c₂ + (3 : K) * c₂ * c₂ * s + (4 : K) * c₂)) / ((6 : K) * s)), ((((2 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₂ * c₂ - (3 : K) * (v₃ : K) * c₁ * c₂ * c₂ * s + (2 : K) * (v₃ : K) * c₁ * c₂ * c₂ - (12 : K) * (v₃ : K) * c₁ * c₂ + (3 : K) * c₁ * c₂ * s - (4 : K) * c₁ * c₂ + (4 : K) * c₁)) / ((6 : K) * s))]⟩,
       ⟨3, -1, [((((3 : K) * c₁)) / ((16 : K))), ((((3 : K) * (v₃ : K) * c₁ * c₁ * c₂ + (3 : K) * c₁ * c₁)) / ((16 : K) * c₂)), ((((3 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₂ * c₂ + (9 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₂ * c₂ - (6 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₂ - (6 : K) * c₁ * c₁ * c₁ * c₂ + (6 : K) * c₁ * c₁ * c₁)) / ((32 : K) * c₂ * c₂))]⟩,
       ⟨3, 0, [(1 : K), (((-(3 : K) * c₁ * s - (4 : K) * c₁)) / ((4 : K)))]⟩,
       ⟨3, 0, [(1 : K), ((((3 : K) * c₁ * s)) / ((4 : K)))]⟩,
       ⟨3, 0, [(1 : K), (((-(3 : K) * c₁ * s)) / ((4 : K)))]⟩,
       ⟨3, 0, [c₁, (((-(6 : K) * (v₃ : K) * c₁ * c₁ * s - (8 : K) * (v₃ : K) * c₁ * c₁ + (3 : K) * c₁ * c₁ * s + (4 : K) * c₁ * c₁)) / ((4 : K))), ((((18 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * s * s + (48 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * s + (32 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ - (27 : K) * (v₃ : K) * c₁ * c₁ * c₁ * s * s - (72 : K) * (v₃ : K) * c₁ * c₁ * c₁ * s - (48 : K) * (v₃ : K) * c₁ * c₁ * c₁ + (9 : K) * c₁ * c₁ * c₁ * s * s + (24 : K) * c₁ * c₁ * c₁ * s + (16 : K) * c₁ * c₁ * c₁)) / ((16 : K)))]⟩,
       ⟨1, 0, [c₂]⟩,
       ⟨1, 0, [(1 : K)]⟩,
       ⟨1, 0, [c₁]⟩,
       ⟨1, 0, [c₂]⟩,
       ⟨3, 0, [(1 : K), ((((3 : K) * (v₃ : K) * c₁ * s)) / ((4 : K))), ((((9 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * s * s - (9 : K) * (v₃ : K) * c₁ * c₁ * s * s)) / ((32 : K)))]⟩,
       ⟨1, 0, [c₁]⟩,
       ⟨1, 0, [c₂]⟩,
       ⟨3, 0, [(1 : K), (((-(3 : K) * (v₃ : K) * c₁ * s)) / ((4 : K))), ((((9 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * s * s - (9 : K) * (v₃ : K) * c₁ * c₁ * s * s)) / ((32 : K)))]⟩,
       ⟨3, 2, [(((-(6 : K) * c₁)) / (c₂)), ((((9 : K) * (v₃ : K) * c₁ * c₁ * c₂ * s + (6 : K) * (v₃ : K) * c₁ * c₁ * c₂ + (6 : K) * c₁ * c₁)) / (c₂ * c₂)), (((-(54 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₂ * s * s - (72 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₂ * s - (24 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₂ + (27 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₂ * s * s + (72 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₂ * s + (72 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₂ - (72 : K) * (v₃ : K) * c₁ * c₁ * c₁ * s - (144 : K) * (v₃ : K) * c₁ * c₁ * c₁ - (48 : K) * c₁ * c₁ * c₁)) / ((8 : K) * c₂ * c₂))]⟩,
       ⟨1, 2, [(-(6 : K))]⟩,
       ⟨1, 4, [((((36 : K) * c₁)) / (c₂))]⟩,
       ⟨1, 2, [((((3 : K) * c₁ * c₁ * s)) / ((2 : K) * c₂ * c₂))]⟩,
       ⟨3, 0, [(1 : K)]⟩,
       ⟨3, 0, [((((3 : K) * c₁ * c₁)) / ((8 : K) * c₂ * c₂)), (((-(9 : K) * (v₃ : K) * c₁ * c₁ * c₁ * s)) / ((32 : K) * c₂ * c₂)), ((((27 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s * s - (27 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s * s)) / ((256 : K) * c₂ * c₂))]⟩,
       ⟨1, 1, [((((3 : K) * c₁ * c₁ * c₁)) / ((4 : K) * c₂ * c₂ * c₂))]⟩,
       ⟨3, 0, [((((3 : K) * c₁ * c₁)) / ((8 : K) * c₂ * c₂))]⟩,
       ⟨1, 1, [(((-(3 : K) * c₁ * c₁ * c₁)) / ((4 : K) * c₂ * c₂ * c₂))]⟩,
       ⟨1, 3, [(((-(9 : K) * c₁ * c₁ * c₁ * c₁)) / ((2 : K) * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 3, [(((-(9 : K) * c₁ * c₁ * c₁ * c₁)) / ((2 : K) * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 3, [(((-(9 : K) * c₁ * c₁ * c₁ * c₁)) / ((2 : K) * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 4, [((((81 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s + (216 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s)) / ((64 : K) * c₂ * c₂ * c₂))]⟩,
       ⟨1, 4, [((((81 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s + (216 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s)) / ((64 : K) * c₂ * c₂ * c₂))]⟩,
       ⟨1, 0, [(-(1 : K))]⟩,
       ⟨1, 0, [(-(1 : K))]⟩,
       ⟨1, 1, [((((9 : K) * (v₃ : K) * c₁ * c₂ * s * s + (24 : K) * (v₃ : K) * c₁ * c₂ * s)) / ((32 : K)))]⟩,
       ⟨1, 0, [(-(1 : K))]⟩,
       ⟨1, 0, [(-(1 : K))]⟩,
       ⟨1, -1, [(((32 : K)) / ((3 : K) * c₁ * c₂ * s * (v₃ : K) * (((3 : K) * s) + (8 : K))))]⟩,
       ⟨⟨1, 3, [s]⟩, ⟨1, 3, [(-c₁ * s)]⟩, ⟨1, 2, [(((6 : K)) / (c₂))]⟩, ⟨1, 2, [(((-(6 : K) * c₁)) / (c₂))]⟩⟩,
       ⟨⟨1, 0, [(-(1 : K))]⟩, ⟨1, -3, [(((-(64 : K) * c₂)) / ((9 : K) * (v₃ : K) * (((3 : K) * s) + (8 : K)) * c₁ * c₁ * s * s))]⟩, ⟨1, 2, [((((3 : K) * c₁ * s)) / ((2 : K) * c₂ * c₂))]⟩, ⟨1, -1, [(((32 : K)) / ((3 : K) * c₁ * c₂ * s * (v₃ : K) * (((3 : K) * s) + (8 : K))))]⟩⟩,
       ⟨⟨1, 0, [(-(1 : K))]⟩, ⟨1, -1, [(((-(3 : K) * c₁)) / ((16 : K)))]⟩, ⟨1, 2, [((((9 : K) * (v₃ : K) * c₁ * c₁ * s * s + (24 : K) * (v₃ : K) * c₁ * c₁ * s)) / ((16 : K) * c₂))]⟩, ⟨1, 1, [((((27 : K) * (v₃ : K) * c₁ * c₁ * c₁ * s * s + (72 : K) * (v₃ : K) * c₁ * c₁ * c₁ * s)) / ((256 : K) * c₂))]⟩⟩⟩ := by
  dsimp (config := { zeta := true, beta := true, iota := true, proj := true }) only [B1StepStgCond]
  try generalize h__d2 : (((3 : K) * c₂ * s * (v₃ : K)) + ((64 : K) * c₂ * (v₃ : K)) - ((12 : K) * s)) = d__2 at *
  try generalize h__d3 : (((3 : K) * c₂ * s * (v₃ : K)) + ((8 : K) * c₂ * (v₃ : K)) - (32 : K)) = d__3 at *
  try generalize h__d4 : (((3 : K) * s) + (8 : K)) = d__4 at *
  try generalize h__d5 : (((3 : K) * s) - (4 : K)) = d__5 at *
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
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-3 : K) ≠ 0)) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (4 : K) ≠ 0)) hc2) hc2) hc2))⟩, by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-9 : K) ≠ 0)) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (2 : K) ≠ 0)) hc2) hc2) hc2) hc2))⟩, by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_zto, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (27 : K) ≠ 0)) hs) hv_nz1) hs_nz3) hc1) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (64 : K) ≠ 0)) hc2) hc2) hc2))⟩, by b1_jp,
      (by b1_om), by b1_jp⟩,
     ⟨⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (9 : K) ≠ 0)) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (2 : K) ≠ 0)) hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (9 : K) ≠ 0)) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (2 : K) ≠ 0)) hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (9 : K) ≠ 0)) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (2 : K) ≠ 0)) hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (by norm_num : (-1 : K) ≠ 0), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (by norm_num : (-1 : K) ≠ 0), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (3 : K) ≠ 0)) hc1) hc2) hs) hv_nz1) hs_nz3) ((by norm_num : (32 : K) ≠ 0))), by b1_om, by b1_om, by b1_eq⟩,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp⟩⟩

set_option linter.unusedVariables false in
set_option maxHeartbeats 6000000 in
private theorem cHD3_B0_L2_cond {K : Type u} [Field K] [CharZero K]
    (v₁ v₂ v₃ : ℤ) {c₁ c₂ s : K}
    (hc1 : c₁ ≠ 0) (hc2 : c₂ ≠ 0) (hs : s ≠ 0)
    (hv1 : v₁ = 2 * v₃ - 1)
    (hv2 : v₂ = -1)
    (hv3 : v₃ ≤ -1)
    (hv_nz1 : (v₃ : K) ≠ 0)
    (hs_nz1 : (((3 : K) * c₂ * s * (v₃ : K)) + ((64 : K) * c₂ * (v₃ : K)) - ((12 : K) * s)) ≠ 0)
    (hs_nz2 : (((3 : K) * c₂ * s * (v₃ : K)) + ((8 : K) * c₂ * (v₃ : K)) - (32 : K)) ≠ 0)
    (hs_nz3 : (((3 : K) * s) + (8 : K)) ≠ 0)
    (hs_nz4 : (((3 : K) * s) - (4 : K)) ≠ 0) :
    B1StepStgCond ⟨.XE (.TL), .XR, .XE (.TL), .XL, .XL, .XE (.TR), .XL, .XR, .XE (.TL), .XR, .XR, .XE (.TR), .XR, .XL, .XR, .XL⟩ (2 * v₃ - 1) (-1) (v₃) (c₁) c₂
      ⟨(-v₃), (v₁ - v₃ + 1), (-2 * v₂ - 1), (v₁ - 2 * v₂ - 1)⟩ ⟨(-v₃), (v₁ - v₃ + 1), (-v₁ - 2 * v₂ + v₃ - 2), (-2 * v₂ + v₃ - 2)⟩ ⟨(-v₁ - 1), 0, (-v₂), (v₁ - v₂)⟩
      ⟨⟨1, 0, [(-(1 : K))]⟩, ⟨1, -1, [(((-c₂)) / ((2 : K)))]⟩, ⟨1, 1, [(((-c₁)) / (c₂ * c₂))]⟩, ⟨1, 0, [(((-c₁)) / ((2 : K) * c₂))]⟩⟩
      ⟨⟨1, 0, [(-(1 : K))]⟩, ⟨1, -3, [(((-(64 : K) * c₂)) / ((9 : K) * (v₃ : K) * (((3 : K) * s) + (8 : K)) * c₁ * c₁ * s * s))]⟩, ⟨1, 2, [((((3 : K) * c₁ * s)) / ((2 : K) * c₂ * c₂))]⟩, ⟨1, -1, [(((32 : K)) / ((3 : K) * c₁ * c₂ * s * (v₃ : K) * (((3 : K) * s) + (8 : K))))]⟩⟩
      ⟨⟨5, 1, [(3 : K)]⟩, ⟨2, 1, [(-c₁)]⟩, ⟨5, 0, [(((2 : K)) / (c₂))]⟩, ⟨2, 0, [(((-(2 : K) * c₁)) / ((3 : K) * c₂))]⟩⟩
      ⟨(-v₁ - 1), 0, (-2 * v₁ - 2 * v₂ + 2 * v₃ - 3), (-v₁ - 2 * v₂ + 2 * v₃ - 3)⟩ ⟨(v₁ - 2 * v₃ + 1), (v₁ - v₃ + 1), (-3 * v₂ - 2), (-3 * v₂ + v₃ - 3)⟩ ⟨(v₁ - 2 * v₃ + 1), (v₁ - v₃ + 1), (v₁ - v₃ + 2), (v₁ + 1)⟩
      ⟨⟨1, 0, [((c₁) / ((2 : K) * c₂))]⟩,
       ⟨1, -1, [(((-(32 : K))) / ((3 : K) * c₁ * c₂ * s * (v₃ : K) * (((3 : K) * s) + (8 : K))))]⟩,
       ⟨1, 1, [(((-(2 : K) * c₁)) / (c₂))]⟩,
       ⟨1, 0, [(1 : K)]⟩,
       ⟨1, 2, [(((-(3 : K) * c₁)) / (c₂ * c₂))]⟩,
       ⟨1, 2, [(((c₁ * c₁ * s)) / (c₂ * c₂ * c₂))]⟩,
       ⟨1, 0, [(((-c₁)) / (c₂ * c₂))]⟩,
       ⟨1, -1, [(((-(64 : K))) / ((9 : K) * s * (v₃ : K) * (((3 : K) * s) + (8 : K)) * c₂ * c₂))]⟩,
       ⟨1, 1, [(((-(3 : K) * c₁)) / ((2 : K) * c₂))]⟩,
       ⟨1, 0, [((((32 : K) * c₁)) / ((3 : K) * s * (v₃ : K) * (((3 : K) * s) + (8 : K)) * c₂ * c₂ * c₂))]⟩,
       ⟨1, -2, [(((-(32 : K))) / ((9 : K) * c₂ * s * (v₃ : K) * (((3 : K) * s) + (8 : K))))]⟩,
       ⟨1, 0, [(((-(32 : K))) / ((3 : K) * c₂ * s * (v₃ : K) * (((3 : K) * s) + (8 : K))))]⟩,
       ⟨1, -2, [(((-(32 : K))) / ((3 : K) * c₁ * (v₃ : K) * (((3 : K) * s) + (8 : K)) * s * s))]⟩,
       ⟨1, 0, [((((32 : K) * c₁)) / ((3 : K) * s * (v₃ : K) * (((3 : K) * s) + (8 : K)) * c₂ * c₂ * c₂))]⟩,
       ⟨1, -1, [((c₂) / ((2 : K)))]⟩,
       ⟨1, 1, [(((-(3 : K) * c₁)) / ((2 : K) * c₂))]⟩,
       ⟨1, -2, [(((c₂ * c₂ * c₂)) / (s * c₁ * c₁))]⟩,
       ⟨1, -1, [(((64 : K)) / ((9 : K) * c₁ * s * (v₃ : K) * (((3 : K) * s) + (8 : K))))]⟩,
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
       ⟨1, -1, [(((-(64 : K))) / ((9 : K) * s * (v₃ : K) * (((3 : K) * s) + (8 : K)) * c₂ * c₂))]⟩,
       ⟨1, -1, [((((64 : K) * c₁)) / ((9 : K) * s * (v₃ : K) * (((3 : K) * s) + (8 : K)) * c₂ * c₂ * c₂))]⟩,
       ⟨1, 0, [(((-c₁ * c₁)) / (c₂ * c₂))]⟩,
       ⟨1, 2, [(((-c₁ * c₁ * c₁ * c₁ * c₁ * s)) / (c₂ * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 1, [(((-(64 : K) * c₁ * c₁ * c₁)) / ((3 : K) * s * (v₃ : K) * (((3 : K) * s) + (8 : K)) * c₂ * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 4, [(((-(3 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s)) / (c₂ * c₂ * c₂ * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 3, [((((3 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s)) / ((2 : K) * c₂ * c₂ * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 2, [((((3 : K) * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 2, [((((3 : K) * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 3, [(((-(27 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s * s * s - (72 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s * s)) / ((64 : K) * c₂ * c₂))]⟩,
       ⟨1, 2, [((((27 : K) * (v₃ : K) * c₁ * c₁ * c₁ * s * s * s + (72 : K) * (v₃ : K) * c₁ * c₁ * c₁ * s * s)) / ((128 : K) * c₂))]⟩,
       ⟨1, 1, [((((27 : K) * (v₃ : K) * c₁ * c₂ * s * s + (72 : K) * (v₃ : K) * c₁ * c₂ * s)) / ((64 : K)))]⟩,
       ⟨1, -3, [(((-(64 : K) * c₂ * c₂)) / ((9 : K) * (v₃ : K) * (((3 : K) * s) + (8 : K)) * s * s * c₁ * c₁ * c₁ * c₁))]⟩,
       ⟨1, -2, [((((128 : K) * c₂)) / ((9 : K) * (v₃ : K) * (((3 : K) * s) + (8 : K)) * s * s * c₁ * c₁ * c₁))]⟩,
       ⟨1, -1, [(((64 : K)) / ((9 : K) * c₁ * c₂ * s * (v₃ : K) * (((3 : K) * s) + (8 : K))))]⟩,
       ⟨⟨1, -3, [(((-(64 : K) * c₂ * c₂)) / ((9 : K) * (v₃ : K) * (((3 : K) * s) + (8 : K)) * s * s * c₁ * c₁ * c₁ * c₁))]⟩, ⟨1, -3, [((((64 : K) * c₂ * c₂)) / ((9 : K) * (v₃ : K) * (((3 : K) * s) + (8 : K)) * s * s * c₁ * c₁ * c₁))]⟩, ⟨1, -1, [(((64 : K)) / ((3 : K) * (v₃ : K) * (((3 : K) * s) + (8 : K)) * s * s * c₁ * c₁ * c₁))]⟩, ⟨1, -1, [(((-(64 : K))) / ((3 : K) * (v₃ : K) * (((3 : K) * s) + (8 : K)) * c₁ * c₁ * s * s))]⟩⟩,
       ⟨⟨1, 3, [(((-(27 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s * s * s - (72 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s * s)) / ((64 : K) * c₂ * c₂))]⟩, ⟨1, 0, [(-c₁)]⟩, ⟨1, 2, [(((c₁ * c₁ * s)) / (c₂ * c₂ * c₂))]⟩, ⟨1, -1, [(((64 : K)) / ((9 : K) * c₁ * c₂ * s * (v₃ : K) * (((3 : K) * s) + (8 : K))))]⟩⟩,
       ⟨⟨1, 2, [((((27 : K) * (v₃ : K) * c₁ * c₁ * c₁ * s * s * s + (72 : K) * (v₃ : K) * c₁ * c₁ * c₁ * s * s)) / ((128 : K) * c₂))]⟩, ⟨1, 1, [(((c₁ * c₁ * s)) / ((2 : K) * c₂))]⟩, ⟨1, 1, [(((-(27 : K) * (v₃ : K) * c₁ * c₁ * s * s - (72 : K) * (v₃ : K) * c₁ * c₁ * s)) / ((64 : K) * c₂))]⟩, ⟨1, 0, [(((-c₁)) / (c₂))]⟩⟩⟩ := by
  dsimp (config := { zeta := true, beta := true, iota := true, proj := true }) only [B1StepStgCond]
  try generalize h__d2 : (((3 : K) * c₂ * s * (v₃ : K)) + ((64 : K) * c₂ * (v₃ : K)) - ((12 : K) * s)) = d__2 at *
  try generalize h__d3 : (((3 : K) * c₂ * s * (v₃ : K)) + ((8 : K) * c₂ * (v₃ : K)) - (32 : K)) = d__3 at *
  try generalize h__d4 : (((3 : K) * s) + (8 : K)) = d__4 at *
  try generalize h__d5 : (((3 : K) * s) - (4 : K)) = d__5 at *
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
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero ((by norm_num : (-32 : K) ≠ 0)) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (3 : K) ≠ 0)) hc1) hv_nz1) hs_nz3) hs) hs))⟩, by b1_jp,
      (by b1_om), by b1_jp⟩,
     ⟨⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero ((by norm_num : (32 : K) ≠ 0)) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (3 : K) ≠ 0)) hs) hv_nz1) hs_nz3) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero ((by norm_num : (32 : K) ≠ 0)) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (3 : K) ≠ 0)) hs) hv_nz1) hs_nz3) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero ((by norm_num : (32 : K) ≠ 0)) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (3 : K) ≠ 0)) hs) hv_nz1) hs_nz3) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero ((by norm_num : (-3 : K) ≠ 0)) hc1) (mul_ne_zero ((by norm_num : (2 : K) ≠ 0)) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero ((by norm_num : (-3 : K) ≠ 0)) hc1) (mul_ne_zero ((by norm_num : (2 : K) ≠ 0)) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      by b1_jp,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero ((by norm_num : (-64 : K) ≠ 0)) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (9 : K) ≠ 0)) hs) hv_nz1) hs_nz3) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩⟩,
     ⟨by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev⟩,
     ⟨by b1_jp, (by b1_om), by b1_jp, by b1_jp,
      by b1_jp, ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (by norm_num : (1 : K) ≠ 0)⟩, by b1_jp,
      by b1_jp, by b1_jp, (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-64 : K) ≠ 0)) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (3 : K) ≠ 0)) hs) hv_nz1) hs_nz3) hc2) hc2) hc2) hc2) hc2))⟩, by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp⟩,
     ⟨⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (64 : K) ≠ 0)) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (3 : K) ≠ 0)) hs) hv_nz1) hs_nz3) hc2) hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (64 : K) ≠ 0)) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (3 : K) ≠ 0)) hs) hv_nz1) hs_nz3) hc2) hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (64 : K) ≠ 0)) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (3 : K) ≠ 0)) hs) hv_nz1) hs_nz3) hc2) hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-9 : K) ≠ 0)) hv_nz1) hs_nz3) hs) hs) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero ((by norm_num : (64 : K) ≠ 0)) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (9 : K) ≠ 0)) hv_nz1) hs_nz3) hs) hs) hc1) hc1) hc1) (mul_ne_zero ((by norm_num : (128 : K) ≠ 0)) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (9 : K) ≠ 0)) hc1) hc2) hs) hv_nz1) hs_nz3) ((by norm_num : (64 : K) ≠ 0))), by b1_om, by b1_om, by b1_eq⟩,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp⟩⟩

set_option linter.unusedVariables false in
set_option maxHeartbeats 2400000 in
private theorem cHD3_B0_L3_cond {K : Type u} [Field K] [CharZero K]
    (v₁ v₂ v₃ : ℤ) {c₁ c₂ s : K}
    (hc1 : c₁ ≠ 0) (hc2 : c₂ ≠ 0) (hs : s ≠ 0)
    (hv1 : v₁ = 2 * v₃ - 1)
    (hv2 : v₂ = -1)
    (hv3 : v₃ ≤ -1)
    (hv_nz1 : (v₃ : K) ≠ 0)
    (hs_nz1 : (((3 : K) * c₂ * s * (v₃ : K)) + ((64 : K) * c₂ * (v₃ : K)) - ((12 : K) * s)) ≠ 0)
    (hs_nz2 : (((3 : K) * c₂ * s * (v₃ : K)) + ((8 : K) * c₂ * (v₃ : K)) - (32 : K)) ≠ 0)
    (hs_nz3 : (((3 : K) * s) + (8 : K)) ≠ 0)
    (hs_nz4 : (((3 : K) * s) - (4 : K)) ≠ 0) :
    B1StepStgCond ⟨.XE (.TL), .XR, .XE (.TL), .XL, .XL, .XE (.TR), .XL, .XL, .XR, .XE (.TE 0), .XL, .XE (.TR), .XE (.TR), .XE (.TE 0), .XL, .XE (.TE 0)⟩ (2 * v₃ - 1) (-1) (v₃) (c₁) c₂
      ⟨(-v₃), (v₁ - v₃ + 1), 1, (v₁ + 1)⟩ ⟨(-v₃), (2 * v₁ - 2 * v₃ + 2), 1, (2 * v₁ - v₃ + 2)⟩ ⟨(v₁ - 2 * v₃ + 1), (v₁ - v₃ + 1), (v₁ - v₃ + 2), (v₁ + 1)⟩
      ⟨⟨1, 0, [(((-(1 : K))) / ((2 : K)))]⟩, ⟨1, 0, [((c₁) / ((3 : K)))]⟩, ⟨1, 0, [(((1 : K)) / (c₂))]⟩, ⟨1, 0, [(((-(2 : K) * c₁)) / ((3 : K) * c₂))]⟩⟩
      ⟨⟨1, 0, [(-(1 : K))]⟩, ⟨1, -1, [(((-(3 : K) * c₁)) / ((16 : K)))]⟩, ⟨1, 2, [((((9 : K) * (v₃ : K) * c₁ * c₁ * s * s + (24 : K) * (v₃ : K) * c₁ * c₁ * s)) / ((16 : K) * c₂))]⟩, ⟨1, 1, [((((27 : K) * (v₃ : K) * c₁ * c₁ * c₁ * s * s + (72 : K) * (v₃ : K) * c₁ * c₁ * c₁ * s)) / ((256 : K) * c₂))]⟩⟩
      ⟨⟨1, 2, [((((27 : K) * (v₃ : K) * c₁ * c₁ * c₁ * s * s * s + (72 : K) * (v₃ : K) * c₁ * c₁ * c₁ * s * s)) / ((128 : K) * c₂))]⟩, ⟨1, 1, [(((c₁ * c₁ * s)) / ((2 : K) * c₂))]⟩, ⟨1, 1, [(((-(27 : K) * (v₃ : K) * c₁ * c₁ * s * s - (72 : K) * (v₃ : K) * c₁ * c₁ * s)) / ((64 : K) * c₂))]⟩, ⟨1, 0, [(((-c₁)) / (c₂))]⟩⟩
      ⟨(-v₁ - 1), 0, 1, (v₁ + 1)⟩ ⟨(v₁ - 2 * v₃ + 1), (v₁ - v₃ + 1), (v₁ - v₃ + 2), (v₁ + 1)⟩ ⟨(v₁ - 2 * v₃ + 1), (2 * v₁ - 2 * v₃ + 2), (v₁ - v₃ + 2), (2 * v₁ - v₃ + 2)⟩
      ⟨⟨1, 0, [((c₁) / ((3 : K) * c₂))]⟩,
       ⟨1, 1, [(((-(27 : K) * (v₃ : K) * c₁ * c₁ * c₁ * s * s - (72 : K) * (v₃ : K) * c₁ * c₁ * c₁ * s)) / ((256 : K) * c₂))]⟩,
       ⟨1, 2, [(((-(27 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s * s * s - (72 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s * s)) / ((128 : K) * c₂ * c₂))]⟩,
       ⟨1, 0, [(((1 : K)) / ((2 : K)))]⟩,
       ⟨1, 2, [((((27 : K) * (v₃ : K) * c₁ * c₁ * c₁ * s * s * s + (72 : K) * (v₃ : K) * c₁ * c₁ * c₁ * s * s)) / ((128 : K) * c₂ * c₂))]⟩,
       ⟨1, 2, [((((9 : K) * (v₃ : K) * c₁ * c₁ * c₁ * s * s + (24 : K) * (v₃ : K) * c₁ * c₁ * c₁ * s)) / ((32 : K) * c₂ * c₂))]⟩,
       ⟨1, 1, [((((9 : K) * (v₃ : K) * c₁ * c₁ * c₁ * s * s + (24 : K) * (v₃ : K) * c₁ * c₁ * c₁ * s)) / ((32 : K) * c₂ * c₂))]⟩,
       ⟨1, 1, [(((-(27 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s * s - (72 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s)) / ((256 : K) * c₂ * c₂))]⟩,
       ⟨1, 2, [(((-(9 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s * s * s - (24 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s * s)) / ((128 : K) * c₂ * c₂))]⟩,
       ⟨1, 3, [((((243 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s * s + (1296 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s + (1728 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s)) / ((16384 : K) * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 1, [((((9 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s + (24 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s)) / ((256 : K) * c₂ * c₂))]⟩,
       ⟨1, 2, [((((27 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s + (72 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s)) / ((1024 : K) * c₂ * c₂))]⟩,
       ⟨1, 1, [(((-(27 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s - (72 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s)) / ((1024 : K) * c₂ * c₂))]⟩,
       ⟨1, 3, [((((243 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s * s + (1296 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s + (1728 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s)) / ((32768 : K) * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 0, [(((-c₁)) / ((3 : K)))]⟩,
       ⟨1, 2, [(((-(9 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s * s * s - (24 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s * s)) / ((64 : K) * c₂ * c₂))]⟩,
       ⟨1, -2, [((((32 : K) * c₂ * c₂)) / ((3 : K) * s * (v₃ : K) * (((3 : K) * s) + (8 : K)) * c₁ * c₁ * c₁))]⟩,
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
       ⟨1, 2, [((((27 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s * s * s + (72 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s * s)) / ((128 : K) * c₂ * c₂))]⟩,
       ⟨1, 2, [((((27 : K) * (v₃ : K) * c₁ * c₁ * c₁ * s * s * s + (72 : K) * (v₃ : K) * c₁ * c₁ * c₁ * s * s)) / ((128 : K) * c₂))]⟩,
       ⟨1, 4, [((((243 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s * s * s + (1296 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s * s + (1728 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s)) / ((8192 : K) * c₂ * c₂ * c₂))]⟩,
       ⟨1, 2, [((((9 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s * s + (24 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s)) / ((32 : K) * c₂ * c₂))]⟩,
       ⟨1, 2, [((((9 : K) * (v₃ : K) * c₁ * c₁ * c₁ * s * s + (24 : K) * (v₃ : K) * c₁ * c₁ * c₁ * s)) / ((32 : K) * c₂))]⟩,
       ⟨1, 1, [(((-(27 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s * s - (72 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s)) / ((256 : K) * c₂ * c₂))]⟩,
       ⟨1, 2, [(((-(243 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s - (1296 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s - (1728 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s)) / ((8192 : K) * c₂ * c₂ * c₂))]⟩,
       ⟨1, 1, [((((45 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s * s + (120 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s)) / ((256 : K) * c₂ * c₂))]⟩,
       ⟨1, 4, [((((2187 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s * s * s + (17496 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s * s + (46656 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s + (41472 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s)) / ((262144 : K) * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 4, [(((-(6561 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s * s * s * s - (52488 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s * s * s - (139968 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s * s - (124416 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s)) / ((1048576 : K) * c₂ * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 6, [(((-(59049 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s * s * s * s * s * s - (629856 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s * s * s * s * s - (2519424 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s * s * s * s - (4478976 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s * s * s - (2985984 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s * s)) / ((33554432 : K) * c₂ * c₂ * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 6, [((((59049 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s * s * s * s * s * s * s + (551124 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s * s * s * s * s * s + (1679616 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s * s * s * s * s + (1119744 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s * s * s * s - (2985984 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s * s * s - (3981312 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s * s)) / ((67108864 : K) * c₂ * c₂ * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 5, [((((2187 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s * s * s * s + (17496 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s * s * s + (46656 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s * s + (41472 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s)) / ((524288 : K) * c₂ * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 5, [(((-(6561 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s * s * s * s * s - (43740 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s * s * s * s - (69984 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s * s * s + (62208 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s * s + (165888 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s)) / ((2097152 : K) * c₂ * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 2, [(((-(9 : K) * (v₃ : K) * c₁ * c₁ * c₁ * s * s - (24 : K) * (v₃ : K) * c₁ * c₁ * c₁ * s)) / ((32 : K) * c₂))]⟩,
       ⟨1, 2, [((((9 : K) * (v₃ : K) * c₁ * c₁ * c₁ * s * s * s + (12 : K) * (v₃ : K) * c₁ * c₁ * c₁ * s * s - (32 : K) * (v₃ : K) * c₁ * c₁ * c₁ * s)) / ((64 : K) * c₂))]⟩,
       ⟨1, 1, [(((-(3 : K) * s + (4 : K))) / ((6 : K)))]⟩,
       ⟨1, -2, [(((-(32 : K) * c₂)) / ((3 : K) * s * (v₃ : K) * (((3 : K) * s) + (8 : K)) * c₁ * c₁ * c₁))]⟩,
       ⟨1, -2, [((((64 : K) * c₂)) / (s * (v₃ : K) * (((3 : K) * s) - (4 : K)) * (((3 : K) * s) + (8 : K)) * c₁ * c₁ * c₁))]⟩,
       ⟨1, -1, [(((-(6 : K))) / ((((3 : K) * s) - (4 : K))))]⟩,
       ⟨⟨1, -2, [(((-(16 : K) * c₂)) / ((3 : K) * s * (v₃ : K) * (((3 : K) * s) + (8 : K)) * c₁ * c₁ * c₁))]⟩, ⟨1, -2, [(((-(64 : K) * c₂)) / ((3 : K) * s * (v₃ : K) * (((3 : K) * s) - (4 : K)) * (((3 : K) * s) + (8 : K)) * c₁ * c₁))]⟩, ⟨1, 0, [(((-(3 : K) * s)) / ((4 : K) * c₂))]⟩, ⟨1, 0, [(((-(3 : K) * c₁ * s)) / (c₂ * (((3 : K) * s) - (4 : K))))]⟩⟩,
       ⟨⟨1, 2, [(((-(9 : K) * (v₃ : K) * c₁ * c₁ * c₁ * s * s - (24 : K) * (v₃ : K) * c₁ * c₁ * c₁ * s)) / ((32 : K) * c₂))]⟩, ⟨1, -1, [((((6 : K) * c₂)) / ((((3 : K) * s) - (4 : K))))]⟩, ⟨1, 2, [((((9 : K) * (v₃ : K) * c₁ * c₁ * c₁ * s * s + (24 : K) * (v₃ : K) * c₁ * c₁ * c₁ * s)) / ((32 : K) * c₂ * c₂))]⟩, ⟨1, -1, [(((-(6 : K))) / ((((3 : K) * s) - (4 : K))))]⟩⟩,
       ⟨⟨1, 2, [((((9 : K) * (v₃ : K) * c₁ * c₁ * c₁ * s * s * s + (12 : K) * (v₃ : K) * c₁ * c₁ * c₁ * s * s - (32 : K) * (v₃ : K) * c₁ * c₁ * c₁ * s)) / ((64 : K) * c₂))]⟩, ⟨1, 2, [(((-(27 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s * s * s - (36 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s * s + (96 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s)) / ((512 : K) * c₂))]⟩, ⟨1, 2, [(((-(9 : K) * (v₃ : K) * c₁ * c₁ * c₁ * s * s * s - (12 : K) * (v₃ : K) * c₁ * c₁ * c₁ * s * s + (32 : K) * (v₃ : K) * c₁ * c₁ * c₁ * s)) / ((64 : K) * c₂ * c₂))]⟩, ⟨1, 2, [((((27 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s * s * s + (36 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s * s - (96 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s)) / ((512 : K) * c₂ * c₂))]⟩⟩⟩ := by
  dsimp (config := { zeta := true, beta := true, iota := true, proj := true }) only [B1StepStgCond]
  try generalize h__d2 : (((3 : K) * c₂ * s * (v₃ : K)) + ((64 : K) * c₂ * (v₃ : K)) - ((12 : K) * s)) = d__2 at *
  try generalize h__d3 : (((3 : K) * c₂ * s * (v₃ : K)) + ((8 : K) * c₂ * (v₃ : K)) - (32 : K)) = d__3 at *
  try generalize h__d4 : (((3 : K) * s) + (8 : K)) = d__4 at *
  try generalize h__d5 : (((3 : K) * s) - (4 : K)) = d__5 at *
  refine ⟨⟨by omega, by omega, by omega, by omega, by omega, by omega,
      by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
      by omega, by omega, by omega, by omega⟩,
     ⟨by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (9 : K) ≠ 0)) hv_nz1) hs_nz3) hs) hs) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero ((by norm_num : (128 : K) ≠ 0)) hc2) hc2))⟩, by b1_jp,
      (by b1_om), by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (3 : K) ≠ 0)) hs) hv_nz1) hs_nz3) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero ((by norm_num : (32 : K) ≠ 0)) hc2) hc2))⟩, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-9 : K) ≠ 0)) hv_nz1) hs_nz3) hs) hs) hc1) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero ((by norm_num : (1024 : K) ≠ 0)) hc2) hc2))⟩, by b1_jp,
      (by b1_om), by b1_jp⟩,
     ⟨⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (27 : K) ≠ 0)) hv_nz1) hv_nz1) hs_nz3) hs_nz3) hs) hs) hs) hc1) hc1) hc1) hc1) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (32768 : K) ≠ 0)) hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (27 : K) ≠ 0)) hv_nz1) hv_nz1) hs_nz3) hs_nz3) hs) hs) hs) hc1) hc1) hc1) hc1) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (32768 : K) ≠ 0)) hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (27 : K) ≠ 0)) hv_nz1) hv_nz1) hs_nz3) hs_nz3) hs) hs) hs) hc1) hc1) hc1) hc1) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (32768 : K) ≠ 0)) hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-3 : K) ≠ 0)) hv_nz1) hs_nz3) hs) hs) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero ((by norm_num : (128 : K) ≠ 0)) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-3 : K) ≠ 0)) hv_nz1) hs_nz3) hs) hs) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero ((by norm_num : (128 : K) ≠ 0)) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      by b1_jp,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-9 : K) ≠ 0)) hs) hv_nz1) hs_nz3) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero ((by norm_num : (256 : K) ≠ 0)) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩⟩,
     ⟨by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev⟩,
     ⟨by b1_jp, (by b1_om), by b1_jp, by b1_jp,
      by b1_jp, (by b1_om), by b1_jp,
      by b1_jp, by b1_jp, ⟨by b1_om, by b1_om, by b1_om, by b1_zto, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (15 : K) ≠ 0)) hs) hv_nz1) hs_nz3) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero ((by norm_num : (256 : K) ≠ 0)) hc2) hc2))⟩, by b1_jp,
      (by b1_om), by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-243 : K) ≠ 0)) hv_nz1) hv_nz1) hv_nz1) hs_nz3) hs_nz3) hs_nz3) hs) hs) hs) hs) hc1) hc1) hc1) hc1) hc1) hc1) hc1) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (1048576 : K) ≠ 0)) hc2) hc2) hc2) hc2) hc2))⟩, by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-729 : K) ≠ 0)) hv_nz1) hv_nz1) hv_nz1) hv_nz1) hs_nz3) hs_nz3) hs_nz3) hs_nz3) hs) hs) hs) hs) hs) hc1) hc1) hc1) hc1) hc1) hc1) hc1) hc1) hc1) hc1) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (33554432 : K) ≠ 0)) hc2) hc2) hc2) hc2) hc2) hc2))⟩, by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_zto, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (243 : K) ≠ 0)) hs_nz4) hv_nz1) hv_nz1) hv_nz1) hv_nz1) hs_nz3) hs_nz3) hs_nz3) hs_nz3) hs) hs) hs) hs) hs) hc1) hc1) hc1) hc1) hc1) hc1) hc1) hc1) hc1) hc1) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (67108864 : K) ≠ 0)) hc2) hc2) hc2) hc2) hc2) hc2))⟩, by b1_jp,
      (by b1_om), by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_zto, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-81 : K) ≠ 0)) hs_nz4) hv_nz1) hv_nz1) hv_nz1) hs_nz3) hs_nz3) hs_nz3) hs) hs) hs) hs) hc1) hc1) hc1) hc1) hc1) hc1) hc1) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (2097152 : K) ≠ 0)) hc2) hc2) hc2) hc2) hc2))⟩, by b1_jp⟩,
     ⟨⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (243 : K) ≠ 0)) hv_nz1) hv_nz1) hv_nz1) hs_nz3) hs_nz3) hs_nz3) hs) hs) hs) hs) hc1) hc1) hc1) hc1) hc1) hc1) hc1) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (1048576 : K) ≠ 0)) hc2) hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (243 : K) ≠ 0)) hv_nz1) hv_nz1) hv_nz1) hs_nz3) hs_nz3) hs_nz3) hs) hs) hs) hs) hc1) hc1) hc1) hc1) hc1) hc1) hc1) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (1048576 : K) ≠ 0)) hc2) hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (243 : K) ≠ 0)) hv_nz1) hv_nz1) hv_nz1) hs_nz3) hs_nz3) hs_nz3) hs) hs) hs) hs) hc1) hc1) hc1) hc1) hc1) hc1) hc1) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (1048576 : K) ≠ 0)) hc2) hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-3 : K) ≠ 0)) hs) hv_nz1) hs_nz3) hc1) hc1) hc1) (mul_ne_zero ((by norm_num : (32 : K) ≠ 0)) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hs) hv_nz1) hs_nz4) hs_nz3) hc1) hc1) hc1) (mul_ne_zero ((by norm_num : (64 : K) ≠ 0)) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero ((by norm_num : (-1 : K) ≠ 0)) hs_nz4) ((by norm_num : (6 : K) ≠ 0))), by b1_om, by b1_om, by b1_eq⟩,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp⟩⟩

set_option linter.unusedVariables false in
set_option maxHeartbeats 2400000 in
private theorem cHD3_B0_R0_cond {K : Type u} [Field K] [CharZero K]
    (v₁ v₂ v₃ : ℤ) {c₁ c₂ s : K}
    (hc1 : c₁ ≠ 0) (hc2 : c₂ ≠ 0) (hs : s ≠ 0)
    (hv1 : v₁ = 2 * v₃ - 1)
    (hv2 : v₂ = -1)
    (hv3 : v₃ ≤ -1)
    (hv_nz1 : (v₃ : K) ≠ 0)
    (hs_nz1 : (((3 : K) * c₂ * s * (v₃ : K)) + ((64 : K) * c₂ * (v₃ : K)) - ((12 : K) * s)) ≠ 0)
    (hs_nz2 : (((3 : K) * c₂ * s * (v₃ : K)) + ((8 : K) * c₂ * (v₃ : K)) - (32 : K)) ≠ 0)
    (hs_nz3 : (((3 : K) * s) + (8 : K)) ≠ 0)
    (hs_nz4 : (((3 : K) * s) - (4 : K)) ≠ 0) :
    B1StepStgCond ⟨.XE (.TL), .XR, .XE (.TL), .XL, .XL, .XE (.TR), .XL, .XL, .XE (.TL), .XE (.TE 0), .XE (.TL), .XE (.TR), .XR, .XL, .XE (.TE 0), .XL⟩ (2 * v₃ - 1) (-1) (v₃) (c₁) c₂
      ⟨(-v₁ - 1), 0, (-v₂), (v₁ - v₂)⟩ ⟨(-v₁ - 1), 0, (-v₂), (v₁ - v₂)⟩ ⟨(-v₁ - 1), 0, (-v₂), (v₁ - v₂)⟩
      ⟨⟨5, 1, [(2 : K)]⟩, ⟨3, 1, [(-c₁)]⟩, ⟨5, 0, [(((1 : K)) / (c₂))]⟩, ⟨3, 0, [(((-c₁)) / ((2 : K) * c₂))]⟩⟩
      ⟨⟨5, 1, [(3 : K)]⟩, ⟨3, 1, [(((-(3 : K) * c₁)) / ((2 : K)))]⟩, ⟨5, 0, [(((1 : K)) / (c₂))]⟩, ⟨3, 0, [(((-c₁)) / ((2 : K) * c₂))]⟩⟩
      ⟨⟨5, 1, [(3 : K)]⟩, ⟨2, 1, [(-c₁)]⟩, ⟨5, 0, [(((2 : K)) / (c₂))]⟩, ⟨2, 0, [(((-(2 : K) * c₁)) / ((3 : K) * c₂))]⟩⟩
      ⟨(-2 * v₁ + v₃ - 2), (-v₁ + v₃ - 1), (-v₁ - v₂ + v₃ - 1), (-v₂ + v₃ - 1)⟩ ⟨(-v₃), (v₁ - v₃ + 1), (-2 * v₂ - 1), (v₁ - 2 * v₂ - 1)⟩ ⟨(-v₃), (v₁ - v₃ + 1), 1, (v₁ + 1)⟩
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
       ⟨2, 0, [c₁, (((-(4 : K) * (v₃ : K) * c₁ * c₁ + (2 : K) * c₁ * c₁)) / ((3 : K)))]⟩,
       ⟨1, 0, [c₂]⟩,
       ⟨1, 0, [(1 : K)]⟩,
       ⟨1, 0, [c₁]⟩,
       ⟨1, 0, [c₂]⟩,
       ⟨2, 0, [(1 : K), ((((2 : K) * (v₃ : K) * c₁)) / ((3 : K)))]⟩,
       ⟨2, 0, [c₁, (((-(4 : K) * (v₃ : K) * c₁ * c₁ + (2 : K) * c₁ * c₁)) / ((3 : K)))]⟩,
       ⟨2, 0, [c₂, ((((2 : K) * c₁ * c₂)) / ((3 : K)))]⟩,
       ⟨2, 0, [(1 : K), (((-(2 : K) * (v₃ : K) * c₁)) / ((3 : K)))]⟩,
       ⟨2, 1, [((((3 : K) * c₁)) / (c₂)), (((-(4 : K) * (v₃ : K) * c₁ * c₁)) / (c₂))]⟩,
       ⟨1, 1, [(3 : K)]⟩,
       ⟨1, 2, [((((9 : K) * c₁)) / ((2 : K) * c₂))]⟩,
       ⟨1, 1, [(((-(4 : K) * c₁ * c₁)) / ((3 : K) * c₂ * c₂))]⟩,
       ⟨2, 0, [(1 : K), (((-(4 : K) * c₁)) / ((3 : K) * c₂))]⟩,
       ⟨2, 0, [(((c₁ * c₁)) / ((3 : K) * c₂ * c₂)), (((-(2 : K) * (v₃ : K) * c₁ * c₁ * c₁)) / ((9 : K) * c₂ * c₂))]⟩,
       ⟨2, 0, [(((-c₁ * c₁ * c₁)) / ((3 : K) * c₂ * c₂ * c₂))]⟩,
       ⟨2, 0, [(((-(2 : K) * c₁ * c₁)) / ((3 : K) * c₂ * c₂)), ((((4 : K) * (v₃ : K) * c₁ * c₁ * c₁)) / ((3 : K) * c₂ * c₂))]⟩,
       ⟨2, 0, [(((c₁ * c₁ * c₁)) / ((3 : K) * c₂ * c₂ * c₂)), ((((4 : K) * c₁ * c₁ * c₁ * c₁)) / ((9 : K) * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨2, 1, [(((-c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂ * c₂)), ((((2 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ + (2 : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / ((3 : K) * c₂ * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨2, 1, [(((-c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂ * c₂)), ((((4 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ - (4 : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / ((3 : K) * c₂ * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨2, 1, [(((-c₁ * c₁ * c₁ * c₁)) / ((2 : K) * c₂ * c₂ * c₂ * c₂)), (((-(2 : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / ((3 : K) * c₂ * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨2, 1, [(((-(5 : K) * c₁ * c₁ * c₁)) / ((2 : K) * c₂ * c₂ * c₂)), ((((17 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₂ + (2 : K) * c₁ * c₁ * c₁ * c₁)) / ((3 : K) * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨2, 1, [(((-(5 : K) * c₁ * c₁ * c₁)) / ((2 : K) * c₂ * c₂ * c₂)), ((((17 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₂ + (2 : K) * c₁ * c₁ * c₁ * c₁)) / ((3 : K) * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨2, 0, [(-(1 : K)), ((((2 : K) * (v₃ : K) * c₁ * c₂ - (6 : K) * c₁)) / ((3 : K) * c₂))]⟩,
       ⟨2, 0, [(((-(1 : K))) / ((2 : K))), (((-(v₃ : K) * c₁ * c₂ - (3 : K) * c₁)) / ((3 : K) * c₂))]⟩,
       ⟨2, 0, [(((-(5 : K) * c₂)) / ((2 : K) * c₁)), ((4 : K) * (v₃ : K) * c₂ - (1 : K))]⟩,
       ⟨2, 0, [(-(1 : K)), (((-(2 : K) * (v₃ : K) * c₁ * c₂ + (6 : K) * c₁)) / ((3 : K) * c₂))]⟩,
       ⟨2, 0, [(-(2 : K)), ((((4 : K) * (v₃ : K) * c₁ * c₂ + (12 : K) * c₁)) / ((3 : K) * c₂))]⟩,
       ⟨2, 0, [(((-(2 : K) * c₁)) / ((5 : K) * c₂)), (((-(16 : K) * (v₃ : K) * c₁ * c₁ * c₂ + (4 : K) * c₁ * c₁)) / ((25 : K) * c₂ * c₂))]⟩,
       ⟨⟨2, 2, [(-(6 : K)), (((-(4 : K) * (v₃ : K) * c₁ * c₂ + (12 : K) * c₁)) / (c₂))]⟩, ⟨2, 2, [((6 : K) * c₁), (((-(4 : K) * (v₃ : K) * c₁ * c₁ * c₂ - (12 : K) * c₁ * c₁)) / (c₂))]⟩, ⟨2, 1, [(((-(3 : K))) / (c₂)), (((-(2 : K) * (v₃ : K) * c₁ * c₂ + (2 : K) * c₁ * c₂ + (6 : K) * c₁)) / (c₂ * c₂))]⟩, ⟨2, 1, [((((3 : K) * c₁)) / (c₂)), (((-(2 : K) * (v₃ : K) * c₁ * c₁ * c₂ - (6 : K) * c₁ * c₁)) / (c₂ * c₂))]⟩⟩,
       ⟨⟨2, 0, [(-(1 : K)), ((((2 : K) * (v₃ : K) * c₁ * c₂ - (6 : K) * c₁)) / ((3 : K) * c₂))]⟩, ⟨2, -1, [(((-(3 : K) * c₂)) / ((10 : K))), (((-(7 : K) * (v₃ : K) * c₁ * c₂ - (5 : K) * c₁ * c₂ - (12 : K) * c₁)) / ((25 : K)))]⟩, ⟨2, 1, [(((-(4 : K) * c₁)) / ((3 : K) * c₂ * c₂))]⟩, ⟨2, 0, [(((-(2 : K) * c₁)) / ((5 : K) * c₂)), (((-(16 : K) * (v₃ : K) * c₁ * c₁ * c₂ + (4 : K) * c₁ * c₁)) / ((25 : K) * c₂ * c₂))]⟩⟩,
       ⟨⟨2, 0, [(((-(1 : K))) / ((2 : K))), (((-(v₃ : K) * c₁ * c₂ - (3 : K) * c₁)) / ((3 : K) * c₂))]⟩, ⟨2, 0, [((c₁) / ((6 : K))), ((((v₃ : K) * c₁ * c₁ * c₂ + (3 : K) * c₁ * c₁)) / ((9 : K) * c₂))]⟩, ⟨2, 0, [(((5 : K)) / ((2 : K) * c₂)), (((-(12 : K) * (v₃ : K) * c₁ * c₂ - (5 : K) * c₁ * c₂ + (3 : K) * c₁)) / ((3 : K) * c₂ * c₂))]⟩, ⟨2, 0, [(((-(5 : K) * c₁)) / ((6 : K) * c₂)), ((((4 : K) * (v₃ : K) * c₁ * c₁ * c₂ - c₁ * c₁)) / ((3 : K) * c₂ * c₂))]⟩⟩⟩ := by
  dsimp (config := { zeta := true, beta := true, iota := true, proj := true }) only [B1StepStgCond]
  try generalize h__d2 : (((3 : K) * c₂ * s * (v₃ : K)) + ((64 : K) * c₂ * (v₃ : K)) - ((12 : K) * s)) = d__2 at *
  try generalize h__d3 : (((3 : K) * c₂ * s * (v₃ : K)) + ((8 : K) * c₂ * (v₃ : K)) - (32 : K)) = d__3 at *
  try generalize h__d4 : (((3 : K) * s) + (8 : K)) = d__4 at *
  try generalize h__d5 : (((3 : K) * s) - (4 : K)) = d__5 at *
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
      by b1_jp, ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (by norm_num : (1 : K) ≠ 0)⟩, by b1_jp,
      by b1_jp, by b1_jp, ⟨by b1_om, by b1_om, by b1_om, by b1_zto, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-2 : K) ≠ 0)) hc1) hc1) (mul_ne_zero (mul_ne_zero ((by norm_num : (3 : K) ≠ 0)) hc2) hc2))⟩, by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (3 : K) ≠ 0)) hc2) hc2) hc2))⟩, by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-1 : K) ≠ 0)) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2) hc2))⟩, by b1_jp,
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
private theorem cHD3_B0_R1_cond {K : Type u} [Field K] [CharZero K]
    (v₁ v₂ v₃ : ℤ) {c₁ c₂ s : K}
    (hc1 : c₁ ≠ 0) (hc2 : c₂ ≠ 0) (hs : s ≠ 0)
    (hv1 : v₁ = 2 * v₃ - 1)
    (hv2 : v₂ = -1)
    (hv3 : v₃ ≤ -1)
    (hv_nz1 : (v₃ : K) ≠ 0)
    (hs_nz1 : (((3 : K) * c₂ * s * (v₃ : K)) + ((64 : K) * c₂ * (v₃ : K)) - ((12 : K) * s)) ≠ 0)
    (hs_nz2 : (((3 : K) * c₂ * s * (v₃ : K)) + ((8 : K) * c₂ * (v₃ : K)) - (32 : K)) ≠ 0)
    (hs_nz3 : (((3 : K) * s) + (8 : K)) ≠ 0)
    (hs_nz4 : (((3 : K) * s) - (4 : K)) ≠ 0) :
    B1StepStgCond ⟨.XE (.TL), .XR, .XE (.TL), .XL, .XL, .XE (.TR), .XL, .XL, .XE (.TL), .XE (.TE 0), .XE (.TL), .XE (.TR), .XE (.TR), .XE (.TE 0), .XE (.TE 0), .XE (.TE 0)⟩ (2 * v₃ - 1) (-1) (v₃) (c₁) c₂
      ⟨(-v₁ - 1), 0, (-v₂), (v₁ - v₂)⟩ ⟨(-v₁ - 1), 0, (-v₂), (v₁ - v₂)⟩ ⟨(-v₃), (v₁ - v₃ + 1), 1, (v₁ + 1)⟩
      ⟨⟨5, 1, [s]⟩, ⟨3, 1, [(((-c₁ * s)) / ((3 : K)))]⟩, ⟨5, 0, [(((2 : K)) / (c₂))]⟩, ⟨3, 0, [(((-(2 : K) * c₁)) / ((3 : K) * c₂))]⟩⟩
      ⟨⟨5, 1, [(1 : K)]⟩, ⟨3, 1, [(((-c₁)) / ((4 : K)))]⟩, ⟨5, 0, [(((3 : K)) / (c₂))]⟩, ⟨3, 0, [(((-(3 : K) * c₁)) / ((4 : K) * c₂))]⟩⟩
      ⟨⟨2, 0, [(((-(1 : K))) / ((2 : K))), (((-(v₃ : K) * c₁ * c₂ - (3 : K) * c₁)) / ((3 : K) * c₂))]⟩, ⟨2, 0, [((c₁) / ((6 : K))), ((((v₃ : K) * c₁ * c₁ * c₂ + (3 : K) * c₁ * c₁)) / ((9 : K) * c₂))]⟩, ⟨2, 0, [(((5 : K)) / ((2 : K) * c₂)), (((-(12 : K) * (v₃ : K) * c₁ * c₂ - (5 : K) * c₁ * c₂ + (3 : K) * c₁)) / ((3 : K) * c₂ * c₂))]⟩, ⟨2, 0, [(((-(5 : K) * c₁)) / ((6 : K) * c₂)), ((((4 : K) * (v₃ : K) * c₁ * c₁ * c₂ - c₁ * c₁)) / ((3 : K) * c₂ * c₂))]⟩⟩
      ⟨(-2 * v₁ + v₂ + v₃ - 1), (-v₁ + v₃ - 1), 1, (v₁ - v₂)⟩ ⟨(-v₂ - v₃ - 1), (v₁ - v₂ - v₃), (-v₂), (v₁ - v₂)⟩ ⟨(-v₃), (v₁ - v₃ + 1), 1, (v₁ + 1)⟩
      ⟨⟨2, 1, [(((-(2 : K) * c₁ * s)) / ((3 : K) * c₂))]⟩,
       ⟨2, 1, [(((-(3 : K) * c₁)) / ((4 : K) * c₂))]⟩,
       ⟨2, 0, [((((5 : K) * c₁)) / ((12 : K) * c₂)), (((-(7 : K) * (v₃ : K) * c₁ * c₁ * c₂ + (18 : K) * c₁ * c₁)) / ((18 : K) * c₂ * c₂))]⟩,
       ⟨2, 2, [s]⟩,
       ⟨2, 0, [(((-(1 : K))) / (c₂)), (((-(4 : K) * (v₃ : K) * c₁ * c₂ + (3 : K) * c₁ * c₂ * s - (12 : K) * c₁)) / ((6 : K) * c₂ * c₂))]⟩,
       ⟨2, 1, [(((-(5 : K) * c₁ * s)) / ((2 : K) * c₂ * c₂)), ((((4 : K) * (v₃ : K) * c₁ * c₁ * c₂ * s - c₁ * c₁ * s)) / (c₂ * c₂ * c₂))]⟩,
       ⟨2, 0, [(((-(5 : K) * c₁)) / ((3 : K) * c₂ * c₂)), ((((48 : K) * (v₃ : K) * c₁ * c₁ * c₂ + (15 : K) * c₁ * c₁ * c₂ * s + (20 : K) * c₁ * c₁ * c₂ - (12 : K) * c₁ * c₁)) / ((18 : K) * c₂ * c₂ * c₂))]⟩,
       ⟨2, 0, [((((5 : K) * c₁ * c₁)) / ((8 : K) * c₂ * c₂)), (((-(4 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₂ + c₁ * c₁ * c₁)) / ((4 : K) * c₂ * c₂ * c₂))]⟩,
       ⟨2, 2, [(((c₁ * s)) / ((3 : K) * c₂)), ((((2 : K) * (v₃ : K) * c₁ * c₁ * c₂ * s + (6 : K) * c₁ * c₁ * s)) / ((9 : K) * c₂ * c₂))]⟩,
       ⟨2, 0, [((((5 : K) * c₁ * c₁ * c₁)) / ((24 : K) * c₂ * c₂ * c₂)), (((-(7 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₂ + (18 : K) * c₁ * c₁ * c₁ * c₁)) / ((36 : K) * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨2, 2, [(((-(5 : K) * c₁ * c₁ * c₁ * s)) / ((24 : K) * c₂ * c₂)), ((((4 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₂ * s - c₁ * c₁ * c₁ * c₁ * s)) / ((12 : K) * c₂ * c₂ * c₂))]⟩,
       ⟨2, 2, [(((-c₁ * c₁ * s)) / ((8 : K) * c₂)), (((-(v₃ : K) * c₁ * c₁ * c₁ * c₂ * s - (3 : K) * c₁ * c₁ * c₁ * s)) / ((12 : K) * c₂ * c₂))]⟩,
       ⟨2, 1, [(((c₁ * c₁)) / ((12 : K) * c₂)), ((((4 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₂ + (3 : K) * c₁ * c₁ * c₁ * c₂ * s + (12 : K) * c₁ * c₁ * c₁)) / ((72 : K) * c₂ * c₂))]⟩,
       ⟨2, 2, [((((5 : K) * c₁ * c₁ * c₁ * s)) / ((24 : K) * c₂ * c₂ * c₂)), (((-(7 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₂ * s + (18 : K) * c₁ * c₁ * c₁ * c₁ * s)) / ((36 : K) * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨2, 2, [(((-c₁ * s)) / ((3 : K)))]⟩,
       ⟨2, 0, [((c₁) / ((3 : K) * c₂)), ((((2 : K) * (v₃ : K) * c₁ * c₁ * c₂ + (6 : K) * c₁ * c₁)) / ((9 : K) * c₂ * c₂))]⟩,
       ⟨2, -1, [(((-(2 : K) * c₂ * c₂)) / ((5 : K) * c₁ * s)), (((-(16 : K) * (v₃ : K) * c₂ * c₂ - (5 : K) * c₂ * c₂ * s + (4 : K) * c₂)) / ((25 : K) * s))]⟩,
       ⟨2, 0, [(((-(3 : K) * c₁)) / ((8 : K)))]⟩,
       ⟨2, 0, [(1 : K), (((-c₁ * s)) / ((2 : K)))]⟩,
       ⟨2, 0, [(1 : K), (((c₁ * s)) / ((2 : K)))]⟩,
       ⟨2, 0, [(1 : K), (((-(3 : K) * c₁ * s - (4 : K) * c₁)) / ((6 : K)))]⟩,
       ⟨2, 0, [c₁, (((-(2 : K) * (v₃ : K) * c₁ * c₁ * s + c₁ * c₁ * s)) / ((2 : K)))]⟩,
       ⟨2, 0, [c₂, (((c₁ * c₂ * s)) / ((2 : K)))]⟩,
       ⟨1, 0, [(1 : K)]⟩,
       ⟨1, 0, [c₁]⟩,
       ⟨1, 0, [c₂]⟩,
       ⟨2, 0, [(1 : K), ((((v₃ : K) * c₁ * s)) / ((2 : K)))]⟩,
       ⟨2, 0, [c₁, (((-(6 : K) * (v₃ : K) * c₁ * c₁ * s - (8 : K) * (v₃ : K) * c₁ * c₁ + (3 : K) * c₁ * c₁ * s + (4 : K) * c₁ * c₁)) / ((6 : K)))]⟩,
       ⟨2, 0, [c₂, ((((3 : K) * c₁ * c₂ * s + (4 : K) * c₁ * c₂)) / ((6 : K)))]⟩,
       ⟨2, 0, [(1 : K), (((-(3 : K) * (v₃ : K) * c₁ * s - (4 : K) * (v₃ : K) * c₁)) / ((6 : K)))]⟩,
       ⟨2, 0, [(((-c₁)) / (c₂)), ((((3 : K) * (v₃ : K) * c₁ * c₁ * c₂ * s - (2 : K) * (v₃ : K) * c₁ * c₁ * c₂ - (6 : K) * c₁ * c₁)) / ((3 : K) * c₂ * c₂))]⟩,
       ⟨2, 0, [(-(1 : K)), (((-(2 : K) * (v₃ : K) * c₁ * c₂ - (6 : K) * c₁)) / ((3 : K) * c₂))]⟩,
       ⟨2, 0, [((c₁) / ((3 : K) * c₂)), ((((4 : K) * (v₃ : K) * c₁ * c₁ * c₂ + (12 : K) * c₁ * c₁)) / ((9 : K) * c₂ * c₂))]⟩,
       ⟨1, 1, [(((-(5 : K) * c₁ * c₁ * s)) / ((2 : K) * c₂ * c₂))]⟩,
       ⟨2, 0, [(1 : K), (((-(5 : K) * c₁ * s)) / ((2 : K) * c₂))]⟩,
       ⟨2, 0, [((((5 : K) * c₁ * c₁)) / ((8 : K) * c₂ * c₂)), (((-(15 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₂ * s - (68 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₂ + (12 : K) * c₁ * c₁ * c₁)) / ((48 : K) * c₂ * c₂ * c₂))]⟩,
       ⟨2, 0, [(((-(25 : K) * c₁ * c₁ * c₁)) / ((24 : K) * c₂ * c₂ * c₂)), ((((20 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₂ - (5 : K) * c₁ * c₁ * c₁ * c₁)) / ((6 : K) * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨2, 0, [(((-(25 : K) * c₁ * c₁)) / ((24 : K) * c₂ * c₂)), ((((60 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₂ * s + (140 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₂ - (15 : K) * c₁ * c₁ * c₁)) / ((36 : K) * c₂ * c₂ * c₂))]⟩,
       ⟨2, 0, [((((25 : K) * c₁ * c₁ * c₁)) / ((24 : K) * c₂ * c₂ * c₂)), (((-(20 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₂ + (5 : K) * c₁ * c₁ * c₁ * c₁)) / ((6 : K) * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨2, 0, [((((25 : K) * c₁ * c₁ * c₁ * c₁)) / ((24 : K) * c₂ * c₂ * c₂ * c₂)), (((-(75 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ * s - (380 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ - (75 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s + (420 : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / ((144 : K) * c₂ * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨2, 0, [((((25 : K) * c₁ * c₁ * c₁ * c₁)) / ((24 : K) * c₂ * c₂ * c₂ * c₂)), (((-(150 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ * s - (380 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ + (75 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s + (420 : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / ((144 : K) * c₂ * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨2, 0, [((((25 : K) * c₁ * c₁ * c₁ * c₁)) / ((36 : K) * c₂ * c₂ * c₂ * c₂)), ((((25 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ * s - (220 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ + (380 : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / ((144 : K) * c₂ * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨2, 0, [((((5 : K) * c₁ * c₁ * c₁)) / ((4 : K) * c₂ * c₂ * c₂)), (((-(330 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₂ * s - (508 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₂ - (75 : K) * c₁ * c₁ * c₁ * c₁ * s + (432 : K) * c₁ * c₁ * c₁ * c₁)) / ((144 : K) * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨2, 0, [((((35 : K) * c₁ * c₁ * c₁)) / ((24 : K) * c₂ * c₂ * c₂)), (((-(330 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₂ * s - (536 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₂ - (75 : K) * c₁ * c₁ * c₁ * c₁ * s + (564 : K) * c₁ * c₁ * c₁ * c₁)) / ((144 : K) * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨2, 0, [(-(1 : K)), ((((v₃ : K) * c₁ * c₂ * s - (2 : K) * c₁ * s)) / ((2 : K) * c₂))]⟩,
       ⟨2, 0, [(((-(2 : K))) / ((3 : K))), (((-(9 : K) * (v₃ : K) * c₁ * c₂ * s - (4 : K) * (v₃ : K) * c₁ * c₂ - (6 : K) * c₁ * s - (12 : K) * c₁)) / ((18 : K) * c₂))]⟩,
       ⟨2, 0, [(((-(7 : K) * c₂)) / ((5 : K) * c₁)), ((((225 : K) * (v₃ : K) * c₂ * s + (4 : K) * (v₃ : K) * c₂ - (30 : K) * s + (24 : K))) / ((150 : K)))]⟩,
       ⟨2, 0, [(-(1 : K)), (((-(v₃ : K) * c₁ * c₂ * s + (2 : K) * c₁ * s)) / ((2 : K) * c₂))]⟩,
       ⟨2, 0, [(((-(3 : K))) / ((2 : K))), ((((9 : K) * (v₃ : K) * c₁ * c₂ * s + (4 : K) * (v₃ : K) * c₁ * c₂ + (6 : K) * c₁ * s + (12 : K) * c₁)) / ((8 : K) * c₂))]⟩,
       ⟨2, 0, [(((-(5 : K) * c₁)) / ((7 : K) * c₂)), (((-(225 : K) * (v₃ : K) * c₁ * c₁ * c₂ * s - (4 : K) * (v₃ : K) * c₁ * c₁ * c₂ + (30 : K) * c₁ * c₁ * s - (24 : K) * c₁ * c₁)) / ((294 : K) * c₂ * c₂))]⟩,
       ⟨⟨2, 2, [(-s), (((-(v₃ : K) * c₁ * c₂ * s * s + (2 : K) * c₁ * s * s)) / ((2 : K) * c₂))]⟩, ⟨1, 2, [(((c₁ * s)) / ((2 : K)))]⟩, ⟨1, 0, [(((1 : K)) / (c₂))]⟩, ⟨2, 0, [(((-c₁)) / ((2 : K) * c₂)), ((((9 : K) * (v₃ : K) * c₁ * c₁ * c₂ * s - (4 : K) * (v₃ : K) * c₁ * c₁ * c₂ + (6 : K) * c₁ * c₁ * s - (12 : K) * c₁ * c₁)) / ((24 : K) * c₂ * c₂))]⟩⟩,
       ⟨⟨2, 0, [(-(1 : K)), ((((v₃ : K) * c₁ * c₂ * s - (2 : K) * c₁ * s)) / ((2 : K) * c₂))]⟩, ⟨2, -1, [(((-(2 : K) * c₂)) / ((7 : K) * s)), (((-(24 : K) * (v₃ : K) * c₁ * c₂ * s - (68 : K) * (v₃ : K) * c₁ * c₂ - (21 : K) * c₁ * c₂ * s - (36 : K) * c₁ * s + (12 : K) * c₁)) / ((147 : K) * s))]⟩, ⟨2, 1, [(((-(5 : K) * c₁ * s)) / ((2 : K) * c₂ * c₂)), ((((4 : K) * (v₃ : K) * c₁ * c₁ * c₂ * s - c₁ * c₁ * s)) / (c₂ * c₂ * c₂))]⟩, ⟨2, 0, [(((-(5 : K) * c₁)) / ((7 : K) * c₂)), (((-(225 : K) * (v₃ : K) * c₁ * c₁ * c₂ * s - (4 : K) * (v₃ : K) * c₁ * c₁ * c₂ + (30 : K) * c₁ * c₁ * s - (24 : K) * c₁ * c₁)) / ((294 : K) * c₂ * c₂))]⟩⟩,
       ⟨⟨1, 0, [(((-(2 : K))) / ((3 : K)))]⟩, ⟨1, 0, [((c₁) / ((4 : K)))]⟩, ⟨1, 0, [(((7 : K)) / ((3 : K) * c₂))]⟩, ⟨1, 0, [(((-(7 : K) * c₁)) / ((8 : K) * c₂))]⟩⟩⟩ := by
  dsimp (config := { zeta := true, beta := true, iota := true, proj := true }) only [B1StepStgCond]
  try generalize h__d2 : (((3 : K) * c₂ * s * (v₃ : K)) + ((64 : K) * c₂ * (v₃ : K)) - ((12 : K) * s)) = d__2 at *
  try generalize h__d3 : (((3 : K) * c₂ * s * (v₃ : K)) + ((8 : K) * c₂ * (v₃ : K)) - (32 : K)) = d__3 at *
  try generalize h__d4 : (((3 : K) * s) + (8 : K)) = d__4 at *
  try generalize h__d5 : (((3 : K) * s) - (4 : K)) = d__5 at *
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
      by b1_jp, ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (by norm_num : (1 : K) ≠ 0)⟩, by b1_jp,
      by b1_jp, by b1_jp, ⟨by b1_om, by b1_om, by b1_om, by b1_zto, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-25 : K) ≠ 0)) hc1) hc1) (mul_ne_zero (mul_ne_zero ((by norm_num : (24 : K) ≠ 0)) hc2) hc2))⟩, by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (25 : K) ≠ 0)) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (24 : K) ≠ 0)) hc2) hc2) hc2))⟩, by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (25 : K) ≠ 0)) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (24 : K) ≠ 0)) hc2) hc2) hc2) hc2))⟩, by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (25 : K) ≠ 0)) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (24 : K) ≠ 0)) hc2) hc2) hc2) hc2))⟩, by b1_jp,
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
private theorem cHD3_B0_R2_cond {K : Type u} [Field K] [CharZero K]
    (v₁ v₂ v₃ : ℤ) {c₁ c₂ s : K}
    (hc1 : c₁ ≠ 0) (hc2 : c₂ ≠ 0) (hs : s ≠ 0)
    (hv1 : v₁ = 2 * v₃ - 1)
    (hv2 : v₂ = -1)
    (hv3 : v₃ ≤ -1)
    (hv_nz1 : (v₃ : K) ≠ 0)
    (hs_nz1 : (((3 : K) * c₂ * s * (v₃ : K)) + ((64 : K) * c₂ * (v₃ : K)) - ((12 : K) * s)) ≠ 0)
    (hs_nz2 : (((3 : K) * c₂ * s * (v₃ : K)) + ((8 : K) * c₂ * (v₃ : K)) - (32 : K)) ≠ 0)
    (hs_nz3 : (((3 : K) * s) + (8 : K)) ≠ 0)
    (hs_nz4 : (((3 : K) * s) - (4 : K)) ≠ 0) :
    B1StepStgCond ⟨.XE (.TL), .XR, .XE (.TL), .XL, .XL, .XE (.TR), .XL, .XL, .XE (.TL), .XE (.TL), .XE (.TL), .XE (.TR), .XE (.TR), .XE (.TE 0), .XE (.TE 0), .XE (.TE 1)⟩ (2 * v₃ - 1) (-1) (v₃) (c₁) c₂
      ⟨(-v₁ - 1), 0, (-v₂), (v₁ - v₂)⟩ ⟨(-v₂ - v₃ - 1), (v₁ - v₂ - v₃), (-v₂), (v₁ - v₂)⟩ ⟨(-v₃), (v₁ - v₃ + 1), (-2 * v₂ - 1), (v₁ - 2 * v₂ - 1)⟩
      ⟨⟨5, 1, [(1 : K)]⟩, ⟨3, 1, [(((-c₁)) / ((2 : K)))]⟩, ⟨5, 0, [(((1 : K)) / (c₂))]⟩, ⟨3, 0, [(((-c₁)) / ((2 : K) * c₂))]⟩⟩
      ⟨⟨2, 0, [(-(1 : K)), ((((v₃ : K) * c₁ * c₂ * s - (2 : K) * c₁ * s)) / ((2 : K) * c₂))]⟩, ⟨2, -1, [(((-(2 : K) * c₂)) / ((7 : K) * s)), (((-(24 : K) * (v₃ : K) * c₁ * c₂ * s - (68 : K) * (v₃ : K) * c₁ * c₂ - (21 : K) * c₁ * c₂ * s - (36 : K) * c₁ * s + (12 : K) * c₁)) / ((147 : K) * s))]⟩, ⟨2, 1, [(((-(5 : K) * c₁ * s)) / ((2 : K) * c₂ * c₂)), ((((4 : K) * (v₃ : K) * c₁ * c₁ * c₂ * s - c₁ * c₁ * s)) / (c₂ * c₂ * c₂))]⟩, ⟨2, 0, [(((-(5 : K) * c₁)) / ((7 : K) * c₂)), (((-(225 : K) * (v₃ : K) * c₁ * c₁ * c₂ * s - (4 : K) * (v₃ : K) * c₁ * c₁ * c₂ + (30 : K) * c₁ * c₁ * s - (24 : K) * c₁ * c₁)) / ((294 : K) * c₂ * c₂))]⟩⟩
      ⟨⟨2, 0, [(-(1 : K)), ((((2 : K) * (v₃ : K) * c₁ * c₂ - (6 : K) * c₁)) / ((3 : K) * c₂))]⟩, ⟨2, -1, [(((-(3 : K) * c₂)) / ((10 : K))), (((-(7 : K) * (v₃ : K) * c₁ * c₂ - (5 : K) * c₁ * c₂ - (12 : K) * c₁)) / ((25 : K)))]⟩, ⟨2, 1, [(((-(4 : K) * c₁)) / ((3 : K) * c₂ * c₂))]⟩, ⟨2, 0, [(((-(2 : K) * c₁)) / ((5 : K) * c₂)), (((-(16 : K) * (v₃ : K) * c₁ * c₁ * c₂ + (4 : K) * c₁ * c₁)) / ((25 : K) * c₂ * c₂))]⟩⟩
      ⟨(-v₁ - 1), (-v₂ - 1), 1, (v₁ - v₂)⟩ ⟨(-v₂ - v₃ - 1), (v₁ - v₂ - v₃), (-3 * v₂ - 2), (v₁ - 3 * v₂ - 2)⟩ ⟨(-v₃), (v₁ - v₃ + 1), 1, (v₁ + 1)⟩
      ⟨⟨2, 1, [(((-c₁)) / ((2 : K) * c₂))]⟩,
       ⟨2, 0, [((((5 : K) * c₁)) / ((7 : K) * c₂)), ((((60 : K) * (v₃ : K) * c₁ * c₁ * c₂ * s + (2 : K) * (v₃ : K) * c₁ * c₁ * c₂ + (90 : K) * c₁ * c₁ * s + (12 : K) * c₁ * c₁)) / ((147 : K) * c₂ * c₂))]⟩,
       ⟨2, 0, [((((2 : K) * c₁)) / ((5 : K) * c₂)), ((((28 : K) * (v₃ : K) * c₁ * c₁ * c₂ + (48 : K) * c₁ * c₁)) / ((75 : K) * c₂ * c₂))]⟩,
       ⟨2, 1, [(-(1 : K)), ((((v₃ : K) * c₁ * c₂ * s - (2 : K) * c₁ * s)) / ((2 : K) * c₂))]⟩,
       ⟨2, 0, [(((-(1 : K))) / (c₂)), ((((8 : K) * (v₃ : K) * c₁ * c₂ + (9 : K) * c₁ * c₂ * s - (24 : K) * c₁)) / ((12 : K) * c₂ * c₂))]⟩,
       ⟨2, 2, [(((c₁ * c₁ * s)) / (c₂ * c₂ * c₂))]⟩,
       ⟨2, 1, [((((2 : K) * c₁ * c₁)) / ((3 : K) * c₂ * c₂ * c₂)), (((-c₁ * c₁ * c₁ * s)) / ((2 : K) * c₂ * c₂ * c₂))]⟩,
       ⟨2, 0, [((((2 : K) * c₁ * c₁)) / ((7 : K) * c₂ * c₂)), ((((45 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₂ * s + (68 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₂ - (6 : K) * c₁ * c₁ * c₁ * s - (12 : K) * c₁ * c₁ * c₁)) / ((147 : K) * c₂ * c₂ * c₂))]⟩,
       ⟨2, 1, [(((-c₁)) / ((2 : K) * c₂)), ((((3 : K) * (v₃ : K) * c₁ * c₁ * c₂ * s + (4 : K) * (v₃ : K) * c₁ * c₁ * c₂ - (6 : K) * c₁ * c₁ * s - (12 : K) * c₁ * c₁)) / ((12 : K) * c₂ * c₂))]⟩,
       ⟨2, 0, [(((c₁ * c₁ * c₁)) / ((7 : K) * c₂ * c₂ * c₂)), ((((45 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₂ * s + (40 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₂ - (6 : K) * c₁ * c₁ * c₁ * c₁ * s + (72 : K) * c₁ * c₁ * c₁ * c₁)) / ((294 : K) * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨2, 1, [(((c₁ * c₁ * c₁)) / ((7 : K) * c₂ * c₂)), ((((12 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₂ * s + (34 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₂ + (18 : K) * c₁ * c₁ * c₁ * c₁ * s - (6 : K) * c₁ * c₁ * c₁ * c₁)) / ((147 : K) * c₂ * c₂ * c₂))]⟩,
       ⟨2, 0, [(((-(3 : K) * c₁)) / ((14 : K))), (((-(6 : K) * (v₃ : K) * c₁ * c₁ * c₂ * s - (10 : K) * (v₃ : K) * c₁ * c₁ * c₂ - (7 : K) * c₁ * c₁ * c₂ - (9 : K) * c₁ * c₁ * s - (18 : K) * c₁ * c₁)) / ((49 : K) * c₂))]⟩,
       ⟨2, -1, [((c₁) / ((7 : K) * s)), ((((48 : K) * (v₃ : K) * c₁ * c₁ * c₂ * s + (80 : K) * (v₃ : K) * c₁ * c₁ * c₂ + (105 : K) * c₁ * c₁ * c₂ * s + (72 : K) * c₁ * c₁ * s + (144 : K) * c₁ * c₁)) / ((588 : K) * c₂ * s))]⟩,
       ⟨2, 1, [(((-c₁ * c₁ * c₁)) / ((7 : K) * c₂ * c₂ * c₂)), (((-(12 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₂ * s - (20 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₂ - (18 : K) * c₁ * c₁ * c₁ * c₁ * s - (36 : K) * c₁ * c₁ * c₁ * c₁)) / ((147 : K) * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨2, 1, [((c₁) / ((2 : K))), (((-(v₃ : K) * c₁ * c₁ * c₂ * s + (2 : K) * c₁ * c₁ * s)) / ((4 : K) * c₂))]⟩,
       ⟨2, 0, [((c₁) / ((2 : K) * c₂)), (((-(v₃ : K) * c₁ * c₁ * c₂ + (3 : K) * c₁ * c₁)) / ((3 : K) * c₂ * c₂))]⟩,
       ⟨2, -2, [(((c₂ * c₂ * c₂)) / (s * c₁ * c₁)), ((((5 : K) * c₂ * c₂ * c₂)) / ((4 : K) * c₁))]⟩,
       ⟨2, -1, [((((3 : K) * c₂)) / ((7 : K))), ((((45 : K) * (v₃ : K) * c₁ * c₂ * s + (68 : K) * (v₃ : K) * c₁ * c₂ + (28 : K) * c₁ * c₂ - (6 : K) * c₁ * s - (12 : K) * c₁)) / ((98 : K)))]⟩,
       ⟨2, 0, [(1 : K), (((-(3 : K) * c₁ * s)) / ((4 : K)))]⟩,
       ⟨2, 0, [(1 : K), ((((5 : K) * c₁ * s)) / ((4 : K)))]⟩,
       ⟨2, 0, [(1 : K), (((-(9 : K) * c₁ * s + (8 : K) * c₁)) / ((12 : K)))]⟩,
       ⟨2, 0, [c₁, (((-(6 : K) * (v₃ : K) * c₁ * c₁ * s + (3 : K) * c₁ * c₁ * s)) / ((4 : K)))]⟩,
       ⟨2, 0, [c₂, ((((3 : K) * c₁ * c₂ * s)) / ((4 : K)))]⟩,
       ⟨1, 0, [(1 : K)]⟩,
       ⟨1, 0, [c₁]⟩,
       ⟨1, 0, [c₂]⟩,
       ⟨2, 0, [(1 : K), ((((5 : K) * (v₃ : K) * c₁ * s)) / ((4 : K)))]⟩,
       ⟨1, 0, [c₁]⟩,
       ⟨2, 0, [c₂, ((((9 : K) * c₁ * c₂ * s - (8 : K) * c₁ * c₂)) / ((12 : K)))]⟩,
       ⟨2, 0, [(1 : K), (((-(9 : K) * (v₃ : K) * c₁ * s + (8 : K) * (v₃ : K) * c₁)) / ((12 : K)))]⟩,
       ⟨2, 0, [(((-c₁)) / (c₂)), ((((9 : K) * (v₃ : K) * c₁ * c₁ * c₂ * s + (4 : K) * (v₃ : K) * c₁ * c₁ * c₂ - (12 : K) * c₁ * c₁)) / ((6 : K) * c₂ * c₂))]⟩,
       ⟨2, 0, [(-(1 : K)), ((((2 : K) * (v₃ : K) * c₁ * c₂ - (6 : K) * c₁)) / ((3 : K) * c₂))]⟩,
       ⟨2, 0, [((c₁) / ((2 : K) * c₂)), (((-(2 : K) * (v₃ : K) * c₁ * c₁ * c₂ + (6 : K) * c₁ * c₁)) / ((3 : K) * c₂ * c₂))]⟩,
       ⟨1, 2, [(((c₁ * c₁ * c₁ * s)) / (c₂ * c₂ * c₂))]⟩,
       ⟨2, 0, [(1 : K)]⟩,
       ⟨2, 0, [((((2 : K) * c₁ * c₁)) / ((7 : K) * c₂ * c₂)), ((((9 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₂ * s + (64 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₂ - (4 : K) * c₁ * c₁ * c₁ * s - (8 : K) * c₁ * c₁ * c₁)) / ((98 : K) * c₂ * c₂ * c₂))]⟩,
       ⟨2, 1, [((((4 : K) * c₁ * c₁ * c₁ * c₁)) / ((21 : K) * c₂ * c₂ * c₂ * c₂)), ((((90 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ * s + (136 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ - (56 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ - (12 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s - (24 : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / ((441 : K) * c₂ * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨2, 0, [((((2 : K) * c₁ * c₁)) / ((7 : K) * c₂ * c₂)), ((((45 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₂ * s + (68 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₂ - (6 : K) * c₁ * c₁ * c₁ * s + (86 : K) * c₁ * c₁ * c₁)) / ((147 : K) * c₂ * c₂ * c₂))]⟩,
       ⟨2, 1, [(((-(4 : K) * c₁ * c₁ * c₁ * c₁)) / ((21 : K) * c₂ * c₂ * c₂ * c₂)), (((-(90 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ * s - (136 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ + (56 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ + (138 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s + (24 : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / ((441 : K) * c₂ * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨2, 1, [(((-(4 : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / ((21 : K) * c₂ * c₂ * c₂ * c₂ * c₂)), (((-(69 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ * s - (80 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ + (56 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ + (75 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s - (144 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / ((441 : K) * c₂ * c₂ * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨2, 1, [(((-(4 : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / ((21 : K) * c₂ * c₂ * c₂ * c₂ * c₂)), ((((36 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ * s - (80 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ + (56 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ + (75 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s - (144 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / ((441 : K) * c₂ * c₂ * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨2, 1, [(((-(4 : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / ((21 : K) * c₂ * c₂ * c₂ * c₂ * c₂)), (((-(285 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ * s - (104 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ + (112 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ + (150 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s - (456 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / ((882 : K) * c₂ * c₂ * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨2, 0, [(((-c₁ * c₁ * c₁)) / ((7 : K) * c₂ * c₂ * c₂)), (((-(111 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₂ * s - (24 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₂ + (12 : K) * c₁ * c₁ * c₁ * c₁ * s - (536 : K) * c₁ * c₁ * c₁ * c₁)) / ((588 : K) * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 1, [((((3 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₂ * s + (8 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₂ - (32 : K) * c₁ * c₁ * c₁ * c₁)) / ((84 : K) * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨2, 0, [(-(1 : K)), ((((5 : K) * (v₃ : K) * c₁ * s)) / ((4 : K)))]⟩,
       ⟨2, 0, [(-(1 : K)), (((-(21 : K) * (v₃ : K) * c₁ * c₂ * s + (8 : K) * (v₃ : K) * c₁ * c₂ - (24 : K) * c₁)) / ((24 : K) * c₂))]⟩,
       ⟨1, 0, [((((3 : K) * (v₃ : K) * c₂ * c₂ * s + (8 : K) * (v₃ : K) * c₂ * c₂ - (32 : K) * c₂)) / ((16 : K) * c₁))]⟩,
       ⟨2, 0, [(-(1 : K)), (((-(5 : K) * (v₃ : K) * c₁ * s)) / ((4 : K)))]⟩,
       ⟨2, 0, [(-(1 : K)), ((((21 : K) * (v₃ : K) * c₁ * c₂ * s - (8 : K) * (v₃ : K) * c₁ * c₂ + (24 : K) * c₁)) / ((24 : K) * c₂))]⟩,
       ⟨1, 0, [((((16 : K) * c₁)) / (c₂ * (((3 : K) * c₂ * s * (v₃ : K)) + ((8 : K) * c₂ * (v₃ : K)) - (32 : K))))]⟩,
       ⟨⟨2, 1, [(1 : K), ((((3 : K) * (v₃ : K) * c₁ * c₂ * s + (4 : K) * c₁ * s)) / ((4 : K) * c₂))]⟩, ⟨1, 1, [(((-c₁)) / ((2 : K)))]⟩, ⟨1, 0, [(((1 : K)) / (c₂))]⟩, ⟨2, 0, [(((-c₁)) / ((2 : K) * c₂)), ((((21 : K) * (v₃ : K) * c₁ * c₁ * c₂ * s + (8 : K) * (v₃ : K) * c₁ * c₁ * c₂ - (24 : K) * c₁ * c₁)) / ((48 : K) * c₂ * c₂))]⟩⟩,
       ⟨⟨1, 0, [(-(1 : K))]⟩, ⟨1, -2, [(((-(16 : K) * c₂ * c₂)) / (c₁ * s * (((3 : K) * c₂ * s * (v₃ : K)) + ((8 : K) * c₂ * (v₃ : K)) - (32 : K))))]⟩, ⟨1, 2, [(((c₁ * c₁ * s)) / (c₂ * c₂ * c₂))]⟩, ⟨1, 0, [((((16 : K) * c₁)) / (c₂ * (((3 : K) * c₂ * s * (v₃ : K)) + ((8 : K) * c₂ * (v₃ : K)) - (32 : K))))]⟩⟩,
       ⟨⟨1, 0, [(-(1 : K))]⟩, ⟨1, -1, [(((-(3 : K) * c₂)) / ((7 : K)))]⟩, ⟨1, 1, [((((3 : K) * (v₃ : K) * c₁ * c₂ * s + (8 : K) * (v₃ : K) * c₁ * c₂ - (32 : K) * c₁)) / ((24 : K) * c₂ * c₂))]⟩, ⟨1, 0, [((((3 : K) * (v₃ : K) * c₁ * c₂ * s + (8 : K) * (v₃ : K) * c₁ * c₂ - (32 : K) * c₁)) / ((56 : K) * c₂))]⟩⟩⟩ := by
  dsimp (config := { zeta := true, beta := true, iota := true, proj := true }) only [B1StepStgCond]
  try generalize h__d2 : (((3 : K) * c₂ * s * (v₃ : K)) + ((64 : K) * c₂ * (v₃ : K)) - ((12 : K) * s)) = d__2 at *
  try generalize h__d3 : (((3 : K) * c₂ * s * (v₃ : K)) + ((8 : K) * c₂ * (v₃ : K)) - (32 : K)) = d__3 at *
  try generalize h__d4 : (((3 : K) * s) + (8 : K)) = d__4 at *
  try generalize h__d5 : (((3 : K) * s) - (4 : K)) = d__5 at *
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
      by b1_jp, ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (by norm_num : (1 : K) ≠ 0)⟩, by b1_jp,
      by b1_jp, by b1_jp, ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (2 : K) ≠ 0)) hc1) hc1) (mul_ne_zero (mul_ne_zero ((by norm_num : (7 : K) ≠ 0)) hc2) hc2))⟩, by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-4 : K) ≠ 0)) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (21 : K) ≠ 0)) hc2) hc2) hc2) hc2))⟩, by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-4 : K) ≠ 0)) hc1) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (21 : K) ≠ 0)) hc2) hc2) hc2) hc2) hc2))⟩, by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-4 : K) ≠ 0)) hc1) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (21 : K) ≠ 0)) hc2) hc2) hc2) hc2) hc2))⟩, by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_zto, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-4 : K) ≠ 0)) hc1) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (21 : K) ≠ 0)) hc2) hc2) hc2) hc2) hc2))⟩, by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_zto, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-1 : K) ≠ 0)) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (7 : K) ≠ 0)) hc2) hc2) hc2))⟩, by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_zto, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hc1) hc1) hc1) hc1) hs_nz2) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (84 : K) ≠ 0)) hc2) hc2) hc2) hc2))⟩, by b1_jp⟩,
     ⟨⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (4 : K) ≠ 0)) hc1) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (21 : K) ≠ 0)) hc2) hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (4 : K) ≠ 0)) hc1) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (21 : K) ≠ 0)) hc2) hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (4 : K) ≠ 0)) hc1) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (21 : K) ≠ 0)) hc2) hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (by norm_num : (-1 : K) ≠ 0), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (by norm_num : (-1 : K) ≠ 0), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (hc2) hs_nz2) (mul_ne_zero ((by norm_num : (16 : K) ≠ 0)) hc1)), by b1_om, by b1_om, by b1_eq⟩,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp⟩⟩

set_option linter.unusedVariables false in
set_option maxHeartbeats 2400000 in
private theorem cHD3_B0_R3_cond {K : Type u} [Field K] [CharZero K]
    (v₁ v₂ v₃ : ℤ) {c₁ c₂ s : K}
    (hc1 : c₁ ≠ 0) (hc2 : c₂ ≠ 0) (hs : s ≠ 0)
    (hv1 : v₁ = 2 * v₃ - 1)
    (hv2 : v₂ = -1)
    (hv3 : v₃ ≤ -1)
    (hv_nz1 : (v₃ : K) ≠ 0)
    (hs_nz1 : (((3 : K) * c₂ * s * (v₃ : K)) + ((64 : K) * c₂ * (v₃ : K)) - ((12 : K) * s)) ≠ 0)
    (hs_nz2 : (((3 : K) * c₂ * s * (v₃ : K)) + ((8 : K) * c₂ * (v₃ : K)) - (32 : K)) ≠ 0)
    (hs_nz3 : (((3 : K) * s) + (8 : K)) ≠ 0)
    (hs_nz4 : (((3 : K) * s) - (4 : K)) ≠ 0) :
    B1StepStgCond ⟨.XE (.TL), .XR, .XE (.TL), .XL, .XL, .XE (.TR), .XL, .XL, .XL, .XE (.TE 1), .XE (.TL), .XE (.TR), .XR, .XL, .XE (.TL), .XL⟩ (2 * v₃ - 1) (-1) (v₃) (c₁) c₂
      ⟨(-v₁ - 1), (-v₂ - 1), 1, (v₁ - v₂)⟩ ⟨(-2 * v₁ + v₂ + v₃ - 1), (-v₁ + v₃ - 1), 1, (v₁ - v₂)⟩ ⟨(-2 * v₁ + v₃ - 2), (-v₁ + v₃ - 1), (-v₁ - v₂ + v₃ - 1), (-v₂ + v₃ - 1)⟩
      ⟨⟨2, 1, [(1 : K), ((((3 : K) * (v₃ : K) * c₁ * c₂ * s + (4 : K) * c₁ * s)) / ((4 : K) * c₂))]⟩, ⟨1, 1, [(((-c₁)) / ((2 : K)))]⟩, ⟨1, 0, [(((1 : K)) / (c₂))]⟩, ⟨2, 0, [(((-c₁)) / ((2 : K) * c₂)), ((((21 : K) * (v₃ : K) * c₁ * c₁ * c₂ * s + (8 : K) * (v₃ : K) * c₁ * c₁ * c₂ - (24 : K) * c₁ * c₁)) / ((48 : K) * c₂ * c₂))]⟩⟩
      ⟨⟨2, 2, [(-s), (((-(v₃ : K) * c₁ * c₂ * s * s + (2 : K) * c₁ * s * s)) / ((2 : K) * c₂))]⟩, ⟨1, 2, [(((c₁ * s)) / ((2 : K)))]⟩, ⟨1, 0, [(((1 : K)) / (c₂))]⟩, ⟨2, 0, [(((-c₁)) / ((2 : K) * c₂)), ((((9 : K) * (v₃ : K) * c₁ * c₁ * c₂ * s - (4 : K) * (v₃ : K) * c₁ * c₁ * c₂ + (6 : K) * c₁ * c₁ * s - (12 : K) * c₁ * c₁)) / ((24 : K) * c₂ * c₂))]⟩⟩
      ⟨⟨2, 2, [(-(6 : K)), (((-(4 : K) * (v₃ : K) * c₁ * c₂ + (12 : K) * c₁)) / (c₂))]⟩, ⟨2, 2, [((6 : K) * c₁), (((-(4 : K) * (v₃ : K) * c₁ * c₁ * c₂ - (12 : K) * c₁ * c₁)) / (c₂))]⟩, ⟨2, 1, [(((-(3 : K))) / (c₂)), (((-(2 : K) * (v₃ : K) * c₁ * c₂ + (2 : K) * c₁ * c₂ + (6 : K) * c₁)) / (c₂ * c₂))]⟩, ⟨2, 1, [((((3 : K) * c₁)) / (c₂)), (((-(2 : K) * (v₃ : K) * c₁ * c₁ * c₂ - (6 : K) * c₁ * c₁)) / (c₂ * c₂))]⟩⟩
      ⟨(-3 * v₁ + v₂ + 2 * v₃ - 2), (-2 * v₁ + v₂ + 2 * v₃ - 1), (-2 * v₁ + 2 * v₃ - 1), (-v₁ + 2 * v₃ - 1)⟩ ⟨(-v₃), (v₁ - v₃ + 1), (-v₁ - v₂ + v₃ - 1), (-v₂ + v₃ - 1)⟩ ⟨(-v₂ - v₃ - 1), (v₁ - v₂ - v₃), (-v₂), (v₁ - v₂)⟩
      ⟨⟨2, 1, [(((-c₁)) / ((2 : K) * c₂)), ((((3 : K) * (v₃ : K) * c₁ * c₁ * c₂ * s + (8 : K) * (v₃ : K) * c₁ * c₁ * c₂ - (24 : K) * c₁ * c₁ * s - (24 : K) * c₁ * c₁)) / ((48 : K) * c₂ * c₂))]⟩,
       ⟨2, 2, [(((c₁ * s)) / ((2 : K) * c₂)), (((-(3 : K) * (v₃ : K) * c₁ * c₁ * c₂ * s * s + (4 : K) * (v₃ : K) * c₁ * c₁ * c₂ * s - (18 : K) * c₁ * c₁ * s * s + (12 : K) * c₁ * c₁ * s)) / ((24 : K) * c₂ * c₂))]⟩,
       ⟨1, 3, [(((-(18 : K) * c₁)) / (c₂))]⟩,
       ⟨1, 3, [(-s)]⟩,
       ⟨1, 2, [(((-(6 : K))) / (c₂))]⟩,
       ⟨1, 2, [((((3 : K) * c₁)) / (c₂ * c₂))]⟩,
       ⟨2, 1, [((((3 : K) * c₁)) / ((2 : K) * c₂ * c₂)), (((-(21 : K) * (v₃ : K) * c₁ * c₁ * c₂ * s + (8 : K) * (v₃ : K) * c₁ * c₁ * c₂ - (40 : K) * c₁ * c₁ * c₂ - (24 : K) * c₁ * c₁)) / ((16 : K) * c₂ * c₂ * c₂))]⟩,
       ⟨2, 1, [(((-(3 : K) * c₁ * c₁)) / ((2 : K) * c₂ * c₂)), ((((9 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₂ * s + (4 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₂ + (6 : K) * c₁ * c₁ * c₁ * s + (12 : K) * c₁ * c₁ * c₁)) / ((8 : K) * c₂ * c₂ * c₂))]⟩,
       ⟨2, 5, [(((-(3 : K) * c₁ * s)) / (c₂)), (((-(9 : K) * (v₃ : K) * c₁ * c₁ * c₂ * s * s - (8 : K) * (v₃ : K) * c₁ * c₁ * c₂ * s + (24 : K) * c₁ * c₁ * s)) / ((8 : K) * c₂ * c₂))]⟩,
       ⟨1, 3, [(((-(9 : K) * c₁ * c₁ * c₁)) / ((2 : K) * c₂ * c₂ * c₂))]⟩,
       ⟨1, 4, [(((-(3 : K) * c₁ * c₁ * c₁ * s)) / ((4 : K) * c₂ * c₂))]⟩,
       ⟨2, 5, [((((3 : K) * c₁ * c₁ * s)) / (c₂)), ((((3 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₂ * s * s - (2 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₂ * s - (3 : K) * c₁ * c₁ * c₁ * s * s - (6 : K) * c₁ * c₁ * c₁ * s)) / ((2 : K) * c₂ * c₂))]⟩,
       ⟨1, 4, [(((-(3 : K) * c₁ * c₁ * s)) / ((2 : K) * c₂))]⟩,
       ⟨1, 6, [((((9 : K) * c₁ * c₁ * c₁ * s)) / ((2 : K) * c₂ * c₂ * c₂))]⟩,
       ⟨1, 3, [(((c₁ * s)) / ((2 : K)))]⟩,
       ⟨1, 2, [((((3 : K) * c₁)) / (c₂))]⟩,
       ⟨1, -2, [(((c₂ * c₂)) / ((3 : K) * c₁))]⟩,
       ⟨2, 0, [(-c₁), (((-(3 : K) * (v₃ : K) * c₁ * c₁ * c₂ * s + (16 : K) * (v₃ : K) * c₁ * c₁ * c₂ + (12 : K) * c₁ * c₁ * s)) / ((24 : K) * c₂))]⟩,
       ⟨1, 0, [(1 : K)]⟩,
       ⟨1, 0, [(1 : K)]⟩,
       ⟨2, 0, [(1 : K), (((-(5 : K) * c₁)) / ((3 : K)))]⟩,
       ⟨1, 0, [c₁]⟩,
       ⟨1, 0, [c₂]⟩,
       ⟨1, 0, [(1 : K)]⟩,
       ⟨1, 0, [c₁]⟩,
       ⟨1, 0, [c₂]⟩,
       ⟨1, 0, [(1 : K)]⟩,
       ⟨2, 0, [c₁, (((-(10 : K) * (v₃ : K) * c₁ * c₁ + (5 : K) * c₁ * c₁)) / ((3 : K)))]⟩,
       ⟨1, 0, [c₂]⟩,
       ⟨1, 0, [(1 : K)]⟩,
       ⟨1, 2, [(((-(6 : K) * c₁)) / (c₂))]⟩,
       ⟨1, 2, [(-(6 : K))]⟩,
       ⟨1, 4, [((((18 : K) * c₁)) / (c₂))]⟩,
       ⟨1, 2, [((((3 : K) * c₁ * c₁)) / (c₂ * c₂))]⟩,
       ⟨1, 0, [(1 : K)]⟩,
       ⟨1, 1, [(((-(3 : K) * c₁ * c₁)) / ((2 : K) * c₂ * c₂))]⟩,
       ⟨1, 2, [(((-(9 : K) * c₁ * c₁ * c₁)) / ((4 : K) * c₂ * c₂ * c₂))]⟩,
       ⟨1, 2, [(((-(3 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₂ * s - (64 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₂ + (12 : K) * c₁ * c₁ * c₁ * s)) / ((16 : K) * c₂ * c₂ * c₂))]⟩,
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
  try generalize h__d2 : (((3 : K) * c₂ * s * (v₃ : K)) + ((64 : K) * c₂ * (v₃ : K)) - ((12 : K) * s)) = d__2 at *
  try generalize h__d3 : (((3 : K) * c₂ * s * (v₃ : K)) + ((8 : K) * c₂ * (v₃ : K)) - (32 : K)) = d__3 at *
  try generalize h__d4 : (((3 : K) * s) + (8 : K)) = d__4 at *
  try generalize h__d5 : (((3 : K) * s) - (4 : K)) = d__5 at *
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
      by b1_jp, by b1_jp, ⟨by b1_om, by b1_om, by b1_om, by b1_zto, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-1 : K) ≠ 0)) hc1) hc1) hc1) hs_nz1) (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (16 : K) ≠ 0)) hc2) hc2) hc2))⟩, by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (9 : K) ≠ 0)) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (4 : K) ≠ 0)) hc2) hc2) hc2))⟩, by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (27 : K) ≠ 0)) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (2 : K) ≠ 0)) hc2) hc2) hc2) hc2))⟩, by b1_jp,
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
theorem classB1_cHD3_B0_norm {K : Type u} [Field K] [CharZero K]
    {F₀ F₁ F₂ F₃ : RatFunc K} {v₁ v₂ v₃ : ℤ} {c₁ c₂ : K}
    (hc1 : c₁ ≠ 0) (hc2 : c₂ ≠ 0)
    (hF₀ : HasOrdVal F₀ 0 1) (hF₁ : HasOrdVal F₁ v₁ c₁)
    (hF₂ : HasOrdVal F₂ v₂ c₂) (hF₃ : HasOrdVal F₃ v₃ 1)
    (hv1 : v₁ = 2 * v₃ - 1) (hv2 : v₂ = -1) (hv3 : v₃ ≤ -1) :
    B1NormGoal F₀ F₁ F₂ F₃ := by
  rw [hv1] at hF₁
  rw [hv2] at hF₂
  have hv_nz1 : (v₃ : K) ≠ 0 := by
    have heq : (v₃ : K) = ((v₃ : ℤ) : K) := rfl
    rw [heq]; exact Int.cast_ne_zero.mpr (by omega)
  let sP0 : Polynomial K := polyOfList [((64 : K) * c₂ * (v₃ : K)), (((3 : K) * c₂ * (v₃ : K)) - (12 : K))]
  let sP1 : Polynomial K := polyOfList [(((8 : K) * c₂ * (v₃ : K)) - (32 : K)), ((3 : K) * c₂ * (v₃ : K))]
  let sP2 : Polynomial K := polyOfList [(8 : K), (3 : K)]
  let sP3 : Polynomial K := polyOfList [(-4 : K), (3 : K)]
  obtain ⟨s, hs, hs_all⟩ := exists_ne_zero_eval_ne_zero [sP0, sP1, sP2, sP3] (by
    intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl
    · exact poly_ne_zero_of_coeff 0 (by rw [polyOfList_coeff]; dsimp [listCoeff, List.getD]; exact (by have h_fac : ((64 : K) * c₂ * (v₃ : K)) = (64 : K) * c₂ * (v₃ : K) := (by ring); rw [h_fac]; exact mul_ne_zero (mul_ne_zero ((by norm_num : (64 : K) ≠ 0)) hc2) hv_nz1 : ((64 : K) * c₂ * (v₃ : K)) ≠ 0))
    · exact poly_ne_zero_of_coeff 1 (by rw [polyOfList_coeff]; dsimp [listCoeff, List.getD]; exact (by have h_fac : ((3 : K) * c₂ * (v₃ : K)) = (3 : K) * c₂ * (v₃ : K) := (by ring); rw [h_fac]; exact mul_ne_zero (mul_ne_zero ((by norm_num : (3 : K) ≠ 0)) hc2) hv_nz1 : ((3 : K) * c₂ * (v₃ : K)) ≠ 0))
    · exact poly_ne_zero_of_coeff 0 (by rw [polyOfList_coeff]; dsimp [listCoeff, List.getD]; exact (by norm_num : (8 : K) ≠ 0))
    · exact poly_ne_zero_of_coeff 0 (by rw [polyOfList_coeff]; dsimp [listCoeff, List.getD]; exact (by norm_num : (-4 : K) ≠ 0))
  )
  have hs_nz1 : (((3 : K) * c₂ * s * (v₃ : K)) + ((64 : K) * c₂ * (v₃ : K)) - ((12 : K) * s)) ≠ 0 := by
    have hev := hs_all sP0 (by simp)
    convert hev using 1; simp only [sP0, polyOfList, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_zero]; ring
  have hs_nz2 : (((3 : K) * c₂ * s * (v₃ : K)) + ((8 : K) * c₂ * (v₃ : K)) - (32 : K)) ≠ 0 := by
    have hev := hs_all sP1 (by simp)
    convert hev using 1; simp only [sP1, polyOfList, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_zero]; ring
  have hs_nz3 : (((3 : K) * s) + (8 : K)) ≠ 0 := by
    have hev := hs_all sP2 (by simp)
    convert hev using 1; simp only [sP2, polyOfList, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_zero]; ring
  have hs_nz4 : (((3 : K) * s) - (4 : K)) ≠ 0 := by
    have hev := hs_all sP3 (by simp)
    convert hev using 1; simp only [sP3, polyOfList, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_zero]; ring
  have hcM0 := cHD3_B0_M0_cond v₁ v₂ v₃ hc1 hc2 hs hv1 hv2 hv3 hv_nz1 hs_nz1 hs_nz2 hs_nz3 hs_nz4
  have hM0 := mkB1CurveBlockD_xtK hF₀ hF₁ hF₂ hF₃ 5 (by b1_om) (-v₂) (-v₁ - 1) 1 (by b1_om) 0 1
    (C_k := (((1 : K)) / (c₂))) (A_k := (1 : K)) (div_ne_zero ((by norm_num : (1 : K) ≠ 0)) (hc2)) (by norm_num : (1 : K) ≠ 0) (.XE (.TE 0)) (.XL) hcM0.1 hcM0.2.1
    (v₁ - v₂) 0 _ _ (by b1_om) (by b1_om) hcM0.2.2.1 hcM0.2.2.2
  have hcM1 := cHD3_B0_M1_cond v₁ v₂ v₃ hc1 hc2 hs hv1 hv2 hv3 hv_nz1 hs_nz1 hs_nz2 hs_nz3 hs_nz4
  have hM1 := mkB1CurveBlockD_xtK hF₀ hF₁ hF₂ hF₃ 5 (by b1_om) (-v₂) (-v₁ - 1) 1 (by b1_om) 0 1
    (C_k := (((2 : K)) / (c₂))) (A_k := s) (div_ne_zero ((by norm_num : (2 : K) ≠ 0)) (hc2)) hs (.XE (.TE 0)) (.XL) hcM1.1 hcM1.2.1
    (v₁ - v₂) 0 _ _ (by b1_om) (by b1_om) hcM1.2.2.1 hcM1.2.2.2
  have hcM2 := cHD3_B0_M2_cond v₁ v₂ v₃ hc1 hc2 hs hv1 hv2 hv3 hv_nz1 hs_nz1 hs_nz2 hs_nz3 hs_nz4
  have hM2 := mkB1CurveBlockD_xtK hF₀ hF₁ hF₂ hF₃ 5 (by b1_om) (-v₂) (-v₁ - 1) 1 (by b1_om) 0 1
    (C_k := (((1 : K)) / (c₂))) (A_k := (2 : K)) (div_ne_zero ((by norm_num : (1 : K) ≠ 0)) (hc2)) (by norm_num : (2 : K) ≠ 0) (.XE (.TE 0)) (.XL) hcM2.1 hcM2.2.1
    (v₁ - v₂) 0 _ _ (by b1_om) (by b1_om) hcM2.2.2.1 hcM2.2.2.2
  have hcM3 := cHD3_B0_M3_cond v₁ v₂ v₃ hc1 hc2 hs hv1 hv2 hv3 hv_nz1 hs_nz1 hs_nz2 hs_nz3 hs_nz4
  have hM3 := mkB1CurveBlockD_xtK hF₀ hF₁ hF₂ hF₃ 5 (by b1_om) (-v₂) (-v₁ - 1) 1 (by b1_om) 0 1
    (C_k := (((3 : K)) / (c₂))) (A_k := (1 : K)) (div_ne_zero ((by norm_num : (3 : K) ≠ 0)) (hc2)) (by norm_num : (1 : K) ≠ 0) (.XE (.TE 0)) (.XL) hcM3.1 hcM3.2.1
    (v₁ - v₂) 0 _ _ (by b1_om) (by b1_om) hcM3.2.2.1 hcM3.2.2.2
  have hcM4 := cHD3_B0_M4_cond v₁ v₂ v₃ hc1 hc2 hs hv1 hv2 hv3 hv_nz1 hs_nz1 hs_nz2 hs_nz3 hs_nz4
  have hM4 := mkB1CurveBlockD_xtK hF₀ hF₁ hF₂ hF₃ 5 (by b1_om) (-v₂) (-v₁ - 1) 1 (by b1_om) 0 1
    (C_k := (((1 : K)) / (c₂))) (A_k := (3 : K)) (div_ne_zero ((by norm_num : (1 : K) ≠ 0)) (hc2)) (by norm_num : (3 : K) ≠ 0) (.XE (.TE 0)) (.XL) hcM4.1 hcM4.2.1
    (v₁ - v₂) 0 _ _ (by b1_om) (by b1_om) hcM4.2.2.1 hcM4.2.2.2
  have hcM5 := cHD3_B0_M5_cond v₁ v₂ v₃ hc1 hc2 hs hv1 hv2 hv3 hv_nz1 hs_nz1 hs_nz2 hs_nz3 hs_nz4
  have hM5 := mkB1CurveBlockD_xtK hF₀ hF₁ hF₂ hF₃ 5 (by b1_om) (-v₂) (-v₁ - 1) 1 (by b1_om) 0 1
    (C_k := (((2 : K)) / (c₂))) (A_k := (3 : K)) (div_ne_zero ((by norm_num : (2 : K) ≠ 0)) (hc2)) (by norm_num : (3 : K) ≠ 0) (.XE (.TE 0)) (.XL) hcM5.1 hcM5.2.1
    (v₁ - v₂) 0 _ _ (by b1_om) (by b1_om) hcM5.2.2.1 hcM5.2.2.2
  have hL0 := b1_step_ord_xt_staged hF₀ hF₁ hF₂ hF₃ hM0.2.2 hM1.2.2 hM2.2.2 _ _ _ _ _ (cHD3_B0_L0_cond v₁ v₂ v₃ hc1 hc2 hs hv1 hv2 hv3 hv_nz1 hs_nz1 hs_nz2 hs_nz3 hs_nz4)
  have hL1 := b1_step_ord_xt_staged hF₀ hF₁ hF₂ hF₃ hL0.2.1 hM3.2.2 hM4.2.2 _ _ _ _ _ (cHD3_B0_L1_cond v₁ v₂ v₃ hc1 hc2 hs hv1 hv2 hv3 hv_nz1 hs_nz1 hs_nz2 hs_nz3 hs_nz4)
  have hL2 := b1_step_ord_xt_staged hF₀ hF₁ hF₂ hF₃ hL0.2.2.1 hL1.2.2.1 hM5.2.2 _ _ _ _ _ (cHD3_B0_L2_cond v₁ v₂ v₃ hc1 hc2 hs hv1 hv2 hv3 hv_nz1 hs_nz1 hs_nz2 hs_nz3 hs_nz4)
  have hL3 := b1_step_ord_xt_staged hF₀ hF₁ hF₂ hF₃ hL0.2.2.2 hL1.2.2.2 hL2.2.2.2 _ _ _ _ _ (cHD3_B0_L3_cond v₁ v₂ v₃ hc1 hc2 hs hv1 hv2 hv3 hv_nz1 hs_nz1 hs_nz2 hs_nz3 hs_nz4)
  have hR0 := b1_step_ord_xt_staged hF₀ hF₁ hF₂ hF₃ hM2.2.2 hM4.2.2 hM5.2.2 _ _ _ _ _ (cHD3_B0_R0_cond v₁ v₂ v₃ hc1 hc2 hs hv1 hv2 hv3 hv_nz1 hs_nz1 hs_nz2 hs_nz3 hs_nz4)
  have hR1 := b1_step_ord_xt_staged hF₀ hF₁ hF₂ hF₃ hM1.2.2 hM3.2.2 hR0.2.2.2 _ _ _ _ _ (cHD3_B0_R1_cond v₁ v₂ v₃ hc1 hc2 hs hv1 hv2 hv3 hv_nz1 hs_nz1 hs_nz2 hs_nz3 hs_nz4)
  have hR2 := b1_step_ord_xt_staged hF₀ hF₁ hF₂ hF₃ hM0.2.2 hR1.2.2.1 hR0.2.2.1 _ _ _ _ _ (cHD3_B0_R2_cond v₁ v₂ v₃ hc1 hc2 hs hv1 hv2 hv3 hv_nz1 hs_nz1 hs_nz2 hs_nz3 hs_nz4)
  have hR3 := b1_step_ord_xt_staged hF₀ hF₁ hF₂ hF₃ hR2.2.1 hR1.2.1 hR0.2.1 _ _ _ _ _ (cHD3_B0_R3_cond v₁ v₂ v₃ hc1 hc2 hs hv1 hv2 hv3 hv_nz1 hs_nz1 hs_nz2 hs_nz3 hs_nz4)
  refine finish_xt_chamber ⟨hM0.1, hM0.2.1⟩ ⟨hM1.1, hM1.2.1⟩ ⟨hM2.1, hM2.2.1⟩
    ⟨hM3.1, hM3.2.1⟩ ⟨hM4.1, hM4.2.1⟩ ⟨hM5.1, hM5.2.1⟩
    hL0.1 hL1.1 hL2.1 hL3.1 hR0.1 hR1.1 hR2.1 hR3.1 2 1 0 ?_
  simp only [leftPath, rightPath, step₁₂₃, step₁₂₄, step₁₃₄, step₂₃₄, onTriple, readTriple,
    Function.update_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Fin.isValue, Fin.reduceEq, ↓reduceIte]
  exact pgl2_of_ord_neK hL3.2.1 hR3.2.2.2 1 0 (by dsimp; omega)

end IntegrableSystems.Simplex.ThreeFold.ClassB1GenDH6b
