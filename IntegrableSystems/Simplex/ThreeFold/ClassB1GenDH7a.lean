module

public import IntegrableSystems.Simplex.ThreeFold.ClassB1Staged

@[expose] public section

namespace IntegrableSystems.Simplex.ThreeFold.ClassB1GenDH7a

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
private theorem cHD3_Bm_lt1_M0_cond {K : Type u} [Field K] [CharZero K]
    (v₁ v₂ v₃ : ℤ) {c₁ c₂ s : K}
    (hc1 : c₁ ≠ 0) (hc2 : c₂ ≠ 0) (hs : s ≠ 0)
    (hv1 : v₁ = 2 * v₃ - 1)
    (hv2 : v₂ ≤ -2)
    (hv3 : v₃ ≤ -1)
    (hcmp : v₂ - v₃ + 1 < 0)
    (hv_nz1 : (v₃ : K) ≠ 0)
    (hs_nz1 : (((3 : K) * s) + (8 : K)) ≠ 0)
    (hs_nz2 : (((3 : K) * s * (v₂ : K)) - ((3 : K) * s * (v₃ : K)) + ((3 : K) * s) - ((64 : K) * (v₃ : K))) ≠ 0)
    (hs_nz3 : (((5 : K) * s) - (4 : K)) ≠ 0)
    (hs_nz4 : (((9 : K) * s * (v₂ : K)) - ((3 : K) * s * (v₃ : K)) + ((9 : K) * s) - ((8 : K) * (v₃ : K))) ≠ 0) :
    XTCondQ (.XE (.TE 0)) 0 ((v₂) * 1 + (-v₂)) ⟨5, 0, [1]⟩ ⟨5, 0, [c₂ * ((((1 : K)) / (c₂)))]⟩ ∧
    XTCondQ (.XL) (match (.XE (.TE 0) : XTMode) with | .XL => 0 | .XR => (v₂) * 1 + (-v₂) | .XE _ => 0) ((v₃) * 1 + (-v₁ - 1))
      (xtAddJ (.XE (.TE 0)) ⟨5, 0, [1]⟩ ⟨5, 0, [c₂ * ((((1 : K)) / (c₂)))]⟩) ⟨5, 1, [(1 : K)]⟩ ∧
    JPDivOK ⟨5, 0, [-((c₁) * ((((1 : K)) / (c₂))))]⟩ (xtAddJ (.XL) (xtAddJ (.XE (.TE 0)) ⟨5, 0, [1]⟩ ⟨5, 0, [c₂ * ((((1 : K)) / (c₂)))]⟩) ⟨5, 1, [(1 : K)]⟩) ⟨5, 0, [(((-c₁)) / ((2 : K) * c₂))]⟩ ∧
    JPDivOK (jpMul ⟨5, 1, [(1 : K)]⟩ ⟨5, 0, [(((-c₁)) / ((2 : K) * c₂))]⟩) ⟨5, 0, [(((1 : K)) / (c₂))]⟩ ⟨5, 1, [(((-c₁)) / ((2 : K)))]⟩ := by
  try generalize h__d3 : (((3 : K) * s * (v₂ : K)) - ((3 : K) * s * (v₃ : K)) + ((3 : K) * s) - ((64 : K) * (v₃ : K))) = d__3 at *
  try generalize h__d5 : (((9 : K) * s * (v₂ : K)) - ((3 : K) * s * (v₃ : K)) + ((9 : K) * s) - ((8 : K) * (v₃ : K))) = d__5 at *
  try generalize h__d2 : (((3 : K) * s) + (8 : K)) = d__2 at *
  try generalize h__d4 : (((5 : K) * s) - (4 : K)) = d__4 at *
  refine ⟨⟨by b1_om, by b1_om, by b1_om, by b1_zto, by b1_nz_goal (by norm_num : (2 : K) ≠ 0)⟩, (by b1_om),
    ⟨by b1_om, by b1_nz_goal (by norm_num : (2 : K) ≠ 0), by b1_om, by b1_om, by b1_eq⟩,
    ⟨by b1_om, by b1_nz_goal (div_ne_zero ((by norm_num : (1 : K) ≠ 0)) (hc2)), by b1_om, by b1_om, by b1_eq⟩⟩

set_option linter.unusedVariables false in
private theorem cHD3_Bm_lt1_M1_cond {K : Type u} [Field K] [CharZero K]
    (v₁ v₂ v₃ : ℤ) {c₁ c₂ s : K}
    (hc1 : c₁ ≠ 0) (hc2 : c₂ ≠ 0) (hs : s ≠ 0)
    (hv1 : v₁ = 2 * v₃ - 1)
    (hv2 : v₂ ≤ -2)
    (hv3 : v₃ ≤ -1)
    (hcmp : v₂ - v₃ + 1 < 0)
    (hv_nz1 : (v₃ : K) ≠ 0)
    (hs_nz1 : (((3 : K) * s) + (8 : K)) ≠ 0)
    (hs_nz2 : (((3 : K) * s * (v₂ : K)) - ((3 : K) * s * (v₃ : K)) + ((3 : K) * s) - ((64 : K) * (v₃ : K))) ≠ 0)
    (hs_nz3 : (((5 : K) * s) - (4 : K)) ≠ 0)
    (hs_nz4 : (((9 : K) * s * (v₂ : K)) - ((3 : K) * s * (v₃ : K)) + ((9 : K) * s) - ((8 : K) * (v₃ : K))) ≠ 0) :
    XTCondQ (.XE (.TE 0)) 0 ((v₂) * 1 + (-v₂)) ⟨5, 0, [1]⟩ ⟨5, 0, [c₂ * ((((2 : K)) / (c₂)))]⟩ ∧
    XTCondQ (.XL) (match (.XE (.TE 0) : XTMode) with | .XL => 0 | .XR => (v₂) * 1 + (-v₂) | .XE _ => 0) ((v₃) * 1 + (-v₁ - 1))
      (xtAddJ (.XE (.TE 0)) ⟨5, 0, [1]⟩ ⟨5, 0, [c₂ * ((((2 : K)) / (c₂)))]⟩) ⟨5, 1, [s]⟩ ∧
    JPDivOK ⟨5, 0, [-((c₁) * ((((2 : K)) / (c₂))))]⟩ (xtAddJ (.XL) (xtAddJ (.XE (.TE 0)) ⟨5, 0, [1]⟩ ⟨5, 0, [c₂ * ((((2 : K)) / (c₂)))]⟩) ⟨5, 1, [s]⟩) ⟨5, 0, [(((-(2 : K) * c₁)) / ((3 : K) * c₂))]⟩ ∧
    JPDivOK (jpMul ⟨5, 1, [s]⟩ ⟨5, 0, [(((-(2 : K) * c₁)) / ((3 : K) * c₂))]⟩) ⟨5, 0, [(((2 : K)) / (c₂))]⟩ ⟨5, 1, [(((-c₁ * s)) / ((3 : K)))]⟩ := by
  try generalize h__d3 : (((3 : K) * s * (v₂ : K)) - ((3 : K) * s * (v₃ : K)) + ((3 : K) * s) - ((64 : K) * (v₃ : K))) = d__3 at *
  try generalize h__d5 : (((9 : K) * s * (v₂ : K)) - ((3 : K) * s * (v₃ : K)) + ((9 : K) * s) - ((8 : K) * (v₃ : K))) = d__5 at *
  try generalize h__d2 : (((3 : K) * s) + (8 : K)) = d__2 at *
  try generalize h__d4 : (((5 : K) * s) - (4 : K)) = d__4 at *
  refine ⟨⟨by b1_om, by b1_om, by b1_om, by b1_zto, by b1_nz_goal (by norm_num : (3 : K) ≠ 0)⟩, (by b1_om),
    ⟨by b1_om, by b1_nz_goal (by norm_num : (3 : K) ≠ 0), by b1_om, by b1_om, by b1_eq⟩,
    ⟨by b1_om, by b1_nz_goal (div_ne_zero ((by norm_num : (2 : K) ≠ 0)) (hc2)), by b1_om, by b1_om, by b1_eq⟩⟩

set_option linter.unusedVariables false in
private theorem cHD3_Bm_lt1_M2_cond {K : Type u} [Field K] [CharZero K]
    (v₁ v₂ v₃ : ℤ) {c₁ c₂ s : K}
    (hc1 : c₁ ≠ 0) (hc2 : c₂ ≠ 0) (hs : s ≠ 0)
    (hv1 : v₁ = 2 * v₃ - 1)
    (hv2 : v₂ ≤ -2)
    (hv3 : v₃ ≤ -1)
    (hcmp : v₂ - v₃ + 1 < 0)
    (hv_nz1 : (v₃ : K) ≠ 0)
    (hs_nz1 : (((3 : K) * s) + (8 : K)) ≠ 0)
    (hs_nz2 : (((3 : K) * s * (v₂ : K)) - ((3 : K) * s * (v₃ : K)) + ((3 : K) * s) - ((64 : K) * (v₃ : K))) ≠ 0)
    (hs_nz3 : (((5 : K) * s) - (4 : K)) ≠ 0)
    (hs_nz4 : (((9 : K) * s * (v₂ : K)) - ((3 : K) * s * (v₃ : K)) + ((9 : K) * s) - ((8 : K) * (v₃ : K))) ≠ 0) :
    XTCondQ (.XE (.TE 0)) 0 ((v₂) * 1 + (-v₂)) ⟨5, 0, [1]⟩ ⟨5, 0, [c₂ * ((((1 : K)) / (c₂)))]⟩ ∧
    XTCondQ (.XL) (match (.XE (.TE 0) : XTMode) with | .XL => 0 | .XR => (v₂) * 1 + (-v₂) | .XE _ => 0) ((v₃) * 1 + (-v₁ - 1))
      (xtAddJ (.XE (.TE 0)) ⟨5, 0, [1]⟩ ⟨5, 0, [c₂ * ((((1 : K)) / (c₂)))]⟩) ⟨5, 1, [(2 : K)]⟩ ∧
    JPDivOK ⟨5, 0, [-((c₁) * ((((1 : K)) / (c₂))))]⟩ (xtAddJ (.XL) (xtAddJ (.XE (.TE 0)) ⟨5, 0, [1]⟩ ⟨5, 0, [c₂ * ((((1 : K)) / (c₂)))]⟩) ⟨5, 1, [(2 : K)]⟩) ⟨5, 0, [(((-c₁)) / ((2 : K) * c₂))]⟩ ∧
    JPDivOK (jpMul ⟨5, 1, [(2 : K)]⟩ ⟨5, 0, [(((-c₁)) / ((2 : K) * c₂))]⟩) ⟨5, 0, [(((1 : K)) / (c₂))]⟩ ⟨5, 1, [(-c₁)]⟩ := by
  try generalize h__d3 : (((3 : K) * s * (v₂ : K)) - ((3 : K) * s * (v₃ : K)) + ((3 : K) * s) - ((64 : K) * (v₃ : K))) = d__3 at *
  try generalize h__d5 : (((9 : K) * s * (v₂ : K)) - ((3 : K) * s * (v₃ : K)) + ((9 : K) * s) - ((8 : K) * (v₃ : K))) = d__5 at *
  try generalize h__d2 : (((3 : K) * s) + (8 : K)) = d__2 at *
  try generalize h__d4 : (((5 : K) * s) - (4 : K)) = d__4 at *
  refine ⟨⟨by b1_om, by b1_om, by b1_om, by b1_zto, by b1_nz_goal (by norm_num : (2 : K) ≠ 0)⟩, (by b1_om),
    ⟨by b1_om, by b1_nz_goal (by norm_num : (2 : K) ≠ 0), by b1_om, by b1_om, by b1_eq⟩,
    ⟨by b1_om, by b1_nz_goal (div_ne_zero ((by norm_num : (1 : K) ≠ 0)) (hc2)), by b1_om, by b1_om, by b1_eq⟩⟩

set_option linter.unusedVariables false in
private theorem cHD3_Bm_lt1_M3_cond {K : Type u} [Field K] [CharZero K]
    (v₁ v₂ v₃ : ℤ) {c₁ c₂ s : K}
    (hc1 : c₁ ≠ 0) (hc2 : c₂ ≠ 0) (hs : s ≠ 0)
    (hv1 : v₁ = 2 * v₃ - 1)
    (hv2 : v₂ ≤ -2)
    (hv3 : v₃ ≤ -1)
    (hcmp : v₂ - v₃ + 1 < 0)
    (hv_nz1 : (v₃ : K) ≠ 0)
    (hs_nz1 : (((3 : K) * s) + (8 : K)) ≠ 0)
    (hs_nz2 : (((3 : K) * s * (v₂ : K)) - ((3 : K) * s * (v₃ : K)) + ((3 : K) * s) - ((64 : K) * (v₃ : K))) ≠ 0)
    (hs_nz3 : (((5 : K) * s) - (4 : K)) ≠ 0)
    (hs_nz4 : (((9 : K) * s * (v₂ : K)) - ((3 : K) * s * (v₃ : K)) + ((9 : K) * s) - ((8 : K) * (v₃ : K))) ≠ 0) :
    XTCondQ (.XE (.TE 0)) 0 ((v₂) * 1 + (-v₂)) ⟨5, 0, [1]⟩ ⟨5, 0, [c₂ * ((((3 : K)) / (c₂)))]⟩ ∧
    XTCondQ (.XL) (match (.XE (.TE 0) : XTMode) with | .XL => 0 | .XR => (v₂) * 1 + (-v₂) | .XE _ => 0) ((v₃) * 1 + (-v₁ - 1))
      (xtAddJ (.XE (.TE 0)) ⟨5, 0, [1]⟩ ⟨5, 0, [c₂ * ((((3 : K)) / (c₂)))]⟩) ⟨5, 1, [(1 : K)]⟩ ∧
    JPDivOK ⟨5, 0, [-((c₁) * ((((3 : K)) / (c₂))))]⟩ (xtAddJ (.XL) (xtAddJ (.XE (.TE 0)) ⟨5, 0, [1]⟩ ⟨5, 0, [c₂ * ((((3 : K)) / (c₂)))]⟩) ⟨5, 1, [(1 : K)]⟩) ⟨5, 0, [(((-(3 : K) * c₁)) / ((4 : K) * c₂))]⟩ ∧
    JPDivOK (jpMul ⟨5, 1, [(1 : K)]⟩ ⟨5, 0, [(((-(3 : K) * c₁)) / ((4 : K) * c₂))]⟩) ⟨5, 0, [(((3 : K)) / (c₂))]⟩ ⟨5, 1, [(((-c₁)) / ((4 : K)))]⟩ := by
  try generalize h__d3 : (((3 : K) * s * (v₂ : K)) - ((3 : K) * s * (v₃ : K)) + ((3 : K) * s) - ((64 : K) * (v₃ : K))) = d__3 at *
  try generalize h__d5 : (((9 : K) * s * (v₂ : K)) - ((3 : K) * s * (v₃ : K)) + ((9 : K) * s) - ((8 : K) * (v₃ : K))) = d__5 at *
  try generalize h__d2 : (((3 : K) * s) + (8 : K)) = d__2 at *
  try generalize h__d4 : (((5 : K) * s) - (4 : K)) = d__4 at *
  refine ⟨⟨by b1_om, by b1_om, by b1_om, by b1_zto, by b1_nz_goal (by norm_num : (4 : K) ≠ 0)⟩, (by b1_om),
    ⟨by b1_om, by b1_nz_goal (by norm_num : (4 : K) ≠ 0), by b1_om, by b1_om, by b1_eq⟩,
    ⟨by b1_om, by b1_nz_goal (div_ne_zero ((by norm_num : (3 : K) ≠ 0)) (hc2)), by b1_om, by b1_om, by b1_eq⟩⟩

set_option linter.unusedVariables false in
private theorem cHD3_Bm_lt1_M4_cond {K : Type u} [Field K] [CharZero K]
    (v₁ v₂ v₃ : ℤ) {c₁ c₂ s : K}
    (hc1 : c₁ ≠ 0) (hc2 : c₂ ≠ 0) (hs : s ≠ 0)
    (hv1 : v₁ = 2 * v₃ - 1)
    (hv2 : v₂ ≤ -2)
    (hv3 : v₃ ≤ -1)
    (hcmp : v₂ - v₃ + 1 < 0)
    (hv_nz1 : (v₃ : K) ≠ 0)
    (hs_nz1 : (((3 : K) * s) + (8 : K)) ≠ 0)
    (hs_nz2 : (((3 : K) * s * (v₂ : K)) - ((3 : K) * s * (v₃ : K)) + ((3 : K) * s) - ((64 : K) * (v₃ : K))) ≠ 0)
    (hs_nz3 : (((5 : K) * s) - (4 : K)) ≠ 0)
    (hs_nz4 : (((9 : K) * s * (v₂ : K)) - ((3 : K) * s * (v₃ : K)) + ((9 : K) * s) - ((8 : K) * (v₃ : K))) ≠ 0) :
    XTCondQ (.XE (.TE 0)) 0 ((v₂) * 1 + (-v₂)) ⟨5, 0, [1]⟩ ⟨5, 0, [c₂ * ((((1 : K)) / (c₂)))]⟩ ∧
    XTCondQ (.XL) (match (.XE (.TE 0) : XTMode) with | .XL => 0 | .XR => (v₂) * 1 + (-v₂) | .XE _ => 0) ((v₃) * 1 + (-v₁ - 1))
      (xtAddJ (.XE (.TE 0)) ⟨5, 0, [1]⟩ ⟨5, 0, [c₂ * ((((1 : K)) / (c₂)))]⟩) ⟨5, 1, [(3 : K)]⟩ ∧
    JPDivOK ⟨5, 0, [-((c₁) * ((((1 : K)) / (c₂))))]⟩ (xtAddJ (.XL) (xtAddJ (.XE (.TE 0)) ⟨5, 0, [1]⟩ ⟨5, 0, [c₂ * ((((1 : K)) / (c₂)))]⟩) ⟨5, 1, [(3 : K)]⟩) ⟨5, 0, [(((-c₁)) / ((2 : K) * c₂))]⟩ ∧
    JPDivOK (jpMul ⟨5, 1, [(3 : K)]⟩ ⟨5, 0, [(((-c₁)) / ((2 : K) * c₂))]⟩) ⟨5, 0, [(((1 : K)) / (c₂))]⟩ ⟨5, 1, [(((-(3 : K) * c₁)) / ((2 : K)))]⟩ := by
  try generalize h__d3 : (((3 : K) * s * (v₂ : K)) - ((3 : K) * s * (v₃ : K)) + ((3 : K) * s) - ((64 : K) * (v₃ : K))) = d__3 at *
  try generalize h__d5 : (((9 : K) * s * (v₂ : K)) - ((3 : K) * s * (v₃ : K)) + ((9 : K) * s) - ((8 : K) * (v₃ : K))) = d__5 at *
  try generalize h__d2 : (((3 : K) * s) + (8 : K)) = d__2 at *
  try generalize h__d4 : (((5 : K) * s) - (4 : K)) = d__4 at *
  refine ⟨⟨by b1_om, by b1_om, by b1_om, by b1_zto, by b1_nz_goal (by norm_num : (2 : K) ≠ 0)⟩, (by b1_om),
    ⟨by b1_om, by b1_nz_goal (by norm_num : (2 : K) ≠ 0), by b1_om, by b1_om, by b1_eq⟩,
    ⟨by b1_om, by b1_nz_goal (div_ne_zero ((by norm_num : (1 : K) ≠ 0)) (hc2)), by b1_om, by b1_om, by b1_eq⟩⟩

set_option linter.unusedVariables false in
private theorem cHD3_Bm_lt1_M5_cond {K : Type u} [Field K] [CharZero K]
    (v₁ v₂ v₃ : ℤ) {c₁ c₂ s : K}
    (hc1 : c₁ ≠ 0) (hc2 : c₂ ≠ 0) (hs : s ≠ 0)
    (hv1 : v₁ = 2 * v₃ - 1)
    (hv2 : v₂ ≤ -2)
    (hv3 : v₃ ≤ -1)
    (hcmp : v₂ - v₃ + 1 < 0)
    (hv_nz1 : (v₃ : K) ≠ 0)
    (hs_nz1 : (((3 : K) * s) + (8 : K)) ≠ 0)
    (hs_nz2 : (((3 : K) * s * (v₂ : K)) - ((3 : K) * s * (v₃ : K)) + ((3 : K) * s) - ((64 : K) * (v₃ : K))) ≠ 0)
    (hs_nz3 : (((5 : K) * s) - (4 : K)) ≠ 0)
    (hs_nz4 : (((9 : K) * s * (v₂ : K)) - ((3 : K) * s * (v₃ : K)) + ((9 : K) * s) - ((8 : K) * (v₃ : K))) ≠ 0) :
    XTCondQ (.XE (.TE 0)) 0 ((v₂) * 1 + (-v₂)) ⟨5, 0, [1]⟩ ⟨5, 0, [c₂ * ((((2 : K)) / (c₂)))]⟩ ∧
    XTCondQ (.XL) (match (.XE (.TE 0) : XTMode) with | .XL => 0 | .XR => (v₂) * 1 + (-v₂) | .XE _ => 0) ((v₃) * 1 + (-v₁ - 1))
      (xtAddJ (.XE (.TE 0)) ⟨5, 0, [1]⟩ ⟨5, 0, [c₂ * ((((2 : K)) / (c₂)))]⟩) ⟨5, 1, [(3 : K)]⟩ ∧
    JPDivOK ⟨5, 0, [-((c₁) * ((((2 : K)) / (c₂))))]⟩ (xtAddJ (.XL) (xtAddJ (.XE (.TE 0)) ⟨5, 0, [1]⟩ ⟨5, 0, [c₂ * ((((2 : K)) / (c₂)))]⟩) ⟨5, 1, [(3 : K)]⟩) ⟨3, 0, [(((-(2 : K) * c₁)) / ((3 : K) * c₂))]⟩ ∧
    JPDivOK (jpMul ⟨5, 1, [(3 : K)]⟩ ⟨3, 0, [(((-(2 : K) * c₁)) / ((3 : K) * c₂))]⟩) ⟨5, 0, [(((2 : K)) / (c₂))]⟩ ⟨3, 1, [(-c₁)]⟩ := by
  try generalize h__d3 : (((3 : K) * s * (v₂ : K)) - ((3 : K) * s * (v₃ : K)) + ((3 : K) * s) - ((64 : K) * (v₃ : K))) = d__3 at *
  try generalize h__d5 : (((9 : K) * s * (v₂ : K)) - ((3 : K) * s * (v₃ : K)) + ((9 : K) * s) - ((8 : K) * (v₃ : K))) = d__5 at *
  try generalize h__d2 : (((3 : K) * s) + (8 : K)) = d__2 at *
  try generalize h__d4 : (((5 : K) * s) - (4 : K)) = d__4 at *
  refine ⟨⟨by b1_om, by b1_om, by b1_om, by b1_zto, by b1_nz_goal (by norm_num : (3 : K) ≠ 0)⟩, (by b1_om),
    ⟨by b1_om, by b1_nz_goal (by norm_num : (3 : K) ≠ 0), by b1_om, by b1_om, by b1_eq⟩,
    ⟨by b1_om, by b1_nz_goal (div_ne_zero ((by norm_num : (2 : K) ≠ 0)) (hc2)), by b1_om, by b1_om, by b1_eq⟩⟩

set_option linter.unusedVariables false in
set_option maxHeartbeats 2400000 in
private theorem cHD3_Bm_lt1_L0_cond {K : Type u} [Field K] [CharZero K]
    (v₁ v₂ v₃ : ℤ) {c₁ c₂ s : K}
    (hc1 : c₁ ≠ 0) (hc2 : c₂ ≠ 0) (hs : s ≠ 0)
    (hv1 : v₁ = 2 * v₃ - 1)
    (hv2 : v₂ ≤ -2)
    (hv3 : v₃ ≤ -1)
    (hcmp : v₂ - v₃ + 1 < 0)
    (hv_nz1 : (v₃ : K) ≠ 0)
    (hs_nz1 : (((3 : K) * s) + (8 : K)) ≠ 0)
    (hs_nz2 : (((3 : K) * s * (v₂ : K)) - ((3 : K) * s * (v₃ : K)) + ((3 : K) * s) - ((64 : K) * (v₃ : K))) ≠ 0)
    (hs_nz3 : (((5 : K) * s) - (4 : K)) ≠ 0)
    (hs_nz4 : (((9 : K) * s * (v₂ : K)) - ((3 : K) * s * (v₃ : K)) + ((9 : K) * s) - ((8 : K) * (v₃ : K))) ≠ 0) :
    B1StepStgCond ⟨.XE (.TL), .XR, .XE (.TL), .XL, .XL, .XE (.TR), .XL, .XL, .XL, .XE (.TE 0), .XL, .XR, .XR, .XL, .XE (.TE 0), .XL⟩ (2 * v₃ - 1) (v₂) (v₃) (c₁) c₂
      ⟨(-v₁ - 1), 0, (-v₂), (v₁ - v₂)⟩ ⟨(-v₁ - 1), 0, (-v₂), (v₁ - v₂)⟩ ⟨(-v₁ - 1), 0, (-v₂), (v₁ - v₂)⟩
      ⟨⟨5, 1, [(1 : K)]⟩, ⟨5, 1, [(((-c₁)) / ((2 : K)))]⟩, ⟨5, 0, [(((1 : K)) / (c₂))]⟩, ⟨5, 0, [(((-c₁)) / ((2 : K) * c₂))]⟩⟩
      ⟨⟨5, 1, [s]⟩, ⟨5, 1, [(((-c₁ * s)) / ((3 : K)))]⟩, ⟨5, 0, [(((2 : K)) / (c₂))]⟩, ⟨5, 0, [(((-(2 : K) * c₁)) / ((3 : K) * c₂))]⟩⟩
      ⟨⟨5, 1, [(2 : K)]⟩, ⟨5, 1, [(-c₁)]⟩, ⟨5, 0, [(((1 : K)) / (c₂))]⟩, ⟨5, 0, [(((-c₁)) / ((2 : K) * c₂))]⟩⟩
      ⟨(-2 * v₁ + v₃ - 2), (-v₁ + v₃ - 1), (-v₁ - v₂ + v₃ - 1), (-v₂ + v₃ - 1)⟩ ⟨(-v₃), (v₁ + v₂ - v₃ + 2), (-2 * v₂ - 1), (v₁ - v₂)⟩ ⟨(-v₃), (v₁ - v₃ + 1), (-v₂), (v₁ - v₂)⟩
      ⟨⟨5, 1, [(((-c₁)) / ((2 : K) * c₂))]⟩,
       ⟨5, 1, [(((-(2 : K) * c₁ * s)) / ((3 : K) * c₂))]⟩,
       ⟨5, 1, [(((-c₁)) / (c₂))]⟩,
       ⟨5, 2, [s]⟩,
       ⟨5, 1, [(((2 : K)) / (c₂)), (((-(2 : K) * c₁)) / (c₂))]⟩,
       ⟨5, 1, [(((-c₁)) / (c₂ * c₂))]⟩,
       ⟨5, 0, [(((-c₁)) / ((2 : K) * c₂ * c₂)), (((c₁ * c₁)) / ((2 : K) * c₂ * c₂))]⟩,
       ⟨5, 0, [(((c₁ * c₁)) / ((3 : K) * c₂ * c₂))]⟩,
       ⟨5, 3, [(((-c₁ * s)) / (c₂))]⟩,
       ⟨5, 1, [(((-c₁ * c₁ * c₁)) / ((3 : K) * c₂ * c₂ * c₂))]⟩,
       ⟨5, 2, [(((-c₁ * c₁ * c₁ * s)) / ((6 : K) * c₂ * c₂))]⟩,
       ⟨5, 3, [((((2 : K) * c₁ * c₁ * s)) / ((3 : K) * c₂))]⟩,
       ⟨5, 2, [(((-c₁ * c₁ * s)) / ((3 : K) * c₂)), (((-c₁ * c₁ * c₁ * s)) / ((3 : K) * c₂))]⟩,
       ⟨5, 3, [(((-c₁ * c₁ * c₁ * s)) / ((3 : K) * c₂ * c₂ * c₂))]⟩,
       ⟨5, 2, [(((-c₁ * s)) / ((2 : K)))]⟩,
       ⟨5, 1, [(((-c₁)) / (c₂))]⟩,
       ⟨5, -1, [(((-c₂ * c₂)) / (c₁)), (-c₂ * c₂)]⟩,
       ⟨5, 0, [(((-(2 : K) * c₁)) / ((3 : K)))]⟩,
       ⟨5, 0, [(1 : K), (-c₁)]⟩,
       ⟨5, 0, [(1 : K), c₁]⟩,
       ⟨5, 0, [(1 : K), (-c₁)]⟩,
       ⟨5, 0, [c₁, (-(2 : K) * (v₃ : K) * c₁ * c₁ + c₁ * c₁), ((2 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ - (3 : K) * (v₃ : K) * c₁ * c₁ * c₁ + c₁ * c₁ * c₁), (((-(4 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ + (12 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ - (11 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ + (3 : K) * c₁ * c₁ * c₁ * c₁)) / ((3 : K))), ((((4 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (20 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (35 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (25 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (6 : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / ((6 : K)))]⟩,
       ⟨1, 0, [c₂]⟩,
       ⟨1, 0, [(1 : K)]⟩,
       ⟨1, 0, [c₁]⟩,
       ⟨1, 0, [c₂]⟩,
       ⟨5, 0, [(1 : K), ((v₃ : K) * c₁), ((((v₃ : K) * (v₃ : K) * c₁ * c₁ - (v₃ : K) * c₁ * c₁)) / ((2 : K))), ((((v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ - (3 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ + (2 : K) * (v₃ : K) * c₁ * c₁ * c₁)) / ((6 : K))), ((((v₃ : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ - (6 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ + (11 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ - (6 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁)) / ((24 : K)))]⟩,
       ⟨3, 0, [c₁, (-(2 : K) * (v₃ : K) * c₁ * c₁ + c₁ * c₁), ((2 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ - (3 : K) * (v₃ : K) * c₁ * c₁ * c₁ + c₁ * c₁ * c₁)]⟩,
       ⟨5, 0, [c₂, (-(v₂ : K) * c₁ * c₂), ((((v₂ : K) * (v₂ : K) * c₁ * c₁ * c₂ - (v₂ : K) * c₁ * c₁ * c₂)) / ((2 : K))), (((-(v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂ + (3 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂ - (2 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂)) / ((6 : K))), ((((v₂ : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₂ - (6 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₂ + (11 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₂ - (6 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₂)) / ((24 : K)))]⟩,
       ⟨3, 0, [(1 : K), (-(v₃ : K) * c₁), ((((v₃ : K) * (v₃ : K) * c₁ * c₁ - (v₃ : K) * c₁ * c₁)) / ((2 : K)))]⟩,
       ⟨5, 1, [((((2 : K) * c₁)) / (c₂)), (((-(4 : K) * (v₃ : K) * c₁ * c₁)) / (c₂)), ((((4 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ - (2 : K) * (v₃ : K) * c₁ * c₁ * c₁)) / (c₂)), (((-(8 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ + (12 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ - (4 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁)) / ((3 : K) * c₂)), ((((4 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (12 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (11 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (3 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / ((3 : K) * c₂))]⟩,
       ⟨1, 1, [(2 : K)]⟩,
       ⟨1, 2, [((((2 : K) * c₁)) / (c₂))]⟩,
       ⟨1, 1, [(((-c₁ * c₁)) / (c₂ * c₂))]⟩,
       ⟨5, 0, [(1 : K)]⟩,
       ⟨3, 0, [(((c₁ * c₁)) / ((3 : K) * c₂ * c₂)), (((-(v₃ : K) * c₁ * c₁ * c₁)) / ((3 : K) * c₂ * c₂)), ((((v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ - (v₃ : K) * c₁ * c₁ * c₁ * c₁)) / ((6 : K) * c₂ * c₂))]⟩,
       ⟨5, 0, [(((-c₁ * c₁ * c₁)) / ((6 : K) * c₂ * c₂ * c₂)), ((((v₂ : K) * c₁ * c₁ * c₁ * c₁ + c₁ * c₁ * c₁ * c₁)) / ((6 : K) * c₂ * c₂ * c₂)), (((-(v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / ((12 : K) * c₂ * c₂ * c₂)), ((((v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / ((36 : K) * c₂ * c₂ * c₂)), (((-(v₂ : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (2 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (2 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / ((144 : K) * c₂ * c₂ * c₂))]⟩,
       ⟨3, 0, [(((-c₁ * c₁)) / ((6 : K) * c₂ * c₂)), ((((v₃ : K) * c₁ * c₁ * c₁)) / (c₂ * c₂)), (((-(2 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ + (v₃ : K) * c₁ * c₁ * c₁ * c₁)) / ((2 : K) * c₂ * c₂))]⟩,
       ⟨5, 0, [(((c₁ * c₁ * c₁)) / ((6 : K) * c₂ * c₂ * c₂)), (((-(v₂ : K) * c₁ * c₁ * c₁ * c₁ - c₁ * c₁ * c₁ * c₁)) / ((6 : K) * c₂ * c₂ * c₂)), ((((v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / ((12 : K) * c₂ * c₂ * c₂)), (((-(v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / ((36 : K) * c₂ * c₂ * c₂)), ((((v₂ : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (2 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (2 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / ((144 : K) * c₂ * c₂ * c₂))]⟩,
       ⟨5, 1, [(((-c₁ * c₁ * c₁ * c₁)) / ((3 : K) * c₂ * c₂ * c₂ * c₂)), ((((v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + c₁ * c₁ * c₁ * c₁ * c₁)) / ((3 : K) * c₂ * c₂ * c₂ * c₂)), (((-(v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (2 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / ((6 : K) * c₂ * c₂ * c₂ * c₂)), ((((v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (3 : K) * (v₂ : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (3 : K) * (v₂ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (6 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (6 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (7 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / ((18 : K) * c₂ * c₂ * c₂ * c₂)), (((-(v₂ : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (4 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (2 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (6 : K) * (v₂ : K) * (v₂ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (18 : K) * (v₂ : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (4 : K) * (v₂ : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (30 : K) * (v₂ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (14 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (2 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (v₃ : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (14 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (10 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / ((72 : K) * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨5, 1, [(((-c₁ * c₁ * c₁ * c₁)) / ((3 : K) * c₂ * c₂ * c₂ * c₂)), ((((v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (2 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + c₁ * c₁ * c₁ * c₁ * c₁)) / ((3 : K) * c₂ * c₂ * c₂ * c₂)), (((-(v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (4 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (4 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (2 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / ((6 : K) * c₂ * c₂ * c₂ * c₂)), ((((v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (6 : K) * (v₂ : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (12 : K) * (v₂ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (8 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (2 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / ((18 : K) * c₂ * c₂ * c₂ * c₂)), (((-(v₂ : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (8 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (2 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (24 : K) * (v₂ : K) * (v₂ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (12 : K) * (v₂ : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (32 : K) * (v₂ : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (24 : K) * (v₂ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (4 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (2 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (16 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (16 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (4 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (4 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / ((72 : K) * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨5, 1, [(((-c₁ * c₁ * c₁ * c₁)) / ((6 : K) * c₂ * c₂ * c₂ * c₂)), ((((v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + c₁ * c₁ * c₁ * c₁ * c₁)) / ((6 : K) * c₂ * c₂ * c₂ * c₂)), (((-(v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / ((12 : K) * c₂ * c₂ * c₂ * c₂)), ((((v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / ((36 : K) * c₂ * c₂ * c₂ * c₂)), (((-(v₂ : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (2 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (2 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / ((144 : K) * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨3, 1, [(((-(2 : K) * c₁ * c₁ * c₁)) / ((3 : K) * c₂ * c₂ * c₂)), ((((8 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁)) / ((3 : K) * c₂ * c₂ * c₂)), (((-(13 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (5 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / ((3 : K) * c₂ * c₂ * c₂))]⟩,
       ⟨3, 1, [(((-(2 : K) * c₁ * c₁ * c₁)) / ((3 : K) * c₂ * c₂ * c₂)), ((((8 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁)) / ((3 : K) * c₂ * c₂ * c₂)), (((-(13 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (5 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / ((3 : K) * c₂ * c₂ * c₂))]⟩,
       ⟨5, 0, [(-(1 : K)), ((v₃ : K) * c₁), (((-(v₃ : K) * (v₃ : K) * c₁ * c₁ - (v₃ : K) * c₁ * c₁)) / ((2 : K))), ((((v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ + (3 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ + (2 : K) * (v₃ : K) * c₁ * c₁ * c₁)) / ((6 : K))), (((-(v₃ : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ - (6 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ - (11 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ - (6 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁)) / ((24 : K)))]⟩,
       ⟨5, 0, [(((-(1 : K))) / ((2 : K))), (((-(v₃ : K) * c₁)) / ((2 : K))), (((-(v₃ : K) * (v₃ : K) * c₁ * c₁ - (3 : K) * (v₃ : K) * c₁ * c₁)) / ((4 : K))), (((-(v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ - (9 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ - (2 : K) * (v₃ : K) * c₁ * c₁ * c₁)) / ((12 : K))), (((-(v₃ : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ - (18 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ - (35 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ - (18 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁)) / ((48 : K)))]⟩,
       ⟨3, 0, [(((-(2 : K) * c₂)) / (c₁)), (-(2 : K) * (v₂ : K) * c₂ + (6 : K) * (v₃ : K) * c₂ - (2 : K) * c₂), (-(v₂ : K) * (v₂ : K) * c₁ * c₂ + (6 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₂ - (3 : K) * (v₂ : K) * c₁ * c₂ - (6 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₂ + (8 : K) * (v₃ : K) * c₁ * c₂ - (2 : K) * c₁ * c₂)]⟩,
       ⟨5, 0, [(-(1 : K)), (-(v₃ : K) * c₁), (((-(v₃ : K) * (v₃ : K) * c₁ * c₁ + (v₃ : K) * c₁ * c₁)) / ((2 : K))), (((-(v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ + (3 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ - (2 : K) * (v₃ : K) * c₁ * c₁ * c₁)) / ((6 : K))), (((-(v₃ : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ + (6 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ - (11 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ + (6 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁)) / ((24 : K)))]⟩,
       ⟨5, 0, [(-(2 : K)), ((2 : K) * (v₃ : K) * c₁), (-(v₃ : K) * (v₃ : K) * c₁ * c₁ + (3 : K) * (v₃ : K) * c₁ * c₁), ((((v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ - (9 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ + (2 : K) * (v₃ : K) * c₁ * c₁ * c₁)) / ((3 : K))), (((-(v₃ : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ + (18 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ - (35 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ + (18 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁)) / ((12 : K)))]⟩,
       ⟨3, 0, [(((-c₁)) / ((2 : K) * c₂)), ((((v₂ : K) * c₁ * c₁ - (3 : K) * (v₃ : K) * c₁ * c₁ + c₁ * c₁)) / ((2 : K) * c₂)), (((-(v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ + (6 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ - (v₂ : K) * c₁ * c₁ * c₁ - (12 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ + (4 : K) * (v₃ : K) * c₁ * c₁ * c₁)) / ((4 : K) * c₂))]⟩,
       ⟨⟨5, 2, [(-s), (-(v₃ : K) * c₁ * s), (((-(v₃ : K) * (v₃ : K) * c₁ * c₁ * s + (v₃ : K) * c₁ * c₁ * s)) / ((2 : K))), (((-(v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * s + (3 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * s - (2 : K) * (v₃ : K) * c₁ * c₁ * c₁ * s)) / ((6 : K))), (((-(v₃ : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s + (6 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s - (11 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s + (6 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s)) / ((24 : K)))]⟩, ⟨5, 2, [(c₁ * s), (-(v₃ : K) * c₁ * c₁ * s), ((((v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * s - (3 : K) * (v₃ : K) * c₁ * c₁ * c₁ * s)) / ((2 : K))), (((-(v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s + (9 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s - (2 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s)) / ((6 : K))), ((((v₃ : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s - (18 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s + (35 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s - (18 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s)) / ((24 : K)))]⟩, ⟨5, 1, [(((-(2 : K))) / (c₂)), (((-(2 : K) * (v₃ : K) * c₁ + (2 : K) * c₁)) / (c₂)), (((-(v₃ : K) * (v₃ : K) * c₁ * c₁ + (3 : K) * (v₃ : K) * c₁ * c₁)) / (c₂)), (((-(v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ + (6 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ - (5 : K) * (v₃ : K) * c₁ * c₁ * c₁)) / ((3 : K) * c₂)), (((-(v₃ : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ + (10 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ - (23 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ + (14 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁)) / ((12 : K) * c₂))]⟩, ⟨5, 1, [((((2 : K) * c₁)) / (c₂)), (((-(2 : K) * (v₃ : K) * c₁ * c₁)) / (c₂)), ((((v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ - (3 : K) * (v₃ : K) * c₁ * c₁ * c₁)) / (c₂)), (((-(v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ + (9 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ - (2 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁)) / ((3 : K) * c₂)), ((((v₃ : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (18 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (35 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (18 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / ((12 : K) * c₂))]⟩⟩,
       ⟨⟨3, 0, [(-(1 : K)), ((v₃ : K) * c₁), (((-(v₃ : K) * (v₃ : K) * c₁ * c₁ - (v₃ : K) * c₁ * c₁)) / ((2 : K)))]⟩, ⟨3, -1, [(((-c₂)) / ((2 : K))), ((((v₂ : K) * c₁ * c₂ - (2 : K) * (v₃ : K) * c₁ * c₂)) / ((2 : K))), (((-(v₂ : K) * (v₂ : K) * c₁ * c₁ * c₂ + (4 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₂ + (v₂ : K) * c₁ * c₁ * c₂ - (7 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₂ - (3 : K) * (v₃ : K) * c₁ * c₁ * c₂ + (2 : K) * c₁ * c₁ * c₂)) / ((4 : K)))]⟩, ⟨3, 1, [(((-c₁)) / (c₂ * c₂))]⟩, ⟨3, 0, [(((-c₁)) / ((2 : K) * c₂)), ((((v₂ : K) * c₁ * c₁ - (3 : K) * (v₃ : K) * c₁ * c₁ + c₁ * c₁)) / ((2 : K) * c₂)), (((-(v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ + (6 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ - (v₂ : K) * c₁ * c₁ * c₁ - (12 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ + (4 : K) * (v₃ : K) * c₁ * c₁ * c₁)) / ((4 : K) * c₂))]⟩⟩,
       ⟨⟨1, 0, [(((-(1 : K))) / ((2 : K)))]⟩, ⟨1, 0, [((c₁) / ((3 : K)))]⟩, ⟨1, 0, [(((1 : K)) / (c₂))]⟩, ⟨1, 0, [(((-(2 : K) * c₁)) / ((3 : K) * c₂))]⟩⟩⟩ := by
  dsimp (config := { zeta := true, beta := true, iota := true, proj := true }) only [B1StepStgCond]
  try generalize h__d3 : (((3 : K) * s * (v₂ : K)) - ((3 : K) * s * (v₃ : K)) + ((3 : K) * s) - ((64 : K) * (v₃ : K))) = d__3 at *
  try generalize h__d5 : (((9 : K) * s * (v₂ : K)) - ((3 : K) * s * (v₃ : K)) + ((9 : K) * s) - ((8 : K) * (v₃ : K))) = d__5 at *
  try generalize h__d2 : (((3 : K) * s) + (8 : K)) = d__2 at *
  try generalize h__d4 : (((5 : K) * s) - (4 : K)) = d__4 at *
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
private theorem cHD3_Bm_lt1_L1_cond {K : Type u} [Field K] [CharZero K]
    (v₁ v₂ v₃ : ℤ) {c₁ c₂ s : K}
    (hc1 : c₁ ≠ 0) (hc2 : c₂ ≠ 0) (hs : s ≠ 0)
    (hv1 : v₁ = 2 * v₃ - 1)
    (hv2 : v₂ ≤ -2)
    (hv3 : v₃ ≤ -1)
    (hcmp : v₂ - v₃ + 1 < 0)
    (hv_nz1 : (v₃ : K) ≠ 0)
    (hs_nz1 : (((3 : K) * s) + (8 : K)) ≠ 0)
    (hs_nz2 : (((3 : K) * s * (v₂ : K)) - ((3 : K) * s * (v₃ : K)) + ((3 : K) * s) - ((64 : K) * (v₃ : K))) ≠ 0)
    (hs_nz3 : (((5 : K) * s) - (4 : K)) ≠ 0)
    (hs_nz4 : (((9 : K) * s * (v₂ : K)) - ((3 : K) * s * (v₃ : K)) + ((9 : K) * s) - ((8 : K) * (v₃ : K))) ≠ 0) :
    B1StepStgCond ⟨.XE (.TL), .XR, .XE (.TL), .XL, .XL, .XE (.TR), .XL, .XL, .XL, .XL, .XL, .XR, .XR, .XL, .XE (.TE 2), .XL⟩ (2 * v₃ - 1) (v₂) (v₃) (c₁) c₂
      ⟨(-2 * v₁ + v₃ - 2), (-v₁ + v₃ - 1), (-v₁ - v₂ + v₃ - 1), (-v₂ + v₃ - 1)⟩ ⟨(-v₁ - 1), 0, (-v₂), (v₁ - v₂)⟩ ⟨(-v₁ - 1), 0, (-v₂), (v₁ - v₂)⟩
      ⟨⟨5, 2, [(-s), (-(v₃ : K) * c₁ * s), (((-(v₃ : K) * (v₃ : K) * c₁ * c₁ * s + (v₃ : K) * c₁ * c₁ * s)) / ((2 : K))), (((-(v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * s + (3 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * s - (2 : K) * (v₃ : K) * c₁ * c₁ * c₁ * s)) / ((6 : K))), (((-(v₃ : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s + (6 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s - (11 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s + (6 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s)) / ((24 : K)))]⟩, ⟨5, 2, [(c₁ * s), (-(v₃ : K) * c₁ * c₁ * s), ((((v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * s - (3 : K) * (v₃ : K) * c₁ * c₁ * c₁ * s)) / ((2 : K))), (((-(v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s + (9 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s - (2 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s)) / ((6 : K))), ((((v₃ : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s - (18 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s + (35 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s - (18 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s)) / ((24 : K)))]⟩, ⟨5, 1, [(((-(2 : K))) / (c₂)), (((-(2 : K) * (v₃ : K) * c₁ + (2 : K) * c₁)) / (c₂)), (((-(v₃ : K) * (v₃ : K) * c₁ * c₁ + (3 : K) * (v₃ : K) * c₁ * c₁)) / (c₂)), (((-(v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ + (6 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ - (5 : K) * (v₃ : K) * c₁ * c₁ * c₁)) / ((3 : K) * c₂)), (((-(v₃ : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ + (10 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ - (23 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ + (14 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁)) / ((12 : K) * c₂))]⟩, ⟨5, 1, [((((2 : K) * c₁)) / (c₂)), (((-(2 : K) * (v₃ : K) * c₁ * c₁)) / (c₂)), ((((v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ - (3 : K) * (v₃ : K) * c₁ * c₁ * c₁)) / (c₂)), (((-(v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ + (9 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ - (2 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁)) / ((3 : K) * c₂)), ((((v₃ : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (18 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (35 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (18 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / ((12 : K) * c₂))]⟩⟩
      ⟨⟨5, 1, [(1 : K)]⟩, ⟨5, 1, [(((-c₁)) / ((4 : K)))]⟩, ⟨5, 0, [(((3 : K)) / (c₂))]⟩, ⟨5, 0, [(((-(3 : K) * c₁)) / ((4 : K) * c₂))]⟩⟩
      ⟨⟨5, 1, [(3 : K)]⟩, ⟨5, 1, [(((-(3 : K) * c₁)) / ((2 : K)))]⟩, ⟨5, 0, [(((1 : K)) / (c₂))]⟩, ⟨5, 0, [(((-c₁)) / ((2 : K) * c₂))]⟩⟩
      ⟨(-3 * v₁ + 2 * v₃ - 3), (-2 * v₁ + 2 * v₃ - 2), (-2 * v₁ - v₂ + 2 * v₃ - 2), (-v₁ - v₂ + 2 * v₃ - 2)⟩ ⟨(-v₃), (v₁ + v₂ - v₃ + 2), (-v₁ - 2 * v₂ + v₃ - 2), (-v₂ + v₃ - 1)⟩ ⟨(-v₃), (2 * v₁ - 2 * v₃ + 2), (-v₂), (2 * v₁ - v₂ - v₃ + 1)⟩
      ⟨⟨5, 3, [(((-(2 : K) * c₁ * s)) / (c₂)), (0 : K), ((((4 : K) * (v₃ : K) * c₁ * c₁ * c₁ * s)) / (c₂)), (0 : K), (((-(4 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s + (2 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s)) / (c₂))]⟩,
       ⟨5, 1, [(((-(3 : K) * c₁)) / ((4 : K) * c₂))]⟩,
       ⟨5, 1, [(((-(3 : K) * c₁)) / ((2 : K) * c₂))]⟩,
       ⟨5, 3, [(-s), (-(v₃ : K) * c₁ * s), (((-(v₃ : K) * (v₃ : K) * c₁ * c₁ * s + (v₃ : K) * c₁ * c₁ * s)) / ((2 : K))), (((-(v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * s + (3 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * s - (2 : K) * (v₃ : K) * c₁ * c₁ * c₁ * s)) / ((6 : K))), (((-(v₃ : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s + (6 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s - (11 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s + (6 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s)) / ((24 : K)))]⟩,
       ⟨5, 2, [(((-(6 : K))) / (c₂)), (((-(12 : K) * (v₃ : K) * c₁ + (9 : K) * c₁ * s + (12 : K) * c₁)) / ((2 : K) * c₂)), (((-(6 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ + (9 : K) * (v₃ : K) * c₁ * c₁ * s + (18 : K) * (v₃ : K) * c₁ * c₁)) / ((2 : K) * c₂)), (((-(4 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ + (9 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * s + (24 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ - (9 : K) * (v₃ : K) * c₁ * c₁ * c₁ * s - (20 : K) * (v₃ : K) * c₁ * c₁ * c₁)) / ((4 : K) * c₂)), (((-(v₃ : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ + (3 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s + (10 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ - (9 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s - (23 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ + (6 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s + (14 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁)) / ((4 : K) * c₂))]⟩,
       ⟨5, 2, [((((3 : K) * c₁ * s)) / ((2 : K) * c₂ * c₂)), ((((3 : K) * (v₃ : K) * c₁ * c₁ * s)) / ((2 : K) * c₂ * c₂)), ((((3 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * s - (3 : K) * (v₃ : K) * c₁ * c₁ * c₁ * s)) / ((4 : K) * c₂ * c₂)), ((((v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s - (3 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s + (2 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s)) / ((4 : K) * c₂ * c₂)), ((((v₃ : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s - (6 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s + (11 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s - (6 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s)) / ((16 : K) * c₂ * c₂))]⟩,
       ⟨5, 1, [((((2 : K) * c₁)) / (c₂ * c₂)), (((-(4 : K) * (v₃ : K) * c₁ * c₁ - (3 : K) * c₁ * c₁ * s)) / ((2 : K) * c₂ * c₂)), ((((2 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ + (3 : K) * (v₃ : K) * c₁ * c₁ * c₁ * s - (6 : K) * (v₃ : K) * c₁ * c₁ * c₁)) / ((2 : K) * c₂ * c₂)), (((-(4 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ - (9 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s + (36 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ + (27 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s - (8 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁)) / ((12 : K) * c₂ * c₂)), ((((v₃ : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (3 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s - (18 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (27 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s + (35 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (6 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s - (18 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / ((12 : K) * c₂ * c₂))]⟩,
       ⟨5, 0, [((((3 : K) * c₁ * c₁)) / ((8 : K) * c₂ * c₂))]⟩,
       ⟨5, 5, [(((-(6 : K) * c₁ * s)) / (c₂)), (0 : K), ((((12 : K) * (v₃ : K) * c₁ * c₁ * c₁ * s)) / (c₂)), (0 : K), (((-(12 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s + (6 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s)) / (c₂))]⟩,
       ⟨5, 2, [((((9 : K) * c₁ * c₁ * c₁)) / ((4 : K) * c₂ * c₂ * c₂)), (((-(9 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁)) / ((4 : K) * c₂ * c₂ * c₂)), ((((9 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (27 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / ((8 : K) * c₂ * c₂ * c₂)), (((-(3 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (27 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (6 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / ((8 : K) * c₂ * c₂ * c₂)), ((((3 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (54 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (105 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (54 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / ((32 : K) * c₂ * c₂ * c₂))]⟩,
       ⟨5, 3, [((((3 : K) * c₁ * c₁ * c₁ * s)) / ((8 : K) * c₂ * c₂)), (((-(3 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s)) / ((8 : K) * c₂ * c₂)), ((((3 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s - (9 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s)) / ((16 : K) * c₂ * c₂)), (((-(v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s + (9 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s - (2 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s)) / ((16 : K) * c₂ * c₂)), ((((v₃ : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s - (18 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s + (35 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s - (18 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s)) / ((64 : K) * c₂ * c₂))]⟩,
       ⟨5, 4, [(((-(9 : K) * c₁ * c₁ * s)) / ((8 : K) * c₂)), (((-(9 : K) * (v₃ : K) * c₁ * c₁ * c₁ * s)) / ((8 : K) * c₂)), (((-(9 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s + (9 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s)) / ((16 : K) * c₂)), (((-(3 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s + (9 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s - (6 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s)) / ((16 : K) * c₂)), (((-(3 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s + (18 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s - (33 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s + (18 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s)) / ((64 : K) * c₂))]⟩,
       ⟨5, 3, [((((3 : K) * c₁ * c₁)) / ((2 : K) * c₂)), (((-(12 : K) * (v₃ : K) * c₁ * c₁ * c₁ + (9 : K) * c₁ * c₁ * c₁ * s)) / ((8 : K) * c₂)), ((((6 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ - (9 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s - (18 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁)) / ((8 : K) * c₂)), (((-(4 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (9 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s + (36 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (27 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s - (8 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / ((16 : K) * c₂)), ((((v₃ : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (3 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s - (18 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (27 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s + (35 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (6 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s - (18 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / ((16 : K) * c₂))]⟩,
       ⟨5, 5, [(((-(9 : K) * c₁ * c₁ * c₁ * s)) / ((4 : K) * c₂ * c₂ * c₂)), (0 : K), ((((9 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s)) / ((2 : K) * c₂ * c₂ * c₂)), (0 : K), (((-(18 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s + (9 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s)) / ((4 : K) * c₂ * c₂ * c₂))]⟩,
       ⟨5, 3, [(c₁ * s), (-(v₃ : K) * c₁ * c₁ * s), ((((v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * s - (3 : K) * (v₃ : K) * c₁ * c₁ * c₁ * s)) / ((2 : K))), (((-(v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s + (9 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s - (2 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s)) / ((6 : K))), ((((v₃ : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s - (18 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s + (35 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s - (18 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s)) / ((24 : K)))]⟩,
       ⟨5, 2, [((((6 : K) * c₁)) / (c₂)), (((-(6 : K) * (v₃ : K) * c₁ * c₁)) / (c₂)), ((((3 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ - (9 : K) * (v₃ : K) * c₁ * c₁ * c₁)) / (c₂)), (((-(v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ + (9 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ - (2 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁)) / (c₂)), ((((v₃ : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (18 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (35 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (18 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / ((4 : K) * c₂))]⟩,
       ⟨5, -2, [((((2 : K) * c₂ * c₂)) / ((3 : K) * c₁ * s)), (((-(4 : K) * (v₃ : K) * c₂ * c₂ + (3 : K) * c₂ * c₂ * s)) / ((6 : K) * s)), ((((2 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₂ * c₂ - (3 : K) * (v₃ : K) * c₁ * c₂ * c₂ * s + (2 : K) * (v₃ : K) * c₁ * c₂ * c₂)) / ((6 : K) * s)), (((-(4 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₂ * c₂ + (9 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₂ * c₂ * s - (12 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₂ * c₂ + (9 : K) * (v₃ : K) * c₁ * c₁ * c₂ * c₂ * s - (8 : K) * (v₃ : K) * c₁ * c₁ * c₂ * c₂)) / ((36 : K) * s)), ((((v₃ : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₂ * c₂ - (3 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₂ * c₂ * s + (6 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₂ * c₂ - (9 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₂ * c₂ * s + (11 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₂ * c₂ - (6 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₂ * c₂ * s + (6 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₂ * c₂)) / ((36 : K) * s))]⟩,
       ⟨5, -1, [((((3 : K) * c₁)) / ((16 : K))), ((((3 : K) * (v₃ : K) * c₁ * c₁)) / ((16 : K))), ((((3 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ + (9 : K) * (v₃ : K) * c₁ * c₁ * c₁)) / ((32 : K))), ((((v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ + (9 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ + (2 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁)) / ((32 : K))), ((((v₃ : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (18 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (35 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (18 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / ((128 : K)))]⟩,
       ⟨5, 0, [(1 : K), (((-(3 : K) * c₁ * s - (4 : K) * c₁)) / ((4 : K)))]⟩,
       ⟨5, 0, [(1 : K), ((((3 : K) * c₁ * s)) / ((4 : K)))]⟩,
       ⟨5, 0, [(1 : K), (((-(3 : K) * c₁ * s)) / ((4 : K)))]⟩,
       ⟨5, 0, [c₁, (((-(6 : K) * (v₃ : K) * c₁ * c₁ * s - (8 : K) * (v₃ : K) * c₁ * c₁ + (3 : K) * c₁ * c₁ * s + (4 : K) * c₁ * c₁)) / ((4 : K))), ((((18 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * s * s + (48 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * s + (32 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ - (27 : K) * (v₃ : K) * c₁ * c₁ * c₁ * s * s - (72 : K) * (v₃ : K) * c₁ * c₁ * c₁ * s - (48 : K) * (v₃ : K) * c₁ * c₁ * c₁ + (9 : K) * c₁ * c₁ * c₁ * s * s + (24 : K) * c₁ * c₁ * c₁ * s + (16 : K) * c₁ * c₁ * c₁)) / ((16 : K))), (((-(108 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s * s * s - (432 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s * s - (576 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s - (256 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ + (324 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s * s * s + (1296 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s * s + (1728 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s + (768 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ - (297 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s * s * s - (1188 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s * s - (1584 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s - (704 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ + (81 : K) * c₁ * c₁ * c₁ * c₁ * s * s * s + (324 : K) * c₁ * c₁ * c₁ * c₁ * s * s + (432 : K) * c₁ * c₁ * c₁ * c₁ * s + (192 : K) * c₁ * c₁ * c₁ * c₁)) / ((192 : K))), ((((324 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s + (1728 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s + (3456 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s + (3072 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s + (1024 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (1620 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s - (8640 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s - (17280 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (15360 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s - (5120 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (2835 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s + (15120 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s + (30240 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s + (26880 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s + (8960 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (2025 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s - (10800 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s - (21600 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (19200 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s - (6400 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (486 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s + (2592 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s + (5184 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s + (4608 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s + (1536 : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / ((1536 : K)))]⟩,
       ⟨1, 0, [c₂]⟩,
       ⟨1, 0, [(1 : K)]⟩,
       ⟨1, 0, [c₁]⟩,
       ⟨1, 0, [c₂]⟩,
       ⟨5, 0, [(1 : K), ((((3 : K) * (v₃ : K) * c₁ * s)) / ((4 : K))), ((((9 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * s * s - (9 : K) * (v₃ : K) * c₁ * c₁ * s * s)) / ((32 : K))), ((((9 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * s * s * s - (27 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * s * s * s + (18 : K) * (v₃ : K) * c₁ * c₁ * c₁ * s * s * s)) / ((128 : K))), ((((27 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s * s * s * s - (162 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s * s * s * s + (297 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s * s * s * s - (162 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s * s * s * s)) / ((2048 : K)))]⟩,
       ⟨1, 0, [c₁]⟩,
       ⟨3, 0, [c₂, (((-(3 : K) * (v₂ : K) * c₁ * c₂ * s)) / ((4 : K))), ((((9 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₂ * s * s - (9 : K) * (v₂ : K) * c₁ * c₁ * c₂ * s * s)) / ((32 : K)))]⟩,
       ⟨5, 0, [(1 : K), (((-(3 : K) * (v₃ : K) * c₁ * s)) / ((4 : K))), ((((9 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * s * s - (9 : K) * (v₃ : K) * c₁ * c₁ * s * s)) / ((32 : K))), (((-(9 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * s * s * s + (27 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * s * s * s - (18 : K) * (v₃ : K) * c₁ * c₁ * c₁ * s * s * s)) / ((128 : K))), ((((27 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s * s * s * s - (162 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s * s * s * s + (297 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s * s * s * s - (162 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s * s * s * s)) / ((2048 : K)))]⟩,
       ⟨5, 2, [(((-(6 : K) * c₁)) / (c₂)), ((((9 : K) * (v₃ : K) * c₁ * c₁ * s + (6 : K) * (v₃ : K) * c₁ * c₁)) / (c₂)), (((-(54 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * s * s - (72 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * s - (24 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ + (27 : K) * (v₃ : K) * c₁ * c₁ * c₁ * s * s + (72 : K) * (v₃ : K) * c₁ * c₁ * c₁ * s + (72 : K) * (v₃ : K) * c₁ * c₁ * c₁)) / ((8 : K) * c₂)), ((((54 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s * s * s + (108 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s * s + (72 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s + (16 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ - (81 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s * s * s - (270 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s * s - (360 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s - (144 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ + (27 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s * s * s + (108 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s * s + (144 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s + (32 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁)) / ((16 : K) * c₂)), (((-(324 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s - (864 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s - (864 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (384 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s - (64 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (972 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s + (3888 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s + (6480 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s + (4608 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s + (1152 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (891 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s - (4320 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s - (8208 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (6528 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s - (2240 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (243 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s + (1296 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s + (2592 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s + (2304 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s + (1152 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / ((256 : K) * c₂))]⟩,
       ⟨1, 2, [(-(6 : K))]⟩,
       ⟨1, 4, [((((36 : K) * c₁)) / (c₂))]⟩,
       ⟨1, 2, [((((3 : K) * c₁ * c₁ * s)) / ((2 : K) * c₂ * c₂))]⟩,
       ⟨5, 0, [(1 : K)]⟩,
       ⟨5, 0, [((((3 : K) * c₁ * c₁)) / ((8 : K) * c₂ * c₂)), (((-(9 : K) * (v₃ : K) * c₁ * c₁ * c₁ * s)) / ((32 : K) * c₂ * c₂)), ((((27 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s * s - (27 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s * s)) / ((256 : K) * c₂ * c₂)), (((-(27 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s + (81 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s - (54 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s)) / ((1024 : K) * c₂ * c₂)), ((((81 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s - (486 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s + (891 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s - (486 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s)) / ((16384 : K) * c₂ * c₂))]⟩,
       ⟨3, 1, [((((3 : K) * c₁ * c₁ * c₁)) / ((4 : K) * c₂ * c₂ * c₂)), (((-(9 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s - (12 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ - (9 : K) * c₁ * c₁ * c₁ * c₁ * s)) / ((16 : K) * c₂ * c₂ * c₂)), ((((27 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s + (72 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s + (27 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s + (48 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (72 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s - (144 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / ((128 : K) * c₂ * c₂ * c₂))]⟩,
       ⟨5, 0, [((((3 : K) * c₁ * c₁)) / ((8 : K) * c₂ * c₂))]⟩,
       ⟨3, 1, [(((-(3 : K) * c₁ * c₁ * c₁)) / ((4 : K) * c₂ * c₂ * c₂)), ((((9 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s + (12 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ + (9 : K) * c₁ * c₁ * c₁ * c₁ * s)) / ((16 : K) * c₂ * c₂ * c₂)), (((-(27 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (72 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s - (27 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (48 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (72 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s + (144 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / ((128 : K) * c₂ * c₂ * c₂))]⟩,
       ⟨3, 3, [(((-(9 : K) * c₁ * c₁ * c₁ * c₁)) / ((2 : K) * c₂ * c₂ * c₂ * c₂)), ((((27 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s + (27 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s + (72 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (27 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s)) / ((8 : K) * c₂ * c₂ * c₂ * c₂)), (((-(81 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (162 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (432 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s - (81 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (81 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (432 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s - (576 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (81 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s + (864 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / ((64 : K) * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨3, 3, [(((-(9 : K) * c₁ * c₁ * c₁ * c₁)) / ((2 : K) * c₂ * c₂ * c₂ * c₂)), ((((27 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s + (54 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s + (72 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (27 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s)) / ((8 : K) * c₂ * c₂ * c₂ * c₂)), (((-(81 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (324 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (432 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s - (81 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (324 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (864 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s - (576 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (162 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s + (864 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / ((64 : K) * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 3, [(((-(9 : K) * c₁ * c₁ * c₁ * c₁)) / ((2 : K) * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨3, 4, [((((81 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s + (216 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s)) / ((64 : K) * c₂ * c₂ * c₂)), (((-(243 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s - (972 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (864 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s + (648 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s + (864 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s)) / ((256 : K) * c₂ * c₂ * c₂)), ((((729 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s + (3888 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s + (6480 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s + (3456 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s - (1458 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s - (9720 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s - (19440 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (17280 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s + (729 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s + (3888 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s + (7776 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s + (6912 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s)) / ((2048 : K) * c₂ * c₂ * c₂))]⟩,
       ⟨3, 4, [((((81 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s + (216 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s)) / ((64 : K) * c₂ * c₂ * c₂)), (((-(243 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s - (972 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (864 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s + (648 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s + (864 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s)) / ((256 : K) * c₂ * c₂ * c₂)), ((((729 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s + (3888 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s + (6480 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s + (3456 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s - (1458 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s - (9720 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s - (19440 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (17280 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s + (729 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s + (3888 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s + (7776 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s + (6912 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s)) / ((2048 : K) * c₂ * c₂ * c₂))]⟩,
       ⟨3, 0, [(-(1 : K)), ((((3 : K) * (v₃ : K) * c₁ * s)) / ((4 : K))), (((-(9 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * s * s - (9 : K) * (v₃ : K) * c₁ * c₁ * s * s)) / ((32 : K)))]⟩,
       ⟨1, 0, [(-(1 : K))]⟩,
       ⟨3, 1, [((((9 : K) * (v₃ : K) * c₁ * c₂ * s * s + (24 : K) * (v₃ : K) * c₁ * c₂ * s)) / ((32 : K))), ((((27 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₂ * s * s * s + (72 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₂ * s * s + (36 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₂ * s * s + (96 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₂ * s + (27 : K) * (v₃ : K) * c₁ * c₁ * c₂ * s * s * s + (144 : K) * (v₃ : K) * c₁ * c₁ * c₂ * s * s + (96 : K) * (v₃ : K) * c₁ * c₁ * c₂ * s)) / ((128 : K))), ((((81 : K) * (v₂ : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₂ * s * s * s * s + (216 : K) * (v₂ : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₂ * s * s * s + (216 : K) * (v₂ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₂ * s * s * s + (576 : K) * (v₂ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₂ * s * s + (243 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₂ * s * s * s * s + (1080 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₂ * s * s * s + (576 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₂ * s * s + (144 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₂ * s * s + (384 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₂ * s + (81 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₂ * s * s * s * s + (648 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₂ * s * s * s + (2160 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₂ * s * s + (1920 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₂ * s + (243 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₂ * s * s * s * s + (1296 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₂ * s * s * s + (1440 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₂ * s * s + (768 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₂ * s)) / ((1024 : K)))]⟩,
       ⟨1, 0, [(-(1 : K))]⟩,
       ⟨1, 0, [(-(1 : K))]⟩,
       ⟨3, -1, [(((32 : K)) / ((3 : K) * c₁ * c₂ * s * (v₃ : K) * (((3 : K) * s) + (8 : K)))), (((-(72 : K) * (v₂ : K) * s * s - (192 : K) * (v₂ : K) * s - (96 : K) * (v₃ : K) * s - (256 : K) * (v₃ : K) - (72 : K) * s * s - (384 : K) * s - (256 : K))) / ((3 : K) * c₂ * s * (v₃ : K) * (((3 : K) * s) + (8 : K)) * (((3 : K) * s) + (8 : K)))), ((((81 : K) * (v₂ : K) * (v₂ : K) * c₁ * s * s * s * s + (432 : K) * (v₂ : K) * (v₂ : K) * c₁ * s * s * s + (576 : K) * (v₂ : K) * (v₂ : K) * c₁ * s * s + (216 : K) * (v₂ : K) * (v₃ : K) * c₁ * s * s * s + (1152 : K) * (v₂ : K) * (v₃ : K) * c₁ * s * s + (1536 : K) * (v₂ : K) * (v₃ : K) * c₁ * s + (81 : K) * (v₂ : K) * c₁ * s * s * s * s + (864 : K) * (v₂ : K) * c₁ * s * s * s + (2304 : K) * (v₂ : K) * c₁ * s * s + (1536 : K) * (v₂ : K) * c₁ * s + (144 : K) * (v₃ : K) * (v₃ : K) * c₁ * s * s + (768 : K) * (v₃ : K) * (v₃ : K) * c₁ * s + (1024 : K) * (v₃ : K) * (v₃ : K) * c₁ - (81 : K) * (v₃ : K) * c₁ * s * s * s * s - (432 : K) * (v₃ : K) * c₁ * s * s * s - (432 : K) * (v₃ : K) * c₁ * s * s - (1024 : K) * (v₃ : K) * c₁ - (81 : K) * c₁ * s * s * s * s - (216 : K) * c₁ * s * s * s + (864 : K) * c₁ * s * s + (1536 : K) * c₁ * s)) / ((3 : K) * c₂ * s * (v₃ : K) * (((3 : K) * s) + (8 : K)) * (((3 : K) * s) + (8 : K)) * (((3 : K) * s) + (8 : K))))]⟩,
       ⟨⟨1, 3, [s]⟩, ⟨1, 3, [(-c₁ * s)]⟩, ⟨1, 2, [(((6 : K)) / (c₂))]⟩, ⟨1, 2, [(((-(6 : K) * c₁)) / (c₂))]⟩⟩,
       ⟨⟨3, 0, [(-(1 : K)), ((((3 : K) * (v₃ : K) * c₁ * s)) / ((4 : K))), (((-(9 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * s * s - (9 : K) * (v₃ : K) * c₁ * c₁ * s * s)) / ((32 : K)))]⟩, ⟨3, -3, [(((-(64 : K) * c₂)) / ((9 : K) * (v₃ : K) * (((3 : K) * s) + (8 : K)) * c₁ * c₁ * s * s)), ((((144 : K) * (v₂ : K) * c₂ * s * s + (384 : K) * (v₂ : K) * c₂ * s + (144 : K) * (v₃ : K) * c₂ * s * s + (768 : K) * (v₃ : K) * c₂ * s + (1024 : K) * (v₃ : K) * c₂ + (384 : K) * c₂ * s + (512 : K) * c₂)) / ((9 : K) * c₁ * (v₃ : K) * s * s * (((3 : K) * s) + (8 : K)) * (((3 : K) * s) + (8 : K)))), (((-(162 : K) * (v₂ : K) * (v₂ : K) * c₂ * s * s * s * s - (864 : K) * (v₂ : K) * (v₂ : K) * c₂ * s * s * s - (1152 : K) * (v₂ : K) * (v₂ : K) * c₂ * s * s - (324 : K) * (v₂ : K) * (v₃ : K) * c₂ * s * s * s * s - (2592 : K) * (v₂ : K) * (v₃ : K) * c₂ * s * s * s - (6912 : K) * (v₂ : K) * (v₃ : K) * c₂ * s * s - (6144 : K) * (v₂ : K) * (v₃ : K) * c₂ * s + (162 : K) * (v₂ : K) * c₂ * s * s * s * s - (2304 : K) * (v₂ : K) * c₂ * s * s - (3072 : K) * (v₂ : K) * c₂ * s - (162 : K) * (v₃ : K) * (v₃ : K) * c₂ * s * s * s * s - (1728 : K) * (v₃ : K) * (v₃ : K) * c₂ * s * s * s - (6912 : K) * (v₃ : K) * (v₃ : K) * c₂ * s * s - (12288 : K) * (v₃ : K) * (v₃ : K) * c₂ * s - (8192 : K) * (v₃ : K) * (v₃ : K) * c₂ - (432 : K) * (v₃ : K) * c₂ * s * s * s - (2880 : K) * (v₃ : K) * c₂ * s * s - (6144 : K) * (v₃ : K) * c₂ * s - (4096 : K) * (v₃ : K) * c₂ + (486 : K) * c₂ * s * s * s * s + (3024 : K) * c₂ * s * s * s + (4032 : K) * c₂ * s * s)) / ((9 : K) * (v₃ : K) * s * s * (((3 : K) * s) + (8 : K)) * (((3 : K) * s) + (8 : K)) * (((3 : K) * s) + (8 : K))))]⟩, ⟨3, 2, [((((3 : K) * c₁ * s)) / ((2 : K) * c₂ * c₂)), ((((3 : K) * (v₃ : K) * c₁ * c₁ * s)) / ((2 : K) * c₂ * c₂)), ((((3 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * s - (3 : K) * (v₃ : K) * c₁ * c₁ * c₁ * s)) / ((4 : K) * c₂ * c₂))]⟩, ⟨3, -1, [(((32 : K)) / ((3 : K) * c₁ * c₂ * s * (v₃ : K) * (((3 : K) * s) + (8 : K)))), (((-(72 : K) * (v₂ : K) * s * s - (192 : K) * (v₂ : K) * s - (96 : K) * (v₃ : K) * s - (256 : K) * (v₃ : K) - (72 : K) * s * s - (384 : K) * s - (256 : K))) / ((3 : K) * c₂ * s * (v₃ : K) * (((3 : K) * s) + (8 : K)) * (((3 : K) * s) + (8 : K)))), ((((81 : K) * (v₂ : K) * (v₂ : K) * c₁ * s * s * s * s + (432 : K) * (v₂ : K) * (v₂ : K) * c₁ * s * s * s + (576 : K) * (v₂ : K) * (v₂ : K) * c₁ * s * s + (216 : K) * (v₂ : K) * (v₃ : K) * c₁ * s * s * s + (1152 : K) * (v₂ : K) * (v₃ : K) * c₁ * s * s + (1536 : K) * (v₂ : K) * (v₃ : K) * c₁ * s + (81 : K) * (v₂ : K) * c₁ * s * s * s * s + (864 : K) * (v₂ : K) * c₁ * s * s * s + (2304 : K) * (v₂ : K) * c₁ * s * s + (1536 : K) * (v₂ : K) * c₁ * s + (144 : K) * (v₃ : K) * (v₃ : K) * c₁ * s * s + (768 : K) * (v₃ : K) * (v₃ : K) * c₁ * s + (1024 : K) * (v₃ : K) * (v₃ : K) * c₁ - (81 : K) * (v₃ : K) * c₁ * s * s * s * s - (432 : K) * (v₃ : K) * c₁ * s * s * s - (432 : K) * (v₃ : K) * c₁ * s * s - (1024 : K) * (v₃ : K) * c₁ - (81 : K) * c₁ * s * s * s * s - (216 : K) * c₁ * s * s * s + (864 : K) * c₁ * s * s + (1536 : K) * c₁ * s)) / ((3 : K) * c₂ * s * (v₃ : K) * (((3 : K) * s) + (8 : K)) * (((3 : K) * s) + (8 : K)) * (((3 : K) * s) + (8 : K))))]⟩⟩,
       ⟨⟨1, 0, [(-(1 : K))]⟩, ⟨1, -1, [(((-(3 : K) * c₁)) / ((16 : K)))]⟩, ⟨1, 2, [((((9 : K) * (v₃ : K) * c₁ * c₁ * s * s + (24 : K) * (v₃ : K) * c₁ * c₁ * s)) / ((16 : K) * c₂))]⟩, ⟨1, 1, [((((27 : K) * (v₃ : K) * c₁ * c₁ * c₁ * s * s + (72 : K) * (v₃ : K) * c₁ * c₁ * c₁ * s)) / ((256 : K) * c₂))]⟩⟩⟩ := by
  dsimp (config := { zeta := true, beta := true, iota := true, proj := true }) only [B1StepStgCond]
  try generalize h__d3 : (((3 : K) * s * (v₂ : K)) - ((3 : K) * s * (v₃ : K)) + ((3 : K) * s) - ((64 : K) * (v₃ : K))) = d__3 at *
  try generalize h__d5 : (((9 : K) * s * (v₂ : K)) - ((3 : K) * s * (v₃ : K)) + ((9 : K) * s) - ((8 : K) * (v₃ : K))) = d__5 at *
  try generalize h__d2 : (((3 : K) * s) + (8 : K)) = d__2 at *
  try generalize h__d4 : (((5 : K) * s) - (4 : K)) = d__4 at *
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
      ⟨by b1_om, by b1_om, by b1_om, by b1_zto, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (27 : K) ≠ 0)) hs) hv_nz1) hs_nz1) hc1) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (64 : K) ≠ 0)) hc2) hc2) hc2))⟩, by b1_jp,
      (by b1_om), by b1_jp⟩,
     ⟨⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (9 : K) ≠ 0)) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (2 : K) ≠ 0)) hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (9 : K) ≠ 0)) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (2 : K) ≠ 0)) hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (9 : K) ≠ 0)) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (2 : K) ≠ 0)) hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (by norm_num : (-1 : K) ≠ 0), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (by norm_num : (-1 : K) ≠ 0), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (3 : K) ≠ 0)) hc1) hc2) hs) hv_nz1) hs_nz1) ((by norm_num : (32 : K) ≠ 0))), by b1_om, by b1_om, by b1_eq⟩,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp⟩⟩

set_option linter.unusedVariables false in
set_option maxHeartbeats 6000000 in
private theorem cHD3_Bm_lt1_L2_cond {K : Type u} [Field K] [CharZero K]
    (v₁ v₂ v₃ : ℤ) {c₁ c₂ s : K}
    (hc1 : c₁ ≠ 0) (hc2 : c₂ ≠ 0) (hs : s ≠ 0)
    (hv1 : v₁ = 2 * v₃ - 1)
    (hv2 : v₂ ≤ -2)
    (hv3 : v₃ ≤ -1)
    (hcmp : v₂ - v₃ + 1 < 0)
    (hv_nz1 : (v₃ : K) ≠ 0)
    (hs_nz1 : (((3 : K) * s) + (8 : K)) ≠ 0)
    (hs_nz2 : (((3 : K) * s * (v₂ : K)) - ((3 : K) * s * (v₃ : K)) + ((3 : K) * s) - ((64 : K) * (v₃ : K))) ≠ 0)
    (hs_nz3 : (((5 : K) * s) - (4 : K)) ≠ 0)
    (hs_nz4 : (((9 : K) * s * (v₂ : K)) - ((3 : K) * s * (v₃ : K)) + ((9 : K) * s) - ((8 : K) * (v₃ : K))) ≠ 0) :
    B1StepStgCond ⟨.XE (.TL), .XR, .XE (.TL), .XL, .XL, .XE (.TR), .XL, .XR, .XL, .XR, .XL, .XR, .XR, .XE (.TE 2), .XL, .XE (.TE 2)⟩ (2 * v₃ - 1) (v₂) (v₃) (c₁) c₂
      ⟨(-v₃), (v₁ + v₂ - v₃ + 2), (-2 * v₂ - 1), (v₁ - v₂)⟩ ⟨(-v₃), (v₁ + v₂ - v₃ + 2), (-v₁ - 2 * v₂ + v₃ - 2), (-v₂ + v₃ - 1)⟩ ⟨(-v₁ - 1), 0, (-v₂), (v₁ - v₂)⟩
      ⟨⟨3, 0, [(-(1 : K)), ((v₃ : K) * c₁), (((-(v₃ : K) * (v₃ : K) * c₁ * c₁ - (v₃ : K) * c₁ * c₁)) / ((2 : K)))]⟩, ⟨3, -1, [(((-c₂)) / ((2 : K))), ((((v₂ : K) * c₁ * c₂ - (2 : K) * (v₃ : K) * c₁ * c₂)) / ((2 : K))), (((-(v₂ : K) * (v₂ : K) * c₁ * c₁ * c₂ + (4 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₂ + (v₂ : K) * c₁ * c₁ * c₂ - (7 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₂ - (3 : K) * (v₃ : K) * c₁ * c₁ * c₂ + (2 : K) * c₁ * c₁ * c₂)) / ((4 : K)))]⟩, ⟨3, 1, [(((-c₁)) / (c₂ * c₂))]⟩, ⟨3, 0, [(((-c₁)) / ((2 : K) * c₂)), ((((v₂ : K) * c₁ * c₁ - (3 : K) * (v₃ : K) * c₁ * c₁ + c₁ * c₁)) / ((2 : K) * c₂)), (((-(v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ + (6 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ - (v₂ : K) * c₁ * c₁ * c₁ - (12 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ + (4 : K) * (v₃ : K) * c₁ * c₁ * c₁)) / ((4 : K) * c₂))]⟩⟩
      ⟨⟨3, 0, [(-(1 : K)), ((((3 : K) * (v₃ : K) * c₁ * s)) / ((4 : K))), (((-(9 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * s * s - (9 : K) * (v₃ : K) * c₁ * c₁ * s * s)) / ((32 : K)))]⟩, ⟨3, -3, [(((-(64 : K) * c₂)) / ((9 : K) * (v₃ : K) * (((3 : K) * s) + (8 : K)) * c₁ * c₁ * s * s)), ((((144 : K) * (v₂ : K) * c₂ * s * s + (384 : K) * (v₂ : K) * c₂ * s + (144 : K) * (v₃ : K) * c₂ * s * s + (768 : K) * (v₃ : K) * c₂ * s + (1024 : K) * (v₃ : K) * c₂ + (384 : K) * c₂ * s + (512 : K) * c₂)) / ((9 : K) * c₁ * (v₃ : K) * s * s * (((3 : K) * s) + (8 : K)) * (((3 : K) * s) + (8 : K)))), (((-(162 : K) * (v₂ : K) * (v₂ : K) * c₂ * s * s * s * s - (864 : K) * (v₂ : K) * (v₂ : K) * c₂ * s * s * s - (1152 : K) * (v₂ : K) * (v₂ : K) * c₂ * s * s - (324 : K) * (v₂ : K) * (v₃ : K) * c₂ * s * s * s * s - (2592 : K) * (v₂ : K) * (v₃ : K) * c₂ * s * s * s - (6912 : K) * (v₂ : K) * (v₃ : K) * c₂ * s * s - (6144 : K) * (v₂ : K) * (v₃ : K) * c₂ * s + (162 : K) * (v₂ : K) * c₂ * s * s * s * s - (2304 : K) * (v₂ : K) * c₂ * s * s - (3072 : K) * (v₂ : K) * c₂ * s - (162 : K) * (v₃ : K) * (v₃ : K) * c₂ * s * s * s * s - (1728 : K) * (v₃ : K) * (v₃ : K) * c₂ * s * s * s - (6912 : K) * (v₃ : K) * (v₃ : K) * c₂ * s * s - (12288 : K) * (v₃ : K) * (v₃ : K) * c₂ * s - (8192 : K) * (v₃ : K) * (v₃ : K) * c₂ - (432 : K) * (v₃ : K) * c₂ * s * s * s - (2880 : K) * (v₃ : K) * c₂ * s * s - (6144 : K) * (v₃ : K) * c₂ * s - (4096 : K) * (v₃ : K) * c₂ + (486 : K) * c₂ * s * s * s * s + (3024 : K) * c₂ * s * s * s + (4032 : K) * c₂ * s * s)) / ((9 : K) * (v₃ : K) * s * s * (((3 : K) * s) + (8 : K)) * (((3 : K) * s) + (8 : K)) * (((3 : K) * s) + (8 : K))))]⟩, ⟨3, 2, [((((3 : K) * c₁ * s)) / ((2 : K) * c₂ * c₂)), ((((3 : K) * (v₃ : K) * c₁ * c₁ * s)) / ((2 : K) * c₂ * c₂)), ((((3 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * s - (3 : K) * (v₃ : K) * c₁ * c₁ * c₁ * s)) / ((4 : K) * c₂ * c₂))]⟩, ⟨3, -1, [(((32 : K)) / ((3 : K) * c₁ * c₂ * s * (v₃ : K) * (((3 : K) * s) + (8 : K)))), (((-(72 : K) * (v₂ : K) * s * s - (192 : K) * (v₂ : K) * s - (96 : K) * (v₃ : K) * s - (256 : K) * (v₃ : K) - (72 : K) * s * s - (384 : K) * s - (256 : K))) / ((3 : K) * c₂ * s * (v₃ : K) * (((3 : K) * s) + (8 : K)) * (((3 : K) * s) + (8 : K)))), ((((81 : K) * (v₂ : K) * (v₂ : K) * c₁ * s * s * s * s + (432 : K) * (v₂ : K) * (v₂ : K) * c₁ * s * s * s + (576 : K) * (v₂ : K) * (v₂ : K) * c₁ * s * s + (216 : K) * (v₂ : K) * (v₃ : K) * c₁ * s * s * s + (1152 : K) * (v₂ : K) * (v₃ : K) * c₁ * s * s + (1536 : K) * (v₂ : K) * (v₃ : K) * c₁ * s + (81 : K) * (v₂ : K) * c₁ * s * s * s * s + (864 : K) * (v₂ : K) * c₁ * s * s * s + (2304 : K) * (v₂ : K) * c₁ * s * s + (1536 : K) * (v₂ : K) * c₁ * s + (144 : K) * (v₃ : K) * (v₃ : K) * c₁ * s * s + (768 : K) * (v₃ : K) * (v₃ : K) * c₁ * s + (1024 : K) * (v₃ : K) * (v₃ : K) * c₁ - (81 : K) * (v₃ : K) * c₁ * s * s * s * s - (432 : K) * (v₃ : K) * c₁ * s * s * s - (432 : K) * (v₃ : K) * c₁ * s * s - (1024 : K) * (v₃ : K) * c₁ - (81 : K) * c₁ * s * s * s * s - (216 : K) * c₁ * s * s * s + (864 : K) * c₁ * s * s + (1536 : K) * c₁ * s)) / ((3 : K) * c₂ * s * (v₃ : K) * (((3 : K) * s) + (8 : K)) * (((3 : K) * s) + (8 : K)) * (((3 : K) * s) + (8 : K))))]⟩⟩
      ⟨⟨5, 1, [(3 : K)]⟩, ⟨3, 1, [(-c₁)]⟩, ⟨5, 0, [(((2 : K)) / (c₂))]⟩, ⟨3, 0, [(((-(2 : K) * c₁)) / ((3 : K) * c₂))]⟩⟩
      ⟨(-v₃), (v₁ - v₃ + 1), (-v₁ - 2 * v₂ + v₃ - 2), (-2 * v₂ + v₃ - 2)⟩ ⟨(-v₃), (v₁ + v₂ - v₃ + 2), (-3 * v₂ - 2), (v₁ - 2 * v₂ - 1)⟩ ⟨(v₂ - v₃ + 1), (v₂ + 1), 1, v₃⟩
      ⟨⟨3, 0, [((c₁) / ((2 : K) * c₂)), (((-(v₂ : K) * c₁ * c₁ + (2 : K) * (v₃ : K) * c₁ * c₁ - c₁ * c₁)) / ((2 : K) * c₂)), ((((v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ - (4 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ + (v₂ : K) * c₁ * c₁ * c₁ + (7 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ - (v₃ : K) * c₁ * c₁ * c₁)) / ((4 : K) * c₂))]⟩,
       ⟨3, -1, [(((-(32 : K))) / ((3 : K) * c₁ * c₂ * s * (v₃ : K) * (((3 : K) * s) + (8 : K)))), ((((72 : K) * (v₂ : K) * s * s + (192 : K) * (v₂ : K) * s + (72 : K) * (v₃ : K) * s * s + (288 : K) * (v₃ : K) * s + (256 : K) * (v₃ : K) + (72 : K) * s * s + (384 : K) * s + (256 : K))) / ((3 : K) * c₂ * s * (v₃ : K) * (((3 : K) * s) + (8 : K)) * (((3 : K) * s) + (8 : K)))), (((-(81 : K) * (v₂ : K) * (v₂ : K) * c₁ * s * s * s * s - (432 : K) * (v₂ : K) * (v₂ : K) * c₁ * s * s * s - (576 : K) * (v₂ : K) * (v₂ : K) * c₁ * s * s - (162 : K) * (v₂ : K) * (v₃ : K) * c₁ * s * s * s * s - (1080 : K) * (v₂ : K) * (v₃ : K) * c₁ * s * s * s - (2304 : K) * (v₂ : K) * (v₃ : K) * c₁ * s * s - (1536 : K) * (v₂ : K) * (v₃ : K) * c₁ * s - (81 : K) * (v₂ : K) * c₁ * s * s * s * s - (864 : K) * (v₂ : K) * c₁ * s * s * s - (2304 : K) * (v₂ : K) * c₁ * s * s - (1536 : K) * (v₂ : K) * c₁ * s - (81 : K) * (v₃ : K) * (v₃ : K) * c₁ * s * s * s * s - (648 : K) * (v₃ : K) * (v₃ : K) * c₁ * s * s * s - (1872 : K) * (v₃ : K) * (v₃ : K) * c₁ * s * s - (2304 : K) * (v₃ : K) * (v₃ : K) * c₁ * s - (1024 : K) * (v₃ : K) * (v₃ : K) * c₁ - (162 : K) * (v₃ : K) * c₁ * s * s * s * s - (1296 : K) * (v₃ : K) * c₁ * s * s * s - (3024 : K) * (v₃ : K) * c₁ * s * s - (1536 : K) * (v₃ : K) * c₁ * s + (1024 : K) * (v₃ : K) * c₁ + (81 : K) * c₁ * s * s * s * s + (216 : K) * c₁ * s * s * s - (864 : K) * c₁ * s * s - (1536 : K) * c₁ * s)) / ((3 : K) * c₂ * s * (v₃ : K) * (((3 : K) * s) + (8 : K)) * (((3 : K) * s) + (8 : K)) * (((3 : K) * s) + (8 : K))))]⟩,
       ⟨3, 1, [(((-(2 : K) * c₁)) / (c₂))]⟩,
       ⟨3, 0, [(1 : K), (((-(3 : K) * (v₃ : K) * c₁ * s - (4 : K) * (v₃ : K) * c₁)) / ((4 : K))), ((((9 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * s * s + (24 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * s + (16 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ + (9 : K) * (v₃ : K) * c₁ * c₁ * s * s + (16 : K) * (v₃ : K) * c₁ * c₁)) / ((32 : K)))]⟩,
       ⟨3, 2, [(((-(3 : K) * c₁)) / (c₂ * c₂)), ((((3 : K) * c₁ * c₁ * s)) / ((2 : K) * c₂ * c₂))]⟩,
       ⟨3, 2, [(((c₁ * c₁ * s)) / (c₂ * c₂ * c₂))]⟩,
       ⟨3, 0, [(((-c₁)) / (c₂ * c₂)), ((((2 : K) * (v₂ : K) * c₁ * c₁ - (6 : K) * (v₃ : K) * c₁ * c₁ + c₁ * c₁ * s + (2 : K) * c₁ * c₁)) / ((2 : K) * c₂ * c₂)), (((-(v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ + (6 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ - (v₂ : K) * c₁ * c₁ * c₁ * s - (v₂ : K) * c₁ * c₁ * c₁ - (12 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ + (3 : K) * (v₃ : K) * c₁ * c₁ * c₁ * s + (4 : K) * (v₃ : K) * c₁ * c₁ * c₁)) / ((2 : K) * c₂ * c₂))]⟩,
       ⟨3, -1, [(((-(64 : K))) / ((9 : K) * s * (v₃ : K) * (((3 : K) * s) + (8 : K)) * c₂ * c₂)), ((((144 : K) * (v₂ : K) * c₁ * s * s + (384 : K) * (v₂ : K) * c₁ * s + (192 : K) * (v₃ : K) * c₁ * s + (512 : K) * (v₃ : K) * c₁ + (144 : K) * c₁ * s * s + (768 : K) * c₁ * s + (512 : K) * c₁)) / ((9 : K) * s * (v₃ : K) * c₂ * c₂ * (((3 : K) * s) + (8 : K)) * (((3 : K) * s) + (8 : K)))), (((-(162 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * s * s * s * s - (864 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * s * s * s - (1152 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * s * s - (432 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * s * s * s - (2304 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * s * s - (3072 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * s - (162 : K) * (v₂ : K) * c₁ * c₁ * s * s * s * s - (1728 : K) * (v₂ : K) * c₁ * c₁ * s * s * s - (4608 : K) * (v₂ : K) * c₁ * c₁ * s * s - (3072 : K) * (v₂ : K) * c₁ * c₁ * s - (288 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * s * s - (1536 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * s - (2048 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ + (162 : K) * (v₃ : K) * c₁ * c₁ * s * s * s * s + (864 : K) * (v₃ : K) * c₁ * c₁ * s * s * s + (864 : K) * (v₃ : K) * c₁ * c₁ * s * s + (2048 : K) * (v₃ : K) * c₁ * c₁ + (162 : K) * c₁ * c₁ * s * s * s * s + (432 : K) * c₁ * c₁ * s * s * s - (1728 : K) * c₁ * c₁ * s * s - (3072 : K) * c₁ * c₁ * s)) / ((9 : K) * s * (v₃ : K) * c₂ * c₂ * (((3 : K) * s) + (8 : K)) * (((3 : K) * s) + (8 : K)) * (((3 : K) * s) + (8 : K))))]⟩,
       ⟨3, 1, [(((-(3 : K) * c₁)) / ((2 : K) * c₂)), ((((12 : K) * (v₂ : K) * c₁ * c₁ + (9 : K) * (v₃ : K) * c₁ * c₁ * s - (24 : K) * (v₃ : K) * c₁ * c₁ + (12 : K) * c₁ * c₁)) / ((8 : K) * c₂)), (((-(48 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ - (72 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * s + (192 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ - (48 : K) * (v₂ : K) * c₁ * c₁ * c₁ - (27 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * s * s + (144 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * s - (336 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ - (27 : K) * (v₃ : K) * c₁ * c₁ * c₁ * s * s - (72 : K) * (v₃ : K) * c₁ * c₁ * c₁ * s + (48 : K) * (v₃ : K) * c₁ * c₁ * c₁)) / ((64 : K) * c₂))]⟩,
       ⟨3, 0, [((((32 : K) * c₁)) / ((3 : K) * s * (v₃ : K) * (((3 : K) * s) + (8 : K)) * c₂ * c₂ * c₂)), (((-(72 : K) * (v₂ : K) * c₁ * c₁ * s * s - (288 : K) * (v₂ : K) * c₁ * c₁ * s - (256 : K) * (v₂ : K) * c₁ * c₁ + (192 : K) * (v₃ : K) * c₁ * c₁ * s + (512 : K) * (v₃ : K) * c₁ * c₁ - (72 : K) * c₁ * c₁ * s * s - (480 : K) * c₁ * c₁ * s - (512 : K) * c₁ * c₁)) / ((3 : K) * s * (v₃ : K) * (((3 : K) * s) + (8 : K)) * (((3 : K) * s) + (8 : K)) * c₂ * c₂ * c₂)), ((((81 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * s * s * s * s + (648 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * s * s * s + (1872 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * s * s + (2304 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * s + (1024 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ - (432 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * s * s * s - (2880 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * s * s - (6144 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * s - (4096 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ + (81 : K) * (v₂ : K) * c₁ * c₁ * c₁ * s * s * s * s + (1296 : K) * (v₂ : K) * c₁ * c₁ * c₁ * s * s * s + (5328 : K) * (v₂ : K) * c₁ * c₁ * c₁ * s * s + (7680 : K) * (v₂ : K) * c₁ * c₁ * c₁ * s + (3072 : K) * (v₂ : K) * c₁ * c₁ * c₁ + (1008 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * s * s + (5376 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * s + (7168 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ - (81 : K) * (v₃ : K) * c₁ * c₁ * c₁ * s * s * s * s - (1080 : K) * (v₃ : K) * c₁ * c₁ * c₁ * s * s * s - (5904 : K) * (v₃ : K) * c₁ * c₁ * c₁ * s * s - (13056 : K) * (v₃ : K) * c₁ * c₁ * c₁ * s - (9216 : K) * (v₃ : K) * c₁ * c₁ * c₁ - (81 : K) * c₁ * c₁ * c₁ * s * s * s * s + (2592 : K) * c₁ * c₁ * c₁ * s * s + (5376 : K) * c₁ * c₁ * c₁ * s + (2048 : K) * c₁ * c₁ * c₁)) / ((3 : K) * s * (v₃ : K) * c₂ * c₂ * c₂ * (((3 : K) * s) + (8 : K)) * (((3 : K) * s) + (8 : K)) * (((3 : K) * s) + (8 : K))))]⟩,
       ⟨3, -2, [(((-(32 : K))) / ((9 : K) * c₂ * s * (v₃ : K) * (((3 : K) * s) + (8 : K)))), ((((72 : K) * (v₂ : K) * c₁ * s * s + (288 : K) * (v₂ : K) * c₁ * s + (256 : K) * (v₂ : K) * c₁ + (72 : K) * (v₃ : K) * c₁ * s * s + (96 : K) * (v₃ : K) * c₁ * s - (256 : K) * (v₃ : K) * c₁ + (72 : K) * c₁ * s * s + (384 : K) * c₁ * s + (256 : K) * c₁)) / ((9 : K) * c₂ * s * (v₃ : K) * (((3 : K) * s) + (8 : K)) * (((3 : K) * s) + (8 : K)))), (((-(81 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * s * s * s * s - (648 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * s * s * s - (1872 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * s * s - (2304 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * s - (1024 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ - (162 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * s * s * s * s - (864 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * s * s * s - (864 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * s * s + (1536 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * s + (2048 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ - (81 : K) * (v₂ : K) * c₁ * c₁ * s * s * s * s - (1080 : K) * (v₂ : K) * c₁ * c₁ * s * s * s - (3888 : K) * (v₂ : K) * c₁ * c₁ * s * s - (4608 : K) * (v₂ : K) * c₁ * c₁ * s - (1024 : K) * (v₂ : K) * c₁ * c₁ - (81 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * s * s * s * s - (216 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * s * s * s - (1536 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * s - (4096 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ - (162 : K) * (v₃ : K) * c₁ * c₁ * s * s * s * s - (864 : K) * (v₃ : K) * c₁ * c₁ * s * s * s + (3840 : K) * (v₃ : K) * c₁ * c₁ * s + (2048 : K) * (v₃ : K) * c₁ * c₁ + (81 : K) * c₁ * c₁ * s * s * s * s + (216 : K) * c₁ * c₁ * s * s * s - (576 : K) * c₁ * c₁ * s * s + (2048 : K) * c₁ * c₁)) / ((9 : K) * c₂ * s * (v₃ : K) * (((3 : K) * s) + (8 : K)) * (((3 : K) * s) + (8 : K)) * (((3 : K) * s) + (8 : K))))]⟩,
       ⟨3, 0, [(((-(32 : K))) / ((3 : K) * c₂ * s * (v₃ : K) * (((3 : K) * s) + (8 : K)))), ((((72 : K) * (v₂ : K) * c₁ * s * s + (192 : K) * (v₂ : K) * c₁ * s + (72 : K) * (v₃ : K) * c₁ * s * s + (384 : K) * (v₃ : K) * c₁ * s + (512 : K) * (v₃ : K) * c₁ + (72 : K) * c₁ * s * s + (384 : K) * c₁ * s + (256 : K) * c₁)) / ((3 : K) * c₂ * s * (v₃ : K) * (((3 : K) * s) + (8 : K)) * (((3 : K) * s) + (8 : K)))), (((-(81 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * s * s * s * s - (432 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * s * s * s - (576 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * s * s - (162 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * s * s * s * s - (1296 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * s * s * s - (3456 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * s * s - (3072 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * s - (81 : K) * (v₂ : K) * c₁ * c₁ * s * s * s * s - (864 : K) * (v₂ : K) * c₁ * c₁ * s * s * s - (2304 : K) * (v₂ : K) * c₁ * c₁ * s * s - (1536 : K) * (v₂ : K) * c₁ * c₁ * s - (81 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * s * s * s * s - (864 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * s * s * s - (3456 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * s * s - (6144 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * s - (4096 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ - (162 : K) * (v₃ : K) * c₁ * c₁ * s * s * s * s - (1512 : K) * (v₃ : K) * c₁ * c₁ * s * s * s - (4896 : K) * (v₃ : K) * c₁ * c₁ * s * s - (6144 : K) * (v₃ : K) * c₁ * c₁ * s - (2048 : K) * (v₃ : K) * c₁ * c₁ + (81 : K) * c₁ * c₁ * s * s * s * s + (216 : K) * c₁ * c₁ * s * s * s - (864 : K) * c₁ * c₁ * s * s - (1536 : K) * c₁ * c₁ * s)) / ((3 : K) * c₂ * s * (v₃ : K) * (((3 : K) * s) + (8 : K)) * (((3 : K) * s) + (8 : K)) * (((3 : K) * s) + (8 : K))))]⟩,
       ⟨3, -2, [(((-(32 : K))) / ((3 : K) * c₁ * (v₃ : K) * (((3 : K) * s) + (8 : K)) * s * s)), ((((72 : K) * (v₂ : K) * s * s + (288 : K) * (v₂ : K) * s + (256 : K) * (v₂ : K) + (72 : K) * (v₃ : K) * s * s + (96 : K) * (v₃ : K) * s - (256 : K) * (v₃ : K) - (48 : K) * s * s + (160 : K) * s + (512 : K))) / ((3 : K) * (v₃ : K) * s * s * (((3 : K) * s) + (8 : K)) * (((3 : K) * s) + (8 : K)))), (((-(81 : K) * (v₂ : K) * (v₂ : K) * c₁ * s * s * s * s - (648 : K) * (v₂ : K) * (v₂ : K) * c₁ * s * s * s - (1872 : K) * (v₂ : K) * (v₂ : K) * c₁ * s * s - (2304 : K) * (v₂ : K) * (v₂ : K) * c₁ * s - (1024 : K) * (v₂ : K) * (v₂ : K) * c₁ - (162 : K) * (v₂ : K) * (v₃ : K) * c₁ * s * s * s * s - (864 : K) * (v₂ : K) * (v₃ : K) * c₁ * s * s * s - (864 : K) * (v₂ : K) * (v₃ : K) * c₁ * s * s + (1536 : K) * (v₂ : K) * (v₃ : K) * c₁ * s + (2048 : K) * (v₂ : K) * (v₃ : K) * c₁ + (189 : K) * (v₂ : K) * c₁ * s * s * s * s + (504 : K) * (v₂ : K) * c₁ * s * s * s - (1488 : K) * (v₂ : K) * c₁ * s * s - (5120 : K) * (v₂ : K) * c₁ * s - (3072 : K) * (v₂ : K) * c₁ - (81 : K) * (v₃ : K) * (v₃ : K) * c₁ * s * s * s * s - (216 : K) * (v₃ : K) * (v₃ : K) * c₁ * s * s * s - (1536 : K) * (v₃ : K) * (v₃ : K) * c₁ * s - (4096 : K) * (v₃ : K) * (v₃ : K) * c₁ + (108 : K) * (v₃ : K) * c₁ * s * s * s * s - (864 : K) * (v₃ : K) * c₁ * s * s + (1280 : K) * (v₃ : K) * c₁ * s + (4096 : K) * (v₃ : K) * c₁ + (351 : K) * c₁ * s * s * s * s + (2376 : K) * c₁ * s * s * s + (3360 : K) * c₁ * s * s - (1280 : K) * c₁ * s - (2048 : K) * c₁)) / ((3 : K) * (v₃ : K) * s * s * (((3 : K) * s) + (8 : K)) * (((3 : K) * s) + (8 : K)) * (((3 : K) * s) + (8 : K))))]⟩,
       ⟨3, 0, [((((32 : K) * c₁)) / ((3 : K) * s * (v₃ : K) * (((3 : K) * s) + (8 : K)) * c₂ * c₂ * c₂)), (((-(72 : K) * (v₂ : K) * c₁ * c₁ * s * s - (288 : K) * (v₂ : K) * c₁ * c₁ * s - (256 : K) * (v₂ : K) * c₁ * c₁ - (72 : K) * (v₃ : K) * c₁ * c₁ * s * s - (96 : K) * (v₃ : K) * c₁ * c₁ * s + (256 : K) * (v₃ : K) * c₁ * c₁ - (72 : K) * c₁ * c₁ * s * s - (480 : K) * c₁ * c₁ * s - (512 : K) * c₁ * c₁)) / ((3 : K) * s * (v₃ : K) * (((3 : K) * s) + (8 : K)) * (((3 : K) * s) + (8 : K)) * c₂ * c₂ * c₂)), ((((81 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * s * s * s * s + (648 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * s * s * s + (1872 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * s * s + (2304 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * s + (1024 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ + (162 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * s * s * s * s + (864 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * s * s * s + (864 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * s * s - (1536 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * s - (2048 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ + (81 : K) * (v₂ : K) * c₁ * c₁ * c₁ * s * s * s * s + (1296 : K) * (v₂ : K) * c₁ * c₁ * c₁ * s * s * s + (5328 : K) * (v₂ : K) * c₁ * c₁ * c₁ * s * s + (7680 : K) * (v₂ : K) * c₁ * c₁ * c₁ * s + (3072 : K) * (v₂ : K) * c₁ * c₁ * c₁ + (81 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * s * s * s * s + (216 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * s * s * s + (1536 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * s + (4096 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ + (162 : K) * (v₃ : K) * c₁ * c₁ * c₁ * s * s * s * s + (1080 : K) * (v₃ : K) * c₁ * c₁ * c₁ * s * s * s + (864 : K) * (v₃ : K) * c₁ * c₁ * c₁ * s * s - (3840 : K) * (v₃ : K) * c₁ * c₁ * c₁ * s - (4096 : K) * (v₃ : K) * c₁ * c₁ * c₁ - (81 : K) * c₁ * c₁ * c₁ * s * s * s * s + (2592 : K) * c₁ * c₁ * c₁ * s * s + (5376 : K) * c₁ * c₁ * c₁ * s + (2048 : K) * c₁ * c₁ * c₁)) / ((3 : K) * s * (v₃ : K) * c₂ * c₂ * c₂ * (((3 : K) * s) + (8 : K)) * (((3 : K) * s) + (8 : K)) * (((3 : K) * s) + (8 : K))))]⟩,
       ⟨3, -1, [((c₂) / ((2 : K))), (((-(4 : K) * (v₂ : K) * c₁ * c₂ - (3 : K) * (v₃ : K) * c₁ * c₂ * s + (8 : K) * (v₃ : K) * c₁ * c₂)) / ((8 : K))), ((((16 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₂ + (24 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₂ * s - (64 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₂ - (16 : K) * (v₂ : K) * c₁ * c₁ * c₂ + (9 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₂ * s * s - (48 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₂ * s + (112 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₂ + (9 : K) * (v₃ : K) * c₁ * c₁ * c₂ * s * s + (48 : K) * (v₃ : K) * c₁ * c₁ * c₂ - (32 : K) * c₁ * c₁ * c₂)) / ((64 : K)))]⟩,
       ⟨3, 1, [(((-(3 : K) * c₁)) / ((2 : K) * c₂)), ((((3 : K) * (v₂ : K) * c₁ * c₁ - (9 : K) * (v₃ : K) * c₁ * c₁ + (3 : K) * c₁ * c₁)) / ((2 : K) * c₂)), (((-(3 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ + (18 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ - (3 : K) * (v₂ : K) * c₁ * c₁ * c₁ - (36 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ + (12 : K) * (v₃ : K) * c₁ * c₁ * c₁)) / ((4 : K) * c₂))]⟩,
       ⟨3, -2, [(((c₂ * c₂ * c₂)) / (s * c₁ * c₁)), ((((5 : K) * c₂ * c₂ * c₂)) / ((4 : K) * c₁)), (((c₂ * c₂ * c₂)) / ((2 : K)))]⟩,
       ⟨3, -1, [(((64 : K)) / ((9 : K) * c₁ * s * (v₃ : K) * (((3 : K) * s) + (8 : K)))), (((-(144 : K) * (v₂ : K) * s * s - (192 : K) * (v₂ : K) * s + (512 : K) * (v₂ : K) - (768 : K) * (v₃ : K) * s - (2048 : K) * (v₃ : K) - (144 : K) * s * s - (576 : K) * s)) / ((9 : K) * s * (v₃ : K) * (((3 : K) * s) + (8 : K)) * (((3 : K) * s) + (8 : K)))), ((((162 : K) * (v₂ : K) * (v₂ : K) * c₁ * s * s * s * s + (432 : K) * (v₂ : K) * (v₂ : K) * c₁ * s * s * s - (864 : K) * (v₂ : K) * (v₂ : K) * c₁ * s * s - (1536 : K) * (v₂ : K) * (v₂ : K) * c₁ * s + (2048 : K) * (v₂ : K) * (v₂ : K) * c₁ + (1728 : K) * (v₂ : K) * (v₃ : K) * c₁ * s * s * s + (6912 : K) * (v₂ : K) * (v₃ : K) * c₁ * s * s - (16384 : K) * (v₂ : K) * (v₃ : K) * c₁ + (162 : K) * (v₂ : K) * c₁ * s * s * s * s + (864 : K) * (v₂ : K) * c₁ * s * s * s - (288 : K) * (v₂ : K) * c₁ * s * s - (3072 : K) * (v₂ : K) * c₁ * s + (2048 : K) * (v₂ : K) * c₁ + (3744 : K) * (v₃ : K) * (v₃ : K) * c₁ * s * s + (19968 : K) * (v₃ : K) * (v₃ : K) * c₁ * s + (26624 : K) * (v₃ : K) * (v₃ : K) * c₁ - (162 : K) * (v₃ : K) * c₁ * s * s * s * s + (432 : K) * (v₃ : K) * c₁ * s * s * s + (6624 : K) * (v₃ : K) * c₁ * s * s + (7680 : K) * (v₃ : K) * c₁ * s - (10240 : K) * (v₃ : K) * c₁ - (162 : K) * c₁ * s * s * s * s - (864 : K) * c₁ * s * s * s - (1152 : K) * c₁ * s * s - (1536 : K) * c₁ * s)) / ((9 : K) * s * (v₃ : K) * (((3 : K) * s) + (8 : K)) * (((3 : K) * s) + (8 : K)) * (((3 : K) * s) + (8 : K))))]⟩,
       ⟨3, 0, [(1 : K), (((-c₁ * s + (2 : K) * c₁)) / ((2 : K))), (((-c₁ * c₁ * s)) / ((2 : K)))]⟩,
       ⟨3, 0, [(1 : K), ((((5 : K) * c₁ * s)) / ((4 : K))), (((c₁ * c₁ * s)) / ((2 : K)))]⟩,
       ⟨3, 0, [(1 : K), (((-c₁ * s)) / ((2 : K))), (((-c₁ * c₁ * s)) / ((2 : K)))]⟩,
       ⟨1, 0, [c₁]⟩,
       ⟨1, 0, [c₂]⟩,
       ⟨3, 0, [(1 : K), (((-(v₃ : K) * c₁ * s + (2 : K) * (v₃ : K) * c₁)) / ((2 : K))), ((((v₃ : K) * (v₃ : K) * c₁ * c₁ * s * s - (4 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * s + (4 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ - (v₃ : K) * c₁ * c₁ * s * s - (4 : K) * (v₃ : K) * c₁ * c₁)) / ((8 : K)))]⟩,
       ⟨1, 0, [c₁]⟩,
       ⟨1, 0, [c₂]⟩,
       ⟨3, 0, [(1 : K), ((((5 : K) * (v₃ : K) * c₁ * s)) / ((4 : K))), ((((25 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * s * s - (25 : K) * (v₃ : K) * c₁ * c₁ * s * s + (16 : K) * (v₃ : K) * c₁ * c₁ * s)) / ((32 : K)))]⟩,
       ⟨1, 0, [c₁]⟩,
       ⟨3, 0, [c₂, (((-(v₂ : K) * c₁ * c₂ * s)) / ((2 : K))), ((((v₂ : K) * (v₂ : K) * c₁ * c₁ * c₂ * s * s - (v₂ : K) * c₁ * c₁ * c₂ * s * s - (4 : K) * (v₂ : K) * c₁ * c₁ * c₂ * s)) / ((8 : K)))]⟩,
       ⟨3, 0, [(1 : K), (((-(v₃ : K) * c₁ * s)) / ((2 : K))), ((((v₃ : K) * (v₃ : K) * c₁ * c₁ * s * s - (v₃ : K) * c₁ * c₁ * s * s - (4 : K) * (v₃ : K) * c₁ * c₁ * s)) / ((8 : K)))]⟩,
       ⟨1, 2, [(((-(3 : K) * c₁ * c₁)) / (c₂ * c₂))]⟩,
       ⟨3, 0, [(1 : K), (((-(5 : K) * (v₃ : K) * c₁ * s)) / ((4 : K))), ((((25 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * s * s + (5 : K) * (v₃ : K) * c₁ * c₁ * s * s)) / ((32 : K)))]⟩,
       ⟨3, 1, [((((3 : K) * c₁)) / ((2 : K) * c₂)), (((-(12 : K) * (v₂ : K) * c₁ * c₁ - (15 : K) * (v₃ : K) * c₁ * c₁ * s + (36 : K) * (v₃ : K) * c₁ * c₁ - (12 : K) * c₁ * c₁)) / ((8 : K) * c₂)), ((((48 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ + (120 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * s - (288 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ + (48 : K) * (v₂ : K) * c₁ * c₁ * c₁ + (75 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * s * s - (360 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * s + (576 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ + (15 : K) * (v₃ : K) * c₁ * c₁ * c₁ * s * s + (120 : K) * (v₃ : K) * c₁ * c₁ * c₁ * s - (192 : K) * (v₃ : K) * c₁ * c₁ * c₁)) / ((64 : K) * c₂))]⟩,
       ⟨1, 2, [(((c₁ * c₁ * c₁ * s)) / (c₂ * c₂ * c₂))]⟩,
       ⟨3, 0, [(1 : K)]⟩,
       ⟨3, -1, [(((-(64 : K))) / ((9 : K) * s * (v₃ : K) * (((3 : K) * s) + (8 : K)) * c₂ * c₂)), ((((144 : K) * (v₂ : K) * c₁ * s * s + (384 : K) * (v₂ : K) * c₁ * s + (96 : K) * (v₃ : K) * c₁ * s * s + (448 : K) * (v₃ : K) * c₁ * s + (512 : K) * (v₃ : K) * c₁ + (144 : K) * c₁ * s * s + (768 : K) * c₁ * s + (512 : K) * c₁)) / ((9 : K) * s * (v₃ : K) * c₂ * c₂ * (((3 : K) * s) + (8 : K)) * (((3 : K) * s) + (8 : K)))), (((-(162 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * s * s * s * s - (864 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * s * s * s - (1152 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * s * s - (216 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * s * s * s * s - (1584 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * s * s * s - (3840 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * s * s - (3072 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * s - (162 : K) * (v₂ : K) * c₁ * c₁ * s * s * s * s - (1728 : K) * (v₂ : K) * c₁ * c₁ * s * s * s - (4608 : K) * (v₂ : K) * c₁ * c₁ * s * s - (3072 : K) * (v₂ : K) * c₁ * c₁ * s - (72 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * s * s * s * s - (672 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * s * s * s - (2336 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * s * s - (3584 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * s - (2048 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ + (18 : K) * (v₃ : K) * c₁ * c₁ * s * s * s * s - (192 : K) * (v₃ : K) * c₁ * c₁ * s * s * s - (928 : K) * (v₃ : K) * c₁ * c₁ * s * s + (2048 : K) * (v₃ : K) * c₁ * c₁ + (162 : K) * c₁ * c₁ * s * s * s * s + (432 : K) * c₁ * c₁ * s * s * s - (1728 : K) * c₁ * c₁ * s * s - (3072 : K) * c₁ * c₁ * s)) / ((9 : K) * s * (v₃ : K) * c₂ * c₂ * (((3 : K) * s) + (8 : K)) * (((3 : K) * s) + (8 : K)) * (((3 : K) * s) + (8 : K))))]⟩,
       ⟨3, -1, [((((64 : K) * c₁)) / ((9 : K) * s * (v₃ : K) * (((3 : K) * s) + (8 : K)) * c₂ * c₂ * c₂)), (((-(240 : K) * (v₂ : K) * c₁ * c₁ * s * s - (832 : K) * (v₂ : K) * c₁ * c₁ * s - (512 : K) * (v₂ : K) * c₁ * c₁ + (384 : K) * (v₃ : K) * c₁ * c₁ * s + (1024 : K) * (v₃ : K) * c₁ * c₁ - (240 : K) * c₁ * c₁ * s * s - (1216 : K) * c₁ * c₁ * s - (1024 : K) * c₁ * c₁)) / ((9 : K) * s * (v₃ : K) * (((3 : K) * s) + (8 : K)) * (((3 : K) * s) + (8 : K)) * c₂ * c₂ * c₂)), ((((450 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * s * s * s * s + (3120 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * s * s * s + (7328 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * s * s + (6656 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * s + (2048 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ - (1440 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * s * s * s - (8832 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * s * s - (16384 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * s - (8192 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ + (666 : K) * (v₂ : K) * c₁ * c₁ * c₁ * s * s * s * s + (6144 : K) * (v₂ : K) * c₁ * c₁ * c₁ * s * s * s + (18080 : K) * (v₂ : K) * c₁ * c₁ * c₁ * s * s + (19456 : K) * (v₂ : K) * c₁ * c₁ * c₁ * s + (6144 : K) * (v₂ : K) * c₁ * c₁ * c₁ + (2016 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * s * s + (10752 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * s + (14336 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ - (162 : K) * (v₃ : K) * c₁ * c₁ * c₁ * s * s * s * s - (2736 : K) * (v₃ : K) * c₁ * c₁ * c₁ * s * s * s - (14880 : K) * (v₃ : K) * c₁ * c₁ * c₁ * s * s - (30208 : K) * (v₃ : K) * c₁ * c₁ * c₁ * s - (18432 : K) * (v₃ : K) * c₁ * c₁ * c₁ + (54 : K) * c₁ * c₁ * c₁ * s * s * s * s + (1728 : K) * c₁ * c₁ * c₁ * s * s * s + (9024 : K) * c₁ * c₁ * c₁ * s * s + (12800 : K) * c₁ * c₁ * c₁ * s + (4096 : K) * c₁ * c₁ * c₁)) / ((9 : K) * s * (v₃ : K) * c₂ * c₂ * c₂ * (((3 : K) * s) + (8 : K)) * (((3 : K) * s) + (8 : K)) * (((3 : K) * s) + (8 : K))))]⟩,
       ⟨1, 0, [(((-c₁ * c₁)) / (c₂ * c₂))]⟩,
       ⟨3, -1, [(((-(64 : K) * c₁)) / ((9 : K) * s * (v₃ : K) * (((3 : K) * s) + (8 : K)) * c₂ * c₂ * c₂)), ((((240 : K) * (v₂ : K) * c₁ * c₁ * s * s + (832 : K) * (v₂ : K) * c₁ * c₁ * s + (512 : K) * (v₂ : K) * c₁ * c₁ - (384 : K) * (v₃ : K) * c₁ * c₁ * s - (1024 : K) * (v₃ : K) * c₁ * c₁ + (240 : K) * c₁ * c₁ * s * s + (1216 : K) * c₁ * c₁ * s + (1024 : K) * c₁ * c₁)) / ((9 : K) * s * (v₃ : K) * (((3 : K) * s) + (8 : K)) * (((3 : K) * s) + (8 : K)) * c₂ * c₂ * c₂)), (((-(450 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * s * s * s * s - (3120 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * s * s * s - (7328 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * s * s - (6656 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * s - (2048 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ + (1440 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * s * s * s + (8832 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * s * s + (16384 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * s + (8192 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ - (666 : K) * (v₂ : K) * c₁ * c₁ * c₁ * s * s * s * s - (6144 : K) * (v₂ : K) * c₁ * c₁ * c₁ * s * s * s - (18080 : K) * (v₂ : K) * c₁ * c₁ * c₁ * s * s - (19456 : K) * (v₂ : K) * c₁ * c₁ * c₁ * s - (6144 : K) * (v₂ : K) * c₁ * c₁ * c₁ - (2016 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * s * s - (10752 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * s - (14336 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ + (162 : K) * (v₃ : K) * c₁ * c₁ * c₁ * s * s * s * s + (2736 : K) * (v₃ : K) * c₁ * c₁ * c₁ * s * s * s + (14880 : K) * (v₃ : K) * c₁ * c₁ * c₁ * s * s + (30208 : K) * (v₃ : K) * c₁ * c₁ * c₁ * s + (18432 : K) * (v₃ : K) * c₁ * c₁ * c₁ - (54 : K) * c₁ * c₁ * c₁ * s * s * s * s - (1728 : K) * c₁ * c₁ * c₁ * s * s * s - (9024 : K) * c₁ * c₁ * c₁ * s * s - (12800 : K) * c₁ * c₁ * c₁ * s - (4096 : K) * c₁ * c₁ * c₁)) / ((9 : K) * s * (v₃ : K) * c₂ * c₂ * c₂ * (((3 : K) * s) + (8 : K)) * (((3 : K) * s) + (8 : K)) * (((3 : K) * s) + (8 : K))))]⟩,
       ⟨1, 1, [(((-(64 : K) * c₁ * c₁ * c₁)) / ((3 : K) * s * (v₃ : K) * (((3 : K) * s) + (8 : K)) * c₂ * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 1, [(((-(64 : K) * c₁ * c₁ * c₁)) / ((3 : K) * s * (v₃ : K) * (((3 : K) * s) + (8 : K)) * c₂ * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 2, [((((20 : K) * c₁ * c₁ * c₁ * c₁ * s - (16 : K) * c₁ * c₁ * c₁ * c₁)) / ((3 : K) * (((3 : K) * s) + (8 : K)) * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨3, 0, [((((32 : K) * c₁)) / ((3 : K) * s * (v₃ : K) * (((3 : K) * s) + (8 : K)) * c₂ * c₂ * c₂)), (((-(72 : K) * (v₂ : K) * c₁ * c₁ * s * s - (288 : K) * (v₂ : K) * c₁ * c₁ * s - (256 : K) * (v₂ : K) * c₁ * c₁ - (48 : K) * (v₃ : K) * c₁ * c₁ * s * s + (64 : K) * (v₃ : K) * c₁ * c₁ * s + (512 : K) * (v₃ : K) * c₁ * c₁ - (72 : K) * c₁ * c₁ * s * s - (480 : K) * c₁ * c₁ * s - (512 : K) * c₁ * c₁)) / ((3 : K) * s * (v₃ : K) * (((3 : K) * s) + (8 : K)) * (((3 : K) * s) + (8 : K)) * c₂ * c₂ * c₂)), ((((81 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * s * s * s * s + (648 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * s * s * s + (1872 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * s * s + (2304 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * s + (1024 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ + (108 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * s * s * s * s + (288 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * s * s * s - (1344 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * s * s - (5120 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * s - (4096 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ + (81 : K) * (v₂ : K) * c₁ * c₁ * c₁ * s * s * s * s + (1296 : K) * (v₂ : K) * c₁ * c₁ * c₁ * s * s * s + (5328 : K) * (v₂ : K) * c₁ * c₁ * c₁ * s * s + (7680 : K) * (v₂ : K) * c₁ * c₁ * c₁ * s + (3072 : K) * (v₂ : K) * c₁ * c₁ * c₁ + (36 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * s * s * s * s - (96 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * s * s * s - (272 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * s * s + (3328 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * s + (7168 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ - (9 : K) * (v₃ : K) * c₁ * c₁ * c₁ * s * s * s * s - (408 : K) * (v₃ : K) * c₁ * c₁ * c₁ * s * s * s - (4240 : K) * (v₃ : K) * c₁ * c₁ * c₁ * s * s - (12032 : K) * (v₃ : K) * c₁ * c₁ * c₁ * s - (9216 : K) * (v₃ : K) * c₁ * c₁ * c₁ - (81 : K) * c₁ * c₁ * c₁ * s * s * s * s + (2592 : K) * c₁ * c₁ * c₁ * s * s + (5376 : K) * c₁ * c₁ * c₁ * s + (2048 : K) * c₁ * c₁ * c₁)) / ((3 : K) * s * (v₃ : K) * c₂ * c₂ * c₂ * (((3 : K) * s) + (8 : K)) * (((3 : K) * s) + (8 : K)) * (((3 : K) * s) + (8 : K))))]⟩,
       ⟨1, 2, [((((20 : K) * c₁ * c₁ * c₁ * s - (16 : K) * c₁ * c₁ * c₁)) / ((3 : K) * (((3 : K) * s) + (8 : K)) * c₂ * c₂ * c₂))]⟩,
       ⟨1, 0, [(-(1 : K))]⟩,
       ⟨1, 1, [((((5 : K) * (v₃ : K) * c₁ * c₂ * s * s - (4 : K) * (v₃ : K) * c₁ * c₂ * s)) / ((16 : K)))]⟩,
       ⟨1, 1, [((((5 : K) * (v₃ : K) * c₂ * c₂ * s * s - (4 : K) * (v₃ : K) * c₂ * c₂ * s)) / ((16 : K)))]⟩,
       ⟨1, 0, [(-(1 : K))]⟩,
       ⟨1, -1, [(((16 : K)) / (c₁ * c₂ * s * (v₃ : K) * (((5 : K) * s) - (4 : K))))]⟩,
       ⟨1, -1, [(((16 : K)) / (s * (v₃ : K) * (((5 : K) * s) - (4 : K)) * c₂ * c₂))]⟩,
       ⟨⟨1, 0, [(-(1 : K))]⟩, ⟨1, -2, [(((8 : K)) / (c₁ * s * (v₃ : K) * (((5 : K) * s) - (4 : K))))]⟩, ⟨1, 2, [((((3 : K) * c₁)) / (c₂ * c₂))]⟩, ⟨1, 0, [(((-(24 : K))) / (s * (v₃ : K) * (((5 : K) * s) - (4 : K)) * c₂ * c₂))]⟩⟩,
       ⟨⟨1, 0, [(-(1 : K))]⟩, ⟨1, -3, [(((-(16 : K) * c₂)) / ((v₃ : K) * (((5 : K) * s) - (4 : K)) * c₁ * c₁ * s * s))]⟩, ⟨1, 2, [(((c₁ * c₁ * s)) / (c₂ * c₂ * c₂))]⟩, ⟨1, -1, [(((16 : K)) / (s * (v₃ : K) * (((5 : K) * s) - (4 : K)) * c₂ * c₂))]⟩⟩,
       ⟨⟨1, 1, [((((5 : K) * (v₃ : K) * c₁ * c₂ * s * s - (4 : K) * (v₃ : K) * c₁ * c₂ * s)) / ((16 : K)))]⟩, ⟨1, 0, [((((20 : K) * c₂ * s - (16 : K) * c₂)) / ((9 : K) * (((3 : K) * s) + (8 : K))))]⟩, ⟨1, 1, [(((-(5 : K) * (v₃ : K) * c₁ * s * s + (4 : K) * (v₃ : K) * c₁ * s)) / ((16 : K)))]⟩, ⟨1, 0, [(((-(20 : K) * s + (16 : K))) / ((9 : K) * (((3 : K) * s) + (8 : K))))]⟩⟩⟩ := by
  dsimp (config := { zeta := true, beta := true, iota := true, proj := true }) only [B1StepStgCond]
  try generalize h__d3 : (((3 : K) * s * (v₂ : K)) - ((3 : K) * s * (v₃ : K)) + ((3 : K) * s) - ((64 : K) * (v₃ : K))) = d__3 at *
  try generalize h__d5 : (((9 : K) * s * (v₂ : K)) - ((3 : K) * s * (v₃ : K)) + ((9 : K) * s) - ((8 : K) * (v₃ : K))) = d__5 at *
  try generalize h__d2 : (((3 : K) * s) + (8 : K)) = d__2 at *
  try generalize h__d4 : (((5 : K) * s) - (4 : K)) = d__4 at *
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
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero ((by norm_num : (-32 : K) ≠ 0)) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (3 : K) ≠ 0)) hc1) hv_nz1) hs_nz1) hs) hs))⟩, by b1_jp,
      (by b1_om), by b1_jp⟩,
     ⟨⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero ((by norm_num : (32 : K) ≠ 0)) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (3 : K) ≠ 0)) hs) hv_nz1) hs_nz1) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero ((by norm_num : (32 : K) ≠ 0)) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (3 : K) ≠ 0)) hs) hv_nz1) hs_nz1) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero ((by norm_num : (32 : K) ≠ 0)) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (3 : K) ≠ 0)) hs) hv_nz1) hs_nz1) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero ((by norm_num : (-3 : K) ≠ 0)) hc1) (mul_ne_zero ((by norm_num : (2 : K) ≠ 0)) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero ((by norm_num : (-3 : K) ≠ 0)) hc1) (mul_ne_zero ((by norm_num : (2 : K) ≠ 0)) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      by b1_jp,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero ((by norm_num : (-64 : K) ≠ 0)) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (9 : K) ≠ 0)) hs) hv_nz1) hs_nz1) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩⟩,
     ⟨by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev⟩,
     ⟨by b1_jp, (by b1_om), by b1_jp, by b1_jp,
      by b1_jp, (by b1_om), by b1_jp,
      by b1_jp, by b1_jp, (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_zto, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (4 : K) ≠ 0)) hs_nz3) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (3 : K) ≠ 0)) hs_nz1) hc2) hc2) hc2) hc2))⟩, by b1_jp,
      (by b1_om), by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_zto, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (4 : K) ≠ 0)) hs_nz3) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (3 : K) ≠ 0)) hs_nz1) hc2) hc2) hc2))⟩, by b1_jp⟩,
     ⟨⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (64 : K) ≠ 0)) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (3 : K) ≠ 0)) hs) hv_nz1) hs_nz1) hc2) hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (64 : K) ≠ 0)) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (3 : K) ≠ 0)) hs) hv_nz1) hs_nz1) hc2) hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (64 : K) ≠ 0)) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (3 : K) ≠ 0)) hs) hv_nz1) hs_nz1) hc2) hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (by norm_num : (-1 : K) ≠ 0), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hc1) hc2) hs) hv_nz1) hs_nz3) ((by norm_num : (16 : K) ≠ 0))), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hs) hv_nz1) hs_nz3) hc2) hc2) ((by norm_num : (16 : K) ≠ 0))), by b1_om, by b1_om, by b1_eq⟩,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp⟩⟩

set_option linter.unusedVariables false in
set_option maxHeartbeats 2400000 in
private theorem cHD3_Bm_lt1_L3_cond {K : Type u} [Field K] [CharZero K]
    (v₁ v₂ v₃ : ℤ) {c₁ c₂ s : K}
    (hc1 : c₁ ≠ 0) (hc2 : c₂ ≠ 0) (hs : s ≠ 0)
    (hv1 : v₁ = 2 * v₃ - 1)
    (hv2 : v₂ ≤ -2)
    (hv3 : v₃ ≤ -1)
    (hcmp : v₂ - v₃ + 1 < 0)
    (hv_nz1 : (v₃ : K) ≠ 0)
    (hs_nz1 : (((3 : K) * s) + (8 : K)) ≠ 0)
    (hs_nz2 : (((3 : K) * s * (v₂ : K)) - ((3 : K) * s * (v₃ : K)) + ((3 : K) * s) - ((64 : K) * (v₃ : K))) ≠ 0)
    (hs_nz3 : (((5 : K) * s) - (4 : K)) ≠ 0)
    (hs_nz4 : (((9 : K) * s * (v₂ : K)) - ((3 : K) * s * (v₃ : K)) + ((9 : K) * s) - ((8 : K) * (v₃ : K))) ≠ 0) :
    B1StepStgCond ⟨.XE (.TL), .XR, .XE (.TL), .XL, .XL, .XE (.TR), .XL, .XL, .XE (.TL), .XE (.TE 0), .XL, .XR, .XE (.TR), .XR, .XE (.TE 0), .XR⟩ (2 * v₃ - 1) (v₂) (v₃) (c₁) c₂
      ⟨(-v₃), (v₁ - v₃ + 1), (-v₂), (v₁ - v₂)⟩ ⟨(-v₃), (2 * v₁ - 2 * v₃ + 2), (-v₂), (2 * v₁ - v₂ - v₃ + 1)⟩ ⟨(v₂ - v₃ + 1), (v₂ + 1), 1, v₃⟩
      ⟨⟨1, 0, [(((-(1 : K))) / ((2 : K)))]⟩, ⟨1, 0, [((c₁) / ((3 : K)))]⟩, ⟨1, 0, [(((1 : K)) / (c₂))]⟩, ⟨1, 0, [(((-(2 : K) * c₁)) / ((3 : K) * c₂))]⟩⟩
      ⟨⟨1, 0, [(-(1 : K))]⟩, ⟨1, -1, [(((-(3 : K) * c₁)) / ((16 : K)))]⟩, ⟨1, 2, [((((9 : K) * (v₃ : K) * c₁ * c₁ * s * s + (24 : K) * (v₃ : K) * c₁ * c₁ * s)) / ((16 : K) * c₂))]⟩, ⟨1, 1, [((((27 : K) * (v₃ : K) * c₁ * c₁ * c₁ * s * s + (72 : K) * (v₃ : K) * c₁ * c₁ * c₁ * s)) / ((256 : K) * c₂))]⟩⟩
      ⟨⟨1, 1, [((((5 : K) * (v₃ : K) * c₁ * c₂ * s * s - (4 : K) * (v₃ : K) * c₁ * c₂ * s)) / ((16 : K)))]⟩, ⟨1, 0, [((((20 : K) * c₂ * s - (16 : K) * c₂)) / ((9 : K) * (((3 : K) * s) + (8 : K))))]⟩, ⟨1, 1, [(((-(5 : K) * (v₃ : K) * c₁ * s * s + (4 : K) * (v₃ : K) * c₁ * s)) / ((16 : K)))]⟩, ⟨1, 0, [(((-(20 : K) * s + (16 : K))) / ((9 : K) * (((3 : K) * s) + (8 : K))))]⟩⟩
      ⟨(-v₃), (v₁ - v₂ - v₃), 1, (v₁ - v₂)⟩ ⟨(-v₃), (v₁ - v₃ + 1), (-v₂), (v₁ - v₂)⟩ ⟨(v₂ - v₃ + 1), (v₁ + v₂ - v₃ + 2), 1, (v₁ + 1)⟩
      ⟨⟨1, 0, [((c₁) / ((3 : K) * c₂))]⟩,
       ⟨1, 1, [(((-(27 : K) * (v₃ : K) * c₁ * c₁ * c₁ * s * s - (72 : K) * (v₃ : K) * c₁ * c₁ * c₁ * s)) / ((256 : K) * c₂))]⟩,
       ⟨1, 1, [(((-(25 : K) * (v₃ : K) * c₁ * c₂ * s * s * s + (40 : K) * (v₃ : K) * c₁ * c₂ * s * s - (16 : K) * (v₃ : K) * c₁ * c₂ * s)) / ((36 : K) * (((3 : K) * s) + (8 : K))))]⟩,
       ⟨1, 0, [(((1 : K)) / ((2 : K)))]⟩,
       ⟨1, 1, [((((5 : K) * (v₃ : K) * c₁ * s * s - (4 : K) * (v₃ : K) * c₁ * s)) / ((16 : K)))]⟩,
       ⟨1, 2, [((((5 : K) * (v₃ : K) * c₁ * c₁ * s * s - (4 : K) * (v₃ : K) * c₁ * c₁ * s)) / ((24 : K) * c₂))]⟩,
       ⟨1, 1, [((((5 : K) * (v₃ : K) * c₁ * c₁ * s * s - (4 : K) * (v₃ : K) * c₁ * c₁ * s)) / ((24 : K) * c₂))]⟩,
       ⟨1, 1, [(((-(5 : K) * (v₃ : K) * c₁ * c₁ * c₁ * s * s + (4 : K) * (v₃ : K) * c₁ * c₁ * c₁ * s)) / ((64 : K) * c₂))]⟩,
       ⟨1, 1, [(((-(5 : K) * (v₃ : K) * c₁ * c₁ * s * s + (4 : K) * (v₃ : K) * c₁ * c₁ * s)) / ((48 : K)))]⟩,
       ⟨1, 2, [((((25 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s - (40 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s + (16 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s)) / ((1536 : K) * c₂))]⟩,
       ⟨1, 1, [((((5 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s * s - (4 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s)) / ((192 : K) * c₂))]⟩,
       ⟨1, 1, [((((5 : K) * (v₃ : K) * c₁ * c₁ * c₁ * s * s - (4 : K) * (v₃ : K) * c₁ * c₁ * c₁ * s)) / ((128 : K)))]⟩,
       ⟨1, 0, [(((-(5 : K) * (v₃ : K) * c₁ * c₁ * c₁ * s * s + (4 : K) * (v₃ : K) * c₁ * c₁ * c₁ * s)) / ((128 : K)))]⟩,
       ⟨1, 2, [((((25 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s - (40 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s + (16 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s)) / ((3072 : K) * c₂))]⟩,
       ⟨1, 0, [(((-c₁)) / ((3 : K)))]⟩,
       ⟨1, 1, [(((-(5 : K) * (v₃ : K) * c₁ * c₁ * s * s + (4 : K) * (v₃ : K) * c₁ * c₁ * s)) / ((24 : K)))]⟩,
       ⟨1, -2, [((((24 : K) * c₂)) / (s * (v₃ : K) * (((5 : K) * s) - (4 : K)) * c₁ * c₁))]⟩,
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
       ⟨1, 1, [((((5 : K) * (v₃ : K) * c₁ * c₁ * s * s - (4 : K) * (v₃ : K) * c₁ * c₁ * s)) / ((16 : K)))]⟩,
       ⟨1, 1, [((((5 : K) * (v₃ : K) * c₁ * c₂ * s * s - (4 : K) * (v₃ : K) * c₁ * c₂ * s)) / ((16 : K)))]⟩,
       ⟨1, 2, [((((25 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₂ * s * s * s * s - (40 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₂ * s * s * s + (16 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₂ * s * s)) / ((384 : K)))]⟩,
       ⟨1, 2, [((((5 : K) * (v₃ : K) * c₁ * c₁ * c₁ * s * s - (4 : K) * (v₃ : K) * c₁ * c₁ * c₁ * s)) / ((24 : K) * c₂))]⟩,
       ⟨1, 0, [(1 : K)]⟩,
       ⟨1, 1, [(((-(5 : K) * (v₃ : K) * c₁ * c₁ * c₁ * s * s + (4 : K) * (v₃ : K) * c₁ * c₁ * c₁ * s)) / ((64 : K) * c₂))]⟩,
       ⟨1, 2, [(((-(25 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s + (40 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s - (16 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s)) / ((1536 : K) * c₂))]⟩,
       ⟨1, 1, [((((25 : K) * (v₃ : K) * c₁ * c₁ * c₁ * s * s - (20 : K) * (v₃ : K) * c₁ * c₁ * c₁ * s)) / ((192 : K) * c₂))]⟩,
       ⟨1, 2, [((((25 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s - (40 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s + (16 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s)) / ((1536 : K) * c₂))]⟩,
       ⟨1, 3, [(((-(125 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s * s * s + (300 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s * s - (240 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s + (64 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s)) / ((24576 : K) * c₂))]⟩,
       ⟨1, 3, [(((-(125 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s * s * s + (300 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s * s - (240 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s + (64 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s)) / ((24576 : K) * c₂))]⟩,
       ⟨1, 4, [((((625 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s * s * s * s * s - (2000 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s * s * s * s + (2400 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s * s * s - (1280 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s * s + (256 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s)) / ((589824 : K)))]⟩,
       ⟨1, 2, [((((175 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s - (280 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s + (112 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s)) / ((3072 : K) * c₂))]⟩,
       ⟨1, 3, [(((-(125 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s * s * s + (300 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s * s - (240 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s + (64 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s)) / ((24576 : K)))]⟩,
       ⟨1, 0, [(-(1 : K))]⟩,
       ⟨1, 1, [((((5 : K) * (v₃ : K) * c₁ * c₂ * s * s - (4 : K) * (v₃ : K) * c₁ * c₂ * s)) / ((24 : K)))]⟩,
       ⟨1, 0, [(((-c₂)) / (c₁))]⟩,
       ⟨1, 0, [(-(1 : K))]⟩,
       ⟨1, -1, [(((24 : K)) / (c₁ * c₂ * s * (v₃ : K) * (((5 : K) * s) - (4 : K))))]⟩,
       ⟨1, 0, [(((-c₁)) / (c₂))]⟩,
       ⟨⟨1, 0, [(((-(1 : K))) / ((2 : K)))]⟩, ⟨1, -1, [(((-(8 : K))) / (c₂ * s * (v₃ : K) * (((5 : K) * s) - (4 : K))))]⟩, ⟨1, 1, [(((-(5 : K) * (v₃ : K) * c₁ * s * s + (4 : K) * (v₃ : K) * c₁ * s)) / ((16 : K)))]⟩, ⟨1, 0, [(((-c₁)) / (c₂))]⟩⟩,
       ⟨⟨1, 0, [(-(1 : K))]⟩, ⟨1, -2, [(((24 : K)) / (c₁ * s * (v₃ : K) * (((5 : K) * s) - (4 : K))))]⟩, ⟨1, 2, [((((5 : K) * (v₃ : K) * c₁ * c₁ * s * s - (4 : K) * (v₃ : K) * c₁ * c₁ * s)) / ((24 : K) * c₂))]⟩, ⟨1, 0, [(((-c₁)) / (c₂))]⟩⟩,
       ⟨⟨1, 1, [((((5 : K) * (v₃ : K) * c₁ * c₂ * s * s - (4 : K) * (v₃ : K) * c₁ * c₂ * s)) / ((24 : K)))]⟩, ⟨1, 1, [(((-(5 : K) * (v₃ : K) * c₁ * c₁ * c₂ * s * s + (4 : K) * (v₃ : K) * c₁ * c₁ * c₂ * s)) / ((64 : K)))]⟩, ⟨1, 1, [(((-(5 : K) * (v₃ : K) * c₁ * s * s + (4 : K) * (v₃ : K) * c₁ * s)) / ((24 : K)))]⟩, ⟨1, 1, [((((5 : K) * (v₃ : K) * c₁ * c₁ * s * s - (4 : K) * (v₃ : K) * c₁ * c₁ * s)) / ((64 : K)))]⟩⟩⟩ := by
  dsimp (config := { zeta := true, beta := true, iota := true, proj := true }) only [B1StepStgCond]
  try generalize h__d3 : (((3 : K) * s * (v₂ : K)) - ((3 : K) * s * (v₃ : K)) + ((3 : K) * s) - ((64 : K) * (v₃ : K))) = d__3 at *
  try generalize h__d5 : (((9 : K) * s * (v₂ : K)) - ((3 : K) * s * (v₃ : K)) + ((9 : K) * s) - ((8 : K) * (v₃ : K))) = d__5 at *
  try generalize h__d2 : (((3 : K) * s) + (8 : K)) = d__2 at *
  try generalize h__d4 : (((5 : K) * s) - (4 : K)) = d__4 at *
  refine ⟨⟨by omega, by omega, by omega, by omega, by omega, by omega,
      by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
      by omega, by omega, by omega, by omega⟩,
     ⟨by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hc1) hs) hv_nz1) hs_nz3) ((by norm_num : (16 : K) ≠ 0)))⟩, by b1_jp,
      (by b1_om), by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hs) hv_nz1) hs_nz3) hc1) hc1) (mul_ne_zero ((by norm_num : (24 : K) ≠ 0)) hc2))⟩, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-1 : K) ≠ 0)) hs) hv_nz1) hs_nz3) hc1) hc1) hc1) ((by norm_num : (128 : K) ≠ 0)))⟩, by b1_jp,
      (by b1_om), by b1_jp⟩,
     ⟨⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hs) hs) hv_nz1) hv_nz1) hs_nz3) hs_nz3) hc1) hc1) hc1) hc1) hc1) (mul_ne_zero ((by norm_num : (3072 : K) ≠ 0)) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hs) hs) hv_nz1) hv_nz1) hs_nz3) hs_nz3) hc1) hc1) hc1) hc1) hc1) (mul_ne_zero ((by norm_num : (3072 : K) ≠ 0)) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hs) hs) hv_nz1) hv_nz1) hs_nz3) hs_nz3) hc1) hc1) hc1) hc1) hc1) (mul_ne_zero ((by norm_num : (3072 : K) ≠ 0)) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-1 : K) ≠ 0)) hs) hv_nz1) hs_nz3) hc1) hc1) ((by norm_num : (48 : K) ≠ 0))), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-1 : K) ≠ 0)) hs) hv_nz1) hs_nz3) hc1) hc1) ((by norm_num : (48 : K) ≠ 0))), by b1_om, by b1_om, by b1_eq⟩,
      by b1_jp,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-1 : K) ≠ 0)) hs) hv_nz1) hs_nz3) hc1) hc1) hc1) (mul_ne_zero ((by norm_num : (64 : K) ≠ 0)) hc2)), by b1_om, by b1_om, by b1_eq⟩⟩,
     ⟨by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev⟩,
     ⟨by b1_jp, (by b1_om), by b1_jp, by b1_jp,
      by b1_jp, ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (by norm_num : (1 : K) ≠ 0)⟩, by b1_jp,
      by b1_jp, by b1_jp, ⟨by b1_om, by b1_om, by b1_om, by b1_zto, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (5 : K) ≠ 0)) hs) hv_nz1) hs_nz3) hc1) hc1) hc1) (mul_ne_zero ((by norm_num : (192 : K) ≠ 0)) hc2))⟩, by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-1 : K) ≠ 0)) hs) hs) hs) hv_nz1) hv_nz1) hv_nz1) hs_nz3) hs_nz3) hs_nz3) hc1) hc1) hc1) hc1) hc1) hc1) hc1) (mul_ne_zero ((by norm_num : (24576 : K) ≠ 0)) hc2))⟩, by b1_jp,
      (by b1_om), by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_zto, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (7 : K) ≠ 0)) hs) hs) hv_nz1) hv_nz1) hs_nz3) hs_nz3) hc1) hc1) hc1) hc1) hc1) (mul_ne_zero ((by norm_num : (3072 : K) ≠ 0)) hc2))⟩, by b1_jp,
      (by b1_om), by b1_jp⟩,
     ⟨⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hs) hs) hs) hv_nz1) hv_nz1) hv_nz1) hs_nz3) hs_nz3) hs_nz3) hc1) hc1) hc1) hc1) hc1) hc1) hc1) (mul_ne_zero ((by norm_num : (24576 : K) ≠ 0)) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hs) hs) hs) hv_nz1) hv_nz1) hv_nz1) hs_nz3) hs_nz3) hs_nz3) hc1) hc1) hc1) hc1) hc1) hc1) hc1) (mul_ne_zero ((by norm_num : (24576 : K) ≠ 0)) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hs) hs) hs) hv_nz1) hv_nz1) hv_nz1) hs_nz3) hs_nz3) hs_nz3) hc1) hc1) hc1) hc1) hc1) hc1) hc1) (mul_ne_zero ((by norm_num : (24576 : K) ≠ 0)) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (by norm_num : (-1 : K) ≠ 0), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hc1) hc2) hs) hv_nz1) hs_nz3) ((by norm_num : (24 : K) ≠ 0))), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero ((by norm_num : (-1 : K) ≠ 0)) hc2) (hc1)), by b1_om, by b1_om, by b1_eq⟩,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp⟩⟩

set_option linter.unusedVariables false in
set_option maxHeartbeats 2400000 in
private theorem cHD3_Bm_lt1_R0_cond {K : Type u} [Field K] [CharZero K]
    (v₁ v₂ v₃ : ℤ) {c₁ c₂ s : K}
    (hc1 : c₁ ≠ 0) (hc2 : c₂ ≠ 0) (hs : s ≠ 0)
    (hv1 : v₁ = 2 * v₃ - 1)
    (hv2 : v₂ ≤ -2)
    (hv3 : v₃ ≤ -1)
    (hcmp : v₂ - v₃ + 1 < 0)
    (hv_nz1 : (v₃ : K) ≠ 0)
    (hs_nz1 : (((3 : K) * s) + (8 : K)) ≠ 0)
    (hs_nz2 : (((3 : K) * s * (v₂ : K)) - ((3 : K) * s * (v₃ : K)) + ((3 : K) * s) - ((64 : K) * (v₃ : K))) ≠ 0)
    (hs_nz3 : (((5 : K) * s) - (4 : K)) ≠ 0)
    (hs_nz4 : (((9 : K) * s * (v₂ : K)) - ((3 : K) * s * (v₃ : K)) + ((9 : K) * s) - ((8 : K) * (v₃ : K))) ≠ 0) :
    B1StepStgCond ⟨.XE (.TL), .XR, .XE (.TL), .XL, .XL, .XE (.TR), .XL, .XL, .XL, .XE (.TE 0), .XL, .XR, .XR, .XL, .XE (.TE 0), .XL⟩ (2 * v₃ - 1) (v₂) (v₃) (c₁) c₂
      ⟨(-v₁ - 1), 0, (-v₂), (v₁ - v₂)⟩ ⟨(-v₁ - 1), 0, (-v₂), (v₁ - v₂)⟩ ⟨(-v₁ - 1), 0, (-v₂), (v₁ - v₂)⟩
      ⟨⟨5, 1, [(2 : K)]⟩, ⟨5, 1, [(-c₁)]⟩, ⟨5, 0, [(((1 : K)) / (c₂))]⟩, ⟨5, 0, [(((-c₁)) / ((2 : K) * c₂))]⟩⟩
      ⟨⟨5, 1, [(3 : K)]⟩, ⟨5, 1, [(((-(3 : K) * c₁)) / ((2 : K)))]⟩, ⟨5, 0, [(((1 : K)) / (c₂))]⟩, ⟨5, 0, [(((-c₁)) / ((2 : K) * c₂))]⟩⟩
      ⟨⟨5, 1, [(3 : K)]⟩, ⟨3, 1, [(-c₁)]⟩, ⟨5, 0, [(((2 : K)) / (c₂))]⟩, ⟨3, 0, [(((-(2 : K) * c₁)) / ((3 : K) * c₂))]⟩⟩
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
       ⟨2, 0, [c₁, (((-(4 : K) * (v₃ : K) * c₁ * c₁ + (2 : K) * c₁ * c₁)) / ((3 : K)))]⟩,
       ⟨1, 0, [c₂]⟩,
       ⟨1, 0, [(1 : K)]⟩,
       ⟨1, 0, [c₁]⟩,
       ⟨1, 0, [c₂]⟩,
       ⟨2, 0, [(1 : K), ((((2 : K) * (v₃ : K) * c₁)) / ((3 : K)))]⟩,
       ⟨2, 0, [c₁, (((-(4 : K) * (v₃ : K) * c₁ * c₁ + (2 : K) * c₁ * c₁)) / ((3 : K)))]⟩,
       ⟨2, 0, [c₂, (((-(2 : K) * (v₂ : K) * c₁ * c₂)) / ((3 : K)))]⟩,
       ⟨2, 0, [(1 : K), (((-(2 : K) * (v₃ : K) * c₁)) / ((3 : K)))]⟩,
       ⟨2, 1, [((((3 : K) * c₁)) / (c₂)), (((-(4 : K) * (v₃ : K) * c₁ * c₁)) / (c₂))]⟩,
       ⟨1, 1, [(3 : K)]⟩,
       ⟨1, 2, [((((9 : K) * c₁)) / ((2 : K) * c₂))]⟩,
       ⟨1, 1, [(((-(4 : K) * c₁ * c₁)) / ((3 : K) * c₂ * c₂))]⟩,
       ⟨2, 0, [(1 : K)]⟩,
       ⟨2, 0, [(((c₁ * c₁)) / ((3 : K) * c₂ * c₂)), (((-(2 : K) * (v₃ : K) * c₁ * c₁ * c₁)) / ((9 : K) * c₂ * c₂))]⟩,
       ⟨2, 0, [(((-c₁ * c₁ * c₁)) / ((3 : K) * c₂ * c₂ * c₂)), ((((2 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (2 : K) * c₁ * c₁ * c₁ * c₁)) / ((9 : K) * c₂ * c₂ * c₂))]⟩,
       ⟨2, 0, [(((-(2 : K) * c₁ * c₁)) / ((3 : K) * c₂ * c₂)), ((((4 : K) * (v₃ : K) * c₁ * c₁ * c₁)) / ((3 : K) * c₂ * c₂))]⟩,
       ⟨2, 0, [(((c₁ * c₁ * c₁)) / ((3 : K) * c₂ * c₂ * c₂)), (((-(2 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (2 : K) * c₁ * c₁ * c₁ * c₁)) / ((9 : K) * c₂ * c₂ * c₂))]⟩,
       ⟨2, 1, [(((-c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂ * c₂)), ((((2 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (2 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (2 : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / ((3 : K) * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨2, 1, [(((-c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂ * c₂)), ((((2 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (4 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (2 : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / ((3 : K) * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨2, 1, [(((-c₁ * c₁ * c₁ * c₁)) / ((2 : K) * c₂ * c₂ * c₂ * c₂)), ((((v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + c₁ * c₁ * c₁ * c₁ * c₁)) / ((3 : K) * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨2, 1, [(((-(5 : K) * c₁ * c₁ * c₁)) / ((2 : K) * c₂ * c₂ * c₂)), ((((17 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁)) / ((3 : K) * c₂ * c₂ * c₂))]⟩,
       ⟨2, 1, [(((-(5 : K) * c₁ * c₁ * c₁)) / ((2 : K) * c₂ * c₂ * c₂)), ((((17 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁)) / ((3 : K) * c₂ * c₂ * c₂))]⟩,
       ⟨2, 0, [(-(1 : K)), ((((2 : K) * (v₃ : K) * c₁)) / ((3 : K)))]⟩,
       ⟨2, 0, [(((-(1 : K))) / ((2 : K))), (((-(v₃ : K) * c₁)) / ((3 : K)))]⟩,
       ⟨2, 0, [(((-(5 : K) * c₂)) / ((2 : K) * c₁)), (((-(5 : K) * (v₂ : K) * c₂ + (12 : K) * (v₃ : K) * c₂ - (5 : K) * c₂)) / ((3 : K)))]⟩,
       ⟨2, 0, [(-(1 : K)), (((-(2 : K) * (v₃ : K) * c₁)) / ((3 : K)))]⟩,
       ⟨2, 0, [(-(2 : K)), ((((4 : K) * (v₃ : K) * c₁)) / ((3 : K)))]⟩,
       ⟨2, 0, [(((-(2 : K) * c₁)) / ((5 : K) * c₂)), ((((20 : K) * (v₂ : K) * c₁ * c₁ - (48 : K) * (v₃ : K) * c₁ * c₁ + (20 : K) * c₁ * c₁)) / ((75 : K) * c₂))]⟩,
       ⟨⟨2, 2, [(-(6 : K)), (-(4 : K) * (v₃ : K) * c₁)]⟩, ⟨2, 2, [((6 : K) * c₁), (-(4 : K) * (v₃ : K) * c₁ * c₁)]⟩, ⟨2, 1, [(((-(3 : K))) / (c₂)), (((-(2 : K) * (v₃ : K) * c₁ + (2 : K) * c₁)) / (c₂))]⟩, ⟨2, 1, [((((3 : K) * c₁)) / (c₂)), (((-(2 : K) * (v₃ : K) * c₁ * c₁)) / (c₂))]⟩⟩,
       ⟨⟨2, 0, [(-(1 : K)), ((((2 : K) * (v₃ : K) * c₁)) / ((3 : K)))]⟩, ⟨2, -1, [(((-(3 : K) * c₂)) / ((10 : K))), ((((5 : K) * (v₂ : K) * c₁ * c₂ - (7 : K) * (v₃ : K) * c₁ * c₂)) / ((25 : K)))]⟩, ⟨2, 1, [(((-(4 : K) * c₁)) / ((3 : K) * c₂ * c₂))]⟩, ⟨2, 0, [(((-(2 : K) * c₁)) / ((5 : K) * c₂)), ((((20 : K) * (v₂ : K) * c₁ * c₁ - (48 : K) * (v₃ : K) * c₁ * c₁ + (20 : K) * c₁ * c₁)) / ((75 : K) * c₂))]⟩⟩,
       ⟨⟨2, 0, [(((-(1 : K))) / ((2 : K))), (((-(v₃ : K) * c₁)) / ((3 : K)))]⟩, ⟨2, 0, [((c₁) / ((6 : K))), ((((v₃ : K) * c₁ * c₁)) / ((9 : K)))]⟩, ⟨2, 0, [(((5 : K)) / ((2 : K) * c₂)), ((((5 : K) * (v₂ : K) * c₁ - (12 : K) * (v₃ : K) * c₁)) / ((3 : K) * c₂))]⟩, ⟨2, 0, [(((-(5 : K) * c₁)) / ((6 : K) * c₂)), (((-(5 : K) * (v₂ : K) * c₁ * c₁ + (12 : K) * (v₃ : K) * c₁ * c₁ - (5 : K) * c₁ * c₁)) / ((9 : K) * c₂))]⟩⟩⟩ := by
  dsimp (config := { zeta := true, beta := true, iota := true, proj := true }) only [B1StepStgCond]
  try generalize h__d3 : (((3 : K) * s * (v₂ : K)) - ((3 : K) * s * (v₃ : K)) + ((3 : K) * s) - ((64 : K) * (v₃ : K))) = d__3 at *
  try generalize h__d5 : (((9 : K) * s * (v₂ : K)) - ((3 : K) * s * (v₃ : K)) + ((9 : K) * s) - ((8 : K) * (v₃ : K))) = d__5 at *
  try generalize h__d2 : (((3 : K) * s) + (8 : K)) = d__2 at *
  try generalize h__d4 : (((5 : K) * s) - (4 : K)) = d__4 at *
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
private theorem cHD3_Bm_lt1_R1_cond {K : Type u} [Field K] [CharZero K]
    (v₁ v₂ v₃ : ℤ) {c₁ c₂ s : K}
    (hc1 : c₁ ≠ 0) (hc2 : c₂ ≠ 0) (hs : s ≠ 0)
    (hv1 : v₁ = 2 * v₃ - 1)
    (hv2 : v₂ ≤ -2)
    (hv3 : v₃ ≤ -1)
    (hcmp : v₂ - v₃ + 1 < 0)
    (hv_nz1 : (v₃ : K) ≠ 0)
    (hs_nz1 : (((3 : K) * s) + (8 : K)) ≠ 0)
    (hs_nz2 : (((3 : K) * s * (v₂ : K)) - ((3 : K) * s * (v₃ : K)) + ((3 : K) * s) - ((64 : K) * (v₃ : K))) ≠ 0)
    (hs_nz3 : (((5 : K) * s) - (4 : K)) ≠ 0)
    (hs_nz4 : (((9 : K) * s * (v₂ : K)) - ((3 : K) * s * (v₃ : K)) + ((9 : K) * s) - ((8 : K) * (v₃ : K))) ≠ 0) :
    B1StepStgCond ⟨.XE (.TL), .XR, .XE (.TL), .XL, .XL, .XE (.TR), .XL, .XL, .XL, .XE (.TE 0), .XL, .XR, .XR, .XE (.TE 0), .XE (.TE 0), .XE (.TE 0)⟩ (2 * v₃ - 1) (v₂) (v₃) (c₁) c₂
      ⟨(-v₁ - 1), 0, (-v₂), (v₁ - v₂)⟩ ⟨(-v₁ - 1), 0, (-v₂), (v₁ - v₂)⟩ ⟨(-v₃), (v₁ - v₃ + 1), (-v₂), (v₁ - v₂)⟩
      ⟨⟨5, 1, [s]⟩, ⟨5, 1, [(((-c₁ * s)) / ((3 : K)))]⟩, ⟨5, 0, [(((2 : K)) / (c₂))]⟩, ⟨5, 0, [(((-(2 : K) * c₁)) / ((3 : K) * c₂))]⟩⟩
      ⟨⟨5, 1, [(1 : K)]⟩, ⟨5, 1, [(((-c₁)) / ((4 : K)))]⟩, ⟨5, 0, [(((3 : K)) / (c₂))]⟩, ⟨5, 0, [(((-(3 : K) * c₁)) / ((4 : K) * c₂))]⟩⟩
      ⟨⟨2, 0, [(((-(1 : K))) / ((2 : K))), (((-(v₃ : K) * c₁)) / ((3 : K)))]⟩, ⟨2, 0, [((c₁) / ((6 : K))), ((((v₃ : K) * c₁ * c₁)) / ((9 : K)))]⟩, ⟨2, 0, [(((5 : K)) / ((2 : K) * c₂)), ((((5 : K) * (v₂ : K) * c₁ - (12 : K) * (v₃ : K) * c₁)) / ((3 : K) * c₂))]⟩, ⟨2, 0, [(((-(5 : K) * c₁)) / ((6 : K) * c₂)), (((-(5 : K) * (v₂ : K) * c₁ * c₁ + (12 : K) * (v₃ : K) * c₁ * c₁ - (5 : K) * c₁ * c₁)) / ((9 : K) * c₂))]⟩⟩
      ⟨(-2 * v₁ + v₃ - 2), (-v₁ + v₃ - 1), (-v₂), (v₁ - v₂)⟩ ⟨(-v₃), (v₁ + v₂ - v₃ + 2), (-2 * v₂ - 1), (v₁ - v₂)⟩ ⟨(-v₃), (v₁ - v₃ + 1), (-v₂), (v₁ - v₂)⟩
      ⟨⟨2, 1, [(((-(2 : K) * c₁ * s)) / ((3 : K) * c₂))]⟩,
       ⟨2, 1, [(((-(3 : K) * c₁)) / ((4 : K) * c₂))]⟩,
       ⟨2, 0, [((((5 : K) * c₁)) / ((12 : K) * c₂)), ((((5 : K) * (v₂ : K) * c₁ * c₁ - (7 : K) * (v₃ : K) * c₁ * c₁ + (5 : K) * c₁ * c₁)) / ((18 : K) * c₂))]⟩,
       ⟨2, 2, [s]⟩,
       ⟨2, 0, [(((-(1 : K))) / (c₂)), (((-(4 : K) * (v₃ : K) * c₁ + (3 : K) * c₁ * s)) / ((6 : K) * c₂))]⟩,
       ⟨2, 1, [(((-(5 : K) * c₁ * s)) / ((2 : K) * c₂ * c₂)), (((-(5 : K) * (v₂ : K) * c₁ * c₁ * s + (12 : K) * (v₃ : K) * c₁ * c₁ * s - (5 : K) * c₁ * c₁ * s)) / ((3 : K) * c₂ * c₂))]⟩,
       ⟨2, 0, [(((-(5 : K) * c₁)) / ((3 : K) * c₂ * c₂)), (((-(20 : K) * (v₂ : K) * c₁ * c₁ + (48 : K) * (v₃ : K) * c₁ * c₁ + (15 : K) * c₁ * c₁ * s)) / ((18 : K) * c₂ * c₂))]⟩,
       ⟨2, 0, [((((5 : K) * c₁ * c₁)) / ((8 : K) * c₂ * c₂)), ((((5 : K) * (v₂ : K) * c₁ * c₁ * c₁ - (12 : K) * (v₃ : K) * c₁ * c₁ * c₁ + (5 : K) * c₁ * c₁ * c₁)) / ((12 : K) * c₂ * c₂))]⟩,
       ⟨2, 2, [(((c₁ * s)) / ((3 : K) * c₂)), ((((2 : K) * (v₃ : K) * c₁ * c₁ * s)) / ((9 : K) * c₂))]⟩,
       ⟨2, 0, [((((5 : K) * c₁ * c₁ * c₁)) / ((24 : K) * c₂ * c₂ * c₂)), ((((5 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (7 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ + (5 : K) * c₁ * c₁ * c₁ * c₁)) / ((36 : K) * c₂ * c₂ * c₂))]⟩,
       ⟨2, 2, [(((-(5 : K) * c₁ * c₁ * c₁ * s)) / ((24 : K) * c₂ * c₂)), (((-(5 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s + (12 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s - (5 : K) * c₁ * c₁ * c₁ * c₁ * s)) / ((36 : K) * c₂ * c₂))]⟩,
       ⟨2, 2, [(((-c₁ * c₁ * s)) / ((8 : K) * c₂)), (((-(v₃ : K) * c₁ * c₁ * c₁ * s)) / ((12 : K) * c₂))]⟩,
       ⟨2, 1, [(((c₁ * c₁)) / ((12 : K) * c₂)), ((((4 : K) * (v₃ : K) * c₁ * c₁ * c₁ + (3 : K) * c₁ * c₁ * c₁ * s)) / ((72 : K) * c₂))]⟩,
       ⟨2, 2, [((((5 : K) * c₁ * c₁ * c₁ * s)) / ((24 : K) * c₂ * c₂ * c₂)), ((((5 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s - (7 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s + (5 : K) * c₁ * c₁ * c₁ * c₁ * s)) / ((36 : K) * c₂ * c₂ * c₂))]⟩,
       ⟨2, 2, [(((-c₁ * s)) / ((3 : K)))]⟩,
       ⟨2, 0, [((c₁) / ((3 : K) * c₂)), ((((2 : K) * (v₃ : K) * c₁ * c₁)) / ((9 : K) * c₂))]⟩,
       ⟨2, -1, [(((-(2 : K) * c₂ * c₂)) / ((5 : K) * c₁ * s)), ((((20 : K) * (v₂ : K) * c₂ * c₂ - (48 : K) * (v₃ : K) * c₂ * c₂ - (15 : K) * c₂ * c₂ * s + (20 : K) * c₂ * c₂)) / ((75 : K) * s))]⟩,
       ⟨2, 0, [(((-(3 : K) * c₁)) / ((8 : K)))]⟩,
       ⟨2, 0, [(1 : K), (((-c₁ * s)) / ((2 : K)))]⟩,
       ⟨2, 0, [(1 : K), (((c₁ * s)) / ((2 : K)))]⟩,
       ⟨2, 0, [(1 : K), (((-(3 : K) * c₁ * s - (4 : K) * c₁)) / ((6 : K)))]⟩,
       ⟨2, 0, [c₁, (((-(2 : K) * (v₃ : K) * c₁ * c₁ * s + c₁ * c₁ * s)) / ((2 : K)))]⟩,
       ⟨2, 0, [c₂, (((-(v₂ : K) * c₁ * c₂ * s)) / ((2 : K)))]⟩,
       ⟨1, 0, [(1 : K)]⟩,
       ⟨1, 0, [c₁]⟩,
       ⟨1, 0, [c₂]⟩,
       ⟨2, 0, [(1 : K), ((((v₃ : K) * c₁ * s)) / ((2 : K)))]⟩,
       ⟨2, 0, [c₁, (((-(6 : K) * (v₃ : K) * c₁ * c₁ * s - (8 : K) * (v₃ : K) * c₁ * c₁ + (3 : K) * c₁ * c₁ * s + (4 : K) * c₁ * c₁)) / ((6 : K)))]⟩,
       ⟨2, 0, [c₂, (((-(3 : K) * (v₂ : K) * c₁ * c₂ * s - (4 : K) * (v₂ : K) * c₁ * c₂)) / ((6 : K)))]⟩,
       ⟨2, 0, [(1 : K), (((-(3 : K) * (v₃ : K) * c₁ * s - (4 : K) * (v₃ : K) * c₁)) / ((6 : K)))]⟩,
       ⟨2, 0, [(((-c₁)) / (c₂)), ((((3 : K) * (v₃ : K) * c₁ * c₁ * s - (2 : K) * (v₃ : K) * c₁ * c₁)) / ((3 : K) * c₂))]⟩,
       ⟨2, 0, [(-(1 : K)), ((((3 : K) * (v₂ : K) * c₁ * s - (4 : K) * (v₃ : K) * c₁ + (3 : K) * c₁ * s)) / ((6 : K)))]⟩,
       ⟨2, 0, [((c₁) / ((3 : K) * c₂)), (((-(3 : K) * (v₂ : K) * c₁ * c₁ * s + (8 : K) * (v₃ : K) * c₁ * c₁ - (3 : K) * c₁ * c₁ * s)) / ((18 : K) * c₂))]⟩,
       ⟨1, 1, [(((-(5 : K) * c₁ * c₁ * s)) / ((2 : K) * c₂ * c₂))]⟩,
       ⟨2, 0, [(1 : K)]⟩,
       ⟨2, 0, [((((5 : K) * c₁ * c₁)) / ((8 : K) * c₂ * c₂)), ((((20 : K) * (v₂ : K) * c₁ * c₁ * c₁ - (15 : K) * (v₃ : K) * c₁ * c₁ * c₁ * s - (68 : K) * (v₃ : K) * c₁ * c₁ * c₁ + (20 : K) * c₁ * c₁ * c₁)) / ((48 : K) * c₂ * c₂))]⟩,
       ⟨2, 0, [(((-(25 : K) * c₁ * c₁ * c₁)) / ((24 : K) * c₂ * c₂ * c₂)), ((((75 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s - (100 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (480 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ + (75 : K) * c₁ * c₁ * c₁ * c₁ * s - (100 : K) * c₁ * c₁ * c₁ * c₁)) / ((144 : K) * c₂ * c₂ * c₂))]⟩,
       ⟨2, 0, [(((-(25 : K) * c₁ * c₁)) / ((24 : K) * c₂ * c₂)), (((-(25 : K) * (v₂ : K) * c₁ * c₁ * c₁ + (60 : K) * (v₃ : K) * c₁ * c₁ * c₁ * s + (140 : K) * (v₃ : K) * c₁ * c₁ * c₁ - (25 : K) * c₁ * c₁ * c₁)) / ((36 : K) * c₂ * c₂))]⟩,
       ⟨2, 0, [((((25 : K) * c₁ * c₁ * c₁)) / ((24 : K) * c₂ * c₂ * c₂)), (((-(75 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s + (100 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (480 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ - (75 : K) * c₁ * c₁ * c₁ * c₁ * s + (100 : K) * c₁ * c₁ * c₁ * c₁)) / ((144 : K) * c₂ * c₂ * c₂))]⟩,
       ⟨2, 0, [((((25 : K) * c₁ * c₁ * c₁ * c₁)) / ((24 : K) * c₂ * c₂ * c₂ * c₂)), (((-(75 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s + (100 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (75 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s - (380 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (75 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s + (100 : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / ((144 : K) * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨2, 0, [((((25 : K) * c₁ * c₁ * c₁ * c₁)) / ((24 : K) * c₂ * c₂ * c₂ * c₂)), (((-(75 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s + (100 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (150 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s - (380 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (75 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s + (100 : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / ((144 : K) * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨2, 0, [((((25 : K) * c₁ * c₁ * c₁ * c₁)) / ((36 : K) * c₂ * c₂ * c₂ * c₂)), (((-(225 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s + (200 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (75 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s - (660 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (225 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s + (200 : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / ((432 : K) * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨2, 0, [((((5 : K) * c₁ * c₁ * c₁)) / ((4 : K) * c₂ * c₂ * c₂)), ((((60 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (165 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s - (254 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ + (60 : K) * c₁ * c₁ * c₁ * c₁)) / ((72 : K) * c₂ * c₂ * c₂))]⟩,
       ⟨2, 0, [((((35 : K) * c₁ * c₁ * c₁)) / ((24 : K) * c₂ * c₂ * c₂)), (((-(15 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s + (140 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (330 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s - (536 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ - (15 : K) * c₁ * c₁ * c₁ * c₁ * s + (140 : K) * c₁ * c₁ * c₁ * c₁)) / ((144 : K) * c₂ * c₂ * c₂))]⟩,
       ⟨2, 0, [(-(1 : K)), ((((v₃ : K) * c₁ * s)) / ((2 : K)))]⟩,
       ⟨2, 0, [(((-(2 : K))) / ((3 : K))), ((((3 : K) * (v₂ : K) * c₁ * s - (9 : K) * (v₃ : K) * c₁ * s - (4 : K) * (v₃ : K) * c₁ + (3 : K) * c₁ * s)) / ((18 : K)))]⟩,
       ⟨2, 0, [(((-(7 : K) * c₂)) / ((5 : K) * c₁)), (((-(90 : K) * (v₂ : K) * c₂ * s + (225 : K) * (v₃ : K) * c₂ * s + (4 : K) * (v₃ : K) * c₂ - (90 : K) * c₂ * s)) / ((150 : K)))]⟩,
       ⟨2, 0, [(-(1 : K)), (((-(v₃ : K) * c₁ * s)) / ((2 : K)))]⟩,
       ⟨2, 0, [(((-(3 : K))) / ((2 : K))), (((-(3 : K) * (v₂ : K) * c₁ * s + (9 : K) * (v₃ : K) * c₁ * s + (4 : K) * (v₃ : K) * c₁ - (3 : K) * c₁ * s)) / ((8 : K)))]⟩,
       ⟨2, 0, [(((-(5 : K) * c₁)) / ((7 : K) * c₂)), ((((90 : K) * (v₂ : K) * c₁ * c₁ * s - (225 : K) * (v₃ : K) * c₁ * c₁ * s - (4 : K) * (v₃ : K) * c₁ * c₁ + (90 : K) * c₁ * c₁ * s)) / ((294 : K) * c₂))]⟩,
       ⟨⟨2, 2, [(-s), (((-(v₃ : K) * c₁ * s * s)) / ((2 : K)))]⟩, ⟨1, 2, [(((c₁ * s)) / ((2 : K)))]⟩, ⟨1, 0, [(((1 : K)) / (c₂))]⟩, ⟨2, 0, [(((-c₁)) / ((2 : K) * c₂)), (((-(3 : K) * (v₂ : K) * c₁ * c₁ * s + (9 : K) * (v₃ : K) * c₁ * c₁ * s - (4 : K) * (v₃ : K) * c₁ * c₁ - (3 : K) * c₁ * c₁ * s)) / ((24 : K) * c₂))]⟩⟩,
       ⟨⟨2, 0, [(-(1 : K)), ((((v₃ : K) * c₁ * s)) / ((2 : K)))]⟩, ⟨2, -1, [(((-(2 : K) * c₂)) / ((7 : K) * s)), ((((18 : K) * (v₂ : K) * c₁ * c₂ * s + (28 : K) * (v₂ : K) * c₁ * c₂ - (24 : K) * (v₃ : K) * c₁ * c₂ * s - (68 : K) * (v₃ : K) * c₁ * c₂ - (3 : K) * c₁ * c₂ * s + (28 : K) * c₁ * c₂)) / ((147 : K) * s))]⟩, ⟨2, 1, [(((-(5 : K) * c₁ * s)) / ((2 : K) * c₂ * c₂)), (((-(5 : K) * (v₂ : K) * c₁ * c₁ * s + (12 : K) * (v₃ : K) * c₁ * c₁ * s - (5 : K) * c₁ * c₁ * s)) / ((3 : K) * c₂ * c₂))]⟩, ⟨2, 0, [(((-(5 : K) * c₁)) / ((7 : K) * c₂)), ((((90 : K) * (v₂ : K) * c₁ * c₁ * s - (225 : K) * (v₃ : K) * c₁ * c₁ * s - (4 : K) * (v₃ : K) * c₁ * c₁ + (90 : K) * c₁ * c₁ * s)) / ((294 : K) * c₂))]⟩⟩,
       ⟨⟨1, 0, [(((-(2 : K))) / ((3 : K)))]⟩, ⟨1, 0, [((c₁) / ((4 : K)))]⟩, ⟨1, 0, [(((7 : K)) / ((3 : K) * c₂))]⟩, ⟨1, 0, [(((-(7 : K) * c₁)) / ((8 : K) * c₂))]⟩⟩⟩ := by
  dsimp (config := { zeta := true, beta := true, iota := true, proj := true }) only [B1StepStgCond]
  try generalize h__d3 : (((3 : K) * s * (v₂ : K)) - ((3 : K) * s * (v₃ : K)) + ((3 : K) * s) - ((64 : K) * (v₃ : K))) = d__3 at *
  try generalize h__d5 : (((9 : K) * s * (v₂ : K)) - ((3 : K) * s * (v₃ : K)) + ((9 : K) * s) - ((8 : K) * (v₃ : K))) = d__5 at *
  try generalize h__d2 : (((3 : K) * s) + (8 : K)) = d__2 at *
  try generalize h__d4 : (((5 : K) * s) - (4 : K)) = d__4 at *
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
private theorem cHD3_Bm_lt1_R2_cond {K : Type u} [Field K] [CharZero K]
    (v₁ v₂ v₃ : ℤ) {c₁ c₂ s : K}
    (hc1 : c₁ ≠ 0) (hc2 : c₂ ≠ 0) (hs : s ≠ 0)
    (hv1 : v₁ = 2 * v₃ - 1)
    (hv2 : v₂ ≤ -2)
    (hv3 : v₃ ≤ -1)
    (hcmp : v₂ - v₃ + 1 < 0)
    (hv_nz1 : (v₃ : K) ≠ 0)
    (hs_nz1 : (((3 : K) * s) + (8 : K)) ≠ 0)
    (hs_nz2 : (((3 : K) * s * (v₂ : K)) - ((3 : K) * s * (v₃ : K)) + ((3 : K) * s) - ((64 : K) * (v₃ : K))) ≠ 0)
    (hs_nz3 : (((5 : K) * s) - (4 : K)) ≠ 0)
    (hs_nz4 : (((9 : K) * s * (v₂ : K)) - ((3 : K) * s * (v₃ : K)) + ((9 : K) * s) - ((8 : K) * (v₃ : K))) ≠ 0) :
    B1StepStgCond ⟨.XE (.TL), .XR, .XE (.TL), .XL, .XL, .XE (.TR), .XL, .XL, .XL, .XL, .XL, .XR, .XR, .XE (.TE 0), .XE (.TE 0), .XE (.TE 1)⟩ (2 * v₃ - 1) (v₂) (v₃) (c₁) c₂
      ⟨(-v₁ - 1), 0, (-v₂), (v₁ - v₂)⟩ ⟨(-v₃), (v₁ + v₂ - v₃ + 2), (-2 * v₂ - 1), (v₁ - v₂)⟩ ⟨(-v₃), (v₁ + v₂ - v₃ + 2), (-2 * v₂ - 1), (v₁ - v₂)⟩
      ⟨⟨5, 1, [(1 : K)]⟩, ⟨5, 1, [(((-c₁)) / ((2 : K)))]⟩, ⟨5, 0, [(((1 : K)) / (c₂))]⟩, ⟨5, 0, [(((-c₁)) / ((2 : K) * c₂))]⟩⟩
      ⟨⟨2, 0, [(-(1 : K)), ((((v₃ : K) * c₁ * s)) / ((2 : K)))]⟩, ⟨2, -1, [(((-(2 : K) * c₂)) / ((7 : K) * s)), ((((18 : K) * (v₂ : K) * c₁ * c₂ * s + (28 : K) * (v₂ : K) * c₁ * c₂ - (24 : K) * (v₃ : K) * c₁ * c₂ * s - (68 : K) * (v₃ : K) * c₁ * c₂ - (3 : K) * c₁ * c₂ * s + (28 : K) * c₁ * c₂)) / ((147 : K) * s))]⟩, ⟨2, 1, [(((-(5 : K) * c₁ * s)) / ((2 : K) * c₂ * c₂)), (((-(5 : K) * (v₂ : K) * c₁ * c₁ * s + (12 : K) * (v₃ : K) * c₁ * c₁ * s - (5 : K) * c₁ * c₁ * s)) / ((3 : K) * c₂ * c₂))]⟩, ⟨2, 0, [(((-(5 : K) * c₁)) / ((7 : K) * c₂)), ((((90 : K) * (v₂ : K) * c₁ * c₁ * s - (225 : K) * (v₃ : K) * c₁ * c₁ * s - (4 : K) * (v₃ : K) * c₁ * c₁ + (90 : K) * c₁ * c₁ * s)) / ((294 : K) * c₂))]⟩⟩
      ⟨⟨2, 0, [(-(1 : K)), ((((2 : K) * (v₃ : K) * c₁)) / ((3 : K)))]⟩, ⟨2, -1, [(((-(3 : K) * c₂)) / ((10 : K))), ((((5 : K) * (v₂ : K) * c₁ * c₂ - (7 : K) * (v₃ : K) * c₁ * c₂)) / ((25 : K)))]⟩, ⟨2, 1, [(((-(4 : K) * c₁)) / ((3 : K) * c₂ * c₂))]⟩, ⟨2, 0, [(((-(2 : K) * c₁)) / ((5 : K) * c₂)), ((((20 : K) * (v₂ : K) * c₁ * c₁ - (48 : K) * (v₃ : K) * c₁ * c₁ + (20 : K) * c₁ * c₁)) / ((75 : K) * c₂))]⟩⟩
      ⟨(-v₁ - 1), 0, (-v₂), (v₁ - v₂)⟩ ⟨(-v₃), (v₁ + v₂ - v₃ + 2), (-3 * v₂ - 2), (v₁ - 2 * v₂ - 1)⟩ ⟨(-v₃), (v₁ + v₂ - v₃ + 2), (-v₂), (v₁ + 1)⟩
      ⟨⟨2, 1, [(((-c₁)) / ((2 : K) * c₂))]⟩,
       ⟨2, 0, [((((5 : K) * c₁)) / ((7 : K) * c₂)), (((-(45 : K) * (v₂ : K) * c₁ * c₁ * s + (60 : K) * (v₃ : K) * c₁ * c₁ * s + (2 : K) * (v₃ : K) * c₁ * c₁ - (45 : K) * c₁ * c₁ * s)) / ((147 : K) * c₂))]⟩,
       ⟨2, 0, [((((2 : K) * c₁)) / ((5 : K) * c₂)), (((-(20 : K) * (v₂ : K) * c₁ * c₁ + (28 : K) * (v₃ : K) * c₁ * c₁ - (20 : K) * c₁ * c₁)) / ((75 : K) * c₂))]⟩,
       ⟨2, 1, [(-(1 : K)), ((((v₃ : K) * c₁ * s)) / ((2 : K)))]⟩,
       ⟨2, 0, [(((-(1 : K))) / (c₂)), ((((8 : K) * (v₃ : K) * c₁ + (9 : K) * c₁ * s)) / ((12 : K) * c₂))]⟩,
       ⟨2, 2, [(((c₁ * c₁ * s)) / (c₂ * c₂ * c₂))]⟩,
       ⟨2, 1, [((((2 : K) * c₁ * c₁)) / ((3 : K) * c₂ * c₂ * c₂)), (((-c₁ * c₁ * c₁ * s)) / ((2 : K) * c₂ * c₂ * c₂))]⟩,
       ⟨2, 0, [((((2 : K) * c₁ * c₁)) / ((7 : K) * c₂ * c₂)), (((-(18 : K) * (v₂ : K) * c₁ * c₁ * c₁ * s - (28 : K) * (v₂ : K) * c₁ * c₁ * c₁ + (45 : K) * (v₃ : K) * c₁ * c₁ * c₁ * s + (68 : K) * (v₃ : K) * c₁ * c₁ * c₁ - (18 : K) * c₁ * c₁ * c₁ * s - (28 : K) * c₁ * c₁ * c₁)) / ((147 : K) * c₂ * c₂))]⟩,
       ⟨2, 1, [(((-c₁)) / ((2 : K) * c₂)), ((((3 : K) * (v₃ : K) * c₁ * c₁ * s + (4 : K) * (v₃ : K) * c₁ * c₁)) / ((12 : K) * c₂))]⟩,
       ⟨2, 0, [(((c₁ * c₁ * c₁)) / ((7 : K) * c₂ * c₂ * c₂)), (((-(18 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s - (28 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (45 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s + (40 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ - (18 : K) * c₁ * c₁ * c₁ * c₁ * s - (28 : K) * c₁ * c₁ * c₁ * c₁)) / ((294 : K) * c₂ * c₂ * c₂))]⟩,
       ⟨2, 1, [(((c₁ * c₁ * c₁)) / ((7 : K) * c₂ * c₂)), (((-(9 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s - (14 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (12 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s + (34 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ - (9 : K) * c₁ * c₁ * c₁ * c₁ * s - (14 : K) * c₁ * c₁ * c₁ * c₁)) / ((147 : K) * c₂ * c₂))]⟩,
       ⟨2, 0, [(((-(3 : K) * c₁)) / ((14 : K))), ((((9 : K) * (v₂ : K) * c₁ * c₁ * s + (14 : K) * (v₂ : K) * c₁ * c₁ - (12 : K) * (v₃ : K) * c₁ * c₁ * s - (20 : K) * (v₃ : K) * c₁ * c₁ + (9 : K) * c₁ * c₁ * s)) / ((98 : K)))]⟩,
       ⟨2, -1, [((c₁) / ((7 : K) * s)), (((-(36 : K) * (v₂ : K) * c₁ * c₁ * s - (56 : K) * (v₂ : K) * c₁ * c₁ + (48 : K) * (v₃ : K) * c₁ * c₁ * s + (80 : K) * (v₃ : K) * c₁ * c₁ + (69 : K) * c₁ * c₁ * s - (56 : K) * c₁ * c₁)) / ((588 : K) * s))]⟩,
       ⟨2, 1, [(((-c₁ * c₁ * c₁)) / ((7 : K) * c₂ * c₂ * c₂)), ((((9 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s + (14 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (12 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s - (20 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ + (9 : K) * c₁ * c₁ * c₁ * c₁ * s + (14 : K) * c₁ * c₁ * c₁ * c₁)) / ((147 : K) * c₂ * c₂ * c₂))]⟩,
       ⟨2, 1, [((c₁) / ((2 : K))), (((-(v₃ : K) * c₁ * c₁ * s)) / ((4 : K)))]⟩,
       ⟨2, 0, [((c₁) / ((2 : K) * c₂)), (((-(v₃ : K) * c₁ * c₁)) / ((3 : K) * c₂))]⟩,
       ⟨2, -2, [(((c₂ * c₂ * c₂)) / (s * c₁ * c₁)), ((((5 : K) * c₂ * c₂ * c₂)) / ((4 : K) * c₁))]⟩,
       ⟨2, -1, [((((3 : K) * c₂)) / ((7 : K))), (((-(18 : K) * (v₂ : K) * c₁ * c₂ * s - (28 : K) * (v₂ : K) * c₁ * c₂ + (45 : K) * (v₃ : K) * c₁ * c₂ * s + (68 : K) * (v₃ : K) * c₁ * c₂ - (18 : K) * c₁ * c₂ * s)) / ((98 : K)))]⟩,
       ⟨2, 0, [(1 : K), (((-(3 : K) * c₁ * s)) / ((4 : K)))]⟩,
       ⟨2, 0, [(1 : K), ((((5 : K) * c₁ * s)) / ((4 : K)))]⟩,
       ⟨2, 0, [(1 : K), (((-(9 : K) * c₁ * s + (8 : K) * c₁)) / ((12 : K)))]⟩,
       ⟨2, 0, [c₁, (((-(6 : K) * (v₃ : K) * c₁ * c₁ * s + (3 : K) * c₁ * c₁ * s)) / ((4 : K)))]⟩,
       ⟨2, 0, [c₂, (((-(3 : K) * (v₂ : K) * c₁ * c₂ * s)) / ((4 : K)))]⟩,
       ⟨1, 0, [(1 : K)]⟩,
       ⟨1, 0, [c₁]⟩,
       ⟨1, 0, [c₂]⟩,
       ⟨2, 0, [(1 : K), ((((5 : K) * (v₃ : K) * c₁ * s)) / ((4 : K)))]⟩,
       ⟨1, 0, [c₁]⟩,
       ⟨2, 0, [c₂, (((-(9 : K) * (v₂ : K) * c₁ * c₂ * s + (8 : K) * (v₂ : K) * c₁ * c₂)) / ((12 : K)))]⟩,
       ⟨2, 0, [(1 : K), (((-(9 : K) * (v₃ : K) * c₁ * s + (8 : K) * (v₃ : K) * c₁)) / ((12 : K)))]⟩,
       ⟨2, 0, [(((-c₁)) / (c₂)), ((((9 : K) * (v₃ : K) * c₁ * c₁ * s + (4 : K) * (v₃ : K) * c₁ * c₁)) / ((6 : K) * c₂))]⟩,
       ⟨2, 0, [(-(1 : K)), ((((9 : K) * (v₂ : K) * c₁ * s + (8 : K) * (v₃ : K) * c₁ + (9 : K) * c₁ * s)) / ((12 : K)))]⟩,
       ⟨2, 0, [((c₁) / ((2 : K) * c₂)), (((-(9 : K) * (v₂ : K) * c₁ * c₁ * s - (16 : K) * (v₃ : K) * c₁ * c₁ - (9 : K) * c₁ * c₁ * s)) / ((24 : K) * c₂))]⟩,
       ⟨1, 2, [(((c₁ * c₁ * c₁ * s)) / (c₂ * c₂ * c₂))]⟩,
       ⟨2, 0, [(1 : K)]⟩,
       ⟨2, 0, [((((2 : K) * c₁ * c₁)) / ((7 : K) * c₂ * c₂)), (((-(36 : K) * (v₂ : K) * c₁ * c₁ * c₁ * s - (56 : K) * (v₂ : K) * c₁ * c₁ * c₁ + (27 : K) * (v₃ : K) * c₁ * c₁ * c₁ * s + (192 : K) * (v₃ : K) * c₁ * c₁ * c₁ - (36 : K) * c₁ * c₁ * c₁ * s - (56 : K) * c₁ * c₁ * c₁)) / ((294 : K) * c₂ * c₂))]⟩,
       ⟨2, 1, [((((4 : K) * c₁ * c₁ * c₁ * c₁)) / ((21 : K) * c₂ * c₂ * c₂ * c₂)), (((-(99 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s + (90 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s + (136 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (99 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s - (56 : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / ((441 : K) * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨2, 0, [((((2 : K) * c₁ * c₁)) / ((7 : K) * c₂ * c₂)), (((-(18 : K) * (v₂ : K) * c₁ * c₁ * c₁ * s - (28 : K) * (v₂ : K) * c₁ * c₁ * c₁ + (45 : K) * (v₃ : K) * c₁ * c₁ * c₁ * s + (68 : K) * (v₃ : K) * c₁ * c₁ * c₁ - (18 : K) * c₁ * c₁ * c₁ * s - (28 : K) * c₁ * c₁ * c₁)) / ((147 : K) * c₂ * c₂))]⟩,
       ⟨2, 1, [(((-(4 : K) * c₁ * c₁ * c₁ * c₁)) / ((21 : K) * c₂ * c₂ * c₂ * c₂)), ((((99 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s - (90 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s - (136 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (99 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s + (56 : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / ((441 : K) * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨2, 1, [(((-(4 : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / ((21 : K) * c₂ * c₂ * c₂ * c₂ * c₂)), ((((99 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s - (69 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s - (80 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (99 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s + (56 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / ((441 : K) * c₂ * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨2, 1, [(((-(4 : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / ((21 : K) * c₂ * c₂ * c₂ * c₂ * c₂)), ((((99 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s + (36 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s - (80 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (99 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s + (56 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / ((441 : K) * c₂ * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨2, 1, [(((-(4 : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / ((21 : K) * c₂ * c₂ * c₂ * c₂ * c₂)), ((((261 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s - (285 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s - (104 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (261 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s + (112 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / ((882 : K) * c₂ * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨2, 0, [(((-c₁ * c₁ * c₁)) / ((7 : K) * c₂ * c₂ * c₂)), ((((36 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s + (56 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (111 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s - (24 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ + (36 : K) * c₁ * c₁ * c₁ * c₁ * s + (56 : K) * c₁ * c₁ * c₁ * c₁)) / ((588 : K) * c₂ * c₂ * c₂))]⟩,
       ⟨1, 1, [(((-(9 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s + (3 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s + (8 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ - (9 : K) * c₁ * c₁ * c₁ * c₁ * s)) / ((84 : K) * c₂ * c₂ * c₂))]⟩,
       ⟨2, 0, [(-(1 : K)), ((((5 : K) * (v₃ : K) * c₁ * s)) / ((4 : K)))]⟩,
       ⟨2, 0, [(-(1 : K)), ((((9 : K) * (v₂ : K) * c₁ * s - (21 : K) * (v₃ : K) * c₁ * s + (8 : K) * (v₃ : K) * c₁ + (9 : K) * c₁ * s)) / ((24 : K)))]⟩,
       ⟨1, 0, [(((-(9 : K) * (v₂ : K) * c₂ * c₂ * s + (3 : K) * (v₃ : K) * c₂ * c₂ * s + (8 : K) * (v₃ : K) * c₂ * c₂ - (9 : K) * c₂ * c₂ * s)) / ((16 : K) * c₁))]⟩,
       ⟨2, 0, [(-(1 : K)), (((-(5 : K) * (v₃ : K) * c₁ * s)) / ((4 : K)))]⟩,
       ⟨2, 0, [(-(1 : K)), (((-(9 : K) * (v₂ : K) * c₁ * s + (21 : K) * (v₃ : K) * c₁ * s - (8 : K) * (v₃ : K) * c₁ - (9 : K) * c₁ * s)) / ((24 : K)))]⟩,
       ⟨1, 0, [(((-(16 : K) * c₁)) / (c₂ * c₂ * (((9 : K) * s * (v₂ : K)) - ((3 : K) * s * (v₃ : K)) + ((9 : K) * s) - ((8 : K) * (v₃ : K)))))]⟩,
       ⟨⟨2, 1, [(1 : K), ((((3 : K) * (v₃ : K) * c₁ * s)) / ((4 : K)))]⟩, ⟨1, 1, [(((-c₁)) / ((2 : K)))]⟩, ⟨1, 0, [(((1 : K)) / (c₂))]⟩, ⟨2, 0, [(((-c₁)) / ((2 : K) * c₂)), (((-(9 : K) * (v₂ : K) * c₁ * c₁ * s + (21 : K) * (v₃ : K) * c₁ * c₁ * s + (8 : K) * (v₃ : K) * c₁ * c₁ - (9 : K) * c₁ * c₁ * s)) / ((48 : K) * c₂))]⟩⟩,
       ⟨⟨1, 0, [(-(1 : K))]⟩, ⟨1, -2, [((((16 : K) * c₂)) / (c₁ * s * (((9 : K) * s * (v₂ : K)) - ((3 : K) * s * (v₃ : K)) + ((9 : K) * s) - ((8 : K) * (v₃ : K)))))]⟩, ⟨1, 2, [(((c₁ * c₁ * s)) / (c₂ * c₂ * c₂))]⟩, ⟨1, 0, [(((-(16 : K) * c₁)) / (c₂ * c₂ * (((9 : K) * s * (v₂ : K)) - ((3 : K) * s * (v₃ : K)) + ((9 : K) * s) - ((8 : K) * (v₃ : K)))))]⟩⟩,
       ⟨⟨1, 0, [(-(1 : K))]⟩, ⟨1, -1, [(((-(3 : K) * c₂)) / ((7 : K)))]⟩, ⟨1, 1, [(((-(9 : K) * (v₂ : K) * c₁ * s + (3 : K) * (v₃ : K) * c₁ * s + (8 : K) * (v₃ : K) * c₁ - (9 : K) * c₁ * s)) / ((24 : K) * c₂))]⟩, ⟨1, 0, [(((-(9 : K) * (v₂ : K) * c₁ * s + (3 : K) * (v₃ : K) * c₁ * s + (8 : K) * (v₃ : K) * c₁ - (9 : K) * c₁ * s)) / ((56 : K)))]⟩⟩⟩ := by
  dsimp (config := { zeta := true, beta := true, iota := true, proj := true }) only [B1StepStgCond]
  try generalize h__d3 : (((3 : K) * s * (v₂ : K)) - ((3 : K) * s * (v₃ : K)) + ((3 : K) * s) - ((64 : K) * (v₃ : K))) = d__3 at *
  try generalize h__d5 : (((9 : K) * s * (v₂ : K)) - ((3 : K) * s * (v₃ : K)) + ((9 : K) * s) - ((8 : K) * (v₃ : K))) = d__5 at *
  try generalize h__d2 : (((3 : K) * s) + (8 : K)) = d__2 at *
  try generalize h__d4 : (((5 : K) * s) - (4 : K)) = d__4 at *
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
      ⟨by b1_om, by b1_om, by b1_om, by b1_zto, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-1 : K) ≠ 0)) hc1) hc1) hc1) hc1) hs_nz4) (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (84 : K) ≠ 0)) hc2) hc2) hc2))⟩, by b1_jp⟩,
     ⟨⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (4 : K) ≠ 0)) hc1) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (21 : K) ≠ 0)) hc2) hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (4 : K) ≠ 0)) hc1) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (21 : K) ≠ 0)) hc2) hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (4 : K) ≠ 0)) hc1) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (21 : K) ≠ 0)) hc2) hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (by norm_num : (-1 : K) ≠ 0), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (by norm_num : (-1 : K) ≠ 0), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-1 : K) ≠ 0)) hc2) hc2) hs_nz4) (mul_ne_zero ((by norm_num : (16 : K) ≠ 0)) hc1)), by b1_om, by b1_om, by b1_eq⟩,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp⟩⟩

set_option linter.unusedVariables false in
set_option maxHeartbeats 2400000 in
private theorem cHD3_Bm_lt1_R3_cond {K : Type u} [Field K] [CharZero K]
    (v₁ v₂ v₃ : ℤ) {c₁ c₂ s : K}
    (hc1 : c₁ ≠ 0) (hc2 : c₂ ≠ 0) (hs : s ≠ 0)
    (hv1 : v₁ = 2 * v₃ - 1)
    (hv2 : v₂ ≤ -2)
    (hv3 : v₃ ≤ -1)
    (hcmp : v₂ - v₃ + 1 < 0)
    (hv_nz1 : (v₃ : K) ≠ 0)
    (hs_nz1 : (((3 : K) * s) + (8 : K)) ≠ 0)
    (hs_nz2 : (((3 : K) * s * (v₂ : K)) - ((3 : K) * s * (v₃ : K)) + ((3 : K) * s) - ((64 : K) * (v₃ : K))) ≠ 0)
    (hs_nz3 : (((5 : K) * s) - (4 : K)) ≠ 0)
    (hs_nz4 : (((9 : K) * s * (v₂ : K)) - ((3 : K) * s * (v₃ : K)) + ((9 : K) * s) - ((8 : K) * (v₃ : K))) ≠ 0) :
    B1StepStgCond ⟨.XE (.TL), .XR, .XE (.TL), .XL, .XL, .XE (.TR), .XL, .XL, .XL, .XE (.TE 1), .XL, .XR, .XR, .XL, .XE (.TL), .XL⟩ (2 * v₃ - 1) (v₂) (v₃) (c₁) c₂
      ⟨(-v₁ - 1), 0, (-v₂), (v₁ - v₂)⟩ ⟨(-2 * v₁ + v₃ - 2), (-v₁ + v₃ - 1), (-v₂), (v₁ - v₂)⟩ ⟨(-2 * v₁ + v₃ - 2), (-v₁ + v₃ - 1), (-v₁ - v₂ + v₃ - 1), (-v₂ + v₃ - 1)⟩
      ⟨⟨2, 1, [(1 : K), ((((3 : K) * (v₃ : K) * c₁ * s)) / ((4 : K)))]⟩, ⟨1, 1, [(((-c₁)) / ((2 : K)))]⟩, ⟨1, 0, [(((1 : K)) / (c₂))]⟩, ⟨2, 0, [(((-c₁)) / ((2 : K) * c₂)), (((-(9 : K) * (v₂ : K) * c₁ * c₁ * s + (21 : K) * (v₃ : K) * c₁ * c₁ * s + (8 : K) * (v₃ : K) * c₁ * c₁ - (9 : K) * c₁ * c₁ * s)) / ((48 : K) * c₂))]⟩⟩
      ⟨⟨2, 2, [(-s), (((-(v₃ : K) * c₁ * s * s)) / ((2 : K)))]⟩, ⟨1, 2, [(((c₁ * s)) / ((2 : K)))]⟩, ⟨1, 0, [(((1 : K)) / (c₂))]⟩, ⟨2, 0, [(((-c₁)) / ((2 : K) * c₂)), (((-(3 : K) * (v₂ : K) * c₁ * c₁ * s + (9 : K) * (v₃ : K) * c₁ * c₁ * s - (4 : K) * (v₃ : K) * c₁ * c₁ - (3 : K) * c₁ * c₁ * s)) / ((24 : K) * c₂))]⟩⟩
      ⟨⟨2, 2, [(-(6 : K)), (-(4 : K) * (v₃ : K) * c₁)]⟩, ⟨2, 2, [((6 : K) * c₁), (-(4 : K) * (v₃ : K) * c₁ * c₁)]⟩, ⟨2, 1, [(((-(3 : K))) / (c₂)), (((-(2 : K) * (v₃ : K) * c₁ + (2 : K) * c₁)) / (c₂))]⟩, ⟨2, 1, [((((3 : K) * c₁)) / (c₂)), (((-(2 : K) * (v₃ : K) * c₁ * c₁)) / (c₂))]⟩⟩
      ⟨(-3 * v₁ + 2 * v₃ - 3), (-2 * v₁ + 2 * v₃ - 2), (-2 * v₁ - v₂ + 2 * v₃ - 2), (-v₁ - v₂ + 2 * v₃ - 2)⟩ ⟨(-v₃), (v₁ + v₂ - v₃ + 2), (-v₁ - 2 * v₂ + v₃ - 2), (-v₂ + v₃ - 1)⟩ ⟨(-v₃), (v₁ - v₃ + 1), (-v₂), (v₁ - v₂)⟩
      ⟨⟨2, 1, [(((-c₁)) / ((2 : K) * c₂)), (((-(9 : K) * (v₂ : K) * c₁ * c₁ * s + (3 : K) * (v₃ : K) * c₁ * c₁ * s + (8 : K) * (v₃ : K) * c₁ * c₁ - (9 : K) * c₁ * c₁ * s)) / ((48 : K) * c₂))]⟩,
       ⟨2, 2, [(((c₁ * s)) / ((2 : K) * c₂)), ((((3 : K) * (v₂ : K) * c₁ * c₁ * s * s - (3 : K) * (v₃ : K) * c₁ * c₁ * s * s + (4 : K) * (v₃ : K) * c₁ * c₁ * s + (3 : K) * c₁ * c₁ * s * s)) / ((24 : K) * c₂))]⟩,
       ⟨1, 3, [(((-(18 : K) * c₁)) / (c₂))]⟩,
       ⟨1, 3, [(-s)]⟩,
       ⟨1, 2, [(((-(6 : K))) / (c₂))]⟩,
       ⟨1, 2, [((((3 : K) * c₁)) / (c₂ * c₂))]⟩,
       ⟨2, 1, [((((3 : K) * c₁)) / ((2 : K) * c₂ * c₂)), ((((9 : K) * (v₂ : K) * c₁ * c₁ * s - (21 : K) * (v₃ : K) * c₁ * c₁ * s + (8 : K) * (v₃ : K) * c₁ * c₁ + (9 : K) * c₁ * c₁ * s - (40 : K) * c₁ * c₁)) / ((16 : K) * c₂ * c₂))]⟩,
       ⟨2, 1, [(((-(3 : K) * c₁ * c₁)) / ((2 : K) * c₂ * c₂)), (((-(3 : K) * (v₂ : K) * c₁ * c₁ * c₁ * s + (9 : K) * (v₃ : K) * c₁ * c₁ * c₁ * s + (4 : K) * (v₃ : K) * c₁ * c₁ * c₁ - (3 : K) * c₁ * c₁ * c₁ * s)) / ((8 : K) * c₂ * c₂))]⟩,
       ⟨2, 5, [(((-(3 : K) * c₁ * s)) / (c₂)), (((-(9 : K) * (v₂ : K) * c₁ * c₁ * s * s - (9 : K) * (v₃ : K) * c₁ * c₁ * s * s - (8 : K) * (v₃ : K) * c₁ * c₁ * s - (9 : K) * c₁ * c₁ * s * s)) / ((8 : K) * c₂))]⟩,
       ⟨1, 3, [(((-(9 : K) * c₁ * c₁ * c₁)) / ((2 : K) * c₂ * c₂ * c₂))]⟩,
       ⟨1, 4, [(((-(3 : K) * c₁ * c₁ * c₁ * s)) / ((4 : K) * c₂ * c₂))]⟩,
       ⟨2, 5, [((((3 : K) * c₁ * c₁ * s)) / (c₂)), ((((3 : K) * (v₂ : K) * c₁ * c₁ * c₁ * s * s + (6 : K) * (v₃ : K) * c₁ * c₁ * c₁ * s * s - (4 : K) * (v₃ : K) * c₁ * c₁ * c₁ * s + (3 : K) * c₁ * c₁ * c₁ * s * s)) / ((4 : K) * c₂))]⟩,
       ⟨1, 4, [(((-(3 : K) * c₁ * c₁ * s)) / ((2 : K) * c₂))]⟩,
       ⟨1, 6, [((((9 : K) * c₁ * c₁ * c₁ * s)) / ((2 : K) * c₂ * c₂ * c₂))]⟩,
       ⟨1, 3, [(((c₁ * s)) / ((2 : K)))]⟩,
       ⟨1, 2, [((((3 : K) * c₁)) / (c₂))]⟩,
       ⟨1, -2, [(((c₂ * c₂)) / ((3 : K) * c₁))]⟩,
       ⟨2, 0, [(-c₁), ((((3 : K) * (v₂ : K) * c₁ * c₁ * s - (3 : K) * (v₃ : K) * c₁ * c₁ * s + (16 : K) * (v₃ : K) * c₁ * c₁ + (3 : K) * c₁ * c₁ * s)) / ((24 : K)))]⟩,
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
       ⟨1, 2, [((((3 : K) * (v₂ : K) * c₁ * c₁ * c₁ * s - (3 : K) * (v₃ : K) * c₁ * c₁ * c₁ * s - (64 : K) * (v₃ : K) * c₁ * c₁ * c₁ + (3 : K) * c₁ * c₁ * c₁ * s)) / ((16 : K) * c₂ * c₂))]⟩,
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
  try generalize h__d3 : (((3 : K) * s * (v₂ : K)) - ((3 : K) * s * (v₃ : K)) + ((3 : K) * s) - ((64 : K) * (v₃ : K))) = d__3 at *
  try generalize h__d5 : (((9 : K) * s * (v₂ : K)) - ((3 : K) * s * (v₃ : K)) + ((9 : K) * s) - ((8 : K) * (v₃ : K))) = d__5 at *
  try generalize h__d2 : (((3 : K) * s) + (8 : K)) = d__2 at *
  try generalize h__d4 : (((5 : K) * s) - (4 : K)) = d__4 at *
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
      by b1_jp, by b1_jp, ⟨by b1_om, by b1_om, by b1_om, by b1_zto, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hc1) hc1) hc1) hs_nz2) (mul_ne_zero (mul_ne_zero ((by norm_num : (16 : K) ≠ 0)) hc2) hc2))⟩, by b1_jp,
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
theorem classB1_cHD3_Bm_lt1_norm {K : Type u} [Field K] [CharZero K]
    {F₀ F₁ F₂ F₃ : RatFunc K} {v₁ v₂ v₃ : ℤ} {c₁ c₂ : K}
    (hc1 : c₁ ≠ 0) (hc2 : c₂ ≠ 0)
    (hF₀ : HasOrdVal F₀ 0 1) (hF₁ : HasOrdVal F₁ v₁ c₁)
    (hF₂ : HasOrdVal F₂ v₂ c₂) (hF₃ : HasOrdVal F₃ v₃ 1)
    (hv1 : v₁ = 2 * v₃ - 1) (hv2 : v₂ ≤ -2) (hv3 : v₃ ≤ -1) (hcmp : v₂ - v₃ + 1 < 0) :
    B1NormGoal F₀ F₁ F₂ F₃ := by
  rw [hv1] at hF₁
  have hv_nz1 : (v₃ : K) ≠ 0 := by
    have heq : (v₃ : K) = ((v₃ : ℤ) : K) := rfl
    rw [heq]; exact Int.cast_ne_zero.mpr (by omega)
  let sP0 : Polynomial K := polyOfList [(8 : K), (3 : K)]
  let sP1 : Polynomial K := polyOfList [(-(64 : K) * (v₃ : K)), (((3 : K) * (v₂ : K)) - ((3 : K) * (v₃ : K)) + (3 : K))]
  let sP2 : Polynomial K := polyOfList [(-4 : K), (5 : K)]
  let sP3 : Polynomial K := polyOfList [(-(8 : K) * (v₃ : K)), (((9 : K) * (v₂ : K)) - ((3 : K) * (v₃ : K)) + (9 : K))]
  obtain ⟨s, hs, hs_all⟩ := exists_ne_zero_eval_ne_zero [sP0, sP1, sP2, sP3] (by
    intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl
    · exact poly_ne_zero_of_coeff 0 (by rw [polyOfList_coeff]; dsimp [listCoeff, List.getD]; exact (by norm_num : (8 : K) ≠ 0))
    · exact poly_ne_zero_of_coeff 0 (by rw [polyOfList_coeff]; dsimp [listCoeff, List.getD]; exact (by have h_fac : (-(64 : K) * (v₃ : K)) = (-64 : K) * (v₃ : K) := (by ring); rw [h_fac]; exact mul_ne_zero ((by norm_num : (-64 : K) ≠ 0)) hv_nz1 : (-(64 : K) * (v₃ : K)) ≠ 0))
    · exact poly_ne_zero_of_coeff 0 (by rw [polyOfList_coeff]; dsimp [listCoeff, List.getD]; exact (by norm_num : (-4 : K) ≠ 0))
    · exact poly_ne_zero_of_coeff 0 (by rw [polyOfList_coeff]; dsimp [listCoeff, List.getD]; exact (by have h_fac : (-(8 : K) * (v₃ : K)) = (-8 : K) * (v₃ : K) := (by ring); rw [h_fac]; exact mul_ne_zero ((by norm_num : (-8 : K) ≠ 0)) hv_nz1 : (-(8 : K) * (v₃ : K)) ≠ 0))
  )
  have hs_nz1 : (((3 : K) * s) + (8 : K)) ≠ 0 := by
    have hev := hs_all sP0 (by simp)
    convert hev using 1; simp only [sP0, polyOfList, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_zero]; ring
  have hs_nz2 : (((3 : K) * s * (v₂ : K)) - ((3 : K) * s * (v₃ : K)) + ((3 : K) * s) - ((64 : K) * (v₃ : K))) ≠ 0 := by
    have hev := hs_all sP1 (by simp)
    convert hev using 1; simp only [sP1, polyOfList, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_zero]; ring
  have hs_nz3 : (((5 : K) * s) - (4 : K)) ≠ 0 := by
    have hev := hs_all sP2 (by simp)
    convert hev using 1; simp only [sP2, polyOfList, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_zero]; ring
  have hs_nz4 : (((9 : K) * s * (v₂ : K)) - ((3 : K) * s * (v₃ : K)) + ((9 : K) * s) - ((8 : K) * (v₃ : K))) ≠ 0 := by
    have hev := hs_all sP3 (by simp)
    convert hev using 1; simp only [sP3, polyOfList, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_zero]; ring
  have hcM0 := cHD3_Bm_lt1_M0_cond v₁ v₂ v₃ hc1 hc2 hs hv1 hv2 hv3 hcmp hv_nz1 hs_nz1 hs_nz2 hs_nz3 hs_nz4
  have hM0 := mkB1CurveBlockD_xtK hF₀ hF₁ hF₂ hF₃ 5 (by b1_om) (-v₂) (-v₁ - 1) 1 (by b1_om) 0 1
    (C_k := (((1 : K)) / (c₂))) (A_k := (1 : K)) (div_ne_zero ((by norm_num : (1 : K) ≠ 0)) (hc2)) (by norm_num : (1 : K) ≠ 0) (.XE (.TE 0)) (.XL) hcM0.1 hcM0.2.1
    (v₁ - v₂) 0 _ _ (by b1_om) (by b1_om) hcM0.2.2.1 hcM0.2.2.2
  have hcM1 := cHD3_Bm_lt1_M1_cond v₁ v₂ v₃ hc1 hc2 hs hv1 hv2 hv3 hcmp hv_nz1 hs_nz1 hs_nz2 hs_nz3 hs_nz4
  have hM1 := mkB1CurveBlockD_xtK hF₀ hF₁ hF₂ hF₃ 5 (by b1_om) (-v₂) (-v₁ - 1) 1 (by b1_om) 0 1
    (C_k := (((2 : K)) / (c₂))) (A_k := s) (div_ne_zero ((by norm_num : (2 : K) ≠ 0)) (hc2)) hs (.XE (.TE 0)) (.XL) hcM1.1 hcM1.2.1
    (v₁ - v₂) 0 _ _ (by b1_om) (by b1_om) hcM1.2.2.1 hcM1.2.2.2
  have hcM2 := cHD3_Bm_lt1_M2_cond v₁ v₂ v₃ hc1 hc2 hs hv1 hv2 hv3 hcmp hv_nz1 hs_nz1 hs_nz2 hs_nz3 hs_nz4
  have hM2 := mkB1CurveBlockD_xtK hF₀ hF₁ hF₂ hF₃ 5 (by b1_om) (-v₂) (-v₁ - 1) 1 (by b1_om) 0 1
    (C_k := (((1 : K)) / (c₂))) (A_k := (2 : K)) (div_ne_zero ((by norm_num : (1 : K) ≠ 0)) (hc2)) (by norm_num : (2 : K) ≠ 0) (.XE (.TE 0)) (.XL) hcM2.1 hcM2.2.1
    (v₁ - v₂) 0 _ _ (by b1_om) (by b1_om) hcM2.2.2.1 hcM2.2.2.2
  have hcM3 := cHD3_Bm_lt1_M3_cond v₁ v₂ v₃ hc1 hc2 hs hv1 hv2 hv3 hcmp hv_nz1 hs_nz1 hs_nz2 hs_nz3 hs_nz4
  have hM3 := mkB1CurveBlockD_xtK hF₀ hF₁ hF₂ hF₃ 5 (by b1_om) (-v₂) (-v₁ - 1) 1 (by b1_om) 0 1
    (C_k := (((3 : K)) / (c₂))) (A_k := (1 : K)) (div_ne_zero ((by norm_num : (3 : K) ≠ 0)) (hc2)) (by norm_num : (1 : K) ≠ 0) (.XE (.TE 0)) (.XL) hcM3.1 hcM3.2.1
    (v₁ - v₂) 0 _ _ (by b1_om) (by b1_om) hcM3.2.2.1 hcM3.2.2.2
  have hcM4 := cHD3_Bm_lt1_M4_cond v₁ v₂ v₃ hc1 hc2 hs hv1 hv2 hv3 hcmp hv_nz1 hs_nz1 hs_nz2 hs_nz3 hs_nz4
  have hM4 := mkB1CurveBlockD_xtK hF₀ hF₁ hF₂ hF₃ 5 (by b1_om) (-v₂) (-v₁ - 1) 1 (by b1_om) 0 1
    (C_k := (((1 : K)) / (c₂))) (A_k := (3 : K)) (div_ne_zero ((by norm_num : (1 : K) ≠ 0)) (hc2)) (by norm_num : (3 : K) ≠ 0) (.XE (.TE 0)) (.XL) hcM4.1 hcM4.2.1
    (v₁ - v₂) 0 _ _ (by b1_om) (by b1_om) hcM4.2.2.1 hcM4.2.2.2
  have hcM5 := cHD3_Bm_lt1_M5_cond v₁ v₂ v₃ hc1 hc2 hs hv1 hv2 hv3 hcmp hv_nz1 hs_nz1 hs_nz2 hs_nz3 hs_nz4
  have hM5 := mkB1CurveBlockD_xtK hF₀ hF₁ hF₂ hF₃ 5 (by b1_om) (-v₂) (-v₁ - 1) 1 (by b1_om) 0 1
    (C_k := (((2 : K)) / (c₂))) (A_k := (3 : K)) (div_ne_zero ((by norm_num : (2 : K) ≠ 0)) (hc2)) (by norm_num : (3 : K) ≠ 0) (.XE (.TE 0)) (.XL) hcM5.1 hcM5.2.1
    (v₁ - v₂) 0 _ _ (by b1_om) (by b1_om) hcM5.2.2.1 hcM5.2.2.2
  have hL0 := b1_step_ord_xt_staged hF₀ hF₁ hF₂ hF₃ hM0.2.2 hM1.2.2 hM2.2.2 _ _ _ _ _ (cHD3_Bm_lt1_L0_cond v₁ v₂ v₃ hc1 hc2 hs hv1 hv2 hv3 hcmp hv_nz1 hs_nz1 hs_nz2 hs_nz3 hs_nz4)
  have hL1 := b1_step_ord_xt_staged hF₀ hF₁ hF₂ hF₃ hL0.2.1 hM3.2.2 hM4.2.2 _ _ _ _ _ (cHD3_Bm_lt1_L1_cond v₁ v₂ v₃ hc1 hc2 hs hv1 hv2 hv3 hcmp hv_nz1 hs_nz1 hs_nz2 hs_nz3 hs_nz4)
  have hL2 := b1_step_ord_xt_staged hF₀ hF₁ hF₂ hF₃ hL0.2.2.1 hL1.2.2.1 hM5.2.2 _ _ _ _ _ (cHD3_Bm_lt1_L2_cond v₁ v₂ v₃ hc1 hc2 hs hv1 hv2 hv3 hcmp hv_nz1 hs_nz1 hs_nz2 hs_nz3 hs_nz4)
  have hL3 := b1_step_ord_xt_staged hF₀ hF₁ hF₂ hF₃ hL0.2.2.2 hL1.2.2.2 hL2.2.2.2 _ _ _ _ _ (cHD3_Bm_lt1_L3_cond v₁ v₂ v₃ hc1 hc2 hs hv1 hv2 hv3 hcmp hv_nz1 hs_nz1 hs_nz2 hs_nz3 hs_nz4)
  have hR0 := b1_step_ord_xt_staged hF₀ hF₁ hF₂ hF₃ hM2.2.2 hM4.2.2 hM5.2.2 _ _ _ _ _ (cHD3_Bm_lt1_R0_cond v₁ v₂ v₃ hc1 hc2 hs hv1 hv2 hv3 hcmp hv_nz1 hs_nz1 hs_nz2 hs_nz3 hs_nz4)
  have hR1 := b1_step_ord_xt_staged hF₀ hF₁ hF₂ hF₃ hM1.2.2 hM3.2.2 hR0.2.2.2 _ _ _ _ _ (cHD3_Bm_lt1_R1_cond v₁ v₂ v₃ hc1 hc2 hs hv1 hv2 hv3 hcmp hv_nz1 hs_nz1 hs_nz2 hs_nz3 hs_nz4)
  have hR2 := b1_step_ord_xt_staged hF₀ hF₁ hF₂ hF₃ hM0.2.2 hR1.2.2.1 hR0.2.2.1 _ _ _ _ _ (cHD3_Bm_lt1_R2_cond v₁ v₂ v₃ hc1 hc2 hs hv1 hv2 hv3 hcmp hv_nz1 hs_nz1 hs_nz2 hs_nz3 hs_nz4)
  have hR3 := b1_step_ord_xt_staged hF₀ hF₁ hF₂ hF₃ hR2.2.1 hR1.2.1 hR0.2.1 _ _ _ _ _ (cHD3_Bm_lt1_R3_cond v₁ v₂ v₃ hc1 hc2 hs hv1 hv2 hv3 hcmp hv_nz1 hs_nz1 hs_nz2 hs_nz3 hs_nz4)
  refine finish_xt_chamber ⟨hM0.1, hM0.2.1⟩ ⟨hM1.1, hM1.2.1⟩ ⟨hM2.1, hM2.2.1⟩
    ⟨hM3.1, hM3.2.1⟩ ⟨hM4.1, hM4.2.1⟩ ⟨hM5.1, hM5.2.1⟩
    hL0.1 hL1.1 hL2.1 hL3.1 hR0.1 hR1.1 hR2.1 hR3.1 1 0 1 ?_
  simp only [leftPath, rightPath, step₁₂₃, step₁₂₄, step₁₃₄, step₂₃₄, onTriple, readTriple,
    Function.update_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Fin.isValue, Fin.reduceEq, ↓reduceIte]
  exact pgl2_of_ord_neK hL2.2.1 hR3.2.2.1 0 1 (by dsimp; omega)

set_option linter.unusedVariables false in
private theorem cHD3_Bm_eq1_M0_cond {K : Type u} [Field K] [CharZero K]
    (v₁ v₂ v₃ : ℤ) {c₁ c₂ s : K}
    (hc1 : c₁ ≠ 0) (hc2 : c₂ ≠ 0) (hs : s ≠ 0)
    (hv1 : v₁ = 2 * v₃ - 1)
    (hv2 : v₂ = v₃ - 1)
    (hv3 : v₃ ≤ -1)
    (hv_nz1 : (v₃ : K) ≠ 0)
    (hs_nz1 : (((33 : K) * s) - (1 : K)) ≠ 0)
    (hs_nz2 : (((99 : K) * c₁ * (s * s * s)) - ((4 : K) * c₂ * s) + ((8 : K) * c₂)) ≠ 0)
    (hs_nz3 : (s - (2 : K)) ≠ 0) :
    XTCondQ (.XE (.TE 0)) 0 ((v₃ - 1) * 1 + (-v₂)) ⟨5, 0, [1]⟩ ⟨5, 0, [c₂ * ((((1 : K)) / (c₂)))]⟩ ∧
    XTCondQ (.XL) (match (.XE (.TE 0) : XTMode) with | .XL => 0 | .XR => (v₃ - 1) * 1 + (-v₂) | .XE _ => 0) ((v₃) * 1 + (-v₁ - 1))
      (xtAddJ (.XE (.TE 0)) ⟨5, 0, [1]⟩ ⟨5, 0, [c₂ * ((((1 : K)) / (c₂)))]⟩) ⟨5, 1, [s]⟩ ∧
    JPDivOK ⟨5, 0, [-((c₁) * ((((1 : K)) / (c₂))))]⟩ (xtAddJ (.XL) (xtAddJ (.XE (.TE 0)) ⟨5, 0, [1]⟩ ⟨5, 0, [c₂ * ((((1 : K)) / (c₂)))]⟩) ⟨5, 1, [s]⟩) ⟨5, 0, [(((-c₁)) / ((2 : K) * c₂))]⟩ ∧
    JPDivOK (jpMul ⟨5, 1, [s]⟩ ⟨5, 0, [(((-c₁)) / ((2 : K) * c₂))]⟩) ⟨5, 0, [(((1 : K)) / (c₂))]⟩ ⟨5, 1, [(((-c₁ * s)) / ((2 : K)))]⟩ := by
  try generalize h__d3 : (((99 : K) * c₁ * (s * s * s)) - ((4 : K) * c₂ * s) + ((8 : K) * c₂)) = d__3 at *
  try generalize h__d2 : (((33 : K) * s) - (1 : K)) = d__2 at *
  try generalize h__d4 : (s - (2 : K)) = d__4 at *
  refine ⟨⟨by b1_om, by b1_om, by b1_om, by b1_zto, by b1_nz_goal (by norm_num : (2 : K) ≠ 0)⟩, (by b1_om),
    ⟨by b1_om, by b1_nz_goal (by norm_num : (2 : K) ≠ 0), by b1_om, by b1_om, by b1_eq⟩,
    ⟨by b1_om, by b1_nz_goal (div_ne_zero ((by norm_num : (1 : K) ≠ 0)) (hc2)), by b1_om, by b1_om, by b1_eq⟩⟩

set_option linter.unusedVariables false in
private theorem cHD3_Bm_eq1_M1_cond {K : Type u} [Field K] [CharZero K]
    (v₁ v₂ v₃ : ℤ) {c₁ c₂ s : K}
    (hc1 : c₁ ≠ 0) (hc2 : c₂ ≠ 0) (hs : s ≠ 0)
    (hv1 : v₁ = 2 * v₃ - 1)
    (hv2 : v₂ = v₃ - 1)
    (hv3 : v₃ ≤ -1)
    (hv_nz1 : (v₃ : K) ≠ 0)
    (hs_nz1 : (((33 : K) * s) - (1 : K)) ≠ 0)
    (hs_nz2 : (((99 : K) * c₁ * (s * s * s)) - ((4 : K) * c₂ * s) + ((8 : K) * c₂)) ≠ 0)
    (hs_nz3 : (s - (2 : K)) ≠ 0) :
    XTCondQ (.XE (.TE 0)) 0 ((v₃ - 1) * 1 + (-v₂)) ⟨5, 0, [1]⟩ ⟨5, 0, [c₂ * ((((2 : K)) / (c₂)))]⟩ ∧
    XTCondQ (.XL) (match (.XE (.TE 0) : XTMode) with | .XL => 0 | .XR => (v₃ - 1) * 1 + (-v₂) | .XE _ => 0) ((v₃) * 1 + (-v₁ - 1))
      (xtAddJ (.XE (.TE 0)) ⟨5, 0, [1]⟩ ⟨5, 0, [c₂ * ((((2 : K)) / (c₂)))]⟩) ⟨5, 1, [(1 : K)]⟩ ∧
    JPDivOK ⟨5, 0, [-((c₁) * ((((2 : K)) / (c₂))))]⟩ (xtAddJ (.XL) (xtAddJ (.XE (.TE 0)) ⟨5, 0, [1]⟩ ⟨5, 0, [c₂ * ((((2 : K)) / (c₂)))]⟩) ⟨5, 1, [(1 : K)]⟩) ⟨5, 0, [(((-(2 : K) * c₁)) / ((3 : K) * c₂))]⟩ ∧
    JPDivOK (jpMul ⟨5, 1, [(1 : K)]⟩ ⟨5, 0, [(((-(2 : K) * c₁)) / ((3 : K) * c₂))]⟩) ⟨5, 0, [(((2 : K)) / (c₂))]⟩ ⟨5, 1, [(((-c₁)) / ((3 : K)))]⟩ := by
  try generalize h__d3 : (((99 : K) * c₁ * (s * s * s)) - ((4 : K) * c₂ * s) + ((8 : K) * c₂)) = d__3 at *
  try generalize h__d2 : (((33 : K) * s) - (1 : K)) = d__2 at *
  try generalize h__d4 : (s - (2 : K)) = d__4 at *
  refine ⟨⟨by b1_om, by b1_om, by b1_om, by b1_zto, by b1_nz_goal (by norm_num : (3 : K) ≠ 0)⟩, (by b1_om),
    ⟨by b1_om, by b1_nz_goal (by norm_num : (3 : K) ≠ 0), by b1_om, by b1_om, by b1_eq⟩,
    ⟨by b1_om, by b1_nz_goal (div_ne_zero ((by norm_num : (2 : K) ≠ 0)) (hc2)), by b1_om, by b1_om, by b1_eq⟩⟩

set_option linter.unusedVariables false in
private theorem cHD3_Bm_eq1_M2_cond {K : Type u} [Field K] [CharZero K]
    (v₁ v₂ v₃ : ℤ) {c₁ c₂ s : K}
    (hc1 : c₁ ≠ 0) (hc2 : c₂ ≠ 0) (hs : s ≠ 0)
    (hv1 : v₁ = 2 * v₃ - 1)
    (hv2 : v₂ = v₃ - 1)
    (hv3 : v₃ ≤ -1)
    (hv_nz1 : (v₃ : K) ≠ 0)
    (hs_nz1 : (((33 : K) * s) - (1 : K)) ≠ 0)
    (hs_nz2 : (((99 : K) * c₁ * (s * s * s)) - ((4 : K) * c₂ * s) + ((8 : K) * c₂)) ≠ 0)
    (hs_nz3 : (s - (2 : K)) ≠ 0) :
    XTCondQ (.XE (.TE 0)) 0 ((v₃ - 1) * 1 + (-v₂)) ⟨5, 0, [1]⟩ ⟨5, 0, [c₂ * ((((1 : K)) / (c₂)))]⟩ ∧
    XTCondQ (.XL) (match (.XE (.TE 0) : XTMode) with | .XL => 0 | .XR => (v₃ - 1) * 1 + (-v₂) | .XE _ => 0) ((v₃) * 1 + (-v₁ - 1))
      (xtAddJ (.XE (.TE 0)) ⟨5, 0, [1]⟩ ⟨5, 0, [c₂ * ((((1 : K)) / (c₂)))]⟩) ⟨5, 1, [(2 : K)]⟩ ∧
    JPDivOK ⟨5, 0, [-((c₁) * ((((1 : K)) / (c₂))))]⟩ (xtAddJ (.XL) (xtAddJ (.XE (.TE 0)) ⟨5, 0, [1]⟩ ⟨5, 0, [c₂ * ((((1 : K)) / (c₂)))]⟩) ⟨5, 1, [(2 : K)]⟩) ⟨5, 0, [(((-c₁)) / ((2 : K) * c₂))]⟩ ∧
    JPDivOK (jpMul ⟨5, 1, [(2 : K)]⟩ ⟨5, 0, [(((-c₁)) / ((2 : K) * c₂))]⟩) ⟨5, 0, [(((1 : K)) / (c₂))]⟩ ⟨5, 1, [(-c₁)]⟩ := by
  try generalize h__d3 : (((99 : K) * c₁ * (s * s * s)) - ((4 : K) * c₂ * s) + ((8 : K) * c₂)) = d__3 at *
  try generalize h__d2 : (((33 : K) * s) - (1 : K)) = d__2 at *
  try generalize h__d4 : (s - (2 : K)) = d__4 at *
  refine ⟨⟨by b1_om, by b1_om, by b1_om, by b1_zto, by b1_nz_goal (by norm_num : (2 : K) ≠ 0)⟩, (by b1_om),
    ⟨by b1_om, by b1_nz_goal (by norm_num : (2 : K) ≠ 0), by b1_om, by b1_om, by b1_eq⟩,
    ⟨by b1_om, by b1_nz_goal (div_ne_zero ((by norm_num : (1 : K) ≠ 0)) (hc2)), by b1_om, by b1_om, by b1_eq⟩⟩

set_option linter.unusedVariables false in
private theorem cHD3_Bm_eq1_M3_cond {K : Type u} [Field K] [CharZero K]
    (v₁ v₂ v₃ : ℤ) {c₁ c₂ s : K}
    (hc1 : c₁ ≠ 0) (hc2 : c₂ ≠ 0) (hs : s ≠ 0)
    (hv1 : v₁ = 2 * v₃ - 1)
    (hv2 : v₂ = v₃ - 1)
    (hv3 : v₃ ≤ -1)
    (hv_nz1 : (v₃ : K) ≠ 0)
    (hs_nz1 : (((33 : K) * s) - (1 : K)) ≠ 0)
    (hs_nz2 : (((99 : K) * c₁ * (s * s * s)) - ((4 : K) * c₂ * s) + ((8 : K) * c₂)) ≠ 0)
    (hs_nz3 : (s - (2 : K)) ≠ 0) :
    XTCondQ (.XE (.TE 0)) 0 ((v₃ - 1) * 1 + (-v₂)) ⟨5, 0, [1]⟩ ⟨5, 0, [c₂ * ((((3 : K)) / (c₂)))]⟩ ∧
    XTCondQ (.XL) (match (.XE (.TE 0) : XTMode) with | .XL => 0 | .XR => (v₃ - 1) * 1 + (-v₂) | .XE _ => 0) ((v₃) * 1 + (-v₁ - 1))
      (xtAddJ (.XE (.TE 0)) ⟨5, 0, [1]⟩ ⟨5, 0, [c₂ * ((((3 : K)) / (c₂)))]⟩) ⟨5, 1, [(1 : K)]⟩ ∧
    JPDivOK ⟨5, 0, [-((c₁) * ((((3 : K)) / (c₂))))]⟩ (xtAddJ (.XL) (xtAddJ (.XE (.TE 0)) ⟨5, 0, [1]⟩ ⟨5, 0, [c₂ * ((((3 : K)) / (c₂)))]⟩) ⟨5, 1, [(1 : K)]⟩) ⟨5, 0, [(((-(3 : K) * c₁)) / ((4 : K) * c₂))]⟩ ∧
    JPDivOK (jpMul ⟨5, 1, [(1 : K)]⟩ ⟨5, 0, [(((-(3 : K) * c₁)) / ((4 : K) * c₂))]⟩) ⟨5, 0, [(((3 : K)) / (c₂))]⟩ ⟨5, 1, [(((-c₁)) / ((4 : K)))]⟩ := by
  try generalize h__d3 : (((99 : K) * c₁ * (s * s * s)) - ((4 : K) * c₂ * s) + ((8 : K) * c₂)) = d__3 at *
  try generalize h__d2 : (((33 : K) * s) - (1 : K)) = d__2 at *
  try generalize h__d4 : (s - (2 : K)) = d__4 at *
  refine ⟨⟨by b1_om, by b1_om, by b1_om, by b1_zto, by b1_nz_goal (by norm_num : (4 : K) ≠ 0)⟩, (by b1_om),
    ⟨by b1_om, by b1_nz_goal (by norm_num : (4 : K) ≠ 0), by b1_om, by b1_om, by b1_eq⟩,
    ⟨by b1_om, by b1_nz_goal (div_ne_zero ((by norm_num : (3 : K) ≠ 0)) (hc2)), by b1_om, by b1_om, by b1_eq⟩⟩

set_option linter.unusedVariables false in
private theorem cHD3_Bm_eq1_M4_cond {K : Type u} [Field K] [CharZero K]
    (v₁ v₂ v₃ : ℤ) {c₁ c₂ s : K}
    (hc1 : c₁ ≠ 0) (hc2 : c₂ ≠ 0) (hs : s ≠ 0)
    (hv1 : v₁ = 2 * v₃ - 1)
    (hv2 : v₂ = v₃ - 1)
    (hv3 : v₃ ≤ -1)
    (hv_nz1 : (v₃ : K) ≠ 0)
    (hs_nz1 : (((33 : K) * s) - (1 : K)) ≠ 0)
    (hs_nz2 : (((99 : K) * c₁ * (s * s * s)) - ((4 : K) * c₂ * s) + ((8 : K) * c₂)) ≠ 0)
    (hs_nz3 : (s - (2 : K)) ≠ 0) :
    XTCondQ (.XE (.TE 0)) 0 ((v₃ - 1) * 1 + (-v₂)) ⟨5, 0, [1]⟩ ⟨5, 0, [c₂ * ((((1 : K)) / (c₂)))]⟩ ∧
    XTCondQ (.XL) (match (.XE (.TE 0) : XTMode) with | .XL => 0 | .XR => (v₃ - 1) * 1 + (-v₂) | .XE _ => 0) ((v₃) * 1 + (-v₁ - 1))
      (xtAddJ (.XE (.TE 0)) ⟨5, 0, [1]⟩ ⟨5, 0, [c₂ * ((((1 : K)) / (c₂)))]⟩) ⟨5, 1, [(3 : K)]⟩ ∧
    JPDivOK ⟨5, 0, [-((c₁) * ((((1 : K)) / (c₂))))]⟩ (xtAddJ (.XL) (xtAddJ (.XE (.TE 0)) ⟨5, 0, [1]⟩ ⟨5, 0, [c₂ * ((((1 : K)) / (c₂)))]⟩) ⟨5, 1, [(3 : K)]⟩) ⟨5, 0, [(((-c₁)) / ((2 : K) * c₂))]⟩ ∧
    JPDivOK (jpMul ⟨5, 1, [(3 : K)]⟩ ⟨5, 0, [(((-c₁)) / ((2 : K) * c₂))]⟩) ⟨5, 0, [(((1 : K)) / (c₂))]⟩ ⟨5, 1, [(((-(3 : K) * c₁)) / ((2 : K)))]⟩ := by
  try generalize h__d3 : (((99 : K) * c₁ * (s * s * s)) - ((4 : K) * c₂ * s) + ((8 : K) * c₂)) = d__3 at *
  try generalize h__d2 : (((33 : K) * s) - (1 : K)) = d__2 at *
  try generalize h__d4 : (s - (2 : K)) = d__4 at *
  refine ⟨⟨by b1_om, by b1_om, by b1_om, by b1_zto, by b1_nz_goal (by norm_num : (2 : K) ≠ 0)⟩, (by b1_om),
    ⟨by b1_om, by b1_nz_goal (by norm_num : (2 : K) ≠ 0), by b1_om, by b1_om, by b1_eq⟩,
    ⟨by b1_om, by b1_nz_goal (div_ne_zero ((by norm_num : (1 : K) ≠ 0)) (hc2)), by b1_om, by b1_om, by b1_eq⟩⟩

set_option linter.unusedVariables false in
private theorem cHD3_Bm_eq1_M5_cond {K : Type u} [Field K] [CharZero K]
    (v₁ v₂ v₃ : ℤ) {c₁ c₂ s : K}
    (hc1 : c₁ ≠ 0) (hc2 : c₂ ≠ 0) (hs : s ≠ 0)
    (hv1 : v₁ = 2 * v₃ - 1)
    (hv2 : v₂ = v₃ - 1)
    (hv3 : v₃ ≤ -1)
    (hv_nz1 : (v₃ : K) ≠ 0)
    (hs_nz1 : (((33 : K) * s) - (1 : K)) ≠ 0)
    (hs_nz2 : (((99 : K) * c₁ * (s * s * s)) - ((4 : K) * c₂ * s) + ((8 : K) * c₂)) ≠ 0)
    (hs_nz3 : (s - (2 : K)) ≠ 0) :
    XTCondQ (.XE (.TE 0)) 0 ((v₃ - 1) * 1 + (-v₂)) ⟨5, 0, [1]⟩ ⟨5, 0, [c₂ * ((((2 : K)) / (c₂)))]⟩ ∧
    XTCondQ (.XL) (match (.XE (.TE 0) : XTMode) with | .XL => 0 | .XR => (v₃ - 1) * 1 + (-v₂) | .XE _ => 0) ((v₃) * 1 + (-v₁ - 1))
      (xtAddJ (.XE (.TE 0)) ⟨5, 0, [1]⟩ ⟨5, 0, [c₂ * ((((2 : K)) / (c₂)))]⟩) ⟨5, 1, [(3 : K)]⟩ ∧
    JPDivOK ⟨5, 0, [-((c₁) * ((((2 : K)) / (c₂))))]⟩ (xtAddJ (.XL) (xtAddJ (.XE (.TE 0)) ⟨5, 0, [1]⟩ ⟨5, 0, [c₂ * ((((2 : K)) / (c₂)))]⟩) ⟨5, 1, [(3 : K)]⟩) ⟨3, 0, [(((-(2 : K) * c₁)) / ((3 : K) * c₂))]⟩ ∧
    JPDivOK (jpMul ⟨5, 1, [(3 : K)]⟩ ⟨3, 0, [(((-(2 : K) * c₁)) / ((3 : K) * c₂))]⟩) ⟨5, 0, [(((2 : K)) / (c₂))]⟩ ⟨3, 1, [(-c₁)]⟩ := by
  try generalize h__d3 : (((99 : K) * c₁ * (s * s * s)) - ((4 : K) * c₂ * s) + ((8 : K) * c₂)) = d__3 at *
  try generalize h__d2 : (((33 : K) * s) - (1 : K)) = d__2 at *
  try generalize h__d4 : (s - (2 : K)) = d__4 at *
  refine ⟨⟨by b1_om, by b1_om, by b1_om, by b1_zto, by b1_nz_goal (by norm_num : (3 : K) ≠ 0)⟩, (by b1_om),
    ⟨by b1_om, by b1_nz_goal (by norm_num : (3 : K) ≠ 0), by b1_om, by b1_om, by b1_eq⟩,
    ⟨by b1_om, by b1_nz_goal (div_ne_zero ((by norm_num : (2 : K) ≠ 0)) (hc2)), by b1_om, by b1_om, by b1_eq⟩⟩

set_option linter.unusedVariables false in
set_option maxHeartbeats 2400000 in
private theorem cHD3_Bm_eq1_L0_cond {K : Type u} [Field K] [CharZero K]
    (v₁ v₂ v₃ : ℤ) {c₁ c₂ s : K}
    (hc1 : c₁ ≠ 0) (hc2 : c₂ ≠ 0) (hs : s ≠ 0)
    (hv1 : v₁ = 2 * v₃ - 1)
    (hv2 : v₂ = v₃ - 1)
    (hv3 : v₃ ≤ -1)
    (hv_nz1 : (v₃ : K) ≠ 0)
    (hs_nz1 : (((33 : K) * s) - (1 : K)) ≠ 0)
    (hs_nz2 : (((99 : K) * c₁ * (s * s * s)) - ((4 : K) * c₂ * s) + ((8 : K) * c₂)) ≠ 0)
    (hs_nz3 : (s - (2 : K)) ≠ 0) :
    B1StepStgCond ⟨.XE (.TL), .XR, .XE (.TL), .XL, .XL, .XE (.TR), .XL, .XL, .XL, .XE (.TE 0), .XL, .XR, .XR, .XL, .XE (.TE 0), .XL⟩ (2 * v₃ - 1) (v₃ - 1) (v₃) (c₁) c₂
      ⟨(-v₁ - 1), 0, (-v₂), (v₁ - v₂)⟩ ⟨(-v₁ - 1), 0, (-v₂), (v₁ - v₂)⟩ ⟨(-v₁ - 1), 0, (-v₂), (v₁ - v₂)⟩
      ⟨⟨5, 1, [s]⟩, ⟨5, 1, [(((-c₁ * s)) / ((2 : K)))]⟩, ⟨5, 0, [(((1 : K)) / (c₂))]⟩, ⟨5, 0, [(((-c₁)) / ((2 : K) * c₂))]⟩⟩
      ⟨⟨5, 1, [(1 : K)]⟩, ⟨5, 1, [(((-c₁)) / ((3 : K)))]⟩, ⟨5, 0, [(((2 : K)) / (c₂))]⟩, ⟨5, 0, [(((-(2 : K) * c₁)) / ((3 : K) * c₂))]⟩⟩
      ⟨⟨5, 1, [(2 : K)]⟩, ⟨5, 1, [(-c₁)]⟩, ⟨5, 0, [(((1 : K)) / (c₂))]⟩, ⟨5, 0, [(((-c₁)) / ((2 : K) * c₂))]⟩⟩
      ⟨(-2 * v₁ + v₃ - 2), (-v₁ + v₃ - 1), (-v₁ - v₂ + v₃ - 1), (-v₂ + v₃ - 1)⟩ ⟨(-v₃), (v₁ + v₂ - v₃ + 2), (-2 * v₂ - 1), (v₁ - v₂)⟩ ⟨(-v₃), (v₁ - v₃ + 1), (-v₂), (v₁ - v₂)⟩
      ⟨⟨5, 1, [(((-c₁ * s)) / ((2 : K) * c₂))]⟩,
       ⟨5, 1, [(((-(2 : K) * c₁)) / ((3 : K) * c₂))]⟩,
       ⟨5, 1, [(((-c₁)) / (c₂))]⟩,
       ⟨5, 2, [s]⟩,
       ⟨5, 1, [(((2 : K)) / (c₂)), (((-(2 : K) * c₁ * s)) / (c₂))]⟩,
       ⟨5, 1, [(((-c₁ * s)) / (c₂ * c₂))]⟩,
       ⟨5, 0, [(((-c₁)) / ((2 : K) * c₂ * c₂)), (((c₁ * c₁ * s)) / ((2 : K) * c₂ * c₂))]⟩,
       ⟨5, 0, [(((c₁ * c₁)) / ((3 : K) * c₂ * c₂))]⟩,
       ⟨5, 3, [(((-c₁ * s)) / (c₂))]⟩,
       ⟨5, 1, [(((-c₁ * c₁ * c₁)) / ((3 : K) * c₂ * c₂ * c₂))]⟩,
       ⟨5, 2, [(((-c₁ * c₁ * c₁ * s)) / ((6 : K) * c₂ * c₂))]⟩,
       ⟨5, 3, [((((2 : K) * c₁ * c₁ * s)) / ((3 : K) * c₂))]⟩,
       ⟨5, 2, [(((-c₁ * c₁)) / ((3 : K) * c₂)), (((-c₁ * c₁ * c₁ * s)) / ((3 : K) * c₂))]⟩,
       ⟨5, 3, [(((-c₁ * c₁ * c₁ * s)) / ((3 : K) * c₂ * c₂ * c₂))]⟩,
       ⟨5, 2, [(((-c₁ * s)) / ((2 : K)))]⟩,
       ⟨5, 1, [(((-c₁)) / (c₂))]⟩,
       ⟨5, -1, [(((-c₂ * c₂)) / (c₁ * s)), (-c₂ * c₂)]⟩,
       ⟨5, 0, [(((-(2 : K) * c₁)) / ((3 : K)))]⟩,
       ⟨5, 0, [(1 : K), (-c₁ * s)]⟩,
       ⟨5, 0, [(1 : K), (c₁ * s)]⟩,
       ⟨5, 0, [(1 : K), (-c₁ * s)]⟩,
       ⟨5, 0, [c₁, (-(2 : K) * (v₃ : K) * c₁ * c₁ * s + c₁ * c₁ * s), ((2 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * s * s - (3 : K) * (v₃ : K) * c₁ * c₁ * c₁ * s * s + c₁ * c₁ * c₁ * s * s), (((-(4 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s * s * s + (12 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s * s * s - (11 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s * s * s + (3 : K) * c₁ * c₁ * c₁ * c₁ * s * s * s)) / ((3 : K))), ((((4 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s - (20 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s + (35 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s - (25 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s + (6 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s)) / ((6 : K)))]⟩,
       ⟨1, 0, [c₂]⟩,
       ⟨1, 0, [(1 : K)]⟩,
       ⟨1, 0, [c₁]⟩,
       ⟨1, 0, [c₂]⟩,
       ⟨5, 0, [(1 : K), ((v₃ : K) * c₁ * s), ((((v₃ : K) * (v₃ : K) * c₁ * c₁ * s * s - (v₃ : K) * c₁ * c₁ * s * s)) / ((2 : K))), ((((v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * s * s * s - (3 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * s * s * s + (2 : K) * (v₃ : K) * c₁ * c₁ * c₁ * s * s * s)) / ((6 : K))), ((((v₃ : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s * s * s * s - (6 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s * s * s * s + (11 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s * s * s * s - (6 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s * s * s * s)) / ((24 : K)))]⟩,
       ⟨3, 0, [c₁, (-(2 : K) * (v₃ : K) * c₁ * c₁ * s + c₁ * c₁ * s), ((2 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * s * s - (3 : K) * (v₃ : K) * c₁ * c₁ * c₁ * s * s + c₁ * c₁ * c₁ * s * s)]⟩,
       ⟨5, 0, [c₂, (-(v₃ : K) * c₁ * c₂ * s + c₁ * c₂ * s), ((((v₃ : K) * (v₃ : K) * c₁ * c₁ * c₂ * s * s - (3 : K) * (v₃ : K) * c₁ * c₁ * c₂ * s * s + (2 : K) * c₁ * c₁ * c₂ * s * s)) / ((2 : K))), (((-(v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₂ * s * s * s + (6 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₂ * s * s * s - (11 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₂ * s * s * s + (6 : K) * c₁ * c₁ * c₁ * c₂ * s * s * s)) / ((6 : K))), ((((v₃ : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₂ * s * s * s * s - (10 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₂ * s * s * s * s + (35 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₂ * s * s * s * s - (50 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₂ * s * s * s * s + (24 : K) * c₁ * c₁ * c₁ * c₁ * c₂ * s * s * s * s)) / ((24 : K)))]⟩,
       ⟨3, 0, [(1 : K), (-(v₃ : K) * c₁ * s), ((((v₃ : K) * (v₃ : K) * c₁ * c₁ * s * s - (v₃ : K) * c₁ * c₁ * s * s)) / ((2 : K)))]⟩,
       ⟨5, 1, [((((2 : K) * c₁)) / (c₂)), (((-(4 : K) * (v₃ : K) * c₁ * c₁ * s)) / (c₂)), ((((4 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * s * s - (2 : K) * (v₃ : K) * c₁ * c₁ * c₁ * s * s)) / (c₂)), (((-(8 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s * s * s + (12 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s * s * s - (4 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s * s * s)) / ((3 : K) * c₂)), ((((4 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s - (12 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s + (11 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s - (3 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s)) / ((3 : K) * c₂))]⟩,
       ⟨1, 1, [(2 : K)]⟩,
       ⟨1, 2, [((((2 : K) * c₁)) / (c₂))]⟩,
       ⟨1, 1, [(((-c₁ * c₁ * s)) / (c₂ * c₂))]⟩,
       ⟨5, 0, [(1 : K)]⟩,
       ⟨3, 0, [(((c₁ * c₁)) / ((3 : K) * c₂ * c₂)), (((-(v₃ : K) * c₁ * c₁ * c₁ * s)) / ((3 : K) * c₂ * c₂)), ((((v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s * s - (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s * s)) / ((6 : K) * c₂ * c₂))]⟩,
       ⟨5, 0, [(((-c₁ * c₁ * c₁)) / ((6 : K) * c₂ * c₂ * c₂)), ((((v₃ : K) * c₁ * c₁ * c₁ * c₁ * s)) / ((6 : K) * c₂ * c₂ * c₂)), (((-(v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s + (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s)) / ((12 : K) * c₂ * c₂ * c₂)), ((((v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s - (3 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s + (2 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s)) / ((36 : K) * c₂ * c₂ * c₂)), (((-(v₃ : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s + (6 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s - (11 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s + (6 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s)) / ((144 : K) * c₂ * c₂ * c₂))]⟩,
       ⟨3, 0, [(((-c₁ * c₁)) / ((6 : K) * c₂ * c₂)), ((((v₃ : K) * c₁ * c₁ * c₁ * s)) / (c₂ * c₂)), (((-(2 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s * s + (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s * s)) / ((2 : K) * c₂ * c₂))]⟩,
       ⟨5, 0, [(((c₁ * c₁ * c₁)) / ((6 : K) * c₂ * c₂ * c₂)), (((-(v₃ : K) * c₁ * c₁ * c₁ * c₁ * s)) / ((6 : K) * c₂ * c₂ * c₂)), ((((v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s)) / ((12 : K) * c₂ * c₂ * c₂)), (((-(v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s + (3 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s - (2 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s)) / ((36 : K) * c₂ * c₂ * c₂)), ((((v₃ : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s - (6 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s + (11 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s - (6 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s)) / ((144 : K) * c₂ * c₂ * c₂))]⟩,
       ⟨5, 1, [(((-c₁ * c₁ * c₁ * c₁)) / ((3 : K) * c₂ * c₂ * c₂ * c₂)), ((((2 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s)) / ((3 : K) * c₂ * c₂ * c₂ * c₂)), (((-(2 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s + (2 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s)) / ((3 : K) * c₂ * c₂ * c₂ * c₂)), ((((4 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s - (12 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s + (2 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s)) / ((9 : K) * c₂ * c₂ * c₂ * c₂)), (((-(2 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s + (12 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s - (10 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s + (3 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s)) / ((9 : K) * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨5, 1, [(((-c₁ * c₁ * c₁ * c₁)) / ((3 : K) * c₂ * c₂ * c₂ * c₂)), ((((v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s)) / (c₂ * c₂ * c₂ * c₂)), (((-(3 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s + (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s)) / ((2 : K) * c₂ * c₂ * c₂ * c₂)), ((((9 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s - (9 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s + (2 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s)) / ((6 : K) * c₂ * c₂ * c₂ * c₂)), (((-(9 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s + (18 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s - (11 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s + (2 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s)) / ((8 : K) * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨5, 1, [(((-c₁ * c₁ * c₁ * c₁)) / ((6 : K) * c₂ * c₂ * c₂ * c₂)), ((((v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s)) / ((6 : K) * c₂ * c₂ * c₂ * c₂)), (((-(v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s + (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s)) / ((12 : K) * c₂ * c₂ * c₂ * c₂)), ((((v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s - (3 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s + (2 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s)) / ((36 : K) * c₂ * c₂ * c₂ * c₂)), (((-(v₃ : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s + (6 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s - (11 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s + (6 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s)) / ((144 : K) * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨3, 1, [(((-(2 : K) * c₁ * c₁ * c₁)) / ((3 : K) * c₂ * c₂ * c₂)), ((((8 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s)) / ((3 : K) * c₂ * c₂ * c₂)), (((-(13 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s + (5 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s)) / ((3 : K) * c₂ * c₂ * c₂))]⟩,
       ⟨3, 1, [(((-(2 : K) * c₁ * c₁ * c₁)) / ((3 : K) * c₂ * c₂ * c₂)), ((((8 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s)) / ((3 : K) * c₂ * c₂ * c₂)), (((-(13 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s + (5 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s)) / ((3 : K) * c₂ * c₂ * c₂))]⟩,
       ⟨5, 0, [(-(1 : K)), ((v₃ : K) * c₁ * s), (((-(v₃ : K) * (v₃ : K) * c₁ * c₁ * s * s - (v₃ : K) * c₁ * c₁ * s * s)) / ((2 : K))), ((((v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * s * s * s + (3 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * s * s * s + (2 : K) * (v₃ : K) * c₁ * c₁ * c₁ * s * s * s)) / ((6 : K))), (((-(v₃ : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s * s * s * s - (6 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s * s * s * s - (11 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s * s * s * s - (6 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s * s * s * s)) / ((24 : K)))]⟩,
       ⟨5, 0, [(((-(1 : K))) / ((2 : K))), (((-(v₃ : K) * c₁ * s)) / ((2 : K))), (((-(v₃ : K) * (v₃ : K) * c₁ * c₁ * s * s - (3 : K) * (v₃ : K) * c₁ * c₁ * s * s)) / ((4 : K))), (((-(v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * s * s * s - (9 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * s * s * s - (2 : K) * (v₃ : K) * c₁ * c₁ * c₁ * s * s * s)) / ((12 : K))), (((-(v₃ : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s * s * s * s - (18 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s * s * s * s - (35 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s * s * s * s - (18 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s * s * s * s)) / ((48 : K)))]⟩,
       ⟨3, 0, [(((-(2 : K) * c₂)) / (c₁)), ((4 : K) * (v₃ : K) * c₂ * s), (-(v₃ : K) * (v₃ : K) * c₁ * c₂ * s * s + (v₃ : K) * c₁ * c₂ * s * s)]⟩,
       ⟨5, 0, [(-(1 : K)), (-(v₃ : K) * c₁ * s), (((-(v₃ : K) * (v₃ : K) * c₁ * c₁ * s * s + (v₃ : K) * c₁ * c₁ * s * s)) / ((2 : K))), (((-(v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * s * s * s + (3 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * s * s * s - (2 : K) * (v₃ : K) * c₁ * c₁ * c₁ * s * s * s)) / ((6 : K))), (((-(v₃ : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s * s * s * s + (6 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s * s * s * s - (11 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s * s * s * s + (6 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s * s * s * s)) / ((24 : K)))]⟩,
       ⟨5, 0, [(-(2 : K)), ((2 : K) * (v₃ : K) * c₁ * s), (-(v₃ : K) * (v₃ : K) * c₁ * c₁ * s * s + (3 : K) * (v₃ : K) * c₁ * c₁ * s * s), ((((v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * s * s * s - (9 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * s * s * s + (2 : K) * (v₃ : K) * c₁ * c₁ * c₁ * s * s * s)) / ((3 : K))), (((-(v₃ : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s * s * s * s + (18 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s * s * s * s - (35 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s * s * s * s + (18 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s * s * s * s)) / ((12 : K)))]⟩,
       ⟨3, 0, [(((-c₁)) / ((2 : K) * c₂)), (((-(v₃ : K) * c₁ * c₁ * s)) / (c₂)), (((-(7 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * s * s - (v₃ : K) * c₁ * c₁ * c₁ * s * s)) / ((4 : K) * c₂))]⟩,
       ⟨⟨5, 2, [(-s), (-(v₃ : K) * c₁ * s * s), (((-(v₃ : K) * (v₃ : K) * c₁ * c₁ * s * s * s + (v₃ : K) * c₁ * c₁ * s * s * s)) / ((2 : K))), (((-(v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * s * s * s * s + (3 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * s * s * s * s - (2 : K) * (v₃ : K) * c₁ * c₁ * c₁ * s * s * s * s)) / ((6 : K))), (((-(v₃ : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s * s * s * s * s + (6 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s * s * s * s * s - (11 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s * s * s * s * s + (6 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s * s * s * s * s)) / ((24 : K)))]⟩, ⟨5, 2, [(c₁ * s), (-(v₃ : K) * c₁ * c₁ * s * s), ((((v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * s * s * s - (3 : K) * (v₃ : K) * c₁ * c₁ * c₁ * s * s * s)) / ((2 : K))), (((-(v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s * s * s * s + (9 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s * s * s * s - (2 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s * s * s * s)) / ((6 : K))), ((((v₃ : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s * s - (18 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s * s + (35 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s * s - (18 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s * s)) / ((24 : K)))]⟩, ⟨5, 1, [(((-(2 : K))) / (c₂)), (((-(2 : K) * (v₃ : K) * c₁ * s + (2 : K) * c₁ * s)) / (c₂)), (((-(v₃ : K) * (v₃ : K) * c₁ * c₁ * s * s + (3 : K) * (v₃ : K) * c₁ * c₁ * s * s)) / (c₂)), (((-(v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * s * s * s + (6 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * s * s * s - (5 : K) * (v₃ : K) * c₁ * c₁ * c₁ * s * s * s)) / ((3 : K) * c₂)), (((-(v₃ : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s * s * s * s + (10 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s * s * s * s - (23 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s * s * s * s + (14 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s * s * s * s)) / ((12 : K) * c₂))]⟩, ⟨5, 1, [((((2 : K) * c₁)) / (c₂)), (((-(2 : K) * (v₃ : K) * c₁ * c₁ * s)) / (c₂)), ((((v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * s * s - (3 : K) * (v₃ : K) * c₁ * c₁ * c₁ * s * s)) / (c₂)), (((-(v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s * s * s + (9 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s * s * s - (2 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s * s * s)) / ((3 : K) * c₂)), ((((v₃ : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s - (18 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s + (35 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s - (18 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s)) / ((12 : K) * c₂))]⟩⟩,
       ⟨⟨3, 0, [(-(1 : K)), ((v₃ : K) * c₁ * s), (((-(v₃ : K) * (v₃ : K) * c₁ * c₁ * s * s - (v₃ : K) * c₁ * c₁ * s * s)) / ((2 : K)))]⟩, ⟨3, -1, [(((-c₂)) / ((2 : K) * s)), (((-(v₃ : K) * c₁ * c₂ - c₁ * c₂)) / ((2 : K))), (-(v₃ : K) * (v₃ : K) * c₁ * c₁ * c₂ * s - (v₃ : K) * c₁ * c₁ * c₂ * s)]⟩, ⟨3, 1, [(((-c₁ * s)) / (c₂ * c₂))]⟩, ⟨3, 0, [(((-c₁)) / ((2 : K) * c₂)), (((-(v₃ : K) * c₁ * c₁ * s)) / (c₂)), (((-(7 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * s * s - (v₃ : K) * c₁ * c₁ * c₁ * s * s)) / ((4 : K) * c₂))]⟩⟩,
       ⟨⟨1, 0, [(((-(1 : K))) / ((2 : K)))]⟩, ⟨1, 0, [((c₁) / ((3 : K)))]⟩, ⟨1, 0, [(((1 : K)) / (c₂))]⟩, ⟨1, 0, [(((-(2 : K) * c₁)) / ((3 : K) * c₂))]⟩⟩⟩ := by
  dsimp (config := { zeta := true, beta := true, iota := true, proj := true }) only [B1StepStgCond]
  try generalize h__d3 : (((99 : K) * c₁ * (s * s * s)) - ((4 : K) * c₂ * s) + ((8 : K) * c₂)) = d__3 at *
  try generalize h__d2 : (((33 : K) * s) - (1 : K)) = d__2 at *
  try generalize h__d4 : (s - (2 : K)) = d__4 at *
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
private theorem cHD3_Bm_eq1_L1_cond {K : Type u} [Field K] [CharZero K]
    (v₁ v₂ v₃ : ℤ) {c₁ c₂ s : K}
    (hc1 : c₁ ≠ 0) (hc2 : c₂ ≠ 0) (hs : s ≠ 0)
    (hv1 : v₁ = 2 * v₃ - 1)
    (hv2 : v₂ = v₃ - 1)
    (hv3 : v₃ ≤ -1)
    (hv_nz1 : (v₃ : K) ≠ 0)
    (hs_nz1 : (((33 : K) * s) - (1 : K)) ≠ 0)
    (hs_nz2 : (((99 : K) * c₁ * (s * s * s)) - ((4 : K) * c₂ * s) + ((8 : K) * c₂)) ≠ 0)
    (hs_nz3 : (s - (2 : K)) ≠ 0) :
    B1StepStgCond ⟨.XE (.TL), .XR, .XE (.TL), .XL, .XL, .XE (.TR), .XL, .XL, .XL, .XL, .XL, .XR, .XR, .XL, .XE (.TE 2), .XL⟩ (2 * v₃ - 1) (v₃ - 1) (v₃) (c₁) c₂
      ⟨(-2 * v₁ + v₃ - 2), (-v₁ + v₃ - 1), (-v₁ - v₂ + v₃ - 1), (-v₂ + v₃ - 1)⟩ ⟨(-v₁ - 1), 0, (-v₂), (v₁ - v₂)⟩ ⟨(-v₁ - 1), 0, (-v₂), (v₁ - v₂)⟩
      ⟨⟨5, 2, [(-s), (-(v₃ : K) * c₁ * s * s), (((-(v₃ : K) * (v₃ : K) * c₁ * c₁ * s * s * s + (v₃ : K) * c₁ * c₁ * s * s * s)) / ((2 : K))), (((-(v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * s * s * s * s + (3 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * s * s * s * s - (2 : K) * (v₃ : K) * c₁ * c₁ * c₁ * s * s * s * s)) / ((6 : K))), (((-(v₃ : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s * s * s * s * s + (6 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s * s * s * s * s - (11 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s * s * s * s * s + (6 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s * s * s * s * s)) / ((24 : K)))]⟩, ⟨5, 2, [(c₁ * s), (-(v₃ : K) * c₁ * c₁ * s * s), ((((v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * s * s * s - (3 : K) * (v₃ : K) * c₁ * c₁ * c₁ * s * s * s)) / ((2 : K))), (((-(v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s * s * s * s + (9 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s * s * s * s - (2 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s * s * s * s)) / ((6 : K))), ((((v₃ : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s * s - (18 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s * s + (35 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s * s - (18 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s * s)) / ((24 : K)))]⟩, ⟨5, 1, [(((-(2 : K))) / (c₂)), (((-(2 : K) * (v₃ : K) * c₁ * s + (2 : K) * c₁ * s)) / (c₂)), (((-(v₃ : K) * (v₃ : K) * c₁ * c₁ * s * s + (3 : K) * (v₃ : K) * c₁ * c₁ * s * s)) / (c₂)), (((-(v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * s * s * s + (6 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * s * s * s - (5 : K) * (v₃ : K) * c₁ * c₁ * c₁ * s * s * s)) / ((3 : K) * c₂)), (((-(v₃ : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s * s * s * s + (10 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s * s * s * s - (23 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s * s * s * s + (14 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s * s * s * s)) / ((12 : K) * c₂))]⟩, ⟨5, 1, [((((2 : K) * c₁)) / (c₂)), (((-(2 : K) * (v₃ : K) * c₁ * c₁ * s)) / (c₂)), ((((v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * s * s - (3 : K) * (v₃ : K) * c₁ * c₁ * c₁ * s * s)) / (c₂)), (((-(v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s * s * s + (9 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s * s * s - (2 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s * s * s)) / ((3 : K) * c₂)), ((((v₃ : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s - (18 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s + (35 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s - (18 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s)) / ((12 : K) * c₂))]⟩⟩
      ⟨⟨5, 1, [(1 : K)]⟩, ⟨5, 1, [(((-c₁)) / ((4 : K)))]⟩, ⟨5, 0, [(((3 : K)) / (c₂))]⟩, ⟨5, 0, [(((-(3 : K) * c₁)) / ((4 : K) * c₂))]⟩⟩
      ⟨⟨5, 1, [(3 : K)]⟩, ⟨5, 1, [(((-(3 : K) * c₁)) / ((2 : K)))]⟩, ⟨5, 0, [(((1 : K)) / (c₂))]⟩, ⟨5, 0, [(((-c₁)) / ((2 : K) * c₂))]⟩⟩
      ⟨(-3 * v₁ + 2 * v₃ - 3), (-2 * v₁ + 2 * v₃ - 2), (-2 * v₁ - v₂ + 2 * v₃ - 2), (-v₁ - v₂ + 2 * v₃ - 2)⟩ ⟨(-v₃), (v₁ + v₂ - v₃ + 2), (-v₁ - 2 * v₂ + v₃ - 2), (-v₂ + v₃ - 1)⟩ ⟨(-v₃), (2 * v₁ - 2 * v₃ + 2), (-v₂), (2 * v₁ - v₂ - v₃ + 1)⟩
      ⟨⟨5, 3, [(((-(2 : K) * c₁ * s)) / (c₂)), (0 : K), ((((4 : K) * (v₃ : K) * c₁ * c₁ * c₁ * s * s * s)) / (c₂)), (0 : K), (((-(4 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s * s + (2 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s * s)) / (c₂))]⟩,
       ⟨5, 1, [(((-(3 : K) * c₁)) / ((4 : K) * c₂))]⟩,
       ⟨5, 1, [(((-(3 : K) * c₁)) / ((2 : K) * c₂))]⟩,
       ⟨5, 3, [(-s), (-(v₃ : K) * c₁ * s * s), (((-(v₃ : K) * (v₃ : K) * c₁ * c₁ * s * s * s + (v₃ : K) * c₁ * c₁ * s * s * s)) / ((2 : K))), (((-(v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * s * s * s * s + (3 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * s * s * s * s - (2 : K) * (v₃ : K) * c₁ * c₁ * c₁ * s * s * s * s)) / ((6 : K))), (((-(v₃ : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s * s * s * s * s + (6 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s * s * s * s * s - (11 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s * s * s * s * s + (6 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s * s * s * s * s)) / ((24 : K)))]⟩,
       ⟨5, 2, [(((-(6 : K))) / (c₂)), (((-(12 : K) * (v₃ : K) * c₁ * s + (21 : K) * c₁ * s)) / ((2 : K) * c₂)), (((-(6 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * s * s + (27 : K) * (v₃ : K) * c₁ * c₁ * s * s)) / ((2 : K) * c₂)), (((-(4 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * s * s * s + (33 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * s * s * s - (29 : K) * (v₃ : K) * c₁ * c₁ * c₁ * s * s * s)) / ((4 : K) * c₂)), (((-(v₃ : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s * s * s * s + (13 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s * s * s * s - (32 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s * s * s * s + (20 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s * s * s * s)) / ((4 : K) * c₂))]⟩,
       ⟨5, 2, [((((3 : K) * c₁ * s)) / ((2 : K) * c₂ * c₂)), ((((3 : K) * (v₃ : K) * c₁ * c₁ * s * s)) / ((2 : K) * c₂ * c₂)), ((((3 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * s * s * s - (3 : K) * (v₃ : K) * c₁ * c₁ * c₁ * s * s * s)) / ((4 : K) * c₂ * c₂)), ((((v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s * s * s * s - (3 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s * s * s * s + (2 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s * s * s * s)) / ((4 : K) * c₂ * c₂)), ((((v₃ : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s * s - (6 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s * s + (11 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s * s - (6 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s * s)) / ((16 : K) * c₂ * c₂))]⟩,
       ⟨5, 1, [((((2 : K) * c₁)) / (c₂ * c₂)), (((-(4 : K) * (v₃ : K) * c₁ * c₁ * s - (3 : K) * c₁ * c₁ * s)) / ((2 : K) * c₂ * c₂)), ((((2 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * s * s - (3 : K) * (v₃ : K) * c₁ * c₁ * c₁ * s * s)) / ((2 : K) * c₂ * c₂)), (((-(4 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s * s * s + (27 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s * s * s + (19 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s * s * s)) / ((12 : K) * c₂ * c₂)), ((((v₃ : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s - (15 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s + (8 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s - (12 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s)) / ((12 : K) * c₂ * c₂))]⟩,
       ⟨5, 0, [((((3 : K) * c₁ * c₁)) / ((8 : K) * c₂ * c₂))]⟩,
       ⟨5, 5, [(((-(6 : K) * c₁ * s)) / (c₂)), (0 : K), ((((12 : K) * (v₃ : K) * c₁ * c₁ * c₁ * s * s * s)) / (c₂)), (0 : K), (((-(12 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s * s + (6 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s * s)) / (c₂))]⟩,
       ⟨5, 2, [((((9 : K) * c₁ * c₁ * c₁)) / ((4 : K) * c₂ * c₂ * c₂)), (((-(9 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s)) / ((4 : K) * c₂ * c₂ * c₂)), ((((9 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (27 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s)) / ((8 : K) * c₂ * c₂ * c₂)), (((-(3 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s + (27 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s - (6 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s)) / ((8 : K) * c₂ * c₂ * c₂)), ((((3 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s - (54 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s + (105 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s - (54 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s)) / ((32 : K) * c₂ * c₂ * c₂))]⟩,
       ⟨5, 3, [((((3 : K) * c₁ * c₁ * c₁ * s)) / ((8 : K) * c₂ * c₂)), (((-(3 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s * s)) / ((8 : K) * c₂ * c₂)), ((((3 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s - (9 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s)) / ((16 : K) * c₂ * c₂)), (((-(v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s + (9 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s - (2 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s)) / ((16 : K) * c₂ * c₂)), ((((v₃ : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s * s - (18 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s * s + (35 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s * s - (18 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s * s)) / ((64 : K) * c₂ * c₂))]⟩,
       ⟨5, 4, [(((-(9 : K) * c₁ * c₁ * s)) / ((8 : K) * c₂)), (((-(9 : K) * (v₃ : K) * c₁ * c₁ * c₁ * s * s)) / ((8 : K) * c₂)), (((-(9 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s * s * s + (9 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s * s * s)) / ((16 : K) * c₂)), (((-(3 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s + (9 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s - (6 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s)) / ((16 : K) * c₂)), (((-(3 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s * s + (18 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s * s - (33 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s * s + (18 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s * s)) / ((64 : K) * c₂))]⟩,
       ⟨5, 3, [((((3 : K) * c₁ * c₁)) / ((2 : K) * c₂)), (((-(12 : K) * (v₃ : K) * c₁ * c₁ * c₁ * s + (9 : K) * c₁ * c₁ * c₁ * s)) / ((8 : K) * c₂)), ((((6 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s * s - (27 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s * s)) / ((8 : K) * c₂)), (((-(4 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s + (45 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s - (35 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s)) / ((16 : K) * c₂)), ((((v₃ : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s - (21 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s + (62 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s - (24 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s)) / ((16 : K) * c₂))]⟩,
       ⟨5, 5, [(((-(9 : K) * c₁ * c₁ * c₁ * s)) / ((4 : K) * c₂ * c₂ * c₂)), (0 : K), ((((9 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s)) / ((2 : K) * c₂ * c₂ * c₂)), (0 : K), (((-(18 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s * s + (9 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s * s)) / ((4 : K) * c₂ * c₂ * c₂))]⟩,
       ⟨5, 3, [(c₁ * s), (-(v₃ : K) * c₁ * c₁ * s * s), ((((v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * s * s * s - (3 : K) * (v₃ : K) * c₁ * c₁ * c₁ * s * s * s)) / ((2 : K))), (((-(v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s * s * s * s + (9 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s * s * s * s - (2 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s * s * s * s)) / ((6 : K))), ((((v₃ : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s * s - (18 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s * s + (35 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s * s - (18 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s * s)) / ((24 : K)))]⟩,
       ⟨5, 2, [((((6 : K) * c₁)) / (c₂)), (((-(6 : K) * (v₃ : K) * c₁ * c₁ * s)) / (c₂)), ((((3 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * s * s - (9 : K) * (v₃ : K) * c₁ * c₁ * c₁ * s * s)) / (c₂)), (((-(v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s * s * s + (9 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s * s * s - (2 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s * s * s)) / (c₂)), ((((v₃ : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s - (18 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s + (35 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s - (18 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s)) / ((4 : K) * c₂))]⟩,
       ⟨5, -2, [((((2 : K) * c₂ * c₂)) / ((3 : K) * c₁ * s)), (((-(4 : K) * (v₃ : K) * c₂ * c₂ + (3 : K) * c₂ * c₂)) / ((6 : K))), ((((2 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₂ * c₂ * s - (v₃ : K) * c₁ * c₂ * c₂ * s)) / ((6 : K))), (((-(4 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₂ * c₂ * s * s - (3 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₂ * c₂ * s * s + (v₃ : K) * c₁ * c₁ * c₂ * c₂ * s * s)) / ((36 : K))), ((((v₃ : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₂ * c₂ * s * s * s + (3 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₂ * c₂ * s * s * s + (2 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₂ * c₂ * s * s * s)) / ((36 : K)))]⟩,
       ⟨5, -1, [((((3 : K) * c₁)) / ((16 : K))), ((((3 : K) * (v₃ : K) * c₁ * c₁ * s)) / ((16 : K))), ((((3 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * s * s + (9 : K) * (v₃ : K) * c₁ * c₁ * c₁ * s * s)) / ((32 : K))), ((((v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s * s * s + (9 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s * s * s + (2 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s * s * s)) / ((32 : K))), ((((v₃ : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s + (18 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s + (35 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s + (18 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s)) / ((128 : K)))]⟩,
       ⟨5, 0, [(1 : K), (((-(7 : K) * c₁ * s)) / ((4 : K)))]⟩,
       ⟨5, 0, [(1 : K), ((((3 : K) * c₁ * s)) / ((4 : K)))]⟩,
       ⟨5, 0, [(1 : K), (((-(3 : K) * c₁ * s)) / ((4 : K)))]⟩,
       ⟨5, 0, [c₁, (((-(14 : K) * (v₃ : K) * c₁ * c₁ * s + (7 : K) * c₁ * c₁ * s)) / ((4 : K))), ((((98 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * s * s - (147 : K) * (v₃ : K) * c₁ * c₁ * c₁ * s * s + (49 : K) * c₁ * c₁ * c₁ * s * s)) / ((16 : K))), (((-(1372 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s * s * s + (4116 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s * s * s - (3773 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s * s * s + (1029 : K) * c₁ * c₁ * c₁ * c₁ * s * s * s)) / ((192 : K))), ((((9604 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s - (48020 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s + (84035 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s - (60025 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s + (14406 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s)) / ((1536 : K)))]⟩,
       ⟨1, 0, [c₂]⟩,
       ⟨1, 0, [(1 : K)]⟩,
       ⟨1, 0, [c₁]⟩,
       ⟨1, 0, [c₂]⟩,
       ⟨5, 0, [(1 : K), ((((3 : K) * (v₃ : K) * c₁ * s)) / ((4 : K))), ((((9 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * s * s - (9 : K) * (v₃ : K) * c₁ * c₁ * s * s)) / ((32 : K))), ((((9 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * s * s * s - (27 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * s * s * s + (18 : K) * (v₃ : K) * c₁ * c₁ * c₁ * s * s * s)) / ((128 : K))), ((((27 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s * s * s * s - (162 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s * s * s * s + (297 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s * s * s * s - (162 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s * s * s * s)) / ((2048 : K)))]⟩,
       ⟨1, 0, [c₁]⟩,
       ⟨3, 0, [c₂, (((-(3 : K) * (v₃ : K) * c₁ * c₂ * s + (3 : K) * c₁ * c₂ * s)) / ((4 : K))), ((((9 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₂ * s * s - (27 : K) * (v₃ : K) * c₁ * c₁ * c₂ * s * s + (18 : K) * c₁ * c₁ * c₂ * s * s)) / ((32 : K)))]⟩,
       ⟨5, 0, [(1 : K), (((-(3 : K) * (v₃ : K) * c₁ * s)) / ((4 : K))), ((((9 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * s * s - (9 : K) * (v₃ : K) * c₁ * c₁ * s * s)) / ((32 : K))), (((-(9 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * s * s * s + (27 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * s * s * s - (18 : K) * (v₃ : K) * c₁ * c₁ * c₁ * s * s * s)) / ((128 : K))), ((((27 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s * s * s * s - (162 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s * s * s * s + (297 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s * s * s * s - (162 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s * s * s * s)) / ((2048 : K)))]⟩,
       ⟨5, 2, [(((-(6 : K) * c₁)) / (c₂)), ((((15 : K) * (v₃ : K) * c₁ * c₁ * s)) / (c₂)), (((-(150 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * s * s + (171 : K) * (v₃ : K) * c₁ * c₁ * c₁ * s * s)) / ((8 : K) * c₂)), ((((250 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s * s * s - (855 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s * s * s + (311 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s * s * s)) / ((16 : K) * c₂)), (((-(2500 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s + (17100 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s - (22187 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s + (7587 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s)) / ((256 : K) * c₂))]⟩,
       ⟨1, 2, [(-(6 : K))]⟩,
       ⟨1, 4, [((((36 : K) * c₁)) / (c₂))]⟩,
       ⟨1, 2, [((((3 : K) * c₁ * c₁ * s)) / ((2 : K) * c₂ * c₂))]⟩,
       ⟨5, 0, [(1 : K)]⟩,
       ⟨5, 0, [((((3 : K) * c₁ * c₁)) / ((8 : K) * c₂ * c₂)), (((-(9 : K) * (v₃ : K) * c₁ * c₁ * c₁ * s)) / ((32 : K) * c₂ * c₂)), ((((27 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s * s - (27 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s * s)) / ((256 : K) * c₂ * c₂)), (((-(27 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s + (81 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s - (54 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s)) / ((1024 : K) * c₂ * c₂)), ((((81 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s - (486 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s + (891 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s - (486 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s)) / ((16384 : K) * c₂ * c₂))]⟩,
       ⟨3, 1, [((((3 : K) * c₁ * c₁ * c₁)) / ((4 : K) * c₂ * c₂ * c₂)), (((-(21 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s)) / ((16 : K) * c₂ * c₂ * c₂)), ((((147 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (171 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s)) / ((128 : K) * c₂ * c₂ * c₂))]⟩,
       ⟨5, 0, [((((3 : K) * c₁ * c₁)) / ((8 : K) * c₂ * c₂))]⟩,
       ⟨3, 1, [(((-(3 : K) * c₁ * c₁ * c₁)) / ((4 : K) * c₂ * c₂ * c₂)), ((((21 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s)) / ((16 : K) * c₂ * c₂ * c₂)), (((-(147 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s + (171 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s)) / ((128 : K) * c₂ * c₂ * c₂))]⟩,
       ⟨3, 3, [(((-(9 : K) * c₁ * c₁ * c₁ * c₁)) / ((2 : K) * c₂ * c₂ * c₂ * c₂)), ((((63 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s)) / ((4 : K) * c₂ * c₂ * c₂ * c₂)), (((-(441 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s + (405 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s)) / ((16 : K) * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨3, 3, [(((-(9 : K) * c₁ * c₁ * c₁ * c₁)) / ((2 : K) * c₂ * c₂ * c₂ * c₂)), ((((153 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s)) / ((8 : K) * c₂ * c₂ * c₂ * c₂)), (((-(2601 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s + (1539 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s)) / ((64 : K) * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 3, [(((-(9 : K) * c₁ * c₁ * c₁ * c₁)) / ((2 : K) * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨3, 4, [((((297 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s)) / ((64 : K) * c₂ * c₂ * c₂)), (((-(2079 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s + (1512 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s)) / ((256 : K) * c₂ * c₂ * c₂)), ((((14553 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s - (47898 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s + (19305 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s)) / ((2048 : K) * c₂ * c₂ * c₂))]⟩,
       ⟨3, 4, [((((297 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s)) / ((64 : K) * c₂ * c₂ * c₂)), (((-(2079 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s + (1512 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s)) / ((256 : K) * c₂ * c₂ * c₂)), ((((14553 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s - (47898 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s + (19305 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s)) / ((2048 : K) * c₂ * c₂ * c₂))]⟩,
       ⟨3, 0, [(-(1 : K)), ((((3 : K) * (v₃ : K) * c₁ * s)) / ((4 : K))), (((-(9 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * s * s - (9 : K) * (v₃ : K) * c₁ * c₁ * s * s)) / ((32 : K)))]⟩,
       ⟨1, 0, [(-(1 : K))]⟩,
       ⟨3, 1, [((((33 : K) * (v₃ : K) * c₁ * c₂ * s * s)) / ((32 : K))), ((((231 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₂ * s * s * s + (168 : K) * (v₃ : K) * c₁ * c₁ * c₂ * s * s * s)) / ((128 : K))), ((((1617 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₂ * s * s * s * s + (5322 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₂ * s * s * s * s + (2145 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₂ * s * s * s * s)) / ((1024 : K)))]⟩,
       ⟨1, 0, [(-(1 : K))]⟩,
       ⟨1, 0, [(-(1 : K))]⟩,
       ⟨3, -1, [(((32 : K)) / ((33 : K) * c₁ * c₂ * (v₃ : K) * s * s)), (((-(616 : K) * (v₃ : K) - (448 : K))) / ((363 : K) * c₂ * s * (v₃ : K))), ((((5929 : K) * (v₃ : K) * (v₃ : K) * c₁ - (2266 : K) * (v₃ : K) * c₁ - (1593 : K) * c₁)) / ((3993 : K) * c₂ * (v₃ : K)))]⟩,
       ⟨⟨1, 3, [s]⟩, ⟨1, 3, [(-c₁ * s)]⟩, ⟨1, 2, [(((6 : K)) / (c₂))]⟩, ⟨1, 2, [(((-(6 : K) * c₁)) / (c₂))]⟩⟩,
       ⟨⟨3, 0, [(-(1 : K)), ((((3 : K) * (v₃ : K) * c₁ * s)) / ((4 : K))), (((-(9 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * s * s - (9 : K) * (v₃ : K) * c₁ * c₁ * s * s)) / ((32 : K)))]⟩, ⟨3, -3, [(((-(64 : K) * c₂)) / ((99 : K) * (v₃ : K) * c₁ * c₁ * s * s * s)), ((((2464 : K) * (v₃ : K) * c₂ + (368 : K) * c₂)) / ((1089 : K) * c₁ * (v₃ : K) * s * s)), (((-(47432 : K) * (v₃ : K) * (v₃ : K) * c₂ + (1562 : K) * (v₃ : K) * c₂ + (10578 : K) * c₂)) / ((11979 : K) * s * (v₃ : K)))]⟩, ⟨3, 2, [((((3 : K) * c₁ * s)) / ((2 : K) * c₂ * c₂)), ((((3 : K) * (v₃ : K) * c₁ * c₁ * s * s)) / ((2 : K) * c₂ * c₂)), ((((3 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * s * s * s - (3 : K) * (v₃ : K) * c₁ * c₁ * c₁ * s * s * s)) / ((4 : K) * c₂ * c₂))]⟩, ⟨3, -1, [(((32 : K)) / ((33 : K) * c₁ * c₂ * (v₃ : K) * s * s)), (((-(616 : K) * (v₃ : K) - (448 : K))) / ((363 : K) * c₂ * s * (v₃ : K))), ((((5929 : K) * (v₃ : K) * (v₃ : K) * c₁ - (2266 : K) * (v₃ : K) * c₁ - (1593 : K) * c₁)) / ((3993 : K) * c₂ * (v₃ : K)))]⟩⟩,
       ⟨⟨1, 0, [(-(1 : K))]⟩, ⟨1, -1, [(((-(3 : K) * c₁)) / ((16 : K)))]⟩, ⟨1, 2, [((((33 : K) * (v₃ : K) * c₁ * c₁ * s * s)) / ((16 : K) * c₂))]⟩, ⟨1, 1, [((((99 : K) * (v₃ : K) * c₁ * c₁ * c₁ * s * s)) / ((256 : K) * c₂))]⟩⟩⟩ := by
  dsimp (config := { zeta := true, beta := true, iota := true, proj := true }) only [B1StepStgCond]
  try generalize h__d3 : (((99 : K) * c₁ * (s * s * s)) - ((4 : K) * c₂ * s) + ((8 : K) * c₂)) = d__3 at *
  try generalize h__d2 : (((33 : K) * s) - (1 : K)) = d__2 at *
  try generalize h__d4 : (s - (2 : K)) = d__4 at *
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
      ⟨by b1_om, by b1_om, by b1_om, by b1_zto, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (297 : K) ≠ 0)) hv_nz1) hs) hs) hc1) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (64 : K) ≠ 0)) hc2) hc2) hc2))⟩, by b1_jp,
      (by b1_om), by b1_jp⟩,
     ⟨⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (9 : K) ≠ 0)) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (2 : K) ≠ 0)) hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (9 : K) ≠ 0)) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (2 : K) ≠ 0)) hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (9 : K) ≠ 0)) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (2 : K) ≠ 0)) hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (by norm_num : (-1 : K) ≠ 0), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (by norm_num : (-1 : K) ≠ 0), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (33 : K) ≠ 0)) hc1) hc2) hv_nz1) hs) hs) ((by norm_num : (32 : K) ≠ 0))), by b1_om, by b1_om, by b1_eq⟩,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp⟩⟩

set_option linter.unusedVariables false in
set_option maxHeartbeats 6000000 in
private theorem cHD3_Bm_eq1_L2_cond {K : Type u} [Field K] [CharZero K]
    (v₁ v₂ v₃ : ℤ) {c₁ c₂ s : K}
    (hc1 : c₁ ≠ 0) (hc2 : c₂ ≠ 0) (hs : s ≠ 0)
    (hv1 : v₁ = 2 * v₃ - 1)
    (hv2 : v₂ = v₃ - 1)
    (hv3 : v₃ ≤ -1)
    (hv_nz1 : (v₃ : K) ≠ 0)
    (hs_nz1 : (((33 : K) * s) - (1 : K)) ≠ 0)
    (hs_nz2 : (((99 : K) * c₁ * (s * s * s)) - ((4 : K) * c₂ * s) + ((8 : K) * c₂)) ≠ 0)
    (hs_nz3 : (s - (2 : K)) ≠ 0) :
    B1StepStgCond ⟨.XE (.TL), .XR, .XE (.TL), .XL, .XL, .XE (.TR), .XL, .XR, .XL, .XR, .XL, .XR, .XR, .XE (.TE 2), .XE (.TL), .XE (.TE 2)⟩ (2 * v₃ - 1) (v₃ - 1) (v₃) (c₁) c₂
      ⟨(-v₃), (v₁ + v₂ - v₃ + 2), (-2 * v₂ - 1), (v₁ - v₂)⟩ ⟨(-v₃), (v₁ + v₂ - v₃ + 2), (-v₁ - 2 * v₂ + v₃ - 2), (-v₂ + v₃ - 1)⟩ ⟨(-v₁ - 1), 0, (-v₂), (v₁ - v₂)⟩
      ⟨⟨3, 0, [(-(1 : K)), ((v₃ : K) * c₁ * s), (((-(v₃ : K) * (v₃ : K) * c₁ * c₁ * s * s - (v₃ : K) * c₁ * c₁ * s * s)) / ((2 : K)))]⟩, ⟨3, -1, [(((-c₂)) / ((2 : K) * s)), (((-(v₃ : K) * c₁ * c₂ - c₁ * c₂)) / ((2 : K))), (-(v₃ : K) * (v₃ : K) * c₁ * c₁ * c₂ * s - (v₃ : K) * c₁ * c₁ * c₂ * s)]⟩, ⟨3, 1, [(((-c₁ * s)) / (c₂ * c₂))]⟩, ⟨3, 0, [(((-c₁)) / ((2 : K) * c₂)), (((-(v₃ : K) * c₁ * c₁ * s)) / (c₂)), (((-(7 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * s * s - (v₃ : K) * c₁ * c₁ * c₁ * s * s)) / ((4 : K) * c₂))]⟩⟩
      ⟨⟨3, 0, [(-(1 : K)), ((((3 : K) * (v₃ : K) * c₁ * s)) / ((4 : K))), (((-(9 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * s * s - (9 : K) * (v₃ : K) * c₁ * c₁ * s * s)) / ((32 : K)))]⟩, ⟨3, -3, [(((-(64 : K) * c₂)) / ((99 : K) * (v₃ : K) * c₁ * c₁ * s * s * s)), ((((2464 : K) * (v₃ : K) * c₂ + (368 : K) * c₂)) / ((1089 : K) * c₁ * (v₃ : K) * s * s)), (((-(47432 : K) * (v₃ : K) * (v₃ : K) * c₂ + (1562 : K) * (v₃ : K) * c₂ + (10578 : K) * c₂)) / ((11979 : K) * s * (v₃ : K)))]⟩, ⟨3, 2, [((((3 : K) * c₁ * s)) / ((2 : K) * c₂ * c₂)), ((((3 : K) * (v₃ : K) * c₁ * c₁ * s * s)) / ((2 : K) * c₂ * c₂)), ((((3 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * s * s * s - (3 : K) * (v₃ : K) * c₁ * c₁ * c₁ * s * s * s)) / ((4 : K) * c₂ * c₂))]⟩, ⟨3, -1, [(((32 : K)) / ((33 : K) * c₁ * c₂ * (v₃ : K) * s * s)), (((-(616 : K) * (v₃ : K) - (448 : K))) / ((363 : K) * c₂ * s * (v₃ : K))), ((((5929 : K) * (v₃ : K) * (v₃ : K) * c₁ - (2266 : K) * (v₃ : K) * c₁ - (1593 : K) * c₁)) / ((3993 : K) * c₂ * (v₃ : K)))]⟩⟩
      ⟨⟨5, 1, [(3 : K)]⟩, ⟨3, 1, [(-c₁)]⟩, ⟨5, 0, [(((2 : K)) / (c₂))]⟩, ⟨3, 0, [(((-(2 : K) * c₁)) / ((3 : K) * c₂))]⟩⟩
      ⟨(-v₃), (v₁ - v₃ + 1), (-v₁ - 2 * v₂ + v₃ - 2), (-2 * v₂ + v₃ - 2)⟩ ⟨(-v₃), (v₁ + v₂ - v₃ + 2), (-3 * v₂ - 2), (v₁ - 2 * v₂ - 1)⟩ ⟨(v₂ - v₃ + 1), (v₂ + 1), 1, v₃⟩
      ⟨⟨3, 0, [((c₁) / ((2 : K) * c₂)), ((((v₃ : K) * c₁ * c₁ * s)) / ((2 : K) * c₂)), ((((2 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * s * s + (v₃ : K) * c₁ * c₁ * c₁ * s * s)) / ((2 : K) * c₂))]⟩,
       ⟨3, -1, [(((-(32 : K))) / ((33 : K) * c₁ * c₂ * (v₃ : K) * s * s)), ((((880 : K) * (v₃ : K) + (448 : K))) / ((363 : K) * c₂ * s * (v₃ : K))), (((-(12100 : K) * (v₃ : K) * (v₃ : K) * c₁ - (2519 : K) * (v₃ : K) * c₁ + (1593 : K) * c₁)) / ((3993 : K) * c₂ * (v₃ : K)))]⟩,
       ⟨3, 1, [(((-(2 : K) * c₁)) / (c₂))]⟩,
       ⟨3, 0, [(1 : K), (((-(7 : K) * (v₃ : K) * c₁ * s)) / ((4 : K))), ((((49 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * s * s + (25 : K) * (v₃ : K) * c₁ * c₁ * s * s)) / ((32 : K)))]⟩,
       ⟨3, 2, [(((-(3 : K) * c₁ * s)) / (c₂ * c₂)), ((((3 : K) * c₁ * c₁ * s)) / ((2 : K) * c₂ * c₂))]⟩,
       ⟨3, 2, [(((c₁ * c₁ * s)) / (c₂ * c₂ * c₂))]⟩,
       ⟨3, 0, [(((-c₁)) / (c₂ * c₂)), (((-(4 : K) * (v₃ : K) * c₁ * c₁ * s + c₁ * c₁)) / ((2 : K) * c₂ * c₂)), (((-(7 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * s * s - (v₃ : K) * c₁ * c₁ * c₁ * s * s + (2 : K) * (v₃ : K) * c₁ * c₁ * c₁ * s + c₁ * c₁ * c₁ * s)) / ((2 : K) * c₂ * c₂))]⟩,
       ⟨3, -1, [(((-(64 : K))) / ((99 : K) * (v₃ : K) * c₂ * c₂ * s * s)), ((((1232 : K) * (v₃ : K) * c₁ + (896 : K) * c₁)) / ((1089 : K) * s * (v₃ : K) * c₂ * c₂)), (((-(11858 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ + (4532 : K) * (v₃ : K) * c₁ * c₁ + (3186 : K) * c₁ * c₁)) / ((11979 : K) * (v₃ : K) * c₂ * c₂))]⟩,
       ⟨3, 1, [(((-(3 : K) * c₁)) / ((2 : K) * c₂)), (((-(3 : K) * (v₃ : K) * c₁ * c₁ * s)) / ((8 : K) * c₂)), (((-(147 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * s * s - (123 : K) * (v₃ : K) * c₁ * c₁ * c₁ * s * s)) / ((64 : K) * c₂))]⟩,
       ⟨3, 0, [((((32 : K) * c₁)) / ((33 : K) * (v₃ : K) * s * s * c₂ * c₂ * c₂)), ((((88 : K) * (v₃ : K) * c₁ * c₁ - (448 : K) * c₁ * c₁)) / ((363 : K) * s * (v₃ : K) * c₂ * c₂ * c₂)), ((((5929 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ - (10186 : K) * (v₃ : K) * c₁ * c₁ * c₁ - (1593 : K) * c₁ * c₁ * c₁)) / ((3993 : K) * (v₃ : K) * c₂ * c₂ * c₂))]⟩,
       ⟨3, -2, [(((-(32 : K))) / ((99 : K) * c₂ * (v₃ : K) * s * s * s)), ((((176 : K) * (v₃ : K) * c₁ + (32 : K) * c₁)) / ((363 : K) * c₂ * (v₃ : K) * s * s)), (((-(10164 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ + (4345 : K) * (v₃ : K) * c₁ * c₁ + (6521 : K) * c₁ * c₁)) / ((11979 : K) * c₂ * s * (v₃ : K)))]⟩,
       ⟨3, 0, [(((-(32 : K))) / ((33 : K) * c₂ * (v₃ : K) * s * s)), ((((1232 : K) * (v₃ : K) * c₁ + (448 : K) * c₁)) / ((363 : K) * c₂ * s * (v₃ : K))), (((-(23716 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ - (9383 : K) * (v₃ : K) * c₁ * c₁ + (1593 : K) * c₁ * c₁)) / ((3993 : K) * c₂ * (v₃ : K)))]⟩,
       ⟨3, -2, [(((-(32 : K))) / ((33 : K) * c₁ * (v₃ : K) * s * s * s)), ((((528 : K) * (v₃ : K) * s + (184 : K) * s - (176 : K))) / ((363 : K) * (v₃ : K) * s * s * s)), (((-(10164 : K) * (v₃ : K) * (v₃ : K) * c₁ * s + (2893 : K) * (v₃ : K) * c₁ * s + (2904 : K) * (v₃ : K) * c₁ + (5289 : K) * c₁ * s + (528 : K) * c₁)) / ((3993 : K) * (v₃ : K) * s * s))]⟩,
       ⟨3, 0, [((((32 : K) * c₁)) / ((33 : K) * (v₃ : K) * s * s * c₂ * c₂ * c₂)), (((-(528 : K) * (v₃ : K) * c₁ * c₁ - (448 : K) * c₁ * c₁)) / ((363 : K) * s * (v₃ : K) * c₂ * c₂ * c₂)), ((((10164 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ + (1463 : K) * (v₃ : K) * c₁ * c₁ * c₁ - (1593 : K) * c₁ * c₁ * c₁)) / ((3993 : K) * (v₃ : K) * c₂ * c₂ * c₂))]⟩,
       ⟨3, -1, [((c₂) / ((2 : K) * s)), ((((v₃ : K) * c₁ * c₂ + (4 : K) * c₁ * c₂)) / ((8 : K))), ((((49 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₂ * s + (49 : K) * (v₃ : K) * c₁ * c₁ * c₂ * s)) / ((64 : K)))]⟩,
       ⟨3, 1, [(((-(3 : K) * c₁)) / ((2 : K) * c₂)), (((-(3 : K) * (v₃ : K) * c₁ * c₁ * s)) / (c₂)), (((-(21 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * s * s - (3 : K) * (v₃ : K) * c₁ * c₁ * c₁ * s * s)) / ((4 : K) * c₂))]⟩,
       ⟨3, -2, [(((c₂ * c₂ * c₂)) / (s * c₁ * c₁)), ((((3 : K) * c₂ * c₂ * c₂ * s + (2 : K) * c₂ * c₂ * c₂)) / ((4 : K) * c₁ * s)), (((c₂ * c₂ * c₂)) / ((2 : K)))]⟩,
       ⟨3, -1, [(((64 : K)) / ((99 : K) * c₁ * (v₃ : K) * s * s)), (((-(2640 : K) * (v₃ : K) - (896 : K))) / ((1089 : K) * s * (v₃ : K))), ((((42834 : K) * (v₃ : K) * (v₃ : K) * c₁ + (11308 : K) * (v₃ : K) * c₁ - (3186 : K) * c₁)) / ((11979 : K) * (v₃ : K)))]⟩,
       ⟨3, 0, [(1 : K), ((((2 : K) * c₁ * s - c₁)) / ((2 : K))), (((-c₁ * c₁ * s)) / ((2 : K)))]⟩,
       ⟨3, 0, [(1 : K), ((((3 : K) * c₁ * s + (2 : K) * c₁)) / ((4 : K))), (((c₁ * c₁ * s)) / ((2 : K)))]⟩,
       ⟨3, 0, [(1 : K), (((-c₁)) / ((2 : K))), (((-c₁ * c₁ * s)) / ((2 : K)))]⟩,
       ⟨1, 0, [c₁]⟩,
       ⟨1, 0, [c₂]⟩,
       ⟨3, 0, [(1 : K), ((((2 : K) * (v₃ : K) * c₁ * s - (v₃ : K) * c₁)) / ((2 : K))), ((((4 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * s * s - (4 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * s + (v₃ : K) * (v₃ : K) * c₁ * c₁ - (4 : K) * (v₃ : K) * c₁ * c₁ * s * s - (v₃ : K) * c₁ * c₁)) / ((8 : K)))]⟩,
       ⟨1, 0, [c₁]⟩,
       ⟨1, 0, [c₂]⟩,
       ⟨3, 0, [(1 : K), ((((3 : K) * (v₃ : K) * c₁ * s + (2 : K) * (v₃ : K) * c₁)) / ((4 : K))), ((((9 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * s * s + (12 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * s + (4 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ - (9 : K) * (v₃ : K) * c₁ * c₁ * s * s + (4 : K) * (v₃ : K) * c₁ * c₁ * s - (4 : K) * (v₃ : K) * c₁ * c₁)) / ((32 : K)))]⟩,
       ⟨1, 0, [c₁]⟩,
       ⟨3, 0, [c₂, (((-(v₃ : K) * c₁ * c₂ + c₁ * c₂)) / ((2 : K))), ((((v₃ : K) * (v₃ : K) * c₁ * c₁ * c₂ - (4 : K) * (v₃ : K) * c₁ * c₁ * c₂ * s - (3 : K) * (v₃ : K) * c₁ * c₁ * c₂ + (4 : K) * c₁ * c₁ * c₂ * s + (2 : K) * c₁ * c₁ * c₂)) / ((8 : K)))]⟩,
       ⟨3, 0, [(1 : K), (((-(v₃ : K) * c₁)) / ((2 : K))), ((((v₃ : K) * (v₃ : K) * c₁ * c₁ - (4 : K) * (v₃ : K) * c₁ * c₁ * s - (v₃ : K) * c₁ * c₁)) / ((8 : K)))]⟩,
       ⟨1, 2, [(((-(3 : K) * c₁ * c₁ * s)) / (c₂ * c₂))]⟩,
       ⟨3, 0, [(1 : K), (((-(3 : K) * (v₃ : K) * c₁ * s - (2 : K) * (v₃ : K) * c₁)) / ((4 : K))), ((((9 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * s * s + (12 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * s + (4 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ + (9 : K) * (v₃ : K) * c₁ * c₁ * s * s - (4 : K) * (v₃ : K) * c₁ * c₁)) / ((32 : K)))]⟩,
       ⟨3, 1, [((((3 : K) * c₁)) / ((2 : K) * c₂)), ((((15 : K) * (v₃ : K) * c₁ * c₁ * s - (6 : K) * (v₃ : K) * c₁ * c₁)) / ((8 : K) * c₂)), ((((219 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * s * s - (60 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * s + (12 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ + (75 : K) * (v₃ : K) * c₁ * c₁ * c₁ * s * s - (12 : K) * (v₃ : K) * c₁ * c₁ * c₁)) / ((64 : K) * c₂))]⟩,
       ⟨1, 2, [(((c₁ * c₁ * c₁ * s)) / (c₂ * c₂ * c₂))]⟩,
       ⟨3, 0, [(1 : K)]⟩,
       ⟨3, -1, [(((-(64 : K))) / ((99 : K) * (v₃ : K) * c₂ * c₂ * s * s)), ((((1232 : K) * (v₃ : K) * c₁ * s + (352 : K) * (v₃ : K) * c₁ + (896 : K) * c₁ * s)) / ((1089 : K) * (v₃ : K) * c₂ * c₂ * s * s)), (((-(11858 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * s * s - (6776 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * s - (968 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ + (4532 : K) * (v₃ : K) * c₁ * c₁ * s * s - (1056 : K) * (v₃ : K) * c₁ * c₁ * s + (968 : K) * (v₃ : K) * c₁ * c₁ + (3186 : K) * c₁ * c₁ * s * s)) / ((11979 : K) * (v₃ : K) * c₂ * c₂ * s * s))]⟩,
       ⟨3, -1, [((((64 : K) * c₁)) / ((99 : K) * (v₃ : K) * s * s * c₂ * c₂ * c₂)), ((((176 : K) * (v₃ : K) * c₁ * c₁ * s - (352 : K) * (v₃ : K) * c₁ * c₁ - (896 : K) * c₁ * c₁ * s)) / ((1089 : K) * (v₃ : K) * s * s * c₂ * c₂ * c₂)), ((((11858 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * s * s - (968 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * s + (968 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ - (20372 : K) * (v₃ : K) * c₁ * c₁ * c₁ * s * s + (1056 : K) * (v₃ : K) * c₁ * c₁ * c₁ * s - (968 : K) * (v₃ : K) * c₁ * c₁ * c₁ - (3186 : K) * c₁ * c₁ * c₁ * s * s)) / ((11979 : K) * (v₃ : K) * s * s * c₂ * c₂ * c₂))]⟩,
       ⟨1, 0, [(((-c₁ * c₁)) / (c₂ * c₂))]⟩,
       ⟨3, -1, [(((-(64 : K) * c₁)) / ((99 : K) * (v₃ : K) * s * s * c₂ * c₂ * c₂)), (((-(176 : K) * (v₃ : K) * c₁ * c₁ * s + (352 : K) * (v₃ : K) * c₁ * c₁ + (896 : K) * c₁ * c₁ * s)) / ((1089 : K) * (v₃ : K) * s * s * c₂ * c₂ * c₂)), (((-(11858 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * s * s + (968 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * s - (968 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ + (20372 : K) * (v₃ : K) * c₁ * c₁ * c₁ * s * s - (1056 : K) * (v₃ : K) * c₁ * c₁ * c₁ * s + (968 : K) * (v₃ : K) * c₁ * c₁ * c₁ + (3186 : K) * c₁ * c₁ * c₁ * s * s)) / ((11979 : K) * (v₃ : K) * s * s * c₂ * c₂ * c₂))]⟩,
       ⟨1, 1, [(((-(64 : K) * c₁ * c₁ * c₁)) / ((33 : K) * s * (v₃ : K) * c₂ * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 1, [(((-(64 : K) * c₁ * c₁ * c₁)) / ((33 : K) * s * (v₃ : K) * c₂ * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 2, [(((-(4 : K) * c₁ * c₁ * c₁ * c₁ * s + (8 : K) * c₁ * c₁ * c₁ * c₁)) / ((33 : K) * s * s * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨3, 0, [((((32 : K) * c₁)) / ((33 : K) * (v₃ : K) * s * s * c₂ * c₂ * c₂)), ((((88 : K) * (v₃ : K) * c₁ * c₁ * s - (176 : K) * (v₃ : K) * c₁ * c₁ - (448 : K) * c₁ * c₁ * s)) / ((363 : K) * (v₃ : K) * s * s * c₂ * c₂ * c₂)), ((((5929 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₂ * s * s - (484 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₂ * s + (484 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₂ + (11979 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s * s * s - (10186 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₂ * s * s + (528 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₂ * s - (484 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₂ - (1593 : K) * c₁ * c₁ * c₁ * c₂ * s * s)) / ((3993 : K) * (v₃ : K) * s * s * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 2, [((((99 : K) * c₁ * c₁ * c₁ * c₁ * s * s * s - (4 : K) * c₁ * c₁ * c₁ * c₂ * s + (8 : K) * c₁ * c₁ * c₁ * c₂)) / ((33 : K) * s * s * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 0, [(-(1 : K))]⟩,
       ⟨1, 1, [(((-(v₃ : K) * c₁ * c₂ * s + (2 : K) * (v₃ : K) * c₁ * c₂)) / ((16 : K) * s))]⟩,
       ⟨1, 1, [((((99 : K) * (v₃ : K) * c₁ * c₂ * s * s * s - (4 : K) * (v₃ : K) * c₂ * c₂ * s + (8 : K) * (v₃ : K) * c₂ * c₂)) / ((64 : K) * s))]⟩,
       ⟨1, 0, [(-(1 : K))]⟩,
       ⟨1, -1, [(((-(16 : K) * s)) / ((s - (2 : K)) * c₁ * c₂ * (v₃ : K)))]⟩,
       ⟨1, -1, [((((64 : K) * s)) / (c₂ * (v₃ : K) * (((99 : K) * c₁ * (s * s * s)) - ((4 : K) * c₂ * s) + ((8 : K) * c₂))))]⟩,
       ⟨⟨1, 0, [(-(1 : K))]⟩, ⟨1, -2, [(((-(8 : K))) / ((s - (2 : K)) * c₁ * (v₃ : K)))]⟩, ⟨1, 2, [((((3 : K) * c₁ * s)) / (c₂ * c₂))]⟩, ⟨1, 0, [((((24 : K) * s)) / ((s - (2 : K)) * (v₃ : K) * c₂ * c₂))]⟩⟩,
       ⟨⟨1, 0, [(-(1 : K))]⟩, ⟨1, -3, [(((-(64 : K) * c₂ * c₂)) / ((v₃ : K) * c₁ * c₁ * (((99 : K) * c₁ * (s * s * s)) - ((4 : K) * c₂ * s) + ((8 : K) * c₂))))]⟩, ⟨1, 2, [(((c₁ * c₁ * s)) / (c₂ * c₂ * c₂))]⟩, ⟨1, -1, [((((64 : K) * s)) / (c₂ * (v₃ : K) * (((99 : K) * c₁ * (s * s * s)) - ((4 : K) * c₂ * s) + ((8 : K) * c₂))))]⟩⟩,
       ⟨⟨1, 1, [(((-(v₃ : K) * c₁ * c₂ * s + (2 : K) * (v₃ : K) * c₁ * c₂)) / ((16 : K) * s))]⟩, ⟨1, 0, [(((-(4 : K) * c₂ * s + (8 : K) * c₂)) / ((99 : K) * s * s * s))]⟩, ⟨1, 1, [(((-(99 : K) * (v₃ : K) * c₁ * c₁ * s * s * s + (4 : K) * (v₃ : K) * c₁ * c₂ * s - (8 : K) * (v₃ : K) * c₁ * c₂)) / ((64 : K) * c₂ * s))]⟩, ⟨1, 0, [(((-(99 : K) * c₁ * s * s * s + (4 : K) * c₂ * s - (8 : K) * c₂)) / ((99 : K) * c₂ * s * s * s))]⟩⟩⟩ := by
  dsimp (config := { zeta := true, beta := true, iota := true, proj := true }) only [B1StepStgCond]
  try generalize h__d3 : (((99 : K) * c₁ * (s * s * s)) - ((4 : K) * c₂ * s) + ((8 : K) * c₂)) = d__3 at *
  try generalize h__d2 : (((33 : K) * s) - (1 : K)) = d__2 at *
  try generalize h__d4 : (s - (2 : K)) = d__4 at *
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
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero ((by norm_num : (-32 : K) ≠ 0)) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (33 : K) ≠ 0)) hc1) hv_nz1) hs) hs) hs))⟩, by b1_jp,
      (by b1_om), by b1_jp⟩,
     ⟨⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero ((by norm_num : (32 : K) ≠ 0)) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (33 : K) ≠ 0)) hv_nz1) hs) hs) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero ((by norm_num : (32 : K) ≠ 0)) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (33 : K) ≠ 0)) hv_nz1) hs) hs) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero ((by norm_num : (32 : K) ≠ 0)) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (33 : K) ≠ 0)) hv_nz1) hs) hs) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero ((by norm_num : (-3 : K) ≠ 0)) hc1) (mul_ne_zero ((by norm_num : (2 : K) ≠ 0)) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero ((by norm_num : (-3 : K) ≠ 0)) hc1) (mul_ne_zero ((by norm_num : (2 : K) ≠ 0)) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      by b1_jp,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero ((by norm_num : (-64 : K) ≠ 0)) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (99 : K) ≠ 0)) hv_nz1) hc2) hc2) hs) hs)), by b1_om, by b1_om, by b1_eq⟩⟩,
     ⟨by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev⟩,
     ⟨by b1_jp, (by b1_om), by b1_jp, by b1_jp,
      by b1_jp, (by b1_om), by b1_jp,
      by b1_jp, by b1_jp, (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_zto, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-4 : K) ≠ 0)) hs_nz3) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (33 : K) ≠ 0)) hs) hs) hc2) hc2) hc2) hc2))⟩, by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero ((by norm_num : (32 : K) ≠ 0)) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (33 : K) ≠ 0)) hv_nz1) hs) hs) hc2) hc2) hc2))⟩, by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_zto, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hc1) hc1) hc1) hs_nz2) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (33 : K) ≠ 0)) hs) hs) hc2) hc2) hc2) hc2))⟩, by b1_jp⟩,
     ⟨⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (64 : K) ≠ 0)) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (33 : K) ≠ 0)) hs) hv_nz1) hc2) hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (64 : K) ≠ 0)) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (33 : K) ≠ 0)) hs) hv_nz1) hc2) hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (64 : K) ≠ 0)) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (33 : K) ≠ 0)) hs) hv_nz1) hc2) hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (by norm_num : (-1 : K) ≠ 0), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-1 : K) ≠ 0)) hs_nz3) hc1) hc2) hv_nz1) (mul_ne_zero ((by norm_num : (16 : K) ≠ 0)) hs)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (hc2) hv_nz1) hs_nz2) (mul_ne_zero ((by norm_num : (64 : K) ≠ 0)) hs)), by b1_om, by b1_om, by b1_eq⟩,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp⟩⟩

set_option linter.unusedVariables false in
set_option maxHeartbeats 2400000 in
private theorem cHD3_Bm_eq1_L3_cond {K : Type u} [Field K] [CharZero K]
    (v₁ v₂ v₃ : ℤ) {c₁ c₂ s : K}
    (hc1 : c₁ ≠ 0) (hc2 : c₂ ≠ 0) (hs : s ≠ 0)
    (hv1 : v₁ = 2 * v₃ - 1)
    (hv2 : v₂ = v₃ - 1)
    (hv3 : v₃ ≤ -1)
    (hv_nz1 : (v₃ : K) ≠ 0)
    (hs_nz1 : (((33 : K) * s) - (1 : K)) ≠ 0)
    (hs_nz2 : (((99 : K) * c₁ * (s * s * s)) - ((4 : K) * c₂ * s) + ((8 : K) * c₂)) ≠ 0)
    (hs_nz3 : (s - (2 : K)) ≠ 0) :
    B1StepStgCond ⟨.XE (.TL), .XR, .XE (.TL), .XL, .XL, .XE (.TR), .XL, .XL, .XE (.TL), .XE (.TE 0), .XL, .XR, .XE (.TR), .XR, .XE (.TE 0), .XR⟩ (2 * v₃ - 1) (v₃ - 1) (v₃) (c₁) c₂
      ⟨(-v₃), (v₁ - v₃ + 1), (-v₂), (v₁ - v₂)⟩ ⟨(-v₃), (2 * v₁ - 2 * v₃ + 2), (-v₂), (2 * v₁ - v₂ - v₃ + 1)⟩ ⟨(v₂ - v₃ + 1), (v₂ + 1), 1, v₃⟩
      ⟨⟨1, 0, [(((-(1 : K))) / ((2 : K)))]⟩, ⟨1, 0, [((c₁) / ((3 : K)))]⟩, ⟨1, 0, [(((1 : K)) / (c₂))]⟩, ⟨1, 0, [(((-(2 : K) * c₁)) / ((3 : K) * c₂))]⟩⟩
      ⟨⟨1, 0, [(-(1 : K))]⟩, ⟨1, -1, [(((-(3 : K) * c₁)) / ((16 : K)))]⟩, ⟨1, 2, [((((33 : K) * (v₃ : K) * c₁ * c₁ * s * s)) / ((16 : K) * c₂))]⟩, ⟨1, 1, [((((99 : K) * (v₃ : K) * c₁ * c₁ * c₁ * s * s)) / ((256 : K) * c₂))]⟩⟩
      ⟨⟨1, 1, [(((-(v₃ : K) * c₁ * c₂ * s + (2 : K) * (v₃ : K) * c₁ * c₂)) / ((16 : K) * s))]⟩, ⟨1, 0, [(((-(4 : K) * c₂ * s + (8 : K) * c₂)) / ((99 : K) * s * s * s))]⟩, ⟨1, 1, [(((-(99 : K) * (v₃ : K) * c₁ * c₁ * s * s * s + (4 : K) * (v₃ : K) * c₁ * c₂ * s - (8 : K) * (v₃ : K) * c₁ * c₂)) / ((64 : K) * c₂ * s))]⟩, ⟨1, 0, [(((-(99 : K) * c₁ * s * s * s + (4 : K) * c₂ * s - (8 : K) * c₂)) / ((99 : K) * c₂ * s * s * s))]⟩⟩
      ⟨(-v₃), (v₁ - v₂ - v₃), 1, (v₁ - v₂)⟩ ⟨(-v₃), (v₁ - v₃ + 1), (-v₂), (v₁ - v₂)⟩ ⟨(v₂ - v₃ + 1), (v₁ + v₂ - v₃ + 2), 1, (v₁ + 1)⟩
      ⟨⟨1, 0, [((c₁) / ((3 : K) * c₂))]⟩,
       ⟨1, 1, [(((-(99 : K) * (v₃ : K) * c₁ * c₁ * c₁ * s * s)) / ((256 : K) * c₂))]⟩,
       ⟨1, 1, [((((99 : K) * (v₃ : K) * c₁ * c₁ * s * s * s * s - (198 : K) * (v₃ : K) * c₁ * c₁ * s * s * s - (4 : K) * (v₃ : K) * c₁ * c₂ * s * s + (16 : K) * (v₃ : K) * c₁ * c₂ * s - (16 : K) * (v₃ : K) * c₁ * c₂)) / ((1584 : K) * s * s * s * s))]⟩,
       ⟨1, 0, [(((1 : K)) / ((2 : K)))]⟩,
       ⟨1, 1, [(((-(v₃ : K) * c₁ * s + (2 : K) * (v₃ : K) * c₁)) / ((16 : K) * s))]⟩,
       ⟨1, 2, [((((99 : K) * (v₃ : K) * c₁ * c₁ * c₁ * s * s * s - (4 : K) * (v₃ : K) * c₁ * c₁ * c₂ * s + (8 : K) * (v₃ : K) * c₁ * c₁ * c₂)) / ((96 : K) * s * c₂ * c₂))]⟩,
       ⟨1, 1, [((((99 : K) * (v₃ : K) * c₁ * c₁ * c₁ * s * s * s - (4 : K) * (v₃ : K) * c₁ * c₁ * c₂ * s + (8 : K) * (v₃ : K) * c₁ * c₁ * c₂)) / ((96 : K) * s * c₂ * c₂))]⟩,
       ⟨1, 1, [(((-(99 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s * s * s + (4 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₂ * s - (8 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₂)) / ((256 : K) * s * c₂ * c₂))]⟩,
       ⟨1, 1, [((((v₃ : K) * c₁ * c₁ * s - (2 : K) * (v₃ : K) * c₁ * c₁)) / ((48 : K) * s))]⟩,
       ⟨1, 2, [(((-(99 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s + (198 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s + (4 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ * s * s - (16 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ * s + (16 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₂)) / ((6144 : K) * c₂ * c₂ * s * s))]⟩,
       ⟨1, 1, [((((99 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s - (4 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₂ * s + (8 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₂)) / ((768 : K) * s * c₂ * c₂))]⟩,
       ⟨1, 1, [(((-(v₃ : K) * c₁ * c₁ * c₁ * s + (2 : K) * (v₃ : K) * c₁ * c₁ * c₁)) / ((128 : K) * s))]⟩,
       ⟨1, 0, [((((v₃ : K) * c₁ * c₁ * c₁ * s - (2 : K) * (v₃ : K) * c₁ * c₁ * c₁)) / ((128 : K) * s))]⟩,
       ⟨1, 2, [(((-(99 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s + (198 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s + (4 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ * s * s - (16 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ * s + (16 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₂)) / ((12288 : K) * c₂ * c₂ * s * s))]⟩,
       ⟨1, 0, [(((-c₁)) / ((3 : K)))]⟩,
       ⟨1, 1, [((((v₃ : K) * c₁ * c₁ * s - (2 : K) * (v₃ : K) * c₁ * c₁)) / ((24 : K) * s))]⟩,
       ⟨1, -2, [((((96 : K) * c₂ * c₂ * s)) / ((v₃ : K) * c₁ * c₁ * (((99 : K) * c₁ * (s * s * s)) - ((4 : K) * c₂ * s) + ((8 : K) * c₂))))]⟩,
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
       ⟨1, 1, [(((-(v₃ : K) * c₁ * c₁ * s + (2 : K) * (v₃ : K) * c₁ * c₁)) / ((16 : K) * s))]⟩,
       ⟨1, 1, [(((-(v₃ : K) * c₁ * c₂ * s + (2 : K) * (v₃ : K) * c₁ * c₂)) / ((16 : K) * s))]⟩,
       ⟨1, 2, [((((v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₂ * s * s - (4 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₂ * s + (4 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₂)) / ((384 : K) * s * s))]⟩,
       ⟨1, 2, [((((99 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s * s * s - (4 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₂ * s + (8 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₂)) / ((96 : K) * s * c₂ * c₂))]⟩,
       ⟨1, 0, [(1 : K)]⟩,
       ⟨1, 1, [(((-(99 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s * s * s + (4 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₂ * s - (8 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₂)) / ((256 : K) * s * c₂ * c₂))]⟩,
       ⟨1, 2, [(((-(9801 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s * s * s + (792 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ * s * s * s * s - (1584 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ * s * s * s - (16 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ * c₂ * s * s + (64 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ * c₂ * s - (64 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ * c₂)) / ((24576 : K) * s * s * c₂ * c₂ * c₂))]⟩,
       ⟨1, 1, [((((495 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s * s * s - (20 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₂ * s + (40 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₂)) / ((768 : K) * s * c₂ * c₂))]⟩,
       ⟨1, 2, [((((9801 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s * s * s - (792 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ * s * s * s * s + (1584 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ * s * s * s + (16 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ * c₂ * s * s - (64 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ * c₂ * s + (64 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ * c₂)) / ((24576 : K) * s * s * c₂ * c₂ * c₂))]⟩,
       ⟨1, 3, [((((9801 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s * s * s * s - (19602 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s * s * s - (792 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ * s * s * s * s * s + (3168 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ * s * s * s * s - (3168 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ * s * s * s + (16 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ * c₂ * s * s * s - (96 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ * c₂ * s * s + (192 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ * c₂ * s - (128 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ * c₂)) / ((393216 : K) * c₂ * c₂ * c₂ * s * s * s))]⟩,
       ⟨1, 3, [((((9801 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s * s * s * s - (19602 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s * s * s - (792 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ * s * s * s * s * s + (3168 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ * s * s * s * s - (3168 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ * s * s * s + (16 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ * c₂ * s * s * s - (96 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ * c₂ * s * s + (192 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ * c₂ * s - (128 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ * c₂)) / ((393216 : K) * c₂ * c₂ * c₂ * s * s * s))]⟩,
       ⟨1, 4, [((((9801 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s * s * s * s * s - (39204 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s * s * s * s + (39204 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s * s * s - (792 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ * s * s * s * s * s * s + (4752 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ * s * s * s * s * s - (9504 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ * s * s * s * s + (6336 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ * s * s * s + (16 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ * c₂ * s * s * s * s - (128 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ * c₂ * s * s * s + (384 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ * c₂ * s * s - (512 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ * c₂ * s + (256 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ * c₂)) / ((9437184 : K) * c₂ * c₂ * s * s * s * s))]⟩,
       ⟨1, 2, [(((-(693 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s + (1386 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s + (28 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ * s * s - (112 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ * s + (112 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₂)) / ((12288 : K) * c₂ * c₂ * s * s))]⟩,
       ⟨1, 3, [(((-(99 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s * s + (396 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s - (396 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s + (4 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ * s * s * s - (24 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ * s * s + (48 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ * s - (32 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₂)) / ((98304 : K) * c₂ * s * s * s))]⟩,
       ⟨1, 0, [(-(1 : K))]⟩,
       ⟨1, 1, [(((-(v₃ : K) * c₁ * c₂ * s + (2 : K) * (v₃ : K) * c₁ * c₂)) / ((24 : K) * s))]⟩,
       ⟨1, 0, [((((4 : K) * c₂ * c₂ * s - (8 : K) * c₂ * c₂)) / (c₁ * (((99 : K) * c₁ * (s * s * s)) - ((4 : K) * c₂ * s) + ((8 : K) * c₂))))]⟩,
       ⟨1, 0, [(-(1 : K))]⟩,
       ⟨1, -1, [(((-(24 : K) * s)) / ((s - (2 : K)) * c₁ * c₂ * (v₃ : K)))]⟩,
       ⟨1, 0, [((((99 : K) * c₁ * c₁ * s * s * s - (4 : K) * c₁ * c₂ * s + (8 : K) * c₁ * c₂)) / ((4 : K) * (s - (2 : K)) * c₂ * c₂))]⟩,
       ⟨⟨1, 0, [(((-(1 : K))) / ((2 : K)))]⟩, ⟨1, -1, [((((8 : K) * s)) / ((s - (2 : K)) * c₂ * (v₃ : K)))]⟩, ⟨1, 1, [((((v₃ : K) * c₁ * s - (2 : K) * (v₃ : K) * c₁)) / ((16 : K) * s))]⟩, ⟨1, 0, [(((-c₁)) / (c₂))]⟩⟩,
       ⟨⟨1, 0, [(-(1 : K))]⟩, ⟨1, -2, [(((-(24 : K) * s)) / ((s - (2 : K)) * c₁ * (v₃ : K)))]⟩, ⟨1, 2, [((((99 : K) * (v₃ : K) * c₁ * c₁ * c₁ * s * s * s - (4 : K) * (v₃ : K) * c₁ * c₁ * c₂ * s + (8 : K) * (v₃ : K) * c₁ * c₁ * c₂)) / ((96 : K) * s * c₂ * c₂))]⟩, ⟨1, 0, [((((99 : K) * c₁ * c₁ * s * s * s - (4 : K) * c₁ * c₂ * s + (8 : K) * c₁ * c₂)) / ((4 : K) * (s - (2 : K)) * c₂ * c₂))]⟩⟩,
       ⟨⟨1, 1, [(((-(v₃ : K) * c₁ * c₂ * s + (2 : K) * (v₃ : K) * c₁ * c₂)) / ((24 : K) * s))]⟩, ⟨1, 1, [((((v₃ : K) * c₁ * c₁ * c₂ * s - (2 : K) * (v₃ : K) * c₁ * c₁ * c₂)) / ((64 : K) * s))]⟩, ⟨1, 1, [((((v₃ : K) * c₁ * s - (2 : K) * (v₃ : K) * c₁)) / ((24 : K) * s))]⟩, ⟨1, 1, [(((-(v₃ : K) * c₁ * c₁ * s + (2 : K) * (v₃ : K) * c₁ * c₁)) / ((64 : K) * s))]⟩⟩⟩ := by
  dsimp (config := { zeta := true, beta := true, iota := true, proj := true }) only [B1StepStgCond]
  try generalize h__d3 : (((99 : K) * c₁ * (s * s * s)) - ((4 : K) * c₂ * s) + ((8 : K) * c₂)) = d__3 at *
  try generalize h__d2 : (((33 : K) * s) - (1 : K)) = d__2 at *
  try generalize h__d4 : (s - (2 : K)) = d__4 at *
  refine ⟨⟨by omega, by omega, by omega, by omega, by omega, by omega,
      by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
      by omega, by omega, by omega, by omega⟩,
     ⟨by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-1 : K) ≠ 0)) hs_nz3) hc1) hv_nz1) (mul_ne_zero ((by norm_num : (16 : K) ≠ 0)) hs))⟩, by b1_jp,
      (by b1_om), by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hv_nz1) hc1) hc1) hs_nz2) (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (96 : K) ≠ 0)) hs) hc2) hc2))⟩, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hs_nz3) hv_nz1) hc1) hc1) hc1) (mul_ne_zero ((by norm_num : (128 : K) ≠ 0)) hs))⟩, by b1_jp,
      (by b1_om), by b1_jp⟩,
     ⟨⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-1 : K) ≠ 0)) hv_nz1) hv_nz1) hc1) hc1) hc1) hc1) hc1) hs_nz3) hs_nz2) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (12288 : K) ≠ 0)) hc2) hc2) hs) hs)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-1 : K) ≠ 0)) hv_nz1) hv_nz1) hc1) hc1) hc1) hc1) hc1) hs_nz3) hs_nz2) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (12288 : K) ≠ 0)) hc2) hc2) hs) hs)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-1 : K) ≠ 0)) hv_nz1) hv_nz1) hc1) hc1) hc1) hc1) hc1) hs_nz3) hs_nz2) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (12288 : K) ≠ 0)) hc2) hc2) hs) hs)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hs_nz3) hv_nz1) hc1) hc1) (mul_ne_zero ((by norm_num : (48 : K) ≠ 0)) hs)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hs_nz3) hv_nz1) hc1) hc1) (mul_ne_zero ((by norm_num : (48 : K) ≠ 0)) hs)), by b1_om, by b1_om, by b1_eq⟩,
      by b1_jp,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-1 : K) ≠ 0)) hv_nz1) hc1) hc1) hc1) hs_nz2) (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (256 : K) ≠ 0)) hs) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩⟩,
     ⟨by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev⟩,
     ⟨by b1_jp, (by b1_om), by b1_jp, by b1_jp,
      by b1_jp, ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (by norm_num : (1 : K) ≠ 0)⟩, by b1_jp,
      by b1_jp, by b1_jp, ⟨by b1_om, by b1_om, by b1_om, by b1_zto, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (5 : K) ≠ 0)) hv_nz1) hc1) hc1) hc1) hs_nz2) (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (768 : K) ≠ 0)) hs) hc2) hc2))⟩, by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hv_nz1) hv_nz1) hv_nz1) hc1) hc1) hc1) hc1) hc1) hc1) hc1) hs_nz3) hs_nz2) hs_nz2) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (393216 : K) ≠ 0)) hc2) hc2) hc2) hs) hs) hs))⟩, by b1_jp,
      (by b1_om), by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_zto, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-7 : K) ≠ 0)) hv_nz1) hv_nz1) hc1) hc1) hc1) hc1) hc1) hs_nz3) hs_nz2) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (12288 : K) ≠ 0)) hc2) hc2) hs) hs))⟩, by b1_jp,
      (by b1_om), by b1_jp⟩,
     ⟨⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-1 : K) ≠ 0)) hv_nz1) hv_nz1) hv_nz1) hc1) hc1) hc1) hc1) hc1) hc1) hc1) hs_nz3) hs_nz2) hs_nz2) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (393216 : K) ≠ 0)) hc2) hc2) hc2) hs) hs) hs)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-1 : K) ≠ 0)) hv_nz1) hv_nz1) hv_nz1) hc1) hc1) hc1) hc1) hc1) hc1) hc1) hs_nz3) hs_nz2) hs_nz2) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (393216 : K) ≠ 0)) hc2) hc2) hc2) hs) hs) hs)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-1 : K) ≠ 0)) hv_nz1) hv_nz1) hv_nz1) hc1) hc1) hc1) hc1) hc1) hc1) hc1) hs_nz3) hs_nz2) hs_nz2) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (393216 : K) ≠ 0)) hc2) hc2) hc2) hs) hs) hs)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (by norm_num : (-1 : K) ≠ 0), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-1 : K) ≠ 0)) hs_nz3) hc1) hc2) hv_nz1) (mul_ne_zero ((by norm_num : (24 : K) ≠ 0)) hs)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (4 : K) ≠ 0)) hs_nz3) hc2) hc2) (mul_ne_zero (hc1) hs_nz2)), by b1_om, by b1_om, by b1_eq⟩,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp⟩⟩

set_option linter.unusedVariables false in
set_option maxHeartbeats 2400000 in
private theorem cHD3_Bm_eq1_R0_cond {K : Type u} [Field K] [CharZero K]
    (v₁ v₂ v₃ : ℤ) {c₁ c₂ s : K}
    (hc1 : c₁ ≠ 0) (hc2 : c₂ ≠ 0) (hs : s ≠ 0)
    (hv1 : v₁ = 2 * v₃ - 1)
    (hv2 : v₂ = v₃ - 1)
    (hv3 : v₃ ≤ -1)
    (hv_nz1 : (v₃ : K) ≠ 0)
    (hs_nz1 : (((33 : K) * s) - (1 : K)) ≠ 0)
    (hs_nz2 : (((99 : K) * c₁ * (s * s * s)) - ((4 : K) * c₂ * s) + ((8 : K) * c₂)) ≠ 0)
    (hs_nz3 : (s - (2 : K)) ≠ 0) :
    B1StepStgCond ⟨.XE (.TL), .XR, .XE (.TL), .XL, .XL, .XE (.TR), .XL, .XL, .XL, .XE (.TE 0), .XL, .XR, .XR, .XL, .XE (.TE 0), .XL⟩ (2 * v₃ - 1) (v₃ - 1) (v₃) (c₁) c₂
      ⟨(-v₁ - 1), 0, (-v₂), (v₁ - v₂)⟩ ⟨(-v₁ - 1), 0, (-v₂), (v₁ - v₂)⟩ ⟨(-v₁ - 1), 0, (-v₂), (v₁ - v₂)⟩
      ⟨⟨5, 1, [(2 : K)]⟩, ⟨5, 1, [(-c₁)]⟩, ⟨5, 0, [(((1 : K)) / (c₂))]⟩, ⟨5, 0, [(((-c₁)) / ((2 : K) * c₂))]⟩⟩
      ⟨⟨5, 1, [(3 : K)]⟩, ⟨5, 1, [(((-(3 : K) * c₁)) / ((2 : K)))]⟩, ⟨5, 0, [(((1 : K)) / (c₂))]⟩, ⟨5, 0, [(((-c₁)) / ((2 : K) * c₂))]⟩⟩
      ⟨⟨5, 1, [(3 : K)]⟩, ⟨3, 1, [(-c₁)]⟩, ⟨5, 0, [(((2 : K)) / (c₂))]⟩, ⟨3, 0, [(((-(2 : K) * c₁)) / ((3 : K) * c₂))]⟩⟩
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
       ⟨2, 0, [c₁, (((-(4 : K) * (v₃ : K) * c₁ * c₁ + (2 : K) * c₁ * c₁)) / ((3 : K)))]⟩,
       ⟨1, 0, [c₂]⟩,
       ⟨1, 0, [(1 : K)]⟩,
       ⟨1, 0, [c₁]⟩,
       ⟨1, 0, [c₂]⟩,
       ⟨2, 0, [(1 : K), ((((2 : K) * (v₃ : K) * c₁)) / ((3 : K)))]⟩,
       ⟨2, 0, [c₁, (((-(4 : K) * (v₃ : K) * c₁ * c₁ + (2 : K) * c₁ * c₁)) / ((3 : K)))]⟩,
       ⟨2, 0, [c₂, (((-(2 : K) * (v₃ : K) * c₁ * c₂ + (2 : K) * c₁ * c₂)) / ((3 : K)))]⟩,
       ⟨2, 0, [(1 : K), (((-(2 : K) * (v₃ : K) * c₁)) / ((3 : K)))]⟩,
       ⟨2, 1, [((((3 : K) * c₁)) / (c₂)), (((-(4 : K) * (v₃ : K) * c₁ * c₁)) / (c₂))]⟩,
       ⟨1, 1, [(3 : K)]⟩,
       ⟨1, 2, [((((9 : K) * c₁)) / ((2 : K) * c₂))]⟩,
       ⟨1, 1, [(((-(4 : K) * c₁ * c₁)) / ((3 : K) * c₂ * c₂))]⟩,
       ⟨2, 0, [(1 : K)]⟩,
       ⟨2, 0, [(((c₁ * c₁)) / ((3 : K) * c₂ * c₂)), (((-(2 : K) * (v₃ : K) * c₁ * c₁ * c₁)) / ((9 : K) * c₂ * c₂))]⟩,
       ⟨2, 0, [(((-c₁ * c₁ * c₁)) / ((3 : K) * c₂ * c₂ * c₂)), ((((2 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁)) / ((9 : K) * c₂ * c₂ * c₂))]⟩,
       ⟨2, 0, [(((-(2 : K) * c₁ * c₁)) / ((3 : K) * c₂ * c₂)), ((((4 : K) * (v₃ : K) * c₁ * c₁ * c₁)) / ((3 : K) * c₂ * c₂))]⟩,
       ⟨2, 0, [(((c₁ * c₁ * c₁)) / ((3 : K) * c₂ * c₂ * c₂)), (((-(2 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁)) / ((9 : K) * c₂ * c₂ * c₂))]⟩,
       ⟨2, 1, [(((-c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂ * c₂)), ((((4 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / ((3 : K) * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨2, 1, [(((-c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂ * c₂)), ((((2 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨2, 1, [(((-c₁ * c₁ * c₁ * c₁)) / ((2 : K) * c₂ * c₂ * c₂ * c₂)), ((((v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / ((3 : K) * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨2, 1, [(((-(5 : K) * c₁ * c₁ * c₁)) / ((2 : K) * c₂ * c₂ * c₂)), ((((17 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁)) / ((3 : K) * c₂ * c₂ * c₂))]⟩,
       ⟨2, 1, [(((-(5 : K) * c₁ * c₁ * c₁)) / ((2 : K) * c₂ * c₂ * c₂)), ((((17 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁)) / ((3 : K) * c₂ * c₂ * c₂))]⟩,
       ⟨2, 0, [(-(1 : K)), ((((2 : K) * (v₃ : K) * c₁)) / ((3 : K)))]⟩,
       ⟨2, 0, [(((-(1 : K))) / ((2 : K))), (((-(v₃ : K) * c₁)) / ((3 : K)))]⟩,
       ⟨2, 0, [(((-(5 : K) * c₂)) / ((2 : K) * c₁)), ((((7 : K) * (v₃ : K) * c₂)) / ((3 : K)))]⟩,
       ⟨2, 0, [(-(1 : K)), (((-(2 : K) * (v₃ : K) * c₁)) / ((3 : K)))]⟩,
       ⟨2, 0, [(-(2 : K)), ((((4 : K) * (v₃ : K) * c₁)) / ((3 : K)))]⟩,
       ⟨2, 0, [(((-(2 : K) * c₁)) / ((5 : K) * c₂)), (((-(28 : K) * (v₃ : K) * c₁ * c₁)) / ((75 : K) * c₂))]⟩,
       ⟨⟨2, 2, [(-(6 : K)), (-(4 : K) * (v₃ : K) * c₁)]⟩, ⟨2, 2, [((6 : K) * c₁), (-(4 : K) * (v₃ : K) * c₁ * c₁)]⟩, ⟨2, 1, [(((-(3 : K))) / (c₂)), (((-(2 : K) * (v₃ : K) * c₁ + (2 : K) * c₁)) / (c₂))]⟩, ⟨2, 1, [((((3 : K) * c₁)) / (c₂)), (((-(2 : K) * (v₃ : K) * c₁ * c₁)) / (c₂))]⟩⟩,
       ⟨⟨2, 0, [(-(1 : K)), ((((2 : K) * (v₃ : K) * c₁)) / ((3 : K)))]⟩, ⟨2, -1, [(((-(3 : K) * c₂)) / ((10 : K))), (((-(2 : K) * (v₃ : K) * c₁ * c₂ - (5 : K) * c₁ * c₂)) / ((25 : K)))]⟩, ⟨2, 1, [(((-(4 : K) * c₁)) / ((3 : K) * c₂ * c₂))]⟩, ⟨2, 0, [(((-(2 : K) * c₁)) / ((5 : K) * c₂)), (((-(28 : K) * (v₃ : K) * c₁ * c₁)) / ((75 : K) * c₂))]⟩⟩,
       ⟨⟨2, 0, [(((-(1 : K))) / ((2 : K))), (((-(v₃ : K) * c₁)) / ((3 : K)))]⟩, ⟨2, 0, [((c₁) / ((6 : K))), ((((v₃ : K) * c₁ * c₁)) / ((9 : K)))]⟩, ⟨2, 0, [(((5 : K)) / ((2 : K) * c₂)), (((-(7 : K) * (v₃ : K) * c₁ - (5 : K) * c₁)) / ((3 : K) * c₂))]⟩, ⟨2, 0, [(((-(5 : K) * c₁)) / ((6 : K) * c₂)), ((((7 : K) * (v₃ : K) * c₁ * c₁)) / ((9 : K) * c₂))]⟩⟩⟩ := by
  dsimp (config := { zeta := true, beta := true, iota := true, proj := true }) only [B1StepStgCond]
  try generalize h__d3 : (((99 : K) * c₁ * (s * s * s)) - ((4 : K) * c₂ * s) + ((8 : K) * c₂)) = d__3 at *
  try generalize h__d2 : (((33 : K) * s) - (1 : K)) = d__2 at *
  try generalize h__d4 : (s - (2 : K)) = d__4 at *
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
private theorem cHD3_Bm_eq1_R1_cond {K : Type u} [Field K] [CharZero K]
    (v₁ v₂ v₃ : ℤ) {c₁ c₂ s : K}
    (hc1 : c₁ ≠ 0) (hc2 : c₂ ≠ 0) (hs : s ≠ 0)
    (hv1 : v₁ = 2 * v₃ - 1)
    (hv2 : v₂ = v₃ - 1)
    (hv3 : v₃ ≤ -1)
    (hv_nz1 : (v₃ : K) ≠ 0)
    (hs_nz1 : (((33 : K) * s) - (1 : K)) ≠ 0)
    (hs_nz2 : (((99 : K) * c₁ * (s * s * s)) - ((4 : K) * c₂ * s) + ((8 : K) * c₂)) ≠ 0)
    (hs_nz3 : (s - (2 : K)) ≠ 0) :
    B1StepStgCond ⟨.XE (.TL), .XR, .XE (.TL), .XL, .XL, .XE (.TR), .XL, .XL, .XL, .XE (.TE 0), .XL, .XR, .XR, .XE (.TE 0), .XE (.TE 0), .XE (.TE 0)⟩ (2 * v₃ - 1) (v₃ - 1) (v₃) (c₁) c₂
      ⟨(-v₁ - 1), 0, (-v₂), (v₁ - v₂)⟩ ⟨(-v₁ - 1), 0, (-v₂), (v₁ - v₂)⟩ ⟨(-v₃), (v₁ - v₃ + 1), (-v₂), (v₁ - v₂)⟩
      ⟨⟨5, 1, [(1 : K)]⟩, ⟨5, 1, [(((-c₁)) / ((3 : K)))]⟩, ⟨5, 0, [(((2 : K)) / (c₂))]⟩, ⟨5, 0, [(((-(2 : K) * c₁)) / ((3 : K) * c₂))]⟩⟩
      ⟨⟨5, 1, [(1 : K)]⟩, ⟨5, 1, [(((-c₁)) / ((4 : K)))]⟩, ⟨5, 0, [(((3 : K)) / (c₂))]⟩, ⟨5, 0, [(((-(3 : K) * c₁)) / ((4 : K) * c₂))]⟩⟩
      ⟨⟨2, 0, [(((-(1 : K))) / ((2 : K))), (((-(v₃ : K) * c₁)) / ((3 : K)))]⟩, ⟨2, 0, [((c₁) / ((6 : K))), ((((v₃ : K) * c₁ * c₁)) / ((9 : K)))]⟩, ⟨2, 0, [(((5 : K)) / ((2 : K) * c₂)), (((-(7 : K) * (v₃ : K) * c₁ - (5 : K) * c₁)) / ((3 : K) * c₂))]⟩, ⟨2, 0, [(((-(5 : K) * c₁)) / ((6 : K) * c₂)), ((((7 : K) * (v₃ : K) * c₁ * c₁)) / ((9 : K) * c₂))]⟩⟩
      ⟨(-2 * v₁ + v₃ - 2), (-v₁ + v₃ - 1), (-v₂), (v₁ - v₂)⟩ ⟨(-v₃), (v₁ + v₂ - v₃ + 2), (-2 * v₂ - 1), (v₁ - v₂)⟩ ⟨(-v₃), (v₁ - v₃ + 1), (-v₂), (v₁ - v₂)⟩
      ⟨⟨2, 1, [(((-(2 : K) * c₁)) / ((3 : K) * c₂))]⟩,
       ⟨2, 1, [(((-(3 : K) * c₁)) / ((4 : K) * c₂))]⟩,
       ⟨2, 0, [((((5 : K) * c₁)) / ((12 : K) * c₂)), (((-(v₃ : K) * c₁ * c₁)) / ((9 : K) * c₂))]⟩,
       ⟨2, 2, [(1 : K)]⟩,
       ⟨2, 0, [(((-(1 : K))) / (c₂)), (((-(4 : K) * (v₃ : K) * c₁ + (3 : K) * c₁)) / ((6 : K) * c₂))]⟩,
       ⟨2, 1, [(((-(5 : K) * c₁)) / ((2 : K) * c₂ * c₂)), ((((7 : K) * (v₃ : K) * c₁ * c₁)) / ((3 : K) * c₂ * c₂))]⟩,
       ⟨2, 0, [(((-(5 : K) * c₁)) / ((3 : K) * c₂ * c₂)), ((((28 : K) * (v₃ : K) * c₁ * c₁ + (35 : K) * c₁ * c₁)) / ((18 : K) * c₂ * c₂))]⟩,
       ⟨2, 0, [((((5 : K) * c₁ * c₁)) / ((8 : K) * c₂ * c₂)), (((-(7 : K) * (v₃ : K) * c₁ * c₁ * c₁)) / ((12 : K) * c₂ * c₂))]⟩,
       ⟨2, 2, [((c₁) / ((3 : K) * c₂)), ((((2 : K) * (v₃ : K) * c₁ * c₁)) / ((9 : K) * c₂))]⟩,
       ⟨2, 0, [((((5 : K) * c₁ * c₁ * c₁)) / ((24 : K) * c₂ * c₂ * c₂)), (((-(v₃ : K) * c₁ * c₁ * c₁ * c₁)) / ((18 : K) * c₂ * c₂ * c₂))]⟩,
       ⟨2, 2, [(((-(5 : K) * c₁ * c₁ * c₁)) / ((24 : K) * c₂ * c₂)), ((((7 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁)) / ((36 : K) * c₂ * c₂))]⟩,
       ⟨2, 2, [(((-c₁ * c₁)) / ((8 : K) * c₂)), (((-(v₃ : K) * c₁ * c₁ * c₁)) / ((12 : K) * c₂))]⟩,
       ⟨2, 1, [(((c₁ * c₁)) / ((12 : K) * c₂)), ((((4 : K) * (v₃ : K) * c₁ * c₁ * c₁ + (3 : K) * c₁ * c₁ * c₁)) / ((72 : K) * c₂))]⟩,
       ⟨2, 2, [((((5 : K) * c₁ * c₁ * c₁)) / ((24 : K) * c₂ * c₂ * c₂)), (((-(v₃ : K) * c₁ * c₁ * c₁ * c₁)) / ((18 : K) * c₂ * c₂ * c₂))]⟩,
       ⟨2, 2, [(((-c₁)) / ((3 : K)))]⟩,
       ⟨2, 0, [((c₁) / ((3 : K) * c₂)), ((((2 : K) * (v₃ : K) * c₁ * c₁)) / ((9 : K) * c₂))]⟩,
       ⟨2, -1, [(((-(2 : K) * c₂ * c₂)) / ((5 : K) * c₁)), (((-(28 : K) * (v₃ : K) * c₂ * c₂ - (15 : K) * c₂ * c₂)) / ((75 : K)))]⟩,
       ⟨2, 0, [(((-(3 : K) * c₁)) / ((8 : K)))]⟩,
       ⟨2, 0, [(1 : K), (((-c₁)) / ((2 : K)))]⟩,
       ⟨2, 0, [(1 : K), ((c₁) / ((2 : K)))]⟩,
       ⟨2, 0, [(1 : K), (((-(7 : K) * c₁)) / ((6 : K)))]⟩,
       ⟨2, 0, [c₁, (((-(2 : K) * (v₃ : K) * c₁ * c₁ + c₁ * c₁)) / ((2 : K)))]⟩,
       ⟨2, 0, [c₂, (((-(v₃ : K) * c₁ * c₂ + c₁ * c₂)) / ((2 : K)))]⟩,
       ⟨1, 0, [(1 : K)]⟩,
       ⟨1, 0, [c₁]⟩,
       ⟨1, 0, [c₂]⟩,
       ⟨2, 0, [(1 : K), ((((v₃ : K) * c₁)) / ((2 : K)))]⟩,
       ⟨2, 0, [c₁, (((-(14 : K) * (v₃ : K) * c₁ * c₁ + (7 : K) * c₁ * c₁)) / ((6 : K)))]⟩,
       ⟨2, 0, [c₂, (((-(7 : K) * (v₃ : K) * c₁ * c₂ + (7 : K) * c₁ * c₂)) / ((6 : K)))]⟩,
       ⟨2, 0, [(1 : K), (((-(7 : K) * (v₃ : K) * c₁)) / ((6 : K)))]⟩,
       ⟨2, 0, [(((-c₁)) / (c₂)), ((((v₃ : K) * c₁ * c₁)) / ((3 : K) * c₂))]⟩,
       ⟨2, 0, [(-(1 : K)), (((-(v₃ : K) * c₁)) / ((6 : K)))]⟩,
       ⟨2, 0, [((c₁) / ((3 : K) * c₂)), ((((5 : K) * (v₃ : K) * c₁ * c₁)) / ((18 : K) * c₂))]⟩,
       ⟨1, 1, [(((-(5 : K) * c₁ * c₁)) / ((2 : K) * c₂ * c₂))]⟩,
       ⟨2, 0, [(1 : K)]⟩,
       ⟨2, 0, [((((5 : K) * c₁ * c₁)) / ((8 : K) * c₂ * c₂)), (((-(21 : K) * (v₃ : K) * c₁ * c₁ * c₁)) / ((16 : K) * c₂ * c₂))]⟩,
       ⟨2, 0, [(((-(25 : K) * c₁ * c₁ * c₁)) / ((24 : K) * c₂ * c₂ * c₂)), ((((455 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁)) / ((144 : K) * c₂ * c₂ * c₂))]⟩,
       ⟨2, 0, [(((-(25 : K) * c₁ * c₁)) / ((24 : K) * c₂ * c₂)), ((((175 : K) * (v₃ : K) * c₁ * c₁ * c₁)) / ((36 : K) * c₂ * c₂))]⟩,
       ⟨2, 0, [((((25 : K) * c₁ * c₁ * c₁)) / ((24 : K) * c₂ * c₂ * c₂)), (((-(455 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁)) / ((144 : K) * c₂ * c₂ * c₂))]⟩,
       ⟨2, 0, [((((25 : K) * c₁ * c₁ * c₁ * c₁)) / ((24 : K) * c₂ * c₂ * c₂ * c₂)), (((-(215 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / ((72 : K) * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨2, 0, [((((25 : K) * c₁ * c₁ * c₁ * c₁)) / ((24 : K) * c₂ * c₂ * c₂ * c₂)), (((-(505 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / ((144 : K) * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨2, 0, [((((25 : K) * c₁ * c₁ * c₁ * c₁)) / ((36 : K) * c₂ * c₂ * c₂ * c₂)), (((-(305 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / ((216 : K) * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨2, 0, [((((5 : K) * c₁ * c₁ * c₁)) / ((4 : K) * c₂ * c₂ * c₂)), (((-(359 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁)) / ((72 : K) * c₂ * c₂ * c₂))]⟩,
       ⟨2, 0, [((((35 : K) * c₁ * c₁ * c₁)) / ((24 : K) * c₂ * c₂ * c₂)), (((-(247 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁)) / ((48 : K) * c₂ * c₂ * c₂))]⟩,
       ⟨2, 0, [(-(1 : K)), ((((v₃ : K) * c₁)) / ((2 : K)))]⟩,
       ⟨2, 0, [(((-(2 : K))) / ((3 : K))), (((-(5 : K) * (v₃ : K) * c₁)) / ((9 : K)))]⟩,
       ⟨2, 0, [(((-(7 : K) * c₂)) / ((5 : K) * c₁)), ((((139 : K) * (v₃ : K) * c₂)) / ((150 : K)))]⟩,
       ⟨2, 0, [(-(1 : K)), (((-(v₃ : K) * c₁)) / ((2 : K)))]⟩,
       ⟨2, 0, [(((-(3 : K))) / ((2 : K))), ((((5 : K) * (v₃ : K) * c₁)) / ((4 : K)))]⟩,
       ⟨2, 0, [(((-(5 : K) * c₁)) / ((7 : K) * c₂)), (((-(139 : K) * (v₃ : K) * c₁ * c₁)) / ((294 : K) * c₂))]⟩,
       ⟨⟨2, 2, [(-(1 : K)), (((-(v₃ : K) * c₁)) / ((2 : K)))]⟩, ⟨1, 2, [((c₁) / ((2 : K)))]⟩, ⟨1, 0, [(((1 : K)) / (c₂))]⟩, ⟨2, 0, [(((-c₁)) / ((2 : K) * c₂)), ((((v₃ : K) * c₁ * c₁)) / ((12 : K) * c₂))]⟩⟩,
       ⟨⟨2, 0, [(-(1 : K)), ((((v₃ : K) * c₁)) / ((2 : K)))]⟩, ⟨2, -1, [(((-(2 : K) * c₂)) / ((7 : K))), (((-(46 : K) * (v₃ : K) * c₁ * c₂ - (21 : K) * c₁ * c₂)) / ((147 : K)))]⟩, ⟨2, 1, [(((-(5 : K) * c₁)) / ((2 : K) * c₂ * c₂)), ((((7 : K) * (v₃ : K) * c₁ * c₁)) / ((3 : K) * c₂ * c₂))]⟩, ⟨2, 0, [(((-(5 : K) * c₁)) / ((7 : K) * c₂)), (((-(139 : K) * (v₃ : K) * c₁ * c₁)) / ((294 : K) * c₂))]⟩⟩,
       ⟨⟨1, 0, [(((-(2 : K))) / ((3 : K)))]⟩, ⟨1, 0, [((c₁) / ((4 : K)))]⟩, ⟨1, 0, [(((7 : K)) / ((3 : K) * c₂))]⟩, ⟨1, 0, [(((-(7 : K) * c₁)) / ((8 : K) * c₂))]⟩⟩⟩ := by
  dsimp (config := { zeta := true, beta := true, iota := true, proj := true }) only [B1StepStgCond]
  try generalize h__d3 : (((99 : K) * c₁ * (s * s * s)) - ((4 : K) * c₂ * s) + ((8 : K) * c₂)) = d__3 at *
  try generalize h__d2 : (((33 : K) * s) - (1 : K)) = d__2 at *
  try generalize h__d4 : (s - (2 : K)) = d__4 at *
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
private theorem cHD3_Bm_eq1_R2_cond {K : Type u} [Field K] [CharZero K]
    (v₁ v₂ v₃ : ℤ) {c₁ c₂ s : K}
    (hc1 : c₁ ≠ 0) (hc2 : c₂ ≠ 0) (hs : s ≠ 0)
    (hv1 : v₁ = 2 * v₃ - 1)
    (hv2 : v₂ = v₃ - 1)
    (hv3 : v₃ ≤ -1)
    (hv_nz1 : (v₃ : K) ≠ 0)
    (hs_nz1 : (((33 : K) * s) - (1 : K)) ≠ 0)
    (hs_nz2 : (((99 : K) * c₁ * (s * s * s)) - ((4 : K) * c₂ * s) + ((8 : K) * c₂)) ≠ 0)
    (hs_nz3 : (s - (2 : K)) ≠ 0) :
    B1StepStgCond ⟨.XE (.TL), .XR, .XE (.TL), .XL, .XL, .XE (.TR), .XL, .XL, .XL, .XL, .XL, .XR, .XR, .XE (.TE 0), .XE (.TE 0), .XE (.TE 1)⟩ (2 * v₃ - 1) (v₃ - 1) (v₃) (c₁) c₂
      ⟨(-v₁ - 1), 0, (-v₂), (v₁ - v₂)⟩ ⟨(-v₃), (v₁ + v₂ - v₃ + 2), (-2 * v₂ - 1), (v₁ - v₂)⟩ ⟨(-v₃), (v₁ + v₂ - v₃ + 2), (-2 * v₂ - 1), (v₁ - v₂)⟩
      ⟨⟨5, 1, [s]⟩, ⟨5, 1, [(((-c₁ * s)) / ((2 : K)))]⟩, ⟨5, 0, [(((1 : K)) / (c₂))]⟩, ⟨5, 0, [(((-c₁)) / ((2 : K) * c₂))]⟩⟩
      ⟨⟨2, 0, [(-(1 : K)), ((((v₃ : K) * c₁)) / ((2 : K)))]⟩, ⟨2, -1, [(((-(2 : K) * c₂)) / ((7 : K))), (((-(46 : K) * (v₃ : K) * c₁ * c₂ - (21 : K) * c₁ * c₂)) / ((147 : K)))]⟩, ⟨2, 1, [(((-(5 : K) * c₁)) / ((2 : K) * c₂ * c₂)), ((((7 : K) * (v₃ : K) * c₁ * c₁)) / ((3 : K) * c₂ * c₂))]⟩, ⟨2, 0, [(((-(5 : K) * c₁)) / ((7 : K) * c₂)), (((-(139 : K) * (v₃ : K) * c₁ * c₁)) / ((294 : K) * c₂))]⟩⟩
      ⟨⟨2, 0, [(-(1 : K)), ((((2 : K) * (v₃ : K) * c₁)) / ((3 : K)))]⟩, ⟨2, -1, [(((-(3 : K) * c₂)) / ((10 : K))), (((-(2 : K) * (v₃ : K) * c₁ * c₂ - (5 : K) * c₁ * c₂)) / ((25 : K)))]⟩, ⟨2, 1, [(((-(4 : K) * c₁)) / ((3 : K) * c₂ * c₂))]⟩, ⟨2, 0, [(((-(2 : K) * c₁)) / ((5 : K) * c₂)), (((-(28 : K) * (v₃ : K) * c₁ * c₁)) / ((75 : K) * c₂))]⟩⟩
      ⟨(-v₁ - 1), 0, (-v₂), (v₁ - v₂)⟩ ⟨(-v₃), (v₁ + v₂ - v₃ + 2), (-3 * v₂ - 2), (v₁ - 2 * v₂ - 1)⟩ ⟨(-v₃), (v₁ + v₂ - v₃ + 2), (-v₂), (v₁ + 1)⟩
      ⟨⟨2, 1, [(((-c₁ * s)) / ((2 : K) * c₂))]⟩,
       ⟨2, 0, [((((5 : K) * c₁)) / ((7 : K) * c₂)), ((((17 : K) * (v₃ : K) * c₁ * c₁)) / ((147 : K) * c₂))]⟩,
       ⟨2, 0, [((((2 : K) * c₁)) / ((5 : K) * c₂)), ((((8 : K) * (v₃ : K) * c₁ * c₁)) / ((75 : K) * c₂))]⟩,
       ⟨2, 1, [(-s), ((((v₃ : K) * c₁ * s)) / ((2 : K)))]⟩,
       ⟨2, 0, [(((-(1 : K))) / (c₂)), ((((8 : K) * (v₃ : K) * c₁ + (9 : K) * c₁ * s)) / ((12 : K) * c₂))]⟩,
       ⟨2, 2, [(((c₁ * c₁ * s)) / (c₂ * c₂ * c₂))]⟩,
       ⟨2, 1, [((((2 : K) * c₁ * c₁)) / ((3 : K) * c₂ * c₂ * c₂)), (((-c₁ * c₁ * c₁ * s)) / ((2 : K) * c₂ * c₂ * c₂))]⟩,
       ⟨2, 0, [((((2 : K) * c₁ * c₁)) / ((7 : K) * c₂ * c₂)), ((((67 : K) * (v₃ : K) * c₁ * c₁ * c₁)) / ((147 : K) * c₂ * c₂))]⟩,
       ⟨2, 1, [(((-c₁ * s)) / ((2 : K) * c₂)), ((((7 : K) * (v₃ : K) * c₁ * c₁ * s)) / ((12 : K) * c₂))]⟩,
       ⟨2, 0, [(((c₁ * c₁ * c₁)) / ((7 : K) * c₂ * c₂ * c₂)), ((((13 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁)) / ((98 : K) * c₂ * c₂ * c₂))]⟩,
       ⟨2, 1, [(((c₁ * c₁ * c₁ * s)) / ((7 : K) * c₂ * c₂)), ((((23 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s)) / ((147 : K) * c₂ * c₂))]⟩,
       ⟨2, 0, [(((-(3 : K) * c₁ * s)) / ((14 : K))), (((-(9 : K) * (v₃ : K) * c₁ * c₁ * s - (14 : K) * c₁ * c₁ * s)) / ((98 : K)))]⟩,
       ⟨2, -1, [((c₁) / ((7 : K))), ((((12 : K) * (v₃ : K) * c₁ * c₁ + (21 : K) * c₁ * c₁ * s + (14 : K) * c₁ * c₁)) / ((196 : K)))]⟩,
       ⟨2, 1, [(((-c₁ * c₁ * c₁ * s)) / ((7 : K) * c₂ * c₂ * c₂)), (((-(3 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s)) / ((49 : K) * c₂ * c₂ * c₂))]⟩,
       ⟨2, 1, [(((c₁ * s)) / ((2 : K))), (((-(v₃ : K) * c₁ * c₁ * s)) / ((4 : K)))]⟩,
       ⟨2, 0, [((c₁) / ((2 : K) * c₂)), (((-(v₃ : K) * c₁ * c₁)) / ((3 : K) * c₂))]⟩,
       ⟨2, -2, [(((c₂ * c₂ * c₂)) / (s * c₁ * c₁)), ((((3 : K) * c₂ * c₂ * c₂ * s + (2 : K) * c₂ * c₂ * c₂)) / ((4 : K) * c₁ * s))]⟩,
       ⟨2, -1, [((((3 : K) * c₂)) / ((7 : K))), ((((67 : K) * (v₃ : K) * c₁ * c₂ + (28 : K) * c₁ * c₂)) / ((98 : K)))]⟩,
       ⟨2, 0, [(1 : K), (((-(3 : K) * c₁ * s)) / ((4 : K)))]⟩,
       ⟨2, 0, [(1 : K), ((((3 : K) * c₁ * s + (2 : K) * c₁)) / ((4 : K)))]⟩,
       ⟨2, 0, [(1 : K), (((-(9 : K) * c₁ * s + (8 : K) * c₁)) / ((12 : K)))]⟩,
       ⟨2, 0, [c₁, (((-(6 : K) * (v₃ : K) * c₁ * c₁ * s + (3 : K) * c₁ * c₁ * s)) / ((4 : K)))]⟩,
       ⟨2, 0, [c₂, (((-(3 : K) * (v₃ : K) * c₁ * c₂ * s + (3 : K) * c₁ * c₂ * s)) / ((4 : K)))]⟩,
       ⟨1, 0, [(1 : K)]⟩,
       ⟨1, 0, [c₁]⟩,
       ⟨1, 0, [c₂]⟩,
       ⟨2, 0, [(1 : K), ((((3 : K) * (v₃ : K) * c₁ * s + (2 : K) * (v₃ : K) * c₁)) / ((4 : K)))]⟩,
       ⟨1, 0, [c₁]⟩,
       ⟨2, 0, [c₂, (((-(9 : K) * (v₃ : K) * c₁ * c₂ * s + (8 : K) * (v₃ : K) * c₁ * c₂ + (9 : K) * c₁ * c₂ * s - (8 : K) * c₁ * c₂)) / ((12 : K)))]⟩,
       ⟨2, 0, [(1 : K), (((-(9 : K) * (v₃ : K) * c₁ * s + (8 : K) * (v₃ : K) * c₁)) / ((12 : K)))]⟩,
       ⟨2, 0, [(((-c₁)) / (c₂)), ((((9 : K) * (v₃ : K) * c₁ * c₁ * s + (4 : K) * (v₃ : K) * c₁ * c₁)) / ((6 : K) * c₂))]⟩,
       ⟨2, 0, [(-(1 : K)), ((((9 : K) * (v₃ : K) * c₁ * s + (8 : K) * (v₃ : K) * c₁)) / ((12 : K)))]⟩,
       ⟨2, 0, [((c₁) / ((2 : K) * c₂)), (((-(9 : K) * (v₃ : K) * c₁ * c₁ * s - (16 : K) * (v₃ : K) * c₁ * c₁)) / ((24 : K) * c₂))]⟩,
       ⟨1, 2, [(((c₁ * c₁ * c₁ * s)) / (c₂ * c₂ * c₂))]⟩,
       ⟨2, 0, [(1 : K)]⟩,
       ⟨2, 0, [((((2 : K) * c₁ * c₁)) / ((7 : K) * c₂ * c₂)), (((-(63 : K) * (v₃ : K) * c₁ * c₁ * c₁ * s + (190 : K) * (v₃ : K) * c₁ * c₁ * c₁)) / ((294 : K) * c₂ * c₂))]⟩,
       ⟨2, 1, [((((4 : K) * c₁ * c₁ * c₁ * c₁)) / ((21 : K) * c₂ * c₂ * c₂ * c₂)), (((-(63 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s + (190 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (56 : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / ((441 : K) * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨2, 0, [((((2 : K) * c₁ * c₁)) / ((7 : K) * c₂ * c₂)), ((((67 : K) * (v₃ : K) * c₁ * c₁ * c₁)) / ((147 : K) * c₂ * c₂))]⟩,
       ⟨2, 1, [(((-(4 : K) * c₁ * c₁ * c₁ * c₁)) / ((21 : K) * c₂ * c₂ * c₂ * c₂)), ((((63 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s - (190 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (56 : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / ((441 : K) * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨2, 1, [(((-(4 : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / ((21 : K) * c₂ * c₂ * c₂ * c₂ * c₂)), ((((126 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s - (176 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (56 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / ((441 : K) * c₂ * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨2, 1, [(((-(4 : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / ((21 : K) * c₂ * c₂ * c₂ * c₂ * c₂)), ((((189 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s - (134 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (56 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / ((441 : K) * c₂ * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨2, 1, [(((-(4 : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / ((21 : K) * c₂ * c₂ * c₂ * c₂ * c₂)), ((((63 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s - (127 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (56 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / ((441 : K) * c₂ * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨2, 0, [(((-c₁ * c₁ * c₁)) / ((7 : K) * c₂ * c₂ * c₂)), ((((63 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s - (106 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁)) / ((588 : K) * c₂ * c₂ * c₂))]⟩,
       ⟨1, 1, [((((v₃ : K) * c₁ * c₁ * c₁ * c₁)) / ((42 : K) * c₂ * c₂ * c₂))]⟩,
       ⟨2, 0, [(-(1 : K)), ((((3 : K) * (v₃ : K) * c₁ * s + (2 : K) * (v₃ : K) * c₁)) / ((4 : K)))]⟩,
       ⟨2, 0, [(-(1 : K)), (((-(9 : K) * (v₃ : K) * c₁ * s + (7 : K) * (v₃ : K) * c₁)) / ((12 : K)))]⟩,
       ⟨1, 0, [((((v₃ : K) * c₂ * c₂)) / ((8 : K) * c₁))]⟩,
       ⟨2, 0, [(-(1 : K)), (((-(3 : K) * (v₃ : K) * c₁ * s - (2 : K) * (v₃ : K) * c₁)) / ((4 : K)))]⟩,
       ⟨2, 0, [(-(1 : K)), ((((9 : K) * (v₃ : K) * c₁ * s - (7 : K) * (v₃ : K) * c₁)) / ((12 : K)))]⟩,
       ⟨1, 0, [((((8 : K) * c₁)) / ((v₃ : K) * c₂ * c₂))]⟩,
       ⟨⟨2, 1, [s, ((((3 : K) * (v₃ : K) * c₁ * s * s)) / ((4 : K)))]⟩, ⟨1, 1, [(((-c₁ * s)) / ((2 : K)))]⟩, ⟨1, 0, [(((1 : K)) / (c₂))]⟩, ⟨2, 0, [(((-c₁)) / ((2 : K) * c₂)), ((((9 : K) * (v₃ : K) * c₁ * c₁ * s + (v₃ : K) * c₁ * c₁)) / ((24 : K) * c₂))]⟩⟩,
       ⟨⟨1, 0, [(-(1 : K))]⟩, ⟨1, -2, [(((-(8 : K) * c₂)) / (c₁ * s * (v₃ : K)))]⟩, ⟨1, 2, [(((c₁ * c₁ * s)) / (c₂ * c₂ * c₂))]⟩, ⟨1, 0, [((((8 : K) * c₁)) / ((v₃ : K) * c₂ * c₂))]⟩⟩,
       ⟨⟨1, 0, [(-(1 : K))]⟩, ⟨1, -1, [(((-(3 : K) * c₂)) / ((7 : K)))]⟩, ⟨1, 1, [((((v₃ : K) * c₁)) / ((12 : K) * c₂))]⟩, ⟨1, 0, [((((v₃ : K) * c₁)) / ((28 : K)))]⟩⟩⟩ := by
  dsimp (config := { zeta := true, beta := true, iota := true, proj := true }) only [B1StepStgCond]
  try generalize h__d3 : (((99 : K) * c₁ * (s * s * s)) - ((4 : K) * c₂ * s) + ((8 : K) * c₂)) = d__3 at *
  try generalize h__d2 : (((33 : K) * s) - (1 : K)) = d__2 at *
  try generalize h__d4 : (s - (2 : K)) = d__4 at *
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
      ⟨by b1_om, by b1_om, by b1_om, by b1_zto, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hv_nz1) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (42 : K) ≠ 0)) hc2) hc2) hc2))⟩, by b1_jp⟩,
     ⟨⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (4 : K) ≠ 0)) hc1) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (21 : K) ≠ 0)) hc2) hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (4 : K) ≠ 0)) hc1) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (21 : K) ≠ 0)) hc2) hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (4 : K) ≠ 0)) hc1) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (21 : K) ≠ 0)) hc2) hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (by norm_num : (-1 : K) ≠ 0), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (by norm_num : (-1 : K) ≠ 0), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (hv_nz1) hc2) hc2) (mul_ne_zero ((by norm_num : (8 : K) ≠ 0)) hc1)), by b1_om, by b1_om, by b1_eq⟩,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp⟩⟩

set_option linter.unusedVariables false in
set_option maxHeartbeats 2400000 in
private theorem cHD3_Bm_eq1_R3_cond {K : Type u} [Field K] [CharZero K]
    (v₁ v₂ v₃ : ℤ) {c₁ c₂ s : K}
    (hc1 : c₁ ≠ 0) (hc2 : c₂ ≠ 0) (hs : s ≠ 0)
    (hv1 : v₁ = 2 * v₃ - 1)
    (hv2 : v₂ = v₃ - 1)
    (hv3 : v₃ ≤ -1)
    (hv_nz1 : (v₃ : K) ≠ 0)
    (hs_nz1 : (((33 : K) * s) - (1 : K)) ≠ 0)
    (hs_nz2 : (((99 : K) * c₁ * (s * s * s)) - ((4 : K) * c₂ * s) + ((8 : K) * c₂)) ≠ 0)
    (hs_nz3 : (s - (2 : K)) ≠ 0) :
    B1StepStgCond ⟨.XE (.TL), .XR, .XE (.TL), .XL, .XL, .XE (.TR), .XL, .XL, .XL, .XE (.TE 1), .XL, .XR, .XR, .XL, .XE (.TL), .XL⟩ (2 * v₃ - 1) (v₃ - 1) (v₃) (c₁) c₂
      ⟨(-v₁ - 1), 0, (-v₂), (v₁ - v₂)⟩ ⟨(-2 * v₁ + v₃ - 2), (-v₁ + v₃ - 1), (-v₂), (v₁ - v₂)⟩ ⟨(-2 * v₁ + v₃ - 2), (-v₁ + v₃ - 1), (-v₁ - v₂ + v₃ - 1), (-v₂ + v₃ - 1)⟩
      ⟨⟨2, 1, [s, ((((3 : K) * (v₃ : K) * c₁ * s * s)) / ((4 : K)))]⟩, ⟨1, 1, [(((-c₁ * s)) / ((2 : K)))]⟩, ⟨1, 0, [(((1 : K)) / (c₂))]⟩, ⟨2, 0, [(((-c₁)) / ((2 : K) * c₂)), ((((9 : K) * (v₃ : K) * c₁ * c₁ * s + (v₃ : K) * c₁ * c₁)) / ((24 : K) * c₂))]⟩⟩
      ⟨⟨2, 2, [(-(1 : K)), (((-(v₃ : K) * c₁)) / ((2 : K)))]⟩, ⟨1, 2, [((c₁) / ((2 : K)))]⟩, ⟨1, 0, [(((1 : K)) / (c₂))]⟩, ⟨2, 0, [(((-c₁)) / ((2 : K) * c₂)), ((((v₃ : K) * c₁ * c₁)) / ((12 : K) * c₂))]⟩⟩
      ⟨⟨2, 2, [(-(6 : K)), (-(4 : K) * (v₃ : K) * c₁)]⟩, ⟨2, 2, [((6 : K) * c₁), (-(4 : K) * (v₃ : K) * c₁ * c₁)]⟩, ⟨2, 1, [(((-(3 : K))) / (c₂)), (((-(2 : K) * (v₃ : K) * c₁ + (2 : K) * c₁)) / (c₂))]⟩, ⟨2, 1, [((((3 : K) * c₁)) / (c₂)), (((-(2 : K) * (v₃ : K) * c₁ * c₁)) / (c₂))]⟩⟩
      ⟨(-3 * v₁ + 2 * v₃ - 3), (-2 * v₁ + 2 * v₃ - 2), (-2 * v₁ - v₂ + 2 * v₃ - 2), (-v₁ - v₂ + 2 * v₃ - 2)⟩ ⟨(-v₃), (v₁ + v₂ - v₃ + 2), (-v₁ - 2 * v₂ + v₃ - 2), (-v₂ + v₃ - 1)⟩ ⟨(-v₃), (v₁ - v₃ + 1), (-v₂), (v₁ - v₂)⟩
      ⟨⟨2, 1, [(((-c₁ * s)) / ((2 : K) * c₂)), ((((v₃ : K) * c₁ * c₁ * s)) / ((24 : K) * c₂))]⟩,
       ⟨2, 2, [((c₁) / ((2 : K) * c₂)), ((((v₃ : K) * c₁ * c₁)) / ((6 : K) * c₂))]⟩,
       ⟨1, 3, [(((-(18 : K) * c₁)) / (c₂))]⟩,
       ⟨1, 3, [(-s)]⟩,
       ⟨1, 2, [(((-(6 : K))) / (c₂))]⟩,
       ⟨1, 2, [((((3 : K) * c₁ * s)) / (c₂ * c₂))]⟩,
       ⟨2, 1, [((((3 : K) * c₁)) / ((2 : K) * c₂ * c₂)), (((-(9 : K) * (v₃ : K) * c₁ * c₁ * s + (7 : K) * (v₃ : K) * c₁ * c₁ - (12 : K) * c₁ * c₁ * s - (8 : K) * c₁ * c₁)) / ((8 : K) * c₂ * c₂))]⟩,
       ⟨2, 1, [(((-(3 : K) * c₁ * c₁)) / ((2 : K) * c₂ * c₂)), ((((5 : K) * (v₃ : K) * c₁ * c₁ * c₁)) / ((4 : K) * c₂ * c₂))]⟩,
       ⟨2, 5, [(((-(3 : K) * c₁ * s)) / (c₂)), (((-(13 : K) * (v₃ : K) * c₁ * c₁ * s)) / ((4 : K) * c₂))]⟩,
       ⟨1, 3, [(((-(9 : K) * c₁ * c₁ * c₁)) / ((2 : K) * c₂ * c₂ * c₂))]⟩,
       ⟨1, 4, [(((-(3 : K) * c₁ * c₁ * c₁ * s)) / ((4 : K) * c₂ * c₂))]⟩,
       ⟨2, 5, [((((3 : K) * c₁ * c₁ * s)) / (c₂)), ((((9 : K) * (v₃ : K) * c₁ * c₁ * c₁ * s * s - (4 : K) * (v₃ : K) * c₁ * c₁ * c₁ * s)) / ((4 : K) * c₂))]⟩,
       ⟨1, 4, [(((-(3 : K) * c₁ * c₁)) / ((2 : K) * c₂))]⟩,
       ⟨1, 6, [((((9 : K) * c₁ * c₁ * c₁ * s)) / ((2 : K) * c₂ * c₂ * c₂))]⟩,
       ⟨1, 3, [(((c₁ * s)) / ((2 : K)))]⟩,
       ⟨1, 2, [((((3 : K) * c₁)) / (c₂))]⟩,
       ⟨1, -2, [(((c₂ * c₂)) / ((3 : K) * c₁ * s))]⟩,
       ⟨2, 0, [(-c₁), (((-(9 : K) * (v₃ : K) * c₁ * c₁ * s + (17 : K) * (v₃ : K) * c₁ * c₁)) / ((12 : K)))]⟩,
       ⟨1, 0, [(1 : K)]⟩,
       ⟨1, 0, [(1 : K)]⟩,
       ⟨2, 0, [(1 : K), (((-(3 : K) * c₁ * s - (2 : K) * c₁)) / ((3 : K)))]⟩,
       ⟨1, 0, [c₁]⟩,
       ⟨1, 0, [c₂]⟩,
       ⟨1, 0, [(1 : K)]⟩,
       ⟨1, 0, [c₁]⟩,
       ⟨1, 0, [c₂]⟩,
       ⟨1, 0, [(1 : K)]⟩,
       ⟨2, 0, [c₁, (((-(6 : K) * (v₃ : K) * c₁ * c₁ * s - (4 : K) * (v₃ : K) * c₁ * c₁ + (3 : K) * c₁ * c₁ * s + (2 : K) * c₁ * c₁)) / ((3 : K)))]⟩,
       ⟨1, 0, [c₂]⟩,
       ⟨1, 0, [(1 : K)]⟩,
       ⟨1, 2, [(((-(6 : K) * c₁)) / (c₂))]⟩,
       ⟨1, 2, [(-(6 : K))]⟩,
       ⟨1, 4, [((((18 : K) * c₁)) / (c₂))]⟩,
       ⟨1, 2, [((((3 : K) * c₁ * c₁ * s)) / (c₂ * c₂))]⟩,
       ⟨1, 0, [(1 : K)]⟩,
       ⟨1, 1, [(((-(3 : K) * c₁ * c₁)) / ((2 : K) * c₂ * c₂))]⟩,
       ⟨1, 2, [(((-(9 : K) * c₁ * c₁ * c₁)) / ((4 : K) * c₂ * c₂ * c₂))]⟩,
       ⟨1, 2, [(((-(33 : K) * (v₃ : K) * c₁ * c₁ * c₁ * s + (v₃ : K) * c₁ * c₁ * c₁)) / ((8 : K) * c₂ * c₂))]⟩,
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
  try generalize h__d3 : (((99 : K) * c₁ * (s * s * s)) - ((4 : K) * c₂ * s) + ((8 : K) * c₂)) = d__3 at *
  try generalize h__d2 : (((33 : K) * s) - (1 : K)) = d__2 at *
  try generalize h__d4 : (s - (2 : K)) = d__4 at *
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
      by b1_jp, by b1_jp, ⟨by b1_om, by b1_om, by b1_om, by b1_zto, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-1 : K) ≠ 0)) hv_nz1) hs_nz1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero ((by norm_num : (8 : K) ≠ 0)) hc2) hc2))⟩, by b1_jp,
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
theorem classB1_cHD3_Bm_eq1_norm {K : Type u} [Field K] [CharZero K]
    {F₀ F₁ F₂ F₃ : RatFunc K} {v₁ v₂ v₃ : ℤ} {c₁ c₂ : K}
    (hc1 : c₁ ≠ 0) (hc2 : c₂ ≠ 0)
    (hF₀ : HasOrdVal F₀ 0 1) (hF₁ : HasOrdVal F₁ v₁ c₁)
    (hF₂ : HasOrdVal F₂ v₂ c₂) (hF₃ : HasOrdVal F₃ v₃ 1)
    (hv1 : v₁ = 2 * v₃ - 1) (hv2 : v₂ = v₃ - 1) (hv3 : v₃ ≤ -1) :
    B1NormGoal F₀ F₁ F₂ F₃ := by
  rw [hv1] at hF₁
  rw [hv2] at hF₂
  have hv_nz1 : (v₃ : K) ≠ 0 := by
    have heq : (v₃ : K) = ((v₃ : ℤ) : K) := rfl
    rw [heq]; exact Int.cast_ne_zero.mpr (by omega)
  let sP0 : Polynomial K := polyOfList [(-1 : K), (33 : K)]
  let sP1 : Polynomial K := polyOfList [((8 : K) * c₂), (-(4 : K) * c₂), (0 : K), ((99 : K) * c₁)]
  let sP2 : Polynomial K := polyOfList [(-2 : K), (1 : K)]
  obtain ⟨s, hs, hs_all⟩ := exists_ne_zero_eval_ne_zero [sP0, sP1, sP2] (by
    intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl
    · exact poly_ne_zero_of_coeff 0 (by rw [polyOfList_coeff]; dsimp [listCoeff, List.getD]; exact (by norm_num : (-1 : K) ≠ 0))
    · exact poly_ne_zero_of_coeff 0 (by rw [polyOfList_coeff]; dsimp [listCoeff, List.getD]; exact (by have h_fac : ((8 : K) * c₂) = (8 : K) * c₂ := (by ring); rw [h_fac]; exact mul_ne_zero ((by norm_num : (8 : K) ≠ 0)) hc2 : ((8 : K) * c₂) ≠ 0))
    · exact poly_ne_zero_of_coeff 0 (by rw [polyOfList_coeff]; dsimp [listCoeff, List.getD]; exact (by norm_num : (-2 : K) ≠ 0))
  )
  have hs_nz1 : (((33 : K) * s) - (1 : K)) ≠ 0 := by
    have hev := hs_all sP0 (by simp)
    convert hev using 1; simp only [sP0, polyOfList, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_zero]; ring
  have hs_nz2 : (((99 : K) * c₁ * (s * s * s)) - ((4 : K) * c₂ * s) + ((8 : K) * c₂)) ≠ 0 := by
    have hev := hs_all sP1 (by simp)
    convert hev using 1; simp only [sP1, polyOfList, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_zero]; ring
  have hs_nz3 : (s - (2 : K)) ≠ 0 := by
    have hev := hs_all sP2 (by simp)
    convert hev using 1; simp only [sP2, polyOfList, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_zero]; ring
  have hcM0 := cHD3_Bm_eq1_M0_cond v₁ v₂ v₃ hc1 hc2 hs hv1 hv2 hv3 hv_nz1 hs_nz1 hs_nz2 hs_nz3
  have hM0 := mkB1CurveBlockD_xtK hF₀ hF₁ hF₂ hF₃ 5 (by b1_om) (-v₂) (-v₁ - 1) 1 (by b1_om) 0 1
    (C_k := (((1 : K)) / (c₂))) (A_k := s) (div_ne_zero ((by norm_num : (1 : K) ≠ 0)) (hc2)) hs (.XE (.TE 0)) (.XL) hcM0.1 hcM0.2.1
    (v₁ - v₂) 0 _ _ (by b1_om) (by b1_om) hcM0.2.2.1 hcM0.2.2.2
  have hcM1 := cHD3_Bm_eq1_M1_cond v₁ v₂ v₃ hc1 hc2 hs hv1 hv2 hv3 hv_nz1 hs_nz1 hs_nz2 hs_nz3
  have hM1 := mkB1CurveBlockD_xtK hF₀ hF₁ hF₂ hF₃ 5 (by b1_om) (-v₂) (-v₁ - 1) 1 (by b1_om) 0 1
    (C_k := (((2 : K)) / (c₂))) (A_k := (1 : K)) (div_ne_zero ((by norm_num : (2 : K) ≠ 0)) (hc2)) (by norm_num : (1 : K) ≠ 0) (.XE (.TE 0)) (.XL) hcM1.1 hcM1.2.1
    (v₁ - v₂) 0 _ _ (by b1_om) (by b1_om) hcM1.2.2.1 hcM1.2.2.2
  have hcM2 := cHD3_Bm_eq1_M2_cond v₁ v₂ v₃ hc1 hc2 hs hv1 hv2 hv3 hv_nz1 hs_nz1 hs_nz2 hs_nz3
  have hM2 := mkB1CurveBlockD_xtK hF₀ hF₁ hF₂ hF₃ 5 (by b1_om) (-v₂) (-v₁ - 1) 1 (by b1_om) 0 1
    (C_k := (((1 : K)) / (c₂))) (A_k := (2 : K)) (div_ne_zero ((by norm_num : (1 : K) ≠ 0)) (hc2)) (by norm_num : (2 : K) ≠ 0) (.XE (.TE 0)) (.XL) hcM2.1 hcM2.2.1
    (v₁ - v₂) 0 _ _ (by b1_om) (by b1_om) hcM2.2.2.1 hcM2.2.2.2
  have hcM3 := cHD3_Bm_eq1_M3_cond v₁ v₂ v₃ hc1 hc2 hs hv1 hv2 hv3 hv_nz1 hs_nz1 hs_nz2 hs_nz3
  have hM3 := mkB1CurveBlockD_xtK hF₀ hF₁ hF₂ hF₃ 5 (by b1_om) (-v₂) (-v₁ - 1) 1 (by b1_om) 0 1
    (C_k := (((3 : K)) / (c₂))) (A_k := (1 : K)) (div_ne_zero ((by norm_num : (3 : K) ≠ 0)) (hc2)) (by norm_num : (1 : K) ≠ 0) (.XE (.TE 0)) (.XL) hcM3.1 hcM3.2.1
    (v₁ - v₂) 0 _ _ (by b1_om) (by b1_om) hcM3.2.2.1 hcM3.2.2.2
  have hcM4 := cHD3_Bm_eq1_M4_cond v₁ v₂ v₃ hc1 hc2 hs hv1 hv2 hv3 hv_nz1 hs_nz1 hs_nz2 hs_nz3
  have hM4 := mkB1CurveBlockD_xtK hF₀ hF₁ hF₂ hF₃ 5 (by b1_om) (-v₂) (-v₁ - 1) 1 (by b1_om) 0 1
    (C_k := (((1 : K)) / (c₂))) (A_k := (3 : K)) (div_ne_zero ((by norm_num : (1 : K) ≠ 0)) (hc2)) (by norm_num : (3 : K) ≠ 0) (.XE (.TE 0)) (.XL) hcM4.1 hcM4.2.1
    (v₁ - v₂) 0 _ _ (by b1_om) (by b1_om) hcM4.2.2.1 hcM4.2.2.2
  have hcM5 := cHD3_Bm_eq1_M5_cond v₁ v₂ v₃ hc1 hc2 hs hv1 hv2 hv3 hv_nz1 hs_nz1 hs_nz2 hs_nz3
  have hM5 := mkB1CurveBlockD_xtK hF₀ hF₁ hF₂ hF₃ 5 (by b1_om) (-v₂) (-v₁ - 1) 1 (by b1_om) 0 1
    (C_k := (((2 : K)) / (c₂))) (A_k := (3 : K)) (div_ne_zero ((by norm_num : (2 : K) ≠ 0)) (hc2)) (by norm_num : (3 : K) ≠ 0) (.XE (.TE 0)) (.XL) hcM5.1 hcM5.2.1
    (v₁ - v₂) 0 _ _ (by b1_om) (by b1_om) hcM5.2.2.1 hcM5.2.2.2
  have hL0 := b1_step_ord_xt_staged hF₀ hF₁ hF₂ hF₃ hM0.2.2 hM1.2.2 hM2.2.2 _ _ _ _ _ (cHD3_Bm_eq1_L0_cond v₁ v₂ v₃ hc1 hc2 hs hv1 hv2 hv3 hv_nz1 hs_nz1 hs_nz2 hs_nz3)
  have hL1 := b1_step_ord_xt_staged hF₀ hF₁ hF₂ hF₃ hL0.2.1 hM3.2.2 hM4.2.2 _ _ _ _ _ (cHD3_Bm_eq1_L1_cond v₁ v₂ v₃ hc1 hc2 hs hv1 hv2 hv3 hv_nz1 hs_nz1 hs_nz2 hs_nz3)
  have hL2 := b1_step_ord_xt_staged hF₀ hF₁ hF₂ hF₃ hL0.2.2.1 hL1.2.2.1 hM5.2.2 _ _ _ _ _ (cHD3_Bm_eq1_L2_cond v₁ v₂ v₃ hc1 hc2 hs hv1 hv2 hv3 hv_nz1 hs_nz1 hs_nz2 hs_nz3)
  have hL3 := b1_step_ord_xt_staged hF₀ hF₁ hF₂ hF₃ hL0.2.2.2 hL1.2.2.2 hL2.2.2.2 _ _ _ _ _ (cHD3_Bm_eq1_L3_cond v₁ v₂ v₃ hc1 hc2 hs hv1 hv2 hv3 hv_nz1 hs_nz1 hs_nz2 hs_nz3)
  have hR0 := b1_step_ord_xt_staged hF₀ hF₁ hF₂ hF₃ hM2.2.2 hM4.2.2 hM5.2.2 _ _ _ _ _ (cHD3_Bm_eq1_R0_cond v₁ v₂ v₃ hc1 hc2 hs hv1 hv2 hv3 hv_nz1 hs_nz1 hs_nz2 hs_nz3)
  have hR1 := b1_step_ord_xt_staged hF₀ hF₁ hF₂ hF₃ hM1.2.2 hM3.2.2 hR0.2.2.2 _ _ _ _ _ (cHD3_Bm_eq1_R1_cond v₁ v₂ v₃ hc1 hc2 hs hv1 hv2 hv3 hv_nz1 hs_nz1 hs_nz2 hs_nz3)
  have hR2 := b1_step_ord_xt_staged hF₀ hF₁ hF₂ hF₃ hM0.2.2 hR1.2.2.1 hR0.2.2.1 _ _ _ _ _ (cHD3_Bm_eq1_R2_cond v₁ v₂ v₃ hc1 hc2 hs hv1 hv2 hv3 hv_nz1 hs_nz1 hs_nz2 hs_nz3)
  have hR3 := b1_step_ord_xt_staged hF₀ hF₁ hF₂ hF₃ hR2.2.1 hR1.2.1 hR0.2.1 _ _ _ _ _ (cHD3_Bm_eq1_R3_cond v₁ v₂ v₃ hc1 hc2 hs hv1 hv2 hv3 hv_nz1 hs_nz1 hs_nz2 hs_nz3)
  refine finish_xt_chamber ⟨hM0.1, hM0.2.1⟩ ⟨hM1.1, hM1.2.1⟩ ⟨hM2.1, hM2.2.1⟩
    ⟨hM3.1, hM3.2.1⟩ ⟨hM4.1, hM4.2.1⟩ ⟨hM5.1, hM5.2.1⟩
    hL0.1 hL1.1 hL2.1 hL3.1 hR0.1 hR1.1 hR2.1 hR3.1 1 0 1 ?_
  simp only [leftPath, rightPath, step₁₂₃, step₁₂₄, step₁₃₄, step₂₃₄, onTriple, readTriple,
    Function.update_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Fin.isValue, Fin.reduceEq, ↓reduceIte]
  exact pgl2_of_ord_neK hL2.2.1 hR3.2.2.1 0 1 (by dsimp; omega)

end IntegrableSystems.Simplex.ThreeFold.ClassB1GenDH7a
