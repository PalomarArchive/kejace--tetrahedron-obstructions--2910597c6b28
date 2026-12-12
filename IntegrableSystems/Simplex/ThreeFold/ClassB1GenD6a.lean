module

public import IntegrableSystems.Simplex.ThreeFold.ClassB1Staged

@[expose] public section

namespace IntegrableSystems.Simplex.ThreeFold.ClassB1GenD6a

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
private theorem c1b_Bm_eq1_s1b_M0_cond {K : Type u} [Field K] [CharZero K]
    (v₁ v₂ v₃ : ℤ) {c₁ c₂ s : K}
    (hc1 : c₁ ≠ 0) (hc2 : c₂ ≠ 0) (hs : s ≠ 0)
    (hv2 : v₂ ≤ -2)
    (hv3 : v₃ = v₁ - v₂)
    (hneq : v₁ ≠ v₂)
    (hd3 : v₁ - 2 * v₂ - 1 ≠ 0)
    (hv1ne : v₁ ≠ -1)
    (hv_nz1 : ((v₁ : K) - ((2 : K) * (v₂ : K)) - (1 : K)) ≠ 0)
    (hv_nz2 : ((v₁ : K) - (v₂ : K)) ≠ 0)
    (hv_nz3 : ((v₁ : K) + (1 : K)) ≠ 0)
    (hs_nz1 : (((15 : K) * s * (v₁ : K)) - ((24 : K) * s * (v₂ : K)) - ((9 : K) * s) - ((8 : K) * (v₁ : K)) + ((8 : K) * (v₂ : K))) ≠ 0)
    (hs_nz2 : (((3 : K) * s * (v₁ : K)) - ((6 : K) * s * (v₂ : K)) - ((3 : K) * s) - ((32 : K) * (v₁ : K)) - (32 : K)) ≠ 0)
    (hs_nz3 : (((5 : K) * s) - (4 : K)) ≠ 0) :
    XTCondQ (.XE (.TE 0)) 0 ((v₂) * 1 + (-v₂)) ⟨4, 0, [1]⟩ ⟨4, 0, [c₂ * ((((1 : K)) / (c₂)))]⟩ ∧
    XTCondQ (.XL) (match (.XE (.TE 0) : XTMode) with | .XL => 0 | .XR => (v₂) * 1 + (-v₂) | .XE _ => 0) ((v₁ - v₂) * 1 + (-v₁ - 1))
      (xtAddJ (.XE (.TE 0)) ⟨4, 0, [1]⟩ ⟨4, 0, [c₂ * ((((1 : K)) / (c₂)))]⟩) ⟨4, 1, [(1 : K)]⟩ ∧
    JPDivOK ⟨4, 0, [-((c₁) * ((((1 : K)) / (c₂))))]⟩ (xtAddJ (.XL) (xtAddJ (.XE (.TE 0)) ⟨4, 0, [1]⟩ ⟨4, 0, [c₂ * ((((1 : K)) / (c₂)))]⟩) ⟨4, 1, [(1 : K)]⟩) ⟨4, 0, [(((-c₁)) / ((2 : K) * c₂))]⟩ ∧
    JPDivOK (jpMul ⟨4, 1, [(1 : K)]⟩ ⟨4, 0, [(((-c₁)) / ((2 : K) * c₂))]⟩) ⟨4, 0, [(((1 : K)) / (c₂))]⟩ ⟨4, 1, [(((-c₁)) / ((2 : K)))]⟩ := by
  try generalize h__d4 : (((15 : K) * s * (v₁ : K)) - ((24 : K) * s * (v₂ : K)) - ((9 : K) * s) - ((8 : K) * (v₁ : K)) + ((8 : K) * (v₂ : K))) = d__4 at *
  try generalize h__d5 : (((3 : K) * s * (v₁ : K)) - ((6 : K) * s * (v₂ : K)) - ((3 : K) * s) - ((32 : K) * (v₁ : K)) - (32 : K)) = d__5 at *
  try generalize h__d1 : ((v₁ : K) - ((2 : K) * (v₂ : K)) - (1 : K)) = d__1 at *
  try generalize h__d6 : (((5 : K) * s) - (4 : K)) = d__6 at *
  try generalize h__d2 : ((v₁ : K) - (v₂ : K)) = d__2 at *
  try generalize h__d3 : ((v₁ : K) + (1 : K)) = d__3 at *
  refine ⟨⟨by b1_om, by b1_om, by b1_om, by b1_zto, by b1_nz_goal (by norm_num : (2 : K) ≠ 0)⟩, (by b1_om),
    ⟨by b1_om, by b1_nz_goal (by norm_num : (2 : K) ≠ 0), by b1_om, by b1_om, by b1_eq⟩,
    ⟨by b1_om, by b1_nz_goal (div_ne_zero ((by norm_num : (1 : K) ≠ 0)) (hc2)), by b1_om, by b1_om, by b1_eq⟩⟩

set_option linter.unusedVariables false in
private theorem c1b_Bm_eq1_s1b_M1_cond {K : Type u} [Field K] [CharZero K]
    (v₁ v₂ v₃ : ℤ) {c₁ c₂ s : K}
    (hc1 : c₁ ≠ 0) (hc2 : c₂ ≠ 0) (hs : s ≠ 0)
    (hv2 : v₂ ≤ -2)
    (hv3 : v₃ = v₁ - v₂)
    (hneq : v₁ ≠ v₂)
    (hd3 : v₁ - 2 * v₂ - 1 ≠ 0)
    (hv1ne : v₁ ≠ -1)
    (hv_nz1 : ((v₁ : K) - ((2 : K) * (v₂ : K)) - (1 : K)) ≠ 0)
    (hv_nz2 : ((v₁ : K) - (v₂ : K)) ≠ 0)
    (hv_nz3 : ((v₁ : K) + (1 : K)) ≠ 0)
    (hs_nz1 : (((15 : K) * s * (v₁ : K)) - ((24 : K) * s * (v₂ : K)) - ((9 : K) * s) - ((8 : K) * (v₁ : K)) + ((8 : K) * (v₂ : K))) ≠ 0)
    (hs_nz2 : (((3 : K) * s * (v₁ : K)) - ((6 : K) * s * (v₂ : K)) - ((3 : K) * s) - ((32 : K) * (v₁ : K)) - (32 : K)) ≠ 0)
    (hs_nz3 : (((5 : K) * s) - (4 : K)) ≠ 0) :
    XTCondQ (.XE (.TE 0)) 0 ((v₂) * 1 + (-v₂)) ⟨4, 0, [1]⟩ ⟨4, 0, [c₂ * ((((2 : K)) / (c₂)))]⟩ ∧
    XTCondQ (.XL) (match (.XE (.TE 0) : XTMode) with | .XL => 0 | .XR => (v₂) * 1 + (-v₂) | .XE _ => 0) ((v₁ - v₂) * 1 + (-v₁ - 1))
      (xtAddJ (.XE (.TE 0)) ⟨4, 0, [1]⟩ ⟨4, 0, [c₂ * ((((2 : K)) / (c₂)))]⟩) ⟨4, 1, [s]⟩ ∧
    JPDivOK ⟨4, 0, [-((c₁) * ((((2 : K)) / (c₂))))]⟩ (xtAddJ (.XL) (xtAddJ (.XE (.TE 0)) ⟨4, 0, [1]⟩ ⟨4, 0, [c₂ * ((((2 : K)) / (c₂)))]⟩) ⟨4, 1, [s]⟩) ⟨4, 0, [(((-(2 : K) * c₁)) / ((3 : K) * c₂))]⟩ ∧
    JPDivOK (jpMul ⟨4, 1, [s]⟩ ⟨4, 0, [(((-(2 : K) * c₁)) / ((3 : K) * c₂))]⟩) ⟨4, 0, [(((2 : K)) / (c₂))]⟩ ⟨4, 1, [(((-c₁ * s)) / ((3 : K)))]⟩ := by
  try generalize h__d4 : (((15 : K) * s * (v₁ : K)) - ((24 : K) * s * (v₂ : K)) - ((9 : K) * s) - ((8 : K) * (v₁ : K)) + ((8 : K) * (v₂ : K))) = d__4 at *
  try generalize h__d5 : (((3 : K) * s * (v₁ : K)) - ((6 : K) * s * (v₂ : K)) - ((3 : K) * s) - ((32 : K) * (v₁ : K)) - (32 : K)) = d__5 at *
  try generalize h__d1 : ((v₁ : K) - ((2 : K) * (v₂ : K)) - (1 : K)) = d__1 at *
  try generalize h__d6 : (((5 : K) * s) - (4 : K)) = d__6 at *
  try generalize h__d2 : ((v₁ : K) - (v₂ : K)) = d__2 at *
  try generalize h__d3 : ((v₁ : K) + (1 : K)) = d__3 at *
  refine ⟨⟨by b1_om, by b1_om, by b1_om, by b1_zto, by b1_nz_goal (by norm_num : (3 : K) ≠ 0)⟩, (by b1_om),
    ⟨by b1_om, by b1_nz_goal (by norm_num : (3 : K) ≠ 0), by b1_om, by b1_om, by b1_eq⟩,
    ⟨by b1_om, by b1_nz_goal (div_ne_zero ((by norm_num : (2 : K) ≠ 0)) (hc2)), by b1_om, by b1_om, by b1_eq⟩⟩

set_option linter.unusedVariables false in
private theorem c1b_Bm_eq1_s1b_M2_cond {K : Type u} [Field K] [CharZero K]
    (v₁ v₂ v₃ : ℤ) {c₁ c₂ s : K}
    (hc1 : c₁ ≠ 0) (hc2 : c₂ ≠ 0) (hs : s ≠ 0)
    (hv2 : v₂ ≤ -2)
    (hv3 : v₃ = v₁ - v₂)
    (hneq : v₁ ≠ v₂)
    (hd3 : v₁ - 2 * v₂ - 1 ≠ 0)
    (hv1ne : v₁ ≠ -1)
    (hv_nz1 : ((v₁ : K) - ((2 : K) * (v₂ : K)) - (1 : K)) ≠ 0)
    (hv_nz2 : ((v₁ : K) - (v₂ : K)) ≠ 0)
    (hv_nz3 : ((v₁ : K) + (1 : K)) ≠ 0)
    (hs_nz1 : (((15 : K) * s * (v₁ : K)) - ((24 : K) * s * (v₂ : K)) - ((9 : K) * s) - ((8 : K) * (v₁ : K)) + ((8 : K) * (v₂ : K))) ≠ 0)
    (hs_nz2 : (((3 : K) * s * (v₁ : K)) - ((6 : K) * s * (v₂ : K)) - ((3 : K) * s) - ((32 : K) * (v₁ : K)) - (32 : K)) ≠ 0)
    (hs_nz3 : (((5 : K) * s) - (4 : K)) ≠ 0) :
    XTCondQ (.XE (.TE 0)) 0 ((v₂) * 1 + (-v₂)) ⟨4, 0, [1]⟩ ⟨4, 0, [c₂ * ((((1 : K)) / (c₂)))]⟩ ∧
    XTCondQ (.XL) (match (.XE (.TE 0) : XTMode) with | .XL => 0 | .XR => (v₂) * 1 + (-v₂) | .XE _ => 0) ((v₁ - v₂) * 1 + (-v₁ - 1))
      (xtAddJ (.XE (.TE 0)) ⟨4, 0, [1]⟩ ⟨4, 0, [c₂ * ((((1 : K)) / (c₂)))]⟩) ⟨4, 1, [(2 : K)]⟩ ∧
    JPDivOK ⟨4, 0, [-((c₁) * ((((1 : K)) / (c₂))))]⟩ (xtAddJ (.XL) (xtAddJ (.XE (.TE 0)) ⟨4, 0, [1]⟩ ⟨4, 0, [c₂ * ((((1 : K)) / (c₂)))]⟩) ⟨4, 1, [(2 : K)]⟩) ⟨4, 0, [(((-c₁)) / ((2 : K) * c₂))]⟩ ∧
    JPDivOK (jpMul ⟨4, 1, [(2 : K)]⟩ ⟨4, 0, [(((-c₁)) / ((2 : K) * c₂))]⟩) ⟨4, 0, [(((1 : K)) / (c₂))]⟩ ⟨4, 1, [(-c₁)]⟩ := by
  try generalize h__d4 : (((15 : K) * s * (v₁ : K)) - ((24 : K) * s * (v₂ : K)) - ((9 : K) * s) - ((8 : K) * (v₁ : K)) + ((8 : K) * (v₂ : K))) = d__4 at *
  try generalize h__d5 : (((3 : K) * s * (v₁ : K)) - ((6 : K) * s * (v₂ : K)) - ((3 : K) * s) - ((32 : K) * (v₁ : K)) - (32 : K)) = d__5 at *
  try generalize h__d1 : ((v₁ : K) - ((2 : K) * (v₂ : K)) - (1 : K)) = d__1 at *
  try generalize h__d6 : (((5 : K) * s) - (4 : K)) = d__6 at *
  try generalize h__d2 : ((v₁ : K) - (v₂ : K)) = d__2 at *
  try generalize h__d3 : ((v₁ : K) + (1 : K)) = d__3 at *
  refine ⟨⟨by b1_om, by b1_om, by b1_om, by b1_zto, by b1_nz_goal (by norm_num : (2 : K) ≠ 0)⟩, (by b1_om),
    ⟨by b1_om, by b1_nz_goal (by norm_num : (2 : K) ≠ 0), by b1_om, by b1_om, by b1_eq⟩,
    ⟨by b1_om, by b1_nz_goal (div_ne_zero ((by norm_num : (1 : K) ≠ 0)) (hc2)), by b1_om, by b1_om, by b1_eq⟩⟩

set_option linter.unusedVariables false in
private theorem c1b_Bm_eq1_s1b_M3_cond {K : Type u} [Field K] [CharZero K]
    (v₁ v₂ v₃ : ℤ) {c₁ c₂ s : K}
    (hc1 : c₁ ≠ 0) (hc2 : c₂ ≠ 0) (hs : s ≠ 0)
    (hv2 : v₂ ≤ -2)
    (hv3 : v₃ = v₁ - v₂)
    (hneq : v₁ ≠ v₂)
    (hd3 : v₁ - 2 * v₂ - 1 ≠ 0)
    (hv1ne : v₁ ≠ -1)
    (hv_nz1 : ((v₁ : K) - ((2 : K) * (v₂ : K)) - (1 : K)) ≠ 0)
    (hv_nz2 : ((v₁ : K) - (v₂ : K)) ≠ 0)
    (hv_nz3 : ((v₁ : K) + (1 : K)) ≠ 0)
    (hs_nz1 : (((15 : K) * s * (v₁ : K)) - ((24 : K) * s * (v₂ : K)) - ((9 : K) * s) - ((8 : K) * (v₁ : K)) + ((8 : K) * (v₂ : K))) ≠ 0)
    (hs_nz2 : (((3 : K) * s * (v₁ : K)) - ((6 : K) * s * (v₂ : K)) - ((3 : K) * s) - ((32 : K) * (v₁ : K)) - (32 : K)) ≠ 0)
    (hs_nz3 : (((5 : K) * s) - (4 : K)) ≠ 0) :
    XTCondQ (.XE (.TE 0)) 0 ((v₂) * 1 + (-v₂)) ⟨4, 0, [1]⟩ ⟨4, 0, [c₂ * ((((3 : K)) / (c₂)))]⟩ ∧
    XTCondQ (.XL) (match (.XE (.TE 0) : XTMode) with | .XL => 0 | .XR => (v₂) * 1 + (-v₂) | .XE _ => 0) ((v₁ - v₂) * 1 + (-v₁ - 1))
      (xtAddJ (.XE (.TE 0)) ⟨4, 0, [1]⟩ ⟨4, 0, [c₂ * ((((3 : K)) / (c₂)))]⟩) ⟨4, 1, [(1 : K)]⟩ ∧
    JPDivOK ⟨4, 0, [-((c₁) * ((((3 : K)) / (c₂))))]⟩ (xtAddJ (.XL) (xtAddJ (.XE (.TE 0)) ⟨4, 0, [1]⟩ ⟨4, 0, [c₂ * ((((3 : K)) / (c₂)))]⟩) ⟨4, 1, [(1 : K)]⟩) ⟨4, 0, [(((-(3 : K) * c₁)) / ((4 : K) * c₂))]⟩ ∧
    JPDivOK (jpMul ⟨4, 1, [(1 : K)]⟩ ⟨4, 0, [(((-(3 : K) * c₁)) / ((4 : K) * c₂))]⟩) ⟨4, 0, [(((3 : K)) / (c₂))]⟩ ⟨4, 1, [(((-c₁)) / ((4 : K)))]⟩ := by
  try generalize h__d4 : (((15 : K) * s * (v₁ : K)) - ((24 : K) * s * (v₂ : K)) - ((9 : K) * s) - ((8 : K) * (v₁ : K)) + ((8 : K) * (v₂ : K))) = d__4 at *
  try generalize h__d5 : (((3 : K) * s * (v₁ : K)) - ((6 : K) * s * (v₂ : K)) - ((3 : K) * s) - ((32 : K) * (v₁ : K)) - (32 : K)) = d__5 at *
  try generalize h__d1 : ((v₁ : K) - ((2 : K) * (v₂ : K)) - (1 : K)) = d__1 at *
  try generalize h__d6 : (((5 : K) * s) - (4 : K)) = d__6 at *
  try generalize h__d2 : ((v₁ : K) - (v₂ : K)) = d__2 at *
  try generalize h__d3 : ((v₁ : K) + (1 : K)) = d__3 at *
  refine ⟨⟨by b1_om, by b1_om, by b1_om, by b1_zto, by b1_nz_goal (by norm_num : (4 : K) ≠ 0)⟩, (by b1_om),
    ⟨by b1_om, by b1_nz_goal (by norm_num : (4 : K) ≠ 0), by b1_om, by b1_om, by b1_eq⟩,
    ⟨by b1_om, by b1_nz_goal (div_ne_zero ((by norm_num : (3 : K) ≠ 0)) (hc2)), by b1_om, by b1_om, by b1_eq⟩⟩

set_option linter.unusedVariables false in
private theorem c1b_Bm_eq1_s1b_M4_cond {K : Type u} [Field K] [CharZero K]
    (v₁ v₂ v₃ : ℤ) {c₁ c₂ s : K}
    (hc1 : c₁ ≠ 0) (hc2 : c₂ ≠ 0) (hs : s ≠ 0)
    (hv2 : v₂ ≤ -2)
    (hv3 : v₃ = v₁ - v₂)
    (hneq : v₁ ≠ v₂)
    (hd3 : v₁ - 2 * v₂ - 1 ≠ 0)
    (hv1ne : v₁ ≠ -1)
    (hv_nz1 : ((v₁ : K) - ((2 : K) * (v₂ : K)) - (1 : K)) ≠ 0)
    (hv_nz2 : ((v₁ : K) - (v₂ : K)) ≠ 0)
    (hv_nz3 : ((v₁ : K) + (1 : K)) ≠ 0)
    (hs_nz1 : (((15 : K) * s * (v₁ : K)) - ((24 : K) * s * (v₂ : K)) - ((9 : K) * s) - ((8 : K) * (v₁ : K)) + ((8 : K) * (v₂ : K))) ≠ 0)
    (hs_nz2 : (((3 : K) * s * (v₁ : K)) - ((6 : K) * s * (v₂ : K)) - ((3 : K) * s) - ((32 : K) * (v₁ : K)) - (32 : K)) ≠ 0)
    (hs_nz3 : (((5 : K) * s) - (4 : K)) ≠ 0) :
    XTCondQ (.XE (.TE 0)) 0 ((v₂) * 1 + (-v₂)) ⟨4, 0, [1]⟩ ⟨4, 0, [c₂ * ((((1 : K)) / (c₂)))]⟩ ∧
    XTCondQ (.XL) (match (.XE (.TE 0) : XTMode) with | .XL => 0 | .XR => (v₂) * 1 + (-v₂) | .XE _ => 0) ((v₁ - v₂) * 1 + (-v₁ - 1))
      (xtAddJ (.XE (.TE 0)) ⟨4, 0, [1]⟩ ⟨4, 0, [c₂ * ((((1 : K)) / (c₂)))]⟩) ⟨4, 1, [(3 : K)]⟩ ∧
    JPDivOK ⟨4, 0, [-((c₁) * ((((1 : K)) / (c₂))))]⟩ (xtAddJ (.XL) (xtAddJ (.XE (.TE 0)) ⟨4, 0, [1]⟩ ⟨4, 0, [c₂ * ((((1 : K)) / (c₂)))]⟩) ⟨4, 1, [(3 : K)]⟩) ⟨4, 0, [(((-c₁)) / ((2 : K) * c₂))]⟩ ∧
    JPDivOK (jpMul ⟨4, 1, [(3 : K)]⟩ ⟨4, 0, [(((-c₁)) / ((2 : K) * c₂))]⟩) ⟨4, 0, [(((1 : K)) / (c₂))]⟩ ⟨4, 1, [(((-(3 : K) * c₁)) / ((2 : K)))]⟩ := by
  try generalize h__d4 : (((15 : K) * s * (v₁ : K)) - ((24 : K) * s * (v₂ : K)) - ((9 : K) * s) - ((8 : K) * (v₁ : K)) + ((8 : K) * (v₂ : K))) = d__4 at *
  try generalize h__d5 : (((3 : K) * s * (v₁ : K)) - ((6 : K) * s * (v₂ : K)) - ((3 : K) * s) - ((32 : K) * (v₁ : K)) - (32 : K)) = d__5 at *
  try generalize h__d1 : ((v₁ : K) - ((2 : K) * (v₂ : K)) - (1 : K)) = d__1 at *
  try generalize h__d6 : (((5 : K) * s) - (4 : K)) = d__6 at *
  try generalize h__d2 : ((v₁ : K) - (v₂ : K)) = d__2 at *
  try generalize h__d3 : ((v₁ : K) + (1 : K)) = d__3 at *
  refine ⟨⟨by b1_om, by b1_om, by b1_om, by b1_zto, by b1_nz_goal (by norm_num : (2 : K) ≠ 0)⟩, (by b1_om),
    ⟨by b1_om, by b1_nz_goal (by norm_num : (2 : K) ≠ 0), by b1_om, by b1_om, by b1_eq⟩,
    ⟨by b1_om, by b1_nz_goal (div_ne_zero ((by norm_num : (1 : K) ≠ 0)) (hc2)), by b1_om, by b1_om, by b1_eq⟩⟩

set_option linter.unusedVariables false in
private theorem c1b_Bm_eq1_s1b_M5_cond {K : Type u} [Field K] [CharZero K]
    (v₁ v₂ v₃ : ℤ) {c₁ c₂ s : K}
    (hc1 : c₁ ≠ 0) (hc2 : c₂ ≠ 0) (hs : s ≠ 0)
    (hv2 : v₂ ≤ -2)
    (hv3 : v₃ = v₁ - v₂)
    (hneq : v₁ ≠ v₂)
    (hd3 : v₁ - 2 * v₂ - 1 ≠ 0)
    (hv1ne : v₁ ≠ -1)
    (hv_nz1 : ((v₁ : K) - ((2 : K) * (v₂ : K)) - (1 : K)) ≠ 0)
    (hv_nz2 : ((v₁ : K) - (v₂ : K)) ≠ 0)
    (hv_nz3 : ((v₁ : K) + (1 : K)) ≠ 0)
    (hs_nz1 : (((15 : K) * s * (v₁ : K)) - ((24 : K) * s * (v₂ : K)) - ((9 : K) * s) - ((8 : K) * (v₁ : K)) + ((8 : K) * (v₂ : K))) ≠ 0)
    (hs_nz2 : (((3 : K) * s * (v₁ : K)) - ((6 : K) * s * (v₂ : K)) - ((3 : K) * s) - ((32 : K) * (v₁ : K)) - (32 : K)) ≠ 0)
    (hs_nz3 : (((5 : K) * s) - (4 : K)) ≠ 0) :
    XTCondQ (.XE (.TE 0)) 0 ((v₂) * 1 + (-v₂)) ⟨4, 0, [1]⟩ ⟨4, 0, [c₂ * ((((2 : K)) / (c₂)))]⟩ ∧
    XTCondQ (.XL) (match (.XE (.TE 0) : XTMode) with | .XL => 0 | .XR => (v₂) * 1 + (-v₂) | .XE _ => 0) ((v₁ - v₂) * 1 + (-v₁ - 1))
      (xtAddJ (.XE (.TE 0)) ⟨4, 0, [1]⟩ ⟨4, 0, [c₂ * ((((2 : K)) / (c₂)))]⟩) ⟨4, 1, [(3 : K)]⟩ ∧
    JPDivOK ⟨4, 0, [-((c₁) * ((((2 : K)) / (c₂))))]⟩ (xtAddJ (.XL) (xtAddJ (.XE (.TE 0)) ⟨4, 0, [1]⟩ ⟨4, 0, [c₂ * ((((2 : K)) / (c₂)))]⟩) ⟨4, 1, [(3 : K)]⟩) ⟨3, 0, [(((-(2 : K) * c₁)) / ((3 : K) * c₂))]⟩ ∧
    JPDivOK (jpMul ⟨4, 1, [(3 : K)]⟩ ⟨3, 0, [(((-(2 : K) * c₁)) / ((3 : K) * c₂))]⟩) ⟨4, 0, [(((2 : K)) / (c₂))]⟩ ⟨3, 1, [(-c₁)]⟩ := by
  try generalize h__d4 : (((15 : K) * s * (v₁ : K)) - ((24 : K) * s * (v₂ : K)) - ((9 : K) * s) - ((8 : K) * (v₁ : K)) + ((8 : K) * (v₂ : K))) = d__4 at *
  try generalize h__d5 : (((3 : K) * s * (v₁ : K)) - ((6 : K) * s * (v₂ : K)) - ((3 : K) * s) - ((32 : K) * (v₁ : K)) - (32 : K)) = d__5 at *
  try generalize h__d1 : ((v₁ : K) - ((2 : K) * (v₂ : K)) - (1 : K)) = d__1 at *
  try generalize h__d6 : (((5 : K) * s) - (4 : K)) = d__6 at *
  try generalize h__d2 : ((v₁ : K) - (v₂ : K)) = d__2 at *
  try generalize h__d3 : ((v₁ : K) + (1 : K)) = d__3 at *
  refine ⟨⟨by b1_om, by b1_om, by b1_om, by b1_zto, by b1_nz_goal (by norm_num : (3 : K) ≠ 0)⟩, (by b1_om),
    ⟨by b1_om, by b1_nz_goal (by norm_num : (3 : K) ≠ 0), by b1_om, by b1_om, by b1_eq⟩,
    ⟨by b1_om, by b1_nz_goal (div_ne_zero ((by norm_num : (2 : K) ≠ 0)) (hc2)), by b1_om, by b1_om, by b1_eq⟩⟩

set_option linter.unusedVariables false in
set_option maxHeartbeats 2400000 in
private theorem c1b_Bm_eq1_s1b_L0_cond {K : Type u} [Field K] [CharZero K]
    (v₁ v₂ v₃ : ℤ) {c₁ c₂ s : K}
    (hc1 : c₁ ≠ 0) (hc2 : c₂ ≠ 0) (hs : s ≠ 0)
    (hv2 : v₂ ≤ -2)
    (hv3 : v₃ = v₁ - v₂)
    (hneq : v₁ ≠ v₂)
    (hd3 : v₁ - 2 * v₂ - 1 ≠ 0)
    (hv1ne : v₁ ≠ -1)
    (hv_nz1 : ((v₁ : K) - ((2 : K) * (v₂ : K)) - (1 : K)) ≠ 0)
    (hv_nz2 : ((v₁ : K) - (v₂ : K)) ≠ 0)
    (hv_nz3 : ((v₁ : K) + (1 : K)) ≠ 0)
    (hs_nz1 : (((15 : K) * s * (v₁ : K)) - ((24 : K) * s * (v₂ : K)) - ((9 : K) * s) - ((8 : K) * (v₁ : K)) + ((8 : K) * (v₂ : K))) ≠ 0)
    (hs_nz2 : (((3 : K) * s * (v₁ : K)) - ((6 : K) * s * (v₂ : K)) - ((3 : K) * s) - ((32 : K) * (v₁ : K)) - (32 : K)) ≠ 0)
    (hs_nz3 : (((5 : K) * s) - (4 : K)) ≠ 0) :
    B1StepStgCond ⟨.XE (.TL), .XR, .XE (.TL), .XL, .XL, .XE (.TR), .XL, .XL, .XL, .XE (.TE 0), .XL, .XR, .XR, .XL, .XE (.TE 0), .XL⟩ (v₁) (v₂) (v₁ - v₂) (c₁) c₂
      ⟨(-v₁ - 1), 0, (-v₂), (v₁ - v₂)⟩ ⟨(-v₁ - 1), 0, (-v₂), (v₁ - v₂)⟩ ⟨(-v₁ - 1), 0, (-v₂), (v₁ - v₂)⟩
      ⟨⟨4, 1, [(1 : K)]⟩, ⟨4, 1, [(((-c₁)) / ((2 : K)))]⟩, ⟨4, 0, [(((1 : K)) / (c₂))]⟩, ⟨4, 0, [(((-c₁)) / ((2 : K) * c₂))]⟩⟩
      ⟨⟨4, 1, [s]⟩, ⟨4, 1, [(((-c₁ * s)) / ((3 : K)))]⟩, ⟨4, 0, [(((2 : K)) / (c₂))]⟩, ⟨4, 0, [(((-(2 : K) * c₁)) / ((3 : K) * c₂))]⟩⟩
      ⟨⟨4, 1, [(2 : K)]⟩, ⟨4, 1, [(-c₁)]⟩, ⟨4, 0, [(((1 : K)) / (c₂))]⟩, ⟨4, 0, [(((-c₁)) / ((2 : K) * c₂))]⟩⟩
      ⟨(-2 * v₁ + v₃ - 2), (-v₁ + v₃ - 1), (-v₁ - v₂ + v₃ - 1), (-v₂ + v₃ - 1)⟩ ⟨(-v₃), (v₁ + v₂ - v₃ + 2), (-2 * v₂ - 1), (v₁ - v₂)⟩ ⟨(-v₃), (v₁ - v₃ + 1), (-v₂), (v₁ - v₂)⟩
      ⟨⟨4, 1, [(((-c₁)) / ((2 : K) * c₂))]⟩,
       ⟨4, 1, [(((-(2 : K) * c₁ * s)) / ((3 : K) * c₂))]⟩,
       ⟨4, 1, [(((-c₁)) / (c₂))]⟩,
       ⟨4, 2, [s]⟩,
       ⟨4, 1, [(((2 : K)) / (c₂)), (((-(2 : K) * c₁)) / (c₂))]⟩,
       ⟨4, 1, [(((-c₁)) / (c₂ * c₂))]⟩,
       ⟨4, 0, [(((-c₁)) / ((2 : K) * c₂ * c₂)), (((c₁ * c₁)) / ((2 : K) * c₂ * c₂))]⟩,
       ⟨4, 0, [(((c₁ * c₁)) / ((3 : K) * c₂ * c₂))]⟩,
       ⟨4, 3, [(((-c₁ * s)) / (c₂))]⟩,
       ⟨4, 1, [(((-c₁ * c₁ * c₁)) / ((3 : K) * c₂ * c₂ * c₂))]⟩,
       ⟨4, 2, [(((-c₁ * c₁ * c₁ * s)) / ((6 : K) * c₂ * c₂))]⟩,
       ⟨4, 3, [((((2 : K) * c₁ * c₁ * s)) / ((3 : K) * c₂))]⟩,
       ⟨4, 2, [(((-c₁ * c₁ * s)) / ((3 : K) * c₂)), (((-c₁ * c₁ * c₁ * s)) / ((3 : K) * c₂))]⟩,
       ⟨4, 3, [(((-c₁ * c₁ * c₁ * s)) / ((3 : K) * c₂ * c₂ * c₂))]⟩,
       ⟨4, 2, [(((-c₁ * s)) / ((2 : K)))]⟩,
       ⟨4, 1, [(((-c₁)) / (c₂))]⟩,
       ⟨4, -1, [(((-c₂ * c₂)) / (c₁)), (-c₂ * c₂)]⟩,
       ⟨4, 0, [(((-(2 : K) * c₁)) / ((3 : K)))]⟩,
       ⟨4, 0, [(1 : K), (-c₁)]⟩,
       ⟨4, 0, [(1 : K), c₁]⟩,
       ⟨4, 0, [(1 : K), (-c₁)]⟩,
       ⟨4, 0, [c₁, (-(v₁ : K) * c₁ * c₁), ((((v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ - (v₁ : K) * c₁ * c₁ * c₁)) / ((2 : K))), (((-(v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ + (3 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ - (2 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁)) / ((6 : K)))]⟩,
       ⟨1, 0, [c₂]⟩,
       ⟨1, 0, [(1 : K)]⟩,
       ⟨1, 0, [c₁]⟩,
       ⟨1, 0, [c₂]⟩,
       ⟨4, 0, [(1 : K), ((v₁ : K) * c₁ - (v₂ : K) * c₁), ((((v₁ : K) * (v₁ : K) * c₁ * c₁ - (2 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ - (v₁ : K) * c₁ * c₁ + (v₂ : K) * (v₂ : K) * c₁ * c₁ + (v₂ : K) * c₁ * c₁)) / ((2 : K))), ((((v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ - (3 : K) * (v₁ : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ - (3 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ + (3 : K) * (v₁ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ + (6 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ + (2 : K) * (v₁ : K) * c₁ * c₁ * c₁ - (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ - (3 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ - (2 : K) * (v₂ : K) * c₁ * c₁ * c₁)) / ((6 : K)))]⟩,
       ⟨3, 0, [c₁, (-(v₁ : K) * c₁ * c₁), ((((v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ - (v₁ : K) * c₁ * c₁ * c₁)) / ((2 : K)))]⟩,
       ⟨4, 0, [c₂, (-(v₂ : K) * c₁ * c₂), ((((v₂ : K) * (v₂ : K) * c₁ * c₁ * c₂ - (v₂ : K) * c₁ * c₁ * c₂)) / ((2 : K))), (((-(v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂ + (3 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂ - (2 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂)) / ((6 : K)))]⟩,
       ⟨3, 0, [(1 : K), (-(v₁ : K) * c₁ + (v₂ : K) * c₁), ((((v₁ : K) * (v₁ : K) * c₁ * c₁ - (2 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ - (v₁ : K) * c₁ * c₁ + (v₂ : K) * (v₂ : K) * c₁ * c₁ + (v₂ : K) * c₁ * c₁)) / ((2 : K)))]⟩,
       ⟨4, 1, [((((2 : K) * c₁)) / (c₂)), (((-(2 : K) * (v₁ : K) * c₁ * c₁ - (2 : K) * c₁ * c₁)) / (c₂)), ((((v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ + (v₁ : K) * c₁ * c₁ * c₁)) / (c₂)), (((-(v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ + (v₁ : K) * c₁ * c₁ * c₁ * c₁)) / ((3 : K) * c₂))]⟩,
       ⟨1, 1, [(2 : K)]⟩,
       ⟨1, 2, [((((2 : K) * c₁)) / (c₂))]⟩,
       ⟨1, 1, [(((-c₁ * c₁)) / (c₂ * c₂))]⟩,
       ⟨4, 0, [(1 : K)]⟩,
       ⟨3, 0, [(((c₁ * c₁)) / ((3 : K) * c₂ * c₂)), (((-(v₁ : K) * c₁ * c₁ * c₁ + (v₂ : K) * c₁ * c₁ * c₁)) / ((3 : K) * c₂ * c₂)), ((((v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ - (2 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (v₁ : K) * c₁ * c₁ * c₁ * c₁ + (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (v₂ : K) * c₁ * c₁ * c₁ * c₁)) / ((6 : K) * c₂ * c₂))]⟩,
       ⟨4, 0, [(((-c₁ * c₁ * c₁)) / ((6 : K) * c₂ * c₂ * c₂)), ((((v₂ : K) * c₁ * c₁ * c₁ * c₁ + c₁ * c₁ * c₁ * c₁)) / ((6 : K) * c₂ * c₂ * c₂)), (((-(v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / ((12 : K) * c₂ * c₂ * c₂)), ((((v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / ((36 : K) * c₂ * c₂ * c₂))]⟩,
       ⟨3, 0, [(((-c₁ * c₁)) / ((6 : K) * c₂ * c₂)), ((((v₁ : K) * c₁ * c₁ * c₁ + c₁ * c₁ * c₁)) / ((2 : K) * c₂ * c₂)), (((-(v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ - (v₁ : K) * c₁ * c₁ * c₁ * c₁)) / ((4 : K) * c₂ * c₂))]⟩,
       ⟨4, 0, [(((c₁ * c₁ * c₁)) / ((6 : K) * c₂ * c₂ * c₂)), (((-(v₂ : K) * c₁ * c₁ * c₁ * c₁ - c₁ * c₁ * c₁ * c₁)) / ((6 : K) * c₂ * c₂ * c₂)), ((((v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / ((12 : K) * c₂ * c₂ * c₂)), (((-(v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / ((36 : K) * c₂ * c₂ * c₂))]⟩,
       ⟨4, 1, [(((-c₁ * c₁ * c₁ * c₁)) / ((3 : K) * c₂ * c₂ * c₂ * c₂)), ((((2 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (2 : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / ((3 : K) * c₂ * c₂ * c₂ * c₂)), ((((v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (2 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (4 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / ((3 : K) * c₂ * c₂ * c₂ * c₂)), (((-(6 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (6 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (4 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (12 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (8 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / ((9 : K) * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨4, 1, [(((-c₁ * c₁ * c₁ * c₁)) / ((3 : K) * c₂ * c₂ * c₂ * c₂)), ((((v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (2 : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / ((3 : K) * c₂ * c₂ * c₂ * c₂)), (((-(v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (2 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (3 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (3 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (2 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / ((6 : K) * c₂ * c₂ * c₂ * c₂)), ((((v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (3 : K) * (v₁ : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (3 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (3 : K) * (v₁ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (6 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (2 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (3 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (2 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / ((18 : K) * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨4, 1, [(((-c₁ * c₁ * c₁ * c₁)) / ((6 : K) * c₂ * c₂ * c₂ * c₂)), ((((v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + c₁ * c₁ * c₁ * c₁ * c₁)) / ((6 : K) * c₂ * c₂ * c₂ * c₂)), (((-(v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / ((12 : K) * c₂ * c₂ * c₂ * c₂)), ((((v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / ((36 : K) * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨3, 1, [(((-(2 : K) * c₁ * c₁ * c₁)) / ((3 : K) * c₂ * c₂ * c₂)), ((((4 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ + (4 : K) * c₁ * c₁ * c₁ * c₁)) / ((3 : K) * c₂ * c₂ * c₂)), (((-(2 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (2 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (3 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (5 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (3 : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / ((3 : K) * c₂ * c₂ * c₂))]⟩,
       ⟨3, 1, [(((-(2 : K) * c₁ * c₁ * c₁)) / ((3 : K) * c₂ * c₂ * c₂)), ((((4 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ + (4 : K) * c₁ * c₁ * c₁ * c₁)) / ((3 : K) * c₂ * c₂ * c₂)), (((-(2 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (2 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (3 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (5 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (3 : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / ((3 : K) * c₂ * c₂ * c₂))]⟩,
       ⟨4, 0, [(-(1 : K)), ((v₁ : K) * c₁ - (v₂ : K) * c₁), (((-(v₁ : K) * (v₁ : K) * c₁ * c₁ + (2 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ - (v₁ : K) * c₁ * c₁ - (v₂ : K) * (v₂ : K) * c₁ * c₁ + (v₂ : K) * c₁ * c₁)) / ((2 : K))), ((((v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ - (3 : K) * (v₁ : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ + (3 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ + (3 : K) * (v₁ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ - (6 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ + (2 : K) * (v₁ : K) * c₁ * c₁ * c₁ - (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ + (3 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ - (2 : K) * (v₂ : K) * c₁ * c₁ * c₁)) / ((6 : K)))]⟩,
       ⟨4, 0, [(((-(1 : K))) / ((2 : K))), (((-(v₂ : K) * c₁ - c₁)) / ((2 : K))), (((-(2 : K) * (v₁ : K) * c₁ * c₁ - (v₂ : K) * (v₂ : K) * c₁ * c₁ - (v₂ : K) * c₁ * c₁ - (2 : K) * c₁ * c₁)) / ((4 : K))), (((-(6 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ - (6 : K) * (v₁ : K) * c₁ * c₁ * c₁ - (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ - (5 : K) * (v₂ : K) * c₁ * c₁ * c₁ - (6 : K) * c₁ * c₁ * c₁)) / ((12 : K)))]⟩,
       ⟨3, 0, [(((-(2 : K) * c₂)) / (c₁)), ((4 : K) * (v₁ : K) * c₂ - (4 : K) * (v₂ : K) * c₂), (-(2 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₂ + (6 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₂ + (3 : K) * (v₁ : K) * c₁ * c₂ - (5 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₂ - (5 : K) * (v₂ : K) * c₁ * c₂ - c₁ * c₂)]⟩,
       ⟨4, 0, [(-(1 : K)), (-(v₁ : K) * c₁ + (v₂ : K) * c₁), (((-(v₁ : K) * (v₁ : K) * c₁ * c₁ + (2 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ + (v₁ : K) * c₁ * c₁ - (v₂ : K) * (v₂ : K) * c₁ * c₁ - (v₂ : K) * c₁ * c₁)) / ((2 : K))), (((-(v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ + (3 : K) * (v₁ : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ + (3 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ - (3 : K) * (v₁ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ - (6 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ - (2 : K) * (v₁ : K) * c₁ * c₁ * c₁ + (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ + (3 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ + (2 : K) * (v₂ : K) * c₁ * c₁ * c₁)) / ((6 : K)))]⟩,
       ⟨4, 0, [(-(2 : K)), ((2 : K) * (v₂ : K) * c₁ + (2 : K) * c₁), ((2 : K) * (v₁ : K) * c₁ * c₁ - (v₂ : K) * (v₂ : K) * c₁ * c₁ - (3 : K) * (v₂ : K) * c₁ * c₁), (((-(6 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ - (6 : K) * (v₁ : K) * c₁ * c₁ * c₁ + (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ + (6 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ + (5 : K) * (v₂ : K) * c₁ * c₁ * c₁)) / ((3 : K)))]⟩,
       ⟨3, 0, [(((-c₁)) / ((2 : K) * c₂)), (((-(v₁ : K) * c₁ * c₁ + (v₂ : K) * c₁ * c₁)) / (c₂)), (((-(6 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ + (10 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ - (3 : K) * (v₁ : K) * c₁ * c₁ * c₁ - (3 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ + (5 : K) * (v₂ : K) * c₁ * c₁ * c₁ + c₁ * c₁ * c₁)) / ((4 : K) * c₂))]⟩,
       ⟨⟨4, 2, [(-s), (-(v₁ : K) * c₁ * s + (v₂ : K) * c₁ * s), (((-(v₁ : K) * (v₁ : K) * c₁ * c₁ * s + (2 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * s + (v₁ : K) * c₁ * c₁ * s - (v₂ : K) * (v₂ : K) * c₁ * c₁ * s - (v₂ : K) * c₁ * c₁ * s)) / ((2 : K))), (((-(v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * s + (3 : K) * (v₁ : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * s + (3 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * s - (3 : K) * (v₁ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * s - (6 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * s - (2 : K) * (v₁ : K) * c₁ * c₁ * c₁ * s + (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * s + (3 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * s + (2 : K) * (v₂ : K) * c₁ * c₁ * c₁ * s)) / ((6 : K)))]⟩, ⟨4, 2, [(c₁ * s), (-(v₂ : K) * c₁ * c₁ * s - c₁ * c₁ * s), (((-(2 : K) * (v₁ : K) * c₁ * c₁ * c₁ * s + (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * s + (3 : K) * (v₂ : K) * c₁ * c₁ * c₁ * s)) / ((2 : K))), ((((6 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s + (6 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * s - (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s - (6 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s - (5 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s)) / ((6 : K)))]⟩, ⟨4, 1, [(((-(2 : K))) / (c₂)), (((-(2 : K) * (v₁ : K) * c₁ + (2 : K) * (v₂ : K) * c₁ + (2 : K) * c₁)) / (c₂)), (((-(v₁ : K) * (v₁ : K) * c₁ * c₁ + (2 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ + (3 : K) * (v₁ : K) * c₁ * c₁ - (v₂ : K) * (v₂ : K) * c₁ * c₁ - (3 : K) * (v₂ : K) * c₁ * c₁)) / (c₂)), (((-(v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ + (3 : K) * (v₁ : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ + (6 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ - (3 : K) * (v₁ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ - (12 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ - (5 : K) * (v₁ : K) * c₁ * c₁ * c₁ + (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ + (6 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ + (5 : K) * (v₂ : K) * c₁ * c₁ * c₁)) / ((3 : K) * c₂))]⟩, ⟨4, 1, [((((2 : K) * c₁)) / (c₂)), (((-(2 : K) * (v₂ : K) * c₁ * c₁ - (2 : K) * c₁ * c₁)) / (c₂)), (((-(2 : K) * (v₁ : K) * c₁ * c₁ * c₁ + (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ + (3 : K) * (v₂ : K) * c₁ * c₁ * c₁)) / (c₂)), ((((6 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (6 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ - (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (6 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (5 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁)) / ((3 : K) * c₂))]⟩⟩,
       ⟨⟨3, 0, [(-(1 : K)), ((v₁ : K) * c₁ - (v₂ : K) * c₁), (((-(v₁ : K) * (v₁ : K) * c₁ * c₁ + (2 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ - (v₁ : K) * c₁ * c₁ - (v₂ : K) * (v₂ : K) * c₁ * c₁ + (v₂ : K) * c₁ * c₁)) / ((2 : K)))]⟩, ⟨3, -1, [(((-c₂)) / ((2 : K))), (((-(v₁ : K) * c₁ * c₂ + (v₂ : K) * c₁ * c₂ - c₁ * c₂)) / ((2 : K))), (((-(3 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₂ + (4 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₂ - (6 : K) * (v₁ : K) * c₁ * c₁ * c₂ + (8 : K) * (v₂ : K) * c₁ * c₁ * c₂ + c₁ * c₁ * c₂)) / ((4 : K)))]⟩, ⟨3, 1, [(((-c₁)) / (c₂ * c₂))]⟩, ⟨3, 0, [(((-c₁)) / ((2 : K) * c₂)), (((-(v₁ : K) * c₁ * c₁ + (v₂ : K) * c₁ * c₁)) / (c₂)), (((-(6 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ + (10 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ - (3 : K) * (v₁ : K) * c₁ * c₁ * c₁ - (3 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ + (5 : K) * (v₂ : K) * c₁ * c₁ * c₁ + c₁ * c₁ * c₁)) / ((4 : K) * c₂))]⟩⟩,
       ⟨⟨1, 0, [(((-(1 : K))) / ((2 : K)))]⟩, ⟨1, 0, [((c₁) / ((3 : K)))]⟩, ⟨1, 0, [(((1 : K)) / (c₂))]⟩, ⟨1, 0, [(((-(2 : K) * c₁)) / ((3 : K) * c₂))]⟩⟩⟩ := by
  dsimp (config := { zeta := true, beta := true, iota := true, proj := true }) only [B1StepStgCond]
  try generalize h__d4 : (((15 : K) * s * (v₁ : K)) - ((24 : K) * s * (v₂ : K)) - ((9 : K) * s) - ((8 : K) * (v₁ : K)) + ((8 : K) * (v₂ : K))) = d__4 at *
  try generalize h__d5 : (((3 : K) * s * (v₁ : K)) - ((6 : K) * s * (v₂ : K)) - ((3 : K) * s) - ((32 : K) * (v₁ : K)) - (32 : K)) = d__5 at *
  try generalize h__d1 : ((v₁ : K) - ((2 : K) * (v₂ : K)) - (1 : K)) = d__1 at *
  try generalize h__d6 : (((5 : K) * s) - (4 : K)) = d__6 at *
  try generalize h__d2 : ((v₁ : K) - (v₂ : K)) = d__2 at *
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
private theorem c1b_Bm_eq1_s1b_L1_cond {K : Type u} [Field K] [CharZero K]
    (v₁ v₂ v₃ : ℤ) {c₁ c₂ s : K}
    (hc1 : c₁ ≠ 0) (hc2 : c₂ ≠ 0) (hs : s ≠ 0)
    (hv2 : v₂ ≤ -2)
    (hv3 : v₃ = v₁ - v₂)
    (hneq : v₁ ≠ v₂)
    (hd3 : v₁ - 2 * v₂ - 1 ≠ 0)
    (hv1ne : v₁ ≠ -1)
    (hv_nz1 : ((v₁ : K) - ((2 : K) * (v₂ : K)) - (1 : K)) ≠ 0)
    (hv_nz2 : ((v₁ : K) - (v₂ : K)) ≠ 0)
    (hv_nz3 : ((v₁ : K) + (1 : K)) ≠ 0)
    (hs_nz1 : (((15 : K) * s * (v₁ : K)) - ((24 : K) * s * (v₂ : K)) - ((9 : K) * s) - ((8 : K) * (v₁ : K)) + ((8 : K) * (v₂ : K))) ≠ 0)
    (hs_nz2 : (((3 : K) * s * (v₁ : K)) - ((6 : K) * s * (v₂ : K)) - ((3 : K) * s) - ((32 : K) * (v₁ : K)) - (32 : K)) ≠ 0)
    (hs_nz3 : (((5 : K) * s) - (4 : K)) ≠ 0) :
    B1StepStgCond ⟨.XE (.TL), .XR, .XE (.TL), .XL, .XL, .XE (.TR), .XL, .XL, .XL, .XL, .XL, .XR, .XR, .XL, .XE (.TE 1), .XL⟩ (v₁) (v₂) (v₁ - v₂) (c₁) c₂
      ⟨(-2 * v₁ + v₃ - 2), (-v₁ + v₃ - 1), (-v₁ - v₂ + v₃ - 1), (-v₂ + v₃ - 1)⟩ ⟨(-v₁ - 1), 0, (-v₂), (v₁ - v₂)⟩ ⟨(-v₁ - 1), 0, (-v₂), (v₁ - v₂)⟩
      ⟨⟨4, 2, [(-s), (-(v₁ : K) * c₁ * s + (v₂ : K) * c₁ * s), (((-(v₁ : K) * (v₁ : K) * c₁ * c₁ * s + (2 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * s + (v₁ : K) * c₁ * c₁ * s - (v₂ : K) * (v₂ : K) * c₁ * c₁ * s - (v₂ : K) * c₁ * c₁ * s)) / ((2 : K))), (((-(v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * s + (3 : K) * (v₁ : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * s + (3 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * s - (3 : K) * (v₁ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * s - (6 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * s - (2 : K) * (v₁ : K) * c₁ * c₁ * c₁ * s + (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * s + (3 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * s + (2 : K) * (v₂ : K) * c₁ * c₁ * c₁ * s)) / ((6 : K)))]⟩, ⟨4, 2, [(c₁ * s), (-(v₂ : K) * c₁ * c₁ * s - c₁ * c₁ * s), (((-(2 : K) * (v₁ : K) * c₁ * c₁ * c₁ * s + (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * s + (3 : K) * (v₂ : K) * c₁ * c₁ * c₁ * s)) / ((2 : K))), ((((6 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s + (6 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * s - (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s - (6 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s - (5 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s)) / ((6 : K)))]⟩, ⟨4, 1, [(((-(2 : K))) / (c₂)), (((-(2 : K) * (v₁ : K) * c₁ + (2 : K) * (v₂ : K) * c₁ + (2 : K) * c₁)) / (c₂)), (((-(v₁ : K) * (v₁ : K) * c₁ * c₁ + (2 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ + (3 : K) * (v₁ : K) * c₁ * c₁ - (v₂ : K) * (v₂ : K) * c₁ * c₁ - (3 : K) * (v₂ : K) * c₁ * c₁)) / (c₂)), (((-(v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ + (3 : K) * (v₁ : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ + (6 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ - (3 : K) * (v₁ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ - (12 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ - (5 : K) * (v₁ : K) * c₁ * c₁ * c₁ + (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ + (6 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ + (5 : K) * (v₂ : K) * c₁ * c₁ * c₁)) / ((3 : K) * c₂))]⟩, ⟨4, 1, [((((2 : K) * c₁)) / (c₂)), (((-(2 : K) * (v₂ : K) * c₁ * c₁ - (2 : K) * c₁ * c₁)) / (c₂)), (((-(2 : K) * (v₁ : K) * c₁ * c₁ * c₁ + (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ + (3 : K) * (v₂ : K) * c₁ * c₁ * c₁)) / (c₂)), ((((6 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (6 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ - (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (6 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (5 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁)) / ((3 : K) * c₂))]⟩⟩
      ⟨⟨4, 1, [(1 : K)]⟩, ⟨4, 1, [(((-c₁)) / ((4 : K)))]⟩, ⟨4, 0, [(((3 : K)) / (c₂))]⟩, ⟨4, 0, [(((-(3 : K) * c₁)) / ((4 : K) * c₂))]⟩⟩
      ⟨⟨4, 1, [(3 : K)]⟩, ⟨4, 1, [(((-(3 : K) * c₁)) / ((2 : K)))]⟩, ⟨4, 0, [(((1 : K)) / (c₂))]⟩, ⟨4, 0, [(((-c₁)) / ((2 : K) * c₂))]⟩⟩
      ⟨(-3 * v₁ + 2 * v₃ - 3), (-2 * v₁ + 2 * v₃ - 2), (-2 * v₁ - v₂ + 2 * v₃ - 2), (-v₁ - v₂ + 2 * v₃ - 2)⟩ ⟨(-v₃), (v₁ + v₂ - v₃ + 2), (-v₁ - 2 * v₂ + v₃ - 2), (-v₂ + v₃ - 1)⟩ ⟨(-v₃), (2 * v₁ - 2 * v₃ + 2), (-v₂), (2 * v₁ - v₂ - v₃ + 1)⟩
      ⟨⟨4, 3, [(((-(2 : K) * c₁ * s)) / (c₂)), (((-(2 : K) * (v₁ : K) * c₁ * c₁ * s + (4 : K) * (v₂ : K) * c₁ * c₁ * s + (2 : K) * c₁ * c₁ * s)) / (c₂)), (((-(v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * s + (4 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * s + (5 : K) * (v₁ : K) * c₁ * c₁ * c₁ * s - (4 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * s - (6 : K) * (v₂ : K) * c₁ * c₁ * c₁ * s)) / (c₂)), (((-(v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * s + (6 : K) * (v₁ : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s + (12 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * s - (12 : K) * (v₁ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s - (36 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s - (11 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * s + (8 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s + (24 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s + (10 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s)) / ((3 : K) * c₂))]⟩,
       ⟨4, 1, [(((-(3 : K) * c₁)) / ((4 : K) * c₂))]⟩,
       ⟨4, 1, [(((-(3 : K) * c₁)) / ((2 : K) * c₂))]⟩,
       ⟨4, 3, [(-s), (-(v₁ : K) * c₁ * s + (v₂ : K) * c₁ * s), (((-(v₁ : K) * (v₁ : K) * c₁ * c₁ * s + (2 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * s + (v₁ : K) * c₁ * c₁ * s - (v₂ : K) * (v₂ : K) * c₁ * c₁ * s - (v₂ : K) * c₁ * c₁ * s)) / ((2 : K))), (((-(v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * s + (3 : K) * (v₁ : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * s + (3 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * s - (3 : K) * (v₁ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * s - (6 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * s - (2 : K) * (v₁ : K) * c₁ * c₁ * c₁ * s + (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * s + (3 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * s + (2 : K) * (v₂ : K) * c₁ * c₁ * c₁ * s)) / ((6 : K)))]⟩,
       ⟨4, 2, [(((-(6 : K))) / (c₂)), (((-(12 : K) * (v₁ : K) * c₁ + (12 : K) * (v₂ : K) * c₁ + (9 : K) * c₁ * s + (12 : K) * c₁)) / ((2 : K) * c₂)), (((-(6 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ + (12 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ + (9 : K) * (v₁ : K) * c₁ * c₁ * s + (18 : K) * (v₁ : K) * c₁ * c₁ - (6 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ - (9 : K) * (v₂ : K) * c₁ * c₁ * s - (18 : K) * (v₂ : K) * c₁ * c₁)) / ((2 : K) * c₂)), (((-(4 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ + (12 : K) * (v₁ : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ + (9 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * s + (24 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ - (12 : K) * (v₁ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ - (18 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * s - (48 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ - (9 : K) * (v₁ : K) * c₁ * c₁ * c₁ * s - (20 : K) * (v₁ : K) * c₁ * c₁ * c₁ + (4 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ + (9 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * s + (24 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ + (9 : K) * (v₂ : K) * c₁ * c₁ * c₁ * s + (20 : K) * (v₂ : K) * c₁ * c₁ * c₁)) / ((4 : K) * c₂))]⟩,
       ⟨4, 2, [((((3 : K) * c₁ * s)) / ((2 : K) * c₂ * c₂)), ((((3 : K) * (v₁ : K) * c₁ * c₁ * s - (3 : K) * (v₂ : K) * c₁ * c₁ * s)) / ((2 : K) * c₂ * c₂)), ((((3 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * s - (6 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * s - (3 : K) * (v₁ : K) * c₁ * c₁ * c₁ * s + (3 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * s + (3 : K) * (v₂ : K) * c₁ * c₁ * c₁ * s)) / ((4 : K) * c₂ * c₂)), ((((v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * s - (3 : K) * (v₁ : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s - (3 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * s + (3 : K) * (v₁ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s + (6 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s + (2 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * s - (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s - (3 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s - (2 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s)) / ((4 : K) * c₂ * c₂))]⟩,
       ⟨4, 1, [((((2 : K) * c₁)) / (c₂ * c₂)), (((-(4 : K) * (v₂ : K) * c₁ * c₁ - (3 : K) * c₁ * c₁ * s - (4 : K) * c₁ * c₁)) / ((2 : K) * c₂ * c₂)), (((-(4 : K) * (v₁ : K) * c₁ * c₁ * c₁ + (2 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ + (3 : K) * (v₂ : K) * c₁ * c₁ * c₁ * s + (6 : K) * (v₂ : K) * c₁ * c₁ * c₁ + (3 : K) * c₁ * c₁ * c₁ * s)) / ((2 : K) * c₂ * c₂)), ((((24 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (18 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * s + (24 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ - (4 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (9 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s - (24 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (27 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s - (20 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁)) / ((12 : K) * c₂ * c₂))]⟩,
       ⟨4, 0, [((((3 : K) * c₁ * c₁)) / ((8 : K) * c₂ * c₂))]⟩,
       ⟨4, 5, [(((-(6 : K) * c₁ * s)) / (c₂)), (((-(6 : K) * (v₁ : K) * c₁ * c₁ * s + (12 : K) * (v₂ : K) * c₁ * c₁ * s + (6 : K) * c₁ * c₁ * s)) / (c₂)), (((-(3 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * s + (12 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * s + (15 : K) * (v₁ : K) * c₁ * c₁ * c₁ * s - (12 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * s - (18 : K) * (v₂ : K) * c₁ * c₁ * c₁ * s)) / (c₂)), (((-(v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * s + (6 : K) * (v₁ : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s + (12 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * s - (12 : K) * (v₁ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s - (36 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s - (11 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * s + (8 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s + (24 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s + (10 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s)) / (c₂))]⟩,
       ⟨4, 2, [((((9 : K) * c₁ * c₁ * c₁)) / ((4 : K) * c₂ * c₂ * c₂)), (((-(9 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (9 : K) * c₁ * c₁ * c₁ * c₁)) / ((4 : K) * c₂ * c₂ * c₂)), (((-(18 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (9 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (27 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / ((8 : K) * c₂ * c₂ * c₂)), ((((18 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (18 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (3 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (18 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (15 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / ((8 : K) * c₂ * c₂ * c₂))]⟩,
       ⟨4, 3, [((((3 : K) * c₁ * c₁ * c₁ * s)) / ((8 : K) * c₂ * c₂)), (((-(3 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s - (3 : K) * c₁ * c₁ * c₁ * c₁ * s)) / ((8 : K) * c₂ * c₂)), (((-(6 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s + (3 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s + (9 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s)) / ((16 : K) * c₂ * c₂)), ((((6 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s + (6 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s - (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s - (6 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s - (5 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s)) / ((16 : K) * c₂ * c₂))]⟩,
       ⟨4, 4, [(((-(9 : K) * c₁ * c₁ * s)) / ((8 : K) * c₂)), (((-(9 : K) * (v₁ : K) * c₁ * c₁ * c₁ * s + (9 : K) * (v₂ : K) * c₁ * c₁ * c₁ * s)) / ((8 : K) * c₂)), (((-(9 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * s + (18 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s + (9 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * s - (9 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s - (9 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s)) / ((16 : K) * c₂)), (((-(3 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s + (9 : K) * (v₁ : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s + (9 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s - (9 : K) * (v₁ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s - (18 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s - (6 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s + (3 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s + (9 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s + (6 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s)) / ((16 : K) * c₂))]⟩,
       ⟨4, 3, [((((3 : K) * c₁ * c₁)) / ((2 : K) * c₂)), (((-(12 : K) * (v₂ : K) * c₁ * c₁ * c₁ + (9 : K) * c₁ * c₁ * c₁ * s - (12 : K) * c₁ * c₁ * c₁)) / ((8 : K) * c₂)), (((-(12 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ + (6 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (9 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s + (18 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (9 : K) * c₁ * c₁ * c₁ * c₁ * s)) / ((8 : K) * c₂)), ((((24 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (18 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s + (24 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (4 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (9 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s - (24 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (27 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s - (20 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / ((16 : K) * c₂))]⟩,
       ⟨4, 5, [(((-(9 : K) * c₁ * c₁ * c₁ * s)) / ((4 : K) * c₂ * c₂ * c₂)), (((-(9 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * s + (18 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s + (9 : K) * c₁ * c₁ * c₁ * c₁ * s)) / ((4 : K) * c₂ * c₂ * c₂)), (((-(9 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s + (36 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s + (45 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s - (36 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s - (54 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s)) / ((8 : K) * c₂ * c₂ * c₂)), (((-(3 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s + (18 : K) * (v₁ : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s + (36 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s - (36 : K) * (v₁ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s - (108 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s - (33 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s + (24 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s + (72 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s + (30 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s)) / ((8 : K) * c₂ * c₂ * c₂))]⟩,
       ⟨4, 3, [(c₁ * s), (-(v₂ : K) * c₁ * c₁ * s - c₁ * c₁ * s), (((-(2 : K) * (v₁ : K) * c₁ * c₁ * c₁ * s + (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * s + (3 : K) * (v₂ : K) * c₁ * c₁ * c₁ * s)) / ((2 : K))), ((((6 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s + (6 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * s - (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s - (6 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s - (5 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s)) / ((6 : K)))]⟩,
       ⟨4, 2, [((((6 : K) * c₁)) / (c₂)), (((-(6 : K) * (v₂ : K) * c₁ * c₁ - (6 : K) * c₁ * c₁)) / (c₂)), (((-(6 : K) * (v₁ : K) * c₁ * c₁ * c₁ + (3 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ + (9 : K) * (v₂ : K) * c₁ * c₁ * c₁)) / (c₂)), ((((6 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (6 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ - (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (6 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (5 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁)) / (c₂))]⟩,
       ⟨4, -2, [((((2 : K) * c₂ * c₂)) / ((3 : K) * c₁ * s)), (((-(4 : K) * (v₁ : K) * c₂ * c₂ + (4 : K) * (v₂ : K) * c₂ * c₂ + (3 : K) * c₂ * c₂ * s)) / ((6 : K) * s)), ((((2 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₂ * c₂ - (4 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₂ * c₂ - (3 : K) * (v₁ : K) * c₁ * c₂ * c₂ * s + (2 : K) * (v₁ : K) * c₁ * c₂ * c₂ + (2 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₂ * c₂ + (3 : K) * (v₂ : K) * c₁ * c₂ * c₂ * s - (2 : K) * (v₂ : K) * c₁ * c₂ * c₂)) / ((6 : K) * s)), (((-(4 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₂ * c₂ + (12 : K) * (v₁ : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₂ * c₂ + (9 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₂ * c₂ * s - (12 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₂ * c₂ - (12 : K) * (v₁ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₂ * c₂ - (18 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₂ * c₂ * s + (24 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₂ * c₂ + (9 : K) * (v₁ : K) * c₁ * c₁ * c₂ * c₂ * s - (8 : K) * (v₁ : K) * c₁ * c₁ * c₂ * c₂ + (4 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₂ * c₂ + (9 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₂ * c₂ * s - (12 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₂ * c₂ - (9 : K) * (v₂ : K) * c₁ * c₁ * c₂ * c₂ * s + (8 : K) * (v₂ : K) * c₁ * c₁ * c₂ * c₂)) / ((36 : K) * s))]⟩,
       ⟨4, -1, [((((3 : K) * c₁)) / ((16 : K))), ((((3 : K) * (v₂ : K) * c₁ * c₁ + (3 : K) * c₁ * c₁)) / ((16 : K))), ((((6 : K) * (v₁ : K) * c₁ * c₁ * c₁ + (3 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ + (3 : K) * (v₂ : K) * c₁ * c₁ * c₁ + (6 : K) * c₁ * c₁ * c₁)) / ((32 : K))), ((((6 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (6 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ + (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (5 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (6 : K) * c₁ * c₁ * c₁ * c₁)) / ((32 : K)))]⟩,
       ⟨4, 0, [(1 : K), (((-(3 : K) * c₁ * s - (4 : K) * c₁)) / ((4 : K)))]⟩,
       ⟨4, 0, [(1 : K), ((((3 : K) * c₁ * s)) / ((4 : K)))]⟩,
       ⟨4, 0, [(1 : K), (((-(3 : K) * c₁ * s)) / ((4 : K)))]⟩,
       ⟨4, 0, [c₁, (((-(3 : K) * (v₁ : K) * c₁ * c₁ * s - (4 : K) * (v₁ : K) * c₁ * c₁)) / ((4 : K))), ((((9 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * s * s + (24 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * s + (16 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ - (9 : K) * (v₁ : K) * c₁ * c₁ * c₁ * s * s - (24 : K) * (v₁ : K) * c₁ * c₁ * c₁ * s - (16 : K) * (v₁ : K) * c₁ * c₁ * c₁)) / ((32 : K))), (((-(27 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * s * s * s - (108 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * s * s - (144 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * s - (64 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ + (81 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * s * s * s + (324 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * s * s + (432 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * s + (192 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ - (54 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * s * s * s - (216 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * s * s - (288 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * s - (128 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁)) / ((384 : K)))]⟩,
       ⟨1, 0, [c₂]⟩,
       ⟨1, 0, [(1 : K)]⟩,
       ⟨1, 0, [c₁]⟩,
       ⟨1, 0, [c₂]⟩,
       ⟨4, 0, [(1 : K), ((((3 : K) * (v₁ : K) * c₁ * s - (3 : K) * (v₂ : K) * c₁ * s)) / ((4 : K))), ((((9 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * s * s - (18 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * s * s - (9 : K) * (v₁ : K) * c₁ * c₁ * s * s + (9 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * s * s + (9 : K) * (v₂ : K) * c₁ * c₁ * s * s)) / ((32 : K))), ((((9 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * s * s * s - (27 : K) * (v₁ : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * s * s * s - (27 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * s * s * s + (27 : K) * (v₁ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * s * s * s + (54 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * s * s * s + (18 : K) * (v₁ : K) * c₁ * c₁ * c₁ * s * s * s - (9 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * s * s * s - (27 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * s * s * s - (18 : K) * (v₂ : K) * c₁ * c₁ * c₁ * s * s * s)) / ((128 : K)))]⟩,
       ⟨1, 0, [c₁]⟩,
       ⟨3, 0, [c₂, (((-(3 : K) * (v₂ : K) * c₁ * c₂ * s)) / ((4 : K))), ((((9 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₂ * s * s - (9 : K) * (v₂ : K) * c₁ * c₁ * c₂ * s * s)) / ((32 : K)))]⟩,
       ⟨4, 0, [(1 : K), (((-(3 : K) * (v₁ : K) * c₁ * s + (3 : K) * (v₂ : K) * c₁ * s)) / ((4 : K))), ((((9 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * s * s - (18 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * s * s - (9 : K) * (v₁ : K) * c₁ * c₁ * s * s + (9 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * s * s + (9 : K) * (v₂ : K) * c₁ * c₁ * s * s)) / ((32 : K))), (((-(9 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * s * s * s + (27 : K) * (v₁ : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * s * s * s + (27 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * s * s * s - (27 : K) * (v₁ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * s * s * s - (54 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * s * s * s - (18 : K) * (v₁ : K) * c₁ * c₁ * c₁ * s * s * s + (9 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * s * s * s + (27 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * s * s * s + (18 : K) * (v₂ : K) * c₁ * c₁ * c₁ * s * s * s)) / ((128 : K)))]⟩,
       ⟨4, 2, [(((-(6 : K) * c₁)) / (c₂)), ((((9 : K) * (v₁ : K) * c₁ * c₁ * s + (12 : K) * (v₂ : K) * c₁ * c₁ + (9 : K) * c₁ * c₁ * s + (12 : K) * c₁ * c₁)) / ((2 : K) * c₂)), (((-(27 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * s * s - (72 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * s - (27 : K) * (v₁ : K) * c₁ * c₁ * c₁ * s * s + (96 : K) * (v₁ : K) * c₁ * c₁ * c₁ - (48 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ - (72 : K) * (v₂ : K) * c₁ * c₁ * c₁ * s - (144 : K) * (v₂ : K) * c₁ * c₁ * c₁)) / ((16 : K) * c₂)), ((((27 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * s * s * s + (108 : K) * (v₁ : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s * s - (108 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * s * s - (288 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * s + (144 : K) * (v₁ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s + (108 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s * s + (144 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s - (384 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (27 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * s * s * s - (108 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * s * s - (288 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * s - (384 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ + (64 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (144 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s + (384 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (144 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s + (320 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁)) / ((64 : K) * c₂))]⟩,
       ⟨1, 2, [(-(6 : K))]⟩,
       ⟨1, 4, [((((36 : K) * c₁)) / (c₂))]⟩,
       ⟨1, 2, [((((3 : K) * c₁ * c₁ * s)) / ((2 : K) * c₂ * c₂))]⟩,
       ⟨4, 0, [(1 : K)]⟩,
       ⟨4, 0, [((((3 : K) * c₁ * c₁)) / ((8 : K) * c₂ * c₂)), (((-(9 : K) * (v₁ : K) * c₁ * c₁ * c₁ * s + (9 : K) * (v₂ : K) * c₁ * c₁ * c₁ * s)) / ((32 : K) * c₂ * c₂)), ((((27 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * s * s - (54 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s * s - (27 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * s * s + (27 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s * s + (27 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s * s)) / ((256 : K) * c₂ * c₂)), (((-(27 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s + (81 : K) * (v₁ : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s + (81 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s - (81 : K) * (v₁ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s - (162 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s - (54 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s + (27 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s + (81 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s + (54 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s)) / ((1024 : K) * c₂ * c₂))]⟩,
       ⟨3, 1, [((((3 : K) * c₁ * c₁ * c₁)) / ((4 : K) * c₂ * c₂ * c₂)), (((-(9 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s - (12 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (9 : K) * c₁ * c₁ * c₁ * c₁ * s - (12 : K) * c₁ * c₁ * c₁ * c₁)) / ((16 : K) * c₂ * c₂ * c₂)), (((-(96 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (27 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s + (72 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s + (48 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (27 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s + (144 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s + (144 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (72 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s)) / ((128 : K) * c₂ * c₂ * c₂))]⟩,
       ⟨4, 0, [((((3 : K) * c₁ * c₁)) / ((8 : K) * c₂ * c₂))]⟩,
       ⟨3, 1, [(((-(3 : K) * c₁ * c₁ * c₁)) / ((4 : K) * c₂ * c₂ * c₂)), ((((9 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s + (12 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (9 : K) * c₁ * c₁ * c₁ * c₁ * s + (12 : K) * c₁ * c₁ * c₁ * c₁)) / ((16 : K) * c₂ * c₂ * c₂)), ((((96 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (27 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (72 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s - (48 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (27 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (144 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s - (144 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (72 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s)) / ((128 : K) * c₂ * c₂ * c₂))]⟩,
       ⟨3, 3, [(((-(9 : K) * c₁ * c₁ * c₁ * c₁)) / ((2 : K) * c₂ * c₂ * c₂ * c₂)), ((((27 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s + (36 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (27 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s + (36 : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / ((4 : K) * c₂ * c₂ * c₂ * c₂)), ((((81 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s + (108 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s + (288 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (162 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (432 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s - (288 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (324 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (864 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s - (720 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (81 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (324 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s - (144 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / ((32 : K) * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨3, 3, [(((-(9 : K) * c₁ * c₁ * c₁ * c₁)) / ((2 : K) * c₂ * c₂ * c₂ * c₂)), ((((27 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s + (27 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s + (72 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (54 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s + (72 : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / ((8 : K) * c₂ * c₂ * c₂ * c₂)), (((-(81 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (162 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (432 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s - (243 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (216 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s + (576 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (81 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (432 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s - (576 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (243 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (1296 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s - (1440 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (162 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (648 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s - (288 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / ((64 : K) * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 3, [(((-(9 : K) * c₁ * c₁ * c₁ * c₁)) / ((2 : K) * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨3, 3, [(((-(27 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * s + (54 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s + (27 : K) * c₁ * c₁ * c₁ * c₁ * s)) / ((16 : K) * c₂ * c₂ * c₂)), ((((81 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (162 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s + (216 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s + (81 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s + (432 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s - (432 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s - (162 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (648 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s)) / ((128 : K) * c₂ * c₂ * c₂)), (((-(81 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s + (243 : K) * (v₁ : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s - (324 : K) * (v₁ : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s + (243 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s - (324 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s + (864 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s - (243 : K) * (v₁ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s + (648 : K) * (v₁ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (432 : K) * (v₁ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s - (972 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s - (324 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (3888 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s - (648 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s - (324 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (864 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s + (162 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s + (864 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s + (729 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s + (648 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s + (3024 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s + (567 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s + (432 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s)) / ((512 : K) * c₂ * c₂ * c₂))]⟩,
       ⟨3, 3, [(((-(27 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * s + (54 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s + (27 : K) * c₁ * c₁ * c₁ * c₁ * s)) / ((16 : K) * c₂ * c₂ * c₂)), ((((81 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (162 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s + (216 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s + (81 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s + (432 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s - (432 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s - (162 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (648 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s)) / ((128 : K) * c₂ * c₂ * c₂)), (((-(81 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s + (243 : K) * (v₁ : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s - (324 : K) * (v₁ : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s + (243 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s - (324 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s + (864 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s - (243 : K) * (v₁ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s + (648 : K) * (v₁ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (432 : K) * (v₁ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s - (972 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s - (324 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (3888 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s - (648 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s - (324 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (864 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s + (162 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s + (864 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s + (729 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s + (648 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s + (3024 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s + (567 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s + (432 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s)) / ((512 : K) * c₂ * c₂ * c₂))]⟩,
       ⟨3, 0, [(-(1 : K)), ((((3 : K) * (v₁ : K) * c₁ * s - (3 : K) * (v₂ : K) * c₁ * s)) / ((4 : K))), (((-(9 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * s * s + (18 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * s * s - (9 : K) * (v₁ : K) * c₁ * c₁ * s * s - (9 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * s * s + (9 : K) * (v₂ : K) * c₁ * c₁ * s * s)) / ((32 : K)))]⟩,
       ⟨1, 0, [(-(1 : K))]⟩,
       ⟨3, 0, [(((-(3 : K) * (v₁ : K) * c₂ * s + (6 : K) * (v₂ : K) * c₂ * s + (3 : K) * c₂ * s)) / ((8 : K))), ((((9 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₂ * s * s - (54 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₂ * s * s - (24 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₂ * s - (27 : K) * (v₁ : K) * c₁ * c₂ * s * s + (72 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₂ * s * s + (48 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₂ * s + (90 : K) * (v₂ : K) * c₁ * c₂ * s * s + (72 : K) * (v₂ : K) * c₁ * c₂ * s + (36 : K) * c₁ * c₂ * s * s + (48 : K) * c₁ * c₂ * s)) / ((64 : K))), (((-(9 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₂ * s * s * s + (81 : K) * (v₁ : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₂ * s * s * s + (36 : K) * (v₁ : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₂ * s * s + (27 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₂ * s * s * s - (36 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₂ * s * s - (96 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₂ * s - (243 : K) * (v₁ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₂ * s * s * s - (216 : K) * (v₁ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₂ * s * s - (48 : K) * (v₁ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₂ * s - (270 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₂ * s * s * s - (108 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₂ * s * s + (240 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₂ * s - (126 : K) * (v₁ : K) * c₁ * c₁ * c₂ * s * s * s + (36 : K) * (v₁ : K) * c₁ * c₁ * c₂ * s * s + (192 : K) * (v₁ : K) * c₁ * c₁ * c₂ * s + (234 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₂ * s * s * s + (288 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₂ * s * s + (96 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₂ * s + (513 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₂ * s * s * s + (648 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₂ * s * s + (144 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₂ * s + (495 : K) * (v₂ : K) * c₁ * c₁ * c₂ * s * s * s + (720 : K) * (v₂ : K) * c₁ * c₁ * c₂ * s * s + (336 : K) * (v₂ : K) * c₁ * c₁ * c₂ * s + (162 : K) * c₁ * c₁ * c₂ * s * s * s + (360 : K) * c₁ * c₁ * c₂ * s * s + (288 : K) * c₁ * c₁ * c₂ * s)) / ((256 : K)))]⟩,
       ⟨1, 0, [(-(1 : K))]⟩,
       ⟨1, 0, [(-(1 : K))]⟩,
       ⟨3, 0, [(((-(8 : K))) / ((3 : K) * c₂ * s * ((v₁ : K) - ((2 : K) * (v₂ : K)) - (1 : K)))), (((-(3 : K) * (v₁ : K) * (v₁ : K) * c₁ * s + (18 : K) * (v₁ : K) * (v₂ : K) * c₁ * s + (8 : K) * (v₁ : K) * (v₂ : K) * c₁ + (9 : K) * (v₁ : K) * c₁ * s - (24 : K) * (v₂ : K) * (v₂ : K) * c₁ * s - (16 : K) * (v₂ : K) * (v₂ : K) * c₁ - (30 : K) * (v₂ : K) * c₁ * s - (24 : K) * (v₂ : K) * c₁ - (12 : K) * c₁ * s - (16 : K) * c₁)) / ((3 : K) * c₂ * s * ((v₁ : K) - ((2 : K) * (v₂ : K)) - (1 : K)) * ((v₁ : K) - ((2 : K) * (v₂ : K)) - (1 : K)))), (((-(3 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * s * s + (42 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * s * s + (24 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * s + (30 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * s * s + (24 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * s + (64 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ - (198 : K) * (v₁ : K) * (v₁ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * s * s - (192 : K) * (v₁ : K) * (v₁ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * s - (32 : K) * (v₁ : K) * (v₁ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ - (234 : K) * (v₁ : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * s * s - (240 : K) * (v₁ : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * s - (288 : K) * (v₁ : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ - (51 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * s * s - (144 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * s - (192 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ + (384 : K) * (v₁ : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * s * s + (480 : K) * (v₁ : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * s + (128 : K) * (v₁ : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ + (648 : K) * (v₁ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * s * s + (912 : K) * (v₁ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * s + (576 : K) * (v₁ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ + (294 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * s * s + (696 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * s + (448 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ + (24 : K) * (v₁ : K) * c₁ * c₁ * s * s + (72 : K) * (v₁ : K) * c₁ * c₁ * s - (64 : K) * (v₁ : K) * c₁ * c₁ - (264 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * s * s - (384 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * s - (128 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ - (600 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * s * s - (1056 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * s - (512 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ - (474 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * s * s - (1200 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * s - (544 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ - (174 : K) * (v₂ : K) * c₁ * c₁ * s * s - (576 : K) * (v₂ : K) * c₁ * c₁ * s - (160 : K) * (v₂ : K) * c₁ * c₁ - (36 : K) * c₁ * c₁ * s * s - (144 : K) * c₁ * c₁ * s - (64 : K) * c₁ * c₁)) / ((24 : K) * c₂ * s * ((v₁ : K) - ((2 : K) * (v₂ : K)) - (1 : K)) * ((v₁ : K) - ((2 : K) * (v₂ : K)) - (1 : K)) * ((v₁ : K) - ((2 : K) * (v₂ : K)) - (1 : K))))]⟩,
       ⟨⟨1, 3, [s]⟩, ⟨1, 3, [(-c₁ * s)]⟩, ⟨1, 2, [(((6 : K)) / (c₂))]⟩, ⟨1, 2, [(((-(6 : K) * c₁)) / (c₂))]⟩⟩,
       ⟨⟨3, 0, [(-(1 : K)), ((((3 : K) * (v₁ : K) * c₁ * s - (3 : K) * (v₂ : K) * c₁ * s)) / ((4 : K))), (((-(9 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * s * s + (18 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * s * s - (9 : K) * (v₁ : K) * c₁ * c₁ * s * s - (9 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * s * s + (9 : K) * (v₂ : K) * c₁ * c₁ * s * s)) / ((32 : K)))]⟩, ⟨3, -2, [((((16 : K) * c₂)) / ((9 : K) * c₁ * s * s * ((v₁ : K) - ((2 : K) * (v₂ : K)) - (1 : K)))), (((-(6 : K) * (v₁ : K) * (v₁ : K) * c₂ * s - (16 : K) * (v₁ : K) * (v₁ : K) * c₂ + (32 : K) * (v₁ : K) * (v₂ : K) * c₂ + (6 : K) * (v₁ : K) * c₂ * s + (16 : K) * (v₁ : K) * c₂ + (24 : K) * (v₂ : K) * (v₂ : K) * c₂ * s + (24 : K) * (v₂ : K) * c₂ * s + (32 : K) * (v₂ : K) * c₂ + (12 : K) * c₂ * s + (32 : K) * c₂)) / ((9 : K) * s * s * ((v₁ : K) - ((2 : K) * (v₂ : K)) - (1 : K)) * ((v₁ : K) - ((2 : K) * (v₂ : K)) - (1 : K)))), ((((3 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₂ * s * s + (24 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₂ * s + (32 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₂ + (12 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₂ : K) * c₁ * c₂ * s * s - (48 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₂ : K) * c₁ * c₂ * s - (128 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₂ : K) * c₁ * c₂ + (6 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₂ * s * s - (72 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₂ * s - (96 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₂ - (72 : K) * (v₁ : K) * (v₁ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₂ * s * s - (96 : K) * (v₁ : K) * (v₁ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₂ * s + (128 : K) * (v₁ : K) * (v₁ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₂ - (144 : K) * (v₁ : K) * (v₁ : K) * (v₂ : K) * c₁ * c₂ * s * s + (128 : K) * (v₁ : K) * (v₁ : K) * (v₂ : K) * c₁ * c₂ - (93 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₂ * s * s + (24 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₂ * s + (32 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₂ + (48 : K) * (v₁ : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₂ * s * s + (192 : K) * (v₁ : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₂ * s + (288 : K) * (v₁ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₂ * s * s + (192 : K) * (v₁ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₂ * s + (128 : K) * (v₁ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₂ + (408 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₂ * s * s + (144 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₂ * s + (256 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₂ + (156 : K) * (v₁ : K) * c₁ * c₂ * s * s + (168 : K) * (v₁ : K) * c₁ * c₂ * s + (224 : K) * (v₁ : K) * c₁ * c₂ + (48 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₂ * s * s - (48 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₂ * s * s + (192 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₂ * s - (264 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₂ * s * s + (288 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₂ * s - (204 : K) * (v₂ : K) * c₁ * c₂ * s * s + (96 : K) * (v₂ : K) * c₁ * c₂ * s - (36 : K) * c₁ * c₂ * s * s + (48 : K) * c₁ * c₂ * s + (64 : K) * c₁ * c₂)) / ((36 : K) * s * s * ((v₁ : K) - ((2 : K) * (v₂ : K)) - (1 : K)) * ((v₁ : K) - ((2 : K) * (v₂ : K)) - (1 : K)) * ((v₁ : K) - ((2 : K) * (v₂ : K)) - (1 : K))))]⟩, ⟨3, 2, [((((3 : K) * c₁ * s)) / ((2 : K) * c₂ * c₂)), ((((3 : K) * (v₁ : K) * c₁ * c₁ * s - (3 : K) * (v₂ : K) * c₁ * c₁ * s)) / ((2 : K) * c₂ * c₂)), ((((3 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * s - (6 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * s - (3 : K) * (v₁ : K) * c₁ * c₁ * c₁ * s + (3 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * s + (3 : K) * (v₂ : K) * c₁ * c₁ * c₁ * s)) / ((4 : K) * c₂ * c₂))]⟩, ⟨3, 0, [(((-(8 : K))) / ((3 : K) * c₂ * s * ((v₁ : K) - ((2 : K) * (v₂ : K)) - (1 : K)))), (((-(3 : K) * (v₁ : K) * (v₁ : K) * c₁ * s + (18 : K) * (v₁ : K) * (v₂ : K) * c₁ * s + (8 : K) * (v₁ : K) * (v₂ : K) * c₁ + (9 : K) * (v₁ : K) * c₁ * s - (24 : K) * (v₂ : K) * (v₂ : K) * c₁ * s - (16 : K) * (v₂ : K) * (v₂ : K) * c₁ - (30 : K) * (v₂ : K) * c₁ * s - (24 : K) * (v₂ : K) * c₁ - (12 : K) * c₁ * s - (16 : K) * c₁)) / ((3 : K) * c₂ * s * ((v₁ : K) - ((2 : K) * (v₂ : K)) - (1 : K)) * ((v₁ : K) - ((2 : K) * (v₂ : K)) - (1 : K)))), (((-(3 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * s * s + (42 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * s * s + (24 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * s + (30 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * s * s + (24 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * s + (64 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ - (198 : K) * (v₁ : K) * (v₁ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * s * s - (192 : K) * (v₁ : K) * (v₁ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * s - (32 : K) * (v₁ : K) * (v₁ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ - (234 : K) * (v₁ : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * s * s - (240 : K) * (v₁ : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * s - (288 : K) * (v₁ : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ - (51 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * s * s - (144 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * s - (192 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ + (384 : K) * (v₁ : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * s * s + (480 : K) * (v₁ : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * s + (128 : K) * (v₁ : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ + (648 : K) * (v₁ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * s * s + (912 : K) * (v₁ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * s + (576 : K) * (v₁ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ + (294 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * s * s + (696 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * s + (448 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ + (24 : K) * (v₁ : K) * c₁ * c₁ * s * s + (72 : K) * (v₁ : K) * c₁ * c₁ * s - (64 : K) * (v₁ : K) * c₁ * c₁ - (264 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * s * s - (384 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * s - (128 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ - (600 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * s * s - (1056 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * s - (512 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ - (474 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * s * s - (1200 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * s - (544 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ - (174 : K) * (v₂ : K) * c₁ * c₁ * s * s - (576 : K) * (v₂ : K) * c₁ * c₁ * s - (160 : K) * (v₂ : K) * c₁ * c₁ - (36 : K) * c₁ * c₁ * s * s - (144 : K) * c₁ * c₁ * s - (64 : K) * c₁ * c₁)) / ((24 : K) * c₂ * s * ((v₁ : K) - ((2 : K) * (v₂ : K)) - (1 : K)) * ((v₁ : K) - ((2 : K) * (v₂ : K)) - (1 : K)) * ((v₁ : K) - ((2 : K) * (v₂ : K)) - (1 : K))))]⟩⟩,
       ⟨⟨1, 0, [(-(1 : K))]⟩, ⟨1, -1, [(((-(3 : K) * c₁)) / ((16 : K)))]⟩, ⟨1, 1, [(((-(3 : K) * (v₁ : K) * c₁ * s + (6 : K) * (v₂ : K) * c₁ * s + (3 : K) * c₁ * s)) / ((4 : K) * c₂))]⟩, ⟨1, 0, [(((-(9 : K) * (v₁ : K) * c₁ * c₁ * s + (18 : K) * (v₂ : K) * c₁ * c₁ * s + (9 : K) * c₁ * c₁ * s)) / ((64 : K) * c₂))]⟩⟩⟩ := by
  dsimp (config := { zeta := true, beta := true, iota := true, proj := true }) only [B1StepStgCond]
  try generalize h__d4 : (((15 : K) * s * (v₁ : K)) - ((24 : K) * s * (v₂ : K)) - ((9 : K) * s) - ((8 : K) * (v₁ : K)) + ((8 : K) * (v₂ : K))) = d__4 at *
  try generalize h__d5 : (((3 : K) * s * (v₁ : K)) - ((6 : K) * s * (v₂ : K)) - ((3 : K) * s) - ((32 : K) * (v₁ : K)) - (32 : K)) = d__5 at *
  try generalize h__d1 : ((v₁ : K) - ((2 : K) * (v₂ : K)) - (1 : K)) = d__1 at *
  try generalize h__d6 : (((5 : K) * s) - (4 : K)) = d__6 at *
  try generalize h__d2 : ((v₁ : K) - (v₂ : K)) = d__2 at *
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
      ⟨by b1_om, by b1_om, by b1_om, by b1_zto, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-27 : K) ≠ 0)) hs) hc1) hc1) hc1) hc1) hv_nz1) (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (16 : K) ≠ 0)) hc2) hc2) hc2))⟩, by b1_jp,
      (by b1_om), by b1_jp⟩,
     ⟨⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (9 : K) ≠ 0)) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (2 : K) ≠ 0)) hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (9 : K) ≠ 0)) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (2 : K) ≠ 0)) hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (9 : K) ≠ 0)) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (2 : K) ≠ 0)) hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (by norm_num : (-1 : K) ≠ 0), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (by norm_num : (-1 : K) ≠ 0), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-3 : K) ≠ 0)) hc2) hs) hv_nz1) ((by norm_num : (8 : K) ≠ 0))), by b1_om, by b1_om, by b1_eq⟩,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp⟩⟩

set_option linter.unusedVariables false in
set_option maxHeartbeats 2400000 in
private theorem c1b_Bm_eq1_s1b_L2_cond {K : Type u} [Field K] [CharZero K]
    (v₁ v₂ v₃ : ℤ) {c₁ c₂ s : K}
    (hc1 : c₁ ≠ 0) (hc2 : c₂ ≠ 0) (hs : s ≠ 0)
    (hv2 : v₂ ≤ -2)
    (hv3 : v₃ = v₁ - v₂)
    (hneq : v₁ ≠ v₂)
    (hd3 : v₁ - 2 * v₂ - 1 ≠ 0)
    (hv1ne : v₁ ≠ -1)
    (hv_nz1 : ((v₁ : K) - ((2 : K) * (v₂ : K)) - (1 : K)) ≠ 0)
    (hv_nz2 : ((v₁ : K) - (v₂ : K)) ≠ 0)
    (hv_nz3 : ((v₁ : K) + (1 : K)) ≠ 0)
    (hs_nz1 : (((15 : K) * s * (v₁ : K)) - ((24 : K) * s * (v₂ : K)) - ((9 : K) * s) - ((8 : K) * (v₁ : K)) + ((8 : K) * (v₂ : K))) ≠ 0)
    (hs_nz2 : (((3 : K) * s * (v₁ : K)) - ((6 : K) * s * (v₂ : K)) - ((3 : K) * s) - ((32 : K) * (v₁ : K)) - (32 : K)) ≠ 0)
    (hs_nz3 : (((5 : K) * s) - (4 : K)) ≠ 0) :
    B1StepStgCond ⟨.XE (.TL), .XR, .XE (.TL), .XL, .XL, .XE (.TR), .XL, .XR, .XL, .XR, .XL, .XR, .XR, .XE (.TE 2), .XE (.TL), .XE (.TE 1)⟩ (v₁) (v₂) (v₁ - v₂) (c₁) c₂
      ⟨(-v₃), (v₁ + v₂ - v₃ + 2), (-2 * v₂ - 1), (v₁ - v₂)⟩ ⟨(-v₃), (v₁ + v₂ - v₃ + 2), (-v₁ - 2 * v₂ + v₃ - 2), (-v₂ + v₃ - 1)⟩ ⟨(-v₁ - 1), 0, (-v₂), (v₁ - v₂)⟩
      ⟨⟨3, 0, [(-(1 : K)), ((v₁ : K) * c₁ - (v₂ : K) * c₁), (((-(v₁ : K) * (v₁ : K) * c₁ * c₁ + (2 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ - (v₁ : K) * c₁ * c₁ - (v₂ : K) * (v₂ : K) * c₁ * c₁ + (v₂ : K) * c₁ * c₁)) / ((2 : K)))]⟩, ⟨3, -1, [(((-c₂)) / ((2 : K))), (((-(v₁ : K) * c₁ * c₂ + (v₂ : K) * c₁ * c₂ - c₁ * c₂)) / ((2 : K))), (((-(3 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₂ + (4 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₂ - (6 : K) * (v₁ : K) * c₁ * c₁ * c₂ + (8 : K) * (v₂ : K) * c₁ * c₁ * c₂ + c₁ * c₁ * c₂)) / ((4 : K)))]⟩, ⟨3, 1, [(((-c₁)) / (c₂ * c₂))]⟩, ⟨3, 0, [(((-c₁)) / ((2 : K) * c₂)), (((-(v₁ : K) * c₁ * c₁ + (v₂ : K) * c₁ * c₁)) / (c₂)), (((-(6 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ + (10 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ - (3 : K) * (v₁ : K) * c₁ * c₁ * c₁ - (3 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ + (5 : K) * (v₂ : K) * c₁ * c₁ * c₁ + c₁ * c₁ * c₁)) / ((4 : K) * c₂))]⟩⟩
      ⟨⟨3, 0, [(-(1 : K)), ((((3 : K) * (v₁ : K) * c₁ * s - (3 : K) * (v₂ : K) * c₁ * s)) / ((4 : K))), (((-(9 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * s * s + (18 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * s * s - (9 : K) * (v₁ : K) * c₁ * c₁ * s * s - (9 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * s * s + (9 : K) * (v₂ : K) * c₁ * c₁ * s * s)) / ((32 : K)))]⟩, ⟨3, -2, [((((16 : K) * c₂)) / ((9 : K) * c₁ * s * s * ((v₁ : K) - ((2 : K) * (v₂ : K)) - (1 : K)))), (((-(6 : K) * (v₁ : K) * (v₁ : K) * c₂ * s - (16 : K) * (v₁ : K) * (v₁ : K) * c₂ + (32 : K) * (v₁ : K) * (v₂ : K) * c₂ + (6 : K) * (v₁ : K) * c₂ * s + (16 : K) * (v₁ : K) * c₂ + (24 : K) * (v₂ : K) * (v₂ : K) * c₂ * s + (24 : K) * (v₂ : K) * c₂ * s + (32 : K) * (v₂ : K) * c₂ + (12 : K) * c₂ * s + (32 : K) * c₂)) / ((9 : K) * s * s * ((v₁ : K) - ((2 : K) * (v₂ : K)) - (1 : K)) * ((v₁ : K) - ((2 : K) * (v₂ : K)) - (1 : K)))), ((((3 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₂ * s * s + (24 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₂ * s + (32 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₂ + (12 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₂ : K) * c₁ * c₂ * s * s - (48 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₂ : K) * c₁ * c₂ * s - (128 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₂ : K) * c₁ * c₂ + (6 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₂ * s * s - (72 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₂ * s - (96 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₂ - (72 : K) * (v₁ : K) * (v₁ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₂ * s * s - (96 : K) * (v₁ : K) * (v₁ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₂ * s + (128 : K) * (v₁ : K) * (v₁ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₂ - (144 : K) * (v₁ : K) * (v₁ : K) * (v₂ : K) * c₁ * c₂ * s * s + (128 : K) * (v₁ : K) * (v₁ : K) * (v₂ : K) * c₁ * c₂ - (93 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₂ * s * s + (24 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₂ * s + (32 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₂ + (48 : K) * (v₁ : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₂ * s * s + (192 : K) * (v₁ : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₂ * s + (288 : K) * (v₁ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₂ * s * s + (192 : K) * (v₁ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₂ * s + (128 : K) * (v₁ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₂ + (408 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₂ * s * s + (144 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₂ * s + (256 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₂ + (156 : K) * (v₁ : K) * c₁ * c₂ * s * s + (168 : K) * (v₁ : K) * c₁ * c₂ * s + (224 : K) * (v₁ : K) * c₁ * c₂ + (48 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₂ * s * s - (48 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₂ * s * s + (192 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₂ * s - (264 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₂ * s * s + (288 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₂ * s - (204 : K) * (v₂ : K) * c₁ * c₂ * s * s + (96 : K) * (v₂ : K) * c₁ * c₂ * s - (36 : K) * c₁ * c₂ * s * s + (48 : K) * c₁ * c₂ * s + (64 : K) * c₁ * c₂)) / ((36 : K) * s * s * ((v₁ : K) - ((2 : K) * (v₂ : K)) - (1 : K)) * ((v₁ : K) - ((2 : K) * (v₂ : K)) - (1 : K)) * ((v₁ : K) - ((2 : K) * (v₂ : K)) - (1 : K))))]⟩, ⟨3, 2, [((((3 : K) * c₁ * s)) / ((2 : K) * c₂ * c₂)), ((((3 : K) * (v₁ : K) * c₁ * c₁ * s - (3 : K) * (v₂ : K) * c₁ * c₁ * s)) / ((2 : K) * c₂ * c₂)), ((((3 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * s - (6 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * s - (3 : K) * (v₁ : K) * c₁ * c₁ * c₁ * s + (3 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * s + (3 : K) * (v₂ : K) * c₁ * c₁ * c₁ * s)) / ((4 : K) * c₂ * c₂))]⟩, ⟨3, 0, [(((-(8 : K))) / ((3 : K) * c₂ * s * ((v₁ : K) - ((2 : K) * (v₂ : K)) - (1 : K)))), (((-(3 : K) * (v₁ : K) * (v₁ : K) * c₁ * s + (18 : K) * (v₁ : K) * (v₂ : K) * c₁ * s + (8 : K) * (v₁ : K) * (v₂ : K) * c₁ + (9 : K) * (v₁ : K) * c₁ * s - (24 : K) * (v₂ : K) * (v₂ : K) * c₁ * s - (16 : K) * (v₂ : K) * (v₂ : K) * c₁ - (30 : K) * (v₂ : K) * c₁ * s - (24 : K) * (v₂ : K) * c₁ - (12 : K) * c₁ * s - (16 : K) * c₁)) / ((3 : K) * c₂ * s * ((v₁ : K) - ((2 : K) * (v₂ : K)) - (1 : K)) * ((v₁ : K) - ((2 : K) * (v₂ : K)) - (1 : K)))), (((-(3 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * s * s + (42 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * s * s + (24 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * s + (30 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * s * s + (24 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * s + (64 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ - (198 : K) * (v₁ : K) * (v₁ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * s * s - (192 : K) * (v₁ : K) * (v₁ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * s - (32 : K) * (v₁ : K) * (v₁ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ - (234 : K) * (v₁ : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * s * s - (240 : K) * (v₁ : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * s - (288 : K) * (v₁ : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ - (51 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * s * s - (144 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * s - (192 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ + (384 : K) * (v₁ : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * s * s + (480 : K) * (v₁ : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * s + (128 : K) * (v₁ : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ + (648 : K) * (v₁ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * s * s + (912 : K) * (v₁ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * s + (576 : K) * (v₁ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ + (294 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * s * s + (696 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * s + (448 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ + (24 : K) * (v₁ : K) * c₁ * c₁ * s * s + (72 : K) * (v₁ : K) * c₁ * c₁ * s - (64 : K) * (v₁ : K) * c₁ * c₁ - (264 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * s * s - (384 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * s - (128 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ - (600 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * s * s - (1056 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * s - (512 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ - (474 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * s * s - (1200 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * s - (544 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ - (174 : K) * (v₂ : K) * c₁ * c₁ * s * s - (576 : K) * (v₂ : K) * c₁ * c₁ * s - (160 : K) * (v₂ : K) * c₁ * c₁ - (36 : K) * c₁ * c₁ * s * s - (144 : K) * c₁ * c₁ * s - (64 : K) * c₁ * c₁)) / ((24 : K) * c₂ * s * ((v₁ : K) - ((2 : K) * (v₂ : K)) - (1 : K)) * ((v₁ : K) - ((2 : K) * (v₂ : K)) - (1 : K)) * ((v₁ : K) - ((2 : K) * (v₂ : K)) - (1 : K))))]⟩⟩
      ⟨⟨4, 1, [(3 : K)]⟩, ⟨3, 1, [(-c₁)]⟩, ⟨4, 0, [(((2 : K)) / (c₂))]⟩, ⟨3, 0, [(((-(2 : K) * c₁)) / ((3 : K) * c₂))]⟩⟩
      ⟨(-v₃), (v₁ - v₃ + 1), (-v₁ - 2 * v₂ + v₃ - 2), (-2 * v₂ + v₃ - 2)⟩ ⟨(-v₃), (v₁ + v₂ - v₃ + 2), (-3 * v₂ - 2), (v₁ - 2 * v₂ - 1)⟩ ⟨(v₂ - v₃ + 1), (v₂ + 1), 1, v₃⟩
      ⟨⟨3, 0, [((c₁) / ((2 : K) * c₂)), ((((v₁ : K) * c₁ * c₁ - (v₂ : K) * c₁ * c₁)) / ((2 : K) * c₂)), ((((3 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ - (4 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ + (4 : K) * (v₁ : K) * c₁ * c₁ * c₁ - (6 : K) * (v₂ : K) * c₁ * c₁ * c₁ - c₁ * c₁ * c₁)) / ((4 : K) * c₂))]⟩,
       ⟨3, 0, [(((8 : K)) / ((3 : K) * c₂ * s * ((v₁ : K) - ((2 : K) * (v₂ : K)) - (1 : K)))), (((-(3 : K) * (v₁ : K) * (v₁ : K) * c₁ * s - (8 : K) * (v₁ : K) * (v₂ : K) * c₁ - (3 : K) * (v₁ : K) * c₁ * s + (12 : K) * (v₂ : K) * (v₂ : K) * c₁ * s + (16 : K) * (v₂ : K) * (v₂ : K) * c₁ + (24 : K) * (v₂ : K) * c₁ * s + (24 : K) * (v₂ : K) * c₁ + (12 : K) * c₁ * s + (16 : K) * c₁)) / ((3 : K) * c₂ * s * ((v₁ : K) - ((2 : K) * (v₂ : K)) - (1 : K)) * ((v₁ : K) - ((2 : K) * (v₂ : K)) - (1 : K)))), ((((3 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * s * s + (12 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * s * s + (24 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * s + (24 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * s * s - (24 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * s - (64 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ - (72 : K) * (v₁ : K) * (v₁ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * s * s - (48 : K) * (v₁ : K) * (v₁ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * s + (32 : K) * (v₁ : K) * (v₁ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ - (180 : K) * (v₁ : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * s * s + (48 : K) * (v₁ : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * s + (288 : K) * (v₁ : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ - (93 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * s * s + (48 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * s + (192 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ + (48 : K) * (v₁ : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * s * s - (96 : K) * (v₁ : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * s - (128 : K) * (v₁ : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ + (216 : K) * (v₁ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * s * s - (336 : K) * (v₁ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * s - (576 : K) * (v₁ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ + (228 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * s * s - (264 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * s - (448 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ + (66 : K) * (v₁ : K) * c₁ * c₁ * s * s + (24 : K) * (v₁ : K) * c₁ * c₁ * s + (64 : K) * (v₁ : K) * c₁ * c₁ + (48 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * s * s + (192 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * s + (128 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ + (96 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * s * s + (672 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * s + (512 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ + (96 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * s * s + (864 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * s + (544 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ + (84 : K) * (v₂ : K) * c₁ * c₁ * s * s + (480 : K) * (v₂ : K) * c₁ * c₁ * s + (160 : K) * (v₂ : K) * c₁ * c₁ + (36 : K) * c₁ * c₁ * s * s + (144 : K) * c₁ * c₁ * s + (64 : K) * c₁ * c₁)) / ((24 : K) * c₂ * s * ((v₁ : K) - ((2 : K) * (v₂ : K)) - (1 : K)) * ((v₁ : K) - ((2 : K) * (v₂ : K)) - (1 : K)) * ((v₁ : K) - ((2 : K) * (v₂ : K)) - (1 : K))))]⟩,
       ⟨3, 1, [(((-(2 : K) * c₁)) / (c₂))]⟩,
       ⟨3, 0, [(1 : K), (((-(3 : K) * (v₁ : K) * c₁ * s - (4 : K) * (v₁ : K) * c₁ + (3 : K) * (v₂ : K) * c₁ * s + (4 : K) * (v₂ : K) * c₁)) / ((4 : K))), ((((9 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * s * s + (24 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * s + (16 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ - (18 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * s * s - (48 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * s - (32 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ + (9 : K) * (v₁ : K) * c₁ * c₁ * s * s + (16 : K) * (v₁ : K) * c₁ * c₁ + (9 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * s * s + (24 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * s + (16 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ - (9 : K) * (v₂ : K) * c₁ * c₁ * s * s - (16 : K) * (v₂ : K) * c₁ * c₁)) / ((32 : K)))]⟩,
       ⟨3, 2, [(((-(3 : K) * c₁)) / (c₂ * c₂)), ((((3 : K) * c₁ * c₁ * s)) / ((2 : K) * c₂ * c₂))]⟩,
       ⟨3, 2, [(((c₁ * c₁ * s)) / (c₂ * c₂ * c₂))]⟩,
       ⟨3, 0, [(((-c₁)) / (c₂ * c₂)), (((-(4 : K) * (v₁ : K) * c₁ * c₁ + (4 : K) * (v₂ : K) * c₁ * c₁ + c₁ * c₁ * s)) / ((2 : K) * c₂ * c₂)), (((-(6 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ + (10 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ + (2 : K) * (v₁ : K) * c₁ * c₁ * c₁ * s - (3 : K) * (v₁ : K) * c₁ * c₁ * c₁ - (3 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ - (2 : K) * (v₂ : K) * c₁ * c₁ * c₁ * s + (5 : K) * (v₂ : K) * c₁ * c₁ * c₁ + c₁ * c₁ * c₁ * s + c₁ * c₁ * c₁)) / ((2 : K) * c₂ * c₂))]⟩,
       ⟨3, 0, [((((16 : K) * c₁)) / ((9 : K) * s * c₂ * c₂ * ((v₁ : K) - ((2 : K) * (v₂ : K)) - (1 : K)))), ((((6 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * s - (36 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * s - (16 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ - (18 : K) * (v₁ : K) * c₁ * c₁ * s + (48 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * s + (32 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ + (60 : K) * (v₂ : K) * c₁ * c₁ * s + (48 : K) * (v₂ : K) * c₁ * c₁ + (24 : K) * c₁ * c₁ * s + (32 : K) * c₁ * c₁)) / ((9 : K) * s * c₂ * c₂ * ((v₁ : K) - ((2 : K) * (v₂ : K)) - (1 : K)) * ((v₁ : K) - ((2 : K) * (v₂ : K)) - (1 : K)))), ((((3 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * s * s - (42 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * s * s - (24 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * s - (30 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * s * s - (24 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * s - (64 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ + (198 : K) * (v₁ : K) * (v₁ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * s * s + (192 : K) * (v₁ : K) * (v₁ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * s + (32 : K) * (v₁ : K) * (v₁ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ + (234 : K) * (v₁ : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * s * s + (240 : K) * (v₁ : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * s + (288 : K) * (v₁ : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ + (51 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * s * s + (144 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * s + (192 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ - (384 : K) * (v₁ : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * s * s - (480 : K) * (v₁ : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * s - (128 : K) * (v₁ : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ - (648 : K) * (v₁ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * s * s - (912 : K) * (v₁ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * s - (576 : K) * (v₁ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ - (294 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * s * s - (696 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * s - (448 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ - (24 : K) * (v₁ : K) * c₁ * c₁ * c₁ * s * s - (72 : K) * (v₁ : K) * c₁ * c₁ * c₁ * s + (64 : K) * (v₁ : K) * c₁ * c₁ * c₁ + (264 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * s * s + (384 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * s + (128 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ + (600 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * s * s + (1056 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * s + (512 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ + (474 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * s * s + (1200 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * s + (544 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ + (174 : K) * (v₂ : K) * c₁ * c₁ * c₁ * s * s + (576 : K) * (v₂ : K) * c₁ * c₁ * c₁ * s + (160 : K) * (v₂ : K) * c₁ * c₁ * c₁ + (36 : K) * c₁ * c₁ * c₁ * s * s + (144 : K) * c₁ * c₁ * c₁ * s + (64 : K) * c₁ * c₁ * c₁)) / ((36 : K) * s * c₂ * c₂ * ((v₁ : K) - ((2 : K) * (v₂ : K)) - (1 : K)) * ((v₁ : K) - ((2 : K) * (v₂ : K)) - (1 : K)) * ((v₁ : K) - ((2 : K) * (v₂ : K)) - (1 : K))))]⟩,
       ⟨3, 1, [(((-(3 : K) * c₁)) / ((2 : K) * c₂)), ((((9 : K) * (v₁ : K) * c₁ * c₁ * s - (12 : K) * (v₁ : K) * c₁ * c₁ - (9 : K) * (v₂ : K) * c₁ * c₁ * s + (12 : K) * (v₂ : K) * c₁ * c₁)) / ((8 : K) * c₂)), (((-(27 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * s * s + (72 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * s - (144 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ + (54 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * s * s - (144 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * s + (192 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ - (27 : K) * (v₁ : K) * c₁ * c₁ * c₁ * s * s - (192 : K) * (v₁ : K) * c₁ * c₁ * c₁ - (27 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * s * s + (72 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * s + (27 : K) * (v₂ : K) * c₁ * c₁ * c₁ * s * s + (288 : K) * (v₂ : K) * c₁ * c₁ * c₁ + (48 : K) * c₁ * c₁ * c₁)) / ((64 : K) * c₂))]⟩,
       ⟨3, 1, [(((-(8 : K) * c₁ * c₁)) / ((3 : K) * s * c₂ * c₂ * c₂ * ((v₁ : K) - ((2 : K) * (v₂ : K)) - (1 : K)))), (((-(3 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * s - (16 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ + (18 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * s + (56 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ + (9 : K) * (v₁ : K) * c₁ * c₁ * c₁ * s + (16 : K) * (v₁ : K) * c₁ * c₁ * c₁ - (24 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * s - (48 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ - (30 : K) * (v₂ : K) * c₁ * c₁ * c₁ * s - (40 : K) * (v₂ : K) * c₁ * c₁ * c₁ - (12 : K) * c₁ * c₁ * c₁ * s - (16 : K) * c₁ * c₁ * c₁)) / ((3 : K) * s * c₂ * c₂ * c₂ * ((v₁ : K) - ((2 : K) * (v₂ : K)) - (1 : K)) * ((v₁ : K) - ((2 : K) * (v₂ : K)) - (1 : K)))), (((-(3 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * s * s - (48 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * s - (192 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ + (42 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s * s + (456 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s + (1216 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (30 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * s * s + (216 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * s + (352 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ - (198 : K) * (v₁ : K) * (v₁ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s * s - (1536 : K) * (v₁ : K) * (v₁ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s - (2816 : K) * (v₁ : K) * (v₁ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (234 : K) * (v₁ : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s * s - (1488 : K) * (v₁ : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s - (1664 : K) * (v₁ : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (51 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * s * s - (480 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * s - (416 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ + (384 : K) * (v₁ : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s * s + (2208 : K) * (v₁ : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s + (2816 : K) * (v₁ : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (648 : K) * (v₁ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s * s + (3312 : K) * (v₁ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s + (2560 : K) * (v₁ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (294 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s * s + (1896 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s + (1088 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (24 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * s * s + (264 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * s + (32 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ - (264 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s * s - (1152 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s - (1024 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (600 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s * s - (2400 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s - (1280 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (474 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s * s - (2064 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s - (768 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (174 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s * s - (768 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s - (128 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (36 : K) * c₁ * c₁ * c₁ * c₁ * s * s - (144 : K) * c₁ * c₁ * c₁ * c₁ * s - (32 : K) * c₁ * c₁ * c₁ * c₁)) / ((24 : K) * s * c₂ * c₂ * c₂ * ((v₁ : K) - ((2 : K) * (v₂ : K)) - (1 : K)) * ((v₁ : K) - ((2 : K) * (v₂ : K)) - (1 : K)) * ((v₁ : K) - ((2 : K) * (v₂ : K)) - (1 : K))))]⟩,
       ⟨3, -1, [((((8 : K) * c₁)) / ((9 : K) * c₂ * s * ((v₁ : K) - ((2 : K) * (v₂ : K)) - (1 : K)))), (((-(3 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * s + (8 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ - (32 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ - (3 : K) * (v₁ : K) * c₁ * c₁ * s + (12 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * s + (32 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ + (24 : K) * (v₂ : K) * c₁ * c₁ * s + (16 : K) * (v₂ : K) * c₁ * c₁ + (12 : K) * c₁ * c₁ * s + (8 : K) * c₁ * c₁)) / ((9 : K) * c₂ * s * ((v₁ : K) - ((2 : K) * (v₂ : K)) - (1 : K)) * ((v₁ : K) - ((2 : K) * (v₂ : K)) - (1 : K)))), ((((3 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * s * s - (24 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * s + (96 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ + (12 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * s * s + (96 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * s - (576 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ + (24 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * s * s - (48 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * s - (64 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ - (72 : K) * (v₁ : K) * (v₁ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * s * s + (1248 : K) * (v₁ : K) * (v₁ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ - (180 : K) * (v₁ : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * s * s + (336 : K) * (v₁ : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * s + (96 : K) * (v₁ : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ - (93 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * s * s + (168 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * s + (48 : K) * (v₁ : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * s * s - (384 : K) * (v₁ : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * s - (1152 : K) * (v₁ : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ + (216 : K) * (v₁ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * s * s - (960 : K) * (v₁ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * s + (192 : K) * (v₁ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ + (228 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * s * s - (528 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * s + (512 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ + (66 : K) * (v₁ : K) * c₁ * c₁ * c₁ * s * s + (48 : K) * (v₁ : K) * c₁ * c₁ * c₁ * s + (320 : K) * (v₁ : K) * c₁ * c₁ * c₁ + (48 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * s * s + (384 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * s + (384 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ + (96 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * s * s + (960 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * s - (256 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ + (96 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * s * s + (768 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * s - (672 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ + (84 : K) * (v₂ : K) * c₁ * c₁ * c₁ * s * s + (192 : K) * (v₂ : K) * c₁ * c₁ * c₁ * s - (544 : K) * (v₂ : K) * c₁ * c₁ * c₁ + (36 : K) * c₁ * c₁ * c₁ * s * s + (48 : K) * c₁ * c₁ * c₁ * s - (96 : K) * c₁ * c₁ * c₁)) / ((72 : K) * c₂ * s * ((v₁ : K) - ((2 : K) * (v₂ : K)) - (1 : K)) * ((v₁ : K) - ((2 : K) * (v₂ : K)) - (1 : K)) * ((v₁ : K) - ((2 : K) * (v₂ : K)) - (1 : K))))]⟩,
       ⟨3, 1, [((((8 : K) * c₁)) / ((3 : K) * c₂ * s * ((v₁ : K) - ((2 : K) * (v₂ : K)) - (1 : K)))), (((-(3 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * s - (8 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ + (16 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ - (3 : K) * (v₁ : K) * c₁ * c₁ * s + (8 : K) * (v₁ : K) * c₁ * c₁ + (12 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * s + (24 : K) * (v₂ : K) * c₁ * c₁ * s + (16 : K) * (v₂ : K) * c₁ * c₁ + (12 : K) * c₁ * c₁ * s + (16 : K) * c₁ * c₁)) / ((3 : K) * c₂ * s * ((v₁ : K) - ((2 : K) * (v₂ : K)) - (1 : K)) * ((v₁ : K) - ((2 : K) * (v₂ : K)) - (1 : K)))), ((((3 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * s * s + (24 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * s + (32 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ + (12 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * s * s - (48 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * s - (128 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ + (24 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * s * s - (24 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * s - (96 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ - (72 : K) * (v₁ : K) * (v₁ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * s * s - (96 : K) * (v₁ : K) * (v₁ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * s + (128 : K) * (v₁ : K) * (v₁ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ - (180 : K) * (v₁ : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * s * s - (192 : K) * (v₁ : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * s + (128 : K) * (v₁ : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ - (93 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * s * s - (72 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * s + (32 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ + (48 : K) * (v₁ : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * s * s + (192 : K) * (v₁ : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * s + (216 : K) * (v₁ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * s * s + (384 : K) * (v₁ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * s + (128 : K) * (v₁ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ + (228 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * s * s + (240 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * s + (256 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ + (66 : K) * (v₁ : K) * c₁ * c₁ * c₁ * s * s + (120 : K) * (v₁ : K) * c₁ * c₁ * c₁ * s + (224 : K) * (v₁ : K) * c₁ * c₁ * c₁ + (48 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * s * s + (96 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * s * s + (192 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * s + (96 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * s * s + (480 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * s + (84 : K) * (v₂ : K) * c₁ * c₁ * c₁ * s * s + (384 : K) * (v₂ : K) * c₁ * c₁ * c₁ * s + (36 : K) * c₁ * c₁ * c₁ * s * s + (144 : K) * c₁ * c₁ * c₁ * s + (64 : K) * c₁ * c₁ * c₁)) / ((24 : K) * c₂ * s * ((v₁ : K) - ((2 : K) * (v₂ : K)) - (1 : K)) * ((v₁ : K) - ((2 : K) * (v₂ : K)) - (1 : K)) * ((v₁ : K) - ((2 : K) * (v₂ : K)) - (1 : K))))]⟩,
       ⟨3, -1, [(((8 : K)) / ((3 : K) * s * s * ((v₁ : K) - ((2 : K) * (v₂ : K)) - (1 : K)))), (((-(3 : K) * (v₁ : K) * (v₁ : K) * c₁ * s + (8 : K) * (v₁ : K) * (v₁ : K) * c₁ - (32 : K) * (v₁ : K) * (v₂ : K) * c₁ + (7 : K) * (v₁ : K) * c₁ * s - (8 : K) * (v₁ : K) * c₁ + (12 : K) * (v₂ : K) * (v₂ : K) * c₁ * s + (32 : K) * (v₂ : K) * (v₂ : K) * c₁ + (4 : K) * (v₂ : K) * c₁ * s + (32 : K) * (v₂ : K) * c₁ + (2 : K) * c₁ * s + (16 : K) * c₁)) / ((3 : K) * s * s * ((v₁ : K) - ((2 : K) * (v₂ : K)) - (1 : K)) * ((v₁ : K) - ((2 : K) * (v₂ : K)) - (1 : K)))), ((((3 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * s * s - (24 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * s + (96 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ + (12 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * s * s + (96 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * s - (576 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ - (6 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * s * s + (56 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * s - (128 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ - (72 : K) * (v₁ : K) * (v₁ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * s * s + (1248 : K) * (v₁ : K) * (v₁ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ - (120 : K) * (v₁ : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * s * s - (192 : K) * (v₁ : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * s + (480 : K) * (v₁ : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ - (93 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * s * s + (40 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * s + (128 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ + (48 : K) * (v₁ : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * s * s - (384 : K) * (v₁ : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * s - (1152 : K) * (v₁ : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ + (336 : K) * (v₁ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * s * s - (96 : K) * (v₁ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * s - (576 : K) * (v₁ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ + (528 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * s * s - (96 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * s - (128 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ + (216 : K) * (v₁ : K) * c₁ * c₁ * s * s + (104 : K) * (v₁ : K) * c₁ * c₁ * s + (128 : K) * (v₁ : K) * c₁ * c₁ + (48 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * s * s + (384 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * s + (384 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ - (144 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * s * s + (512 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * s + (256 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ - (504 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * s * s + (416 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * s + (96 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ - (396 : K) * (v₂ : K) * c₁ * c₁ * s * s + (64 : K) * (v₂ : K) * c₁ * c₁ * s - (32 : K) * (v₂ : K) * c₁ * c₁ - (84 : K) * c₁ * c₁ * s * s + (16 : K) * c₁ * c₁ * s + (32 : K) * c₁ * c₁)) / ((24 : K) * s * s * ((v₁ : K) - ((2 : K) * (v₂ : K)) - (1 : K)) * ((v₁ : K) - ((2 : K) * (v₂ : K)) - (1 : K)) * ((v₁ : K) - ((2 : K) * (v₂ : K)) - (1 : K))))]⟩,
       ⟨3, 1, [(((-(8 : K) * c₁ * c₁)) / ((3 : K) * s * c₂ * c₂ * c₂ * ((v₁ : K) - ((2 : K) * (v₂ : K)) - (1 : K)))), ((((3 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * s - (8 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ + (32 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ + (3 : K) * (v₁ : K) * c₁ * c₁ * c₁ * s + (8 : K) * (v₁ : K) * c₁ * c₁ * c₁ - (12 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * s - (32 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ - (24 : K) * (v₂ : K) * c₁ * c₁ * c₁ * s - (32 : K) * (v₂ : K) * c₁ * c₁ * c₁ - (12 : K) * c₁ * c₁ * c₁ * s - (16 : K) * c₁ * c₁ * c₁)) / ((3 : K) * s * c₂ * c₂ * c₂ * ((v₁ : K) - ((2 : K) * (v₂ : K)) - (1 : K)) * ((v₁ : K) - ((2 : K) * (v₂ : K)) - (1 : K)))), (((-(3 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * s * s + (24 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * s - (96 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ - (12 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s * s - (96 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s + (576 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (24 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * s * s + (24 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * s + (128 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ + (72 : K) * (v₁ : K) * (v₁ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s * s - (1248 : K) * (v₁ : K) * (v₁ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (180 : K) * (v₁ : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s * s - (288 : K) * (v₁ : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s - (480 : K) * (v₁ : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (93 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * s * s - (168 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * s - (128 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ - (48 : K) * (v₁ : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s * s + (384 : K) * (v₁ : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s + (1152 : K) * (v₁ : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (216 : K) * (v₁ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s * s + (1056 : K) * (v₁ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s + (576 : K) * (v₁ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (228 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s * s + (768 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s + (128 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (66 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * s * s + (72 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * s - (128 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ - (48 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s * s - (384 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s - (384 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (96 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s * s - (1152 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s - (256 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (96 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s * s - (1248 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s - (96 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (84 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s * s - (576 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s + (32 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (36 : K) * c₁ * c₁ * c₁ * c₁ * s * s - (144 : K) * c₁ * c₁ * c₁ * c₁ * s - (32 : K) * c₁ * c₁ * c₁ * c₁)) / ((24 : K) * s * c₂ * c₂ * c₂ * ((v₁ : K) - ((2 : K) * (v₂ : K)) - (1 : K)) * ((v₁ : K) - ((2 : K) * (v₂ : K)) - (1 : K)) * ((v₁ : K) - ((2 : K) * (v₂ : K)) - (1 : K))))]⟩,
       ⟨3, -1, [((c₂) / ((2 : K))), (((-(3 : K) * (v₁ : K) * c₁ * c₂ * s + (4 : K) * (v₁ : K) * c₁ * c₂ + (3 : K) * (v₂ : K) * c₁ * c₂ * s - (4 : K) * (v₂ : K) * c₁ * c₂ + (4 : K) * c₁ * c₂)) / ((8 : K))), ((((9 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₂ * s * s - (24 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₂ * s + (48 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₂ - (18 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₂ * s * s + (48 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₂ * s - (64 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₂ + (9 : K) * (v₁ : K) * c₁ * c₁ * c₂ * s * s - (24 : K) * (v₁ : K) * c₁ * c₁ * c₂ * s + (96 : K) * (v₁ : K) * c₁ * c₁ * c₂ + (9 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₂ * s * s - (24 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₂ * s - (9 : K) * (v₂ : K) * c₁ * c₁ * c₂ * s * s + (24 : K) * (v₂ : K) * c₁ * c₁ * c₂ * s - (128 : K) * (v₂ : K) * c₁ * c₁ * c₂ - (16 : K) * c₁ * c₁ * c₂)) / ((64 : K)))]⟩,
       ⟨3, 1, [(((-(3 : K) * c₁)) / ((2 : K) * c₂)), (((-(3 : K) * (v₁ : K) * c₁ * c₁ + (3 : K) * (v₂ : K) * c₁ * c₁)) / (c₂)), (((-(18 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ + (30 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ - (9 : K) * (v₁ : K) * c₁ * c₁ * c₁ - (9 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ + (15 : K) * (v₂ : K) * c₁ * c₁ * c₁ + (3 : K) * c₁ * c₁ * c₁)) / ((4 : K) * c₂))]⟩,
       ⟨3, -2, [(((c₂ * c₂ * c₂)) / (s * c₁ * c₁)), ((((5 : K) * c₂ * c₂ * c₂)) / ((4 : K) * c₁)), (((c₂ * c₂ * c₂)) / ((2 : K)))]⟩,
       ⟨3, 0, [(((-(16 : K))) / ((9 : K) * s * ((v₁ : K) - ((2 : K) * (v₂ : K)) - (1 : K)))), (((-(6 : K) * (v₁ : K) * (v₁ : K) * c₁ * s + (32 : K) * (v₁ : K) * (v₁ : K) * c₁ + (36 : K) * (v₁ : K) * (v₂ : K) * c₁ * s - (80 : K) * (v₁ : K) * (v₂ : K) * c₁ + (18 : K) * (v₁ : K) * c₁ * s - (32 : K) * (v₁ : K) * c₁ - (48 : K) * (v₂ : K) * (v₂ : K) * c₁ * s + (32 : K) * (v₂ : K) * (v₂ : K) * c₁ - (60 : K) * (v₂ : K) * c₁ * s - (16 : K) * (v₂ : K) * c₁ - (24 : K) * c₁ * s - (32 : K) * c₁)) / ((9 : K) * s * ((v₁ : K) - ((2 : K) * (v₂ : K)) - (1 : K)) * ((v₁ : K) - ((2 : K) * (v₂ : K)) - (1 : K)))), (((-(3 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * s * s + (48 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * s - (64 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ + (42 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * s * s - (408 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * s + (320 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ + (30 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * s * s - (168 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * s + (288 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ - (198 : K) * (v₁ : K) * (v₁ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * s * s + (1152 : K) * (v₁ : K) * (v₁ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * s - (576 : K) * (v₁ : K) * (v₁ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ - (234 : K) * (v₁ : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * s * s + (1008 : K) * (v₁ : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * s - (960 : K) * (v₁ : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ - (51 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * s * s + (192 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * s - (224 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ + (384 : K) * (v₁ : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * s * s - (1248 : K) * (v₁ : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * s + (512 : K) * (v₁ : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ + (648 : K) * (v₁ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * s * s - (1488 : K) * (v₁ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * s + (1152 : K) * (v₁ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ + (294 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * s * s - (504 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * s + (320 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ + (24 : K) * (v₁ : K) * c₁ * c₁ * s * s - (120 : K) * (v₁ : K) * c₁ * c₁ * s - (160 : K) * (v₁ : K) * c₁ * c₁ - (264 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * s * s + (384 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * s - (256 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ - (600 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * s * s + (288 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * s - (768 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ - (474 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * s * s - (336 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * s - (576 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ - (174 : K) * (v₂ : K) * c₁ * c₁ * s * s - (384 : K) * (v₂ : K) * c₁ * c₁ * s - (192 : K) * (v₂ : K) * c₁ * c₁ - (36 : K) * c₁ * c₁ * s * s - (144 : K) * c₁ * c₁ * s - (96 : K) * c₁ * c₁)) / ((36 : K) * s * ((v₁ : K) - ((2 : K) * (v₂ : K)) - (1 : K)) * ((v₁ : K) - ((2 : K) * (v₂ : K)) - (1 : K)) * ((v₁ : K) - ((2 : K) * (v₂ : K)) - (1 : K))))]⟩,
       ⟨3, 0, [(1 : K), (((-c₁ * s + (2 : K) * c₁)) / ((2 : K))), (((-c₁ * c₁ * s)) / ((2 : K)))]⟩,
       ⟨3, 0, [(1 : K), ((((5 : K) * c₁ * s)) / ((4 : K))), (((c₁ * c₁ * s)) / ((2 : K)))]⟩,
       ⟨3, 0, [(1 : K), (((-c₁ * s)) / ((2 : K))), (((-c₁ * c₁ * s)) / ((2 : K)))]⟩,
       ⟨1, 0, [c₁]⟩,
       ⟨1, 0, [c₂]⟩,
       ⟨3, 0, [(1 : K), (((-(v₁ : K) * c₁ * s + (2 : K) * (v₁ : K) * c₁ + (v₂ : K) * c₁ * s - (2 : K) * (v₂ : K) * c₁)) / ((2 : K))), ((((v₁ : K) * (v₁ : K) * c₁ * c₁ * s * s - (4 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * s + (4 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ - (2 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * s * s + (8 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * s - (8 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ - (v₁ : K) * c₁ * c₁ * s * s - (4 : K) * (v₁ : K) * c₁ * c₁ + (v₂ : K) * (v₂ : K) * c₁ * c₁ * s * s - (4 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * s + (4 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ + (v₂ : K) * c₁ * c₁ * s * s + (4 : K) * (v₂ : K) * c₁ * c₁)) / ((8 : K)))]⟩,
       ⟨1, 0, [c₁]⟩,
       ⟨1, 0, [c₂]⟩,
       ⟨3, 0, [(1 : K), ((((5 : K) * (v₁ : K) * c₁ * s - (5 : K) * (v₂ : K) * c₁ * s)) / ((4 : K))), ((((25 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * s * s - (50 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * s * s - (25 : K) * (v₁ : K) * c₁ * c₁ * s * s + (16 : K) * (v₁ : K) * c₁ * c₁ * s + (25 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * s * s + (25 : K) * (v₂ : K) * c₁ * c₁ * s * s - (16 : K) * (v₂ : K) * c₁ * c₁ * s)) / ((32 : K)))]⟩,
       ⟨1, 0, [c₁]⟩,
       ⟨3, 0, [c₂, (((-(v₂ : K) * c₁ * c₂ * s)) / ((2 : K))), ((((v₂ : K) * (v₂ : K) * c₁ * c₁ * c₂ * s * s - (v₂ : K) * c₁ * c₁ * c₂ * s * s - (4 : K) * (v₂ : K) * c₁ * c₁ * c₂ * s)) / ((8 : K)))]⟩,
       ⟨2, 0, [(1 : K), (((-(v₁ : K) * c₁ * s + (v₂ : K) * c₁ * s)) / ((2 : K)))]⟩,
       ⟨1, 2, [(((-(3 : K) * c₁ * c₁)) / (c₂ * c₂))]⟩,
       ⟨3, 0, [(1 : K), (((-(5 : K) * (v₁ : K) * c₁ * s + (5 : K) * (v₂ : K) * c₁ * s)) / ((4 : K))), ((((25 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * s * s - (50 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * s * s + (5 : K) * (v₁ : K) * c₁ * c₁ * s * s + (25 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * s * s - (5 : K) * (v₂ : K) * c₁ * c₁ * s * s)) / ((32 : K)))]⟩,
       ⟨3, 1, [((((3 : K) * c₁)) / ((2 : K) * c₂)), (((-(15 : K) * (v₁ : K) * c₁ * c₁ * s + (24 : K) * (v₁ : K) * c₁ * c₁ + (15 : K) * (v₂ : K) * c₁ * c₁ * s - (24 : K) * (v₂ : K) * c₁ * c₁)) / ((8 : K) * c₂)), ((((75 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * s * s - (240 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * s + (288 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ - (150 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * s * s + (480 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * s - (480 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ + (15 : K) * (v₁ : K) * c₁ * c₁ * c₁ * s * s + (144 : K) * (v₁ : K) * c₁ * c₁ * c₁ + (75 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * s * s - (240 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * s + (144 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ - (15 : K) * (v₂ : K) * c₁ * c₁ * c₁ * s * s - (240 : K) * (v₂ : K) * c₁ * c₁ * c₁ - (48 : K) * c₁ * c₁ * c₁)) / ((64 : K) * c₂))]⟩,
       ⟨1, 2, [(((c₁ * c₁ * c₁ * s)) / (c₂ * c₂ * c₂))]⟩,
       ⟨3, 0, [(1 : K)]⟩,
       ⟨2, 0, [((((16 : K) * c₁)) / ((9 : K) * s * c₂ * c₂ * ((v₁ : K) - ((2 : K) * (v₂ : K)) - (1 : K)))), (((-(2 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * s - (12 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * s - (16 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ - (10 : K) * (v₁ : K) * c₁ * c₁ * s + (32 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * s + (32 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ + (52 : K) * (v₂ : K) * c₁ * c₁ * s + (48 : K) * (v₂ : K) * c₁ * c₁ + (24 : K) * c₁ * c₁ * s + (32 : K) * c₁ * c₁)) / ((9 : K) * s * c₂ * c₂ * ((v₁ : K) - ((2 : K) * (v₂ : K)) - (1 : K)) * ((v₁ : K) - ((2 : K) * (v₂ : K)) - (1 : K))))]⟩,
       ⟨3, 0, [(((-(16 : K) * c₁ * c₁)) / ((9 : K) * s * c₂ * c₂ * c₂ * ((v₁ : K) - ((2 : K) * (v₂ : K)) - (1 : K)))), (((-(6 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * s - (32 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ + (44 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * s + (112 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ + (26 : K) * (v₁ : K) * c₁ * c₁ * c₁ * s + (32 : K) * (v₁ : K) * c₁ * c₁ * c₁ - (64 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * s - (96 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ - (84 : K) * (v₂ : K) * c₁ * c₁ * c₁ * s - (80 : K) * (v₂ : K) * c₁ * c₁ * c₁ - (32 : K) * c₁ * c₁ * c₁ * s - (32 : K) * c₁ * c₁ * c₁)) / ((9 : K) * s * c₂ * c₂ * c₂ * ((v₁ : K) - ((2 : K) * (v₂ : K)) - (1 : K)) * ((v₁ : K) - ((2 : K) * (v₂ : K)) - (1 : K)))), (((-(3 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * s * s - (48 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * s - (192 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ + (54 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s * s + (520 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s + (1216 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (42 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * s * s + (280 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * s + (352 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ - (302 : K) * (v₁ : K) * (v₁ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s * s - (1888 : K) * (v₁ : K) * (v₁ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s - (2816 : K) * (v₁ : K) * (v₁ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (386 : K) * (v₁ : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s * s - (1936 : K) * (v₁ : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s - (1664 : K) * (v₁ : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (99 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * s * s - (576 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * s - (416 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ + (656 : K) * (v₁ : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s * s + (2848 : K) * (v₁ : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s + (2816 : K) * (v₁ : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (1200 : K) * (v₁ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s * s + (4336 : K) * (v₁ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s + (2560 : K) * (v₁ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (658 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s * s + (2344 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s + (1088 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (108 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * s * s + (328 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * s + (32 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ - (488 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s * s - (1536 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s - (1024 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (1192 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s * s - (3168 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s - (1280 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (1066 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s * s - (2608 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s - (768 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (446 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s * s - (960 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s - (128 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (84 : K) * c₁ * c₁ * c₁ * c₁ * s * s - (176 : K) * c₁ * c₁ * c₁ * c₁ * s - (32 : K) * c₁ * c₁ * c₁ * c₁)) / ((36 : K) * s * c₂ * c₂ * c₂ * ((v₁ : K) - ((2 : K) * (v₂ : K)) - (1 : K)) * ((v₁ : K) - ((2 : K) * (v₂ : K)) - (1 : K)) * ((v₁ : K) - ((2 : K) * (v₂ : K)) - (1 : K))))]⟩,
       ⟨1, 0, [(((-c₁ * c₁)) / (c₂ * c₂))]⟩,
       ⟨3, 0, [((((16 : K) * c₁ * c₁)) / ((9 : K) * s * c₂ * c₂ * c₂ * ((v₁ : K) - ((2 : K) * (v₂ : K)) - (1 : K)))), ((((6 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * s + (32 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ - (44 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * s - (112 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ - (26 : K) * (v₁ : K) * c₁ * c₁ * c₁ * s - (32 : K) * (v₁ : K) * c₁ * c₁ * c₁ + (64 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * s + (96 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ + (84 : K) * (v₂ : K) * c₁ * c₁ * c₁ * s + (80 : K) * (v₂ : K) * c₁ * c₁ * c₁ + (32 : K) * c₁ * c₁ * c₁ * s + (32 : K) * c₁ * c₁ * c₁)) / ((9 : K) * s * c₂ * c₂ * c₂ * ((v₁ : K) - ((2 : K) * (v₂ : K)) - (1 : K)) * ((v₁ : K) - ((2 : K) * (v₂ : K)) - (1 : K)))), ((((3 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * s * s + (48 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * s + (192 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ - (54 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s * s - (520 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s - (1216 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (42 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * s * s - (280 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * s - (352 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ + (302 : K) * (v₁ : K) * (v₁ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s * s + (1888 : K) * (v₁ : K) * (v₁ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s + (2816 : K) * (v₁ : K) * (v₁ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (386 : K) * (v₁ : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s * s + (1936 : K) * (v₁ : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s + (1664 : K) * (v₁ : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (99 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * s * s + (576 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * s + (416 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ - (656 : K) * (v₁ : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s * s - (2848 : K) * (v₁ : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s - (2816 : K) * (v₁ : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (1200 : K) * (v₁ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s * s - (4336 : K) * (v₁ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s - (2560 : K) * (v₁ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (658 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s * s - (2344 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s - (1088 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (108 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * s * s - (328 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * s - (32 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ + (488 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s * s + (1536 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s + (1024 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (1192 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s * s + (3168 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s + (1280 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (1066 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s * s + (2608 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s + (768 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (446 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s * s + (960 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s + (128 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (84 : K) * c₁ * c₁ * c₁ * c₁ * s * s + (176 : K) * c₁ * c₁ * c₁ * c₁ * s + (32 : K) * c₁ * c₁ * c₁ * c₁)) / ((36 : K) * s * c₂ * c₂ * c₂ * ((v₁ : K) - ((2 : K) * (v₂ : K)) - (1 : K)) * ((v₁ : K) - ((2 : K) * (v₂ : K)) - (1 : K)) * ((v₁ : K) - ((2 : K) * (v₂ : K)) - (1 : K))))]⟩,
       ⟨1, 2, [((((16 : K) * c₁ * c₁ * c₁ * c₁)) / ((3 : K) * s * c₂ * c₂ * c₂ * c₂ * c₂ * ((v₁ : K) - ((2 : K) * (v₂ : K)) - (1 : K))))]⟩,
       ⟨1, 2, [((((16 : K) * c₁ * c₁ * c₁ * c₁)) / ((3 : K) * s * c₂ * c₂ * c₂ * c₂ * c₂ * ((v₁ : K) - ((2 : K) * (v₂ : K)) - (1 : K))))]⟩,
       ⟨1, 3, [(((-(5 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s + (4 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (5 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s - (4 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / ((3 : K) * c₂ * c₂ * c₂ * c₂ * ((v₁ : K) - ((2 : K) * (v₂ : K)) - (1 : K))))]⟩,
       ⟨2, 1, [(((-(8 : K) * c₁ * c₁)) / ((3 : K) * s * c₂ * c₂ * c₂ * ((v₁ : K) - ((2 : K) * (v₂ : K)) - (1 : K)))), ((((9 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * s + (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₂ * s - (16 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₂ - (36 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s + (6 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂ * s + (56 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂ - (18 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * s + (5 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₂ * s + (16 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₂ + (36 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s - (16 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂ * s - (48 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂ + (36 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s - (26 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂ * s - (40 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂ + (9 : K) * c₁ * c₁ * c₁ * c₁ * s - (12 : K) * c₁ * c₁ * c₁ * c₂ * s - (16 : K) * c₁ * c₁ * c₁ * c₂)) / ((3 : K) * s * c₂ * c₂ * c₂ * c₂ * ((v₁ : K) - ((2 : K) * (v₂ : K)) - (1 : K)) * ((v₁ : K) - ((2 : K) * (v₂ : K)) - (1 : K))))]⟩,
       ⟨1, 2, [((((3 : K) * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 0, [(-(1 : K))]⟩,
       ⟨1, 1, [((((5 : K) * (v₁ : K) * c₁ * c₂ * s * s - (4 : K) * (v₁ : K) * c₁ * c₂ * s - (5 : K) * (v₂ : K) * c₁ * c₂ * s * s + (4 : K) * (v₂ : K) * c₁ * c₂ * s)) / ((16 : K)))]⟩,
       ⟨1, 0, [(((-(9 : K) * (v₁ : K) * c₂ * s + (18 : K) * (v₂ : K) * c₂ * s + (9 : K) * c₂ * s)) / ((16 : K)))]⟩,
       ⟨1, 0, [(-(1 : K))]⟩,
       ⟨1, -1, [(((16 : K)) / (((v₁ : K) - (v₂ : K)) * c₁ * c₂ * s * (((5 : K) * s) - (4 : K))))]⟩,
       ⟨1, 0, [(((-(16 : K))) / ((9 : K) * c₂ * s * ((v₁ : K) - ((2 : K) * (v₂ : K)) - (1 : K))))]⟩,
       ⟨⟨1, 0, [(-(1 : K))]⟩, ⟨1, -2, [(((8 : K)) / (((v₁ : K) - (v₂ : K)) * c₁ * s * (((5 : K) * s) - (4 : K))))]⟩, ⟨1, 2, [((((3 : K) * c₁)) / (c₂ * c₂))]⟩, ⟨1, 0, [(((-(24 : K))) / (((v₁ : K) - (v₂ : K)) * s * c₂ * c₂ * (((5 : K) * s) - (4 : K))))]⟩⟩,
       ⟨⟨1, 0, [(-(1 : K))]⟩, ⟨1, -2, [((((16 : K) * c₂ * c₂)) / ((9 : K) * c₁ * c₁ * s * s * ((v₁ : K) - ((2 : K) * (v₂ : K)) - (1 : K))))]⟩, ⟨1, 2, [(((c₁ * c₁ * s)) / (c₂ * c₂ * c₂))]⟩, ⟨1, 0, [(((-(16 : K))) / ((9 : K) * c₂ * s * ((v₁ : K) - ((2 : K) * (v₂ : K)) - (1 : K))))]⟩⟩,
       ⟨⟨1, 1, [((((5 : K) * (v₁ : K) * c₁ * c₂ * s * s - (4 : K) * (v₁ : K) * c₁ * c₂ * s - (5 : K) * (v₂ : K) * c₁ * c₂ * s * s + (4 : K) * (v₂ : K) * c₁ * c₂ * s)) / ((16 : K)))]⟩, ⟨1, 1, [(((-(5 : K) * (v₁ : K) * c₁ * c₂ * s + (4 : K) * (v₁ : K) * c₁ * c₂ + (5 : K) * (v₂ : K) * c₁ * c₂ * s - (4 : K) * (v₂ : K) * c₁ * c₂)) / ((9 : K) * ((v₁ : K) - ((2 : K) * (v₂ : K)) - (1 : K))))]⟩, ⟨1, 0, [((((9 : K) * (v₁ : K) * c₁ * s - (18 : K) * (v₂ : K) * c₁ * s - (9 : K) * c₁ * s)) / ((16 : K) * c₂))]⟩, ⟨1, 0, [(((-c₁)) / (c₂))]⟩⟩⟩ := by
  dsimp (config := { zeta := true, beta := true, iota := true, proj := true }) only [B1StepStgCond]
  try generalize h__d4 : (((15 : K) * s * (v₁ : K)) - ((24 : K) * s * (v₂ : K)) - ((9 : K) * s) - ((8 : K) * (v₁ : K)) + ((8 : K) * (v₂ : K))) = d__4 at *
  try generalize h__d5 : (((3 : K) * s * (v₁ : K)) - ((6 : K) * s * (v₂ : K)) - ((3 : K) * s) - ((32 : K) * (v₁ : K)) - (32 : K)) = d__5 at *
  try generalize h__d1 : ((v₁ : K) - ((2 : K) * (v₂ : K)) - (1 : K)) = d__1 at *
  try generalize h__d6 : (((5 : K) * s) - (4 : K)) = d__6 at *
  try generalize h__d2 : ((v₁ : K) - (v₂ : K)) = d__2 at *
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
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero ((by norm_num : (8 : K) ≠ 0)) (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (3 : K) ≠ 0)) hs) hs) hv_nz1))⟩, by b1_jp,
      (by b1_om), by b1_jp⟩,
     ⟨⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-8 : K) ≠ 0)) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (3 : K) ≠ 0)) hs) hc2) hc2) hc2) hv_nz1)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-8 : K) ≠ 0)) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (3 : K) ≠ 0)) hs) hc2) hc2) hc2) hv_nz1)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-8 : K) ≠ 0)) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (3 : K) ≠ 0)) hs) hc2) hc2) hc2) hv_nz1)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero ((by norm_num : (-3 : K) ≠ 0)) hc1) (mul_ne_zero ((by norm_num : (2 : K) ≠ 0)) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero ((by norm_num : (-3 : K) ≠ 0)) hc1) (mul_ne_zero ((by norm_num : (2 : K) ≠ 0)) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      by b1_jp,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero ((by norm_num : (16 : K) ≠ 0)) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (9 : K) ≠ 0)) hs) hc2) hc2) hv_nz1)), by b1_om, by b1_om, by b1_eq⟩⟩,
     ⟨by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev⟩,
     ⟨by b1_jp, (by b1_om), by b1_jp, by b1_jp,
      by b1_jp, (by b1_om), by b1_jp,
      by b1_jp, by b1_jp, (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_zto, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-1 : K) ≠ 0)) hv_nz2) hc1) hc1) hc1) hc1) hc1) hs_nz3) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (3 : K) ≠ 0)) hc2) hc2) hc2) hc2) hv_nz1))⟩, by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-8 : K) ≠ 0)) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (3 : K) ≠ 0)) hs) hc2) hc2) hc2) hv_nz1))⟩, by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_zto, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (3 : K) ≠ 0)) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2) hc2))⟩, by b1_jp⟩,
     ⟨⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-16 : K) ≠ 0)) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (3 : K) ≠ 0)) hs) hc2) hc2) hc2) hc2) hc2) hv_nz1)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-16 : K) ≠ 0)) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (3 : K) ≠ 0)) hs) hc2) hc2) hc2) hc2) hc2) hv_nz1)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-16 : K) ≠ 0)) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (3 : K) ≠ 0)) hs) hc2) hc2) hc2) hc2) hc2) hv_nz1)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (by norm_num : (-1 : K) ≠ 0), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hv_nz2) hc1) hc2) hs) hs_nz3) ((by norm_num : (16 : K) ≠ 0))), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-9 : K) ≠ 0)) hc2) hs) hv_nz1) ((by norm_num : (16 : K) ≠ 0))), by b1_om, by b1_om, by b1_eq⟩,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp⟩⟩

set_option linter.unusedVariables false in
set_option maxHeartbeats 2400000 in
private theorem c1b_Bm_eq1_s1b_L3_cond {K : Type u} [Field K] [CharZero K]
    (v₁ v₂ v₃ : ℤ) {c₁ c₂ s : K}
    (hc1 : c₁ ≠ 0) (hc2 : c₂ ≠ 0) (hs : s ≠ 0)
    (hv2 : v₂ ≤ -2)
    (hv3 : v₃ = v₁ - v₂)
    (hneq : v₁ ≠ v₂)
    (hd3 : v₁ - 2 * v₂ - 1 ≠ 0)
    (hv1ne : v₁ ≠ -1)
    (hv_nz1 : ((v₁ : K) - ((2 : K) * (v₂ : K)) - (1 : K)) ≠ 0)
    (hv_nz2 : ((v₁ : K) - (v₂ : K)) ≠ 0)
    (hv_nz3 : ((v₁ : K) + (1 : K)) ≠ 0)
    (hs_nz1 : (((15 : K) * s * (v₁ : K)) - ((24 : K) * s * (v₂ : K)) - ((9 : K) * s) - ((8 : K) * (v₁ : K)) + ((8 : K) * (v₂ : K))) ≠ 0)
    (hs_nz2 : (((3 : K) * s * (v₁ : K)) - ((6 : K) * s * (v₂ : K)) - ((3 : K) * s) - ((32 : K) * (v₁ : K)) - (32 : K)) ≠ 0)
    (hs_nz3 : (((5 : K) * s) - (4 : K)) ≠ 0) :
    B1StepStgCond ⟨.XE (.TL), .XR, .XE (.TL), .XL, .XL, .XE (.TR), .XL, .XL, .XE (.TL), .XE (.TE 0), .XL, .XR, .XE (.TR), .XR, .XE (.TE 0), .XR⟩ (v₁) (v₂) (v₁ - v₂) (c₁) c₂
      ⟨(-v₃), (v₁ - v₃ + 1), (-v₂), (v₁ - v₂)⟩ ⟨(-v₃), (2 * v₁ - 2 * v₃ + 2), (-v₂), (2 * v₁ - v₂ - v₃ + 1)⟩ ⟨(v₂ - v₃ + 1), (v₂ + 1), 1, v₃⟩
      ⟨⟨1, 0, [(((-(1 : K))) / ((2 : K)))]⟩, ⟨1, 0, [((c₁) / ((3 : K)))]⟩, ⟨1, 0, [(((1 : K)) / (c₂))]⟩, ⟨1, 0, [(((-(2 : K) * c₁)) / ((3 : K) * c₂))]⟩⟩
      ⟨⟨1, 0, [(-(1 : K))]⟩, ⟨1, -1, [(((-(3 : K) * c₁)) / ((16 : K)))]⟩, ⟨1, 1, [(((-(3 : K) * (v₁ : K) * c₁ * s + (6 : K) * (v₂ : K) * c₁ * s + (3 : K) * c₁ * s)) / ((4 : K) * c₂))]⟩, ⟨1, 0, [(((-(9 : K) * (v₁ : K) * c₁ * c₁ * s + (18 : K) * (v₂ : K) * c₁ * c₁ * s + (9 : K) * c₁ * c₁ * s)) / ((64 : K) * c₂))]⟩⟩
      ⟨⟨1, 1, [((((5 : K) * (v₁ : K) * c₁ * c₂ * s * s - (4 : K) * (v₁ : K) * c₁ * c₂ * s - (5 : K) * (v₂ : K) * c₁ * c₂ * s * s + (4 : K) * (v₂ : K) * c₁ * c₂ * s)) / ((16 : K)))]⟩, ⟨1, 1, [(((-(5 : K) * (v₁ : K) * c₁ * c₂ * s + (4 : K) * (v₁ : K) * c₁ * c₂ + (5 : K) * (v₂ : K) * c₁ * c₂ * s - (4 : K) * (v₂ : K) * c₁ * c₂)) / ((9 : K) * ((v₁ : K) - ((2 : K) * (v₂ : K)) - (1 : K))))]⟩, ⟨1, 0, [((((9 : K) * (v₁ : K) * c₁ * s - (18 : K) * (v₂ : K) * c₁ * s - (9 : K) * c₁ * s)) / ((16 : K) * c₂))]⟩, ⟨1, 0, [(((-c₁)) / (c₂))]⟩⟩
      ⟨(-v₃), (v₁ - v₂ - v₃), 1, (v₁ - v₂)⟩ ⟨(-v₃), (v₁ - v₃ + 1), (-v₂), (v₁ - v₂)⟩ ⟨(v₂ - v₃ + 1), (v₁ + v₂ - v₃ + 2), 1, (v₁ + 1)⟩
      ⟨⟨1, 0, [((c₁) / ((3 : K) * c₂))]⟩,
       ⟨1, 0, [((((9 : K) * (v₁ : K) * c₁ * c₁ * s - (18 : K) * (v₂ : K) * c₁ * c₁ * s - (9 : K) * c₁ * c₁ * s)) / ((64 : K) * c₂))]⟩,
       ⟨1, 1, [(((-(5 : K) * (v₁ : K) * c₁ * c₁ * s * s + (4 : K) * (v₁ : K) * c₁ * c₁ * s + (5 : K) * (v₂ : K) * c₁ * c₁ * s * s - (4 : K) * (v₂ : K) * c₁ * c₁ * s)) / ((16 : K)))]⟩,
       ⟨1, 0, [(((1 : K)) / ((2 : K)))]⟩,
       ⟨1, 1, [((((5 : K) * (v₁ : K) * c₁ * s * s - (4 : K) * (v₁ : K) * c₁ * s - (5 : K) * (v₂ : K) * c₁ * s * s + (4 : K) * (v₂ : K) * c₁ * s)) / ((16 : K)))]⟩,
       ⟨1, 1, [(((-(3 : K) * (v₁ : K) * c₁ * c₁ * s + (6 : K) * (v₂ : K) * c₁ * c₁ * s + (3 : K) * c₁ * c₁ * s)) / ((8 : K) * c₂ * c₂))]⟩,
       ⟨1, 0, [(((-(3 : K) * (v₁ : K) * c₁ * c₁ * s + (6 : K) * (v₂ : K) * c₁ * c₁ * s + (3 : K) * c₁ * c₁ * s)) / ((8 : K) * c₂ * c₂))]⟩,
       ⟨1, 0, [((((9 : K) * (v₁ : K) * c₁ * c₁ * c₁ * s - (18 : K) * (v₂ : K) * c₁ * c₁ * c₁ * s - (9 : K) * c₁ * c₁ * c₁ * s)) / ((64 : K) * c₂ * c₂))]⟩,
       ⟨1, 1, [(((-(5 : K) * (v₁ : K) * c₁ * c₁ * s * s + (4 : K) * (v₁ : K) * c₁ * c₁ * s + (5 : K) * (v₂ : K) * c₁ * c₁ * s * s - (4 : K) * (v₂ : K) * c₁ * c₁ * s)) / ((48 : K)))]⟩,
       ⟨1, 1, [(((-(15 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s + (12 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s + (45 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s - (36 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s + (15 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s - (12 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (30 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s + (24 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (15 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s + (12 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s)) / ((512 : K) * c₂ * c₂))]⟩,
       ⟨1, 0, [(((-(3 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * s + (6 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s + (3 : K) * c₁ * c₁ * c₁ * c₁ * s)) / ((64 : K) * c₂ * c₂))]⟩,
       ⟨1, 1, [((((5 : K) * (v₁ : K) * c₁ * c₁ * c₁ * s * s - (4 : K) * (v₁ : K) * c₁ * c₁ * c₁ * s - (5 : K) * (v₂ : K) * c₁ * c₁ * c₁ * s * s + (4 : K) * (v₂ : K) * c₁ * c₁ * c₁ * s)) / ((128 : K)))]⟩,
       ⟨1, 0, [(((-(5 : K) * (v₁ : K) * c₁ * c₁ * c₁ * s * s + (4 : K) * (v₁ : K) * c₁ * c₁ * c₁ * s + (5 : K) * (v₂ : K) * c₁ * c₁ * c₁ * s * s - (4 : K) * (v₂ : K) * c₁ * c₁ * c₁ * s)) / ((128 : K)))]⟩,
       ⟨1, 1, [(((-(15 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s + (12 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s + (45 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s - (36 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s + (15 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s - (12 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (30 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s + (24 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (15 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s + (12 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s)) / ((1024 : K) * c₂ * c₂))]⟩,
       ⟨1, 0, [(((-c₁)) / ((3 : K)))]⟩,
       ⟨1, 1, [(((-(5 : K) * (v₁ : K) * c₁ * c₁ * s * s + (4 : K) * (v₁ : K) * c₁ * c₁ * s + (5 : K) * (v₂ : K) * c₁ * c₁ * s * s - (4 : K) * (v₂ : K) * c₁ * c₁ * s)) / ((24 : K)))]⟩,
       ⟨1, -1, [(((-(8 : K) * c₂ * c₂)) / ((3 : K) * s * c₁ * c₁ * ((v₁ : K) - ((2 : K) * (v₂ : K)) - (1 : K))))]⟩,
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
       ⟨1, 1, [((((5 : K) * (v₁ : K) * c₁ * c₁ * s * s - (4 : K) * (v₁ : K) * c₁ * c₁ * s - (5 : K) * (v₂ : K) * c₁ * c₁ * s * s + (4 : K) * (v₂ : K) * c₁ * c₁ * s)) / ((16 : K)))]⟩,
       ⟨1, 1, [((((5 : K) * (v₁ : K) * c₁ * c₂ * s * s - (4 : K) * (v₁ : K) * c₁ * c₂ * s - (5 : K) * (v₂ : K) * c₁ * c₂ * s * s + (4 : K) * (v₂ : K) * c₁ * c₂ * s)) / ((16 : K)))]⟩,
       ⟨1, 2, [((((25 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₂ * s * s * s * s - (40 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₂ * s * s * s + (16 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₂ * s * s - (50 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂ * s * s * s * s + (80 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂ * s * s * s - (32 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂ * s * s + (25 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂ * s * s * s * s - (40 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂ * s * s * s + (16 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂ * s * s)) / ((384 : K)))]⟩,
       ⟨1, 1, [(((-(3 : K) * (v₁ : K) * c₁ * c₁ * c₁ * s + (6 : K) * (v₂ : K) * c₁ * c₁ * c₁ * s + (3 : K) * c₁ * c₁ * c₁ * s)) / ((8 : K) * c₂ * c₂))]⟩,
       ⟨1, 0, [(1 : K)]⟩,
       ⟨1, 0, [((((9 : K) * (v₁ : K) * c₁ * c₁ * c₁ * s - (18 : K) * (v₂ : K) * c₁ * c₁ * c₁ * s - (9 : K) * c₁ * c₁ * c₁ * s)) / ((64 : K) * c₂ * c₂))]⟩,
       ⟨1, 0, [(((-(27 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s + (108 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s + (54 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (108 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (108 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (27 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s)) / ((512 : K) * c₂ * c₂ * c₂))]⟩,
       ⟨1, 0, [(((-(15 : K) * (v₁ : K) * c₁ * c₁ * c₁ * s + (30 : K) * (v₂ : K) * c₁ * c₁ * c₁ * s + (15 : K) * c₁ * c₁ * c₁ * s)) / ((64 : K) * c₂ * c₂))]⟩,
       ⟨1, 0, [((((27 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (108 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (54 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s + (108 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s + (108 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s + (27 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s)) / ((512 : K) * c₂ * c₂ * c₂))]⟩,
       ⟨1, 1, [(((-(135 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s + (108 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s + (675 : K) * (v₁ : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s - (540 : K) * (v₁ : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s + (270 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s - (216 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s - (1080 : K) * (v₁ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s + (864 : K) * (v₁ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s - (810 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s + (648 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s - (135 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s + (108 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s + (540 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s - (432 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s + (540 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s - (432 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s + (135 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s - (108 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s)) / ((8192 : K) * c₂ * c₂ * c₂))]⟩,
       ⟨1, 1, [(((-(135 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s + (108 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s + (675 : K) * (v₁ : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s - (540 : K) * (v₁ : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s + (270 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s - (216 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s - (1080 : K) * (v₁ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s + (864 : K) * (v₁ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s - (810 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s + (648 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s - (135 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s + (108 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s + (540 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s - (432 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s + (540 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s - (432 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s + (135 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s - (108 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s)) / ((8192 : K) * c₂ * c₂ * c₂))]⟩,
       ⟨1, 2, [((((225 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s * s * s - (360 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s * s + (144 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s - (1350 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s * s * s + (2160 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s * s - (864 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s - (450 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s * s * s + (720 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s * s - (288 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s + (2925 : K) * (v₁ : K) * (v₁ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s * s * s - (4680 : K) * (v₁ : K) * (v₁ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s * s + (1872 : K) * (v₁ : K) * (v₁ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s + (1800 : K) * (v₁ : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s * s * s - (2880 : K) * (v₁ : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s * s + (1152 : K) * (v₁ : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s + (225 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s * s * s - (360 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s * s + (144 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s - (2700 : K) * (v₁ : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s * s * s + (4320 : K) * (v₁ : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s * s - (1728 : K) * (v₁ : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s - (2250 : K) * (v₁ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s * s * s + (3600 : K) * (v₁ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s * s - (1440 : K) * (v₁ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s - (450 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s * s * s + (720 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s * s - (288 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s + (900 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s * s * s - (1440 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s * s + (576 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s + (900 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s * s * s - (1440 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s * s + (576 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s + (225 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s * s * s - (360 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s * s + (144 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s)) / ((65536 : K) * c₂ * c₂))]⟩,
       ⟨1, 1, [(((-(105 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s + (84 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s + (315 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s - (252 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s + (105 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s - (84 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (210 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s + (168 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (105 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s + (84 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s)) / ((1024 : K) * c₂ * c₂))]⟩,
       ⟨1, 2, [((((75 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s * s - (120 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s + (48 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s - (300 : K) * (v₁ : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s * s + (480 : K) * (v₁ : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s - (192 : K) * (v₁ : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s - (75 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s * s + (120 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s - (48 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s + (375 : K) * (v₁ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s * s - (600 : K) * (v₁ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s + (240 : K) * (v₁ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s + (150 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s * s - (240 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s + (96 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s - (150 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s * s + (240 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s - (96 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s - (75 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s * s + (120 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s - (48 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s)) / ((8192 : K) * c₂))]⟩,
       ⟨1, 0, [(-(1 : K))]⟩,
       ⟨1, 1, [((((5 : K) * (v₁ : K) * c₁ * c₂ * s * s - (4 : K) * (v₁ : K) * c₁ * c₂ * s - (5 : K) * (v₂ : K) * c₁ * c₂ * s * s + (4 : K) * (v₂ : K) * c₁ * c₂ * s)) / ((24 : K)))]⟩,
       ⟨1, 1, [((((5 : K) * (v₁ : K) * c₂ * c₂ * s - (4 : K) * (v₁ : K) * c₂ * c₂ - (5 : K) * (v₂ : K) * c₂ * c₂ * s + (4 : K) * (v₂ : K) * c₂ * c₂)) / ((9 : K) * c₁ * ((v₁ : K) - ((2 : K) * (v₂ : K)) - (1 : K))))]⟩,
       ⟨1, 0, [(-(1 : K))]⟩,
       ⟨1, -1, [(((24 : K)) / (((v₁ : K) - (v₂ : K)) * c₁ * c₂ * s * (((5 : K) * s) - (4 : K))))]⟩,
       ⟨1, -1, [((((9 : K) * (v₁ : K) * c₁ - (18 : K) * (v₂ : K) * c₁ - (9 : K) * c₁)) / (((v₁ : K) - (v₂ : K)) * c₂ * c₂ * (((5 : K) * s) - (4 : K))))]⟩,
       ⟨⟨1, 0, [(((-(1 : K))) / ((2 : K)))]⟩, ⟨1, -1, [(((-(8 : K))) / (((v₁ : K) - (v₂ : K)) * c₂ * s * (((5 : K) * s) - (4 : K))))]⟩, ⟨1, 1, [(((-(5 : K) * (v₁ : K) * c₁ * s * s + (4 : K) * (v₁ : K) * c₁ * s + (5 : K) * (v₂ : K) * c₁ * s * s - (4 : K) * (v₂ : K) * c₁ * s)) / ((16 : K)))]⟩, ⟨1, 0, [(((-c₁)) / (c₂))]⟩⟩,
       ⟨⟨1, 0, [(-(1 : K))]⟩, ⟨1, -2, [(((24 : K)) / (((v₁ : K) - (v₂ : K)) * c₁ * s * (((5 : K) * s) - (4 : K))))]⟩, ⟨1, 1, [(((-(3 : K) * (v₁ : K) * c₁ * c₁ * s + (6 : K) * (v₂ : K) * c₁ * c₁ * s + (3 : K) * c₁ * c₁ * s)) / ((8 : K) * c₂ * c₂))]⟩, ⟨1, -1, [((((9 : K) * (v₁ : K) * c₁ - (18 : K) * (v₂ : K) * c₁ - (9 : K) * c₁)) / (((v₁ : K) - (v₂ : K)) * c₂ * c₂ * (((5 : K) * s) - (4 : K))))]⟩⟩,
       ⟨⟨1, 1, [((((5 : K) * (v₁ : K) * c₁ * c₂ * s * s - (4 : K) * (v₁ : K) * c₁ * c₂ * s - (5 : K) * (v₂ : K) * c₁ * c₂ * s * s + (4 : K) * (v₂ : K) * c₁ * c₂ * s)) / ((24 : K)))]⟩, ⟨1, 1, [(((-(5 : K) * (v₁ : K) * c₁ * c₁ * c₂ * s * s + (4 : K) * (v₁ : K) * c₁ * c₁ * c₂ * s + (5 : K) * (v₂ : K) * c₁ * c₁ * c₂ * s * s - (4 : K) * (v₂ : K) * c₁ * c₁ * c₂ * s)) / ((64 : K)))]⟩, ⟨1, 1, [(((-(5 : K) * (v₁ : K) * c₁ * s * s + (4 : K) * (v₁ : K) * c₁ * s + (5 : K) * (v₂ : K) * c₁ * s * s - (4 : K) * (v₂ : K) * c₁ * s)) / ((24 : K)))]⟩, ⟨1, 1, [((((5 : K) * (v₁ : K) * c₁ * c₁ * s * s - (4 : K) * (v₁ : K) * c₁ * c₁ * s - (5 : K) * (v₂ : K) * c₁ * c₁ * s * s + (4 : K) * (v₂ : K) * c₁ * c₁ * s)) / ((64 : K)))]⟩⟩⟩ := by
  dsimp (config := { zeta := true, beta := true, iota := true, proj := true }) only [B1StepStgCond]
  try generalize h__d4 : (((15 : K) * s * (v₁ : K)) - ((24 : K) * s * (v₂ : K)) - ((9 : K) * s) - ((8 : K) * (v₁ : K)) + ((8 : K) * (v₂ : K))) = d__4 at *
  try generalize h__d5 : (((3 : K) * s * (v₁ : K)) - ((6 : K) * s * (v₂ : K)) - ((3 : K) * s) - ((32 : K) * (v₁ : K)) - (32 : K)) = d__5 at *
  try generalize h__d1 : ((v₁ : K) - ((2 : K) * (v₂ : K)) - (1 : K)) = d__1 at *
  try generalize h__d6 : (((5 : K) * s) - (4 : K)) = d__6 at *
  try generalize h__d2 : ((v₁ : K) - (v₂ : K)) = d__2 at *
  try generalize h__d3 : ((v₁ : K) + (1 : K)) = d__3 at *
  refine ⟨⟨by omega, by omega, by omega, by omega, by omega, by omega,
      by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
      by omega, by omega, by omega, by omega⟩,
     ⟨by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hv_nz2) hc1) hs) hs_nz3) ((by norm_num : (16 : K) ≠ 0)))⟩, by b1_jp,
      (by b1_om), by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-3 : K) ≠ 0)) hs) hc1) hc1) hv_nz1) (mul_ne_zero (mul_ne_zero ((by norm_num : (8 : K) ≠ 0)) hc2) hc2))⟩, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-1 : K) ≠ 0)) hv_nz2) hs) hc1) hc1) hc1) hs_nz3) ((by norm_num : (128 : K) ≠ 0)))⟩, by b1_jp,
      (by b1_om), by b1_jp⟩,
     ⟨⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-3 : K) ≠ 0)) hv_nz1) hv_nz2) hs) hs) hc1) hc1) hc1) hc1) hc1) hs_nz3) (mul_ne_zero (mul_ne_zero ((by norm_num : (1024 : K) ≠ 0)) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-3 : K) ≠ 0)) hv_nz1) hv_nz2) hs) hs) hc1) hc1) hc1) hc1) hc1) hs_nz3) (mul_ne_zero (mul_ne_zero ((by norm_num : (1024 : K) ≠ 0)) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-3 : K) ≠ 0)) hv_nz1) hv_nz2) hs) hs) hc1) hc1) hc1) hc1) hc1) hs_nz3) (mul_ne_zero (mul_ne_zero ((by norm_num : (1024 : K) ≠ 0)) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-1 : K) ≠ 0)) hv_nz2) hs) hc1) hc1) hs_nz3) ((by norm_num : (48 : K) ≠ 0))), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-1 : K) ≠ 0)) hv_nz2) hs) hc1) hc1) hs_nz3) ((by norm_num : (48 : K) ≠ 0))), by b1_om, by b1_om, by b1_eq⟩,
      by b1_jp,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (9 : K) ≠ 0)) hs) hc1) hc1) hc1) hv_nz1) (mul_ne_zero (mul_ne_zero ((by norm_num : (64 : K) ≠ 0)) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩⟩,
     ⟨by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev⟩,
     ⟨by b1_jp, (by b1_om), by b1_jp, by b1_jp,
      by b1_jp, ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (by norm_num : (1 : K) ≠ 0)⟩, by b1_jp,
      by b1_jp, by b1_jp, ⟨by b1_om, by b1_om, by b1_om, by b1_zto, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-15 : K) ≠ 0)) hs) hc1) hc1) hc1) hv_nz1) (mul_ne_zero (mul_ne_zero ((by norm_num : (64 : K) ≠ 0)) hc2) hc2))⟩, by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-27 : K) ≠ 0)) hv_nz2) hv_nz1) hv_nz1) hs) hs) hs) hc1) hc1) hc1) hc1) hc1) hc1) hc1) hs_nz3) (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (8192 : K) ≠ 0)) hc2) hc2) hc2))⟩, by b1_jp,
      (by b1_om), by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_zto, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-21 : K) ≠ 0)) hv_nz1) hv_nz2) hs) hs) hc1) hc1) hc1) hc1) hc1) hs_nz3) (mul_ne_zero (mul_ne_zero ((by norm_num : (1024 : K) ≠ 0)) hc2) hc2))⟩, by b1_jp,
      (by b1_om), by b1_jp⟩,
     ⟨⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (27 : K) ≠ 0)) hv_nz2) hv_nz1) hv_nz1) hs) hs) hs) hc1) hc1) hc1) hc1) hc1) hc1) hc1) hs_nz3) (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (8192 : K) ≠ 0)) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (27 : K) ≠ 0)) hv_nz2) hv_nz1) hv_nz1) hs) hs) hs) hc1) hc1) hc1) hc1) hc1) hc1) hc1) hs_nz3) (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (8192 : K) ≠ 0)) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (27 : K) ≠ 0)) hv_nz2) hv_nz1) hv_nz1) hs) hs) hs) hc1) hc1) hc1) hc1) hc1) hc1) hc1) hs_nz3) (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (8192 : K) ≠ 0)) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (by norm_num : (-1 : K) ≠ 0), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hv_nz2) hc1) hc2) hs) hs_nz3) ((by norm_num : (24 : K) ≠ 0))), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hv_nz2) hc2) hc2) hs_nz3) (mul_ne_zero (mul_ne_zero ((by norm_num : (9 : K) ≠ 0)) hc1) hv_nz1)), by b1_om, by b1_om, by b1_eq⟩,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp⟩⟩

set_option linter.unusedVariables false in
set_option maxHeartbeats 2400000 in
private theorem c1b_Bm_eq1_s1b_R0_cond {K : Type u} [Field K] [CharZero K]
    (v₁ v₂ v₃ : ℤ) {c₁ c₂ s : K}
    (hc1 : c₁ ≠ 0) (hc2 : c₂ ≠ 0) (hs : s ≠ 0)
    (hv2 : v₂ ≤ -2)
    (hv3 : v₃ = v₁ - v₂)
    (hneq : v₁ ≠ v₂)
    (hd3 : v₁ - 2 * v₂ - 1 ≠ 0)
    (hv1ne : v₁ ≠ -1)
    (hv_nz1 : ((v₁ : K) - ((2 : K) * (v₂ : K)) - (1 : K)) ≠ 0)
    (hv_nz2 : ((v₁ : K) - (v₂ : K)) ≠ 0)
    (hv_nz3 : ((v₁ : K) + (1 : K)) ≠ 0)
    (hs_nz1 : (((15 : K) * s * (v₁ : K)) - ((24 : K) * s * (v₂ : K)) - ((9 : K) * s) - ((8 : K) * (v₁ : K)) + ((8 : K) * (v₂ : K))) ≠ 0)
    (hs_nz2 : (((3 : K) * s * (v₁ : K)) - ((6 : K) * s * (v₂ : K)) - ((3 : K) * s) - ((32 : K) * (v₁ : K)) - (32 : K)) ≠ 0)
    (hs_nz3 : (((5 : K) * s) - (4 : K)) ≠ 0) :
    B1StepStgCond ⟨.XE (.TL), .XR, .XE (.TL), .XL, .XL, .XE (.TR), .XL, .XL, .XL, .XE (.TE 0), .XL, .XR, .XR, .XL, .XE (.TE 0), .XL⟩ (v₁) (v₂) (v₁ - v₂) (c₁) c₂
      ⟨(-v₁ - 1), 0, (-v₂), (v₁ - v₂)⟩ ⟨(-v₁ - 1), 0, (-v₂), (v₁ - v₂)⟩ ⟨(-v₁ - 1), 0, (-v₂), (v₁ - v₂)⟩
      ⟨⟨4, 1, [(2 : K)]⟩, ⟨4, 1, [(-c₁)]⟩, ⟨4, 0, [(((1 : K)) / (c₂))]⟩, ⟨4, 0, [(((-c₁)) / ((2 : K) * c₂))]⟩⟩
      ⟨⟨4, 1, [(3 : K)]⟩, ⟨4, 1, [(((-(3 : K) * c₁)) / ((2 : K)))]⟩, ⟨4, 0, [(((1 : K)) / (c₂))]⟩, ⟨4, 0, [(((-c₁)) / ((2 : K) * c₂))]⟩⟩
      ⟨⟨4, 1, [(3 : K)]⟩, ⟨3, 1, [(-c₁)]⟩, ⟨4, 0, [(((2 : K)) / (c₂))]⟩, ⟨3, 0, [(((-(2 : K) * c₁)) / ((3 : K) * c₂))]⟩⟩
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
       ⟨2, 0, [(1 : K), ((((2 : K) * (v₁ : K) * c₁ - (2 : K) * (v₂ : K) * c₁)) / ((3 : K)))]⟩,
       ⟨2, 0, [c₁, (((-(2 : K) * (v₁ : K) * c₁ * c₁)) / ((3 : K)))]⟩,
       ⟨2, 0, [c₂, (((-(2 : K) * (v₂ : K) * c₁ * c₂)) / ((3 : K)))]⟩,
       ⟨2, 0, [(1 : K), (((-(2 : K) * (v₁ : K) * c₁ + (2 : K) * (v₂ : K) * c₁)) / ((3 : K)))]⟩,
       ⟨2, 1, [((((3 : K) * c₁)) / (c₂)), (((-(2 : K) * (v₁ : K) * c₁ * c₁ - (2 : K) * c₁ * c₁)) / (c₂))]⟩,
       ⟨1, 1, [(3 : K)]⟩,
       ⟨1, 2, [((((9 : K) * c₁)) / ((2 : K) * c₂))]⟩,
       ⟨1, 1, [(((-(4 : K) * c₁ * c₁)) / ((3 : K) * c₂ * c₂))]⟩,
       ⟨2, 0, [(1 : K)]⟩,
       ⟨2, 0, [(((c₁ * c₁)) / ((3 : K) * c₂ * c₂)), (((-(2 : K) * (v₁ : K) * c₁ * c₁ * c₁ + (2 : K) * (v₂ : K) * c₁ * c₁ * c₁)) / ((9 : K) * c₂ * c₂))]⟩,
       ⟨2, 0, [(((-c₁ * c₁ * c₁)) / ((3 : K) * c₂ * c₂ * c₂)), ((((2 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (2 : K) * c₁ * c₁ * c₁ * c₁)) / ((9 : K) * c₂ * c₂ * c₂))]⟩,
       ⟨2, 0, [(((-(2 : K) * c₁ * c₁)) / ((3 : K) * c₂ * c₂)), ((((2 : K) * (v₁ : K) * c₁ * c₁ * c₁ + (2 : K) * c₁ * c₁ * c₁)) / ((3 : K) * c₂ * c₂))]⟩,
       ⟨2, 0, [(((c₁ * c₁ * c₁)) / ((3 : K) * c₂ * c₂ * c₂)), (((-(2 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (2 : K) * c₁ * c₁ * c₁ * c₁)) / ((9 : K) * c₂ * c₂ * c₂))]⟩,
       ⟨2, 1, [(((-c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂ * c₂)), ((((4 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (4 : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / ((3 : K) * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨2, 1, [(((-c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂ * c₂)), ((((2 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (2 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (4 : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / ((3 : K) * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨2, 1, [(((-c₁ * c₁ * c₁ * c₁)) / ((2 : K) * c₂ * c₂ * c₂ * c₂)), ((((v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + c₁ * c₁ * c₁ * c₁ * c₁)) / ((3 : K) * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨2, 1, [(((-(5 : K) * c₁ * c₁ * c₁)) / ((2 : K) * c₂ * c₂ * c₂)), ((((7 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ + (3 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (10 : K) * c₁ * c₁ * c₁ * c₁)) / ((3 : K) * c₂ * c₂ * c₂))]⟩,
       ⟨2, 1, [(((-(5 : K) * c₁ * c₁ * c₁)) / ((2 : K) * c₂ * c₂ * c₂)), ((((7 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ + (3 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (10 : K) * c₁ * c₁ * c₁ * c₁)) / ((3 : K) * c₂ * c₂ * c₂))]⟩,
       ⟨2, 0, [(-(1 : K)), ((((2 : K) * (v₁ : K) * c₁ - (2 : K) * (v₂ : K) * c₁)) / ((3 : K)))]⟩,
       ⟨2, 0, [(((-(1 : K))) / ((2 : K))), (((-(v₂ : K) * c₁ - c₁)) / ((3 : K)))]⟩,
       ⟨2, 0, [(((-(5 : K) * c₂)) / ((2 : K) * c₁)), ((((7 : K) * (v₁ : K) * c₂ - (7 : K) * (v₂ : K) * c₂)) / ((3 : K)))]⟩,
       ⟨2, 0, [(-(1 : K)), (((-(2 : K) * (v₁ : K) * c₁ + (2 : K) * (v₂ : K) * c₁)) / ((3 : K)))]⟩,
       ⟨2, 0, [(-(2 : K)), ((((4 : K) * (v₂ : K) * c₁ + (4 : K) * c₁)) / ((3 : K)))]⟩,
       ⟨2, 0, [(((-(2 : K) * c₁)) / ((5 : K) * c₂)), (((-(28 : K) * (v₁ : K) * c₁ * c₁ + (28 : K) * (v₂ : K) * c₁ * c₁)) / ((75 : K) * c₂))]⟩,
       ⟨⟨2, 2, [(-(6 : K)), (-(4 : K) * (v₁ : K) * c₁ + (4 : K) * (v₂ : K) * c₁)]⟩, ⟨2, 2, [((6 : K) * c₁), (-(4 : K) * (v₂ : K) * c₁ * c₁ - (4 : K) * c₁ * c₁)]⟩, ⟨2, 1, [(((-(3 : K))) / (c₂)), (((-(2 : K) * (v₁ : K) * c₁ + (2 : K) * (v₂ : K) * c₁ + (2 : K) * c₁)) / (c₂))]⟩, ⟨2, 1, [((((3 : K) * c₁)) / (c₂)), (((-(2 : K) * (v₂ : K) * c₁ * c₁ - (2 : K) * c₁ * c₁)) / (c₂))]⟩⟩,
       ⟨⟨2, 0, [(-(1 : K)), ((((2 : K) * (v₁ : K) * c₁ - (2 : K) * (v₂ : K) * c₁)) / ((3 : K)))]⟩, ⟨2, -1, [(((-(3 : K) * c₂)) / ((10 : K))), (((-(2 : K) * (v₁ : K) * c₁ * c₂ + (2 : K) * (v₂ : K) * c₁ * c₂ - (5 : K) * c₁ * c₂)) / ((25 : K)))]⟩, ⟨2, 1, [(((-(4 : K) * c₁)) / ((3 : K) * c₂ * c₂))]⟩, ⟨2, 0, [(((-(2 : K) * c₁)) / ((5 : K) * c₂)), (((-(28 : K) * (v₁ : K) * c₁ * c₁ + (28 : K) * (v₂ : K) * c₁ * c₁)) / ((75 : K) * c₂))]⟩⟩,
       ⟨⟨2, 0, [(((-(1 : K))) / ((2 : K))), (((-(v₂ : K) * c₁ - c₁)) / ((3 : K)))]⟩, ⟨2, 0, [((c₁) / ((6 : K))), ((((v₂ : K) * c₁ * c₁ + c₁ * c₁)) / ((9 : K)))]⟩, ⟨2, 0, [(((5 : K)) / ((2 : K) * c₂)), (((-(7 : K) * (v₁ : K) * c₁ + (7 : K) * (v₂ : K) * c₁ - (5 : K) * c₁)) / ((3 : K) * c₂))]⟩, ⟨2, 0, [(((-(5 : K) * c₁)) / ((6 : K) * c₂)), ((((7 : K) * (v₁ : K) * c₁ * c₁ - (7 : K) * (v₂ : K) * c₁ * c₁)) / ((9 : K) * c₂))]⟩⟩⟩ := by
  dsimp (config := { zeta := true, beta := true, iota := true, proj := true }) only [B1StepStgCond]
  try generalize h__d4 : (((15 : K) * s * (v₁ : K)) - ((24 : K) * s * (v₂ : K)) - ((9 : K) * s) - ((8 : K) * (v₁ : K)) + ((8 : K) * (v₂ : K))) = d__4 at *
  try generalize h__d5 : (((3 : K) * s * (v₁ : K)) - ((6 : K) * s * (v₂ : K)) - ((3 : K) * s) - ((32 : K) * (v₁ : K)) - (32 : K)) = d__5 at *
  try generalize h__d1 : ((v₁ : K) - ((2 : K) * (v₂ : K)) - (1 : K)) = d__1 at *
  try generalize h__d6 : (((5 : K) * s) - (4 : K)) = d__6 at *
  try generalize h__d2 : ((v₁ : K) - (v₂ : K)) = d__2 at *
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
private theorem c1b_Bm_eq1_s1b_R1_cond {K : Type u} [Field K] [CharZero K]
    (v₁ v₂ v₃ : ℤ) {c₁ c₂ s : K}
    (hc1 : c₁ ≠ 0) (hc2 : c₂ ≠ 0) (hs : s ≠ 0)
    (hv2 : v₂ ≤ -2)
    (hv3 : v₃ = v₁ - v₂)
    (hneq : v₁ ≠ v₂)
    (hd3 : v₁ - 2 * v₂ - 1 ≠ 0)
    (hv1ne : v₁ ≠ -1)
    (hv_nz1 : ((v₁ : K) - ((2 : K) * (v₂ : K)) - (1 : K)) ≠ 0)
    (hv_nz2 : ((v₁ : K) - (v₂ : K)) ≠ 0)
    (hv_nz3 : ((v₁ : K) + (1 : K)) ≠ 0)
    (hs_nz1 : (((15 : K) * s * (v₁ : K)) - ((24 : K) * s * (v₂ : K)) - ((9 : K) * s) - ((8 : K) * (v₁ : K)) + ((8 : K) * (v₂ : K))) ≠ 0)
    (hs_nz2 : (((3 : K) * s * (v₁ : K)) - ((6 : K) * s * (v₂ : K)) - ((3 : K) * s) - ((32 : K) * (v₁ : K)) - (32 : K)) ≠ 0)
    (hs_nz3 : (((5 : K) * s) - (4 : K)) ≠ 0) :
    B1StepStgCond ⟨.XE (.TL), .XR, .XE (.TL), .XL, .XL, .XE (.TR), .XL, .XL, .XL, .XE (.TE 0), .XL, .XR, .XR, .XE (.TE 0), .XE (.TE 0), .XE (.TE 0)⟩ (v₁) (v₂) (v₁ - v₂) (c₁) c₂
      ⟨(-v₁ - 1), 0, (-v₂), (v₁ - v₂)⟩ ⟨(-v₁ - 1), 0, (-v₂), (v₁ - v₂)⟩ ⟨(-v₃), (v₁ - v₃ + 1), (-v₂), (v₁ - v₂)⟩
      ⟨⟨4, 1, [s]⟩, ⟨4, 1, [(((-c₁ * s)) / ((3 : K)))]⟩, ⟨4, 0, [(((2 : K)) / (c₂))]⟩, ⟨4, 0, [(((-(2 : K) * c₁)) / ((3 : K) * c₂))]⟩⟩
      ⟨⟨4, 1, [(1 : K)]⟩, ⟨4, 1, [(((-c₁)) / ((4 : K)))]⟩, ⟨4, 0, [(((3 : K)) / (c₂))]⟩, ⟨4, 0, [(((-(3 : K) * c₁)) / ((4 : K) * c₂))]⟩⟩
      ⟨⟨2, 0, [(((-(1 : K))) / ((2 : K))), (((-(v₂ : K) * c₁ - c₁)) / ((3 : K)))]⟩, ⟨2, 0, [((c₁) / ((6 : K))), ((((v₂ : K) * c₁ * c₁ + c₁ * c₁)) / ((9 : K)))]⟩, ⟨2, 0, [(((5 : K)) / ((2 : K) * c₂)), (((-(7 : K) * (v₁ : K) * c₁ + (7 : K) * (v₂ : K) * c₁ - (5 : K) * c₁)) / ((3 : K) * c₂))]⟩, ⟨2, 0, [(((-(5 : K) * c₁)) / ((6 : K) * c₂)), ((((7 : K) * (v₁ : K) * c₁ * c₁ - (7 : K) * (v₂ : K) * c₁ * c₁)) / ((9 : K) * c₂))]⟩⟩
      ⟨(-2 * v₁ + v₃ - 2), (-v₁ + v₃ - 1), (-v₂), (v₁ - v₂)⟩ ⟨(-v₃), (v₁ + v₂ - v₃ + 2), (-2 * v₂ - 1), (v₁ - v₂)⟩ ⟨(-v₃), (v₁ - v₃ + 1), (-v₂), (v₁ - v₂)⟩
      ⟨⟨2, 1, [(((-(2 : K) * c₁ * s)) / ((3 : K) * c₂))]⟩,
       ⟨2, 1, [(((-(3 : K) * c₁)) / ((4 : K) * c₂))]⟩,
       ⟨2, 0, [((((5 : K) * c₁)) / ((12 : K) * c₂)), (((-(7 : K) * (v₁ : K) * c₁ * c₁ + (12 : K) * (v₂ : K) * c₁ * c₁ + (5 : K) * c₁ * c₁)) / ((18 : K) * c₂))]⟩,
       ⟨2, 2, [s]⟩,
       ⟨2, 0, [(((-(1 : K))) / (c₂)), (((-(4 : K) * (v₂ : K) * c₁ + (3 : K) * c₁ * s - (4 : K) * c₁)) / ((6 : K) * c₂))]⟩,
       ⟨2, 1, [(((-(5 : K) * c₁ * s)) / ((2 : K) * c₂ * c₂)), ((((7 : K) * (v₁ : K) * c₁ * c₁ * s - (7 : K) * (v₂ : K) * c₁ * c₁ * s)) / ((3 : K) * c₂ * c₂))]⟩,
       ⟨2, 0, [(((-(5 : K) * c₁)) / ((3 : K) * c₂ * c₂)), ((((28 : K) * (v₁ : K) * c₁ * c₁ - (28 : K) * (v₂ : K) * c₁ * c₁ + (15 : K) * c₁ * c₁ * s + (20 : K) * c₁ * c₁)) / ((18 : K) * c₂ * c₂))]⟩,
       ⟨2, 0, [((((5 : K) * c₁ * c₁)) / ((8 : K) * c₂ * c₂)), (((-(7 : K) * (v₁ : K) * c₁ * c₁ * c₁ + (7 : K) * (v₂ : K) * c₁ * c₁ * c₁)) / ((12 : K) * c₂ * c₂))]⟩,
       ⟨2, 2, [(((c₁ * s)) / ((3 : K) * c₂)), ((((2 : K) * (v₂ : K) * c₁ * c₁ * s + (2 : K) * c₁ * c₁ * s)) / ((9 : K) * c₂))]⟩,
       ⟨2, 0, [((((5 : K) * c₁ * c₁ * c₁)) / ((24 : K) * c₂ * c₂ * c₂)), (((-(7 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ + (12 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (5 : K) * c₁ * c₁ * c₁ * c₁)) / ((36 : K) * c₂ * c₂ * c₂))]⟩,
       ⟨2, 2, [(((-(5 : K) * c₁ * c₁ * c₁ * s)) / ((24 : K) * c₂ * c₂)), ((((7 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * s - (7 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s)) / ((36 : K) * c₂ * c₂))]⟩,
       ⟨2, 2, [(((-c₁ * c₁ * s)) / ((8 : K) * c₂)), (((-(v₂ : K) * c₁ * c₁ * c₁ * s - c₁ * c₁ * c₁ * s)) / ((12 : K) * c₂))]⟩,
       ⟨2, 1, [(((c₁ * c₁)) / ((12 : K) * c₂)), ((((4 : K) * (v₂ : K) * c₁ * c₁ * c₁ + (3 : K) * c₁ * c₁ * c₁ * s + (4 : K) * c₁ * c₁ * c₁)) / ((72 : K) * c₂))]⟩,
       ⟨2, 2, [((((5 : K) * c₁ * c₁ * c₁ * s)) / ((24 : K) * c₂ * c₂ * c₂)), (((-(7 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * s + (12 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s + (5 : K) * c₁ * c₁ * c₁ * c₁ * s)) / ((36 : K) * c₂ * c₂ * c₂))]⟩,
       ⟨2, 2, [(((-c₁ * s)) / ((3 : K)))]⟩,
       ⟨2, 0, [((c₁) / ((3 : K) * c₂)), ((((2 : K) * (v₂ : K) * c₁ * c₁ + (2 : K) * c₁ * c₁)) / ((9 : K) * c₂))]⟩,
       ⟨2, -1, [(((-(2 : K) * c₂ * c₂)) / ((5 : K) * c₁ * s)), (((-(28 : K) * (v₁ : K) * c₂ * c₂ + (28 : K) * (v₂ : K) * c₂ * c₂ - (15 : K) * c₂ * c₂ * s)) / ((75 : K) * s))]⟩,
       ⟨2, 0, [(((-(3 : K) * c₁)) / ((8 : K)))]⟩,
       ⟨2, 0, [(1 : K), (((-c₁ * s)) / ((2 : K)))]⟩,
       ⟨2, 0, [(1 : K), (((c₁ * s)) / ((2 : K)))]⟩,
       ⟨2, 0, [(1 : K), (((-(3 : K) * c₁ * s - (4 : K) * c₁)) / ((6 : K)))]⟩,
       ⟨2, 0, [c₁, (((-(v₁ : K) * c₁ * c₁ * s)) / ((2 : K)))]⟩,
       ⟨2, 0, [c₂, (((-(v₂ : K) * c₁ * c₂ * s)) / ((2 : K)))]⟩,
       ⟨1, 0, [(1 : K)]⟩,
       ⟨1, 0, [c₁]⟩,
       ⟨1, 0, [c₂]⟩,
       ⟨2, 0, [(1 : K), ((((v₁ : K) * c₁ * s - (v₂ : K) * c₁ * s)) / ((2 : K)))]⟩,
       ⟨2, 0, [c₁, (((-(3 : K) * (v₁ : K) * c₁ * c₁ * s - (4 : K) * (v₁ : K) * c₁ * c₁)) / ((6 : K)))]⟩,
       ⟨2, 0, [c₂, (((-(3 : K) * (v₂ : K) * c₁ * c₂ * s - (4 : K) * (v₂ : K) * c₁ * c₂)) / ((6 : K)))]⟩,
       ⟨2, 0, [(1 : K), (((-(3 : K) * (v₁ : K) * c₁ * s - (4 : K) * (v₁ : K) * c₁ + (3 : K) * (v₂ : K) * c₁ * s + (4 : K) * (v₂ : K) * c₁)) / ((6 : K)))]⟩,
       ⟨2, 0, [(((-c₁)) / (c₂)), ((((3 : K) * (v₁ : K) * c₁ * c₁ * s - (4 : K) * (v₂ : K) * c₁ * c₁ + (3 : K) * c₁ * c₁ * s - (4 : K) * c₁ * c₁)) / ((6 : K) * c₂))]⟩,
       ⟨2, 0, [(-(1 : K)), ((((3 : K) * (v₂ : K) * c₁ * s - (4 : K) * (v₂ : K) * c₁ + (3 : K) * c₁ * s - (4 : K) * c₁)) / ((6 : K)))]⟩,
       ⟨2, 0, [((c₁) / ((3 : K) * c₂)), (((-(3 : K) * (v₂ : K) * c₁ * c₁ * s + (8 : K) * (v₂ : K) * c₁ * c₁ - (3 : K) * c₁ * c₁ * s + (8 : K) * c₁ * c₁)) / ((18 : K) * c₂))]⟩,
       ⟨1, 1, [(((-(5 : K) * c₁ * c₁ * s)) / ((2 : K) * c₂ * c₂))]⟩,
       ⟨2, 0, [(1 : K)]⟩,
       ⟨2, 0, [((((5 : K) * c₁ * c₁)) / ((8 : K) * c₂ * c₂)), (((-(5 : K) * (v₁ : K) * c₁ * c₁ * c₁ * s - (16 : K) * (v₁ : K) * c₁ * c₁ * c₁ + (5 : K) * (v₂ : K) * c₁ * c₁ * c₁ * s + (16 : K) * (v₂ : K) * c₁ * c₁ * c₁)) / ((16 : K) * c₂ * c₂))]⟩,
       ⟨2, 0, [(((-(25 : K) * c₁ * c₁ * c₁)) / ((24 : K) * c₂ * c₂ * c₂)), ((((280 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ + (75 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s - (180 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (75 : K) * c₁ * c₁ * c₁ * c₁ * s + (100 : K) * c₁ * c₁ * c₁ * c₁)) / ((144 : K) * c₂ * c₂ * c₂))]⟩,
       ⟨2, 0, [(((-(25 : K) * c₁ * c₁)) / ((24 : K) * c₂ * c₂)), ((((30 : K) * (v₁ : K) * c₁ * c₁ * c₁ * s + (75 : K) * (v₁ : K) * c₁ * c₁ * c₁ - (35 : K) * (v₂ : K) * c₁ * c₁ * c₁ + (30 : K) * c₁ * c₁ * c₁ * s + (40 : K) * c₁ * c₁ * c₁)) / ((36 : K) * c₂ * c₂))]⟩,
       ⟨2, 0, [((((25 : K) * c₁ * c₁ * c₁)) / ((24 : K) * c₂ * c₂ * c₂)), (((-(280 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ - (75 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s + (180 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (75 : K) * c₁ * c₁ * c₁ * c₁ * s - (100 : K) * c₁ * c₁ * c₁ * c₁)) / ((144 : K) * c₂ * c₂ * c₂))]⟩,
       ⟨2, 0, [((((25 : K) * c₁ * c₁ * c₁ * c₁)) / ((24 : K) * c₂ * c₂ * c₂ * c₂)), (((-(140 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (75 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s + (140 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (75 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s)) / ((72 : K) * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨2, 0, [((((25 : K) * c₁ * c₁ * c₁ * c₁)) / ((24 : K) * c₂ * c₂ * c₂ * c₂)), (((-(75 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s - (280 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (75 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s + (280 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (150 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s)) / ((144 : K) * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨2, 0, [((((25 : K) * c₁ * c₁ * c₁ * c₁)) / ((36 : K) * c₂ * c₂ * c₂ * c₂)), ((((75 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s - (560 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (300 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s + (660 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (225 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s + (100 : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / ((432 : K) * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨2, 0, [((((5 : K) * c₁ * c₁ * c₁)) / ((4 : K) * c₂ * c₂ * c₂)), (((-(135 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * s - (348 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ - (60 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s + (308 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (195 : K) * c₁ * c₁ * c₁ * c₁ * s - (40 : K) * c₁ * c₁ * c₁ * c₁)) / ((144 : K) * c₂ * c₂ * c₂))]⟩,
       ⟨2, 0, [((((35 : K) * c₁ * c₁ * c₁)) / ((24 : K) * c₂ * c₂ * c₂)), (((-(45 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * s - (132 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ - (25 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s + (132 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (70 : K) * c₁ * c₁ * c₁ * c₁ * s)) / ((48 : K) * c₂ * c₂ * c₂))]⟩,
       ⟨2, 0, [(-(1 : K)), ((((v₁ : K) * c₁ * s - (v₂ : K) * c₁ * s)) / ((2 : K)))]⟩,
       ⟨2, 0, [(((-(2 : K))) / ((3 : K))), (((-(3 : K) * (v₁ : K) * c₁ * s - (4 : K) * (v₂ : K) * c₁ - (3 : K) * c₁ * s - (4 : K) * c₁)) / ((18 : K)))]⟩,
       ⟨2, 0, [(((-(7 : K) * c₂)) / ((5 : K) * c₁)), ((((135 : K) * (v₁ : K) * c₂ * s + (4 : K) * (v₁ : K) * c₂ - (135 : K) * (v₂ : K) * c₂ * s - (4 : K) * (v₂ : K) * c₂)) / ((150 : K)))]⟩,
       ⟨2, 0, [(-(1 : K)), (((-(v₁ : K) * c₁ * s + (v₂ : K) * c₁ * s)) / ((2 : K)))]⟩,
       ⟨2, 0, [(((-(3 : K))) / ((2 : K))), ((((3 : K) * (v₁ : K) * c₁ * s + (4 : K) * (v₂ : K) * c₁ + (3 : K) * c₁ * s + (4 : K) * c₁)) / ((8 : K)))]⟩,
       ⟨2, 0, [(((-(5 : K) * c₁)) / ((7 : K) * c₂)), (((-(135 : K) * (v₁ : K) * c₁ * c₁ * s - (4 : K) * (v₁ : K) * c₁ * c₁ + (135 : K) * (v₂ : K) * c₁ * c₁ * s + (4 : K) * (v₂ : K) * c₁ * c₁)) / ((294 : K) * c₂))]⟩,
       ⟨⟨2, 2, [(-s), (((-(v₁ : K) * c₁ * s * s + (v₂ : K) * c₁ * s * s)) / ((2 : K)))]⟩, ⟨1, 2, [(((c₁ * s)) / ((2 : K)))]⟩, ⟨1, 0, [(((1 : K)) / (c₂))]⟩, ⟨2, 0, [(((-c₁)) / ((2 : K) * c₂)), ((((3 : K) * (v₁ : K) * c₁ * c₁ * s - (4 : K) * (v₂ : K) * c₁ * c₁ + (3 : K) * c₁ * c₁ * s - (4 : K) * c₁ * c₁)) / ((24 : K) * c₂))]⟩⟩,
       ⟨⟨2, 0, [(-(1 : K)), ((((v₁ : K) * c₁ * s - (v₂ : K) * c₁ * s)) / ((2 : K)))]⟩, ⟨2, -1, [(((-(2 : K) * c₂)) / ((7 : K) * s)), (((-(6 : K) * (v₁ : K) * c₁ * c₂ * s - (40 : K) * (v₁ : K) * c₁ * c₂ + (6 : K) * (v₂ : K) * c₁ * c₂ * s + (40 : K) * (v₂ : K) * c₁ * c₂ - (21 : K) * c₁ * c₂ * s)) / ((147 : K) * s))]⟩, ⟨2, 1, [(((-(5 : K) * c₁ * s)) / ((2 : K) * c₂ * c₂)), ((((7 : K) * (v₁ : K) * c₁ * c₁ * s - (7 : K) * (v₂ : K) * c₁ * c₁ * s)) / ((3 : K) * c₂ * c₂))]⟩, ⟨2, 0, [(((-(5 : K) * c₁)) / ((7 : K) * c₂)), (((-(135 : K) * (v₁ : K) * c₁ * c₁ * s - (4 : K) * (v₁ : K) * c₁ * c₁ + (135 : K) * (v₂ : K) * c₁ * c₁ * s + (4 : K) * (v₂ : K) * c₁ * c₁)) / ((294 : K) * c₂))]⟩⟩,
       ⟨⟨1, 0, [(((-(2 : K))) / ((3 : K)))]⟩, ⟨1, 0, [((c₁) / ((4 : K)))]⟩, ⟨1, 0, [(((7 : K)) / ((3 : K) * c₂))]⟩, ⟨1, 0, [(((-(7 : K) * c₁)) / ((8 : K) * c₂))]⟩⟩⟩ := by
  dsimp (config := { zeta := true, beta := true, iota := true, proj := true }) only [B1StepStgCond]
  try generalize h__d4 : (((15 : K) * s * (v₁ : K)) - ((24 : K) * s * (v₂ : K)) - ((9 : K) * s) - ((8 : K) * (v₁ : K)) + ((8 : K) * (v₂ : K))) = d__4 at *
  try generalize h__d5 : (((3 : K) * s * (v₁ : K)) - ((6 : K) * s * (v₂ : K)) - ((3 : K) * s) - ((32 : K) * (v₁ : K)) - (32 : K)) = d__5 at *
  try generalize h__d1 : ((v₁ : K) - ((2 : K) * (v₂ : K)) - (1 : K)) = d__1 at *
  try generalize h__d6 : (((5 : K) * s) - (4 : K)) = d__6 at *
  try generalize h__d2 : ((v₁ : K) - (v₂ : K)) = d__2 at *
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
set_option maxHeartbeats 2400000 in
private theorem c1b_Bm_eq1_s1b_R2_cond {K : Type u} [Field K] [CharZero K]
    (v₁ v₂ v₃ : ℤ) {c₁ c₂ s : K}
    (hc1 : c₁ ≠ 0) (hc2 : c₂ ≠ 0) (hs : s ≠ 0)
    (hv2 : v₂ ≤ -2)
    (hv3 : v₃ = v₁ - v₂)
    (hneq : v₁ ≠ v₂)
    (hd3 : v₁ - 2 * v₂ - 1 ≠ 0)
    (hv1ne : v₁ ≠ -1)
    (hv_nz1 : ((v₁ : K) - ((2 : K) * (v₂ : K)) - (1 : K)) ≠ 0)
    (hv_nz2 : ((v₁ : K) - (v₂ : K)) ≠ 0)
    (hv_nz3 : ((v₁ : K) + (1 : K)) ≠ 0)
    (hs_nz1 : (((15 : K) * s * (v₁ : K)) - ((24 : K) * s * (v₂ : K)) - ((9 : K) * s) - ((8 : K) * (v₁ : K)) + ((8 : K) * (v₂ : K))) ≠ 0)
    (hs_nz2 : (((3 : K) * s * (v₁ : K)) - ((6 : K) * s * (v₂ : K)) - ((3 : K) * s) - ((32 : K) * (v₁ : K)) - (32 : K)) ≠ 0)
    (hs_nz3 : (((5 : K) * s) - (4 : K)) ≠ 0) :
    B1StepStgCond ⟨.XE (.TL), .XR, .XE (.TL), .XL, .XL, .XE (.TR), .XL, .XL, .XL, .XL, .XL, .XR, .XR, .XE (.TE 0), .XE (.TE 0), .XE (.TE 1)⟩ (v₁) (v₂) (v₁ - v₂) (c₁) c₂
      ⟨(-v₁ - 1), 0, (-v₂), (v₁ - v₂)⟩ ⟨(-v₃), (v₁ + v₂ - v₃ + 2), (-2 * v₂ - 1), (v₁ - v₂)⟩ ⟨(-v₃), (v₁ + v₂ - v₃ + 2), (-2 * v₂ - 1), (v₁ - v₂)⟩
      ⟨⟨4, 1, [(1 : K)]⟩, ⟨4, 1, [(((-c₁)) / ((2 : K)))]⟩, ⟨4, 0, [(((1 : K)) / (c₂))]⟩, ⟨4, 0, [(((-c₁)) / ((2 : K) * c₂))]⟩⟩
      ⟨⟨2, 0, [(-(1 : K)), ((((v₁ : K) * c₁ * s - (v₂ : K) * c₁ * s)) / ((2 : K)))]⟩, ⟨2, -1, [(((-(2 : K) * c₂)) / ((7 : K) * s)), (((-(6 : K) * (v₁ : K) * c₁ * c₂ * s - (40 : K) * (v₁ : K) * c₁ * c₂ + (6 : K) * (v₂ : K) * c₁ * c₂ * s + (40 : K) * (v₂ : K) * c₁ * c₂ - (21 : K) * c₁ * c₂ * s)) / ((147 : K) * s))]⟩, ⟨2, 1, [(((-(5 : K) * c₁ * s)) / ((2 : K) * c₂ * c₂)), ((((7 : K) * (v₁ : K) * c₁ * c₁ * s - (7 : K) * (v₂ : K) * c₁ * c₁ * s)) / ((3 : K) * c₂ * c₂))]⟩, ⟨2, 0, [(((-(5 : K) * c₁)) / ((7 : K) * c₂)), (((-(135 : K) * (v₁ : K) * c₁ * c₁ * s - (4 : K) * (v₁ : K) * c₁ * c₁ + (135 : K) * (v₂ : K) * c₁ * c₁ * s + (4 : K) * (v₂ : K) * c₁ * c₁)) / ((294 : K) * c₂))]⟩⟩
      ⟨⟨2, 0, [(-(1 : K)), ((((2 : K) * (v₁ : K) * c₁ - (2 : K) * (v₂ : K) * c₁)) / ((3 : K)))]⟩, ⟨2, -1, [(((-(3 : K) * c₂)) / ((10 : K))), (((-(2 : K) * (v₁ : K) * c₁ * c₂ + (2 : K) * (v₂ : K) * c₁ * c₂ - (5 : K) * c₁ * c₂)) / ((25 : K)))]⟩, ⟨2, 1, [(((-(4 : K) * c₁)) / ((3 : K) * c₂ * c₂))]⟩, ⟨2, 0, [(((-(2 : K) * c₁)) / ((5 : K) * c₂)), (((-(28 : K) * (v₁ : K) * c₁ * c₁ + (28 : K) * (v₂ : K) * c₁ * c₁)) / ((75 : K) * c₂))]⟩⟩
      ⟨(-v₁ - 1), 0, (-v₂), (v₁ - v₂)⟩ ⟨(-v₃), (v₁ + v₂ - v₃ + 2), (-3 * v₂ - 2), (v₁ - 2 * v₂ - 1)⟩ ⟨(-v₃), (v₁ + v₂ - v₃ + 2), (-v₂), (v₁ + 1)⟩
      ⟨⟨2, 1, [(((-c₁)) / ((2 : K) * c₂))]⟩,
       ⟨2, 0, [((((5 : K) * c₁)) / ((7 : K) * c₂)), ((((15 : K) * (v₁ : K) * c₁ * c₁ * s + (2 : K) * (v₁ : K) * c₁ * c₁ - (15 : K) * (v₂ : K) * c₁ * c₁ * s - (2 : K) * (v₂ : K) * c₁ * c₁)) / ((147 : K) * c₂))]⟩,
       ⟨2, 0, [((((2 : K) * c₁)) / ((5 : K) * c₂)), ((((8 : K) * (v₁ : K) * c₁ * c₁ - (8 : K) * (v₂ : K) * c₁ * c₁)) / ((75 : K) * c₂))]⟩,
       ⟨2, 1, [(-(1 : K)), ((((v₁ : K) * c₁ * s - (v₂ : K) * c₁ * s)) / ((2 : K)))]⟩,
       ⟨2, 0, [(((-(1 : K))) / (c₂)), ((((8 : K) * (v₁ : K) * c₁ - (8 : K) * (v₂ : K) * c₁ + (9 : K) * c₁ * s)) / ((12 : K) * c₂))]⟩,
       ⟨2, 2, [(((c₁ * c₁ * s)) / (c₂ * c₂ * c₂))]⟩,
       ⟨2, 1, [((((2 : K) * c₁ * c₁)) / ((3 : K) * c₂ * c₂ * c₂)), (((-c₁ * c₁ * c₁ * s)) / ((2 : K) * c₂ * c₂ * c₂))]⟩,
       ⟨2, 0, [((((2 : K) * c₁ * c₁)) / ((7 : K) * c₂ * c₂)), ((((27 : K) * (v₁ : K) * c₁ * c₁ * c₁ * s + (40 : K) * (v₁ : K) * c₁ * c₁ * c₁ - (27 : K) * (v₂ : K) * c₁ * c₁ * c₁ * s - (40 : K) * (v₂ : K) * c₁ * c₁ * c₁)) / ((147 : K) * c₂ * c₂))]⟩,
       ⟨2, 1, [(((-c₁)) / ((2 : K) * c₂)), ((((3 : K) * (v₁ : K) * c₁ * c₁ * s + (4 : K) * (v₁ : K) * c₁ * c₁ - (3 : K) * (v₂ : K) * c₁ * c₁ * s - (4 : K) * (v₂ : K) * c₁ * c₁)) / ((12 : K) * c₂))]⟩,
       ⟨2, 0, [(((c₁ * c₁ * c₁)) / ((7 : K) * c₂ * c₂ * c₂)), ((((9 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * s + (4 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ - (9 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s - (4 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁)) / ((98 : K) * c₂ * c₂ * c₂))]⟩,
       ⟨2, 1, [(((c₁ * c₁ * c₁)) / ((7 : K) * c₂ * c₂)), ((((3 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * s + (20 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ - (3 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s - (20 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁)) / ((147 : K) * c₂ * c₂))]⟩,
       ⟨2, 0, [(((-(3 : K) * c₁)) / ((14 : K))), (((-(3 : K) * (v₁ : K) * c₁ * c₁ * s - (6 : K) * (v₁ : K) * c₁ * c₁ + (3 : K) * (v₂ : K) * c₁ * c₁ * s + (6 : K) * (v₂ : K) * c₁ * c₁ - (14 : K) * c₁ * c₁)) / ((98 : K)))]⟩,
       ⟨2, -1, [((c₁) / ((7 : K) * s)), ((((4 : K) * (v₁ : K) * c₁ * c₁ * s + (8 : K) * (v₁ : K) * c₁ * c₁ - (4 : K) * (v₂ : K) * c₁ * c₁ * s - (8 : K) * (v₂ : K) * c₁ * c₁ + (35 : K) * c₁ * c₁ * s)) / ((196 : K) * s))]⟩,
       ⟨2, 1, [(((-c₁ * c₁ * c₁)) / ((7 : K) * c₂ * c₂ * c₂)), (((-(v₁ : K) * c₁ * c₁ * c₁ * c₁ * s - (2 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ + (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s + (2 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁)) / ((49 : K) * c₂ * c₂ * c₂))]⟩,
       ⟨2, 1, [((c₁) / ((2 : K))), (((-(v₁ : K) * c₁ * c₁ * s + (v₂ : K) * c₁ * c₁ * s)) / ((4 : K)))]⟩,
       ⟨2, 0, [((c₁) / ((2 : K) * c₂)), (((-(v₁ : K) * c₁ * c₁ + (v₂ : K) * c₁ * c₁)) / ((3 : K) * c₂))]⟩,
       ⟨2, -2, [(((c₂ * c₂ * c₂)) / (s * c₁ * c₁)), ((((5 : K) * c₂ * c₂ * c₂)) / ((4 : K) * c₁))]⟩,
       ⟨2, -1, [((((3 : K) * c₂)) / ((7 : K))), ((((27 : K) * (v₁ : K) * c₁ * c₂ * s + (40 : K) * (v₁ : K) * c₁ * c₂ - (27 : K) * (v₂ : K) * c₁ * c₂ * s - (40 : K) * (v₂ : K) * c₁ * c₂ + (28 : K) * c₁ * c₂)) / ((98 : K)))]⟩,
       ⟨2, 0, [(1 : K), (((-(3 : K) * c₁ * s)) / ((4 : K)))]⟩,
       ⟨2, 0, [(1 : K), ((((5 : K) * c₁ * s)) / ((4 : K)))]⟩,
       ⟨2, 0, [(1 : K), (((-(9 : K) * c₁ * s + (8 : K) * c₁)) / ((12 : K)))]⟩,
       ⟨2, 0, [c₁, (((-(3 : K) * (v₁ : K) * c₁ * c₁ * s)) / ((4 : K)))]⟩,
       ⟨2, 0, [c₂, (((-(3 : K) * (v₂ : K) * c₁ * c₂ * s)) / ((4 : K)))]⟩,
       ⟨1, 0, [(1 : K)]⟩,
       ⟨1, 0, [c₁]⟩,
       ⟨1, 0, [c₂]⟩,
       ⟨2, 0, [(1 : K), ((((5 : K) * (v₁ : K) * c₁ * s - (5 : K) * (v₂ : K) * c₁ * s)) / ((4 : K)))]⟩,
       ⟨1, 0, [c₁]⟩,
       ⟨2, 0, [c₂, (((-(9 : K) * (v₂ : K) * c₁ * c₂ * s + (8 : K) * (v₂ : K) * c₁ * c₂)) / ((12 : K)))]⟩,
       ⟨2, 0, [(1 : K), (((-(9 : K) * (v₁ : K) * c₁ * s + (8 : K) * (v₁ : K) * c₁ + (9 : K) * (v₂ : K) * c₁ * s - (8 : K) * (v₂ : K) * c₁)) / ((12 : K)))]⟩,
       ⟨2, 0, [(((-c₁)) / (c₂)), ((((9 : K) * (v₁ : K) * c₁ * c₁ * s + (8 : K) * (v₁ : K) * c₁ * c₁ - (8 : K) * (v₂ : K) * c₁ * c₁ + (9 : K) * c₁ * c₁ * s)) / ((12 : K) * c₂))]⟩,
       ⟨2, 0, [(-(1 : K)), ((((8 : K) * (v₁ : K) * c₁ + (9 : K) * (v₂ : K) * c₁ * s - (8 : K) * (v₂ : K) * c₁ + (9 : K) * c₁ * s)) / ((12 : K)))]⟩,
       ⟨2, 0, [((c₁) / ((2 : K) * c₂)), (((-(16 : K) * (v₁ : K) * c₁ * c₁ - (9 : K) * (v₂ : K) * c₁ * c₁ * s + (16 : K) * (v₂ : K) * c₁ * c₁ - (9 : K) * c₁ * c₁ * s)) / ((24 : K) * c₂))]⟩,
       ⟨1, 2, [(((c₁ * c₁ * c₁ * s)) / (c₂ * c₂ * c₂))]⟩,
       ⟨2, 0, [(1 : K)]⟩,
       ⟨2, 0, [((((2 : K) * c₁ * c₁)) / ((7 : K) * c₂ * c₂)), (((-(9 : K) * (v₁ : K) * c₁ * c₁ * c₁ * s + (136 : K) * (v₁ : K) * c₁ * c₁ * c₁ + (9 : K) * (v₂ : K) * c₁ * c₁ * c₁ * s - (136 : K) * (v₂ : K) * c₁ * c₁ * c₁)) / ((294 : K) * c₂ * c₂))]⟩,
       ⟨2, 1, [((((4 : K) * c₁ * c₁ * c₁ * c₁)) / ((21 : K) * c₂ * c₂ * c₂ * c₂)), ((((54 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s + (80 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (117 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s - (24 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (63 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s)) / ((441 : K) * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨2, 0, [((((2 : K) * c₁ * c₁)) / ((7 : K) * c₂ * c₂)), ((((27 : K) * (v₁ : K) * c₁ * c₁ * c₁ * s + (40 : K) * (v₁ : K) * c₁ * c₁ * c₁ - (27 : K) * (v₂ : K) * c₁ * c₁ * c₁ * s - (40 : K) * (v₂ : K) * c₁ * c₁ * c₁)) / ((147 : K) * c₂ * c₂))]⟩,
       ⟨2, 1, [(((-(4 : K) * c₁ * c₁ * c₁ * c₁)) / ((21 : K) * c₂ * c₂ * c₂ * c₂)), (((-(54 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s - (80 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (117 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s + (24 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (63 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s)) / ((441 : K) * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨2, 1, [(((-(4 : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / ((21 : K) * c₂ * c₂ * c₂ * c₂ * c₂)), (((-(96 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s - (24 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (222 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s - (32 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (126 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s)) / ((441 : K) * c₂ * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨2, 1, [(((-(4 : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / ((21 : K) * c₂ * c₂ * c₂ * c₂ * c₂)), ((((9 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s - (24 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (117 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s - (32 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (126 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s)) / ((441 : K) * c₂ * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨2, 1, [(((-(4 : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / ((21 : K) * c₂ * c₂ * c₂ * c₂ * c₂)), (((-(213 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s + (8 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (402 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s - (120 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (189 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s)) / ((882 : K) * c₂ * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨2, 0, [(((-c₁ * c₁ * c₁)) / ((7 : K) * c₂ * c₂ * c₂)), (((-(201 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * s + (32 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ + (327 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s - (32 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (126 : K) * c₁ * c₁ * c₁ * c₁ * s)) / ((588 : K) * c₂ * c₂ * c₂))]⟩,
       ⟨1, 1, [(((-(15 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * s + (8 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ + (24 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s - (8 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (9 : K) * c₁ * c₁ * c₁ * c₁ * s)) / ((84 : K) * c₂ * c₂ * c₂))]⟩,
       ⟨2, 0, [(-(1 : K)), ((((5 : K) * (v₁ : K) * c₁ * s - (5 : K) * (v₂ : K) * c₁ * s)) / ((4 : K)))]⟩,
       ⟨2, 0, [(-(1 : K)), (((-(3 : K) * (v₁ : K) * c₁ * s + (8 : K) * (v₁ : K) * c₁ - (6 : K) * (v₂ : K) * c₁ * s - (8 : K) * (v₂ : K) * c₁ - (9 : K) * c₁ * s)) / ((24 : K)))]⟩,
       ⟨1, 0, [(((-(15 : K) * (v₁ : K) * c₂ * c₂ * s + (8 : K) * (v₁ : K) * c₂ * c₂ + (24 : K) * (v₂ : K) * c₂ * c₂ * s - (8 : K) * (v₂ : K) * c₂ * c₂ + (9 : K) * c₂ * c₂ * s)) / ((16 : K) * c₁))]⟩,
       ⟨2, 0, [(-(1 : K)), (((-(5 : K) * (v₁ : K) * c₁ * s + (5 : K) * (v₂ : K) * c₁ * s)) / ((4 : K)))]⟩,
       ⟨2, 0, [(-(1 : K)), ((((3 : K) * (v₁ : K) * c₁ * s - (8 : K) * (v₁ : K) * c₁ + (6 : K) * (v₂ : K) * c₁ * s + (8 : K) * (v₂ : K) * c₁ + (9 : K) * c₁ * s)) / ((24 : K)))]⟩,
       ⟨1, 0, [(((-(16 : K) * c₁)) / (c₂ * c₂ * (((15 : K) * s * (v₁ : K)) - ((24 : K) * s * (v₂ : K)) - ((9 : K) * s) - ((8 : K) * (v₁ : K)) + ((8 : K) * (v₂ : K)))))]⟩,
       ⟨⟨2, 1, [(1 : K), ((((3 : K) * (v₁ : K) * c₁ * s - (3 : K) * (v₂ : K) * c₁ * s)) / ((4 : K)))]⟩, ⟨1, 1, [(((-c₁)) / ((2 : K)))]⟩, ⟨1, 0, [(((1 : K)) / (c₂))]⟩, ⟨2, 0, [(((-c₁)) / ((2 : K) * c₂)), ((((3 : K) * (v₁ : K) * c₁ * c₁ * s + (8 : K) * (v₁ : K) * c₁ * c₁ + (6 : K) * (v₂ : K) * c₁ * c₁ * s - (8 : K) * (v₂ : K) * c₁ * c₁ + (9 : K) * c₁ * c₁ * s)) / ((48 : K) * c₂))]⟩⟩,
       ⟨⟨1, 0, [(-(1 : K))]⟩, ⟨1, -2, [((((16 : K) * c₂)) / (c₁ * s * (((15 : K) * s * (v₁ : K)) - ((24 : K) * s * (v₂ : K)) - ((9 : K) * s) - ((8 : K) * (v₁ : K)) + ((8 : K) * (v₂ : K)))))]⟩, ⟨1, 2, [(((c₁ * c₁ * s)) / (c₂ * c₂ * c₂))]⟩, ⟨1, 0, [(((-(16 : K) * c₁)) / (c₂ * c₂ * (((15 : K) * s * (v₁ : K)) - ((24 : K) * s * (v₂ : K)) - ((9 : K) * s) - ((8 : K) * (v₁ : K)) + ((8 : K) * (v₂ : K)))))]⟩⟩,
       ⟨⟨1, 0, [(-(1 : K))]⟩, ⟨1, -1, [(((-(3 : K) * c₂)) / ((7 : K)))]⟩, ⟨1, 1, [(((-(15 : K) * (v₁ : K) * c₁ * s + (8 : K) * (v₁ : K) * c₁ + (24 : K) * (v₂ : K) * c₁ * s - (8 : K) * (v₂ : K) * c₁ + (9 : K) * c₁ * s)) / ((24 : K) * c₂))]⟩, ⟨1, 0, [(((-(15 : K) * (v₁ : K) * c₁ * s + (8 : K) * (v₁ : K) * c₁ + (24 : K) * (v₂ : K) * c₁ * s - (8 : K) * (v₂ : K) * c₁ + (9 : K) * c₁ * s)) / ((56 : K)))]⟩⟩⟩ := by
  dsimp (config := { zeta := true, beta := true, iota := true, proj := true }) only [B1StepStgCond]
  try generalize h__d4 : (((15 : K) * s * (v₁ : K)) - ((24 : K) * s * (v₂ : K)) - ((9 : K) * s) - ((8 : K) * (v₁ : K)) + ((8 : K) * (v₂ : K))) = d__4 at *
  try generalize h__d5 : (((3 : K) * s * (v₁ : K)) - ((6 : K) * s * (v₂ : K)) - ((3 : K) * s) - ((32 : K) * (v₁ : K)) - (32 : K)) = d__5 at *
  try generalize h__d1 : ((v₁ : K) - ((2 : K) * (v₂ : K)) - (1 : K)) = d__1 at *
  try generalize h__d6 : (((5 : K) * s) - (4 : K)) = d__6 at *
  try generalize h__d2 : ((v₁ : K) - (v₂ : K)) = d__2 at *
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
      ⟨by b1_om, by b1_om, by b1_om, by b1_zto, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-1 : K) ≠ 0)) hc1) hc1) hc1) hc1) hs_nz1) (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (84 : K) ≠ 0)) hc2) hc2) hc2))⟩, by b1_jp⟩,
     ⟨⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (4 : K) ≠ 0)) hc1) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (21 : K) ≠ 0)) hc2) hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (4 : K) ≠ 0)) hc1) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (21 : K) ≠ 0)) hc2) hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (4 : K) ≠ 0)) hc1) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (21 : K) ≠ 0)) hc2) hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (by norm_num : (-1 : K) ≠ 0), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (by norm_num : (-1 : K) ≠ 0), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-1 : K) ≠ 0)) hc2) hc2) hs_nz1) (mul_ne_zero ((by norm_num : (16 : K) ≠ 0)) hc1)), by b1_om, by b1_om, by b1_eq⟩,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp⟩⟩

set_option linter.unusedVariables false in
set_option maxHeartbeats 2400000 in
private theorem c1b_Bm_eq1_s1b_R3_cond {K : Type u} [Field K] [CharZero K]
    (v₁ v₂ v₃ : ℤ) {c₁ c₂ s : K}
    (hc1 : c₁ ≠ 0) (hc2 : c₂ ≠ 0) (hs : s ≠ 0)
    (hv2 : v₂ ≤ -2)
    (hv3 : v₃ = v₁ - v₂)
    (hneq : v₁ ≠ v₂)
    (hd3 : v₁ - 2 * v₂ - 1 ≠ 0)
    (hv1ne : v₁ ≠ -1)
    (hv_nz1 : ((v₁ : K) - ((2 : K) * (v₂ : K)) - (1 : K)) ≠ 0)
    (hv_nz2 : ((v₁ : K) - (v₂ : K)) ≠ 0)
    (hv_nz3 : ((v₁ : K) + (1 : K)) ≠ 0)
    (hs_nz1 : (((15 : K) * s * (v₁ : K)) - ((24 : K) * s * (v₂ : K)) - ((9 : K) * s) - ((8 : K) * (v₁ : K)) + ((8 : K) * (v₂ : K))) ≠ 0)
    (hs_nz2 : (((3 : K) * s * (v₁ : K)) - ((6 : K) * s * (v₂ : K)) - ((3 : K) * s) - ((32 : K) * (v₁ : K)) - (32 : K)) ≠ 0)
    (hs_nz3 : (((5 : K) * s) - (4 : K)) ≠ 0) :
    B1StepStgCond ⟨.XE (.TL), .XR, .XE (.TL), .XL, .XL, .XE (.TR), .XL, .XL, .XL, .XE (.TE 1), .XL, .XR, .XR, .XL, .XE (.TL), .XL⟩ (v₁) (v₂) (v₁ - v₂) (c₁) c₂
      ⟨(-v₁ - 1), 0, (-v₂), (v₁ - v₂)⟩ ⟨(-2 * v₁ + v₃ - 2), (-v₁ + v₃ - 1), (-v₂), (v₁ - v₂)⟩ ⟨(-2 * v₁ + v₃ - 2), (-v₁ + v₃ - 1), (-v₁ - v₂ + v₃ - 1), (-v₂ + v₃ - 1)⟩
      ⟨⟨2, 1, [(1 : K), ((((3 : K) * (v₁ : K) * c₁ * s - (3 : K) * (v₂ : K) * c₁ * s)) / ((4 : K)))]⟩, ⟨1, 1, [(((-c₁)) / ((2 : K)))]⟩, ⟨1, 0, [(((1 : K)) / (c₂))]⟩, ⟨2, 0, [(((-c₁)) / ((2 : K) * c₂)), ((((3 : K) * (v₁ : K) * c₁ * c₁ * s + (8 : K) * (v₁ : K) * c₁ * c₁ + (6 : K) * (v₂ : K) * c₁ * c₁ * s - (8 : K) * (v₂ : K) * c₁ * c₁ + (9 : K) * c₁ * c₁ * s)) / ((48 : K) * c₂))]⟩⟩
      ⟨⟨2, 2, [(-s), (((-(v₁ : K) * c₁ * s * s + (v₂ : K) * c₁ * s * s)) / ((2 : K)))]⟩, ⟨1, 2, [(((c₁ * s)) / ((2 : K)))]⟩, ⟨1, 0, [(((1 : K)) / (c₂))]⟩, ⟨2, 0, [(((-c₁)) / ((2 : K) * c₂)), ((((3 : K) * (v₁ : K) * c₁ * c₁ * s - (4 : K) * (v₂ : K) * c₁ * c₁ + (3 : K) * c₁ * c₁ * s - (4 : K) * c₁ * c₁)) / ((24 : K) * c₂))]⟩⟩
      ⟨⟨2, 2, [(-(6 : K)), (-(4 : K) * (v₁ : K) * c₁ + (4 : K) * (v₂ : K) * c₁)]⟩, ⟨2, 2, [((6 : K) * c₁), (-(4 : K) * (v₂ : K) * c₁ * c₁ - (4 : K) * c₁ * c₁)]⟩, ⟨2, 1, [(((-(3 : K))) / (c₂)), (((-(2 : K) * (v₁ : K) * c₁ + (2 : K) * (v₂ : K) * c₁ + (2 : K) * c₁)) / (c₂))]⟩, ⟨2, 1, [((((3 : K) * c₁)) / (c₂)), (((-(2 : K) * (v₂ : K) * c₁ * c₁ - (2 : K) * c₁ * c₁)) / (c₂))]⟩⟩
      ⟨(-3 * v₁ + 2 * v₃ - 3), (-2 * v₁ + 2 * v₃ - 2), (-2 * v₁ - v₂ + 2 * v₃ - 2), (-v₁ - v₂ + 2 * v₃ - 2)⟩ ⟨(-v₃), (v₁ + v₂ - v₃ + 2), (-v₁ - 2 * v₂ + v₃ - 2), (-v₂ + v₃ - 1)⟩ ⟨(-v₃), (v₁ - v₃ + 1), (-v₂), (v₁ - v₂)⟩
      ⟨⟨2, 1, [(((-c₁)) / ((2 : K) * c₂)), (((-(15 : K) * (v₁ : K) * c₁ * c₁ * s + (8 : K) * (v₁ : K) * c₁ * c₁ + (24 : K) * (v₂ : K) * c₁ * c₁ * s - (8 : K) * (v₂ : K) * c₁ * c₁ + (9 : K) * c₁ * c₁ * s)) / ((48 : K) * c₂))]⟩,
       ⟨2, 2, [(((c₁ * s)) / ((2 : K) * c₂)), ((((3 : K) * (v₁ : K) * c₁ * c₁ * s * s - (6 : K) * (v₂ : K) * c₁ * c₁ * s * s + (4 : K) * (v₂ : K) * c₁ * c₁ * s - (3 : K) * c₁ * c₁ * s * s + (4 : K) * c₁ * c₁ * s)) / ((24 : K) * c₂))]⟩,
       ⟨1, 3, [(((-(18 : K) * c₁)) / (c₂))]⟩,
       ⟨1, 3, [(-s)]⟩,
       ⟨1, 2, [(((-(6 : K))) / (c₂))]⟩,
       ⟨1, 2, [((((3 : K) * c₁)) / (c₂ * c₂))]⟩,
       ⟨2, 1, [((((3 : K) * c₁)) / ((2 : K) * c₂ * c₂)), (((-(3 : K) * (v₁ : K) * c₁ * c₁ * s + (8 : K) * (v₁ : K) * c₁ * c₁ - (6 : K) * (v₂ : K) * c₁ * c₁ * s - (8 : K) * (v₂ : K) * c₁ * c₁ - (9 : K) * c₁ * c₁ * s - (40 : K) * c₁ * c₁)) / ((16 : K) * c₂ * c₂))]⟩,
       ⟨2, 1, [(((-(3 : K) * c₁ * c₁)) / ((2 : K) * c₂ * c₂)), ((((3 : K) * (v₁ : K) * c₁ * c₁ * c₁ * s + (4 : K) * (v₂ : K) * c₁ * c₁ * c₁ + (3 : K) * c₁ * c₁ * c₁ * s + (4 : K) * c₁ * c₁ * c₁)) / ((8 : K) * c₂ * c₂))]⟩,
       ⟨2, 5, [(((-(3 : K) * c₁ * s)) / (c₂)), (((-(27 : K) * (v₁ : K) * c₁ * c₁ * s * s - (8 : K) * (v₁ : K) * c₁ * c₁ * s + (36 : K) * (v₂ : K) * c₁ * c₁ * s * s + (8 : K) * (v₂ : K) * c₁ * c₁ * s + (9 : K) * c₁ * c₁ * s * s)) / ((8 : K) * c₂))]⟩,
       ⟨1, 3, [(((-(9 : K) * c₁ * c₁ * c₁)) / ((2 : K) * c₂ * c₂ * c₂))]⟩,
       ⟨1, 4, [(((-(3 : K) * c₁ * c₁ * c₁ * s)) / ((4 : K) * c₂ * c₂))]⟩,
       ⟨2, 5, [((((3 : K) * c₁ * c₁ * s)) / (c₂)), ((((12 : K) * (v₁ : K) * c₁ * c₁ * c₁ * s * s - (15 : K) * (v₂ : K) * c₁ * c₁ * c₁ * s * s - (4 : K) * (v₂ : K) * c₁ * c₁ * c₁ * s - (3 : K) * c₁ * c₁ * c₁ * s * s - (4 : K) * c₁ * c₁ * c₁ * s)) / ((4 : K) * c₂))]⟩,
       ⟨1, 4, [(((-(3 : K) * c₁ * c₁ * s)) / ((2 : K) * c₂))]⟩,
       ⟨1, 6, [((((9 : K) * c₁ * c₁ * c₁ * s)) / ((2 : K) * c₂ * c₂ * c₂))]⟩,
       ⟨1, 3, [(((c₁ * s)) / ((2 : K)))]⟩,
       ⟨1, 2, [((((3 : K) * c₁)) / (c₂))]⟩,
       ⟨1, -2, [(((c₂ * c₂)) / ((3 : K) * c₁))]⟩,
       ⟨2, 0, [(-c₁), ((((3 : K) * (v₁ : K) * c₁ * c₁ * s + (8 : K) * (v₁ : K) * c₁ * c₁ - (6 : K) * (v₂ : K) * c₁ * c₁ * s - (3 : K) * c₁ * c₁ * s + (8 : K) * c₁ * c₁)) / ((24 : K)))]⟩,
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
       ⟨1, 2, [((((3 : K) * (v₁ : K) * c₁ * c₁ * c₁ * s - (32 : K) * (v₁ : K) * c₁ * c₁ * c₁ - (6 : K) * (v₂ : K) * c₁ * c₁ * c₁ * s - (3 : K) * c₁ * c₁ * c₁ * s - (32 : K) * c₁ * c₁ * c₁)) / ((16 : K) * c₂ * c₂))]⟩,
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
  try generalize h__d4 : (((15 : K) * s * (v₁ : K)) - ((24 : K) * s * (v₂ : K)) - ((9 : K) * s) - ((8 : K) * (v₁ : K)) + ((8 : K) * (v₂ : K))) = d__4 at *
  try generalize h__d5 : (((3 : K) * s * (v₁ : K)) - ((6 : K) * s * (v₂ : K)) - ((3 : K) * s) - ((32 : K) * (v₁ : K)) - (32 : K)) = d__5 at *
  try generalize h__d1 : ((v₁ : K) - ((2 : K) * (v₂ : K)) - (1 : K)) = d__1 at *
  try generalize h__d6 : (((5 : K) * s) - (4 : K)) = d__6 at *
  try generalize h__d2 : ((v₁ : K) - (v₂ : K)) = d__2 at *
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

set_option maxHeartbeats 1600000 in
theorem classB1_c1b_Bm_eq1_s1b_norm {K : Type u} [Field K] [CharZero K]
    {F₀ F₁ F₂ F₃ : RatFunc K} {v₁ v₂ v₃ : ℤ} {c₁ c₂ : K}
    (hc1 : c₁ ≠ 0) (hc2 : c₂ ≠ 0)
    (hF₀ : HasOrdVal F₀ 0 1) (hF₁ : HasOrdVal F₁ v₁ c₁)
    (hF₂ : HasOrdVal F₂ v₂ c₂) (hF₃ : HasOrdVal F₃ v₃ 1)
    (hv2 : v₂ ≤ -2) (hv3 : v₃ = v₁ - v₂) (hneq : v₁ ≠ v₂) (hd3 : v₁ - 2 * v₂ - 1 ≠ 0) (hv1ne : v₁ ≠ -1) :
    B1NormGoal F₀ F₁ F₂ F₃ := by
  rw [hv3] at hF₃
  have hv_nz1 : ((v₁ : K) - ((2 : K) * (v₂ : K)) - (1 : K)) ≠ 0 := by
    have heq : ((v₁ : K) - ((2 : K) * (v₂ : K)) - (1 : K)) = (((v₁ - ((2 : ℤ) * v₂) - (1 : ℤ)) : ℤ) : K) := by push_cast; ring
    rw [heq]; exact Int.cast_ne_zero.mpr (by omega)
  have hv_nz2 : ((v₁ : K) - (v₂ : K)) ≠ 0 := by
    have heq : ((v₁ : K) - (v₂ : K)) = (((v₁ - v₂) : ℤ) : K) := by push_cast; ring
    rw [heq]; exact Int.cast_ne_zero.mpr (by omega)
  have hv_nz3 : ((v₁ : K) + (1 : K)) ≠ 0 := by
    have heq : ((v₁ : K) + (1 : K)) = (((v₁ + (1 : ℤ)) : ℤ) : K) := by push_cast; ring
    rw [heq]; exact Int.cast_ne_zero.mpr (by omega)
  let sP0 : Polynomial K := polyOfList [(-((8 : K) * (v₁ : K)) + ((8 : K) * (v₂ : K))), (((15 : K) * (v₁ : K)) - ((24 : K) * (v₂ : K)) - (9 : K))]
  let sP1 : Polynomial K := polyOfList [(-((32 : K) * (v₁ : K)) - (32 : K)), (((3 : K) * (v₁ : K)) - ((6 : K) * (v₂ : K)) - (3 : K))]
  let sP2 : Polynomial K := polyOfList [(-4 : K), (5 : K)]
  obtain ⟨s, hs, hs_all⟩ := exists_ne_zero_eval_ne_zero [sP0, sP1, sP2] (by
    intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl
    · exact poly_ne_zero_of_coeff 0 (by rw [polyOfList_coeff]; dsimp [listCoeff, List.getD]; exact (by have h_fac : (-((8 : K) * (v₁ : K)) + ((8 : K) * (v₂ : K))) = (-8 : K) * ((v₁ : K) - (v₂ : K)) := (by ring); rw [h_fac]; exact mul_ne_zero ((by norm_num : (-8 : K) ≠ 0)) hv_nz2 : (-((8 : K) * (v₁ : K)) + ((8 : K) * (v₂ : K))) ≠ 0))
    · exact poly_ne_zero_of_coeff 0 (by rw [polyOfList_coeff]; dsimp [listCoeff, List.getD]; exact (by have h_fac : (-((32 : K) * (v₁ : K)) - (32 : K)) = (-32 : K) * ((v₁ : K) + (1 : K)) := (by ring); rw [h_fac]; exact mul_ne_zero ((by norm_num : (-32 : K) ≠ 0)) hv_nz3 : (-((32 : K) * (v₁ : K)) - (32 : K)) ≠ 0))
    · exact poly_ne_zero_of_coeff 0 (by rw [polyOfList_coeff]; dsimp [listCoeff, List.getD]; exact (by norm_num : (-4 : K) ≠ 0))
  )
  have hs_nz1 : (((15 : K) * s * (v₁ : K)) - ((24 : K) * s * (v₂ : K)) - ((9 : K) * s) - ((8 : K) * (v₁ : K)) + ((8 : K) * (v₂ : K))) ≠ 0 := by
    have hev := hs_all sP0 (by simp)
    convert hev using 1; simp only [sP0, polyOfList, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_zero]; ring
  have hs_nz2 : (((3 : K) * s * (v₁ : K)) - ((6 : K) * s * (v₂ : K)) - ((3 : K) * s) - ((32 : K) * (v₁ : K)) - (32 : K)) ≠ 0 := by
    have hev := hs_all sP1 (by simp)
    convert hev using 1; simp only [sP1, polyOfList, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_zero]; ring
  have hs_nz3 : (((5 : K) * s) - (4 : K)) ≠ 0 := by
    have hev := hs_all sP2 (by simp)
    convert hev using 1; simp only [sP2, polyOfList, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_zero]; ring
  have hcM0 := c1b_Bm_eq1_s1b_M0_cond v₁ v₂ v₃ hc1 hc2 hs hv2 hv3 hneq hd3 hv1ne hv_nz1 hv_nz2 hv_nz3 hs_nz1 hs_nz2 hs_nz3
  have hM0 := mkB1CurveBlockD_xtK hF₀ hF₁ hF₂ hF₃ 4 (by b1_om) (-v₂) (-v₁ - 1) 1 (by b1_om) 0 1
    (C_k := (((1 : K)) / (c₂))) (A_k := (1 : K)) (div_ne_zero ((by norm_num : (1 : K) ≠ 0)) (hc2)) (by norm_num : (1 : K) ≠ 0) (.XE (.TE 0)) (.XL) hcM0.1 hcM0.2.1
    (v₁ - v₂) 0 _ _ (by b1_om) (by b1_om) hcM0.2.2.1 hcM0.2.2.2
  have hcM1 := c1b_Bm_eq1_s1b_M1_cond v₁ v₂ v₃ hc1 hc2 hs hv2 hv3 hneq hd3 hv1ne hv_nz1 hv_nz2 hv_nz3 hs_nz1 hs_nz2 hs_nz3
  have hM1 := mkB1CurveBlockD_xtK hF₀ hF₁ hF₂ hF₃ 4 (by b1_om) (-v₂) (-v₁ - 1) 1 (by b1_om) 0 1
    (C_k := (((2 : K)) / (c₂))) (A_k := s) (div_ne_zero ((by norm_num : (2 : K) ≠ 0)) (hc2)) hs (.XE (.TE 0)) (.XL) hcM1.1 hcM1.2.1
    (v₁ - v₂) 0 _ _ (by b1_om) (by b1_om) hcM1.2.2.1 hcM1.2.2.2
  have hcM2 := c1b_Bm_eq1_s1b_M2_cond v₁ v₂ v₃ hc1 hc2 hs hv2 hv3 hneq hd3 hv1ne hv_nz1 hv_nz2 hv_nz3 hs_nz1 hs_nz2 hs_nz3
  have hM2 := mkB1CurveBlockD_xtK hF₀ hF₁ hF₂ hF₃ 4 (by b1_om) (-v₂) (-v₁ - 1) 1 (by b1_om) 0 1
    (C_k := (((1 : K)) / (c₂))) (A_k := (2 : K)) (div_ne_zero ((by norm_num : (1 : K) ≠ 0)) (hc2)) (by norm_num : (2 : K) ≠ 0) (.XE (.TE 0)) (.XL) hcM2.1 hcM2.2.1
    (v₁ - v₂) 0 _ _ (by b1_om) (by b1_om) hcM2.2.2.1 hcM2.2.2.2
  have hcM3 := c1b_Bm_eq1_s1b_M3_cond v₁ v₂ v₃ hc1 hc2 hs hv2 hv3 hneq hd3 hv1ne hv_nz1 hv_nz2 hv_nz3 hs_nz1 hs_nz2 hs_nz3
  have hM3 := mkB1CurveBlockD_xtK hF₀ hF₁ hF₂ hF₃ 4 (by b1_om) (-v₂) (-v₁ - 1) 1 (by b1_om) 0 1
    (C_k := (((3 : K)) / (c₂))) (A_k := (1 : K)) (div_ne_zero ((by norm_num : (3 : K) ≠ 0)) (hc2)) (by norm_num : (1 : K) ≠ 0) (.XE (.TE 0)) (.XL) hcM3.1 hcM3.2.1
    (v₁ - v₂) 0 _ _ (by b1_om) (by b1_om) hcM3.2.2.1 hcM3.2.2.2
  have hcM4 := c1b_Bm_eq1_s1b_M4_cond v₁ v₂ v₃ hc1 hc2 hs hv2 hv3 hneq hd3 hv1ne hv_nz1 hv_nz2 hv_nz3 hs_nz1 hs_nz2 hs_nz3
  have hM4 := mkB1CurveBlockD_xtK hF₀ hF₁ hF₂ hF₃ 4 (by b1_om) (-v₂) (-v₁ - 1) 1 (by b1_om) 0 1
    (C_k := (((1 : K)) / (c₂))) (A_k := (3 : K)) (div_ne_zero ((by norm_num : (1 : K) ≠ 0)) (hc2)) (by norm_num : (3 : K) ≠ 0) (.XE (.TE 0)) (.XL) hcM4.1 hcM4.2.1
    (v₁ - v₂) 0 _ _ (by b1_om) (by b1_om) hcM4.2.2.1 hcM4.2.2.2
  have hcM5 := c1b_Bm_eq1_s1b_M5_cond v₁ v₂ v₃ hc1 hc2 hs hv2 hv3 hneq hd3 hv1ne hv_nz1 hv_nz2 hv_nz3 hs_nz1 hs_nz2 hs_nz3
  have hM5 := mkB1CurveBlockD_xtK hF₀ hF₁ hF₂ hF₃ 4 (by b1_om) (-v₂) (-v₁ - 1) 1 (by b1_om) 0 1
    (C_k := (((2 : K)) / (c₂))) (A_k := (3 : K)) (div_ne_zero ((by norm_num : (2 : K) ≠ 0)) (hc2)) (by norm_num : (3 : K) ≠ 0) (.XE (.TE 0)) (.XL) hcM5.1 hcM5.2.1
    (v₁ - v₂) 0 _ _ (by b1_om) (by b1_om) hcM5.2.2.1 hcM5.2.2.2
  have hL0 := b1_step_ord_xt_staged hF₀ hF₁ hF₂ hF₃ hM0.2.2 hM1.2.2 hM2.2.2 _ _ _ _ _ (c1b_Bm_eq1_s1b_L0_cond v₁ v₂ v₃ hc1 hc2 hs hv2 hv3 hneq hd3 hv1ne hv_nz1 hv_nz2 hv_nz3 hs_nz1 hs_nz2 hs_nz3)
  have hL1 := b1_step_ord_xt_staged hF₀ hF₁ hF₂ hF₃ hL0.2.1 hM3.2.2 hM4.2.2 _ _ _ _ _ (c1b_Bm_eq1_s1b_L1_cond v₁ v₂ v₃ hc1 hc2 hs hv2 hv3 hneq hd3 hv1ne hv_nz1 hv_nz2 hv_nz3 hs_nz1 hs_nz2 hs_nz3)
  have hL2 := b1_step_ord_xt_staged hF₀ hF₁ hF₂ hF₃ hL0.2.2.1 hL1.2.2.1 hM5.2.2 _ _ _ _ _ (c1b_Bm_eq1_s1b_L2_cond v₁ v₂ v₃ hc1 hc2 hs hv2 hv3 hneq hd3 hv1ne hv_nz1 hv_nz2 hv_nz3 hs_nz1 hs_nz2 hs_nz3)
  have hL3 := b1_step_ord_xt_staged hF₀ hF₁ hF₂ hF₃ hL0.2.2.2 hL1.2.2.2 hL2.2.2.2 _ _ _ _ _ (c1b_Bm_eq1_s1b_L3_cond v₁ v₂ v₃ hc1 hc2 hs hv2 hv3 hneq hd3 hv1ne hv_nz1 hv_nz2 hv_nz3 hs_nz1 hs_nz2 hs_nz3)
  have hR0 := b1_step_ord_xt_staged hF₀ hF₁ hF₂ hF₃ hM2.2.2 hM4.2.2 hM5.2.2 _ _ _ _ _ (c1b_Bm_eq1_s1b_R0_cond v₁ v₂ v₃ hc1 hc2 hs hv2 hv3 hneq hd3 hv1ne hv_nz1 hv_nz2 hv_nz3 hs_nz1 hs_nz2 hs_nz3)
  have hR1 := b1_step_ord_xt_staged hF₀ hF₁ hF₂ hF₃ hM1.2.2 hM3.2.2 hR0.2.2.2 _ _ _ _ _ (c1b_Bm_eq1_s1b_R1_cond v₁ v₂ v₃ hc1 hc2 hs hv2 hv3 hneq hd3 hv1ne hv_nz1 hv_nz2 hv_nz3 hs_nz1 hs_nz2 hs_nz3)
  have hR2 := b1_step_ord_xt_staged hF₀ hF₁ hF₂ hF₃ hM0.2.2 hR1.2.2.1 hR0.2.2.1 _ _ _ _ _ (c1b_Bm_eq1_s1b_R2_cond v₁ v₂ v₃ hc1 hc2 hs hv2 hv3 hneq hd3 hv1ne hv_nz1 hv_nz2 hv_nz3 hs_nz1 hs_nz2 hs_nz3)
  have hR3 := b1_step_ord_xt_staged hF₀ hF₁ hF₂ hF₃ hR2.2.1 hR1.2.1 hR0.2.1 _ _ _ _ _ (c1b_Bm_eq1_s1b_R3_cond v₁ v₂ v₃ hc1 hc2 hs hv2 hv3 hneq hd3 hv1ne hv_nz1 hv_nz2 hv_nz3 hs_nz1 hs_nz2 hs_nz3)
  refine finish_xt_chamber ⟨hM0.1, hM0.2.1⟩ ⟨hM1.1, hM1.2.1⟩ ⟨hM2.1, hM2.2.1⟩
    ⟨hM3.1, hM3.2.1⟩ ⟨hM4.1, hM4.2.1⟩ ⟨hM5.1, hM5.2.1⟩
    hL0.1 hL1.1 hL2.1 hL3.1 hR0.1 hR1.1 hR2.1 hR3.1 1 0 1 ?_
  simp only [leftPath, rightPath, step₁₂₃, step₁₂₄, step₁₃₄, step₂₃₄, onTriple, readTriple,
    Function.update_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Fin.isValue, Fin.reduceEq, ↓reduceIte]
  exact pgl2_of_ord_neK hL2.2.1 hR3.2.2.1 0 1 (by dsimp; omega)

set_option linter.unusedVariables false in
private theorem c1b_Bm_mid_s0b_M0_cond {K : Type u} [Field K] [CharZero K]
    (v₁ v₂ v₃ : ℤ) {c₁ c₂ s : K}
    (hc1 : c₁ ≠ 0) (hc2 : c₂ ≠ 0) (hs : s ≠ 0)
    (hv2 : v₂ ≤ -2)
    (hv3 : v₃ ≠ 0)
    (hlo : -v₂ < v₃ - v₁)
    (hhi : v₃ - v₁ < -2 * v₂ - 1)
    (hd3 : v₁ - 2 * v₃ + 1 ≠ 0)
    (hacc : 2 * v₁ - 3 * v₂ - 1 ≠ 0)
    (hv_nz1 : ((v₁ : K) - ((2 : K) * (v₃ : K)) + (1 : K)) ≠ 0)
    (hv_nz2 : (v₃ : K) ≠ 0)
    (hv_nz3 : (((2 : K) * (v₁ : K)) - ((3 : K) * (v₂ : K)) - (1 : K)) ≠ 0)
    (hs_nz1 : (((18 : K) * s * (v₁ : K)) - ((9 : K) * s * (v₂ : K)) - ((27 : K) * s * (v₃ : K)) + ((9 : K) * s) + ((2 : K) * (v₃ : K))) ≠ 0)
    (hs_nz2 : (((42 : K) * s * (v₁ : K)) - ((9 : K) * s * (v₂ : K)) - ((9 : K) * s * (v₃ : K)) + ((33 : K) * s) - ((4 : K) * (v₁ : K)) + ((6 : K) * (v₂ : K)) + (2 : K)) ≠ 0)
    (hs_nz3 : (s - (2 : K)) ≠ 0) :
    XTCondQ (.XE (.TE 0)) 0 ((v₂) * 1 + (-v₂)) ⟨4, 0, [1]⟩ ⟨4, 0, [c₂ * ((((1 : K)) / (c₂)))]⟩ ∧
    XTCondQ (.XL) (match (.XE (.TE 0) : XTMode) with | .XL => 0 | .XR => (v₂) * 1 + (-v₂) | .XE _ => 0) ((v₃) * 1 + (-v₁ - 1))
      (xtAddJ (.XE (.TE 0)) ⟨4, 0, [1]⟩ ⟨4, 0, [c₂ * ((((1 : K)) / (c₂)))]⟩) ⟨4, 1, [s]⟩ ∧
    JPDivOK ⟨4, 0, [-((c₁) * ((((1 : K)) / (c₂))))]⟩ (xtAddJ (.XL) (xtAddJ (.XE (.TE 0)) ⟨4, 0, [1]⟩ ⟨4, 0, [c₂ * ((((1 : K)) / (c₂)))]⟩) ⟨4, 1, [s]⟩) ⟨4, 0, [(((-c₁)) / ((2 : K) * c₂))]⟩ ∧
    JPDivOK (jpMul ⟨4, 1, [s]⟩ ⟨4, 0, [(((-c₁)) / ((2 : K) * c₂))]⟩) ⟨4, 0, [(((1 : K)) / (c₂))]⟩ ⟨4, 1, [(((-c₁ * s)) / ((2 : K)))]⟩ := by
  try generalize h__d5 : (((42 : K) * s * (v₁ : K)) - ((9 : K) * s * (v₂ : K)) - ((9 : K) * s * (v₃ : K)) + ((33 : K) * s) - ((4 : K) * (v₁ : K)) + ((6 : K) * (v₂ : K)) + (2 : K)) = d__5 at *
  try generalize h__d4 : (((18 : K) * s * (v₁ : K)) - ((9 : K) * s * (v₂ : K)) - ((27 : K) * s * (v₃ : K)) + ((9 : K) * s) + ((2 : K) * (v₃ : K))) = d__4 at *
  try generalize h__d3 : (((2 : K) * (v₁ : K)) - ((3 : K) * (v₂ : K)) - (1 : K)) = d__3 at *
  try generalize h__d1 : ((v₁ : K) - ((2 : K) * (v₃ : K)) + (1 : K)) = d__1 at *
  try generalize h__d6 : (s - (2 : K)) = d__6 at *
  refine ⟨⟨by b1_om, by b1_om, by b1_om, by b1_zto, by b1_nz_goal (by norm_num : (2 : K) ≠ 0)⟩, (by b1_om),
    ⟨by b1_om, by b1_nz_goal (by norm_num : (2 : K) ≠ 0), by b1_om, by b1_om, by b1_eq⟩,
    ⟨by b1_om, by b1_nz_goal (div_ne_zero ((by norm_num : (1 : K) ≠ 0)) (hc2)), by b1_om, by b1_om, by b1_eq⟩⟩

set_option linter.unusedVariables false in
private theorem c1b_Bm_mid_s0b_M1_cond {K : Type u} [Field K] [CharZero K]
    (v₁ v₂ v₃ : ℤ) {c₁ c₂ s : K}
    (hc1 : c₁ ≠ 0) (hc2 : c₂ ≠ 0) (hs : s ≠ 0)
    (hv2 : v₂ ≤ -2)
    (hv3 : v₃ ≠ 0)
    (hlo : -v₂ < v₃ - v₁)
    (hhi : v₃ - v₁ < -2 * v₂ - 1)
    (hd3 : v₁ - 2 * v₃ + 1 ≠ 0)
    (hacc : 2 * v₁ - 3 * v₂ - 1 ≠ 0)
    (hv_nz1 : ((v₁ : K) - ((2 : K) * (v₃ : K)) + (1 : K)) ≠ 0)
    (hv_nz2 : (v₃ : K) ≠ 0)
    (hv_nz3 : (((2 : K) * (v₁ : K)) - ((3 : K) * (v₂ : K)) - (1 : K)) ≠ 0)
    (hs_nz1 : (((18 : K) * s * (v₁ : K)) - ((9 : K) * s * (v₂ : K)) - ((27 : K) * s * (v₃ : K)) + ((9 : K) * s) + ((2 : K) * (v₃ : K))) ≠ 0)
    (hs_nz2 : (((42 : K) * s * (v₁ : K)) - ((9 : K) * s * (v₂ : K)) - ((9 : K) * s * (v₃ : K)) + ((33 : K) * s) - ((4 : K) * (v₁ : K)) + ((6 : K) * (v₂ : K)) + (2 : K)) ≠ 0)
    (hs_nz3 : (s - (2 : K)) ≠ 0) :
    XTCondQ (.XE (.TE 0)) 0 ((v₂) * 1 + (-v₂)) ⟨4, 0, [1]⟩ ⟨4, 0, [c₂ * ((((2 : K)) / (c₂)))]⟩ ∧
    XTCondQ (.XL) (match (.XE (.TE 0) : XTMode) with | .XL => 0 | .XR => (v₂) * 1 + (-v₂) | .XE _ => 0) ((v₃) * 1 + (-v₁ - 1))
      (xtAddJ (.XE (.TE 0)) ⟨4, 0, [1]⟩ ⟨4, 0, [c₂ * ((((2 : K)) / (c₂)))]⟩) ⟨4, 1, [(1 : K)]⟩ ∧
    JPDivOK ⟨4, 0, [-((c₁) * ((((2 : K)) / (c₂))))]⟩ (xtAddJ (.XL) (xtAddJ (.XE (.TE 0)) ⟨4, 0, [1]⟩ ⟨4, 0, [c₂ * ((((2 : K)) / (c₂)))]⟩) ⟨4, 1, [(1 : K)]⟩) ⟨4, 0, [(((-(2 : K) * c₁)) / ((3 : K) * c₂))]⟩ ∧
    JPDivOK (jpMul ⟨4, 1, [(1 : K)]⟩ ⟨4, 0, [(((-(2 : K) * c₁)) / ((3 : K) * c₂))]⟩) ⟨4, 0, [(((2 : K)) / (c₂))]⟩ ⟨4, 1, [(((-c₁)) / ((3 : K)))]⟩ := by
  try generalize h__d5 : (((42 : K) * s * (v₁ : K)) - ((9 : K) * s * (v₂ : K)) - ((9 : K) * s * (v₃ : K)) + ((33 : K) * s) - ((4 : K) * (v₁ : K)) + ((6 : K) * (v₂ : K)) + (2 : K)) = d__5 at *
  try generalize h__d4 : (((18 : K) * s * (v₁ : K)) - ((9 : K) * s * (v₂ : K)) - ((27 : K) * s * (v₃ : K)) + ((9 : K) * s) + ((2 : K) * (v₃ : K))) = d__4 at *
  try generalize h__d3 : (((2 : K) * (v₁ : K)) - ((3 : K) * (v₂ : K)) - (1 : K)) = d__3 at *
  try generalize h__d1 : ((v₁ : K) - ((2 : K) * (v₃ : K)) + (1 : K)) = d__1 at *
  try generalize h__d6 : (s - (2 : K)) = d__6 at *
  refine ⟨⟨by b1_om, by b1_om, by b1_om, by b1_zto, by b1_nz_goal (by norm_num : (3 : K) ≠ 0)⟩, (by b1_om),
    ⟨by b1_om, by b1_nz_goal (by norm_num : (3 : K) ≠ 0), by b1_om, by b1_om, by b1_eq⟩,
    ⟨by b1_om, by b1_nz_goal (div_ne_zero ((by norm_num : (2 : K) ≠ 0)) (hc2)), by b1_om, by b1_om, by b1_eq⟩⟩

set_option linter.unusedVariables false in
private theorem c1b_Bm_mid_s0b_M2_cond {K : Type u} [Field K] [CharZero K]
    (v₁ v₂ v₃ : ℤ) {c₁ c₂ s : K}
    (hc1 : c₁ ≠ 0) (hc2 : c₂ ≠ 0) (hs : s ≠ 0)
    (hv2 : v₂ ≤ -2)
    (hv3 : v₃ ≠ 0)
    (hlo : -v₂ < v₃ - v₁)
    (hhi : v₃ - v₁ < -2 * v₂ - 1)
    (hd3 : v₁ - 2 * v₃ + 1 ≠ 0)
    (hacc : 2 * v₁ - 3 * v₂ - 1 ≠ 0)
    (hv_nz1 : ((v₁ : K) - ((2 : K) * (v₃ : K)) + (1 : K)) ≠ 0)
    (hv_nz2 : (v₃ : K) ≠ 0)
    (hv_nz3 : (((2 : K) * (v₁ : K)) - ((3 : K) * (v₂ : K)) - (1 : K)) ≠ 0)
    (hs_nz1 : (((18 : K) * s * (v₁ : K)) - ((9 : K) * s * (v₂ : K)) - ((27 : K) * s * (v₃ : K)) + ((9 : K) * s) + ((2 : K) * (v₃ : K))) ≠ 0)
    (hs_nz2 : (((42 : K) * s * (v₁ : K)) - ((9 : K) * s * (v₂ : K)) - ((9 : K) * s * (v₃ : K)) + ((33 : K) * s) - ((4 : K) * (v₁ : K)) + ((6 : K) * (v₂ : K)) + (2 : K)) ≠ 0)
    (hs_nz3 : (s - (2 : K)) ≠ 0) :
    XTCondQ (.XE (.TE 0)) 0 ((v₂) * 1 + (-v₂)) ⟨4, 0, [1]⟩ ⟨4, 0, [c₂ * ((((1 : K)) / (c₂)))]⟩ ∧
    XTCondQ (.XL) (match (.XE (.TE 0) : XTMode) with | .XL => 0 | .XR => (v₂) * 1 + (-v₂) | .XE _ => 0) ((v₃) * 1 + (-v₁ - 1))
      (xtAddJ (.XE (.TE 0)) ⟨4, 0, [1]⟩ ⟨4, 0, [c₂ * ((((1 : K)) / (c₂)))]⟩) ⟨4, 1, [(2 : K)]⟩ ∧
    JPDivOK ⟨4, 0, [-((c₁) * ((((1 : K)) / (c₂))))]⟩ (xtAddJ (.XL) (xtAddJ (.XE (.TE 0)) ⟨4, 0, [1]⟩ ⟨4, 0, [c₂ * ((((1 : K)) / (c₂)))]⟩) ⟨4, 1, [(2 : K)]⟩) ⟨4, 0, [(((-c₁)) / ((2 : K) * c₂))]⟩ ∧
    JPDivOK (jpMul ⟨4, 1, [(2 : K)]⟩ ⟨4, 0, [(((-c₁)) / ((2 : K) * c₂))]⟩) ⟨4, 0, [(((1 : K)) / (c₂))]⟩ ⟨4, 1, [(-c₁)]⟩ := by
  try generalize h__d5 : (((42 : K) * s * (v₁ : K)) - ((9 : K) * s * (v₂ : K)) - ((9 : K) * s * (v₃ : K)) + ((33 : K) * s) - ((4 : K) * (v₁ : K)) + ((6 : K) * (v₂ : K)) + (2 : K)) = d__5 at *
  try generalize h__d4 : (((18 : K) * s * (v₁ : K)) - ((9 : K) * s * (v₂ : K)) - ((27 : K) * s * (v₃ : K)) + ((9 : K) * s) + ((2 : K) * (v₃ : K))) = d__4 at *
  try generalize h__d3 : (((2 : K) * (v₁ : K)) - ((3 : K) * (v₂ : K)) - (1 : K)) = d__3 at *
  try generalize h__d1 : ((v₁ : K) - ((2 : K) * (v₃ : K)) + (1 : K)) = d__1 at *
  try generalize h__d6 : (s - (2 : K)) = d__6 at *
  refine ⟨⟨by b1_om, by b1_om, by b1_om, by b1_zto, by b1_nz_goal (by norm_num : (2 : K) ≠ 0)⟩, (by b1_om),
    ⟨by b1_om, by b1_nz_goal (by norm_num : (2 : K) ≠ 0), by b1_om, by b1_om, by b1_eq⟩,
    ⟨by b1_om, by b1_nz_goal (div_ne_zero ((by norm_num : (1 : K) ≠ 0)) (hc2)), by b1_om, by b1_om, by b1_eq⟩⟩

set_option linter.unusedVariables false in
private theorem c1b_Bm_mid_s0b_M3_cond {K : Type u} [Field K] [CharZero K]
    (v₁ v₂ v₃ : ℤ) {c₁ c₂ s : K}
    (hc1 : c₁ ≠ 0) (hc2 : c₂ ≠ 0) (hs : s ≠ 0)
    (hv2 : v₂ ≤ -2)
    (hv3 : v₃ ≠ 0)
    (hlo : -v₂ < v₃ - v₁)
    (hhi : v₃ - v₁ < -2 * v₂ - 1)
    (hd3 : v₁ - 2 * v₃ + 1 ≠ 0)
    (hacc : 2 * v₁ - 3 * v₂ - 1 ≠ 0)
    (hv_nz1 : ((v₁ : K) - ((2 : K) * (v₃ : K)) + (1 : K)) ≠ 0)
    (hv_nz2 : (v₃ : K) ≠ 0)
    (hv_nz3 : (((2 : K) * (v₁ : K)) - ((3 : K) * (v₂ : K)) - (1 : K)) ≠ 0)
    (hs_nz1 : (((18 : K) * s * (v₁ : K)) - ((9 : K) * s * (v₂ : K)) - ((27 : K) * s * (v₃ : K)) + ((9 : K) * s) + ((2 : K) * (v₃ : K))) ≠ 0)
    (hs_nz2 : (((42 : K) * s * (v₁ : K)) - ((9 : K) * s * (v₂ : K)) - ((9 : K) * s * (v₃ : K)) + ((33 : K) * s) - ((4 : K) * (v₁ : K)) + ((6 : K) * (v₂ : K)) + (2 : K)) ≠ 0)
    (hs_nz3 : (s - (2 : K)) ≠ 0) :
    XTCondQ (.XE (.TE 0)) 0 ((v₂) * 1 + (-v₂)) ⟨4, 0, [1]⟩ ⟨4, 0, [c₂ * ((((3 : K)) / (c₂)))]⟩ ∧
    XTCondQ (.XL) (match (.XE (.TE 0) : XTMode) with | .XL => 0 | .XR => (v₂) * 1 + (-v₂) | .XE _ => 0) ((v₃) * 1 + (-v₁ - 1))
      (xtAddJ (.XE (.TE 0)) ⟨4, 0, [1]⟩ ⟨4, 0, [c₂ * ((((3 : K)) / (c₂)))]⟩) ⟨4, 1, [(1 : K)]⟩ ∧
    JPDivOK ⟨4, 0, [-((c₁) * ((((3 : K)) / (c₂))))]⟩ (xtAddJ (.XL) (xtAddJ (.XE (.TE 0)) ⟨4, 0, [1]⟩ ⟨4, 0, [c₂ * ((((3 : K)) / (c₂)))]⟩) ⟨4, 1, [(1 : K)]⟩) ⟨4, 0, [(((-(3 : K) * c₁)) / ((4 : K) * c₂))]⟩ ∧
    JPDivOK (jpMul ⟨4, 1, [(1 : K)]⟩ ⟨4, 0, [(((-(3 : K) * c₁)) / ((4 : K) * c₂))]⟩) ⟨4, 0, [(((3 : K)) / (c₂))]⟩ ⟨4, 1, [(((-c₁)) / ((4 : K)))]⟩ := by
  try generalize h__d5 : (((42 : K) * s * (v₁ : K)) - ((9 : K) * s * (v₂ : K)) - ((9 : K) * s * (v₃ : K)) + ((33 : K) * s) - ((4 : K) * (v₁ : K)) + ((6 : K) * (v₂ : K)) + (2 : K)) = d__5 at *
  try generalize h__d4 : (((18 : K) * s * (v₁ : K)) - ((9 : K) * s * (v₂ : K)) - ((27 : K) * s * (v₃ : K)) + ((9 : K) * s) + ((2 : K) * (v₃ : K))) = d__4 at *
  try generalize h__d3 : (((2 : K) * (v₁ : K)) - ((3 : K) * (v₂ : K)) - (1 : K)) = d__3 at *
  try generalize h__d1 : ((v₁ : K) - ((2 : K) * (v₃ : K)) + (1 : K)) = d__1 at *
  try generalize h__d6 : (s - (2 : K)) = d__6 at *
  refine ⟨⟨by b1_om, by b1_om, by b1_om, by b1_zto, by b1_nz_goal (by norm_num : (4 : K) ≠ 0)⟩, (by b1_om),
    ⟨by b1_om, by b1_nz_goal (by norm_num : (4 : K) ≠ 0), by b1_om, by b1_om, by b1_eq⟩,
    ⟨by b1_om, by b1_nz_goal (div_ne_zero ((by norm_num : (3 : K) ≠ 0)) (hc2)), by b1_om, by b1_om, by b1_eq⟩⟩

set_option linter.unusedVariables false in
private theorem c1b_Bm_mid_s0b_M4_cond {K : Type u} [Field K] [CharZero K]
    (v₁ v₂ v₃ : ℤ) {c₁ c₂ s : K}
    (hc1 : c₁ ≠ 0) (hc2 : c₂ ≠ 0) (hs : s ≠ 0)
    (hv2 : v₂ ≤ -2)
    (hv3 : v₃ ≠ 0)
    (hlo : -v₂ < v₃ - v₁)
    (hhi : v₃ - v₁ < -2 * v₂ - 1)
    (hd3 : v₁ - 2 * v₃ + 1 ≠ 0)
    (hacc : 2 * v₁ - 3 * v₂ - 1 ≠ 0)
    (hv_nz1 : ((v₁ : K) - ((2 : K) * (v₃ : K)) + (1 : K)) ≠ 0)
    (hv_nz2 : (v₃ : K) ≠ 0)
    (hv_nz3 : (((2 : K) * (v₁ : K)) - ((3 : K) * (v₂ : K)) - (1 : K)) ≠ 0)
    (hs_nz1 : (((18 : K) * s * (v₁ : K)) - ((9 : K) * s * (v₂ : K)) - ((27 : K) * s * (v₃ : K)) + ((9 : K) * s) + ((2 : K) * (v₃ : K))) ≠ 0)
    (hs_nz2 : (((42 : K) * s * (v₁ : K)) - ((9 : K) * s * (v₂ : K)) - ((9 : K) * s * (v₃ : K)) + ((33 : K) * s) - ((4 : K) * (v₁ : K)) + ((6 : K) * (v₂ : K)) + (2 : K)) ≠ 0)
    (hs_nz3 : (s - (2 : K)) ≠ 0) :
    XTCondQ (.XE (.TE 0)) 0 ((v₂) * 1 + (-v₂)) ⟨4, 0, [1]⟩ ⟨4, 0, [c₂ * ((((1 : K)) / (c₂)))]⟩ ∧
    XTCondQ (.XL) (match (.XE (.TE 0) : XTMode) with | .XL => 0 | .XR => (v₂) * 1 + (-v₂) | .XE _ => 0) ((v₃) * 1 + (-v₁ - 1))
      (xtAddJ (.XE (.TE 0)) ⟨4, 0, [1]⟩ ⟨4, 0, [c₂ * ((((1 : K)) / (c₂)))]⟩) ⟨4, 1, [(3 : K)]⟩ ∧
    JPDivOK ⟨4, 0, [-((c₁) * ((((1 : K)) / (c₂))))]⟩ (xtAddJ (.XL) (xtAddJ (.XE (.TE 0)) ⟨4, 0, [1]⟩ ⟨4, 0, [c₂ * ((((1 : K)) / (c₂)))]⟩) ⟨4, 1, [(3 : K)]⟩) ⟨4, 0, [(((-c₁)) / ((2 : K) * c₂))]⟩ ∧
    JPDivOK (jpMul ⟨4, 1, [(3 : K)]⟩ ⟨4, 0, [(((-c₁)) / ((2 : K) * c₂))]⟩) ⟨4, 0, [(((1 : K)) / (c₂))]⟩ ⟨4, 1, [(((-(3 : K) * c₁)) / ((2 : K)))]⟩ := by
  try generalize h__d5 : (((42 : K) * s * (v₁ : K)) - ((9 : K) * s * (v₂ : K)) - ((9 : K) * s * (v₃ : K)) + ((33 : K) * s) - ((4 : K) * (v₁ : K)) + ((6 : K) * (v₂ : K)) + (2 : K)) = d__5 at *
  try generalize h__d4 : (((18 : K) * s * (v₁ : K)) - ((9 : K) * s * (v₂ : K)) - ((27 : K) * s * (v₃ : K)) + ((9 : K) * s) + ((2 : K) * (v₃ : K))) = d__4 at *
  try generalize h__d3 : (((2 : K) * (v₁ : K)) - ((3 : K) * (v₂ : K)) - (1 : K)) = d__3 at *
  try generalize h__d1 : ((v₁ : K) - ((2 : K) * (v₃ : K)) + (1 : K)) = d__1 at *
  try generalize h__d6 : (s - (2 : K)) = d__6 at *
  refine ⟨⟨by b1_om, by b1_om, by b1_om, by b1_zto, by b1_nz_goal (by norm_num : (2 : K) ≠ 0)⟩, (by b1_om),
    ⟨by b1_om, by b1_nz_goal (by norm_num : (2 : K) ≠ 0), by b1_om, by b1_om, by b1_eq⟩,
    ⟨by b1_om, by b1_nz_goal (div_ne_zero ((by norm_num : (1 : K) ≠ 0)) (hc2)), by b1_om, by b1_om, by b1_eq⟩⟩

set_option linter.unusedVariables false in
private theorem c1b_Bm_mid_s0b_M5_cond {K : Type u} [Field K] [CharZero K]
    (v₁ v₂ v₃ : ℤ) {c₁ c₂ s : K}
    (hc1 : c₁ ≠ 0) (hc2 : c₂ ≠ 0) (hs : s ≠ 0)
    (hv2 : v₂ ≤ -2)
    (hv3 : v₃ ≠ 0)
    (hlo : -v₂ < v₃ - v₁)
    (hhi : v₃ - v₁ < -2 * v₂ - 1)
    (hd3 : v₁ - 2 * v₃ + 1 ≠ 0)
    (hacc : 2 * v₁ - 3 * v₂ - 1 ≠ 0)
    (hv_nz1 : ((v₁ : K) - ((2 : K) * (v₃ : K)) + (1 : K)) ≠ 0)
    (hv_nz2 : (v₃ : K) ≠ 0)
    (hv_nz3 : (((2 : K) * (v₁ : K)) - ((3 : K) * (v₂ : K)) - (1 : K)) ≠ 0)
    (hs_nz1 : (((18 : K) * s * (v₁ : K)) - ((9 : K) * s * (v₂ : K)) - ((27 : K) * s * (v₃ : K)) + ((9 : K) * s) + ((2 : K) * (v₃ : K))) ≠ 0)
    (hs_nz2 : (((42 : K) * s * (v₁ : K)) - ((9 : K) * s * (v₂ : K)) - ((9 : K) * s * (v₃ : K)) + ((33 : K) * s) - ((4 : K) * (v₁ : K)) + ((6 : K) * (v₂ : K)) + (2 : K)) ≠ 0)
    (hs_nz3 : (s - (2 : K)) ≠ 0) :
    XTCondQ (.XE (.TE 0)) 0 ((v₂) * 1 + (-v₂)) ⟨4, 0, [1]⟩ ⟨4, 0, [c₂ * ((((2 : K)) / (c₂)))]⟩ ∧
    XTCondQ (.XL) (match (.XE (.TE 0) : XTMode) with | .XL => 0 | .XR => (v₂) * 1 + (-v₂) | .XE _ => 0) ((v₃) * 1 + (-v₁ - 1))
      (xtAddJ (.XE (.TE 0)) ⟨4, 0, [1]⟩ ⟨4, 0, [c₂ * ((((2 : K)) / (c₂)))]⟩) ⟨4, 1, [(3 : K)]⟩ ∧
    JPDivOK ⟨4, 0, [-((c₁) * ((((2 : K)) / (c₂))))]⟩ (xtAddJ (.XL) (xtAddJ (.XE (.TE 0)) ⟨4, 0, [1]⟩ ⟨4, 0, [c₂ * ((((2 : K)) / (c₂)))]⟩) ⟨4, 1, [(3 : K)]⟩) ⟨3, 0, [(((-(2 : K) * c₁)) / ((3 : K) * c₂))]⟩ ∧
    JPDivOK (jpMul ⟨4, 1, [(3 : K)]⟩ ⟨3, 0, [(((-(2 : K) * c₁)) / ((3 : K) * c₂))]⟩) ⟨4, 0, [(((2 : K)) / (c₂))]⟩ ⟨3, 1, [(-c₁)]⟩ := by
  try generalize h__d5 : (((42 : K) * s * (v₁ : K)) - ((9 : K) * s * (v₂ : K)) - ((9 : K) * s * (v₃ : K)) + ((33 : K) * s) - ((4 : K) * (v₁ : K)) + ((6 : K) * (v₂ : K)) + (2 : K)) = d__5 at *
  try generalize h__d4 : (((18 : K) * s * (v₁ : K)) - ((9 : K) * s * (v₂ : K)) - ((27 : K) * s * (v₃ : K)) + ((9 : K) * s) + ((2 : K) * (v₃ : K))) = d__4 at *
  try generalize h__d3 : (((2 : K) * (v₁ : K)) - ((3 : K) * (v₂ : K)) - (1 : K)) = d__3 at *
  try generalize h__d1 : ((v₁ : K) - ((2 : K) * (v₃ : K)) + (1 : K)) = d__1 at *
  try generalize h__d6 : (s - (2 : K)) = d__6 at *
  refine ⟨⟨by b1_om, by b1_om, by b1_om, by b1_zto, by b1_nz_goal (by norm_num : (3 : K) ≠ 0)⟩, (by b1_om),
    ⟨by b1_om, by b1_nz_goal (by norm_num : (3 : K) ≠ 0), by b1_om, by b1_om, by b1_eq⟩,
    ⟨by b1_om, by b1_nz_goal (div_ne_zero ((by norm_num : (2 : K) ≠ 0)) (hc2)), by b1_om, by b1_om, by b1_eq⟩⟩

set_option linter.unusedVariables false in
set_option maxHeartbeats 2400000 in
private theorem c1b_Bm_mid_s0b_L0_cond {K : Type u} [Field K] [CharZero K]
    (v₁ v₂ v₃ : ℤ) {c₁ c₂ s : K}
    (hc1 : c₁ ≠ 0) (hc2 : c₂ ≠ 0) (hs : s ≠ 0)
    (hv2 : v₂ ≤ -2)
    (hv3 : v₃ ≠ 0)
    (hlo : -v₂ < v₃ - v₁)
    (hhi : v₃ - v₁ < -2 * v₂ - 1)
    (hd3 : v₁ - 2 * v₃ + 1 ≠ 0)
    (hacc : 2 * v₁ - 3 * v₂ - 1 ≠ 0)
    (hv_nz1 : ((v₁ : K) - ((2 : K) * (v₃ : K)) + (1 : K)) ≠ 0)
    (hv_nz2 : (v₃ : K) ≠ 0)
    (hv_nz3 : (((2 : K) * (v₁ : K)) - ((3 : K) * (v₂ : K)) - (1 : K)) ≠ 0)
    (hs_nz1 : (((18 : K) * s * (v₁ : K)) - ((9 : K) * s * (v₂ : K)) - ((27 : K) * s * (v₃ : K)) + ((9 : K) * s) + ((2 : K) * (v₃ : K))) ≠ 0)
    (hs_nz2 : (((42 : K) * s * (v₁ : K)) - ((9 : K) * s * (v₂ : K)) - ((9 : K) * s * (v₃ : K)) + ((33 : K) * s) - ((4 : K) * (v₁ : K)) + ((6 : K) * (v₂ : K)) + (2 : K)) ≠ 0)
    (hs_nz3 : (s - (2 : K)) ≠ 0) :
    B1StepStgCond ⟨.XE (.TL), .XR, .XE (.TL), .XL, .XL, .XE (.TR), .XL, .XL, .XL, .XE (.TE 0), .XL, .XR, .XR, .XL, .XE (.TE 0), .XL⟩ (v₁) (v₂) (v₃) (c₁) c₂
      ⟨(-v₁ - 1), 0, (-v₂), (v₁ - v₂)⟩ ⟨(-v₁ - 1), 0, (-v₂), (v₁ - v₂)⟩ ⟨(-v₁ - 1), 0, (-v₂), (v₁ - v₂)⟩
      ⟨⟨4, 1, [s]⟩, ⟨4, 1, [(((-c₁ * s)) / ((2 : K)))]⟩, ⟨4, 0, [(((1 : K)) / (c₂))]⟩, ⟨4, 0, [(((-c₁)) / ((2 : K) * c₂))]⟩⟩
      ⟨⟨4, 1, [(1 : K)]⟩, ⟨4, 1, [(((-c₁)) / ((3 : K)))]⟩, ⟨4, 0, [(((2 : K)) / (c₂))]⟩, ⟨4, 0, [(((-(2 : K) * c₁)) / ((3 : K) * c₂))]⟩⟩
      ⟨⟨4, 1, [(2 : K)]⟩, ⟨4, 1, [(-c₁)]⟩, ⟨4, 0, [(((1 : K)) / (c₂))]⟩, ⟨4, 0, [(((-c₁)) / ((2 : K) * c₂))]⟩⟩
      ⟨(-2 * v₁ + v₃ - 2), (-v₁ + v₃ - 1), (-v₁ - v₂ + v₃ - 1), (-v₂ + v₃ - 1)⟩ ⟨(-v₃), (v₁ + v₂ - v₃ + 2), (-2 * v₂ - 1), (v₁ - v₂)⟩ ⟨(-v₃), (v₁ - v₃ + 1), (-v₂), (v₁ - v₂)⟩
      ⟨⟨4, 1, [(((-c₁ * s)) / ((2 : K) * c₂))]⟩,
       ⟨4, 1, [(((-(2 : K) * c₁)) / ((3 : K) * c₂))]⟩,
       ⟨4, 1, [(((-c₁)) / (c₂))]⟩,
       ⟨4, 2, [s]⟩,
       ⟨4, 1, [(((2 : K)) / (c₂)), (((-(2 : K) * c₁ * s)) / (c₂))]⟩,
       ⟨4, 1, [(((-c₁ * s)) / (c₂ * c₂))]⟩,
       ⟨4, 0, [(((-c₁)) / ((2 : K) * c₂ * c₂)), (((c₁ * c₁ * s)) / ((2 : K) * c₂ * c₂))]⟩,
       ⟨4, 0, [(((c₁ * c₁)) / ((3 : K) * c₂ * c₂))]⟩,
       ⟨4, 3, [(((-c₁ * s)) / (c₂))]⟩,
       ⟨4, 1, [(((-c₁ * c₁ * c₁)) / ((3 : K) * c₂ * c₂ * c₂))]⟩,
       ⟨4, 2, [(((-c₁ * c₁ * c₁ * s)) / ((6 : K) * c₂ * c₂))]⟩,
       ⟨4, 3, [((((2 : K) * c₁ * c₁ * s)) / ((3 : K) * c₂))]⟩,
       ⟨4, 2, [(((-c₁ * c₁)) / ((3 : K) * c₂)), (((-c₁ * c₁ * c₁ * s)) / ((3 : K) * c₂))]⟩,
       ⟨4, 3, [(((-c₁ * c₁ * c₁ * s)) / ((3 : K) * c₂ * c₂ * c₂))]⟩,
       ⟨4, 2, [(((-c₁ * s)) / ((2 : K)))]⟩,
       ⟨4, 1, [(((-c₁)) / (c₂))]⟩,
       ⟨4, -1, [(((-c₂ * c₂)) / (c₁ * s)), (-c₂ * c₂)]⟩,
       ⟨4, 0, [(((-(2 : K) * c₁)) / ((3 : K)))]⟩,
       ⟨4, 0, [(1 : K), (-c₁ * s)]⟩,
       ⟨4, 0, [(1 : K), (c₁ * s)]⟩,
       ⟨4, 0, [(1 : K), (-c₁ * s)]⟩,
       ⟨4, 0, [c₁, (-(v₁ : K) * c₁ * c₁ * s), ((((v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * s * s - (v₁ : K) * c₁ * c₁ * c₁ * s * s)) / ((2 : K))), (((-(v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * s * s * s + (3 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * s * s * s - (2 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * s * s * s)) / ((6 : K)))]⟩,
       ⟨1, 0, [c₂]⟩,
       ⟨1, 0, [(1 : K)]⟩,
       ⟨1, 0, [c₁]⟩,
       ⟨1, 0, [c₂]⟩,
       ⟨4, 0, [(1 : K), ((v₃ : K) * c₁ * s), ((((v₃ : K) * (v₃ : K) * c₁ * c₁ * s * s - (v₃ : K) * c₁ * c₁ * s * s)) / ((2 : K))), ((((v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * s * s * s - (3 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * s * s * s + (2 : K) * (v₃ : K) * c₁ * c₁ * c₁ * s * s * s)) / ((6 : K)))]⟩,
       ⟨3, 0, [c₁, (-(v₁ : K) * c₁ * c₁ * s), ((((v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * s * s - (v₁ : K) * c₁ * c₁ * c₁ * s * s)) / ((2 : K)))]⟩,
       ⟨4, 0, [c₂, (-(v₂ : K) * c₁ * c₂ * s), ((((v₂ : K) * (v₂ : K) * c₁ * c₁ * c₂ * s * s - (v₂ : K) * c₁ * c₁ * c₂ * s * s)) / ((2 : K))), (((-(v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂ * s * s * s + (3 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂ * s * s * s - (2 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂ * s * s * s)) / ((6 : K)))]⟩,
       ⟨3, 0, [(1 : K), (-(v₃ : K) * c₁ * s), ((((v₃ : K) * (v₃ : K) * c₁ * c₁ * s * s - (v₃ : K) * c₁ * c₁ * s * s)) / ((2 : K)))]⟩,
       ⟨4, 1, [((((2 : K) * c₁)) / (c₂)), (((-(2 : K) * (v₁ : K) * c₁ * c₁ * s - (2 : K) * c₁ * c₁ * s)) / (c₂)), ((((v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * s * s + (v₁ : K) * c₁ * c₁ * c₁ * s * s)) / (c₂)), (((-(v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * s * s * s + (v₁ : K) * c₁ * c₁ * c₁ * c₁ * s * s * s)) / ((3 : K) * c₂))]⟩,
       ⟨1, 1, [(2 : K)]⟩,
       ⟨1, 2, [((((2 : K) * c₁)) / (c₂))]⟩,
       ⟨1, 1, [(((-c₁ * c₁ * s)) / (c₂ * c₂))]⟩,
       ⟨4, 0, [(1 : K)]⟩,
       ⟨3, 0, [(((c₁ * c₁)) / ((3 : K) * c₂ * c₂)), (((-(v₃ : K) * c₁ * c₁ * c₁ * s)) / ((3 : K) * c₂ * c₂)), ((((v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s * s - (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s * s)) / ((6 : K) * c₂ * c₂))]⟩,
       ⟨4, 0, [(((-c₁ * c₁ * c₁)) / ((6 : K) * c₂ * c₂ * c₂)), ((((v₂ : K) * c₁ * c₁ * c₁ * c₁ * s + c₁ * c₁ * c₁ * c₁ * s)) / ((6 : K) * c₂ * c₂ * c₂)), (((-(v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s)) / ((12 : K) * c₂ * c₂ * c₂)), ((((v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s - (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s)) / ((36 : K) * c₂ * c₂ * c₂))]⟩,
       ⟨3, 0, [(((-c₁ * c₁)) / ((6 : K) * c₂ * c₂)), ((((v₁ : K) * c₁ * c₁ * c₁ * s + c₁ * c₁ * c₁ * s)) / ((2 : K) * c₂ * c₂)), (((-(v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * s * s - (v₁ : K) * c₁ * c₁ * c₁ * c₁ * s * s)) / ((4 : K) * c₂ * c₂))]⟩,
       ⟨4, 0, [(((c₁ * c₁ * c₁)) / ((6 : K) * c₂ * c₂ * c₂)), (((-(v₂ : K) * c₁ * c₁ * c₁ * c₁ * s - c₁ * c₁ * c₁ * c₁ * s)) / ((6 : K) * c₂ * c₂ * c₂)), ((((v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s + (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s)) / ((12 : K) * c₂ * c₂ * c₂)), (((-(v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s + (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s)) / ((36 : K) * c₂ * c₂ * c₂))]⟩,
       ⟨4, 1, [(((-c₁ * c₁ * c₁ * c₁)) / ((3 : K) * c₂ * c₂ * c₂ * c₂)), ((((v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s + (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s - (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s + (2 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s)) / ((3 : K) * c₂ * c₂ * c₂ * c₂)), (((-(v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (2 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s + (2 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (3 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s + (2 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (3 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s + (5 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (2 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s)) / ((6 : K) * c₂ * c₂ * c₂ * c₂)), ((((v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s + (3 : K) * (v₁ : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s - (3 : K) * (v₁ : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s + (3 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s + (3 : K) * (v₁ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s - (6 : K) * (v₁ : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s + (6 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s + (3 : K) * (v₁ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s - (12 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s + (2 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s + (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s - (3 : K) * (v₂ : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s + (3 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s + (3 : K) * (v₂ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s - (12 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s + (2 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s - (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s + (9 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s - (14 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s)) / ((18 : K) * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨4, 1, [(((-c₁ * c₁ * c₁ * c₁)) / ((3 : K) * c₂ * c₂ * c₂ * c₂)), ((((v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s + (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s + (2 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s)) / ((3 : K) * c₂ * c₂ * c₂ * c₂)), (((-(v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (2 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (3 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (3 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (2 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s)) / ((6 : K) * c₂ * c₂ * c₂ * c₂)), ((((v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s + (3 : K) * (v₁ : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s + (3 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s + (3 : K) * (v₁ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s + (6 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s + (2 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s + (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s + (3 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s + (2 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s)) / ((18 : K) * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨4, 1, [(((-c₁ * c₁ * c₁ * c₁)) / ((6 : K) * c₂ * c₂ * c₂ * c₂)), ((((v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s + c₁ * c₁ * c₁ * c₁ * c₁ * s)) / ((6 : K) * c₂ * c₂ * c₂ * c₂)), (((-(v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s)) / ((12 : K) * c₂ * c₂ * c₂ * c₂)), ((((v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s - (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s)) / ((36 : K) * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨3, 1, [(((-(2 : K) * c₁ * c₁ * c₁)) / ((3 : K) * c₂ * c₂ * c₂)), ((((4 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * s + (4 : K) * c₁ * c₁ * c₁ * c₁ * s)) / ((3 : K) * c₂ * c₂ * c₂)), (((-(5 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s + (4 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (8 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s + (5 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (3 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s)) / ((3 : K) * c₂ * c₂ * c₂))]⟩,
       ⟨3, 1, [(((-(2 : K) * c₁ * c₁ * c₁)) / ((3 : K) * c₂ * c₂ * c₂)), ((((4 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * s + (4 : K) * c₁ * c₁ * c₁ * c₁ * s)) / ((3 : K) * c₂ * c₂ * c₂)), (((-(5 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s + (4 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (8 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s + (5 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (3 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s)) / ((3 : K) * c₂ * c₂ * c₂))]⟩,
       ⟨4, 0, [(-(1 : K)), ((v₃ : K) * c₁ * s), (((-(v₃ : K) * (v₃ : K) * c₁ * c₁ * s * s - (v₃ : K) * c₁ * c₁ * s * s)) / ((2 : K))), ((((v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * s * s * s + (3 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * s * s * s + (2 : K) * (v₃ : K) * c₁ * c₁ * c₁ * s * s * s)) / ((6 : K)))]⟩,
       ⟨4, 0, [(((-(1 : K))) / ((2 : K))), (((-(v₁ : K) * c₁ * s + (v₃ : K) * c₁ * s - c₁ * s)) / ((2 : K))), (((-(v₁ : K) * (v₁ : K) * c₁ * c₁ * s * s + (2 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * s * s - (3 : K) * (v₁ : K) * c₁ * c₁ * s * s - (v₃ : K) * (v₃ : K) * c₁ * c₁ * s * s + (v₃ : K) * c₁ * c₁ * s * s - (2 : K) * c₁ * c₁ * s * s)) / ((4 : K))), (((-(v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * s * s * s + (3 : K) * (v₁ : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * s * s * s - (6 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * s * s * s - (3 : K) * (v₁ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * s * s * s + (6 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * s * s * s - (11 : K) * (v₁ : K) * c₁ * c₁ * c₁ * s * s * s + (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * s * s * s + (5 : K) * (v₃ : K) * c₁ * c₁ * c₁ * s * s * s - (6 : K) * c₁ * c₁ * c₁ * s * s * s)) / ((12 : K)))]⟩,
       ⟨3, 0, [(((-(2 : K) * c₂)) / (c₁)), ((2 : K) * (v₁ : K) * c₂ * s - (2 : K) * (v₂ : K) * c₂ * s + (2 : K) * (v₃ : K) * c₂ * s), (-(2 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₂ * s * s + (2 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₂ * s * s + (2 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₂ * s * s - (v₁ : K) * c₁ * c₂ * s * s - (v₂ : K) * (v₂ : K) * c₁ * c₂ * s * s + (2 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₂ * s * s - (v₂ : K) * c₁ * c₂ * s * s - (2 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₂ * s * s + (4 : K) * (v₃ : K) * c₁ * c₂ * s * s - c₁ * c₂ * s * s)]⟩,
       ⟨4, 0, [(-(1 : K)), (-(v₃ : K) * c₁ * s), (((-(v₃ : K) * (v₃ : K) * c₁ * c₁ * s * s + (v₃ : K) * c₁ * c₁ * s * s)) / ((2 : K))), (((-(v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * s * s * s + (3 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * s * s * s - (2 : K) * (v₃ : K) * c₁ * c₁ * c₁ * s * s * s)) / ((6 : K)))]⟩,
       ⟨4, 0, [(-(2 : K)), ((2 : K) * (v₁ : K) * c₁ * s - (2 : K) * (v₃ : K) * c₁ * s + (2 : K) * c₁ * s), (-(v₁ : K) * (v₁ : K) * c₁ * c₁ * s * s + (2 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * s * s - (v₁ : K) * c₁ * c₁ * s * s - (v₃ : K) * (v₃ : K) * c₁ * c₁ * s * s + (3 : K) * (v₃ : K) * c₁ * c₁ * s * s), ((((v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * s * s * s - (3 : K) * (v₁ : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * s * s * s + (3 : K) * (v₁ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * s * s * s - (6 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * s * s * s - (v₁ : K) * c₁ * c₁ * c₁ * s * s * s - (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * s * s * s + (6 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * s * s * s - (5 : K) * (v₃ : K) * c₁ * c₁ * c₁ * s * s * s)) / ((3 : K)))]⟩,
       ⟨3, 0, [(((-c₁)) / ((2 : K) * c₂)), (((-(v₁ : K) * c₁ * c₁ * s + (v₂ : K) * c₁ * c₁ * s - (v₃ : K) * c₁ * c₁ * s)) / ((2 : K) * c₂)), ((((2 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * s * s - (6 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * s * s + (v₁ : K) * c₁ * c₁ * c₁ * s * s - (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * s * s + (2 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * s * s + (v₂ : K) * c₁ * c₁ * c₁ * s * s - (4 : K) * (v₃ : K) * c₁ * c₁ * c₁ * s * s + c₁ * c₁ * c₁ * s * s)) / ((4 : K) * c₂))]⟩,
       ⟨⟨4, 2, [(-s), (-(v₃ : K) * c₁ * s * s), (((-(v₃ : K) * (v₃ : K) * c₁ * c₁ * s * s * s + (v₃ : K) * c₁ * c₁ * s * s * s)) / ((2 : K))), (((-(v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * s * s * s * s + (3 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * s * s * s * s - (2 : K) * (v₃ : K) * c₁ * c₁ * c₁ * s * s * s * s)) / ((6 : K)))]⟩, ⟨4, 2, [(c₁ * s), (-(v₁ : K) * c₁ * c₁ * s * s + (v₃ : K) * c₁ * c₁ * s * s - c₁ * c₁ * s * s), ((((v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * s * s * s - (2 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * s * s * s + (v₁ : K) * c₁ * c₁ * c₁ * s * s * s + (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * s * s * s - (3 : K) * (v₃ : K) * c₁ * c₁ * c₁ * s * s * s)) / ((2 : K))), (((-(v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * s * s * s * s + (3 : K) * (v₁ : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s * s * s * s - (3 : K) * (v₁ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s * s * s * s + (6 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s * s * s * s + (v₁ : K) * c₁ * c₁ * c₁ * c₁ * s * s * s * s + (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s * s * s * s - (6 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s * s * s * s + (5 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s * s * s * s)) / ((6 : K)))]⟩, ⟨4, 1, [(((-(2 : K))) / (c₂)), (((-(2 : K) * (v₃ : K) * c₁ * s + (2 : K) * c₁ * s)) / (c₂)), (((-(v₃ : K) * (v₃ : K) * c₁ * c₁ * s * s + (3 : K) * (v₃ : K) * c₁ * c₁ * s * s)) / (c₂)), (((-(v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * s * s * s + (6 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * s * s * s - (5 : K) * (v₃ : K) * c₁ * c₁ * c₁ * s * s * s)) / ((3 : K) * c₂))]⟩, ⟨4, 1, [((((2 : K) * c₁)) / (c₂)), (((-(2 : K) * (v₁ : K) * c₁ * c₁ * s + (2 : K) * (v₃ : K) * c₁ * c₁ * s - (2 : K) * c₁ * c₁ * s)) / (c₂)), ((((v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * s * s - (2 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * s * s + (v₁ : K) * c₁ * c₁ * c₁ * s * s + (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * s * s - (3 : K) * (v₃ : K) * c₁ * c₁ * c₁ * s * s)) / (c₂)), (((-(v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * s * s * s + (3 : K) * (v₁ : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s * s * s - (3 : K) * (v₁ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s * s * s + (6 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s * s * s + (v₁ : K) * c₁ * c₁ * c₁ * c₁ * s * s * s + (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s * s * s - (6 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s * s * s + (5 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s * s * s)) / ((3 : K) * c₂))]⟩⟩,
       ⟨⟨3, 0, [(-(1 : K)), ((v₃ : K) * c₁ * s), (((-(v₃ : K) * (v₃ : K) * c₁ * c₁ * s * s - (v₃ : K) * c₁ * c₁ * s * s)) / ((2 : K)))]⟩, ⟨3, -1, [(((-c₂)) / ((2 : K) * s)), (((-(v₁ : K) * c₁ * c₂ + (v₂ : K) * c₁ * c₂ - c₁ * c₂)) / ((2 : K))), ((((2 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₂ * s - (4 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₂ * s - (v₁ : K) * c₁ * c₁ * c₂ * s - (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₂ * s + (3 : K) * (v₂ : K) * c₁ * c₁ * c₂ * s + (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₂ * s - (5 : K) * (v₃ : K) * c₁ * c₁ * c₂ * s + c₁ * c₁ * c₂ * s)) / ((4 : K)))]⟩, ⟨3, 1, [(((-c₁ * s)) / (c₂ * c₂))]⟩, ⟨3, 0, [(((-c₁)) / ((2 : K) * c₂)), (((-(v₁ : K) * c₁ * c₁ * s + (v₂ : K) * c₁ * c₁ * s - (v₃ : K) * c₁ * c₁ * s)) / ((2 : K) * c₂)), ((((2 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * s * s - (6 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * s * s + (v₁ : K) * c₁ * c₁ * c₁ * s * s - (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * s * s + (2 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * s * s + (v₂ : K) * c₁ * c₁ * c₁ * s * s - (4 : K) * (v₃ : K) * c₁ * c₁ * c₁ * s * s + c₁ * c₁ * c₁ * s * s)) / ((4 : K) * c₂))]⟩⟩,
       ⟨⟨1, 0, [(((-(1 : K))) / ((2 : K)))]⟩, ⟨1, 0, [((c₁) / ((3 : K)))]⟩, ⟨1, 0, [(((1 : K)) / (c₂))]⟩, ⟨1, 0, [(((-(2 : K) * c₁)) / ((3 : K) * c₂))]⟩⟩⟩ := by
  dsimp (config := { zeta := true, beta := true, iota := true, proj := true }) only [B1StepStgCond]
  try generalize h__d5 : (((42 : K) * s * (v₁ : K)) - ((9 : K) * s * (v₂ : K)) - ((9 : K) * s * (v₃ : K)) + ((33 : K) * s) - ((4 : K) * (v₁ : K)) + ((6 : K) * (v₂ : K)) + (2 : K)) = d__5 at *
  try generalize h__d4 : (((18 : K) * s * (v₁ : K)) - ((9 : K) * s * (v₂ : K)) - ((27 : K) * s * (v₃ : K)) + ((9 : K) * s) + ((2 : K) * (v₃ : K))) = d__4 at *
  try generalize h__d3 : (((2 : K) * (v₁ : K)) - ((3 : K) * (v₂ : K)) - (1 : K)) = d__3 at *
  try generalize h__d1 : ((v₁ : K) - ((2 : K) * (v₃ : K)) + (1 : K)) = d__1 at *
  try generalize h__d6 : (s - (2 : K)) = d__6 at *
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
private theorem c1b_Bm_mid_s0b_L1_cond {K : Type u} [Field K] [CharZero K]
    (v₁ v₂ v₃ : ℤ) {c₁ c₂ s : K}
    (hc1 : c₁ ≠ 0) (hc2 : c₂ ≠ 0) (hs : s ≠ 0)
    (hv2 : v₂ ≤ -2)
    (hv3 : v₃ ≠ 0)
    (hlo : -v₂ < v₃ - v₁)
    (hhi : v₃ - v₁ < -2 * v₂ - 1)
    (hd3 : v₁ - 2 * v₃ + 1 ≠ 0)
    (hacc : 2 * v₁ - 3 * v₂ - 1 ≠ 0)
    (hv_nz1 : ((v₁ : K) - ((2 : K) * (v₃ : K)) + (1 : K)) ≠ 0)
    (hv_nz2 : (v₃ : K) ≠ 0)
    (hv_nz3 : (((2 : K) * (v₁ : K)) - ((3 : K) * (v₂ : K)) - (1 : K)) ≠ 0)
    (hs_nz1 : (((18 : K) * s * (v₁ : K)) - ((9 : K) * s * (v₂ : K)) - ((27 : K) * s * (v₃ : K)) + ((9 : K) * s) + ((2 : K) * (v₃ : K))) ≠ 0)
    (hs_nz2 : (((42 : K) * s * (v₁ : K)) - ((9 : K) * s * (v₂ : K)) - ((9 : K) * s * (v₃ : K)) + ((33 : K) * s) - ((4 : K) * (v₁ : K)) + ((6 : K) * (v₂ : K)) + (2 : K)) ≠ 0)
    (hs_nz3 : (s - (2 : K)) ≠ 0) :
    B1StepStgCond ⟨.XE (.TL), .XR, .XE (.TL), .XL, .XL, .XE (.TR), .XL, .XL, .XL, .XL, .XL, .XR, .XR, .XL, .XE (.TE 1), .XL⟩ (v₁) (v₂) (v₃) (c₁) c₂
      ⟨(-2 * v₁ + v₃ - 2), (-v₁ + v₃ - 1), (-v₁ - v₂ + v₃ - 1), (-v₂ + v₃ - 1)⟩ ⟨(-v₁ - 1), 0, (-v₂), (v₁ - v₂)⟩ ⟨(-v₁ - 1), 0, (-v₂), (v₁ - v₂)⟩
      ⟨⟨4, 2, [(-s), (-(v₃ : K) * c₁ * s * s), (((-(v₃ : K) * (v₃ : K) * c₁ * c₁ * s * s * s + (v₃ : K) * c₁ * c₁ * s * s * s)) / ((2 : K))), (((-(v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * s * s * s * s + (3 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * s * s * s * s - (2 : K) * (v₃ : K) * c₁ * c₁ * c₁ * s * s * s * s)) / ((6 : K)))]⟩, ⟨4, 2, [(c₁ * s), (-(v₁ : K) * c₁ * c₁ * s * s + (v₃ : K) * c₁ * c₁ * s * s - c₁ * c₁ * s * s), ((((v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * s * s * s - (2 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * s * s * s + (v₁ : K) * c₁ * c₁ * c₁ * s * s * s + (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * s * s * s - (3 : K) * (v₃ : K) * c₁ * c₁ * c₁ * s * s * s)) / ((2 : K))), (((-(v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * s * s * s * s + (3 : K) * (v₁ : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s * s * s * s - (3 : K) * (v₁ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s * s * s * s + (6 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s * s * s * s + (v₁ : K) * c₁ * c₁ * c₁ * c₁ * s * s * s * s + (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s * s * s * s - (6 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s * s * s * s + (5 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s * s * s * s)) / ((6 : K)))]⟩, ⟨4, 1, [(((-(2 : K))) / (c₂)), (((-(2 : K) * (v₃ : K) * c₁ * s + (2 : K) * c₁ * s)) / (c₂)), (((-(v₃ : K) * (v₃ : K) * c₁ * c₁ * s * s + (3 : K) * (v₃ : K) * c₁ * c₁ * s * s)) / (c₂)), (((-(v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * s * s * s + (6 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * s * s * s - (5 : K) * (v₃ : K) * c₁ * c₁ * c₁ * s * s * s)) / ((3 : K) * c₂))]⟩, ⟨4, 1, [((((2 : K) * c₁)) / (c₂)), (((-(2 : K) * (v₁ : K) * c₁ * c₁ * s + (2 : K) * (v₃ : K) * c₁ * c₁ * s - (2 : K) * c₁ * c₁ * s)) / (c₂)), ((((v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * s * s - (2 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * s * s + (v₁ : K) * c₁ * c₁ * c₁ * s * s + (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * s * s - (3 : K) * (v₃ : K) * c₁ * c₁ * c₁ * s * s)) / (c₂)), (((-(v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * s * s * s + (3 : K) * (v₁ : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s * s * s - (3 : K) * (v₁ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s * s * s + (6 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s * s * s + (v₁ : K) * c₁ * c₁ * c₁ * c₁ * s * s * s + (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s * s * s - (6 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s * s * s + (5 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s * s * s)) / ((3 : K) * c₂))]⟩⟩
      ⟨⟨4, 1, [(1 : K)]⟩, ⟨4, 1, [(((-c₁)) / ((4 : K)))]⟩, ⟨4, 0, [(((3 : K)) / (c₂))]⟩, ⟨4, 0, [(((-(3 : K) * c₁)) / ((4 : K) * c₂))]⟩⟩
      ⟨⟨4, 1, [(3 : K)]⟩, ⟨4, 1, [(((-(3 : K) * c₁)) / ((2 : K)))]⟩, ⟨4, 0, [(((1 : K)) / (c₂))]⟩, ⟨4, 0, [(((-c₁)) / ((2 : K) * c₂))]⟩⟩
      ⟨(-3 * v₁ + 2 * v₃ - 3), (-2 * v₁ + 2 * v₃ - 2), (-2 * v₁ - v₂ + 2 * v₃ - 2), (-v₁ - v₂ + 2 * v₃ - 2)⟩ ⟨(-v₃), (v₁ + v₂ - v₃ + 2), (-v₁ - 2 * v₂ + v₃ - 2), (-v₂ + v₃ - 1)⟩ ⟨(-v₃), (2 * v₁ - 2 * v₃ + 2), (-v₂), (2 * v₁ - v₂ - v₃ + 1)⟩
      ⟨⟨4, 3, [(((-(2 : K) * c₁ * s)) / (c₂)), ((((2 : K) * (v₁ : K) * c₁ * c₁ * s * s - (4 : K) * (v₃ : K) * c₁ * c₁ * s * s + (2 : K) * c₁ * c₁ * s * s)) / (c₂)), (((-(v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * s * s * s + (4 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * s * s * s - (v₁ : K) * c₁ * c₁ * c₁ * s * s * s - (4 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * s * s * s + (6 : K) * (v₃ : K) * c₁ * c₁ * c₁ * s * s * s)) / (c₂)), ((((v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * s * s * s * s - (6 : K) * (v₁ : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s * s * s * s + (12 : K) * (v₁ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s * s * s * s - (12 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s * s * s * s - (v₁ : K) * c₁ * c₁ * c₁ * c₁ * s * s * s * s - (8 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s * s * s * s + (24 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s * s * s * s - (10 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s * s * s * s)) / ((3 : K) * c₂))]⟩,
       ⟨4, 1, [(((-(3 : K) * c₁)) / ((4 : K) * c₂))]⟩,
       ⟨4, 1, [(((-(3 : K) * c₁)) / ((2 : K) * c₂))]⟩,
       ⟨4, 3, [(-s), (-(v₃ : K) * c₁ * s * s), (((-(v₃ : K) * (v₃ : K) * c₁ * c₁ * s * s * s + (v₃ : K) * c₁ * c₁ * s * s * s)) / ((2 : K))), (((-(v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * s * s * s * s + (3 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * s * s * s * s - (2 : K) * (v₃ : K) * c₁ * c₁ * c₁ * s * s * s * s)) / ((6 : K)))]⟩,
       ⟨4, 2, [(((-(6 : K))) / (c₂)), (((-(12 : K) * (v₃ : K) * c₁ * s + (21 : K) * c₁ * s)) / ((2 : K) * c₂)), (((-(6 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * s * s + (27 : K) * (v₃ : K) * c₁ * c₁ * s * s)) / ((2 : K) * c₂)), (((-(4 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * s * s * s + (33 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * s * s * s - (29 : K) * (v₃ : K) * c₁ * c₁ * c₁ * s * s * s)) / ((4 : K) * c₂))]⟩,
       ⟨4, 2, [((((3 : K) * c₁ * s)) / ((2 : K) * c₂ * c₂)), ((((3 : K) * (v₃ : K) * c₁ * c₁ * s * s)) / ((2 : K) * c₂ * c₂)), ((((3 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * s * s * s - (3 : K) * (v₃ : K) * c₁ * c₁ * c₁ * s * s * s)) / ((4 : K) * c₂ * c₂)), ((((v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s * s * s * s - (3 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s * s * s * s + (2 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s * s * s * s)) / ((4 : K) * c₂ * c₂))]⟩,
       ⟨4, 1, [((((2 : K) * c₁)) / (c₂ * c₂)), (((-(4 : K) * (v₁ : K) * c₁ * c₁ * s + (4 : K) * (v₃ : K) * c₁ * c₁ * s - (7 : K) * c₁ * c₁ * s)) / ((2 : K) * c₂ * c₂)), ((((2 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * s * s - (4 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * s * s + (5 : K) * (v₁ : K) * c₁ * c₁ * c₁ * s * s + (2 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * s * s - (9 : K) * (v₃ : K) * c₁ * c₁ * c₁ * s * s + (3 : K) * c₁ * c₁ * c₁ * s * s)) / ((2 : K) * c₂ * c₂)), (((-(4 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * s * s * s + (12 : K) * (v₁ : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s * s * s - (9 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * s * s * s - (12 : K) * (v₁ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s * s * s + (42 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s * s * s - (5 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * s * s * s + (4 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s * s * s - (33 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s * s * s + (47 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s * s * s)) / ((12 : K) * c₂ * c₂))]⟩,
       ⟨4, 0, [((((3 : K) * c₁ * c₁)) / ((8 : K) * c₂ * c₂))]⟩,
       ⟨4, 5, [(((-(6 : K) * c₁ * s)) / (c₂)), ((((6 : K) * (v₁ : K) * c₁ * c₁ * s * s - (12 : K) * (v₃ : K) * c₁ * c₁ * s * s + (6 : K) * c₁ * c₁ * s * s)) / (c₂)), (((-(3 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * s * s * s + (12 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * s * s * s - (3 : K) * (v₁ : K) * c₁ * c₁ * c₁ * s * s * s - (12 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * s * s * s + (18 : K) * (v₃ : K) * c₁ * c₁ * c₁ * s * s * s)) / (c₂)), ((((v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * s * s * s * s - (6 : K) * (v₁ : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s * s * s * s + (12 : K) * (v₁ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s * s * s * s - (12 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s * s * s * s - (v₁ : K) * c₁ * c₁ * c₁ * c₁ * s * s * s * s - (8 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s * s * s * s + (24 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s * s * s * s - (10 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s * s * s * s)) / (c₂))]⟩,
       ⟨4, 2, [((((9 : K) * c₁ * c₁ * c₁)) / ((4 : K) * c₂ * c₂ * c₂)), (((-(9 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * s + (9 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s - (9 : K) * c₁ * c₁ * c₁ * c₁ * s)) / ((4 : K) * c₂ * c₂ * c₂)), ((((9 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (18 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s + (9 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s + (9 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (27 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s)) / ((8 : K) * c₂ * c₂ * c₂)), (((-(3 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s + (9 : K) * (v₁ : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s - (9 : K) * (v₁ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s + (18 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s + (3 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s + (3 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s - (18 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s + (15 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s)) / ((8 : K) * c₂ * c₂ * c₂))]⟩,
       ⟨4, 3, [((((3 : K) * c₁ * c₁ * c₁ * s)) / ((8 : K) * c₂ * c₂)), (((-(3 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * s * s + (3 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s * s - (3 : K) * c₁ * c₁ * c₁ * c₁ * s * s)) / ((8 : K) * c₂ * c₂)), ((((3 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s - (6 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s + (3 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s + (3 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s - (9 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s)) / ((16 : K) * c₂ * c₂)), (((-(v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s + (3 : K) * (v₁ : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s - (3 : K) * (v₁ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s + (6 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s + (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s + (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s - (6 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s + (5 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s)) / ((16 : K) * c₂ * c₂))]⟩,
       ⟨4, 4, [(((-(9 : K) * c₁ * c₁ * s)) / ((8 : K) * c₂)), (((-(9 : K) * (v₃ : K) * c₁ * c₁ * c₁ * s * s)) / ((8 : K) * c₂)), (((-(9 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s * s * s + (9 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s * s * s)) / ((16 : K) * c₂)), (((-(3 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s + (9 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s - (6 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s)) / ((16 : K) * c₂))]⟩,
       ⟨4, 3, [((((3 : K) * c₁ * c₁)) / ((2 : K) * c₂)), (((-(12 : K) * (v₁ : K) * c₁ * c₁ * c₁ * s + (12 : K) * (v₃ : K) * c₁ * c₁ * c₁ * s - (3 : K) * c₁ * c₁ * c₁ * s)) / ((8 : K) * c₂)), ((((6 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * s * s - (12 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s * s - (3 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * s * s + (6 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s * s - (9 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s * s - (9 : K) * c₁ * c₁ * c₁ * c₁ * s * s)) / ((8 : K) * c₂)), (((-(4 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s + (12 : K) * (v₁ : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s + (9 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s - (12 : K) * (v₁ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s + (6 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s + (13 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s + (4 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s - (15 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s - (7 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s)) / ((16 : K) * c₂))]⟩,
       ⟨4, 5, [(((-(9 : K) * c₁ * c₁ * c₁ * s)) / ((4 : K) * c₂ * c₂ * c₂)), ((((9 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * s * s - (18 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s * s + (9 : K) * c₁ * c₁ * c₁ * c₁ * s * s)) / ((4 : K) * c₂ * c₂ * c₂)), (((-(9 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s + (36 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s - (9 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s - (36 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s + (54 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s)) / ((8 : K) * c₂ * c₂ * c₂)), ((((3 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s - (18 : K) * (v₁ : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s + (36 : K) * (v₁ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s - (36 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s - (3 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s - (24 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s + (72 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s - (30 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s)) / ((8 : K) * c₂ * c₂ * c₂))]⟩,
       ⟨4, 3, [(c₁ * s), (-(v₁ : K) * c₁ * c₁ * s * s + (v₃ : K) * c₁ * c₁ * s * s - c₁ * c₁ * s * s), ((((v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * s * s * s - (2 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * s * s * s + (v₁ : K) * c₁ * c₁ * c₁ * s * s * s + (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * s * s * s - (3 : K) * (v₃ : K) * c₁ * c₁ * c₁ * s * s * s)) / ((2 : K))), (((-(v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * s * s * s * s + (3 : K) * (v₁ : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s * s * s * s - (3 : K) * (v₁ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s * s * s * s + (6 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s * s * s * s + (v₁ : K) * c₁ * c₁ * c₁ * c₁ * s * s * s * s + (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s * s * s * s - (6 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s * s * s * s + (5 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s * s * s * s)) / ((6 : K)))]⟩,
       ⟨4, 2, [((((6 : K) * c₁)) / (c₂)), (((-(6 : K) * (v₁ : K) * c₁ * c₁ * s + (6 : K) * (v₃ : K) * c₁ * c₁ * s - (6 : K) * c₁ * c₁ * s)) / (c₂)), ((((3 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * s * s - (6 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * s * s + (3 : K) * (v₁ : K) * c₁ * c₁ * c₁ * s * s + (3 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * s * s - (9 : K) * (v₃ : K) * c₁ * c₁ * c₁ * s * s)) / (c₂)), (((-(v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * s * s * s + (3 : K) * (v₁ : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s * s * s - (3 : K) * (v₁ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s * s * s + (6 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s * s * s + (v₁ : K) * c₁ * c₁ * c₁ * c₁ * s * s * s + (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s * s * s - (6 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s * s * s + (5 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s * s * s)) / (c₂))]⟩,
       ⟨4, -2, [((((2 : K) * c₂ * c₂)) / ((3 : K) * c₁ * s)), (((-(4 : K) * (v₃ : K) * c₂ * c₂ + (3 : K) * c₂ * c₂)) / ((6 : K))), ((((2 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₂ * c₂ * s - (v₃ : K) * c₁ * c₂ * c₂ * s)) / ((6 : K))), (((-(4 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₂ * c₂ * s * s - (3 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₂ * c₂ * s * s + (v₃ : K) * c₁ * c₁ * c₂ * c₂ * s * s)) / ((36 : K)))]⟩,
       ⟨4, -1, [((((3 : K) * c₁)) / ((16 : K))), ((((3 : K) * (v₁ : K) * c₁ * c₁ * s - (3 : K) * (v₃ : K) * c₁ * c₁ * s + (3 : K) * c₁ * c₁ * s)) / ((16 : K))), ((((3 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * s * s - (6 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * s * s + (9 : K) * (v₁ : K) * c₁ * c₁ * c₁ * s * s + (3 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * s * s - (3 : K) * (v₃ : K) * c₁ * c₁ * c₁ * s * s + (6 : K) * c₁ * c₁ * c₁ * s * s)) / ((32 : K))), ((((v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * s * s * s - (3 : K) * (v₁ : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s * s * s + (6 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * s * s * s + (3 : K) * (v₁ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s * s * s - (6 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s * s * s + (11 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * s * s * s - (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s * s * s - (5 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s * s * s + (6 : K) * c₁ * c₁ * c₁ * c₁ * s * s * s)) / ((32 : K)))]⟩,
       ⟨4, 0, [(1 : K), (((-(7 : K) * c₁ * s)) / ((4 : K)))]⟩,
       ⟨4, 0, [(1 : K), ((((3 : K) * c₁ * s)) / ((4 : K)))]⟩,
       ⟨4, 0, [(1 : K), (((-(3 : K) * c₁ * s)) / ((4 : K)))]⟩,
       ⟨4, 0, [c₁, (((-(7 : K) * (v₁ : K) * c₁ * c₁ * s)) / ((4 : K))), ((((49 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * s * s - (49 : K) * (v₁ : K) * c₁ * c₁ * c₁ * s * s)) / ((32 : K))), (((-(343 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * s * s * s + (1029 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * s * s * s - (686 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * s * s * s)) / ((384 : K)))]⟩,
       ⟨1, 0, [c₂]⟩,
       ⟨1, 0, [(1 : K)]⟩,
       ⟨1, 0, [c₁]⟩,
       ⟨1, 0, [c₂]⟩,
       ⟨4, 0, [(1 : K), ((((3 : K) * (v₃ : K) * c₁ * s)) / ((4 : K))), ((((9 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * s * s - (9 : K) * (v₃ : K) * c₁ * c₁ * s * s)) / ((32 : K))), ((((9 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * s * s * s - (27 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * s * s * s + (18 : K) * (v₃ : K) * c₁ * c₁ * c₁ * s * s * s)) / ((128 : K)))]⟩,
       ⟨1, 0, [c₁]⟩,
       ⟨3, 0, [c₂, (((-(3 : K) * (v₂ : K) * c₁ * c₂ * s)) / ((4 : K))), ((((9 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₂ * s * s - (9 : K) * (v₂ : K) * c₁ * c₁ * c₂ * s * s)) / ((32 : K)))]⟩,
       ⟨4, 0, [(1 : K), (((-(3 : K) * (v₃ : K) * c₁ * s)) / ((4 : K))), ((((9 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * s * s - (9 : K) * (v₃ : K) * c₁ * c₁ * s * s)) / ((32 : K))), (((-(9 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * s * s * s + (27 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * s * s * s - (18 : K) * (v₃ : K) * c₁ * c₁ * c₁ * s * s * s)) / ((128 : K)))]⟩,
       ⟨4, 2, [(((-(6 : K) * c₁)) / (c₂)), ((((21 : K) * (v₁ : K) * c₁ * c₁ * s - (12 : K) * (v₃ : K) * c₁ * c₁ * s + (21 : K) * c₁ * c₁ * s)) / ((2 : K) * c₂)), (((-(147 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * s * s + (168 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * s * s - (147 : K) * (v₁ : K) * c₁ * c₁ * c₁ * s * s - (48 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * s * s + (216 : K) * (v₃ : K) * c₁ * c₁ * c₁ * s * s)) / ((16 : K) * c₂)), ((((343 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * s * s * s - (588 : K) * (v₁ : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s * s * s + (336 : K) * (v₁ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s * s * s - (924 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s * s * s - (343 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * s * s * s - (64 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s * s * s + (528 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s * s * s - (464 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s * s * s)) / ((64 : K) * c₂))]⟩,
       ⟨1, 2, [(-(6 : K))]⟩,
       ⟨1, 4, [((((36 : K) * c₁)) / (c₂))]⟩,
       ⟨1, 2, [((((3 : K) * c₁ * c₁ * s)) / ((2 : K) * c₂ * c₂))]⟩,
       ⟨4, 0, [(1 : K)]⟩,
       ⟨4, 0, [((((3 : K) * c₁ * c₁)) / ((8 : K) * c₂ * c₂)), (((-(9 : K) * (v₃ : K) * c₁ * c₁ * c₁ * s)) / ((32 : K) * c₂ * c₂)), ((((27 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s * s - (27 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s * s)) / ((256 : K) * c₂ * c₂)), (((-(27 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s + (81 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s - (54 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s)) / ((1024 : K) * c₂ * c₂))]⟩,
       ⟨3, 1, [((((3 : K) * c₁ * c₁ * c₁)) / ((4 : K) * c₂ * c₂ * c₂)), (((-(12 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * s - (9 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s + (12 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s - (21 : K) * c₁ * c₁ * c₁ * c₁ * s)) / ((16 : K) * c₂ * c₂ * c₂)), ((((48 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s + (72 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (96 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s + (120 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s + (27 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (72 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s + (99 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s + (48 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (216 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s + (72 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s)) / ((128 : K) * c₂ * c₂ * c₂))]⟩,
       ⟨4, 0, [((((3 : K) * c₁ * c₁)) / ((8 : K) * c₂ * c₂))]⟩,
       ⟨3, 1, [(((-(3 : K) * c₁ * c₁ * c₁)) / ((4 : K) * c₂ * c₂ * c₂)), ((((12 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * s + (9 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s - (12 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s + (21 : K) * c₁ * c₁ * c₁ * c₁ * s)) / ((16 : K) * c₂ * c₂ * c₂)), (((-(48 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (72 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s + (96 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (120 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (27 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s + (72 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (99 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (48 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s + (216 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (72 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s)) / ((128 : K) * c₂ * c₂ * c₂))]⟩,
       ⟨3, 3, [(((-(9 : K) * c₁ * c₁ * c₁ * c₁)) / ((2 : K) * c₂ * c₂ * c₂ * c₂)), ((((99 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s + (27 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s - (99 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s + (126 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s)) / ((8 : K) * c₂ * c₂ * c₂ * c₂)), (((-(1089 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (594 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s + (2178 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (2187 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (81 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s + (594 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (675 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (1089 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s + (3141 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (1098 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s)) / ((64 : K) * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨3, 3, [(((-(9 : K) * c₁ * c₁ * c₁ * c₁)) / ((2 : K) * c₂ * c₂ * c₂ * c₂)), ((((99 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s + (27 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s - (72 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s + (126 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s)) / ((8 : K) * c₂ * c₂ * c₂ * c₂)), (((-(1089 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (594 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s + (1584 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (2187 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (81 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s + (432 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (675 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (576 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s + (2304 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (1098 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s)) / ((64 : K) * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 3, [(((-(9 : K) * c₁ * c₁ * c₁ * c₁)) / ((2 : K) * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨3, 3, [((((27 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * s - (54 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s + (27 : K) * c₁ * c₁ * c₁ * c₁ * s)) / ((16 : K) * c₂ * c₂ * c₂)), (((-(297 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s + (810 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (297 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (432 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s + (810 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s)) / ((128 : K) * c₂ * c₂ * c₂)), ((((837 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s - (2943 : K) * (v₁ : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s + (3051 : K) * (v₁ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s - (3618 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s - (837 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s - (1026 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s + (4401 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s - (999 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s)) / ((512 : K) * c₂ * c₂ * c₂))]⟩,
       ⟨3, 3, [((((27 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * s - (54 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s + (27 : K) * c₁ * c₁ * c₁ * c₁ * s)) / ((16 : K) * c₂ * c₂ * c₂)), (((-(297 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s + (810 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (297 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (432 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s + (810 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s)) / ((128 : K) * c₂ * c₂ * c₂)), ((((837 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s - (2943 : K) * (v₁ : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s + (3051 : K) * (v₁ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s - (3618 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s - (837 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s - (1026 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s + (4401 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s - (999 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s)) / ((512 : K) * c₂ * c₂ * c₂))]⟩,
       ⟨3, 0, [(-(1 : K)), ((((3 : K) * (v₃ : K) * c₁ * s)) / ((4 : K))), (((-(9 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * s * s - (9 : K) * (v₃ : K) * c₁ * c₁ * s * s)) / ((32 : K)))]⟩,
       ⟨1, 0, [(-(1 : K))]⟩,
       ⟨3, 0, [((((3 : K) * (v₁ : K) * c₂ * s - (6 : K) * (v₃ : K) * c₂ * s + (3 : K) * c₂ * s)) / ((8 : K))), ((((33 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₂ * s * s + (18 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₂ * s * s - (108 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₂ * s * s + (117 : K) * (v₁ : K) * c₁ * c₂ * s * s - (36 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₂ * s * s + (18 : K) * (v₂ : K) * c₁ * c₂ * s * s + (84 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₂ * s * s - (144 : K) * (v₃ : K) * c₁ * c₂ * s * s + (84 : K) * c₁ * c₂ * s * s)) / ((64 : K))), ((((93 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₂ * s * s * s + (99 : K) * (v₁ : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₂ * s * s * s - (426 : K) * (v₁ : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₂ * s * s * s + (657 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₂ * s * s * s + (27 : K) * (v₁ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₂ * s * s * s - (324 : K) * (v₁ : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₂ * s * s * s + (378 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₂ * s * s * s + (636 : K) * (v₁ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₂ * s * s * s - (1554 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₂ * s * s * s + (1374 : K) * (v₁ : K) * c₁ * c₁ * c₂ * s * s * s - (54 : K) * (v₂ : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₂ * s * s * s + (27 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₂ * s * s * s + (252 : K) * (v₂ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₂ * s * s * s - (486 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₂ * s * s * s + (279 : K) * (v₂ : K) * c₁ * c₁ * c₂ * s * s * s - (312 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₂ * s * s * s + (792 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₂ * s * s * s - (1272 : K) * (v₃ : K) * c₁ * c₁ * c₂ * s * s * s + (810 : K) * c₁ * c₁ * c₂ * s * s * s)) / ((256 : K)))]⟩,
       ⟨1, 0, [(-(1 : K))]⟩,
       ⟨1, 0, [(-(1 : K))]⟩,
       ⟨3, 0, [(((8 : K)) / ((3 : K) * c₂ * s * ((v₁ : K) - ((2 : K) * (v₃ : K)) + (1 : K)))), (((-(11 : K) * (v₁ : K) * (v₁ : K) * c₁ - (6 : K) * (v₁ : K) * (v₂ : K) * c₁ + (36 : K) * (v₁ : K) * (v₃ : K) * c₁ - (39 : K) * (v₁ : K) * c₁ + (12 : K) * (v₂ : K) * (v₃ : K) * c₁ - (6 : K) * (v₂ : K) * c₁ - (28 : K) * (v₃ : K) * (v₃ : K) * c₁ + (48 : K) * (v₃ : K) * c₁ - (28 : K) * c₁)) / ((3 : K) * c₂ * ((v₁ : K) - ((2 : K) * (v₃ : K)) + (1 : K)) * ((v₁ : K) - ((2 : K) * (v₃ : K)) + (1 : K)))), ((((59 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * s + (66 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * s - (384 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * s + (358 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * s + (18 : K) * (v₁ : K) * (v₁ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * s - (348 : K) * (v₁ : K) * (v₁ : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * s + (282 : K) * (v₁ : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * s + (920 : K) * (v₁ : K) * (v₁ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * s - (1668 : K) * (v₁ : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * s + (783 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * s - (72 : K) * (v₁ : K) * (v₂ : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * s + (36 : K) * (v₁ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * s + (600 : K) * (v₁ : K) * (v₂ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * s - (900 : K) * (v₁ : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * s + (366 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * s - (960 : K) * (v₁ : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * s + (2616 : K) * (v₁ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * s - (2044 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * s + (728 : K) * (v₁ : K) * c₁ * c₁ * s + (72 : K) * (v₂ : K) * (v₂ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * s - (72 : K) * (v₂ : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * s + (18 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * s - (336 : K) * (v₂ : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * s + (672 : K) * (v₂ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * s - (552 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * s + (150 : K) * (v₂ : K) * c₁ * c₁ * s + (368 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * s - (1424 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * s + (1648 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * s - (760 : K) * (v₃ : K) * c₁ * c₁ * s + (244 : K) * c₁ * c₁ * s)) / ((24 : K) * c₂ * ((v₁ : K) - ((2 : K) * (v₃ : K)) + (1 : K)) * ((v₁ : K) - ((2 : K) * (v₃ : K)) + (1 : K)) * ((v₁ : K) - ((2 : K) * (v₃ : K)) + (1 : K))))]⟩,
       ⟨⟨1, 3, [s]⟩, ⟨1, 3, [(-c₁ * s)]⟩, ⟨1, 2, [(((6 : K)) / (c₂))]⟩, ⟨1, 2, [(((-(6 : K) * c₁)) / (c₂))]⟩⟩,
       ⟨⟨3, 0, [(-(1 : K)), ((((3 : K) * (v₃ : K) * c₁ * s)) / ((4 : K))), (((-(9 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * s * s - (9 : K) * (v₃ : K) * c₁ * c₁ * s * s)) / ((32 : K)))]⟩, ⟨3, -2, [(((-(16 : K) * c₂)) / ((9 : K) * c₁ * s * s * ((v₁ : K) - ((2 : K) * (v₃ : K)) + (1 : K)))), ((((22 : K) * (v₁ : K) * (v₁ : K) * c₂ + (12 : K) * (v₁ : K) * (v₂ : K) * c₂ - (44 : K) * (v₁ : K) * (v₃ : K) * c₂ + (66 : K) * (v₁ : K) * c₂ - (24 : K) * (v₂ : K) * (v₃ : K) * c₂ + (12 : K) * (v₂ : K) * c₂ - (44 : K) * (v₃ : K) * c₂ + (44 : K) * c₂)) / ((9 : K) * s * ((v₁ : K) - ((2 : K) * (v₃ : K)) + (1 : K)) * ((v₁ : K) - ((2 : K) * (v₃ : K)) + (1 : K)))), (((-(59 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₂ - (66 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₂ : K) * c₁ * c₂ + (230 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₃ : K) * c₁ * c₂ - (292 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₂ - (18 : K) * (v₁ : K) * (v₁ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₂ + (264 : K) * (v₁ : K) * (v₁ : K) * (v₂ : K) * (v₃ : K) * c₁ * c₂ - (246 : K) * (v₁ : K) * (v₁ : K) * (v₂ : K) * c₁ * c₂ - (206 : K) * (v₁ : K) * (v₁ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₂ + (654 : K) * (v₁ : K) * (v₁ : K) * (v₃ : K) * c₁ * c₂ - (483 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₂ + (72 : K) * (v₁ : K) * (v₂ : K) * (v₂ : K) * (v₃ : K) * c₁ * c₂ - (36 : K) * (v₁ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₂ - (264 : K) * (v₁ : K) * (v₂ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₂ + (588 : K) * (v₁ : K) * (v₂ : K) * (v₃ : K) * c₁ * c₂ - (294 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₂ - (48 : K) * (v₁ : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₂ - (80 : K) * (v₁ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₂ + (202 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₂ - (326 : K) * (v₁ : K) * c₁ * c₂ - (72 : K) * (v₂ : K) * (v₂ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₂ + (72 : K) * (v₂ : K) * (v₂ : K) * (v₃ : K) * c₁ * c₂ - (18 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₂ - (192 : K) * (v₂ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₂ + (324 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₂ - (114 : K) * (v₂ : K) * c₁ * c₂ + (24 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₂ - (120 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₂ + (318 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₂ - (222 : K) * (v₃ : K) * c₁ * c₂ - (76 : K) * c₁ * c₂)) / ((36 : K) * ((v₁ : K) - ((2 : K) * (v₃ : K)) + (1 : K)) * ((v₁ : K) - ((2 : K) * (v₃ : K)) + (1 : K)) * ((v₁ : K) - ((2 : K) * (v₃ : K)) + (1 : K))))]⟩, ⟨3, 2, [((((3 : K) * c₁ * s)) / ((2 : K) * c₂ * c₂)), ((((3 : K) * (v₃ : K) * c₁ * c₁ * s * s)) / ((2 : K) * c₂ * c₂)), ((((3 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * s * s * s - (3 : K) * (v₃ : K) * c₁ * c₁ * c₁ * s * s * s)) / ((4 : K) * c₂ * c₂))]⟩, ⟨3, 0, [(((8 : K)) / ((3 : K) * c₂ * s * ((v₁ : K) - ((2 : K) * (v₃ : K)) + (1 : K)))), (((-(11 : K) * (v₁ : K) * (v₁ : K) * c₁ - (6 : K) * (v₁ : K) * (v₂ : K) * c₁ + (36 : K) * (v₁ : K) * (v₃ : K) * c₁ - (39 : K) * (v₁ : K) * c₁ + (12 : K) * (v₂ : K) * (v₃ : K) * c₁ - (6 : K) * (v₂ : K) * c₁ - (28 : K) * (v₃ : K) * (v₃ : K) * c₁ + (48 : K) * (v₃ : K) * c₁ - (28 : K) * c₁)) / ((3 : K) * c₂ * ((v₁ : K) - ((2 : K) * (v₃ : K)) + (1 : K)) * ((v₁ : K) - ((2 : K) * (v₃ : K)) + (1 : K)))), ((((59 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * s + (66 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * s - (384 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * s + (358 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * s + (18 : K) * (v₁ : K) * (v₁ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * s - (348 : K) * (v₁ : K) * (v₁ : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * s + (282 : K) * (v₁ : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * s + (920 : K) * (v₁ : K) * (v₁ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * s - (1668 : K) * (v₁ : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * s + (783 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * s - (72 : K) * (v₁ : K) * (v₂ : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * s + (36 : K) * (v₁ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * s + (600 : K) * (v₁ : K) * (v₂ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * s - (900 : K) * (v₁ : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * s + (366 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * s - (960 : K) * (v₁ : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * s + (2616 : K) * (v₁ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * s - (2044 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * s + (728 : K) * (v₁ : K) * c₁ * c₁ * s + (72 : K) * (v₂ : K) * (v₂ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * s - (72 : K) * (v₂ : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * s + (18 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * s - (336 : K) * (v₂ : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * s + (672 : K) * (v₂ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * s - (552 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * s + (150 : K) * (v₂ : K) * c₁ * c₁ * s + (368 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * s - (1424 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * s + (1648 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * s - (760 : K) * (v₃ : K) * c₁ * c₁ * s + (244 : K) * c₁ * c₁ * s)) / ((24 : K) * c₂ * ((v₁ : K) - ((2 : K) * (v₃ : K)) + (1 : K)) * ((v₁ : K) - ((2 : K) * (v₃ : K)) + (1 : K)) * ((v₁ : K) - ((2 : K) * (v₃ : K)) + (1 : K))))]⟩⟩,
       ⟨⟨1, 0, [(-(1 : K))]⟩, ⟨1, -1, [(((-(3 : K) * c₁)) / ((16 : K)))]⟩, ⟨1, 1, [((((3 : K) * (v₁ : K) * c₁ * s - (6 : K) * (v₃ : K) * c₁ * s + (3 : K) * c₁ * s)) / ((4 : K) * c₂))]⟩, ⟨1, 0, [((((9 : K) * (v₁ : K) * c₁ * c₁ * s - (18 : K) * (v₃ : K) * c₁ * c₁ * s + (9 : K) * c₁ * c₁ * s)) / ((64 : K) * c₂))]⟩⟩⟩ := by
  dsimp (config := { zeta := true, beta := true, iota := true, proj := true }) only [B1StepStgCond]
  try generalize h__d5 : (((42 : K) * s * (v₁ : K)) - ((9 : K) * s * (v₂ : K)) - ((9 : K) * s * (v₃ : K)) + ((33 : K) * s) - ((4 : K) * (v₁ : K)) + ((6 : K) * (v₂ : K)) + (2 : K)) = d__5 at *
  try generalize h__d4 : (((18 : K) * s * (v₁ : K)) - ((9 : K) * s * (v₂ : K)) - ((27 : K) * s * (v₃ : K)) + ((9 : K) * s) + ((2 : K) * (v₃ : K))) = d__4 at *
  try generalize h__d3 : (((2 : K) * (v₁ : K)) - ((3 : K) * (v₂ : K)) - (1 : K)) = d__3 at *
  try generalize h__d1 : ((v₁ : K) - ((2 : K) * (v₃ : K)) + (1 : K)) = d__1 at *
  try generalize h__d6 : (s - (2 : K)) = d__6 at *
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
set_option maxHeartbeats 2400000 in
private theorem c1b_Bm_mid_s0b_L2_cond {K : Type u} [Field K] [CharZero K]
    (v₁ v₂ v₃ : ℤ) {c₁ c₂ s : K}
    (hc1 : c₁ ≠ 0) (hc2 : c₂ ≠ 0) (hs : s ≠ 0)
    (hv2 : v₂ ≤ -2)
    (hv3 : v₃ ≠ 0)
    (hlo : -v₂ < v₃ - v₁)
    (hhi : v₃ - v₁ < -2 * v₂ - 1)
    (hd3 : v₁ - 2 * v₃ + 1 ≠ 0)
    (hacc : 2 * v₁ - 3 * v₂ - 1 ≠ 0)
    (hv_nz1 : ((v₁ : K) - ((2 : K) * (v₃ : K)) + (1 : K)) ≠ 0)
    (hv_nz2 : (v₃ : K) ≠ 0)
    (hv_nz3 : (((2 : K) * (v₁ : K)) - ((3 : K) * (v₂ : K)) - (1 : K)) ≠ 0)
    (hs_nz1 : (((18 : K) * s * (v₁ : K)) - ((9 : K) * s * (v₂ : K)) - ((27 : K) * s * (v₃ : K)) + ((9 : K) * s) + ((2 : K) * (v₃ : K))) ≠ 0)
    (hs_nz2 : (((42 : K) * s * (v₁ : K)) - ((9 : K) * s * (v₂ : K)) - ((9 : K) * s * (v₃ : K)) + ((33 : K) * s) - ((4 : K) * (v₁ : K)) + ((6 : K) * (v₂ : K)) + (2 : K)) ≠ 0)
    (hs_nz3 : (s - (2 : K)) ≠ 0) :
    B1StepStgCond ⟨.XE (.TL), .XR, .XE (.TL), .XL, .XL, .XE (.TR), .XL, .XR, .XL, .XR, .XL, .XR, .XR, .XE (.TE 2), .XR, .XL⟩ (v₁) (v₂) (v₃) (c₁) c₂
      ⟨(-v₃), (v₁ + v₂ - v₃ + 2), (-2 * v₂ - 1), (v₁ - v₂)⟩ ⟨(-v₃), (v₁ + v₂ - v₃ + 2), (-v₁ - 2 * v₂ + v₃ - 2), (-v₂ + v₃ - 1)⟩ ⟨(-v₁ - 1), 0, (-v₂), (v₁ - v₂)⟩
      ⟨⟨3, 0, [(-(1 : K)), ((v₃ : K) * c₁ * s), (((-(v₃ : K) * (v₃ : K) * c₁ * c₁ * s * s - (v₃ : K) * c₁ * c₁ * s * s)) / ((2 : K)))]⟩, ⟨3, -1, [(((-c₂)) / ((2 : K) * s)), (((-(v₁ : K) * c₁ * c₂ + (v₂ : K) * c₁ * c₂ - c₁ * c₂)) / ((2 : K))), ((((2 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₂ * s - (4 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₂ * s - (v₁ : K) * c₁ * c₁ * c₂ * s - (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₂ * s + (3 : K) * (v₂ : K) * c₁ * c₁ * c₂ * s + (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₂ * s - (5 : K) * (v₃ : K) * c₁ * c₁ * c₂ * s + c₁ * c₁ * c₂ * s)) / ((4 : K)))]⟩, ⟨3, 1, [(((-c₁ * s)) / (c₂ * c₂))]⟩, ⟨3, 0, [(((-c₁)) / ((2 : K) * c₂)), (((-(v₁ : K) * c₁ * c₁ * s + (v₂ : K) * c₁ * c₁ * s - (v₃ : K) * c₁ * c₁ * s)) / ((2 : K) * c₂)), ((((2 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * s * s - (6 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * s * s + (v₁ : K) * c₁ * c₁ * c₁ * s * s - (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * s * s + (2 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * s * s + (v₂ : K) * c₁ * c₁ * c₁ * s * s - (4 : K) * (v₃ : K) * c₁ * c₁ * c₁ * s * s + c₁ * c₁ * c₁ * s * s)) / ((4 : K) * c₂))]⟩⟩
      ⟨⟨3, 0, [(-(1 : K)), ((((3 : K) * (v₃ : K) * c₁ * s)) / ((4 : K))), (((-(9 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * s * s - (9 : K) * (v₃ : K) * c₁ * c₁ * s * s)) / ((32 : K)))]⟩, ⟨3, -2, [(((-(16 : K) * c₂)) / ((9 : K) * c₁ * s * s * ((v₁ : K) - ((2 : K) * (v₃ : K)) + (1 : K)))), ((((22 : K) * (v₁ : K) * (v₁ : K) * c₂ + (12 : K) * (v₁ : K) * (v₂ : K) * c₂ - (44 : K) * (v₁ : K) * (v₃ : K) * c₂ + (66 : K) * (v₁ : K) * c₂ - (24 : K) * (v₂ : K) * (v₃ : K) * c₂ + (12 : K) * (v₂ : K) * c₂ - (44 : K) * (v₃ : K) * c₂ + (44 : K) * c₂)) / ((9 : K) * s * ((v₁ : K) - ((2 : K) * (v₃ : K)) + (1 : K)) * ((v₁ : K) - ((2 : K) * (v₃ : K)) + (1 : K)))), (((-(59 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₂ - (66 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₂ : K) * c₁ * c₂ + (230 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₃ : K) * c₁ * c₂ - (292 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₂ - (18 : K) * (v₁ : K) * (v₁ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₂ + (264 : K) * (v₁ : K) * (v₁ : K) * (v₂ : K) * (v₃ : K) * c₁ * c₂ - (246 : K) * (v₁ : K) * (v₁ : K) * (v₂ : K) * c₁ * c₂ - (206 : K) * (v₁ : K) * (v₁ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₂ + (654 : K) * (v₁ : K) * (v₁ : K) * (v₃ : K) * c₁ * c₂ - (483 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₂ + (72 : K) * (v₁ : K) * (v₂ : K) * (v₂ : K) * (v₃ : K) * c₁ * c₂ - (36 : K) * (v₁ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₂ - (264 : K) * (v₁ : K) * (v₂ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₂ + (588 : K) * (v₁ : K) * (v₂ : K) * (v₃ : K) * c₁ * c₂ - (294 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₂ - (48 : K) * (v₁ : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₂ - (80 : K) * (v₁ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₂ + (202 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₂ - (326 : K) * (v₁ : K) * c₁ * c₂ - (72 : K) * (v₂ : K) * (v₂ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₂ + (72 : K) * (v₂ : K) * (v₂ : K) * (v₃ : K) * c₁ * c₂ - (18 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₂ - (192 : K) * (v₂ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₂ + (324 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₂ - (114 : K) * (v₂ : K) * c₁ * c₂ + (24 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₂ - (120 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₂ + (318 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₂ - (222 : K) * (v₃ : K) * c₁ * c₂ - (76 : K) * c₁ * c₂)) / ((36 : K) * ((v₁ : K) - ((2 : K) * (v₃ : K)) + (1 : K)) * ((v₁ : K) - ((2 : K) * (v₃ : K)) + (1 : K)) * ((v₁ : K) - ((2 : K) * (v₃ : K)) + (1 : K))))]⟩, ⟨3, 2, [((((3 : K) * c₁ * s)) / ((2 : K) * c₂ * c₂)), ((((3 : K) * (v₃ : K) * c₁ * c₁ * s * s)) / ((2 : K) * c₂ * c₂)), ((((3 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * s * s * s - (3 : K) * (v₃ : K) * c₁ * c₁ * c₁ * s * s * s)) / ((4 : K) * c₂ * c₂))]⟩, ⟨3, 0, [(((8 : K)) / ((3 : K) * c₂ * s * ((v₁ : K) - ((2 : K) * (v₃ : K)) + (1 : K)))), (((-(11 : K) * (v₁ : K) * (v₁ : K) * c₁ - (6 : K) * (v₁ : K) * (v₂ : K) * c₁ + (36 : K) * (v₁ : K) * (v₃ : K) * c₁ - (39 : K) * (v₁ : K) * c₁ + (12 : K) * (v₂ : K) * (v₃ : K) * c₁ - (6 : K) * (v₂ : K) * c₁ - (28 : K) * (v₃ : K) * (v₃ : K) * c₁ + (48 : K) * (v₃ : K) * c₁ - (28 : K) * c₁)) / ((3 : K) * c₂ * ((v₁ : K) - ((2 : K) * (v₃ : K)) + (1 : K)) * ((v₁ : K) - ((2 : K) * (v₃ : K)) + (1 : K)))), ((((59 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * s + (66 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * s - (384 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * s + (358 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * s + (18 : K) * (v₁ : K) * (v₁ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * s - (348 : K) * (v₁ : K) * (v₁ : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * s + (282 : K) * (v₁ : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * s + (920 : K) * (v₁ : K) * (v₁ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * s - (1668 : K) * (v₁ : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * s + (783 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * s - (72 : K) * (v₁ : K) * (v₂ : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * s + (36 : K) * (v₁ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * s + (600 : K) * (v₁ : K) * (v₂ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * s - (900 : K) * (v₁ : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * s + (366 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * s - (960 : K) * (v₁ : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * s + (2616 : K) * (v₁ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * s - (2044 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * s + (728 : K) * (v₁ : K) * c₁ * c₁ * s + (72 : K) * (v₂ : K) * (v₂ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * s - (72 : K) * (v₂ : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * s + (18 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * s - (336 : K) * (v₂ : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * s + (672 : K) * (v₂ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * s - (552 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * s + (150 : K) * (v₂ : K) * c₁ * c₁ * s + (368 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * s - (1424 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * s + (1648 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * s - (760 : K) * (v₃ : K) * c₁ * c₁ * s + (244 : K) * c₁ * c₁ * s)) / ((24 : K) * c₂ * ((v₁ : K) - ((2 : K) * (v₃ : K)) + (1 : K)) * ((v₁ : K) - ((2 : K) * (v₃ : K)) + (1 : K)) * ((v₁ : K) - ((2 : K) * (v₃ : K)) + (1 : K))))]⟩⟩
      ⟨⟨4, 1, [(3 : K)]⟩, ⟨3, 1, [(-c₁)]⟩, ⟨4, 0, [(((2 : K)) / (c₂))]⟩, ⟨3, 0, [(((-(2 : K) * c₁)) / ((3 : K) * c₂))]⟩⟩
      ⟨(-v₃), (v₁ - v₃ + 1), (-v₁ - 2 * v₂ + v₃ - 2), (-2 * v₂ + v₃ - 2)⟩ ⟨(-v₃), (2 * v₂ + 2), (-3 * v₂ - 2), (-v₂ + v₃ - 1)⟩ ⟨(v₂ - v₃ + 1), (v₂ + 1), (v₁ - v₂ - v₃ + 1), (v₁ - v₂)⟩
      ⟨⟨3, 0, [((c₁) / ((2 : K) * c₂)), ((((v₁ : K) * c₁ * c₁ * s - (v₂ : K) * c₁ * c₁ * s)) / ((2 : K) * c₂)), (((-(2 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * s * s + (4 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * s * s - (v₁ : K) * c₁ * c₁ * c₁ * s * s + (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * s * s - (v₂ : K) * c₁ * c₁ * c₁ * s * s - (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * s * s + (5 : K) * (v₃ : K) * c₁ * c₁ * c₁ * s * s - c₁ * c₁ * c₁ * s * s)) / ((4 : K) * c₂))]⟩,
       ⟨3, 0, [(((-(8 : K))) / ((3 : K) * c₂ * s * ((v₁ : K) - ((2 : K) * (v₃ : K)) + (1 : K)))), ((((11 : K) * (v₁ : K) * (v₁ : K) * c₁ + (6 : K) * (v₁ : K) * (v₂ : K) * c₁ - (30 : K) * (v₁ : K) * (v₃ : K) * c₁ + (39 : K) * (v₁ : K) * c₁ - (12 : K) * (v₂ : K) * (v₃ : K) * c₁ + (6 : K) * (v₂ : K) * c₁ + (16 : K) * (v₃ : K) * (v₃ : K) * c₁ - (42 : K) * (v₃ : K) * c₁ + (28 : K) * c₁)) / ((3 : K) * c₂ * ((v₁ : K) - ((2 : K) * (v₃ : K)) + (1 : K)) * ((v₁ : K) - ((2 : K) * (v₃ : K)) + (1 : K)))), (((-(59 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * s - (66 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * s + (318 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * s - (358 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * s - (18 : K) * (v₁ : K) * (v₁ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * s + (312 : K) * (v₁ : K) * (v₁ : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * s - (282 : K) * (v₁ : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * s - (590 : K) * (v₁ : K) * (v₁ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * s + (1350 : K) * (v₁ : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * s - (783 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * s + (72 : K) * (v₁ : K) * (v₂ : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * s - (36 : K) * (v₁ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * s - (456 : K) * (v₁ : K) * (v₂ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * s + (828 : K) * (v₁ : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * s - (366 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * s + (432 : K) * (v₁ : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * s - (1608 : K) * (v₁ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * s + (1606 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * s - (728 : K) * (v₁ : K) * c₁ * c₁ * s - (72 : K) * (v₂ : K) * (v₂ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * s + (72 : K) * (v₂ : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * s - (18 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * s + (192 : K) * (v₂ : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * s - (528 : K) * (v₂ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * s + (516 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * s - (150 : K) * (v₂ : K) * c₁ * c₁ * s - (104 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * s + (680 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * s - (970 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * s + (574 : K) * (v₃ : K) * c₁ * c₁ * s - (244 : K) * c₁ * c₁ * s)) / ((24 : K) * c₂ * ((v₁ : K) - ((2 : K) * (v₃ : K)) + (1 : K)) * ((v₁ : K) - ((2 : K) * (v₃ : K)) + (1 : K)) * ((v₁ : K) - ((2 : K) * (v₃ : K)) + (1 : K))))]⟩,
       ⟨3, 1, [(((-(2 : K) * c₁)) / (c₂))]⟩,
       ⟨3, 0, [(1 : K), (((-(7 : K) * (v₃ : K) * c₁ * s)) / ((4 : K))), ((((49 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * s * s + (25 : K) * (v₃ : K) * c₁ * c₁ * s * s)) / ((32 : K)))]⟩,
       ⟨3, 2, [(((-(3 : K) * c₁ * s)) / (c₂ * c₂)), ((((3 : K) * c₁ * c₁ * s)) / ((2 : K) * c₂ * c₂))]⟩,
       ⟨3, 2, [(((c₁ * c₁ * s)) / (c₂ * c₂ * c₂))]⟩,
       ⟨3, 0, [(((-c₁)) / (c₂ * c₂)), (((-(2 : K) * (v₁ : K) * c₁ * c₁ * s + (2 : K) * (v₂ : K) * c₁ * c₁ * s - (2 : K) * (v₃ : K) * c₁ * c₁ * s + c₁ * c₁)) / ((2 : K) * c₂ * c₂)), ((((2 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * s * s - (6 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * s * s + (v₁ : K) * c₁ * c₁ * c₁ * s * s + (v₁ : K) * c₁ * c₁ * c₁ * s - (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * s * s + (2 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * s * s + (v₂ : K) * c₁ * c₁ * c₁ * s * s - (v₂ : K) * c₁ * c₁ * c₁ * s - (4 : K) * (v₃ : K) * c₁ * c₁ * c₁ * s * s + (v₃ : K) * c₁ * c₁ * c₁ * s + c₁ * c₁ * c₁ * s * s + c₁ * c₁ * c₁ * s)) / ((2 : K) * c₂ * c₂))]⟩,
       ⟨3, 0, [(((-(16 : K) * c₁)) / ((9 : K) * s * c₂ * c₂ * ((v₁ : K) - ((2 : K) * (v₃ : K)) + (1 : K)))), ((((22 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ + (12 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ - (72 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ + (78 : K) * (v₁ : K) * c₁ * c₁ - (24 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ + (12 : K) * (v₂ : K) * c₁ * c₁ + (56 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ - (96 : K) * (v₃ : K) * c₁ * c₁ + (56 : K) * c₁ * c₁)) / ((9 : K) * c₂ * c₂ * ((v₁ : K) - ((2 : K) * (v₃ : K)) + (1 : K)) * ((v₁ : K) - ((2 : K) * (v₃ : K)) + (1 : K)))), (((-(59 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * s - (66 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * s + (384 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * s - (358 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * s - (18 : K) * (v₁ : K) * (v₁ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * s + (348 : K) * (v₁ : K) * (v₁ : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * s - (282 : K) * (v₁ : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * s - (920 : K) * (v₁ : K) * (v₁ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * s + (1668 : K) * (v₁ : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * s - (783 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * s + (72 : K) * (v₁ : K) * (v₂ : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * s - (36 : K) * (v₁ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * s - (600 : K) * (v₁ : K) * (v₂ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * s + (900 : K) * (v₁ : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * s - (366 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * s + (960 : K) * (v₁ : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * s - (2616 : K) * (v₁ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * s + (2044 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * s - (728 : K) * (v₁ : K) * c₁ * c₁ * c₁ * s - (72 : K) * (v₂ : K) * (v₂ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * s + (72 : K) * (v₂ : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * s - (18 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * s + (336 : K) * (v₂ : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * s - (672 : K) * (v₂ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * s + (552 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * s - (150 : K) * (v₂ : K) * c₁ * c₁ * c₁ * s - (368 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * s + (1424 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * s - (1648 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * s + (760 : K) * (v₃ : K) * c₁ * c₁ * c₁ * s - (244 : K) * c₁ * c₁ * c₁ * s)) / ((36 : K) * c₂ * c₂ * ((v₁ : K) - ((2 : K) * (v₃ : K)) + (1 : K)) * ((v₁ : K) - ((2 : K) * (v₃ : K)) + (1 : K)) * ((v₁ : K) - ((2 : K) * (v₃ : K)) + (1 : K))))]⟩,
       ⟨3, 1, [(((-(3 : K) * c₁)) / ((2 : K) * c₂)), (((-(12 : K) * (v₁ : K) * c₁ * c₁ * s + (12 : K) * (v₂ : K) * c₁ * c₁ * s + (9 : K) * (v₃ : K) * c₁ * c₁ * s)) / ((8 : K) * c₂)), ((((96 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * s * s - (120 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * s * s + (48 : K) * (v₁ : K) * c₁ * c₁ * c₁ * s * s - (48 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * s * s - (72 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * s * s + (48 : K) * (v₂ : K) * c₁ * c₁ * c₁ * s * s + (21 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * s * s - (267 : K) * (v₃ : K) * c₁ * c₁ * c₁ * s * s + (48 : K) * c₁ * c₁ * c₁ * s * s)) / ((64 : K) * c₂))]⟩,
       ⟨3, 1, [((((8 : K) * c₁ * c₁)) / ((3 : K) * s * c₂ * c₂ * c₂ * ((v₁ : K) - ((2 : K) * (v₃ : K)) + (1 : K)))), (((-(3 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ - (14 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ + (28 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ - (31 : K) * (v₁ : K) * c₁ * c₁ * c₁ + (28 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ - (14 : K) * (v₂ : K) * c₁ * c₁ * c₁ - (44 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ + (56 : K) * (v₃ : K) * c₁ * c₁ * c₁ - (28 : K) * c₁ * c₁ * c₁)) / ((3 : K) * c₂ * c₂ * c₂ * ((v₁ : K) - ((2 : K) * (v₃ : K)) + (1 : K)) * ((v₁ : K) - ((2 : K) * (v₃ : K)) + (1 : K)))), (((-(29 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * s + (42 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s + (184 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s - (74 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * s + (98 : K) * (v₁ : K) * (v₁ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s - (476 : K) * (v₁ : K) * (v₁ : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s + (426 : K) * (v₁ : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s - (184 : K) * (v₁ : K) * (v₁ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s - (132 : K) * (v₁ : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s + (151 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * s - (392 : K) * (v₁ : K) * (v₂ : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s + (196 : K) * (v₁ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s + (1400 : K) * (v₁ : K) * (v₂ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s - (1844 : K) * (v₁ : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s + (726 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s - (544 : K) * (v₁ : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s + (1512 : K) * (v₁ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s - (1044 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s + (408 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * s + (392 : K) * (v₂ : K) * (v₂ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s - (392 : K) * (v₂ : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s + (98 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s - (1232 : K) * (v₂ : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s + (1984 : K) * (v₂ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s - (1368 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s + (342 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s + (816 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s - (1904 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s + (1840 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s - (728 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s + (212 : K) * c₁ * c₁ * c₁ * c₁ * s)) / ((24 : K) * c₂ * c₂ * c₂ * ((v₁ : K) - ((2 : K) * (v₃ : K)) + (1 : K)) * ((v₁ : K) - ((2 : K) * (v₃ : K)) + (1 : K)) * ((v₁ : K) - ((2 : K) * (v₃ : K)) + (1 : K))))]⟩,
       ⟨3, -1, [(((-(8 : K) * c₁)) / ((9 : K) * c₂ * s * s * ((v₁ : K) - ((2 : K) * (v₃ : K)) + (1 : K)))), ((((3 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ + (14 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ - (14 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ + (23 : K) * (v₁ : K) * c₁ * c₁ - (28 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ + (14 : K) * (v₂ : K) * c₁ * c₁ + (16 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ - (26 : K) * (v₃ : K) * c₁ * c₁ + (20 : K) * c₁ * c₁)) / ((9 : K) * c₂ * s * ((v₁ : K) - ((2 : K) * (v₃ : K)) + (1 : K)) * ((v₁ : K) - ((2 : K) * (v₃ : K)) + (1 : K)))), ((((29 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ - (42 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ - (226 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ + (98 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ - (98 : K) * (v₁ : K) * (v₁ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ + (280 : K) * (v₁ : K) * (v₁ : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ - (314 : K) * (v₁ : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ + (562 : K) * (v₁ : K) * (v₁ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ - (554 : K) * (v₁ : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ + (121 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ + (392 : K) * (v₁ : K) * (v₂ : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ - (196 : K) * (v₁ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ - (616 : K) * (v₁ : K) * (v₂ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ + (1004 : K) * (v₁ : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ - (502 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ - (464 : K) * (v₁ : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ + (888 : K) * (v₁ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ - (826 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ + (64 : K) * (v₁ : K) * c₁ * c₁ * c₁ - (392 : K) * (v₂ : K) * (v₂ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ + (392 : K) * (v₂ : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ - (98 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ + (448 : K) * (v₂ : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ - (752 : K) * (v₂ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ + (724 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ - (230 : K) * (v₂ : K) * c₁ * c₁ * c₁ + (24 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ - (344 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ + (630 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ - (498 : K) * (v₃ : K) * c₁ * c₁ * c₁ + (12 : K) * c₁ * c₁ * c₁)) / ((72 : K) * c₂ * ((v₁ : K) - ((2 : K) * (v₃ : K)) + (1 : K)) * ((v₁ : K) - ((2 : K) * (v₃ : K)) + (1 : K)) * ((v₁ : K) - ((2 : K) * (v₃ : K)) + (1 : K))))]⟩,
       ⟨3, 1, [(((-(8 : K) * c₁)) / ((3 : K) * c₂ * s * ((v₁ : K) - ((2 : K) * (v₃ : K)) + (1 : K)))), ((((11 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ + (6 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ - (22 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ + (39 : K) * (v₁ : K) * c₁ * c₁ - (12 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ + (6 : K) * (v₂ : K) * c₁ * c₁ - (34 : K) * (v₃ : K) * c₁ * c₁ + (28 : K) * c₁ * c₁)) / ((3 : K) * c₂ * ((v₁ : K) - ((2 : K) * (v₃ : K)) + (1 : K)) * ((v₁ : K) - ((2 : K) * (v₃ : K)) + (1 : K)))), (((-(59 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * s - (66 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * s + (230 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * s - (358 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * s - (18 : K) * (v₁ : K) * (v₁ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * s + (264 : K) * (v₁ : K) * (v₁ : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * s - (282 : K) * (v₁ : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * s - (206 : K) * (v₁ : K) * (v₁ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * s + (918 : K) * (v₁ : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * s - (783 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * s + (72 : K) * (v₁ : K) * (v₂ : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * s - (36 : K) * (v₁ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * s - (264 : K) * (v₁ : K) * (v₂ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * s + (732 : K) * (v₁ : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * s - (366 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * s - (48 : K) * (v₁ : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * s - (344 : K) * (v₁ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * s + (1006 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * s - (728 : K) * (v₁ : K) * c₁ * c₁ * c₁ * s - (72 : K) * (v₂ : K) * (v₂ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * s + (72 : K) * (v₂ : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * s - (18 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * s - (336 : K) * (v₂ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * s + (468 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * s - (150 : K) * (v₂ : K) * c₁ * c₁ * c₁ * s + (24 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * s - (120 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * s - (90 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * s + (318 : K) * (v₃ : K) * c₁ * c₁ * c₁ * s - (244 : K) * c₁ * c₁ * c₁ * s)) / ((24 : K) * c₂ * ((v₁ : K) - ((2 : K) * (v₃ : K)) + (1 : K)) * ((v₁ : K) - ((2 : K) * (v₃ : K)) + (1 : K)) * ((v₁ : K) - ((2 : K) * (v₃ : K)) + (1 : K))))]⟩,
       ⟨3, -1, [(((-(8 : K))) / ((3 : K) * s * s * ((v₁ : K) - ((2 : K) * (v₃ : K)) + (1 : K)))), ((((3 : K) * (v₁ : K) * (v₁ : K) * c₁ * s + (14 : K) * (v₁ : K) * (v₂ : K) * c₁ * s - (14 : K) * (v₁ : K) * (v₃ : K) * c₁ * s + (25 : K) * (v₁ : K) * c₁ * s - (4 : K) * (v₁ : K) * c₁ - (28 : K) * (v₂ : K) * (v₃ : K) * c₁ * s + (14 : K) * (v₂ : K) * c₁ * s + (16 : K) * (v₃ : K) * (v₃ : K) * c₁ * s - (30 : K) * (v₃ : K) * c₁ * s + (8 : K) * (v₃ : K) * c₁ + (22 : K) * c₁ * s - (4 : K) * c₁)) / ((3 : K) * s * s * ((v₁ : K) - ((2 : K) * (v₃ : K)) + (1 : K)) * ((v₁ : K) - ((2 : K) * (v₃ : K)) + (1 : K)))), ((((29 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * s - (42 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * s - (226 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * s + (92 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * s + (12 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ - (98 : K) * (v₁ : K) * (v₁ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * s + (280 : K) * (v₁ : K) * (v₁ : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * s - (342 : K) * (v₁ : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * s + (56 : K) * (v₁ : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ + (562 : K) * (v₁ : K) * (v₁ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * s - (514 : K) * (v₁ : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * s - (80 : K) * (v₁ : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ + (53 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * s + (104 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ + (392 : K) * (v₁ : K) * (v₂ : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * s - (196 : K) * (v₁ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * s - (616 : K) * (v₁ : K) * (v₂ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * s + (1116 : K) * (v₁ : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * s - (224 : K) * (v₁ : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ - (558 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * s + (112 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ - (464 : K) * (v₁ : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * s + (800 : K) * (v₁ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * s + (176 : K) * (v₁ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ - (590 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * s - (344 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ - (54 : K) * (v₁ : K) * c₁ * c₁ * s + (172 : K) * (v₁ : K) * c₁ * c₁ - (392 : K) * (v₂ : K) * (v₂ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * s + (392 : K) * (v₂ : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * s - (98 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * s + (448 : K) * (v₂ : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * s - (864 : K) * (v₂ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * s + (224 : K) * (v₂ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ + (836 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * s - (224 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ - (258 : K) * (v₂ : K) * c₁ * c₁ * s + (56 : K) * (v₂ : K) * c₁ * c₁ + (24 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * s - (280 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * s - (128 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ + (430 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * s + (272 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ - (302 : K) * (v₃ : K) * c₁ * c₁ * s - (264 : K) * (v₃ : K) * c₁ * c₁ - (44 : K) * c₁ * c₁ * s + (80 : K) * c₁ * c₁)) / ((24 : K) * s * ((v₁ : K) - ((2 : K) * (v₃ : K)) + (1 : K)) * ((v₁ : K) - ((2 : K) * (v₃ : K)) + (1 : K)) * ((v₁ : K) - ((2 : K) * (v₃ : K)) + (1 : K))))]⟩,
       ⟨3, 1, [((((8 : K) * c₁ * c₁)) / ((3 : K) * s * c₂ * c₂ * c₂ * ((v₁ : K) - ((2 : K) * (v₃ : K)) + (1 : K)))), (((-(3 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ - (14 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ + (14 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ - (31 : K) * (v₁ : K) * c₁ * c₁ * c₁ + (28 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ - (14 : K) * (v₂ : K) * c₁ * c₁ * c₁ - (16 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ + (42 : K) * (v₃ : K) * c₁ * c₁ * c₁ - (28 : K) * c₁ * c₁ * c₁)) / ((3 : K) * c₂ * c₂ * c₂ * ((v₁ : K) - ((2 : K) * (v₃ : K)) + (1 : K)) * ((v₁ : K) - ((2 : K) * (v₃ : K)) + (1 : K)))), (((-(29 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * s + (42 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s + (226 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s - (74 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * s + (98 : K) * (v₁ : K) * (v₁ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s - (280 : K) * (v₁ : K) * (v₁ : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s + (426 : K) * (v₁ : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s - (562 : K) * (v₁ : K) * (v₁ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s + (394 : K) * (v₁ : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s + (151 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * s - (392 : K) * (v₁ : K) * (v₂ : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s + (196 : K) * (v₁ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s + (616 : K) * (v₁ : K) * (v₂ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s - (1452 : K) * (v₁ : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s + (726 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s + (464 : K) * (v₁ : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s - (536 : K) * (v₁ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s - (118 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s + (408 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * s + (392 : K) * (v₂ : K) * (v₂ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s - (392 : K) * (v₂ : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s + (98 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s - (448 : K) * (v₂ : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s + (1200 : K) * (v₂ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s - (1172 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s + (342 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s - (24 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s + (88 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s + (170 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s - (286 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s + (212 : K) * c₁ * c₁ * c₁ * c₁ * s)) / ((24 : K) * c₂ * c₂ * c₂ * ((v₁ : K) - ((2 : K) * (v₃ : K)) + (1 : K)) * ((v₁ : K) - ((2 : K) * (v₃ : K)) + (1 : K)) * ((v₁ : K) - ((2 : K) * (v₃ : K)) + (1 : K))))]⟩,
       ⟨3, -1, [((c₂) / ((2 : K) * s)), ((((4 : K) * (v₁ : K) * c₁ * c₂ - (4 : K) * (v₂ : K) * c₁ * c₂ - (3 : K) * (v₃ : K) * c₁ * c₂ + (4 : K) * c₁ * c₂)) / ((8 : K))), (((-(32 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₂ * s + (40 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₂ * s + (16 : K) * (v₁ : K) * c₁ * c₁ * c₂ * s + (16 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₂ * s + (24 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₂ * s - (48 : K) * (v₂ : K) * c₁ * c₁ * c₂ * s - (7 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₂ * s + (65 : K) * (v₃ : K) * c₁ * c₁ * c₂ * s - (16 : K) * c₁ * c₁ * c₂ * s)) / ((64 : K)))]⟩,
       ⟨3, 1, [(((-(3 : K) * c₁)) / ((2 : K) * c₂)), (((-(3 : K) * (v₁ : K) * c₁ * c₁ * s + (3 : K) * (v₂ : K) * c₁ * c₁ * s - (3 : K) * (v₃ : K) * c₁ * c₁ * s)) / ((2 : K) * c₂)), ((((6 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * s * s - (18 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * s * s + (3 : K) * (v₁ : K) * c₁ * c₁ * c₁ * s * s - (3 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * s * s + (6 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * s * s + (3 : K) * (v₂ : K) * c₁ * c₁ * c₁ * s * s - (12 : K) * (v₃ : K) * c₁ * c₁ * c₁ * s * s + (3 : K) * c₁ * c₁ * c₁ * s * s)) / ((4 : K) * c₂))]⟩,
       ⟨3, -2, [(((c₂ * c₂ * c₂)) / (s * c₁ * c₁)), ((((3 : K) * c₂ * c₂ * c₂ * s + (2 : K) * c₂ * c₂ * c₂)) / ((4 : K) * c₁ * s)), (((c₂ * c₂ * c₂)) / ((2 : K)))]⟩,
       ⟨3, 0, [(((16 : K)) / ((9 : K) * s * ((v₁ : K) - ((2 : K) * (v₃ : K)) + (1 : K)))), (((-(38 : K) * (v₁ : K) * (v₁ : K) * c₁ + (4 : K) * (v₁ : K) * (v₂ : K) * c₁ + (88 : K) * (v₁ : K) * (v₃ : K) * c₁ - (94 : K) * (v₁ : K) * c₁ - (8 : K) * (v₂ : K) * (v₃ : K) * c₁ + (4 : K) * (v₂ : K) * c₁ - (24 : K) * (v₃ : K) * (v₃ : K) * c₁ + (80 : K) * (v₃ : K) * c₁ - (56 : K) * c₁)) / ((9 : K) * ((v₁ : K) - ((2 : K) * (v₃ : K)) + (1 : K)) * ((v₁ : K) - ((2 : K) * (v₃ : K)) + (1 : K)))), ((((211 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * s - (38 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * s - (1080 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * s + (918 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * s + (2 : K) * (v₁ : K) * (v₁ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * s + (164 : K) * (v₁ : K) * (v₁ : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * s - (118 : K) * (v₁ : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * s + (1832 : K) * (v₁ : K) * (v₁ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * s - (3204 : K) * (v₁ : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * s + (1479 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * s - (8 : K) * (v₁ : K) * (v₂ : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * s + (4 : K) * (v₁ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * s - (200 : K) * (v₁ : K) * (v₂ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * s + (300 : K) * (v₁ : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * s - (122 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * s - (1120 : K) * (v₁ : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * s + (3336 : K) * (v₁ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * s - (2916 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * s + (1048 : K) * (v₁ : K) * c₁ * c₁ * s + (8 : K) * (v₂ : K) * (v₂ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * s - (8 : K) * (v₂ : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * s + (2 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * s + (48 : K) * (v₂ : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * s - (128 : K) * (v₂ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * s + (136 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * s - (42 : K) * (v₂ : K) * c₁ * c₁ * s + (176 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * s - (1200 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * s + (1520 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * s - (792 : K) * (v₃ : K) * c₁ * c₁ * s + (276 : K) * c₁ * c₁ * s)) / ((36 : K) * ((v₁ : K) - ((2 : K) * (v₃ : K)) + (1 : K)) * ((v₁ : K) - ((2 : K) * (v₃ : K)) + (1 : K)) * ((v₁ : K) - ((2 : K) * (v₃ : K)) + (1 : K))))]⟩,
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
       ⟨3, 0, [c₂, (((-(v₂ : K) * c₁ * c₂)) / ((2 : K))), ((((v₂ : K) * (v₂ : K) * c₁ * c₁ * c₂ - (4 : K) * (v₂ : K) * c₁ * c₁ * c₂ * s - (v₂ : K) * c₁ * c₁ * c₂)) / ((8 : K)))]⟩,
       ⟨1, 0, [(1 : K)]⟩,
       ⟨1, 2, [(((-(3 : K) * c₁ * c₁ * s)) / (c₂ * c₂))]⟩,
       ⟨3, 0, [(1 : K), (((-(3 : K) * (v₃ : K) * c₁ * s - (2 : K) * (v₃ : K) * c₁)) / ((4 : K))), ((((9 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * s * s + (12 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * s + (4 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ + (9 : K) * (v₃ : K) * c₁ * c₁ * s * s - (4 : K) * (v₃ : K) * c₁ * c₁)) / ((32 : K)))]⟩,
       ⟨3, 1, [((((3 : K) * c₁)) / ((2 : K) * c₂)), ((((12 : K) * (v₁ : K) * c₁ * c₁ * s - (12 : K) * (v₂ : K) * c₁ * c₁ * s + (3 : K) * (v₃ : K) * c₁ * c₁ * s - (6 : K) * (v₃ : K) * c₁ * c₁)) / ((8 : K) * c₂)), (((-(96 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * s * s + (216 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * s * s - (48 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * s - (48 : K) * (v₁ : K) * c₁ * c₁ * c₁ * s * s + (48 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * s * s - (24 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * s * s + (48 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * s - (48 : K) * (v₂ : K) * c₁ * c₁ * c₁ * s * s - (45 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * s * s - (12 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * s + (12 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ + (219 : K) * (v₃ : K) * c₁ * c₁ * c₁ * s * s - (12 : K) * (v₃ : K) * c₁ * c₁ * c₁ - (48 : K) * c₁ * c₁ * c₁ * s * s)) / ((64 : K) * c₂))]⟩,
       ⟨1, 2, [(((c₁ * c₁ * c₁ * s)) / (c₂ * c₂ * c₂))]⟩,
       ⟨3, 0, [(1 : K)]⟩,
       ⟨1, 0, [(((-(16 : K) * c₁)) / ((9 : K) * s * c₂ * c₂ * ((v₁ : K) - ((2 : K) * (v₃ : K)) + (1 : K))))]⟩,
       ⟨3, 0, [((((16 : K) * c₁ * c₁)) / ((9 : K) * s * c₂ * c₂ * c₂ * ((v₁ : K) - ((2 : K) * (v₃ : K)) + (1 : K)))), (((-(6 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * s - (28 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * s - (8 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ + (56 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * s - (62 : K) * (v₁ : K) * c₁ * c₁ * c₁ * s - (8 : K) * (v₁ : K) * c₁ * c₁ * c₁ + (56 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * s + (16 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ - (28 : K) * (v₂ : K) * c₁ * c₁ * c₁ * s - (8 : K) * (v₂ : K) * c₁ * c₁ * c₁ - (88 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * s + (112 : K) * (v₃ : K) * c₁ * c₁ * c₁ * s + (16 : K) * (v₃ : K) * c₁ * c₁ * c₁ - (56 : K) * c₁ * c₁ * c₁ * s - (8 : K) * c₁ * c₁ * c₁)) / ((9 : K) * s * c₂ * c₂ * c₂ * ((v₁ : K) - ((2 : K) * (v₃ : K)) + (1 : K)) * ((v₁ : K) - ((2 : K) * (v₃ : K)) + (1 : K)))), (((-(29 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * s * s + (42 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s * s + (12 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s + (184 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s * s - (74 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * s * s + (12 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * s + (98 : K) * (v₁ : K) * (v₁ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s * s + (56 : K) * (v₁ : K) * (v₁ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s + (8 : K) * (v₁ : K) * (v₁ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (476 : K) * (v₁ : K) * (v₁ : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s * s - (136 : K) * (v₁ : K) * (v₁ : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s + (426 : K) * (v₁ : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s * s + (160 : K) * (v₁ : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s + (8 : K) * (v₁ : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (184 : K) * (v₁ : K) * (v₁ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s * s - (132 : K) * (v₁ : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s * s - (136 : K) * (v₁ : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s + (151 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * s * s + (104 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * s - (392 : K) * (v₁ : K) * (v₂ : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s * s - (224 : K) * (v₁ : K) * (v₂ : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s - (32 : K) * (v₁ : K) * (v₂ : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ + (196 : K) * (v₁ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s * s + (112 : K) * (v₁ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s + (16 : K) * (v₁ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (1400 : K) * (v₁ : K) * (v₂ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s * s + (400 : K) * (v₁ : K) * (v₂ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s - (1844 : K) * (v₁ : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s * s - (680 : K) * (v₁ : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s - (32 : K) * (v₁ : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ + (726 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s * s + (284 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s + (16 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (544 : K) * (v₁ : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s * s + (1512 : K) * (v₁ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s * s + (400 : K) * (v₁ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s - (1044 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s * s - (456 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s + (408 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * s * s + (172 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * s + (392 : K) * (v₂ : K) * (v₂ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s * s + (224 : K) * (v₂ : K) * (v₂ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s + (32 : K) * (v₂ : K) * (v₂ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ - (392 : K) * (v₂ : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s * s - (224 : K) * (v₂ : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s - (32 : K) * (v₂ : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ + (98 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s * s + (56 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s + (8 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (1232 : K) * (v₂ : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s * s - (352 : K) * (v₂ : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s + (1984 : K) * (v₂ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s * s + (720 : K) * (v₂ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s + (32 : K) * (v₂ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ - (1368 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s * s - (544 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s - (32 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ + (342 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s * s + (136 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s + (8 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (816 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s * s - (1904 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s * s - (352 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s + (1840 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s * s + (496 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s - (728 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s * s - (320 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s + (212 : K) * c₁ * c₁ * c₁ * c₁ * s * s + (80 : K) * c₁ * c₁ * c₁ * c₁ * s)) / ((36 : K) * s * c₂ * c₂ * c₂ * ((v₁ : K) - ((2 : K) * (v₃ : K)) + (1 : K)) * ((v₁ : K) - ((2 : K) * (v₃ : K)) + (1 : K)) * ((v₁ : K) - ((2 : K) * (v₃ : K)) + (1 : K))))]⟩,
       ⟨1, 0, [(((-c₁ * c₁)) / (c₂ * c₂))]⟩,
       ⟨3, 0, [(((-(16 : K) * c₁ * c₁)) / ((9 : K) * s * c₂ * c₂ * c₂ * ((v₁ : K) - ((2 : K) * (v₃ : K)) + (1 : K)))), ((((6 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * s + (28 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * s + (8 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ - (56 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * s + (62 : K) * (v₁ : K) * c₁ * c₁ * c₁ * s + (8 : K) * (v₁ : K) * c₁ * c₁ * c₁ - (56 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * s - (16 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ + (28 : K) * (v₂ : K) * c₁ * c₁ * c₁ * s + (8 : K) * (v₂ : K) * c₁ * c₁ * c₁ + (88 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * s - (112 : K) * (v₃ : K) * c₁ * c₁ * c₁ * s - (16 : K) * (v₃ : K) * c₁ * c₁ * c₁ + (56 : K) * c₁ * c₁ * c₁ * s + (8 : K) * c₁ * c₁ * c₁)) / ((9 : K) * s * c₂ * c₂ * c₂ * ((v₁ : K) - ((2 : K) * (v₃ : K)) + (1 : K)) * ((v₁ : K) - ((2 : K) * (v₃ : K)) + (1 : K)))), ((((29 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * s * s - (42 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s * s - (12 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s - (184 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s * s + (74 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * s * s - (12 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * s - (98 : K) * (v₁ : K) * (v₁ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s * s - (56 : K) * (v₁ : K) * (v₁ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s - (8 : K) * (v₁ : K) * (v₁ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (476 : K) * (v₁ : K) * (v₁ : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s * s + (136 : K) * (v₁ : K) * (v₁ : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s - (426 : K) * (v₁ : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s * s - (160 : K) * (v₁ : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s - (8 : K) * (v₁ : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (184 : K) * (v₁ : K) * (v₁ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s * s + (132 : K) * (v₁ : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s * s + (136 : K) * (v₁ : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s - (151 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * s * s - (104 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * s + (392 : K) * (v₁ : K) * (v₂ : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s * s + (224 : K) * (v₁ : K) * (v₂ : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s + (32 : K) * (v₁ : K) * (v₂ : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ - (196 : K) * (v₁ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s * s - (112 : K) * (v₁ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s - (16 : K) * (v₁ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (1400 : K) * (v₁ : K) * (v₂ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s * s - (400 : K) * (v₁ : K) * (v₂ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s + (1844 : K) * (v₁ : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s * s + (680 : K) * (v₁ : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s + (32 : K) * (v₁ : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ - (726 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s * s - (284 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s - (16 : K) * (v₁ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (544 : K) * (v₁ : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s * s - (1512 : K) * (v₁ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s * s - (400 : K) * (v₁ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s + (1044 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s * s + (456 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s - (408 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * s * s - (172 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * s - (392 : K) * (v₂ : K) * (v₂ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s * s - (224 : K) * (v₂ : K) * (v₂ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s - (32 : K) * (v₂ : K) * (v₂ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ + (392 : K) * (v₂ : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s * s + (224 : K) * (v₂ : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s + (32 : K) * (v₂ : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ - (98 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s * s - (56 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s - (8 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (1232 : K) * (v₂ : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s * s + (352 : K) * (v₂ : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s - (1984 : K) * (v₂ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s * s - (720 : K) * (v₂ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s - (32 : K) * (v₂ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ + (1368 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s * s + (544 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s + (32 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ - (342 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s * s - (136 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s - (8 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (816 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s * s + (1904 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s * s + (352 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s - (1840 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s * s - (496 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s + (728 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s * s + (320 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s - (212 : K) * c₁ * c₁ * c₁ * c₁ * s * s - (80 : K) * c₁ * c₁ * c₁ * c₁ * s)) / ((36 : K) * s * c₂ * c₂ * c₂ * ((v₁ : K) - ((2 : K) * (v₃ : K)) + (1 : K)) * ((v₁ : K) - ((2 : K) * (v₃ : K)) + (1 : K)) * ((v₁ : K) - ((2 : K) * (v₃ : K)) + (1 : K))))]⟩,
       ⟨1, 2, [(((-(16 : K) * c₁ * c₁ * c₁ * c₁)) / ((3 : K) * c₂ * c₂ * c₂ * c₂ * c₂ * ((v₁ : K) - ((2 : K) * (v₃ : K)) + (1 : K))))]⟩,
       ⟨1, 2, [(((-(16 : K) * c₁ * c₁ * c₁ * c₁)) / ((3 : K) * c₂ * c₂ * c₂ * c₂ * c₂ * ((v₁ : K) - ((2 : K) * (v₃ : K)) + (1 : K))))]⟩,
       ⟨1, 3, [(((-(v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s + (2 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / ((3 : K) * s * c₂ * c₂ * c₂ * c₂ * ((v₁ : K) - ((2 : K) * (v₃ : K)) + (1 : K))))]⟩,
       ⟨1, 2, [((((3 : K) * c₁ * c₁ * c₁ * c₁ * s)) / (c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 2, [((((3 : K) * c₁ * c₁ * c₁ * c₁ * s)) / (c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 0, [(-(1 : K))]⟩,
       ⟨1, 1, [(((-(v₃ : K) * c₁ * c₂ * s + (2 : K) * (v₃ : K) * c₁ * c₂)) / ((16 : K) * s))]⟩,
       ⟨1, 0, [((((9 : K) * (v₁ : K) * c₂ * s - (18 : K) * (v₃ : K) * c₂ * s + (9 : K) * c₂ * s)) / ((16 : K)))]⟩,
       ⟨1, 0, [(-(1 : K))]⟩,
       ⟨1, -1, [(((-(16 : K) * s)) / ((s - (2 : K)) * c₁ * c₂ * (v₃ : K)))]⟩,
       ⟨1, 0, [(((16 : K)) / ((9 : K) * c₂ * s * ((v₁ : K) - ((2 : K) * (v₃ : K)) + (1 : K))))]⟩,
       ⟨⟨1, 0, [(-(1 : K))]⟩, ⟨1, -2, [(((-(8 : K))) / ((s - (2 : K)) * c₁ * (v₃ : K)))]⟩, ⟨1, 2, [((((3 : K) * c₁ * s)) / (c₂ * c₂))]⟩, ⟨1, 0, [((((24 : K) * s)) / ((s - (2 : K)) * (v₃ : K) * c₂ * c₂))]⟩⟩,
       ⟨⟨1, 0, [(-(1 : K))]⟩, ⟨1, -2, [(((-(16 : K) * c₂ * c₂)) / ((9 : K) * c₁ * c₁ * s * s * ((v₁ : K) - ((2 : K) * (v₃ : K)) + (1 : K))))]⟩, ⟨1, 2, [(((c₁ * c₁ * s)) / (c₂ * c₂ * c₂))]⟩, ⟨1, 0, [(((16 : K)) / ((9 : K) * c₂ * s * ((v₁ : K) - ((2 : K) * (v₃ : K)) + (1 : K))))]⟩⟩,
       ⟨⟨1, 1, [(((-(v₃ : K) * c₁ * c₂ * s + (2 : K) * (v₃ : K) * c₁ * c₂)) / ((16 : K) * s))]⟩, ⟨1, 1, [(((-(v₃ : K) * c₁ * c₂ * s + (2 : K) * (v₃ : K) * c₁ * c₂)) / ((9 : K) * s * s * ((v₁ : K) - ((2 : K) * (v₃ : K)) + (1 : K))))]⟩, ⟨1, 0, [(((-(9 : K) * (v₁ : K) * c₁ * s + (18 : K) * (v₃ : K) * c₁ * s - (9 : K) * c₁ * s)) / ((16 : K) * c₂))]⟩, ⟨1, 0, [(((-c₁)) / (c₂))]⟩⟩⟩ := by
  dsimp (config := { zeta := true, beta := true, iota := true, proj := true }) only [B1StepStgCond]
  try generalize h__d5 : (((42 : K) * s * (v₁ : K)) - ((9 : K) * s * (v₂ : K)) - ((9 : K) * s * (v₃ : K)) + ((33 : K) * s) - ((4 : K) * (v₁ : K)) + ((6 : K) * (v₂ : K)) + (2 : K)) = d__5 at *
  try generalize h__d4 : (((18 : K) * s * (v₁ : K)) - ((9 : K) * s * (v₂ : K)) - ((27 : K) * s * (v₃ : K)) + ((9 : K) * s) + ((2 : K) * (v₃ : K))) = d__4 at *
  try generalize h__d3 : (((2 : K) * (v₁ : K)) - ((3 : K) * (v₂ : K)) - (1 : K)) = d__3 at *
  try generalize h__d1 : ((v₁ : K) - ((2 : K) * (v₃ : K)) + (1 : K)) = d__1 at *
  try generalize h__d6 : (s - (2 : K)) = d__6 at *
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
      ⟨by b1_om, by b1_om, by b1_om, by b1_zto, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-1 : K) ≠ 0)) hs_nz3) hv_nz2) hc1) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (3 : K) ≠ 0)) hs) hc2) hc2) hc2) hc2) hv_nz1))⟩, by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp⟩,
     ⟨⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (16 : K) ≠ 0)) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (3 : K) ≠ 0)) hc2) hc2) hc2) hc2) hc2) hv_nz1)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (16 : K) ≠ 0)) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (3 : K) ≠ 0)) hc2) hc2) hc2) hc2) hc2) hv_nz1)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (16 : K) ≠ 0)) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (3 : K) ≠ 0)) hc2) hc2) hc2) hc2) hc2) hv_nz1)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (by norm_num : (-1 : K) ≠ 0), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-1 : K) ≠ 0)) hs_nz3) hc1) hc2) hv_nz2) (mul_ne_zero ((by norm_num : (16 : K) ≠ 0)) hs)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (9 : K) ≠ 0)) hc2) hs) hv_nz1) ((by norm_num : (16 : K) ≠ 0))), by b1_om, by b1_om, by b1_eq⟩,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp⟩⟩

set_option linter.unusedVariables false in
set_option maxHeartbeats 2400000 in
private theorem c1b_Bm_mid_s0b_L3_cond {K : Type u} [Field K] [CharZero K]
    (v₁ v₂ v₃ : ℤ) {c₁ c₂ s : K}
    (hc1 : c₁ ≠ 0) (hc2 : c₂ ≠ 0) (hs : s ≠ 0)
    (hv2 : v₂ ≤ -2)
    (hv3 : v₃ ≠ 0)
    (hlo : -v₂ < v₃ - v₁)
    (hhi : v₃ - v₁ < -2 * v₂ - 1)
    (hd3 : v₁ - 2 * v₃ + 1 ≠ 0)
    (hacc : 2 * v₁ - 3 * v₂ - 1 ≠ 0)
    (hv_nz1 : ((v₁ : K) - ((2 : K) * (v₃ : K)) + (1 : K)) ≠ 0)
    (hv_nz2 : (v₃ : K) ≠ 0)
    (hv_nz3 : (((2 : K) * (v₁ : K)) - ((3 : K) * (v₂ : K)) - (1 : K)) ≠ 0)
    (hs_nz1 : (((18 : K) * s * (v₁ : K)) - ((9 : K) * s * (v₂ : K)) - ((27 : K) * s * (v₃ : K)) + ((9 : K) * s) + ((2 : K) * (v₃ : K))) ≠ 0)
    (hs_nz2 : (((42 : K) * s * (v₁ : K)) - ((9 : K) * s * (v₂ : K)) - ((9 : K) * s * (v₃ : K)) + ((33 : K) * s) - ((4 : K) * (v₁ : K)) + ((6 : K) * (v₂ : K)) + (2 : K)) ≠ 0)
    (hs_nz3 : (s - (2 : K)) ≠ 0) :
    B1StepStgCond ⟨.XE (.TL), .XR, .XE (.TL), .XL, .XL, .XE (.TR), .XL, .XL, .XR, .XE (.TE 0), .XL, .XR, .XR, .XR, .XL, .XR⟩ (v₁) (v₂) (v₃) (c₁) c₂
      ⟨(-v₃), (v₁ - v₃ + 1), (-v₂), (v₁ - v₂)⟩ ⟨(-v₃), (2 * v₁ - 2 * v₃ + 2), (-v₂), (2 * v₁ - v₂ - v₃ + 1)⟩ ⟨(v₂ - v₃ + 1), (v₂ + 1), (v₁ - v₂ - v₃ + 1), (v₁ - v₂)⟩
      ⟨⟨1, 0, [(((-(1 : K))) / ((2 : K)))]⟩, ⟨1, 0, [((c₁) / ((3 : K)))]⟩, ⟨1, 0, [(((1 : K)) / (c₂))]⟩, ⟨1, 0, [(((-(2 : K) * c₁)) / ((3 : K) * c₂))]⟩⟩
      ⟨⟨1, 0, [(-(1 : K))]⟩, ⟨1, -1, [(((-(3 : K) * c₁)) / ((16 : K)))]⟩, ⟨1, 1, [((((3 : K) * (v₁ : K) * c₁ * s - (6 : K) * (v₃ : K) * c₁ * s + (3 : K) * c₁ * s)) / ((4 : K) * c₂))]⟩, ⟨1, 0, [((((9 : K) * (v₁ : K) * c₁ * c₁ * s - (18 : K) * (v₃ : K) * c₁ * c₁ * s + (9 : K) * c₁ * c₁ * s)) / ((64 : K) * c₂))]⟩⟩
      ⟨⟨1, 1, [(((-(v₃ : K) * c₁ * c₂ * s + (2 : K) * (v₃ : K) * c₁ * c₂)) / ((16 : K) * s))]⟩, ⟨1, 1, [(((-(v₃ : K) * c₁ * c₂ * s + (2 : K) * (v₃ : K) * c₁ * c₂)) / ((9 : K) * s * s * ((v₁ : K) - ((2 : K) * (v₃ : K)) + (1 : K))))]⟩, ⟨1, 0, [(((-(9 : K) * (v₁ : K) * c₁ * s + (18 : K) * (v₃ : K) * c₁ * s - (9 : K) * c₁ * s)) / ((16 : K) * c₂))]⟩, ⟨1, 0, [(((-c₁)) / (c₂))]⟩⟩
      ⟨(-v₁ + v₂), (v₁ - v₂ - v₃), (-v₁ + v₂ + v₃ + 1), (v₁ - v₂)⟩ ⟨(v₁ - v₂ - 2 * v₃), (2 * v₁ - v₂ - 2 * v₃ + 1), (v₁ - 2 * v₂ - v₃), (2 * v₁ - 2 * v₂ - v₃)⟩ ⟨(v₂ - v₃ + 1), (v₁ + v₂ - v₃ + 2), 1, (v₁ + 1)⟩
      ⟨⟨1, 0, [((c₁) / ((3 : K) * c₂))]⟩,
       ⟨1, 0, [(((-(9 : K) * (v₁ : K) * c₁ * c₁ * s + (18 : K) * (v₃ : K) * c₁ * c₁ * s - (9 : K) * c₁ * c₁ * s)) / ((64 : K) * c₂))]⟩,
       ⟨1, 1, [((((v₃ : K) * c₁ * c₁ * s - (2 : K) * (v₃ : K) * c₁ * c₁)) / ((16 : K) * s))]⟩,
       ⟨1, 0, [(((1 : K)) / ((2 : K)))]⟩,
       ⟨1, 1, [(((-(v₃ : K) * c₁ * s + (2 : K) * (v₃ : K) * c₁)) / ((16 : K) * s))]⟩,
       ⟨1, 1, [((((3 : K) * (v₁ : K) * c₁ * c₁ * s - (6 : K) * (v₃ : K) * c₁ * c₁ * s + (3 : K) * c₁ * c₁ * s)) / ((8 : K) * c₂ * c₂))]⟩,
       ⟨1, 0, [((((3 : K) * (v₁ : K) * c₁ * c₁ * s - (6 : K) * (v₃ : K) * c₁ * c₁ * s + (3 : K) * c₁ * c₁ * s)) / ((8 : K) * c₂ * c₂))]⟩,
       ⟨1, 0, [(((-(9 : K) * (v₁ : K) * c₁ * c₁ * c₁ * s + (18 : K) * (v₃ : K) * c₁ * c₁ * c₁ * s - (9 : K) * c₁ * c₁ * c₁ * s)) / ((64 : K) * c₂ * c₂))]⟩,
       ⟨1, 1, [((((v₃ : K) * c₁ * c₁ * s - (2 : K) * (v₃ : K) * c₁ * c₁)) / ((48 : K) * s))]⟩,
       ⟨1, 1, [(((-(3 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s + (6 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (6 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s - (12 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (3 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s + (6 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / ((512 : K) * c₂ * c₂))]⟩,
       ⟨1, 0, [((((3 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * s - (6 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s + (3 : K) * c₁ * c₁ * c₁ * c₁ * s)) / ((64 : K) * c₂ * c₂))]⟩,
       ⟨1, 1, [(((-(v₃ : K) * c₁ * c₁ * c₁ * s + (2 : K) * (v₃ : K) * c₁ * c₁ * c₁)) / ((128 : K) * s))]⟩,
       ⟨1, 0, [((((v₃ : K) * c₁ * c₁ * c₁ * s - (2 : K) * (v₃ : K) * c₁ * c₁ * c₁)) / ((128 : K) * s))]⟩,
       ⟨1, 1, [(((-(3 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s + (6 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (6 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s - (12 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (3 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s + (6 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / ((1024 : K) * c₂ * c₂))]⟩,
       ⟨1, 0, [(((-c₁)) / ((3 : K)))]⟩,
       ⟨1, 1, [((((v₃ : K) * c₁ * c₁ * s - (2 : K) * (v₃ : K) * c₁ * c₁)) / ((24 : K) * s))]⟩,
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
       ⟨1, 1, [(((-(v₃ : K) * c₁ * c₁ * s + (2 : K) * (v₃ : K) * c₁ * c₁)) / ((16 : K) * s))]⟩,
       ⟨1, 1, [(((-(v₃ : K) * c₁ * c₂ * s + (2 : K) * (v₃ : K) * c₁ * c₂)) / ((16 : K) * s))]⟩,
       ⟨1, 2, [((((v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₂ * s * s - (4 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₂ * s + (4 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₂)) / ((384 : K) * s * s))]⟩,
       ⟨1, 1, [((((3 : K) * (v₁ : K) * c₁ * c₁ * c₁ * s - (6 : K) * (v₃ : K) * c₁ * c₁ * c₁ * s + (3 : K) * c₁ * c₁ * c₁ * s)) / ((8 : K) * c₂ * c₂))]⟩,
       ⟨1, 1, [((((3 : K) * (v₁ : K) * c₁ * c₁ * s - (6 : K) * (v₃ : K) * c₁ * c₁ * s + (3 : K) * c₁ * c₁ * s)) / ((8 : K) * c₂))]⟩,
       ⟨1, 0, [(((-(9 : K) * (v₁ : K) * c₁ * c₁ * c₁ * s + (18 : K) * (v₃ : K) * c₁ * c₁ * c₁ * s - (9 : K) * c₁ * c₁ * c₁ * s)) / ((64 : K) * c₂ * c₂))]⟩,
       ⟨1, 0, [(((-(27 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s + (108 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (54 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (108 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s + (108 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (27 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s)) / ((512 : K) * c₂ * c₂ * c₂))]⟩,
       ⟨1, 0, [((((15 : K) * (v₁ : K) * c₁ * c₁ * c₁ * s - (30 : K) * (v₃ : K) * c₁ * c₁ * c₁ * s + (15 : K) * c₁ * c₁ * c₁ * s)) / ((64 : K) * c₂ * c₂))]⟩,
       ⟨1, 1, [((((81 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s - (486 : K) * (v₁ : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s + (243 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s + (972 : K) * (v₁ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s - (972 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s + (243 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s - (648 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s + (972 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s - (486 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s + (81 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s)) / ((4096 : K) * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 1, [((((27 : K) * (v₁ : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (54 : K) * (v₁ : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s - (108 : K) * (v₁ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s + (216 : K) * (v₁ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s + (54 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (108 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s + (108 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (216 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s - (108 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s + (216 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s + (27 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (54 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s)) / ((8192 : K) * c₂ * c₂ * c₂))]⟩,
       ⟨1, 2, [((((81 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s - (162 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (486 : K) * (v₁ : K) * (v₁ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s + (972 : K) * (v₁ : K) * (v₁ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s + (243 : K) * (v₁ : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s - (486 : K) * (v₁ : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s + (972 : K) * (v₁ : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s - (1944 : K) * (v₁ : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (972 : K) * (v₁ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s + (1944 : K) * (v₁ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s + (243 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s - (486 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (648 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s + (1296 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s + (972 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s - (1944 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (486 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s + (972 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s + (81 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s - (162 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s)) / ((65536 : K) * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 2, [((((9 : K) * (v₁ : K) * (v₁ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (36 : K) * (v₁ : K) * (v₁ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s + (36 : K) * (v₁ : K) * (v₁ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (36 : K) * (v₁ : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s + (144 : K) * (v₁ : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s - (144 : K) * (v₁ : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (18 : K) * (v₁ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (72 : K) * (v₁ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s + (72 : K) * (v₁ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (36 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (144 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s + (144 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (36 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s + (144 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s - (144 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (9 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (36 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s + (36 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / ((65536 : K) * c₂ * c₂))]⟩,
       ⟨1, 2, [(((-(9 : K) * (v₁ : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s + (18 : K) * (v₁ : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s + (36 : K) * (v₁ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (72 : K) * (v₁ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s - (18 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s + (36 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s - (36 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s + (72 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s + (36 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (72 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s - (9 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s + (18 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s)) / ((4096 : K) * c₂ * c₂ * c₂))]⟩,
       ⟨1, 2, [(((-(3 : K) * (v₁ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s + (12 : K) * (v₁ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s - (12 : K) * (v₁ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (6 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (24 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s + (24 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (3 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s + (12 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s - (12 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / ((8192 : K) * c₂ * s))]⟩,
       ⟨1, 1, [(((-(3 : K) * (v₁ : K) * c₁ * c₁ * s + (6 : K) * (v₃ : K) * c₁ * c₁ * s - (3 : K) * c₁ * c₁ * s)) / ((8 : K) * c₂))]⟩,
       ⟨1, 1, [(((-(v₃ : K) * c₁ * c₂ * s + (2 : K) * (v₃ : K) * c₁ * c₂)) / ((24 : K) * s))]⟩,
       ⟨1, 1, [((((v₃ : K) * c₂ * c₂ * s - (2 : K) * (v₃ : K) * c₂ * c₂)) / ((9 : K) * c₁ * s * s * ((v₁ : K) - ((2 : K) * (v₃ : K)) + (1 : K))))]⟩,
       ⟨1, -1, [(((-(8 : K) * c₂)) / ((3 : K) * s * c₁ * c₁ * ((v₁ : K) - ((2 : K) * (v₃ : K)) + (1 : K))))]⟩,
       ⟨1, -1, [(((-(24 : K) * s)) / ((s - (2 : K)) * c₁ * c₂ * (v₃ : K)))]⟩,
       ⟨1, -1, [((((9 : K) * (v₁ : K) * c₁ * s * s - (18 : K) * (v₃ : K) * c₁ * s * s + (9 : K) * c₁ * s * s)) / ((s - (2 : K)) * (v₃ : K) * c₂ * c₂))]⟩,
       ⟨⟨1, -1, [(((-(4 : K) * c₂)) / ((3 : K) * s * c₁ * c₁ * ((v₁ : K) - ((2 : K) * (v₃ : K)) + (1 : K))))]⟩, ⟨1, -1, [((((8 : K) * s)) / ((s - (2 : K)) * c₂ * (v₃ : K)))]⟩, ⟨1, 0, [((((v₃ : K) * c₂ * s - (2 : K) * (v₃ : K) * c₂)) / ((6 : K) * c₁ * s * s * ((v₁ : K) - ((2 : K) * (v₃ : K)) + (1 : K))))]⟩, ⟨1, 0, [(((-c₁)) / (c₂))]⟩⟩,
       ⟨⟨1, 1, [(((-(3 : K) * (v₁ : K) * c₁ * c₁ * s + (6 : K) * (v₃ : K) * c₁ * c₁ * s - (3 : K) * c₁ * c₁ * s)) / ((8 : K) * c₂))]⟩, ⟨1, -1, [(((-(9 : K) * (v₁ : K) * c₁ * s * s + (18 : K) * (v₃ : K) * c₁ * s * s - (9 : K) * c₁ * s * s)) / ((s - (2 : K)) * c₂ * (v₃ : K)))]⟩, ⟨1, 1, [((((3 : K) * (v₁ : K) * c₁ * c₁ * s - (6 : K) * (v₃ : K) * c₁ * c₁ * s + (3 : K) * c₁ * c₁ * s)) / ((8 : K) * c₂ * c₂))]⟩, ⟨1, -1, [((((9 : K) * (v₁ : K) * c₁ * s * s - (18 : K) * (v₃ : K) * c₁ * s * s + (9 : K) * c₁ * s * s)) / ((s - (2 : K)) * (v₃ : K) * c₂ * c₂))]⟩⟩,
       ⟨⟨1, 1, [(((-(v₃ : K) * c₁ * c₂ * s + (2 : K) * (v₃ : K) * c₁ * c₂)) / ((24 : K) * s))]⟩, ⟨1, 1, [((((v₃ : K) * c₁ * c₁ * c₂ * s - (2 : K) * (v₃ : K) * c₁ * c₁ * c₂)) / ((64 : K) * s))]⟩, ⟨1, 1, [((((v₃ : K) * c₁ * s - (2 : K) * (v₃ : K) * c₁)) / ((24 : K) * s))]⟩, ⟨1, 1, [(((-(v₃ : K) * c₁ * c₁ * s + (2 : K) * (v₃ : K) * c₁ * c₁)) / ((64 : K) * s))]⟩⟩⟩ := by
  dsimp (config := { zeta := true, beta := true, iota := true, proj := true }) only [B1StepStgCond]
  try generalize h__d5 : (((42 : K) * s * (v₁ : K)) - ((9 : K) * s * (v₂ : K)) - ((9 : K) * s * (v₃ : K)) + ((33 : K) * s) - ((4 : K) * (v₁ : K)) + ((6 : K) * (v₂ : K)) + (2 : K)) = d__5 at *
  try generalize h__d4 : (((18 : K) * s * (v₁ : K)) - ((9 : K) * s * (v₂ : K)) - ((27 : K) * s * (v₃ : K)) + ((9 : K) * s) + ((2 : K) * (v₃ : K))) = d__4 at *
  try generalize h__d3 : (((2 : K) * (v₁ : K)) - ((3 : K) * (v₂ : K)) - (1 : K)) = d__3 at *
  try generalize h__d1 : ((v₁ : K) - ((2 : K) * (v₃ : K)) + (1 : K)) = d__1 at *
  try generalize h__d6 : (s - (2 : K)) = d__6 at *
  refine ⟨⟨by omega, by omega, by omega, by omega, by omega, by omega,
      by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
      by omega, by omega, by omega, by omega⟩,
     ⟨by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-1 : K) ≠ 0)) hs_nz3) hc1) hv_nz2) (mul_ne_zero ((by norm_num : (16 : K) ≠ 0)) hs))⟩, by b1_jp,
      (by b1_om), by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (3 : K) ≠ 0)) hs) hc1) hc1) hv_nz1) (mul_ne_zero (mul_ne_zero ((by norm_num : (8 : K) ≠ 0)) hc2) hc2))⟩, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hs_nz3) hv_nz2) hc1) hc1) hc1) (mul_ne_zero ((by norm_num : (128 : K) ≠ 0)) hs))⟩, by b1_jp,
      (by b1_om), by b1_jp⟩,
     ⟨⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-3 : K) ≠ 0)) hv_nz1) hv_nz2) hc1) hc1) hc1) hc1) hc1) hs_nz3) (mul_ne_zero (mul_ne_zero ((by norm_num : (1024 : K) ≠ 0)) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-3 : K) ≠ 0)) hv_nz1) hv_nz2) hc1) hc1) hc1) hc1) hc1) hs_nz3) (mul_ne_zero (mul_ne_zero ((by norm_num : (1024 : K) ≠ 0)) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-3 : K) ≠ 0)) hv_nz1) hv_nz2) hc1) hc1) hc1) hc1) hc1) hs_nz3) (mul_ne_zero (mul_ne_zero ((by norm_num : (1024 : K) ≠ 0)) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hs_nz3) hv_nz2) hc1) hc1) (mul_ne_zero ((by norm_num : (48 : K) ≠ 0)) hs)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hs_nz3) hv_nz2) hc1) hc1) (mul_ne_zero ((by norm_num : (48 : K) ≠ 0)) hs)), by b1_om, by b1_om, by b1_eq⟩,
      by b1_jp,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-9 : K) ≠ 0)) hs) hc1) hc1) hc1) hv_nz1) (mul_ne_zero (mul_ne_zero ((by norm_num : (64 : K) ≠ 0)) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩⟩,
     ⟨by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev⟩,
     ⟨by b1_jp, (by b1_om), by b1_jp, by b1_jp,
      by b1_jp, (by b1_om), by b1_jp,
      by b1_jp, by b1_jp, ⟨by b1_om, by b1_om, by b1_om, by b1_zto, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (15 : K) ≠ 0)) hs) hc1) hc1) hc1) hv_nz1) (mul_ne_zero (mul_ne_zero ((by norm_num : (64 : K) ≠ 0)) hc2) hc2))⟩, by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp⟩,
     ⟨⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-27 : K) ≠ 0)) hv_nz1) hv_nz1) hs) hv_nz2) hc1) hc1) hc1) hc1) hc1) hc1) hc1) hs_nz3) (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (8192 : K) ≠ 0)) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-27 : K) ≠ 0)) hv_nz1) hv_nz1) hs) hv_nz2) hc1) hc1) hc1) hc1) hc1) hc1) hc1) hs_nz3) (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (8192 : K) ≠ 0)) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-27 : K) ≠ 0)) hv_nz1) hv_nz1) hs) hv_nz2) hc1) hc1) hc1) hc1) hc1) hc1) hc1) hs_nz3) (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (8192 : K) ≠ 0)) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-3 : K) ≠ 0)) hs) hc1) hc1) hv_nz1) (mul_ne_zero ((by norm_num : (8 : K) ≠ 0)) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-1 : K) ≠ 0)) hs_nz3) hc1) hc2) hv_nz2) (mul_ne_zero ((by norm_num : (24 : K) ≠ 0)) hs)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hs_nz3) hv_nz2) hc2) hc2) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (9 : K) ≠ 0)) hc1) hs) hs) hv_nz1)), by b1_om, by b1_om, by b1_eq⟩,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp⟩⟩

set_option linter.unusedVariables false in
set_option maxHeartbeats 2400000 in
private theorem c1b_Bm_mid_s0b_R0_cond {K : Type u} [Field K] [CharZero K]
    (v₁ v₂ v₃ : ℤ) {c₁ c₂ s : K}
    (hc1 : c₁ ≠ 0) (hc2 : c₂ ≠ 0) (hs : s ≠ 0)
    (hv2 : v₂ ≤ -2)
    (hv3 : v₃ ≠ 0)
    (hlo : -v₂ < v₃ - v₁)
    (hhi : v₃ - v₁ < -2 * v₂ - 1)
    (hd3 : v₁ - 2 * v₃ + 1 ≠ 0)
    (hacc : 2 * v₁ - 3 * v₂ - 1 ≠ 0)
    (hv_nz1 : ((v₁ : K) - ((2 : K) * (v₃ : K)) + (1 : K)) ≠ 0)
    (hv_nz2 : (v₃ : K) ≠ 0)
    (hv_nz3 : (((2 : K) * (v₁ : K)) - ((3 : K) * (v₂ : K)) - (1 : K)) ≠ 0)
    (hs_nz1 : (((18 : K) * s * (v₁ : K)) - ((9 : K) * s * (v₂ : K)) - ((27 : K) * s * (v₃ : K)) + ((9 : K) * s) + ((2 : K) * (v₃ : K))) ≠ 0)
    (hs_nz2 : (((42 : K) * s * (v₁ : K)) - ((9 : K) * s * (v₂ : K)) - ((9 : K) * s * (v₃ : K)) + ((33 : K) * s) - ((4 : K) * (v₁ : K)) + ((6 : K) * (v₂ : K)) + (2 : K)) ≠ 0)
    (hs_nz3 : (s - (2 : K)) ≠ 0) :
    B1StepStgCond ⟨.XE (.TL), .XR, .XE (.TL), .XL, .XL, .XE (.TR), .XL, .XL, .XL, .XE (.TE 0), .XL, .XR, .XR, .XL, .XE (.TE 0), .XL⟩ (v₁) (v₂) (v₃) (c₁) c₂
      ⟨(-v₁ - 1), 0, (-v₂), (v₁ - v₂)⟩ ⟨(-v₁ - 1), 0, (-v₂), (v₁ - v₂)⟩ ⟨(-v₁ - 1), 0, (-v₂), (v₁ - v₂)⟩
      ⟨⟨4, 1, [(2 : K)]⟩, ⟨4, 1, [(-c₁)]⟩, ⟨4, 0, [(((1 : K)) / (c₂))]⟩, ⟨4, 0, [(((-c₁)) / ((2 : K) * c₂))]⟩⟩
      ⟨⟨4, 1, [(3 : K)]⟩, ⟨4, 1, [(((-(3 : K) * c₁)) / ((2 : K)))]⟩, ⟨4, 0, [(((1 : K)) / (c₂))]⟩, ⟨4, 0, [(((-c₁)) / ((2 : K) * c₂))]⟩⟩
      ⟨⟨4, 1, [(3 : K)]⟩, ⟨3, 1, [(-c₁)]⟩, ⟨4, 0, [(((2 : K)) / (c₂))]⟩, ⟨3, 0, [(((-(2 : K) * c₁)) / ((3 : K) * c₂))]⟩⟩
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
  try generalize h__d6 : (s - (2 : K)) = d__6 at *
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
private theorem c1b_Bm_mid_s0b_R1_cond {K : Type u} [Field K] [CharZero K]
    (v₁ v₂ v₃ : ℤ) {c₁ c₂ s : K}
    (hc1 : c₁ ≠ 0) (hc2 : c₂ ≠ 0) (hs : s ≠ 0)
    (hv2 : v₂ ≤ -2)
    (hv3 : v₃ ≠ 0)
    (hlo : -v₂ < v₃ - v₁)
    (hhi : v₃ - v₁ < -2 * v₂ - 1)
    (hd3 : v₁ - 2 * v₃ + 1 ≠ 0)
    (hacc : 2 * v₁ - 3 * v₂ - 1 ≠ 0)
    (hv_nz1 : ((v₁ : K) - ((2 : K) * (v₃ : K)) + (1 : K)) ≠ 0)
    (hv_nz2 : (v₃ : K) ≠ 0)
    (hv_nz3 : (((2 : K) * (v₁ : K)) - ((3 : K) * (v₂ : K)) - (1 : K)) ≠ 0)
    (hs_nz1 : (((18 : K) * s * (v₁ : K)) - ((9 : K) * s * (v₂ : K)) - ((27 : K) * s * (v₃ : K)) + ((9 : K) * s) + ((2 : K) * (v₃ : K))) ≠ 0)
    (hs_nz2 : (((42 : K) * s * (v₁ : K)) - ((9 : K) * s * (v₂ : K)) - ((9 : K) * s * (v₃ : K)) + ((33 : K) * s) - ((4 : K) * (v₁ : K)) + ((6 : K) * (v₂ : K)) + (2 : K)) ≠ 0)
    (hs_nz3 : (s - (2 : K)) ≠ 0) :
    B1StepStgCond ⟨.XE (.TL), .XR, .XE (.TL), .XL, .XL, .XE (.TR), .XL, .XL, .XL, .XE (.TE 0), .XL, .XR, .XR, .XE (.TE 0), .XE (.TE 0), .XE (.TE 0)⟩ (v₁) (v₂) (v₃) (c₁) c₂
      ⟨(-v₁ - 1), 0, (-v₂), (v₁ - v₂)⟩ ⟨(-v₁ - 1), 0, (-v₂), (v₁ - v₂)⟩ ⟨(-v₃), (v₁ - v₃ + 1), (-v₂), (v₁ - v₂)⟩
      ⟨⟨4, 1, [(1 : K)]⟩, ⟨4, 1, [(((-c₁)) / ((3 : K)))]⟩, ⟨4, 0, [(((2 : K)) / (c₂))]⟩, ⟨4, 0, [(((-(2 : K) * c₁)) / ((3 : K) * c₂))]⟩⟩
      ⟨⟨4, 1, [(1 : K)]⟩, ⟨4, 1, [(((-c₁)) / ((4 : K)))]⟩, ⟨4, 0, [(((3 : K)) / (c₂))]⟩, ⟨4, 0, [(((-(3 : K) * c₁)) / ((4 : K) * c₂))]⟩⟩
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
  try generalize h__d6 : (s - (2 : K)) = d__6 at *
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
set_option maxHeartbeats 2400000 in
private theorem c1b_Bm_mid_s0b_R2_cond {K : Type u} [Field K] [CharZero K]
    (v₁ v₂ v₃ : ℤ) {c₁ c₂ s : K}
    (hc1 : c₁ ≠ 0) (hc2 : c₂ ≠ 0) (hs : s ≠ 0)
    (hv2 : v₂ ≤ -2)
    (hv3 : v₃ ≠ 0)
    (hlo : -v₂ < v₃ - v₁)
    (hhi : v₃ - v₁ < -2 * v₂ - 1)
    (hd3 : v₁ - 2 * v₃ + 1 ≠ 0)
    (hacc : 2 * v₁ - 3 * v₂ - 1 ≠ 0)
    (hv_nz1 : ((v₁ : K) - ((2 : K) * (v₃ : K)) + (1 : K)) ≠ 0)
    (hv_nz2 : (v₃ : K) ≠ 0)
    (hv_nz3 : (((2 : K) * (v₁ : K)) - ((3 : K) * (v₂ : K)) - (1 : K)) ≠ 0)
    (hs_nz1 : (((18 : K) * s * (v₁ : K)) - ((9 : K) * s * (v₂ : K)) - ((27 : K) * s * (v₃ : K)) + ((9 : K) * s) + ((2 : K) * (v₃ : K))) ≠ 0)
    (hs_nz2 : (((42 : K) * s * (v₁ : K)) - ((9 : K) * s * (v₂ : K)) - ((9 : K) * s * (v₃ : K)) + ((33 : K) * s) - ((4 : K) * (v₁ : K)) + ((6 : K) * (v₂ : K)) + (2 : K)) ≠ 0)
    (hs_nz3 : (s - (2 : K)) ≠ 0) :
    B1StepStgCond ⟨.XE (.TL), .XR, .XE (.TL), .XL, .XL, .XE (.TR), .XL, .XL, .XL, .XL, .XL, .XR, .XR, .XE (.TE 0), .XE (.TE 0), .XE (.TE 1)⟩ (v₁) (v₂) (v₃) (c₁) c₂
      ⟨(-v₁ - 1), 0, (-v₂), (v₁ - v₂)⟩ ⟨(-v₃), (v₁ + v₂ - v₃ + 2), (-2 * v₂ - 1), (v₁ - v₂)⟩ ⟨(-v₃), (v₁ + v₂ - v₃ + 2), (-2 * v₂ - 1), (v₁ - v₂)⟩
      ⟨⟨4, 1, [s]⟩, ⟨4, 1, [(((-c₁ * s)) / ((2 : K)))]⟩, ⟨4, 0, [(((1 : K)) / (c₂))]⟩, ⟨4, 0, [(((-c₁)) / ((2 : K) * c₂))]⟩⟩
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
  try generalize h__d6 : (s - (2 : K)) = d__6 at *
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
private theorem c1b_Bm_mid_s0b_R3_cond {K : Type u} [Field K] [CharZero K]
    (v₁ v₂ v₃ : ℤ) {c₁ c₂ s : K}
    (hc1 : c₁ ≠ 0) (hc2 : c₂ ≠ 0) (hs : s ≠ 0)
    (hv2 : v₂ ≤ -2)
    (hv3 : v₃ ≠ 0)
    (hlo : -v₂ < v₃ - v₁)
    (hhi : v₃ - v₁ < -2 * v₂ - 1)
    (hd3 : v₁ - 2 * v₃ + 1 ≠ 0)
    (hacc : 2 * v₁ - 3 * v₂ - 1 ≠ 0)
    (hv_nz1 : ((v₁ : K) - ((2 : K) * (v₃ : K)) + (1 : K)) ≠ 0)
    (hv_nz2 : (v₃ : K) ≠ 0)
    (hv_nz3 : (((2 : K) * (v₁ : K)) - ((3 : K) * (v₂ : K)) - (1 : K)) ≠ 0)
    (hs_nz1 : (((18 : K) * s * (v₁ : K)) - ((9 : K) * s * (v₂ : K)) - ((27 : K) * s * (v₃ : K)) + ((9 : K) * s) + ((2 : K) * (v₃ : K))) ≠ 0)
    (hs_nz2 : (((42 : K) * s * (v₁ : K)) - ((9 : K) * s * (v₂ : K)) - ((9 : K) * s * (v₃ : K)) + ((33 : K) * s) - ((4 : K) * (v₁ : K)) + ((6 : K) * (v₂ : K)) + (2 : K)) ≠ 0)
    (hs_nz3 : (s - (2 : K)) ≠ 0) :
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
  try generalize h__d6 : (s - (2 : K)) = d__6 at *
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

set_option maxHeartbeats 1600000 in
theorem classB1_c1b_Bm_mid_s0b_norm {K : Type u} [Field K] [CharZero K]
    {F₀ F₁ F₂ F₃ : RatFunc K} {v₁ v₂ v₃ : ℤ} {c₁ c₂ : K}
    (hc1 : c₁ ≠ 0) (hc2 : c₂ ≠ 0)
    (hF₀ : HasOrdVal F₀ 0 1) (hF₁ : HasOrdVal F₁ v₁ c₁)
    (hF₂ : HasOrdVal F₂ v₂ c₂) (hF₃ : HasOrdVal F₃ v₃ 1)
    (hv2 : v₂ ≤ -2) (hv3 : v₃ ≠ 0) (hlo : -v₂ < v₃ - v₁) (hhi : v₃ - v₁ < -2 * v₂ - 1) (hd3 : v₁ - 2 * v₃ + 1 ≠ 0) (hacc : 2 * v₁ - 3 * v₂ - 1 ≠ 0) :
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
  let sP2 : Polynomial K := polyOfList [(-2 : K), (1 : K)]
  obtain ⟨s, hs, hs_all⟩ := exists_ne_zero_eval_ne_zero [sP0, sP1, sP2] (by
    intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl
    · exact poly_ne_zero_of_coeff 0 (by rw [polyOfList_coeff]; dsimp [listCoeff, List.getD]; exact (by have h_fac : ((2 : K) * (v₃ : K)) = (2 : K) * (v₃ : K) := (by ring); rw [h_fac]; exact mul_ne_zero ((by norm_num : (2 : K) ≠ 0)) hv_nz2 : ((2 : K) * (v₃ : K)) ≠ 0))
    · exact poly_ne_zero_of_coeff 0 (by rw [polyOfList_coeff]; dsimp [listCoeff, List.getD]; exact (by have h_fac : (-((4 : K) * (v₁ : K)) + ((6 : K) * (v₂ : K)) + (2 : K)) = (-2 : K) * (((2 : K) * (v₁ : K)) - ((3 : K) * (v₂ : K)) - (1 : K)) := (by ring); rw [h_fac]; exact mul_ne_zero ((by norm_num : (-2 : K) ≠ 0)) hv_nz3 : (-((4 : K) * (v₁ : K)) + ((6 : K) * (v₂ : K)) + (2 : K)) ≠ 0))
    · exact poly_ne_zero_of_coeff 0 (by rw [polyOfList_coeff]; dsimp [listCoeff, List.getD]; exact (by norm_num : (-2 : K) ≠ 0))
  )
  have hs_nz1 : (((18 : K) * s * (v₁ : K)) - ((9 : K) * s * (v₂ : K)) - ((27 : K) * s * (v₃ : K)) + ((9 : K) * s) + ((2 : K) * (v₃ : K))) ≠ 0 := by
    have hev := hs_all sP0 (by simp)
    convert hev using 1; simp only [sP0, polyOfList, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_zero]; ring
  have hs_nz2 : (((42 : K) * s * (v₁ : K)) - ((9 : K) * s * (v₂ : K)) - ((9 : K) * s * (v₃ : K)) + ((33 : K) * s) - ((4 : K) * (v₁ : K)) + ((6 : K) * (v₂ : K)) + (2 : K)) ≠ 0 := by
    have hev := hs_all sP1 (by simp)
    convert hev using 1; simp only [sP1, polyOfList, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_zero]; ring
  have hs_nz3 : (s - (2 : K)) ≠ 0 := by
    have hev := hs_all sP2 (by simp)
    convert hev using 1; simp only [sP2, polyOfList, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_zero]; ring
  have hcM0 := c1b_Bm_mid_s0b_M0_cond v₁ v₂ v₃ hc1 hc2 hs hv2 hv3 hlo hhi hd3 hacc hv_nz1 hv_nz2 hv_nz3 hs_nz1 hs_nz2 hs_nz3
  have hM0 := mkB1CurveBlockD_xtK hF₀ hF₁ hF₂ hF₃ 4 (by b1_om) (-v₂) (-v₁ - 1) 1 (by b1_om) 0 1
    (C_k := (((1 : K)) / (c₂))) (A_k := s) (div_ne_zero ((by norm_num : (1 : K) ≠ 0)) (hc2)) hs (.XE (.TE 0)) (.XL) hcM0.1 hcM0.2.1
    (v₁ - v₂) 0 _ _ (by b1_om) (by b1_om) hcM0.2.2.1 hcM0.2.2.2
  have hcM1 := c1b_Bm_mid_s0b_M1_cond v₁ v₂ v₃ hc1 hc2 hs hv2 hv3 hlo hhi hd3 hacc hv_nz1 hv_nz2 hv_nz3 hs_nz1 hs_nz2 hs_nz3
  have hM1 := mkB1CurveBlockD_xtK hF₀ hF₁ hF₂ hF₃ 4 (by b1_om) (-v₂) (-v₁ - 1) 1 (by b1_om) 0 1
    (C_k := (((2 : K)) / (c₂))) (A_k := (1 : K)) (div_ne_zero ((by norm_num : (2 : K) ≠ 0)) (hc2)) (by norm_num : (1 : K) ≠ 0) (.XE (.TE 0)) (.XL) hcM1.1 hcM1.2.1
    (v₁ - v₂) 0 _ _ (by b1_om) (by b1_om) hcM1.2.2.1 hcM1.2.2.2
  have hcM2 := c1b_Bm_mid_s0b_M2_cond v₁ v₂ v₃ hc1 hc2 hs hv2 hv3 hlo hhi hd3 hacc hv_nz1 hv_nz2 hv_nz3 hs_nz1 hs_nz2 hs_nz3
  have hM2 := mkB1CurveBlockD_xtK hF₀ hF₁ hF₂ hF₃ 4 (by b1_om) (-v₂) (-v₁ - 1) 1 (by b1_om) 0 1
    (C_k := (((1 : K)) / (c₂))) (A_k := (2 : K)) (div_ne_zero ((by norm_num : (1 : K) ≠ 0)) (hc2)) (by norm_num : (2 : K) ≠ 0) (.XE (.TE 0)) (.XL) hcM2.1 hcM2.2.1
    (v₁ - v₂) 0 _ _ (by b1_om) (by b1_om) hcM2.2.2.1 hcM2.2.2.2
  have hcM3 := c1b_Bm_mid_s0b_M3_cond v₁ v₂ v₃ hc1 hc2 hs hv2 hv3 hlo hhi hd3 hacc hv_nz1 hv_nz2 hv_nz3 hs_nz1 hs_nz2 hs_nz3
  have hM3 := mkB1CurveBlockD_xtK hF₀ hF₁ hF₂ hF₃ 4 (by b1_om) (-v₂) (-v₁ - 1) 1 (by b1_om) 0 1
    (C_k := (((3 : K)) / (c₂))) (A_k := (1 : K)) (div_ne_zero ((by norm_num : (3 : K) ≠ 0)) (hc2)) (by norm_num : (1 : K) ≠ 0) (.XE (.TE 0)) (.XL) hcM3.1 hcM3.2.1
    (v₁ - v₂) 0 _ _ (by b1_om) (by b1_om) hcM3.2.2.1 hcM3.2.2.2
  have hcM4 := c1b_Bm_mid_s0b_M4_cond v₁ v₂ v₃ hc1 hc2 hs hv2 hv3 hlo hhi hd3 hacc hv_nz1 hv_nz2 hv_nz3 hs_nz1 hs_nz2 hs_nz3
  have hM4 := mkB1CurveBlockD_xtK hF₀ hF₁ hF₂ hF₃ 4 (by b1_om) (-v₂) (-v₁ - 1) 1 (by b1_om) 0 1
    (C_k := (((1 : K)) / (c₂))) (A_k := (3 : K)) (div_ne_zero ((by norm_num : (1 : K) ≠ 0)) (hc2)) (by norm_num : (3 : K) ≠ 0) (.XE (.TE 0)) (.XL) hcM4.1 hcM4.2.1
    (v₁ - v₂) 0 _ _ (by b1_om) (by b1_om) hcM4.2.2.1 hcM4.2.2.2
  have hcM5 := c1b_Bm_mid_s0b_M5_cond v₁ v₂ v₃ hc1 hc2 hs hv2 hv3 hlo hhi hd3 hacc hv_nz1 hv_nz2 hv_nz3 hs_nz1 hs_nz2 hs_nz3
  have hM5 := mkB1CurveBlockD_xtK hF₀ hF₁ hF₂ hF₃ 4 (by b1_om) (-v₂) (-v₁ - 1) 1 (by b1_om) 0 1
    (C_k := (((2 : K)) / (c₂))) (A_k := (3 : K)) (div_ne_zero ((by norm_num : (2 : K) ≠ 0)) (hc2)) (by norm_num : (3 : K) ≠ 0) (.XE (.TE 0)) (.XL) hcM5.1 hcM5.2.1
    (v₁ - v₂) 0 _ _ (by b1_om) (by b1_om) hcM5.2.2.1 hcM5.2.2.2
  have hL0 := b1_step_ord_xt_staged hF₀ hF₁ hF₂ hF₃ hM0.2.2 hM1.2.2 hM2.2.2 _ _ _ _ _ (c1b_Bm_mid_s0b_L0_cond v₁ v₂ v₃ hc1 hc2 hs hv2 hv3 hlo hhi hd3 hacc hv_nz1 hv_nz2 hv_nz3 hs_nz1 hs_nz2 hs_nz3)
  have hL1 := b1_step_ord_xt_staged hF₀ hF₁ hF₂ hF₃ hL0.2.1 hM3.2.2 hM4.2.2 _ _ _ _ _ (c1b_Bm_mid_s0b_L1_cond v₁ v₂ v₃ hc1 hc2 hs hv2 hv3 hlo hhi hd3 hacc hv_nz1 hv_nz2 hv_nz3 hs_nz1 hs_nz2 hs_nz3)
  have hL2 := b1_step_ord_xt_staged hF₀ hF₁ hF₂ hF₃ hL0.2.2.1 hL1.2.2.1 hM5.2.2 _ _ _ _ _ (c1b_Bm_mid_s0b_L2_cond v₁ v₂ v₃ hc1 hc2 hs hv2 hv3 hlo hhi hd3 hacc hv_nz1 hv_nz2 hv_nz3 hs_nz1 hs_nz2 hs_nz3)
  have hL3 := b1_step_ord_xt_staged hF₀ hF₁ hF₂ hF₃ hL0.2.2.2 hL1.2.2.2 hL2.2.2.2 _ _ _ _ _ (c1b_Bm_mid_s0b_L3_cond v₁ v₂ v₃ hc1 hc2 hs hv2 hv3 hlo hhi hd3 hacc hv_nz1 hv_nz2 hv_nz3 hs_nz1 hs_nz2 hs_nz3)
  have hR0 := b1_step_ord_xt_staged hF₀ hF₁ hF₂ hF₃ hM2.2.2 hM4.2.2 hM5.2.2 _ _ _ _ _ (c1b_Bm_mid_s0b_R0_cond v₁ v₂ v₃ hc1 hc2 hs hv2 hv3 hlo hhi hd3 hacc hv_nz1 hv_nz2 hv_nz3 hs_nz1 hs_nz2 hs_nz3)
  have hR1 := b1_step_ord_xt_staged hF₀ hF₁ hF₂ hF₃ hM1.2.2 hM3.2.2 hR0.2.2.2 _ _ _ _ _ (c1b_Bm_mid_s0b_R1_cond v₁ v₂ v₃ hc1 hc2 hs hv2 hv3 hlo hhi hd3 hacc hv_nz1 hv_nz2 hv_nz3 hs_nz1 hs_nz2 hs_nz3)
  have hR2 := b1_step_ord_xt_staged hF₀ hF₁ hF₂ hF₃ hM0.2.2 hR1.2.2.1 hR0.2.2.1 _ _ _ _ _ (c1b_Bm_mid_s0b_R2_cond v₁ v₂ v₃ hc1 hc2 hs hv2 hv3 hlo hhi hd3 hacc hv_nz1 hv_nz2 hv_nz3 hs_nz1 hs_nz2 hs_nz3)
  have hR3 := b1_step_ord_xt_staged hF₀ hF₁ hF₂ hF₃ hR2.2.1 hR1.2.1 hR0.2.1 _ _ _ _ _ (c1b_Bm_mid_s0b_R3_cond v₁ v₂ v₃ hc1 hc2 hs hv2 hv3 hlo hhi hd3 hacc hv_nz1 hv_nz2 hv_nz3 hs_nz1 hs_nz2 hs_nz3)
  refine finish_xt_chamber ⟨hM0.1, hM0.2.1⟩ ⟨hM1.1, hM1.2.1⟩ ⟨hM2.1, hM2.2.1⟩
    ⟨hM3.1, hM3.2.1⟩ ⟨hM4.1, hM4.2.1⟩ ⟨hM5.1, hM5.2.1⟩
    hL0.1 hL1.1 hL2.1 hL3.1 hR0.1 hR1.1 hR2.1 hR3.1 1 0 1 ?_
  simp only [leftPath, rightPath, step₁₂₃, step₁₂₄, step₁₃₄, step₂₃₄, onTriple, readTriple,
    Function.update_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Fin.isValue, Fin.reduceEq, ↓reduceIte]
  exact pgl2_of_ord_neK hL2.2.1 hR3.2.2.1 0 1 (by dsimp; omega)

end IntegrableSystems.Simplex.ThreeFold.ClassB1GenD6a
