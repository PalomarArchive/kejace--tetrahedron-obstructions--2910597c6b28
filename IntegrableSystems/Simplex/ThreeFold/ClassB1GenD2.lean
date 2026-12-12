module

public import IntegrableSystems.Simplex.ThreeFold.ClassB1Staged

@[expose] public section

namespace IntegrableSystems.Simplex.ThreeFold.ClassB1GenD2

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
private theorem c1b_D1_Bm_sub_M0_cond {K : Type u} [Field K] [CharZero K]
    (v₁ v₂ v₃ : ℤ) {c₁ c₂ s : K}
    (hc1 : c₁ ≠ 0) (hc2 : c₂ ≠ 0) (hs : s ≠ 0)
    (hv1 : v₁ = -v₂ - 2)
    (hv2 : v₂ ≤ -2)
    (hv3 : v₃ = -v₂ - 1)
    (hv_nz1 : ((v₂ : K) + (1 : K)) ≠ 0)
    (hs_nz1 : (((2 : K) * c₁ * (s * s) * (v₂ : K)) + ((2 : K) * c₁ * (s * s)) + ((3 : K) * c₁ * s * (v₂ : K)) + ((3 : K) * c₁ * s) + ((18 : K) * c₁ * (v₂ : K)) + ((18 : K) * c₁) + ((3 : K) * (s * s)) - ((24 : K) * s)) ≠ 0)
    (hs_nz2 : (((2 : K) * s) - (3 : K)) ≠ 0)
    (hs_nz3 : (((3 : K) * c₁ * (v₂ : K)) + ((3 : K) * c₁) - ((2 : K) * (s * s))) ≠ 0)
    (hs_nz4 : (((9 : K) * c₁ * (v₂ : K)) + ((9 : K) * c₁) - ((10 : K) * (s * s))) ≠ 0)
    (hs_nz5 : (s - (3 : K)) ≠ 0) :
    XTCondQ (.XE (.TE 0)) 0 ((v₂) * 1 + (-v₂)) ⟨5, 0, [1]⟩ ⟨5, 0, [c₂ * ((((1 : K)) / (c₂)))]⟩ ∧
    XTCondQ (.XE (.TL)) (match (.XE (.TE 0) : XTMode) with | .XL => 0 | .XR => (v₂) * 1 + (-v₂) | .XE _ => 0) ((-v₂ - 1) * 1 + (-v₁ - 1))
      (xtAddJ (.XE (.TE 0)) ⟨5, 0, [1]⟩ ⟨5, 0, [c₂ * ((((1 : K)) / (c₂)))]⟩) ⟨5, 1, [(1 : K)]⟩ ∧
    JPDivOK ⟨5, 0, [-((c₁) * ((((1 : K)) / (c₂))))]⟩ (xtAddJ (.XE (.TL)) (xtAddJ (.XE (.TE 0)) ⟨5, 0, [1]⟩ ⟨5, 0, [c₂ * ((((1 : K)) / (c₂)))]⟩) ⟨5, 1, [(1 : K)]⟩) ⟨4, 0, [(((-c₁)) / ((2 : K) * c₂)), ((c₁) / ((4 : K) * c₂)), (((-c₁)) / ((8 : K) * c₂)), ((c₁) / ((16 : K) * c₂))]⟩ ∧
    JPDivOK (jpMul ⟨5, 1, [(1 : K)]⟩ ⟨4, 0, [(((-c₁)) / ((2 : K) * c₂)), ((c₁) / ((4 : K) * c₂)), (((-c₁)) / ((8 : K) * c₂)), ((c₁) / ((16 : K) * c₂))]⟩) ⟨5, 0, [(((1 : K)) / (c₂))]⟩ ⟨4, 1, [(((-c₁)) / ((2 : K))), ((c₁) / ((4 : K))), (((-c₁)) / ((8 : K))), ((c₁) / ((16 : K)))]⟩ := by
  try generalize h__d2 : (((2 : K) * c₁ * (s * s) * (v₂ : K)) + ((2 : K) * c₁ * (s * s)) + ((3 : K) * c₁ * s * (v₂ : K)) + ((3 : K) * c₁ * s) + ((18 : K) * c₁ * (v₂ : K)) + ((18 : K) * c₁) + ((3 : K) * (s * s)) - ((24 : K) * s)) = d__2 at *
  try generalize h__d5 : (((9 : K) * c₁ * (v₂ : K)) + ((9 : K) * c₁) - ((10 : K) * (s * s))) = d__5 at *
  try generalize h__d4 : (((3 : K) * c₁ * (v₂ : K)) + ((3 : K) * c₁) - ((2 : K) * (s * s))) = d__4 at *
  try generalize h__d3 : (((2 : K) * s) - (3 : K)) = d__3 at *
  try generalize h__d1 : ((v₂ : K) + (1 : K)) = d__1 at *
  try generalize h__d6 : (s - (3 : K)) = d__6 at *
  refine ⟨⟨by b1_om, by b1_om, by b1_om, by b1_zto, by b1_nz_goal (by norm_num : (2 : K) ≠ 0)⟩, ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (by norm_num : (2 : K) ≠ 0)⟩,
    ⟨by b1_om, by b1_nz_goal (by norm_num : (2 : K) ≠ 0), by b1_om, by b1_om, by b1_eq⟩,
    ⟨by b1_om, by b1_nz_goal (div_ne_zero ((by norm_num : (1 : K) ≠ 0)) (hc2)), by b1_om, by b1_om, by b1_eq⟩⟩

set_option linter.unusedVariables false in
private theorem c1b_D1_Bm_sub_M1_cond {K : Type u} [Field K] [CharZero K]
    (v₁ v₂ v₃ : ℤ) {c₁ c₂ s : K}
    (hc1 : c₁ ≠ 0) (hc2 : c₂ ≠ 0) (hs : s ≠ 0)
    (hv1 : v₁ = -v₂ - 2)
    (hv2 : v₂ ≤ -2)
    (hv3 : v₃ = -v₂ - 1)
    (hv_nz1 : ((v₂ : K) + (1 : K)) ≠ 0)
    (hs_nz1 : (((2 : K) * c₁ * (s * s) * (v₂ : K)) + ((2 : K) * c₁ * (s * s)) + ((3 : K) * c₁ * s * (v₂ : K)) + ((3 : K) * c₁ * s) + ((18 : K) * c₁ * (v₂ : K)) + ((18 : K) * c₁) + ((3 : K) * (s * s)) - ((24 : K) * s)) ≠ 0)
    (hs_nz2 : (((2 : K) * s) - (3 : K)) ≠ 0)
    (hs_nz3 : (((3 : K) * c₁ * (v₂ : K)) + ((3 : K) * c₁) - ((2 : K) * (s * s))) ≠ 0)
    (hs_nz4 : (((9 : K) * c₁ * (v₂ : K)) + ((9 : K) * c₁) - ((10 : K) * (s * s))) ≠ 0)
    (hs_nz5 : (s - (3 : K)) ≠ 0) :
    XTCondQ (.XE (.TE 0)) 0 ((v₂) * 1 + (-v₂)) ⟨5, 0, [1]⟩ ⟨5, 0, [c₂ * ((((2 : K)) / (c₂)))]⟩ ∧
    XTCondQ (.XE (.TL)) (match (.XE (.TE 0) : XTMode) with | .XL => 0 | .XR => (v₂) * 1 + (-v₂) | .XE _ => 0) ((-v₂ - 1) * 1 + (-v₁ - 1))
      (xtAddJ (.XE (.TE 0)) ⟨5, 0, [1]⟩ ⟨5, 0, [c₂ * ((((2 : K)) / (c₂)))]⟩) ⟨5, 1, [(1 : K)]⟩ ∧
    JPDivOK ⟨5, 0, [-((c₁) * ((((2 : K)) / (c₂))))]⟩ (xtAddJ (.XE (.TL)) (xtAddJ (.XE (.TE 0)) ⟨5, 0, [1]⟩ ⟨5, 0, [c₂ * ((((2 : K)) / (c₂)))]⟩) ⟨5, 1, [(1 : K)]⟩) ⟨4, 0, [(((-(2 : K) * c₁)) / ((3 : K) * c₂)), ((((2 : K) * c₁)) / ((9 : K) * c₂)), (((-(2 : K) * c₁)) / ((27 : K) * c₂)), ((((2 : K) * c₁)) / ((81 : K) * c₂))]⟩ ∧
    JPDivOK (jpMul ⟨5, 1, [(1 : K)]⟩ ⟨4, 0, [(((-(2 : K) * c₁)) / ((3 : K) * c₂)), ((((2 : K) * c₁)) / ((9 : K) * c₂)), (((-(2 : K) * c₁)) / ((27 : K) * c₂)), ((((2 : K) * c₁)) / ((81 : K) * c₂))]⟩) ⟨5, 0, [(((2 : K)) / (c₂))]⟩ ⟨4, 1, [(((-c₁)) / ((3 : K))), ((c₁) / ((9 : K))), (((-c₁)) / ((27 : K))), ((c₁) / ((81 : K)))]⟩ := by
  try generalize h__d2 : (((2 : K) * c₁ * (s * s) * (v₂ : K)) + ((2 : K) * c₁ * (s * s)) + ((3 : K) * c₁ * s * (v₂ : K)) + ((3 : K) * c₁ * s) + ((18 : K) * c₁ * (v₂ : K)) + ((18 : K) * c₁) + ((3 : K) * (s * s)) - ((24 : K) * s)) = d__2 at *
  try generalize h__d5 : (((9 : K) * c₁ * (v₂ : K)) + ((9 : K) * c₁) - ((10 : K) * (s * s))) = d__5 at *
  try generalize h__d4 : (((3 : K) * c₁ * (v₂ : K)) + ((3 : K) * c₁) - ((2 : K) * (s * s))) = d__4 at *
  try generalize h__d3 : (((2 : K) * s) - (3 : K)) = d__3 at *
  try generalize h__d1 : ((v₂ : K) + (1 : K)) = d__1 at *
  try generalize h__d6 : (s - (3 : K)) = d__6 at *
  refine ⟨⟨by b1_om, by b1_om, by b1_om, by b1_zto, by b1_nz_goal (by norm_num : (3 : K) ≠ 0)⟩, ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (by norm_num : (3 : K) ≠ 0)⟩,
    ⟨by b1_om, by b1_nz_goal (by norm_num : (3 : K) ≠ 0), by b1_om, by b1_om, by b1_eq⟩,
    ⟨by b1_om, by b1_nz_goal (div_ne_zero ((by norm_num : (2 : K) ≠ 0)) (hc2)), by b1_om, by b1_om, by b1_eq⟩⟩

set_option linter.unusedVariables false in
private theorem c1b_D1_Bm_sub_M2_cond {K : Type u} [Field K] [CharZero K]
    (v₁ v₂ v₃ : ℤ) {c₁ c₂ s : K}
    (hc1 : c₁ ≠ 0) (hc2 : c₂ ≠ 0) (hs : s ≠ 0)
    (hv1 : v₁ = -v₂ - 2)
    (hv2 : v₂ ≤ -2)
    (hv3 : v₃ = -v₂ - 1)
    (hv_nz1 : ((v₂ : K) + (1 : K)) ≠ 0)
    (hs_nz1 : (((2 : K) * c₁ * (s * s) * (v₂ : K)) + ((2 : K) * c₁ * (s * s)) + ((3 : K) * c₁ * s * (v₂ : K)) + ((3 : K) * c₁ * s) + ((18 : K) * c₁ * (v₂ : K)) + ((18 : K) * c₁) + ((3 : K) * (s * s)) - ((24 : K) * s)) ≠ 0)
    (hs_nz2 : (((2 : K) * s) - (3 : K)) ≠ 0)
    (hs_nz3 : (((3 : K) * c₁ * (v₂ : K)) + ((3 : K) * c₁) - ((2 : K) * (s * s))) ≠ 0)
    (hs_nz4 : (((9 : K) * c₁ * (v₂ : K)) + ((9 : K) * c₁) - ((10 : K) * (s * s))) ≠ 0)
    (hs_nz5 : (s - (3 : K)) ≠ 0) :
    XTCondQ (.XE (.TE 0)) 0 ((v₂) * 1 + (-v₂)) ⟨5, 0, [1]⟩ ⟨5, 0, [c₂ * ((((1 : K)) / (c₂)))]⟩ ∧
    XTCondQ (.XE (.TL)) (match (.XE (.TE 0) : XTMode) with | .XL => 0 | .XR => (v₂) * 1 + (-v₂) | .XE _ => 0) ((-v₂ - 1) * 1 + (-v₁ - 1))
      (xtAddJ (.XE (.TE 0)) ⟨5, 0, [1]⟩ ⟨5, 0, [c₂ * ((((1 : K)) / (c₂)))]⟩) ⟨5, 1, [s]⟩ ∧
    JPDivOK ⟨5, 0, [-((c₁) * ((((1 : K)) / (c₂))))]⟩ (xtAddJ (.XE (.TL)) (xtAddJ (.XE (.TE 0)) ⟨5, 0, [1]⟩ ⟨5, 0, [c₂ * ((((1 : K)) / (c₂)))]⟩) ⟨5, 1, [s]⟩) ⟨4, 0, [(((-c₁)) / ((2 : K) * c₂)), (((c₁ * s)) / ((4 : K) * c₂)), (((-c₁ * s * s)) / ((8 : K) * c₂)), (((c₁ * s * s * s)) / ((16 : K) * c₂))]⟩ ∧
    JPDivOK (jpMul ⟨5, 1, [s]⟩ ⟨4, 0, [(((-c₁)) / ((2 : K) * c₂)), (((c₁ * s)) / ((4 : K) * c₂)), (((-c₁ * s * s)) / ((8 : K) * c₂)), (((c₁ * s * s * s)) / ((16 : K) * c₂))]⟩) ⟨5, 0, [(((1 : K)) / (c₂))]⟩ ⟨4, 1, [(((-c₁ * s)) / ((2 : K))), (((c₁ * s * s)) / ((4 : K))), (((-c₁ * s * s * s)) / ((8 : K))), (((c₁ * s * s * s * s)) / ((16 : K)))]⟩ := by
  try generalize h__d2 : (((2 : K) * c₁ * (s * s) * (v₂ : K)) + ((2 : K) * c₁ * (s * s)) + ((3 : K) * c₁ * s * (v₂ : K)) + ((3 : K) * c₁ * s) + ((18 : K) * c₁ * (v₂ : K)) + ((18 : K) * c₁) + ((3 : K) * (s * s)) - ((24 : K) * s)) = d__2 at *
  try generalize h__d5 : (((9 : K) * c₁ * (v₂ : K)) + ((9 : K) * c₁) - ((10 : K) * (s * s))) = d__5 at *
  try generalize h__d4 : (((3 : K) * c₁ * (v₂ : K)) + ((3 : K) * c₁) - ((2 : K) * (s * s))) = d__4 at *
  try generalize h__d3 : (((2 : K) * s) - (3 : K)) = d__3 at *
  try generalize h__d1 : ((v₂ : K) + (1 : K)) = d__1 at *
  try generalize h__d6 : (s - (3 : K)) = d__6 at *
  refine ⟨⟨by b1_om, by b1_om, by b1_om, by b1_zto, by b1_nz_goal (by norm_num : (2 : K) ≠ 0)⟩, ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (by norm_num : (2 : K) ≠ 0)⟩,
    ⟨by b1_om, by b1_nz_goal (by norm_num : (2 : K) ≠ 0), by b1_om, by b1_om, by b1_eq⟩,
    ⟨by b1_om, by b1_nz_goal (div_ne_zero ((by norm_num : (1 : K) ≠ 0)) (hc2)), by b1_om, by b1_om, by b1_eq⟩⟩

set_option linter.unusedVariables false in
private theorem c1b_D1_Bm_sub_M3_cond {K : Type u} [Field K] [CharZero K]
    (v₁ v₂ v₃ : ℤ) {c₁ c₂ s : K}
    (hc1 : c₁ ≠ 0) (hc2 : c₂ ≠ 0) (hs : s ≠ 0)
    (hv1 : v₁ = -v₂ - 2)
    (hv2 : v₂ ≤ -2)
    (hv3 : v₃ = -v₂ - 1)
    (hv_nz1 : ((v₂ : K) + (1 : K)) ≠ 0)
    (hs_nz1 : (((2 : K) * c₁ * (s * s) * (v₂ : K)) + ((2 : K) * c₁ * (s * s)) + ((3 : K) * c₁ * s * (v₂ : K)) + ((3 : K) * c₁ * s) + ((18 : K) * c₁ * (v₂ : K)) + ((18 : K) * c₁) + ((3 : K) * (s * s)) - ((24 : K) * s)) ≠ 0)
    (hs_nz2 : (((2 : K) * s) - (3 : K)) ≠ 0)
    (hs_nz3 : (((3 : K) * c₁ * (v₂ : K)) + ((3 : K) * c₁) - ((2 : K) * (s * s))) ≠ 0)
    (hs_nz4 : (((9 : K) * c₁ * (v₂ : K)) + ((9 : K) * c₁) - ((10 : K) * (s * s))) ≠ 0)
    (hs_nz5 : (s - (3 : K)) ≠ 0) :
    XTCondQ (.XE (.TE 0)) 0 ((v₂) * 1 + (-v₂)) ⟨5, 0, [1]⟩ ⟨5, 0, [c₂ * ((((3 : K)) / (c₂)))]⟩ ∧
    XTCondQ (.XE (.TL)) (match (.XE (.TE 0) : XTMode) with | .XL => 0 | .XR => (v₂) * 1 + (-v₂) | .XE _ => 0) ((-v₂ - 1) * 1 + (-v₁ - 1))
      (xtAddJ (.XE (.TE 0)) ⟨5, 0, [1]⟩ ⟨5, 0, [c₂ * ((((3 : K)) / (c₂)))]⟩) ⟨5, 1, [(1 : K)]⟩ ∧
    JPDivOK ⟨5, 0, [-((c₁) * ((((3 : K)) / (c₂))))]⟩ (xtAddJ (.XE (.TL)) (xtAddJ (.XE (.TE 0)) ⟨5, 0, [1]⟩ ⟨5, 0, [c₂ * ((((3 : K)) / (c₂)))]⟩) ⟨5, 1, [(1 : K)]⟩) ⟨4, 0, [(((-(3 : K) * c₁)) / ((4 : K) * c₂)), ((((3 : K) * c₁)) / ((16 : K) * c₂)), (((-(3 : K) * c₁)) / ((64 : K) * c₂)), ((((3 : K) * c₁)) / ((256 : K) * c₂))]⟩ ∧
    JPDivOK (jpMul ⟨5, 1, [(1 : K)]⟩ ⟨4, 0, [(((-(3 : K) * c₁)) / ((4 : K) * c₂)), ((((3 : K) * c₁)) / ((16 : K) * c₂)), (((-(3 : K) * c₁)) / ((64 : K) * c₂)), ((((3 : K) * c₁)) / ((256 : K) * c₂))]⟩) ⟨5, 0, [(((3 : K)) / (c₂))]⟩ ⟨4, 1, [(((-c₁)) / ((4 : K))), ((c₁) / ((16 : K))), (((-c₁)) / ((64 : K))), ((c₁) / ((256 : K)))]⟩ := by
  try generalize h__d2 : (((2 : K) * c₁ * (s * s) * (v₂ : K)) + ((2 : K) * c₁ * (s * s)) + ((3 : K) * c₁ * s * (v₂ : K)) + ((3 : K) * c₁ * s) + ((18 : K) * c₁ * (v₂ : K)) + ((18 : K) * c₁) + ((3 : K) * (s * s)) - ((24 : K) * s)) = d__2 at *
  try generalize h__d5 : (((9 : K) * c₁ * (v₂ : K)) + ((9 : K) * c₁) - ((10 : K) * (s * s))) = d__5 at *
  try generalize h__d4 : (((3 : K) * c₁ * (v₂ : K)) + ((3 : K) * c₁) - ((2 : K) * (s * s))) = d__4 at *
  try generalize h__d3 : (((2 : K) * s) - (3 : K)) = d__3 at *
  try generalize h__d1 : ((v₂ : K) + (1 : K)) = d__1 at *
  try generalize h__d6 : (s - (3 : K)) = d__6 at *
  refine ⟨⟨by b1_om, by b1_om, by b1_om, by b1_zto, by b1_nz_goal (by norm_num : (4 : K) ≠ 0)⟩, ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (by norm_num : (4 : K) ≠ 0)⟩,
    ⟨by b1_om, by b1_nz_goal (by norm_num : (4 : K) ≠ 0), by b1_om, by b1_om, by b1_eq⟩,
    ⟨by b1_om, by b1_nz_goal (div_ne_zero ((by norm_num : (3 : K) ≠ 0)) (hc2)), by b1_om, by b1_om, by b1_eq⟩⟩

set_option linter.unusedVariables false in
private theorem c1b_D1_Bm_sub_M4_cond {K : Type u} [Field K] [CharZero K]
    (v₁ v₂ v₃ : ℤ) {c₁ c₂ s : K}
    (hc1 : c₁ ≠ 0) (hc2 : c₂ ≠ 0) (hs : s ≠ 0)
    (hv1 : v₁ = -v₂ - 2)
    (hv2 : v₂ ≤ -2)
    (hv3 : v₃ = -v₂ - 1)
    (hv_nz1 : ((v₂ : K) + (1 : K)) ≠ 0)
    (hs_nz1 : (((2 : K) * c₁ * (s * s) * (v₂ : K)) + ((2 : K) * c₁ * (s * s)) + ((3 : K) * c₁ * s * (v₂ : K)) + ((3 : K) * c₁ * s) + ((18 : K) * c₁ * (v₂ : K)) + ((18 : K) * c₁) + ((3 : K) * (s * s)) - ((24 : K) * s)) ≠ 0)
    (hs_nz2 : (((2 : K) * s) - (3 : K)) ≠ 0)
    (hs_nz3 : (((3 : K) * c₁ * (v₂ : K)) + ((3 : K) * c₁) - ((2 : K) * (s * s))) ≠ 0)
    (hs_nz4 : (((9 : K) * c₁ * (v₂ : K)) + ((9 : K) * c₁) - ((10 : K) * (s * s))) ≠ 0)
    (hs_nz5 : (s - (3 : K)) ≠ 0) :
    XTCondQ (.XE (.TE 0)) 0 ((v₂) * 1 + (-v₂)) ⟨5, 0, [1]⟩ ⟨5, 0, [c₂ * ((((1 : K)) / (c₂)))]⟩ ∧
    XTCondQ (.XE (.TL)) (match (.XE (.TE 0) : XTMode) with | .XL => 0 | .XR => (v₂) * 1 + (-v₂) | .XE _ => 0) ((-v₂ - 1) * 1 + (-v₁ - 1))
      (xtAddJ (.XE (.TE 0)) ⟨5, 0, [1]⟩ ⟨5, 0, [c₂ * ((((1 : K)) / (c₂)))]⟩) ⟨5, 1, [(3 : K)]⟩ ∧
    JPDivOK ⟨5, 0, [-((c₁) * ((((1 : K)) / (c₂))))]⟩ (xtAddJ (.XE (.TL)) (xtAddJ (.XE (.TE 0)) ⟨5, 0, [1]⟩ ⟨5, 0, [c₂ * ((((1 : K)) / (c₂)))]⟩) ⟨5, 1, [(3 : K)]⟩) ⟨4, 0, [(((-c₁)) / ((2 : K) * c₂)), ((((3 : K) * c₁)) / ((4 : K) * c₂)), (((-(9 : K) * c₁)) / ((8 : K) * c₂)), ((((27 : K) * c₁)) / ((16 : K) * c₂))]⟩ ∧
    JPDivOK (jpMul ⟨5, 1, [(3 : K)]⟩ ⟨4, 0, [(((-c₁)) / ((2 : K) * c₂)), ((((3 : K) * c₁)) / ((4 : K) * c₂)), (((-(9 : K) * c₁)) / ((8 : K) * c₂)), ((((27 : K) * c₁)) / ((16 : K) * c₂))]⟩) ⟨5, 0, [(((1 : K)) / (c₂))]⟩ ⟨4, 1, [(((-(3 : K) * c₁)) / ((2 : K))), ((((9 : K) * c₁)) / ((4 : K))), (((-(27 : K) * c₁)) / ((8 : K))), ((((81 : K) * c₁)) / ((16 : K)))]⟩ := by
  try generalize h__d2 : (((2 : K) * c₁ * (s * s) * (v₂ : K)) + ((2 : K) * c₁ * (s * s)) + ((3 : K) * c₁ * s * (v₂ : K)) + ((3 : K) * c₁ * s) + ((18 : K) * c₁ * (v₂ : K)) + ((18 : K) * c₁) + ((3 : K) * (s * s)) - ((24 : K) * s)) = d__2 at *
  try generalize h__d5 : (((9 : K) * c₁ * (v₂ : K)) + ((9 : K) * c₁) - ((10 : K) * (s * s))) = d__5 at *
  try generalize h__d4 : (((3 : K) * c₁ * (v₂ : K)) + ((3 : K) * c₁) - ((2 : K) * (s * s))) = d__4 at *
  try generalize h__d3 : (((2 : K) * s) - (3 : K)) = d__3 at *
  try generalize h__d1 : ((v₂ : K) + (1 : K)) = d__1 at *
  try generalize h__d6 : (s - (3 : K)) = d__6 at *
  refine ⟨⟨by b1_om, by b1_om, by b1_om, by b1_zto, by b1_nz_goal (by norm_num : (2 : K) ≠ 0)⟩, ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (by norm_num : (2 : K) ≠ 0)⟩,
    ⟨by b1_om, by b1_nz_goal (by norm_num : (2 : K) ≠ 0), by b1_om, by b1_om, by b1_eq⟩,
    ⟨by b1_om, by b1_nz_goal (div_ne_zero ((by norm_num : (1 : K) ≠ 0)) (hc2)), by b1_om, by b1_om, by b1_eq⟩⟩

set_option linter.unusedVariables false in
private theorem c1b_D1_Bm_sub_M5_cond {K : Type u} [Field K] [CharZero K]
    (v₁ v₂ v₃ : ℤ) {c₁ c₂ s : K}
    (hc1 : c₁ ≠ 0) (hc2 : c₂ ≠ 0) (hs : s ≠ 0)
    (hv1 : v₁ = -v₂ - 2)
    (hv2 : v₂ ≤ -2)
    (hv3 : v₃ = -v₂ - 1)
    (hv_nz1 : ((v₂ : K) + (1 : K)) ≠ 0)
    (hs_nz1 : (((2 : K) * c₁ * (s * s) * (v₂ : K)) + ((2 : K) * c₁ * (s * s)) + ((3 : K) * c₁ * s * (v₂ : K)) + ((3 : K) * c₁ * s) + ((18 : K) * c₁ * (v₂ : K)) + ((18 : K) * c₁) + ((3 : K) * (s * s)) - ((24 : K) * s)) ≠ 0)
    (hs_nz2 : (((2 : K) * s) - (3 : K)) ≠ 0)
    (hs_nz3 : (((3 : K) * c₁ * (v₂ : K)) + ((3 : K) * c₁) - ((2 : K) * (s * s))) ≠ 0)
    (hs_nz4 : (((9 : K) * c₁ * (v₂ : K)) + ((9 : K) * c₁) - ((10 : K) * (s * s))) ≠ 0)
    (hs_nz5 : (s - (3 : K)) ≠ 0) :
    XTCondQ (.XE (.TE 0)) 0 ((v₂) * 1 + (-v₂)) ⟨5, 0, [1]⟩ ⟨5, 0, [c₂ * ((((2 : K)) / (c₂)))]⟩ ∧
    XTCondQ (.XE (.TL)) (match (.XE (.TE 0) : XTMode) with | .XL => 0 | .XR => (v₂) * 1 + (-v₂) | .XE _ => 0) ((-v₂ - 1) * 1 + (-v₁ - 1))
      (xtAddJ (.XE (.TE 0)) ⟨5, 0, [1]⟩ ⟨5, 0, [c₂ * ((((2 : K)) / (c₂)))]⟩) ⟨5, 1, [(3 : K)]⟩ ∧
    JPDivOK ⟨5, 0, [-((c₁) * ((((2 : K)) / (c₂))))]⟩ (xtAddJ (.XE (.TL)) (xtAddJ (.XE (.TE 0)) ⟨5, 0, [1]⟩ ⟨5, 0, [c₂ * ((((2 : K)) / (c₂)))]⟩) ⟨5, 1, [(3 : K)]⟩) ⟨3, 0, [(((-(2 : K) * c₁)) / ((3 : K) * c₂)), ((((2 : K) * c₁)) / ((3 : K) * c₂)), (((-(2 : K) * c₁)) / ((3 : K) * c₂))]⟩ ∧
    JPDivOK (jpMul ⟨5, 1, [(3 : K)]⟩ ⟨3, 0, [(((-(2 : K) * c₁)) / ((3 : K) * c₂)), ((((2 : K) * c₁)) / ((3 : K) * c₂)), (((-(2 : K) * c₁)) / ((3 : K) * c₂))]⟩) ⟨5, 0, [(((2 : K)) / (c₂))]⟩ ⟨3, 1, [(-c₁), c₁, (-c₁)]⟩ := by
  try generalize h__d2 : (((2 : K) * c₁ * (s * s) * (v₂ : K)) + ((2 : K) * c₁ * (s * s)) + ((3 : K) * c₁ * s * (v₂ : K)) + ((3 : K) * c₁ * s) + ((18 : K) * c₁ * (v₂ : K)) + ((18 : K) * c₁) + ((3 : K) * (s * s)) - ((24 : K) * s)) = d__2 at *
  try generalize h__d5 : (((9 : K) * c₁ * (v₂ : K)) + ((9 : K) * c₁) - ((10 : K) * (s * s))) = d__5 at *
  try generalize h__d4 : (((3 : K) * c₁ * (v₂ : K)) + ((3 : K) * c₁) - ((2 : K) * (s * s))) = d__4 at *
  try generalize h__d3 : (((2 : K) * s) - (3 : K)) = d__3 at *
  try generalize h__d1 : ((v₂ : K) + (1 : K)) = d__1 at *
  try generalize h__d6 : (s - (3 : K)) = d__6 at *
  refine ⟨⟨by b1_om, by b1_om, by b1_om, by b1_zto, by b1_nz_goal (by norm_num : (3 : K) ≠ 0)⟩, ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (by norm_num : (3 : K) ≠ 0)⟩,
    ⟨by b1_om, by b1_nz_goal (by norm_num : (3 : K) ≠ 0), by b1_om, by b1_om, by b1_eq⟩,
    ⟨by b1_om, by b1_nz_goal (div_ne_zero ((by norm_num : (2 : K) ≠ 0)) (hc2)), by b1_om, by b1_om, by b1_eq⟩⟩

set_option linter.unusedVariables false in
set_option maxHeartbeats 2400000 in
private theorem c1b_D1_Bm_sub_L0_cond {K : Type u} [Field K] [CharZero K]
    (v₁ v₂ v₃ : ℤ) {c₁ c₂ s : K}
    (hc1 : c₁ ≠ 0) (hc2 : c₂ ≠ 0) (hs : s ≠ 0)
    (hv1 : v₁ = -v₂ - 2)
    (hv2 : v₂ ≤ -2)
    (hv3 : v₃ = -v₂ - 1)
    (hv_nz1 : ((v₂ : K) + (1 : K)) ≠ 0)
    (hs_nz1 : (((2 : K) * c₁ * (s * s) * (v₂ : K)) + ((2 : K) * c₁ * (s * s)) + ((3 : K) * c₁ * s * (v₂ : K)) + ((3 : K) * c₁ * s) + ((18 : K) * c₁ * (v₂ : K)) + ((18 : K) * c₁) + ((3 : K) * (s * s)) - ((24 : K) * s)) ≠ 0)
    (hs_nz2 : (((2 : K) * s) - (3 : K)) ≠ 0)
    (hs_nz3 : (((3 : K) * c₁ * (v₂ : K)) + ((3 : K) * c₁) - ((2 : K) * (s * s))) ≠ 0)
    (hs_nz4 : (((9 : K) * c₁ * (v₂ : K)) + ((9 : K) * c₁) - ((10 : K) * (s * s))) ≠ 0)
    (hs_nz5 : (s - (3 : K)) ≠ 0) :
    B1StepStgCond ⟨.XE (.TL), .XR, .XE (.TL), .XL, .XL, .XE (.TR), .XL, .XE (.TL), .XL, .XE (.TE 0), .XL, .XR, .XR, .XE (.TL), .XE (.TE 0), .XE (.TL)⟩ (-v₂ - 2) (v₂) (-v₂ - 1) (c₁) c₂
      ⟨(-v₁ - 1), 0, (-v₂), (v₁ - v₂)⟩ ⟨(-v₁ - 1), 0, (-v₂), (v₁ - v₂)⟩ ⟨(-v₁ - 1), 0, (-v₂), (v₁ - v₂)⟩
      ⟨⟨5, 1, [(1 : K)]⟩, ⟨4, 1, [(((-c₁)) / ((2 : K))), ((c₁) / ((4 : K))), (((-c₁)) / ((8 : K))), ((c₁) / ((16 : K)))]⟩, ⟨5, 0, [(((1 : K)) / (c₂))]⟩, ⟨4, 0, [(((-c₁)) / ((2 : K) * c₂)), ((c₁) / ((4 : K) * c₂)), (((-c₁)) / ((8 : K) * c₂)), ((c₁) / ((16 : K) * c₂))]⟩⟩
      ⟨⟨5, 1, [(1 : K)]⟩, ⟨4, 1, [(((-c₁)) / ((3 : K))), ((c₁) / ((9 : K))), (((-c₁)) / ((27 : K))), ((c₁) / ((81 : K)))]⟩, ⟨5, 0, [(((2 : K)) / (c₂))]⟩, ⟨4, 0, [(((-(2 : K) * c₁)) / ((3 : K) * c₂)), ((((2 : K) * c₁)) / ((9 : K) * c₂)), (((-(2 : K) * c₁)) / ((27 : K) * c₂)), ((((2 : K) * c₁)) / ((81 : K) * c₂))]⟩⟩
      ⟨⟨5, 1, [s]⟩, ⟨4, 1, [(((-c₁ * s)) / ((2 : K))), (((c₁ * s * s)) / ((4 : K))), (((-c₁ * s * s * s)) / ((8 : K))), (((c₁ * s * s * s * s)) / ((16 : K)))]⟩, ⟨5, 0, [(((1 : K)) / (c₂))]⟩, ⟨4, 0, [(((-c₁)) / ((2 : K) * c₂)), (((c₁ * s)) / ((4 : K) * c₂)), (((-c₁ * s * s)) / ((8 : K) * c₂)), (((c₁ * s * s * s)) / ((16 : K) * c₂))]⟩⟩
      ⟨(-2 * v₁ + v₃ - 2), (-v₁ + v₃ - 1), (-v₁ - v₂ + v₃ - 1), (-v₂ + v₃ - 1)⟩ ⟨(-v₃), (v₁ + v₂ - v₃ + 2), (-2 * v₂ - 1), (v₁ - v₂)⟩ ⟨(-v₃), (v₁ - v₃ + 1), (-v₂), (v₁ - v₂)⟩
      ⟨⟨4, 1, [(((-c₁)) / ((2 : K) * c₂)), ((c₁) / ((4 : K) * c₂)), (((-c₁)) / ((8 : K) * c₂)), ((c₁) / ((16 : K) * c₂))]⟩,
       ⟨4, 1, [(((-(2 : K) * c₁)) / ((3 : K) * c₂)), ((((2 : K) * c₁)) / ((9 : K) * c₂)), (((-(2 : K) * c₁)) / ((27 : K) * c₂)), ((((2 : K) * c₁)) / ((81 : K) * c₂))]⟩,
       ⟨4, 1, [(((-c₁ * s)) / ((2 : K) * c₂)), (((c₁ * s * s)) / ((4 : K) * c₂)), (((-c₁ * s * s * s)) / ((8 : K) * c₂)), (((c₁ * s * s * s * s)) / ((16 : K) * c₂))]⟩,
       ⟨4, 2, [(1 : K)]⟩,
       ⟨4, 1, [((s) / (c₂)), (((-c₁ * s)) / (c₂)), (((c₁ * s * s)) / ((2 : K) * c₂)), (((-c₁ * s * s * s)) / ((4 : K) * c₂))]⟩,
       ⟨4, 1, [(((-c₁)) / (c₂ * c₂)), (((c₁ * s)) / ((2 : K) * c₂ * c₂)), (((-c₁ * s * s)) / ((4 : K) * c₂ * c₂)), (((c₁ * s * s * s)) / ((8 : K) * c₂ * c₂))]⟩,
       ⟨4, 0, [(((-c₁)) / ((2 : K) * c₂ * c₂)), ((((2 : K) * c₁ * c₁ + c₁)) / ((4 : K) * c₂ * c₂)), (((-(2 : K) * c₁ * c₁ * s - (2 : K) * c₁ * c₁ - c₁)) / ((8 : K) * c₂ * c₂)), ((((2 : K) * c₁ * c₁ * s * s + (2 : K) * c₁ * c₁ * s + (2 : K) * c₁ * c₁ + c₁)) / ((16 : K) * c₂ * c₂))]⟩,
       ⟨4, 0, [(((c₁ * c₁)) / ((3 : K) * c₂ * c₂)), (((-(3 : K) * c₁ * c₁ * s - (2 : K) * c₁ * c₁)) / ((18 : K) * c₂ * c₂)), ((((9 : K) * c₁ * c₁ * s * s + (6 : K) * c₁ * c₁ * s + (4 : K) * c₁ * c₁)) / ((108 : K) * c₂ * c₂)), (((-(27 : K) * c₁ * c₁ * s * s * s - (18 : K) * c₁ * c₁ * s * s - (12 : K) * c₁ * c₁ * s - (8 : K) * c₁ * c₁)) / ((648 : K) * c₂ * c₂))]⟩,
       ⟨4, 3, [(((-c₁ * s)) / ((2 : K) * c₂)), (((c₁ * s)) / ((4 : K) * c₂)), (((-c₁ * s)) / ((8 : K) * c₂)), (((c₁ * s)) / ((16 : K) * c₂))]⟩,
       ⟨4, 1, [(((-c₁ * c₁ * c₁ * s)) / ((6 : K) * c₂ * c₂ * c₂)), ((((3 : K) * c₁ * c₁ * c₁ * s * s + (5 : K) * c₁ * c₁ * c₁ * s)) / ((36 : K) * c₂ * c₂ * c₂)), (((-(9 : K) * c₁ * c₁ * c₁ * s * s * s - (15 : K) * c₁ * c₁ * c₁ * s * s - (19 : K) * c₁ * c₁ * c₁ * s)) / ((216 : K) * c₂ * c₂ * c₂)), ((((27 : K) * c₁ * c₁ * c₁ * s * s * s * s + (45 : K) * c₁ * c₁ * c₁ * s * s * s + (57 : K) * c₁ * c₁ * c₁ * s * s + (65 : K) * c₁ * c₁ * c₁ * s)) / ((1296 : K) * c₂ * c₂ * c₂))]⟩,
       ⟨4, 2, [(((-c₁ * c₁ * c₁)) / ((6 : K) * c₂ * c₂)), ((((3 : K) * c₁ * c₁ * c₁ * s + (5 : K) * c₁ * c₁ * c₁)) / ((36 : K) * c₂ * c₂)), (((-(9 : K) * c₁ * c₁ * c₁ * s * s - (15 : K) * c₁ * c₁ * c₁ * s - (19 : K) * c₁ * c₁ * c₁)) / ((216 : K) * c₂ * c₂)), ((((27 : K) * c₁ * c₁ * c₁ * s * s * s + (45 : K) * c₁ * c₁ * c₁ * s * s + (57 : K) * c₁ * c₁ * c₁ * s + (65 : K) * c₁ * c₁ * c₁)) / ((1296 : K) * c₂ * c₂))]⟩,
       ⟨4, 3, [(((c₁ * c₁ * s)) / ((3 : K) * c₂)), (((-(3 : K) * c₁ * c₁ * s * s - (2 : K) * c₁ * c₁ * s)) / ((18 : K) * c₂)), ((((9 : K) * c₁ * c₁ * s * s * s + (6 : K) * c₁ * c₁ * s * s + (4 : K) * c₁ * c₁ * s)) / ((108 : K) * c₂)), (((-(27 : K) * c₁ * c₁ * s * s * s * s - (18 : K) * c₁ * c₁ * s * s * s - (12 : K) * c₁ * c₁ * s * s - (8 : K) * c₁ * c₁ * s)) / ((648 : K) * c₂))]⟩,
       ⟨4, 2, [(((-c₁ * c₁ * s)) / ((6 : K) * c₂)), (((-(6 : K) * c₁ * c₁ * c₁ * s + (5 : K) * c₁ * c₁ * s)) / ((36 : K) * c₂)), ((((18 : K) * c₁ * c₁ * c₁ * s * s + (30 : K) * c₁ * c₁ * c₁ * s - (19 : K) * c₁ * c₁ * s)) / ((216 : K) * c₂)), (((-(54 : K) * c₁ * c₁ * c₁ * s * s * s - (90 : K) * c₁ * c₁ * c₁ * s * s - (114 : K) * c₁ * c₁ * c₁ * s + (65 : K) * c₁ * c₁ * s)) / ((1296 : K) * c₂))]⟩,
       ⟨4, 3, [(((-c₁ * c₁ * c₁ * s)) / ((6 : K) * c₂ * c₂ * c₂)), ((((3 : K) * c₁ * c₁ * c₁ * s * s + (5 : K) * c₁ * c₁ * c₁ * s)) / ((36 : K) * c₂ * c₂ * c₂)), (((-(9 : K) * c₁ * c₁ * c₁ * s * s * s - (15 : K) * c₁ * c₁ * c₁ * s * s - (19 : K) * c₁ * c₁ * c₁ * s)) / ((216 : K) * c₂ * c₂ * c₂)), ((((27 : K) * c₁ * c₁ * c₁ * s * s * s * s + (45 : K) * c₁ * c₁ * c₁ * s * s * s + (57 : K) * c₁ * c₁ * c₁ * s * s + (65 : K) * c₁ * c₁ * c₁ * s)) / ((1296 : K) * c₂ * c₂ * c₂))]⟩,
       ⟨4, 2, [(((-c₁)) / ((2 : K))), ((c₁) / ((4 : K))), (((-c₁)) / ((8 : K))), ((c₁) / ((16 : K)))]⟩,
       ⟨4, 1, [(((-c₁ * s)) / ((2 : K) * c₂)), (((c₁ * s)) / ((4 : K) * c₂)), (((-c₁ * s)) / ((8 : K) * c₂)), (((c₁ * s)) / ((16 : K) * c₂))]⟩,
       ⟨4, -1, [(((-c₂ * c₂)) / (c₁)), (((-(2 : K) * c₁ * c₂ * c₂ - c₂ * c₂ * s)) / ((2 : K) * c₁))]⟩,
       ⟨4, 0, [(((-(2 : K) * c₁)) / ((3 : K))), ((((3 : K) * c₁ * s - c₁)) / ((9 : K))), (((-(9 : K) * c₁ * s * s + (3 : K) * c₁ * s + (2 : K) * c₁)) / ((54 : K))), ((((27 : K) * c₁ * s * s * s - (9 : K) * c₁ * s * s - (6 : K) * c₁ * s - (4 : K) * c₁)) / ((324 : K)))]⟩,
       ⟨4, 0, [(1 : K), (-c₁), (((c₁ * s)) / ((2 : K))), (((-c₁ * s * s)) / ((4 : K)))]⟩,
       ⟨4, 0, [(1 : K), c₁, (((-c₁ * s)) / ((2 : K))), (((c₁ * s * s)) / ((4 : K)))]⟩,
       ⟨4, 0, [(1 : K), (-c₁), (((c₁ * s)) / ((2 : K))), (((-c₁ * s * s)) / ((4 : K)))]⟩,
       ⟨4, 0, [c₁, ((v₂ : K) * c₁ * c₁ + (2 : K) * c₁ * c₁), ((((v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ + (5 : K) * (v₂ : K) * c₁ * c₁ * c₁ - (v₂ : K) * c₁ * c₁ * s + (6 : K) * c₁ * c₁ * c₁ - (2 : K) * c₁ * c₁ * s)) / ((2 : K))), ((((2 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (18 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (6 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * s + (52 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (30 : K) * (v₂ : K) * c₁ * c₁ * c₁ * s + (3 : K) * (v₂ : K) * c₁ * c₁ * s * s + (48 : K) * c₁ * c₁ * c₁ * c₁ - (36 : K) * c₁ * c₁ * c₁ * s + (6 : K) * c₁ * c₁ * s * s)) / ((12 : K)))]⟩,
       ⟨3, 0, [c₂, (-(v₂ : K) * c₁ * c₂), ((((v₂ : K) * (v₂ : K) * c₁ * c₁ * c₂ - (v₂ : K) * c₁ * c₁ * c₂ + (v₂ : K) * c₁ * c₂ * s)) / ((2 : K)))]⟩,
       ⟨2, 0, [(1 : K), ((v₂ : K) * c₁ + c₁)]⟩,
       ⟨1, 0, [c₁]⟩,
       ⟨1, 0, [c₂]⟩,
       ⟨4, 0, [(1 : K), (-(v₂ : K) * c₁ - c₁), ((((v₂ : K) * (v₂ : K) * c₁ * c₁ + (3 : K) * (v₂ : K) * c₁ * c₁ + (v₂ : K) * c₁ * s + (2 : K) * c₁ * c₁ + c₁ * s)) / ((2 : K))), (((-(2 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ - (12 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ - (6 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * s - (22 : K) * (v₂ : K) * c₁ * c₁ * c₁ - (18 : K) * (v₂ : K) * c₁ * c₁ * s - (3 : K) * (v₂ : K) * c₁ * s * s - (12 : K) * c₁ * c₁ * c₁ - (12 : K) * c₁ * c₁ * s - (3 : K) * c₁ * s * s)) / ((12 : K)))]⟩,
       ⟨3, 0, [c₁, ((v₂ : K) * c₁ * c₁ + (2 : K) * c₁ * c₁), ((((v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ + (5 : K) * (v₂ : K) * c₁ * c₁ * c₁ - (v₂ : K) * c₁ * c₁ * s + (6 : K) * c₁ * c₁ * c₁ - (2 : K) * c₁ * c₁ * s)) / ((2 : K)))]⟩,
       ⟨4, 0, [c₂, (-(v₂ : K) * c₁ * c₂), ((((v₂ : K) * (v₂ : K) * c₁ * c₁ * c₂ - (v₂ : K) * c₁ * c₁ * c₂ + (v₂ : K) * c₁ * c₂ * s)) / ((2 : K))), (((-(2 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂ + (6 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂ - (6 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₂ * s - (4 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂ + (6 : K) * (v₂ : K) * c₁ * c₁ * c₂ * s - (3 : K) * (v₂ : K) * c₁ * c₂ * s * s)) / ((12 : K)))]⟩,
       ⟨3, 0, [(1 : K), ((v₂ : K) * c₁ + c₁), ((((v₂ : K) * (v₂ : K) * c₁ * c₁ + (3 : K) * (v₂ : K) * c₁ * c₁ - (v₂ : K) * c₁ * s + (2 : K) * c₁ * c₁ - c₁ * s)) / ((2 : K)))]⟩,
       ⟨4, 1, [(((c₁ * s)) / (c₂)), ((((v₂ : K) * c₁ * c₁ * s + c₁ * c₁ * s)) / (c₂)), ((((v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * s + (3 : K) * (v₂ : K) * c₁ * c₁ * c₁ * s - (v₂ : K) * c₁ * c₁ * s * s + (2 : K) * c₁ * c₁ * c₁ * s - c₁ * c₁ * s * s)) / ((2 : K) * c₂)), ((((2 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s + (12 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s - (6 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * s * s + (22 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s - (18 : K) * (v₂ : K) * c₁ * c₁ * c₁ * s * s + (3 : K) * (v₂ : K) * c₁ * c₁ * s * s * s + (12 : K) * c₁ * c₁ * c₁ * c₁ * s - (12 : K) * c₁ * c₁ * c₁ * s * s + (3 : K) * c₁ * c₁ * s * s * s)) / ((12 : K) * c₂))]⟩,
       ⟨3, 1, [s, (-(v₂ : K) * c₁ * s - c₁ * s + (1 : K)), ((((v₂ : K) * (v₂ : K) * c₁ * c₁ * s + (v₂ : K) * c₁ * c₁ * s + (v₂ : K) * c₁ * s * s + (2 : K) * (v₂ : K) * c₁ + c₁ * s * s + (2 : K) * c₁)) / ((2 : K)))]⟩,
       ⟨3, 2, [(((c₁ * s * s)) / ((2 : K) * c₂)), (((-(2 : K) * (v₂ : K) * c₁ * c₁ * s * s - (2 : K) * c₁ * c₁ * s * s - c₁ * s * s + (2 : K) * c₁ * s)) / ((4 : K) * c₂)), ((((2 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * s * s + (2 : K) * (v₂ : K) * c₁ * c₁ * c₁ * s * s + (2 : K) * (v₂ : K) * c₁ * c₁ * s * s * s + (2 : K) * (v₂ : K) * c₁ * c₁ * s * s + (4 : K) * (v₂ : K) * c₁ * c₁ * s + (2 : K) * c₁ * c₁ * s * s * s + (2 : K) * c₁ * c₁ * s * s + (4 : K) * c₁ * c₁ * s + c₁ * s * s - (2 : K) * c₁ * s)) / ((8 : K) * c₂))]⟩,
       ⟨1, 1, [(((-c₁ * c₁)) / (c₂ * c₂))]⟩,
       ⟨4, 0, [(1 : K)]⟩,
       ⟨3, 0, [(((c₁ * c₁)) / ((3 : K) * c₂ * c₂)), ((((6 : K) * (v₂ : K) * c₁ * c₁ * c₁ + (6 : K) * c₁ * c₁ * c₁ - (3 : K) * c₁ * c₁ * s - (2 : K) * c₁ * c₁)) / ((18 : K) * c₂ * c₂)), ((((18 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (54 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (36 : K) * (v₂ : K) * c₁ * c₁ * c₁ * s - (12 : K) * (v₂ : K) * c₁ * c₁ * c₁ + (36 : K) * c₁ * c₁ * c₁ * c₁ - (36 : K) * c₁ * c₁ * c₁ * s - (12 : K) * c₁ * c₁ * c₁ + (9 : K) * c₁ * c₁ * s * s + (6 : K) * c₁ * c₁ * s + (4 : K) * c₁ * c₁)) / ((108 : K) * c₂ * c₂))]⟩,
       ⟨4, 0, [(((-c₁ * c₁ * c₁)) / ((6 : K) * c₂ * c₂ * c₂)), ((((6 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (6 : K) * c₁ * c₁ * c₁ * c₁ + (3 : K) * c₁ * c₁ * c₁ * s + (5 : K) * c₁ * c₁ * c₁)) / ((36 : K) * c₂ * c₂ * c₂)), (((-(18 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (18 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (36 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s - (30 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (36 : K) * c₁ * c₁ * c₁ * c₁ * s - (30 : K) * c₁ * c₁ * c₁ * c₁ - (9 : K) * c₁ * c₁ * c₁ * s * s - (15 : K) * c₁ * c₁ * c₁ * s - (19 : K) * c₁ * c₁ * c₁)) / ((216 : K) * c₂ * c₂ * c₂)), ((((36 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (162 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s + (90 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (36 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (162 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s + (90 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (162 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s * s + (180 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s + (114 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (162 : K) * c₁ * c₁ * c₁ * c₁ * s * s + (180 : K) * c₁ * c₁ * c₁ * c₁ * s + (114 : K) * c₁ * c₁ * c₁ * c₁ + (27 : K) * c₁ * c₁ * c₁ * s * s * s + (45 : K) * c₁ * c₁ * c₁ * s * s + (57 : K) * c₁ * c₁ * c₁ * s + (65 : K) * c₁ * c₁ * c₁)) / ((1296 : K) * c₂ * c₂ * c₂))]⟩,
       ⟨3, 0, [(((-c₁ * c₁)) / ((6 : K) * c₂ * c₂)), (((-(18 : K) * (v₂ : K) * c₁ * c₁ * c₁ - (18 : K) * c₁ * c₁ * c₁ - (6 : K) * c₁ * c₁ * s + (5 : K) * c₁ * c₁)) / ((36 : K) * c₂ * c₂)), (((-(54 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (162 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (54 : K) * (v₂ : K) * c₁ * c₁ * c₁ * s + (54 : K) * (v₂ : K) * c₁ * c₁ * c₁ - (108 : K) * c₁ * c₁ * c₁ * c₁ + (54 : K) * c₁ * c₁ * c₁ * s + (54 : K) * c₁ * c₁ * c₁ + (18 : K) * c₁ * c₁ * s * s + (12 : K) * c₁ * c₁ * s - (19 : K) * c₁ * c₁)) / ((216 : K) * c₂ * c₂))]⟩,
       ⟨4, 0, [(((c₁ * c₁ * c₁)) / ((6 : K) * c₂ * c₂ * c₂)), (((-(6 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (6 : K) * c₁ * c₁ * c₁ * c₁ - (3 : K) * c₁ * c₁ * c₁ * s - (5 : K) * c₁ * c₁ * c₁)) / ((36 : K) * c₂ * c₂ * c₂)), ((((18 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (18 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (36 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s + (30 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (36 : K) * c₁ * c₁ * c₁ * c₁ * s + (30 : K) * c₁ * c₁ * c₁ * c₁ + (9 : K) * c₁ * c₁ * c₁ * s * s + (15 : K) * c₁ * c₁ * c₁ * s + (19 : K) * c₁ * c₁ * c₁)) / ((216 : K) * c₂ * c₂ * c₂)), (((-(36 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (162 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s - (90 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (36 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (162 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s - (90 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (162 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s * s - (180 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s - (114 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (162 : K) * c₁ * c₁ * c₁ * c₁ * s * s - (180 : K) * c₁ * c₁ * c₁ * c₁ * s - (114 : K) * c₁ * c₁ * c₁ * c₁ - (27 : K) * c₁ * c₁ * c₁ * s * s * s - (45 : K) * c₁ * c₁ * c₁ * s * s - (57 : K) * c₁ * c₁ * c₁ * s - (65 : K) * c₁ * c₁ * c₁)) / ((1296 : K) * c₂ * c₂ * c₂))]⟩,
       ⟨4, 1, [(((-c₁ * c₁ * c₁ * c₁ * s)) / ((6 : K) * c₂ * c₂ * c₂ * c₂)), ((((6 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s + (6 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s + (3 : K) * c₁ * c₁ * c₁ * c₁ * s * s + (5 : K) * c₁ * c₁ * c₁ * c₁ * s)) / ((36 : K) * c₂ * c₂ * c₂ * c₂)), (((-(18 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s - (54 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s - (36 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (30 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s - (36 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s - (36 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (30 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s - (9 : K) * c₁ * c₁ * c₁ * c₁ * s * s * s - (15 : K) * c₁ * c₁ * c₁ * c₁ * s * s - (19 : K) * c₁ * c₁ * c₁ * c₁ * s)) / ((216 : K) * c₂ * c₂ * c₂ * c₂)), ((((36 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s + (216 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s + (162 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s + (90 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s + (396 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s + (486 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s + (270 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s + (162 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s + (180 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s + (114 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s + (216 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s + (324 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s + (180 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s + (162 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s + (180 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s + (114 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s + (27 : K) * c₁ * c₁ * c₁ * c₁ * s * s * s * s + (45 : K) * c₁ * c₁ * c₁ * c₁ * s * s * s + (57 : K) * c₁ * c₁ * c₁ * c₁ * s * s + (65 : K) * c₁ * c₁ * c₁ * c₁ * s)) / ((1296 : K) * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨4, 1, [(((-c₁ * c₁ * c₁ * c₁ * s)) / ((6 : K) * c₂ * c₂ * c₂ * c₂)), ((((3 : K) * c₁ * c₁ * c₁ * c₁ * s * s + (5 : K) * c₁ * c₁ * c₁ * c₁ * s)) / ((36 : K) * c₂ * c₂ * c₂ * c₂)), (((-(9 : K) * c₁ * c₁ * c₁ * c₁ * s * s * s - (15 : K) * c₁ * c₁ * c₁ * c₁ * s * s - (19 : K) * c₁ * c₁ * c₁ * c₁ * s)) / ((216 : K) * c₂ * c₂ * c₂ * c₂)), ((((27 : K) * c₁ * c₁ * c₁ * c₁ * s * s * s * s + (45 : K) * c₁ * c₁ * c₁ * c₁ * s * s * s + (57 : K) * c₁ * c₁ * c₁ * c₁ * s * s + (65 : K) * c₁ * c₁ * c₁ * c₁ * s)) / ((1296 : K) * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨4, 1, [(((-c₁ * c₁ * c₁ * c₁ * s)) / ((12 : K) * c₂ * c₂ * c₂ * c₂)), ((((6 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s + (6 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s + (9 : K) * c₁ * c₁ * c₁ * c₁ * s * s + (8 : K) * c₁ * c₁ * c₁ * c₁ * s)) / ((72 : K) * c₂ * c₂ * c₂ * c₂)), (((-(18 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s - (18 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s - (144 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (48 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s - (144 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (48 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s - (27 : K) * c₁ * c₁ * c₁ * c₁ * s * s * s - (72 : K) * c₁ * c₁ * c₁ * c₁ * s * s - (7 : K) * c₁ * c₁ * c₁ * c₁ * s)) / ((432 : K) * c₂ * c₂ * c₂ * c₂)), ((((36 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s + (1134 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s + (144 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s - (36 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s + (1998 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s + (144 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s + (810 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s + (1152 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s + (42 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s + (864 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s + (810 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s + (1152 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s + (42 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s + (81 : K) * c₁ * c₁ * c₁ * c₁ * s * s * s * s + (216 : K) * c₁ * c₁ * c₁ * c₁ * s * s * s + (279 : K) * c₁ * c₁ * c₁ * c₁ * s * s - (94 : K) * c₁ * c₁ * c₁ * c₁ * s)) / ((2592 : K) * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨3, 1, [(((-c₁ * c₁ * c₁ * s)) / ((3 : K) * c₂ * c₂ * c₂)), (((-(24 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s - (24 : K) * c₁ * c₁ * c₁ * c₁ * s - (3 : K) * c₁ * c₁ * c₁ * s * s + (10 : K) * c₁ * c₁ * c₁ * s)) / ((36 : K) * c₂ * c₂ * c₂)), (((-(72 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s - (252 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s + (90 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s * s + (84 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s - (180 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s + (90 : K) * c₁ * c₁ * c₁ * c₁ * s * s + (84 : K) * c₁ * c₁ * c₁ * c₁ * s + (9 : K) * c₁ * c₁ * c₁ * s * s * s - (3 : K) * c₁ * c₁ * c₁ * s * s - (38 : K) * c₁ * c₁ * c₁ * s)) / ((216 : K) * c₂ * c₂ * c₂))]⟩,
       ⟨3, 1, [(((-c₁ * c₁ * c₁ * s)) / ((3 : K) * c₂ * c₂ * c₂)), (((-(24 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s - (24 : K) * c₁ * c₁ * c₁ * c₁ * s + (3 : K) * c₁ * c₁ * c₁ * s * s + (10 : K) * c₁ * c₁ * c₁ * s)) / ((36 : K) * c₂ * c₂ * c₂)), (((-(72 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s - (252 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s + (54 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s * s + (84 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s - (180 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s + (54 : K) * c₁ * c₁ * c₁ * c₁ * s * s + (84 : K) * c₁ * c₁ * c₁ * c₁ * s - (9 : K) * c₁ * c₁ * c₁ * s * s * s - (33 : K) * c₁ * c₁ * c₁ * s * s - (2 : K) * c₁ * c₁ * c₁ * s)) / ((216 : K) * c₂ * c₂ * c₂))]⟩,
       ⟨4, 0, [(-(1 : K)), (-(v₂ : K) * c₁ - c₁), (((-(v₂ : K) * (v₂ : K) * c₁ * c₁ - (v₂ : K) * c₁ * c₁ + (v₂ : K) * c₁ * s + c₁ * s)) / ((2 : K))), (((-(2 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ + (6 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * s + (2 : K) * (v₂ : K) * c₁ * c₁ * c₁ + (6 : K) * (v₂ : K) * c₁ * c₁ * s - (3 : K) * (v₂ : K) * c₁ * s * s - (3 : K) * c₁ * s * s)) / ((12 : K)))]⟩,
       ⟨4, 0, [(((-(1 : K))) / ((2 : K))), ((((2 : K) * s + (1 : K))) / ((4 : K))), ((((4 : K) * (v₂ : K) * c₁ * c₁ - (8 : K) * (v₂ : K) * c₁ * s + (4 : K) * c₁ * c₁ - (8 : K) * c₁ * s - (2 : K) * s + (3 : K))) / ((8 : K))), ((((16 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * s + (16 : K) * (v₂ : K) * c₁ * c₁ * s - (4 : K) * (v₂ : K) * c₁ * c₁ + (8 : K) * (v₂ : K) * c₁ * s * s + (8 : K) * (v₂ : K) * c₁ * s - (4 : K) * c₁ * c₁ + (8 : K) * c₁ * s * s + (8 : K) * c₁ * s + (2 : K) * s - (3 : K))) / ((16 : K)))]⟩,
       ⟨3, 0, [(((-(2 : K) * c₂)) / (c₁)), (((-(12 : K) * (v₂ : K) * c₁ * c₂ - (12 : K) * c₁ * c₂ - c₂ * s)) / ((2 : K) * c₁)), (((-(14 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₂ - (32 : K) * (v₂ : K) * c₁ * c₁ * c₂ - (2 : K) * (v₂ : K) * c₁ * c₂ - (18 : K) * c₁ * c₁ * c₂ - (2 : K) * c₁ * c₂ - c₂ * s + (2 : K) * c₂)) / ((2 : K) * c₁))]⟩,
       ⟨4, 0, [(-(1 : K)), ((v₂ : K) * c₁ + c₁), (((-(v₂ : K) * (v₂ : K) * c₁ * c₁ - (3 : K) * (v₂ : K) * c₁ * c₁ - (v₂ : K) * c₁ * s - (2 : K) * c₁ * c₁ - c₁ * s)) / ((2 : K))), ((((2 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ + (12 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ + (6 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * s + (22 : K) * (v₂ : K) * c₁ * c₁ * c₁ + (18 : K) * (v₂ : K) * c₁ * c₁ * s + (3 : K) * (v₂ : K) * c₁ * s * s + (12 : K) * c₁ * c₁ * c₁ + (12 : K) * c₁ * c₁ * s + (3 : K) * c₁ * s * s)) / ((12 : K)))]⟩,
       ⟨4, 0, [(-(2 : K)), (-(2 : K) * s - (1 : K)), (-(2 : K) * (v₂ : K) * c₁ * c₁ + (4 : K) * (v₂ : K) * c₁ * s - (2 : K) * c₁ * c₁ + (4 : K) * c₁ * s - (2 : K) * s * s - s - (2 : K)), (-(4 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * s - (8 : K) * (v₂ : K) * c₁ * c₁ * s - (v₂ : K) * c₁ * c₁ + (6 : K) * (v₂ : K) * c₁ * s * s + (2 : K) * (v₂ : K) * c₁ * s - (4 : K) * c₁ * c₁ * s - c₁ * c₁ + (6 : K) * c₁ * s * s + (2 : K) * c₁ * s - (2 : K) * s * s * s - s * s - (4 : K) * s - (1 : K))]⟩,
       ⟨3, 0, [(((-c₁)) / ((2 : K) * c₂)), ((((12 : K) * (v₂ : K) * c₁ * c₁ + (12 : K) * c₁ * c₁ + c₁ * s)) / ((8 : K) * c₂)), (((-(88 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ - (160 : K) * (v₂ : K) * c₁ * c₁ * c₁ - (24 : K) * (v₂ : K) * c₁ * c₁ * s + (8 : K) * (v₂ : K) * c₁ * c₁ - (72 : K) * c₁ * c₁ * c₁ - (24 : K) * c₁ * c₁ * s + (8 : K) * c₁ * c₁ - c₁ * s * s + (4 : K) * c₁ * s - (8 : K) * c₁)) / ((32 : K) * c₂))]⟩,
       ⟨⟨4, 2, [(-(1 : K)), ((v₂ : K) * c₁ + c₁), (((-(v₂ : K) * (v₂ : K) * c₁ * c₁ - (3 : K) * (v₂ : K) * c₁ * c₁ - (v₂ : K) * c₁ * s - (2 : K) * c₁ * c₁ - c₁ * s)) / ((2 : K))), ((((2 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ + (12 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ + (6 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * s + (22 : K) * (v₂ : K) * c₁ * c₁ * c₁ + (18 : K) * (v₂ : K) * c₁ * c₁ * s + (3 : K) * (v₂ : K) * c₁ * s * s + (12 : K) * c₁ * c₁ * c₁ + (12 : K) * c₁ * c₁ * s + (3 : K) * c₁ * s * s)) / ((12 : K)))]⟩, ⟨4, 2, [c₁, (c₁ * s), ((v₂ : K) * c₁ * c₁ * c₁ - (2 : K) * (v₂ : K) * c₁ * c₁ * s + c₁ * c₁ * c₁ - (2 : K) * c₁ * c₁ * s + c₁ * s * s + c₁), ((2 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * s + (4 : K) * (v₂ : K) * c₁ * c₁ * c₁ * s - (3 : K) * (v₂ : K) * c₁ * c₁ * s * s + (2 : K) * c₁ * c₁ * c₁ * s - (3 : K) * c₁ * c₁ * s * s + c₁ * s * s * s + (2 : K) * c₁ * s)]⟩, ⟨4, 1, [(((-s)) / (c₂)), ((((v₂ : K) * c₁ * s + (2 : K) * c₁ * s)) / (c₂)), (((-(v₂ : K) * (v₂ : K) * c₁ * c₁ * s - (5 : K) * (v₂ : K) * c₁ * c₁ * s - (v₂ : K) * c₁ * s * s - (4 : K) * c₁ * c₁ * s - (2 : K) * c₁ * s * s)) / ((2 : K) * c₂)), ((((2 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * s + (18 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * s + (6 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * s * s + (40 : K) * (v₂ : K) * c₁ * c₁ * c₁ * s + (30 : K) * (v₂ : K) * c₁ * c₁ * s * s + (3 : K) * (v₂ : K) * c₁ * s * s * s + (24 : K) * c₁ * c₁ * c₁ * s + (24 : K) * c₁ * c₁ * s * s + (6 : K) * c₁ * s * s * s)) / ((12 : K) * c₂))]⟩, ⟨4, 1, [(((c₁ * s)) / (c₂)), (((c₁ * s * s)) / (c₂)), ((((v₂ : K) * c₁ * c₁ * c₁ * s - (2 : K) * (v₂ : K) * c₁ * c₁ * s * s + c₁ * c₁ * c₁ * s - (2 : K) * c₁ * c₁ * s * s + c₁ * s * s * s + c₁ * s)) / (c₂)), ((((2 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * s * s + (4 : K) * (v₂ : K) * c₁ * c₁ * c₁ * s * s - (3 : K) * (v₂ : K) * c₁ * c₁ * s * s * s + (2 : K) * c₁ * c₁ * c₁ * s * s - (3 : K) * c₁ * c₁ * s * s * s + c₁ * s * s * s * s + (2 : K) * c₁ * s * s)) / (c₂))]⟩⟩,
       ⟨⟨3, 0, [(-(1 : K)), (-(v₂ : K) * c₁ - c₁), (((-(v₂ : K) * (v₂ : K) * c₁ * c₁ - (v₂ : K) * c₁ * c₁ + (v₂ : K) * c₁ * s + c₁ * s)) / ((2 : K)))]⟩, ⟨3, -1, [(((-c₂)) / ((2 : K))), ((((8 : K) * (v₂ : K) * c₁ * c₂ + (4 : K) * c₁ * c₂ - c₂ * s)) / ((8 : K))), (((-(48 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₂ - (40 : K) * (v₂ : K) * c₁ * c₁ * c₂ + (4 : K) * (v₂ : K) * c₁ * c₂ * s + (8 : K) * (v₂ : K) * c₁ * c₂ + (8 : K) * c₁ * c₁ * c₂ + (8 : K) * c₁ * c₂ * s + (8 : K) * c₁ * c₂ + c₂ * s * s + (4 : K) * c₂ * s - (8 : K) * c₂)) / ((32 : K)))]⟩, ⟨3, 1, [(((-c₁)) / (c₂ * c₂)), (((c₁ * s)) / ((2 : K) * c₂ * c₂)), (((-c₁ * s * s)) / ((4 : K) * c₂ * c₂))]⟩, ⟨3, 0, [(((-c₁)) / ((2 : K) * c₂)), ((((12 : K) * (v₂ : K) * c₁ * c₁ + (12 : K) * c₁ * c₁ + c₁ * s)) / ((8 : K) * c₂)), (((-(88 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ - (160 : K) * (v₂ : K) * c₁ * c₁ * c₁ - (24 : K) * (v₂ : K) * c₁ * c₁ * s + (8 : K) * (v₂ : K) * c₁ * c₁ - (72 : K) * c₁ * c₁ * c₁ - (24 : K) * c₁ * c₁ * s + (8 : K) * c₁ * c₁ - c₁ * s * s + (4 : K) * c₁ * s - (8 : K) * c₁)) / ((32 : K) * c₂))]⟩⟩,
       ⟨⟨1, 0, [(((-(1 : K))) / ((2 : K)))]⟩, ⟨1, 0, [((c₁) / ((3 : K)))]⟩, ⟨1, 0, [(((1 : K)) / (c₂))]⟩, ⟨1, 0, [(((-(2 : K) * c₁)) / ((3 : K) * c₂))]⟩⟩⟩ := by
  dsimp (config := { zeta := true, beta := true, iota := true, proj := true }) only [B1StepStgCond]
  try generalize h__d2 : (((2 : K) * c₁ * (s * s) * (v₂ : K)) + ((2 : K) * c₁ * (s * s)) + ((3 : K) * c₁ * s * (v₂ : K)) + ((3 : K) * c₁ * s) + ((18 : K) * c₁ * (v₂ : K)) + ((18 : K) * c₁) + ((3 : K) * (s * s)) - ((24 : K) * s)) = d__2 at *
  try generalize h__d5 : (((9 : K) * c₁ * (v₂ : K)) + ((9 : K) * c₁) - ((10 : K) * (s * s))) = d__5 at *
  try generalize h__d4 : (((3 : K) * c₁ * (v₂ : K)) + ((3 : K) * c₁) - ((2 : K) * (s * s))) = d__4 at *
  try generalize h__d3 : (((2 : K) * s) - (3 : K)) = d__3 at *
  try generalize h__d1 : ((v₂ : K) + (1 : K)) = d__1 at *
  try generalize h__d6 : (s - (3 : K)) = d__6 at *
  refine ⟨⟨by omega, by omega, by omega, by omega, by omega, by omega,
      by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
      by omega, by omega, by omega, by omega⟩,
     ⟨by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero (hs) (hc2))⟩, by b1_jp,
      (by b1_om), by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero ((by norm_num : (-1 : K) ≠ 0)) hc1) (mul_ne_zero (mul_ne_zero ((by norm_num : (2 : K) ≠ 0)) hc2) hc2))⟩, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-1 : K) ≠ 0)) hs) hc1) hc1) (mul_ne_zero ((by norm_num : (6 : K) ≠ 0)) hc2))⟩, by b1_jp,
      (by b1_om), by b1_jp⟩,
     ⟨⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-1 : K) ≠ 0)) hs) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (6 : K) ≠ 0)) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-1 : K) ≠ 0)) hs) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (6 : K) ≠ 0)) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-1 : K) ≠ 0)) hs) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (6 : K) ≠ 0)) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-1 : K) ≠ 0)) hc1) hs) (mul_ne_zero ((by norm_num : (2 : K) ≠ 0)) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-1 : K) ≠ 0)) hc1) hs) (mul_ne_zero ((by norm_num : (2 : K) ≠ 0)) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      by b1_jp,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (hc1) hc1) (mul_ne_zero (mul_ne_zero ((by norm_num : (3 : K) ≠ 0)) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩⟩,
     ⟨by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev⟩,
     ⟨by b1_jp, ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal hs⟩, by b1_jp, by b1_jp,
      by b1_jp, (by b1_om), by b1_jp,
      by b1_jp, by b1_jp, ⟨by b1_om, by b1_om, by b1_om, by b1_zto, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-1 : K) ≠ 0)) hc1) hc1) (mul_ne_zero (mul_ne_zero ((by norm_num : (6 : K) ≠ 0)) hc2) hc2))⟩, by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-1 : K) ≠ 0)) hs) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (12 : K) ≠ 0)) hc2) hc2) hc2) hc2))⟩, by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_zto, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-1 : K) ≠ 0)) hs) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (3 : K) ≠ 0)) hc2) hc2) hc2))⟩, by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-1 : K) ≠ 0)) hs) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (3 : K) ≠ 0)) hc2) hc2) hc2))⟩, by b1_jp⟩,
     ⟨⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hs) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (6 : K) ≠ 0)) hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hs) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (6 : K) ≠ 0)) hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hs) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (6 : K) ≠ 0)) hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (by norm_num : (-1 : K) ≠ 0), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero ((by norm_num : (-1 : K) ≠ 0)) ((by norm_num : (2 : K) ≠ 0))), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero ((by norm_num : (-2 : K) ≠ 0)) hc2) (hc1)), by b1_om, by b1_om, by b1_eq⟩,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp⟩⟩

set_option linter.unusedVariables false in
set_option maxHeartbeats 2400000 in
private theorem c1b_D1_Bm_sub_L1_cond {K : Type u} [Field K] [CharZero K]
    (v₁ v₂ v₃ : ℤ) {c₁ c₂ s : K}
    (hc1 : c₁ ≠ 0) (hc2 : c₂ ≠ 0) (hs : s ≠ 0)
    (hv1 : v₁ = -v₂ - 2)
    (hv2 : v₂ ≤ -2)
    (hv3 : v₃ = -v₂ - 1)
    (hv_nz1 : ((v₂ : K) + (1 : K)) ≠ 0)
    (hs_nz1 : (((2 : K) * c₁ * (s * s) * (v₂ : K)) + ((2 : K) * c₁ * (s * s)) + ((3 : K) * c₁ * s * (v₂ : K)) + ((3 : K) * c₁ * s) + ((18 : K) * c₁ * (v₂ : K)) + ((18 : K) * c₁) + ((3 : K) * (s * s)) - ((24 : K) * s)) ≠ 0)
    (hs_nz2 : (((2 : K) * s) - (3 : K)) ≠ 0)
    (hs_nz3 : (((3 : K) * c₁ * (v₂ : K)) + ((3 : K) * c₁) - ((2 : K) * (s * s))) ≠ 0)
    (hs_nz4 : (((9 : K) * c₁ * (v₂ : K)) + ((9 : K) * c₁) - ((10 : K) * (s * s))) ≠ 0)
    (hs_nz5 : (s - (3 : K)) ≠ 0) :
    B1StepStgCond ⟨.XE (.TL), .XR, .XE (.TL), .XL, .XL, .XE (.TR), .XL, .XE (.TL), .XL, .XE (.TL), .XL, .XR, .XR, .XE (.TL), .XE (.TE 1), .XE (.TL)⟩ (-v₂ - 2) (v₂) (-v₂ - 1) (c₁) c₂
      ⟨(-2 * v₁ + v₃ - 2), (-v₁ + v₃ - 1), (-v₁ - v₂ + v₃ - 1), (-v₂ + v₃ - 1)⟩ ⟨(-v₁ - 1), 0, (-v₂), (v₁ - v₂)⟩ ⟨(-v₁ - 1), 0, (-v₂), (v₁ - v₂)⟩
      ⟨⟨4, 2, [(-(1 : K)), ((v₂ : K) * c₁ + c₁), (((-(v₂ : K) * (v₂ : K) * c₁ * c₁ - (3 : K) * (v₂ : K) * c₁ * c₁ - (v₂ : K) * c₁ * s - (2 : K) * c₁ * c₁ - c₁ * s)) / ((2 : K))), ((((2 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ + (12 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ + (6 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * s + (22 : K) * (v₂ : K) * c₁ * c₁ * c₁ + (18 : K) * (v₂ : K) * c₁ * c₁ * s + (3 : K) * (v₂ : K) * c₁ * s * s + (12 : K) * c₁ * c₁ * c₁ + (12 : K) * c₁ * c₁ * s + (3 : K) * c₁ * s * s)) / ((12 : K)))]⟩, ⟨4, 2, [c₁, (c₁ * s), ((v₂ : K) * c₁ * c₁ * c₁ - (2 : K) * (v₂ : K) * c₁ * c₁ * s + c₁ * c₁ * c₁ - (2 : K) * c₁ * c₁ * s + c₁ * s * s + c₁), ((2 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * s + (4 : K) * (v₂ : K) * c₁ * c₁ * c₁ * s - (3 : K) * (v₂ : K) * c₁ * c₁ * s * s + (2 : K) * c₁ * c₁ * c₁ * s - (3 : K) * c₁ * c₁ * s * s + c₁ * s * s * s + (2 : K) * c₁ * s)]⟩, ⟨4, 1, [(((-s)) / (c₂)), ((((v₂ : K) * c₁ * s + (2 : K) * c₁ * s)) / (c₂)), (((-(v₂ : K) * (v₂ : K) * c₁ * c₁ * s - (5 : K) * (v₂ : K) * c₁ * c₁ * s - (v₂ : K) * c₁ * s * s - (4 : K) * c₁ * c₁ * s - (2 : K) * c₁ * s * s)) / ((2 : K) * c₂)), ((((2 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * s + (18 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * s + (6 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * s * s + (40 : K) * (v₂ : K) * c₁ * c₁ * c₁ * s + (30 : K) * (v₂ : K) * c₁ * c₁ * s * s + (3 : K) * (v₂ : K) * c₁ * s * s * s + (24 : K) * c₁ * c₁ * c₁ * s + (24 : K) * c₁ * c₁ * s * s + (6 : K) * c₁ * s * s * s)) / ((12 : K) * c₂))]⟩, ⟨4, 1, [(((c₁ * s)) / (c₂)), (((c₁ * s * s)) / (c₂)), ((((v₂ : K) * c₁ * c₁ * c₁ * s - (2 : K) * (v₂ : K) * c₁ * c₁ * s * s + c₁ * c₁ * c₁ * s - (2 : K) * c₁ * c₁ * s * s + c₁ * s * s * s + c₁ * s)) / (c₂)), ((((2 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * s * s + (4 : K) * (v₂ : K) * c₁ * c₁ * c₁ * s * s - (3 : K) * (v₂ : K) * c₁ * c₁ * s * s * s + (2 : K) * c₁ * c₁ * c₁ * s * s - (3 : K) * c₁ * c₁ * s * s * s + c₁ * s * s * s * s + (2 : K) * c₁ * s * s)) / (c₂))]⟩⟩
      ⟨⟨5, 1, [(1 : K)]⟩, ⟨4, 1, [(((-c₁)) / ((4 : K))), ((c₁) / ((16 : K))), (((-c₁)) / ((64 : K))), ((c₁) / ((256 : K)))]⟩, ⟨5, 0, [(((3 : K)) / (c₂))]⟩, ⟨4, 0, [(((-(3 : K) * c₁)) / ((4 : K) * c₂)), ((((3 : K) * c₁)) / ((16 : K) * c₂)), (((-(3 : K) * c₁)) / ((64 : K) * c₂)), ((((3 : K) * c₁)) / ((256 : K) * c₂))]⟩⟩
      ⟨⟨5, 1, [(3 : K)]⟩, ⟨4, 1, [(((-(3 : K) * c₁)) / ((2 : K))), ((((9 : K) * c₁)) / ((4 : K))), (((-(27 : K) * c₁)) / ((8 : K))), ((((81 : K) * c₁)) / ((16 : K)))]⟩, ⟨5, 0, [(((1 : K)) / (c₂))]⟩, ⟨4, 0, [(((-c₁)) / ((2 : K) * c₂)), ((((3 : K) * c₁)) / ((4 : K) * c₂)), (((-(9 : K) * c₁)) / ((8 : K) * c₂)), ((((27 : K) * c₁)) / ((16 : K) * c₂))]⟩⟩
      ⟨(-3 * v₁ + 2 * v₃ - 3), (-2 * v₁ + 2 * v₃ - 2), (-2 * v₁ - v₂ + 2 * v₃ - 2), (-v₁ - v₂ + 2 * v₃ - 2)⟩ ⟨(-v₃), (v₁ + v₂ - v₃ + 2), (-v₁ - 2 * v₂ + v₃ - 2), (-v₂ + v₃ - 1)⟩ ⟨(-v₃), (2 * v₁ - 2 * v₃ + 2), (-v₂), (2 * v₁ - v₂ - v₃ + 1)⟩
      ⟨⟨4, 3, [(((-c₁ * s)) / (c₂)), ((((v₂ : K) * c₁ * c₁ * s + c₁ * c₁ * s - c₁ * s * s)) / (c₂)), (((-(v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * s - (5 : K) * (v₂ : K) * c₁ * c₁ * c₁ * s + (5 : K) * (v₂ : K) * c₁ * c₁ * s * s - (4 : K) * c₁ * c₁ * c₁ * s + (5 : K) * c₁ * c₁ * s * s - (2 : K) * c₁ * s * s * s - (2 : K) * c₁ * s)) / ((2 : K) * c₂)), ((((2 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s + (24 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s - (48 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * s * s + (46 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s - (96 : K) * (v₂ : K) * c₁ * c₁ * c₁ * s * s + (45 : K) * (v₂ : K) * c₁ * c₁ * s * s * s + (12 : K) * (v₂ : K) * c₁ * c₁ * s + (24 : K) * c₁ * c₁ * c₁ * c₁ * s - (48 : K) * c₁ * c₁ * c₁ * s * s + (45 : K) * c₁ * c₁ * s * s * s + (12 : K) * c₁ * c₁ * s - (12 : K) * c₁ * s * s * s * s - (24 : K) * c₁ * s * s)) / ((12 : K) * c₂))]⟩,
       ⟨4, 1, [(((-(3 : K) * c₁)) / ((4 : K) * c₂)), ((((3 : K) * c₁)) / ((16 : K) * c₂)), (((-(3 : K) * c₁)) / ((64 : K) * c₂)), ((((3 : K) * c₁)) / ((256 : K) * c₂))]⟩,
       ⟨4, 1, [(((-(3 : K) * c₁)) / ((2 : K) * c₂)), ((((9 : K) * c₁)) / ((4 : K) * c₂)), (((-(27 : K) * c₁)) / ((8 : K) * c₂)), ((((81 : K) * c₁)) / ((16 : K) * c₂))]⟩,
       ⟨4, 3, [(-(1 : K)), ((v₂ : K) * c₁ + c₁), (((-(v₂ : K) * (v₂ : K) * c₁ * c₁ - (3 : K) * (v₂ : K) * c₁ * c₁ - (v₂ : K) * c₁ * s - (2 : K) * c₁ * c₁ - c₁ * s)) / ((2 : K))), ((((2 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ + (12 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ + (6 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * s + (22 : K) * (v₂ : K) * c₁ * c₁ * c₁ + (18 : K) * (v₂ : K) * c₁ * c₁ * s + (3 : K) * (v₂ : K) * c₁ * s * s + (12 : K) * c₁ * c₁ * c₁ + (12 : K) * c₁ * c₁ * s + (3 : K) * c₁ * s * s)) / ((12 : K)))]⟩,
       ⟨4, 2, [(((-(3 : K) * s)) / (c₂)), ((((6 : K) * (v₂ : K) * c₁ * s + (12 : K) * c₁ * s + (9 : K) * c₁)) / ((2 : K) * c₂)), (((-(6 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * s - (30 : K) * (v₂ : K) * c₁ * c₁ * s - (18 : K) * (v₂ : K) * c₁ * c₁ - (6 : K) * (v₂ : K) * c₁ * s * s - (24 : K) * c₁ * c₁ * s - (18 : K) * c₁ * c₁ - (12 : K) * c₁ * s * s - (27 : K) * c₁)) / ((4 : K) * c₂)), ((((4 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * s + (36 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * s + (18 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ + (12 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * s * s + (80 : K) * (v₂ : K) * c₁ * c₁ * c₁ * s + (54 : K) * (v₂ : K) * c₁ * c₁ * c₁ + (60 : K) * (v₂ : K) * c₁ * c₁ * s * s + (18 : K) * (v₂ : K) * c₁ * c₁ * s + (54 : K) * (v₂ : K) * c₁ * c₁ + (6 : K) * (v₂ : K) * c₁ * s * s * s + (48 : K) * c₁ * c₁ * c₁ * s + (36 : K) * c₁ * c₁ * c₁ + (48 : K) * c₁ * c₁ * s * s + (18 : K) * c₁ * c₁ * s + (54 : K) * c₁ * c₁ + (12 : K) * c₁ * s * s * s + (81 : K) * c₁)) / ((8 : K) * c₂))]⟩,
       ⟨4, 2, [((((3 : K) * c₁)) / ((2 : K) * c₂ * c₂)), (((-(6 : K) * (v₂ : K) * c₁ * c₁ - (6 : K) * c₁ * c₁ - (9 : K) * c₁)) / ((4 : K) * c₂ * c₂)), ((((6 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ + (18 : K) * (v₂ : K) * c₁ * c₁ * c₁ + (6 : K) * (v₂ : K) * c₁ * c₁ * s + (18 : K) * (v₂ : K) * c₁ * c₁ + (12 : K) * c₁ * c₁ * c₁ + (6 : K) * c₁ * c₁ * s + (18 : K) * c₁ * c₁ + (27 : K) * c₁)) / ((8 : K) * c₂ * c₂)), (((-(4 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (24 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (12 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * s - (18 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ - (44 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (36 : K) * (v₂ : K) * c₁ * c₁ * c₁ * s - (54 : K) * (v₂ : K) * c₁ * c₁ * c₁ - (6 : K) * (v₂ : K) * c₁ * c₁ * s * s - (18 : K) * (v₂ : K) * c₁ * c₁ * s - (54 : K) * (v₂ : K) * c₁ * c₁ - (24 : K) * c₁ * c₁ * c₁ * c₁ - (24 : K) * c₁ * c₁ * c₁ * s - (36 : K) * c₁ * c₁ * c₁ - (6 : K) * c₁ * c₁ * s * s - (18 : K) * c₁ * c₁ * s - (54 : K) * c₁ * c₁ - (81 : K) * c₁)) / ((16 : K) * c₂ * c₂))]⟩,
       ⟨4, 1, [(((c₁ * s)) / (c₂ * c₂)), (((-(3 : K) * c₁ * c₁ + (2 : K) * c₁ * s * s)) / ((2 : K) * c₂ * c₂)), ((((4 : K) * (v₂ : K) * c₁ * c₁ * c₁ * s - (8 : K) * (v₂ : K) * c₁ * c₁ * s * s + (4 : K) * c₁ * c₁ * c₁ * s - (8 : K) * c₁ * c₁ * s * s - (6 : K) * c₁ * c₁ * s + (9 : K) * c₁ * c₁ + (4 : K) * c₁ * s * s * s + (4 : K) * c₁ * s)) / ((4 : K) * c₂ * c₂)), ((((16 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * s * s - (12 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (32 : K) * (v₂ : K) * c₁ * c₁ * c₁ * s * s + (24 : K) * (v₂ : K) * c₁ * c₁ * c₁ * s - (24 : K) * (v₂ : K) * c₁ * c₁ * s * s * s - (12 : K) * c₁ * c₁ * c₁ * c₁ + (16 : K) * c₁ * c₁ * c₁ * s * s + (24 : K) * c₁ * c₁ * c₁ * s - (24 : K) * c₁ * c₁ * s * s * s - (12 : K) * c₁ * c₁ * s * s + (18 : K) * c₁ * c₁ * s - (39 : K) * c₁ * c₁ + (8 : K) * c₁ * s * s * s * s + (16 : K) * c₁ * s * s)) / ((8 : K) * c₂ * c₂))]⟩,
       ⟨4, 0, [((((3 : K) * c₁ * c₁)) / ((8 : K) * c₂ * c₂)), (((-(21 : K) * c₁ * c₁)) / ((32 : K) * c₂ * c₂)), ((((129 : K) * c₁ * c₁)) / ((128 : K) * c₂ * c₂)), (((-(777 : K) * c₁ * c₁)) / ((512 : K) * c₂ * c₂))]⟩,
       ⟨4, 5, [(((-(3 : K) * c₁ * s)) / (c₂)), ((((3 : K) * (v₂ : K) * c₁ * c₁ * s + (3 : K) * c₁ * c₁ * s - (3 : K) * c₁ * s * s)) / (c₂)), (((-(3 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * s - (15 : K) * (v₂ : K) * c₁ * c₁ * c₁ * s + (15 : K) * (v₂ : K) * c₁ * c₁ * s * s - (12 : K) * c₁ * c₁ * c₁ * s + (15 : K) * c₁ * c₁ * s * s - (6 : K) * c₁ * s * s * s - (6 : K) * c₁ * s)) / ((2 : K) * c₂)), ((((2 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s + (24 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s - (48 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * s * s + (46 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s - (96 : K) * (v₂ : K) * c₁ * c₁ * c₁ * s * s + (45 : K) * (v₂ : K) * c₁ * c₁ * s * s * s + (12 : K) * (v₂ : K) * c₁ * c₁ * s + (24 : K) * c₁ * c₁ * c₁ * c₁ * s - (48 : K) * c₁ * c₁ * c₁ * s * s + (45 : K) * c₁ * c₁ * s * s * s + (12 : K) * c₁ * c₁ * s - (12 : K) * c₁ * s * s * s * s - (24 : K) * c₁ * s * s)) / ((4 : K) * c₂))]⟩,
       ⟨4, 2, [((((9 : K) * c₁ * c₁ * c₁ * s)) / ((8 : K) * c₂ * c₂ * c₂)), ((((36 : K) * c₁ * c₁ * c₁ * s * s - (63 : K) * c₁ * c₁ * c₁ * s)) / ((32 : K) * c₂ * c₂ * c₂)), ((((144 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s - (288 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s * s + (144 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s - (288 : K) * c₁ * c₁ * c₁ * c₁ * s * s + (144 : K) * c₁ * c₁ * c₁ * s * s * s - (252 : K) * c₁ * c₁ * c₁ * s * s + (531 : K) * c₁ * c₁ * c₁ * s)) / ((128 : K) * c₂ * c₂ * c₂)), ((((1152 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s + (2304 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (1008 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s - (1728 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s * s * s + (2016 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s * s + (1152 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (1008 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s - (1728 : K) * c₁ * c₁ * c₁ * c₁ * s * s * s + (2016 : K) * c₁ * c₁ * c₁ * c₁ * s * s + (576 : K) * c₁ * c₁ * c₁ * s * s * s * s - (1008 : K) * c₁ * c₁ * c₁ * s * s * s + (2700 : K) * c₁ * c₁ * c₁ * s * s - (3339 : K) * c₁ * c₁ * c₁ * s)) / ((512 : K) * c₂ * c₂ * c₂))]⟩,
       ⟨4, 3, [((((3 : K) * c₁ * c₁ * c₁)) / ((8 : K) * c₂ * c₂)), ((((12 : K) * c₁ * c₁ * c₁ * s - (21 : K) * c₁ * c₁ * c₁)) / ((32 : K) * c₂ * c₂)), ((((48 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (96 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s + (48 : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (96 : K) * c₁ * c₁ * c₁ * c₁ * s + (48 : K) * c₁ * c₁ * c₁ * s * s - (84 : K) * c₁ * c₁ * c₁ * s + (177 : K) * c₁ * c₁ * c₁)) / ((128 : K) * c₂ * c₂)), ((((384 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s + (768 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s - (336 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (576 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s * s + (672 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s + (384 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s - (336 : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (576 : K) * c₁ * c₁ * c₁ * c₁ * s * s + (672 : K) * c₁ * c₁ * c₁ * c₁ * s + (192 : K) * c₁ * c₁ * c₁ * s * s * s - (336 : K) * c₁ * c₁ * c₁ * s * s + (900 : K) * c₁ * c₁ * c₁ * s - (1113 : K) * c₁ * c₁ * c₁)) / ((512 : K) * c₂ * c₂))]⟩,
       ⟨4, 4, [(((-(9 : K) * c₁ * c₁)) / ((8 : K) * c₂)), ((((36 : K) * (v₂ : K) * c₁ * c₁ * c₁ + (36 : K) * c₁ * c₁ * c₁ + (63 : K) * c₁ * c₁)) / ((32 : K) * c₂)), (((-(72 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (216 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (72 : K) * (v₂ : K) * c₁ * c₁ * c₁ * s - (252 : K) * (v₂ : K) * c₁ * c₁ * c₁ - (144 : K) * c₁ * c₁ * c₁ * c₁ - (72 : K) * c₁ * c₁ * c₁ * s - (252 : K) * c₁ * c₁ * c₁ - (387 : K) * c₁ * c₁)) / ((128 : K) * c₂)), ((((96 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (576 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (288 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s + (504 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (1056 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (864 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s + (1512 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (144 : K) * (v₂ : K) * c₁ * c₁ * c₁ * s * s + (504 : K) * (v₂ : K) * c₁ * c₁ * c₁ * s + (1548 : K) * (v₂ : K) * c₁ * c₁ * c₁ + (576 : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (576 : K) * c₁ * c₁ * c₁ * c₁ * s + (1008 : K) * c₁ * c₁ * c₁ * c₁ + (144 : K) * c₁ * c₁ * c₁ * s * s + (504 : K) * c₁ * c₁ * c₁ * s + (1548 : K) * c₁ * c₁ * c₁ + (2331 : K) * c₁ * c₁)) / ((512 : K) * c₂))]⟩,
       ⟨4, 3, [((((3 : K) * c₁ * c₁ * s)) / ((4 : K) * c₂)), ((((18 : K) * c₁ * c₁ * c₁ + (12 : K) * c₁ * c₁ * s * s - (3 : K) * c₁ * c₁ * s)) / ((16 : K) * c₂)), ((((48 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s - (96 : K) * (v₂ : K) * c₁ * c₁ * c₁ * s * s + (48 : K) * c₁ * c₁ * c₁ * c₁ * s - (96 : K) * c₁ * c₁ * c₁ * s * s + (72 : K) * c₁ * c₁ * c₁ * s - (126 : K) * c₁ * c₁ * c₁ + (48 : K) * c₁ * c₁ * s * s * s - (12 : K) * c₁ * c₁ * s * s + (51 : K) * c₁ * c₁ * s)) / ((64 : K) * c₂)), ((((384 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s * s + (288 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (768 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s * s - (624 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s - (576 : K) * (v₂ : K) * c₁ * c₁ * c₁ * s * s * s + (96 : K) * (v₂ : K) * c₁ * c₁ * c₁ * s * s + (288 : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (384 : K) * c₁ * c₁ * c₁ * c₁ * s * s - (624 : K) * c₁ * c₁ * c₁ * c₁ * s - (576 : K) * c₁ * c₁ * c₁ * s * s * s + (384 : K) * c₁ * c₁ * c₁ * s * s - (504 : K) * c₁ * c₁ * c₁ * s + (1062 : K) * c₁ * c₁ * c₁ + (192 : K) * c₁ * c₁ * s * s * s * s - (48 : K) * c₁ * c₁ * s * s * s + (396 : K) * c₁ * c₁ * s * s - (51 : K) * c₁ * c₁ * s)) / ((256 : K) * c₂))]⟩,
       ⟨4, 5, [(((-(9 : K) * c₁ * c₁ * c₁ * s)) / ((8 : K) * c₂ * c₂ * c₂)), ((((36 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s + (36 : K) * c₁ * c₁ * c₁ * c₁ * s - (36 : K) * c₁ * c₁ * c₁ * s * s + (63 : K) * c₁ * c₁ * c₁ * s)) / ((32 : K) * c₂ * c₂ * c₂)), (((-(72 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s - (360 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s + (360 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s * s - (252 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s - (288 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s + (360 : K) * c₁ * c₁ * c₁ * c₁ * s * s - (252 : K) * c₁ * c₁ * c₁ * c₁ * s - (144 : K) * c₁ * c₁ * c₁ * s * s * s + (252 : K) * c₁ * c₁ * c₁ * s * s - (531 : K) * c₁ * c₁ * c₁ * s)) / ((128 : K) * c₂ * c₂ * c₂)), ((((96 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s + (1152 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s - (2304 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s + (504 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s + (2208 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s - (4608 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s + (2520 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s + (2160 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s * s * s - (2520 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s * s + (2124 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s + (1152 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s - (2304 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s + (2016 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s + (2160 : K) * c₁ * c₁ * c₁ * c₁ * s * s * s - (2520 : K) * c₁ * c₁ * c₁ * c₁ * s * s + (2124 : K) * c₁ * c₁ * c₁ * c₁ * s - (576 : K) * c₁ * c₁ * c₁ * s * s * s * s + (1008 : K) * c₁ * c₁ * c₁ * s * s * s - (2700 : K) * c₁ * c₁ * c₁ * s * s + (3339 : K) * c₁ * c₁ * c₁ * s)) / ((512 : K) * c₂ * c₂ * c₂))]⟩,
       ⟨4, 3, [c₁, (c₁ * s), ((v₂ : K) * c₁ * c₁ * c₁ - (2 : K) * (v₂ : K) * c₁ * c₁ * s + c₁ * c₁ * c₁ - (2 : K) * c₁ * c₁ * s + c₁ * s * s + c₁), ((2 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * s + (4 : K) * (v₂ : K) * c₁ * c₁ * c₁ * s - (3 : K) * (v₂ : K) * c₁ * c₁ * s * s + (2 : K) * c₁ * c₁ * c₁ * s - (3 : K) * c₁ * c₁ * s * s + c₁ * s * s * s + (2 : K) * c₁ * s)]⟩,
       ⟨4, 2, [((((3 : K) * c₁ * s)) / (c₂)), ((((3 : K) * c₁ * s * s)) / (c₂)), ((((3 : K) * (v₂ : K) * c₁ * c₁ * c₁ * s - (6 : K) * (v₂ : K) * c₁ * c₁ * s * s + (3 : K) * c₁ * c₁ * c₁ * s - (6 : K) * c₁ * c₁ * s * s + (3 : K) * c₁ * s * s * s + (3 : K) * c₁ * s)) / (c₂)), ((((6 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * s * s + (12 : K) * (v₂ : K) * c₁ * c₁ * c₁ * s * s - (9 : K) * (v₂ : K) * c₁ * c₁ * s * s * s + (6 : K) * c₁ * c₁ * c₁ * s * s - (9 : K) * c₁ * c₁ * s * s * s + (3 : K) * c₁ * s * s * s * s + (6 : K) * c₁ * s * s)) / (c₂))]⟩,
       ⟨4, -2, [((((2 : K) * c₂ * c₂)) / ((3 : K) * c₁)), ((((2 : K) * (v₂ : K) * c₁ * c₂ * c₂ * s + (2 : K) * c₁ * c₂ * c₂ * s + (3 : K) * c₁ * c₂ * c₂ + (3 : K) * c₂ * c₂ * s)) / ((3 : K) * c₁ * s)), ((((v₂ : K) * (v₂ : K) * c₁ * c₂ * c₂ * s + (v₂ : K) * c₁ * c₂ * c₂ * s + (3 : K) * (v₂ : K) * c₁ * c₂ * c₂ - (v₂ : K) * c₂ * c₂ * s * s + (3 : K) * (v₂ : K) * c₂ * c₂ * s + (3 : K) * c₁ * c₂ * c₂ - c₂ * c₂ * s * s + (3 : K) * c₂ * c₂ * s)) / ((3 : K) * s)), ((((2 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₂ * c₂ * s + (9 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₂ * c₂ - (6 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₂ * c₂ * s * s + (9 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₂ * c₂ * s - (2 : K) * (v₂ : K) * c₁ * c₁ * c₂ * c₂ * s + (9 : K) * (v₂ : K) * c₁ * c₁ * c₂ * c₂ - (6 : K) * (v₂ : K) * c₁ * c₂ * c₂ * s * s + (3 : K) * (v₂ : K) * c₂ * c₂ * s * s * s - (9 : K) * (v₂ : K) * c₂ * c₂ * s * s - (9 : K) * c₁ * c₂ * c₂ * s + (3 : K) * c₂ * c₂ * s * s * s - (9 : K) * c₂ * c₂ * s * s)) / ((18 : K) * s))]⟩,
       ⟨4, -1, [((((3 : K) * c₁)) / ((8 : K) * s)), (((-(12 : K) * c₁ * s - (21 : K) * c₁)) / ((32 : K) * s)), (((-(48 : K) * (v₂ : K) * c₁ * c₁ * c₁ + (96 : K) * (v₂ : K) * c₁ * c₁ * s - (48 : K) * c₁ * c₁ * c₁ + (96 : K) * c₁ * c₁ * s + (84 : K) * c₁ * s + (81 : K) * c₁)) / ((128 : K) * s)), (((-(384 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * s - (384 : K) * (v₂ : K) * c₁ * c₁ * c₁ * s + (336 : K) * (v₂ : K) * c₁ * c₁ * c₁ - (192 : K) * (v₂ : K) * c₁ * c₁ * s * s - (672 : K) * (v₂ : K) * c₁ * c₁ * s + (336 : K) * c₁ * c₁ * c₁ - (192 : K) * c₁ * c₁ * s * s - (672 : K) * c₁ * c₁ * s - (516 : K) * c₁ * s - (441 : K) * c₁)) / ((512 : K) * s))]⟩,
       ⟨4, 0, [(1 : K), (((-(2 : K) * c₁ * s - (3 : K) * c₁)) / ((2 : K) * s)), ((((2 : K) * c₁ * s * s + (9 : K) * c₁)) / ((4 : K) * s)), (((-(2 : K) * c₁ * s * s * s - (27 : K) * c₁)) / ((8 : K) * s))]⟩,
       ⟨4, 0, [(1 : K), ((((3 : K) * c₁)) / ((2 : K) * s)), (((-(9 : K) * c₁)) / ((4 : K) * s)), ((((27 : K) * c₁)) / ((8 : K) * s))]⟩,
       ⟨4, 0, [(1 : K), (((-(3 : K) * c₁)) / ((2 : K) * s)), ((((9 : K) * c₁)) / ((4 : K) * s)), (((-(27 : K) * c₁)) / ((8 : K) * s))]⟩,
       ⟨4, 0, [c₁, ((((2 : K) * (v₂ : K) * c₁ * c₁ * s + (3 : K) * (v₂ : K) * c₁ * c₁ + (4 : K) * c₁ * c₁ * s + (6 : K) * c₁ * c₁)) / ((2 : K) * s)), ((((4 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * s * s + (12 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * s + (9 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ + (20 : K) * (v₂ : K) * c₁ * c₁ * c₁ * s * s + (60 : K) * (v₂ : K) * c₁ * c₁ * c₁ * s + (45 : K) * (v₂ : K) * c₁ * c₁ * c₁ - (4 : K) * (v₂ : K) * c₁ * c₁ * s * s * s - (18 : K) * (v₂ : K) * c₁ * c₁ * s + (24 : K) * c₁ * c₁ * c₁ * s * s + (72 : K) * c₁ * c₁ * c₁ * s + (54 : K) * c₁ * c₁ * c₁ - (8 : K) * c₁ * c₁ * s * s * s - (36 : K) * c₁ * c₁ * s)) / ((8 : K) * s * s)), ((((8 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s * s * s + (36 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s * s + (54 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s + (27 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (72 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s * s * s + (324 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s * s + (486 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s + (243 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (24 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * s * s * s * s - (36 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * s * s * s - (108 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * s * s - (162 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * s + (208 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s * s * s + (936 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s * s + (1404 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s + (702 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (120 : K) * (v₂ : K) * c₁ * c₁ * c₁ * s * s * s * s - (180 : K) * (v₂ : K) * c₁ * c₁ * c₁ * s * s * s - (540 : K) * (v₂ : K) * c₁ * c₁ * c₁ * s * s - (810 : K) * (v₂ : K) * c₁ * c₁ * c₁ * s + (12 : K) * (v₂ : K) * c₁ * c₁ * s * s * s * s * s + (162 : K) * (v₂ : K) * c₁ * c₁ * s * s + (192 : K) * c₁ * c₁ * c₁ * c₁ * s * s * s + (864 : K) * c₁ * c₁ * c₁ * c₁ * s * s + (1296 : K) * c₁ * c₁ * c₁ * c₁ * s + (648 : K) * c₁ * c₁ * c₁ * c₁ - (144 : K) * c₁ * c₁ * c₁ * s * s * s * s - (216 : K) * c₁ * c₁ * c₁ * s * s * s - (648 : K) * c₁ * c₁ * c₁ * s * s - (972 : K) * c₁ * c₁ * c₁ * s + (24 : K) * c₁ * c₁ * s * s * s * s * s + (324 : K) * c₁ * c₁ * s * s)) / ((48 : K) * s * s * s))]⟩,
       ⟨2, 0, [c₂, (((-(2 : K) * (v₂ : K) * c₁ * c₂ * s - (3 : K) * (v₂ : K) * c₁ * c₂)) / ((2 : K) * s))]⟩,
       ⟨1, 0, [(1 : K)]⟩,
       ⟨1, 0, [c₁]⟩,
       ⟨1, 0, [c₂]⟩,
       ⟨4, 0, [(1 : K), (((-(3 : K) * (v₂ : K) * c₁ - (3 : K) * c₁)) / ((2 : K) * s)), ((((9 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ + (27 : K) * (v₂ : K) * c₁ * c₁ + (18 : K) * (v₂ : K) * c₁ * s + (18 : K) * c₁ * c₁ + (18 : K) * c₁ * s)) / ((8 : K) * s * s)), (((-(9 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ - (54 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ - (54 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * s - (99 : K) * (v₂ : K) * c₁ * c₁ * c₁ - (162 : K) * (v₂ : K) * c₁ * c₁ * s - (54 : K) * (v₂ : K) * c₁ * s * s - (54 : K) * c₁ * c₁ * c₁ - (108 : K) * c₁ * c₁ * s - (54 : K) * c₁ * s * s)) / ((16 : K) * s * s * s))]⟩,
       ⟨3, 0, [c₁, ((((3 : K) * (v₂ : K) * c₁ * c₁ + (6 : K) * c₁ * c₁)) / ((2 : K) * s)), ((((9 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ + (45 : K) * (v₂ : K) * c₁ * c₁ * c₁ - (18 : K) * (v₂ : K) * c₁ * c₁ * s + (54 : K) * c₁ * c₁ * c₁ - (36 : K) * c₁ * c₁ * s)) / ((8 : K) * s * s))]⟩,
       ⟨3, 0, [c₂, (((-(3 : K) * (v₂ : K) * c₁ * c₂)) / ((2 : K) * s)), ((((9 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₂ - (9 : K) * (v₂ : K) * c₁ * c₁ * c₂ + (18 : K) * (v₂ : K) * c₁ * c₂ * s)) / ((8 : K) * s * s))]⟩,
       ⟨4, 0, [(1 : K), ((((3 : K) * (v₂ : K) * c₁ + (3 : K) * c₁)) / ((2 : K) * s)), ((((9 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ + (27 : K) * (v₂ : K) * c₁ * c₁ - (18 : K) * (v₂ : K) * c₁ * s + (18 : K) * c₁ * c₁ - (18 : K) * c₁ * s)) / ((8 : K) * s * s)), ((((9 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ + (54 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ - (54 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * s + (99 : K) * (v₂ : K) * c₁ * c₁ * c₁ - (162 : K) * (v₂ : K) * c₁ * c₁ * s + (54 : K) * (v₂ : K) * c₁ * s * s + (54 : K) * c₁ * c₁ * c₁ - (108 : K) * c₁ * c₁ * s + (54 : K) * c₁ * s * s)) / ((16 : K) * s * s * s))]⟩,
       ⟨4, 2, [(((-(3 : K) * c₁ * s)) / (c₂)), (((-(9 : K) * (v₂ : K) * c₁ * c₁ - (9 : K) * c₁ * c₁)) / ((2 : K) * c₂)), (((-(27 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ - (24 : K) * (v₂ : K) * c₁ * c₁ * c₁ * s * s - (36 : K) * (v₂ : K) * c₁ * c₁ * c₁ * s - (81 : K) * (v₂ : K) * c₁ * c₁ * c₁ + (54 : K) * (v₂ : K) * c₁ * c₁ * s - (24 : K) * c₁ * c₁ * c₁ * s * s - (36 : K) * c₁ * c₁ * c₁ * s - (54 : K) * c₁ * c₁ * c₁ + (54 : K) * c₁ * c₁ * s)) / ((8 : K) * c₂ * s)), (((-(27 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (72 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s * s - (108 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s - (162 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (162 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * s - (216 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s * s - (324 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s - (297 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (48 : K) * (v₂ : K) * c₁ * c₁ * c₁ * s * s * s * s + (36 : K) * (v₂ : K) * c₁ * c₁ * c₁ * s * s * s + (108 : K) * (v₂ : K) * c₁ * c₁ * c₁ * s * s + (486 : K) * (v₂ : K) * c₁ * c₁ * c₁ * s - (162 : K) * (v₂ : K) * c₁ * c₁ * s * s - (144 : K) * c₁ * c₁ * c₁ * c₁ * s * s - (216 : K) * c₁ * c₁ * c₁ * c₁ * s - (162 : K) * c₁ * c₁ * c₁ * c₁ + (48 : K) * c₁ * c₁ * c₁ * s * s * s * s + (36 : K) * c₁ * c₁ * c₁ * s * s * s + (108 : K) * c₁ * c₁ * c₁ * s * s + (324 : K) * c₁ * c₁ * c₁ * s - (162 : K) * c₁ * c₁ * s * s)) / ((16 : K) * c₂ * s * s))]⟩,
       ⟨2, 2, [(-(3 : K) * s), ((((12 : K) * (v₂ : K) * c₁ * s + (9 : K) * (v₂ : K) * c₁ + (12 : K) * c₁ * s + (9 : K) * c₁ - (2 : K))) / ((2 : K)))]⟩,
       ⟨2, 4, [((((9 : K) * c₁ * s * s)) / (c₂)), (((-(36 : K) * (v₂ : K) * c₁ * c₁ * s * s - (27 : K) * (v₂ : K) * c₁ * c₁ * s - (36 : K) * c₁ * c₁ * s * s - (27 : K) * c₁ * c₁ * s + (18 : K) * c₁ * s * s * s + (6 : K) * c₁ * s)) / ((2 : K) * c₂))]⟩,
       ⟨1, 2, [((((3 : K) * c₁ * c₁)) / ((2 : K) * c₂ * c₂))]⟩,
       ⟨4, 0, [(1 : K)]⟩,
       ⟨4, 0, [((((3 : K) * c₁ * c₁)) / ((8 : K) * c₂ * c₂)), ((((18 : K) * (v₂ : K) * c₁ * c₁ * c₁ + (18 : K) * c₁ * c₁ * c₁ - (21 : K) * c₁ * c₁ * s)) / ((32 : K) * s * c₂ * c₂)), ((((54 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (162 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (234 : K) * (v₂ : K) * c₁ * c₁ * c₁ * s + (108 : K) * c₁ * c₁ * c₁ * c₁ - (234 : K) * c₁ * c₁ * c₁ * s + (129 : K) * c₁ * c₁ * s * s)) / ((128 : K) * c₂ * c₂ * s * s)), ((((108 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (648 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (1026 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s + (1188 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (3078 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s + (2178 : K) * (v₂ : K) * c₁ * c₁ * c₁ * s * s + (648 : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (2052 : K) * c₁ * c₁ * c₁ * c₁ * s + (2178 : K) * c₁ * c₁ * c₁ * s * s - (777 : K) * c₁ * c₁ * s * s * s)) / ((512 : K) * c₂ * c₂ * s * s * s))]⟩,
       ⟨3, 1, [((((3 : K) * c₁ * c₁ * c₁ * s)) / ((8 : K) * c₂ * c₂ * c₂)), (((-(18 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (18 : K) * c₁ * c₁ * c₁ * c₁ + (12 : K) * c₁ * c₁ * c₁ * s * s - (21 : K) * c₁ * c₁ * c₁ * s)) / ((32 : K) * c₂ * c₂ * c₂)), ((((54 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (48 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s + (54 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (96 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s * s * s - (72 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s * s + (234 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s + (48 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (96 : K) * c₁ * c₁ * c₁ * c₁ * s * s * s - (72 : K) * c₁ * c₁ * c₁ * c₁ * s * s + (234 : K) * c₁ * c₁ * c₁ * c₁ * s + (48 : K) * c₁ * c₁ * c₁ * s * s * s * s - (84 : K) * c₁ * c₁ * c₁ * s * s * s + (177 : K) * c₁ * c₁ * c₁ * s * s)) / ((128 : K) * s * c₂ * c₂ * c₂))]⟩,
       ⟨4, 0, [((((3 : K) * c₁ * c₁)) / ((8 : K) * c₂ * c₂)), ((((32 : K) * c₁ * c₁ * s - (21 : K) * c₁ * c₁)) / ((32 : K) * c₂ * c₂)), ((((192 : K) * (v₂ : K) * c₁ * c₁ * c₁ + (192 : K) * c₁ * c₁ * c₁ + (128 : K) * c₁ * c₁ * s * s + (129 : K) * c₁ * c₁)) / ((128 : K) * c₂ * c₂)), ((((576 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (512 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s * s + (1728 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (1024 : K) * (v₂ : K) * c₁ * c₁ * c₁ * s * s * s + (768 : K) * (v₂ : K) * c₁ * c₁ * c₁ * s * s - (1152 : K) * (v₂ : K) * c₁ * c₁ * c₁ * s + (512 : K) * c₁ * c₁ * c₁ * c₁ * s * s + (1152 : K) * c₁ * c₁ * c₁ * c₁ - (1024 : K) * c₁ * c₁ * c₁ * s * s * s + (768 : K) * c₁ * c₁ * c₁ * s * s - (1152 : K) * c₁ * c₁ * c₁ * s + (512 : K) * c₁ * c₁ * s * s * s * s + (512 : K) * c₁ * c₁ * s * s - (777 : K) * c₁ * c₁ * s)) / ((512 : K) * s * c₂ * c₂))]⟩,
       ⟨3, 1, [(((-(3 : K) * c₁ * c₁ * c₁ * s)) / ((8 : K) * c₂ * c₂ * c₂)), ((((18 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (18 : K) * c₁ * c₁ * c₁ * c₁ - (12 : K) * c₁ * c₁ * c₁ * s * s + (21 : K) * c₁ * c₁ * c₁ * s)) / ((32 : K) * c₂ * c₂ * c₂)), (((-(54 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (48 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (54 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (96 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s * s * s + (72 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s * s - (234 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s - (48 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s + (96 : K) * c₁ * c₁ * c₁ * c₁ * s * s * s + (72 : K) * c₁ * c₁ * c₁ * c₁ * s * s - (234 : K) * c₁ * c₁ * c₁ * c₁ * s - (48 : K) * c₁ * c₁ * c₁ * s * s * s * s + (84 : K) * c₁ * c₁ * c₁ * s * s * s - (177 : K) * c₁ * c₁ * c₁ * s * s)) / ((128 : K) * s * c₂ * c₂ * c₂))]⟩,
       ⟨3, 3, [(((-(9 : K) * c₁ * c₁ * c₁ * c₁ * s * s)) / ((8 : K) * c₂ * c₂ * c₂ * c₂)), ((((54 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s + (54 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s - (36 : K) * c₁ * c₁ * c₁ * c₁ * s * s * s + (63 : K) * c₁ * c₁ * c₁ * c₁ * s * s)) / ((32 : K) * c₂ * c₂ * c₂ * c₂)), (((-(162 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (288 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (216 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s - (486 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (288 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s + (216 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (702 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s - (288 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (216 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s - (324 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (288 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s + (216 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (702 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s - (144 : K) * c₁ * c₁ * c₁ * c₁ * s * s * s * s + (252 : K) * c₁ * c₁ * c₁ * c₁ * s * s * s - (531 : K) * c₁ * c₁ * c₁ * c₁ * s * s)) / ((128 : K) * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨3, 3, [(((-(9 : K) * c₁ * c₁ * c₁ * c₁ * s * s)) / ((8 : K) * c₂ * c₂ * c₂ * c₂)), (((-(36 : K) * c₁ * c₁ * c₁ * c₁ * s * s * s + (63 : K) * c₁ * c₁ * c₁ * c₁ * s * s)) / ((32 : K) * c₂ * c₂ * c₂ * c₂)), (((-(288 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (216 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s + (288 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s - (288 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (216 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s + (288 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s - (144 : K) * c₁ * c₁ * c₁ * c₁ * s * s * s * s + (252 : K) * c₁ * c₁ * c₁ * c₁ * s * s * s - (531 : K) * c₁ * c₁ * c₁ * c₁ * s * s)) / ((128 : K) * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 3, [(((-(9 : K) * c₁ * c₁ * c₁ * c₁ * s * s)) / ((8 : K) * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨3, 3, [((((27 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (27 : K) * c₁ * c₁ * c₁ * c₁ - (30 : K) * c₁ * c₁ * c₁ * s * s)) / ((16 : K) * c₂ * c₂ * c₂)), ((((81 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (108 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s + (81 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (144 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s * s * s - (180 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s * s - (351 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s - (108 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s - (144 : K) * c₁ * c₁ * c₁ * c₁ * s * s * s - (180 : K) * c₁ * c₁ * c₁ * c₁ * s * s - (351 : K) * c₁ * c₁ * c₁ * c₁ * s - (120 : K) * c₁ * c₁ * c₁ * s * s * s * s - (126 : K) * c₁ * c₁ * c₁ * s * s * s + (72 : K) * c₁ * c₁ * c₁ * s * s)) / ((64 : K) * s * c₂ * c₂ * c₂)), ((((162 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (432 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s + (972 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (576 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s - (864 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s - (540 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (1539 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s + (432 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (648 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s + (1782 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (96 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s - (2664 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s - (1944 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (1539 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s + (672 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s * s * s * s * s + (288 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s * s * s * s + (324 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s * s * s + (3699 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s * s - (648 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s + (972 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (672 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s - (1800 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s - (1404 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s + (672 : K) * c₁ * c₁ * c₁ * c₁ * s * s * s * s * s + (288 : K) * c₁ * c₁ * c₁ * c₁ * s * s * s * s + (324 : K) * c₁ * c₁ * c₁ * c₁ * s * s * s + (3699 : K) * c₁ * c₁ * c₁ * c₁ * s * s - (480 : K) * c₁ * c₁ * c₁ * s * s * s * s * s * s - (504 : K) * c₁ * c₁ * c₁ * s * s * s * s * s + (582 : K) * c₁ * c₁ * c₁ * s * s * s * s - (504 : K) * c₁ * c₁ * c₁ * s * s * s)) / ((256 : K) * s * s * c₂ * c₂ * c₂))]⟩,
       ⟨3, 3, [((((27 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (27 : K) * c₁ * c₁ * c₁ * c₁ - (30 : K) * c₁ * c₁ * c₁ * s * s)) / ((16 : K) * c₂ * c₂ * c₂)), ((((81 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (108 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s + (81 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (144 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s * s * s - (180 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s * s - (351 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s - (108 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s - (144 : K) * c₁ * c₁ * c₁ * c₁ * s * s * s - (180 : K) * c₁ * c₁ * c₁ * c₁ * s * s - (351 : K) * c₁ * c₁ * c₁ * c₁ * s - (120 : K) * c₁ * c₁ * c₁ * s * s * s * s + (90 : K) * c₁ * c₁ * c₁ * s * s * s + (72 : K) * c₁ * c₁ * c₁ * s * s)) / ((64 : K) * s * c₂ * c₂ * c₂)), ((((162 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (432 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s + (972 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (576 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s - (864 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s - (540 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (1539 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s + (432 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (648 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s + (1782 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (96 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s - (2664 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s - (1944 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (1539 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s + (672 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s * s * s * s * s - (1440 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s * s * s * s - (972 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s * s * s + (3699 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s * s - (648 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s + (972 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (672 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s - (1800 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s - (1404 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s + (672 : K) * c₁ * c₁ * c₁ * c₁ * s * s * s * s * s - (1440 : K) * c₁ * c₁ * c₁ * c₁ * s * s * s * s - (972 : K) * c₁ * c₁ * c₁ * c₁ * s * s * s + (3699 : K) * c₁ * c₁ * c₁ * c₁ * s * s - (480 : K) * c₁ * c₁ * c₁ * s * s * s * s * s * s + (360 : K) * c₁ * c₁ * c₁ * s * s * s * s * s - (930 : K) * c₁ * c₁ * c₁ * s * s * s * s - (216 : K) * c₁ * c₁ * c₁ * s * s * s)) / ((256 : K) * s * s * c₂ * c₂ * c₂))]⟩,
       ⟨3, 0, [(-(1 : K)), (((-(3 : K) * (v₂ : K) * c₁ - (3 : K) * c₁)) / ((2 : K) * s)), (((-(9 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ - (9 : K) * (v₂ : K) * c₁ * c₁ + (18 : K) * (v₂ : K) * c₁ * s + (18 : K) * c₁ * s)) / ((8 : K) * s * s))]⟩,
       ⟨1, 0, [(-(1 : K))]⟩,
       ⟨3, 0, [((((9 : K) * (v₂ : K) * c₁ * c₂ + (9 : K) * c₁ * c₂ - (10 : K) * c₂ * s * s)) / ((6 : K) * c₁ * s * s)), ((((81 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₂ - (36 : K) * (v₂ : K) * c₁ * c₁ * c₂ * s + (135 : K) * (v₂ : K) * c₁ * c₁ * c₂ - (48 : K) * (v₂ : K) * c₁ * c₂ * s * s * s - (156 : K) * (v₂ : K) * c₁ * c₂ * s * s - (54 : K) * (v₂ : K) * c₁ * c₂ * s - (36 : K) * c₁ * c₁ * c₂ * s + (54 : K) * c₁ * c₁ * c₂ - (48 : K) * c₁ * c₂ * s * s * s - (156 : K) * c₁ * c₂ * s * s - (54 : K) * c₁ * c₂ * s - (40 : K) * c₂ * s * s * s + (24 : K) * c₂ * s * s)) / ((24 : K) * c₁ * s * s * s)), ((((63 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂ - (24 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂ * s * s - (72 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂ * s + (162 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂ + (32 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₂ * s * s * s * s - (48 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₂ * s * s * s - (174 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₂ * s * s - (162 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₂ * s - (72 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂ * s * s - (180 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂ * s + (153 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂ + (48 : K) * (v₂ : K) * c₁ * c₁ * c₂ * s * s * s * s - (84 : K) * (v₂ : K) * c₁ * c₁ * c₂ * s * s * s - (390 : K) * (v₂ : K) * c₁ * c₁ * c₂ * s * s - (270 : K) * (v₂ : K) * c₁ * c₁ * c₂ * s + (16 : K) * (v₂ : K) * c₁ * c₂ * s * s * s * s * s - (96 : K) * (v₂ : K) * c₁ * c₂ * s * s * s * s - (68 : K) * (v₂ : K) * c₁ * c₂ * s * s * s + (78 : K) * (v₂ : K) * c₁ * c₂ * s * s - (48 : K) * c₁ * c₁ * c₁ * c₂ * s * s - (108 : K) * c₁ * c₁ * c₁ * c₂ * s + (54 : K) * c₁ * c₁ * c₁ * c₂ + (16 : K) * c₁ * c₁ * c₂ * s * s * s * s - (36 : K) * c₁ * c₁ * c₂ * s * s * s - (216 : K) * c₁ * c₁ * c₂ * s * s - (108 : K) * c₁ * c₁ * c₂ * s + (16 : K) * c₁ * c₂ * s * s * s * s * s - (96 : K) * c₁ * c₂ * s * s * s * s - (68 : K) * c₁ * c₂ * s * s * s + (78 : K) * c₁ * c₂ * s * s - (16 : K) * c₂ * s * s * s * s + (16 : K) * c₂ * s * s * s)) / ((16 : K) * c₁ * s * s * s * s))]⟩,
       ⟨1, 0, [(-(1 : K))]⟩,
       ⟨1, 0, [(-(1 : K))]⟩,
       ⟨3, 0, [((((6 : K) * c₁ * s * s)) / (c₂ * (((9 : K) * c₁ * (v₂ : K)) + ((9 : K) * c₁) - ((10 : K) * (s * s))))), (((-(243 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * s + (108 : K) * (v₂ : K) * c₁ * c₁ * c₁ * s * s - (405 : K) * (v₂ : K) * c₁ * c₁ * c₁ * s + (144 : K) * (v₂ : K) * c₁ * c₁ * s * s * s * s + (468 : K) * (v₂ : K) * c₁ * c₁ * s * s * s + (162 : K) * (v₂ : K) * c₁ * c₁ * s * s + (108 : K) * c₁ * c₁ * c₁ * s * s - (162 : K) * c₁ * c₁ * c₁ * s + (144 : K) * c₁ * c₁ * s * s * s * s + (468 : K) * c₁ * c₁ * s * s * s + (162 : K) * c₁ * c₁ * s * s + (120 : K) * c₁ * s * s * s * s - (72 : K) * c₁ * s * s * s)) / ((2 : K) * c₂ * (((9 : K) * c₁ * (v₂ : K)) + ((9 : K) * c₁) - ((10 : K) * (s * s))) * (((9 : K) * c₁ * (v₂ : K)) + ((9 : K) * c₁) - ((10 : K) * (s * s))))), ((((9477 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (3888 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (5832 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s + (29160 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (5184 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s * s * s * s - (15552 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s * s * s - (36288 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s * s + (19440 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (5832 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s + (29889 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (6912 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s * s * s * s - (20088 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s * s * s - (69984 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s * s + (12672 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * s * s * s * s * s * s + (33696 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * s * s * s * s * s + (72792 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * s * s * s * s + (12960 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * s * s * s + (7776 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * s * s + (27216 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s + (5832 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s + (10206 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (2592 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s * s * s * s - (27864 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s * s + (22464 : K) * (v₂ : K) * c₁ * c₁ * c₁ * s * s * s * s * s * s + (69552 : K) * (v₂ : K) * c₁ * c₁ * c₁ * s * s * s * s * s + (146664 : K) * (v₂ : K) * c₁ * c₁ * c₁ * s * s * s * s + (36936 : K) * (v₂ : K) * c₁ * c₁ * c₁ * s * s * s + (11664 : K) * (v₂ : K) * c₁ * c₁ * c₁ * s * s + (2880 : K) * (v₂ : K) * c₁ * c₁ * s * s * s * s * s * s * s - (5760 : K) * (v₂ : K) * c₁ * c₁ * s * s * s * s * s * s + (18288 : K) * (v₂ : K) * c₁ * c₁ * s * s * s * s * s + (7128 : K) * (v₂ : K) * c₁ * c₁ * s * s * s * s - (10368 : K) * (v₂ : K) * c₁ * c₁ * s * s * s + (11664 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s + (5832 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s - (864 : K) * c₁ * c₁ * c₁ * c₁ * s * s * s * s + (4536 : K) * c₁ * c₁ * c₁ * c₁ * s * s * s + (5832 : K) * c₁ * c₁ * c₁ * c₁ * s * s + (9792 : K) * c₁ * c₁ * c₁ * s * s * s * s * s * s + (35856 : K) * c₁ * c₁ * c₁ * s * s * s * s * s + (73872 : K) * c₁ * c₁ * c₁ * s * s * s * s + (23976 : K) * c₁ * c₁ * c₁ * s * s * s + (3888 : K) * c₁ * c₁ * c₁ * s * s + (2880 : K) * c₁ * c₁ * s * s * s * s * s * s * s - (5760 : K) * c₁ * c₁ * s * s * s * s * s * s + (18288 : K) * c₁ * c₁ * s * s * s * s * s + (7128 : K) * c₁ * c₁ * s * s * s * s - (10368 : K) * c₁ * c₁ * s * s * s + (1920 : K) * c₁ * s * s * s * s * s * s - (2880 : K) * c₁ * s * s * s * s * s + (1728 : K) * c₁ * s * s * s * s)) / ((8 : K) * c₂ * (((9 : K) * c₁ * (v₂ : K)) + ((9 : K) * c₁) - ((10 : K) * (s * s))) * (((9 : K) * c₁ * (v₂ : K)) + ((9 : K) * c₁) - ((10 : K) * (s * s))) * (((9 : K) * c₁ * (v₂ : K)) + ((9 : K) * c₁) - ((10 : K) * (s * s)))))]⟩,
       ⟨⟨1, 3, [(1 : K)]⟩, ⟨1, 3, [(-c₁)]⟩, ⟨1, 2, [((((3 : K) * s)) / (c₂))]⟩, ⟨1, 2, [(((-(3 : K) * c₁ * s)) / (c₂))]⟩⟩,
       ⟨⟨3, 0, [(-(1 : K)), (((-(3 : K) * (v₂ : K) * c₁ - (3 : K) * c₁)) / ((2 : K) * s)), (((-(9 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ - (9 : K) * (v₂ : K) * c₁ * c₁ + (18 : K) * (v₂ : K) * c₁ * s + (18 : K) * c₁ * s)) / ((8 : K) * s * s))]⟩, ⟨3, -2, [(((-(4 : K) * c₂ * s * s)) / ((((9 : K) * c₁ * (v₂ : K)) + ((9 : K) * c₁) - ((10 : K) * (s * s))))), (((-(36 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₂ * s * s + (27 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₂ * s - (108 : K) * (v₂ : K) * c₁ * c₁ * c₂ * s * s - (27 : K) * (v₂ : K) * c₁ * c₁ * c₂ * s - (8 : K) * (v₂ : K) * c₁ * c₂ * s * s * s * s - (96 : K) * (v₂ : K) * c₁ * c₂ * s * s * s - (108 : K) * (v₂ : K) * c₁ * c₂ * s * s - (72 : K) * c₁ * c₁ * c₂ * s * s - (54 : K) * c₁ * c₁ * c₂ * s - (8 : K) * c₁ * c₂ * s * s * s * s - (36 : K) * c₁ * c₂ * s * s * s - (108 : K) * c₁ * c₂ * s * s + (20 : K) * c₂ * s * s * s * s + (24 : K) * c₂ * s * s * s)) / ((((9 : K) * c₁ * (v₂ : K)) + ((9 : K) * c₁) - ((10 : K) * (s * s))) * (((9 : K) * c₁ * (v₂ : K)) + ((9 : K) * c₁) - ((10 : K) * (s * s))))), (((-(648 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₂ * s * s + (972 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₂ * s - (243 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₂ - (4536 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₂ * s * s + (972 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₂ * s + (3402 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₂ + (1440 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂ * s * s * s * s - (1296 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂ * s * s * s - (1836 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂ * s * s + (1458 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂ * s - (12312 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₂ * s * s - (8748 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₂ * s + (10449 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₂ + (1440 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂ * s * s * s * s - (7776 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂ * s * s * s - (28836 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂ * s * s - (3104 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₂ * s * s * s * s * s * s - (5952 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₂ * s * s * s * s * s - (14256 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₂ * s * s * s * s - (15660 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₂ * s * s * s - (4212 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₂ * s * s - (13608 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₂ * s * s - (16524 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₂ * s + (9720 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₂ - (7344 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂ * s * s * s - (51624 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂ * s * s - (4374 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂ * s - (4448 : K) * (v₂ : K) * c₁ * c₁ * c₂ * s * s * s * s * s * s - (12144 : K) * (v₂ : K) * c₁ * c₁ * c₂ * s * s * s * s * s - (19152 : K) * (v₂ : K) * c₁ * c₁ * c₂ * s * s * s * s - (32292 : K) * (v₂ : K) * c₁ * c₁ * c₂ * s * s * s - (5832 : K) * (v₂ : K) * c₁ * c₁ * c₂ * s * s - (160 : K) * (v₂ : K) * c₁ * c₂ * s * s * s * s * s * s * s + (4000 : K) * (v₂ : K) * c₁ * c₂ * s * s * s * s * s * s + (4704 : K) * (v₂ : K) * c₁ * c₂ * s * s * s * s * s - (2736 : K) * (v₂ : K) * c₁ * c₂ * s * s * s * s + (4752 : K) * (v₂ : K) * c₁ * c₂ * s * s * s - (5184 : K) * c₁ * c₁ * c₁ * c₁ * c₂ * s * s - (7776 : K) * c₁ * c₁ * c₁ * c₁ * c₂ * s + (2916 : K) * c₁ * c₁ * c₁ * c₁ * c₂ - (864 : K) * c₁ * c₁ * c₁ * c₂ * s * s * s - (24624 : K) * c₁ * c₁ * c₁ * c₂ * s * s - (2916 : K) * c₁ * c₁ * c₁ * c₂ * s - (1344 : K) * c₁ * c₁ * c₂ * s * s * s * s * s * s - (6192 : K) * c₁ * c₁ * c₂ * s * s * s * s * s - (4896 : K) * c₁ * c₁ * c₂ * s * s * s * s - (16632 : K) * c₁ * c₁ * c₂ * s * s * s - (1620 : K) * c₁ * c₁ * c₂ * s * s - (160 : K) * c₁ * c₂ * s * s * s * s * s * s * s + (4000 : K) * c₁ * c₂ * s * s * s * s * s * s + (7104 : K) * c₁ * c₂ * s * s * s * s * s - (4176 : K) * c₁ * c₂ * s * s * s * s + (4752 : K) * c₁ * c₂ * s * s * s + (1760 : K) * c₂ * s * s * s * s * s * s - (480 : K) * c₂ * s * s * s * s * s - (576 : K) * c₂ * s * s * s * s)) / ((4 : K) * (((9 : K) * c₁ * (v₂ : K)) + ((9 : K) * c₁) - ((10 : K) * (s * s))) * (((9 : K) * c₁ * (v₂ : K)) + ((9 : K) * c₁) - ((10 : K) * (s * s))) * (((9 : K) * c₁ * (v₂ : K)) + ((9 : K) * c₁) - ((10 : K) * (s * s)))))]⟩, ⟨3, 2, [((((3 : K) * c₁)) / ((2 : K) * c₂ * c₂)), (((-(6 : K) * (v₂ : K) * c₁ * c₁ - (6 : K) * c₁ * c₁ - (9 : K) * c₁)) / ((4 : K) * c₂ * c₂)), ((((6 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ + (18 : K) * (v₂ : K) * c₁ * c₁ * c₁ + (6 : K) * (v₂ : K) * c₁ * c₁ * s + (18 : K) * (v₂ : K) * c₁ * c₁ + (12 : K) * c₁ * c₁ * c₁ + (6 : K) * c₁ * c₁ * s + (18 : K) * c₁ * c₁ + (27 : K) * c₁)) / ((8 : K) * c₂ * c₂))]⟩, ⟨3, 0, [((((6 : K) * c₁ * s * s)) / (c₂ * (((9 : K) * c₁ * (v₂ : K)) + ((9 : K) * c₁) - ((10 : K) * (s * s))))), (((-(243 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * s + (108 : K) * (v₂ : K) * c₁ * c₁ * c₁ * s * s - (405 : K) * (v₂ : K) * c₁ * c₁ * c₁ * s + (144 : K) * (v₂ : K) * c₁ * c₁ * s * s * s * s + (468 : K) * (v₂ : K) * c₁ * c₁ * s * s * s + (162 : K) * (v₂ : K) * c₁ * c₁ * s * s + (108 : K) * c₁ * c₁ * c₁ * s * s - (162 : K) * c₁ * c₁ * c₁ * s + (144 : K) * c₁ * c₁ * s * s * s * s + (468 : K) * c₁ * c₁ * s * s * s + (162 : K) * c₁ * c₁ * s * s + (120 : K) * c₁ * s * s * s * s - (72 : K) * c₁ * s * s * s)) / ((2 : K) * c₂ * (((9 : K) * c₁ * (v₂ : K)) + ((9 : K) * c₁) - ((10 : K) * (s * s))) * (((9 : K) * c₁ * (v₂ : K)) + ((9 : K) * c₁) - ((10 : K) * (s * s))))), ((((9477 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (3888 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (5832 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s + (29160 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (5184 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s * s * s * s - (15552 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s * s * s - (36288 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s * s + (19440 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (5832 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s + (29889 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (6912 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s * s * s * s - (20088 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s * s * s - (69984 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s * s + (12672 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * s * s * s * s * s * s + (33696 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * s * s * s * s * s + (72792 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * s * s * s * s + (12960 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * s * s * s + (7776 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * s * s + (27216 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s + (5832 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s + (10206 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (2592 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s * s * s * s - (27864 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s * s + (22464 : K) * (v₂ : K) * c₁ * c₁ * c₁ * s * s * s * s * s * s + (69552 : K) * (v₂ : K) * c₁ * c₁ * c₁ * s * s * s * s * s + (146664 : K) * (v₂ : K) * c₁ * c₁ * c₁ * s * s * s * s + (36936 : K) * (v₂ : K) * c₁ * c₁ * c₁ * s * s * s + (11664 : K) * (v₂ : K) * c₁ * c₁ * c₁ * s * s + (2880 : K) * (v₂ : K) * c₁ * c₁ * s * s * s * s * s * s * s - (5760 : K) * (v₂ : K) * c₁ * c₁ * s * s * s * s * s * s + (18288 : K) * (v₂ : K) * c₁ * c₁ * s * s * s * s * s + (7128 : K) * (v₂ : K) * c₁ * c₁ * s * s * s * s - (10368 : K) * (v₂ : K) * c₁ * c₁ * s * s * s + (11664 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s + (5832 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s - (864 : K) * c₁ * c₁ * c₁ * c₁ * s * s * s * s + (4536 : K) * c₁ * c₁ * c₁ * c₁ * s * s * s + (5832 : K) * c₁ * c₁ * c₁ * c₁ * s * s + (9792 : K) * c₁ * c₁ * c₁ * s * s * s * s * s * s + (35856 : K) * c₁ * c₁ * c₁ * s * s * s * s * s + (73872 : K) * c₁ * c₁ * c₁ * s * s * s * s + (23976 : K) * c₁ * c₁ * c₁ * s * s * s + (3888 : K) * c₁ * c₁ * c₁ * s * s + (2880 : K) * c₁ * c₁ * s * s * s * s * s * s * s - (5760 : K) * c₁ * c₁ * s * s * s * s * s * s + (18288 : K) * c₁ * c₁ * s * s * s * s * s + (7128 : K) * c₁ * c₁ * s * s * s * s - (10368 : K) * c₁ * c₁ * s * s * s + (1920 : K) * c₁ * s * s * s * s * s * s - (2880 : K) * c₁ * s * s * s * s * s + (1728 : K) * c₁ * s * s * s * s)) / ((8 : K) * c₂ * (((9 : K) * c₁ * (v₂ : K)) + ((9 : K) * c₁) - ((10 : K) * (s * s))) * (((9 : K) * c₁ * (v₂ : K)) + ((9 : K) * c₁) - ((10 : K) * (s * s))) * (((9 : K) * c₁ * (v₂ : K)) + ((9 : K) * c₁) - ((10 : K) * (s * s)))))]⟩⟩,
       ⟨⟨1, 0, [(-(1 : K))]⟩, ⟨1, -1, [(((-(3 : K) * c₁)) / ((8 : K) * s))]⟩, ⟨1, 1, [((((9 : K) * (v₂ : K) * c₁ + (9 : K) * c₁ - (10 : K) * s * s)) / ((6 : K) * c₂ * s))]⟩, ⟨1, 0, [((((9 : K) * (v₂ : K) * c₁ * c₁ + (9 : K) * c₁ * c₁ - (10 : K) * c₁ * s * s)) / ((16 : K) * c₂ * s * s))]⟩⟩⟩ := by
  dsimp (config := { zeta := true, beta := true, iota := true, proj := true }) only [B1StepStgCond]
  try generalize h__d2 : (((2 : K) * c₁ * (s * s) * (v₂ : K)) + ((2 : K) * c₁ * (s * s)) + ((3 : K) * c₁ * s * (v₂ : K)) + ((3 : K) * c₁ * s) + ((18 : K) * c₁ * (v₂ : K)) + ((18 : K) * c₁) + ((3 : K) * (s * s)) - ((24 : K) * s)) = d__2 at *
  try generalize h__d5 : (((9 : K) * c₁ * (v₂ : K)) + ((9 : K) * c₁) - ((10 : K) * (s * s))) = d__5 at *
  try generalize h__d4 : (((3 : K) * c₁ * (v₂ : K)) + ((3 : K) * c₁) - ((2 : K) * (s * s))) = d__4 at *
  try generalize h__d3 : (((2 : K) * s) - (3 : K)) = d__3 at *
  try generalize h__d1 : ((v₂ : K) + (1 : K)) = d__1 at *
  try generalize h__d6 : (s - (3 : K)) = d__6 at *
  refine ⟨⟨by omega, by omega, by omega, by omega, by omega, by omega,
      by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
      by omega, by omega, by omega, by omega⟩,
     ⟨by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero ((by norm_num : (-3 : K) ≠ 0)) hs) (hc2))⟩, by b1_jp,
      (by b1_om), by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (hc1) hs) (mul_ne_zero (hc2) hc2))⟩, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (3 : K) ≠ 0)) hs) hc1) hc1) (mul_ne_zero ((by norm_num : (4 : K) ≠ 0)) hc2))⟩, by b1_jp,
      (by b1_om), by b1_jp⟩,
     ⟨⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-9 : K) ≠ 0)) hs) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (8 : K) ≠ 0)) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-9 : K) ≠ 0)) hs) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (8 : K) ≠ 0)) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-9 : K) ≠ 0)) hs) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (8 : K) ≠ 0)) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-3 : K) ≠ 0)) hc1) hs) (hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-3 : K) ≠ 0)) hc1) hs) (hc2)), by b1_om, by b1_om, by b1_eq⟩,
      by b1_jp,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (3 : K) ≠ 0)) hc1) hc1) (mul_ne_zero (mul_ne_zero ((by norm_num : (8 : K) ≠ 0)) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩⟩,
     ⟨by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev⟩,
     ⟨by b1_jp, ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal mul_ne_zero ((by norm_num : (-3 : K) ≠ 0)) hs⟩, by b1_jp, by b1_jp,
      by b1_jp, (by b1_om), by b1_jp,
      by b1_jp, by b1_jp, ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (3 : K) ≠ 0)) hc1) hc1) (mul_ne_zero (mul_ne_zero ((by norm_num : (8 : K) ≠ 0)) hc2) hc2))⟩, by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-9 : K) ≠ 0)) hs) hs) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (8 : K) ≠ 0)) hc2) hc2) hc2) hc2))⟩, by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_zto, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (3 : K) ≠ 0)) hc1) hc1) hc1) hs_nz4) (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (16 : K) ≠ 0)) hc2) hc2) hc2))⟩, by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (3 : K) ≠ 0)) hc1) hc1) hc1) hs_nz4) (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (16 : K) ≠ 0)) hc2) hc2) hc2))⟩, by b1_jp⟩,
     ⟨⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (9 : K) ≠ 0)) hs) hs) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (8 : K) ≠ 0)) hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (9 : K) ≠ 0)) hs) hs) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (8 : K) ≠ 0)) hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (9 : K) ≠ 0)) hs) hs) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (8 : K) ≠ 0)) hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (by norm_num : (-1 : K) ≠ 0), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (by norm_num : (-1 : K) ≠ 0), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (hc2) hs_nz4) (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (6 : K) ≠ 0)) hc1) hs) hs)), by b1_om, by b1_om, by b1_eq⟩,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp⟩⟩

set_option linter.unusedVariables false in
set_option maxHeartbeats 2400000 in
private theorem c1b_D1_Bm_sub_L2_cond {K : Type u} [Field K] [CharZero K]
    (v₁ v₂ v₃ : ℤ) {c₁ c₂ s : K}
    (hc1 : c₁ ≠ 0) (hc2 : c₂ ≠ 0) (hs : s ≠ 0)
    (hv1 : v₁ = -v₂ - 2)
    (hv2 : v₂ ≤ -2)
    (hv3 : v₃ = -v₂ - 1)
    (hv_nz1 : ((v₂ : K) + (1 : K)) ≠ 0)
    (hs_nz1 : (((2 : K) * c₁ * (s * s) * (v₂ : K)) + ((2 : K) * c₁ * (s * s)) + ((3 : K) * c₁ * s * (v₂ : K)) + ((3 : K) * c₁ * s) + ((18 : K) * c₁ * (v₂ : K)) + ((18 : K) * c₁) + ((3 : K) * (s * s)) - ((24 : K) * s)) ≠ 0)
    (hs_nz2 : (((2 : K) * s) - (3 : K)) ≠ 0)
    (hs_nz3 : (((3 : K) * c₁ * (v₂ : K)) + ((3 : K) * c₁) - ((2 : K) * (s * s))) ≠ 0)
    (hs_nz4 : (((9 : K) * c₁ * (v₂ : K)) + ((9 : K) * c₁) - ((10 : K) * (s * s))) ≠ 0)
    (hs_nz5 : (s - (3 : K)) ≠ 0) :
    B1StepStgCond ⟨.XE (.TL), .XR, .XE (.TL), .XL, .XL, .XE (.TR), .XL, .XR, .XL, .XE (.TE 0), .XL, .XR, .XR, .XE (.TE 2), .XL, .XE (.TE 2)⟩ (-v₂ - 2) (v₂) (-v₂ - 1) (c₁) c₂
      ⟨(-v₃), (v₁ + v₂ - v₃ + 2), (-2 * v₂ - 1), (v₁ - v₂)⟩ ⟨(-v₃), (v₁ + v₂ - v₃ + 2), (-v₁ - 2 * v₂ + v₃ - 2), (-v₂ + v₃ - 1)⟩ ⟨(-v₁ - 1), 0, (-v₂), (v₁ - v₂)⟩
      ⟨⟨3, 0, [(-(1 : K)), (-(v₂ : K) * c₁ - c₁), (((-(v₂ : K) * (v₂ : K) * c₁ * c₁ - (v₂ : K) * c₁ * c₁ + (v₂ : K) * c₁ * s + c₁ * s)) / ((2 : K)))]⟩, ⟨3, -1, [(((-c₂)) / ((2 : K))), ((((8 : K) * (v₂ : K) * c₁ * c₂ + (4 : K) * c₁ * c₂ - c₂ * s)) / ((8 : K))), (((-(48 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₂ - (40 : K) * (v₂ : K) * c₁ * c₁ * c₂ + (4 : K) * (v₂ : K) * c₁ * c₂ * s + (8 : K) * (v₂ : K) * c₁ * c₂ + (8 : K) * c₁ * c₁ * c₂ + (8 : K) * c₁ * c₂ * s + (8 : K) * c₁ * c₂ + c₂ * s * s + (4 : K) * c₂ * s - (8 : K) * c₂)) / ((32 : K)))]⟩, ⟨3, 1, [(((-c₁)) / (c₂ * c₂)), (((c₁ * s)) / ((2 : K) * c₂ * c₂)), (((-c₁ * s * s)) / ((4 : K) * c₂ * c₂))]⟩, ⟨3, 0, [(((-c₁)) / ((2 : K) * c₂)), ((((12 : K) * (v₂ : K) * c₁ * c₁ + (12 : K) * c₁ * c₁ + c₁ * s)) / ((8 : K) * c₂)), (((-(88 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ - (160 : K) * (v₂ : K) * c₁ * c₁ * c₁ - (24 : K) * (v₂ : K) * c₁ * c₁ * s + (8 : K) * (v₂ : K) * c₁ * c₁ - (72 : K) * c₁ * c₁ * c₁ - (24 : K) * c₁ * c₁ * s + (8 : K) * c₁ * c₁ - c₁ * s * s + (4 : K) * c₁ * s - (8 : K) * c₁)) / ((32 : K) * c₂))]⟩⟩
      ⟨⟨3, 0, [(-(1 : K)), (((-(3 : K) * (v₂ : K) * c₁ - (3 : K) * c₁)) / ((2 : K) * s)), (((-(9 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ - (9 : K) * (v₂ : K) * c₁ * c₁ + (18 : K) * (v₂ : K) * c₁ * s + (18 : K) * c₁ * s)) / ((8 : K) * s * s))]⟩, ⟨3, -2, [(((-(4 : K) * c₂ * s * s)) / ((((9 : K) * c₁ * (v₂ : K)) + ((9 : K) * c₁) - ((10 : K) * (s * s))))), (((-(36 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₂ * s * s + (27 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₂ * s - (108 : K) * (v₂ : K) * c₁ * c₁ * c₂ * s * s - (27 : K) * (v₂ : K) * c₁ * c₁ * c₂ * s - (8 : K) * (v₂ : K) * c₁ * c₂ * s * s * s * s - (96 : K) * (v₂ : K) * c₁ * c₂ * s * s * s - (108 : K) * (v₂ : K) * c₁ * c₂ * s * s - (72 : K) * c₁ * c₁ * c₂ * s * s - (54 : K) * c₁ * c₁ * c₂ * s - (8 : K) * c₁ * c₂ * s * s * s * s - (36 : K) * c₁ * c₂ * s * s * s - (108 : K) * c₁ * c₂ * s * s + (20 : K) * c₂ * s * s * s * s + (24 : K) * c₂ * s * s * s)) / ((((9 : K) * c₁ * (v₂ : K)) + ((9 : K) * c₁) - ((10 : K) * (s * s))) * (((9 : K) * c₁ * (v₂ : K)) + ((9 : K) * c₁) - ((10 : K) * (s * s))))), (((-(648 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₂ * s * s + (972 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₂ * s - (243 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₂ - (4536 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₂ * s * s + (972 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₂ * s + (3402 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₂ + (1440 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂ * s * s * s * s - (1296 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂ * s * s * s - (1836 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂ * s * s + (1458 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂ * s - (12312 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₂ * s * s - (8748 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₂ * s + (10449 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₂ + (1440 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂ * s * s * s * s - (7776 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂ * s * s * s - (28836 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂ * s * s - (3104 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₂ * s * s * s * s * s * s - (5952 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₂ * s * s * s * s * s - (14256 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₂ * s * s * s * s - (15660 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₂ * s * s * s - (4212 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₂ * s * s - (13608 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₂ * s * s - (16524 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₂ * s + (9720 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₂ - (7344 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂ * s * s * s - (51624 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂ * s * s - (4374 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂ * s - (4448 : K) * (v₂ : K) * c₁ * c₁ * c₂ * s * s * s * s * s * s - (12144 : K) * (v₂ : K) * c₁ * c₁ * c₂ * s * s * s * s * s - (19152 : K) * (v₂ : K) * c₁ * c₁ * c₂ * s * s * s * s - (32292 : K) * (v₂ : K) * c₁ * c₁ * c₂ * s * s * s - (5832 : K) * (v₂ : K) * c₁ * c₁ * c₂ * s * s - (160 : K) * (v₂ : K) * c₁ * c₂ * s * s * s * s * s * s * s + (4000 : K) * (v₂ : K) * c₁ * c₂ * s * s * s * s * s * s + (4704 : K) * (v₂ : K) * c₁ * c₂ * s * s * s * s * s - (2736 : K) * (v₂ : K) * c₁ * c₂ * s * s * s * s + (4752 : K) * (v₂ : K) * c₁ * c₂ * s * s * s - (5184 : K) * c₁ * c₁ * c₁ * c₁ * c₂ * s * s - (7776 : K) * c₁ * c₁ * c₁ * c₁ * c₂ * s + (2916 : K) * c₁ * c₁ * c₁ * c₁ * c₂ - (864 : K) * c₁ * c₁ * c₁ * c₂ * s * s * s - (24624 : K) * c₁ * c₁ * c₁ * c₂ * s * s - (2916 : K) * c₁ * c₁ * c₁ * c₂ * s - (1344 : K) * c₁ * c₁ * c₂ * s * s * s * s * s * s - (6192 : K) * c₁ * c₁ * c₂ * s * s * s * s * s - (4896 : K) * c₁ * c₁ * c₂ * s * s * s * s - (16632 : K) * c₁ * c₁ * c₂ * s * s * s - (1620 : K) * c₁ * c₁ * c₂ * s * s - (160 : K) * c₁ * c₂ * s * s * s * s * s * s * s + (4000 : K) * c₁ * c₂ * s * s * s * s * s * s + (7104 : K) * c₁ * c₂ * s * s * s * s * s - (4176 : K) * c₁ * c₂ * s * s * s * s + (4752 : K) * c₁ * c₂ * s * s * s + (1760 : K) * c₂ * s * s * s * s * s * s - (480 : K) * c₂ * s * s * s * s * s - (576 : K) * c₂ * s * s * s * s)) / ((4 : K) * (((9 : K) * c₁ * (v₂ : K)) + ((9 : K) * c₁) - ((10 : K) * (s * s))) * (((9 : K) * c₁ * (v₂ : K)) + ((9 : K) * c₁) - ((10 : K) * (s * s))) * (((9 : K) * c₁ * (v₂ : K)) + ((9 : K) * c₁) - ((10 : K) * (s * s)))))]⟩, ⟨3, 2, [((((3 : K) * c₁)) / ((2 : K) * c₂ * c₂)), (((-(6 : K) * (v₂ : K) * c₁ * c₁ - (6 : K) * c₁ * c₁ - (9 : K) * c₁)) / ((4 : K) * c₂ * c₂)), ((((6 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ + (18 : K) * (v₂ : K) * c₁ * c₁ * c₁ + (6 : K) * (v₂ : K) * c₁ * c₁ * s + (18 : K) * (v₂ : K) * c₁ * c₁ + (12 : K) * c₁ * c₁ * c₁ + (6 : K) * c₁ * c₁ * s + (18 : K) * c₁ * c₁ + (27 : K) * c₁)) / ((8 : K) * c₂ * c₂))]⟩, ⟨3, 0, [((((6 : K) * c₁ * s * s)) / (c₂ * (((9 : K) * c₁ * (v₂ : K)) + ((9 : K) * c₁) - ((10 : K) * (s * s))))), (((-(243 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * s + (108 : K) * (v₂ : K) * c₁ * c₁ * c₁ * s * s - (405 : K) * (v₂ : K) * c₁ * c₁ * c₁ * s + (144 : K) * (v₂ : K) * c₁ * c₁ * s * s * s * s + (468 : K) * (v₂ : K) * c₁ * c₁ * s * s * s + (162 : K) * (v₂ : K) * c₁ * c₁ * s * s + (108 : K) * c₁ * c₁ * c₁ * s * s - (162 : K) * c₁ * c₁ * c₁ * s + (144 : K) * c₁ * c₁ * s * s * s * s + (468 : K) * c₁ * c₁ * s * s * s + (162 : K) * c₁ * c₁ * s * s + (120 : K) * c₁ * s * s * s * s - (72 : K) * c₁ * s * s * s)) / ((2 : K) * c₂ * (((9 : K) * c₁ * (v₂ : K)) + ((9 : K) * c₁) - ((10 : K) * (s * s))) * (((9 : K) * c₁ * (v₂ : K)) + ((9 : K) * c₁) - ((10 : K) * (s * s))))), ((((9477 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (3888 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (5832 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s + (29160 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (5184 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s * s * s * s - (15552 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s * s * s - (36288 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s * s + (19440 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (5832 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s + (29889 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (6912 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s * s * s * s - (20088 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s * s * s - (69984 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s * s + (12672 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * s * s * s * s * s * s + (33696 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * s * s * s * s * s + (72792 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * s * s * s * s + (12960 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * s * s * s + (7776 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * s * s + (27216 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s + (5832 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s + (10206 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (2592 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s * s * s * s - (27864 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s * s + (22464 : K) * (v₂ : K) * c₁ * c₁ * c₁ * s * s * s * s * s * s + (69552 : K) * (v₂ : K) * c₁ * c₁ * c₁ * s * s * s * s * s + (146664 : K) * (v₂ : K) * c₁ * c₁ * c₁ * s * s * s * s + (36936 : K) * (v₂ : K) * c₁ * c₁ * c₁ * s * s * s + (11664 : K) * (v₂ : K) * c₁ * c₁ * c₁ * s * s + (2880 : K) * (v₂ : K) * c₁ * c₁ * s * s * s * s * s * s * s - (5760 : K) * (v₂ : K) * c₁ * c₁ * s * s * s * s * s * s + (18288 : K) * (v₂ : K) * c₁ * c₁ * s * s * s * s * s + (7128 : K) * (v₂ : K) * c₁ * c₁ * s * s * s * s - (10368 : K) * (v₂ : K) * c₁ * c₁ * s * s * s + (11664 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s + (5832 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s - (864 : K) * c₁ * c₁ * c₁ * c₁ * s * s * s * s + (4536 : K) * c₁ * c₁ * c₁ * c₁ * s * s * s + (5832 : K) * c₁ * c₁ * c₁ * c₁ * s * s + (9792 : K) * c₁ * c₁ * c₁ * s * s * s * s * s * s + (35856 : K) * c₁ * c₁ * c₁ * s * s * s * s * s + (73872 : K) * c₁ * c₁ * c₁ * s * s * s * s + (23976 : K) * c₁ * c₁ * c₁ * s * s * s + (3888 : K) * c₁ * c₁ * c₁ * s * s + (2880 : K) * c₁ * c₁ * s * s * s * s * s * s * s - (5760 : K) * c₁ * c₁ * s * s * s * s * s * s + (18288 : K) * c₁ * c₁ * s * s * s * s * s + (7128 : K) * c₁ * c₁ * s * s * s * s - (10368 : K) * c₁ * c₁ * s * s * s + (1920 : K) * c₁ * s * s * s * s * s * s - (2880 : K) * c₁ * s * s * s * s * s + (1728 : K) * c₁ * s * s * s * s)) / ((8 : K) * c₂ * (((9 : K) * c₁ * (v₂ : K)) + ((9 : K) * c₁) - ((10 : K) * (s * s))) * (((9 : K) * c₁ * (v₂ : K)) + ((9 : K) * c₁) - ((10 : K) * (s * s))) * (((9 : K) * c₁ * (v₂ : K)) + ((9 : K) * c₁) - ((10 : K) * (s * s)))))]⟩⟩
      ⟨⟨5, 1, [(3 : K)]⟩, ⟨3, 1, [(-c₁), c₁, (-c₁)]⟩, ⟨5, 0, [(((2 : K)) / (c₂))]⟩, ⟨3, 0, [(((-(2 : K) * c₁)) / ((3 : K) * c₂)), ((((2 : K) * c₁)) / ((3 : K) * c₂)), (((-(2 : K) * c₁)) / ((3 : K) * c₂))]⟩⟩
      ⟨(-v₃), (v₁ - v₃ + 1), (-v₁ - 2 * v₂ + v₃ - 2), (-2 * v₂ + v₃ - 2)⟩ ⟨(-v₃), (v₁ + v₂ - v₃ + 2), (-3 * v₂ - 2), (v₁ - 2 * v₂ - 1)⟩ ⟨(v₂ - v₃ + 1), (v₂ + 1), 1, v₃⟩
      ⟨⟨3, 0, [((c₁) / ((2 : K) * c₂)), (((-(8 : K) * (v₂ : K) * c₁ * c₁ - (8 : K) * c₁ * c₁ - c₁ * s)) / ((8 : K) * c₂)), ((((48 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ + (72 : K) * (v₂ : K) * c₁ * c₁ * c₁ + (12 : K) * (v₂ : K) * c₁ * c₁ * s - (8 : K) * (v₂ : K) * c₁ * c₁ + (24 : K) * c₁ * c₁ * c₁ + (12 : K) * c₁ * c₁ * s - (8 : K) * c₁ * c₁ + c₁ * s * s - (4 : K) * c₁ * s + (8 : K) * c₁)) / ((32 : K) * c₂))]⟩,
       ⟨3, 0, [(((-(6 : K) * c₁ * s * s)) / (c₂ * (((9 : K) * c₁ * (v₂ : K)) + ((9 : K) * c₁) - ((10 : K) * (s * s))))), ((((81 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * s - (108 : K) * (v₂ : K) * c₁ * c₁ * c₁ * s * s + (81 : K) * (v₂ : K) * c₁ * c₁ * c₁ * s - (144 : K) * (v₂ : K) * c₁ * c₁ * s * s * s * s - (288 : K) * (v₂ : K) * c₁ * c₁ * s * s * s - (162 : K) * (v₂ : K) * c₁ * c₁ * s * s - (108 : K) * c₁ * c₁ * c₁ * s * s - (144 : K) * c₁ * c₁ * s * s * s * s - (288 : K) * c₁ * c₁ * s * s * s - (162 : K) * c₁ * c₁ * s * s - (120 : K) * c₁ * s * s * s * s + (72 : K) * c₁ * s * s * s)) / ((2 : K) * c₂ * (((9 : K) * c₁ * (v₂ : K)) + ((9 : K) * c₁) - ((10 : K) * (s * s))) * (((9 : K) * c₁ * (v₂ : K)) + ((9 : K) * c₁) - ((10 : K) * (s * s))))), (((-(729 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (3888 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s + (5832 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (5184 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s * s * s * s + (7776 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s * s * s + (6156 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s * s - (19440 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (11664 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s + (22599 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (6912 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s * s * s * s + (3240 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s * s * s - (25272 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s * s - (12672 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * s * s * s * s * s * s - (25056 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * s * s * s * s * s - (50112 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * s * s * s * s - (29160 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * s * s * s - (3888 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * s * s - (27216 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (23328 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s + (24786 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (2592 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s * s * s * s - (10368 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s * s * s - (72252 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s * s - (22464 : K) * (v₂ : K) * c₁ * c₁ * c₁ * s * s * s * s * s * s - (52272 : K) * (v₂ : K) * c₁ * c₁ * c₁ * s * s * s * s * s - (95904 : K) * (v₂ : K) * c₁ * c₁ * c₁ * s * s * s * s - (69336 : K) * (v₂ : K) * c₁ * c₁ * c₁ * s * s * s - (3888 : K) * (v₂ : K) * c₁ * c₁ * c₁ * s * s - (2880 : K) * (v₂ : K) * c₁ * c₁ * s * s * s * s * s * s * s + (5760 : K) * (v₂ : K) * c₁ * c₁ * s * s * s * s * s * s - (288 : K) * (v₂ : K) * c₁ * c₁ * s * s * s * s * s - (11448 : K) * (v₂ : K) * c₁ * c₁ * s * s * s * s + (10368 : K) * (v₂ : K) * c₁ * c₁ * s * s * s - (11664 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (11664 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s + (8748 : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (864 : K) * c₁ * c₁ * c₁ * c₁ * s * s * s * s - (5832 : K) * c₁ * c₁ * c₁ * c₁ * s * s * s - (40824 : K) * c₁ * c₁ * c₁ * c₁ * s * s - (9792 : K) * c₁ * c₁ * c₁ * s * s * s * s * s * s - (27216 : K) * c₁ * c₁ * c₁ * s * s * s * s * s - (45792 : K) * c₁ * c₁ * c₁ * s * s * s * s - (40176 : K) * c₁ * c₁ * c₁ * s * s * s - (2880 : K) * c₁ * c₁ * s * s * s * s * s * s * s + (5760 : K) * c₁ * c₁ * s * s * s * s * s * s - (288 : K) * c₁ * c₁ * s * s * s * s * s - (11448 : K) * c₁ * c₁ * s * s * s * s + (10368 : K) * c₁ * c₁ * s * s * s - (1920 : K) * c₁ * s * s * s * s * s * s + (2880 : K) * c₁ * s * s * s * s * s - (1728 : K) * c₁ * s * s * s * s)) / ((8 : K) * c₂ * (((9 : K) * c₁ * (v₂ : K)) + ((9 : K) * c₁) - ((10 : K) * (s * s))) * (((9 : K) * c₁ * (v₂ : K)) + ((9 : K) * c₁) - ((10 : K) * (s * s))) * (((9 : K) * c₁ * (v₂ : K)) + ((9 : K) * c₁) - ((10 : K) * (s * s)))))]⟩,
       ⟨3, 1, [(((-(2 : K) * c₁)) / (c₂)), ((((2 : K) * c₁)) / (c₂)), (((-(2 : K) * c₁)) / (c₂))]⟩,
       ⟨3, 0, [(1 : K), ((((2 : K) * (v₂ : K) * c₁ * s + (3 : K) * (v₂ : K) * c₁ + (2 : K) * c₁ * s + (3 : K) * c₁)) / ((2 : K) * s)), ((((4 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * s * s + (12 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * s + (9 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ + (4 : K) * (v₂ : K) * c₁ * c₁ * s * s + (24 : K) * (v₂ : K) * c₁ * c₁ * s + (9 : K) * (v₂ : K) * c₁ * c₁ - (4 : K) * (v₂ : K) * c₁ * s * s * s - (18 : K) * (v₂ : K) * c₁ * s + (12 : K) * c₁ * c₁ * s - (4 : K) * c₁ * s * s * s - (18 : K) * c₁ * s)) / ((8 : K) * s * s))]⟩,
       ⟨3, 2, [(((-(3 : K) * c₁)) / (c₂ * c₂)), ((((3 : K) * c₁ * c₁ + (3 : K) * c₁ * s)) / ((2 : K) * c₂ * c₂)), (((-(15 : K) * c₁ * c₁ - (3 : K) * c₁ * s * s)) / ((4 : K) * c₂ * c₂))]⟩,
       ⟨3, 2, [(((c₁ * c₁)) / (c₂ * c₂ * c₂)), (((-(5 : K) * c₁ * c₁)) / ((2 : K) * c₂ * c₂ * c₂)), ((((19 : K) * c₁ * c₁)) / ((4 : K) * c₂ * c₂ * c₂))]⟩,
       ⟨3, 0, [(((-c₁)) / (c₂ * c₂)), ((((12 : K) * (v₂ : K) * c₁ * c₁ + (14 : K) * c₁ * c₁ + c₁ * s)) / ((4 : K) * c₂ * c₂)), (((-(88 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ - (184 : K) * (v₂ : K) * c₁ * c₁ * c₁ - (24 : K) * (v₂ : K) * c₁ * c₁ * s + (8 : K) * (v₂ : K) * c₁ * c₁ - (88 : K) * c₁ * c₁ * c₁ - (22 : K) * c₁ * c₁ * s - (12 : K) * c₁ * c₁ - c₁ * s * s + (4 : K) * c₁ * s - (8 : K) * c₁)) / ((16 : K) * c₂ * c₂))]⟩,
       ⟨3, 0, [(((-(4 : K) * c₁ * c₁ * s * s)) / (c₂ * c₂ * (((9 : K) * c₁ * (v₂ : K)) + ((9 : K) * c₁) - ((10 : K) * (s * s))))), ((((81 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s - (36 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s * s + (135 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s - (48 : K) * (v₂ : K) * c₁ * c₁ * c₁ * s * s * s * s - (156 : K) * (v₂ : K) * c₁ * c₁ * c₁ * s * s * s - (18 : K) * (v₂ : K) * c₁ * c₁ * c₁ * s * s - (36 : K) * c₁ * c₁ * c₁ * c₁ * s * s + (54 : K) * c₁ * c₁ * c₁ * c₁ * s - (48 : K) * c₁ * c₁ * c₁ * s * s * s * s - (156 : K) * c₁ * c₁ * c₁ * s * s * s - (18 : K) * c₁ * c₁ * c₁ * s * s - (80 : K) * c₁ * c₁ * s * s * s * s + (24 : K) * c₁ * c₁ * s * s * s)) / (c₂ * c₂ * (((9 : K) * c₁ * (v₂ : K)) + ((9 : K) * c₁) - ((10 : K) * (s * s))) * (((9 : K) * c₁ * (v₂ : K)) + ((9 : K) * c₁) - ((10 : K) * (s * s))))), (((-(3159 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (1296 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s + (1944 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s - (9720 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (1728 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s + (5184 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s + (12096 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (2916 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s - (6480 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s + (1944 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s - (9963 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (2304 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s + (6696 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s + (24624 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (7776 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s - (4224 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s * s * s * s * s * s - (11232 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s * s * s * s * s - (22536 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s * s * s * s + (4536 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s * s * s - (1944 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s * s - (9072 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (1944 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s - (3402 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (864 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s + (11880 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (6804 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s - (7488 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s * s * s * s * s * s - (23184 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s * s * s * s * s - (46872 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s * s * s * s + (4320 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s * s * s - (2592 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s * s - (960 : K) * (v₂ : K) * c₁ * c₁ * c₁ * s * s * s * s * s * s * s - (12336 : K) * (v₂ : K) * c₁ * c₁ * c₁ * s * s * s * s * s - (216 : K) * (v₂ : K) * c₁ * c₁ * c₁ * s * s * s * s + (2592 : K) * (v₂ : K) * c₁ * c₁ * c₁ * s * s * s - (3888 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (1944 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s + (288 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s - (1512 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s - (648 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (1944 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s - (3264 : K) * c₁ * c₁ * c₁ * c₁ * s * s * s * s * s * s - (11952 : K) * c₁ * c₁ * c₁ * c₁ * s * s * s * s * s - (24336 : K) * c₁ * c₁ * c₁ * c₁ * s * s * s * s - (216 : K) * c₁ * c₁ * c₁ * c₁ * s * s * s - (648 : K) * c₁ * c₁ * c₁ * c₁ * s * s - (960 : K) * c₁ * c₁ * c₁ * s * s * s * s * s * s * s - (12336 : K) * c₁ * c₁ * c₁ * s * s * s * s * s - (216 : K) * c₁ * c₁ * c₁ * s * s * s * s + (2592 : K) * c₁ * c₁ * c₁ * s * s * s - (3840 : K) * c₁ * c₁ * s * s * s * s * s * s + (1920 : K) * c₁ * c₁ * s * s * s * s * s - (576 : K) * c₁ * c₁ * s * s * s * s)) / ((4 : K) * c₂ * c₂ * (((9 : K) * c₁ * (v₂ : K)) + ((9 : K) * c₁) - ((10 : K) * (s * s))) * (((9 : K) * c₁ * (v₂ : K)) + ((9 : K) * c₁) - ((10 : K) * (s * s))) * (((9 : K) * c₁ * (v₂ : K)) + ((9 : K) * c₁) - ((10 : K) * (s * s)))))]⟩,
       ⟨3, 1, [(((-(3 : K) * c₁)) / ((2 : K) * c₂)), ((((24 : K) * (v₂ : K) * c₁ * c₁ * s - (18 : K) * (v₂ : K) * c₁ * c₁ + (24 : K) * c₁ * c₁ * s - (18 : K) * c₁ * c₁ + (3 : K) * c₁ * s * s)) / ((8 : K) * c₂ * s)), (((-(144 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * s * s + (144 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * s - (54 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ - (216 : K) * (v₂ : K) * c₁ * c₁ * c₁ * s * s + (288 : K) * (v₂ : K) * c₁ * c₁ * c₁ * s - (54 : K) * (v₂ : K) * c₁ * c₁ * c₁ - (36 : K) * (v₂ : K) * c₁ * c₁ * s * s * s + (42 : K) * (v₂ : K) * c₁ * c₁ * s * s + (108 : K) * (v₂ : K) * c₁ * c₁ * s - (72 : K) * c₁ * c₁ * c₁ * s * s + (144 : K) * c₁ * c₁ * c₁ * s - (36 : K) * c₁ * c₁ * s * s * s + (42 : K) * c₁ * c₁ * s * s + (108 : K) * c₁ * c₁ * s - (3 : K) * c₁ * s * s * s * s + (12 : K) * c₁ * s * s * s - (24 : K) * c₁ * s * s)) / ((32 : K) * c₂ * s * s))]⟩,
       ⟨3, 1, [((((6 : K) * c₁ * c₁ * c₁ * s * s)) / (c₂ * c₂ * c₂ * (((9 : K) * c₁ * (v₂ : K)) + ((9 : K) * c₁) - ((10 : K) * (s * s))))), (((-(324 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (243 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s - (540 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (405 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s + (504 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s * s * s * s + (441 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s * s * s + (54 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s * s - (216 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (162 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s + (504 : K) * c₁ * c₁ * c₁ * c₁ * s * s * s * s + (441 : K) * c₁ * c₁ * c₁ * c₁ * s * s * s + (54 : K) * c₁ * c₁ * c₁ * c₁ * s * s + (30 : K) * c₁ * c₁ * c₁ * s * s * s * s * s + (240 : K) * c₁ * c₁ * c₁ * s * s * s * s - (72 : K) * c₁ * c₁ * c₁ * s * s * s)) / ((2 : K) * c₂ * c₂ * c₂ * (((9 : K) * c₁ * (v₂ : K)) + ((9 : K) * c₁) - ((10 : K) * (s * s))) * (((9 : K) * c₁ * (v₂ : K)) + ((9 : K) * c₁) - ((10 : K) * (s * s))))), ((((21384 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s + (26244 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s + (9477 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (73872 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s + (90396 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s + (29160 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (68256 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s - (89424 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s - (41877 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s + (8748 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s + (101088 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s + (125388 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s + (29889 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (174528 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s - (232956 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s - (91368 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s + (23328 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s + (56352 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s * s * s + (75600 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s * s + (46089 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s - (7290 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s + (7776 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s + (66096 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s + (84564 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s + (10206 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (148608 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s - (204120 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s - (53865 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s + (20412 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s + (105024 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s * s * s + (154440 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s * s + (98388 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s - (324 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s + (11664 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s + (11520 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s * s * s * s * s * s * s + (30540 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s * s * s * s * s * s + (28908 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s * s * s * s * s - (3024 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s * s * s * s - (7776 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s * s * s + (17496 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s + (23328 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s - (42336 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s - (60588 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s - (4374 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s + (5832 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s + (48672 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s * s * s + (78840 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s * s + (52299 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s + (6966 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s + (3888 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s + (11520 : K) * c₁ * c₁ * c₁ * c₁ * s * s * s * s * s * s * s + (30540 : K) * c₁ * c₁ * c₁ * c₁ * s * s * s * s * s * s + (28908 : K) * c₁ * c₁ * c₁ * c₁ * s * s * s * s * s - (3024 : K) * c₁ * c₁ * c₁ * c₁ * s * s * s * s - (7776 : K) * c₁ * c₁ * c₁ * c₁ * s * s * s + (300 : K) * c₁ * c₁ * c₁ * s * s * s * s * s * s * s * s + (1200 : K) * c₁ * c₁ * c₁ * s * s * s * s * s * s * s + (13200 : K) * c₁ * c₁ * c₁ * s * s * s * s * s * s - (5760 : K) * c₁ * c₁ * c₁ * s * s * s * s * s + (1728 : K) * c₁ * c₁ * c₁ * s * s * s * s)) / ((8 : K) * c₂ * c₂ * c₂ * (((9 : K) * c₁ * (v₂ : K)) + ((9 : K) * c₁) - ((10 : K) * (s * s))) * (((9 : K) * c₁ * (v₂ : K)) + ((9 : K) * c₁) - ((10 : K) * (s * s))) * (((9 : K) * c₁ * (v₂ : K)) + ((9 : K) * c₁) - ((10 : K) * (s * s)))))]⟩,
       ⟨3, -1, [(((-(2 : K) * c₁ * c₁ * s * s)) / (c₂ * (((9 : K) * c₁ * (v₂ : K)) + ((9 : K) * c₁) - ((10 : K) * (s * s))))), ((((72 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s * s + (27 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s + (72 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s * s + (27 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s - (128 : K) * (v₂ : K) * c₁ * c₁ * c₁ * s * s * s * s - (105 : K) * (v₂ : K) * c₁ * c₁ * c₁ * s * s * s - (18 : K) * (v₂ : K) * c₁ * c₁ * c₁ * s * s - (88 : K) * c₁ * c₁ * c₁ * s * s * s * s - (105 : K) * c₁ * c₁ * c₁ * s * s * s - (18 : K) * c₁ * c₁ * c₁ * s * s + (10 : K) * c₁ * c₁ * s * s * s * s * s - (80 : K) * c₁ * c₁ * s * s * s * s + (24 : K) * c₁ * c₁ * s * s * s)) / ((2 : K) * c₂ * (((9 : K) * c₁ * (v₂ : K)) + ((9 : K) * c₁) - ((10 : K) * (s * s))) * (((9 : K) * c₁ * (v₂ : K)) + ((9 : K) * c₁) - ((10 : K) * (s * s))))), (((-(3888 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (1944 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s - (243 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (9720 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (4860 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s + (1944 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (13824 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s + (11988 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s + (4239 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (972 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s - (9720 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (7776 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s + (7533 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (23904 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s + (22572 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s - (1458 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (1944 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s - (12864 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s * s * s * s * s * s - (17184 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s * s * s * s * s - (13149 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s * s * s * s - (6750 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s * s * s - (1296 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s * s - (5832 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (8748 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s + (8262 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (9216 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s + (12420 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s - (16713 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (972 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s - (17248 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s * s * s * s * s * s - (31608 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s * s * s * s * s - (28188 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s * s * s * s - (17388 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s * s * s - (1296 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s * s - (80 : K) * (v₂ : K) * c₁ * c₁ * c₁ * s * s * s * s * s * s * s - (4820 : K) * (v₂ : K) * c₁ * c₁ * c₁ * s * s * s * s * s * s - (3276 : K) * (v₂ : K) * c₁ * c₁ * c₁ * s * s * s * s * s + (2592 : K) * (v₂ : K) * c₁ * c₁ * c₁ * s * s * s - (1944 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (3888 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s + (2916 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (864 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s + (1836 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s - (11016 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (4384 : K) * c₁ * c₁ * c₁ * c₁ * s * s * s * s * s * s - (14424 : K) * c₁ * c₁ * c₁ * c₁ * s * s * s * s * s - (15039 : K) * c₁ * c₁ * c₁ * c₁ * s * s * s * s - (10638 : K) * c₁ * c₁ * c₁ * c₁ * s * s * s + (320 : K) * c₁ * c₁ * c₁ * s * s * s * s * s * s * s - (1620 : K) * c₁ * c₁ * c₁ * s * s * s * s * s * s - (4236 : K) * c₁ * c₁ * c₁ * s * s * s * s * s + (2592 : K) * c₁ * c₁ * c₁ * s * s * s + (100 : K) * c₁ * c₁ * s * s * s * s * s * s * s * s + (1200 : K) * c₁ * c₁ * s * s * s * s * s * s * s - (4880 : K) * c₁ * c₁ * s * s * s * s * s * s + (1920 : K) * c₁ * c₁ * s * s * s * s * s - (576 : K) * c₁ * c₁ * s * s * s * s)) / ((8 : K) * c₂ * (((9 : K) * c₁ * (v₂ : K)) + ((9 : K) * c₁) - ((10 : K) * (s * s))) * (((9 : K) * c₁ * (v₂ : K)) + ((9 : K) * c₁) - ((10 : K) * (s * s))) * (((9 : K) * c₁ * (v₂ : K)) + ((9 : K) * c₁) - ((10 : K) * (s * s)))))]⟩,
       ⟨3, 1, [(((-(6 : K) * c₁ * c₁ * s * s)) / (c₂ * (((9 : K) * c₁ * (v₂ : K)) + ((9 : K) * c₁) - ((10 : K) * (s * s))))), (((-(108 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s * s + (81 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s - (324 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s * s + (81 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s - (24 : K) * (v₂ : K) * c₁ * c₁ * c₁ * s * s * s * s - (288 : K) * (v₂ : K) * c₁ * c₁ * c₁ * s * s * s - (54 : K) * (v₂ : K) * c₁ * c₁ * c₁ * s * s - (216 : K) * c₁ * c₁ * c₁ * c₁ * s * s - (24 : K) * c₁ * c₁ * c₁ * s * s * s * s - (288 : K) * c₁ * c₁ * c₁ * s * s * s - (54 : K) * c₁ * c₁ * c₁ * s * s - (240 : K) * c₁ * c₁ * s * s * s * s + (72 : K) * c₁ * c₁ * s * s * s)) / ((2 : K) * c₂ * (((9 : K) * c₁ * (v₂ : K)) + ((9 : K) * c₁) - ((10 : K) * (s * s))) * (((9 : K) * c₁ * (v₂ : K)) + ((9 : K) * c₁) - ((10 : K) * (s * s))))), (((-(1944 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s + (2916 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s - (729 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (13608 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s + (8748 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s + (5832 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (4320 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s - (3888 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s + (4212 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (2916 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s - (36936 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (2916 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s + (22599 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (4320 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s - (28512 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s - (27216 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (5832 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s - (9312 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s * s * s * s * s * s - (17856 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s * s * s * s * s - (51408 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s * s * s * s - (12960 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s * s * s - (1944 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s * s - (40824 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (20412 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s + (24786 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (38880 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s - (70308 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (2916 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s - (13344 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s * s * s * s * s * s - (37872 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s * s * s * s * s - (102816 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s * s * s * s - (40176 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s * s * s - (480 : K) * (v₂ : K) * c₁ * c₁ * c₁ * s * s * s * s * s * s * s + (9600 : K) * (v₂ : K) * c₁ * c₁ * c₁ * s * s * s * s * s * s - (14688 : K) * (v₂ : K) * c₁ * c₁ * c₁ * s * s * s * s * s - (4968 : K) * (v₂ : K) * c₁ * c₁ * c₁ * s * s * s * s + (7776 : K) * (v₂ : K) * c₁ * c₁ * c₁ * s * s * s - (15552 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (11664 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s + (8748 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (14256 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s - (38880 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (4032 : K) * c₁ * c₁ * c₁ * c₁ * s * s * s * s * s * s - (20016 : K) * c₁ * c₁ * c₁ * c₁ * s * s * s * s * s - (51408 : K) * c₁ * c₁ * c₁ * c₁ * s * s * s * s - (27216 : K) * c₁ * c₁ * c₁ * c₁ * s * s * s + (1944 : K) * c₁ * c₁ * c₁ * c₁ * s * s - (480 : K) * c₁ * c₁ * c₁ * s * s * s * s * s * s * s + (9600 : K) * c₁ * c₁ * c₁ * s * s * s * s * s * s - (14688 : K) * c₁ * c₁ * c₁ * s * s * s * s * s - (4968 : K) * c₁ * c₁ * c₁ * s * s * s * s + (7776 : K) * c₁ * c₁ * c₁ * s * s * s - (11520 : K) * c₁ * c₁ * s * s * s * s * s * s + (5760 : K) * c₁ * c₁ * s * s * s * s * s - (1728 : K) * c₁ * c₁ * s * s * s * s)) / ((8 : K) * c₂ * (((9 : K) * c₁ * (v₂ : K)) + ((9 : K) * c₁) - ((10 : K) * (s * s))) * (((9 : K) * c₁ * (v₂ : K)) + ((9 : K) * c₁) - ((10 : K) * (s * s))) * (((9 : K) * c₁ * (v₂ : K)) + ((9 : K) * c₁) - ((10 : K) * (s * s)))))]⟩,
       ⟨3, -1, [(((-(6 : K) * c₁ * s * s)) / ((((9 : K) * c₁ * (v₂ : K)) + ((9 : K) * c₁) - ((10 : K) * (s * s))))), ((((216 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * s * s + (81 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * s + (270 : K) * (v₂ : K) * c₁ * c₁ * c₁ * s * s - (81 : K) * (v₂ : K) * c₁ * c₁ * c₁ * s - (384 : K) * (v₂ : K) * c₁ * c₁ * s * s * s * s - (261 : K) * (v₂ : K) * c₁ * c₁ * s * s * s - (324 : K) * (v₂ : K) * c₁ * c₁ * s * s + (54 : K) * c₁ * c₁ * c₁ * s * s - (162 : K) * c₁ * c₁ * c₁ * s - (324 : K) * c₁ * c₁ * s * s * s * s - (81 : K) * c₁ * c₁ * s * s * s - (324 : K) * c₁ * c₁ * s * s - (30 : K) * c₁ * s * s * s * s * s + (60 : K) * c₁ * s * s * s * s + (72 : K) * c₁ * s * s * s)) / ((2 : K) * (((9 : K) * c₁ * (v₂ : K)) + ((9 : K) * c₁) - ((10 : K) * (s * s))) * (((9 : K) * c₁ * (v₂ : K)) + ((9 : K) * c₁) - ((10 : K) * (s * s))))), (((-(11664 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (5832 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s - (729 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (33048 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (4374 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s + (10206 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (41472 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s * s * s * s + (32076 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s * s * s + (30699 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s * s + (4374 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s - (40824 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s + (2916 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s + (31347 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (82944 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s * s * s * s + (29646 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s * s * s + (23328 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s * s - (38592 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * s * s * s * s * s * s - (40320 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * s * s * s * s * s - (89289 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * s * s * s * s - (50868 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * s * s * s - (14580 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * s * s - (29160 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (4374 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s + (29160 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (52272 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s * s * s * s - (22356 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s * s * s - (43821 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s * s - (13122 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s - (59424 : K) * (v₂ : K) * c₁ * c₁ * c₁ * s * s * s * s * s * s - (54000 : K) * (v₂ : K) * c₁ * c₁ * c₁ * s * s * s * s * s - (157788 : K) * (v₂ : K) * c₁ * c₁ * c₁ * s * s * s * s - (103356 : K) * (v₂ : K) * c₁ * c₁ * c₁ * s * s * s - (21384 : K) * (v₂ : K) * c₁ * c₁ * c₁ * s * s - (7920 : K) * (v₂ : K) * c₁ * c₁ * s * s * s * s * s * s * s + (19260 : K) * (v₂ : K) * c₁ * c₁ * s * s * s * s * s * s + (16812 : K) * (v₂ : K) * c₁ * c₁ * s * s * s * s * s - (4536 : K) * (v₂ : K) * c₁ * c₁ * s * s * s * s + (14256 : K) * (v₂ : K) * c₁ * c₁ * s * s * s - (9720 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (5832 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s + (8748 : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (10800 : K) * c₁ * c₁ * c₁ * c₁ * s * s * s * s - (19926 : K) * c₁ * c₁ * c₁ * c₁ * s * s * s - (36450 : K) * c₁ * c₁ * c₁ * c₁ * s * s - (8748 : K) * c₁ * c₁ * c₁ * c₁ * s - (23232 : K) * c₁ * c₁ * c₁ * s * s * s * s * s * s - (13680 : K) * c₁ * c₁ * c₁ * s * s * s * s * s - (68499 : K) * c₁ * c₁ * c₁ * s * s * s * s - (52488 : K) * c₁ * c₁ * c₁ * s * s * s - (6804 : K) * c₁ * c₁ * c₁ * s * s - (8520 : K) * c₁ * c₁ * s * s * s * s * s * s * s + (25860 : K) * c₁ * c₁ * s * s * s * s * s * s + (22572 : K) * c₁ * c₁ * s * s * s * s * s - (8856 : K) * c₁ * c₁ * s * s * s * s + (14256 : K) * c₁ * c₁ * s * s * s - (300 : K) * c₁ * s * s * s * s * s * s * s * s + (1800 : K) * c₁ * s * s * s * s * s * s * s + (3600 : K) * c₁ * s * s * s * s * s * s - (1440 : K) * c₁ * s * s * s * s * s - (1728 : K) * c₁ * s * s * s * s)) / ((8 : K) * (((9 : K) * c₁ * (v₂ : K)) + ((9 : K) * c₁) - ((10 : K) * (s * s))) * (((9 : K) * c₁ * (v₂ : K)) + ((9 : K) * c₁) - ((10 : K) * (s * s))) * (((9 : K) * c₁ * (v₂ : K)) + ((9 : K) * c₁) - ((10 : K) * (s * s)))))]⟩,
       ⟨3, 1, [((((6 : K) * c₁ * c₁ * c₁ * s * s)) / (c₂ * c₂ * c₂ * (((9 : K) * c₁ * (v₂ : K)) + ((9 : K) * c₁) - ((10 : K) * (s * s))))), (((-(216 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (81 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s - (324 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (81 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s + (384 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s * s * s * s + (261 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s * s * s + (54 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s * s - (108 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s + (384 : K) * c₁ * c₁ * c₁ * c₁ * s * s * s * s + (261 : K) * c₁ * c₁ * c₁ * c₁ * s * s * s + (54 : K) * c₁ * c₁ * c₁ * c₁ * s * s + (30 : K) * c₁ * c₁ * c₁ * s * s * s * s * s + (240 : K) * c₁ * c₁ * c₁ * s * s * s * s - (72 : K) * c₁ * c₁ * c₁ * s * s * s)) / ((2 : K) * c₂ * c₂ * c₂ * (((9 : K) * c₁ * (v₂ : K)) + ((9 : K) * c₁) - ((10 : K) * (s * s))) * (((9 : K) * c₁ * (v₂ : K)) + ((9 : K) * c₁) - ((10 : K) * (s * s))))), ((((11664 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s + (5832 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s + (729 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (36936 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s + (17496 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s - (5832 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (41472 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s - (32076 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s - (11259 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s + (2916 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s + (48600 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s + (29160 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s - (22599 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (94176 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s - (70632 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s + (5346 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s + (5832 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s + (38592 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s * s * s + (40320 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s * s + (33129 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s + (19278 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s + (3888 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s + (33048 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s + (29160 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s - (24786 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (68256 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s - (51516 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s + (47709 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s + (2916 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s + (67104 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s * s * s + (83880 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s * s + (67068 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s + (52812 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s + (3888 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s + (7920 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s * s * s * s * s * s * s + (19140 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s * s * s * s * s * s + (6588 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s * s * s * s * s + (1296 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s * s * s * s - (7776 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s * s * s + (9720 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s + (11664 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s - (8748 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (15552 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s - (12960 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s + (31104 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s + (28512 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s * s * s + (43560 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s * s + (33939 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s + (33534 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s + (7920 : K) * c₁ * c₁ * c₁ * c₁ * s * s * s * s * s * s * s + (19140 : K) * c₁ * c₁ * c₁ * c₁ * s * s * s * s * s * s + (6588 : K) * c₁ * c₁ * c₁ * c₁ * s * s * s * s * s + (1296 : K) * c₁ * c₁ * c₁ * c₁ * s * s * s * s - (7776 : K) * c₁ * c₁ * c₁ * c₁ * s * s * s + (300 : K) * c₁ * c₁ * c₁ * s * s * s * s * s * s * s * s + (1200 : K) * c₁ * c₁ * c₁ * s * s * s * s * s * s * s + (13200 : K) * c₁ * c₁ * c₁ * s * s * s * s * s * s - (5760 : K) * c₁ * c₁ * c₁ * s * s * s * s * s + (1728 : K) * c₁ * c₁ * c₁ * s * s * s * s)) / ((8 : K) * c₂ * c₂ * c₂ * (((9 : K) * c₁ * (v₂ : K)) + ((9 : K) * c₁) - ((10 : K) * (s * s))) * (((9 : K) * c₁ * (v₂ : K)) + ((9 : K) * c₁) - ((10 : K) * (s * s))) * (((9 : K) * c₁ * (v₂ : K)) + ((9 : K) * c₁) - ((10 : K) * (s * s)))))]⟩,
       ⟨3, -1, [((c₂) / ((2 : K))), (((-(8 : K) * (v₂ : K) * c₁ * c₂ * s + (6 : K) * (v₂ : K) * c₁ * c₂ - (4 : K) * c₁ * c₂ * s + (6 : K) * c₁ * c₂ + c₂ * s * s)) / ((8 : K) * s)), ((((48 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₂ * s * s - (48 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₂ * s + (18 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₂ + (40 : K) * (v₂ : K) * c₁ * c₁ * c₂ * s * s - (72 : K) * (v₂ : K) * c₁ * c₁ * c₂ * s + (18 : K) * (v₂ : K) * c₁ * c₁ * c₂ - (4 : K) * (v₂ : K) * c₁ * c₂ * s * s * s - (2 : K) * (v₂ : K) * c₁ * c₂ * s * s - (36 : K) * (v₂ : K) * c₁ * c₂ * s - (8 : K) * c₁ * c₁ * c₂ * s * s - (24 : K) * c₁ * c₁ * c₂ * s - (8 : K) * c₁ * c₂ * s * s * s - (2 : K) * c₁ * c₂ * s * s - (36 : K) * c₁ * c₂ * s - c₂ * s * s * s * s - (4 : K) * c₂ * s * s * s + (8 : K) * c₂ * s * s)) / ((32 : K) * s * s))]⟩,
       ⟨3, 1, [(((-(3 : K) * c₁)) / ((2 : K) * c₂)), ((((36 : K) * (v₂ : K) * c₁ * c₁ + (36 : K) * c₁ * c₁ + (3 : K) * c₁ * s)) / ((8 : K) * c₂)), (((-(264 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ - (480 : K) * (v₂ : K) * c₁ * c₁ * c₁ - (72 : K) * (v₂ : K) * c₁ * c₁ * s + (24 : K) * (v₂ : K) * c₁ * c₁ - (216 : K) * c₁ * c₁ * c₁ - (72 : K) * c₁ * c₁ * s + (24 : K) * c₁ * c₁ - (3 : K) * c₁ * s * s + (12 : K) * c₁ * s - (24 : K) * c₁)) / ((32 : K) * c₂))]⟩,
       ⟨3, -2, [(((c₂ * c₂ * c₂)) / (c₁ * c₁)), (((c₁ * c₂ * c₂ * c₂ * s + (3 : K) * c₁ * c₂ * c₂ * c₂ + (5 : K) * c₂ * c₂ * c₂ * s)) / ((2 : K) * s * c₁ * c₁)), ((((2 : K) * c₁ * c₁ * c₂ * c₂ * c₂ * s + c₁ * c₂ * c₂ * c₂ * s * s + (6 : K) * c₁ * c₂ * c₂ * c₂ + (6 : K) * c₂ * c₂ * c₂ * s)) / ((4 : K) * s * c₁ * c₁))]⟩,
       ⟨3, 0, [((((4 : K) * c₁ * s * s)) / ((((9 : K) * c₁ * (v₂ : K)) + ((9 : K) * c₁) - ((10 : K) * (s * s))))), ((((108 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * s * s - (81 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * s + (252 : K) * (v₂ : K) * c₁ * c₁ * c₁ * s * s - (135 : K) * (v₂ : K) * c₁ * c₁ * c₁ * s - (72 : K) * (v₂ : K) * c₁ * c₁ * s * s * s * s + (165 : K) * (v₂ : K) * c₁ * c₁ * s * s * s + (18 : K) * (v₂ : K) * c₁ * c₁ * s * s + (144 : K) * c₁ * c₁ * c₁ * s * s - (54 : K) * c₁ * c₁ * c₁ * s - (72 : K) * c₁ * c₁ * s * s * s * s + (165 : K) * c₁ * c₁ * s * s * s + (18 : K) * c₁ * c₁ * s * s - (10 : K) * c₁ * s * s * s * s * s + (80 : K) * c₁ * s * s * s * s - (24 : K) * c₁ * s * s * s)) / ((((9 : K) * c₁ * (v₂ : K)) + ((9 : K) * c₁) - ((10 : K) * (s * s))) * (((9 : K) * c₁ * (v₂ : K)) + ((9 : K) * c₁) - ((10 : K) * (s * s))))), ((((4536 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (8748 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s + (3159 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (24624 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (34020 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s + (9720 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (6624 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s * s * s * s + (21384 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s * s * s - (10233 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s * s + (2916 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s + (49248 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (45684 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s + (9963 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (24192 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s * s * s * s + (70092 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s * s * s - (18792 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s * s + (7776 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s + (4064 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * s * s * s * s * s * s - (7056 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * s * s * s * s * s + (29790 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * s * s * s * s - (6642 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * s * s * s + (1296 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * s * s + (42768 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (24300 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s + (3402 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (29952 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s * s * s * s + (73872 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s * s * s - (5805 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s * s + (6804 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s + (8768 : K) * (v₂ : K) * c₁ * c₁ * c₁ * s * s * s * s * s * s - (13752 : K) * (v₂ : K) * c₁ * c₁ * c₁ * s * s * s * s * s + (61110 : K) * (v₂ : K) * c₁ * c₁ * c₁ * s * s * s * s - (8532 : K) * (v₂ : K) * c₁ * c₁ * c₁ * s * s * s + (1296 : K) * (v₂ : K) * c₁ * c₁ * c₁ * s * s + (480 : K) * (v₂ : K) * c₁ * c₁ * s * s * s * s * s * s * s - (10360 : K) * (v₂ : K) * c₁ * c₁ * s * s * s * s * s * s + (15036 : K) * (v₂ : K) * c₁ * c₁ * s * s * s * s * s + (1440 : K) * (v₂ : K) * c₁ * c₁ * s * s * s * s - (2592 : K) * (v₂ : K) * c₁ * c₁ * s * s * s + (13608 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (3888 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s - (12384 : K) * c₁ * c₁ * c₁ * c₁ * s * s * s * s + (25164 : K) * c₁ * c₁ * c₁ * c₁ * s * s * s + (2754 : K) * c₁ * c₁ * c₁ * c₁ * s * s + (1944 : K) * c₁ * c₁ * c₁ * c₁ * s + (4704 : K) * c₁ * c₁ * c₁ * s * s * s * s * s * s - (6696 : K) * c₁ * c₁ * c₁ * s * s * s * s * s + (31320 : K) * c₁ * c₁ * c₁ * s * s * s * s - (1890 : K) * c₁ * c₁ * c₁ * s * s * s + (480 : K) * c₁ * c₁ * s * s * s * s * s * s * s - (10360 : K) * c₁ * c₁ * s * s * s * s * s * s + (15036 : K) * c₁ * c₁ * s * s * s * s * s + (1440 : K) * c₁ * c₁ * s * s * s * s - (2592 : K) * c₁ * c₁ * s * s * s - (400 : K) * c₁ * s * s * s * s * s * s * s + (3280 : K) * c₁ * s * s * s * s * s * s - (1920 : K) * c₁ * s * s * s * s * s + (576 : K) * c₁ * s * s * s * s)) / ((4 : K) * (((9 : K) * c₁ * (v₂ : K)) + ((9 : K) * c₁) - ((10 : K) * (s * s))) * (((9 : K) * c₁ * (v₂ : K)) + ((9 : K) * c₁) - ((10 : K) * (s * s))) * (((9 : K) * c₁ * (v₂ : K)) + ((9 : K) * c₁) - ((10 : K) * (s * s)))))]⟩,
       ⟨3, 0, [(1 : K), ((c₁) / ((2 : K))), (((-(2 : K) * c₁ * c₁ - (3 : K) * c₁ * s + (5 : K) * c₁)) / ((4 : K)))]⟩,
       ⟨3, 0, [(1 : K), (((c₁ * s + (3 : K) * c₁)) / ((2 : K) * s)), ((((2 : K) * c₁ * c₁ * s + c₁ * s * s - (5 : K) * c₁ * s - (9 : K) * c₁)) / ((4 : K) * s))]⟩,
       ⟨3, 0, [(1 : K), (((-c₁)) / ((2 : K))), (((-(2 : K) * c₁ * c₁ - c₁ * s + (5 : K) * c₁)) / ((4 : K)))]⟩,
       ⟨1, 0, [c₁]⟩,
       ⟨1, 0, [c₂]⟩,
       ⟨3, 0, [(1 : K), (((-(v₂ : K) * c₁ - c₁)) / ((2 : K))), ((((v₂ : K) * (v₂ : K) * c₁ * c₁ + (7 : K) * (v₂ : K) * c₁ * c₁ + (6 : K) * (v₂ : K) * c₁ * s - (10 : K) * (v₂ : K) * c₁ + (6 : K) * c₁ * c₁ + (6 : K) * c₁ * s - (10 : K) * c₁)) / ((8 : K)))]⟩,
       ⟨1, 0, [c₁]⟩,
       ⟨1, 0, [c₂]⟩,
       ⟨3, 0, [(1 : K), (((-(v₂ : K) * c₁ * s - (3 : K) * (v₂ : K) * c₁ - c₁ * s - (3 : K) * c₁)) / ((2 : K) * s)), ((((v₂ : K) * (v₂ : K) * c₁ * c₁ * s * s + (6 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * s + (9 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ - (v₂ : K) * c₁ * c₁ * s * s + (18 : K) * (v₂ : K) * c₁ * c₁ * s + (27 : K) * (v₂ : K) * c₁ * c₁ - (2 : K) * (v₂ : K) * c₁ * s * s * s + (10 : K) * (v₂ : K) * c₁ * s * s + (18 : K) * (v₂ : K) * c₁ * s - (2 : K) * c₁ * c₁ * s * s + (12 : K) * c₁ * c₁ * s + (18 : K) * c₁ * c₁ - (2 : K) * c₁ * s * s * s + (10 : K) * c₁ * s * s + (18 : K) * c₁ * s)) / ((8 : K) * s * s))]⟩,
       ⟨1, 0, [c₁]⟩,
       ⟨3, 0, [c₂, (((-(v₂ : K) * c₁ * c₂)) / ((2 : K))), ((((v₂ : K) * (v₂ : K) * c₁ * c₁ * c₂ - (5 : K) * (v₂ : K) * c₁ * c₁ * c₂ - (2 : K) * (v₂ : K) * c₁ * c₂ * s + (10 : K) * (v₂ : K) * c₁ * c₂)) / ((8 : K)))]⟩,
       ⟨3, 0, [(1 : K), ((((v₂ : K) * c₁ + c₁)) / ((2 : K))), ((((v₂ : K) * (v₂ : K) * c₁ * c₁ + (7 : K) * (v₂ : K) * c₁ * c₁ + (2 : K) * (v₂ : K) * c₁ * s - (10 : K) * (v₂ : K) * c₁ + (6 : K) * c₁ * c₁ + (2 : K) * c₁ * s - (10 : K) * c₁)) / ((8 : K)))]⟩,
       ⟨1, 2, [(((-(3 : K) * c₁ * c₁)) / (c₂ * c₂))]⟩,
       ⟨3, 0, [(1 : K), ((((v₂ : K) * c₁ * s + (3 : K) * (v₂ : K) * c₁ + c₁ * s + (3 : K) * c₁)) / ((2 : K) * s)), ((((v₂ : K) * (v₂ : K) * c₁ * c₁ * s * s + (6 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * s + (9 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ + (3 : K) * (v₂ : K) * c₁ * c₁ * s * s + (12 : K) * (v₂ : K) * c₁ * c₁ * s + (9 : K) * (v₂ : K) * c₁ * c₁ + (2 : K) * (v₂ : K) * c₁ * s * s * s - (10 : K) * (v₂ : K) * c₁ * s * s - (18 : K) * (v₂ : K) * c₁ * s + (2 : K) * c₁ * c₁ * s * s + (6 : K) * c₁ * c₁ * s + (2 : K) * c₁ * s * s * s - (10 : K) * c₁ * s * s - (18 : K) * c₁ * s)) / ((8 : K) * s * s))]⟩,
       ⟨3, 1, [((((3 : K) * c₁)) / ((2 : K) * c₂)), (((-(30 : K) * (v₂ : K) * c₁ * c₁ * s + (18 : K) * (v₂ : K) * c₁ * c₁ - (30 : K) * c₁ * c₁ * s + (18 : K) * c₁ * c₁ - (3 : K) * c₁ * s * s)) / ((8 : K) * c₂ * s)), ((((198 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * s * s - (180 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * s + (54 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ + (354 : K) * (v₂ : K) * c₁ * c₁ * c₁ * s * s - (360 : K) * (v₂ : K) * c₁ * c₁ * c₁ * s + (54 : K) * (v₂ : K) * c₁ * c₁ * c₁ + (78 : K) * (v₂ : K) * c₁ * c₁ * s * s * s - (102 : K) * (v₂ : K) * c₁ * c₁ * s * s - (108 : K) * (v₂ : K) * c₁ * c₁ * s + (156 : K) * c₁ * c₁ * c₁ * s * s - (180 : K) * c₁ * c₁ * c₁ * s + (78 : K) * c₁ * c₁ * s * s * s - (102 : K) * c₁ * c₁ * s * s - (108 : K) * c₁ * c₁ * s + (3 : K) * c₁ * s * s * s * s - (12 : K) * c₁ * s * s * s + (24 : K) * c₁ * s * s)) / ((32 : K) * c₂ * s * s))]⟩,
       ⟨1, 2, [(((c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂))]⟩,
       ⟨3, 0, [(1 : K)]⟩,
       ⟨3, 0, [(((-(4 : K) * c₁ * c₁ * s * s)) / (c₂ * c₂ * (((9 : K) * c₁ * (v₂ : K)) + ((9 : K) * c₁) - ((10 : K) * (s * s))))), (((-(18 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s * s + (81 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s - (72 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s * s + (135 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s - (28 : K) * (v₂ : K) * c₁ * c₁ * c₁ * s * s * s * s - (156 : K) * (v₂ : K) * c₁ * c₁ * c₁ * s * s * s - (18 : K) * (v₂ : K) * c₁ * c₁ * c₁ * s * s - (54 : K) * c₁ * c₁ * c₁ * c₁ * s * s + (54 : K) * c₁ * c₁ * c₁ * c₁ * s - (28 : K) * c₁ * c₁ * c₁ * s * s * s * s - (156 : K) * c₁ * c₁ * c₁ * s * s * s - (18 : K) * c₁ * c₁ * c₁ * s * s - (80 : K) * c₁ * c₁ * s * s * s * s + (24 : K) * c₁ * c₁ * s * s * s)) / (c₂ * c₂ * (((9 : K) * c₁ * (v₂ : K)) + ((9 : K) * c₁) - ((10 : K) * (s * s))) * (((9 : K) * c₁ * (v₂ : K)) + ((9 : K) * c₁) - ((10 : K) * (s * s))))), (((-(162 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s + (1458 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s - (3159 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (3402 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s + (7290 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s - (9720 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (1224 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s + (432 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s + (13392 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (2916 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s - (11826 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s + (9234 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s - (9963 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (3312 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s - (7020 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s + (28512 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (7776 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s - (3464 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s * s * s * s * s * s - (7392 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s * s * s * s * s - (27216 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s * s * s * s + (4968 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s * s * s - (1944 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s * s - (14094 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s + (2430 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s - (3402 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (4392 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s - (13176 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s + (15768 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (6804 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s - (6968 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s * s * s * s * s * s - (15504 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s * s * s * s * s - (56232 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s * s * s * s + (5184 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s * s * s - (2592 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s * s - (1360 : K) * (v₂ : K) * c₁ * c₁ * c₁ * s * s * s * s * s * s * s + (3600 : K) * (v₂ : K) * c₁ * c₁ * c₁ * s * s * s * s * s * s - (12816 : K) * (v₂ : K) * c₁ * c₁ * c₁ * s * s * s * s * s - (216 : K) * (v₂ : K) * c₁ * c₁ * c₁ * s * s * s * s + (2592 : K) * (v₂ : K) * c₁ * c₁ * c₁ * s * s * s - (5508 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (972 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s + (2304 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s - (5724 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s + (648 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (1944 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s - (3504 : K) * c₁ * c₁ * c₁ * c₁ * s * s * s * s * s * s - (8112 : K) * c₁ * c₁ * c₁ * c₁ * s * s * s * s * s - (29016 : K) * c₁ * c₁ * c₁ * c₁ * s * s * s * s + (216 : K) * c₁ * c₁ * c₁ * c₁ * s * s * s - (648 : K) * c₁ * c₁ * c₁ * c₁ * s * s - (1360 : K) * c₁ * c₁ * c₁ * s * s * s * s * s * s * s + (3600 : K) * c₁ * c₁ * c₁ * s * s * s * s * s * s - (12816 : K) * c₁ * c₁ * c₁ * s * s * s * s * s - (216 : K) * c₁ * c₁ * c₁ * s * s * s * s + (2592 : K) * c₁ * c₁ * c₁ * s * s * s - (3840 : K) * c₁ * c₁ * s * s * s * s * s * s + (1920 : K) * c₁ * c₁ * s * s * s * s * s - (576 : K) * c₁ * c₁ * s * s * s * s)) / ((4 : K) * c₂ * c₂ * (((9 : K) * c₁ * (v₂ : K)) + ((9 : K) * c₁) - ((10 : K) * (s * s))) * (((9 : K) * c₁ * (v₂ : K)) + ((9 : K) * c₁) - ((10 : K) * (s * s))) * (((9 : K) * c₁ * (v₂ : K)) + ((9 : K) * c₁) - ((10 : K) * (s * s)))))]⟩,
       ⟨3, 0, [((((4 : K) * c₁ * c₁ * c₁ * s * s)) / (c₂ * c₂ * c₂ * (((9 : K) * c₁ * (v₂ : K)) + ((9 : K) * c₁) - ((10 : K) * (s * s))))), (((-(126 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (81 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s - (216 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (135 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s + (188 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s * s * s * s + (147 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s * s * s + (18 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s * s - (90 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (54 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s + (188 : K) * c₁ * c₁ * c₁ * c₁ * s * s * s * s + (147 : K) * c₁ * c₁ * c₁ * c₁ * s * s * s + (18 : K) * c₁ * c₁ * c₁ * c₁ * s * s + (10 : K) * c₁ * c₁ * c₁ * s * s * s * s * s + (80 : K) * c₁ * c₁ * c₁ * s * s * s * s - (24 : K) * c₁ * c₁ * c₁ * s * s * s)) / (c₂ * c₂ * c₂ * (((9 : K) * c₁ * (v₂ : K)) + ((9 : K) * c₁) - ((10 : K) * (s * s))) * (((9 : K) * c₁ * (v₂ : K)) + ((9 : K) * c₁) - ((10 : K) * (s * s))))), ((((9234 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s + (10206 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s + (3159 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (31590 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s + (35478 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s + (9720 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (28296 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s - (34398 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s - (12663 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s + (2916 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s + (41958 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s + (49086 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s + (9963 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (72288 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s - (90882 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s - (26568 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s + (7776 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s + (22344 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s * s * s + (28680 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s * s + (10683 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s - (1998 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s + (2592 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s + (26082 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s + (32562 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s + (3402 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (61128 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s - (80730 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s - (14067 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s + (6804 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s + (41128 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s * s * s + (58440 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s * s + (23436 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s + (756 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s + (3888 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s + (3640 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s * s * s * s * s * s * s + (13780 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s * s * s * s * s * s + (9156 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s * s * s * s * s - (1008 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s * s * s * s - (2592 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s * s * s + (6480 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s + (8748 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s - (17136 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s - (24246 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s - (162 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s + (1944 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s + (18784 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s * s * s + (29760 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s * s + (12753 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s + (2754 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s + (1296 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s + (3640 : K) * c₁ * c₁ * c₁ * c₁ * s * s * s * s * s * s * s + (13780 : K) * c₁ * c₁ * c₁ * c₁ * s * s * s * s * s * s + (9156 : K) * c₁ * c₁ * c₁ * c₁ * s * s * s * s * s - (1008 : K) * c₁ * c₁ * c₁ * c₁ * s * s * s * s - (2592 : K) * c₁ * c₁ * c₁ * c₁ * s * s * s + (100 : K) * c₁ * c₁ * c₁ * s * s * s * s * s * s * s * s + (400 : K) * c₁ * c₁ * c₁ * s * s * s * s * s * s * s + (4400 : K) * c₁ * c₁ * c₁ * s * s * s * s * s * s - (1920 : K) * c₁ * c₁ * c₁ * s * s * s * s * s + (576 : K) * c₁ * c₁ * c₁ * s * s * s * s)) / ((4 : K) * c₂ * c₂ * c₂ * (((9 : K) * c₁ * (v₂ : K)) + ((9 : K) * c₁) - ((10 : K) * (s * s))) * (((9 : K) * c₁ * (v₂ : K)) + ((9 : K) * c₁) - ((10 : K) * (s * s))) * (((9 : K) * c₁ * (v₂ : K)) + ((9 : K) * c₁) - ((10 : K) * (s * s)))))]⟩,
       ⟨1, 0, [(((-(9 : K) * (v₂ : K) * c₁ * c₁ * c₁ - (9 : K) * c₁ * c₁ * c₁ + (6 : K) * c₁ * c₁ * s * s)) / (c₂ * c₂ * (((9 : K) * c₁ * (v₂ : K)) + ((9 : K) * c₁) - ((10 : K) * (s * s)))))]⟩,
       ⟨3, 0, [(((-(4 : K) * c₁ * c₁ * c₁ * s * s)) / (c₂ * c₂ * c₂ * (((9 : K) * c₁ * (v₂ : K)) + ((9 : K) * c₁) - ((10 : K) * (s * s))))), ((((126 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s + (81 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s + (216 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s + (135 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s - (188 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s * s * s * s - (147 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s * s * s - (18 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s * s + (90 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s + (54 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s - (188 : K) * c₁ * c₁ * c₁ * c₁ * s * s * s * s - (147 : K) * c₁ * c₁ * c₁ * c₁ * s * s * s - (18 : K) * c₁ * c₁ * c₁ * c₁ * s * s - (10 : K) * c₁ * c₁ * c₁ * s * s * s * s * s - (80 : K) * c₁ * c₁ * c₁ * s * s * s * s + (24 : K) * c₁ * c₁ * c₁ * s * s * s)) / (c₂ * c₂ * c₂ * (((9 : K) * c₁ * (v₂ : K)) + ((9 : K) * c₁) - ((10 : K) * (s * s))) * (((9 : K) * c₁ * (v₂ : K)) + ((9 : K) * c₁) - ((10 : K) * (s * s))))), (((-(9234 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (10206 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s - (3159 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (31590 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (35478 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s - (9720 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (28296 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s + (34398 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s + (12663 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (2916 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s - (41958 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (49086 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s - (9963 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (72288 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s + (90882 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s + (26568 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (7776 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s - (22344 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s * s * s - (28680 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s * s - (10683 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s + (1998 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s - (2592 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (26082 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (32562 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s - (3402 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (61128 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s + (80730 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s + (14067 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (6804 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s - (41128 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s * s * s - (58440 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s * s - (23436 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s - (756 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s - (3888 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (3640 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s * s * s * s * s * s * s - (13780 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s * s * s * s * s * s - (9156 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s * s * s * s * s + (1008 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s * s * s * s + (2592 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s * s * s - (6480 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (8748 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s + (17136 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s + (24246 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s + (162 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (1944 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s - (18784 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s * s * s - (29760 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s * s - (12753 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s - (2754 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s - (1296 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (3640 : K) * c₁ * c₁ * c₁ * c₁ * s * s * s * s * s * s * s - (13780 : K) * c₁ * c₁ * c₁ * c₁ * s * s * s * s * s * s - (9156 : K) * c₁ * c₁ * c₁ * c₁ * s * s * s * s * s + (1008 : K) * c₁ * c₁ * c₁ * c₁ * s * s * s * s + (2592 : K) * c₁ * c₁ * c₁ * c₁ * s * s * s - (100 : K) * c₁ * c₁ * c₁ * s * s * s * s * s * s * s * s - (400 : K) * c₁ * c₁ * c₁ * s * s * s * s * s * s * s - (4400 : K) * c₁ * c₁ * c₁ * s * s * s * s * s * s + (1920 : K) * c₁ * c₁ * c₁ * s * s * s * s * s - (576 : K) * c₁ * c₁ * c₁ * s * s * s * s)) / ((4 : K) * c₂ * c₂ * c₂ * (((9 : K) * c₁ * (v₂ : K)) + ((9 : K) * c₁) - ((10 : K) * (s * s))) * (((9 : K) * c₁ * (v₂ : K)) + ((9 : K) * c₁) - ((10 : K) * (s * s))) * (((9 : K) * c₁ * (v₂ : K)) + ((9 : K) * c₁) - ((10 : K) * (s * s)))))]⟩,
       ⟨1, 2, [(((-(12 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s)) / (c₂ * c₂ * c₂ * c₂ * c₂ * (((9 : K) * c₁ * (v₂ : K)) + ((9 : K) * c₁) - ((10 : K) * (s * s)))))]⟩,
       ⟨1, 2, [(((-(12 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s)) / (c₂ * c₂ * c₂ * c₂ * c₂ * (((9 : K) * c₁ * (v₂ : K)) + ((9 : K) * c₁) - ((10 : K) * (s * s)))))]⟩,
       ⟨1, 3, [((((3 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (9 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s + (3 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (9 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s)) / ((2 : K) * c₂ * c₂ * c₂ * c₂ * (((9 : K) * c₁ * (v₂ : K)) + ((9 : K) * c₁) - ((10 : K) * (s * s)))))]⟩,
       ⟨3, 1, [((((6 : K) * c₁ * c₁ * c₁ * s * s)) / (c₂ * c₂ * c₂ * (((9 : K) * c₁ * (v₂ : K)) + ((9 : K) * c₁) - ((10 : K) * (s * s))))), (((-(270 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (243 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s - (432 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (405 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s + (444 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s * s * s * s + (441 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s * s * s + (54 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s * s - (162 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (162 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s + (444 : K) * c₁ * c₁ * c₁ * c₁ * s * s * s * s + (441 : K) * c₁ * c₁ * c₁ * c₁ * s * s * s + (54 : K) * c₁ * c₁ * c₁ * c₁ * s * s + (30 : K) * c₁ * c₁ * c₁ * s * s * s * s * s + (240 : K) * c₁ * c₁ * c₁ * s * s * s * s - (72 : K) * c₁ * c₁ * c₁ * s * s * s)) / ((2 : K) * c₂ * c₂ * c₂ * (((9 : K) * c₁ * (v₂ : K)) + ((9 : K) * c₁) - ((10 : K) * (s * s))) * (((9 : K) * c₁ * (v₂ : K)) + ((9 : K) * c₁) - ((10 : K) * (s * s))))), ((((16038 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s + (21870 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s + (9477 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (56862 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s + (74358 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s + (29160 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (53784 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s - (75654 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s - (45765 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s + (8748 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s + (82134 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s + (103518 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s + (29889 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (138672 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s - (193266 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s - (103032 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s + (23328 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s + (46872 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s * s * s + (65160 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s * s + (60129 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s - (8586 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s + (7776 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s + (57834 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s + (71442 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s + (10206 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (120312 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s - (166050 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s - (65529 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s + (20412 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s + (89064 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s * s * s + (133560 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s * s + (126468 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s - (2916 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s + (11664 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s + (12120 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s * s * s * s * s * s * s + (19740 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s * s * s * s * s * s + (30348 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s * s * s * s * s - (3024 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s * s * s * s - (7776 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s * s * s + (16524 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s + (20412 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s - (35424 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s - (48438 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s - (8262 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s + (5832 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s + (42192 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s * s * s + (68400 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s * s + (66339 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s + (5670 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s + (3888 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s + (12120 : K) * c₁ * c₁ * c₁ * c₁ * s * s * s * s * s * s * s + (19740 : K) * c₁ * c₁ * c₁ * c₁ * s * s * s * s * s * s + (30348 : K) * c₁ * c₁ * c₁ * c₁ * s * s * s * s * s - (3024 : K) * c₁ * c₁ * c₁ * c₁ * s * s * s * s - (7776 : K) * c₁ * c₁ * c₁ * c₁ * s * s * s + (300 : K) * c₁ * c₁ * c₁ * s * s * s * s * s * s * s * s + (1200 : K) * c₁ * c₁ * c₁ * s * s * s * s * s * s * s + (13200 : K) * c₁ * c₁ * c₁ * s * s * s * s * s * s - (5760 : K) * c₁ * c₁ * c₁ * s * s * s * s * s + (1728 : K) * c₁ * c₁ * c₁ * s * s * s * s)) / ((8 : K) * c₂ * c₂ * c₂ * (((9 : K) * c₁ * (v₂ : K)) + ((9 : K) * c₁) - ((10 : K) * (s * s))) * (((9 : K) * c₁ * (v₂ : K)) + ((9 : K) * c₁) - ((10 : K) * (s * s))) * (((9 : K) * c₁ * (v₂ : K)) + ((9 : K) * c₁) - ((10 : K) * (s * s)))))]⟩,
       ⟨1, 3, [((((3 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (9 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s + (3 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (9 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s)) / ((2 : K) * c₂ * c₂ * c₂ * (((9 : K) * c₁ * (v₂ : K)) + ((9 : K) * c₁) - ((10 : K) * (s * s)))))]⟩,
       ⟨1, 0, [(-(1 : K))]⟩,
       ⟨1, 1, [((((v₂ : K) * c₁ * c₂ * s - (3 : K) * (v₂ : K) * c₁ * c₂ + c₁ * c₂ * s - (3 : K) * c₁ * c₂)) / ((8 : K) * s))]⟩,
       ⟨1, 1, [((((v₂ : K) * c₂ * c₂ * s - (3 : K) * (v₂ : K) * c₂ * c₂ + c₂ * c₂ * s - (3 : K) * c₂ * c₂)) / ((8 : K) * s))]⟩,
       ⟨1, 0, [(-(1 : K))]⟩,
       ⟨1, -1, [((((8 : K) * s)) / (((v₂ : K) + (1 : K)) * c₁ * c₂ * (s - (3 : K))))]⟩,
       ⟨1, -1, [((((8 : K) * s)) / (((v₂ : K) + (1 : K)) * c₂ * c₂ * (s - (3 : K))))]⟩,
       ⟨⟨1, 0, [(-(1 : K))]⟩, ⟨1, -2, [((((4 : K) * s)) / (((v₂ : K) + (1 : K)) * c₁ * (s - (3 : K))))]⟩, ⟨1, 2, [((((3 : K) * c₁)) / (c₂ * c₂))]⟩, ⟨1, 0, [(((-(12 : K) * s)) / (((v₂ : K) + (1 : K)) * c₂ * c₂ * (s - (3 : K))))]⟩⟩,
       ⟨⟨1, 0, [(-(1 : K))]⟩, ⟨1, -3, [(((-(8 : K) * c₂ * s)) / (((v₂ : K) + (1 : K)) * c₁ * c₁ * (s - (3 : K))))]⟩, ⟨1, 2, [(((c₁ * c₁)) / (c₂ * c₂ * c₂))]⟩, ⟨1, -1, [((((8 : K) * s)) / (((v₂ : K) + (1 : K)) * c₂ * c₂ * (s - (3 : K))))]⟩⟩,
       ⟨⟨1, 1, [((((v₂ : K) * c₁ * c₂ * s - (3 : K) * (v₂ : K) * c₁ * c₂ + c₁ * c₂ * s - (3 : K) * c₁ * c₂)) / ((8 : K) * s))]⟩, ⟨1, 1, [((((v₂ : K) * c₁ * c₁ * c₂ * s * s - (3 : K) * (v₂ : K) * c₁ * c₁ * c₂ * s + c₁ * c₁ * c₂ * s * s - (3 : K) * c₁ * c₁ * c₂ * s)) / ((2 : K) * (((9 : K) * c₁ * (v₂ : K)) + ((9 : K) * c₁) - ((10 : K) * (s * s)))))]⟩, ⟨1, 1, [(((-(v₂ : K) * c₁ * s + (3 : K) * (v₂ : K) * c₁ - c₁ * s + (3 : K) * c₁)) / ((8 : K) * s))]⟩, ⟨1, 1, [(((-(v₂ : K) * c₁ * c₁ * s * s + (3 : K) * (v₂ : K) * c₁ * c₁ * s - c₁ * c₁ * s * s + (3 : K) * c₁ * c₁ * s)) / ((2 : K) * (((9 : K) * c₁ * (v₂ : K)) + ((9 : K) * c₁) - ((10 : K) * (s * s)))))]⟩⟩⟩ := by
  dsimp (config := { zeta := true, beta := true, iota := true, proj := true }) only [B1StepStgCond]
  try generalize h__d2 : (((2 : K) * c₁ * (s * s) * (v₂ : K)) + ((2 : K) * c₁ * (s * s)) + ((3 : K) * c₁ * s * (v₂ : K)) + ((3 : K) * c₁ * s) + ((18 : K) * c₁ * (v₂ : K)) + ((18 : K) * c₁) + ((3 : K) * (s * s)) - ((24 : K) * s)) = d__2 at *
  try generalize h__d5 : (((9 : K) * c₁ * (v₂ : K)) + ((9 : K) * c₁) - ((10 : K) * (s * s))) = d__5 at *
  try generalize h__d4 : (((3 : K) * c₁ * (v₂ : K)) + ((3 : K) * c₁) - ((2 : K) * (s * s))) = d__4 at *
  try generalize h__d3 : (((2 : K) * s) - (3 : K)) = d__3 at *
  try generalize h__d1 : ((v₂ : K) + (1 : K)) = d__1 at *
  try generalize h__d6 : (s - (3 : K)) = d__6 at *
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
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-6 : K) ≠ 0)) hc1) hs) hs) (hs_nz4))⟩, by b1_jp,
      (by b1_om), by b1_jp⟩,
     ⟨⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (6 : K) ≠ 0)) hs) hs) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2) hs_nz4)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (6 : K) ≠ 0)) hs) hs) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2) hs_nz4)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (6 : K) ≠ 0)) hs) hs) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2) hs_nz4)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero ((by norm_num : (-3 : K) ≠ 0)) hc1) (mul_ne_zero ((by norm_num : (2 : K) ≠ 0)) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero ((by norm_num : (-3 : K) ≠ 0)) hc1) (mul_ne_zero ((by norm_num : (2 : K) ≠ 0)) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      by b1_jp,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-4 : K) ≠ 0)) hc1) hc1) hs) hs) (mul_ne_zero (mul_ne_zero (hc2) hc2) hs_nz4)), by b1_om, by b1_om, by b1_eq⟩⟩,
     ⟨by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev⟩,
     ⟨by b1_jp, (by b1_om), by b1_jp, by b1_jp,
      by b1_jp, (by b1_om), by b1_jp,
      by b1_jp, by b1_jp, ⟨by b1_om, by b1_om, by b1_om, by b1_zto, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-3 : K) ≠ 0)) hc1) hc1) hs_nz3) (mul_ne_zero (mul_ne_zero (hc2) hc2) hs_nz4))⟩, by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_zto, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (3 : K) ≠ 0)) hv_nz1) hs) hc1) hc1) hc1) hc1) hc1) hc1) hs_nz5) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (2 : K) ≠ 0)) hc2) hc2) hc2) hc2) hs_nz4))⟩, by b1_jp,
      (by b1_om), by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_zto, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (3 : K) ≠ 0)) hv_nz1) hs) hc1) hc1) hc1) hc1) hc1) hs_nz5) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (2 : K) ≠ 0)) hc2) hc2) hc2) hs_nz4))⟩, by b1_jp⟩,
     ⟨⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (12 : K) ≠ 0)) hs) hs) hc1) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2) hc2) hc2) hs_nz4)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (12 : K) ≠ 0)) hs) hs) hc1) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2) hc2) hc2) hs_nz4)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (12 : K) ≠ 0)) hs) hs) hc1) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2) hc2) hc2) hs_nz4)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (by norm_num : (-1 : K) ≠ 0), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hv_nz1) hc1) hc2) hs_nz5) (mul_ne_zero ((by norm_num : (8 : K) ≠ 0)) hs)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hv_nz1) hc2) hc2) hs_nz5) (mul_ne_zero ((by norm_num : (8 : K) ≠ 0)) hs)), by b1_om, by b1_om, by b1_eq⟩,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp⟩⟩

set_option linter.unusedVariables false in
set_option maxHeartbeats 2400000 in
private theorem c1b_D1_Bm_sub_L3_cond {K : Type u} [Field K] [CharZero K]
    (v₁ v₂ v₃ : ℤ) {c₁ c₂ s : K}
    (hc1 : c₁ ≠ 0) (hc2 : c₂ ≠ 0) (hs : s ≠ 0)
    (hv1 : v₁ = -v₂ - 2)
    (hv2 : v₂ ≤ -2)
    (hv3 : v₃ = -v₂ - 1)
    (hv_nz1 : ((v₂ : K) + (1 : K)) ≠ 0)
    (hs_nz1 : (((2 : K) * c₁ * (s * s) * (v₂ : K)) + ((2 : K) * c₁ * (s * s)) + ((3 : K) * c₁ * s * (v₂ : K)) + ((3 : K) * c₁ * s) + ((18 : K) * c₁ * (v₂ : K)) + ((18 : K) * c₁) + ((3 : K) * (s * s)) - ((24 : K) * s)) ≠ 0)
    (hs_nz2 : (((2 : K) * s) - (3 : K)) ≠ 0)
    (hs_nz3 : (((3 : K) * c₁ * (v₂ : K)) + ((3 : K) * c₁) - ((2 : K) * (s * s))) ≠ 0)
    (hs_nz4 : (((9 : K) * c₁ * (v₂ : K)) + ((9 : K) * c₁) - ((10 : K) * (s * s))) ≠ 0)
    (hs_nz5 : (s - (3 : K)) ≠ 0) :
    B1StepStgCond ⟨.XE (.TL), .XR, .XE (.TL), .XL, .XL, .XE (.TR), .XL, .XL, .XE (.TL), .XE (.TE 0), .XL, .XR, .XE (.TR), .XR, .XE (.TE 0), .XR⟩ (-v₂ - 2) (v₂) (-v₂ - 1) (c₁) c₂
      ⟨(-v₃), (v₁ - v₃ + 1), (-v₂), (v₁ - v₂)⟩ ⟨(-v₃), (2 * v₁ - 2 * v₃ + 2), (-v₂), (2 * v₁ - v₂ - v₃ + 1)⟩ ⟨(v₂ - v₃ + 1), (v₂ + 1), 1, v₃⟩
      ⟨⟨1, 0, [(((-(1 : K))) / ((2 : K)))]⟩, ⟨1, 0, [((c₁) / ((3 : K)))]⟩, ⟨1, 0, [(((1 : K)) / (c₂))]⟩, ⟨1, 0, [(((-(2 : K) * c₁)) / ((3 : K) * c₂))]⟩⟩
      ⟨⟨1, 0, [(-(1 : K))]⟩, ⟨1, -1, [(((-(3 : K) * c₁)) / ((8 : K) * s))]⟩, ⟨1, 1, [((((9 : K) * (v₂ : K) * c₁ + (9 : K) * c₁ - (10 : K) * s * s)) / ((6 : K) * c₂ * s))]⟩, ⟨1, 0, [((((9 : K) * (v₂ : K) * c₁ * c₁ + (9 : K) * c₁ * c₁ - (10 : K) * c₁ * s * s)) / ((16 : K) * c₂ * s * s))]⟩⟩
      ⟨⟨1, 1, [((((v₂ : K) * c₁ * c₂ * s - (3 : K) * (v₂ : K) * c₁ * c₂ + c₁ * c₂ * s - (3 : K) * c₁ * c₂)) / ((8 : K) * s))]⟩, ⟨1, 1, [((((v₂ : K) * c₁ * c₁ * c₂ * s * s - (3 : K) * (v₂ : K) * c₁ * c₁ * c₂ * s + c₁ * c₁ * c₂ * s * s - (3 : K) * c₁ * c₁ * c₂ * s)) / ((2 : K) * (((9 : K) * c₁ * (v₂ : K)) + ((9 : K) * c₁) - ((10 : K) * (s * s)))))]⟩, ⟨1, 1, [(((-(v₂ : K) * c₁ * s + (3 : K) * (v₂ : K) * c₁ - c₁ * s + (3 : K) * c₁)) / ((8 : K) * s))]⟩, ⟨1, 1, [(((-(v₂ : K) * c₁ * c₁ * s * s + (3 : K) * (v₂ : K) * c₁ * c₁ * s - c₁ * c₁ * s * s + (3 : K) * c₁ * c₁ * s)) / ((2 : K) * (((9 : K) * c₁ * (v₂ : K)) + ((9 : K) * c₁) - ((10 : K) * (s * s)))))]⟩⟩
      ⟨(-v₃), (v₁ - v₂ - v₃), 1, (v₁ - v₂)⟩ ⟨(-v₃), (v₁ - v₃ + 1), (-v₂), (v₁ - v₂)⟩ ⟨(v₂ - v₃ + 1), (v₁ + v₂ - v₃ + 2), 1, (v₁ + 1)⟩
      ⟨⟨1, 0, [((c₁) / ((3 : K) * c₂))]⟩,
       ⟨1, 0, [(((-(9 : K) * (v₂ : K) * c₁ * c₁ - (9 : K) * c₁ * c₁ + (10 : K) * c₁ * s * s)) / ((16 : K) * c₂ * s * s))]⟩,
       ⟨1, 2, [(((-(v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂ * s * s + (6 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂ * s - (9 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂ - (2 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂ * s * s + (12 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂ * s - (18 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂ - c₁ * c₁ * c₁ * c₂ * s * s + (6 : K) * c₁ * c₁ * c₁ * c₂ * s - (9 : K) * c₁ * c₁ * c₁ * c₂)) / ((16 : K) * (((9 : K) * c₁ * (v₂ : K)) + ((9 : K) * c₁) - ((10 : K) * (s * s)))))]⟩,
       ⟨1, 0, [(((1 : K)) / ((2 : K)))]⟩,
       ⟨1, 1, [((((v₂ : K) * c₁ * s - (3 : K) * (v₂ : K) * c₁ + c₁ * s - (3 : K) * c₁)) / ((8 : K) * s))]⟩,
       ⟨1, 2, [((((v₂ : K) * c₁ * c₁ * s - (3 : K) * (v₂ : K) * c₁ * c₁ + c₁ * c₁ * s - (3 : K) * c₁ * c₁)) / ((24 : K) * c₂))]⟩,
       ⟨1, 1, [((((v₂ : K) * c₁ * c₁ * s - (3 : K) * (v₂ : K) * c₁ * c₁ + c₁ * c₁ * s - (3 : K) * c₁ * c₁)) / ((12 : K) * c₂ * s))]⟩,
       ⟨1, 1, [(((-(v₂ : K) * c₁ * c₁ * c₁ * s + (3 : K) * (v₂ : K) * c₁ * c₁ * c₁ - c₁ * c₁ * c₁ * s + (3 : K) * c₁ * c₁ * c₁)) / ((32 : K) * c₂ * s))]⟩,
       ⟨1, 1, [(((-(v₂ : K) * c₁ * c₁ * s + (3 : K) * (v₂ : K) * c₁ * c₁ - c₁ * c₁ * s + (3 : K) * c₁ * c₁)) / ((24 : K) * s))]⟩,
       ⟨1, 2, [((((v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (6 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s + (9 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (2 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (12 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s + (18 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (6 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s + (9 : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / ((384 : K) * c₂ * s * s))]⟩,
       ⟨1, 1, [((((v₂ : K) * c₁ * c₁ * c₁ * c₁ * s - (3 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + c₁ * c₁ * c₁ * c₁ * s - (3 : K) * c₁ * c₁ * c₁ * c₁)) / ((96 : K) * c₂ * s))]⟩,
       ⟨1, 1, [((((v₂ : K) * c₁ * c₁ * c₁ * s - (3 : K) * (v₂ : K) * c₁ * c₁ * c₁ + c₁ * c₁ * c₁ * s - (3 : K) * c₁ * c₁ * c₁)) / ((64 : K) * s))]⟩,
       ⟨1, 0, [(((-(v₂ : K) * c₁ * c₁ * c₁ * s + (3 : K) * (v₂ : K) * c₁ * c₁ * c₁ - c₁ * c₁ * c₁ * s + (3 : K) * c₁ * c₁ * c₁)) / ((32 : K) * s * s))]⟩,
       ⟨1, 2, [((((v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (6 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s + (9 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (2 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (12 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s + (18 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (6 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s + (9 : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / ((768 : K) * c₂ * s * s))]⟩,
       ⟨1, 0, [(((-c₁)) / ((3 : K)))]⟩,
       ⟨1, 1, [(((-(v₂ : K) * c₁ * c₁ * s + (3 : K) * (v₂ : K) * c₁ * c₁ - c₁ * c₁ * s + (3 : K) * c₁ * c₁)) / ((12 : K) * s))]⟩,
       ⟨1, -2, [((((24 : K) * c₂)) / (((v₂ : K) + (1 : K)) * c₁ * c₁ * (s - (3 : K))))]⟩,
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
       ⟨1, 1, [((((v₂ : K) * c₁ * c₁ * s - (3 : K) * (v₂ : K) * c₁ * c₁ + c₁ * c₁ * s - (3 : K) * c₁ * c₁)) / ((8 : K) * s))]⟩,
       ⟨1, 1, [((((v₂ : K) * c₁ * c₂ * s - (3 : K) * (v₂ : K) * c₁ * c₂ + c₁ * c₂ * s - (3 : K) * c₁ * c₂)) / ((8 : K) * s))]⟩,
       ⟨1, 2, [((((v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂ * s * s - (6 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂ * s + (9 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂ + (2 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂ * s * s - (12 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂ * s + (18 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂ + c₁ * c₁ * c₁ * c₂ * s * s - (6 : K) * c₁ * c₁ * c₁ * c₂ * s + (9 : K) * c₁ * c₁ * c₁ * c₂)) / ((96 : K) * s * s))]⟩,
       ⟨1, 2, [((((v₂ : K) * c₁ * c₁ * c₁ * s - (3 : K) * (v₂ : K) * c₁ * c₁ * c₁ + c₁ * c₁ * c₁ * s - (3 : K) * c₁ * c₁ * c₁)) / ((24 : K) * c₂))]⟩,
       ⟨1, 0, [(1 : K)]⟩,
       ⟨1, 1, [(((-(v₂ : K) * c₁ * c₁ * c₁ * s + (3 : K) * (v₂ : K) * c₁ * c₁ * c₁ - c₁ * c₁ * c₁ * s + (3 : K) * c₁ * c₁ * c₁)) / ((32 : K) * c₂ * s))]⟩,
       ⟨1, 2, [(((-(v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s + (6 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s - (9 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (2 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s + (12 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s - (18 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - c₁ * c₁ * c₁ * c₁ * c₁ * s * s + (6 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s - (9 : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / ((384 : K) * c₂ * s * s))]⟩,
       ⟨1, 1, [((((5 : K) * (v₂ : K) * c₁ * c₁ * c₁ * s - (15 : K) * (v₂ : K) * c₁ * c₁ * c₁ + (5 : K) * c₁ * c₁ * c₁ * s - (15 : K) * c₁ * c₁ * c₁)) / ((96 : K) * c₂ * s))]⟩,
       ⟨1, 2, [((((v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (6 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s + (9 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (2 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (12 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s + (18 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (6 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s + (9 : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / ((384 : K) * c₂ * s * s))]⟩,
       ⟨1, 3, [(((-(v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s + (9 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (27 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s + (27 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (3 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s + (27 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (81 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s + (81 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (3 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s + (27 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (81 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s + (81 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s + (9 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (27 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s + (27 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / ((3072 : K) * c₂ * s * s * s))]⟩,
       ⟨1, 3, [(((-(v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s + (9 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (27 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s + (27 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (3 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s + (27 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (81 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s + (81 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (3 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s + (27 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (81 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s + (81 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s + (9 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (27 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s + (27 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / ((3072 : K) * c₂ * s * s * s))]⟩,
       ⟨1, 4, [((((v₂ : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s - (12 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s + (54 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (108 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s + (81 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (4 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s - (48 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s + (216 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (432 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s + (324 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (6 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s - (72 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s + (324 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (648 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s + (486 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (4 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s - (48 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s + (216 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (432 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s + (324 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s - (12 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s + (54 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (108 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s + (81 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / ((36864 : K) * s * s * s * s))]⟩,
       ⟨1, 2, [((((7 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (42 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s + (63 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (14 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (84 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s + (126 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (7 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (42 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s + (63 : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / ((768 : K) * c₂ * s * s))]⟩,
       ⟨1, 3, [(((-(v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s + (9 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (27 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s + (27 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (3 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s + (27 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (81 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s + (81 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (3 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s + (27 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (81 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s + (81 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s + (9 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (27 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s + (27 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / ((3072 : K) * s * s * s))]⟩,
       ⟨1, 0, [(-(1 : K))]⟩,
       ⟨1, 1, [((((v₂ : K) * c₁ * c₂ * s - (3 : K) * (v₂ : K) * c₁ * c₂ + c₁ * c₂ * s - (3 : K) * c₁ * c₂)) / ((12 : K) * s))]⟩,
       ⟨1, 0, [(((-c₂)) / (c₁))]⟩,
       ⟨1, 0, [(-(1 : K))]⟩,
       ⟨1, -1, [((((12 : K) * s)) / (((v₂ : K) + (1 : K)) * c₁ * c₂ * (s - (3 : K))))]⟩,
       ⟨1, 0, [(((-c₁)) / (c₂))]⟩,
       ⟨⟨1, 0, [(((-(1 : K))) / ((2 : K)))]⟩, ⟨1, -1, [(((-(4 : K) * s)) / (((v₂ : K) + (1 : K)) * c₂ * (s - (3 : K))))]⟩, ⟨1, 1, [(((-(v₂ : K) * c₁ * s + (3 : K) * (v₂ : K) * c₁ - c₁ * s + (3 : K) * c₁)) / ((8 : K) * s))]⟩, ⟨1, 0, [(((-c₁)) / (c₂))]⟩⟩,
       ⟨⟨1, 0, [(-(1 : K))]⟩, ⟨1, -2, [(((24 : K)) / (((v₂ : K) + (1 : K)) * c₁ * (s - (3 : K))))]⟩, ⟨1, 2, [((((v₂ : K) * c₁ * c₁ * s - (3 : K) * (v₂ : K) * c₁ * c₁ + c₁ * c₁ * s - (3 : K) * c₁ * c₁)) / ((24 : K) * c₂))]⟩, ⟨1, 0, [(((-c₁)) / (c₂))]⟩⟩,
       ⟨⟨1, 1, [((((v₂ : K) * c₁ * c₂ * s - (3 : K) * (v₂ : K) * c₁ * c₂ + c₁ * c₂ * s - (3 : K) * c₁ * c₂)) / ((12 : K) * s))]⟩, ⟨1, 1, [(((-(v₂ : K) * c₁ * c₁ * c₂ * s + (3 : K) * (v₂ : K) * c₁ * c₁ * c₂ - c₁ * c₁ * c₂ * s + (3 : K) * c₁ * c₁ * c₂)) / ((32 : K) * s))]⟩, ⟨1, 1, [(((-(v₂ : K) * c₁ * s + (3 : K) * (v₂ : K) * c₁ - c₁ * s + (3 : K) * c₁)) / ((12 : K) * s))]⟩, ⟨1, 1, [((((v₂ : K) * c₁ * c₁ * s - (3 : K) * (v₂ : K) * c₁ * c₁ + c₁ * c₁ * s - (3 : K) * c₁ * c₁)) / ((32 : K) * s))]⟩⟩⟩ := by
  dsimp (config := { zeta := true, beta := true, iota := true, proj := true }) only [B1StepStgCond]
  try generalize h__d2 : (((2 : K) * c₁ * (s * s) * (v₂ : K)) + ((2 : K) * c₁ * (s * s)) + ((3 : K) * c₁ * s * (v₂ : K)) + ((3 : K) * c₁ * s) + ((18 : K) * c₁ * (v₂ : K)) + ((18 : K) * c₁) + ((3 : K) * (s * s)) - ((24 : K) * s)) = d__2 at *
  try generalize h__d5 : (((9 : K) * c₁ * (v₂ : K)) + ((9 : K) * c₁) - ((10 : K) * (s * s))) = d__5 at *
  try generalize h__d4 : (((3 : K) * c₁ * (v₂ : K)) + ((3 : K) * c₁) - ((2 : K) * (s * s))) = d__4 at *
  try generalize h__d3 : (((2 : K) * s) - (3 : K)) = d__3 at *
  try generalize h__d1 : ((v₂ : K) + (1 : K)) = d__1 at *
  try generalize h__d6 : (s - (3 : K)) = d__6 at *
  refine ⟨⟨by omega, by omega, by omega, by omega, by omega, by omega,
      by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
      by omega, by omega, by omega, by omega⟩,
     ⟨by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (hv_nz1) hc1) hs_nz5) (mul_ne_zero ((by norm_num : (8 : K) ≠ 0)) hs))⟩, by b1_jp,
      (by b1_om), by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hv_nz1) hc1) hc1) hs_nz5) (mul_ne_zero (mul_ne_zero ((by norm_num : (12 : K) ≠ 0)) hc2) hs))⟩, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-1 : K) ≠ 0)) hv_nz1) hc1) hc1) hc1) hs_nz5) (mul_ne_zero (mul_ne_zero ((by norm_num : (32 : K) ≠ 0)) hs) hs))⟩, by b1_jp,
      (by b1_om), by b1_jp⟩,
     ⟨⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hv_nz1) hv_nz1) hc1) hc1) hc1) hc1) hc1) hs_nz5) hs_nz5) (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (768 : K) ≠ 0)) hc2) hs) hs)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hv_nz1) hv_nz1) hc1) hc1) hc1) hc1) hc1) hs_nz5) hs_nz5) (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (768 : K) ≠ 0)) hc2) hs) hs)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hv_nz1) hv_nz1) hc1) hc1) hc1) hc1) hc1) hs_nz5) hs_nz5) (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (768 : K) ≠ 0)) hc2) hs) hs)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-1 : K) ≠ 0)) hv_nz1) hc1) hc1) hs_nz5) (mul_ne_zero ((by norm_num : (24 : K) ≠ 0)) hs)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-1 : K) ≠ 0)) hv_nz1) hc1) hc1) hs_nz5) (mul_ne_zero ((by norm_num : (24 : K) ≠ 0)) hs)), by b1_om, by b1_om, by b1_eq⟩,
      by b1_jp,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-1 : K) ≠ 0)) hv_nz1) hc1) hc1) hc1) hs_nz5) (mul_ne_zero (mul_ne_zero ((by norm_num : (32 : K) ≠ 0)) hc2) hs)), by b1_om, by b1_om, by b1_eq⟩⟩,
     ⟨by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev⟩,
     ⟨by b1_jp, (by b1_om), by b1_jp, by b1_jp,
      by b1_jp, ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (by norm_num : (1 : K) ≠ 0)⟩, by b1_jp,
      by b1_jp, by b1_jp, ⟨by b1_om, by b1_om, by b1_om, by b1_zto, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (5 : K) ≠ 0)) hv_nz1) hc1) hc1) hc1) hs_nz5) (mul_ne_zero (mul_ne_zero ((by norm_num : (96 : K) ≠ 0)) hc2) hs))⟩, by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-1 : K) ≠ 0)) hv_nz1) hv_nz1) hv_nz1) hc1) hc1) hc1) hc1) hc1) hc1) hc1) hs_nz5) hs_nz5) hs_nz5) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (3072 : K) ≠ 0)) hc2) hs) hs) hs))⟩, by b1_jp,
      (by b1_om), by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_zto, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (7 : K) ≠ 0)) hv_nz1) hv_nz1) hc1) hc1) hc1) hc1) hc1) hs_nz5) hs_nz5) (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (768 : K) ≠ 0)) hc2) hs) hs))⟩, by b1_jp,
      (by b1_om), by b1_jp⟩,
     ⟨⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hv_nz1) hv_nz1) hv_nz1) hc1) hc1) hc1) hc1) hc1) hc1) hc1) hs_nz5) hs_nz5) hs_nz5) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (3072 : K) ≠ 0)) hc2) hs) hs) hs)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hv_nz1) hv_nz1) hv_nz1) hc1) hc1) hc1) hc1) hc1) hc1) hc1) hs_nz5) hs_nz5) hs_nz5) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (3072 : K) ≠ 0)) hc2) hs) hs) hs)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hv_nz1) hv_nz1) hv_nz1) hc1) hc1) hc1) hc1) hc1) hc1) hc1) hs_nz5) hs_nz5) hs_nz5) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (3072 : K) ≠ 0)) hc2) hs) hs) hs)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (by norm_num : (-1 : K) ≠ 0), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hv_nz1) hc1) hc2) hs_nz5) (mul_ne_zero ((by norm_num : (12 : K) ≠ 0)) hs)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero ((by norm_num : (-1 : K) ≠ 0)) hc2) (hc1)), by b1_om, by b1_om, by b1_eq⟩,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp⟩⟩

set_option linter.unusedVariables false in
set_option maxHeartbeats 2400000 in
private theorem c1b_D1_Bm_sub_R0_cond {K : Type u} [Field K] [CharZero K]
    (v₁ v₂ v₃ : ℤ) {c₁ c₂ s : K}
    (hc1 : c₁ ≠ 0) (hc2 : c₂ ≠ 0) (hs : s ≠ 0)
    (hv1 : v₁ = -v₂ - 2)
    (hv2 : v₂ ≤ -2)
    (hv3 : v₃ = -v₂ - 1)
    (hv_nz1 : ((v₂ : K) + (1 : K)) ≠ 0)
    (hs_nz1 : (((2 : K) * c₁ * (s * s) * (v₂ : K)) + ((2 : K) * c₁ * (s * s)) + ((3 : K) * c₁ * s * (v₂ : K)) + ((3 : K) * c₁ * s) + ((18 : K) * c₁ * (v₂ : K)) + ((18 : K) * c₁) + ((3 : K) * (s * s)) - ((24 : K) * s)) ≠ 0)
    (hs_nz2 : (((2 : K) * s) - (3 : K)) ≠ 0)
    (hs_nz3 : (((3 : K) * c₁ * (v₂ : K)) + ((3 : K) * c₁) - ((2 : K) * (s * s))) ≠ 0)
    (hs_nz4 : (((9 : K) * c₁ * (v₂ : K)) + ((9 : K) * c₁) - ((10 : K) * (s * s))) ≠ 0)
    (hs_nz5 : (s - (3 : K)) ≠ 0) :
    B1StepStgCond ⟨.XE (.TL), .XR, .XE (.TL), .XL, .XL, .XE (.TR), .XL, .XE (.TL), .XL, .XE (.TE 0), .XL, .XR, .XR, .XE (.TL), .XE (.TE 0), .XE (.TL)⟩ (-v₂ - 2) (v₂) (-v₂ - 1) (c₁) c₂
      ⟨(-v₁ - 1), 0, (-v₂), (v₁ - v₂)⟩ ⟨(-v₁ - 1), 0, (-v₂), (v₁ - v₂)⟩ ⟨(-v₁ - 1), 0, (-v₂), (v₁ - v₂)⟩
      ⟨⟨5, 1, [s]⟩, ⟨4, 1, [(((-c₁ * s)) / ((2 : K))), (((c₁ * s * s)) / ((4 : K))), (((-c₁ * s * s * s)) / ((8 : K))), (((c₁ * s * s * s * s)) / ((16 : K)))]⟩, ⟨5, 0, [(((1 : K)) / (c₂))]⟩, ⟨4, 0, [(((-c₁)) / ((2 : K) * c₂)), (((c₁ * s)) / ((4 : K) * c₂)), (((-c₁ * s * s)) / ((8 : K) * c₂)), (((c₁ * s * s * s)) / ((16 : K) * c₂))]⟩⟩
      ⟨⟨5, 1, [(3 : K)]⟩, ⟨4, 1, [(((-(3 : K) * c₁)) / ((2 : K))), ((((9 : K) * c₁)) / ((4 : K))), (((-(27 : K) * c₁)) / ((8 : K))), ((((81 : K) * c₁)) / ((16 : K)))]⟩, ⟨5, 0, [(((1 : K)) / (c₂))]⟩, ⟨4, 0, [(((-c₁)) / ((2 : K) * c₂)), ((((3 : K) * c₁)) / ((4 : K) * c₂)), (((-(9 : K) * c₁)) / ((8 : K) * c₂)), ((((27 : K) * c₁)) / ((16 : K) * c₂))]⟩⟩
      ⟨⟨5, 1, [(3 : K)]⟩, ⟨3, 1, [(-c₁), c₁, (-c₁)]⟩, ⟨5, 0, [(((2 : K)) / (c₂))]⟩, ⟨3, 0, [(((-(2 : K) * c₁)) / ((3 : K) * c₂)), ((((2 : K) * c₁)) / ((3 : K) * c₂)), (((-(2 : K) * c₁)) / ((3 : K) * c₂))]⟩⟩
      ⟨(-2 * v₁ + v₃ - 2), (-v₁ + v₃ - 1), (-v₁ - v₂ + v₃ - 1), (-v₂ + v₃ - 1)⟩ ⟨(-v₃), (v₁ + v₂ - v₃ + 2), (-2 * v₂ - 1), (v₁ - v₂)⟩ ⟨(-v₃), (v₁ - v₃ + 1), (-v₂), (v₁ - v₂)⟩
      ⟨⟨2, 1, [(((-c₁ * s)) / ((2 : K) * c₂)), (((c₁ * s * s)) / ((4 : K) * c₂))]⟩,
       ⟨2, 1, [(((-(3 : K) * c₁)) / ((2 : K) * c₂)), ((((9 : K) * c₁)) / ((4 : K) * c₂))]⟩,
       ⟨2, 1, [(((-(2 : K) * c₁)) / (c₂)), ((((2 : K) * c₁)) / (c₂))]⟩,
       ⟨2, 2, [((3 : K) * s)]⟩,
       ⟨2, 1, [(((3 : K)) / (c₂)), (((-c₁ * s)) / (c₂))]⟩,
       ⟨2, 1, [(((-(2 : K) * c₁ * s)) / ((3 : K) * c₂ * c₂)), ((((2 : K) * c₁ * s)) / ((3 : K) * c₂ * c₂))]⟩,
       ⟨2, 0, [(((-c₁)) / (c₂ * c₂)), ((((2 : K) * c₁ * c₁ * s + (3 : K) * c₁ * s)) / ((6 : K) * c₂ * c₂))]⟩,
       ⟨2, 0, [(((c₁ * c₁)) / ((3 : K) * c₂ * c₂)), (((-(5 : K) * c₁ * c₁)) / ((6 : K) * c₂ * c₂))]⟩,
       ⟨2, 3, [(((-(9 : K) * c₁ * s)) / ((2 : K) * c₂)), ((((9 : K) * c₁ * s * s)) / ((4 : K) * c₂))]⟩,
       ⟨2, 1, [(((-c₁ * c₁ * c₁)) / ((2 : K) * c₂ * c₂ * c₂)), (((c₁ * c₁ * c₁ * s + (5 : K) * c₁ * c₁ * c₁)) / ((4 : K) * c₂ * c₂ * c₂))]⟩,
       ⟨2, 2, [(((-c₁ * c₁ * c₁ * s)) / ((2 : K) * c₂ * c₂)), (((c₁ * c₁ * c₁ * s * s + (5 : K) * c₁ * c₁ * c₁ * s)) / ((4 : K) * c₂ * c₂))]⟩,
       ⟨2, 3, [((((3 : K) * c₁ * c₁ * s)) / ((2 : K) * c₂)), (((-(15 : K) * c₁ * c₁ * s)) / ((4 : K) * c₂))]⟩,
       ⟨2, 2, [(((-(9 : K) * c₁ * c₁)) / ((4 : K) * c₂)), (((-(6 : K) * c₁ * c₁ * c₁ * s + (9 : K) * c₁ * c₁ * s + (27 : K) * c₁ * c₁)) / ((8 : K) * c₂))]⟩,
       ⟨2, 3, [(((-(3 : K) * c₁ * c₁ * c₁ * s)) / ((2 : K) * c₂ * c₂ * c₂)), ((((3 : K) * c₁ * c₁ * c₁ * s * s + (15 : K) * c₁ * c₁ * c₁ * s)) / ((4 : K) * c₂ * c₂ * c₂))]⟩,
       ⟨2, 2, [(((-(3 : K) * c₁ * s)) / ((2 : K))), ((((3 : K) * c₁ * s * s)) / ((4 : K)))]⟩,
       ⟨2, 1, [(((-(3 : K) * c₁)) / ((2 : K) * c₂)), ((((3 : K) * c₁ * s)) / ((4 : K) * c₂))]⟩,
       ⟨2, -1, [(((-(3 : K) * c₂ * c₂)) / ((2 : K) * c₁ * s)), (((-c₁ * c₂ * c₂ * s - (3 : K) * c₂ * c₂)) / ((2 : K) * c₁ * s))]⟩,
       ⟨2, 0, [(((-c₁)) / ((3 : K))), (((-c₁ * s + (5 : K) * c₁)) / ((6 : K)))]⟩,
       ⟨2, 0, [(1 : K), (((-c₁ * s)) / ((3 : K)))]⟩,
       ⟨2, 0, [(1 : K), (((c₁ * s)) / ((3 : K)))]⟩,
       ⟨2, 0, [(1 : K), (((-c₁ * s)) / ((3 : K)))]⟩,
       ⟨2, 0, [c₁, ((((v₂ : K) * c₁ * c₁ * s + (2 : K) * c₁ * c₁ * s)) / ((3 : K)))]⟩,
       ⟨1, 0, [c₂]⟩,
       ⟨1, 0, [(1 : K)]⟩,
       ⟨1, 0, [c₁]⟩,
       ⟨1, 0, [c₂]⟩,
       ⟨2, 0, [(1 : K), (((-(v₂ : K) * c₁ * s - c₁ * s)) / ((3 : K)))]⟩,
       ⟨2, 0, [c₁, ((((v₂ : K) * c₁ * c₁ * s + (2 : K) * c₁ * c₁ * s)) / ((3 : K)))]⟩,
       ⟨2, 0, [c₂, (((-(v₂ : K) * c₁ * c₂ * s)) / ((3 : K)))]⟩,
       ⟨2, 0, [(1 : K), ((((v₂ : K) * c₁ * s + c₁ * s)) / ((3 : K)))]⟩,
       ⟨2, 1, [((((3 : K) * c₁)) / (c₂)), ((((v₂ : K) * c₁ * c₁ * s + c₁ * c₁ * s)) / (c₂))]⟩,
       ⟨1, 1, [(3 : K)]⟩,
       ⟨1, 2, [((((9 : K) * c₁)) / ((2 : K) * c₂))]⟩,
       ⟨1, 1, [(((-(2 : K) * c₁ * c₁ * s)) / ((3 : K) * c₂ * c₂))]⟩,
       ⟨2, 0, [(1 : K)]⟩,
       ⟨2, 0, [(((c₁ * c₁)) / ((3 : K) * c₂ * c₂)), ((((2 : K) * (v₂ : K) * c₁ * c₁ * c₁ * s + (2 : K) * c₁ * c₁ * c₁ * s - (15 : K) * c₁ * c₁)) / ((18 : K) * c₂ * c₂))]⟩,
       ⟨2, 0, [(((-c₁ * c₁ * c₁)) / ((3 : K) * c₂ * c₂ * c₂)), ((((2 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s + (2 : K) * c₁ * c₁ * c₁ * c₁ * s + (3 : K) * c₁ * c₁ * c₁ * s + (15 : K) * c₁ * c₁ * c₁)) / ((18 : K) * c₂ * c₂ * c₂))]⟩,
       ⟨2, 0, [(((-(2 : K) * c₁ * c₁)) / ((3 : K) * c₂ * c₂)), (((-(2 : K) * (v₂ : K) * c₁ * c₁ * c₁ * s - (2 : K) * c₁ * c₁ * c₁ * s + (3 : K) * c₁ * c₁ * s - (5 : K) * c₁ * c₁)) / ((6 : K) * c₂ * c₂))]⟩,
       ⟨2, 0, [(((c₁ * c₁ * c₁)) / ((3 : K) * c₂ * c₂ * c₂)), (((-(2 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s - (2 : K) * c₁ * c₁ * c₁ * c₁ * s - (3 : K) * c₁ * c₁ * c₁ * s - (15 : K) * c₁ * c₁ * c₁)) / ((18 : K) * c₂ * c₂ * c₂))]⟩,
       ⟨2, 1, [(((-c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂ * c₂)), ((((2 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s + (2 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s + (3 : K) * c₁ * c₁ * c₁ * c₁ * s + (15 : K) * c₁ * c₁ * c₁ * c₁)) / ((6 : K) * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨2, 1, [(((-c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂ * c₂)), (((c₁ * c₁ * c₁ * c₁ * s + (5 : K) * c₁ * c₁ * c₁ * c₁)) / ((2 : K) * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨2, 1, [(((-c₁ * c₁ * c₁ * c₁)) / ((2 : K) * c₂ * c₂ * c₂ * c₂)), ((((2 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s + (2 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s + (6 : K) * c₁ * c₁ * c₁ * c₁ * s + (33 : K) * c₁ * c₁ * c₁ * c₁)) / ((12 : K) * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨2, 1, [(((-(5 : K) * c₁ * c₁ * c₁)) / ((2 : K) * c₂ * c₂ * c₂)), (((-(14 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s - (14 : K) * c₁ * c₁ * c₁ * c₁ * s + (21 : K) * c₁ * c₁ * c₁ * s - (15 : K) * c₁ * c₁ * c₁)) / ((12 : K) * c₂ * c₂ * c₂))]⟩,
       ⟨2, 1, [(((-(5 : K) * c₁ * c₁ * c₁)) / ((2 : K) * c₂ * c₂ * c₂)), (((-(14 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s - (14 : K) * c₁ * c₁ * c₁ * c₁ * s + (21 : K) * c₁ * c₁ * c₁ * s + (3 : K) * c₁ * c₁ * c₁)) / ((12 : K) * c₂ * c₂ * c₂))]⟩,
       ⟨2, 0, [(-(1 : K)), (((-(v₂ : K) * c₁ * s - c₁ * s)) / ((3 : K)))]⟩,
       ⟨2, 0, [(((-(1 : K))) / ((2 : K))), (((s + (6 : K))) / ((4 : K)))]⟩,
       ⟨2, 0, [(((-(5 : K) * c₂)) / ((2 : K) * c₁)), (((-(4 : K) * (v₂ : K) * c₁ * c₂ * s - (4 : K) * c₁ * c₂ * s + c₂ * s - (12 : K) * c₂)) / ((2 : K) * c₁))]⟩,
       ⟨2, 0, [(-(1 : K)), ((((v₂ : K) * c₁ * s + c₁ * s)) / ((3 : K)))]⟩,
       ⟨2, 0, [(-(2 : K)), (-s - (6 : K))]⟩,
       ⟨2, 0, [(((-(2 : K) * c₁)) / ((5 : K) * c₂)), ((((8 : K) * (v₂ : K) * c₁ * c₁ * s + (8 : K) * c₁ * c₁ * s - (2 : K) * c₁ * s + (24 : K) * c₁)) / ((25 : K) * c₂))]⟩,
       ⟨⟨2, 2, [(-(3 : K) * s), ((v₂ : K) * c₁ * s * s + c₁ * s * s)]⟩, ⟨2, 2, [((3 : K) * c₁ * s), ((9 : K) * c₁ * s)]⟩, ⟨2, 1, [(((-(3 : K))) / (c₂)), ((((v₂ : K) * c₁ * s + (2 : K) * c₁ * s)) / (c₂))]⟩, ⟨2, 1, [((((3 : K) * c₁)) / (c₂)), ((((9 : K) * c₁)) / (c₂))]⟩⟩,
       ⟨⟨2, 0, [(-(1 : K)), (((-(v₂ : K) * c₁ * s - c₁ * s)) / ((3 : K)))]⟩, ⟨2, -1, [(((-(3 : K) * c₂)) / ((5 : K) * s)), ((((7 : K) * (v₂ : K) * c₁ * c₂ * s + (2 : K) * c₁ * c₂ * s - (3 : K) * c₂ * s + (21 : K) * c₂)) / ((25 : K) * s))]⟩, ⟨2, 1, [(((-(2 : K) * c₁ * s)) / ((3 : K) * c₂ * c₂)), ((((2 : K) * c₁ * s)) / ((3 : K) * c₂ * c₂))]⟩, ⟨2, 0, [(((-(2 : K) * c₁)) / ((5 : K) * c₂)), ((((8 : K) * (v₂ : K) * c₁ * c₁ * s + (8 : K) * c₁ * c₁ * s - (2 : K) * c₁ * s + (24 : K) * c₁)) / ((25 : K) * c₂))]⟩⟩,
       ⟨⟨2, 0, [(((-(1 : K))) / ((2 : K))), (((s + (6 : K))) / ((4 : K)))]⟩, ⟨2, 0, [((c₁) / ((6 : K))), (((-(11 : K) * c₁)) / ((12 : K)))]⟩, ⟨2, 0, [(((5 : K)) / ((2 : K) * c₂)), ((((24 : K) * (v₂ : K) * c₁ * s + (14 : K) * c₁ * s - (21 : K) * s + (72 : K))) / ((12 : K) * c₂))]⟩, ⟨2, 0, [(((-(5 : K) * c₁)) / ((6 : K) * c₂)), (((-(8 : K) * (v₂ : K) * c₁ * c₁ * s - (8 : K) * c₁ * c₁ * s + (2 : K) * c₁ * s + c₁)) / ((12 : K) * c₂))]⟩⟩⟩ := by
  dsimp (config := { zeta := true, beta := true, iota := true, proj := true }) only [B1StepStgCond]
  try generalize h__d2 : (((2 : K) * c₁ * (s * s) * (v₂ : K)) + ((2 : K) * c₁ * (s * s)) + ((3 : K) * c₁ * s * (v₂ : K)) + ((3 : K) * c₁ * s) + ((18 : K) * c₁ * (v₂ : K)) + ((18 : K) * c₁) + ((3 : K) * (s * s)) - ((24 : K) * s)) = d__2 at *
  try generalize h__d5 : (((9 : K) * c₁ * (v₂ : K)) + ((9 : K) * c₁) - ((10 : K) * (s * s))) = d__5 at *
  try generalize h__d4 : (((3 : K) * c₁ * (v₂ : K)) + ((3 : K) * c₁) - ((2 : K) * (s * s))) = d__4 at *
  try generalize h__d3 : (((2 : K) * s) - (3 : K)) = d__3 at *
  try generalize h__d1 : ((v₂ : K) + (1 : K)) = d__1 at *
  try generalize h__d6 : (s - (3 : K)) = d__6 at *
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
     ⟨⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-3 : K) ≠ 0)) hs) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (2 : K) ≠ 0)) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-3 : K) ≠ 0)) hs) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (2 : K) ≠ 0)) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-3 : K) ≠ 0)) hs) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (2 : K) ≠ 0)) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-9 : K) ≠ 0)) hc1) hs) (mul_ne_zero ((by norm_num : (2 : K) ≠ 0)) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-9 : K) ≠ 0)) hc1) hs) (mul_ne_zero ((by norm_num : (2 : K) ≠ 0)) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      by b1_jp,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (hc1) hc1) (mul_ne_zero (mul_ne_zero ((by norm_num : (3 : K) ≠ 0)) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩⟩,
     ⟨by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev⟩,
     ⟨by b1_jp, ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (by norm_num : (3 : K) ≠ 0)⟩, by b1_jp, by b1_jp,
      by b1_jp, (by b1_om), by b1_jp,
      by b1_jp, by b1_jp, ⟨by b1_om, by b1_om, by b1_om, by b1_zto, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-2 : K) ≠ 0)) hc1) hc1) (mul_ne_zero (mul_ne_zero ((by norm_num : (3 : K) ≠ 0)) hc2) hc2))⟩, by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-1 : K) ≠ 0)) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (2 : K) ≠ 0)) hc2) hc2) hc2) hc2))⟩, by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_zto, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-5 : K) ≠ 0)) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (2 : K) ≠ 0)) hc2) hc2) hc2))⟩, by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-5 : K) ≠ 0)) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (2 : K) ≠ 0)) hc2) hc2) hc2))⟩, by b1_jp⟩,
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
private theorem c1b_D1_Bm_sub_R1_cond {K : Type u} [Field K] [CharZero K]
    (v₁ v₂ v₃ : ℤ) {c₁ c₂ s : K}
    (hc1 : c₁ ≠ 0) (hc2 : c₂ ≠ 0) (hs : s ≠ 0)
    (hv1 : v₁ = -v₂ - 2)
    (hv2 : v₂ ≤ -2)
    (hv3 : v₃ = -v₂ - 1)
    (hv_nz1 : ((v₂ : K) + (1 : K)) ≠ 0)
    (hs_nz1 : (((2 : K) * c₁ * (s * s) * (v₂ : K)) + ((2 : K) * c₁ * (s * s)) + ((3 : K) * c₁ * s * (v₂ : K)) + ((3 : K) * c₁ * s) + ((18 : K) * c₁ * (v₂ : K)) + ((18 : K) * c₁) + ((3 : K) * (s * s)) - ((24 : K) * s)) ≠ 0)
    (hs_nz2 : (((2 : K) * s) - (3 : K)) ≠ 0)
    (hs_nz3 : (((3 : K) * c₁ * (v₂ : K)) + ((3 : K) * c₁) - ((2 : K) * (s * s))) ≠ 0)
    (hs_nz4 : (((9 : K) * c₁ * (v₂ : K)) + ((9 : K) * c₁) - ((10 : K) * (s * s))) ≠ 0)
    (hs_nz5 : (s - (3 : K)) ≠ 0) :
    B1StepStgCond ⟨.XE (.TL), .XR, .XE (.TL), .XL, .XL, .XE (.TR), .XL, .XE (.TL), .XL, .XE (.TE 0), .XL, .XR, .XR, .XE (.TE 0), .XE (.TE 0), .XE (.TE 0)⟩ (-v₂ - 2) (v₂) (-v₂ - 1) (c₁) c₂
      ⟨(-v₁ - 1), 0, (-v₂), (v₁ - v₂)⟩ ⟨(-v₁ - 1), 0, (-v₂), (v₁ - v₂)⟩ ⟨(-v₃), (v₁ - v₃ + 1), (-v₂), (v₁ - v₂)⟩
      ⟨⟨5, 1, [(1 : K)]⟩, ⟨4, 1, [(((-c₁)) / ((3 : K))), ((c₁) / ((9 : K))), (((-c₁)) / ((27 : K))), ((c₁) / ((81 : K)))]⟩, ⟨5, 0, [(((2 : K)) / (c₂))]⟩, ⟨4, 0, [(((-(2 : K) * c₁)) / ((3 : K) * c₂)), ((((2 : K) * c₁)) / ((9 : K) * c₂)), (((-(2 : K) * c₁)) / ((27 : K) * c₂)), ((((2 : K) * c₁)) / ((81 : K) * c₂))]⟩⟩
      ⟨⟨5, 1, [(1 : K)]⟩, ⟨4, 1, [(((-c₁)) / ((4 : K))), ((c₁) / ((16 : K))), (((-c₁)) / ((64 : K))), ((c₁) / ((256 : K)))]⟩, ⟨5, 0, [(((3 : K)) / (c₂))]⟩, ⟨4, 0, [(((-(3 : K) * c₁)) / ((4 : K) * c₂)), ((((3 : K) * c₁)) / ((16 : K) * c₂)), (((-(3 : K) * c₁)) / ((64 : K) * c₂)), ((((3 : K) * c₁)) / ((256 : K) * c₂))]⟩⟩
      ⟨⟨2, 0, [(((-(1 : K))) / ((2 : K))), (((s + (6 : K))) / ((4 : K)))]⟩, ⟨2, 0, [((c₁) / ((6 : K))), (((-(11 : K) * c₁)) / ((12 : K)))]⟩, ⟨2, 0, [(((5 : K)) / ((2 : K) * c₂)), ((((24 : K) * (v₂ : K) * c₁ * s + (14 : K) * c₁ * s - (21 : K) * s + (72 : K))) / ((12 : K) * c₂))]⟩, ⟨2, 0, [(((-(5 : K) * c₁)) / ((6 : K) * c₂)), (((-(8 : K) * (v₂ : K) * c₁ * c₁ * s - (8 : K) * c₁ * c₁ * s + (2 : K) * c₁ * s + c₁)) / ((12 : K) * c₂))]⟩⟩
      ⟨(-2 * v₁ + v₃ - 2), (-v₁ + v₃ - 1), (-v₂), (v₁ - v₂)⟩ ⟨(-v₃), (v₁ + v₂ - v₃ + 2), (-2 * v₂ - 1), (v₁ - v₂)⟩ ⟨(-v₃), (v₁ - v₃ + 1), (-v₂), (v₁ - v₂)⟩
      ⟨⟨2, 1, [(((-(2 : K) * c₁)) / ((3 : K) * c₂)), ((((2 : K) * c₁)) / ((9 : K) * c₂))]⟩,
       ⟨2, 1, [(((-(3 : K) * c₁)) / ((4 : K) * c₂)), ((((3 : K) * c₁)) / ((16 : K) * c₂))]⟩,
       ⟨2, 0, [((((5 : K) * c₁)) / ((12 : K) * c₂)), ((((8 : K) * (v₂ : K) * c₁ * c₁ * s + (8 : K) * c₁ * c₁ * s - (7 : K) * c₁ * s - (31 : K) * c₁)) / ((24 : K) * c₂))]⟩,
       ⟨2, 2, [(1 : K)]⟩,
       ⟨2, 0, [(((-(1 : K))) / (c₂)), (((c₁ + s + (6 : K))) / ((2 : K) * c₂))]⟩,
       ⟨2, 1, [(((-(5 : K) * c₁)) / ((2 : K) * c₂ * c₂)), (((-(8 : K) * (v₂ : K) * c₁ * c₁ * s - (8 : K) * c₁ * c₁ * s + (2 : K) * c₁ * s + c₁)) / ((4 : K) * c₂ * c₂))]⟩,
       ⟨2, 0, [(((-(5 : K) * c₁)) / ((3 : K) * c₂ * c₂)), (((-(24 : K) * (v₂ : K) * c₁ * c₁ * s - (14 : K) * c₁ * c₁ * s + (15 : K) * c₁ * c₁ + (21 : K) * c₁ * s - (62 : K) * c₁)) / ((18 : K) * c₂ * c₂))]⟩,
       ⟨2, 0, [((((5 : K) * c₁ * c₁)) / ((8 : K) * c₂ * c₂)), ((((16 : K) * (v₂ : K) * c₁ * c₁ * c₁ * s + (16 : K) * c₁ * c₁ * c₁ * s - (4 : K) * c₁ * c₁ * s - (7 : K) * c₁ * c₁)) / ((32 : K) * c₂ * c₂))]⟩,
       ⟨2, 2, [((c₁) / ((3 : K) * c₂)), (((-(3 : K) * c₁ * s - (20 : K) * c₁)) / ((18 : K) * c₂))]⟩,
       ⟨2, 0, [((((5 : K) * c₁ * c₁ * c₁)) / ((24 : K) * c₂ * c₂ * c₂)), ((((48 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s + (48 : K) * c₁ * c₁ * c₁ * c₁ * s - (42 : K) * c₁ * c₁ * c₁ * s - (221 : K) * c₁ * c₁ * c₁)) / ((288 : K) * c₂ * c₂ * c₂))]⟩,
       ⟨2, 2, [(((-(5 : K) * c₁ * c₁ * c₁)) / ((24 : K) * c₂ * c₂)), (((-(48 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s - (48 : K) * c₁ * c₁ * c₁ * c₁ * s + (12 : K) * c₁ * c₁ * c₁ * s + (41 : K) * c₁ * c₁ * c₁)) / ((288 : K) * c₂ * c₂))]⟩,
       ⟨2, 2, [(((-c₁ * c₁)) / ((8 : K) * c₂)), ((((23 : K) * c₁ * c₁)) / ((32 : K) * c₂))]⟩,
       ⟨2, 1, [(((c₁ * c₁)) / ((12 : K) * c₂)), ((((6 : K) * c₁ * c₁ * c₁ - (6 : K) * c₁ * c₁ * s - (43 : K) * c₁ * c₁)) / ((144 : K) * c₂))]⟩,
       ⟨2, 2, [((((5 : K) * c₁ * c₁ * c₁)) / ((24 : K) * c₂ * c₂ * c₂)), ((((48 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s + (48 : K) * c₁ * c₁ * c₁ * c₁ * s - (42 : K) * c₁ * c₁ * c₁ * s - (221 : K) * c₁ * c₁ * c₁)) / ((288 : K) * c₂ * c₂ * c₂))]⟩,
       ⟨2, 2, [(((-c₁)) / ((3 : K))), ((c₁) / ((9 : K)))]⟩,
       ⟨2, 0, [((c₁) / ((3 : K) * c₂)), (((-(3 : K) * c₁ * s - (20 : K) * c₁)) / ((18 : K) * c₂))]⟩,
       ⟨2, -1, [(((-(2 : K) * c₂ * c₂)) / ((5 : K) * c₁)), ((((8 : K) * (v₂ : K) * c₁ * c₂ * c₂ * s + (8 : K) * c₁ * c₂ * c₂ * s - (5 : K) * c₁ * c₂ * c₂ - (2 : K) * c₂ * c₂ * s - c₂ * c₂)) / ((25 : K) * c₁))]⟩,
       ⟨2, 0, [(((-(3 : K) * c₁)) / ((8 : K))), (((-(6 : K) * c₁ * s + (29 : K) * c₁)) / ((32 : K)))]⟩,
       ⟨2, 0, [(1 : K), (((-c₁)) / ((2 : K)))]⟩,
       ⟨2, 0, [(1 : K), ((c₁) / ((2 : K)))]⟩,
       ⟨2, 0, [(1 : K), (((-(2 : K) * c₁ * s - (3 : K) * c₁)) / ((6 : K)))]⟩,
       ⟨2, 0, [c₁, ((((v₂ : K) * c₁ * c₁ + (2 : K) * c₁ * c₁)) / ((2 : K)))]⟩,
       ⟨2, 0, [c₂, (((-(v₂ : K) * c₁ * c₂)) / ((2 : K)))]⟩,
       ⟨1, 0, [(1 : K)]⟩,
       ⟨1, 0, [c₁]⟩,
       ⟨1, 0, [c₂]⟩,
       ⟨2, 0, [(1 : K), (((-(v₂ : K) * c₁ - c₁)) / ((2 : K)))]⟩,
       ⟨2, 0, [c₁, ((((2 : K) * (v₂ : K) * c₁ * c₁ * s + (3 : K) * (v₂ : K) * c₁ * c₁ + (4 : K) * c₁ * c₁ * s + (6 : K) * c₁ * c₁)) / ((6 : K)))]⟩,
       ⟨2, 0, [c₂, (((-(2 : K) * (v₂ : K) * c₁ * c₂ * s - (3 : K) * (v₂ : K) * c₁ * c₂)) / ((6 : K)))]⟩,
       ⟨2, 0, [(1 : K), ((((2 : K) * (v₂ : K) * c₁ * s + (3 : K) * (v₂ : K) * c₁ + (2 : K) * c₁ * s + (3 : K) * c₁)) / ((6 : K)))]⟩,
       ⟨2, 0, [(((-c₁)) / (c₂)), (((-(v₂ : K) * c₁ * c₁ - c₁ * c₁ + c₁ * s + (6 : K) * c₁)) / ((2 : K) * c₂))]⟩,
       ⟨2, 0, [(-(1 : K)), ((((v₂ : K) * c₁ + c₁ + s + (6 : K))) / ((2 : K)))]⟩,
       ⟨2, 0, [((c₁) / ((3 : K) * c₂)), (((-(3 : K) * (v₂ : K) * c₁ * c₁ - (3 : K) * c₁ * c₁ - (6 : K) * c₁ * s - (38 : K) * c₁)) / ((18 : K) * c₂))]⟩,
       ⟨1, 1, [(((-(5 : K) * c₁ * c₁)) / ((2 : K) * c₂ * c₂))]⟩,
       ⟨2, 0, [(1 : K)]⟩,
       ⟨2, 0, [((((5 : K) * c₁ * c₁)) / ((8 : K) * c₂ * c₂)), ((((68 : K) * (v₂ : K) * c₁ * c₁ * c₁ * s + (30 : K) * (v₂ : K) * c₁ * c₁ * c₁ + (68 : K) * c₁ * c₁ * c₁ * s + (30 : K) * c₁ * c₁ * c₁ - (12 : K) * c₁ * c₁ * s - (21 : K) * c₁ * c₁)) / ((96 : K) * c₂ * c₂))]⟩,
       ⟨2, 0, [(((-(25 : K) * c₁ * c₁ * c₁)) / ((24 : K) * c₂ * c₂ * c₂)), (((-(380 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s + (150 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (380 : K) * c₁ * c₁ * c₁ * c₁ * s + (150 : K) * c₁ * c₁ * c₁ * c₁ + (270 : K) * c₁ * c₁ * c₁ * s - (515 : K) * c₁ * c₁ * c₁)) / ((288 : K) * c₂ * c₂ * c₂))]⟩,
       ⟨2, 0, [(((-(25 : K) * c₁ * c₁)) / ((24 : K) * c₂ * c₂)), (((-(400 : K) * (v₂ : K) * c₁ * c₁ * c₁ * s - (240 : K) * (v₂ : K) * c₁ * c₁ * c₁ - (400 : K) * c₁ * c₁ * c₁ * s - (240 : K) * c₁ * c₁ * c₁ + (300 : K) * c₁ * c₁ * s - (1055 : K) * c₁ * c₁)) / ((288 : K) * c₂ * c₂))]⟩,
       ⟨2, 0, [((((25 : K) * c₁ * c₁ * c₁)) / ((24 : K) * c₂ * c₂ * c₂)), ((((380 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s - (150 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (380 : K) * c₁ * c₁ * c₁ * c₁ * s - (150 : K) * c₁ * c₁ * c₁ * c₁ - (270 : K) * c₁ * c₁ * c₁ * s + (515 : K) * c₁ * c₁ * c₁)) / ((288 : K) * c₂ * c₂ * c₂))]⟩,
       ⟨2, 0, [((((25 : K) * c₁ * c₁ * c₁ * c₁)) / ((24 : K) * c₂ * c₂ * c₂ * c₂)), ((((380 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s - (150 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (380 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s - (150 : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (420 : K) * c₁ * c₁ * c₁ * c₁ * s - (385 : K) * c₁ * c₁ * c₁ * c₁)) / ((288 : K) * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨2, 0, [((((25 : K) * c₁ * c₁ * c₁ * c₁)) / ((24 : K) * c₂ * c₂ * c₂ * c₂)), ((((380 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s + (380 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s - (420 : K) * c₁ * c₁ * c₁ * c₁ * s - (385 : K) * c₁ * c₁ * c₁ * c₁)) / ((288 : K) * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨2, 0, [((((25 : K) * c₁ * c₁ * c₁ * c₁)) / ((36 : K) * c₂ * c₂ * c₂ * c₂)), ((((380 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s - (300 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (380 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s - (300 : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (495 : K) * c₁ * c₁ * c₁ * c₁ * s - (935 : K) * c₁ * c₁ * c₁ * c₁)) / ((432 : K) * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨2, 0, [((((5 : K) * c₁ * c₁ * c₁)) / ((4 : K) * c₂ * c₂ * c₂)), ((((78 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s + (45 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (78 : K) * c₁ * c₁ * c₁ * c₁ * s + (45 : K) * c₁ * c₁ * c₁ * c₁ - (82 : K) * c₁ * c₁ * c₁ * s - (11 : K) * c₁ * c₁ * c₁)) / ((48 : K) * c₂ * c₂ * c₂))]⟩,
       ⟨2, 0, [((((35 : K) * c₁ * c₁ * c₁)) / ((24 : K) * c₂ * c₂ * c₂)), ((((536 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s + (240 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (536 : K) * c₁ * c₁ * c₁ * c₁ * s + (240 : K) * c₁ * c₁ * c₁ * c₁ - (564 : K) * c₁ * c₁ * c₁ * s - (467 : K) * c₁ * c₁ * c₁)) / ((288 : K) * c₂ * c₂ * c₂))]⟩,
       ⟨2, 0, [(-(1 : K)), (((-(v₂ : K) * c₁ - c₁)) / ((2 : K)))]⟩,
       ⟨2, 0, [(((-(2 : K))) / ((3 : K))), ((((6 : K) * (v₂ : K) * c₁ + (6 : K) * c₁ + (3 : K) * s + (22 : K))) / ((18 : K)))]⟩,
       ⟨2, 0, [(((-(7 : K) * c₂)) / ((5 : K) * c₁)), (((-(2 : K) * (v₂ : K) * c₁ * c₂ * s - (225 : K) * (v₂ : K) * c₁ * c₂ - (2 : K) * c₁ * c₂ * s - (225 : K) * c₁ * c₂ - (12 : K) * c₂ * s - (36 : K) * c₂)) / ((150 : K) * c₁))]⟩,
       ⟨2, 0, [(-(1 : K)), ((((v₂ : K) * c₁ + c₁)) / ((2 : K)))]⟩,
       ⟨2, 0, [(((-(3 : K))) / ((2 : K))), (((-(6 : K) * (v₂ : K) * c₁ - (6 : K) * c₁ - (3 : K) * s - (22 : K))) / ((8 : K)))]⟩,
       ⟨2, 0, [(((-(5 : K) * c₁)) / ((7 : K) * c₂)), ((((2 : K) * (v₂ : K) * c₁ * c₁ * s + (225 : K) * (v₂ : K) * c₁ * c₁ + (2 : K) * c₁ * c₁ * s + (225 : K) * c₁ * c₁ + (12 : K) * c₁ * s + (36 : K) * c₁)) / ((294 : K) * c₂))]⟩,
       ⟨⟨2, 2, [(-(1 : K)), ((((v₂ : K) * c₁ + c₁)) / ((2 : K)))]⟩, ⟨1, 2, [((c₁) / ((2 : K)))]⟩, ⟨1, 0, [(((1 : K)) / (c₂))]⟩, ⟨2, 0, [(((-c₁)) / ((2 : K) * c₂)), (((-(2 : K) * (v₂ : K) * c₁ * c₁ - (2 : K) * c₁ * c₁ + c₁ * s + (6 : K) * c₁)) / ((8 : K) * c₂))]⟩⟩,
       ⟨⟨2, 0, [(-(1 : K)), (((-(v₂ : K) * c₁ - c₁)) / ((2 : K)))]⟩, ⟨2, -1, [(((-(2 : K) * c₂)) / ((7 : K))), ((((34 : K) * (v₂ : K) * c₁ * c₂ * s + (24 : K) * (v₂ : K) * c₁ * c₂ + (34 : K) * c₁ * c₂ * s + (3 : K) * c₁ * c₂ - (6 : K) * c₂ * s + (3 : K) * c₂)) / ((147 : K)))]⟩, ⟨2, 1, [(((-(5 : K) * c₁)) / ((2 : K) * c₂ * c₂)), (((-(8 : K) * (v₂ : K) * c₁ * c₁ * s - (8 : K) * c₁ * c₁ * s + (2 : K) * c₁ * s + c₁)) / ((4 : K) * c₂ * c₂))]⟩, ⟨2, 0, [(((-(5 : K) * c₁)) / ((7 : K) * c₂)), ((((2 : K) * (v₂ : K) * c₁ * c₁ * s + (225 : K) * (v₂ : K) * c₁ * c₁ + (2 : K) * c₁ * c₁ * s + (225 : K) * c₁ * c₁ + (12 : K) * c₁ * s + (36 : K) * c₁)) / ((294 : K) * c₂))]⟩⟩,
       ⟨⟨1, 0, [(((-(2 : K))) / ((3 : K)))]⟩, ⟨1, 0, [((c₁) / ((4 : K)))]⟩, ⟨1, 0, [(((7 : K)) / ((3 : K) * c₂))]⟩, ⟨1, 0, [(((-(7 : K) * c₁)) / ((8 : K) * c₂))]⟩⟩⟩ := by
  dsimp (config := { zeta := true, beta := true, iota := true, proj := true }) only [B1StepStgCond]
  try generalize h__d2 : (((2 : K) * c₁ * (s * s) * (v₂ : K)) + ((2 : K) * c₁ * (s * s)) + ((3 : K) * c₁ * s * (v₂ : K)) + ((3 : K) * c₁ * s) + ((18 : K) * c₁ * (v₂ : K)) + ((18 : K) * c₁) + ((3 : K) * (s * s)) - ((24 : K) * s)) = d__2 at *
  try generalize h__d5 : (((9 : K) * c₁ * (v₂ : K)) + ((9 : K) * c₁) - ((10 : K) * (s * s))) = d__5 at *
  try generalize h__d4 : (((3 : K) * c₁ * (v₂ : K)) + ((3 : K) * c₁) - ((2 : K) * (s * s))) = d__4 at *
  try generalize h__d3 : (((2 : K) * s) - (3 : K)) = d__3 at *
  try generalize h__d1 : ((v₂ : K) + (1 : K)) = d__1 at *
  try generalize h__d6 : (s - (3 : K)) = d__6 at *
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
     ⟨by b1_jp, ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (by norm_num : (-1 : K) ≠ 0)⟩, by b1_jp, by b1_jp,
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
private theorem c1b_D1_Bm_sub_R2_cond {K : Type u} [Field K] [CharZero K]
    (v₁ v₂ v₃ : ℤ) {c₁ c₂ s : K}
    (hc1 : c₁ ≠ 0) (hc2 : c₂ ≠ 0) (hs : s ≠ 0)
    (hv1 : v₁ = -v₂ - 2)
    (hv2 : v₂ ≤ -2)
    (hv3 : v₃ = -v₂ - 1)
    (hv_nz1 : ((v₂ : K) + (1 : K)) ≠ 0)
    (hs_nz1 : (((2 : K) * c₁ * (s * s) * (v₂ : K)) + ((2 : K) * c₁ * (s * s)) + ((3 : K) * c₁ * s * (v₂ : K)) + ((3 : K) * c₁ * s) + ((18 : K) * c₁ * (v₂ : K)) + ((18 : K) * c₁) + ((3 : K) * (s * s)) - ((24 : K) * s)) ≠ 0)
    (hs_nz2 : (((2 : K) * s) - (3 : K)) ≠ 0)
    (hs_nz3 : (((3 : K) * c₁ * (v₂ : K)) + ((3 : K) * c₁) - ((2 : K) * (s * s))) ≠ 0)
    (hs_nz4 : (((9 : K) * c₁ * (v₂ : K)) + ((9 : K) * c₁) - ((10 : K) * (s * s))) ≠ 0)
    (hs_nz5 : (s - (3 : K)) ≠ 0) :
    B1StepStgCond ⟨.XE (.TL), .XR, .XE (.TL), .XL, .XL, .XE (.TR), .XL, .XE (.TL), .XL, .XL, .XL, .XR, .XR, .XE (.TE 0), .XE (.TE 0), .XE (.TE 1)⟩ (-v₂ - 2) (v₂) (-v₂ - 1) (c₁) c₂
      ⟨(-v₁ - 1), 0, (-v₂), (v₁ - v₂)⟩ ⟨(-v₃), (v₁ + v₂ - v₃ + 2), (-2 * v₂ - 1), (v₁ - v₂)⟩ ⟨(-v₃), (v₁ + v₂ - v₃ + 2), (-2 * v₂ - 1), (v₁ - v₂)⟩
      ⟨⟨5, 1, [(1 : K)]⟩, ⟨4, 1, [(((-c₁)) / ((2 : K))), ((c₁) / ((4 : K))), (((-c₁)) / ((8 : K))), ((c₁) / ((16 : K)))]⟩, ⟨5, 0, [(((1 : K)) / (c₂))]⟩, ⟨4, 0, [(((-c₁)) / ((2 : K) * c₂)), ((c₁) / ((4 : K) * c₂)), (((-c₁)) / ((8 : K) * c₂)), ((c₁) / ((16 : K) * c₂))]⟩⟩
      ⟨⟨2, 0, [(-(1 : K)), (((-(v₂ : K) * c₁ - c₁)) / ((2 : K)))]⟩, ⟨2, -1, [(((-(2 : K) * c₂)) / ((7 : K))), ((((34 : K) * (v₂ : K) * c₁ * c₂ * s + (24 : K) * (v₂ : K) * c₁ * c₂ + (34 : K) * c₁ * c₂ * s + (3 : K) * c₁ * c₂ - (6 : K) * c₂ * s + (3 : K) * c₂)) / ((147 : K)))]⟩, ⟨2, 1, [(((-(5 : K) * c₁)) / ((2 : K) * c₂ * c₂)), (((-(8 : K) * (v₂ : K) * c₁ * c₁ * s - (8 : K) * c₁ * c₁ * s + (2 : K) * c₁ * s + c₁)) / ((4 : K) * c₂ * c₂))]⟩, ⟨2, 0, [(((-(5 : K) * c₁)) / ((7 : K) * c₂)), ((((2 : K) * (v₂ : K) * c₁ * c₁ * s + (225 : K) * (v₂ : K) * c₁ * c₁ + (2 : K) * c₁ * c₁ * s + (225 : K) * c₁ * c₁ + (12 : K) * c₁ * s + (36 : K) * c₁)) / ((294 : K) * c₂))]⟩⟩
      ⟨⟨2, 0, [(-(1 : K)), (((-(v₂ : K) * c₁ * s - c₁ * s)) / ((3 : K)))]⟩, ⟨2, -1, [(((-(3 : K) * c₂)) / ((5 : K) * s)), ((((7 : K) * (v₂ : K) * c₁ * c₂ * s + (2 : K) * c₁ * c₂ * s - (3 : K) * c₂ * s + (21 : K) * c₂)) / ((25 : K) * s))]⟩, ⟨2, 1, [(((-(2 : K) * c₁ * s)) / ((3 : K) * c₂ * c₂)), ((((2 : K) * c₁ * s)) / ((3 : K) * c₂ * c₂))]⟩, ⟨2, 0, [(((-(2 : K) * c₁)) / ((5 : K) * c₂)), ((((8 : K) * (v₂ : K) * c₁ * c₁ * s + (8 : K) * c₁ * c₁ * s - (2 : K) * c₁ * s + (24 : K) * c₁)) / ((25 : K) * c₂))]⟩⟩
      ⟨(-v₁ - 1), 0, (-v₂), (v₁ - v₂)⟩ ⟨(-v₃), (v₁ + v₂ - v₃ + 2), (-3 * v₂ - 2), (v₁ - 2 * v₂ - 1)⟩ ⟨(-v₃), (v₁ + v₂ - v₃ + 2), (-v₂), (v₁ + 1)⟩
      ⟨⟨2, 1, [(((-c₁)) / ((2 : K) * c₂)), ((c₁) / ((4 : K) * c₂))]⟩,
       ⟨2, 0, [((((5 : K) * c₁)) / ((7 : K) * c₂)), (((-(v₂ : K) * c₁ * c₁ * s - (60 : K) * (v₂ : K) * c₁ * c₁ - c₁ * c₁ * s - (60 : K) * c₁ * c₁ - (6 : K) * c₁ * s - (18 : K) * c₁)) / ((147 : K) * c₂))]⟩,
       ⟨2, 0, [((((2 : K) * c₁)) / ((5 : K) * c₂)), (((-(14 : K) * (v₂ : K) * c₁ * c₁ * s - (14 : K) * c₁ * c₁ * s + (6 : K) * c₁ * s - (72 : K) * c₁)) / ((75 : K) * c₂))]⟩,
       ⟨2, 1, [(-(1 : K)), (((-(v₂ : K) * c₁ - c₁)) / ((2 : K)))]⟩,
       ⟨2, 0, [(((-(1 : K))) / (c₂)), (((-(2 : K) * (v₂ : K) * c₁ * s * s - (2 : K) * c₁ * s * s + (9 : K) * c₁)) / ((6 : K) * c₂ * s))]⟩,
       ⟨2, 2, [(((c₁ * c₁)) / (c₂ * c₂ * c₂)), (((-(5 : K) * c₁ * c₁)) / ((2 : K) * c₂ * c₂ * c₂))]⟩,
       ⟨2, 1, [(((c₁ * c₁ * s)) / ((3 : K) * c₂ * c₂ * c₂)), (((-c₁ * c₁ * c₁ - c₁ * c₁ * s)) / ((2 : K) * c₂ * c₂ * c₂))]⟩,
       ⟨2, 0, [((((2 : K) * c₁ * c₁)) / ((7 : K) * c₂ * c₂)), (((-(34 : K) * (v₂ : K) * c₁ * c₁ * c₁ * s - (45 : K) * (v₂ : K) * c₁ * c₁ * c₁ - (34 : K) * c₁ * c₁ * c₁ * s - (45 : K) * c₁ * c₁ * c₁ + (6 : K) * c₁ * c₁ * s - (108 : K) * c₁ * c₁)) / ((147 : K) * c₂ * c₂))]⟩,
       ⟨2, 1, [(((-c₁)) / ((2 : K) * c₂)), (((-(2 : K) * (v₂ : K) * c₁ * c₁ * s - (3 : K) * (v₂ : K) * c₁ * c₁ - (2 : K) * c₁ * c₁ * s - (3 : K) * c₁ * c₁ + (3 : K) * c₁)) / ((12 : K) * c₂))]⟩,
       ⟨2, 0, [(((c₁ * c₁ * c₁)) / ((7 : K) * c₂ * c₂ * c₂)), (((-(20 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s - (45 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (20 : K) * c₁ * c₁ * c₁ * c₁ * s - (45 : K) * c₁ * c₁ * c₁ * c₁ + (6 : K) * c₁ * c₁ * c₁ * s - (129 : K) * c₁ * c₁ * c₁)) / ((294 : K) * c₂ * c₂ * c₂))]⟩,
       ⟨2, 1, [(((c₁ * c₁ * c₁)) / ((7 : K) * c₂ * c₂)), (((-(34 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s - (24 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (34 : K) * c₁ * c₁ * c₁ * c₁ * s - (24 : K) * c₁ * c₁ * c₁ * c₁ + (6 : K) * c₁ * c₁ * c₁ * s - (129 : K) * c₁ * c₁ * c₁)) / ((294 : K) * c₂ * c₂))]⟩,
       ⟨2, 0, [(((-(3 : K) * c₁)) / ((7 : K) * s)), ((((10 : K) * (v₂ : K) * c₁ * c₁ * s + (12 : K) * (v₂ : K) * c₁ * c₁ + (3 : K) * c₁ * c₁ * s + (12 : K) * c₁ * c₁ - (3 : K) * c₁ * s + (33 : K) * c₁)) / ((49 : K) * s))]⟩,
       ⟨2, -1, [((c₁) / ((7 : K))), (((-(20 : K) * (v₂ : K) * c₁ * c₁ * s * s - (24 : K) * (v₂ : K) * c₁ * c₁ * s - (20 : K) * c₁ * c₁ * s * s - (3 : K) * c₁ * c₁ * s + (63 : K) * c₁ * c₁ + (6 : K) * c₁ * s * s - (24 : K) * c₁ * s)) / ((294 : K) * s))]⟩,
       ⟨2, 1, [(((-c₁ * c₁ * c₁)) / ((7 : K) * c₂ * c₂ * c₂)), ((((20 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s + (24 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (20 : K) * c₁ * c₁ * c₁ * c₁ * s + (24 : K) * c₁ * c₁ * c₁ * c₁ - (6 : K) * c₁ * c₁ * c₁ * s + (129 : K) * c₁ * c₁ * c₁)) / ((294 : K) * c₂ * c₂ * c₂))]⟩,
       ⟨2, 1, [((c₁) / ((2 : K))), ((((v₂ : K) * c₁ * c₁ + c₁ * c₁ - c₁)) / ((4 : K)))]⟩,
       ⟨2, 0, [((c₁) / ((2 : K) * c₂)), ((((2 : K) * (v₂ : K) * c₁ * c₁ * s + (2 : K) * c₁ * c₁ * s - (3 : K) * c₁)) / ((12 : K) * c₂))]⟩,
       ⟨2, -2, [(((c₂ * c₂ * c₂)) / (c₁ * c₁)), (((c₁ * c₂ * c₂ * c₂ * s + (3 : K) * c₁ * c₂ * c₂ * c₂ + (5 : K) * c₂ * c₂ * c₂ * s)) / ((2 : K) * s * c₁ * c₁))]⟩,
       ⟨2, -1, [((((6 : K) * c₂)) / ((7 : K) * s)), (((-(34 : K) * (v₂ : K) * c₁ * c₂ * s - (45 : K) * (v₂ : K) * c₁ * c₂ - (20 : K) * c₁ * c₂ * s - (45 : K) * c₁ * c₂ + (6 : K) * c₂ * s - (45 : K) * c₂)) / ((49 : K) * s))]⟩,
       ⟨2, 0, [(1 : K), (((-(3 : K) * c₁)) / ((2 : K) * s))]⟩,
       ⟨2, 0, [(1 : K), (((c₁ * s + (3 : K) * c₁)) / ((2 : K) * s))]⟩,
       ⟨2, 0, [(1 : K), ((((2 : K) * c₁ * s * s - (9 : K) * c₁)) / ((6 : K) * s))]⟩,
       ⟨2, 0, [c₁, ((((3 : K) * (v₂ : K) * c₁ * c₁ + (6 : K) * c₁ * c₁)) / ((2 : K) * s))]⟩,
       ⟨2, 0, [c₂, (((-(3 : K) * (v₂ : K) * c₁ * c₂)) / ((2 : K) * s))]⟩,
       ⟨1, 0, [(1 : K)]⟩,
       ⟨1, 0, [c₁]⟩,
       ⟨1, 0, [c₂]⟩,
       ⟨2, 0, [(1 : K), (((-(v₂ : K) * c₁ * s - (3 : K) * (v₂ : K) * c₁ - c₁ * s - (3 : K) * c₁)) / ((2 : K) * s))]⟩,
       ⟨1, 0, [c₁]⟩,
       ⟨2, 0, [c₂, ((((2 : K) * (v₂ : K) * c₁ * c₂ * s * s - (9 : K) * (v₂ : K) * c₁ * c₂)) / ((6 : K) * s))]⟩,
       ⟨2, 0, [(1 : K), (((-(2 : K) * (v₂ : K) * c₁ * s * s + (9 : K) * (v₂ : K) * c₁ - (2 : K) * c₁ * s * s + (9 : K) * c₁)) / ((6 : K) * s))]⟩,
       ⟨2, 0, [(((-c₁)) / (c₂)), (((-(2 : K) * (v₂ : K) * c₁ * c₁ * s * s - (9 : K) * (v₂ : K) * c₁ * c₁ - (2 : K) * c₁ * c₁ * s * s - (9 : K) * c₁ * c₁)) / ((6 : K) * c₂ * s))]⟩,
       ⟨2, 0, [(-(1 : K)), (((-(2 : K) * (v₂ : K) * c₁ * s * s + (9 : K) * (v₂ : K) * c₁ - (2 : K) * c₁ * s * s + (9 : K) * c₁ - (6 : K) * s)) / ((6 : K) * s))]⟩,
       ⟨2, 0, [((c₁) / ((2 : K) * c₂)), ((((4 : K) * (v₂ : K) * c₁ * c₁ * s * s - (9 : K) * (v₂ : K) * c₁ * c₁ + (4 : K) * c₁ * c₁ * s * s - (9 : K) * c₁ * c₁ + (3 : K) * c₁ * s)) / ((12 : K) * c₂ * s))]⟩,
       ⟨1, 2, [(((c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂))]⟩,
       ⟨2, 0, [(1 : K)]⟩,
       ⟨2, 0, [((((2 : K) * c₁ * c₁)) / ((7 : K) * c₂ * c₂)), (((-(16 : K) * (v₂ : K) * c₁ * c₁ * c₁ * s * s - (15 : K) * (v₂ : K) * c₁ * c₁ * c₁ * s + (21 : K) * (v₂ : K) * c₁ * c₁ * c₁ - (16 : K) * c₁ * c₁ * c₁ * s * s - (15 : K) * c₁ * c₁ * c₁ * s + (21 : K) * c₁ * c₁ * c₁ + (2 : K) * c₁ * c₁ * s * s - (36 : K) * c₁ * c₁ * s)) / ((49 : K) * s * c₂ * c₂))]⟩,
       ⟨2, 1, [((((2 : K) * c₁ * c₁ * c₁ * c₁ * s)) / ((21 : K) * c₂ * c₂ * c₂ * c₂)), (((-(20 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (45 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s - (63 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (34 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (45 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s - (63 : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (6 : K) * c₁ * c₁ * c₁ * c₁ * s * s - (171 : K) * c₁ * c₁ * c₁ * c₁ * s)) / ((441 : K) * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨2, 0, [((((2 : K) * c₁ * c₁)) / ((7 : K) * c₂ * c₂)), (((-(34 : K) * (v₂ : K) * c₁ * c₁ * c₁ * s - (45 : K) * (v₂ : K) * c₁ * c₁ * c₁ - (34 : K) * c₁ * c₁ * c₁ * s - (45 : K) * c₁ * c₁ * c₁ + (6 : K) * c₁ * c₁ * s - (108 : K) * c₁ * c₁)) / ((147 : K) * c₂ * c₂))]⟩,
       ⟨2, 1, [(((-(2 : K) * c₁ * c₁ * c₁ * c₁ * s)) / ((21 : K) * c₂ * c₂ * c₂ * c₂)), ((((20 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s + (45 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s + (63 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (34 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s + (45 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s + (63 : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (6 : K) * c₁ * c₁ * c₁ * c₁ * s * s + (171 : K) * c₁ * c₁ * c₁ * c₁ * s)) / ((441 : K) * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨2, 1, [(((-(2 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s)) / ((21 : K) * c₂ * c₂ * c₂ * c₂ * c₂)), ((((6 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s + (66 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s + (63 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (20 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s + (66 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s + (63 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (6 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s + (171 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s)) / ((441 : K) * c₂ * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨2, 1, [(((-(2 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s)) / ((21 : K) * c₂ * c₂ * c₂ * c₂ * c₂)), ((((6 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s + (45 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s + (20 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s + (45 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s - (6 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s + (171 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s)) / ((441 : K) * c₂ * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨2, 1, [(((-(2 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s)) / ((21 : K) * c₂ * c₂ * c₂ * c₂ * c₂)), (((-(2 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s + (111 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s + (252 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (26 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s + (111 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s + (252 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (12 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s + (342 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s)) / ((882 : K) * c₂ * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨2, 0, [(((-c₁ * c₁ * c₁)) / ((7 : K) * c₂ * c₂ * c₂)), ((((2 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s * s + (29 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s + (21 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (2 : K) * c₁ * c₁ * c₁ * c₁ * s * s + (29 : K) * c₁ * c₁ * c₁ * c₁ * s + (21 : K) * c₁ * c₁ * c₁ * c₁ - (2 : K) * c₁ * c₁ * c₁ * s * s + (29 : K) * c₁ * c₁ * c₁ * s)) / ((98 : K) * s * c₂ * c₂ * c₂))]⟩,
       ⟨1, 1, [(((-(2 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s + (3 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (2 : K) * c₁ * c₁ * c₁ * c₁ * s + (3 : K) * c₁ * c₁ * c₁ * c₁)) / ((42 : K) * c₂ * c₂ * c₂))]⟩,
       ⟨2, 0, [(-(1 : K)), (((-(v₂ : K) * c₁ * s - (3 : K) * (v₂ : K) * c₁ - c₁ * s - (3 : K) * c₁)) / ((2 : K) * s))]⟩,
       ⟨2, 0, [(-(1 : K)), (((-(2 : K) * (v₂ : K) * c₁ * s * s - (3 : K) * (v₂ : K) * c₁ * s + (18 : K) * (v₂ : K) * c₁ - (2 : K) * c₁ * s * s - (3 : K) * c₁ * s + (18 : K) * c₁)) / ((12 : K) * s))]⟩,
       ⟨1, 0, [(((-(2 : K) * (v₂ : K) * c₂ * c₂ * s + (3 : K) * (v₂ : K) * c₂ * c₂ - (2 : K) * c₂ * c₂ * s + (3 : K) * c₂ * c₂)) / ((4 : K) * c₁ * s))]⟩,
       ⟨2, 0, [(-(1 : K)), ((((v₂ : K) * c₁ * s + (3 : K) * (v₂ : K) * c₁ + c₁ * s + (3 : K) * c₁)) / ((2 : K) * s))]⟩,
       ⟨2, 0, [(-(1 : K)), ((((2 : K) * (v₂ : K) * c₁ * s * s + (3 : K) * (v₂ : K) * c₁ * s - (18 : K) * (v₂ : K) * c₁ + (2 : K) * c₁ * s * s + (3 : K) * c₁ * s - (18 : K) * c₁)) / ((12 : K) * s))]⟩,
       ⟨1, 0, [(((-(4 : K) * c₁ * s)) / (((v₂ : K) + (1 : K)) * c₂ * c₂ * (((2 : K) * s) - (3 : K))))]⟩,
       ⟨⟨2, 1, [(1 : K), (((-(3 : K) * (v₂ : K) * c₁ - (3 : K) * c₁)) / ((2 : K) * s))]⟩, ⟨1, 1, [(((-c₁)) / ((2 : K)))]⟩, ⟨1, 0, [(((1 : K)) / (c₂))]⟩, ⟨2, 0, [(((-c₁)) / ((2 : K) * c₂)), (((-(2 : K) * (v₂ : K) * c₁ * c₁ * s * s + (3 : K) * (v₂ : K) * c₁ * c₁ * s - (18 : K) * (v₂ : K) * c₁ * c₁ - (2 : K) * c₁ * c₁ * s * s + (3 : K) * c₁ * c₁ * s - (18 : K) * c₁ * c₁ + (6 : K) * c₁ * s)) / ((24 : K) * c₂ * s))]⟩⟩,
       ⟨⟨1, 0, [(-(1 : K))]⟩, ⟨1, -2, [((((4 : K) * c₂ * s)) / (((v₂ : K) + (1 : K)) * c₁ * (((2 : K) * s) - (3 : K))))]⟩, ⟨1, 2, [(((c₁ * c₁)) / (c₂ * c₂ * c₂))]⟩, ⟨1, 0, [(((-(4 : K) * c₁ * s)) / (((v₂ : K) + (1 : K)) * c₂ * c₂ * (((2 : K) * s) - (3 : K))))]⟩⟩,
       ⟨⟨1, 0, [(-(1 : K))]⟩, ⟨1, -1, [(((-(6 : K) * c₂)) / ((7 : K) * s))]⟩, ⟨1, 1, [(((-(2 : K) * (v₂ : K) * c₁ * s + (3 : K) * (v₂ : K) * c₁ - (2 : K) * c₁ * s + (3 : K) * c₁)) / ((12 : K) * c₂))]⟩, ⟨1, 0, [(((-(2 : K) * (v₂ : K) * c₁ * s + (3 : K) * (v₂ : K) * c₁ - (2 : K) * c₁ * s + (3 : K) * c₁)) / ((14 : K) * s))]⟩⟩⟩ := by
  dsimp (config := { zeta := true, beta := true, iota := true, proj := true }) only [B1StepStgCond]
  try generalize h__d2 : (((2 : K) * c₁ * (s * s) * (v₂ : K)) + ((2 : K) * c₁ * (s * s)) + ((3 : K) * c₁ * s * (v₂ : K)) + ((3 : K) * c₁ * s) + ((18 : K) * c₁ * (v₂ : K)) + ((18 : K) * c₁) + ((3 : K) * (s * s)) - ((24 : K) * s)) = d__2 at *
  try generalize h__d5 : (((9 : K) * c₁ * (v₂ : K)) + ((9 : K) * c₁) - ((10 : K) * (s * s))) = d__5 at *
  try generalize h__d4 : (((3 : K) * c₁ * (v₂ : K)) + ((3 : K) * c₁) - ((2 : K) * (s * s))) = d__4 at *
  try generalize h__d3 : (((2 : K) * s) - (3 : K)) = d__3 at *
  try generalize h__d1 : ((v₂ : K) + (1 : K)) = d__1 at *
  try generalize h__d6 : (s - (3 : K)) = d__6 at *
  refine ⟨⟨by omega, by omega, by omega, by omega, by omega, by omega,
      by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
      by omega, by omega, by omega, by omega⟩,
     ⟨by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero ((by norm_num : (-1 : K) ≠ 0)) (hc2))⟩, by b1_jp,
      (by b1_om), by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (hs) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (3 : K) ≠ 0)) hc2) hc2) hc2))⟩, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero (hc1) ((by norm_num : (7 : K) ≠ 0)))⟩, by b1_jp,
      (by b1_om), by b1_jp⟩,
     ⟨⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-1 : K) ≠ 0)) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (7 : K) ≠ 0)) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-1 : K) ≠ 0)) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (7 : K) ≠ 0)) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-1 : K) ≠ 0)) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (7 : K) ≠ 0)) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero ((by norm_num : (-1 : K) ≠ 0)) hc1) (mul_ne_zero ((by norm_num : (2 : K) ≠ 0)) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero ((by norm_num : (-1 : K) ≠ 0)) hc1) (mul_ne_zero ((by norm_num : (2 : K) ≠ 0)) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      by b1_jp,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (2 : K) ≠ 0)) hc1) hc1) (mul_ne_zero (mul_ne_zero ((by norm_num : (7 : K) ≠ 0)) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩⟩,
     ⟨by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev⟩,
     ⟨by b1_jp, ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (by norm_num : (-1 : K) ≠ 0)⟩, by b1_jp, by b1_jp,
      by b1_jp, (by b1_om), by b1_jp,
      by b1_jp, by b1_jp, (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_zto, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-2 : K) ≠ 0)) hs) hc1) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (21 : K) ≠ 0)) hc2) hc2) hc2) hc2) hc2))⟩, by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_zto, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-1 : K) ≠ 0)) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (7 : K) ≠ 0)) hc2) hc2) hc2))⟩, by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_zto, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-1 : K) ≠ 0)) hv_nz1) hc1) hc1) hc1) hc1) hs_nz2) (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (42 : K) ≠ 0)) hc2) hc2) hc2))⟩, by b1_jp⟩,
     ⟨⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (2 : K) ≠ 0)) hs) hc1) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (21 : K) ≠ 0)) hc2) hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (2 : K) ≠ 0)) hs) hc1) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (21 : K) ≠ 0)) hc2) hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (2 : K) ≠ 0)) hs) hc1) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (21 : K) ≠ 0)) hc2) hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (by norm_num : (-1 : K) ≠ 0), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (by norm_num : (-1 : K) ≠ 0), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-1 : K) ≠ 0)) hv_nz1) hc2) hc2) hs_nz2) (mul_ne_zero (mul_ne_zero ((by norm_num : (4 : K) ≠ 0)) hc1) hs)), by b1_om, by b1_om, by b1_eq⟩,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp⟩⟩

set_option linter.unusedVariables false in
set_option maxHeartbeats 2400000 in
private theorem c1b_D1_Bm_sub_R3_cond {K : Type u} [Field K] [CharZero K]
    (v₁ v₂ v₃ : ℤ) {c₁ c₂ s : K}
    (hc1 : c₁ ≠ 0) (hc2 : c₂ ≠ 0) (hs : s ≠ 0)
    (hv1 : v₁ = -v₂ - 2)
    (hv2 : v₂ ≤ -2)
    (hv3 : v₃ = -v₂ - 1)
    (hv_nz1 : ((v₂ : K) + (1 : K)) ≠ 0)
    (hs_nz1 : (((2 : K) * c₁ * (s * s) * (v₂ : K)) + ((2 : K) * c₁ * (s * s)) + ((3 : K) * c₁ * s * (v₂ : K)) + ((3 : K) * c₁ * s) + ((18 : K) * c₁ * (v₂ : K)) + ((18 : K) * c₁) + ((3 : K) * (s * s)) - ((24 : K) * s)) ≠ 0)
    (hs_nz2 : (((2 : K) * s) - (3 : K)) ≠ 0)
    (hs_nz3 : (((3 : K) * c₁ * (v₂ : K)) + ((3 : K) * c₁) - ((2 : K) * (s * s))) ≠ 0)
    (hs_nz4 : (((9 : K) * c₁ * (v₂ : K)) + ((9 : K) * c₁) - ((10 : K) * (s * s))) ≠ 0)
    (hs_nz5 : (s - (3 : K)) ≠ 0) :
    B1StepStgCond ⟨.XE (.TL), .XR, .XE (.TL), .XL, .XL, .XE (.TR), .XL, .XE (.TL), .XL, .XE (.TE 1), .XL, .XR, .XR, .XE (.TL), .XE (.TL), .XE (.TL)⟩ (-v₂ - 2) (v₂) (-v₂ - 1) (c₁) c₂
      ⟨(-v₁ - 1), 0, (-v₂), (v₁ - v₂)⟩ ⟨(-2 * v₁ + v₃ - 2), (-v₁ + v₃ - 1), (-v₂), (v₁ - v₂)⟩ ⟨(-2 * v₁ + v₃ - 2), (-v₁ + v₃ - 1), (-v₁ - v₂ + v₃ - 1), (-v₂ + v₃ - 1)⟩
      ⟨⟨2, 1, [(1 : K), (((-(3 : K) * (v₂ : K) * c₁ - (3 : K) * c₁)) / ((2 : K) * s))]⟩, ⟨1, 1, [(((-c₁)) / ((2 : K)))]⟩, ⟨1, 0, [(((1 : K)) / (c₂))]⟩, ⟨2, 0, [(((-c₁)) / ((2 : K) * c₂)), (((-(2 : K) * (v₂ : K) * c₁ * c₁ * s * s + (3 : K) * (v₂ : K) * c₁ * c₁ * s - (18 : K) * (v₂ : K) * c₁ * c₁ - (2 : K) * c₁ * c₁ * s * s + (3 : K) * c₁ * c₁ * s - (18 : K) * c₁ * c₁ + (6 : K) * c₁ * s)) / ((24 : K) * c₂ * s))]⟩⟩
      ⟨⟨2, 2, [(-(1 : K)), ((((v₂ : K) * c₁ + c₁)) / ((2 : K)))]⟩, ⟨1, 2, [((c₁) / ((2 : K)))]⟩, ⟨1, 0, [(((1 : K)) / (c₂))]⟩, ⟨2, 0, [(((-c₁)) / ((2 : K) * c₂)), (((-(2 : K) * (v₂ : K) * c₁ * c₁ - (2 : K) * c₁ * c₁ + c₁ * s + (6 : K) * c₁)) / ((8 : K) * c₂))]⟩⟩
      ⟨⟨2, 2, [(-(3 : K) * s), ((v₂ : K) * c₁ * s * s + c₁ * s * s)]⟩, ⟨2, 2, [((3 : K) * c₁ * s), ((9 : K) * c₁ * s)]⟩, ⟨2, 1, [(((-(3 : K))) / (c₂)), ((((v₂ : K) * c₁ * s + (2 : K) * c₁ * s)) / (c₂))]⟩, ⟨2, 1, [((((3 : K) * c₁)) / (c₂)), ((((9 : K) * c₁)) / (c₂))]⟩⟩
      ⟨(-3 * v₁ + 2 * v₃ - 3), (-2 * v₁ + 2 * v₃ - 2), (-2 * v₁ - v₂ + 2 * v₃ - 2), (-v₁ - v₂ + 2 * v₃ - 2)⟩ ⟨(-v₃), (v₁ + v₂ - v₃ + 2), (-v₁ - 2 * v₂ + v₃ - 2), (-v₂ + v₃ - 1)⟩ ⟨(-v₃), (v₁ - v₃ + 1), (-v₂), (v₁ - v₂)⟩
      ⟨⟨2, 1, [(((-c₁)) / ((2 : K) * c₂)), (((-(2 : K) * (v₂ : K) * c₁ * c₁ * s + (3 : K) * (v₂ : K) * c₁ * c₁ - (2 : K) * c₁ * c₁ * s + (3 : K) * c₁ * c₁ + (6 : K) * c₁)) / ((24 : K) * c₂))]⟩,
       ⟨2, 2, [((c₁) / ((2 : K) * c₂)), (((-c₁ * s - (6 : K) * c₁)) / ((8 : K) * c₂))]⟩,
       ⟨1, 3, [(((-(9 : K) * c₁ * s)) / (c₂))]⟩,
       ⟨1, 3, [(-(1 : K))]⟩,
       ⟨1, 2, [(((-(3 : K) * s)) / (c₂))]⟩,
       ⟨1, 2, [((((3 : K) * c₁)) / (c₂ * c₂))]⟩,
       ⟨2, 1, [((((3 : K) * c₁)) / ((2 : K) * c₂ * c₂)), (((-(2 : K) * (v₂ : K) * c₁ * c₁ * s * s - (3 : K) * (v₂ : K) * c₁ * c₁ * s + (18 : K) * (v₂ : K) * c₁ * c₁ - (6 : K) * c₁ * c₁ * s * s - (15 : K) * c₁ * c₁ * s + (18 : K) * c₁ * c₁ - (6 : K) * c₁ * s)) / ((8 : K) * s * c₂ * c₂))]⟩,
       ⟨2, 1, [(((-(3 : K) * c₁ * c₁)) / ((2 : K) * c₂ * c₂)), (((-(6 : K) * (v₂ : K) * c₁ * c₁ * c₁ - (6 : K) * c₁ * c₁ * c₁ + (3 : K) * c₁ * c₁ * s - (18 : K) * c₁ * c₁)) / ((8 : K) * c₂ * c₂))]⟩,
       ⟨2, 5, [(((-(3 : K) * c₁ * s)) / ((2 : K) * c₂)), ((((2 : K) * (v₂ : K) * c₁ * c₁ * s * s + (9 : K) * (v₂ : K) * c₁ * c₁ * s + (2 : K) * c₁ * c₁ * s * s + (9 : K) * c₁ * c₁ * s + (6 : K) * c₁ * s)) / ((8 : K) * c₂))]⟩,
       ⟨1, 3, [(((-(9 : K) * c₁ * c₁ * c₁ * s)) / ((4 : K) * c₂ * c₂ * c₂))]⟩,
       ⟨1, 4, [(((-(3 : K) * c₁ * c₁ * c₁)) / ((4 : K) * c₂ * c₂))]⟩,
       ⟨2, 5, [((((3 : K) * c₁ * c₁ * s)) / ((2 : K) * c₂)), (((-(18 : K) * (v₂ : K) * c₁ * c₁ * c₁ - (18 : K) * c₁ * c₁ * c₁ - (3 : K) * c₁ * c₁ * s * s + (18 : K) * c₁ * c₁ * s)) / ((8 : K) * c₂))]⟩,
       ⟨1, 4, [(((-(3 : K) * c₁ * c₁ * s)) / ((4 : K) * c₂))]⟩,
       ⟨1, 6, [((((9 : K) * c₁ * c₁ * c₁ * s)) / ((4 : K) * c₂ * c₂ * c₂))]⟩,
       ⟨1, 3, [((c₁) / ((2 : K)))]⟩,
       ⟨1, 2, [((((3 : K) * c₁ * s)) / ((2 : K) * c₂))]⟩,
       ⟨1, -2, [(((c₂ * c₂)) / ((3 : K) * c₁))]⟩,
       ⟨2, 0, [(-c₁), (((-(2 : K) * (v₂ : K) * c₁ * c₁ * s * s - (9 : K) * (v₂ : K) * c₁ * c₁ * s + (18 : K) * (v₂ : K) * c₁ * c₁ - (2 : K) * c₁ * c₁ * s * s - (9 : K) * c₁ * c₁ * s + (18 : K) * c₁ * c₁ + (3 : K) * c₁ * s * s - (24 : K) * c₁ * s)) / ((12 : K) * s))]⟩,
       ⟨1, 0, [(1 : K)]⟩,
       ⟨1, 0, [(1 : K)]⟩,
       ⟨2, 0, [(1 : K), (((-c₁ * s - (3 : K) * c₁)) / ((3 : K)))]⟩,
       ⟨1, 0, [c₁]⟩,
       ⟨1, 0, [c₂]⟩,
       ⟨1, 0, [(1 : K)]⟩,
       ⟨1, 0, [c₁]⟩,
       ⟨1, 0, [c₂]⟩,
       ⟨1, 0, [(1 : K)]⟩,
       ⟨2, 0, [c₁, ((((v₂ : K) * c₁ * c₁ * s + (3 : K) * (v₂ : K) * c₁ * c₁ + (2 : K) * c₁ * c₁ * s + (6 : K) * c₁ * c₁)) / ((3 : K)))]⟩,
       ⟨1, 0, [c₂]⟩,
       ⟨1, 0, [(1 : K)]⟩,
       ⟨1, 2, [(((-(3 : K) * c₁ * s)) / (c₂))]⟩,
       ⟨1, 2, [(-(3 : K) * s)]⟩,
       ⟨1, 4, [((((9 : K) * c₁ * s * s)) / ((2 : K) * c₂))]⟩,
       ⟨1, 2, [((((3 : K) * c₁ * c₁)) / (c₂ * c₂))]⟩,
       ⟨1, 0, [(1 : K)]⟩,
       ⟨1, 1, [(((-(3 : K) * c₁ * c₁)) / ((2 : K) * c₂ * c₂))]⟩,
       ⟨1, 2, [(((-(9 : K) * c₁ * c₁ * c₁)) / ((4 : K) * c₂ * c₂ * c₂))]⟩,
       ⟨1, 2, [((((2 : K) * (v₂ : K) * c₁ * c₁ * c₁ * s * s + (3 : K) * (v₂ : K) * c₁ * c₁ * c₁ * s + (18 : K) * (v₂ : K) * c₁ * c₁ * c₁ + (2 : K) * c₁ * c₁ * c₁ * s * s + (3 : K) * c₁ * c₁ * c₁ * s + (18 : K) * c₁ * c₁ * c₁ + (3 : K) * c₁ * c₁ * s * s - (24 : K) * c₁ * c₁ * s)) / ((8 : K) * s * c₂ * c₂))]⟩,
       ⟨1, 2, [((((9 : K) * c₁ * c₁ * c₁)) / ((4 : K) * c₂ * c₂ * c₂))]⟩,
       ⟨1, 4, [((((27 : K) * c₁ * c₁ * c₁ * c₁ * s)) / ((4 : K) * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 4, [((((27 : K) * c₁ * c₁ * c₁ * c₁ * s)) / ((4 : K) * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 4, [((((27 : K) * c₁ * c₁ * c₁ * c₁ * s)) / ((8 : K) * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 3, [(((-(9 : K) * c₁ * c₁ * c₁ * s)) / ((4 : K) * c₂ * c₂ * c₂))]⟩,
       ⟨1, 3, [(((-(9 : K) * c₁ * c₁ * c₁ * s)) / ((4 : K) * c₂ * c₂ * c₂))]⟩,
       ⟨1, 0, [(-(1 : K))]⟩,
       ⟨1, 0, [(((-(1 : K))) / ((2 : K)))]⟩,
       ⟨1, -1, [((c₂) / ((3 : K) * c₁))]⟩,
       ⟨1, 0, [(-(1 : K))]⟩,
       ⟨1, 0, [(-(2 : K))]⟩,
       ⟨1, 1, [((((3 : K) * c₁)) / (c₂))]⟩,
       ⟨⟨1, 3, [(1 : K)]⟩, ⟨1, 3, [(-c₁)]⟩, ⟨1, 2, [((((3 : K) * s)) / (c₂))]⟩, ⟨1, 2, [(((-(3 : K) * c₁ * s)) / (c₂))]⟩⟩,
       ⟨⟨1, 0, [(-(1 : K))]⟩, ⟨1, -1, [(-c₂)]⟩, ⟨1, 2, [((((3 : K) * c₁)) / (c₂ * c₂))]⟩, ⟨1, 1, [((((3 : K) * c₁)) / (c₂))]⟩⟩,
       ⟨⟨1, 0, [(((-(1 : K))) / ((2 : K)))]⟩, ⟨1, 0, [((c₁) / ((2 : K)))]⟩, ⟨1, 0, [(((1 : K)) / ((2 : K) * c₂))]⟩, ⟨1, 0, [(((-c₁)) / ((2 : K) * c₂))]⟩⟩⟩ := by
  dsimp (config := { zeta := true, beta := true, iota := true, proj := true }) only [B1StepStgCond]
  try generalize h__d2 : (((2 : K) * c₁ * (s * s) * (v₂ : K)) + ((2 : K) * c₁ * (s * s)) + ((3 : K) * c₁ * s * (v₂ : K)) + ((3 : K) * c₁ * s) + ((18 : K) * c₁ * (v₂ : K)) + ((18 : K) * c₁) + ((3 : K) * (s * s)) - ((24 : K) * s)) = d__2 at *
  try generalize h__d5 : (((9 : K) * c₁ * (v₂ : K)) + ((9 : K) * c₁) - ((10 : K) * (s * s))) = d__5 at *
  try generalize h__d4 : (((3 : K) * c₁ * (v₂ : K)) + ((3 : K) * c₁) - ((2 : K) * (s * s))) = d__4 at *
  try generalize h__d3 : (((2 : K) * s) - (3 : K)) = d__3 at *
  try generalize h__d1 : ((v₂ : K) + (1 : K)) = d__1 at *
  try generalize h__d6 : (s - (3 : K)) = d__6 at *
  refine ⟨⟨by omega, by omega, by omega, by omega, by omega, by omega,
      by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
      by omega, by omega, by omega, by omega⟩,
     ⟨by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero ((by norm_num : (-3 : K) ≠ 0)) hs) (hc2))⟩, by b1_jp,
      (by b1_om), by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero ((by norm_num : (3 : K) ≠ 0)) hc1) (mul_ne_zero (mul_ne_zero ((by norm_num : (2 : K) ≠ 0)) hc2) hc2))⟩, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-3 : K) ≠ 0)) hs) hc1) hc1) (mul_ne_zero ((by norm_num : (4 : K) ≠ 0)) hc2))⟩, by b1_jp,
      (by b1_om), by b1_jp⟩,
     ⟨⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (9 : K) ≠ 0)) hs) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (4 : K) ≠ 0)) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (9 : K) ≠ 0)) hs) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (4 : K) ≠ 0)) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (9 : K) ≠ 0)) hs) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (4 : K) ≠ 0)) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-3 : K) ≠ 0)) hc1) hs) (mul_ne_zero ((by norm_num : (2 : K) ≠ 0)) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-3 : K) ≠ 0)) hc1) hs) (mul_ne_zero ((by norm_num : (2 : K) ≠ 0)) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      by b1_jp,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-3 : K) ≠ 0)) hc1) hc1) (mul_ne_zero (mul_ne_zero ((by norm_num : (2 : K) ≠ 0)) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩⟩,
     ⟨by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev⟩,
     ⟨by b1_jp, ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal mul_ne_zero ((by norm_num : (-3 : K) ≠ 0)) hs⟩, by b1_jp, by b1_jp,
      by b1_jp, (by b1_om), by b1_jp,
      by b1_jp, by b1_jp, ⟨by b1_om, by b1_om, by b1_om, by b1_zto, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (hc1) hc1) hs_nz1) (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (8 : K) ≠ 0)) hs) hc2) hc2))⟩, by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (27 : K) ≠ 0)) hs) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (8 : K) ≠ 0)) hc2) hc2) hc2) hc2))⟩, by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-9 : K) ≠ 0)) hs) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (4 : K) ≠ 0)) hc2) hc2) hc2))⟩, by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-9 : K) ≠ 0)) hs) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (4 : K) ≠ 0)) hc2) hc2) hc2))⟩, by b1_jp⟩,
     ⟨⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-27 : K) ≠ 0)) hs) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (4 : K) ≠ 0)) hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-27 : K) ≠ 0)) hs) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (4 : K) ≠ 0)) hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-27 : K) ≠ 0)) hs) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (4 : K) ≠ 0)) hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (by norm_num : (-1 : K) ≠ 0), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero ((by norm_num : (-1 : K) ≠ 0)) ((by norm_num : (2 : K) ≠ 0))), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (hc2) (mul_ne_zero ((by norm_num : (3 : K) ≠ 0)) hc1)), by b1_om, by b1_om, by b1_eq⟩,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp⟩⟩

set_option maxHeartbeats 1600000 in
theorem classB1_c1b_D1_Bm_sub_norm {K : Type u} [Field K] [CharZero K]
    {F₀ F₁ F₂ F₃ : RatFunc K} {v₁ v₂ v₃ : ℤ} {c₁ c₂ : K}
    (hc1 : c₁ ≠ 0) (hc2 : c₂ ≠ 0)
    (hF₀ : HasOrdVal F₀ 0 1) (hF₁ : HasOrdVal F₁ v₁ c₁)
    (hF₂ : HasOrdVal F₂ v₂ c₂) (hF₃ : HasOrdVal F₃ v₃ 1)
    (hv1 : v₁ = -v₂ - 2) (hv2 : v₂ ≤ -2) (hv3 : v₃ = -v₂ - 1) :
    B1NormGoal F₀ F₁ F₂ F₃ := by
  rw [hv1] at hF₁
  rw [hv3] at hF₃
  have hv_nz1 : ((v₂ : K) + (1 : K)) ≠ 0 := by
    have heq : ((v₂ : K) + (1 : K)) = (((v₂ + (1 : ℤ)) : ℤ) : K) := by push_cast; ring
    rw [heq]; exact Int.cast_ne_zero.mpr (by omega)
  let sP0 : Polynomial K := polyOfList [(((18 : K) * c₁ * (v₂ : K)) + ((18 : K) * c₁)), (((3 : K) * c₁ * (v₂ : K)) + ((3 : K) * c₁) - (24 : K)), (((2 : K) * c₁ * (v₂ : K)) + ((2 : K) * c₁) + (3 : K))]
  let sP1 : Polynomial K := polyOfList [(-3 : K), (2 : K)]
  let sP2 : Polynomial K := polyOfList [(((3 : K) * c₁ * (v₂ : K)) + ((3 : K) * c₁)), (0 : K), (-2 : K)]
  let sP3 : Polynomial K := polyOfList [(((9 : K) * c₁ * (v₂ : K)) + ((9 : K) * c₁)), (0 : K), (-10 : K)]
  let sP4 : Polynomial K := polyOfList [(-3 : K), (1 : K)]
  obtain ⟨s, hs, hs_all⟩ := exists_ne_zero_eval_ne_zero [sP0, sP1, sP2, sP3, sP4] (by
    intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl
    · exact poly_ne_zero_of_coeff 0 (by rw [polyOfList_coeff]; dsimp [listCoeff, List.getD]; exact (by have h_fac : (((18 : K) * c₁ * (v₂ : K)) + ((18 : K) * c₁)) = (18 : K) * c₁ * ((v₂ : K) + (1 : K)) := (by ring); rw [h_fac]; exact mul_ne_zero (mul_ne_zero ((by norm_num : (18 : K) ≠ 0)) hc1) hv_nz1 : (((18 : K) * c₁ * (v₂ : K)) + ((18 : K) * c₁)) ≠ 0))
    · exact poly_ne_zero_of_coeff 0 (by rw [polyOfList_coeff]; dsimp [listCoeff, List.getD]; exact (by norm_num : (-3 : K) ≠ 0))
    · exact poly_ne_zero_of_coeff 2 (by rw [polyOfList_coeff]; dsimp [listCoeff, List.getD]; exact (by norm_num : (-2 : K) ≠ 0))
    · exact poly_ne_zero_of_coeff 2 (by rw [polyOfList_coeff]; dsimp [listCoeff, List.getD]; exact (by norm_num : (-10 : K) ≠ 0))
    · exact poly_ne_zero_of_coeff 0 (by rw [polyOfList_coeff]; dsimp [listCoeff, List.getD]; exact (by norm_num : (-3 : K) ≠ 0))
  )
  have hs_nz1 : (((2 : K) * c₁ * (s * s) * (v₂ : K)) + ((2 : K) * c₁ * (s * s)) + ((3 : K) * c₁ * s * (v₂ : K)) + ((3 : K) * c₁ * s) + ((18 : K) * c₁ * (v₂ : K)) + ((18 : K) * c₁) + ((3 : K) * (s * s)) - ((24 : K) * s)) ≠ 0 := by
    have hev := hs_all sP0 (by simp)
    convert hev using 1; simp only [sP0, polyOfList, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_zero]; ring
  have hs_nz2 : (((2 : K) * s) - (3 : K)) ≠ 0 := by
    have hev := hs_all sP1 (by simp)
    convert hev using 1; simp only [sP1, polyOfList, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_zero]; ring
  have hs_nz3 : (((3 : K) * c₁ * (v₂ : K)) + ((3 : K) * c₁) - ((2 : K) * (s * s))) ≠ 0 := by
    have hev := hs_all sP2 (by simp)
    convert hev using 1; simp only [sP2, polyOfList, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_zero]; ring
  have hs_nz4 : (((9 : K) * c₁ * (v₂ : K)) + ((9 : K) * c₁) - ((10 : K) * (s * s))) ≠ 0 := by
    have hev := hs_all sP3 (by simp)
    convert hev using 1; simp only [sP3, polyOfList, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_zero]; ring
  have hs_nz5 : (s - (3 : K)) ≠ 0 := by
    have hev := hs_all sP4 (by simp)
    convert hev using 1; simp only [sP4, polyOfList, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_zero]; ring
  have hcM0 := c1b_D1_Bm_sub_M0_cond v₁ v₂ v₃ hc1 hc2 hs hv1 hv2 hv3 hv_nz1 hs_nz1 hs_nz2 hs_nz3 hs_nz4 hs_nz5
  have hM0 := mkB1CurveBlockD_xtK hF₀ hF₁ hF₂ hF₃ 5 (by b1_om) (-v₂) (-v₁ - 1) 1 (by b1_om) 0 1
    (C_k := (((1 : K)) / (c₂))) (A_k := (1 : K)) (div_ne_zero ((by norm_num : (1 : K) ≠ 0)) (hc2)) (by norm_num : (1 : K) ≠ 0) (.XE (.TE 0)) (.XE (.TL)) hcM0.1 hcM0.2.1
    (v₁ - v₂) 0 _ _ (by b1_om) (by b1_om) hcM0.2.2.1 hcM0.2.2.2
  have hcM1 := c1b_D1_Bm_sub_M1_cond v₁ v₂ v₃ hc1 hc2 hs hv1 hv2 hv3 hv_nz1 hs_nz1 hs_nz2 hs_nz3 hs_nz4 hs_nz5
  have hM1 := mkB1CurveBlockD_xtK hF₀ hF₁ hF₂ hF₃ 5 (by b1_om) (-v₂) (-v₁ - 1) 1 (by b1_om) 0 1
    (C_k := (((2 : K)) / (c₂))) (A_k := (1 : K)) (div_ne_zero ((by norm_num : (2 : K) ≠ 0)) (hc2)) (by norm_num : (1 : K) ≠ 0) (.XE (.TE 0)) (.XE (.TL)) hcM1.1 hcM1.2.1
    (v₁ - v₂) 0 _ _ (by b1_om) (by b1_om) hcM1.2.2.1 hcM1.2.2.2
  have hcM2 := c1b_D1_Bm_sub_M2_cond v₁ v₂ v₃ hc1 hc2 hs hv1 hv2 hv3 hv_nz1 hs_nz1 hs_nz2 hs_nz3 hs_nz4 hs_nz5
  have hM2 := mkB1CurveBlockD_xtK hF₀ hF₁ hF₂ hF₃ 5 (by b1_om) (-v₂) (-v₁ - 1) 1 (by b1_om) 0 1
    (C_k := (((1 : K)) / (c₂))) (A_k := s) (div_ne_zero ((by norm_num : (1 : K) ≠ 0)) (hc2)) hs (.XE (.TE 0)) (.XE (.TL)) hcM2.1 hcM2.2.1
    (v₁ - v₂) 0 _ _ (by b1_om) (by b1_om) hcM2.2.2.1 hcM2.2.2.2
  have hcM3 := c1b_D1_Bm_sub_M3_cond v₁ v₂ v₃ hc1 hc2 hs hv1 hv2 hv3 hv_nz1 hs_nz1 hs_nz2 hs_nz3 hs_nz4 hs_nz5
  have hM3 := mkB1CurveBlockD_xtK hF₀ hF₁ hF₂ hF₃ 5 (by b1_om) (-v₂) (-v₁ - 1) 1 (by b1_om) 0 1
    (C_k := (((3 : K)) / (c₂))) (A_k := (1 : K)) (div_ne_zero ((by norm_num : (3 : K) ≠ 0)) (hc2)) (by norm_num : (1 : K) ≠ 0) (.XE (.TE 0)) (.XE (.TL)) hcM3.1 hcM3.2.1
    (v₁ - v₂) 0 _ _ (by b1_om) (by b1_om) hcM3.2.2.1 hcM3.2.2.2
  have hcM4 := c1b_D1_Bm_sub_M4_cond v₁ v₂ v₃ hc1 hc2 hs hv1 hv2 hv3 hv_nz1 hs_nz1 hs_nz2 hs_nz3 hs_nz4 hs_nz5
  have hM4 := mkB1CurveBlockD_xtK hF₀ hF₁ hF₂ hF₃ 5 (by b1_om) (-v₂) (-v₁ - 1) 1 (by b1_om) 0 1
    (C_k := (((1 : K)) / (c₂))) (A_k := (3 : K)) (div_ne_zero ((by norm_num : (1 : K) ≠ 0)) (hc2)) (by norm_num : (3 : K) ≠ 0) (.XE (.TE 0)) (.XE (.TL)) hcM4.1 hcM4.2.1
    (v₁ - v₂) 0 _ _ (by b1_om) (by b1_om) hcM4.2.2.1 hcM4.2.2.2
  have hcM5 := c1b_D1_Bm_sub_M5_cond v₁ v₂ v₃ hc1 hc2 hs hv1 hv2 hv3 hv_nz1 hs_nz1 hs_nz2 hs_nz3 hs_nz4 hs_nz5
  have hM5 := mkB1CurveBlockD_xtK hF₀ hF₁ hF₂ hF₃ 5 (by b1_om) (-v₂) (-v₁ - 1) 1 (by b1_om) 0 1
    (C_k := (((2 : K)) / (c₂))) (A_k := (3 : K)) (div_ne_zero ((by norm_num : (2 : K) ≠ 0)) (hc2)) (by norm_num : (3 : K) ≠ 0) (.XE (.TE 0)) (.XE (.TL)) hcM5.1 hcM5.2.1
    (v₁ - v₂) 0 _ _ (by b1_om) (by b1_om) hcM5.2.2.1 hcM5.2.2.2
  have hL0 := b1_step_ord_xt_staged hF₀ hF₁ hF₂ hF₃ hM0.2.2 hM1.2.2 hM2.2.2 _ _ _ _ _ (c1b_D1_Bm_sub_L0_cond v₁ v₂ v₃ hc1 hc2 hs hv1 hv2 hv3 hv_nz1 hs_nz1 hs_nz2 hs_nz3 hs_nz4 hs_nz5)
  have hL1 := b1_step_ord_xt_staged hF₀ hF₁ hF₂ hF₃ hL0.2.1 hM3.2.2 hM4.2.2 _ _ _ _ _ (c1b_D1_Bm_sub_L1_cond v₁ v₂ v₃ hc1 hc2 hs hv1 hv2 hv3 hv_nz1 hs_nz1 hs_nz2 hs_nz3 hs_nz4 hs_nz5)
  have hL2 := b1_step_ord_xt_staged hF₀ hF₁ hF₂ hF₃ hL0.2.2.1 hL1.2.2.1 hM5.2.2 _ _ _ _ _ (c1b_D1_Bm_sub_L2_cond v₁ v₂ v₃ hc1 hc2 hs hv1 hv2 hv3 hv_nz1 hs_nz1 hs_nz2 hs_nz3 hs_nz4 hs_nz5)
  have hL3 := b1_step_ord_xt_staged hF₀ hF₁ hF₂ hF₃ hL0.2.2.2 hL1.2.2.2 hL2.2.2.2 _ _ _ _ _ (c1b_D1_Bm_sub_L3_cond v₁ v₂ v₃ hc1 hc2 hs hv1 hv2 hv3 hv_nz1 hs_nz1 hs_nz2 hs_nz3 hs_nz4 hs_nz5)
  have hR0 := b1_step_ord_xt_staged hF₀ hF₁ hF₂ hF₃ hM2.2.2 hM4.2.2 hM5.2.2 _ _ _ _ _ (c1b_D1_Bm_sub_R0_cond v₁ v₂ v₃ hc1 hc2 hs hv1 hv2 hv3 hv_nz1 hs_nz1 hs_nz2 hs_nz3 hs_nz4 hs_nz5)
  have hR1 := b1_step_ord_xt_staged hF₀ hF₁ hF₂ hF₃ hM1.2.2 hM3.2.2 hR0.2.2.2 _ _ _ _ _ (c1b_D1_Bm_sub_R1_cond v₁ v₂ v₃ hc1 hc2 hs hv1 hv2 hv3 hv_nz1 hs_nz1 hs_nz2 hs_nz3 hs_nz4 hs_nz5)
  have hR2 := b1_step_ord_xt_staged hF₀ hF₁ hF₂ hF₃ hM0.2.2 hR1.2.2.1 hR0.2.2.1 _ _ _ _ _ (c1b_D1_Bm_sub_R2_cond v₁ v₂ v₃ hc1 hc2 hs hv1 hv2 hv3 hv_nz1 hs_nz1 hs_nz2 hs_nz3 hs_nz4 hs_nz5)
  have hR3 := b1_step_ord_xt_staged hF₀ hF₁ hF₂ hF₃ hR2.2.1 hR1.2.1 hR0.2.1 _ _ _ _ _ (c1b_D1_Bm_sub_R3_cond v₁ v₂ v₃ hc1 hc2 hs hv1 hv2 hv3 hv_nz1 hs_nz1 hs_nz2 hs_nz3 hs_nz4 hs_nz5)
  refine finish_xt_chamber ⟨hM0.1, hM0.2.1⟩ ⟨hM1.1, hM1.2.1⟩ ⟨hM2.1, hM2.2.1⟩
    ⟨hM3.1, hM3.2.1⟩ ⟨hM4.1, hM4.2.1⟩ ⟨hM5.1, hM5.2.1⟩
    hL0.1 hL1.1 hL2.1 hL3.1 hR0.1 hR1.1 hR2.1 hR3.1 1 0 1 ?_
  simp only [leftPath, rightPath, step₁₂₃, step₁₂₄, step₁₃₄, step₂₃₄, onTriple, readTriple,
    Function.update_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Fin.isValue, Fin.reduceEq, ↓reduceIte]
  exact pgl2_of_ord_neK hL2.2.1 hR3.2.2.1 0 1 (by dsimp; omega)

set_option linter.unusedVariables false in
private theorem c1b_B0_s1b_M0_cond {K : Type u} [Field K] [CharZero K]
    (v₁ v₂ v₃ : ℤ) {c₁ c₂ s : K}
    (hc1 : c₁ ≠ 0) (hc2 : c₂ ≠ 0) (hs : s ≠ 0)
    (hv2 : v₂ = -1)
    (hd : v₁ + 2 ≤ v₃)
    (hv1ne : v₁ ≠ -1)
    (hd3 : v₁ - 2 * v₃ + 1 ≠ 0)
    (hacc : 6 * v₁ - 11 * v₃ + 6 ≠ 0)
    (hv_nz1 : ((v₁ : K) - ((2 : K) * (v₃ : K)) + (1 : K)) ≠ 0)
    (hv_nz2 : (((6 : K) * (v₁ : K)) - ((11 : K) * (v₃ : K)) + (6 : K)) ≠ 0)
    (hv_nz3 : ((v₁ : K) + (1 : K)) ≠ 0)
    (hs_nz1 : (((18 : K) * c₂ * s * (v₁ : K)) - ((33 : K) * c₂ * s * (v₃ : K)) + ((18 : K) * c₂ * s) + ((8 : K) * c₂ * (v₃ : K)) - (32 : K)) ≠ 0)
    (hs_nz2 : (((3 : K) * s) - (4 : K)) ≠ 0)
    (hs_nz3 : (((6 : K) * c₂ * s * (v₁ : K)) - ((9 : K) * c₂ * s * (v₃ : K)) + ((6 : K) * c₂ * s) + ((32 : K) * c₂ * (v₁ : K)) + ((32 : K) * c₂) - ((12 : K) * s)) ≠ 0) :
    XTCondQ (.XE (.TE 0)) 0 ((-1) * 1 + (-v₂)) ⟨4, 0, [1]⟩ ⟨4, 0, [c₂ * ((((1 : K)) / (c₂)))]⟩ ∧
    XTCondQ (.XL) (match (.XE (.TE 0) : XTMode) with | .XL => 0 | .XR => (-1) * 1 + (-v₂) | .XE _ => 0) ((v₃) * 1 + (-v₁ - 1))
      (xtAddJ (.XE (.TE 0)) ⟨4, 0, [1]⟩ ⟨4, 0, [c₂ * ((((1 : K)) / (c₂)))]⟩) ⟨4, 1, [(1 : K)]⟩ ∧
    JPDivOK ⟨4, 0, [-((c₁) * ((((1 : K)) / (c₂))))]⟩ (xtAddJ (.XL) (xtAddJ (.XE (.TE 0)) ⟨4, 0, [1]⟩ ⟨4, 0, [c₂ * ((((1 : K)) / (c₂)))]⟩) ⟨4, 1, [(1 : K)]⟩) ⟨2, 0, [(((-c₁)) / ((2 : K) * c₂))]⟩ ∧
    JPDivOK (jpMul ⟨4, 1, [(1 : K)]⟩ ⟨2, 0, [(((-c₁)) / ((2 : K) * c₂))]⟩) ⟨4, 0, [(((1 : K)) / (c₂))]⟩ ⟨2, 1, [(((-c₁)) / ((2 : K)))]⟩ := by
  try generalize h__d6 : (((6 : K) * c₂ * s * (v₁ : K)) - ((9 : K) * c₂ * s * (v₃ : K)) + ((6 : K) * c₂ * s) + ((32 : K) * c₂ * (v₁ : K)) + ((32 : K) * c₂) - ((12 : K) * s)) = d__6 at *
  try generalize h__d4 : (((18 : K) * c₂ * s * (v₁ : K)) - ((33 : K) * c₂ * s * (v₃ : K)) + ((18 : K) * c₂ * s) + ((8 : K) * c₂ * (v₃ : K)) - (32 : K)) = d__4 at *
  try generalize h__d2 : (((6 : K) * (v₁ : K)) - ((11 : K) * (v₃ : K)) + (6 : K)) = d__2 at *
  try generalize h__d1 : ((v₁ : K) - ((2 : K) * (v₃ : K)) + (1 : K)) = d__1 at *
  try generalize h__d5 : (((3 : K) * s) - (4 : K)) = d__5 at *
  try generalize h__d3 : ((v₁ : K) + (1 : K)) = d__3 at *
  refine ⟨⟨by b1_om, by b1_om, by b1_om, by b1_zto, by b1_nz_goal (by norm_num : (2 : K) ≠ 0)⟩, (by b1_om),
    ⟨by b1_om, by b1_nz_goal (by norm_num : (2 : K) ≠ 0), by b1_om, by b1_om, by b1_eq⟩,
    ⟨by b1_om, by b1_nz_goal (div_ne_zero ((by norm_num : (1 : K) ≠ 0)) (hc2)), by b1_om, by b1_om, by b1_eq⟩⟩

set_option linter.unusedVariables false in
private theorem c1b_B0_s1b_M1_cond {K : Type u} [Field K] [CharZero K]
    (v₁ v₂ v₃ : ℤ) {c₁ c₂ s : K}
    (hc1 : c₁ ≠ 0) (hc2 : c₂ ≠ 0) (hs : s ≠ 0)
    (hv2 : v₂ = -1)
    (hd : v₁ + 2 ≤ v₃)
    (hv1ne : v₁ ≠ -1)
    (hd3 : v₁ - 2 * v₃ + 1 ≠ 0)
    (hacc : 6 * v₁ - 11 * v₃ + 6 ≠ 0)
    (hv_nz1 : ((v₁ : K) - ((2 : K) * (v₃ : K)) + (1 : K)) ≠ 0)
    (hv_nz2 : (((6 : K) * (v₁ : K)) - ((11 : K) * (v₃ : K)) + (6 : K)) ≠ 0)
    (hv_nz3 : ((v₁ : K) + (1 : K)) ≠ 0)
    (hs_nz1 : (((18 : K) * c₂ * s * (v₁ : K)) - ((33 : K) * c₂ * s * (v₃ : K)) + ((18 : K) * c₂ * s) + ((8 : K) * c₂ * (v₃ : K)) - (32 : K)) ≠ 0)
    (hs_nz2 : (((3 : K) * s) - (4 : K)) ≠ 0)
    (hs_nz3 : (((6 : K) * c₂ * s * (v₁ : K)) - ((9 : K) * c₂ * s * (v₃ : K)) + ((6 : K) * c₂ * s) + ((32 : K) * c₂ * (v₁ : K)) + ((32 : K) * c₂) - ((12 : K) * s)) ≠ 0) :
    XTCondQ (.XE (.TE 0)) 0 ((-1) * 1 + (-v₂)) ⟨4, 0, [1]⟩ ⟨4, 0, [c₂ * ((((2 : K)) / (c₂)))]⟩ ∧
    XTCondQ (.XL) (match (.XE (.TE 0) : XTMode) with | .XL => 0 | .XR => (-1) * 1 + (-v₂) | .XE _ => 0) ((v₃) * 1 + (-v₁ - 1))
      (xtAddJ (.XE (.TE 0)) ⟨4, 0, [1]⟩ ⟨4, 0, [c₂ * ((((2 : K)) / (c₂)))]⟩) ⟨4, 1, [s]⟩ ∧
    JPDivOK ⟨4, 0, [-((c₁) * ((((2 : K)) / (c₂))))]⟩ (xtAddJ (.XL) (xtAddJ (.XE (.TE 0)) ⟨4, 0, [1]⟩ ⟨4, 0, [c₂ * ((((2 : K)) / (c₂)))]⟩) ⟨4, 1, [s]⟩) ⟨2, 0, [(((-(2 : K) * c₁)) / ((3 : K) * c₂))]⟩ ∧
    JPDivOK (jpMul ⟨4, 1, [s]⟩ ⟨2, 0, [(((-(2 : K) * c₁)) / ((3 : K) * c₂))]⟩) ⟨4, 0, [(((2 : K)) / (c₂))]⟩ ⟨2, 1, [(((-c₁ * s)) / ((3 : K)))]⟩ := by
  try generalize h__d6 : (((6 : K) * c₂ * s * (v₁ : K)) - ((9 : K) * c₂ * s * (v₃ : K)) + ((6 : K) * c₂ * s) + ((32 : K) * c₂ * (v₁ : K)) + ((32 : K) * c₂) - ((12 : K) * s)) = d__6 at *
  try generalize h__d4 : (((18 : K) * c₂ * s * (v₁ : K)) - ((33 : K) * c₂ * s * (v₃ : K)) + ((18 : K) * c₂ * s) + ((8 : K) * c₂ * (v₃ : K)) - (32 : K)) = d__4 at *
  try generalize h__d2 : (((6 : K) * (v₁ : K)) - ((11 : K) * (v₃ : K)) + (6 : K)) = d__2 at *
  try generalize h__d1 : ((v₁ : K) - ((2 : K) * (v₃ : K)) + (1 : K)) = d__1 at *
  try generalize h__d5 : (((3 : K) * s) - (4 : K)) = d__5 at *
  try generalize h__d3 : ((v₁ : K) + (1 : K)) = d__3 at *
  refine ⟨⟨by b1_om, by b1_om, by b1_om, by b1_zto, by b1_nz_goal (by norm_num : (3 : K) ≠ 0)⟩, (by b1_om),
    ⟨by b1_om, by b1_nz_goal (by norm_num : (3 : K) ≠ 0), by b1_om, by b1_om, by b1_eq⟩,
    ⟨by b1_om, by b1_nz_goal (div_ne_zero ((by norm_num : (2 : K) ≠ 0)) (hc2)), by b1_om, by b1_om, by b1_eq⟩⟩

set_option linter.unusedVariables false in
private theorem c1b_B0_s1b_M2_cond {K : Type u} [Field K] [CharZero K]
    (v₁ v₂ v₃ : ℤ) {c₁ c₂ s : K}
    (hc1 : c₁ ≠ 0) (hc2 : c₂ ≠ 0) (hs : s ≠ 0)
    (hv2 : v₂ = -1)
    (hd : v₁ + 2 ≤ v₃)
    (hv1ne : v₁ ≠ -1)
    (hd3 : v₁ - 2 * v₃ + 1 ≠ 0)
    (hacc : 6 * v₁ - 11 * v₃ + 6 ≠ 0)
    (hv_nz1 : ((v₁ : K) - ((2 : K) * (v₃ : K)) + (1 : K)) ≠ 0)
    (hv_nz2 : (((6 : K) * (v₁ : K)) - ((11 : K) * (v₃ : K)) + (6 : K)) ≠ 0)
    (hv_nz3 : ((v₁ : K) + (1 : K)) ≠ 0)
    (hs_nz1 : (((18 : K) * c₂ * s * (v₁ : K)) - ((33 : K) * c₂ * s * (v₃ : K)) + ((18 : K) * c₂ * s) + ((8 : K) * c₂ * (v₃ : K)) - (32 : K)) ≠ 0)
    (hs_nz2 : (((3 : K) * s) - (4 : K)) ≠ 0)
    (hs_nz3 : (((6 : K) * c₂ * s * (v₁ : K)) - ((9 : K) * c₂ * s * (v₃ : K)) + ((6 : K) * c₂ * s) + ((32 : K) * c₂ * (v₁ : K)) + ((32 : K) * c₂) - ((12 : K) * s)) ≠ 0) :
    XTCondQ (.XE (.TE 0)) 0 ((-1) * 1 + (-v₂)) ⟨4, 0, [1]⟩ ⟨4, 0, [c₂ * ((((1 : K)) / (c₂)))]⟩ ∧
    XTCondQ (.XL) (match (.XE (.TE 0) : XTMode) with | .XL => 0 | .XR => (-1) * 1 + (-v₂) | .XE _ => 0) ((v₃) * 1 + (-v₁ - 1))
      (xtAddJ (.XE (.TE 0)) ⟨4, 0, [1]⟩ ⟨4, 0, [c₂ * ((((1 : K)) / (c₂)))]⟩) ⟨4, 1, [(2 : K)]⟩ ∧
    JPDivOK ⟨4, 0, [-((c₁) * ((((1 : K)) / (c₂))))]⟩ (xtAddJ (.XL) (xtAddJ (.XE (.TE 0)) ⟨4, 0, [1]⟩ ⟨4, 0, [c₂ * ((((1 : K)) / (c₂)))]⟩) ⟨4, 1, [(2 : K)]⟩) ⟨2, 0, [(((-c₁)) / ((2 : K) * c₂))]⟩ ∧
    JPDivOK (jpMul ⟨4, 1, [(2 : K)]⟩ ⟨2, 0, [(((-c₁)) / ((2 : K) * c₂))]⟩) ⟨4, 0, [(((1 : K)) / (c₂))]⟩ ⟨2, 1, [(-c₁)]⟩ := by
  try generalize h__d6 : (((6 : K) * c₂ * s * (v₁ : K)) - ((9 : K) * c₂ * s * (v₃ : K)) + ((6 : K) * c₂ * s) + ((32 : K) * c₂ * (v₁ : K)) + ((32 : K) * c₂) - ((12 : K) * s)) = d__6 at *
  try generalize h__d4 : (((18 : K) * c₂ * s * (v₁ : K)) - ((33 : K) * c₂ * s * (v₃ : K)) + ((18 : K) * c₂ * s) + ((8 : K) * c₂ * (v₃ : K)) - (32 : K)) = d__4 at *
  try generalize h__d2 : (((6 : K) * (v₁ : K)) - ((11 : K) * (v₃ : K)) + (6 : K)) = d__2 at *
  try generalize h__d1 : ((v₁ : K) - ((2 : K) * (v₃ : K)) + (1 : K)) = d__1 at *
  try generalize h__d5 : (((3 : K) * s) - (4 : K)) = d__5 at *
  try generalize h__d3 : ((v₁ : K) + (1 : K)) = d__3 at *
  refine ⟨⟨by b1_om, by b1_om, by b1_om, by b1_zto, by b1_nz_goal (by norm_num : (2 : K) ≠ 0)⟩, (by b1_om),
    ⟨by b1_om, by b1_nz_goal (by norm_num : (2 : K) ≠ 0), by b1_om, by b1_om, by b1_eq⟩,
    ⟨by b1_om, by b1_nz_goal (div_ne_zero ((by norm_num : (1 : K) ≠ 0)) (hc2)), by b1_om, by b1_om, by b1_eq⟩⟩

set_option linter.unusedVariables false in
private theorem c1b_B0_s1b_M3_cond {K : Type u} [Field K] [CharZero K]
    (v₁ v₂ v₃ : ℤ) {c₁ c₂ s : K}
    (hc1 : c₁ ≠ 0) (hc2 : c₂ ≠ 0) (hs : s ≠ 0)
    (hv2 : v₂ = -1)
    (hd : v₁ + 2 ≤ v₃)
    (hv1ne : v₁ ≠ -1)
    (hd3 : v₁ - 2 * v₃ + 1 ≠ 0)
    (hacc : 6 * v₁ - 11 * v₃ + 6 ≠ 0)
    (hv_nz1 : ((v₁ : K) - ((2 : K) * (v₃ : K)) + (1 : K)) ≠ 0)
    (hv_nz2 : (((6 : K) * (v₁ : K)) - ((11 : K) * (v₃ : K)) + (6 : K)) ≠ 0)
    (hv_nz3 : ((v₁ : K) + (1 : K)) ≠ 0)
    (hs_nz1 : (((18 : K) * c₂ * s * (v₁ : K)) - ((33 : K) * c₂ * s * (v₃ : K)) + ((18 : K) * c₂ * s) + ((8 : K) * c₂ * (v₃ : K)) - (32 : K)) ≠ 0)
    (hs_nz2 : (((3 : K) * s) - (4 : K)) ≠ 0)
    (hs_nz3 : (((6 : K) * c₂ * s * (v₁ : K)) - ((9 : K) * c₂ * s * (v₃ : K)) + ((6 : K) * c₂ * s) + ((32 : K) * c₂ * (v₁ : K)) + ((32 : K) * c₂) - ((12 : K) * s)) ≠ 0) :
    XTCondQ (.XE (.TE 0)) 0 ((-1) * 1 + (-v₂)) ⟨4, 0, [1]⟩ ⟨4, 0, [c₂ * ((((3 : K)) / (c₂)))]⟩ ∧
    XTCondQ (.XL) (match (.XE (.TE 0) : XTMode) with | .XL => 0 | .XR => (-1) * 1 + (-v₂) | .XE _ => 0) ((v₃) * 1 + (-v₁ - 1))
      (xtAddJ (.XE (.TE 0)) ⟨4, 0, [1]⟩ ⟨4, 0, [c₂ * ((((3 : K)) / (c₂)))]⟩) ⟨4, 1, [(1 : K)]⟩ ∧
    JPDivOK ⟨4, 0, [-((c₁) * ((((3 : K)) / (c₂))))]⟩ (xtAddJ (.XL) (xtAddJ (.XE (.TE 0)) ⟨4, 0, [1]⟩ ⟨4, 0, [c₂ * ((((3 : K)) / (c₂)))]⟩) ⟨4, 1, [(1 : K)]⟩) ⟨2, 0, [(((-(3 : K) * c₁)) / ((4 : K) * c₂))]⟩ ∧
    JPDivOK (jpMul ⟨4, 1, [(1 : K)]⟩ ⟨2, 0, [(((-(3 : K) * c₁)) / ((4 : K) * c₂))]⟩) ⟨4, 0, [(((3 : K)) / (c₂))]⟩ ⟨2, 1, [(((-c₁)) / ((4 : K)))]⟩ := by
  try generalize h__d6 : (((6 : K) * c₂ * s * (v₁ : K)) - ((9 : K) * c₂ * s * (v₃ : K)) + ((6 : K) * c₂ * s) + ((32 : K) * c₂ * (v₁ : K)) + ((32 : K) * c₂) - ((12 : K) * s)) = d__6 at *
  try generalize h__d4 : (((18 : K) * c₂ * s * (v₁ : K)) - ((33 : K) * c₂ * s * (v₃ : K)) + ((18 : K) * c₂ * s) + ((8 : K) * c₂ * (v₃ : K)) - (32 : K)) = d__4 at *
  try generalize h__d2 : (((6 : K) * (v₁ : K)) - ((11 : K) * (v₃ : K)) + (6 : K)) = d__2 at *
  try generalize h__d1 : ((v₁ : K) - ((2 : K) * (v₃ : K)) + (1 : K)) = d__1 at *
  try generalize h__d5 : (((3 : K) * s) - (4 : K)) = d__5 at *
  try generalize h__d3 : ((v₁ : K) + (1 : K)) = d__3 at *
  refine ⟨⟨by b1_om, by b1_om, by b1_om, by b1_zto, by b1_nz_goal (by norm_num : (4 : K) ≠ 0)⟩, (by b1_om),
    ⟨by b1_om, by b1_nz_goal (by norm_num : (4 : K) ≠ 0), by b1_om, by b1_om, by b1_eq⟩,
    ⟨by b1_om, by b1_nz_goal (div_ne_zero ((by norm_num : (3 : K) ≠ 0)) (hc2)), by b1_om, by b1_om, by b1_eq⟩⟩

set_option linter.unusedVariables false in
private theorem c1b_B0_s1b_M4_cond {K : Type u} [Field K] [CharZero K]
    (v₁ v₂ v₃ : ℤ) {c₁ c₂ s : K}
    (hc1 : c₁ ≠ 0) (hc2 : c₂ ≠ 0) (hs : s ≠ 0)
    (hv2 : v₂ = -1)
    (hd : v₁ + 2 ≤ v₃)
    (hv1ne : v₁ ≠ -1)
    (hd3 : v₁ - 2 * v₃ + 1 ≠ 0)
    (hacc : 6 * v₁ - 11 * v₃ + 6 ≠ 0)
    (hv_nz1 : ((v₁ : K) - ((2 : K) * (v₃ : K)) + (1 : K)) ≠ 0)
    (hv_nz2 : (((6 : K) * (v₁ : K)) - ((11 : K) * (v₃ : K)) + (6 : K)) ≠ 0)
    (hv_nz3 : ((v₁ : K) + (1 : K)) ≠ 0)
    (hs_nz1 : (((18 : K) * c₂ * s * (v₁ : K)) - ((33 : K) * c₂ * s * (v₃ : K)) + ((18 : K) * c₂ * s) + ((8 : K) * c₂ * (v₃ : K)) - (32 : K)) ≠ 0)
    (hs_nz2 : (((3 : K) * s) - (4 : K)) ≠ 0)
    (hs_nz3 : (((6 : K) * c₂ * s * (v₁ : K)) - ((9 : K) * c₂ * s * (v₃ : K)) + ((6 : K) * c₂ * s) + ((32 : K) * c₂ * (v₁ : K)) + ((32 : K) * c₂) - ((12 : K) * s)) ≠ 0) :
    XTCondQ (.XE (.TE 0)) 0 ((-1) * 1 + (-v₂)) ⟨4, 0, [1]⟩ ⟨4, 0, [c₂ * ((((1 : K)) / (c₂)))]⟩ ∧
    XTCondQ (.XL) (match (.XE (.TE 0) : XTMode) with | .XL => 0 | .XR => (-1) * 1 + (-v₂) | .XE _ => 0) ((v₃) * 1 + (-v₁ - 1))
      (xtAddJ (.XE (.TE 0)) ⟨4, 0, [1]⟩ ⟨4, 0, [c₂ * ((((1 : K)) / (c₂)))]⟩) ⟨4, 1, [(3 : K)]⟩ ∧
    JPDivOK ⟨4, 0, [-((c₁) * ((((1 : K)) / (c₂))))]⟩ (xtAddJ (.XL) (xtAddJ (.XE (.TE 0)) ⟨4, 0, [1]⟩ ⟨4, 0, [c₂ * ((((1 : K)) / (c₂)))]⟩) ⟨4, 1, [(3 : K)]⟩) ⟨2, 0, [(((-c₁)) / ((2 : K) * c₂))]⟩ ∧
    JPDivOK (jpMul ⟨4, 1, [(3 : K)]⟩ ⟨2, 0, [(((-c₁)) / ((2 : K) * c₂))]⟩) ⟨4, 0, [(((1 : K)) / (c₂))]⟩ ⟨2, 1, [(((-(3 : K) * c₁)) / ((2 : K)))]⟩ := by
  try generalize h__d6 : (((6 : K) * c₂ * s * (v₁ : K)) - ((9 : K) * c₂ * s * (v₃ : K)) + ((6 : K) * c₂ * s) + ((32 : K) * c₂ * (v₁ : K)) + ((32 : K) * c₂) - ((12 : K) * s)) = d__6 at *
  try generalize h__d4 : (((18 : K) * c₂ * s * (v₁ : K)) - ((33 : K) * c₂ * s * (v₃ : K)) + ((18 : K) * c₂ * s) + ((8 : K) * c₂ * (v₃ : K)) - (32 : K)) = d__4 at *
  try generalize h__d2 : (((6 : K) * (v₁ : K)) - ((11 : K) * (v₃ : K)) + (6 : K)) = d__2 at *
  try generalize h__d1 : ((v₁ : K) - ((2 : K) * (v₃ : K)) + (1 : K)) = d__1 at *
  try generalize h__d5 : (((3 : K) * s) - (4 : K)) = d__5 at *
  try generalize h__d3 : ((v₁ : K) + (1 : K)) = d__3 at *
  refine ⟨⟨by b1_om, by b1_om, by b1_om, by b1_zto, by b1_nz_goal (by norm_num : (2 : K) ≠ 0)⟩, (by b1_om),
    ⟨by b1_om, by b1_nz_goal (by norm_num : (2 : K) ≠ 0), by b1_om, by b1_om, by b1_eq⟩,
    ⟨by b1_om, by b1_nz_goal (div_ne_zero ((by norm_num : (1 : K) ≠ 0)) (hc2)), by b1_om, by b1_om, by b1_eq⟩⟩

set_option linter.unusedVariables false in
private theorem c1b_B0_s1b_M5_cond {K : Type u} [Field K] [CharZero K]
    (v₁ v₂ v₃ : ℤ) {c₁ c₂ s : K}
    (hc1 : c₁ ≠ 0) (hc2 : c₂ ≠ 0) (hs : s ≠ 0)
    (hv2 : v₂ = -1)
    (hd : v₁ + 2 ≤ v₃)
    (hv1ne : v₁ ≠ -1)
    (hd3 : v₁ - 2 * v₃ + 1 ≠ 0)
    (hacc : 6 * v₁ - 11 * v₃ + 6 ≠ 0)
    (hv_nz1 : ((v₁ : K) - ((2 : K) * (v₃ : K)) + (1 : K)) ≠ 0)
    (hv_nz2 : (((6 : K) * (v₁ : K)) - ((11 : K) * (v₃ : K)) + (6 : K)) ≠ 0)
    (hv_nz3 : ((v₁ : K) + (1 : K)) ≠ 0)
    (hs_nz1 : (((18 : K) * c₂ * s * (v₁ : K)) - ((33 : K) * c₂ * s * (v₃ : K)) + ((18 : K) * c₂ * s) + ((8 : K) * c₂ * (v₃ : K)) - (32 : K)) ≠ 0)
    (hs_nz2 : (((3 : K) * s) - (4 : K)) ≠ 0)
    (hs_nz3 : (((6 : K) * c₂ * s * (v₁ : K)) - ((9 : K) * c₂ * s * (v₃ : K)) + ((6 : K) * c₂ * s) + ((32 : K) * c₂ * (v₁ : K)) + ((32 : K) * c₂) - ((12 : K) * s)) ≠ 0) :
    XTCondQ (.XE (.TE 0)) 0 ((-1) * 1 + (-v₂)) ⟨4, 0, [1]⟩ ⟨4, 0, [c₂ * ((((2 : K)) / (c₂)))]⟩ ∧
    XTCondQ (.XL) (match (.XE (.TE 0) : XTMode) with | .XL => 0 | .XR => (-1) * 1 + (-v₂) | .XE _ => 0) ((v₃) * 1 + (-v₁ - 1))
      (xtAddJ (.XE (.TE 0)) ⟨4, 0, [1]⟩ ⟨4, 0, [c₂ * ((((2 : K)) / (c₂)))]⟩) ⟨4, 1, [(3 : K)]⟩ ∧
    JPDivOK ⟨4, 0, [-((c₁) * ((((2 : K)) / (c₂))))]⟩ (xtAddJ (.XL) (xtAddJ (.XE (.TE 0)) ⟨4, 0, [1]⟩ ⟨4, 0, [c₂ * ((((2 : K)) / (c₂)))]⟩) ⟨4, 1, [(3 : K)]⟩) ⟨2, 0, [(((-(2 : K) * c₁)) / ((3 : K) * c₂))]⟩ ∧
    JPDivOK (jpMul ⟨4, 1, [(3 : K)]⟩ ⟨2, 0, [(((-(2 : K) * c₁)) / ((3 : K) * c₂))]⟩) ⟨4, 0, [(((2 : K)) / (c₂))]⟩ ⟨2, 1, [(-c₁)]⟩ := by
  try generalize h__d6 : (((6 : K) * c₂ * s * (v₁ : K)) - ((9 : K) * c₂ * s * (v₃ : K)) + ((6 : K) * c₂ * s) + ((32 : K) * c₂ * (v₁ : K)) + ((32 : K) * c₂) - ((12 : K) * s)) = d__6 at *
  try generalize h__d4 : (((18 : K) * c₂ * s * (v₁ : K)) - ((33 : K) * c₂ * s * (v₃ : K)) + ((18 : K) * c₂ * s) + ((8 : K) * c₂ * (v₃ : K)) - (32 : K)) = d__4 at *
  try generalize h__d2 : (((6 : K) * (v₁ : K)) - ((11 : K) * (v₃ : K)) + (6 : K)) = d__2 at *
  try generalize h__d1 : ((v₁ : K) - ((2 : K) * (v₃ : K)) + (1 : K)) = d__1 at *
  try generalize h__d5 : (((3 : K) * s) - (4 : K)) = d__5 at *
  try generalize h__d3 : ((v₁ : K) + (1 : K)) = d__3 at *
  refine ⟨⟨by b1_om, by b1_om, by b1_om, by b1_zto, by b1_nz_goal (by norm_num : (3 : K) ≠ 0)⟩, (by b1_om),
    ⟨by b1_om, by b1_nz_goal (by norm_num : (3 : K) ≠ 0), by b1_om, by b1_om, by b1_eq⟩,
    ⟨by b1_om, by b1_nz_goal (div_ne_zero ((by norm_num : (2 : K) ≠ 0)) (hc2)), by b1_om, by b1_om, by b1_eq⟩⟩

set_option linter.unusedVariables false in
set_option maxHeartbeats 2400000 in
private theorem c1b_B0_s1b_L0_cond {K : Type u} [Field K] [CharZero K]
    (v₁ v₂ v₃ : ℤ) {c₁ c₂ s : K}
    (hc1 : c₁ ≠ 0) (hc2 : c₂ ≠ 0) (hs : s ≠ 0)
    (hv2 : v₂ = -1)
    (hd : v₁ + 2 ≤ v₃)
    (hv1ne : v₁ ≠ -1)
    (hd3 : v₁ - 2 * v₃ + 1 ≠ 0)
    (hacc : 6 * v₁ - 11 * v₃ + 6 ≠ 0)
    (hv_nz1 : ((v₁ : K) - ((2 : K) * (v₃ : K)) + (1 : K)) ≠ 0)
    (hv_nz2 : (((6 : K) * (v₁ : K)) - ((11 : K) * (v₃ : K)) + (6 : K)) ≠ 0)
    (hv_nz3 : ((v₁ : K) + (1 : K)) ≠ 0)
    (hs_nz1 : (((18 : K) * c₂ * s * (v₁ : K)) - ((33 : K) * c₂ * s * (v₃ : K)) + ((18 : K) * c₂ * s) + ((8 : K) * c₂ * (v₃ : K)) - (32 : K)) ≠ 0)
    (hs_nz2 : (((3 : K) * s) - (4 : K)) ≠ 0)
    (hs_nz3 : (((6 : K) * c₂ * s * (v₁ : K)) - ((9 : K) * c₂ * s * (v₃ : K)) + ((6 : K) * c₂ * s) + ((32 : K) * c₂ * (v₁ : K)) + ((32 : K) * c₂) - ((12 : K) * s)) ≠ 0) :
    B1StepStgCond ⟨.XE (.TL), .XR, .XE (.TL), .XL, .XL, .XE (.TR), .XL, .XL, .XE (.TL), .XE (.TE 0), .XE (.TL), .XE (.TR), .XR, .XL, .XE (.TE 0), .XL⟩ (v₁) (-1) (v₃) (c₁) c₂
      ⟨(-v₁ - 1), 0, (-v₂), (v₁ - v₂)⟩ ⟨(-v₁ - 1), 0, (-v₂), (v₁ - v₂)⟩ ⟨(-v₁ - 1), 0, (-v₂), (v₁ - v₂)⟩
      ⟨⟨4, 1, [(1 : K)]⟩, ⟨2, 1, [(((-c₁)) / ((2 : K)))]⟩, ⟨4, 0, [(((1 : K)) / (c₂))]⟩, ⟨2, 0, [(((-c₁)) / ((2 : K) * c₂))]⟩⟩
      ⟨⟨4, 1, [s]⟩, ⟨2, 1, [(((-c₁ * s)) / ((3 : K)))]⟩, ⟨4, 0, [(((2 : K)) / (c₂))]⟩, ⟨2, 0, [(((-(2 : K) * c₁)) / ((3 : K) * c₂))]⟩⟩
      ⟨⟨4, 1, [(2 : K)]⟩, ⟨2, 1, [(-c₁)]⟩, ⟨4, 0, [(((1 : K)) / (c₂))]⟩, ⟨2, 0, [(((-c₁)) / ((2 : K) * c₂))]⟩⟩
      ⟨(-2 * v₁ + v₃ - 2), (-v₁ + v₃ - 1), (-v₁ - v₂ + v₃ - 1), (-v₂ + v₃ - 1)⟩ ⟨(-v₃), (v₁ - v₃ + 1), (-2 * v₂ - 1), (v₁ - 2 * v₂ - 1)⟩ ⟨(-v₃), (v₁ - v₃ + 1), 1, (v₁ + 1)⟩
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
       ⟨2, 0, [c₂, (c₁ * c₂)]⟩,
       ⟨1, 0, [(1 : K)]⟩,
       ⟨2, 1, [((((2 : K) * c₁)) / (c₂)), (((-(2 : K) * (v₁ : K) * c₁ * c₁ - (2 : K) * c₁ * c₁)) / (c₂))]⟩,
       ⟨1, 1, [(2 : K)]⟩,
       ⟨1, 2, [((((2 : K) * c₁)) / (c₂))]⟩,
       ⟨1, 1, [(((-c₁ * c₁)) / (c₂ * c₂))]⟩,
       ⟨2, 0, [(1 : K), (((-c₁)) / (c₂))]⟩,
       ⟨1, 0, [(((c₁ * c₁)) / ((3 : K) * c₂ * c₂))]⟩,
       ⟨2, 0, [(((-c₁ * c₁ * c₁)) / ((6 : K) * c₂ * c₂ * c₂))]⟩,
       ⟨1, 0, [(((-c₁ * c₁)) / ((6 : K) * c₂ * c₂))]⟩,
       ⟨2, 0, [(((c₁ * c₁ * c₁)) / ((6 : K) * c₂ * c₂ * c₂))]⟩,
       ⟨2, 1, [(((-c₁ * c₁ * c₁ * c₁)) / ((3 : K) * c₂ * c₂ * c₂ * c₂)), ((((v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ - (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ + c₁ * c₁ * c₁ * c₁ * c₁ * c₂ + c₁ * c₁ * c₁ * c₁ * c₁)) / ((3 : K) * c₂ * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨2, 1, [(((-c₁ * c₁ * c₁ * c₁)) / ((3 : K) * c₂ * c₂ * c₂ * c₂)), ((((v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + c₁ * c₁ * c₁ * c₁ * c₁)) / ((3 : K) * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨2, 1, [(((-c₁ * c₁ * c₁ * c₁)) / ((6 : K) * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 1, [(((-(2 : K) * c₁ * c₁ * c₁)) / ((3 : K) * c₂ * c₂ * c₂))]⟩,
       ⟨1, 1, [(((-(2 : K) * c₁ * c₁ * c₁)) / ((3 : K) * c₂ * c₂ * c₂))]⟩,
       ⟨2, 0, [(-(1 : K)), ((((v₃ : K) * c₁ * c₂ - c₁)) / (c₂))]⟩,
       ⟨2, 0, [(((-(1 : K))) / ((2 : K))), (((-(v₁ : K) * c₁ * c₂ + (v₃ : K) * c₁ * c₂ - c₁ * c₂ - c₁)) / ((2 : K) * c₂))]⟩,
       ⟨1, 0, [(((-(2 : K) * c₂)) / (c₁))]⟩,
       ⟨2, 0, [(-(1 : K)), (((-(v₃ : K) * c₁ * c₂ + c₁)) / (c₂))]⟩,
       ⟨2, 0, [(-(2 : K)), ((((2 : K) * (v₁ : K) * c₁ * c₂ - (2 : K) * (v₃ : K) * c₁ * c₂ + (2 : K) * c₁ * c₂ + (2 : K) * c₁)) / (c₂))]⟩,
       ⟨1, 0, [(((-c₁)) / ((2 : K) * c₂))]⟩,
       ⟨⟨2, 2, [(-s), (((-(v₃ : K) * c₁ * c₂ * s + c₁ * s)) / (c₂))]⟩, ⟨2, 2, [(c₁ * s), (((-(v₁ : K) * c₁ * c₁ * c₂ * s + (v₃ : K) * c₁ * c₁ * c₂ * s - c₁ * c₁ * c₂ * s - c₁ * c₁ * s)) / (c₂))]⟩, ⟨2, 1, [(((-(2 : K))) / (c₂)), (((-(2 : K) * (v₃ : K) * c₁ * c₂ + (2 : K) * c₁ * c₂ + (2 : K) * c₁)) / (c₂ * c₂))]⟩, ⟨2, 1, [((((2 : K) * c₁)) / (c₂)), (((-(2 : K) * (v₁ : K) * c₁ * c₁ * c₂ + (2 : K) * (v₃ : K) * c₁ * c₁ * c₂ - (2 : K) * c₁ * c₁ * c₂ - (2 : K) * c₁ * c₁)) / (c₂ * c₂))]⟩⟩,
       ⟨⟨1, 0, [(-(1 : K))]⟩, ⟨1, -1, [(((-c₂)) / ((2 : K)))]⟩, ⟨1, 1, [(((-c₁)) / (c₂ * c₂))]⟩, ⟨1, 0, [(((-c₁)) / ((2 : K) * c₂))]⟩⟩,
       ⟨⟨1, 0, [(((-(1 : K))) / ((2 : K)))]⟩, ⟨1, 0, [((c₁) / ((3 : K)))]⟩, ⟨1, 0, [(((1 : K)) / (c₂))]⟩, ⟨1, 0, [(((-(2 : K) * c₁)) / ((3 : K) * c₂))]⟩⟩⟩ := by
  dsimp (config := { zeta := true, beta := true, iota := true, proj := true }) only [B1StepStgCond]
  try generalize h__d6 : (((6 : K) * c₂ * s * (v₁ : K)) - ((9 : K) * c₂ * s * (v₃ : K)) + ((6 : K) * c₂ * s) + ((32 : K) * c₂ * (v₁ : K)) + ((32 : K) * c₂) - ((12 : K) * s)) = d__6 at *
  try generalize h__d4 : (((18 : K) * c₂ * s * (v₁ : K)) - ((33 : K) * c₂ * s * (v₃ : K)) + ((18 : K) * c₂ * s) + ((8 : K) * c₂ * (v₃ : K)) - (32 : K)) = d__4 at *
  try generalize h__d2 : (((6 : K) * (v₁ : K)) - ((11 : K) * (v₃ : K)) + (6 : K)) = d__2 at *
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
private theorem c1b_B0_s1b_L1_cond {K : Type u} [Field K] [CharZero K]
    (v₁ v₂ v₃ : ℤ) {c₁ c₂ s : K}
    (hc1 : c₁ ≠ 0) (hc2 : c₂ ≠ 0) (hs : s ≠ 0)
    (hv2 : v₂ = -1)
    (hd : v₁ + 2 ≤ v₃)
    (hv1ne : v₁ ≠ -1)
    (hd3 : v₁ - 2 * v₃ + 1 ≠ 0)
    (hacc : 6 * v₁ - 11 * v₃ + 6 ≠ 0)
    (hv_nz1 : ((v₁ : K) - ((2 : K) * (v₃ : K)) + (1 : K)) ≠ 0)
    (hv_nz2 : (((6 : K) * (v₁ : K)) - ((11 : K) * (v₃ : K)) + (6 : K)) ≠ 0)
    (hv_nz3 : ((v₁ : K) + (1 : K)) ≠ 0)
    (hs_nz1 : (((18 : K) * c₂ * s * (v₁ : K)) - ((33 : K) * c₂ * s * (v₃ : K)) + ((18 : K) * c₂ * s) + ((8 : K) * c₂ * (v₃ : K)) - (32 : K)) ≠ 0)
    (hs_nz2 : (((3 : K) * s) - (4 : K)) ≠ 0)
    (hs_nz3 : (((6 : K) * c₂ * s * (v₁ : K)) - ((9 : K) * c₂ * s * (v₃ : K)) + ((6 : K) * c₂ * s) + ((32 : K) * c₂ * (v₁ : K)) + ((32 : K) * c₂) - ((12 : K) * s)) ≠ 0) :
    B1StepStgCond ⟨.XE (.TL), .XR, .XE (.TL), .XL, .XL, .XE (.TR), .XL, .XL, .XL, .XL, .XE (.TL), .XE (.TR), .XR, .XL, .XE (.TE 1), .XL⟩ (v₁) (-1) (v₃) (c₁) c₂
      ⟨(-2 * v₁ + v₃ - 2), (-v₁ + v₃ - 1), (-v₁ - v₂ + v₃ - 1), (-v₂ + v₃ - 1)⟩ ⟨(-v₁ - 1), 0, (-v₂), (v₁ - v₂)⟩ ⟨(-v₁ - 1), 0, (-v₂), (v₁ - v₂)⟩
      ⟨⟨2, 2, [(-s), (((-(v₃ : K) * c₁ * c₂ * s + c₁ * s)) / (c₂))]⟩, ⟨2, 2, [(c₁ * s), (((-(v₁ : K) * c₁ * c₁ * c₂ * s + (v₃ : K) * c₁ * c₁ * c₂ * s - c₁ * c₁ * c₂ * s - c₁ * c₁ * s)) / (c₂))]⟩, ⟨2, 1, [(((-(2 : K))) / (c₂)), (((-(2 : K) * (v₃ : K) * c₁ * c₂ + (2 : K) * c₁ * c₂ + (2 : K) * c₁)) / (c₂ * c₂))]⟩, ⟨2, 1, [((((2 : K) * c₁)) / (c₂)), (((-(2 : K) * (v₁ : K) * c₁ * c₁ * c₂ + (2 : K) * (v₃ : K) * c₁ * c₁ * c₂ - (2 : K) * c₁ * c₁ * c₂ - (2 : K) * c₁ * c₁)) / (c₂ * c₂))]⟩⟩
      ⟨⟨4, 1, [(1 : K)]⟩, ⟨2, 1, [(((-c₁)) / ((4 : K)))]⟩, ⟨4, 0, [(((3 : K)) / (c₂))]⟩, ⟨2, 0, [(((-(3 : K) * c₁)) / ((4 : K) * c₂))]⟩⟩
      ⟨⟨4, 1, [(3 : K)]⟩, ⟨2, 1, [(((-(3 : K) * c₁)) / ((2 : K)))]⟩, ⟨4, 0, [(((1 : K)) / (c₂))]⟩, ⟨2, 0, [(((-c₁)) / ((2 : K) * c₂))]⟩⟩
      ⟨(-3 * v₁ + 2 * v₃ - 3), (-2 * v₁ + 2 * v₃ - 2), (-2 * v₁ - v₂ + 2 * v₃ - 2), (-v₁ - v₂ + 2 * v₃ - 2)⟩ ⟨(-v₃), (v₁ - v₃ + 1), (-v₁ - 2 * v₂ + v₃ - 2), (-2 * v₂ + v₃ - 2)⟩ ⟨(-v₃), (2 * v₁ - 2 * v₃ + 2), 1, (2 * v₁ - v₃ + 2)⟩
      ⟨⟨2, 3, [(((-(2 : K) * c₁ * s)) / (c₂)), ((((2 : K) * (v₁ : K) * c₁ * c₁ * c₂ * s - (4 : K) * (v₃ : K) * c₁ * c₁ * c₂ * s + (2 : K) * c₁ * c₁ * c₂ * s + (4 : K) * c₁ * c₁ * s)) / (c₂ * c₂))]⟩,
       ⟨2, 1, [(((-(3 : K) * c₁)) / ((4 : K) * c₂))]⟩,
       ⟨2, 1, [(((-(3 : K) * c₁)) / ((2 : K) * c₂))]⟩,
       ⟨2, 3, [(-s), (((-(v₃ : K) * c₁ * c₂ * s + c₁ * s)) / (c₂))]⟩,
       ⟨2, 2, [(((-(6 : K))) / (c₂)), (((-(12 : K) * (v₃ : K) * c₁ * c₂ + (9 : K) * c₁ * c₂ * s + (12 : K) * c₁ * c₂ + (12 : K) * c₁)) / ((2 : K) * c₂ * c₂))]⟩,
       ⟨2, 2, [((((3 : K) * c₁ * s)) / ((2 : K) * c₂ * c₂)), ((((3 : K) * (v₃ : K) * c₁ * c₁ * c₂ * s - (3 : K) * c₁ * c₁ * s)) / ((2 : K) * c₂ * c₂ * c₂))]⟩,
       ⟨2, 1, [((((2 : K) * c₁)) / (c₂ * c₂)), (((-(4 : K) * (v₁ : K) * c₁ * c₁ * c₂ + (4 : K) * (v₃ : K) * c₁ * c₁ * c₂ - (3 : K) * c₁ * c₁ * c₂ * s - (4 : K) * c₁ * c₁ * c₂ - (4 : K) * c₁ * c₁)) / ((2 : K) * c₂ * c₂ * c₂))]⟩,
       ⟨2, 0, [((((3 : K) * c₁ * c₁)) / ((8 : K) * c₂ * c₂))]⟩,
       ⟨2, 5, [(((-(6 : K) * c₁ * s)) / (c₂)), ((((6 : K) * (v₁ : K) * c₁ * c₁ * c₂ * s - (12 : K) * (v₃ : K) * c₁ * c₁ * c₂ * s + (6 : K) * c₁ * c₁ * c₂ * s + (12 : K) * c₁ * c₁ * s)) / (c₂ * c₂))]⟩,
       ⟨2, 2, [((((9 : K) * c₁ * c₁ * c₁)) / ((4 : K) * c₂ * c₂ * c₂)), (((-(9 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₂ + (9 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₂ - (9 : K) * c₁ * c₁ * c₁ * c₁ * c₂ - (9 : K) * c₁ * c₁ * c₁ * c₁)) / ((4 : K) * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨2, 3, [((((3 : K) * c₁ * c₁ * c₁ * s)) / ((8 : K) * c₂ * c₂)), (((-(3 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₂ * s + (3 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₂ * s - (3 : K) * c₁ * c₁ * c₁ * c₁ * c₂ * s - (3 : K) * c₁ * c₁ * c₁ * c₁ * s)) / ((8 : K) * c₂ * c₂ * c₂))]⟩,
       ⟨2, 4, [(((-(9 : K) * c₁ * c₁ * s)) / ((8 : K) * c₂)), (((-(9 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₂ * s + (9 : K) * c₁ * c₁ * c₁ * s)) / ((8 : K) * c₂ * c₂))]⟩,
       ⟨2, 3, [((((3 : K) * c₁ * c₁)) / ((2 : K) * c₂)), (((-(12 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₂ + (12 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₂ + (9 : K) * c₁ * c₁ * c₁ * c₂ * s - (12 : K) * c₁ * c₁ * c₁ * c₂ - (12 : K) * c₁ * c₁ * c₁)) / ((8 : K) * c₂ * c₂))]⟩,
       ⟨2, 5, [(((-(9 : K) * c₁ * c₁ * c₁ * s)) / ((4 : K) * c₂ * c₂ * c₂)), ((((9 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₂ * s - (18 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₂ * s + (9 : K) * c₁ * c₁ * c₁ * c₁ * c₂ * s + (18 : K) * c₁ * c₁ * c₁ * c₁ * s)) / ((4 : K) * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨2, 3, [(c₁ * s), (((-(v₁ : K) * c₁ * c₁ * c₂ * s + (v₃ : K) * c₁ * c₁ * c₂ * s - c₁ * c₁ * c₂ * s - c₁ * c₁ * s)) / (c₂))]⟩,
       ⟨2, 2, [((((6 : K) * c₁)) / (c₂)), (((-(6 : K) * (v₁ : K) * c₁ * c₁ * c₂ + (6 : K) * (v₃ : K) * c₁ * c₁ * c₂ - (6 : K) * c₁ * c₁ * c₂ - (6 : K) * c₁ * c₁)) / (c₂ * c₂))]⟩,
       ⟨2, -2, [((((2 : K) * c₂ * c₂)) / ((3 : K) * c₁ * s)), (((-(4 : K) * (v₃ : K) * c₂ * c₂ + (3 : K) * c₂ * c₂ * s + (4 : K) * c₂)) / ((6 : K) * s))]⟩,
       ⟨2, -1, [((((3 : K) * c₁)) / ((16 : K))), ((((3 : K) * (v₁ : K) * c₁ * c₁ * c₂ - (3 : K) * (v₃ : K) * c₁ * c₁ * c₂ + (3 : K) * c₁ * c₁ * c₂ + (3 : K) * c₁ * c₁)) / ((16 : K) * c₂))]⟩,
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
       ⟨2, 2, [(((-(6 : K) * c₁)) / (c₂)), ((((9 : K) * (v₁ : K) * c₁ * c₁ * c₂ * s + (12 : K) * (v₁ : K) * c₁ * c₁ * c₂ - (12 : K) * (v₃ : K) * c₁ * c₁ * c₂ + (9 : K) * c₁ * c₁ * c₂ * s + (12 : K) * c₁ * c₁ * c₂ + (12 : K) * c₁ * c₁)) / ((2 : K) * c₂ * c₂))]⟩,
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
  try generalize h__d6 : (((6 : K) * c₂ * s * (v₁ : K)) - ((9 : K) * c₂ * s * (v₃ : K)) + ((6 : K) * c₂ * s) + ((32 : K) * c₂ * (v₁ : K)) + ((32 : K) * c₂) - ((12 : K) * s)) = d__6 at *
  try generalize h__d4 : (((18 : K) * c₂ * s * (v₁ : K)) - ((33 : K) * c₂ * s * (v₃ : K)) + ((18 : K) * c₂ * s) + ((8 : K) * c₂ * (v₃ : K)) - (32 : K)) = d__4 at *
  try generalize h__d2 : (((6 : K) * (v₁ : K)) - ((11 : K) * (v₃ : K)) + (6 : K)) = d__2 at *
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
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-3 : K) ≠ 0)) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (4 : K) ≠ 0)) hc2) hc2) hc2))⟩, by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-9 : K) ≠ 0)) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (2 : K) ≠ 0)) hc2) hc2) hc2) hc2))⟩, by b1_jp,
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
private theorem c1b_B0_s1b_L2_cond {K : Type u} [Field K] [CharZero K]
    (v₁ v₂ v₃ : ℤ) {c₁ c₂ s : K}
    (hc1 : c₁ ≠ 0) (hc2 : c₂ ≠ 0) (hs : s ≠ 0)
    (hv2 : v₂ = -1)
    (hd : v₁ + 2 ≤ v₃)
    (hv1ne : v₁ ≠ -1)
    (hd3 : v₁ - 2 * v₃ + 1 ≠ 0)
    (hacc : 6 * v₁ - 11 * v₃ + 6 ≠ 0)
    (hv_nz1 : ((v₁ : K) - ((2 : K) * (v₃ : K)) + (1 : K)) ≠ 0)
    (hv_nz2 : (((6 : K) * (v₁ : K)) - ((11 : K) * (v₃ : K)) + (6 : K)) ≠ 0)
    (hv_nz3 : ((v₁ : K) + (1 : K)) ≠ 0)
    (hs_nz1 : (((18 : K) * c₂ * s * (v₁ : K)) - ((33 : K) * c₂ * s * (v₃ : K)) + ((18 : K) * c₂ * s) + ((8 : K) * c₂ * (v₃ : K)) - (32 : K)) ≠ 0)
    (hs_nz2 : (((3 : K) * s) - (4 : K)) ≠ 0)
    (hs_nz3 : (((6 : K) * c₂ * s * (v₁ : K)) - ((9 : K) * c₂ * s * (v₃ : K)) + ((6 : K) * c₂ * s) + ((32 : K) * c₂ * (v₁ : K)) + ((32 : K) * c₂) - ((12 : K) * s)) ≠ 0) :
    B1StepStgCond ⟨.XE (.TL), .XR, .XE (.TL), .XL, .XL, .XE (.TR), .XL, .XR, .XE (.TL), .XR, .XR, .XE (.TR), .XR, .XL, .XR, .XL⟩ (v₁) (-1) (v₃) (c₁) c₂
      ⟨(-v₃), (v₁ - v₃ + 1), (-2 * v₂ - 1), (v₁ - 2 * v₂ - 1)⟩ ⟨(-v₃), (v₁ - v₃ + 1), (-v₁ - 2 * v₂ + v₃ - 2), (-2 * v₂ + v₃ - 2)⟩ ⟨(-v₁ - 1), 0, (-v₂), (v₁ - v₂)⟩
      ⟨⟨1, 0, [(-(1 : K))]⟩, ⟨1, -1, [(((-c₂)) / ((2 : K)))]⟩, ⟨1, 1, [(((-c₁)) / (c₂ * c₂))]⟩, ⟨1, 0, [(((-c₁)) / ((2 : K) * c₂))]⟩⟩
      ⟨⟨1, 0, [(-(1 : K))]⟩, ⟨1, -2, [(((-(16 : K) * c₂)) / ((9 : K) * c₁ * s * s * ((v₁ : K) - ((2 : K) * (v₃ : K)) + (1 : K))))]⟩, ⟨1, 2, [((((3 : K) * c₁ * s)) / ((2 : K) * c₂ * c₂))]⟩, ⟨1, 0, [(((8 : K)) / ((3 : K) * c₂ * s * ((v₁ : K) - ((2 : K) * (v₃ : K)) + (1 : K))))]⟩⟩
      ⟨⟨4, 1, [(3 : K)]⟩, ⟨2, 1, [(-c₁)]⟩, ⟨4, 0, [(((2 : K)) / (c₂))]⟩, ⟨2, 0, [(((-(2 : K) * c₁)) / ((3 : K) * c₂))]⟩⟩
      ⟨(-v₁ - 1), 0, (-2 * v₁ - 2 * v₂ + 2 * v₃ - 3), (-v₁ - 2 * v₂ + 2 * v₃ - 3)⟩ ⟨(v₁ - 2 * v₃ + 1), (v₁ - v₃ + 1), (-3 * v₂ - 2), (-3 * v₂ + v₃ - 3)⟩ ⟨(v₁ - 2 * v₃ + 1), (v₁ - v₃ + 1), (v₁ - v₃ + 2), (v₁ + 1)⟩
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
  try generalize h__d6 : (((6 : K) * c₂ * s * (v₁ : K)) - ((9 : K) * c₂ * s * (v₃ : K)) + ((6 : K) * c₂ * s) + ((32 : K) * c₂ * (v₁ : K)) + ((32 : K) * c₂) - ((12 : K) * s)) = d__6 at *
  try generalize h__d4 : (((18 : K) * c₂ * s * (v₁ : K)) - ((33 : K) * c₂ * s * (v₃ : K)) + ((18 : K) * c₂ * s) + ((8 : K) * c₂ * (v₃ : K)) - (32 : K)) = d__4 at *
  try generalize h__d2 : (((6 : K) * (v₁ : K)) - ((11 : K) * (v₃ : K)) + (6 : K)) = d__2 at *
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
      by b1_jp, ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (by norm_num : (1 : K) ≠ 0)⟩, by b1_jp,
      by b1_jp, by b1_jp, (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-16 : K) ≠ 0)) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (3 : K) ≠ 0)) hs) hc2) hc2) hc2) hc2) hc2) hv_nz1))⟩, by b1_jp,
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
private theorem c1b_B0_s1b_L3_cond {K : Type u} [Field K] [CharZero K]
    (v₁ v₂ v₃ : ℤ) {c₁ c₂ s : K}
    (hc1 : c₁ ≠ 0) (hc2 : c₂ ≠ 0) (hs : s ≠ 0)
    (hv2 : v₂ = -1)
    (hd : v₁ + 2 ≤ v₃)
    (hv1ne : v₁ ≠ -1)
    (hd3 : v₁ - 2 * v₃ + 1 ≠ 0)
    (hacc : 6 * v₁ - 11 * v₃ + 6 ≠ 0)
    (hv_nz1 : ((v₁ : K) - ((2 : K) * (v₃ : K)) + (1 : K)) ≠ 0)
    (hv_nz2 : (((6 : K) * (v₁ : K)) - ((11 : K) * (v₃ : K)) + (6 : K)) ≠ 0)
    (hv_nz3 : ((v₁ : K) + (1 : K)) ≠ 0)
    (hs_nz1 : (((18 : K) * c₂ * s * (v₁ : K)) - ((33 : K) * c₂ * s * (v₃ : K)) + ((18 : K) * c₂ * s) + ((8 : K) * c₂ * (v₃ : K)) - (32 : K)) ≠ 0)
    (hs_nz2 : (((3 : K) * s) - (4 : K)) ≠ 0)
    (hs_nz3 : (((6 : K) * c₂ * s * (v₁ : K)) - ((9 : K) * c₂ * s * (v₃ : K)) + ((6 : K) * c₂ * s) + ((32 : K) * c₂ * (v₁ : K)) + ((32 : K) * c₂) - ((12 : K) * s)) ≠ 0) :
    B1StepStgCond ⟨.XE (.TL), .XR, .XE (.TL), .XL, .XL, .XE (.TR), .XL, .XL, .XR, .XE (.TE 0), .XL, .XE (.TR), .XE (.TR), .XE (.TE 0), .XL, .XE (.TE 0)⟩ (v₁) (-1) (v₃) (c₁) c₂
      ⟨(-v₃), (v₁ - v₃ + 1), 1, (v₁ + 1)⟩ ⟨(-v₃), (2 * v₁ - 2 * v₃ + 2), 1, (2 * v₁ - v₃ + 2)⟩ ⟨(v₁ - 2 * v₃ + 1), (v₁ - v₃ + 1), (v₁ - v₃ + 2), (v₁ + 1)⟩
      ⟨⟨1, 0, [(((-(1 : K))) / ((2 : K)))]⟩, ⟨1, 0, [((c₁) / ((3 : K)))]⟩, ⟨1, 0, [(((1 : K)) / (c₂))]⟩, ⟨1, 0, [(((-(2 : K) * c₁)) / ((3 : K) * c₂))]⟩⟩
      ⟨⟨1, 0, [(-(1 : K))]⟩, ⟨1, -1, [(((-(3 : K) * c₁)) / ((16 : K)))]⟩, ⟨1, 1, [((((3 : K) * (v₁ : K) * c₁ * s - (6 : K) * (v₃ : K) * c₁ * s + (3 : K) * c₁ * s)) / ((4 : K) * c₂))]⟩, ⟨1, 0, [((((9 : K) * (v₁ : K) * c₁ * c₁ * s - (18 : K) * (v₃ : K) * c₁ * c₁ * s + (9 : K) * c₁ * c₁ * s)) / ((64 : K) * c₂))]⟩⟩
      ⟨⟨1, 1, [((((9 : K) * (v₁ : K) * c₁ * c₁ * s * s - (18 : K) * (v₃ : K) * c₁ * c₁ * s * s + (9 : K) * c₁ * c₁ * s * s)) / ((32 : K) * c₂))]⟩, ⟨1, 1, [(((c₁ * c₁ * s)) / ((2 : K) * c₂))]⟩, ⟨1, 0, [(((-(9 : K) * (v₁ : K) * c₁ * s + (18 : K) * (v₃ : K) * c₁ * s - (9 : K) * c₁ * s)) / ((16 : K) * c₂))]⟩, ⟨1, 0, [(((-c₁)) / (c₂))]⟩⟩
      ⟨(-v₁ - 1), 0, 1, (v₁ + 1)⟩ ⟨(v₁ - 2 * v₃ + 1), (v₁ - v₃ + 1), (v₁ - v₃ + 2), (v₁ + 1)⟩ ⟨(v₁ - 2 * v₃ + 1), (2 * v₁ - 2 * v₃ + 2), (v₁ - v₃ + 2), (2 * v₁ - v₃ + 2)⟩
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
  try generalize h__d6 : (((6 : K) * c₂ * s * (v₁ : K)) - ((9 : K) * c₂ * s * (v₃ : K)) + ((6 : K) * c₂ * s) + ((32 : K) * c₂ * (v₁ : K)) + ((32 : K) * c₂) - ((12 : K) * s)) = d__6 at *
  try generalize h__d4 : (((18 : K) * c₂ * s * (v₁ : K)) - ((33 : K) * c₂ * s * (v₃ : K)) + ((18 : K) * c₂ * s) + ((8 : K) * c₂ * (v₃ : K)) - (32 : K)) = d__4 at *
  try generalize h__d2 : (((6 : K) * (v₁ : K)) - ((11 : K) * (v₃ : K)) + (6 : K)) = d__2 at *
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
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-243 : K) ≠ 0)) hs) hs) hs) hs) hc1) hc1) hc1) hc1) hc1) hc1) hc1) hc1) hv_nz1) hv_nz1) hv_nz1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (16384 : K) ≠ 0)) hc2) hc2) hc2) hc2) hc2))⟩, by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-729 : K) ≠ 0)) hs) hs) hs) hs) hs) hc1) hc1) hc1) hc1) hc1) hc1) hc1) hc1) hc1) hc1) hv_nz1) hv_nz1) hv_nz1) hv_nz1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (131072 : K) ≠ 0)) hc2) hc2) hc2) hc2) hc2) hc2))⟩, by b1_jp,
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
private theorem c1b_B0_s1b_R0_cond {K : Type u} [Field K] [CharZero K]
    (v₁ v₂ v₃ : ℤ) {c₁ c₂ s : K}
    (hc1 : c₁ ≠ 0) (hc2 : c₂ ≠ 0) (hs : s ≠ 0)
    (hv2 : v₂ = -1)
    (hd : v₁ + 2 ≤ v₃)
    (hv1ne : v₁ ≠ -1)
    (hd3 : v₁ - 2 * v₃ + 1 ≠ 0)
    (hacc : 6 * v₁ - 11 * v₃ + 6 ≠ 0)
    (hv_nz1 : ((v₁ : K) - ((2 : K) * (v₃ : K)) + (1 : K)) ≠ 0)
    (hv_nz2 : (((6 : K) * (v₁ : K)) - ((11 : K) * (v₃ : K)) + (6 : K)) ≠ 0)
    (hv_nz3 : ((v₁ : K) + (1 : K)) ≠ 0)
    (hs_nz1 : (((18 : K) * c₂ * s * (v₁ : K)) - ((33 : K) * c₂ * s * (v₃ : K)) + ((18 : K) * c₂ * s) + ((8 : K) * c₂ * (v₃ : K)) - (32 : K)) ≠ 0)
    (hs_nz2 : (((3 : K) * s) - (4 : K)) ≠ 0)
    (hs_nz3 : (((6 : K) * c₂ * s * (v₁ : K)) - ((9 : K) * c₂ * s * (v₃ : K)) + ((6 : K) * c₂ * s) + ((32 : K) * c₂ * (v₁ : K)) + ((32 : K) * c₂) - ((12 : K) * s)) ≠ 0) :
    B1StepStgCond ⟨.XE (.TL), .XR, .XE (.TL), .XL, .XL, .XE (.TR), .XL, .XL, .XE (.TL), .XE (.TE 0), .XE (.TL), .XE (.TR), .XR, .XL, .XE (.TE 0), .XL⟩ (v₁) (-1) (v₃) (c₁) c₂
      ⟨(-v₁ - 1), 0, (-v₂), (v₁ - v₂)⟩ ⟨(-v₁ - 1), 0, (-v₂), (v₁ - v₂)⟩ ⟨(-v₁ - 1), 0, (-v₂), (v₁ - v₂)⟩
      ⟨⟨4, 1, [(2 : K)]⟩, ⟨2, 1, [(-c₁)]⟩, ⟨4, 0, [(((1 : K)) / (c₂))]⟩, ⟨2, 0, [(((-c₁)) / ((2 : K) * c₂))]⟩⟩
      ⟨⟨4, 1, [(3 : K)]⟩, ⟨2, 1, [(((-(3 : K) * c₁)) / ((2 : K)))]⟩, ⟨4, 0, [(((1 : K)) / (c₂))]⟩, ⟨2, 0, [(((-c₁)) / ((2 : K) * c₂))]⟩⟩
      ⟨⟨4, 1, [(3 : K)]⟩, ⟨2, 1, [(-c₁)]⟩, ⟨4, 0, [(((2 : K)) / (c₂))]⟩, ⟨2, 0, [(((-(2 : K) * c₁)) / ((3 : K) * c₂))]⟩⟩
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
       ⟨2, 0, [c₁, (((-(2 : K) * (v₁ : K) * c₁ * c₁)) / ((3 : K)))]⟩,
       ⟨1, 0, [c₂]⟩,
       ⟨1, 0, [(1 : K)]⟩,
       ⟨1, 0, [c₁]⟩,
       ⟨1, 0, [c₂]⟩,
       ⟨2, 0, [(1 : K), ((((2 : K) * (v₃ : K) * c₁)) / ((3 : K)))]⟩,
       ⟨2, 0, [c₁, (((-(2 : K) * (v₁ : K) * c₁ * c₁)) / ((3 : K)))]⟩,
       ⟨2, 0, [c₂, ((((2 : K) * c₁ * c₂)) / ((3 : K)))]⟩,
       ⟨2, 0, [(1 : K), (((-(2 : K) * (v₃ : K) * c₁)) / ((3 : K)))]⟩,
       ⟨2, 1, [((((3 : K) * c₁)) / (c₂)), (((-(2 : K) * (v₁ : K) * c₁ * c₁ - (2 : K) * c₁ * c₁)) / (c₂))]⟩,
       ⟨1, 1, [(3 : K)]⟩,
       ⟨1, 2, [((((9 : K) * c₁)) / ((2 : K) * c₂))]⟩,
       ⟨1, 1, [(((-(4 : K) * c₁ * c₁)) / ((3 : K) * c₂ * c₂))]⟩,
       ⟨2, 0, [(1 : K), (((-(4 : K) * c₁)) / ((3 : K) * c₂))]⟩,
       ⟨2, 0, [(((c₁ * c₁)) / ((3 : K) * c₂ * c₂)), (((-(2 : K) * (v₃ : K) * c₁ * c₁ * c₁)) / ((9 : K) * c₂ * c₂))]⟩,
       ⟨2, 0, [(((-c₁ * c₁ * c₁)) / ((3 : K) * c₂ * c₂ * c₂))]⟩,
       ⟨2, 0, [(((-(2 : K) * c₁ * c₁)) / ((3 : K) * c₂ * c₂)), ((((2 : K) * (v₁ : K) * c₁ * c₁ * c₁ + (2 : K) * c₁ * c₁ * c₁)) / ((3 : K) * c₂ * c₂))]⟩,
       ⟨2, 0, [(((c₁ * c₁ * c₁)) / ((3 : K) * c₂ * c₂ * c₂)), ((((4 : K) * c₁ * c₁ * c₁ * c₁)) / ((9 : K) * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨2, 1, [(((-c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂ * c₂)), ((((2 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ - (2 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ + (2 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ + (2 : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / ((3 : K) * c₂ * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨2, 1, [(((-c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂ * c₂)), ((((2 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ + (2 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ - (4 : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / ((3 : K) * c₂ * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨2, 1, [(((-c₁ * c₁ * c₁ * c₁)) / ((2 : K) * c₂ * c₂ * c₂ * c₂)), (((-(2 : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / ((3 : K) * c₂ * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨2, 1, [(((-(5 : K) * c₁ * c₁ * c₁)) / ((2 : K) * c₂ * c₂ * c₂)), ((((10 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₂ - (3 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₂ + (10 : K) * c₁ * c₁ * c₁ * c₁ * c₂ + (2 : K) * c₁ * c₁ * c₁ * c₁)) / ((3 : K) * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨2, 1, [(((-(5 : K) * c₁ * c₁ * c₁)) / ((2 : K) * c₂ * c₂ * c₂)), ((((10 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₂ - (3 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₂ + (10 : K) * c₁ * c₁ * c₁ * c₁ * c₂ + (2 : K) * c₁ * c₁ * c₁ * c₁)) / ((3 : K) * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨2, 0, [(-(1 : K)), ((((2 : K) * (v₃ : K) * c₁ * c₂ - (6 : K) * c₁)) / ((3 : K) * c₂))]⟩,
       ⟨2, 0, [(((-(1 : K))) / ((2 : K))), (((-(v₁ : K) * c₁ * c₂ + (v₃ : K) * c₁ * c₂ - c₁ * c₂ - (3 : K) * c₁)) / ((3 : K) * c₂))]⟩,
       ⟨2, 0, [(((-(5 : K) * c₂)) / ((2 : K) * c₁)), ((((5 : K) * (v₁ : K) * c₂ + (2 : K) * (v₃ : K) * c₂ + (5 : K) * c₂ - (3 : K))) / ((3 : K)))]⟩,
       ⟨2, 0, [(-(1 : K)), (((-(2 : K) * (v₃ : K) * c₁ * c₂ + (6 : K) * c₁)) / ((3 : K) * c₂))]⟩,
       ⟨2, 0, [(-(2 : K)), ((((4 : K) * (v₁ : K) * c₁ * c₂ - (4 : K) * (v₃ : K) * c₁ * c₂ + (4 : K) * c₁ * c₂ + (12 : K) * c₁)) / ((3 : K) * c₂))]⟩,
       ⟨2, 0, [(((-(2 : K) * c₁)) / ((5 : K) * c₂)), (((-(20 : K) * (v₁ : K) * c₁ * c₁ * c₂ - (8 : K) * (v₃ : K) * c₁ * c₁ * c₂ - (20 : K) * c₁ * c₁ * c₂ + (12 : K) * c₁ * c₁)) / ((75 : K) * c₂ * c₂))]⟩,
       ⟨⟨2, 2, [(-(6 : K)), (((-(4 : K) * (v₃ : K) * c₁ * c₂ + (12 : K) * c₁)) / (c₂))]⟩, ⟨2, 2, [((6 : K) * c₁), (((-(4 : K) * (v₁ : K) * c₁ * c₁ * c₂ + (4 : K) * (v₃ : K) * c₁ * c₁ * c₂ - (4 : K) * c₁ * c₁ * c₂ - (12 : K) * c₁ * c₁)) / (c₂))]⟩, ⟨2, 1, [(((-(3 : K))) / (c₂)), (((-(2 : K) * (v₃ : K) * c₁ * c₂ + (2 : K) * c₁ * c₂ + (6 : K) * c₁)) / (c₂ * c₂))]⟩, ⟨2, 1, [((((3 : K) * c₁)) / (c₂)), (((-(2 : K) * (v₁ : K) * c₁ * c₁ * c₂ + (2 : K) * (v₃ : K) * c₁ * c₁ * c₂ - (2 : K) * c₁ * c₁ * c₂ - (6 : K) * c₁ * c₁)) / (c₂ * c₂))]⟩⟩,
       ⟨⟨2, 0, [(-(1 : K)), ((((2 : K) * (v₃ : K) * c₁ * c₂ - (6 : K) * c₁)) / ((3 : K) * c₂))]⟩, ⟨2, -1, [(((-(3 : K) * c₂)) / ((10 : K))), (((-(5 : K) * (v₁ : K) * c₁ * c₂ + (3 : K) * (v₃ : K) * c₁ * c₂ - (10 : K) * c₁ * c₂ - (12 : K) * c₁)) / ((25 : K)))]⟩, ⟨2, 1, [(((-(4 : K) * c₁)) / ((3 : K) * c₂ * c₂))]⟩, ⟨2, 0, [(((-(2 : K) * c₁)) / ((5 : K) * c₂)), (((-(20 : K) * (v₁ : K) * c₁ * c₁ * c₂ - (8 : K) * (v₃ : K) * c₁ * c₁ * c₂ - (20 : K) * c₁ * c₁ * c₂ + (12 : K) * c₁ * c₁)) / ((75 : K) * c₂ * c₂))]⟩⟩,
       ⟨⟨2, 0, [(((-(1 : K))) / ((2 : K))), (((-(v₁ : K) * c₁ * c₂ + (v₃ : K) * c₁ * c₂ - c₁ * c₂ - (3 : K) * c₁)) / ((3 : K) * c₂))]⟩, ⟨2, 0, [((c₁) / ((6 : K))), ((((v₁ : K) * c₁ * c₁ * c₂ - (v₃ : K) * c₁ * c₁ * c₂ + c₁ * c₁ * c₂ + (3 : K) * c₁ * c₁)) / ((9 : K) * c₂))]⟩, ⟨2, 0, [(((5 : K)) / ((2 : K) * c₂)), (((-(5 : K) * (v₁ : K) * c₁ * c₂ - (2 : K) * (v₃ : K) * c₁ * c₂ - (10 : K) * c₁ * c₂ + (3 : K) * c₁)) / ((3 : K) * c₂ * c₂))]⟩, ⟨2, 0, [(((-(5 : K) * c₁)) / ((6 : K) * c₂)), ((((5 : K) * (v₁ : K) * c₁ * c₁ * c₂ + (2 : K) * (v₃ : K) * c₁ * c₁ * c₂ + (5 : K) * c₁ * c₁ * c₂ - (3 : K) * c₁ * c₁)) / ((9 : K) * c₂ * c₂))]⟩⟩⟩ := by
  dsimp (config := { zeta := true, beta := true, iota := true, proj := true }) only [B1StepStgCond]
  try generalize h__d6 : (((6 : K) * c₂ * s * (v₁ : K)) - ((9 : K) * c₂ * s * (v₃ : K)) + ((6 : K) * c₂ * s) + ((32 : K) * c₂ * (v₁ : K)) + ((32 : K) * c₂) - ((12 : K) * s)) = d__6 at *
  try generalize h__d4 : (((18 : K) * c₂ * s * (v₁ : K)) - ((33 : K) * c₂ * s * (v₃ : K)) + ((18 : K) * c₂ * s) + ((8 : K) * c₂ * (v₃ : K)) - (32 : K)) = d__4 at *
  try generalize h__d2 : (((6 : K) * (v₁ : K)) - ((11 : K) * (v₃ : K)) + (6 : K)) = d__2 at *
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
private theorem c1b_B0_s1b_R1_cond {K : Type u} [Field K] [CharZero K]
    (v₁ v₂ v₃ : ℤ) {c₁ c₂ s : K}
    (hc1 : c₁ ≠ 0) (hc2 : c₂ ≠ 0) (hs : s ≠ 0)
    (hv2 : v₂ = -1)
    (hd : v₁ + 2 ≤ v₃)
    (hv1ne : v₁ ≠ -1)
    (hd3 : v₁ - 2 * v₃ + 1 ≠ 0)
    (hacc : 6 * v₁ - 11 * v₃ + 6 ≠ 0)
    (hv_nz1 : ((v₁ : K) - ((2 : K) * (v₃ : K)) + (1 : K)) ≠ 0)
    (hv_nz2 : (((6 : K) * (v₁ : K)) - ((11 : K) * (v₃ : K)) + (6 : K)) ≠ 0)
    (hv_nz3 : ((v₁ : K) + (1 : K)) ≠ 0)
    (hs_nz1 : (((18 : K) * c₂ * s * (v₁ : K)) - ((33 : K) * c₂ * s * (v₃ : K)) + ((18 : K) * c₂ * s) + ((8 : K) * c₂ * (v₃ : K)) - (32 : K)) ≠ 0)
    (hs_nz2 : (((3 : K) * s) - (4 : K)) ≠ 0)
    (hs_nz3 : (((6 : K) * c₂ * s * (v₁ : K)) - ((9 : K) * c₂ * s * (v₃ : K)) + ((6 : K) * c₂ * s) + ((32 : K) * c₂ * (v₁ : K)) + ((32 : K) * c₂) - ((12 : K) * s)) ≠ 0) :
    B1StepStgCond ⟨.XE (.TL), .XR, .XE (.TL), .XL, .XL, .XE (.TR), .XL, .XL, .XE (.TL), .XE (.TE 0), .XE (.TL), .XE (.TR), .XE (.TR), .XE (.TE 0), .XE (.TE 0), .XE (.TE 0)⟩ (v₁) (-1) (v₃) (c₁) c₂
      ⟨(-v₁ - 1), 0, (-v₂), (v₁ - v₂)⟩ ⟨(-v₁ - 1), 0, (-v₂), (v₁ - v₂)⟩ ⟨(-v₃), (v₁ - v₃ + 1), 1, (v₁ + 1)⟩
      ⟨⟨4, 1, [s]⟩, ⟨2, 1, [(((-c₁ * s)) / ((3 : K)))]⟩, ⟨4, 0, [(((2 : K)) / (c₂))]⟩, ⟨2, 0, [(((-(2 : K) * c₁)) / ((3 : K) * c₂))]⟩⟩
      ⟨⟨4, 1, [(1 : K)]⟩, ⟨2, 1, [(((-c₁)) / ((4 : K)))]⟩, ⟨4, 0, [(((3 : K)) / (c₂))]⟩, ⟨2, 0, [(((-(3 : K) * c₁)) / ((4 : K) * c₂))]⟩⟩
      ⟨⟨2, 0, [(((-(1 : K))) / ((2 : K))), (((-(v₁ : K) * c₁ * c₂ + (v₃ : K) * c₁ * c₂ - c₁ * c₂ - (3 : K) * c₁)) / ((3 : K) * c₂))]⟩, ⟨2, 0, [((c₁) / ((6 : K))), ((((v₁ : K) * c₁ * c₁ * c₂ - (v₃ : K) * c₁ * c₁ * c₂ + c₁ * c₁ * c₂ + (3 : K) * c₁ * c₁)) / ((9 : K) * c₂))]⟩, ⟨2, 0, [(((5 : K)) / ((2 : K) * c₂)), (((-(5 : K) * (v₁ : K) * c₁ * c₂ - (2 : K) * (v₃ : K) * c₁ * c₂ - (10 : K) * c₁ * c₂ + (3 : K) * c₁)) / ((3 : K) * c₂ * c₂))]⟩, ⟨2, 0, [(((-(5 : K) * c₁)) / ((6 : K) * c₂)), ((((5 : K) * (v₁ : K) * c₁ * c₁ * c₂ + (2 : K) * (v₃ : K) * c₁ * c₁ * c₂ + (5 : K) * c₁ * c₁ * c₂ - (3 : K) * c₁ * c₁)) / ((9 : K) * c₂ * c₂))]⟩⟩
      ⟨(-2 * v₁ + v₂ + v₃ - 1), (-v₁ + v₃ - 1), 1, (v₁ - v₂)⟩ ⟨(-v₂ - v₃ - 1), (v₁ - v₂ - v₃), (-v₂), (v₁ - v₂)⟩ ⟨(-v₃), (v₁ - v₃ + 1), 1, (v₁ + 1)⟩
      ⟨⟨2, 1, [(((-(2 : K) * c₁ * s)) / ((3 : K) * c₂))]⟩,
       ⟨2, 1, [(((-(3 : K) * c₁)) / ((4 : K) * c₂))]⟩,
       ⟨2, 0, [((((5 : K) * c₁)) / ((12 : K) * c₂)), (((-(7 : K) * (v₃ : K) * c₁ * c₁ * c₂ + (18 : K) * c₁ * c₁)) / ((18 : K) * c₂ * c₂))]⟩,
       ⟨2, 2, [s]⟩,
       ⟨2, 0, [(((-(1 : K))) / (c₂)), (((-(4 : K) * (v₁ : K) * c₁ * c₂ + (4 : K) * (v₃ : K) * c₁ * c₂ + (3 : K) * c₁ * c₂ * s - (4 : K) * c₁ * c₂ - (12 : K) * c₁)) / ((6 : K) * c₂ * c₂))]⟩,
       ⟨2, 1, [(((-(5 : K) * c₁ * s)) / ((2 : K) * c₂ * c₂)), ((((5 : K) * (v₁ : K) * c₁ * c₁ * c₂ * s + (2 : K) * (v₃ : K) * c₁ * c₁ * c₂ * s + (5 : K) * c₁ * c₁ * c₂ * s - (3 : K) * c₁ * c₁ * s)) / ((3 : K) * c₂ * c₂ * c₂))]⟩,
       ⟨2, 0, [(((-(5 : K) * c₁)) / ((3 : K) * c₂ * c₂)), ((((20 : K) * (v₁ : K) * c₁ * c₁ * c₂ + (8 : K) * (v₃ : K) * c₁ * c₁ * c₂ + (15 : K) * c₁ * c₁ * c₂ * s + (40 : K) * c₁ * c₁ * c₂ - (12 : K) * c₁ * c₁)) / ((18 : K) * c₂ * c₂ * c₂))]⟩,
       ⟨2, 0, [((((5 : K) * c₁ * c₁)) / ((8 : K) * c₂ * c₂)), (((-(5 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₂ - (2 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₂ - (5 : K) * c₁ * c₁ * c₁ * c₂ + (3 : K) * c₁ * c₁ * c₁)) / ((12 : K) * c₂ * c₂ * c₂))]⟩,
       ⟨2, 2, [(((c₁ * s)) / ((3 : K) * c₂)), ((((2 : K) * (v₁ : K) * c₁ * c₁ * c₂ * s - (2 : K) * (v₃ : K) * c₁ * c₁ * c₂ * s + (2 : K) * c₁ * c₁ * c₂ * s + (6 : K) * c₁ * c₁ * s)) / ((9 : K) * c₂ * c₂))]⟩,
       ⟨2, 0, [((((5 : K) * c₁ * c₁ * c₁)) / ((24 : K) * c₂ * c₂ * c₂)), (((-(7 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₂ + (18 : K) * c₁ * c₁ * c₁ * c₁)) / ((36 : K) * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨2, 2, [(((-(5 : K) * c₁ * c₁ * c₁ * s)) / ((24 : K) * c₂ * c₂)), ((((5 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₂ * s + (2 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₂ * s + (5 : K) * c₁ * c₁ * c₁ * c₁ * c₂ * s - (3 : K) * c₁ * c₁ * c₁ * c₁ * s)) / ((36 : K) * c₂ * c₂ * c₂))]⟩,
       ⟨2, 2, [(((-c₁ * c₁ * s)) / ((8 : K) * c₂)), (((-(v₁ : K) * c₁ * c₁ * c₁ * c₂ * s + (v₃ : K) * c₁ * c₁ * c₁ * c₂ * s - c₁ * c₁ * c₁ * c₂ * s - (3 : K) * c₁ * c₁ * c₁ * s)) / ((12 : K) * c₂ * c₂))]⟩,
       ⟨2, 1, [(((c₁ * c₁)) / ((12 : K) * c₂)), ((((4 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₂ - (4 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₂ + (3 : K) * c₁ * c₁ * c₁ * c₂ * s + (4 : K) * c₁ * c₁ * c₁ * c₂ + (12 : K) * c₁ * c₁ * c₁)) / ((72 : K) * c₂ * c₂))]⟩,
       ⟨2, 2, [((((5 : K) * c₁ * c₁ * c₁ * s)) / ((24 : K) * c₂ * c₂ * c₂)), (((-(7 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₂ * s + (18 : K) * c₁ * c₁ * c₁ * c₁ * s)) / ((36 : K) * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨2, 2, [(((-c₁ * s)) / ((3 : K)))]⟩,
       ⟨2, 0, [((c₁) / ((3 : K) * c₂)), ((((2 : K) * (v₁ : K) * c₁ * c₁ * c₂ - (2 : K) * (v₃ : K) * c₁ * c₁ * c₂ + (2 : K) * c₁ * c₁ * c₂ + (6 : K) * c₁ * c₁)) / ((9 : K) * c₂ * c₂))]⟩,
       ⟨2, -1, [(((-(2 : K) * c₂ * c₂)) / ((5 : K) * c₁ * s)), (((-(20 : K) * (v₁ : K) * c₂ * c₂ - (8 : K) * (v₃ : K) * c₂ * c₂ - (15 : K) * c₂ * c₂ * s - (20 : K) * c₂ * c₂ + (12 : K) * c₂)) / ((75 : K) * s))]⟩,
       ⟨2, 0, [(((-(3 : K) * c₁)) / ((8 : K)))]⟩,
       ⟨2, 0, [(1 : K), (((-c₁ * s)) / ((2 : K)))]⟩,
       ⟨2, 0, [(1 : K), (((c₁ * s)) / ((2 : K)))]⟩,
       ⟨2, 0, [(1 : K), (((-(3 : K) * c₁ * s - (4 : K) * c₁)) / ((6 : K)))]⟩,
       ⟨2, 0, [c₁, (((-(v₁ : K) * c₁ * c₁ * s)) / ((2 : K)))]⟩,
       ⟨2, 0, [c₂, (((c₁ * c₂ * s)) / ((2 : K)))]⟩,
       ⟨1, 0, [(1 : K)]⟩,
       ⟨1, 0, [c₁]⟩,
       ⟨1, 0, [c₂]⟩,
       ⟨2, 0, [(1 : K), ((((v₃ : K) * c₁ * s)) / ((2 : K)))]⟩,
       ⟨2, 0, [c₁, (((-(3 : K) * (v₁ : K) * c₁ * c₁ * s - (4 : K) * (v₁ : K) * c₁ * c₁)) / ((6 : K)))]⟩,
       ⟨2, 0, [c₂, ((((3 : K) * c₁ * c₂ * s + (4 : K) * c₁ * c₂)) / ((6 : K)))]⟩,
       ⟨2, 0, [(1 : K), (((-(3 : K) * (v₃ : K) * c₁ * s - (4 : K) * (v₃ : K) * c₁)) / ((6 : K)))]⟩,
       ⟨2, 0, [(((-c₁)) / (c₂)), ((((3 : K) * (v₁ : K) * c₁ * c₁ * c₂ * s - (4 : K) * (v₁ : K) * c₁ * c₁ * c₂ + (4 : K) * (v₃ : K) * c₁ * c₁ * c₂ + (3 : K) * c₁ * c₁ * c₂ * s - (4 : K) * c₁ * c₁ * c₂ - (12 : K) * c₁ * c₁)) / ((6 : K) * c₂ * c₂))]⟩,
       ⟨2, 0, [(-(1 : K)), (((-(2 : K) * (v₁ : K) * c₁ * c₂ + (2 : K) * (v₃ : K) * c₁ * c₂ - (2 : K) * c₁ * c₂ - (6 : K) * c₁)) / ((3 : K) * c₂))]⟩,
       ⟨2, 0, [((c₁) / ((3 : K) * c₂)), ((((4 : K) * (v₁ : K) * c₁ * c₁ * c₂ - (4 : K) * (v₃ : K) * c₁ * c₁ * c₂ + (4 : K) * c₁ * c₁ * c₂ + (12 : K) * c₁ * c₁)) / ((9 : K) * c₂ * c₂))]⟩,
       ⟨1, 1, [(((-(5 : K) * c₁ * c₁ * s)) / ((2 : K) * c₂ * c₂))]⟩,
       ⟨2, 0, [(1 : K), (((-(5 : K) * c₁ * s)) / ((2 : K) * c₂))]⟩,
       ⟨2, 0, [((((5 : K) * c₁ * c₁)) / ((8 : K) * c₂ * c₂)), (((-(20 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₂ - (15 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₂ * s - (28 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₂ - (20 : K) * c₁ * c₁ * c₁ * c₂ + (12 : K) * c₁ * c₁ * c₁)) / ((48 : K) * c₂ * c₂ * c₂))]⟩,
       ⟨2, 0, [(((-(25 : K) * c₁ * c₁ * c₁)) / ((24 : K) * c₂ * c₂ * c₂)), ((((25 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₂ + (10 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₂ + (25 : K) * c₁ * c₁ * c₁ * c₁ * c₂ - (15 : K) * c₁ * c₁ * c₁ * c₁)) / ((18 : K) * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨2, 0, [(((-(25 : K) * c₁ * c₁)) / ((24 : K) * c₂ * c₂)), ((((30 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₂ * s + (65 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₂ + (10 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₂ + (30 : K) * c₁ * c₁ * c₁ * c₂ * s + (65 : K) * c₁ * c₁ * c₁ * c₂ - (15 : K) * c₁ * c₁ * c₁)) / ((36 : K) * c₂ * c₂ * c₂))]⟩,
       ⟨2, 0, [((((25 : K) * c₁ * c₁ * c₁)) / ((24 : K) * c₂ * c₂ * c₂)), (((-(25 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₂ - (10 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₂ - (25 : K) * c₁ * c₁ * c₁ * c₁ * c₂ + (15 : K) * c₁ * c₁ * c₁ * c₁)) / ((18 : K) * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨2, 0, [((((25 : K) * c₁ * c₁ * c₁ * c₁)) / ((24 : K) * c₂ * c₂ * c₂ * c₂)), (((-(75 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ * s - (100 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ + (75 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ * s - (180 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ - (75 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ * s - (100 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ - (75 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s + (420 : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / ((144 : K) * c₂ * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨2, 0, [((((25 : K) * c₁ * c₁ * c₁ * c₁)) / ((24 : K) * c₂ * c₂ * c₂ * c₂)), (((-(75 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ * s - (100 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ - (180 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ - (75 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ * s - (100 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ + (75 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s + (420 : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / ((144 : K) * c₂ * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨2, 0, [((((25 : K) * c₁ * c₁ * c₁ * c₁)) / ((36 : K) * c₂ * c₂ * c₂ * c₂)), (((-(100 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ + (75 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ * s - (460 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ - (100 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ + (1140 : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / ((432 : K) * c₂ * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨2, 0, [((((5 : K) * c₁ * c₁ * c₁)) / ((4 : K) * c₂ * c₂ * c₂)), (((-(195 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₂ * s - (160 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₂ + (60 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₂ * s - (188 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₂ - (195 : K) * c₁ * c₁ * c₁ * c₁ * c₂ * s - (160 : K) * c₁ * c₁ * c₁ * c₁ * c₂ - (75 : K) * c₁ * c₁ * c₁ * c₁ * s + (432 : K) * c₁ * c₁ * c₁ * c₁)) / ((144 : K) * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨2, 0, [((((35 : K) * c₁ * c₁ * c₁)) / ((24 : K) * c₂ * c₂ * c₂)), (((-(195 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₂ * s - (140 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₂ + (60 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₂ * s - (256 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₂ - (195 : K) * c₁ * c₁ * c₁ * c₁ * c₂ * s - (140 : K) * c₁ * c₁ * c₁ * c₁ * c₂ - (75 : K) * c₁ * c₁ * c₁ * c₁ * s + (564 : K) * c₁ * c₁ * c₁ * c₁)) / ((144 : K) * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨2, 0, [(-(1 : K)), ((((v₃ : K) * c₁ * c₂ * s - (2 : K) * c₁ * s)) / ((2 : K) * c₂))]⟩,
       ⟨2, 0, [(((-(2 : K))) / ((3 : K))), (((-(6 : K) * (v₁ : K) * c₁ * c₂ * s - (4 : K) * (v₁ : K) * c₁ * c₂ + (3 : K) * (v₃ : K) * c₁ * c₂ * s + (4 : K) * (v₃ : K) * c₁ * c₂ - (6 : K) * c₁ * c₂ * s - (4 : K) * c₁ * c₂ - (6 : K) * c₁ * s - (12 : K) * c₁)) / ((18 : K) * c₂))]⟩,
       ⟨2, 0, [(((-(7 : K) * c₂)) / ((5 : K) * c₁)), ((((90 : K) * (v₁ : K) * c₂ * s + (45 : K) * (v₃ : K) * c₂ * s + (4 : K) * (v₃ : K) * c₂ + (90 : K) * c₂ * s - (30 : K) * s + (24 : K))) / ((150 : K)))]⟩,
       ⟨2, 0, [(-(1 : K)), (((-(v₃ : K) * c₁ * c₂ * s + (2 : K) * c₁ * s)) / ((2 : K) * c₂))]⟩,
       ⟨2, 0, [(((-(3 : K))) / ((2 : K))), ((((6 : K) * (v₁ : K) * c₁ * c₂ * s + (4 : K) * (v₁ : K) * c₁ * c₂ - (3 : K) * (v₃ : K) * c₁ * c₂ * s - (4 : K) * (v₃ : K) * c₁ * c₂ + (6 : K) * c₁ * c₂ * s + (4 : K) * c₁ * c₂ + (6 : K) * c₁ * s + (12 : K) * c₁)) / ((8 : K) * c₂))]⟩,
       ⟨2, 0, [(((-(5 : K) * c₁)) / ((7 : K) * c₂)), (((-(90 : K) * (v₁ : K) * c₁ * c₁ * c₂ * s - (45 : K) * (v₃ : K) * c₁ * c₁ * c₂ * s - (4 : K) * (v₃ : K) * c₁ * c₁ * c₂ - (90 : K) * c₁ * c₁ * c₂ * s + (30 : K) * c₁ * c₁ * s - (24 : K) * c₁ * c₁)) / ((294 : K) * c₂ * c₂))]⟩,
       ⟨⟨2, 2, [(-s), (((-(v₃ : K) * c₁ * c₂ * s * s + (2 : K) * c₁ * s * s)) / ((2 : K) * c₂))]⟩, ⟨1, 2, [(((c₁ * s)) / ((2 : K)))]⟩, ⟨1, 0, [(((1 : K)) / (c₂))]⟩, ⟨2, 0, [(((-c₁)) / ((2 : K) * c₂)), ((((6 : K) * (v₁ : K) * c₁ * c₁ * c₂ * s - (4 : K) * (v₁ : K) * c₁ * c₁ * c₂ - (3 : K) * (v₃ : K) * c₁ * c₁ * c₂ * s + (4 : K) * (v₃ : K) * c₁ * c₁ * c₂ + (6 : K) * c₁ * c₁ * c₂ * s - (4 : K) * c₁ * c₁ * c₂ + (6 : K) * c₁ * c₁ * s - (12 : K) * c₁ * c₁)) / ((24 : K) * c₂ * c₂))]⟩⟩,
       ⟨⟨2, 0, [(-(1 : K)), ((((v₃ : K) * c₁ * c₂ * s - (2 : K) * c₁ * s)) / ((2 : K) * c₂))]⟩, ⟨2, -1, [(((-(2 : K) * c₂)) / ((7 : K) * s)), (((-(18 : K) * (v₁ : K) * c₁ * c₂ * s - (28 : K) * (v₁ : K) * c₁ * c₂ + (12 : K) * (v₃ : K) * c₁ * c₂ * s - (12 : K) * (v₃ : K) * c₁ * c₂ - (39 : K) * c₁ * c₂ * s - (28 : K) * c₁ * c₂ - (36 : K) * c₁ * s + (12 : K) * c₁)) / ((147 : K) * s))]⟩, ⟨2, 1, [(((-(5 : K) * c₁ * s)) / ((2 : K) * c₂ * c₂)), ((((5 : K) * (v₁ : K) * c₁ * c₁ * c₂ * s + (2 : K) * (v₃ : K) * c₁ * c₁ * c₂ * s + (5 : K) * c₁ * c₁ * c₂ * s - (3 : K) * c₁ * c₁ * s)) / ((3 : K) * c₂ * c₂ * c₂))]⟩, ⟨2, 0, [(((-(5 : K) * c₁)) / ((7 : K) * c₂)), (((-(90 : K) * (v₁ : K) * c₁ * c₁ * c₂ * s - (45 : K) * (v₃ : K) * c₁ * c₁ * c₂ * s - (4 : K) * (v₃ : K) * c₁ * c₁ * c₂ - (90 : K) * c₁ * c₁ * c₂ * s + (30 : K) * c₁ * c₁ * s - (24 : K) * c₁ * c₁)) / ((294 : K) * c₂ * c₂))]⟩⟩,
       ⟨⟨1, 0, [(((-(2 : K))) / ((3 : K)))]⟩, ⟨1, 0, [((c₁) / ((4 : K)))]⟩, ⟨1, 0, [(((7 : K)) / ((3 : K) * c₂))]⟩, ⟨1, 0, [(((-(7 : K) * c₁)) / ((8 : K) * c₂))]⟩⟩⟩ := by
  dsimp (config := { zeta := true, beta := true, iota := true, proj := true }) only [B1StepStgCond]
  try generalize h__d6 : (((6 : K) * c₂ * s * (v₁ : K)) - ((9 : K) * c₂ * s * (v₃ : K)) + ((6 : K) * c₂ * s) + ((32 : K) * c₂ * (v₁ : K)) + ((32 : K) * c₂) - ((12 : K) * s)) = d__6 at *
  try generalize h__d4 : (((18 : K) * c₂ * s * (v₁ : K)) - ((33 : K) * c₂ * s * (v₃ : K)) + ((18 : K) * c₂ * s) + ((8 : K) * c₂ * (v₃ : K)) - (32 : K)) = d__4 at *
  try generalize h__d2 : (((6 : K) * (v₁ : K)) - ((11 : K) * (v₃ : K)) + (6 : K)) = d__2 at *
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
set_option maxHeartbeats 2400000 in
private theorem c1b_B0_s1b_R2_cond {K : Type u} [Field K] [CharZero K]
    (v₁ v₂ v₃ : ℤ) {c₁ c₂ s : K}
    (hc1 : c₁ ≠ 0) (hc2 : c₂ ≠ 0) (hs : s ≠ 0)
    (hv2 : v₂ = -1)
    (hd : v₁ + 2 ≤ v₃)
    (hv1ne : v₁ ≠ -1)
    (hd3 : v₁ - 2 * v₃ + 1 ≠ 0)
    (hacc : 6 * v₁ - 11 * v₃ + 6 ≠ 0)
    (hv_nz1 : ((v₁ : K) - ((2 : K) * (v₃ : K)) + (1 : K)) ≠ 0)
    (hv_nz2 : (((6 : K) * (v₁ : K)) - ((11 : K) * (v₃ : K)) + (6 : K)) ≠ 0)
    (hv_nz3 : ((v₁ : K) + (1 : K)) ≠ 0)
    (hs_nz1 : (((18 : K) * c₂ * s * (v₁ : K)) - ((33 : K) * c₂ * s * (v₃ : K)) + ((18 : K) * c₂ * s) + ((8 : K) * c₂ * (v₃ : K)) - (32 : K)) ≠ 0)
    (hs_nz2 : (((3 : K) * s) - (4 : K)) ≠ 0)
    (hs_nz3 : (((6 : K) * c₂ * s * (v₁ : K)) - ((9 : K) * c₂ * s * (v₃ : K)) + ((6 : K) * c₂ * s) + ((32 : K) * c₂ * (v₁ : K)) + ((32 : K) * c₂) - ((12 : K) * s)) ≠ 0) :
    B1StepStgCond ⟨.XE (.TL), .XR, .XE (.TL), .XL, .XL, .XE (.TR), .XL, .XL, .XE (.TL), .XE (.TL), .XE (.TL), .XE (.TR), .XE (.TR), .XE (.TE 0), .XE (.TE 0), .XE (.TE 1)⟩ (v₁) (-1) (v₃) (c₁) c₂
      ⟨(-v₁ - 1), 0, (-v₂), (v₁ - v₂)⟩ ⟨(-v₂ - v₃ - 1), (v₁ - v₂ - v₃), (-v₂), (v₁ - v₂)⟩ ⟨(-v₃), (v₁ - v₃ + 1), (-2 * v₂ - 1), (v₁ - 2 * v₂ - 1)⟩
      ⟨⟨4, 1, [(1 : K)]⟩, ⟨2, 1, [(((-c₁)) / ((2 : K)))]⟩, ⟨4, 0, [(((1 : K)) / (c₂))]⟩, ⟨2, 0, [(((-c₁)) / ((2 : K) * c₂))]⟩⟩
      ⟨⟨2, 0, [(-(1 : K)), ((((v₃ : K) * c₁ * c₂ * s - (2 : K) * c₁ * s)) / ((2 : K) * c₂))]⟩, ⟨2, -1, [(((-(2 : K) * c₂)) / ((7 : K) * s)), (((-(18 : K) * (v₁ : K) * c₁ * c₂ * s - (28 : K) * (v₁ : K) * c₁ * c₂ + (12 : K) * (v₃ : K) * c₁ * c₂ * s - (12 : K) * (v₃ : K) * c₁ * c₂ - (39 : K) * c₁ * c₂ * s - (28 : K) * c₁ * c₂ - (36 : K) * c₁ * s + (12 : K) * c₁)) / ((147 : K) * s))]⟩, ⟨2, 1, [(((-(5 : K) * c₁ * s)) / ((2 : K) * c₂ * c₂)), ((((5 : K) * (v₁ : K) * c₁ * c₁ * c₂ * s + (2 : K) * (v₃ : K) * c₁ * c₁ * c₂ * s + (5 : K) * c₁ * c₁ * c₂ * s - (3 : K) * c₁ * c₁ * s)) / ((3 : K) * c₂ * c₂ * c₂))]⟩, ⟨2, 0, [(((-(5 : K) * c₁)) / ((7 : K) * c₂)), (((-(90 : K) * (v₁ : K) * c₁ * c₁ * c₂ * s - (45 : K) * (v₃ : K) * c₁ * c₁ * c₂ * s - (4 : K) * (v₃ : K) * c₁ * c₁ * c₂ - (90 : K) * c₁ * c₁ * c₂ * s + (30 : K) * c₁ * c₁ * s - (24 : K) * c₁ * c₁)) / ((294 : K) * c₂ * c₂))]⟩⟩
      ⟨⟨2, 0, [(-(1 : K)), ((((2 : K) * (v₃ : K) * c₁ * c₂ - (6 : K) * c₁)) / ((3 : K) * c₂))]⟩, ⟨2, -1, [(((-(3 : K) * c₂)) / ((10 : K))), (((-(5 : K) * (v₁ : K) * c₁ * c₂ + (3 : K) * (v₃ : K) * c₁ * c₂ - (10 : K) * c₁ * c₂ - (12 : K) * c₁)) / ((25 : K)))]⟩, ⟨2, 1, [(((-(4 : K) * c₁)) / ((3 : K) * c₂ * c₂))]⟩, ⟨2, 0, [(((-(2 : K) * c₁)) / ((5 : K) * c₂)), (((-(20 : K) * (v₁ : K) * c₁ * c₁ * c₂ - (8 : K) * (v₃ : K) * c₁ * c₁ * c₂ - (20 : K) * c₁ * c₁ * c₂ + (12 : K) * c₁ * c₁)) / ((75 : K) * c₂ * c₂))]⟩⟩
      ⟨(-v₁ - 1), (-v₂ - 1), 1, (v₁ - v₂)⟩ ⟨(-v₂ - v₃ - 1), (v₁ - v₂ - v₃), (-3 * v₂ - 2), (v₁ - 3 * v₂ - 2)⟩ ⟨(-v₃), (v₁ - v₃ + 1), 1, (v₁ + 1)⟩
      ⟨⟨2, 1, [(((-c₁)) / ((2 : K) * c₂))]⟩,
       ⟨2, 0, [((((5 : K) * c₁)) / ((7 : K) * c₂)), ((((45 : K) * (v₁ : K) * c₁ * c₁ * c₂ * s - (30 : K) * (v₃ : K) * c₁ * c₁ * c₂ * s + (2 : K) * (v₃ : K) * c₁ * c₁ * c₂ + (45 : K) * c₁ * c₁ * c₂ * s + (90 : K) * c₁ * c₁ * s + (12 : K) * c₁ * c₁)) / ((147 : K) * c₂ * c₂))]⟩,
       ⟨2, 0, [((((2 : K) * c₁)) / ((5 : K) * c₂)), ((((20 : K) * (v₁ : K) * c₁ * c₁ * c₂ - (12 : K) * (v₃ : K) * c₁ * c₁ * c₂ + (20 : K) * c₁ * c₁ * c₂ + (48 : K) * c₁ * c₁)) / ((75 : K) * c₂ * c₂))]⟩,
       ⟨2, 1, [(-(1 : K)), ((((v₃ : K) * c₁ * c₂ * s - (2 : K) * c₁ * s)) / ((2 : K) * c₂))]⟩,
       ⟨2, 0, [(((-(1 : K))) / (c₂)), ((((8 : K) * (v₃ : K) * c₁ * c₂ + (9 : K) * c₁ * c₂ * s - (24 : K) * c₁)) / ((12 : K) * c₂ * c₂))]⟩,
       ⟨2, 2, [(((c₁ * c₁ * s)) / (c₂ * c₂ * c₂))]⟩,
       ⟨2, 1, [((((2 : K) * c₁ * c₁)) / ((3 : K) * c₂ * c₂ * c₂)), (((-c₁ * c₁ * c₁ * s)) / ((2 : K) * c₂ * c₂ * c₂))]⟩,
       ⟨2, 0, [((((2 : K) * c₁ * c₁)) / ((7 : K) * c₂ * c₂)), ((((18 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₂ * s + (28 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₂ + (9 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₂ * s + (12 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₂ + (18 : K) * c₁ * c₁ * c₁ * c₂ * s + (28 : K) * c₁ * c₁ * c₁ * c₂ - (6 : K) * c₁ * c₁ * c₁ * s - (12 : K) * c₁ * c₁ * c₁)) / ((147 : K) * c₂ * c₂ * c₂))]⟩,
       ⟨2, 1, [(((-c₁)) / ((2 : K) * c₂)), ((((3 : K) * (v₃ : K) * c₁ * c₁ * c₂ * s + (4 : K) * (v₃ : K) * c₁ * c₁ * c₂ - (6 : K) * c₁ * c₁ * s - (12 : K) * c₁ * c₁)) / ((12 : K) * c₂ * c₂))]⟩,
       ⟨2, 0, [(((c₁ * c₁ * c₁)) / ((7 : K) * c₂ * c₂ * c₂)), ((((18 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₂ * s + (28 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₂ + (9 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₂ * s - (16 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₂ + (18 : K) * c₁ * c₁ * c₁ * c₁ * c₂ * s + (28 : K) * c₁ * c₁ * c₁ * c₁ * c₂ - (6 : K) * c₁ * c₁ * c₁ * c₁ * s + (72 : K) * c₁ * c₁ * c₁ * c₁)) / ((294 : K) * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨2, 1, [(((c₁ * c₁ * c₁)) / ((7 : K) * c₂ * c₂)), ((((9 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₂ * s + (14 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₂ - (6 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₂ * s + (6 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₂ + (9 : K) * c₁ * c₁ * c₁ * c₁ * c₂ * s + (14 : K) * c₁ * c₁ * c₁ * c₁ * c₂ + (18 : K) * c₁ * c₁ * c₁ * c₁ * s - (6 : K) * c₁ * c₁ * c₁ * c₁)) / ((147 : K) * c₂ * c₂ * c₂))]⟩,
       ⟨2, 0, [(((-(3 : K) * c₁)) / ((14 : K))), (((-(9 : K) * (v₁ : K) * c₁ * c₁ * c₂ * s - (14 : K) * (v₁ : K) * c₁ * c₁ * c₂ + (6 : K) * (v₃ : K) * c₁ * c₁ * c₂ * s + (8 : K) * (v₃ : K) * c₁ * c₁ * c₂ - (9 : K) * c₁ * c₁ * c₂ * s - (28 : K) * c₁ * c₁ * c₂ - (18 : K) * c₁ * c₁ * s - (36 : K) * c₁ * c₁)) / ((98 : K) * c₂))]⟩,
       ⟨2, -1, [((c₁) / ((7 : K) * s)), ((((36 : K) * (v₁ : K) * c₁ * c₁ * c₂ * s + (56 : K) * (v₁ : K) * c₁ * c₁ * c₂ - (24 : K) * (v₃ : K) * c₁ * c₁ * c₂ * s - (32 : K) * (v₃ : K) * c₁ * c₁ * c₂ + (141 : K) * c₁ * c₁ * c₂ * s + (56 : K) * c₁ * c₁ * c₂ + (72 : K) * c₁ * c₁ * s + (144 : K) * c₁ * c₁)) / ((588 : K) * c₂ * s))]⟩,
       ⟨2, 1, [(((-c₁ * c₁ * c₁)) / ((7 : K) * c₂ * c₂ * c₂)), (((-(9 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₂ * s - (14 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₂ + (6 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₂ * s + (8 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₂ - (9 : K) * c₁ * c₁ * c₁ * c₁ * c₂ * s - (14 : K) * c₁ * c₁ * c₁ * c₁ * c₂ - (18 : K) * c₁ * c₁ * c₁ * c₁ * s - (36 : K) * c₁ * c₁ * c₁ * c₁)) / ((147 : K) * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨2, 1, [((c₁) / ((2 : K))), (((-(v₃ : K) * c₁ * c₁ * c₂ * s + (2 : K) * c₁ * c₁ * s)) / ((4 : K) * c₂))]⟩,
       ⟨2, 0, [((c₁) / ((2 : K) * c₂)), (((-(v₃ : K) * c₁ * c₁ * c₂ + (3 : K) * c₁ * c₁)) / ((3 : K) * c₂ * c₂))]⟩,
       ⟨2, -2, [(((c₂ * c₂ * c₂)) / (s * c₁ * c₁)), ((((5 : K) * c₂ * c₂ * c₂)) / ((4 : K) * c₁))]⟩,
       ⟨2, -1, [((((3 : K) * c₂)) / ((7 : K))), ((((18 : K) * (v₁ : K) * c₁ * c₂ * s + (28 : K) * (v₁ : K) * c₁ * c₂ + (9 : K) * (v₃ : K) * c₁ * c₂ * s + (12 : K) * (v₃ : K) * c₁ * c₂ + (18 : K) * c₁ * c₂ * s + (56 : K) * c₁ * c₂ - (6 : K) * c₁ * s - (12 : K) * c₁)) / ((98 : K)))]⟩,
       ⟨2, 0, [(1 : K), (((-(3 : K) * c₁ * s)) / ((4 : K)))]⟩,
       ⟨2, 0, [(1 : K), ((((5 : K) * c₁ * s)) / ((4 : K)))]⟩,
       ⟨2, 0, [(1 : K), (((-(9 : K) * c₁ * s + (8 : K) * c₁)) / ((12 : K)))]⟩,
       ⟨2, 0, [c₁, (((-(3 : K) * (v₁ : K) * c₁ * c₁ * s)) / ((4 : K)))]⟩,
       ⟨2, 0, [c₂, ((((3 : K) * c₁ * c₂ * s)) / ((4 : K)))]⟩,
       ⟨1, 0, [(1 : K)]⟩,
       ⟨1, 0, [c₁]⟩,
       ⟨1, 0, [c₂]⟩,
       ⟨2, 0, [(1 : K), ((((5 : K) * (v₃ : K) * c₁ * s)) / ((4 : K)))]⟩,
       ⟨1, 0, [c₁]⟩,
       ⟨2, 0, [c₂, ((((9 : K) * c₁ * c₂ * s - (8 : K) * c₁ * c₂)) / ((12 : K)))]⟩,
       ⟨2, 0, [(1 : K), (((-(9 : K) * (v₃ : K) * c₁ * s + (8 : K) * (v₃ : K) * c₁)) / ((12 : K)))]⟩,
       ⟨2, 0, [(((-c₁)) / (c₂)), ((((9 : K) * (v₁ : K) * c₁ * c₁ * c₂ * s + (8 : K) * (v₃ : K) * c₁ * c₁ * c₂ + (9 : K) * c₁ * c₁ * c₂ * s - (24 : K) * c₁ * c₁)) / ((12 : K) * c₂ * c₂))]⟩,
       ⟨2, 0, [(-(1 : K)), ((((2 : K) * (v₃ : K) * c₁ * c₂ - (6 : K) * c₁)) / ((3 : K) * c₂))]⟩,
       ⟨2, 0, [((c₁) / ((2 : K) * c₂)), (((-(2 : K) * (v₃ : K) * c₁ * c₁ * c₂ + (6 : K) * c₁ * c₁)) / ((3 : K) * c₂ * c₂))]⟩,
       ⟨1, 2, [(((c₁ * c₁ * c₁ * s)) / (c₂ * c₂ * c₂))]⟩,
       ⟨2, 0, [(1 : K)]⟩,
       ⟨2, 0, [((((2 : K) * c₁ * c₁)) / ((7 : K) * c₂ * c₂)), ((((36 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₂ * s + (56 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₂ - (45 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₂ * s + (80 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₂ + (36 : K) * c₁ * c₁ * c₁ * c₂ * s + (56 : K) * c₁ * c₁ * c₁ * c₂ - (12 : K) * c₁ * c₁ * c₁ * s - (24 : K) * c₁ * c₁ * c₁)) / ((294 : K) * c₂ * c₂ * c₂))]⟩,
       ⟨2, 1, [((((4 : K) * c₁ * c₁ * c₁ * c₁)) / ((21 : K) * c₂ * c₂ * c₂ * c₂)), ((((36 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ * s + (56 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ + (18 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ * s + (24 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ + (36 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ * s - (12 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s - (24 : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / ((441 : K) * c₂ * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨2, 0, [((((2 : K) * c₁ * c₁)) / ((7 : K) * c₂ * c₂)), ((((18 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₂ * s + (28 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₂ + (9 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₂ * s + (12 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₂ + (18 : K) * c₁ * c₁ * c₁ * c₂ * s + (28 : K) * c₁ * c₁ * c₁ * c₂ - (6 : K) * c₁ * c₁ * c₁ * s + (86 : K) * c₁ * c₁ * c₁)) / ((147 : K) * c₂ * c₂ * c₂))]⟩,
       ⟨2, 1, [(((-(4 : K) * c₁ * c₁ * c₁ * c₁)) / ((21 : K) * c₂ * c₂ * c₂ * c₂)), (((-(36 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ * s - (56 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ - (18 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ * s - (24 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ - (36 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ * s + (138 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s + (24 : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / ((441 : K) * c₂ * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨2, 1, [(((-(4 : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / ((21 : K) * c₂ * c₂ * c₂ * c₂ * c₂)), ((((27 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ * s - (56 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ - (123 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ * s + (32 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ + (27 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ * s + (75 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s - (144 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / ((441 : K) * c₂ * c₂ * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨2, 1, [(((-(4 : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / ((21 : K) * c₂ * c₂ * c₂ * c₂ * c₂)), ((((27 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ * s - (56 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ - (18 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ * s + (32 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ + (27 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ * s + (75 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s - (144 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / ((441 : K) * c₂ * c₂ * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨2, 1, [(((-(4 : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / ((21 : K) * c₂ * c₂ * c₂ * c₂ * c₂)), (((-(72 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ * s - (112 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ - (141 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ * s + (120 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ - (72 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ * s + (150 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s - (456 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / ((882 : K) * c₂ * c₂ * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨2, 0, [(((-c₁ * c₁ * c₁)) / ((7 : K) * c₂ * c₂ * c₂)), ((((90 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₂ * s - (56 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₂ - (291 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₂ * s + (88 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₂ + (90 : K) * c₁ * c₁ * c₁ * c₁ * c₂ * s - (56 : K) * c₁ * c₁ * c₁ * c₁ * c₂ + (12 : K) * c₁ * c₁ * c₁ * c₁ * s - (536 : K) * c₁ * c₁ * c₁ * c₁)) / ((588 : K) * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 1, [((((18 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₂ * s - (33 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₂ * s + (8 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₂ + (18 : K) * c₁ * c₁ * c₁ * c₁ * c₂ * s - (32 : K) * c₁ * c₁ * c₁ * c₁)) / ((84 : K) * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨2, 0, [(-(1 : K)), ((((5 : K) * (v₃ : K) * c₁ * s)) / ((4 : K)))]⟩,
       ⟨2, 0, [(-(1 : K)), (((-(18 : K) * (v₁ : K) * c₁ * c₂ * s + (15 : K) * (v₃ : K) * c₁ * c₂ * s + (8 : K) * (v₃ : K) * c₁ * c₂ - (18 : K) * c₁ * c₂ * s - (24 : K) * c₁)) / ((24 : K) * c₂))]⟩,
       ⟨1, 0, [((((18 : K) * (v₁ : K) * c₂ * c₂ * s - (33 : K) * (v₃ : K) * c₂ * c₂ * s + (8 : K) * (v₃ : K) * c₂ * c₂ + (18 : K) * c₂ * c₂ * s - (32 : K) * c₂)) / ((16 : K) * c₁))]⟩,
       ⟨2, 0, [(-(1 : K)), (((-(5 : K) * (v₃ : K) * c₁ * s)) / ((4 : K)))]⟩,
       ⟨2, 0, [(-(1 : K)), ((((18 : K) * (v₁ : K) * c₁ * c₂ * s - (15 : K) * (v₃ : K) * c₁ * c₂ * s - (8 : K) * (v₃ : K) * c₁ * c₂ + (18 : K) * c₁ * c₂ * s + (24 : K) * c₁)) / ((24 : K) * c₂))]⟩,
       ⟨1, 0, [((((16 : K) * c₁)) / (c₂ * (((18 : K) * c₂ * s * (v₁ : K)) - ((33 : K) * c₂ * s * (v₃ : K)) + ((18 : K) * c₂ * s) + ((8 : K) * c₂ * (v₃ : K)) - (32 : K))))]⟩,
       ⟨⟨2, 1, [(1 : K), ((((3 : K) * (v₃ : K) * c₁ * c₂ * s + (4 : K) * c₁ * s)) / ((4 : K) * c₂))]⟩, ⟨1, 1, [(((-c₁)) / ((2 : K)))]⟩, ⟨1, 0, [(((1 : K)) / (c₂))]⟩, ⟨2, 0, [(((-c₁)) / ((2 : K) * c₂)), ((((18 : K) * (v₁ : K) * c₁ * c₁ * c₂ * s - (15 : K) * (v₃ : K) * c₁ * c₁ * c₂ * s + (8 : K) * (v₃ : K) * c₁ * c₁ * c₂ + (18 : K) * c₁ * c₁ * c₂ * s - (24 : K) * c₁ * c₁)) / ((48 : K) * c₂ * c₂))]⟩⟩,
       ⟨⟨1, 0, [(-(1 : K))]⟩, ⟨1, -2, [(((-(16 : K) * c₂ * c₂)) / (c₁ * s * (((18 : K) * c₂ * s * (v₁ : K)) - ((33 : K) * c₂ * s * (v₃ : K)) + ((18 : K) * c₂ * s) + ((8 : K) * c₂ * (v₃ : K)) - (32 : K))))]⟩, ⟨1, 2, [(((c₁ * c₁ * s)) / (c₂ * c₂ * c₂))]⟩, ⟨1, 0, [((((16 : K) * c₁)) / (c₂ * (((18 : K) * c₂ * s * (v₁ : K)) - ((33 : K) * c₂ * s * (v₃ : K)) + ((18 : K) * c₂ * s) + ((8 : K) * c₂ * (v₃ : K)) - (32 : K))))]⟩⟩,
       ⟨⟨1, 0, [(-(1 : K))]⟩, ⟨1, -1, [(((-(3 : K) * c₂)) / ((7 : K)))]⟩, ⟨1, 1, [((((18 : K) * (v₁ : K) * c₁ * c₂ * s - (33 : K) * (v₃ : K) * c₁ * c₂ * s + (8 : K) * (v₃ : K) * c₁ * c₂ + (18 : K) * c₁ * c₂ * s - (32 : K) * c₁)) / ((24 : K) * c₂ * c₂))]⟩, ⟨1, 0, [((((18 : K) * (v₁ : K) * c₁ * c₂ * s - (33 : K) * (v₃ : K) * c₁ * c₂ * s + (8 : K) * (v₃ : K) * c₁ * c₂ + (18 : K) * c₁ * c₂ * s - (32 : K) * c₁)) / ((56 : K) * c₂))]⟩⟩⟩ := by
  dsimp (config := { zeta := true, beta := true, iota := true, proj := true }) only [B1StepStgCond]
  try generalize h__d6 : (((6 : K) * c₂ * s * (v₁ : K)) - ((9 : K) * c₂ * s * (v₃ : K)) + ((6 : K) * c₂ * s) + ((32 : K) * c₂ * (v₁ : K)) + ((32 : K) * c₂) - ((12 : K) * s)) = d__6 at *
  try generalize h__d4 : (((18 : K) * c₂ * s * (v₁ : K)) - ((33 : K) * c₂ * s * (v₃ : K)) + ((18 : K) * c₂ * s) + ((8 : K) * c₂ * (v₃ : K)) - (32 : K)) = d__4 at *
  try generalize h__d2 : (((6 : K) * (v₁ : K)) - ((11 : K) * (v₃ : K)) + (6 : K)) = d__2 at *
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
      by b1_jp, ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (by norm_num : (1 : K) ≠ 0)⟩, by b1_jp,
      by b1_jp, by b1_jp, ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (2 : K) ≠ 0)) hc1) hc1) (mul_ne_zero (mul_ne_zero ((by norm_num : (7 : K) ≠ 0)) hc2) hc2))⟩, by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-4 : K) ≠ 0)) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (21 : K) ≠ 0)) hc2) hc2) hc2) hc2))⟩, by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-4 : K) ≠ 0)) hc1) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (21 : K) ≠ 0)) hc2) hc2) hc2) hc2) hc2))⟩, by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-4 : K) ≠ 0)) hc1) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (21 : K) ≠ 0)) hc2) hc2) hc2) hc2) hc2))⟩, by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_zto, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-4 : K) ≠ 0)) hc1) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (21 : K) ≠ 0)) hc2) hc2) hc2) hc2) hc2))⟩, by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_zto, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-1 : K) ≠ 0)) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (7 : K) ≠ 0)) hc2) hc2) hc2))⟩, by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_zto, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hc1) hc1) hc1) hc1) hs_nz1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (84 : K) ≠ 0)) hc2) hc2) hc2) hc2))⟩, by b1_jp⟩,
     ⟨⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (4 : K) ≠ 0)) hc1) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (21 : K) ≠ 0)) hc2) hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (4 : K) ≠ 0)) hc1) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (21 : K) ≠ 0)) hc2) hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (4 : K) ≠ 0)) hc1) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (21 : K) ≠ 0)) hc2) hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (by norm_num : (-1 : K) ≠ 0), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (by norm_num : (-1 : K) ≠ 0), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (hc2) hs_nz1) (mul_ne_zero ((by norm_num : (16 : K) ≠ 0)) hc1)), by b1_om, by b1_om, by b1_eq⟩,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp⟩⟩

set_option linter.unusedVariables false in
set_option maxHeartbeats 2400000 in
private theorem c1b_B0_s1b_R3_cond {K : Type u} [Field K] [CharZero K]
    (v₁ v₂ v₃ : ℤ) {c₁ c₂ s : K}
    (hc1 : c₁ ≠ 0) (hc2 : c₂ ≠ 0) (hs : s ≠ 0)
    (hv2 : v₂ = -1)
    (hd : v₁ + 2 ≤ v₃)
    (hv1ne : v₁ ≠ -1)
    (hd3 : v₁ - 2 * v₃ + 1 ≠ 0)
    (hacc : 6 * v₁ - 11 * v₃ + 6 ≠ 0)
    (hv_nz1 : ((v₁ : K) - ((2 : K) * (v₃ : K)) + (1 : K)) ≠ 0)
    (hv_nz2 : (((6 : K) * (v₁ : K)) - ((11 : K) * (v₃ : K)) + (6 : K)) ≠ 0)
    (hv_nz3 : ((v₁ : K) + (1 : K)) ≠ 0)
    (hs_nz1 : (((18 : K) * c₂ * s * (v₁ : K)) - ((33 : K) * c₂ * s * (v₃ : K)) + ((18 : K) * c₂ * s) + ((8 : K) * c₂ * (v₃ : K)) - (32 : K)) ≠ 0)
    (hs_nz2 : (((3 : K) * s) - (4 : K)) ≠ 0)
    (hs_nz3 : (((6 : K) * c₂ * s * (v₁ : K)) - ((9 : K) * c₂ * s * (v₃ : K)) + ((6 : K) * c₂ * s) + ((32 : K) * c₂ * (v₁ : K)) + ((32 : K) * c₂) - ((12 : K) * s)) ≠ 0) :
    B1StepStgCond ⟨.XE (.TL), .XR, .XE (.TL), .XL, .XL, .XE (.TR), .XL, .XL, .XL, .XE (.TE 1), .XE (.TL), .XE (.TR), .XR, .XL, .XE (.TL), .XL⟩ (v₁) (-1) (v₃) (c₁) c₂
      ⟨(-v₁ - 1), (-v₂ - 1), 1, (v₁ - v₂)⟩ ⟨(-2 * v₁ + v₂ + v₃ - 1), (-v₁ + v₃ - 1), 1, (v₁ - v₂)⟩ ⟨(-2 * v₁ + v₃ - 2), (-v₁ + v₃ - 1), (-v₁ - v₂ + v₃ - 1), (-v₂ + v₃ - 1)⟩
      ⟨⟨2, 1, [(1 : K), ((((3 : K) * (v₃ : K) * c₁ * c₂ * s + (4 : K) * c₁ * s)) / ((4 : K) * c₂))]⟩, ⟨1, 1, [(((-c₁)) / ((2 : K)))]⟩, ⟨1, 0, [(((1 : K)) / (c₂))]⟩, ⟨2, 0, [(((-c₁)) / ((2 : K) * c₂)), ((((18 : K) * (v₁ : K) * c₁ * c₁ * c₂ * s - (15 : K) * (v₃ : K) * c₁ * c₁ * c₂ * s + (8 : K) * (v₃ : K) * c₁ * c₁ * c₂ + (18 : K) * c₁ * c₁ * c₂ * s - (24 : K) * c₁ * c₁)) / ((48 : K) * c₂ * c₂))]⟩⟩
      ⟨⟨2, 2, [(-s), (((-(v₃ : K) * c₁ * c₂ * s * s + (2 : K) * c₁ * s * s)) / ((2 : K) * c₂))]⟩, ⟨1, 2, [(((c₁ * s)) / ((2 : K)))]⟩, ⟨1, 0, [(((1 : K)) / (c₂))]⟩, ⟨2, 0, [(((-c₁)) / ((2 : K) * c₂)), ((((6 : K) * (v₁ : K) * c₁ * c₁ * c₂ * s - (4 : K) * (v₁ : K) * c₁ * c₁ * c₂ - (3 : K) * (v₃ : K) * c₁ * c₁ * c₂ * s + (4 : K) * (v₃ : K) * c₁ * c₁ * c₂ + (6 : K) * c₁ * c₁ * c₂ * s - (4 : K) * c₁ * c₁ * c₂ + (6 : K) * c₁ * c₁ * s - (12 : K) * c₁ * c₁)) / ((24 : K) * c₂ * c₂))]⟩⟩
      ⟨⟨2, 2, [(-(6 : K)), (((-(4 : K) * (v₃ : K) * c₁ * c₂ + (12 : K) * c₁)) / (c₂))]⟩, ⟨2, 2, [((6 : K) * c₁), (((-(4 : K) * (v₁ : K) * c₁ * c₁ * c₂ + (4 : K) * (v₃ : K) * c₁ * c₁ * c₂ - (4 : K) * c₁ * c₁ * c₂ - (12 : K) * c₁ * c₁)) / (c₂))]⟩, ⟨2, 1, [(((-(3 : K))) / (c₂)), (((-(2 : K) * (v₃ : K) * c₁ * c₂ + (2 : K) * c₁ * c₂ + (6 : K) * c₁)) / (c₂ * c₂))]⟩, ⟨2, 1, [((((3 : K) * c₁)) / (c₂)), (((-(2 : K) * (v₁ : K) * c₁ * c₁ * c₂ + (2 : K) * (v₃ : K) * c₁ * c₁ * c₂ - (2 : K) * c₁ * c₁ * c₂ - (6 : K) * c₁ * c₁)) / (c₂ * c₂))]⟩⟩
      ⟨(-3 * v₁ + v₂ + 2 * v₃ - 2), (-2 * v₁ + v₂ + 2 * v₃ - 1), (-2 * v₁ + 2 * v₃ - 1), (-v₁ + 2 * v₃ - 1)⟩ ⟨(-v₃), (v₁ - v₃ + 1), (-v₁ - v₂ + v₃ - 1), (-v₂ + v₃ - 1)⟩ ⟨(-v₂ - v₃ - 1), (v₁ - v₂ - v₃), (-v₂), (v₁ - v₂)⟩
      ⟨⟨2, 1, [(((-c₁)) / ((2 : K) * c₂)), ((((18 : K) * (v₁ : K) * c₁ * c₁ * c₂ * s - (33 : K) * (v₃ : K) * c₁ * c₁ * c₂ * s + (8 : K) * (v₃ : K) * c₁ * c₁ * c₂ + (18 : K) * c₁ * c₁ * c₂ * s - (24 : K) * c₁ * c₁ * s - (24 : K) * c₁ * c₁)) / ((48 : K) * c₂ * c₂))]⟩,
       ⟨2, 2, [(((c₁ * s)) / ((2 : K) * c₂)), (((-(6 : K) * (v₁ : K) * c₁ * c₁ * c₂ * s * s + (4 : K) * (v₁ : K) * c₁ * c₁ * c₂ * s + (9 : K) * (v₃ : K) * c₁ * c₁ * c₂ * s * s - (4 : K) * (v₃ : K) * c₁ * c₁ * c₂ * s - (6 : K) * c₁ * c₁ * c₂ * s * s + (4 : K) * c₁ * c₁ * c₂ * s - (18 : K) * c₁ * c₁ * s * s + (12 : K) * c₁ * c₁ * s)) / ((24 : K) * c₂ * c₂))]⟩,
       ⟨1, 3, [(((-(18 : K) * c₁)) / (c₂))]⟩,
       ⟨1, 3, [(-s)]⟩,
       ⟨1, 2, [(((-(6 : K))) / (c₂))]⟩,
       ⟨1, 2, [((((3 : K) * c₁)) / (c₂ * c₂))]⟩,
       ⟨2, 1, [((((3 : K) * c₁)) / ((2 : K) * c₂ * c₂)), (((-(18 : K) * (v₁ : K) * c₁ * c₁ * c₂ * s + (15 : K) * (v₃ : K) * c₁ * c₁ * c₂ * s + (8 : K) * (v₃ : K) * c₁ * c₁ * c₂ - (18 : K) * c₁ * c₁ * c₂ * s - (40 : K) * c₁ * c₁ * c₂ - (24 : K) * c₁ * c₁)) / ((16 : K) * c₂ * c₂ * c₂))]⟩,
       ⟨2, 1, [(((-(3 : K) * c₁ * c₁)) / ((2 : K) * c₂ * c₂)), ((((6 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₂ * s + (4 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₂ - (3 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₂ * s - (4 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₂ + (6 : K) * c₁ * c₁ * c₁ * c₂ * s + (4 : K) * c₁ * c₁ * c₁ * c₂ + (6 : K) * c₁ * c₁ * c₁ * s + (12 : K) * c₁ * c₁ * c₁)) / ((8 : K) * c₂ * c₂ * c₂))]⟩,
       ⟨2, 5, [(((-(3 : K) * c₁ * s)) / (c₂)), ((((18 : K) * (v₁ : K) * c₁ * c₁ * c₂ * s * s - (45 : K) * (v₃ : K) * c₁ * c₁ * c₂ * s * s - (8 : K) * (v₃ : K) * c₁ * c₁ * c₂ * s + (18 : K) * c₁ * c₁ * c₂ * s * s + (24 : K) * c₁ * c₁ * s)) / ((8 : K) * c₂ * c₂))]⟩,
       ⟨1, 3, [(((-(9 : K) * c₁ * c₁ * c₁)) / ((2 : K) * c₂ * c₂ * c₂))]⟩,
       ⟨1, 4, [(((-(3 : K) * c₁ * c₁ * c₁ * s)) / ((4 : K) * c₂ * c₂))]⟩,
       ⟨2, 5, [((((3 : K) * c₁ * c₁ * s)) / (c₂)), (((-(3 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₂ * s * s - (2 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₂ * s + (9 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₂ * s * s + (2 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₂ * s - (3 : K) * c₁ * c₁ * c₁ * c₂ * s * s - (2 : K) * c₁ * c₁ * c₁ * c₂ * s - (3 : K) * c₁ * c₁ * c₁ * s * s - (6 : K) * c₁ * c₁ * c₁ * s)) / ((2 : K) * c₂ * c₂))]⟩,
       ⟨1, 4, [(((-(3 : K) * c₁ * c₁ * s)) / ((2 : K) * c₂))]⟩,
       ⟨1, 6, [((((9 : K) * c₁ * c₁ * c₁ * s)) / ((2 : K) * c₂ * c₂ * c₂))]⟩,
       ⟨1, 3, [(((c₁ * s)) / ((2 : K)))]⟩,
       ⟨1, 2, [((((3 : K) * c₁)) / (c₂))]⟩,
       ⟨1, -2, [(((c₂ * c₂)) / ((3 : K) * c₁))]⟩,
       ⟨2, 0, [(-c₁), (((-(6 : K) * (v₁ : K) * c₁ * c₁ * c₂ * s + (8 : K) * (v₁ : K) * c₁ * c₁ * c₂ + (9 : K) * (v₃ : K) * c₁ * c₁ * c₂ * s - (6 : K) * c₁ * c₁ * c₂ * s + (8 : K) * c₁ * c₁ * c₂ + (12 : K) * c₁ * c₁ * s)) / ((24 : K) * c₂))]⟩,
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
       ⟨1, 2, [(((-(6 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₂ * s - (32 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₂ + (9 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₂ * s - (6 : K) * c₁ * c₁ * c₁ * c₂ * s - (32 : K) * c₁ * c₁ * c₁ * c₂ + (12 : K) * c₁ * c₁ * c₁ * s)) / ((16 : K) * c₂ * c₂ * c₂))]⟩,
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
  try generalize h__d6 : (((6 : K) * c₂ * s * (v₁ : K)) - ((9 : K) * c₂ * s * (v₃ : K)) + ((6 : K) * c₂ * s) + ((32 : K) * c₂ * (v₁ : K)) + ((32 : K) * c₂) - ((12 : K) * s)) = d__6 at *
  try generalize h__d4 : (((18 : K) * c₂ * s * (v₁ : K)) - ((33 : K) * c₂ * s * (v₃ : K)) + ((18 : K) * c₂ * s) + ((8 : K) * c₂ * (v₃ : K)) - (32 : K)) = d__4 at *
  try generalize h__d2 : (((6 : K) * (v₁ : K)) - ((11 : K) * (v₃ : K)) + (6 : K)) = d__2 at *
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
      by b1_jp, by b1_jp, ⟨by b1_om, by b1_om, by b1_om, by b1_zto, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-1 : K) ≠ 0)) hc1) hc1) hc1) hs_nz3) (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (16 : K) ≠ 0)) hc2) hc2) hc2))⟩, by b1_jp,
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

set_option maxHeartbeats 1600000 in
theorem classB1_c1b_B0_s1b_norm {K : Type u} [Field K] [CharZero K]
    {F₀ F₁ F₂ F₃ : RatFunc K} {v₁ v₂ v₃ : ℤ} {c₁ c₂ : K}
    (hc1 : c₁ ≠ 0) (hc2 : c₂ ≠ 0)
    (hF₀ : HasOrdVal F₀ 0 1) (hF₁ : HasOrdVal F₁ v₁ c₁)
    (hF₂ : HasOrdVal F₂ v₂ c₂) (hF₃ : HasOrdVal F₃ v₃ 1)
    (hv2 : v₂ = -1) (hd : v₁ + 2 ≤ v₃) (hv1ne : v₁ ≠ -1) (hd3 : v₁ - 2 * v₃ + 1 ≠ 0) (hacc : 6 * v₁ - 11 * v₃ + 6 ≠ 0) :
    B1NormGoal F₀ F₁ F₂ F₃ := by
  rw [hv2] at hF₂
  have hv_nz1 : ((v₁ : K) - ((2 : K) * (v₃ : K)) + (1 : K)) ≠ 0 := by
    have heq : ((v₁ : K) - ((2 : K) * (v₃ : K)) + (1 : K)) = (((v₁ - ((2 : ℤ) * v₃) + (1 : ℤ)) : ℤ) : K) := by push_cast; ring
    rw [heq]; exact Int.cast_ne_zero.mpr (by omega)
  have hv_nz2 : (((6 : K) * (v₁ : K)) - ((11 : K) * (v₃ : K)) + (6 : K)) ≠ 0 := by
    have heq : (((6 : K) * (v₁ : K)) - ((11 : K) * (v₃ : K)) + (6 : K)) = (((((6 : ℤ) * v₁) - ((11 : ℤ) * v₃) + (6 : ℤ)) : ℤ) : K) := by push_cast; ring
    rw [heq]; exact Int.cast_ne_zero.mpr (by omega)
  have hv_nz3 : ((v₁ : K) + (1 : K)) ≠ 0 := by
    have heq : ((v₁ : K) + (1 : K)) = (((v₁ + (1 : ℤ)) : ℤ) : K) := by push_cast; ring
    rw [heq]; exact Int.cast_ne_zero.mpr (by omega)
  let sP0 : Polynomial K := polyOfList [(((8 : K) * c₂ * (v₃ : K)) - (32 : K)), (((18 : K) * c₂ * (v₁ : K)) - ((33 : K) * c₂ * (v₃ : K)) + ((18 : K) * c₂))]
  let sP1 : Polynomial K := polyOfList [(-4 : K), (3 : K)]
  let sP2 : Polynomial K := polyOfList [(((32 : K) * c₂ * (v₁ : K)) + ((32 : K) * c₂)), (((6 : K) * c₂ * (v₁ : K)) - ((9 : K) * c₂ * (v₃ : K)) + ((6 : K) * c₂) - (12 : K))]
  obtain ⟨s, hs, hs_all⟩ := exists_ne_zero_eval_ne_zero [sP0, sP1, sP2] (by
    intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl
    · exact poly_ne_zero_of_coeff 1 (by rw [polyOfList_coeff]; dsimp [listCoeff, List.getD]; exact (by have h_fac : (((18 : K) * c₂ * (v₁ : K)) - ((33 : K) * c₂ * (v₃ : K)) + ((18 : K) * c₂)) = (3 : K) * c₂ * (((6 : K) * (v₁ : K)) - ((11 : K) * (v₃ : K)) + (6 : K)) := (by ring); rw [h_fac]; exact mul_ne_zero (mul_ne_zero ((by norm_num : (3 : K) ≠ 0)) hc2) hv_nz2 : (((18 : K) * c₂ * (v₁ : K)) - ((33 : K) * c₂ * (v₃ : K)) + ((18 : K) * c₂)) ≠ 0))
    · exact poly_ne_zero_of_coeff 0 (by rw [polyOfList_coeff]; dsimp [listCoeff, List.getD]; exact (by norm_num : (-4 : K) ≠ 0))
    · exact poly_ne_zero_of_coeff 0 (by rw [polyOfList_coeff]; dsimp [listCoeff, List.getD]; exact (by have h_fac : (((32 : K) * c₂ * (v₁ : K)) + ((32 : K) * c₂)) = (32 : K) * c₂ * ((v₁ : K) + (1 : K)) := (by ring); rw [h_fac]; exact mul_ne_zero (mul_ne_zero ((by norm_num : (32 : K) ≠ 0)) hc2) hv_nz3 : (((32 : K) * c₂ * (v₁ : K)) + ((32 : K) * c₂)) ≠ 0))
  )
  have hs_nz1 : (((18 : K) * c₂ * s * (v₁ : K)) - ((33 : K) * c₂ * s * (v₃ : K)) + ((18 : K) * c₂ * s) + ((8 : K) * c₂ * (v₃ : K)) - (32 : K)) ≠ 0 := by
    have hev := hs_all sP0 (by simp)
    convert hev using 1; simp only [sP0, polyOfList, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_zero]; ring
  have hs_nz2 : (((3 : K) * s) - (4 : K)) ≠ 0 := by
    have hev := hs_all sP1 (by simp)
    convert hev using 1; simp only [sP1, polyOfList, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_zero]; ring
  have hs_nz3 : (((6 : K) * c₂ * s * (v₁ : K)) - ((9 : K) * c₂ * s * (v₃ : K)) + ((6 : K) * c₂ * s) + ((32 : K) * c₂ * (v₁ : K)) + ((32 : K) * c₂) - ((12 : K) * s)) ≠ 0 := by
    have hev := hs_all sP2 (by simp)
    convert hev using 1; simp only [sP2, polyOfList, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_zero]; ring
  have hcM0 := c1b_B0_s1b_M0_cond v₁ v₂ v₃ hc1 hc2 hs hv2 hd hv1ne hd3 hacc hv_nz1 hv_nz2 hv_nz3 hs_nz1 hs_nz2 hs_nz3
  have hM0 := mkB1CurveBlockD_xtK hF₀ hF₁ hF₂ hF₃ 4 (by b1_om) (-v₂) (-v₁ - 1) 1 (by b1_om) 0 1
    (C_k := (((1 : K)) / (c₂))) (A_k := (1 : K)) (div_ne_zero ((by norm_num : (1 : K) ≠ 0)) (hc2)) (by norm_num : (1 : K) ≠ 0) (.XE (.TE 0)) (.XL) hcM0.1 hcM0.2.1
    (v₁ - v₂) 0 _ _ (by b1_om) (by b1_om) hcM0.2.2.1 hcM0.2.2.2
  have hcM1 := c1b_B0_s1b_M1_cond v₁ v₂ v₃ hc1 hc2 hs hv2 hd hv1ne hd3 hacc hv_nz1 hv_nz2 hv_nz3 hs_nz1 hs_nz2 hs_nz3
  have hM1 := mkB1CurveBlockD_xtK hF₀ hF₁ hF₂ hF₃ 4 (by b1_om) (-v₂) (-v₁ - 1) 1 (by b1_om) 0 1
    (C_k := (((2 : K)) / (c₂))) (A_k := s) (div_ne_zero ((by norm_num : (2 : K) ≠ 0)) (hc2)) hs (.XE (.TE 0)) (.XL) hcM1.1 hcM1.2.1
    (v₁ - v₂) 0 _ _ (by b1_om) (by b1_om) hcM1.2.2.1 hcM1.2.2.2
  have hcM2 := c1b_B0_s1b_M2_cond v₁ v₂ v₃ hc1 hc2 hs hv2 hd hv1ne hd3 hacc hv_nz1 hv_nz2 hv_nz3 hs_nz1 hs_nz2 hs_nz3
  have hM2 := mkB1CurveBlockD_xtK hF₀ hF₁ hF₂ hF₃ 4 (by b1_om) (-v₂) (-v₁ - 1) 1 (by b1_om) 0 1
    (C_k := (((1 : K)) / (c₂))) (A_k := (2 : K)) (div_ne_zero ((by norm_num : (1 : K) ≠ 0)) (hc2)) (by norm_num : (2 : K) ≠ 0) (.XE (.TE 0)) (.XL) hcM2.1 hcM2.2.1
    (v₁ - v₂) 0 _ _ (by b1_om) (by b1_om) hcM2.2.2.1 hcM2.2.2.2
  have hcM3 := c1b_B0_s1b_M3_cond v₁ v₂ v₃ hc1 hc2 hs hv2 hd hv1ne hd3 hacc hv_nz1 hv_nz2 hv_nz3 hs_nz1 hs_nz2 hs_nz3
  have hM3 := mkB1CurveBlockD_xtK hF₀ hF₁ hF₂ hF₃ 4 (by b1_om) (-v₂) (-v₁ - 1) 1 (by b1_om) 0 1
    (C_k := (((3 : K)) / (c₂))) (A_k := (1 : K)) (div_ne_zero ((by norm_num : (3 : K) ≠ 0)) (hc2)) (by norm_num : (1 : K) ≠ 0) (.XE (.TE 0)) (.XL) hcM3.1 hcM3.2.1
    (v₁ - v₂) 0 _ _ (by b1_om) (by b1_om) hcM3.2.2.1 hcM3.2.2.2
  have hcM4 := c1b_B0_s1b_M4_cond v₁ v₂ v₃ hc1 hc2 hs hv2 hd hv1ne hd3 hacc hv_nz1 hv_nz2 hv_nz3 hs_nz1 hs_nz2 hs_nz3
  have hM4 := mkB1CurveBlockD_xtK hF₀ hF₁ hF₂ hF₃ 4 (by b1_om) (-v₂) (-v₁ - 1) 1 (by b1_om) 0 1
    (C_k := (((1 : K)) / (c₂))) (A_k := (3 : K)) (div_ne_zero ((by norm_num : (1 : K) ≠ 0)) (hc2)) (by norm_num : (3 : K) ≠ 0) (.XE (.TE 0)) (.XL) hcM4.1 hcM4.2.1
    (v₁ - v₂) 0 _ _ (by b1_om) (by b1_om) hcM4.2.2.1 hcM4.2.2.2
  have hcM5 := c1b_B0_s1b_M5_cond v₁ v₂ v₃ hc1 hc2 hs hv2 hd hv1ne hd3 hacc hv_nz1 hv_nz2 hv_nz3 hs_nz1 hs_nz2 hs_nz3
  have hM5 := mkB1CurveBlockD_xtK hF₀ hF₁ hF₂ hF₃ 4 (by b1_om) (-v₂) (-v₁ - 1) 1 (by b1_om) 0 1
    (C_k := (((2 : K)) / (c₂))) (A_k := (3 : K)) (div_ne_zero ((by norm_num : (2 : K) ≠ 0)) (hc2)) (by norm_num : (3 : K) ≠ 0) (.XE (.TE 0)) (.XL) hcM5.1 hcM5.2.1
    (v₁ - v₂) 0 _ _ (by b1_om) (by b1_om) hcM5.2.2.1 hcM5.2.2.2
  have hL0 := b1_step_ord_xt_staged hF₀ hF₁ hF₂ hF₃ hM0.2.2 hM1.2.2 hM2.2.2 _ _ _ _ _ (c1b_B0_s1b_L0_cond v₁ v₂ v₃ hc1 hc2 hs hv2 hd hv1ne hd3 hacc hv_nz1 hv_nz2 hv_nz3 hs_nz1 hs_nz2 hs_nz3)
  have hL1 := b1_step_ord_xt_staged hF₀ hF₁ hF₂ hF₃ hL0.2.1 hM3.2.2 hM4.2.2 _ _ _ _ _ (c1b_B0_s1b_L1_cond v₁ v₂ v₃ hc1 hc2 hs hv2 hd hv1ne hd3 hacc hv_nz1 hv_nz2 hv_nz3 hs_nz1 hs_nz2 hs_nz3)
  have hL2 := b1_step_ord_xt_staged hF₀ hF₁ hF₂ hF₃ hL0.2.2.1 hL1.2.2.1 hM5.2.2 _ _ _ _ _ (c1b_B0_s1b_L2_cond v₁ v₂ v₃ hc1 hc2 hs hv2 hd hv1ne hd3 hacc hv_nz1 hv_nz2 hv_nz3 hs_nz1 hs_nz2 hs_nz3)
  have hL3 := b1_step_ord_xt_staged hF₀ hF₁ hF₂ hF₃ hL0.2.2.2 hL1.2.2.2 hL2.2.2.2 _ _ _ _ _ (c1b_B0_s1b_L3_cond v₁ v₂ v₃ hc1 hc2 hs hv2 hd hv1ne hd3 hacc hv_nz1 hv_nz2 hv_nz3 hs_nz1 hs_nz2 hs_nz3)
  have hR0 := b1_step_ord_xt_staged hF₀ hF₁ hF₂ hF₃ hM2.2.2 hM4.2.2 hM5.2.2 _ _ _ _ _ (c1b_B0_s1b_R0_cond v₁ v₂ v₃ hc1 hc2 hs hv2 hd hv1ne hd3 hacc hv_nz1 hv_nz2 hv_nz3 hs_nz1 hs_nz2 hs_nz3)
  have hR1 := b1_step_ord_xt_staged hF₀ hF₁ hF₂ hF₃ hM1.2.2 hM3.2.2 hR0.2.2.2 _ _ _ _ _ (c1b_B0_s1b_R1_cond v₁ v₂ v₃ hc1 hc2 hs hv2 hd hv1ne hd3 hacc hv_nz1 hv_nz2 hv_nz3 hs_nz1 hs_nz2 hs_nz3)
  have hR2 := b1_step_ord_xt_staged hF₀ hF₁ hF₂ hF₃ hM0.2.2 hR1.2.2.1 hR0.2.2.1 _ _ _ _ _ (c1b_B0_s1b_R2_cond v₁ v₂ v₃ hc1 hc2 hs hv2 hd hv1ne hd3 hacc hv_nz1 hv_nz2 hv_nz3 hs_nz1 hs_nz2 hs_nz3)
  have hR3 := b1_step_ord_xt_staged hF₀ hF₁ hF₂ hF₃ hR2.2.1 hR1.2.1 hR0.2.1 _ _ _ _ _ (c1b_B0_s1b_R3_cond v₁ v₂ v₃ hc1 hc2 hs hv2 hd hv1ne hd3 hacc hv_nz1 hv_nz2 hv_nz3 hs_nz1 hs_nz2 hs_nz3)
  refine finish_xt_chamber ⟨hM0.1, hM0.2.1⟩ ⟨hM1.1, hM1.2.1⟩ ⟨hM2.1, hM2.2.1⟩
    ⟨hM3.1, hM3.2.1⟩ ⟨hM4.1, hM4.2.1⟩ ⟨hM5.1, hM5.2.1⟩
    hL0.1 hL1.1 hL2.1 hL3.1 hR0.1 hR1.1 hR2.1 hR3.1 2 1 0 ?_
  simp only [leftPath, rightPath, step₁₂₃, step₁₂₄, step₁₃₄, step₂₃₄, onTriple, readTriple,
    Function.update_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Fin.isValue, Fin.reduceEq, ↓reduceIte]
  exact pgl2_of_ord_neK hL3.2.1 hR3.2.2.2 1 0 (by dsimp; omega)

set_option linter.unusedVariables false in
private theorem c1b_B0_s2b_M0_cond {K : Type u} [Field K] [CharZero K]
    (v₁ v₂ v₃ : ℤ) {c₁ c₂ s : K}
    (hc1 : c₁ ≠ 0) (hc2 : c₂ ≠ 0) (hs : s ≠ 0)
    (hv2 : v₂ = -1)
    (hd : v₁ + 2 ≤ v₃)
    (hd3 : v₁ - 2 * v₃ + 1 ≠ 0)
    (ha1 : 2 * v₁ - v₃ + 2 ≠ 0)
    (ha2 : 2 * v₁ - 3 * v₃ + 2 ≠ 0)
    (hv_nz1 : ((v₁ : K) - ((2 : K) * (v₃ : K)) + (1 : K)) ≠ 0)
    (hv_nz2 : (((2 : K) * (v₁ : K)) - (v₃ : K) + (2 : K)) ≠ 0)
    (hv_nz3 : (((2 : K) * (v₁ : K)) - ((3 : K) * (v₃ : K)) + (2 : K)) ≠ 0)
    (hs_nz1 : (((2 : K) * c₂ * (s * s) * (v₁ : K)) + ((2 : K) * c₂ * (s * s)) + ((6 : K) * c₂ * s * (v₁ : K)) + ((6 : K) * c₂ * s) + ((18 : K) * c₂ * (v₁ : K)) - ((9 : K) * c₂ * (v₃ : K)) + ((18 : K) * c₂) - ((6 : K) * s)) ≠ 0)
    (hs_nz2 : (((2 : K) * c₂ * (s * s) * (v₃ : K)) - ((3 : K) * c₂ * s * (v₃ : K)) + ((18 : K) * c₂ * (v₁ : K)) - ((27 : K) * c₂ * (v₃ : K)) + ((18 : K) * c₂) - ((8 : K) * (s * s))) ≠ 0)
    (hs_nz3 : (((2 : K) * s) - (3 : K)) ≠ 0) :
    XTCondQ (.XE (.TE 0)) 0 ((-1) * 1 + (-v₂)) ⟨4, 0, [1]⟩ ⟨4, 0, [c₂ * ((((1 : K)) / (c₂)))]⟩ ∧
    XTCondQ (.XL) (match (.XE (.TE 0) : XTMode) with | .XL => 0 | .XR => (-1) * 1 + (-v₂) | .XE _ => 0) ((v₃) * 1 + (-v₁ - 1))
      (xtAddJ (.XE (.TE 0)) ⟨4, 0, [1]⟩ ⟨4, 0, [c₂ * ((((1 : K)) / (c₂)))]⟩) ⟨4, 1, [(1 : K)]⟩ ∧
    JPDivOK ⟨4, 0, [-((c₁) * ((((1 : K)) / (c₂))))]⟩ (xtAddJ (.XL) (xtAddJ (.XE (.TE 0)) ⟨4, 0, [1]⟩ ⟨4, 0, [c₂ * ((((1 : K)) / (c₂)))]⟩) ⟨4, 1, [(1 : K)]⟩) ⟨2, 0, [(((-c₁)) / ((2 : K) * c₂))]⟩ ∧
    JPDivOK (jpMul ⟨4, 1, [(1 : K)]⟩ ⟨2, 0, [(((-c₁)) / ((2 : K) * c₂))]⟩) ⟨4, 0, [(((1 : K)) / (c₂))]⟩ ⟨2, 1, [(((-c₁)) / ((2 : K)))]⟩ := by
  try generalize h__d4 : (((2 : K) * c₂ * (s * s) * (v₁ : K)) + ((2 : K) * c₂ * (s * s)) + ((6 : K) * c₂ * s * (v₁ : K)) + ((6 : K) * c₂ * s) + ((18 : K) * c₂ * (v₁ : K)) - ((9 : K) * c₂ * (v₃ : K)) + ((18 : K) * c₂) - ((6 : K) * s)) = d__4 at *
  try generalize h__d5 : (((2 : K) * c₂ * (s * s) * (v₃ : K)) - ((3 : K) * c₂ * s * (v₃ : K)) + ((18 : K) * c₂ * (v₁ : K)) - ((27 : K) * c₂ * (v₃ : K)) + ((18 : K) * c₂) - ((8 : K) * (s * s))) = d__5 at *
  try generalize h__d3 : (((2 : K) * (v₁ : K)) - ((3 : K) * (v₃ : K)) + (2 : K)) = d__3 at *
  try generalize h__d1 : ((v₁ : K) - ((2 : K) * (v₃ : K)) + (1 : K)) = d__1 at *
  try generalize h__d2 : (((2 : K) * (v₁ : K)) - (v₃ : K) + (2 : K)) = d__2 at *
  try generalize h__d6 : (((2 : K) * s) - (3 : K)) = d__6 at *
  refine ⟨⟨by b1_om, by b1_om, by b1_om, by b1_zto, by b1_nz_goal (by norm_num : (2 : K) ≠ 0)⟩, (by b1_om),
    ⟨by b1_om, by b1_nz_goal (by norm_num : (2 : K) ≠ 0), by b1_om, by b1_om, by b1_eq⟩,
    ⟨by b1_om, by b1_nz_goal (div_ne_zero ((by norm_num : (1 : K) ≠ 0)) (hc2)), by b1_om, by b1_om, by b1_eq⟩⟩

set_option linter.unusedVariables false in
private theorem c1b_B0_s2b_M1_cond {K : Type u} [Field K] [CharZero K]
    (v₁ v₂ v₃ : ℤ) {c₁ c₂ s : K}
    (hc1 : c₁ ≠ 0) (hc2 : c₂ ≠ 0) (hs : s ≠ 0)
    (hv2 : v₂ = -1)
    (hd : v₁ + 2 ≤ v₃)
    (hd3 : v₁ - 2 * v₃ + 1 ≠ 0)
    (ha1 : 2 * v₁ - v₃ + 2 ≠ 0)
    (ha2 : 2 * v₁ - 3 * v₃ + 2 ≠ 0)
    (hv_nz1 : ((v₁ : K) - ((2 : K) * (v₃ : K)) + (1 : K)) ≠ 0)
    (hv_nz2 : (((2 : K) * (v₁ : K)) - (v₃ : K) + (2 : K)) ≠ 0)
    (hv_nz3 : (((2 : K) * (v₁ : K)) - ((3 : K) * (v₃ : K)) + (2 : K)) ≠ 0)
    (hs_nz1 : (((2 : K) * c₂ * (s * s) * (v₁ : K)) + ((2 : K) * c₂ * (s * s)) + ((6 : K) * c₂ * s * (v₁ : K)) + ((6 : K) * c₂ * s) + ((18 : K) * c₂ * (v₁ : K)) - ((9 : K) * c₂ * (v₃ : K)) + ((18 : K) * c₂) - ((6 : K) * s)) ≠ 0)
    (hs_nz2 : (((2 : K) * c₂ * (s * s) * (v₃ : K)) - ((3 : K) * c₂ * s * (v₃ : K)) + ((18 : K) * c₂ * (v₁ : K)) - ((27 : K) * c₂ * (v₃ : K)) + ((18 : K) * c₂) - ((8 : K) * (s * s))) ≠ 0)
    (hs_nz3 : (((2 : K) * s) - (3 : K)) ≠ 0) :
    XTCondQ (.XE (.TE 0)) 0 ((-1) * 1 + (-v₂)) ⟨4, 0, [1]⟩ ⟨4, 0, [c₂ * ((((2 : K)) / (c₂)))]⟩ ∧
    XTCondQ (.XL) (match (.XE (.TE 0) : XTMode) with | .XL => 0 | .XR => (-1) * 1 + (-v₂) | .XE _ => 0) ((v₃) * 1 + (-v₁ - 1))
      (xtAddJ (.XE (.TE 0)) ⟨4, 0, [1]⟩ ⟨4, 0, [c₂ * ((((2 : K)) / (c₂)))]⟩) ⟨4, 1, [(1 : K)]⟩ ∧
    JPDivOK ⟨4, 0, [-((c₁) * ((((2 : K)) / (c₂))))]⟩ (xtAddJ (.XL) (xtAddJ (.XE (.TE 0)) ⟨4, 0, [1]⟩ ⟨4, 0, [c₂ * ((((2 : K)) / (c₂)))]⟩) ⟨4, 1, [(1 : K)]⟩) ⟨2, 0, [(((-(2 : K) * c₁)) / ((3 : K) * c₂))]⟩ ∧
    JPDivOK (jpMul ⟨4, 1, [(1 : K)]⟩ ⟨2, 0, [(((-(2 : K) * c₁)) / ((3 : K) * c₂))]⟩) ⟨4, 0, [(((2 : K)) / (c₂))]⟩ ⟨2, 1, [(((-c₁)) / ((3 : K)))]⟩ := by
  try generalize h__d4 : (((2 : K) * c₂ * (s * s) * (v₁ : K)) + ((2 : K) * c₂ * (s * s)) + ((6 : K) * c₂ * s * (v₁ : K)) + ((6 : K) * c₂ * s) + ((18 : K) * c₂ * (v₁ : K)) - ((9 : K) * c₂ * (v₃ : K)) + ((18 : K) * c₂) - ((6 : K) * s)) = d__4 at *
  try generalize h__d5 : (((2 : K) * c₂ * (s * s) * (v₃ : K)) - ((3 : K) * c₂ * s * (v₃ : K)) + ((18 : K) * c₂ * (v₁ : K)) - ((27 : K) * c₂ * (v₃ : K)) + ((18 : K) * c₂) - ((8 : K) * (s * s))) = d__5 at *
  try generalize h__d3 : (((2 : K) * (v₁ : K)) - ((3 : K) * (v₃ : K)) + (2 : K)) = d__3 at *
  try generalize h__d1 : ((v₁ : K) - ((2 : K) * (v₃ : K)) + (1 : K)) = d__1 at *
  try generalize h__d2 : (((2 : K) * (v₁ : K)) - (v₃ : K) + (2 : K)) = d__2 at *
  try generalize h__d6 : (((2 : K) * s) - (3 : K)) = d__6 at *
  refine ⟨⟨by b1_om, by b1_om, by b1_om, by b1_zto, by b1_nz_goal (by norm_num : (3 : K) ≠ 0)⟩, (by b1_om),
    ⟨by b1_om, by b1_nz_goal (by norm_num : (3 : K) ≠ 0), by b1_om, by b1_om, by b1_eq⟩,
    ⟨by b1_om, by b1_nz_goal (div_ne_zero ((by norm_num : (2 : K) ≠ 0)) (hc2)), by b1_om, by b1_om, by b1_eq⟩⟩

set_option linter.unusedVariables false in
private theorem c1b_B0_s2b_M2_cond {K : Type u} [Field K] [CharZero K]
    (v₁ v₂ v₃ : ℤ) {c₁ c₂ s : K}
    (hc1 : c₁ ≠ 0) (hc2 : c₂ ≠ 0) (hs : s ≠ 0)
    (hv2 : v₂ = -1)
    (hd : v₁ + 2 ≤ v₃)
    (hd3 : v₁ - 2 * v₃ + 1 ≠ 0)
    (ha1 : 2 * v₁ - v₃ + 2 ≠ 0)
    (ha2 : 2 * v₁ - 3 * v₃ + 2 ≠ 0)
    (hv_nz1 : ((v₁ : K) - ((2 : K) * (v₃ : K)) + (1 : K)) ≠ 0)
    (hv_nz2 : (((2 : K) * (v₁ : K)) - (v₃ : K) + (2 : K)) ≠ 0)
    (hv_nz3 : (((2 : K) * (v₁ : K)) - ((3 : K) * (v₃ : K)) + (2 : K)) ≠ 0)
    (hs_nz1 : (((2 : K) * c₂ * (s * s) * (v₁ : K)) + ((2 : K) * c₂ * (s * s)) + ((6 : K) * c₂ * s * (v₁ : K)) + ((6 : K) * c₂ * s) + ((18 : K) * c₂ * (v₁ : K)) - ((9 : K) * c₂ * (v₃ : K)) + ((18 : K) * c₂) - ((6 : K) * s)) ≠ 0)
    (hs_nz2 : (((2 : K) * c₂ * (s * s) * (v₃ : K)) - ((3 : K) * c₂ * s * (v₃ : K)) + ((18 : K) * c₂ * (v₁ : K)) - ((27 : K) * c₂ * (v₃ : K)) + ((18 : K) * c₂) - ((8 : K) * (s * s))) ≠ 0)
    (hs_nz3 : (((2 : K) * s) - (3 : K)) ≠ 0) :
    XTCondQ (.XE (.TE 0)) 0 ((-1) * 1 + (-v₂)) ⟨4, 0, [1]⟩ ⟨4, 0, [c₂ * ((((1 : K)) / (c₂)))]⟩ ∧
    XTCondQ (.XL) (match (.XE (.TE 0) : XTMode) with | .XL => 0 | .XR => (-1) * 1 + (-v₂) | .XE _ => 0) ((v₃) * 1 + (-v₁ - 1))
      (xtAddJ (.XE (.TE 0)) ⟨4, 0, [1]⟩ ⟨4, 0, [c₂ * ((((1 : K)) / (c₂)))]⟩) ⟨4, 1, [s]⟩ ∧
    JPDivOK ⟨4, 0, [-((c₁) * ((((1 : K)) / (c₂))))]⟩ (xtAddJ (.XL) (xtAddJ (.XE (.TE 0)) ⟨4, 0, [1]⟩ ⟨4, 0, [c₂ * ((((1 : K)) / (c₂)))]⟩) ⟨4, 1, [s]⟩) ⟨2, 0, [(((-c₁)) / ((2 : K) * c₂))]⟩ ∧
    JPDivOK (jpMul ⟨4, 1, [s]⟩ ⟨2, 0, [(((-c₁)) / ((2 : K) * c₂))]⟩) ⟨4, 0, [(((1 : K)) / (c₂))]⟩ ⟨2, 1, [(((-c₁ * s)) / ((2 : K)))]⟩ := by
  try generalize h__d4 : (((2 : K) * c₂ * (s * s) * (v₁ : K)) + ((2 : K) * c₂ * (s * s)) + ((6 : K) * c₂ * s * (v₁ : K)) + ((6 : K) * c₂ * s) + ((18 : K) * c₂ * (v₁ : K)) - ((9 : K) * c₂ * (v₃ : K)) + ((18 : K) * c₂) - ((6 : K) * s)) = d__4 at *
  try generalize h__d5 : (((2 : K) * c₂ * (s * s) * (v₃ : K)) - ((3 : K) * c₂ * s * (v₃ : K)) + ((18 : K) * c₂ * (v₁ : K)) - ((27 : K) * c₂ * (v₃ : K)) + ((18 : K) * c₂) - ((8 : K) * (s * s))) = d__5 at *
  try generalize h__d3 : (((2 : K) * (v₁ : K)) - ((3 : K) * (v₃ : K)) + (2 : K)) = d__3 at *
  try generalize h__d1 : ((v₁ : K) - ((2 : K) * (v₃ : K)) + (1 : K)) = d__1 at *
  try generalize h__d2 : (((2 : K) * (v₁ : K)) - (v₃ : K) + (2 : K)) = d__2 at *
  try generalize h__d6 : (((2 : K) * s) - (3 : K)) = d__6 at *
  refine ⟨⟨by b1_om, by b1_om, by b1_om, by b1_zto, by b1_nz_goal (by norm_num : (2 : K) ≠ 0)⟩, (by b1_om),
    ⟨by b1_om, by b1_nz_goal (by norm_num : (2 : K) ≠ 0), by b1_om, by b1_om, by b1_eq⟩,
    ⟨by b1_om, by b1_nz_goal (div_ne_zero ((by norm_num : (1 : K) ≠ 0)) (hc2)), by b1_om, by b1_om, by b1_eq⟩⟩

set_option linter.unusedVariables false in
private theorem c1b_B0_s2b_M3_cond {K : Type u} [Field K] [CharZero K]
    (v₁ v₂ v₃ : ℤ) {c₁ c₂ s : K}
    (hc1 : c₁ ≠ 0) (hc2 : c₂ ≠ 0) (hs : s ≠ 0)
    (hv2 : v₂ = -1)
    (hd : v₁ + 2 ≤ v₃)
    (hd3 : v₁ - 2 * v₃ + 1 ≠ 0)
    (ha1 : 2 * v₁ - v₃ + 2 ≠ 0)
    (ha2 : 2 * v₁ - 3 * v₃ + 2 ≠ 0)
    (hv_nz1 : ((v₁ : K) - ((2 : K) * (v₃ : K)) + (1 : K)) ≠ 0)
    (hv_nz2 : (((2 : K) * (v₁ : K)) - (v₃ : K) + (2 : K)) ≠ 0)
    (hv_nz3 : (((2 : K) * (v₁ : K)) - ((3 : K) * (v₃ : K)) + (2 : K)) ≠ 0)
    (hs_nz1 : (((2 : K) * c₂ * (s * s) * (v₁ : K)) + ((2 : K) * c₂ * (s * s)) + ((6 : K) * c₂ * s * (v₁ : K)) + ((6 : K) * c₂ * s) + ((18 : K) * c₂ * (v₁ : K)) - ((9 : K) * c₂ * (v₃ : K)) + ((18 : K) * c₂) - ((6 : K) * s)) ≠ 0)
    (hs_nz2 : (((2 : K) * c₂ * (s * s) * (v₃ : K)) - ((3 : K) * c₂ * s * (v₃ : K)) + ((18 : K) * c₂ * (v₁ : K)) - ((27 : K) * c₂ * (v₃ : K)) + ((18 : K) * c₂) - ((8 : K) * (s * s))) ≠ 0)
    (hs_nz3 : (((2 : K) * s) - (3 : K)) ≠ 0) :
    XTCondQ (.XE (.TE 0)) 0 ((-1) * 1 + (-v₂)) ⟨4, 0, [1]⟩ ⟨4, 0, [c₂ * ((((3 : K)) / (c₂)))]⟩ ∧
    XTCondQ (.XL) (match (.XE (.TE 0) : XTMode) with | .XL => 0 | .XR => (-1) * 1 + (-v₂) | .XE _ => 0) ((v₃) * 1 + (-v₁ - 1))
      (xtAddJ (.XE (.TE 0)) ⟨4, 0, [1]⟩ ⟨4, 0, [c₂ * ((((3 : K)) / (c₂)))]⟩) ⟨4, 1, [(1 : K)]⟩ ∧
    JPDivOK ⟨4, 0, [-((c₁) * ((((3 : K)) / (c₂))))]⟩ (xtAddJ (.XL) (xtAddJ (.XE (.TE 0)) ⟨4, 0, [1]⟩ ⟨4, 0, [c₂ * ((((3 : K)) / (c₂)))]⟩) ⟨4, 1, [(1 : K)]⟩) ⟨2, 0, [(((-(3 : K) * c₁)) / ((4 : K) * c₂))]⟩ ∧
    JPDivOK (jpMul ⟨4, 1, [(1 : K)]⟩ ⟨2, 0, [(((-(3 : K) * c₁)) / ((4 : K) * c₂))]⟩) ⟨4, 0, [(((3 : K)) / (c₂))]⟩ ⟨2, 1, [(((-c₁)) / ((4 : K)))]⟩ := by
  try generalize h__d4 : (((2 : K) * c₂ * (s * s) * (v₁ : K)) + ((2 : K) * c₂ * (s * s)) + ((6 : K) * c₂ * s * (v₁ : K)) + ((6 : K) * c₂ * s) + ((18 : K) * c₂ * (v₁ : K)) - ((9 : K) * c₂ * (v₃ : K)) + ((18 : K) * c₂) - ((6 : K) * s)) = d__4 at *
  try generalize h__d5 : (((2 : K) * c₂ * (s * s) * (v₃ : K)) - ((3 : K) * c₂ * s * (v₃ : K)) + ((18 : K) * c₂ * (v₁ : K)) - ((27 : K) * c₂ * (v₃ : K)) + ((18 : K) * c₂) - ((8 : K) * (s * s))) = d__5 at *
  try generalize h__d3 : (((2 : K) * (v₁ : K)) - ((3 : K) * (v₃ : K)) + (2 : K)) = d__3 at *
  try generalize h__d1 : ((v₁ : K) - ((2 : K) * (v₃ : K)) + (1 : K)) = d__1 at *
  try generalize h__d2 : (((2 : K) * (v₁ : K)) - (v₃ : K) + (2 : K)) = d__2 at *
  try generalize h__d6 : (((2 : K) * s) - (3 : K)) = d__6 at *
  refine ⟨⟨by b1_om, by b1_om, by b1_om, by b1_zto, by b1_nz_goal (by norm_num : (4 : K) ≠ 0)⟩, (by b1_om),
    ⟨by b1_om, by b1_nz_goal (by norm_num : (4 : K) ≠ 0), by b1_om, by b1_om, by b1_eq⟩,
    ⟨by b1_om, by b1_nz_goal (div_ne_zero ((by norm_num : (3 : K) ≠ 0)) (hc2)), by b1_om, by b1_om, by b1_eq⟩⟩

set_option linter.unusedVariables false in
private theorem c1b_B0_s2b_M4_cond {K : Type u} [Field K] [CharZero K]
    (v₁ v₂ v₃ : ℤ) {c₁ c₂ s : K}
    (hc1 : c₁ ≠ 0) (hc2 : c₂ ≠ 0) (hs : s ≠ 0)
    (hv2 : v₂ = -1)
    (hd : v₁ + 2 ≤ v₃)
    (hd3 : v₁ - 2 * v₃ + 1 ≠ 0)
    (ha1 : 2 * v₁ - v₃ + 2 ≠ 0)
    (ha2 : 2 * v₁ - 3 * v₃ + 2 ≠ 0)
    (hv_nz1 : ((v₁ : K) - ((2 : K) * (v₃ : K)) + (1 : K)) ≠ 0)
    (hv_nz2 : (((2 : K) * (v₁ : K)) - (v₃ : K) + (2 : K)) ≠ 0)
    (hv_nz3 : (((2 : K) * (v₁ : K)) - ((3 : K) * (v₃ : K)) + (2 : K)) ≠ 0)
    (hs_nz1 : (((2 : K) * c₂ * (s * s) * (v₁ : K)) + ((2 : K) * c₂ * (s * s)) + ((6 : K) * c₂ * s * (v₁ : K)) + ((6 : K) * c₂ * s) + ((18 : K) * c₂ * (v₁ : K)) - ((9 : K) * c₂ * (v₃ : K)) + ((18 : K) * c₂) - ((6 : K) * s)) ≠ 0)
    (hs_nz2 : (((2 : K) * c₂ * (s * s) * (v₃ : K)) - ((3 : K) * c₂ * s * (v₃ : K)) + ((18 : K) * c₂ * (v₁ : K)) - ((27 : K) * c₂ * (v₃ : K)) + ((18 : K) * c₂) - ((8 : K) * (s * s))) ≠ 0)
    (hs_nz3 : (((2 : K) * s) - (3 : K)) ≠ 0) :
    XTCondQ (.XE (.TE 0)) 0 ((-1) * 1 + (-v₂)) ⟨4, 0, [1]⟩ ⟨4, 0, [c₂ * ((((1 : K)) / (c₂)))]⟩ ∧
    XTCondQ (.XL) (match (.XE (.TE 0) : XTMode) with | .XL => 0 | .XR => (-1) * 1 + (-v₂) | .XE _ => 0) ((v₃) * 1 + (-v₁ - 1))
      (xtAddJ (.XE (.TE 0)) ⟨4, 0, [1]⟩ ⟨4, 0, [c₂ * ((((1 : K)) / (c₂)))]⟩) ⟨4, 1, [(3 : K)]⟩ ∧
    JPDivOK ⟨4, 0, [-((c₁) * ((((1 : K)) / (c₂))))]⟩ (xtAddJ (.XL) (xtAddJ (.XE (.TE 0)) ⟨4, 0, [1]⟩ ⟨4, 0, [c₂ * ((((1 : K)) / (c₂)))]⟩) ⟨4, 1, [(3 : K)]⟩) ⟨2, 0, [(((-c₁)) / ((2 : K) * c₂))]⟩ ∧
    JPDivOK (jpMul ⟨4, 1, [(3 : K)]⟩ ⟨2, 0, [(((-c₁)) / ((2 : K) * c₂))]⟩) ⟨4, 0, [(((1 : K)) / (c₂))]⟩ ⟨2, 1, [(((-(3 : K) * c₁)) / ((2 : K)))]⟩ := by
  try generalize h__d4 : (((2 : K) * c₂ * (s * s) * (v₁ : K)) + ((2 : K) * c₂ * (s * s)) + ((6 : K) * c₂ * s * (v₁ : K)) + ((6 : K) * c₂ * s) + ((18 : K) * c₂ * (v₁ : K)) - ((9 : K) * c₂ * (v₃ : K)) + ((18 : K) * c₂) - ((6 : K) * s)) = d__4 at *
  try generalize h__d5 : (((2 : K) * c₂ * (s * s) * (v₃ : K)) - ((3 : K) * c₂ * s * (v₃ : K)) + ((18 : K) * c₂ * (v₁ : K)) - ((27 : K) * c₂ * (v₃ : K)) + ((18 : K) * c₂) - ((8 : K) * (s * s))) = d__5 at *
  try generalize h__d3 : (((2 : K) * (v₁ : K)) - ((3 : K) * (v₃ : K)) + (2 : K)) = d__3 at *
  try generalize h__d1 : ((v₁ : K) - ((2 : K) * (v₃ : K)) + (1 : K)) = d__1 at *
  try generalize h__d2 : (((2 : K) * (v₁ : K)) - (v₃ : K) + (2 : K)) = d__2 at *
  try generalize h__d6 : (((2 : K) * s) - (3 : K)) = d__6 at *
  refine ⟨⟨by b1_om, by b1_om, by b1_om, by b1_zto, by b1_nz_goal (by norm_num : (2 : K) ≠ 0)⟩, (by b1_om),
    ⟨by b1_om, by b1_nz_goal (by norm_num : (2 : K) ≠ 0), by b1_om, by b1_om, by b1_eq⟩,
    ⟨by b1_om, by b1_nz_goal (div_ne_zero ((by norm_num : (1 : K) ≠ 0)) (hc2)), by b1_om, by b1_om, by b1_eq⟩⟩

set_option linter.unusedVariables false in
private theorem c1b_B0_s2b_M5_cond {K : Type u} [Field K] [CharZero K]
    (v₁ v₂ v₃ : ℤ) {c₁ c₂ s : K}
    (hc1 : c₁ ≠ 0) (hc2 : c₂ ≠ 0) (hs : s ≠ 0)
    (hv2 : v₂ = -1)
    (hd : v₁ + 2 ≤ v₃)
    (hd3 : v₁ - 2 * v₃ + 1 ≠ 0)
    (ha1 : 2 * v₁ - v₃ + 2 ≠ 0)
    (ha2 : 2 * v₁ - 3 * v₃ + 2 ≠ 0)
    (hv_nz1 : ((v₁ : K) - ((2 : K) * (v₃ : K)) + (1 : K)) ≠ 0)
    (hv_nz2 : (((2 : K) * (v₁ : K)) - (v₃ : K) + (2 : K)) ≠ 0)
    (hv_nz3 : (((2 : K) * (v₁ : K)) - ((3 : K) * (v₃ : K)) + (2 : K)) ≠ 0)
    (hs_nz1 : (((2 : K) * c₂ * (s * s) * (v₁ : K)) + ((2 : K) * c₂ * (s * s)) + ((6 : K) * c₂ * s * (v₁ : K)) + ((6 : K) * c₂ * s) + ((18 : K) * c₂ * (v₁ : K)) - ((9 : K) * c₂ * (v₃ : K)) + ((18 : K) * c₂) - ((6 : K) * s)) ≠ 0)
    (hs_nz2 : (((2 : K) * c₂ * (s * s) * (v₃ : K)) - ((3 : K) * c₂ * s * (v₃ : K)) + ((18 : K) * c₂ * (v₁ : K)) - ((27 : K) * c₂ * (v₃ : K)) + ((18 : K) * c₂) - ((8 : K) * (s * s))) ≠ 0)
    (hs_nz3 : (((2 : K) * s) - (3 : K)) ≠ 0) :
    XTCondQ (.XE (.TE 0)) 0 ((-1) * 1 + (-v₂)) ⟨4, 0, [1]⟩ ⟨4, 0, [c₂ * ((((2 : K)) / (c₂)))]⟩ ∧
    XTCondQ (.XL) (match (.XE (.TE 0) : XTMode) with | .XL => 0 | .XR => (-1) * 1 + (-v₂) | .XE _ => 0) ((v₃) * 1 + (-v₁ - 1))
      (xtAddJ (.XE (.TE 0)) ⟨4, 0, [1]⟩ ⟨4, 0, [c₂ * ((((2 : K)) / (c₂)))]⟩) ⟨4, 1, [(3 : K)]⟩ ∧
    JPDivOK ⟨4, 0, [-((c₁) * ((((2 : K)) / (c₂))))]⟩ (xtAddJ (.XL) (xtAddJ (.XE (.TE 0)) ⟨4, 0, [1]⟩ ⟨4, 0, [c₂ * ((((2 : K)) / (c₂)))]⟩) ⟨4, 1, [(3 : K)]⟩) ⟨2, 0, [(((-(2 : K) * c₁)) / ((3 : K) * c₂))]⟩ ∧
    JPDivOK (jpMul ⟨4, 1, [(3 : K)]⟩ ⟨2, 0, [(((-(2 : K) * c₁)) / ((3 : K) * c₂))]⟩) ⟨4, 0, [(((2 : K)) / (c₂))]⟩ ⟨2, 1, [(-c₁)]⟩ := by
  try generalize h__d4 : (((2 : K) * c₂ * (s * s) * (v₁ : K)) + ((2 : K) * c₂ * (s * s)) + ((6 : K) * c₂ * s * (v₁ : K)) + ((6 : K) * c₂ * s) + ((18 : K) * c₂ * (v₁ : K)) - ((9 : K) * c₂ * (v₃ : K)) + ((18 : K) * c₂) - ((6 : K) * s)) = d__4 at *
  try generalize h__d5 : (((2 : K) * c₂ * (s * s) * (v₃ : K)) - ((3 : K) * c₂ * s * (v₃ : K)) + ((18 : K) * c₂ * (v₁ : K)) - ((27 : K) * c₂ * (v₃ : K)) + ((18 : K) * c₂) - ((8 : K) * (s * s))) = d__5 at *
  try generalize h__d3 : (((2 : K) * (v₁ : K)) - ((3 : K) * (v₃ : K)) + (2 : K)) = d__3 at *
  try generalize h__d1 : ((v₁ : K) - ((2 : K) * (v₃ : K)) + (1 : K)) = d__1 at *
  try generalize h__d2 : (((2 : K) * (v₁ : K)) - (v₃ : K) + (2 : K)) = d__2 at *
  try generalize h__d6 : (((2 : K) * s) - (3 : K)) = d__6 at *
  refine ⟨⟨by b1_om, by b1_om, by b1_om, by b1_zto, by b1_nz_goal (by norm_num : (3 : K) ≠ 0)⟩, (by b1_om),
    ⟨by b1_om, by b1_nz_goal (by norm_num : (3 : K) ≠ 0), by b1_om, by b1_om, by b1_eq⟩,
    ⟨by b1_om, by b1_nz_goal (div_ne_zero ((by norm_num : (2 : K) ≠ 0)) (hc2)), by b1_om, by b1_om, by b1_eq⟩⟩

set_option linter.unusedVariables false in
set_option maxHeartbeats 2400000 in
private theorem c1b_B0_s2b_L0_cond {K : Type u} [Field K] [CharZero K]
    (v₁ v₂ v₃ : ℤ) {c₁ c₂ s : K}
    (hc1 : c₁ ≠ 0) (hc2 : c₂ ≠ 0) (hs : s ≠ 0)
    (hv2 : v₂ = -1)
    (hd : v₁ + 2 ≤ v₃)
    (hd3 : v₁ - 2 * v₃ + 1 ≠ 0)
    (ha1 : 2 * v₁ - v₃ + 2 ≠ 0)
    (ha2 : 2 * v₁ - 3 * v₃ + 2 ≠ 0)
    (hv_nz1 : ((v₁ : K) - ((2 : K) * (v₃ : K)) + (1 : K)) ≠ 0)
    (hv_nz2 : (((2 : K) * (v₁ : K)) - (v₃ : K) + (2 : K)) ≠ 0)
    (hv_nz3 : (((2 : K) * (v₁ : K)) - ((3 : K) * (v₃ : K)) + (2 : K)) ≠ 0)
    (hs_nz1 : (((2 : K) * c₂ * (s * s) * (v₁ : K)) + ((2 : K) * c₂ * (s * s)) + ((6 : K) * c₂ * s * (v₁ : K)) + ((6 : K) * c₂ * s) + ((18 : K) * c₂ * (v₁ : K)) - ((9 : K) * c₂ * (v₃ : K)) + ((18 : K) * c₂) - ((6 : K) * s)) ≠ 0)
    (hs_nz2 : (((2 : K) * c₂ * (s * s) * (v₃ : K)) - ((3 : K) * c₂ * s * (v₃ : K)) + ((18 : K) * c₂ * (v₁ : K)) - ((27 : K) * c₂ * (v₃ : K)) + ((18 : K) * c₂) - ((8 : K) * (s * s))) ≠ 0)
    (hs_nz3 : (((2 : K) * s) - (3 : K)) ≠ 0) :
    B1StepStgCond ⟨.XE (.TL), .XR, .XE (.TL), .XL, .XL, .XE (.TR), .XL, .XL, .XE (.TL), .XE (.TE 0), .XE (.TL), .XE (.TR), .XR, .XL, .XE (.TE 0), .XL⟩ (v₁) (-1) (v₃) (c₁) c₂
      ⟨(-v₁ - 1), 0, (-v₂), (v₁ - v₂)⟩ ⟨(-v₁ - 1), 0, (-v₂), (v₁ - v₂)⟩ ⟨(-v₁ - 1), 0, (-v₂), (v₁ - v₂)⟩
      ⟨⟨4, 1, [(1 : K)]⟩, ⟨2, 1, [(((-c₁)) / ((2 : K)))]⟩, ⟨4, 0, [(((1 : K)) / (c₂))]⟩, ⟨2, 0, [(((-c₁)) / ((2 : K) * c₂))]⟩⟩
      ⟨⟨4, 1, [(1 : K)]⟩, ⟨2, 1, [(((-c₁)) / ((3 : K)))]⟩, ⟨4, 0, [(((2 : K)) / (c₂))]⟩, ⟨2, 0, [(((-(2 : K) * c₁)) / ((3 : K) * c₂))]⟩⟩
      ⟨⟨4, 1, [s]⟩, ⟨2, 1, [(((-c₁ * s)) / ((2 : K)))]⟩, ⟨4, 0, [(((1 : K)) / (c₂))]⟩, ⟨2, 0, [(((-c₁)) / ((2 : K) * c₂))]⟩⟩
      ⟨(-2 * v₁ + v₃ - 2), (-v₁ + v₃ - 1), (-v₁ - v₂ + v₃ - 1), (-v₂ + v₃ - 1)⟩ ⟨(-v₃), (v₁ - v₃ + 1), (-2 * v₂ - 1), (v₁ - 2 * v₂ - 1)⟩ ⟨(-v₃), (v₁ - v₃ + 1), 1, (v₁ + 1)⟩
      ⟨⟨2, 1, [(((-c₁)) / ((2 : K) * c₂))]⟩,
       ⟨2, 1, [(((-(2 : K) * c₁)) / ((3 : K) * c₂))]⟩,
       ⟨2, 1, [(((-c₁ * s)) / ((2 : K) * c₂))]⟩,
       ⟨2, 2, [(1 : K)]⟩,
       ⟨2, 1, [((s) / (c₂)), (((-c₁ * s)) / (c₂))]⟩,
       ⟨2, 1, [(((-c₁)) / (c₂ * c₂))]⟩,
       ⟨2, 0, [(((-c₁)) / ((2 : K) * c₂ * c₂)), (((c₁ * c₁)) / ((2 : K) * c₂ * c₂))]⟩,
       ⟨2, 0, [(((c₁ * c₁)) / ((3 : K) * c₂ * c₂))]⟩,
       ⟨2, 3, [(((-c₁ * s)) / ((2 : K) * c₂))]⟩,
       ⟨2, 1, [(((-c₁ * c₁ * c₁ * s)) / ((6 : K) * c₂ * c₂ * c₂))]⟩,
       ⟨2, 2, [(((-c₁ * c₁ * c₁)) / ((6 : K) * c₂ * c₂))]⟩,
       ⟨2, 3, [(((c₁ * c₁ * s)) / ((3 : K) * c₂))]⟩,
       ⟨2, 2, [(((-c₁ * c₁ * s)) / ((6 : K) * c₂)), (((-c₁ * c₁ * c₁ * s)) / ((6 : K) * c₂))]⟩,
       ⟨2, 3, [(((-c₁ * c₁ * c₁ * s)) / ((6 : K) * c₂ * c₂ * c₂))]⟩,
       ⟨2, 2, [(((-c₁)) / ((2 : K)))]⟩,
       ⟨2, 1, [(((-c₁ * s)) / ((2 : K) * c₂))]⟩,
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
       ⟨2, 0, [c₂, (c₁ * c₂)]⟩,
       ⟨1, 0, [(1 : K)]⟩,
       ⟨2, 1, [(((c₁ * s)) / (c₂)), (((-(v₁ : K) * c₁ * c₁ * s - c₁ * c₁ * s)) / (c₂))]⟩,
       ⟨1, 1, [s]⟩,
       ⟨1, 2, [(((c₁ * s * s)) / ((2 : K) * c₂))]⟩,
       ⟨1, 1, [(((-c₁ * c₁)) / (c₂ * c₂))]⟩,
       ⟨2, 0, [(1 : K), (((-c₁)) / (c₂))]⟩,
       ⟨1, 0, [(((c₁ * c₁)) / ((3 : K) * c₂ * c₂))]⟩,
       ⟨2, 0, [(((-c₁ * c₁ * c₁)) / ((6 : K) * c₂ * c₂ * c₂))]⟩,
       ⟨1, 0, [(((-c₁ * c₁)) / ((6 : K) * c₂ * c₂))]⟩,
       ⟨2, 0, [(((c₁ * c₁ * c₁)) / ((6 : K) * c₂ * c₂ * c₂))]⟩,
       ⟨2, 1, [(((-c₁ * c₁ * c₁ * c₁ * s)) / ((6 : K) * c₂ * c₂ * c₂ * c₂)), ((((v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ * s - (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ * s + c₁ * c₁ * c₁ * c₁ * c₁ * c₂ * s + c₁ * c₁ * c₁ * c₁ * c₁ * s)) / ((6 : K) * c₂ * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨2, 1, [(((-c₁ * c₁ * c₁ * c₁ * s)) / ((6 : K) * c₂ * c₂ * c₂ * c₂)), ((((v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s + c₁ * c₁ * c₁ * c₁ * c₁ * s)) / ((6 : K) * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨2, 1, [(((-c₁ * c₁ * c₁ * c₁ * s)) / ((12 : K) * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 1, [(((-c₁ * c₁ * c₁ * s)) / ((3 : K) * c₂ * c₂ * c₂))]⟩,
       ⟨1, 1, [(((-c₁ * c₁ * c₁ * s)) / ((3 : K) * c₂ * c₂ * c₂))]⟩,
       ⟨2, 0, [(-(1 : K)), ((((v₃ : K) * c₁ * c₂ - c₁)) / (c₂))]⟩,
       ⟨2, 0, [(((-(1 : K))) / ((2 : K))), (((-(v₁ : K) * c₁ * c₂ + (v₃ : K) * c₁ * c₂ - c₁ * c₂ - c₁)) / ((2 : K) * c₂))]⟩,
       ⟨1, 0, [(((-(2 : K) * c₂)) / (c₁))]⟩,
       ⟨2, 0, [(-(1 : K)), (((-(v₃ : K) * c₁ * c₂ + c₁)) / (c₂))]⟩,
       ⟨2, 0, [(-(2 : K)), ((((2 : K) * (v₁ : K) * c₁ * c₂ - (2 : K) * (v₃ : K) * c₁ * c₂ + (2 : K) * c₁ * c₂ + (2 : K) * c₁)) / (c₂))]⟩,
       ⟨1, 0, [(((-c₁)) / ((2 : K) * c₂))]⟩,
       ⟨⟨2, 2, [(-(1 : K)), (((-(v₃ : K) * c₁ * c₂ + c₁)) / (c₂))]⟩, ⟨2, 2, [c₁, (((-(v₁ : K) * c₁ * c₁ * c₂ + (v₃ : K) * c₁ * c₁ * c₂ - c₁ * c₁ * c₂ - c₁ * c₁)) / (c₂))]⟩, ⟨2, 1, [(((-s)) / (c₂)), (((-(v₃ : K) * c₁ * c₂ * s + c₁ * c₂ * s + c₁ * s)) / (c₂ * c₂))]⟩, ⟨2, 1, [(((c₁ * s)) / (c₂)), (((-(v₁ : K) * c₁ * c₁ * c₂ * s + (v₃ : K) * c₁ * c₁ * c₂ * s - c₁ * c₁ * c₂ * s - c₁ * c₁ * s)) / (c₂ * c₂))]⟩⟩,
       ⟨⟨1, 0, [(-(1 : K))]⟩, ⟨1, -1, [(((-c₂)) / ((2 : K)))]⟩, ⟨1, 1, [(((-c₁)) / (c₂ * c₂))]⟩, ⟨1, 0, [(((-c₁)) / ((2 : K) * c₂))]⟩⟩,
       ⟨⟨1, 0, [(((-(1 : K))) / ((2 : K)))]⟩, ⟨1, 0, [((c₁) / ((3 : K)))]⟩, ⟨1, 0, [(((1 : K)) / (c₂))]⟩, ⟨1, 0, [(((-(2 : K) * c₁)) / ((3 : K) * c₂))]⟩⟩⟩ := by
  dsimp (config := { zeta := true, beta := true, iota := true, proj := true }) only [B1StepStgCond]
  try generalize h__d4 : (((2 : K) * c₂ * (s * s) * (v₁ : K)) + ((2 : K) * c₂ * (s * s)) + ((6 : K) * c₂ * s * (v₁ : K)) + ((6 : K) * c₂ * s) + ((18 : K) * c₂ * (v₁ : K)) - ((9 : K) * c₂ * (v₃ : K)) + ((18 : K) * c₂) - ((6 : K) * s)) = d__4 at *
  try generalize h__d5 : (((2 : K) * c₂ * (s * s) * (v₃ : K)) - ((3 : K) * c₂ * s * (v₃ : K)) + ((18 : K) * c₂ * (v₁ : K)) - ((27 : K) * c₂ * (v₃ : K)) + ((18 : K) * c₂) - ((8 : K) * (s * s))) = d__5 at *
  try generalize h__d3 : (((2 : K) * (v₁ : K)) - ((3 : K) * (v₃ : K)) + (2 : K)) = d__3 at *
  try generalize h__d1 : ((v₁ : K) - ((2 : K) * (v₃ : K)) + (1 : K)) = d__1 at *
  try generalize h__d2 : (((2 : K) * (v₁ : K)) - (v₃ : K) + (2 : K)) = d__2 at *
  try generalize h__d6 : (((2 : K) * s) - (3 : K)) = d__6 at *
  refine ⟨⟨by omega, by omega, by omega, by omega, by omega, by omega,
      by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
      by omega, by omega, by omega, by omega⟩,
     ⟨by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero (hs) (hc2))⟩, by b1_jp,
      (by b1_om), by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero ((by norm_num : (-1 : K) ≠ 0)) hc1) (mul_ne_zero (mul_ne_zero ((by norm_num : (2 : K) ≠ 0)) hc2) hc2))⟩, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-1 : K) ≠ 0)) hs) hc1) hc1) (mul_ne_zero ((by norm_num : (6 : K) ≠ 0)) hc2))⟩, by b1_jp,
      (by b1_om), by b1_jp⟩,
     ⟨⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-1 : K) ≠ 0)) hs) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (6 : K) ≠ 0)) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-1 : K) ≠ 0)) hs) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (6 : K) ≠ 0)) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-1 : K) ≠ 0)) hs) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (6 : K) ≠ 0)) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-1 : K) ≠ 0)) hc1) hs) (mul_ne_zero ((by norm_num : (2 : K) ≠ 0)) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-1 : K) ≠ 0)) hc1) hs) (mul_ne_zero ((by norm_num : (2 : K) ≠ 0)) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      by b1_jp,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (hc1) hc1) (mul_ne_zero (mul_ne_zero ((by norm_num : (3 : K) ≠ 0)) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩⟩,
     ⟨by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev⟩,
     ⟨by b1_jp, (by b1_om), by b1_jp, by b1_jp,
      by b1_jp, ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (by norm_num : (1 : K) ≠ 0)⟩, by b1_jp,
      by b1_jp, by b1_jp, ⟨by b1_om, by b1_om, by b1_om, by b1_zto, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-1 : K) ≠ 0)) hc1) hc1) (mul_ne_zero (mul_ne_zero ((by norm_num : (6 : K) ≠ 0)) hc2) hc2))⟩, by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (6 : K) ≠ 0)) hc2) hc2) hc2))⟩, by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-1 : K) ≠ 0)) hs) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (6 : K) ≠ 0)) hc2) hc2) hc2) hc2))⟩, by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_zto, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-1 : K) ≠ 0)) hs) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (3 : K) ≠ 0)) hc2) hc2) hc2))⟩, by b1_jp,
      (by b1_om), by b1_jp⟩,
     ⟨⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hs) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (6 : K) ≠ 0)) hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hs) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (6 : K) ≠ 0)) hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hs) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (6 : K) ≠ 0)) hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (by norm_num : (-1 : K) ≠ 0), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero ((by norm_num : (-1 : K) ≠ 0)) ((by norm_num : (2 : K) ≠ 0))), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero ((by norm_num : (-2 : K) ≠ 0)) hc2) (hc1)), by b1_om, by b1_om, by b1_eq⟩,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp⟩⟩

set_option linter.unusedVariables false in
set_option maxHeartbeats 2400000 in
private theorem c1b_B0_s2b_L1_cond {K : Type u} [Field K] [CharZero K]
    (v₁ v₂ v₃ : ℤ) {c₁ c₂ s : K}
    (hc1 : c₁ ≠ 0) (hc2 : c₂ ≠ 0) (hs : s ≠ 0)
    (hv2 : v₂ = -1)
    (hd : v₁ + 2 ≤ v₃)
    (hd3 : v₁ - 2 * v₃ + 1 ≠ 0)
    (ha1 : 2 * v₁ - v₃ + 2 ≠ 0)
    (ha2 : 2 * v₁ - 3 * v₃ + 2 ≠ 0)
    (hv_nz1 : ((v₁ : K) - ((2 : K) * (v₃ : K)) + (1 : K)) ≠ 0)
    (hv_nz2 : (((2 : K) * (v₁ : K)) - (v₃ : K) + (2 : K)) ≠ 0)
    (hv_nz3 : (((2 : K) * (v₁ : K)) - ((3 : K) * (v₃ : K)) + (2 : K)) ≠ 0)
    (hs_nz1 : (((2 : K) * c₂ * (s * s) * (v₁ : K)) + ((2 : K) * c₂ * (s * s)) + ((6 : K) * c₂ * s * (v₁ : K)) + ((6 : K) * c₂ * s) + ((18 : K) * c₂ * (v₁ : K)) - ((9 : K) * c₂ * (v₃ : K)) + ((18 : K) * c₂) - ((6 : K) * s)) ≠ 0)
    (hs_nz2 : (((2 : K) * c₂ * (s * s) * (v₃ : K)) - ((3 : K) * c₂ * s * (v₃ : K)) + ((18 : K) * c₂ * (v₁ : K)) - ((27 : K) * c₂ * (v₃ : K)) + ((18 : K) * c₂) - ((8 : K) * (s * s))) ≠ 0)
    (hs_nz3 : (((2 : K) * s) - (3 : K)) ≠ 0) :
    B1StepStgCond ⟨.XE (.TL), .XR, .XE (.TL), .XL, .XL, .XE (.TR), .XL, .XL, .XL, .XL, .XE (.TL), .XE (.TR), .XR, .XL, .XE (.TE 1), .XL⟩ (v₁) (-1) (v₃) (c₁) c₂
      ⟨(-2 * v₁ + v₃ - 2), (-v₁ + v₃ - 1), (-v₁ - v₂ + v₃ - 1), (-v₂ + v₃ - 1)⟩ ⟨(-v₁ - 1), 0, (-v₂), (v₁ - v₂)⟩ ⟨(-v₁ - 1), 0, (-v₂), (v₁ - v₂)⟩
      ⟨⟨2, 2, [(-(1 : K)), (((-(v₃ : K) * c₁ * c₂ + c₁)) / (c₂))]⟩, ⟨2, 2, [c₁, (((-(v₁ : K) * c₁ * c₁ * c₂ + (v₃ : K) * c₁ * c₁ * c₂ - c₁ * c₁ * c₂ - c₁ * c₁)) / (c₂))]⟩, ⟨2, 1, [(((-s)) / (c₂)), (((-(v₃ : K) * c₁ * c₂ * s + c₁ * c₂ * s + c₁ * s)) / (c₂ * c₂))]⟩, ⟨2, 1, [(((c₁ * s)) / (c₂)), (((-(v₁ : K) * c₁ * c₁ * c₂ * s + (v₃ : K) * c₁ * c₁ * c₂ * s - c₁ * c₁ * c₂ * s - c₁ * c₁ * s)) / (c₂ * c₂))]⟩⟩
      ⟨⟨4, 1, [(1 : K)]⟩, ⟨2, 1, [(((-c₁)) / ((4 : K)))]⟩, ⟨4, 0, [(((3 : K)) / (c₂))]⟩, ⟨2, 0, [(((-(3 : K) * c₁)) / ((4 : K) * c₂))]⟩⟩
      ⟨⟨4, 1, [(3 : K)]⟩, ⟨2, 1, [(((-(3 : K) * c₁)) / ((2 : K)))]⟩, ⟨4, 0, [(((1 : K)) / (c₂))]⟩, ⟨2, 0, [(((-c₁)) / ((2 : K) * c₂))]⟩⟩
      ⟨(-3 * v₁ + 2 * v₃ - 3), (-2 * v₁ + 2 * v₃ - 2), (-2 * v₁ - v₂ + 2 * v₃ - 2), (-v₁ - v₂ + 2 * v₃ - 2)⟩ ⟨(-v₃), (v₁ - v₃ + 1), (-v₁ - 2 * v₂ + v₃ - 2), (-2 * v₂ + v₃ - 2)⟩ ⟨(-v₃), (2 * v₁ - 2 * v₃ + 2), 1, (2 * v₁ - v₃ + 2)⟩
      ⟨⟨2, 3, [(((-c₁ * s)) / (c₂)), ((((v₁ : K) * c₁ * c₁ * c₂ * s - (2 : K) * (v₃ : K) * c₁ * c₁ * c₂ * s + c₁ * c₁ * c₂ * s + (2 : K) * c₁ * c₁ * s)) / (c₂ * c₂))]⟩,
       ⟨2, 1, [(((-(3 : K) * c₁)) / ((4 : K) * c₂))]⟩,
       ⟨2, 1, [(((-(3 : K) * c₁)) / ((2 : K) * c₂))]⟩,
       ⟨2, 3, [(-(1 : K)), (((-(v₃ : K) * c₁ * c₂ + c₁)) / (c₂))]⟩,
       ⟨2, 2, [(((-(3 : K) * s)) / (c₂)), (((-(6 : K) * (v₃ : K) * c₁ * c₂ * s + (6 : K) * c₁ * c₂ * s + (9 : K) * c₁ * c₂ + (6 : K) * c₁ * s)) / ((2 : K) * c₂ * c₂))]⟩,
       ⟨2, 2, [((((3 : K) * c₁)) / ((2 : K) * c₂ * c₂)), ((((3 : K) * (v₃ : K) * c₁ * c₁ * c₂ - (3 : K) * c₁ * c₁)) / ((2 : K) * c₂ * c₂ * c₂))]⟩,
       ⟨2, 1, [(((c₁ * s)) / (c₂ * c₂)), (((-(2 : K) * (v₁ : K) * c₁ * c₁ * c₂ * s + (2 : K) * (v₃ : K) * c₁ * c₁ * c₂ * s - (2 : K) * c₁ * c₁ * c₂ * s - (3 : K) * c₁ * c₁ * c₂ - (2 : K) * c₁ * c₁ * s)) / ((2 : K) * c₂ * c₂ * c₂))]⟩,
       ⟨2, 0, [((((3 : K) * c₁ * c₁)) / ((8 : K) * c₂ * c₂))]⟩,
       ⟨2, 5, [(((-(3 : K) * c₁ * s)) / (c₂)), ((((3 : K) * (v₁ : K) * c₁ * c₁ * c₂ * s - (6 : K) * (v₃ : K) * c₁ * c₁ * c₂ * s + (3 : K) * c₁ * c₁ * c₂ * s + (6 : K) * c₁ * c₁ * s)) / (c₂ * c₂))]⟩,
       ⟨2, 2, [((((9 : K) * c₁ * c₁ * c₁ * s)) / ((8 : K) * c₂ * c₂ * c₂)), (((-(9 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₂ * s + (9 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₂ * s - (9 : K) * c₁ * c₁ * c₁ * c₁ * c₂ * s - (9 : K) * c₁ * c₁ * c₁ * c₁ * s)) / ((8 : K) * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨2, 3, [((((3 : K) * c₁ * c₁ * c₁)) / ((8 : K) * c₂ * c₂)), (((-(3 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₂ + (3 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₂ - (3 : K) * c₁ * c₁ * c₁ * c₁ * c₂ - (3 : K) * c₁ * c₁ * c₁ * c₁)) / ((8 : K) * c₂ * c₂ * c₂))]⟩,
       ⟨2, 4, [(((-(9 : K) * c₁ * c₁)) / ((8 : K) * c₂)), (((-(9 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₂ + (9 : K) * c₁ * c₁ * c₁)) / ((8 : K) * c₂ * c₂))]⟩,
       ⟨2, 3, [((((3 : K) * c₁ * c₁ * s)) / ((4 : K) * c₂)), (((-(6 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₂ * s + (6 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₂ * s - (6 : K) * c₁ * c₁ * c₁ * c₂ * s + (9 : K) * c₁ * c₁ * c₁ * c₂ - (6 : K) * c₁ * c₁ * c₁ * s)) / ((8 : K) * c₂ * c₂))]⟩,
       ⟨2, 5, [(((-(9 : K) * c₁ * c₁ * c₁ * s)) / ((8 : K) * c₂ * c₂ * c₂)), ((((9 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₂ * s - (18 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₂ * s + (9 : K) * c₁ * c₁ * c₁ * c₁ * c₂ * s + (18 : K) * c₁ * c₁ * c₁ * c₁ * s)) / ((8 : K) * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨2, 3, [c₁, (((-(v₁ : K) * c₁ * c₁ * c₂ + (v₃ : K) * c₁ * c₁ * c₂ - c₁ * c₁ * c₂ - c₁ * c₁)) / (c₂))]⟩,
       ⟨2, 2, [((((3 : K) * c₁ * s)) / (c₂)), (((-(3 : K) * (v₁ : K) * c₁ * c₁ * c₂ * s + (3 : K) * (v₃ : K) * c₁ * c₁ * c₂ * s - (3 : K) * c₁ * c₁ * c₂ * s - (3 : K) * c₁ * c₁ * s)) / (c₂ * c₂))]⟩,
       ⟨2, -2, [((((2 : K) * c₂ * c₂)) / ((3 : K) * c₁)), (((-(2 : K) * (v₃ : K) * c₂ * c₂ * s + (3 : K) * c₂ * c₂ + (2 : K) * c₂ * s)) / ((3 : K) * s))]⟩,
       ⟨2, -1, [((((3 : K) * c₁)) / ((8 : K) * s)), ((((3 : K) * (v₁ : K) * c₁ * c₁ * c₂ - (3 : K) * (v₃ : K) * c₁ * c₁ * c₂ + (3 : K) * c₁ * c₁ * c₂ + (3 : K) * c₁ * c₁)) / ((8 : K) * c₂ * s))]⟩,
       ⟨2, 0, [(1 : K), (((-(2 : K) * c₁ * s - (3 : K) * c₁)) / ((2 : K) * s))]⟩,
       ⟨2, 0, [(1 : K), ((((3 : K) * c₁)) / ((2 : K) * s))]⟩,
       ⟨2, 0, [(1 : K), (((-(3 : K) * c₁)) / ((2 : K) * s))]⟩,
       ⟨2, 0, [c₁, (((-(2 : K) * (v₁ : K) * c₁ * c₁ * s - (3 : K) * (v₁ : K) * c₁ * c₁)) / ((2 : K) * s))]⟩,
       ⟨1, 0, [c₂]⟩,
       ⟨1, 0, [(1 : K)]⟩,
       ⟨1, 0, [c₁]⟩,
       ⟨1, 0, [c₂]⟩,
       ⟨2, 0, [(1 : K), ((((3 : K) * (v₃ : K) * c₁)) / ((2 : K) * s))]⟩,
       ⟨1, 0, [c₁]⟩,
       ⟨1, 0, [c₂]⟩,
       ⟨2, 0, [(1 : K), (((-(3 : K) * (v₃ : K) * c₁)) / ((2 : K) * s))]⟩,
       ⟨2, 2, [(((-(3 : K) * c₁ * s)) / (c₂)), ((((6 : K) * (v₁ : K) * c₁ * c₁ * c₂ * s + (9 : K) * (v₁ : K) * c₁ * c₁ * c₂ - (6 : K) * (v₃ : K) * c₁ * c₁ * c₂ * s + (6 : K) * c₁ * c₁ * c₂ * s + (9 : K) * c₁ * c₁ * c₂ + (6 : K) * c₁ * c₁ * s)) / ((2 : K) * c₂ * c₂))]⟩,
       ⟨1, 2, [(-(3 : K) * s)]⟩,
       ⟨1, 4, [((((9 : K) * c₁ * s * s)) / (c₂))]⟩,
       ⟨1, 2, [((((3 : K) * c₁ * c₁)) / ((2 : K) * c₂ * c₂))]⟩,
       ⟨2, 0, [(1 : K)]⟩,
       ⟨2, 0, [((((3 : K) * c₁ * c₁)) / ((8 : K) * c₂ * c₂)), (((-(9 : K) * (v₃ : K) * c₁ * c₁ * c₁)) / ((16 : K) * s * c₂ * c₂))]⟩,
       ⟨1, 1, [((((3 : K) * c₁ * c₁ * c₁ * s)) / ((8 : K) * c₂ * c₂ * c₂))]⟩,
       ⟨2, 0, [((((3 : K) * c₁ * c₁)) / ((8 : K) * c₂ * c₂))]⟩,
       ⟨1, 1, [(((-(3 : K) * c₁ * c₁ * c₁ * s)) / ((8 : K) * c₂ * c₂ * c₂))]⟩,
       ⟨1, 3, [(((-(9 : K) * c₁ * c₁ * c₁ * c₁ * s * s)) / ((8 : K) * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 3, [(((-(9 : K) * c₁ * c₁ * c₁ * c₁ * s * s)) / ((8 : K) * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 3, [(((-(9 : K) * c₁ * c₁ * c₁ * c₁ * s * s)) / ((8 : K) * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 3, [((((27 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ - (54 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ + (27 : K) * c₁ * c₁ * c₁ * c₁)) / ((16 : K) * c₂ * c₂ * c₂))]⟩,
       ⟨1, 3, [((((27 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ - (54 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ + (27 : K) * c₁ * c₁ * c₁ * c₁)) / ((16 : K) * c₂ * c₂ * c₂))]⟩,
       ⟨1, 0, [(-(1 : K))]⟩,
       ⟨1, 0, [(-(1 : K))]⟩,
       ⟨1, 0, [((((3 : K) * (v₁ : K) * c₂ - (6 : K) * (v₃ : K) * c₂ + (3 : K) * c₂)) / ((2 : K) * s * s))]⟩,
       ⟨1, 0, [(-(1 : K))]⟩,
       ⟨1, 0, [(-(1 : K))]⟩,
       ⟨1, 0, [((((2 : K) * s * s)) / ((3 : K) * c₂ * ((v₁ : K) - ((2 : K) * (v₃ : K)) + (1 : K))))]⟩,
       ⟨⟨1, 3, [(1 : K)]⟩, ⟨1, 3, [(-c₁)]⟩, ⟨1, 2, [((((3 : K) * s)) / (c₂))]⟩, ⟨1, 2, [(((-(3 : K) * c₁ * s)) / (c₂))]⟩⟩,
       ⟨⟨1, 0, [(-(1 : K))]⟩, ⟨1, -2, [(((-(4 : K) * c₂ * s * s)) / ((9 : K) * c₁ * ((v₁ : K) - ((2 : K) * (v₃ : K)) + (1 : K))))]⟩, ⟨1, 2, [((((3 : K) * c₁)) / ((2 : K) * c₂ * c₂))]⟩, ⟨1, 0, [((((2 : K) * s * s)) / ((3 : K) * c₂ * ((v₁ : K) - ((2 : K) * (v₃ : K)) + (1 : K))))]⟩⟩,
       ⟨⟨1, 0, [(-(1 : K))]⟩, ⟨1, -1, [(((-(3 : K) * c₁)) / ((8 : K) * s))]⟩, ⟨1, 1, [((((3 : K) * (v₁ : K) * c₁ - (6 : K) * (v₃ : K) * c₁ + (3 : K) * c₁)) / ((2 : K) * c₂ * s))]⟩, ⟨1, 0, [((((9 : K) * (v₁ : K) * c₁ * c₁ - (18 : K) * (v₃ : K) * c₁ * c₁ + (9 : K) * c₁ * c₁)) / ((16 : K) * c₂ * s * s))]⟩⟩⟩ := by
  dsimp (config := { zeta := true, beta := true, iota := true, proj := true }) only [B1StepStgCond]
  try generalize h__d4 : (((2 : K) * c₂ * (s * s) * (v₁ : K)) + ((2 : K) * c₂ * (s * s)) + ((6 : K) * c₂ * s * (v₁ : K)) + ((6 : K) * c₂ * s) + ((18 : K) * c₂ * (v₁ : K)) - ((9 : K) * c₂ * (v₃ : K)) + ((18 : K) * c₂) - ((6 : K) * s)) = d__4 at *
  try generalize h__d5 : (((2 : K) * c₂ * (s * s) * (v₃ : K)) - ((3 : K) * c₂ * s * (v₃ : K)) + ((18 : K) * c₂ * (v₁ : K)) - ((27 : K) * c₂ * (v₃ : K)) + ((18 : K) * c₂) - ((8 : K) * (s * s))) = d__5 at *
  try generalize h__d3 : (((2 : K) * (v₁ : K)) - ((3 : K) * (v₃ : K)) + (2 : K)) = d__3 at *
  try generalize h__d1 : ((v₁ : K) - ((2 : K) * (v₃ : K)) + (1 : K)) = d__1 at *
  try generalize h__d2 : (((2 : K) * (v₁ : K)) - (v₃ : K) + (2 : K)) = d__2 at *
  try generalize h__d6 : (((2 : K) * s) - (3 : K)) = d__6 at *
  refine ⟨⟨by omega, by omega, by omega, by omega, by omega, by omega,
      by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
      by omega, by omega, by omega, by omega⟩,
     ⟨by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero ((by norm_num : (-3 : K) ≠ 0)) hs) (hc2))⟩, by b1_jp,
      (by b1_om), by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (hc1) hs) (mul_ne_zero (hc2) hc2))⟩, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (3 : K) ≠ 0)) hs) hc1) hc1) (mul_ne_zero ((by norm_num : (4 : K) ≠ 0)) hc2))⟩, by b1_jp,
      (by b1_om), by b1_jp⟩,
     ⟨⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-9 : K) ≠ 0)) hs) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (8 : K) ≠ 0)) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-9 : K) ≠ 0)) hs) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (8 : K) ≠ 0)) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-9 : K) ≠ 0)) hs) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (8 : K) ≠ 0)) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-3 : K) ≠ 0)) hc1) hs) (hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-3 : K) ≠ 0)) hc1) hs) (hc2)), by b1_om, by b1_om, by b1_eq⟩,
      by b1_jp,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (3 : K) ≠ 0)) hc1) hc1) (mul_ne_zero (mul_ne_zero ((by norm_num : (8 : K) ≠ 0)) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩⟩,
     ⟨by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev⟩,
     ⟨by b1_jp, (by b1_om), by b1_jp, by b1_jp,
      by b1_jp, (by b1_om), by b1_jp,
      by b1_jp, by b1_jp, (by b1_om), by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-3 : K) ≠ 0)) hs) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (8 : K) ≠ 0)) hc2) hc2) hc2))⟩, by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-9 : K) ≠ 0)) hs) hs) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (8 : K) ≠ 0)) hc2) hc2) hc2) hc2))⟩, by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_zto, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (27 : K) ≠ 0)) hc1) hc1) hc1) hc1) hv_nz1) (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (16 : K) ≠ 0)) hc2) hc2) hc2))⟩, by b1_jp,
      (by b1_om), by b1_jp⟩,
     ⟨⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (9 : K) ≠ 0)) hs) hs) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (8 : K) ≠ 0)) hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (9 : K) ≠ 0)) hs) hs) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (8 : K) ≠ 0)) hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (9 : K) ≠ 0)) hs) hs) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (8 : K) ≠ 0)) hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (by norm_num : (-1 : K) ≠ 0), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (by norm_num : (-1 : K) ≠ 0), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (3 : K) ≠ 0)) hc2) hv_nz1) (mul_ne_zero (mul_ne_zero ((by norm_num : (2 : K) ≠ 0)) hs) hs)), by b1_om, by b1_om, by b1_eq⟩,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp⟩⟩

set_option linter.unusedVariables false in
set_option maxHeartbeats 2400000 in
private theorem c1b_B0_s2b_L2_cond {K : Type u} [Field K] [CharZero K]
    (v₁ v₂ v₃ : ℤ) {c₁ c₂ s : K}
    (hc1 : c₁ ≠ 0) (hc2 : c₂ ≠ 0) (hs : s ≠ 0)
    (hv2 : v₂ = -1)
    (hd : v₁ + 2 ≤ v₃)
    (hd3 : v₁ - 2 * v₃ + 1 ≠ 0)
    (ha1 : 2 * v₁ - v₃ + 2 ≠ 0)
    (ha2 : 2 * v₁ - 3 * v₃ + 2 ≠ 0)
    (hv_nz1 : ((v₁ : K) - ((2 : K) * (v₃ : K)) + (1 : K)) ≠ 0)
    (hv_nz2 : (((2 : K) * (v₁ : K)) - (v₃ : K) + (2 : K)) ≠ 0)
    (hv_nz3 : (((2 : K) * (v₁ : K)) - ((3 : K) * (v₃ : K)) + (2 : K)) ≠ 0)
    (hs_nz1 : (((2 : K) * c₂ * (s * s) * (v₁ : K)) + ((2 : K) * c₂ * (s * s)) + ((6 : K) * c₂ * s * (v₁ : K)) + ((6 : K) * c₂ * s) + ((18 : K) * c₂ * (v₁ : K)) - ((9 : K) * c₂ * (v₃ : K)) + ((18 : K) * c₂) - ((6 : K) * s)) ≠ 0)
    (hs_nz2 : (((2 : K) * c₂ * (s * s) * (v₃ : K)) - ((3 : K) * c₂ * s * (v₃ : K)) + ((18 : K) * c₂ * (v₁ : K)) - ((27 : K) * c₂ * (v₃ : K)) + ((18 : K) * c₂) - ((8 : K) * (s * s))) ≠ 0)
    (hs_nz3 : (((2 : K) * s) - (3 : K)) ≠ 0) :
    B1StepStgCond ⟨.XE (.TL), .XR, .XE (.TL), .XL, .XL, .XE (.TR), .XL, .XR, .XE (.TL), .XR, .XR, .XE (.TR), .XR, .XL, .XR, .XL⟩ (v₁) (-1) (v₃) (c₁) c₂
      ⟨(-v₃), (v₁ - v₃ + 1), (-2 * v₂ - 1), (v₁ - 2 * v₂ - 1)⟩ ⟨(-v₃), (v₁ - v₃ + 1), (-v₁ - 2 * v₂ + v₃ - 2), (-2 * v₂ + v₃ - 2)⟩ ⟨(-v₁ - 1), 0, (-v₂), (v₁ - v₂)⟩
      ⟨⟨1, 0, [(-(1 : K))]⟩, ⟨1, -1, [(((-c₂)) / ((2 : K)))]⟩, ⟨1, 1, [(((-c₁)) / (c₂ * c₂))]⟩, ⟨1, 0, [(((-c₁)) / ((2 : K) * c₂))]⟩⟩
      ⟨⟨1, 0, [(-(1 : K))]⟩, ⟨1, -2, [(((-(4 : K) * c₂ * s * s)) / ((9 : K) * c₁ * ((v₁ : K) - ((2 : K) * (v₃ : K)) + (1 : K))))]⟩, ⟨1, 2, [((((3 : K) * c₁)) / ((2 : K) * c₂ * c₂))]⟩, ⟨1, 0, [((((2 : K) * s * s)) / ((3 : K) * c₂ * ((v₁ : K) - ((2 : K) * (v₃ : K)) + (1 : K))))]⟩⟩
      ⟨⟨4, 1, [(3 : K)]⟩, ⟨2, 1, [(-c₁)]⟩, ⟨4, 0, [(((2 : K)) / (c₂))]⟩, ⟨2, 0, [(((-(2 : K) * c₁)) / ((3 : K) * c₂))]⟩⟩
      ⟨(-v₁ - 1), 0, (-2 * v₁ - 2 * v₂ + 2 * v₃ - 3), (-v₁ - 2 * v₂ + 2 * v₃ - 3)⟩ ⟨(v₁ - 2 * v₃ + 1), (v₁ - v₃ + 1), (-3 * v₂ - 2), (-3 * v₂ + v₃ - 3)⟩ ⟨(v₁ - 2 * v₃ + 1), (v₁ - v₃ + 1), (v₁ - v₃ + 2), (v₁ + 1)⟩
      ⟨⟨1, 0, [((c₁) / ((2 : K) * c₂))]⟩,
       ⟨1, 0, [(((-(2 : K) * s * s)) / ((3 : K) * c₂ * ((v₁ : K) - ((2 : K) * (v₃ : K)) + (1 : K))))]⟩,
       ⟨1, 1, [(((-(2 : K) * c₁)) / (c₂))]⟩,
       ⟨1, 0, [(1 : K)]⟩,
       ⟨1, 2, [(((-(3 : K) * c₁)) / (c₂ * c₂))]⟩,
       ⟨1, 2, [(((c₁ * c₁)) / (c₂ * c₂ * c₂))]⟩,
       ⟨1, 0, [(((-c₁)) / (c₂ * c₂))]⟩,
       ⟨1, 0, [(((-(4 : K) * c₁ * s * s)) / ((9 : K) * c₂ * c₂ * ((v₁ : K) - ((2 : K) * (v₃ : K)) + (1 : K))))]⟩,
       ⟨1, 1, [(((-(3 : K) * c₁)) / ((2 : K) * c₂))]⟩,
       ⟨1, 1, [((((2 : K) * c₁ * c₁ * s * s)) / ((3 : K) * c₂ * c₂ * c₂ * ((v₁ : K) - ((2 : K) * (v₃ : K)) + (1 : K))))]⟩,
       ⟨1, -1, [(((-(2 : K) * c₁ * s * s)) / ((9 : K) * c₂ * ((v₁ : K) - ((2 : K) * (v₃ : K)) + (1 : K))))]⟩,
       ⟨1, 1, [(((-(2 : K) * c₁ * s * s)) / ((3 : K) * c₂ * ((v₁ : K) - ((2 : K) * (v₃ : K)) + (1 : K))))]⟩,
       ⟨1, -1, [(((-(2 : K) * s * s)) / ((3 : K) * ((v₁ : K) - ((2 : K) * (v₃ : K)) + (1 : K))))]⟩,
       ⟨1, 1, [((((2 : K) * c₁ * c₁ * s * s)) / ((3 : K) * c₂ * c₂ * c₂ * ((v₁ : K) - ((2 : K) * (v₃ : K)) + (1 : K))))]⟩,
       ⟨1, -1, [((c₂) / ((2 : K)))]⟩,
       ⟨1, 1, [(((-(3 : K) * c₁)) / ((2 : K) * c₂))]⟩,
       ⟨1, -2, [(((c₂ * c₂ * c₂)) / (c₁ * c₁))]⟩,
       ⟨1, 0, [((((4 : K) * s * s)) / ((9 : K) * ((v₁ : K) - ((2 : K) * (v₃ : K)) + (1 : K))))]⟩,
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
       ⟨1, 2, [(((c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂))]⟩,
       ⟨1, 0, [(1 : K)]⟩,
       ⟨1, 0, [(((-(4 : K) * c₁ * s * s)) / ((9 : K) * c₂ * c₂ * ((v₁ : K) - ((2 : K) * (v₃ : K)) + (1 : K))))]⟩,
       ⟨1, 0, [((((4 : K) * c₁ * c₁ * s * s)) / ((9 : K) * c₂ * c₂ * c₂ * ((v₁ : K) - ((2 : K) * (v₃ : K)) + (1 : K))))]⟩,
       ⟨1, 0, [(((-c₁ * c₁)) / (c₂ * c₂))]⟩,
       ⟨1, 2, [(((-c₁ * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 2, [(((-(4 : K) * c₁ * c₁ * c₁ * c₁ * s * s)) / ((3 : K) * c₂ * c₂ * c₂ * c₂ * c₂ * ((v₁ : K) - ((2 : K) * (v₃ : K)) + (1 : K))))]⟩,
       ⟨1, 4, [(((-(3 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂ * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 3, [((((3 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / ((2 : K) * c₂ * c₂ * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 2, [((((3 : K) * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 2, [((((3 : K) * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 2, [(((-(9 : K) * (v₁ : K) * c₁ * c₁ * c₁ + (18 : K) * (v₃ : K) * c₁ * c₁ * c₁ - (9 : K) * c₁ * c₁ * c₁)) / ((4 : K) * c₂ * c₂ * s * s))]⟩,
       ⟨1, 1, [((((9 : K) * (v₁ : K) * c₁ * c₁ - (18 : K) * (v₃ : K) * c₁ * c₁ + (9 : K) * c₁ * c₁)) / ((8 : K) * c₂ * s * s))]⟩,
       ⟨1, 0, [((((9 : K) * (v₁ : K) * c₂ - (18 : K) * (v₃ : K) * c₂ + (9 : K) * c₂)) / ((4 : K) * s * s))]⟩,
       ⟨1, -2, [(((-(4 : K) * c₂ * c₂ * s * s)) / ((9 : K) * c₁ * c₁ * c₁ * ((v₁ : K) - ((2 : K) * (v₃ : K)) + (1 : K))))]⟩,
       ⟨1, -1, [((((8 : K) * c₂ * s * s)) / ((9 : K) * c₁ * c₁ * ((v₁ : K) - ((2 : K) * (v₃ : K)) + (1 : K))))]⟩,
       ⟨1, 0, [((((4 : K) * s * s)) / ((9 : K) * c₂ * ((v₁ : K) - ((2 : K) * (v₃ : K)) + (1 : K))))]⟩,
       ⟨⟨1, -2, [(((-(4 : K) * c₂ * c₂ * s * s)) / ((9 : K) * c₁ * c₁ * c₁ * ((v₁ : K) - ((2 : K) * (v₃ : K)) + (1 : K))))]⟩, ⟨1, -2, [((((4 : K) * c₂ * c₂ * s * s)) / ((9 : K) * c₁ * c₁ * ((v₁ : K) - ((2 : K) * (v₃ : K)) + (1 : K))))]⟩, ⟨1, 0, [((((4 : K) * s * s)) / ((3 : K) * c₁ * c₁ * ((v₁ : K) - ((2 : K) * (v₃ : K)) + (1 : K))))]⟩, ⟨1, 0, [(((-(4 : K) * s * s)) / ((3 : K) * c₁ * ((v₁ : K) - ((2 : K) * (v₃ : K)) + (1 : K))))]⟩⟩,
       ⟨⟨1, 2, [(((-(9 : K) * (v₁ : K) * c₁ * c₁ * c₁ + (18 : K) * (v₃ : K) * c₁ * c₁ * c₁ - (9 : K) * c₁ * c₁ * c₁)) / ((4 : K) * c₂ * c₂ * s * s))]⟩, ⟨1, 0, [(-c₁)]⟩, ⟨1, 2, [(((c₁ * c₁)) / (c₂ * c₂ * c₂))]⟩, ⟨1, 0, [((((4 : K) * s * s)) / ((9 : K) * c₂ * ((v₁ : K) - ((2 : K) * (v₃ : K)) + (1 : K))))]⟩⟩,
       ⟨⟨1, 1, [((((9 : K) * (v₁ : K) * c₁ * c₁ - (18 : K) * (v₃ : K) * c₁ * c₁ + (9 : K) * c₁ * c₁)) / ((8 : K) * c₂ * s * s))]⟩, ⟨1, 1, [(((c₁ * c₁)) / ((2 : K) * c₂))]⟩, ⟨1, 0, [(((-(9 : K) * (v₁ : K) * c₁ + (18 : K) * (v₃ : K) * c₁ - (9 : K) * c₁)) / ((4 : K) * c₂ * s * s))]⟩, ⟨1, 0, [(((-c₁)) / (c₂))]⟩⟩⟩ := by
  dsimp (config := { zeta := true, beta := true, iota := true, proj := true }) only [B1StepStgCond]
  try generalize h__d4 : (((2 : K) * c₂ * (s * s) * (v₁ : K)) + ((2 : K) * c₂ * (s * s)) + ((6 : K) * c₂ * s * (v₁ : K)) + ((6 : K) * c₂ * s) + ((18 : K) * c₂ * (v₁ : K)) - ((9 : K) * c₂ * (v₃ : K)) + ((18 : K) * c₂) - ((6 : K) * s)) = d__4 at *
  try generalize h__d5 : (((2 : K) * c₂ * (s * s) * (v₃ : K)) - ((3 : K) * c₂ * s * (v₃ : K)) + ((18 : K) * c₂ * (v₁ : K)) - ((27 : K) * c₂ * (v₃ : K)) + ((18 : K) * c₂) - ((8 : K) * (s * s))) = d__5 at *
  try generalize h__d3 : (((2 : K) * (v₁ : K)) - ((3 : K) * (v₃ : K)) + (2 : K)) = d__3 at *
  try generalize h__d1 : ((v₁ : K) - ((2 : K) * (v₃ : K)) + (1 : K)) = d__1 at *
  try generalize h__d2 : (((2 : K) * (v₁ : K)) - (v₃ : K) + (2 : K)) = d__2 at *
  try generalize h__d6 : (((2 : K) * s) - (3 : K)) = d__6 at *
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
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-2 : K) ≠ 0)) hs) hs) (mul_ne_zero ((by norm_num : (3 : K) ≠ 0)) hv_nz1))⟩, by b1_jp,
      (by b1_om), by b1_jp⟩,
     ⟨⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (2 : K) ≠ 0)) hc1) hc1) hs) hs) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (3 : K) ≠ 0)) hc2) hc2) hc2) hv_nz1)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (2 : K) ≠ 0)) hc1) hc1) hs) hs) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (3 : K) ≠ 0)) hc2) hc2) hc2) hv_nz1)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (2 : K) ≠ 0)) hc1) hc1) hs) hs) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (3 : K) ≠ 0)) hc2) hc2) hc2) hv_nz1)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero ((by norm_num : (-3 : K) ≠ 0)) hc1) (mul_ne_zero ((by norm_num : (2 : K) ≠ 0)) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero ((by norm_num : (-3 : K) ≠ 0)) hc1) (mul_ne_zero ((by norm_num : (2 : K) ≠ 0)) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      by b1_jp,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-4 : K) ≠ 0)) hc1) hs) hs) (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (9 : K) ≠ 0)) hc2) hc2) hv_nz1)), by b1_om, by b1_om, by b1_eq⟩⟩,
     ⟨by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev⟩,
     ⟨by b1_jp, (by b1_om), by b1_jp, by b1_jp,
      by b1_jp, ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (by norm_num : (1 : K) ≠ 0)⟩, by b1_jp,
      by b1_jp, by b1_jp, (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-4 : K) ≠ 0)) hs) hs) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (3 : K) ≠ 0)) hc2) hc2) hc2) hc2) hc2) hv_nz1))⟩, by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp⟩,
     ⟨⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (4 : K) ≠ 0)) hs) hs) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (3 : K) ≠ 0)) hc2) hc2) hc2) hc2) hc2) hv_nz1)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (4 : K) ≠ 0)) hs) hs) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (3 : K) ≠ 0)) hc2) hc2) hc2) hc2) hc2) hv_nz1)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (4 : K) ≠ 0)) hs) hs) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (3 : K) ≠ 0)) hc2) hc2) hc2) hc2) hc2) hv_nz1)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-9 : K) ≠ 0)) hc1) hc1) hc1) hv_nz1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (4 : K) ≠ 0)) hc2) hc2) hs) hs)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (9 : K) ≠ 0)) hc1) hc1) hv_nz1) (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (8 : K) ≠ 0)) hc2) hs) hs)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (9 : K) ≠ 0)) hc2) hv_nz1) (mul_ne_zero (mul_ne_zero ((by norm_num : (4 : K) ≠ 0)) hs) hs)), by b1_om, by b1_om, by b1_eq⟩,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp⟩⟩

set_option linter.unusedVariables false in
set_option maxHeartbeats 2400000 in
private theorem c1b_B0_s2b_L3_cond {K : Type u} [Field K] [CharZero K]
    (v₁ v₂ v₃ : ℤ) {c₁ c₂ s : K}
    (hc1 : c₁ ≠ 0) (hc2 : c₂ ≠ 0) (hs : s ≠ 0)
    (hv2 : v₂ = -1)
    (hd : v₁ + 2 ≤ v₃)
    (hd3 : v₁ - 2 * v₃ + 1 ≠ 0)
    (ha1 : 2 * v₁ - v₃ + 2 ≠ 0)
    (ha2 : 2 * v₁ - 3 * v₃ + 2 ≠ 0)
    (hv_nz1 : ((v₁ : K) - ((2 : K) * (v₃ : K)) + (1 : K)) ≠ 0)
    (hv_nz2 : (((2 : K) * (v₁ : K)) - (v₃ : K) + (2 : K)) ≠ 0)
    (hv_nz3 : (((2 : K) * (v₁ : K)) - ((3 : K) * (v₃ : K)) + (2 : K)) ≠ 0)
    (hs_nz1 : (((2 : K) * c₂ * (s * s) * (v₁ : K)) + ((2 : K) * c₂ * (s * s)) + ((6 : K) * c₂ * s * (v₁ : K)) + ((6 : K) * c₂ * s) + ((18 : K) * c₂ * (v₁ : K)) - ((9 : K) * c₂ * (v₃ : K)) + ((18 : K) * c₂) - ((6 : K) * s)) ≠ 0)
    (hs_nz2 : (((2 : K) * c₂ * (s * s) * (v₃ : K)) - ((3 : K) * c₂ * s * (v₃ : K)) + ((18 : K) * c₂ * (v₁ : K)) - ((27 : K) * c₂ * (v₃ : K)) + ((18 : K) * c₂) - ((8 : K) * (s * s))) ≠ 0)
    (hs_nz3 : (((2 : K) * s) - (3 : K)) ≠ 0) :
    B1StepStgCond ⟨.XE (.TL), .XR, .XE (.TL), .XL, .XL, .XE (.TR), .XL, .XL, .XR, .XE (.TE 0), .XL, .XE (.TR), .XE (.TR), .XE (.TE 0), .XL, .XE (.TE 0)⟩ (v₁) (-1) (v₃) (c₁) c₂
      ⟨(-v₃), (v₁ - v₃ + 1), 1, (v₁ + 1)⟩ ⟨(-v₃), (2 * v₁ - 2 * v₃ + 2), 1, (2 * v₁ - v₃ + 2)⟩ ⟨(v₁ - 2 * v₃ + 1), (v₁ - v₃ + 1), (v₁ - v₃ + 2), (v₁ + 1)⟩
      ⟨⟨1, 0, [(((-(1 : K))) / ((2 : K)))]⟩, ⟨1, 0, [((c₁) / ((3 : K)))]⟩, ⟨1, 0, [(((1 : K)) / (c₂))]⟩, ⟨1, 0, [(((-(2 : K) * c₁)) / ((3 : K) * c₂))]⟩⟩
      ⟨⟨1, 0, [(-(1 : K))]⟩, ⟨1, -1, [(((-(3 : K) * c₁)) / ((8 : K) * s))]⟩, ⟨1, 1, [((((3 : K) * (v₁ : K) * c₁ - (6 : K) * (v₃ : K) * c₁ + (3 : K) * c₁)) / ((2 : K) * c₂ * s))]⟩, ⟨1, 0, [((((9 : K) * (v₁ : K) * c₁ * c₁ - (18 : K) * (v₃ : K) * c₁ * c₁ + (9 : K) * c₁ * c₁)) / ((16 : K) * c₂ * s * s))]⟩⟩
      ⟨⟨1, 1, [((((9 : K) * (v₁ : K) * c₁ * c₁ - (18 : K) * (v₃ : K) * c₁ * c₁ + (9 : K) * c₁ * c₁)) / ((8 : K) * c₂ * s * s))]⟩, ⟨1, 1, [(((c₁ * c₁)) / ((2 : K) * c₂))]⟩, ⟨1, 0, [(((-(9 : K) * (v₁ : K) * c₁ + (18 : K) * (v₃ : K) * c₁ - (9 : K) * c₁)) / ((4 : K) * c₂ * s * s))]⟩, ⟨1, 0, [(((-c₁)) / (c₂))]⟩⟩
      ⟨(-v₁ - 1), 0, 1, (v₁ + 1)⟩ ⟨(v₁ - 2 * v₃ + 1), (v₁ - v₃ + 1), (v₁ - v₃ + 2), (v₁ + 1)⟩ ⟨(v₁ - 2 * v₃ + 1), (2 * v₁ - 2 * v₃ + 2), (v₁ - v₃ + 2), (2 * v₁ - v₃ + 2)⟩
      ⟨⟨1, 0, [((c₁) / ((3 : K) * c₂))]⟩,
       ⟨1, 0, [(((-(9 : K) * (v₁ : K) * c₁ * c₁ + (18 : K) * (v₃ : K) * c₁ * c₁ - (9 : K) * c₁ * c₁)) / ((16 : K) * c₂ * s * s))]⟩,
       ⟨1, 1, [(((-(9 : K) * (v₁ : K) * c₁ * c₁ * c₁ + (18 : K) * (v₃ : K) * c₁ * c₁ * c₁ - (9 : K) * c₁ * c₁ * c₁)) / ((8 : K) * c₂ * c₂ * s * s))]⟩,
       ⟨1, 0, [(((1 : K)) / ((2 : K)))]⟩,
       ⟨1, 1, [((((9 : K) * (v₁ : K) * c₁ * c₁ - (18 : K) * (v₃ : K) * c₁ * c₁ + (9 : K) * c₁ * c₁)) / ((8 : K) * c₂ * c₂ * s * s))]⟩,
       ⟨1, 1, [((((3 : K) * (v₁ : K) * c₁ * c₁ - (6 : K) * (v₃ : K) * c₁ * c₁ + (3 : K) * c₁ * c₁)) / ((4 : K) * s * c₂ * c₂))]⟩,
       ⟨1, 0, [((((3 : K) * (v₁ : K) * c₁ * c₁ - (6 : K) * (v₃ : K) * c₁ * c₁ + (3 : K) * c₁ * c₁)) / ((2 : K) * c₂ * c₂ * s * s))]⟩,
       ⟨1, 0, [(((-(9 : K) * (v₁ : K) * c₁ * c₁ * c₁ + (18 : K) * (v₃ : K) * c₁ * c₁ * c₁ - (9 : K) * c₁ * c₁ * c₁)) / ((16 : K) * c₂ * c₂ * s * s))]⟩,
       ⟨1, 1, [(((-(3 : K) * (v₁ : K) * c₁ * c₁ * c₁ + (6 : K) * (v₃ : K) * c₁ * c₁ * c₁ - (3 : K) * c₁ * c₁ * c₁)) / ((8 : K) * c₂ * c₂ * s * s))]⟩,
       ⟨1, 1, [((((27 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (108 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (54 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (108 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (108 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (27 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / ((64 : K) * c₂ * c₂ * c₂ * c₂ * s * s * s * s))]⟩,
       ⟨1, 0, [((((3 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ - (6 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ + (3 : K) * c₁ * c₁ * c₁ * c₁)) / ((16 : K) * c₂ * c₂ * s * s))]⟩,
       ⟨1, 1, [((((9 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ - (18 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ + (9 : K) * c₁ * c₁ * c₁ * c₁)) / ((64 : K) * c₂ * c₂ * s * s))]⟩,
       ⟨1, 0, [(((-(9 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ + (18 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ - (9 : K) * c₁ * c₁ * c₁ * c₁)) / ((32 : K) * c₂ * c₂ * s * s * s))]⟩,
       ⟨1, 1, [((((27 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (108 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (54 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (108 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (108 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (27 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / ((128 : K) * c₂ * c₂ * c₂ * c₂ * s * s * s * s))]⟩,
       ⟨1, 0, [(((-c₁)) / ((3 : K)))]⟩,
       ⟨1, 1, [(((-(3 : K) * (v₁ : K) * c₁ * c₁ * c₁ + (6 : K) * (v₃ : K) * c₁ * c₁ * c₁ - (3 : K) * c₁ * c₁ * c₁)) / ((4 : K) * c₂ * c₂ * s * s))]⟩,
       ⟨1, -1, [((((4 : K) * c₂ * c₂ * s)) / ((3 : K) * c₁ * c₁ * ((v₁ : K) - ((2 : K) * (v₃ : K)) + (1 : K))))]⟩,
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
       ⟨1, 1, [((((9 : K) * (v₁ : K) * c₁ * c₁ * c₁ - (18 : K) * (v₃ : K) * c₁ * c₁ * c₁ + (9 : K) * c₁ * c₁ * c₁)) / ((8 : K) * c₂ * c₂ * s * s))]⟩,
       ⟨1, 1, [((((9 : K) * (v₁ : K) * c₁ * c₁ - (18 : K) * (v₃ : K) * c₁ * c₁ + (9 : K) * c₁ * c₁)) / ((8 : K) * c₂ * s * s))]⟩,
       ⟨1, 2, [((((27 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (108 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (54 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (108 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (108 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (27 : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / ((32 : K) * c₂ * c₂ * c₂ * s * s * s * s))]⟩,
       ⟨1, 1, [((((3 : K) * (v₁ : K) * c₁ * c₁ * c₁ - (6 : K) * (v₃ : K) * c₁ * c₁ * c₁ + (3 : K) * c₁ * c₁ * c₁)) / ((4 : K) * s * c₂ * c₂))]⟩,
       ⟨1, 1, [((((3 : K) * (v₁ : K) * c₁ * c₁ - (6 : K) * (v₃ : K) * c₁ * c₁ + (3 : K) * c₁ * c₁)) / ((4 : K) * c₂ * s))]⟩,
       ⟨1, 0, [(((-(9 : K) * (v₁ : K) * c₁ * c₁ * c₁ + (18 : K) * (v₃ : K) * c₁ * c₁ * c₁ - (9 : K) * c₁ * c₁ * c₁)) / ((16 : K) * c₂ * c₂ * s * s))]⟩,
       ⟨1, 0, [(((-(27 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (108 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (54 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (108 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (108 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (27 : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / ((32 : K) * c₂ * c₂ * c₂ * s * s * s * s))]⟩,
       ⟨1, 0, [((((15 : K) * (v₁ : K) * c₁ * c₁ * c₁ - (30 : K) * (v₃ : K) * c₁ * c₁ * c₁ + (15 : K) * c₁ * c₁ * c₁)) / ((16 : K) * c₂ * c₂ * s * s))]⟩,
       ⟨1, 1, [((((81 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (486 : K) * (v₁ : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (243 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (972 : K) * (v₁ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (972 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (243 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (648 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (972 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (486 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (81 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / ((128 : K) * c₂ * c₂ * c₂ * c₂ * s * s * s * s * s))]⟩,
       ⟨1, 1, [(((-(243 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (1458 : K) * (v₁ : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (729 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (2916 : K) * (v₁ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (2916 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (729 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (1944 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (2916 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (1458 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (243 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / ((256 : K) * c₂ * c₂ * c₂ * c₂ * c₂ * s * s * s * s * s * s))]⟩,
       ⟨1, 2, [(((-(729 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (5832 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (2916 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (17496 : K) * (v₁ : K) * (v₁ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (17496 : K) * (v₁ : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (4374 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (23328 : K) * (v₁ : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (34992 : K) * (v₁ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (17496 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (2916 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (11664 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (23328 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (17496 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (5832 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (729 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / ((1024 : K) * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ * s * s * s * s * s * s * s))]⟩,
       ⟨1, 2, [(((-(486 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s + (729 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (3888 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s - (5832 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (1944 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s + (2916 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (11664 : K) * (v₁ : K) * (v₁ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s + (17496 : K) * (v₁ : K) * (v₁ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (11664 : K) * (v₁ : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s - (17496 : K) * (v₁ : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (2916 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s + (4374 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (15552 : K) * (v₁ : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s - (23328 : K) * (v₁ : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (23328 : K) * (v₁ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s + (34992 : K) * (v₁ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (11664 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s - (17496 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (1944 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s + (2916 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (7776 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s + (11664 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (15552 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s - (23328 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (11664 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s + (17496 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (3888 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s - (5832 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (486 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s + (729 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / ((1024 : K) * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ * s * s * s * s * s * s * s * s))]⟩,
       ⟨1, 2, [((((81 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (486 : K) * (v₁ : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (243 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (972 : K) * (v₁ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (972 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (243 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (648 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (972 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (486 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (81 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / ((256 : K) * c₂ * c₂ * c₂ * c₂ * c₂ * s * s * s * s * s))]⟩,
       ⟨1, 2, [((((162 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s - (243 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (972 : K) * (v₁ : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s + (1458 : K) * (v₁ : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (486 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s - (729 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (1944 : K) * (v₁ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s - (2916 : K) * (v₁ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (1944 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s + (2916 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (486 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s - (729 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (1296 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s + (1944 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (1944 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s - (2916 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (972 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s + (1458 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (162 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s - (243 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / ((512 : K) * c₂ * c₂ * c₂ * c₂ * c₂ * s * s * s * s * s * s))]⟩,
       ⟨1, 1, [(((-(3 : K) * (v₁ : K) * c₁ * c₁ + (6 : K) * (v₃ : K) * c₁ * c₁ - (3 : K) * c₁ * c₁)) / ((4 : K) * c₂ * s))]⟩,
       ⟨1, 1, [(((-(2 : K) * (v₁ : K) * c₁ * c₁ * s + (3 : K) * (v₁ : K) * c₁ * c₁ + (4 : K) * (v₃ : K) * c₁ * c₁ * s - (6 : K) * (v₃ : K) * c₁ * c₁ - (2 : K) * c₁ * c₁ * s + (3 : K) * c₁ * c₁)) / ((4 : K) * c₂ * s * s))]⟩,
       ⟨1, 1, [((((2 : K) * s - (3 : K))) / ((6 : K)))]⟩,
       ⟨1, -1, [(((-(4 : K) * c₂ * s)) / ((3 : K) * c₁ * c₁ * ((v₁ : K) - ((2 : K) * (v₃ : K)) + (1 : K))))]⟩,
       ⟨1, -1, [(((-(4 : K) * c₂ * s * s)) / (((v₁ : K) - ((2 : K) * (v₃ : K)) + (1 : K)) * c₁ * c₁ * (((2 : K) * s) - (3 : K))))]⟩,
       ⟨1, -1, [(((6 : K)) / ((((2 : K) * s) - (3 : K))))]⟩,
       ⟨⟨1, -1, [(((-(2 : K) * c₂ * s)) / ((3 : K) * c₁ * c₁ * ((v₁ : K) - ((2 : K) * (v₃ : K)) + (1 : K))))]⟩, ⟨1, -1, [((((4 : K) * c₂ * s * s)) / ((3 : K) * ((v₁ : K) - ((2 : K) * (v₃ : K)) + (1 : K)) * c₁ * (((2 : K) * s) - (3 : K))))]⟩, ⟨1, 0, [(((-(3 : K))) / ((2 : K) * c₂ * s))]⟩, ⟨1, 0, [((((3 : K) * c₁)) / (c₂ * (((2 : K) * s) - (3 : K))))]⟩⟩,
       ⟨⟨1, 1, [(((-(3 : K) * (v₁ : K) * c₁ * c₁ + (6 : K) * (v₃ : K) * c₁ * c₁ - (3 : K) * c₁ * c₁)) / ((4 : K) * c₂ * s))]⟩, ⟨1, -1, [(((-(6 : K) * c₂)) / ((((2 : K) * s) - (3 : K))))]⟩, ⟨1, 1, [((((3 : K) * (v₁ : K) * c₁ * c₁ - (6 : K) * (v₃ : K) * c₁ * c₁ + (3 : K) * c₁ * c₁)) / ((4 : K) * s * c₂ * c₂))]⟩, ⟨1, -1, [(((6 : K)) / ((((2 : K) * s) - (3 : K))))]⟩⟩,
       ⟨⟨1, 1, [(((-(2 : K) * (v₁ : K) * c₁ * c₁ * s + (3 : K) * (v₁ : K) * c₁ * c₁ + (4 : K) * (v₃ : K) * c₁ * c₁ * s - (6 : K) * (v₃ : K) * c₁ * c₁ - (2 : K) * c₁ * c₁ * s + (3 : K) * c₁ * c₁)) / ((4 : K) * c₂ * s * s))]⟩, ⟨1, 1, [((((6 : K) * (v₁ : K) * c₁ * c₁ * c₁ * s - (9 : K) * (v₁ : K) * c₁ * c₁ * c₁ - (12 : K) * (v₃ : K) * c₁ * c₁ * c₁ * s + (18 : K) * (v₃ : K) * c₁ * c₁ * c₁ + (6 : K) * c₁ * c₁ * c₁ * s - (9 : K) * c₁ * c₁ * c₁)) / ((32 : K) * c₂ * s * s))]⟩, ⟨1, 1, [((((2 : K) * (v₁ : K) * c₁ * c₁ * s - (3 : K) * (v₁ : K) * c₁ * c₁ - (4 : K) * (v₃ : K) * c₁ * c₁ * s + (6 : K) * (v₃ : K) * c₁ * c₁ + (2 : K) * c₁ * c₁ * s - (3 : K) * c₁ * c₁)) / ((4 : K) * c₂ * c₂ * s * s))]⟩, ⟨1, 1, [(((-(6 : K) * (v₁ : K) * c₁ * c₁ * c₁ * s + (9 : K) * (v₁ : K) * c₁ * c₁ * c₁ + (12 : K) * (v₃ : K) * c₁ * c₁ * c₁ * s - (18 : K) * (v₃ : K) * c₁ * c₁ * c₁ - (6 : K) * c₁ * c₁ * c₁ * s + (9 : K) * c₁ * c₁ * c₁)) / ((32 : K) * c₂ * c₂ * s * s))]⟩⟩⟩ := by
  dsimp (config := { zeta := true, beta := true, iota := true, proj := true }) only [B1StepStgCond]
  try generalize h__d4 : (((2 : K) * c₂ * (s * s) * (v₁ : K)) + ((2 : K) * c₂ * (s * s)) + ((6 : K) * c₂ * s * (v₁ : K)) + ((6 : K) * c₂ * s) + ((18 : K) * c₂ * (v₁ : K)) - ((9 : K) * c₂ * (v₃ : K)) + ((18 : K) * c₂) - ((6 : K) * s)) = d__4 at *
  try generalize h__d5 : (((2 : K) * c₂ * (s * s) * (v₃ : K)) - ((3 : K) * c₂ * s * (v₃ : K)) + ((18 : K) * c₂ * (v₁ : K)) - ((27 : K) * c₂ * (v₃ : K)) + ((18 : K) * c₂) - ((8 : K) * (s * s))) = d__5 at *
  try generalize h__d3 : (((2 : K) * (v₁ : K)) - ((3 : K) * (v₃ : K)) + (2 : K)) = d__3 at *
  try generalize h__d1 : ((v₁ : K) - ((2 : K) * (v₃ : K)) + (1 : K)) = d__1 at *
  try generalize h__d2 : (((2 : K) * (v₁ : K)) - (v₃ : K) + (2 : K)) = d__2 at *
  try generalize h__d6 : (((2 : K) * s) - (3 : K)) = d__6 at *
  refine ⟨⟨by omega, by omega, by omega, by omega, by omega, by omega,
      by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
      by omega, by omega, by omega, by omega⟩,
     ⟨by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (9 : K) ≠ 0)) hc1) hc1) hv_nz1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (8 : K) ≠ 0)) hc2) hc2) hs) hs))⟩, by b1_jp,
      (by b1_om), by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (3 : K) ≠ 0)) hc1) hc1) hv_nz1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (2 : K) ≠ 0)) hc2) hc2) hs) hs))⟩, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-9 : K) ≠ 0)) hc1) hc1) hc1) hc1) hv_nz1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (32 : K) ≠ 0)) hc2) hc2) hs) hs) hs))⟩, by b1_jp,
      (by b1_om), by b1_jp⟩,
     ⟨⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (27 : K) ≠ 0)) hc1) hc1) hc1) hc1) hc1) hc1) hv_nz1) hv_nz1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (128 : K) ≠ 0)) hc2) hc2) hc2) hc2) hs) hs) hs) hs)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (27 : K) ≠ 0)) hc1) hc1) hc1) hc1) hc1) hc1) hv_nz1) hv_nz1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (128 : K) ≠ 0)) hc2) hc2) hc2) hc2) hs) hs) hs) hs)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (27 : K) ≠ 0)) hc1) hc1) hc1) hc1) hc1) hc1) hv_nz1) hv_nz1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (128 : K) ≠ 0)) hc2) hc2) hc2) hc2) hs) hs) hs) hs)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-3 : K) ≠ 0)) hc1) hc1) hc1) hv_nz1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (8 : K) ≠ 0)) hc2) hc2) hs) hs)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-3 : K) ≠ 0)) hc1) hc1) hc1) hv_nz1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (8 : K) ≠ 0)) hc2) hc2) hs) hs)), by b1_om, by b1_om, by b1_eq⟩,
      by b1_jp,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-9 : K) ≠ 0)) hc1) hc1) hc1) hv_nz1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (16 : K) ≠ 0)) hc2) hc2) hs) hs)), by b1_om, by b1_om, by b1_eq⟩⟩,
     ⟨by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev⟩,
     ⟨by b1_jp, (by b1_om), by b1_jp, by b1_jp,
      by b1_jp, (by b1_om), by b1_jp,
      by b1_jp, by b1_jp, ⟨by b1_om, by b1_om, by b1_om, by b1_zto, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (15 : K) ≠ 0)) hc1) hc1) hc1) hv_nz1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (16 : K) ≠ 0)) hc2) hc2) hs) hs))⟩, by b1_jp,
      (by b1_om), by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-243 : K) ≠ 0)) hc1) hc1) hc1) hc1) hc1) hc1) hc1) hc1) hv_nz1) hv_nz1) hv_nz1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (256 : K) ≠ 0)) hc2) hc2) hc2) hc2) hc2) hs) hs) hs) hs) hs) hs))⟩, by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-729 : K) ≠ 0)) hc1) hc1) hc1) hc1) hc1) hc1) hc1) hc1) hc1) hc1) hv_nz1) hv_nz1) hv_nz1) hv_nz1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (1024 : K) ≠ 0)) hc2) hc2) hc2) hc2) hc2) hc2) hs) hs) hs) hs) hs) hs) hs))⟩, by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_zto, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-243 : K) ≠ 0)) hv_nz1) hv_nz1) hv_nz1) hv_nz1) hc1) hc1) hc1) hc1) hc1) hc1) hc1) hc1) hc1) hc1) hs_nz3) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (1024 : K) ≠ 0)) hc2) hc2) hc2) hc2) hc2) hc2) hs) hs) hs) hs) hs) hs) hs) hs))⟩, by b1_jp,
      (by b1_om), by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_zto, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (81 : K) ≠ 0)) hv_nz1) hv_nz1) hv_nz1) hc1) hc1) hc1) hc1) hc1) hc1) hc1) hc1) hs_nz3) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (512 : K) ≠ 0)) hc2) hc2) hc2) hc2) hc2) hs) hs) hs) hs) hs) hs))⟩, by b1_jp⟩,
     ⟨⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (243 : K) ≠ 0)) hc1) hc1) hc1) hc1) hc1) hc1) hc1) hc1) hv_nz1) hv_nz1) hv_nz1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (256 : K) ≠ 0)) hc2) hc2) hc2) hc2) hc2) hs) hs) hs) hs) hs) hs)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (243 : K) ≠ 0)) hc1) hc1) hc1) hc1) hc1) hc1) hc1) hc1) hv_nz1) hv_nz1) hv_nz1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (256 : K) ≠ 0)) hc2) hc2) hc2) hc2) hc2) hs) hs) hs) hs) hs) hs)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (243 : K) ≠ 0)) hc1) hc1) hc1) hc1) hc1) hc1) hc1) hc1) hv_nz1) hv_nz1) hv_nz1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (256 : K) ≠ 0)) hc2) hc2) hc2) hc2) hc2) hs) hs) hs) hs) hs) hs)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-3 : K) ≠ 0)) hc1) hc1) hv_nz1) (mul_ne_zero (mul_ne_zero ((by norm_num : (4 : K) ≠ 0)) hc2) hs)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-1 : K) ≠ 0)) hv_nz1) hc1) hc1) hs_nz3) (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (4 : K) ≠ 0)) hc2) hs) hs)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (hs_nz3) ((by norm_num : (6 : K) ≠ 0))), by b1_om, by b1_om, by b1_eq⟩,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp⟩⟩

set_option linter.unusedVariables false in
set_option maxHeartbeats 2400000 in
private theorem c1b_B0_s2b_R0_cond {K : Type u} [Field K] [CharZero K]
    (v₁ v₂ v₃ : ℤ) {c₁ c₂ s : K}
    (hc1 : c₁ ≠ 0) (hc2 : c₂ ≠ 0) (hs : s ≠ 0)
    (hv2 : v₂ = -1)
    (hd : v₁ + 2 ≤ v₃)
    (hd3 : v₁ - 2 * v₃ + 1 ≠ 0)
    (ha1 : 2 * v₁ - v₃ + 2 ≠ 0)
    (ha2 : 2 * v₁ - 3 * v₃ + 2 ≠ 0)
    (hv_nz1 : ((v₁ : K) - ((2 : K) * (v₃ : K)) + (1 : K)) ≠ 0)
    (hv_nz2 : (((2 : K) * (v₁ : K)) - (v₃ : K) + (2 : K)) ≠ 0)
    (hv_nz3 : (((2 : K) * (v₁ : K)) - ((3 : K) * (v₃ : K)) + (2 : K)) ≠ 0)
    (hs_nz1 : (((2 : K) * c₂ * (s * s) * (v₁ : K)) + ((2 : K) * c₂ * (s * s)) + ((6 : K) * c₂ * s * (v₁ : K)) + ((6 : K) * c₂ * s) + ((18 : K) * c₂ * (v₁ : K)) - ((9 : K) * c₂ * (v₃ : K)) + ((18 : K) * c₂) - ((6 : K) * s)) ≠ 0)
    (hs_nz2 : (((2 : K) * c₂ * (s * s) * (v₃ : K)) - ((3 : K) * c₂ * s * (v₃ : K)) + ((18 : K) * c₂ * (v₁ : K)) - ((27 : K) * c₂ * (v₃ : K)) + ((18 : K) * c₂) - ((8 : K) * (s * s))) ≠ 0)
    (hs_nz3 : (((2 : K) * s) - (3 : K)) ≠ 0) :
    B1StepStgCond ⟨.XE (.TL), .XR, .XE (.TL), .XL, .XL, .XE (.TR), .XL, .XL, .XE (.TL), .XE (.TE 0), .XE (.TL), .XE (.TR), .XR, .XL, .XE (.TE 0), .XL⟩ (v₁) (-1) (v₃) (c₁) c₂
      ⟨(-v₁ - 1), 0, (-v₂), (v₁ - v₂)⟩ ⟨(-v₁ - 1), 0, (-v₂), (v₁ - v₂)⟩ ⟨(-v₁ - 1), 0, (-v₂), (v₁ - v₂)⟩
      ⟨⟨4, 1, [s]⟩, ⟨2, 1, [(((-c₁ * s)) / ((2 : K)))]⟩, ⟨4, 0, [(((1 : K)) / (c₂))]⟩, ⟨2, 0, [(((-c₁)) / ((2 : K) * c₂))]⟩⟩
      ⟨⟨4, 1, [(3 : K)]⟩, ⟨2, 1, [(((-(3 : K) * c₁)) / ((2 : K)))]⟩, ⟨4, 0, [(((1 : K)) / (c₂))]⟩, ⟨2, 0, [(((-c₁)) / ((2 : K) * c₂))]⟩⟩
      ⟨⟨4, 1, [(3 : K)]⟩, ⟨2, 1, [(-c₁)]⟩, ⟨4, 0, [(((2 : K)) / (c₂))]⟩, ⟨2, 0, [(((-(2 : K) * c₁)) / ((3 : K) * c₂))]⟩⟩
      ⟨(-2 * v₁ + v₃ - 2), (-v₁ + v₃ - 1), (-v₁ - v₂ + v₃ - 1), (-v₂ + v₃ - 1)⟩ ⟨(-v₃), (v₁ - v₃ + 1), (-2 * v₂ - 1), (v₁ - 2 * v₂ - 1)⟩ ⟨(-v₃), (v₁ - v₃ + 1), 1, (v₁ + 1)⟩
      ⟨⟨2, 1, [(((-c₁ * s)) / ((2 : K) * c₂))]⟩,
       ⟨2, 1, [(((-(3 : K) * c₁)) / ((2 : K) * c₂))]⟩,
       ⟨2, 1, [(((-(2 : K) * c₁)) / (c₂))]⟩,
       ⟨2, 2, [((3 : K) * s)]⟩,
       ⟨2, 1, [(((3 : K)) / (c₂)), (((-c₁ * s)) / (c₂))]⟩,
       ⟨2, 1, [(((-(2 : K) * c₁ * s)) / ((3 : K) * c₂ * c₂))]⟩,
       ⟨2, 0, [(((-c₁)) / (c₂ * c₂)), (((c₁ * c₁ * s)) / ((3 : K) * c₂ * c₂))]⟩,
       ⟨2, 0, [(((c₁ * c₁)) / ((3 : K) * c₂ * c₂))]⟩,
       ⟨2, 3, [(((-(9 : K) * c₁ * s)) / ((2 : K) * c₂))]⟩,
       ⟨2, 1, [(((-c₁ * c₁ * c₁)) / ((2 : K) * c₂ * c₂ * c₂))]⟩,
       ⟨2, 2, [(((-c₁ * c₁ * c₁ * s)) / ((2 : K) * c₂ * c₂))]⟩,
       ⟨2, 3, [((((3 : K) * c₁ * c₁ * s)) / ((2 : K) * c₂))]⟩,
       ⟨2, 2, [(((-(9 : K) * c₁ * c₁)) / ((4 : K) * c₂)), (((-(3 : K) * c₁ * c₁ * c₁ * s)) / ((4 : K) * c₂))]⟩,
       ⟨2, 3, [(((-(3 : K) * c₁ * c₁ * c₁ * s)) / ((2 : K) * c₂ * c₂ * c₂))]⟩,
       ⟨2, 2, [(((-(3 : K) * c₁ * s)) / ((2 : K)))]⟩,
       ⟨2, 1, [(((-(3 : K) * c₁)) / ((2 : K) * c₂))]⟩,
       ⟨2, -1, [(((-(3 : K) * c₂ * c₂)) / ((2 : K) * c₁ * s)), (((-c₂ * c₂)) / ((2 : K)))]⟩,
       ⟨2, 0, [(((-c₁)) / ((3 : K)))]⟩,
       ⟨2, 0, [(1 : K), (((-c₁ * s)) / ((3 : K)))]⟩,
       ⟨2, 0, [(1 : K), (((c₁ * s)) / ((3 : K)))]⟩,
       ⟨2, 0, [(1 : K), (((-c₁ * s)) / ((3 : K)))]⟩,
       ⟨2, 0, [c₁, (((-(v₁ : K) * c₁ * c₁ * s)) / ((3 : K)))]⟩,
       ⟨1, 0, [c₂]⟩,
       ⟨1, 0, [(1 : K)]⟩,
       ⟨1, 0, [c₁]⟩,
       ⟨1, 0, [c₂]⟩,
       ⟨2, 0, [(1 : K), ((((v₃ : K) * c₁ * s)) / ((3 : K)))]⟩,
       ⟨2, 0, [c₁, (((-(v₁ : K) * c₁ * c₁ * s)) / ((3 : K)))]⟩,
       ⟨2, 0, [c₂, (((c₁ * c₂ * s)) / ((3 : K)))]⟩,
       ⟨2, 0, [(1 : K), (((-(v₃ : K) * c₁ * s)) / ((3 : K)))]⟩,
       ⟨2, 1, [((((3 : K) * c₁)) / (c₂)), (((-(v₁ : K) * c₁ * c₁ * s - c₁ * c₁ * s)) / (c₂))]⟩,
       ⟨1, 1, [(3 : K)]⟩,
       ⟨1, 2, [((((9 : K) * c₁)) / ((2 : K) * c₂))]⟩,
       ⟨1, 1, [(((-(2 : K) * c₁ * c₁ * s)) / ((3 : K) * c₂ * c₂))]⟩,
       ⟨2, 0, [(1 : K), (((-(2 : K) * c₁ * s)) / ((3 : K) * c₂))]⟩,
       ⟨2, 0, [(((c₁ * c₁)) / ((3 : K) * c₂ * c₂)), (((-(v₃ : K) * c₁ * c₁ * c₁ * s)) / ((9 : K) * c₂ * c₂))]⟩,
       ⟨2, 0, [(((-c₁ * c₁ * c₁)) / ((3 : K) * c₂ * c₂ * c₂))]⟩,
       ⟨2, 0, [(((-(2 : K) * c₁ * c₁)) / ((3 : K) * c₂ * c₂)), ((((v₁ : K) * c₁ * c₁ * c₁ * s + c₁ * c₁ * c₁ * s)) / ((3 : K) * c₂ * c₂))]⟩,
       ⟨2, 0, [(((c₁ * c₁ * c₁)) / ((3 : K) * c₂ * c₂ * c₂)), ((((2 : K) * c₁ * c₁ * c₁ * c₁ * s)) / ((9 : K) * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨2, 1, [(((-c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂ * c₂)), ((((v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ * s - (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ * s + c₁ * c₁ * c₁ * c₁ * c₁ * c₂ * s + c₁ * c₁ * c₁ * c₁ * c₁ * s)) / ((3 : K) * c₂ * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨2, 1, [(((-c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂ * c₂)), ((((v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ * s + c₁ * c₁ * c₁ * c₁ * c₁ * c₂ * s - (2 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s)) / ((3 : K) * c₂ * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨2, 1, [(((-c₁ * c₁ * c₁ * c₁)) / ((2 : K) * c₂ * c₂ * c₂ * c₂)), (((-c₁ * c₁ * c₁ * c₁ * c₁ * s)) / ((3 : K) * c₂ * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨2, 1, [(((-(5 : K) * c₁ * c₁ * c₁)) / ((2 : K) * c₂ * c₂ * c₂)), ((((10 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₂ * s - (3 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₂ * s + (10 : K) * c₁ * c₁ * c₁ * c₁ * c₂ * s + (2 : K) * c₁ * c₁ * c₁ * c₁ * s)) / ((6 : K) * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨2, 1, [(((-(5 : K) * c₁ * c₁ * c₁)) / ((2 : K) * c₂ * c₂ * c₂)), ((((10 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₂ * s - (3 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₂ * s + (10 : K) * c₁ * c₁ * c₁ * c₁ * c₂ * s + (2 : K) * c₁ * c₁ * c₁ * c₁ * s)) / ((6 : K) * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨2, 0, [(-(1 : K)), ((((v₃ : K) * c₁ * c₂ * s - (3 : K) * c₁ * s)) / ((3 : K) * c₂))]⟩,
       ⟨2, 0, [(((-(1 : K))) / ((2 : K))), (((-(v₁ : K) * c₁ * c₂ * s + (v₃ : K) * c₁ * c₂ * s - c₁ * c₂ * s - (3 : K) * c₁ * s)) / ((6 : K) * c₂))]⟩,
       ⟨2, 0, [(((-(5 : K) * c₂)) / ((2 : K) * c₁)), ((((5 : K) * (v₁ : K) * c₂ * s + (2 : K) * (v₃ : K) * c₂ * s + (5 : K) * c₂ * s - (3 : K) * s)) / ((6 : K)))]⟩,
       ⟨2, 0, [(-(1 : K)), (((-(v₃ : K) * c₁ * c₂ * s + (3 : K) * c₁ * s)) / ((3 : K) * c₂))]⟩,
       ⟨2, 0, [(-(2 : K)), ((((2 : K) * (v₁ : K) * c₁ * c₂ * s - (2 : K) * (v₃ : K) * c₁ * c₂ * s + (2 : K) * c₁ * c₂ * s + (6 : K) * c₁ * s)) / ((3 : K) * c₂))]⟩,
       ⟨2, 0, [(((-(2 : K) * c₁)) / ((5 : K) * c₂)), (((-(10 : K) * (v₁ : K) * c₁ * c₁ * c₂ * s - (4 : K) * (v₃ : K) * c₁ * c₁ * c₂ * s - (10 : K) * c₁ * c₁ * c₂ * s + (6 : K) * c₁ * c₁ * s)) / ((75 : K) * c₂ * c₂))]⟩,
       ⟨⟨2, 2, [(-(3 : K) * s), (((-(v₃ : K) * c₁ * c₂ * s * s + (3 : K) * c₁ * s * s)) / (c₂))]⟩, ⟨2, 2, [((3 : K) * c₁ * s), (((-(v₁ : K) * c₁ * c₁ * c₂ * s * s + (v₃ : K) * c₁ * c₁ * c₂ * s * s - c₁ * c₁ * c₂ * s * s - (3 : K) * c₁ * c₁ * s * s)) / (c₂))]⟩, ⟨2, 1, [(((-(3 : K))) / (c₂)), (((-(v₃ : K) * c₁ * c₂ * s + c₁ * c₂ * s + (3 : K) * c₁ * s)) / (c₂ * c₂))]⟩, ⟨2, 1, [((((3 : K) * c₁)) / (c₂)), (((-(v₁ : K) * c₁ * c₁ * c₂ * s + (v₃ : K) * c₁ * c₁ * c₂ * s - c₁ * c₁ * c₂ * s - (3 : K) * c₁ * c₁ * s)) / (c₂ * c₂))]⟩⟩,
       ⟨⟨2, 0, [(-(1 : K)), ((((v₃ : K) * c₁ * c₂ * s - (3 : K) * c₁ * s)) / ((3 : K) * c₂))]⟩, ⟨2, -1, [(((-(3 : K) * c₂)) / ((5 : K) * s)), (((-(5 : K) * (v₁ : K) * c₁ * c₂ + (3 : K) * (v₃ : K) * c₁ * c₂ - (10 : K) * c₁ * c₂ - (12 : K) * c₁)) / ((25 : K)))]⟩, ⟨2, 1, [(((-(2 : K) * c₁ * s)) / ((3 : K) * c₂ * c₂))]⟩, ⟨2, 0, [(((-(2 : K) * c₁)) / ((5 : K) * c₂)), (((-(10 : K) * (v₁ : K) * c₁ * c₁ * c₂ * s - (4 : K) * (v₃ : K) * c₁ * c₁ * c₂ * s - (10 : K) * c₁ * c₁ * c₂ * s + (6 : K) * c₁ * c₁ * s)) / ((75 : K) * c₂ * c₂))]⟩⟩,
       ⟨⟨2, 0, [(((-(1 : K))) / ((2 : K))), (((-(v₁ : K) * c₁ * c₂ * s + (v₃ : K) * c₁ * c₂ * s - c₁ * c₂ * s - (3 : K) * c₁ * s)) / ((6 : K) * c₂))]⟩, ⟨2, 0, [((c₁) / ((6 : K))), ((((v₁ : K) * c₁ * c₁ * c₂ * s - (v₃ : K) * c₁ * c₁ * c₂ * s + c₁ * c₁ * c₂ * s + (3 : K) * c₁ * c₁ * s)) / ((18 : K) * c₂))]⟩, ⟨2, 0, [(((5 : K)) / ((2 : K) * c₂)), (((-(5 : K) * (v₁ : K) * c₁ * c₂ * s - (2 : K) * (v₃ : K) * c₁ * c₂ * s - (10 : K) * c₁ * c₂ * s + (3 : K) * c₁ * s)) / ((6 : K) * c₂ * c₂))]⟩, ⟨2, 0, [(((-(5 : K) * c₁)) / ((6 : K) * c₂)), ((((5 : K) * (v₁ : K) * c₁ * c₁ * c₂ * s + (2 : K) * (v₃ : K) * c₁ * c₁ * c₂ * s + (5 : K) * c₁ * c₁ * c₂ * s - (3 : K) * c₁ * c₁ * s)) / ((18 : K) * c₂ * c₂))]⟩⟩⟩ := by
  dsimp (config := { zeta := true, beta := true, iota := true, proj := true }) only [B1StepStgCond]
  try generalize h__d4 : (((2 : K) * c₂ * (s * s) * (v₁ : K)) + ((2 : K) * c₂ * (s * s)) + ((6 : K) * c₂ * s * (v₁ : K)) + ((6 : K) * c₂ * s) + ((18 : K) * c₂ * (v₁ : K)) - ((9 : K) * c₂ * (v₃ : K)) + ((18 : K) * c₂) - ((6 : K) * s)) = d__4 at *
  try generalize h__d5 : (((2 : K) * c₂ * (s * s) * (v₃ : K)) - ((3 : K) * c₂ * s * (v₃ : K)) + ((18 : K) * c₂ * (v₁ : K)) - ((27 : K) * c₂ * (v₃ : K)) + ((18 : K) * c₂) - ((8 : K) * (s * s))) = d__5 at *
  try generalize h__d3 : (((2 : K) * (v₁ : K)) - ((3 : K) * (v₃ : K)) + (2 : K)) = d__3 at *
  try generalize h__d1 : ((v₁ : K) - ((2 : K) * (v₃ : K)) + (1 : K)) = d__1 at *
  try generalize h__d2 : (((2 : K) * (v₁ : K)) - (v₃ : K) + (2 : K)) = d__2 at *
  try generalize h__d6 : (((2 : K) * s) - (3 : K)) = d__6 at *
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
     ⟨⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-3 : K) ≠ 0)) hs) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (2 : K) ≠ 0)) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-3 : K) ≠ 0)) hs) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (2 : K) ≠ 0)) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-3 : K) ≠ 0)) hs) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (2 : K) ≠ 0)) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-9 : K) ≠ 0)) hc1) hs) (mul_ne_zero ((by norm_num : (2 : K) ≠ 0)) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-9 : K) ≠ 0)) hc1) hs) (mul_ne_zero ((by norm_num : (2 : K) ≠ 0)) hc2)), by b1_om, by b1_om, by b1_eq⟩,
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
private theorem c1b_B0_s2b_R1_cond {K : Type u} [Field K] [CharZero K]
    (v₁ v₂ v₃ : ℤ) {c₁ c₂ s : K}
    (hc1 : c₁ ≠ 0) (hc2 : c₂ ≠ 0) (hs : s ≠ 0)
    (hv2 : v₂ = -1)
    (hd : v₁ + 2 ≤ v₃)
    (hd3 : v₁ - 2 * v₃ + 1 ≠ 0)
    (ha1 : 2 * v₁ - v₃ + 2 ≠ 0)
    (ha2 : 2 * v₁ - 3 * v₃ + 2 ≠ 0)
    (hv_nz1 : ((v₁ : K) - ((2 : K) * (v₃ : K)) + (1 : K)) ≠ 0)
    (hv_nz2 : (((2 : K) * (v₁ : K)) - (v₃ : K) + (2 : K)) ≠ 0)
    (hv_nz3 : (((2 : K) * (v₁ : K)) - ((3 : K) * (v₃ : K)) + (2 : K)) ≠ 0)
    (hs_nz1 : (((2 : K) * c₂ * (s * s) * (v₁ : K)) + ((2 : K) * c₂ * (s * s)) + ((6 : K) * c₂ * s * (v₁ : K)) + ((6 : K) * c₂ * s) + ((18 : K) * c₂ * (v₁ : K)) - ((9 : K) * c₂ * (v₃ : K)) + ((18 : K) * c₂) - ((6 : K) * s)) ≠ 0)
    (hs_nz2 : (((2 : K) * c₂ * (s * s) * (v₃ : K)) - ((3 : K) * c₂ * s * (v₃ : K)) + ((18 : K) * c₂ * (v₁ : K)) - ((27 : K) * c₂ * (v₃ : K)) + ((18 : K) * c₂) - ((8 : K) * (s * s))) ≠ 0)
    (hs_nz3 : (((2 : K) * s) - (3 : K)) ≠ 0) :
    B1StepStgCond ⟨.XE (.TL), .XR, .XE (.TL), .XL, .XL, .XE (.TR), .XL, .XL, .XE (.TL), .XE (.TE 0), .XE (.TL), .XE (.TR), .XE (.TR), .XE (.TE 0), .XE (.TE 0), .XE (.TE 0)⟩ (v₁) (-1) (v₃) (c₁) c₂
      ⟨(-v₁ - 1), 0, (-v₂), (v₁ - v₂)⟩ ⟨(-v₁ - 1), 0, (-v₂), (v₁ - v₂)⟩ ⟨(-v₃), (v₁ - v₃ + 1), 1, (v₁ + 1)⟩
      ⟨⟨4, 1, [(1 : K)]⟩, ⟨2, 1, [(((-c₁)) / ((3 : K)))]⟩, ⟨4, 0, [(((2 : K)) / (c₂))]⟩, ⟨2, 0, [(((-(2 : K) * c₁)) / ((3 : K) * c₂))]⟩⟩
      ⟨⟨4, 1, [(1 : K)]⟩, ⟨2, 1, [(((-c₁)) / ((4 : K)))]⟩, ⟨4, 0, [(((3 : K)) / (c₂))]⟩, ⟨2, 0, [(((-(3 : K) * c₁)) / ((4 : K) * c₂))]⟩⟩
      ⟨⟨2, 0, [(((-(1 : K))) / ((2 : K))), (((-(v₁ : K) * c₁ * c₂ * s + (v₃ : K) * c₁ * c₂ * s - c₁ * c₂ * s - (3 : K) * c₁ * s)) / ((6 : K) * c₂))]⟩, ⟨2, 0, [((c₁) / ((6 : K))), ((((v₁ : K) * c₁ * c₁ * c₂ * s - (v₃ : K) * c₁ * c₁ * c₂ * s + c₁ * c₁ * c₂ * s + (3 : K) * c₁ * c₁ * s)) / ((18 : K) * c₂))]⟩, ⟨2, 0, [(((5 : K)) / ((2 : K) * c₂)), (((-(5 : K) * (v₁ : K) * c₁ * c₂ * s - (2 : K) * (v₃ : K) * c₁ * c₂ * s - (10 : K) * c₁ * c₂ * s + (3 : K) * c₁ * s)) / ((6 : K) * c₂ * c₂))]⟩, ⟨2, 0, [(((-(5 : K) * c₁)) / ((6 : K) * c₂)), ((((5 : K) * (v₁ : K) * c₁ * c₁ * c₂ * s + (2 : K) * (v₃ : K) * c₁ * c₁ * c₂ * s + (5 : K) * c₁ * c₁ * c₂ * s - (3 : K) * c₁ * c₁ * s)) / ((18 : K) * c₂ * c₂))]⟩⟩
      ⟨(-2 * v₁ + v₂ + v₃ - 1), (-v₁ + v₃ - 1), 1, (v₁ - v₂)⟩ ⟨(-v₂ - v₃ - 1), (v₁ - v₂ - v₃), (-v₂), (v₁ - v₂)⟩ ⟨(-v₃), (v₁ - v₃ + 1), 1, (v₁ + 1)⟩
      ⟨⟨2, 1, [(((-(2 : K) * c₁)) / ((3 : K) * c₂))]⟩,
       ⟨2, 1, [(((-(3 : K) * c₁)) / ((4 : K) * c₂))]⟩,
       ⟨2, 0, [((((5 : K) * c₁)) / ((12 : K) * c₂)), (((-(7 : K) * (v₃ : K) * c₁ * c₁ * c₂ * s + (18 : K) * c₁ * c₁ * s)) / ((36 : K) * c₂ * c₂))]⟩,
       ⟨2, 2, [(1 : K)]⟩,
       ⟨2, 0, [(((-(1 : K))) / (c₂)), (((-(2 : K) * (v₁ : K) * c₁ * c₂ * s + (2 : K) * (v₃ : K) * c₁ * c₂ * s - (2 : K) * c₁ * c₂ * s + (3 : K) * c₁ * c₂ - (6 : K) * c₁ * s)) / ((6 : K) * c₂ * c₂))]⟩,
       ⟨2, 1, [(((-(5 : K) * c₁)) / ((2 : K) * c₂ * c₂)), ((((5 : K) * (v₁ : K) * c₁ * c₁ * c₂ * s + (2 : K) * (v₃ : K) * c₁ * c₁ * c₂ * s + (5 : K) * c₁ * c₁ * c₂ * s - (3 : K) * c₁ * c₁ * s)) / ((6 : K) * c₂ * c₂ * c₂))]⟩,
       ⟨2, 0, [(((-(5 : K) * c₁)) / ((3 : K) * c₂ * c₂)), ((((10 : K) * (v₁ : K) * c₁ * c₁ * c₂ * s + (4 : K) * (v₃ : K) * c₁ * c₁ * c₂ * s + (20 : K) * c₁ * c₁ * c₂ * s + (15 : K) * c₁ * c₁ * c₂ - (6 : K) * c₁ * c₁ * s)) / ((18 : K) * c₂ * c₂ * c₂))]⟩,
       ⟨2, 0, [((((5 : K) * c₁ * c₁)) / ((8 : K) * c₂ * c₂)), (((-(5 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₂ * s - (2 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₂ * s - (5 : K) * c₁ * c₁ * c₁ * c₂ * s + (3 : K) * c₁ * c₁ * c₁ * s)) / ((24 : K) * c₂ * c₂ * c₂))]⟩,
       ⟨2, 2, [((c₁) / ((3 : K) * c₂)), ((((v₁ : K) * c₁ * c₁ * c₂ * s - (v₃ : K) * c₁ * c₁ * c₂ * s + c₁ * c₁ * c₂ * s + (3 : K) * c₁ * c₁ * s)) / ((9 : K) * c₂ * c₂))]⟩,
       ⟨2, 0, [((((5 : K) * c₁ * c₁ * c₁)) / ((24 : K) * c₂ * c₂ * c₂)), (((-(7 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₂ * s + (18 : K) * c₁ * c₁ * c₁ * c₁ * s)) / ((72 : K) * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨2, 2, [(((-(5 : K) * c₁ * c₁ * c₁)) / ((24 : K) * c₂ * c₂)), ((((5 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₂ * s + (2 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₂ * s + (5 : K) * c₁ * c₁ * c₁ * c₁ * c₂ * s - (3 : K) * c₁ * c₁ * c₁ * c₁ * s)) / ((72 : K) * c₂ * c₂ * c₂))]⟩,
       ⟨2, 2, [(((-c₁ * c₁)) / ((8 : K) * c₂)), (((-(v₁ : K) * c₁ * c₁ * c₁ * c₂ * s + (v₃ : K) * c₁ * c₁ * c₁ * c₂ * s - c₁ * c₁ * c₁ * c₂ * s - (3 : K) * c₁ * c₁ * c₁ * s)) / ((24 : K) * c₂ * c₂))]⟩,
       ⟨2, 1, [(((c₁ * c₁)) / ((12 : K) * c₂)), ((((2 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₂ * s - (2 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₂ * s + (2 : K) * c₁ * c₁ * c₁ * c₂ * s + (3 : K) * c₁ * c₁ * c₁ * c₂ + (6 : K) * c₁ * c₁ * c₁ * s)) / ((72 : K) * c₂ * c₂))]⟩,
       ⟨2, 2, [((((5 : K) * c₁ * c₁ * c₁)) / ((24 : K) * c₂ * c₂ * c₂)), (((-(7 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₂ * s + (18 : K) * c₁ * c₁ * c₁ * c₁ * s)) / ((72 : K) * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨2, 2, [(((-c₁)) / ((3 : K)))]⟩,
       ⟨2, 0, [((c₁) / ((3 : K) * c₂)), ((((v₁ : K) * c₁ * c₁ * c₂ * s - (v₃ : K) * c₁ * c₁ * c₂ * s + c₁ * c₁ * c₂ * s + (3 : K) * c₁ * c₁ * s)) / ((9 : K) * c₂ * c₂))]⟩,
       ⟨2, -1, [(((-(2 : K) * c₂ * c₂)) / ((5 : K) * c₁)), (((-(10 : K) * (v₁ : K) * c₂ * c₂ * s - (4 : K) * (v₃ : K) * c₂ * c₂ * s - (10 : K) * c₂ * c₂ * s - (15 : K) * c₂ * c₂ + (6 : K) * c₂ * s)) / ((75 : K)))]⟩,
       ⟨2, 0, [(((-(3 : K) * c₁)) / ((8 : K)))]⟩,
       ⟨2, 0, [(1 : K), (((-c₁)) / ((2 : K)))]⟩,
       ⟨2, 0, [(1 : K), ((c₁) / ((2 : K)))]⟩,
       ⟨2, 0, [(1 : K), (((-(2 : K) * c₁ * s - (3 : K) * c₁)) / ((6 : K)))]⟩,
       ⟨2, 0, [c₁, (((-(v₁ : K) * c₁ * c₁)) / ((2 : K)))]⟩,
       ⟨2, 0, [c₂, (((c₁ * c₂)) / ((2 : K)))]⟩,
       ⟨1, 0, [(1 : K)]⟩,
       ⟨1, 0, [c₁]⟩,
       ⟨1, 0, [c₂]⟩,
       ⟨2, 0, [(1 : K), ((((v₃ : K) * c₁)) / ((2 : K)))]⟩,
       ⟨2, 0, [c₁, (((-(2 : K) * (v₁ : K) * c₁ * c₁ * s - (3 : K) * (v₁ : K) * c₁ * c₁)) / ((6 : K)))]⟩,
       ⟨2, 0, [c₂, ((((2 : K) * c₁ * c₂ * s + (3 : K) * c₁ * c₂)) / ((6 : K)))]⟩,
       ⟨2, 0, [(1 : K), (((-(2 : K) * (v₃ : K) * c₁ * s - (3 : K) * (v₃ : K) * c₁)) / ((6 : K)))]⟩,
       ⟨2, 0, [(((-c₁)) / (c₂)), (((-(2 : K) * (v₁ : K) * c₁ * c₁ * c₂ * s + (3 : K) * (v₁ : K) * c₁ * c₁ * c₂ + (2 : K) * (v₃ : K) * c₁ * c₁ * c₂ * s - (2 : K) * c₁ * c₁ * c₂ * s + (3 : K) * c₁ * c₁ * c₂ - (6 : K) * c₁ * c₁ * s)) / ((6 : K) * c₂ * c₂))]⟩,
       ⟨2, 0, [(-(1 : K)), (((-(v₁ : K) * c₁ * c₂ * s + (v₃ : K) * c₁ * c₂ * s - c₁ * c₂ * s - (3 : K) * c₁ * s)) / ((3 : K) * c₂))]⟩,
       ⟨2, 0, [((c₁) / ((3 : K) * c₂)), ((((2 : K) * (v₁ : K) * c₁ * c₁ * c₂ * s - (2 : K) * (v₃ : K) * c₁ * c₁ * c₂ * s + (2 : K) * c₁ * c₁ * c₂ * s + (6 : K) * c₁ * c₁ * s)) / ((9 : K) * c₂ * c₂))]⟩,
       ⟨1, 1, [(((-(5 : K) * c₁ * c₁)) / ((2 : K) * c₂ * c₂))]⟩,
       ⟨2, 0, [(1 : K), (((-(5 : K) * c₁)) / ((2 : K) * c₂))]⟩,
       ⟨2, 0, [((((5 : K) * c₁ * c₁)) / ((8 : K) * c₂ * c₂)), (((-(10 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₂ * s - (14 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₂ * s - (15 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₂ - (10 : K) * c₁ * c₁ * c₁ * c₂ * s + (6 : K) * c₁ * c₁ * c₁ * s)) / ((48 : K) * c₂ * c₂ * c₂))]⟩,
       ⟨2, 0, [(((-(25 : K) * c₁ * c₁ * c₁)) / ((24 : K) * c₂ * c₂ * c₂)), ((((25 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₂ * s + (10 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₂ * s + (25 : K) * c₁ * c₁ * c₁ * c₁ * c₂ * s - (15 : K) * c₁ * c₁ * c₁ * c₁ * s)) / ((36 : K) * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨2, 0, [(((-(25 : K) * c₁ * c₁)) / ((24 : K) * c₂ * c₂)), ((((65 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₂ * s + (60 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₂ + (10 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₂ * s + (65 : K) * c₁ * c₁ * c₁ * c₂ * s + (60 : K) * c₁ * c₁ * c₁ * c₂ - (15 : K) * c₁ * c₁ * c₁ * s)) / ((72 : K) * c₂ * c₂ * c₂))]⟩,
       ⟨2, 0, [((((25 : K) * c₁ * c₁ * c₁)) / ((24 : K) * c₂ * c₂ * c₂)), (((-(25 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₂ * s - (10 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₂ * s - (25 : K) * c₁ * c₁ * c₁ * c₁ * c₂ * s + (15 : K) * c₁ * c₁ * c₁ * c₁ * s)) / ((36 : K) * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨2, 0, [((((25 : K) * c₁ * c₁ * c₁ * c₁)) / ((24 : K) * c₂ * c₂ * c₂ * c₂)), (((-(50 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ * s - (75 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ - (90 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ * s + (75 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ - (50 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ * s - (75 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ + (210 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s - (75 : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / ((144 : K) * c₂ * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨2, 0, [((((25 : K) * c₁ * c₁ * c₁ * c₁)) / ((24 : K) * c₂ * c₂ * c₂ * c₂)), (((-(50 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ * s - (75 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ - (90 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ * s - (50 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ * s - (75 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ + (210 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s + (75 : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / ((144 : K) * c₂ * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨2, 0, [((((25 : K) * c₁ * c₁ * c₁ * c₁)) / ((36 : K) * c₂ * c₂ * c₂ * c₂)), (((-(50 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ * s - (230 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ * s + (75 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ - (50 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ * s + (570 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s)) / ((432 : K) * c₂ * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨2, 0, [((((5 : K) * c₁ * c₁ * c₁)) / ((4 : K) * c₂ * c₂ * c₂)), (((-(80 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₂ * s - (195 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₂ - (94 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₂ * s + (60 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₂ - (80 : K) * c₁ * c₁ * c₁ * c₁ * c₂ * s - (195 : K) * c₁ * c₁ * c₁ * c₁ * c₂ + (216 : K) * c₁ * c₁ * c₁ * c₁ * s - (75 : K) * c₁ * c₁ * c₁ * c₁)) / ((144 : K) * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨2, 0, [((((35 : K) * c₁ * c₁ * c₁)) / ((24 : K) * c₂ * c₂ * c₂)), (((-(70 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₂ * s - (195 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₂ - (128 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₂ * s + (60 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₂ - (70 : K) * c₁ * c₁ * c₁ * c₁ * c₂ * s - (195 : K) * c₁ * c₁ * c₁ * c₁ * c₂ + (282 : K) * c₁ * c₁ * c₁ * c₁ * s - (75 : K) * c₁ * c₁ * c₁ * c₁)) / ((144 : K) * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨2, 0, [(-(1 : K)), ((((v₃ : K) * c₁ * c₂ - (2 : K) * c₁)) / ((2 : K) * c₂))]⟩,
       ⟨2, 0, [(((-(2 : K))) / ((3 : K))), (((-(2 : K) * (v₁ : K) * c₁ * c₂ * s - (6 : K) * (v₁ : K) * c₁ * c₂ + (2 : K) * (v₃ : K) * c₁ * c₂ * s + (3 : K) * (v₃ : K) * c₁ * c₂ - (2 : K) * c₁ * c₂ * s - (6 : K) * c₁ * c₂ - (6 : K) * c₁ * s - (6 : K) * c₁)) / ((18 : K) * c₂))]⟩,
       ⟨2, 0, [(((-(7 : K) * c₂)) / ((5 : K) * c₁)), ((((90 : K) * (v₁ : K) * c₂ + (2 : K) * (v₃ : K) * c₂ * s + (45 : K) * (v₃ : K) * c₂ + (90 : K) * c₂ + (12 : K) * s - (30 : K))) / ((150 : K)))]⟩,
       ⟨2, 0, [(-(1 : K)), (((-(v₃ : K) * c₁ * c₂ + (2 : K) * c₁)) / ((2 : K) * c₂))]⟩,
       ⟨2, 0, [(((-(3 : K))) / ((2 : K))), ((((2 : K) * (v₁ : K) * c₁ * c₂ * s + (6 : K) * (v₁ : K) * c₁ * c₂ - (2 : K) * (v₃ : K) * c₁ * c₂ * s - (3 : K) * (v₃ : K) * c₁ * c₂ + (2 : K) * c₁ * c₂ * s + (6 : K) * c₁ * c₂ + (6 : K) * c₁ * s + (6 : K) * c₁)) / ((8 : K) * c₂))]⟩,
       ⟨2, 0, [(((-(5 : K) * c₁)) / ((7 : K) * c₂)), (((-(90 : K) * (v₁ : K) * c₁ * c₁ * c₂ - (2 : K) * (v₃ : K) * c₁ * c₁ * c₂ * s - (45 : K) * (v₃ : K) * c₁ * c₁ * c₂ - (90 : K) * c₁ * c₁ * c₂ - (12 : K) * c₁ * c₁ * s + (30 : K) * c₁ * c₁)) / ((294 : K) * c₂ * c₂))]⟩,
       ⟨⟨2, 2, [(-(1 : K)), (((-(v₃ : K) * c₁ * c₂ + (2 : K) * c₁)) / ((2 : K) * c₂))]⟩, ⟨1, 2, [((c₁) / ((2 : K)))]⟩, ⟨1, 0, [(((1 : K)) / (c₂))]⟩, ⟨2, 0, [(((-c₁)) / ((2 : K) * c₂)), (((-(2 : K) * (v₁ : K) * c₁ * c₁ * c₂ * s + (6 : K) * (v₁ : K) * c₁ * c₁ * c₂ + (2 : K) * (v₃ : K) * c₁ * c₁ * c₂ * s - (3 : K) * (v₃ : K) * c₁ * c₁ * c₂ - (2 : K) * c₁ * c₁ * c₂ * s + (6 : K) * c₁ * c₁ * c₂ - (6 : K) * c₁ * c₁ * s + (6 : K) * c₁ * c₁)) / ((24 : K) * c₂ * c₂))]⟩⟩,
       ⟨⟨2, 0, [(-(1 : K)), ((((v₃ : K) * c₁ * c₂ - (2 : K) * c₁)) / ((2 : K) * c₂))]⟩, ⟨2, -1, [(((-(2 : K) * c₂)) / ((7 : K))), (((-(14 : K) * (v₁ : K) * c₁ * c₂ * s - (18 : K) * (v₁ : K) * c₁ * c₂ - (6 : K) * (v₃ : K) * c₁ * c₂ * s + (12 : K) * (v₃ : K) * c₁ * c₂ - (14 : K) * c₁ * c₂ * s - (39 : K) * c₁ * c₂ + (6 : K) * c₁ * s - (36 : K) * c₁)) / ((147 : K)))]⟩, ⟨2, 1, [(((-(5 : K) * c₁)) / ((2 : K) * c₂ * c₂)), ((((5 : K) * (v₁ : K) * c₁ * c₁ * c₂ * s + (2 : K) * (v₃ : K) * c₁ * c₁ * c₂ * s + (5 : K) * c₁ * c₁ * c₂ * s - (3 : K) * c₁ * c₁ * s)) / ((6 : K) * c₂ * c₂ * c₂))]⟩, ⟨2, 0, [(((-(5 : K) * c₁)) / ((7 : K) * c₂)), (((-(90 : K) * (v₁ : K) * c₁ * c₁ * c₂ - (2 : K) * (v₃ : K) * c₁ * c₁ * c₂ * s - (45 : K) * (v₃ : K) * c₁ * c₁ * c₂ - (90 : K) * c₁ * c₁ * c₂ - (12 : K) * c₁ * c₁ * s + (30 : K) * c₁ * c₁)) / ((294 : K) * c₂ * c₂))]⟩⟩,
       ⟨⟨1, 0, [(((-(2 : K))) / ((3 : K)))]⟩, ⟨1, 0, [((c₁) / ((4 : K)))]⟩, ⟨1, 0, [(((7 : K)) / ((3 : K) * c₂))]⟩, ⟨1, 0, [(((-(7 : K) * c₁)) / ((8 : K) * c₂))]⟩⟩⟩ := by
  dsimp (config := { zeta := true, beta := true, iota := true, proj := true }) only [B1StepStgCond]
  try generalize h__d4 : (((2 : K) * c₂ * (s * s) * (v₁ : K)) + ((2 : K) * c₂ * (s * s)) + ((6 : K) * c₂ * s * (v₁ : K)) + ((6 : K) * c₂ * s) + ((18 : K) * c₂ * (v₁ : K)) - ((9 : K) * c₂ * (v₃ : K)) + ((18 : K) * c₂) - ((6 : K) * s)) = d__4 at *
  try generalize h__d5 : (((2 : K) * c₂ * (s * s) * (v₃ : K)) - ((3 : K) * c₂ * s * (v₃ : K)) + ((18 : K) * c₂ * (v₁ : K)) - ((27 : K) * c₂ * (v₃ : K)) + ((18 : K) * c₂) - ((8 : K) * (s * s))) = d__5 at *
  try generalize h__d3 : (((2 : K) * (v₁ : K)) - ((3 : K) * (v₃ : K)) + (2 : K)) = d__3 at *
  try generalize h__d1 : ((v₁ : K) - ((2 : K) * (v₃ : K)) + (1 : K)) = d__1 at *
  try generalize h__d2 : (((2 : K) * (v₁ : K)) - (v₃ : K) + (2 : K)) = d__2 at *
  try generalize h__d6 : (((2 : K) * s) - (3 : K)) = d__6 at *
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
set_option maxHeartbeats 2400000 in
private theorem c1b_B0_s2b_R2_cond {K : Type u} [Field K] [CharZero K]
    (v₁ v₂ v₃ : ℤ) {c₁ c₂ s : K}
    (hc1 : c₁ ≠ 0) (hc2 : c₂ ≠ 0) (hs : s ≠ 0)
    (hv2 : v₂ = -1)
    (hd : v₁ + 2 ≤ v₃)
    (hd3 : v₁ - 2 * v₃ + 1 ≠ 0)
    (ha1 : 2 * v₁ - v₃ + 2 ≠ 0)
    (ha2 : 2 * v₁ - 3 * v₃ + 2 ≠ 0)
    (hv_nz1 : ((v₁ : K) - ((2 : K) * (v₃ : K)) + (1 : K)) ≠ 0)
    (hv_nz2 : (((2 : K) * (v₁ : K)) - (v₃ : K) + (2 : K)) ≠ 0)
    (hv_nz3 : (((2 : K) * (v₁ : K)) - ((3 : K) * (v₃ : K)) + (2 : K)) ≠ 0)
    (hs_nz1 : (((2 : K) * c₂ * (s * s) * (v₁ : K)) + ((2 : K) * c₂ * (s * s)) + ((6 : K) * c₂ * s * (v₁ : K)) + ((6 : K) * c₂ * s) + ((18 : K) * c₂ * (v₁ : K)) - ((9 : K) * c₂ * (v₃ : K)) + ((18 : K) * c₂) - ((6 : K) * s)) ≠ 0)
    (hs_nz2 : (((2 : K) * c₂ * (s * s) * (v₃ : K)) - ((3 : K) * c₂ * s * (v₃ : K)) + ((18 : K) * c₂ * (v₁ : K)) - ((27 : K) * c₂ * (v₃ : K)) + ((18 : K) * c₂) - ((8 : K) * (s * s))) ≠ 0)
    (hs_nz3 : (((2 : K) * s) - (3 : K)) ≠ 0) :
    B1StepStgCond ⟨.XE (.TL), .XR, .XE (.TL), .XL, .XL, .XE (.TR), .XL, .XL, .XE (.TL), .XE (.TL), .XE (.TL), .XE (.TR), .XE (.TR), .XE (.TE 0), .XE (.TE 0), .XE (.TE 1)⟩ (v₁) (-1) (v₃) (c₁) c₂
      ⟨(-v₁ - 1), 0, (-v₂), (v₁ - v₂)⟩ ⟨(-v₂ - v₃ - 1), (v₁ - v₂ - v₃), (-v₂), (v₁ - v₂)⟩ ⟨(-v₃), (v₁ - v₃ + 1), (-2 * v₂ - 1), (v₁ - 2 * v₂ - 1)⟩
      ⟨⟨4, 1, [(1 : K)]⟩, ⟨2, 1, [(((-c₁)) / ((2 : K)))]⟩, ⟨4, 0, [(((1 : K)) / (c₂))]⟩, ⟨2, 0, [(((-c₁)) / ((2 : K) * c₂))]⟩⟩
      ⟨⟨2, 0, [(-(1 : K)), ((((v₃ : K) * c₁ * c₂ - (2 : K) * c₁)) / ((2 : K) * c₂))]⟩, ⟨2, -1, [(((-(2 : K) * c₂)) / ((7 : K))), (((-(14 : K) * (v₁ : K) * c₁ * c₂ * s - (18 : K) * (v₁ : K) * c₁ * c₂ - (6 : K) * (v₃ : K) * c₁ * c₂ * s + (12 : K) * (v₃ : K) * c₁ * c₂ - (14 : K) * c₁ * c₂ * s - (39 : K) * c₁ * c₂ + (6 : K) * c₁ * s - (36 : K) * c₁)) / ((147 : K)))]⟩, ⟨2, 1, [(((-(5 : K) * c₁)) / ((2 : K) * c₂ * c₂)), ((((5 : K) * (v₁ : K) * c₁ * c₁ * c₂ * s + (2 : K) * (v₃ : K) * c₁ * c₁ * c₂ * s + (5 : K) * c₁ * c₁ * c₂ * s - (3 : K) * c₁ * c₁ * s)) / ((6 : K) * c₂ * c₂ * c₂))]⟩, ⟨2, 0, [(((-(5 : K) * c₁)) / ((7 : K) * c₂)), (((-(90 : K) * (v₁ : K) * c₁ * c₁ * c₂ - (2 : K) * (v₃ : K) * c₁ * c₁ * c₂ * s - (45 : K) * (v₃ : K) * c₁ * c₁ * c₂ - (90 : K) * c₁ * c₁ * c₂ - (12 : K) * c₁ * c₁ * s + (30 : K) * c₁ * c₁)) / ((294 : K) * c₂ * c₂))]⟩⟩
      ⟨⟨2, 0, [(-(1 : K)), ((((v₃ : K) * c₁ * c₂ * s - (3 : K) * c₁ * s)) / ((3 : K) * c₂))]⟩, ⟨2, -1, [(((-(3 : K) * c₂)) / ((5 : K) * s)), (((-(5 : K) * (v₁ : K) * c₁ * c₂ + (3 : K) * (v₃ : K) * c₁ * c₂ - (10 : K) * c₁ * c₂ - (12 : K) * c₁)) / ((25 : K)))]⟩, ⟨2, 1, [(((-(2 : K) * c₁ * s)) / ((3 : K) * c₂ * c₂))]⟩, ⟨2, 0, [(((-(2 : K) * c₁)) / ((5 : K) * c₂)), (((-(10 : K) * (v₁ : K) * c₁ * c₁ * c₂ * s - (4 : K) * (v₃ : K) * c₁ * c₁ * c₂ * s - (10 : K) * c₁ * c₁ * c₂ * s + (6 : K) * c₁ * c₁ * s)) / ((75 : K) * c₂ * c₂))]⟩⟩
      ⟨(-v₁ - 1), (-v₂ - 1), 1, (v₁ - v₂)⟩ ⟨(-v₂ - v₃ - 1), (v₁ - v₂ - v₃), (-3 * v₂ - 2), (v₁ - 3 * v₂ - 2)⟩ ⟨(-v₃), (v₁ - v₃ + 1), 1, (v₁ + 1)⟩
      ⟨⟨2, 1, [(((-c₁)) / ((2 : K) * c₂))]⟩,
       ⟨2, 0, [((((5 : K) * c₁)) / ((7 : K) * c₂)), ((((45 : K) * (v₁ : K) * c₁ * c₁ * c₂ + (v₃ : K) * c₁ * c₁ * c₂ * s - (30 : K) * (v₃ : K) * c₁ * c₁ * c₂ + (45 : K) * c₁ * c₁ * c₂ + (6 : K) * c₁ * c₁ * s + (90 : K) * c₁ * c₁)) / ((147 : K) * c₂ * c₂))]⟩,
       ⟨2, 0, [((((2 : K) * c₁)) / ((5 : K) * c₂)), ((((10 : K) * (v₁ : K) * c₁ * c₁ * c₂ * s - (6 : K) * (v₃ : K) * c₁ * c₁ * c₂ * s + (10 : K) * c₁ * c₁ * c₂ * s + (24 : K) * c₁ * c₁ * s)) / ((75 : K) * c₂ * c₂))]⟩,
       ⟨2, 1, [(-(1 : K)), ((((v₃ : K) * c₁ * c₂ - (2 : K) * c₁)) / ((2 : K) * c₂))]⟩,
       ⟨2, 0, [(((-(1 : K))) / (c₂)), ((((2 : K) * (v₃ : K) * c₁ * c₂ * s * s + (9 : K) * c₁ * c₂ - (6 : K) * c₁ * s * s)) / ((6 : K) * s * c₂ * c₂))]⟩,
       ⟨2, 2, [(((c₁ * c₁)) / (c₂ * c₂ * c₂))]⟩,
       ⟨2, 1, [(((c₁ * c₁ * s)) / ((3 : K) * c₂ * c₂ * c₂)), (((-c₁ * c₁ * c₁)) / ((2 : K) * c₂ * c₂ * c₂))]⟩,
       ⟨2, 0, [((((2 : K) * c₁ * c₁)) / ((7 : K) * c₂ * c₂)), ((((14 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₂ * s + (18 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₂ + (6 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₂ * s + (9 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₂ + (14 : K) * c₁ * c₁ * c₁ * c₂ * s + (18 : K) * c₁ * c₁ * c₁ * c₂ - (6 : K) * c₁ * c₁ * c₁ * s - (6 : K) * c₁ * c₁ * c₁)) / ((147 : K) * c₂ * c₂ * c₂))]⟩,
       ⟨2, 1, [(((-c₁)) / ((2 : K) * c₂)), ((((2 : K) * (v₃ : K) * c₁ * c₁ * c₂ * s + (3 : K) * (v₃ : K) * c₁ * c₁ * c₂ - (6 : K) * c₁ * c₁ * s - (6 : K) * c₁ * c₁)) / ((12 : K) * c₂ * c₂))]⟩,
       ⟨2, 0, [(((c₁ * c₁ * c₁)) / ((7 : K) * c₂ * c₂ * c₂)), ((((14 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₂ * s + (18 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₂ - (8 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₂ * s + (9 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₂ + (14 : K) * c₁ * c₁ * c₁ * c₁ * c₂ * s + (18 : K) * c₁ * c₁ * c₁ * c₁ * c₂ + (36 : K) * c₁ * c₁ * c₁ * c₁ * s - (6 : K) * c₁ * c₁ * c₁ * c₁)) / ((294 : K) * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨2, 1, [(((c₁ * c₁ * c₁)) / ((7 : K) * c₂ * c₂)), ((((7 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₂ * s + (9 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₂ + (3 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₂ * s - (6 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₂ + (7 : K) * c₁ * c₁ * c₁ * c₁ * c₂ * s + (9 : K) * c₁ * c₁ * c₁ * c₁ * c₂ - (3 : K) * c₁ * c₁ * c₁ * c₁ * s + (18 : K) * c₁ * c₁ * c₁ * c₁)) / ((147 : K) * c₂ * c₂ * c₂))]⟩,
       ⟨2, 0, [(((-(3 : K) * c₁)) / ((7 : K) * s)), (((-(7 : K) * (v₁ : K) * c₁ * c₁ * c₂ * s - (9 : K) * (v₁ : K) * c₁ * c₁ * c₂ + (4 : K) * (v₃ : K) * c₁ * c₁ * c₂ * s + (6 : K) * (v₃ : K) * c₁ * c₁ * c₂ - (14 : K) * c₁ * c₁ * c₂ * s - (9 : K) * c₁ * c₁ * c₂ - (18 : K) * c₁ * c₁ * s - (18 : K) * c₁ * c₁)) / ((49 : K) * c₂ * s))]⟩,
       ⟨2, -1, [((c₁) / ((7 : K))), ((((14 : K) * (v₁ : K) * c₁ * c₁ * c₂ * s * s + (18 : K) * (v₁ : K) * c₁ * c₁ * c₂ * s - (8 : K) * (v₃ : K) * c₁ * c₁ * c₂ * s * s - (12 : K) * (v₃ : K) * c₁ * c₁ * c₂ * s + (14 : K) * c₁ * c₁ * c₂ * s * s + (39 : K) * c₁ * c₁ * c₂ * s + (63 : K) * c₁ * c₁ * c₂ + (36 : K) * c₁ * c₁ * s * s + (36 : K) * c₁ * c₁ * s)) / ((294 : K) * c₂ * s))]⟩,
       ⟨2, 1, [(((-c₁ * c₁ * c₁)) / ((7 : K) * c₂ * c₂ * c₂)), (((-(7 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₂ * s - (9 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₂ + (4 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₂ * s + (6 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₂ - (7 : K) * c₁ * c₁ * c₁ * c₁ * c₂ * s - (9 : K) * c₁ * c₁ * c₁ * c₁ * c₂ - (18 : K) * c₁ * c₁ * c₁ * c₁ * s - (18 : K) * c₁ * c₁ * c₁ * c₁)) / ((147 : K) * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨2, 1, [((c₁) / ((2 : K))), (((-(v₃ : K) * c₁ * c₁ * c₂ + (2 : K) * c₁ * c₁)) / ((4 : K) * c₂))]⟩,
       ⟨2, 0, [((c₁) / ((2 : K) * c₂)), (((-(v₃ : K) * c₁ * c₁ * c₂ * s + (3 : K) * c₁ * c₁ * s)) / ((6 : K) * c₂ * c₂))]⟩,
       ⟨2, -2, [(((c₂ * c₂ * c₂)) / (c₁ * c₁)), (((c₂ * c₂ * c₂ * s + (3 : K) * c₂ * c₂ * c₂)) / ((2 : K) * c₁ * s))]⟩,
       ⟨2, -1, [((((6 : K) * c₂)) / ((7 : K) * s)), ((((14 : K) * (v₁ : K) * c₁ * c₂ * s + (18 : K) * (v₁ : K) * c₁ * c₂ + (6 : K) * (v₃ : K) * c₁ * c₂ * s + (9 : K) * (v₃ : K) * c₁ * c₂ + (28 : K) * c₁ * c₂ * s + (18 : K) * c₁ * c₂ - (6 : K) * c₁ * s - (6 : K) * c₁)) / ((49 : K) * s))]⟩,
       ⟨2, 0, [(1 : K), (((-(3 : K) * c₁)) / ((2 : K) * s))]⟩,
       ⟨2, 0, [(1 : K), (((c₁ * s + (3 : K) * c₁)) / ((2 : K) * s))]⟩,
       ⟨2, 0, [(1 : K), ((((2 : K) * c₁ * s * s - (9 : K) * c₁)) / ((6 : K) * s))]⟩,
       ⟨2, 0, [c₁, (((-(3 : K) * (v₁ : K) * c₁ * c₁)) / ((2 : K) * s))]⟩,
       ⟨2, 0, [c₂, ((((3 : K) * c₁ * c₂)) / ((2 : K) * s))]⟩,
       ⟨1, 0, [(1 : K)]⟩,
       ⟨1, 0, [c₁]⟩,
       ⟨1, 0, [c₂]⟩,
       ⟨2, 0, [(1 : K), ((((v₃ : K) * c₁ * s + (3 : K) * (v₃ : K) * c₁)) / ((2 : K) * s))]⟩,
       ⟨1, 0, [c₁]⟩,
       ⟨2, 0, [c₂, (((-(2 : K) * c₁ * c₂ * s * s + (9 : K) * c₁ * c₂)) / ((6 : K) * s))]⟩,
       ⟨2, 0, [(1 : K), ((((2 : K) * (v₃ : K) * c₁ * s * s - (9 : K) * (v₃ : K) * c₁)) / ((6 : K) * s))]⟩,
       ⟨2, 0, [(((-c₁)) / (c₂)), ((((9 : K) * (v₁ : K) * c₁ * c₁ * c₂ + (2 : K) * (v₃ : K) * c₁ * c₁ * c₂ * s * s + (9 : K) * c₁ * c₁ * c₂ - (6 : K) * c₁ * c₁ * s * s)) / ((6 : K) * s * c₂ * c₂))]⟩,
       ⟨2, 0, [(-(1 : K)), ((((v₃ : K) * c₁ * c₂ * s - (3 : K) * c₁ * s)) / ((3 : K) * c₂))]⟩,
       ⟨2, 0, [((c₁) / ((2 : K) * c₂)), (((-(v₃ : K) * c₁ * c₁ * c₂ * s + (3 : K) * c₁ * c₁ * s)) / ((3 : K) * c₂ * c₂))]⟩,
       ⟨1, 2, [(((c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂))]⟩,
       ⟨2, 0, [(1 : K)]⟩,
       ⟨2, 0, [((((2 : K) * c₁ * c₁)) / ((7 : K) * c₂ * c₂)), ((((14 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₂ * s * s + (18 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₂ * s + (20 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₂ * s * s + (9 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₂ * s - (63 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₂ + (14 : K) * c₁ * c₁ * c₁ * c₂ * s * s + (18 : K) * c₁ * c₁ * c₁ * c₂ * s - (6 : K) * c₁ * c₁ * c₁ * s * s - (6 : K) * c₁ * c₁ * c₁ * s)) / ((147 : K) * s * c₂ * c₂ * c₂))]⟩,
       ⟨2, 1, [((((2 : K) * c₁ * c₁ * c₁ * c₁ * s)) / ((21 : K) * c₂ * c₂ * c₂ * c₂)), ((((14 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ * s * s + (18 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ * s + (6 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ * s * s + (9 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ * s + (18 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ * s - (6 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (6 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s)) / ((441 : K) * c₂ * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨2, 0, [((((2 : K) * c₁ * c₁)) / ((7 : K) * c₂ * c₂)), ((((14 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₂ * s + (18 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₂ + (6 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₂ * s + (9 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₂ + (14 : K) * c₁ * c₁ * c₁ * c₂ * s + (18 : K) * c₁ * c₁ * c₁ * c₂ + (43 : K) * c₁ * c₁ * c₁ * s - (6 : K) * c₁ * c₁ * c₁)) / ((147 : K) * c₂ * c₂ * c₂))]⟩,
       ⟨2, 1, [(((-(2 : K) * c₁ * c₁ * c₁ * c₁ * s)) / ((21 : K) * c₂ * c₂ * c₂ * c₂)), (((-(14 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ * s * s - (18 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ * s - (6 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ * s * s - (9 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ * s - (18 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ * s + (6 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s + (6 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s + (126 : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / ((441 : K) * c₂ * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨2, 1, [(((-(2 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s)) / ((21 : K) * c₂ * c₂ * c₂ * c₂ * c₂)), (((-(14 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ * s * s - (18 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ * s + (63 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ + (8 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ * s * s - (30 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ * s - (63 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ - (18 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ * s + (63 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ - (36 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s + (6 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s + (63 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / ((441 : K) * c₂ * c₂ * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨2, 1, [(((-(2 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s)) / ((21 : K) * c₂ * c₂ * c₂ * c₂ * c₂)), (((-(14 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ * s * s - (18 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ * s + (63 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ + (8 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ * s * s - (9 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ * s - (18 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ * s + (63 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ - (36 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s + (6 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s + (63 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / ((441 : K) * c₂ * c₂ * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨2, 1, [(((-(2 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s)) / ((21 : K) * c₂ * c₂ * c₂ * c₂ * c₂)), (((-(28 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ * s * s - (36 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ * s + (30 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ * s * s - (39 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ * s - (63 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ - (36 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ * s - (114 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s + (12 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s + (126 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / ((882 : K) * c₂ * c₂ * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨2, 0, [(((-c₁ * c₁ * c₁)) / ((7 : K) * c₂ * c₂ * c₂)), (((-(14 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₂ * s * s - (18 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₂ * s + (126 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₂ + (22 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₂ * s * s - (51 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₂ * s - (189 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₂ - (14 : K) * c₁ * c₁ * c₁ * c₁ * c₂ * s * s - (18 : K) * c₁ * c₁ * c₁ * c₁ * c₂ * s + (126 : K) * c₁ * c₁ * c₁ * c₁ * c₂ - (134 : K) * c₁ * c₁ * c₁ * c₁ * s * s + (6 : K) * c₁ * c₁ * c₁ * c₁ * s)) / ((294 : K) * s * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 1, [((((18 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₂ + (2 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₂ * s * s - (3 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₂ * s - (27 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₂ + (18 : K) * c₁ * c₁ * c₁ * c₁ * c₂ - (8 : K) * c₁ * c₁ * c₁ * c₁ * s * s)) / ((42 : K) * s * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨2, 0, [(-(1 : K)), ((((v₃ : K) * c₁ * s + (3 : K) * (v₃ : K) * c₁)) / ((2 : K) * s))]⟩,
       ⟨2, 0, [(-(1 : K)), (((-(18 : K) * (v₁ : K) * c₁ * c₂ + (2 : K) * (v₃ : K) * c₁ * c₂ * s * s + (3 : K) * (v₃ : K) * c₁ * c₂ * s + (9 : K) * (v₃ : K) * c₁ * c₂ - (18 : K) * c₁ * c₂ - (6 : K) * c₁ * s * s)) / ((12 : K) * c₂ * s))]⟩,
       ⟨1, 0, [((((18 : K) * (v₁ : K) * c₂ * c₂ + (2 : K) * (v₃ : K) * c₂ * c₂ * s * s - (3 : K) * (v₃ : K) * c₂ * c₂ * s - (27 : K) * (v₃ : K) * c₂ * c₂ + (18 : K) * c₂ * c₂ - (8 : K) * c₂ * s * s)) / ((4 : K) * c₁ * s * s))]⟩,
       ⟨2, 0, [(-(1 : K)), (((-(v₃ : K) * c₁ * s - (3 : K) * (v₃ : K) * c₁)) / ((2 : K) * s))]⟩,
       ⟨2, 0, [(-(1 : K)), ((((18 : K) * (v₁ : K) * c₁ * c₂ - (2 : K) * (v₃ : K) * c₁ * c₂ * s * s - (3 : K) * (v₃ : K) * c₁ * c₂ * s - (9 : K) * (v₃ : K) * c₁ * c₂ + (18 : K) * c₁ * c₂ + (6 : K) * c₁ * s * s)) / ((12 : K) * c₂ * s))]⟩,
       ⟨1, 0, [((((4 : K) * c₁ * s * s)) / (c₂ * (((2 : K) * c₂ * (s * s) * (v₃ : K)) - ((3 : K) * c₂ * s * (v₃ : K)) + ((18 : K) * c₂ * (v₁ : K)) - ((27 : K) * c₂ * (v₃ : K)) + ((18 : K) * c₂) - ((8 : K) * (s * s)))))]⟩,
       ⟨⟨2, 1, [(1 : K), ((((3 : K) * (v₃ : K) * c₁ * c₂ + (2 : K) * c₁ * s)) / ((2 : K) * c₂ * s))]⟩, ⟨1, 1, [(((-c₁)) / ((2 : K)))]⟩, ⟨1, 0, [(((1 : K)) / (c₂))]⟩, ⟨2, 0, [(((-c₁)) / ((2 : K) * c₂)), ((((18 : K) * (v₁ : K) * c₁ * c₁ * c₂ + (2 : K) * (v₃ : K) * c₁ * c₁ * c₂ * s * s - (3 : K) * (v₃ : K) * c₁ * c₁ * c₂ * s - (9 : K) * (v₃ : K) * c₁ * c₁ * c₂ + (18 : K) * c₁ * c₁ * c₂ - (6 : K) * c₁ * c₁ * s * s)) / ((24 : K) * s * c₂ * c₂))]⟩⟩,
       ⟨⟨1, 0, [(-(1 : K))]⟩, ⟨1, -2, [(((-(4 : K) * c₂ * c₂ * s * s)) / (c₁ * (((2 : K) * c₂ * (s * s) * (v₃ : K)) - ((3 : K) * c₂ * s * (v₃ : K)) + ((18 : K) * c₂ * (v₁ : K)) - ((27 : K) * c₂ * (v₃ : K)) + ((18 : K) * c₂) - ((8 : K) * (s * s)))))]⟩, ⟨1, 2, [(((c₁ * c₁)) / (c₂ * c₂ * c₂))]⟩, ⟨1, 0, [((((4 : K) * c₁ * s * s)) / (c₂ * (((2 : K) * c₂ * (s * s) * (v₃ : K)) - ((3 : K) * c₂ * s * (v₃ : K)) + ((18 : K) * c₂ * (v₁ : K)) - ((27 : K) * c₂ * (v₃ : K)) + ((18 : K) * c₂) - ((8 : K) * (s * s)))))]⟩⟩,
       ⟨⟨1, 0, [(-(1 : K))]⟩, ⟨1, -1, [(((-(6 : K) * c₂)) / ((7 : K) * s))]⟩, ⟨1, 1, [((((18 : K) * (v₁ : K) * c₁ * c₂ + (2 : K) * (v₃ : K) * c₁ * c₂ * s * s - (3 : K) * (v₃ : K) * c₁ * c₂ * s - (27 : K) * (v₃ : K) * c₁ * c₂ + (18 : K) * c₁ * c₂ - (8 : K) * c₁ * s * s)) / ((12 : K) * s * c₂ * c₂))]⟩, ⟨1, 0, [((((18 : K) * (v₁ : K) * c₁ * c₂ + (2 : K) * (v₃ : K) * c₁ * c₂ * s * s - (3 : K) * (v₃ : K) * c₁ * c₂ * s - (27 : K) * (v₃ : K) * c₁ * c₂ + (18 : K) * c₁ * c₂ - (8 : K) * c₁ * s * s)) / ((14 : K) * c₂ * s * s))]⟩⟩⟩ := by
  dsimp (config := { zeta := true, beta := true, iota := true, proj := true }) only [B1StepStgCond]
  try generalize h__d4 : (((2 : K) * c₂ * (s * s) * (v₁ : K)) + ((2 : K) * c₂ * (s * s)) + ((6 : K) * c₂ * s * (v₁ : K)) + ((6 : K) * c₂ * s) + ((18 : K) * c₂ * (v₁ : K)) - ((9 : K) * c₂ * (v₃ : K)) + ((18 : K) * c₂) - ((6 : K) * s)) = d__4 at *
  try generalize h__d5 : (((2 : K) * c₂ * (s * s) * (v₃ : K)) - ((3 : K) * c₂ * s * (v₃ : K)) + ((18 : K) * c₂ * (v₁ : K)) - ((27 : K) * c₂ * (v₃ : K)) + ((18 : K) * c₂) - ((8 : K) * (s * s))) = d__5 at *
  try generalize h__d3 : (((2 : K) * (v₁ : K)) - ((3 : K) * (v₃ : K)) + (2 : K)) = d__3 at *
  try generalize h__d1 : ((v₁ : K) - ((2 : K) * (v₃ : K)) + (1 : K)) = d__1 at *
  try generalize h__d2 : (((2 : K) * (v₁ : K)) - (v₃ : K) + (2 : K)) = d__2 at *
  try generalize h__d6 : (((2 : K) * s) - (3 : K)) = d__6 at *
  refine ⟨⟨by omega, by omega, by omega, by omega, by omega, by omega,
      by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
      by omega, by omega, by omega, by omega⟩,
     ⟨by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero ((by norm_num : (-1 : K) ≠ 0)) (hc2))⟩, by b1_jp,
      (by b1_om), by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (hs) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (3 : K) ≠ 0)) hc2) hc2) hc2))⟩, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero (hc1) ((by norm_num : (7 : K) ≠ 0)))⟩, by b1_jp,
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
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-2 : K) ≠ 0)) hs) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (21 : K) ≠ 0)) hc2) hc2) hc2) hc2))⟩, by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-2 : K) ≠ 0)) hs) hc1) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (21 : K) ≠ 0)) hc2) hc2) hc2) hc2) hc2))⟩, by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-2 : K) ≠ 0)) hs) hc1) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (21 : K) ≠ 0)) hc2) hc2) hc2) hc2) hc2))⟩, by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_zto, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-2 : K) ≠ 0)) hs) hc1) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (21 : K) ≠ 0)) hc2) hc2) hc2) hc2) hc2))⟩, by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_zto, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-1 : K) ≠ 0)) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (7 : K) ≠ 0)) hc2) hc2) hc2))⟩, by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_zto, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hc1) hc1) hc1) hc1) hs_nz2) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (42 : K) ≠ 0)) hs) hc2) hc2) hc2) hc2))⟩, by b1_jp⟩,
     ⟨⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (2 : K) ≠ 0)) hs) hc1) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (21 : K) ≠ 0)) hc2) hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (2 : K) ≠ 0)) hs) hc1) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (21 : K) ≠ 0)) hc2) hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (2 : K) ≠ 0)) hs) hc1) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (21 : K) ≠ 0)) hc2) hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (by norm_num : (-1 : K) ≠ 0), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (by norm_num : (-1 : K) ≠ 0), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (hc2) hs_nz2) (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (4 : K) ≠ 0)) hc1) hs) hs)), by b1_om, by b1_om, by b1_eq⟩,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp⟩⟩

set_option linter.unusedVariables false in
set_option maxHeartbeats 2400000 in
private theorem c1b_B0_s2b_R3_cond {K : Type u} [Field K] [CharZero K]
    (v₁ v₂ v₃ : ℤ) {c₁ c₂ s : K}
    (hc1 : c₁ ≠ 0) (hc2 : c₂ ≠ 0) (hs : s ≠ 0)
    (hv2 : v₂ = -1)
    (hd : v₁ + 2 ≤ v₃)
    (hd3 : v₁ - 2 * v₃ + 1 ≠ 0)
    (ha1 : 2 * v₁ - v₃ + 2 ≠ 0)
    (ha2 : 2 * v₁ - 3 * v₃ + 2 ≠ 0)
    (hv_nz1 : ((v₁ : K) - ((2 : K) * (v₃ : K)) + (1 : K)) ≠ 0)
    (hv_nz2 : (((2 : K) * (v₁ : K)) - (v₃ : K) + (2 : K)) ≠ 0)
    (hv_nz3 : (((2 : K) * (v₁ : K)) - ((3 : K) * (v₃ : K)) + (2 : K)) ≠ 0)
    (hs_nz1 : (((2 : K) * c₂ * (s * s) * (v₁ : K)) + ((2 : K) * c₂ * (s * s)) + ((6 : K) * c₂ * s * (v₁ : K)) + ((6 : K) * c₂ * s) + ((18 : K) * c₂ * (v₁ : K)) - ((9 : K) * c₂ * (v₃ : K)) + ((18 : K) * c₂) - ((6 : K) * s)) ≠ 0)
    (hs_nz2 : (((2 : K) * c₂ * (s * s) * (v₃ : K)) - ((3 : K) * c₂ * s * (v₃ : K)) + ((18 : K) * c₂ * (v₁ : K)) - ((27 : K) * c₂ * (v₃ : K)) + ((18 : K) * c₂) - ((8 : K) * (s * s))) ≠ 0)
    (hs_nz3 : (((2 : K) * s) - (3 : K)) ≠ 0) :
    B1StepStgCond ⟨.XE (.TL), .XR, .XE (.TL), .XL, .XL, .XE (.TR), .XL, .XL, .XL, .XE (.TE 1), .XE (.TL), .XE (.TR), .XR, .XL, .XE (.TL), .XL⟩ (v₁) (-1) (v₃) (c₁) c₂
      ⟨(-v₁ - 1), (-v₂ - 1), 1, (v₁ - v₂)⟩ ⟨(-2 * v₁ + v₂ + v₃ - 1), (-v₁ + v₃ - 1), 1, (v₁ - v₂)⟩ ⟨(-2 * v₁ + v₃ - 2), (-v₁ + v₃ - 1), (-v₁ - v₂ + v₃ - 1), (-v₂ + v₃ - 1)⟩
      ⟨⟨2, 1, [(1 : K), ((((3 : K) * (v₃ : K) * c₁ * c₂ + (2 : K) * c₁ * s)) / ((2 : K) * c₂ * s))]⟩, ⟨1, 1, [(((-c₁)) / ((2 : K)))]⟩, ⟨1, 0, [(((1 : K)) / (c₂))]⟩, ⟨2, 0, [(((-c₁)) / ((2 : K) * c₂)), ((((18 : K) * (v₁ : K) * c₁ * c₁ * c₂ + (2 : K) * (v₃ : K) * c₁ * c₁ * c₂ * s * s - (3 : K) * (v₃ : K) * c₁ * c₁ * c₂ * s - (9 : K) * (v₃ : K) * c₁ * c₁ * c₂ + (18 : K) * c₁ * c₁ * c₂ - (6 : K) * c₁ * c₁ * s * s)) / ((24 : K) * s * c₂ * c₂))]⟩⟩
      ⟨⟨2, 2, [(-(1 : K)), (((-(v₃ : K) * c₁ * c₂ + (2 : K) * c₁)) / ((2 : K) * c₂))]⟩, ⟨1, 2, [((c₁) / ((2 : K)))]⟩, ⟨1, 0, [(((1 : K)) / (c₂))]⟩, ⟨2, 0, [(((-c₁)) / ((2 : K) * c₂)), (((-(2 : K) * (v₁ : K) * c₁ * c₁ * c₂ * s + (6 : K) * (v₁ : K) * c₁ * c₁ * c₂ + (2 : K) * (v₃ : K) * c₁ * c₁ * c₂ * s - (3 : K) * (v₃ : K) * c₁ * c₁ * c₂ - (2 : K) * c₁ * c₁ * c₂ * s + (6 : K) * c₁ * c₁ * c₂ - (6 : K) * c₁ * c₁ * s + (6 : K) * c₁ * c₁)) / ((24 : K) * c₂ * c₂))]⟩⟩
      ⟨⟨2, 2, [(-(3 : K) * s), (((-(v₃ : K) * c₁ * c₂ * s * s + (3 : K) * c₁ * s * s)) / (c₂))]⟩, ⟨2, 2, [((3 : K) * c₁ * s), (((-(v₁ : K) * c₁ * c₁ * c₂ * s * s + (v₃ : K) * c₁ * c₁ * c₂ * s * s - c₁ * c₁ * c₂ * s * s - (3 : K) * c₁ * c₁ * s * s)) / (c₂))]⟩, ⟨2, 1, [(((-(3 : K))) / (c₂)), (((-(v₃ : K) * c₁ * c₂ * s + c₁ * c₂ * s + (3 : K) * c₁ * s)) / (c₂ * c₂))]⟩, ⟨2, 1, [((((3 : K) * c₁)) / (c₂)), (((-(v₁ : K) * c₁ * c₁ * c₂ * s + (v₃ : K) * c₁ * c₁ * c₂ * s - c₁ * c₁ * c₂ * s - (3 : K) * c₁ * c₁ * s)) / (c₂ * c₂))]⟩⟩
      ⟨(-3 * v₁ + v₂ + 2 * v₃ - 2), (-2 * v₁ + v₂ + 2 * v₃ - 1), (-2 * v₁ + 2 * v₃ - 1), (-v₁ + 2 * v₃ - 1)⟩ ⟨(-v₃), (v₁ - v₃ + 1), (-v₁ - v₂ + v₃ - 1), (-v₂ + v₃ - 1)⟩ ⟨(-v₂ - v₃ - 1), (v₁ - v₂ - v₃), (-v₂), (v₁ - v₂)⟩
      ⟨⟨2, 1, [(((-c₁)) / ((2 : K) * c₂)), ((((18 : K) * (v₁ : K) * c₁ * c₁ * c₂ + (2 : K) * (v₃ : K) * c₁ * c₁ * c₂ * s * s - (3 : K) * (v₃ : K) * c₁ * c₁ * c₂ * s - (27 : K) * (v₃ : K) * c₁ * c₁ * c₂ + (18 : K) * c₁ * c₁ * c₂ - (6 : K) * c₁ * c₁ * s * s - (12 : K) * c₁ * c₁ * s)) / ((24 : K) * s * c₂ * c₂))]⟩,
       ⟨2, 2, [((c₁) / ((2 : K) * c₂)), ((((2 : K) * (v₁ : K) * c₁ * c₁ * c₂ * s - (6 : K) * (v₁ : K) * c₁ * c₁ * c₂ - (2 : K) * (v₃ : K) * c₁ * c₁ * c₂ * s + (9 : K) * (v₃ : K) * c₁ * c₁ * c₂ + (2 : K) * c₁ * c₁ * c₂ * s - (6 : K) * c₁ * c₁ * c₂ + (6 : K) * c₁ * c₁ * s - (18 : K) * c₁ * c₁)) / ((24 : K) * c₂ * c₂))]⟩,
       ⟨1, 3, [(((-(9 : K) * c₁ * s)) / (c₂))]⟩,
       ⟨1, 3, [(-(1 : K))]⟩,
       ⟨1, 2, [(((-(3 : K) * s)) / (c₂))]⟩,
       ⟨1, 2, [((((3 : K) * c₁)) / (c₂ * c₂))]⟩,
       ⟨2, 1, [((((3 : K) * c₁)) / ((2 : K) * c₂ * c₂)), (((-(18 : K) * (v₁ : K) * c₁ * c₁ * c₂ + (2 : K) * (v₃ : K) * c₁ * c₁ * c₂ * s * s + (3 : K) * (v₃ : K) * c₁ * c₁ * c₂ * s + (9 : K) * (v₃ : K) * c₁ * c₁ * c₂ - (4 : K) * c₁ * c₁ * c₂ * s * s - (12 : K) * c₁ * c₁ * c₂ * s - (18 : K) * c₁ * c₁ * c₂ - (6 : K) * c₁ * c₁ * s * s)) / ((8 : K) * s * c₂ * c₂ * c₂))]⟩,
       ⟨2, 1, [(((-(3 : K) * c₁ * c₁)) / ((2 : K) * c₂ * c₂)), ((((2 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₂ * s + (6 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₂ - (2 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₂ * s - (3 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₂ + (2 : K) * c₁ * c₁ * c₁ * c₂ * s + (6 : K) * c₁ * c₁ * c₁ * c₂ + (6 : K) * c₁ * c₁ * c₁ * s + (6 : K) * c₁ * c₁ * c₁)) / ((8 : K) * c₂ * c₂ * c₂))]⟩,
       ⟨2, 5, [(((-(3 : K) * c₁ * s)) / ((2 : K) * c₂)), ((((18 : K) * (v₁ : K) * c₁ * c₁ * c₂ - (2 : K) * (v₃ : K) * c₁ * c₁ * c₂ * s * s - (9 : K) * (v₃ : K) * c₁ * c₁ * c₂ * s - (27 : K) * (v₃ : K) * c₁ * c₁ * c₂ + (18 : K) * c₁ * c₁ * c₂ + (6 : K) * c₁ * c₁ * s * s)) / ((8 : K) * c₂ * c₂))]⟩,
       ⟨1, 3, [(((-(9 : K) * c₁ * c₁ * c₁ * s)) / ((4 : K) * c₂ * c₂ * c₂))]⟩,
       ⟨1, 4, [(((-(3 : K) * c₁ * c₁ * c₁)) / ((4 : K) * c₂ * c₂))]⟩,
       ⟨2, 5, [((((3 : K) * c₁ * c₁ * s)) / ((2 : K) * c₂)), (((-(2 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₂ * s * s - (6 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₂ * s + (2 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₂ * s * s + (9 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₂ * s + (18 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₂ - (2 : K) * c₁ * c₁ * c₁ * c₂ * s * s - (6 : K) * c₁ * c₁ * c₁ * c₂ * s - (6 : K) * c₁ * c₁ * c₁ * s * s - (6 : K) * c₁ * c₁ * c₁ * s)) / ((8 : K) * c₂ * c₂))]⟩,
       ⟨1, 4, [(((-(3 : K) * c₁ * c₁ * s)) / ((4 : K) * c₂))]⟩,
       ⟨1, 6, [((((9 : K) * c₁ * c₁ * c₁ * s)) / ((4 : K) * c₂ * c₂ * c₂))]⟩,
       ⟨1, 3, [((c₁) / ((2 : K)))]⟩,
       ⟨1, 2, [((((3 : K) * c₁ * s)) / ((2 : K) * c₂))]⟩,
       ⟨1, -2, [(((c₂ * c₂)) / ((3 : K) * c₁))]⟩,
       ⟨2, 0, [(-c₁), ((((2 : K) * (v₁ : K) * c₁ * c₁ * c₂ * s * s + (6 : K) * (v₁ : K) * c₁ * c₁ * c₂ * s - (18 : K) * (v₁ : K) * c₁ * c₁ * c₂ + (9 : K) * (v₃ : K) * c₁ * c₁ * c₂ + (2 : K) * c₁ * c₁ * c₂ * s * s + (6 : K) * c₁ * c₁ * c₂ * s - (18 : K) * c₁ * c₁ * c₂ + (6 : K) * c₁ * c₁ * s)) / ((12 : K) * c₂ * s))]⟩,
       ⟨1, 0, [(1 : K)]⟩,
       ⟨1, 0, [(1 : K)]⟩,
       ⟨2, 0, [(1 : K), (((-c₁ * s - (3 : K) * c₁)) / ((3 : K)))]⟩,
       ⟨1, 0, [c₁]⟩,
       ⟨1, 0, [c₂]⟩,
       ⟨1, 0, [(1 : K)]⟩,
       ⟨1, 0, [c₁]⟩,
       ⟨1, 0, [c₂]⟩,
       ⟨1, 0, [(1 : K)]⟩,
       ⟨2, 0, [c₁, (((-(v₁ : K) * c₁ * c₁ * s - (3 : K) * (v₁ : K) * c₁ * c₁)) / ((3 : K)))]⟩,
       ⟨1, 0, [c₂]⟩,
       ⟨1, 0, [(1 : K)]⟩,
       ⟨1, 2, [(((-(3 : K) * c₁ * s)) / (c₂))]⟩,
       ⟨1, 2, [(-(3 : K) * s)]⟩,
       ⟨1, 4, [((((9 : K) * c₁ * s * s)) / ((2 : K) * c₂))]⟩,
       ⟨1, 2, [((((3 : K) * c₁ * c₁)) / (c₂ * c₂))]⟩,
       ⟨1, 0, [(1 : K)]⟩,
       ⟨1, 1, [(((-(3 : K) * c₁ * c₁)) / ((2 : K) * c₂ * c₂))]⟩,
       ⟨1, 2, [(((-(9 : K) * c₁ * c₁ * c₁)) / ((4 : K) * c₂ * c₂ * c₂))]⟩,
       ⟨1, 2, [(((-(2 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₂ * s * s - (6 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₂ * s - (18 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₂ + (9 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₂ - (2 : K) * c₁ * c₁ * c₁ * c₂ * s * s - (6 : K) * c₁ * c₁ * c₁ * c₂ * s - (18 : K) * c₁ * c₁ * c₁ * c₂ + (6 : K) * c₁ * c₁ * c₁ * s)) / ((8 : K) * s * c₂ * c₂ * c₂))]⟩,
       ⟨1, 2, [((((9 : K) * c₁ * c₁ * c₁)) / ((4 : K) * c₂ * c₂ * c₂))]⟩,
       ⟨1, 4, [((((27 : K) * c₁ * c₁ * c₁ * c₁ * s)) / ((4 : K) * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 4, [((((27 : K) * c₁ * c₁ * c₁ * c₁ * s)) / ((4 : K) * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 4, [((((27 : K) * c₁ * c₁ * c₁ * c₁ * s)) / ((8 : K) * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 3, [(((-(9 : K) * c₁ * c₁ * c₁ * s)) / ((4 : K) * c₂ * c₂ * c₂))]⟩,
       ⟨1, 3, [(((-(9 : K) * c₁ * c₁ * c₁ * s)) / ((4 : K) * c₂ * c₂ * c₂))]⟩,
       ⟨1, 0, [(-(1 : K))]⟩,
       ⟨1, 0, [(((-(1 : K))) / ((2 : K)))]⟩,
       ⟨1, -1, [((c₂) / ((3 : K) * c₁))]⟩,
       ⟨1, 0, [(-(1 : K))]⟩,
       ⟨1, 0, [(-(2 : K))]⟩,
       ⟨1, 1, [((((3 : K) * c₁)) / (c₂))]⟩,
       ⟨⟨1, 3, [(1 : K)]⟩, ⟨1, 3, [(-c₁)]⟩, ⟨1, 2, [((((3 : K) * s)) / (c₂))]⟩, ⟨1, 2, [(((-(3 : K) * c₁ * s)) / (c₂))]⟩⟩,
       ⟨⟨1, 0, [(-(1 : K))]⟩, ⟨1, -1, [(-c₂)]⟩, ⟨1, 2, [((((3 : K) * c₁)) / (c₂ * c₂))]⟩, ⟨1, 1, [((((3 : K) * c₁)) / (c₂))]⟩⟩,
       ⟨⟨1, 0, [(((-(1 : K))) / ((2 : K)))]⟩, ⟨1, 0, [((c₁) / ((2 : K)))]⟩, ⟨1, 0, [(((1 : K)) / ((2 : K) * c₂))]⟩, ⟨1, 0, [(((-c₁)) / ((2 : K) * c₂))]⟩⟩⟩ := by
  dsimp (config := { zeta := true, beta := true, iota := true, proj := true }) only [B1StepStgCond]
  try generalize h__d4 : (((2 : K) * c₂ * (s * s) * (v₁ : K)) + ((2 : K) * c₂ * (s * s)) + ((6 : K) * c₂ * s * (v₁ : K)) + ((6 : K) * c₂ * s) + ((18 : K) * c₂ * (v₁ : K)) - ((9 : K) * c₂ * (v₃ : K)) + ((18 : K) * c₂) - ((6 : K) * s)) = d__4 at *
  try generalize h__d5 : (((2 : K) * c₂ * (s * s) * (v₃ : K)) - ((3 : K) * c₂ * s * (v₃ : K)) + ((18 : K) * c₂ * (v₁ : K)) - ((27 : K) * c₂ * (v₃ : K)) + ((18 : K) * c₂) - ((8 : K) * (s * s))) = d__5 at *
  try generalize h__d3 : (((2 : K) * (v₁ : K)) - ((3 : K) * (v₃ : K)) + (2 : K)) = d__3 at *
  try generalize h__d1 : ((v₁ : K) - ((2 : K) * (v₃ : K)) + (1 : K)) = d__1 at *
  try generalize h__d2 : (((2 : K) * (v₁ : K)) - (v₃ : K) + (2 : K)) = d__2 at *
  try generalize h__d6 : (((2 : K) * s) - (3 : K)) = d__6 at *
  refine ⟨⟨by omega, by omega, by omega, by omega, by omega, by omega,
      by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
      by omega, by omega, by omega, by omega⟩,
     ⟨by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero ((by norm_num : (-3 : K) ≠ 0)) hs) (hc2))⟩, by b1_jp,
      (by b1_om), by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero ((by norm_num : (3 : K) ≠ 0)) hc1) (mul_ne_zero (mul_ne_zero ((by norm_num : (2 : K) ≠ 0)) hc2) hc2))⟩, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-3 : K) ≠ 0)) hs) hc1) hc1) (mul_ne_zero ((by norm_num : (4 : K) ≠ 0)) hc2))⟩, by b1_jp,
      (by b1_om), by b1_jp⟩,
     ⟨⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (9 : K) ≠ 0)) hs) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (4 : K) ≠ 0)) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (9 : K) ≠ 0)) hs) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (4 : K) ≠ 0)) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (9 : K) ≠ 0)) hs) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (4 : K) ≠ 0)) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-3 : K) ≠ 0)) hc1) hs) (mul_ne_zero ((by norm_num : (2 : K) ≠ 0)) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-3 : K) ≠ 0)) hc1) hs) (mul_ne_zero ((by norm_num : (2 : K) ≠ 0)) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      by b1_jp,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-3 : K) ≠ 0)) hc1) hc1) (mul_ne_zero (mul_ne_zero ((by norm_num : (2 : K) ≠ 0)) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩⟩,
     ⟨by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev⟩,
     ⟨by b1_jp, (by b1_om), by b1_jp, by b1_jp,
      by b1_jp, (by b1_om), by b1_jp,
      by b1_jp, by b1_jp, ⟨by b1_om, by b1_om, by b1_om, by b1_zto, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-1 : K) ≠ 0)) hc1) hc1) hc1) hs_nz1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (8 : K) ≠ 0)) hs) hc2) hc2) hc2))⟩, by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (9 : K) ≠ 0)) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (4 : K) ≠ 0)) hc2) hc2) hc2))⟩, by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (27 : K) ≠ 0)) hs) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (4 : K) ≠ 0)) hc2) hc2) hc2) hc2))⟩, by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-9 : K) ≠ 0)) hs) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (4 : K) ≠ 0)) hc2) hc2) hc2))⟩, by b1_jp,
      (by b1_om), by b1_jp⟩,
     ⟨⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-27 : K) ≠ 0)) hs) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (4 : K) ≠ 0)) hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-27 : K) ≠ 0)) hs) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (4 : K) ≠ 0)) hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-27 : K) ≠ 0)) hs) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (4 : K) ≠ 0)) hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (by norm_num : (-1 : K) ≠ 0), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero ((by norm_num : (-1 : K) ≠ 0)) ((by norm_num : (2 : K) ≠ 0))), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (hc2) (mul_ne_zero ((by norm_num : (3 : K) ≠ 0)) hc1)), by b1_om, by b1_om, by b1_eq⟩,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp⟩⟩

set_option maxHeartbeats 1600000 in
theorem classB1_c1b_B0_s2b_norm {K : Type u} [Field K] [CharZero K]
    {F₀ F₁ F₂ F₃ : RatFunc K} {v₁ v₂ v₃ : ℤ} {c₁ c₂ : K}
    (hc1 : c₁ ≠ 0) (hc2 : c₂ ≠ 0)
    (hF₀ : HasOrdVal F₀ 0 1) (hF₁ : HasOrdVal F₁ v₁ c₁)
    (hF₂ : HasOrdVal F₂ v₂ c₂) (hF₃ : HasOrdVal F₃ v₃ 1)
    (hv2 : v₂ = -1) (hd : v₁ + 2 ≤ v₃) (hd3 : v₁ - 2 * v₃ + 1 ≠ 0) (ha1 : 2 * v₁ - v₃ + 2 ≠ 0) (ha2 : 2 * v₁ - 3 * v₃ + 2 ≠ 0) :
    B1NormGoal F₀ F₁ F₂ F₃ := by
  rw [hv2] at hF₂
  have hv_nz1 : ((v₁ : K) - ((2 : K) * (v₃ : K)) + (1 : K)) ≠ 0 := by
    have heq : ((v₁ : K) - ((2 : K) * (v₃ : K)) + (1 : K)) = (((v₁ - ((2 : ℤ) * v₃) + (1 : ℤ)) : ℤ) : K) := by push_cast; ring
    rw [heq]; exact Int.cast_ne_zero.mpr (by omega)
  have hv_nz2 : (((2 : K) * (v₁ : K)) - (v₃ : K) + (2 : K)) ≠ 0 := by
    have heq : (((2 : K) * (v₁ : K)) - (v₃ : K) + (2 : K)) = (((((2 : ℤ) * v₁) - v₃ + (2 : ℤ)) : ℤ) : K) := by push_cast; ring
    rw [heq]; exact Int.cast_ne_zero.mpr (by omega)
  have hv_nz3 : (((2 : K) * (v₁ : K)) - ((3 : K) * (v₃ : K)) + (2 : K)) ≠ 0 := by
    have heq : (((2 : K) * (v₁ : K)) - ((3 : K) * (v₃ : K)) + (2 : K)) = (((((2 : ℤ) * v₁) - ((3 : ℤ) * v₃) + (2 : ℤ)) : ℤ) : K) := by push_cast; ring
    rw [heq]; exact Int.cast_ne_zero.mpr (by omega)
  let sP0 : Polynomial K := polyOfList [(((18 : K) * c₂ * (v₁ : K)) - ((9 : K) * c₂ * (v₃ : K)) + ((18 : K) * c₂)), (((6 : K) * c₂ * (v₁ : K)) + ((6 : K) * c₂) - (6 : K)), (((2 : K) * c₂ * (v₁ : K)) + ((2 : K) * c₂))]
  let sP1 : Polynomial K := polyOfList [(((18 : K) * c₂ * (v₁ : K)) - ((27 : K) * c₂ * (v₃ : K)) + ((18 : K) * c₂)), (-(3 : K) * c₂ * (v₃ : K)), (((2 : K) * c₂ * (v₃ : K)) - (8 : K))]
  let sP2 : Polynomial K := polyOfList [(-3 : K), (2 : K)]
  obtain ⟨s, hs, hs_all⟩ := exists_ne_zero_eval_ne_zero [sP0, sP1, sP2] (by
    intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl
    · exact poly_ne_zero_of_coeff 0 (by rw [polyOfList_coeff]; dsimp [listCoeff, List.getD]; exact (by have h_fac : (((18 : K) * c₂ * (v₁ : K)) - ((9 : K) * c₂ * (v₃ : K)) + ((18 : K) * c₂)) = (9 : K) * c₂ * (((2 : K) * (v₁ : K)) - (v₃ : K) + (2 : K)) := (by ring); rw [h_fac]; exact mul_ne_zero (mul_ne_zero ((by norm_num : (9 : K) ≠ 0)) hc2) hv_nz2 : (((18 : K) * c₂ * (v₁ : K)) - ((9 : K) * c₂ * (v₃ : K)) + ((18 : K) * c₂)) ≠ 0))
    · exact poly_ne_zero_of_coeff 0 (by rw [polyOfList_coeff]; dsimp [listCoeff, List.getD]; exact (by have h_fac : (((18 : K) * c₂ * (v₁ : K)) - ((27 : K) * c₂ * (v₃ : K)) + ((18 : K) * c₂)) = (9 : K) * c₂ * (((2 : K) * (v₁ : K)) - ((3 : K) * (v₃ : K)) + (2 : K)) := (by ring); rw [h_fac]; exact mul_ne_zero (mul_ne_zero ((by norm_num : (9 : K) ≠ 0)) hc2) hv_nz3 : (((18 : K) * c₂ * (v₁ : K)) - ((27 : K) * c₂ * (v₃ : K)) + ((18 : K) * c₂)) ≠ 0))
    · exact poly_ne_zero_of_coeff 0 (by rw [polyOfList_coeff]; dsimp [listCoeff, List.getD]; exact (by norm_num : (-3 : K) ≠ 0))
  )
  have hs_nz1 : (((2 : K) * c₂ * (s * s) * (v₁ : K)) + ((2 : K) * c₂ * (s * s)) + ((6 : K) * c₂ * s * (v₁ : K)) + ((6 : K) * c₂ * s) + ((18 : K) * c₂ * (v₁ : K)) - ((9 : K) * c₂ * (v₃ : K)) + ((18 : K) * c₂) - ((6 : K) * s)) ≠ 0 := by
    have hev := hs_all sP0 (by simp)
    convert hev using 1; simp only [sP0, polyOfList, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_zero]; ring
  have hs_nz2 : (((2 : K) * c₂ * (s * s) * (v₃ : K)) - ((3 : K) * c₂ * s * (v₃ : K)) + ((18 : K) * c₂ * (v₁ : K)) - ((27 : K) * c₂ * (v₃ : K)) + ((18 : K) * c₂) - ((8 : K) * (s * s))) ≠ 0 := by
    have hev := hs_all sP1 (by simp)
    convert hev using 1; simp only [sP1, polyOfList, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_zero]; ring
  have hs_nz3 : (((2 : K) * s) - (3 : K)) ≠ 0 := by
    have hev := hs_all sP2 (by simp)
    convert hev using 1; simp only [sP2, polyOfList, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_zero]; ring
  have hcM0 := c1b_B0_s2b_M0_cond v₁ v₂ v₃ hc1 hc2 hs hv2 hd hd3 ha1 ha2 hv_nz1 hv_nz2 hv_nz3 hs_nz1 hs_nz2 hs_nz3
  have hM0 := mkB1CurveBlockD_xtK hF₀ hF₁ hF₂ hF₃ 4 (by b1_om) (-v₂) (-v₁ - 1) 1 (by b1_om) 0 1
    (C_k := (((1 : K)) / (c₂))) (A_k := (1 : K)) (div_ne_zero ((by norm_num : (1 : K) ≠ 0)) (hc2)) (by norm_num : (1 : K) ≠ 0) (.XE (.TE 0)) (.XL) hcM0.1 hcM0.2.1
    (v₁ - v₂) 0 _ _ (by b1_om) (by b1_om) hcM0.2.2.1 hcM0.2.2.2
  have hcM1 := c1b_B0_s2b_M1_cond v₁ v₂ v₃ hc1 hc2 hs hv2 hd hd3 ha1 ha2 hv_nz1 hv_nz2 hv_nz3 hs_nz1 hs_nz2 hs_nz3
  have hM1 := mkB1CurveBlockD_xtK hF₀ hF₁ hF₂ hF₃ 4 (by b1_om) (-v₂) (-v₁ - 1) 1 (by b1_om) 0 1
    (C_k := (((2 : K)) / (c₂))) (A_k := (1 : K)) (div_ne_zero ((by norm_num : (2 : K) ≠ 0)) (hc2)) (by norm_num : (1 : K) ≠ 0) (.XE (.TE 0)) (.XL) hcM1.1 hcM1.2.1
    (v₁ - v₂) 0 _ _ (by b1_om) (by b1_om) hcM1.2.2.1 hcM1.2.2.2
  have hcM2 := c1b_B0_s2b_M2_cond v₁ v₂ v₃ hc1 hc2 hs hv2 hd hd3 ha1 ha2 hv_nz1 hv_nz2 hv_nz3 hs_nz1 hs_nz2 hs_nz3
  have hM2 := mkB1CurveBlockD_xtK hF₀ hF₁ hF₂ hF₃ 4 (by b1_om) (-v₂) (-v₁ - 1) 1 (by b1_om) 0 1
    (C_k := (((1 : K)) / (c₂))) (A_k := s) (div_ne_zero ((by norm_num : (1 : K) ≠ 0)) (hc2)) hs (.XE (.TE 0)) (.XL) hcM2.1 hcM2.2.1
    (v₁ - v₂) 0 _ _ (by b1_om) (by b1_om) hcM2.2.2.1 hcM2.2.2.2
  have hcM3 := c1b_B0_s2b_M3_cond v₁ v₂ v₃ hc1 hc2 hs hv2 hd hd3 ha1 ha2 hv_nz1 hv_nz2 hv_nz3 hs_nz1 hs_nz2 hs_nz3
  have hM3 := mkB1CurveBlockD_xtK hF₀ hF₁ hF₂ hF₃ 4 (by b1_om) (-v₂) (-v₁ - 1) 1 (by b1_om) 0 1
    (C_k := (((3 : K)) / (c₂))) (A_k := (1 : K)) (div_ne_zero ((by norm_num : (3 : K) ≠ 0)) (hc2)) (by norm_num : (1 : K) ≠ 0) (.XE (.TE 0)) (.XL) hcM3.1 hcM3.2.1
    (v₁ - v₂) 0 _ _ (by b1_om) (by b1_om) hcM3.2.2.1 hcM3.2.2.2
  have hcM4 := c1b_B0_s2b_M4_cond v₁ v₂ v₃ hc1 hc2 hs hv2 hd hd3 ha1 ha2 hv_nz1 hv_nz2 hv_nz3 hs_nz1 hs_nz2 hs_nz3
  have hM4 := mkB1CurveBlockD_xtK hF₀ hF₁ hF₂ hF₃ 4 (by b1_om) (-v₂) (-v₁ - 1) 1 (by b1_om) 0 1
    (C_k := (((1 : K)) / (c₂))) (A_k := (3 : K)) (div_ne_zero ((by norm_num : (1 : K) ≠ 0)) (hc2)) (by norm_num : (3 : K) ≠ 0) (.XE (.TE 0)) (.XL) hcM4.1 hcM4.2.1
    (v₁ - v₂) 0 _ _ (by b1_om) (by b1_om) hcM4.2.2.1 hcM4.2.2.2
  have hcM5 := c1b_B0_s2b_M5_cond v₁ v₂ v₃ hc1 hc2 hs hv2 hd hd3 ha1 ha2 hv_nz1 hv_nz2 hv_nz3 hs_nz1 hs_nz2 hs_nz3
  have hM5 := mkB1CurveBlockD_xtK hF₀ hF₁ hF₂ hF₃ 4 (by b1_om) (-v₂) (-v₁ - 1) 1 (by b1_om) 0 1
    (C_k := (((2 : K)) / (c₂))) (A_k := (3 : K)) (div_ne_zero ((by norm_num : (2 : K) ≠ 0)) (hc2)) (by norm_num : (3 : K) ≠ 0) (.XE (.TE 0)) (.XL) hcM5.1 hcM5.2.1
    (v₁ - v₂) 0 _ _ (by b1_om) (by b1_om) hcM5.2.2.1 hcM5.2.2.2
  have hL0 := b1_step_ord_xt_staged hF₀ hF₁ hF₂ hF₃ hM0.2.2 hM1.2.2 hM2.2.2 _ _ _ _ _ (c1b_B0_s2b_L0_cond v₁ v₂ v₃ hc1 hc2 hs hv2 hd hd3 ha1 ha2 hv_nz1 hv_nz2 hv_nz3 hs_nz1 hs_nz2 hs_nz3)
  have hL1 := b1_step_ord_xt_staged hF₀ hF₁ hF₂ hF₃ hL0.2.1 hM3.2.2 hM4.2.2 _ _ _ _ _ (c1b_B0_s2b_L1_cond v₁ v₂ v₃ hc1 hc2 hs hv2 hd hd3 ha1 ha2 hv_nz1 hv_nz2 hv_nz3 hs_nz1 hs_nz2 hs_nz3)
  have hL2 := b1_step_ord_xt_staged hF₀ hF₁ hF₂ hF₃ hL0.2.2.1 hL1.2.2.1 hM5.2.2 _ _ _ _ _ (c1b_B0_s2b_L2_cond v₁ v₂ v₃ hc1 hc2 hs hv2 hd hd3 ha1 ha2 hv_nz1 hv_nz2 hv_nz3 hs_nz1 hs_nz2 hs_nz3)
  have hL3 := b1_step_ord_xt_staged hF₀ hF₁ hF₂ hF₃ hL0.2.2.2 hL1.2.2.2 hL2.2.2.2 _ _ _ _ _ (c1b_B0_s2b_L3_cond v₁ v₂ v₃ hc1 hc2 hs hv2 hd hd3 ha1 ha2 hv_nz1 hv_nz2 hv_nz3 hs_nz1 hs_nz2 hs_nz3)
  have hR0 := b1_step_ord_xt_staged hF₀ hF₁ hF₂ hF₃ hM2.2.2 hM4.2.2 hM5.2.2 _ _ _ _ _ (c1b_B0_s2b_R0_cond v₁ v₂ v₃ hc1 hc2 hs hv2 hd hd3 ha1 ha2 hv_nz1 hv_nz2 hv_nz3 hs_nz1 hs_nz2 hs_nz3)
  have hR1 := b1_step_ord_xt_staged hF₀ hF₁ hF₂ hF₃ hM1.2.2 hM3.2.2 hR0.2.2.2 _ _ _ _ _ (c1b_B0_s2b_R1_cond v₁ v₂ v₃ hc1 hc2 hs hv2 hd hd3 ha1 ha2 hv_nz1 hv_nz2 hv_nz3 hs_nz1 hs_nz2 hs_nz3)
  have hR2 := b1_step_ord_xt_staged hF₀ hF₁ hF₂ hF₃ hM0.2.2 hR1.2.2.1 hR0.2.2.1 _ _ _ _ _ (c1b_B0_s2b_R2_cond v₁ v₂ v₃ hc1 hc2 hs hv2 hd hd3 ha1 ha2 hv_nz1 hv_nz2 hv_nz3 hs_nz1 hs_nz2 hs_nz3)
  have hR3 := b1_step_ord_xt_staged hF₀ hF₁ hF₂ hF₃ hR2.2.1 hR1.2.1 hR0.2.1 _ _ _ _ _ (c1b_B0_s2b_R3_cond v₁ v₂ v₃ hc1 hc2 hs hv2 hd hd3 ha1 ha2 hv_nz1 hv_nz2 hv_nz3 hs_nz1 hs_nz2 hs_nz3)
  refine finish_xt_chamber ⟨hM0.1, hM0.2.1⟩ ⟨hM1.1, hM1.2.1⟩ ⟨hM2.1, hM2.2.1⟩
    ⟨hM3.1, hM3.2.1⟩ ⟨hM4.1, hM4.2.1⟩ ⟨hM5.1, hM5.2.1⟩
    hL0.1 hL1.1 hL2.1 hL3.1 hR0.1 hR1.1 hR2.1 hR3.1 2 1 0 ?_
  simp only [leftPath, rightPath, step₁₂₃, step₁₂₄, step₁₃₄, step₂₃₄, onTriple, readTriple,
    Function.update_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Fin.isValue, Fin.reduceEq, ↓reduceIte]
  exact pgl2_of_ord_neK hL3.2.1 hR3.2.2.2 1 0 (by dsimp; omega)

end IntegrableSystems.Simplex.ThreeFold.ClassB1GenD2
