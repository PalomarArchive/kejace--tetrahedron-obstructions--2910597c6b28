module

public import IntegrableSystems.Simplex.ThreeFold.ClassB1Staged

@[expose] public section

namespace IntegrableSystems.Simplex.ThreeFold.ClassB1PlaneA3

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
private theorem c2b_eq1_M0_cond {K : Type u} [Field K] [CharZero K]
    (v₁ v₂ v₃ : ℤ) {c₁ c₂ s : K}
    (hc1 : c₁ ≠ 0) (hc2 : c₂ ≠ 0) (hs : s ≠ 0)
    (hv1 : 0 ≤ v₁)
    (hv2 : v₂ = v₁)
    (hv3 : v₃ = v₁ + 1)
    (hv_nz1 : ((v₁ : K) + (1 : K)) ≠ 0)
    (hs_nz1 : (((2 : K) * c₁ * (v₁ : K)) + ((2 : K) * c₁) - ((3 : K) * s)) ≠ 0)
    (hs_nz2 : (((2 : K) * c₁ * (v₁ : K)) + ((2 : K) * c₁) - s) ≠ 0)
    (hs_nz3 : (((3 : K) * c₁ * (v₁ : K)) + ((3 : K) * c₁) + ((2 : K) * s)) ≠ 0)
    (hs_nz4 : (((4 : K) * c₁ * s * (v₁ : K)) + ((4 : K) * c₁ * s) + ((2 : K) * s) - (3 : K)) ≠ 0)
    (hs_nz5 : (((4 : K) * s) + (3 : K)) ≠ 0)
    (hs_nz6 : (((4 : K) * s) - (3 : K)) ≠ 0)
    (hs_nz7 : (((6 : K) * c₁ * s * (v₁ : K)) + ((6 : K) * c₁ * s) + ((3 : K) * s) - (4 : K)) ≠ 0)
    (hs_nz8 : (((6 : K) * c₁ * (v₁ : K)) + ((6 : K) * c₁) + ((7 : K) * s)) ≠ 0)
    (hs_nz9 : (((6 : K) * c₁ * (v₁ : K)) + ((6 : K) * c₁) + s) ≠ 0)
    (hs_nz10 : (((8 : K) * s) + (9 : K)) ≠ 0)
    (hs_nz11 : (((8 : K) * s) - (9 : K)) ≠ 0)
    (hs_nz12 : ((c₂ * (v₁ : K)) + c₂ + ((2 : K) * s)) ≠ 0) :
    XTCondQ (.XE (.TE 0)) 0 ((v₁) * 1 + (-v₁)) ⟨4, 0, [1]⟩ ⟨4, 0, [c₂ * ((((1 : K)) / (c₂)))]⟩ ∧
    XTCondQ (.XE (.TL)) (match (.XE (.TE 0) : XTMode) with | .XL => 0 | .XR => (v₁) * 1 + (-v₁) | .XE _ => 0) ((v₁ + 1) * 1 + (-v₁ - 1))
      (xtAddJ (.XE (.TE 0)) ⟨4, 0, [1]⟩ ⟨4, 0, [c₂ * ((((1 : K)) / (c₂)))]⟩) ⟨4, 1, [(1 : K)]⟩ ∧
    JPDivOK ⟨4, 0, [-(c₁ * ((((1 : K)) / (c₂))))]⟩ (xtAddJ (.XE (.TL)) (xtAddJ (.XE (.TE 0)) ⟨4, 0, [1]⟩ ⟨4, 0, [c₂ * ((((1 : K)) / (c₂)))]⟩) ⟨4, 1, [(1 : K)]⟩) ⟨3, 0, [(((-c₁)) / ((2 : K) * c₂)), ((c₁) / ((4 : K) * c₂)), (((-c₁)) / ((8 : K) * c₂))]⟩ ∧
    JPDivOK (jpMul ⟨4, 1, [(1 : K)]⟩ ⟨3, 0, [(((-c₁)) / ((2 : K) * c₂)), ((c₁) / ((4 : K) * c₂)), (((-c₁)) / ((8 : K) * c₂))]⟩) ⟨4, 0, [(((1 : K)) / (c₂))]⟩ ⟨2, 1, [(((-c₁)) / ((2 : K))), ((c₁) / ((4 : K)))]⟩ := by
  try generalize h__d1 : ((v₁ : K) + (1 : K)) = d__1 at *
  try generalize h__d2 : (((2 : K) * c₁ * (v₁ : K)) + ((2 : K) * c₁) - ((3 : K) * s)) = d__2 at *
  try generalize h__d3 : (((2 : K) * c₁ * (v₁ : K)) + ((2 : K) * c₁) - s) = d__3 at *
  try generalize h__d4 : (((3 : K) * c₁ * (v₁ : K)) + ((3 : K) * c₁) + ((2 : K) * s)) = d__4 at *
  try generalize h__d5 : (((4 : K) * c₁ * s * (v₁ : K)) + ((4 : K) * c₁ * s) + ((2 : K) * s) - (3 : K)) = d__5 at *
  try generalize h__d6 : (((4 : K) * s) + (3 : K)) = d__6 at *
  try generalize h__d7 : (((4 : K) * s) - (3 : K)) = d__7 at *
  try generalize h__d8 : (((6 : K) * c₁ * s * (v₁ : K)) + ((6 : K) * c₁ * s) + ((3 : K) * s) - (4 : K)) = d__8 at *
  try generalize h__d9 : (((6 : K) * c₁ * (v₁ : K)) + ((6 : K) * c₁) + ((7 : K) * s)) = d__9 at *
  try generalize h__d10 : (((6 : K) * c₁ * (v₁ : K)) + ((6 : K) * c₁) + s) = d__10 at *
  try generalize h__d11 : (((8 : K) * s) + (9 : K)) = d__11 at *
  try generalize h__d12 : (((8 : K) * s) - (9 : K)) = d__12 at *
  try generalize h__d13 : ((c₂ * (v₁ : K)) + c₂ + ((2 : K) * s)) = d__13 at *
  refine ⟨⟨by b1_om, by b1_om, by b1_om, by b1_zto, by b1_nz_goal (by norm_num : (2 : K) ≠ 0)⟩, ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (by norm_num : (2 : K) ≠ 0)⟩,
    ⟨by b1_om, by b1_nz_goal (by norm_num : (2 : K) ≠ 0), by b1_om, by b1_om, by b1_eq⟩,
    ⟨by b1_om, by b1_nz_goal (div_ne_zero ((by norm_num : (1 : K) ≠ 0)) (hc2)), by b1_om, by b1_om, by b1_eq⟩⟩

set_option linter.unusedVariables false in
private theorem c2b_eq1_M1_cond {K : Type u} [Field K] [CharZero K]
    (v₁ v₂ v₃ : ℤ) {c₁ c₂ s : K}
    (hc1 : c₁ ≠ 0) (hc2 : c₂ ≠ 0) (hs : s ≠ 0)
    (hv1 : 0 ≤ v₁)
    (hv2 : v₂ = v₁)
    (hv3 : v₃ = v₁ + 1)
    (hv_nz1 : ((v₁ : K) + (1 : K)) ≠ 0)
    (hs_nz1 : (((2 : K) * c₁ * (v₁ : K)) + ((2 : K) * c₁) - ((3 : K) * s)) ≠ 0)
    (hs_nz2 : (((2 : K) * c₁ * (v₁ : K)) + ((2 : K) * c₁) - s) ≠ 0)
    (hs_nz3 : (((3 : K) * c₁ * (v₁ : K)) + ((3 : K) * c₁) + ((2 : K) * s)) ≠ 0)
    (hs_nz4 : (((4 : K) * c₁ * s * (v₁ : K)) + ((4 : K) * c₁ * s) + ((2 : K) * s) - (3 : K)) ≠ 0)
    (hs_nz5 : (((4 : K) * s) + (3 : K)) ≠ 0)
    (hs_nz6 : (((4 : K) * s) - (3 : K)) ≠ 0)
    (hs_nz7 : (((6 : K) * c₁ * s * (v₁ : K)) + ((6 : K) * c₁ * s) + ((3 : K) * s) - (4 : K)) ≠ 0)
    (hs_nz8 : (((6 : K) * c₁ * (v₁ : K)) + ((6 : K) * c₁) + ((7 : K) * s)) ≠ 0)
    (hs_nz9 : (((6 : K) * c₁ * (v₁ : K)) + ((6 : K) * c₁) + s) ≠ 0)
    (hs_nz10 : (((8 : K) * s) + (9 : K)) ≠ 0)
    (hs_nz11 : (((8 : K) * s) - (9 : K)) ≠ 0)
    (hs_nz12 : ((c₂ * (v₁ : K)) + c₂ + ((2 : K) * s)) ≠ 0) :
    XTCondQ (.XE (.TE 0)) 0 ((v₁) * 1 + (-v₁)) ⟨4, 0, [1]⟩ ⟨4, 0, [c₂ * ((((2 : K)) / (c₂)))]⟩ ∧
    XTCondQ (.XE (.TL)) (match (.XE (.TE 0) : XTMode) with | .XL => 0 | .XR => (v₁) * 1 + (-v₁) | .XE _ => 0) ((v₁ + 1) * 1 + (-v₁ - 1))
      (xtAddJ (.XE (.TE 0)) ⟨4, 0, [1]⟩ ⟨4, 0, [c₂ * ((((2 : K)) / (c₂)))]⟩) ⟨4, 1, [(1 : K)]⟩ ∧
    JPDivOK ⟨4, 0, [-(c₁ * ((((2 : K)) / (c₂))))]⟩ (xtAddJ (.XE (.TL)) (xtAddJ (.XE (.TE 0)) ⟨4, 0, [1]⟩ ⟨4, 0, [c₂ * ((((2 : K)) / (c₂)))]⟩) ⟨4, 1, [(1 : K)]⟩) ⟨3, 0, [(((-(2 : K) * c₁)) / ((3 : K) * c₂)), ((((2 : K) * c₁)) / ((9 : K) * c₂)), (((-(2 : K) * c₁)) / ((27 : K) * c₂))]⟩ ∧
    JPDivOK (jpMul ⟨4, 1, [(1 : K)]⟩ ⟨3, 0, [(((-(2 : K) * c₁)) / ((3 : K) * c₂)), ((((2 : K) * c₁)) / ((9 : K) * c₂)), (((-(2 : K) * c₁)) / ((27 : K) * c₂))]⟩) ⟨4, 0, [(((2 : K)) / (c₂))]⟩ ⟨3, 1, [(((-c₁)) / ((3 : K))), ((c₁) / ((9 : K))), (((-c₁)) / ((27 : K)))]⟩ := by
  try generalize h__d1 : ((v₁ : K) + (1 : K)) = d__1 at *
  try generalize h__d2 : (((2 : K) * c₁ * (v₁ : K)) + ((2 : K) * c₁) - ((3 : K) * s)) = d__2 at *
  try generalize h__d3 : (((2 : K) * c₁ * (v₁ : K)) + ((2 : K) * c₁) - s) = d__3 at *
  try generalize h__d4 : (((3 : K) * c₁ * (v₁ : K)) + ((3 : K) * c₁) + ((2 : K) * s)) = d__4 at *
  try generalize h__d5 : (((4 : K) * c₁ * s * (v₁ : K)) + ((4 : K) * c₁ * s) + ((2 : K) * s) - (3 : K)) = d__5 at *
  try generalize h__d6 : (((4 : K) * s) + (3 : K)) = d__6 at *
  try generalize h__d7 : (((4 : K) * s) - (3 : K)) = d__7 at *
  try generalize h__d8 : (((6 : K) * c₁ * s * (v₁ : K)) + ((6 : K) * c₁ * s) + ((3 : K) * s) - (4 : K)) = d__8 at *
  try generalize h__d9 : (((6 : K) * c₁ * (v₁ : K)) + ((6 : K) * c₁) + ((7 : K) * s)) = d__9 at *
  try generalize h__d10 : (((6 : K) * c₁ * (v₁ : K)) + ((6 : K) * c₁) + s) = d__10 at *
  try generalize h__d11 : (((8 : K) * s) + (9 : K)) = d__11 at *
  try generalize h__d12 : (((8 : K) * s) - (9 : K)) = d__12 at *
  try generalize h__d13 : ((c₂ * (v₁ : K)) + c₂ + ((2 : K) * s)) = d__13 at *
  refine ⟨⟨by b1_om, by b1_om, by b1_om, by b1_zto, by b1_nz_goal (by norm_num : (3 : K) ≠ 0)⟩, ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (by norm_num : (3 : K) ≠ 0)⟩,
    ⟨by b1_om, by b1_nz_goal (by norm_num : (3 : K) ≠ 0), by b1_om, by b1_om, by b1_eq⟩,
    ⟨by b1_om, by b1_nz_goal (div_ne_zero ((by norm_num : (2 : K) ≠ 0)) (hc2)), by b1_om, by b1_om, by b1_eq⟩⟩

set_option linter.unusedVariables false in
private theorem c2b_eq1_M2_cond {K : Type u} [Field K] [CharZero K]
    (v₁ v₂ v₃ : ℤ) {c₁ c₂ s : K}
    (hc1 : c₁ ≠ 0) (hc2 : c₂ ≠ 0) (hs : s ≠ 0)
    (hv1 : 0 ≤ v₁)
    (hv2 : v₂ = v₁)
    (hv3 : v₃ = v₁ + 1)
    (hv_nz1 : ((v₁ : K) + (1 : K)) ≠ 0)
    (hs_nz1 : (((2 : K) * c₁ * (v₁ : K)) + ((2 : K) * c₁) - ((3 : K) * s)) ≠ 0)
    (hs_nz2 : (((2 : K) * c₁ * (v₁ : K)) + ((2 : K) * c₁) - s) ≠ 0)
    (hs_nz3 : (((3 : K) * c₁ * (v₁ : K)) + ((3 : K) * c₁) + ((2 : K) * s)) ≠ 0)
    (hs_nz4 : (((4 : K) * c₁ * s * (v₁ : K)) + ((4 : K) * c₁ * s) + ((2 : K) * s) - (3 : K)) ≠ 0)
    (hs_nz5 : (((4 : K) * s) + (3 : K)) ≠ 0)
    (hs_nz6 : (((4 : K) * s) - (3 : K)) ≠ 0)
    (hs_nz7 : (((6 : K) * c₁ * s * (v₁ : K)) + ((6 : K) * c₁ * s) + ((3 : K) * s) - (4 : K)) ≠ 0)
    (hs_nz8 : (((6 : K) * c₁ * (v₁ : K)) + ((6 : K) * c₁) + ((7 : K) * s)) ≠ 0)
    (hs_nz9 : (((6 : K) * c₁ * (v₁ : K)) + ((6 : K) * c₁) + s) ≠ 0)
    (hs_nz10 : (((8 : K) * s) + (9 : K)) ≠ 0)
    (hs_nz11 : (((8 : K) * s) - (9 : K)) ≠ 0)
    (hs_nz12 : ((c₂ * (v₁ : K)) + c₂ + ((2 : K) * s)) ≠ 0) :
    XTCondQ (.XE (.TE 0)) 0 ((v₁) * 1 + (-v₁)) ⟨4, 0, [1]⟩ ⟨4, 0, [c₂ * ((((1 : K)) / (c₂)))]⟩ ∧
    XTCondQ (.XE (.TL)) (match (.XE (.TE 0) : XTMode) with | .XL => 0 | .XR => (v₁) * 1 + (-v₁) | .XE _ => 0) ((v₁ + 1) * 1 + (-v₁ - 1))
      (xtAddJ (.XE (.TE 0)) ⟨4, 0, [1]⟩ ⟨4, 0, [c₂ * ((((1 : K)) / (c₂)))]⟩) ⟨4, 1, [((2 : K) * s)]⟩ ∧
    JPDivOK ⟨4, 0, [-(c₁ * ((((1 : K)) / (c₂))))]⟩ (xtAddJ (.XE (.TL)) (xtAddJ (.XE (.TE 0)) ⟨4, 0, [1]⟩ ⟨4, 0, [c₂ * ((((1 : K)) / (c₂)))]⟩) ⟨4, 1, [((2 : K) * s)]⟩) ⟨3, 0, [(((-c₁)) / ((2 : K) * c₂)), (((c₁ * s)) / ((2 : K) * c₂)), (((-c₁ * s * s)) / ((2 : K) * c₂))]⟩ ∧
    JPDivOK (jpMul ⟨4, 1, [((2 : K) * s)]⟩ ⟨3, 0, [(((-c₁)) / ((2 : K) * c₂)), (((c₁ * s)) / ((2 : K) * c₂)), (((-c₁ * s * s)) / ((2 : K) * c₂))]⟩) ⟨4, 0, [(((1 : K)) / (c₂))]⟩ ⟨3, 1, [(-c₁ * s), (c₁ * s * s), (-c₁ * s * s * s)]⟩ := by
  try generalize h__d1 : ((v₁ : K) + (1 : K)) = d__1 at *
  try generalize h__d2 : (((2 : K) * c₁ * (v₁ : K)) + ((2 : K) * c₁) - ((3 : K) * s)) = d__2 at *
  try generalize h__d3 : (((2 : K) * c₁ * (v₁ : K)) + ((2 : K) * c₁) - s) = d__3 at *
  try generalize h__d4 : (((3 : K) * c₁ * (v₁ : K)) + ((3 : K) * c₁) + ((2 : K) * s)) = d__4 at *
  try generalize h__d5 : (((4 : K) * c₁ * s * (v₁ : K)) + ((4 : K) * c₁ * s) + ((2 : K) * s) - (3 : K)) = d__5 at *
  try generalize h__d6 : (((4 : K) * s) + (3 : K)) = d__6 at *
  try generalize h__d7 : (((4 : K) * s) - (3 : K)) = d__7 at *
  try generalize h__d8 : (((6 : K) * c₁ * s * (v₁ : K)) + ((6 : K) * c₁ * s) + ((3 : K) * s) - (4 : K)) = d__8 at *
  try generalize h__d9 : (((6 : K) * c₁ * (v₁ : K)) + ((6 : K) * c₁) + ((7 : K) * s)) = d__9 at *
  try generalize h__d10 : (((6 : K) * c₁ * (v₁ : K)) + ((6 : K) * c₁) + s) = d__10 at *
  try generalize h__d11 : (((8 : K) * s) + (9 : K)) = d__11 at *
  try generalize h__d12 : (((8 : K) * s) - (9 : K)) = d__12 at *
  try generalize h__d13 : ((c₂ * (v₁ : K)) + c₂ + ((2 : K) * s)) = d__13 at *
  refine ⟨⟨by b1_om, by b1_om, by b1_om, by b1_zto, by b1_nz_goal (by norm_num : (2 : K) ≠ 0)⟩, ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (by norm_num : (2 : K) ≠ 0)⟩,
    ⟨by b1_om, by b1_nz_goal (by norm_num : (2 : K) ≠ 0), by b1_om, by b1_om, by b1_eq⟩,
    ⟨by b1_om, by b1_nz_goal (div_ne_zero ((by norm_num : (1 : K) ≠ 0)) (hc2)), by b1_om, by b1_om, by b1_eq⟩⟩

set_option linter.unusedVariables false in
private theorem c2b_eq1_M3_cond {K : Type u} [Field K] [CharZero K]
    (v₁ v₂ v₃ : ℤ) {c₁ c₂ s : K}
    (hc1 : c₁ ≠ 0) (hc2 : c₂ ≠ 0) (hs : s ≠ 0)
    (hv1 : 0 ≤ v₁)
    (hv2 : v₂ = v₁)
    (hv3 : v₃ = v₁ + 1)
    (hv_nz1 : ((v₁ : K) + (1 : K)) ≠ 0)
    (hs_nz1 : (((2 : K) * c₁ * (v₁ : K)) + ((2 : K) * c₁) - ((3 : K) * s)) ≠ 0)
    (hs_nz2 : (((2 : K) * c₁ * (v₁ : K)) + ((2 : K) * c₁) - s) ≠ 0)
    (hs_nz3 : (((3 : K) * c₁ * (v₁ : K)) + ((3 : K) * c₁) + ((2 : K) * s)) ≠ 0)
    (hs_nz4 : (((4 : K) * c₁ * s * (v₁ : K)) + ((4 : K) * c₁ * s) + ((2 : K) * s) - (3 : K)) ≠ 0)
    (hs_nz5 : (((4 : K) * s) + (3 : K)) ≠ 0)
    (hs_nz6 : (((4 : K) * s) - (3 : K)) ≠ 0)
    (hs_nz7 : (((6 : K) * c₁ * s * (v₁ : K)) + ((6 : K) * c₁ * s) + ((3 : K) * s) - (4 : K)) ≠ 0)
    (hs_nz8 : (((6 : K) * c₁ * (v₁ : K)) + ((6 : K) * c₁) + ((7 : K) * s)) ≠ 0)
    (hs_nz9 : (((6 : K) * c₁ * (v₁ : K)) + ((6 : K) * c₁) + s) ≠ 0)
    (hs_nz10 : (((8 : K) * s) + (9 : K)) ≠ 0)
    (hs_nz11 : (((8 : K) * s) - (9 : K)) ≠ 0)
    (hs_nz12 : ((c₂ * (v₁ : K)) + c₂ + ((2 : K) * s)) ≠ 0) :
    XTCondQ (.XE (.TE 0)) 0 ((v₁) * 1 + (-v₁)) ⟨4, 0, [1]⟩ ⟨4, 0, [c₂ * ((((3 : K)) / (c₂)))]⟩ ∧
    XTCondQ (.XE (.TL)) (match (.XE (.TE 0) : XTMode) with | .XL => 0 | .XR => (v₁) * 1 + (-v₁) | .XE _ => 0) ((v₁ + 1) * 1 + (-v₁ - 1))
      (xtAddJ (.XE (.TE 0)) ⟨4, 0, [1]⟩ ⟨4, 0, [c₂ * ((((3 : K)) / (c₂)))]⟩) ⟨4, 1, [(1 : K)]⟩ ∧
    JPDivOK ⟨4, 0, [-(c₁ * ((((3 : K)) / (c₂))))]⟩ (xtAddJ (.XE (.TL)) (xtAddJ (.XE (.TE 0)) ⟨4, 0, [1]⟩ ⟨4, 0, [c₂ * ((((3 : K)) / (c₂)))]⟩) ⟨4, 1, [(1 : K)]⟩) ⟨2, 0, [(((-(3 : K) * c₁)) / ((4 : K) * c₂)), ((((3 : K) * c₁)) / ((16 : K) * c₂))]⟩ ∧
    JPDivOK (jpMul ⟨4, 1, [(1 : K)]⟩ ⟨2, 0, [(((-(3 : K) * c₁)) / ((4 : K) * c₂)), ((((3 : K) * c₁)) / ((16 : K) * c₂))]⟩) ⟨4, 0, [(((3 : K)) / (c₂))]⟩ ⟨2, 1, [(((-c₁)) / ((4 : K))), ((c₁) / ((16 : K)))]⟩ := by
  try generalize h__d1 : ((v₁ : K) + (1 : K)) = d__1 at *
  try generalize h__d2 : (((2 : K) * c₁ * (v₁ : K)) + ((2 : K) * c₁) - ((3 : K) * s)) = d__2 at *
  try generalize h__d3 : (((2 : K) * c₁ * (v₁ : K)) + ((2 : K) * c₁) - s) = d__3 at *
  try generalize h__d4 : (((3 : K) * c₁ * (v₁ : K)) + ((3 : K) * c₁) + ((2 : K) * s)) = d__4 at *
  try generalize h__d5 : (((4 : K) * c₁ * s * (v₁ : K)) + ((4 : K) * c₁ * s) + ((2 : K) * s) - (3 : K)) = d__5 at *
  try generalize h__d6 : (((4 : K) * s) + (3 : K)) = d__6 at *
  try generalize h__d7 : (((4 : K) * s) - (3 : K)) = d__7 at *
  try generalize h__d8 : (((6 : K) * c₁ * s * (v₁ : K)) + ((6 : K) * c₁ * s) + ((3 : K) * s) - (4 : K)) = d__8 at *
  try generalize h__d9 : (((6 : K) * c₁ * (v₁ : K)) + ((6 : K) * c₁) + ((7 : K) * s)) = d__9 at *
  try generalize h__d10 : (((6 : K) * c₁ * (v₁ : K)) + ((6 : K) * c₁) + s) = d__10 at *
  try generalize h__d11 : (((8 : K) * s) + (9 : K)) = d__11 at *
  try generalize h__d12 : (((8 : K) * s) - (9 : K)) = d__12 at *
  try generalize h__d13 : ((c₂ * (v₁ : K)) + c₂ + ((2 : K) * s)) = d__13 at *
  refine ⟨⟨by b1_om, by b1_om, by b1_om, by b1_zto, by b1_nz_goal (by norm_num : (4 : K) ≠ 0)⟩, ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (by norm_num : (4 : K) ≠ 0)⟩,
    ⟨by b1_om, by b1_nz_goal (by norm_num : (4 : K) ≠ 0), by b1_om, by b1_om, by b1_eq⟩,
    ⟨by b1_om, by b1_nz_goal (div_ne_zero ((by norm_num : (3 : K) ≠ 0)) (hc2)), by b1_om, by b1_om, by b1_eq⟩⟩

set_option linter.unusedVariables false in
private theorem c2b_eq1_M4_cond {K : Type u} [Field K] [CharZero K]
    (v₁ v₂ v₃ : ℤ) {c₁ c₂ s : K}
    (hc1 : c₁ ≠ 0) (hc2 : c₂ ≠ 0) (hs : s ≠ 0)
    (hv1 : 0 ≤ v₁)
    (hv2 : v₂ = v₁)
    (hv3 : v₃ = v₁ + 1)
    (hv_nz1 : ((v₁ : K) + (1 : K)) ≠ 0)
    (hs_nz1 : (((2 : K) * c₁ * (v₁ : K)) + ((2 : K) * c₁) - ((3 : K) * s)) ≠ 0)
    (hs_nz2 : (((2 : K) * c₁ * (v₁ : K)) + ((2 : K) * c₁) - s) ≠ 0)
    (hs_nz3 : (((3 : K) * c₁ * (v₁ : K)) + ((3 : K) * c₁) + ((2 : K) * s)) ≠ 0)
    (hs_nz4 : (((4 : K) * c₁ * s * (v₁ : K)) + ((4 : K) * c₁ * s) + ((2 : K) * s) - (3 : K)) ≠ 0)
    (hs_nz5 : (((4 : K) * s) + (3 : K)) ≠ 0)
    (hs_nz6 : (((4 : K) * s) - (3 : K)) ≠ 0)
    (hs_nz7 : (((6 : K) * c₁ * s * (v₁ : K)) + ((6 : K) * c₁ * s) + ((3 : K) * s) - (4 : K)) ≠ 0)
    (hs_nz8 : (((6 : K) * c₁ * (v₁ : K)) + ((6 : K) * c₁) + ((7 : K) * s)) ≠ 0)
    (hs_nz9 : (((6 : K) * c₁ * (v₁ : K)) + ((6 : K) * c₁) + s) ≠ 0)
    (hs_nz10 : (((8 : K) * s) + (9 : K)) ≠ 0)
    (hs_nz11 : (((8 : K) * s) - (9 : K)) ≠ 0)
    (hs_nz12 : ((c₂ * (v₁ : K)) + c₂ + ((2 : K) * s)) ≠ 0) :
    XTCondQ (.XE (.TE 0)) 0 ((v₁) * 1 + (-v₁)) ⟨4, 0, [1]⟩ ⟨4, 0, [c₂ * ((((1 : K)) / (c₂)))]⟩ ∧
    XTCondQ (.XE (.TL)) (match (.XE (.TE 0) : XTMode) with | .XL => 0 | .XR => (v₁) * 1 + (-v₁) | .XE _ => 0) ((v₁ + 1) * 1 + (-v₁ - 1))
      (xtAddJ (.XE (.TE 0)) ⟨4, 0, [1]⟩ ⟨4, 0, [c₂ * ((((1 : K)) / (c₂)))]⟩) ⟨4, 1, [(3 : K)]⟩ ∧
    JPDivOK ⟨4, 0, [-(c₁ * ((((1 : K)) / (c₂))))]⟩ (xtAddJ (.XE (.TL)) (xtAddJ (.XE (.TE 0)) ⟨4, 0, [1]⟩ ⟨4, 0, [c₂ * ((((1 : K)) / (c₂)))]⟩) ⟨4, 1, [(3 : K)]⟩) ⟨2, 0, [(((-c₁)) / ((2 : K) * c₂)), ((((3 : K) * c₁)) / ((4 : K) * c₂))]⟩ ∧
    JPDivOK (jpMul ⟨4, 1, [(3 : K)]⟩ ⟨2, 0, [(((-c₁)) / ((2 : K) * c₂)), ((((3 : K) * c₁)) / ((4 : K) * c₂))]⟩) ⟨4, 0, [(((1 : K)) / (c₂))]⟩ ⟨2, 1, [(((-(3 : K) * c₁)) / ((2 : K))), ((((9 : K) * c₁)) / ((4 : K)))]⟩ := by
  try generalize h__d1 : ((v₁ : K) + (1 : K)) = d__1 at *
  try generalize h__d2 : (((2 : K) * c₁ * (v₁ : K)) + ((2 : K) * c₁) - ((3 : K) * s)) = d__2 at *
  try generalize h__d3 : (((2 : K) * c₁ * (v₁ : K)) + ((2 : K) * c₁) - s) = d__3 at *
  try generalize h__d4 : (((3 : K) * c₁ * (v₁ : K)) + ((3 : K) * c₁) + ((2 : K) * s)) = d__4 at *
  try generalize h__d5 : (((4 : K) * c₁ * s * (v₁ : K)) + ((4 : K) * c₁ * s) + ((2 : K) * s) - (3 : K)) = d__5 at *
  try generalize h__d6 : (((4 : K) * s) + (3 : K)) = d__6 at *
  try generalize h__d7 : (((4 : K) * s) - (3 : K)) = d__7 at *
  try generalize h__d8 : (((6 : K) * c₁ * s * (v₁ : K)) + ((6 : K) * c₁ * s) + ((3 : K) * s) - (4 : K)) = d__8 at *
  try generalize h__d9 : (((6 : K) * c₁ * (v₁ : K)) + ((6 : K) * c₁) + ((7 : K) * s)) = d__9 at *
  try generalize h__d10 : (((6 : K) * c₁ * (v₁ : K)) + ((6 : K) * c₁) + s) = d__10 at *
  try generalize h__d11 : (((8 : K) * s) + (9 : K)) = d__11 at *
  try generalize h__d12 : (((8 : K) * s) - (9 : K)) = d__12 at *
  try generalize h__d13 : ((c₂ * (v₁ : K)) + c₂ + ((2 : K) * s)) = d__13 at *
  refine ⟨⟨by b1_om, by b1_om, by b1_om, by b1_zto, by b1_nz_goal (by norm_num : (2 : K) ≠ 0)⟩, ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (by norm_num : (2 : K) ≠ 0)⟩,
    ⟨by b1_om, by b1_nz_goal (by norm_num : (2 : K) ≠ 0), by b1_om, by b1_om, by b1_eq⟩,
    ⟨by b1_om, by b1_nz_goal (div_ne_zero ((by norm_num : (1 : K) ≠ 0)) (hc2)), by b1_om, by b1_om, by b1_eq⟩⟩

set_option linter.unusedVariables false in
private theorem c2b_eq1_M5_cond {K : Type u} [Field K] [CharZero K]
    (v₁ v₂ v₃ : ℤ) {c₁ c₂ s : K}
    (hc1 : c₁ ≠ 0) (hc2 : c₂ ≠ 0) (hs : s ≠ 0)
    (hv1 : 0 ≤ v₁)
    (hv2 : v₂ = v₁)
    (hv3 : v₃ = v₁ + 1)
    (hv_nz1 : ((v₁ : K) + (1 : K)) ≠ 0)
    (hs_nz1 : (((2 : K) * c₁ * (v₁ : K)) + ((2 : K) * c₁) - ((3 : K) * s)) ≠ 0)
    (hs_nz2 : (((2 : K) * c₁ * (v₁ : K)) + ((2 : K) * c₁) - s) ≠ 0)
    (hs_nz3 : (((3 : K) * c₁ * (v₁ : K)) + ((3 : K) * c₁) + ((2 : K) * s)) ≠ 0)
    (hs_nz4 : (((4 : K) * c₁ * s * (v₁ : K)) + ((4 : K) * c₁ * s) + ((2 : K) * s) - (3 : K)) ≠ 0)
    (hs_nz5 : (((4 : K) * s) + (3 : K)) ≠ 0)
    (hs_nz6 : (((4 : K) * s) - (3 : K)) ≠ 0)
    (hs_nz7 : (((6 : K) * c₁ * s * (v₁ : K)) + ((6 : K) * c₁ * s) + ((3 : K) * s) - (4 : K)) ≠ 0)
    (hs_nz8 : (((6 : K) * c₁ * (v₁ : K)) + ((6 : K) * c₁) + ((7 : K) * s)) ≠ 0)
    (hs_nz9 : (((6 : K) * c₁ * (v₁ : K)) + ((6 : K) * c₁) + s) ≠ 0)
    (hs_nz10 : (((8 : K) * s) + (9 : K)) ≠ 0)
    (hs_nz11 : (((8 : K) * s) - (9 : K)) ≠ 0)
    (hs_nz12 : ((c₂ * (v₁ : K)) + c₂ + ((2 : K) * s)) ≠ 0) :
    XTCondQ (.XL) 0 ((v₁) * 1 + 1) ⟨4, 0, [1]⟩ ⟨4, 0, [c₂ * (((((2 : K) * s)) / (c₂)))]⟩ ∧
    XTCondQ (.XL) (match (.XL : XTMode) with | .XL => 0 | .XR => (v₁) * 1 + 1 | .XE _ => 0) ((v₁ + 1) * 1 + 0)
      (xtAddJ (.XL) ⟨4, 0, [1]⟩ ⟨4, 0, [c₂ * (((((2 : K) * s)) / (c₂)))]⟩) ⟨4, 1, [(3 : K)]⟩ ∧
    JPDivOK ⟨4, 0, [-(c₁ * (((((2 : K) * s)) / (c₂))))]⟩ (xtAddJ (.XL) (xtAddJ (.XL) ⟨4, 0, [1]⟩ ⟨4, 0, [c₂ * (((((2 : K) * s)) / (c₂)))]⟩) ⟨4, 1, [(3 : K)]⟩) ⟨2, 0, [(((-(2 : K) * c₁ * s)) / (c₂))]⟩ ∧
    JPDivOK (jpMul ⟨4, 1, [(3 : K)]⟩ ⟨2, 0, [(((-(2 : K) * c₁ * s)) / (c₂))]⟩) ⟨4, 0, [((((2 : K) * s)) / (c₂))]⟩ ⟨2, 1, [(-(3 : K) * c₁)]⟩ := by
  try generalize h__d1 : ((v₁ : K) + (1 : K)) = d__1 at *
  try generalize h__d2 : (((2 : K) * c₁ * (v₁ : K)) + ((2 : K) * c₁) - ((3 : K) * s)) = d__2 at *
  try generalize h__d3 : (((2 : K) * c₁ * (v₁ : K)) + ((2 : K) * c₁) - s) = d__3 at *
  try generalize h__d4 : (((3 : K) * c₁ * (v₁ : K)) + ((3 : K) * c₁) + ((2 : K) * s)) = d__4 at *
  try generalize h__d5 : (((4 : K) * c₁ * s * (v₁ : K)) + ((4 : K) * c₁ * s) + ((2 : K) * s) - (3 : K)) = d__5 at *
  try generalize h__d6 : (((4 : K) * s) + (3 : K)) = d__6 at *
  try generalize h__d7 : (((4 : K) * s) - (3 : K)) = d__7 at *
  try generalize h__d8 : (((6 : K) * c₁ * s * (v₁ : K)) + ((6 : K) * c₁ * s) + ((3 : K) * s) - (4 : K)) = d__8 at *
  try generalize h__d9 : (((6 : K) * c₁ * (v₁ : K)) + ((6 : K) * c₁) + ((7 : K) * s)) = d__9 at *
  try generalize h__d10 : (((6 : K) * c₁ * (v₁ : K)) + ((6 : K) * c₁) + s) = d__10 at *
  try generalize h__d11 : (((8 : K) * s) + (9 : K)) = d__11 at *
  try generalize h__d12 : (((8 : K) * s) - (9 : K)) = d__12 at *
  try generalize h__d13 : ((c₂ * (v₁ : K)) + c₂ + ((2 : K) * s)) = d__13 at *
  refine ⟨(by b1_om), (by b1_om),
    ⟨by b1_om, by b1_nz_goal (by norm_num : (1 : K) ≠ 0), by b1_om, by b1_om, by b1_eq⟩,
    ⟨by b1_om, by b1_nz_goal (div_ne_zero ((by have h_fac : ((2 : K) * s) = (2 : K) * s := (by ring); rw [h_fac]; exact mul_ne_zero ((by norm_num : (2 : K) ≠ 0)) hs : ((2 : K) * s) ≠ 0)) (hc2)), by b1_om, by b1_om, by b1_eq⟩⟩

set_option linter.unusedVariables false in
set_option maxHeartbeats 2400000 in
private theorem c2b_eq1_L0_cond {K : Type u} [Field K] [CharZero K]
    (v₁ v₂ v₃ : ℤ) {c₁ c₂ s : K}
    (hc1 : c₁ ≠ 0) (hc2 : c₂ ≠ 0) (hs : s ≠ 0)
    (hv1 : 0 ≤ v₁)
    (hv2 : v₂ = v₁)
    (hv3 : v₃ = v₁ + 1)
    (hv_nz1 : ((v₁ : K) + (1 : K)) ≠ 0)
    (hs_nz1 : (((2 : K) * c₁ * (v₁ : K)) + ((2 : K) * c₁) - ((3 : K) * s)) ≠ 0)
    (hs_nz2 : (((2 : K) * c₁ * (v₁ : K)) + ((2 : K) * c₁) - s) ≠ 0)
    (hs_nz3 : (((3 : K) * c₁ * (v₁ : K)) + ((3 : K) * c₁) + ((2 : K) * s)) ≠ 0)
    (hs_nz4 : (((4 : K) * c₁ * s * (v₁ : K)) + ((4 : K) * c₁ * s) + ((2 : K) * s) - (3 : K)) ≠ 0)
    (hs_nz5 : (((4 : K) * s) + (3 : K)) ≠ 0)
    (hs_nz6 : (((4 : K) * s) - (3 : K)) ≠ 0)
    (hs_nz7 : (((6 : K) * c₁ * s * (v₁ : K)) + ((6 : K) * c₁ * s) + ((3 : K) * s) - (4 : K)) ≠ 0)
    (hs_nz8 : (((6 : K) * c₁ * (v₁ : K)) + ((6 : K) * c₁) + ((7 : K) * s)) ≠ 0)
    (hs_nz9 : (((6 : K) * c₁ * (v₁ : K)) + ((6 : K) * c₁) + s) ≠ 0)
    (hs_nz10 : (((8 : K) * s) + (9 : K)) ≠ 0)
    (hs_nz11 : (((8 : K) * s) - (9 : K)) ≠ 0)
    (hs_nz12 : ((c₂ * (v₁ : K)) + c₂ + ((2 : K) * s)) ≠ 0) :
    B1StepStgCond ⟨.XE (.TL), .XR, .XE (.TL), .XL, .XL, .XE (.TR), .XL, .XE (.TL), .XR, .XE (.TE 0), .XE (.TE 1), .XL, .XE (.TE 0), .XL, .XL, .XL⟩ (v₁) (v₁) (v₁ + 1) c₁ c₂
      ⟨(-v₁ - 1), 0, (-v₁), 0⟩ ⟨(-v₁ - 1), 0, (-v₁), 0⟩ ⟨(-v₁ - 1), 0, (-v₁), 0⟩
      ⟨⟨4, 1, [(1 : K)]⟩, ⟨2, 1, [(((-c₁)) / ((2 : K))), ((c₁) / ((4 : K)))]⟩, ⟨4, 0, [(((1 : K)) / (c₂))]⟩, ⟨3, 0, [(((-c₁)) / ((2 : K) * c₂)), ((c₁) / ((4 : K) * c₂)), (((-c₁)) / ((8 : K) * c₂))]⟩⟩
      ⟨⟨4, 1, [(1 : K)]⟩, ⟨3, 1, [(((-c₁)) / ((3 : K))), ((c₁) / ((9 : K))), (((-c₁)) / ((27 : K)))]⟩, ⟨4, 0, [(((2 : K)) / (c₂))]⟩, ⟨3, 0, [(((-(2 : K) * c₁)) / ((3 : K) * c₂)), ((((2 : K) * c₁)) / ((9 : K) * c₂)), (((-(2 : K) * c₁)) / ((27 : K) * c₂))]⟩⟩
      ⟨⟨4, 1, [((2 : K) * s)]⟩, ⟨3, 1, [(-c₁ * s), (c₁ * s * s), (-c₁ * s * s * s)]⟩, ⟨4, 0, [(((1 : K)) / (c₂))]⟩, ⟨3, 0, [(((-c₁)) / ((2 : K) * c₂)), (((c₁ * s)) / ((2 : K) * c₂)), (((-c₁ * s * s)) / ((2 : K) * c₂))]⟩⟩
      ⟨(-v₂ - 1), (v₁ - 2 * v₂ + v₃ - 1), (-v₂), (v₁ - 2 * v₂ + v₃ - 1)⟩ ⟨(-2 * v₁ + v₂ - 1), (v₁ + 1), (-2 * v₁ - 1), (v₁ - v₂)⟩ ⟨(-2 * v₁ + 2 * v₂ - v₃), (-v₁ + 2 * v₂ - v₃ + 1), (-2 * v₁ + v₂), (-v₁ + v₂)⟩
      ⟨⟨3, 1, [(((-c₁)) / ((2 : K) * c₂)), ((c₁) / ((4 : K) * c₂)), (((-c₁)) / ((8 : K) * c₂))]⟩,
       ⟨3, 1, [(((-(2 : K) * c₁)) / ((3 : K) * c₂)), ((((2 : K) * c₁)) / ((9 : K) * c₂)), (((-(2 : K) * c₁)) / ((27 : K) * c₂))]⟩,
       ⟨3, 1, [(((-c₁ * s)) / (c₂)), (((c₁ * s * s)) / (c₂)), (((-c₁ * s * s * s)) / (c₂))]⟩,
       ⟨2, 2, [(1 : K)]⟩,
       ⟨2, 1, [((((2 : K) * s)) / (c₂)), (((-(2 : K) * c₁ * s)) / (c₂))]⟩,
       ⟨3, 1, [(((-c₁)) / (c₂ * c₂)), (((c₁ * s)) / (c₂ * c₂)), (((-c₁ * s * s)) / (c₂ * c₂))]⟩,
       ⟨3, 0, [(((-c₁)) / ((2 : K) * c₂ * c₂)), ((((2 : K) * c₁ * c₁ + c₁)) / ((4 : K) * c₂ * c₂)), (((-(4 : K) * c₁ * c₁ * s - (2 : K) * c₁ * c₁ - c₁)) / ((8 : K) * c₂ * c₂))]⟩,
       ⟨3, 0, [(((c₁ * c₁)) / ((3 : K) * c₂ * c₂)), (((-(3 : K) * c₁ * c₁ * s - c₁ * c₁)) / ((9 : K) * c₂ * c₂)), ((((9 : K) * c₁ * c₁ * s * s + (3 : K) * c₁ * c₁ * s + c₁ * c₁)) / ((27 : K) * c₂ * c₂))]⟩,
       ⟨3, 3, [(((-c₁ * s)) / (c₂)), (((c₁ * s)) / ((2 : K) * c₂)), (((-c₁ * s)) / ((4 : K) * c₂))]⟩,
       ⟨2, 1, [(((-c₁ * c₁ * c₁ * s)) / ((3 : K) * c₂ * c₂ * c₂)), ((((6 : K) * c₁ * c₁ * c₁ * s * s + (5 : K) * c₁ * c₁ * c₁ * s)) / ((18 : K) * c₂ * c₂ * c₂))]⟩,
       ⟨2, 2, [(((-c₁ * c₁ * c₁)) / ((6 : K) * c₂ * c₂)), ((((6 : K) * c₁ * c₁ * c₁ * s + (5 : K) * c₁ * c₁ * c₁)) / ((36 : K) * c₂ * c₂))]⟩,
       ⟨3, 3, [((((2 : K) * c₁ * c₁ * s)) / ((3 : K) * c₂)), (((-(6 : K) * c₁ * c₁ * s * s - (2 : K) * c₁ * c₁ * s)) / ((9 : K) * c₂)), ((((18 : K) * c₁ * c₁ * s * s * s + (6 : K) * c₁ * c₁ * s * s + (2 : K) * c₁ * c₁ * s)) / ((27 : K) * c₂))]⟩,
       ⟨3, 2, [(((-c₁ * c₁ * s)) / ((3 : K) * c₂)), (((-(6 : K) * c₁ * c₁ * c₁ * s + (5 : K) * c₁ * c₁ * s)) / ((18 : K) * c₂)), ((((36 : K) * c₁ * c₁ * c₁ * s * s + (30 : K) * c₁ * c₁ * c₁ * s - (19 : K) * c₁ * c₁ * s)) / ((108 : K) * c₂))]⟩,
       ⟨3, 3, [(((-c₁ * c₁ * c₁ * s)) / ((3 : K) * c₂ * c₂ * c₂)), ((((6 : K) * c₁ * c₁ * c₁ * s * s + (5 : K) * c₁ * c₁ * c₁ * s)) / ((18 : K) * c₂ * c₂ * c₂)), (((-(36 : K) * c₁ * c₁ * c₁ * s * s * s - (30 : K) * c₁ * c₁ * c₁ * s * s - (19 : K) * c₁ * c₁ * c₁ * s)) / ((108 : K) * c₂ * c₂ * c₂))]⟩,
       ⟨2, 2, [(((-c₁)) / ((2 : K))), ((c₁) / ((4 : K)))]⟩,
       ⟨2, 1, [(((-c₁ * s)) / (c₂)), (((c₁ * s)) / ((2 : K) * c₂))]⟩,
       ⟨3, -1, [(((-c₂ * c₂)) / (c₁)), (((-c₁ * c₂ * c₂ - c₂ * c₂ * s)) / (c₁))]⟩,
       ⟨3, 0, [(((-(2 : K) * c₁)) / ((3 : K))), ((((6 : K) * c₁ * s - c₁)) / ((9 : K))), (((-(18 : K) * c₁ * s * s + (3 : K) * c₁ * s + c₁)) / ((27 : K)))]⟩,
       ⟨2, 0, [(1 : K), (-c₁)]⟩,
       ⟨3, 0, [(1 : K), c₁, (-c₁ * s)]⟩,
       ⟨3, 0, [(1 : K), (-c₁), (c₁ * s)]⟩,
       ⟨2, 0, [c₁, (-(v₁ : K) * c₁ * c₁)]⟩,
       ⟨2, 0, [c₂, (-(v₁ : K) * c₁ * c₂)]⟩,
       ⟨1, 0, [(1 : K)]⟩,
       ⟨3, 0, [c₁, ((v₁ : K) * c₁ * c₁), ((((v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ - (v₁ : K) * c₁ * c₁ * c₁ - (2 : K) * (v₁ : K) * c₁ * c₁ * s)) / ((2 : K)))]⟩,
       ⟨3, 0, [c₂, ((v₁ : K) * c₁ * c₂), ((((v₁ : K) * (v₁ : K) * c₁ * c₁ * c₂ - (v₁ : K) * c₁ * c₁ * c₂ - (2 : K) * (v₁ : K) * c₁ * c₂ * s)) / ((2 : K)))]⟩,
       ⟨1, 0, [(1 : K)]⟩,
       ⟨3, 0, [c₁, (-(v₁ : K) * c₁ * c₁), ((((v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ - (v₁ : K) * c₁ * c₁ * c₁ + (2 : K) * (v₁ : K) * c₁ * c₁ * s)) / ((2 : K)))]⟩,
       ⟨3, 0, [c₂, (-(v₁ : K) * c₁ * c₂), ((((v₁ : K) * (v₁ : K) * c₁ * c₁ * c₂ - (v₁ : K) * c₁ * c₁ * c₂ + (2 : K) * (v₁ : K) * c₁ * c₂ * s)) / ((2 : K)))]⟩,
       ⟨2, 0, [(1 : K), (-(v₁ : K) * c₁ - c₁)]⟩,
       ⟨2, 1, [((((2 : K) * c₁ * s)) / (c₂)), (((-(2 : K) * (v₁ : K) * c₁ * c₁ * s - (2 : K) * c₁ * c₁ * s)) / (c₂))]⟩,
       ⟨2, 1, [((2 : K) * s), (-(2 : K) * (v₁ : K) * c₁ * s - (2 : K) * c₁ * s + (1 : K))]⟩,
       ⟨2, 2, [((((2 : K) * c₁ * s * s)) / (c₂)), (((-(2 : K) * (v₁ : K) * c₁ * c₁ * s * s - (2 : K) * c₁ * c₁ * s * s - c₁ * s * s + c₁ * s)) / (c₂))]⟩,
       ⟨3, 1, [(((-c₁ * c₁)) / (c₂ * c₂)), (((-(v₁ : K) * c₁ * c₁ * c₁ + c₁ * c₁ * s)) / (c₂ * c₂)), (((-(v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ + (v₁ : K) * c₁ * c₁ * c₁ * c₁ + (4 : K) * (v₁ : K) * c₁ * c₁ * c₁ * s - (2 : K) * c₁ * c₁ * s * s)) / ((2 : K) * c₂ * c₂))]⟩,
       ⟨3, 1, [(((-c₁)) / (c₂)), (((-(v₁ : K) * c₁ * c₁ + c₁ * s)) / (c₂)), (((-(v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ + (v₁ : K) * c₁ * c₁ * c₁ + (4 : K) * (v₁ : K) * c₁ * c₁ * s - (2 : K) * c₁ * s * s)) / ((2 : K) * c₂))]⟩,
       ⟨2, 0, [(((c₁ * c₁)) / ((3 : K) * c₂ * c₂)), (((-(3 : K) * (v₁ : K) * c₁ * c₁ * c₁ - (3 : K) * c₁ * c₁ * c₁ - (3 : K) * c₁ * c₁ * s - c₁ * c₁)) / ((9 : K) * c₂ * c₂))]⟩,
       ⟨3, 0, [(((-c₁ * c₁ * c₁)) / ((6 : K) * c₂ * c₂ * c₂)), ((((6 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ + (6 : K) * c₁ * c₁ * c₁ * c₁ + (6 : K) * c₁ * c₁ * c₁ * s + (5 : K) * c₁ * c₁ * c₁)) / ((36 : K) * c₂ * c₂ * c₂)), (((-(18 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (18 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (72 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * s - (30 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ - (72 : K) * c₁ * c₁ * c₁ * c₁ * s - (30 : K) * c₁ * c₁ * c₁ * c₁ - (36 : K) * c₁ * c₁ * c₁ * s * s - (30 : K) * c₁ * c₁ * c₁ * s - (19 : K) * c₁ * c₁ * c₁)) / ((216 : K) * c₂ * c₂ * c₂))]⟩,
       ⟨3, 0, [(((-c₁ * c₁)) / ((6 : K) * c₂ * c₂)), ((((18 : K) * (v₁ : K) * c₁ * c₁ * c₁ + (18 : K) * c₁ * c₁ * c₁ - (12 : K) * c₁ * c₁ * s + (5 : K) * c₁ * c₁)) / ((36 : K) * c₂ * c₂)), (((-(54 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ - (54 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ - (108 : K) * (v₁ : K) * c₁ * c₁ * c₁ * s - (54 : K) * (v₁ : K) * c₁ * c₁ * c₁ - (108 : K) * c₁ * c₁ * c₁ * s - (54 : K) * c₁ * c₁ * c₁ + (72 : K) * c₁ * c₁ * s * s + (24 : K) * c₁ * c₁ * s - (19 : K) * c₁ * c₁)) / ((216 : K) * c₂ * c₂))]⟩,
       ⟨2, 2, [(((-(2 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (2 : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (3 : K) * c₁ * c₁ * c₁ * c₁ * s)) / ((6 : K) * c₂ * c₂ * c₂ * c₂)), (((-(6 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (6 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (36 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s + (4 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (18 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s + (4 : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (36 : K) * c₁ * c₁ * c₁ * c₁ * s * s - (9 : K) * c₁ * c₁ * c₁ * c₁ * s)) / ((36 : K) * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨2, 2, [(((c₁ * c₁ * c₁ * c₁ * c₁ * s)) / ((3 : K) * c₂ * c₂ * c₂ * c₂ * c₂)), (((-(6 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s - (12 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (5 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s)) / ((18 : K) * c₂ * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨2, 3, [((((2 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s + (2 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s - c₁ * c₁ * c₁ * c₁ * c₁ * s * s)) / ((3 : K) * c₂ * c₂ * c₂ * c₂ * c₂)), (((-(6 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s - (18 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s - (30 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (4 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s - (12 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s - (24 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (4 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s + (12 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s - c₁ * c₁ * c₁ * c₁ * c₁ * s * s + (6 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s)) / ((18 : K) * c₂ * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨2, 3, [((((2 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s + (2 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s - (3 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s)) / ((6 : K) * c₂ * c₂ * c₂ * c₂ * c₂)), ((((3 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s + (3 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s - (18 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (5 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s - (9 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (5 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s + (18 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s + (9 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s)) / ((18 : K) * c₂ * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨2, 2, [(((c₁ * c₁ * c₁ * c₁ * s)) / ((3 : K) * c₂ * c₂ * c₂ * c₂)), (((-(6 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s - (12 : K) * c₁ * c₁ * c₁ * c₁ * s * s - (5 : K) * c₁ * c₁ * c₁ * c₁ * s)) / ((18 : K) * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨2, 2, [(((c₁ * c₁ * c₁ * c₁ * s)) / ((3 : K) * c₂ * c₂ * c₂ * c₂)), (((-(6 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s - (12 : K) * c₁ * c₁ * c₁ * c₁ * s * s - (5 : K) * c₁ * c₁ * c₁ * c₁ * s)) / ((18 : K) * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨2, 1, [(-(2 : K) * (v₁ : K) * c₁ - (2 : K) * c₁ + s), ((v₁ : K) * (v₁ : K) * c₁ * c₁ + (v₁ : K) * c₁ * c₁ + (v₁ : K) * c₁ * s - (v₁ : K) * c₁ + c₁ * s - c₁ + s - (1 : K))]⟩,
       ⟨2, 1, [(((-(2 : K) * (v₁ : K) * c₁ - (2 : K) * c₁ + (3 : K) * s)) / ((2 : K))), (((-(2 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ - (6 : K) * (v₁ : K) * c₁ * c₁ + (4 : K) * (v₁ : K) * c₁ * s - (4 : K) * c₁ * c₁ + (4 : K) * c₁ * s - s)) / ((4 : K)))]⟩,
       ⟨2, 0, [(((-c₂)) / (c₁))]⟩,
       ⟨2, -1, [(((-(1 : K))) / ((((2 : K) * c₁ * (v₁ : K)) + ((2 : K) * c₁) - s))), (((-(v₁ : K) * (v₁ : K) * c₁ * c₁ - (v₁ : K) * c₁ * c₁ - (v₁ : K) * c₁ * s + (v₁ : K) * c₁ - c₁ * s + c₁ - s + (1 : K))) / ((((2 : K) * c₁ * (v₁ : K)) + ((2 : K) * c₁) - s) * (((2 : K) * c₁ * (v₁ : K)) + ((2 : K) * c₁) - s)))]⟩,
       ⟨2, -1, [(((-(2 : K))) / ((((2 : K) * c₁ * (v₁ : K)) + ((2 : K) * c₁) - ((3 : K) * s)))), ((((2 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ + (6 : K) * (v₁ : K) * c₁ * c₁ - (4 : K) * (v₁ : K) * c₁ * s + (4 : K) * c₁ * c₁ - (4 : K) * c₁ * s + s)) / ((((2 : K) * c₁ * (v₁ : K)) + ((2 : K) * c₁) - ((3 : K) * s)) * (((2 : K) * c₁ * (v₁ : K)) + ((2 : K) * c₁) - ((3 : K) * s))))]⟩,
       ⟨2, 0, [(((-c₁)) / (c₂))]⟩,
       ⟨⟨2, 1, [(((-(1 : K))) / ((((2 : K) * c₁ * (v₁ : K)) + ((2 : K) * c₁) - s))), (((-(v₁ : K) * (v₁ : K) * c₁ * c₁ - (v₁ : K) * c₁ * c₁ - (v₁ : K) * c₁ * s + (v₁ : K) * c₁ - c₁ * s + c₁ - s + (1 : K))) / ((((2 : K) * c₁ * (v₁ : K)) + ((2 : K) * c₁) - s) * (((2 : K) * c₁ * (v₁ : K)) + ((2 : K) * c₁) - s)))]⟩, ⟨2, 1, [((c₁) / ((((2 : K) * c₁ * (v₁ : K)) + ((2 : K) * c₁) - ((3 : K) * s)))), (((-(v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ - (3 : K) * (v₁ : K) * c₁ * c₁ * c₁ + (2 : K) * (v₁ : K) * c₁ * c₁ * s - (v₁ : K) * c₁ * c₁ - (2 : K) * c₁ * c₁ * c₁ + (2 : K) * c₁ * c₁ * s - c₁ * c₁ + c₁ * s)) / ((((2 : K) * c₁ * (v₁ : K)) + ((2 : K) * c₁) - ((3 : K) * s)) * (((2 : K) * c₁ * (v₁ : K)) + ((2 : K) * c₁) - ((3 : K) * s))))]⟩, ⟨2, 0, [(((-(2 : K) * s)) / (c₂ * (((2 : K) * c₁ * (v₁ : K)) + ((2 : K) * c₁) - s))), (((-(2 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * s + (2 : K) * (v₁ : K) * c₁ * c₁ * s - (2 : K) * (v₁ : K) * c₁ * s * s + (2 : K) * (v₁ : K) * c₁ * s + (4 : K) * c₁ * c₁ * s - (4 : K) * c₁ * s * s + (2 : K) * c₁ * s - (2 : K) * s * s + (2 : K) * s)) / (c₂ * (((2 : K) * c₁ * (v₁ : K)) + ((2 : K) * c₁) - s) * (((2 : K) * c₁ * (v₁ : K)) + ((2 : K) * c₁) - s)))]⟩, ⟨2, 0, [((((2 : K) * c₁ * s)) / (c₂ * (((2 : K) * c₁ * (v₁ : K)) + ((2 : K) * c₁) - ((3 : K) * s)))), (((-(2 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * s - (6 : K) * (v₁ : K) * c₁ * c₁ * c₁ * s + (4 : K) * (v₁ : K) * c₁ * c₁ * s * s - (2 : K) * (v₁ : K) * c₁ * c₁ * s - (4 : K) * c₁ * c₁ * c₁ * s + (4 : K) * c₁ * c₁ * s * s - (2 : K) * c₁ * c₁ * s + (2 : K) * c₁ * s * s)) / (c₂ * (((2 : K) * c₁ * (v₁ : K)) + ((2 : K) * c₁) - ((3 : K) * s)) * (((2 : K) * c₁ * (v₁ : K)) + ((2 : K) * c₁) - ((3 : K) * s))))]⟩⟩,
       ⟨⟨2, 1, [(-(2 : K) * (v₁ : K) * c₁ - (2 : K) * c₁ + s), ((v₁ : K) * (v₁ : K) * c₁ * c₁ + (v₁ : K) * c₁ * c₁ + (v₁ : K) * c₁ * s - (v₁ : K) * c₁ + c₁ * s - c₁ + s - (1 : K))]⟩, ⟨1, 0, [(-(2 : K) * (v₁ : K) * c₁ * c₂ - (2 : K) * c₁ * c₂ + c₂ * s)]⟩, ⟨1, 1, [(((-c₁)) / (c₂ * c₂))]⟩, ⟨2, 0, [(((-c₁)) / (c₂))]⟩⟩,
       ⟨⟨1, 1, [(((-(2 : K) * (v₁ : K) * c₁ - (2 : K) * c₁ + (3 : K) * s)) / ((2 : K)))]⟩, ⟨1, 1, [((((2 : K) * (v₁ : K) * c₁ * c₁ + (2 : K) * c₁ * c₁ - (3 : K) * c₁ * s)) / ((3 : K)))]⟩, ⟨1, 0, [(((1 : K)) / ((2 : K) * c₂))]⟩, ⟨1, 0, [(((-c₁)) / ((3 : K) * c₂))]⟩⟩⟩ := by
  dsimp (config := { zeta := true, beta := true, iota := true, proj := true }) only [B1StepStgCond]
  try generalize h__d1 : ((v₁ : K) + (1 : K)) = d__1 at *
  try generalize h__d2 : (((2 : K) * c₁ * (v₁ : K)) + ((2 : K) * c₁) - ((3 : K) * s)) = d__2 at *
  try generalize h__d3 : (((2 : K) * c₁ * (v₁ : K)) + ((2 : K) * c₁) - s) = d__3 at *
  try generalize h__d4 : (((3 : K) * c₁ * (v₁ : K)) + ((3 : K) * c₁) + ((2 : K) * s)) = d__4 at *
  try generalize h__d5 : (((4 : K) * c₁ * s * (v₁ : K)) + ((4 : K) * c₁ * s) + ((2 : K) * s) - (3 : K)) = d__5 at *
  try generalize h__d6 : (((4 : K) * s) + (3 : K)) = d__6 at *
  try generalize h__d7 : (((4 : K) * s) - (3 : K)) = d__7 at *
  try generalize h__d8 : (((6 : K) * c₁ * s * (v₁ : K)) + ((6 : K) * c₁ * s) + ((3 : K) * s) - (4 : K)) = d__8 at *
  try generalize h__d9 : (((6 : K) * c₁ * (v₁ : K)) + ((6 : K) * c₁) + ((7 : K) * s)) = d__9 at *
  try generalize h__d10 : (((6 : K) * c₁ * (v₁ : K)) + ((6 : K) * c₁) + s) = d__10 at *
  try generalize h__d11 : (((8 : K) * s) + (9 : K)) = d__11 at *
  try generalize h__d12 : (((8 : K) * s) - (9 : K)) = d__12 at *
  try generalize h__d13 : ((c₂ * (v₁ : K)) + c₂ + ((2 : K) * s)) = d__13 at *
  refine ⟨⟨by omega, by omega, by omega, by omega, by omega, by omega,
      by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
      by omega, by omega, by omega, by omega⟩,
     ⟨by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero ((by norm_num : (2 : K) ≠ 0)) hs) (hc2))⟩, by b1_jp,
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
     ⟨by b1_jp, ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal mul_ne_zero ((by norm_num : (2 : K) ≠ 0)) hs⟩, by b1_jp, by b1_jp,
      by b1_jp, (by b1_om), by b1_jp,
      by b1_jp, by b1_jp, ⟨by b1_om, by b1_om, by b1_om, by b1_zto, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-1 : K) ≠ 0)) hc1) hc1) (mul_ne_zero (mul_ne_zero ((by norm_num : (6 : K) ≠ 0)) hc2) hc2))⟩, by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_zto, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-1 : K) ≠ 0)) hc1) hc1) hc1) hc1) hs_nz1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (6 : K) ≠ 0)) hc2) hc2) hc2) hc2))⟩, by b1_jp,
      (by b1_om), by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_zto, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hs) hc1) hc1) hc1) hc1) hc1) hs_nz2) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (3 : K) ≠ 0)) hc2) hc2) hc2) hc2) hc2))⟩, by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp⟩,
     ⟨⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-1 : K) ≠ 0)) hs) hc1) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (3 : K) ≠ 0)) hc2) hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-1 : K) ≠ 0)) hs) hc1) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (3 : K) ≠ 0)) hc2) hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-1 : K) ≠ 0)) hs) hc1) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (3 : K) ≠ 0)) hc2) hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal mul_ne_zero ((by norm_num : (-1 : K) ≠ 0)) hs_nz2, by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero ((by norm_num : (-1 : K) ≠ 0)) hs_nz1) ((by norm_num : (2 : K) ≠ 0))), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero ((by norm_num : (-1 : K) ≠ 0)) hc2) (hc1)), by b1_om, by b1_om, by b1_eq⟩,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp⟩⟩

set_option linter.unusedVariables false in
set_option maxHeartbeats 2400000 in
private theorem c2b_eq1_L1_cond {K : Type u} [Field K] [CharZero K]
    (v₁ v₂ v₃ : ℤ) {c₁ c₂ s : K}
    (hc1 : c₁ ≠ 0) (hc2 : c₂ ≠ 0) (hs : s ≠ 0)
    (hv1 : 0 ≤ v₁)
    (hv2 : v₂ = v₁)
    (hv3 : v₃ = v₁ + 1)
    (hv_nz1 : ((v₁ : K) + (1 : K)) ≠ 0)
    (hs_nz1 : (((2 : K) * c₁ * (v₁ : K)) + ((2 : K) * c₁) - ((3 : K) * s)) ≠ 0)
    (hs_nz2 : (((2 : K) * c₁ * (v₁ : K)) + ((2 : K) * c₁) - s) ≠ 0)
    (hs_nz3 : (((3 : K) * c₁ * (v₁ : K)) + ((3 : K) * c₁) + ((2 : K) * s)) ≠ 0)
    (hs_nz4 : (((4 : K) * c₁ * s * (v₁ : K)) + ((4 : K) * c₁ * s) + ((2 : K) * s) - (3 : K)) ≠ 0)
    (hs_nz5 : (((4 : K) * s) + (3 : K)) ≠ 0)
    (hs_nz6 : (((4 : K) * s) - (3 : K)) ≠ 0)
    (hs_nz7 : (((6 : K) * c₁ * s * (v₁ : K)) + ((6 : K) * c₁ * s) + ((3 : K) * s) - (4 : K)) ≠ 0)
    (hs_nz8 : (((6 : K) * c₁ * (v₁ : K)) + ((6 : K) * c₁) + ((7 : K) * s)) ≠ 0)
    (hs_nz9 : (((6 : K) * c₁ * (v₁ : K)) + ((6 : K) * c₁) + s) ≠ 0)
    (hs_nz10 : (((8 : K) * s) + (9 : K)) ≠ 0)
    (hs_nz11 : (((8 : K) * s) - (9 : K)) ≠ 0)
    (hs_nz12 : ((c₂ * (v₁ : K)) + c₂ + ((2 : K) * s)) ≠ 0) :
    B1StepStgCond ⟨.XE (.TL), .XR, .XE (.TL), .XL, .XL, .XE (.TR), .XL, .XE (.TL), .XR, .XE (.TE 0), .XE (.TE 0), .XL, .XE (.TR), .XL, .XL, .XL⟩ (v₁) (v₁) (v₁ + 1) c₁ c₂
      ⟨(-v₂ - 1), (v₁ - 2 * v₂ + v₃ - 1), (-v₂), (v₁ - 2 * v₂ + v₃ - 1)⟩ ⟨(-v₁ - 1), 0, (-v₁), 0⟩ ⟨(-v₁ - 1), 0, (-v₁), 0⟩
      ⟨⟨2, 1, [(((-(1 : K))) / ((((2 : K) * c₁ * (v₁ : K)) + ((2 : K) * c₁) - s))), (((-(v₁ : K) * (v₁ : K) * c₁ * c₁ - (v₁ : K) * c₁ * c₁ - (v₁ : K) * c₁ * s + (v₁ : K) * c₁ - c₁ * s + c₁ - s + (1 : K))) / ((((2 : K) * c₁ * (v₁ : K)) + ((2 : K) * c₁) - s) * (((2 : K) * c₁ * (v₁ : K)) + ((2 : K) * c₁) - s)))]⟩, ⟨2, 1, [((c₁) / ((((2 : K) * c₁ * (v₁ : K)) + ((2 : K) * c₁) - ((3 : K) * s)))), (((-(v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ - (3 : K) * (v₁ : K) * c₁ * c₁ * c₁ + (2 : K) * (v₁ : K) * c₁ * c₁ * s - (v₁ : K) * c₁ * c₁ - (2 : K) * c₁ * c₁ * c₁ + (2 : K) * c₁ * c₁ * s - c₁ * c₁ + c₁ * s)) / ((((2 : K) * c₁ * (v₁ : K)) + ((2 : K) * c₁) - ((3 : K) * s)) * (((2 : K) * c₁ * (v₁ : K)) + ((2 : K) * c₁) - ((3 : K) * s))))]⟩, ⟨2, 0, [(((-(2 : K) * s)) / (c₂ * (((2 : K) * c₁ * (v₁ : K)) + ((2 : K) * c₁) - s))), (((-(2 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * s + (2 : K) * (v₁ : K) * c₁ * c₁ * s - (2 : K) * (v₁ : K) * c₁ * s * s + (2 : K) * (v₁ : K) * c₁ * s + (4 : K) * c₁ * c₁ * s - (4 : K) * c₁ * s * s + (2 : K) * c₁ * s - (2 : K) * s * s + (2 : K) * s)) / (c₂ * (((2 : K) * c₁ * (v₁ : K)) + ((2 : K) * c₁) - s) * (((2 : K) * c₁ * (v₁ : K)) + ((2 : K) * c₁) - s)))]⟩, ⟨2, 0, [((((2 : K) * c₁ * s)) / (c₂ * (((2 : K) * c₁ * (v₁ : K)) + ((2 : K) * c₁) - ((3 : K) * s)))), (((-(2 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * s - (6 : K) * (v₁ : K) * c₁ * c₁ * c₁ * s + (4 : K) * (v₁ : K) * c₁ * c₁ * s * s - (2 : K) * (v₁ : K) * c₁ * c₁ * s - (4 : K) * c₁ * c₁ * c₁ * s + (4 : K) * c₁ * c₁ * s * s - (2 : K) * c₁ * c₁ * s + (2 : K) * c₁ * s * s)) / (c₂ * (((2 : K) * c₁ * (v₁ : K)) + ((2 : K) * c₁) - ((3 : K) * s)) * (((2 : K) * c₁ * (v₁ : K)) + ((2 : K) * c₁) - ((3 : K) * s))))]⟩⟩
      ⟨⟨4, 1, [(1 : K)]⟩, ⟨2, 1, [(((-c₁)) / ((4 : K))), ((c₁) / ((16 : K)))]⟩, ⟨4, 0, [(((3 : K)) / (c₂))]⟩, ⟨2, 0, [(((-(3 : K) * c₁)) / ((4 : K) * c₂)), ((((3 : K) * c₁)) / ((16 : K) * c₂))]⟩⟩
      ⟨⟨4, 1, [(3 : K)]⟩, ⟨2, 1, [(((-(3 : K) * c₁)) / ((2 : K))), ((((9 : K) * c₁)) / ((4 : K)))]⟩, ⟨4, 0, [(((1 : K)) / (c₂))]⟩, ⟨2, 0, [(((-c₁)) / ((2 : K) * c₂)), ((((3 : K) * c₁)) / ((4 : K) * c₂))]⟩⟩
      ⟨(-v₂ - 1), (v₁ - 2 * v₂ + v₃ - 1), (-v₂), (v₁ - 2 * v₂ + v₃ - 1)⟩ ⟨(-v₁ - 1), (v₁ + 1), (-v₁ - v₂ - 1), (v₁ - v₂)⟩ ⟨(-v₁ - 1), (-v₁ + 2 * v₂ - v₃ + 1), (-v₁ - v₂ + v₃ - 1), (-v₁ + v₂)⟩
      ⟨⟨2, 1, [(((-(2 : K) * c₁ * s)) / (c₂ * (((2 : K) * c₁ * (v₁ : K)) + ((2 : K) * c₁) - s) * (((2 : K) * c₁ * (v₁ : K)) + ((2 : K) * c₁) - ((3 : K) * s)))), ((((8 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * s - (8 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * s * s + (8 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * s + (16 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * s - (24 : K) * (v₁ : K) * c₁ * c₁ * c₁ * s * s + (16 : K) * (v₁ : K) * c₁ * c₁ * c₁ * s + (10 : K) * (v₁ : K) * c₁ * c₁ * s * s * s - (16 : K) * (v₁ : K) * c₁ * c₁ * s * s + (4 : K) * (v₁ : K) * c₁ * c₁ * s + (8 : K) * c₁ * c₁ * c₁ * c₁ * s - (16 : K) * c₁ * c₁ * c₁ * s * s + (8 : K) * c₁ * c₁ * c₁ * s + (10 : K) * c₁ * c₁ * s * s * s - (16 : K) * c₁ * c₁ * s * s + (4 : K) * c₁ * c₁ * s + (8 : K) * c₁ * s * s * s - (6 : K) * c₁ * s * s)) / (c₂ * (((2 : K) * c₁ * (v₁ : K)) + ((2 : K) * c₁) - s) * (((2 : K) * c₁ * (v₁ : K)) + ((2 : K) * c₁) - s) * (((2 : K) * c₁ * (v₁ : K)) + ((2 : K) * c₁) - ((3 : K) * s)) * (((2 : K) * c₁ * (v₁ : K)) + ((2 : K) * c₁) - ((3 : K) * s))))]⟩,
       ⟨2, 1, [(((-(3 : K) * c₁)) / ((4 : K) * c₂)), ((((3 : K) * c₁)) / ((16 : K) * c₂))]⟩,
       ⟨2, 1, [(((-(3 : K) * c₁)) / ((2 : K) * c₂)), ((((9 : K) * c₁)) / ((4 : K) * c₂))]⟩,
       ⟨2, 2, [(((-(1 : K))) / ((((2 : K) * c₁ * (v₁ : K)) + ((2 : K) * c₁) - s))), (((-(v₁ : K) * (v₁ : K) * c₁ * c₁ - (v₁ : K) * c₁ * c₁ - (v₁ : K) * c₁ * s + (v₁ : K) * c₁ - c₁ * s + c₁ - s + (1 : K))) / ((((2 : K) * c₁ * (v₁ : K)) + ((2 : K) * c₁) - s) * (((2 : K) * c₁ * (v₁ : K)) + ((2 : K) * c₁) - s)))]⟩,
       ⟨2, 1, [(((-(6 : K) * s)) / (c₂ * (((2 : K) * c₁ * (v₁ : K)) + ((2 : K) * c₁) - s))), (((-(12 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * s + (12 : K) * (v₁ : K) * c₁ * c₁ * s + (18 : K) * (v₁ : K) * c₁ * c₁ - (12 : K) * (v₁ : K) * c₁ * s * s + (12 : K) * (v₁ : K) * c₁ * s + (24 : K) * c₁ * c₁ * s + (18 : K) * c₁ * c₁ - (24 : K) * c₁ * s * s + (3 : K) * c₁ * s - (12 : K) * s * s + (12 : K) * s)) / ((2 : K) * c₂ * (((2 : K) * c₁ * (v₁ : K)) + ((2 : K) * c₁) - s) * (((2 : K) * c₁ * (v₁ : K)) + ((2 : K) * c₁) - s)))]⟩,
       ⟨2, 1, [((((3 : K) * c₁)) / ((2 : K) * c₂ * c₂ * (((2 : K) * c₁ * (v₁ : K)) + ((2 : K) * c₁) - s))), ((((6 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ + (6 : K) * (v₁ : K) * c₁ * c₁ * c₁ + (6 : K) * (v₁ : K) * c₁ * c₁ * s - (24 : K) * (v₁ : K) * c₁ * c₁ + (6 : K) * c₁ * c₁ * s - (24 : K) * c₁ * c₁ + (15 : K) * c₁ * s - (6 : K) * c₁)) / ((4 : K) * c₂ * c₂ * (((2 : K) * c₁ * (v₁ : K)) + ((2 : K) * c₁) - s) * (((2 : K) * c₁ * (v₁ : K)) + ((2 : K) * c₁) - s)))]⟩,
       ⟨2, 0, [((((2 : K) * c₁ * s)) / (c₂ * c₂ * (((2 : K) * c₁ * (v₁ : K)) + ((2 : K) * c₁) - ((3 : K) * s)))), (((-(4 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * s - (12 : K) * (v₁ : K) * c₁ * c₁ * c₁ * s - (6 : K) * (v₁ : K) * c₁ * c₁ * c₁ + (8 : K) * (v₁ : K) * c₁ * c₁ * s * s - (4 : K) * (v₁ : K) * c₁ * c₁ * s - (8 : K) * c₁ * c₁ * c₁ * s - (6 : K) * c₁ * c₁ * c₁ + (8 : K) * c₁ * c₁ * s * s + (5 : K) * c₁ * c₁ * s + (4 : K) * c₁ * s * s)) / ((2 : K) * c₂ * c₂ * (((2 : K) * c₁ * (v₁ : K)) + ((2 : K) * c₁) - ((3 : K) * s)) * (((2 : K) * c₁ * (v₁ : K)) + ((2 : K) * c₁) - ((3 : K) * s))))]⟩,
       ⟨2, 0, [((((3 : K) * c₁ * c₁)) / ((8 : K) * c₂ * c₂)), (((-(21 : K) * c₁ * c₁)) / ((32 : K) * c₂ * c₂))]⟩,
       ⟨2, 3, [(((-(6 : K) * c₁ * s)) / (c₂ * (((2 : K) * c₁ * (v₁ : K)) + ((2 : K) * c₁) - s) * (((2 : K) * c₁ * (v₁ : K)) + ((2 : K) * c₁) - ((3 : K) * s)))), ((((24 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * s - (24 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * s * s + (24 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * s + (48 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * s - (72 : K) * (v₁ : K) * c₁ * c₁ * c₁ * s * s + (48 : K) * (v₁ : K) * c₁ * c₁ * c₁ * s + (30 : K) * (v₁ : K) * c₁ * c₁ * s * s * s - (48 : K) * (v₁ : K) * c₁ * c₁ * s * s + (12 : K) * (v₁ : K) * c₁ * c₁ * s + (24 : K) * c₁ * c₁ * c₁ * c₁ * s - (48 : K) * c₁ * c₁ * c₁ * s * s + (24 : K) * c₁ * c₁ * c₁ * s + (30 : K) * c₁ * c₁ * s * s * s - (48 : K) * c₁ * c₁ * s * s + (12 : K) * c₁ * c₁ * s + (24 : K) * c₁ * s * s * s - (18 : K) * c₁ * s * s)) / (c₂ * (((2 : K) * c₁ * (v₁ : K)) + ((2 : K) * c₁) - s) * (((2 : K) * c₁ * (v₁ : K)) + ((2 : K) * c₁) - s) * (((2 : K) * c₁ * (v₁ : K)) + ((2 : K) * c₁) - ((3 : K) * s)) * (((2 : K) * c₁ * (v₁ : K)) + ((2 : K) * c₁) - ((3 : K) * s))))]⟩,
       ⟨2, 1, [((((9 : K) * c₁ * c₁ * c₁ * s)) / ((4 : K) * c₂ * c₂ * c₂ * (((2 : K) * c₁ * (v₁ : K)) + ((2 : K) * c₁) - ((3 : K) * s)))), (((-(36 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s - (108 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s + (72 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * s * s - (162 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * s - (72 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s + (72 : K) * c₁ * c₁ * c₁ * c₁ * s * s - (162 : K) * c₁ * c₁ * c₁ * c₁ * s + (225 : K) * c₁ * c₁ * c₁ * s * s)) / ((16 : K) * c₂ * c₂ * c₂ * (((2 : K) * c₁ * (v₁ : K)) + ((2 : K) * c₁) - ((3 : K) * s)) * (((2 : K) * c₁ * (v₁ : K)) + ((2 : K) * c₁) - ((3 : K) * s))))]⟩,
       ⟨2, 2, [((((3 : K) * c₁ * c₁ * c₁)) / ((8 : K) * c₂ * c₂ * (((2 : K) * c₁ * (v₁ : K)) + ((2 : K) * c₁) - ((3 : K) * s)))), (((-(12 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (36 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (24 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * s - (54 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ - (24 : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (24 : K) * c₁ * c₁ * c₁ * c₁ * s - (54 : K) * c₁ * c₁ * c₁ * c₁ + (75 : K) * c₁ * c₁ * c₁ * s)) / ((32 : K) * c₂ * c₂ * (((2 : K) * c₁ * (v₁ : K)) + ((2 : K) * c₁) - ((3 : K) * s)) * (((2 : K) * c₁ * (v₁ : K)) + ((2 : K) * c₁) - ((3 : K) * s))))]⟩,
       ⟨2, 3, [(((-(9 : K) * c₁ * c₁)) / ((8 : K) * c₂ * (((2 : K) * c₁ * (v₁ : K)) + ((2 : K) * c₁) - s))), (((-(36 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ - (36 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ - (36 : K) * (v₁ : K) * c₁ * c₁ * c₁ * s + (162 : K) * (v₁ : K) * c₁ * c₁ * c₁ - (36 : K) * c₁ * c₁ * c₁ * s + (162 : K) * c₁ * c₁ * c₁ - (99 : K) * c₁ * c₁ * s + (36 : K) * c₁ * c₁)) / ((32 : K) * c₂ * (((2 : K) * c₁ * (v₁ : K)) + ((2 : K) * c₁) - s) * (((2 : K) * c₁ * (v₁ : K)) + ((2 : K) * c₁) - s)))]⟩,
       ⟨2, 2, [((((3 : K) * c₁ * c₁ * s)) / ((2 : K) * c₂ * (((2 : K) * c₁ * (v₁ : K)) + ((2 : K) * c₁) - ((3 : K) * s)))), (((-(12 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * s - (36 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * s + (18 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ + (24 : K) * (v₁ : K) * c₁ * c₁ * c₁ * s * s - (18 : K) * (v₁ : K) * c₁ * c₁ * c₁ * s - (24 : K) * c₁ * c₁ * c₁ * c₁ * s + (18 : K) * c₁ * c₁ * c₁ * c₁ + (24 : K) * c₁ * c₁ * c₁ * s * s - (45 : K) * c₁ * c₁ * c₁ * s + (21 : K) * c₁ * c₁ * s * s)) / ((8 : K) * c₂ * (((2 : K) * c₁ * (v₁ : K)) + ((2 : K) * c₁) - ((3 : K) * s)) * (((2 : K) * c₁ * (v₁ : K)) + ((2 : K) * c₁) - ((3 : K) * s))))]⟩,
       ⟨2, 3, [(((-(9 : K) * c₁ * c₁ * c₁ * s)) / ((4 : K) * c₂ * c₂ * c₂ * (((2 : K) * c₁ * (v₁ : K)) + ((2 : K) * c₁) - s) * (((2 : K) * c₁ * (v₁ : K)) + ((2 : K) * c₁) - ((3 : K) * s)))), ((((144 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s - (144 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s + (396 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s + (288 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s - (432 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s + (792 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s + (180 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * s * s * s - (792 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * s * s + (72 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * s + (144 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s - (288 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s + (396 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s + (180 : K) * c₁ * c₁ * c₁ * c₁ * s * s * s - (792 : K) * c₁ * c₁ * c₁ * c₁ * s * s + (72 : K) * c₁ * c₁ * c₁ * c₁ * s + (333 : K) * c₁ * c₁ * c₁ * s * s * s - (108 : K) * c₁ * c₁ * c₁ * s * s)) / ((16 : K) * c₂ * c₂ * c₂ * (((2 : K) * c₁ * (v₁ : K)) + ((2 : K) * c₁) - s) * (((2 : K) * c₁ * (v₁ : K)) + ((2 : K) * c₁) - s) * (((2 : K) * c₁ * (v₁ : K)) + ((2 : K) * c₁) - ((3 : K) * s)) * (((2 : K) * c₁ * (v₁ : K)) + ((2 : K) * c₁) - ((3 : K) * s))))]⟩,
       ⟨2, 2, [((c₁) / ((((2 : K) * c₁ * (v₁ : K)) + ((2 : K) * c₁) - ((3 : K) * s)))), (((-(v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ - (3 : K) * (v₁ : K) * c₁ * c₁ * c₁ + (2 : K) * (v₁ : K) * c₁ * c₁ * s - (v₁ : K) * c₁ * c₁ - (2 : K) * c₁ * c₁ * c₁ + (2 : K) * c₁ * c₁ * s - c₁ * c₁ + c₁ * s)) / ((((2 : K) * c₁ * (v₁ : K)) + ((2 : K) * c₁) - ((3 : K) * s)) * (((2 : K) * c₁ * (v₁ : K)) + ((2 : K) * c₁) - ((3 : K) * s))))]⟩,
       ⟨2, 1, [((((6 : K) * c₁ * s)) / (c₂ * (((2 : K) * c₁ * (v₁ : K)) + ((2 : K) * c₁) - ((3 : K) * s)))), (((-(6 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * s - (18 : K) * (v₁ : K) * c₁ * c₁ * c₁ * s + (12 : K) * (v₁ : K) * c₁ * c₁ * s * s - (6 : K) * (v₁ : K) * c₁ * c₁ * s - (12 : K) * c₁ * c₁ * c₁ * s + (12 : K) * c₁ * c₁ * s * s - (6 : K) * c₁ * c₁ * s + (6 : K) * c₁ * s * s)) / (c₂ * (((2 : K) * c₁ * (v₁ : K)) + ((2 : K) * c₁) - ((3 : K) * s)) * (((2 : K) * c₁ * (v₁ : K)) + ((2 : K) * c₁) - ((3 : K) * s))))]⟩,
       ⟨2, -1, [((((4 : K) * (v₁ : K) * c₁ * c₂ * c₂ + (4 : K) * c₁ * c₂ * c₂ - (2 : K) * c₂ * c₂ * s)) / ((3 : K) * c₁)), (((-(4 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₂ * c₂ * s - (4 : K) * (v₁ : K) * c₁ * c₁ * c₂ * c₂ * s + (6 : K) * (v₁ : K) * c₁ * c₁ * c₂ * c₂ - (4 : K) * (v₁ : K) * c₁ * c₂ * c₂ * s * s + (16 : K) * (v₁ : K) * c₁ * c₂ * c₂ * s + (6 : K) * c₁ * c₁ * c₂ * c₂ - (4 : K) * c₁ * c₂ * c₂ * s * s + (13 : K) * c₁ * c₂ * c₂ * s - (10 : K) * c₂ * c₂ * s * s + (4 : K) * c₂ * c₂ * s)) / ((6 : K) * c₁ * s))]⟩,
       ⟨2, 0, [((((6 : K) * (v₁ : K) * c₁ * c₁ + (6 : K) * c₁ * c₁ - (9 : K) * c₁ * s)) / ((16 : K) * s)), ((((12 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ + (36 : K) * (v₁ : K) * c₁ * c₁ * c₁ - (24 : K) * (v₁ : K) * c₁ * c₁ * s - (30 : K) * (v₁ : K) * c₁ * c₁ + (24 : K) * c₁ * c₁ * c₁ - (24 : K) * c₁ * c₁ * s - (30 : K) * c₁ * c₁ + (51 : K) * c₁ * s)) / ((64 : K) * s))]⟩,
       ⟨2, 0, [(1 : K), (((-(4 : K) * c₁ * s - (3 : K) * c₁)) / ((4 : K) * s))]⟩,
       ⟨2, 0, [(1 : K), ((((3 : K) * c₁)) / ((4 : K) * s))]⟩,
       ⟨2, 0, [(1 : K), (((-(3 : K) * c₁)) / ((4 : K) * s))]⟩,
       ⟨2, 0, [c₁, (((-(4 : K) * (v₁ : K) * c₁ * c₁ * s - (3 : K) * (v₁ : K) * c₁ * c₁)) / ((4 : K) * s))]⟩,
       ⟨1, 0, [c₂]⟩,
       ⟨1, 0, [(1 : K)]⟩,
       ⟨2, 0, [c₁, ((((3 : K) * (v₁ : K) * c₁ * c₁)) / ((4 : K) * s))]⟩,
       ⟨2, 0, [c₂, ((((3 : K) * (v₁ : K) * c₁ * c₂)) / ((4 : K) * s))]⟩,
       ⟨1, 0, [(1 : K)]⟩,
       ⟨2, 0, [c₁, (((-(3 : K) * (v₁ : K) * c₁ * c₁)) / ((4 : K) * s))]⟩,
       ⟨2, 0, [c₂, (((-(3 : K) * (v₁ : K) * c₁ * c₂)) / ((4 : K) * s))]⟩,
       ⟨2, 0, [(1 : K), (((-(3 : K) * (v₁ : K) * c₁ - (3 : K) * c₁)) / ((4 : K) * s))]⟩,
       ⟨2, 1, [(((-(6 : K) * c₁ * s)) / (c₂ * (((2 : K) * c₁ * (v₁ : K)) + ((2 : K) * c₁) - s))), ((((12 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * s + (18 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ + (36 : K) * (v₁ : K) * c₁ * c₁ * c₁ * s + (36 : K) * (v₁ : K) * c₁ * c₁ * c₁ - (24 : K) * (v₁ : K) * c₁ * c₁ * s * s + (3 : K) * (v₁ : K) * c₁ * c₁ * s + (24 : K) * c₁ * c₁ * c₁ * s + (18 : K) * c₁ * c₁ * c₁ - (24 : K) * c₁ * c₁ * s * s + (3 : K) * c₁ * c₁ * s - (12 : K) * c₁ * s * s + (12 : K) * c₁ * s)) / ((2 : K) * c₂ * (((2 : K) * c₁ * (v₁ : K)) + ((2 : K) * c₁) - s) * (((2 : K) * c₁ * (v₁ : K)) + ((2 : K) * c₁) - s)))]⟩,
       ⟨1, 1, [(((-(6 : K) * s)) / ((((2 : K) * c₁ * (v₁ : K)) + ((2 : K) * c₁) - s)))]⟩,
       ⟨1, 2, [((((36 : K) * c₁ * s * s)) / (c₂ * (((2 : K) * c₁ * (v₁ : K)) + ((2 : K) * c₁) - s) * (((2 : K) * c₁ * (v₁ : K)) + ((2 : K) * c₁) - ((3 : K) * s))))]⟩,
       ⟨2, 1, [((((3 : K) * c₁ * c₁)) / ((2 : K) * c₂ * c₂ * (((2 : K) * c₁ * (v₁ : K)) + ((2 : K) * c₁) - s))), ((((12 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * s + (18 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ + (12 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * s + (18 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ + (12 : K) * (v₁ : K) * c₁ * c₁ * c₁ * s * s - (57 : K) * (v₁ : K) * c₁ * c₁ * c₁ * s + (12 : K) * c₁ * c₁ * c₁ * s * s - (48 : K) * c₁ * c₁ * c₁ * s + (30 : K) * c₁ * c₁ * s * s - (12 : K) * c₁ * c₁ * s)) / ((8 : K) * s * c₂ * c₂ * (((2 : K) * c₁ * (v₁ : K)) + ((2 : K) * c₁) - s) * (((2 : K) * c₁ * (v₁ : K)) + ((2 : K) * c₁) - s)))]⟩,
       ⟨2, 1, [((((3 : K) * c₁)) / ((2 : K) * c₂ * (((2 : K) * c₁ * (v₁ : K)) + ((2 : K) * c₁) - s))), ((((12 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * s + (18 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ + (12 : K) * (v₁ : K) * c₁ * c₁ * c₁ * s + (18 : K) * (v₁ : K) * c₁ * c₁ * c₁ + (12 : K) * (v₁ : K) * c₁ * c₁ * s * s - (57 : K) * (v₁ : K) * c₁ * c₁ * s + (12 : K) * c₁ * c₁ * s * s - (48 : K) * c₁ * c₁ * s + (30 : K) * c₁ * s * s - (12 : K) * c₁ * s)) / ((8 : K) * c₂ * s * (((2 : K) * c₁ * (v₁ : K)) + ((2 : K) * c₁) - s) * (((2 : K) * c₁ * (v₁ : K)) + ((2 : K) * c₁) - s)))]⟩,
       ⟨2, 0, [((((3 : K) * c₁ * c₁)) / ((8 : K) * c₂ * c₂)), (((-(9 : K) * (v₁ : K) * c₁ * c₁ * c₁ - (9 : K) * c₁ * c₁ * c₁ - (21 : K) * c₁ * c₁ * s)) / ((32 : K) * s * c₂ * c₂))]⟩,
       ⟨2, 0, [((((3 : K) * c₁ * c₁ * c₁ * s)) / ((4 : K) * c₂ * c₂ * c₂ * (((2 : K) * c₁ * (v₁ : K)) + ((2 : K) * c₁) - ((3 : K) * s)))), (((-(12 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s - (18 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (36 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s - (36 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (24 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * s * s - (27 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * s - (24 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s - (18 : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (24 : K) * c₁ * c₁ * c₁ * c₁ * s * s - (27 : K) * c₁ * c₁ * c₁ * c₁ * s + (75 : K) * c₁ * c₁ * c₁ * s * s)) / ((16 : K) * c₂ * c₂ * c₂ * (((2 : K) * c₁ * (v₁ : K)) + ((2 : K) * c₁) - ((3 : K) * s)) * (((2 : K) * c₁ * (v₁ : K)) + ((2 : K) * c₁) - ((3 : K) * s))))]⟩,
       ⟨2, 0, [((((6 : K) * (v₁ : K) * c₁ * c₁ * c₁ + (6 : K) * c₁ * c₁ * c₁ + (7 : K) * c₁ * c₁ * s)) / ((8 : K) * c₂ * c₂ * (((2 : K) * c₁ * (v₁ : K)) + ((2 : K) * c₁) - ((3 : K) * s)))), (((-(64 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * s - (180 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ - (192 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * s - (360 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ + (128 : K) * (v₁ : K) * c₁ * c₁ * c₁ * s * s + (332 : K) * (v₁ : K) * c₁ * c₁ * c₁ * s - (128 : K) * c₁ * c₁ * c₁ * c₁ * s - (180 : K) * c₁ * c₁ * c₁ * c₁ + (128 : K) * c₁ * c₁ * c₁ * s * s + (332 : K) * c₁ * c₁ * c₁ * s - (125 : K) * c₁ * c₁ * s * s)) / ((32 : K) * c₂ * c₂ * (((2 : K) * c₁ * (v₁ : K)) + ((2 : K) * c₁) - ((3 : K) * s)) * (((2 : K) * c₁ * (v₁ : K)) + ((2 : K) * c₁) - ((3 : K) * s))))]⟩,
       ⟨2, 1, [((((18 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (18 : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (3 : K) * c₁ * c₁ * c₁ * c₁ * s)) / ((16 : K) * c₂ * c₂ * c₂ * c₂ * (((2 : K) * c₁ * (v₁ : K)) + ((2 : K) * c₁) - s) * (((2 : K) * c₁ * (v₁ : K)) + ((2 : K) * c₁) - ((3 : K) * s)))), ((((144 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s + (216 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (432 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s + (648 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (288 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (1836 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s + (432 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s + (648 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (912 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (5112 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s + (372 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s + (3966 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (144 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s + (144 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s + (216 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (960 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (4716 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s + (900 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s + (7842 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (288 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s - (276 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s - (3117 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s + (192 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (336 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (1440 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s + (528 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s + (3876 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (144 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s - (276 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s - (3144 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s + (192 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s + (735 : K) * c₁ * c₁ * c₁ * c₁ * s * s * s * s + (36 : K) * c₁ * c₁ * c₁ * c₁ * s * s * s)) / ((64 : K) * s * c₂ * c₂ * c₂ * c₂ * (((2 : K) * c₁ * (v₁ : K)) + ((2 : K) * c₁) - s) * (((2 : K) * c₁ * (v₁ : K)) + ((2 : K) * c₁) - s) * (((2 : K) * c₁ * (v₁ : K)) + ((2 : K) * c₁) - ((3 : K) * s)) * (((2 : K) * c₁ * (v₁ : K)) + ((2 : K) * c₁) - ((3 : K) * s))))]⟩,
       ⟨2, 2, [((((27 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s)) / ((8 : K) * c₂ * c₂ * c₂ * c₂ * c₂ * (((2 : K) * c₁ * (v₁ : K)) + ((2 : K) * c₁) - s) * (((2 : K) * c₁ * (v₁ : K)) + ((2 : K) * c₁) - ((3 : K) * s)))), (((-(432 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s - (324 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (432 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (1836 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s - (864 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s - (648 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (1296 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (3024 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s - (540 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s + (3672 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (216 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s - (432 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s - (324 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (864 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (1188 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s - (540 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s + (3429 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (216 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s - (1485 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s + (324 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s)) / ((32 : K) * c₂ * c₂ * c₂ * c₂ * c₂ * (((2 : K) * c₁ * (v₁ : K)) + ((2 : K) * c₁) - s) * (((2 : K) * c₁ * (v₁ : K)) + ((2 : K) * c₁) - s) * (((2 : K) * c₁ * (v₁ : K)) + ((2 : K) * c₁) - ((3 : K) * s)) * (((2 : K) * c₁ * (v₁ : K)) + ((2 : K) * c₁) - ((3 : K) * s))))]⟩,
       ⟨2, 2, [((((54 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s + (54 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s + (9 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s)) / ((8 : K) * c₂ * c₂ * c₂ * c₂ * c₂ * (((2 : K) * c₁ * (v₁ : K)) + ((2 : K) * c₁) - ((3 : K) * s)) * (((2 : K) * c₁ * (v₁ : K)) + ((2 : K) * c₁) - s) * (((2 : K) * c₁ * (v₁ : K)) + ((2 : K) * c₁) - s))), (((-(864 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s - (648 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (576 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (4752 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s - (2592 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s - (1944 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (2160 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (13068 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s + (72 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s + (10044 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (864 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s - (2592 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s - (1944 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (2592 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (11880 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s + (720 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s + (19818 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (1728 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s - (1044 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s - (4716 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s + (1152 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (864 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s - (648 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (1008 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (3564 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s + (648 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s + (9774 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (864 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s - (1044 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s - (4797 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s + (1152 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s + (153 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s + (216 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s)) / ((32 : K) * c₂ * c₂ * c₂ * c₂ * c₂ * (((2 : K) * c₁ * (v₁ : K)) + ((2 : K) * c₁) - ((3 : K) * s)) * (((2 : K) * c₁ * (v₁ : K)) + ((2 : K) * c₁) - ((3 : K) * s)) * (((2 : K) * c₁ * (v₁ : K)) + ((2 : K) * c₁) - s) * (((2 : K) * c₁ * (v₁ : K)) + ((2 : K) * c₁) - s) * (((2 : K) * c₁ * (v₁ : K)) + ((2 : K) * c₁) - s)))]⟩,
       ⟨1, 2, [((((54 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s + (54 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s + (9 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s)) / ((8 : K) * c₂ * c₂ * c₂ * c₂ * c₂ * (((2 : K) * c₁ * (v₁ : K)) + ((2 : K) * c₁) - s) * (((2 : K) * c₁ * (v₁ : K)) + ((2 : K) * c₁) - ((3 : K) * s)) * (((2 : K) * c₁ * (v₁ : K)) + ((2 : K) * c₁) - ((3 : K) * s))))]⟩,
       ⟨2, 2, [((((27 : K) * c₁ * c₁ * c₁ * c₁ * s)) / ((8 : K) * c₂ * c₂ * c₂ * c₂ * (((2 : K) * c₁ * (v₁ : K)) + ((2 : K) * c₁) - s) * (((2 : K) * c₁ * (v₁ : K)) + ((2 : K) * c₁) - ((3 : K) * s)))), (((-(432 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s - (324 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (432 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (1836 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s - (864 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s - (648 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (1296 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (3024 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s - (540 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s + (3672 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (216 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s - (432 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s - (324 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (864 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (1188 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s - (540 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s + (3429 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (216 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s - (1485 : K) * c₁ * c₁ * c₁ * c₁ * s * s * s + (324 : K) * c₁ * c₁ * c₁ * c₁ * s * s)) / ((32 : K) * c₂ * c₂ * c₂ * c₂ * (((2 : K) * c₁ * (v₁ : K)) + ((2 : K) * c₁) - s) * (((2 : K) * c₁ * (v₁ : K)) + ((2 : K) * c₁) - s) * (((2 : K) * c₁ * (v₁ : K)) + ((2 : K) * c₁) - ((3 : K) * s)) * (((2 : K) * c₁ * (v₁ : K)) + ((2 : K) * c₁) - ((3 : K) * s))))]⟩,
       ⟨2, 2, [((((27 : K) * c₁ * c₁ * c₁ * c₁ * s)) / ((8 : K) * c₂ * c₂ * c₂ * c₂ * (((2 : K) * c₁ * (v₁ : K)) + ((2 : K) * c₁) - s) * (((2 : K) * c₁ * (v₁ : K)) + ((2 : K) * c₁) - ((3 : K) * s)))), (((-(432 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s - (324 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (432 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (1836 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s - (864 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s - (648 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (1296 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (3024 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s - (540 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s + (3672 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (216 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s - (432 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s - (324 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (864 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (1188 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s - (540 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s + (3429 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (216 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s - (1485 : K) * c₁ * c₁ * c₁ * c₁ * s * s * s + (324 : K) * c₁ * c₁ * c₁ * c₁ * s * s)) / ((32 : K) * c₂ * c₂ * c₂ * c₂ * (((2 : K) * c₁ * (v₁ : K)) + ((2 : K) * c₁) - s) * (((2 : K) * c₁ * (v₁ : K)) + ((2 : K) * c₁) - s) * (((2 : K) * c₁ * (v₁ : K)) + ((2 : K) * c₁) - ((3 : K) * s)) * (((2 : K) * c₁ * (v₁ : K)) + ((2 : K) * c₁) - ((3 : K) * s))))]⟩,
       ⟨2, 0, [(((-(6 : K) * (v₁ : K) * c₁ - (6 : K) * c₁ - s)) / ((3 : K) * (((2 : K) * c₁ * (v₁ : K)) + ((2 : K) * c₁) - s))), ((((8 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * s + (30 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ + (24 : K) * (v₁ : K) * c₁ * c₁ * s + (60 : K) * (v₁ : K) * c₁ * c₁ - (16 : K) * (v₁ : K) * c₁ * s * s - (47 : K) * (v₁ : K) * c₁ * s + (12 : K) * (v₁ : K) * c₁ + (16 : K) * c₁ * c₁ * s + (30 : K) * c₁ * c₁ - (16 : K) * c₁ * s * s - (47 : K) * c₁ * s + (12 : K) * c₁ + (12 : K) * s * s + (2 : K) * s)) / ((6 : K) * (((2 : K) * c₁ * (v₁ : K)) + ((2 : K) * c₁) - s) * (((2 : K) * c₁ * (v₁ : K)) + ((2 : K) * c₁) - s)))]⟩,
       ⟨1, 0, [(((-(6 : K) * (v₁ : K) * c₁ - (6 : K) * c₁ - s)) / ((3 : K) * (((2 : K) * c₁ * (v₁ : K)) + ((2 : K) * c₁) - ((3 : K) * s))))]⟩,
       ⟨2, 0, [(((-c₂)) / (c₁))]⟩,
       ⟨1, 0, [(((-(6 : K) * (v₁ : K) * c₁ - (6 : K) * c₁ + (3 : K) * s)) / ((((6 : K) * c₁ * (v₁ : K)) + ((6 : K) * c₁) + s)))]⟩,
       ⟨1, 0, [(((-(6 : K) * (v₁ : K) * c₁ - (6 : K) * c₁ + (9 : K) * s)) / ((((6 : K) * c₁ * (v₁ : K)) + ((6 : K) * c₁) + s)))]⟩,
       ⟨2, 0, [(((-c₁)) / (c₂))]⟩,
       ⟨⟨1, 2, [(((3 : K)) / ((((6 : K) * c₁ * (v₁ : K)) + ((6 : K) * c₁) + s)))]⟩, ⟨1, 2, [(((-(3 : K) * c₁)) / ((((6 : K) * c₁ * (v₁ : K)) + ((6 : K) * c₁) + s)))]⟩, ⟨1, 1, [((((18 : K) * s)) / (c₂ * (((6 : K) * c₁ * (v₁ : K)) + ((6 : K) * c₁) + s)))]⟩, ⟨1, 1, [(((-(18 : K) * c₁ * s)) / (c₂ * (((6 : K) * c₁ * (v₁ : K)) + ((6 : K) * c₁) + s)))]⟩⟩,
       ⟨⟨2, 0, [(((-(6 : K) * (v₁ : K) * c₁ - (6 : K) * c₁ - s)) / ((3 : K) * (((2 : K) * c₁ * (v₁ : K)) + ((2 : K) * c₁) - s))), ((((8 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * s + (30 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ + (24 : K) * (v₁ : K) * c₁ * c₁ * s + (60 : K) * (v₁ : K) * c₁ * c₁ - (16 : K) * (v₁ : K) * c₁ * s * s - (47 : K) * (v₁ : K) * c₁ * s + (12 : K) * (v₁ : K) * c₁ + (16 : K) * c₁ * c₁ * s + (30 : K) * c₁ * c₁ - (16 : K) * c₁ * s * s - (47 : K) * c₁ * s + (12 : K) * c₁ + (12 : K) * s * s + (2 : K) * s)) / ((6 : K) * (((2 : K) * c₁ * (v₁ : K)) + ((2 : K) * c₁) - s) * (((2 : K) * c₁ * (v₁ : K)) + ((2 : K) * c₁) - s)))]⟩, ⟨1, -1, [((((12 : K) * (v₁ : K) * c₁ * c₂ + (12 : K) * c₁ * c₂ + (2 : K) * c₂ * s)) / ((9 : K)))]⟩, ⟨1, 1, [((((3 : K) * c₁)) / ((2 : K) * c₂ * c₂ * (((2 : K) * c₁ * (v₁ : K)) + ((2 : K) * c₁) - s)))]⟩, ⟨2, 0, [(((-c₁)) / (c₂))]⟩⟩,
       ⟨⟨1, 0, [(((-(6 : K) * (v₁ : K) * c₁ - (6 : K) * c₁ - s)) / ((3 : K) * (((2 : K) * c₁ * (v₁ : K)) + ((2 : K) * c₁) - ((3 : K) * s))))]⟩, ⟨1, 0, [(((-(6 : K) * (v₁ : K) * c₁ * c₁ - (6 : K) * c₁ * c₁ - c₁ * s)) / ((16 : K) * s))]⟩, ⟨1, 0, [(((-(2 : K) * s)) / (c₂ * (((2 : K) * c₁ * (v₁ : K)) + ((2 : K) * c₁) - ((3 : K) * s))))]⟩, ⟨1, 0, [(((-(3 : K) * c₁)) / ((8 : K) * c₂))]⟩⟩⟩ := by
  dsimp (config := { zeta := true, beta := true, iota := true, proj := true }) only [B1StepStgCond]
  try generalize h__d1 : ((v₁ : K) + (1 : K)) = d__1 at *
  try generalize h__d2 : (((2 : K) * c₁ * (v₁ : K)) + ((2 : K) * c₁) - ((3 : K) * s)) = d__2 at *
  try generalize h__d3 : (((2 : K) * c₁ * (v₁ : K)) + ((2 : K) * c₁) - s) = d__3 at *
  try generalize h__d4 : (((3 : K) * c₁ * (v₁ : K)) + ((3 : K) * c₁) + ((2 : K) * s)) = d__4 at *
  try generalize h__d5 : (((4 : K) * c₁ * s * (v₁ : K)) + ((4 : K) * c₁ * s) + ((2 : K) * s) - (3 : K)) = d__5 at *
  try generalize h__d6 : (((4 : K) * s) + (3 : K)) = d__6 at *
  try generalize h__d7 : (((4 : K) * s) - (3 : K)) = d__7 at *
  try generalize h__d8 : (((6 : K) * c₁ * s * (v₁ : K)) + ((6 : K) * c₁ * s) + ((3 : K) * s) - (4 : K)) = d__8 at *
  try generalize h__d9 : (((6 : K) * c₁ * (v₁ : K)) + ((6 : K) * c₁) + ((7 : K) * s)) = d__9 at *
  try generalize h__d10 : (((6 : K) * c₁ * (v₁ : K)) + ((6 : K) * c₁) + s) = d__10 at *
  try generalize h__d11 : (((8 : K) * s) + (9 : K)) = d__11 at *
  try generalize h__d12 : (((8 : K) * s) - (9 : K)) = d__12 at *
  try generalize h__d13 : ((c₂ * (v₁ : K)) + c₂ + ((2 : K) * s)) = d__13 at *
  refine ⟨⟨by omega, by omega, by omega, by omega, by omega, by omega,
      by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
      by omega, by omega, by omega, by omega⟩,
     ⟨by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero ((by norm_num : (-6 : K) ≠ 0)) hs) (mul_ne_zero (hc2) hs_nz2))⟩, by b1_jp,
      (by b1_om), by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (2 : K) ≠ 0)) hc1) hs) (mul_ne_zero (mul_ne_zero (hc2) hc2) hs_nz1))⟩, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (3 : K) ≠ 0)) hs) hc1) hc1) (mul_ne_zero (mul_ne_zero ((by norm_num : (2 : K) ≠ 0)) hc2) hs_nz1))⟩, by b1_jp,
      (by b1_om), by b1_jp⟩,
     ⟨⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-9 : K) ≠ 0)) hs) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (4 : K) ≠ 0)) hc2) hc2) hc2) hs_nz2) hs_nz1)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-9 : K) ≠ 0)) hs) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (4 : K) ≠ 0)) hc2) hc2) hc2) hs_nz2) hs_nz1)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-9 : K) ≠ 0)) hs) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (4 : K) ≠ 0)) hc2) hc2) hc2) hs_nz2) hs_nz1)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-6 : K) ≠ 0)) hc1) hs) (mul_ne_zero (mul_ne_zero (hc2) hs_nz2) hs_nz1)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-6 : K) ≠ 0)) hc1) hs) (mul_ne_zero (mul_ne_zero (hc2) hs_nz2) hs_nz1)), by b1_om, by b1_om, by b1_eq⟩,
      by b1_jp,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (3 : K) ≠ 0)) hc1) hc1) (mul_ne_zero (mul_ne_zero ((by norm_num : (8 : K) ≠ 0)) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩⟩,
     ⟨by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev⟩,
     ⟨by b1_jp, ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero ((by norm_num : (-6 : K) ≠ 0)) hs) (hs_nz2))⟩, by b1_jp, by b1_jp,
      by b1_jp, (by b1_om), by b1_jp,
      by b1_jp, by b1_jp, ⟨by b1_om, by b1_om, by b1_om, by b1_zto, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (hc1) hc1) hs_nz8) (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (8 : K) ≠ 0)) hc2) hc2) hs_nz1))⟩, by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_zto, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (3 : K) ≠ 0)) hc1) hc1) hc1) hc1) hs_nz9) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (16 : K) ≠ 0)) hc2) hc2) hc2) hc2) hs_nz2) hs_nz1))⟩, by b1_jp,
      (by b1_om), by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (9 : K) ≠ 0)) hs) hc1) hc1) hc1) hc1) hc1) hs_nz9) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (8 : K) ≠ 0)) hc2) hc2) hc2) hc2) hc2) hs_nz1) hs_nz2) hs_nz2))⟩, by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp⟩,
     ⟨⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-27 : K) ≠ 0)) hs) hc1) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (8 : K) ≠ 0)) hc2) hc2) hc2) hc2) hc2) hs_nz2) hs_nz1)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-27 : K) ≠ 0)) hs) hc1) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (8 : K) ≠ 0)) hc2) hc2) hc2) hc2) hc2) hs_nz2) hs_nz1)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-27 : K) ≠ 0)) hs) hc1) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (8 : K) ≠ 0)) hc2) hc2) hc2) hc2) hc2) hs_nz2) hs_nz1)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero ((by norm_num : (-1 : K) ≠ 0)) hs_nz9) (mul_ne_zero ((by norm_num : (3 : K) ≠ 0)) hs_nz2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero ((by norm_num : (-1 : K) ≠ 0)) hs_nz9) (mul_ne_zero ((by norm_num : (3 : K) ≠ 0)) hs_nz1)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero ((by norm_num : (-1 : K) ≠ 0)) hc2) (hc1)), by b1_om, by b1_om, by b1_eq⟩,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp⟩⟩

set_option linter.unusedVariables false in
set_option maxHeartbeats 2400000 in
private theorem c2b_eq1_L2_cond {K : Type u} [Field K] [CharZero K]
    (v₁ v₂ v₃ : ℤ) {c₁ c₂ s : K}
    (hc1 : c₁ ≠ 0) (hc2 : c₂ ≠ 0) (hs : s ≠ 0)
    (hv1 : 0 ≤ v₁)
    (hv2 : v₂ = v₁)
    (hv3 : v₃ = v₁ + 1)
    (hv_nz1 : ((v₁ : K) + (1 : K)) ≠ 0)
    (hs_nz1 : (((2 : K) * c₁ * (v₁ : K)) + ((2 : K) * c₁) - ((3 : K) * s)) ≠ 0)
    (hs_nz2 : (((2 : K) * c₁ * (v₁ : K)) + ((2 : K) * c₁) - s) ≠ 0)
    (hs_nz3 : (((3 : K) * c₁ * (v₁ : K)) + ((3 : K) * c₁) + ((2 : K) * s)) ≠ 0)
    (hs_nz4 : (((4 : K) * c₁ * s * (v₁ : K)) + ((4 : K) * c₁ * s) + ((2 : K) * s) - (3 : K)) ≠ 0)
    (hs_nz5 : (((4 : K) * s) + (3 : K)) ≠ 0)
    (hs_nz6 : (((4 : K) * s) - (3 : K)) ≠ 0)
    (hs_nz7 : (((6 : K) * c₁ * s * (v₁ : K)) + ((6 : K) * c₁ * s) + ((3 : K) * s) - (4 : K)) ≠ 0)
    (hs_nz8 : (((6 : K) * c₁ * (v₁ : K)) + ((6 : K) * c₁) + ((7 : K) * s)) ≠ 0)
    (hs_nz9 : (((6 : K) * c₁ * (v₁ : K)) + ((6 : K) * c₁) + s) ≠ 0)
    (hs_nz10 : (((8 : K) * s) + (9 : K)) ≠ 0)
    (hs_nz11 : (((8 : K) * s) - (9 : K)) ≠ 0)
    (hs_nz12 : ((c₂ * (v₁ : K)) + c₂ + ((2 : K) * s)) ≠ 0) :
    B1StepStgCond ⟨.XE (.TL), .XR, .XE (.TL), .XL, .XL, .XE (.TR), .XL, .XE (.TR), .XR, .XE (.TE 1), .XR, .XL, .XR, .XL, .XE (.TE 0), .XL⟩ (v₁) (v₁) (v₁ + 1) c₁ c₂
      ⟨(-2 * v₁ + v₂ - 1), (v₁ + 1), (-2 * v₁ - 1), (v₁ - v₂)⟩ ⟨(-v₁ - 1), (v₁ + 1), (-v₁ - v₂ - 1), (v₁ - v₂)⟩ ⟨0, (v₁ + 1), 1, (v₁ + 1)⟩
      ⟨⟨2, 1, [(-(2 : K) * (v₁ : K) * c₁ - (2 : K) * c₁ + s), ((v₁ : K) * (v₁ : K) * c₁ * c₁ + (v₁ : K) * c₁ * c₁ + (v₁ : K) * c₁ * s - (v₁ : K) * c₁ + c₁ * s - c₁ + s - (1 : K))]⟩, ⟨1, 0, [(-(2 : K) * (v₁ : K) * c₁ * c₂ - (2 : K) * c₁ * c₂ + c₂ * s)]⟩, ⟨1, 1, [(((-c₁)) / (c₂ * c₂))]⟩, ⟨2, 0, [(((-c₁)) / (c₂))]⟩⟩
      ⟨⟨2, 0, [(((-(6 : K) * (v₁ : K) * c₁ - (6 : K) * c₁ - s)) / ((3 : K) * (((2 : K) * c₁ * (v₁ : K)) + ((2 : K) * c₁) - s))), ((((8 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * s + (30 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ + (24 : K) * (v₁ : K) * c₁ * c₁ * s + (60 : K) * (v₁ : K) * c₁ * c₁ - (16 : K) * (v₁ : K) * c₁ * s * s - (47 : K) * (v₁ : K) * c₁ * s + (12 : K) * (v₁ : K) * c₁ + (16 : K) * c₁ * c₁ * s + (30 : K) * c₁ * c₁ - (16 : K) * c₁ * s * s - (47 : K) * c₁ * s + (12 : K) * c₁ + (12 : K) * s * s + (2 : K) * s)) / ((6 : K) * (((2 : K) * c₁ * (v₁ : K)) + ((2 : K) * c₁) - s) * (((2 : K) * c₁ * (v₁ : K)) + ((2 : K) * c₁) - s)))]⟩, ⟨1, -1, [((((12 : K) * (v₁ : K) * c₁ * c₂ + (12 : K) * c₁ * c₂ + (2 : K) * c₂ * s)) / ((9 : K)))]⟩, ⟨1, 1, [((((3 : K) * c₁)) / ((2 : K) * c₂ * c₂ * (((2 : K) * c₁ * (v₁ : K)) + ((2 : K) * c₁) - s)))]⟩, ⟨2, 0, [(((-c₁)) / (c₂))]⟩⟩
      ⟨⟨4, 1, [(3 : K)]⟩, ⟨2, 1, [(-(3 : K) * c₁)]⟩, ⟨4, 0, [((((2 : K) * s)) / (c₂))]⟩, ⟨2, 0, [(((-(2 : K) * c₁ * s)) / (c₂))]⟩⟩
      ⟨(-v₁ + v₃ - 1), v₃, (-v₂ + v₃), (v₁ - v₂ + v₃)⟩ ⟨(-2 * v₁ + v₂ - v₃ - 1), (v₁ - v₃ + 1), (-2 * v₁ - 1), (v₁ - v₂)⟩ ⟨(-v₃), (v₁ - v₃ + 1), 1, (v₁ + 1)⟩
      ⟨⟨2, 1, [((((2 : K) * (v₁ : K) * c₁ * c₁ + (2 : K) * c₁ * c₁ - c₁ * s)) / (c₂)), (((-(v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ - (v₁ : K) * c₁ * c₁ * c₁ - (v₁ : K) * c₁ * c₁ * s + (v₁ : K) * c₁ * c₁ - c₁ * c₁ * s + c₁ * c₁ - c₁ * s + c₁)) / (c₂))]⟩,
       ⟨2, 0, [((((6 : K) * (v₁ : K) * c₁ * c₁ + (6 : K) * c₁ * c₁ + c₁ * s)) / ((3 : K) * c₂ * (((2 : K) * c₁ * (v₁ : K)) + ((2 : K) * c₁) - s))), (((-(8 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * s - (30 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ - (24 : K) * (v₁ : K) * c₁ * c₁ * c₁ * s - (60 : K) * (v₁ : K) * c₁ * c₁ * c₁ + (16 : K) * (v₁ : K) * c₁ * c₁ * s * s + (47 : K) * (v₁ : K) * c₁ * c₁ * s - (12 : K) * (v₁ : K) * c₁ * c₁ - (16 : K) * c₁ * c₁ * c₁ * s - (30 : K) * c₁ * c₁ * c₁ + (16 : K) * c₁ * c₁ * s * s + (47 : K) * c₁ * c₁ * s - (12 : K) * c₁ * c₁ - (12 : K) * c₁ * s * s - (2 : K) * c₁ * s)) / ((6 : K) * c₂ * (((2 : K) * c₁ * (v₁ : K)) + ((2 : K) * c₁) - s) * (((2 : K) * c₁ * (v₁ : K)) + ((2 : K) * c₁) - s)))]⟩,
       ⟨1, 1, [(((-(6 : K) * c₁ * s)) / (c₂))]⟩,
       ⟨1, 1, [((((6 : K) * (v₁ : K) * c₁ + (6 : K) * c₁ + s)) / ((3 : K)))]⟩,
       ⟨1, 2, [(((-(3 : K) * c₁)) / (c₂ * c₂))]⟩,
       ⟨1, 2, [((((3 : K) * c₁ * c₁ * s)) / (c₂ * c₂ * c₂))]⟩,
       ⟨2, 0, [(((-(2 : K) * c₁ * s)) / (c₂ * c₂)), ((((3 : K) * c₁ * c₁ * s)) / (c₂ * c₂))]⟩,
       ⟨2, 0, [((((2 : K) * c₁ * c₁ * s)) / (c₂ * c₂))]⟩,
       ⟨2, 2, [(((-(6 : K) * (v₁ : K) * c₁ * c₁ - (6 : K) * c₁ * c₁ - c₁ * s)) / (c₂)), ((((6 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ + (6 : K) * (v₁ : K) * c₁ * c₁ * c₁ + (14 : K) * (v₁ : K) * c₁ * c₁ * s + (9 : K) * (v₁ : K) * c₁ * c₁ + (14 : K) * c₁ * c₁ * s + (9 : K) * c₁ * c₁ - (14 : K) * c₁ * s)) / ((2 : K) * c₂))]⟩,
       ⟨1, 1, [(((-(6 : K) * c₁ * c₁ * c₁ * s)) / (c₂ * c₂ * c₂))]⟩,
       ⟨1, 0, [((((12 : K) * (v₁ : K) * c₁ * c₁ * c₁ * s + (12 : K) * c₁ * c₁ * c₁ * s + (2 : K) * c₁ * c₁ * s * s)) / ((3 : K) * c₂))]⟩,
       ⟨2, 2, [((((6 : K) * (v₁ : K) * c₁ * c₁ * c₁ + (6 : K) * c₁ * c₁ * c₁ + c₁ * c₁ * s)) / (c₂)), (((-(6 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ - (6 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ - (14 : K) * (v₁ : K) * c₁ * c₁ * c₁ * s - (9 : K) * (v₁ : K) * c₁ * c₁ * c₁ - (14 : K) * c₁ * c₁ * c₁ * s - (9 : K) * c₁ * c₁ * c₁ + (14 : K) * c₁ * c₁ * s)) / ((2 : K) * c₂))]⟩,
       ⟨1, 0, [((((12 : K) * (v₁ : K) * c₁ * c₁ + (12 : K) * c₁ * c₁ + (2 : K) * c₁ * s)) / ((3 : K)))]⟩,
       ⟨1, 2, [(((-(12 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * s - (12 : K) * c₁ * c₁ * c₁ * c₁ * s - (2 : K) * c₁ * c₁ * c₁ * s * s)) / (c₂ * c₂ * c₂))]⟩,
       ⟨1, 0, [((((6 : K) * (v₁ : K) * c₁ * c₂ + (6 : K) * c₁ * c₂ + c₂ * s)) / ((3 : K)))]⟩,
       ⟨1, 1, [(((-(3 : K) * c₁)) / (c₂))]⟩,
       ⟨1, -2, [(((c₂ * c₂ * c₂)) / ((3 : K) * s * c₁ * c₁))]⟩,
       ⟨2, 0, [(-c₁)]⟩,
       ⟨1, 0, [(1 : K)]⟩,
       ⟨1, 0, [(1 : K)]⟩,
       ⟨2, 0, [(1 : K), (((-(3 : K) * c₁)) / ((2 : K)))]⟩,
       ⟨1, 0, [c₁]⟩,
       ⟨1, 0, [c₂]⟩,
       ⟨1, 0, [(1 : K)]⟩,
       ⟨1, 0, [c₁]⟩,
       ⟨1, 0, [c₂]⟩,
       ⟨1, 0, [(1 : K)]⟩,
       ⟨2, 0, [c₁, (((-(3 : K) * (v₁ : K) * c₁ * c₁)) / ((2 : K)))]⟩,
       ⟨1, 0, [c₂]⟩,
       ⟨1, 0, [(1 : K)]⟩,
       ⟨1, 2, [(((-(3 : K) * c₁ * c₁)) / (c₂ * c₂))]⟩,
       ⟨1, 1, [((((6 : K) * (v₁ : K) * c₁ + (6 : K) * c₁ + s)) / ((3 : K)))]⟩,
       ⟨1, 2, [((((6 : K) * (v₁ : K) * c₁ * c₁ + (6 : K) * c₁ * c₁ + c₁ * s)) / (c₂))]⟩,
       ⟨1, 2, [((((3 : K) * c₁ * c₁ * c₁ * s)) / (c₂ * c₂ * c₂))]⟩,
       ⟨1, 2, [((((3 : K) * c₁ * c₁ * s)) / (c₂ * c₂))]⟩,
       ⟨1, 0, [((((2 : K) * c₁ * c₁ * s)) / (c₂ * c₂))]⟩,
       ⟨1, 0, [(((-(4 : K) * c₁ * c₁ * c₁ * s * s)) / (c₂ * c₂ * c₂))]⟩,
       ⟨1, 1, [((((3 : K) * (v₁ : K) * c₁ * c₁ * c₁ * s + (3 : K) * c₁ * c₁ * c₁ * s)) / (c₂ * c₂))]⟩,
       ⟨1, 3, [((((9 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s + (9 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s)) / (c₂ * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 3, [(((-(18 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s)) / (c₂ * c₂ * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 5, [((((27 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s + (27 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s)) / (c₂ * c₂ * c₂ * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 4, [(((-(27 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (27 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s)) / (c₂ * c₂ * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 3, [(((-(9 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ * s - (9 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ * s - (18 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s)) / (c₂ * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 3, [(((-(9 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ * s - (9 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ * s - (18 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s)) / (c₂ * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 2, [((((3 : K) * (v₁ : K) * c₁ * c₁ + (3 : K) * c₁ * c₁)) / ((2 : K) * c₂))]⟩,
       ⟨1, 1, [(((-(3 : K) * (v₁ : K) * c₁ - (3 : K) * c₁)) / ((2 : K)))]⟩,
       ⟨1, 0, [(((-(v₁ : K) * c₂ * c₂ - c₂ * c₂ - (2 : K) * c₂ * s)) / ((2 : K) * c₁ * s))]⟩,
       ⟨1, -2, [((((2 : K) * c₂)) / ((3 : K) * ((v₁ : K) + (1 : K)) * c₁ * c₁))]⟩,
       ⟨1, -1, [(((-(2 : K))) / ((3 : K) * c₁ * ((v₁ : K) + (1 : K))))]⟩,
       ⟨1, 0, [(((-(2 : K) * c₁ * s)) / (c₂ * ((c₂ * (v₁ : K)) + c₂ + ((2 : K) * s))))]⟩,
       ⟨⟨1, -1, [((((12 : K) * (v₁ : K) * c₁ * c₂ + (12 : K) * c₁ * c₂ + (2 : K) * c₂ * s)) / ((9 : K) * ((v₁ : K) + (1 : K)) * c₁ * c₁))]⟩, ⟨1, -1, [(((-(12 : K) * (v₁ : K) * c₁ * c₂ - (12 : K) * c₁ * c₂ - (2 : K) * c₂ * s)) / ((9 : K) * c₁ * ((v₁ : K) + (1 : K))))]⟩, ⟨1, 0, [(((-(2 : K))) / (c₁ * c₂ * ((v₁ : K) + (1 : K))))]⟩, ⟨1, 0, [(((2 : K)) / (c₂ * ((v₁ : K) + (1 : K))))]⟩⟩,
       ⟨⟨1, 2, [((((3 : K) * (v₁ : K) * c₁ * c₁ + (3 : K) * c₁ * c₁)) / ((2 : K) * c₂))]⟩, ⟨1, 0, [(((-(v₁ : K) * c₁ * c₂ - c₁ * c₂)) / (((c₂ * (v₁ : K)) + c₂ + ((2 : K) * s))))]⟩, ⟨1, 2, [((((3 : K) * c₁ * c₁ * s)) / (c₂ * c₂ * c₂))]⟩, ⟨1, 0, [(((-(2 : K) * c₁ * s)) / (c₂ * ((c₂ * (v₁ : K)) + c₂ + ((2 : K) * s))))]⟩⟩,
       ⟨⟨1, 1, [(((-(3 : K) * (v₁ : K) * c₁ - (3 : K) * c₁)) / ((2 : K)))]⟩, ⟨1, 1, [((((3 : K) * (v₁ : K) * c₁ * c₁ + (3 : K) * c₁ * c₁)) / ((2 : K)))]⟩, ⟨1, 0, [((((v₁ : K) * c₂ + c₂ + (2 : K) * s)) / (c₂))]⟩, ⟨1, 0, [(((-(v₁ : K) * c₁ * c₂ - c₁ * c₂ - (2 : K) * c₁ * s)) / (c₂))]⟩⟩⟩ := by
  dsimp (config := { zeta := true, beta := true, iota := true, proj := true }) only [B1StepStgCond]
  try generalize h__d1 : ((v₁ : K) + (1 : K)) = d__1 at *
  try generalize h__d2 : (((2 : K) * c₁ * (v₁ : K)) + ((2 : K) * c₁) - ((3 : K) * s)) = d__2 at *
  try generalize h__d3 : (((2 : K) * c₁ * (v₁ : K)) + ((2 : K) * c₁) - s) = d__3 at *
  try generalize h__d4 : (((3 : K) * c₁ * (v₁ : K)) + ((3 : K) * c₁) + ((2 : K) * s)) = d__4 at *
  try generalize h__d5 : (((4 : K) * c₁ * s * (v₁ : K)) + ((4 : K) * c₁ * s) + ((2 : K) * s) - (3 : K)) = d__5 at *
  try generalize h__d6 : (((4 : K) * s) + (3 : K)) = d__6 at *
  try generalize h__d7 : (((4 : K) * s) - (3 : K)) = d__7 at *
  try generalize h__d8 : (((6 : K) * c₁ * s * (v₁ : K)) + ((6 : K) * c₁ * s) + ((3 : K) * s) - (4 : K)) = d__8 at *
  try generalize h__d9 : (((6 : K) * c₁ * (v₁ : K)) + ((6 : K) * c₁) + ((7 : K) * s)) = d__9 at *
  try generalize h__d10 : (((6 : K) * c₁ * (v₁ : K)) + ((6 : K) * c₁) + s) = d__10 at *
  try generalize h__d11 : (((8 : K) * s) + (9 : K)) = d__11 at *
  try generalize h__d12 : (((8 : K) * s) - (9 : K)) = d__12 at *
  try generalize h__d13 : ((c₂ * (v₁ : K)) + c₂ + ((2 : K) * s)) = d__13 at *
  refine ⟨⟨by omega, by omega, by omega, by omega, by omega, by omega,
      by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
      by omega, by omega, by omega, by omega⟩,
     ⟨by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero ((by norm_num : (-3 : K) ≠ 0)) hc1) (mul_ne_zero (hc2) hc2))⟩, by b1_jp,
      (by b1_om), by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-2 : K) ≠ 0)) hc1) hs) (mul_ne_zero (hc2) hc2))⟩, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (2 : K) ≠ 0)) hc1) hs_nz9) ((by norm_num : (3 : K) ≠ 0)))⟩, by b1_jp,
      (by b1_om), by b1_jp⟩,
     ⟨⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-2 : K) ≠ 0)) hs) hc1) hc1) hc1) hs_nz9) (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-2 : K) ≠ 0)) hs) hc1) hc1) hc1) hs_nz9) (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-2 : K) ≠ 0)) hs) hc1) hc1) hc1) hs_nz9) (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-1 : K) ≠ 0)) hc1) hs_nz9) (hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-1 : K) ≠ 0)) hc1) hs_nz9) (hc2)), by b1_om, by b1_om, by b1_eq⟩,
      by b1_jp,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (2 : K) ≠ 0)) hs) hc1) hc1) (mul_ne_zero (hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩⟩,
     ⟨by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev⟩,
     ⟨by b1_jp, ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero (hs_nz9) ((by norm_num : (3 : K) ≠ 0)))⟩, by b1_jp, by b1_jp,
      by b1_jp, (by b1_om), by b1_jp,
      by b1_jp, by b1_jp, ⟨by b1_om, by b1_om, by b1_om, by b1_zto, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (3 : K) ≠ 0)) hs) hv_nz1) hc1) hc1) hc1) (mul_ne_zero (hc2) hc2))⟩, by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_zto, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-9 : K) ≠ 0)) hs) hc1) hc1) hc1) hc1) hc1) hs_nz12) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2) hc2) hc2))⟩, by b1_jp,
      (by b1_om), by b1_jp⟩,
     ⟨⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (18 : K) ≠ 0)) hs) hs) hc1) hc1) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (18 : K) ≠ 0)) hs) hs) hc1) hc1) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (18 : K) ≠ 0)) hs) hs) hc1) hc1) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (3 : K) ≠ 0)) hv_nz1) hc1) hc1) (mul_ne_zero ((by norm_num : (2 : K) ≠ 0)) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-3 : K) ≠ 0)) hc1) hv_nz1) ((by norm_num : (2 : K) ≠ 0))), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-1 : K) ≠ 0)) hc2) hs_nz12) (mul_ne_zero (mul_ne_zero ((by norm_num : (2 : K) ≠ 0)) hc1) hs)), by b1_om, by b1_om, by b1_eq⟩,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp⟩⟩

set_option linter.unusedVariables false in
set_option maxHeartbeats 2400000 in
private theorem c2b_eq1_L3_cond {K : Type u} [Field K] [CharZero K]
    (v₁ v₂ v₃ : ℤ) {c₁ c₂ s : K}
    (hc1 : c₁ ≠ 0) (hc2 : c₂ ≠ 0) (hs : s ≠ 0)
    (hv1 : 0 ≤ v₁)
    (hv2 : v₂ = v₁)
    (hv3 : v₃ = v₁ + 1)
    (hv_nz1 : ((v₁ : K) + (1 : K)) ≠ 0)
    (hs_nz1 : (((2 : K) * c₁ * (v₁ : K)) + ((2 : K) * c₁) - ((3 : K) * s)) ≠ 0)
    (hs_nz2 : (((2 : K) * c₁ * (v₁ : K)) + ((2 : K) * c₁) - s) ≠ 0)
    (hs_nz3 : (((3 : K) * c₁ * (v₁ : K)) + ((3 : K) * c₁) + ((2 : K) * s)) ≠ 0)
    (hs_nz4 : (((4 : K) * c₁ * s * (v₁ : K)) + ((4 : K) * c₁ * s) + ((2 : K) * s) - (3 : K)) ≠ 0)
    (hs_nz5 : (((4 : K) * s) + (3 : K)) ≠ 0)
    (hs_nz6 : (((4 : K) * s) - (3 : K)) ≠ 0)
    (hs_nz7 : (((6 : K) * c₁ * s * (v₁ : K)) + ((6 : K) * c₁ * s) + ((3 : K) * s) - (4 : K)) ≠ 0)
    (hs_nz8 : (((6 : K) * c₁ * (v₁ : K)) + ((6 : K) * c₁) + ((7 : K) * s)) ≠ 0)
    (hs_nz9 : (((6 : K) * c₁ * (v₁ : K)) + ((6 : K) * c₁) + s) ≠ 0)
    (hs_nz10 : (((8 : K) * s) + (9 : K)) ≠ 0)
    (hs_nz11 : (((8 : K) * s) - (9 : K)) ≠ 0)
    (hs_nz12 : ((c₂ * (v₁ : K)) + c₂ + ((2 : K) * s)) ≠ 0) :
    B1StepStgCond ⟨.XE (.TL), .XR, .XE (.TL), .XL, .XL, .XE (.TR), .XL, .XE (.TE 0), .XE (.TL), .XE (.TE 0), .XR, .XL, .XE (.TR), .XL, .XE (.TE 0), .XE (.TL)⟩ (v₁) (v₁) (v₁ + 1) c₁ c₂
      ⟨(-2 * v₁ + 2 * v₂ - v₃), (-v₁ + 2 * v₂ - v₃ + 1), (-2 * v₁ + v₂), (-v₁ + v₂)⟩ ⟨(-v₁ - 1), (-v₁ + 2 * v₂ - v₃ + 1), (-v₁ - v₂ + v₃ - 1), (-v₁ + v₂)⟩ ⟨(-v₃), (v₁ - v₃ + 1), 1, (v₁ + 1)⟩
      ⟨⟨1, 1, [(((-(2 : K) * (v₁ : K) * c₁ - (2 : K) * c₁ + (3 : K) * s)) / ((2 : K)))]⟩, ⟨1, 1, [((((2 : K) * (v₁ : K) * c₁ * c₁ + (2 : K) * c₁ * c₁ - (3 : K) * c₁ * s)) / ((3 : K)))]⟩, ⟨1, 0, [(((1 : K)) / ((2 : K) * c₂))]⟩, ⟨1, 0, [(((-c₁)) / ((3 : K) * c₂))]⟩⟩
      ⟨⟨1, 0, [(((-(6 : K) * (v₁ : K) * c₁ - (6 : K) * c₁ - s)) / ((3 : K) * (((2 : K) * c₁ * (v₁ : K)) + ((2 : K) * c₁) - ((3 : K) * s))))]⟩, ⟨1, 0, [(((-(6 : K) * (v₁ : K) * c₁ * c₁ - (6 : K) * c₁ * c₁ - c₁ * s)) / ((16 : K) * s))]⟩, ⟨1, 0, [(((-(2 : K) * s)) / (c₂ * (((2 : K) * c₁ * (v₁ : K)) + ((2 : K) * c₁) - ((3 : K) * s))))]⟩, ⟨1, 0, [(((-(3 : K) * c₁)) / ((8 : K) * c₂))]⟩⟩
      ⟨⟨1, 1, [(((-(3 : K) * (v₁ : K) * c₁ - (3 : K) * c₁)) / ((2 : K)))]⟩, ⟨1, 1, [((((3 : K) * (v₁ : K) * c₁ * c₁ + (3 : K) * c₁ * c₁)) / ((2 : K)))]⟩, ⟨1, 0, [((((v₁ : K) * c₂ + c₂ + (2 : K) * s)) / (c₂))]⟩, ⟨1, 0, [(((-(v₁ : K) * c₁ * c₂ - c₁ * c₂ - (2 : K) * c₁ * s)) / (c₂))]⟩⟩
      ⟨(-v₁ - 1), (-2 * v₁ + 2 * v₂), (-v₂), (-v₁ + v₂)⟩ ⟨(-2 * v₁ + 2 * v₂ - v₃), (-v₁ + 2 * v₂ - v₃ + 1), (-2 * v₁ + v₂), (-v₁ + v₂)⟩ ⟨(-v₃), (v₁ - v₃ + 1), 1, (v₁ + 1)⟩
      ⟨⟨1, 1, [((((2 : K) * (v₁ : K) * c₁ * c₁ + (2 : K) * c₁ * c₁ - (3 : K) * c₁ * s)) / ((6 : K) * c₂))]⟩,
       ⟨1, 0, [((((6 : K) * (v₁ : K) * c₁ * c₁ + (6 : K) * c₁ * c₁ + c₁ * s)) / ((8 : K) * c₂ * (((2 : K) * c₁ * (v₁ : K)) + ((2 : K) * c₁) - ((3 : K) * s))))]⟩,
       ⟨1, 1, [((((3 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₂ + (6 : K) * (v₁ : K) * c₁ * c₁ * c₂ + (6 : K) * (v₁ : K) * c₁ * c₁ * s + (3 : K) * c₁ * c₁ * c₂ + (6 : K) * c₁ * c₁ * s)) / ((2 : K) * c₂))]⟩,
       ⟨1, 1, [((((6 : K) * (v₁ : K) * c₁ + (6 : K) * c₁ + s)) / ((6 : K)))]⟩,
       ⟨1, 1, [(((-(3 : K) * (v₁ : K) * c₁ - (3 : K) * c₁)) / ((4 : K) * c₂))]⟩,
       ⟨1, 1, [(((-(v₁ : K) * c₁ * c₂ * s - c₁ * c₂ * s - (2 : K) * c₁ * s * s)) / (c₂ * c₂))]⟩,
       ⟨1, 0, [(((-(v₁ : K) * c₁ * c₂ - c₁ * c₂ - (2 : K) * c₁ * s)) / ((3 : K) * c₂ * c₂))]⟩,
       ⟨1, 0, [((((3 : K) * (v₁ : K) * c₁ * c₁ * c₂ + (3 : K) * c₁ * c₁ * c₂ + (6 : K) * c₁ * c₁ * s)) / ((8 : K) * c₂ * c₂))]⟩,
       ⟨1, 2, [((((6 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ + (12 : K) * (v₁ : K) * c₁ * c₁ * c₁ + (v₁ : K) * c₁ * c₁ * s + (6 : K) * c₁ * c₁ * c₁ + c₁ * c₁ * s)) / ((12 : K) * c₂))]⟩,
       ⟨1, 1, [((((3 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₂ + (6 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₂ + (6 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * s + (3 : K) * c₁ * c₁ * c₁ * c₁ * c₂ + (6 : K) * c₁ * c₁ * c₁ * c₁ * s)) / ((16 : K) * c₂ * c₂ * c₂))]⟩,
       ⟨1, 1, [(((-(6 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₂ - (12 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₂ - (12 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * s - (v₁ : K) * c₁ * c₁ * c₁ * c₂ * s - (6 : K) * c₁ * c₁ * c₁ * c₁ * c₂ - (12 : K) * c₁ * c₁ * c₁ * c₁ * s - c₁ * c₁ * c₁ * c₂ * s - (2 : K) * c₁ * c₁ * c₁ * s * s)) / ((24 : K) * c₂ * c₂))]⟩,
       ⟨1, 2, [(((-(18 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ - (36 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ - (3 : K) * (v₁ : K) * c₁ * c₁ * c₁ * s - (18 : K) * c₁ * c₁ * c₁ * c₁ - (3 : K) * c₁ * c₁ * c₁ * s)) / ((32 : K) * c₂))]⟩,
       ⟨1, 1, [((((6 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ + (12 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ + (v₁ : K) * c₁ * c₁ * c₁ * s + (6 : K) * c₁ * c₁ * c₁ * c₁ + c₁ * c₁ * c₁ * s)) / ((32 : K) * c₂ * s))]⟩,
       ⟨1, 2, [((((6 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ + (18 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ + (12 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s + (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₂ * s + (18 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ + (24 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s + (2 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₂ * s + (2 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * s * s + (6 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ + (12 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s + c₁ * c₁ * c₁ * c₁ * c₂ * s + (2 : K) * c₁ * c₁ * c₁ * c₁ * s * s)) / ((32 : K) * c₂ * c₂ * c₂))]⟩,
       ⟨1, 1, [(((-(6 : K) * (v₁ : K) * c₁ * c₁ - (6 : K) * c₁ * c₁ - c₁ * s)) / ((9 : K)))]⟩,
       ⟨1, 1, [((((v₁ : K) * c₁ * c₁ + c₁ * c₁)) / ((2 : K) * c₂))]⟩,
       ⟨1, -1, [(((-c₂ * c₂)) / (c₁ * s * ((c₂ * (v₁ : K)) + c₂ + ((2 : K) * s))))]⟩,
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
       ⟨1, 1, [(((-(3 : K) * (v₁ : K) * c₁ * c₁ - (3 : K) * c₁ * c₁)) / ((4 : K) * c₂))]⟩,
       ⟨1, 1, [((((3 : K) * (v₁ : K) * c₁ + (3 : K) * c₁ + (2 : K) * s)) / ((12 : K)))]⟩,
       ⟨1, 2, [(((-(3 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ - (6 : K) * (v₁ : K) * c₁ * c₁ * c₁ - (2 : K) * (v₁ : K) * c₁ * c₁ * s - (3 : K) * c₁ * c₁ * c₁ - (2 : K) * c₁ * c₁ * s)) / ((24 : K) * c₂))]⟩,
       ⟨1, 1, [(((-(v₁ : K) * c₁ * c₁ * c₂ * s - c₁ * c₁ * c₂ * s - (2 : K) * c₁ * c₁ * s * s)) / (c₂ * c₂))]⟩,
       ⟨1, 0, [(1 : K)]⟩,
       ⟨1, 0, [((((3 : K) * (v₁ : K) * c₁ * c₁ * c₂ + (3 : K) * c₁ * c₁ * c₂ + (6 : K) * c₁ * c₁ * s)) / ((8 : K) * c₂ * c₂))]⟩,
       ⟨1, 0, [(((-(v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₂ * c₂ - (2 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₂ * c₂ - (4 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₂ * s - c₁ * c₁ * c₁ * c₂ * c₂ - (4 : K) * c₁ * c₁ * c₁ * c₂ * s - (4 : K) * c₁ * c₁ * c₁ * s * s)) / ((8 : K) * c₂ * c₂ * c₂))]⟩,
       ⟨1, 0, [((((v₁ : K) * c₁ * c₁ * c₂ + c₁ * c₁ * c₂ + (2 : K) * c₁ * c₁ * s)) / ((24 : K) * c₂ * c₂))]⟩,
       ⟨1, 1, [(((-(v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₂ * c₂ * s - (2 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₂ * c₂ * s - (4 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₂ * s * s - c₁ * c₁ * c₁ * c₁ * c₂ * c₂ * s - (4 : K) * c₁ * c₁ * c₁ * c₁ * c₂ * s * s - (4 : K) * c₁ * c₁ * c₁ * c₁ * s * s * s)) / ((24 : K) * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 2, [(((-(3 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ * c₂ * s - (9 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ * c₂ * s - (12 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ * s * s - (9 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ * c₂ * s - (24 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ * s * s - (12 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s - (3 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ * c₂ * s - (12 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ * s * s - (12 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s)) / ((16 : K) * c₂ * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 2, [(((-(v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ * c₂ * s - (3 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ * c₂ * s - (4 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ * s * s - (3 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ * c₂ * s - (8 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ * s * s - (4 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s - c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ * c₂ * s - (4 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ * s * s - (4 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s)) / ((32 : K) * c₂ * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 2, [(((-(v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ * c₂ * s - (3 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ * c₂ * s - (4 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ * s * s - (3 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ * c₂ * s - (8 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ * s * s - (4 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s - c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ * c₂ * s - (4 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ * s * s - (4 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s)) / ((48 : K) * c₂ * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 1, [((((5 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₂ + (10 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₂ + (10 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * s + (5 : K) * c₁ * c₁ * c₁ * c₁ * c₂ + (10 : K) * c₁ * c₁ * c₁ * c₁ * s)) / ((32 : K) * c₂ * c₂ * c₂))]⟩,
       ⟨1, 1, [((((5 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₂ + (10 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₂ + (10 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * s + (5 : K) * c₁ * c₁ * c₁ * c₁ * c₂ + (10 : K) * c₁ * c₁ * c₁ * c₁ * s)) / ((32 : K) * c₂ * c₂ * c₂))]⟩,
       ⟨1, 0, [(((-(1 : K))) / ((6 : K)))]⟩,
       ⟨1, 0, [(((-(1 : K))) / ((9 : K)))]⟩,
       ⟨1, -1, [((((5 : K) * c₂ * c₂)) / ((6 : K) * s * c₁ * c₁ * ((c₂ * (v₁ : K)) + c₂ + ((2 : K) * s))))]⟩,
       ⟨1, 0, [(-(6 : K))]⟩,
       ⟨1, 0, [(-(9 : K))]⟩,
       ⟨1, 1, [((((6 : K) * (v₁ : K) * c₁ * c₁ * c₂ * s + (6 : K) * c₁ * c₁ * c₂ * s + (12 : K) * c₁ * c₁ * s * s)) / ((5 : K) * c₂ * c₂))]⟩,
       ⟨⟨1, 1, [(-(6 : K) * (v₁ : K) * c₁ - (6 : K) * c₁ - s)]⟩, ⟨1, 1, [((6 : K) * (v₁ : K) * c₁ * c₁ + (6 : K) * c₁ * c₁ + c₁ * s)]⟩, ⟨1, 1, [((((9 : K) * (v₁ : K) * c₁ + (9 : K) * c₁)) / ((2 : K) * c₂))]⟩, ⟨1, 1, [(((-(9 : K) * (v₁ : K) * c₁ * c₁ - (9 : K) * c₁ * c₁)) / ((2 : K) * c₂))]⟩⟩,
       ⟨⟨1, 0, [(((-(1 : K))) / ((6 : K)))]⟩, ⟨1, 0, [((c₁) / ((5 : K)))]⟩, ⟨1, 1, [(((-(v₁ : K) * c₁ * c₂ * s - c₁ * c₂ * s - (2 : K) * c₁ * s * s)) / (c₂ * c₂))]⟩, ⟨1, 1, [((((6 : K) * (v₁ : K) * c₁ * c₁ * c₂ * s + (6 : K) * c₁ * c₁ * c₂ * s + (12 : K) * c₁ * c₁ * s * s)) / ((5 : K) * c₂ * c₂))]⟩⟩,
       ⟨⟨1, 0, [(((-(1 : K))) / ((9 : K)))]⟩, ⟨1, 0, [((c₁) / ((8 : K)))]⟩, ⟨1, -1, [(((-(5 : K))) / ((18 : K) * c₁ * s))]⟩, ⟨1, -1, [(((5 : K)) / ((16 : K) * s))]⟩⟩⟩ := by
  dsimp (config := { zeta := true, beta := true, iota := true, proj := true }) only [B1StepStgCond]
  try generalize h__d1 : ((v₁ : K) + (1 : K)) = d__1 at *
  try generalize h__d2 : (((2 : K) * c₁ * (v₁ : K)) + ((2 : K) * c₁) - ((3 : K) * s)) = d__2 at *
  try generalize h__d3 : (((2 : K) * c₁ * (v₁ : K)) + ((2 : K) * c₁) - s) = d__3 at *
  try generalize h__d4 : (((3 : K) * c₁ * (v₁ : K)) + ((3 : K) * c₁) + ((2 : K) * s)) = d__4 at *
  try generalize h__d5 : (((4 : K) * c₁ * s * (v₁ : K)) + ((4 : K) * c₁ * s) + ((2 : K) * s) - (3 : K)) = d__5 at *
  try generalize h__d6 : (((4 : K) * s) + (3 : K)) = d__6 at *
  try generalize h__d7 : (((4 : K) * s) - (3 : K)) = d__7 at *
  try generalize h__d8 : (((6 : K) * c₁ * s * (v₁ : K)) + ((6 : K) * c₁ * s) + ((3 : K) * s) - (4 : K)) = d__8 at *
  try generalize h__d9 : (((6 : K) * c₁ * (v₁ : K)) + ((6 : K) * c₁) + ((7 : K) * s)) = d__9 at *
  try generalize h__d10 : (((6 : K) * c₁ * (v₁ : K)) + ((6 : K) * c₁) + s) = d__10 at *
  try generalize h__d11 : (((8 : K) * s) + (9 : K)) = d__11 at *
  try generalize h__d12 : (((8 : K) * s) - (9 : K)) = d__12 at *
  try generalize h__d13 : ((c₂ * (v₁ : K)) + c₂ + ((2 : K) * s)) = d__13 at *
  refine ⟨⟨by omega, by omega, by omega, by omega, by omega, by omega,
      by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
      by omega, by omega, by omega, by omega⟩,
     ⟨by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-3 : K) ≠ 0)) hc1) hv_nz1) (mul_ne_zero ((by norm_num : (4 : K) ≠ 0)) hc2))⟩, by b1_jp,
      (by b1_om), by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-1 : K) ≠ 0)) hc1) hs_nz12) (mul_ne_zero (mul_ne_zero ((by norm_num : (3 : K) ≠ 0)) hc2) hc2))⟩, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hv_nz1) hc1) hc1) hc1) hs_nz9) (mul_ne_zero (mul_ne_zero ((by norm_num : (32 : K) ≠ 0)) hc2) hs))⟩, by b1_jp,
      (by b1_om), by b1_jp⟩,
     ⟨⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hv_nz1) hc1) hc1) hc1) hc1) hs_nz9) hs_nz12) (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (32 : K) ≠ 0)) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hv_nz1) hc1) hc1) hc1) hc1) hs_nz9) hs_nz12) (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (32 : K) ≠ 0)) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hv_nz1) hc1) hc1) hc1) hc1) hs_nz9) hs_nz12) (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (32 : K) ≠ 0)) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hv_nz1) hc1) hc1) hs_nz9) (mul_ne_zero ((by norm_num : (12 : K) ≠ 0)) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hv_nz1) hc1) hc1) hs_nz9) (mul_ne_zero ((by norm_num : (12 : K) ≠ 0)) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      by b1_jp,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (3 : K) ≠ 0)) hc1) hc1) hs_nz12) (mul_ne_zero (mul_ne_zero ((by norm_num : (8 : K) ≠ 0)) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩⟩,
     ⟨by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev⟩,
     ⟨by b1_jp, ⟨by b1_om, by b1_om, by b1_om, by b1_zto, by b1_nz_goal (div_ne_zero (hs_nz3) ((by norm_num : (12 : K) ≠ 0)))⟩, by b1_jp, by b1_jp,
      by b1_jp, ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (by norm_num : (1 : K) ≠ 0)⟩, by b1_jp,
      by b1_jp, by b1_jp, ⟨by b1_om, by b1_om, by b1_om, by b1_zto, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (hc1) hc1) hs_nz12) (mul_ne_zero (mul_ne_zero ((by norm_num : (24 : K) ≠ 0)) hc2) hc2))⟩, by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-1 : K) ≠ 0)) hv_nz1) hs) hc1) hc1) hc1) hc1) hc1) hc1) hs_nz12) hs_nz12) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (32 : K) ≠ 0)) hc2) hc2) hc2) hc2) hc2))⟩, by b1_jp,
      (by b1_om), by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_zto, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (5 : K) ≠ 0)) hv_nz1) hc1) hc1) hc1) hc1) hs_nz12) (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (32 : K) ≠ 0)) hc2) hc2) hc2))⟩, by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (5 : K) ≠ 0)) hv_nz1) hc1) hc1) hc1) hc1) hs_nz12) (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (32 : K) ≠ 0)) hc2) hc2) hc2))⟩, by b1_jp⟩,
     ⟨⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (3 : K) ≠ 0)) hv_nz1) hs) hc1) hc1) hc1) hc1) hc1) hc1) hs_nz12) hs_nz12) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (16 : K) ≠ 0)) hc2) hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (3 : K) ≠ 0)) hv_nz1) hs) hc1) hc1) hc1) hc1) hc1) hc1) hs_nz12) hs_nz12) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (16 : K) ≠ 0)) hc2) hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (3 : K) ≠ 0)) hv_nz1) hs) hc1) hc1) hc1) hc1) hc1) hc1) hs_nz12) hs_nz12) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (16 : K) ≠ 0)) hc2) hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero ((by norm_num : (-1 : K) ≠ 0)) ((by norm_num : (6 : K) ≠ 0))), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero ((by norm_num : (-1 : K) ≠ 0)) ((by norm_num : (9 : K) ≠ 0))), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (5 : K) ≠ 0)) hc2) hc2) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (6 : K) ≠ 0)) hs) hc1) hc1) hs_nz12)), by b1_om, by b1_om, by b1_eq⟩,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp⟩⟩

set_option linter.unusedVariables false in
set_option maxHeartbeats 2400000 in
private theorem c2b_eq1_R0_cond {K : Type u} [Field K] [CharZero K]
    (v₁ v₂ v₃ : ℤ) {c₁ c₂ s : K}
    (hc1 : c₁ ≠ 0) (hc2 : c₂ ≠ 0) (hs : s ≠ 0)
    (hv1 : 0 ≤ v₁)
    (hv2 : v₂ = v₁)
    (hv3 : v₃ = v₁ + 1)
    (hv_nz1 : ((v₁ : K) + (1 : K)) ≠ 0)
    (hs_nz1 : (((2 : K) * c₁ * (v₁ : K)) + ((2 : K) * c₁) - ((3 : K) * s)) ≠ 0)
    (hs_nz2 : (((2 : K) * c₁ * (v₁ : K)) + ((2 : K) * c₁) - s) ≠ 0)
    (hs_nz3 : (((3 : K) * c₁ * (v₁ : K)) + ((3 : K) * c₁) + ((2 : K) * s)) ≠ 0)
    (hs_nz4 : (((4 : K) * c₁ * s * (v₁ : K)) + ((4 : K) * c₁ * s) + ((2 : K) * s) - (3 : K)) ≠ 0)
    (hs_nz5 : (((4 : K) * s) + (3 : K)) ≠ 0)
    (hs_nz6 : (((4 : K) * s) - (3 : K)) ≠ 0)
    (hs_nz7 : (((6 : K) * c₁ * s * (v₁ : K)) + ((6 : K) * c₁ * s) + ((3 : K) * s) - (4 : K)) ≠ 0)
    (hs_nz8 : (((6 : K) * c₁ * (v₁ : K)) + ((6 : K) * c₁) + ((7 : K) * s)) ≠ 0)
    (hs_nz9 : (((6 : K) * c₁ * (v₁ : K)) + ((6 : K) * c₁) + s) ≠ 0)
    (hs_nz10 : (((8 : K) * s) + (9 : K)) ≠ 0)
    (hs_nz11 : (((8 : K) * s) - (9 : K)) ≠ 0)
    (hs_nz12 : ((c₂ * (v₁ : K)) + c₂ + ((2 : K) * s)) ≠ 0) :
    B1StepStgCond ⟨.XE (.TL), .XR, .XE (.TL), .XL, .XL, .XE (.TR), .XL, .XR, .XE (.TL), .XE (.TE 1), .XR, .XL, .XE (.TR), .XL, .XE (.TL), .XE (.TL)⟩ (v₁) (v₁) (v₁ + 1) c₁ c₂
      ⟨(-v₁ - 1), 0, (-v₁), 0⟩ ⟨(-v₁ - 1), 0, (-v₁), 0⟩ ⟨0, (v₁ + 1), 1, (v₁ + 1)⟩
      ⟨⟨4, 1, [((2 : K) * s)]⟩, ⟨3, 1, [(-c₁ * s), (c₁ * s * s), (-c₁ * s * s * s)]⟩, ⟨4, 0, [(((1 : K)) / (c₂))]⟩, ⟨3, 0, [(((-c₁)) / ((2 : K) * c₂)), (((c₁ * s)) / ((2 : K) * c₂)), (((-c₁ * s * s)) / ((2 : K) * c₂))]⟩⟩
      ⟨⟨4, 1, [(3 : K)]⟩, ⟨2, 1, [(((-(3 : K) * c₁)) / ((2 : K))), ((((9 : K) * c₁)) / ((4 : K)))]⟩, ⟨4, 0, [(((1 : K)) / (c₂))]⟩, ⟨2, 0, [(((-c₁)) / ((2 : K) * c₂)), ((((3 : K) * c₁)) / ((4 : K) * c₂))]⟩⟩
      ⟨⟨4, 1, [(3 : K)]⟩, ⟨2, 1, [(-(3 : K) * c₁)]⟩, ⟨4, 0, [((((2 : K) * s)) / (c₂))]⟩, ⟨2, 0, [(((-(2 : K) * c₁ * s)) / (c₂))]⟩⟩
      ⟨(-v₃), (-v₁ + v₃ - 1), (v₁ - v₃ + 2), v₃⟩ ⟨(-2 * v₁ + v₃ - 2), (-v₁ + v₃ - 1), (-v₁), 0⟩ ⟨(-v₃), (v₁ - v₃ + 1), 1, (v₁ + 1)⟩
      ⟨⟨2, 1, [(((-c₁ * s)) / (c₂)), (((c₁ * s * s)) / (c₂))]⟩,
       ⟨2, 1, [(((-(3 : K) * c₁)) / ((2 : K) * c₂)), ((((9 : K) * c₁)) / ((4 : K) * c₂))]⟩,
       ⟨1, 1, [(((-(6 : K) * c₁ * s)) / (c₂))]⟩,
       ⟨1, 2, [((6 : K) * s)]⟩,
       ⟨1, 1, [(((3 : K)) / (c₂))]⟩,
       ⟨1, 1, [(((-(4 : K) * c₁ * s * s)) / (c₂ * c₂))]⟩,
       ⟨2, 0, [(((-c₁ * s)) / (c₂ * c₂)), ((((2 : K) * c₁ * c₁ * s * s + c₁ * s * s)) / (c₂ * c₂))]⟩,
       ⟨2, 0, [(((c₁ * c₁ * s)) / (c₂ * c₂)), (((-(3 : K) * c₁ * c₁ * s)) / ((2 : K) * c₂ * c₂))]⟩,
       ⟨2, 3, [(((-(9 : K) * c₁ * s)) / (c₂)), ((((9 : K) * c₁ * s * s)) / (c₂))]⟩,
       ⟨1, 1, [(((-(3 : K) * c₁ * c₁ * c₁ * s)) / ((2 : K) * c₂ * c₂ * c₂))]⟩,
       ⟨1, 2, [(((-(3 : K) * c₁ * c₁ * c₁ * s * s)) / (c₂ * c₂))]⟩,
       ⟨2, 3, [((((9 : K) * c₁ * c₁ * s)) / (c₂)), (((-(27 : K) * c₁ * c₁ * s)) / ((2 : K) * c₂))]⟩,
       ⟨1, 2, [(((-(9 : K) * c₁ * c₁)) / ((4 : K) * c₂))]⟩,
       ⟨1, 3, [(((-(9 : K) * c₁ * c₁ * c₁ * s * s)) / (c₂ * c₂ * c₂))]⟩,
       ⟨1, 2, [(-(3 : K) * c₁ * s)]⟩,
       ⟨1, 1, [(((-(3 : K) * c₁)) / ((2 : K) * c₂))]⟩,
       ⟨1, -1, [(((-c₂ * c₂)) / ((4 : K) * c₁ * s * s))]⟩,
       ⟨2, 0, [(-c₁), (((-(2 : K) * c₁ * s + (3 : K) * c₁)) / ((2 : K)))]⟩,
       ⟨1, 0, [(1 : K)]⟩,
       ⟨1, 0, [(1 : K)]⟩,
       ⟨2, 0, [(1 : K), (-(2 : K) * c₁ * s)]⟩,
       ⟨1, 0, [c₁]⟩,
       ⟨1, 0, [c₂]⟩,
       ⟨1, 0, [(1 : K)]⟩,
       ⟨1, 0, [c₁]⟩,
       ⟨1, 0, [c₂]⟩,
       ⟨1, 0, [(1 : K)]⟩,
       ⟨2, 0, [c₁, (-(2 : K) * (v₁ : K) * c₁ * c₁ * s)]⟩,
       ⟨1, 0, [c₂]⟩,
       ⟨1, 0, [(1 : K)]⟩,
       ⟨1, 1, [((((3 : K) * c₁)) / (c₂))]⟩,
       ⟨1, 2, [((6 : K) * s)]⟩,
       ⟨1, 3, [((((9 : K) * c₁ * s)) / (c₂))]⟩,
       ⟨1, 1, [(((-(4 : K) * c₁ * c₁ * s * s)) / (c₂ * c₂))]⟩,
       ⟨1, 0, [(1 : K)]⟩,
       ⟨1, 0, [(((c₁ * c₁ * s)) / (c₂ * c₂))]⟩,
       ⟨1, 0, [(((-c₁ * c₁ * c₁ * s * s)) / (c₂ * c₂ * c₂))]⟩,
       ⟨1, 1, [((((4 : K) * (v₁ : K) * c₁ * c₁ * c₁ * s * s + (4 : K) * c₁ * c₁ * c₁ * s * s + (2 : K) * c₁ * c₁ * s * s - (3 : K) * c₁ * c₁ * s)) / ((2 : K) * c₂ * c₂))]⟩,
       ⟨1, 2, [(((-(8 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s - (8 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s - (4 : K) * c₁ * c₁ * c₁ * c₁ * s * s * s * s + (6 : K) * c₁ * c₁ * c₁ * c₁ * s * s * s)) / (c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 2, [((((6 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s)) / (c₂ * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 3, [((((24 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s + (24 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s + (12 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s - (18 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s)) / (c₂ * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 3, [((((12 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s + (12 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s + (6 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s - (9 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s)) / (c₂ * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 1, [(((-(3 : K) * c₁ * c₁ * c₁ * s)) / ((2 : K) * c₂ * c₂ * c₂))]⟩,
       ⟨1, 1, [(((-(3 : K) * c₁ * c₁ * c₁ * s)) / ((2 : K) * c₂ * c₂ * c₂))]⟩,
       ⟨1, 1, [(-(4 : K) * (v₁ : K) * c₁ * s - (4 : K) * c₁ * s - (2 : K) * s + (3 : K))]⟩,
       ⟨1, 1, [(((-(4 : K) * (v₁ : K) * c₁ * s - (4 : K) * c₁ * s - (2 : K) * s + (3 : K))) / ((2 : K)))]⟩,
       ⟨1, -1, [(((c₂ * c₂)) / ((4 : K) * c₁ * c₁ * s * s))]⟩,
       ⟨1, -1, [(((-(1 : K))) / ((((4 : K) * c₁ * s * (v₁ : K)) + ((4 : K) * c₁ * s) + ((2 : K) * s) - (3 : K))))]⟩,
       ⟨1, -1, [(((-(2 : K))) / ((((4 : K) * c₁ * s * (v₁ : K)) + ((4 : K) * c₁ * s) + ((2 : K) * s) - (3 : K))))]⟩,
       ⟨1, 1, [((((4 : K) * c₁ * c₁ * s * s)) / (c₂ * c₂))]⟩,
       ⟨⟨1, 1, [(((-(6 : K) * s)) / ((((4 : K) * c₁ * s * (v₁ : K)) + ((4 : K) * c₁ * s) + ((2 : K) * s) - (3 : K))))]⟩, ⟨1, 1, [((((6 : K) * c₁ * s)) / ((((4 : K) * c₁ * s * (v₁ : K)) + ((4 : K) * c₁ * s) + ((2 : K) * s) - (3 : K))))]⟩, ⟨1, 0, [(((-(3 : K))) / (c₂ * (((4 : K) * c₁ * s * (v₁ : K)) + ((4 : K) * c₁ * s) + ((2 : K) * s) - (3 : K))))]⟩, ⟨1, 0, [((((3 : K) * c₁)) / (c₂ * (((4 : K) * c₁ * s * (v₁ : K)) + ((4 : K) * c₁ * s) + ((2 : K) * s) - (3 : K))))]⟩⟩,
       ⟨⟨1, 1, [(-(4 : K) * (v₁ : K) * c₁ * s - (4 : K) * c₁ * s - (2 : K) * s + (3 : K))]⟩, ⟨1, 1, [((4 : K) * (v₁ : K) * c₁ * c₁ * s + (4 : K) * c₁ * c₁ * s + (2 : K) * c₁ * s - (3 : K) * c₁)]⟩, ⟨1, 1, [(((-(4 : K) * c₁ * s * s)) / (c₂ * c₂))]⟩, ⟨1, 1, [((((4 : K) * c₁ * c₁ * s * s)) / (c₂ * c₂))]⟩⟩,
       ⟨⟨1, 1, [(((-(4 : K) * (v₁ : K) * c₁ * s - (4 : K) * c₁ * s - (2 : K) * s + (3 : K))) / ((2 : K)))]⟩, ⟨1, 1, [((((4 : K) * (v₁ : K) * c₁ * c₁ * s + (4 : K) * c₁ * c₁ * s + (2 : K) * c₁ * s - (3 : K) * c₁)) / ((2 : K)))]⟩, ⟨1, -1, [(((-(1 : K))) / ((4 : K) * c₁ * s))]⟩, ⟨1, -1, [(((1 : K)) / ((4 : K) * s))]⟩⟩⟩ := by
  dsimp (config := { zeta := true, beta := true, iota := true, proj := true }) only [B1StepStgCond]
  try generalize h__d1 : ((v₁ : K) + (1 : K)) = d__1 at *
  try generalize h__d2 : (((2 : K) * c₁ * (v₁ : K)) + ((2 : K) * c₁) - ((3 : K) * s)) = d__2 at *
  try generalize h__d3 : (((2 : K) * c₁ * (v₁ : K)) + ((2 : K) * c₁) - s) = d__3 at *
  try generalize h__d4 : (((3 : K) * c₁ * (v₁ : K)) + ((3 : K) * c₁) + ((2 : K) * s)) = d__4 at *
  try generalize h__d5 : (((4 : K) * c₁ * s * (v₁ : K)) + ((4 : K) * c₁ * s) + ((2 : K) * s) - (3 : K)) = d__5 at *
  try generalize h__d6 : (((4 : K) * s) + (3 : K)) = d__6 at *
  try generalize h__d7 : (((4 : K) * s) - (3 : K)) = d__7 at *
  try generalize h__d8 : (((6 : K) * c₁ * s * (v₁ : K)) + ((6 : K) * c₁ * s) + ((3 : K) * s) - (4 : K)) = d__8 at *
  try generalize h__d9 : (((6 : K) * c₁ * (v₁ : K)) + ((6 : K) * c₁) + ((7 : K) * s)) = d__9 at *
  try generalize h__d10 : (((6 : K) * c₁ * (v₁ : K)) + ((6 : K) * c₁) + s) = d__10 at *
  try generalize h__d11 : (((8 : K) * s) + (9 : K)) = d__11 at *
  try generalize h__d12 : (((8 : K) * s) - (9 : K)) = d__12 at *
  try generalize h__d13 : ((c₂ * (v₁ : K)) + c₂ + ((2 : K) * s)) = d__13 at *
  refine ⟨⟨by omega, by omega, by omega, by omega, by omega, by omega,
      by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
      by omega, by omega, by omega, by omega⟩,
     ⟨by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero ((by norm_num : (3 : K) ≠ 0)) (hc2))⟩, by b1_jp,
      (by b1_om), by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-1 : K) ≠ 0)) hc1) hs) (mul_ne_zero (hc2) hc2))⟩, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-9 : K) ≠ 0)) hc1) hc1) (mul_ne_zero ((by norm_num : (4 : K) ≠ 0)) hc2))⟩, by b1_jp,
      (by b1_om), by b1_jp⟩,
     ⟨⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-9 : K) ≠ 0)) hs) hs) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-9 : K) ≠ 0)) hs) hs) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-9 : K) ≠ 0)) hs) hs) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-9 : K) ≠ 0)) hc1) hs) (hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-9 : K) ≠ 0)) hc1) hs) (hc2)), by b1_om, by b1_om, by b1_eq⟩,
      by b1_jp,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (hs) hc1) hc1) (mul_ne_zero (hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩⟩,
     ⟨by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev⟩,
     ⟨by b1_jp, (by b1_om), by b1_jp, by b1_jp,
      by b1_jp, ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (by norm_num : (1 : K) ≠ 0)⟩, by b1_jp,
      by b1_jp, by b1_jp, ⟨by b1_om, by b1_om, by b1_om, by b1_zto, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hs) hc1) hc1) hs_nz4) (mul_ne_zero (mul_ne_zero ((by norm_num : (2 : K) ≠ 0)) hc2) hc2))⟩, by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (6 : K) ≠ 0)) hs) hs) hs) hc1) hc1) hc1) hc1) hc1) hs_nz4) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2) hc2) hc2))⟩, by b1_jp,
      (by b1_om), by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-3 : K) ≠ 0)) hs) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (2 : K) ≠ 0)) hc2) hc2) hc2))⟩, by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-3 : K) ≠ 0)) hs) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (2 : K) ≠ 0)) hc2) hc2) hc2))⟩, by b1_jp⟩,
     ⟨⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-6 : K) ≠ 0)) hs) hs) hs) hc1) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-6 : K) ≠ 0)) hs) hs) hs) hc1) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-6 : K) ≠ 0)) hs) hs) hs) hc1) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal mul_ne_zero ((by norm_num : (-1 : K) ≠ 0)) hs_nz4, by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero ((by norm_num : (-1 : K) ≠ 0)) hs_nz4) ((by norm_num : (2 : K) ≠ 0))), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (hc2) hc2) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (4 : K) ≠ 0)) hc1) hc1) hs) hs)), by b1_om, by b1_om, by b1_eq⟩,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp⟩⟩

set_option linter.unusedVariables false in
set_option maxHeartbeats 2400000 in
private theorem c2b_eq1_R1_cond {K : Type u} [Field K] [CharZero K]
    (v₁ v₂ v₃ : ℤ) {c₁ c₂ s : K}
    (hc1 : c₁ ≠ 0) (hc2 : c₂ ≠ 0) (hs : s ≠ 0)
    (hv1 : 0 ≤ v₁)
    (hv2 : v₂ = v₁)
    (hv3 : v₃ = v₁ + 1)
    (hv_nz1 : ((v₁ : K) + (1 : K)) ≠ 0)
    (hs_nz1 : (((2 : K) * c₁ * (v₁ : K)) + ((2 : K) * c₁) - ((3 : K) * s)) ≠ 0)
    (hs_nz2 : (((2 : K) * c₁ * (v₁ : K)) + ((2 : K) * c₁) - s) ≠ 0)
    (hs_nz3 : (((3 : K) * c₁ * (v₁ : K)) + ((3 : K) * c₁) + ((2 : K) * s)) ≠ 0)
    (hs_nz4 : (((4 : K) * c₁ * s * (v₁ : K)) + ((4 : K) * c₁ * s) + ((2 : K) * s) - (3 : K)) ≠ 0)
    (hs_nz5 : (((4 : K) * s) + (3 : K)) ≠ 0)
    (hs_nz6 : (((4 : K) * s) - (3 : K)) ≠ 0)
    (hs_nz7 : (((6 : K) * c₁ * s * (v₁ : K)) + ((6 : K) * c₁ * s) + ((3 : K) * s) - (4 : K)) ≠ 0)
    (hs_nz8 : (((6 : K) * c₁ * (v₁ : K)) + ((6 : K) * c₁) + ((7 : K) * s)) ≠ 0)
    (hs_nz9 : (((6 : K) * c₁ * (v₁ : K)) + ((6 : K) * c₁) + s) ≠ 0)
    (hs_nz10 : (((8 : K) * s) + (9 : K)) ≠ 0)
    (hs_nz11 : (((8 : K) * s) - (9 : K)) ≠ 0)
    (hs_nz12 : ((c₂ * (v₁ : K)) + c₂ + ((2 : K) * s)) ≠ 0) :
    B1StepStgCond ⟨.XE (.TL), .XR, .XE (.TL), .XL, .XL, .XE (.TR), .XL, .XE (.TL), .XE (.TE 0), .XE (.TE 0), .XR, .XL, .XE (.TR), .XL, .XE (.TE 0), .XE (.TL)⟩ (v₁) (v₁) (v₁ + 1) c₁ c₂
      ⟨(-v₁ - 1), 0, (-v₁), 0⟩ ⟨(-v₁ - 1), 0, (-v₁), 0⟩ ⟨(-v₃), (v₁ - v₃ + 1), 1, (v₁ + 1)⟩
      ⟨⟨4, 1, [(1 : K)]⟩, ⟨3, 1, [(((-c₁)) / ((3 : K))), ((c₁) / ((9 : K))), (((-c₁)) / ((27 : K)))]⟩, ⟨4, 0, [(((2 : K)) / (c₂))]⟩, ⟨3, 0, [(((-(2 : K) * c₁)) / ((3 : K) * c₂)), ((((2 : K) * c₁)) / ((9 : K) * c₂)), (((-(2 : K) * c₁)) / ((27 : K) * c₂))]⟩⟩
      ⟨⟨4, 1, [(1 : K)]⟩, ⟨2, 1, [(((-c₁)) / ((4 : K))), ((c₁) / ((16 : K)))]⟩, ⟨4, 0, [(((3 : K)) / (c₂))]⟩, ⟨2, 0, [(((-(3 : K) * c₁)) / ((4 : K) * c₂)), ((((3 : K) * c₁)) / ((16 : K) * c₂))]⟩⟩
      ⟨⟨1, 1, [(((-(4 : K) * (v₁ : K) * c₁ * s - (4 : K) * c₁ * s - (2 : K) * s + (3 : K))) / ((2 : K)))]⟩, ⟨1, 1, [((((4 : K) * (v₁ : K) * c₁ * c₁ * s + (4 : K) * c₁ * c₁ * s + (2 : K) * c₁ * s - (3 : K) * c₁)) / ((2 : K)))]⟩, ⟨1, -1, [(((-(1 : K))) / ((4 : K) * c₁ * s))]⟩, ⟨1, -1, [(((1 : K)) / ((4 : K) * s))]⟩⟩
      ⟨(-v₁ - v₂ + v₃ - 2), (-v₁ + v₃ - 1), (-v₂), 0⟩ ⟨(-v₁ + v₂ - v₃), (v₂ - v₃ + 1), (-v₁), 0⟩ ⟨(-v₃), (v₁ - v₃ + 1), 1, (v₁ + 1)⟩
      ⟨⟨1, 1, [(((-(2 : K) * c₁)) / ((3 : K) * c₂))]⟩,
       ⟨1, 1, [(((-(3 : K) * c₁)) / ((4 : K) * c₂))]⟩,
       ⟨1, 0, [(((-(4 : K) * (v₁ : K) * c₁ * s - (4 : K) * c₁ * s - (2 : K) * s + (3 : K))) / ((8 : K) * s))]⟩,
       ⟨1, 2, [(1 : K)]⟩,
       ⟨1, 1, [(((-(4 : K) * (v₁ : K) * c₁ * s - (4 : K) * c₁ * s - (2 : K) * s + (3 : K))) / (c₂))]⟩,
       ⟨1, 0, [(((3 : K)) / ((4 : K) * c₂ * s))]⟩,
       ⟨1, -1, [(((1 : K)) / ((6 : K) * c₂ * s))]⟩,
       ⟨1, -1, [(((-(3 : K) * c₁)) / ((16 : K) * c₂ * s))]⟩,
       ⟨1, 3, [((((4 : K) * (v₁ : K) * c₁ * c₁ * s + (4 : K) * c₁ * c₁ * s + (2 : K) * c₁ * s - (3 : K) * c₁)) / ((3 : K) * c₂))]⟩,
       ⟨1, 0, [(((-(4 : K) * (v₁ : K) * c₁ * c₁ * c₁ * s - (4 : K) * c₁ * c₁ * c₁ * s - (2 : K) * c₁ * c₁ * s + (3 : K) * c₁ * c₁)) / ((16 : K) * s * c₂ * c₂))]⟩,
       ⟨1, 1, [(((c₁ * c₁)) / ((16 : K) * c₂ * s))]⟩,
       ⟨1, 3, [(((-(12 : K) * (v₁ : K) * c₁ * c₁ * c₁ * s - (12 : K) * c₁ * c₁ * c₁ * s - (6 : K) * c₁ * c₁ * s + (9 : K) * c₁ * c₁)) / ((8 : K) * c₂))]⟩,
       ⟨1, 2, [((((4 : K) * (v₁ : K) * c₁ * c₁ * c₁ * s + (4 : K) * c₁ * c₁ * c₁ * s + (2 : K) * c₁ * c₁ * s - (3 : K) * c₁ * c₁)) / ((12 : K) * c₂))]⟩,
       ⟨1, 2, [(((-(4 : K) * (v₁ : K) * c₁ * c₁ * c₁ * s - (4 : K) * c₁ * c₁ * c₁ * s - (2 : K) * c₁ * c₁ * s + (3 : K) * c₁ * c₁)) / ((16 : K) * s * c₂ * c₂))]⟩,
       ⟨1, 2, [(((-c₁)) / ((3 : K)))]⟩,
       ⟨1, 1, [((((4 : K) * (v₁ : K) * c₁ * c₁ * s + (4 : K) * c₁ * c₁ * s + (2 : K) * c₁ * s - (3 : K) * c₁)) / ((3 : K) * c₂))]⟩,
       ⟨1, 0, [((((4 : K) * c₂ * s)) / ((3 : K)))]⟩,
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
       ⟨1, 1, [(((-(4 : K) * (v₁ : K) * c₁ * c₁ * s - (4 : K) * c₁ * c₁ * s - (2 : K) * c₁ * s + (3 : K) * c₁)) / (c₂))]⟩,
       ⟨1, 1, [(-(4 : K) * (v₁ : K) * c₁ * s - (4 : K) * c₁ * s - (2 : K) * s + (3 : K))]⟩,
       ⟨1, 2, [((((16 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * s * s + (32 : K) * (v₁ : K) * c₁ * c₁ * c₁ * s * s + (16 : K) * (v₁ : K) * c₁ * c₁ * s * s - (24 : K) * (v₁ : K) * c₁ * c₁ * s + (16 : K) * c₁ * c₁ * c₁ * s * s + (16 : K) * c₁ * c₁ * s * s - (24 : K) * c₁ * c₁ * s + (4 : K) * c₁ * s * s - (12 : K) * c₁ * s + (9 : K) * c₁)) / ((3 : K) * c₂))]⟩,
       ⟨1, 0, [((((3 : K) * c₁)) / ((4 : K) * c₂ * s))]⟩,
       ⟨1, 0, [((((4 : K) * s + (3 : K))) / ((4 : K) * s))]⟩,
       ⟨1, -1, [(((-(3 : K) * c₁)) / ((16 : K) * c₂ * s))]⟩,
       ⟨1, -2, [(((-c₁)) / ((32 : K) * c₂ * s * s))]⟩,
       ⟨1, -1, [(((-c₁)) / ((48 : K) * c₂ * s))]⟩,
       ⟨1, -1, [(((-c₁ * c₁)) / ((64 : K) * c₂ * c₂ * s * s))]⟩,
       ⟨1, 0, [(((-(12 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * s - (12 : K) * c₁ * c₁ * c₁ * c₁ * s - (6 : K) * c₁ * c₁ * c₁ * s + (9 : K) * c₁ * c₁ * c₁)) / ((64 : K) * s * s * c₂ * c₂ * c₂))]⟩,
       ⟨1, 0, [(((-(4 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * s - (4 : K) * c₁ * c₁ * c₁ * c₁ * s - (2 : K) * c₁ * c₁ * c₁ * s + (3 : K) * c₁ * c₁ * c₁)) / ((64 : K) * s * s * c₂ * c₂ * c₂))]⟩,
       ⟨1, 0, [(((-(4 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * s - (4 : K) * c₁ * c₁ * c₁ * c₁ * s - (2 : K) * c₁ * c₁ * c₁ * s + (3 : K) * c₁ * c₁ * c₁)) / ((192 : K) * s * s * c₂ * c₂ * c₂))]⟩,
       ⟨1, 0, [(((-(32 : K) * (v₁ : K) * c₁ * c₁ * c₁ * s * s - (36 : K) * (v₁ : K) * c₁ * c₁ * c₁ * s - (32 : K) * c₁ * c₁ * c₁ * s * s - (36 : K) * c₁ * c₁ * c₁ * s - (16 : K) * c₁ * c₁ * s * s + (6 : K) * c₁ * c₁ * s + (27 : K) * c₁ * c₁)) / ((192 : K) * c₂ * c₂ * s * s))]⟩,
       ⟨1, 0, [(((-(32 : K) * (v₁ : K) * c₁ * c₁ * c₁ * s * s - (36 : K) * (v₁ : K) * c₁ * c₁ * c₁ * s - (32 : K) * c₁ * c₁ * c₁ * s * s - (36 : K) * c₁ * c₁ * c₁ * s - (16 : K) * c₁ * c₁ * s * s + (6 : K) * c₁ * c₁ * s + (27 : K) * c₁ * c₁)) / ((192 : K) * c₂ * c₂ * s * s))]⟩,
       ⟨1, 0, [(((-(1 : K))) / ((3 : K)))]⟩,
       ⟨1, 0, [(((-(1 : K))) / ((9 : K)))]⟩,
       ⟨1, 0, [(((-(8 : K) * c₂ * s - (9 : K) * c₂)) / ((9 : K) * c₁))]⟩,
       ⟨1, 0, [(-(3 : K))]⟩,
       ⟨1, 0, [(-(9 : K))]⟩,
       ⟨1, 0, [(((-(9 : K) * c₁)) / (c₂ * (((8 : K) * s) + (9 : K))))]⟩,
       ⟨⟨1, 2, [(-(3 : K))]⟩, ⟨1, 2, [((3 : K) * c₁)]⟩, ⟨1, 1, [((((12 : K) * (v₁ : K) * c₁ * s + (12 : K) * c₁ * s + (6 : K) * s - (9 : K))) / (c₂))]⟩, ⟨1, 1, [(((-(12 : K) * (v₁ : K) * c₁ * c₁ * s - (12 : K) * c₁ * c₁ * s - (6 : K) * c₁ * s + (9 : K) * c₁)) / (c₂))]⟩⟩,
       ⟨⟨1, 0, [(((-(1 : K))) / ((3 : K)))]⟩, ⟨1, 0, [((((4 : K) * c₁ * s)) / ((((8 : K) * s) + (9 : K))))]⟩, ⟨1, 0, [(((3 : K)) / ((4 : K) * c₂ * s))]⟩, ⟨1, 0, [(((-(9 : K) * c₁)) / (c₂ * (((8 : K) * s) + (9 : K))))]⟩⟩,
       ⟨⟨1, 0, [(((-(1 : K))) / ((9 : K)))]⟩, ⟨1, 0, [((c₁) / ((8 : K)))]⟩, ⟨1, -1, [(((-(8 : K) * s - (9 : K))) / ((54 : K) * c₁ * s))]⟩, ⟨1, -1, [((((8 : K) * s + (9 : K))) / ((48 : K) * s))]⟩⟩⟩ := by
  dsimp (config := { zeta := true, beta := true, iota := true, proj := true }) only [B1StepStgCond]
  try generalize h__d1 : ((v₁ : K) + (1 : K)) = d__1 at *
  try generalize h__d2 : (((2 : K) * c₁ * (v₁ : K)) + ((2 : K) * c₁) - ((3 : K) * s)) = d__2 at *
  try generalize h__d3 : (((2 : K) * c₁ * (v₁ : K)) + ((2 : K) * c₁) - s) = d__3 at *
  try generalize h__d4 : (((3 : K) * c₁ * (v₁ : K)) + ((3 : K) * c₁) + ((2 : K) * s)) = d__4 at *
  try generalize h__d5 : (((4 : K) * c₁ * s * (v₁ : K)) + ((4 : K) * c₁ * s) + ((2 : K) * s) - (3 : K)) = d__5 at *
  try generalize h__d6 : (((4 : K) * s) + (3 : K)) = d__6 at *
  try generalize h__d7 : (((4 : K) * s) - (3 : K)) = d__7 at *
  try generalize h__d8 : (((6 : K) * c₁ * s * (v₁ : K)) + ((6 : K) * c₁ * s) + ((3 : K) * s) - (4 : K)) = d__8 at *
  try generalize h__d9 : (((6 : K) * c₁ * (v₁ : K)) + ((6 : K) * c₁) + ((7 : K) * s)) = d__9 at *
  try generalize h__d10 : (((6 : K) * c₁ * (v₁ : K)) + ((6 : K) * c₁) + s) = d__10 at *
  try generalize h__d11 : (((8 : K) * s) + (9 : K)) = d__11 at *
  try generalize h__d12 : (((8 : K) * s) - (9 : K)) = d__12 at *
  try generalize h__d13 : ((c₂ * (v₁ : K)) + c₂ + ((2 : K) * s)) = d__13 at *
  refine ⟨⟨by omega, by omega, by omega, by omega, by omega, by omega,
      by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
      by omega, by omega, by omega, by omega⟩,
     ⟨by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero ((by norm_num : (-1 : K) ≠ 0)) hs_nz4) (hc2))⟩, by b1_jp,
      (by b1_om), by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero ((by norm_num : (1 : K) ≠ 0)) (mul_ne_zero (mul_ne_zero ((by norm_num : (6 : K) ≠ 0)) hc2) hs))⟩, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (hc1) hc1) hs_nz4) (mul_ne_zero ((by norm_num : (12 : K) ≠ 0)) hc2))⟩, by b1_jp,
      (by b1_om), by b1_jp⟩,
     ⟨⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-1 : K) ≠ 0)) hc1) hc1) hs_nz4) (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (16 : K) ≠ 0)) hs) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-1 : K) ≠ 0)) hc1) hc1) hs_nz4) (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (16 : K) ≠ 0)) hs) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-1 : K) ≠ 0)) hc1) hc1) hs_nz4) (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (16 : K) ≠ 0)) hs) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (hc1) hs_nz4) (mul_ne_zero ((by norm_num : (3 : K) ≠ 0)) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (hc1) hs_nz4) (mul_ne_zero ((by norm_num : (3 : K) ≠ 0)) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      by b1_jp,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero ((by norm_num : (-3 : K) ≠ 0)) hc1) (mul_ne_zero (mul_ne_zero ((by norm_num : (16 : K) ≠ 0)) hc2) hs)), by b1_om, by b1_om, by b1_eq⟩⟩,
     ⟨by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev⟩,
     ⟨by b1_jp, ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal mul_ne_zero ((by norm_num : (-1 : K) ≠ 0)) hs_nz4⟩, by b1_jp, by b1_jp,
      by b1_jp, ⟨by b1_om, by b1_om, by b1_om, by b1_zto, by b1_nz_goal (div_ne_zero (hs_nz5) (mul_ne_zero ((by norm_num : (4 : K) ≠ 0)) hs))⟩, by b1_jp,
      by b1_jp, by b1_jp, ⟨by b1_om, by b1_om, by b1_om, by b1_zto, by b1_nz_goal (div_ne_zero (mul_ne_zero ((by norm_num : (-1 : K) ≠ 0)) hc1) (mul_ne_zero (mul_ne_zero ((by norm_num : (48 : K) ≠ 0)) hc2) hs))⟩, by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-1 : K) ≠ 0)) hc1) hc1) hc1) hs_nz4) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (64 : K) ≠ 0)) hs) hs) hc2) hc2) hc2))⟩, by b1_jp,
      (by b1_om), by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_zto, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-1 : K) ≠ 0)) hc1) hc1) hs_nz4) hs_nz10) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (192 : K) ≠ 0)) hc2) hc2) hs) hs))⟩, by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-1 : K) ≠ 0)) hc1) hc1) hs_nz4) hs_nz10) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (192 : K) ≠ 0)) hc2) hc2) hs) hs))⟩, by b1_jp⟩,
     ⟨⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (3 : K) ≠ 0)) hc1) hc1) hc1) hs_nz4) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (64 : K) ≠ 0)) hs) hs) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (3 : K) ≠ 0)) hc1) hc1) hc1) hs_nz4) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (64 : K) ≠ 0)) hs) hs) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (3 : K) ≠ 0)) hc1) hc1) hc1) hs_nz4) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (64 : K) ≠ 0)) hs) hs) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero ((by norm_num : (-1 : K) ≠ 0)) ((by norm_num : (3 : K) ≠ 0))), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero ((by norm_num : (-1 : K) ≠ 0)) ((by norm_num : (9 : K) ≠ 0))), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-1 : K) ≠ 0)) hc2) hs_nz10) (mul_ne_zero ((by norm_num : (9 : K) ≠ 0)) hc1)), by b1_om, by b1_om, by b1_eq⟩,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp⟩⟩

set_option linter.unusedVariables false in
set_option maxHeartbeats 2400000 in
private theorem c2b_eq1_R2_cond {K : Type u} [Field K] [CharZero K]
    (v₁ v₂ v₃ : ℤ) {c₁ c₂ s : K}
    (hc1 : c₁ ≠ 0) (hc2 : c₂ ≠ 0) (hs : s ≠ 0)
    (hv1 : 0 ≤ v₁)
    (hv2 : v₂ = v₁)
    (hv3 : v₃ = v₁ + 1)
    (hv_nz1 : ((v₁ : K) + (1 : K)) ≠ 0)
    (hs_nz1 : (((2 : K) * c₁ * (v₁ : K)) + ((2 : K) * c₁) - ((3 : K) * s)) ≠ 0)
    (hs_nz2 : (((2 : K) * c₁ * (v₁ : K)) + ((2 : K) * c₁) - s) ≠ 0)
    (hs_nz3 : (((3 : K) * c₁ * (v₁ : K)) + ((3 : K) * c₁) + ((2 : K) * s)) ≠ 0)
    (hs_nz4 : (((4 : K) * c₁ * s * (v₁ : K)) + ((4 : K) * c₁ * s) + ((2 : K) * s) - (3 : K)) ≠ 0)
    (hs_nz5 : (((4 : K) * s) + (3 : K)) ≠ 0)
    (hs_nz6 : (((4 : K) * s) - (3 : K)) ≠ 0)
    (hs_nz7 : (((6 : K) * c₁ * s * (v₁ : K)) + ((6 : K) * c₁ * s) + ((3 : K) * s) - (4 : K)) ≠ 0)
    (hs_nz8 : (((6 : K) * c₁ * (v₁ : K)) + ((6 : K) * c₁) + ((7 : K) * s)) ≠ 0)
    (hs_nz9 : (((6 : K) * c₁ * (v₁ : K)) + ((6 : K) * c₁) + s) ≠ 0)
    (hs_nz10 : (((8 : K) * s) + (9 : K)) ≠ 0)
    (hs_nz11 : (((8 : K) * s) - (9 : K)) ≠ 0)
    (hs_nz12 : ((c₂ * (v₁ : K)) + c₂ + ((2 : K) * s)) ≠ 0) :
    B1StepStgCond ⟨.XE (.TL), .XR, .XE (.TL), .XL, .XL, .XE (.TR), .XL, .XE (.TE 0), .XR, .XE (.TE 0), .XE (.TR), .XL, .XE (.TR), .XL, .XL, .XL⟩ (v₁) (v₁) (v₁ + 1) c₁ c₂
      ⟨(-v₁ - 1), 0, (-v₁), 0⟩ ⟨(-v₁ + v₂ - v₃), (v₂ - v₃ + 1), (-v₁), 0⟩ ⟨(-2 * v₁ + v₃ - 2), (-v₁ + v₃ - 1), (-v₁), 0⟩
      ⟨⟨4, 1, [(1 : K)]⟩, ⟨2, 1, [(((-c₁)) / ((2 : K))), ((c₁) / ((4 : K)))]⟩, ⟨4, 0, [(((1 : K)) / (c₂))]⟩, ⟨3, 0, [(((-c₁)) / ((2 : K) * c₂)), ((c₁) / ((4 : K) * c₂)), (((-c₁)) / ((8 : K) * c₂))]⟩⟩
      ⟨⟨1, 0, [(((-(1 : K))) / ((3 : K)))]⟩, ⟨1, 0, [((((4 : K) * c₁ * s)) / ((((8 : K) * s) + (9 : K))))]⟩, ⟨1, 0, [(((3 : K)) / ((4 : K) * c₂ * s))]⟩, ⟨1, 0, [(((-(9 : K) * c₁)) / (c₂ * (((8 : K) * s) + (9 : K))))]⟩⟩
      ⟨⟨1, 1, [(-(4 : K) * (v₁ : K) * c₁ * s - (4 : K) * c₁ * s - (2 : K) * s + (3 : K))]⟩, ⟨1, 1, [((4 : K) * (v₁ : K) * c₁ * c₁ * s + (4 : K) * c₁ * c₁ * s + (2 : K) * c₁ * s - (3 : K) * c₁)]⟩, ⟨1, 1, [(((-(4 : K) * c₁ * s * s)) / (c₂ * c₂))]⟩, ⟨1, 1, [((((4 : K) * c₁ * c₁ * s * s)) / (c₂ * c₂))]⟩⟩
      ⟨(v₁ - 2 * v₃ + 1), (v₁ - v₂), (-v₂), (-2 * v₂ + 2 * v₃ - 2)⟩ ⟨(-3 * v₁ + v₂ + v₃ - 2), v₃, (-2 * v₁ - 1), (v₁ - v₂)⟩ ⟨(-2 * v₁ + 2 * v₂ - v₃), (-v₁ + 2 * v₂ - v₃ + 1), (-2 * v₁ + v₂), (-v₁ + v₂)⟩
      ⟨⟨1, 1, [(((-c₁)) / ((2 : K) * c₂))]⟩,
       ⟨1, 0, [((((3 : K) * c₁)) / (c₂ * (((8 : K) * s) + (9 : K))))]⟩,
       ⟨1, 2, [(((-(16 : K) * (v₁ : K) * c₁ * c₁ * c₁ * s * s * s - (16 : K) * c₁ * c₁ * c₁ * s * s * s - (8 : K) * c₁ * c₁ * s * s * s + (12 : K) * c₁ * c₁ * s * s)) / (c₂ * c₂))]⟩,
       ⟨1, 1, [(((-(1 : K))) / ((3 : K)))]⟩,
       ⟨1, 1, [(((-(4 : K) * (v₁ : K) * c₁ * s - (4 : K) * c₁ * s - (2 : K) * s + (3 : K))) / (c₂))]⟩,
       ⟨1, 2, [((((3 : K) * c₁ * c₁ * s)) / (c₂ * c₂ * c₂))]⟩,
       ⟨1, 1, [((((2 : K) * c₁ * c₁ * s * s)) / (c₂ * c₂ * c₂))]⟩,
       ⟨1, 1, [(((-(36 : K) * c₁ * c₁ * c₁ * s * s)) / ((((8 : K) * s) + (9 : K)) * c₂ * c₂ * c₂))]⟩,
       ⟨1, 2, [(((-(4 : K) * (v₁ : K) * c₁ * c₁ * s - (4 : K) * c₁ * c₁ * s - (2 : K) * c₁ * s + (3 : K) * c₁)) / ((6 : K) * c₂))]⟩,
       ⟨1, 2, [(((-(72 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s - (72 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s - (36 : K) * c₁ * c₁ * c₁ * c₁ * s * s * s + (54 : K) * c₁ * c₁ * c₁ * c₁ * s * s)) / ((((8 : K) * s) + (9 : K)) * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 2, [(((-(6 : K) * c₁ * c₁ * c₁ * c₁ * s * s)) / ((((8 : K) * s) + (9 : K)) * c₂ * c₂ * c₂))]⟩,
       ⟨1, 2, [((((12 : K) * (v₁ : K) * c₁ * c₁ * c₁ * s + (12 : K) * c₁ * c₁ * c₁ * s + (6 : K) * c₁ * c₁ * s - (9 : K) * c₁ * c₁)) / (c₂ * (((8 : K) * s) + (9 : K))))]⟩,
       ⟨1, 1, [(((-(8 : K) * (v₁ : K) * c₁ * c₁ * c₁ * s * s - (8 : K) * c₁ * c₁ * c₁ * s * s - (4 : K) * c₁ * c₁ * s * s + (6 : K) * c₁ * c₁ * s)) / (c₂ * (((8 : K) * s) + (9 : K))))]⟩,
       ⟨1, 3, [((((24 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s + (24 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s + (12 : K) * c₁ * c₁ * c₁ * c₁ * s * s * s - (18 : K) * c₁ * c₁ * c₁ * c₁ * s * s)) / ((((8 : K) * s) + (9 : K)) * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 1, [((c₁) / ((6 : K)))]⟩,
       ⟨1, 1, [((((4 : K) * (v₁ : K) * c₁ * c₁ * s + (4 : K) * c₁ * c₁ * s + (2 : K) * c₁ * s - (3 : K) * c₁)) / ((2 : K) * c₂))]⟩,
       ⟨1, -2, [(((c₂ * c₂ * c₂)) / ((3 : K) * s * c₁ * c₁))]⟩,
       ⟨1, 0, [(((-(18 : K) * c₁)) / ((((8 : K) * s) + (9 : K))))]⟩,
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
       ⟨1, 1, [(((-(4 : K) * (v₁ : K) * c₁ * c₁ * s - (4 : K) * c₁ * c₁ * s - (2 : K) * c₁ * s + (3 : K) * c₁)) / (c₂))]⟩,
       ⟨1, 1, [(((-(12 : K) * (v₁ : K) * c₁ * s - (12 : K) * c₁ * s - (6 : K) * s + (8 : K))) / ((3 : K)))]⟩,
       ⟨1, 2, [((((24 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * s * s + (48 : K) * (v₁ : K) * c₁ * c₁ * c₁ * s * s + (24 : K) * (v₁ : K) * c₁ * c₁ * s * s - (34 : K) * (v₁ : K) * c₁ * c₁ * s + (24 : K) * c₁ * c₁ * c₁ * s * s + (24 : K) * c₁ * c₁ * s * s - (34 : K) * c₁ * c₁ * s + (6 : K) * c₁ * s * s - (17 : K) * c₁ * s + (12 : K) * c₁)) / ((3 : K) * c₂))]⟩,
       ⟨1, 2, [((((3 : K) * c₁ * c₁ * c₁ * s)) / (c₂ * c₂ * c₂))]⟩,
       ⟨1, 2, [((((3 : K) * c₁ * c₁ * s)) / (c₂ * c₂))]⟩,
       ⟨1, 1, [(((-(36 : K) * c₁ * c₁ * c₁ * s * s)) / ((((8 : K) * s) + (9 : K)) * c₂ * c₂ * c₂))]⟩,
       ⟨1, 2, [(((-(72 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s)) / ((((8 : K) * s) + (9 : K)) * c₂ * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 1, [((((16 : K) * c₁ * c₁ * c₁ * s * s * s - (18 : K) * c₁ * c₁ * c₁ * s * s)) / ((((8 : K) * s) + (9 : K)) * c₂ * c₂ * c₂))]⟩,
       ⟨1, 3, [((((48 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s - (54 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s)) / ((((8 : K) * s) + (9 : K)) * c₂ * c₂ * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 4, [(((-(216 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s - (216 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s - (108 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s + (162 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s)) / ((((8 : K) * s) + (9 : K)) * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 4, [((((192 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s * s - (216 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s + (192 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s * s - (216 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s + (96 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s * s - (252 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s + (162 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s)) / ((((8 : K) * s) + (9 : K)) * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 4, [((((96 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s * s - (108 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s + (96 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s * s - (108 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s + (48 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s * s - (126 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s + (81 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s)) / ((((8 : K) * s) + (9 : K)) * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 4, [(((-(216 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s - (216 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s - (108 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s + (162 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s)) / ((((8 : K) * s) + (9 : K)) * c₂ * c₂ * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 4, [(((-(216 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s - (216 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s - (108 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s + (162 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s)) / ((((8 : K) * s) + (9 : K)) * c₂ * c₂ * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 0, [((((8 : K) * s - (9 : K))) / ((9 : K)))]⟩,
       ⟨1, 0, [((((8 : K) * s - (9 : K))) / ((18 : K)))]⟩,
       ⟨1, 0, [(((-c₂)) / (c₁))]⟩,
       ⟨1, 0, [(((9 : K)) / ((((8 : K) * s) - (9 : K))))]⟩,
       ⟨1, 0, [(((18 : K)) / ((((8 : K) * s) - (9 : K))))]⟩,
       ⟨1, 0, [(((-c₁)) / (c₂))]⟩,
       ⟨⟨1, 1, [(((-(3 : K))) / ((((8 : K) * s) - (9 : K))))]⟩, ⟨1, 1, [((((3 : K) * c₁)) / ((((8 : K) * s) - (9 : K))))]⟩, ⟨1, 1, [(((-(36 : K) * (v₁ : K) * c₁ * s - (36 : K) * c₁ * s - (18 : K) * s + (27 : K))) / (c₂ * (((8 : K) * s) - (9 : K))))]⟩, ⟨1, 1, [((((36 : K) * (v₁ : K) * c₁ * c₁ * s + (36 : K) * c₁ * c₁ * s + (18 : K) * c₁ * s - (27 : K) * c₁)) / (c₂ * (((8 : K) * s) - (9 : K))))]⟩⟩,
       ⟨⟨1, 0, [((((8 : K) * s - (9 : K))) / ((9 : K)))]⟩, ⟨1, -2, [(((-(8 : K) * c₂ * c₂ * s + (9 : K) * c₂ * c₂)) / ((27 : K) * c₁ * s))]⟩, ⟨1, 2, [((((3 : K) * c₁ * c₁ * s)) / (c₂ * c₂ * c₂))]⟩, ⟨1, 0, [(((-c₁)) / (c₂))]⟩⟩,
       ⟨⟨1, 0, [((((8 : K) * s - (9 : K))) / ((18 : K)))]⟩, ⟨1, 0, [(((-(8 : K) * c₁ * s + (9 : K) * c₁)) / ((((8 : K) * s) + (9 : K))))]⟩, ⟨1, 1, [(((-(2 : K) * c₁ * s * s)) / (c₂ * c₂))]⟩, ⟨1, 1, [((((36 : K) * c₁ * c₁ * s * s)) / ((((8 : K) * s) + (9 : K)) * c₂ * c₂))]⟩⟩⟩ := by
  dsimp (config := { zeta := true, beta := true, iota := true, proj := true }) only [B1StepStgCond]
  try generalize h__d1 : ((v₁ : K) + (1 : K)) = d__1 at *
  try generalize h__d2 : (((2 : K) * c₁ * (v₁ : K)) + ((2 : K) * c₁) - ((3 : K) * s)) = d__2 at *
  try generalize h__d3 : (((2 : K) * c₁ * (v₁ : K)) + ((2 : K) * c₁) - s) = d__3 at *
  try generalize h__d4 : (((3 : K) * c₁ * (v₁ : K)) + ((3 : K) * c₁) + ((2 : K) * s)) = d__4 at *
  try generalize h__d5 : (((4 : K) * c₁ * s * (v₁ : K)) + ((4 : K) * c₁ * s) + ((2 : K) * s) - (3 : K)) = d__5 at *
  try generalize h__d6 : (((4 : K) * s) + (3 : K)) = d__6 at *
  try generalize h__d7 : (((4 : K) * s) - (3 : K)) = d__7 at *
  try generalize h__d8 : (((6 : K) * c₁ * s * (v₁ : K)) + ((6 : K) * c₁ * s) + ((3 : K) * s) - (4 : K)) = d__8 at *
  try generalize h__d9 : (((6 : K) * c₁ * (v₁ : K)) + ((6 : K) * c₁) + ((7 : K) * s)) = d__9 at *
  try generalize h__d10 : (((6 : K) * c₁ * (v₁ : K)) + ((6 : K) * c₁) + s) = d__10 at *
  try generalize h__d11 : (((8 : K) * s) + (9 : K)) = d__11 at *
  try generalize h__d12 : (((8 : K) * s) - (9 : K)) = d__12 at *
  try generalize h__d13 : ((c₂ * (v₁ : K)) + c₂ + ((2 : K) * s)) = d__13 at *
  refine ⟨⟨by omega, by omega, by omega, by omega, by omega, by omega,
      by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
      by omega, by omega, by omega, by omega⟩,
     ⟨by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero ((by norm_num : (-1 : K) ≠ 0)) hs_nz4) (hc2))⟩, by b1_jp,
      (by b1_om), by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (2 : K) ≠ 0)) hc1) hc1) hs) hs) (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2))⟩, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-2 : K) ≠ 0)) hs) hc1) hc1) hs_nz4) (mul_ne_zero (hc2) hs_nz10))⟩, by b1_jp,
      (by b1_om), by b1_jp⟩,
     ⟨⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (6 : K) ≠ 0)) hs) hs) hc1) hc1) hc1) hc1) hs_nz4) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hs_nz10) hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (6 : K) ≠ 0)) hs) hs) hc1) hc1) hc1) hc1) hs_nz4) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hs_nz10) hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (6 : K) ≠ 0)) hs) hs) hc1) hc1) hc1) hc1) hs_nz4) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hs_nz10) hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-1 : K) ≠ 0)) hc1) hs_nz4) (mul_ne_zero ((by norm_num : (6 : K) ≠ 0)) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-1 : K) ≠ 0)) hc1) hs_nz4) (mul_ne_zero ((by norm_num : (6 : K) ≠ 0)) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      by b1_jp,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-36 : K) ≠ 0)) hs) hs) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (hs_nz10) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩⟩,
     ⟨by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev⟩,
     ⟨by b1_jp, ⟨by b1_om, by b1_om, by b1_om, by b1_zto, by b1_nz_goal (div_ne_zero (mul_ne_zero ((by norm_num : (-2 : K) ≠ 0)) hs_nz7) ((by norm_num : (3 : K) ≠ 0)))⟩, by b1_jp, by b1_jp,
      by b1_jp, (by b1_om), by b1_jp,
      by b1_jp, by b1_jp, ⟨by b1_om, by b1_om, by b1_om, by b1_zto, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (2 : K) ≠ 0)) hs_nz11) hs) hs) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (hs_nz10) hc2) hc2) hc2))⟩, by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (6 : K) ≠ 0)) hs_nz11) hs) hs) hs) hc1) hc1) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hs_nz10) hc2) hc2) hc2) hc2) hc2) hc2))⟩, by b1_jp,
      (by b1_om), by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (6 : K) ≠ 0)) hs) hs) hs) hc1) hc1) hc1) hc1) hc1) hc1) hc1) hs_nz4) hs_nz11) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hs_nz10) hc2) hc2) hc2) hc2) hc2) hc2) hc2))⟩, by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp⟩,
     ⟨⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (54 : K) ≠ 0)) hs) hs) hs) hc1) hc1) hc1) hc1) hc1) hc1) hc1) hs_nz4) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hs_nz10) hc2) hc2) hc2) hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (54 : K) ≠ 0)) hs) hs) hs) hc1) hc1) hc1) hc1) hc1) hc1) hc1) hs_nz4) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hs_nz10) hc2) hc2) hc2) hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (54 : K) ≠ 0)) hs) hs) hs) hc1) hc1) hc1) hc1) hc1) hc1) hc1) hs_nz4) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hs_nz10) hc2) hc2) hc2) hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (hs_nz11) ((by norm_num : (9 : K) ≠ 0))), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (hs_nz11) ((by norm_num : (18 : K) ≠ 0))), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero ((by norm_num : (-1 : K) ≠ 0)) hc2) (hc1)), by b1_om, by b1_om, by b1_eq⟩,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp⟩⟩

set_option linter.unusedVariables false in
set_option maxHeartbeats 2400000 in
private theorem c2b_eq1_R3_cond {K : Type u} [Field K] [CharZero K]
    (v₁ v₂ v₃ : ℤ) {c₁ c₂ s : K}
    (hc1 : c₁ ≠ 0) (hc2 : c₂ ≠ 0) (hs : s ≠ 0)
    (hv1 : 0 ≤ v₁)
    (hv2 : v₂ = v₁)
    (hv3 : v₃ = v₁ + 1)
    (hv_nz1 : ((v₁ : K) + (1 : K)) ≠ 0)
    (hs_nz1 : (((2 : K) * c₁ * (v₁ : K)) + ((2 : K) * c₁) - ((3 : K) * s)) ≠ 0)
    (hs_nz2 : (((2 : K) * c₁ * (v₁ : K)) + ((2 : K) * c₁) - s) ≠ 0)
    (hs_nz3 : (((3 : K) * c₁ * (v₁ : K)) + ((3 : K) * c₁) + ((2 : K) * s)) ≠ 0)
    (hs_nz4 : (((4 : K) * c₁ * s * (v₁ : K)) + ((4 : K) * c₁ * s) + ((2 : K) * s) - (3 : K)) ≠ 0)
    (hs_nz5 : (((4 : K) * s) + (3 : K)) ≠ 0)
    (hs_nz6 : (((4 : K) * s) - (3 : K)) ≠ 0)
    (hs_nz7 : (((6 : K) * c₁ * s * (v₁ : K)) + ((6 : K) * c₁ * s) + ((3 : K) * s) - (4 : K)) ≠ 0)
    (hs_nz8 : (((6 : K) * c₁ * (v₁ : K)) + ((6 : K) * c₁) + ((7 : K) * s)) ≠ 0)
    (hs_nz9 : (((6 : K) * c₁ * (v₁ : K)) + ((6 : K) * c₁) + s) ≠ 0)
    (hs_nz10 : (((8 : K) * s) + (9 : K)) ≠ 0)
    (hs_nz11 : (((8 : K) * s) - (9 : K)) ≠ 0)
    (hs_nz12 : ((c₂ * (v₁ : K)) + c₂ + ((2 : K) * s)) ≠ 0) :
    B1StepStgCond ⟨.XE (.TL), .XR, .XE (.TL), .XL, .XL, .XE (.TR), .XL, .XE (.TL), .XE (.TL), .XE (.TE 0), .XR, .XL, .XE (.TR), .XL, .XE (.TE 0), .XE (.TL)⟩ (v₁) (v₁) (v₁ + 1) c₁ c₂
      ⟨(v₁ - 2 * v₃ + 1), (v₁ - v₂), (-v₂), (-2 * v₂ + 2 * v₃ - 2)⟩ ⟨(-v₁ - v₂ + v₃ - 2), (-v₁ + v₃ - 1), (-v₂), 0⟩ ⟨(-v₃), (-v₁ + v₃ - 1), (v₁ - v₃ + 2), v₃⟩
      ⟨⟨1, 1, [(((-(3 : K))) / ((((8 : K) * s) - (9 : K))))]⟩, ⟨1, 1, [((((3 : K) * c₁)) / ((((8 : K) * s) - (9 : K))))]⟩, ⟨1, 1, [(((-(36 : K) * (v₁ : K) * c₁ * s - (36 : K) * c₁ * s - (18 : K) * s + (27 : K))) / (c₂ * (((8 : K) * s) - (9 : K))))]⟩, ⟨1, 1, [((((36 : K) * (v₁ : K) * c₁ * c₁ * s + (36 : K) * c₁ * c₁ * s + (18 : K) * c₁ * s - (27 : K) * c₁)) / (c₂ * (((8 : K) * s) - (9 : K))))]⟩⟩
      ⟨⟨1, 2, [(-(3 : K))]⟩, ⟨1, 2, [((3 : K) * c₁)]⟩, ⟨1, 1, [((((12 : K) * (v₁ : K) * c₁ * s + (12 : K) * c₁ * s + (6 : K) * s - (9 : K))) / (c₂))]⟩, ⟨1, 1, [(((-(12 : K) * (v₁ : K) * c₁ * c₁ * s - (12 : K) * c₁ * c₁ * s - (6 : K) * c₁ * s + (9 : K) * c₁)) / (c₂))]⟩⟩
      ⟨⟨1, 1, [(((-(6 : K) * s)) / ((((4 : K) * c₁ * s * (v₁ : K)) + ((4 : K) * c₁ * s) + ((2 : K) * s) - (3 : K))))]⟩, ⟨1, 1, [((((6 : K) * c₁ * s)) / ((((4 : K) * c₁ * s * (v₁ : K)) + ((4 : K) * c₁ * s) + ((2 : K) * s) - (3 : K))))]⟩, ⟨1, 0, [(((-(3 : K))) / (c₂ * (((4 : K) * c₁ * s * (v₁ : K)) + ((4 : K) * c₁ * s) + ((2 : K) * s) - (3 : K))))]⟩, ⟨1, 0, [((((3 : K) * c₁)) / (c₂ * (((4 : K) * c₁ * s * (v₁ : K)) + ((4 : K) * c₁ * s) + ((2 : K) * s) - (3 : K))))]⟩⟩
      ⟨(-v₂ - 1), (-2 * v₂ + 2 * v₃ - 2), (-v₂), (-2 * v₂ + 2 * v₃ - 2)⟩ ⟨(-v₃), (v₁ - v₃ + 1), (v₁ - v₂ - v₃ + 1), (2 * v₁ - v₂ - v₃ + 1)⟩ ⟨(-v₃), (-v₁ + 2 * v₂ - v₃ + 1), (-v₁ - v₂ + 2 * v₃ - 1), (-2 * v₁ + v₂ + 2 * v₃ - 1)⟩
      ⟨⟨1, 2, [(((-(108 : K) * (v₁ : K) * c₁ * c₁ * s - (108 : K) * c₁ * c₁ * s - (54 : K) * c₁ * s + (81 : K) * c₁)) / (c₂ * (((8 : K) * s) - (9 : K)) * (((8 : K) * s) - (9 : K))))]⟩,
       ⟨1, 3, [((((36 : K) * (v₁ : K) * c₁ * c₁ * s + (36 : K) * c₁ * c₁ * s + (18 : K) * c₁ * s - (27 : K) * c₁)) / (c₂))]⟩,
       ⟨1, 1, [(((-(18 : K) * c₁ * s)) / (c₂ * (((4 : K) * c₁ * s * (v₁ : K)) + ((4 : K) * c₁ * s) + ((2 : K) * s) - (3 : K)) * (((4 : K) * c₁ * s * (v₁ : K)) + ((4 : K) * c₁ * s) + ((2 : K) * s) - (3 : K))))]⟩,
       ⟨1, 3, [(((9 : K)) / ((((8 : K) * s) - (9 : K))))]⟩,
       ⟨1, 2, [((((54 : K) * s)) / (c₂ * (((8 : K) * s) - (9 : K))))]⟩,
       ⟨1, 2, [(((-(27 : K) * c₁)) / ((((8 : K) * s) - (9 : K)) * c₂ * c₂))]⟩,
       ⟨1, 1, [(((-(27 : K) * c₁)) / ((((8 : K) * s) - (9 : K)) * c₂ * c₂))]⟩,
       ⟨1, 1, [(((-(9 : K) * c₁ * c₁)) / (c₂ * c₂))]⟩,
       ⟨1, 5, [(((-(486 : K) * c₁ * s)) / (c₂ * (((8 : K) * s) - (9 : K)) * (((8 : K) * s) - (9 : K))))]⟩,
       ⟨1, 3, [((((486 : K) * c₁ * c₁ * c₁ * s)) / ((((8 : K) * s) - (9 : K)) * c₂ * c₂ * c₂))]⟩,
       ⟨1, 4, [((((81 : K) * c₁ * c₁ * c₁)) / ((((8 : K) * s) - (9 : K)) * c₂ * c₂))]⟩,
       ⟨1, 5, [(((-(162 : K) * c₁ * c₁ * s)) / (c₂ * (((8 : K) * s) - (9 : K))))]⟩,
       ⟨1, 4, [((((162 : K) * c₁ * c₁ * s)) / (c₂ * (((8 : K) * s) - (9 : K))))]⟩,
       ⟨1, 6, [((((4374 : K) * c₁ * c₁ * c₁ * s)) / ((((8 : K) * s) - (9 : K)) * (((8 : K) * s) - (9 : K)) * c₂ * c₂ * c₂))]⟩,
       ⟨1, 3, [(((-(9 : K) * c₁)) / ((((8 : K) * s) - (9 : K))))]⟩,
       ⟨1, 2, [(((-(54 : K) * c₁ * s)) / (c₂ * (((8 : K) * s) - (9 : K))))]⟩,
       ⟨1, -2, [(((-(8 : K) * c₂ * c₂ * s + (9 : K) * c₂ * c₂)) / ((27 : K) * c₁))]⟩,
       ⟨1, 0, [((((8 : K) * c₁ * s - (9 : K) * c₁)) / ((3 : K)))]⟩,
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
       ⟨1, 2, [((((54 : K) * c₁ * s)) / (c₂ * (((8 : K) * s) - (9 : K))))]⟩,
       ⟨1, 2, [((((54 : K) * s)) / ((((8 : K) * s) - (9 : K))))]⟩,
       ⟨1, 4, [((((2916 : K) * c₁ * s * s)) / (c₂ * (((8 : K) * s) - (9 : K)) * (((8 : K) * s) - (9 : K))))]⟩,
       ⟨1, 2, [(((-(27 : K) * c₁ * c₁)) / ((((8 : K) * s) - (9 : K)) * c₂ * c₂))]⟩,
       ⟨1, 0, [(1 : K)]⟩,
       ⟨1, 1, [(((-(9 : K) * c₁ * c₁)) / (c₂ * c₂))]⟩,
       ⟨1, 2, [((((243 : K) * c₁ * c₁ * c₁)) / ((((8 : K) * s) - (9 : K)) * c₂ * c₂ * c₂))]⟩,
       ⟨1, 1, [(((-(72 : K) * c₁ * c₁ * s + (54 : K) * c₁ * c₁)) / ((((8 : K) * s) - (9 : K)) * c₂ * c₂))]⟩,
       ⟨1, 3, [((((1944 : K) * c₁ * c₁ * c₁ * c₁ * s - (1458 : K) * c₁ * c₁ * c₁ * c₁)) / ((((8 : K) * s) - (9 : K)) * (((8 : K) * s) - (9 : K)) * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 5, [(((-(13122 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s)) / ((((8 : K) * s) - (9 : K)) * (((8 : K) * s) - (9 : K)) * c₂ * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 5, [(((-(104976 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s + (78732 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s)) / ((((8 : K) * s) - (9 : K)) * (((8 : K) * s) - (9 : K)) * (((8 : K) * s) - (9 : K)) * c₂ * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 5, [(((-(104976 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s + (78732 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s)) / ((((8 : K) * s) - (9 : K)) * (((8 : K) * s) - (9 : K)) * (((8 : K) * s) - (9 : K)) * c₂ * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 3, [(((-(1458 : K) * c₁ * c₁ * c₁ * s)) / ((((8 : K) * s) - (9 : K)) * (((8 : K) * s) - (9 : K)) * c₂ * c₂ * c₂))]⟩,
       ⟨1, 3, [(((-(1458 : K) * c₁ * c₁ * c₁ * s)) / ((((8 : K) * s) - (9 : K)) * (((8 : K) * s) - (9 : K)) * c₂ * c₂ * c₂))]⟩,
       ⟨1, 0, [(((-(8 : K) * s + (6 : K))) / ((((8 : K) * s) - (9 : K))))]⟩,
       ⟨1, 0, [(((-(8 : K) * s + (6 : K))) / ((((8 : K) * s) - (9 : K))))]⟩,
       ⟨1, -2, [(((-c₂ * c₂)) / ((9 : K) * c₁ * c₁))]⟩,
       ⟨1, 0, [(((-(8 : K) * s + (9 : K))) / ((2 : K) * (((4 : K) * s) - (3 : K))))]⟩,
       ⟨1, 0, [(((-(8 : K) * s + (9 : K))) / ((2 : K) * (((4 : K) * s) - (3 : K))))]⟩,
       ⟨1, 2, [(((-(9 : K) * c₁ * c₁)) / (c₂ * c₂))]⟩,
       ⟨⟨1, 3, [(((-(9 : K))) / ((2 : K) * (((4 : K) * s) - (3 : K))))]⟩, ⟨1, 3, [((((9 : K) * c₁)) / ((2 : K) * (((4 : K) * s) - (3 : K))))]⟩, ⟨1, 2, [(((-(27 : K) * s)) / (c₂ * (((4 : K) * s) - (3 : K))))]⟩, ⟨1, 2, [((((27 : K) * c₁ * s)) / (c₂ * (((4 : K) * s) - (3 : K))))]⟩⟩,
       ⟨⟨1, 0, [(((-(8 : K) * s + (6 : K))) / ((((8 : K) * s) - (9 : K))))]⟩, ⟨1, 0, [(((-(8 : K) * c₁ * s + (6 : K) * c₁)) / ((3 : K)))]⟩, ⟨1, 2, [(((-(27 : K) * c₁)) / ((((8 : K) * s) - (9 : K)) * c₂ * c₂))]⟩, ⟨1, 2, [(((-(9 : K) * c₁ * c₁)) / (c₂ * c₂))]⟩⟩,
       ⟨⟨1, 0, [(((-(8 : K) * s + (6 : K))) / ((((8 : K) * s) - (9 : K))))]⟩, ⟨1, 0, [(((-(8 : K) * c₁ * s + (6 : K) * c₁)) / ((3 : K)))]⟩, ⟨1, -1, [(((3 : K)) / (c₁ * (((8 : K) * s) - (9 : K))))]⟩, ⟨1, -1, [(1 : K)]⟩⟩⟩ := by
  dsimp (config := { zeta := true, beta := true, iota := true, proj := true }) only [B1StepStgCond]
  try generalize h__d1 : ((v₁ : K) + (1 : K)) = d__1 at *
  try generalize h__d2 : (((2 : K) * c₁ * (v₁ : K)) + ((2 : K) * c₁) - ((3 : K) * s)) = d__2 at *
  try generalize h__d3 : (((2 : K) * c₁ * (v₁ : K)) + ((2 : K) * c₁) - s) = d__3 at *
  try generalize h__d4 : (((3 : K) * c₁ * (v₁ : K)) + ((3 : K) * c₁) + ((2 : K) * s)) = d__4 at *
  try generalize h__d5 : (((4 : K) * c₁ * s * (v₁ : K)) + ((4 : K) * c₁ * s) + ((2 : K) * s) - (3 : K)) = d__5 at *
  try generalize h__d6 : (((4 : K) * s) + (3 : K)) = d__6 at *
  try generalize h__d7 : (((4 : K) * s) - (3 : K)) = d__7 at *
  try generalize h__d8 : (((6 : K) * c₁ * s * (v₁ : K)) + ((6 : K) * c₁ * s) + ((3 : K) * s) - (4 : K)) = d__8 at *
  try generalize h__d9 : (((6 : K) * c₁ * (v₁ : K)) + ((6 : K) * c₁) + ((7 : K) * s)) = d__9 at *
  try generalize h__d10 : (((6 : K) * c₁ * (v₁ : K)) + ((6 : K) * c₁) + s) = d__10 at *
  try generalize h__d11 : (((8 : K) * s) + (9 : K)) = d__11 at *
  try generalize h__d12 : (((8 : K) * s) - (9 : K)) = d__12 at *
  try generalize h__d13 : ((c₂ * (v₁ : K)) + c₂ + ((2 : K) * s)) = d__13 at *
  refine ⟨⟨by omega, by omega, by omega, by omega, by omega, by omega,
      by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
      by omega, by omega, by omega, by omega⟩,
     ⟨by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero ((by norm_num : (54 : K) ≠ 0)) hs) (mul_ne_zero (hc2) hs_nz11))⟩, by b1_jp,
      (by b1_om), by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero ((by norm_num : (-27 : K) ≠ 0)) hc1) (mul_ne_zero (mul_ne_zero (hs_nz11) hc2) hc2))⟩, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (162 : K) ≠ 0)) hs) hc1) hc1) (mul_ne_zero (hc2) hs_nz11))⟩, by b1_jp,
      (by b1_om), by b1_jp⟩,
     ⟨⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (4374 : K) ≠ 0)) hs) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hs_nz11) hs_nz11) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (4374 : K) ≠ 0)) hs) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hs_nz11) hs_nz11) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (4374 : K) ≠ 0)) hs) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hs_nz11) hs_nz11) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-486 : K) ≠ 0)) hc1) hs) (mul_ne_zero (mul_ne_zero (hc2) hs_nz11) hs_nz11)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-486 : K) ≠ 0)) hc1) hs) (mul_ne_zero (mul_ne_zero (hc2) hs_nz11) hs_nz11)), by b1_om, by b1_om, by b1_eq⟩,
      by b1_jp,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-9 : K) ≠ 0)) hc1) hc1) (mul_ne_zero (hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩⟩,
     ⟨by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev⟩,
     ⟨by b1_jp, ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero ((by norm_num : (54 : K) ≠ 0)) hs) (hs_nz11))⟩, by b1_jp, by b1_jp,
      by b1_jp, ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (by norm_num : (1 : K) ≠ 0)⟩, by b1_jp,
      by b1_jp, by b1_jp, ⟨by b1_om, by b1_om, by b1_om, by b1_zto, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-18 : K) ≠ 0)) hs_nz6) hc1) hc1) (mul_ne_zero (mul_ne_zero (hs_nz11) hc2) hc2))⟩, by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-26244 : K) ≠ 0)) hs) hs_nz6) hc1) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hs_nz11) hs_nz11) hs_nz11) hc2) hc2) hc2) hc2) hc2))⟩, by b1_jp,
      (by b1_om), by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_zto, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-1458 : K) ≠ 0)) hs) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hs_nz11) hs_nz11) hc2) hc2) hc2))⟩, by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-1458 : K) ≠ 0)) hs) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hs_nz11) hs_nz11) hc2) hc2) hc2))⟩, by b1_jp⟩,
     ⟨⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (13122 : K) ≠ 0)) hs) hc1) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hs_nz11) hs_nz11) hc2) hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (13122 : K) ≠ 0)) hs) hc1) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hs_nz11) hs_nz11) hc2) hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (13122 : K) ≠ 0)) hs) hc1) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hs_nz11) hs_nz11) hc2) hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero ((by norm_num : (-2 : K) ≠ 0)) hs_nz6) (hs_nz11)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero ((by norm_num : (-2 : K) ≠ 0)) hs_nz6) (hs_nz11)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-1 : K) ≠ 0)) hc2) hc2) (mul_ne_zero (mul_ne_zero ((by norm_num : (9 : K) ≠ 0)) hc1) hc1)), by b1_om, by b1_om, by b1_eq⟩,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp⟩⟩

set_option maxHeartbeats 1600000 in
theorem classB1_c2b_eq1_norm {K : Type u} [Field K] [CharZero K]
    {F₀ F₁ F₂ F₃ : RatFunc K} {v₁ v₂ v₃ : ℤ} {c₁ c₂ : K}
    (hc1 : c₁ ≠ 0) (hc2 : c₂ ≠ 0)
    (hF₀ : HasOrdVal F₀ 0 1) (hF₁ : HasOrdVal F₁ v₁ c₁)
    (hF₂ : HasOrdVal F₂ v₂ c₂) (hF₃ : HasOrdVal F₃ v₃ 1)
    (hv1 : 0 ≤ v₁) (hv2 : v₂ = v₁) (hv3 : v₃ = v₁ + 1) :
    B1NormGoal F₀ F₁ F₂ F₃ := by
  rw [hv2] at hF₂
  rw [hv3] at hF₃
  have hv_nz1 : ((v₁ : K) + (1 : K)) ≠ 0 := by
    have heq : ((v₁ : K) + (1 : K)) = (((v₁ + (1 : ℤ)) : ℤ) : K) := by push_cast; ring
    rw [heq]; exact Int.cast_ne_zero.mpr (by omega)
  let sP0 : Polynomial K := polyOfList [(((2 : K) * c₁ * (v₁ : K)) + ((2 : K) * c₁)), (-3 : K)]
  let sP1 : Polynomial K := polyOfList [(((2 : K) * c₁ * (v₁ : K)) + ((2 : K) * c₁)), (-1 : K)]
  let sP2 : Polynomial K := polyOfList [(((3 : K) * c₁ * (v₁ : K)) + ((3 : K) * c₁)), (2 : K)]
  let sP3 : Polynomial K := polyOfList [(-3 : K), (((4 : K) * c₁ * (v₁ : K)) + ((4 : K) * c₁) + (2 : K))]
  let sP4 : Polynomial K := polyOfList [(3 : K), (4 : K)]
  let sP5 : Polynomial K := polyOfList [(-3 : K), (4 : K)]
  let sP6 : Polynomial K := polyOfList [(-4 : K), (((6 : K) * c₁ * (v₁ : K)) + ((6 : K) * c₁) + (3 : K))]
  let sP7 : Polynomial K := polyOfList [(((6 : K) * c₁ * (v₁ : K)) + ((6 : K) * c₁)), (7 : K)]
  let sP8 : Polynomial K := polyOfList [(((6 : K) * c₁ * (v₁ : K)) + ((6 : K) * c₁)), (1 : K)]
  let sP9 : Polynomial K := polyOfList [(9 : K), (8 : K)]
  let sP10 : Polynomial K := polyOfList [(-9 : K), (8 : K)]
  let sP11 : Polynomial K := polyOfList [((c₂ * (v₁ : K)) + c₂), (2 : K)]
  obtain ⟨s, hs, hs_all⟩ := exists_ne_zero_eval_ne_zero [sP0, sP1, sP2, sP3, sP4, sP5, sP6, sP7, sP8, sP9, sP10, sP11] (by
    intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact poly_ne_zero_of_coeff 1 (by rw [polyOfList_coeff]; dsimp [listCoeff, List.getD]; exact (by norm_num : (-3 : K) ≠ 0))
    · exact poly_ne_zero_of_coeff 1 (by rw [polyOfList_coeff]; dsimp [listCoeff, List.getD]; exact (by norm_num : (-1 : K) ≠ 0))
    · exact poly_ne_zero_of_coeff 1 (by rw [polyOfList_coeff]; dsimp [listCoeff, List.getD]; exact (by norm_num : (2 : K) ≠ 0))
    · exact poly_ne_zero_of_coeff 0 (by rw [polyOfList_coeff]; dsimp [listCoeff, List.getD]; exact (by norm_num : (-3 : K) ≠ 0))
    · exact poly_ne_zero_of_coeff 0 (by rw [polyOfList_coeff]; dsimp [listCoeff, List.getD]; exact (by norm_num : (3 : K) ≠ 0))
    · exact poly_ne_zero_of_coeff 0 (by rw [polyOfList_coeff]; dsimp [listCoeff, List.getD]; exact (by norm_num : (-3 : K) ≠ 0))
    · exact poly_ne_zero_of_coeff 0 (by rw [polyOfList_coeff]; dsimp [listCoeff, List.getD]; exact (by norm_num : (-4 : K) ≠ 0))
    · exact poly_ne_zero_of_coeff 1 (by rw [polyOfList_coeff]; dsimp [listCoeff, List.getD]; exact (by norm_num : (7 : K) ≠ 0))
    · exact poly_ne_zero_of_coeff 1 (by rw [polyOfList_coeff]; dsimp [listCoeff, List.getD]; exact (by norm_num : (1 : K) ≠ 0))
    · exact poly_ne_zero_of_coeff 0 (by rw [polyOfList_coeff]; dsimp [listCoeff, List.getD]; exact (by norm_num : (9 : K) ≠ 0))
    · exact poly_ne_zero_of_coeff 0 (by rw [polyOfList_coeff]; dsimp [listCoeff, List.getD]; exact (by norm_num : (-9 : K) ≠ 0))
    · exact poly_ne_zero_of_coeff 1 (by rw [polyOfList_coeff]; dsimp [listCoeff, List.getD]; exact (by norm_num : (2 : K) ≠ 0))
  )
  have hs_nz1 : (((2 : K) * c₁ * (v₁ : K)) + ((2 : K) * c₁) - ((3 : K) * s)) ≠ 0 := by
    have hev := hs_all sP0 (by simp)
    convert hev using 1; simp only [sP0, polyOfList, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_zero]; ring
  have hs_nz2 : (((2 : K) * c₁ * (v₁ : K)) + ((2 : K) * c₁) - s) ≠ 0 := by
    have hev := hs_all sP1 (by simp)
    convert hev using 1; simp only [sP1, polyOfList, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_zero]; ring
  have hs_nz3 : (((3 : K) * c₁ * (v₁ : K)) + ((3 : K) * c₁) + ((2 : K) * s)) ≠ 0 := by
    have hev := hs_all sP2 (by simp)
    convert hev using 1; simp only [sP2, polyOfList, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_zero]; ring
  have hs_nz4 : (((4 : K) * c₁ * s * (v₁ : K)) + ((4 : K) * c₁ * s) + ((2 : K) * s) - (3 : K)) ≠ 0 := by
    have hev := hs_all sP3 (by simp)
    convert hev using 1; simp only [sP3, polyOfList, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_zero]; ring
  have hs_nz5 : (((4 : K) * s) + (3 : K)) ≠ 0 := by
    have hev := hs_all sP4 (by simp)
    convert hev using 1; simp only [sP4, polyOfList, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_zero]; ring
  have hs_nz6 : (((4 : K) * s) - (3 : K)) ≠ 0 := by
    have hev := hs_all sP5 (by simp)
    convert hev using 1; simp only [sP5, polyOfList, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_zero]; ring
  have hs_nz7 : (((6 : K) * c₁ * s * (v₁ : K)) + ((6 : K) * c₁ * s) + ((3 : K) * s) - (4 : K)) ≠ 0 := by
    have hev := hs_all sP6 (by simp)
    convert hev using 1; simp only [sP6, polyOfList, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_zero]; ring
  have hs_nz8 : (((6 : K) * c₁ * (v₁ : K)) + ((6 : K) * c₁) + ((7 : K) * s)) ≠ 0 := by
    have hev := hs_all sP7 (by simp)
    convert hev using 1; simp only [sP7, polyOfList, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_zero]; ring
  have hs_nz9 : (((6 : K) * c₁ * (v₁ : K)) + ((6 : K) * c₁) + s) ≠ 0 := by
    have hev := hs_all sP8 (by simp)
    convert hev using 1; simp only [sP8, polyOfList, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_zero]; ring
  have hs_nz10 : (((8 : K) * s) + (9 : K)) ≠ 0 := by
    have hev := hs_all sP9 (by simp)
    convert hev using 1; simp only [sP9, polyOfList, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_zero]; ring
  have hs_nz11 : (((8 : K) * s) - (9 : K)) ≠ 0 := by
    have hev := hs_all sP10 (by simp)
    convert hev using 1; simp only [sP10, polyOfList, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_zero]; ring
  have hs_nz12 : ((c₂ * (v₁ : K)) + c₂ + ((2 : K) * s)) ≠ 0 := by
    have hev := hs_all sP11 (by simp)
    convert hev using 1; simp only [sP11, polyOfList, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_zero]; ring
  have hcM0 := c2b_eq1_M0_cond v₁ v₂ v₃ hc1 hc2 hs hv1 hv2 hv3 hv_nz1 hs_nz1 hs_nz2 hs_nz3 hs_nz4 hs_nz5 hs_nz6 hs_nz7 hs_nz8 hs_nz9 hs_nz10 hs_nz11 hs_nz12
  have hM0 := mkB1CurveBlockD_xtK hF₀ hF₁ hF₂ hF₃ 4 (by b1_om) (-v₁) (-v₁ - 1) 1 (by b1_om) 0 1
    (C_k := (((1 : K)) / (c₂))) (A_k := (1 : K)) (div_ne_zero ((by norm_num : (1 : K) ≠ 0)) (hc2)) (by norm_num : (1 : K) ≠ 0) (.XE (.TE 0)) (.XE (.TL)) hcM0.1 hcM0.2.1
    0 0 _ _ (by b1_om) (by b1_om) hcM0.2.2.1 hcM0.2.2.2
  have hcM1 := c2b_eq1_M1_cond v₁ v₂ v₃ hc1 hc2 hs hv1 hv2 hv3 hv_nz1 hs_nz1 hs_nz2 hs_nz3 hs_nz4 hs_nz5 hs_nz6 hs_nz7 hs_nz8 hs_nz9 hs_nz10 hs_nz11 hs_nz12
  have hM1 := mkB1CurveBlockD_xtK hF₀ hF₁ hF₂ hF₃ 4 (by b1_om) (-v₁) (-v₁ - 1) 1 (by b1_om) 0 1
    (C_k := (((2 : K)) / (c₂))) (A_k := (1 : K)) (div_ne_zero ((by norm_num : (2 : K) ≠ 0)) (hc2)) (by norm_num : (1 : K) ≠ 0) (.XE (.TE 0)) (.XE (.TL)) hcM1.1 hcM1.2.1
    0 0 _ _ (by b1_om) (by b1_om) hcM1.2.2.1 hcM1.2.2.2
  have hcM2 := c2b_eq1_M2_cond v₁ v₂ v₃ hc1 hc2 hs hv1 hv2 hv3 hv_nz1 hs_nz1 hs_nz2 hs_nz3 hs_nz4 hs_nz5 hs_nz6 hs_nz7 hs_nz8 hs_nz9 hs_nz10 hs_nz11 hs_nz12
  have hM2 := mkB1CurveBlockD_xtK hF₀ hF₁ hF₂ hF₃ 4 (by b1_om) (-v₁) (-v₁ - 1) 1 (by b1_om) 0 1
    (C_k := (((1 : K)) / (c₂))) (A_k := ((2 : K) * s)) (div_ne_zero ((by norm_num : (1 : K) ≠ 0)) (hc2)) (by have h_fac : ((2 : K) * s) = (2 : K) * s := (by ring); rw [h_fac]; exact mul_ne_zero ((by norm_num : (2 : K) ≠ 0)) hs : ((2 : K) * s) ≠ 0) (.XE (.TE 0)) (.XE (.TL)) hcM2.1 hcM2.2.1
    0 0 _ _ (by b1_om) (by b1_om) hcM2.2.2.1 hcM2.2.2.2
  have hcM3 := c2b_eq1_M3_cond v₁ v₂ v₃ hc1 hc2 hs hv1 hv2 hv3 hv_nz1 hs_nz1 hs_nz2 hs_nz3 hs_nz4 hs_nz5 hs_nz6 hs_nz7 hs_nz8 hs_nz9 hs_nz10 hs_nz11 hs_nz12
  have hM3 := mkB1CurveBlockD_xtK hF₀ hF₁ hF₂ hF₃ 4 (by b1_om) (-v₁) (-v₁ - 1) 1 (by b1_om) 0 1
    (C_k := (((3 : K)) / (c₂))) (A_k := (1 : K)) (div_ne_zero ((by norm_num : (3 : K) ≠ 0)) (hc2)) (by norm_num : (1 : K) ≠ 0) (.XE (.TE 0)) (.XE (.TL)) hcM3.1 hcM3.2.1
    0 0 _ _ (by b1_om) (by b1_om) hcM3.2.2.1 hcM3.2.2.2
  have hcM4 := c2b_eq1_M4_cond v₁ v₂ v₃ hc1 hc2 hs hv1 hv2 hv3 hv_nz1 hs_nz1 hs_nz2 hs_nz3 hs_nz4 hs_nz5 hs_nz6 hs_nz7 hs_nz8 hs_nz9 hs_nz10 hs_nz11 hs_nz12
  have hM4 := mkB1CurveBlockD_xtK hF₀ hF₁ hF₂ hF₃ 4 (by b1_om) (-v₁) (-v₁ - 1) 1 (by b1_om) 0 1
    (C_k := (((1 : K)) / (c₂))) (A_k := (3 : K)) (div_ne_zero ((by norm_num : (1 : K) ≠ 0)) (hc2)) (by norm_num : (3 : K) ≠ 0) (.XE (.TE 0)) (.XE (.TL)) hcM4.1 hcM4.2.1
    0 0 _ _ (by b1_om) (by b1_om) hcM4.2.2.1 hcM4.2.2.2
  have hcM5 := c2b_eq1_M5_cond v₁ v₂ v₃ hc1 hc2 hs hv1 hv2 hv3 hv_nz1 hs_nz1 hs_nz2 hs_nz3 hs_nz4 hs_nz5 hs_nz6 hs_nz7 hs_nz8 hs_nz9 hs_nz10 hs_nz11 hs_nz12
  have hM5 := mkB1CurveBlockD_xtK hF₀ hF₁ hF₂ hF₃ 4 (by b1_om) 1 0 1 (by b1_om) 0 1
    (C_k := ((((2 : K) * s)) / (c₂))) (A_k := (3 : K)) (div_ne_zero ((by have h_fac : ((2 : K) * s) = (2 : K) * s := (by ring); rw [h_fac]; exact mul_ne_zero ((by norm_num : (2 : K) ≠ 0)) hs : ((2 : K) * s) ≠ 0)) (hc2)) (by norm_num : (3 : K) ≠ 0) (.XL) (.XL) hcM5.1 hcM5.2.1
    (v₁ + 1) (v₁ + 1) _ _ (by b1_om) (by b1_om) hcM5.2.2.1 hcM5.2.2.2
  have hL0 := b1_step_ord_xt_staged hF₀ hF₁ hF₂ hF₃ hM0.2.2 hM1.2.2 hM2.2.2 _ _ _ _ _ (c2b_eq1_L0_cond v₁ v₂ v₃ hc1 hc2 hs hv1 hv2 hv3 hv_nz1 hs_nz1 hs_nz2 hs_nz3 hs_nz4 hs_nz5 hs_nz6 hs_nz7 hs_nz8 hs_nz9 hs_nz10 hs_nz11 hs_nz12)
  have hL1 := b1_step_ord_xt_staged hF₀ hF₁ hF₂ hF₃ hL0.2.1 hM3.2.2 hM4.2.2 _ _ _ _ _ (c2b_eq1_L1_cond v₁ v₂ v₃ hc1 hc2 hs hv1 hv2 hv3 hv_nz1 hs_nz1 hs_nz2 hs_nz3 hs_nz4 hs_nz5 hs_nz6 hs_nz7 hs_nz8 hs_nz9 hs_nz10 hs_nz11 hs_nz12)
  have hL2 := b1_step_ord_xt_staged hF₀ hF₁ hF₂ hF₃ hL0.2.2.1 hL1.2.2.1 hM5.2.2 _ _ _ _ _ (c2b_eq1_L2_cond v₁ v₂ v₃ hc1 hc2 hs hv1 hv2 hv3 hv_nz1 hs_nz1 hs_nz2 hs_nz3 hs_nz4 hs_nz5 hs_nz6 hs_nz7 hs_nz8 hs_nz9 hs_nz10 hs_nz11 hs_nz12)
  have hL3 := b1_step_ord_xt_staged hF₀ hF₁ hF₂ hF₃ hL0.2.2.2 hL1.2.2.2 hL2.2.2.2 _ _ _ _ _ (c2b_eq1_L3_cond v₁ v₂ v₃ hc1 hc2 hs hv1 hv2 hv3 hv_nz1 hs_nz1 hs_nz2 hs_nz3 hs_nz4 hs_nz5 hs_nz6 hs_nz7 hs_nz8 hs_nz9 hs_nz10 hs_nz11 hs_nz12)
  have hR0 := b1_step_ord_xt_staged hF₀ hF₁ hF₂ hF₃ hM2.2.2 hM4.2.2 hM5.2.2 _ _ _ _ _ (c2b_eq1_R0_cond v₁ v₂ v₃ hc1 hc2 hs hv1 hv2 hv3 hv_nz1 hs_nz1 hs_nz2 hs_nz3 hs_nz4 hs_nz5 hs_nz6 hs_nz7 hs_nz8 hs_nz9 hs_nz10 hs_nz11 hs_nz12)
  have hR1 := b1_step_ord_xt_staged hF₀ hF₁ hF₂ hF₃ hM1.2.2 hM3.2.2 hR0.2.2.2 _ _ _ _ _ (c2b_eq1_R1_cond v₁ v₂ v₃ hc1 hc2 hs hv1 hv2 hv3 hv_nz1 hs_nz1 hs_nz2 hs_nz3 hs_nz4 hs_nz5 hs_nz6 hs_nz7 hs_nz8 hs_nz9 hs_nz10 hs_nz11 hs_nz12)
  have hR2 := b1_step_ord_xt_staged hF₀ hF₁ hF₂ hF₃ hM0.2.2 hR1.2.2.1 hR0.2.2.1 _ _ _ _ _ (c2b_eq1_R2_cond v₁ v₂ v₃ hc1 hc2 hs hv1 hv2 hv3 hv_nz1 hs_nz1 hs_nz2 hs_nz3 hs_nz4 hs_nz5 hs_nz6 hs_nz7 hs_nz8 hs_nz9 hs_nz10 hs_nz11 hs_nz12)
  have hR3 := b1_step_ord_xt_staged hF₀ hF₁ hF₂ hF₃ hR2.2.1 hR1.2.1 hR0.2.1 _ _ _ _ _ (c2b_eq1_R3_cond v₁ v₂ v₃ hc1 hc2 hs hv1 hv2 hv3 hv_nz1 hs_nz1 hs_nz2 hs_nz3 hs_nz4 hs_nz5 hs_nz6 hs_nz7 hs_nz8 hs_nz9 hs_nz10 hs_nz11 hs_nz12)
  refine finish_xt_chamber ⟨hM0.1, hM0.2.1⟩ ⟨hM1.1, hM1.2.1⟩ ⟨hM2.1, hM2.2.1⟩
    ⟨hM3.1, hM3.2.1⟩ ⟨hM4.1, hM4.2.1⟩ ⟨hM5.1, hM5.2.1⟩
    hL0.1 hL1.1 hL2.1 hL3.1 hR0.1 hR1.1 hR2.1 hR3.1 2 1 0 ?_
  simp only [leftPath, rightPath, step₁₂₃, step₁₂₄, step₁₃₄, step₂₃₄, onTriple, readTriple,
    Function.update_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Fin.isValue, Fin.reduceEq, ↓reduceIte]
  exact pgl2_of_ord_neK hL3.2.1 hR3.2.2.2 1 0 (by dsimp; omega)

set_option linter.unusedVariables false in
private theorem c2b_mid1_M0_cond {K : Type u} [Field K] [CharZero K]
    (v₁ v₂ v₃ : ℤ) {c₁ c₂ s : K}
    (hc1 : c₁ ≠ 0) (hc2 : c₂ ≠ 0) (hs : s ≠ 0)
    (hv1 : 0 ≤ v₁)
    (hv2 : v₂ = v₁)
    (hlo : v₁ + 1 < v₃)
    (hhi : v₃ < 2 * v₁ + 2)
    (hv_nz1 : ((v₁ : K) + (1 : K)) ≠ 0)
    (hs_nz1 : ((c₂ * (v₁ : K)) + c₂ + s) ≠ 0) :
    XTCondQ (.XE (.TE 0)) 0 ((v₁) * 1 + (-v₁)) ⟨4, 0, [1]⟩ ⟨4, 0, [c₂ * ((((1 : K)) / (c₂)))]⟩ ∧
    XTCondQ (.XL) (match (.XE (.TE 0) : XTMode) with | .XL => 0 | .XR => (v₁) * 1 + (-v₁) | .XE _ => 0) ((v₃) * 1 + (-v₁ - 1))
      (xtAddJ (.XE (.TE 0)) ⟨4, 0, [1]⟩ ⟨4, 0, [c₂ * ((((1 : K)) / (c₂)))]⟩) ⟨4, 1, [(1 : K)]⟩ ∧
    JPDivOK ⟨4, 0, [-(c₁ * ((((1 : K)) / (c₂))))]⟩ (xtAddJ (.XL) (xtAddJ (.XE (.TE 0)) ⟨4, 0, [1]⟩ ⟨4, 0, [c₂ * ((((1 : K)) / (c₂)))]⟩) ⟨4, 1, [(1 : K)]⟩) ⟨3, 0, [(((-c₁)) / ((2 : K) * c₂))]⟩ ∧
    JPDivOK (jpMul ⟨4, 1, [(1 : K)]⟩ ⟨3, 0, [(((-c₁)) / ((2 : K) * c₂))]⟩) ⟨4, 0, [(((1 : K)) / (c₂))]⟩ ⟨2, 1, [(((-c₁)) / ((2 : K)))]⟩ := by
  try generalize h__d1 : ((v₁ : K) + (1 : K)) = d__1 at *
  try generalize h__d2 : ((c₂ * (v₁ : K)) + c₂ + s) = d__2 at *
  refine ⟨⟨by b1_om, by b1_om, by b1_om, by b1_zto, by b1_nz_goal (by norm_num : (2 : K) ≠ 0)⟩, (by b1_om),
    ⟨by b1_om, by b1_nz_goal (by norm_num : (2 : K) ≠ 0), by b1_om, by b1_om, by b1_eq⟩,
    ⟨by b1_om, by b1_nz_goal (div_ne_zero ((by norm_num : (1 : K) ≠ 0)) (hc2)), by b1_om, by b1_om, by b1_eq⟩⟩

set_option linter.unusedVariables false in
private theorem c2b_mid1_M1_cond {K : Type u} [Field K] [CharZero K]
    (v₁ v₂ v₃ : ℤ) {c₁ c₂ s : K}
    (hc1 : c₁ ≠ 0) (hc2 : c₂ ≠ 0) (hs : s ≠ 0)
    (hv1 : 0 ≤ v₁)
    (hv2 : v₂ = v₁)
    (hlo : v₁ + 1 < v₃)
    (hhi : v₃ < 2 * v₁ + 2)
    (hv_nz1 : ((v₁ : K) + (1 : K)) ≠ 0)
    (hs_nz1 : ((c₂ * (v₁ : K)) + c₂ + s) ≠ 0) :
    XTCondQ (.XE (.TE 0)) 0 ((v₁) * 1 + (-v₁)) ⟨4, 0, [1]⟩ ⟨4, 0, [c₂ * ((((2 : K)) / (c₂)))]⟩ ∧
    XTCondQ (.XL) (match (.XE (.TE 0) : XTMode) with | .XL => 0 | .XR => (v₁) * 1 + (-v₁) | .XE _ => 0) ((v₃) * 1 + (-v₁ - 1))
      (xtAddJ (.XE (.TE 0)) ⟨4, 0, [1]⟩ ⟨4, 0, [c₂ * ((((2 : K)) / (c₂)))]⟩) ⟨4, 1, [(1 : K)]⟩ ∧
    JPDivOK ⟨4, 0, [-(c₁ * ((((2 : K)) / (c₂))))]⟩ (xtAddJ (.XL) (xtAddJ (.XE (.TE 0)) ⟨4, 0, [1]⟩ ⟨4, 0, [c₂ * ((((2 : K)) / (c₂)))]⟩) ⟨4, 1, [(1 : K)]⟩) ⟨3, 0, [(((-(2 : K) * c₁)) / ((3 : K) * c₂))]⟩ ∧
    JPDivOK (jpMul ⟨4, 1, [(1 : K)]⟩ ⟨3, 0, [(((-(2 : K) * c₁)) / ((3 : K) * c₂))]⟩) ⟨4, 0, [(((2 : K)) / (c₂))]⟩ ⟨3, 1, [(((-c₁)) / ((3 : K)))]⟩ := by
  try generalize h__d1 : ((v₁ : K) + (1 : K)) = d__1 at *
  try generalize h__d2 : ((c₂ * (v₁ : K)) + c₂ + s) = d__2 at *
  refine ⟨⟨by b1_om, by b1_om, by b1_om, by b1_zto, by b1_nz_goal (by norm_num : (3 : K) ≠ 0)⟩, (by b1_om),
    ⟨by b1_om, by b1_nz_goal (by norm_num : (3 : K) ≠ 0), by b1_om, by b1_om, by b1_eq⟩,
    ⟨by b1_om, by b1_nz_goal (div_ne_zero ((by norm_num : (2 : K) ≠ 0)) (hc2)), by b1_om, by b1_om, by b1_eq⟩⟩

set_option linter.unusedVariables false in
private theorem c2b_mid1_M2_cond {K : Type u} [Field K] [CharZero K]
    (v₁ v₂ v₃ : ℤ) {c₁ c₂ s : K}
    (hc1 : c₁ ≠ 0) (hc2 : c₂ ≠ 0) (hs : s ≠ 0)
    (hv1 : 0 ≤ v₁)
    (hv2 : v₂ = v₁)
    (hlo : v₁ + 1 < v₃)
    (hhi : v₃ < 2 * v₁ + 2)
    (hv_nz1 : ((v₁ : K) + (1 : K)) ≠ 0)
    (hs_nz1 : ((c₂ * (v₁ : K)) + c₂ + s) ≠ 0) :
    XTCondQ (.XE (.TE 0)) 0 ((v₁) * 1 + (-v₁)) ⟨4, 0, [1]⟩ ⟨4, 0, [c₂ * ((((1 : K)) / (c₂)))]⟩ ∧
    XTCondQ (.XL) (match (.XE (.TE 0) : XTMode) with | .XL => 0 | .XR => (v₁) * 1 + (-v₁) | .XE _ => 0) ((v₃) * 1 + (-v₁ - 1))
      (xtAddJ (.XE (.TE 0)) ⟨4, 0, [1]⟩ ⟨4, 0, [c₂ * ((((1 : K)) / (c₂)))]⟩) ⟨4, 1, [(2 : K)]⟩ ∧
    JPDivOK ⟨4, 0, [-(c₁ * ((((1 : K)) / (c₂))))]⟩ (xtAddJ (.XL) (xtAddJ (.XE (.TE 0)) ⟨4, 0, [1]⟩ ⟨4, 0, [c₂ * ((((1 : K)) / (c₂)))]⟩) ⟨4, 1, [(2 : K)]⟩) ⟨3, 0, [(((-c₁)) / ((2 : K) * c₂))]⟩ ∧
    JPDivOK (jpMul ⟨4, 1, [(2 : K)]⟩ ⟨3, 0, [(((-c₁)) / ((2 : K) * c₂))]⟩) ⟨4, 0, [(((1 : K)) / (c₂))]⟩ ⟨3, 1, [(-c₁)]⟩ := by
  try generalize h__d1 : ((v₁ : K) + (1 : K)) = d__1 at *
  try generalize h__d2 : ((c₂ * (v₁ : K)) + c₂ + s) = d__2 at *
  refine ⟨⟨by b1_om, by b1_om, by b1_om, by b1_zto, by b1_nz_goal (by norm_num : (2 : K) ≠ 0)⟩, (by b1_om),
    ⟨by b1_om, by b1_nz_goal (by norm_num : (2 : K) ≠ 0), by b1_om, by b1_om, by b1_eq⟩,
    ⟨by b1_om, by b1_nz_goal (div_ne_zero ((by norm_num : (1 : K) ≠ 0)) (hc2)), by b1_om, by b1_om, by b1_eq⟩⟩

set_option linter.unusedVariables false in
private theorem c2b_mid1_M3_cond {K : Type u} [Field K] [CharZero K]
    (v₁ v₂ v₃ : ℤ) {c₁ c₂ s : K}
    (hc1 : c₁ ≠ 0) (hc2 : c₂ ≠ 0) (hs : s ≠ 0)
    (hv1 : 0 ≤ v₁)
    (hv2 : v₂ = v₁)
    (hlo : v₁ + 1 < v₃)
    (hhi : v₃ < 2 * v₁ + 2)
    (hv_nz1 : ((v₁ : K) + (1 : K)) ≠ 0)
    (hs_nz1 : ((c₂ * (v₁ : K)) + c₂ + s) ≠ 0) :
    XTCondQ (.XE (.TE 0)) 0 ((v₁) * 1 + (-v₁)) ⟨4, 0, [1]⟩ ⟨4, 0, [c₂ * ((((3 : K)) / (c₂)))]⟩ ∧
    XTCondQ (.XL) (match (.XE (.TE 0) : XTMode) with | .XL => 0 | .XR => (v₁) * 1 + (-v₁) | .XE _ => 0) ((v₃) * 1 + (-v₁ - 1))
      (xtAddJ (.XE (.TE 0)) ⟨4, 0, [1]⟩ ⟨4, 0, [c₂ * ((((3 : K)) / (c₂)))]⟩) ⟨4, 1, [(1 : K)]⟩ ∧
    JPDivOK ⟨4, 0, [-(c₁ * ((((3 : K)) / (c₂))))]⟩ (xtAddJ (.XL) (xtAddJ (.XE (.TE 0)) ⟨4, 0, [1]⟩ ⟨4, 0, [c₂ * ((((3 : K)) / (c₂)))]⟩) ⟨4, 1, [(1 : K)]⟩) ⟨2, 0, [(((-(3 : K) * c₁)) / ((4 : K) * c₂))]⟩ ∧
    JPDivOK (jpMul ⟨4, 1, [(1 : K)]⟩ ⟨2, 0, [(((-(3 : K) * c₁)) / ((4 : K) * c₂))]⟩) ⟨4, 0, [(((3 : K)) / (c₂))]⟩ ⟨2, 1, [(((-c₁)) / ((4 : K)))]⟩ := by
  try generalize h__d1 : ((v₁ : K) + (1 : K)) = d__1 at *
  try generalize h__d2 : ((c₂ * (v₁ : K)) + c₂ + s) = d__2 at *
  refine ⟨⟨by b1_om, by b1_om, by b1_om, by b1_zto, by b1_nz_goal (by norm_num : (4 : K) ≠ 0)⟩, (by b1_om),
    ⟨by b1_om, by b1_nz_goal (by norm_num : (4 : K) ≠ 0), by b1_om, by b1_om, by b1_eq⟩,
    ⟨by b1_om, by b1_nz_goal (div_ne_zero ((by norm_num : (3 : K) ≠ 0)) (hc2)), by b1_om, by b1_om, by b1_eq⟩⟩

set_option linter.unusedVariables false in
private theorem c2b_mid1_M4_cond {K : Type u} [Field K] [CharZero K]
    (v₁ v₂ v₃ : ℤ) {c₁ c₂ s : K}
    (hc1 : c₁ ≠ 0) (hc2 : c₂ ≠ 0) (hs : s ≠ 0)
    (hv1 : 0 ≤ v₁)
    (hv2 : v₂ = v₁)
    (hlo : v₁ + 1 < v₃)
    (hhi : v₃ < 2 * v₁ + 2)
    (hv_nz1 : ((v₁ : K) + (1 : K)) ≠ 0)
    (hs_nz1 : ((c₂ * (v₁ : K)) + c₂ + s) ≠ 0) :
    XTCondQ (.XE (.TE 0)) 0 ((v₁) * 1 + (-v₁)) ⟨4, 0, [1]⟩ ⟨4, 0, [c₂ * ((((1 : K)) / (c₂)))]⟩ ∧
    XTCondQ (.XL) (match (.XE (.TE 0) : XTMode) with | .XL => 0 | .XR => (v₁) * 1 + (-v₁) | .XE _ => 0) ((v₃) * 1 + (-v₁ - 1))
      (xtAddJ (.XE (.TE 0)) ⟨4, 0, [1]⟩ ⟨4, 0, [c₂ * ((((1 : K)) / (c₂)))]⟩) ⟨4, 1, [(3 : K)]⟩ ∧
    JPDivOK ⟨4, 0, [-(c₁ * ((((1 : K)) / (c₂))))]⟩ (xtAddJ (.XL) (xtAddJ (.XE (.TE 0)) ⟨4, 0, [1]⟩ ⟨4, 0, [c₂ * ((((1 : K)) / (c₂)))]⟩) ⟨4, 1, [(3 : K)]⟩) ⟨2, 0, [(((-c₁)) / ((2 : K) * c₂))]⟩ ∧
    JPDivOK (jpMul ⟨4, 1, [(3 : K)]⟩ ⟨2, 0, [(((-c₁)) / ((2 : K) * c₂))]⟩) ⟨4, 0, [(((1 : K)) / (c₂))]⟩ ⟨2, 1, [(((-(3 : K) * c₁)) / ((2 : K)))]⟩ := by
  try generalize h__d1 : ((v₁ : K) + (1 : K)) = d__1 at *
  try generalize h__d2 : ((c₂ * (v₁ : K)) + c₂ + s) = d__2 at *
  refine ⟨⟨by b1_om, by b1_om, by b1_om, by b1_zto, by b1_nz_goal (by norm_num : (2 : K) ≠ 0)⟩, (by b1_om),
    ⟨by b1_om, by b1_nz_goal (by norm_num : (2 : K) ≠ 0), by b1_om, by b1_om, by b1_eq⟩,
    ⟨by b1_om, by b1_nz_goal (div_ne_zero ((by norm_num : (1 : K) ≠ 0)) (hc2)), by b1_om, by b1_om, by b1_eq⟩⟩

set_option linter.unusedVariables false in
private theorem c2b_mid1_M5_cond {K : Type u} [Field K] [CharZero K]
    (v₁ v₂ v₃ : ℤ) {c₁ c₂ s : K}
    (hc1 : c₁ ≠ 0) (hc2 : c₂ ≠ 0) (hs : s ≠ 0)
    (hv1 : 0 ≤ v₁)
    (hv2 : v₂ = v₁)
    (hlo : v₁ + 1 < v₃)
    (hhi : v₃ < 2 * v₁ + 2)
    (hv_nz1 : ((v₁ : K) + (1 : K)) ≠ 0)
    (hs_nz1 : ((c₂ * (v₁ : K)) + c₂ + s) ≠ 0) :
    XTCondQ (.XL) 0 ((v₁) * 1 + 1) ⟨4, 0, [1]⟩ ⟨4, 0, [c₂ * (((s) / (c₂)))]⟩ ∧
    XTCondQ (.XL) (match (.XL : XTMode) with | .XL => 0 | .XR => (v₁) * 1 + 1 | .XE _ => 0) ((v₃) * 1 + 0)
      (xtAddJ (.XL) ⟨4, 0, [1]⟩ ⟨4, 0, [c₂ * (((s) / (c₂)))]⟩) ⟨4, 1, [(3 : K)]⟩ ∧
    JPDivOK ⟨4, 0, [-(c₁ * (((s) / (c₂))))]⟩ (xtAddJ (.XL) (xtAddJ (.XL) ⟨4, 0, [1]⟩ ⟨4, 0, [c₂ * (((s) / (c₂)))]⟩) ⟨4, 1, [(3 : K)]⟩) ⟨2, 0, [(((-c₁ * s)) / (c₂))]⟩ ∧
    JPDivOK (jpMul ⟨4, 1, [(3 : K)]⟩ ⟨2, 0, [(((-c₁ * s)) / (c₂))]⟩) ⟨4, 0, [((s) / (c₂))]⟩ ⟨2, 1, [(-(3 : K) * c₁)]⟩ := by
  try generalize h__d1 : ((v₁ : K) + (1 : K)) = d__1 at *
  try generalize h__d2 : ((c₂ * (v₁ : K)) + c₂ + s) = d__2 at *
  refine ⟨(by b1_om), (by b1_om),
    ⟨by b1_om, by b1_nz_goal (by norm_num : (1 : K) ≠ 0), by b1_om, by b1_om, by b1_eq⟩,
    ⟨by b1_om, by b1_nz_goal (div_ne_zero (hs) (hc2)), by b1_om, by b1_om, by b1_eq⟩⟩

set_option linter.unusedVariables false in
set_option maxHeartbeats 2400000 in
private theorem c2b_mid1_L0_cond {K : Type u} [Field K] [CharZero K]
    (v₁ v₂ v₃ : ℤ) {c₁ c₂ s : K}
    (hc1 : c₁ ≠ 0) (hc2 : c₂ ≠ 0) (hs : s ≠ 0)
    (hv1 : 0 ≤ v₁)
    (hv2 : v₂ = v₁)
    (hlo : v₁ + 1 < v₃)
    (hhi : v₃ < 2 * v₁ + 2)
    (hv_nz1 : ((v₁ : K) + (1 : K)) ≠ 0)
    (hs_nz1 : ((c₂ * (v₁ : K)) + c₂ + s) ≠ 0) :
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
       ⟨2, 2, [(((c₁ * c₁ * c₁ * c₁)) / ((3 : K) * c₂ * c₂ * c₂ * c₂)), ((((v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / ((3 : K) * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨2, 2, [(((c₁ * c₁ * c₁ * c₁)) / ((3 : K) * c₂ * c₂ * c₂ * c₂)), ((((v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / ((3 : K) * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨2, 1, [(-(2 : K) * (v₁ : K) * c₁ - (2 : K) * c₁), ((3 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ - (2 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ + (5 : K) * (v₁ : K) * c₁ * c₁ - (2 : K) * (v₃ : K) * c₁ * c₁ + (2 : K) * c₁ * c₁)]⟩,
       ⟨2, 1, [(-(v₁ : K) * c₁ - c₁), ((((v₁ : K) * (v₁ : K) * c₁ * c₁ - (2 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ + (v₁ : K) * c₁ * c₁ - (2 : K) * (v₃ : K) * c₁ * c₁)) / ((2 : K)))]⟩,
       ⟨2, 0, [(((-c₂)) / (c₁))]⟩,
       ⟨2, -1, [(((-(1 : K))) / ((2 : K) * c₁ * ((v₁ : K) + (1 : K)))), (((-(3 : K) * (v₁ : K) + (2 : K) * (v₃ : K) - (2 : K))) / ((4 : K) * ((v₁ : K) + (1 : K))))]⟩,
       ⟨2, -1, [(((-(1 : K))) / (c₁ * ((v₁ : K) + (1 : K)))), (((-(v₁ : K) + (2 : K) * (v₃ : K))) / ((2 : K) * ((v₁ : K) + (1 : K))))]⟩,
       ⟨2, 0, [(((-c₁)) / (c₂))]⟩,
       ⟨⟨2, 1, [(((-(1 : K))) / ((2 : K) * c₁ * ((v₁ : K) + (1 : K)))), (((-(3 : K) * (v₁ : K) + (2 : K) * (v₃ : K) - (2 : K))) / ((4 : K) * ((v₁ : K) + (1 : K))))]⟩, ⟨2, 1, [(((1 : K)) / ((2 : K) * ((v₁ : K) + (1 : K)))), ((((v₁ : K) * c₁ - (2 : K) * (v₃ : K) * c₁)) / ((4 : K) * ((v₁ : K) + (1 : K))))]⟩, ⟨2, 0, [(((-(1 : K))) / (c₁ * c₂ * ((v₁ : K) + (1 : K)))), (((-(3 : K) * (v₁ : K) + (2 : K) * (v₃ : K))) / ((2 : K) * c₂ * ((v₁ : K) + (1 : K))))]⟩, ⟨2, 0, [(((1 : K)) / (c₂ * ((v₁ : K) + (1 : K)))), ((((v₁ : K) * c₁ - (2 : K) * (v₃ : K) * c₁)) / ((2 : K) * c₂ * ((v₁ : K) + (1 : K))))]⟩⟩,
       ⟨⟨2, 1, [(-(2 : K) * (v₁ : K) * c₁ - (2 : K) * c₁), ((3 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ - (2 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ + (5 : K) * (v₁ : K) * c₁ * c₁ - (2 : K) * (v₃ : K) * c₁ * c₁ + (2 : K) * c₁ * c₁)]⟩, ⟨1, 0, [(-(2 : K) * (v₁ : K) * c₁ * c₂ - (2 : K) * c₁ * c₂)]⟩, ⟨1, 1, [(((-c₁)) / (c₂ * c₂))]⟩, ⟨2, 0, [(((-c₁)) / (c₂))]⟩⟩,
       ⟨⟨1, 1, [(-(v₁ : K) * c₁ - c₁)]⟩, ⟨1, 1, [((((2 : K) * (v₁ : K) * c₁ * c₁ + (2 : K) * c₁ * c₁)) / ((3 : K)))]⟩, ⟨1, 0, [(((1 : K)) / ((2 : K) * c₂))]⟩, ⟨1, 0, [(((-c₁)) / ((3 : K) * c₂))]⟩⟩⟩ := by
  dsimp (config := { zeta := true, beta := true, iota := true, proj := true }) only [B1StepStgCond]
  try generalize h__d1 : ((v₁ : K) + (1 : K)) = d__1 at *
  try generalize h__d2 : ((c₂ * (v₁ : K)) + c₂ + s) = d__2 at *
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
set_option maxHeartbeats 2400000 in
private theorem c2b_mid1_L1_cond {K : Type u} [Field K] [CharZero K]
    (v₁ v₂ v₃ : ℤ) {c₁ c₂ s : K}
    (hc1 : c₁ ≠ 0) (hc2 : c₂ ≠ 0) (hs : s ≠ 0)
    (hv1 : 0 ≤ v₁)
    (hv2 : v₂ = v₁)
    (hlo : v₁ + 1 < v₃)
    (hhi : v₃ < 2 * v₁ + 2)
    (hv_nz1 : ((v₁ : K) + (1 : K)) ≠ 0)
    (hs_nz1 : ((c₂ * (v₁ : K)) + c₂ + s) ≠ 0) :
    B1StepStgCond ⟨.XE (.TL), .XR, .XE (.TL), .XL, .XL, .XE (.TR), .XL, .XL, .XR, .XL, .XR, .XL, .XR, .XL, .XL, .XL⟩ (v₁) (v₁) (v₃) c₁ c₂
      ⟨(-2 * v₂ + v₃ - 2), (v₁ - 2 * v₂ + v₃ - 1), (-2 * v₂ + v₃ - 1), (v₁ - 2 * v₂ + v₃ - 1)⟩ ⟨(-v₁ - 1), 0, (-v₁), 0⟩ ⟨(-v₁ - 1), 0, (-v₁), 0⟩
      ⟨⟨2, 1, [(((-(1 : K))) / ((2 : K) * c₁ * ((v₁ : K) + (1 : K)))), (((-(3 : K) * (v₁ : K) + (2 : K) * (v₃ : K) - (2 : K))) / ((4 : K) * ((v₁ : K) + (1 : K))))]⟩, ⟨2, 1, [(((1 : K)) / ((2 : K) * ((v₁ : K) + (1 : K)))), ((((v₁ : K) * c₁ - (2 : K) * (v₃ : K) * c₁)) / ((4 : K) * ((v₁ : K) + (1 : K))))]⟩, ⟨2, 0, [(((-(1 : K))) / (c₁ * c₂ * ((v₁ : K) + (1 : K)))), (((-(3 : K) * (v₁ : K) + (2 : K) * (v₃ : K))) / ((2 : K) * c₂ * ((v₁ : K) + (1 : K))))]⟩, ⟨2, 0, [(((1 : K)) / (c₂ * ((v₁ : K) + (1 : K)))), ((((v₁ : K) * c₁ - (2 : K) * (v₃ : K) * c₁)) / ((2 : K) * c₂ * ((v₁ : K) + (1 : K))))]⟩⟩
      ⟨⟨4, 1, [(1 : K)]⟩, ⟨2, 1, [(((-c₁)) / ((4 : K)))]⟩, ⟨4, 0, [(((3 : K)) / (c₂))]⟩, ⟨2, 0, [(((-(3 : K) * c₁)) / ((4 : K) * c₂))]⟩⟩
      ⟨⟨4, 1, [(3 : K)]⟩, ⟨2, 1, [(((-(3 : K) * c₁)) / ((2 : K)))]⟩, ⟨4, 0, [(((1 : K)) / (c₂))]⟩, ⟨2, 0, [(((-c₁)) / ((2 : K) * c₂))]⟩⟩
      ⟨(-v₁ - 2 * v₂ + 2 * v₃ - 3), (-2 * v₂ + 2 * v₃ - 2), (-v₁ - 2 * v₂ + 2 * v₃ - 2), (-2 * v₂ + 2 * v₃ - 2)⟩ ⟨(-v₃), (2 * v₁ + v₂ - 2 * v₃ + 3), (-v₁ - 2 * v₂ + v₃ - 2), (v₁ - v₂)⟩ ⟨(-v₃), (2 * v₂ - 2 * v₃ + 2), (-v₁ - v₂ + v₃ - 1), (-v₁ + v₂)⟩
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
       ⟨2, 0, [c₁, ((((3 : K) * (v₁ : K) * c₁ * c₁)) / ((4 : K)))]⟩,
       ⟨2, 0, [c₂, ((((3 : K) * (v₁ : K) * c₁ * c₂)) / ((4 : K)))]⟩,
       ⟨1, 0, [(1 : K)]⟩,
       ⟨1, 0, [c₁]⟩,
       ⟨1, 0, [c₂]⟩,
       ⟨2, 0, [(1 : K), (((-(3 : K) * (v₃ : K) * c₁)) / ((4 : K)))]⟩,
       ⟨2, 1, [(((-(3 : K))) / (c₂ * ((v₁ : K) + (1 : K)))), ((((3 : K) * (v₁ : K) * c₁ + (12 : K) * (v₃ : K) * c₁ + (9 : K) * c₁)) / ((4 : K) * c₂ * ((v₁ : K) + (1 : K))))]⟩,
       ⟨1, 1, [(((-(3 : K))) / (c₁ * ((v₁ : K) + (1 : K))))]⟩,
       ⟨1, 2, [(((9 : K)) / (c₁ * c₂ * ((v₁ : K) + (1 : K)) * ((v₁ : K) + (1 : K))))]⟩,
       ⟨2, 1, [((((3 : K) * c₁)) / ((4 : K) * ((v₁ : K) + (1 : K)) * c₂ * c₂)), ((((27 : K) * (v₁ : K) * c₁ * c₁ - (12 : K) * (v₃ : K) * c₁ * c₁ + (12 : K) * c₁ * c₁)) / ((16 : K) * ((v₁ : K) + (1 : K)) * c₂ * c₂))]⟩,
       ⟨2, 1, [(((3 : K)) / ((4 : K) * c₂ * ((v₁ : K) + (1 : K)))), ((((27 : K) * (v₁ : K) * c₁ - (12 : K) * (v₃ : K) * c₁ + (12 : K) * c₁)) / ((16 : K) * c₂ * ((v₁ : K) + (1 : K))))]⟩,
       ⟨2, 0, [((((3 : K) * c₁ * c₁)) / ((8 : K) * c₂ * c₂)), (((-(9 : K) * (v₃ : K) * c₁ * c₁ * c₁)) / ((32 : K) * c₂ * c₂))]⟩,
       ⟨1, 0, [((((3 : K) * c₁ * c₁)) / ((8 : K) * ((v₁ : K) + (1 : K)) * c₂ * c₂ * c₂))]⟩,
       ⟨2, 0, [((((3 : K) * c₁ * c₁)) / ((8 : K) * c₂ * c₂))]⟩,
       ⟨2, 1, [((((9 : K) * c₁ * c₁ * c₁)) / ((32 : K) * ((v₁ : K) + (1 : K)) * c₂ * c₂ * c₂ * c₂)), ((((81 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ - (36 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ + (36 : K) * c₁ * c₁ * c₁ * c₁)) / ((128 : K) * ((v₁ : K) + (1 : K)) * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨2, 2, [((((27 : K) * c₁ * c₁ * c₁)) / ((32 : K) * ((v₁ : K) + (1 : K)) * ((v₁ : K) + (1 : K)) * c₂ * c₂ * c₂ * c₂ * c₂)), ((((297 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ - (297 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ + (108 : K) * c₁ * c₁ * c₁ * c₁)) / ((128 : K) * ((v₁ : K) + (1 : K)) * ((v₁ : K) + (1 : K)) * c₂ * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨2, 2, [((((27 : K) * c₁ * c₁ * c₁)) / ((32 : K) * ((v₁ : K) + (1 : K)) * ((v₁ : K) + (1 : K)) * c₂ * c₂ * c₂ * c₂ * c₂)), ((((216 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ - (216 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ + (27 : K) * c₁ * c₁ * c₁ * c₁)) / ((128 : K) * ((v₁ : K) + (1 : K)) * ((v₁ : K) + (1 : K)) * c₂ * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 2, [((((27 : K) * c₁ * c₁ * c₁)) / ((32 : K) * ((v₁ : K) + (1 : K)) * ((v₁ : K) + (1 : K)) * c₂ * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨2, 2, [((((27 : K) * c₁ * c₁)) / ((32 : K) * ((v₁ : K) + (1 : K)) * ((v₁ : K) + (1 : K)) * c₂ * c₂ * c₂ * c₂)), ((((297 : K) * (v₁ : K) * c₁ * c₁ * c₁ - (297 : K) * (v₃ : K) * c₁ * c₁ * c₁ + (108 : K) * c₁ * c₁ * c₁)) / ((128 : K) * ((v₁ : K) + (1 : K)) * ((v₁ : K) + (1 : K)) * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨2, 2, [((((27 : K) * c₁ * c₁)) / ((32 : K) * ((v₁ : K) + (1 : K)) * ((v₁ : K) + (1 : K)) * c₂ * c₂ * c₂ * c₂)), ((((297 : K) * (v₁ : K) * c₁ * c₁ * c₁ - (297 : K) * (v₃ : K) * c₁ * c₁ * c₁ + (108 : K) * c₁ * c₁ * c₁)) / ((128 : K) * ((v₁ : K) + (1 : K)) * ((v₁ : K) + (1 : K)) * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨2, 0, [(-(1 : K)), ((((3 : K) * (v₁ : K) * c₁ - (3 : K) * (v₃ : K) * c₁ + (3 : K) * c₁)) / ((4 : K)))]⟩,
       ⟨1, 0, [(-(1 : K))]⟩,
       ⟨2, 0, [(((-c₂)) / (c₁))]⟩,
       ⟨1, 0, [(-(1 : K))]⟩,
       ⟨1, 0, [(-(1 : K))]⟩,
       ⟨2, 0, [(((-c₁)) / (c₂))]⟩,
       ⟨⟨1, 2, [(((1 : K)) / ((2 : K) * c₁ * ((v₁ : K) + (1 : K))))]⟩, ⟨1, 2, [(((-(1 : K))) / ((2 : K) * ((v₁ : K) + (1 : K))))]⟩, ⟨1, 1, [(((3 : K)) / (c₁ * c₂ * ((v₁ : K) + (1 : K))))]⟩, ⟨1, 1, [(((-(3 : K))) / (c₂ * ((v₁ : K) + (1 : K))))]⟩⟩,
       ⟨⟨2, 0, [(-(1 : K)), ((((3 : K) * (v₁ : K) * c₁ - (3 : K) * (v₃ : K) * c₁ + (3 : K) * c₁)) / ((4 : K)))]⟩, ⟨1, -1, [((((4 : K) * (v₁ : K) * c₁ * c₂ + (4 : K) * c₁ * c₂)) / ((3 : K)))]⟩, ⟨1, 1, [(((3 : K)) / ((4 : K) * ((v₁ : K) + (1 : K)) * c₂ * c₂))]⟩, ⟨2, 0, [(((-c₁)) / (c₂))]⟩⟩,
       ⟨⟨1, 0, [(-(1 : K))]⟩, ⟨1, 0, [(((-(3 : K) * (v₁ : K) * c₁ * c₁ - (3 : K) * c₁ * c₁)) / ((8 : K)))]⟩, ⟨1, 0, [(((-(1 : K))) / (c₁ * c₂ * ((v₁ : K) + (1 : K))))]⟩, ⟨1, 0, [(((-(3 : K) * c₁)) / ((8 : K) * c₂))]⟩⟩⟩ := by
  dsimp (config := { zeta := true, beta := true, iota := true, proj := true }) only [B1StepStgCond]
  try generalize h__d1 : ((v₁ : K) + (1 : K)) = d__1 at *
  try generalize h__d2 : ((c₂ * (v₁ : K)) + c₂ + s) = d__2 at *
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
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp⟩,
     ⟨⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-27 : K) ≠ 0)) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (32 : K) ≠ 0)) hv_nz1) hv_nz1) hc2) hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-27 : K) ≠ 0)) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (32 : K) ≠ 0)) hv_nz1) hv_nz1) hc2) hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-27 : K) ≠ 0)) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (32 : K) ≠ 0)) hv_nz1) hv_nz1) hc2) hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (by norm_num : (-1 : K) ≠ 0), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (by norm_num : (-1 : K) ≠ 0), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero ((by norm_num : (-1 : K) ≠ 0)) hc2) (hc1)), by b1_om, by b1_om, by b1_eq⟩,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp⟩⟩

set_option linter.unusedVariables false in
set_option maxHeartbeats 2400000 in
private theorem c2b_mid1_L2_cond {K : Type u} [Field K] [CharZero K]
    (v₁ v₂ v₃ : ℤ) {c₁ c₂ s : K}
    (hc1 : c₁ ≠ 0) (hc2 : c₂ ≠ 0) (hs : s ≠ 0)
    (hv1 : 0 ≤ v₁)
    (hv2 : v₂ = v₁)
    (hlo : v₁ + 1 < v₃)
    (hhi : v₃ < 2 * v₁ + 2)
    (hv_nz1 : ((v₁ : K) + (1 : K)) ≠ 0)
    (hs_nz1 : ((c₂ * (v₁ : K)) + c₂ + s) ≠ 0) :
    B1StepStgCond ⟨.XE (.TL), .XR, .XE (.TL), .XL, .XL, .XE (.TR), .XL, .XR, .XR, .XE (.TE 1), .XR, .XL, .XR, .XL, .XE (.TE 0), .XL⟩ (v₁) (v₁) (v₃) c₁ c₂
      ⟨(-2 * v₁ + 2 * v₂ - v₃), (v₁ + v₂ - v₃ + 2), (-2 * v₁ - 1), (v₁ - v₂)⟩ ⟨(-v₃), (2 * v₁ + v₂ - 2 * v₃ + 3), (-v₁ - 2 * v₂ + v₃ - 2), (v₁ - v₂)⟩ ⟨0, (v₁ + 1), 1, (v₁ + 1)⟩
      ⟨⟨2, 1, [(-(2 : K) * (v₁ : K) * c₁ - (2 : K) * c₁), ((3 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ - (2 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ + (5 : K) * (v₁ : K) * c₁ * c₁ - (2 : K) * (v₃ : K) * c₁ * c₁ + (2 : K) * c₁ * c₁)]⟩, ⟨1, 0, [(-(2 : K) * (v₁ : K) * c₁ * c₂ - (2 : K) * c₁ * c₂)]⟩, ⟨1, 1, [(((-c₁)) / (c₂ * c₂))]⟩, ⟨2, 0, [(((-c₁)) / (c₂))]⟩⟩
      ⟨⟨2, 0, [(-(1 : K)), ((((3 : K) * (v₁ : K) * c₁ - (3 : K) * (v₃ : K) * c₁ + (3 : K) * c₁)) / ((4 : K)))]⟩, ⟨1, -1, [((((4 : K) * (v₁ : K) * c₁ * c₂ + (4 : K) * c₁ * c₂)) / ((3 : K)))]⟩, ⟨1, 1, [(((3 : K)) / ((4 : K) * ((v₁ : K) + (1 : K)) * c₂ * c₂))]⟩, ⟨2, 0, [(((-c₁)) / (c₂))]⟩⟩
      ⟨⟨4, 1, [(3 : K)]⟩, ⟨2, 1, [(-(3 : K) * c₁)]⟩, ⟨4, 0, [((s) / (c₂))]⟩, ⟨2, 0, [(((-c₁ * s)) / (c₂))]⟩⟩
      ⟨(v₂ - v₃ + 1), (v₁ + v₂ - v₃ + 2), (-v₂ + v₃), (v₁ - v₂ + v₃)⟩ ⟨(-2 * v₁ + v₂ - v₃ - 1), (v₁ - v₃ + 1), (-2 * v₁ - 1), (v₁ - v₂)⟩ ⟨(-v₃), (v₁ - v₃ + 1), 1, (v₁ + 1)⟩
      ⟨⟨2, 1, [((((2 : K) * (v₁ : K) * c₁ * c₁ + (2 : K) * c₁ * c₁)) / (c₂)), (((-(3 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ + (2 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ - (5 : K) * (v₁ : K) * c₁ * c₁ * c₁ + (2 : K) * (v₃ : K) * c₁ * c₁ * c₁ - (2 : K) * c₁ * c₁ * c₁)) / (c₂))]⟩,
       ⟨2, 0, [((c₁) / (c₂)), (((-(3 : K) * (v₁ : K) * c₁ * c₁ + (3 : K) * (v₃ : K) * c₁ * c₁ - (3 : K) * c₁ * c₁)) / ((4 : K) * c₂))]⟩,
       ⟨1, 1, [(((-(3 : K) * c₁ * s)) / (c₂))]⟩,
       ⟨1, 1, [((2 : K) * (v₁ : K) * c₁ + (2 : K) * c₁)]⟩,
       ⟨1, 2, [(((-(3 : K) * c₁)) / (c₂ * c₂))]⟩,
       ⟨1, 2, [((((3 : K) * c₁ * c₁ * s)) / ((2 : K) * c₂ * c₂ * c₂))]⟩,
       ⟨2, 0, [(((-c₁ * s)) / (c₂ * c₂)), ((((3 : K) * c₁ * c₁ * s)) / ((2 : K) * c₂ * c₂))]⟩,
       ⟨2, 0, [(((c₁ * c₁ * s)) / (c₂ * c₂))]⟩,
       ⟨2, 2, [(((-(6 : K) * (v₁ : K) * c₁ * c₁ - (6 : K) * c₁ * c₁)) / (c₂)), ((((27 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ - (21 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ + (48 : K) * (v₁ : K) * c₁ * c₁ * c₁ - (21 : K) * (v₃ : K) * c₁ * c₁ * c₁ + (21 : K) * c₁ * c₁ * c₁)) / ((2 : K) * c₂))]⟩,
       ⟨1, 1, [(((-(3 : K) * c₁ * c₁ * c₁ * s)) / (c₂ * c₂ * c₂))]⟩,
       ⟨1, 0, [((((2 : K) * (v₁ : K) * c₁ * c₁ * c₁ * s + (2 : K) * c₁ * c₁ * c₁ * s)) / (c₂))]⟩,
       ⟨2, 2, [((((6 : K) * (v₁ : K) * c₁ * c₁ * c₁ + (6 : K) * c₁ * c₁ * c₁)) / (c₂)), (((-(27 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ + (21 : K) * (v₁ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ - (48 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ + (21 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ - (21 : K) * c₁ * c₁ * c₁ * c₁)) / ((2 : K) * c₂))]⟩,
       ⟨1, 0, [((4 : K) * (v₁ : K) * c₁ * c₁ + (4 : K) * c₁ * c₁)]⟩,
       ⟨1, 2, [(((-(6 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * s - (6 : K) * c₁ * c₁ * c₁ * c₁ * s)) / (c₂ * c₂ * c₂))]⟩,
       ⟨1, 0, [((2 : K) * (v₁ : K) * c₁ * c₂ + (2 : K) * c₁ * c₂)]⟩,
       ⟨1, 1, [(((-(3 : K) * c₁)) / (c₂))]⟩,
       ⟨1, -2, [((((2 : K) * c₂ * c₂ * c₂)) / ((3 : K) * s * c₁ * c₁))]⟩,
       ⟨2, 0, [(-c₁)]⟩,
       ⟨1, 0, [(1 : K)]⟩,
       ⟨1, 0, [(1 : K)]⟩,
       ⟨2, 0, [(1 : K), (((-(3 : K) * c₁)) / ((2 : K)))]⟩,
       ⟨1, 0, [c₁]⟩,
       ⟨1, 0, [c₂]⟩,
       ⟨1, 0, [(1 : K)]⟩,
       ⟨1, 0, [c₁]⟩,
       ⟨1, 0, [c₂]⟩,
       ⟨1, 0, [(1 : K)]⟩,
       ⟨2, 0, [c₁, (((-(3 : K) * (v₁ : K) * c₁ * c₁)) / ((2 : K)))]⟩,
       ⟨1, 0, [c₂]⟩,
       ⟨1, 0, [(1 : K)]⟩,
       ⟨1, 2, [(((-(3 : K) * c₁ * c₁)) / (c₂ * c₂))]⟩,
       ⟨1, 1, [((2 : K) * (v₁ : K) * c₁ + (2 : K) * c₁)]⟩,
       ⟨1, 2, [((((6 : K) * (v₁ : K) * c₁ * c₁ + (6 : K) * c₁ * c₁)) / (c₂))]⟩,
       ⟨1, 2, [((((3 : K) * c₁ * c₁ * c₁ * s)) / ((2 : K) * c₂ * c₂ * c₂))]⟩,
       ⟨1, 2, [((((3 : K) * c₁ * c₁ * s)) / ((2 : K) * c₂ * c₂))]⟩,
       ⟨1, 0, [(((c₁ * c₁ * s)) / (c₂ * c₂))]⟩,
       ⟨1, 0, [(((-c₁ * c₁ * c₁ * s * s)) / (c₂ * c₂ * c₂))]⟩,
       ⟨1, 1, [((((3 : K) * (v₁ : K) * c₁ * c₁ * c₁ * s + (3 : K) * c₁ * c₁ * c₁ * s)) / ((2 : K) * c₂ * c₂))]⟩,
       ⟨1, 3, [((((9 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s + (9 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s)) / ((4 : K) * c₂ * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 3, [(((-(9 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s)) / ((2 : K) * c₂ * c₂ * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 5, [((((27 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s + (27 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s)) / ((4 : K) * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 4, [(((-(27 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (27 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s)) / ((4 : K) * c₂ * c₂ * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 3, [(((-(9 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ * s - (9 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ * s - (9 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s)) / ((2 : K) * c₂ * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 3, [(((-(9 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ * s - (9 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ * s - (9 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s)) / ((2 : K) * c₂ * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 2, [((((3 : K) * (v₁ : K) * c₁ * c₁ + (3 : K) * c₁ * c₁)) / ((2 : K) * c₂))]⟩,
       ⟨1, 1, [(((-(3 : K) * (v₁ : K) * c₁ - (3 : K) * c₁)) / ((2 : K)))]⟩,
       ⟨1, 0, [(((-(v₁ : K) * c₂ * c₂ - c₂ * c₂ - c₂ * s)) / (c₁ * s))]⟩,
       ⟨1, -2, [((((2 : K) * c₂)) / ((3 : K) * ((v₁ : K) + (1 : K)) * c₁ * c₁))]⟩,
       ⟨1, -1, [(((-(2 : K))) / ((3 : K) * c₁ * ((v₁ : K) + (1 : K))))]⟩,
       ⟨1, 0, [(((-c₁ * s)) / (c₂ * ((c₂ * (v₁ : K)) + c₂ + s)))]⟩,
       ⟨⟨1, -1, [((((4 : K) * c₂)) / ((3 : K) * c₁))]⟩, ⟨1, -1, [(((-(4 : K) * c₂)) / ((3 : K)))]⟩, ⟨1, 0, [(((-(2 : K))) / (c₁ * c₂ * ((v₁ : K) + (1 : K))))]⟩, ⟨1, 0, [(((2 : K)) / (c₂ * ((v₁ : K) + (1 : K))))]⟩⟩,
       ⟨⟨1, 2, [((((3 : K) * (v₁ : K) * c₁ * c₁ + (3 : K) * c₁ * c₁)) / ((2 : K) * c₂))]⟩, ⟨1, 0, [(((-(v₁ : K) * c₁ * c₂ - c₁ * c₂)) / (((c₂ * (v₁ : K)) + c₂ + s)))]⟩, ⟨1, 2, [((((3 : K) * c₁ * c₁ * s)) / ((2 : K) * c₂ * c₂ * c₂))]⟩, ⟨1, 0, [(((-c₁ * s)) / (c₂ * ((c₂ * (v₁ : K)) + c₂ + s)))]⟩⟩,
       ⟨⟨1, 1, [(((-(3 : K) * (v₁ : K) * c₁ - (3 : K) * c₁)) / ((2 : K)))]⟩, ⟨1, 1, [((((3 : K) * (v₁ : K) * c₁ * c₁ + (3 : K) * c₁ * c₁)) / ((2 : K)))]⟩, ⟨1, 0, [((((v₁ : K) * c₂ + c₂ + s)) / (c₂))]⟩, ⟨1, 0, [(((-(v₁ : K) * c₁ * c₂ - c₁ * c₂ - c₁ * s)) / (c₂))]⟩⟩⟩ := by
  dsimp (config := { zeta := true, beta := true, iota := true, proj := true }) only [B1StepStgCond]
  try generalize h__d1 : ((v₁ : K) + (1 : K)) = d__1 at *
  try generalize h__d2 : ((c₂ * (v₁ : K)) + c₂ + s) = d__2 at *
  refine ⟨⟨by omega, by omega, by omega, by omega, by omega, by omega,
      by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
      by omega, by omega, by omega, by omega⟩,
     ⟨by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero ((by norm_num : (-3 : K) ≠ 0)) hc1) (mul_ne_zero (hc2) hc2))⟩, by b1_jp,
      (by b1_om), by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-1 : K) ≠ 0)) hc1) hs) (mul_ne_zero (hc2) hc2))⟩, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (4 : K) ≠ 0)) hv_nz1) hc1) hc1⟩, by b1_jp,
      (by b1_om), by b1_jp⟩,
     ⟨⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-6 : K) ≠ 0)) hs) hv_nz1) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-6 : K) ≠ 0)) hs) hv_nz1) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-6 : K) ≠ 0)) hs) hv_nz1) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-6 : K) ≠ 0)) hv_nz1) hc1) hc1) (hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-6 : K) ≠ 0)) hv_nz1) hc1) hc1) (hc2)), by b1_om, by b1_om, by b1_eq⟩,
      by b1_jp,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (hs) hc1) hc1) (mul_ne_zero (hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩⟩,
     ⟨by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev⟩,
     ⟨by b1_jp, (by b1_om), by b1_jp, by b1_jp,
      by b1_jp, (by b1_om), by b1_jp,
      by b1_jp, by b1_jp, ⟨by b1_om, by b1_om, by b1_om, by b1_zto, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (3 : K) ≠ 0)) hs) hv_nz1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero ((by norm_num : (2 : K) ≠ 0)) hc2) hc2))⟩, by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_zto, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-9 : K) ≠ 0)) hs) hc1) hc1) hc1) hc1) hc1) hs_nz1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (2 : K) ≠ 0)) hc2) hc2) hc2) hc2) hc2))⟩, by b1_jp,
      (by b1_om), by b1_jp⟩,
     ⟨⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (9 : K) ≠ 0)) hs) hs) hc1) hc1) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (2 : K) ≠ 0)) hc2) hc2) hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (9 : K) ≠ 0)) hs) hs) hc1) hc1) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (2 : K) ≠ 0)) hc2) hc2) hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (9 : K) ≠ 0)) hs) hs) hc1) hc1) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (2 : K) ≠ 0)) hc2) hc2) hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (3 : K) ≠ 0)) hv_nz1) hc1) hc1) (mul_ne_zero ((by norm_num : (2 : K) ≠ 0)) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-3 : K) ≠ 0)) hc1) hv_nz1) ((by norm_num : (2 : K) ≠ 0))), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-1 : K) ≠ 0)) hc2) hs_nz1) (mul_ne_zero (hc1) hs)), by b1_om, by b1_om, by b1_eq⟩,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp⟩⟩

set_option linter.unusedVariables false in
set_option maxHeartbeats 2400000 in
private theorem c2b_mid1_L3_cond {K : Type u} [Field K] [CharZero K]
    (v₁ v₂ v₃ : ℤ) {c₁ c₂ s : K}
    (hc1 : c₁ ≠ 0) (hc2 : c₂ ≠ 0) (hs : s ≠ 0)
    (hv1 : 0 ≤ v₁)
    (hv2 : v₂ = v₁)
    (hlo : v₁ + 1 < v₃)
    (hhi : v₃ < 2 * v₁ + 2)
    (hv_nz1 : ((v₁ : K) + (1 : K)) ≠ 0)
    (hs_nz1 : ((c₂ * (v₁ : K)) + c₂ + s) ≠ 0) :
    B1StepStgCond ⟨.XE (.TL), .XR, .XE (.TL), .XL, .XL, .XE (.TR), .XL, .XE (.TE 0), .XE (.TL), .XE (.TE 0), .XR, .XL, .XE (.TR), .XL, .XE (.TE 0), .XE (.TL)⟩ (v₁) (v₁) (v₃) c₁ c₂
      ⟨(-2 * v₁ + 2 * v₂ - v₃), (-v₁ + 2 * v₂ - v₃ + 1), (-2 * v₁ + v₂), (-v₁ + v₂)⟩ ⟨(-v₃), (2 * v₂ - 2 * v₃ + 2), (-v₁ - v₂ + v₃ - 1), (-v₁ + v₂)⟩ ⟨(-v₃), (v₁ - v₃ + 1), 1, (v₁ + 1)⟩
      ⟨⟨1, 1, [(-(v₁ : K) * c₁ - c₁)]⟩, ⟨1, 1, [((((2 : K) * (v₁ : K) * c₁ * c₁ + (2 : K) * c₁ * c₁)) / ((3 : K)))]⟩, ⟨1, 0, [(((1 : K)) / ((2 : K) * c₂))]⟩, ⟨1, 0, [(((-c₁)) / ((3 : K) * c₂))]⟩⟩
      ⟨⟨1, 0, [(-(1 : K))]⟩, ⟨1, 0, [(((-(3 : K) * (v₁ : K) * c₁ * c₁ - (3 : K) * c₁ * c₁)) / ((8 : K)))]⟩, ⟨1, 0, [(((-(1 : K))) / (c₁ * c₂ * ((v₁ : K) + (1 : K))))]⟩, ⟨1, 0, [(((-(3 : K) * c₁)) / ((8 : K) * c₂))]⟩⟩
      ⟨⟨1, 1, [(((-(3 : K) * (v₁ : K) * c₁ - (3 : K) * c₁)) / ((2 : K)))]⟩, ⟨1, 1, [((((3 : K) * (v₁ : K) * c₁ * c₁ + (3 : K) * c₁ * c₁)) / ((2 : K)))]⟩, ⟨1, 0, [((((v₁ : K) * c₂ + c₂ + s)) / (c₂))]⟩, ⟨1, 0, [(((-(v₁ : K) * c₁ * c₂ - c₁ * c₂ - c₁ * s)) / (c₂))]⟩⟩
      ⟨(-v₃), (-v₁ + 2 * v₂ - v₃ + 1), (-v₂), (-v₁ + v₂)⟩ ⟨(-2 * v₁ + 2 * v₂ - v₃), (-v₁ + 2 * v₂ - v₃ + 1), (-2 * v₁ + v₂), (-v₁ + v₂)⟩ ⟨(-v₃), (v₁ - v₃ + 1), 1, (v₁ + 1)⟩
      ⟨⟨1, 1, [((((v₁ : K) * c₁ * c₁ + c₁ * c₁)) / ((3 : K) * c₂))]⟩,
       ⟨1, 0, [((((3 : K) * c₁)) / ((8 : K) * c₂))]⟩,
       ⟨1, 1, [((((3 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₂ + (6 : K) * (v₁ : K) * c₁ * c₁ * c₂ + (3 : K) * (v₁ : K) * c₁ * c₁ * s + (3 : K) * c₁ * c₁ * c₂ + (3 : K) * c₁ * c₁ * s)) / ((2 : K) * c₂))]⟩,
       ⟨1, 1, [((v₁ : K) * c₁ + c₁)]⟩,
       ⟨1, 1, [(((-(3 : K) * (v₁ : K) * c₁ - (3 : K) * c₁)) / ((4 : K) * c₂))]⟩,
       ⟨1, 1, [(((-(v₁ : K) * c₁ * c₂ - c₁ * c₂ - c₁ * s)) / (c₂ * c₂))]⟩,
       ⟨1, 0, [(((-(v₁ : K) * c₁ * c₂ - c₁ * c₂ - c₁ * s)) / ((3 : K) * c₂ * c₂))]⟩,
       ⟨1, 0, [((((3 : K) * (v₁ : K) * c₁ * c₁ * c₂ + (3 : K) * c₁ * c₁ * c₂ + (3 : K) * c₁ * c₁ * s)) / ((8 : K) * c₂ * c₂))]⟩,
       ⟨1, 2, [((((v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ + (2 : K) * (v₁ : K) * c₁ * c₁ * c₁ + c₁ * c₁ * c₁)) / ((2 : K) * c₂))]⟩,
       ⟨1, 1, [((((3 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₂ + (6 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₂ + (3 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * s + (3 : K) * c₁ * c₁ * c₁ * c₁ * c₂ + (3 : K) * c₁ * c₁ * c₁ * c₁ * s)) / ((16 : K) * c₂ * c₂ * c₂))]⟩,
       ⟨1, 1, [(((-(v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₂ - (2 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₂ - (v₁ : K) * c₁ * c₁ * c₁ * c₁ * s - c₁ * c₁ * c₁ * c₁ * c₂ - c₁ * c₁ * c₁ * c₁ * s)) / ((4 : K) * c₂ * c₂))]⟩,
       ⟨1, 2, [(((-(9 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ - (18 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ - (9 : K) * c₁ * c₁ * c₁ * c₁)) / ((16 : K) * c₂))]⟩,
       ⟨1, 1, [((((3 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ + (6 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ + (3 : K) * c₁ * c₁ * c₁ * c₁)) / ((16 : K) * c₂))]⟩,
       ⟨1, 2, [((((3 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ + (9 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ + (3 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s + (9 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ + (6 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s + (3 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ + (3 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s)) / ((16 : K) * c₂ * c₂ * c₂))]⟩,
       ⟨1, 1, [(((-(2 : K) * (v₁ : K) * c₁ * c₁ - (2 : K) * c₁ * c₁)) / ((3 : K)))]⟩,
       ⟨1, 1, [((((v₁ : K) * c₁ * c₁ + c₁ * c₁)) / ((2 : K) * c₂))]⟩,
       ⟨1, -1, [(((-c₂ * c₂)) / (c₁ * ((c₂ * (v₁ : K)) + c₂ + s)))]⟩,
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
       ⟨1, 1, [(((-(3 : K) * (v₁ : K) * c₁ * c₁ - (3 : K) * c₁ * c₁)) / ((4 : K) * c₂))]⟩,
       ⟨1, 1, [((((v₁ : K) * c₁ + c₁)) / ((4 : K)))]⟩,
       ⟨1, 2, [(((-(v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ - (2 : K) * (v₁ : K) * c₁ * c₁ * c₁ - c₁ * c₁ * c₁)) / ((8 : K) * c₂))]⟩,
       ⟨1, 1, [(((-(v₁ : K) * c₁ * c₁ * c₂ - c₁ * c₁ * c₂ - c₁ * c₁ * s)) / (c₂ * c₂))]⟩,
       ⟨1, 0, [(1 : K)]⟩,
       ⟨1, 0, [((((3 : K) * (v₁ : K) * c₁ * c₁ * c₂ + (3 : K) * c₁ * c₁ * c₂ + (3 : K) * c₁ * c₁ * s)) / ((8 : K) * c₂ * c₂))]⟩,
       ⟨1, 0, [(((-(v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₂ * c₂ - (2 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₂ * c₂ - (2 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₂ * s - c₁ * c₁ * c₁ * c₂ * c₂ - (2 : K) * c₁ * c₁ * c₁ * c₂ * s - c₁ * c₁ * c₁ * s * s)) / ((8 : K) * c₂ * c₂ * c₂))]⟩,
       ⟨1, 0, [((((v₁ : K) * c₁ * c₁ * c₂ + c₁ * c₁ * c₂ + c₁ * c₁ * s)) / ((24 : K) * c₂ * c₂))]⟩,
       ⟨1, 1, [(((-(v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₂ * c₂ - (2 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₂ * c₂ - (2 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₂ * s - c₁ * c₁ * c₁ * c₁ * c₂ * c₂ - (2 : K) * c₁ * c₁ * c₁ * c₁ * c₂ * s - c₁ * c₁ * c₁ * c₁ * s * s)) / ((24 : K) * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 2, [(((-(3 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ * c₂ - (9 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ * c₂ - (6 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ * s - (9 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ * c₂ - (12 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ * s - (3 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (3 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ * c₂ - (6 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ * s - (3 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s)) / ((16 : K) * c₂ * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 2, [(((-(v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ * c₂ - (3 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ * c₂ - (2 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ * s - (3 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ * c₂ - (4 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ * s - (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ * c₂ - (2 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ * s - c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s)) / ((32 : K) * c₂ * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 2, [(((-(v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ * c₂ - (3 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ * c₂ - (2 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ * s - (3 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ * c₂ - (4 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ * s - (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ * c₂ - (2 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ * s - c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s)) / ((48 : K) * c₂ * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 1, [((((5 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₂ + (10 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₂ + (5 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * s + (5 : K) * c₁ * c₁ * c₁ * c₁ * c₂ + (5 : K) * c₁ * c₁ * c₁ * c₁ * s)) / ((32 : K) * c₂ * c₂ * c₂))]⟩,
       ⟨1, 1, [((((5 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₂ + (10 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₂ + (5 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * s + (5 : K) * c₁ * c₁ * c₁ * c₁ * c₂ + (5 : K) * c₁ * c₁ * c₁ * c₁ * s)) / ((32 : K) * c₂ * c₂ * c₂))]⟩,
       ⟨1, 0, [(((-(1 : K))) / ((6 : K)))]⟩,
       ⟨1, 0, [(((-(1 : K))) / ((9 : K)))]⟩,
       ⟨1, -1, [((((5 : K) * c₂ * c₂)) / ((6 : K) * c₁ * c₁ * ((c₂ * (v₁ : K)) + c₂ + s)))]⟩,
       ⟨1, 0, [(-(6 : K))]⟩,
       ⟨1, 0, [(-(9 : K))]⟩,
       ⟨1, 1, [((((6 : K) * (v₁ : K) * c₁ * c₁ * c₂ + (6 : K) * c₁ * c₁ * c₂ + (6 : K) * c₁ * c₁ * s)) / ((5 : K) * c₂ * c₂))]⟩,
       ⟨⟨1, 1, [(-(6 : K) * (v₁ : K) * c₁ - (6 : K) * c₁)]⟩, ⟨1, 1, [((6 : K) * (v₁ : K) * c₁ * c₁ + (6 : K) * c₁ * c₁)]⟩, ⟨1, 1, [((((9 : K) * (v₁ : K) * c₁ + (9 : K) * c₁)) / ((2 : K) * c₂))]⟩, ⟨1, 1, [(((-(9 : K) * (v₁ : K) * c₁ * c₁ - (9 : K) * c₁ * c₁)) / ((2 : K) * c₂))]⟩⟩,
       ⟨⟨1, 0, [(((-(1 : K))) / ((6 : K)))]⟩, ⟨1, 0, [((c₁) / ((5 : K)))]⟩, ⟨1, 1, [(((-(v₁ : K) * c₁ * c₂ - c₁ * c₂ - c₁ * s)) / (c₂ * c₂))]⟩, ⟨1, 1, [((((6 : K) * (v₁ : K) * c₁ * c₁ * c₂ + (6 : K) * c₁ * c₁ * c₂ + (6 : K) * c₁ * c₁ * s)) / ((5 : K) * c₂ * c₂))]⟩⟩,
       ⟨⟨1, 0, [(((-(1 : K))) / ((9 : K)))]⟩, ⟨1, 0, [((c₁) / ((8 : K)))]⟩, ⟨1, -1, [(((-(5 : K))) / ((18 : K) * c₁))]⟩, ⟨1, -1, [(((5 : K)) / ((16 : K)))]⟩⟩⟩ := by
  dsimp (config := { zeta := true, beta := true, iota := true, proj := true }) only [B1StepStgCond]
  try generalize h__d1 : ((v₁ : K) + (1 : K)) = d__1 at *
  try generalize h__d2 : ((c₂ * (v₁ : K)) + c₂ + s) = d__2 at *
  refine ⟨⟨by omega, by omega, by omega, by omega, by omega, by omega,
      by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
      by omega, by omega, by omega, by omega⟩,
     ⟨by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-3 : K) ≠ 0)) hc1) hv_nz1) (mul_ne_zero ((by norm_num : (4 : K) ≠ 0)) hc2))⟩, by b1_jp,
      (by b1_om), by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-1 : K) ≠ 0)) hc1) hs_nz1) (mul_ne_zero (mul_ne_zero ((by norm_num : (3 : K) ≠ 0)) hc2) hc2))⟩, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (3 : K) ≠ 0)) hv_nz1) hv_nz1) hc1) hc1) hc1) hc1) (mul_ne_zero ((by norm_num : (16 : K) ≠ 0)) hc2))⟩, by b1_jp,
      (by b1_om), by b1_jp⟩,
     ⟨⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (3 : K) ≠ 0)) hv_nz1) hv_nz1) hc1) hc1) hc1) hc1) hc1) hs_nz1) (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (16 : K) ≠ 0)) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (3 : K) ≠ 0)) hv_nz1) hv_nz1) hc1) hc1) hc1) hc1) hc1) hs_nz1) (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (16 : K) ≠ 0)) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (3 : K) ≠ 0)) hv_nz1) hv_nz1) hc1) hc1) hc1) hc1) hc1) hs_nz1) (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (16 : K) ≠ 0)) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hv_nz1) hv_nz1) hc1) hc1) hc1) (mul_ne_zero ((by norm_num : (2 : K) ≠ 0)) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hv_nz1) hv_nz1) hc1) hc1) hc1) (mul_ne_zero ((by norm_num : (2 : K) ≠ 0)) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      by b1_jp,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (3 : K) ≠ 0)) hc1) hc1) hs_nz1) (mul_ne_zero (mul_ne_zero ((by norm_num : (8 : K) ≠ 0)) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩⟩,
     ⟨by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev⟩,
     ⟨by b1_jp, ⟨by b1_om, by b1_om, by b1_om, by b1_zto, by b1_nz_goal (div_ne_zero (mul_ne_zero (hc1) hv_nz1) ((by norm_num : (4 : K) ≠ 0)))⟩, by b1_jp, by b1_jp,
      by b1_jp, ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (by norm_num : (1 : K) ≠ 0)⟩, by b1_jp,
      by b1_jp, by b1_jp, ⟨by b1_om, by b1_om, by b1_om, by b1_zto, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (hc1) hc1) hs_nz1) (mul_ne_zero (mul_ne_zero ((by norm_num : (24 : K) ≠ 0)) hc2) hc2))⟩, by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-1 : K) ≠ 0)) hv_nz1) hc1) hc1) hc1) hc1) hc1) hc1) hs_nz1) hs_nz1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (32 : K) ≠ 0)) hc2) hc2) hc2) hc2) hc2))⟩, by b1_jp,
      (by b1_om), by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_zto, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (5 : K) ≠ 0)) hv_nz1) hc1) hc1) hc1) hc1) hs_nz1) (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (32 : K) ≠ 0)) hc2) hc2) hc2))⟩, by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (5 : K) ≠ 0)) hv_nz1) hc1) hc1) hc1) hc1) hs_nz1) (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (32 : K) ≠ 0)) hc2) hc2) hc2))⟩, by b1_jp⟩,
     ⟨⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (3 : K) ≠ 0)) hv_nz1) hc1) hc1) hc1) hc1) hc1) hc1) hs_nz1) hs_nz1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (16 : K) ≠ 0)) hc2) hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (3 : K) ≠ 0)) hv_nz1) hc1) hc1) hc1) hc1) hc1) hc1) hs_nz1) hs_nz1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (16 : K) ≠ 0)) hc2) hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (3 : K) ≠ 0)) hv_nz1) hc1) hc1) hc1) hc1) hc1) hc1) hs_nz1) hs_nz1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (16 : K) ≠ 0)) hc2) hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero ((by norm_num : (-1 : K) ≠ 0)) ((by norm_num : (6 : K) ≠ 0))), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero ((by norm_num : (-1 : K) ≠ 0)) ((by norm_num : (9 : K) ≠ 0))), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (5 : K) ≠ 0)) hc2) hc2) (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (6 : K) ≠ 0)) hc1) hc1) hs_nz1)), by b1_om, by b1_om, by b1_eq⟩,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp⟩⟩

set_option linter.unusedVariables false in
set_option maxHeartbeats 2400000 in
private theorem c2b_mid1_R0_cond {K : Type u} [Field K] [CharZero K]
    (v₁ v₂ v₃ : ℤ) {c₁ c₂ s : K}
    (hc1 : c₁ ≠ 0) (hc2 : c₂ ≠ 0) (hs : s ≠ 0)
    (hv1 : 0 ≤ v₁)
    (hv2 : v₂ = v₁)
    (hlo : v₁ + 1 < v₃)
    (hhi : v₃ < 2 * v₁ + 2)
    (hv_nz1 : ((v₁ : K) + (1 : K)) ≠ 0)
    (hs_nz1 : ((c₂ * (v₁ : K)) + c₂ + s) ≠ 0) :
    B1StepStgCond ⟨.XE (.TL), .XR, .XE (.TL), .XL, .XL, .XE (.TR), .XL, .XR, .XE (.TL), .XE (.TE 1), .XR, .XL, .XR, .XL, .XE (.TL), .XL⟩ (v₁) (v₁) (v₃) c₁ c₂
      ⟨(-v₁ - 1), 0, (-v₁), 0⟩ ⟨(-v₁ - 1), 0, (-v₁), 0⟩ ⟨0, (v₁ + 1), 1, (v₁ + 1)⟩
      ⟨⟨4, 1, [(2 : K)]⟩, ⟨3, 1, [(-c₁)]⟩, ⟨4, 0, [(((1 : K)) / (c₂))]⟩, ⟨3, 0, [(((-c₁)) / ((2 : K) * c₂))]⟩⟩
      ⟨⟨4, 1, [(3 : K)]⟩, ⟨2, 1, [(((-(3 : K) * c₁)) / ((2 : K)))]⟩, ⟨4, 0, [(((1 : K)) / (c₂))]⟩, ⟨2, 0, [(((-c₁)) / ((2 : K) * c₂))]⟩⟩
      ⟨⟨4, 1, [(3 : K)]⟩, ⟨2, 1, [(-(3 : K) * c₁)]⟩, ⟨4, 0, [((s) / (c₂))]⟩, ⟨2, 0, [(((-c₁ * s)) / (c₂))]⟩⟩
      ⟨(-2 * v₁ + v₃ - 2), (-v₁ + v₃ - 1), (-v₁ + v₃), v₃⟩ ⟨(-v₃), (v₁ - v₃ + 1), (-v₁), 0⟩ ⟨(-v₃), (v₁ - v₃ + 1), 1, (v₁ + 1)⟩
      ⟨⟨2, 1, [(((-c₁)) / (c₂))]⟩,
       ⟨2, 1, [(((-(3 : K) * c₁)) / ((2 : K) * c₂))]⟩,
       ⟨1, 1, [(((-(3 : K) * c₁ * s)) / (c₂))]⟩,
       ⟨1, 2, [(6 : K)]⟩,
       ⟨1, 1, [(((3 : K)) / (c₂))]⟩,
       ⟨1, 1, [(((-(2 : K) * c₁ * s)) / (c₂ * c₂))]⟩,
       ⟨2, 0, [(((-c₁ * s)) / ((2 : K) * c₂ * c₂)), (((c₁ * c₁ * s)) / (c₂ * c₂))]⟩,
       ⟨2, 0, [(((c₁ * c₁ * s)) / ((2 : K) * c₂ * c₂))]⟩,
       ⟨2, 3, [(((-(9 : K) * c₁)) / (c₂))]⟩,
       ⟨1, 1, [(((-(3 : K) * c₁ * c₁ * c₁ * s)) / ((4 : K) * c₂ * c₂ * c₂))]⟩,
       ⟨1, 2, [(((-(3 : K) * c₁ * c₁ * c₁ * s)) / ((2 : K) * c₂ * c₂))]⟩,
       ⟨2, 3, [((((9 : K) * c₁ * c₁)) / (c₂))]⟩,
       ⟨1, 2, [(((-(9 : K) * c₁ * c₁)) / ((4 : K) * c₂))]⟩,
       ⟨1, 3, [(((-(9 : K) * c₁ * c₁ * c₁ * s)) / ((2 : K) * c₂ * c₂ * c₂))]⟩,
       ⟨1, 2, [(-(3 : K) * c₁)]⟩,
       ⟨1, 1, [(((-(3 : K) * c₁)) / ((2 : K) * c₂))]⟩,
       ⟨1, -1, [(((-c₂ * c₂)) / ((2 : K) * c₁ * s))]⟩,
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
       ⟨1, 2, [(6 : K)]⟩,
       ⟨1, 3, [((((9 : K) * c₁)) / (c₂))]⟩,
       ⟨1, 1, [(((-(2 : K) * c₁ * c₁ * s)) / (c₂ * c₂))]⟩,
       ⟨1, 0, [(1 : K)]⟩,
       ⟨1, 0, [(((c₁ * c₁ * s)) / ((2 : K) * c₂ * c₂))]⟩,
       ⟨1, 0, [(((-c₁ * c₁ * c₁ * s * s)) / ((4 : K) * c₂ * c₂ * c₂))]⟩,
       ⟨1, 1, [((((v₁ : K) * c₁ * c₁ * c₁ * s + c₁ * c₁ * c₁ * s)) / (c₂ * c₂))]⟩,
       ⟨1, 2, [(((-(2 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (2 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s)) / (c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 2, [((((3 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s)) / ((2 : K) * c₂ * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 3, [((((6 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s + (6 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s)) / (c₂ * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 3, [((((3 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s + (3 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s)) / (c₂ * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 1, [(((-(3 : K) * c₁ * c₁ * c₁ * s)) / ((4 : K) * c₂ * c₂ * c₂))]⟩,
       ⟨1, 1, [(((-(3 : K) * c₁ * c₁ * c₁ * s)) / ((4 : K) * c₂ * c₂ * c₂))]⟩,
       ⟨1, 1, [(-(4 : K) * (v₁ : K) * c₁ - (4 : K) * c₁)]⟩,
       ⟨1, 1, [(-(2 : K) * (v₁ : K) * c₁ - (2 : K) * c₁)]⟩,
       ⟨1, -1, [(((c₂ * c₂)) / ((2 : K) * s * c₁ * c₁))]⟩,
       ⟨1, -1, [(((-(1 : K))) / ((4 : K) * c₁ * ((v₁ : K) + (1 : K))))]⟩,
       ⟨1, -1, [(((-(1 : K))) / ((2 : K) * c₁ * ((v₁ : K) + (1 : K))))]⟩,
       ⟨1, 1, [((((2 : K) * c₁ * c₁ * s)) / (c₂ * c₂))]⟩,
       ⟨⟨1, 1, [(((-(3 : K))) / ((2 : K) * c₁ * ((v₁ : K) + (1 : K))))]⟩, ⟨1, 1, [(((3 : K)) / ((2 : K) * ((v₁ : K) + (1 : K))))]⟩, ⟨1, 0, [(((-(3 : K))) / ((4 : K) * c₁ * c₂ * ((v₁ : K) + (1 : K))))]⟩, ⟨1, 0, [(((3 : K)) / ((4 : K) * c₂ * ((v₁ : K) + (1 : K))))]⟩⟩,
       ⟨⟨1, 1, [(-(4 : K) * (v₁ : K) * c₁ - (4 : K) * c₁)]⟩, ⟨1, 1, [((4 : K) * (v₁ : K) * c₁ * c₁ + (4 : K) * c₁ * c₁)]⟩, ⟨1, 1, [(((-(2 : K) * c₁ * s)) / (c₂ * c₂))]⟩, ⟨1, 1, [((((2 : K) * c₁ * c₁ * s)) / (c₂ * c₂))]⟩⟩,
       ⟨⟨1, 1, [(-(2 : K) * (v₁ : K) * c₁ - (2 : K) * c₁)]⟩, ⟨1, 1, [((2 : K) * (v₁ : K) * c₁ * c₁ + (2 : K) * c₁ * c₁)]⟩, ⟨1, -1, [(((-(1 : K))) / ((4 : K) * c₁))]⟩, ⟨1, -1, [(((1 : K)) / ((4 : K)))]⟩⟩⟩ := by
  dsimp (config := { zeta := true, beta := true, iota := true, proj := true }) only [B1StepStgCond]
  try generalize h__d1 : ((v₁ : K) + (1 : K)) = d__1 at *
  try generalize h__d2 : ((c₂ * (v₁ : K)) + c₂ + s) = d__2 at *
  refine ⟨⟨by omega, by omega, by omega, by omega, by omega, by omega,
      by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
      by omega, by omega, by omega, by omega⟩,
     ⟨by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero ((by norm_num : (3 : K) ≠ 0)) (hc2))⟩, by b1_jp,
      (by b1_om), by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-1 : K) ≠ 0)) hc1) hs) (mul_ne_zero (mul_ne_zero ((by norm_num : (2 : K) ≠ 0)) hc2) hc2))⟩, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-9 : K) ≠ 0)) hc1) hc1) (mul_ne_zero ((by norm_num : (4 : K) ≠ 0)) hc2))⟩, by b1_jp,
      (by b1_om), by b1_jp⟩,
     ⟨⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-9 : K) ≠ 0)) hs) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (2 : K) ≠ 0)) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-9 : K) ≠ 0)) hs) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (2 : K) ≠ 0)) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-9 : K) ≠ 0)) hs) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (2 : K) ≠ 0)) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero ((by norm_num : (-9 : K) ≠ 0)) hc1) (hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero ((by norm_num : (-9 : K) ≠ 0)) hc1) (hc2)), by b1_om, by b1_om, by b1_eq⟩,
      by b1_jp,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (hs) hc1) hc1) (mul_ne_zero (mul_ne_zero ((by norm_num : (2 : K) ≠ 0)) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩⟩,
     ⟨by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev⟩,
     ⟨by b1_jp, (by b1_om), by b1_jp, by b1_jp,
      by b1_jp, ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (by norm_num : (1 : K) ≠ 0)⟩, by b1_jp,
      by b1_jp, by b1_jp, ⟨by b1_om, by b1_om, by b1_om, by b1_zto, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hs) hv_nz1) hc1) hc1) hc1) (mul_ne_zero (hc2) hc2))⟩, by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-3 : K) ≠ 0)) hs) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (4 : K) ≠ 0)) hc2) hc2) hc2))⟩, by b1_jp,
      (by b1_om), by b1_jp⟩,
     ⟨⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-3 : K) ≠ 0)) hs) hs) hc1) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (2 : K) ≠ 0)) hc2) hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-3 : K) ≠ 0)) hs) hs) hc1) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (2 : K) ≠ 0)) hc2) hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-3 : K) ≠ 0)) hs) hs) hc1) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (2 : K) ≠ 0)) hc2) hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal mul_ne_zero (mul_ne_zero ((by norm_num : (-4 : K) ≠ 0)) hc1) hv_nz1, by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal mul_ne_zero (mul_ne_zero ((by norm_num : (-2 : K) ≠ 0)) hc1) hv_nz1, by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (hc2) hc2) (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (2 : K) ≠ 0)) hs) hc1) hc1)), by b1_om, by b1_om, by b1_eq⟩,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp⟩⟩

set_option linter.unusedVariables false in
set_option maxHeartbeats 2400000 in
private theorem c2b_mid1_R1_cond {K : Type u} [Field K] [CharZero K]
    (v₁ v₂ v₃ : ℤ) {c₁ c₂ s : K}
    (hc1 : c₁ ≠ 0) (hc2 : c₂ ≠ 0) (hs : s ≠ 0)
    (hv1 : 0 ≤ v₁)
    (hv2 : v₂ = v₁)
    (hlo : v₁ + 1 < v₃)
    (hhi : v₃ < 2 * v₁ + 2)
    (hv_nz1 : ((v₁ : K) + (1 : K)) ≠ 0)
    (hs_nz1 : ((c₂ * (v₁ : K)) + c₂ + s) ≠ 0) :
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
  try generalize h__d2 : ((c₂ * (v₁ : K)) + c₂ + s) = d__2 at *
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
set_option maxHeartbeats 2400000 in
private theorem c2b_mid1_R2_cond {K : Type u} [Field K] [CharZero K]
    (v₁ v₂ v₃ : ℤ) {c₁ c₂ s : K}
    (hc1 : c₁ ≠ 0) (hc2 : c₂ ≠ 0) (hs : s ≠ 0)
    (hv1 : 0 ≤ v₁)
    (hv2 : v₂ = v₁)
    (hlo : v₁ + 1 < v₃)
    (hhi : v₃ < 2 * v₁ + 2)
    (hv_nz1 : ((v₁ : K) + (1 : K)) ≠ 0)
    (hs_nz1 : ((c₂ * (v₁ : K)) + c₂ + s) ≠ 0) :
    B1StepStgCond ⟨.XE (.TL), .XR, .XE (.TL), .XL, .XL, .XE (.TR), .XL, .XL, .XR, .XE (.TE 0), .XE (.TR), .XL, .XE (.TR), .XL, .XL, .XL⟩ (v₁) (v₁) (v₃) c₁ c₂
      ⟨(-v₁ - 1), 0, (-v₁), 0⟩ ⟨(-v₁ + v₂ - v₃), (v₂ - v₃ + 1), (-v₁), 0⟩ ⟨(-v₃), (v₁ - v₃ + 1), (-v₁), 0⟩
      ⟨⟨4, 1, [(1 : K)]⟩, ⟨2, 1, [(((-c₁)) / ((2 : K)))]⟩, ⟨4, 0, [(((1 : K)) / (c₂))]⟩, ⟨3, 0, [(((-c₁)) / ((2 : K) * c₂))]⟩⟩
      ⟨⟨1, 0, [(((-(1 : K))) / ((3 : K)))]⟩, ⟨1, 0, [((((4 : K) * c₁)) / ((17 : K)))]⟩, ⟨1, 0, [(((3 : K)) / ((4 : K) * c₂))]⟩, ⟨1, 0, [(((-(9 : K) * c₁)) / ((17 : K) * c₂))]⟩⟩
      ⟨⟨1, 1, [(-(4 : K) * (v₁ : K) * c₁ - (4 : K) * c₁)]⟩, ⟨1, 1, [((4 : K) * (v₁ : K) * c₁ * c₁ + (4 : K) * c₁ * c₁)]⟩, ⟨1, 1, [(((-(2 : K) * c₁ * s)) / (c₂ * c₂))]⟩, ⟨1, 1, [((((2 : K) * c₁ * c₁ * s)) / (c₂ * c₂))]⟩⟩
      ⟨(-v₁ - 1), (v₁ - v₂), (-v₂), (2 * v₁ - 2 * v₂)⟩ ⟨(-v₁ + v₂ - v₃), (2 * v₁ - v₃ + 2), (-2 * v₁ - 1), (v₁ - v₂)⟩ ⟨(-2 * v₁ + 2 * v₂ - v₃), (-v₁ + 2 * v₂ - v₃ + 1), (-2 * v₁ + v₂), (-v₁ + v₂)⟩
      ⟨⟨1, 1, [(((-c₁)) / ((2 : K) * c₂))]⟩,
       ⟨1, 0, [((((3 : K) * c₁)) / ((17 : K) * c₂))]⟩,
       ⟨1, 2, [(((-(8 : K) * (v₁ : K) * c₁ * c₁ * c₁ * s - (8 : K) * c₁ * c₁ * c₁ * s)) / (c₂ * c₂))]⟩,
       ⟨1, 1, [(((-(1 : K))) / ((3 : K)))]⟩,
       ⟨1, 1, [(((-(4 : K) * (v₁ : K) * c₁ - (4 : K) * c₁)) / (c₂))]⟩,
       ⟨1, 2, [((((3 : K) * c₁ * c₁ * s)) / ((2 : K) * c₂ * c₂ * c₂))]⟩,
       ⟨1, 1, [(((c₁ * c₁ * s)) / (c₂ * c₂ * c₂))]⟩,
       ⟨1, 1, [(((-(18 : K) * c₁ * c₁ * c₁ * s)) / ((17 : K) * c₂ * c₂ * c₂))]⟩,
       ⟨1, 2, [(((-(2 : K) * (v₁ : K) * c₁ * c₁ - (2 : K) * c₁ * c₁)) / ((3 : K) * c₂))]⟩,
       ⟨1, 2, [(((-(36 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s - (36 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s)) / ((17 : K) * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 2, [(((-(3 : K) * c₁ * c₁ * c₁ * c₁ * s)) / ((17 : K) * c₂ * c₂ * c₂))]⟩,
       ⟨1, 2, [((((12 : K) * (v₁ : K) * c₁ * c₁ * c₁ + (12 : K) * c₁ * c₁ * c₁)) / ((17 : K) * c₂))]⟩,
       ⟨1, 1, [(((-(8 : K) * (v₁ : K) * c₁ * c₁ * c₁ - (8 : K) * c₁ * c₁ * c₁)) / ((17 : K) * c₂))]⟩,
       ⟨1, 3, [((((12 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s + (12 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s)) / ((17 : K) * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 1, [((c₁) / ((6 : K)))]⟩,
       ⟨1, 1, [((((2 : K) * (v₁ : K) * c₁ * c₁ + (2 : K) * c₁ * c₁)) / (c₂))]⟩,
       ⟨1, -2, [((((2 : K) * c₂ * c₂ * c₂)) / ((3 : K) * s * c₁ * c₁))]⟩,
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
       ⟨1, 2, [((((3 : K) * c₁ * c₁ * c₁ * s)) / ((2 : K) * c₂ * c₂ * c₂))]⟩,
       ⟨1, 2, [((((3 : K) * c₁ * c₁ * s)) / ((2 : K) * c₂ * c₂))]⟩,
       ⟨1, 1, [(((-(18 : K) * c₁ * c₁ * c₁ * s)) / ((17 : K) * c₂ * c₂ * c₂))]⟩,
       ⟨1, 2, [(((-(18 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s)) / ((17 : K) * c₂ * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 1, [(((-c₁ * c₁ * c₁ * s)) / ((17 : K) * c₂ * c₂ * c₂))]⟩,
       ⟨1, 3, [(((-(3 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s)) / ((34 : K) * c₂ * c₂ * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 4, [(((-(54 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (54 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s)) / ((17 : K) * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 4, [(((-(6 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (6 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s)) / ((17 : K) * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 4, [(((-(3 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (3 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s)) / ((17 : K) * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 4, [(((-(54 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (54 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s)) / ((17 : K) * c₂ * c₂ * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 4, [(((-(54 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (54 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s)) / ((17 : K) * c₂ * c₂ * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 0, [(((-(1 : K))) / ((9 : K)))]⟩,
       ⟨1, 0, [(((-(1 : K))) / ((18 : K)))]⟩,
       ⟨1, 0, [(((-c₂)) / (c₁))]⟩,
       ⟨1, 0, [(-(9 : K))]⟩,
       ⟨1, 0, [(-(18 : K))]⟩,
       ⟨1, 0, [(((-c₁)) / (c₂))]⟩,
       ⟨⟨1, 1, [(3 : K)]⟩, ⟨1, 1, [(-(3 : K) * c₁)]⟩, ⟨1, 1, [((((36 : K) * (v₁ : K) * c₁ + (36 : K) * c₁)) / (c₂))]⟩, ⟨1, 1, [(((-(36 : K) * (v₁ : K) * c₁ * c₁ - (36 : K) * c₁ * c₁)) / (c₂))]⟩⟩,
       ⟨⟨1, 0, [(((-(1 : K))) / ((9 : K)))]⟩, ⟨1, -2, [((((2 : K) * c₂ * c₂)) / ((27 : K) * c₁ * s))]⟩, ⟨1, 2, [((((3 : K) * c₁ * c₁ * s)) / ((2 : K) * c₂ * c₂ * c₂))]⟩, ⟨1, 0, [(((-c₁)) / (c₂))]⟩⟩,
       ⟨⟨1, 0, [(((-(1 : K))) / ((18 : K)))]⟩, ⟨1, 0, [((c₁) / ((17 : K)))]⟩, ⟨1, 1, [(((-c₁ * s)) / (c₂ * c₂))]⟩, ⟨1, 1, [((((18 : K) * c₁ * c₁ * s)) / ((17 : K) * c₂ * c₂))]⟩⟩⟩ := by
  dsimp (config := { zeta := true, beta := true, iota := true, proj := true }) only [B1StepStgCond]
  try generalize h__d1 : ((v₁ : K) + (1 : K)) = d__1 at *
  try generalize h__d2 : ((c₂ * (v₁ : K)) + c₂ + s) = d__2 at *
  refine ⟨⟨by omega, by omega, by omega, by omega, by omega, by omega,
      by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
      by omega, by omega, by omega, by omega⟩,
     ⟨by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-4 : K) ≠ 0)) hc1) hv_nz1) (hc2))⟩, by b1_jp,
      (by b1_om), by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (hs) hc1) hc1) (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2))⟩, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-8 : K) ≠ 0)) hv_nz1) hc1) hc1) hc1) (mul_ne_zero ((by norm_num : (17 : K) ≠ 0)) hc2))⟩, by b1_jp,
      (by b1_om), by b1_jp⟩,
     ⟨⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (12 : K) ≠ 0)) hs) hv_nz1) hc1) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (17 : K) ≠ 0)) hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (12 : K) ≠ 0)) hs) hv_nz1) hc1) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (17 : K) ≠ 0)) hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (12 : K) ≠ 0)) hs) hv_nz1) hc1) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (17 : K) ≠ 0)) hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-2 : K) ≠ 0)) hv_nz1) hc1) hc1) (mul_ne_zero ((by norm_num : (3 : K) ≠ 0)) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-2 : K) ≠ 0)) hv_nz1) hc1) hc1) (mul_ne_zero ((by norm_num : (3 : K) ≠ 0)) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      by b1_jp,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-18 : K) ≠ 0)) hs) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (17 : K) ≠ 0)) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩⟩,
     ⟨by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev⟩,
     ⟨by b1_jp, (by b1_om), by b1_jp, by b1_jp,
      by b1_jp, (by b1_om), by b1_jp,
      by b1_jp, by b1_jp, ⟨by b1_om, by b1_om, by b1_om, by b1_zto, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-1 : K) ≠ 0)) hs) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (17 : K) ≠ 0)) hc2) hc2) hc2))⟩, by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-3 : K) ≠ 0)) hs) hs) hc1) hc1) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (34 : K) ≠ 0)) hc2) hc2) hc2) hc2) hc2) hc2))⟩, by b1_jp,
      (by b1_om), by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-6 : K) ≠ 0)) hv_nz1) hs) hs) hc1) hc1) hc1) hc1) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (17 : K) ≠ 0)) hc2) hc2) hc2) hc2) hc2) hc2) hc2))⟩, by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp⟩,
     ⟨⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (54 : K) ≠ 0)) hv_nz1) hs) hs) hc1) hc1) hc1) hc1) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (17 : K) ≠ 0)) hc2) hc2) hc2) hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (54 : K) ≠ 0)) hv_nz1) hs) hs) hc1) hc1) hc1) hc1) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (17 : K) ≠ 0)) hc2) hc2) hc2) hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (54 : K) ≠ 0)) hv_nz1) hs) hs) hc1) hc1) hc1) hc1) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (17 : K) ≠ 0)) hc2) hc2) hc2) hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero ((by norm_num : (-1 : K) ≠ 0)) ((by norm_num : (9 : K) ≠ 0))), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero ((by norm_num : (-1 : K) ≠ 0)) ((by norm_num : (18 : K) ≠ 0))), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero ((by norm_num : (-1 : K) ≠ 0)) hc2) (hc1)), by b1_om, by b1_om, by b1_eq⟩,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp⟩⟩

set_option linter.unusedVariables false in
set_option maxHeartbeats 2400000 in
private theorem c2b_mid1_R3_cond {K : Type u} [Field K] [CharZero K]
    (v₁ v₂ v₃ : ℤ) {c₁ c₂ s : K}
    (hc1 : c₁ ≠ 0) (hc2 : c₂ ≠ 0) (hs : s ≠ 0)
    (hv1 : 0 ≤ v₁)
    (hv2 : v₂ = v₁)
    (hlo : v₁ + 1 < v₃)
    (hhi : v₃ < 2 * v₁ + 2)
    (hv_nz1 : ((v₁ : K) + (1 : K)) ≠ 0)
    (hs_nz1 : ((c₂ * (v₁ : K)) + c₂ + s) ≠ 0) :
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
  try generalize h__d2 : ((c₂ * (v₁ : K)) + c₂ + s) = d__2 at *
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
theorem classB1_c2b_mid1_norm {K : Type u} [Field K] [CharZero K]
    {F₀ F₁ F₂ F₃ : RatFunc K} {v₁ v₂ v₃ : ℤ} {c₁ c₂ : K}
    (hc1 : c₁ ≠ 0) (hc2 : c₂ ≠ 0)
    (hF₀ : HasOrdVal F₀ 0 1) (hF₁ : HasOrdVal F₁ v₁ c₁)
    (hF₂ : HasOrdVal F₂ v₂ c₂) (hF₃ : HasOrdVal F₃ v₃ 1)
    (hv1 : 0 ≤ v₁) (hv2 : v₂ = v₁) (hlo : v₁ + 1 < v₃) (hhi : v₃ < 2 * v₁ + 2) :
    B1NormGoal F₀ F₁ F₂ F₃ := by
  rw [hv2] at hF₂
  have hv_nz1 : ((v₁ : K) + (1 : K)) ≠ 0 := by
    have heq : ((v₁ : K) + (1 : K)) = (((v₁ + (1 : ℤ)) : ℤ) : K) := by push_cast; ring
    rw [heq]; exact Int.cast_ne_zero.mpr (by omega)
  let sP0 : Polynomial K := polyOfList [((c₂ * (v₁ : K)) + c₂), (1 : K)]
  obtain ⟨s, hs, hs_all⟩ := exists_ne_zero_eval_ne_zero [sP0] (by
    intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    subst hp
    exact poly_ne_zero_of_coeff 1 (by rw [polyOfList_coeff]; dsimp [listCoeff, List.getD]; exact (by norm_num : (1 : K) ≠ 0)))
  have hs_nz1 : ((c₂ * (v₁ : K)) + c₂ + s) ≠ 0 := by
    have hev := hs_all sP0 (by simp)
    convert hev using 1; simp only [sP0, polyOfList, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_zero]; ring
  have hcM0 := c2b_mid1_M0_cond v₁ v₂ v₃ hc1 hc2 hs hv1 hv2 hlo hhi hv_nz1 hs_nz1
  have hM0 := mkB1CurveBlockD_xtK hF₀ hF₁ hF₂ hF₃ 4 (by b1_om) (-v₁) (-v₁ - 1) 1 (by b1_om) 0 1
    (C_k := (((1 : K)) / (c₂))) (A_k := (1 : K)) (div_ne_zero ((by norm_num : (1 : K) ≠ 0)) (hc2)) (by norm_num : (1 : K) ≠ 0) (.XE (.TE 0)) (.XL) hcM0.1 hcM0.2.1
    0 0 _ _ (by b1_om) (by b1_om) hcM0.2.2.1 hcM0.2.2.2
  have hcM1 := c2b_mid1_M1_cond v₁ v₂ v₃ hc1 hc2 hs hv1 hv2 hlo hhi hv_nz1 hs_nz1
  have hM1 := mkB1CurveBlockD_xtK hF₀ hF₁ hF₂ hF₃ 4 (by b1_om) (-v₁) (-v₁ - 1) 1 (by b1_om) 0 1
    (C_k := (((2 : K)) / (c₂))) (A_k := (1 : K)) (div_ne_zero ((by norm_num : (2 : K) ≠ 0)) (hc2)) (by norm_num : (1 : K) ≠ 0) (.XE (.TE 0)) (.XL) hcM1.1 hcM1.2.1
    0 0 _ _ (by b1_om) (by b1_om) hcM1.2.2.1 hcM1.2.2.2
  have hcM2 := c2b_mid1_M2_cond v₁ v₂ v₃ hc1 hc2 hs hv1 hv2 hlo hhi hv_nz1 hs_nz1
  have hM2 := mkB1CurveBlockD_xtK hF₀ hF₁ hF₂ hF₃ 4 (by b1_om) (-v₁) (-v₁ - 1) 1 (by b1_om) 0 1
    (C_k := (((1 : K)) / (c₂))) (A_k := (2 : K)) (div_ne_zero ((by norm_num : (1 : K) ≠ 0)) (hc2)) (by norm_num : (2 : K) ≠ 0) (.XE (.TE 0)) (.XL) hcM2.1 hcM2.2.1
    0 0 _ _ (by b1_om) (by b1_om) hcM2.2.2.1 hcM2.2.2.2
  have hcM3 := c2b_mid1_M3_cond v₁ v₂ v₃ hc1 hc2 hs hv1 hv2 hlo hhi hv_nz1 hs_nz1
  have hM3 := mkB1CurveBlockD_xtK hF₀ hF₁ hF₂ hF₃ 4 (by b1_om) (-v₁) (-v₁ - 1) 1 (by b1_om) 0 1
    (C_k := (((3 : K)) / (c₂))) (A_k := (1 : K)) (div_ne_zero ((by norm_num : (3 : K) ≠ 0)) (hc2)) (by norm_num : (1 : K) ≠ 0) (.XE (.TE 0)) (.XL) hcM3.1 hcM3.2.1
    0 0 _ _ (by b1_om) (by b1_om) hcM3.2.2.1 hcM3.2.2.2
  have hcM4 := c2b_mid1_M4_cond v₁ v₂ v₃ hc1 hc2 hs hv1 hv2 hlo hhi hv_nz1 hs_nz1
  have hM4 := mkB1CurveBlockD_xtK hF₀ hF₁ hF₂ hF₃ 4 (by b1_om) (-v₁) (-v₁ - 1) 1 (by b1_om) 0 1
    (C_k := (((1 : K)) / (c₂))) (A_k := (3 : K)) (div_ne_zero ((by norm_num : (1 : K) ≠ 0)) (hc2)) (by norm_num : (3 : K) ≠ 0) (.XE (.TE 0)) (.XL) hcM4.1 hcM4.2.1
    0 0 _ _ (by b1_om) (by b1_om) hcM4.2.2.1 hcM4.2.2.2
  have hcM5 := c2b_mid1_M5_cond v₁ v₂ v₃ hc1 hc2 hs hv1 hv2 hlo hhi hv_nz1 hs_nz1
  have hM5 := mkB1CurveBlockD_xtK hF₀ hF₁ hF₂ hF₃ 4 (by b1_om) 1 0 1 (by b1_om) 0 1
    (C_k := ((s) / (c₂))) (A_k := (3 : K)) (div_ne_zero (hs) (hc2)) (by norm_num : (3 : K) ≠ 0) (.XL) (.XL) hcM5.1 hcM5.2.1
    (v₁ + 1) (v₁ + 1) _ _ (by b1_om) (by b1_om) hcM5.2.2.1 hcM5.2.2.2
  have hL0 := b1_step_ord_xt_staged hF₀ hF₁ hF₂ hF₃ hM0.2.2 hM1.2.2 hM2.2.2 _ _ _ _ _ (c2b_mid1_L0_cond v₁ v₂ v₃ hc1 hc2 hs hv1 hv2 hlo hhi hv_nz1 hs_nz1)
  have hL1 := b1_step_ord_xt_staged hF₀ hF₁ hF₂ hF₃ hL0.2.1 hM3.2.2 hM4.2.2 _ _ _ _ _ (c2b_mid1_L1_cond v₁ v₂ v₃ hc1 hc2 hs hv1 hv2 hlo hhi hv_nz1 hs_nz1)
  have hL2 := b1_step_ord_xt_staged hF₀ hF₁ hF₂ hF₃ hL0.2.2.1 hL1.2.2.1 hM5.2.2 _ _ _ _ _ (c2b_mid1_L2_cond v₁ v₂ v₃ hc1 hc2 hs hv1 hv2 hlo hhi hv_nz1 hs_nz1)
  have hL3 := b1_step_ord_xt_staged hF₀ hF₁ hF₂ hF₃ hL0.2.2.2 hL1.2.2.2 hL2.2.2.2 _ _ _ _ _ (c2b_mid1_L3_cond v₁ v₂ v₃ hc1 hc2 hs hv1 hv2 hlo hhi hv_nz1 hs_nz1)
  have hR0 := b1_step_ord_xt_staged hF₀ hF₁ hF₂ hF₃ hM2.2.2 hM4.2.2 hM5.2.2 _ _ _ _ _ (c2b_mid1_R0_cond v₁ v₂ v₃ hc1 hc2 hs hv1 hv2 hlo hhi hv_nz1 hs_nz1)
  have hR1 := b1_step_ord_xt_staged hF₀ hF₁ hF₂ hF₃ hM1.2.2 hM3.2.2 hR0.2.2.2 _ _ _ _ _ (c2b_mid1_R1_cond v₁ v₂ v₃ hc1 hc2 hs hv1 hv2 hlo hhi hv_nz1 hs_nz1)
  have hR2 := b1_step_ord_xt_staged hF₀ hF₁ hF₂ hF₃ hM0.2.2 hR1.2.2.1 hR0.2.2.1 _ _ _ _ _ (c2b_mid1_R2_cond v₁ v₂ v₃ hc1 hc2 hs hv1 hv2 hlo hhi hv_nz1 hs_nz1)
  have hR3 := b1_step_ord_xt_staged hF₀ hF₁ hF₂ hF₃ hR2.2.1 hR1.2.1 hR0.2.1 _ _ _ _ _ (c2b_mid1_R3_cond v₁ v₂ v₃ hc1 hc2 hs hv1 hv2 hlo hhi hv_nz1 hs_nz1)
  refine finish_xt_chamber ⟨hM0.1, hM0.2.1⟩ ⟨hM1.1, hM1.2.1⟩ ⟨hM2.1, hM2.2.1⟩
    ⟨hM3.1, hM3.2.1⟩ ⟨hM4.1, hM4.2.1⟩ ⟨hM5.1, hM5.2.1⟩
    hL0.1 hL1.1 hL2.1 hL3.1 hR0.1 hR1.1 hR2.1 hR3.1 2 1 0 ?_
  simp only [leftPath, rightPath, step₁₂₃, step₁₂₄, step₁₃₄, step₂₃₄, onTriple, readTriple,
    Function.update_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Fin.isValue, Fin.reduceEq, ↓reduceIte]
  exact pgl2_of_ord_neK hL3.2.1 hR3.2.2.2 1 0 (by dsimp; omega)

set_option linter.unusedVariables false in
private theorem c2b_eq2_M0_cond {K : Type u} [Field K] [CharZero K]
    (v₁ v₂ v₃ : ℤ) {c₁ c₂ s : K}
    (hc1 : c₁ ≠ 0) (hc2 : c₂ ≠ 0) (hs : s ≠ 0)
    (hv1 : 0 ≤ v₁)
    (hv2 : v₂ = v₁)
    (hv3 : v₃ = 2 * v₁ + 2)
    (hv_nz1 : ((v₁ : K) + (1 : K)) ≠ 0)
    (hs_nz1 : (((12 : K) * c₁ * c₂ * s * ((v₁ : K) * (v₁ : K))) + ((24 : K) * c₁ * c₂ * s * (v₁ : K)) + ((12 : K) * c₁ * c₂ * s) - (5 : K)) ≠ 0)
    (hs_nz2 : (((2 : K) * c₁ * c₂ * s * ((v₁ : K) * (v₁ : K))) + ((4 : K) * c₁ * c₂ * s * (v₁ : K)) + ((2 : K) * c₁ * c₂ * s) - (1 : K)) ≠ 0)
    (hs_nz3 : (((3 : K) * c₁ * c₂ * s * ((v₁ : K) * (v₁ : K))) + ((6 : K) * c₁ * c₂ * s * (v₁ : K)) + ((3 : K) * c₁ * c₂ * s) - (1 : K)) ≠ 0)
    (hs_nz4 : (((3 : K) * c₁ * c₂ * s * ((v₁ : K) * (v₁ : K))) + ((6 : K) * c₁ * c₂ * s * (v₁ : K)) + ((3 : K) * c₁ * c₂ * s) - (5 : K)) ≠ 0)
    (hs_nz5 : (((9 : K) * c₁ * c₂ * s * ((v₁ : K) * (v₁ : K))) + ((18 : K) * c₁ * c₂ * s * (v₁ : K)) + ((9 : K) * c₁ * c₂ * s) - (1 : K)) ≠ 0) :
    XTCondQ (.XE (.TE 0)) 0 ((v₁) * 1 + (-v₁)) ⟨4, 0, [1]⟩ ⟨4, 0, [c₂ * ((((1 : K)) / (c₂)))]⟩ ∧
    XTCondQ (.XL) (match (.XE (.TE 0) : XTMode) with | .XL => 0 | .XR => (v₁) * 1 + (-v₁) | .XE _ => 0) ((2 * v₁ + 2) * 1 + (-v₁ - 1))
      (xtAddJ (.XE (.TE 0)) ⟨4, 0, [1]⟩ ⟨4, 0, [c₂ * ((((1 : K)) / (c₂)))]⟩) ⟨4, 1, [s]⟩ ∧
    JPDivOK ⟨4, 0, [-(c₁ * ((((1 : K)) / (c₂))))]⟩ (xtAddJ (.XL) (xtAddJ (.XE (.TE 0)) ⟨4, 0, [1]⟩ ⟨4, 0, [c₂ * ((((1 : K)) / (c₂)))]⟩) ⟨4, 1, [s]⟩) ⟨3, 0, [(((-c₁)) / ((2 : K) * c₂))]⟩ ∧
    JPDivOK (jpMul ⟨4, 1, [s]⟩ ⟨3, 0, [(((-c₁)) / ((2 : K) * c₂))]⟩) ⟨4, 0, [(((1 : K)) / (c₂))]⟩ ⟨2, 1, [(((-c₁ * s)) / ((2 : K)))]⟩ := by
  try generalize h__d1 : ((v₁ : K) + (1 : K)) = d__1 at *
  try generalize h__d2 : (((12 : K) * c₁ * c₂ * s * ((v₁ : K) * (v₁ : K))) + ((24 : K) * c₁ * c₂ * s * (v₁ : K)) + ((12 : K) * c₁ * c₂ * s) - (5 : K)) = d__2 at *
  try generalize h__d3 : (((2 : K) * c₁ * c₂ * s * ((v₁ : K) * (v₁ : K))) + ((4 : K) * c₁ * c₂ * s * (v₁ : K)) + ((2 : K) * c₁ * c₂ * s) - (1 : K)) = d__3 at *
  try generalize h__d4 : (((3 : K) * c₁ * c₂ * s * ((v₁ : K) * (v₁ : K))) + ((6 : K) * c₁ * c₂ * s * (v₁ : K)) + ((3 : K) * c₁ * c₂ * s) - (1 : K)) = d__4 at *
  try generalize h__d5 : (((3 : K) * c₁ * c₂ * s * ((v₁ : K) * (v₁ : K))) + ((6 : K) * c₁ * c₂ * s * (v₁ : K)) + ((3 : K) * c₁ * c₂ * s) - (5 : K)) = d__5 at *
  try generalize h__d6 : (((9 : K) * c₁ * c₂ * s * ((v₁ : K) * (v₁ : K))) + ((18 : K) * c₁ * c₂ * s * (v₁ : K)) + ((9 : K) * c₁ * c₂ * s) - (1 : K)) = d__6 at *
  refine ⟨⟨by b1_om, by b1_om, by b1_om, by b1_zto, by b1_nz_goal (by norm_num : (2 : K) ≠ 0)⟩, (by b1_om),
    ⟨by b1_om, by b1_nz_goal (by norm_num : (2 : K) ≠ 0), by b1_om, by b1_om, by b1_eq⟩,
    ⟨by b1_om, by b1_nz_goal (div_ne_zero ((by norm_num : (1 : K) ≠ 0)) (hc2)), by b1_om, by b1_om, by b1_eq⟩⟩

set_option linter.unusedVariables false in
private theorem c2b_eq2_M1_cond {K : Type u} [Field K] [CharZero K]
    (v₁ v₂ v₃ : ℤ) {c₁ c₂ s : K}
    (hc1 : c₁ ≠ 0) (hc2 : c₂ ≠ 0) (hs : s ≠ 0)
    (hv1 : 0 ≤ v₁)
    (hv2 : v₂ = v₁)
    (hv3 : v₃ = 2 * v₁ + 2)
    (hv_nz1 : ((v₁ : K) + (1 : K)) ≠ 0)
    (hs_nz1 : (((12 : K) * c₁ * c₂ * s * ((v₁ : K) * (v₁ : K))) + ((24 : K) * c₁ * c₂ * s * (v₁ : K)) + ((12 : K) * c₁ * c₂ * s) - (5 : K)) ≠ 0)
    (hs_nz2 : (((2 : K) * c₁ * c₂ * s * ((v₁ : K) * (v₁ : K))) + ((4 : K) * c₁ * c₂ * s * (v₁ : K)) + ((2 : K) * c₁ * c₂ * s) - (1 : K)) ≠ 0)
    (hs_nz3 : (((3 : K) * c₁ * c₂ * s * ((v₁ : K) * (v₁ : K))) + ((6 : K) * c₁ * c₂ * s * (v₁ : K)) + ((3 : K) * c₁ * c₂ * s) - (1 : K)) ≠ 0)
    (hs_nz4 : (((3 : K) * c₁ * c₂ * s * ((v₁ : K) * (v₁ : K))) + ((6 : K) * c₁ * c₂ * s * (v₁ : K)) + ((3 : K) * c₁ * c₂ * s) - (5 : K)) ≠ 0)
    (hs_nz5 : (((9 : K) * c₁ * c₂ * s * ((v₁ : K) * (v₁ : K))) + ((18 : K) * c₁ * c₂ * s * (v₁ : K)) + ((9 : K) * c₁ * c₂ * s) - (1 : K)) ≠ 0) :
    XTCondQ (.XE (.TE 0)) 0 ((v₁) * 1 + (-v₁)) ⟨4, 0, [1]⟩ ⟨4, 0, [c₂ * ((((2 : K)) / (c₂)))]⟩ ∧
    XTCondQ (.XL) (match (.XE (.TE 0) : XTMode) with | .XL => 0 | .XR => (v₁) * 1 + (-v₁) | .XE _ => 0) ((2 * v₁ + 2) * 1 + (-v₁ - 1))
      (xtAddJ (.XE (.TE 0)) ⟨4, 0, [1]⟩ ⟨4, 0, [c₂ * ((((2 : K)) / (c₂)))]⟩) ⟨4, 1, [(1 : K)]⟩ ∧
    JPDivOK ⟨4, 0, [-(c₁ * ((((2 : K)) / (c₂))))]⟩ (xtAddJ (.XL) (xtAddJ (.XE (.TE 0)) ⟨4, 0, [1]⟩ ⟨4, 0, [c₂ * ((((2 : K)) / (c₂)))]⟩) ⟨4, 1, [(1 : K)]⟩) ⟨3, 0, [(((-(2 : K) * c₁)) / ((3 : K) * c₂))]⟩ ∧
    JPDivOK (jpMul ⟨4, 1, [(1 : K)]⟩ ⟨3, 0, [(((-(2 : K) * c₁)) / ((3 : K) * c₂))]⟩) ⟨4, 0, [(((2 : K)) / (c₂))]⟩ ⟨3, 1, [(((-c₁)) / ((3 : K)))]⟩ := by
  try generalize h__d1 : ((v₁ : K) + (1 : K)) = d__1 at *
  try generalize h__d2 : (((12 : K) * c₁ * c₂ * s * ((v₁ : K) * (v₁ : K))) + ((24 : K) * c₁ * c₂ * s * (v₁ : K)) + ((12 : K) * c₁ * c₂ * s) - (5 : K)) = d__2 at *
  try generalize h__d3 : (((2 : K) * c₁ * c₂ * s * ((v₁ : K) * (v₁ : K))) + ((4 : K) * c₁ * c₂ * s * (v₁ : K)) + ((2 : K) * c₁ * c₂ * s) - (1 : K)) = d__3 at *
  try generalize h__d4 : (((3 : K) * c₁ * c₂ * s * ((v₁ : K) * (v₁ : K))) + ((6 : K) * c₁ * c₂ * s * (v₁ : K)) + ((3 : K) * c₁ * c₂ * s) - (1 : K)) = d__4 at *
  try generalize h__d5 : (((3 : K) * c₁ * c₂ * s * ((v₁ : K) * (v₁ : K))) + ((6 : K) * c₁ * c₂ * s * (v₁ : K)) + ((3 : K) * c₁ * c₂ * s) - (5 : K)) = d__5 at *
  try generalize h__d6 : (((9 : K) * c₁ * c₂ * s * ((v₁ : K) * (v₁ : K))) + ((18 : K) * c₁ * c₂ * s * (v₁ : K)) + ((9 : K) * c₁ * c₂ * s) - (1 : K)) = d__6 at *
  refine ⟨⟨by b1_om, by b1_om, by b1_om, by b1_zto, by b1_nz_goal (by norm_num : (3 : K) ≠ 0)⟩, (by b1_om),
    ⟨by b1_om, by b1_nz_goal (by norm_num : (3 : K) ≠ 0), by b1_om, by b1_om, by b1_eq⟩,
    ⟨by b1_om, by b1_nz_goal (div_ne_zero ((by norm_num : (2 : K) ≠ 0)) (hc2)), by b1_om, by b1_om, by b1_eq⟩⟩

set_option linter.unusedVariables false in
private theorem c2b_eq2_M2_cond {K : Type u} [Field K] [CharZero K]
    (v₁ v₂ v₃ : ℤ) {c₁ c₂ s : K}
    (hc1 : c₁ ≠ 0) (hc2 : c₂ ≠ 0) (hs : s ≠ 0)
    (hv1 : 0 ≤ v₁)
    (hv2 : v₂ = v₁)
    (hv3 : v₃ = 2 * v₁ + 2)
    (hv_nz1 : ((v₁ : K) + (1 : K)) ≠ 0)
    (hs_nz1 : (((12 : K) * c₁ * c₂ * s * ((v₁ : K) * (v₁ : K))) + ((24 : K) * c₁ * c₂ * s * (v₁ : K)) + ((12 : K) * c₁ * c₂ * s) - (5 : K)) ≠ 0)
    (hs_nz2 : (((2 : K) * c₁ * c₂ * s * ((v₁ : K) * (v₁ : K))) + ((4 : K) * c₁ * c₂ * s * (v₁ : K)) + ((2 : K) * c₁ * c₂ * s) - (1 : K)) ≠ 0)
    (hs_nz3 : (((3 : K) * c₁ * c₂ * s * ((v₁ : K) * (v₁ : K))) + ((6 : K) * c₁ * c₂ * s * (v₁ : K)) + ((3 : K) * c₁ * c₂ * s) - (1 : K)) ≠ 0)
    (hs_nz4 : (((3 : K) * c₁ * c₂ * s * ((v₁ : K) * (v₁ : K))) + ((6 : K) * c₁ * c₂ * s * (v₁ : K)) + ((3 : K) * c₁ * c₂ * s) - (5 : K)) ≠ 0)
    (hs_nz5 : (((9 : K) * c₁ * c₂ * s * ((v₁ : K) * (v₁ : K))) + ((18 : K) * c₁ * c₂ * s * (v₁ : K)) + ((9 : K) * c₁ * c₂ * s) - (1 : K)) ≠ 0) :
    XTCondQ (.XE (.TE 0)) 0 ((v₁) * 1 + (-v₁)) ⟨4, 0, [1]⟩ ⟨4, 0, [c₂ * ((((1 : K)) / (c₂)))]⟩ ∧
    XTCondQ (.XL) (match (.XE (.TE 0) : XTMode) with | .XL => 0 | .XR => (v₁) * 1 + (-v₁) | .XE _ => 0) ((2 * v₁ + 2) * 1 + (-v₁ - 1))
      (xtAddJ (.XE (.TE 0)) ⟨4, 0, [1]⟩ ⟨4, 0, [c₂ * ((((1 : K)) / (c₂)))]⟩) ⟨4, 1, [(2 : K)]⟩ ∧
    JPDivOK ⟨4, 0, [-(c₁ * ((((1 : K)) / (c₂))))]⟩ (xtAddJ (.XL) (xtAddJ (.XE (.TE 0)) ⟨4, 0, [1]⟩ ⟨4, 0, [c₂ * ((((1 : K)) / (c₂)))]⟩) ⟨4, 1, [(2 : K)]⟩) ⟨3, 0, [(((-c₁)) / ((2 : K) * c₂))]⟩ ∧
    JPDivOK (jpMul ⟨4, 1, [(2 : K)]⟩ ⟨3, 0, [(((-c₁)) / ((2 : K) * c₂))]⟩) ⟨4, 0, [(((1 : K)) / (c₂))]⟩ ⟨3, 1, [(-c₁)]⟩ := by
  try generalize h__d1 : ((v₁ : K) + (1 : K)) = d__1 at *
  try generalize h__d2 : (((12 : K) * c₁ * c₂ * s * ((v₁ : K) * (v₁ : K))) + ((24 : K) * c₁ * c₂ * s * (v₁ : K)) + ((12 : K) * c₁ * c₂ * s) - (5 : K)) = d__2 at *
  try generalize h__d3 : (((2 : K) * c₁ * c₂ * s * ((v₁ : K) * (v₁ : K))) + ((4 : K) * c₁ * c₂ * s * (v₁ : K)) + ((2 : K) * c₁ * c₂ * s) - (1 : K)) = d__3 at *
  try generalize h__d4 : (((3 : K) * c₁ * c₂ * s * ((v₁ : K) * (v₁ : K))) + ((6 : K) * c₁ * c₂ * s * (v₁ : K)) + ((3 : K) * c₁ * c₂ * s) - (1 : K)) = d__4 at *
  try generalize h__d5 : (((3 : K) * c₁ * c₂ * s * ((v₁ : K) * (v₁ : K))) + ((6 : K) * c₁ * c₂ * s * (v₁ : K)) + ((3 : K) * c₁ * c₂ * s) - (5 : K)) = d__5 at *
  try generalize h__d6 : (((9 : K) * c₁ * c₂ * s * ((v₁ : K) * (v₁ : K))) + ((18 : K) * c₁ * c₂ * s * (v₁ : K)) + ((9 : K) * c₁ * c₂ * s) - (1 : K)) = d__6 at *
  refine ⟨⟨by b1_om, by b1_om, by b1_om, by b1_zto, by b1_nz_goal (by norm_num : (2 : K) ≠ 0)⟩, (by b1_om),
    ⟨by b1_om, by b1_nz_goal (by norm_num : (2 : K) ≠ 0), by b1_om, by b1_om, by b1_eq⟩,
    ⟨by b1_om, by b1_nz_goal (div_ne_zero ((by norm_num : (1 : K) ≠ 0)) (hc2)), by b1_om, by b1_om, by b1_eq⟩⟩

set_option linter.unusedVariables false in
private theorem c2b_eq2_M3_cond {K : Type u} [Field K] [CharZero K]
    (v₁ v₂ v₃ : ℤ) {c₁ c₂ s : K}
    (hc1 : c₁ ≠ 0) (hc2 : c₂ ≠ 0) (hs : s ≠ 0)
    (hv1 : 0 ≤ v₁)
    (hv2 : v₂ = v₁)
    (hv3 : v₃ = 2 * v₁ + 2)
    (hv_nz1 : ((v₁ : K) + (1 : K)) ≠ 0)
    (hs_nz1 : (((12 : K) * c₁ * c₂ * s * ((v₁ : K) * (v₁ : K))) + ((24 : K) * c₁ * c₂ * s * (v₁ : K)) + ((12 : K) * c₁ * c₂ * s) - (5 : K)) ≠ 0)
    (hs_nz2 : (((2 : K) * c₁ * c₂ * s * ((v₁ : K) * (v₁ : K))) + ((4 : K) * c₁ * c₂ * s * (v₁ : K)) + ((2 : K) * c₁ * c₂ * s) - (1 : K)) ≠ 0)
    (hs_nz3 : (((3 : K) * c₁ * c₂ * s * ((v₁ : K) * (v₁ : K))) + ((6 : K) * c₁ * c₂ * s * (v₁ : K)) + ((3 : K) * c₁ * c₂ * s) - (1 : K)) ≠ 0)
    (hs_nz4 : (((3 : K) * c₁ * c₂ * s * ((v₁ : K) * (v₁ : K))) + ((6 : K) * c₁ * c₂ * s * (v₁ : K)) + ((3 : K) * c₁ * c₂ * s) - (5 : K)) ≠ 0)
    (hs_nz5 : (((9 : K) * c₁ * c₂ * s * ((v₁ : K) * (v₁ : K))) + ((18 : K) * c₁ * c₂ * s * (v₁ : K)) + ((9 : K) * c₁ * c₂ * s) - (1 : K)) ≠ 0) :
    XTCondQ (.XE (.TE 0)) 0 ((v₁) * 1 + (-v₁)) ⟨4, 0, [1]⟩ ⟨4, 0, [c₂ * ((((3 : K)) / (c₂)))]⟩ ∧
    XTCondQ (.XL) (match (.XE (.TE 0) : XTMode) with | .XL => 0 | .XR => (v₁) * 1 + (-v₁) | .XE _ => 0) ((2 * v₁ + 2) * 1 + (-v₁ - 1))
      (xtAddJ (.XE (.TE 0)) ⟨4, 0, [1]⟩ ⟨4, 0, [c₂ * ((((3 : K)) / (c₂)))]⟩) ⟨4, 1, [(1 : K)]⟩ ∧
    JPDivOK ⟨4, 0, [-(c₁ * ((((3 : K)) / (c₂))))]⟩ (xtAddJ (.XL) (xtAddJ (.XE (.TE 0)) ⟨4, 0, [1]⟩ ⟨4, 0, [c₂ * ((((3 : K)) / (c₂)))]⟩) ⟨4, 1, [(1 : K)]⟩) ⟨2, 0, [(((-(3 : K) * c₁)) / ((4 : K) * c₂))]⟩ ∧
    JPDivOK (jpMul ⟨4, 1, [(1 : K)]⟩ ⟨2, 0, [(((-(3 : K) * c₁)) / ((4 : K) * c₂))]⟩) ⟨4, 0, [(((3 : K)) / (c₂))]⟩ ⟨2, 1, [(((-c₁)) / ((4 : K)))]⟩ := by
  try generalize h__d1 : ((v₁ : K) + (1 : K)) = d__1 at *
  try generalize h__d2 : (((12 : K) * c₁ * c₂ * s * ((v₁ : K) * (v₁ : K))) + ((24 : K) * c₁ * c₂ * s * (v₁ : K)) + ((12 : K) * c₁ * c₂ * s) - (5 : K)) = d__2 at *
  try generalize h__d3 : (((2 : K) * c₁ * c₂ * s * ((v₁ : K) * (v₁ : K))) + ((4 : K) * c₁ * c₂ * s * (v₁ : K)) + ((2 : K) * c₁ * c₂ * s) - (1 : K)) = d__3 at *
  try generalize h__d4 : (((3 : K) * c₁ * c₂ * s * ((v₁ : K) * (v₁ : K))) + ((6 : K) * c₁ * c₂ * s * (v₁ : K)) + ((3 : K) * c₁ * c₂ * s) - (1 : K)) = d__4 at *
  try generalize h__d5 : (((3 : K) * c₁ * c₂ * s * ((v₁ : K) * (v₁ : K))) + ((6 : K) * c₁ * c₂ * s * (v₁ : K)) + ((3 : K) * c₁ * c₂ * s) - (5 : K)) = d__5 at *
  try generalize h__d6 : (((9 : K) * c₁ * c₂ * s * ((v₁ : K) * (v₁ : K))) + ((18 : K) * c₁ * c₂ * s * (v₁ : K)) + ((9 : K) * c₁ * c₂ * s) - (1 : K)) = d__6 at *
  refine ⟨⟨by b1_om, by b1_om, by b1_om, by b1_zto, by b1_nz_goal (by norm_num : (4 : K) ≠ 0)⟩, (by b1_om),
    ⟨by b1_om, by b1_nz_goal (by norm_num : (4 : K) ≠ 0), by b1_om, by b1_om, by b1_eq⟩,
    ⟨by b1_om, by b1_nz_goal (div_ne_zero ((by norm_num : (3 : K) ≠ 0)) (hc2)), by b1_om, by b1_om, by b1_eq⟩⟩

set_option linter.unusedVariables false in
private theorem c2b_eq2_M4_cond {K : Type u} [Field K] [CharZero K]
    (v₁ v₂ v₃ : ℤ) {c₁ c₂ s : K}
    (hc1 : c₁ ≠ 0) (hc2 : c₂ ≠ 0) (hs : s ≠ 0)
    (hv1 : 0 ≤ v₁)
    (hv2 : v₂ = v₁)
    (hv3 : v₃ = 2 * v₁ + 2)
    (hv_nz1 : ((v₁ : K) + (1 : K)) ≠ 0)
    (hs_nz1 : (((12 : K) * c₁ * c₂ * s * ((v₁ : K) * (v₁ : K))) + ((24 : K) * c₁ * c₂ * s * (v₁ : K)) + ((12 : K) * c₁ * c₂ * s) - (5 : K)) ≠ 0)
    (hs_nz2 : (((2 : K) * c₁ * c₂ * s * ((v₁ : K) * (v₁ : K))) + ((4 : K) * c₁ * c₂ * s * (v₁ : K)) + ((2 : K) * c₁ * c₂ * s) - (1 : K)) ≠ 0)
    (hs_nz3 : (((3 : K) * c₁ * c₂ * s * ((v₁ : K) * (v₁ : K))) + ((6 : K) * c₁ * c₂ * s * (v₁ : K)) + ((3 : K) * c₁ * c₂ * s) - (1 : K)) ≠ 0)
    (hs_nz4 : (((3 : K) * c₁ * c₂ * s * ((v₁ : K) * (v₁ : K))) + ((6 : K) * c₁ * c₂ * s * (v₁ : K)) + ((3 : K) * c₁ * c₂ * s) - (5 : K)) ≠ 0)
    (hs_nz5 : (((9 : K) * c₁ * c₂ * s * ((v₁ : K) * (v₁ : K))) + ((18 : K) * c₁ * c₂ * s * (v₁ : K)) + ((9 : K) * c₁ * c₂ * s) - (1 : K)) ≠ 0) :
    XTCondQ (.XE (.TE 0)) 0 ((v₁) * 1 + (-v₁)) ⟨4, 0, [1]⟩ ⟨4, 0, [c₂ * ((((1 : K)) / (c₂)))]⟩ ∧
    XTCondQ (.XL) (match (.XE (.TE 0) : XTMode) with | .XL => 0 | .XR => (v₁) * 1 + (-v₁) | .XE _ => 0) ((2 * v₁ + 2) * 1 + (-v₁ - 1))
      (xtAddJ (.XE (.TE 0)) ⟨4, 0, [1]⟩ ⟨4, 0, [c₂ * ((((1 : K)) / (c₂)))]⟩) ⟨4, 1, [(3 : K)]⟩ ∧
    JPDivOK ⟨4, 0, [-(c₁ * ((((1 : K)) / (c₂))))]⟩ (xtAddJ (.XL) (xtAddJ (.XE (.TE 0)) ⟨4, 0, [1]⟩ ⟨4, 0, [c₂ * ((((1 : K)) / (c₂)))]⟩) ⟨4, 1, [(3 : K)]⟩) ⟨2, 0, [(((-c₁)) / ((2 : K) * c₂))]⟩ ∧
    JPDivOK (jpMul ⟨4, 1, [(3 : K)]⟩ ⟨2, 0, [(((-c₁)) / ((2 : K) * c₂))]⟩) ⟨4, 0, [(((1 : K)) / (c₂))]⟩ ⟨2, 1, [(((-(3 : K) * c₁)) / ((2 : K)))]⟩ := by
  try generalize h__d1 : ((v₁ : K) + (1 : K)) = d__1 at *
  try generalize h__d2 : (((12 : K) * c₁ * c₂ * s * ((v₁ : K) * (v₁ : K))) + ((24 : K) * c₁ * c₂ * s * (v₁ : K)) + ((12 : K) * c₁ * c₂ * s) - (5 : K)) = d__2 at *
  try generalize h__d3 : (((2 : K) * c₁ * c₂ * s * ((v₁ : K) * (v₁ : K))) + ((4 : K) * c₁ * c₂ * s * (v₁ : K)) + ((2 : K) * c₁ * c₂ * s) - (1 : K)) = d__3 at *
  try generalize h__d4 : (((3 : K) * c₁ * c₂ * s * ((v₁ : K) * (v₁ : K))) + ((6 : K) * c₁ * c₂ * s * (v₁ : K)) + ((3 : K) * c₁ * c₂ * s) - (1 : K)) = d__4 at *
  try generalize h__d5 : (((3 : K) * c₁ * c₂ * s * ((v₁ : K) * (v₁ : K))) + ((6 : K) * c₁ * c₂ * s * (v₁ : K)) + ((3 : K) * c₁ * c₂ * s) - (5 : K)) = d__5 at *
  try generalize h__d6 : (((9 : K) * c₁ * c₂ * s * ((v₁ : K) * (v₁ : K))) + ((18 : K) * c₁ * c₂ * s * (v₁ : K)) + ((9 : K) * c₁ * c₂ * s) - (1 : K)) = d__6 at *
  refine ⟨⟨by b1_om, by b1_om, by b1_om, by b1_zto, by b1_nz_goal (by norm_num : (2 : K) ≠ 0)⟩, (by b1_om),
    ⟨by b1_om, by b1_nz_goal (by norm_num : (2 : K) ≠ 0), by b1_om, by b1_om, by b1_eq⟩,
    ⟨by b1_om, by b1_nz_goal (div_ne_zero ((by norm_num : (1 : K) ≠ 0)) (hc2)), by b1_om, by b1_om, by b1_eq⟩⟩

set_option linter.unusedVariables false in
private theorem c2b_eq2_M5_cond {K : Type u} [Field K] [CharZero K]
    (v₁ v₂ v₃ : ℤ) {c₁ c₂ s : K}
    (hc1 : c₁ ≠ 0) (hc2 : c₂ ≠ 0) (hs : s ≠ 0)
    (hv1 : 0 ≤ v₁)
    (hv2 : v₂ = v₁)
    (hv3 : v₃ = 2 * v₁ + 2)
    (hv_nz1 : ((v₁ : K) + (1 : K)) ≠ 0)
    (hs_nz1 : (((12 : K) * c₁ * c₂ * s * ((v₁ : K) * (v₁ : K))) + ((24 : K) * c₁ * c₂ * s * (v₁ : K)) + ((12 : K) * c₁ * c₂ * s) - (5 : K)) ≠ 0)
    (hs_nz2 : (((2 : K) * c₁ * c₂ * s * ((v₁ : K) * (v₁ : K))) + ((4 : K) * c₁ * c₂ * s * (v₁ : K)) + ((2 : K) * c₁ * c₂ * s) - (1 : K)) ≠ 0)
    (hs_nz3 : (((3 : K) * c₁ * c₂ * s * ((v₁ : K) * (v₁ : K))) + ((6 : K) * c₁ * c₂ * s * (v₁ : K)) + ((3 : K) * c₁ * c₂ * s) - (1 : K)) ≠ 0)
    (hs_nz4 : (((3 : K) * c₁ * c₂ * s * ((v₁ : K) * (v₁ : K))) + ((6 : K) * c₁ * c₂ * s * (v₁ : K)) + ((3 : K) * c₁ * c₂ * s) - (5 : K)) ≠ 0)
    (hs_nz5 : (((9 : K) * c₁ * c₂ * s * ((v₁ : K) * (v₁ : K))) + ((18 : K) * c₁ * c₂ * s * (v₁ : K)) + ((9 : K) * c₁ * c₂ * s) - (1 : K)) ≠ 0) :
    XTCondQ (.XL) 0 ((v₁) * 1 + 1) ⟨4, 0, [1]⟩ ⟨4, 0, [c₂ * ((((2 : K)) / (c₂)))]⟩ ∧
    XTCondQ (.XL) (match (.XL : XTMode) with | .XL => 0 | .XR => (v₁) * 1 + 1 | .XE _ => 0) ((2 * v₁ + 2) * 1 + 0)
      (xtAddJ (.XL) ⟨4, 0, [1]⟩ ⟨4, 0, [c₂ * ((((2 : K)) / (c₂)))]⟩) ⟨4, 1, [(3 : K)]⟩ ∧
    JPDivOK ⟨4, 0, [-(c₁ * ((((2 : K)) / (c₂))))]⟩ (xtAddJ (.XL) (xtAddJ (.XL) ⟨4, 0, [1]⟩ ⟨4, 0, [c₂ * ((((2 : K)) / (c₂)))]⟩) ⟨4, 1, [(3 : K)]⟩) ⟨2, 0, [(((-(2 : K) * c₁)) / (c₂))]⟩ ∧
    JPDivOK (jpMul ⟨4, 1, [(3 : K)]⟩ ⟨2, 0, [(((-(2 : K) * c₁)) / (c₂))]⟩) ⟨4, 0, [(((2 : K)) / (c₂))]⟩ ⟨2, 1, [(-(3 : K) * c₁)]⟩ := by
  try generalize h__d1 : ((v₁ : K) + (1 : K)) = d__1 at *
  try generalize h__d2 : (((12 : K) * c₁ * c₂ * s * ((v₁ : K) * (v₁ : K))) + ((24 : K) * c₁ * c₂ * s * (v₁ : K)) + ((12 : K) * c₁ * c₂ * s) - (5 : K)) = d__2 at *
  try generalize h__d3 : (((2 : K) * c₁ * c₂ * s * ((v₁ : K) * (v₁ : K))) + ((4 : K) * c₁ * c₂ * s * (v₁ : K)) + ((2 : K) * c₁ * c₂ * s) - (1 : K)) = d__3 at *
  try generalize h__d4 : (((3 : K) * c₁ * c₂ * s * ((v₁ : K) * (v₁ : K))) + ((6 : K) * c₁ * c₂ * s * (v₁ : K)) + ((3 : K) * c₁ * c₂ * s) - (1 : K)) = d__4 at *
  try generalize h__d5 : (((3 : K) * c₁ * c₂ * s * ((v₁ : K) * (v₁ : K))) + ((6 : K) * c₁ * c₂ * s * (v₁ : K)) + ((3 : K) * c₁ * c₂ * s) - (5 : K)) = d__5 at *
  try generalize h__d6 : (((9 : K) * c₁ * c₂ * s * ((v₁ : K) * (v₁ : K))) + ((18 : K) * c₁ * c₂ * s * (v₁ : K)) + ((9 : K) * c₁ * c₂ * s) - (1 : K)) = d__6 at *
  refine ⟨(by b1_om), (by b1_om),
    ⟨by b1_om, by b1_nz_goal (by norm_num : (1 : K) ≠ 0), by b1_om, by b1_om, by b1_eq⟩,
    ⟨by b1_om, by b1_nz_goal (div_ne_zero ((by norm_num : (2 : K) ≠ 0)) (hc2)), by b1_om, by b1_om, by b1_eq⟩⟩

set_option linter.unusedVariables false in
set_option maxHeartbeats 2400000 in
private theorem c2b_eq2_L0_cond {K : Type u} [Field K] [CharZero K]
    (v₁ v₂ v₃ : ℤ) {c₁ c₂ s : K}
    (hc1 : c₁ ≠ 0) (hc2 : c₂ ≠ 0) (hs : s ≠ 0)
    (hv1 : 0 ≤ v₁)
    (hv2 : v₂ = v₁)
    (hv3 : v₃ = 2 * v₁ + 2)
    (hv_nz1 : ((v₁ : K) + (1 : K)) ≠ 0)
    (hs_nz1 : (((12 : K) * c₁ * c₂ * s * ((v₁ : K) * (v₁ : K))) + ((24 : K) * c₁ * c₂ * s * (v₁ : K)) + ((12 : K) * c₁ * c₂ * s) - (5 : K)) ≠ 0)
    (hs_nz2 : (((2 : K) * c₁ * c₂ * s * ((v₁ : K) * (v₁ : K))) + ((4 : K) * c₁ * c₂ * s * (v₁ : K)) + ((2 : K) * c₁ * c₂ * s) - (1 : K)) ≠ 0)
    (hs_nz3 : (((3 : K) * c₁ * c₂ * s * ((v₁ : K) * (v₁ : K))) + ((6 : K) * c₁ * c₂ * s * (v₁ : K)) + ((3 : K) * c₁ * c₂ * s) - (1 : K)) ≠ 0)
    (hs_nz4 : (((3 : K) * c₁ * c₂ * s * ((v₁ : K) * (v₁ : K))) + ((6 : K) * c₁ * c₂ * s * (v₁ : K)) + ((3 : K) * c₁ * c₂ * s) - (5 : K)) ≠ 0)
    (hs_nz5 : (((9 : K) * c₁ * c₂ * s * ((v₁ : K) * (v₁ : K))) + ((18 : K) * c₁ * c₂ * s * (v₁ : K)) + ((9 : K) * c₁ * c₂ * s) - (1 : K)) ≠ 0) :
    B1StepStgCond ⟨.XE (.TL), .XR, .XE (.TL), .XL, .XL, .XE (.TR), .XL, .XL, .XR, .XE (.TE 0), .XE (.TE 1), .XL, .XR, .XL, .XL, .XL⟩ (v₁) (v₁) (2 * v₁ + 2) c₁ c₂
      ⟨(-v₁ - 1), 0, (-v₁), 0⟩ ⟨(-v₁ - 1), 0, (-v₁), 0⟩ ⟨(-v₁ - 1), 0, (-v₁), 0⟩
      ⟨⟨4, 1, [s]⟩, ⟨2, 1, [(((-c₁ * s)) / ((2 : K)))]⟩, ⟨4, 0, [(((1 : K)) / (c₂))]⟩, ⟨3, 0, [(((-c₁)) / ((2 : K) * c₂))]⟩⟩
      ⟨⟨4, 1, [(1 : K)]⟩, ⟨3, 1, [(((-c₁)) / ((3 : K)))]⟩, ⟨4, 0, [(((2 : K)) / (c₂))]⟩, ⟨3, 0, [(((-(2 : K) * c₁)) / ((3 : K) * c₂))]⟩⟩
      ⟨⟨4, 1, [(2 : K)]⟩, ⟨3, 1, [(-c₁)]⟩, ⟨4, 0, [(((1 : K)) / (c₂))]⟩, ⟨3, 0, [(((-c₁)) / ((2 : K) * c₂))]⟩⟩
      ⟨(-2 * v₂ + v₃ - 2), (v₁ - 2 * v₂ + v₃ - 1), (-2 * v₂ + v₃ - 1), (v₁ - 2 * v₂ + v₃ - 1)⟩ ⟨(-2 * v₁ + 2 * v₂ - v₃), (v₁ + v₂ - v₃ + 2), (-2 * v₁ - 1), (v₁ - v₂)⟩ ⟨(-2 * v₁ + 2 * v₂ - v₃), (-v₁ + 2 * v₂ - v₃ + 1), (-2 * v₁ + v₂), (-v₁ + v₂)⟩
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
       ⟨3, 0, [c₂, ((v₁ : K) * c₁ * c₂ * s), ((((v₁ : K) * (v₁ : K) * c₁ * c₁ * c₂ * s * s - (v₁ : K) * c₁ * c₁ * c₂ * s * s)) / ((2 : K)))]⟩,
       ⟨1, 0, [(1 : K)]⟩,
       ⟨3, 0, [c₁, (-(v₁ : K) * c₁ * c₁ * s), ((((v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * s * s - (v₁ : K) * c₁ * c₁ * c₁ * s * s)) / ((2 : K)))]⟩,
       ⟨3, 0, [c₂, (-(v₁ : K) * c₁ * c₂ * s), ((((v₁ : K) * (v₁ : K) * c₁ * c₁ * c₂ * s * s - (v₁ : K) * c₁ * c₁ * c₂ * s * s)) / ((2 : K)))]⟩,
       ⟨2, 0, [(1 : K), (-(2 : K) * (v₁ : K) * c₁ * s - (2 : K) * c₁ * s)]⟩,
       ⟨2, 1, [((((2 : K) * c₁)) / (c₂)), (((-(2 : K) * (v₁ : K) * c₁ * c₁ * s - (2 : K) * c₁ * c₁ * s)) / (c₂))]⟩,
       ⟨1, 1, [(2 : K)]⟩,
       ⟨1, 2, [((((2 : K) * c₁)) / (c₂))]⟩,
       ⟨3, 1, [(((-c₁ * c₁ * s)) / (c₂ * c₂)), (((-(v₁ : K) * c₁ * c₁ * c₁ * s * s)) / (c₂ * c₂)), (((-(v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * s * s * s + (v₁ : K) * c₁ * c₁ * c₁ * c₁ * s * s * s)) / ((2 : K) * c₂ * c₂))]⟩,
       ⟨3, 1, [(((-c₁ * s)) / (c₂)), (((-(v₁ : K) * c₁ * c₁ * s * s)) / (c₂)), (((-(v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * s * s * s + (v₁ : K) * c₁ * c₁ * c₁ * s * s * s)) / ((2 : K) * c₂))]⟩,
       ⟨2, 0, [(((c₁ * c₁)) / ((3 : K) * c₂ * c₂)), (((-(2 : K) * (v₁ : K) * c₁ * c₁ * c₁ * s - (2 : K) * c₁ * c₁ * c₁ * s)) / ((3 : K) * c₂ * c₂))]⟩,
       ⟨3, 0, [(((-c₁ * c₁ * c₁)) / ((6 : K) * c₂ * c₂ * c₂)), ((((v₁ : K) * c₁ * c₁ * c₁ * c₁ * s + c₁ * c₁ * c₁ * c₁ * s)) / ((6 : K) * c₂ * c₂ * c₂)), (((-(v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s)) / ((12 : K) * c₂ * c₂ * c₂))]⟩,
       ⟨3, 0, [(((-c₁ * c₁)) / ((6 : K) * c₂ * c₂)), ((((v₁ : K) * c₁ * c₁ * c₁ * s + c₁ * c₁ * c₁ * s)) / ((2 : K) * c₂ * c₂)), (((-(v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * s * s - (v₁ : K) * c₁ * c₁ * c₁ * c₁ * s * s)) / ((4 : K) * c₂ * c₂))]⟩,
       ⟨2, 2, [(((-(v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - c₁ * c₁ * c₁ * c₁ * c₁ * s * s)) / ((3 : K) * c₂ * c₂ * c₂ * c₂)), (((-(v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s - (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s)) / ((6 : K) * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨2, 2, [(((c₁ * c₁ * c₁ * c₁ * c₁ * s)) / ((3 : K) * c₂ * c₂ * c₂ * c₂ * c₂)), (((-(v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (2 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s)) / ((3 : K) * c₂ * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨2, 3, [((((2 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s + (2 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s)) / ((3 : K) * c₂ * c₂ * c₂ * c₂ * c₂)), (((-(v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s - (3 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s - (2 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s)) / ((3 : K) * c₂ * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨2, 3, [((((v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s + c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s)) / ((3 : K) * c₂ * c₂ * c₂ * c₂ * c₂)), ((((v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s + (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s)) / ((6 : K) * c₂ * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 2, [(((c₁ * c₁ * c₁ * c₁ * s)) / ((3 : K) * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 2, [(((c₁ * c₁ * c₁ * c₁ * s)) / ((3 : K) * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨2, 1, [(-(2 : K) * (v₁ : K) * c₁ * s - (2 : K) * c₁ * s), (-(v₁ : K) * (v₁ : K) * c₁ * c₁ * s * s - (3 : K) * (v₁ : K) * c₁ * c₁ * s * s - (2 : K) * c₁ * c₁ * s * s)]⟩,
       ⟨2, 1, [(-(v₁ : K) * c₁ * s - c₁ * s), (((-(3 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * s * s - (7 : K) * (v₁ : K) * c₁ * c₁ * s * s - (4 : K) * c₁ * c₁ * s * s)) / ((2 : K)))]⟩,
       ⟨1, 0, [(((-c₂)) / (c₁))]⟩,
       ⟨2, -1, [(((-(1 : K))) / ((2 : K) * c₁ * s * ((v₁ : K) + (1 : K)))), ((((v₁ : K) + (2 : K))) / ((4 : K) * ((v₁ : K) + (1 : K))))]⟩,
       ⟨2, -1, [(((-(1 : K))) / (c₁ * s * ((v₁ : K) + (1 : K)))), ((((3 : K) * (v₁ : K) + (4 : K))) / ((2 : K) * ((v₁ : K) + (1 : K))))]⟩,
       ⟨1, 0, [(((-c₁)) / (c₂))]⟩,
       ⟨⟨2, 1, [(((-(1 : K))) / ((2 : K) * c₁ * ((v₁ : K) + (1 : K)))), ((((v₁ : K) * s + (2 : K) * s)) / ((4 : K) * ((v₁ : K) + (1 : K))))]⟩, ⟨2, 1, [(((1 : K)) / ((2 : K) * ((v₁ : K) + (1 : K)))), (((-(3 : K) * (v₁ : K) * c₁ * s - (4 : K) * c₁ * s)) / ((4 : K) * ((v₁ : K) + (1 : K))))]⟩, ⟨2, 0, [(((-(1 : K))) / (c₁ * c₂ * s * ((v₁ : K) + (1 : K)))), ((((v₁ : K) + (4 : K))) / ((2 : K) * c₂ * ((v₁ : K) + (1 : K))))]⟩, ⟨2, 0, [(((1 : K)) / (c₂ * s * ((v₁ : K) + (1 : K)))), (((-(3 : K) * (v₁ : K) * c₁ - (4 : K) * c₁)) / ((2 : K) * c₂ * ((v₁ : K) + (1 : K))))]⟩⟩,
       ⟨⟨1, 1, [(-(2 : K) * (v₁ : K) * c₁ * s - (2 : K) * c₁ * s)]⟩, ⟨1, 0, [(-(2 : K) * (v₁ : K) * c₁ * c₂ - (2 : K) * c₁ * c₂)]⟩, ⟨1, 1, [(((-c₁ * s)) / (c₂ * c₂))]⟩, ⟨1, 0, [(((-c₁)) / (c₂))]⟩⟩,
       ⟨⟨1, 1, [(-(v₁ : K) * c₁ * s - c₁ * s)]⟩, ⟨1, 1, [((((2 : K) * (v₁ : K) * c₁ * c₁ * s + (2 : K) * c₁ * c₁ * s)) / ((3 : K)))]⟩, ⟨1, 0, [(((1 : K)) / ((2 : K) * c₂))]⟩, ⟨1, 0, [(((-c₁)) / ((3 : K) * c₂))]⟩⟩⟩ := by
  dsimp (config := { zeta := true, beta := true, iota := true, proj := true }) only [B1StepStgCond]
  try generalize h__d1 : ((v₁ : K) + (1 : K)) = d__1 at *
  try generalize h__d2 : (((12 : K) * c₁ * c₂ * s * ((v₁ : K) * (v₁ : K))) + ((24 : K) * c₁ * c₂ * s * (v₁ : K)) + ((12 : K) * c₁ * c₂ * s) - (5 : K)) = d__2 at *
  try generalize h__d3 : (((2 : K) * c₁ * c₂ * s * ((v₁ : K) * (v₁ : K))) + ((4 : K) * c₁ * c₂ * s * (v₁ : K)) + ((2 : K) * c₁ * c₂ * s) - (1 : K)) = d__3 at *
  try generalize h__d4 : (((3 : K) * c₁ * c₂ * s * ((v₁ : K) * (v₁ : K))) + ((6 : K) * c₁ * c₂ * s * (v₁ : K)) + ((3 : K) * c₁ * c₂ * s) - (1 : K)) = d__4 at *
  try generalize h__d5 : (((3 : K) * c₁ * c₂ * s * ((v₁ : K) * (v₁ : K))) + ((6 : K) * c₁ * c₂ * s * (v₁ : K)) + ((3 : K) * c₁ * c₂ * s) - (5 : K)) = d__5 at *
  try generalize h__d6 : (((9 : K) * c₁ * c₂ * s * ((v₁ : K) * (v₁ : K))) + ((18 : K) * c₁ * c₂ * s * (v₁ : K)) + ((9 : K) * c₁ * c₂ * s) - (1 : K)) = d__6 at *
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
private theorem c2b_eq2_L1_cond {K : Type u} [Field K] [CharZero K]
    (v₁ v₂ v₃ : ℤ) {c₁ c₂ s : K}
    (hc1 : c₁ ≠ 0) (hc2 : c₂ ≠ 0) (hs : s ≠ 0)
    (hv1 : 0 ≤ v₁)
    (hv2 : v₂ = v₁)
    (hv3 : v₃ = 2 * v₁ + 2)
    (hv_nz1 : ((v₁ : K) + (1 : K)) ≠ 0)
    (hs_nz1 : (((12 : K) * c₁ * c₂ * s * ((v₁ : K) * (v₁ : K))) + ((24 : K) * c₁ * c₂ * s * (v₁ : K)) + ((12 : K) * c₁ * c₂ * s) - (5 : K)) ≠ 0)
    (hs_nz2 : (((2 : K) * c₁ * c₂ * s * ((v₁ : K) * (v₁ : K))) + ((4 : K) * c₁ * c₂ * s * (v₁ : K)) + ((2 : K) * c₁ * c₂ * s) - (1 : K)) ≠ 0)
    (hs_nz3 : (((3 : K) * c₁ * c₂ * s * ((v₁ : K) * (v₁ : K))) + ((6 : K) * c₁ * c₂ * s * (v₁ : K)) + ((3 : K) * c₁ * c₂ * s) - (1 : K)) ≠ 0)
    (hs_nz4 : (((3 : K) * c₁ * c₂ * s * ((v₁ : K) * (v₁ : K))) + ((6 : K) * c₁ * c₂ * s * (v₁ : K)) + ((3 : K) * c₁ * c₂ * s) - (5 : K)) ≠ 0)
    (hs_nz5 : (((9 : K) * c₁ * c₂ * s * ((v₁ : K) * (v₁ : K))) + ((18 : K) * c₁ * c₂ * s * (v₁ : K)) + ((9 : K) * c₁ * c₂ * s) - (1 : K)) ≠ 0) :
    B1StepStgCond ⟨.XE (.TL), .XR, .XE (.TL), .XL, .XL, .XE (.TR), .XL, .XL, .XE (.TL), .XL, .XR, .XL, .XR, .XL, .XE (.TE 1), .XL⟩ (v₁) (v₁) (2 * v₁ + 2) c₁ c₂
      ⟨(-2 * v₂ + v₃ - 2), (v₁ - 2 * v₂ + v₃ - 1), (-2 * v₂ + v₃ - 1), (v₁ - 2 * v₂ + v₃ - 1)⟩ ⟨(-v₁ - 1), 0, (-v₁), 0⟩ ⟨(-v₁ - 1), 0, (-v₁), 0⟩
      ⟨⟨2, 1, [(((-(1 : K))) / ((2 : K) * c₁ * ((v₁ : K) + (1 : K)))), ((((v₁ : K) * s + (2 : K) * s)) / ((4 : K) * ((v₁ : K) + (1 : K))))]⟩, ⟨2, 1, [(((1 : K)) / ((2 : K) * ((v₁ : K) + (1 : K)))), (((-(3 : K) * (v₁ : K) * c₁ * s - (4 : K) * c₁ * s)) / ((4 : K) * ((v₁ : K) + (1 : K))))]⟩, ⟨2, 0, [(((-(1 : K))) / (c₁ * c₂ * s * ((v₁ : K) + (1 : K)))), ((((v₁ : K) + (4 : K))) / ((2 : K) * c₂ * ((v₁ : K) + (1 : K))))]⟩, ⟨2, 0, [(((1 : K)) / (c₂ * s * ((v₁ : K) + (1 : K)))), (((-(3 : K) * (v₁ : K) * c₁ - (4 : K) * c₁)) / ((2 : K) * c₂ * ((v₁ : K) + (1 : K))))]⟩⟩
      ⟨⟨4, 1, [(1 : K)]⟩, ⟨2, 1, [(((-c₁)) / ((4 : K)))]⟩, ⟨4, 0, [(((3 : K)) / (c₂))]⟩, ⟨2, 0, [(((-(3 : K) * c₁)) / ((4 : K) * c₂))]⟩⟩
      ⟨⟨4, 1, [(3 : K)]⟩, ⟨2, 1, [(((-(3 : K) * c₁)) / ((2 : K)))]⟩, ⟨4, 0, [(((1 : K)) / (c₂))]⟩, ⟨2, 0, [(((-c₁)) / ((2 : K) * c₂))]⟩⟩
      ⟨(-v₁ - 2 * v₂ + 2 * v₃ - 3), (-2 * v₂ + 2 * v₃ - 2), (-v₁ - 2 * v₂ + 2 * v₃ - 2), (-2 * v₂ + 2 * v₃ - 2)⟩ ⟨(-v₃), (v₁ - v₃ + 1), (-v₁ - 2 * v₂ + v₃ - 2), (-2 * v₂ + v₃ - 2)⟩ ⟨(-v₃), (2 * v₂ - 2 * v₃ + 2), 1, (2 * v₂ - v₃ + 2)⟩
      ⟨⟨2, 1, [(((-(1 : K))) / ((2 : K) * c₁ * c₂ * s * ((v₁ : K) + (1 : K)) * ((v₁ : K) + (1 : K)))), ((((2 : K) * (v₁ : K) + (3 : K))) / ((2 : K) * c₂ * ((v₁ : K) + (1 : K)) * ((v₁ : K) + (1 : K))))]⟩,
       ⟨2, 1, [(((-(3 : K) * c₁)) / ((4 : K) * c₂))]⟩,
       ⟨2, 1, [(((-(3 : K) * c₁)) / ((2 : K) * c₂))]⟩,
       ⟨2, 2, [(((-(1 : K))) / ((2 : K) * c₁ * ((v₁ : K) + (1 : K)))), ((((v₁ : K) * s + (2 : K) * s)) / ((4 : K) * ((v₁ : K) + (1 : K))))]⟩,
       ⟨2, 1, [(((-(3 : K))) / (c₁ * c₂ * s * ((v₁ : K) + (1 : K)))), ((((6 : K) * (v₁ : K) + (33 : K))) / ((4 : K) * c₂ * ((v₁ : K) + (1 : K))))]⟩,
       ⟨2, 1, [(((3 : K)) / ((4 : K) * ((v₁ : K) + (1 : K)) * c₂ * c₂)), (((-(3 : K) * (v₁ : K) * c₁ * s - (6 : K) * c₁ * s)) / ((8 : K) * ((v₁ : K) + (1 : K)) * c₂ * c₂))]⟩,
       ⟨2, 0, [(((1 : K)) / (s * ((v₁ : K) + (1 : K)) * c₂ * c₂)), (((-(6 : K) * (v₁ : K) * c₁ - (11 : K) * c₁)) / ((4 : K) * ((v₁ : K) + (1 : K)) * c₂ * c₂))]⟩,
       ⟨2, 0, [((((3 : K) * c₁ * c₁)) / ((8 : K) * c₂ * c₂))]⟩,
       ⟨2, 3, [(((-(3 : K))) / ((2 : K) * c₁ * c₂ * s * ((v₁ : K) + (1 : K)) * ((v₁ : K) + (1 : K)))), ((((6 : K) * (v₁ : K) + (9 : K))) / ((2 : K) * c₂ * ((v₁ : K) + (1 : K)) * ((v₁ : K) + (1 : K))))]⟩,
       ⟨2, 1, [((((9 : K) * c₁ * c₁)) / ((8 : K) * s * ((v₁ : K) + (1 : K)) * c₂ * c₂ * c₂)), (((-(27 : K) * (v₁ : K) * c₁ * c₁ * c₁ - (36 : K) * c₁ * c₁ * c₁)) / ((16 : K) * ((v₁ : K) + (1 : K)) * c₂ * c₂ * c₂))]⟩,
       ⟨2, 2, [((((3 : K) * c₁ * c₁)) / ((16 : K) * ((v₁ : K) + (1 : K)) * c₂ * c₂)), (((-(9 : K) * (v₁ : K) * c₁ * c₁ * c₁ * s - (12 : K) * c₁ * c₁ * c₁ * s)) / ((32 : K) * ((v₁ : K) + (1 : K)) * c₂ * c₂))]⟩,
       ⟨2, 3, [(((-(9 : K) * c₁)) / ((16 : K) * c₂ * ((v₁ : K) + (1 : K)))), ((((9 : K) * (v₁ : K) * c₁ * c₁ * s + (18 : K) * c₁ * c₁ * s)) / ((32 : K) * c₂ * ((v₁ : K) + (1 : K))))]⟩,
       ⟨2, 2, [((((3 : K) * c₁)) / ((4 : K) * c₂ * s * ((v₁ : K) + (1 : K)))), (((-(18 : K) * (v₁ : K) * c₁ * c₁ - (15 : K) * c₁ * c₁)) / ((16 : K) * c₂ * ((v₁ : K) + (1 : K))))]⟩,
       ⟨2, 3, [(((-(9 : K) * c₁)) / ((16 : K) * s * ((v₁ : K) + (1 : K)) * ((v₁ : K) + (1 : K)) * c₂ * c₂ * c₂)), ((((18 : K) * (v₁ : K) * c₁ * c₁ + (27 : K) * c₁ * c₁)) / ((16 : K) * ((v₁ : K) + (1 : K)) * ((v₁ : K) + (1 : K)) * c₂ * c₂ * c₂))]⟩,
       ⟨2, 2, [(((1 : K)) / ((2 : K) * ((v₁ : K) + (1 : K)))), (((-(3 : K) * (v₁ : K) * c₁ * s - (4 : K) * c₁ * s)) / ((4 : K) * ((v₁ : K) + (1 : K))))]⟩,
       ⟨2, 1, [(((3 : K)) / (c₂ * s * ((v₁ : K) + (1 : K)))), (((-(9 : K) * (v₁ : K) * c₁ - (12 : K) * c₁)) / ((2 : K) * c₂ * ((v₁ : K) + (1 : K))))]⟩,
       ⟨2, -1, [((((4 : K) * (v₁ : K) * c₂ * c₂ + (4 : K) * c₂ * c₂)) / ((3 : K))), ((((2 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₂ * c₂ * s + (9 : K) * (v₁ : K) * c₁ * c₂ * c₂ * s + (7 : K) * c₁ * c₂ * c₂ * s)) / ((3 : K)))]⟩,
       ⟨2, 0, [((((3 : K) * (v₁ : K) * c₁ * c₁ * s + (3 : K) * c₁ * c₁ * s)) / ((8 : K))), ((((9 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * s * s + (21 : K) * (v₁ : K) * c₁ * c₁ * c₁ * s * s + (12 : K) * c₁ * c₁ * c₁ * s * s)) / ((16 : K)))]⟩,
       ⟨2, 0, [(1 : K), (((-(7 : K) * c₁ * s)) / ((4 : K)))]⟩,
       ⟨2, 0, [(1 : K), ((((3 : K) * c₁ * s)) / ((4 : K)))]⟩,
       ⟨2, 0, [(1 : K), (((-(3 : K) * c₁ * s)) / ((4 : K)))]⟩,
       ⟨2, 0, [c₁, (((-(7 : K) * (v₁ : K) * c₁ * c₁ * s)) / ((4 : K)))]⟩,
       ⟨1, 0, [c₂]⟩,
       ⟨1, 0, [(1 : K)]⟩,
       ⟨1, 0, [c₁]⟩,
       ⟨1, 0, [c₂]⟩,
       ⟨2, 0, [(1 : K), ((((3 : K) * (v₁ : K) * c₁ * s + (3 : K) * c₁ * s)) / ((2 : K)))]⟩,
       ⟨1, 0, [c₁]⟩,
       ⟨1, 0, [c₂]⟩,
       ⟨2, 0, [(1 : K), (((-(3 : K) * (v₁ : K) * c₁ * s - (3 : K) * c₁ * s)) / ((2 : K)))]⟩,
       ⟨2, 1, [(((-(3 : K))) / (c₂ * s * ((v₁ : K) + (1 : K)))), ((((27 : K) * (v₁ : K) * c₁ + (33 : K) * c₁)) / ((4 : K) * c₂ * ((v₁ : K) + (1 : K))))]⟩,
       ⟨1, 1, [(((-(3 : K))) / (c₁ * s * ((v₁ : K) + (1 : K))))]⟩,
       ⟨1, 2, [(((9 : K)) / (c₁ * c₂ * s * s * ((v₁ : K) + (1 : K)) * ((v₁ : K) + (1 : K))))]⟩,
       ⟨1, 1, [((((3 : K) * c₁)) / ((4 : K) * ((v₁ : K) + (1 : K)) * c₂ * c₂))]⟩,
       ⟨2, 0, [(1 : K), (((3 : K)) / ((4 : K) * c₂ * ((v₁ : K) + (1 : K))))]⟩,
       ⟨2, 0, [((((3 : K) * c₁ * c₁)) / ((8 : K) * c₂ * c₂)), (((-(9 : K) * (v₁ : K) * c₁ * c₁ * c₁ * s - (9 : K) * c₁ * c₁ * c₁ * s)) / ((16 : K) * c₂ * c₂))]⟩,
       ⟨1, 0, [((((3 : K) * c₁ * c₁)) / ((8 : K) * s * ((v₁ : K) + (1 : K)) * c₂ * c₂ * c₂))]⟩,
       ⟨2, 0, [((((3 : K) * c₁ * c₁)) / ((8 : K) * c₂ * c₂))]⟩,
       ⟨1, 1, [((((9 : K) * c₁ * c₁ * c₁)) / ((32 : K) * ((v₁ : K) + (1 : K)) * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 2, [((((27 : K) * c₁ * c₁ * c₁)) / ((32 : K) * s * ((v₁ : K) + (1 : K)) * ((v₁ : K) + (1 : K)) * c₂ * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 2, [((((27 : K) * c₁ * c₁ * c₁)) / ((32 : K) * s * ((v₁ : K) + (1 : K)) * ((v₁ : K) + (1 : K)) * c₂ * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 2, [((((27 : K) * c₁ * c₁ * c₁)) / ((32 : K) * s * ((v₁ : K) + (1 : K)) * ((v₁ : K) + (1 : K)) * c₂ * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 2, [(((-(81 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₂ * s - (162 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₂ * s - (81 : K) * c₁ * c₁ * c₁ * c₂ * s + (27 : K) * c₁ * c₁)) / ((32 : K) * s * ((v₁ : K) + (1 : K)) * ((v₁ : K) + (1 : K)) * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 2, [(((-(81 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₂ * s - (162 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₂ * s - (81 : K) * c₁ * c₁ * c₁ * c₂ * s + (27 : K) * c₁ * c₁)) / ((32 : K) * s * ((v₁ : K) + (1 : K)) * ((v₁ : K) + (1 : K)) * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 0, [(-(1 : K))]⟩,
       ⟨1, 0, [(-(1 : K))]⟩,
       ⟨1, 0, [((((3 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₂ * c₂ * s + (6 : K) * (v₁ : K) * c₁ * c₂ * c₂ * s + (3 : K) * c₁ * c₂ * c₂ * s - c₂)) / (c₁))]⟩,
       ⟨1, 0, [(-(1 : K))]⟩,
       ⟨1, 0, [(-(1 : K))]⟩,
       ⟨1, 0, [((c₁) / (c₂ * (((3 : K) * c₁ * c₂ * s * ((v₁ : K) * (v₁ : K))) + ((6 : K) * c₁ * c₂ * s * (v₁ : K)) + ((3 : K) * c₁ * c₂ * s) - (1 : K))))]⟩,
       ⟨⟨1, 2, [(((1 : K)) / ((2 : K) * c₁ * ((v₁ : K) + (1 : K))))]⟩, ⟨1, 2, [(((-(1 : K))) / ((2 : K) * ((v₁ : K) + (1 : K))))]⟩, ⟨1, 1, [(((3 : K)) / (c₁ * c₂ * s * ((v₁ : K) + (1 : K))))]⟩, ⟨1, 1, [(((-(3 : K))) / (c₂ * s * ((v₁ : K) + (1 : K))))]⟩⟩,
       ⟨⟨1, 0, [(-(1 : K))]⟩, ⟨1, -1, [(((-(4 : K) * (v₁ : K) * c₁ * c₂ - (4 : K) * c₁ * c₂)) / ((3 : K) * (((3 : K) * c₁ * c₂ * s * ((v₁ : K) * (v₁ : K))) + ((6 : K) * c₁ * c₂ * s * (v₁ : K)) + ((3 : K) * c₁ * c₂ * s) - (1 : K))))]⟩, ⟨1, 1, [(((3 : K)) / ((4 : K) * ((v₁ : K) + (1 : K)) * c₂ * c₂))]⟩, ⟨1, 0, [((c₁) / (c₂ * (((3 : K) * c₁ * c₂ * s * ((v₁ : K) * (v₁ : K))) + ((6 : K) * c₁ * c₂ * s * (v₁ : K)) + ((3 : K) * c₁ * c₂ * s) - (1 : K))))]⟩⟩,
       ⟨⟨1, 0, [(-(1 : K))]⟩, ⟨1, 0, [(((-(3 : K) * (v₁ : K) * c₁ * c₁ * s - (3 : K) * c₁ * c₁ * s)) / ((8 : K)))]⟩, ⟨1, 0, [((((3 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₂ * s + (6 : K) * (v₁ : K) * c₁ * c₂ * s + (3 : K) * c₁ * c₂ * s - (1 : K))) / (c₁ * c₂ * s * ((v₁ : K) + (1 : K))))]⟩, ⟨1, 0, [((((9 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₂ * s + (18 : K) * (v₁ : K) * c₁ * c₁ * c₂ * s + (9 : K) * c₁ * c₁ * c₂ * s - (3 : K) * c₁)) / ((8 : K) * c₂))]⟩⟩⟩ := by
  dsimp (config := { zeta := true, beta := true, iota := true, proj := true }) only [B1StepStgCond]
  try generalize h__d1 : ((v₁ : K) + (1 : K)) = d__1 at *
  try generalize h__d2 : (((12 : K) * c₁ * c₂ * s * ((v₁ : K) * (v₁ : K))) + ((24 : K) * c₁ * c₂ * s * (v₁ : K)) + ((12 : K) * c₁ * c₂ * s) - (5 : K)) = d__2 at *
  try generalize h__d3 : (((2 : K) * c₁ * c₂ * s * ((v₁ : K) * (v₁ : K))) + ((4 : K) * c₁ * c₂ * s * (v₁ : K)) + ((2 : K) * c₁ * c₂ * s) - (1 : K)) = d__3 at *
  try generalize h__d4 : (((3 : K) * c₁ * c₂ * s * ((v₁ : K) * (v₁ : K))) + ((6 : K) * c₁ * c₂ * s * (v₁ : K)) + ((3 : K) * c₁ * c₂ * s) - (1 : K)) = d__4 at *
  try generalize h__d5 : (((3 : K) * c₁ * c₂ * s * ((v₁ : K) * (v₁ : K))) + ((6 : K) * c₁ * c₂ * s * (v₁ : K)) + ((3 : K) * c₁ * c₂ * s) - (5 : K)) = d__5 at *
  try generalize h__d6 : (((9 : K) * c₁ * c₂ * s * ((v₁ : K) * (v₁ : K))) + ((18 : K) * c₁ * c₂ * s * (v₁ : K)) + ((9 : K) * c₁ * c₂ * s) - (1 : K)) = d__6 at *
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
      by b1_jp, ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (by norm_num : (1 : K) ≠ 0)⟩, by b1_jp,
      by b1_jp, by b1_jp, (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_zto, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-27 : K) ≠ 0)) hc1) hc1) hs_nz3) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (32 : K) ≠ 0)) hs) hv_nz1) hv_nz1) hc2) hc2) hc2) hc2))⟩, by b1_jp,
      (by b1_om), by b1_jp⟩,
     ⟨⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-27 : K) ≠ 0)) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (32 : K) ≠ 0)) hs) hv_nz1) hv_nz1) hc2) hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-27 : K) ≠ 0)) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (32 : K) ≠ 0)) hs) hv_nz1) hv_nz1) hc2) hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-27 : K) ≠ 0)) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (32 : K) ≠ 0)) hs) hv_nz1) hv_nz1) hc2) hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (by norm_num : (-1 : K) ≠ 0), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (by norm_num : (-1 : K) ≠ 0), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (hc2) hs_nz3) (hc1)), by b1_om, by b1_om, by b1_eq⟩,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp⟩⟩

set_option linter.unusedVariables false in
set_option maxHeartbeats 2400000 in
private theorem c2b_eq2_L2_cond {K : Type u} [Field K] [CharZero K]
    (v₁ v₂ v₃ : ℤ) {c₁ c₂ s : K}
    (hc1 : c₁ ≠ 0) (hc2 : c₂ ≠ 0) (hs : s ≠ 0)
    (hv1 : 0 ≤ v₁)
    (hv2 : v₂ = v₁)
    (hv3 : v₃ = 2 * v₁ + 2)
    (hv_nz1 : ((v₁ : K) + (1 : K)) ≠ 0)
    (hs_nz1 : (((12 : K) * c₁ * c₂ * s * ((v₁ : K) * (v₁ : K))) + ((24 : K) * c₁ * c₂ * s * (v₁ : K)) + ((12 : K) * c₁ * c₂ * s) - (5 : K)) ≠ 0)
    (hs_nz2 : (((2 : K) * c₁ * c₂ * s * ((v₁ : K) * (v₁ : K))) + ((4 : K) * c₁ * c₂ * s * (v₁ : K)) + ((2 : K) * c₁ * c₂ * s) - (1 : K)) ≠ 0)
    (hs_nz3 : (((3 : K) * c₁ * c₂ * s * ((v₁ : K) * (v₁ : K))) + ((6 : K) * c₁ * c₂ * s * (v₁ : K)) + ((3 : K) * c₁ * c₂ * s) - (1 : K)) ≠ 0)
    (hs_nz4 : (((3 : K) * c₁ * c₂ * s * ((v₁ : K) * (v₁ : K))) + ((6 : K) * c₁ * c₂ * s * (v₁ : K)) + ((3 : K) * c₁ * c₂ * s) - (5 : K)) ≠ 0)
    (hs_nz5 : (((9 : K) * c₁ * c₂ * s * ((v₁ : K) * (v₁ : K))) + ((18 : K) * c₁ * c₂ * s * (v₁ : K)) + ((9 : K) * c₁ * c₂ * s) - (1 : K)) ≠ 0) :
    B1StepStgCond ⟨.XE (.TL), .XR, .XE (.TL), .XL, .XL, .XE (.TR), .XL, .XR, .XR, .XE (.TE 0), .XR, .XL, .XR, .XL, .XE (.TR), .XL⟩ (v₁) (v₁) (2 * v₁ + 2) c₁ c₂
      ⟨(-2 * v₁ + 2 * v₂ - v₃), (v₁ + v₂ - v₃ + 2), (-2 * v₁ - 1), (v₁ - v₂)⟩ ⟨(-v₃), (v₁ - v₃ + 1), (-v₁ - 2 * v₂ + v₃ - 2), (-2 * v₂ + v₃ - 2)⟩ ⟨0, (v₁ + 1), 1, (v₁ + 1)⟩
      ⟨⟨1, 1, [(-(2 : K) * (v₁ : K) * c₁ * s - (2 : K) * c₁ * s)]⟩, ⟨1, 0, [(-(2 : K) * (v₁ : K) * c₁ * c₂ - (2 : K) * c₁ * c₂)]⟩, ⟨1, 1, [(((-c₁ * s)) / (c₂ * c₂))]⟩, ⟨1, 0, [(((-c₁)) / (c₂))]⟩⟩
      ⟨⟨1, 0, [(-(1 : K))]⟩, ⟨1, -1, [(((-(4 : K) * (v₁ : K) * c₁ * c₂ - (4 : K) * c₁ * c₂)) / ((3 : K) * (((3 : K) * c₁ * c₂ * s * ((v₁ : K) * (v₁ : K))) + ((6 : K) * c₁ * c₂ * s * (v₁ : K)) + ((3 : K) * c₁ * c₂ * s) - (1 : K))))]⟩, ⟨1, 1, [(((3 : K)) / ((4 : K) * ((v₁ : K) + (1 : K)) * c₂ * c₂))]⟩, ⟨1, 0, [((c₁) / (c₂ * (((3 : K) * c₁ * c₂ * s * ((v₁ : K) * (v₁ : K))) + ((6 : K) * c₁ * c₂ * s * (v₁ : K)) + ((3 : K) * c₁ * c₂ * s) - (1 : K))))]⟩⟩
      ⟨⟨4, 1, [(3 : K)]⟩, ⟨2, 1, [(-(3 : K) * c₁)]⟩, ⟨4, 0, [(((2 : K)) / (c₂))]⟩, ⟨2, 0, [(((-(2 : K) * c₁)) / (c₂))]⟩⟩
      ⟨(v₂ - v₃ + 1), (v₁ + v₂ - v₃ + 2), (-v₂ + v₃), (v₁ - v₂ + v₃)⟩ ⟨(-2 * v₁ + v₂ - v₃ - 1), (v₁ - v₃ + 1), (-2 * v₁ - 1), (v₁ - v₂)⟩ ⟨(-v₃), (-v₂ - 1), 1, (-v₂ + v₃ - 1)⟩
      ⟨⟨1, 1, [((((2 : K) * (v₁ : K) * c₁ * c₁ * s + (2 : K) * c₁ * c₁ * s)) / (c₂))]⟩,
       ⟨1, 0, [(((-c₁)) / (c₂ * (((3 : K) * c₁ * c₂ * s * ((v₁ : K) * (v₁ : K))) + ((6 : K) * c₁ * c₂ * s * (v₁ : K)) + ((3 : K) * c₁ * c₂ * s) - (1 : K))))]⟩,
       ⟨1, 1, [(((-(6 : K) * c₁)) / (c₂))]⟩,
       ⟨1, 1, [((2 : K) * (v₁ : K) * c₁ * s + (2 : K) * c₁ * s)]⟩,
       ⟨1, 2, [(((-(3 : K) * c₁ * s)) / (c₂ * c₂))]⟩,
       ⟨1, 2, [((((3 : K) * c₁ * c₁ * s)) / (c₂ * c₂ * c₂))]⟩,
       ⟨1, 0, [(((-(2 : K) * c₁)) / (c₂ * c₂))]⟩,
       ⟨1, 0, [(((-(2 : K) * c₁ * c₁)) / (c₂ * c₂ * (((3 : K) * c₁ * c₂ * s * ((v₁ : K) * (v₁ : K))) + ((6 : K) * c₁ * c₂ * s * (v₁ : K)) + ((3 : K) * c₁ * c₂ * s) - (1 : K))))]⟩,
       ⟨1, 2, [(((-(6 : K) * (v₁ : K) * c₁ * c₁ * s - (6 : K) * c₁ * c₁ * s)) / (c₂))]⟩,
       ⟨1, 1, [((((6 : K) * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂ * (((3 : K) * c₁ * c₂ * s * ((v₁ : K) * (v₁ : K))) + ((6 : K) * c₁ * c₂ * s * (v₁ : K)) + ((3 : K) * c₁ * c₂ * s) - (1 : K))))]⟩,
       ⟨1, 0, [(((-(4 : K) * (v₁ : K) * c₁ * c₁ * c₁ - (4 : K) * c₁ * c₁ * c₁)) / (c₂ * (((3 : K) * c₁ * c₂ * s * ((v₁ : K) * (v₁ : K))) + ((6 : K) * c₁ * c₂ * s * (v₁ : K)) + ((3 : K) * c₁ * c₂ * s) - (1 : K))))]⟩,
       ⟨1, 2, [(((-(6 : K) * (v₁ : K) * c₁ * c₁ * c₁ * s - (6 : K) * c₁ * c₁ * c₁ * s)) / (c₂ * (((3 : K) * c₁ * c₂ * s * ((v₁ : K) * (v₁ : K))) + ((6 : K) * c₁ * c₂ * s * (v₁ : K)) + ((3 : K) * c₁ * c₂ * s) - (1 : K))))]⟩,
       ⟨1, 0, [(((-(4 : K) * (v₁ : K) * c₁ * c₁ - (4 : K) * c₁ * c₁)) / ((((3 : K) * c₁ * c₂ * s * ((v₁ : K) * (v₁ : K))) + ((6 : K) * c₁ * c₂ * s * (v₁ : K)) + ((3 : K) * c₁ * c₂ * s) - (1 : K))))]⟩,
       ⟨1, 2, [((((12 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * s + (12 : K) * c₁ * c₁ * c₁ * c₁ * s)) / (c₂ * c₂ * c₂ * (((3 : K) * c₁ * c₂ * s * ((v₁ : K) * (v₁ : K))) + ((6 : K) * c₁ * c₂ * s * (v₁ : K)) + ((3 : K) * c₁ * c₂ * s) - (1 : K))))]⟩,
       ⟨1, 0, [((2 : K) * (v₁ : K) * c₁ * c₂ + (2 : K) * c₁ * c₂)]⟩,
       ⟨1, 1, [(((-(3 : K) * c₁)) / (c₂))]⟩,
       ⟨1, -2, [(((c₂ * c₂ * c₂)) / ((3 : K) * s * c₁ * c₁))]⟩,
       ⟨1, 0, [((c₁) / ((((3 : K) * c₁ * c₂ * s * ((v₁ : K) * (v₁ : K))) + ((6 : K) * c₁ * c₂ * s * (v₁ : K)) + ((3 : K) * c₁ * c₂ * s) - (1 : K))))]⟩,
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
       ⟨1, 1, [((2 : K) * (v₁ : K) * c₁ * s + (2 : K) * c₁ * s)]⟩,
       ⟨1, 2, [((((6 : K) * (v₁ : K) * c₁ * c₁ * s + (6 : K) * c₁ * c₁ * s)) / (c₂))]⟩,
       ⟨1, 2, [((((3 : K) * c₁ * c₁ * c₁ * s)) / (c₂ * c₂ * c₂))]⟩,
       ⟨1, 2, [((((3 : K) * c₁ * c₁ * s)) / (c₂ * c₂))]⟩,
       ⟨1, 0, [(((-(2 : K) * c₁ * c₁)) / (c₂ * c₂ * (((3 : K) * c₁ * c₂ * s * ((v₁ : K) * (v₁ : K))) + ((6 : K) * c₁ * c₂ * s * (v₁ : K)) + ((3 : K) * c₁ * c₂ * s) - (1 : K))))]⟩,
       ⟨1, 0, [((((4 : K) * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂ * (((3 : K) * c₁ * c₂ * s * ((v₁ : K) * (v₁ : K))) + ((6 : K) * c₁ * c₂ * s * (v₁ : K)) + ((3 : K) * c₁ * c₂ * s) - (1 : K))))]⟩,
       ⟨1, 0, [(((-(6 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * s - (12 : K) * (v₁ : K) * c₁ * c₁ * c₁ * s - (6 : K) * c₁ * c₁ * c₁ * s)) / (c₂ * (((3 : K) * c₁ * c₂ * s * ((v₁ : K) * (v₁ : K))) + ((6 : K) * c₁ * c₂ * s * (v₁ : K)) + ((3 : K) * c₁ * c₂ * s) - (1 : K))))]⟩,
       ⟨1, 2, [(((-(18 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (36 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (18 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s)) / (c₂ * c₂ * c₂ * c₂ * (((3 : K) * c₁ * c₂ * s * ((v₁ : K) * (v₁ : K))) + ((6 : K) * c₁ * c₂ * s * (v₁ : K)) + ((3 : K) * c₁ * c₂ * s) - (1 : K))))]⟩,
       ⟨1, 3, [((((18 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s)) / (c₂ * c₂ * c₂ * c₂ * c₂ * c₂ * (((3 : K) * c₁ * c₂ * s * ((v₁ : K) * (v₁ : K))) + ((6 : K) * c₁ * c₂ * s * (v₁ : K)) + ((3 : K) * c₁ * c₂ * s) - (1 : K))))]⟩,
       ⟨1, 4, [(((-(54 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s - (108 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s - (54 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s)) / (c₂ * c₂ * c₂ * c₂ * c₂ * c₂ * (((3 : K) * c₁ * c₂ * s * ((v₁ : K) * (v₁ : K))) + ((6 : K) * c₁ * c₂ * s * (v₁ : K)) + ((3 : K) * c₁ * c₂ * s) - (1 : K))))]⟩,
       ⟨1, 3, [((((54 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s + (108 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s + (54 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s)) / (c₂ * c₂ * c₂ * c₂ * c₂ * (((3 : K) * c₁ * c₂ * s * ((v₁ : K) * (v₁ : K))) + ((6 : K) * c₁ * c₂ * s * (v₁ : K)) + ((3 : K) * c₁ * c₂ * s) - (1 : K))))]⟩,
       ⟨1, 2, [((((18 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s + (36 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s + (18 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s)) / (c₂ * c₂ * c₂ * (((3 : K) * c₁ * c₂ * s * ((v₁ : K) * (v₁ : K))) + ((6 : K) * c₁ * c₂ * s * (v₁ : K)) + ((3 : K) * c₁ * c₂ * s) - (1 : K))))]⟩,
       ⟨1, 2, [((((18 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s + (36 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s + (18 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s)) / (c₂ * c₂ * c₂ * (((3 : K) * c₁ * c₂ * s * ((v₁ : K) * (v₁ : K))) + ((6 : K) * c₁ * c₂ * s * (v₁ : K)) + ((3 : K) * c₁ * c₂ * s) - (1 : K))))]⟩,
       ⟨1, 1, [((3 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * s * s + (6 : K) * (v₁ : K) * c₁ * c₁ * s * s + (3 : K) * c₁ * c₁ * s * s)]⟩,
       ⟨1, 0, [(-(3 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₂ * s - (6 : K) * (v₁ : K) * c₁ * c₂ * s - (3 : K) * c₁ * c₂ * s)]⟩,
       ⟨1, -1, [(((-(v₁ : K) * (v₁ : K) * c₂ * c₂ * c₂ * s - (2 : K) * (v₁ : K) * c₂ * c₂ * c₂ * s - c₂ * c₂ * c₂ * s)) / (c₁))]⟩,
       ⟨1, -1, [(((1 : K)) / ((3 : K) * c₁ * c₁ * s * s * ((v₁ : K) + (1 : K)) * ((v₁ : K) + (1 : K))))]⟩,
       ⟨1, 0, [(((-(1 : K))) / ((3 : K) * c₁ * c₂ * s * ((v₁ : K) + (1 : K)) * ((v₁ : K) + (1 : K))))]⟩,
       ⟨1, 1, [(((-c₁)) / (s * ((v₁ : K) + (1 : K)) * ((v₁ : K) + (1 : K)) * c₂ * c₂ * c₂))]⟩,
       ⟨⟨1, 0, [(((2 : K)) / ((3 : K) * c₁ * s * ((v₁ : K) + (1 : K))))]⟩, ⟨1, 0, [(((-(2 : K))) / ((3 : K) * s * ((v₁ : K) + (1 : K))))]⟩, ⟨1, 1, [(((-(1 : K))) / (c₁ * s * c₂ * c₂ * ((v₁ : K) + (1 : K)) * ((v₁ : K) + (1 : K))))]⟩, ⟨1, 1, [(((1 : K)) / (s * c₂ * c₂ * ((v₁ : K) + (1 : K)) * ((v₁ : K) + (1 : K))))]⟩⟩,
       ⟨⟨1, 1, [((3 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * s * s + (6 : K) * (v₁ : K) * c₁ * c₁ * s * s + (3 : K) * c₁ * c₁ * s * s)]⟩, ⟨1, 0, [(-c₁)]⟩, ⟨1, 2, [((((3 : K) * c₁ * c₁ * s)) / (c₂ * c₂ * c₂))]⟩, ⟨1, 1, [(((-c₁)) / (s * ((v₁ : K) + (1 : K)) * ((v₁ : K) + (1 : K)) * c₂ * c₂ * c₂))]⟩⟩,
       ⟨⟨1, 0, [(-(3 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₂ * s - (6 : K) * (v₁ : K) * c₁ * c₂ * s - (3 : K) * c₁ * c₂ * s)]⟩, ⟨1, 0, [(((-(3 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₂ * s - (6 : K) * (v₁ : K) * c₁ * c₁ * c₂ * s - (3 : K) * c₁ * c₁ * c₂ * s)) / ((((3 : K) * c₁ * c₂ * s * ((v₁ : K) * (v₁ : K))) + ((6 : K) * c₁ * c₂ * s * (v₁ : K)) + ((3 : K) * c₁ * c₂ * s) - (1 : K))))]⟩, ⟨1, -1, [((2 : K) * (v₁ : K) * (v₁ : K) * c₂ * s + (4 : K) * (v₁ : K) * c₂ * s + (2 : K) * c₂ * s)]⟩, ⟨1, -1, [((((2 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₂ * s + (4 : K) * (v₁ : K) * c₁ * c₂ * s + (2 : K) * c₁ * c₂ * s)) / ((((3 : K) * c₁ * c₂ * s * ((v₁ : K) * (v₁ : K))) + ((6 : K) * c₁ * c₂ * s * (v₁ : K)) + ((3 : K) * c₁ * c₂ * s) - (1 : K))))]⟩⟩⟩ := by
  dsimp (config := { zeta := true, beta := true, iota := true, proj := true }) only [B1StepStgCond]
  try generalize h__d1 : ((v₁ : K) + (1 : K)) = d__1 at *
  try generalize h__d2 : (((12 : K) * c₁ * c₂ * s * ((v₁ : K) * (v₁ : K))) + ((24 : K) * c₁ * c₂ * s * (v₁ : K)) + ((12 : K) * c₁ * c₂ * s) - (5 : K)) = d__2 at *
  try generalize h__d3 : (((2 : K) * c₁ * c₂ * s * ((v₁ : K) * (v₁ : K))) + ((4 : K) * c₁ * c₂ * s * (v₁ : K)) + ((2 : K) * c₁ * c₂ * s) - (1 : K)) = d__3 at *
  try generalize h__d4 : (((3 : K) * c₁ * c₂ * s * ((v₁ : K) * (v₁ : K))) + ((6 : K) * c₁ * c₂ * s * (v₁ : K)) + ((3 : K) * c₁ * c₂ * s) - (1 : K)) = d__4 at *
  try generalize h__d5 : (((3 : K) * c₁ * c₂ * s * ((v₁ : K) * (v₁ : K))) + ((6 : K) * c₁ * c₂ * s * (v₁ : K)) + ((3 : K) * c₁ * c₂ * s) - (5 : K)) = d__5 at *
  try generalize h__d6 : (((9 : K) * c₁ * c₂ * s * ((v₁ : K) * (v₁ : K))) + ((18 : K) * c₁ * c₂ * s * (v₁ : K)) + ((9 : K) * c₁ * c₂ * s) - (1 : K)) = d__6 at *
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
     ⟨⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (12 : K) ≠ 0)) hs) hv_nz1) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2) hs_nz3)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (12 : K) ≠ 0)) hs) hv_nz1) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2) hs_nz3)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (12 : K) ≠ 0)) hs) hv_nz1) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2) hs_nz3)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-6 : K) ≠ 0)) hs) hv_nz1) hc1) hc1) (hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-6 : K) ≠ 0)) hs) hv_nz1) hc1) hc1) (hc2)), by b1_om, by b1_om, by b1_eq⟩,
      by b1_jp,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-2 : K) ≠ 0)) hc1) hc1) (mul_ne_zero (mul_ne_zero (hc2) hc2) hs_nz3)), by b1_om, by b1_om, by b1_eq⟩⟩,
     ⟨by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev⟩,
     ⟨by b1_jp, (by b1_om), by b1_jp, by b1_jp,
      by b1_jp, (by b1_om), by b1_jp,
      by b1_jp, by b1_jp, ⟨by b1_om, by b1_om, by b1_om, by b1_zto, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-6 : K) ≠ 0)) hs) hv_nz1) hv_nz1) hc1) hc1) hc1) (mul_ne_zero (hc2) hs_nz3))⟩, by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (18 : K) ≠ 0)) hs) hs) hv_nz1) hv_nz1) hc1) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2) hs_nz3))⟩, by b1_jp,
      (by b1_om), by b1_jp⟩,
     ⟨⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-18 : K) ≠ 0)) hs) hc1) hc1) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2) hc2) hc2) hc2) hs_nz3)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-18 : K) ≠ 0)) hs) hc1) hc1) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2) hc2) hc2) hc2) hs_nz3)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-18 : K) ≠ 0)) hs) hc1) hc1) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2) hc2) hc2) hc2) hs_nz3)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (3 : K) ≠ 0)) hc1) hc1) hs) hs) hv_nz1) hv_nz1, by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-3 : K) ≠ 0)) hc1) hc2) hs) hv_nz1) hv_nz1, by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-1 : K) ≠ 0)) hs) hv_nz1) hv_nz1) hc2) hc2) hc2) (hc1)), by b1_om, by b1_om, by b1_eq⟩,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp⟩⟩

set_option linter.unusedVariables false in
set_option maxHeartbeats 2400000 in
private theorem c2b_eq2_L3_cond {K : Type u} [Field K] [CharZero K]
    (v₁ v₂ v₃ : ℤ) {c₁ c₂ s : K}
    (hc1 : c₁ ≠ 0) (hc2 : c₂ ≠ 0) (hs : s ≠ 0)
    (hv1 : 0 ≤ v₁)
    (hv2 : v₂ = v₁)
    (hv3 : v₃ = 2 * v₁ + 2)
    (hv_nz1 : ((v₁ : K) + (1 : K)) ≠ 0)
    (hs_nz1 : (((12 : K) * c₁ * c₂ * s * ((v₁ : K) * (v₁ : K))) + ((24 : K) * c₁ * c₂ * s * (v₁ : K)) + ((12 : K) * c₁ * c₂ * s) - (5 : K)) ≠ 0)
    (hs_nz2 : (((2 : K) * c₁ * c₂ * s * ((v₁ : K) * (v₁ : K))) + ((4 : K) * c₁ * c₂ * s * (v₁ : K)) + ((2 : K) * c₁ * c₂ * s) - (1 : K)) ≠ 0)
    (hs_nz3 : (((3 : K) * c₁ * c₂ * s * ((v₁ : K) * (v₁ : K))) + ((6 : K) * c₁ * c₂ * s * (v₁ : K)) + ((3 : K) * c₁ * c₂ * s) - (1 : K)) ≠ 0)
    (hs_nz4 : (((3 : K) * c₁ * c₂ * s * ((v₁ : K) * (v₁ : K))) + ((6 : K) * c₁ * c₂ * s * (v₁ : K)) + ((3 : K) * c₁ * c₂ * s) - (5 : K)) ≠ 0)
    (hs_nz5 : (((9 : K) * c₁ * c₂ * s * ((v₁ : K) * (v₁ : K))) + ((18 : K) * c₁ * c₂ * s * (v₁ : K)) + ((9 : K) * c₁ * c₂ * s) - (1 : K)) ≠ 0) :
    B1StepStgCond ⟨.XE (.TL), .XR, .XE (.TL), .XL, .XL, .XE (.TR), .XL, .XE (.TL), .XE (.TE 0), .XE (.TE 0), .XR, .XL, .XE (.TE 0), .XL, .XE (.TE 0), .XE (.TE 0)⟩ (v₁) (v₁) (2 * v₁ + 2) c₁ c₂
      ⟨(-2 * v₁ + 2 * v₂ - v₃), (-v₁ + 2 * v₂ - v₃ + 1), (-2 * v₁ + v₂), (-v₁ + v₂)⟩ ⟨(-v₃), (2 * v₂ - 2 * v₃ + 2), 1, (2 * v₂ - v₃ + 2)⟩ ⟨(-v₃), (-v₂ - 1), 1, (-v₂ + v₃ - 1)⟩
      ⟨⟨1, 1, [(-(v₁ : K) * c₁ * s - c₁ * s)]⟩, ⟨1, 1, [((((2 : K) * (v₁ : K) * c₁ * c₁ * s + (2 : K) * c₁ * c₁ * s)) / ((3 : K)))]⟩, ⟨1, 0, [(((1 : K)) / ((2 : K) * c₂))]⟩, ⟨1, 0, [(((-c₁)) / ((3 : K) * c₂))]⟩⟩
      ⟨⟨1, 0, [(-(1 : K))]⟩, ⟨1, 0, [(((-(3 : K) * (v₁ : K) * c₁ * c₁ * s - (3 : K) * c₁ * c₁ * s)) / ((8 : K)))]⟩, ⟨1, 0, [((((3 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₂ * s + (6 : K) * (v₁ : K) * c₁ * c₂ * s + (3 : K) * c₁ * c₂ * s - (1 : K))) / (c₁ * c₂ * s * ((v₁ : K) + (1 : K))))]⟩, ⟨1, 0, [((((9 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₂ * s + (18 : K) * (v₁ : K) * c₁ * c₁ * c₂ * s + (9 : K) * c₁ * c₁ * c₂ * s - (3 : K) * c₁)) / ((8 : K) * c₂))]⟩⟩
      ⟨⟨1, 0, [(-(3 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₂ * s - (6 : K) * (v₁ : K) * c₁ * c₂ * s - (3 : K) * c₁ * c₂ * s)]⟩, ⟨1, 0, [(((-(3 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₂ * s - (6 : K) * (v₁ : K) * c₁ * c₁ * c₂ * s - (3 : K) * c₁ * c₁ * c₂ * s)) / ((((3 : K) * c₁ * c₂ * s * ((v₁ : K) * (v₁ : K))) + ((6 : K) * c₁ * c₂ * s * (v₁ : K)) + ((3 : K) * c₁ * c₂ * s) - (1 : K))))]⟩, ⟨1, -1, [((2 : K) * (v₁ : K) * (v₁ : K) * c₂ * s + (4 : K) * (v₁ : K) * c₂ * s + (2 : K) * c₂ * s)]⟩, ⟨1, -1, [((((2 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₂ * s + (4 : K) * (v₁ : K) * c₁ * c₂ * s + (2 : K) * c₁ * c₂ * s)) / ((((3 : K) * c₁ * c₂ * s * ((v₁ : K) * (v₁ : K))) + ((6 : K) * c₁ * c₂ * s * (v₁ : K)) + ((3 : K) * c₁ * c₂ * s) - (1 : K))))]⟩⟩
      ⟨(-v₃), (-v₁ + 2 * v₂ - v₃ + 1), (-v₂), (-v₁ + v₂)⟩ ⟨(-2 * v₁ + 2 * v₂ - v₃), (-v₁ + 2 * v₂ - v₃ + 1), (-2 * v₁ + v₂), (-v₁ + v₂)⟩ ⟨(-v₃), (v₁ - v₃ + 1), 1, (v₁ + 1)⟩
      ⟨⟨1, 1, [((((v₁ : K) * c₁ * c₁ * s + c₁ * c₁ * s)) / ((3 : K) * c₂))]⟩,
       ⟨1, 0, [(((-(9 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₂ * s - (18 : K) * (v₁ : K) * c₁ * c₁ * c₂ * s - (9 : K) * c₁ * c₁ * c₂ * s + (3 : K) * c₁)) / ((8 : K) * c₂))]⟩,
       ⟨1, -1, [(((-(6 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₂ * c₂ * s * s - (24 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₂ * c₂ * s * s - (36 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₂ * c₂ * s * s - (24 : K) * (v₁ : K) * c₁ * c₁ * c₂ * c₂ * s * s - (6 : K) * c₁ * c₁ * c₂ * c₂ * s * s)) / ((((3 : K) * c₁ * c₂ * s * ((v₁ : K) * (v₁ : K))) + ((6 : K) * c₁ * c₂ * s * (v₁ : K)) + ((3 : K) * c₁ * c₂ * s) - (1 : K))))]⟩,
       ⟨1, 1, [((v₁ : K) * c₁ * s + c₁ * s)]⟩,
       ⟨1, 0, [(((-(3 : K) * (v₁ : K) * (v₁ : K) * c₁ * s - (6 : K) * (v₁ : K) * c₁ * s - (3 : K) * c₁ * s)) / ((2 : K)))]⟩,
       ⟨1, 0, [(-(2 : K) * (v₁ : K) * (v₁ : K) * c₁ * s - (4 : K) * (v₁ : K) * c₁ * s - (2 : K) * c₁ * s)]⟩,
       ⟨1, -1, [(((-(2 : K) * (v₁ : K) * (v₁ : K) * c₁ * s - (4 : K) * (v₁ : K) * c₁ * s - (2 : K) * c₁ * s)) / ((3 : K)))]⟩,
       ⟨1, -1, [((((3 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * s + (6 : K) * (v₁ : K) * c₁ * c₁ * s + (3 : K) * c₁ * c₁ * s)) / ((4 : K)))]⟩,
       ⟨1, 1, [((v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * s * s + (3 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * s * s + (3 : K) * (v₁ : K) * c₁ * c₁ * c₁ * s * s + c₁ * c₁ * c₁ * s * s)]⟩,
       ⟨1, -1, [((((3 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * s * s + (12 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * s * s + (18 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * s * s + (12 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * s * s + (3 : K) * c₁ * c₁ * c₁ * c₁ * s * s)) / ((4 : K)))]⟩,
       ⟨1, 0, [(((-(v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * s * s - (3 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * s * s - (3 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * s * s - c₁ * c₁ * c₁ * c₁ * s * s)) / ((2 : K)))]⟩,
       ⟨1, 1, [(((-(9 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * s * s - (27 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * s * s - (27 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * s * s - (9 : K) * c₁ * c₁ * c₁ * c₁ * s * s)) / ((8 : K)))]⟩,
       ⟨1, 0, [((((3 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * s * s + (9 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * s * s + (9 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * s * s + (3 : K) * c₁ * c₁ * c₁ * c₁ * s * s)) / ((8 : K)))]⟩,
       ⟨1, 0, [((((3 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s + (15 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s + (30 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s + (30 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s + (15 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s + (3 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s)) / ((4 : K)))]⟩,
       ⟨1, 1, [(((-(2 : K) * (v₁ : K) * c₁ * c₁ * s - (2 : K) * c₁ * c₁ * s)) / ((3 : K)))]⟩,
       ⟨1, 0, [((v₁ : K) * (v₁ : K) * c₁ * c₁ * s + (2 : K) * (v₁ : K) * c₁ * c₁ * s + c₁ * c₁ * s)]⟩,
       ⟨1, 0, [(((-(1 : K))) / ((2 : K) * c₁ * s * ((v₁ : K) + (1 : K)) * ((v₁ : K) + (1 : K))))]⟩,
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
       ⟨1, 0, [(((-(3 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * s - (6 : K) * (v₁ : K) * c₁ * c₁ * s - (3 : K) * c₁ * c₁ * s)) / ((2 : K)))]⟩,
       ⟨1, 0, [(((-(3 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₂ * s - (6 : K) * (v₁ : K) * c₁ * c₂ * s - (3 : K) * c₁ * c₂ * s)) / ((2 : K)))]⟩,
       ⟨1, 0, [((((3 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₂ * s * s + (12 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₂ * s * s + (18 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₂ * s * s + (12 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₂ * s * s + (3 : K) * c₁ * c₁ * c₁ * c₂ * s * s)) / ((2 : K)))]⟩,
       ⟨1, 0, [(-(2 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * s - (4 : K) * (v₁ : K) * c₁ * c₁ * s - (2 : K) * c₁ * c₁ * s)]⟩,
       ⟨1, 0, [(-(2 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₂ * s - (4 : K) * (v₁ : K) * c₁ * c₂ * s - (2 : K) * c₁ * c₂ * s + (1 : K))]⟩,
       ⟨1, -1, [((((3 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * s + (6 : K) * (v₁ : K) * c₁ * c₁ * s + (3 : K) * c₁ * c₁ * s)) / ((4 : K)))]⟩,
       ⟨1, -2, [(((-(v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₂ * s * s - (4 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₂ * s * s - (6 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₂ * s * s - (4 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₂ * s * s - c₁ * c₁ * c₁ * c₂ * s * s)) / ((2 : K)))]⟩,
       ⟨1, -1, [((((v₁ : K) * (v₁ : K) * c₁ * c₁ * s + (2 : K) * (v₁ : K) * c₁ * c₁ * s + c₁ * c₁ * s)) / ((12 : K)))]⟩,
       ⟨1, -1, [(((-(v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * s * s - (4 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * s * s - (6 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * s * s - (4 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * s * s - c₁ * c₁ * c₁ * c₁ * s * s)) / ((6 : K)))]⟩,
       ⟨1, -1, [(((-(3 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s - (18 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s - (45 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s - (60 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s - (45 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s - (18 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s - (3 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s)) / ((2 : K)))]⟩,
       ⟨1, -1, [((((9 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ * s * s * s * s + (72 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ * s * s * s * s + (252 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ * s * s * s * s - (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s + (504 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ * s * s * s * s - (6 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s + (630 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ * s * s * s * s - (15 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s + (504 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ * s * s * s * s - (20 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s + (252 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ * s * s * s * s - (15 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s + (72 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ * s * s * s * s - (6 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s + (9 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ * s * s * s * s - c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s)) / ((4 : K)))]⟩,
       ⟨1, -1, [(((-(v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s - (6 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s - (15 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s - (20 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s - (15 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s - (6 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s - c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s)) / ((6 : K)))]⟩,
       ⟨1, -1, [(((-(12 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ * s * s * s - (72 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ * s * s * s - (180 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ * s * s * s + (5 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * s * s - (240 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ * s * s * s + (20 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * s * s - (180 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ * s * s * s + (30 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * s * s - (72 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ * s * s * s + (20 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * s * s - (12 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ * s * s * s + (5 : K) * c₁ * c₁ * c₁ * c₁ * s * s)) / ((8 : K)))]⟩,
       ⟨1, -1, [(((-(3 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ * s * s * s - (18 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ * s * s * s - (45 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ * s * s * s + (5 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * s * s - (60 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ * s * s * s + (20 : K) * (v₁ : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * s * s - (45 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ * s * s * s + (30 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * s * s - (18 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ * s * s * s + (20 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * s * s - (3 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ * s * s * s + (5 : K) * c₁ * c₁ * c₁ * c₁ * s * s)) / ((8 : K)))]⟩,
       ⟨1, 0, [((((9 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₂ * s + (18 : K) * (v₁ : K) * c₁ * c₂ * s + (9 : K) * c₁ * c₂ * s - (1 : K))) / ((6 : K)))]⟩,
       ⟨1, 0, [(((-(1 : K))) / ((9 : K)))]⟩,
       ⟨1, 0, [(((-(3 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₂ * s - (6 : K) * (v₁ : K) * c₁ * c₂ * s - (3 : K) * c₁ * c₂ * s + (5 : K))) / ((12 : K) * s * c₁ * c₁ * ((v₁ : K) + (1 : K)) * ((v₁ : K) + (1 : K))))]⟩,
       ⟨1, 0, [(((6 : K)) / ((((9 : K) * c₁ * c₂ * s * ((v₁ : K) * (v₁ : K))) + ((18 : K) * c₁ * c₂ * s * (v₁ : K)) + ((9 : K) * c₁ * c₂ * s) - (1 : K))))]⟩,
       ⟨1, 0, [(-(9 : K))]⟩,
       ⟨1, 0, [(((-(12 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * s - (24 : K) * (v₁ : K) * c₁ * c₁ * s - (12 : K) * c₁ * c₁ * s)) / ((((3 : K) * c₁ * c₂ * s * ((v₁ : K) * (v₁ : K))) + ((6 : K) * c₁ * c₂ * s * (v₁ : K)) + ((3 : K) * c₁ * c₂ * s) - (5 : K))))]⟩,
       ⟨⟨1, 1, [((((6 : K) * (v₁ : K) * c₁ * s + (6 : K) * c₁ * s)) / ((((9 : K) * c₁ * c₂ * s * ((v₁ : K) * (v₁ : K))) + ((18 : K) * c₁ * c₂ * s * (v₁ : K)) + ((9 : K) * c₁ * c₂ * s) - (1 : K))))]⟩, ⟨1, 1, [((6 : K) * (v₁ : K) * c₁ * c₁ * s + (6 : K) * c₁ * c₁ * s)]⟩, ⟨1, 0, [(((-(9 : K) * (v₁ : K) * (v₁ : K) * c₁ * s - (18 : K) * (v₁ : K) * c₁ * s - (9 : K) * c₁ * s)) / ((((9 : K) * c₁ * c₂ * s * ((v₁ : K) * (v₁ : K))) + ((18 : K) * c₁ * c₂ * s * (v₁ : K)) + ((9 : K) * c₁ * c₂ * s) - (1 : K))))]⟩, ⟨1, 0, [(-(9 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * s - (18 : K) * (v₁ : K) * c₁ * c₁ * s - (9 : K) * c₁ * c₁ * s)]⟩⟩,
       ⟨⟨1, 0, [((((9 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₂ * s + (18 : K) * (v₁ : K) * c₁ * c₂ * s + (9 : K) * c₁ * c₂ * s - (1 : K))) / ((6 : K)))]⟩, ⟨1, 0, [((((9 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * c₂ * s + (18 : K) * (v₁ : K) * c₁ * c₁ * c₂ * s + (9 : K) * c₁ * c₁ * c₂ * s - c₁)) / ((((3 : K) * c₁ * c₂ * s * ((v₁ : K) * (v₁ : K))) + ((6 : K) * c₁ * c₂ * s * (v₁ : K)) + ((3 : K) * c₁ * c₂ * s) - (5 : K))))]⟩, ⟨1, 0, [(-(2 : K) * (v₁ : K) * (v₁ : K) * c₁ * s - (4 : K) * (v₁ : K) * c₁ * s - (2 : K) * c₁ * s)]⟩, ⟨1, 0, [(((-(12 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₁ * s - (24 : K) * (v₁ : K) * c₁ * c₁ * s - (12 : K) * c₁ * c₁ * s)) / ((((3 : K) * c₁ * c₂ * s * ((v₁ : K) * (v₁ : K))) + ((6 : K) * c₁ * c₂ * s * (v₁ : K)) + ((3 : K) * c₁ * c₂ * s) - (5 : K))))]⟩⟩,
       ⟨⟨1, 0, [(((-(1 : K))) / ((9 : K)))]⟩, ⟨1, 0, [((c₁) / ((8 : K)))]⟩, ⟨1, -1, [((((3 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₂ * s + (6 : K) * (v₁ : K) * c₁ * c₂ * s + (3 : K) * c₁ * c₂ * s - (5 : K))) / ((18 : K) * c₁))]⟩, ⟨1, -1, [(((-(3 : K) * (v₁ : K) * (v₁ : K) * c₁ * c₂ * s - (6 : K) * (v₁ : K) * c₁ * c₂ * s - (3 : K) * c₁ * c₂ * s + (5 : K))) / ((16 : K)))]⟩⟩⟩ := by
  dsimp (config := { zeta := true, beta := true, iota := true, proj := true }) only [B1StepStgCond]
  try generalize h__d1 : ((v₁ : K) + (1 : K)) = d__1 at *
  try generalize h__d2 : (((12 : K) * c₁ * c₂ * s * ((v₁ : K) * (v₁ : K))) + ((24 : K) * c₁ * c₂ * s * (v₁ : K)) + ((12 : K) * c₁ * c₂ * s) - (5 : K)) = d__2 at *
  try generalize h__d3 : (((2 : K) * c₁ * c₂ * s * ((v₁ : K) * (v₁ : K))) + ((4 : K) * c₁ * c₂ * s * (v₁ : K)) + ((2 : K) * c₁ * c₂ * s) - (1 : K)) = d__3 at *
  try generalize h__d4 : (((3 : K) * c₁ * c₂ * s * ((v₁ : K) * (v₁ : K))) + ((6 : K) * c₁ * c₂ * s * (v₁ : K)) + ((3 : K) * c₁ * c₂ * s) - (1 : K)) = d__4 at *
  try generalize h__d5 : (((3 : K) * c₁ * c₂ * s * ((v₁ : K) * (v₁ : K))) + ((6 : K) * c₁ * c₂ * s * (v₁ : K)) + ((3 : K) * c₁ * c₂ * s) - (5 : K)) = d__5 at *
  try generalize h__d6 : (((9 : K) * c₁ * c₂ * s * ((v₁ : K) * (v₁ : K))) + ((18 : K) * c₁ * c₂ * s * (v₁ : K)) + ((9 : K) * c₁ * c₂ * s) - (1 : K)) = d__6 at *
  refine ⟨⟨by omega, by omega, by omega, by omega, by omega, by omega,
      by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
      by omega, by omega, by omega, by omega⟩,
     ⟨by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-3 : K) ≠ 0)) hc1) hs) hv_nz1) hv_nz1) ((by norm_num : (2 : K) ≠ 0)))⟩, by b1_jp,
      (by b1_om), by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-2 : K) ≠ 0)) hc1) hs) hv_nz1) hv_nz1) ((by norm_num : (3 : K) ≠ 0)))⟩, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (3 : K) ≠ 0)) hs) hs) hv_nz1) hv_nz1) hv_nz1) hc1) hc1) hc1) hc1) ((by norm_num : (8 : K) ≠ 0)))⟩, by b1_jp,
      (by b1_om), by b1_jp⟩,
     ⟨⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (3 : K) ≠ 0)) hs) hs) hs) hc1) hc1) hc1) hc1) hc1) hv_nz1) hv_nz1) hv_nz1) hv_nz1) hv_nz1) ((by norm_num : (4 : K) ≠ 0))), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (3 : K) ≠ 0)) hs) hs) hs) hc1) hc1) hc1) hc1) hc1) hv_nz1) hv_nz1) hv_nz1) hv_nz1) hv_nz1) ((by norm_num : (4 : K) ≠ 0))), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (3 : K) ≠ 0)) hs) hs) hs) hc1) hc1) hc1) hc1) hc1) hv_nz1) hv_nz1) hv_nz1) hv_nz1) hv_nz1) ((by norm_num : (4 : K) ≠ 0))), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hs) hs) hc1) hc1) hc1) hv_nz1) hv_nz1) hv_nz1, by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hs) hs) hc1) hc1) hc1) hv_nz1) hv_nz1) hv_nz1, by b1_om, by b1_om, by b1_eq⟩,
      by b1_jp,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (3 : K) ≠ 0)) hs) hc1) hc1) hv_nz1) hv_nz1) ((by norm_num : (4 : K) ≠ 0))), by b1_om, by b1_om, by b1_eq⟩⟩,
     ⟨by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev⟩,
     ⟨by b1_jp, ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-3 : K) ≠ 0)) hc1) hc2) hs) hv_nz1) hv_nz1) ((by norm_num : (2 : K) ≠ 0)))⟩, by b1_jp, by b1_jp,
      by b1_jp, ⟨by b1_om, by b1_om, by b1_om, by b1_zto, by b1_nz_goal mul_ne_zero ((by norm_num : (-1 : K) ≠ 0)) hs_nz2⟩, by b1_jp,
      by b1_jp, by b1_jp, ⟨by b1_om, by b1_om, by b1_om, by b1_zto, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hs) hc1) hc1) hv_nz1) hv_nz1) ((by norm_num : (12 : K) ≠ 0)))⟩, by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_zto, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hv_nz1) hv_nz1) hv_nz1) hv_nz1) hv_nz1) hv_nz1) hs) hs) hs) hc1) hc1) hc1) hc1) hc1) hc1) hs_nz5) ((by norm_num : (4 : K) ≠ 0)))⟩, by b1_jp,
      (by b1_om), by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_zto, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-1 : K) ≠ 0)) hv_nz1) hv_nz1) hv_nz1) hv_nz1) hs) hs) hc1) hc1) hc1) hc1) hs_nz1) ((by norm_num : (8 : K) ≠ 0)))⟩, by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_zto, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-1 : K) ≠ 0)) hv_nz1) hv_nz1) hv_nz1) hv_nz1) hs) hs) hc1) hc1) hc1) hc1) hs_nz4) ((by norm_num : (8 : K) ≠ 0)))⟩, by b1_jp⟩,
     ⟨⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (3 : K) ≠ 0)) hs) hs) hs) hc1) hc1) hc1) hc1) hc1) hc1) hv_nz1) hv_nz1) hv_nz1) hv_nz1) hv_nz1) hv_nz1) ((by norm_num : (2 : K) ≠ 0))), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (3 : K) ≠ 0)) hs) hs) hs) hc1) hc1) hc1) hc1) hc1) hc1) hv_nz1) hv_nz1) hv_nz1) hv_nz1) hv_nz1) hv_nz1) ((by norm_num : (2 : K) ≠ 0))), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (3 : K) ≠ 0)) hs) hs) hs) hc1) hc1) hc1) hc1) hc1) hc1) hv_nz1) hv_nz1) hv_nz1) hv_nz1) hv_nz1) hv_nz1) ((by norm_num : (2 : K) ≠ 0))), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (hs_nz5) ((by norm_num : (6 : K) ≠ 0))), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero ((by norm_num : (-1 : K) ≠ 0)) ((by norm_num : (9 : K) ≠ 0))), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero ((by norm_num : (-1 : K) ≠ 0)) hs_nz4) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (12 : K) ≠ 0)) hs) hc1) hc1) hv_nz1) hv_nz1)), by b1_om, by b1_om, by b1_eq⟩,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp⟩⟩

set_option linter.unusedVariables false in
set_option maxHeartbeats 2400000 in
private theorem c2b_eq2_R0_cond {K : Type u} [Field K] [CharZero K]
    (v₁ v₂ v₃ : ℤ) {c₁ c₂ s : K}
    (hc1 : c₁ ≠ 0) (hc2 : c₂ ≠ 0) (hs : s ≠ 0)
    (hv1 : 0 ≤ v₁)
    (hv2 : v₂ = v₁)
    (hv3 : v₃ = 2 * v₁ + 2)
    (hv_nz1 : ((v₁ : K) + (1 : K)) ≠ 0)
    (hs_nz1 : (((12 : K) * c₁ * c₂ * s * ((v₁ : K) * (v₁ : K))) + ((24 : K) * c₁ * c₂ * s * (v₁ : K)) + ((12 : K) * c₁ * c₂ * s) - (5 : K)) ≠ 0)
    (hs_nz2 : (((2 : K) * c₁ * c₂ * s * ((v₁ : K) * (v₁ : K))) + ((4 : K) * c₁ * c₂ * s * (v₁ : K)) + ((2 : K) * c₁ * c₂ * s) - (1 : K)) ≠ 0)
    (hs_nz3 : (((3 : K) * c₁ * c₂ * s * ((v₁ : K) * (v₁ : K))) + ((6 : K) * c₁ * c₂ * s * (v₁ : K)) + ((3 : K) * c₁ * c₂ * s) - (1 : K)) ≠ 0)
    (hs_nz4 : (((3 : K) * c₁ * c₂ * s * ((v₁ : K) * (v₁ : K))) + ((6 : K) * c₁ * c₂ * s * (v₁ : K)) + ((3 : K) * c₁ * c₂ * s) - (5 : K)) ≠ 0)
    (hs_nz5 : (((9 : K) * c₁ * c₂ * s * ((v₁ : K) * (v₁ : K))) + ((18 : K) * c₁ * c₂ * s * (v₁ : K)) + ((9 : K) * c₁ * c₂ * s) - (1 : K)) ≠ 0) :
    B1StepStgCond ⟨.XE (.TL), .XR, .XE (.TL), .XL, .XL, .XE (.TR), .XL, .XE (.TL), .XE (.TL), .XE (.TE 1), .XR, .XL, .XR, .XL, .XE (.TL), .XL⟩ (v₁) (v₁) (2 * v₁ + 2) c₁ c₂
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
  try generalize h__d2 : (((12 : K) * c₁ * c₂ * s * ((v₁ : K) * (v₁ : K))) + ((24 : K) * c₁ * c₂ * s * (v₁ : K)) + ((12 : K) * c₁ * c₂ * s) - (5 : K)) = d__2 at *
  try generalize h__d3 : (((2 : K) * c₁ * c₂ * s * ((v₁ : K) * (v₁ : K))) + ((4 : K) * c₁ * c₂ * s * (v₁ : K)) + ((2 : K) * c₁ * c₂ * s) - (1 : K)) = d__3 at *
  try generalize h__d4 : (((3 : K) * c₁ * c₂ * s * ((v₁ : K) * (v₁ : K))) + ((6 : K) * c₁ * c₂ * s * (v₁ : K)) + ((3 : K) * c₁ * c₂ * s) - (1 : K)) = d__4 at *
  try generalize h__d5 : (((3 : K) * c₁ * c₂ * s * ((v₁ : K) * (v₁ : K))) + ((6 : K) * c₁ * c₂ * s * (v₁ : K)) + ((3 : K) * c₁ * c₂ * s) - (5 : K)) = d__5 at *
  try generalize h__d6 : (((9 : K) * c₁ * c₂ * s * ((v₁ : K) * (v₁ : K))) + ((18 : K) * c₁ * c₂ * s * (v₁ : K)) + ((9 : K) * c₁ * c₂ * s) - (1 : K)) = d__6 at *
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
     ⟨by b1_jp, ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (by norm_num : (3 : K) ≠ 0)⟩, by b1_jp, by b1_jp,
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
set_option maxHeartbeats 2400000 in
private theorem c2b_eq2_R1_cond {K : Type u} [Field K] [CharZero K]
    (v₁ v₂ v₃ : ℤ) {c₁ c₂ s : K}
    (hc1 : c₁ ≠ 0) (hc2 : c₂ ≠ 0) (hs : s ≠ 0)
    (hv1 : 0 ≤ v₁)
    (hv2 : v₂ = v₁)
    (hv3 : v₃ = 2 * v₁ + 2)
    (hv_nz1 : ((v₁ : K) + (1 : K)) ≠ 0)
    (hs_nz1 : (((12 : K) * c₁ * c₂ * s * ((v₁ : K) * (v₁ : K))) + ((24 : K) * c₁ * c₂ * s * (v₁ : K)) + ((12 : K) * c₁ * c₂ * s) - (5 : K)) ≠ 0)
    (hs_nz2 : (((2 : K) * c₁ * c₂ * s * ((v₁ : K) * (v₁ : K))) + ((4 : K) * c₁ * c₂ * s * (v₁ : K)) + ((2 : K) * c₁ * c₂ * s) - (1 : K)) ≠ 0)
    (hs_nz3 : (((3 : K) * c₁ * c₂ * s * ((v₁ : K) * (v₁ : K))) + ((6 : K) * c₁ * c₂ * s * (v₁ : K)) + ((3 : K) * c₁ * c₂ * s) - (1 : K)) ≠ 0)
    (hs_nz4 : (((3 : K) * c₁ * c₂ * s * ((v₁ : K) * (v₁ : K))) + ((6 : K) * c₁ * c₂ * s * (v₁ : K)) + ((3 : K) * c₁ * c₂ * s) - (5 : K)) ≠ 0)
    (hs_nz5 : (((9 : K) * c₁ * c₂ * s * ((v₁ : K) * (v₁ : K))) + ((18 : K) * c₁ * c₂ * s * (v₁ : K)) + ((9 : K) * c₁ * c₂ * s) - (1 : K)) ≠ 0) :
    B1StepStgCond ⟨.XE (.TL), .XR, .XE (.TL), .XL, .XL, .XE (.TR), .XL, .XL, .XE (.TE 0), .XE (.TE 0), .XR, .XL, .XE (.TR), .XL, .XE (.TE 0), .XE (.TL)⟩ (v₁) (v₁) (2 * v₁ + 2) c₁ c₂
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
  try generalize h__d2 : (((12 : K) * c₁ * c₂ * s * ((v₁ : K) * (v₁ : K))) + ((24 : K) * c₁ * c₂ * s * (v₁ : K)) + ((12 : K) * c₁ * c₂ * s) - (5 : K)) = d__2 at *
  try generalize h__d3 : (((2 : K) * c₁ * c₂ * s * ((v₁ : K) * (v₁ : K))) + ((4 : K) * c₁ * c₂ * s * (v₁ : K)) + ((2 : K) * c₁ * c₂ * s) - (1 : K)) = d__3 at *
  try generalize h__d4 : (((3 : K) * c₁ * c₂ * s * ((v₁ : K) * (v₁ : K))) + ((6 : K) * c₁ * c₂ * s * (v₁ : K)) + ((3 : K) * c₁ * c₂ * s) - (1 : K)) = d__4 at *
  try generalize h__d5 : (((3 : K) * c₁ * c₂ * s * ((v₁ : K) * (v₁ : K))) + ((6 : K) * c₁ * c₂ * s * (v₁ : K)) + ((3 : K) * c₁ * c₂ * s) - (5 : K)) = d__5 at *
  try generalize h__d6 : (((9 : K) * c₁ * c₂ * s * ((v₁ : K) * (v₁ : K))) + ((18 : K) * c₁ * c₂ * s * (v₁ : K)) + ((9 : K) * c₁ * c₂ * s) - (1 : K)) = d__6 at *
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
set_option maxHeartbeats 2400000 in
private theorem c2b_eq2_R2_cond {K : Type u} [Field K] [CharZero K]
    (v₁ v₂ v₃ : ℤ) {c₁ c₂ s : K}
    (hc1 : c₁ ≠ 0) (hc2 : c₂ ≠ 0) (hs : s ≠ 0)
    (hv1 : 0 ≤ v₁)
    (hv2 : v₂ = v₁)
    (hv3 : v₃ = 2 * v₁ + 2)
    (hv_nz1 : ((v₁ : K) + (1 : K)) ≠ 0)
    (hs_nz1 : (((12 : K) * c₁ * c₂ * s * ((v₁ : K) * (v₁ : K))) + ((24 : K) * c₁ * c₂ * s * (v₁ : K)) + ((12 : K) * c₁ * c₂ * s) - (5 : K)) ≠ 0)
    (hs_nz2 : (((2 : K) * c₁ * c₂ * s * ((v₁ : K) * (v₁ : K))) + ((4 : K) * c₁ * c₂ * s * (v₁ : K)) + ((2 : K) * c₁ * c₂ * s) - (1 : K)) ≠ 0)
    (hs_nz3 : (((3 : K) * c₁ * c₂ * s * ((v₁ : K) * (v₁ : K))) + ((6 : K) * c₁ * c₂ * s * (v₁ : K)) + ((3 : K) * c₁ * c₂ * s) - (1 : K)) ≠ 0)
    (hs_nz4 : (((3 : K) * c₁ * c₂ * s * ((v₁ : K) * (v₁ : K))) + ((6 : K) * c₁ * c₂ * s * (v₁ : K)) + ((3 : K) * c₁ * c₂ * s) - (5 : K)) ≠ 0)
    (hs_nz5 : (((9 : K) * c₁ * c₂ * s * ((v₁ : K) * (v₁ : K))) + ((18 : K) * c₁ * c₂ * s * (v₁ : K)) + ((9 : K) * c₁ * c₂ * s) - (1 : K)) ≠ 0) :
    B1StepStgCond ⟨.XE (.TL), .XR, .XE (.TL), .XL, .XL, .XE (.TR), .XL, .XL, .XR, .XE (.TE 0), .XE (.TR), .XL, .XE (.TR), .XL, .XL, .XL⟩ (v₁) (v₁) (2 * v₁ + 2) c₁ c₂
      ⟨(-v₁ - 1), 0, (-v₁), 0⟩ ⟨(-v₁ + v₂ - v₃), (v₂ - v₃ + 1), (-v₁), 0⟩ ⟨(-v₃), (v₁ - v₃ + 1), (-v₁), 0⟩
      ⟨⟨4, 1, [s]⟩, ⟨2, 1, [(((-c₁ * s)) / ((2 : K)))]⟩, ⟨4, 0, [(((1 : K)) / (c₂))]⟩, ⟨3, 0, [(((-c₁)) / ((2 : K) * c₂))]⟩⟩
      ⟨⟨1, 0, [(((-(1 : K))) / ((3 : K)))]⟩, ⟨1, 0, [((((4 : K) * c₁)) / ((17 : K)))]⟩, ⟨1, 0, [(((3 : K)) / ((4 : K) * c₂))]⟩, ⟨1, 0, [(((-(9 : K) * c₁)) / ((17 : K) * c₂))]⟩⟩
      ⟨⟨1, 1, [(-(4 : K) * (v₁ : K) * c₁ - (4 : K) * c₁)]⟩, ⟨1, 1, [((4 : K) * (v₁ : K) * c₁ * c₁ + (4 : K) * c₁ * c₁)]⟩, ⟨1, 1, [(((-(4 : K) * c₁)) / (c₂ * c₂))]⟩, ⟨1, 1, [((((4 : K) * c₁ * c₁)) / (c₂ * c₂))]⟩⟩
      ⟨(-v₁ - 1), (v₁ - v₂), (-v₂), (2 * v₁ - 2 * v₂)⟩ ⟨(-v₁ + v₂ - v₃), (2 * v₁ - v₃ + 2), (-2 * v₁ - 1), (v₁ - v₂)⟩ ⟨(-2 * v₁ + 2 * v₂ - v₃), (-v₁ + 2 * v₂ - v₃ + 1), (-2 * v₁ + v₂), (-v₁ + v₂)⟩
      ⟨⟨1, 1, [(((-c₁ * s)) / ((2 : K) * c₂))]⟩,
       ⟨1, 0, [((((3 : K) * c₁)) / ((17 : K) * c₂))]⟩,
       ⟨1, 2, [(((-(16 : K) * (v₁ : K) * c₁ * c₁ * c₁ - (16 : K) * c₁ * c₁ * c₁)) / (c₂ * c₂))]⟩,
       ⟨1, 1, [(((-s)) / ((3 : K)))]⟩,
       ⟨1, 1, [(((-(4 : K) * (v₁ : K) * c₁ - (4 : K) * c₁)) / (c₂))]⟩,
       ⟨1, 2, [((((3 : K) * c₁ * c₁ * s)) / (c₂ * c₂ * c₂))]⟩,
       ⟨1, 1, [((((2 : K) * c₁ * c₁)) / (c₂ * c₂ * c₂))]⟩,
       ⟨1, 1, [(((-(36 : K) * c₁ * c₁ * c₁)) / ((17 : K) * c₂ * c₂ * c₂))]⟩,
       ⟨1, 2, [(((-(2 : K) * (v₁ : K) * c₁ * c₁ * s - (2 : K) * c₁ * c₁ * s)) / ((3 : K) * c₂))]⟩,
       ⟨1, 2, [(((-(72 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (72 : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / ((17 : K) * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 2, [(((-(6 : K) * c₁ * c₁ * c₁ * c₁ * s)) / ((17 : K) * c₂ * c₂ * c₂))]⟩,
       ⟨1, 2, [((((12 : K) * (v₁ : K) * c₁ * c₁ * c₁ * s + (12 : K) * c₁ * c₁ * c₁ * s)) / ((17 : K) * c₂))]⟩,
       ⟨1, 1, [(((-(8 : K) * (v₁ : K) * c₁ * c₁ * c₁ - (8 : K) * c₁ * c₁ * c₁)) / ((17 : K) * c₂))]⟩,
       ⟨1, 3, [((((24 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s + (24 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s)) / ((17 : K) * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 1, [(((c₁ * s)) / ((6 : K)))]⟩,
       ⟨1, 1, [((((2 : K) * (v₁ : K) * c₁ * c₁ + (2 : K) * c₁ * c₁)) / (c₂))]⟩,
       ⟨1, -2, [(((c₂ * c₂ * c₂)) / ((3 : K) * s * c₁ * c₁))]⟩,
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
       ⟨1, 2, [((((3 : K) * c₁ * c₁ * c₁ * s)) / (c₂ * c₂ * c₂))]⟩,
       ⟨1, 2, [((((3 : K) * c₁ * c₁ * s)) / (c₂ * c₂))]⟩,
       ⟨1, 1, [(((-(36 : K) * c₁ * c₁ * c₁)) / ((17 : K) * c₂ * c₂ * c₂))]⟩,
       ⟨1, 2, [(((-(72 : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / ((17 : K) * c₂ * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 1, [(((-(2 : K) * c₁ * c₁ * c₁)) / ((17 : K) * c₂ * c₂ * c₂))]⟩,
       ⟨1, 3, [(((-(6 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s)) / ((17 : K) * c₂ * c₂ * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 4, [(((-(216 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s - (216 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s)) / ((17 : K) * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 4, [(((-(24 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s - (24 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s)) / ((17 : K) * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 4, [(((-(12 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s - (12 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s)) / ((17 : K) * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 4, [(((-(216 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s - (216 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s)) / ((17 : K) * c₂ * c₂ * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 4, [(((-(216 : K) * (v₁ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s - (216 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s)) / ((17 : K) * c₂ * c₂ * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 0, [(((-(1 : K))) / ((9 : K)))]⟩,
       ⟨1, 0, [(((-(1 : K))) / ((18 : K)))]⟩,
       ⟨1, 0, [(((-c₂)) / (c₁))]⟩,
       ⟨1, 0, [(-(9 : K))]⟩,
       ⟨1, 0, [(-(18 : K))]⟩,
       ⟨1, 0, [(((-c₁)) / (c₂))]⟩,
       ⟨⟨1, 1, [((3 : K) * s)]⟩, ⟨1, 1, [(-(3 : K) * c₁ * s)]⟩, ⟨1, 1, [((((36 : K) * (v₁ : K) * c₁ + (36 : K) * c₁)) / (c₂))]⟩, ⟨1, 1, [(((-(36 : K) * (v₁ : K) * c₁ * c₁ - (36 : K) * c₁ * c₁)) / (c₂))]⟩⟩,
       ⟨⟨1, 0, [(((-(1 : K))) / ((9 : K)))]⟩, ⟨1, -2, [(((c₂ * c₂)) / ((27 : K) * c₁ * s))]⟩, ⟨1, 2, [((((3 : K) * c₁ * c₁ * s)) / (c₂ * c₂ * c₂))]⟩, ⟨1, 0, [(((-c₁)) / (c₂))]⟩⟩,
       ⟨⟨1, 0, [(((-(1 : K))) / ((18 : K)))]⟩, ⟨1, 0, [((c₁) / ((17 : K)))]⟩, ⟨1, 1, [(((-(2 : K) * c₁)) / (c₂ * c₂))]⟩, ⟨1, 1, [((((36 : K) * c₁ * c₁)) / ((17 : K) * c₂ * c₂))]⟩⟩⟩ := by
  dsimp (config := { zeta := true, beta := true, iota := true, proj := true }) only [B1StepStgCond]
  try generalize h__d1 : ((v₁ : K) + (1 : K)) = d__1 at *
  try generalize h__d2 : (((12 : K) * c₁ * c₂ * s * ((v₁ : K) * (v₁ : K))) + ((24 : K) * c₁ * c₂ * s * (v₁ : K)) + ((12 : K) * c₁ * c₂ * s) - (5 : K)) = d__2 at *
  try generalize h__d3 : (((2 : K) * c₁ * c₂ * s * ((v₁ : K) * (v₁ : K))) + ((4 : K) * c₁ * c₂ * s * (v₁ : K)) + ((2 : K) * c₁ * c₂ * s) - (1 : K)) = d__3 at *
  try generalize h__d4 : (((3 : K) * c₁ * c₂ * s * ((v₁ : K) * (v₁ : K))) + ((6 : K) * c₁ * c₂ * s * (v₁ : K)) + ((3 : K) * c₁ * c₂ * s) - (1 : K)) = d__4 at *
  try generalize h__d5 : (((3 : K) * c₁ * c₂ * s * ((v₁ : K) * (v₁ : K))) + ((6 : K) * c₁ * c₂ * s * (v₁ : K)) + ((3 : K) * c₁ * c₂ * s) - (5 : K)) = d__5 at *
  try generalize h__d6 : (((9 : K) * c₁ * c₂ * s * ((v₁ : K) * (v₁ : K))) + ((18 : K) * c₁ * c₂ * s * (v₁ : K)) + ((9 : K) * c₁ * c₂ * s) - (1 : K)) = d__6 at *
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
     ⟨⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (24 : K) ≠ 0)) hs) hv_nz1) hc1) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (17 : K) ≠ 0)) hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (24 : K) ≠ 0)) hs) hv_nz1) hc1) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (17 : K) ≠ 0)) hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (24 : K) ≠ 0)) hs) hv_nz1) hc1) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (17 : K) ≠ 0)) hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-2 : K) ≠ 0)) hs) hv_nz1) hc1) hc1) (mul_ne_zero ((by norm_num : (3 : K) ≠ 0)) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-2 : K) ≠ 0)) hs) hv_nz1) hc1) hc1) (mul_ne_zero ((by norm_num : (3 : K) ≠ 0)) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      by b1_jp,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-36 : K) ≠ 0)) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (17 : K) ≠ 0)) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩⟩,
     ⟨by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev⟩,
     ⟨by b1_jp, (by b1_om), by b1_jp, by b1_jp,
      by b1_jp, (by b1_om), by b1_jp,
      by b1_jp, by b1_jp, ⟨by b1_om, by b1_om, by b1_om, by b1_zto, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-2 : K) ≠ 0)) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (17 : K) ≠ 0)) hc2) hc2) hc2))⟩, by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-6 : K) ≠ 0)) hs) hc1) hc1) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (17 : K) ≠ 0)) hc2) hc2) hc2) hc2) hc2) hc2))⟩, by b1_jp,
      (by b1_om), by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-24 : K) ≠ 0)) hs) hv_nz1) hc1) hc1) hc1) hc1) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (17 : K) ≠ 0)) hc2) hc2) hc2) hc2) hc2) hc2) hc2))⟩, by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp⟩,
     ⟨⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (216 : K) ≠ 0)) hs) hv_nz1) hc1) hc1) hc1) hc1) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (17 : K) ≠ 0)) hc2) hc2) hc2) hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (216 : K) ≠ 0)) hs) hv_nz1) hc1) hc1) hc1) hc1) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (17 : K) ≠ 0)) hc2) hc2) hc2) hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (216 : K) ≠ 0)) hs) hv_nz1) hc1) hc1) hc1) hc1) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (17 : K) ≠ 0)) hc2) hc2) hc2) hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero ((by norm_num : (-1 : K) ≠ 0)) ((by norm_num : (9 : K) ≠ 0))), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero ((by norm_num : (-1 : K) ≠ 0)) ((by norm_num : (18 : K) ≠ 0))), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero ((by norm_num : (-1 : K) ≠ 0)) hc2) (hc1)), by b1_om, by b1_om, by b1_eq⟩,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp⟩⟩

set_option linter.unusedVariables false in
set_option maxHeartbeats 2400000 in
private theorem c2b_eq2_R3_cond {K : Type u} [Field K] [CharZero K]
    (v₁ v₂ v₃ : ℤ) {c₁ c₂ s : K}
    (hc1 : c₁ ≠ 0) (hc2 : c₂ ≠ 0) (hs : s ≠ 0)
    (hv1 : 0 ≤ v₁)
    (hv2 : v₂ = v₁)
    (hv3 : v₃ = 2 * v₁ + 2)
    (hv_nz1 : ((v₁ : K) + (1 : K)) ≠ 0)
    (hs_nz1 : (((12 : K) * c₁ * c₂ * s * ((v₁ : K) * (v₁ : K))) + ((24 : K) * c₁ * c₂ * s * (v₁ : K)) + ((12 : K) * c₁ * c₂ * s) - (5 : K)) ≠ 0)
    (hs_nz2 : (((2 : K) * c₁ * c₂ * s * ((v₁ : K) * (v₁ : K))) + ((4 : K) * c₁ * c₂ * s * (v₁ : K)) + ((2 : K) * c₁ * c₂ * s) - (1 : K)) ≠ 0)
    (hs_nz3 : (((3 : K) * c₁ * c₂ * s * ((v₁ : K) * (v₁ : K))) + ((6 : K) * c₁ * c₂ * s * (v₁ : K)) + ((3 : K) * c₁ * c₂ * s) - (1 : K)) ≠ 0)
    (hs_nz4 : (((3 : K) * c₁ * c₂ * s * ((v₁ : K) * (v₁ : K))) + ((6 : K) * c₁ * c₂ * s * (v₁ : K)) + ((3 : K) * c₁ * c₂ * s) - (5 : K)) ≠ 0)
    (hs_nz5 : (((9 : K) * c₁ * c₂ * s * ((v₁ : K) * (v₁ : K))) + ((18 : K) * c₁ * c₂ * s * (v₁ : K)) + ((9 : K) * c₁ * c₂ * s) - (1 : K)) ≠ 0) :
    B1StepStgCond ⟨.XE (.TL), .XR, .XE (.TL), .XL, .XL, .XE (.TR), .XL, .XL, .XL, .XE (.TE 0), .XR, .XL, .XR, .XL, .XE (.TE 0), .XL⟩ (v₁) (v₁) (2 * v₁ + 2) c₁ c₂
      ⟨(-v₁ - 1), (v₁ - v₂), (-v₂), (2 * v₁ - 2 * v₂)⟩ ⟨(-v₁ - v₂ + v₃ - 2), (-v₁ + v₃ - 1), (-v₂), 0⟩ ⟨(-2 * v₁ + v₃ - 2), (-v₁ + v₃ - 1), (-v₁ + v₃), v₃⟩
      ⟨⟨1, 1, [((3 : K) * s)]⟩, ⟨1, 1, [(-(3 : K) * c₁ * s)]⟩, ⟨1, 1, [((((36 : K) * (v₁ : K) * c₁ + (36 : K) * c₁)) / (c₂))]⟩, ⟨1, 1, [(((-(36 : K) * (v₁ : K) * c₁ * c₁ - (36 : K) * c₁ * c₁)) / (c₂))]⟩⟩
      ⟨⟨1, 2, [(-(3 : K))]⟩, ⟨1, 2, [((3 : K) * c₁)]⟩, ⟨1, 1, [((((12 : K) * (v₁ : K) * c₁ + (12 : K) * c₁)) / (c₂))]⟩, ⟨1, 1, [(((-(12 : K) * (v₁ : K) * c₁ * c₁ - (12 : K) * c₁ * c₁)) / (c₂))]⟩⟩
      ⟨⟨1, 1, [(((-(3 : K))) / ((2 : K) * c₁ * ((v₁ : K) + (1 : K))))]⟩, ⟨1, 1, [(((3 : K)) / ((2 : K) * ((v₁ : K) + (1 : K))))]⟩, ⟨1, 0, [(((-(3 : K))) / ((4 : K) * c₁ * c₂ * ((v₁ : K) + (1 : K))))]⟩, ⟨1, 0, [(((3 : K)) / ((4 : K) * c₂ * ((v₁ : K) + (1 : K))))]⟩⟩
      ⟨(-v₁ - 2 * v₂ + 2 * v₃ - 3), (-2 * v₂ + 2 * v₃ - 2), (-v₁ - 2 * v₂ + 2 * v₃ - 2), (-2 * v₂ + 2 * v₃ - 2)⟩ ⟨(-v₁ + v₂ - v₃), (v₂ - v₃ + 1), (-v₁ - v₂ + v₃ - 1), (-v₂ + v₃ - 1)⟩ ⟨(-v₃), (-v₁ + 2 * v₂ - v₃ + 1), (v₁ - v₂ + 1), (v₂ + 1)⟩
      ⟨⟨1, 2, [(((-(108 : K) * (v₁ : K) * c₁ * c₁ * s - (108 : K) * c₁ * c₁ * s)) / (c₂))]⟩,
       ⟨1, 3, [((((36 : K) * (v₁ : K) * c₁ * c₁ + (36 : K) * c₁ * c₁)) / (c₂))]⟩,
       ⟨1, 1, [(((-(9 : K))) / ((8 : K) * c₁ * c₂ * ((v₁ : K) + (1 : K)) * ((v₁ : K) + (1 : K))))]⟩,
       ⟨1, 3, [(-(9 : K) * s)]⟩,
       ⟨1, 2, [(((-(54 : K))) / (c₂))]⟩,
       ⟨1, 2, [((((27 : K) * c₁ * s)) / (c₂ * c₂))]⟩,
       ⟨1, 1, [((((27 : K) * c₁)) / (c₂ * c₂))]⟩,
       ⟨1, 1, [(((-(9 : K) * c₁ * c₁)) / (c₂ * c₂))]⟩,
       ⟨1, 5, [(((-(486 : K) * c₁ * s)) / (c₂))]⟩,
       ⟨1, 3, [(((-(486 : K) * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂))]⟩,
       ⟨1, 4, [(((-(81 : K) * c₁ * c₁ * c₁ * s)) / (c₂ * c₂))]⟩,
       ⟨1, 5, [((((162 : K) * c₁ * c₁ * s)) / (c₂))]⟩,
       ⟨1, 4, [(((-(162 : K) * c₁ * c₁)) / (c₂))]⟩,
       ⟨1, 6, [((((4374 : K) * c₁ * c₁ * c₁ * s)) / (c₂ * c₂ * c₂))]⟩,
       ⟨1, 3, [((9 : K) * c₁ * s)]⟩,
       ⟨1, 2, [((((54 : K) * c₁)) / (c₂))]⟩,
       ⟨1, -2, [(((c₂ * c₂)) / ((27 : K) * c₁ * s))]⟩,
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
       ⟨1, 2, [((((27 : K) * c₁ * c₁ * s)) / (c₂ * c₂))]⟩,
       ⟨1, 0, [(1 : K)]⟩,
       ⟨1, 1, [(((-(9 : K) * c₁ * c₁)) / (c₂ * c₂))]⟩,
       ⟨1, 2, [(((-(243 : K) * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂))]⟩,
       ⟨1, 1, [((((18 : K) * c₁ * c₁)) / (c₂ * c₂))]⟩,
       ⟨1, 3, [((((486 : K) * c₁ * c₁ * c₁ * c₁ * s)) / (c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 5, [(((-(13122 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s)) / (c₂ * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 5, [((((26244 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s)) / (c₂ * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 5, [((((26244 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s)) / (c₂ * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 3, [(((-(1458 : K) * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂))]⟩,
       ⟨1, 3, [(((-(1458 : K) * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂))]⟩,
       ⟨1, 0, [(2 : K)]⟩,
       ⟨1, 0, [(2 : K)]⟩,
       ⟨1, -2, [(((-c₂ * c₂)) / ((9 : K) * s * c₁ * c₁))]⟩,
       ⟨1, 0, [(((1 : K)) / ((2 : K)))]⟩,
       ⟨1, 0, [(((1 : K)) / ((2 : K)))]⟩,
       ⟨1, 2, [(((-(9 : K) * c₁ * c₁ * s)) / (c₂ * c₂))]⟩,
       ⟨⟨1, 3, [(((-(9 : K) * s)) / ((2 : K)))]⟩, ⟨1, 3, [((((9 : K) * c₁ * s)) / ((2 : K)))]⟩, ⟨1, 2, [(((-(27 : K))) / (c₂))]⟩, ⟨1, 2, [((((27 : K) * c₁)) / (c₂))]⟩⟩,
       ⟨⟨1, 0, [(2 : K)]⟩, ⟨1, 0, [(((-(2 : K) * c₁)) / ((3 : K)))]⟩, ⟨1, 2, [((((27 : K) * c₁ * s)) / (c₂ * c₂))]⟩, ⟨1, 2, [(((-(9 : K) * c₁ * c₁ * s)) / (c₂ * c₂))]⟩⟩,
       ⟨⟨1, 0, [(2 : K)]⟩, ⟨1, 0, [(((-(2 : K) * c₁)) / ((3 : K)))]⟩, ⟨1, -1, [(((-(3 : K))) / (c₁ * s))]⟩, ⟨1, -1, [(((1 : K)) / (s))]⟩⟩⟩ := by
  dsimp (config := { zeta := true, beta := true, iota := true, proj := true }) only [B1StepStgCond]
  try generalize h__d1 : ((v₁ : K) + (1 : K)) = d__1 at *
  try generalize h__d2 : (((12 : K) * c₁ * c₂ * s * ((v₁ : K) * (v₁ : K))) + ((24 : K) * c₁ * c₂ * s * (v₁ : K)) + ((12 : K) * c₁ * c₂ * s) - (5 : K)) = d__2 at *
  try generalize h__d3 : (((2 : K) * c₁ * c₂ * s * ((v₁ : K) * (v₁ : K))) + ((4 : K) * c₁ * c₂ * s * (v₁ : K)) + ((2 : K) * c₁ * c₂ * s) - (1 : K)) = d__3 at *
  try generalize h__d4 : (((3 : K) * c₁ * c₂ * s * ((v₁ : K) * (v₁ : K))) + ((6 : K) * c₁ * c₂ * s * (v₁ : K)) + ((3 : K) * c₁ * c₂ * s) - (1 : K)) = d__4 at *
  try generalize h__d5 : (((3 : K) * c₁ * c₂ * s * ((v₁ : K) * (v₁ : K))) + ((6 : K) * c₁ * c₂ * s * (v₁ : K)) + ((3 : K) * c₁ * c₂ * s) - (5 : K)) = d__5 at *
  try generalize h__d6 : (((9 : K) * c₁ * c₂ * s * ((v₁ : K) * (v₁ : K))) + ((18 : K) * c₁ * c₂ * s * (v₁ : K)) + ((9 : K) * c₁ * c₂ * s) - (1 : K)) = d__6 at *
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
     ⟨⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (4374 : K) ≠ 0)) hs) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (4374 : K) ≠ 0)) hs) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (4374 : K) ≠ 0)) hs) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-486 : K) ≠ 0)) hc1) hs) (hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-486 : K) ≠ 0)) hc1) hs) (hc2)), by b1_om, by b1_om, by b1_eq⟩,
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
     ⟨⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (13122 : K) ≠ 0)) hs) hc1) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (13122 : K) ≠ 0)) hs) hc1) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (13122 : K) ≠ 0)) hs) hc1) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (by norm_num : (2 : K) ≠ 0), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (by norm_num : (2 : K) ≠ 0), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-1 : K) ≠ 0)) hc2) hc2) (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (9 : K) ≠ 0)) hs) hc1) hc1)), by b1_om, by b1_om, by b1_eq⟩,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp⟩⟩

set_option maxHeartbeats 1600000 in
theorem classB1_c2b_eq2_norm {K : Type u} [Field K] [CharZero K]
    {F₀ F₁ F₂ F₃ : RatFunc K} {v₁ v₂ v₃ : ℤ} {c₁ c₂ : K}
    (hc1 : c₁ ≠ 0) (hc2 : c₂ ≠ 0)
    (hF₀ : HasOrdVal F₀ 0 1) (hF₁ : HasOrdVal F₁ v₁ c₁)
    (hF₂ : HasOrdVal F₂ v₂ c₂) (hF₃ : HasOrdVal F₃ v₃ 1)
    (hv1 : 0 ≤ v₁) (hv2 : v₂ = v₁) (hv3 : v₃ = 2 * v₁ + 2) :
    B1NormGoal F₀ F₁ F₂ F₃ := by
  rw [hv2] at hF₂
  rw [hv3] at hF₃
  have hv_nz1 : ((v₁ : K) + (1 : K)) ≠ 0 := by
    have heq : ((v₁ : K) + (1 : K)) = (((v₁ + (1 : ℤ)) : ℤ) : K) := by push_cast; ring
    rw [heq]; exact Int.cast_ne_zero.mpr (by omega)
  let sP0 : Polynomial K := polyOfList [(-5 : K), (((12 : K) * c₁ * c₂ * ((v₁ : K) * (v₁ : K))) + ((24 : K) * c₁ * c₂ * (v₁ : K)) + ((12 : K) * c₁ * c₂))]
  let sP1 : Polynomial K := polyOfList [(-1 : K), (((2 : K) * c₁ * c₂ * ((v₁ : K) * (v₁ : K))) + ((4 : K) * c₁ * c₂ * (v₁ : K)) + ((2 : K) * c₁ * c₂))]
  let sP2 : Polynomial K := polyOfList [(-1 : K), (((3 : K) * c₁ * c₂ * ((v₁ : K) * (v₁ : K))) + ((6 : K) * c₁ * c₂ * (v₁ : K)) + ((3 : K) * c₁ * c₂))]
  let sP3 : Polynomial K := polyOfList [(-5 : K), (((3 : K) * c₁ * c₂ * ((v₁ : K) * (v₁ : K))) + ((6 : K) * c₁ * c₂ * (v₁ : K)) + ((3 : K) * c₁ * c₂))]
  let sP4 : Polynomial K := polyOfList [(-1 : K), (((9 : K) * c₁ * c₂ * ((v₁ : K) * (v₁ : K))) + ((18 : K) * c₁ * c₂ * (v₁ : K)) + ((9 : K) * c₁ * c₂))]
  obtain ⟨s, hs, hs_all⟩ := exists_ne_zero_eval_ne_zero [sP0, sP1, sP2, sP3, sP4] (by
    intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl
    · exact poly_ne_zero_of_coeff 0 (by rw [polyOfList_coeff]; dsimp [listCoeff, List.getD]; exact (by norm_num : (-5 : K) ≠ 0))
    · exact poly_ne_zero_of_coeff 0 (by rw [polyOfList_coeff]; dsimp [listCoeff, List.getD]; exact (by norm_num : (-1 : K) ≠ 0))
    · exact poly_ne_zero_of_coeff 0 (by rw [polyOfList_coeff]; dsimp [listCoeff, List.getD]; exact (by norm_num : (-1 : K) ≠ 0))
    · exact poly_ne_zero_of_coeff 0 (by rw [polyOfList_coeff]; dsimp [listCoeff, List.getD]; exact (by norm_num : (-5 : K) ≠ 0))
    · exact poly_ne_zero_of_coeff 0 (by rw [polyOfList_coeff]; dsimp [listCoeff, List.getD]; exact (by norm_num : (-1 : K) ≠ 0))
  )
  have hs_nz1 : (((12 : K) * c₁ * c₂ * s * ((v₁ : K) * (v₁ : K))) + ((24 : K) * c₁ * c₂ * s * (v₁ : K)) + ((12 : K) * c₁ * c₂ * s) - (5 : K)) ≠ 0 := by
    have hev := hs_all sP0 (by simp)
    convert hev using 1; simp only [sP0, polyOfList, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_zero]; ring
  have hs_nz2 : (((2 : K) * c₁ * c₂ * s * ((v₁ : K) * (v₁ : K))) + ((4 : K) * c₁ * c₂ * s * (v₁ : K)) + ((2 : K) * c₁ * c₂ * s) - (1 : K)) ≠ 0 := by
    have hev := hs_all sP1 (by simp)
    convert hev using 1; simp only [sP1, polyOfList, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_zero]; ring
  have hs_nz3 : (((3 : K) * c₁ * c₂ * s * ((v₁ : K) * (v₁ : K))) + ((6 : K) * c₁ * c₂ * s * (v₁ : K)) + ((3 : K) * c₁ * c₂ * s) - (1 : K)) ≠ 0 := by
    have hev := hs_all sP2 (by simp)
    convert hev using 1; simp only [sP2, polyOfList, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_zero]; ring
  have hs_nz4 : (((3 : K) * c₁ * c₂ * s * ((v₁ : K) * (v₁ : K))) + ((6 : K) * c₁ * c₂ * s * (v₁ : K)) + ((3 : K) * c₁ * c₂ * s) - (5 : K)) ≠ 0 := by
    have hev := hs_all sP3 (by simp)
    convert hev using 1; simp only [sP3, polyOfList, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_zero]; ring
  have hs_nz5 : (((9 : K) * c₁ * c₂ * s * ((v₁ : K) * (v₁ : K))) + ((18 : K) * c₁ * c₂ * s * (v₁ : K)) + ((9 : K) * c₁ * c₂ * s) - (1 : K)) ≠ 0 := by
    have hev := hs_all sP4 (by simp)
    convert hev using 1; simp only [sP4, polyOfList, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_zero]; ring
  have hcM0 := c2b_eq2_M0_cond v₁ v₂ v₃ hc1 hc2 hs hv1 hv2 hv3 hv_nz1 hs_nz1 hs_nz2 hs_nz3 hs_nz4 hs_nz5
  have hM0 := mkB1CurveBlockD_xtK hF₀ hF₁ hF₂ hF₃ 4 (by b1_om) (-v₁) (-v₁ - 1) 1 (by b1_om) 0 1
    (C_k := (((1 : K)) / (c₂))) (A_k := s) (div_ne_zero ((by norm_num : (1 : K) ≠ 0)) (hc2)) hs (.XE (.TE 0)) (.XL) hcM0.1 hcM0.2.1
    0 0 _ _ (by b1_om) (by b1_om) hcM0.2.2.1 hcM0.2.2.2
  have hcM1 := c2b_eq2_M1_cond v₁ v₂ v₃ hc1 hc2 hs hv1 hv2 hv3 hv_nz1 hs_nz1 hs_nz2 hs_nz3 hs_nz4 hs_nz5
  have hM1 := mkB1CurveBlockD_xtK hF₀ hF₁ hF₂ hF₃ 4 (by b1_om) (-v₁) (-v₁ - 1) 1 (by b1_om) 0 1
    (C_k := (((2 : K)) / (c₂))) (A_k := (1 : K)) (div_ne_zero ((by norm_num : (2 : K) ≠ 0)) (hc2)) (by norm_num : (1 : K) ≠ 0) (.XE (.TE 0)) (.XL) hcM1.1 hcM1.2.1
    0 0 _ _ (by b1_om) (by b1_om) hcM1.2.2.1 hcM1.2.2.2
  have hcM2 := c2b_eq2_M2_cond v₁ v₂ v₃ hc1 hc2 hs hv1 hv2 hv3 hv_nz1 hs_nz1 hs_nz2 hs_nz3 hs_nz4 hs_nz5
  have hM2 := mkB1CurveBlockD_xtK hF₀ hF₁ hF₂ hF₃ 4 (by b1_om) (-v₁) (-v₁ - 1) 1 (by b1_om) 0 1
    (C_k := (((1 : K)) / (c₂))) (A_k := (2 : K)) (div_ne_zero ((by norm_num : (1 : K) ≠ 0)) (hc2)) (by norm_num : (2 : K) ≠ 0) (.XE (.TE 0)) (.XL) hcM2.1 hcM2.2.1
    0 0 _ _ (by b1_om) (by b1_om) hcM2.2.2.1 hcM2.2.2.2
  have hcM3 := c2b_eq2_M3_cond v₁ v₂ v₃ hc1 hc2 hs hv1 hv2 hv3 hv_nz1 hs_nz1 hs_nz2 hs_nz3 hs_nz4 hs_nz5
  have hM3 := mkB1CurveBlockD_xtK hF₀ hF₁ hF₂ hF₃ 4 (by b1_om) (-v₁) (-v₁ - 1) 1 (by b1_om) 0 1
    (C_k := (((3 : K)) / (c₂))) (A_k := (1 : K)) (div_ne_zero ((by norm_num : (3 : K) ≠ 0)) (hc2)) (by norm_num : (1 : K) ≠ 0) (.XE (.TE 0)) (.XL) hcM3.1 hcM3.2.1
    0 0 _ _ (by b1_om) (by b1_om) hcM3.2.2.1 hcM3.2.2.2
  have hcM4 := c2b_eq2_M4_cond v₁ v₂ v₃ hc1 hc2 hs hv1 hv2 hv3 hv_nz1 hs_nz1 hs_nz2 hs_nz3 hs_nz4 hs_nz5
  have hM4 := mkB1CurveBlockD_xtK hF₀ hF₁ hF₂ hF₃ 4 (by b1_om) (-v₁) (-v₁ - 1) 1 (by b1_om) 0 1
    (C_k := (((1 : K)) / (c₂))) (A_k := (3 : K)) (div_ne_zero ((by norm_num : (1 : K) ≠ 0)) (hc2)) (by norm_num : (3 : K) ≠ 0) (.XE (.TE 0)) (.XL) hcM4.1 hcM4.2.1
    0 0 _ _ (by b1_om) (by b1_om) hcM4.2.2.1 hcM4.2.2.2
  have hcM5 := c2b_eq2_M5_cond v₁ v₂ v₃ hc1 hc2 hs hv1 hv2 hv3 hv_nz1 hs_nz1 hs_nz2 hs_nz3 hs_nz4 hs_nz5
  have hM5 := mkB1CurveBlockD_xtK hF₀ hF₁ hF₂ hF₃ 4 (by b1_om) 1 0 1 (by b1_om) 0 1
    (C_k := (((2 : K)) / (c₂))) (A_k := (3 : K)) (div_ne_zero ((by norm_num : (2 : K) ≠ 0)) (hc2)) (by norm_num : (3 : K) ≠ 0) (.XL) (.XL) hcM5.1 hcM5.2.1
    (v₁ + 1) (v₁ + 1) _ _ (by b1_om) (by b1_om) hcM5.2.2.1 hcM5.2.2.2
  have hL0 := b1_step_ord_xt_staged hF₀ hF₁ hF₂ hF₃ hM0.2.2 hM1.2.2 hM2.2.2 _ _ _ _ _ (c2b_eq2_L0_cond v₁ v₂ v₃ hc1 hc2 hs hv1 hv2 hv3 hv_nz1 hs_nz1 hs_nz2 hs_nz3 hs_nz4 hs_nz5)
  have hL1 := b1_step_ord_xt_staged hF₀ hF₁ hF₂ hF₃ hL0.2.1 hM3.2.2 hM4.2.2 _ _ _ _ _ (c2b_eq2_L1_cond v₁ v₂ v₃ hc1 hc2 hs hv1 hv2 hv3 hv_nz1 hs_nz1 hs_nz2 hs_nz3 hs_nz4 hs_nz5)
  have hL2 := b1_step_ord_xt_staged hF₀ hF₁ hF₂ hF₃ hL0.2.2.1 hL1.2.2.1 hM5.2.2 _ _ _ _ _ (c2b_eq2_L2_cond v₁ v₂ v₃ hc1 hc2 hs hv1 hv2 hv3 hv_nz1 hs_nz1 hs_nz2 hs_nz3 hs_nz4 hs_nz5)
  have hL3 := b1_step_ord_xt_staged hF₀ hF₁ hF₂ hF₃ hL0.2.2.2 hL1.2.2.2 hL2.2.2.2 _ _ _ _ _ (c2b_eq2_L3_cond v₁ v₂ v₃ hc1 hc2 hs hv1 hv2 hv3 hv_nz1 hs_nz1 hs_nz2 hs_nz3 hs_nz4 hs_nz5)
  have hR0 := b1_step_ord_xt_staged hF₀ hF₁ hF₂ hF₃ hM2.2.2 hM4.2.2 hM5.2.2 _ _ _ _ _ (c2b_eq2_R0_cond v₁ v₂ v₃ hc1 hc2 hs hv1 hv2 hv3 hv_nz1 hs_nz1 hs_nz2 hs_nz3 hs_nz4 hs_nz5)
  have hR1 := b1_step_ord_xt_staged hF₀ hF₁ hF₂ hF₃ hM1.2.2 hM3.2.2 hR0.2.2.2 _ _ _ _ _ (c2b_eq2_R1_cond v₁ v₂ v₃ hc1 hc2 hs hv1 hv2 hv3 hv_nz1 hs_nz1 hs_nz2 hs_nz3 hs_nz4 hs_nz5)
  have hR2 := b1_step_ord_xt_staged hF₀ hF₁ hF₂ hF₃ hM0.2.2 hR1.2.2.1 hR0.2.2.1 _ _ _ _ _ (c2b_eq2_R2_cond v₁ v₂ v₃ hc1 hc2 hs hv1 hv2 hv3 hv_nz1 hs_nz1 hs_nz2 hs_nz3 hs_nz4 hs_nz5)
  have hR3 := b1_step_ord_xt_staged hF₀ hF₁ hF₂ hF₃ hR2.2.1 hR1.2.1 hR0.2.1 _ _ _ _ _ (c2b_eq2_R3_cond v₁ v₂ v₃ hc1 hc2 hs hv1 hv2 hv3 hv_nz1 hs_nz1 hs_nz2 hs_nz3 hs_nz4 hs_nz5)
  refine finish_xt_chamber ⟨hM0.1, hM0.2.1⟩ ⟨hM1.1, hM1.2.1⟩ ⟨hM2.1, hM2.2.1⟩
    ⟨hM3.1, hM3.2.1⟩ ⟨hM4.1, hM4.2.1⟩ ⟨hM5.1, hM5.2.1⟩
    hL0.1 hL1.1 hL2.1 hL3.1 hR0.1 hR1.1 hR2.1 hR3.1 2 1 0 ?_
  simp only [leftPath, rightPath, step₁₂₃, step₁₂₄, step₁₃₄, step₂₃₄, onTriple, readTriple,
    Function.update_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Fin.isValue, Fin.reduceEq, ↓reduceIte]
  exact pgl2_of_ord_neK hL3.2.1 hR3.2.2.2 1 0 (by dsimp; omega)

end IntegrableSystems.Simplex.ThreeFold.ClassB1PlaneA3
