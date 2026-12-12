module

public import IntegrableSystems.Simplex.ThreeFold.ClassB1Staged

@[expose] public section

namespace IntegrableSystems.Simplex.ThreeFold.ClassB1GenA5a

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
    Int.reduceSub, Int.reduceNeg, Int.reduceAdd, Int.reduceToNat,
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
private theorem c1a_Bm_eq1_M0_cond {K : Type u} [Field K] [CharZero K]
    (v₁ v₂ v₃ : ℤ) {c₁ c₂ s : K}
    (hc1 : c₁ ≠ 0) (hc2 : c₂ ≠ 0) (hs : s ≠ 0)
    (hv1 : v₁ = -v₂ + v₃ - 2)
    (hv2 : v₂ ≤ -2)
    (hv3 : v₃ ≠ 0)
    (hha : 3 * v₂ - v₃ + 3 ≠ 0)
    (hv_nz1 : (v₃ : K) ≠ 0)
    (hv_nz2 : (((3 : K) * (v₂ : K)) - (v₃ : K) + (3 : K)) ≠ 0)
    (hs_nz1 : (((36 : K) * s * (v₂ : K)) - ((36 : K) * s * (v₃ : K)) + ((36 : K) * s) - ((19 : K) * (v₃ : K))) ≠ 0)
    (hs_nz2 : (((38 : K) * s * (v₂ : K)) - ((19 : K) * s * (v₃ : K)) + ((38 : K) * s) - ((18 : K) * (v₂ : K)) + ((6 : K) * (v₃ : K)) - (18 : K)) ≠ 0)
    (hs_nz3 : (((76 : K) * s) + (81 : K)) ≠ 0)
    (hs_nz4 : (s + (1 : K)) ≠ 0)
    (hs_nz5 : (s - (1 : K)) ≠ 0)
    (hs_nz6 : (s - (2 : K)) ≠ 0)
    (hs_nz7 : (s - (21 : K)) ≠ 0)
    (hs_nz8 : (s - (3 : K)) ≠ 0) :
    XTCondQ (.XL) (-v₂ + v₃ - 1) ((-v₂ + v₃ - 2) * 1 + (-v₂)) ⟨4, 1, [((c₁) / (c₂))]⟩ ⟨4, 0, [(c₁) * ((((1 : K)) / (c₂)))]⟩ ∧
    XTCondQ (.XE (.TE 0)) (match (.XL : XTMode) with | .XL => (-v₂ + v₃ - 1) | .XR => (-v₂ + v₃ - 2) * 1 + (-v₂) | .XE _ => (-v₂ + v₃ - 1)) ((v₂) * 1 + (-v₂) + (-v₂ + v₃ - 1))
      (xtAddJ (.XL) ⟨4, 1, [((c₁) / (c₂))]⟩ ⟨4, 0, [(c₁) * ((((1 : K)) / (c₂)))]⟩) ⟨4, 0 + 1, [c₂ * ((((1 : K)) / (c₂))) * (((c₁) / (c₂)))]⟩ ∧
    JPDivOK (jpNeg (xtAddJ (.XE (.TE 0)) (xtAddJ (.XL) ⟨4, 1, [((c₁) / (c₂))]⟩ ⟨4, 0, [(c₁) * ((((1 : K)) / (c₂)))]⟩) ⟨4, 0 + 1, [c₂ * ((((1 : K)) / (c₂))) * (((c₁) / (c₂)))]⟩)) ⟨4, 1, [((c₁) / (c₂))]⟩ ⟨4, 0, [(-(2 : K))]⟩ ∧
    JPDivOK (jpMul ⟨4, 0, [(-(2 : K))]⟩ ⟨4, 1, [((c₁) / (c₂))]⟩) ⟨4, 0, [(((1 : K)) / (c₂))]⟩ ⟨4, 1, [(-(2 : K) * c₁)]⟩ := by
  try generalize h__d1 : (((38 : K) * s * (v₂ : K)) - ((19 : K) * s * (v₃ : K)) + ((38 : K) * s) - ((18 : K) * (v₂ : K)) + ((6 : K) * (v₃ : K)) - (18 : K)) = d__1 at *
  try generalize h__d2 : (((36 : K) * s * (v₂ : K)) - ((36 : K) * s * (v₃ : K)) + ((36 : K) * s) - ((19 : K) * (v₃ : K))) = d__2 at *
  try generalize h__d3 : (((3 : K) * (v₂ : K)) - (v₃ : K) + (3 : K)) = d__3 at *
  try generalize h__d4 : (((76 : K) * s) + (81 : K)) = d__4 at *
  try generalize h__d5 : (s - (21 : K)) = d__5 at *
  try generalize h__d6 : (s + (1 : K)) = d__6 at *
  try generalize h__d7 : (s - (1 : K)) = d__7 at *
  try generalize h__d8 : (s - (2 : K)) = d__8 at *
  try generalize h__d9 : (s - (3 : K)) = d__9 at *
  refine ⟨(by b1_om), ⟨by b1_om, by b1_om, by b1_om, by b1_zto, by b1_nz_goal (div_ne_zero (mul_ne_zero ((by norm_num : (2 : K) ≠ 0)) hc1) (hc2))⟩,
    ⟨by b1_om, by b1_nz_goal (div_ne_zero (hc1) (hc2)), by b1_om, by b1_om, by b1_eq⟩,
    ⟨by b1_om, by b1_nz_goal (div_ne_zero ((by norm_num : (1 : K) ≠ 0)) (hc2)), by b1_om, by b1_om, by b1_eq⟩⟩

set_option linter.unusedVariables false in
private theorem c1a_Bm_eq1_M1_cond {K : Type u} [Field K] [CharZero K]
    (v₁ v₂ v₃ : ℤ) {c₁ c₂ s : K}
    (hc1 : c₁ ≠ 0) (hc2 : c₂ ≠ 0) (hs : s ≠ 0)
    (hv1 : v₁ = -v₂ + v₃ - 2)
    (hv2 : v₂ ≤ -2)
    (hv3 : v₃ ≠ 0)
    (hha : 3 * v₂ - v₃ + 3 ≠ 0)
    (hv_nz1 : (v₃ : K) ≠ 0)
    (hv_nz2 : (((3 : K) * (v₂ : K)) - (v₃ : K) + (3 : K)) ≠ 0)
    (hs_nz1 : (((36 : K) * s * (v₂ : K)) - ((36 : K) * s * (v₃ : K)) + ((36 : K) * s) - ((19 : K) * (v₃ : K))) ≠ 0)
    (hs_nz2 : (((38 : K) * s * (v₂ : K)) - ((19 : K) * s * (v₃ : K)) + ((38 : K) * s) - ((18 : K) * (v₂ : K)) + ((6 : K) * (v₃ : K)) - (18 : K)) ≠ 0)
    (hs_nz3 : (((76 : K) * s) + (81 : K)) ≠ 0)
    (hs_nz4 : (s + (1 : K)) ≠ 0)
    (hs_nz5 : (s - (1 : K)) ≠ 0)
    (hs_nz6 : (s - (2 : K)) ≠ 0)
    (hs_nz7 : (s - (21 : K)) ≠ 0)
    (hs_nz8 : (s - (3 : K)) ≠ 0) :
    XTCondQ (.XL) (-v₂ + v₃ - 1) ((-v₂ + v₃ - 2) * 1 + (-v₂)) ⟨4, 1, [((c₁) / (c₂))]⟩ ⟨4, 0, [(c₁) * ((((2 : K)) / (c₂)))]⟩ ∧
    XTCondQ (.XE (.TE 0)) (match (.XL : XTMode) with | .XL => (-v₂ + v₃ - 1) | .XR => (-v₂ + v₃ - 2) * 1 + (-v₂) | .XE _ => (-v₂ + v₃ - 1)) ((v₂) * 1 + (-v₂) + (-v₂ + v₃ - 1))
      (xtAddJ (.XL) ⟨4, 1, [((c₁) / (c₂))]⟩ ⟨4, 0, [(c₁) * ((((2 : K)) / (c₂)))]⟩) ⟨4, 0 + 1, [c₂ * ((((2 : K)) / (c₂))) * (((c₁) / (c₂)))]⟩ ∧
    JPDivOK (jpNeg (xtAddJ (.XE (.TE 0)) (xtAddJ (.XL) ⟨4, 1, [((c₁) / (c₂))]⟩ ⟨4, 0, [(c₁) * ((((2 : K)) / (c₂)))]⟩) ⟨4, 0 + 1, [c₂ * ((((2 : K)) / (c₂))) * (((c₁) / (c₂)))]⟩)) ⟨4, 1, [((c₁) / (c₂))]⟩ ⟨4, 0, [(-(3 : K))]⟩ ∧
    JPDivOK (jpMul ⟨4, 0, [(-(3 : K))]⟩ ⟨4, 1, [((c₁) / (c₂))]⟩) ⟨4, 0, [(((2 : K)) / (c₂))]⟩ ⟨4, 1, [(((-(3 : K) * c₁)) / ((2 : K)))]⟩ := by
  try generalize h__d1 : (((38 : K) * s * (v₂ : K)) - ((19 : K) * s * (v₃ : K)) + ((38 : K) * s) - ((18 : K) * (v₂ : K)) + ((6 : K) * (v₃ : K)) - (18 : K)) = d__1 at *
  try generalize h__d2 : (((36 : K) * s * (v₂ : K)) - ((36 : K) * s * (v₃ : K)) + ((36 : K) * s) - ((19 : K) * (v₃ : K))) = d__2 at *
  try generalize h__d3 : (((3 : K) * (v₂ : K)) - (v₃ : K) + (3 : K)) = d__3 at *
  try generalize h__d4 : (((76 : K) * s) + (81 : K)) = d__4 at *
  try generalize h__d5 : (s - (21 : K)) = d__5 at *
  try generalize h__d6 : (s + (1 : K)) = d__6 at *
  try generalize h__d7 : (s - (1 : K)) = d__7 at *
  try generalize h__d8 : (s - (2 : K)) = d__8 at *
  try generalize h__d9 : (s - (3 : K)) = d__9 at *
  refine ⟨(by b1_om), ⟨by b1_om, by b1_om, by b1_om, by b1_zto, by b1_nz_goal (div_ne_zero (mul_ne_zero ((by norm_num : (3 : K) ≠ 0)) hc1) (hc2))⟩,
    ⟨by b1_om, by b1_nz_goal (div_ne_zero (hc1) (hc2)), by b1_om, by b1_om, by b1_eq⟩,
    ⟨by b1_om, by b1_nz_goal (div_ne_zero ((by norm_num : (2 : K) ≠ 0)) (hc2)), by b1_om, by b1_om, by b1_eq⟩⟩

set_option linter.unusedVariables false in
private theorem c1a_Bm_eq1_M2_cond {K : Type u} [Field K] [CharZero K]
    (v₁ v₂ v₃ : ℤ) {c₁ c₂ s : K}
    (hc1 : c₁ ≠ 0) (hc2 : c₂ ≠ 0) (hs : s ≠ 0)
    (hv1 : v₁ = -v₂ + v₃ - 2)
    (hv2 : v₂ ≤ -2)
    (hv3 : v₃ ≠ 0)
    (hha : 3 * v₂ - v₃ + 3 ≠ 0)
    (hv_nz1 : (v₃ : K) ≠ 0)
    (hv_nz2 : (((3 : K) * (v₂ : K)) - (v₃ : K) + (3 : K)) ≠ 0)
    (hs_nz1 : (((36 : K) * s * (v₂ : K)) - ((36 : K) * s * (v₃ : K)) + ((36 : K) * s) - ((19 : K) * (v₃ : K))) ≠ 0)
    (hs_nz2 : (((38 : K) * s * (v₂ : K)) - ((19 : K) * s * (v₃ : K)) + ((38 : K) * s) - ((18 : K) * (v₂ : K)) + ((6 : K) * (v₃ : K)) - (18 : K)) ≠ 0)
    (hs_nz3 : (((76 : K) * s) + (81 : K)) ≠ 0)
    (hs_nz4 : (s + (1 : K)) ≠ 0)
    (hs_nz5 : (s - (1 : K)) ≠ 0)
    (hs_nz6 : (s - (2 : K)) ≠ 0)
    (hs_nz7 : (s - (21 : K)) ≠ 0)
    (hs_nz8 : (s - (3 : K)) ≠ 0) :
    XTCondQ (.XL) (-v₂ + v₃ - 1) ((-v₂ + v₃ - 2) * 1 + (-v₂)) ⟨4, 1, [((((2 : K) * c₁)) / (c₂))]⟩ ⟨4, 0, [(c₁) * ((((1 : K)) / (c₂)))]⟩ ∧
    XTCondQ (.XE (.TE 0)) (match (.XL : XTMode) with | .XL => (-v₂ + v₃ - 1) | .XR => (-v₂ + v₃ - 2) * 1 + (-v₂) | .XE _ => (-v₂ + v₃ - 1)) ((v₂) * 1 + (-v₂) + (-v₂ + v₃ - 1))
      (xtAddJ (.XL) ⟨4, 1, [((((2 : K) * c₁)) / (c₂))]⟩ ⟨4, 0, [(c₁) * ((((1 : K)) / (c₂)))]⟩) ⟨4, 0 + 1, [c₂ * ((((1 : K)) / (c₂))) * (((((2 : K) * c₁)) / (c₂)))]⟩ ∧
    JPDivOK (jpNeg (xtAddJ (.XE (.TE 0)) (xtAddJ (.XL) ⟨4, 1, [((((2 : K) * c₁)) / (c₂))]⟩ ⟨4, 0, [(c₁) * ((((1 : K)) / (c₂)))]⟩) ⟨4, 0 + 1, [c₂ * ((((1 : K)) / (c₂))) * (((((2 : K) * c₁)) / (c₂)))]⟩)) ⟨4, 1, [((((2 : K) * c₁)) / (c₂))]⟩ ⟨4, 0, [(-(2 : K))]⟩ ∧
    JPDivOK (jpMul ⟨4, 0, [(-(2 : K))]⟩ ⟨4, 1, [((((2 : K) * c₁)) / (c₂))]⟩) ⟨4, 0, [(((1 : K)) / (c₂))]⟩ ⟨4, 1, [(-(4 : K) * c₁)]⟩ := by
  try generalize h__d1 : (((38 : K) * s * (v₂ : K)) - ((19 : K) * s * (v₃ : K)) + ((38 : K) * s) - ((18 : K) * (v₂ : K)) + ((6 : K) * (v₃ : K)) - (18 : K)) = d__1 at *
  try generalize h__d2 : (((36 : K) * s * (v₂ : K)) - ((36 : K) * s * (v₃ : K)) + ((36 : K) * s) - ((19 : K) * (v₃ : K))) = d__2 at *
  try generalize h__d3 : (((3 : K) * (v₂ : K)) - (v₃ : K) + (3 : K)) = d__3 at *
  try generalize h__d4 : (((76 : K) * s) + (81 : K)) = d__4 at *
  try generalize h__d5 : (s - (21 : K)) = d__5 at *
  try generalize h__d6 : (s + (1 : K)) = d__6 at *
  try generalize h__d7 : (s - (1 : K)) = d__7 at *
  try generalize h__d8 : (s - (2 : K)) = d__8 at *
  try generalize h__d9 : (s - (3 : K)) = d__9 at *
  refine ⟨(by b1_om), ⟨by b1_om, by b1_om, by b1_om, by b1_zto, by b1_nz_goal (div_ne_zero (mul_ne_zero ((by norm_num : (4 : K) ≠ 0)) hc1) (hc2))⟩,
    ⟨by b1_om, by b1_nz_goal (div_ne_zero ((by have h_fac : ((2 : K) * c₁) = (2 : K) * c₁ := (by ring); rw [h_fac]; exact mul_ne_zero ((by norm_num : (2 : K) ≠ 0)) hc1 : ((2 : K) * c₁) ≠ 0)) (hc2)), by b1_om, by b1_om, by b1_eq⟩,
    ⟨by b1_om, by b1_nz_goal (div_ne_zero ((by norm_num : (1 : K) ≠ 0)) (hc2)), by b1_om, by b1_om, by b1_eq⟩⟩

set_option linter.unusedVariables false in
private theorem c1a_Bm_eq1_M3_cond {K : Type u} [Field K] [CharZero K]
    (v₁ v₂ v₃ : ℤ) {c₁ c₂ s : K}
    (hc1 : c₁ ≠ 0) (hc2 : c₂ ≠ 0) (hs : s ≠ 0)
    (hv1 : v₁ = -v₂ + v₃ - 2)
    (hv2 : v₂ ≤ -2)
    (hv3 : v₃ ≠ 0)
    (hha : 3 * v₂ - v₃ + 3 ≠ 0)
    (hv_nz1 : (v₃ : K) ≠ 0)
    (hv_nz2 : (((3 : K) * (v₂ : K)) - (v₃ : K) + (3 : K)) ≠ 0)
    (hs_nz1 : (((36 : K) * s * (v₂ : K)) - ((36 : K) * s * (v₃ : K)) + ((36 : K) * s) - ((19 : K) * (v₃ : K))) ≠ 0)
    (hs_nz2 : (((38 : K) * s * (v₂ : K)) - ((19 : K) * s * (v₃ : K)) + ((38 : K) * s) - ((18 : K) * (v₂ : K)) + ((6 : K) * (v₃ : K)) - (18 : K)) ≠ 0)
    (hs_nz3 : (((76 : K) * s) + (81 : K)) ≠ 0)
    (hs_nz4 : (s + (1 : K)) ≠ 0)
    (hs_nz5 : (s - (1 : K)) ≠ 0)
    (hs_nz6 : (s - (2 : K)) ≠ 0)
    (hs_nz7 : (s - (21 : K)) ≠ 0)
    (hs_nz8 : (s - (3 : K)) ≠ 0) :
    XTCondQ (.XL) (-v₂ + v₃ - 1) ((-v₂ + v₃ - 2) * 1 + (-v₂)) ⟨4, 1, [((c₁) / (c₂))]⟩ ⟨4, 0, [(c₁) * ((((3 : K)) / (c₂)))]⟩ ∧
    XTCondQ (.XE (.TE 0)) (match (.XL : XTMode) with | .XL => (-v₂ + v₃ - 1) | .XR => (-v₂ + v₃ - 2) * 1 + (-v₂) | .XE _ => (-v₂ + v₃ - 1)) ((v₂) * 1 + (-v₂) + (-v₂ + v₃ - 1))
      (xtAddJ (.XL) ⟨4, 1, [((c₁) / (c₂))]⟩ ⟨4, 0, [(c₁) * ((((3 : K)) / (c₂)))]⟩) ⟨4, 0 + 1, [c₂ * ((((3 : K)) / (c₂))) * (((c₁) / (c₂)))]⟩ ∧
    JPDivOK (jpNeg (xtAddJ (.XE (.TE 0)) (xtAddJ (.XL) ⟨4, 1, [((c₁) / (c₂))]⟩ ⟨4, 0, [(c₁) * ((((3 : K)) / (c₂)))]⟩) ⟨4, 0 + 1, [c₂ * ((((3 : K)) / (c₂))) * (((c₁) / (c₂)))]⟩)) ⟨4, 1, [((c₁) / (c₂))]⟩ ⟨4, 0, [(-(4 : K))]⟩ ∧
    JPDivOK (jpMul ⟨4, 0, [(-(4 : K))]⟩ ⟨4, 1, [((c₁) / (c₂))]⟩) ⟨4, 0, [(((3 : K)) / (c₂))]⟩ ⟨4, 1, [(((-(4 : K) * c₁)) / ((3 : K)))]⟩ := by
  try generalize h__d1 : (((38 : K) * s * (v₂ : K)) - ((19 : K) * s * (v₃ : K)) + ((38 : K) * s) - ((18 : K) * (v₂ : K)) + ((6 : K) * (v₃ : K)) - (18 : K)) = d__1 at *
  try generalize h__d2 : (((36 : K) * s * (v₂ : K)) - ((36 : K) * s * (v₃ : K)) + ((36 : K) * s) - ((19 : K) * (v₃ : K))) = d__2 at *
  try generalize h__d3 : (((3 : K) * (v₂ : K)) - (v₃ : K) + (3 : K)) = d__3 at *
  try generalize h__d4 : (((76 : K) * s) + (81 : K)) = d__4 at *
  try generalize h__d5 : (s - (21 : K)) = d__5 at *
  try generalize h__d6 : (s + (1 : K)) = d__6 at *
  try generalize h__d7 : (s - (1 : K)) = d__7 at *
  try generalize h__d8 : (s - (2 : K)) = d__8 at *
  try generalize h__d9 : (s - (3 : K)) = d__9 at *
  refine ⟨(by b1_om), ⟨by b1_om, by b1_om, by b1_om, by b1_zto, by b1_nz_goal (div_ne_zero (mul_ne_zero ((by norm_num : (4 : K) ≠ 0)) hc1) (hc2))⟩,
    ⟨by b1_om, by b1_nz_goal (div_ne_zero (hc1) (hc2)), by b1_om, by b1_om, by b1_eq⟩,
    ⟨by b1_om, by b1_nz_goal (div_ne_zero ((by norm_num : (3 : K) ≠ 0)) (hc2)), by b1_om, by b1_om, by b1_eq⟩⟩

set_option linter.unusedVariables false in
private theorem c1a_Bm_eq1_M4_cond {K : Type u} [Field K] [CharZero K]
    (v₁ v₂ v₃ : ℤ) {c₁ c₂ s : K}
    (hc1 : c₁ ≠ 0) (hc2 : c₂ ≠ 0) (hs : s ≠ 0)
    (hv1 : v₁ = -v₂ + v₃ - 2)
    (hv2 : v₂ ≤ -2)
    (hv3 : v₃ ≠ 0)
    (hha : 3 * v₂ - v₃ + 3 ≠ 0)
    (hv_nz1 : (v₃ : K) ≠ 0)
    (hv_nz2 : (((3 : K) * (v₂ : K)) - (v₃ : K) + (3 : K)) ≠ 0)
    (hs_nz1 : (((36 : K) * s * (v₂ : K)) - ((36 : K) * s * (v₃ : K)) + ((36 : K) * s) - ((19 : K) * (v₃ : K))) ≠ 0)
    (hs_nz2 : (((38 : K) * s * (v₂ : K)) - ((19 : K) * s * (v₃ : K)) + ((38 : K) * s) - ((18 : K) * (v₂ : K)) + ((6 : K) * (v₃ : K)) - (18 : K)) ≠ 0)
    (hs_nz3 : (((76 : K) * s) + (81 : K)) ≠ 0)
    (hs_nz4 : (s + (1 : K)) ≠ 0)
    (hs_nz5 : (s - (1 : K)) ≠ 0)
    (hs_nz6 : (s - (2 : K)) ≠ 0)
    (hs_nz7 : (s - (21 : K)) ≠ 0)
    (hs_nz8 : (s - (3 : K)) ≠ 0) :
    XTCondQ (.XL) (-v₂ + v₃ - 1) ((-v₂ + v₃ - 2) * 1 + (-v₂)) ⟨4, 1, [((((3 : K) * c₁)) / (c₂))]⟩ ⟨4, 0, [(c₁) * ((((1 : K)) / (c₂)))]⟩ ∧
    XTCondQ (.XE (.TE 0)) (match (.XL : XTMode) with | .XL => (-v₂ + v₃ - 1) | .XR => (-v₂ + v₃ - 2) * 1 + (-v₂) | .XE _ => (-v₂ + v₃ - 1)) ((v₂) * 1 + (-v₂) + (-v₂ + v₃ - 1))
      (xtAddJ (.XL) ⟨4, 1, [((((3 : K) * c₁)) / (c₂))]⟩ ⟨4, 0, [(c₁) * ((((1 : K)) / (c₂)))]⟩) ⟨4, 0 + 1, [c₂ * ((((1 : K)) / (c₂))) * (((((3 : K) * c₁)) / (c₂)))]⟩ ∧
    JPDivOK (jpNeg (xtAddJ (.XE (.TE 0)) (xtAddJ (.XL) ⟨4, 1, [((((3 : K) * c₁)) / (c₂))]⟩ ⟨4, 0, [(c₁) * ((((1 : K)) / (c₂)))]⟩) ⟨4, 0 + 1, [c₂ * ((((1 : K)) / (c₂))) * (((((3 : K) * c₁)) / (c₂)))]⟩)) ⟨4, 1, [((((3 : K) * c₁)) / (c₂))]⟩ ⟨4, 0, [(-(2 : K))]⟩ ∧
    JPDivOK (jpMul ⟨4, 0, [(-(2 : K))]⟩ ⟨4, 1, [((((3 : K) * c₁)) / (c₂))]⟩) ⟨4, 0, [(((1 : K)) / (c₂))]⟩ ⟨4, 1, [(-(6 : K) * c₁)]⟩ := by
  try generalize h__d1 : (((38 : K) * s * (v₂ : K)) - ((19 : K) * s * (v₃ : K)) + ((38 : K) * s) - ((18 : K) * (v₂ : K)) + ((6 : K) * (v₃ : K)) - (18 : K)) = d__1 at *
  try generalize h__d2 : (((36 : K) * s * (v₂ : K)) - ((36 : K) * s * (v₃ : K)) + ((36 : K) * s) - ((19 : K) * (v₃ : K))) = d__2 at *
  try generalize h__d3 : (((3 : K) * (v₂ : K)) - (v₃ : K) + (3 : K)) = d__3 at *
  try generalize h__d4 : (((76 : K) * s) + (81 : K)) = d__4 at *
  try generalize h__d5 : (s - (21 : K)) = d__5 at *
  try generalize h__d6 : (s + (1 : K)) = d__6 at *
  try generalize h__d7 : (s - (1 : K)) = d__7 at *
  try generalize h__d8 : (s - (2 : K)) = d__8 at *
  try generalize h__d9 : (s - (3 : K)) = d__9 at *
  refine ⟨(by b1_om), ⟨by b1_om, by b1_om, by b1_om, by b1_zto, by b1_nz_goal (div_ne_zero (mul_ne_zero ((by norm_num : (6 : K) ≠ 0)) hc1) (hc2))⟩,
    ⟨by b1_om, by b1_nz_goal (div_ne_zero ((by have h_fac : ((3 : K) * c₁) = (3 : K) * c₁ := (by ring); rw [h_fac]; exact mul_ne_zero ((by norm_num : (3 : K) ≠ 0)) hc1 : ((3 : K) * c₁) ≠ 0)) (hc2)), by b1_om, by b1_om, by b1_eq⟩,
    ⟨by b1_om, by b1_nz_goal (div_ne_zero ((by norm_num : (1 : K) ≠ 0)) (hc2)), by b1_om, by b1_om, by b1_eq⟩⟩

set_option linter.unusedVariables false in
private theorem c1a_Bm_eq1_M5_cond {K : Type u} [Field K] [CharZero K]
    (v₁ v₂ v₃ : ℤ) {c₁ c₂ s : K}
    (hc1 : c₁ ≠ 0) (hc2 : c₂ ≠ 0) (hs : s ≠ 0)
    (hv1 : v₁ = -v₂ + v₃ - 2)
    (hv2 : v₂ ≤ -2)
    (hv3 : v₃ ≠ 0)
    (hha : 3 * v₂ - v₃ + 3 ≠ 0)
    (hv_nz1 : (v₃ : K) ≠ 0)
    (hv_nz2 : (((3 : K) * (v₂ : K)) - (v₃ : K) + (3 : K)) ≠ 0)
    (hs_nz1 : (((36 : K) * s * (v₂ : K)) - ((36 : K) * s * (v₃ : K)) + ((36 : K) * s) - ((19 : K) * (v₃ : K))) ≠ 0)
    (hs_nz2 : (((38 : K) * s * (v₂ : K)) - ((19 : K) * s * (v₃ : K)) + ((38 : K) * s) - ((18 : K) * (v₂ : K)) + ((6 : K) * (v₃ : K)) - (18 : K)) ≠ 0)
    (hs_nz3 : (((76 : K) * s) + (81 : K)) ≠ 0)
    (hs_nz4 : (s + (1 : K)) ≠ 0)
    (hs_nz5 : (s - (1 : K)) ≠ 0)
    (hs_nz6 : (s - (2 : K)) ≠ 0)
    (hs_nz7 : (s - (21 : K)) ≠ 0)
    (hs_nz8 : (s - (3 : K)) ≠ 0) :
    XTCondQ (.XL) (-v₂ + v₃ - 1) ((-v₂ + v₃ - 2) * 1 + (-v₂)) ⟨4, 1, [((((3 : K) * c₁)) / (c₂))]⟩ ⟨4, 0, [(c₁) * (((s) / (c₂)))]⟩ ∧
    XTCondQ (.XE (.TE 0)) (match (.XL : XTMode) with | .XL => (-v₂ + v₃ - 1) | .XR => (-v₂ + v₃ - 2) * 1 + (-v₂) | .XE _ => (-v₂ + v₃ - 1)) ((v₂) * 1 + (-v₂) + (-v₂ + v₃ - 1))
      (xtAddJ (.XL) ⟨4, 1, [((((3 : K) * c₁)) / (c₂))]⟩ ⟨4, 0, [(c₁) * (((s) / (c₂)))]⟩) ⟨4, 0 + 1, [c₂ * (((s) / (c₂))) * (((((3 : K) * c₁)) / (c₂)))]⟩ ∧
    JPDivOK (jpNeg (xtAddJ (.XE (.TE 0)) (xtAddJ (.XL) ⟨4, 1, [((((3 : K) * c₁)) / (c₂))]⟩ ⟨4, 0, [(c₁) * (((s) / (c₂)))]⟩) ⟨4, 0 + 1, [c₂ * (((s) / (c₂))) * (((((3 : K) * c₁)) / (c₂)))]⟩)) ⟨4, 1, [((((3 : K) * c₁)) / (c₂))]⟩ ⟨4, 0, [(-s - (1 : K))]⟩ ∧
    JPDivOK (jpMul ⟨4, 0, [(-s - (1 : K))]⟩ ⟨4, 1, [((((3 : K) * c₁)) / (c₂))]⟩) ⟨4, 0, [((s) / (c₂))]⟩ ⟨4, 1, [(((-(3 : K) * c₁ * s - (3 : K) * c₁)) / (s))]⟩ := by
  try generalize h__d1 : (((38 : K) * s * (v₂ : K)) - ((19 : K) * s * (v₃ : K)) + ((38 : K) * s) - ((18 : K) * (v₂ : K)) + ((6 : K) * (v₃ : K)) - (18 : K)) = d__1 at *
  try generalize h__d2 : (((36 : K) * s * (v₂ : K)) - ((36 : K) * s * (v₃ : K)) + ((36 : K) * s) - ((19 : K) * (v₃ : K))) = d__2 at *
  try generalize h__d3 : (((3 : K) * (v₂ : K)) - (v₃ : K) + (3 : K)) = d__3 at *
  try generalize h__d4 : (((76 : K) * s) + (81 : K)) = d__4 at *
  try generalize h__d5 : (s - (21 : K)) = d__5 at *
  try generalize h__d6 : (s + (1 : K)) = d__6 at *
  try generalize h__d7 : (s - (1 : K)) = d__7 at *
  try generalize h__d8 : (s - (2 : K)) = d__8 at *
  try generalize h__d9 : (s - (3 : K)) = d__9 at *
  refine ⟨(by b1_om), ⟨by b1_om, by b1_om, by b1_om, by b1_zto, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (3 : K) ≠ 0)) hc1) hs_nz4) (hc2))⟩,
    ⟨by b1_om, by b1_nz_goal (div_ne_zero ((by have h_fac : ((3 : K) * c₁) = (3 : K) * c₁ := (by ring); rw [h_fac]; exact mul_ne_zero ((by norm_num : (3 : K) ≠ 0)) hc1 : ((3 : K) * c₁) ≠ 0)) (hc2)), by b1_om, by b1_om, by b1_eq⟩,
    ⟨by b1_om, by b1_nz_goal (div_ne_zero (hs) (hc2)), by b1_om, by b1_om, by b1_eq⟩⟩

set_option linter.unusedVariables false in
set_option maxHeartbeats 2400000 in
private theorem c1a_Bm_eq1_L0_cond {K : Type u} [Field K] [CharZero K]
    (v₁ v₂ v₃ : ℤ) {c₁ c₂ s : K}
    (hc1 : c₁ ≠ 0) (hc2 : c₂ ≠ 0) (hs : s ≠ 0)
    (hv1 : v₁ = -v₂ + v₃ - 2)
    (hv2 : v₂ ≤ -2)
    (hv3 : v₃ ≠ 0)
    (hha : 3 * v₂ - v₃ + 3 ≠ 0)
    (hv_nz1 : (v₃ : K) ≠ 0)
    (hv_nz2 : (((3 : K) * (v₂ : K)) - (v₃ : K) + (3 : K)) ≠ 0)
    (hs_nz1 : (((36 : K) * s * (v₂ : K)) - ((36 : K) * s * (v₃ : K)) + ((36 : K) * s) - ((19 : K) * (v₃ : K))) ≠ 0)
    (hs_nz2 : (((38 : K) * s * (v₂ : K)) - ((19 : K) * s * (v₃ : K)) + ((38 : K) * s) - ((18 : K) * (v₂ : K)) + ((6 : K) * (v₃ : K)) - (18 : K)) ≠ 0)
    (hs_nz3 : (((76 : K) * s) + (81 : K)) ≠ 0)
    (hs_nz4 : (s + (1 : K)) ≠ 0)
    (hs_nz5 : (s - (1 : K)) ≠ 0)
    (hs_nz6 : (s - (2 : K)) ≠ 0)
    (hs_nz7 : (s - (21 : K)) ≠ 0)
    (hs_nz8 : (s - (3 : K)) ≠ 0) :
    B1StepStgCond ⟨.XE (.TL), .XR, .XE (.TL), .XL, .XL, .XE (.TR), .XL, .XE (.TE 0), .XL, .XL, .XL, .XR, .XR, .XE (.TE 0), .XL, .XE (.TE 0)⟩ (-v₂ + v₃ - 2) (v₂) (v₃) (c₁) c₂
      ⟨(-v₃), 0, (-v₂), (-v₂ + v₃ - 1)⟩ ⟨(-v₃), 0, (-v₂), (-v₂ + v₃ - 1)⟩ ⟨(-v₃), 0, (-v₂), (-v₂ + v₃ - 1)⟩
      ⟨⟨4, 0, [(-(2 : K))]⟩, ⟨4, 1, [(-(2 : K) * c₁)]⟩, ⟨4, 0, [(((1 : K)) / (c₂))]⟩, ⟨4, 1, [((c₁) / (c₂))]⟩⟩
      ⟨⟨4, 0, [(-(3 : K))]⟩, ⟨4, 1, [(((-(3 : K) * c₁)) / ((2 : K)))]⟩, ⟨4, 0, [(((2 : K)) / (c₂))]⟩, ⟨4, 1, [((c₁) / (c₂))]⟩⟩
      ⟨⟨4, 0, [(-(2 : K))]⟩, ⟨4, 1, [(-(4 : K) * c₁)]⟩, ⟨4, 0, [(((1 : K)) / (c₂))]⟩, ⟨4, 1, [((((2 : K) * c₁)) / (c₂))]⟩⟩
      ⟨(-v₃), (v₁ - v₃ + 1), (-v₂), (v₁ - v₂)⟩ ⟨(-v₃), (v₁ + v₂ - v₃ + 2), (-2 * v₂ - 1), (v₁ - v₂)⟩ ⟨(-v₁ - 1), (-v₁ + v₃ - 1), (-v₁ - v₂ + v₃ - 1), (-v₁ - v₂ + 2 * v₃ - 2)⟩
      ⟨⟨4, 1, [(((-(2 : K) * c₁)) / (c₂))]⟩,
       ⟨4, 1, [(((-(3 : K) * c₁)) / (c₂))]⟩,
       ⟨4, 1, [(((-(4 : K) * c₁)) / (c₂))]⟩,
       ⟨4, 0, [(6 : K)]⟩,
       ⟨4, 0, [(((-(2 : K))) / (c₂)), ((((16 : K) * c₁)) / (c₂))]⟩,
       ⟨4, 1, [(((-(8 : K) * c₁)) / (c₂ * c₂))]⟩,
       ⟨4, 1, [((c₁) / (c₂ * c₂)), (((-(8 : K) * c₁ * c₁)) / (c₂ * c₂))]⟩,
       ⟨4, 2, [((((2 : K) * c₁ * c₁)) / (c₂ * c₂))]⟩,
       ⟨4, 1, [(((-(12 : K) * c₁)) / (c₂))]⟩,
       ⟨4, 3, [(((-(4 : K) * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂))]⟩,
       ⟨4, 3, [((((12 : K) * c₁ * c₁ * c₁)) / (c₂ * c₂))]⟩,
       ⟨4, 2, [(((-(24 : K) * c₁ * c₁)) / (c₂))]⟩,
       ⟨4, 2, [(((-(3 : K) * c₁ * c₁)) / (c₂)), (((-(24 : K) * c₁ * c₁ * c₁)) / (c₂))]⟩,
       ⟨4, 3, [(((-(24 : K) * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂))]⟩,
       ⟨4, 1, [((6 : K) * c₁)]⟩,
       ⟨4, 1, [(((-(2 : K) * c₁)) / (c₂))]⟩,
       ⟨4, -1, [(((-c₂ * c₂)) / ((8 : K) * c₁)), (-c₂ * c₂)]⟩,
       ⟨4, 1, [((2 : K) * c₁)]⟩,
       ⟨4, 0, [(1 : K), (-(8 : K) * c₁)]⟩,
       ⟨4, 0, [(1 : K), ((8 : K) * c₁)]⟩,
       ⟨4, 0, [(1 : K), (-(8 : K) * c₁)]⟩,
       ⟨4, 0, [c₁, ((8 : K) * (v₂ : K) * c₁ * c₁ - (8 : K) * (v₃ : K) * c₁ * c₁ + (16 : K) * c₁ * c₁), ((32 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ - (64 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ + (160 : K) * (v₂ : K) * c₁ * c₁ * c₁ + (32 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ - (160 : K) * (v₃ : K) * c₁ * c₁ * c₁ + (192 : K) * c₁ * c₁ * c₁), ((((256 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (768 : K) * (v₂ : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ + (2304 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (768 : K) * (v₂ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ - (4608 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ + (6656 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (256 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ + (2304 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ - (6656 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ + (6144 : K) * c₁ * c₁ * c₁ * c₁)) / ((3 : K)))]⟩,
       ⟨4, 0, [c₂, (-(8 : K) * (v₂ : K) * c₁ * c₂), ((32 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₂ - (32 : K) * (v₂ : K) * c₁ * c₁ * c₂), (((-(256 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂ + (768 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂ - (512 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂)) / ((3 : K)))]⟩,
       ⟨4, 0, [(1 : K), (-(8 : K) * (v₃ : K) * c₁), ((32 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ - (32 : K) * (v₃ : K) * c₁ * c₁), (((-(256 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ + (768 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ - (512 : K) * (v₃ : K) * c₁ * c₁ * c₁)) / ((3 : K)))]⟩,
       ⟨1, 0, [c₁]⟩,
       ⟨1, 0, [c₂]⟩,
       ⟨4, 0, [(1 : K), ((8 : K) * (v₃ : K) * c₁), ((32 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ - (32 : K) * (v₃ : K) * c₁ * c₁), ((((256 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ - (768 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ + (512 : K) * (v₃ : K) * c₁ * c₁ * c₁)) / ((3 : K)))]⟩,
       ⟨1, 0, [c₁]⟩,
       ⟨4, 0, [c₂, (-(8 : K) * (v₂ : K) * c₁ * c₂), ((32 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₂ - (32 : K) * (v₂ : K) * c₁ * c₁ * c₂), (((-(256 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂ + (768 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂ - (512 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂)) / ((3 : K)))]⟩,
       ⟨4, 0, [(1 : K), (-(8 : K) * (v₃ : K) * c₁), ((32 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ - (32 : K) * (v₃ : K) * c₁ * c₁), (((-(256 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ + (768 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ - (512 : K) * (v₃ : K) * c₁ * c₁ * c₁)) / ((3 : K)))]⟩,
       ⟨4, 0, [(((-(2 : K) * c₁)) / (c₂)), (((-(16 : K) * (v₂ : K) * c₁ * c₁ + (16 : K) * (v₃ : K) * c₁ * c₁ - (16 : K) * c₁ * c₁)) / (c₂)), (((-(64 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ + (128 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ - (192 : K) * (v₂ : K) * c₁ * c₁ * c₁ - (64 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ + (192 : K) * (v₃ : K) * c₁ * c₁ * c₁ - (128 : K) * c₁ * c₁ * c₁)) / (c₂)), (((-(512 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (1536 : K) * (v₂ : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ - (3072 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (1536 : K) * (v₂ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ + (6144 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ - (5632 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (512 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ - (3072 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ + (5632 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ - (3072 : K) * c₁ * c₁ * c₁ * c₁)) / ((3 : K) * c₂))]⟩,
       ⟨4, 0, [(4 : K), ((16 : K) * (v₂ : K) * c₁ - (48 : K) * (v₃ : K) * c₁ + (16 : K) * c₁), (-(64 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ - (64 : K) * (v₂ : K) * c₁ * c₁ + (192 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ - (192 : K) * (v₃ : K) * c₁ * c₁), ((((512 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ - (512 : K) * (v₂ : K) * c₁ * c₁ * c₁ - (1536 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ + (4608 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ - (3072 : K) * (v₃ : K) * c₁ * c₁ * c₁)) / ((3 : K)))]⟩,
       ⟨4, 1, [((((8 : K) * c₁)) / (c₂)), ((((32 : K) * (v₂ : K) * c₁ * c₁ - (96 : K) * (v₃ : K) * c₁ * c₁ + (32 : K) * c₁ * c₁)) / (c₂)), (((-(128 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ - (128 : K) * (v₂ : K) * c₁ * c₁ * c₁ + (384 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ - (384 : K) * (v₃ : K) * c₁ * c₁ * c₁)) / (c₂)), ((((1024 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (1024 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (3072 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ + (9216 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ - (6144 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁)) / ((3 : K) * c₂))]⟩,
       ⟨1, 1, [(((-(8 : K) * c₁ * c₁)) / (c₂ * c₂))]⟩,
       ⟨4, 0, [(1 : K)]⟩,
       ⟨4, 2, [((((2 : K) * c₁ * c₁)) / (c₂ * c₂)), (((-(16 : K) * (v₃ : K) * c₁ * c₁ * c₁)) / (c₂ * c₂)), ((((64 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ - (64 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂)), (((-(512 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (1536 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (1024 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / ((3 : K) * c₂ * c₂))]⟩,
       ⟨4, 3, [((((2 : K) * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂)), (((-(16 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (16 : K) * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂)), ((((64 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (64 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂)), (((-(512 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (512 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / ((3 : K) * c₂ * c₂ * c₂))]⟩,
       ⟨1, 2, [((((2 : K) * c₁ * c₁)) / (c₂ * c₂))]⟩,
       ⟨4, 3, [(((-(2 : K) * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂)), ((((16 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (16 : K) * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂)), (((-(64 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (64 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂)), ((((512 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (512 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / ((3 : K) * c₂ * c₂ * c₂))]⟩,
       ⟨4, 3, [(((-(4 : K) * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂ * c₂)), (0 : K), ((((256 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨4, 3, [(((-(4 : K) * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂ * c₂)), ((((32 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂ * c₂)), (((-(128 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (128 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂ * c₂)), ((((1024 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (3072 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (2048 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / ((3 : K) * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨4, 4, [(((-(12 : K) * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂ * c₂)), ((((32 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (64 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (32 : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂ * c₂)), ((((384 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (1024 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (896 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (256 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (256 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (512 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂ * c₂)), (((-(11264 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (24576 : K) * (v₂ : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (24576 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (12288 : K) * (v₂ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (12288 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (13312 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (2048 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (18432 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (8192 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / ((3 : K) * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨4, 3, [(((-(4 : K) * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂)), ((((32 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂)), (((-(128 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (128 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂)), ((((1024 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (3072 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (2048 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / ((3 : K) * c₂ * c₂ * c₂))]⟩,
       ⟨4, 3, [((((12 : K) * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂)), ((((64 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (160 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ + (64 : K) * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂)), (((-(256 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (256 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (640 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (1664 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂)), ((((2048 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (12288 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (2048 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (5120 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (52224 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (22528 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / ((3 : K) * c₂ * c₂ * c₂))]⟩,
       ⟨4, 0, [(-(1 : K)), ((8 : K) * (v₃ : K) * c₁), (-(32 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ - (32 : K) * (v₃ : K) * c₁ * c₁), ((((256 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ + (768 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ + (512 : K) * (v₃ : K) * c₁ * c₁ * c₁)) / ((3 : K)))]⟩,
       ⟨4, 1, [(-(3 : K)), ((8 : K) * (v₂ : K) * c₁ + (16 : K) * (v₃ : K) * c₁ + (8 : K) * c₁), ((96 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ - (256 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ + (224 : K) * (v₂ : K) * c₁ * c₁ + (64 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ - (128 : K) * (v₃ : K) * c₁ * c₁ + (128 : K) * c₁ * c₁), (((-(2816 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ + (6144 : K) * (v₂ : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ - (6144 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ - (3072 : K) * (v₂ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ + (4608 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ - (3328 : K) * (v₂ : K) * c₁ * c₁ * c₁ + (512 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ - (1536 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ - (512 : K) * (v₃ : K) * c₁ * c₁ * c₁)) / ((3 : K)))]⟩,
       ⟨4, 0, [((((3 : K) * c₂)) / (c₁)), ((16 : K) * (v₂ : K) * c₂ - (40 : K) * (v₃ : K) * c₂ + (16 : K) * c₂), (-(64 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₂ - (64 : K) * (v₂ : K) * c₁ * c₂ + (160 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₂ - (224 : K) * (v₃ : K) * c₁ * c₂), ((((512 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₂ - (512 : K) * (v₂ : K) * c₁ * c₁ * c₂ - (1280 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₂ + (5376 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₂ - (2560 : K) * (v₃ : K) * c₁ * c₁ * c₂)) / ((3 : K)))]⟩,
       ⟨4, 0, [(-(1 : K)), (-(8 : K) * (v₃ : K) * c₁), (-(32 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ + (32 : K) * (v₃ : K) * c₁ * c₁), (((-(256 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ + (768 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ - (512 : K) * (v₃ : K) * c₁ * c₁ * c₁)) / ((3 : K)))]⟩,
       ⟨4, -1, [(((-(1 : K))) / ((3 : K))), (((-(8 : K) * (v₂ : K) * c₁ - (16 : K) * (v₃ : K) * c₁ - (8 : K) * c₁)) / ((9 : K))), (((-(352 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ + (512 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ - (800 : K) * (v₂ : K) * c₁ * c₁ - (448 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ + (128 : K) * (v₃ : K) * c₁ * c₁ - (448 : K) * c₁ * c₁)) / ((27 : K))), ((((3328 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ - (18432 : K) * (v₂ : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ + (1536 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ + (24576 : K) * (v₂ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ - (23040 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ - (8448 : K) * (v₂ : K) * c₁ * c₁ * c₁ - (11776 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ + (7680 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ - (7680 : K) * (v₃ : K) * c₁ * c₁ * c₁ - (6656 : K) * c₁ * c₁ * c₁)) / ((81 : K)))]⟩,
       ⟨4, 0, [((c₁) / ((3 : K) * c₂)), (((-(16 : K) * (v₂ : K) * c₁ * c₁ + (40 : K) * (v₃ : K) * c₁ * c₁ - (16 : K) * c₁ * c₁)) / ((9 : K) * c₂)), ((((448 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ - (1280 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ + (704 : K) * (v₂ : K) * c₁ * c₁ * c₁ + (1120 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ - (608 : K) * (v₃ : K) * c₁ * c₁ * c₁ + (256 : K) * c₁ * c₁ * c₁)) / ((27 : K) * c₂)), (((-(11776 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (46080 : K) * (v₂ : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ - (24576 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (61440 : K) * (v₂ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ + (55296 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ - (16896 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (29440 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ - (23808 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ + (16896 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ - (4096 : K) * c₁ * c₁ * c₁ * c₁)) / ((81 : K) * c₂))]⟩,
       ⟨⟨4, 0, [(-(6 : K)), (-(48 : K) * (v₃ : K) * c₁), (-(192 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ + (192 : K) * (v₃ : K) * c₁ * c₁), (-(512 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ + (1536 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ - (1024 : K) * (v₃ : K) * c₁ * c₁ * c₁)]⟩, ⟨4, 0, [(-(2 : K) * c₁), (((-(16 : K) * (v₂ : K) * c₁ * c₁ - (32 : K) * (v₃ : K) * c₁ * c₁ - (16 : K) * c₁ * c₁)) / ((3 : K))), (((-(704 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ + (1024 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ - (1600 : K) * (v₂ : K) * c₁ * c₁ * c₁ - (896 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ + (256 : K) * (v₃ : K) * c₁ * c₁ * c₁ - (896 : K) * c₁ * c₁ * c₁)) / ((9 : K))), ((((6656 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (36864 : K) * (v₂ : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ + (3072 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (49152 : K) * (v₂ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ - (46080 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ - (16896 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (23552 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ + (15360 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ - (15360 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ - (13312 : K) * c₁ * c₁ * c₁ * c₁)) / ((27 : K)))]⟩, ⟨4, 0, [(((2 : K)) / (c₂)), ((((16 : K) * (v₃ : K) * c₁ - (16 : K) * c₁)) / (c₂)), ((((64 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ - (192 : K) * (v₃ : K) * c₁ * c₁)) / (c₂)), ((((512 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ - (3072 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ + (2560 : K) * (v₃ : K) * c₁ * c₁ * c₁)) / ((3 : K) * c₂))]⟩, ⟨4, 0, [((((2 : K) * c₁)) / ((3 : K) * c₂)), ((((16 : K) * (v₂ : K) * c₁ * c₁ + (32 : K) * (v₃ : K) * c₁ * c₁ + (16 : K) * c₁ * c₁)) / ((9 : K) * c₂)), ((((704 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ - (1024 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ + (1600 : K) * (v₂ : K) * c₁ * c₁ * c₁ + (896 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ - (256 : K) * (v₃ : K) * c₁ * c₁ * c₁ + (896 : K) * c₁ * c₁ * c₁)) / ((27 : K) * c₂)), (((-(6656 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (36864 : K) * (v₂ : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ - (3072 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (49152 : K) * (v₂ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ + (46080 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ + (16896 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (23552 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ - (15360 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ + (15360 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ + (13312 : K) * c₁ * c₁ * c₁ * c₁)) / ((81 : K) * c₂))]⟩⟩,
       ⟨⟨4, 0, [(-(1 : K)), ((8 : K) * (v₃ : K) * c₁), (-(32 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ - (32 : K) * (v₃ : K) * c₁ * c₁), ((((256 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ + (768 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ + (512 : K) * (v₃ : K) * c₁ * c₁ * c₁)) / ((3 : K)))]⟩, ⟨4, -1, [((c₂) / ((24 : K))), (((-(2 : K) * (v₂ : K) * c₁ * c₂ + (2 : K) * (v₃ : K) * c₁ * c₂ + c₁ * c₂)) / ((9 : K))), ((((56 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₂ - (112 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₂ + (40 : K) * (v₂ : K) * c₁ * c₁ * c₂ + (56 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₂ + (56 : K) * (v₃ : K) * c₁ * c₁ * c₂ - (16 : K) * c₁ * c₁ * c₂)) / ((27 : K))), (((-(1472 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂ + (4416 : K) * (v₂ : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₂ - (1728 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂ - (4416 : K) * (v₂ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₂ + (1536 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₂ + (1472 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₂ + (192 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₂ + (384 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₂ + (256 : K) * c₁ * c₁ * c₁ * c₂)) / ((81 : K)))]⟩, ⟨4, 1, [(((-(8 : K) * c₁)) / (c₂ * c₂))]⟩, ⟨4, 0, [((c₁) / ((3 : K) * c₂)), (((-(16 : K) * (v₂ : K) * c₁ * c₁ + (40 : K) * (v₃ : K) * c₁ * c₁ - (16 : K) * c₁ * c₁)) / ((9 : K) * c₂)), ((((448 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ - (1280 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ + (704 : K) * (v₂ : K) * c₁ * c₁ * c₁ + (1120 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ - (608 : K) * (v₃ : K) * c₁ * c₁ * c₁ + (256 : K) * c₁ * c₁ * c₁)) / ((27 : K) * c₂)), (((-(11776 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (46080 : K) * (v₂ : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ - (24576 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (61440 : K) * (v₂ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ + (55296 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ - (16896 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (29440 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ - (23808 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ + (16896 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ - (4096 : K) * c₁ * c₁ * c₁ * c₁)) / ((81 : K) * c₂))]⟩⟩,
       ⟨⟨2, 1, [(-(3 : K)), ((8 : K) * (v₂ : K) * c₁ + (16 : K) * (v₃ : K) * c₁ + (8 : K) * c₁)]⟩, ⟨2, 2, [(-(6 : K) * c₁), ((16 : K) * (v₂ : K) * c₁ * c₁ + (32 : K) * (v₃ : K) * c₁ * c₁ + (16 : K) * c₁ * c₁)]⟩, ⟨2, 1, [(((3 : K)) / (c₂)), ((((16 : K) * (v₂ : K) * c₁ - (40 : K) * (v₃ : K) * c₁ - (8 : K) * c₁)) / (c₂))]⟩, ⟨2, 2, [((((6 : K) * c₁)) / (c₂)), ((((32 : K) * (v₂ : K) * c₁ * c₁ - (80 : K) * (v₃ : K) * c₁ * c₁ + (32 : K) * c₁ * c₁)) / (c₂))]⟩⟩⟩ := by
  dsimp (config := { zeta := true, beta := true, iota := true, proj := true }) only [B1StepStgCond]
  try generalize h__d1 : (((38 : K) * s * (v₂ : K)) - ((19 : K) * s * (v₃ : K)) + ((38 : K) * s) - ((18 : K) * (v₂ : K)) + ((6 : K) * (v₃ : K)) - (18 : K)) = d__1 at *
  try generalize h__d2 : (((36 : K) * s * (v₂ : K)) - ((36 : K) * s * (v₃ : K)) + ((36 : K) * s) - ((19 : K) * (v₃ : K))) = d__2 at *
  try generalize h__d3 : (((3 : K) * (v₂ : K)) - (v₃ : K) + (3 : K)) = d__3 at *
  try generalize h__d4 : (((76 : K) * s) + (81 : K)) = d__4 at *
  try generalize h__d5 : (s - (21 : K)) = d__5 at *
  try generalize h__d6 : (s + (1 : K)) = d__6 at *
  try generalize h__d7 : (s - (1 : K)) = d__7 at *
  try generalize h__d8 : (s - (2 : K)) = d__8 at *
  try generalize h__d9 : (s - (3 : K)) = d__9 at *
  refine ⟨⟨by omega, by omega, by omega, by omega, by omega, by omega,
      by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
      by omega, by omega, by omega, by omega⟩,
     ⟨by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero ((by norm_num : (-2 : K) ≠ 0)) (hc2))⟩, by b1_jp,
      (by b1_om), by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero (hc1) (mul_ne_zero (hc2) hc2))⟩, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-3 : K) ≠ 0)) hc1) hc1) (hc2))⟩, by b1_jp,
      (by b1_om), by b1_jp⟩,
     ⟨⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-24 : K) ≠ 0)) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-24 : K) ≠ 0)) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-24 : K) ≠ 0)) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero ((by norm_num : (-12 : K) ≠ 0)) hc1) (hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero ((by norm_num : (-12 : K) ≠ 0)) hc1) (hc2)), by b1_om, by b1_om, by b1_eq⟩,
      by b1_jp,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (2 : K) ≠ 0)) hc1) hc1) (mul_ne_zero (hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩⟩,
     ⟨by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev⟩,
     ⟨by b1_jp, ⟨by b1_om, by b1_om, by b1_om, by b1_zto, by b1_nz_goal (by norm_num : (4 : K) ≠ 0)⟩, by b1_jp, by b1_jp,
      by b1_jp, (by b1_om), by b1_jp,
      by b1_jp, by b1_jp, (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_zto, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-12 : K) ≠ 0)) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2) hc2))⟩, by b1_jp,
      (by b1_om), by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_zto, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (12 : K) ≠ 0)) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2))⟩, by b1_jp⟩,
     ⟨⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (4 : K) ≠ 0)) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (4 : K) ≠ 0)) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (4 : K) ≠ 0)) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (by norm_num : (-1 : K) ≠ 0), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (by norm_num : (-3 : K) ≠ 0), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero ((by norm_num : (3 : K) ≠ 0)) hc2) (hc1)), by b1_om, by b1_om, by b1_eq⟩,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp⟩⟩

set_option linter.unusedVariables false in
set_option maxHeartbeats 2400000 in
private theorem c1a_Bm_eq1_L1_cond {K : Type u} [Field K] [CharZero K]
    (v₁ v₂ v₃ : ℤ) {c₁ c₂ s : K}
    (hc1 : c₁ ≠ 0) (hc2 : c₂ ≠ 0) (hs : s ≠ 0)
    (hv1 : v₁ = -v₂ + v₃ - 2)
    (hv2 : v₂ ≤ -2)
    (hv3 : v₃ ≠ 0)
    (hha : 3 * v₂ - v₃ + 3 ≠ 0)
    (hv_nz1 : (v₃ : K) ≠ 0)
    (hv_nz2 : (((3 : K) * (v₂ : K)) - (v₃ : K) + (3 : K)) ≠ 0)
    (hs_nz1 : (((36 : K) * s * (v₂ : K)) - ((36 : K) * s * (v₃ : K)) + ((36 : K) * s) - ((19 : K) * (v₃ : K))) ≠ 0)
    (hs_nz2 : (((38 : K) * s * (v₂ : K)) - ((19 : K) * s * (v₃ : K)) + ((38 : K) * s) - ((18 : K) * (v₂ : K)) + ((6 : K) * (v₃ : K)) - (18 : K)) ≠ 0)
    (hs_nz3 : (((76 : K) * s) + (81 : K)) ≠ 0)
    (hs_nz4 : (s + (1 : K)) ≠ 0)
    (hs_nz5 : (s - (1 : K)) ≠ 0)
    (hs_nz6 : (s - (2 : K)) ≠ 0)
    (hs_nz7 : (s - (21 : K)) ≠ 0)
    (hs_nz8 : (s - (3 : K)) ≠ 0) :
    B1StepStgCond ⟨.XE (.TL), .XR, .XE (.TL), .XL, .XL, .XE (.TR), .XL, .XE (.TE 0), .XL, .XL, .XL, .XR, .XR, .XE (.TE 0), .XE (.TE 0), .XE (.TE 0)⟩ (-v₂ + v₃ - 2) (v₂) (v₃) (c₁) c₂
      ⟨(-v₃), (v₁ - v₃ + 1), (-v₂), (v₁ - v₂)⟩ ⟨(-v₃), 0, (-v₂), (-v₂ + v₃ - 1)⟩ ⟨(-v₃), 0, (-v₂), (-v₂ + v₃ - 1)⟩
      ⟨⟨4, 0, [(-(6 : K)), (-(48 : K) * (v₃ : K) * c₁), (-(192 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ + (192 : K) * (v₃ : K) * c₁ * c₁), (-(512 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ + (1536 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ - (1024 : K) * (v₃ : K) * c₁ * c₁ * c₁)]⟩, ⟨4, 0, [(-(2 : K) * c₁), (((-(16 : K) * (v₂ : K) * c₁ * c₁ - (32 : K) * (v₃ : K) * c₁ * c₁ - (16 : K) * c₁ * c₁)) / ((3 : K))), (((-(704 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ + (1024 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ - (1600 : K) * (v₂ : K) * c₁ * c₁ * c₁ - (896 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ + (256 : K) * (v₃ : K) * c₁ * c₁ * c₁ - (896 : K) * c₁ * c₁ * c₁)) / ((9 : K))), ((((6656 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (36864 : K) * (v₂ : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ + (3072 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (49152 : K) * (v₂ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ - (46080 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ - (16896 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (23552 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ + (15360 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ - (15360 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ - (13312 : K) * c₁ * c₁ * c₁ * c₁)) / ((27 : K)))]⟩, ⟨4, 0, [(((2 : K)) / (c₂)), ((((16 : K) * (v₃ : K) * c₁ - (16 : K) * c₁)) / (c₂)), ((((64 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ - (192 : K) * (v₃ : K) * c₁ * c₁)) / (c₂)), ((((512 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ - (3072 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ + (2560 : K) * (v₃ : K) * c₁ * c₁ * c₁)) / ((3 : K) * c₂))]⟩, ⟨4, 0, [((((2 : K) * c₁)) / ((3 : K) * c₂)), ((((16 : K) * (v₂ : K) * c₁ * c₁ + (32 : K) * (v₃ : K) * c₁ * c₁ + (16 : K) * c₁ * c₁)) / ((9 : K) * c₂)), ((((704 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ - (1024 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ + (1600 : K) * (v₂ : K) * c₁ * c₁ * c₁ + (896 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ - (256 : K) * (v₃ : K) * c₁ * c₁ * c₁ + (896 : K) * c₁ * c₁ * c₁)) / ((27 : K) * c₂)), (((-(6656 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (36864 : K) * (v₂ : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ - (3072 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (49152 : K) * (v₂ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ + (46080 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ + (16896 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (23552 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ - (15360 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ + (15360 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ + (13312 : K) * c₁ * c₁ * c₁ * c₁)) / ((81 : K) * c₂))]⟩⟩
      ⟨⟨4, 0, [(-(4 : K))]⟩, ⟨4, 1, [(((-(4 : K) * c₁)) / ((3 : K)))]⟩, ⟨4, 0, [(((3 : K)) / (c₂))]⟩, ⟨4, 1, [((c₁) / (c₂))]⟩⟩
      ⟨⟨4, 0, [(-(2 : K))]⟩, ⟨4, 1, [(-(6 : K) * c₁)]⟩, ⟨4, 0, [(((1 : K)) / (c₂))]⟩, ⟨4, 1, [((((3 : K) * c₁)) / (c₂))]⟩⟩
      ⟨(-v₃), (v₁ - v₃ + 1), (-v₂), (v₁ - v₂)⟩ ⟨(-v₃), (v₁ + v₂ - v₃ + 2), (-2 * v₂ - 1), (v₁ - v₂)⟩ ⟨(-v₃), (-v₁ + v₃ - 1), (-v₂), (-v₁ - v₂ + 2 * v₃ - 2)⟩
      ⟨⟨4, 0, [(((-(4 : K) * c₁)) / (c₂)), (((-(32 : K) * (v₂ : K) * c₁ * c₁ - (160 : K) * (v₃ : K) * c₁ * c₁ - (32 : K) * c₁ * c₁)) / ((3 : K) * c₂)), (((-(1408 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ + (1280 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ - (3200 : K) * (v₂ : K) * c₁ * c₁ * c₁ - (4480 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ + (896 : K) * (v₃ : K) * c₁ * c₁ * c₁ - (1792 : K) * c₁ * c₁ * c₁)) / ((9 : K) * c₂)), ((((13312 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (107520 : K) * (v₂ : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ + (6144 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (138240 : K) * (v₂ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ - (159744 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ - (33792 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (117760 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ + (79872 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ - (82944 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ - (26624 : K) * c₁ * c₁ * c₁ * c₁)) / ((27 : K) * c₂))]⟩,
       ⟨4, 1, [(((-(4 : K) * c₁)) / (c₂))]⟩,
       ⟨4, 1, [(((-(6 : K) * c₁)) / (c₂))]⟩,
       ⟨4, 0, [(24 : K), ((192 : K) * (v₃ : K) * c₁), ((768 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ - (768 : K) * (v₃ : K) * c₁ * c₁), ((2048 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ - (6144 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ + (4096 : K) * (v₃ : K) * c₁ * c₁ * c₁)]⟩,
       ⟨4, 0, [(((-(4 : K))) / (c₂)), (((-(32 : K) * (v₃ : K) * c₁ + (140 : K) * c₁)) / (c₂)), (((-(128 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ + (1248 : K) * (v₃ : K) * c₁ * c₁)) / (c₂)), (((-(1024 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ + (16512 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ - (15488 : K) * (v₃ : K) * c₁ * c₁ * c₁)) / ((3 : K) * c₂))]⟩,
       ⟨4, 1, [(((-(54 : K) * c₁)) / (c₂ * c₂)), (((-(432 : K) * (v₃ : K) * c₁ * c₁)) / (c₂ * c₂)), (((-(1728 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ + (1728 : K) * (v₃ : K) * c₁ * c₁ * c₁)) / (c₂ * c₂)), (((-(4608 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ + (13824 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ - (9216 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂))]⟩,
       ⟨4, 0, [((((2 : K) * c₁)) / ((3 : K) * c₂ * c₂)), ((((16 : K) * (v₂ : K) * c₁ * c₁ + (32 : K) * (v₃ : K) * c₁ * c₁ - (146 : K) * c₁ * c₁)) / ((9 : K) * c₂ * c₂)), ((((704 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ - (1024 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ + (304 : K) * (v₂ : K) * c₁ * c₁ * c₁ + (896 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ - (2848 : K) * (v₃ : K) * c₁ * c₁ * c₁ - (400 : K) * c₁ * c₁ * c₁)) / ((27 : K) * c₂ * c₂)), (((-(6656 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (36864 : K) * (v₂ : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ - (60096 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (49152 : K) * (v₂ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ + (129024 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ - (112704 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (23552 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ - (87936 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ + (36096 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ - (59264 : K) * c₁ * c₁ * c₁ * c₁)) / ((81 : K) * c₂ * c₂))]⟩,
       ⟨4, 2, [((((3 : K) * c₁ * c₁)) / (c₂ * c₂))]⟩,
       ⟨4, 0, [(((-(32 : K) * c₁)) / (c₂)), (((-(256 : K) * (v₂ : K) * c₁ * c₁ - (1280 : K) * (v₃ : K) * c₁ * c₁ - (256 : K) * c₁ * c₁)) / ((3 : K) * c₂)), (((-(11264 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ + (10240 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ - (25600 : K) * (v₂ : K) * c₁ * c₁ * c₁ - (35840 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ + (7168 : K) * (v₃ : K) * c₁ * c₁ * c₁ - (14336 : K) * c₁ * c₁ * c₁)) / ((9 : K) * c₂)), ((((106496 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (860160 : K) * (v₂ : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ + (49152 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (1105920 : K) * (v₂ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ - (1277952 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ - (270336 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (942080 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ + (638976 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ - (663552 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ - (212992 : K) * c₁ * c₁ * c₁ * c₁)) / ((27 : K) * c₂))]⟩,
       ⟨4, 2, [(((-(4 : K) * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂)), (((-(32 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (64 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ - (32 : K) * c₁ * c₁ * c₁ * c₁)) / ((3 : K) * c₂ * c₂ * c₂)), (((-(1408 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (2048 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (3200 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (1792 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (512 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (1792 : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / ((9 : K) * c₂ * c₂ * c₂)), ((((13312 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (73728 : K) * (v₂ : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (6144 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (98304 : K) * (v₂ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (92160 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (33792 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (47104 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (30720 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (30720 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (26624 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / ((27 : K) * c₂ * c₂ * c₂))]⟩,
       ⟨4, 2, [((((24 : K) * c₁ * c₁ * c₁)) / (c₂ * c₂)), ((((64 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (128 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ + (64 : K) * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂)), ((((2816 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (4096 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (6400 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (3584 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (1024 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (3584 : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / ((3 : K) * c₂ * c₂)), (((-(26624 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (147456 : K) * (v₂ : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (12288 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (196608 : K) * (v₂ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (184320 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (67584 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (94208 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (61440 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (61440 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (53248 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / ((9 : K) * c₂ * c₂))]⟩,
       ⟨4, 2, [(((-(144 : K) * c₁ * c₁)) / (c₂)), (((-(1152 : K) * (v₃ : K) * c₁ * c₁ * c₁)) / (c₂)), (((-(4608 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ + (4608 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁)) / (c₂)), (((-(12288 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (36864 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (24576 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / (c₂))]⟩,
       ⟨4, 1, [(((-(16 : K) * c₁ * c₁)) / ((9 : K) * c₂)), (((-(128 : K) * (v₂ : K) * c₁ * c₁ * c₁ - (256 : K) * (v₃ : K) * c₁ * c₁ * c₁ - (1424 : K) * c₁ * c₁ * c₁)) / ((27 : K) * c₂)), (((-(5632 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (8192 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ - (23168 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (7168 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ - (18688 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ - (17536 : K) * c₁ * c₁ * c₁ * c₁)) / ((81 : K) * c₂)), ((((53248 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (294912 : K) * (v₂ : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (431616 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (393216 : K) * (v₂ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (294912 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (1171968 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (188416 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (457728 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (43008 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (687104 : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / ((243 : K) * c₂))]⟩,
       ⟨4, 2, [(((-(96 : K) * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂)), (((-(256 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (1280 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ - (256 : K) * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂)), (((-(11264 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (10240 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (25600 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (35840 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (7168 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (14336 : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / ((3 : K) * c₂ * c₂ * c₂)), ((((106496 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (860160 : K) * (v₂ : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (49152 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (1105920 : K) * (v₂ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (1277952 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (270336 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (942080 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (638976 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (663552 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (212992 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / ((9 : K) * c₂ * c₂ * c₂))]⟩,
       ⟨4, 0, [((8 : K) * c₁), ((((64 : K) * (v₂ : K) * c₁ * c₁ + (128 : K) * (v₃ : K) * c₁ * c₁ + (64 : K) * c₁ * c₁)) / ((3 : K))), ((((2816 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ - (4096 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ + (6400 : K) * (v₂ : K) * c₁ * c₁ * c₁ + (3584 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ - (1024 : K) * (v₃ : K) * c₁ * c₁ * c₁ + (3584 : K) * c₁ * c₁ * c₁)) / ((9 : K))), (((-(26624 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (147456 : K) * (v₂ : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ - (12288 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (196608 : K) * (v₂ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ + (184320 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ + (67584 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (94208 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ - (61440 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ + (61440 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ + (53248 : K) * c₁ * c₁ * c₁ * c₁)) / ((27 : K)))]⟩,
       ⟨4, 0, [(((-(4 : K) * c₁)) / ((3 : K) * c₂)), (((-(32 : K) * (v₂ : K) * c₁ * c₁ - (64 : K) * (v₃ : K) * c₁ * c₁ - (32 : K) * c₁ * c₁)) / ((9 : K) * c₂)), (((-(1408 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ + (2048 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ - (3200 : K) * (v₂ : K) * c₁ * c₁ * c₁ - (1792 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ + (512 : K) * (v₃ : K) * c₁ * c₁ * c₁ - (1792 : K) * c₁ * c₁ * c₁)) / ((27 : K) * c₂)), ((((13312 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (73728 : K) * (v₂ : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ + (6144 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (98304 : K) * (v₂ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ - (92160 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ - (33792 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (47104 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ + (30720 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ - (30720 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ - (26624 : K) * c₁ * c₁ * c₁ * c₁)) / ((81 : K) * c₂))]⟩,
       ⟨4, -1, [(((-c₂ * c₂)) / ((54 : K) * c₁)), ((((8 : K) * (v₃ : K) * c₂ * c₂ - (27 : K) * c₂ * c₂)) / ((54 : K))), (((-(16 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₂ * c₂ + (92 : K) * (v₃ : K) * c₁ * c₂ * c₂)) / ((27 : K))), ((((128 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₂ * c₂ - (912 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₂ * c₂ - (1040 : K) * (v₃ : K) * c₁ * c₁ * c₂ * c₂)) / ((81 : K)))]⟩,
       ⟨4, 2, [((((9 : K) * c₁)) / ((2 : K))), (-(12 : K) * (v₂ : K) * c₁ * c₁ - (24 : K) * (v₃ : K) * c₁ * c₁ - (12 : K) * c₁ * c₁), (-(144 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ + (384 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ - (336 : K) * (v₂ : K) * c₁ * c₁ * c₁ - (96 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ + (192 : K) * (v₃ : K) * c₁ * c₁ * c₁ - (192 : K) * c₁ * c₁ * c₁), ((1408 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (3072 : K) * (v₂ : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ + (3072 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (1536 : K) * (v₂ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ - (2304 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ + (1664 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (256 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ + (768 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ + (256 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁)]⟩,
       ⟨4, 0, [(1 : K), (-(35 : K) * c₁)]⟩,
       ⟨4, 0, [(1 : K), ((27 : K) * c₁)]⟩,
       ⟨4, 0, [(1 : K), (-(27 : K) * c₁)]⟩,
       ⟨4, 0, [c₁, ((35 : K) * (v₂ : K) * c₁ * c₁ - (35 : K) * (v₃ : K) * c₁ * c₁ + (70 : K) * c₁ * c₁), ((((1225 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ - (2450 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ + (6125 : K) * (v₂ : K) * c₁ * c₁ * c₁ + (1225 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ - (6125 : K) * (v₃ : K) * c₁ * c₁ * c₁ + (7350 : K) * c₁ * c₁ * c₁)) / ((2 : K))), ((((42875 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (128625 : K) * (v₂ : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ + (385875 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (128625 : K) * (v₂ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ - (771750 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ + (1114750 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (42875 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ + (385875 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ - (1114750 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ + (1029000 : K) * c₁ * c₁ * c₁ * c₁)) / ((6 : K)))]⟩,
       ⟨4, 0, [c₂, (-(35 : K) * (v₂ : K) * c₁ * c₂), ((((1225 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₂ - (1225 : K) * (v₂ : K) * c₁ * c₁ * c₂)) / ((2 : K))), (((-(42875 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂ + (128625 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂ - (85750 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂)) / ((6 : K)))]⟩,
       ⟨4, 0, [(1 : K), (-(35 : K) * (v₃ : K) * c₁), ((((1225 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ - (1225 : K) * (v₃ : K) * c₁ * c₁)) / ((2 : K))), (((-(42875 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ + (128625 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ - (85750 : K) * (v₃ : K) * c₁ * c₁ * c₁)) / ((6 : K)))]⟩,
       ⟨1, 0, [c₁]⟩,
       ⟨1, 0, [c₂]⟩,
       ⟨4, 0, [(1 : K), ((27 : K) * (v₃ : K) * c₁), ((((729 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ - (729 : K) * (v₃ : K) * c₁ * c₁)) / ((2 : K))), ((((6561 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ - (19683 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ + (13122 : K) * (v₃ : K) * c₁ * c₁ * c₁)) / ((2 : K)))]⟩,
       ⟨1, 0, [c₁]⟩,
       ⟨4, 0, [c₂, (-(27 : K) * (v₂ : K) * c₁ * c₂), ((((729 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₂ - (729 : K) * (v₂ : K) * c₁ * c₁ * c₂)) / ((2 : K))), (((-(6561 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂ + (19683 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂ - (13122 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂)) / ((2 : K)))]⟩,
       ⟨4, 0, [(1 : K), (-(27 : K) * (v₃ : K) * c₁), ((((729 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ - (729 : K) * (v₃ : K) * c₁ * c₁)) / ((2 : K))), (((-(6561 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ + (19683 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ - (13122 : K) * (v₃ : K) * c₁ * c₁ * c₁)) / ((2 : K)))]⟩,
       ⟨4, 0, [(((-(4 : K) * c₁)) / (c₂)), (((-(140 : K) * (v₂ : K) * c₁ * c₁ + (108 : K) * (v₃ : K) * c₁ * c₁ - (140 : K) * c₁ * c₁)) / (c₂)), (((-(2450 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ + (3780 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ - (7350 : K) * (v₂ : K) * c₁ * c₁ * c₁ - (1458 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ + (6358 : K) * (v₃ : K) * c₁ * c₁ * c₁ - (4900 : K) * c₁ * c₁ * c₁)) / (c₂)), (((-(85750 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (198450 : K) * (v₂ : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ - (514500 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (153090 : K) * (v₂ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ + (866040 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ - (943250 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (39366 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ - (361908 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ + (837042 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ - (514500 : K) * c₁ * c₁ * c₁ * c₁)) / ((3 : K) * c₂))]⟩,
       ⟨4, 0, [(20 : K), ((140 : K) * (v₂ : K) * c₁ - (680 : K) * (v₃ : K) * c₁ + (140 : K) * c₁), (-(2450 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ + (1120 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ - (2450 : K) * (v₂ : K) * c₁ * c₁ + (8620 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ - (14220 : K) * (v₃ : K) * c₁ * c₁), ((((85750 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ - (58800 : K) * (v₂ : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ + (13440 : K) * (v₂ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ - (72240 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ - (85750 : K) * (v₂ : K) * c₁ * c₁ * c₁ - (237220 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ + (1269420 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ - (1032200 : K) * (v₃ : K) * c₁ * c₁ * c₁)) / ((3 : K)))]⟩,
       ⟨4, 0, [((((80 : K) * c₁)) / ((3 : K) * c₂)), ((((2320 : K) * (v₂ : K) * c₁ * c₁ - (6880 : K) * (v₃ : K) * c₁ * c₁ + (2320 : K) * c₁ * c₁)) / ((9 : K) * c₂)), (((-(46600 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ - (39040 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ + (2680 : K) * (v₂ : K) * c₁ * c₁ * c₁ + (215600 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ - (560560 : K) * (v₃ : K) * c₁ * c₁ * c₁ + (49280 : K) * c₁ * c₁ * c₁)) / ((27 : K) * c₂)), ((((2706520 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (5463360 : K) * (v₂ : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ + (401280 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (6576000 : K) * (v₂ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ - (13544640 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ - (1020120 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (6288400 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ + (41173680 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ - (44510880 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ + (1285120 : K) * c₁ * c₁ * c₁ * c₁)) / ((81 : K) * c₂))]⟩,
       ⟨1, 1, [(((-(54 : K) * c₁ * c₁)) / (c₂ * c₂))]⟩,
       ⟨4, 0, [(1 : K)]⟩,
       ⟨4, 2, [((((3 : K) * c₁ * c₁)) / (c₂ * c₂)), (((-(81 : K) * (v₃ : K) * c₁ * c₁ * c₁)) / (c₂ * c₂)), ((((2187 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ - (2187 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁)) / ((2 : K) * c₂ * c₂)), (((-(19683 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (59049 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (39366 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / ((2 : K) * c₂ * c₂))]⟩,
       ⟨4, 2, [((((2 : K) * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂)), (((-(146 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (32 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ - (146 : K) * c₁ * c₁ * c₁ * c₁)) / ((3 : K) * c₂ * c₂ * c₂)), ((((5969 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (3616 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (5569 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (896 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (2848 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (400 : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / ((9 : K) * c₂ * c₂ * c₂)), (((-(188339 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (224784 : K) * (v₂ : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (84720 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (121728 : K) * (v₂ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (254736 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (44355 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (23552 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (87936 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (36096 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (59264 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / ((27 : K) * c₂ * c₂ * c₂))]⟩,
       ⟨4, 2, [((((3 : K) * c₁ * c₁)) / (c₂ * c₂))]⟩,
       ⟨4, 2, [(((-(2 : K) * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂)), ((((146 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (32 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ + (146 : K) * c₁ * c₁ * c₁ * c₁)) / ((3 : K) * c₂ * c₂ * c₂)), (((-(5969 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (3616 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (5569 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (896 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (2848 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (400 : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / ((9 : K) * c₂ * c₂ * c₂)), ((((188339 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (224784 : K) * (v₂ : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (84720 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (121728 : K) * (v₂ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (254736 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (44355 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (23552 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (87936 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (36096 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (59264 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / ((27 : K) * c₂ * c₂ * c₂))]⟩,
       ⟨4, 2, [(((-(8 : K) * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂ * c₂)), (((-(256 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (128 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (256 : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / ((3 : K) * c₂ * c₂ * c₂ * c₂)), (((-(6656 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (1024 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (31936 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (3584 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (70600 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (25280 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / ((9 : K) * c₂ * c₂ * c₂ * c₂)), (((-(77824 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (86016 : K) * (v₂ : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (890880 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (110592 : K) * (v₂ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (1903872 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (3230400 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (94208 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (1137792 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (3598272 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (2417344 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / ((27 : K) * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨4, 2, [(((-(8 : K) * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂ * c₂)), (((-(256 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (520 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (256 : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / ((3 : K) * c₂ * c₂ * c₂ * c₂)), (((-(6656 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (21760 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (31936 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (19460 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (65092 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (25280 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / ((9 : K) * c₂ * c₂ * c₂ * c₂)), (((-(77824 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (453120 : K) * (v₂ : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (890880 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (812160 : K) * (v₂ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (3650880 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (3230400 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (484780 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (3714756 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (6223320 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (2417344 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / ((27 : K) * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨2, 2, [(((-(152 : K) * c₁ * c₁ * c₁ * c₁)) / ((3 : K) * c₂ * c₂ * c₂ * c₂)), ((((6520 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (1504 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (6520 : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / ((9 : K) * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨4, 2, [(((-(16 : K) * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂)), (((-(1292 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (260 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ - (1292 : K) * c₁ * c₁ * c₁ * c₁)) / ((3 : K) * c₂ * c₂ * c₂)), (((-(67558 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (4640 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (201650 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (9730 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (125198 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (134092 : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / ((9 : K) * c₂ * c₂ * c₂)), (((-(2301938 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (40320 : K) * (v₂ : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (13885356 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (172560 : K) * (v₂ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (11714076 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (25501542 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (242390 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (968658 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (14819496 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (13918124 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / ((27 : K) * c₂ * c₂ * c₂))]⟩,
       ⟨4, 2, [((((64 : K) * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂)), ((((1028 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (6620 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ + (1028 : K) * c₁ * c₁ * c₁ * c₁)) / ((3 : K) * c₂ * c₂ * c₂)), (((-(114158 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (34400 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (198970 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (205870 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (960242 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (84812 : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / ((9 : K) * c₂ * c₂ * c₂)), ((((404582 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (5423040 : K) * (v₂ : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (13484076 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (6403440 : K) * (v₂ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (17052084 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (26521662 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (6046010 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (85344702 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (44912904 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (12633004 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / ((27 : K) * c₂ * c₂ * c₂))]⟩,
       ⟨4, 0, [(-(1 : K)), ((27 : K) * (v₃ : K) * c₁), (((-(729 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ - (729 : K) * (v₃ : K) * c₁ * c₁)) / ((2 : K))), ((((6561 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ + (19683 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ + (13122 : K) * (v₃ : K) * c₁ * c₁ * c₁)) / ((2 : K)))]⟩,
       ⟨2, 0, [(((-(19 : K))) / ((3 : K))), ((((1423 : K) * (v₂ : K) * c₁ + (116 : K) * (v₃ : K) * c₁ + (1423 : K) * c₁)) / ((9 : K)))]⟩,
       ⟨4, 0, [((((8 : K) * c₂)) / (c₁)), (((-(85 : K) * (v₂ : K) * c₂ - (637 : K) * (v₃ : K) * c₂ - (85 : K) * c₂)) / ((2 : K))), (((-(7487 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₂ + (13040 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₂ - (21621 : K) * (v₂ : K) * c₁ * c₂ + (16639 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₂ - (7473 : K) * (v₃ : K) * c₁ * c₂ - (14134 : K) * c₁ * c₂)) / ((4 : K))), ((((274619 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₂ - (290928 : K) * (v₂ : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₂ + (59754 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₂ - (365160 : K) * (v₂ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₂ + (1254552 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₂ - (1359719 : K) * (v₂ : K) * c₁ * c₁ * c₂ - (453733 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₂ + (1111881 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₂ + (411214 : K) * (v₃ : K) * c₁ * c₁ * c₂ - (1144854 : K) * c₁ * c₁ * c₂)) / ((12 : K)))]⟩,
       ⟨1, 0, [(-(1 : K))]⟩,
       ⟨1, 0, [(((-(3 : K))) / ((19 : K)))]⟩,
       ⟨4, 0, [((c₁) / ((8 : K) * c₂)), ((((85 : K) * (v₂ : K) * c₁ * c₁ + (637 : K) * (v₃ : K) * c₁ * c₁ + (85 : K) * c₁ * c₁)) / ((128 : K) * c₂)), ((((67121 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ + (3970 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ + (187418 : K) * (v₂ : K) * c₁ * c₁ * c₁ + (272657 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ + (168074 : K) * (v₃ : K) * c₁ * c₁ * c₁ + (120297 : K) * c₁ * c₁ * c₁)) / ((2048 : K) * c₂)), (((-(2761897 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (254379021 : K) * (v₂ : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ + (116639253 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (109444395 : K) * (v₂ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ + (560629530 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ + (325451557 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (324748319 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ + (328699845 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ + (451436557 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ + (206050407 : K) * c₁ * c₁ * c₁ * c₁)) / ((98304 : K) * c₂))]⟩,
       ⟨⟨1, 0, [(-(24 : K))]⟩, ⟨1, 0, [(((-(24 : K) * c₁)) / ((19 : K)))]⟩, ⟨1, 0, [(((4 : K)) / (c₂))]⟩, ⟨1, 0, [((((4 : K) * c₁)) / ((19 : K) * c₂))]⟩⟩,
       ⟨⟨4, 0, [(-(1 : K)), ((27 : K) * (v₃ : K) * c₁), (((-(729 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ - (729 : K) * (v₃ : K) * c₁ * c₁)) / ((2 : K))), ((((6561 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ + (19683 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ + (13122 : K) * (v₃ : K) * c₁ * c₁ * c₁)) / ((2 : K)))]⟩, ⟨4, -1, [((c₂) / ((432 : K))), ((((85 : K) * (v₂ : K) * c₁ * c₂ + (77 : K) * (v₃ : K) * c₁ * c₂ + (517 : K) * c₁ * c₂)) / ((6912 : K))), ((((67121 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₂ - (43630 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₂ + (224138 : K) * (v₂ : K) * c₁ * c₁ * c₂ + (72737 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₂ + (255242 : K) * (v₃ : K) * c₁ * c₁ * c₂ + (157017 : K) * c₁ * c₁ * c₂)) / ((110592 : K))), (((-(2761897 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂ + (141615741 : K) * (v₂ : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₂ + (203628069 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂ - (76129995 : K) * (v₂ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₂ + (215106330 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₂ + (568345285 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂ + (78521359 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₂ + (204034101 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₂ + (480185885 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₂ + (361955319 : K) * c₁ * c₁ * c₁ * c₂)) / ((5308416 : K)))]⟩, ⟨4, 1, [(((-(54 : K) * c₁)) / (c₂ * c₂)), (((-(432 : K) * (v₃ : K) * c₁ * c₁)) / (c₂ * c₂)), (((-(1728 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ + (1728 : K) * (v₃ : K) * c₁ * c₁ * c₁)) / (c₂ * c₂)), (((-(4608 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ + (13824 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ - (9216 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂))]⟩, ⟨4, 0, [((c₁) / ((8 : K) * c₂)), ((((85 : K) * (v₂ : K) * c₁ * c₁ + (637 : K) * (v₃ : K) * c₁ * c₁ + (85 : K) * c₁ * c₁)) / ((128 : K) * c₂)), ((((67121 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ + (3970 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ + (187418 : K) * (v₂ : K) * c₁ * c₁ * c₁ + (272657 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ + (168074 : K) * (v₃ : K) * c₁ * c₁ * c₁ + (120297 : K) * c₁ * c₁ * c₁)) / ((2048 : K) * c₂)), (((-(2761897 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (254379021 : K) * (v₂ : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ + (116639253 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (109444395 : K) * (v₂ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ + (560629530 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ + (325451557 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (324748319 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ + (328699845 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ + (451436557 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ + (206050407 : K) * c₁ * c₁ * c₁ * c₁)) / ((98304 : K) * c₂))]⟩⟩,
       ⟨⟨2, 0, [(((-(19 : K))) / ((3 : K))), ((((1423 : K) * (v₂ : K) * c₁ + (116 : K) * (v₃ : K) * c₁ + (1423 : K) * c₁)) / ((9 : K)))]⟩, ⟨2, 2, [(((-(57 : K) * c₁)) / ((2 : K))), ((((1575 : K) * (v₂ : K) * c₁ * c₁ + (420 : K) * (v₃ : K) * c₁ * c₁ + (1575 : K) * c₁ * c₁)) / ((2 : K)))]⟩, ⟨2, 0, [(((16 : K)) / ((3 : K) * c₂)), (((-(127 : K) * (v₂ : K) * c₁ - (1655 : K) * (v₃ : K) * c₁ - (1423 : K) * c₁)) / ((9 : K) * c₂))]⟩, ⟨2, 2, [((((24 : K) * c₁)) / (c₂)), (((-(255 : K) * (v₂ : K) * c₁ * c₁ - (1911 : K) * (v₃ : K) * c₁ * c₁ - (255 : K) * c₁ * c₁)) / ((2 : K) * c₂))]⟩⟩⟩ := by
  dsimp (config := { zeta := true, beta := true, iota := true, proj := true }) only [B1StepStgCond]
  try generalize h__d1 : (((38 : K) * s * (v₂ : K)) - ((19 : K) * s * (v₃ : K)) + ((38 : K) * s) - ((18 : K) * (v₂ : K)) + ((6 : K) * (v₃ : K)) - (18 : K)) = d__1 at *
  try generalize h__d2 : (((36 : K) * s * (v₂ : K)) - ((36 : K) * s * (v₃ : K)) + ((36 : K) * s) - ((19 : K) * (v₃ : K))) = d__2 at *
  try generalize h__d3 : (((3 : K) * (v₂ : K)) - (v₃ : K) + (3 : K)) = d__3 at *
  try generalize h__d4 : (((76 : K) * s) + (81 : K)) = d__4 at *
  try generalize h__d5 : (s - (21 : K)) = d__5 at *
  try generalize h__d6 : (s + (1 : K)) = d__6 at *
  try generalize h__d7 : (s - (1 : K)) = d__7 at *
  try generalize h__d8 : (s - (2 : K)) = d__8 at *
  try generalize h__d9 : (s - (3 : K)) = d__9 at *
  refine ⟨⟨by omega, by omega, by omega, by omega, by omega, by omega,
      by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
      by omega, by omega, by omega, by omega⟩,
     ⟨by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero ((by norm_num : (-4 : K) ≠ 0)) (hc2))⟩, by b1_jp,
      (by b1_om), by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero ((by norm_num : (2 : K) ≠ 0)) hc1) (mul_ne_zero (mul_ne_zero ((by norm_num : (3 : K) ≠ 0)) hc2) hc2))⟩, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-16 : K) ≠ 0)) hc1) hc1) (mul_ne_zero ((by norm_num : (9 : K) ≠ 0)) hc2))⟩, by b1_jp,
      (by b1_om), by b1_jp⟩,
     ⟨⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-96 : K) ≠ 0)) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-96 : K) ≠ 0)) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-96 : K) ≠ 0)) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero ((by norm_num : (-32 : K) ≠ 0)) hc1) (hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero ((by norm_num : (-32 : K) ≠ 0)) hc1) (hc2)), by b1_om, by b1_om, by b1_eq⟩,
      by b1_jp,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (3 : K) ≠ 0)) hc1) hc1) (mul_ne_zero (hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩⟩,
     ⟨by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev⟩,
     ⟨by b1_jp, ⟨by b1_om, by b1_om, by b1_om, by b1_zto, by b1_nz_goal (by norm_num : (20 : K) ≠ 0)⟩, by b1_jp, by b1_jp,
      by b1_jp, (by b1_om), by b1_jp,
      by b1_jp, by b1_jp, (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_zto, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-152 : K) ≠ 0)) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (3 : K) ≠ 0)) hc2) hc2) hc2) hc2))⟩, by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_zto, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-16 : K) ≠ 0)) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2))⟩, by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_zto, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (64 : K) ≠ 0)) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2))⟩, by b1_jp⟩,
     ⟨⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (8 : K) ≠ 0)) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (8 : K) ≠ 0)) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (8 : K) ≠ 0)) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (by norm_num : (-1 : K) ≠ 0), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero ((by norm_num : (-19 : K) ≠ 0)) ((by norm_num : (3 : K) ≠ 0))), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero ((by norm_num : (8 : K) ≠ 0)) hc2) (hc1)), by b1_om, by b1_om, by b1_eq⟩,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp⟩⟩

set_option linter.unusedVariables false in
set_option maxHeartbeats 6000000 in
private theorem c1a_Bm_eq1_L2_cond {K : Type u} [Field K] [CharZero K]
    (v₁ v₂ v₃ : ℤ) {c₁ c₂ s : K}
    (hc1 : c₁ ≠ 0) (hc2 : c₂ ≠ 0) (hs : s ≠ 0)
    (hv1 : v₁ = -v₂ + v₃ - 2)
    (hv2 : v₂ ≤ -2)
    (hv3 : v₃ ≠ 0)
    (hha : 3 * v₂ - v₃ + 3 ≠ 0)
    (hv_nz1 : (v₃ : K) ≠ 0)
    (hv_nz2 : (((3 : K) * (v₂ : K)) - (v₃ : K) + (3 : K)) ≠ 0)
    (hs_nz1 : (((36 : K) * s * (v₂ : K)) - ((36 : K) * s * (v₃ : K)) + ((36 : K) * s) - ((19 : K) * (v₃ : K))) ≠ 0)
    (hs_nz2 : (((38 : K) * s * (v₂ : K)) - ((19 : K) * s * (v₃ : K)) + ((38 : K) * s) - ((18 : K) * (v₂ : K)) + ((6 : K) * (v₃ : K)) - (18 : K)) ≠ 0)
    (hs_nz3 : (((76 : K) * s) + (81 : K)) ≠ 0)
    (hs_nz4 : (s + (1 : K)) ≠ 0)
    (hs_nz5 : (s - (1 : K)) ≠ 0)
    (hs_nz6 : (s - (2 : K)) ≠ 0)
    (hs_nz7 : (s - (21 : K)) ≠ 0)
    (hs_nz8 : (s - (3 : K)) ≠ 0) :
    B1StepStgCond ⟨.XE (.TL), .XR, .XE (.TL), .XL, .XL, .XE (.TR), .XL, .XR, .XL, .XL, .XL, .XR, .XR, .XE (.TE 2), .XL, .XE (.TE 2)⟩ (-v₂ + v₃ - 2) (v₂) (v₃) (c₁) c₂
      ⟨(-v₃), (v₁ + v₂ - v₃ + 2), (-2 * v₂ - 1), (v₁ - v₂)⟩ ⟨(-v₃), (v₁ + v₂ - v₃ + 2), (-2 * v₂ - 1), (v₁ - v₂)⟩ ⟨(-v₃), 0, (-v₂), (-v₂ + v₃ - 1)⟩
      ⟨⟨4, 0, [(-(1 : K)), ((8 : K) * (v₃ : K) * c₁), (-(32 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ - (32 : K) * (v₃ : K) * c₁ * c₁), ((((256 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ + (768 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ + (512 : K) * (v₃ : K) * c₁ * c₁ * c₁)) / ((3 : K)))]⟩, ⟨4, -1, [((c₂) / ((24 : K))), (((-(2 : K) * (v₂ : K) * c₁ * c₂ + (2 : K) * (v₃ : K) * c₁ * c₂ + c₁ * c₂)) / ((9 : K))), ((((56 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₂ - (112 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₂ + (40 : K) * (v₂ : K) * c₁ * c₁ * c₂ + (56 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₂ + (56 : K) * (v₃ : K) * c₁ * c₁ * c₂ - (16 : K) * c₁ * c₁ * c₂)) / ((27 : K))), (((-(1472 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂ + (4416 : K) * (v₂ : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₂ - (1728 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂ - (4416 : K) * (v₂ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₂ + (1536 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₂ + (1472 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₂ + (192 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₂ + (384 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₂ + (256 : K) * c₁ * c₁ * c₁ * c₂)) / ((81 : K)))]⟩, ⟨4, 1, [(((-(8 : K) * c₁)) / (c₂ * c₂))]⟩, ⟨4, 0, [((c₁) / ((3 : K) * c₂)), (((-(16 : K) * (v₂ : K) * c₁ * c₁ + (40 : K) * (v₃ : K) * c₁ * c₁ - (16 : K) * c₁ * c₁)) / ((9 : K) * c₂)), ((((448 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ - (1280 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ + (704 : K) * (v₂ : K) * c₁ * c₁ * c₁ + (1120 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ - (608 : K) * (v₃ : K) * c₁ * c₁ * c₁ + (256 : K) * c₁ * c₁ * c₁)) / ((27 : K) * c₂)), (((-(11776 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (46080 : K) * (v₂ : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ - (24576 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (61440 : K) * (v₂ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ + (55296 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ - (16896 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (29440 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ - (23808 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ + (16896 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ - (4096 : K) * c₁ * c₁ * c₁ * c₁)) / ((81 : K) * c₂))]⟩⟩
      ⟨⟨4, 0, [(-(1 : K)), ((27 : K) * (v₃ : K) * c₁), (((-(729 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ - (729 : K) * (v₃ : K) * c₁ * c₁)) / ((2 : K))), ((((6561 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ + (19683 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ + (13122 : K) * (v₃ : K) * c₁ * c₁ * c₁)) / ((2 : K)))]⟩, ⟨4, -1, [((c₂) / ((432 : K))), ((((85 : K) * (v₂ : K) * c₁ * c₂ + (77 : K) * (v₃ : K) * c₁ * c₂ + (517 : K) * c₁ * c₂)) / ((6912 : K))), ((((67121 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₂ - (43630 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₂ + (224138 : K) * (v₂ : K) * c₁ * c₁ * c₂ + (72737 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₂ + (255242 : K) * (v₃ : K) * c₁ * c₁ * c₂ + (157017 : K) * c₁ * c₁ * c₂)) / ((110592 : K))), (((-(2761897 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂ + (141615741 : K) * (v₂ : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₂ + (203628069 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂ - (76129995 : K) * (v₂ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₂ + (215106330 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₂ + (568345285 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂ + (78521359 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₂ + (204034101 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₂ + (480185885 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₂ + (361955319 : K) * c₁ * c₁ * c₁ * c₂)) / ((5308416 : K)))]⟩, ⟨4, 1, [(((-(54 : K) * c₁)) / (c₂ * c₂)), (((-(432 : K) * (v₃ : K) * c₁ * c₁)) / (c₂ * c₂)), (((-(1728 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ + (1728 : K) * (v₃ : K) * c₁ * c₁ * c₁)) / (c₂ * c₂)), (((-(4608 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ + (13824 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ - (9216 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂))]⟩, ⟨4, 0, [((c₁) / ((8 : K) * c₂)), ((((85 : K) * (v₂ : K) * c₁ * c₁ + (637 : K) * (v₃ : K) * c₁ * c₁ + (85 : K) * c₁ * c₁)) / ((128 : K) * c₂)), ((((67121 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ + (3970 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ + (187418 : K) * (v₂ : K) * c₁ * c₁ * c₁ + (272657 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ + (168074 : K) * (v₃ : K) * c₁ * c₁ * c₁ + (120297 : K) * c₁ * c₁ * c₁)) / ((2048 : K) * c₂)), (((-(2761897 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (254379021 : K) * (v₂ : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ + (116639253 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (109444395 : K) * (v₂ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ + (560629530 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ + (325451557 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (324748319 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ + (328699845 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ + (451436557 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ + (206050407 : K) * c₁ * c₁ * c₁ * c₁)) / ((98304 : K) * c₂))]⟩⟩
      ⟨⟨4, 0, [(-s - (1 : K))]⟩, ⟨4, 1, [(((-(3 : K) * c₁ * s - (3 : K) * c₁)) / (s))]⟩, ⟨4, 0, [((s) / (c₂))]⟩, ⟨4, 1, [((((3 : K) * c₁)) / (c₂))]⟩⟩
      ⟨(-v₃), (v₁ - v₃ + 1), (-2 * v₂ - 1), (v₁ - 2 * v₂ - 1)⟩ ⟨(-v₃), (v₁ + v₂ - v₃ + 2), (-3 * v₂ - 2), (v₁ - 2 * v₂ - 1)⟩ ⟨(v₂ - v₃ + 1), (v₂ + 1), 1, v₃⟩
      ⟨⟨4, 0, [(((-c₁)) / ((3 : K) * c₂)), ((((16 : K) * (v₂ : K) * c₁ * c₁ - (16 : K) * (v₃ : K) * c₁ * c₁ + (16 : K) * c₁ * c₁)) / ((9 : K) * c₂)), (((-(448 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ + (896 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ - (704 : K) * (v₂ : K) * c₁ * c₁ * c₁ - (448 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ - (64 : K) * (v₃ : K) * c₁ * c₁ * c₁ - (256 : K) * c₁ * c₁ * c₁)) / ((27 : K) * c₂)), ((((11776 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (35328 : K) * (v₂ : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ + (24576 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (35328 : K) * (v₂ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ - (33792 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ + (16896 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (11776 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ + (9216 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ - (1536 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ + (4096 : K) * c₁ * c₁ * c₁ * c₁)) / ((81 : K) * c₂))]⟩,
       ⟨4, 0, [(((-c₁)) / ((8 : K) * c₂)), (((-(85 : K) * (v₂ : K) * c₁ * c₁ - (205 : K) * (v₃ : K) * c₁ * c₁ - (85 : K) * c₁ * c₁)) / ((128 : K) * c₂)), (((-(67121 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ + (32750 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ - (187418 : K) * (v₂ : K) * c₁ * c₁ * c₁ - (90785 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ - (224666 : K) * (v₃ : K) * c₁ * c₁ * c₁ - (120297 : K) * c₁ * c₁ * c₁)) / ((2048 : K) * c₂)), ((((2761897 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (167390205 : K) * (v₂ : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ - (116639253 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (90794955 : K) * (v₂ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ - (341530362 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ - (325451557 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (109393295 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ - (192057381 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ - (238704637 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ - (206050407 : K) * c₁ * c₁ * c₁ * c₁)) / ((98304 : K) * c₂))]⟩,
       ⟨4, 1, [(((-(3 : K) * c₁ * s - (3 : K) * c₁)) / (c₂))]⟩,
       ⟨4, 0, [(1 : K), (-(35 : K) * (v₃ : K) * c₁), ((((1225 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ + (793 : K) * (v₃ : K) * c₁ * c₁)) / ((2 : K))), (((-(42875 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ - (83265 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ - (40390 : K) * (v₃ : K) * c₁ * c₁ * c₁)) / ((6 : K)))]⟩,
       ⟨4, 1, [((((8 : K) * c₁ * s + (8 : K) * c₁)) / (c₂ * c₂)), (((-(162 : K) * c₁ * c₁ * s - (162 : K) * c₁ * c₁)) / (s * c₂ * c₂))]⟩,
       ⟨4, 2, [((((162 : K) * c₁ * c₁)) / (c₂ * c₂ * c₂))]⟩,
       ⟨4, 0, [(((c₁ * s)) / ((3 : K) * c₂ * c₂)), (((-(64 : K) * (v₂ : K) * c₁ * c₁ * s + (160 : K) * (v₃ : K) * c₁ * c₁ * s - (64 : K) * c₁ * c₁ * s - (243 : K) * c₁ * c₁)) / ((36 : K) * c₂ * c₂)), ((((448 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * s - (1280 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * s + (704 : K) * (v₂ : K) * c₁ * c₁ * c₁ * s + (972 : K) * (v₂ : K) * c₁ * c₁ * c₁ + (1120 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * s - (608 : K) * (v₃ : K) * c₁ * c₁ * c₁ * s - (2430 : K) * (v₃ : K) * c₁ * c₁ * c₁ + (256 : K) * c₁ * c₁ * c₁ * s - (486 : K) * c₁ * c₁ * c₁)) / ((27 : K) * c₂ * c₂)), (((-(11776 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s + (46080 : K) * (v₂ : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s - (24576 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s - (27216 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (61440 : K) * (v₂ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s + (55296 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s + (77760 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ - (16896 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s - (19440 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (29440 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s - (23808 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s - (68040 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ + (16896 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s - (21384 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ - (4096 : K) * c₁ * c₁ * c₁ * c₁ * s + (7776 : K) * c₁ * c₁ * c₁ * c₁)) / ((81 : K) * c₂ * c₂))]⟩,
       ⟨4, 1, [((((3 : K) * c₁ * c₁)) / ((8 : K) * c₂ * c₂)), ((((255 : K) * (v₂ : K) * c₁ * c₁ * c₁ + (1911 : K) * (v₃ : K) * c₁ * c₁ * c₁ + (255 : K) * c₁ * c₁ * c₁)) / ((128 : K) * c₂ * c₂)), ((((201363 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (11910 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ + (562254 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (817971 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ + (504222 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ + (360891 : K) * c₁ * c₁ * c₁ * c₁)) / ((2048 : K) * c₂ * c₂)), (((-(2761897 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (254379021 : K) * (v₂ : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (116639253 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (109444395 : K) * (v₂ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (560629530 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (325451557 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (324748319 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (328699845 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (451436557 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (206050407 : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / ((32768 : K) * c₂ * c₂))]⟩,
       ⟨4, 0, [(((-c₁ * s - c₁)) / ((3 : K) * c₂)), ((((16 : K) * (v₂ : K) * c₁ * c₁ * s + (16 : K) * (v₂ : K) * c₁ * c₁ + (65 : K) * (v₃ : K) * c₁ * c₁ * s + (65 : K) * (v₃ : K) * c₁ * c₁ + (16 : K) * c₁ * c₁ * s + (16 : K) * c₁ * c₁)) / ((9 : K) * c₂)), (((-(896 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * s - (896 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ - (800 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * s - (800 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ - (1408 : K) * (v₂ : K) * c₁ * c₁ * c₁ * s - (1408 : K) * (v₂ : K) * c₁ * c₁ * c₁ - (4865 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * s - (4865 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ - (9281 : K) * (v₃ : K) * c₁ * c₁ * c₁ * s - (9281 : K) * (v₃ : K) * c₁ * c₁ * c₁ - (512 : K) * c₁ * c₁ * c₁ * s - (512 : K) * c₁ * c₁ * c₁)) / ((54 : K) * c₂)), ((((23552 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s + (23552 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (1920 : K) * (v₂ : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s + (1920 : K) * (v₂ : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ + (49152 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s + (49152 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (30480 : K) * (v₂ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s + (30480 : K) * (v₂ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ + (151440 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s + (151440 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ + (33792 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s + (33792 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (121195 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s + (121195 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ + (560241 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s + (560241 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ + (497670 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s + (497670 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ + (8192 : K) * c₁ * c₁ * c₁ * c₁ * s + (8192 : K) * c₁ * c₁ * c₁ * c₁)) / ((162 : K) * c₂))]⟩,
       ⟨4, 1, [(((-c₁ * c₁ * c₁ * s - c₁ * c₁ * c₁)) / ((8 : K) * c₂ * c₂ * c₂)), ((((v₂ : K) * c₁ * c₁ * c₁ * c₁ * s + (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (2551 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s - (2551 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ + c₁ * c₁ * c₁ * c₁ * s + c₁ * c₁ * c₁ * c₁)) / ((384 : K) * c₂ * c₂ * c₂)), (((-(653497 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s - (653497 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (617966 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s + (617966 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (1736426 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s - (1736426 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (3963673 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s - (3963673 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (1031002 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s - (1031002 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (1082929 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s - (1082929 : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / ((18432 : K) * c₂ * c₂ * c₂)), ((((198492913 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s + (198492913 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (2991235317 : K) * (v₂ : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s - (2991235317 : K) * (v₂ : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (437834685 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s - (437834685 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (2395075203 : K) * (v₂ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s + (2395075203 : K) * (v₂ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (6176455914 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s - (6176455914 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (2213551437 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s - (2213551437 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (5161747351 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s - (5161747351 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (2976355821 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s - (2976355821 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (4523352309 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s - (4523352309 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (1577223839 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s - (1577223839 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / ((884736 : K) * c₂ * c₂ * c₂))]⟩,
       ⟨4, 0, [(((-c₁ * c₁)) / ((64 : K) * c₂)), ((((v₂ : K) * c₁ * c₁ * c₁ - (871 : K) * (v₃ : K) * c₁ * c₁ * c₁ - (383 : K) * c₁ * c₁ * c₁)) / ((3072 : K) * c₂)), (((-(653497 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (616286 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ - (1736042 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (1089193 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ - (2280682 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ - (1082545 : K) * c₁ * c₁ * c₁ * c₁)) / ((147456 : K) * c₂)), ((((198492913 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (1893360357 : K) * (v₂ : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (688777533 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (1358303523 : K) * (v₂ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (3021692874 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (2880339021 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (1312475911 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (2456801229 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (2705997285 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (1993068575 : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / ((7077888 : K) * c₂))]⟩,
       ⟨4, 1, [(((-(3 : K) * c₁ * c₁ * s - (3 : K) * c₁ * c₁)) / ((8 : K) * c₂ * s)), (((-(255 : K) * (v₂ : K) * c₁ * c₁ * c₁ * s - (255 : K) * (v₂ : K) * c₁ * c₁ * c₁ - (231 : K) * (v₃ : K) * c₁ * c₁ * c₁ * s - (231 : K) * (v₃ : K) * c₁ * c₁ * c₁ - (255 : K) * c₁ * c₁ * c₁ * s - (255 : K) * c₁ * c₁ * c₁)) / ((128 : K) * c₂ * s)), (((-(201363 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s - (201363 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (130890 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s + (130890 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ - (562254 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s - (562254 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (218211 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s - (218211 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ - (665934 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s - (665934 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ - (360891 : K) * c₁ * c₁ * c₁ * c₁ * s - (360891 : K) * c₁ * c₁ * c₁ * c₁)) / ((2048 : K) * c₂ * s)), ((((2761897 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s + (2761897 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (141615741 : K) * (v₂ : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s - (141615741 : K) * (v₂ : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (116639253 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s - (116639253 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (76129995 : K) * (v₂ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s + (76129995 : K) * (v₂ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (271650810 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s - (271650810 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (325451557 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s - (325451557 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (78521359 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s - (78521359 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (109766949 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s - (109766949 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (192502397 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s - (192502397 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (206050407 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s - (206050407 : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / ((32768 : K) * c₂ * s))]⟩,
       ⟨4, -1, [(((c₁ * s + c₁)) / ((1296 : K))), (((-(v₂ : K) * c₁ * c₁ * s * s - (v₂ : K) * c₁ * c₁ * s + (871 : K) * (v₃ : K) * c₁ * c₁ * s * s + (871 : K) * (v₃ : K) * c₁ * c₁ * s + (1295 : K) * c₁ * c₁ * s * s + (2267 : K) * c₁ * c₁ * s + (972 : K) * c₁ * c₁)) / ((62208 : K) * s)), ((((653497 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * s * s + (653497 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * s - (616286 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * s * s - (616286 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * s + (1735130 : K) * (v₂ : K) * c₁ * c₁ * c₁ * s * s + (1734158 : K) * (v₂ : K) * c₁ * c₁ * c₁ * s - (972 : K) * (v₂ : K) * c₁ * c₁ * c₁ + (1089193 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * s * s + (1089193 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * s + (3075034 : K) * (v₃ : K) * c₁ * c₁ * c₁ * s * s + (3921646 : K) * (v₃ : K) * c₁ * c₁ * c₁ * s + (846612 : K) * (v₃ : K) * c₁ * c₁ * c₁ + (1081633 : K) * c₁ * c₁ * c₁ * s * s + (1453909 : K) * c₁ * c₁ * c₁ * s + (372276 : K) * c₁ * c₁ * c₁)) / ((2985984 : K) * s)), (((-(198492913 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s * s - (198492913 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s + (1893360357 : K) * (v₂ : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s * s + (1893360357 : K) * (v₂ : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s + (1284766797 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s * s + (1919965881 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s + (635199084 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (1358303523 : K) * (v₂ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s * s - (1358303523 : K) * (v₂ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s + (2459640042 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s * s + (1860610050 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s - (599029992 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ + (4463959533 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s * s + (6151392357 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s + (1687432824 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (1312475911 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s * s + (1312475911 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s + (3450145245 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s * s + (4508840841 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s + (1058695596 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ + (4480948101 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s * s + (6697771005 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s + (2216822904 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ + (2980699823 : K) * c₁ * c₁ * c₁ * c₁ * s * s + (4032933563 : K) * c₁ * c₁ * c₁ * c₁ * s + (1052233740 : K) * c₁ * c₁ * c₁ * c₁)) / ((143327232 : K) * s))]⟩,
       ⟨4, 1, [(((-c₁ * c₁ * c₁ * s - c₁ * c₁ * c₁)) / ((8 : K) * c₂ * c₂ * c₂)), ((((v₂ : K) * c₁ * c₁ * c₁ * c₁ * s + (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (871 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s - (871 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ + c₁ * c₁ * c₁ * c₁ * s + c₁ * c₁ * c₁ * c₁)) / ((384 : K) * c₂ * c₂ * c₂)), (((-(653497 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s - (653497 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (616286 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s + (616286 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (1736426 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s - (1736426 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (1089193 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s - (1089193 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (1946218 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s - (1946218 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (1082929 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s - (1082929 : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / ((18432 : K) * c₂ * c₂ * c₂)), ((((198492913 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s + (198492913 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (1893360357 : K) * (v₂ : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s - (1893360357 : K) * (v₂ : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (437834685 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s - (437834685 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (1358303523 : K) * (v₂ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s + (1358303523 : K) * (v₂ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (3258346698 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s - (3258346698 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (2213551437 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s - (2213551437 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (1312475911 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s - (1312475911 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (2038551117 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s - (2038551117 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (1958649573 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s - (1958649573 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (1577223839 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s - (1577223839 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / ((884736 : K) * c₂ * c₂ * c₂))]⟩,
       ⟨4, -1, [(((-c₂)) / ((24 : K))), ((((16 : K) * (v₂ : K) * c₁ * c₂ + (65 : K) * (v₃ : K) * c₁ * c₂ - (8 : K) * c₁ * c₂)) / ((72 : K))), (((-(896 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₂ - (800 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₂ - (640 : K) * (v₂ : K) * c₁ * c₁ * c₂ - (4865 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₂ - (6161 : K) * (v₃ : K) * c₁ * c₁ * c₂ + (256 : K) * c₁ * c₁ * c₂)) / ((432 : K))), ((((23552 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂ + (1920 : K) * (v₂ : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₂ + (27648 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂ + (30480 : K) * (v₂ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₂ + (132240 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₂ + (121195 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₂ + (443481 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₂ + (274926 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₂ - (4096 : K) * c₁ * c₁ * c₁ * c₂)) / ((1296 : K)))]⟩,
       ⟨4, 0, [(((-c₁ * s - c₁)) / ((3 : K) * c₂)), ((((16 : K) * (v₂ : K) * c₁ * c₁ * s + (16 : K) * (v₂ : K) * c₁ * c₁ - (40 : K) * (v₃ : K) * c₁ * c₁ * s - (40 : K) * (v₃ : K) * c₁ * c₁ + (16 : K) * c₁ * c₁ * s + (16 : K) * c₁ * c₁)) / ((9 : K) * c₂)), (((-(448 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * s - (448 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ + (1280 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * s + (1280 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ - (704 : K) * (v₂ : K) * c₁ * c₁ * c₁ * s - (704 : K) * (v₂ : K) * c₁ * c₁ * c₁ - (1120 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * s - (1120 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ + (608 : K) * (v₃ : K) * c₁ * c₁ * c₁ * s + (608 : K) * (v₃ : K) * c₁ * c₁ * c₁ - (256 : K) * c₁ * c₁ * c₁ * s - (256 : K) * c₁ * c₁ * c₁)) / ((27 : K) * c₂)), ((((11776 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s + (11776 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (46080 : K) * (v₂ : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s - (46080 : K) * (v₂ : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ + (24576 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s + (24576 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (61440 : K) * (v₂ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s + (61440 : K) * (v₂ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ - (55296 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s - (55296 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ + (16896 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s + (16896 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (29440 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s - (29440 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ + (23808 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s + (23808 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ - (16896 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s - (16896 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ + (4096 : K) * c₁ * c₁ * c₁ * c₁ * s + (4096 : K) * c₁ * c₁ * c₁ * c₁)) / ((81 : K) * c₂))]⟩,
       ⟨4, -2, [(((c₂ * c₂ * c₂)) / ((162 : K) * c₁ * c₁)), ((((4 : K) * c₂ * c₂ * c₂ * s + (3 : K) * c₂ * c₂ * c₂)) / ((24 : K) * c₁ * s)), (((c₂ * c₂ * c₂)) / (s))]⟩,
       ⟨4, 1, [((((9 : K) * c₁)) / ((8 : K) * s)), ((((1533 : K) * (v₂ : K) * c₁ * c₁ + (3813 : K) * (v₃ : K) * c₁ * c₁ + (1533 : K) * c₁ * c₁)) / ((128 : K) * s)), ((((620217 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ + (361746 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ + (1768170 : K) * (v₂ : K) * c₁ * c₁ * c₁ + (1353753 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ + (1666650 : K) * (v₃ : K) * c₁ * c₁ * c₁ + (1147953 : K) * c₁ * c₁ * c₁)) / ((2048 : K) * s)), ((((41182469 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (606003879 : K) * (v₂ : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ + (537047871 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (116110209 : K) * (v₂ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ + (1408243278 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ + (1206404719 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (523775197 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ + (795678543 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ + (1227311783 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ + (710539317 : K) * c₁ * c₁ * c₁ * c₁)) / ((32768 : K) * s))]⟩,
       ⟨4, 0, [(1 : K), ((((32 : K) * c₁ * s - (81 : K) * c₁)) / ((4 : K) * s)), (((-(162 : K) * c₁ * c₁)) / (s))]⟩,
       ⟨4, 0, [(1 : K), ((((108 : K) * c₁ * s + (81 : K) * c₁)) / ((4 : K) * s)), ((((162 : K) * c₁ * c₁)) / (s))]⟩,
       ⟨4, 0, [(1 : K), (((-(81 : K) * c₁)) / ((4 : K) * s)), (((-(162 : K) * c₁ * c₁)) / (s))]⟩,
       ⟨2, 0, [c₁, (((-(32 : K) * (v₂ : K) * c₁ * c₁ * s + (81 : K) * (v₂ : K) * c₁ * c₁ + (32 : K) * (v₃ : K) * c₁ * c₁ * s - (81 : K) * (v₃ : K) * c₁ * c₁ - (64 : K) * c₁ * c₁ * s + (162 : K) * c₁ * c₁)) / ((4 : K) * s))]⟩,
       ⟨1, 0, [c₂]⟩,
       ⟨4, 0, [(1 : K), ((((32 : K) * (v₃ : K) * c₁ * s - (81 : K) * (v₃ : K) * c₁)) / ((4 : K) * s)), ((((1024 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * s * s - (5184 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * s + (6561 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ - (1024 : K) * (v₃ : K) * c₁ * c₁ * s * s - (6561 : K) * (v₃ : K) * c₁ * c₁)) / ((32 : K) * s * s)), ((((32768 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * s * s * s - (248832 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * s * s + (629856 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * s - (531441 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ - (98304 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * s * s * s + (248832 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * s * s - (629856 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * s + (1594323 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ + (65536 : K) * (v₃ : K) * c₁ * c₁ * c₁ * s * s * s - (1062882 : K) * (v₃ : K) * c₁ * c₁ * c₁)) / ((384 : K) * s * s * s))]⟩,
       ⟨1, 0, [c₁]⟩,
       ⟨1, 0, [c₂]⟩,
       ⟨4, 0, [(1 : K), ((((108 : K) * (v₃ : K) * c₁ * s + (81 : K) * (v₃ : K) * c₁)) / ((4 : K) * s)), ((((11664 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * s * s + (17496 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * s + (6561 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ - (11664 : K) * (v₃ : K) * c₁ * c₁ * s * s - (12312 : K) * (v₃ : K) * c₁ * c₁ * s - (6561 : K) * (v₃ : K) * c₁ * c₁)) / ((32 : K) * s * s)), ((((419904 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * s * s * s + (944784 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * s * s + (708588 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * s + (177147 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ - (1259712 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * s * s * s - (2274480 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * s * s - (1705860 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * s - (531441 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ + (839808 : K) * (v₃ : K) * c₁ * c₁ * c₁ * s * s * s + (1329696 : K) * (v₃ : K) * c₁ * c₁ * c₁ * s * s + (997272 : K) * (v₃ : K) * c₁ * c₁ * c₁ * s + (354294 : K) * (v₃ : K) * c₁ * c₁ * c₁)) / ((128 : K) * s * s * s))]⟩,
       ⟨1, 0, [c₁]⟩,
       ⟨4, 0, [c₂, (((-(81 : K) * (v₂ : K) * c₁ * c₂)) / ((4 : K) * s)), ((((6561 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₂ - (5184 : K) * (v₂ : K) * c₁ * c₁ * c₂ * s - (6561 : K) * (v₂ : K) * c₁ * c₁ * c₂)) / ((32 : K) * s * s)), (((-(177147 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂ + (419904 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂ * s + (531441 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂ - (419904 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂ * s - (354294 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂)) / ((128 : K) * s * s * s))]⟩,
       ⟨4, 0, [(1 : K), (((-(81 : K) * (v₃ : K) * c₁)) / ((4 : K) * s)), ((((6561 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ - (5184 : K) * (v₃ : K) * c₁ * c₁ * s - (6561 : K) * (v₃ : K) * c₁ * c₁)) / ((32 : K) * s * s)), (((-(177147 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ + (419904 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * s + (531441 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ - (419904 : K) * (v₃ : K) * c₁ * c₁ * c₁ * s - (354294 : K) * (v₃ : K) * c₁ * c₁ * c₁)) / ((128 : K) * s * s * s))]⟩,
       ⟨2, 1, [((((8 : K) * c₁ * c₁ * s + (8 : K) * c₁ * c₁)) / (c₂ * c₂)), (((-(64 : K) * (v₂ : K) * c₁ * c₁ * c₁ * s * s + (98 : K) * (v₂ : K) * c₁ * c₁ * c₁ * s + (162 : K) * (v₂ : K) * c₁ * c₁ * c₁ + (64 : K) * (v₃ : K) * c₁ * c₁ * c₁ * s * s - (98 : K) * (v₃ : K) * c₁ * c₁ * c₁ * s - (162 : K) * (v₃ : K) * c₁ * c₁ * c₁ - (128 : K) * c₁ * c₁ * c₁ * s * s + (34 : K) * c₁ * c₁ * c₁ * s + (162 : K) * c₁ * c₁ * c₁)) / (s * c₂ * c₂))]⟩,
       ⟨4, 0, [(1 : K), (((-(108 : K) * (v₃ : K) * c₁ * s - (81 : K) * (v₃ : K) * c₁)) / ((4 : K) * s)), ((((11664 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * s * s + (17496 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * s + (6561 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ + (11664 : K) * (v₃ : K) * c₁ * c₁ * s * s - (6561 : K) * (v₃ : K) * c₁ * c₁)) / ((32 : K) * s * s)), (((-(419904 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * s * s * s - (944784 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * s * s - (708588 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * s - (177147 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ - (1259712 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * s * s * s - (944784 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * s * s + (708588 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * s + (531441 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ - (839808 : K) * (v₃ : K) * c₁ * c₁ * c₁ * s * s * s - (354294 : K) * (v₃ : K) * c₁ * c₁ * c₁)) / ((128 : K) * s * s * s))]⟩,
       ⟨4, 0, [(((c₁ * s + c₁)) / ((3 : K) * c₂)), (((-(64 : K) * (v₂ : K) * c₁ * c₁ * s * s - (64 : K) * (v₂ : K) * c₁ * c₁ * s - (164 : K) * (v₃ : K) * c₁ * c₁ * s * s - (407 : K) * (v₃ : K) * c₁ * c₁ * s - (243 : K) * (v₃ : K) * c₁ * c₁ - (64 : K) * c₁ * c₁ * s * s - (64 : K) * c₁ * c₁ * s)) / ((36 : K) * c₂ * s)), ((((14336 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * s * s * s + (14336 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * s * s + (512 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * s * s * s + (31616 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * s * s + (31104 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * s + (22528 : K) * (v₂ : K) * c₁ * c₁ * c₁ * s * s * s + (22528 : K) * (v₂ : K) * c₁ * c₁ * c₁ * s * s + (37136 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * s * s * s + (116840 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * s * s + (138753 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * s + (59049 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ + (126992 : K) * (v₃ : K) * c₁ * c₁ * c₁ * s * s * s + (158096 : K) * (v₃ : K) * c₁ * c₁ * c₁ * s * s - (27945 : K) * (v₃ : K) * c₁ * c₁ * c₁ * s - (59049 : K) * (v₃ : K) * c₁ * c₁ * c₁ + (8192 : K) * c₁ * c₁ * c₁ * s * s * s + (8192 : K) * c₁ * c₁ * c₁ * s * s)) / ((864 : K) * c₂ * s * s)), (((-(1507328 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s * s * s * s - (1507328 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s * s * s + (1253376 : K) * (v₂ : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s * s * s * s - (2230272 : K) * (v₂ : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s * s * s - (3483648 : K) * (v₂ : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s * s - (3145728 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s * s * s * s - (3145728 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s * s * s - (1311744 : K) * (v₂ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s * s * s * s - (1436160 : K) * (v₂ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s * s * s - (3903552 : K) * (v₂ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s * s - (3779136 : K) * (v₂ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s - (6939648 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s * s * s * s - (12413952 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s * s * s - (1695168 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s * s + (3779136 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s - (2162688 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s * s * s * s - (2162688 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s * s * s - (2385088 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s * s * s * s - (11409136 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s * s * s - (18708084 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s * s - (14467005 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s - (4782969 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ - (20678208 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s * s * s * s - (51537264 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s * s * s - (24954156 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s * s + (20253807 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s + (14348907 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ - (29884800 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s * s * s * s - (31875456 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s * s * s + (1788480 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s * s - (5786802 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s - (9565938 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ - (524288 : K) * c₁ * c₁ * c₁ * c₁ * s * s * s * s - (524288 : K) * c₁ * c₁ * c₁ * c₁ * s * s * s)) / ((10368 : K) * c₂ * s * s * s))]⟩,
       ⟨1, 2, [((((162 : K) * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂))]⟩,
       ⟨4, 0, [(1 : K)]⟩,
       ⟨4, 1, [((((3 : K) * c₁ * c₁)) / ((8 : K) * c₂ * c₂)), ((((255 : K) * (v₂ : K) * c₁ * c₁ * c₁ * s + (1911 : K) * (v₃ : K) * c₁ * c₁ * c₁ * s - (972 : K) * (v₃ : K) * c₁ * c₁ * c₁ + (255 : K) * c₁ * c₁ * c₁ * s)) / ((128 : K) * s * c₂ * c₂)), ((((201363 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s * s + (11910 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s * s - (82620 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s + (562254 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s * s + (817971 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s * s - (619164 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s + (157464 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ + (504222 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s * s - (207036 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s - (157464 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ + (360891 : K) * c₁ * c₁ * c₁ * c₁ * s * s)) / ((2048 : K) * c₂ * c₂ * s * s)), (((-(2761897 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s + (254379021 : K) * (v₂ : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s - (65241612 : K) * (v₂ : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s + (116639253 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s - (109444395 : K) * (v₂ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s - (3858840 : K) * (v₂ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s + (13384440 : K) * (v₂ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s + (560629530 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s - (192745656 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (13384440 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s + (325451557 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s + (324748319 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s - (265022604 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s + (100304568 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s - (17006112 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (328699845 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s - (242620920 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (46609344 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s + (51018336 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (451436557 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s - (127504044 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (53695224 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s - (34012224 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (206050407 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s)) / ((32768 : K) * c₂ * c₂ * s * s * s))]⟩,
       ⟨4, 1, [(((c₁ * c₁ * c₁ * s)) / ((8 : K) * c₂ * c₂ * c₂)), (((-(v₂ : K) * c₁ * c₁ * c₁ * c₁ * s - (972 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (2551 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s - c₁ * c₁ * c₁ * c₁ * s - (972 : K) * c₁ * c₁ * c₁ * c₁)) / ((384 : K) * c₂ * c₂ * c₂)), ((((653497 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s + (972 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s + (472392 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (617966 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (2479572 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s + (1736426 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (371304 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s + (472392 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (3963673 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s + (1031002 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (2479572 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s + (1082929 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (372276 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s)) / ((18432 : K) * s * c₂ * c₂ * c₂)), (((-(198492913 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s - (635199084 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (472392 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s - (153055008 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (2991235317 : K) * (v₂ : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s + (600662952 : K) * (v₂ : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s + (1205071992 : K) * (v₂ : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s + (437834685 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s - (2322631908 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s + (361852272 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s - (2395075203 : K) * (v₂ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s - (3852690156 : K) * (v₂ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s + (6176455914 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s - (1353626640 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s + (1205071992 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s + (2213551437 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s - (2739666564 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s + (362324664 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s + (153055008 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (5161747351 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s + (2976355821 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s - (3852690156 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s + (4523352309 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s - (1954289592 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s + (1577223839 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s - (1052233740 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s)) / ((884736 : K) * s * s * c₂ * c₂ * c₂))]⟩,
       ⟨1, 1, [((((3 : K) * c₁ * c₁)) / ((8 : K) * c₂ * c₂))]⟩,
       ⟨4, 1, [(((-c₁ * c₁ * c₁ * s)) / ((8 : K) * c₂ * c₂ * c₂)), ((((v₂ : K) * c₁ * c₁ * c₁ * c₁ * s + (972 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (2551 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s + c₁ * c₁ * c₁ * c₁ * s + (972 : K) * c₁ * c₁ * c₁ * c₁)) / ((384 : K) * c₂ * c₂ * c₂)), (((-(653497 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (972 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s - (472392 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (617966 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s + (2479572 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s - (1736426 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s + (371304 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s - (472392 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (3963673 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (1031002 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s + (2479572 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s - (1082929 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s + (372276 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s)) / ((18432 : K) * s * c₂ * c₂ * c₂)), ((((198492913 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s + (635199084 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s + (472392 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s + (153055008 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (2991235317 : K) * (v₂ : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s - (600662952 : K) * (v₂ : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (1205071992 : K) * (v₂ : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s - (437834685 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s + (2322631908 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (361852272 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s + (2395075203 : K) * (v₂ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s + (3852690156 : K) * (v₂ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (6176455914 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s + (1353626640 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (1205071992 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s - (2213551437 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s + (2739666564 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (362324664 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s - (153055008 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (5161747351 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s - (2976355821 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s + (3852690156 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (4523352309 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s + (1954289592 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (1577223839 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s + (1052233740 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s)) / ((884736 : K) * s * s * c₂ * c₂ * c₂))]⟩,
       ⟨2, 2, [(((c₁ * c₁ * c₁ * c₁ * c₁ * s * s + c₁ * c₁ * c₁ * c₁ * c₁ * s)) / (c₂ * c₂ * c₂ * c₂ * c₂)), (((-(385 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (385 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s + (4231 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s + (4231 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s - (769 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (769 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s)) / ((48 : K) * c₂ * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 2, [(((c₁ * c₁ * c₁ * c₁ * c₁ * s * s + c₁ * c₁ * c₁ * c₁ * c₁ * s)) / (c₂ * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨2, 3, [((((2052 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s + (4239 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s + (2187 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / ((128 : K) * s * c₂ * c₂ * c₂ * c₂)), (((-(175788 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s - (1027989 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (1560789 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s - (708588 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (2182644 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s + (4508883 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s + (2326239 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s - (1062252 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s - (2579301 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (2225637 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s - (708588 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / ((2048 : K) * s * s * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨4, 1, [(((-c₁ * c₁ * c₁ * s - c₁ * c₁ * c₁)) / ((8 : K) * c₂ * c₂ * c₂)), ((((v₂ : K) * c₁ * c₁ * c₁ * c₁ * s * s + (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s - (2551 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s * s - (1579 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s + (972 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ + c₁ * c₁ * c₁ * c₁ * s * s + c₁ * c₁ * c₁ * c₁ * s)) / ((384 : K) * s * c₂ * c₂ * c₂)), (((-(653497 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s - (653497 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s + (617966 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s + (616994 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (972 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s - (1736426 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s - (1736426 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (3963673 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s - (1484101 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s + (2007180 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s - (472392 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (1031002 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s - (658726 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s + (844668 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s + (472392 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (1082929 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s - (1082929 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s)) / ((18432 : K) * s * s * c₂ * c₂ * c₂)), ((((198492913 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s + (198492913 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s - (2991235317 : K) * (v₂ : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s - (2356036233 : K) * (v₂ : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s + (635199084 : K) * (v₂ : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (437834685 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s - (437834685 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s + (2395075203 : K) * (v₂ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s + (1794412251 : K) * (v₂ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s - (600190560 : K) * (v₂ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s + (472392 : K) * (v₂ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s - (6176455914 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s - (4489023090 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s + (1686960432 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (472392 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s - (2213551437 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s - (2213551437 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s - (5161747351 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s - (1309057195 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s + (2647618164 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (1052016984 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s + (153055008 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (2976355821 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s - (1022066229 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s + (2797036920 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s + (383582304 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s - (459165024 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (4523352309 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s - (3471118569 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s + (1414558404 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s + (668434680 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s + (306110016 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (1577223839 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s - (1577223839 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s)) / ((884736 : K) * c₂ * c₂ * c₂ * s * s * s))]⟩,
       ⟨2, 3, [(((-(6156 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (12717 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s - (6561 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / ((128 : K) * s * s * c₂ * c₂ * c₂)), ((((2052 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s + (4239 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s + (2187 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s - (5234652 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s - (8819145 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (1458729 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s + (2125764 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (2661444 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s + (4658175 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s + (1996731 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s)) / ((2048 : K) * c₂ * c₂ * c₂ * s * s * s))]⟩,
       ⟨1, 0, [(-(1 : K))]⟩,
       ⟨2, 1, [(((-(2052 : K) * (v₃ : K) * c₁ * c₂ * s - (2187 : K) * (v₃ : K) * c₁ * c₂)) / ((128 : K) * s * s)), (((-(21888 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₂ * s * s + (142884 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₂ * s + (177147 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₂ + (177840 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₂ * s * s + (189540 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₂ * s + (134064 : K) * (v₃ : K) * c₁ * c₁ * c₂ * s * s + (239112 : K) * (v₃ : K) * c₁ * c₁ * c₂ * s + (177147 : K) * (v₃ : K) * c₁ * c₁ * c₂)) / ((512 : K) * s * s * s))]⟩,
       ⟨2, 1, [((((6156 : K) * (v₃ : K) * c₂ * c₂ * s + (6561 : K) * (v₃ : K) * c₂ * c₂)) / ((128 : K) * s * s * s)), ((((196992 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₂ * c₂ * s * s + (209952 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₂ * c₂ * s - (861840 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₂ * c₂ * s * s - (1417176 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₂ * c₂ * s - (531441 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₂ * c₂ - (270864 : K) * (v₃ : K) * c₁ * c₂ * c₂ * s * s - (78732 : K) * (v₃ : K) * c₁ * c₂ * c₂ * s)) / ((512 : K) * s * s * s * s))]⟩,
       ⟨1, 0, [(-(1 : K))]⟩,
       ⟨1, -1, [(((-(128 : K) * s * s)) / ((27 : K) * c₁ * c₂ * (v₃ : K) * (((76 : K) * s) + (81 : K))))]⟩,
       ⟨1, -1, [((((128 : K) * s * s * s)) / ((81 : K) * (v₃ : K) * (((76 : K) * s) + (81 : K)) * c₂ * c₂))]⟩,
       ⟨⟨1, 0, [(-(1 : K))]⟩, ⟨1, -2, [((((16 : K) * s * s)) / ((81 : K) * c₁ * (v₃ : K) * (((76 : K) * s) + (81 : K))))]⟩, ⟨1, 1, [(((-(8 : K) * c₁ * s - (8 : K) * c₁)) / (c₂ * c₂))]⟩, ⟨1, -1, [((((128 : K) * s * s * s + (128 : K) * s * s)) / ((81 : K) * (v₃ : K) * (((76 : K) * s) + (81 : K)) * c₂ * c₂))]⟩⟩,
       ⟨⟨1, 0, [(-(1 : K))]⟩, ⟨1, -3, [(((-(64 : K) * c₂ * s * s * s)) / ((6561 : K) * (v₃ : K) * (((76 : K) * s) + (81 : K)) * c₁ * c₁))]⟩, ⟨1, 2, [((((162 : K) * c₁ * c₁)) / (c₂ * c₂ * c₂))]⟩, ⟨1, -1, [((((128 : K) * s * s * s)) / ((81 : K) * (v₃ : K) * (((76 : K) * s) + (81 : K)) * c₂ * c₂))]⟩⟩,
       ⟨⟨2, 1, [(((-(2052 : K) * (v₃ : K) * c₁ * c₂ * s - (2187 : K) * (v₃ : K) * c₁ * c₂)) / ((128 : K) * s * s)), (((-(21888 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₂ * s * s + (142884 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₂ * s + (177147 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₂ + (177840 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₂ * s * s + (189540 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₂ * s + (134064 : K) * (v₃ : K) * c₁ * c₁ * c₂ * s * s + (239112 : K) * (v₃ : K) * c₁ * c₁ * c₂ * s + (177147 : K) * (v₃ : K) * c₁ * c₁ * c₂)) / ((512 : K) * s * s * s))]⟩, ⟨2, 2, [(((-(18468 : K) * (v₃ : K) * c₁ * c₁ * c₂ * s - (19683 : K) * (v₃ : K) * c₁ * c₁ * c₂)) / ((1024 : K) * s * s * s)), (((-(3933684 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₂ * s * s + (1791153 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₂ * s + (6377292 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₂ - (1422036 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₂ * s * s - (1515591 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₂ * s + (1680588 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₂ * s * s + (5255361 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₂ * s + (6377292 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₂)) / ((16384 : K) * s * s * s * s))]⟩, ⟨2, 1, [((((2052 : K) * (v₃ : K) * c₁ * s + (2187 : K) * (v₃ : K) * c₁)) / ((128 : K) * s * s)), ((((21888 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * s * s + (23328 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * s - (177840 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * s * s - (355752 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * s - (177147 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ - (134064 : K) * (v₃ : K) * c₁ * c₁ * s * s - (239112 : K) * (v₃ : K) * c₁ * c₁ * s - (177147 : K) * (v₃ : K) * c₁ * c₁)) / ((512 : K) * s * s * s))]⟩, ⟨2, 2, [((((18468 : K) * (v₃ : K) * c₁ * c₁ * s + (19683 : K) * (v₃ : K) * c₁ * c₁)) / ((1024 : K) * s * s * s)), ((((3933684 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * s * s + (4192479 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * s + (1422036 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * s * s - (4468041 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * s - (6377292 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ - (1680588 : K) * (v₃ : K) * c₁ * c₁ * c₁ * s * s + (728271 : K) * (v₃ : K) * c₁ * c₁ * c₁ * s)) / ((16384 : K) * s * s * s * s))]⟩⟩⟩ := by
  dsimp (config := { zeta := true, beta := true, iota := true, proj := true }) only [B1StepStgCond]
  try generalize h__d1 : (((38 : K) * s * (v₂ : K)) - ((19 : K) * s * (v₃ : K)) + ((38 : K) * s) - ((18 : K) * (v₂ : K)) + ((6 : K) * (v₃ : K)) - (18 : K)) = d__1 at *
  try generalize h__d2 : (((36 : K) * s * (v₂ : K)) - ((36 : K) * s * (v₃ : K)) + ((36 : K) * s) - ((19 : K) * (v₃ : K))) = d__2 at *
  try generalize h__d3 : (((3 : K) * (v₂ : K)) - (v₃ : K) + (3 : K)) = d__3 at *
  try generalize h__d4 : (((76 : K) * s) + (81 : K)) = d__4 at *
  try generalize h__d5 : (s - (21 : K)) = d__5 at *
  try generalize h__d6 : (s + (1 : K)) = d__6 at *
  try generalize h__d7 : (s - (1 : K)) = d__7 at *
  try generalize h__d8 : (s - (2 : K)) = d__8 at *
  try generalize h__d9 : (s - (3 : K)) = d__9 at *
  refine ⟨⟨by omega, by omega, by omega, by omega, by omega, by omega,
      by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
      by omega, by omega, by omega, by omega⟩,
     ⟨by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (8 : K) ≠ 0)) hc1) hs_nz4) (mul_ne_zero (hc2) hc2))⟩, by b1_jp,
      (by b1_om), by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (hc1) hs) (mul_ne_zero (mul_ne_zero ((by norm_num : (3 : K) ≠ 0)) hc2) hc2))⟩, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (hc1) hs_nz4) ((by norm_num : (1296 : K) ≠ 0)))⟩, by b1_jp,
      (by b1_om), by b1_jp⟩,
     ⟨⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-1 : K) ≠ 0)) hs_nz4) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (8 : K) ≠ 0)) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-1 : K) ≠ 0)) hs_nz4) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (8 : K) ≠ 0)) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-1 : K) ≠ 0)) hs_nz4) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (8 : K) ≠ 0)) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-1 : K) ≠ 0)) hc1) hs_nz4) (mul_ne_zero ((by norm_num : (3 : K) ≠ 0)) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-1 : K) ≠ 0)) hc1) hs_nz4) (mul_ne_zero ((by norm_num : (3 : K) ≠ 0)) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      by b1_jp,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (3 : K) ≠ 0)) hc1) hc1) (mul_ne_zero (mul_ne_zero ((by norm_num : (8 : K) ≠ 0)) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩⟩,
     ⟨by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev⟩,
     ⟨by b1_jp, (by b1_om), by b1_jp, by b1_jp,
      by b1_jp, (by b1_om), by b1_jp,
      by b1_jp, by b1_jp, (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_zto, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (27 : K) ≠ 0)) hv_nz1) hs_nz4) hs_nz3) hc1) hc1) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (128 : K) ≠ 0)) hs) hc2) hc2) hc2) hc2))⟩, by b1_jp,
      (by b1_om), by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_zto, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-81 : K) ≠ 0)) hv_nz1) hs_nz4) hs_nz3) hc1) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (128 : K) ≠ 0)) hs) hs) hc2) hc2) hc2))⟩, by b1_jp⟩,
     ⟨⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-1 : K) ≠ 0)) hs) hs_nz4) hc1) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-1 : K) ≠ 0)) hs) hs_nz4) hc1) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-1 : K) ≠ 0)) hs) hs_nz4) hc1) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (by norm_num : (-1 : K) ≠ 0), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-27 : K) ≠ 0)) hc1) hc2) hv_nz1) hs_nz3) (mul_ne_zero (mul_ne_zero ((by norm_num : (128 : K) ≠ 0)) hs) hs)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (81 : K) ≠ 0)) hv_nz1) hs_nz3) hc2) hc2) (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (128 : K) ≠ 0)) hs) hs) hs)), by b1_om, by b1_om, by b1_eq⟩,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp⟩⟩

set_option linter.unusedVariables false in
set_option maxHeartbeats 2400000 in
private theorem c1a_Bm_eq1_L3_cond {K : Type u} [Field K] [CharZero K]
    (v₁ v₂ v₃ : ℤ) {c₁ c₂ s : K}
    (hc1 : c₁ ≠ 0) (hc2 : c₂ ≠ 0) (hs : s ≠ 0)
    (hv1 : v₁ = -v₂ + v₃ - 2)
    (hv2 : v₂ ≤ -2)
    (hv3 : v₃ ≠ 0)
    (hha : 3 * v₂ - v₃ + 3 ≠ 0)
    (hv_nz1 : (v₃ : K) ≠ 0)
    (hv_nz2 : (((3 : K) * (v₂ : K)) - (v₃ : K) + (3 : K)) ≠ 0)
    (hs_nz1 : (((36 : K) * s * (v₂ : K)) - ((36 : K) * s * (v₃ : K)) + ((36 : K) * s) - ((19 : K) * (v₃ : K))) ≠ 0)
    (hs_nz2 : (((38 : K) * s * (v₂ : K)) - ((19 : K) * s * (v₃ : K)) + ((38 : K) * s) - ((18 : K) * (v₂ : K)) + ((6 : K) * (v₃ : K)) - (18 : K)) ≠ 0)
    (hs_nz3 : (((76 : K) * s) + (81 : K)) ≠ 0)
    (hs_nz4 : (s + (1 : K)) ≠ 0)
    (hs_nz5 : (s - (1 : K)) ≠ 0)
    (hs_nz6 : (s - (2 : K)) ≠ 0)
    (hs_nz7 : (s - (21 : K)) ≠ 0)
    (hs_nz8 : (s - (3 : K)) ≠ 0) :
    B1StepStgCond ⟨.XE (.TL), .XR, .XE (.TL), .XL, .XL, .XE (.TR), .XL, .XL, .XR, .XL, .XL, .XR, .XE (.TE 1), .XR, .XL, .XR⟩ (-v₂ + v₃ - 2) (v₂) (v₃) (c₁) c₂
      ⟨(-v₁ - 1), (-v₁ + v₃ - 1), (-v₁ - v₂ + v₃ - 1), (-v₁ - v₂ + 2 * v₃ - 2)⟩ ⟨(-v₃), (-v₁ + v₃ - 1), (-v₂), (-v₁ - v₂ + 2 * v₃ - 2)⟩ ⟨(v₂ - v₃ + 1), (v₂ + 1), 1, v₃⟩
      ⟨⟨2, 1, [(-(3 : K)), ((8 : K) * (v₂ : K) * c₁ + (16 : K) * (v₃ : K) * c₁ + (8 : K) * c₁)]⟩, ⟨2, 2, [(-(6 : K) * c₁), ((16 : K) * (v₂ : K) * c₁ * c₁ + (32 : K) * (v₃ : K) * c₁ * c₁ + (16 : K) * c₁ * c₁)]⟩, ⟨2, 1, [(((3 : K)) / (c₂)), ((((16 : K) * (v₂ : K) * c₁ - (40 : K) * (v₃ : K) * c₁ - (8 : K) * c₁)) / (c₂))]⟩, ⟨2, 2, [((((6 : K) * c₁)) / (c₂)), ((((32 : K) * (v₂ : K) * c₁ * c₁ - (80 : K) * (v₃ : K) * c₁ * c₁ + (32 : K) * c₁ * c₁)) / (c₂))]⟩⟩
      ⟨⟨2, 0, [(((-(19 : K))) / ((3 : K))), ((((1423 : K) * (v₂ : K) * c₁ + (116 : K) * (v₃ : K) * c₁ + (1423 : K) * c₁)) / ((9 : K)))]⟩, ⟨2, 2, [(((-(57 : K) * c₁)) / ((2 : K))), ((((1575 : K) * (v₂ : K) * c₁ * c₁ + (420 : K) * (v₃ : K) * c₁ * c₁ + (1575 : K) * c₁ * c₁)) / ((2 : K)))]⟩, ⟨2, 0, [(((16 : K)) / ((3 : K) * c₂)), (((-(127 : K) * (v₂ : K) * c₁ - (1655 : K) * (v₃ : K) * c₁ - (1423 : K) * c₁)) / ((9 : K) * c₂))]⟩, ⟨2, 2, [((((24 : K) * c₁)) / (c₂)), (((-(255 : K) * (v₂ : K) * c₁ * c₁ - (1911 : K) * (v₃ : K) * c₁ * c₁ - (255 : K) * c₁ * c₁)) / ((2 : K) * c₂))]⟩⟩
      ⟨⟨2, 1, [(((-(2052 : K) * (v₃ : K) * c₁ * c₂ * s - (2187 : K) * (v₃ : K) * c₁ * c₂)) / ((128 : K) * s * s)), (((-(21888 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₂ * s * s + (142884 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₂ * s + (177147 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₂ + (177840 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₂ * s * s + (189540 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₂ * s + (134064 : K) * (v₃ : K) * c₁ * c₁ * c₂ * s * s + (239112 : K) * (v₃ : K) * c₁ * c₁ * c₂ * s + (177147 : K) * (v₃ : K) * c₁ * c₁ * c₂)) / ((512 : K) * s * s * s))]⟩, ⟨2, 2, [(((-(18468 : K) * (v₃ : K) * c₁ * c₁ * c₂ * s - (19683 : K) * (v₃ : K) * c₁ * c₁ * c₂)) / ((1024 : K) * s * s * s)), (((-(3933684 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₂ * s * s + (1791153 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₂ * s + (6377292 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₂ - (1422036 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₂ * s * s - (1515591 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₂ * s + (1680588 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₂ * s * s + (5255361 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₂ * s + (6377292 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₂)) / ((16384 : K) * s * s * s * s))]⟩, ⟨2, 1, [((((2052 : K) * (v₃ : K) * c₁ * s + (2187 : K) * (v₃ : K) * c₁)) / ((128 : K) * s * s)), ((((21888 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * s * s + (23328 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * s - (177840 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * s * s - (355752 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * s - (177147 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ - (134064 : K) * (v₃ : K) * c₁ * c₁ * s * s - (239112 : K) * (v₃ : K) * c₁ * c₁ * s - (177147 : K) * (v₃ : K) * c₁ * c₁)) / ((512 : K) * s * s * s))]⟩, ⟨2, 2, [((((18468 : K) * (v₃ : K) * c₁ * c₁ * s + (19683 : K) * (v₃ : K) * c₁ * c₁)) / ((1024 : K) * s * s * s)), ((((3933684 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * s * s + (4192479 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * s + (1422036 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * s * s - (4468041 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * s - (6377292 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ - (1680588 : K) * (v₃ : K) * c₁ * c₁ * c₁ * s * s + (728271 : K) * (v₃ : K) * c₁ * c₁ * c₁ * s)) / ((16384 : K) * s * s * s * s))]⟩⟩
      ⟨(-v₃), (v₁ - v₂ - v₃), 1, (v₁ - v₂)⟩ ⟨(-v₁ - 1), (v₁ - v₃ + 1), (-v₁ - v₂ + v₃ - 1), (v₁ - v₂)⟩ ⟨(-2 * v₁ + v₂ + v₃ - 1), (-2 * v₁ + v₂ + 2 * v₃ - 1), (-2 * v₁ + 2 * v₃ - 1), (-2 * v₁ + 3 * v₃ - 2)⟩
      ⟨⟨2, 3, [(((-(18 : K) * c₁)) / (c₂)), (((-(48 : K) * (v₂ : K) * c₁ * c₁ + (336 : K) * (v₃ : K) * c₁ * c₁ - (48 : K) * c₁ * c₁)) / (c₂))]⟩,
       ⟨2, 2, [(((-(152 : K) * c₁)) / (c₂)), ((((27613 : K) * (v₂ : K) * c₁ * c₁ + (38165 : K) * (v₃ : K) * c₁ * c₁ + (27613 : K) * c₁ * c₁)) / ((6 : K) * c₂))]⟩,
       ⟨2, 3, [(((-(37896336 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₂ * s * s - (80779032 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₂ * s - (43046721 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₂)) / ((131072 : K) * s * s * s * s * s)), (((-(9688829904 : K) * (v₂ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₂ * s * s * s - (8374092984 : K) * (v₂ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₂ * s * s + (15166794699 : K) * (v₂ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₂ * s + (13947137604 : K) * (v₂ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₂ + (10219378608 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₂ * s * s * s + (34061825160 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₂ * s * s + (37780672131 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₂ * s + (13947137604 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₂ + (13352142384 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₂ * s * s * s + (30399842376 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₂ * s * s + (30319240491 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₂ * s + (13947137604 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₂)) / ((2097152 : K) * s * s * s * s * s * s))]⟩,
       ⟨2, 1, [(19 : K), (-(525 : K) * (v₂ : K) * c₁ - (140 : K) * (v₃ : K) * c₁ - (525 : K) * c₁)]⟩,
       ⟨2, 2, [(((-(6156 : K) * (v₃ : K) * c₁ * s - (6561 : K) * (v₃ : K) * c₁)) / ((128 : K) * s * s)), (((-(196992 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * s * s + (288684 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * s + (531441 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ + (861840 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * s * s + (918540 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * s + (467856 : K) * (v₃ : K) * c₁ * c₁ * s * s + (935064 : K) * (v₃ : K) * c₁ * c₁ * s + (688905 : K) * (v₃ : K) * c₁ * c₁)) / ((512 : K) * s * s * s))]⟩,
       ⟨2, 3, [(((-(18468 : K) * (v₃ : K) * c₁ * c₁ * s - (19683 : K) * (v₃ : K) * c₁ * c₁)) / ((64 : K) * c₂ * s * s * s)), (((-(590976 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * s * s - (629856 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * s + (2585520 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * s * s + (4251528 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * s + (1594323 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ + (2807136 : K) * (v₃ : K) * c₁ * c₁ * c₁ * s * s + (2361960 : K) * (v₃ : K) * c₁ * c₁ * c₁ * s)) / ((256 : K) * c₂ * s * s * s * s))]⟩,
       ⟨2, 3, [((((6156 : K) * (v₃ : K) * c₁ * c₁ * s + (6561 : K) * (v₃ : K) * c₁ * c₁)) / ((64 : K) * c₂ * s * s)), ((((196992 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * s * s + (209952 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * s - (861840 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * s * s - (1417176 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * s - (531441 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ - (270864 : K) * (v₃ : K) * c₁ * c₁ * c₁ * s * s - (725112 : K) * (v₃ : K) * c₁ * c₁ * c₁ * s - (688905 : K) * (v₃ : K) * c₁ * c₁ * c₁)) / ((256 : K) * c₂ * s * s * s))]⟩,
       ⟨2, 4, [((((55404 : K) * (v₃ : K) * c₁ * c₁ * c₁ * s + (59049 : K) * (v₃ : K) * c₁ * c₁ * c₁)) / ((128 : K) * c₂ * s * s * s)), ((((1772928 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s * s + (1889568 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s - (7756560 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s * s - (12754584 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s - (4782969 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ - (2437776 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s * s - (708588 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s)) / ((512 : K) * c₂ * s * s * s * s))]⟩,
       ⟨2, 4, [(((-(116964 : K) * (v₃ : K) * c₁ * c₁ * s - (124659 : K) * (v₃ : K) * c₁ * c₁)) / ((64 : K) * s * s)), ((((9184752 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * s * s + (19263096 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * s + (10097379 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ + (19822320 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * s * s + (21126420 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * s + (18074016 : K) * (v₃ : K) * c₁ * c₁ * c₁ * s * s + (24748092 : K) * (v₃ : K) * c₁ * c₁ * c₁ * s + (10097379 : K) * (v₃ : K) * c₁ * c₁ * c₁)) / ((256 : K) * s * s * s))]⟩,
       ⟨2, 7, [(((-(341067024 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (727011288 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s - (387420489 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / ((8192 : K) * c₂ * s * s * s * s * s)), (((-(21828289536 : K) * (v₂ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s - (18902293488 : K) * (v₂ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s + (34093003032 : K) * (v₂ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s + (31381059609 : K) * (v₂ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (95498766720 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s + (231189589584 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s + (167365651248 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s + (31381059609 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (30013898112 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s + (68339061072 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s + (68186006064 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s + (31381059609 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / ((32768 : K) * c₂ * s * s * s * s * s * s))]⟩,
       ⟨2, 6, [((((1052676 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s + (1121931 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁)) / ((64 : K) * c₂ * s * s * s)), (((-(82662768 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (88101108 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s - (178400880 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (275404536 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s - (90876411 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (162666144 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (137466072 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s)) / ((256 : K) * c₂ * s * s * s * s))]⟩,
       ⟨2, 5, [(((-(1052676 : K) * (v₃ : K) * c₁ * c₁ * c₁ * s - (1121931 : K) * (v₃ : K) * c₁ * c₁ * c₁)) / ((128 : K) * s * s * s)), ((((82662768 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s * s + (173367864 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s + (90876411 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ + (178400880 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s * s + (190137780 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s + (162666144 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s * s + (222732828 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s + (90876411 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁)) / ((512 : K) * s * s * s * s))]⟩,
       ⟨2, 5, [(((-(350892 : K) * (v₃ : K) * c₁ * c₁ * c₁ * s - (373977 : K) * (v₃ : K) * c₁ * c₁ * c₁)) / ((128 : K) * s * s)), ((((27554256 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s * s + (57789288 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s + (30292137 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ + (59466960 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s * s + (63379260 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s + (54222048 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s * s + (65822868 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s + (21316689 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁)) / ((512 : K) * s * s * s))]⟩,
       ⟨2, 8, [(((-(6480273456 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (13813214472 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s - (7360989291 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / ((8192 : K) * c₂ * s * s * s * s * s)), ((((301503249216 : K) * (v₂ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s + (1167580128528 : K) * (v₂ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s + (1461350084508 : K) * (v₂ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s + (596240132571 : K) * (v₂ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (2005474101120 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s + (4799728523376 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s + (3396902847552 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s + (596240132571 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (1286504814528 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s + (2825165865168 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s + (2109117142116 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s + (596240132571 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / ((32768 : K) * c₂ * s * s * s * s * s * s))]⟩,
       ⟨2, 2, [((38 : K) * c₁), (-(1050 : K) * (v₂ : K) * c₁ * c₁ - (280 : K) * (v₃ : K) * c₁ * c₁ - (1050 : K) * c₁ * c₁)]⟩,
       ⟨2, 3, [(((-(6156 : K) * (v₃ : K) * c₁ * c₁ * s - (6561 : K) * (v₃ : K) * c₁ * c₁)) / ((64 : K) * s * s)), (((-(196992 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * s * s + (288684 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * s + (531441 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ + (861840 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * s * s + (918540 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * s + (270864 : K) * (v₃ : K) * c₁ * c₁ * c₁ * s * s + (577368 : K) * (v₃ : K) * c₁ * c₁ * c₁ * s + (531441 : K) * (v₃ : K) * c₁ * c₁ * c₁)) / ((256 : K) * s * s * s))]⟩,
       ⟨2, -3, [(((-(64 : K) * c₂ * s * s * s)) / ((243 : K) * (v₃ : K) * (((76 : K) * s) + (81 : K)) * c₁ * c₁)), ((((38912 : K) * (v₂ : K) * c₂ * s * s * s * s + (41472 : K) * (v₂ : K) * c₂ * s * s * s - (170240 : K) * (v₃ : K) * c₂ * s * s * s * s - (279936 : K) * (v₃ : K) * c₂ * s * s * s - (104976 : K) * (v₃ : K) * c₂ * s * s - (53504 : K) * c₂ * s * s * s * s - (44736 : K) * c₂ * s * s * s - (31104 : K) * c₂ * s * s)) / ((243 : K) * c₁ * (v₃ : K) * (((76 : K) * s) + (81 : K)) * (((76 : K) * s) + (81 : K))))]⟩,
       ⟨2, 1, [((((9 : K) * c₁)) / ((2 : K) * s))]⟩,
       ⟨2, 0, [(1 : K), (((-(8 : K) * c₁ * s - (6 : K) * c₁)) / (s))]⟩,
       ⟨2, 0, [(1 : K), (((-(27 : K) * c₁ * s + (6 : K) * c₁)) / (s))]⟩,
       ⟨2, 0, [(1 : K), (((-(105 : K) * c₁)) / ((4 : K) * s))]⟩,
       ⟨2, 0, [c₁, ((((8 : K) * (v₂ : K) * c₁ * c₁ * s + (6 : K) * (v₂ : K) * c₁ * c₁ - (8 : K) * (v₃ : K) * c₁ * c₁ * s - (6 : K) * (v₃ : K) * c₁ * c₁ + (16 : K) * c₁ * c₁ * s + (12 : K) * c₁ * c₁)) / (s))]⟩,
       ⟨2, 0, [c₂, (((-(8 : K) * (v₂ : K) * c₁ * c₂ * s - (6 : K) * (v₂ : K) * c₁ * c₂)) / (s))]⟩,
       ⟨1, 0, [(1 : K)]⟩,
       ⟨2, 0, [c₁, ((((27 : K) * (v₂ : K) * c₁ * c₁ * s - (6 : K) * (v₂ : K) * c₁ * c₁ - (27 : K) * (v₃ : K) * c₁ * c₁ * s + (6 : K) * (v₃ : K) * c₁ * c₁ + (54 : K) * c₁ * c₁ * s - (12 : K) * c₁ * c₁)) / (s))]⟩,
       ⟨2, 0, [c₂, (((-(27 : K) * (v₂ : K) * c₁ * c₂ * s + (6 : K) * (v₂ : K) * c₁ * c₂)) / (s))]⟩,
       ⟨1, 0, [(1 : K)]⟩,
       ⟨1, 0, [c₁]⟩,
       ⟨2, 0, [c₂, (((-(105 : K) * (v₂ : K) * c₁ * c₂)) / ((4 : K) * s))]⟩,
       ⟨2, 0, [(1 : K), (((-(105 : K) * (v₃ : K) * c₁)) / ((4 : K) * s))]⟩,
       ⟨2, 2, [(((-(6156 : K) * (v₃ : K) * c₁ * c₁ * s - (6561 : K) * (v₃ : K) * c₁ * c₁)) / ((128 : K) * s * s)), (((-(393984 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * s * s - (69012 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * s + (373977 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ + (1058832 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * s * s + (1276236 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * s + (157464 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ + (73872 : K) * (v₃ : K) * c₁ * c₁ * c₁ * s * s + (219672 : K) * (v₃ : K) * c₁ * c₁ * c₁ * s + (373977 : K) * (v₃ : K) * c₁ * c₁ * c₁)) / ((512 : K) * s * s * s))]⟩,
       ⟨2, 2, [(((-(6156 : K) * (v₃ : K) * c₁ * c₂ * s - (6561 : K) * (v₃ : K) * c₁ * c₂)) / ((128 : K) * s * s)), ((((646380 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₂ * s + (688905 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₂ + (861840 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₂ * s * s + (918540 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₂ * s + (467856 : K) * (v₃ : K) * c₁ * c₁ * c₂ * s * s + (935064 : K) * (v₃ : K) * c₁ * c₁ * c₂ * s + (688905 : K) * (v₃ : K) * c₁ * c₁ * c₂)) / ((512 : K) * s * s * s))]⟩,
       ⟨2, 5, [(((-(37896336 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₂ * s * s - (80779032 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₂ * s - (43046721 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₂)) / ((8192 : K) * s * s * s * s)), (((-(606341376 : K) * (v₂ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₂ * s * s * s + (2231894736 : K) * (v₂ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₂ * s * s + (6823702440 : K) * (v₂ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₂ * s + (4003345053 : K) * (v₂ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₂ + (5305487040 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₂ * s * s * s + (11309064480 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₂ * s * s + (6026540940 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₂ * s + (2273780160 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₂ * s * s * s + (7078636656 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₂ * s * s + (8717758164 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₂ * s + (4003345053 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₂)) / ((16384 : K) * s * s * s * s * s))]⟩,
       ⟨2, 3, [(((-(18468 : K) * (v₃ : K) * c₁ * c₁ * c₁ * s - (19683 : K) * (v₃ : K) * c₁ * c₁ * c₁)) / ((64 : K) * c₂ * s * s * s)), (((-(2585520 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s * s - (2312388 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s + (472392 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ + (4580064 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s * s + (5934060 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s + (1121931 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ - (1181952 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s * s - (1003104 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s + (944784 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁)) / ((256 : K) * c₂ * s * s * s * s))]⟩,
       ⟨2, 3, [(((-(18468 : K) * (v₃ : K) * c₁ * c₁ * s - (19683 : K) * (v₃ : K) * c₁ * c₁)) / ((64 : K) * s * s * s)), ((((1403568 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * s * s + (1052676 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * s - (472392 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ + (2585520 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * s * s + (4251528 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * s + (1594323 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ + (2807136 : K) * (v₃ : K) * c₁ * c₁ * c₁ * s * s + (2361960 : K) * (v₃ : K) * c₁ * c₁ * c₁ * s)) / ((256 : K) * s * s * s * s))]⟩,
       ⟨2, 4, [((((55404 : K) * (v₃ : K) * c₁ * c₁ * c₁ * s + (59049 : K) * (v₃ : K) * c₁ * c₁ * c₁)) / ((128 : K) * c₂ * s * s * s)), ((((886464 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s * s + (944784 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s - (3878280 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s * s - (9286002 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s - (5491557 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ - (1218888 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s * s - (354294 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s)) / ((256 : K) * c₂ * s * s * s * s))]⟩,
       ⟨2, 7, [((((341067024 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s + (727011288 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s + (387420489 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / ((8192 : K) * c₂ * s * s * s * s * s)), ((((21828289536 : K) * (v₂ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s + (10716684912 : K) * (v₂ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (51541273944 : K) * (v₂ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s - (40679151345 : K) * (v₂ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (95498766720 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s - (258816018528 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (226253565576 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s - (62762119218 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (30013898112 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s - (76524669648 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (85634276976 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s - (40679151345 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / ((32768 : K) * c₂ * s * s * s * s * s * s))]⟩,
       ⟨1, 4, [((((55404 : K) * (v₃ : K) * c₁ * c₁ * c₁ * s + (59049 : K) * (v₃ : K) * c₁ * c₁ * c₁)) / ((128 : K) * c₂ * s * s * s))]⟩,
       ⟨2, 10, [((((6298825799232 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s + (20139666700176 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s + (21464644772556 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s + (7625597484987 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / ((524288 : K) * c₂ * s * s * s * s * s * s * s * s)), (((-(75585909590784 : K) * (v₂ : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s - (751880890139904 : K) * (v₂ : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s - (1888888739984928 : K) * (v₂ : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (1830143396396880 : K) * (v₂ : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s - (617673396283947 : K) * (v₂ : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (2645506835677440 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s - (9989274683287296 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s - (13909089812616288 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (8418659623425648 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s - (1853020188851841 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (1511718191815680 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s - (4850427382555968 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s - (5892442483488336 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (3351873738956508 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s - (800687735923635 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / ((2097152 : K) * c₂ * s * s * s * s * s * s * s * s * s))]⟩,
       ⟨1, 9, [(((-(2099608599744 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s - (6713222233392 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (7154881590852 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s - (2541865828329 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / ((1048576 : K) * c₂ * s * s * s * s * s * s * s))]⟩,
       ⟨1, 13, [(((-(1473471721562743296 : K) * (v₂ : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s * s - (5583682313290395648 : K) * (v₂ : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s - (7066847927758156992 : K) * (v₂ : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s - (2378454357957385248 : K) * (v₂ : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s + (1478710110703769118 : K) * (v₂ : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s + (900567811781994726 : K) * (v₂ : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (736735860781371648 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s * s + (2908167871505414400 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s + (4029343116704212320 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s + (1982045298297821040 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (176036917940924895 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s - (300189270593998242 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (1473471721562743296 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s * s - (5583682313290395648 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s - (7066847927758156992 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s - (2378454357957385248 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s + (1478710110703769118 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s + (900567811781994726 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / ((67108864 : K) * c₂ * s * s * s * s * s * s * s * s * s * s * s))]⟩,
       ⟨1, 12, [((((12925190540024064 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s + (55102128091681536 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s + (88090902146569824 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s + (62590904156773296 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s + (16677181699666569 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / ((67108864 : K) * s * s * s * s * s * s * s * s * s))]⟩,
       ⟨1, 10, [((((6298825799232 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s + (20139666700176 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s + (21464644772556 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s + (7625597484987 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / ((524288 : K) * c₂ * s * s * s * s * s * s * s * s))]⟩,
       ⟨1, 9, [(((-(2099608599744 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s - (6713222233392 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (7154881590852 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s - (2541865828329 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / ((1048576 : K) * s * s * s * s * s * s * s))]⟩,
       ⟨1, 4, [(((-(701784 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * s * s - (415530 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * s + (354294 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ + (350892 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * s * s + (263169 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * s - (118098 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ - (701784 : K) * (v₃ : K) * c₁ * c₁ * c₁ * s * s - (415530 : K) * (v₃ : K) * c₁ * c₁ * c₁ * s + (354294 : K) * (v₃ : K) * c₁ * c₁ * c₁)) / ((64 : K) * s * s * s * s))]⟩,
       ⟨1, 3, [((((6156 : K) * (v₃ : K) * c₁ * c₂ * s + (6561 : K) * (v₃ : K) * c₁ * c₂)) / ((64 : K) * s * s))]⟩,
       ⟨1, 0, [(((-c₂)) / (c₁))]⟩,
       ⟨1, -4, [(((-(64 : K) * s * s * s * s)) / ((243 : K) * (v₃ : K) * c₁ * c₁ * c₁ * (((38 : K) * s * (v₂ : K)) - ((19 : K) * s * (v₃ : K)) + ((38 : K) * s) - ((18 : K) * (v₂ : K)) + ((6 : K) * (v₃ : K)) - (18 : K)) * (((76 : K) * s) + (81 : K))))]⟩,
       ⟨1, -3, [((((64 : K) * s * s)) / ((81 : K) * c₁ * c₂ * (v₃ : K) * (((76 : K) * s) + (81 : K))))]⟩,
       ⟨1, 0, [(((-c₁)) / (c₂))]⟩,
       ⟨⟨1, -3, [(((-(1216 : K) * s * s * s * s)) / ((243 : K) * (v₃ : K) * c₁ * c₁ * c₁ * (((38 : K) * s * (v₂ : K)) - ((19 : K) * s * (v₃ : K)) + ((38 : K) * s) - ((18 : K) * (v₂ : K)) + ((6 : K) * (v₃ : K)) - (18 : K)) * (((76 : K) * s) + (81 : K))))]⟩, ⟨1, -1, [((((2432 : K) * s * s)) / ((81 : K) * c₂ * (v₃ : K) * (((76 : K) * s) + (81 : K))))]⟩, ⟨1, -2, [(((s * s)) / ((6 : K) * c₁ * c₁ * (((38 : K) * s * (v₂ : K)) - ((19 : K) * s * (v₃ : K)) + ((38 : K) * s) - ((18 : K) * (v₂ : K)) + ((6 : K) * (v₃ : K)) - (18 : K))))]⟩, ⟨1, 0, [(((-c₁)) / (c₂))]⟩⟩,
       ⟨⟨1, 4, [(((-(701784 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * s * s - (415530 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * s + (354294 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ + (350892 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * s * s + (263169 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * s - (118098 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ - (701784 : K) * (v₃ : K) * c₁ * c₁ * c₁ * s * s - (415530 : K) * (v₃ : K) * c₁ * c₁ * c₁ * s + (354294 : K) * (v₃ : K) * c₁ * c₁ * c₁)) / ((64 : K) * s * s * s * s))]⟩, ⟨1, 1, [(((-(38 : K) * (v₂ : K) * c₁ * c₁ * s + (18 : K) * (v₂ : K) * c₁ * c₁ + (19 : K) * (v₃ : K) * c₁ * c₁ * s - (6 : K) * (v₃ : K) * c₁ * c₁ - (38 : K) * c₁ * c₁ * s + (18 : K) * c₁ * c₁)) / (s))]⟩, ⟨1, 3, [(((-(18468 : K) * (v₃ : K) * c₁ * c₁ * s - (19683 : K) * (v₃ : K) * c₁ * c₁)) / ((64 : K) * c₂ * s * s * s))]⟩, ⟨1, 0, [(((-c₁)) / (c₂))]⟩⟩,
       ⟨⟨1, 3, [((((6156 : K) * (v₃ : K) * c₁ * c₂ * s + (6561 : K) * (v₃ : K) * c₁ * c₂)) / ((64 : K) * s * s))]⟩, ⟨1, 4, [((((55404 : K) * (v₃ : K) * c₁ * c₁ * c₂ * s + (59049 : K) * (v₃ : K) * c₁ * c₁ * c₂)) / ((128 : K) * s * s * s))]⟩, ⟨1, 3, [(((-(6156 : K) * (v₃ : K) * c₁ * s - (6561 : K) * (v₃ : K) * c₁)) / ((64 : K) * s * s))]⟩, ⟨1, 4, [(((-(55404 : K) * (v₃ : K) * c₁ * c₁ * s - (59049 : K) * (v₃ : K) * c₁ * c₁)) / ((128 : K) * s * s * s))]⟩⟩⟩ := by
  dsimp (config := { zeta := true, beta := true, iota := true, proj := true }) only [B1StepStgCond]
  try generalize h__d1 : (((38 : K) * s * (v₂ : K)) - ((19 : K) * s * (v₃ : K)) + ((38 : K) * s) - ((18 : K) * (v₂ : K)) + ((6 : K) * (v₃ : K)) - (18 : K)) = d__1 at *
  try generalize h__d2 : (((36 : K) * s * (v₂ : K)) - ((36 : K) * s * (v₃ : K)) + ((36 : K) * s) - ((19 : K) * (v₃ : K))) = d__2 at *
  try generalize h__d3 : (((3 : K) * (v₂ : K)) - (v₃ : K) + (3 : K)) = d__3 at *
  try generalize h__d4 : (((76 : K) * s) + (81 : K)) = d__4 at *
  try generalize h__d5 : (s - (21 : K)) = d__5 at *
  try generalize h__d6 : (s + (1 : K)) = d__6 at *
  try generalize h__d7 : (s - (1 : K)) = d__7 at *
  try generalize h__d8 : (s - (2 : K)) = d__8 at *
  try generalize h__d9 : (s - (3 : K)) = d__9 at *
  refine ⟨⟨by omega, by omega, by omega, by omega, by omega, by omega,
      by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
      by omega, by omega, by omega, by omega⟩,
     ⟨by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-81 : K) ≠ 0)) hc1) hv_nz1) hs_nz3) (mul_ne_zero (mul_ne_zero ((by norm_num : (128 : K) ≠ 0)) hs) hs))⟩, by b1_jp,
      (by b1_om), by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (81 : K) ≠ 0)) hv_nz1) hs_nz3) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (64 : K) ≠ 0)) hc2) hs) hs))⟩, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-4617 : K) ≠ 0)) hv_nz1) hs_nz3) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero ((by norm_num : (128 : K) ≠ 0)) hs) hs))⟩, by b1_jp,
      (by b1_om), by b1_jp⟩,
     ⟨⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-1121931 : K) ≠ 0)) hv_nz1) hv_nz1) hs_nz3) hs_nz3) hc1) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (8192 : K) ≠ 0)) hc2) hs) hs) hs) hs) hs)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-1121931 : K) ≠ 0)) hv_nz1) hv_nz1) hs_nz3) hs_nz3) hc1) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (8192 : K) ≠ 0)) hc2) hs) hs) hs) hs) hs)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-1121931 : K) ≠ 0)) hv_nz1) hv_nz1) hs_nz3) hs_nz3) hc1) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (8192 : K) ≠ 0)) hc2) hs) hs) hs) hs) hs)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-1539 : K) ≠ 0)) hv_nz1) hs_nz3) hc1) hc1) (mul_ne_zero (mul_ne_zero ((by norm_num : (64 : K) ≠ 0)) hs) hs)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-1539 : K) ≠ 0)) hv_nz1) hs_nz3) hc1) hc1) (mul_ne_zero (mul_ne_zero ((by norm_num : (64 : K) ≠ 0)) hs) hs)), by b1_om, by b1_om, by b1_eq⟩,
      by b1_jp,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (729 : K) ≠ 0)) hv_nz1) hs_nz3) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (128 : K) ≠ 0)) hc2) hs) hs) hs)), by b1_om, by b1_om, by b1_eq⟩⟩,
     ⟨by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev⟩,
     ⟨by b1_jp, (by b1_om), by b1_jp, by b1_jp,
      by b1_jp, (by b1_om), by b1_jp,
      by b1_jp, by b1_jp, (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_zto, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-1162261467 : K) ≠ 0)) hv_nz1) hv_nz1) hv_nz1) hv_nz1) hc1) hc1) hc1) hc1) hc1) hc1) hc1) hc1) hc1) hc1) hs_nz2) hs_nz3) hs_nz3) hs_nz3) hs_nz3) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (67108864 : K) ≠ 0)) hc2) hs) hs) hs) hs) hs) hs) hs) hs) hs) hs) hs))⟩, by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp⟩,
     ⟨⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (4782969 : K) ≠ 0)) hv_nz1) hv_nz1) hv_nz1) hs_nz3) hs_nz3) hs_nz3) hc1) hc1) hc1) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (1048576 : K) ≠ 0)) hc2) hs) hs) hs) hs) hs) hs) hs)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (4782969 : K) ≠ 0)) hv_nz1) hv_nz1) hv_nz1) hs_nz3) hs_nz3) hs_nz3) hc1) hc1) hc1) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (1048576 : K) ≠ 0)) hc2) hs) hs) hs) hs) hs) hs) hs)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (4782969 : K) ≠ 0)) hv_nz1) hv_nz1) hv_nz1) hs_nz3) hs_nz3) hs_nz3) hc1) hc1) hc1) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (1048576 : K) ≠ 0)) hc2) hs) hs) hs) hs) hs) hs) hs)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-243 : K) ≠ 0)) hv_nz1) hc1) hc1) hc1) hs_nz2) hs_nz3) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (64 : K) ≠ 0)) hs) hs) hs) hs)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (81 : K) ≠ 0)) hc1) hc2) hv_nz1) hs_nz3) (mul_ne_zero (mul_ne_zero ((by norm_num : (64 : K) ≠ 0)) hs) hs)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero ((by norm_num : (-1 : K) ≠ 0)) hc2) (hc1)), by b1_om, by b1_om, by b1_eq⟩,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp⟩⟩

set_option linter.unusedVariables false in
set_option maxHeartbeats 2400000 in
private theorem c1a_Bm_eq1_R0_cond {K : Type u} [Field K] [CharZero K]
    (v₁ v₂ v₃ : ℤ) {c₁ c₂ s : K}
    (hc1 : c₁ ≠ 0) (hc2 : c₂ ≠ 0) (hs : s ≠ 0)
    (hv1 : v₁ = -v₂ + v₃ - 2)
    (hv2 : v₂ ≤ -2)
    (hv3 : v₃ ≠ 0)
    (hha : 3 * v₂ - v₃ + 3 ≠ 0)
    (hv_nz1 : (v₃ : K) ≠ 0)
    (hv_nz2 : (((3 : K) * (v₂ : K)) - (v₃ : K) + (3 : K)) ≠ 0)
    (hs_nz1 : (((36 : K) * s * (v₂ : K)) - ((36 : K) * s * (v₃ : K)) + ((36 : K) * s) - ((19 : K) * (v₃ : K))) ≠ 0)
    (hs_nz2 : (((38 : K) * s * (v₂ : K)) - ((19 : K) * s * (v₃ : K)) + ((38 : K) * s) - ((18 : K) * (v₂ : K)) + ((6 : K) * (v₃ : K)) - (18 : K)) ≠ 0)
    (hs_nz3 : (((76 : K) * s) + (81 : K)) ≠ 0)
    (hs_nz4 : (s + (1 : K)) ≠ 0)
    (hs_nz5 : (s - (1 : K)) ≠ 0)
    (hs_nz6 : (s - (2 : K)) ≠ 0)
    (hs_nz7 : (s - (21 : K)) ≠ 0)
    (hs_nz8 : (s - (3 : K)) ≠ 0) :
    B1StepStgCond ⟨.XE (.TL), .XR, .XE (.TL), .XL, .XL, .XE (.TR), .XL, .XE (.TE 0), .XL, .XL, .XL, .XR, .XR, .XE (.TE 0), .XL, .XE (.TE 0)⟩ (-v₂ + v₃ - 2) (v₂) (v₃) (c₁) c₂
      ⟨(-v₃), 0, (-v₂), (-v₂ + v₃ - 1)⟩ ⟨(-v₃), 0, (-v₂), (-v₂ + v₃ - 1)⟩ ⟨(-v₃), 0, (-v₂), (-v₂ + v₃ - 1)⟩
      ⟨⟨4, 0, [(-(2 : K))]⟩, ⟨4, 1, [(-(4 : K) * c₁)]⟩, ⟨4, 0, [(((1 : K)) / (c₂))]⟩, ⟨4, 1, [((((2 : K) * c₁)) / (c₂))]⟩⟩
      ⟨⟨4, 0, [(-(2 : K))]⟩, ⟨4, 1, [(-(6 : K) * c₁)]⟩, ⟨4, 0, [(((1 : K)) / (c₂))]⟩, ⟨4, 1, [((((3 : K) * c₁)) / (c₂))]⟩⟩
      ⟨⟨4, 0, [(-s - (1 : K))]⟩, ⟨4, 1, [(((-(3 : K) * c₁ * s - (3 : K) * c₁)) / (s))]⟩, ⟨4, 0, [((s) / (c₂))]⟩, ⟨4, 1, [((((3 : K) * c₁)) / (c₂))]⟩⟩
      ⟨(-v₃), (v₁ - v₃ + 1), (-v₂), (v₁ - v₂)⟩ ⟨(-v₃), (v₁ + v₂ - v₃ + 2), (-2 * v₂ - 1), (v₁ - v₂)⟩ ⟨(-v₁ - 1), (-v₁ + v₃ - 1), (-v₁ - v₂ + v₃ - 1), (-v₁ - v₂ + 2 * v₃ - 2)⟩
      ⟨⟨2, 1, [(((-(4 : K) * c₁)) / (c₂))]⟩,
       ⟨2, 1, [(((-(6 : K) * c₁)) / (c₂))]⟩,
       ⟨2, 1, [(((-(3 : K) * c₁ * s - (3 : K) * c₁)) / (c₂))]⟩,
       ⟨2, 0, [(4 : K)]⟩,
       ⟨2, 0, [(((-s - (1 : K))) / (c₂)), ((((6 : K) * c₁ * s + (6 : K) * c₁)) / (c₂ * s))]⟩,
       ⟨2, 1, [(((-(6 : K) * c₁)) / (c₂ * c₂))]⟩,
       ⟨2, 1, [((((2 : K) * c₁ * s)) / (c₂ * c₂)), (((-(12 : K) * c₁ * c₁)) / (c₂ * c₂))]⟩,
       ⟨2, 2, [((((9 : K) * c₁ * c₁)) / (c₂ * c₂))]⟩,
       ⟨2, 1, [(((-(8 : K) * c₁ * s - (8 : K) * c₁)) / (c₂))]⟩,
       ⟨2, 3, [(((-(18 : K) * c₁ * c₁ * c₁ * s - (18 : K) * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂))]⟩,
       ⟨2, 3, [((((72 : K) * c₁ * c₁ * c₁)) / (c₂ * c₂))]⟩,
       ⟨2, 2, [(((-(36 : K) * c₁ * c₁ * s - (36 : K) * c₁ * c₁)) / (c₂ * s))]⟩,
       ⟨2, 2, [(((-(12 : K) * c₁ * c₁ * s - (12 : K) * c₁ * c₁)) / (c₂)), (((-(72 : K) * c₁ * c₁ * c₁ * s - (72 : K) * c₁ * c₁ * c₁)) / (c₂ * s))]⟩,
       ⟨2, 3, [(((-(72 : K) * c₁ * c₁ * c₁ * s - (72 : K) * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂))]⟩,
       ⟨2, 1, [((8 : K) * c₁)]⟩,
       ⟨2, 1, [(((-(2 : K) * c₁ * s - (2 : K) * c₁)) / (c₂))]⟩,
       ⟨2, -1, [(((-c₂ * c₂)) / ((6 : K) * c₁)), (((-c₂ * c₂)) / (s))]⟩,
       ⟨2, 1, [((((9 : K) * c₁)) / ((2 : K) * s))]⟩,
       ⟨2, 0, [(1 : K), (((-(6 : K) * c₁)) / (s))]⟩,
       ⟨2, 0, [(1 : K), ((((6 : K) * c₁)) / (s))]⟩,
       ⟨2, 0, [(1 : K), (((-(6 : K) * c₁)) / (s))]⟩,
       ⟨2, 0, [c₁, ((((6 : K) * (v₂ : K) * c₁ * c₁ - (6 : K) * (v₃ : K) * c₁ * c₁ + (12 : K) * c₁ * c₁)) / (s))]⟩,
       ⟨2, 0, [c₂, (((-(6 : K) * (v₂ : K) * c₁ * c₂)) / (s))]⟩,
       ⟨2, 0, [(1 : K), (((-(6 : K) * (v₃ : K) * c₁)) / (s))]⟩,
       ⟨1, 0, [c₁]⟩,
       ⟨1, 0, [c₂]⟩,
       ⟨2, 0, [(1 : K), ((((6 : K) * (v₃ : K) * c₁)) / (s))]⟩,
       ⟨1, 0, [c₁]⟩,
       ⟨2, 0, [c₂, (((-(6 : K) * (v₂ : K) * c₁ * c₂)) / (s))]⟩,
       ⟨2, 0, [(1 : K), (((-(6 : K) * (v₃ : K) * c₁)) / (s))]⟩,
       ⟨2, 0, [(((-c₁ * s - c₁)) / (c₂)), (((-(6 : K) * (v₂ : K) * c₁ * c₁ * s - (6 : K) * (v₂ : K) * c₁ * c₁ + (6 : K) * (v₃ : K) * c₁ * c₁ * s + (6 : K) * (v₃ : K) * c₁ * c₁ - (6 : K) * c₁ * c₁ * s - (6 : K) * c₁ * c₁)) / (c₂ * s))]⟩,
       ⟨2, 0, [(-s + (3 : K)), ((((6 : K) * (v₂ : K) * c₁ * s + (6 : K) * (v₂ : K) * c₁ - (24 : K) * (v₃ : K) * c₁ + (6 : K) * c₁ * s + (6 : K) * c₁)) / (s))]⟩,
       ⟨2, 1, [(((-(2 : K) * c₁ * s * s + (4 : K) * c₁ * s + (6 : K) * c₁)) / (c₂)), ((((12 : K) * (v₂ : K) * c₁ * c₁ * s * s + (24 : K) * (v₂ : K) * c₁ * c₁ * s + (12 : K) * (v₂ : K) * c₁ * c₁ - (48 : K) * (v₃ : K) * c₁ * c₁ * s - (48 : K) * (v₃ : K) * c₁ * c₁ + (12 : K) * c₁ * c₁ * s * s + (24 : K) * c₁ * c₁ * s + (12 : K) * c₁ * c₁)) / (c₂ * s))]⟩,
       ⟨1, 1, [(((-(6 : K) * c₁ * c₁)) / (c₂ * c₂))]⟩,
       ⟨2, 0, [(1 : K)]⟩,
       ⟨2, 2, [((((9 : K) * c₁ * c₁)) / (c₂ * c₂)), (((-(54 : K) * (v₃ : K) * c₁ * c₁ * c₁)) / (s * c₂ * c₂))]⟩,
       ⟨2, 3, [((((18 : K) * c₁ * c₁ * c₁ * s)) / (c₂ * c₂ * c₂)), (((-(108 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (108 : K) * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂))]⟩,
       ⟨1, 2, [((((9 : K) * c₁ * c₁)) / (c₂ * c₂))]⟩,
       ⟨2, 3, [(((-(18 : K) * c₁ * c₁ * c₁ * s)) / (c₂ * c₂ * c₂)), ((((108 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (108 : K) * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂))]⟩,
       ⟨2, 3, [(((-(18 : K) * c₁ * c₁ * c₁ * c₁ * s * s - (18 : K) * c₁ * c₁ * c₁ * c₁ * s)) / (c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨2, 3, [(((-(18 : K) * c₁ * c₁ * c₁ * c₁ * s * s - (18 : K) * c₁ * c₁ * c₁ * c₁ * s)) / (c₂ * c₂ * c₂ * c₂)), ((((108 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s + (108 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨2, 4, [((((36 : K) * c₁ * c₁ * c₁ * c₁ * s * s * s - (36 : K) * c₁ * c₁ * c₁ * c₁ * s * s - (72 : K) * c₁ * c₁ * c₁ * c₁ * s)) / (c₂ * c₂ * c₂ * c₂)), (((-(432 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (216 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s + (216 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (216 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s + (432 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s + (216 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (432 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (216 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s + (216 : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨2, 3, [(((-(18 : K) * c₁ * c₁ * c₁ * s - (18 : K) * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂)), ((((108 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s + (108 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁)) / (s * c₂ * c₂ * c₂))]⟩,
       ⟨2, 3, [(((-(18 : K) * c₁ * c₁ * c₁ * s * s + (18 : K) * c₁ * c₁ * c₁ * s + (36 : K) * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂)), ((((108 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s * s + (216 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s + (108 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (324 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s - (324 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ + (108 : K) * c₁ * c₁ * c₁ * c₁ * s * s + (216 : K) * c₁ * c₁ * c₁ * c₁ * s + (108 : K) * c₁ * c₁ * c₁ * c₁)) / (s * c₂ * c₂ * c₂))]⟩,
       ⟨2, 0, [(-(1 : K)), ((((6 : K) * (v₃ : K) * c₁)) / (s))]⟩,
       ⟨2, 1, [((2 : K) * s - (4 : K)), (((-(24 : K) * (v₂ : K) * c₁ * s + (12 : K) * (v₂ : K) * c₁ + (12 : K) * (v₃ : K) * c₁ * s + (12 : K) * (v₃ : K) * c₁ - (24 : K) * c₁ * s + (12 : K) * c₁)) / (s))]⟩,
       ⟨2, 0, [(((-c₂ * s + (2 : K) * c₂)) / (c₁ * s)), ((((6 : K) * (v₂ : K) * c₂ * s + (6 : K) * (v₂ : K) * c₂ - (18 : K) * (v₃ : K) * c₂ + (6 : K) * c₂ * s + (6 : K) * c₂)) / (s * s))]⟩,
       ⟨1, 0, [(-(1 : K))]⟩,
       ⟨1, -1, [(((1 : K)) / ((2 : K) * (s - (2 : K))))]⟩,
       ⟨2, 0, [(((-c₁ * s)) / ((s - (2 : K)) * c₂)), (((-(6 : K) * (v₂ : K) * c₁ * c₁ * s - (6 : K) * (v₂ : K) * c₁ * c₁ + (18 : K) * (v₃ : K) * c₁ * c₁ - (6 : K) * c₁ * c₁ * s - (6 : K) * c₁ * c₁)) / (c₂ * (s - (2 : K)) * (s - (2 : K))))]⟩,
       ⟨⟨1, 0, [(-(4 : K))]⟩, ⟨1, 0, [((((4 : K) * c₁)) / ((s - (2 : K))))]⟩, ⟨1, 0, [(((s + (1 : K))) / (c₂))]⟩, ⟨1, 0, [(((-c₁ * s - c₁)) / ((s - (2 : K)) * c₂))]⟩⟩,
       ⟨⟨2, 0, [(-(1 : K)), ((((6 : K) * (v₃ : K) * c₁)) / (s))]⟩, ⟨2, -1, [(((-c₂ * s)) / ((6 : K) * (s - (2 : K)))), (((-(v₂ : K) * c₁ * c₂ * s - (v₂ : K) * c₁ * c₂ + (v₃ : K) * c₁ * c₂ * s + (v₃ : K) * c₁ * c₂ - (2 : K) * c₁ * c₂ * s + c₁ * c₂)) / ((s - (2 : K)) * (s - (2 : K))))]⟩, ⟨2, 1, [(((-(6 : K) * c₁)) / (c₂ * c₂))]⟩, ⟨2, 0, [(((-c₁ * s)) / ((s - (2 : K)) * c₂)), (((-(6 : K) * (v₂ : K) * c₁ * c₁ * s - (6 : K) * (v₂ : K) * c₁ * c₁ + (18 : K) * (v₃ : K) * c₁ * c₁ - (6 : K) * c₁ * c₁ * s - (6 : K) * c₁ * c₁)) / (c₂ * (s - (2 : K)) * (s - (2 : K))))]⟩⟩,
       ⟨⟨2, 1, [((2 : K) * s - (4 : K)), (((-(24 : K) * (v₂ : K) * c₁ * s + (12 : K) * (v₂ : K) * c₁ + (12 : K) * (v₃ : K) * c₁ * s + (12 : K) * (v₃ : K) * c₁ - (24 : K) * c₁ * s + (12 : K) * c₁)) / (s))]⟩, ⟨2, 2, [((((9 : K) * c₁ * s - (18 : K) * c₁)) / (s)), (((-(108 : K) * (v₂ : K) * c₁ * c₁ * s + (54 : K) * (v₂ : K) * c₁ * c₁ + (54 : K) * (v₃ : K) * c₁ * c₁ * s + (54 : K) * (v₃ : K) * c₁ * c₁ - (108 : K) * c₁ * c₁ * s + (54 : K) * c₁ * c₁)) / (s * s))]⟩, ⟨2, 1, [(((-(2 : K) * s + (4 : K))) / (c₂)), ((((12 : K) * (v₂ : K) * c₁ * s + (12 : K) * (v₂ : K) * c₁ - (36 : K) * (v₃ : K) * c₁ + (24 : K) * c₁ * s - (12 : K) * c₁)) / (c₂ * s))]⟩, ⟨2, 2, [(((-(9 : K) * c₁ * s + (18 : K) * c₁)) / (c₂ * s)), ((((54 : K) * (v₂ : K) * c₁ * c₁ * s + (54 : K) * (v₂ : K) * c₁ * c₁ - (162 : K) * (v₃ : K) * c₁ * c₁ + (54 : K) * c₁ * c₁ * s + (54 : K) * c₁ * c₁)) / (c₂ * s * s))]⟩⟩⟩ := by
  dsimp (config := { zeta := true, beta := true, iota := true, proj := true }) only [B1StepStgCond]
  try generalize h__d1 : (((38 : K) * s * (v₂ : K)) - ((19 : K) * s * (v₃ : K)) + ((38 : K) * s) - ((18 : K) * (v₂ : K)) + ((6 : K) * (v₃ : K)) - (18 : K)) = d__1 at *
  try generalize h__d2 : (((36 : K) * s * (v₂ : K)) - ((36 : K) * s * (v₃ : K)) + ((36 : K) * s) - ((19 : K) * (v₃ : K))) = d__2 at *
  try generalize h__d3 : (((3 : K) * (v₂ : K)) - (v₃ : K) + (3 : K)) = d__3 at *
  try generalize h__d4 : (((76 : K) * s) + (81 : K)) = d__4 at *
  try generalize h__d5 : (s - (21 : K)) = d__5 at *
  try generalize h__d6 : (s + (1 : K)) = d__6 at *
  try generalize h__d7 : (s - (1 : K)) = d__7 at *
  try generalize h__d8 : (s - (2 : K)) = d__8 at *
  try generalize h__d9 : (s - (3 : K)) = d__9 at *
  refine ⟨⟨by omega, by omega, by omega, by omega, by omega, by omega,
      by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
      by omega, by omega, by omega, by omega⟩,
     ⟨by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero ((by norm_num : (-1 : K) ≠ 0)) hs_nz4) (hc2))⟩, by b1_jp,
      (by b1_om), by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (2 : K) ≠ 0)) hc1) hs) (mul_ne_zero (hc2) hc2))⟩, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-12 : K) ≠ 0)) hs_nz4) hc1) hc1) (hc2))⟩, by b1_jp,
      (by b1_om), by b1_jp⟩,
     ⟨⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-72 : K) ≠ 0)) hs_nz4) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-72 : K) ≠ 0)) hs_nz4) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-72 : K) ≠ 0)) hs_nz4) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-8 : K) ≠ 0)) hc1) hs_nz4) (hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-8 : K) ≠ 0)) hc1) hs_nz4) (hc2)), by b1_om, by b1_om, by b1_eq⟩,
      by b1_jp,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (9 : K) ≠ 0)) hc1) hc1) (mul_ne_zero (hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩⟩,
     ⟨by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev⟩,
     ⟨by b1_jp, ⟨by b1_om, by b1_om, by b1_om, by b1_zto, by b1_nz_goal mul_ne_zero ((by norm_num : (-1 : K) ≠ 0)) hs_nz8⟩, by b1_jp, by b1_jp,
      by b1_jp, (by b1_om), by b1_jp,
      by b1_jp, by b1_jp, (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_zto, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (36 : K) ≠ 0)) hs_nz6) hs) hs_nz4) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2) hc2))⟩, by b1_jp,
      (by b1_om), by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_zto, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-18 : K) ≠ 0)) hs_nz6) hs_nz4) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2))⟩, by b1_jp⟩,
     ⟨⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (18 : K) ≠ 0)) hs) hs_nz4) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (18 : K) ≠ 0)) hs) hs_nz4) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (18 : K) ≠ 0)) hs) hs_nz4) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (by norm_num : (-1 : K) ≠ 0), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal mul_ne_zero ((by norm_num : (2 : K) ≠ 0)) hs_nz6, by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-1 : K) ≠ 0)) hs_nz6) hc2) (mul_ne_zero (hc1) hs)), by b1_om, by b1_om, by b1_eq⟩,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp⟩⟩

set_option linter.unusedVariables false in
set_option maxHeartbeats 2400000 in
private theorem c1a_Bm_eq1_R1_cond {K : Type u} [Field K] [CharZero K]
    (v₁ v₂ v₃ : ℤ) {c₁ c₂ s : K}
    (hc1 : c₁ ≠ 0) (hc2 : c₂ ≠ 0) (hs : s ≠ 0)
    (hv1 : v₁ = -v₂ + v₃ - 2)
    (hv2 : v₂ ≤ -2)
    (hv3 : v₃ ≠ 0)
    (hha : 3 * v₂ - v₃ + 3 ≠ 0)
    (hv_nz1 : (v₃ : K) ≠ 0)
    (hv_nz2 : (((3 : K) * (v₂ : K)) - (v₃ : K) + (3 : K)) ≠ 0)
    (hs_nz1 : (((36 : K) * s * (v₂ : K)) - ((36 : K) * s * (v₃ : K)) + ((36 : K) * s) - ((19 : K) * (v₃ : K))) ≠ 0)
    (hs_nz2 : (((38 : K) * s * (v₂ : K)) - ((19 : K) * s * (v₃ : K)) + ((38 : K) * s) - ((18 : K) * (v₂ : K)) + ((6 : K) * (v₃ : K)) - (18 : K)) ≠ 0)
    (hs_nz3 : (((76 : K) * s) + (81 : K)) ≠ 0)
    (hs_nz4 : (s + (1 : K)) ≠ 0)
    (hs_nz5 : (s - (1 : K)) ≠ 0)
    (hs_nz6 : (s - (2 : K)) ≠ 0)
    (hs_nz7 : (s - (21 : K)) ≠ 0)
    (hs_nz8 : (s - (3 : K)) ≠ 0) :
    B1StepStgCond ⟨.XE (.TL), .XR, .XE (.TL), .XL, .XL, .XE (.TR), .XL, .XL, .XE (.TL), .XL, .XL, .XR, .XE (.TR), .XR, .XL, .XR⟩ (-v₂ + v₃ - 2) (v₂) (v₃) (c₁) c₂
      ⟨(-v₃), 0, (-v₂), (-v₂ + v₃ - 1)⟩ ⟨(-v₃), 0, (-v₂), (-v₂ + v₃ - 1)⟩ ⟨(-v₁ - 1), (-v₁ + v₃ - 1), (-v₁ - v₂ + v₃ - 1), (-v₁ - v₂ + 2 * v₃ - 2)⟩
      ⟨⟨4, 0, [(-(3 : K))]⟩, ⟨4, 1, [(((-(3 : K) * c₁)) / ((2 : K)))]⟩, ⟨4, 0, [(((2 : K)) / (c₂))]⟩, ⟨4, 1, [((c₁) / (c₂))]⟩⟩
      ⟨⟨4, 0, [(-(4 : K))]⟩, ⟨4, 1, [(((-(4 : K) * c₁)) / ((3 : K)))]⟩, ⟨4, 0, [(((3 : K)) / (c₂))]⟩, ⟨4, 1, [((c₁) / (c₂))]⟩⟩
      ⟨⟨2, 1, [((2 : K) * s - (4 : K)), (((-(24 : K) * (v₂ : K) * c₁ * s + (12 : K) * (v₂ : K) * c₁ + (12 : K) * (v₃ : K) * c₁ * s + (12 : K) * (v₃ : K) * c₁ - (24 : K) * c₁ * s + (12 : K) * c₁)) / (s))]⟩, ⟨2, 2, [((((9 : K) * c₁ * s - (18 : K) * c₁)) / (s)), (((-(108 : K) * (v₂ : K) * c₁ * c₁ * s + (54 : K) * (v₂ : K) * c₁ * c₁ + (54 : K) * (v₃ : K) * c₁ * c₁ * s + (54 : K) * (v₃ : K) * c₁ * c₁ - (108 : K) * c₁ * c₁ * s + (54 : K) * c₁ * c₁)) / (s * s))]⟩, ⟨2, 1, [(((-(2 : K) * s + (4 : K))) / (c₂)), ((((12 : K) * (v₂ : K) * c₁ * s + (12 : K) * (v₂ : K) * c₁ - (36 : K) * (v₃ : K) * c₁ + (24 : K) * c₁ * s - (12 : K) * c₁)) / (c₂ * s))]⟩, ⟨2, 2, [(((-(9 : K) * c₁ * s + (18 : K) * c₁)) / (c₂ * s)), ((((54 : K) * (v₂ : K) * c₁ * c₁ * s + (54 : K) * (v₂ : K) * c₁ * c₁ - (162 : K) * (v₃ : K) * c₁ * c₁ + (54 : K) * c₁ * c₁ * s + (54 : K) * c₁ * c₁)) / (c₂ * s * s))]⟩⟩
      ⟨(v₁ + v₂ - 2 * v₃ + 2), (2 * v₁ - 2 * v₃ + 2), 1, (v₁ - v₂)⟩ ⟨(-v₁ - v₂ - 2), (v₁ - v₃ + 1), (-v₁ - 2 * v₂ + v₃ - 2), (v₁ - v₂)⟩ ⟨(-2 * v₁ + v₃ - 2), (-2 * v₁ + 2 * v₃ - 2), (-2 * v₁ - v₂ + 2 * v₃ - 2), (-2 * v₁ - v₂ + 3 * v₃ - 3)⟩
      ⟨⟨2, 1, [(((-(3 : K) * c₁)) / (c₂))]⟩,
       ⟨2, 1, [(((-(4 : K) * c₁)) / (c₂))]⟩,
       ⟨2, 3, [(((-(18 : K) * c₁ * s * s + (72 : K) * c₁ * s - (72 : K) * c₁)) / (c₂ * s)), ((((324 : K) * (v₂ : K) * c₁ * c₁ * s * s - (648 : K) * (v₂ : K) * c₁ * c₁ * s - (108 : K) * (v₃ : K) * c₁ * c₁ * s * s - (216 : K) * (v₃ : K) * c₁ * c₁ * s + (864 : K) * (v₃ : K) * c₁ * c₁ + (324 : K) * c₁ * c₁ * s * s - (648 : K) * c₁ * c₁ * s)) / (c₂ * s * s))]⟩,
       ⟨2, 0, [(12 : K)]⟩,
       ⟨2, 1, [((((4 : K) * s - (8 : K))) / (c₂)), (((-(48 : K) * (v₂ : K) * c₁ * s + (24 : K) * (v₂ : K) * c₁ + (24 : K) * (v₃ : K) * c₁ * s + (24 : K) * (v₃ : K) * c₁ - (129 : K) * c₁ * s + (186 : K) * c₁)) / (c₂ * s))]⟩,
       ⟨2, 2, [((((81 : K) * c₁ * s - (162 : K) * c₁)) / (s * c₂ * c₂)), (((-(486 : K) * (v₂ : K) * c₁ * c₁ * s - (486 : K) * (v₂ : K) * c₁ * c₁ + (1458 : K) * (v₃ : K) * c₁ * c₁ - (486 : K) * c₁ * c₁ * s - (486 : K) * c₁ * c₁)) / (c₂ * c₂ * s * s))]⟩,
       ⟨2, 2, [(((-(2 : K) * c₁ * s + (4 : K) * c₁)) / (c₂ * c₂)), ((((24 : K) * (v₂ : K) * c₁ * c₁ * s + (24 : K) * (v₂ : K) * c₁ * c₁ - (72 : K) * (v₃ : K) * c₁ * c₁ + (129 : K) * c₁ * c₁ * s - (186 : K) * c₁ * c₁)) / ((2 : K) * s * c₂ * c₂))]⟩,
       ⟨2, 3, [(((-(9 : K) * c₁ * c₁ * s + (18 : K) * c₁ * c₁)) / (s * c₂ * c₂)), ((((54 : K) * (v₂ : K) * c₁ * c₁ * c₁ * s + (54 : K) * (v₂ : K) * c₁ * c₁ * c₁ - (162 : K) * (v₃ : K) * c₁ * c₁ * c₁ + (54 : K) * c₁ * c₁ * c₁ * s + (54 : K) * c₁ * c₁ * c₁)) / (c₂ * c₂ * s * s))]⟩,
       ⟨2, 2, [((((24 : K) * c₁ * s - (48 : K) * c₁)) / (c₂)), (((-(288 : K) * (v₂ : K) * c₁ * c₁ * s + (144 : K) * (v₂ : K) * c₁ * c₁ + (144 : K) * (v₃ : K) * c₁ * c₁ * s + (144 : K) * (v₃ : K) * c₁ * c₁ - (288 : K) * c₁ * c₁ * s + (144 : K) * c₁ * c₁)) / (c₂ * s))]⟩,
       ⟨2, 5, [(((-(18 : K) * c₁ * c₁ * c₁ * s * s + (72 : K) * c₁ * c₁ * c₁ * s - (72 : K) * c₁ * c₁ * c₁)) / (s * c₂ * c₂ * c₂)), ((((324 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s * s - (648 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s - (108 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s * s - (216 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s + (864 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ + (324 : K) * c₁ * c₁ * c₁ * c₁ * s * s - (648 : K) * c₁ * c₁ * c₁ * c₁ * s)) / (s * s * c₂ * c₂ * c₂))]⟩,
       ⟨2, 4, [(((-(54 : K) * c₁ * c₁ * c₁ * s + (108 : K) * c₁ * c₁ * c₁)) / (s * c₂ * c₂)), ((((324 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s + (324 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (972 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ + (324 : K) * c₁ * c₁ * c₁ * c₁ * s + (324 : K) * c₁ * c₁ * c₁ * c₁)) / (c₂ * c₂ * s * s))]⟩,
       ⟨2, 3, [((((108 : K) * c₁ * c₁ * s - (216 : K) * c₁ * c₁)) / (c₂ * s)), (((-(1296 : K) * (v₂ : K) * c₁ * c₁ * c₁ * s + (648 : K) * (v₂ : K) * c₁ * c₁ * c₁ + (648 : K) * (v₃ : K) * c₁ * c₁ * c₁ * s + (648 : K) * (v₃ : K) * c₁ * c₁ * c₁ - (1296 : K) * c₁ * c₁ * c₁ * s + (648 : K) * c₁ * c₁ * c₁)) / (c₂ * s * s))]⟩,
       ⟨2, 3, [((((8 : K) * c₁ * c₁ * s - (16 : K) * c₁ * c₁)) / ((3 : K) * c₂)), (((-(32 : K) * (v₂ : K) * c₁ * c₁ * c₁ * s + (16 : K) * (v₂ : K) * c₁ * c₁ * c₁ + (16 : K) * (v₃ : K) * c₁ * c₁ * c₁ * s + (16 : K) * (v₃ : K) * c₁ * c₁ * c₁ + (22 : K) * c₁ * c₁ * c₁ * s - (92 : K) * c₁ * c₁ * c₁)) / (c₂ * s))]⟩,
       ⟨2, 5, [(((-(216 : K) * c₁ * c₁ * c₁ * s * s + (864 : K) * c₁ * c₁ * c₁ * s - (864 : K) * c₁ * c₁ * c₁)) / (s * c₂ * c₂ * c₂)), ((((3888 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s * s - (7776 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s - (1296 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s * s - (2592 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s + (10368 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ + (3888 : K) * c₁ * c₁ * c₁ * c₁ * s * s - (7776 : K) * c₁ * c₁ * c₁ * c₁ * s)) / (s * s * c₂ * c₂ * c₂))]⟩,
       ⟨2, 1, [((6 : K) * c₁)]⟩,
       ⟨2, 2, [((((2 : K) * c₁ * s - (4 : K) * c₁)) / (c₂)), (((-(24 : K) * (v₂ : K) * c₁ * c₁ * s + (12 : K) * (v₂ : K) * c₁ * c₁ + (12 : K) * (v₃ : K) * c₁ * c₁ * s + (12 : K) * (v₃ : K) * c₁ * c₁ - (24 : K) * c₁ * c₁ * s + (12 : K) * c₁ * c₁)) / (c₂ * s))]⟩,
       ⟨2, -2, [(((c₂ * c₂ * s)) / ((81 : K) * (s - (2 : K)) * c₁)), ((((8 : K) * (v₂ : K) * c₂ * c₂ * s + (8 : K) * (v₂ : K) * c₂ * c₂ - (24 : K) * (v₃ : K) * c₂ * c₂ + (35 : K) * c₂ * c₂ * s - (46 : K) * c₂ * c₂)) / ((108 : K) * (s - (2 : K)) * (s - (2 : K))))]⟩,
       ⟨2, 1, [((((9 : K) * c₁)) / ((2 : K) * s))]⟩,
       ⟨2, 0, [(1 : K), (((-(81 : K) * c₁)) / ((4 : K) * s))]⟩,
       ⟨2, 0, [(1 : K), ((((81 : K) * c₁)) / ((4 : K) * s))]⟩,
       ⟨2, 0, [(1 : K), (((-(105 : K) * c₁)) / ((4 : K) * s))]⟩,
       ⟨2, 0, [c₁, ((((81 : K) * (v₂ : K) * c₁ * c₁ - (81 : K) * (v₃ : K) * c₁ * c₁ + (162 : K) * c₁ * c₁)) / ((4 : K) * s))]⟩,
       ⟨2, 0, [c₂, (((-(81 : K) * (v₂ : K) * c₁ * c₂)) / ((4 : K) * s))]⟩,
       ⟨1, 0, [(1 : K)]⟩,
       ⟨1, 0, [c₁]⟩,
       ⟨1, 0, [c₂]⟩,
       ⟨2, 0, [(1 : K), ((((81 : K) * (v₃ : K) * c₁)) / ((4 : K) * s))]⟩,
       ⟨1, 0, [c₁]⟩,
       ⟨2, 0, [c₂, (((-(105 : K) * (v₂ : K) * c₁ * c₂)) / ((4 : K) * s))]⟩,
       ⟨2, 0, [(1 : K), (((-(105 : K) * (v₃ : K) * c₁)) / ((4 : K) * s))]⟩,
       ⟨2, 1, [((((4 : K) * c₁ * s - (8 : K) * c₁)) / (c₂)), ((((33 : K) * (v₂ : K) * c₁ * c₁ * s - (138 : K) * (v₂ : K) * c₁ * c₁ - (57 : K) * (v₃ : K) * c₁ * c₁ * s + (186 : K) * (v₃ : K) * c₁ * c₁ + (33 : K) * c₁ * c₁ * s - (138 : K) * c₁ * c₁)) / (c₂ * s))]⟩,
       ⟨2, 1, [((4 : K) * s - (8 : K)), (((-(129 : K) * (v₂ : K) * c₁ * s + (186 : K) * (v₂ : K) * c₁ + (24 : K) * (v₃ : K) * c₁ * s + (24 : K) * (v₃ : K) * c₁ - (129 : K) * c₁ * s + (186 : K) * c₁)) / (s))]⟩,
       ⟨2, 3, [(((-(8 : K) * c₁ * s * s + (32 : K) * c₁ * s - (32 : K) * c₁)) / (c₂)), ((((354 : K) * (v₂ : K) * c₁ * c₁ * s * s - (1128 : K) * (v₂ : K) * c₁ * c₁ * s + (840 : K) * (v₂ : K) * c₁ * c₁ - (96 : K) * (v₃ : K) * c₁ * c₁ * s * s + (96 : K) * (v₃ : K) * c₁ * c₁ * s + (192 : K) * (v₃ : K) * c₁ * c₁ + (354 : K) * c₁ * c₁ * s * s - (1128 : K) * c₁ * c₁ * s + (840 : K) * c₁ * c₁)) / (c₂ * s))]⟩,
       ⟨1, 2, [((((81 : K) * c₁ * c₁ * s - (162 : K) * c₁ * c₁)) / (s * c₂ * c₂))]⟩,
       ⟨2, 0, [(1 : K)]⟩,
       ⟨2, 3, [(((-(9 : K) * c₁ * c₁ * s + (18 : K) * c₁ * c₁)) / (s * c₂ * c₂)), ((((216 : K) * (v₂ : K) * c₁ * c₁ * c₁ * s + (216 : K) * (v₂ : K) * c₁ * c₁ * c₁ + (945 : K) * (v₃ : K) * c₁ * c₁ * c₁ * s - (2538 : K) * (v₃ : K) * c₁ * c₁ * c₁ + (216 : K) * c₁ * c₁ * c₁ * s + (216 : K) * c₁ * c₁ * c₁)) / ((4 : K) * c₂ * c₂ * s * s))]⟩,
       ⟨2, 5, [((((18 : K) * c₁ * c₁ * c₁ * s * s - (72 : K) * c₁ * c₁ * c₁ * s + (72 : K) * c₁ * c₁ * c₁)) / (s * c₂ * c₂ * c₂)), (((-(1377 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s * s + (4212 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s - (2916 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (1296 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s - (2592 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ - (1377 : K) * c₁ * c₁ * c₁ * c₁ * s * s + (4212 : K) * c₁ * c₁ * c₁ * c₁ * s - (2916 : K) * c₁ * c₁ * c₁ * c₁)) / ((2 : K) * s * s * c₂ * c₂ * c₂))]⟩,
       ⟨1, 3, [(((-(9 : K) * c₁ * c₁ * s + (18 : K) * c₁ * c₁)) / (s * c₂ * c₂))]⟩,
       ⟨2, 5, [(((-(18 : K) * c₁ * c₁ * c₁ * s * s + (72 : K) * c₁ * c₁ * c₁ * s - (72 : K) * c₁ * c₁ * c₁)) / (s * c₂ * c₂ * c₂)), ((((1377 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s * s - (4212 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s + (2916 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (1296 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s + (2592 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ + (1377 : K) * c₁ * c₁ * c₁ * c₁ * s * s - (4212 : K) * c₁ * c₁ * c₁ * c₁ * s + (2916 : K) * c₁ * c₁ * c₁ * c₁)) / ((2 : K) * s * s * c₂ * c₂ * c₂))]⟩,
       ⟨2, 6, [((((72 : K) * c₁ * c₁ * c₁ * c₁ * s * s * s - (432 : K) * c₁ * c₁ * c₁ * c₁ * s * s + (864 : K) * c₁ * c₁ * c₁ * c₁ * s - (576 : K) * c₁ * c₁ * c₁ * c₁)) / (s * c₂ * c₂ * c₂ * c₂)), (((-(2160 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s + (9072 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (10368 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s + (1728 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (432 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s + (1296 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (10368 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s + (12096 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (2160 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s + (9072 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (10368 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s + (1728 : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / (s * s * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨2, 6, [((((72 : K) * c₁ * c₁ * c₁ * c₁ * s * s * s - (432 : K) * c₁ * c₁ * c₁ * c₁ * s * s + (864 : K) * c₁ * c₁ * c₁ * c₁ * s - (576 : K) * c₁ * c₁ * c₁ * c₁)) / (s * c₂ * c₂ * c₂ * c₂)), (((-(2160 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s + (9072 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (10368 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s + (1728 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (1026 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s + (10044 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (27864 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s + (23760 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (2160 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s + (9072 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (10368 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s + (1728 : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / (s * s * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 8, [((((144 : K) * c₁ * c₁ * c₁ * c₁ * s * s * s * s - (1152 : K) * c₁ * c₁ * c₁ * c₁ * s * s * s + (3456 : K) * c₁ * c₁ * c₁ * c₁ * s * s - (4608 : K) * c₁ * c₁ * c₁ * c₁ * s + (2304 : K) * c₁ * c₁ * c₁ * c₁)) / (s * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 5, [(((-(18 : K) * c₁ * c₁ * c₁ * s * s + (72 : K) * c₁ * c₁ * c₁ * s - (72 : K) * c₁ * c₁ * c₁)) / (s * c₂ * c₂ * c₂))]⟩,
       ⟨2, 6, [((((72 : K) * c₁ * c₁ * c₁ * s * s * s - (432 : K) * c₁ * c₁ * c₁ * s * s + (864 : K) * c₁ * c₁ * c₁ * s - (576 : K) * c₁ * c₁ * c₁)) / (s * c₂ * c₂ * c₂)), (((-(3618 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s * s * s + (17820 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s * s - (27864 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s + (13392 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (432 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s * s * s + (1296 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s * s - (10368 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s + (12096 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ - (3618 : K) * c₁ * c₁ * c₁ * c₁ * s * s * s + (17820 : K) * c₁ * c₁ * c₁ * c₁ * s * s - (27864 : K) * c₁ * c₁ * c₁ * c₁ * s + (13392 : K) * c₁ * c₁ * c₁ * c₁)) / (s * s * c₂ * c₂ * c₂))]⟩,
       ⟨2, 0, [(-(1 : K)), ((((81 : K) * (v₃ : K) * c₁)) / ((4 : K) * s))]⟩,
       ⟨1, 2, [(-(2 : K) * s + (4 : K))]⟩,
       ⟨2, 0, [(((-c₂)) / (c₁)), ((((81 : K) * (v₂ : K) * c₂ + (81 : K) * c₂)) / ((4 : K) * s))]⟩,
       ⟨1, 0, [(-(1 : K))]⟩,
       ⟨1, -2, [(((-(1 : K))) / ((2 : K) * (s - (2 : K))))]⟩,
       ⟨2, 0, [(((-c₁)) / (c₂)), (((-(81 : K) * (v₂ : K) * c₁ * c₁ - (81 : K) * c₁ * c₁)) / ((4 : K) * c₂ * s))]⟩,
       ⟨⟨1, 0, [(-(12 : K))]⟩, ⟨1, -1, [(((-(3 : K) * c₁)) / ((s - (2 : K))))]⟩, ⟨1, 1, [(((-(4 : K) * s + (8 : K))) / (c₂))]⟩, ⟨1, 0, [(((-c₁)) / (c₂))]⟩⟩,
       ⟨⟨2, 0, [(-(1 : K)), ((((81 : K) * (v₃ : K) * c₁)) / ((4 : K) * s))]⟩, ⟨2, -2, [(((c₂ * s)) / ((81 : K) * (s - (2 : K)))), ((((35 : K) * (v₂ : K) * c₁ * c₂ * s - (46 : K) * (v₂ : K) * c₁ * c₂ - (27 : K) * (v₃ : K) * c₁ * c₂ * s + (30 : K) * (v₃ : K) * c₁ * c₂ + (62 : K) * c₁ * c₂ * s - (100 : K) * c₁ * c₂)) / ((108 : K) * (s - (2 : K)) * (s - (2 : K))))]⟩, ⟨2, 2, [((((81 : K) * c₁ * s - (162 : K) * c₁)) / (s * c₂ * c₂)), (((-(486 : K) * (v₂ : K) * c₁ * c₁ * s - (486 : K) * (v₂ : K) * c₁ * c₁ + (1458 : K) * (v₃ : K) * c₁ * c₁ - (486 : K) * c₁ * c₁ * s - (486 : K) * c₁ * c₁)) / (c₂ * c₂ * s * s))]⟩, ⟨2, 0, [(((-c₁)) / (c₂)), (((-(81 : K) * (v₂ : K) * c₁ * c₁ - (81 : K) * c₁ * c₁)) / ((4 : K) * c₂ * s))]⟩⟩,
       ⟨⟨1, 2, [(-(2 : K) * s + (4 : K))]⟩, ⟨1, 3, [(((-(9 : K) * c₁ * s + (18 : K) * c₁)) / (s))]⟩, ⟨1, 2, [((((2 : K) * s - (4 : K))) / (c₂))]⟩, ⟨1, 3, [((((9 : K) * c₁ * s - (18 : K) * c₁)) / (c₂ * s))]⟩⟩⟩ := by
  dsimp (config := { zeta := true, beta := true, iota := true, proj := true }) only [B1StepStgCond]
  try generalize h__d1 : (((38 : K) * s * (v₂ : K)) - ((19 : K) * s * (v₃ : K)) + ((38 : K) * s) - ((18 : K) * (v₂ : K)) + ((6 : K) * (v₃ : K)) - (18 : K)) = d__1 at *
  try generalize h__d2 : (((36 : K) * s * (v₂ : K)) - ((36 : K) * s * (v₃ : K)) + ((36 : K) * s) - ((19 : K) * (v₃ : K))) = d__2 at *
  try generalize h__d3 : (((3 : K) * (v₂ : K)) - (v₃ : K) + (3 : K)) = d__3 at *
  try generalize h__d4 : (((76 : K) * s) + (81 : K)) = d__4 at *
  try generalize h__d5 : (s - (21 : K)) = d__5 at *
  try generalize h__d6 : (s + (1 : K)) = d__6 at *
  try generalize h__d7 : (s - (1 : K)) = d__7 at *
  try generalize h__d8 : (s - (2 : K)) = d__8 at *
  try generalize h__d9 : (s - (3 : K)) = d__9 at *
  refine ⟨⟨by omega, by omega, by omega, by omega, by omega, by omega,
      by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
      by omega, by omega, by omega, by omega⟩,
     ⟨by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero ((by norm_num : (4 : K) ≠ 0)) hs_nz6) (hc2))⟩, by b1_jp,
      (by b1_om), by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-2 : K) ≠ 0)) hs_nz6) hc1) (mul_ne_zero (hc2) hc2))⟩, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (8 : K) ≠ 0)) hs_nz6) hc1) hc1) (mul_ne_zero ((by norm_num : (3 : K) ≠ 0)) hc2))⟩, by b1_jp,
      (by b1_om), by b1_jp⟩,
     ⟨⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-216 : K) ≠ 0)) hs_nz6) hs_nz6) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (hs) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-216 : K) ≠ 0)) hs_nz6) hs_nz6) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (hs) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-216 : K) ≠ 0)) hs_nz6) hs_nz6) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (hs) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (24 : K) ≠ 0)) hs_nz6) hc1) (hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (24 : K) ≠ 0)) hs_nz6) hc1) (hc2)), by b1_om, by b1_om, by b1_eq⟩,
      by b1_jp,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-9 : K) ≠ 0)) hs_nz6) hc1) hc1) (mul_ne_zero (mul_ne_zero (hs) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩⟩,
     ⟨by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev⟩,
     ⟨by b1_jp, (by b1_om), by b1_jp, by b1_jp,
      by b1_jp, ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (by norm_num : (1 : K) ≠ 0)⟩, by b1_jp,
      by b1_jp, by b1_jp, (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (72 : K) ≠ 0)) hs_nz6) hs_nz6) hs_nz6) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hs) hc2) hc2) hc2) hc2))⟩, by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp⟩,
     ⟨⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-72 : K) ≠ 0)) hs_nz6) hs_nz6) hs_nz6) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hs) hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-72 : K) ≠ 0)) hs_nz6) hs_nz6) hs_nz6) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hs) hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-72 : K) ≠ 0)) hs_nz6) hs_nz6) hs_nz6) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hs) hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (by norm_num : (-1 : K) ≠ 0), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal mul_ne_zero ((by norm_num : (-2 : K) ≠ 0)) hs_nz6, by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero ((by norm_num : (-1 : K) ≠ 0)) hc2) (hc1)), by b1_om, by b1_om, by b1_eq⟩,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp⟩⟩

set_option linter.unusedVariables false in
set_option maxHeartbeats 6000000 in
private theorem c1a_Bm_eq1_R2_cond {K : Type u} [Field K] [CharZero K]
    (v₁ v₂ v₃ : ℤ) {c₁ c₂ s : K}
    (hc1 : c₁ ≠ 0) (hc2 : c₂ ≠ 0) (hs : s ≠ 0)
    (hv1 : v₁ = -v₂ + v₃ - 2)
    (hv2 : v₂ ≤ -2)
    (hv3 : v₃ ≠ 0)
    (hha : 3 * v₂ - v₃ + 3 ≠ 0)
    (hv_nz1 : (v₃ : K) ≠ 0)
    (hv_nz2 : (((3 : K) * (v₂ : K)) - (v₃ : K) + (3 : K)) ≠ 0)
    (hs_nz1 : (((36 : K) * s * (v₂ : K)) - ((36 : K) * s * (v₃ : K)) + ((36 : K) * s) - ((19 : K) * (v₃ : K))) ≠ 0)
    (hs_nz2 : (((38 : K) * s * (v₂ : K)) - ((19 : K) * s * (v₃ : K)) + ((38 : K) * s) - ((18 : K) * (v₂ : K)) + ((6 : K) * (v₃ : K)) - (18 : K)) ≠ 0)
    (hs_nz3 : (((76 : K) * s) + (81 : K)) ≠ 0)
    (hs_nz4 : (s + (1 : K)) ≠ 0)
    (hs_nz5 : (s - (1 : K)) ≠ 0)
    (hs_nz6 : (s - (2 : K)) ≠ 0)
    (hs_nz7 : (s - (21 : K)) ≠ 0)
    (hs_nz8 : (s - (3 : K)) ≠ 0) :
    B1StepStgCond ⟨.XE (.TL), .XR, .XE (.TL), .XL, .XL, .XE (.TR), .XL, .XE (.TE 0), .XL, .XE (.TL), .XL, .XR, .XR, .XE (.TE 1), .XL, .XE (.TE 1)⟩ (-v₂ + v₃ - 2) (v₂) (v₃) (c₁) c₂
      ⟨(-v₃), 0, (-v₂), (-v₂ + v₃ - 1)⟩ ⟨(-v₁ - v₂ - 2), (v₁ - v₃ + 1), (-v₁ - 2 * v₂ + v₃ - 2), (v₁ - v₂)⟩ ⟨(-v₃), (v₁ + v₂ - v₃ + 2), (-2 * v₂ - 1), (v₁ - v₂)⟩
      ⟨⟨4, 0, [(-(2 : K))]⟩, ⟨4, 1, [(-(2 : K) * c₁)]⟩, ⟨4, 0, [(((1 : K)) / (c₂))]⟩, ⟨4, 1, [((c₁) / (c₂))]⟩⟩
      ⟨⟨2, 0, [(-(1 : K)), ((((81 : K) * (v₃ : K) * c₁)) / ((4 : K) * s))]⟩, ⟨2, -2, [(((c₂ * s)) / ((81 : K) * (s - (2 : K)))), ((((35 : K) * (v₂ : K) * c₁ * c₂ * s - (46 : K) * (v₂ : K) * c₁ * c₂ - (27 : K) * (v₃ : K) * c₁ * c₂ * s + (30 : K) * (v₃ : K) * c₁ * c₂ + (62 : K) * c₁ * c₂ * s - (100 : K) * c₁ * c₂)) / ((108 : K) * (s - (2 : K)) * (s - (2 : K))))]⟩, ⟨2, 2, [((((81 : K) * c₁ * s - (162 : K) * c₁)) / (s * c₂ * c₂)), (((-(486 : K) * (v₂ : K) * c₁ * c₁ * s - (486 : K) * (v₂ : K) * c₁ * c₁ + (1458 : K) * (v₃ : K) * c₁ * c₁ - (486 : K) * c₁ * c₁ * s - (486 : K) * c₁ * c₁)) / (c₂ * c₂ * s * s))]⟩, ⟨2, 0, [(((-c₁)) / (c₂)), (((-(81 : K) * (v₂ : K) * c₁ * c₁ - (81 : K) * c₁ * c₁)) / ((4 : K) * c₂ * s))]⟩⟩
      ⟨⟨2, 0, [(-(1 : K)), ((((6 : K) * (v₃ : K) * c₁)) / (s))]⟩, ⟨2, -1, [(((-c₂ * s)) / ((6 : K) * (s - (2 : K)))), (((-(v₂ : K) * c₁ * c₂ * s - (v₂ : K) * c₁ * c₂ + (v₃ : K) * c₁ * c₂ * s + (v₃ : K) * c₁ * c₂ - (2 : K) * c₁ * c₂ * s + c₁ * c₂)) / ((s - (2 : K)) * (s - (2 : K))))]⟩, ⟨2, 1, [(((-(6 : K) * c₁)) / (c₂ * c₂))]⟩, ⟨2, 0, [(((-c₁ * s)) / ((s - (2 : K)) * c₂)), (((-(6 : K) * (v₂ : K) * c₁ * c₁ * s - (6 : K) * (v₂ : K) * c₁ * c₁ + (18 : K) * (v₃ : K) * c₁ * c₁ - (6 : K) * c₁ * c₁ * s - (6 : K) * c₁ * c₁)) / (c₂ * (s - (2 : K)) * (s - (2 : K))))]⟩⟩
      ⟨(-v₁ - v₂ - 2), (-v₂ - 1), (-v₂), (v₁ - v₂)⟩ ⟨(-v₃), (v₁ + v₂ - v₃ + 2), (-3 * v₂ - 2), (v₁ - 2 * v₂ - 1)⟩ ⟨(-v₁ - 1), (v₁ + v₂ - v₃ + 2), (-v₁ - v₂ + v₃ - 1), (v₁ + 1)⟩
      ⟨⟨2, 1, [(((-(2 : K) * c₁)) / (c₂))]⟩,
       ⟨2, 0, [((c₁) / (c₂)), ((((81 : K) * (v₂ : K) * c₁ * c₁ - (81 : K) * (v₃ : K) * c₁ * c₁ + (81 : K) * c₁ * c₁)) / ((4 : K) * c₂ * s))]⟩,
       ⟨2, 0, [(((c₁ * s)) / ((s - (2 : K)) * c₂)), ((((6 : K) * (v₂ : K) * c₁ * c₁ * s + (6 : K) * (v₂ : K) * c₁ * c₁ - (6 : K) * (v₃ : K) * c₁ * c₁ * s - (6 : K) * (v₃ : K) * c₁ * c₁ + (6 : K) * c₁ * c₁ * s + (6 : K) * c₁ * c₁)) / (c₂ * (s - (2 : K)) * (s - (2 : K))))]⟩,
       ⟨2, 0, [(2 : K), (((-(81 : K) * (v₃ : K) * c₁)) / ((2 : K) * s))]⟩,
       ⟨2, 0, [(((-(1 : K))) / (c₂)), ((((6 : K) * (v₃ : K) * c₁ + (27 : K) * c₁ * s)) / (c₂ * s))]⟩,
       ⟨2, 2, [((((162 : K) * c₁ * c₁)) / (c₂ * c₂ * c₂))]⟩,
       ⟨2, 2, [(((-(6 : K) * c₁ * c₁)) / (c₂ * c₂ * c₂)), ((((162 : K) * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂))]⟩,
       ⟨2, 0, [(((c₁ * c₁ * s)) / ((s - (2 : K)) * c₂ * c₂)), ((((105 : K) * (v₂ : K) * c₁ * c₁ * c₁ * s - (138 : K) * (v₂ : K) * c₁ * c₁ * c₁ - (72 : K) * (v₃ : K) * c₁ * c₁ * c₁ + (105 : K) * c₁ * c₁ * c₁ * s - (138 : K) * c₁ * c₁ * c₁)) / ((4 : K) * (s - (2 : K)) * (s - (2 : K)) * c₂ * c₂))]⟩,
       ⟨2, 1, [(((-(2 : K) * c₁)) / (c₂)), ((((105 : K) * (v₃ : K) * c₁ * c₁)) / ((2 : K) * c₂ * s))]⟩,
       ⟨2, 1, [(((-c₁ * c₁ * c₁ * s)) / ((s - (2 : K)) * c₂ * c₂ * c₂)), (((-(105 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s + (138 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (24 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s + (24 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ - (105 : K) * c₁ * c₁ * c₁ * c₁ * s + (138 : K) * c₁ * c₁ * c₁ * c₁)) / ((4 : K) * (s - (2 : K)) * (s - (2 : K)) * c₂ * c₂ * c₂))]⟩,
       ⟨2, 1, [((((2 : K) * c₁ * c₁ * c₁ * s)) / ((s - (2 : K)) * c₂ * c₂)), ((((105 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s - (138 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (81 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s + (90 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ + (105 : K) * c₁ * c₁ * c₁ * c₁ * s - (138 : K) * c₁ * c₁ * c₁ * c₁)) / ((2 : K) * (s - (2 : K)) * (s - (2 : K)) * c₂ * c₂))]⟩,
       ⟨2, -1, [(((c₁ * s)) / ((3 : K) * (s - (2 : K)))), ((((35 : K) * (v₂ : K) * c₁ * c₁ * s - (46 : K) * (v₂ : K) * c₁ * c₁ - (35 : K) * (v₃ : K) * c₁ * c₁ * s + (46 : K) * (v₃ : K) * c₁ * c₁ + (43 : K) * c₁ * c₁ * s - (62 : K) * c₁ * c₁)) / ((4 : K) * (s - (2 : K)) * (s - (2 : K))))]⟩,
       ⟨2, -1, [(((c₁ * s)) / ((81 : K) * (s - (2 : K)))), ((((35 : K) * (v₂ : K) * c₁ * c₁ * s - (46 : K) * (v₂ : K) * c₁ * c₁ - (35 : K) * (v₃ : K) * c₁ * c₁ * s + (46 : K) * (v₃ : K) * c₁ * c₁ + (36 : K) * c₁ * c₁ * s * s - (10 : K) * c₁ * c₁ * s - (100 : K) * c₁ * c₁)) / ((108 : K) * (s - (2 : K)) * (s - (2 : K))))]⟩,
       ⟨2, 1, [(((-(2 : K) * c₁ * c₁ * c₁ * s)) / ((s - (2 : K)) * c₂ * c₂ * c₂)), (((-(105 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s + (138 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (105 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s - (138 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ - (105 : K) * c₁ * c₁ * c₁ * c₁ * s + (138 : K) * c₁ * c₁ * c₁ * c₁)) / ((2 : K) * (s - (2 : K)) * (s - (2 : K)) * c₂ * c₂ * c₂))]⟩,
       ⟨2, 1, [((2 : K) * c₁), (((-(81 : K) * (v₃ : K) * c₁ * c₁)) / ((2 : K) * s))]⟩,
       ⟨2, 1, [(((-c₁)) / (c₂)), ((((6 : K) * (v₃ : K) * c₁ * c₁)) / (c₂ * s))]⟩,
       ⟨2, -2, [(((c₂ * c₂ * c₂)) / ((162 : K) * c₁ * c₁)), ((((4 : K) * c₂ * c₂ * c₂ * s + (3 : K) * c₂ * c₂ * c₂)) / ((24 : K) * c₁ * s))]⟩,
       ⟨2, -2, [(((-c₂ * s)) / ((6 : K) * (s - (2 : K)))), (((-(35 : K) * (v₂ : K) * c₁ * c₂ * s + (46 : K) * (v₂ : K) * c₁ * c₂ + (24 : K) * (v₃ : K) * c₁ * c₂ - (43 : K) * c₁ * c₂ * s + (62 : K) * c₁ * c₂)) / ((8 : K) * (s - (2 : K)) * (s - (2 : K))))]⟩,
       ⟨2, 0, [(1 : K), (-(27 : K) * c₁)]⟩,
       ⟨2, 0, [(1 : K), ((((108 : K) * c₁ * s + (81 : K) * c₁)) / ((4 : K) * s))]⟩,
       ⟨2, 0, [(1 : K), (((-(27 : K) * c₁ * s + (6 : K) * c₁)) / (s))]⟩,
       ⟨1, 0, [c₁]⟩,
       ⟨2, 0, [c₂, (-(27 : K) * (v₂ : K) * c₁ * c₂)]⟩,
       ⟨2, 0, [(1 : K), (-(27 : K) * (v₃ : K) * c₁)]⟩,
       ⟨1, 0, [c₁]⟩,
       ⟨1, 0, [c₂]⟩,
       ⟨2, 0, [(1 : K), ((((108 : K) * (v₃ : K) * c₁ * s + (81 : K) * (v₃ : K) * c₁)) / ((4 : K) * s))]⟩,
       ⟨1, 0, [c₁]⟩,
       ⟨2, 0, [c₂, (((-(27 : K) * (v₂ : K) * c₁ * c₂ * s + (6 : K) * (v₂ : K) * c₁ * c₂)) / (s))]⟩,
       ⟨2, 0, [(1 : K), (((-(27 : K) * (v₃ : K) * c₁ * s + (6 : K) * (v₃ : K) * c₁)) / (s))]⟩,
       ⟨1, 0, [(((-c₁)) / (c₂))]⟩,
       ⟨2, 0, [(1 : K), ((((54 : K) * (v₂ : K) * c₁ * s - (108 : K) * (v₃ : K) * c₁ * s - (69 : K) * (v₃ : K) * c₁ + (54 : K) * c₁ * s)) / ((2 : K) * s))]⟩,
       ⟨2, 1, [((c₁) / (c₂)), ((((54 : K) * (v₂ : K) * c₁ * c₁ * s - (108 : K) * (v₃ : K) * c₁ * c₁ * s - (81 : K) * (v₃ : K) * c₁ * c₁ + (54 : K) * c₁ * c₁ * s)) / ((2 : K) * c₂ * s))]⟩,
       ⟨1, 2, [((((162 : K) * c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂))]⟩,
       ⟨2, 0, [(1 : K)]⟩,
       ⟨2, 0, [(((c₁ * c₁ * s)) / ((s - (2 : K)) * c₂ * c₂)), ((((105 : K) * (v₂ : K) * c₁ * c₁ * c₁ * s - (138 : K) * (v₂ : K) * c₁ * c₁ * c₁ - (108 : K) * (v₃ : K) * c₁ * c₁ * c₁ * s * s + (240 : K) * (v₃ : K) * c₁ * c₁ * c₁ * s - (120 : K) * (v₃ : K) * c₁ * c₁ * c₁ + (105 : K) * c₁ * c₁ * c₁ * s - (138 : K) * c₁ * c₁ * c₁)) / ((4 : K) * (s - (2 : K)) * (s - (2 : K)) * c₂ * c₂))]⟩,
       ⟨2, 2, [(((-(6 : K) * c₁ * c₁ * c₁ * c₁ * s)) / ((s - (2 : K)) * c₂ * c₂ * c₂ * c₂)), ((((324 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (1035 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s + (558 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (216 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (324 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (963 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s + (414 : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / ((2 : K) * (s - (2 : K)) * (s - (2 : K)) * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 0, [(((c₁ * c₁ * s)) / ((s - (2 : K)) * c₂ * c₂))]⟩,
       ⟨2, 2, [((((6 : K) * c₁ * c₁ * c₁ * c₁ * s)) / ((s - (2 : K)) * c₂ * c₂ * c₂ * c₂)), (((-(324 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s + (1035 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s - (558 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (216 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (324 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s + (963 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s - (414 : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / ((2 : K) * (s - (2 : K)) * (s - (2 : K)) * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 2, [((((6 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s)) / ((s - (2 : K)) * c₂ * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 2, [((((6 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s)) / ((s - (2 : K)) * c₂ * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 4, [((((324 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s - (324 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s - (171 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (324 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s)) / ((2 : K) * (s - (2 : K)) * c₂ * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨2, 1, [(((-c₁ * c₁ * c₁ * s)) / ((s - (2 : K)) * c₂ * c₂ * c₂)), (((-(105 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s + (138 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (108 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s * s - (216 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s + (72 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ - (105 : K) * c₁ * c₁ * c₁ * c₁ * s + (138 : K) * c₁ * c₁ * c₁ * c₁)) / ((4 : K) * (s - (2 : K)) * (s - (2 : K)) * c₂ * c₂ * c₂))]⟩,
       ⟨1, 2, [((((108 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s - (108 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s - (57 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ + (108 : K) * c₁ * c₁ * c₁ * c₁ * s)) / ((4 : K) * (s - (2 : K)) * c₂ * c₂ * c₂))]⟩,
       ⟨1, 0, [(-(1 : K))]⟩,
       ⟨1, 2, [(((-(108 : K) * (v₂ : K) * c₁ * s + (108 : K) * (v₃ : K) * c₁ * s + (57 : K) * (v₃ : K) * c₁ - (108 : K) * c₁ * s)) / ((4 : K) * s))]⟩,
       ⟨1, 0, [(((-(36 : K) * (v₂ : K) * c₂ * c₂ * s + (36 : K) * (v₃ : K) * c₂ * c₂ * s + (19 : K) * (v₃ : K) * c₂ * c₂ - (36 : K) * c₂ * c₂ * s)) / ((8 : K) * c₁ * s))]⟩,
       ⟨1, 0, [(-(1 : K))]⟩,
       ⟨1, -2, [(((-(4 : K) * s)) / ((3 : K) * c₁ * (((36 : K) * s * (v₂ : K)) - ((36 : K) * s * (v₃ : K)) + ((36 : K) * s) - ((19 : K) * (v₃ : K)))))]⟩,
       ⟨1, 0, [(((-(8 : K) * c₁ * s)) / (c₂ * c₂ * (((36 : K) * s * (v₂ : K)) - ((36 : K) * s * (v₃ : K)) + ((36 : K) * s) - ((19 : K) * (v₃ : K)))))]⟩,
       ⟨⟨1, 0, [(-(2 : K))]⟩, ⟨1, -1, [(((-(8 : K) * s)) / ((3 : K) * (((36 : K) * s * (v₂ : K)) - ((36 : K) * s * (v₃ : K)) + ((36 : K) * s) - ((19 : K) * (v₃ : K)))))]⟩, ⟨1, 0, [(((1 : K)) / (c₂))]⟩, ⟨1, -1, [((((4 : K) * s)) / ((3 : K) * c₂ * (((36 : K) * s * (v₂ : K)) - ((36 : K) * s * (v₃ : K)) + ((36 : K) * s) - ((19 : K) * (v₃ : K)))))]⟩⟩,
       ⟨⟨1, 0, [(-(1 : K))]⟩, ⟨1, -2, [((((4 : K) * c₂ * s)) / ((81 : K) * c₁ * (((36 : K) * s * (v₂ : K)) - ((36 : K) * s * (v₃ : K)) + ((36 : K) * s) - ((19 : K) * (v₃ : K)))))]⟩, ⟨1, 2, [((((162 : K) * c₁ * c₁)) / (c₂ * c₂ * c₂))]⟩, ⟨1, 0, [(((-(8 : K) * c₁ * s)) / (c₂ * c₂ * (((36 : K) * s * (v₂ : K)) - ((36 : K) * s * (v₃ : K)) + ((36 : K) * s) - ((19 : K) * (v₃ : K)))))]⟩⟩,
       ⟨⟨1, 2, [(((-(108 : K) * (v₂ : K) * c₁ * s + (108 : K) * (v₃ : K) * c₁ * s + (57 : K) * (v₃ : K) * c₁ - (108 : K) * c₁ * s)) / ((4 : K) * s))]⟩, ⟨1, 0, [((((36 : K) * (v₂ : K) * c₁ * c₂ * s - (36 : K) * (v₃ : K) * c₁ * c₂ * s - (19 : K) * (v₃ : K) * c₁ * c₂ + (36 : K) * c₁ * c₂ * s)) / ((8 : K) * (s - (2 : K))))]⟩, ⟨1, 2, [((((108 : K) * (v₂ : K) * c₁ * s - (108 : K) * (v₃ : K) * c₁ * s - (57 : K) * (v₃ : K) * c₁ + (108 : K) * c₁ * s)) / ((4 : K) * c₂ * s))]⟩, ⟨1, 0, [(((-(36 : K) * (v₂ : K) * c₁ * s + (36 : K) * (v₃ : K) * c₁ * s + (19 : K) * (v₃ : K) * c₁ - (36 : K) * c₁ * s)) / ((8 : K) * (s - (2 : K))))]⟩⟩⟩ := by
  dsimp (config := { zeta := true, beta := true, iota := true, proj := true }) only [B1StepStgCond]
  try generalize h__d1 : (((38 : K) * s * (v₂ : K)) - ((19 : K) * s * (v₃ : K)) + ((38 : K) * s) - ((18 : K) * (v₂ : K)) + ((6 : K) * (v₃ : K)) - (18 : K)) = d__1 at *
  try generalize h__d2 : (((36 : K) * s * (v₂ : K)) - ((36 : K) * s * (v₃ : K)) + ((36 : K) * s) - ((19 : K) * (v₃ : K))) = d__2 at *
  try generalize h__d3 : (((3 : K) * (v₂ : K)) - (v₃ : K) + (3 : K)) = d__3 at *
  try generalize h__d4 : (((76 : K) * s) + (81 : K)) = d__4 at *
  try generalize h__d5 : (s - (21 : K)) = d__5 at *
  try generalize h__d6 : (s + (1 : K)) = d__6 at *
  try generalize h__d7 : (s - (1 : K)) = d__7 at *
  try generalize h__d8 : (s - (2 : K)) = d__8 at *
  try generalize h__d9 : (s - (3 : K)) = d__9 at *
  refine ⟨⟨by omega, by omega, by omega, by omega, by omega, by omega,
      by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
      by omega, by omega, by omega, by omega⟩,
     ⟨by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero ((by norm_num : (-1 : K) ≠ 0)) (hc2))⟩, by b1_jp,
      (by b1_om), by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-6 : K) ≠ 0)) hc1) hc1) (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2))⟩, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (hc1) hs) (mul_ne_zero ((by norm_num : (81 : K) ≠ 0)) hs_nz6))⟩, by b1_jp,
      (by b1_om), by b1_jp⟩,
     ⟨⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-2 : K) ≠ 0)) hs) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (hs_nz6) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-2 : K) ≠ 0)) hs) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (hs_nz6) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-2 : K) ≠ 0)) hs) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (hs_nz6) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero ((by norm_num : (-2 : K) ≠ 0)) hc1) (hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero ((by norm_num : (-2 : K) ≠ 0)) hc1) (hc2)), by b1_om, by b1_om, by b1_eq⟩,
      by b1_jp,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (hs) hc1) hc1) (mul_ne_zero (mul_ne_zero (hs_nz6) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩⟩,
     ⟨by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev⟩,
     ⟨by b1_jp, ⟨by b1_om, by b1_om, by b1_om, by b1_zto, by b1_nz_goal (by norm_num : (1 : K) ≠ 0)⟩, by b1_jp, by b1_jp,
      by b1_jp, (by b1_om), by b1_jp,
      by b1_jp, by b1_jp, ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (hs) hc1) hc1) (mul_ne_zero (mul_ne_zero (hs_nz6) hc2) hc2))⟩, by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_zto, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (9 : K) ≠ 0)) hc1) hc1) hc1) hc1) hc1) hc1) hs_nz1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (2 : K) ≠ 0)) hs_nz6) hc2) hc2) hc2) hc2) hc2))⟩, by b1_jp,
      (by b1_om), by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_zto, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (3 : K) ≠ 0)) hc1) hc1) hc1) hc1) hs_nz1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (4 : K) ≠ 0)) hs_nz6) hc2) hc2) hc2))⟩, by b1_jp⟩,
     ⟨⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-6 : K) ≠ 0)) hs) hc1) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hs_nz6) hc2) hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-6 : K) ≠ 0)) hs) hc1) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hs_nz6) hc2) hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-6 : K) ≠ 0)) hs) hc1) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hs_nz6) hc2) hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (by norm_num : (-1 : K) ≠ 0), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-3 : K) ≠ 0)) hc1) hs_nz1) (mul_ne_zero ((by norm_num : (4 : K) ≠ 0)) hs)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-1 : K) ≠ 0)) hc2) hc2) hs_nz1) (mul_ne_zero (mul_ne_zero ((by norm_num : (8 : K) ≠ 0)) hc1) hs)), by b1_om, by b1_om, by b1_eq⟩,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp⟩⟩

set_option linter.unusedVariables false in
set_option maxHeartbeats 2400000 in
private theorem c1a_Bm_eq1_R3_cond {K : Type u} [Field K] [CharZero K]
    (v₁ v₂ v₃ : ℤ) {c₁ c₂ s : K}
    (hc1 : c₁ ≠ 0) (hc2 : c₂ ≠ 0) (hs : s ≠ 0)
    (hv1 : v₁ = -v₂ + v₃ - 2)
    (hv2 : v₂ ≤ -2)
    (hv3 : v₃ ≠ 0)
    (hha : 3 * v₂ - v₃ + 3 ≠ 0)
    (hv_nz1 : (v₃ : K) ≠ 0)
    (hv_nz2 : (((3 : K) * (v₂ : K)) - (v₃ : K) + (3 : K)) ≠ 0)
    (hs_nz1 : (((36 : K) * s * (v₂ : K)) - ((36 : K) * s * (v₃ : K)) + ((36 : K) * s) - ((19 : K) * (v₃ : K))) ≠ 0)
    (hs_nz2 : (((38 : K) * s * (v₂ : K)) - ((19 : K) * s * (v₃ : K)) + ((38 : K) * s) - ((18 : K) * (v₂ : K)) + ((6 : K) * (v₃ : K)) - (18 : K)) ≠ 0)
    (hs_nz3 : (((76 : K) * s) + (81 : K)) ≠ 0)
    (hs_nz4 : (s + (1 : K)) ≠ 0)
    (hs_nz5 : (s - (1 : K)) ≠ 0)
    (hs_nz6 : (s - (2 : K)) ≠ 0)
    (hs_nz7 : (s - (21 : K)) ≠ 0)
    (hs_nz8 : (s - (3 : K)) ≠ 0) :
    B1StepStgCond ⟨.XE (.TL), .XR, .XE (.TL), .XL, .XL, .XE (.TR), .XL, .XE (.TE 0), .XL, .XE (.TR), .XL, .XR, .XR, .XE (.TE 0), .XE (.TE 0), .XE (.TE 0)⟩ (-v₂ + v₃ - 2) (v₂) (v₃) (c₁) c₂
      ⟨(-v₁ - v₂ - 2), (-v₂ - 1), (-v₂), (v₁ - v₂)⟩ ⟨(v₁ + v₂ - 2 * v₃ + 2), (2 * v₁ - 2 * v₃ + 2), 1, (v₁ - v₂)⟩ ⟨(-v₃), (v₁ - v₃ + 1), (-v₂), (v₁ - v₂)⟩
      ⟨⟨1, 0, [(-(2 : K))]⟩, ⟨1, -1, [(((-(8 : K) * s)) / ((3 : K) * (((36 : K) * s * (v₂ : K)) - ((36 : K) * s * (v₃ : K)) + ((36 : K) * s) - ((19 : K) * (v₃ : K)))))]⟩, ⟨1, 0, [(((1 : K)) / (c₂))]⟩, ⟨1, -1, [((((4 : K) * s)) / ((3 : K) * c₂ * (((36 : K) * s * (v₂ : K)) - ((36 : K) * s * (v₃ : K)) + ((36 : K) * s) - ((19 : K) * (v₃ : K)))))]⟩⟩
      ⟨⟨1, 0, [(-(12 : K))]⟩, ⟨1, -1, [(((-(3 : K) * c₁)) / ((s - (2 : K))))]⟩, ⟨1, 1, [(((-(4 : K) * s + (8 : K))) / (c₂))]⟩, ⟨1, 0, [(((-c₁)) / (c₂))]⟩⟩
      ⟨⟨1, 0, [(-(4 : K))]⟩, ⟨1, 0, [((((4 : K) * c₁)) / ((s - (2 : K))))]⟩, ⟨1, 0, [(((s + (1 : K))) / (c₂))]⟩, ⟨1, 0, [(((-c₁ * s - c₁)) / ((s - (2 : K)) * c₂))]⟩⟩
      ⟨(-v₃), (v₁ - v₃ + 1), (-v₂), (v₁ - v₂)⟩ ⟨(-v₃), (v₁ + v₂ - v₃ + 2), (-2 * v₂ - 1), (v₁ - v₂)⟩ ⟨(-v₃), (v₁ - v₃ + 1), (-v₂), (v₁ - v₂)⟩
      ⟨⟨1, -1, [(((-(8 : K) * s)) / ((3 : K) * c₂ * (((36 : K) * s * (v₂ : K)) - ((36 : K) * s * (v₃ : K)) + ((36 : K) * s) - ((19 : K) * (v₃ : K)))))]⟩,
       ⟨1, 0, [((((12 : K) * c₁)) / (c₂))]⟩,
       ⟨1, 0, [((((4 : K) * c₁ * s + (4 : K) * c₁)) / ((s - (2 : K)) * c₂))]⟩,
       ⟨1, 0, [(24 : K)]⟩,
       ⟨1, 0, [(((-(4 : K))) / (c₂))]⟩,
       ⟨1, 1, [(((-(8 : K) * c₁ * s - (8 : K) * c₁)) / (c₂ * c₂))]⟩,
       ⟨1, -1, [((((4 : K) * s * s + (4 : K) * s)) / ((3 : K) * c₂ * c₂ * (((36 : K) * s * (v₂ : K)) - ((36 : K) * s * (v₃ : K)) + ((36 : K) * s) - ((19 : K) * (v₃ : K)))))]⟩,
       ⟨1, 0, [(((c₁ * c₁ * s + c₁ * c₁)) / ((s - (2 : K)) * c₂ * c₂))]⟩,
       ⟨1, -1, [(((-(128 : K) * s)) / (c₂ * (((36 : K) * s * (v₂ : K)) - ((36 : K) * s * (v₃ : K)) + ((36 : K) * s) - ((19 : K) * (v₃ : K)))))]⟩,
       ⟨1, -1, [(((-(16 : K) * c₁ * c₁ * s * s - (16 : K) * c₁ * c₁ * s)) / ((3 : K) * c₂ * c₂ * c₂ * (s - (2 : K)) * (((36 : K) * s * (v₂ : K)) - ((36 : K) * s * (v₃ : K)) + ((36 : K) * s) - ((19 : K) * (v₃ : K)))))]⟩,
       ⟨1, -1, [((((32 : K) * c₁ * c₁ * s * s + (32 : K) * c₁ * c₁ * s)) / (c₂ * c₂ * (s - (2 : K)) * (((36 : K) * s * (v₂ : K)) - ((36 : K) * s * (v₃ : K)) + ((36 : K) * s) - ((19 : K) * (v₃ : K)))))]⟩,
       ⟨1, 0, [(((-(96 : K) * c₁ * c₁)) / ((s - (2 : K)) * c₂))]⟩,
       ⟨1, -2, [(((-(16 : K) * c₁ * s)) / (c₂ * (s - (2 : K)) * (((36 : K) * s * (v₂ : K)) - ((36 : K) * s * (v₃ : K)) + ((36 : K) * s) - ((19 : K) * (v₃ : K)))))]⟩,
       ⟨1, -1, [(((-(128 : K) * c₁ * c₁ * s * s - (128 : K) * c₁ * c₁ * s)) / (c₂ * c₂ * c₂ * (s - (2 : K)) * (((36 : K) * s * (v₂ : K)) - ((36 : K) * s * (v₃ : K)) + ((36 : K) * s) - ((19 : K) * (v₃ : K)))))]⟩,
       ⟨1, -1, [((((32 : K) * s)) / ((((36 : K) * s * (v₂ : K)) - ((36 : K) * s * (v₃ : K)) + ((36 : K) * s) - ((19 : K) * (v₃ : K)))))]⟩,
       ⟨1, -1, [(((-(16 : K) * s)) / ((3 : K) * c₂ * (((36 : K) * s * (v₂ : K)) - ((36 : K) * s * (v₃ : K)) + ((36 : K) * s) - ((19 : K) * (v₃ : K)))))]⟩,
       ⟨1, -1, [(((-c₂ * c₂)) / ((8 : K) * c₁ * (s + (1 : K))))]⟩,
       ⟨1, 1, [((((108 : K) * (v₂ : K) * c₁ * c₁ * s - (108 : K) * (v₃ : K) * c₁ * c₁ * s - (57 : K) * (v₃ : K) * c₁ * c₁ + (108 : K) * c₁ * c₁ * s)) / ((4 : K) * (s - (2 : K)) * s))]⟩,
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
       ⟨1, 0, [(((-(4 : K) * c₁)) / (c₂))]⟩,
       ⟨1, 0, [(20 : K)]⟩,
       ⟨1, -1, [((((320 : K) * s)) / ((3 : K) * c₂ * (((36 : K) * s * (v₂ : K)) - ((36 : K) * s * (v₃ : K)) + ((36 : K) * s) - ((19 : K) * (v₃ : K)))))]⟩,
       ⟨1, 1, [(((-(8 : K) * c₁ * c₁ * s - (8 : K) * c₁ * c₁)) / (c₂ * c₂))]⟩,
       ⟨1, 0, [(1 : K)]⟩,
       ⟨1, 0, [(((c₁ * c₁ * s + c₁ * c₁)) / ((s - (2 : K)) * c₂ * c₂))]⟩,
       ⟨1, -1, [((((4 : K) * c₁ * c₁ * s * s * s + (8 : K) * c₁ * c₁ * s * s + (4 : K) * c₁ * c₁ * s)) / ((3 : K) * c₂ * c₂ * c₂ * (s - (2 : K)) * (((36 : K) * s * (v₂ : K)) - ((36 : K) * s * (v₃ : K)) + ((36 : K) * s) - ((19 : K) * (v₃ : K)))))]⟩,
       ⟨1, -1, [((((4 : K) * c₁ * s * s + (4 : K) * c₁ * s)) / ((3 : K) * c₂ * c₂ * (((36 : K) * s * (v₂ : K)) - ((36 : K) * s * (v₃ : K)) + ((36 : K) * s) - ((19 : K) * (v₃ : K)))))]⟩,
       ⟨1, -1, [(((-(4 : K) * c₁ * c₁ * s * s * s - (8 : K) * c₁ * c₁ * s * s - (4 : K) * c₁ * c₁ * s)) / ((3 : K) * c₂ * c₂ * c₂ * (s - (2 : K)) * (((36 : K) * s * (v₂ : K)) - ((36 : K) * s * (v₃ : K)) + ((36 : K) * s) - ((19 : K) * (v₃ : K)))))]⟩,
       ⟨1, -1, [(((-(16 : K) * c₁ * c₁ * c₁ * s * s * s - (32 : K) * c₁ * c₁ * c₁ * s * s - (16 : K) * c₁ * c₁ * c₁ * s)) / ((3 : K) * c₂ * c₂ * c₂ * c₂ * (s - (2 : K)) * (((36 : K) * s * (v₂ : K)) - ((36 : K) * s * (v₃ : K)) + ((36 : K) * s) - ((19 : K) * (v₃ : K)))))]⟩,
       ⟨1, -1, [(((-(16 : K) * c₁ * c₁ * c₁ * s * s * s - (32 : K) * c₁ * c₁ * c₁ * s * s - (16 : K) * c₁ * c₁ * c₁ * s)) / ((3 : K) * c₂ * c₂ * c₂ * c₂ * (s - (2 : K)) * (((36 : K) * s * (v₂ : K)) - ((36 : K) * s * (v₃ : K)) + ((36 : K) * s) - ((19 : K) * (v₃ : K)))))]⟩,
       ⟨1, -2, [(((-(1216 : K) * c₁ * c₁ * s * s * s * s - (2432 : K) * c₁ * c₁ * s * s * s - (1216 : K) * c₁ * c₁ * s * s)) / ((9 : K) * c₂ * c₂ * c₂ * c₂ * (s - (2 : K)) * (((36 : K) * s * (v₂ : K)) - ((36 : K) * s * (v₃ : K)) + ((36 : K) * s) - ((19 : K) * (v₃ : K))) * (((36 : K) * s * (v₂ : K)) - ((36 : K) * s * (v₃ : K)) + ((36 : K) * s) - ((19 : K) * (v₃ : K)))))]⟩,
       ⟨1, -1, [(((-(16 : K) * c₁ * c₁ * s * s * s + (16 : K) * c₁ * c₁ * s)) / ((3 : K) * c₂ * c₂ * c₂ * (s - (2 : K)) * (((36 : K) * s * (v₂ : K)) - ((36 : K) * s * (v₃ : K)) + ((36 : K) * s) - ((19 : K) * (v₃ : K)))))]⟩,
       ⟨1, -1, [(((-(16 : K) * c₁ * c₁ * s * s * s + (320 : K) * c₁ * c₁ * s * s + (336 : K) * c₁ * c₁ * s)) / ((3 : K) * c₂ * c₂ * c₂ * (s - (2 : K)) * (((36 : K) * s * (v₂ : K)) - ((36 : K) * s * (v₃ : K)) + ((36 : K) * s) - ((19 : K) * (v₃ : K)))))]⟩,
       ⟨1, 0, [(-(1 : K))]⟩,
       ⟨1, -1, [(((-(76 : K) * s)) / ((3 : K) * c₁ * (((36 : K) * s * (v₂ : K)) - ((36 : K) * s * (v₃ : K)) + ((36 : K) * s) - ((19 : K) * (v₃ : K)))))]⟩,
       ⟨1, 0, [(((-c₂ * s + (21 : K) * c₂)) / (c₁ * (s + (1 : K))))]⟩,
       ⟨1, 0, [(-(1 : K))]⟩,
       ⟨1, 1, [(((-(108 : K) * (v₂ : K) * c₁ * s + (108 : K) * (v₃ : K) * c₁ * s + (57 : K) * (v₃ : K) * c₁ - (108 : K) * c₁ * s)) / ((76 : K) * s))]⟩,
       ⟨1, 0, [(((-c₁ * s - c₁)) / ((s - (21 : K)) * c₂))]⟩,
       ⟨⟨1, 0, [(-(24 : K))]⟩, ⟨1, 0, [(((-(24 : K) * c₁)) / ((19 : K)))]⟩, ⟨1, 0, [(((4 : K)) / (c₂))]⟩, ⟨1, 0, [((((4 : K) * c₁)) / ((19 : K) * c₂))]⟩⟩,
       ⟨⟨1, 0, [(-(1 : K))]⟩, ⟨1, -1, [(((-c₂)) / ((8 : K) * (s - (21 : K))))]⟩, ⟨1, 1, [(((-(8 : K) * c₁ * s - (8 : K) * c₁)) / (c₂ * c₂))]⟩, ⟨1, 0, [(((-c₁ * s - c₁)) / ((s - (21 : K)) * c₂))]⟩⟩,
       ⟨⟨1, -1, [(((-(76 : K) * s)) / ((3 : K) * c₁ * (((36 : K) * s * (v₂ : K)) - ((36 : K) * s * (v₃ : K)) + ((36 : K) * s) - ((19 : K) * (v₃ : K)))))]⟩, ⟨1, 0, [(((-(19 : K) * c₁)) / ((s - (2 : K))))]⟩, ⟨1, -1, [(((-(4 : K) * s * s + (84 : K) * s)) / ((3 : K) * c₁ * c₂ * (((36 : K) * s * (v₂ : K)) - ((36 : K) * s * (v₃ : K)) + ((36 : K) * s) - ((19 : K) * (v₃ : K)))))]⟩, ⟨1, 0, [(((-c₁ * s + (21 : K) * c₁)) / ((s - (2 : K)) * c₂))]⟩⟩⟩ := by
  dsimp (config := { zeta := true, beta := true, iota := true, proj := true }) only [B1StepStgCond]
  try generalize h__d1 : (((38 : K) * s * (v₂ : K)) - ((19 : K) * s * (v₃ : K)) + ((38 : K) * s) - ((18 : K) * (v₂ : K)) + ((6 : K) * (v₃ : K)) - (18 : K)) = d__1 at *
  try generalize h__d2 : (((36 : K) * s * (v₂ : K)) - ((36 : K) * s * (v₃ : K)) + ((36 : K) * s) - ((19 : K) * (v₃ : K))) = d__2 at *
  try generalize h__d3 : (((3 : K) * (v₂ : K)) - (v₃ : K) + (3 : K)) = d__3 at *
  try generalize h__d4 : (((76 : K) * s) + (81 : K)) = d__4 at *
  try generalize h__d5 : (s - (21 : K)) = d__5 at *
  try generalize h__d6 : (s + (1 : K)) = d__6 at *
  try generalize h__d7 : (s - (1 : K)) = d__7 at *
  try generalize h__d8 : (s - (2 : K)) = d__8 at *
  try generalize h__d9 : (s - (3 : K)) = d__9 at *
  refine ⟨⟨by omega, by omega, by omega, by omega, by omega, by omega,
      by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
      by omega, by omega, by omega, by omega⟩,
     ⟨by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero ((by norm_num : (-4 : K) ≠ 0)) (hc2))⟩, by b1_jp,
      (by b1_om), by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (4 : K) ≠ 0)) hs) hs_nz4) (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (3 : K) ≠ 0)) hc2) hc2) hs_nz1))⟩, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-16 : K) ≠ 0)) hc1) hs) (mul_ne_zero (mul_ne_zero (hc2) hs_nz6) hs_nz1))⟩, by b1_jp,
      (by b1_om), by b1_jp⟩,
     ⟨⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-128 : K) ≠ 0)) hs) hs_nz4) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2) hs_nz6) hs_nz1)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-128 : K) ≠ 0)) hs) hs_nz4) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2) hs_nz6) hs_nz1)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-128 : K) ≠ 0)) hs) hs_nz4) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2) hs_nz6) hs_nz1)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero ((by norm_num : (-128 : K) ≠ 0)) hs) (mul_ne_zero (hc2) hs_nz1)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero ((by norm_num : (-128 : K) ≠ 0)) hs) (mul_ne_zero (hc2) hs_nz1)), by b1_om, by b1_om, by b1_eq⟩,
      by b1_jp,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (hs_nz4) hc1) hc1) (mul_ne_zero (mul_ne_zero (hs_nz6) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩⟩,
     ⟨by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev⟩,
     ⟨by b1_jp, ⟨by b1_om, by b1_om, by b1_om, by b1_zto, by b1_nz_goal (by norm_num : (20 : K) ≠ 0)⟩, by b1_jp, by b1_jp,
      by b1_jp, (by b1_om), by b1_jp,
      by b1_jp, by b1_jp, ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (4 : K) ≠ 0)) hc1) hs) hs_nz4) (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (3 : K) ≠ 0)) hc2) hc2) hs_nz1))⟩, by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_zto, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-1216 : K) ≠ 0)) hc1) hc1) hs) hs) hs_nz4) hs_nz4) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (9 : K) ≠ 0)) hc2) hc2) hc2) hc2) hs_nz6) hs_nz1) hs_nz1))⟩, by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_zto, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-16 : K) ≠ 0)) hs_nz5) hs) hs_nz4) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (3 : K) ≠ 0)) hc2) hc2) hc2) hs_nz6) hs_nz1))⟩, by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_zto, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-16 : K) ≠ 0)) hs_nz7) hs) hs_nz4) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (3 : K) ≠ 0)) hc2) hc2) hc2) hs_nz6) hs_nz1))⟩, by b1_jp⟩,
     ⟨⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (16 : K) ≠ 0)) hs) hs_nz4) hs_nz4) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (3 : K) ≠ 0)) hc2) hc2) hc2) hc2) hs_nz6) hs_nz1)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (16 : K) ≠ 0)) hs) hs_nz4) hs_nz4) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (3 : K) ≠ 0)) hc2) hc2) hc2) hc2) hs_nz6) hs_nz1)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (16 : K) ≠ 0)) hs) hs_nz4) hs_nz4) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (3 : K) ≠ 0)) hc2) hc2) hc2) hc2) hs_nz6) hs_nz1)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (by norm_num : (-1 : K) ≠ 0), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero ((by norm_num : (-76 : K) ≠ 0)) hs) (mul_ne_zero (mul_ne_zero ((by norm_num : (3 : K) ≠ 0)) hc1) hs_nz1)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-1 : K) ≠ 0)) hs_nz7) hc2) (mul_ne_zero (hc1) hs_nz4)), by b1_om, by b1_om, by b1_eq⟩,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp⟩⟩

set_option maxHeartbeats 6000000 in
theorem classB1_c1a_Bm_eq1_norm {K : Type u} [Field K] [CharZero K]
    {F₀ F₁ F₂ F₃ : RatFunc K} {v₁ v₂ v₃ : ℤ} {c₁ c₂ : K}
    (hc1 : c₁ ≠ 0) (hc2 : c₂ ≠ 0)
    (hF₀ : HasOrdVal F₀ 0 1) (hF₁ : HasOrdVal F₁ v₁ c₁)
    (hF₂ : HasOrdVal F₂ v₂ c₂) (hF₃ : HasOrdVal F₃ v₃ 1)
    (hv1 : v₁ = -v₂ + v₃ - 2) (hv2 : v₂ ≤ -2) (hv3 : v₃ ≠ 0) (hha : 3 * v₂ - v₃ + 3 ≠ 0) :
    B1NormGoal F₀ F₁ F₂ F₃ := by
  rw [hv1] at hF₁
  have hv_nz1 : (v₃ : K) ≠ 0 := by
    have heq : (v₃ : K) = ((v₃ : ℤ) : K) := rfl
    rw [heq]; exact Int.cast_ne_zero.mpr (by omega)
  have hv_nz2 : (((3 : K) * (v₂ : K)) - (v₃ : K) + (3 : K)) ≠ 0 := by
    have heq : (((3 : K) * (v₂ : K)) - (v₃ : K) + (3 : K)) = (((((3 : ℤ) * v₂) - v₃ + (3 : ℤ)) : ℤ) : K) := by push_cast; ring
    rw [heq]; exact Int.cast_ne_zero.mpr (by omega)
  let sP0 : Polynomial K := polyOfList [(-(19 : K) * (v₃ : K)), (((36 : K) * (v₂ : K)) - ((36 : K) * (v₃ : K)) + (36 : K))]
  let sP1 : Polynomial K := polyOfList [(-((18 : K) * (v₂ : K)) + ((6 : K) * (v₃ : K)) - (18 : K)), (((38 : K) * (v₂ : K)) - ((19 : K) * (v₃ : K)) + (38 : K))]
  let sP2 : Polynomial K := polyOfList [(81 : K), (76 : K)]
  let sP3 : Polynomial K := polyOfList [(1 : K), (1 : K)]
  let sP4 : Polynomial K := polyOfList [(-1 : K), (1 : K)]
  let sP5 : Polynomial K := polyOfList [(-2 : K), (1 : K)]
  let sP6 : Polynomial K := polyOfList [(-21 : K), (1 : K)]
  let sP7 : Polynomial K := polyOfList [(-3 : K), (1 : K)]
  obtain ⟨s, hs, hs_all⟩ := exists_ne_zero_eval_ne_zero [sP0, sP1, sP2, sP3, sP4, sP5, sP6, sP7] (by
    intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact poly_ne_zero_of_coeff 0 (by rw [polyOfList_coeff]; dsimp [listCoeff, List.getD]; exact (by have h_fac : (-(19 : K) * (v₃ : K)) = (-19 : K) * (v₃ : K) := (by ring); rw [h_fac]; exact mul_ne_zero ((by norm_num : (-19 : K) ≠ 0)) hv_nz1 : (-(19 : K) * (v₃ : K)) ≠ 0))
    · exact poly_ne_zero_of_coeff 0 (by rw [polyOfList_coeff]; dsimp [listCoeff, List.getD]; exact (by have h_fac : (-((18 : K) * (v₂ : K)) + ((6 : K) * (v₃ : K)) - (18 : K)) = (-6 : K) * (((3 : K) * (v₂ : K)) - (v₃ : K) + (3 : K)) := (by ring); rw [h_fac]; exact mul_ne_zero ((by norm_num : (-6 : K) ≠ 0)) hv_nz2 : (-((18 : K) * (v₂ : K)) + ((6 : K) * (v₃ : K)) - (18 : K)) ≠ 0))
    · exact poly_ne_zero_of_coeff 0 (by rw [polyOfList_coeff]; dsimp [listCoeff, List.getD]; exact (by norm_num : (81 : K) ≠ 0))
    · exact poly_ne_zero_of_coeff 0 (by rw [polyOfList_coeff]; dsimp [listCoeff, List.getD]; exact (by norm_num : (1 : K) ≠ 0))
    · exact poly_ne_zero_of_coeff 0 (by rw [polyOfList_coeff]; dsimp [listCoeff, List.getD]; exact (by norm_num : (-1 : K) ≠ 0))
    · exact poly_ne_zero_of_coeff 0 (by rw [polyOfList_coeff]; dsimp [listCoeff, List.getD]; exact (by norm_num : (-2 : K) ≠ 0))
    · exact poly_ne_zero_of_coeff 0 (by rw [polyOfList_coeff]; dsimp [listCoeff, List.getD]; exact (by norm_num : (-21 : K) ≠ 0))
    · exact poly_ne_zero_of_coeff 0 (by rw [polyOfList_coeff]; dsimp [listCoeff, List.getD]; exact (by norm_num : (-3 : K) ≠ 0))
  )
  have hs_nz1 : (((36 : K) * s * (v₂ : K)) - ((36 : K) * s * (v₃ : K)) + ((36 : K) * s) - ((19 : K) * (v₃ : K))) ≠ 0 := by
    have hev := hs_all sP0 (by simp)
    convert hev using 1; simp only [sP0, polyOfList, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_zero]; ring
  have hs_nz2 : (((38 : K) * s * (v₂ : K)) - ((19 : K) * s * (v₃ : K)) + ((38 : K) * s) - ((18 : K) * (v₂ : K)) + ((6 : K) * (v₃ : K)) - (18 : K)) ≠ 0 := by
    have hev := hs_all sP1 (by simp)
    convert hev using 1; simp only [sP1, polyOfList, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_zero]; ring
  have hs_nz3 : (((76 : K) * s) + (81 : K)) ≠ 0 := by
    have hev := hs_all sP2 (by simp)
    convert hev using 1; simp only [sP2, polyOfList, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_zero]; ring
  have hs_nz4 : (s + (1 : K)) ≠ 0 := by
    have hev := hs_all sP3 (by simp)
    convert hev using 1; simp only [sP3, polyOfList, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_zero]; ring
  have hs_nz5 : (s - (1 : K)) ≠ 0 := by
    have hev := hs_all sP4 (by simp)
    convert hev using 1; simp only [sP4, polyOfList, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_zero]; ring
  have hs_nz6 : (s - (2 : K)) ≠ 0 := by
    have hev := hs_all sP5 (by simp)
    convert hev using 1; simp only [sP5, polyOfList, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_zero]; ring
  have hs_nz7 : (s - (21 : K)) ≠ 0 := by
    have hev := hs_all sP6 (by simp)
    convert hev using 1; simp only [sP6, polyOfList, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_zero]; ring
  have hs_nz8 : (s - (3 : K)) ≠ 0 := by
    have hev := hs_all sP7 (by simp)
    convert hev using 1; simp only [sP7, polyOfList, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_zero]; ring
  have hcM0 := c1a_Bm_eq1_M0_cond v₁ v₂ v₃ hc1 hc2 hs hv1 hv2 hv3 hha hv_nz1 hv_nz2 hs_nz1 hs_nz2 hs_nz3 hs_nz4 hs_nz5 hs_nz6 hs_nz7 hs_nz8
  have hM0 := mkB1CurveBlockA_xtK hF₀ hF₁ hF₂ hF₃ 4 (by b1_om) (-v₂) (-v₂ + v₃ - 1) 1 (by b1_om) 0 1
    (C_k := (((1 : K)) / (c₂))) (D_k := ((c₁) / (c₂))) (div_ne_zero ((by norm_num : (1 : K) ≠ 0)) (hc2)) (div_ne_zero (hc1) (hc2)) (.XL) (.XE (.TE 0)) hcM0.1 hcM0.2.1
    (-v₃) 0 _ _ (by b1_om) (by b1_om) hcM0.2.2.1 hcM0.2.2.2
  have hcM1 := c1a_Bm_eq1_M1_cond v₁ v₂ v₃ hc1 hc2 hs hv1 hv2 hv3 hha hv_nz1 hv_nz2 hs_nz1 hs_nz2 hs_nz3 hs_nz4 hs_nz5 hs_nz6 hs_nz7 hs_nz8
  have hM1 := mkB1CurveBlockA_xtK hF₀ hF₁ hF₂ hF₃ 4 (by b1_om) (-v₂) (-v₂ + v₃ - 1) 1 (by b1_om) 0 1
    (C_k := (((2 : K)) / (c₂))) (D_k := ((c₁) / (c₂))) (div_ne_zero ((by norm_num : (2 : K) ≠ 0)) (hc2)) (div_ne_zero (hc1) (hc2)) (.XL) (.XE (.TE 0)) hcM1.1 hcM1.2.1
    (-v₃) 0 _ _ (by b1_om) (by b1_om) hcM1.2.2.1 hcM1.2.2.2
  have hcM2 := c1a_Bm_eq1_M2_cond v₁ v₂ v₃ hc1 hc2 hs hv1 hv2 hv3 hha hv_nz1 hv_nz2 hs_nz1 hs_nz2 hs_nz3 hs_nz4 hs_nz5 hs_nz6 hs_nz7 hs_nz8
  have hM2 := mkB1CurveBlockA_xtK hF₀ hF₁ hF₂ hF₃ 4 (by b1_om) (-v₂) (-v₂ + v₃ - 1) 1 (by b1_om) 0 1
    (C_k := (((1 : K)) / (c₂))) (D_k := ((((2 : K) * c₁)) / (c₂))) (div_ne_zero ((by norm_num : (1 : K) ≠ 0)) (hc2)) (div_ne_zero ((by have h_fac : ((2 : K) * c₁) = (2 : K) * c₁ := (by ring); rw [h_fac]; exact mul_ne_zero ((by norm_num : (2 : K) ≠ 0)) hc1 : ((2 : K) * c₁) ≠ 0)) (hc2)) (.XL) (.XE (.TE 0)) hcM2.1 hcM2.2.1
    (-v₃) 0 _ _ (by b1_om) (by b1_om) hcM2.2.2.1 hcM2.2.2.2
  have hcM3 := c1a_Bm_eq1_M3_cond v₁ v₂ v₃ hc1 hc2 hs hv1 hv2 hv3 hha hv_nz1 hv_nz2 hs_nz1 hs_nz2 hs_nz3 hs_nz4 hs_nz5 hs_nz6 hs_nz7 hs_nz8
  have hM3 := mkB1CurveBlockA_xtK hF₀ hF₁ hF₂ hF₃ 4 (by b1_om) (-v₂) (-v₂ + v₃ - 1) 1 (by b1_om) 0 1
    (C_k := (((3 : K)) / (c₂))) (D_k := ((c₁) / (c₂))) (div_ne_zero ((by norm_num : (3 : K) ≠ 0)) (hc2)) (div_ne_zero (hc1) (hc2)) (.XL) (.XE (.TE 0)) hcM3.1 hcM3.2.1
    (-v₃) 0 _ _ (by b1_om) (by b1_om) hcM3.2.2.1 hcM3.2.2.2
  have hcM4 := c1a_Bm_eq1_M4_cond v₁ v₂ v₃ hc1 hc2 hs hv1 hv2 hv3 hha hv_nz1 hv_nz2 hs_nz1 hs_nz2 hs_nz3 hs_nz4 hs_nz5 hs_nz6 hs_nz7 hs_nz8
  have hM4 := mkB1CurveBlockA_xtK hF₀ hF₁ hF₂ hF₃ 4 (by b1_om) (-v₂) (-v₂ + v₃ - 1) 1 (by b1_om) 0 1
    (C_k := (((1 : K)) / (c₂))) (D_k := ((((3 : K) * c₁)) / (c₂))) (div_ne_zero ((by norm_num : (1 : K) ≠ 0)) (hc2)) (div_ne_zero ((by have h_fac : ((3 : K) * c₁) = (3 : K) * c₁ := (by ring); rw [h_fac]; exact mul_ne_zero ((by norm_num : (3 : K) ≠ 0)) hc1 : ((3 : K) * c₁) ≠ 0)) (hc2)) (.XL) (.XE (.TE 0)) hcM4.1 hcM4.2.1
    (-v₃) 0 _ _ (by b1_om) (by b1_om) hcM4.2.2.1 hcM4.2.2.2
  have hcM5 := c1a_Bm_eq1_M5_cond v₁ v₂ v₃ hc1 hc2 hs hv1 hv2 hv3 hha hv_nz1 hv_nz2 hs_nz1 hs_nz2 hs_nz3 hs_nz4 hs_nz5 hs_nz6 hs_nz7 hs_nz8
  have hM5 := mkB1CurveBlockA_xtK hF₀ hF₁ hF₂ hF₃ 4 (by b1_om) (-v₂) (-v₂ + v₃ - 1) 1 (by b1_om) 0 1
    (C_k := ((s) / (c₂))) (D_k := ((((3 : K) * c₁)) / (c₂))) (div_ne_zero (hs) (hc2)) (div_ne_zero ((by have h_fac : ((3 : K) * c₁) = (3 : K) * c₁ := (by ring); rw [h_fac]; exact mul_ne_zero ((by norm_num : (3 : K) ≠ 0)) hc1 : ((3 : K) * c₁) ≠ 0)) (hc2)) (.XL) (.XE (.TE 0)) hcM5.1 hcM5.2.1
    (-v₃) 0 _ _ (by b1_om) (by b1_om) hcM5.2.2.1 hcM5.2.2.2
  have hL0 := b1_step_ord_xt_staged hF₀ hF₁ hF₂ hF₃ hM0.2.2 hM1.2.2 hM2.2.2 _ _ _ _ _ (c1a_Bm_eq1_L0_cond v₁ v₂ v₃ hc1 hc2 hs hv1 hv2 hv3 hha hv_nz1 hv_nz2 hs_nz1 hs_nz2 hs_nz3 hs_nz4 hs_nz5 hs_nz6 hs_nz7 hs_nz8)
  have hL1 := b1_step_ord_xt_staged hF₀ hF₁ hF₂ hF₃ hL0.2.1 hM3.2.2 hM4.2.2 _ _ _ _ _ (c1a_Bm_eq1_L1_cond v₁ v₂ v₃ hc1 hc2 hs hv1 hv2 hv3 hha hv_nz1 hv_nz2 hs_nz1 hs_nz2 hs_nz3 hs_nz4 hs_nz5 hs_nz6 hs_nz7 hs_nz8)
  have hL2 := b1_step_ord_xt_staged hF₀ hF₁ hF₂ hF₃ hL0.2.2.1 hL1.2.2.1 hM5.2.2 _ _ _ _ _ (c1a_Bm_eq1_L2_cond v₁ v₂ v₃ hc1 hc2 hs hv1 hv2 hv3 hha hv_nz1 hv_nz2 hs_nz1 hs_nz2 hs_nz3 hs_nz4 hs_nz5 hs_nz6 hs_nz7 hs_nz8)
  have hL3 := b1_step_ord_xt_staged hF₀ hF₁ hF₂ hF₃ hL0.2.2.2 hL1.2.2.2 hL2.2.2.2 _ _ _ _ _ (c1a_Bm_eq1_L3_cond v₁ v₂ v₃ hc1 hc2 hs hv1 hv2 hv3 hha hv_nz1 hv_nz2 hs_nz1 hs_nz2 hs_nz3 hs_nz4 hs_nz5 hs_nz6 hs_nz7 hs_nz8)
  have hR0 := b1_step_ord_xt_staged hF₀ hF₁ hF₂ hF₃ hM2.2.2 hM4.2.2 hM5.2.2 _ _ _ _ _ (c1a_Bm_eq1_R0_cond v₁ v₂ v₃ hc1 hc2 hs hv1 hv2 hv3 hha hv_nz1 hv_nz2 hs_nz1 hs_nz2 hs_nz3 hs_nz4 hs_nz5 hs_nz6 hs_nz7 hs_nz8)
  have hR1 := b1_step_ord_xt_staged hF₀ hF₁ hF₂ hF₃ hM1.2.2 hM3.2.2 hR0.2.2.2 _ _ _ _ _ (c1a_Bm_eq1_R1_cond v₁ v₂ v₃ hc1 hc2 hs hv1 hv2 hv3 hha hv_nz1 hv_nz2 hs_nz1 hs_nz2 hs_nz3 hs_nz4 hs_nz5 hs_nz6 hs_nz7 hs_nz8)
  have hR2 := b1_step_ord_xt_staged hF₀ hF₁ hF₂ hF₃ hM0.2.2 hR1.2.2.1 hR0.2.2.1 _ _ _ _ _ (c1a_Bm_eq1_R2_cond v₁ v₂ v₃ hc1 hc2 hs hv1 hv2 hv3 hha hv_nz1 hv_nz2 hs_nz1 hs_nz2 hs_nz3 hs_nz4 hs_nz5 hs_nz6 hs_nz7 hs_nz8)
  have hR3 := b1_step_ord_xt_staged hF₀ hF₁ hF₂ hF₃ hR2.2.1 hR1.2.1 hR0.2.1 _ _ _ _ _ (c1a_Bm_eq1_R3_cond v₁ v₂ v₃ hc1 hc2 hs hv1 hv2 hv3 hha hv_nz1 hv_nz2 hs_nz1 hs_nz2 hs_nz3 hs_nz4 hs_nz5 hs_nz6 hs_nz7 hs_nz8)
  refine finish_xt_chamber ⟨hM0.1, hM0.2.1⟩ ⟨hM1.1, hM1.2.1⟩ ⟨hM2.1, hM2.2.1⟩
    ⟨hM3.1, hM3.2.1⟩ ⟨hM4.1, hM4.2.1⟩ ⟨hM5.1, hM5.2.1⟩
    hL0.1 hL1.1 hL2.1 hL3.1 hR0.1 hR1.1 hR2.1 hR3.1 1 0 1 ?_
  simp only [leftPath, rightPath, step₁₂₃, step₁₂₄, step₁₃₄, step₂₃₄, onTriple, readTriple,
    Function.update_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Fin.isValue, Fin.reduceEq, ↓reduceIte]
  exact pgl2_of_ord_neK hL2.2.1 hR3.2.2.1 0 1 (by dsimp; omega)

end IntegrableSystems.Simplex.ThreeFold.ClassB1GenA5a
