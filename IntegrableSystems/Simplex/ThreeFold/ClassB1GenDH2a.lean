module

public import IntegrableSystems.Simplex.ThreeFold.ClassB1Staged

@[expose] public section

namespace IntegrableSystems.Simplex.ThreeFold.ClassB1GenDH2a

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
  first | done | omega | (ring_nf; omega)))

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
private theorem cHD1_eq2_M0_cond {K : Type u} [Field K] [CharZero K]
    (v₁ v₂ v₃ : ℤ) {c₁ c₂ s : K}
    (hc1 : c₁ ≠ 0) (hc2 : c₂ ≠ 0) (hs : s ≠ 0)
    (hv1 : v₁ = -1)
    (hv2 : 0 ≤ v₂)
    (hv3 : v₃ = 2 * v₂ + 2)
    (hv_nz1 : ((v₂ : K) + (1 : K)) ≠ 0)
    (hs_nz1 : (((12 : K) * s) + (1 : K)) ≠ 0)
    (hs_nz2 : (((3 : K) * c₁ * (c₂ * c₂) * (s * s) * ((v₂ : K) * (v₂ : K))) + ((6 : K) * c₁ * (c₂ * c₂) * (s * s) * (v₂ : K)) + ((3 : K) * c₁ * (c₂ * c₂) * (s * s)) - (2 : K)) ≠ 0)
    (hs_nz3 : (((4 : K) * c₁ * (c₂ * c₂) * (s * s) * ((v₂ : K) * (v₂ : K))) + ((8 : K) * c₁ * (c₂ * c₂) * (s * s) * (v₂ : K)) + ((4 : K) * c₁ * (c₂ * c₂) * (s * s)) + (1 : K)) ≠ 0)
    (hs_nz4 : (((6 : K) * c₁ * (c₂ * c₂) * (s * s) * ((v₂ : K) * (v₂ : K))) + ((12 : K) * c₁ * (c₂ * c₂) * (s * s) * (v₂ : K)) + ((6 : K) * c₁ * (c₂ * c₂) * (s * s)) - (1 : K)) ≠ 0)
    (hs_nz5 : (((9 : K) * s) - (2 : K)) ≠ 0)
    (hs_nz6 : ((c₁ * (c₂ * c₂) * (s * s) * ((v₂ : K) * (v₂ : K))) + ((2 : K) * c₁ * (c₂ * c₂) * (s * s) * (v₂ : K)) + (c₁ * (c₂ * c₂) * (s * s)) + (1 : K)) ≠ 0) :
    XTCondQ (.XE (.TE 0)) 0 ((v₂) * 1 + (-v₂)) ⟨5, 0, [1]⟩ ⟨5, 0, [c₂ * ((((1 : K)) / (c₂)))]⟩ ∧
    XTCondQ (.XL) (match (.XE (.TE 0) : XTMode) with | .XL => 0 | .XR => (v₂) * 1 + (-v₂) | .XE _ => 0) ((2 * v₂ + 2) * 1 + (-v₁ - 1))
      (xtAddJ (.XE (.TE 0)) ⟨5, 0, [1]⟩ ⟨5, 0, [c₂ * ((((1 : K)) / (c₂)))]⟩) ⟨5, 1, [s]⟩ ∧
    JPDivOK ⟨5, 0, [-((c₁) * ((((1 : K)) / (c₂))))]⟩ (xtAddJ (.XL) (xtAddJ (.XE (.TE 0)) ⟨5, 0, [1]⟩ ⟨5, 0, [c₂ * ((((1 : K)) / (c₂)))]⟩) ⟨5, 1, [s]⟩) ⟨4, 0, [(((-c₁)) / ((2 : K) * c₂))]⟩ ∧
    JPDivOK (jpMul ⟨5, 1, [s]⟩ ⟨4, 0, [(((-c₁)) / ((2 : K) * c₂))]⟩) ⟨5, 0, [(((1 : K)) / (c₂))]⟩ ⟨3, 1, [(((-c₁ * s)) / ((2 : K)))]⟩ := by
  try generalize h__d5 : (((6 : K) * c₁ * (c₂ * c₂) * (s * s) * ((v₂ : K) * (v₂ : K))) + ((12 : K) * c₁ * (c₂ * c₂) * (s * s) * (v₂ : K)) + ((6 : K) * c₁ * (c₂ * c₂) * (s * s)) - (1 : K)) = d__5 at *
  try generalize h__d3 : (((3 : K) * c₁ * (c₂ * c₂) * (s * s) * ((v₂ : K) * (v₂ : K))) + ((6 : K) * c₁ * (c₂ * c₂) * (s * s) * (v₂ : K)) + ((3 : K) * c₁ * (c₂ * c₂) * (s * s)) - (2 : K)) = d__3 at *
  try generalize h__d4 : (((4 : K) * c₁ * (c₂ * c₂) * (s * s) * ((v₂ : K) * (v₂ : K))) + ((8 : K) * c₁ * (c₂ * c₂) * (s * s) * (v₂ : K)) + ((4 : K) * c₁ * (c₂ * c₂) * (s * s)) + (1 : K)) = d__4 at *
  try generalize h__d7 : ((c₁ * (c₂ * c₂) * (s * s) * ((v₂ : K) * (v₂ : K))) + ((2 : K) * c₁ * (c₂ * c₂) * (s * s) * (v₂ : K)) + (c₁ * (c₂ * c₂) * (s * s)) + (1 : K)) = d__7 at *
  try generalize h__d2 : (((12 : K) * s) + (1 : K)) = d__2 at *
  try generalize h__d6 : (((9 : K) * s) - (2 : K)) = d__6 at *
  try generalize h__d1 : ((v₂ : K) + (1 : K)) = d__1 at *
  refine ⟨⟨by b1_om, by b1_om, by b1_om, by b1_zto, by b1_nz_goal (by norm_num : (2 : K) ≠ 0)⟩, (by b1_om),
    ⟨by b1_om, by b1_nz_goal (by norm_num : (2 : K) ≠ 0), by b1_om, by b1_om, by b1_eq⟩,
    ⟨by b1_om, by b1_nz_goal (div_ne_zero ((by norm_num : (1 : K) ≠ 0)) (hc2)), by b1_om, by b1_om, by b1_eq⟩⟩

set_option linter.unusedVariables false in
private theorem cHD1_eq2_M1_cond {K : Type u} [Field K] [CharZero K]
    (v₁ v₂ v₃ : ℤ) {c₁ c₂ s : K}
    (hc1 : c₁ ≠ 0) (hc2 : c₂ ≠ 0) (hs : s ≠ 0)
    (hv1 : v₁ = -1)
    (hv2 : 0 ≤ v₂)
    (hv3 : v₃ = 2 * v₂ + 2)
    (hv_nz1 : ((v₂ : K) + (1 : K)) ≠ 0)
    (hs_nz1 : (((12 : K) * s) + (1 : K)) ≠ 0)
    (hs_nz2 : (((3 : K) * c₁ * (c₂ * c₂) * (s * s) * ((v₂ : K) * (v₂ : K))) + ((6 : K) * c₁ * (c₂ * c₂) * (s * s) * (v₂ : K)) + ((3 : K) * c₁ * (c₂ * c₂) * (s * s)) - (2 : K)) ≠ 0)
    (hs_nz3 : (((4 : K) * c₁ * (c₂ * c₂) * (s * s) * ((v₂ : K) * (v₂ : K))) + ((8 : K) * c₁ * (c₂ * c₂) * (s * s) * (v₂ : K)) + ((4 : K) * c₁ * (c₂ * c₂) * (s * s)) + (1 : K)) ≠ 0)
    (hs_nz4 : (((6 : K) * c₁ * (c₂ * c₂) * (s * s) * ((v₂ : K) * (v₂ : K))) + ((12 : K) * c₁ * (c₂ * c₂) * (s * s) * (v₂ : K)) + ((6 : K) * c₁ * (c₂ * c₂) * (s * s)) - (1 : K)) ≠ 0)
    (hs_nz5 : (((9 : K) * s) - (2 : K)) ≠ 0)
    (hs_nz6 : ((c₁ * (c₂ * c₂) * (s * s) * ((v₂ : K) * (v₂ : K))) + ((2 : K) * c₁ * (c₂ * c₂) * (s * s) * (v₂ : K)) + (c₁ * (c₂ * c₂) * (s * s)) + (1 : K)) ≠ 0) :
    XTCondQ (.XE (.TE 0)) 0 ((v₂) * 1 + (-v₂)) ⟨5, 0, [1]⟩ ⟨5, 0, [c₂ * ((((2 : K)) / (c₂)))]⟩ ∧
    XTCondQ (.XL) (match (.XE (.TE 0) : XTMode) with | .XL => 0 | .XR => (v₂) * 1 + (-v₂) | .XE _ => 0) ((2 * v₂ + 2) * 1 + (-v₁ - 1))
      (xtAddJ (.XE (.TE 0)) ⟨5, 0, [1]⟩ ⟨5, 0, [c₂ * ((((2 : K)) / (c₂)))]⟩) ⟨5, 1, [(1 : K)]⟩ ∧
    JPDivOK ⟨5, 0, [-((c₁) * ((((2 : K)) / (c₂))))]⟩ (xtAddJ (.XL) (xtAddJ (.XE (.TE 0)) ⟨5, 0, [1]⟩ ⟨5, 0, [c₂ * ((((2 : K)) / (c₂)))]⟩) ⟨5, 1, [(1 : K)]⟩) ⟨4, 0, [(((-(2 : K) * c₁)) / ((3 : K) * c₂))]⟩ ∧
    JPDivOK (jpMul ⟨5, 1, [(1 : K)]⟩ ⟨4, 0, [(((-(2 : K) * c₁)) / ((3 : K) * c₂))]⟩) ⟨5, 0, [(((2 : K)) / (c₂))]⟩ ⟨4, 1, [(((-c₁)) / ((3 : K)))]⟩ := by
  try generalize h__d5 : (((6 : K) * c₁ * (c₂ * c₂) * (s * s) * ((v₂ : K) * (v₂ : K))) + ((12 : K) * c₁ * (c₂ * c₂) * (s * s) * (v₂ : K)) + ((6 : K) * c₁ * (c₂ * c₂) * (s * s)) - (1 : K)) = d__5 at *
  try generalize h__d3 : (((3 : K) * c₁ * (c₂ * c₂) * (s * s) * ((v₂ : K) * (v₂ : K))) + ((6 : K) * c₁ * (c₂ * c₂) * (s * s) * (v₂ : K)) + ((3 : K) * c₁ * (c₂ * c₂) * (s * s)) - (2 : K)) = d__3 at *
  try generalize h__d4 : (((4 : K) * c₁ * (c₂ * c₂) * (s * s) * ((v₂ : K) * (v₂ : K))) + ((8 : K) * c₁ * (c₂ * c₂) * (s * s) * (v₂ : K)) + ((4 : K) * c₁ * (c₂ * c₂) * (s * s)) + (1 : K)) = d__4 at *
  try generalize h__d7 : ((c₁ * (c₂ * c₂) * (s * s) * ((v₂ : K) * (v₂ : K))) + ((2 : K) * c₁ * (c₂ * c₂) * (s * s) * (v₂ : K)) + (c₁ * (c₂ * c₂) * (s * s)) + (1 : K)) = d__7 at *
  try generalize h__d2 : (((12 : K) * s) + (1 : K)) = d__2 at *
  try generalize h__d6 : (((9 : K) * s) - (2 : K)) = d__6 at *
  try generalize h__d1 : ((v₂ : K) + (1 : K)) = d__1 at *
  refine ⟨⟨by b1_om, by b1_om, by b1_om, by b1_zto, by b1_nz_goal (by norm_num : (3 : K) ≠ 0)⟩, (by b1_om),
    ⟨by b1_om, by b1_nz_goal (by norm_num : (3 : K) ≠ 0), by b1_om, by b1_om, by b1_eq⟩,
    ⟨by b1_om, by b1_nz_goal (div_ne_zero ((by norm_num : (2 : K) ≠ 0)) (hc2)), by b1_om, by b1_om, by b1_eq⟩⟩

set_option linter.unusedVariables false in
private theorem cHD1_eq2_M2_cond {K : Type u} [Field K] [CharZero K]
    (v₁ v₂ v₃ : ℤ) {c₁ c₂ s : K}
    (hc1 : c₁ ≠ 0) (hc2 : c₂ ≠ 0) (hs : s ≠ 0)
    (hv1 : v₁ = -1)
    (hv2 : 0 ≤ v₂)
    (hv3 : v₃ = 2 * v₂ + 2)
    (hv_nz1 : ((v₂ : K) + (1 : K)) ≠ 0)
    (hs_nz1 : (((12 : K) * s) + (1 : K)) ≠ 0)
    (hs_nz2 : (((3 : K) * c₁ * (c₂ * c₂) * (s * s) * ((v₂ : K) * (v₂ : K))) + ((6 : K) * c₁ * (c₂ * c₂) * (s * s) * (v₂ : K)) + ((3 : K) * c₁ * (c₂ * c₂) * (s * s)) - (2 : K)) ≠ 0)
    (hs_nz3 : (((4 : K) * c₁ * (c₂ * c₂) * (s * s) * ((v₂ : K) * (v₂ : K))) + ((8 : K) * c₁ * (c₂ * c₂) * (s * s) * (v₂ : K)) + ((4 : K) * c₁ * (c₂ * c₂) * (s * s)) + (1 : K)) ≠ 0)
    (hs_nz4 : (((6 : K) * c₁ * (c₂ * c₂) * (s * s) * ((v₂ : K) * (v₂ : K))) + ((12 : K) * c₁ * (c₂ * c₂) * (s * s) * (v₂ : K)) + ((6 : K) * c₁ * (c₂ * c₂) * (s * s)) - (1 : K)) ≠ 0)
    (hs_nz5 : (((9 : K) * s) - (2 : K)) ≠ 0)
    (hs_nz6 : ((c₁ * (c₂ * c₂) * (s * s) * ((v₂ : K) * (v₂ : K))) + ((2 : K) * c₁ * (c₂ * c₂) * (s * s) * (v₂ : K)) + (c₁ * (c₂ * c₂) * (s * s)) + (1 : K)) ≠ 0) :
    XTCondQ (.XE (.TE 0)) 0 ((v₂) * 1 + (-v₂)) ⟨5, 0, [1]⟩ ⟨5, 0, [c₂ * ((((1 : K)) / (c₂)))]⟩ ∧
    XTCondQ (.XL) (match (.XE (.TE 0) : XTMode) with | .XL => 0 | .XR => (v₂) * 1 + (-v₂) | .XE _ => 0) ((2 * v₂ + 2) * 1 + (-v₁ - 1))
      (xtAddJ (.XE (.TE 0)) ⟨5, 0, [1]⟩ ⟨5, 0, [c₂ * ((((1 : K)) / (c₂)))]⟩) ⟨5, 1, [(2 : K)]⟩ ∧
    JPDivOK ⟨5, 0, [-((c₁) * ((((1 : K)) / (c₂))))]⟩ (xtAddJ (.XL) (xtAddJ (.XE (.TE 0)) ⟨5, 0, [1]⟩ ⟨5, 0, [c₂ * ((((1 : K)) / (c₂)))]⟩) ⟨5, 1, [(2 : K)]⟩) ⟨4, 0, [(((-c₁)) / ((2 : K) * c₂))]⟩ ∧
    JPDivOK (jpMul ⟨5, 1, [(2 : K)]⟩ ⟨4, 0, [(((-c₁)) / ((2 : K) * c₂))]⟩) ⟨5, 0, [(((1 : K)) / (c₂))]⟩ ⟨4, 1, [(-c₁)]⟩ := by
  try generalize h__d5 : (((6 : K) * c₁ * (c₂ * c₂) * (s * s) * ((v₂ : K) * (v₂ : K))) + ((12 : K) * c₁ * (c₂ * c₂) * (s * s) * (v₂ : K)) + ((6 : K) * c₁ * (c₂ * c₂) * (s * s)) - (1 : K)) = d__5 at *
  try generalize h__d3 : (((3 : K) * c₁ * (c₂ * c₂) * (s * s) * ((v₂ : K) * (v₂ : K))) + ((6 : K) * c₁ * (c₂ * c₂) * (s * s) * (v₂ : K)) + ((3 : K) * c₁ * (c₂ * c₂) * (s * s)) - (2 : K)) = d__3 at *
  try generalize h__d4 : (((4 : K) * c₁ * (c₂ * c₂) * (s * s) * ((v₂ : K) * (v₂ : K))) + ((8 : K) * c₁ * (c₂ * c₂) * (s * s) * (v₂ : K)) + ((4 : K) * c₁ * (c₂ * c₂) * (s * s)) + (1 : K)) = d__4 at *
  try generalize h__d7 : ((c₁ * (c₂ * c₂) * (s * s) * ((v₂ : K) * (v₂ : K))) + ((2 : K) * c₁ * (c₂ * c₂) * (s * s) * (v₂ : K)) + (c₁ * (c₂ * c₂) * (s * s)) + (1 : K)) = d__7 at *
  try generalize h__d2 : (((12 : K) * s) + (1 : K)) = d__2 at *
  try generalize h__d6 : (((9 : K) * s) - (2 : K)) = d__6 at *
  try generalize h__d1 : ((v₂ : K) + (1 : K)) = d__1 at *
  refine ⟨⟨by b1_om, by b1_om, by b1_om, by b1_zto, by b1_nz_goal (by norm_num : (2 : K) ≠ 0)⟩, (by b1_om),
    ⟨by b1_om, by b1_nz_goal (by norm_num : (2 : K) ≠ 0), by b1_om, by b1_om, by b1_eq⟩,
    ⟨by b1_om, by b1_nz_goal (div_ne_zero ((by norm_num : (1 : K) ≠ 0)) (hc2)), by b1_om, by b1_om, by b1_eq⟩⟩

set_option linter.unusedVariables false in
private theorem cHD1_eq2_M3_cond {K : Type u} [Field K] [CharZero K]
    (v₁ v₂ v₃ : ℤ) {c₁ c₂ s : K}
    (hc1 : c₁ ≠ 0) (hc2 : c₂ ≠ 0) (hs : s ≠ 0)
    (hv1 : v₁ = -1)
    (hv2 : 0 ≤ v₂)
    (hv3 : v₃ = 2 * v₂ + 2)
    (hv_nz1 : ((v₂ : K) + (1 : K)) ≠ 0)
    (hs_nz1 : (((12 : K) * s) + (1 : K)) ≠ 0)
    (hs_nz2 : (((3 : K) * c₁ * (c₂ * c₂) * (s * s) * ((v₂ : K) * (v₂ : K))) + ((6 : K) * c₁ * (c₂ * c₂) * (s * s) * (v₂ : K)) + ((3 : K) * c₁ * (c₂ * c₂) * (s * s)) - (2 : K)) ≠ 0)
    (hs_nz3 : (((4 : K) * c₁ * (c₂ * c₂) * (s * s) * ((v₂ : K) * (v₂ : K))) + ((8 : K) * c₁ * (c₂ * c₂) * (s * s) * (v₂ : K)) + ((4 : K) * c₁ * (c₂ * c₂) * (s * s)) + (1 : K)) ≠ 0)
    (hs_nz4 : (((6 : K) * c₁ * (c₂ * c₂) * (s * s) * ((v₂ : K) * (v₂ : K))) + ((12 : K) * c₁ * (c₂ * c₂) * (s * s) * (v₂ : K)) + ((6 : K) * c₁ * (c₂ * c₂) * (s * s)) - (1 : K)) ≠ 0)
    (hs_nz5 : (((9 : K) * s) - (2 : K)) ≠ 0)
    (hs_nz6 : ((c₁ * (c₂ * c₂) * (s * s) * ((v₂ : K) * (v₂ : K))) + ((2 : K) * c₁ * (c₂ * c₂) * (s * s) * (v₂ : K)) + (c₁ * (c₂ * c₂) * (s * s)) + (1 : K)) ≠ 0) :
    XTCondQ (.XE (.TE 0)) 0 ((v₂) * 1 + (-v₂)) ⟨5, 0, [1]⟩ ⟨5, 0, [c₂ * ((((3 : K)) / (c₂)))]⟩ ∧
    XTCondQ (.XL) (match (.XE (.TE 0) : XTMode) with | .XL => 0 | .XR => (v₂) * 1 + (-v₂) | .XE _ => 0) ((2 * v₂ + 2) * 1 + (-v₁ - 1))
      (xtAddJ (.XE (.TE 0)) ⟨5, 0, [1]⟩ ⟨5, 0, [c₂ * ((((3 : K)) / (c₂)))]⟩) ⟨5, 1, [(1 : K)]⟩ ∧
    JPDivOK ⟨5, 0, [-((c₁) * ((((3 : K)) / (c₂))))]⟩ (xtAddJ (.XL) (xtAddJ (.XE (.TE 0)) ⟨5, 0, [1]⟩ ⟨5, 0, [c₂ * ((((3 : K)) / (c₂)))]⟩) ⟨5, 1, [(1 : K)]⟩) ⟨4, 0, [(((-(3 : K) * c₁)) / ((4 : K) * c₂))]⟩ ∧
    JPDivOK (jpMul ⟨5, 1, [(1 : K)]⟩ ⟨4, 0, [(((-(3 : K) * c₁)) / ((4 : K) * c₂))]⟩) ⟨5, 0, [(((3 : K)) / (c₂))]⟩ ⟨4, 1, [(((-c₁)) / ((4 : K)))]⟩ := by
  try generalize h__d5 : (((6 : K) * c₁ * (c₂ * c₂) * (s * s) * ((v₂ : K) * (v₂ : K))) + ((12 : K) * c₁ * (c₂ * c₂) * (s * s) * (v₂ : K)) + ((6 : K) * c₁ * (c₂ * c₂) * (s * s)) - (1 : K)) = d__5 at *
  try generalize h__d3 : (((3 : K) * c₁ * (c₂ * c₂) * (s * s) * ((v₂ : K) * (v₂ : K))) + ((6 : K) * c₁ * (c₂ * c₂) * (s * s) * (v₂ : K)) + ((3 : K) * c₁ * (c₂ * c₂) * (s * s)) - (2 : K)) = d__3 at *
  try generalize h__d4 : (((4 : K) * c₁ * (c₂ * c₂) * (s * s) * ((v₂ : K) * (v₂ : K))) + ((8 : K) * c₁ * (c₂ * c₂) * (s * s) * (v₂ : K)) + ((4 : K) * c₁ * (c₂ * c₂) * (s * s)) + (1 : K)) = d__4 at *
  try generalize h__d7 : ((c₁ * (c₂ * c₂) * (s * s) * ((v₂ : K) * (v₂ : K))) + ((2 : K) * c₁ * (c₂ * c₂) * (s * s) * (v₂ : K)) + (c₁ * (c₂ * c₂) * (s * s)) + (1 : K)) = d__7 at *
  try generalize h__d2 : (((12 : K) * s) + (1 : K)) = d__2 at *
  try generalize h__d6 : (((9 : K) * s) - (2 : K)) = d__6 at *
  try generalize h__d1 : ((v₂ : K) + (1 : K)) = d__1 at *
  refine ⟨⟨by b1_om, by b1_om, by b1_om, by b1_zto, by b1_nz_goal (by norm_num : (4 : K) ≠ 0)⟩, (by b1_om),
    ⟨by b1_om, by b1_nz_goal (by norm_num : (4 : K) ≠ 0), by b1_om, by b1_om, by b1_eq⟩,
    ⟨by b1_om, by b1_nz_goal (div_ne_zero ((by norm_num : (3 : K) ≠ 0)) (hc2)), by b1_om, by b1_om, by b1_eq⟩⟩

set_option linter.unusedVariables false in
private theorem cHD1_eq2_M4_cond {K : Type u} [Field K] [CharZero K]
    (v₁ v₂ v₃ : ℤ) {c₁ c₂ s : K}
    (hc1 : c₁ ≠ 0) (hc2 : c₂ ≠ 0) (hs : s ≠ 0)
    (hv1 : v₁ = -1)
    (hv2 : 0 ≤ v₂)
    (hv3 : v₃ = 2 * v₂ + 2)
    (hv_nz1 : ((v₂ : K) + (1 : K)) ≠ 0)
    (hs_nz1 : (((12 : K) * s) + (1 : K)) ≠ 0)
    (hs_nz2 : (((3 : K) * c₁ * (c₂ * c₂) * (s * s) * ((v₂ : K) * (v₂ : K))) + ((6 : K) * c₁ * (c₂ * c₂) * (s * s) * (v₂ : K)) + ((3 : K) * c₁ * (c₂ * c₂) * (s * s)) - (2 : K)) ≠ 0)
    (hs_nz3 : (((4 : K) * c₁ * (c₂ * c₂) * (s * s) * ((v₂ : K) * (v₂ : K))) + ((8 : K) * c₁ * (c₂ * c₂) * (s * s) * (v₂ : K)) + ((4 : K) * c₁ * (c₂ * c₂) * (s * s)) + (1 : K)) ≠ 0)
    (hs_nz4 : (((6 : K) * c₁ * (c₂ * c₂) * (s * s) * ((v₂ : K) * (v₂ : K))) + ((12 : K) * c₁ * (c₂ * c₂) * (s * s) * (v₂ : K)) + ((6 : K) * c₁ * (c₂ * c₂) * (s * s)) - (1 : K)) ≠ 0)
    (hs_nz5 : (((9 : K) * s) - (2 : K)) ≠ 0)
    (hs_nz6 : ((c₁ * (c₂ * c₂) * (s * s) * ((v₂ : K) * (v₂ : K))) + ((2 : K) * c₁ * (c₂ * c₂) * (s * s) * (v₂ : K)) + (c₁ * (c₂ * c₂) * (s * s)) + (1 : K)) ≠ 0) :
    XTCondQ (.XE (.TE 0)) 0 ((v₂) * 1 + (-v₂)) ⟨5, 0, [1]⟩ ⟨5, 0, [c₂ * ((((1 : K)) / (c₂)))]⟩ ∧
    XTCondQ (.XL) (match (.XE (.TE 0) : XTMode) with | .XL => 0 | .XR => (v₂) * 1 + (-v₂) | .XE _ => 0) ((2 * v₂ + 2) * 1 + (-v₁ - 1))
      (xtAddJ (.XE (.TE 0)) ⟨5, 0, [1]⟩ ⟨5, 0, [c₂ * ((((1 : K)) / (c₂)))]⟩) ⟨5, 1, [(3 : K)]⟩ ∧
    JPDivOK ⟨5, 0, [-((c₁) * ((((1 : K)) / (c₂))))]⟩ (xtAddJ (.XL) (xtAddJ (.XE (.TE 0)) ⟨5, 0, [1]⟩ ⟨5, 0, [c₂ * ((((1 : K)) / (c₂)))]⟩) ⟨5, 1, [(3 : K)]⟩) ⟨4, 0, [(((-c₁)) / ((2 : K) * c₂))]⟩ ∧
    JPDivOK (jpMul ⟨5, 1, [(3 : K)]⟩ ⟨4, 0, [(((-c₁)) / ((2 : K) * c₂))]⟩) ⟨5, 0, [(((1 : K)) / (c₂))]⟩ ⟨4, 1, [(((-(3 : K) * c₁)) / ((2 : K)))]⟩ := by
  try generalize h__d5 : (((6 : K) * c₁ * (c₂ * c₂) * (s * s) * ((v₂ : K) * (v₂ : K))) + ((12 : K) * c₁ * (c₂ * c₂) * (s * s) * (v₂ : K)) + ((6 : K) * c₁ * (c₂ * c₂) * (s * s)) - (1 : K)) = d__5 at *
  try generalize h__d3 : (((3 : K) * c₁ * (c₂ * c₂) * (s * s) * ((v₂ : K) * (v₂ : K))) + ((6 : K) * c₁ * (c₂ * c₂) * (s * s) * (v₂ : K)) + ((3 : K) * c₁ * (c₂ * c₂) * (s * s)) - (2 : K)) = d__3 at *
  try generalize h__d4 : (((4 : K) * c₁ * (c₂ * c₂) * (s * s) * ((v₂ : K) * (v₂ : K))) + ((8 : K) * c₁ * (c₂ * c₂) * (s * s) * (v₂ : K)) + ((4 : K) * c₁ * (c₂ * c₂) * (s * s)) + (1 : K)) = d__4 at *
  try generalize h__d7 : ((c₁ * (c₂ * c₂) * (s * s) * ((v₂ : K) * (v₂ : K))) + ((2 : K) * c₁ * (c₂ * c₂) * (s * s) * (v₂ : K)) + (c₁ * (c₂ * c₂) * (s * s)) + (1 : K)) = d__7 at *
  try generalize h__d2 : (((12 : K) * s) + (1 : K)) = d__2 at *
  try generalize h__d6 : (((9 : K) * s) - (2 : K)) = d__6 at *
  try generalize h__d1 : ((v₂ : K) + (1 : K)) = d__1 at *
  refine ⟨⟨by b1_om, by b1_om, by b1_om, by b1_zto, by b1_nz_goal (by norm_num : (2 : K) ≠ 0)⟩, (by b1_om),
    ⟨by b1_om, by b1_nz_goal (by norm_num : (2 : K) ≠ 0), by b1_om, by b1_om, by b1_eq⟩,
    ⟨by b1_om, by b1_nz_goal (div_ne_zero ((by norm_num : (1 : K) ≠ 0)) (hc2)), by b1_om, by b1_om, by b1_eq⟩⟩

set_option linter.unusedVariables false in
private theorem cHD1_eq2_M5_cond {K : Type u} [Field K] [CharZero K]
    (v₁ v₂ v₃ : ℤ) {c₁ c₂ s : K}
    (hc1 : c₁ ≠ 0) (hc2 : c₂ ≠ 0) (hs : s ≠ 0)
    (hv1 : v₁ = -1)
    (hv2 : 0 ≤ v₂)
    (hv3 : v₃ = 2 * v₂ + 2)
    (hv_nz1 : ((v₂ : K) + (1 : K)) ≠ 0)
    (hs_nz1 : (((12 : K) * s) + (1 : K)) ≠ 0)
    (hs_nz2 : (((3 : K) * c₁ * (c₂ * c₂) * (s * s) * ((v₂ : K) * (v₂ : K))) + ((6 : K) * c₁ * (c₂ * c₂) * (s * s) * (v₂ : K)) + ((3 : K) * c₁ * (c₂ * c₂) * (s * s)) - (2 : K)) ≠ 0)
    (hs_nz3 : (((4 : K) * c₁ * (c₂ * c₂) * (s * s) * ((v₂ : K) * (v₂ : K))) + ((8 : K) * c₁ * (c₂ * c₂) * (s * s) * (v₂ : K)) + ((4 : K) * c₁ * (c₂ * c₂) * (s * s)) + (1 : K)) ≠ 0)
    (hs_nz4 : (((6 : K) * c₁ * (c₂ * c₂) * (s * s) * ((v₂ : K) * (v₂ : K))) + ((12 : K) * c₁ * (c₂ * c₂) * (s * s) * (v₂ : K)) + ((6 : K) * c₁ * (c₂ * c₂) * (s * s)) - (1 : K)) ≠ 0)
    (hs_nz5 : (((9 : K) * s) - (2 : K)) ≠ 0)
    (hs_nz6 : ((c₁ * (c₂ * c₂) * (s * s) * ((v₂ : K) * (v₂ : K))) + ((2 : K) * c₁ * (c₂ * c₂) * (s * s) * (v₂ : K)) + (c₁ * (c₂ * c₂) * (s * s)) + (1 : K)) ≠ 0) :
    XTCondQ (.XE (.TE 0)) 0 ((v₂) * 1 + (-v₂)) ⟨5, 0, [1]⟩ ⟨5, 0, [c₂ * ((((2 : K)) / (c₂)))]⟩ ∧
    XTCondQ (.XL) (match (.XE (.TE 0) : XTMode) with | .XL => 0 | .XR => (v₂) * 1 + (-v₂) | .XE _ => 0) ((2 * v₂ + 2) * 1 + (-v₁ - 1))
      (xtAddJ (.XE (.TE 0)) ⟨5, 0, [1]⟩ ⟨5, 0, [c₂ * ((((2 : K)) / (c₂)))]⟩) ⟨5, 1, [(3 : K)]⟩ ∧
    JPDivOK ⟨5, 0, [-((c₁) * ((((2 : K)) / (c₂))))]⟩ (xtAddJ (.XL) (xtAddJ (.XE (.TE 0)) ⟨5, 0, [1]⟩ ⟨5, 0, [c₂ * ((((2 : K)) / (c₂)))]⟩) ⟨5, 1, [(3 : K)]⟩) ⟨4, 0, [(((-(2 : K) * c₁)) / ((3 : K) * c₂))]⟩ ∧
    JPDivOK (jpMul ⟨5, 1, [(3 : K)]⟩ ⟨4, 0, [(((-(2 : K) * c₁)) / ((3 : K) * c₂))]⟩) ⟨5, 0, [(((2 : K)) / (c₂))]⟩ ⟨4, 1, [(-c₁)]⟩ := by
  try generalize h__d5 : (((6 : K) * c₁ * (c₂ * c₂) * (s * s) * ((v₂ : K) * (v₂ : K))) + ((12 : K) * c₁ * (c₂ * c₂) * (s * s) * (v₂ : K)) + ((6 : K) * c₁ * (c₂ * c₂) * (s * s)) - (1 : K)) = d__5 at *
  try generalize h__d3 : (((3 : K) * c₁ * (c₂ * c₂) * (s * s) * ((v₂ : K) * (v₂ : K))) + ((6 : K) * c₁ * (c₂ * c₂) * (s * s) * (v₂ : K)) + ((3 : K) * c₁ * (c₂ * c₂) * (s * s)) - (2 : K)) = d__3 at *
  try generalize h__d4 : (((4 : K) * c₁ * (c₂ * c₂) * (s * s) * ((v₂ : K) * (v₂ : K))) + ((8 : K) * c₁ * (c₂ * c₂) * (s * s) * (v₂ : K)) + ((4 : K) * c₁ * (c₂ * c₂) * (s * s)) + (1 : K)) = d__4 at *
  try generalize h__d7 : ((c₁ * (c₂ * c₂) * (s * s) * ((v₂ : K) * (v₂ : K))) + ((2 : K) * c₁ * (c₂ * c₂) * (s * s) * (v₂ : K)) + (c₁ * (c₂ * c₂) * (s * s)) + (1 : K)) = d__7 at *
  try generalize h__d2 : (((12 : K) * s) + (1 : K)) = d__2 at *
  try generalize h__d6 : (((9 : K) * s) - (2 : K)) = d__6 at *
  try generalize h__d1 : ((v₂ : K) + (1 : K)) = d__1 at *
  refine ⟨⟨by b1_om, by b1_om, by b1_om, by b1_zto, by b1_nz_goal (by norm_num : (3 : K) ≠ 0)⟩, (by b1_om),
    ⟨by b1_om, by b1_nz_goal (by norm_num : (3 : K) ≠ 0), by b1_om, by b1_om, by b1_eq⟩,
    ⟨by b1_om, by b1_nz_goal (div_ne_zero ((by norm_num : (2 : K) ≠ 0)) (hc2)), by b1_om, by b1_om, by b1_eq⟩⟩

set_option linter.unusedVariables false in
set_option maxHeartbeats 2400000 in
private theorem cHD1_eq2_L0_cond {K : Type u} [Field K] [CharZero K]
    (v₁ v₂ v₃ : ℤ) {c₁ c₂ s : K}
    (hc1 : c₁ ≠ 0) (hc2 : c₂ ≠ 0) (hs : s ≠ 0)
    (hv1 : v₁ = -1)
    (hv2 : 0 ≤ v₂)
    (hv3 : v₃ = 2 * v₂ + 2)
    (hv_nz1 : ((v₂ : K) + (1 : K)) ≠ 0)
    (hs_nz1 : (((12 : K) * s) + (1 : K)) ≠ 0)
    (hs_nz2 : (((3 : K) * c₁ * (c₂ * c₂) * (s * s) * ((v₂ : K) * (v₂ : K))) + ((6 : K) * c₁ * (c₂ * c₂) * (s * s) * (v₂ : K)) + ((3 : K) * c₁ * (c₂ * c₂) * (s * s)) - (2 : K)) ≠ 0)
    (hs_nz3 : (((4 : K) * c₁ * (c₂ * c₂) * (s * s) * ((v₂ : K) * (v₂ : K))) + ((8 : K) * c₁ * (c₂ * c₂) * (s * s) * (v₂ : K)) + ((4 : K) * c₁ * (c₂ * c₂) * (s * s)) + (1 : K)) ≠ 0)
    (hs_nz4 : (((6 : K) * c₁ * (c₂ * c₂) * (s * s) * ((v₂ : K) * (v₂ : K))) + ((12 : K) * c₁ * (c₂ * c₂) * (s * s) * (v₂ : K)) + ((6 : K) * c₁ * (c₂ * c₂) * (s * s)) - (1 : K)) ≠ 0)
    (hs_nz5 : (((9 : K) * s) - (2 : K)) ≠ 0)
    (hs_nz6 : ((c₁ * (c₂ * c₂) * (s * s) * ((v₂ : K) * (v₂ : K))) + ((2 : K) * c₁ * (c₂ * c₂) * (s * s) * (v₂ : K)) + (c₁ * (c₂ * c₂) * (s * s)) + (1 : K)) ≠ 0) :
    B1StepStgCond ⟨.XE (.TL), .XR, .XE (.TL), .XL, .XL, .XE (.TR), .XL, .XL, .XR, .XE (.TE 0), .XE (.TE 2), .XL, .XR, .XL, .XL, .XL⟩ (-1) (v₂) (2 * v₂ + 2) (c₁) c₂
      ⟨(-v₁ - 1), (-v₁ - 1), (-v₂), (-v₂ - 1)⟩ ⟨(-v₁ - 1), (-v₁ - 1), (-v₂), (-v₂ - 1)⟩ ⟨(-v₁ - 1), (-v₁ - 1), (-v₂), (-v₂ - 1)⟩
      ⟨⟨5, 1, [s]⟩, ⟨3, 1, [(((-c₁ * s)) / ((2 : K)))]⟩, ⟨5, 0, [(((1 : K)) / (c₂))]⟩, ⟨4, 0, [(((-c₁)) / ((2 : K) * c₂))]⟩⟩
      ⟨⟨5, 1, [(1 : K)]⟩, ⟨4, 1, [(((-c₁)) / ((3 : K)))]⟩, ⟨5, 0, [(((2 : K)) / (c₂))]⟩, ⟨4, 0, [(((-(2 : K) * c₁)) / ((3 : K) * c₂))]⟩⟩
      ⟨⟨5, 1, [(2 : K)]⟩, ⟨4, 1, [(-c₁)]⟩, ⟨5, 0, [(((1 : K)) / (c₂))]⟩, ⟨4, 0, [(((-c₁)) / ((2 : K) * c₂))]⟩⟩
      ⟨(-2 * v₁ + v₃ - 2), (-2 * v₁ + v₃ - 2), (-v₁ - v₂ + v₃ - 1), (-v₁ - v₂ + v₃ - 2)⟩ ⟨(-v₃), (v₂ - v₃ + 1), (-v₁ - 2 * v₂ - 2), (-v₂ - 1)⟩ ⟨(-v₃), (-v₃), (-v₂), (-v₂ - 1)⟩
      ⟨⟨4, 1, [(((-c₁ * s)) / ((2 : K) * c₂))]⟩,
       ⟨4, 1, [(((-(2 : K) * c₁)) / ((3 : K) * c₂))]⟩,
       ⟨4, 1, [(((-c₁)) / (c₂))]⟩,
       ⟨2, 2, [s]⟩,
       ⟨2, 1, [(((2 : K)) / (c₂)), (((-(2 : K) * c₁ * s)) / (c₂))]⟩,
       ⟨4, 1, [(((-c₁ * s)) / (c₂ * c₂))]⟩,
       ⟨4, 0, [(((-c₁)) / ((2 : K) * c₂ * c₂)), (((c₁ * c₁ * s)) / ((2 : K) * c₂ * c₂))]⟩,
       ⟨4, 0, [(((c₁ * c₁)) / ((3 : K) * c₂ * c₂))]⟩,
       ⟨4, 3, [(((-c₁ * s)) / (c₂))]⟩,
       ⟨2, 1, [(((-c₁ * c₁ * c₁)) / ((3 : K) * c₂ * c₂ * c₂))]⟩,
       ⟨2, 2, [(((-c₁ * c₁ * c₁ * s)) / ((6 : K) * c₂ * c₂))]⟩,
       ⟨4, 3, [((((2 : K) * c₁ * c₁ * s)) / ((3 : K) * c₂))]⟩,
       ⟨4, 2, [(((-c₁ * c₁)) / ((3 : K) * c₂)), (((-c₁ * c₁ * c₁ * s)) / ((3 : K) * c₂))]⟩,
       ⟨4, 3, [(((-c₁ * c₁ * c₁ * s)) / ((3 : K) * c₂ * c₂ * c₂))]⟩,
       ⟨2, 2, [(((-c₁ * s)) / ((2 : K)))]⟩,
       ⟨2, 1, [(((-c₁)) / (c₂))]⟩,
       ⟨4, -1, [(((-c₂ * c₂)) / (c₁ * s)), (-c₂ * c₂)]⟩,
       ⟨4, 0, [(((-(2 : K) * c₁)) / ((3 : K)))]⟩,
       ⟨2, 0, [(1 : K), (-c₁ * s)]⟩,
       ⟨4, 0, [(1 : K), (c₁ * s)]⟩,
       ⟨4, 0, [(1 : K), (-c₁ * s)]⟩,
       ⟨2, 0, [c₁, (c₁ * c₁ * s)]⟩,
       ⟨1, 0, [c₂]⟩,
       ⟨1, 0, [(1 : K)]⟩,
       ⟨4, 0, [c₁, (-c₁ * c₁ * s), (c₁ * c₁ * c₁ * s * s), (-c₁ * c₁ * c₁ * c₁ * s * s * s)]⟩,
       ⟨4, 0, [c₂, ((v₂ : K) * c₁ * c₂ * s), ((((v₂ : K) * (v₂ : K) * c₁ * c₁ * c₂ * s * s - (v₂ : K) * c₁ * c₁ * c₂ * s * s)) / ((2 : K))), ((((v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂ * s * s * s - (3 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂ * s * s * s + (2 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂ * s * s * s)) / ((6 : K)))]⟩,
       ⟨1, 0, [(1 : K)]⟩,
       ⟨4, 0, [c₁, (c₁ * c₁ * s), (c₁ * c₁ * c₁ * s * s), (c₁ * c₁ * c₁ * c₁ * s * s * s)]⟩,
       ⟨4, 0, [c₂, (-(v₂ : K) * c₁ * c₂ * s), ((((v₂ : K) * (v₂ : K) * c₁ * c₁ * c₂ * s * s - (v₂ : K) * c₁ * c₁ * c₂ * s * s)) / ((2 : K))), (((-(v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂ * s * s * s + (3 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂ * s * s * s - (2 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂ * s * s * s)) / ((6 : K)))]⟩,
       ⟨2, 0, [(1 : K), (-(2 : K) * (v₂ : K) * c₁ * s - (2 : K) * c₁ * s)]⟩,
       ⟨2, 1, [((((2 : K) * c₁)) / (c₂))]⟩,
       ⟨1, 1, [(2 : K)]⟩,
       ⟨1, 2, [((((2 : K) * c₁)) / (c₂))]⟩,
       ⟨4, 1, [(((-c₁ * c₁ * s)) / (c₂ * c₂)), (((c₁ * c₁ * c₁ * s * s)) / (c₂ * c₂)), (((-c₁ * c₁ * c₁ * c₁ * s * s * s)) / (c₂ * c₂)), (((c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s)) / (c₂ * c₂))]⟩,
       ⟨4, 1, [(((-c₁ * s)) / (c₂)), (((-(v₂ : K) * c₁ * c₁ * s * s)) / (c₂)), (((-(v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * s * s * s + (v₂ : K) * c₁ * c₁ * c₁ * s * s * s)) / ((2 : K) * c₂)), (((-(v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s * s * s * s + (3 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s * s * s * s - (2 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s * s * s * s)) / ((6 : K) * c₂))]⟩,
       ⟨2, 0, [(((c₁ * c₁)) / ((3 : K) * c₂ * c₂)), (((-(2 : K) * (v₂ : K) * c₁ * c₁ * c₁ * s - (2 : K) * c₁ * c₁ * c₁ * s)) / ((3 : K) * c₂ * c₂))]⟩,
       ⟨4, 0, [(((-c₁ * c₁ * c₁)) / ((6 : K) * c₂ * c₂ * c₂)), ((((v₂ : K) * c₁ * c₁ * c₁ * c₁ * s + c₁ * c₁ * c₁ * c₁ * s)) / ((6 : K) * c₂ * c₂ * c₂)), (((-(v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s)) / ((12 : K) * c₂ * c₂ * c₂)), ((((v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s - (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s)) / ((36 : K) * c₂ * c₂ * c₂))]⟩,
       ⟨4, 0, [(((-c₁ * c₁)) / ((6 : K) * c₂ * c₂))]⟩,
       ⟨2, 3, [((((v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s + c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s)) / ((6 : K) * c₂ * c₂ * c₂ * c₂)), (((-(v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s - c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s)) / ((6 : K) * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨2, 2, [(((c₁ * c₁ * c₁ * c₁ * c₁ * s)) / ((3 : K) * c₂ * c₂ * c₂ * c₂ * c₂)), (((-(2 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (3 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s)) / ((3 : K) * c₂ * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨2, 4, [(((-(v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s - c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s)) / ((3 : K) * c₂ * c₂ * c₂ * c₂ * c₂)), ((((v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s + c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s)) / ((3 : K) * c₂ * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨2, 4, [(((-(v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s - c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s)) / ((6 : K) * c₂ * c₂ * c₂ * c₂ * c₂)), ((((v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s + c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s)) / ((6 : K) * c₂ * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 2, [(((c₁ * c₁ * c₁ * c₁ * s)) / ((3 : K) * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 2, [(((c₁ * c₁ * c₁ * c₁ * s)) / ((3 : K) * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨2, 2, [((v₂ : K) * c₁ * c₁ * s * s + c₁ * c₁ * s * s), ((2 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * s * s * s + (4 : K) * (v₂ : K) * c₁ * c₁ * c₁ * s * s * s + (2 : K) * c₁ * c₁ * c₁ * s * s * s)]⟩,
       ⟨2, 2, [((((v₂ : K) * c₁ * c₁ * s * s + c₁ * c₁ * s * s)) / ((2 : K))), ((v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * s * s * s + (2 : K) * (v₂ : K) * c₁ * c₁ * c₁ * s * s * s + c₁ * c₁ * c₁ * s * s * s)]⟩,
       ⟨1, 0, [(((-c₂)) / (c₁))]⟩,
       ⟨2, -2, [(((1 : K)) / (((v₂ : K) + (1 : K)) * c₁ * c₁ * s * s)), (((-(2 : K))) / (c₁ * s))]⟩,
       ⟨2, -2, [(((2 : K)) / (((v₂ : K) + (1 : K)) * c₁ * c₁ * s * s)), (((-(4 : K))) / (c₁ * s))]⟩,
       ⟨1, 0, [(((-c₁)) / (c₂))]⟩,
       ⟨⟨2, 0, [(((1 : K)) / (s * ((v₂ : K) + (1 : K)) * c₁ * c₁)), (((-(2 : K))) / (c₁))]⟩, ⟨2, 0, [(((-(1 : K))) / (c₁ * s * ((v₂ : K) + (1 : K)))), (2 : K)]⟩, ⟨2, -1, [(((2 : K)) / (c₂ * ((v₂ : K) + (1 : K)) * c₁ * c₁ * s * s)), (((-(4 : K) * (v₂ : K) - (6 : K))) / (c₁ * c₂ * s * ((v₂ : K) + (1 : K))))]⟩, ⟨2, -1, [(((-(2 : K))) / (c₁ * c₂ * ((v₂ : K) + (1 : K)) * s * s)), (((4 : K)) / (c₂ * s))]⟩⟩,
       ⟨⟨1, 2, [((v₂ : K) * c₁ * c₁ * s * s + c₁ * c₁ * s * s)]⟩, ⟨1, 1, [((v₂ : K) * c₁ * c₁ * c₂ * s + c₁ * c₁ * c₂ * s)]⟩, ⟨1, 1, [(((-c₁ * s)) / (c₂ * c₂))]⟩, ⟨1, 0, [(((-c₁)) / (c₂))]⟩⟩,
       ⟨⟨1, 2, [((((v₂ : K) * c₁ * c₁ * s * s + c₁ * c₁ * s * s)) / ((2 : K)))]⟩, ⟨1, 2, [(((-(v₂ : K) * c₁ * c₁ * c₁ * s * s - c₁ * c₁ * c₁ * s * s)) / ((3 : K)))]⟩, ⟨1, 0, [(((1 : K)) / ((2 : K) * c₂))]⟩, ⟨1, 0, [(((-c₁)) / ((3 : K) * c₂))]⟩⟩⟩ := by
  dsimp (config := { zeta := true, beta := true, iota := true, proj := true }) only [B1StepStgCond]
  subst hv1
  try generalize h__d5 : (((6 : K) * c₁ * (c₂ * c₂) * (s * s) * ((v₂ : K) * (v₂ : K))) + ((12 : K) * c₁ * (c₂ * c₂) * (s * s) * (v₂ : K)) + ((6 : K) * c₁ * (c₂ * c₂) * (s * s)) - (1 : K)) = d__5 at *
  try generalize h__d3 : (((3 : K) * c₁ * (c₂ * c₂) * (s * s) * ((v₂ : K) * (v₂ : K))) + ((6 : K) * c₁ * (c₂ * c₂) * (s * s) * (v₂ : K)) + ((3 : K) * c₁ * (c₂ * c₂) * (s * s)) - (2 : K)) = d__3 at *
  try generalize h__d4 : (((4 : K) * c₁ * (c₂ * c₂) * (s * s) * ((v₂ : K) * (v₂ : K))) + ((8 : K) * c₁ * (c₂ * c₂) * (s * s) * (v₂ : K)) + ((4 : K) * c₁ * (c₂ * c₂) * (s * s)) + (1 : K)) = d__4 at *
  try generalize h__d7 : ((c₁ * (c₂ * c₂) * (s * s) * ((v₂ : K) * (v₂ : K))) + ((2 : K) * c₁ * (c₂ * c₂) * (s * s) * (v₂ : K)) + (c₁ * (c₂ * c₂) * (s * s)) + (1 : K)) = d__7 at *
  try generalize h__d2 : (((12 : K) * s) + (1 : K)) = d__2 at *
  try generalize h__d6 : (((9 : K) * s) - (2 : K)) = d__6 at *
  try generalize h__d1 : ((v₂ : K) + (1 : K)) = d__1 at *
  refine ⟨⟨by b1_om, by b1_om, by b1_om, by b1_om, by b1_om, by b1_om,
      by b1_om, by b1_om, by b1_om, by b1_om, by b1_om, by b1_om, by b1_om, by b1_om,
      by b1_om, by b1_om, by b1_om, by b1_om⟩,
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
      ⟨by b1_om, by b1_om, by b1_om, by b1_zto, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hv_nz1) hs) hs) hs) hc1) hc1) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (6 : K) ≠ 0)) hc2) hc2) hc2) hc2))⟩, by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp⟩,
     ⟨⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-1 : K) ≠ 0)) hs) hc1) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (3 : K) ≠ 0)) hc2) hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-1 : K) ≠ 0)) hs) hc1) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (3 : K) ≠ 0)) hc2) hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-1 : K) ≠ 0)) hs) hc1) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (3 : K) ≠ 0)) hc2) hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hv_nz1) hc1) hc1) hs) hs, by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hv_nz1) hc1) hc1) hs) hs) ((by norm_num : (2 : K) ≠ 0))), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero ((by norm_num : (-1 : K) ≠ 0)) hc2) (hc1)), by b1_om, by b1_om, by b1_eq⟩,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp⟩⟩

set_option linter.unusedVariables false in
set_option maxHeartbeats 2400000 in
private theorem cHD1_eq2_L1_cond {K : Type u} [Field K] [CharZero K]
    (v₁ v₂ v₃ : ℤ) {c₁ c₂ s : K}
    (hc1 : c₁ ≠ 0) (hc2 : c₂ ≠ 0) (hs : s ≠ 0)
    (hv1 : v₁ = -1)
    (hv2 : 0 ≤ v₂)
    (hv3 : v₃ = 2 * v₂ + 2)
    (hv_nz1 : ((v₂ : K) + (1 : K)) ≠ 0)
    (hs_nz1 : (((12 : K) * s) + (1 : K)) ≠ 0)
    (hs_nz2 : (((3 : K) * c₁ * (c₂ * c₂) * (s * s) * ((v₂ : K) * (v₂ : K))) + ((6 : K) * c₁ * (c₂ * c₂) * (s * s) * (v₂ : K)) + ((3 : K) * c₁ * (c₂ * c₂) * (s * s)) - (2 : K)) ≠ 0)
    (hs_nz3 : (((4 : K) * c₁ * (c₂ * c₂) * (s * s) * ((v₂ : K) * (v₂ : K))) + ((8 : K) * c₁ * (c₂ * c₂) * (s * s) * (v₂ : K)) + ((4 : K) * c₁ * (c₂ * c₂) * (s * s)) + (1 : K)) ≠ 0)
    (hs_nz4 : (((6 : K) * c₁ * (c₂ * c₂) * (s * s) * ((v₂ : K) * (v₂ : K))) + ((12 : K) * c₁ * (c₂ * c₂) * (s * s) * (v₂ : K)) + ((6 : K) * c₁ * (c₂ * c₂) * (s * s)) - (1 : K)) ≠ 0)
    (hs_nz5 : (((9 : K) * s) - (2 : K)) ≠ 0)
    (hs_nz6 : ((c₁ * (c₂ * c₂) * (s * s) * ((v₂ : K) * (v₂ : K))) + ((2 : K) * c₁ * (c₂ * c₂) * (s * s) * (v₂ : K)) + (c₁ * (c₂ * c₂) * (s * s)) + (1 : K)) ≠ 0) :
    B1StepStgCond ⟨.XE (.TL), .XR, .XE (.TL), .XL, .XL, .XE (.TR), .XL, .XL, .XL, .XL, .XR, .XL, .XR, .XL, .XE (.TE 1), .XL⟩ (-1) (v₂) (2 * v₂ + 2) (c₁) c₂
      ⟨(-2 * v₁ + v₃ - 2), (-2 * v₁ + v₃ - 2), (-v₁ - v₂ + v₃ - 1), (-v₁ - v₂ + v₃ - 2)⟩ ⟨(-v₁ - 1), (-v₁ - 1), (-v₂), (-v₂ - 1)⟩ ⟨(-v₁ - 1), (-v₁ - 1), (-v₂), (-v₂ - 1)⟩
      ⟨⟨2, 0, [(((1 : K)) / (s * ((v₂ : K) + (1 : K)) * c₁ * c₁)), (((-(2 : K))) / (c₁))]⟩, ⟨2, 0, [(((-(1 : K))) / (c₁ * s * ((v₂ : K) + (1 : K)))), (2 : K)]⟩, ⟨2, -1, [(((2 : K)) / (c₂ * ((v₂ : K) + (1 : K)) * c₁ * c₁ * s * s)), (((-(4 : K) * (v₂ : K) - (6 : K))) / (c₁ * c₂ * s * ((v₂ : K) + (1 : K))))]⟩, ⟨2, -1, [(((-(2 : K))) / (c₁ * c₂ * ((v₂ : K) + (1 : K)) * s * s)), (((4 : K)) / (c₂ * s))]⟩⟩
      ⟨⟨5, 1, [(1 : K)]⟩, ⟨4, 1, [(((-c₁)) / ((4 : K)))]⟩, ⟨5, 0, [(((3 : K)) / (c₂))]⟩, ⟨4, 0, [(((-(3 : K) * c₁)) / ((4 : K) * c₂))]⟩⟩
      ⟨⟨5, 1, [(3 : K)]⟩, ⟨4, 1, [(((-(3 : K) * c₁)) / ((2 : K)))]⟩, ⟨5, 0, [(((1 : K)) / (c₂))]⟩, ⟨4, 0, [(((-c₁)) / ((2 : K) * c₂))]⟩⟩
      ⟨(-3 * v₁ + 2 * v₃ - 3), (-3 * v₁ + 2 * v₃ - 3), (-2 * v₁ - v₂ + 2 * v₃ - 2), (-2 * v₁ - v₂ + 2 * v₃ - 3)⟩ ⟨(-v₃), (-v₁ - v₃ - 1), (-2 * v₁ - 2 * v₂ + v₃ - 3), (-2 * v₁ - 2 * v₂ + v₃ - 4)⟩ ⟨(-v₃), (v₁ - 2 * v₃ + 1), (v₁ + 2), (2 * v₁ - v₃ + 2)⟩
      ⟨⟨2, -1, [(((-(2 : K))) / (c₂ * ((v₂ : K) + (1 : K)) * ((v₂ : K) + (1 : K)) * c₁ * c₁ * c₁ * s * s * s)), (((8 : K)) / (c₂ * ((v₂ : K) + (1 : K)) * c₁ * c₁ * s * s))]⟩,
       ⟨2, 1, [(((-(3 : K) * c₁)) / ((4 : K) * c₂))]⟩,
       ⟨2, 1, [(((-(3 : K) * c₁)) / ((2 : K) * c₂))]⟩,
       ⟨2, 1, [(((1 : K)) / (s * ((v₂ : K) + (1 : K)) * c₁ * c₁)), (((-(2 : K))) / (c₁))]⟩,
       ⟨2, 0, [(((6 : K)) / (c₂ * ((v₂ : K) + (1 : K)) * c₁ * c₁ * s * s)), (((-(24 : K) * (v₂ : K) - (45 : K))) / ((2 : K) * c₁ * c₂ * s * ((v₂ : K) + (1 : K))))]⟩,
       ⟨2, 0, [(((-(3 : K))) / ((2 : K) * c₁ * s * ((v₂ : K) + (1 : K)) * c₂ * c₂)), (((3 : K)) / (c₂ * c₂))]⟩,
       ⟨2, -1, [(((-(2 : K))) / (c₁ * ((v₂ : K) + (1 : K)) * c₂ * c₂ * s * s)), ((((8 : K) * (v₂ : K) + (11 : K))) / ((2 : K) * s * ((v₂ : K) + (1 : K)) * c₂ * c₂))]⟩,
       ⟨2, 0, [((((3 : K) * c₁ * c₁)) / ((8 : K) * c₂ * c₂))]⟩,
       ⟨2, 1, [(((-(6 : K))) / (c₂ * ((v₂ : K) + (1 : K)) * ((v₂ : K) + (1 : K)) * c₁ * c₁ * c₁ * s * s * s)), (((24 : K)) / (c₂ * ((v₂ : K) + (1 : K)) * c₁ * c₁ * s * s))]⟩,
       ⟨2, 0, [(((-(9 : K) * c₁)) / ((4 : K) * ((v₂ : K) + (1 : K)) * s * s * c₂ * c₂ * c₂)), ((((9 : K) * c₁ * c₁)) / ((2 : K) * s * c₂ * c₂ * c₂))]⟩,
       ⟨2, 1, [(((-(3 : K) * c₁)) / ((8 : K) * s * ((v₂ : K) + (1 : K)) * c₂ * c₂)), ((((3 : K) * c₁ * c₁)) / ((4 : K) * c₂ * c₂))]⟩,
       ⟨2, 2, [(((9 : K)) / ((8 : K) * c₂ * s * ((v₂ : K) + (1 : K)))), (((-(9 : K) * c₁)) / ((4 : K) * c₂))]⟩,
       ⟨2, 1, [(((-(3 : K))) / ((2 : K) * c₂ * ((v₂ : K) + (1 : K)) * s * s)), ((((24 : K) * (v₂ : K) * c₁ + (15 : K) * c₁)) / ((8 : K) * c₂ * s * ((v₂ : K) + (1 : K))))]⟩,
       ⟨2, 1, [(((-(9 : K))) / ((4 : K) * c₁ * ((v₂ : K) + (1 : K)) * ((v₂ : K) + (1 : K)) * c₂ * c₂ * c₂ * s * s * s)), (((9 : K)) / (((v₂ : K) + (1 : K)) * s * s * c₂ * c₂ * c₂))]⟩,
       ⟨2, 1, [(((-(1 : K))) / (c₁ * s * ((v₂ : K) + (1 : K)))), (2 : K)]⟩,
       ⟨2, 0, [(((-(6 : K))) / (c₁ * c₂ * ((v₂ : K) + (1 : K)) * s * s)), (((12 : K)) / (c₂ * s))]⟩,
       ⟨2, 0, [(((-(2 : K) * (v₂ : K) * c₁ * c₂ * c₂ * s - (2 : K) * c₁ * c₂ * c₂ * s)) / ((3 : K))), (((-(8 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₂ * c₂ * s * s - (19 : K) * (v₂ : K) * c₁ * c₁ * c₂ * c₂ * s * s - (11 : K) * c₁ * c₁ * c₂ * c₂ * s * s)) / ((6 : K)))]⟩,
       ⟨2, 1, [(((-(3 : K) * (v₂ : K) * c₁ * c₁ * c₁ * s * s - (3 : K) * c₁ * c₁ * c₁ * s * s)) / ((16 : K))), (((-(3 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s * s * s - (6 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s * s * s - (3 : K) * c₁ * c₁ * c₁ * c₁ * s * s * s)) / ((8 : K)))]⟩,
       ⟨2, 0, [(1 : K), (((-(7 : K) * c₁ * s)) / ((4 : K)))]⟩,
       ⟨2, 0, [(1 : K), ((((3 : K) * c₁ * s)) / ((4 : K)))]⟩,
       ⟨2, 0, [(1 : K), (((-(3 : K) * c₁ * s)) / ((4 : K)))]⟩,
       ⟨2, 0, [c₁, ((((7 : K) * c₁ * c₁ * s)) / ((4 : K)))]⟩,
       ⟨1, 0, [c₂]⟩,
       ⟨1, 0, [(1 : K)]⟩,
       ⟨1, 0, [c₁]⟩,
       ⟨1, 0, [c₂]⟩,
       ⟨2, 0, [(1 : K), ((((3 : K) * (v₂ : K) * c₁ * s + (3 : K) * c₁ * s)) / ((2 : K)))]⟩,
       ⟨1, 0, [c₁]⟩,
       ⟨1, 0, [c₂]⟩,
       ⟨2, 0, [(1 : K), (((-(3 : K) * (v₂ : K) * c₁ * s - (3 : K) * c₁ * s)) / ((2 : K)))]⟩,
       ⟨2, 0, [(((6 : K)) / (c₁ * c₂ * ((v₂ : K) + (1 : K)) * s * s)), (((-(12 : K))) / (c₂ * s))]⟩,
       ⟨1, 0, [(((6 : K)) / (((v₂ : K) + (1 : K)) * c₁ * c₁ * s * s))]⟩,
       ⟨1, 0, [(((36 : K)) / (c₂ * ((v₂ : K) + (1 : K)) * ((v₂ : K) + (1 : K)) * c₁ * c₁ * c₁ * s * s * s * s))]⟩,
       ⟨1, 0, [(((-(3 : K))) / ((2 : K) * s * ((v₂ : K) + (1 : K)) * c₂ * c₂))]⟩,
       ⟨2, 0, [(1 : K)]⟩,
       ⟨2, 0, [((((3 : K) * c₁ * c₁)) / ((8 : K) * c₂ * c₂)), (((-(9 : K) * (v₂ : K) * c₁ * c₁ * c₁ * s - (9 : K) * c₁ * c₁ * c₁ * s)) / ((16 : K) * c₂ * c₂))]⟩,
       ⟨1, -1, [(((-(3 : K) * c₁)) / ((4 : K) * ((v₂ : K) + (1 : K)) * s * s * c₂ * c₂ * c₂))]⟩,
       ⟨2, 0, [((((3 : K) * c₁ * c₁)) / ((8 : K) * c₂ * c₂))]⟩,
       ⟨1, 0, [(((-(9 : K) * c₁ * c₁)) / ((16 : K) * s * ((v₂ : K) + (1 : K)) * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 0, [((((27 : K) * c₁)) / ((8 : K) * ((v₂ : K) + (1 : K)) * ((v₂ : K) + (1 : K)) * s * s * s * c₂ * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 0, [((((27 : K) * c₁)) / ((8 : K) * ((v₂ : K) + (1 : K)) * ((v₂ : K) + (1 : K)) * s * s * s * c₂ * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 0, [((((27 : K) * c₁)) / ((8 : K) * ((v₂ : K) + (1 : K)) * ((v₂ : K) + (1 : K)) * s * s * s * c₂ * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 1, [((((27 : K) * c₁ * c₁)) / ((4 : K) * s * c₂ * c₂ * c₂))]⟩,
       ⟨1, 1, [((((27 : K) * c₁ * c₁)) / ((4 : K) * s * c₂ * c₂ * c₂))]⟩,
       ⟨1, 0, [(-(1 : K))]⟩,
       ⟨1, 0, [(-(1 : K))]⟩,
       ⟨1, 1, [(-(2 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₂ * c₂ * s * s - (4 : K) * (v₂ : K) * c₁ * c₂ * c₂ * s * s - (2 : K) * c₁ * c₂ * c₂ * s * s)]⟩,
       ⟨1, 0, [(-(1 : K))]⟩,
       ⟨1, 0, [(-(1 : K))]⟩,
       ⟨1, -1, [(((-(1 : K))) / ((2 : K) * c₁ * c₂ * c₂ * s * s * ((v₂ : K) + (1 : K)) * ((v₂ : K) + (1 : K))))]⟩,
       ⟨⟨1, 1, [(((-(1 : K))) / (s * ((v₂ : K) + (1 : K)) * c₁ * c₁))]⟩, ⟨1, 1, [(((1 : K)) / (c₁ * s * ((v₂ : K) + (1 : K))))]⟩, ⟨1, 0, [(((-(6 : K))) / (c₂ * ((v₂ : K) + (1 : K)) * c₁ * c₁ * s * s))]⟩, ⟨1, 0, [(((6 : K)) / (c₁ * c₂ * ((v₂ : K) + (1 : K)) * s * s))]⟩⟩,
       ⟨⟨1, 0, [(-(1 : K))]⟩, ⟨1, -1, [(((-(1 : K))) / ((3 : K) * s * ((v₂ : K) + (1 : K))))]⟩, ⟨1, 0, [(((-(3 : K))) / ((2 : K) * c₁ * s * ((v₂ : K) + (1 : K)) * c₂ * c₂))]⟩, ⟨1, -1, [(((-(1 : K))) / ((2 : K) * c₁ * c₂ * c₂ * s * s * ((v₂ : K) + (1 : K)) * ((v₂ : K) + (1 : K))))]⟩⟩,
       ⟨⟨1, 0, [(-(1 : K))]⟩, ⟨1, 1, [((((3 : K) * (v₂ : K) * c₁ * c₁ * c₁ * s * s + (3 : K) * c₁ * c₁ * c₁ * s * s)) / ((16 : K)))]⟩, ⟨1, 0, [((4 : K) * (v₂ : K) + (4 : K))]⟩, ⟨1, 1, [(((-(3 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * s * s - (6 : K) * (v₂ : K) * c₁ * c₁ * c₁ * s * s - (3 : K) * c₁ * c₁ * c₁ * s * s)) / ((4 : K)))]⟩⟩⟩ := by
  dsimp (config := { zeta := true, beta := true, iota := true, proj := true }) only [B1StepStgCond]
  subst hv1
  try generalize h__d5 : (((6 : K) * c₁ * (c₂ * c₂) * (s * s) * ((v₂ : K) * (v₂ : K))) + ((12 : K) * c₁ * (c₂ * c₂) * (s * s) * (v₂ : K)) + ((6 : K) * c₁ * (c₂ * c₂) * (s * s)) - (1 : K)) = d__5 at *
  try generalize h__d3 : (((3 : K) * c₁ * (c₂ * c₂) * (s * s) * ((v₂ : K) * (v₂ : K))) + ((6 : K) * c₁ * (c₂ * c₂) * (s * s) * (v₂ : K)) + ((3 : K) * c₁ * (c₂ * c₂) * (s * s)) - (2 : K)) = d__3 at *
  try generalize h__d4 : (((4 : K) * c₁ * (c₂ * c₂) * (s * s) * ((v₂ : K) * (v₂ : K))) + ((8 : K) * c₁ * (c₂ * c₂) * (s * s) * (v₂ : K)) + ((4 : K) * c₁ * (c₂ * c₂) * (s * s)) + (1 : K)) = d__4 at *
  try generalize h__d7 : ((c₁ * (c₂ * c₂) * (s * s) * ((v₂ : K) * (v₂ : K))) + ((2 : K) * c₁ * (c₂ * c₂) * (s * s) * (v₂ : K)) + (c₁ * (c₂ * c₂) * (s * s)) + (1 : K)) = d__7 at *
  try generalize h__d2 : (((12 : K) * s) + (1 : K)) = d__2 at *
  try generalize h__d6 : (((9 : K) * s) - (2 : K)) = d__6 at *
  try generalize h__d1 : ((v₂ : K) + (1 : K)) = d__1 at *
  refine ⟨⟨by b1_om, by b1_om, by b1_om, by b1_om, by b1_om, by b1_om,
      by b1_om, by b1_om, by b1_om, by b1_om, by b1_om, by b1_om, by b1_om, by b1_om,
      by b1_om, by b1_om, by b1_om, by b1_om⟩,
     ⟨by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero ((by norm_num : (6 : K) ≠ 0)) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hc2) hv_nz1) hc1) hc1) hs) hs))⟩, by b1_jp,
      (by b1_om), by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero ((by norm_num : (-2 : K) ≠ 0)) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hc1) hv_nz1) hc2) hc2) hs) hs))⟩, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero ((by norm_num : (-3 : K) ≠ 0)) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (2 : K) ≠ 0)) hc2) hv_nz1) hs) hs))⟩, by b1_jp,
      (by b1_om), by b1_jp⟩,
     ⟨⟨by b1_om, by b1_nz_goal (div_ne_zero ((by norm_num : (-9 : K) ≠ 0)) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (4 : K) ≠ 0)) hc1) hv_nz1) hv_nz1) hc2) hc2) hc2) hs) hs) hs)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero ((by norm_num : (-9 : K) ≠ 0)) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (4 : K) ≠ 0)) hc1) hv_nz1) hv_nz1) hc2) hc2) hc2) hs) hs) hs)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero ((by norm_num : (-9 : K) ≠ 0)) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (4 : K) ≠ 0)) hc1) hv_nz1) hv_nz1) hc2) hc2) hc2) hs) hs) hs)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero ((by norm_num : (-6 : K) ≠ 0)) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hc2) hv_nz1) hv_nz1) hc1) hc1) hc1) hs) hs) hs)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero ((by norm_num : (-6 : K) ≠ 0)) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hc2) hv_nz1) hv_nz1) hc1) hc1) hc1) hs) hs) hs)), by b1_om, by b1_om, by b1_eq⟩,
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
      ⟨by b1_om, by b1_om, by b1_om, by b1_zto, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (27 : K) ≠ 0)) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (4 : K) ≠ 0)) hs) hc2) hc2) hc2))⟩, by b1_jp,
      (by b1_om), by b1_jp⟩,
     ⟨⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero ((by norm_num : (-27 : K) ≠ 0)) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (8 : K) ≠ 0)) hv_nz1) hv_nz1) hs) hs) hs) hc2) hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero ((by norm_num : (-27 : K) ≠ 0)) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (8 : K) ≠ 0)) hv_nz1) hv_nz1) hs) hs) hs) hc2) hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero ((by norm_num : (-27 : K) ≠ 0)) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (8 : K) ≠ 0)) hv_nz1) hv_nz1) hs) hs) hs) hc2) hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (by norm_num : (-1 : K) ≠ 0), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (by norm_num : (-1 : K) ≠ 0), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-2 : K) ≠ 0)) hc1) hc2) hc2) hs) hs) hv_nz1) hv_nz1, by b1_om, by b1_om, by b1_eq⟩,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp⟩⟩

set_option linter.unusedVariables false in
set_option maxHeartbeats 6000000 in
private theorem cHD1_eq2_L2_cond {K : Type u} [Field K] [CharZero K]
    (v₁ v₂ v₃ : ℤ) {c₁ c₂ s : K}
    (hc1 : c₁ ≠ 0) (hc2 : c₂ ≠ 0) (hs : s ≠ 0)
    (hv1 : v₁ = -1)
    (hv2 : 0 ≤ v₂)
    (hv3 : v₃ = 2 * v₂ + 2)
    (hv_nz1 : ((v₂ : K) + (1 : K)) ≠ 0)
    (hs_nz1 : (((12 : K) * s) + (1 : K)) ≠ 0)
    (hs_nz2 : (((3 : K) * c₁ * (c₂ * c₂) * (s * s) * ((v₂ : K) * (v₂ : K))) + ((6 : K) * c₁ * (c₂ * c₂) * (s * s) * (v₂ : K)) + ((3 : K) * c₁ * (c₂ * c₂) * (s * s)) - (2 : K)) ≠ 0)
    (hs_nz3 : (((4 : K) * c₁ * (c₂ * c₂) * (s * s) * ((v₂ : K) * (v₂ : K))) + ((8 : K) * c₁ * (c₂ * c₂) * (s * s) * (v₂ : K)) + ((4 : K) * c₁ * (c₂ * c₂) * (s * s)) + (1 : K)) ≠ 0)
    (hs_nz4 : (((6 : K) * c₁ * (c₂ * c₂) * (s * s) * ((v₂ : K) * (v₂ : K))) + ((12 : K) * c₁ * (c₂ * c₂) * (s * s) * (v₂ : K)) + ((6 : K) * c₁ * (c₂ * c₂) * (s * s)) - (1 : K)) ≠ 0)
    (hs_nz5 : (((9 : K) * s) - (2 : K)) ≠ 0)
    (hs_nz6 : ((c₁ * (c₂ * c₂) * (s * s) * ((v₂ : K) * (v₂ : K))) + ((2 : K) * c₁ * (c₂ * c₂) * (s * s) * (v₂ : K)) + (c₁ * (c₂ * c₂) * (s * s)) + (1 : K)) ≠ 0) :
    B1StepStgCond ⟨.XE (.TL), .XR, .XE (.TL), .XL, .XL, .XE (.TR), .XL, .XR, .XR, .XR, .XR, .XL, .XR, .XL, .XE (.TE 0), .XL⟩ (-1) (v₂) (2 * v₂ + 2) (c₁) c₂
      ⟨(-v₃), (v₂ - v₃ + 1), (-v₁ - 2 * v₂ - 2), (-v₂ - 1)⟩ ⟨(-v₃), (-v₁ - v₃ - 1), (-2 * v₁ - 2 * v₂ + v₃ - 3), (-2 * v₁ - 2 * v₂ + v₃ - 4)⟩ ⟨(-v₁ - 1), (-v₁ - 1), (-v₂), (-v₂ - 1)⟩
      ⟨⟨1, 2, [((v₂ : K) * c₁ * c₁ * s * s + c₁ * c₁ * s * s)]⟩, ⟨1, 1, [((v₂ : K) * c₁ * c₁ * c₂ * s + c₁ * c₁ * c₂ * s)]⟩, ⟨1, 1, [(((-c₁ * s)) / (c₂ * c₂))]⟩, ⟨1, 0, [(((-c₁)) / (c₂))]⟩⟩
      ⟨⟨1, 0, [(-(1 : K))]⟩, ⟨1, -1, [(((-(1 : K))) / ((3 : K) * s * ((v₂ : K) + (1 : K))))]⟩, ⟨1, 0, [(((-(3 : K))) / ((2 : K) * c₁ * s * ((v₂ : K) + (1 : K)) * c₂ * c₂))]⟩, ⟨1, -1, [(((-(1 : K))) / ((2 : K) * c₁ * c₂ * c₂ * s * s * ((v₂ : K) + (1 : K)) * ((v₂ : K) + (1 : K))))]⟩⟩
      ⟨⟨5, 1, [(3 : K)]⟩, ⟨4, 1, [(-c₁)]⟩, ⟨5, 0, [(((2 : K)) / (c₂))]⟩, ⟨4, 0, [(((-(2 : K) * c₁)) / ((3 : K) * c₂))]⟩⟩
      ⟨(-v₁ - 1), (-2 * v₁ - 2), (-3 * v₁ - 2 * v₂ + 2 * v₃ - 4), (-3 * v₁ - 2 * v₂ + 2 * v₃ - 5)⟩ ⟨(v₁ - 2 * v₃ + 1), (v₁ + 2 * v₂ - 2 * v₃ + 3), (-2 * v₁ - 3 * v₂ - 4), (-v₂ - 1)⟩ ⟨(2 * v₁ + v₂ - 2 * v₃ + 3), (-v₃), (-v₂), (-2 * v₁ - 2 * v₂ + v₃ - 4)⟩
      ⟨⟨1, 2, [(((-(v₂ : K) * c₁ * c₁ * c₁ * s * s - c₁ * c₁ * c₁ * s * s)) / (c₂))]⟩,
       ⟨1, -1, [(((1 : K)) / ((2 : K) * c₁ * c₂ * c₂ * s * s * ((v₂ : K) + (1 : K)) * ((v₂ : K) + (1 : K))))]⟩,
       ⟨1, 1, [(((-(2 : K) * c₁)) / (c₂))]⟩,
       ⟨1, 2, [(-(v₂ : K) * c₁ * c₁ * s * s - c₁ * c₁ * s * s)]⟩,
       ⟨1, 2, [(((-(3 : K) * c₁ * s)) / (c₂ * c₂))]⟩,
       ⟨1, 2, [(((c₁ * c₁ * s)) / (c₂ * c₂ * c₂))]⟩,
       ⟨1, 0, [(((-(2 : K) * c₁)) / (c₂ * c₂))]⟩,
       ⟨1, -1, [(((1 : K)) / ((3 : K) * s * s * ((v₂ : K) + (1 : K)) * ((v₂ : K) + (1 : K)) * c₂ * c₂ * c₂))]⟩,
       ⟨1, 3, [((((3 : K) * (v₂ : K) * c₁ * c₁ * c₁ * s * s + (3 : K) * c₁ * c₁ * c₁ * s * s)) / (c₂))]⟩,
       ⟨1, 0, [(((-c₁)) / (s * s * ((v₂ : K) + (1 : K)) * ((v₂ : K) + (1 : K)) * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 0, [(((-c₁ * c₁)) / ((3 : K) * s * ((v₂ : K) + (1 : K)) * c₂ * c₂))]⟩,
       ⟨1, 2, [(((-c₁ * c₁)) / ((2 : K) * ((v₂ : K) + (1 : K)) * c₂ * c₂))]⟩,
       ⟨1, 0, [(((-c₁)) / (c₂ * s * ((v₂ : K) + (1 : K))))]⟩,
       ⟨1, 2, [(((c₁ * c₁ * c₁)) / (((v₂ : K) + (1 : K)) * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 1, [(-(v₂ : K) * c₁ * c₁ * c₂ * s - c₁ * c₁ * c₂ * s)]⟩,
       ⟨1, 1, [(((-(3 : K) * c₁)) / (c₂))]⟩,
       ⟨1, -2, [(((c₂ * c₂ * c₂)) / (s * c₁ * c₁))]⟩,
       ⟨1, -1, [(((-(1 : K))) / ((6 : K) * c₁ * c₂ * s * s * ((v₂ : K) + (1 : K)) * ((v₂ : K) + (1 : K))))]⟩,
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
       ⟨1, 2, [(-(v₂ : K) * c₁ * c₁ * s * s - c₁ * c₁ * s * s)]⟩,
       ⟨1, 3, [(((-(3 : K) * (v₂ : K) * c₁ * c₁ * c₁ * s * s - (3 : K) * c₁ * c₁ * c₁ * s * s)) / (c₂))]⟩,
       ⟨1, 2, [(((c₁ * c₁ * c₁ * s)) / (c₂ * c₂ * c₂))]⟩,
       ⟨1, 2, [(((c₁ * c₁ * s)) / (c₂ * c₂))]⟩,
       ⟨1, -1, [(((1 : K)) / ((3 : K) * s * s * ((v₂ : K) + (1 : K)) * ((v₂ : K) + (1 : K)) * c₂ * c₂ * c₂))]⟩,
       ⟨1, -1, [(((-(2 : K) * c₁)) / ((3 : K) * s * s * ((v₂ : K) + (1 : K)) * ((v₂ : K) + (1 : K)) * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 0, [(((-(2 : K) * c₁ * c₁)) / (c₂ * c₂))]⟩,
       ⟨1, 2, [(((-(2 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s)) / (c₂ * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 2, [(((-c₁ * c₁ * c₁ * c₁)) / (s * ((v₂ : K) + (1 : K)) * ((v₂ : K) + (1 : K)) * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 4, [(((-(6 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s)) / (c₂ * c₂ * c₂ * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 3, [((((6 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s)) / (c₂ * c₂ * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 2, [((((6 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₂ * c₂ * s * s + (12 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₂ * c₂ * s * s + (6 : K) * c₁ * c₁ * c₁ * c₁ * c₂ * c₂ * s * s - c₁ * c₁ * c₁)) / (s * ((v₂ : K) + (1 : K)) * ((v₂ : K) + (1 : K)) * c₂ * c₂ * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 2, [((((6 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₂ * c₂ * s * s + (12 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₂ * c₂ * s * s + (6 : K) * c₁ * c₁ * c₁ * c₁ * c₂ * c₂ * s * s - c₁ * c₁ * c₁)) / (s * ((v₂ : K) + (1 : K)) * ((v₂ : K) + (1 : K)) * c₂ * c₂ * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 2, [(-(6 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * s * s * s - (12 : K) * (v₂ : K) * c₁ * c₁ * c₁ * s * s * s - (6 : K) * c₁ * c₁ * c₁ * s * s * s)]⟩,
       ⟨1, 1, [((6 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₂ * s * s + (12 : K) * (v₂ : K) * c₁ * c₁ * c₂ * s * s + (6 : K) * c₁ * c₁ * c₂ * s * s)]⟩,
       ⟨1, 0, [((((6 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₂ * c₂ * c₂ * s * s + (12 : K) * (v₂ : K) * c₁ * c₂ * c₂ * c₂ * s * s + (6 : K) * c₁ * c₂ * c₂ * c₂ * s * s - c₂)) / (c₁))]⟩,
       ⟨1, -2, [(((-(1 : K))) / ((6 : K) * ((v₂ : K) + (1 : K)) * ((v₂ : K) + (1 : K)) * c₁ * c₁ * c₁ * s * s * s))]⟩,
       ⟨1, -1, [(((1 : K)) / ((6 : K) * c₂ * c₁ * c₁ * s * s * ((v₂ : K) + (1 : K)) * ((v₂ : K) + (1 : K))))]⟩,
       ⟨1, 0, [((c₁) / (c₂ * (((6 : K) * c₁ * (c₂ * c₂) * (s * s) * ((v₂ : K) * (v₂ : K))) + ((12 : K) * c₁ * (c₂ * c₂) * (s * s) * (v₂ : K)) + ((6 : K) * c₁ * (c₂ * c₂) * (s * s)) - (1 : K))))]⟩,
       ⟨⟨1, 0, [(((1 : K)) / ((6 : K) * c₁ * s * ((v₂ : K) + (1 : K))))]⟩, ⟨1, 0, [(((-(1 : K))) / ((6 : K) * s * ((v₂ : K) + (1 : K))))]⟩, ⟨1, 0, [(((1 : K)) / ((2 : K) * c₁ * c₁ * c₂ * c₂ * s * s * ((v₂ : K) + (1 : K)) * ((v₂ : K) + (1 : K))))]⟩, ⟨1, 0, [(((-(1 : K))) / ((2 : K) * c₁ * c₂ * c₂ * s * s * ((v₂ : K) + (1 : K)) * ((v₂ : K) + (1 : K))))]⟩⟩,
       ⟨⟨1, 2, [(-(6 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * s * s * s - (12 : K) * (v₂ : K) * c₁ * c₁ * c₁ * s * s * s - (6 : K) * c₁ * c₁ * c₁ * s * s * s)]⟩, ⟨1, 0, [(((-(6 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₂ * c₂ * s * s - (12 : K) * (v₂ : K) * c₁ * c₁ * c₂ * c₂ * s * s - (6 : K) * c₁ * c₁ * c₂ * c₂ * s * s)) / ((((6 : K) * c₁ * (c₂ * c₂) * (s * s) * ((v₂ : K) * (v₂ : K))) + ((12 : K) * c₁ * (c₂ * c₂) * (s * s) * (v₂ : K)) + ((6 : K) * c₁ * (c₂ * c₂) * (s * s)) - (1 : K))))]⟩, ⟨1, 2, [(((c₁ * c₁ * s)) / (c₂ * c₂ * c₂))]⟩, ⟨1, 0, [((c₁) / (c₂ * (((6 : K) * c₁ * (c₂ * c₂) * (s * s) * ((v₂ : K) * (v₂ : K))) + ((12 : K) * c₁ * (c₂ * c₂) * (s * s) * (v₂ : K)) + ((6 : K) * c₁ * (c₂ * c₂) * (s * s)) - (1 : K))))]⟩⟩,
       ⟨⟨1, 1, [((6 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₂ * s * s + (12 : K) * (v₂ : K) * c₁ * c₁ * c₂ * s * s + (6 : K) * c₁ * c₁ * c₂ * s * s)]⟩, ⟨1, 0, [(-c₁)]⟩, ⟨1, 0, [(((-(12 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₂ * c₂ * s * s - (24 : K) * (v₂ : K) * c₁ * c₂ * c₂ * s * s - (12 : K) * c₁ * c₂ * c₂ * s * s + (2 : K))) / (c₂))]⟩, ⟨1, -1, [((((6 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₂ * c₂ * s * s + (12 : K) * (v₂ : K) * c₁ * c₂ * c₂ * s * s + (6 : K) * c₁ * c₂ * c₂ * s * s - (1 : K))) / ((3 : K) * c₁ * c₂ * c₂ * s * s * ((v₂ : K) + (1 : K)) * ((v₂ : K) + (1 : K))))]⟩⟩⟩ := by
  dsimp (config := { zeta := true, beta := true, iota := true, proj := true }) only [B1StepStgCond]
  subst hv1
  try generalize h__d5 : (((6 : K) * c₁ * (c₂ * c₂) * (s * s) * ((v₂ : K) * (v₂ : K))) + ((12 : K) * c₁ * (c₂ * c₂) * (s * s) * (v₂ : K)) + ((6 : K) * c₁ * (c₂ * c₂) * (s * s)) - (1 : K)) = d__5 at *
  try generalize h__d3 : (((3 : K) * c₁ * (c₂ * c₂) * (s * s) * ((v₂ : K) * (v₂ : K))) + ((6 : K) * c₁ * (c₂ * c₂) * (s * s) * (v₂ : K)) + ((3 : K) * c₁ * (c₂ * c₂) * (s * s)) - (2 : K)) = d__3 at *
  try generalize h__d4 : (((4 : K) * c₁ * (c₂ * c₂) * (s * s) * ((v₂ : K) * (v₂ : K))) + ((8 : K) * c₁ * (c₂ * c₂) * (s * s) * (v₂ : K)) + ((4 : K) * c₁ * (c₂ * c₂) * (s * s)) + (1 : K)) = d__4 at *
  try generalize h__d7 : ((c₁ * (c₂ * c₂) * (s * s) * ((v₂ : K) * (v₂ : K))) + ((2 : K) * c₁ * (c₂ * c₂) * (s * s) * (v₂ : K)) + (c₁ * (c₂ * c₂) * (s * s)) + (1 : K)) = d__7 at *
  try generalize h__d2 : (((12 : K) * s) + (1 : K)) = d__2 at *
  try generalize h__d6 : (((9 : K) * s) - (2 : K)) = d__6 at *
  try generalize h__d1 : ((v₂ : K) + (1 : K)) = d__1 at *
  refine ⟨⟨by b1_om, by b1_om, by b1_om, by b1_om, by b1_om, by b1_om,
      by b1_om, by b1_om, by b1_om, by b1_om, by b1_om, by b1_om, by b1_om, by b1_om,
      by b1_om, by b1_om, by b1_om, by b1_om⟩,
     ⟨by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-3 : K) ≠ 0)) hc1) hs) (mul_ne_zero (hc2) hc2))⟩, by b1_jp,
      (by b1_om), by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero ((by norm_num : (-2 : K) ≠ 0)) hc1) (mul_ne_zero (hc2) hc2))⟩, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero ((by norm_num : (-1 : K) ≠ 0)) hc1) (mul_ne_zero (mul_ne_zero (hc2) hs) hv_nz1))⟩, by b1_jp,
      (by b1_om), by b1_jp⟩,
     ⟨⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hv_nz1) hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hv_nz1) hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hv_nz1) hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (3 : K) ≠ 0)) hv_nz1) hs) hs) hc1) hc1) hc1) (hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (3 : K) ≠ 0)) hv_nz1) hs) hs) hc1) hc1) hc1) (hc2)), by b1_om, by b1_om, by b1_eq⟩,
      by b1_jp,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero ((by norm_num : (1 : K) ≠ 0)) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (3 : K) ≠ 0)) hs) hs) hv_nz1) hv_nz1) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩⟩,
     ⟨by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev⟩,
     ⟨by b1_jp, (by b1_om), by b1_jp, by b1_jp,
      by b1_jp, (by b1_om), by b1_jp,
      by b1_jp, by b1_jp, (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_zto, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hc1) hc1) hc1) hs_nz4) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hs) hv_nz1) hv_nz1) hc2) hc2) hc2) hc2) hc2) hc2))⟩, by b1_jp,
      (by b1_om), by b1_jp⟩,
     ⟨⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hs) hv_nz1) hv_nz1) hc2) hc2) hc2) hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hs) hv_nz1) hv_nz1) hc2) hc2) hc2) hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hs) hv_nz1) hv_nz1) hc2) hc2) hc2) hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-6 : K) ≠ 0)) hv_nz1) hv_nz1) hc1) hc1) hc1) hs) hs) hs, by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (6 : K) ≠ 0)) hc2) hc1) hc1) hs) hs) hv_nz1) hv_nz1, by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (hc2) hs_nz4) (hc1)), by b1_om, by b1_om, by b1_eq⟩,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp⟩⟩

set_option linter.unusedVariables false in
set_option maxHeartbeats 2400000 in
private theorem cHD1_eq2_L3_cond {K : Type u} [Field K] [CharZero K]
    (v₁ v₂ v₃ : ℤ) {c₁ c₂ s : K}
    (hc1 : c₁ ≠ 0) (hc2 : c₂ ≠ 0) (hs : s ≠ 0)
    (hv1 : v₁ = -1)
    (hv2 : 0 ≤ v₂)
    (hv3 : v₃ = 2 * v₂ + 2)
    (hv_nz1 : ((v₂ : K) + (1 : K)) ≠ 0)
    (hs_nz1 : (((12 : K) * s) + (1 : K)) ≠ 0)
    (hs_nz2 : (((3 : K) * c₁ * (c₂ * c₂) * (s * s) * ((v₂ : K) * (v₂ : K))) + ((6 : K) * c₁ * (c₂ * c₂) * (s * s) * (v₂ : K)) + ((3 : K) * c₁ * (c₂ * c₂) * (s * s)) - (2 : K)) ≠ 0)
    (hs_nz3 : (((4 : K) * c₁ * (c₂ * c₂) * (s * s) * ((v₂ : K) * (v₂ : K))) + ((8 : K) * c₁ * (c₂ * c₂) * (s * s) * (v₂ : K)) + ((4 : K) * c₁ * (c₂ * c₂) * (s * s)) + (1 : K)) ≠ 0)
    (hs_nz4 : (((6 : K) * c₁ * (c₂ * c₂) * (s * s) * ((v₂ : K) * (v₂ : K))) + ((12 : K) * c₁ * (c₂ * c₂) * (s * s) * (v₂ : K)) + ((6 : K) * c₁ * (c₂ * c₂) * (s * s)) - (1 : K)) ≠ 0)
    (hs_nz5 : (((9 : K) * s) - (2 : K)) ≠ 0)
    (hs_nz6 : ((c₁ * (c₂ * c₂) * (s * s) * ((v₂ : K) * (v₂ : K))) + ((2 : K) * c₁ * (c₂ * c₂) * (s * s) * (v₂ : K)) + (c₁ * (c₂ * c₂) * (s * s)) + (1 : K)) ≠ 0) :
    B1StepStgCond ⟨.XE (.TL), .XR, .XE (.TL), .XL, .XL, .XE (.TR), .XL, .XL, .XR, .XE (.TE 0), .XE (.TE 0), .XL, .XL, .XE (.TE 0), .XL, .XE (.TE 0)⟩ (-1) (v₂) (2 * v₂ + 2) (c₁) c₂
      ⟨(-v₃), (-v₃), (-v₂), (-v₂ - 1)⟩ ⟨(-v₃), (v₁ - 2 * v₃ + 1), (v₁ + 2), (2 * v₁ - v₃ + 2)⟩ ⟨(2 * v₁ + v₂ - 2 * v₃ + 3), (-v₃), (-v₂), (-2 * v₁ - 2 * v₂ + v₃ - 4)⟩
      ⟨⟨1, 2, [((((v₂ : K) * c₁ * c₁ * s * s + c₁ * c₁ * s * s)) / ((2 : K)))]⟩, ⟨1, 2, [(((-(v₂ : K) * c₁ * c₁ * c₁ * s * s - c₁ * c₁ * c₁ * s * s)) / ((3 : K)))]⟩, ⟨1, 0, [(((1 : K)) / ((2 : K) * c₂))]⟩, ⟨1, 0, [(((-c₁)) / ((3 : K) * c₂))]⟩⟩
      ⟨⟨1, 0, [(-(1 : K))]⟩, ⟨1, 1, [((((3 : K) * (v₂ : K) * c₁ * c₁ * c₁ * s * s + (3 : K) * c₁ * c₁ * c₁ * s * s)) / ((16 : K)))]⟩, ⟨1, 0, [((4 : K) * (v₂ : K) + (4 : K))]⟩, ⟨1, 1, [(((-(3 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * s * s - (6 : K) * (v₂ : K) * c₁ * c₁ * c₁ * s * s - (3 : K) * c₁ * c₁ * c₁ * s * s)) / ((4 : K)))]⟩⟩
      ⟨⟨1, 1, [((6 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₂ * s * s + (12 : K) * (v₂ : K) * c₁ * c₁ * c₂ * s * s + (6 : K) * c₁ * c₁ * c₂ * s * s)]⟩, ⟨1, 0, [(-c₁)]⟩, ⟨1, 0, [(((-(12 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₂ * c₂ * s * s - (24 : K) * (v₂ : K) * c₁ * c₂ * c₂ * s * s - (12 : K) * c₁ * c₂ * c₂ * s * s + (2 : K))) / (c₂))]⟩, ⟨1, -1, [((((6 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₂ * c₂ * s * s + (12 : K) * (v₂ : K) * c₁ * c₂ * c₂ * s * s + (6 : K) * c₁ * c₂ * c₂ * s * s - (1 : K))) / ((3 : K) * c₁ * c₂ * c₂ * s * s * ((v₂ : K) + (1 : K)) * ((v₂ : K) + (1 : K))))]⟩⟩
      ⟨(-2 * v₁ - v₂ - 3), (-v₃), (-v₂), (2 * v₁ - v₃ + 2)⟩ ⟨(2 * v₁ + v₂ - 2 * v₃ + 3), (2 * v₁ + 2 * v₂ - 2 * v₃ + 4), (-v₁ - 2 * v₂ - 2), (-v₂ - 1)⟩ ⟨(-v₃), (-v₃), (-v₂), (-v₂ - 1)⟩
      ⟨⟨1, 2, [(((-(v₂ : K) * c₁ * c₁ * c₁ * s * s - c₁ * c₁ * c₁ * s * s)) / ((6 : K) * c₂))]⟩,
       ⟨1, 1, [((((3 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * s * s + (6 : K) * (v₂ : K) * c₁ * c₁ * c₁ * s * s + (3 : K) * c₁ * c₁ * c₁ * s * s)) / ((4 : K)))]⟩,
       ⟨1, 0, [((((12 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₂ * c₂ * s * s + (24 : K) * (v₂ : K) * c₁ * c₁ * c₂ * c₂ * s * s + (12 : K) * c₁ * c₁ * c₂ * c₂ * s * s - (2 : K) * c₁)) / (c₂))]⟩,
       ⟨1, 2, [(((-(v₂ : K) * c₁ * c₁ * s * s - c₁ * c₁ * s * s)) / ((2 : K)))]⟩,
       ⟨1, 1, [((3 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * s * s + (6 : K) * (v₂ : K) * c₁ * c₁ * s * s + (3 : K) * c₁ * c₁ * s * s)]⟩,
       ⟨1, 1, [((((12 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₂ * c₂ * s * s + (24 : K) * (v₂ : K) * c₁ * c₁ * c₂ * c₂ * s * s + (12 : K) * c₁ * c₁ * c₂ * c₂ * s * s - (2 : K) * c₁)) / ((3 : K) * c₂ * c₂))]⟩,
       ⟨1, 0, [((((12 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₂ * c₂ * s * s + (24 : K) * (v₂ : K) * c₁ * c₁ * c₂ * c₂ * s * s + (12 : K) * c₁ * c₁ * c₂ * c₂ * s * s - (2 : K) * c₁)) / ((3 : K) * c₂ * c₂))]⟩,
       ⟨1, 0, [(((-(6 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂ * c₂ * s * s - (12 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂ * c₂ * s * s - (6 : K) * c₁ * c₁ * c₁ * c₂ * c₂ * s * s + c₁ * c₁)) / ((4 : K) * c₂ * c₂))]⟩,
       ⟨1, 3, [((v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s + (3 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s + (3 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s + c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s)]⟩,
       ⟨1, 1, [((((6 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ * c₂ * s * s * s * s + (24 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ * c₂ * s * s * s * s + (36 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ * c₂ * s * s * s * s - (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s + (24 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ * c₂ * s * s * s * s - (2 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s + (6 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ * c₂ * s * s * s * s - c₁ * c₁ * c₁ * c₁ * c₁ * s * s)) / ((2 : K) * c₂ * c₂))]⟩,
       ⟨1, 2, [(((-(6 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ * c₂ * s * s * s * s - (18 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ * c₂ * s * s * s * s - (18 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ * c₂ * s * s * s * s + (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (6 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ * c₂ * s * s * s * s + c₁ * c₁ * c₁ * c₁ * c₁ * s * s)) / ((12 : K) * c₂ * c₂))]⟩,
       ⟨1, 3, [(((-(3 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s - (9 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s - (9 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s - (3 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s)) / ((8 : K)))]⟩,
       ⟨1, 2, [((((3 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s + (9 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s + (9 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s + (3 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s)) / ((8 : K)))]⟩,
       ⟨1, 3, [(((-(6 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ * c₂ * s * s * s * s * s * s - (30 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ * c₂ * s * s * s * s * s * s - (60 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ * c₂ * s * s * s * s * s * s + (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s - (60 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ * c₂ * s * s * s * s * s * s + (3 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s - (30 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ * c₂ * s * s * s * s * s * s + (3 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s - (6 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ * c₂ * s * s * s * s * s * s + c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s)) / ((4 : K) * c₂ * c₂))]⟩,
       ⟨1, 2, [((((v₂ : K) * c₁ * c₁ * c₁ * s * s + c₁ * c₁ * c₁ * s * s)) / ((3 : K)))]⟩,
       ⟨1, 1, [(-(2 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * s * s - (4 : K) * (v₂ : K) * c₁ * c₁ * c₁ * s * s - (2 : K) * c₁ * c₁ * c₁ * s * s)]⟩,
       ⟨1, -1, [((((3 : K) * c₂ * c₂)) / ((2 : K) * c₁ * (((6 : K) * c₁ * (c₂ * c₂) * (s * s) * ((v₂ : K) * (v₂ : K))) + ((12 : K) * c₁ * (c₂ * c₂) * (s * s) * (v₂ : K)) + ((6 : K) * c₁ * (c₂ * c₂) * (s * s)) - (1 : K))))]⟩,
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
       ⟨1, 1, [((3 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * s * s + (6 : K) * (v₂ : K) * c₁ * c₁ * c₁ * s * s + (3 : K) * c₁ * c₁ * c₁ * s * s)]⟩,
       ⟨1, 1, [((3 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₂ * s * s + (6 : K) * (v₂ : K) * c₁ * c₁ * c₂ * s * s + (3 : K) * c₁ * c₁ * c₂ * s * s)]⟩,
       ⟨1, 2, [((6 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ * s * s * s * s + (24 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ * s * s * s * s + (36 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ * s * s * s * s + (24 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ * s * s * s * s + (6 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ * s * s * s * s)]⟩,
       ⟨1, 1, [((((12 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂ * c₂ * s * s + (24 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂ * c₂ * s * s + (12 : K) * c₁ * c₁ * c₁ * c₂ * c₂ * s * s - (2 : K) * c₁ * c₁)) / ((3 : K) * c₂ * c₂))]⟩,
       ⟨1, 1, [((((12 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₂ * c₂ * s * s + (24 : K) * (v₂ : K) * c₁ * c₁ * c₂ * c₂ * s * s + (12 : K) * c₁ * c₁ * c₂ * c₂ * s * s - (2 : K) * c₁)) / ((3 : K) * c₂))]⟩,
       ⟨1, 0, [(((-(6 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂ * c₂ * s * s - (12 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂ * c₂ * s * s - (6 : K) * c₁ * c₁ * c₁ * c₂ * c₂ * s * s + c₁ * c₁)) / ((4 : K) * c₂ * c₂))]⟩,
       ⟨1, 0, [(((-(36 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ * c₂ * c₂ * c₂ * s * s * s * s - (144 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ * c₂ * c₂ * c₂ * s * s * s * s - (216 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ * c₂ * c₂ * c₂ * s * s * s * s + (12 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₂ * c₂ * s * s - (144 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ * c₂ * c₂ * c₂ * s * s * s * s + (24 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₂ * c₂ * s * s - (36 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ * c₂ * c₂ * c₂ * s * s * s * s + (12 : K) * c₁ * c₁ * c₁ * c₁ * c₂ * c₂ * s * s - c₁ * c₁ * c₁)) / ((6 : K) * c₂ * c₂ * c₂))]⟩,
       ⟨1, 0, [((((30 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂ * c₂ * s * s + (60 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂ * c₂ * s * s + (30 : K) * c₁ * c₁ * c₁ * c₂ * c₂ * s * s - (5 : K) * c₁ * c₁)) / ((12 : K) * c₂ * c₂))]⟩,
       ⟨1, 1, [((((144 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ * s * s * s * s * s * s + (864 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ * s * s * s * s * s * s + (2160 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ * s * s * s * s * s * s - (12 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ * c₂ * c₂ * c₂ * s * s * s * s + (2880 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ * s * s * s * s * s * s - (48 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ * c₂ * c₂ * c₂ * s * s * s * s + (2160 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ * s * s * s * s * s * s - (72 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ * c₂ * c₂ * c₂ * s * s * s * s - (8 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ * c₂ * s * s + (864 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ * s * s * s * s * s * s - (48 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ * c₂ * c₂ * c₂ * s * s * s * s - (16 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ * c₂ * s * s + (144 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ * s * s * s * s * s * s - (12 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ * c₂ * c₂ * c₂ * s * s * s * s - (8 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ * c₂ * s * s + c₁ * c₁ * c₁ * c₁)) / ((6 : K) * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 2, [((((36 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ * c₂ * c₂ * c₂ * s * s * s * s * s * s + (216 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ * c₂ * c₂ * c₂ * s * s * s * s * s * s + (540 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ * c₂ * c₂ * c₂ * s * s * s * s * s * s - (12 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ * c₂ * s * s * s * s + (720 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ * c₂ * c₂ * c₂ * s * s * s * s * s * s - (48 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ * c₂ * s * s * s * s + (540 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ * c₂ * c₂ * c₂ * s * s * s * s * s * s - (72 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ * c₂ * s * s * s * s + (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s + (216 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ * c₂ * c₂ * c₂ * s * s * s * s * s * s - (48 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ * c₂ * s * s * s * s + (2 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s + (36 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ * c₂ * c₂ * c₂ * s * s * s * s * s * s - (12 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ * c₂ * s * s * s * s + c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s)) / ((3 : K) * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 3, [((((36 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ * c₂ * c₂ * c₂ * s * s * s * s * s * s * s * s + (288 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ * c₂ * c₂ * c₂ * s * s * s * s * s * s * s * s + (1008 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ * c₂ * c₂ * c₂ * s * s * s * s * s * s * s * s - (12 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ * c₂ * s * s * s * s * s * s + (2016 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ * c₂ * c₂ * c₂ * s * s * s * s * s * s * s * s - (72 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ * c₂ * s * s * s * s * s * s + (2520 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ * c₂ * c₂ * c₂ * s * s * s * s * s * s * s * s - (180 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ * c₂ * s * s * s * s * s * s + (v₂ : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s + (2016 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ * c₂ * c₂ * c₂ * s * s * s * s * s * s * s * s - (240 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ * c₂ * s * s * s * s * s * s + (4 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s + (1008 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ * c₂ * c₂ * c₂ * s * s * s * s * s * s * s * s - (180 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ * c₂ * s * s * s * s * s * s + (6 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s + (288 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ * c₂ * c₂ * c₂ * s * s * s * s * s * s * s * s - (72 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ * c₂ * s * s * s * s * s * s + (4 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s + (36 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ * c₂ * c₂ * c₂ * s * s * s * s * s * s * s * s - (12 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ * c₂ * s * s * s * s * s * s + c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s)) / (c₂ * c₂ * c₂))]⟩,
       ⟨1, 2, [(((-(36 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ * s * s * s * s * s * s * s * s - (288 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ * s * s * s * s * s * s * s * s - (1008 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ * s * s * s * s * s * s * s * s - (24 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ * c₂ * c₂ * c₂ * s * s * s * s * s * s - (2016 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ * s * s * s * s * s * s * s * s - (144 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ * c₂ * c₂ * c₂ * s * s * s * s * s * s - (2520 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ * s * s * s * s * s * s * s * s - (360 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ * c₂ * c₂ * c₂ * s * s * s * s * s * s + (11 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ * c₂ * s * s * s * s - (2016 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ * s * s * s * s * s * s * s * s - (480 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ * c₂ * c₂ * c₂ * s * s * s * s * s * s + (44 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ * c₂ * s * s * s * s - (1008 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ * s * s * s * s * s * s * s * s - (360 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ * c₂ * c₂ * c₂ * s * s * s * s * s * s + (66 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ * c₂ * s * s * s * s - (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (288 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ * s * s * s * s * s * s * s * s - (144 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ * c₂ * c₂ * c₂ * s * s * s * s * s * s + (44 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ * c₂ * s * s * s * s - (2 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (36 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ * s * s * s * s * s * s * s * s - (24 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ * c₂ * c₂ * c₂ * s * s * s * s * s * s + (11 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ * c₂ * s * s * s * s - c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s)) / ((3 : K) * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 2, [((((36 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ * c₂ * c₂ * c₂ * s * s * s * s * s * s + (216 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ * c₂ * c₂ * c₂ * s * s * s * s * s * s + (540 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ * c₂ * c₂ * c₂ * s * s * s * s * s * s - (12 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ * c₂ * s * s * s * s + (720 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ * c₂ * c₂ * c₂ * s * s * s * s * s * s - (48 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ * c₂ * s * s * s * s + (540 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ * c₂ * c₂ * c₂ * s * s * s * s * s * s - (72 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ * c₂ * s * s * s * s + (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s + (216 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ * c₂ * c₂ * c₂ * s * s * s * s * s * s - (48 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ * c₂ * s * s * s * s + (2 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s + (36 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ * c₂ * c₂ * c₂ * s * s * s * s * s * s - (12 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ * c₂ * s * s * s * s + c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s)) / ((3 : K) * c₂ * c₂ * c₂))]⟩,
       ⟨1, 2, [((((18 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ * c₂ * c₂ * c₂ * s * s * s * s * s * s + (108 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ * c₂ * c₂ * c₂ * s * s * s * s * s * s + (270 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ * c₂ * c₂ * c₂ * s * s * s * s * s * s - (15 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ * c₂ * s * s * s * s + (360 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ * c₂ * c₂ * c₂ * s * s * s * s * s * s - (60 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ * c₂ * s * s * s * s + (270 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ * c₂ * c₂ * c₂ * s * s * s * s * s * s - (90 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ * c₂ * s * s * s * s + (2 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s + (108 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ * c₂ * c₂ * c₂ * s * s * s * s * s * s - (60 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ * c₂ * s * s * s * s + (4 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s + (18 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ * c₂ * c₂ * c₂ * s * s * s * s * s * s - (15 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ * c₂ * s * s * s * s + (2 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s)) / ((6 : K) * c₂ * c₂ * c₂))]⟩,
       ⟨1, 1, [(-(3 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₂ * s * s - (6 : K) * (v₂ : K) * c₁ * c₁ * c₂ * s * s - (3 : K) * c₁ * c₁ * c₂ * s * s)]⟩,
       ⟨1, 0, [((v₂ : K) * (v₂ : K) * c₁ * c₂ * c₂ * s * s + (2 : K) * (v₂ : K) * c₁ * c₂ * c₂ * s * s + c₁ * c₂ * c₂ * s * s + (1 : K))]⟩,
       ⟨1, 0, [(((-(3 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₂ * c₂ * c₂ * s * s - (6 : K) * (v₂ : K) * c₁ * c₂ * c₂ * c₂ * s * s - (3 : K) * c₁ * c₂ * c₂ * c₂ * s * s + (2 : K) * c₂)) / ((2 : K) * c₁ * (((6 : K) * c₁ * (c₂ * c₂) * (s * s) * ((v₂ : K) * (v₂ : K))) + ((12 : K) * c₁ * (c₂ * c₂) * (s * s) * (v₂ : K)) + ((6 : K) * c₁ * (c₂ * c₂) * (s * s)) - (1 : K))))]⟩,
       ⟨1, -1, [(((-(1 : K))) / ((3 : K) * c₂ * c₁ * c₁ * s * s * ((v₂ : K) + (1 : K)) * ((v₂ : K) + (1 : K))))]⟩,
       ⟨1, 0, [(((1 : K)) / (((c₁ * (c₂ * c₂) * (s * s) * ((v₂ : K) * (v₂ : K))) + ((2 : K) * c₁ * (c₂ * c₂) * (s * s) * (v₂ : K)) + (c₁ * (c₂ * c₂) * (s * s)) + (1 : K))))]⟩,
       ⟨1, 0, [(((-(12 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₂ * c₂ * s * s - (24 : K) * (v₂ : K) * c₁ * c₁ * c₂ * c₂ * s * s - (12 : K) * c₁ * c₁ * c₂ * c₂ * s * s + (2 : K) * c₁)) / (c₂ * (((3 : K) * c₁ * (c₂ * c₂) * (s * s) * ((v₂ : K) * (v₂ : K))) + ((6 : K) * c₁ * (c₂ * c₂) * (s * s) * (v₂ : K)) + ((3 : K) * c₁ * (c₂ * c₂) * (s * s)) - (2 : K))))]⟩,
       ⟨⟨1, 1, [(((1 : K)) / ((6 : K) * c₂ * ((v₂ : K) + (1 : K))))]⟩, ⟨1, 2, [((((v₂ : K) * c₁ * c₁ * c₁ * s * s + c₁ * c₁ * c₁ * s * s)) / ((3 : K) * ((c₁ * (c₂ * c₂) * (s * s) * ((v₂ : K) * (v₂ : K))) + ((2 : K) * c₁ * (c₂ * c₂) * (s * s) * (v₂ : K)) + (c₁ * (c₂ * c₂) * (s * s)) + (1 : K))))]⟩, ⟨1, 0, [(((-(1 : K))) / (c₂))]⟩, ⟨1, 1, [(((-(2 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * s * s - (4 : K) * (v₂ : K) * c₁ * c₁ * c₁ * s * s - (2 : K) * c₁ * c₁ * c₁ * s * s)) / (((c₁ * (c₂ * c₂) * (s * s) * ((v₂ : K) * (v₂ : K))) + ((2 : K) * c₁ * (c₂ * c₂) * (s * s) * (v₂ : K)) + (c₁ * (c₂ * c₂) * (s * s)) + (1 : K))))]⟩⟩,
       ⟨⟨1, 1, [(-(3 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₂ * s * s - (6 : K) * (v₂ : K) * c₁ * c₁ * c₂ * s * s - (3 : K) * c₁ * c₁ * c₂ * s * s)]⟩, ⟨1, 0, [((((9 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₂ * c₂ * s * s + (18 : K) * (v₂ : K) * c₁ * c₁ * c₂ * c₂ * s * s + (9 : K) * c₁ * c₁ * c₂ * c₂ * s * s)) / ((((3 : K) * c₁ * (c₂ * c₂) * (s * s) * ((v₂ : K) * (v₂ : K))) + ((6 : K) * c₁ * (c₂ * c₂) * (s * s) * (v₂ : K)) + ((3 : K) * c₁ * (c₂ * c₂) * (s * s)) - (2 : K))))]⟩, ⟨1, 1, [((((12 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₂ * c₂ * s * s + (24 : K) * (v₂ : K) * c₁ * c₁ * c₂ * c₂ * s * s + (12 : K) * c₁ * c₁ * c₂ * c₂ * s * s - (2 : K) * c₁)) / ((3 : K) * c₂ * c₂))]⟩, ⟨1, 0, [(((-(12 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₂ * c₂ * s * s - (24 : K) * (v₂ : K) * c₁ * c₁ * c₂ * c₂ * s * s - (12 : K) * c₁ * c₁ * c₂ * c₂ * s * s + (2 : K) * c₁)) / (c₂ * (((3 : K) * c₁ * (c₂ * c₂) * (s * s) * ((v₂ : K) * (v₂ : K))) + ((6 : K) * c₁ * (c₂ * c₂) * (s * s) * (v₂ : K)) + ((3 : K) * c₁ * (c₂ * c₂) * (s * s)) - (2 : K))))]⟩⟩,
       ⟨⟨1, 0, [((v₂ : K) * (v₂ : K) * c₁ * c₂ * c₂ * s * s + (2 : K) * (v₂ : K) * c₁ * c₂ * c₂ * s * s + c₁ * c₂ * c₂ * s * s + (1 : K))]⟩, ⟨1, 0, [(((-(3 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₂ * c₂ * s * s - (6 : K) * (v₂ : K) * c₁ * c₁ * c₂ * c₂ * s * s - (3 : K) * c₁ * c₁ * c₂ * c₂ * s * s - (3 : K) * c₁)) / ((8 : K)))]⟩, ⟨1, 0, [(((-(3 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₂ * c₂ * s * s - (6 : K) * (v₂ : K) * c₁ * c₂ * c₂ * s * s - (3 : K) * c₁ * c₂ * c₂ * s * s + (2 : K))) / ((3 : K) * c₂))]⟩, ⟨1, 0, [((((3 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₂ * c₂ * s * s + (6 : K) * (v₂ : K) * c₁ * c₁ * c₂ * c₂ * s * s + (3 : K) * c₁ * c₁ * c₂ * c₂ * s * s - (2 : K) * c₁)) / ((8 : K) * c₂))]⟩⟩⟩ := by
  dsimp (config := { zeta := true, beta := true, iota := true, proj := true }) only [B1StepStgCond]
  subst hv1
  try generalize h__d5 : (((6 : K) * c₁ * (c₂ * c₂) * (s * s) * ((v₂ : K) * (v₂ : K))) + ((12 : K) * c₁ * (c₂ * c₂) * (s * s) * (v₂ : K)) + ((6 : K) * c₁ * (c₂ * c₂) * (s * s)) - (1 : K)) = d__5 at *
  try generalize h__d3 : (((3 : K) * c₁ * (c₂ * c₂) * (s * s) * ((v₂ : K) * (v₂ : K))) + ((6 : K) * c₁ * (c₂ * c₂) * (s * s) * (v₂ : K)) + ((3 : K) * c₁ * (c₂ * c₂) * (s * s)) - (2 : K)) = d__3 at *
  try generalize h__d4 : (((4 : K) * c₁ * (c₂ * c₂) * (s * s) * ((v₂ : K) * (v₂ : K))) + ((8 : K) * c₁ * (c₂ * c₂) * (s * s) * (v₂ : K)) + ((4 : K) * c₁ * (c₂ * c₂) * (s * s)) + (1 : K)) = d__4 at *
  try generalize h__d7 : ((c₁ * (c₂ * c₂) * (s * s) * ((v₂ : K) * (v₂ : K))) + ((2 : K) * c₁ * (c₂ * c₂) * (s * s) * (v₂ : K)) + (c₁ * (c₂ * c₂) * (s * s)) + (1 : K)) = d__7 at *
  try generalize h__d2 : (((12 : K) * s) + (1 : K)) = d__2 at *
  try generalize h__d6 : (((9 : K) * s) - (2 : K)) = d__6 at *
  try generalize h__d1 : ((v₂ : K) + (1 : K)) = d__1 at *
  refine ⟨⟨by b1_om, by b1_om, by b1_om, by b1_om, by b1_om, by b1_om,
      by b1_om, by b1_om, by b1_om, by b1_om, by b1_om, by b1_om, by b1_om, by b1_om,
      by b1_om, by b1_om, by b1_om, by b1_om⟩,
     ⟨by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (3 : K) ≠ 0)) hc1) hc1) hs) hs) hv_nz1) hv_nz1⟩, by b1_jp,
      (by b1_om), by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (2 : K) ≠ 0)) hc1) hs_nz4) (mul_ne_zero (mul_ne_zero ((by norm_num : (3 : K) ≠ 0)) hc2) hc2))⟩, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (3 : K) ≠ 0)) hv_nz1) hv_nz1) hv_nz1) hs) hs) hs) hs) hc1) hc1) hc1) hc1) hc1) hc1) ((by norm_num : (8 : K) ≠ 0)))⟩, by b1_jp,
      (by b1_om), by b1_jp⟩,
     ⟨⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-1 : K) ≠ 0)) hv_nz1) hv_nz1) hv_nz1) hs) hs) hs) hs) hc1) hc1) hc1) hc1) hc1) hc1) hc1) hs_nz4) (mul_ne_zero (mul_ne_zero ((by norm_num : (4 : K) ≠ 0)) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-1 : K) ≠ 0)) hv_nz1) hv_nz1) hv_nz1) hs) hs) hs) hs) hc1) hc1) hc1) hc1) hc1) hc1) hc1) hs_nz4) (mul_ne_zero (mul_ne_zero ((by norm_num : (4 : K) ≠ 0)) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-1 : K) ≠ 0)) hv_nz1) hv_nz1) hv_nz1) hs) hs) hs) hs) hc1) hc1) hc1) hc1) hc1) hc1) hc1) hs_nz4) (mul_ne_zero (mul_ne_zero ((by norm_num : (4 : K) ≠ 0)) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hv_nz1) hv_nz1) hv_nz1) hs) hs) hs) hs) hc1) hc1) hc1) hc1) hc1, by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hv_nz1) hv_nz1) hv_nz1) hs) hs) hs) hs) hc1) hc1) hc1) hc1) hc1, by b1_om, by b1_om, by b1_eq⟩,
      by b1_jp,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-1 : K) ≠ 0)) hc1) hc1) hs_nz4) (mul_ne_zero (mul_ne_zero ((by norm_num : (4 : K) ≠ 0)) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩⟩,
     ⟨by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev⟩,
     ⟨by b1_jp, (by b1_om), by b1_jp, by b1_jp,
      by b1_jp, (by b1_om), by b1_jp,
      by b1_jp, by b1_jp, ⟨by b1_om, by b1_om, by b1_om, by b1_zto, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (5 : K) ≠ 0)) hc1) hc1) hs_nz4) (mul_ne_zero (mul_ne_zero ((by norm_num : (12 : K) ≠ 0)) hc2) hc2))⟩, by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_zto, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hc1) hc1) hc1) hc1) hs_nz3) hs_nz4) hs_nz4) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (6 : K) ≠ 0)) hc2) hc2) hc2) hc2))⟩, by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_zto, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-1 : K) ≠ 0)) hv_nz1) hv_nz1) hs) hs) hc1) hc1) hc1) hc1) hc1) hc1) hc1) hs_nz6) hs_nz4) hs_nz4) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (3 : K) ≠ 0)) hc2) hc2) hc2) hc2))⟩, by b1_jp,
      (by b1_om), by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_zto, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hv_nz1) hv_nz1) hs) hs) hc1) hc1) hc1) hc1) hc1) hc1) hs_nz2) hs_nz4) (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (6 : K) ≠ 0)) hc2) hc2) hc2))⟩, by b1_jp⟩,
     ⟨⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-1 : K) ≠ 0)) hv_nz1) hv_nz1) hs) hs) hc1) hc1) hc1) hc1) hc1) hc1) hc1) hs_nz4) hs_nz4) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (3 : K) ≠ 0)) hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-1 : K) ≠ 0)) hv_nz1) hv_nz1) hs) hs) hc1) hc1) hc1) hc1) hc1) hc1) hc1) hs_nz4) hs_nz4) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (3 : K) ≠ 0)) hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-1 : K) ≠ 0)) hv_nz1) hv_nz1) hs) hs) hc1) hc1) hc1) hc1) hc1) hc1) hc1) hs_nz4) hs_nz4) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (3 : K) ≠ 0)) hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-3 : K) ≠ 0)) hc2) hc1) hc1) hs) hs) hv_nz1) hv_nz1, by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal hs_nz6, by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-1 : K) ≠ 0)) hc2) hs_nz2) (mul_ne_zero (mul_ne_zero ((by norm_num : (2 : K) ≠ 0)) hc1) hs_nz4)), by b1_om, by b1_om, by b1_eq⟩,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp⟩⟩

set_option linter.unusedVariables false in
set_option maxHeartbeats 2400000 in
private theorem cHD1_eq2_R0_cond {K : Type u} [Field K] [CharZero K]
    (v₁ v₂ v₃ : ℤ) {c₁ c₂ s : K}
    (hc1 : c₁ ≠ 0) (hc2 : c₂ ≠ 0) (hs : s ≠ 0)
    (hv1 : v₁ = -1)
    (hv2 : 0 ≤ v₂)
    (hv3 : v₃ = 2 * v₂ + 2)
    (hv_nz1 : ((v₂ : K) + (1 : K)) ≠ 0)
    (hs_nz1 : (((12 : K) * s) + (1 : K)) ≠ 0)
    (hs_nz2 : (((3 : K) * c₁ * (c₂ * c₂) * (s * s) * ((v₂ : K) * (v₂ : K))) + ((6 : K) * c₁ * (c₂ * c₂) * (s * s) * (v₂ : K)) + ((3 : K) * c₁ * (c₂ * c₂) * (s * s)) - (2 : K)) ≠ 0)
    (hs_nz3 : (((4 : K) * c₁ * (c₂ * c₂) * (s * s) * ((v₂ : K) * (v₂ : K))) + ((8 : K) * c₁ * (c₂ * c₂) * (s * s) * (v₂ : K)) + ((4 : K) * c₁ * (c₂ * c₂) * (s * s)) + (1 : K)) ≠ 0)
    (hs_nz4 : (((6 : K) * c₁ * (c₂ * c₂) * (s * s) * ((v₂ : K) * (v₂ : K))) + ((12 : K) * c₁ * (c₂ * c₂) * (s * s) * (v₂ : K)) + ((6 : K) * c₁ * (c₂ * c₂) * (s * s)) - (1 : K)) ≠ 0)
    (hs_nz5 : (((9 : K) * s) - (2 : K)) ≠ 0)
    (hs_nz6 : ((c₁ * (c₂ * c₂) * (s * s) * ((v₂ : K) * (v₂ : K))) + ((2 : K) * c₁ * (c₂ * c₂) * (s * s) * (v₂ : K)) + (c₁ * (c₂ * c₂) * (s * s)) + (1 : K)) ≠ 0) :
    B1StepStgCond ⟨.XE (.TL), .XR, .XE (.TL), .XL, .XL, .XE (.TR), .XL, .XL, .XR, .XE (.TE 0), .XE (.TE 0), .XL, .XR, .XL, .XL, .XL⟩ (-1) (v₂) (2 * v₂ + 2) (c₁) c₂
      ⟨(-v₁ - 1), (-v₁ - 1), (-v₂), (-v₂ - 1)⟩ ⟨(-v₁ - 1), (-v₁ - 1), (-v₂), (-v₂ - 1)⟩ ⟨(-v₁ - 1), (-v₁ - 1), (-v₂), (-v₂ - 1)⟩
      ⟨⟨5, 1, [(2 : K)]⟩, ⟨4, 1, [(-c₁)]⟩, ⟨5, 0, [(((1 : K)) / (c₂))]⟩, ⟨4, 0, [(((-c₁)) / ((2 : K) * c₂))]⟩⟩
      ⟨⟨5, 1, [(3 : K)]⟩, ⟨4, 1, [(((-(3 : K) * c₁)) / ((2 : K)))]⟩, ⟨5, 0, [(((1 : K)) / (c₂))]⟩, ⟨4, 0, [(((-c₁)) / ((2 : K) * c₂))]⟩⟩
      ⟨⟨5, 1, [(3 : K)]⟩, ⟨4, 1, [(-c₁)]⟩, ⟨5, 0, [(((2 : K)) / (c₂))]⟩, ⟨4, 0, [(((-(2 : K) * c₁)) / ((3 : K) * c₂))]⟩⟩
      ⟨(-2 * v₁ + v₃ - 2), (-2 * v₁ + v₃ - 2), (-v₁ - v₂ + v₃ - 1), (-v₁ - v₂ + v₃ - 2)⟩ ⟨(-v₃), (v₂ - v₃ + 1), (-v₁ - 2 * v₂ - 2), (-v₂ - 1)⟩ ⟨(-v₃), (-v₃), (-v₂), (-v₂ - 1)⟩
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
       ⟨4, 0, [c₁, ((((2 : K) * c₁ * c₁)) / ((3 : K))), ((((4 : K) * c₁ * c₁ * c₁)) / ((9 : K))), ((((8 : K) * c₁ * c₁ * c₁ * c₁)) / ((27 : K)))]⟩,
       ⟨1, 0, [c₂]⟩,
       ⟨1, 0, [(1 : K)]⟩,
       ⟨4, 0, [c₁, (((-(2 : K) * c₁ * c₁)) / ((3 : K))), ((((4 : K) * c₁ * c₁ * c₁)) / ((9 : K))), (((-(8 : K) * c₁ * c₁ * c₁ * c₁)) / ((27 : K)))]⟩,
       ⟨4, 0, [c₂, ((((2 : K) * (v₂ : K) * c₁ * c₂)) / ((3 : K))), ((((2 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₂ - (2 : K) * (v₂ : K) * c₁ * c₁ * c₂)) / ((9 : K))), ((((4 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂ - (12 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂ + (8 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂)) / ((81 : K)))]⟩,
       ⟨1, 0, [(1 : K)]⟩,
       ⟨4, 0, [c₁, ((((2 : K) * c₁ * c₁)) / ((3 : K))), ((((4 : K) * c₁ * c₁ * c₁)) / ((9 : K))), ((((8 : K) * c₁ * c₁ * c₁ * c₁)) / ((27 : K)))]⟩,
       ⟨4, 0, [c₂, (((-(2 : K) * (v₂ : K) * c₁ * c₂)) / ((3 : K))), ((((2 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₂ - (2 : K) * (v₂ : K) * c₁ * c₁ * c₂)) / ((9 : K))), (((-(4 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂ + (12 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂ - (8 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂)) / ((81 : K)))]⟩,
       ⟨4, 0, [(1 : K), (((-(4 : K) * (v₂ : K) * c₁ - (4 : K) * c₁)) / ((3 : K))), ((((8 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ + (12 : K) * (v₂ : K) * c₁ * c₁ + (4 : K) * c₁ * c₁)) / ((9 : K))), (((-(32 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ - (48 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ - (16 : K) * (v₂ : K) * c₁ * c₁ * c₁)) / ((81 : K)))]⟩,
       ⟨4, 1, [((((3 : K) * c₁)) / (c₂))]⟩,
       ⟨1, 1, [(3 : K)]⟩,
       ⟨1, 2, [((((9 : K) * c₁)) / ((2 : K) * c₂))]⟩,
       ⟨4, 1, [(((-(4 : K) * c₁ * c₁)) / ((3 : K) * c₂ * c₂)), ((((8 : K) * c₁ * c₁ * c₁)) / ((9 : K) * c₂ * c₂)), (((-(16 : K) * c₁ * c₁ * c₁ * c₁)) / ((27 : K) * c₂ * c₂)), ((((32 : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / ((81 : K) * c₂ * c₂))]⟩,
       ⟨4, 1, [(((-(4 : K) * c₁)) / ((3 : K) * c₂)), (((-(8 : K) * (v₂ : K) * c₁ * c₁)) / ((9 : K) * c₂)), (((-(8 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ + (8 : K) * (v₂ : K) * c₁ * c₁ * c₁)) / ((27 : K) * c₂)), (((-(16 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (48 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (32 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁)) / ((243 : K) * c₂))]⟩,
       ⟨4, 0, [(((c₁ * c₁)) / ((3 : K) * c₂ * c₂)), (((-(4 : K) * (v₂ : K) * c₁ * c₁ * c₁ - (4 : K) * c₁ * c₁ * c₁)) / ((9 : K) * c₂ * c₂)), ((((8 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (12 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (4 : K) * c₁ * c₁ * c₁ * c₁)) / ((27 : K) * c₂ * c₂)), (((-(32 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (48 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (16 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / ((243 : K) * c₂ * c₂))]⟩,
       ⟨4, 0, [(((-c₁ * c₁ * c₁)) / ((3 : K) * c₂ * c₂ * c₂)), ((((2 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (2 : K) * c₁ * c₁ * c₁ * c₁)) / ((9 : K) * c₂ * c₂ * c₂)), (((-(2 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (2 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / ((27 : K) * c₂ * c₂ * c₂)), ((((4 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (4 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / ((243 : K) * c₂ * c₂ * c₂))]⟩,
       ⟨4, 0, [(((-(2 : K) * c₁ * c₁)) / ((3 : K) * c₂ * c₂))]⟩,
       ⟨4, 1, [((((4 : K) * c₁ * c₁ * c₁ * c₁)) / ((9 : K) * c₂ * c₂ * c₂ * c₂)), (((-(8 : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / ((27 : K) * c₂ * c₂ * c₂ * c₂)), ((((16 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (32 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / ((81 : K) * c₂ * c₂ * c₂ * c₂)), (((-(32 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (64 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / ((243 : K) * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨4, 2, [((((2 : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / ((3 : K) * c₂ * c₂ * c₂ * c₂ * c₂)), (((-(8 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (12 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / ((9 : K) * c₂ * c₂ * c₂ * c₂ * c₂)), ((((16 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (40 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (32 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / ((27 : K) * c₂ * c₂ * c₂ * c₂ * c₂)), (((-(64 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (192 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (272 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (192 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / ((243 : K) * c₂ * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨4, 2, [(((-(4 : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / ((3 : K) * c₂ * c₂ * c₂ * c₂ * c₂)), ((((8 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / ((9 : K) * c₂ * c₂ * c₂ * c₂ * c₂)), (((-(16 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (32 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / ((27 : K) * c₂ * c₂ * c₂ * c₂ * c₂)), ((((32 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (64 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / ((81 : K) * c₂ * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨4, 2, [(((-(2 : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / ((3 : K) * c₂ * c₂ * c₂ * c₂ * c₂)), ((((4 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / ((9 : K) * c₂ * c₂ * c₂ * c₂ * c₂)), (((-(8 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (16 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / ((27 : K) * c₂ * c₂ * c₂ * c₂ * c₂)), ((((16 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (32 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / ((81 : K) * c₂ * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨4, 2, [((((2 : K) * c₁ * c₁ * c₁ * c₁)) / ((3 : K) * c₂ * c₂ * c₂ * c₂)), (((-(4 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (8 : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / ((9 : K) * c₂ * c₂ * c₂ * c₂)), ((((4 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (4 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (8 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / ((27 : K) * c₂ * c₂ * c₂ * c₂)), (((-(8 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (24 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (80 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / ((243 : K) * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨4, 2, [((((2 : K) * c₁ * c₁ * c₁ * c₁)) / ((3 : K) * c₂ * c₂ * c₂ * c₂)), (((-(4 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (8 : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / ((9 : K) * c₂ * c₂ * c₂ * c₂)), ((((4 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (4 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (8 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / ((27 : K) * c₂ * c₂ * c₂ * c₂)), (((-(8 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (24 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (80 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / ((243 : K) * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨4, 0, [(2 : K), ((((8 : K) * (v₂ : K) * c₁ + (8 : K) * c₁)) / ((3 : K))), ((((16 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ + (48 : K) * (v₂ : K) * c₁ * c₁ + (32 : K) * c₁ * c₁)) / ((9 : K))), ((((64 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ + (384 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ + (608 : K) * (v₂ : K) * c₁ * c₁ * c₁ + (288 : K) * c₁ * c₁ * c₁)) / ((81 : K)))]⟩,
       ⟨4, 0, [(1 : K), ((((4 : K) * (v₂ : K) * c₁ + (4 : K) * c₁)) / ((3 : K))), ((((8 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ + (24 : K) * (v₂ : K) * c₁ * c₁ + (16 : K) * c₁ * c₁)) / ((9 : K))), ((((32 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ + (192 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ + (304 : K) * (v₂ : K) * c₁ * c₁ * c₁ + (144 : K) * c₁ * c₁ * c₁)) / ((81 : K)))]⟩,
       ⟨4, 0, [(((-c₂)) / (c₁)), (((-(2 : K) * (v₂ : K) * c₂ - (2 : K) * c₂)) / ((3 : K))), (((-(2 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₂ - (2 : K) * (v₂ : K) * c₁ * c₂)) / ((9 : K))), (((-(4 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₂ + (4 : K) * (v₂ : K) * c₁ * c₁ * c₂)) / ((81 : K)))]⟩,
       ⟨2, 0, [(((1 : K)) / ((2 : K))), (((-(2 : K) * (v₂ : K) * c₁ - (2 : K) * c₁)) / ((3 : K)))]⟩,
       ⟨2, 0, [(1 : K), (((-(4 : K) * (v₂ : K) * c₁ - (4 : K) * c₁)) / ((3 : K)))]⟩,
       ⟨4, 0, [(((-c₁)) / (c₂)), ((((2 : K) * (v₂ : K) * c₁ * c₁ + (2 : K) * c₁ * c₁)) / ((3 : K) * c₂)), (((-(2 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ - (6 : K) * (v₂ : K) * c₁ * c₁ * c₁ - (4 : K) * c₁ * c₁ * c₁)) / ((9 : K) * c₂)), ((((4 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (24 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (44 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (24 : K) * c₁ * c₁ * c₁ * c₁)) / ((81 : K) * c₂))]⟩,
       ⟨⟨2, 2, [(3 : K), (-(4 : K) * (v₂ : K) * c₁ - (4 : K) * c₁)]⟩, ⟨2, 2, [(-(3 : K) * c₁), ((4 : K) * (v₂ : K) * c₁ * c₁ + (4 : K) * c₁ * c₁)]⟩, ⟨2, 1, [(((3 : K)) / ((2 : K) * c₂)), (((-(2 : K) * (v₂ : K) * c₁ - (3 : K) * c₁)) / (c₂))]⟩, ⟨2, 1, [(((-(3 : K) * c₁)) / ((2 : K) * c₂)), ((((2 : K) * (v₂ : K) * c₁ * c₁ + (2 : K) * c₁ * c₁)) / (c₂))]⟩⟩,
       ⟨⟨4, 0, [(2 : K), ((((8 : K) * (v₂ : K) * c₁ + (8 : K) * c₁)) / ((3 : K))), ((((16 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ + (48 : K) * (v₂ : K) * c₁ * c₁ + (32 : K) * c₁ * c₁)) / ((9 : K))), ((((64 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ + (384 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ + (608 : K) * (v₂ : K) * c₁ * c₁ * c₁ + (288 : K) * c₁ * c₁ * c₁)) / ((81 : K)))]⟩, ⟨4, -1, [((((3 : K) * c₂)) / ((2 : K))), ((v₂ : K) * c₁ * c₂ + (2 : K) * c₁ * c₂), ((((v₂ : K) * (v₂ : K) * c₁ * c₁ * c₂ + (9 : K) * (v₂ : K) * c₁ * c₁ * c₂ + (8 : K) * c₁ * c₁ * c₂)) / ((3 : K))), ((((2 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂ + (42 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂ + (112 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂ + (72 : K) * c₁ * c₁ * c₁ * c₂)) / ((27 : K)))]⟩, ⟨4, 1, [(((-(4 : K) * c₁)) / ((3 : K) * c₂ * c₂))]⟩, ⟨4, 0, [(((-c₁)) / (c₂)), ((((2 : K) * (v₂ : K) * c₁ * c₁ + (2 : K) * c₁ * c₁)) / ((3 : K) * c₂)), (((-(2 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ - (6 : K) * (v₂ : K) * c₁ * c₁ * c₁ - (4 : K) * c₁ * c₁ * c₁)) / ((9 : K) * c₂)), ((((4 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (24 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (44 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (24 : K) * c₁ * c₁ * c₁ * c₁)) / ((81 : K) * c₂))]⟩⟩,
       ⟨⟨4, 0, [(1 : K), ((((4 : K) * (v₂ : K) * c₁ + (4 : K) * c₁)) / ((3 : K))), ((((8 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ + (24 : K) * (v₂ : K) * c₁ * c₁ + (16 : K) * c₁ * c₁)) / ((9 : K))), ((((32 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ + (192 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ + (304 : K) * (v₂ : K) * c₁ * c₁ * c₁ + (144 : K) * c₁ * c₁ * c₁)) / ((81 : K)))]⟩, ⟨4, 0, [(((-c₁)) / ((3 : K))), (((-(4 : K) * (v₂ : K) * c₁ * c₁ - (4 : K) * c₁ * c₁)) / ((9 : K))), (((-(8 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ - (24 : K) * (v₂ : K) * c₁ * c₁ * c₁ - (16 : K) * c₁ * c₁ * c₁)) / ((27 : K))), (((-(32 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (192 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (304 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (144 : K) * c₁ * c₁ * c₁ * c₁)) / ((243 : K)))]⟩, ⟨4, 0, [(((1 : K)) / (c₂)), ((((2 : K) * (v₂ : K) * c₁)) / ((3 : K) * c₂)), ((((2 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ - (2 : K) * (v₂ : K) * c₁ * c₁ - (4 : K) * c₁ * c₁)) / ((9 : K) * c₂)), ((((4 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ - (12 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ - (16 : K) * (v₂ : K) * c₁ * c₁ * c₁)) / ((81 : K) * c₂))]⟩, ⟨4, 0, [(((-c₁)) / ((3 : K) * c₂)), (((-(2 : K) * (v₂ : K) * c₁ * c₁ - (2 : K) * c₁ * c₁)) / ((9 : K) * c₂)), (((-(2 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ - (2 : K) * (v₂ : K) * c₁ * c₁ * c₁)) / ((27 : K) * c₂)), (((-(4 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (4 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁)) / ((243 : K) * c₂))]⟩⟩⟩ := by
  dsimp (config := { zeta := true, beta := true, iota := true, proj := true }) only [B1StepStgCond]
  subst hv1
  try generalize h__d5 : (((6 : K) * c₁ * (c₂ * c₂) * (s * s) * ((v₂ : K) * (v₂ : K))) + ((12 : K) * c₁ * (c₂ * c₂) * (s * s) * (v₂ : K)) + ((6 : K) * c₁ * (c₂ * c₂) * (s * s)) - (1 : K)) = d__5 at *
  try generalize h__d3 : (((3 : K) * c₁ * (c₂ * c₂) * (s * s) * ((v₂ : K) * (v₂ : K))) + ((6 : K) * c₁ * (c₂ * c₂) * (s * s) * (v₂ : K)) + ((3 : K) * c₁ * (c₂ * c₂) * (s * s)) - (2 : K)) = d__3 at *
  try generalize h__d4 : (((4 : K) * c₁ * (c₂ * c₂) * (s * s) * ((v₂ : K) * (v₂ : K))) + ((8 : K) * c₁ * (c₂ * c₂) * (s * s) * (v₂ : K)) + ((4 : K) * c₁ * (c₂ * c₂) * (s * s)) + (1 : K)) = d__4 at *
  try generalize h__d7 : ((c₁ * (c₂ * c₂) * (s * s) * ((v₂ : K) * (v₂ : K))) + ((2 : K) * c₁ * (c₂ * c₂) * (s * s) * (v₂ : K)) + (c₁ * (c₂ * c₂) * (s * s)) + (1 : K)) = d__7 at *
  try generalize h__d2 : (((12 : K) * s) + (1 : K)) = d__2 at *
  try generalize h__d6 : (((9 : K) * s) - (2 : K)) = d__6 at *
  try generalize h__d1 : ((v₂ : K) + (1 : K)) = d__1 at *
  refine ⟨⟨by b1_om, by b1_om, by b1_om, by b1_om, by b1_om, by b1_om,
      by b1_om, by b1_om, by b1_om, by b1_om, by b1_om, by b1_om, by b1_om, by b1_om,
      by b1_om, by b1_om, by b1_om, by b1_om⟩,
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
private theorem cHD1_eq2_R1_cond {K : Type u} [Field K] [CharZero K]
    (v₁ v₂ v₃ : ℤ) {c₁ c₂ s : K}
    (hc1 : c₁ ≠ 0) (hc2 : c₂ ≠ 0) (hs : s ≠ 0)
    (hv1 : v₁ = -1)
    (hv2 : 0 ≤ v₂)
    (hv3 : v₃ = 2 * v₂ + 2)
    (hv_nz1 : ((v₂ : K) + (1 : K)) ≠ 0)
    (hs_nz1 : (((12 : K) * s) + (1 : K)) ≠ 0)
    (hs_nz2 : (((3 : K) * c₁ * (c₂ * c₂) * (s * s) * ((v₂ : K) * (v₂ : K))) + ((6 : K) * c₁ * (c₂ * c₂) * (s * s) * (v₂ : K)) + ((3 : K) * c₁ * (c₂ * c₂) * (s * s)) - (2 : K)) ≠ 0)
    (hs_nz3 : (((4 : K) * c₁ * (c₂ * c₂) * (s * s) * ((v₂ : K) * (v₂ : K))) + ((8 : K) * c₁ * (c₂ * c₂) * (s * s) * (v₂ : K)) + ((4 : K) * c₁ * (c₂ * c₂) * (s * s)) + (1 : K)) ≠ 0)
    (hs_nz4 : (((6 : K) * c₁ * (c₂ * c₂) * (s * s) * ((v₂ : K) * (v₂ : K))) + ((12 : K) * c₁ * (c₂ * c₂) * (s * s) * (v₂ : K)) + ((6 : K) * c₁ * (c₂ * c₂) * (s * s)) - (1 : K)) ≠ 0)
    (hs_nz5 : (((9 : K) * s) - (2 : K)) ≠ 0)
    (hs_nz6 : ((c₁ * (c₂ * c₂) * (s * s) * ((v₂ : K) * (v₂ : K))) + ((2 : K) * c₁ * (c₂ * c₂) * (s * s) * (v₂ : K)) + (c₁ * (c₂ * c₂) * (s * s)) + (1 : K)) ≠ 0) :
    B1StepStgCond ⟨.XE (.TL), .XR, .XE (.TL), .XL, .XL, .XE (.TR), .XL, .XL, .XR, .XE (.TE 0), .XE (.TE 0), .XL, .XE (.TE 0), .XL, .XL, .XL⟩ (-1) (v₂) (2 * v₂ + 2) (c₁) c₂
      ⟨(-v₁ - 1), (-v₁ - 1), (-v₂), (-v₂ - 1)⟩ ⟨(-v₁ - 1), (-v₁ - 1), (-v₂), (-v₂ - 1)⟩ ⟨(-v₃), (-v₃), (-v₂), (-v₂ - 1)⟩
      ⟨⟨5, 1, [(1 : K)]⟩, ⟨4, 1, [(((-c₁)) / ((3 : K)))]⟩, ⟨5, 0, [(((2 : K)) / (c₂))]⟩, ⟨4, 0, [(((-(2 : K) * c₁)) / ((3 : K) * c₂))]⟩⟩
      ⟨⟨5, 1, [(1 : K)]⟩, ⟨4, 1, [(((-c₁)) / ((4 : K)))]⟩, ⟨5, 0, [(((3 : K)) / (c₂))]⟩, ⟨4, 0, [(((-(3 : K) * c₁)) / ((4 : K) * c₂))]⟩⟩
      ⟨⟨4, 0, [(1 : K), ((((4 : K) * (v₂ : K) * c₁ + (4 : K) * c₁)) / ((3 : K))), ((((8 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ + (24 : K) * (v₂ : K) * c₁ * c₁ + (16 : K) * c₁ * c₁)) / ((9 : K))), ((((32 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ + (192 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ + (304 : K) * (v₂ : K) * c₁ * c₁ * c₁ + (144 : K) * c₁ * c₁ * c₁)) / ((81 : K)))]⟩, ⟨4, 0, [(((-c₁)) / ((3 : K))), (((-(4 : K) * (v₂ : K) * c₁ * c₁ - (4 : K) * c₁ * c₁)) / ((9 : K))), (((-(8 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ - (24 : K) * (v₂ : K) * c₁ * c₁ * c₁ - (16 : K) * c₁ * c₁ * c₁)) / ((27 : K))), (((-(32 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (192 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (304 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (144 : K) * c₁ * c₁ * c₁ * c₁)) / ((243 : K)))]⟩, ⟨4, 0, [(((1 : K)) / (c₂)), ((((2 : K) * (v₂ : K) * c₁)) / ((3 : K) * c₂)), ((((2 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ - (2 : K) * (v₂ : K) * c₁ * c₁ - (4 : K) * c₁ * c₁)) / ((9 : K) * c₂)), ((((4 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ - (12 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ - (16 : K) * (v₂ : K) * c₁ * c₁ * c₁)) / ((81 : K) * c₂))]⟩, ⟨4, 0, [(((-c₁)) / ((3 : K) * c₂)), (((-(2 : K) * (v₂ : K) * c₁ * c₁ - (2 : K) * c₁ * c₁)) / ((9 : K) * c₂)), (((-(2 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ - (2 : K) * (v₂ : K) * c₁ * c₁ * c₁)) / ((27 : K) * c₂)), (((-(4 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (4 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁)) / ((243 : K) * c₂))]⟩⟩
      ⟨(-2 * v₁ + v₃ - 2), (-2 * v₁ + v₃ - 2), (-v₂), (-v₂ - 1)⟩ ⟨(-v₃), (v₂ - v₃ + 1), (-v₁ - 2 * v₂ - 2), (-v₂ - 1)⟩ ⟨(-v₃), (-v₃), (-v₂), (-v₂ - 1)⟩
      ⟨⟨4, 1, [(((-(2 : K) * c₁)) / ((3 : K) * c₂))]⟩,
       ⟨4, 1, [(((-(3 : K) * c₁)) / ((4 : K) * c₂))]⟩,
       ⟨4, 0, [(((-c₁)) / ((3 : K) * c₂)), (((-(2 : K) * (v₂ : K) * c₁ * c₁ - (2 : K) * c₁ * c₁)) / ((3 : K) * c₂)), (((-(6 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ - (14 : K) * (v₂ : K) * c₁ * c₁ * c₁ - (8 : K) * c₁ * c₁ * c₁)) / ((9 : K) * c₂)), (((-(36 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (144 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (188 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (80 : K) * c₁ * c₁ * c₁ * c₁)) / ((81 : K) * c₂))]⟩,
       ⟨4, 2, [(1 : K)]⟩,
       ⟨4, 0, [(((2 : K)) / (c₂)), ((((8 : K) * (v₂ : K) * c₁ + (5 : K) * c₁)) / ((3 : K) * c₂)), ((((16 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ + (36 : K) * (v₂ : K) * c₁ * c₁ + (20 : K) * c₁ * c₁)) / ((9 : K) * c₂)), ((((64 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ + (312 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ + (392 : K) * (v₂ : K) * c₁ * c₁ * c₁ + (144 : K) * c₁ * c₁ * c₁)) / ((81 : K) * c₂))]⟩,
       ⟨4, 1, [(((-c₁)) / (c₂ * c₂)), (((-(2 : K) * (v₂ : K) * c₁ * c₁ - (2 : K) * c₁ * c₁)) / ((3 : K) * c₂ * c₂)), (((-(2 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ - (2 : K) * (v₂ : K) * c₁ * c₁ * c₁)) / ((9 : K) * c₂ * c₂)), (((-(4 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (4 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁)) / ((81 : K) * c₂ * c₂))]⟩,
       ⟨4, 0, [(((-(2 : K) * c₁)) / ((3 : K) * c₂ * c₂)), (((-(4 : K) * (v₂ : K) * c₁ * c₁ + (3 : K) * c₁ * c₁)) / ((9 : K) * c₂ * c₂)), (((-(4 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ + (10 : K) * (v₂ : K) * c₁ * c₁ * c₁ + (14 : K) * c₁ * c₁ * c₁)) / ((27 : K) * c₂ * c₂)), (((-(8 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (42 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (50 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁)) / ((243 : K) * c₂ * c₂))]⟩,
       ⟨4, 0, [(((c₁ * c₁)) / ((4 : K) * c₂ * c₂)), ((((v₂ : K) * c₁ * c₁ * c₁ + c₁ * c₁ * c₁)) / ((6 : K) * c₂ * c₂)), ((((v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (v₂ : K) * c₁ * c₁ * c₁ * c₁)) / ((18 : K) * c₂ * c₂)), ((((v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / ((81 : K) * c₂ * c₂))]⟩,
       ⟨4, 2, [(((-(2 : K) * c₁)) / ((3 : K) * c₂)), (((-(8 : K) * (v₂ : K) * c₁ * c₁ - (8 : K) * c₁ * c₁)) / ((9 : K) * c₂)), (((-(16 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ - (48 : K) * (v₂ : K) * c₁ * c₁ * c₁ - (32 : K) * c₁ * c₁ * c₁)) / ((27 : K) * c₂)), (((-(64 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (384 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (608 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (288 : K) * c₁ * c₁ * c₁ * c₁)) / ((243 : K) * c₂))]⟩,
       ⟨4, 0, [(((-c₁ * c₁ * c₁)) / ((6 : K) * c₂ * c₂ * c₂)), (((-(v₂ : K) * c₁ * c₁ * c₁ * c₁ - c₁ * c₁ * c₁ * c₁)) / ((3 : K) * c₂ * c₂ * c₂)), (((-(3 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (7 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (4 : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / ((9 : K) * c₂ * c₂ * c₂)), (((-(18 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (72 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (94 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (40 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / ((81 : K) * c₂ * c₂ * c₂))]⟩,
       ⟨4, 2, [(((-c₁ * c₁ * c₁)) / ((12 : K) * c₂ * c₂)), (((-(v₂ : K) * c₁ * c₁ * c₁ * c₁ - c₁ * c₁ * c₁ * c₁)) / ((18 : K) * c₂ * c₂)), (((-(v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / ((54 : K) * c₂ * c₂)), (((-(v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / ((243 : K) * c₂ * c₂))]⟩,
       ⟨4, 2, [(((c₁ * c₁)) / ((4 : K) * c₂)), ((((v₂ : K) * c₁ * c₁ * c₁ + c₁ * c₁ * c₁)) / ((3 : K) * c₂)), ((((2 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (6 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (4 : K) * c₁ * c₁ * c₁ * c₁)) / ((9 : K) * c₂)), ((((8 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (48 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (76 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (36 : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / ((81 : K) * c₂))]⟩,
       ⟨4, 1, [(((-c₁ * c₁)) / ((6 : K) * c₂)), (((-(8 : K) * (v₂ : K) * c₁ * c₁ * c₁ - (11 : K) * c₁ * c₁ * c₁)) / ((36 : K) * c₂)), (((-(4 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (15 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (11 : K) * c₁ * c₁ * c₁ * c₁)) / ((27 : K) * c₂)), (((-(16 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (114 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (206 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (108 : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / ((243 : K) * c₂))]⟩,
       ⟨4, 2, [(((-c₁ * c₁ * c₁)) / ((6 : K) * c₂ * c₂ * c₂)), (((-(v₂ : K) * c₁ * c₁ * c₁ * c₁ - c₁ * c₁ * c₁ * c₁)) / ((3 : K) * c₂ * c₂ * c₂)), (((-(3 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (7 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (4 : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / ((9 : K) * c₂ * c₂ * c₂)), (((-(18 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (72 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (94 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (40 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / ((81 : K) * c₂ * c₂ * c₂))]⟩,
       ⟨4, 2, [(((-c₁)) / ((3 : K)))]⟩,
       ⟨4, 0, [(((-(2 : K) * c₁)) / ((3 : K) * c₂)), (((-(8 : K) * (v₂ : K) * c₁ * c₁ - (8 : K) * c₁ * c₁)) / ((9 : K) * c₂)), (((-(16 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ - (48 : K) * (v₂ : K) * c₁ * c₁ * c₁ - (32 : K) * c₁ * c₁ * c₁)) / ((27 : K) * c₂)), (((-(64 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (384 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (608 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (288 : K) * c₁ * c₁ * c₁ * c₁)) / ((243 : K) * c₂))]⟩,
       ⟨4, -1, [(((-c₂ * c₂)) / (c₁)), ((((4 : K) * (v₂ : K) * c₂ * c₂ + c₂ * c₂)) / ((6 : K))), (((-(2 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₂ * c₂ - (3 : K) * (v₂ : K) * c₁ * c₂ * c₂ - c₁ * c₂ * c₂)) / ((9 : K))), ((((4 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₂ * c₂ + (15 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₂ * c₂ + (17 : K) * (v₂ : K) * c₁ * c₁ * c₂ * c₂ + (6 : K) * c₁ * c₁ * c₂ * c₂)) / ((81 : K)))]⟩,
       ⟨4, 0, [(((-(3 : K) * c₁)) / ((8 : K)))]⟩,
       ⟨4, 0, [(1 : K), (((-c₁)) / ((2 : K)))]⟩,
       ⟨4, 0, [(1 : K), ((c₁) / ((2 : K)))]⟩,
       ⟨4, 0, [(1 : K), (((-(7 : K) * c₁)) / ((6 : K)))]⟩,
       ⟨4, 0, [c₁, (((c₁ * c₁)) / ((2 : K))), (((c₁ * c₁ * c₁)) / ((4 : K))), (((c₁ * c₁ * c₁ * c₁)) / ((8 : K)))]⟩,
       ⟨4, 0, [c₂, (((-(v₂ : K) * c₁ * c₂)) / ((2 : K))), ((((v₂ : K) * (v₂ : K) * c₁ * c₁ * c₂ - (v₂ : K) * c₁ * c₁ * c₂)) / ((8 : K))), (((-(v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂ + (3 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂ - (2 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂)) / ((48 : K)))]⟩,
       ⟨1, 0, [(1 : K)]⟩,
       ⟨4, 0, [c₁, (((-c₁ * c₁)) / ((2 : K))), (((c₁ * c₁ * c₁)) / ((4 : K))), (((-c₁ * c₁ * c₁ * c₁)) / ((8 : K)))]⟩,
       ⟨4, 0, [c₂, ((((v₂ : K) * c₁ * c₂)) / ((2 : K))), ((((v₂ : K) * (v₂ : K) * c₁ * c₁ * c₂ - (v₂ : K) * c₁ * c₁ * c₂)) / ((8 : K))), ((((v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂ - (3 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂ + (2 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂)) / ((48 : K)))]⟩,
       ⟨1, 0, [(1 : K)]⟩,
       ⟨4, 0, [c₁, ((((7 : K) * c₁ * c₁)) / ((6 : K))), ((((49 : K) * c₁ * c₁ * c₁)) / ((36 : K))), ((((343 : K) * c₁ * c₁ * c₁ * c₁)) / ((216 : K)))]⟩,
       ⟨4, 0, [c₂, (((-(7 : K) * (v₂ : K) * c₁ * c₂)) / ((6 : K))), ((((49 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₂ - (49 : K) * (v₂ : K) * c₁ * c₁ * c₂)) / ((72 : K))), (((-(343 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂ + (1029 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂ - (686 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂)) / ((1296 : K)))]⟩,
       ⟨4, 0, [(1 : K), (((-(7 : K) * (v₂ : K) * c₁ - (7 : K) * c₁)) / ((3 : K))), ((((98 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ + (147 : K) * (v₂ : K) * c₁ * c₁ + (49 : K) * c₁ * c₁)) / ((36 : K))), (((-(686 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ - (1029 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ - (343 : K) * (v₂ : K) * c₁ * c₁ * c₁)) / ((324 : K)))]⟩,
       ⟨4, 0, [((((2 : K) * c₁)) / (c₂)), ((((8 : K) * (v₂ : K) * c₁ * c₁ + (8 : K) * c₁ * c₁)) / ((3 : K) * c₂)), ((((16 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ + (48 : K) * (v₂ : K) * c₁ * c₁ * c₁ + (32 : K) * c₁ * c₁ * c₁)) / ((9 : K) * c₂)), ((((64 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (384 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (608 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (288 : K) * c₁ * c₁ * c₁ * c₁)) / ((81 : K) * c₂))]⟩,
       ⟨4, 0, [(2 : K), ((((5 : K) * (v₂ : K) * c₁ + (5 : K) * c₁)) / ((3 : K))), ((((25 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ + (105 : K) * (v₂ : K) * c₁ * c₁ + (80 : K) * c₁ * c₁)) / ((36 : K))), ((((125 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ + (1200 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ + (2227 : K) * (v₂ : K) * c₁ * c₁ * c₁ + (1152 : K) * c₁ * c₁ * c₁)) / ((648 : K)))]⟩,
       ⟨4, 0, [((((4 : K) * c₁)) / ((3 : K) * c₂)), ((((26 : K) * (v₂ : K) * c₁ * c₁ + (26 : K) * c₁ * c₁)) / ((9 : K) * c₂)), ((((169 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ + (457 : K) * (v₂ : K) * c₁ * c₁ * c₁ + (288 : K) * c₁ * c₁ * c₁)) / ((54 : K) * c₂)), ((((2197 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (11232 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (16331 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (7296 : K) * c₁ * c₁ * c₁ * c₁)) / ((972 : K) * c₂))]⟩,
       ⟨4, 1, [(((-c₁ * c₁)) / (c₂ * c₂)), (((-(4 : K) * (v₂ : K) * c₁ * c₁ * c₁ - c₁ * c₁ * c₁)) / ((6 : K) * c₂ * c₂)), (((-(8 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (4 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (3 : K) * c₁ * c₁ * c₁ * c₁)) / ((36 : K) * c₂ * c₂)), (((-(32 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (72 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (4 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (27 : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / ((648 : K) * c₂ * c₂))]⟩,
       ⟨4, 1, [(((-c₁)) / (c₂)), (((-(7 : K) * (v₂ : K) * c₁ * c₁ - (4 : K) * c₁ * c₁)) / ((6 : K) * c₂)), (((-(49 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ - (31 : K) * (v₂ : K) * c₁ * c₁ * c₁)) / ((72 : K) * c₂)), (((-(343 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (63 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (118 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁)) / ((1296 : K) * c₂))]⟩,
       ⟨4, 0, [(((c₁ * c₁)) / ((4 : K) * c₂ * c₂)), (((-(5 : K) * (v₂ : K) * c₁ * c₁ * c₁ - (5 : K) * c₁ * c₁ * c₁)) / ((12 : K) * c₂ * c₂)), ((((50 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (43 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (7 : K) * c₁ * c₁ * c₁ * c₁)) / ((144 : K) * c₂ * c₂)), (((-(250 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (105 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (649 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (294 : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / ((1296 : K) * c₂ * c₂))]⟩,
       ⟨4, 0, [(((-c₁ * c₁ * c₁)) / ((6 : K) * c₂ * c₂ * c₂)), (((-(v₂ : K) * c₁ * c₁ * c₁ * c₁ - c₁ * c₁ * c₁ * c₁)) / ((36 : K) * c₂ * c₂ * c₂)), (((-(v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (79 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (80 : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / ((432 : K) * c₂ * c₂ * c₂)), (((-(v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (240 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (913 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (672 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / ((7776 : K) * c₂ * c₂ * c₂))]⟩,
       ⟨4, 0, [(((-(5 : K) * c₁ * c₁)) / ((12 : K) * c₂ * c₂)), (((-(5 : K) * (v₂ : K) * c₁ * c₁ * c₁ - (5 : K) * c₁ * c₁ * c₁)) / ((18 : K) * c₂ * c₂)), (((-(5 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (5 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁)) / ((54 : K) * c₂ * c₂)), (((-(5 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (5 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / ((243 : K) * c₂ * c₂))]⟩,
       ⟨4, 1, [(((c₁ * c₁ * c₁ * c₁)) / ((4 : K) * c₂ * c₂ * c₂ * c₂)), ((((8 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (5 : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / ((24 : K) * c₂ * c₂ * c₂ * c₂)), ((((96 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (146 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (77 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / ((432 : K) * c₂ * c₂ * c₂ * c₂)), ((((256 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (688 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (1042 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (529 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / ((2592 : K) * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨4, 1, [(((c₁ * c₁ * c₁ * c₁ * c₁)) / ((6 : K) * c₂ * c₂ * c₂ * c₂ * c₂)), ((((2 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / ((36 : K) * c₂ * c₂ * c₂ * c₂ * c₂)), ((((2 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (35 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (28 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / ((216 : K) * c₂ * c₂ * c₂ * c₂ * c₂)), ((((4 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (204 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (499 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (372 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / ((3888 : K) * c₂ * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨4, 1, [(((-c₁ * c₁ * c₁ * c₁ * c₁)) / ((6 : K) * c₂ * c₂ * c₂ * c₂ * c₂)), (((-(34 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (31 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / ((36 : K) * c₂ * c₂ * c₂ * c₂ * c₂)), (((-(335 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (701 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (375 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / ((216 : K) * c₂ * c₂ * c₂ * c₂ * c₂)), (((-(5801 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (20475 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (25198 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (10443 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / ((3888 : K) * c₂ * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨2, 1, [(((-c₁ * c₁ * c₁ * c₁ * c₁)) / ((6 : K) * c₂ * c₂ * c₂ * c₂ * c₂)), (((-(16 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (13 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / ((36 : K) * c₂ * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨4, 1, [(((c₁ * c₁ * c₁ * c₁)) / ((6 : K) * c₂ * c₂ * c₂ * c₂)), ((((5 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (2 : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / ((36 : K) * c₂ * c₂ * c₂ * c₂)), ((((25 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (55 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (62 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / ((432 : K) * c₂ * c₂ * c₂ * c₂)), ((((125 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (975 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (2186 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (1248 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / ((7776 : K) * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨4, 1, [(((c₁ * c₁ * c₁ * c₁)) / ((6 : K) * c₂ * c₂ * c₂ * c₂)), ((((5 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (2 : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / ((36 : K) * c₂ * c₂ * c₂ * c₂)), ((((25 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (55 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (62 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / ((432 : K) * c₂ * c₂ * c₂ * c₂)), ((((125 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (975 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (2186 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (1248 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / ((7776 : K) * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨4, 0, [(1 : K), ((((16 : K) * (v₂ : K) * c₁ + (16 : K) * c₁)) / ((3 : K))), ((((269 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ + (704 : K) * (v₂ : K) * c₁ * c₁ + (435 : K) * c₁ * c₁)) / ((36 : K))), ((((3991 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ + (20430 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ + (31247 : K) * (v₂ : K) * c₁ * c₁ * c₁ + (14808 : K) * c₁ * c₁ * c₁)) / ((648 : K)))]⟩,
       ⟨2, 0, [(1 : K), ((((7 : K) * (v₂ : K) * c₁ + (7 : K) * c₁)) / ((3 : K)))]⟩,
       ⟨4, 0, [(((-c₂)) / (c₁)), (((-(v₂ : K) * c₂ - c₂)) / ((2 : K))), (((-(v₂ : K) * (v₂ : K) * c₁ * c₂ - (v₂ : K) * c₁ * c₂)) / ((8 : K))), (((-(v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₂ + (v₂ : K) * c₁ * c₁ * c₂)) / ((48 : K)))]⟩,
       ⟨2, 0, [(1 : K), (((-(16 : K) * (v₂ : K) * c₁ - (16 : K) * c₁)) / ((3 : K)))]⟩,
       ⟨2, 0, [(1 : K), (((-(7 : K) * (v₂ : K) * c₁ - (7 : K) * c₁)) / ((3 : K)))]⟩,
       ⟨4, 0, [(((-c₁)) / (c₂)), ((((v₂ : K) * c₁ * c₁ + c₁ * c₁)) / ((2 : K) * c₂)), (((-(v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ - (3 : K) * (v₂ : K) * c₁ * c₁ * c₁ - (2 : K) * c₁ * c₁ * c₁)) / ((8 : K) * c₂)), ((((v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (6 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (11 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (6 : K) * c₁ * c₁ * c₁ * c₁)) / ((48 : K) * c₂))]⟩,
       ⟨⟨2, 2, [(1 : K), (((-(16 : K) * (v₂ : K) * c₁ - (16 : K) * c₁)) / ((3 : K)))]⟩, ⟨2, 2, [(((-c₁)) / ((3 : K))), ((((7 : K) * (v₂ : K) * c₁ * c₁ + (7 : K) * c₁ * c₁)) / ((9 : K)))]⟩, ⟨2, 0, [(((2 : K)) / (c₂)), (((-(8 : K) * (v₂ : K) * c₁ - (9 : K) * c₁)) / (c₂))]⟩, ⟨2, 0, [(((-(2 : K) * c₁)) / ((3 : K) * c₂)), ((((2 : K) * (v₂ : K) * c₁ * c₁ + (2 : K) * c₁ * c₁)) / ((3 : K) * c₂))]⟩⟩,
       ⟨⟨4, 0, [(1 : K), ((((16 : K) * (v₂ : K) * c₁ + (16 : K) * c₁)) / ((3 : K))), ((((269 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ + (704 : K) * (v₂ : K) * c₁ * c₁ + (435 : K) * c₁ * c₁)) / ((36 : K))), ((((3991 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ + (20430 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ + (31247 : K) * (v₂ : K) * c₁ * c₁ * c₁ + (14808 : K) * c₁ * c₁ * c₁)) / ((648 : K)))]⟩, ⟨4, -1, [c₂, ((((25 : K) * (v₂ : K) * c₁ * c₂ + (28 : K) * c₁ * c₂)) / ((6 : K))), ((((139 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₂ + (785 : K) * (v₂ : K) * c₁ * c₁ * c₂ + (646 : K) * c₁ * c₁ * c₂)) / ((72 : K))), ((((1045 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂ + (16203 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂ + (37022 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂ + (21864 : K) * c₁ * c₁ * c₁ * c₂)) / ((1296 : K)))]⟩, ⟨4, 1, [(((-c₁)) / (c₂ * c₂)), (((-(2 : K) * (v₂ : K) * c₁ * c₁ - (2 : K) * c₁ * c₁)) / ((3 : K) * c₂ * c₂)), (((-(2 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ - (2 : K) * (v₂ : K) * c₁ * c₁ * c₁)) / ((9 : K) * c₂ * c₂)), (((-(4 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (4 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁)) / ((81 : K) * c₂ * c₂))]⟩, ⟨4, 0, [(((-c₁)) / (c₂)), ((((v₂ : K) * c₁ * c₁ + c₁ * c₁)) / ((2 : K) * c₂)), (((-(v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ - (3 : K) * (v₂ : K) * c₁ * c₁ * c₁ - (2 : K) * c₁ * c₁ * c₁)) / ((8 : K) * c₂)), ((((v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (6 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (11 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (6 : K) * c₁ * c₁ * c₁ * c₁)) / ((48 : K) * c₂))]⟩⟩,
       ⟨⟨1, 0, [(1 : K)]⟩, ⟨1, 0, [(((-(3 : K) * c₁)) / ((8 : K)))]⟩, ⟨1, 0, [(((2 : K)) / ((3 : K) * c₂))]⟩, ⟨1, 0, [(((-c₁)) / ((4 : K) * c₂))]⟩⟩⟩ := by
  dsimp (config := { zeta := true, beta := true, iota := true, proj := true }) only [B1StepStgCond]
  subst hv1
  try generalize h__d5 : (((6 : K) * c₁ * (c₂ * c₂) * (s * s) * ((v₂ : K) * (v₂ : K))) + ((12 : K) * c₁ * (c₂ * c₂) * (s * s) * (v₂ : K)) + ((6 : K) * c₁ * (c₂ * c₂) * (s * s)) - (1 : K)) = d__5 at *
  try generalize h__d3 : (((3 : K) * c₁ * (c₂ * c₂) * (s * s) * ((v₂ : K) * (v₂ : K))) + ((6 : K) * c₁ * (c₂ * c₂) * (s * s) * (v₂ : K)) + ((3 : K) * c₁ * (c₂ * c₂) * (s * s)) - (2 : K)) = d__3 at *
  try generalize h__d4 : (((4 : K) * c₁ * (c₂ * c₂) * (s * s) * ((v₂ : K) * (v₂ : K))) + ((8 : K) * c₁ * (c₂ * c₂) * (s * s) * (v₂ : K)) + ((4 : K) * c₁ * (c₂ * c₂) * (s * s)) + (1 : K)) = d__4 at *
  try generalize h__d7 : ((c₁ * (c₂ * c₂) * (s * s) * ((v₂ : K) * (v₂ : K))) + ((2 : K) * c₁ * (c₂ * c₂) * (s * s) * (v₂ : K)) + (c₁ * (c₂ * c₂) * (s * s)) + (1 : K)) = d__7 at *
  try generalize h__d2 : (((12 : K) * s) + (1 : K)) = d__2 at *
  try generalize h__d6 : (((9 : K) * s) - (2 : K)) = d__6 at *
  try generalize h__d1 : ((v₂ : K) + (1 : K)) = d__1 at *
  refine ⟨⟨by b1_om, by b1_om, by b1_om, by b1_om, by b1_om, by b1_om,
      by b1_om, by b1_om, by b1_om, by b1_om, by b1_om, by b1_om, by b1_om, by b1_om,
      by b1_om, by b1_om, by b1_om, by b1_om⟩,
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
private theorem cHD1_eq2_R2_cond {K : Type u} [Field K] [CharZero K]
    (v₁ v₂ v₃ : ℤ) {c₁ c₂ s : K}
    (hc1 : c₁ ≠ 0) (hc2 : c₂ ≠ 0) (hs : s ≠ 0)
    (hv1 : v₁ = -1)
    (hv2 : 0 ≤ v₂)
    (hv3 : v₃ = 2 * v₂ + 2)
    (hv_nz1 : ((v₂ : K) + (1 : K)) ≠ 0)
    (hs_nz1 : (((12 : K) * s) + (1 : K)) ≠ 0)
    (hs_nz2 : (((3 : K) * c₁ * (c₂ * c₂) * (s * s) * ((v₂ : K) * (v₂ : K))) + ((6 : K) * c₁ * (c₂ * c₂) * (s * s) * (v₂ : K)) + ((3 : K) * c₁ * (c₂ * c₂) * (s * s)) - (2 : K)) ≠ 0)
    (hs_nz3 : (((4 : K) * c₁ * (c₂ * c₂) * (s * s) * ((v₂ : K) * (v₂ : K))) + ((8 : K) * c₁ * (c₂ * c₂) * (s * s) * (v₂ : K)) + ((4 : K) * c₁ * (c₂ * c₂) * (s * s)) + (1 : K)) ≠ 0)
    (hs_nz4 : (((6 : K) * c₁ * (c₂ * c₂) * (s * s) * ((v₂ : K) * (v₂ : K))) + ((12 : K) * c₁ * (c₂ * c₂) * (s * s) * (v₂ : K)) + ((6 : K) * c₁ * (c₂ * c₂) * (s * s)) - (1 : K)) ≠ 0)
    (hs_nz5 : (((9 : K) * s) - (2 : K)) ≠ 0)
    (hs_nz6 : ((c₁ * (c₂ * c₂) * (s * s) * ((v₂ : K) * (v₂ : K))) + ((2 : K) * c₁ * (c₂ * c₂) * (s * s) * (v₂ : K)) + (c₁ * (c₂ * c₂) * (s * s)) + (1 : K)) ≠ 0) :
    B1StepStgCond ⟨.XE (.TL), .XR, .XE (.TL), .XL, .XL, .XE (.TR), .XL, .XL, .XR, .XR, .XE (.TE 2), .XL, .XR, .XL, .XL, .XL⟩ (-1) (v₂) (2 * v₂ + 2) (c₁) c₂
      ⟨(-v₁ - 1), (-v₁ - 1), (-v₂), (-v₂ - 1)⟩ ⟨(-v₃), (v₂ - v₃ + 1), (-v₁ - 2 * v₂ - 2), (-v₂ - 1)⟩ ⟨(-v₃), (v₂ - v₃ + 1), (-v₁ - 2 * v₂ - 2), (-v₂ - 1)⟩
      ⟨⟨5, 1, [s]⟩, ⟨3, 1, [(((-c₁ * s)) / ((2 : K)))]⟩, ⟨5, 0, [(((1 : K)) / (c₂))]⟩, ⟨4, 0, [(((-c₁)) / ((2 : K) * c₂))]⟩⟩
      ⟨⟨4, 0, [(1 : K), ((((16 : K) * (v₂ : K) * c₁ + (16 : K) * c₁)) / ((3 : K))), ((((269 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ + (704 : K) * (v₂ : K) * c₁ * c₁ + (435 : K) * c₁ * c₁)) / ((36 : K))), ((((3991 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ + (20430 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ + (31247 : K) * (v₂ : K) * c₁ * c₁ * c₁ + (14808 : K) * c₁ * c₁ * c₁)) / ((648 : K)))]⟩, ⟨4, -1, [c₂, ((((25 : K) * (v₂ : K) * c₁ * c₂ + (28 : K) * c₁ * c₂)) / ((6 : K))), ((((139 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₂ + (785 : K) * (v₂ : K) * c₁ * c₁ * c₂ + (646 : K) * c₁ * c₁ * c₂)) / ((72 : K))), ((((1045 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂ + (16203 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂ + (37022 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂ + (21864 : K) * c₁ * c₁ * c₁ * c₂)) / ((1296 : K)))]⟩, ⟨4, 1, [(((-c₁)) / (c₂ * c₂)), (((-(2 : K) * (v₂ : K) * c₁ * c₁ - (2 : K) * c₁ * c₁)) / ((3 : K) * c₂ * c₂)), (((-(2 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ - (2 : K) * (v₂ : K) * c₁ * c₁ * c₁)) / ((9 : K) * c₂ * c₂)), (((-(4 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (4 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁)) / ((81 : K) * c₂ * c₂))]⟩, ⟨4, 0, [(((-c₁)) / (c₂)), ((((v₂ : K) * c₁ * c₁ + c₁ * c₁)) / ((2 : K) * c₂)), (((-(v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ - (3 : K) * (v₂ : K) * c₁ * c₁ * c₁ - (2 : K) * c₁ * c₁ * c₁)) / ((8 : K) * c₂)), ((((v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (6 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (11 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (6 : K) * c₁ * c₁ * c₁ * c₁)) / ((48 : K) * c₂))]⟩⟩
      ⟨⟨4, 0, [(2 : K), ((((8 : K) * (v₂ : K) * c₁ + (8 : K) * c₁)) / ((3 : K))), ((((16 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ + (48 : K) * (v₂ : K) * c₁ * c₁ + (32 : K) * c₁ * c₁)) / ((9 : K))), ((((64 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ + (384 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ + (608 : K) * (v₂ : K) * c₁ * c₁ * c₁ + (288 : K) * c₁ * c₁ * c₁)) / ((81 : K)))]⟩, ⟨4, -1, [((((3 : K) * c₂)) / ((2 : K))), ((v₂ : K) * c₁ * c₂ + (2 : K) * c₁ * c₂), ((((v₂ : K) * (v₂ : K) * c₁ * c₁ * c₂ + (9 : K) * (v₂ : K) * c₁ * c₁ * c₂ + (8 : K) * c₁ * c₁ * c₂)) / ((3 : K))), ((((2 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂ + (42 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂ + (112 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂ + (72 : K) * c₁ * c₁ * c₁ * c₂)) / ((27 : K)))]⟩, ⟨4, 1, [(((-(4 : K) * c₁)) / ((3 : K) * c₂ * c₂))]⟩, ⟨4, 0, [(((-c₁)) / (c₂)), ((((2 : K) * (v₂ : K) * c₁ * c₁ + (2 : K) * c₁ * c₁)) / ((3 : K) * c₂)), (((-(2 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ - (6 : K) * (v₂ : K) * c₁ * c₁ * c₁ - (4 : K) * c₁ * c₁ * c₁)) / ((9 : K) * c₂)), ((((4 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (24 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (44 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (24 : K) * c₁ * c₁ * c₁ * c₁)) / ((81 : K) * c₂))]⟩⟩
      ⟨(v₂ + 1), (v₂ + 1), (v₁ + 2), (v₁ + 1)⟩ ⟨(-v₁ - v₂ - v₃ - 2), (-v₁ + v₂ - v₃), (-2 * v₁ - 3 * v₂ - 4), (-v₂ - 1)⟩ ⟨(-v₁ - v₂ - v₃ - 2), (-v₁ - v₃ - 1), (-v₁ - 2 * v₂ - 2), (-v₂ - 1)⟩
      ⟨⟨4, 1, [(((-c₁ * s)) / ((2 : K) * c₂))]⟩,
       ⟨4, 0, [(((-c₁)) / (c₂)), (((-(29 : K) * (v₂ : K) * c₁ * c₁ - (29 : K) * c₁ * c₁)) / ((6 : K) * c₂)), (((-(355 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ - (1051 : K) * (v₂ : K) * c₁ * c₁ * c₁ - (696 : K) * c₁ * c₁ * c₁)) / ((72 : K) * c₂)), (((-(3977 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (26640 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (46015 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (23352 : K) * c₁ * c₁ * c₁ * c₁)) / ((1296 : K) * c₂))]⟩,
       ⟨4, 0, [(((-(2 : K) * c₁)) / (c₂)), (((-(4 : K) * (v₂ : K) * c₁ * c₁ - (4 : K) * c₁ * c₁)) / ((3 : K) * c₂)), (((-(4 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ - (28 : K) * (v₂ : K) * c₁ * c₁ * c₁ - (24 : K) * c₁ * c₁ * c₁)) / ((9 : K) * c₂)), (((-(8 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (144 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (280 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (144 : K) * c₁ * c₁ * c₁ * c₁)) / ((81 : K) * c₂))]⟩,
       ⟨2, 1, [s, ((((16 : K) * (v₂ : K) * c₁ * s + (16 : K) * c₁ * s)) / ((3 : K)))]⟩,
       ⟨2, 0, [(((2 : K)) / (c₂)), ((((16 : K) * (v₂ : K) * c₁ - (9 : K) * c₁ * s + (16 : K) * c₁)) / ((6 : K) * c₂))]⟩,
       ⟨4, 2, [(((c₁ * c₁ * s)) / (c₂ * c₂ * c₂))]⟩,
       ⟨4, 1, [((((2 : K) * c₁ * c₁)) / ((3 : K) * c₂ * c₂ * c₂)), (((-c₁ * c₁ * c₁ * s)) / ((2 : K) * c₂ * c₂ * c₂))]⟩,
       ⟨4, 0, [(((c₁ * c₁)) / (c₂ * c₂)), (((-(7 : K) * (v₂ : K) * c₁ * c₁ * c₁ - (7 : K) * c₁ * c₁ * c₁)) / ((6 : K) * c₂ * c₂)), ((((49 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (123 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (74 : K) * c₁ * c₁ * c₁ * c₁)) / ((72 : K) * c₂ * c₂)), (((-(343 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (1554 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (2261 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (1050 : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / ((1296 : K) * c₂ * c₂))]⟩,
       ⟨4, 1, [(((-c₁ * s)) / (c₂)), (((-(20 : K) * (v₂ : K) * c₁ * c₁ * s - (20 : K) * c₁ * c₁ * s)) / ((3 : K) * c₂)), (((-(557 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * s - (1312 : K) * (v₂ : K) * c₁ * c₁ * c₁ * s - (755 : K) * c₁ * c₁ * c₁ * s)) / ((36 : K) * c₂)), (((-(13775 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s - (57606 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s - (76375 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s - (32544 : K) * c₁ * c₁ * c₁ * c₁ * s)) / ((648 : K) * c₂))]⟩,
       ⟨2, 0, [(((-c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂)), (((-(v₂ : K) * c₁ * c₁ * c₁ * c₁ - c₁ * c₁ * c₁ * c₁)) / ((6 : K) * c₂ * c₂ * c₂))]⟩,
       ⟨2, 1, [(((-c₁ * c₁ * c₁ * s)) / ((2 : K) * c₂ * c₂)), (((-(25 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s - (25 : K) * c₁ * c₁ * c₁ * c₁ * s)) / ((12 : K) * c₂ * c₂))]⟩,
       ⟨4, 0, [(((-(3 : K) * c₁ * s)) / ((2 : K))), (((-(33 : K) * (v₂ : K) * c₁ * c₁ * s - (37 : K) * c₁ * c₁ * s)) / ((4 : K))), (((-(603 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * s - (1891 : K) * (v₂ : K) * c₁ * c₁ * c₁ * s - (1288 : K) * c₁ * c₁ * c₁ * s)) / ((48 : K))), (((-(1077 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s - (7004 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s - (11871 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s - (5944 : K) * c₁ * c₁ * c₁ * c₁ * s)) / ((96 : K)))]⟩,
       ⟨4, -1, [c₁, ((((22 : K) * (v₂ : K) * c₁ * c₁ + (3 : K) * c₁ * c₁ * s + (24 : K) * c₁ * c₁)) / ((4 : K))), ((((603 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ + (297 : K) * (v₂ : K) * c₁ * c₁ * c₁ * s + (1825 : K) * (v₂ : K) * c₁ * c₁ * c₁ + (333 : K) * c₁ * c₁ * c₁ * s + (1222 : K) * c₁ * c₁ * c₁)) / ((72 : K))), ((((6462 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (5427 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s + (40818 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (17019 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s + (67972 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (11592 : K) * c₁ * c₁ * c₁ * c₁ * s + (33616 : K) * c₁ * c₁ * c₁ * c₁)) / ((864 : K)))]⟩,
       ⟨4, 1, [(((-c₁ * c₁ * c₁ * s)) / (c₂ * c₂ * c₂)), (((-(11 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s - (11 : K) * c₁ * c₁ * c₁ * c₁ * s)) / ((2 : K) * c₂ * c₂ * c₂)), (((-(603 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s - (1627 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s - (1024 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s)) / ((72 : K) * c₂ * c₂ * c₂)), (((-(3231 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s - (18600 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s - (29105 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s - (13736 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s)) / ((432 : K) * c₂ * c₂ * c₂))]⟩,
       ⟨2, 1, [(((-c₁ * s)) / ((2 : K))), (((-(8 : K) * (v₂ : K) * c₁ * c₁ * s - (8 : K) * c₁ * c₁ * s)) / ((3 : K)))]⟩,
       ⟨2, 0, [(((-c₁)) / (c₂)), (((-(4 : K) * (v₂ : K) * c₁ * c₁ - (4 : K) * c₁ * c₁)) / ((3 : K) * c₂))]⟩,
       ⟨4, -2, [(((c₂ * c₂ * c₂)) / (s * c₁ * c₁)), ((((3 : K) * c₂ * c₂ * c₂ * s + (2 : K) * c₂ * c₂ * c₂)) / ((4 : K) * c₁ * s)), (((c₂ * c₂ * c₂)) / ((2 : K)))]⟩,
       ⟨4, -1, [((((3 : K) * c₂)) / ((2 : K))), (((-(7 : K) * (v₂ : K) * c₁ * c₂ - (3 : K) * c₁ * c₂)) / ((4 : K))), ((((49 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₂ + (67 : K) * (v₂ : K) * c₁ * c₁ * c₂ + (18 : K) * c₁ * c₁ * c₂)) / ((48 : K))), (((-(343 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂ - (966 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂ - (785 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂ - (162 : K) * c₁ * c₁ * c₁ * c₂)) / ((864 : K)))]⟩,
       ⟨2, 0, [(1 : K), (((-(3 : K) * c₁ * s)) / ((4 : K)))]⟩,
       ⟨4, 0, [(1 : K), ((((3 : K) * c₁ * s + (2 : K) * c₁)) / ((4 : K))), (((c₁ * c₁ * s)) / ((2 : K)))]⟩,
       ⟨4, 0, [(1 : K), (((-(9 : K) * c₁ * s + (8 : K) * c₁)) / ((12 : K))), (((-c₁ * c₁ * s)) / ((2 : K)))]⟩,
       ⟨2, 0, [c₁, ((((3 : K) * c₁ * c₁ * s)) / ((4 : K)))]⟩,
       ⟨1, 0, [c₂]⟩,
       ⟨1, 0, [(1 : K)]⟩,
       ⟨4, 0, [c₁, (((-(3 : K) * c₁ * c₁ * s - (2 : K) * c₁ * c₁)) / ((4 : K))), ((((9 : K) * c₁ * c₁ * c₁ * s * s + (4 : K) * c₁ * c₁ * c₁ * s + (4 : K) * c₁ * c₁ * c₁)) / ((16 : K))), (((-(27 : K) * c₁ * c₁ * c₁ * c₁ * s * s * s - (6 : K) * c₁ * c₁ * c₁ * c₁ * s * s - (4 : K) * c₁ * c₁ * c₁ * c₁ * s - (8 : K) * c₁ * c₁ * c₁ * c₁)) / ((64 : K)))]⟩,
       ⟨4, 0, [c₂, ((((3 : K) * (v₂ : K) * c₁ * c₂ * s + (2 : K) * (v₂ : K) * c₁ * c₂)) / ((4 : K))), ((((9 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₂ * s * s + (12 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₂ * s + (4 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₂ - (9 : K) * (v₂ : K) * c₁ * c₁ * c₂ * s * s + (4 : K) * (v₂ : K) * c₁ * c₁ * c₂ * s - (4 : K) * (v₂ : K) * c₁ * c₁ * c₂)) / ((32 : K))), ((((27 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂ * s * s * s + (54 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂ * s * s + (36 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂ * s + (8 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂ - (81 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂ * s * s * s - (18 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂ * s * s - (12 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂ * s - (24 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂ + (54 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂ * s * s * s - (36 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂ * s * s - (24 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂ * s + (16 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂)) / ((384 : K)))]⟩,
       ⟨1, 0, [(1 : K)]⟩,
       ⟨4, 0, [c₁, ((((9 : K) * c₁ * c₁ * s - (8 : K) * c₁ * c₁)) / ((12 : K))), ((((81 : K) * c₁ * c₁ * c₁ * s * s - (72 : K) * c₁ * c₁ * c₁ * s + (64 : K) * c₁ * c₁ * c₁)) / ((144 : K))), ((((729 : K) * c₁ * c₁ * c₁ * c₁ * s * s * s - (648 : K) * c₁ * c₁ * c₁ * c₁ * s * s + (576 : K) * c₁ * c₁ * c₁ * c₁ * s - (512 : K) * c₁ * c₁ * c₁ * c₁)) / ((1728 : K)))]⟩,
       ⟨4, 0, [c₂, (((-(9 : K) * (v₂ : K) * c₁ * c₂ * s + (8 : K) * (v₂ : K) * c₁ * c₂)) / ((12 : K))), ((((81 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₂ * s * s - (144 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₂ * s + (64 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₂ - (81 : K) * (v₂ : K) * c₁ * c₁ * c₂ * s * s - (64 : K) * (v₂ : K) * c₁ * c₁ * c₂)) / ((288 : K))), (((-(729 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂ * s * s * s + (1944 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂ * s * s - (1728 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂ * s + (512 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂ + (2187 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂ * s * s * s - (1944 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂ * s * s + (1728 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂ * s - (1536 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂ - (1458 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂ * s * s * s + (1024 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂)) / ((10368 : K)))]⟩,
       ⟨2, 0, [(1 : K), (((-(9 : K) * (v₂ : K) * c₁ * s + (8 : K) * (v₂ : K) * c₁ - (9 : K) * c₁ * s + (8 : K) * c₁)) / ((6 : K)))]⟩,
       ⟨2, 0, [((((2 : K) * c₁)) / (c₂)), ((((8 : K) * (v₂ : K) * c₁ * c₁ + (8 : K) * c₁ * c₁)) / ((3 : K) * c₂))]⟩,
       ⟨1, 0, [(2 : K)]⟩,
       ⟨1, 0, [((((2 : K) * c₁)) / (c₂))]⟩,
       ⟨4, 2, [(((c₁ * c₁ * c₁ * s)) / (c₂ * c₂ * c₂)), (((-(3 : K) * c₁ * c₁ * c₁ * c₁ * s * s - (2 : K) * c₁ * c₁ * c₁ * c₁ * s)) / ((4 : K) * c₂ * c₂ * c₂)), ((((9 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s + (4 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s + (4 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s)) / ((16 : K) * c₂ * c₂ * c₂)), (((-(27 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s - (6 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s - (4 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (8 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s)) / ((64 : K) * c₂ * c₂ * c₂))]⟩,
       ⟨4, 2, [(((c₁ * c₁ * s)) / (c₂ * c₂)), ((((3 : K) * (v₂ : K) * c₁ * c₁ * c₁ * s * s + (2 : K) * (v₂ : K) * c₁ * c₁ * c₁ * s)) / ((4 : K) * c₂ * c₂)), ((((9 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s * s * s + (12 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s * s + (4 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s - (9 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s * s * s + (4 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s * s - (4 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s)) / ((32 : K) * c₂ * c₂)), ((((27 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s + (54 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s + (36 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s + (8 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s - (81 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s - (18 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s - (12 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (24 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s + (54 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s - (36 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s - (24 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s + (16 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s)) / ((384 : K) * c₂ * c₂))]⟩,
       ⟨2, 0, [(((c₁ * c₁)) / (c₂ * c₂)), (((-(9 : K) * (v₂ : K) * c₁ * c₁ * c₁ * s + (v₂ : K) * c₁ * c₁ * c₁ - (9 : K) * c₁ * c₁ * c₁ * s + c₁ * c₁ * c₁)) / ((6 : K) * c₂ * c₂))]⟩,
       ⟨4, 1, [((((2 : K) * c₁ * c₁ * c₁ * c₁)) / ((3 : K) * c₂ * c₂ * c₂ * c₂)), (((-(9 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s - (6 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (9 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s - (14 : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / ((18 : K) * c₂ * c₂ * c₂ * c₂)), ((((81 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s + (108 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s + (36 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (81 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s + (360 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s + (204 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (252 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s + (296 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / ((432 : K) * c₂ * c₂ * c₂ * c₂)), (((-(243 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s - (486 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (324 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s - (72 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (1620 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (2160 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s - (720 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (243 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s - (1134 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (4500 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s - (2424 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (2664 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s - (2800 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / ((5184 : K) * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨4, 1, [((((2 : K) * c₁ * c₁ * c₁)) / ((3 : K) * c₂ * c₂ * c₂)), (((-(4 : K) * c₁ * c₁ * c₁ * c₁)) / ((9 : K) * c₂ * c₂ * c₂)), ((((8 : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / ((27 : K) * c₂ * c₂ * c₂)), (((-(16 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / ((81 : K) * c₂ * c₂ * c₂))]⟩,
       ⟨2, 5, [((((9 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s - (2 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s + (9 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s - (2 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s)) / ((24 : K) * c₂ * c₂ * c₂ * c₂ * c₂ * c₂)), (((-(81 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s - (90 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s + (40 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (81 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s - (90 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s + (40 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s)) / ((288 : K) * c₂ * c₂ * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨2, 2, [(((-c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s)) / (c₂ * c₂ * c₂ * c₂ * c₂ * c₂)), ((((6 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (6 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s + (9 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (4 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s)) / ((4 : K) * c₂ * c₂ * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨2, 5, [(((-(9 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s + (2 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (9 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s + (2 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s)) / ((12 : K) * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ * c₂)), (((-(144 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s + (32 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s + (81 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s - (198 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s + (24 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s + (81 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s - (54 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s - (8 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s)) / ((144 : K) * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨2, 5, [(((-(9 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s + (2 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (9 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s + (2 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s)) / ((24 : K) * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ * c₂)), (((-(144 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s + (32 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s + (81 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s - (198 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s + (24 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s + (81 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s - (54 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s - (8 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s)) / ((288 : K) * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 2, [(((-c₁ * c₁ * c₁ * c₁ * c₁ * s)) / (c₂ * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 2, [(((-c₁ * c₁ * c₁ * c₁ * c₁ * s)) / (c₂ * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨2, 3, [(((-(9 : K) * (v₂ : K) * c₁ * c₁ * c₁ * s * s + (2 : K) * (v₂ : K) * c₁ * c₁ * c₁ * s - (9 : K) * c₁ * c₁ * c₁ * s * s + (2 : K) * c₁ * c₁ * c₁ * s)) / ((12 : K) * c₂)), (((-(81 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s * s * s + (27 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s * s - (2 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s - (162 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s * s * s + (81 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s * s - (18 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s - (81 : K) * c₁ * c₁ * c₁ * c₁ * s * s * s + (54 : K) * c₁ * c₁ * c₁ * c₁ * s * s - (16 : K) * c₁ * c₁ * c₁ * c₁ * s)) / ((72 : K) * c₂))]⟩,
       ⟨2, 3, [(((-(9 : K) * (v₂ : K) * c₁ * c₁ * c₁ * s * s + (2 : K) * (v₂ : K) * c₁ * c₁ * c₁ * s - (9 : K) * c₁ * c₁ * c₁ * s * s + (2 : K) * c₁ * c₁ * c₁ * s)) / ((24 : K) * c₂)), (((-(81 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s * s * s + (27 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s * s - (2 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s - (162 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s * s * s + (81 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s * s - (18 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s - (81 : K) * c₁ * c₁ * c₁ * c₁ * s * s * s + (54 : K) * c₁ * c₁ * c₁ * c₁ * s * s - (16 : K) * c₁ * c₁ * c₁ * c₁ * s)) / ((144 : K) * c₂))]⟩,
       ⟨1, 0, [(((-c₂)) / (c₁))]⟩,
       ⟨2, -3, [(((-(12 : K) * c₂)) / (((v₂ : K) + (1 : K)) * s * c₁ * c₁ * c₁ * (((9 : K) * s) - (2 : K)))), ((((162 : K) * (v₂ : K) * c₂ * s * s - (54 : K) * (v₂ : K) * c₂ * s + (4 : K) * (v₂ : K) * c₂ + (162 : K) * c₂ * s * s - (108 : K) * c₂ * s + (32 : K) * c₂)) / (((v₂ : K) + (1 : K)) * s * c₁ * c₁ * (((9 : K) * s) - (2 : K)) * (((9 : K) * s) - (2 : K))))]⟩,
       ⟨2, -3, [(((-(24 : K) * c₂)) / (((v₂ : K) + (1 : K)) * s * c₁ * c₁ * c₁ * (((9 : K) * s) - (2 : K)))), ((((324 : K) * (v₂ : K) * c₂ * s * s - (108 : K) * (v₂ : K) * c₂ * s + (8 : K) * (v₂ : K) * c₂ + (324 : K) * c₂ * s * s - (216 : K) * c₂ * s + (64 : K) * c₂)) / (((v₂ : K) + (1 : K)) * s * c₁ * c₁ * (((9 : K) * s) - (2 : K)) * (((9 : K) * s) - (2 : K))))]⟩,
       ⟨1, 0, [(((-c₁)) / (c₂))]⟩,
       ⟨⟨2, -2, [(((-(12 : K) * c₂)) / (((v₂ : K) + (1 : K)) * c₁ * c₁ * c₁ * (((9 : K) * s) - (2 : K)))), ((((162 : K) * (v₂ : K) * c₂ * s * s - (630 : K) * (v₂ : K) * c₂ * s + (132 : K) * (v₂ : K) * c₂ + (162 : K) * c₂ * s * s - (684 : K) * c₂ * s + (160 : K) * c₂)) / (((v₂ : K) + (1 : K)) * c₁ * c₁ * (((9 : K) * s) - (2 : K)) * (((9 : K) * s) - (2 : K))))]⟩, ⟨2, -2, [((((12 : K) * c₂)) / (((v₂ : K) + (1 : K)) * c₁ * c₁ * (((9 : K) * s) - (2 : K)))), (((-(162 : K) * (v₂ : K) * c₂ * s * s + (630 : K) * (v₂ : K) * c₂ * s - (132 : K) * (v₂ : K) * c₂ - (162 : K) * c₂ * s * s + (684 : K) * c₂ * s - (160 : K) * c₂)) / (((v₂ : K) + (1 : K)) * c₁ * (((9 : K) * s) - (2 : K)) * (((9 : K) * s) - (2 : K))))]⟩, ⟨2, -3, [(((-(24 : K))) / (((v₂ : K) + (1 : K)) * s * c₁ * c₁ * c₁ * (((9 : K) * s) - (2 : K)))), ((((324 : K) * (v₂ : K) * s * s - (396 : K) * (v₂ : K) * s + (72 : K) * (v₂ : K) + (486 : K) * s * s - (540 : K) * s + (128 : K))) / (((v₂ : K) + (1 : K)) * s * c₁ * c₁ * (((9 : K) * s) - (2 : K)) * (((9 : K) * s) - (2 : K))))]⟩, ⟨2, -3, [(((24 : K)) / (((v₂ : K) + (1 : K)) * s * c₁ * c₁ * (((9 : K) * s) - (2 : K)))), (((-(324 : K) * (v₂ : K) * s * s + (396 : K) * (v₂ : K) * s - (72 : K) * (v₂ : K) - (324 : K) * s * s + (504 : K) * s - (128 : K))) / (((v₂ : K) + (1 : K)) * c₁ * s * (((9 : K) * s) - (2 : K)) * (((9 : K) * s) - (2 : K))))]⟩⟩,
       ⟨⟨1, 3, [(((-(9 : K) * (v₂ : K) * c₁ * c₁ * c₁ * s * s + (2 : K) * (v₂ : K) * c₁ * c₁ * c₁ * s - (9 : K) * c₁ * c₁ * c₁ * s * s + (2 : K) * c₁ * c₁ * c₁ * s)) / ((12 : K) * c₂))]⟩, ⟨1, 1, [((((9 : K) * (v₂ : K) * c₁ * c₁ * c₂ * s - (2 : K) * (v₂ : K) * c₁ * c₁ * c₂ + (9 : K) * c₁ * c₁ * c₂ * s - (2 : K) * c₁ * c₁ * c₂)) / ((12 : K)))]⟩, ⟨1, 2, [(((c₁ * c₁ * s)) / (c₂ * c₂ * c₂))]⟩, ⟨1, 0, [(((-c₁)) / (c₂))]⟩⟩,
       ⟨⟨1, 3, [(((-(9 : K) * (v₂ : K) * c₁ * c₁ * c₁ * s * s + (2 : K) * (v₂ : K) * c₁ * c₁ * c₁ * s - (9 : K) * c₁ * c₁ * c₁ * s * s + (2 : K) * c₁ * c₁ * c₁ * s)) / ((24 : K) * c₂))]⟩, ⟨1, 2, [(((-(9 : K) * (v₂ : K) * c₁ * c₁ * c₁ * s * s + (2 : K) * (v₂ : K) * c₁ * c₁ * c₁ * s - (9 : K) * c₁ * c₁ * c₁ * s * s + (2 : K) * c₁ * c₁ * c₁ * s)) / ((16 : K)))]⟩, ⟨1, 1, [(((-(2 : K) * c₁)) / ((3 : K) * c₂ * c₂))]⟩, ⟨1, 0, [(((-c₁)) / (c₂))]⟩⟩⟩ := by
  dsimp (config := { zeta := true, beta := true, iota := true, proj := true }) only [B1StepStgCond]
  subst hv1
  try generalize h__d5 : (((6 : K) * c₁ * (c₂ * c₂) * (s * s) * ((v₂ : K) * (v₂ : K))) + ((12 : K) * c₁ * (c₂ * c₂) * (s * s) * (v₂ : K)) + ((6 : K) * c₁ * (c₂ * c₂) * (s * s)) - (1 : K)) = d__5 at *
  try generalize h__d3 : (((3 : K) * c₁ * (c₂ * c₂) * (s * s) * ((v₂ : K) * (v₂ : K))) + ((6 : K) * c₁ * (c₂ * c₂) * (s * s) * (v₂ : K)) + ((3 : K) * c₁ * (c₂ * c₂) * (s * s)) - (2 : K)) = d__3 at *
  try generalize h__d4 : (((4 : K) * c₁ * (c₂ * c₂) * (s * s) * ((v₂ : K) * (v₂ : K))) + ((8 : K) * c₁ * (c₂ * c₂) * (s * s) * (v₂ : K)) + ((4 : K) * c₁ * (c₂ * c₂) * (s * s)) + (1 : K)) = d__4 at *
  try generalize h__d7 : ((c₁ * (c₂ * c₂) * (s * s) * ((v₂ : K) * (v₂ : K))) + ((2 : K) * c₁ * (c₂ * c₂) * (s * s) * (v₂ : K)) + (c₁ * (c₂ * c₂) * (s * s)) + (1 : K)) = d__7 at *
  try generalize h__d2 : (((12 : K) * s) + (1 : K)) = d__2 at *
  try generalize h__d6 : (((9 : K) * s) - (2 : K)) = d__6 at *
  try generalize h__d1 : ((v₂ : K) + (1 : K)) = d__1 at *
  refine ⟨⟨by b1_om, by b1_om, by b1_om, by b1_om, by b1_om, by b1_om,
      by b1_om, by b1_om, by b1_om, by b1_om, by b1_om, by b1_om, by b1_om, by b1_om,
      by b1_om, by b1_om, by b1_om, by b1_om⟩,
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
      ⟨by b1_om, by b1_om, by b1_om, by b1_zto, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hv_nz1) hs) hs) hc1) hc1) hc1) hc1) hc1) hc1) hc1) hc1) hs_nz5) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (24 : K) ≠ 0)) hc2) hc2) hc2) hc2) hc2) hc2))⟩, by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp⟩,
     ⟨⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hs) hc1) hc1) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hs) hc1) hc1) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hs) hc1) hc1) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-1 : K) ≠ 0)) hv_nz1) hs) hc1) hc1) hc1) hs_nz5) (mul_ne_zero ((by norm_num : (12 : K) ≠ 0)) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-1 : K) ≠ 0)) hv_nz1) hs) hc1) hc1) hc1) hs_nz5) (mul_ne_zero ((by norm_num : (24 : K) ≠ 0)) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero ((by norm_num : (-1 : K) ≠ 0)) hc2) (hc1)), by b1_om, by b1_om, by b1_eq⟩,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp⟩⟩

set_option linter.unusedVariables false in
set_option maxHeartbeats 2400000 in
private theorem cHD1_eq2_R3_cond {K : Type u} [Field K] [CharZero K]
    (v₁ v₂ v₃ : ℤ) {c₁ c₂ s : K}
    (hc1 : c₁ ≠ 0) (hc2 : c₂ ≠ 0) (hs : s ≠ 0)
    (hv1 : v₁ = -1)
    (hv2 : 0 ≤ v₂)
    (hv3 : v₃ = 2 * v₂ + 2)
    (hv_nz1 : ((v₂ : K) + (1 : K)) ≠ 0)
    (hs_nz1 : (((12 : K) * s) + (1 : K)) ≠ 0)
    (hs_nz2 : (((3 : K) * c₁ * (c₂ * c₂) * (s * s) * ((v₂ : K) * (v₂ : K))) + ((6 : K) * c₁ * (c₂ * c₂) * (s * s) * (v₂ : K)) + ((3 : K) * c₁ * (c₂ * c₂) * (s * s)) - (2 : K)) ≠ 0)
    (hs_nz3 : (((4 : K) * c₁ * (c₂ * c₂) * (s * s) * ((v₂ : K) * (v₂ : K))) + ((8 : K) * c₁ * (c₂ * c₂) * (s * s) * (v₂ : K)) + ((4 : K) * c₁ * (c₂ * c₂) * (s * s)) + (1 : K)) ≠ 0)
    (hs_nz4 : (((6 : K) * c₁ * (c₂ * c₂) * (s * s) * ((v₂ : K) * (v₂ : K))) + ((12 : K) * c₁ * (c₂ * c₂) * (s * s) * (v₂ : K)) + ((6 : K) * c₁ * (c₂ * c₂) * (s * s)) - (1 : K)) ≠ 0)
    (hs_nz5 : (((9 : K) * s) - (2 : K)) ≠ 0)
    (hs_nz6 : ((c₁ * (c₂ * c₂) * (s * s) * ((v₂ : K) * (v₂ : K))) + ((2 : K) * c₁ * (c₂ * c₂) * (s * s) * (v₂ : K)) + (c₁ * (c₂ * c₂) * (s * s)) + (1 : K)) ≠ 0) :
    B1StepStgCond ⟨.XE (.TL), .XR, .XE (.TL), .XL, .XL, .XE (.TR), .XL, .XL, .XL, .XL, .XR, .XL, .XR, .XL, .XE (.TE 1), .XL⟩ (-1) (v₂) (2 * v₂ + 2) (c₁) c₂
      ⟨(v₂ + 1), (v₂ + 1), (v₁ + 2), (v₁ + 1)⟩ ⟨(-2 * v₁ + v₃ - 2), (-2 * v₁ + v₃ - 2), (-v₂), (-v₂ - 1)⟩ ⟨(-2 * v₁ + v₃ - 2), (-2 * v₁ + v₃ - 2), (-v₁ - v₂ + v₃ - 1), (-v₁ - v₂ + v₃ - 2)⟩
      ⟨⟨2, -2, [(((-(12 : K) * c₂)) / (((v₂ : K) + (1 : K)) * c₁ * c₁ * c₁ * (((9 : K) * s) - (2 : K)))), ((((162 : K) * (v₂ : K) * c₂ * s * s - (630 : K) * (v₂ : K) * c₂ * s + (132 : K) * (v₂ : K) * c₂ + (162 : K) * c₂ * s * s - (684 : K) * c₂ * s + (160 : K) * c₂)) / (((v₂ : K) + (1 : K)) * c₁ * c₁ * (((9 : K) * s) - (2 : K)) * (((9 : K) * s) - (2 : K))))]⟩, ⟨2, -2, [((((12 : K) * c₂)) / (((v₂ : K) + (1 : K)) * c₁ * c₁ * (((9 : K) * s) - (2 : K)))), (((-(162 : K) * (v₂ : K) * c₂ * s * s + (630 : K) * (v₂ : K) * c₂ * s - (132 : K) * (v₂ : K) * c₂ - (162 : K) * c₂ * s * s + (684 : K) * c₂ * s - (160 : K) * c₂)) / (((v₂ : K) + (1 : K)) * c₁ * (((9 : K) * s) - (2 : K)) * (((9 : K) * s) - (2 : K))))]⟩, ⟨2, -3, [(((-(24 : K))) / (((v₂ : K) + (1 : K)) * s * c₁ * c₁ * c₁ * (((9 : K) * s) - (2 : K)))), ((((324 : K) * (v₂ : K) * s * s - (396 : K) * (v₂ : K) * s + (72 : K) * (v₂ : K) + (486 : K) * s * s - (540 : K) * s + (128 : K))) / (((v₂ : K) + (1 : K)) * s * c₁ * c₁ * (((9 : K) * s) - (2 : K)) * (((9 : K) * s) - (2 : K))))]⟩, ⟨2, -3, [(((24 : K)) / (((v₂ : K) + (1 : K)) * s * c₁ * c₁ * (((9 : K) * s) - (2 : K)))), (((-(324 : K) * (v₂ : K) * s * s + (396 : K) * (v₂ : K) * s - (72 : K) * (v₂ : K) - (324 : K) * s * s + (504 : K) * s - (128 : K))) / (((v₂ : K) + (1 : K)) * c₁ * s * (((9 : K) * s) - (2 : K)) * (((9 : K) * s) - (2 : K))))]⟩⟩
      ⟨⟨2, 2, [(1 : K), (((-(16 : K) * (v₂ : K) * c₁ - (16 : K) * c₁)) / ((3 : K)))]⟩, ⟨2, 2, [(((-c₁)) / ((3 : K))), ((((7 : K) * (v₂ : K) * c₁ * c₁ + (7 : K) * c₁ * c₁)) / ((9 : K)))]⟩, ⟨2, 0, [(((2 : K)) / (c₂)), (((-(8 : K) * (v₂ : K) * c₁ - (9 : K) * c₁)) / (c₂))]⟩, ⟨2, 0, [(((-(2 : K) * c₁)) / ((3 : K) * c₂)), ((((2 : K) * (v₂ : K) * c₁ * c₁ + (2 : K) * c₁ * c₁)) / ((3 : K) * c₂))]⟩⟩
      ⟨⟨2, 2, [(3 : K), (-(4 : K) * (v₂ : K) * c₁ - (4 : K) * c₁)]⟩, ⟨2, 2, [(-(3 : K) * c₁), ((4 : K) * (v₂ : K) * c₁ * c₁ + (4 : K) * c₁ * c₁)]⟩, ⟨2, 1, [(((3 : K)) / ((2 : K) * c₂)), (((-(2 : K) * (v₂ : K) * c₁ - (3 : K) * c₁)) / (c₂))]⟩, ⟨2, 1, [(((-(3 : K) * c₁)) / ((2 : K) * c₂)), ((((2 : K) * (v₂ : K) * c₁ * c₁ + (2 : K) * c₁ * c₁)) / (c₂))]⟩⟩
      ⟨(-2 * v₁ + v₂ + 2 * v₃ - 1), (-2 * v₁ + v₂ + 2 * v₃ - 1), (-v₁ + 2 * v₃), (-v₁ + 2 * v₃ - 1)⟩ ⟨(-v₃), (-v₁ - v₃ - 1), (-v₁ - v₂ + v₃ - 1), (-v₁ - v₂ + v₃ - 2)⟩ ⟨(-v₃), (-v₁ - v₂ - v₃ - 2), (v₁ + 2), (-v₂ - 1)⟩
      ⟨⟨2, -5, [(((-(288 : K) * c₂)) / (((v₂ : K) + (1 : K)) * ((v₂ : K) + (1 : K)) * s * c₁ * c₁ * c₁ * c₁ * c₁ * (((9 : K) * s) - (2 : K)) * (((9 : K) * s) - (2 : K)))), ((((7776 : K) * (v₂ : K) * c₂ * s * s - (19872 : K) * (v₂ : K) * c₂ * s + (4032 : K) * (v₂ : K) * c₂ + (7776 : K) * c₂ * s * s - (22464 : K) * c₂ * s + (5376 : K) * c₂)) / (((v₂ : K) + (1 : K)) * ((v₂ : K) + (1 : K)) * s * c₁ * c₁ * c₁ * c₁ * (((9 : K) * s) - (2 : K)) * (((9 : K) * s) - (2 : K)) * (((9 : K) * s) - (2 : K))))]⟩,
       ⟨2, 2, [(((-(2 : K) * c₁)) / ((3 : K) * c₂)), ((((38 : K) * (v₂ : K) * c₁ * c₁ + (38 : K) * c₁ * c₁)) / ((9 : K) * c₂))]⟩,
       ⟨2, 3, [(((-(9 : K) * c₁)) / ((2 : K) * c₂)), ((((12 : K) * (v₂ : K) * c₁ * c₁ + (12 : K) * c₁ * c₁)) / (c₂))]⟩,
       ⟨2, 0, [(((-(12 : K) * c₂)) / (((v₂ : K) + (1 : K)) * c₁ * c₁ * c₁ * (((9 : K) * s) - (2 : K)))), ((((162 : K) * (v₂ : K) * c₂ * s * s - (54 : K) * (v₂ : K) * c₂ * s + (4 : K) * (v₂ : K) * c₂ + (162 : K) * c₂ * s * s - (108 : K) * c₂ * s + (32 : K) * c₂)) / (((v₂ : K) + (1 : K)) * c₁ * c₁ * (((9 : K) * s) - (2 : K)) * (((9 : K) * s) - (2 : K))))]⟩,
       ⟨2, -1, [(((-(72 : K))) / (((v₂ : K) + (1 : K)) * s * c₁ * c₁ * c₁ * (((9 : K) * s) - (2 : K)))), ((((972 : K) * (v₂ : K) * s * s - (324 : K) * (v₂ : K) * s + (24 : K) * (v₂ : K) + (2106 : K) * s * s - (900 : K) * s + (192 : K))) / (((v₂ : K) + (1 : K)) * s * c₁ * c₁ * (((9 : K) * s) - (2 : K)) * (((9 : K) * s) - (2 : K))))]⟩,
       ⟨2, -1, [(((36 : K)) / (((v₂ : K) + (1 : K)) * c₂ * c₁ * c₁ * (((9 : K) * s) - (2 : K)))), (((-(486 : K) * (v₂ : K) * s * s + (162 : K) * (v₂ : K) * s - (12 : K) * (v₂ : K) - (486 : K) * s * s + (162 : K) * s - (60 : K))) / (((v₂ : K) + (1 : K)) * c₁ * c₂ * (((9 : K) * s) - (2 : K)) * (((9 : K) * s) - (2 : K))))]⟩,
       ⟨2, -2, [(((36 : K)) / (((v₂ : K) + (1 : K)) * c₂ * s * c₁ * c₁ * (((9 : K) * s) - (2 : K)))), (((-(486 : K) * (v₂ : K) * s * s + (162 : K) * (v₂ : K) * s - (12 : K) * (v₂ : K) - (810 : K) * s * s + (180 : K) * s - (48 : K))) / (((v₂ : K) + (1 : K)) * c₁ * c₂ * s * (((9 : K) * s) - (2 : K)) * (((9 : K) * s) - (2 : K))))]⟩,
       ⟨2, 1, [(((c₁ * c₁)) / (c₂ * c₂)), (((-(7 : K) * (v₂ : K) * c₁ * c₁ * c₁ - (7 : K) * c₁ * c₁ * c₁)) / ((3 : K) * c₂ * c₂))]⟩,
       ⟨2, -1, [(((-(864 : K) * c₂)) / (((v₂ : K) + (1 : K)) * ((v₂ : K) + (1 : K)) * s * c₁ * c₁ * c₁ * c₁ * c₁ * (((9 : K) * s) - (2 : K)) * (((9 : K) * s) - (2 : K)))), ((((23328 : K) * (v₂ : K) * c₂ * s * s - (7776 : K) * (v₂ : K) * c₂ * s + (576 : K) * (v₂ : K) * c₂ + (23328 : K) * c₂ * s * s - (15552 : K) * c₂ * s + (4608 : K) * c₂)) / (((v₂ : K) + (1 : K)) * ((v₂ : K) + (1 : K)) * s * c₁ * c₁ * c₁ * c₁ * (((9 : K) * s) - (2 : K)) * (((9 : K) * s) - (2 : K)) * (((9 : K) * s) - (2 : K))))]⟩,
       ⟨2, 0, [(((72 : K)) / (((v₂ : K) + (1 : K)) * s * c₂ * c₂ * (((9 : K) * s) - (2 : K)))), (((-(972 : K) * (v₂ : K) * c₁ * s * s - (1188 : K) * (v₂ : K) * c₁ * s + (312 : K) * (v₂ : K) * c₁ - (972 : K) * c₁ * s * s - (864 : K) * c₁ * s + (144 : K) * c₁)) / (((v₂ : K) + (1 : K)) * s * c₂ * c₂ * (((9 : K) * s) - (2 : K)) * (((9 : K) * s) - (2 : K))))]⟩,
       ⟨2, 1, [(((12 : K)) / (((v₂ : K) + (1 : K)) * c₂ * (((9 : K) * s) - (2 : K)))), (((-(162 : K) * (v₂ : K) * c₁ * s * s - (198 : K) * (v₂ : K) * c₁ * s + (52 : K) * (v₂ : K) * c₁ - (162 : K) * c₁ * s * s - (144 : K) * c₁ * s + (24 : K) * c₁)) / (((v₂ : K) + (1 : K)) * c₂ * (((9 : K) * s) - (2 : K)) * (((9 : K) * s) - (2 : K))))]⟩,
       ⟨2, 2, [(((-(24 : K))) / (((v₂ : K) + (1 : K)) * c₁ * (((9 : K) * s) - (2 : K)))), ((((324 : K) * (v₂ : K) * s * s + (396 : K) * (v₂ : K) * s - (104 : K) * (v₂ : K) + (324 : K) * s * s + (288 : K) * s - (48 : K))) / (((v₂ : K) + (1 : K)) * (((9 : K) * s) - (2 : K)) * (((9 : K) * s) - (2 : K))))]⟩,
       ⟨2, 1, [(((24 : K)) / (((v₂ : K) + (1 : K)) * c₁ * s * (((9 : K) * s) - (2 : K)))), (((-(324 : K) * (v₂ : K) * s * s - (396 : K) * (v₂ : K) * s + (104 : K) * (v₂ : K) - (108 : K) * s * s - (336 : K) * s + (48 : K))) / (((v₂ : K) + (1 : K)) * s * (((9 : K) * s) - (2 : K)) * (((9 : K) * s) - (2 : K))))]⟩,
       ⟨2, 0, [(((-(864 : K))) / (((v₂ : K) + (1 : K)) * ((v₂ : K) + (1 : K)) * c₂ * s * c₁ * c₁ * c₁ * (((9 : K) * s) - (2 : K)) * (((9 : K) * s) - (2 : K)))), ((((23328 : K) * (v₂ : K) * s * s + (10368 : K) * (v₂ : K) * s - (3456 : K) * (v₂ : K) + (23328 : K) * s * s + (2592 : K) * s + (576 : K))) / (((v₂ : K) + (1 : K)) * ((v₂ : K) + (1 : K)) * c₂ * s * c₁ * c₁ * (((9 : K) * s) - (2 : K)) * (((9 : K) * s) - (2 : K)) * (((9 : K) * s) - (2 : K))))]⟩,
       ⟨2, 0, [((((12 : K) * c₂)) / (((v₂ : K) + (1 : K)) * c₁ * c₁ * (((9 : K) * s) - (2 : K)))), (((-(162 : K) * (v₂ : K) * c₂ * s * s + (54 : K) * (v₂ : K) * c₂ * s - (4 : K) * (v₂ : K) * c₂ - (162 : K) * c₂ * s * s + (108 : K) * c₂ * s - (32 : K) * c₂)) / (((v₂ : K) + (1 : K)) * c₁ * (((9 : K) * s) - (2 : K)) * (((9 : K) * s) - (2 : K))))]⟩,
       ⟨2, -1, [(((72 : K)) / (((v₂ : K) + (1 : K)) * s * c₁ * c₁ * (((9 : K) * s) - (2 : K)))), (((-(972 : K) * (v₂ : K) * s * s + (324 : K) * (v₂ : K) * s - (24 : K) * (v₂ : K) - (972 : K) * s * s + (648 : K) * s - (192 : K))) / (((v₂ : K) + (1 : K)) * c₁ * s * (((9 : K) * s) - (2 : K)) * (((9 : K) * s) - (2 : K))))]⟩,
       ⟨2, 1, [((((9 : K) * (v₂ : K) * c₁ * c₁ * c₂ * s - (2 : K) * (v₂ : K) * c₁ * c₁ * c₂ + (9 : K) * c₁ * c₁ * c₂ * s - (2 : K) * c₁ * c₁ * c₂)) / ((36 : K))), ((((81 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂ * s * s - (27 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂ * s + (2 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂ + (216 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂ * s * s - (93 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂ * s + (18 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂ + (135 : K) * c₁ * c₁ * c₁ * c₂ * s * s - (66 : K) * c₁ * c₁ * c₁ * c₂ * s + (16 : K) * c₁ * c₁ * c₁ * c₂)) / ((216 : K)))]⟩,
       ⟨2, 3, [((((9 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s * s - (2 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s + (9 : K) * c₁ * c₁ * c₁ * c₁ * s * s - (2 : K) * c₁ * c₁ * c₁ * c₁ * s)) / ((36 : K) * c₂)), ((((81 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s - (153 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s + (30 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s + (162 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s - (333 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s + (74 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s + (81 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s - (180 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s + (44 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s)) / ((216 : K) * c₂))]⟩,
       ⟨2, 0, [(1 : K), (((-(7 : K) * c₁ * s)) / ((4 : K)))]⟩,
       ⟨2, 0, [(1 : K), ((((2 : K) * c₁ * s - c₁)) / ((2 : K)))]⟩,
       ⟨2, 0, [(1 : K), (((-(3 : K) * c₁ * s - (2 : K) * c₁)) / ((3 : K)))]⟩,
       ⟨2, 0, [c₁, ((((7 : K) * c₁ * c₁ * s)) / ((4 : K)))]⟩,
       ⟨1, 0, [c₂]⟩,
       ⟨1, 0, [(1 : K)]⟩,
       ⟨1, 0, [c₁]⟩,
       ⟨1, 0, [c₂]⟩,
       ⟨2, 0, [(1 : K), ((2 : K) * (v₂ : K) * c₁ * s - (v₂ : K) * c₁ + (2 : K) * c₁ * s - c₁)]⟩,
       ⟨1, 0, [c₁]⟩,
       ⟨1, 0, [c₂]⟩,
       ⟨2, 0, [(1 : K), (((-(6 : K) * (v₂ : K) * c₁ * s - (4 : K) * (v₂ : K) * c₁ - (6 : K) * c₁ * s - (4 : K) * c₁)) / ((3 : K)))]⟩,
       ⟨2, -1, [(((-(72 : K))) / (((v₂ : K) + (1 : K)) * s * c₁ * c₁ * (((9 : K) * s) - (2 : K)))), ((((972 : K) * (v₂ : K) * s * s - (324 : K) * (v₂ : K) * s + (24 : K) * (v₂ : K) + (972 : K) * s * s - (648 : K) * s + (192 : K))) / (((v₂ : K) + (1 : K)) * c₁ * s * (((9 : K) * s) - (2 : K)) * (((9 : K) * s) - (2 : K))))]⟩,
       ⟨1, -1, [(((-(72 : K) * c₂)) / (((v₂ : K) + (1 : K)) * s * c₁ * c₁ * c₁ * (((9 : K) * s) - (2 : K))))]⟩,
       ⟨1, -2, [((((5184 : K) * c₂)) / (((v₂ : K) + (1 : K)) * ((v₂ : K) + (1 : K)) * s * s * c₁ * c₁ * c₁ * c₁ * c₁ * (((9 : K) * s) - (2 : K)) * (((9 : K) * s) - (2 : K))))]⟩,
       ⟨1, -1, [(((36 : K)) / (((v₂ : K) + (1 : K)) * c₁ * c₂ * (((9 : K) * s) - (2 : K))))]⟩,
       ⟨2, 0, [(1 : K)]⟩,
       ⟨2, 1, [(((c₁ * c₁)) / (c₂ * c₂)), (((-(6 : K) * (v₂ : K) * c₁ * c₁ * c₁ * s - (11 : K) * (v₂ : K) * c₁ * c₁ * c₁ - (6 : K) * c₁ * c₁ * c₁ * s - (11 : K) * c₁ * c₁ * c₁)) / ((3 : K) * c₂ * c₂))]⟩,
       ⟨1, -1, [(((36 : K)) / (((v₂ : K) + (1 : K)) * s * c₂ * c₂ * (((9 : K) * s) - (2 : K))))]⟩,
       ⟨2, 1, [(((c₁ * c₁)) / (c₂ * c₂)), (((-(7 : K) * (v₂ : K) * c₁ * c₁ * c₁ - (7 : K) * c₁ * c₁ * c₁)) / ((3 : K) * c₂ * c₂))]⟩,
       ⟨1, 0, [((((36 : K) * c₁)) / (((v₂ : K) + (1 : K)) * c₂ * c₂ * c₂ * (((9 : K) * s) - (2 : K))))]⟩,
       ⟨1, -1, [(((2592 : K)) / (((v₂ : K) + (1 : K)) * ((v₂ : K) + (1 : K)) * c₁ * s * c₂ * c₂ * c₂ * (((9 : K) * s) - (2 : K)) * (((9 : K) * s) - (2 : K))))]⟩,
       ⟨1, -1, [(((2592 : K)) / (((v₂ : K) + (1 : K)) * ((v₂ : K) + (1 : K)) * c₁ * s * c₂ * c₂ * c₂ * (((9 : K) * s) - (2 : K)) * (((9 : K) * s) - (2 : K))))]⟩,
       ⟨1, -1, [(((2592 : K)) / (((v₂ : K) + (1 : K)) * ((v₂ : K) + (1 : K)) * c₁ * s * c₂ * c₂ * c₂ * (((9 : K) * s) - (2 : K)) * (((9 : K) * s) - (2 : K))))]⟩,
       ⟨1, 1, [(((-(288 : K) * c₁ * s - (24 : K) * c₁)) / (s * (((9 : K) * s) - (2 : K)) * c₂ * c₂))]⟩,
       ⟨1, 1, [(((-(288 : K) * c₁ * s - (24 : K) * c₁)) / (s * (((9 : K) * s) - (2 : K)) * c₂ * c₂))]⟩,
       ⟨1, 0, [(-(1 : K))]⟩,
       ⟨1, 0, [(-(1 : K))]⟩,
       ⟨1, 2, [((((108 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₂ * s * s - (15 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₂ * s - (2 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₂ + (216 : K) * (v₂ : K) * c₁ * c₁ * c₂ * s * s - (30 : K) * (v₂ : K) * c₁ * c₁ * c₂ * s - (4 : K) * (v₂ : K) * c₁ * c₁ * c₂ + (108 : K) * c₁ * c₁ * c₂ * s * s - (15 : K) * c₁ * c₁ * c₂ * s - (2 : K) * c₁ * c₁ * c₂)) / ((108 : K)))]⟩,
       ⟨1, 0, [(-(1 : K))]⟩,
       ⟨1, 0, [(-(1 : K))]⟩,
       ⟨1, -2, [(((108 : K)) / (((v₂ : K) + (1 : K)) * ((v₂ : K) + (1 : K)) * c₂ * c₁ * c₁ * (((9 : K) * s) - (2 : K)) * (((12 : K) * s) + (1 : K))))]⟩,
       ⟨⟨1, 0, [((((12 : K) * c₂)) / (((v₂ : K) + (1 : K)) * c₁ * c₁ * c₁ * (((9 : K) * s) - (2 : K))))]⟩, ⟨1, 0, [(((-(12 : K) * c₂)) / (((v₂ : K) + (1 : K)) * c₁ * c₁ * (((9 : K) * s) - (2 : K))))]⟩, ⟨1, -1, [(((72 : K)) / (((v₂ : K) + (1 : K)) * s * c₁ * c₁ * c₁ * (((9 : K) * s) - (2 : K))))]⟩, ⟨1, -1, [(((-(72 : K))) / (((v₂ : K) + (1 : K)) * s * c₁ * c₁ * (((9 : K) * s) - (2 : K))))]⟩⟩,
       ⟨⟨1, 0, [(-(1 : K))]⟩, ⟨1, -1, [(((-(3 : K))) / (((v₂ : K) + (1 : K)) * (((12 : K) * s) + (1 : K))))]⟩, ⟨1, -1, [(((36 : K)) / (((v₂ : K) + (1 : K)) * c₂ * c₁ * c₁ * (((9 : K) * s) - (2 : K))))]⟩, ⟨1, -2, [(((108 : K)) / (((v₂ : K) + (1 : K)) * ((v₂ : K) + (1 : K)) * c₂ * c₁ * c₁ * (((9 : K) * s) - (2 : K)) * (((12 : K) * s) + (1 : K))))]⟩⟩,
       ⟨⟨1, 0, [(-(1 : K))]⟩, ⟨1, 3, [(((-(9 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s * s + (2 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s - (9 : K) * c₁ * c₁ * c₁ * c₁ * s * s + (2 : K) * c₁ * c₁ * c₁ * c₁ * s)) / ((36 : K) * c₂))]⟩, ⟨1, 0, [((((12 : K) * (v₂ : K) * s + (v₂ : K) + (12 : K) * s + (1 : K))) / ((3 : K) * s))]⟩, ⟨1, 3, [((((108 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s * s - (15 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s - (2 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (216 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s * s - (30 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s - (4 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (108 : K) * c₁ * c₁ * c₁ * c₁ * s * s - (15 : K) * c₁ * c₁ * c₁ * c₁ * s - (2 : K) * c₁ * c₁ * c₁ * c₁)) / ((108 : K) * c₂))]⟩⟩⟩ := by
  dsimp (config := { zeta := true, beta := true, iota := true, proj := true }) only [B1StepStgCond]
  subst hv1
  try generalize h__d5 : (((6 : K) * c₁ * (c₂ * c₂) * (s * s) * ((v₂ : K) * (v₂ : K))) + ((12 : K) * c₁ * (c₂ * c₂) * (s * s) * (v₂ : K)) + ((6 : K) * c₁ * (c₂ * c₂) * (s * s)) - (1 : K)) = d__5 at *
  try generalize h__d3 : (((3 : K) * c₁ * (c₂ * c₂) * (s * s) * ((v₂ : K) * (v₂ : K))) + ((6 : K) * c₁ * (c₂ * c₂) * (s * s) * (v₂ : K)) + ((3 : K) * c₁ * (c₂ * c₂) * (s * s)) - (2 : K)) = d__3 at *
  try generalize h__d4 : (((4 : K) * c₁ * (c₂ * c₂) * (s * s) * ((v₂ : K) * (v₂ : K))) + ((8 : K) * c₁ * (c₂ * c₂) * (s * s) * (v₂ : K)) + ((4 : K) * c₁ * (c₂ * c₂) * (s * s)) + (1 : K)) = d__4 at *
  try generalize h__d7 : ((c₁ * (c₂ * c₂) * (s * s) * ((v₂ : K) * (v₂ : K))) + ((2 : K) * c₁ * (c₂ * c₂) * (s * s) * (v₂ : K)) + (c₁ * (c₂ * c₂) * (s * s)) + (1 : K)) = d__7 at *
  try generalize h__d2 : (((12 : K) * s) + (1 : K)) = d__2 at *
  try generalize h__d6 : (((9 : K) * s) - (2 : K)) = d__6 at *
  try generalize h__d1 : ((v₂ : K) + (1 : K)) = d__1 at *
  refine ⟨⟨by b1_om, by b1_om, by b1_om, by b1_om, by b1_om, by b1_om,
      by b1_om, by b1_om, by b1_om, by b1_om, by b1_om, by b1_om, by b1_om, by b1_om,
      by b1_om, by b1_om, by b1_om, by b1_om⟩,
     ⟨by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero ((by norm_num : (-72 : K) ≠ 0)) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hv_nz1) hs) hc1) hc1) hc1) hs_nz5))⟩, by b1_jp,
      (by b1_om), by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero ((by norm_num : (36 : K) ≠ 0)) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hv_nz1) hc2) hs) hc1) hc1) hs_nz5))⟩, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero ((by norm_num : (24 : K) ≠ 0)) (mul_ne_zero (mul_ne_zero (mul_ne_zero (hv_nz1) hc1) hs) hs_nz5))⟩, by b1_jp,
      (by b1_om), by b1_jp⟩,
     ⟨⟨by b1_om, by b1_nz_goal (div_ne_zero ((by norm_num : (-864 : K) ≠ 0)) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hv_nz1) hv_nz1) hc2) hs) hc1) hc1) hc1) hs_nz5) hs_nz5)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero ((by norm_num : (-864 : K) ≠ 0)) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hv_nz1) hv_nz1) hc2) hs) hc1) hc1) hc1) hs_nz5) hs_nz5)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero ((by norm_num : (-864 : K) ≠ 0)) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hv_nz1) hv_nz1) hc2) hs) hc1) hc1) hc1) hs_nz5) hs_nz5)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero ((by norm_num : (-864 : K) ≠ 0)) hc2) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hv_nz1) hv_nz1) hs) hc1) hc1) hc1) hc1) hc1) hs_nz5) hs_nz5)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero ((by norm_num : (-864 : K) ≠ 0)) hc2) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hv_nz1) hv_nz1) hs) hc1) hc1) hc1) hc1) hc1) hs_nz5) hs_nz5)), by b1_om, by b1_om, by b1_eq⟩,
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
      ⟨by b1_om, by b1_om, by b1_om, by b1_zto, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-24 : K) ≠ 0)) hc1) hs_nz1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (hs) hs_nz5) hc2) hc2))⟩, by b1_jp,
      (by b1_om), by b1_jp⟩,
     ⟨⟨by b1_om, by b1_nz_goal (div_ne_zero ((by norm_num : (-2592 : K) ≠ 0)) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hv_nz1) hv_nz1) hc1) hs) hc2) hc2) hc2) hs_nz5) hs_nz5)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero ((by norm_num : (-2592 : K) ≠ 0)) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hv_nz1) hv_nz1) hc1) hs) hc2) hc2) hc2) hs_nz5) hs_nz5)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero ((by norm_num : (-2592 : K) ≠ 0)) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hv_nz1) hv_nz1) hc1) hs) hc2) hc2) hc2) hs_nz5) hs_nz5)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (by norm_num : (-1 : K) ≠ 0), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (by norm_num : (-1 : K) ≠ 0), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hv_nz1) hv_nz1) hc2) hc1) hc1) hs_nz5) hs_nz1) ((by norm_num : (108 : K) ≠ 0))), by b1_om, by b1_om, by b1_eq⟩,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp⟩⟩

set_option maxHeartbeats 6000000 in
theorem classB1_cHD1_eq2_norm {K : Type u} [Field K] [CharZero K]
    {F₀ F₁ F₂ F₃ : RatFunc K} {v₁ v₂ v₃ : ℤ} {c₁ c₂ : K}
    (hc1 : c₁ ≠ 0) (hc2 : c₂ ≠ 0)
    (hF₀ : HasOrdVal F₀ 0 1) (hF₁ : HasOrdVal F₁ v₁ c₁)
    (hF₂ : HasOrdVal F₂ v₂ c₂) (hF₃ : HasOrdVal F₃ v₃ 1)
    (hv1 : v₁ = -1) (hv2 : 0 ≤ v₂) (hv3 : v₃ = 2 * v₂ + 2) :
    B1NormGoal F₀ F₁ F₂ F₃ := by
  rw [hv1] at hF₁
  rw [hv3] at hF₃
  have hv_nz1 : ((v₂ : K) + (1 : K)) ≠ 0 := by
    have heq : ((v₂ : K) + (1 : K)) = (((v₂ + (1 : ℤ)) : ℤ) : K) := by push_cast; ring
    rw [heq]; exact Int.cast_ne_zero.mpr (by b1_om)
  let sP0 : Polynomial K := polyOfList [(1 : K), (12 : K)]
  let sP1 : Polynomial K := polyOfList [(-2 : K), (0 : K), (((3 : K) * c₁ * (c₂ * c₂) * ((v₂ : K) * (v₂ : K))) + ((6 : K) * c₁ * (c₂ * c₂) * (v₂ : K)) + ((3 : K) * c₁ * (c₂ * c₂)))]
  let sP2 : Polynomial K := polyOfList [(1 : K), (0 : K), (((4 : K) * c₁ * (c₂ * c₂) * ((v₂ : K) * (v₂ : K))) + ((8 : K) * c₁ * (c₂ * c₂) * (v₂ : K)) + ((4 : K) * c₁ * (c₂ * c₂)))]
  let sP3 : Polynomial K := polyOfList [(-1 : K), (0 : K), (((6 : K) * c₁ * (c₂ * c₂) * ((v₂ : K) * (v₂ : K))) + ((12 : K) * c₁ * (c₂ * c₂) * (v₂ : K)) + ((6 : K) * c₁ * (c₂ * c₂)))]
  let sP4 : Polynomial K := polyOfList [(-2 : K), (9 : K)]
  let sP5 : Polynomial K := polyOfList [(1 : K), (0 : K), ((c₁ * (c₂ * c₂) * ((v₂ : K) * (v₂ : K))) + ((2 : K) * c₁ * (c₂ * c₂) * (v₂ : K)) + (c₁ * (c₂ * c₂)))]
  obtain ⟨s, hs, hs_all⟩ := exists_ne_zero_eval_ne_zero [sP0, sP1, sP2, sP3, sP4, sP5] (by
    intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
    · exact poly_ne_zero_of_coeff 0 (by rw [polyOfList_coeff]; dsimp [listCoeff, List.getD]; exact (by norm_num : (1 : K) ≠ 0))
    · exact poly_ne_zero_of_coeff 0 (by rw [polyOfList_coeff]; dsimp [listCoeff, List.getD]; exact (by norm_num : (-2 : K) ≠ 0))
    · exact poly_ne_zero_of_coeff 0 (by rw [polyOfList_coeff]; dsimp [listCoeff, List.getD]; exact (by norm_num : (1 : K) ≠ 0))
    · exact poly_ne_zero_of_coeff 0 (by rw [polyOfList_coeff]; dsimp [listCoeff, List.getD]; exact (by norm_num : (-1 : K) ≠ 0))
    · exact poly_ne_zero_of_coeff 0 (by rw [polyOfList_coeff]; dsimp [listCoeff, List.getD]; exact (by norm_num : (-2 : K) ≠ 0))
    · exact poly_ne_zero_of_coeff 0 (by rw [polyOfList_coeff]; dsimp [listCoeff, List.getD]; exact (by norm_num : (1 : K) ≠ 0))
  )
  have hs_nz1 : (((12 : K) * s) + (1 : K)) ≠ 0 := by
    have hev := hs_all sP0 (by simp)
    convert hev using 1; simp only [sP0, polyOfList, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_zero]; ring
  have hs_nz2 : (((3 : K) * c₁ * (c₂ * c₂) * (s * s) * ((v₂ : K) * (v₂ : K))) + ((6 : K) * c₁ * (c₂ * c₂) * (s * s) * (v₂ : K)) + ((3 : K) * c₁ * (c₂ * c₂) * (s * s)) - (2 : K)) ≠ 0 := by
    have hev := hs_all sP1 (by simp)
    convert hev using 1; simp only [sP1, polyOfList, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_zero]; ring
  have hs_nz3 : (((4 : K) * c₁ * (c₂ * c₂) * (s * s) * ((v₂ : K) * (v₂ : K))) + ((8 : K) * c₁ * (c₂ * c₂) * (s * s) * (v₂ : K)) + ((4 : K) * c₁ * (c₂ * c₂) * (s * s)) + (1 : K)) ≠ 0 := by
    have hev := hs_all sP2 (by simp)
    convert hev using 1; simp only [sP2, polyOfList, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_zero]; ring
  have hs_nz4 : (((6 : K) * c₁ * (c₂ * c₂) * (s * s) * ((v₂ : K) * (v₂ : K))) + ((12 : K) * c₁ * (c₂ * c₂) * (s * s) * (v₂ : K)) + ((6 : K) * c₁ * (c₂ * c₂) * (s * s)) - (1 : K)) ≠ 0 := by
    have hev := hs_all sP3 (by simp)
    convert hev using 1; simp only [sP3, polyOfList, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_zero]; ring
  have hs_nz5 : (((9 : K) * s) - (2 : K)) ≠ 0 := by
    have hev := hs_all sP4 (by simp)
    convert hev using 1; simp only [sP4, polyOfList, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_zero]; ring
  have hs_nz6 : ((c₁ * (c₂ * c₂) * (s * s) * ((v₂ : K) * (v₂ : K))) + ((2 : K) * c₁ * (c₂ * c₂) * (s * s) * (v₂ : K)) + (c₁ * (c₂ * c₂) * (s * s)) + (1 : K)) ≠ 0 := by
    have hev := hs_all sP5 (by simp)
    convert hev using 1; simp only [sP5, polyOfList, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_zero]; ring
  have hcM0 := cHD1_eq2_M0_cond v₁ v₂ v₃ hc1 hc2 hs hv1 hv2 hv3 hv_nz1 hs_nz1 hs_nz2 hs_nz3 hs_nz4 hs_nz5 hs_nz6
  have hM0 := mkB1CurveBlockD_xtK hF₀ hF₁ hF₂ hF₃ 5 (by b1_om) (-v₂) (-v₁ - 1) 1 (by b1_om) 0 1
    (C_k := (((1 : K)) / (c₂))) (A_k := s) (div_ne_zero ((by norm_num : (1 : K) ≠ 0)) (hc2)) hs (.XE (.TE 0)) (.XL) hcM0.1 hcM0.2.1
    (-v₂ - 1) (-v₁ - 1) _ _ (by b1_om) (by b1_om) hcM0.2.2.1 hcM0.2.2.2
  have hcM1 := cHD1_eq2_M1_cond v₁ v₂ v₃ hc1 hc2 hs hv1 hv2 hv3 hv_nz1 hs_nz1 hs_nz2 hs_nz3 hs_nz4 hs_nz5 hs_nz6
  have hM1 := mkB1CurveBlockD_xtK hF₀ hF₁ hF₂ hF₃ 5 (by b1_om) (-v₂) (-v₁ - 1) 1 (by b1_om) 0 1
    (C_k := (((2 : K)) / (c₂))) (A_k := (1 : K)) (div_ne_zero ((by norm_num : (2 : K) ≠ 0)) (hc2)) (by norm_num : (1 : K) ≠ 0) (.XE (.TE 0)) (.XL) hcM1.1 hcM1.2.1
    (-v₂ - 1) (-v₁ - 1) _ _ (by b1_om) (by b1_om) hcM1.2.2.1 hcM1.2.2.2
  have hcM2 := cHD1_eq2_M2_cond v₁ v₂ v₃ hc1 hc2 hs hv1 hv2 hv3 hv_nz1 hs_nz1 hs_nz2 hs_nz3 hs_nz4 hs_nz5 hs_nz6
  have hM2 := mkB1CurveBlockD_xtK hF₀ hF₁ hF₂ hF₃ 5 (by b1_om) (-v₂) (-v₁ - 1) 1 (by b1_om) 0 1
    (C_k := (((1 : K)) / (c₂))) (A_k := (2 : K)) (div_ne_zero ((by norm_num : (1 : K) ≠ 0)) (hc2)) (by norm_num : (2 : K) ≠ 0) (.XE (.TE 0)) (.XL) hcM2.1 hcM2.2.1
    (-v₂ - 1) (-v₁ - 1) _ _ (by b1_om) (by b1_om) hcM2.2.2.1 hcM2.2.2.2
  have hcM3 := cHD1_eq2_M3_cond v₁ v₂ v₃ hc1 hc2 hs hv1 hv2 hv3 hv_nz1 hs_nz1 hs_nz2 hs_nz3 hs_nz4 hs_nz5 hs_nz6
  have hM3 := mkB1CurveBlockD_xtK hF₀ hF₁ hF₂ hF₃ 5 (by b1_om) (-v₂) (-v₁ - 1) 1 (by b1_om) 0 1
    (C_k := (((3 : K)) / (c₂))) (A_k := (1 : K)) (div_ne_zero ((by norm_num : (3 : K) ≠ 0)) (hc2)) (by norm_num : (1 : K) ≠ 0) (.XE (.TE 0)) (.XL) hcM3.1 hcM3.2.1
    (-v₂ - 1) (-v₁ - 1) _ _ (by b1_om) (by b1_om) hcM3.2.2.1 hcM3.2.2.2
  have hcM4 := cHD1_eq2_M4_cond v₁ v₂ v₃ hc1 hc2 hs hv1 hv2 hv3 hv_nz1 hs_nz1 hs_nz2 hs_nz3 hs_nz4 hs_nz5 hs_nz6
  have hM4 := mkB1CurveBlockD_xtK hF₀ hF₁ hF₂ hF₃ 5 (by b1_om) (-v₂) (-v₁ - 1) 1 (by b1_om) 0 1
    (C_k := (((1 : K)) / (c₂))) (A_k := (3 : K)) (div_ne_zero ((by norm_num : (1 : K) ≠ 0)) (hc2)) (by norm_num : (3 : K) ≠ 0) (.XE (.TE 0)) (.XL) hcM4.1 hcM4.2.1
    (-v₂ - 1) (-v₁ - 1) _ _ (by b1_om) (by b1_om) hcM4.2.2.1 hcM4.2.2.2
  have hcM5 := cHD1_eq2_M5_cond v₁ v₂ v₃ hc1 hc2 hs hv1 hv2 hv3 hv_nz1 hs_nz1 hs_nz2 hs_nz3 hs_nz4 hs_nz5 hs_nz6
  have hM5 := mkB1CurveBlockD_xtK hF₀ hF₁ hF₂ hF₃ 5 (by b1_om) (-v₂) (-v₁ - 1) 1 (by b1_om) 0 1
    (C_k := (((2 : K)) / (c₂))) (A_k := (3 : K)) (div_ne_zero ((by norm_num : (2 : K) ≠ 0)) (hc2)) (by norm_num : (3 : K) ≠ 0) (.XE (.TE 0)) (.XL) hcM5.1 hcM5.2.1
    (-v₂ - 1) (-v₁ - 1) _ _ (by b1_om) (by b1_om) hcM5.2.2.1 hcM5.2.2.2
  have hL0 := b1_step_ord_xt_staged hF₀ hF₁ hF₂ hF₃ hM0.2.2 hM1.2.2 hM2.2.2 _ _ _ _ _ (cHD1_eq2_L0_cond v₁ v₂ v₃ hc1 hc2 hs hv1 hv2 hv3 hv_nz1 hs_nz1 hs_nz2 hs_nz3 hs_nz4 hs_nz5 hs_nz6)
  have hL1 := b1_step_ord_xt_staged hF₀ hF₁ hF₂ hF₃ hL0.2.1 hM3.2.2 hM4.2.2 _ _ _ _ _ (cHD1_eq2_L1_cond v₁ v₂ v₃ hc1 hc2 hs hv1 hv2 hv3 hv_nz1 hs_nz1 hs_nz2 hs_nz3 hs_nz4 hs_nz5 hs_nz6)
  have hL2 := b1_step_ord_xt_staged hF₀ hF₁ hF₂ hF₃ hL0.2.2.1 hL1.2.2.1 hM5.2.2 _ _ _ _ _ (cHD1_eq2_L2_cond v₁ v₂ v₃ hc1 hc2 hs hv1 hv2 hv3 hv_nz1 hs_nz1 hs_nz2 hs_nz3 hs_nz4 hs_nz5 hs_nz6)
  have hL3 := b1_step_ord_xt_staged hF₀ hF₁ hF₂ hF₃ hL0.2.2.2 hL1.2.2.2 hL2.2.2.2 _ _ _ _ _ (cHD1_eq2_L3_cond v₁ v₂ v₃ hc1 hc2 hs hv1 hv2 hv3 hv_nz1 hs_nz1 hs_nz2 hs_nz3 hs_nz4 hs_nz5 hs_nz6)
  have hR0 := b1_step_ord_xt_staged hF₀ hF₁ hF₂ hF₃ hM2.2.2 hM4.2.2 hM5.2.2 _ _ _ _ _ (cHD1_eq2_R0_cond v₁ v₂ v₃ hc1 hc2 hs hv1 hv2 hv3 hv_nz1 hs_nz1 hs_nz2 hs_nz3 hs_nz4 hs_nz5 hs_nz6)
  have hR1 := b1_step_ord_xt_staged hF₀ hF₁ hF₂ hF₃ hM1.2.2 hM3.2.2 hR0.2.2.2 _ _ _ _ _ (cHD1_eq2_R1_cond v₁ v₂ v₃ hc1 hc2 hs hv1 hv2 hv3 hv_nz1 hs_nz1 hs_nz2 hs_nz3 hs_nz4 hs_nz5 hs_nz6)
  have hR2 := b1_step_ord_xt_staged hF₀ hF₁ hF₂ hF₃ hM0.2.2 hR1.2.2.1 hR0.2.2.1 _ _ _ _ _ (cHD1_eq2_R2_cond v₁ v₂ v₃ hc1 hc2 hs hv1 hv2 hv3 hv_nz1 hs_nz1 hs_nz2 hs_nz3 hs_nz4 hs_nz5 hs_nz6)
  have hR3 := b1_step_ord_xt_staged hF₀ hF₁ hF₂ hF₃ hR2.2.1 hR1.2.1 hR0.2.1 _ _ _ _ _ (cHD1_eq2_R3_cond v₁ v₂ v₃ hc1 hc2 hs hv1 hv2 hv3 hv_nz1 hs_nz1 hs_nz2 hs_nz3 hs_nz4 hs_nz5 hs_nz6)
  refine finish_xt_chamber ⟨hM0.1, hM0.2.1⟩ ⟨hM1.1, hM1.2.1⟩ ⟨hM2.1, hM2.2.1⟩
    ⟨hM3.1, hM3.2.1⟩ ⟨hM4.1, hM4.2.1⟩ ⟨hM5.1, hM5.2.1⟩
    hL0.1 hL1.1 hL2.1 hL3.1 hR0.1 hR1.1 hR2.1 hR3.1 1 1 0 ?_
  simp only [leftPath, rightPath, step₁₂₃, step₁₂₄, step₁₃₄, step₂₃₄, onTriple, readTriple,
    Function.update_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Fin.isValue, Fin.reduceEq, ↓reduceIte]
  exact pgl2_of_ord_neK hL2.2.1 hR3.2.2.1 1 0 (by dsimp; omega)

set_option linter.unusedVariables false in
private theorem cHD1_gt2_M0_cond {K : Type u} [Field K] [CharZero K]
    (v₁ v₂ v₃ : ℤ) {c₁ c₂ s : K}
    (hc1 : c₁ ≠ 0) (hc2 : c₂ ≠ 0) (hs : s ≠ 0)
    (hv1 : v₁ = -1)
    (hv2 : 0 ≤ v₂)
    (hlo : 2 * v₂ + 2 < v₃)
    (hv_nz1 : ((v₂ : K) + (1 : K)) ≠ 0)
    (hv_nz2 : (v₃ : K) ≠ 0)
    (hs_nz1 : (((12 : K) * s) + (1 : K)) ≠ 0)
    (hs_nz2 : (((9 : K) * s) - (2 : K)) ≠ 0) :
    XTCondQ (.XE (.TE 0)) 0 ((v₂) * 1 + (-v₂)) ⟨5, 0, [1]⟩ ⟨5, 0, [c₂ * ((((1 : K)) / (c₂)))]⟩ ∧
    XTCondQ (.XL) (match (.XE (.TE 0) : XTMode) with | .XL => 0 | .XR => (v₂) * 1 + (-v₂) | .XE _ => 0) ((v₃) * 1 + (-v₁ - 1))
      (xtAddJ (.XE (.TE 0)) ⟨5, 0, [1]⟩ ⟨5, 0, [c₂ * ((((1 : K)) / (c₂)))]⟩) ⟨5, 1, [s]⟩ ∧
    JPDivOK ⟨5, 0, [-((c₁) * ((((1 : K)) / (c₂))))]⟩ (xtAddJ (.XL) (xtAddJ (.XE (.TE 0)) ⟨5, 0, [1]⟩ ⟨5, 0, [c₂ * ((((1 : K)) / (c₂)))]⟩) ⟨5, 1, [s]⟩) ⟨4, 0, [(((-c₁)) / ((2 : K) * c₂))]⟩ ∧
    JPDivOK (jpMul ⟨5, 1, [s]⟩ ⟨4, 0, [(((-c₁)) / ((2 : K) * c₂))]⟩) ⟨5, 0, [(((1 : K)) / (c₂))]⟩ ⟨3, 1, [(((-c₁ * s)) / ((2 : K)))]⟩ := by
  try generalize h__d3 : (((12 : K) * s) + (1 : K)) = d__3 at *
  try generalize h__d4 : (((9 : K) * s) - (2 : K)) = d__4 at *
  try generalize h__d1 : ((v₂ : K) + (1 : K)) = d__1 at *
  refine ⟨⟨by b1_om, by b1_om, by b1_om, by b1_zto, by b1_nz_goal (by norm_num : (2 : K) ≠ 0)⟩, (by b1_om),
    ⟨by b1_om, by b1_nz_goal (by norm_num : (2 : K) ≠ 0), by b1_om, by b1_om, by b1_eq⟩,
    ⟨by b1_om, by b1_nz_goal (div_ne_zero ((by norm_num : (1 : K) ≠ 0)) (hc2)), by b1_om, by b1_om, by b1_eq⟩⟩

set_option linter.unusedVariables false in
private theorem cHD1_gt2_M1_cond {K : Type u} [Field K] [CharZero K]
    (v₁ v₂ v₃ : ℤ) {c₁ c₂ s : K}
    (hc1 : c₁ ≠ 0) (hc2 : c₂ ≠ 0) (hs : s ≠ 0)
    (hv1 : v₁ = -1)
    (hv2 : 0 ≤ v₂)
    (hlo : 2 * v₂ + 2 < v₃)
    (hv_nz1 : ((v₂ : K) + (1 : K)) ≠ 0)
    (hv_nz2 : (v₃ : K) ≠ 0)
    (hs_nz1 : (((12 : K) * s) + (1 : K)) ≠ 0)
    (hs_nz2 : (((9 : K) * s) - (2 : K)) ≠ 0) :
    XTCondQ (.XE (.TE 0)) 0 ((v₂) * 1 + (-v₂)) ⟨5, 0, [1]⟩ ⟨5, 0, [c₂ * ((((2 : K)) / (c₂)))]⟩ ∧
    XTCondQ (.XL) (match (.XE (.TE 0) : XTMode) with | .XL => 0 | .XR => (v₂) * 1 + (-v₂) | .XE _ => 0) ((v₃) * 1 + (-v₁ - 1))
      (xtAddJ (.XE (.TE 0)) ⟨5, 0, [1]⟩ ⟨5, 0, [c₂ * ((((2 : K)) / (c₂)))]⟩) ⟨5, 1, [(1 : K)]⟩ ∧
    JPDivOK ⟨5, 0, [-((c₁) * ((((2 : K)) / (c₂))))]⟩ (xtAddJ (.XL) (xtAddJ (.XE (.TE 0)) ⟨5, 0, [1]⟩ ⟨5, 0, [c₂ * ((((2 : K)) / (c₂)))]⟩) ⟨5, 1, [(1 : K)]⟩) ⟨4, 0, [(((-(2 : K) * c₁)) / ((3 : K) * c₂))]⟩ ∧
    JPDivOK (jpMul ⟨5, 1, [(1 : K)]⟩ ⟨4, 0, [(((-(2 : K) * c₁)) / ((3 : K) * c₂))]⟩) ⟨5, 0, [(((2 : K)) / (c₂))]⟩ ⟨4, 1, [(((-c₁)) / ((3 : K)))]⟩ := by
  try generalize h__d3 : (((12 : K) * s) + (1 : K)) = d__3 at *
  try generalize h__d4 : (((9 : K) * s) - (2 : K)) = d__4 at *
  try generalize h__d1 : ((v₂ : K) + (1 : K)) = d__1 at *
  refine ⟨⟨by b1_om, by b1_om, by b1_om, by b1_zto, by b1_nz_goal (by norm_num : (3 : K) ≠ 0)⟩, (by b1_om),
    ⟨by b1_om, by b1_nz_goal (by norm_num : (3 : K) ≠ 0), by b1_om, by b1_om, by b1_eq⟩,
    ⟨by b1_om, by b1_nz_goal (div_ne_zero ((by norm_num : (2 : K) ≠ 0)) (hc2)), by b1_om, by b1_om, by b1_eq⟩⟩

set_option linter.unusedVariables false in
private theorem cHD1_gt2_M2_cond {K : Type u} [Field K] [CharZero K]
    (v₁ v₂ v₃ : ℤ) {c₁ c₂ s : K}
    (hc1 : c₁ ≠ 0) (hc2 : c₂ ≠ 0) (hs : s ≠ 0)
    (hv1 : v₁ = -1)
    (hv2 : 0 ≤ v₂)
    (hlo : 2 * v₂ + 2 < v₃)
    (hv_nz1 : ((v₂ : K) + (1 : K)) ≠ 0)
    (hv_nz2 : (v₃ : K) ≠ 0)
    (hs_nz1 : (((12 : K) * s) + (1 : K)) ≠ 0)
    (hs_nz2 : (((9 : K) * s) - (2 : K)) ≠ 0) :
    XTCondQ (.XE (.TE 0)) 0 ((v₂) * 1 + (-v₂)) ⟨5, 0, [1]⟩ ⟨5, 0, [c₂ * ((((1 : K)) / (c₂)))]⟩ ∧
    XTCondQ (.XL) (match (.XE (.TE 0) : XTMode) with | .XL => 0 | .XR => (v₂) * 1 + (-v₂) | .XE _ => 0) ((v₃) * 1 + (-v₁ - 1))
      (xtAddJ (.XE (.TE 0)) ⟨5, 0, [1]⟩ ⟨5, 0, [c₂ * ((((1 : K)) / (c₂)))]⟩) ⟨5, 1, [(2 : K)]⟩ ∧
    JPDivOK ⟨5, 0, [-((c₁) * ((((1 : K)) / (c₂))))]⟩ (xtAddJ (.XL) (xtAddJ (.XE (.TE 0)) ⟨5, 0, [1]⟩ ⟨5, 0, [c₂ * ((((1 : K)) / (c₂)))]⟩) ⟨5, 1, [(2 : K)]⟩) ⟨4, 0, [(((-c₁)) / ((2 : K) * c₂))]⟩ ∧
    JPDivOK (jpMul ⟨5, 1, [(2 : K)]⟩ ⟨4, 0, [(((-c₁)) / ((2 : K) * c₂))]⟩) ⟨5, 0, [(((1 : K)) / (c₂))]⟩ ⟨4, 1, [(-c₁)]⟩ := by
  try generalize h__d3 : (((12 : K) * s) + (1 : K)) = d__3 at *
  try generalize h__d4 : (((9 : K) * s) - (2 : K)) = d__4 at *
  try generalize h__d1 : ((v₂ : K) + (1 : K)) = d__1 at *
  refine ⟨⟨by b1_om, by b1_om, by b1_om, by b1_zto, by b1_nz_goal (by norm_num : (2 : K) ≠ 0)⟩, (by b1_om),
    ⟨by b1_om, by b1_nz_goal (by norm_num : (2 : K) ≠ 0), by b1_om, by b1_om, by b1_eq⟩,
    ⟨by b1_om, by b1_nz_goal (div_ne_zero ((by norm_num : (1 : K) ≠ 0)) (hc2)), by b1_om, by b1_om, by b1_eq⟩⟩

set_option linter.unusedVariables false in
private theorem cHD1_gt2_M3_cond {K : Type u} [Field K] [CharZero K]
    (v₁ v₂ v₃ : ℤ) {c₁ c₂ s : K}
    (hc1 : c₁ ≠ 0) (hc2 : c₂ ≠ 0) (hs : s ≠ 0)
    (hv1 : v₁ = -1)
    (hv2 : 0 ≤ v₂)
    (hlo : 2 * v₂ + 2 < v₃)
    (hv_nz1 : ((v₂ : K) + (1 : K)) ≠ 0)
    (hv_nz2 : (v₃ : K) ≠ 0)
    (hs_nz1 : (((12 : K) * s) + (1 : K)) ≠ 0)
    (hs_nz2 : (((9 : K) * s) - (2 : K)) ≠ 0) :
    XTCondQ (.XE (.TE 0)) 0 ((v₂) * 1 + (-v₂)) ⟨5, 0, [1]⟩ ⟨5, 0, [c₂ * ((((3 : K)) / (c₂)))]⟩ ∧
    XTCondQ (.XL) (match (.XE (.TE 0) : XTMode) with | .XL => 0 | .XR => (v₂) * 1 + (-v₂) | .XE _ => 0) ((v₃) * 1 + (-v₁ - 1))
      (xtAddJ (.XE (.TE 0)) ⟨5, 0, [1]⟩ ⟨5, 0, [c₂ * ((((3 : K)) / (c₂)))]⟩) ⟨5, 1, [(1 : K)]⟩ ∧
    JPDivOK ⟨5, 0, [-((c₁) * ((((3 : K)) / (c₂))))]⟩ (xtAddJ (.XL) (xtAddJ (.XE (.TE 0)) ⟨5, 0, [1]⟩ ⟨5, 0, [c₂ * ((((3 : K)) / (c₂)))]⟩) ⟨5, 1, [(1 : K)]⟩) ⟨4, 0, [(((-(3 : K) * c₁)) / ((4 : K) * c₂))]⟩ ∧
    JPDivOK (jpMul ⟨5, 1, [(1 : K)]⟩ ⟨4, 0, [(((-(3 : K) * c₁)) / ((4 : K) * c₂))]⟩) ⟨5, 0, [(((3 : K)) / (c₂))]⟩ ⟨4, 1, [(((-c₁)) / ((4 : K)))]⟩ := by
  try generalize h__d3 : (((12 : K) * s) + (1 : K)) = d__3 at *
  try generalize h__d4 : (((9 : K) * s) - (2 : K)) = d__4 at *
  try generalize h__d1 : ((v₂ : K) + (1 : K)) = d__1 at *
  refine ⟨⟨by b1_om, by b1_om, by b1_om, by b1_zto, by b1_nz_goal (by norm_num : (4 : K) ≠ 0)⟩, (by b1_om),
    ⟨by b1_om, by b1_nz_goal (by norm_num : (4 : K) ≠ 0), by b1_om, by b1_om, by b1_eq⟩,
    ⟨by b1_om, by b1_nz_goal (div_ne_zero ((by norm_num : (3 : K) ≠ 0)) (hc2)), by b1_om, by b1_om, by b1_eq⟩⟩

set_option linter.unusedVariables false in
private theorem cHD1_gt2_M4_cond {K : Type u} [Field K] [CharZero K]
    (v₁ v₂ v₃ : ℤ) {c₁ c₂ s : K}
    (hc1 : c₁ ≠ 0) (hc2 : c₂ ≠ 0) (hs : s ≠ 0)
    (hv1 : v₁ = -1)
    (hv2 : 0 ≤ v₂)
    (hlo : 2 * v₂ + 2 < v₃)
    (hv_nz1 : ((v₂ : K) + (1 : K)) ≠ 0)
    (hv_nz2 : (v₃ : K) ≠ 0)
    (hs_nz1 : (((12 : K) * s) + (1 : K)) ≠ 0)
    (hs_nz2 : (((9 : K) * s) - (2 : K)) ≠ 0) :
    XTCondQ (.XE (.TE 0)) 0 ((v₂) * 1 + (-v₂)) ⟨5, 0, [1]⟩ ⟨5, 0, [c₂ * ((((1 : K)) / (c₂)))]⟩ ∧
    XTCondQ (.XL) (match (.XE (.TE 0) : XTMode) with | .XL => 0 | .XR => (v₂) * 1 + (-v₂) | .XE _ => 0) ((v₃) * 1 + (-v₁ - 1))
      (xtAddJ (.XE (.TE 0)) ⟨5, 0, [1]⟩ ⟨5, 0, [c₂ * ((((1 : K)) / (c₂)))]⟩) ⟨5, 1, [(3 : K)]⟩ ∧
    JPDivOK ⟨5, 0, [-((c₁) * ((((1 : K)) / (c₂))))]⟩ (xtAddJ (.XL) (xtAddJ (.XE (.TE 0)) ⟨5, 0, [1]⟩ ⟨5, 0, [c₂ * ((((1 : K)) / (c₂)))]⟩) ⟨5, 1, [(3 : K)]⟩) ⟨4, 0, [(((-c₁)) / ((2 : K) * c₂))]⟩ ∧
    JPDivOK (jpMul ⟨5, 1, [(3 : K)]⟩ ⟨4, 0, [(((-c₁)) / ((2 : K) * c₂))]⟩) ⟨5, 0, [(((1 : K)) / (c₂))]⟩ ⟨4, 1, [(((-(3 : K) * c₁)) / ((2 : K)))]⟩ := by
  try generalize h__d3 : (((12 : K) * s) + (1 : K)) = d__3 at *
  try generalize h__d4 : (((9 : K) * s) - (2 : K)) = d__4 at *
  try generalize h__d1 : ((v₂ : K) + (1 : K)) = d__1 at *
  refine ⟨⟨by b1_om, by b1_om, by b1_om, by b1_zto, by b1_nz_goal (by norm_num : (2 : K) ≠ 0)⟩, (by b1_om),
    ⟨by b1_om, by b1_nz_goal (by norm_num : (2 : K) ≠ 0), by b1_om, by b1_om, by b1_eq⟩,
    ⟨by b1_om, by b1_nz_goal (div_ne_zero ((by norm_num : (1 : K) ≠ 0)) (hc2)), by b1_om, by b1_om, by b1_eq⟩⟩

set_option linter.unusedVariables false in
private theorem cHD1_gt2_M5_cond {K : Type u} [Field K] [CharZero K]
    (v₁ v₂ v₃ : ℤ) {c₁ c₂ s : K}
    (hc1 : c₁ ≠ 0) (hc2 : c₂ ≠ 0) (hs : s ≠ 0)
    (hv1 : v₁ = -1)
    (hv2 : 0 ≤ v₂)
    (hlo : 2 * v₂ + 2 < v₃)
    (hv_nz1 : ((v₂ : K) + (1 : K)) ≠ 0)
    (hv_nz2 : (v₃ : K) ≠ 0)
    (hs_nz1 : (((12 : K) * s) + (1 : K)) ≠ 0)
    (hs_nz2 : (((9 : K) * s) - (2 : K)) ≠ 0) :
    XTCondQ (.XE (.TE 0)) 0 ((v₂) * 1 + (-v₂)) ⟨5, 0, [1]⟩ ⟨5, 0, [c₂ * ((((2 : K)) / (c₂)))]⟩ ∧
    XTCondQ (.XL) (match (.XE (.TE 0) : XTMode) with | .XL => 0 | .XR => (v₂) * 1 + (-v₂) | .XE _ => 0) ((v₃) * 1 + (-v₁ - 1))
      (xtAddJ (.XE (.TE 0)) ⟨5, 0, [1]⟩ ⟨5, 0, [c₂ * ((((2 : K)) / (c₂)))]⟩) ⟨5, 1, [(3 : K)]⟩ ∧
    JPDivOK ⟨5, 0, [-((c₁) * ((((2 : K)) / (c₂))))]⟩ (xtAddJ (.XL) (xtAddJ (.XE (.TE 0)) ⟨5, 0, [1]⟩ ⟨5, 0, [c₂ * ((((2 : K)) / (c₂)))]⟩) ⟨5, 1, [(3 : K)]⟩) ⟨4, 0, [(((-(2 : K) * c₁)) / ((3 : K) * c₂))]⟩ ∧
    JPDivOK (jpMul ⟨5, 1, [(3 : K)]⟩ ⟨4, 0, [(((-(2 : K) * c₁)) / ((3 : K) * c₂))]⟩) ⟨5, 0, [(((2 : K)) / (c₂))]⟩ ⟨4, 1, [(-c₁)]⟩ := by
  try generalize h__d3 : (((12 : K) * s) + (1 : K)) = d__3 at *
  try generalize h__d4 : (((9 : K) * s) - (2 : K)) = d__4 at *
  try generalize h__d1 : ((v₂ : K) + (1 : K)) = d__1 at *
  refine ⟨⟨by b1_om, by b1_om, by b1_om, by b1_zto, by b1_nz_goal (by norm_num : (3 : K) ≠ 0)⟩, (by b1_om),
    ⟨by b1_om, by b1_nz_goal (by norm_num : (3 : K) ≠ 0), by b1_om, by b1_om, by b1_eq⟩,
    ⟨by b1_om, by b1_nz_goal (div_ne_zero ((by norm_num : (2 : K) ≠ 0)) (hc2)), by b1_om, by b1_om, by b1_eq⟩⟩

set_option linter.unusedVariables false in
set_option maxHeartbeats 2400000 in
private theorem cHD1_gt2_L0_cond {K : Type u} [Field K] [CharZero K]
    (v₁ v₂ v₃ : ℤ) {c₁ c₂ s : K}
    (hc1 : c₁ ≠ 0) (hc2 : c₂ ≠ 0) (hs : s ≠ 0)
    (hv1 : v₁ = -1)
    (hv2 : 0 ≤ v₂)
    (hlo : 2 * v₂ + 2 < v₃)
    (hv_nz1 : ((v₂ : K) + (1 : K)) ≠ 0)
    (hv_nz2 : (v₃ : K) ≠ 0)
    (hs_nz1 : (((12 : K) * s) + (1 : K)) ≠ 0)
    (hs_nz2 : (((9 : K) * s) - (2 : K)) ≠ 0) :
    B1StepStgCond ⟨.XE (.TL), .XR, .XE (.TL), .XL, .XL, .XE (.TR), .XL, .XL, .XR, .XE (.TE 0), .XE (.TE 2), .XL, .XR, .XL, .XL, .XL⟩ (-1) (v₂) (v₃) (c₁) c₂
      ⟨(-v₁ - 1), (-v₁ - 1), (-v₂), (-v₂ - 1)⟩ ⟨(-v₁ - 1), (-v₁ - 1), (-v₂), (-v₂ - 1)⟩ ⟨(-v₁ - 1), (-v₁ - 1), (-v₂), (-v₂ - 1)⟩
      ⟨⟨5, 1, [s]⟩, ⟨3, 1, [(((-c₁ * s)) / ((2 : K)))]⟩, ⟨5, 0, [(((1 : K)) / (c₂))]⟩, ⟨4, 0, [(((-c₁)) / ((2 : K) * c₂))]⟩⟩
      ⟨⟨5, 1, [(1 : K)]⟩, ⟨4, 1, [(((-c₁)) / ((3 : K)))]⟩, ⟨5, 0, [(((2 : K)) / (c₂))]⟩, ⟨4, 0, [(((-(2 : K) * c₁)) / ((3 : K) * c₂))]⟩⟩
      ⟨⟨5, 1, [(2 : K)]⟩, ⟨4, 1, [(-c₁)]⟩, ⟨5, 0, [(((1 : K)) / (c₂))]⟩, ⟨4, 0, [(((-c₁)) / ((2 : K) * c₂))]⟩⟩
      ⟨(-2 * v₁ + v₃ - 2), (-2 * v₁ + v₃ - 2), (-v₁ - v₂ + v₃ - 1), (-v₁ - v₂ + v₃ - 2)⟩ ⟨(-v₃), (v₂ - v₃ + 1), (-v₁ - 2 * v₂ - 2), (-v₂ - 1)⟩ ⟨(-v₃), (-v₃), (-v₂), (-v₂ - 1)⟩
      ⟨⟨4, 1, [(((-c₁ * s)) / ((2 : K) * c₂))]⟩,
       ⟨4, 1, [(((-(2 : K) * c₁)) / ((3 : K) * c₂))]⟩,
       ⟨4, 1, [(((-c₁)) / (c₂))]⟩,
       ⟨2, 2, [s]⟩,
       ⟨2, 1, [(((2 : K)) / (c₂)), (((-(2 : K) * c₁ * s)) / (c₂))]⟩,
       ⟨4, 1, [(((-c₁ * s)) / (c₂ * c₂))]⟩,
       ⟨4, 0, [(((-c₁)) / ((2 : K) * c₂ * c₂)), (((c₁ * c₁ * s)) / ((2 : K) * c₂ * c₂))]⟩,
       ⟨4, 0, [(((c₁ * c₁)) / ((3 : K) * c₂ * c₂))]⟩,
       ⟨4, 3, [(((-c₁ * s)) / (c₂))]⟩,
       ⟨2, 1, [(((-c₁ * c₁ * c₁)) / ((3 : K) * c₂ * c₂ * c₂))]⟩,
       ⟨2, 2, [(((-c₁ * c₁ * c₁ * s)) / ((6 : K) * c₂ * c₂))]⟩,
       ⟨4, 3, [((((2 : K) * c₁ * c₁ * s)) / ((3 : K) * c₂))]⟩,
       ⟨4, 2, [(((-c₁ * c₁)) / ((3 : K) * c₂)), (((-c₁ * c₁ * c₁ * s)) / ((3 : K) * c₂))]⟩,
       ⟨4, 3, [(((-c₁ * c₁ * c₁ * s)) / ((3 : K) * c₂ * c₂ * c₂))]⟩,
       ⟨2, 2, [(((-c₁ * s)) / ((2 : K)))]⟩,
       ⟨2, 1, [(((-c₁)) / (c₂))]⟩,
       ⟨4, -1, [(((-c₂ * c₂)) / (c₁ * s)), (-c₂ * c₂)]⟩,
       ⟨4, 0, [(((-(2 : K) * c₁)) / ((3 : K)))]⟩,
       ⟨2, 0, [(1 : K), (-c₁ * s)]⟩,
       ⟨4, 0, [(1 : K), (c₁ * s)]⟩,
       ⟨4, 0, [(1 : K), (-c₁ * s)]⟩,
       ⟨2, 0, [c₁, (c₁ * c₁ * s)]⟩,
       ⟨1, 0, [c₂]⟩,
       ⟨1, 0, [(1 : K)]⟩,
       ⟨4, 0, [c₁, (-c₁ * c₁ * s), (c₁ * c₁ * c₁ * s * s), (-c₁ * c₁ * c₁ * c₁ * s * s * s)]⟩,
       ⟨4, 0, [c₂, ((v₂ : K) * c₁ * c₂ * s), ((((v₂ : K) * (v₂ : K) * c₁ * c₁ * c₂ * s * s - (v₂ : K) * c₁ * c₁ * c₂ * s * s)) / ((2 : K))), ((((v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂ * s * s * s - (3 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂ * s * s * s + (2 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂ * s * s * s)) / ((6 : K)))]⟩,
       ⟨1, 0, [(1 : K)]⟩,
       ⟨4, 0, [c₁, (c₁ * c₁ * s), (c₁ * c₁ * c₁ * s * s), (c₁ * c₁ * c₁ * c₁ * s * s * s)]⟩,
       ⟨4, 0, [c₂, (-(v₂ : K) * c₁ * c₂ * s), ((((v₂ : K) * (v₂ : K) * c₁ * c₁ * c₂ * s * s - (v₂ : K) * c₁ * c₁ * c₂ * s * s)) / ((2 : K))), (((-(v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂ * s * s * s + (3 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂ * s * s * s - (2 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂ * s * s * s)) / ((6 : K)))]⟩,
       ⟨2, 0, [(1 : K), (-(v₃ : K) * c₁ * s)]⟩,
       ⟨2, 1, [((((2 : K) * c₁)) / (c₂))]⟩,
       ⟨1, 1, [(2 : K)]⟩,
       ⟨1, 2, [((((2 : K) * c₁)) / (c₂))]⟩,
       ⟨4, 1, [(((-c₁ * c₁ * s)) / (c₂ * c₂)), (((c₁ * c₁ * c₁ * s * s)) / (c₂ * c₂)), (((-c₁ * c₁ * c₁ * c₁ * s * s * s)) / (c₂ * c₂)), (((c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s)) / (c₂ * c₂))]⟩,
       ⟨4, 1, [(((-c₁ * s)) / (c₂)), (((-(v₂ : K) * c₁ * c₁ * s * s)) / (c₂)), (((-(v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * s * s * s + (v₂ : K) * c₁ * c₁ * c₁ * s * s * s)) / ((2 : K) * c₂)), (((-(v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s * s * s * s + (3 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s * s * s * s - (2 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s * s * s * s)) / ((6 : K) * c₂))]⟩,
       ⟨2, 0, [(((c₁ * c₁)) / ((3 : K) * c₂ * c₂)), (((-(v₃ : K) * c₁ * c₁ * c₁ * s)) / ((3 : K) * c₂ * c₂))]⟩,
       ⟨4, 0, [(((-c₁ * c₁ * c₁)) / ((6 : K) * c₂ * c₂ * c₂)), ((((v₂ : K) * c₁ * c₁ * c₁ * c₁ * s + c₁ * c₁ * c₁ * c₁ * s)) / ((6 : K) * c₂ * c₂ * c₂)), (((-(v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s)) / ((12 : K) * c₂ * c₂ * c₂)), ((((v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s - (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s)) / ((36 : K) * c₂ * c₂ * c₂))]⟩,
       ⟨4, 0, [(((-c₁ * c₁)) / ((6 : K) * c₂ * c₂))]⟩,
       ⟨2, 3, [((((v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s + c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s)) / ((6 : K) * c₂ * c₂ * c₂ * c₂)), (((-(v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s - c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s)) / ((6 : K) * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨2, 2, [(((c₁ * c₁ * c₁ * c₁ * c₁ * s)) / ((3 : K) * c₂ * c₂ * c₂ * c₂ * c₂)), (((-(v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s)) / ((3 : K) * c₂ * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨2, 4, [(((-(v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s - c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s)) / ((3 : K) * c₂ * c₂ * c₂ * c₂ * c₂)), ((((v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s + c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s)) / ((3 : K) * c₂ * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨2, 4, [(((-(v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s - c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s)) / ((6 : K) * c₂ * c₂ * c₂ * c₂ * c₂)), ((((v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s + c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s)) / ((6 : K) * c₂ * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 2, [(((c₁ * c₁ * c₁ * c₁ * s)) / ((3 : K) * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 2, [(((c₁ * c₁ * c₁ * c₁ * s)) / ((3 : K) * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨2, 2, [((v₂ : K) * c₁ * c₁ * s * s + c₁ * c₁ * s * s), ((v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * s * s * s + (v₃ : K) * c₁ * c₁ * c₁ * s * s * s)]⟩,
       ⟨2, 2, [((((v₂ : K) * c₁ * c₁ * s * s + c₁ * c₁ * s * s)) / ((2 : K))), ((((v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * s * s * s + (v₃ : K) * c₁ * c₁ * c₁ * s * s * s)) / ((2 : K)))]⟩,
       ⟨1, 0, [(((-c₂)) / (c₁))]⟩,
       ⟨2, -2, [(((1 : K)) / (((v₂ : K) + (1 : K)) * c₁ * c₁ * s * s)), (((-(v₃ : K))) / (c₁ * s * ((v₂ : K) + (1 : K))))]⟩,
       ⟨2, -2, [(((2 : K)) / (((v₂ : K) + (1 : K)) * c₁ * c₁ * s * s)), (((-(2 : K) * (v₃ : K))) / (c₁ * s * ((v₂ : K) + (1 : K))))]⟩,
       ⟨1, 0, [(((-c₁)) / (c₂))]⟩,
       ⟨⟨2, 0, [(((1 : K)) / (s * ((v₂ : K) + (1 : K)) * c₁ * c₁)), (((-(v₃ : K))) / (c₁ * ((v₂ : K) + (1 : K))))]⟩, ⟨2, 0, [(((-(1 : K))) / (c₁ * s * ((v₂ : K) + (1 : K)))), (((v₃ : K)) / (((v₂ : K) + (1 : K))))]⟩, ⟨2, -1, [(((2 : K)) / (c₂ * ((v₂ : K) + (1 : K)) * c₁ * c₁ * s * s)), (((-(2 : K) * (v₃ : K) - (2 : K))) / (c₁ * c₂ * s * ((v₂ : K) + (1 : K))))]⟩, ⟨2, -1, [(((-(2 : K))) / (c₁ * c₂ * ((v₂ : K) + (1 : K)) * s * s)), ((((2 : K) * (v₃ : K))) / (c₂ * s * ((v₂ : K) + (1 : K))))]⟩⟩,
       ⟨⟨1, 2, [((v₂ : K) * c₁ * c₁ * s * s + c₁ * c₁ * s * s)]⟩, ⟨1, 1, [((v₂ : K) * c₁ * c₁ * c₂ * s + c₁ * c₁ * c₂ * s)]⟩, ⟨1, 1, [(((-c₁ * s)) / (c₂ * c₂))]⟩, ⟨1, 0, [(((-c₁)) / (c₂))]⟩⟩,
       ⟨⟨1, 2, [((((v₂ : K) * c₁ * c₁ * s * s + c₁ * c₁ * s * s)) / ((2 : K)))]⟩, ⟨1, 2, [(((-(v₂ : K) * c₁ * c₁ * c₁ * s * s - c₁ * c₁ * c₁ * s * s)) / ((3 : K)))]⟩, ⟨1, 0, [(((1 : K)) / ((2 : K) * c₂))]⟩, ⟨1, 0, [(((-c₁)) / ((3 : K) * c₂))]⟩⟩⟩ := by
  dsimp (config := { zeta := true, beta := true, iota := true, proj := true }) only [B1StepStgCond]
  subst hv1
  try generalize h__d3 : (((12 : K) * s) + (1 : K)) = d__3 at *
  try generalize h__d4 : (((9 : K) * s) - (2 : K)) = d__4 at *
  try generalize h__d1 : ((v₂ : K) + (1 : K)) = d__1 at *
  refine ⟨⟨by b1_om, by b1_om, by b1_om, by b1_om, by b1_om, by b1_om,
      by b1_om, by b1_om, by b1_om, by b1_om, by b1_om, by b1_om, by b1_om, by b1_om,
      by b1_om, by b1_om, by b1_om, by b1_om⟩,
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
      ⟨by b1_om, by b1_om, by b1_om, by b1_zto, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hv_nz1) hs) hs) hs) hc1) hc1) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (6 : K) ≠ 0)) hc2) hc2) hc2) hc2))⟩, by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp⟩,
     ⟨⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-1 : K) ≠ 0)) hs) hc1) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (3 : K) ≠ 0)) hc2) hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-1 : K) ≠ 0)) hs) hc1) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (3 : K) ≠ 0)) hc2) hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-1 : K) ≠ 0)) hs) hc1) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (3 : K) ≠ 0)) hc2) hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hv_nz1) hc1) hc1) hs) hs, by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hv_nz1) hc1) hc1) hs) hs) ((by norm_num : (2 : K) ≠ 0))), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero ((by norm_num : (-1 : K) ≠ 0)) hc2) (hc1)), by b1_om, by b1_om, by b1_eq⟩,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp⟩⟩

set_option linter.unusedVariables false in
set_option maxHeartbeats 2400000 in
private theorem cHD1_gt2_L1_cond {K : Type u} [Field K] [CharZero K]
    (v₁ v₂ v₃ : ℤ) {c₁ c₂ s : K}
    (hc1 : c₁ ≠ 0) (hc2 : c₂ ≠ 0) (hs : s ≠ 0)
    (hv1 : v₁ = -1)
    (hv2 : 0 ≤ v₂)
    (hlo : 2 * v₂ + 2 < v₃)
    (hv_nz1 : ((v₂ : K) + (1 : K)) ≠ 0)
    (hv_nz2 : (v₃ : K) ≠ 0)
    (hs_nz1 : (((12 : K) * s) + (1 : K)) ≠ 0)
    (hs_nz2 : (((9 : K) * s) - (2 : K)) ≠ 0) :
    B1StepStgCond ⟨.XE (.TL), .XR, .XE (.TL), .XL, .XL, .XE (.TR), .XL, .XL, .XL, .XL, .XR, .XL, .XR, .XL, .XE (.TE 1), .XL⟩ (-1) (v₂) (v₃) (c₁) c₂
      ⟨(-2 * v₁ + v₃ - 2), (-2 * v₁ + v₃ - 2), (-v₁ - v₂ + v₃ - 1), (-v₁ - v₂ + v₃ - 2)⟩ ⟨(-v₁ - 1), (-v₁ - 1), (-v₂), (-v₂ - 1)⟩ ⟨(-v₁ - 1), (-v₁ - 1), (-v₂), (-v₂ - 1)⟩
      ⟨⟨2, 0, [(((1 : K)) / (s * ((v₂ : K) + (1 : K)) * c₁ * c₁)), (((-(v₃ : K))) / (c₁ * ((v₂ : K) + (1 : K))))]⟩, ⟨2, 0, [(((-(1 : K))) / (c₁ * s * ((v₂ : K) + (1 : K)))), (((v₃ : K)) / (((v₂ : K) + (1 : K))))]⟩, ⟨2, -1, [(((2 : K)) / (c₂ * ((v₂ : K) + (1 : K)) * c₁ * c₁ * s * s)), (((-(2 : K) * (v₃ : K) - (2 : K))) / (c₁ * c₂ * s * ((v₂ : K) + (1 : K))))]⟩, ⟨2, -1, [(((-(2 : K))) / (c₁ * c₂ * ((v₂ : K) + (1 : K)) * s * s)), ((((2 : K) * (v₃ : K))) / (c₂ * s * ((v₂ : K) + (1 : K))))]⟩⟩
      ⟨⟨5, 1, [(1 : K)]⟩, ⟨4, 1, [(((-c₁)) / ((4 : K)))]⟩, ⟨5, 0, [(((3 : K)) / (c₂))]⟩, ⟨4, 0, [(((-(3 : K) * c₁)) / ((4 : K) * c₂))]⟩⟩
      ⟨⟨5, 1, [(3 : K)]⟩, ⟨4, 1, [(((-(3 : K) * c₁)) / ((2 : K)))]⟩, ⟨5, 0, [(((1 : K)) / (c₂))]⟩, ⟨4, 0, [(((-c₁)) / ((2 : K) * c₂))]⟩⟩
      ⟨(-3 * v₁ + 2 * v₃ - 3), (-3 * v₁ + 2 * v₃ - 3), (-2 * v₁ - v₂ + 2 * v₃ - 2), (-2 * v₁ - v₂ + 2 * v₃ - 3)⟩ ⟨(-v₃), (-v₁ - v₃ - 1), (-2 * v₁ - 2 * v₂ + v₃ - 3), (-2 * v₁ - 2 * v₂ + v₃ - 4)⟩ ⟨(-v₃), (v₁ - 2 * v₃ + 1), (v₁ + 2), (2 * v₁ - v₃ + 2)⟩
      ⟨⟨2, -1, [(((-(2 : K))) / (c₂ * ((v₂ : K) + (1 : K)) * ((v₂ : K) + (1 : K)) * c₁ * c₁ * c₁ * s * s * s)), ((((4 : K) * (v₃ : K))) / (c₂ * c₁ * c₁ * s * s * ((v₂ : K) + (1 : K)) * ((v₂ : K) + (1 : K))))]⟩,
       ⟨2, 1, [(((-(3 : K) * c₁)) / ((4 : K) * c₂))]⟩,
       ⟨2, 1, [(((-(3 : K) * c₁)) / ((2 : K) * c₂))]⟩,
       ⟨2, 1, [(((1 : K)) / (s * ((v₂ : K) + (1 : K)) * c₁ * c₁)), (((-(v₃ : K))) / (c₁ * ((v₂ : K) + (1 : K))))]⟩,
       ⟨2, 0, [(((6 : K)) / (c₂ * ((v₂ : K) + (1 : K)) * c₁ * c₁ * s * s)), (((-(12 : K) * (v₃ : K) - (21 : K))) / ((2 : K) * c₁ * c₂ * s * ((v₂ : K) + (1 : K))))]⟩,
       ⟨2, 0, [(((-(3 : K))) / ((2 : K) * c₁ * s * ((v₂ : K) + (1 : K)) * c₂ * c₂)), ((((3 : K) * (v₃ : K))) / ((2 : K) * ((v₂ : K) + (1 : K)) * c₂ * c₂))]⟩,
       ⟨2, -1, [(((-(2 : K))) / (c₁ * ((v₂ : K) + (1 : K)) * c₂ * c₂ * s * s)), ((((4 : K) * (v₃ : K) + (3 : K))) / ((2 : K) * s * ((v₂ : K) + (1 : K)) * c₂ * c₂))]⟩,
       ⟨2, 0, [((((3 : K) * c₁ * c₁)) / ((8 : K) * c₂ * c₂))]⟩,
       ⟨2, 1, [(((-(6 : K))) / (c₂ * ((v₂ : K) + (1 : K)) * ((v₂ : K) + (1 : K)) * c₁ * c₁ * c₁ * s * s * s)), ((((12 : K) * (v₃ : K))) / (c₂ * c₁ * c₁ * s * s * ((v₂ : K) + (1 : K)) * ((v₂ : K) + (1 : K))))]⟩,
       ⟨2, 0, [(((-(9 : K) * c₁)) / ((4 : K) * ((v₂ : K) + (1 : K)) * s * s * c₂ * c₂ * c₂)), ((((9 : K) * (v₃ : K) * c₁ * c₁)) / ((4 : K) * s * ((v₂ : K) + (1 : K)) * c₂ * c₂ * c₂))]⟩,
       ⟨2, 1, [(((-(3 : K) * c₁)) / ((8 : K) * s * ((v₂ : K) + (1 : K)) * c₂ * c₂)), ((((3 : K) * (v₃ : K) * c₁ * c₁)) / ((8 : K) * ((v₂ : K) + (1 : K)) * c₂ * c₂))]⟩,
       ⟨2, 2, [(((9 : K)) / ((8 : K) * c₂ * s * ((v₂ : K) + (1 : K)))), (((-(9 : K) * (v₃ : K) * c₁)) / ((8 : K) * c₂ * ((v₂ : K) + (1 : K))))]⟩,
       ⟨2, 1, [(((-(3 : K))) / ((2 : K) * c₂ * ((v₂ : K) + (1 : K)) * s * s)), ((((12 : K) * (v₃ : K) * c₁ - (9 : K) * c₁)) / ((8 : K) * c₂ * s * ((v₂ : K) + (1 : K))))]⟩,
       ⟨2, 1, [(((-(9 : K))) / ((4 : K) * c₁ * ((v₂ : K) + (1 : K)) * ((v₂ : K) + (1 : K)) * c₂ * c₂ * c₂ * s * s * s)), ((((9 : K) * (v₃ : K))) / ((2 : K) * s * s * ((v₂ : K) + (1 : K)) * ((v₂ : K) + (1 : K)) * c₂ * c₂ * c₂))]⟩,
       ⟨2, 1, [(((-(1 : K))) / (c₁ * s * ((v₂ : K) + (1 : K)))), (((v₃ : K)) / (((v₂ : K) + (1 : K))))]⟩,
       ⟨2, 0, [(((-(6 : K))) / (c₁ * c₂ * ((v₂ : K) + (1 : K)) * s * s)), ((((6 : K) * (v₃ : K))) / (c₂ * s * ((v₂ : K) + (1 : K))))]⟩,
       ⟨2, 0, [(((-(2 : K) * (v₂ : K) * c₁ * c₂ * c₂ * s - (2 : K) * c₁ * c₂ * c₂ * s)) / ((3 : K))), (((-(4 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₂ * c₂ * s * s - (3 : K) * (v₂ : K) * c₁ * c₁ * c₂ * c₂ * s * s - (4 : K) * (v₃ : K) * c₁ * c₁ * c₂ * c₂ * s * s - (3 : K) * c₁ * c₁ * c₂ * c₂ * s * s)) / ((6 : K)))]⟩,
       ⟨2, 1, [(((-(3 : K) * (v₂ : K) * c₁ * c₁ * c₁ * s * s - (3 : K) * c₁ * c₁ * c₁ * s * s)) / ((16 : K))), (((-(3 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s * s * s - (3 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s * s * s)) / ((16 : K)))]⟩,
       ⟨2, 0, [(1 : K), (((-(7 : K) * c₁ * s)) / ((4 : K)))]⟩,
       ⟨2, 0, [(1 : K), ((((3 : K) * c₁ * s)) / ((4 : K)))]⟩,
       ⟨2, 0, [(1 : K), (((-(3 : K) * c₁ * s)) / ((4 : K)))]⟩,
       ⟨2, 0, [c₁, ((((7 : K) * c₁ * c₁ * s)) / ((4 : K)))]⟩,
       ⟨1, 0, [c₂]⟩,
       ⟨1, 0, [(1 : K)]⟩,
       ⟨1, 0, [c₁]⟩,
       ⟨1, 0, [c₂]⟩,
       ⟨2, 0, [(1 : K), ((((3 : K) * (v₃ : K) * c₁ * s)) / ((4 : K)))]⟩,
       ⟨1, 0, [c₁]⟩,
       ⟨1, 0, [c₂]⟩,
       ⟨2, 0, [(1 : K), (((-(3 : K) * (v₃ : K) * c₁ * s)) / ((4 : K)))]⟩,
       ⟨2, 0, [(((6 : K)) / (c₁ * c₂ * ((v₂ : K) + (1 : K)) * s * s)), (((-(6 : K) * (v₃ : K))) / (c₂ * s * ((v₂ : K) + (1 : K))))]⟩,
       ⟨1, 0, [(((6 : K)) / (((v₂ : K) + (1 : K)) * c₁ * c₁ * s * s))]⟩,
       ⟨1, 0, [(((36 : K)) / (c₂ * ((v₂ : K) + (1 : K)) * ((v₂ : K) + (1 : K)) * c₁ * c₁ * c₁ * s * s * s * s))]⟩,
       ⟨1, 0, [(((-(3 : K))) / ((2 : K) * s * ((v₂ : K) + (1 : K)) * c₂ * c₂))]⟩,
       ⟨2, 0, [(1 : K)]⟩,
       ⟨2, 0, [((((3 : K) * c₁ * c₁)) / ((8 : K) * c₂ * c₂)), (((-(9 : K) * (v₃ : K) * c₁ * c₁ * c₁ * s)) / ((32 : K) * c₂ * c₂))]⟩,
       ⟨1, -1, [(((-(3 : K) * c₁)) / ((4 : K) * ((v₂ : K) + (1 : K)) * s * s * c₂ * c₂ * c₂))]⟩,
       ⟨2, 0, [((((3 : K) * c₁ * c₁)) / ((8 : K) * c₂ * c₂))]⟩,
       ⟨1, 0, [(((-(9 : K) * c₁ * c₁)) / ((16 : K) * s * ((v₂ : K) + (1 : K)) * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 0, [((((27 : K) * c₁)) / ((8 : K) * ((v₂ : K) + (1 : K)) * ((v₂ : K) + (1 : K)) * s * s * s * c₂ * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 0, [((((27 : K) * c₁)) / ((8 : K) * ((v₂ : K) + (1 : K)) * ((v₂ : K) + (1 : K)) * s * s * s * c₂ * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 0, [((((27 : K) * c₁)) / ((8 : K) * ((v₂ : K) + (1 : K)) * ((v₂ : K) + (1 : K)) * s * s * s * c₂ * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 1, [((((27 : K) * (v₃ : K) * c₁ * c₁)) / ((8 : K) * s * ((v₂ : K) + (1 : K)) * c₂ * c₂ * c₂))]⟩,
       ⟨1, 1, [((((27 : K) * (v₃ : K) * c₁ * c₁)) / ((8 : K) * s * ((v₂ : K) + (1 : K)) * c₂ * c₂ * c₂))]⟩,
       ⟨1, 0, [(-(1 : K))]⟩,
       ⟨1, 0, [(-(1 : K))]⟩,
       ⟨1, 1, [(-(v₂ : K) * (v₃ : K) * c₁ * c₂ * c₂ * s * s - (v₃ : K) * c₁ * c₂ * c₂ * s * s)]⟩,
       ⟨1, 0, [(-(1 : K))]⟩,
       ⟨1, 0, [(-(1 : K))]⟩,
       ⟨1, -1, [(((-(1 : K))) / (c₁ * (v₃ : K) * ((v₂ : K) + (1 : K)) * c₂ * c₂ * s * s))]⟩,
       ⟨⟨1, 1, [(((-(1 : K))) / (s * ((v₂ : K) + (1 : K)) * c₁ * c₁))]⟩, ⟨1, 1, [(((1 : K)) / (c₁ * s * ((v₂ : K) + (1 : K))))]⟩, ⟨1, 0, [(((-(6 : K))) / (c₂ * ((v₂ : K) + (1 : K)) * c₁ * c₁ * s * s))]⟩, ⟨1, 0, [(((6 : K)) / (c₁ * c₂ * ((v₂ : K) + (1 : K)) * s * s))]⟩⟩,
       ⟨⟨1, 0, [(-(1 : K))]⟩, ⟨1, -1, [(((-(2 : K))) / ((3 : K) * s * (v₃ : K)))]⟩, ⟨1, 0, [(((-(3 : K))) / ((2 : K) * c₁ * s * ((v₂ : K) + (1 : K)) * c₂ * c₂))]⟩, ⟨1, -1, [(((-(1 : K))) / (c₁ * (v₃ : K) * ((v₂ : K) + (1 : K)) * c₂ * c₂ * s * s))]⟩⟩,
       ⟨⟨1, 0, [(-(1 : K))]⟩, ⟨1, 1, [((((3 : K) * (v₂ : K) * c₁ * c₁ * c₁ * s * s + (3 : K) * c₁ * c₁ * c₁ * s * s)) / ((16 : K)))]⟩, ⟨1, 0, [((2 : K) * (v₃ : K))]⟩, ⟨1, 1, [(((-(3 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * s * s - (3 : K) * (v₃ : K) * c₁ * c₁ * c₁ * s * s)) / ((8 : K)))]⟩⟩⟩ := by
  dsimp (config := { zeta := true, beta := true, iota := true, proj := true }) only [B1StepStgCond]
  subst hv1
  try generalize h__d3 : (((12 : K) * s) + (1 : K)) = d__3 at *
  try generalize h__d4 : (((9 : K) * s) - (2 : K)) = d__4 at *
  try generalize h__d1 : ((v₂ : K) + (1 : K)) = d__1 at *
  refine ⟨⟨by b1_om, by b1_om, by b1_om, by b1_om, by b1_om, by b1_om,
      by b1_om, by b1_om, by b1_om, by b1_om, by b1_om, by b1_om, by b1_om, by b1_om,
      by b1_om, by b1_om, by b1_om, by b1_om⟩,
     ⟨by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero ((by norm_num : (6 : K) ≠ 0)) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hc2) hv_nz1) hc1) hc1) hs) hs))⟩, by b1_jp,
      (by b1_om), by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero ((by norm_num : (-2 : K) ≠ 0)) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hc1) hv_nz1) hc2) hc2) hs) hs))⟩, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero ((by norm_num : (-3 : K) ≠ 0)) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (2 : K) ≠ 0)) hc2) hv_nz1) hs) hs))⟩, by b1_jp,
      (by b1_om), by b1_jp⟩,
     ⟨⟨by b1_om, by b1_nz_goal (div_ne_zero ((by norm_num : (-9 : K) ≠ 0)) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (4 : K) ≠ 0)) hc1) hv_nz1) hv_nz1) hc2) hc2) hc2) hs) hs) hs)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero ((by norm_num : (-9 : K) ≠ 0)) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (4 : K) ≠ 0)) hc1) hv_nz1) hv_nz1) hc2) hc2) hc2) hs) hs) hs)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero ((by norm_num : (-9 : K) ≠ 0)) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (4 : K) ≠ 0)) hc1) hv_nz1) hv_nz1) hc2) hc2) hc2) hs) hs) hs)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero ((by norm_num : (-6 : K) ≠ 0)) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hc2) hv_nz1) hv_nz1) hc1) hc1) hc1) hs) hs) hs)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero ((by norm_num : (-6 : K) ≠ 0)) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hc2) hv_nz1) hv_nz1) hc1) hc1) hc1) hs) hs) hs)), by b1_om, by b1_om, by b1_eq⟩,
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
      ⟨by b1_om, by b1_om, by b1_om, by b1_zto, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (27 : K) ≠ 0)) hv_nz2) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (8 : K) ≠ 0)) hs) hv_nz1) hc2) hc2) hc2))⟩, by b1_jp,
      (by b1_om), by b1_jp⟩,
     ⟨⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero ((by norm_num : (-27 : K) ≠ 0)) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (8 : K) ≠ 0)) hv_nz1) hv_nz1) hs) hs) hs) hc2) hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero ((by norm_num : (-27 : K) ≠ 0)) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (8 : K) ≠ 0)) hv_nz1) hv_nz1) hs) hs) hs) hc2) hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero ((by norm_num : (-27 : K) ≠ 0)) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (8 : K) ≠ 0)) hv_nz1) hv_nz1) hs) hs) hs) hc2) hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (by norm_num : (-1 : K) ≠ 0), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (by norm_num : (-1 : K) ≠ 0), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-1 : K) ≠ 0)) hc1) hv_nz2) hv_nz1) hc2) hc2) hs) hs, by b1_om, by b1_om, by b1_eq⟩,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp⟩⟩

set_option linter.unusedVariables false in
set_option maxHeartbeats 6000000 in
private theorem cHD1_gt2_L2_cond {K : Type u} [Field K] [CharZero K]
    (v₁ v₂ v₃ : ℤ) {c₁ c₂ s : K}
    (hc1 : c₁ ≠ 0) (hc2 : c₂ ≠ 0) (hs : s ≠ 0)
    (hv1 : v₁ = -1)
    (hv2 : 0 ≤ v₂)
    (hlo : 2 * v₂ + 2 < v₃)
    (hv_nz1 : ((v₂ : K) + (1 : K)) ≠ 0)
    (hv_nz2 : (v₃ : K) ≠ 0)
    (hs_nz1 : (((12 : K) * s) + (1 : K)) ≠ 0)
    (hs_nz2 : (((9 : K) * s) - (2 : K)) ≠ 0) :
    B1StepStgCond ⟨.XE (.TL), .XR, .XE (.TL), .XL, .XL, .XE (.TR), .XL, .XR, .XR, .XR, .XR, .XL, .XR, .XL, .XR, .XL⟩ (-1) (v₂) (v₃) (c₁) c₂
      ⟨(-v₃), (v₂ - v₃ + 1), (-v₁ - 2 * v₂ - 2), (-v₂ - 1)⟩ ⟨(-v₃), (-v₁ - v₃ - 1), (-2 * v₁ - 2 * v₂ + v₃ - 3), (-2 * v₁ - 2 * v₂ + v₃ - 4)⟩ ⟨(-v₁ - 1), (-v₁ - 1), (-v₂), (-v₂ - 1)⟩
      ⟨⟨1, 2, [((v₂ : K) * c₁ * c₁ * s * s + c₁ * c₁ * s * s)]⟩, ⟨1, 1, [((v₂ : K) * c₁ * c₁ * c₂ * s + c₁ * c₁ * c₂ * s)]⟩, ⟨1, 1, [(((-c₁ * s)) / (c₂ * c₂))]⟩, ⟨1, 0, [(((-c₁)) / (c₂))]⟩⟩
      ⟨⟨1, 0, [(-(1 : K))]⟩, ⟨1, -1, [(((-(2 : K))) / ((3 : K) * s * (v₃ : K)))]⟩, ⟨1, 0, [(((-(3 : K))) / ((2 : K) * c₁ * s * ((v₂ : K) + (1 : K)) * c₂ * c₂))]⟩, ⟨1, -1, [(((-(1 : K))) / (c₁ * (v₃ : K) * ((v₂ : K) + (1 : K)) * c₂ * c₂ * s * s))]⟩⟩
      ⟨⟨5, 1, [(3 : K)]⟩, ⟨4, 1, [(-c₁)]⟩, ⟨5, 0, [(((2 : K)) / (c₂))]⟩, ⟨4, 0, [(((-(2 : K) * c₁)) / ((3 : K) * c₂))]⟩⟩
      ⟨(-v₁ - 1), (-2 * v₁ - 2), (-3 * v₁ - 2 * v₂ + 2 * v₃ - 4), (-3 * v₁ - 2 * v₂ + 2 * v₃ - 5)⟩ ⟨(v₁ - 2 * v₃ + 1), (-2 * v₁ - v₃ - 2), (-2 * v₁ - 3 * v₂ - 4), (-3 * v₁ - 3 * v₂ + v₃ - 6)⟩ ⟨(2 * v₁ + v₂ - 2 * v₃ + 3), (-v₃), (3 * v₁ + v₂ - v₃ + 5), (v₁ + 1)⟩
      ⟨⟨1, 2, [(((-(v₂ : K) * c₁ * c₁ * c₁ * s * s - c₁ * c₁ * c₁ * s * s)) / (c₂))]⟩,
       ⟨1, -1, [(((1 : K)) / (c₁ * (v₃ : K) * ((v₂ : K) + (1 : K)) * c₂ * c₂ * s * s))]⟩,
       ⟨1, 1, [(((-(2 : K) * c₁)) / (c₂))]⟩,
       ⟨1, 2, [(-(v₂ : K) * c₁ * c₁ * s * s - c₁ * c₁ * s * s)]⟩,
       ⟨1, 2, [(((-(3 : K) * c₁ * s)) / (c₂ * c₂))]⟩,
       ⟨1, 2, [(((c₁ * c₁ * s)) / (c₂ * c₂ * c₂))]⟩,
       ⟨1, 0, [(((-(2 : K) * c₁)) / (c₂ * c₂))]⟩,
       ⟨1, -1, [(((2 : K)) / ((3 : K) * (v₃ : K) * ((v₂ : K) + (1 : K)) * s * s * c₂ * c₂ * c₂))]⟩,
       ⟨1, 3, [((((3 : K) * (v₂ : K) * c₁ * c₁ * c₁ * s * s + (3 : K) * c₁ * c₁ * c₁ * s * s)) / (c₂))]⟩,
       ⟨1, 0, [(((-(2 : K) * c₁)) / ((v₃ : K) * ((v₂ : K) + (1 : K)) * s * s * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 0, [(((-(2 : K) * c₁ * c₁)) / ((3 : K) * s * (v₃ : K) * c₂ * c₂))]⟩,
       ⟨1, 2, [(((-c₁ * c₁)) / ((v₃ : K) * c₂ * c₂))]⟩,
       ⟨1, 0, [(((-(2 : K) * c₁)) / (c₂ * s * (v₃ : K)))]⟩,
       ⟨1, 2, [((((2 : K) * c₁ * c₁ * c₁)) / ((v₃ : K) * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 1, [(-(v₂ : K) * c₁ * c₁ * c₂ * s - c₁ * c₁ * c₂ * s)]⟩,
       ⟨1, 1, [(((-(3 : K) * c₁)) / (c₂))]⟩,
       ⟨1, -2, [(((c₂ * c₂ * c₂)) / (s * c₁ * c₁))]⟩,
       ⟨1, -1, [(((-(1 : K))) / ((3 : K) * c₁ * c₂ * (v₃ : K) * ((v₂ : K) + (1 : K)) * s * s))]⟩,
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
       ⟨1, 2, [(-(v₂ : K) * c₁ * c₁ * s * s - c₁ * c₁ * s * s)]⟩,
       ⟨1, 3, [(((-(3 : K) * (v₂ : K) * c₁ * c₁ * c₁ * s * s - (3 : K) * c₁ * c₁ * c₁ * s * s)) / (c₂))]⟩,
       ⟨1, 2, [(((c₁ * c₁ * c₁ * s)) / (c₂ * c₂ * c₂))]⟩,
       ⟨1, 2, [(((c₁ * c₁ * s)) / (c₂ * c₂))]⟩,
       ⟨1, -1, [(((2 : K)) / ((3 : K) * (v₃ : K) * ((v₂ : K) + (1 : K)) * s * s * c₂ * c₂ * c₂))]⟩,
       ⟨1, -1, [(((-(4 : K) * c₁)) / ((3 : K) * (v₃ : K) * ((v₂ : K) + (1 : K)) * s * s * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 0, [(((-(2 : K) * c₁ * c₁)) / (c₂ * c₂))]⟩,
       ⟨1, 2, [(((-(2 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s)) / (c₂ * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 2, [(((-(2 : K) * c₁ * c₁ * c₁ * c₁)) / (s * (v₃ : K) * ((v₂ : K) + (1 : K)) * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 4, [(((-(6 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s)) / (c₂ * c₂ * c₂ * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 3, [((((6 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s)) / (c₂ * c₂ * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 2, [((((6 : K) * c₁ * c₁ * c₁ * c₁ * s)) / (c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 2, [((((6 : K) * c₁ * c₁ * c₁ * c₁ * s)) / (c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 2, [(-(3 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * s * s * s - (3 : K) * (v₃ : K) * c₁ * c₁ * c₁ * s * s * s)]⟩,
       ⟨1, 1, [((3 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₂ * s * s + (3 : K) * (v₃ : K) * c₁ * c₁ * c₂ * s * s)]⟩,
       ⟨1, 0, [((3 : K) * (v₂ : K) * (v₃ : K) * c₂ * c₂ * c₂ * s * s + (3 : K) * (v₃ : K) * c₂ * c₂ * c₂ * s * s)]⟩,
       ⟨1, -2, [(((-(1 : K))) / ((3 : K) * (v₃ : K) * ((v₂ : K) + (1 : K)) * c₁ * c₁ * c₁ * s * s * s))]⟩,
       ⟨1, -1, [(((1 : K)) / ((3 : K) * c₂ * (v₃ : K) * ((v₂ : K) + (1 : K)) * c₁ * c₁ * s * s))]⟩,
       ⟨1, 0, [(((1 : K)) / ((3 : K) * (v₃ : K) * ((v₂ : K) + (1 : K)) * s * s * c₂ * c₂ * c₂))]⟩,
       ⟨⟨1, 0, [(((1 : K)) / ((3 : K) * c₁ * s * (v₃ : K)))]⟩, ⟨1, 0, [(((-(1 : K))) / ((3 : K) * s * (v₃ : K)))]⟩, ⟨1, 0, [(((1 : K)) / ((v₃ : K) * ((v₂ : K) + (1 : K)) * c₁ * c₁ * c₂ * c₂ * s * s))]⟩, ⟨1, 0, [(((-(1 : K))) / (c₁ * (v₃ : K) * ((v₂ : K) + (1 : K)) * c₂ * c₂ * s * s))]⟩⟩,
       ⟨⟨1, 2, [(-(3 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * s * s * s - (3 : K) * (v₃ : K) * c₁ * c₁ * c₁ * s * s * s)]⟩, ⟨1, 0, [(-c₁)]⟩, ⟨1, 2, [(((c₁ * c₁ * s)) / (c₂ * c₂ * c₂))]⟩, ⟨1, 0, [(((1 : K)) / ((3 : K) * (v₃ : K) * ((v₂ : K) + (1 : K)) * s * s * c₂ * c₂ * c₂))]⟩⟩,
       ⟨⟨1, 1, [((3 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₂ * s * s + (3 : K) * (v₃ : K) * c₁ * c₁ * c₂ * s * s)]⟩, ⟨1, 0, [(-c₁)]⟩, ⟨1, 0, [(-(6 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₂ * s * s - (6 : K) * (v₃ : K) * c₁ * c₂ * s * s)]⟩, ⟨1, -1, [(2 : K)]⟩⟩⟩ := by
  dsimp (config := { zeta := true, beta := true, iota := true, proj := true }) only [B1StepStgCond]
  subst hv1
  try generalize h__d3 : (((12 : K) * s) + (1 : K)) = d__3 at *
  try generalize h__d4 : (((9 : K) * s) - (2 : K)) = d__4 at *
  try generalize h__d1 : ((v₂ : K) + (1 : K)) = d__1 at *
  refine ⟨⟨by b1_om, by b1_om, by b1_om, by b1_om, by b1_om, by b1_om,
      by b1_om, by b1_om, by b1_om, by b1_om, by b1_om, by b1_om, by b1_om, by b1_om,
      by b1_om, by b1_om, by b1_om, by b1_om⟩,
     ⟨by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-3 : K) ≠ 0)) hc1) hs) (mul_ne_zero (hc2) hc2))⟩, by b1_jp,
      (by b1_om), by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero ((by norm_num : (-2 : K) ≠ 0)) hc1) (mul_ne_zero (hc2) hc2))⟩, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero ((by norm_num : (-2 : K) ≠ 0)) hc1) (mul_ne_zero (mul_ne_zero (hc2) hs) hv_nz2))⟩, by b1_jp,
      (by b1_om), by b1_jp⟩,
     ⟨⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (2 : K) ≠ 0)) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hv_nz2) hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (2 : K) ≠ 0)) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hv_nz2) hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (2 : K) ≠ 0)) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hv_nz2) hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (3 : K) ≠ 0)) hv_nz1) hs) hs) hc1) hc1) hc1) (hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (3 : K) ≠ 0)) hv_nz1) hs) hs) hc1) hc1) hc1) (hc2)), by b1_om, by b1_om, by b1_eq⟩,
      by b1_jp,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero ((by norm_num : (2 : K) ≠ 0)) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (3 : K) ≠ 0)) hv_nz2) hv_nz1) hs) hs) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩⟩,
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
     ⟨⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (2 : K) ≠ 0)) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hs) hv_nz2) hv_nz1) hc2) hc2) hc2) hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (2 : K) ≠ 0)) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hs) hv_nz2) hv_nz1) hc2) hc2) hc2) hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (2 : K) ≠ 0)) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hs) hv_nz2) hv_nz1) hc2) hc2) hc2) hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-3 : K) ≠ 0)) hv_nz2) hv_nz1) hc1) hc1) hc1) hs) hs) hs, by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (3 : K) ≠ 0)) hc2) hv_nz2) hv_nz1) hc1) hc1) hs) hs, by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (3 : K) ≠ 0)) hv_nz2) hv_nz1) hs) hs) hc2) hc2) hc2, by b1_om, by b1_om, by b1_eq⟩,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp⟩⟩

set_option linter.unusedVariables false in
set_option maxHeartbeats 2400000 in
private theorem cHD1_gt2_L3_cond {K : Type u} [Field K] [CharZero K]
    (v₁ v₂ v₃ : ℤ) {c₁ c₂ s : K}
    (hc1 : c₁ ≠ 0) (hc2 : c₂ ≠ 0) (hs : s ≠ 0)
    (hv1 : v₁ = -1)
    (hv2 : 0 ≤ v₂)
    (hlo : 2 * v₂ + 2 < v₃)
    (hv_nz1 : ((v₂ : K) + (1 : K)) ≠ 0)
    (hv_nz2 : (v₃ : K) ≠ 0)
    (hs_nz1 : (((12 : K) * s) + (1 : K)) ≠ 0)
    (hs_nz2 : (((9 : K) * s) - (2 : K)) ≠ 0) :
    B1StepStgCond ⟨.XE (.TL), .XR, .XE (.TL), .XL, .XL, .XE (.TR), .XL, .XL, .XR, .XE (.TE 0), .XL, .XL, .XL, .XE (.TE 0), .XL, .XE (.TE 0)⟩ (-1) (v₂) (v₃) (c₁) c₂
      ⟨(-v₃), (-v₃), (-v₂), (-v₂ - 1)⟩ ⟨(-v₃), (v₁ - 2 * v₃ + 1), (v₁ + 2), (2 * v₁ - v₃ + 2)⟩ ⟨(2 * v₁ + v₂ - 2 * v₃ + 3), (-v₃), (3 * v₁ + v₂ - v₃ + 5), (v₁ + 1)⟩
      ⟨⟨1, 2, [((((v₂ : K) * c₁ * c₁ * s * s + c₁ * c₁ * s * s)) / ((2 : K)))]⟩, ⟨1, 2, [(((-(v₂ : K) * c₁ * c₁ * c₁ * s * s - c₁ * c₁ * c₁ * s * s)) / ((3 : K)))]⟩, ⟨1, 0, [(((1 : K)) / ((2 : K) * c₂))]⟩, ⟨1, 0, [(((-c₁)) / ((3 : K) * c₂))]⟩⟩
      ⟨⟨1, 0, [(-(1 : K))]⟩, ⟨1, 1, [((((3 : K) * (v₂ : K) * c₁ * c₁ * c₁ * s * s + (3 : K) * c₁ * c₁ * c₁ * s * s)) / ((16 : K)))]⟩, ⟨1, 0, [((2 : K) * (v₃ : K))]⟩, ⟨1, 1, [(((-(3 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * s * s - (3 : K) * (v₃ : K) * c₁ * c₁ * c₁ * s * s)) / ((8 : K)))]⟩⟩
      ⟨⟨1, 1, [((3 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₂ * s * s + (3 : K) * (v₃ : K) * c₁ * c₁ * c₂ * s * s)]⟩, ⟨1, 0, [(-c₁)]⟩, ⟨1, 0, [(-(6 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₂ * s * s - (6 : K) * (v₃ : K) * c₁ * c₂ * s * s)]⟩, ⟨1, -1, [(2 : K)]⟩⟩
      ⟨(-2 * v₁ - v₂ - 3), (-3 * v₁ - 2 * v₂ - 5), (-v₂), (-v₁ - 2 * v₂ - 3)⟩ ⟨(2 * v₁ + v₂ - 2 * v₃ + 3), (-v₁ - v₃ - 1), (2 * v₁ - v₃ + 3), (-v₂ - 1)⟩ ⟨(3 * v₁ + 2 * v₂ - 2 * v₃ + 5), (3 * v₁ + 2 * v₂ - 2 * v₃ + 5), (3 * v₁ + v₂ - v₃ + 5), (3 * v₁ + v₂ - v₃ + 4)⟩
      ⟨⟨1, 2, [(((-(v₂ : K) * c₁ * c₁ * c₁ * s * s - c₁ * c₁ * c₁ * s * s)) / ((6 : K) * c₂))]⟩,
       ⟨1, 1, [((((3 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * s * s + (3 : K) * (v₃ : K) * c₁ * c₁ * c₁ * s * s)) / ((8 : K)))]⟩,
       ⟨1, 0, [((6 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₂ * s * s + (6 : K) * (v₃ : K) * c₁ * c₁ * c₂ * s * s)]⟩,
       ⟨1, 2, [(((-(v₂ : K) * c₁ * c₁ * s * s - c₁ * c₁ * s * s)) / ((2 : K)))]⟩,
       ⟨1, 1, [((((3 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * s * s + (3 : K) * (v₃ : K) * c₁ * c₁ * s * s)) / ((2 : K)))]⟩,
       ⟨1, 1, [((2 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * s * s + (2 : K) * (v₃ : K) * c₁ * c₁ * s * s)]⟩,
       ⟨1, 0, [((2 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * s * s + (2 : K) * (v₃ : K) * c₁ * c₁ * s * s)]⟩,
       ⟨1, 0, [(((-(3 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * s * s - (3 : K) * (v₃ : K) * c₁ * c₁ * c₁ * s * s)) / ((4 : K)))]⟩,
       ⟨1, 3, [((((v₂ : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s + (2 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s + (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s)) / ((2 : K)))]⟩,
       ⟨1, 1, [((((3 : K) * (v₂ : K) * (v₂ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s + (6 : K) * (v₂ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s + (3 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s)) / ((4 : K)))]⟩,
       ⟨1, 2, [(((-(v₂ : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s - (2 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s - (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s)) / ((4 : K)))]⟩,
       ⟨1, 3, [(((-(3 : K) * (v₂ : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s - (6 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s - (3 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s)) / ((16 : K)))]⟩,
       ⟨1, 2, [((((3 : K) * (v₂ : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s + (6 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s + (3 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s)) / ((16 : K)))]⟩,
       ⟨1, 3, [(((-(3 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s * s * s - (9 : K) * (v₂ : K) * (v₂ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s * s * s - (9 : K) * (v₂ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s * s * s - (3 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s * s * s)) / ((8 : K)))]⟩,
       ⟨1, 2, [((((v₂ : K) * c₁ * c₁ * c₁ * s * s + c₁ * c₁ * c₁ * s * s)) / ((3 : K)))]⟩,
       ⟨1, 1, [(-(v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * s * s - (v₃ : K) * c₁ * c₁ * c₁ * s * s)]⟩,
       ⟨1, -1, [(((1 : K)) / ((2 : K) * (v₃ : K) * ((v₂ : K) + (1 : K)) * c₁ * c₁ * s * s))]⟩,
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
       ⟨1, 1, [((((3 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * s * s + (3 : K) * (v₃ : K) * c₁ * c₁ * c₁ * s * s)) / ((2 : K)))]⟩,
       ⟨1, 1, [((((3 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₂ * s * s + (3 : K) * (v₃ : K) * c₁ * c₁ * c₂ * s * s)) / ((2 : K)))]⟩,
       ⟨1, 2, [((((3 : K) * (v₂ : K) * (v₂ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ * s * s * s * s + (6 : K) * (v₂ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ * s * s * s * s + (3 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ * s * s * s * s)) / ((2 : K)))]⟩,
       ⟨1, 1, [((2 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * s * s + (2 : K) * (v₃ : K) * c₁ * c₁ * c₁ * s * s)]⟩,
       ⟨1, 1, [((2 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₂ * s * s + (2 : K) * (v₃ : K) * c₁ * c₁ * c₂ * s * s)]⟩,
       ⟨1, 0, [(((-(3 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * s * s - (3 : K) * (v₃ : K) * c₁ * c₁ * c₁ * s * s)) / ((4 : K)))]⟩,
       ⟨1, 0, [(((-(3 : K) * (v₂ : K) * (v₂ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ * s * s * s * s - (6 : K) * (v₂ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ * s * s * s * s - (3 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ * s * s * s * s)) / ((2 : K)))]⟩,
       ⟨1, 0, [((((5 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * s * s + (5 : K) * (v₃ : K) * c₁ * c₁ * c₁ * s * s)) / ((4 : K)))]⟩,
       ⟨1, 1, [((3 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ * c₂ * s * s * s * s * s * s + (9 : K) * (v₂ : K) * (v₂ : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ * c₂ * s * s * s * s * s * s + (9 : K) * (v₂ : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ * c₂ * s * s * s * s * s * s + (3 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ * c₂ * s * s * s * s * s * s)]⟩,
       ⟨1, 2, [((((3 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s * s * s + (9 : K) * (v₂ : K) * (v₂ : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s * s * s + (9 : K) * (v₂ : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s * s * s + (3 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s * s * s)) / ((2 : K)))]⟩,
       ⟨1, 3, [((((9 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ * s * s * s * s * s * s * s * s + (36 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ * s * s * s * s * s * s * s * s + (54 : K) * (v₂ : K) * (v₂ : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ * s * s * s * s * s * s * s * s + (36 : K) * (v₂ : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ * s * s * s * s * s * s * s * s + (9 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ * s * s * s * s * s * s * s * s)) / ((4 : K)))]⟩,
       ⟨1, 2, [(((-(3 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ * c₂ * s * s * s * s * s * s * s * s - (12 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ * c₂ * s * s * s * s * s * s * s * s - (18 : K) * (v₂ : K) * (v₂ : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ * c₂ * s * s * s * s * s * s * s * s - (12 : K) * (v₂ : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ * c₂ * s * s * s * s * s * s * s * s - (3 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ * c₂ * s * s * s * s * s * s * s * s)) / ((4 : K)))]⟩,
       ⟨1, 2, [((((3 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ * s * s * s * s * s * s + (9 : K) * (v₂ : K) * (v₂ : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ * s * s * s * s * s * s + (9 : K) * (v₂ : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ * s * s * s * s * s * s + (3 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ * s * s * s * s * s * s)) / ((2 : K)))]⟩,
       ⟨1, 2, [((((3 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ * s * s * s * s * s * s + (9 : K) * (v₂ : K) * (v₂ : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ * s * s * s * s * s * s + (9 : K) * (v₂ : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ * s * s * s * s * s * s + (3 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₂ * s * s * s * s * s * s)) / ((8 : K)))]⟩,
       ⟨1, 1, [(((-(3 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₂ * s * s - (3 : K) * (v₃ : K) * c₁ * c₁ * c₂ * s * s)) / ((2 : K)))]⟩,
       ⟨1, 0, [((((v₂ : K) * (v₃ : K) * c₁ * c₂ * c₂ * s * s + (v₃ : K) * c₁ * c₂ * c₂ * s * s)) / ((2 : K)))]⟩,
       ⟨1, 0, [(((-c₂)) / ((4 : K) * c₁))]⟩,
       ⟨1, -1, [(((-(2 : K))) / ((3 : K) * c₂ * (v₃ : K) * ((v₂ : K) + (1 : K)) * c₁ * c₁ * s * s))]⟩,
       ⟨1, 0, [(((2 : K)) / (c₁ * (v₃ : K) * ((v₂ : K) + (1 : K)) * c₂ * c₂ * s * s))]⟩,
       ⟨1, 0, [(((-(4 : K) * c₁)) / (c₂))]⟩,
       ⟨⟨1, 1, [(((1 : K)) / ((3 : K) * c₂ * (v₃ : K)))]⟩, ⟨1, 2, [((((2 : K) * c₁ * c₁)) / ((3 : K) * (v₃ : K) * c₂ * c₂))]⟩, ⟨1, 0, [(((-(1 : K))) / (c₂))]⟩, ⟨1, 1, [(((-(2 : K) * c₁ * c₁)) / (c₂ * c₂))]⟩⟩,
       ⟨⟨1, 1, [(((-(3 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₂ * s * s - (3 : K) * (v₃ : K) * c₁ * c₁ * c₂ * s * s)) / ((2 : K)))]⟩, ⟨1, 0, [((3 : K) * c₁)]⟩, ⟨1, 1, [((2 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * s * s + (2 : K) * (v₃ : K) * c₁ * c₁ * s * s)]⟩, ⟨1, 0, [(((-(4 : K) * c₁)) / (c₂))]⟩⟩,
       ⟨⟨1, 0, [((((v₂ : K) * (v₃ : K) * c₁ * c₂ * c₂ * s * s + (v₃ : K) * c₁ * c₂ * c₂ * s * s)) / ((2 : K)))]⟩, ⟨1, 0, [(((-(3 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₂ * c₂ * s * s - (3 : K) * (v₃ : K) * c₁ * c₁ * c₂ * c₂ * s * s)) / ((16 : K)))]⟩, ⟨1, 0, [(((-(v₂ : K) * (v₃ : K) * c₁ * c₂ * s * s - (v₃ : K) * c₁ * c₂ * s * s)) / ((2 : K)))]⟩, ⟨1, 0, [((((3 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₂ * s * s + (3 : K) * (v₃ : K) * c₁ * c₁ * c₂ * s * s)) / ((16 : K)))]⟩⟩⟩ := by
  dsimp (config := { zeta := true, beta := true, iota := true, proj := true }) only [B1StepStgCond]
  subst hv1
  try generalize h__d3 : (((12 : K) * s) + (1 : K)) = d__3 at *
  try generalize h__d4 : (((9 : K) * s) - (2 : K)) = d__4 at *
  try generalize h__d1 : ((v₂ : K) + (1 : K)) = d__1 at *
  refine ⟨⟨by b1_om, by b1_om, by b1_om, by b1_om, by b1_om, by b1_om,
      by b1_om, by b1_om, by b1_om, by b1_om, by b1_om, by b1_om, by b1_om, by b1_om,
      by b1_om, by b1_om, by b1_om, by b1_om⟩,
     ⟨by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (3 : K) ≠ 0)) hv_nz2) hv_nz1) hc1) hc1) hs) hs) ((by norm_num : (2 : K) ≠ 0)))⟩, by b1_jp,
      (by b1_om), by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (2 : K) ≠ 0)) hv_nz2) hv_nz1) hc1) hc1) hs) hs⟩, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (3 : K) ≠ 0)) hv_nz2) hv_nz1) hv_nz1) hs) hs) hs) hs) hc1) hc1) hc1) hc1) hc1) hc1) ((by norm_num : (16 : K) ≠ 0)))⟩, by b1_jp,
      (by b1_om), by b1_jp⟩,
     ⟨⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-3 : K) ≠ 0)) hv_nz2) hv_nz2) hv_nz1) hv_nz1) hv_nz1) hs) hs) hs) hs) hs) hs) hc1) hc1) hc1) hc1) hc1) hc1) hc1) hc1) ((by norm_num : (8 : K) ≠ 0))), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-3 : K) ≠ 0)) hv_nz2) hv_nz2) hv_nz1) hv_nz1) hv_nz1) hs) hs) hs) hs) hs) hs) hc1) hc1) hc1) hc1) hc1) hc1) hc1) hc1) ((by norm_num : (8 : K) ≠ 0))), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-3 : K) ≠ 0)) hv_nz2) hv_nz2) hv_nz1) hv_nz1) hv_nz1) hs) hs) hs) hs) hs) hs) hc1) hc1) hc1) hc1) hc1) hc1) hc1) hc1) ((by norm_num : (8 : K) ≠ 0))), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hv_nz2) hv_nz1) hv_nz1) hs) hs) hs) hs) hc1) hc1) hc1) hc1) hc1) ((by norm_num : (2 : K) ≠ 0))), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hv_nz2) hv_nz1) hv_nz1) hs) hs) hs) hs) hc1) hc1) hc1) hc1) hc1) ((by norm_num : (2 : K) ≠ 0))), by b1_om, by b1_om, by b1_eq⟩,
      by b1_jp,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-3 : K) ≠ 0)) hv_nz2) hv_nz1) hs) hs) hc1) hc1) hc1) ((by norm_num : (4 : K) ≠ 0))), by b1_om, by b1_om, by b1_eq⟩⟩,
     ⟨by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev, by b1_ev⟩,
     ⟨by b1_jp, (by b1_om), by b1_jp, by b1_jp,
      by b1_jp, (by b1_om), by b1_jp,
      by b1_jp, by b1_jp, ⟨by b1_om, by b1_om, by b1_om, by b1_zto, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (5 : K) ≠ 0)) hv_nz2) hv_nz1) hs) hs) hc1) hc1) hc1) ((by norm_num : (4 : K) ≠ 0)))⟩, by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_zto, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-3 : K) ≠ 0)) hc2) hc2) hv_nz2) hv_nz2) hv_nz2) hv_nz2) hv_nz1) hv_nz1) hv_nz1) hv_nz1) hs) hs) hs) hs) hs) hs) hs) hs) hc1) hc1) hc1) hc1) hc1) hc1) hc1) hc1) hc1) hc1) ((by norm_num : (4 : K) ≠ 0)))⟩, by b1_jp,
      (by b1_om), by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_zto, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (3 : K) ≠ 0)) hc2) hv_nz2) hv_nz2) hv_nz2) hv_nz1) hv_nz1) hv_nz1) hs) hs) hs) hs) hs) hs) hc1) hc1) hc1) hc1) hc1) hc1) hc1) hc1) ((by norm_num : (8 : K) ≠ 0)))⟩, by b1_jp⟩,
     ⟨⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-3 : K) ≠ 0)) hv_nz2) hv_nz2) hv_nz2) hv_nz1) hv_nz1) hv_nz1) hs) hs) hs) hs) hs) hs) hc1) hc1) hc1) hc1) hc1) hc1) hc1) hc1) hc1) ((by norm_num : (2 : K) ≠ 0))), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-3 : K) ≠ 0)) hv_nz2) hv_nz2) hv_nz2) hv_nz1) hv_nz1) hv_nz1) hs) hs) hs) hs) hs) hs) hc1) hc1) hc1) hc1) hc1) hc1) hc1) hc1) hc1) ((by norm_num : (2 : K) ≠ 0))), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-3 : K) ≠ 0)) hv_nz2) hv_nz2) hv_nz2) hv_nz1) hv_nz1) hv_nz1) hs) hs) hs) hs) hs) hs) hc1) hc1) hc1) hc1) hc1) hc1) hc1) hc1) hc1) ((by norm_num : (2 : K) ≠ 0))), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-3 : K) ≠ 0)) hc2) hv_nz2) hv_nz1) hc1) hc1) hs) hs) ((by norm_num : (2 : K) ≠ 0))), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hc1) hv_nz2) hv_nz1) hc2) hc2) hs) hs) ((by norm_num : (2 : K) ≠ 0))), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero ((by norm_num : (-1 : K) ≠ 0)) hc2) (mul_ne_zero ((by norm_num : (4 : K) ≠ 0)) hc1)), by b1_om, by b1_om, by b1_eq⟩,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp⟩⟩

set_option linter.unusedVariables false in
set_option maxHeartbeats 2400000 in
private theorem cHD1_gt2_R0_cond {K : Type u} [Field K] [CharZero K]
    (v₁ v₂ v₃ : ℤ) {c₁ c₂ s : K}
    (hc1 : c₁ ≠ 0) (hc2 : c₂ ≠ 0) (hs : s ≠ 0)
    (hv1 : v₁ = -1)
    (hv2 : 0 ≤ v₂)
    (hlo : 2 * v₂ + 2 < v₃)
    (hv_nz1 : ((v₂ : K) + (1 : K)) ≠ 0)
    (hv_nz2 : (v₃ : K) ≠ 0)
    (hs_nz1 : (((12 : K) * s) + (1 : K)) ≠ 0)
    (hs_nz2 : (((9 : K) * s) - (2 : K)) ≠ 0) :
    B1StepStgCond ⟨.XE (.TL), .XR, .XE (.TL), .XL, .XL, .XE (.TR), .XL, .XL, .XR, .XE (.TE 0), .XE (.TE 0), .XL, .XR, .XL, .XL, .XL⟩ (-1) (v₂) (v₃) (c₁) c₂
      ⟨(-v₁ - 1), (-v₁ - 1), (-v₂), (-v₂ - 1)⟩ ⟨(-v₁ - 1), (-v₁ - 1), (-v₂), (-v₂ - 1)⟩ ⟨(-v₁ - 1), (-v₁ - 1), (-v₂), (-v₂ - 1)⟩
      ⟨⟨5, 1, [(2 : K)]⟩, ⟨4, 1, [(-c₁)]⟩, ⟨5, 0, [(((1 : K)) / (c₂))]⟩, ⟨4, 0, [(((-c₁)) / ((2 : K) * c₂))]⟩⟩
      ⟨⟨5, 1, [(3 : K)]⟩, ⟨4, 1, [(((-(3 : K) * c₁)) / ((2 : K)))]⟩, ⟨5, 0, [(((1 : K)) / (c₂))]⟩, ⟨4, 0, [(((-c₁)) / ((2 : K) * c₂))]⟩⟩
      ⟨⟨5, 1, [(3 : K)]⟩, ⟨4, 1, [(-c₁)]⟩, ⟨5, 0, [(((2 : K)) / (c₂))]⟩, ⟨4, 0, [(((-(2 : K) * c₁)) / ((3 : K) * c₂))]⟩⟩
      ⟨(-2 * v₁ + v₃ - 2), (-2 * v₁ + v₃ - 2), (-v₁ - v₂ + v₃ - 1), (-v₁ - v₂ + v₃ - 2)⟩ ⟨(-v₃), (v₂ - v₃ + 1), (-v₁ - 2 * v₂ - 2), (-v₂ - 1)⟩ ⟨(-v₃), (-v₃), (-v₂), (-v₂ - 1)⟩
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
       ⟨4, 0, [c₁, ((((2 : K) * c₁ * c₁)) / ((3 : K))), ((((4 : K) * c₁ * c₁ * c₁)) / ((9 : K))), ((((8 : K) * c₁ * c₁ * c₁ * c₁)) / ((27 : K)))]⟩,
       ⟨1, 0, [c₂]⟩,
       ⟨1, 0, [(1 : K)]⟩,
       ⟨4, 0, [c₁, (((-(2 : K) * c₁ * c₁)) / ((3 : K))), ((((4 : K) * c₁ * c₁ * c₁)) / ((9 : K))), (((-(8 : K) * c₁ * c₁ * c₁ * c₁)) / ((27 : K)))]⟩,
       ⟨4, 0, [c₂, ((((2 : K) * (v₂ : K) * c₁ * c₂)) / ((3 : K))), ((((2 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₂ - (2 : K) * (v₂ : K) * c₁ * c₁ * c₂)) / ((9 : K))), ((((4 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂ - (12 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂ + (8 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂)) / ((81 : K)))]⟩,
       ⟨1, 0, [(1 : K)]⟩,
       ⟨4, 0, [c₁, ((((2 : K) * c₁ * c₁)) / ((3 : K))), ((((4 : K) * c₁ * c₁ * c₁)) / ((9 : K))), ((((8 : K) * c₁ * c₁ * c₁ * c₁)) / ((27 : K)))]⟩,
       ⟨4, 0, [c₂, (((-(2 : K) * (v₂ : K) * c₁ * c₂)) / ((3 : K))), ((((2 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₂ - (2 : K) * (v₂ : K) * c₁ * c₁ * c₂)) / ((9 : K))), (((-(4 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂ + (12 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂ - (8 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂)) / ((81 : K)))]⟩,
       ⟨4, 0, [(1 : K), (((-(2 : K) * (v₃ : K) * c₁)) / ((3 : K))), ((((2 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ - (2 : K) * (v₃ : K) * c₁ * c₁)) / ((9 : K))), (((-(4 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ + (12 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ - (8 : K) * (v₃ : K) * c₁ * c₁ * c₁)) / ((81 : K)))]⟩,
       ⟨4, 1, [((((3 : K) * c₁)) / (c₂))]⟩,
       ⟨1, 1, [(3 : K)]⟩,
       ⟨1, 2, [((((9 : K) * c₁)) / ((2 : K) * c₂))]⟩,
       ⟨4, 1, [(((-(4 : K) * c₁ * c₁)) / ((3 : K) * c₂ * c₂)), ((((8 : K) * c₁ * c₁ * c₁)) / ((9 : K) * c₂ * c₂)), (((-(16 : K) * c₁ * c₁ * c₁ * c₁)) / ((27 : K) * c₂ * c₂)), ((((32 : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / ((81 : K) * c₂ * c₂))]⟩,
       ⟨4, 1, [(((-(4 : K) * c₁)) / ((3 : K) * c₂)), (((-(8 : K) * (v₂ : K) * c₁ * c₁)) / ((9 : K) * c₂)), (((-(8 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ + (8 : K) * (v₂ : K) * c₁ * c₁ * c₁)) / ((27 : K) * c₂)), (((-(16 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (48 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (32 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁)) / ((243 : K) * c₂))]⟩,
       ⟨4, 0, [(((c₁ * c₁)) / ((3 : K) * c₂ * c₂)), (((-(2 : K) * (v₃ : K) * c₁ * c₁ * c₁)) / ((9 : K) * c₂ * c₂)), ((((2 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ - (2 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁)) / ((27 : K) * c₂ * c₂)), (((-(4 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (12 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (8 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / ((243 : K) * c₂ * c₂))]⟩,
       ⟨4, 0, [(((-c₁ * c₁ * c₁)) / ((3 : K) * c₂ * c₂ * c₂)), ((((2 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (2 : K) * c₁ * c₁ * c₁ * c₁)) / ((9 : K) * c₂ * c₂ * c₂)), (((-(2 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (2 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / ((27 : K) * c₂ * c₂ * c₂)), ((((4 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (4 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / ((243 : K) * c₂ * c₂ * c₂))]⟩,
       ⟨4, 0, [(((-(2 : K) * c₁ * c₁)) / ((3 : K) * c₂ * c₂))]⟩,
       ⟨4, 1, [((((4 : K) * c₁ * c₁ * c₁ * c₁)) / ((9 : K) * c₂ * c₂ * c₂ * c₂)), (((-(8 : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / ((27 : K) * c₂ * c₂ * c₂ * c₂)), ((((16 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (32 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / ((81 : K) * c₂ * c₂ * c₂ * c₂)), (((-(32 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (64 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / ((243 : K) * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨4, 2, [((((2 : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / ((3 : K) * c₂ * c₂ * c₂ * c₂ * c₂)), (((-(4 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (4 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / ((9 : K) * c₂ * c₂ * c₂ * c₂ * c₂)), ((((4 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (4 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (8 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / ((27 : K) * c₂ * c₂ * c₂ * c₂ * c₂)), (((-(8 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (40 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (48 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / ((243 : K) * c₂ * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨4, 2, [(((-(4 : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / ((3 : K) * c₂ * c₂ * c₂ * c₂ * c₂)), ((((8 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / ((9 : K) * c₂ * c₂ * c₂ * c₂ * c₂)), (((-(16 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (32 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / ((27 : K) * c₂ * c₂ * c₂ * c₂ * c₂)), ((((32 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (64 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / ((81 : K) * c₂ * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨4, 2, [(((-(2 : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / ((3 : K) * c₂ * c₂ * c₂ * c₂ * c₂)), ((((4 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / ((9 : K) * c₂ * c₂ * c₂ * c₂ * c₂)), (((-(8 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (16 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / ((27 : K) * c₂ * c₂ * c₂ * c₂ * c₂)), ((((16 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (32 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / ((81 : K) * c₂ * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨4, 2, [((((2 : K) * c₁ * c₁ * c₁ * c₁)) / ((3 : K) * c₂ * c₂ * c₂ * c₂)), ((((4 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (4 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / ((9 : K) * c₂ * c₂ * c₂ * c₂)), ((((4 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (8 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (4 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (4 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (4 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / ((27 : K) * c₂ * c₂ * c₂ * c₂)), ((((8 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (24 : K) * (v₂ : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (24 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (24 : K) * (v₂ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (16 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (8 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (24 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (16 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / ((243 : K) * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨4, 2, [((((2 : K) * c₁ * c₁ * c₁ * c₁)) / ((3 : K) * c₂ * c₂ * c₂ * c₂)), ((((4 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (4 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / ((9 : K) * c₂ * c₂ * c₂ * c₂)), ((((4 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (8 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (4 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (4 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (4 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / ((27 : K) * c₂ * c₂ * c₂ * c₂)), ((((8 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (24 : K) * (v₂ : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (24 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (24 : K) * (v₂ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (16 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (8 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (24 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (16 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / ((243 : K) * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨4, 0, [(2 : K), ((((4 : K) * (v₃ : K) * c₁)) / ((3 : K))), ((((8 : K) * (v₂ : K) * c₁ * c₁ + (4 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ + (4 : K) * (v₃ : K) * c₁ * c₁ + (8 : K) * c₁ * c₁)) / ((9 : K))), ((((48 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ + (8 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ + (24 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ + (64 : K) * (v₃ : K) * c₁ * c₁ * c₁)) / ((81 : K)))]⟩,
       ⟨4, 0, [(1 : K), ((((2 : K) * (v₃ : K) * c₁)) / ((3 : K))), ((((4 : K) * (v₂ : K) * c₁ * c₁ + (2 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ + (2 : K) * (v₃ : K) * c₁ * c₁ + (4 : K) * c₁ * c₁)) / ((9 : K))), ((((24 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ + (4 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ + (12 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ + (32 : K) * (v₃ : K) * c₁ * c₁ * c₁)) / ((81 : K)))]⟩,
       ⟨4, 0, [(((-c₂)) / (c₁)), (((-(2 : K) * (v₂ : K) * c₂ - (2 : K) * c₂)) / ((3 : K))), (((-(2 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₂ - (2 : K) * (v₂ : K) * c₁ * c₂)) / ((9 : K))), (((-(4 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₂ + (4 : K) * (v₂ : K) * c₁ * c₁ * c₂)) / ((81 : K)))]⟩,
       ⟨2, 0, [(((1 : K)) / ((2 : K))), (((-(v₃ : K) * c₁)) / ((3 : K)))]⟩,
       ⟨2, 0, [(1 : K), (((-(2 : K) * (v₃ : K) * c₁)) / ((3 : K)))]⟩,
       ⟨4, 0, [(((-c₁)) / (c₂)), ((((2 : K) * (v₂ : K) * c₁ * c₁ + (2 : K) * c₁ * c₁)) / ((3 : K) * c₂)), (((-(2 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ - (6 : K) * (v₂ : K) * c₁ * c₁ * c₁ - (4 : K) * c₁ * c₁ * c₁)) / ((9 : K) * c₂)), ((((4 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (24 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (44 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (24 : K) * c₁ * c₁ * c₁ * c₁)) / ((81 : K) * c₂))]⟩,
       ⟨⟨2, 2, [(3 : K), (-(2 : K) * (v₃ : K) * c₁)]⟩, ⟨2, 2, [(-(3 : K) * c₁), ((2 : K) * (v₃ : K) * c₁ * c₁)]⟩, ⟨2, 1, [(((3 : K)) / ((2 : K) * c₂)), (((-(v₃ : K) * c₁ - c₁)) / (c₂))]⟩, ⟨2, 1, [(((-(3 : K) * c₁)) / ((2 : K) * c₂)), ((((v₃ : K) * c₁ * c₁)) / (c₂))]⟩⟩,
       ⟨⟨4, 0, [(2 : K), ((((4 : K) * (v₃ : K) * c₁)) / ((3 : K))), ((((8 : K) * (v₂ : K) * c₁ * c₁ + (4 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ + (4 : K) * (v₃ : K) * c₁ * c₁ + (8 : K) * c₁ * c₁)) / ((9 : K))), ((((48 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ + (8 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ + (24 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ + (64 : K) * (v₃ : K) * c₁ * c₁ * c₁)) / ((81 : K)))]⟩, ⟨4, -1, [((((3 : K) * c₂)) / ((2 : K))), (-(v₂ : K) * c₁ * c₂ + (v₃ : K) * c₁ * c₂), ((((v₂ : K) * (v₂ : K) * c₁ * c₁ * c₂ - (2 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₂ + (3 : K) * (v₂ : K) * c₁ * c₁ * c₂ + (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₂ + (v₃ : K) * c₁ * c₁ * c₂ + (2 : K) * c₁ * c₁ * c₂)) / ((3 : K))), (((-(2 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂ + (6 : K) * (v₂ : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₂ - (18 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂ - (6 : K) * (v₂ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₂ + (12 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₂ - (16 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂ + (2 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₂ + (6 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₂ + (16 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₂)) / ((27 : K)))]⟩, ⟨4, 1, [(((-(4 : K) * c₁)) / ((3 : K) * c₂ * c₂))]⟩, ⟨4, 0, [(((-c₁)) / (c₂)), ((((2 : K) * (v₂ : K) * c₁ * c₁ + (2 : K) * c₁ * c₁)) / ((3 : K) * c₂)), (((-(2 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ - (6 : K) * (v₂ : K) * c₁ * c₁ * c₁ - (4 : K) * c₁ * c₁ * c₁)) / ((9 : K) * c₂)), ((((4 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (24 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (44 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (24 : K) * c₁ * c₁ * c₁ * c₁)) / ((81 : K) * c₂))]⟩⟩,
       ⟨⟨4, 0, [(1 : K), ((((2 : K) * (v₃ : K) * c₁)) / ((3 : K))), ((((4 : K) * (v₂ : K) * c₁ * c₁ + (2 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ + (2 : K) * (v₃ : K) * c₁ * c₁ + (4 : K) * c₁ * c₁)) / ((9 : K))), ((((24 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ + (4 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ + (12 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ + (32 : K) * (v₃ : K) * c₁ * c₁ * c₁)) / ((81 : K)))]⟩, ⟨4, 0, [(((-c₁)) / ((3 : K))), (((-(2 : K) * (v₃ : K) * c₁ * c₁)) / ((9 : K))), (((-(4 : K) * (v₂ : K) * c₁ * c₁ * c₁ - (2 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ - (2 : K) * (v₃ : K) * c₁ * c₁ * c₁ - (4 : K) * c₁ * c₁ * c₁)) / ((27 : K))), (((-(24 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ - (4 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ - (12 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ - (32 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁)) / ((243 : K)))]⟩, ⟨4, 0, [(((1 : K)) / (c₂)), ((((2 : K) * (v₂ : K) * c₁)) / ((3 : K) * c₂)), ((((2 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ - (2 : K) * (v₂ : K) * c₁ * c₁ - (4 : K) * c₁ * c₁)) / ((9 : K) * c₂)), ((((4 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ - (12 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ - (16 : K) * (v₂ : K) * c₁ * c₁ * c₁)) / ((81 : K) * c₂))]⟩, ⟨4, 0, [(((-c₁)) / ((3 : K) * c₂)), (((-(2 : K) * (v₂ : K) * c₁ * c₁ - (2 : K) * c₁ * c₁)) / ((9 : K) * c₂)), (((-(2 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ - (2 : K) * (v₂ : K) * c₁ * c₁ * c₁)) / ((27 : K) * c₂)), (((-(4 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (4 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁)) / ((243 : K) * c₂))]⟩⟩⟩ := by
  dsimp (config := { zeta := true, beta := true, iota := true, proj := true }) only [B1StepStgCond]
  subst hv1
  try generalize h__d3 : (((12 : K) * s) + (1 : K)) = d__3 at *
  try generalize h__d4 : (((9 : K) * s) - (2 : K)) = d__4 at *
  try generalize h__d1 : ((v₂ : K) + (1 : K)) = d__1 at *
  refine ⟨⟨by b1_om, by b1_om, by b1_om, by b1_om, by b1_om, by b1_om,
      by b1_om, by b1_om, by b1_om, by b1_om, by b1_om, by b1_om, by b1_om, by b1_om,
      by b1_om, by b1_om, by b1_om, by b1_om⟩,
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
private theorem cHD1_gt2_R1_cond {K : Type u} [Field K] [CharZero K]
    (v₁ v₂ v₃ : ℤ) {c₁ c₂ s : K}
    (hc1 : c₁ ≠ 0) (hc2 : c₂ ≠ 0) (hs : s ≠ 0)
    (hv1 : v₁ = -1)
    (hv2 : 0 ≤ v₂)
    (hlo : 2 * v₂ + 2 < v₃)
    (hv_nz1 : ((v₂ : K) + (1 : K)) ≠ 0)
    (hv_nz2 : (v₃ : K) ≠ 0)
    (hs_nz1 : (((12 : K) * s) + (1 : K)) ≠ 0)
    (hs_nz2 : (((9 : K) * s) - (2 : K)) ≠ 0) :
    B1StepStgCond ⟨.XE (.TL), .XR, .XE (.TL), .XL, .XL, .XE (.TR), .XL, .XL, .XR, .XE (.TE 0), .XE (.TE 0), .XL, .XE (.TE 0), .XL, .XL, .XL⟩ (-1) (v₂) (v₃) (c₁) c₂
      ⟨(-v₁ - 1), (-v₁ - 1), (-v₂), (-v₂ - 1)⟩ ⟨(-v₁ - 1), (-v₁ - 1), (-v₂), (-v₂ - 1)⟩ ⟨(-v₃), (-v₃), (-v₂), (-v₂ - 1)⟩
      ⟨⟨5, 1, [(1 : K)]⟩, ⟨4, 1, [(((-c₁)) / ((3 : K)))]⟩, ⟨5, 0, [(((2 : K)) / (c₂))]⟩, ⟨4, 0, [(((-(2 : K) * c₁)) / ((3 : K) * c₂))]⟩⟩
      ⟨⟨5, 1, [(1 : K)]⟩, ⟨4, 1, [(((-c₁)) / ((4 : K)))]⟩, ⟨5, 0, [(((3 : K)) / (c₂))]⟩, ⟨4, 0, [(((-(3 : K) * c₁)) / ((4 : K) * c₂))]⟩⟩
      ⟨⟨4, 0, [(1 : K), ((((2 : K) * (v₃ : K) * c₁)) / ((3 : K))), ((((4 : K) * (v₂ : K) * c₁ * c₁ + (2 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ + (2 : K) * (v₃ : K) * c₁ * c₁ + (4 : K) * c₁ * c₁)) / ((9 : K))), ((((24 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ + (4 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ + (12 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ + (32 : K) * (v₃ : K) * c₁ * c₁ * c₁)) / ((81 : K)))]⟩, ⟨4, 0, [(((-c₁)) / ((3 : K))), (((-(2 : K) * (v₃ : K) * c₁ * c₁)) / ((9 : K))), (((-(4 : K) * (v₂ : K) * c₁ * c₁ * c₁ - (2 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ - (2 : K) * (v₃ : K) * c₁ * c₁ * c₁ - (4 : K) * c₁ * c₁ * c₁)) / ((27 : K))), (((-(24 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ - (4 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ - (12 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ - (32 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁)) / ((243 : K)))]⟩, ⟨4, 0, [(((1 : K)) / (c₂)), ((((2 : K) * (v₂ : K) * c₁)) / ((3 : K) * c₂)), ((((2 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ - (2 : K) * (v₂ : K) * c₁ * c₁ - (4 : K) * c₁ * c₁)) / ((9 : K) * c₂)), ((((4 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ - (12 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ - (16 : K) * (v₂ : K) * c₁ * c₁ * c₁)) / ((81 : K) * c₂))]⟩, ⟨4, 0, [(((-c₁)) / ((3 : K) * c₂)), (((-(2 : K) * (v₂ : K) * c₁ * c₁ - (2 : K) * c₁ * c₁)) / ((9 : K) * c₂)), (((-(2 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ - (2 : K) * (v₂ : K) * c₁ * c₁ * c₁)) / ((27 : K) * c₂)), (((-(4 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (4 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁)) / ((243 : K) * c₂))]⟩⟩
      ⟨(-2 * v₁ + v₃ - 2), (-2 * v₁ + v₃ - 2), (-v₂), (-v₂ - 1)⟩ ⟨(-v₃), (v₂ - v₃ + 1), (-v₁ - 2 * v₂ - 2), (-v₂ - 1)⟩ ⟨(-v₃), (-v₃), (-v₂), (-v₂ - 1)⟩
      ⟨⟨4, 1, [(((-(2 : K) * c₁)) / ((3 : K) * c₂))]⟩,
       ⟨4, 1, [(((-(3 : K) * c₁)) / ((4 : K) * c₂))]⟩,
       ⟨4, 0, [(((-c₁)) / ((3 : K) * c₂)), (((-(2 : K) * (v₂ : K) * c₁ * c₁ - (2 : K) * (v₃ : K) * c₁ * c₁ - (2 : K) * c₁ * c₁)) / ((9 : K) * c₂)), (((-(2 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ - (4 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ - (6 : K) * (v₂ : K) * c₁ * c₁ * c₁ - (2 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ - (6 : K) * (v₃ : K) * c₁ * c₁ * c₁ - (4 : K) * c₁ * c₁ * c₁)) / ((27 : K) * c₂)), (((-(4 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (12 : K) * (v₂ : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ - (24 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (12 : K) * (v₂ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ - (48 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ - (44 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (4 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ - (24 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ - (44 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ - (24 : K) * c₁ * c₁ * c₁ * c₁)) / ((243 : K) * c₂))]⟩,
       ⟨4, 2, [(1 : K)]⟩,
       ⟨4, 0, [(((2 : K)) / (c₂)), ((((4 : K) * (v₃ : K) * c₁ - (3 : K) * c₁)) / ((3 : K) * c₂)), ((((8 : K) * (v₂ : K) * c₁ * c₁ + (4 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ - (2 : K) * (v₃ : K) * c₁ * c₁ + (8 : K) * c₁ * c₁)) / ((9 : K) * c₂)), ((((48 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ - (36 : K) * (v₂ : K) * c₁ * c₁ * c₁ + (8 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ + (6 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ + (46 : K) * (v₃ : K) * c₁ * c₁ * c₁ - (36 : K) * c₁ * c₁ * c₁)) / ((81 : K) * c₂))]⟩,
       ⟨4, 1, [(((-c₁)) / (c₂ * c₂)), (((-(2 : K) * (v₂ : K) * c₁ * c₁ - (2 : K) * c₁ * c₁)) / ((3 : K) * c₂ * c₂)), (((-(2 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ - (2 : K) * (v₂ : K) * c₁ * c₁ * c₁)) / ((9 : K) * c₂ * c₂)), (((-(4 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (4 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁)) / ((81 : K) * c₂ * c₂))]⟩,
       ⟨4, 0, [(((-(2 : K) * c₁)) / ((3 : K) * c₂ * c₂)), (((-(4 : K) * (v₂ : K) * c₁ * c₁ + (3 : K) * c₁ * c₁)) / ((9 : K) * c₂ * c₂)), (((-(4 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ + (10 : K) * (v₂ : K) * c₁ * c₁ * c₁ + (14 : K) * c₁ * c₁ * c₁)) / ((27 : K) * c₂ * c₂)), (((-(8 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (42 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (50 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁)) / ((243 : K) * c₂ * c₂))]⟩,
       ⟨4, 0, [(((c₁ * c₁)) / ((4 : K) * c₂ * c₂)), ((((v₂ : K) * c₁ * c₁ * c₁ + c₁ * c₁ * c₁)) / ((6 : K) * c₂ * c₂)), ((((v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (v₂ : K) * c₁ * c₁ * c₁ * c₁)) / ((18 : K) * c₂ * c₂)), ((((v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / ((81 : K) * c₂ * c₂))]⟩,
       ⟨4, 2, [(((-(2 : K) * c₁)) / ((3 : K) * c₂)), (((-(4 : K) * (v₃ : K) * c₁ * c₁)) / ((9 : K) * c₂)), (((-(8 : K) * (v₂ : K) * c₁ * c₁ * c₁ - (4 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ - (4 : K) * (v₃ : K) * c₁ * c₁ * c₁ - (8 : K) * c₁ * c₁ * c₁)) / ((27 : K) * c₂)), (((-(48 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ - (8 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ - (24 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ - (64 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁)) / ((243 : K) * c₂))]⟩,
       ⟨4, 0, [(((-c₁ * c₁ * c₁)) / ((6 : K) * c₂ * c₂ * c₂)), (((-(v₂ : K) * c₁ * c₁ * c₁ * c₁ - (v₃ : K) * c₁ * c₁ * c₁ * c₁ - c₁ * c₁ * c₁ * c₁)) / ((9 : K) * c₂ * c₂ * c₂)), (((-(v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (2 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (3 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (3 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (2 : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / ((27 : K) * c₂ * c₂ * c₂)), (((-(2 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (6 : K) * (v₂ : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (12 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (6 : K) * (v₂ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (24 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (22 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (2 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (12 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (22 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (12 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / ((243 : K) * c₂ * c₂ * c₂))]⟩,
       ⟨4, 2, [(((-c₁ * c₁ * c₁)) / ((12 : K) * c₂ * c₂)), (((-(v₂ : K) * c₁ * c₁ * c₁ * c₁ - c₁ * c₁ * c₁ * c₁)) / ((18 : K) * c₂ * c₂)), (((-(v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / ((54 : K) * c₂ * c₂)), (((-(v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / ((243 : K) * c₂ * c₂))]⟩,
       ⟨4, 2, [(((c₁ * c₁)) / ((4 : K) * c₂)), ((((v₃ : K) * c₁ * c₁ * c₁)) / ((6 : K) * c₂)), ((((2 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ + (v₃ : K) * c₁ * c₁ * c₁ * c₁ + (2 : K) * c₁ * c₁ * c₁ * c₁)) / ((18 : K) * c₂)), ((((6 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (3 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (8 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / ((81 : K) * c₂))]⟩,
       ⟨4, 1, [(((-c₁ * c₁)) / ((6 : K) * c₂)), (((-(4 : K) * (v₃ : K) * c₁ * c₁ * c₁ - (3 : K) * c₁ * c₁ * c₁)) / ((36 : K) * c₂)), (((-(4 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (2 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ - (5 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ - (4 : K) * c₁ * c₁ * c₁ * c₁)) / ((54 : K) * c₂)), (((-(24 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (18 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (4 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (21 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (41 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (18 : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / ((486 : K) * c₂))]⟩,
       ⟨4, 2, [(((-c₁ * c₁ * c₁)) / ((6 : K) * c₂ * c₂ * c₂)), (((-(v₂ : K) * c₁ * c₁ * c₁ * c₁ - (v₃ : K) * c₁ * c₁ * c₁ * c₁ - c₁ * c₁ * c₁ * c₁)) / ((9 : K) * c₂ * c₂ * c₂)), (((-(v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (2 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (3 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (3 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (2 : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / ((27 : K) * c₂ * c₂ * c₂)), (((-(2 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (6 : K) * (v₂ : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (12 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (6 : K) * (v₂ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (24 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (22 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (2 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (12 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (22 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (12 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / ((243 : K) * c₂ * c₂ * c₂))]⟩,
       ⟨4, 2, [(((-c₁)) / ((3 : K)))]⟩,
       ⟨4, 0, [(((-(2 : K) * c₁)) / ((3 : K) * c₂)), (((-(4 : K) * (v₃ : K) * c₁ * c₁)) / ((9 : K) * c₂)), (((-(8 : K) * (v₂ : K) * c₁ * c₁ * c₁ - (4 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ - (4 : K) * (v₃ : K) * c₁ * c₁ * c₁ - (8 : K) * c₁ * c₁ * c₁)) / ((27 : K) * c₂)), (((-(48 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ - (8 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ - (24 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ - (64 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁)) / ((243 : K) * c₂))]⟩,
       ⟨4, -1, [(((-c₂ * c₂)) / (c₁)), ((((4 : K) * (v₂ : K) * c₂ * c₂ + c₂ * c₂)) / ((6 : K))), (((-(2 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₂ * c₂ - (3 : K) * (v₂ : K) * c₁ * c₂ * c₂ - c₁ * c₂ * c₂)) / ((9 : K))), ((((4 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₂ * c₂ + (15 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₂ * c₂ + (17 : K) * (v₂ : K) * c₁ * c₁ * c₂ * c₂ + (6 : K) * c₁ * c₁ * c₂ * c₂)) / ((81 : K)))]⟩,
       ⟨4, 0, [(((-(3 : K) * c₁)) / ((8 : K)))]⟩,
       ⟨4, 0, [(1 : K), (((-c₁)) / ((2 : K)))]⟩,
       ⟨4, 0, [(1 : K), ((c₁) / ((2 : K)))]⟩,
       ⟨4, 0, [(1 : K), (((-(7 : K) * c₁)) / ((6 : K)))]⟩,
       ⟨4, 0, [c₁, (((c₁ * c₁)) / ((2 : K))), (((c₁ * c₁ * c₁)) / ((4 : K))), (((c₁ * c₁ * c₁ * c₁)) / ((8 : K)))]⟩,
       ⟨4, 0, [c₂, (((-(v₂ : K) * c₁ * c₂)) / ((2 : K))), ((((v₂ : K) * (v₂ : K) * c₁ * c₁ * c₂ - (v₂ : K) * c₁ * c₁ * c₂)) / ((8 : K))), (((-(v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂ + (3 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂ - (2 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂)) / ((48 : K)))]⟩,
       ⟨1, 0, [(1 : K)]⟩,
       ⟨4, 0, [c₁, (((-c₁ * c₁)) / ((2 : K))), (((c₁ * c₁ * c₁)) / ((4 : K))), (((-c₁ * c₁ * c₁ * c₁)) / ((8 : K)))]⟩,
       ⟨4, 0, [c₂, ((((v₂ : K) * c₁ * c₂)) / ((2 : K))), ((((v₂ : K) * (v₂ : K) * c₁ * c₁ * c₂ - (v₂ : K) * c₁ * c₁ * c₂)) / ((8 : K))), ((((v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂ - (3 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂ + (2 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂)) / ((48 : K)))]⟩,
       ⟨1, 0, [(1 : K)]⟩,
       ⟨4, 0, [c₁, ((((7 : K) * c₁ * c₁)) / ((6 : K))), ((((49 : K) * c₁ * c₁ * c₁)) / ((36 : K))), ((((343 : K) * c₁ * c₁ * c₁ * c₁)) / ((216 : K)))]⟩,
       ⟨4, 0, [c₂, (((-(7 : K) * (v₂ : K) * c₁ * c₂)) / ((6 : K))), ((((49 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₂ - (49 : K) * (v₂ : K) * c₁ * c₁ * c₂)) / ((72 : K))), (((-(343 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂ + (1029 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂ - (686 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂)) / ((1296 : K)))]⟩,
       ⟨4, 0, [(1 : K), (((-(7 : K) * (v₃ : K) * c₁)) / ((6 : K))), ((((49 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ - (49 : K) * (v₃ : K) * c₁ * c₁)) / ((72 : K))), (((-(343 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ + (1029 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ - (686 : K) * (v₃ : K) * c₁ * c₁ * c₁)) / ((1296 : K)))]⟩,
       ⟨4, 0, [((((2 : K) * c₁)) / (c₂)), ((((4 : K) * (v₃ : K) * c₁ * c₁)) / ((3 : K) * c₂)), ((((8 : K) * (v₂ : K) * c₁ * c₁ * c₁ + (4 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ + (4 : K) * (v₃ : K) * c₁ * c₁ * c₁ + (8 : K) * c₁ * c₁ * c₁)) / ((9 : K) * c₂)), ((((48 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ + (8 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ + (24 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ + (64 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁)) / ((81 : K) * c₂))]⟩,
       ⟨4, 0, [(2 : K), (((-(3 : K) * (v₂ : K) * c₁ + (4 : K) * (v₃ : K) * c₁ - (3 : K) * c₁)) / ((3 : K))), ((((9 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ - (24 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ + (41 : K) * (v₂ : K) * c₁ * c₁ + (16 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ - (8 : K) * (v₃ : K) * c₁ * c₁ + (32 : K) * c₁ * c₁)) / ((36 : K))), (((-(27 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ + (108 : K) * (v₂ : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ - (288 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ - (144 : K) * (v₂ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ + (348 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ - (549 : K) * (v₂ : K) * c₁ * c₁ * c₁ + (64 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ + (48 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ + (368 : K) * (v₃ : K) * c₁ * c₁ * c₁ - (288 : K) * c₁ * c₁ * c₁)) / ((648 : K)))]⟩,
       ⟨4, 0, [((((4 : K) * c₁)) / ((3 : K) * c₂)), (((-(6 : K) * (v₂ : K) * c₁ * c₁ + (16 : K) * (v₃ : K) * c₁ * c₁ - (6 : K) * c₁ * c₁)) / ((9 : K) * c₂)), ((((9 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ - (48 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ + (73 : K) * (v₂ : K) * c₁ * c₁ * c₁ + (64 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ - (16 : K) * (v₃ : K) * c₁ * c₁ * c₁ + (64 : K) * c₁ * c₁ * c₁)) / ((54 : K) * c₂)), (((-(27 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (216 : K) * (v₂ : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ - (576 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (576 : K) * (v₂ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ + (1464 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ - (1125 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (512 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ + (192 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ + (1504 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ - (576 : K) * c₁ * c₁ * c₁ * c₁)) / ((972 : K) * c₂))]⟩,
       ⟨4, 1, [(((-c₁ * c₁)) / (c₂ * c₂)), (((-(4 : K) * (v₂ : K) * c₁ * c₁ * c₁ - c₁ * c₁ * c₁)) / ((6 : K) * c₂ * c₂)), (((-(8 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (4 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (3 : K) * c₁ * c₁ * c₁ * c₁)) / ((36 : K) * c₂ * c₂)), (((-(32 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (72 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (4 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (27 : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / ((648 : K) * c₂ * c₂))]⟩,
       ⟨4, 1, [(((-c₁)) / (c₂)), (((-(7 : K) * (v₂ : K) * c₁ * c₁ - (4 : K) * c₁ * c₁)) / ((6 : K) * c₂)), (((-(49 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ - (31 : K) * (v₂ : K) * c₁ * c₁ * c₁)) / ((72 : K) * c₂)), (((-(343 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (63 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (118 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁)) / ((1296 : K) * c₂))]⟩,
       ⟨4, 0, [(((c₁ * c₁)) / ((4 : K) * c₂ * c₂)), ((((4 : K) * (v₂ : K) * c₁ * c₁ * c₁ - (7 : K) * (v₃ : K) * c₁ * c₁ * c₁ + (4 : K) * c₁ * c₁ * c₁)) / ((24 : K) * c₂ * c₂)), ((((16 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (56 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ + (16 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (49 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ - (105 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁)) / ((288 : K) * c₂ * c₂)), ((((64 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (336 : K) * (v₂ : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (588 : K) * (v₂ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (924 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (64 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (343 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (1617 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (1274 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / ((5184 : K) * c₂ * c₂))]⟩,
       ⟨4, 0, [(((-c₁ * c₁ * c₁)) / ((6 : K) * c₂ * c₂ * c₂)), (((-(v₂ : K) * c₁ * c₁ * c₁ * c₁ - c₁ * c₁ * c₁ * c₁)) / ((36 : K) * c₂ * c₂ * c₂)), (((-(v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (79 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (80 : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / ((432 : K) * c₂ * c₂ * c₂)), (((-(v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (240 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (913 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (672 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / ((7776 : K) * c₂ * c₂ * c₂))]⟩,
       ⟨4, 0, [(((-(5 : K) * c₁ * c₁)) / ((12 : K) * c₂ * c₂)), (((-(5 : K) * (v₂ : K) * c₁ * c₁ * c₁ - (5 : K) * c₁ * c₁ * c₁)) / ((18 : K) * c₂ * c₂)), (((-(5 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (5 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁)) / ((54 : K) * c₂ * c₂)), (((-(5 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (5 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / ((243 : K) * c₂ * c₂))]⟩,
       ⟨4, 1, [(((c₁ * c₁ * c₁ * c₁)) / ((4 : K) * c₂ * c₂ * c₂ * c₂)), ((((8 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (5 : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / ((24 : K) * c₂ * c₂ * c₂ * c₂)), ((((96 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (146 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (77 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / ((432 : K) * c₂ * c₂ * c₂ * c₂)), ((((256 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (688 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (1042 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (529 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / ((2592 : K) * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨4, 1, [(((c₁ * c₁ * c₁ * c₁ * c₁)) / ((6 : K) * c₂ * c₂ * c₂ * c₂ * c₂)), ((((8 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (3 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (5 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / ((36 : K) * c₂ * c₂ * c₂ * c₂ * c₂)), ((((64 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (48 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (80 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (9 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (63 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (34 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / ((432 : K) * c₂ * c₂ * c₂ * c₂ * c₂)), ((((512 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (576 : K) * (v₂ : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (960 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (216 : K) * (v₂ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (1512 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (1072 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (27 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (432 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (1359 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (462 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / ((7776 : K) * c₂ * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨4, 1, [(((-c₁ * c₁ * c₁ * c₁ * c₁)) / ((6 : K) * c₂ * c₂ * c₂ * c₂ * c₂)), (((-(14 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (10 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (11 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / ((36 : K) * c₂ * c₂ * c₂ * c₂ * c₂)), (((-(71 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (86 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (151 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (23 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (97 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (89 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / ((216 : K) * c₂ * c₂ * c₂ * c₂ * c₂)), (((-(643 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (1077 : K) * (v₂ : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (2721 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (561 : K) * (v₂ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (3030 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (4118 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (95 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (693 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (2476 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (1959 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / ((3888 : K) * c₂ * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨2, 1, [(((-c₁ * c₁ * c₁ * c₁ * c₁)) / ((6 : K) * c₂ * c₂ * c₂ * c₂ * c₂)), (((-(8 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (4 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (5 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / ((36 : K) * c₂ * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨4, 1, [(((c₁ * c₁ * c₁ * c₁)) / ((6 : K) * c₂ * c₂ * c₂ * c₂)), ((((11 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (3 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (8 : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / ((36 : K) * c₂ * c₂ * c₂ * c₂)), ((((121 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (66 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (167 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (9 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (81 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (64 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / ((432 : K) * c₂ * c₂ * c₂ * c₂)), ((((1331 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (1089 : K) * (v₂ : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (2607 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (297 : K) * (v₂ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (2592 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (2206 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (27 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (513 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (1926 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (768 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / ((7776 : K) * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨4, 1, [(((c₁ * c₁ * c₁ * c₁)) / ((6 : K) * c₂ * c₂ * c₂ * c₂)), ((((11 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (3 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ + (8 : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / ((36 : K) * c₂ * c₂ * c₂ * c₂)), ((((121 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (66 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (167 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (9 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (81 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (64 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / ((432 : K) * c₂ * c₂ * c₂ * c₂)), ((((1331 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (1089 : K) * (v₂ : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (2607 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (297 : K) * (v₂ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (2592 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (2206 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (27 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (513 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (1926 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (768 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / ((7776 : K) * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨4, 0, [(1 : K), ((((6 : K) * (v₂ : K) * c₁ + (13 : K) * (v₃ : K) * c₁ + (6 : K) * c₁)) / ((6 : K))), (((-(18 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ + (48 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ + (66 : K) * (v₂ : K) * c₁ * c₁ + (115 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ + (163 : K) * (v₃ : K) * c₁ * c₁ + (84 : K) * c₁ * c₁)) / ((72 : K))), ((((54 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ - (216 : K) * (v₂ : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ + (576 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ + (288 : K) * (v₂ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ + (2412 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ + (2106 : K) * (v₂ : K) * c₁ * c₁ * c₁ + (901 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ + (2991 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ + (4430 : K) * (v₃ : K) * c₁ * c₁ * c₁ + (1584 : K) * c₁ * c₁ * c₁)) / ((1296 : K)))]⟩,
       ⟨2, 0, [(1 : K), ((((7 : K) * (v₃ : K) * c₁)) / ((6 : K)))]⟩,
       ⟨4, 0, [(((-c₂)) / (c₁)), (((-(v₂ : K) * c₂ - c₂)) / ((2 : K))), (((-(v₂ : K) * (v₂ : K) * c₁ * c₂ - (v₂ : K) * c₁ * c₂)) / ((8 : K))), (((-(v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₂ + (v₂ : K) * c₁ * c₁ * c₂)) / ((48 : K)))]⟩,
       ⟨2, 0, [(1 : K), (((-(6 : K) * (v₂ : K) * c₁ - (13 : K) * (v₃ : K) * c₁ - (6 : K) * c₁)) / ((6 : K)))]⟩,
       ⟨2, 0, [(1 : K), (((-(7 : K) * (v₃ : K) * c₁)) / ((6 : K)))]⟩,
       ⟨4, 0, [(((-c₁)) / (c₂)), ((((v₂ : K) * c₁ * c₁ + c₁ * c₁)) / ((2 : K) * c₂)), (((-(v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ - (3 : K) * (v₂ : K) * c₁ * c₁ * c₁ - (2 : K) * c₁ * c₁ * c₁)) / ((8 : K) * c₂)), ((((v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (6 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (11 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (6 : K) * c₁ * c₁ * c₁ * c₁)) / ((48 : K) * c₂))]⟩,
       ⟨⟨2, 2, [(1 : K), (((-(6 : K) * (v₂ : K) * c₁ - (13 : K) * (v₃ : K) * c₁ - (6 : K) * c₁)) / ((6 : K)))]⟩, ⟨2, 2, [(((-c₁)) / ((3 : K))), ((((7 : K) * (v₃ : K) * c₁ * c₁)) / ((18 : K)))]⟩, ⟨2, 0, [(((2 : K)) / (c₂)), (((-(2 : K) * (v₂ : K) * c₁ - (3 : K) * (v₃ : K) * c₁ - (3 : K) * c₁)) / (c₂))]⟩, ⟨2, 0, [(((-(2 : K) * c₁)) / ((3 : K) * c₂)), ((((v₃ : K) * c₁ * c₁)) / ((3 : K) * c₂))]⟩⟩,
       ⟨⟨4, 0, [(1 : K), ((((6 : K) * (v₂ : K) * c₁ + (13 : K) * (v₃ : K) * c₁ + (6 : K) * c₁)) / ((6 : K))), (((-(18 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ + (48 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ + (66 : K) * (v₂ : K) * c₁ * c₁ + (115 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ + (163 : K) * (v₃ : K) * c₁ * c₁ + (84 : K) * c₁ * c₁)) / ((72 : K))), ((((54 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ - (216 : K) * (v₂ : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ + (576 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ + (288 : K) * (v₂ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ + (2412 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ + (2106 : K) * (v₂ : K) * c₁ * c₁ * c₁ + (901 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ + (2991 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ + (4430 : K) * (v₃ : K) * c₁ * c₁ * c₁ + (1584 : K) * c₁ * c₁ * c₁)) / ((1296 : K)))]⟩, ⟨4, -1, [c₂, (((-(v₂ : K) * c₁ * c₂ + (13 : K) * (v₃ : K) * c₁ * c₂ + (2 : K) * c₁ * c₂)) / ((6 : K))), (((-(53 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₂ - (134 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₂ + (15 : K) * (v₂ : K) * c₁ * c₁ * c₂ + (115 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₂ + (59 : K) * (v₃ : K) * c₁ * c₁ * c₂ + (68 : K) * c₁ * c₁ * c₂)) / ((72 : K))), ((((971 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂ + (687 : K) * (v₂ : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₂ + (633 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂ - (2127 : K) * (v₂ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₂ + (1572 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₂ + (430 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂ + (901 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₂ + (1611 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₂ + (3722 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₂ + (768 : K) * c₁ * c₁ * c₁ * c₂)) / ((1296 : K)))]⟩, ⟨4, 1, [(((-c₁)) / (c₂ * c₂)), (((-(2 : K) * (v₂ : K) * c₁ * c₁ - (2 : K) * c₁ * c₁)) / ((3 : K) * c₂ * c₂)), (((-(2 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ - (2 : K) * (v₂ : K) * c₁ * c₁ * c₁)) / ((9 : K) * c₂ * c₂)), (((-(4 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (4 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁)) / ((81 : K) * c₂ * c₂))]⟩, ⟨4, 0, [(((-c₁)) / (c₂)), ((((v₂ : K) * c₁ * c₁ + c₁ * c₁)) / ((2 : K) * c₂)), (((-(v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ - (3 : K) * (v₂ : K) * c₁ * c₁ * c₁ - (2 : K) * c₁ * c₁ * c₁)) / ((8 : K) * c₂)), ((((v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (6 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (11 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (6 : K) * c₁ * c₁ * c₁ * c₁)) / ((48 : K) * c₂))]⟩⟩,
       ⟨⟨1, 0, [(1 : K)]⟩, ⟨1, 0, [(((-(3 : K) * c₁)) / ((8 : K)))]⟩, ⟨1, 0, [(((2 : K)) / ((3 : K) * c₂))]⟩, ⟨1, 0, [(((-c₁)) / ((4 : K) * c₂))]⟩⟩⟩ := by
  dsimp (config := { zeta := true, beta := true, iota := true, proj := true }) only [B1StepStgCond]
  subst hv1
  try generalize h__d3 : (((12 : K) * s) + (1 : K)) = d__3 at *
  try generalize h__d4 : (((9 : K) * s) - (2 : K)) = d__4 at *
  try generalize h__d1 : ((v₂ : K) + (1 : K)) = d__1 at *
  refine ⟨⟨by b1_om, by b1_om, by b1_om, by b1_om, by b1_om, by b1_om,
      by b1_om, by b1_om, by b1_om, by b1_om, by b1_om, by b1_om, by b1_om, by b1_om,
      by b1_om, by b1_om, by b1_om, by b1_om⟩,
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
private theorem cHD1_gt2_R2_cond {K : Type u} [Field K] [CharZero K]
    (v₁ v₂ v₃ : ℤ) {c₁ c₂ s : K}
    (hc1 : c₁ ≠ 0) (hc2 : c₂ ≠ 0) (hs : s ≠ 0)
    (hv1 : v₁ = -1)
    (hv2 : 0 ≤ v₂)
    (hlo : 2 * v₂ + 2 < v₃)
    (hv_nz1 : ((v₂ : K) + (1 : K)) ≠ 0)
    (hv_nz2 : (v₃ : K) ≠ 0)
    (hs_nz1 : (((12 : K) * s) + (1 : K)) ≠ 0)
    (hs_nz2 : (((9 : K) * s) - (2 : K)) ≠ 0) :
    B1StepStgCond ⟨.XE (.TL), .XR, .XE (.TL), .XL, .XL, .XE (.TR), .XL, .XL, .XR, .XR, .XE (.TE 2), .XL, .XR, .XL, .XL, .XL⟩ (-1) (v₂) (v₃) (c₁) c₂
      ⟨(-v₁ - 1), (-v₁ - 1), (-v₂), (-v₂ - 1)⟩ ⟨(-v₃), (v₂ - v₃ + 1), (-v₁ - 2 * v₂ - 2), (-v₂ - 1)⟩ ⟨(-v₃), (v₂ - v₃ + 1), (-v₁ - 2 * v₂ - 2), (-v₂ - 1)⟩
      ⟨⟨5, 1, [s]⟩, ⟨3, 1, [(((-c₁ * s)) / ((2 : K)))]⟩, ⟨5, 0, [(((1 : K)) / (c₂))]⟩, ⟨4, 0, [(((-c₁)) / ((2 : K) * c₂))]⟩⟩
      ⟨⟨4, 0, [(1 : K), ((((6 : K) * (v₂ : K) * c₁ + (13 : K) * (v₃ : K) * c₁ + (6 : K) * c₁)) / ((6 : K))), (((-(18 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ + (48 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ + (66 : K) * (v₂ : K) * c₁ * c₁ + (115 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ + (163 : K) * (v₃ : K) * c₁ * c₁ + (84 : K) * c₁ * c₁)) / ((72 : K))), ((((54 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ - (216 : K) * (v₂ : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ + (576 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ + (288 : K) * (v₂ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ + (2412 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ + (2106 : K) * (v₂ : K) * c₁ * c₁ * c₁ + (901 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ + (2991 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ + (4430 : K) * (v₃ : K) * c₁ * c₁ * c₁ + (1584 : K) * c₁ * c₁ * c₁)) / ((1296 : K)))]⟩, ⟨4, -1, [c₂, (((-(v₂ : K) * c₁ * c₂ + (13 : K) * (v₃ : K) * c₁ * c₂ + (2 : K) * c₁ * c₂)) / ((6 : K))), (((-(53 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₂ - (134 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₂ + (15 : K) * (v₂ : K) * c₁ * c₁ * c₂ + (115 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₂ + (59 : K) * (v₃ : K) * c₁ * c₁ * c₂ + (68 : K) * c₁ * c₁ * c₂)) / ((72 : K))), ((((971 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂ + (687 : K) * (v₂ : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₂ + (633 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂ - (2127 : K) * (v₂ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₂ + (1572 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₂ + (430 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂ + (901 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₂ + (1611 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₂ + (3722 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₂ + (768 : K) * c₁ * c₁ * c₁ * c₂)) / ((1296 : K)))]⟩, ⟨4, 1, [(((-c₁)) / (c₂ * c₂)), (((-(2 : K) * (v₂ : K) * c₁ * c₁ - (2 : K) * c₁ * c₁)) / ((3 : K) * c₂ * c₂)), (((-(2 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ - (2 : K) * (v₂ : K) * c₁ * c₁ * c₁)) / ((9 : K) * c₂ * c₂)), (((-(4 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (4 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁)) / ((81 : K) * c₂ * c₂))]⟩, ⟨4, 0, [(((-c₁)) / (c₂)), ((((v₂ : K) * c₁ * c₁ + c₁ * c₁)) / ((2 : K) * c₂)), (((-(v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ - (3 : K) * (v₂ : K) * c₁ * c₁ * c₁ - (2 : K) * c₁ * c₁ * c₁)) / ((8 : K) * c₂)), ((((v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (6 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (11 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (6 : K) * c₁ * c₁ * c₁ * c₁)) / ((48 : K) * c₂))]⟩⟩
      ⟨⟨4, 0, [(2 : K), ((((4 : K) * (v₃ : K) * c₁)) / ((3 : K))), ((((8 : K) * (v₂ : K) * c₁ * c₁ + (4 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ + (4 : K) * (v₃ : K) * c₁ * c₁ + (8 : K) * c₁ * c₁)) / ((9 : K))), ((((48 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ + (8 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ + (24 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ + (64 : K) * (v₃ : K) * c₁ * c₁ * c₁)) / ((81 : K)))]⟩, ⟨4, -1, [((((3 : K) * c₂)) / ((2 : K))), (-(v₂ : K) * c₁ * c₂ + (v₃ : K) * c₁ * c₂), ((((v₂ : K) * (v₂ : K) * c₁ * c₁ * c₂ - (2 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₂ + (3 : K) * (v₂ : K) * c₁ * c₁ * c₂ + (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₂ + (v₃ : K) * c₁ * c₁ * c₂ + (2 : K) * c₁ * c₁ * c₂)) / ((3 : K))), (((-(2 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂ + (6 : K) * (v₂ : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₂ - (18 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂ - (6 : K) * (v₂ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₂ + (12 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₂ - (16 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂ + (2 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₂ + (6 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₂ + (16 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₂)) / ((27 : K)))]⟩, ⟨4, 1, [(((-(4 : K) * c₁)) / ((3 : K) * c₂ * c₂))]⟩, ⟨4, 0, [(((-c₁)) / (c₂)), ((((2 : K) * (v₂ : K) * c₁ * c₁ + (2 : K) * c₁ * c₁)) / ((3 : K) * c₂)), (((-(2 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ - (6 : K) * (v₂ : K) * c₁ * c₁ * c₁ - (4 : K) * c₁ * c₁ * c₁)) / ((9 : K) * c₂)), ((((4 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (24 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (44 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (24 : K) * c₁ * c₁ * c₁ * c₁)) / ((81 : K) * c₂))]⟩⟩
      ⟨(v₂ + 1), (v₂ + 1), (v₁ + 2), (v₁ + 1)⟩ ⟨(-v₁ - v₂ - v₃ - 2), (-v₁ + v₂ - v₃), (-2 * v₁ - 3 * v₂ - 4), (-v₂ - 1)⟩ ⟨(-v₁ - v₂ - v₃ - 2), (-v₁ - v₃ - 1), (-v₁ - 2 * v₂ - 2), (-v₂ - 1)⟩
      ⟨⟨4, 1, [(((-c₁ * s)) / ((2 : K) * c₂))]⟩,
       ⟨4, 0, [(((-c₁)) / (c₂)), (((-(3 : K) * (v₂ : K) * c₁ * c₁ - (13 : K) * (v₃ : K) * c₁ * c₁ - (3 : K) * c₁ * c₁)) / ((6 : K) * c₂)), ((((45 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ + (30 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ - (21 : K) * (v₂ : K) * c₁ * c₁ * c₁ - (115 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ - (85 : K) * (v₃ : K) * c₁ * c₁ * c₁ - (66 : K) * c₁ * c₁ * c₁)) / ((72 : K) * c₂)), (((-(351 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (297 : K) * (v₂ : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ - (630 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (747 : K) * (v₂ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ - (1566 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ - (1269 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (901 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ - (1956 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ - (3665 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ - (990 : K) * c₁ * c₁ * c₁ * c₁)) / ((1296 : K) * c₂))]⟩,
       ⟨4, 0, [(((-(2 : K) * c₁)) / (c₂)), ((((4 : K) * (v₂ : K) * c₁ * c₁ - (4 : K) * (v₃ : K) * c₁ * c₁ + (4 : K) * c₁ * c₁)) / ((3 : K) * c₂)), (((-(4 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ + (8 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ - (20 : K) * (v₂ : K) * c₁ * c₁ * c₁ - (4 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ + (4 : K) * (v₃ : K) * c₁ * c₁ * c₁ - (16 : K) * c₁ * c₁ * c₁)) / ((9 : K) * c₂)), ((((8 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (24 : K) * (v₂ : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ + (96 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (24 : K) * (v₂ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ - (96 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ + (184 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (8 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ - (88 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ + (96 : K) * c₁ * c₁ * c₁ * c₁)) / ((81 : K) * c₂))]⟩,
       ⟨2, 1, [s, ((((6 : K) * (v₂ : K) * c₁ * s + (13 : K) * (v₃ : K) * c₁ * s + (6 : K) * c₁ * s)) / ((6 : K)))]⟩,
       ⟨2, 0, [(((2 : K)) / (c₂)), ((((8 : K) * (v₃ : K) * c₁ - (9 : K) * c₁ * s)) / ((6 : K) * c₂))]⟩,
       ⟨4, 2, [(((c₁ * c₁ * s)) / (c₂ * c₂ * c₂))]⟩,
       ⟨4, 1, [((((2 : K) * c₁ * c₁)) / ((3 : K) * c₂ * c₂ * c₂)), (((-c₁ * c₁ * c₁ * s)) / ((2 : K) * c₂ * c₂ * c₂))]⟩,
       ⟨4, 0, [(((c₁ * c₁)) / (c₂ * c₂)), (((-(7 : K) * (v₂ : K) * c₁ * c₁ * c₁ - (7 : K) * c₁ * c₁ * c₁)) / ((6 : K) * c₂ * c₂)), ((((49 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (123 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (74 : K) * c₁ * c₁ * c₁ * c₁)) / ((72 : K) * c₂ * c₂)), (((-(343 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (1554 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (2261 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (1050 : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / ((1296 : K) * c₂ * c₂))]⟩,
       ⟨4, 1, [(((-c₁ * s)) / (c₂)), (((-(6 : K) * (v₂ : K) * c₁ * c₁ * s - (17 : K) * (v₃ : K) * c₁ * c₁ * s - (6 : K) * c₁ * c₁ * s)) / ((6 : K) * c₂)), ((((18 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * s - (96 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * s - (98 : K) * (v₂ : K) * c₁ * c₁ * c₁ * s - (235 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * s - (227 : K) * (v₃ : K) * c₁ * c₁ * c₁ * s - (116 : K) * c₁ * c₁ * c₁ * s)) / ((72 : K) * c₂)), (((-(54 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s + (432 : K) * (v₂ : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s - (1152 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s - (1152 : K) * (v₂ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s - (5124 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s - (3258 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s - (2969 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s - (6051 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s - (7486 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s - (2160 : K) * c₁ * c₁ * c₁ * c₁ * s)) / ((1296 : K) * c₂))]⟩,
       ⟨2, 0, [(((-c₁ * c₁ * c₁)) / (c₂ * c₂ * c₂)), ((((7 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (4 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ + (7 : K) * c₁ * c₁ * c₁ * c₁)) / ((6 : K) * c₂ * c₂ * c₂))]⟩,
       ⟨2, 1, [(((-c₁ * c₁ * c₁ * s)) / ((2 : K) * c₂ * c₂)), ((((v₂ : K) * c₁ * c₁ * c₁ * c₁ * s - (13 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s + c₁ * c₁ * c₁ * c₁ * s)) / ((12 : K) * c₂ * c₂))]⟩,
       ⟨4, 0, [(((-(3 : K) * c₁ * s)) / ((2 : K))), ((((v₂ : K) * c₁ * c₁ * s - (17 : K) * (v₃ : K) * c₁ * c₁ * s - (3 : K) * c₁ * c₁ * s)) / ((4 : K))), ((((53 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * s + (142 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * s - (45 : K) * (v₂ : K) * c₁ * c₁ * c₁ * s - (235 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * s - (125 : K) * (v₃ : K) * c₁ * c₁ * c₁ * s - (98 : K) * c₁ * c₁ * c₁ * s)) / ((48 : K))), (((-(971 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s - (51 : K) * (v₂ : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s - (378 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s + (3783 : K) * (v₂ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s - (2910 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s - (685 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s - (2969 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s - (3936 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s - (6361 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s - (1278 : K) * c₁ * c₁ * c₁ * c₁ * s)) / ((864 : K)))]⟩,
       ⟨4, -1, [c₁, (((-(2 : K) * (v₂ : K) * c₁ * c₁ + (34 : K) * (v₃ : K) * c₁ * c₁ + (9 : K) * c₁ * c₁ * s + (4 : K) * c₁ * c₁)) / ((12 : K))), (((-(53 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ - (142 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ - (9 : K) * (v₂ : K) * c₁ * c₁ * c₁ * s + (47 : K) * (v₂ : K) * c₁ * c₁ * c₁ + (235 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ + (153 : K) * (v₃ : K) * c₁ * c₁ * c₁ * s + (91 : K) * (v₃ : K) * c₁ * c₁ * c₁ + (27 : K) * c₁ * c₁ * c₁ * s + (100 : K) * c₁ * c₁ * c₁)) / ((72 : K))), ((((1942 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (102 : K) * (v₂ : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ - (1431 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s + (1074 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ - (7566 : K) * (v₂ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ - (3834 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s + (6672 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ + (1215 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s + (1052 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ + (5938 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ + (6345 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s + (6462 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ + (3375 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s + (12788 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ + (2646 : K) * c₁ * c₁ * c₁ * c₁ * s + (1920 : K) * c₁ * c₁ * c₁ * c₁)) / ((2592 : K)))]⟩,
       ⟨4, 1, [(((-c₁ * c₁ * c₁ * s)) / (c₂ * c₂ * c₂)), ((((v₂ : K) * c₁ * c₁ * c₁ * c₁ * s - (17 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s + c₁ * c₁ * c₁ * c₁ * s)) / ((6 : K) * c₂ * c₂ * c₂)), ((((53 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s + (142 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s - (53 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s - (235 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s + (11 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s - (106 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s)) / ((72 : K) * c₂ * c₂ * c₂)), (((-(971 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s - (51 : K) * (v₂ : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s - (1014 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s + (3783 : K) * (v₂ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s - (4614 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s - (49 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s - (2969 : K) * (v₃ : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s - (1116 : K) * (v₃ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s - (6493 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s - (6 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s)) / ((1296 : K) * c₂ * c₂ * c₂))]⟩,
       ⟨2, 1, [(((-c₁ * s)) / ((2 : K))), (((-(6 : K) * (v₂ : K) * c₁ * c₁ * s - (13 : K) * (v₃ : K) * c₁ * c₁ * s - (6 : K) * c₁ * c₁ * s)) / ((12 : K)))]⟩,
       ⟨2, 0, [(((-c₁)) / (c₂)), (((-(2 : K) * (v₃ : K) * c₁ * c₁)) / ((3 : K) * c₂))]⟩,
       ⟨4, -2, [(((c₂ * c₂ * c₂)) / (s * c₁ * c₁)), ((((3 : K) * c₂ * c₂ * c₂ * s + (2 : K) * c₂ * c₂ * c₂)) / ((4 : K) * c₁ * s)), (((c₂ * c₂ * c₂)) / ((2 : K)))]⟩,
       ⟨4, -1, [((((3 : K) * c₂)) / ((2 : K))), (((-(7 : K) * (v₂ : K) * c₁ * c₂ - (3 : K) * c₁ * c₂)) / ((4 : K))), ((((49 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₂ + (67 : K) * (v₂ : K) * c₁ * c₁ * c₂ + (18 : K) * c₁ * c₁ * c₂)) / ((48 : K))), (((-(343 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂ - (966 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂ - (785 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂ - (162 : K) * c₁ * c₁ * c₁ * c₂)) / ((864 : K)))]⟩,
       ⟨2, 0, [(1 : K), (((-(3 : K) * c₁ * s)) / ((4 : K)))]⟩,
       ⟨4, 0, [(1 : K), ((((3 : K) * c₁ * s + (2 : K) * c₁)) / ((4 : K))), (((c₁ * c₁ * s)) / ((2 : K)))]⟩,
       ⟨4, 0, [(1 : K), (((-(9 : K) * c₁ * s + (8 : K) * c₁)) / ((12 : K))), (((-c₁ * c₁ * s)) / ((2 : K)))]⟩,
       ⟨2, 0, [c₁, ((((3 : K) * c₁ * c₁ * s)) / ((4 : K)))]⟩,
       ⟨1, 0, [c₂]⟩,
       ⟨1, 0, [(1 : K)]⟩,
       ⟨4, 0, [c₁, (((-(3 : K) * c₁ * c₁ * s - (2 : K) * c₁ * c₁)) / ((4 : K))), ((((9 : K) * c₁ * c₁ * c₁ * s * s + (4 : K) * c₁ * c₁ * c₁ * s + (4 : K) * c₁ * c₁ * c₁)) / ((16 : K))), (((-(27 : K) * c₁ * c₁ * c₁ * c₁ * s * s * s - (6 : K) * c₁ * c₁ * c₁ * c₁ * s * s - (4 : K) * c₁ * c₁ * c₁ * c₁ * s - (8 : K) * c₁ * c₁ * c₁ * c₁)) / ((64 : K)))]⟩,
       ⟨4, 0, [c₂, ((((3 : K) * (v₂ : K) * c₁ * c₂ * s + (2 : K) * (v₂ : K) * c₁ * c₂)) / ((4 : K))), ((((9 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₂ * s * s + (12 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₂ * s + (4 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₂ - (9 : K) * (v₂ : K) * c₁ * c₁ * c₂ * s * s + (4 : K) * (v₂ : K) * c₁ * c₁ * c₂ * s - (4 : K) * (v₂ : K) * c₁ * c₁ * c₂)) / ((32 : K))), ((((27 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂ * s * s * s + (54 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂ * s * s + (36 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂ * s + (8 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂ - (81 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂ * s * s * s - (18 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂ * s * s - (12 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂ * s - (24 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂ + (54 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂ * s * s * s - (36 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂ * s * s - (24 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂ * s + (16 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂)) / ((384 : K)))]⟩,
       ⟨1, 0, [(1 : K)]⟩,
       ⟨4, 0, [c₁, ((((9 : K) * c₁ * c₁ * s - (8 : K) * c₁ * c₁)) / ((12 : K))), ((((81 : K) * c₁ * c₁ * c₁ * s * s - (72 : K) * c₁ * c₁ * c₁ * s + (64 : K) * c₁ * c₁ * c₁)) / ((144 : K))), ((((729 : K) * c₁ * c₁ * c₁ * c₁ * s * s * s - (648 : K) * c₁ * c₁ * c₁ * c₁ * s * s + (576 : K) * c₁ * c₁ * c₁ * c₁ * s - (512 : K) * c₁ * c₁ * c₁ * c₁)) / ((1728 : K)))]⟩,
       ⟨4, 0, [c₂, (((-(9 : K) * (v₂ : K) * c₁ * c₂ * s + (8 : K) * (v₂ : K) * c₁ * c₂)) / ((12 : K))), ((((81 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₂ * s * s - (144 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₂ * s + (64 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₂ - (81 : K) * (v₂ : K) * c₁ * c₁ * c₂ * s * s - (64 : K) * (v₂ : K) * c₁ * c₁ * c₂)) / ((288 : K))), (((-(729 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂ * s * s * s + (1944 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂ * s * s - (1728 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂ * s + (512 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂ + (2187 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂ * s * s * s - (1944 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂ * s * s + (1728 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂ * s - (1536 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂ - (1458 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂ * s * s * s + (1024 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂)) / ((10368 : K)))]⟩,
       ⟨2, 0, [(1 : K), (((-(9 : K) * (v₃ : K) * c₁ * s + (8 : K) * (v₃ : K) * c₁)) / ((12 : K)))]⟩,
       ⟨2, 0, [((((2 : K) * c₁)) / (c₂)), ((((4 : K) * (v₃ : K) * c₁ * c₁)) / ((3 : K) * c₂))]⟩,
       ⟨1, 0, [(2 : K)]⟩,
       ⟨1, 0, [((((2 : K) * c₁)) / (c₂))]⟩,
       ⟨4, 2, [(((c₁ * c₁ * c₁ * s)) / (c₂ * c₂ * c₂)), (((-(3 : K) * c₁ * c₁ * c₁ * c₁ * s * s - (2 : K) * c₁ * c₁ * c₁ * c₁ * s)) / ((4 : K) * c₂ * c₂ * c₂)), ((((9 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s + (4 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s + (4 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s)) / ((16 : K) * c₂ * c₂ * c₂)), (((-(27 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s - (6 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s - (4 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (8 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s)) / ((64 : K) * c₂ * c₂ * c₂))]⟩,
       ⟨4, 2, [(((c₁ * c₁ * s)) / (c₂ * c₂)), ((((3 : K) * (v₂ : K) * c₁ * c₁ * c₁ * s * s + (2 : K) * (v₂ : K) * c₁ * c₁ * c₁ * s)) / ((4 : K) * c₂ * c₂)), ((((9 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s * s * s + (12 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s * s + (4 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s - (9 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s * s * s + (4 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s * s - (4 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s)) / ((32 : K) * c₂ * c₂)), ((((27 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s + (54 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s + (36 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s + (8 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s - (81 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s - (18 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s - (12 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (24 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s + (54 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s - (36 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s - (24 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s + (16 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s)) / ((384 : K) * c₂ * c₂))]⟩,
       ⟨2, 0, [(((c₁ * c₁)) / (c₂ * c₂)), (((-(14 : K) * (v₂ : K) * c₁ * c₁ * c₁ - (9 : K) * (v₃ : K) * c₁ * c₁ * c₁ * s + (8 : K) * (v₃ : K) * c₁ * c₁ * c₁ - (14 : K) * c₁ * c₁ * c₁)) / ((12 : K) * c₂ * c₂))]⟩,
       ⟨4, 1, [((((2 : K) * c₁ * c₁ * c₁ * c₁)) / ((3 : K) * c₂ * c₂ * c₂ * c₂)), (((-(9 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s - (6 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ - (9 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s - (14 : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / ((18 : K) * c₂ * c₂ * c₂ * c₂)), ((((81 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s + (108 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s + (36 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (81 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s + (360 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s + (204 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (252 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s + (296 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / ((432 : K) * c₂ * c₂ * c₂ * c₂)), (((-(243 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s - (486 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (324 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s - (72 : K) * (v₂ : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (1620 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (2160 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s - (720 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ + (243 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s - (1134 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (4500 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s - (2424 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ - (2664 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s - (2800 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / ((5184 : K) * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨4, 1, [((((2 : K) * c₁ * c₁ * c₁)) / ((3 : K) * c₂ * c₂ * c₂)), (((-(4 : K) * c₁ * c₁ * c₁ * c₁)) / ((9 : K) * c₂ * c₂ * c₂)), ((((8 : K) * c₁ * c₁ * c₁ * c₁ * c₁)) / ((27 : K) * c₂ * c₂ * c₂)), (((-(16 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁)) / ((81 : K) * c₂ * c₂ * c₂))]⟩,
       ⟨2, 5, [((((9 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s - (2 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s + (9 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s - (2 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s)) / ((24 : K) * c₂ * c₂ * c₂ * c₂ * c₂ * c₂)), (((-(81 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s - (90 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s + (40 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (81 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s - (90 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s + (40 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s)) / ((288 : K) * c₂ * c₂ * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨2, 2, [(((-c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s)) / (c₂ * c₂ * c₂ * c₂ * c₂ * c₂)), ((((14 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s + (9 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (16 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s + (9 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s + (20 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s)) / ((12 : K) * c₂ * c₂ * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨2, 5, [(((-(9 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s + (2 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (9 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s + (2 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s)) / ((12 : K) * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ * c₂)), (((-(72 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s + (16 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s + (81 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s + (90 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s - (40 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (72 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s + (16 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s + (81 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s + (90 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s - (40 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s)) / ((144 : K) * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨2, 5, [(((-(9 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s + (2 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (9 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s + (2 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s)) / ((24 : K) * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ * c₂)), (((-(72 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s + (16 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s + (81 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s + (90 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s - (40 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (72 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s + (16 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s + (81 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s * s + (90 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s - (40 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * c₁ * s * s)) / ((288 : K) * c₂ * c₂ * c₂ * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 2, [(((-c₁ * c₁ * c₁ * c₁ * c₁ * s)) / (c₂ * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨1, 2, [(((-c₁ * c₁ * c₁ * c₁ * c₁ * s)) / (c₂ * c₂ * c₂ * c₂ * c₂))]⟩,
       ⟨2, 3, [(((-(9 : K) * (v₂ : K) * c₁ * c₁ * c₁ * s * s + (2 : K) * (v₂ : K) * c₁ * c₁ * c₁ * s - (9 : K) * c₁ * c₁ * c₁ * s * s + (2 : K) * c₁ * c₁ * c₁ * s)) / ((12 : K) * c₂)), (((-(126 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s * s + (28 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s - (81 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s * s * s + (90 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s * s - (16 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s - (198 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s * s + (28 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s - (81 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s * s * s + (90 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s * s - (16 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s - (72 : K) * c₁ * c₁ * c₁ * c₁ * s * s)) / ((144 : K) * c₂))]⟩,
       ⟨2, 3, [(((-(9 : K) * (v₂ : K) * c₁ * c₁ * c₁ * s * s + (2 : K) * (v₂ : K) * c₁ * c₁ * c₁ * s - (9 : K) * c₁ * c₁ * c₁ * s * s + (2 : K) * c₁ * c₁ * c₁ * s)) / ((24 : K) * c₂)), (((-(126 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s * s + (28 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s - (81 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s * s * s + (90 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s * s - (16 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s - (198 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s * s + (28 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s - (81 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s * s * s + (90 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s * s - (16 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s - (72 : K) * c₁ * c₁ * c₁ * c₁ * s * s)) / ((288 : K) * c₂))]⟩,
       ⟨1, 0, [(((-c₂)) / (c₁))]⟩,
       ⟨2, -3, [(((-(12 : K) * c₂)) / (((v₂ : K) + (1 : K)) * s * c₁ * c₁ * c₁ * (((9 : K) * s) - (2 : K)))), ((((126 : K) * (v₂ : K) * c₂ * s - (28 : K) * (v₂ : K) * c₂ + (81 : K) * (v₃ : K) * c₂ * s * s - (90 : K) * (v₃ : K) * c₂ * s + (16 : K) * (v₃ : K) * c₂ + (72 : K) * c₂ * s)) / (((v₂ : K) + (1 : K)) * s * c₁ * c₁ * (((9 : K) * s) - (2 : K)) * (((9 : K) * s) - (2 : K))))]⟩,
       ⟨2, -3, [(((-(24 : K) * c₂)) / (((v₂ : K) + (1 : K)) * s * c₁ * c₁ * c₁ * (((9 : K) * s) - (2 : K)))), ((((252 : K) * (v₂ : K) * c₂ * s - (56 : K) * (v₂ : K) * c₂ + (162 : K) * (v₃ : K) * c₂ * s * s - (180 : K) * (v₃ : K) * c₂ * s + (32 : K) * (v₃ : K) * c₂ + (144 : K) * c₂ * s)) / (((v₂ : K) + (1 : K)) * s * c₁ * c₁ * (((9 : K) * s) - (2 : K)) * (((9 : K) * s) - (2 : K))))]⟩,
       ⟨1, 0, [(((-c₁)) / (c₂))]⟩,
       ⟨⟨2, -2, [(((-(12 : K) * c₂)) / (((v₂ : K) + (1 : K)) * c₁ * c₁ * c₁ * (((9 : K) * s) - (2 : K)))), ((((18 : K) * (v₂ : K) * c₂ * s - (4 : K) * (v₂ : K) * c₂ + (81 : K) * (v₃ : K) * c₂ * s * s - (324 : K) * (v₃ : K) * c₂ * s + (68 : K) * (v₃ : K) * c₂ - (36 : K) * c₂ * s + (24 : K) * c₂)) / (((v₂ : K) + (1 : K)) * c₁ * c₁ * (((9 : K) * s) - (2 : K)) * (((9 : K) * s) - (2 : K))))]⟩, ⟨2, -2, [((((12 : K) * c₂)) / (((v₂ : K) + (1 : K)) * c₁ * c₁ * (((9 : K) * s) - (2 : K)))), (((-(18 : K) * (v₂ : K) * c₂ * s + (4 : K) * (v₂ : K) * c₂ - (81 : K) * (v₃ : K) * c₂ * s * s + (324 : K) * (v₃ : K) * c₂ * s - (68 : K) * (v₃ : K) * c₂ + (36 : K) * c₂ * s - (24 : K) * c₂)) / (((v₂ : K) + (1 : K)) * c₁ * (((9 : K) * s) - (2 : K)) * (((9 : K) * s) - (2 : K))))]⟩, ⟨2, -3, [(((-(24 : K))) / (((v₂ : K) + (1 : K)) * s * c₁ * c₁ * c₁ * (((9 : K) * s) - (2 : K)))), ((((252 : K) * (v₂ : K) * s - (56 : K) * (v₂ : K) + (162 : K) * (v₃ : K) * s * s - (324 : K) * (v₃ : K) * s + (64 : K) * (v₃ : K) + (162 : K) * s * s + (108 : K) * s)) / (((v₂ : K) + (1 : K)) * s * c₁ * c₁ * (((9 : K) * s) - (2 : K)) * (((9 : K) * s) - (2 : K))))]⟩, ⟨2, -3, [(((24 : K)) / (((v₂ : K) + (1 : K)) * s * c₁ * c₁ * (((9 : K) * s) - (2 : K)))), (((-(252 : K) * (v₂ : K) * s + (56 : K) * (v₂ : K) - (162 : K) * (v₃ : K) * s * s + (324 : K) * (v₃ : K) * s - (64 : K) * (v₃ : K) - (144 : K) * s)) / (((v₂ : K) + (1 : K)) * c₁ * s * (((9 : K) * s) - (2 : K)) * (((9 : K) * s) - (2 : K))))]⟩⟩,
       ⟨⟨1, 3, [(((-(9 : K) * (v₂ : K) * c₁ * c₁ * c₁ * s * s + (2 : K) * (v₂ : K) * c₁ * c₁ * c₁ * s - (9 : K) * c₁ * c₁ * c₁ * s * s + (2 : K) * c₁ * c₁ * c₁ * s)) / ((12 : K) * c₂))]⟩, ⟨1, 1, [((((9 : K) * (v₂ : K) * c₁ * c₁ * c₂ * s - (2 : K) * (v₂ : K) * c₁ * c₁ * c₂ + (9 : K) * c₁ * c₁ * c₂ * s - (2 : K) * c₁ * c₁ * c₂)) / ((12 : K)))]⟩, ⟨1, 2, [(((c₁ * c₁ * s)) / (c₂ * c₂ * c₂))]⟩, ⟨1, 0, [(((-c₁)) / (c₂))]⟩⟩,
       ⟨⟨1, 3, [(((-(9 : K) * (v₂ : K) * c₁ * c₁ * c₁ * s * s + (2 : K) * (v₂ : K) * c₁ * c₁ * c₁ * s - (9 : K) * c₁ * c₁ * c₁ * s * s + (2 : K) * c₁ * c₁ * c₁ * s)) / ((24 : K) * c₂))]⟩, ⟨1, 2, [(((-(9 : K) * (v₂ : K) * c₁ * c₁ * c₁ * s * s + (2 : K) * (v₂ : K) * c₁ * c₁ * c₁ * s - (9 : K) * c₁ * c₁ * c₁ * s * s + (2 : K) * c₁ * c₁ * c₁ * s)) / ((16 : K)))]⟩, ⟨1, 1, [(((-(2 : K) * c₁)) / ((3 : K) * c₂ * c₂))]⟩, ⟨1, 0, [(((-c₁)) / (c₂))]⟩⟩⟩ := by
  dsimp (config := { zeta := true, beta := true, iota := true, proj := true }) only [B1StepStgCond]
  subst hv1
  try generalize h__d3 : (((12 : K) * s) + (1 : K)) = d__3 at *
  try generalize h__d4 : (((9 : K) * s) - (2 : K)) = d__4 at *
  try generalize h__d1 : ((v₂ : K) + (1 : K)) = d__1 at *
  refine ⟨⟨by b1_om, by b1_om, by b1_om, by b1_om, by b1_om, by b1_om,
      by b1_om, by b1_om, by b1_om, by b1_om, by b1_om, by b1_om, by b1_om, by b1_om,
      by b1_om, by b1_om, by b1_om, by b1_om⟩,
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
      ⟨by b1_om, by b1_om, by b1_om, by b1_zto, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hv_nz1) hs) hs) hc1) hc1) hc1) hc1) hc1) hc1) hc1) hc1) hs_nz2) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (24 : K) ≠ 0)) hc2) hc2) hc2) hc2) hc2) hc2))⟩, by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp⟩,
     ⟨⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hs) hc1) hc1) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hs) hc1) hc1) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hs) hc1) hc1) hc1) hc1) hc1) hc1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hc2) hc2) hc2) hc2) hc2) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-1 : K) ≠ 0)) hv_nz1) hs) hc1) hc1) hc1) hs_nz2) (mul_ne_zero ((by norm_num : (12 : K) ≠ 0)) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-1 : K) ≠ 0)) hv_nz1) hs) hc1) hc1) hc1) hs_nz2) (mul_ne_zero ((by norm_num : (24 : K) ≠ 0)) hc2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero ((by norm_num : (-1 : K) ≠ 0)) hc2) (hc1)), by b1_om, by b1_om, by b1_eq⟩,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp⟩⟩

set_option linter.unusedVariables false in
set_option maxHeartbeats 2400000 in
private theorem cHD1_gt2_R3_cond {K : Type u} [Field K] [CharZero K]
    (v₁ v₂ v₃ : ℤ) {c₁ c₂ s : K}
    (hc1 : c₁ ≠ 0) (hc2 : c₂ ≠ 0) (hs : s ≠ 0)
    (hv1 : v₁ = -1)
    (hv2 : 0 ≤ v₂)
    (hlo : 2 * v₂ + 2 < v₃)
    (hv_nz1 : ((v₂ : K) + (1 : K)) ≠ 0)
    (hv_nz2 : (v₃ : K) ≠ 0)
    (hs_nz1 : (((12 : K) * s) + (1 : K)) ≠ 0)
    (hs_nz2 : (((9 : K) * s) - (2 : K)) ≠ 0) :
    B1StepStgCond ⟨.XE (.TL), .XR, .XE (.TL), .XL, .XL, .XE (.TR), .XL, .XL, .XL, .XL, .XR, .XL, .XR, .XL, .XE (.TE 1), .XL⟩ (-1) (v₂) (v₃) (c₁) c₂
      ⟨(v₂ + 1), (v₂ + 1), (v₁ + 2), (v₁ + 1)⟩ ⟨(-2 * v₁ + v₃ - 2), (-2 * v₁ + v₃ - 2), (-v₂), (-v₂ - 1)⟩ ⟨(-2 * v₁ + v₃ - 2), (-2 * v₁ + v₃ - 2), (-v₁ - v₂ + v₃ - 1), (-v₁ - v₂ + v₃ - 2)⟩
      ⟨⟨2, -2, [(((-(12 : K) * c₂)) / (((v₂ : K) + (1 : K)) * c₁ * c₁ * c₁ * (((9 : K) * s) - (2 : K)))), ((((18 : K) * (v₂ : K) * c₂ * s - (4 : K) * (v₂ : K) * c₂ + (81 : K) * (v₃ : K) * c₂ * s * s - (324 : K) * (v₃ : K) * c₂ * s + (68 : K) * (v₃ : K) * c₂ - (36 : K) * c₂ * s + (24 : K) * c₂)) / (((v₂ : K) + (1 : K)) * c₁ * c₁ * (((9 : K) * s) - (2 : K)) * (((9 : K) * s) - (2 : K))))]⟩, ⟨2, -2, [((((12 : K) * c₂)) / (((v₂ : K) + (1 : K)) * c₁ * c₁ * (((9 : K) * s) - (2 : K)))), (((-(18 : K) * (v₂ : K) * c₂ * s + (4 : K) * (v₂ : K) * c₂ - (81 : K) * (v₃ : K) * c₂ * s * s + (324 : K) * (v₃ : K) * c₂ * s - (68 : K) * (v₃ : K) * c₂ + (36 : K) * c₂ * s - (24 : K) * c₂)) / (((v₂ : K) + (1 : K)) * c₁ * (((9 : K) * s) - (2 : K)) * (((9 : K) * s) - (2 : K))))]⟩, ⟨2, -3, [(((-(24 : K))) / (((v₂ : K) + (1 : K)) * s * c₁ * c₁ * c₁ * (((9 : K) * s) - (2 : K)))), ((((252 : K) * (v₂ : K) * s - (56 : K) * (v₂ : K) + (162 : K) * (v₃ : K) * s * s - (324 : K) * (v₃ : K) * s + (64 : K) * (v₃ : K) + (162 : K) * s * s + (108 : K) * s)) / (((v₂ : K) + (1 : K)) * s * c₁ * c₁ * (((9 : K) * s) - (2 : K)) * (((9 : K) * s) - (2 : K))))]⟩, ⟨2, -3, [(((24 : K)) / (((v₂ : K) + (1 : K)) * s * c₁ * c₁ * (((9 : K) * s) - (2 : K)))), (((-(252 : K) * (v₂ : K) * s + (56 : K) * (v₂ : K) - (162 : K) * (v₃ : K) * s * s + (324 : K) * (v₃ : K) * s - (64 : K) * (v₃ : K) - (144 : K) * s)) / (((v₂ : K) + (1 : K)) * c₁ * s * (((9 : K) * s) - (2 : K)) * (((9 : K) * s) - (2 : K))))]⟩⟩
      ⟨⟨2, 2, [(1 : K), (((-(6 : K) * (v₂ : K) * c₁ - (13 : K) * (v₃ : K) * c₁ - (6 : K) * c₁)) / ((6 : K)))]⟩, ⟨2, 2, [(((-c₁)) / ((3 : K))), ((((7 : K) * (v₃ : K) * c₁ * c₁)) / ((18 : K)))]⟩, ⟨2, 0, [(((2 : K)) / (c₂)), (((-(2 : K) * (v₂ : K) * c₁ - (3 : K) * (v₃ : K) * c₁ - (3 : K) * c₁)) / (c₂))]⟩, ⟨2, 0, [(((-(2 : K) * c₁)) / ((3 : K) * c₂)), ((((v₃ : K) * c₁ * c₁)) / ((3 : K) * c₂))]⟩⟩
      ⟨⟨2, 2, [(3 : K), (-(2 : K) * (v₃ : K) * c₁)]⟩, ⟨2, 2, [(-(3 : K) * c₁), ((2 : K) * (v₃ : K) * c₁ * c₁)]⟩, ⟨2, 1, [(((3 : K)) / ((2 : K) * c₂)), (((-(v₃ : K) * c₁ - c₁)) / (c₂))]⟩, ⟨2, 1, [(((-(3 : K) * c₁)) / ((2 : K) * c₂)), ((((v₃ : K) * c₁ * c₁)) / (c₂))]⟩⟩
      ⟨(-2 * v₁ + v₂ + 2 * v₃ - 1), (-2 * v₁ + v₂ + 2 * v₃ - 1), (-v₁ + 2 * v₃), (-v₁ + 2 * v₃ - 1)⟩ ⟨(-v₃), (-v₁ - v₃ - 1), (-v₁ - v₂ + v₃ - 1), (-v₁ - v₂ + v₃ - 2)⟩ ⟨(-v₃), (-v₁ - v₂ - v₃ - 2), (v₁ + 2), (-v₂ - 1)⟩
      ⟨⟨2, -5, [(((-(288 : K) * c₂)) / (((v₂ : K) + (1 : K)) * ((v₂ : K) + (1 : K)) * s * c₁ * c₁ * c₁ * c₁ * c₁ * (((9 : K) * s) - (2 : K)) * (((9 : K) * s) - (2 : K)))), ((((3456 : K) * (v₂ : K) * c₂ * s - (768 : K) * (v₂ : K) * c₂ + (3888 : K) * (v₃ : K) * c₂ * s * s - (11664 : K) * (v₃ : K) * c₂ * s + (2400 : K) * (v₃ : K) * c₂ + (864 : K) * c₂ * s + (576 : K) * c₂)) / (((v₂ : K) + (1 : K)) * ((v₂ : K) + (1 : K)) * s * c₁ * c₁ * c₁ * c₁ * (((9 : K) * s) - (2 : K)) * (((9 : K) * s) - (2 : K)) * (((9 : K) * s) - (2 : K))))]⟩,
       ⟨2, 2, [(((-(2 : K) * c₁)) / ((3 : K) * c₂)), ((((6 : K) * (v₂ : K) * c₁ * c₁ + (16 : K) * (v₃ : K) * c₁ * c₁ + (6 : K) * c₁ * c₁)) / ((9 : K) * c₂))]⟩,
       ⟨2, 3, [(((-(9 : K) * c₁)) / ((2 : K) * c₂)), ((((6 : K) * (v₃ : K) * c₁ * c₁)) / (c₂))]⟩,
       ⟨2, 0, [(((-(12 : K) * c₂)) / (((v₂ : K) + (1 : K)) * c₁ * c₁ * c₁ * (((9 : K) * s) - (2 : K)))), ((((126 : K) * (v₂ : K) * c₂ * s - (28 : K) * (v₂ : K) * c₂ + (81 : K) * (v₃ : K) * c₂ * s * s - (90 : K) * (v₃ : K) * c₂ * s + (16 : K) * (v₃ : K) * c₂ + (72 : K) * c₂ * s)) / (((v₂ : K) + (1 : K)) * c₁ * c₁ * (((9 : K) * s) - (2 : K)) * (((9 : K) * s) - (2 : K))))]⟩,
       ⟨2, -1, [(((-(72 : K))) / (((v₂ : K) + (1 : K)) * s * c₁ * c₁ * c₁ * (((9 : K) * s) - (2 : K)))), ((((756 : K) * (v₂ : K) * s - (168 : K) * (v₂ : K) + (486 : K) * (v₃ : K) * s * s - (540 : K) * (v₃ : K) * s + (96 : K) * (v₃ : K) + (1134 : K) * s * s + (180 : K) * s)) / (((v₂ : K) + (1 : K)) * s * c₁ * c₁ * (((9 : K) * s) - (2 : K)) * (((9 : K) * s) - (2 : K))))]⟩,
       ⟨2, -1, [(((36 : K)) / (((v₂ : K) + (1 : K)) * c₂ * c₁ * c₁ * (((9 : K) * s) - (2 : K)))), (((-(378 : K) * (v₂ : K) * s + (84 : K) * (v₂ : K) - (243 : K) * (v₃ : K) * s * s + (270 : K) * (v₃ : K) * s - (48 : K) * (v₃ : K) - (378 : K) * s + (36 : K))) / (((v₂ : K) + (1 : K)) * c₁ * c₂ * (((9 : K) * s) - (2 : K)) * (((9 : K) * s) - (2 : K))))]⟩,
       ⟨2, -2, [(((36 : K)) / (((v₂ : K) + (1 : K)) * c₂ * s * c₁ * c₁ * (((9 : K) * s) - (2 : K)))), (((-(378 : K) * (v₂ : K) * s + (84 : K) * (v₂ : K) - (243 : K) * (v₃ : K) * s * s + (270 : K) * (v₃ : K) * s - (48 : K) * (v₃ : K) - (324 : K) * s * s - (360 : K) * s + (48 : K))) / (((v₂ : K) + (1 : K)) * c₁ * c₂ * s * (((9 : K) * s) - (2 : K)) * (((9 : K) * s) - (2 : K))))]⟩,
       ⟨2, 1, [(((c₁ * c₁)) / (c₂ * c₂)), (((-(7 : K) * (v₃ : K) * c₁ * c₁ * c₁)) / ((6 : K) * c₂ * c₂))]⟩,
       ⟨2, -1, [(((-(864 : K) * c₂)) / (((v₂ : K) + (1 : K)) * ((v₂ : K) + (1 : K)) * s * c₁ * c₁ * c₁ * c₁ * c₁ * (((9 : K) * s) - (2 : K)) * (((9 : K) * s) - (2 : K)))), ((((18144 : K) * (v₂ : K) * c₂ * s - (4032 : K) * (v₂ : K) * c₂ + (11664 : K) * (v₃ : K) * c₂ * s * s - (12960 : K) * (v₃ : K) * c₂ * s + (2304 : K) * (v₃ : K) * c₂ + (10368 : K) * c₂ * s)) / (((v₂ : K) + (1 : K)) * ((v₂ : K) + (1 : K)) * s * c₁ * c₁ * c₁ * c₁ * (((9 : K) * s) - (2 : K)) * (((9 : K) * s) - (2 : K)) * (((9 : K) * s) - (2 : K))))]⟩,
       ⟨2, 0, [(((72 : K)) / (((v₂ : K) + (1 : K)) * s * c₂ * c₂ * (((9 : K) * s) - (2 : K)))), (((-(756 : K) * (v₂ : K) * c₁ * s + (168 : K) * (v₂ : K) * c₁ - (486 : K) * (v₃ : K) * c₁ * s * s - (216 : K) * (v₃ : K) * c₁ * s + (72 : K) * (v₃ : K) * c₁ - (432 : K) * c₁ * s)) / (((v₂ : K) + (1 : K)) * s * c₂ * c₂ * (((9 : K) * s) - (2 : K)) * (((9 : K) * s) - (2 : K))))]⟩,
       ⟨2, 1, [(((12 : K)) / (((v₂ : K) + (1 : K)) * c₂ * (((9 : K) * s) - (2 : K)))), (((-(126 : K) * (v₂ : K) * c₁ * s + (28 : K) * (v₂ : K) * c₁ - (81 : K) * (v₃ : K) * c₁ * s * s - (36 : K) * (v₃ : K) * c₁ * s + (12 : K) * (v₃ : K) * c₁ - (72 : K) * c₁ * s)) / (((v₂ : K) + (1 : K)) * c₂ * (((9 : K) * s) - (2 : K)) * (((9 : K) * s) - (2 : K))))]⟩,
       ⟨2, 2, [(((-(24 : K))) / (((v₂ : K) + (1 : K)) * c₁ * (((9 : K) * s) - (2 : K)))), ((((252 : K) * (v₂ : K) * s - (56 : K) * (v₂ : K) + (162 : K) * (v₃ : K) * s * s + (72 : K) * (v₃ : K) * s - (24 : K) * (v₃ : K) + (144 : K) * s)) / (((v₂ : K) + (1 : K)) * (((9 : K) * s) - (2 : K)) * (((9 : K) * s) - (2 : K))))]⟩,
       ⟨2, 1, [(((24 : K)) / (((v₂ : K) + (1 : K)) * c₁ * s * (((9 : K) * s) - (2 : K)))), (((-(252 : K) * (v₂ : K) * s + (56 : K) * (v₂ : K) - (162 : K) * (v₃ : K) * s * s - (72 : K) * (v₃ : K) * s + (24 : K) * (v₃ : K) + (216 : K) * s * s - (192 : K) * s)) / (((v₂ : K) + (1 : K)) * s * (((9 : K) * s) - (2 : K)) * (((9 : K) * s) - (2 : K))))]⟩,
       ⟨2, 0, [(((-(864 : K))) / (((v₂ : K) + (1 : K)) * ((v₂ : K) + (1 : K)) * c₂ * s * c₁ * c₁ * c₁ * (((9 : K) * s) - (2 : K)) * (((9 : K) * s) - (2 : K)))), ((((18144 : K) * (v₂ : K) * s - (4032 : K) * (v₂ : K) + (11664 : K) * (v₃ : K) * s * s - (3888 : K) * (v₃ : K) * s + (288 : K) * (v₃ : K) + (10368 : K) * s)) / (((v₂ : K) + (1 : K)) * ((v₂ : K) + (1 : K)) * c₂ * s * c₁ * c₁ * (((9 : K) * s) - (2 : K)) * (((9 : K) * s) - (2 : K)) * (((9 : K) * s) - (2 : K))))]⟩,
       ⟨2, 0, [((((12 : K) * c₂)) / (((v₂ : K) + (1 : K)) * c₁ * c₁ * (((9 : K) * s) - (2 : K)))), (((-(126 : K) * (v₂ : K) * c₂ * s + (28 : K) * (v₂ : K) * c₂ - (81 : K) * (v₃ : K) * c₂ * s * s + (90 : K) * (v₃ : K) * c₂ * s - (16 : K) * (v₃ : K) * c₂ - (72 : K) * c₂ * s)) / (((v₂ : K) + (1 : K)) * c₁ * (((9 : K) * s) - (2 : K)) * (((9 : K) * s) - (2 : K))))]⟩,
       ⟨2, -1, [(((72 : K)) / (((v₂ : K) + (1 : K)) * s * c₁ * c₁ * (((9 : K) * s) - (2 : K)))), (((-(756 : K) * (v₂ : K) * s + (168 : K) * (v₂ : K) - (486 : K) * (v₃ : K) * s * s + (540 : K) * (v₃ : K) * s - (96 : K) * (v₃ : K) - (432 : K) * s)) / (((v₂ : K) + (1 : K)) * c₁ * s * (((9 : K) * s) - (2 : K)) * (((9 : K) * s) - (2 : K))))]⟩,
       ⟨2, 1, [((((9 : K) * (v₂ : K) * c₁ * c₁ * c₂ * s - (2 : K) * (v₂ : K) * c₁ * c₁ * c₂ + (9 : K) * c₁ * c₁ * c₂ * s - (2 : K) * c₁ * c₁ * c₂)) / ((36 : K))), ((((126 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂ * s - (28 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂ + (81 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₂ * s * s - (90 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₂ * s + (16 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₂ + (108 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂ * s * s + (174 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂ * s - (28 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₂ + (81 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₂ * s * s - (90 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₂ * s + (16 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₂ + (108 : K) * c₁ * c₁ * c₁ * c₂ * s * s + (48 : K) * c₁ * c₁ * c₁ * c₂ * s)) / ((432 : K)))]⟩,
       ⟨2, 3, [((((9 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s * s - (2 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s + (9 : K) * c₁ * c₁ * c₁ * c₁ * s * s - (2 : K) * c₁ * c₁ * c₁ * c₁ * s)) / ((36 : K) * c₂)), ((((126 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (28 : K) * (v₂ : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s + (81 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s - (216 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s + (44 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s + (198 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s - (28 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s + (81 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s * s - (216 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s + (44 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s + (72 : K) * c₁ * c₁ * c₁ * c₁ * c₁ * s * s)) / ((432 : K) * c₂))]⟩,
       ⟨2, 0, [(1 : K), (((-(7 : K) * c₁ * s)) / ((4 : K)))]⟩,
       ⟨2, 0, [(1 : K), ((((2 : K) * c₁ * s - c₁)) / ((2 : K)))]⟩,
       ⟨2, 0, [(1 : K), (((-(3 : K) * c₁ * s - (2 : K) * c₁)) / ((3 : K)))]⟩,
       ⟨2, 0, [c₁, ((((7 : K) * c₁ * c₁ * s)) / ((4 : K)))]⟩,
       ⟨1, 0, [c₂]⟩,
       ⟨1, 0, [(1 : K)]⟩,
       ⟨1, 0, [c₁]⟩,
       ⟨1, 0, [c₂]⟩,
       ⟨2, 0, [(1 : K), ((((2 : K) * (v₃ : K) * c₁ * s - (v₃ : K) * c₁)) / ((2 : K)))]⟩,
       ⟨1, 0, [c₁]⟩,
       ⟨1, 0, [c₂]⟩,
       ⟨2, 0, [(1 : K), (((-(3 : K) * (v₃ : K) * c₁ * s - (2 : K) * (v₃ : K) * c₁)) / ((3 : K)))]⟩,
       ⟨2, -1, [(((-(72 : K))) / (((v₂ : K) + (1 : K)) * s * c₁ * c₁ * (((9 : K) * s) - (2 : K)))), ((((756 : K) * (v₂ : K) * s - (168 : K) * (v₂ : K) + (486 : K) * (v₃ : K) * s * s - (540 : K) * (v₃ : K) * s + (96 : K) * (v₃ : K) + (432 : K) * s)) / (((v₂ : K) + (1 : K)) * c₁ * s * (((9 : K) * s) - (2 : K)) * (((9 : K) * s) - (2 : K))))]⟩,
       ⟨1, -1, [(((-(72 : K) * c₂)) / (((v₂ : K) + (1 : K)) * s * c₁ * c₁ * c₁ * (((9 : K) * s) - (2 : K))))]⟩,
       ⟨1, -2, [((((5184 : K) * c₂)) / (((v₂ : K) + (1 : K)) * ((v₂ : K) + (1 : K)) * s * s * c₁ * c₁ * c₁ * c₁ * c₁ * (((9 : K) * s) - (2 : K)) * (((9 : K) * s) - (2 : K))))]⟩,
       ⟨1, -1, [(((36 : K)) / (((v₂ : K) + (1 : K)) * c₁ * c₂ * (((9 : K) * s) - (2 : K))))]⟩,
       ⟨2, 0, [(1 : K)]⟩,
       ⟨2, 1, [(((c₁ * c₁)) / (c₂ * c₂)), (((-(6 : K) * (v₃ : K) * c₁ * c₁ * c₁ * s - (11 : K) * (v₃ : K) * c₁ * c₁ * c₁)) / ((6 : K) * c₂ * c₂))]⟩,
       ⟨1, -1, [(((36 : K)) / (((v₂ : K) + (1 : K)) * s * c₂ * c₂ * (((9 : K) * s) - (2 : K))))]⟩,
       ⟨2, 1, [(((c₁ * c₁)) / (c₂ * c₂)), (((-(7 : K) * (v₃ : K) * c₁ * c₁ * c₁)) / ((6 : K) * c₂ * c₂))]⟩,
       ⟨1, 0, [((((36 : K) * c₁)) / (((v₂ : K) + (1 : K)) * c₂ * c₂ * c₂ * (((9 : K) * s) - (2 : K))))]⟩,
       ⟨1, -1, [(((2592 : K)) / (((v₂ : K) + (1 : K)) * ((v₂ : K) + (1 : K)) * c₁ * s * c₂ * c₂ * c₂ * (((9 : K) * s) - (2 : K)) * (((9 : K) * s) - (2 : K))))]⟩,
       ⟨1, -1, [(((2592 : K)) / (((v₂ : K) + (1 : K)) * ((v₂ : K) + (1 : K)) * c₁ * s * c₂ * c₂ * c₂ * (((9 : K) * s) - (2 : K)) * (((9 : K) * s) - (2 : K))))]⟩,
       ⟨1, -1, [(((2592 : K)) / (((v₂ : K) + (1 : K)) * ((v₂ : K) + (1 : K)) * c₁ * s * c₂ * c₂ * c₂ * (((9 : K) * s) - (2 : K)) * (((9 : K) * s) - (2 : K))))]⟩,
       ⟨1, 1, [(((-(144 : K) * (v₃ : K) * c₁ * s - (12 : K) * (v₃ : K) * c₁)) / (((v₂ : K) + (1 : K)) * s * c₂ * c₂ * (((9 : K) * s) - (2 : K))))]⟩,
       ⟨1, 1, [(((-(144 : K) * (v₃ : K) * c₁ * s - (12 : K) * (v₃ : K) * c₁)) / (((v₂ : K) + (1 : K)) * s * c₂ * c₂ * (((9 : K) * s) - (2 : K))))]⟩,
       ⟨1, 0, [(-(1 : K))]⟩,
       ⟨1, 0, [(-(1 : K))]⟩,
       ⟨1, 2, [((((108 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₂ * s * s - (15 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₂ * s - (2 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₂ + (108 : K) * (v₃ : K) * c₁ * c₁ * c₂ * s * s - (15 : K) * (v₃ : K) * c₁ * c₁ * c₂ * s - (2 : K) * (v₃ : K) * c₁ * c₁ * c₂)) / ((216 : K)))]⟩,
       ⟨1, 0, [(-(1 : K))]⟩,
       ⟨1, 0, [(-(1 : K))]⟩,
       ⟨1, -2, [(((216 : K)) / (((v₂ : K) + (1 : K)) * c₂ * (v₃ : K) * c₁ * c₁ * (((9 : K) * s) - (2 : K)) * (((12 : K) * s) + (1 : K))))]⟩,
       ⟨⟨1, 0, [((((12 : K) * c₂)) / (((v₂ : K) + (1 : K)) * c₁ * c₁ * c₁ * (((9 : K) * s) - (2 : K))))]⟩, ⟨1, 0, [(((-(12 : K) * c₂)) / (((v₂ : K) + (1 : K)) * c₁ * c₁ * (((9 : K) * s) - (2 : K))))]⟩, ⟨1, -1, [(((72 : K)) / (((v₂ : K) + (1 : K)) * s * c₁ * c₁ * c₁ * (((9 : K) * s) - (2 : K))))]⟩, ⟨1, -1, [(((-(72 : K))) / (((v₂ : K) + (1 : K)) * s * c₁ * c₁ * (((9 : K) * s) - (2 : K))))]⟩⟩,
       ⟨⟨1, 0, [(-(1 : K))]⟩, ⟨1, -1, [(((-(6 : K))) / ((v₃ : K) * (((12 : K) * s) + (1 : K))))]⟩, ⟨1, -1, [(((36 : K)) / (((v₂ : K) + (1 : K)) * c₂ * c₁ * c₁ * (((9 : K) * s) - (2 : K))))]⟩, ⟨1, -2, [(((216 : K)) / (((v₂ : K) + (1 : K)) * c₂ * (v₃ : K) * c₁ * c₁ * (((9 : K) * s) - (2 : K)) * (((12 : K) * s) + (1 : K))))]⟩⟩,
       ⟨⟨1, 0, [(-(1 : K))]⟩, ⟨1, 3, [(((-(9 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s * s + (2 : K) * (v₂ : K) * c₁ * c₁ * c₁ * c₁ * s - (9 : K) * c₁ * c₁ * c₁ * c₁ * s * s + (2 : K) * c₁ * c₁ * c₁ * c₁ * s)) / ((36 : K) * c₂))]⟩, ⟨1, 0, [((((12 : K) * (v₃ : K) * s + (v₃ : K))) / ((6 : K) * s))]⟩, ⟨1, 3, [((((108 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s * s - (15 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s - (2 : K) * (v₂ : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ + (108 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s * s - (15 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁ * s - (2 : K) * (v₃ : K) * c₁ * c₁ * c₁ * c₁)) / ((216 : K) * c₂))]⟩⟩⟩ := by
  dsimp (config := { zeta := true, beta := true, iota := true, proj := true }) only [B1StepStgCond]
  subst hv1
  try generalize h__d3 : (((12 : K) * s) + (1 : K)) = d__3 at *
  try generalize h__d4 : (((9 : K) * s) - (2 : K)) = d__4 at *
  try generalize h__d1 : ((v₂ : K) + (1 : K)) = d__1 at *
  refine ⟨⟨by b1_om, by b1_om, by b1_om, by b1_om, by b1_om, by b1_om,
      by b1_om, by b1_om, by b1_om, by b1_om, by b1_om, by b1_om, by b1_om, by b1_om,
      by b1_om, by b1_om, by b1_om, by b1_om⟩,
     ⟨by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero ((by norm_num : (-72 : K) ≠ 0)) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hv_nz1) hs) hc1) hc1) hc1) hs_nz2))⟩, by b1_jp,
      (by b1_om), by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero ((by norm_num : (36 : K) ≠ 0)) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hv_nz1) hc2) hs) hc1) hc1) hs_nz2))⟩, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp,
      (by b1_om), by b1_jp,
      (by b1_om), by b1_jp,
      ⟨by b1_om, by b1_om, by b1_om, by b1_nz_goal (div_ne_zero ((by norm_num : (24 : K) ≠ 0)) (mul_ne_zero (mul_ne_zero (mul_ne_zero (hv_nz1) hc1) hs) hs_nz2))⟩, by b1_jp,
      (by b1_om), by b1_jp⟩,
     ⟨⟨by b1_om, by b1_nz_goal (div_ne_zero ((by norm_num : (-864 : K) ≠ 0)) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hv_nz1) hv_nz1) hc2) hs) hc1) hc1) hc1) hs_nz2) hs_nz2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero ((by norm_num : (-864 : K) ≠ 0)) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hv_nz1) hv_nz1) hc2) hs) hc1) hc1) hc1) hs_nz2) hs_nz2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero ((by norm_num : (-864 : K) ≠ 0)) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hv_nz1) hv_nz1) hc2) hs) hc1) hc1) hc1) hs_nz2) hs_nz2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero ((by norm_num : (-864 : K) ≠ 0)) hc2) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hv_nz1) hv_nz1) hs) hc1) hc1) hc1) hc1) hc1) hs_nz2) hs_nz2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero ((by norm_num : (-864 : K) ≠ 0)) hc2) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hv_nz1) hv_nz1) hs) hc1) hc1) hc1) hc1) hc1) hs_nz2) hs_nz2)), by b1_om, by b1_om, by b1_eq⟩,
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
      ⟨by b1_om, by b1_om, by b1_om, by b1_zto, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-12 : K) ≠ 0)) hc1) hv_nz2) hs_nz1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hv_nz1) hs) hc2) hc2) hs_nz2))⟩, by b1_jp,
      (by b1_om), by b1_jp⟩,
     ⟨⟨by b1_om, by b1_nz_goal (div_ne_zero ((by norm_num : (-2592 : K) ≠ 0)) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hv_nz1) hv_nz1) hc1) hs) hc2) hc2) hc2) hs_nz2) hs_nz2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero ((by norm_num : (-2592 : K) ≠ 0)) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hv_nz1) hv_nz1) hc1) hs) hc2) hc2) hc2) hs_nz2) hs_nz2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero ((by norm_num : (-2592 : K) ≠ 0)) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hv_nz1) hv_nz1) hc1) hs) hc2) hc2) hc2) hs_nz2) hs_nz2)), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (by norm_num : (-1 : K) ≠ 0), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (by norm_num : (-1 : K) ≠ 0), by b1_om, by b1_om, by b1_eq⟩,
      ⟨by b1_om, by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hv_nz1) hc2) hv_nz2) hc1) hc1) hs_nz2) hs_nz1) ((by norm_num : (216 : K) ≠ 0))), by b1_om, by b1_om, by b1_eq⟩,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp,
      by b1_jp, by b1_jp, by b1_jp, by b1_jp⟩⟩

set_option maxHeartbeats 6000000 in
theorem classB1_cHD1_gt2_norm {K : Type u} [Field K] [CharZero K]
    {F₀ F₁ F₂ F₃ : RatFunc K} {v₁ v₂ v₃ : ℤ} {c₁ c₂ : K}
    (hc1 : c₁ ≠ 0) (hc2 : c₂ ≠ 0)
    (hF₀ : HasOrdVal F₀ 0 1) (hF₁ : HasOrdVal F₁ v₁ c₁)
    (hF₂ : HasOrdVal F₂ v₂ c₂) (hF₃ : HasOrdVal F₃ v₃ 1)
    (hv1 : v₁ = -1) (hv2 : 0 ≤ v₂) (hlo : 2 * v₂ + 2 < v₃) :
    B1NormGoal F₀ F₁ F₂ F₃ := by
  rw [hv1] at hF₁
  have hv_nz1 : ((v₂ : K) + (1 : K)) ≠ 0 := by
    have heq : ((v₂ : K) + (1 : K)) = (((v₂ + (1 : ℤ)) : ℤ) : K) := by push_cast; ring
    rw [heq]; exact Int.cast_ne_zero.mpr (by b1_om)
  have hv_nz2 : (v₃ : K) ≠ 0 := by
    have heq : (v₃ : K) = ((v₃ : ℤ) : K) := rfl
    rw [heq]; exact Int.cast_ne_zero.mpr (by b1_om)
  let sP0 : Polynomial K := polyOfList [(1 : K), (12 : K)]
  let sP1 : Polynomial K := polyOfList [(-2 : K), (9 : K)]
  obtain ⟨s, hs, hs_all⟩ := exists_ne_zero_eval_ne_zero [sP0, sP1] (by
    intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · exact poly_ne_zero_of_coeff 0 (by rw [polyOfList_coeff]; dsimp [listCoeff, List.getD]; exact (by norm_num : (1 : K) ≠ 0))
    · exact poly_ne_zero_of_coeff 0 (by rw [polyOfList_coeff]; dsimp [listCoeff, List.getD]; exact (by norm_num : (-2 : K) ≠ 0))
  )
  have hs_nz1 : (((12 : K) * s) + (1 : K)) ≠ 0 := by
    have hev := hs_all sP0 (by simp)
    convert hev using 1; simp only [sP0, polyOfList, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_zero]; ring
  have hs_nz2 : (((9 : K) * s) - (2 : K)) ≠ 0 := by
    have hev := hs_all sP1 (by simp)
    convert hev using 1; simp only [sP1, polyOfList, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_zero]; ring
  have hcM0 := cHD1_gt2_M0_cond v₁ v₂ v₃ hc1 hc2 hs hv1 hv2 hlo hv_nz1 hv_nz2 hs_nz1 hs_nz2
  have hM0 := mkB1CurveBlockD_xtK hF₀ hF₁ hF₂ hF₃ 5 (by b1_om) (-v₂) (-v₁ - 1) 1 (by b1_om) 0 1
    (C_k := (((1 : K)) / (c₂))) (A_k := s) (div_ne_zero ((by norm_num : (1 : K) ≠ 0)) (hc2)) hs (.XE (.TE 0)) (.XL) hcM0.1 hcM0.2.1
    (-v₂ - 1) (-v₁ - 1) _ _ (by b1_om) (by b1_om) hcM0.2.2.1 hcM0.2.2.2
  have hcM1 := cHD1_gt2_M1_cond v₁ v₂ v₃ hc1 hc2 hs hv1 hv2 hlo hv_nz1 hv_nz2 hs_nz1 hs_nz2
  have hM1 := mkB1CurveBlockD_xtK hF₀ hF₁ hF₂ hF₃ 5 (by b1_om) (-v₂) (-v₁ - 1) 1 (by b1_om) 0 1
    (C_k := (((2 : K)) / (c₂))) (A_k := (1 : K)) (div_ne_zero ((by norm_num : (2 : K) ≠ 0)) (hc2)) (by norm_num : (1 : K) ≠ 0) (.XE (.TE 0)) (.XL) hcM1.1 hcM1.2.1
    (-v₂ - 1) (-v₁ - 1) _ _ (by b1_om) (by b1_om) hcM1.2.2.1 hcM1.2.2.2
  have hcM2 := cHD1_gt2_M2_cond v₁ v₂ v₃ hc1 hc2 hs hv1 hv2 hlo hv_nz1 hv_nz2 hs_nz1 hs_nz2
  have hM2 := mkB1CurveBlockD_xtK hF₀ hF₁ hF₂ hF₃ 5 (by b1_om) (-v₂) (-v₁ - 1) 1 (by b1_om) 0 1
    (C_k := (((1 : K)) / (c₂))) (A_k := (2 : K)) (div_ne_zero ((by norm_num : (1 : K) ≠ 0)) (hc2)) (by norm_num : (2 : K) ≠ 0) (.XE (.TE 0)) (.XL) hcM2.1 hcM2.2.1
    (-v₂ - 1) (-v₁ - 1) _ _ (by b1_om) (by b1_om) hcM2.2.2.1 hcM2.2.2.2
  have hcM3 := cHD1_gt2_M3_cond v₁ v₂ v₃ hc1 hc2 hs hv1 hv2 hlo hv_nz1 hv_nz2 hs_nz1 hs_nz2
  have hM3 := mkB1CurveBlockD_xtK hF₀ hF₁ hF₂ hF₃ 5 (by b1_om) (-v₂) (-v₁ - 1) 1 (by b1_om) 0 1
    (C_k := (((3 : K)) / (c₂))) (A_k := (1 : K)) (div_ne_zero ((by norm_num : (3 : K) ≠ 0)) (hc2)) (by norm_num : (1 : K) ≠ 0) (.XE (.TE 0)) (.XL) hcM3.1 hcM3.2.1
    (-v₂ - 1) (-v₁ - 1) _ _ (by b1_om) (by b1_om) hcM3.2.2.1 hcM3.2.2.2
  have hcM4 := cHD1_gt2_M4_cond v₁ v₂ v₃ hc1 hc2 hs hv1 hv2 hlo hv_nz1 hv_nz2 hs_nz1 hs_nz2
  have hM4 := mkB1CurveBlockD_xtK hF₀ hF₁ hF₂ hF₃ 5 (by b1_om) (-v₂) (-v₁ - 1) 1 (by b1_om) 0 1
    (C_k := (((1 : K)) / (c₂))) (A_k := (3 : K)) (div_ne_zero ((by norm_num : (1 : K) ≠ 0)) (hc2)) (by norm_num : (3 : K) ≠ 0) (.XE (.TE 0)) (.XL) hcM4.1 hcM4.2.1
    (-v₂ - 1) (-v₁ - 1) _ _ (by b1_om) (by b1_om) hcM4.2.2.1 hcM4.2.2.2
  have hcM5 := cHD1_gt2_M5_cond v₁ v₂ v₃ hc1 hc2 hs hv1 hv2 hlo hv_nz1 hv_nz2 hs_nz1 hs_nz2
  have hM5 := mkB1CurveBlockD_xtK hF₀ hF₁ hF₂ hF₃ 5 (by b1_om) (-v₂) (-v₁ - 1) 1 (by b1_om) 0 1
    (C_k := (((2 : K)) / (c₂))) (A_k := (3 : K)) (div_ne_zero ((by norm_num : (2 : K) ≠ 0)) (hc2)) (by norm_num : (3 : K) ≠ 0) (.XE (.TE 0)) (.XL) hcM5.1 hcM5.2.1
    (-v₂ - 1) (-v₁ - 1) _ _ (by b1_om) (by b1_om) hcM5.2.2.1 hcM5.2.2.2
  have hL0 := b1_step_ord_xt_staged hF₀ hF₁ hF₂ hF₃ hM0.2.2 hM1.2.2 hM2.2.2 _ _ _ _ _ (cHD1_gt2_L0_cond v₁ v₂ v₃ hc1 hc2 hs hv1 hv2 hlo hv_nz1 hv_nz2 hs_nz1 hs_nz2)
  have hL1 := b1_step_ord_xt_staged hF₀ hF₁ hF₂ hF₃ hL0.2.1 hM3.2.2 hM4.2.2 _ _ _ _ _ (cHD1_gt2_L1_cond v₁ v₂ v₃ hc1 hc2 hs hv1 hv2 hlo hv_nz1 hv_nz2 hs_nz1 hs_nz2)
  have hL2 := b1_step_ord_xt_staged hF₀ hF₁ hF₂ hF₃ hL0.2.2.1 hL1.2.2.1 hM5.2.2 _ _ _ _ _ (cHD1_gt2_L2_cond v₁ v₂ v₃ hc1 hc2 hs hv1 hv2 hlo hv_nz1 hv_nz2 hs_nz1 hs_nz2)
  have hL3 := b1_step_ord_xt_staged hF₀ hF₁ hF₂ hF₃ hL0.2.2.2 hL1.2.2.2 hL2.2.2.2 _ _ _ _ _ (cHD1_gt2_L3_cond v₁ v₂ v₃ hc1 hc2 hs hv1 hv2 hlo hv_nz1 hv_nz2 hs_nz1 hs_nz2)
  have hR0 := b1_step_ord_xt_staged hF₀ hF₁ hF₂ hF₃ hM2.2.2 hM4.2.2 hM5.2.2 _ _ _ _ _ (cHD1_gt2_R0_cond v₁ v₂ v₃ hc1 hc2 hs hv1 hv2 hlo hv_nz1 hv_nz2 hs_nz1 hs_nz2)
  have hR1 := b1_step_ord_xt_staged hF₀ hF₁ hF₂ hF₃ hM1.2.2 hM3.2.2 hR0.2.2.2 _ _ _ _ _ (cHD1_gt2_R1_cond v₁ v₂ v₃ hc1 hc2 hs hv1 hv2 hlo hv_nz1 hv_nz2 hs_nz1 hs_nz2)
  have hR2 := b1_step_ord_xt_staged hF₀ hF₁ hF₂ hF₃ hM0.2.2 hR1.2.2.1 hR0.2.2.1 _ _ _ _ _ (cHD1_gt2_R2_cond v₁ v₂ v₃ hc1 hc2 hs hv1 hv2 hlo hv_nz1 hv_nz2 hs_nz1 hs_nz2)
  have hR3 := b1_step_ord_xt_staged hF₀ hF₁ hF₂ hF₃ hR2.2.1 hR1.2.1 hR0.2.1 _ _ _ _ _ (cHD1_gt2_R3_cond v₁ v₂ v₃ hc1 hc2 hs hv1 hv2 hlo hv_nz1 hv_nz2 hs_nz1 hs_nz2)
  refine finish_xt_chamber ⟨hM0.1, hM0.2.1⟩ ⟨hM1.1, hM1.2.1⟩ ⟨hM2.1, hM2.2.1⟩
    ⟨hM3.1, hM3.2.1⟩ ⟨hM4.1, hM4.2.1⟩ ⟨hM5.1, hM5.2.1⟩
    hL0.1 hL1.1 hL2.1 hL3.1 hR0.1 hR1.1 hR2.1 hR3.1 1 1 0 ?_
  simp only [leftPath, rightPath, step₁₂₃, step₁₂₄, step₁₃₄, step₂₃₄, onTriple, readTriple,
    Function.update_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Fin.isValue, Fin.reduceEq, ↓reduceIte]
  exact pgl2_of_ord_neK hL2.2.1 hR3.2.2.1 1 0 (by dsimp; omega)

end IntegrableSystems.Simplex.ThreeFold.ClassB1GenDH2a
