module

public import IntegrableSystems.Simplex.ThreeFold.ClassB1Line1Base
public import IntegrableSystems.Simplex.ThreeFold.ClassB1Line1PaS1
public import IntegrableSystems.Simplex.ThreeFold.ClassB1Line1PaS2
public import IntegrableSystems.Simplex.ThreeFold.ClassB1Line1PaS3

@[expose] public section

namespace IntegrableSystems.Simplex.ThreeFold.ClassB1Line1Pa

open Matrix Polynomial GroupTetrahedronMaps RefactorizationPrinciple TrackT.LaxEmbeddingBridge GaugeClass
open IntegrableSystems.Simplex.ThreeFold
open IntegrableSystems.Simplex.ThreeFold.ClassB1Arb
open IntegrableSystems.Simplex.ThreeFold.ClassB1Jet
open IntegrableSystems.Simplex.ThreeFold.ClassB1OrdXT
open IntegrableSystems.Simplex.ThreeFold.ClassB1Staged
open IntegrableSystems.Simplex.ThreeFold.ClassB1Line1Base
open IntegrableSystems.Simplex.ThreeFold.ClassB1Line1PaS1
open IntegrableSystems.Simplex.ThreeFold.ClassB1Line1PaS2
open IntegrableSystems.Simplex.ThreeFold.ClassB1Line1PaS3

universe u

set_option maxRecDepth 8192
set_option maxHeartbeats 8000000

local macro "b1_om0" : tactic => `(tactic| (
  try dsimp only [TSumCondQ, jpMul, jpNeg, jpOne, jpAdd]
  (try simp only [jpPad_p, jpPad_tv, min_add_right', min_add_left', Nat.min_self,
    Nat.reduceAdd, Nat.reduceSub, Nat.reduceLeDiff, ↓reduceIte,
    Int.reduceSub, Int.reduceAdd, Int.reduceNeg, Int.reduceMul, Int.reduceToNat, Int.toNat_zero, Int.toNat_one,
    Nat.cast_zero, add_zero, zero_add, mul_zero, zero_mul])
  first | done | omega))

local macro "b1_om" : tactic => `(tactic| (
  (try simp (discharger := b1_om0) only [jpAdd_TL_jpPad, jpAdd_TR_jpPad])
  b1_om0))

local macro "b1_reduce" : tactic => `(tactic| (
  (try simp (discharger := b1_om0) only [jpAdd_TL_jpPad, jpAdd_TR_jpPad])
  (try simp only [jpMul, jpNeg, jpOne, jpAdd, jpPad_mk, jpPad_p, jpPad_tv, min_add_right', min_add_left', Nat.min_self])
  (try simp (discharger := b1_om0) only [take_listAdd_listShift_right, take_listAdd_listShift_left, toNat_eq_zero, toNat_eq_one, toNat_eq_two])
  simp only [
    listEqTo, listZeroTo, listCoeff, listMulTrunc, listAdd, listNeg, listShift, listScale,
    listZpow, listZpowAux, listPowTrunc, listPad, jpMul, jpNeg, jpOne, jpAdd, jpPad_mk, jpPad_p, jpPad_tv,
    min_add_right', min_add_left', Nat.min_self,
    List.getD_cons_zero, List.getD_cons_succ, List.getD_nil,
    List.take, List.drop, List.map, List.tail,
    Nat.min_def, Nat.reduceAdd, Nat.reduceSub, Nat.reduceLeDiff, Nat.reduceEqDiff, ↓reduceIte,
    Int.reduceSub, Int.reduceNeg, Int.reduceAdd, Int.reduceMul, Int.reduceToNat, Int.toNat_zero, Int.toNat_one,
    Nat.cast_zero, add_zero, zero_add, mul_zero, zero_mul,
    zchoose_zero, zchoose_one, zchoose_two, zchoose_three]))

local macro "b1_alg" : tactic => `(tactic| (
  (try push_cast)
  first
    | ring1
    | (field_simp <;> ring1)
    | field (disch := first | field_simp_discharge | grind)))

local macro "b1_eq" : tactic => `(tactic| (
  b1_reduce
  (try simp only [and_true, true_and])
  all_goals (try refine ⟨?_, ?_⟩)
  all_goals (try refine ⟨?_, ?_⟩)
  all_goals (first | exact trivial | b1_alg)))

local macro "b1_zto" : tactic => `(tactic| (
  b1_reduce
  (try simp only [and_true, true_and])
  all_goals (try refine ⟨?_, ?_⟩)
  all_goals (try refine ⟨?_, ?_⟩)
  all_goals (first | exact trivial | b1_alg)))

local macro "b1_jp" : tactic => `(tactic| (
  refine ⟨by b1_om, by b1_om, ?_⟩
  b1_eq))

local macro "b1_ev" : tactic => `(tactic| (
  refine ⟨by b1_om, by b1_om, by b1_om, ⟨_, rfl⟩, by b1_om, by b1_om, ?_⟩
  b1_eq))

local macro "b1_nz_goal" h:term : tactic => `(tactic| (
  have h__ := $h
  b1_reduce
  convert h__ using 1 <;> b1_alg))

private theorem mkPad {K : Type u} [Field K] {M : Matrix (Fin 2) (Fin 2) (RatFunc K)}
    {P Q : Prop} {ga de : ℤ} {c₀ d₀ : K} {jA jB : JetPair K}
    (h : P ∧ Q ∧ BlkHasJP M ⟨jA, jB, ⟨2, ga, [c₀]⟩, ⟨2, de, [d₀]⟩⟩) :
    P ∧ Q ∧ BlkHasJP M ⟨jA, jB, ⟨2, ga, [c₀, (0 : K)]⟩, ⟨2, de, [d₀, (0 : K)]⟩⟩ :=
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1,
   hasJP_cast_q h.2.2.2.2.1 ⟨le_rfl, rfl, rfl, rfl, trivial⟩,
   hasJP_cast_q h.2.2.2.2.2 ⟨le_rfl, rfl, rfl, rfl, trivial⟩⟩

theorem classB1_L1p_ne_norm {K : Type u} [Field K] [CharZero K]
    {F₀ F₁ F₂ F₃ : RatFunc K} {v₁ v₂ v₃ : ℤ} {c₁ c₂ : K}
    (hc1 : c₁ ≠ 0) (hc2 : c₂ ≠ 0)
    (hF₀ : HasOrdVal F₀ 0 1) (hF₁ : HasOrdVal F₁ v₁ c₁)
    (hF₂ : HasOrdVal F₂ v₂ c₂) (hF₃ : HasOrdVal F₃ v₃ 1)
    (hv1 : 1 ≤ v₁) (hv2 : v₂ = v₁) (hv3 : v₃ = 0) (hcne : c₁ ≠ c₂) :
    B1NormGoal F₀ F₁ F₂ F₃ := by
  rw [hv2] at hF₂; rw [hv3] at hF₃
  have hcne_sub : c₁ - c₂ ≠ 0 := sub_ne_zero.mpr hcne
  have hv_nz1 : ((v₁ : K)) ≠ 0 := by
    have heq : ((v₁ : K)) = ((v₁ : ℤ) : K) := rfl
    rw [heq]; exact Int.cast_ne_zero.mpr (by omega)
  let sP1 : Polynomial K := polyOfList [((4 : K) * c₂), ((27 : K) * c₁)]
  let sP2 : Polynomial K := polyOfList [(c₂), (c₁)]
  let sP3 : Polynomial K := polyOfList [((2 : K) * c₂), ((27 : K) * c₁)]
  let sP4 : Polynomial K := polyOfList [(c₂), ((2 : K) * c₁)]
  let sP5 : Polynomial K := polyOfList [((4 : K) * c₂), ((3 : K) * c₁)]
  let sP6 : Polynomial K := polyOfList [(-(c₂)), ((2 : K) * c₁)]
  let sP7 : Polynomial K := polyOfList [(-((2 : K) * c₂)), ((3 : K) * c₁)]
  let sP8 : Polynomial K := polyOfList [((4 : K) * c₂), ((9 : K) * c₁)]
  let sP9 : Polynomial K := polyOfList [((4 : K) * c₂), ((7 : K) * c₁)]
  let sP10 : Polynomial K := polyOfList [(-(c₂)), ((4 : K) * c₁)]
  let sP11 : Polynomial K := polyOfList [(-((2 : K) * c₂)), ((7 : K) * c₁)]
  let sP12 : Polynomial K := polyOfList [((4 : K) * c₂), ((13 : K) * c₁)]
  let sP13 : Polynomial K := polyOfList [(-((64 : K) * (v₁ : K))), (0 : K), ((729 : K) * c₁ ^ 2 + (729 : K) * (v₁ : K) * c₁ ^ 2)]
  obtain ⟨s, hs, hs_all⟩ := exists_ne_zero_eval_ne_zero [sP1, sP2, sP3, sP4, sP5, sP6, sP7, sP8, sP9, sP10, sP11, sP12, sP13] (by
    intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact poly_ne_zero_of_coeff 0 (by rw [polyOfList_coeff]; simp only [listCoeff, List.getD_cons_zero]; convert (mul_ne_zero ((by norm_num : (4 : K) ≠ 0)) (hc2)) using 1)
    · exact poly_ne_zero_of_coeff 0 (by rw [polyOfList_coeff]; simp only [listCoeff, List.getD_cons_zero]; convert (hc2) using 1)
    · exact poly_ne_zero_of_coeff 0 (by rw [polyOfList_coeff]; simp only [listCoeff, List.getD_cons_zero]; convert (mul_ne_zero ((by norm_num : (2 : K) ≠ 0)) (hc2)) using 1)
    · exact poly_ne_zero_of_coeff 0 (by rw [polyOfList_coeff]; simp only [listCoeff, List.getD_cons_zero]; convert (hc2) using 1)
    · exact poly_ne_zero_of_coeff 0 (by rw [polyOfList_coeff]; simp only [listCoeff, List.getD_cons_zero]; convert (mul_ne_zero ((by norm_num : (4 : K) ≠ 0)) (hc2)) using 1)
    · exact poly_ne_zero_of_coeff 0 (by rw [polyOfList_coeff]; simp only [listCoeff, List.getD_cons_zero]; convert (mul_ne_zero ((by norm_num : (-(1 : K)) ≠ 0)) (hc2)) using 1; ring)
    · exact poly_ne_zero_of_coeff 0 (by rw [polyOfList_coeff]; simp only [listCoeff, List.getD_cons_zero]; convert (mul_ne_zero ((by norm_num : (-(2 : K)) ≠ 0)) (hc2)) using 1; ring)
    · exact poly_ne_zero_of_coeff 0 (by rw [polyOfList_coeff]; simp only [listCoeff, List.getD_cons_zero]; convert (mul_ne_zero ((by norm_num : (4 : K) ≠ 0)) (hc2)) using 1)
    · exact poly_ne_zero_of_coeff 0 (by rw [polyOfList_coeff]; simp only [listCoeff, List.getD_cons_zero]; convert (mul_ne_zero ((by norm_num : (4 : K) ≠ 0)) (hc2)) using 1)
    · exact poly_ne_zero_of_coeff 0 (by rw [polyOfList_coeff]; simp only [listCoeff, List.getD_cons_zero]; convert (mul_ne_zero ((by norm_num : (-(1 : K)) ≠ 0)) (hc2)) using 1; ring)
    · exact poly_ne_zero_of_coeff 0 (by rw [polyOfList_coeff]; simp only [listCoeff, List.getD_cons_zero]; convert (mul_ne_zero ((by norm_num : (-(2 : K)) ≠ 0)) (hc2)) using 1; ring)
    · exact poly_ne_zero_of_coeff 0 (by rw [polyOfList_coeff]; simp only [listCoeff, List.getD_cons_zero]; convert (mul_ne_zero ((by norm_num : (4 : K) ≠ 0)) (hc2)) using 1)
    · exact poly_ne_zero_of_coeff 0 (by rw [polyOfList_coeff]; simp only [listCoeff, List.getD_cons_zero]; convert (mul_ne_zero ((by norm_num : (-(64 : K)) ≠ 0)) (hv_nz1)) using 1; ring)
  )
  have hs_nz1 : ((4 : K) * c₂ + (27 : K) * c₁ * s) ≠ 0 := by
    have hev := hs_all sP1 (by simp)
    convert hev using 1; simp only [sP1, polyOfList, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_zero]; ring
  have hs_nz2 : (c₂ + c₁ * s) ≠ 0 := by
    have hev := hs_all sP2 (by simp)
    convert hev using 1; simp only [sP2, polyOfList, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_zero]; ring
  have hs_nz3 : ((2 : K) * c₂ + (27 : K) * c₁ * s) ≠ 0 := by
    have hev := hs_all sP3 (by simp)
    convert hev using 1; simp only [sP3, polyOfList, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_zero]; ring
  have hs_nz4 : (c₂ + (2 : K) * c₁ * s) ≠ 0 := by
    have hev := hs_all sP4 (by simp)
    convert hev using 1; simp only [sP4, polyOfList, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_zero]; ring
  have hs_nz5 : ((4 : K) * c₂ + (3 : K) * c₁ * s) ≠ 0 := by
    have hev := hs_all sP5 (by simp)
    convert hev using 1; simp only [sP5, polyOfList, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_zero]; ring
  have hs_nz6 : (-(c₂) + (2 : K) * c₁ * s) ≠ 0 := by
    have hev := hs_all sP6 (by simp)
    convert hev using 1; simp only [sP6, polyOfList, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_zero]; ring
  have hs_nz7 : (-((2 : K) * c₂) + (3 : K) * c₁ * s) ≠ 0 := by
    have hev := hs_all sP7 (by simp)
    convert hev using 1; simp only [sP7, polyOfList, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_zero]; ring
  have hs_nz8 : ((4 : K) * c₂ + (9 : K) * c₁ * s) ≠ 0 := by
    have hev := hs_all sP8 (by simp)
    convert hev using 1; simp only [sP8, polyOfList, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_zero]; ring
  have hs_nz9 : ((4 : K) * c₂ + (7 : K) * c₁ * s) ≠ 0 := by
    have hev := hs_all sP9 (by simp)
    convert hev using 1; simp only [sP9, polyOfList, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_zero]; ring
  have hs_nz10 : (-(c₂) + (4 : K) * c₁ * s) ≠ 0 := by
    have hev := hs_all sP10 (by simp)
    convert hev using 1; simp only [sP10, polyOfList, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_zero]; ring
  have hs_nz11 : (-((2 : K) * c₂) + (7 : K) * c₁ * s) ≠ 0 := by
    have hev := hs_all sP11 (by simp)
    convert hev using 1; simp only [sP11, polyOfList, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_zero]; ring
  have hs_nz12 : ((4 : K) * c₂ + (13 : K) * c₁ * s) ≠ 0 := by
    have hev := hs_all sP12 (by simp)
    convert hev using 1; simp only [sP12, polyOfList, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_zero]; ring
  have hs_nz13 : (-((64 : K) * (v₁ : K)) + (729 : K) * c₁ ^ 2 * s ^ 2 + (729 : K) * (v₁ : K) * c₁ ^ 2 * s ^ 2) ≠ 0 := by
    have hev := hs_all sP13 (by simp)
    convert hev using 1; simp only [sP13, polyOfList, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_zero]; ring
  have hcM0 := L1p_ne_M0_cond v₁ hc1 hc2 hcne_sub hs hv1 hv_nz1 hs_nz1 hs_nz2 hs_nz3 hs_nz4 hs_nz5 hs_nz6 hs_nz7 hs_nz8 hs_nz9 hs_nz10 hs_nz11 hs_nz12 hs_nz13
  have hM0 := mkPad (mkB1CurveBlockA_jp hF₀ hF₁ hF₂ hF₃ 2 2 (by omega) (by omega) (-2 * v₁) (-2 * v₁ - 1) (div_ne_zero ((by norm_num : (1 : K) ≠ 0)) (hc2)) (div_ne_zero (hc1) (hc2)) .TL (.TE 0) hcM0.1 hcM0.2.1 _ _ hcM0.2.2.1 hcM0.2.2.2 (by b1_om) (by b1_nz_goal ((by norm_num : (-(2 : K)) ≠ 0))))
  have hcM1 := L1p_ne_M1_cond v₁ hc1 hc2 hcne_sub hs hv1 hv_nz1 hs_nz1 hs_nz2 hs_nz3 hs_nz4 hs_nz5 hs_nz6 hs_nz7 hs_nz8 hs_nz9 hs_nz10 hs_nz11 hs_nz12 hs_nz13
  have hM1 := mkPad (mkB1CurveBlockA_jp hF₀ hF₁ hF₂ hF₃ 2 2 (by omega) (by omega) (-2 * v₁) (-2 * v₁ - 1) (div_ne_zero ((by norm_num : (2 : K) ≠ 0)) (hc2)) (div_ne_zero (hc1) (hc2)) .TL (.TE 0) hcM1.1 hcM1.2.1 _ _ hcM1.2.2.1 hcM1.2.2.2 (by b1_om) (by b1_nz_goal ((by norm_num : (-(3 : K)) ≠ 0))))
  have hcM2 := L1p_ne_M2_cond v₁ hc1 hc2 hcne_sub hs hv1 hv_nz1 hs_nz1 hs_nz2 hs_nz3 hs_nz4 hs_nz5 hs_nz6 hs_nz7 hs_nz8 hs_nz9 hs_nz10 hs_nz11 hs_nz12 hs_nz13
  have hM2 := mkPad (mkB1CurveBlockA_jp hF₀ hF₁ hF₂ hF₃ 2 2 (by omega) (by omega) (-2 * v₁) (-2 * v₁ - 1) (div_ne_zero ((by norm_num : (1 : K) ≠ 0)) (hc2)) (div_ne_zero (mul_ne_zero ((by norm_num : (2 : K) ≠ 0)) (hc1)) (hc2)) .TL (.TE 0) hcM2.1 hcM2.2.1 _ _ hcM2.2.2.1 hcM2.2.2.2 (by b1_om) (by b1_nz_goal ((by norm_num : (-(2 : K)) ≠ 0))))
  have hcM3 := L1p_ne_M3_cond v₁ hc1 hc2 hcne_sub hs hv1 hv_nz1 hs_nz1 hs_nz2 hs_nz3 hs_nz4 hs_nz5 hs_nz6 hs_nz7 hs_nz8 hs_nz9 hs_nz10 hs_nz11 hs_nz12 hs_nz13
  have hM3 := mkPad (mkB1CurveBlockA_jp hF₀ hF₁ hF₂ hF₃ 2 2 (by omega) (by omega) (-2 * v₁) (-2 * v₁ - 1) (div_ne_zero ((by norm_num : (3 : K) ≠ 0)) (hc2)) (div_ne_zero (hc1) (hc2)) .TL (.TE 0) hcM3.1 hcM3.2.1 _ _ hcM3.2.2.1 hcM3.2.2.2 (by b1_om) (by b1_nz_goal ((by norm_num : (-(4 : K)) ≠ 0))))
  have hcM4 := L1p_ne_M4_cond v₁ hc1 hc2 hcne_sub hs hv1 hv_nz1 hs_nz1 hs_nz2 hs_nz3 hs_nz4 hs_nz5 hs_nz6 hs_nz7 hs_nz8 hs_nz9 hs_nz10 hs_nz11 hs_nz12 hs_nz13
  have hM4 := mkPad (mkB1CurveBlockA_jp hF₀ hF₁ hF₂ hF₃ 2 2 (by omega) (by omega) (-2 * v₁) (-2 * v₁ - 1) (div_ne_zero ((by norm_num : (1 : K) ≠ 0)) (hc2)) (div_ne_zero (mul_ne_zero ((by norm_num : (3 : K) ≠ 0)) (hc1)) (hc2)) .TL (.TE 0) hcM4.1 hcM4.2.1 _ _ hcM4.2.2.1 hcM4.2.2.2 (by b1_om) (by b1_nz_goal ((by norm_num : (-(2 : K)) ≠ 0))))
  have hcM5_1 := L1p_ne_M5_1_cond v₁ hc1 hc2 hcne_sub hs hv1 hv_nz1 hs_nz1 hs_nz2 hs_nz3 hs_nz4 hs_nz5 hs_nz6 hs_nz7 hs_nz8 hs_nz9 hs_nz10 hs_nz11 hs_nz12 hs_nz13
  have hM5_1 := mkPad (mkB1CurveBlockA_jp hF₀ hF₁ hF₂ hF₃ 2 2 (by omega) (by omega) (1) (0) (div_ne_zero ((by norm_num : (2 : K) ≠ 0)) (hc2)) (div_ne_zero (mul_ne_zero (hc1) (hs)) (hc2)) .TL .TL hcM5_1.1 hcM5_1.2.1 _ _ hcM5_1.2.2.1 hcM5_1.2.2.2 (by b1_om) (by b1_nz_goal ((by norm_num : (-(1 : K)) ≠ 0))))
  have hcM5_2 := L1p_ne_M5_2_cond v₁ hc1 hc2 hcne_sub hs hv1 hv_nz1 hs_nz1 hs_nz2 hs_nz3 hs_nz4 hs_nz5 hs_nz6 hs_nz7 hs_nz8 hs_nz9 hs_nz10 hs_nz11 hs_nz12 hs_nz13
  have hM5_2 := mkPad (mkB1CurveBlockA_jp hF₀ hF₁ hF₂ hF₃ 2 2 (by omega) (by omega) (1) (0) (div_ne_zero ((by norm_num : (4 : K) ≠ 0)) (hc2)) (div_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (2 : K) ≠ 0)) (hc1)) (hs)) (hc2)) .TL .TL hcM5_2.1 hcM5_2.2.1 _ _ hcM5_2.2.2.1 hcM5_2.2.2.2 (by b1_om) (by b1_nz_goal ((by norm_num : (-(1 : K)) ≠ 0))))
  have hcL0 := L1p_ne_L0_cond v₁ hc1 hc2 hcne_sub hs hv1 hv_nz1 hs_nz1 hs_nz2 hs_nz3 hs_nz4 hs_nz5 hs_nz6 hs_nz7 hs_nz8 hs_nz9 hs_nz10 hs_nz11 hs_nz12 hs_nz13
  have hL0 := b1_step_jp_full hF₀ hF₁ hF₂ hF₃ hM0.2.2 hM1.2.2 hM2.2.2 2 ⟨.TL, .TL, .TL, .TL, .TR, .TL, .TL, .TL, .TR, .TL, (.TE 0), .TR, .TL, .TL, .TL, (.TE 0), .TL, .TL, .TL⟩ (L1p_ne_L0_D v₁ (c₁ := c₁) (c₂ := c₂) (s := s)) hcL0.1 hcL0.2.1 hcL0.2.2.1 hcL0.2.2.2
  have hcL1 := L1p_ne_L1_cond v₁ hc1 hc2 hcne_sub hs hv1 hv_nz1 hs_nz1 hs_nz2 hs_nz3 hs_nz4 hs_nz5 hs_nz6 hs_nz7 hs_nz8 hs_nz9 hs_nz10 hs_nz11 hs_nz12 hs_nz13
  have hL1 := b1_step_jp_full hF₀ hF₁ hF₂ hF₃ hL0.2.1 hM3.2.2 hM4.2.2 2 ⟨.TL, .TL, .TL, .TL, .TR, .TL, .TL, .TL, .TR, .TL, (.TE 0), .TR, .TL, (.TE 0), .TL, (.TE 0), .TL, .TL, .TL⟩ (L1p_ne_L1_D v₁ (c₁ := c₁) (c₂ := c₂) (s := s)) hcL1.1 hcL1.2.1 hcL1.2.2.1 hcL1.2.2.2
  have hcL2_1 := L1p_ne_L2_1_cond v₁ hc1 hc2 hcne_sub hs hv1 hv_nz1 hs_nz1 hs_nz2 hs_nz3 hs_nz4 hs_nz5 hs_nz6 hs_nz7 hs_nz8 hs_nz9 hs_nz10 hs_nz11 hs_nz12 hs_nz13
  have hL2_1 := b1_step_jp_noX1n hF₀ hF₁ hF₂ hF₃ hL0.2.2.1 hL1.2.2.1 hM5_1.2.2 2 ⟨.TL, .TL, .TL, .TL, .TR, .TL, .TL, .TL, .TR, .TL, .TL, .TR, .TL, .TR, .TL, .TL, .TL, (.TE 0), (.TE 0)⟩ (L1p_ne_L2_1_D v₁ (c₁ := c₁) (c₂ := c₂) (s := s)) hcL2_1.1 hcL2_1.2
  have hcL3_1 := L1p_ne_L3_1_cond v₁ hc1 hc2 hcne_sub hs hv1 hv_nz1 hs_nz1 hs_nz2 hs_nz3 hs_nz4 hs_nz5 hs_nz6 hs_nz7 hs_nz8 hs_nz9 hs_nz10 hs_nz11 hs_nz12 hs_nz13
  have hL3_1 := b1_step_jp_full hF₀ hF₁ hF₂ hF₃ hL0.2.2.2 hL1.2.2.2 hL2_1.2.1 2 ⟨.TL, .TL, .TL, .TL, .TR, .TL, .TL, .TL, .TR, .TL, (.TE 0), .TR, .TL, .TL, .TL, .TL, (.TE 0), .TL, (.TE 0)⟩ (L1p_ne_L3_1_D v₁ (c₁ := c₁) (c₂ := c₂) (s := s)) hcL3_1.1 hcL3_1.2.1 hcL3_1.2.2.1 hcL3_1.2.2.2
  have hcL2_2 := L1p_ne_L2_2_cond v₁ hc1 hc2 hcne_sub hs hv1 hv_nz1 hs_nz1 hs_nz2 hs_nz3 hs_nz4 hs_nz5 hs_nz6 hs_nz7 hs_nz8 hs_nz9 hs_nz10 hs_nz11 hs_nz12 hs_nz13
  have hL2_2 := b1_step_jp_noX1n hF₀ hF₁ hF₂ hF₃ hL0.2.2.1 hL1.2.2.1 hM5_2.2.2 2 ⟨.TL, .TL, .TL, .TL, .TR, .TL, .TL, .TL, .TR, .TL, .TL, .TR, .TL, .TR, .TL, .TL, .TL, (.TE 0), (.TE 0)⟩ (L1p_ne_L2_2_D v₁ (c₁ := c₁) (c₂ := c₂) (s := s)) hcL2_2.1 hcL2_2.2
  have hcL3_2 := L1p_ne_L3_2_cond v₁ hc1 hc2 hcne_sub hs hv1 hv_nz1 hs_nz1 hs_nz2 hs_nz3 hs_nz4 hs_nz5 hs_nz6 hs_nz7 hs_nz8 hs_nz9 hs_nz10 hs_nz11 hs_nz12 hs_nz13
  have hL3_2 := b1_step_jp_full hF₀ hF₁ hF₂ hF₃ hL0.2.2.2 hL1.2.2.2 hL2_2.2.1 2 ⟨.TL, .TL, .TL, .TL, .TR, .TL, .TL, .TL, .TR, .TL, (.TE 0), .TR, .TL, .TL, .TL, .TL, (.TE 0), .TL, (.TE 0)⟩ (L1p_ne_L3_2_D v₁ (c₁ := c₁) (c₂ := c₂) (s := s)) hcL3_2.1 hcL3_2.2.1 hcL3_2.2.2.1 hcL3_2.2.2.2
  have hcR0_1 := L1p_ne_R0_1_cond v₁ hc1 hc2 hcne_sub hs hv1 hv_nz1 hs_nz1 hs_nz2 hs_nz3 hs_nz4 hs_nz5 hs_nz6 hs_nz7 hs_nz8 hs_nz9 hs_nz10 hs_nz11 hs_nz12 hs_nz13
  have hR0_1 := b1_step_jp_full hF₀ hF₁ hF₂ hF₃ hM2.2.2 hM4.2.2 hM5_1.2.2 2 ⟨.TL, .TL, .TL, .TL, .TR, .TL, .TL, .TL, .TR, .TL, (.TE 0), (.TE 0), .TL, (.TE 0), .TL, .TL, (.TE 0), .TL, (.TE 0)⟩ (L1p_ne_R0_1_D v₁ (c₁ := c₁) (c₂ := c₂) (s := s)) hcR0_1.1 hcR0_1.2.1 hcR0_1.2.2.1 hcR0_1.2.2.2
  have hcR1_1 := L1p_ne_R1_1_cond v₁ hc1 hc2 hcne_sub hs hv1 hv_nz1 hs_nz1 hs_nz2 hs_nz3 hs_nz4 hs_nz5 hs_nz6 hs_nz7 hs_nz8 hs_nz9 hs_nz10 hs_nz11 hs_nz12 hs_nz13
  have hR1_1 := b1_step_jp_full hF₀ hF₁ hF₂ hF₃ hM1.2.2 hM3.2.2 hR0_1.2.2.2 2 ⟨.TL, .TL, .TL, .TL, .TR, .TL, .TL, .TL, .TR, .TL, (.TE 0), .TR, .TL, .TL, .TL, (.TE 0), .TL, .TL, .TL⟩ (L1p_ne_R1_1_D v₁ (c₁ := c₁) (c₂ := c₂) (s := s)) hcR1_1.1 hcR1_1.2.1 hcR1_1.2.2.1 hcR1_1.2.2.2
  have hcR2_1 := L1p_ne_R2_1_cond v₁ hc1 hc2 hcne_sub hs hv1 hv_nz1 hs_nz1 hs_nz2 hs_nz3 hs_nz4 hs_nz5 hs_nz6 hs_nz7 hs_nz8 hs_nz9 hs_nz10 hs_nz11 hs_nz12 hs_nz13
  have hR2_1 := b1_step_jp_full hF₀ hF₁ hF₂ hF₃ hM0.2.2 hR1_1.2.2.1 hR0_1.2.2.1 2 ⟨.TL, .TL, .TL, .TL, .TR, .TL, .TL, .TL, .TR, .TL, (.TE 0), .TR, .TR, (.TE 0), .TL, (.TE 0), .TL, .TL, .TL⟩ (L1p_ne_R2_1_D v₁ (c₁ := c₁) (c₂ := c₂) (s := s)) hcR2_1.1 hcR2_1.2.1 hcR2_1.2.2.1 hcR2_1.2.2.2
  have hcR3_1 := L1p_ne_R3_1_cond v₁ hc1 hc2 hcne_sub hs hv1 hv_nz1 hs_nz1 hs_nz2 hs_nz3 hs_nz4 hs_nz5 hs_nz6 hs_nz7 hs_nz8 hs_nz9 hs_nz10 hs_nz11 hs_nz12 hs_nz13
  have hR3_1 := b1_step_jp_full hF₀ hF₁ hF₂ hF₃ hR2_1.2.1 hR1_1.2.1 hR0_1.2.1 2 ⟨.TL, .TL, .TL, .TL, .TR, .TL, .TL, .TL, .TR, .TL, (.TE 0), .TR, .TL, (.TE 0), .TL, (.TE 0), .TL, .TL, .TL⟩ (L1p_ne_R3_1_D v₁ (c₁ := c₁) (c₂ := c₂) (s := s)) hcR3_1.1 hcR3_1.2.1 hcR3_1.2.2.1 hcR3_1.2.2.2
  have hcR0_2 := L1p_ne_R0_2_cond v₁ hc1 hc2 hcne_sub hs hv1 hv_nz1 hs_nz1 hs_nz2 hs_nz3 hs_nz4 hs_nz5 hs_nz6 hs_nz7 hs_nz8 hs_nz9 hs_nz10 hs_nz11 hs_nz12 hs_nz13
  have hR0_2 := b1_step_jp_full hF₀ hF₁ hF₂ hF₃ hM2.2.2 hM4.2.2 hM5_2.2.2 2 ⟨.TL, .TL, .TL, .TL, .TR, .TL, .TL, .TL, .TR, .TL, (.TE 0), (.TE 0), .TL, (.TE 0), .TL, .TL, (.TE 0), .TL, (.TE 0)⟩ (L1p_ne_R0_2_D v₁ (c₁ := c₁) (c₂ := c₂) (s := s)) hcR0_2.1 hcR0_2.2.1 hcR0_2.2.2.1 hcR0_2.2.2.2
  have hcR1_2 := L1p_ne_R1_2_cond v₁ hc1 hc2 hcne_sub hs hv1 hv_nz1 hs_nz1 hs_nz2 hs_nz3 hs_nz4 hs_nz5 hs_nz6 hs_nz7 hs_nz8 hs_nz9 hs_nz10 hs_nz11 hs_nz12 hs_nz13
  have hR1_2 := b1_step_jp_full hF₀ hF₁ hF₂ hF₃ hM1.2.2 hM3.2.2 hR0_2.2.2.2 2 ⟨.TL, .TL, .TL, .TL, .TR, .TL, .TL, .TL, .TR, .TL, (.TE 0), .TR, .TL, .TL, .TL, (.TE 0), .TL, .TL, .TL⟩ (L1p_ne_R1_2_D v₁ (c₁ := c₁) (c₂ := c₂) (s := s)) hcR1_2.1 hcR1_2.2.1 hcR1_2.2.2.1 hcR1_2.2.2.2
  have hcR2_2 := L1p_ne_R2_2_cond v₁ hc1 hc2 hcne_sub hs hv1 hv_nz1 hs_nz1 hs_nz2 hs_nz3 hs_nz4 hs_nz5 hs_nz6 hs_nz7 hs_nz8 hs_nz9 hs_nz10 hs_nz11 hs_nz12 hs_nz13
  have hR2_2 := b1_step_jp_full hF₀ hF₁ hF₂ hF₃ hM0.2.2 hR1_2.2.2.1 hR0_2.2.2.1 2 ⟨.TL, .TL, .TL, .TL, .TR, .TL, .TL, .TL, .TR, .TL, (.TE 0), .TR, .TR, (.TE 0), .TL, (.TE 0), .TL, .TL, .TL⟩ (L1p_ne_R2_2_D v₁ (c₁ := c₁) (c₂ := c₂) (s := s)) hcR2_2.1 hcR2_2.2.1 hcR2_2.2.2.1 hcR2_2.2.2.2
  have hcR3_2 := L1p_ne_R3_2_cond v₁ hc1 hc2 hcne_sub hs hv1 hv_nz1 hs_nz1 hs_nz2 hs_nz3 hs_nz4 hs_nz5 hs_nz6 hs_nz7 hs_nz8 hs_nz9 hs_nz10 hs_nz11 hs_nz12 hs_nz13
  have hR3_2 := b1_step_jp_full hF₀ hF₁ hF₂ hF₃ hR2_2.2.1 hR1_2.2.1 hR0_2.2.1 2 ⟨.TL, .TL, .TL, .TL, .TR, .TL, .TL, .TL, .TR, .TL, (.TE 0), .TR, .TL, (.TE 0), .TL, (.TE 0), .TL, .TL, .TL⟩ (L1p_ne_R3_2_D v₁ (c₁ := c₁) (c₂ := c₂) (s := s)) hcR3_2.1 hcR3_2.2.1 hcR3_2.2.2.1 hcR3_2.2.2.2
  have hsc := L1p_ne_scale_cond v₁ hc1 hc2 hcne_sub hs hv1 hv_nz1 hs_nz1 hs_nz2 hs_nz3 hs_nz4 hs_nz5 hs_nz6 hs_nz7 hs_nz8 hs_nz9 hs_nz10 hs_nz11 hs_nz12 hs_nz13
  obtain ⟨_, hf2m⟩ := hasJP_eval_X_pow hF₂ (p := 2) (m := 2) (by omega) (by omega)
  obtain ⟨_, hf3m⟩ := hasJP_eval_X_pow hF₃ (p := 2) (m := 2) (by omega) (by omega)
  have hM5_eq : mkB1CurveBlockA (RingHom.id K) F₀ F₁ F₂ F₃ 1 0 (2 : ℤ) (((4 : K)) / (c₂)) (((2 : K) * c₁ * s) / (c₂)) =
      mkB1CurveBlockA (RingHom.id K) F₀ F₁ F₂ F₃ 1 0 (2 : ℤ) (2 * (((2 : K)) / (c₂))) (2 * ((c₁ * s) / (c₂))) := by
    congr 1 <;> (field_simp <;> ring)
  have hscM5 := mkB1CurveBlockA_scale2 (F₀ := F₀) (F₁ := F₁) (F₂ := F₂) (F₃ := F₃) 1 0 (2 : ℤ) (((2 : K)) / (c₂)) ((c₁ * s) / (c₂))
    (hasJP_ne_zero hM5_1.2.2.1 (by b1_om) (by b1_nz_goal ((by norm_num : (-(1 : K)) ≠ 0))))
    (hasJP_ne_zero hM5_1.2.2.2.2.1 (by b1_om) (by b1_nz_goal (div_ne_zero ((by norm_num : (2 : K) ≠ 0)) (hc2))))
    (hasJP_ne_zero hM5_1.2.2.2.2.2 (by b1_om) (by b1_nz_goal (div_ne_zero (mul_ne_zero (hc1) (hs)) (hc2))))
    (hasJP_ne_zero hf3m (by b1_om) (by b1_reduce; norm_num))
  rw [← hM5_eq] at hscM5
  obtain ⟨hμ_jp, _⟩ := hasJP_div_ok hM5_2.2.2.1 hM5_1.2.2.1 hsc.1
  have hμ_ord := hasJP_to_hasOrdVal hμ_jp (by b1_om) (by b1_nz_goal ((by norm_num : (1 : K) ≠ 0)))
  have hμ_nz : _ ≠ (0 : RatFunc K) := hasOrdVal_ne_zero hμ_ord
  obtain ⟨hμm1_jp, _⟩ := hasJP_div_ok (hasJP_neg (hasJP_mul hf2m hM5_1.2.2.2.2.1)) (hasJP_mul hf3m hM5_1.2.2.1) hsc.2.1
  simp only [Nat.cast_ofNat] at hμm1_jp
  rw [← hscM5.2.2.2.2] at hμm1_jp
  have hscale := l2_x1n_scale_id (F₀ := F₀) (F₁ := F₁) (F₂ := F₂) (F₃ := F₃) hμ_nz hL2_1.2.2.1.2.2.1 hL2_1.2.2.1.2.2.2.1 hL2_1.2.2.1.1 hL2_1.2.2.1.2.1 hL2_1.2.2.1.2.2.2.2.1 hscM5.1 hscM5.2.1 hscM5.2.2.1 hscM5.2.2.2.1
  have h4_jp : HasJP (4 : RatFunc K) ⟨2, 0, [(4 : K)]⟩ := by simpa [map_ofNat] using hasJP_C 2 (4 : K)
  have hT1_jp := hasJP_mul (hasJP_mul (hasJP_mul (hasJP_mul (hasJP_mul hμm1_jp hL2_1.2.2.2.2.2.2.2.2.1) hL2_1.2.2.2.2.2.1) hL2_1.2.2.2.2.2.2.1) hL2_1.2.2.2.2.2.2.2.2.2.2.2.1) hL2_1.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hT2_jp := hasJP_mul (hasJP_mul (hasJP_mul hL2_1.2.2.2.2.2.2.2.2.2.2.1 hL2_1.2.2.2.2.2.2.2.2.2.1) hL2_1.2.2.2.2.2.2.2.1) hL2_1.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  obtain ⟨hT12_jp, _⟩ := hasJP_add_q hT1_jp hT2_jp hsc.2.2.1
  have hrhs_jp := hasJP_cast_q (hasJP_mul (hasJP_mul h4_jp hμ_jp) hT12_jp) hsc.2.2.2.1
  have hrhs_ord := hasJP_to_hasOrdVal hrhs_jp (by b1_om) (by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-(16 : K)) ≠ 0)) (hs)) (pow_ne_zero 6 hc1)) (hs_nz13)) (pow_ne_zero 7 hc2)))
  obtain ⟨hqU1_jp, _⟩ := hasJP_div_ok hL2_1.2.2.2.1 hL2_1.2.2.2.2.1 hsc.2.2.2.2.1
  obtain ⟨hqR1_jp, hR100_nz⟩ := hasJP_div_ok hR3_1.2.2.1.2.1 hR3_1.2.2.1.1 hsc.2.2.2.2.2.1
  have hE1_jp := hasJP_cast_q (hasJP_mul (hasJP_mul hL2_1.2.2.2.2.2.2.2.2.2.2.2.2.2.2 hqU1_jp) hqR1_jp) hsc.2.2.2.2.2.2.1
  have hE1_ord := hasJP_to_hasOrdVal hE1_jp (by b1_om) (by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-(1026 : K)) ≠ 0)) (pow_ne_zero 2 hs)) (pow_ne_zero 6 hc1)) (pow_ne_zero 6 hc2)))
  obtain ⟨hqU2_jp, _⟩ := hasJP_div_ok hL2_2.2.2.2.1 hL2_2.2.2.2.2.1 hsc.2.2.2.2.2.2.2.1
  obtain ⟨hqR2_jp, hR200_nz⟩ := hasJP_div_ok hR3_2.2.2.1.2.1 hR3_2.2.2.1.1 hsc.2.2.2.2.2.2.2.2.1
  have hE2_jp := hasJP_cast_q (hasJP_mul (hasJP_mul hL2_2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 hqU2_jp) hqR2_jp) hsc.2.2.2.2.2.2.2.2.2.1
  have hE2_ord := hasJP_to_hasOrdVal hE2_jp (by b1_om) (by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-(4104 : K)) ≠ 0)) (pow_ne_zero 2 hs)) (pow_ne_zero 6 hc1)) (pow_ne_zero 6 hc2)))
  obtain ⟨hdE_raw, _⟩ := hasJP_sub_q hE2_jp (hasJP_mul (hasJP_mul h4_jp hμ_jp) hE1_jp) hsc.2.2.2.2.2.2.2.2.2.2.1
  have hdE_jp := hasJP_cast_q hdE_raw hsc.2.2.2.2.2.2.2.2.2.2.2.1
  obtain ⟨hdiff_raw, _⟩ := hasJP_sub_q hrhs_jp hdE_jp hsc.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hdiff_jp := hasJP_cast_q hdiff_raw hsc.2.2.2.2.2.2.2.2.2.2.2.2.2
  have hdiff_ord := hasJP_to_hasOrdVal hdiff_jp (by b1_om) (by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-(16 : K)) ≠ 0)) (hcne_sub)) (hs)) (pow_ne_zero 5 hc1)) (hs_nz13)) (pow_ne_zero 7 hc2)))
  set M0 := mkB1CurveBlockA (RingHom.id K) F₀ F₁ F₂ F₃ (-2 * v₁) (-2 * v₁ - 1) (2 : ℤ) (((1 : K)) / (c₂)) ((c₁) / (c₂))
  set M1 := mkB1CurveBlockA (RingHom.id K) F₀ F₁ F₂ F₃ (-2 * v₁) (-2 * v₁ - 1) (2 : ℤ) (((2 : K)) / (c₂)) ((c₁) / (c₂))
  set M2 := mkB1CurveBlockA (RingHom.id K) F₀ F₁ F₂ F₃ (-2 * v₁) (-2 * v₁ - 1) (2 : ℤ) (((1 : K)) / (c₂)) (((2 : K) * c₁) / (c₂))
  set M3 := mkB1CurveBlockA (RingHom.id K) F₀ F₁ F₂ F₃ (-2 * v₁) (-2 * v₁ - 1) (2 : ℤ) (((3 : K)) / (c₂)) ((c₁) / (c₂))
  set M4 := mkB1CurveBlockA (RingHom.id K) F₀ F₁ F₂ F₃ (-2 * v₁) (-2 * v₁ - 1) (2 : ℤ) (((1 : K)) / (c₂)) (((3 : K) * c₁) / (c₂))
  set M5_1 := mkB1CurveBlockA (RingHom.id K) F₀ F₁ F₂ F₃ 1 0 (2 : ℤ) (((2 : K)) / (c₂)) ((c₁ * s) / (c₂))
  set M5_2 := mkB1CurveBlockA (RingHom.id K) F₀ F₁ F₂ F₃ 1 0 (2 : ℤ) (((4 : K)) / (c₂)) (((2 : K) * c₁ * s) / (c₂))
  set st1 : State (Matrix (Fin 2) (Fin 2) (RatFunc K)) := ![M0, M1, M2, M3, M4, M5_1]
  set st2 : State (Matrix (Fin 2) (Fin 2) (RatFunc K)) := ![M0, M1, M2, M3, M4, M5_2]
  refine finish_line1p_of_scale st1 st2 ?_ ?_ ?_ ?_ hscale ?_ ?_ hμ_ord hE1_ord hE2_ord hrhs_ord hdiff_ord (by dsimp; omega)
  · intro i
    fin_cases i
    · exact ⟨hM0.1, hM0.2.1⟩
    · exact ⟨hM1.1, hM1.2.1⟩
    · exact ⟨hM2.1, hM2.2.1⟩
    · exact ⟨hM3.1, hM3.2.1⟩
    · exact ⟨hM4.1, hM4.2.1⟩
    · exact ⟨hM5_1.1, hM5_1.2.1⟩
  · intro i
    fin_cases i
    · exact ⟨hM0.1, hM0.2.1⟩
    · exact ⟨hM1.1, hM1.2.1⟩
    · exact ⟨hM2.1, hM2.2.1⟩
    · exact ⟨hM3.1, hM3.2.1⟩
    · exact ⟨hM4.1, hM4.2.1⟩
    · exact ⟨hM5_2.1, hM5_2.2.1⟩
  · intro hx; exact pathsDomain_b1_of_steps hL0.1 hL1.1 (hL2_1.1 hx) hL3_1.1 hR0_1.1 hR1_1.1 hR2_1.1 hR3_1.1
  · intro hx; exact pathsDomain_b1_of_steps hL0.1 hL1.1 (hL2_2.1 hx) hL3_2.1 hR0_2.1 hR1_2.1 hR2_2.1 hR3_2.1
  · intro hx hne
    exact l2_slot1_pgl2_of_ne_E (F₀ := F₀) (F₁ := F₁) (F₂ := F₂) (F₃ := F₃)
      hL2_1.2.2.1.2.2.2.2.2.1 hx hL2_1.2.2.1.2.2.2.2.2.2.1 hL2_1.2.2.1.2.2.2.2.2.2.2.1 hR100_nz hne
  · intro hx hne
    exact l2_slot1_pgl2_of_ne_E (F₀ := F₀) (F₁ := F₁) (F₂ := F₂) (F₃ := F₃)
      hL2_2.2.2.1.2.2.2.2.2.1 hx hL2_2.2.2.1.2.2.2.2.2.2.1 hL2_2.2.2.1.2.2.2.2.2.2.2.1 hR200_nz hne

end IntegrableSystems.Simplex.ThreeFold.ClassB1Line1Pa
