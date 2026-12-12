module

public import IntegrableSystems.Simplex.ThreeFold.ClassB1Line1Base
public import IntegrableSystems.Simplex.ThreeFold.ClassB1Line1MaS1
public import IntegrableSystems.Simplex.ThreeFold.ClassB1Line1MaS2
public import IntegrableSystems.Simplex.ThreeFold.ClassB1Line1MaS3

@[expose] public section

namespace IntegrableSystems.Simplex.ThreeFold.ClassB1Line1Ma

open Matrix Polynomial GroupTetrahedronMaps RefactorizationPrinciple TrackT.LaxEmbeddingBridge GaugeClass
open IntegrableSystems.Simplex.ThreeFold
open IntegrableSystems.Simplex.ThreeFold.ClassB1Arb
open IntegrableSystems.Simplex.ThreeFold.ClassB1Jet
open IntegrableSystems.Simplex.ThreeFold.ClassB1OrdXT
open IntegrableSystems.Simplex.ThreeFold.ClassB1Staged
open IntegrableSystems.Simplex.ThreeFold.ClassB1Line1Base
open IntegrableSystems.Simplex.ThreeFold.ClassB1Line1MaS1
open IntegrableSystems.Simplex.ThreeFold.ClassB1Line1MaS2
open IntegrableSystems.Simplex.ThreeFold.ClassB1Line1MaS3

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
    {P Q : Prop} {al ga : ℤ} {a₀ c₀ : K} {jB jD : JetPair K}
    (h : P ∧ Q ∧ BlkHasJP M ⟨⟨2, al, [a₀]⟩, jB, ⟨2, ga, [c₀]⟩, jD⟩) :
    P ∧ Q ∧ BlkHasJP M ⟨⟨2, al, [a₀, (0 : K)]⟩, jB, ⟨2, ga, [c₀, (0 : K)]⟩, jD⟩ :=
  ⟨h.1, h.2.1, hasJP_cast_q h.2.2.1 ⟨le_rfl, rfl, rfl, rfl, trivial⟩, h.2.2.2.1,
   hasJP_cast_q h.2.2.2.2.1 ⟨le_rfl, rfl, rfl, rfl, trivial⟩, h.2.2.2.2.2⟩

theorem classB1_L1m_ne_norm {K : Type u} [Field K] [CharZero K]
    {F₀ F₁ F₂ F₃ : RatFunc K} {v₁ v₂ v₃ : ℤ} {c₁ c₂ : K}
    (hc1 : c₁ ≠ 0) (hc2 : c₂ ≠ 0)
    (hF₀ : HasOrdVal F₀ 0 1) (hF₁ : HasOrdVal F₁ v₁ c₁)
    (hF₂ : HasOrdVal F₂ v₂ c₂) (hF₃ : HasOrdVal F₃ v₃ 1)
    (hv1 : v₁ ≤ -2) (hv2 : v₂ = v₁) (hv3 : v₃ = 0) (hcne : c₁ ≠ c₂) :
    B1NormGoal F₀ F₁ F₂ F₃ := by
  rw [hv2] at hF₂; rw [hv3] at hF₃
  have hcne_sub : c₁ - c₂ ≠ 0 := sub_ne_zero.mpr hcne
  have hv_nz1 : ((v₁ : K)) ≠ 0 := by
    have heq : ((v₁ : K)) = ((v₁ : ℤ) : K) := rfl
    rw [heq]; exact Int.cast_ne_zero.mpr (by omega)
  let sP1 : Polynomial K := polyOfList [(-((4 : K) * c₂)), ((3 : K) * c₁)]
  let sP2 : Polynomial K := polyOfList [(c₂), (c₁)]
  let sP3 : Polynomial K := polyOfList [(-((2 : K) * c₂)), ((3 : K) * c₁)]
  let sP4 : Polynomial K := polyOfList [(c₂), ((2 : K) * c₁)]
  let sP5 : Polynomial K := polyOfList [(-(c₂)), (c₁)]
  let sP6 : Polynomial K := polyOfList [((13 : K) * c₂), ((3 : K) * c₁)]
  let sP7 : Polynomial K := polyOfList [(-(c₂)), ((3 : K) * c₁)]
  let sP8 : Polynomial K := polyOfList [(-((3 : K) * c₂)), ((2 : K) * c₁)]
  let sP9 : Polynomial K := polyOfList [(-(c₂)), ((2 : K) * c₁)]
  let sP10 : Polynomial K := polyOfList [((23 : K) * c₂), ((6 : K) * c₁)]
  let sP11 : Polynomial K := polyOfList [(-(c₂)), ((6 : K) * c₁)]
  let sP12 : Polynomial K := polyOfList [(-((16 : K) * (v₁ : K))), (0 : K), ((9 : K) * c₁ ^ 2 + (9 : K) * (v₁ : K) * c₁ ^ 2)]
  obtain ⟨s, hs, hs_all⟩ := exists_ne_zero_eval_ne_zero [sP1, sP2, sP3, sP4, sP5, sP6, sP7, sP8, sP9, sP10, sP11, sP12] (by
    intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact poly_ne_zero_of_coeff 0 (by rw [polyOfList_coeff]; simp only [listCoeff, List.getD_cons_zero]; convert (mul_ne_zero ((by norm_num : (-(4 : K)) ≠ 0)) (hc2)) using 1; ring)
    · exact poly_ne_zero_of_coeff 0 (by rw [polyOfList_coeff]; simp only [listCoeff, List.getD_cons_zero]; convert (hc2) using 1)
    · exact poly_ne_zero_of_coeff 0 (by rw [polyOfList_coeff]; simp only [listCoeff, List.getD_cons_zero]; convert (mul_ne_zero ((by norm_num : (-(2 : K)) ≠ 0)) (hc2)) using 1; ring)
    · exact poly_ne_zero_of_coeff 0 (by rw [polyOfList_coeff]; simp only [listCoeff, List.getD_cons_zero]; convert (hc2) using 1)
    · exact poly_ne_zero_of_coeff 0 (by rw [polyOfList_coeff]; simp only [listCoeff, List.getD_cons_zero]; convert (mul_ne_zero ((by norm_num : (-(1 : K)) ≠ 0)) (hc2)) using 1; ring)
    · exact poly_ne_zero_of_coeff 0 (by rw [polyOfList_coeff]; simp only [listCoeff, List.getD_cons_zero]; convert (mul_ne_zero ((by norm_num : (13 : K) ≠ 0)) (hc2)) using 1)
    · exact poly_ne_zero_of_coeff 0 (by rw [polyOfList_coeff]; simp only [listCoeff, List.getD_cons_zero]; convert (mul_ne_zero ((by norm_num : (-(1 : K)) ≠ 0)) (hc2)) using 1; ring)
    · exact poly_ne_zero_of_coeff 0 (by rw [polyOfList_coeff]; simp only [listCoeff, List.getD_cons_zero]; convert (mul_ne_zero ((by norm_num : (-(3 : K)) ≠ 0)) (hc2)) using 1; ring)
    · exact poly_ne_zero_of_coeff 0 (by rw [polyOfList_coeff]; simp only [listCoeff, List.getD_cons_zero]; convert (mul_ne_zero ((by norm_num : (-(1 : K)) ≠ 0)) (hc2)) using 1; ring)
    · exact poly_ne_zero_of_coeff 0 (by rw [polyOfList_coeff]; simp only [listCoeff, List.getD_cons_zero]; convert (mul_ne_zero ((by norm_num : (23 : K) ≠ 0)) (hc2)) using 1)
    · exact poly_ne_zero_of_coeff 0 (by rw [polyOfList_coeff]; simp only [listCoeff, List.getD_cons_zero]; convert (mul_ne_zero ((by norm_num : (-(1 : K)) ≠ 0)) (hc2)) using 1; ring)
    · exact poly_ne_zero_of_coeff 0 (by rw [polyOfList_coeff]; simp only [listCoeff, List.getD_cons_zero]; convert (mul_ne_zero ((by norm_num : (-(16 : K)) ≠ 0)) (hv_nz1)) using 1; ring)
  )
  have hs_nz1 : (-((4 : K) * c₂) + (3 : K) * c₁ * s) ≠ 0 := by
    have hev := hs_all sP1 (by simp)
    convert hev using 1; simp only [sP1, polyOfList, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_zero]; ring
  have hs_nz2 : (c₂ + c₁ * s) ≠ 0 := by
    have hev := hs_all sP2 (by simp)
    convert hev using 1; simp only [sP2, polyOfList, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_zero]; ring
  have hs_nz3 : (-((2 : K) * c₂) + (3 : K) * c₁ * s) ≠ 0 := by
    have hev := hs_all sP3 (by simp)
    convert hev using 1; simp only [sP3, polyOfList, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_zero]; ring
  have hs_nz4 : (c₂ + (2 : K) * c₁ * s) ≠ 0 := by
    have hev := hs_all sP4 (by simp)
    convert hev using 1; simp only [sP4, polyOfList, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_zero]; ring
  have hs_nz5 : (-(c₂) + c₁ * s) ≠ 0 := by
    have hev := hs_all sP5 (by simp)
    convert hev using 1; simp only [sP5, polyOfList, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_zero]; ring
  have hs_nz6 : ((13 : K) * c₂ + (3 : K) * c₁ * s) ≠ 0 := by
    have hev := hs_all sP6 (by simp)
    convert hev using 1; simp only [sP6, polyOfList, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_zero]; ring
  have hs_nz7 : (-(c₂) + (3 : K) * c₁ * s) ≠ 0 := by
    have hev := hs_all sP7 (by simp)
    convert hev using 1; simp only [sP7, polyOfList, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_zero]; ring
  have hs_nz8 : (-((3 : K) * c₂) + (2 : K) * c₁ * s) ≠ 0 := by
    have hev := hs_all sP8 (by simp)
    convert hev using 1; simp only [sP8, polyOfList, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_zero]; ring
  have hs_nz9 : (-(c₂) + (2 : K) * c₁ * s) ≠ 0 := by
    have hev := hs_all sP9 (by simp)
    convert hev using 1; simp only [sP9, polyOfList, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_zero]; ring
  have hs_nz10 : ((23 : K) * c₂ + (6 : K) * c₁ * s) ≠ 0 := by
    have hev := hs_all sP10 (by simp)
    convert hev using 1; simp only [sP10, polyOfList, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_zero]; ring
  have hs_nz11 : (-(c₂) + (6 : K) * c₁ * s) ≠ 0 := by
    have hev := hs_all sP11 (by simp)
    convert hev using 1; simp only [sP11, polyOfList, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_zero]; ring
  have hs_nz12 : (-((16 : K) * (v₁ : K)) + (9 : K) * c₁ ^ 2 * s ^ 2 + (9 : K) * (v₁ : K) * c₁ ^ 2 * s ^ 2) ≠ 0 := by
    have hev := hs_all sP12 (by simp)
    convert hev using 1; simp only [sP12, polyOfList, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_zero]; ring
  have hcM1 := L1m_ne_M1_cond v₁ hc1 hc2 hcne_sub hs hv1 hv_nz1 hs_nz1 hs_nz2 hs_nz3 hs_nz4 hs_nz5 hs_nz6 hs_nz7 hs_nz8 hs_nz9 hs_nz10 hs_nz11 hs_nz12
  have hM1 := mkPad (mkB1CurveBlockD_jp hF₀ hF₁ hF₂ hF₃ 2 2 (by omega) (by omega) (-2 * v₁) (-2 * v₁ - 1) (div_ne_zero ((by norm_num : (2 : K) ≠ 0)) (hc2)) ((by norm_num : (1 : K) ≠ 0)) (.TE 0) .TL hcM1.1 hcM1.2.1 _ _ hcM1.2.2.1 hcM1.2.2.2 (by b1_om) (by b1_nz_goal (div_ne_zero (mul_ne_zero ((by norm_num : (-(2 : K)) ≠ 0)) (hc1)) (mul_ne_zero ((by norm_num : (3 : K) ≠ 0)) (hc2)))))
  have hcM2 := L1m_ne_M2_cond v₁ hc1 hc2 hcne_sub hs hv1 hv_nz1 hs_nz1 hs_nz2 hs_nz3 hs_nz4 hs_nz5 hs_nz6 hs_nz7 hs_nz8 hs_nz9 hs_nz10 hs_nz11 hs_nz12
  have hM2 := mkPad (mkB1CurveBlockD_jp hF₀ hF₁ hF₂ hF₃ 2 2 (by omega) (by omega) (-2 * v₁) (-2 * v₁ - 1) (div_ne_zero ((by norm_num : (1 : K) ≠ 0)) (hc2)) ((by norm_num : (2 : K) ≠ 0)) (.TE 0) .TL hcM2.1 hcM2.2.1 _ _ hcM2.2.2.1 hcM2.2.2.2 (by b1_om) (by b1_nz_goal (div_ne_zero (mul_ne_zero ((by norm_num : (-(1 : K)) ≠ 0)) (hc1)) (mul_ne_zero ((by norm_num : (2 : K) ≠ 0)) (hc2)))))
  have hcM3 := L1m_ne_M3_cond v₁ hc1 hc2 hcne_sub hs hv1 hv_nz1 hs_nz1 hs_nz2 hs_nz3 hs_nz4 hs_nz5 hs_nz6 hs_nz7 hs_nz8 hs_nz9 hs_nz10 hs_nz11 hs_nz12
  have hM3 := mkPad (mkB1CurveBlockD_jp hF₀ hF₁ hF₂ hF₃ 2 2 (by omega) (by omega) (-2 * v₁) (-2 * v₁ - 1) (div_ne_zero ((by norm_num : (3 : K) ≠ 0)) (hc2)) ((by norm_num : (1 : K) ≠ 0)) (.TE 0) .TL hcM3.1 hcM3.2.1 _ _ hcM3.2.2.1 hcM3.2.2.2 (by b1_om) (by b1_nz_goal (div_ne_zero (mul_ne_zero ((by norm_num : (-(3 : K)) ≠ 0)) (hc1)) (mul_ne_zero ((by norm_num : (4 : K) ≠ 0)) (hc2)))))
  have hcM4 := L1m_ne_M4_cond v₁ hc1 hc2 hcne_sub hs hv1 hv_nz1 hs_nz1 hs_nz2 hs_nz3 hs_nz4 hs_nz5 hs_nz6 hs_nz7 hs_nz8 hs_nz9 hs_nz10 hs_nz11 hs_nz12
  have hM4 := mkPad (mkB1CurveBlockD_jp hF₀ hF₁ hF₂ hF₃ 2 2 (by omega) (by omega) (-2 * v₁) (-2 * v₁ - 1) (div_ne_zero ((by norm_num : (1 : K) ≠ 0)) (hc2)) ((by norm_num : (3 : K) ≠ 0)) (.TE 0) .TL hcM4.1 hcM4.2.1 _ _ hcM4.2.2.1 hcM4.2.2.2 (by b1_om) (by b1_nz_goal (div_ne_zero (mul_ne_zero ((by norm_num : (-(1 : K)) ≠ 0)) (hc1)) (mul_ne_zero ((by norm_num : (2 : K) ≠ 0)) (hc2)))))
  have hcM5 := L1m_ne_M5_cond v₁ hc1 hc2 hcne_sub hs hv1 hv_nz1 hs_nz1 hs_nz2 hs_nz3 hs_nz4 hs_nz5 hs_nz6 hs_nz7 hs_nz8 hs_nz9 hs_nz10 hs_nz11 hs_nz12
  have hM5 := mkPad (mkB1CurveBlockD_jp hF₀ hF₁ hF₂ hF₃ 2 2 (by omega) (by omega) (-2 * v₁) (-2 * v₁ - 1) (div_ne_zero ((by norm_num : (2 : K) ≠ 0)) (hc2)) ((by norm_num : (3 : K) ≠ 0)) (.TE 0) .TL hcM5.1 hcM5.2.1 _ _ hcM5.2.2.1 hcM5.2.2.2 (by b1_om) (by b1_nz_goal (div_ne_zero (mul_ne_zero ((by norm_num : (-(2 : K)) ≠ 0)) (hc1)) (mul_ne_zero ((by norm_num : (3 : K) ≠ 0)) (hc2)))))
  have hcM0_1 := L1m_ne_M0_1_cond v₁ hc1 hc2 hcne_sub hs hv1 hv_nz1 hs_nz1 hs_nz2 hs_nz3 hs_nz4 hs_nz5 hs_nz6 hs_nz7 hs_nz8 hs_nz9 hs_nz10 hs_nz11 hs_nz12
  have hM0_1_raw := mkB1CurveBlockD_jp hF₀ hF₁ hF₂ hF₃ 2 2 (by omega) (by omega) (1) (0) (div_ne_zero ((by norm_num : (1 : K) ≠ 0)) (hc2)) (hs) .TR .TL hcM0_1.1 hcM0_1.2.1 _ _ hcM0_1.2.2.1 hcM0_1.2.2.2 (by b1_om) (by b1_nz_goal (div_ne_zero (mul_ne_zero ((by norm_num : (-(1 : K)) ≠ 0)) (hc1)) (hc2)))
  have hM0_1 := mkPad hM0_1_raw
  have hcM0_2 := L1m_ne_M0_2_cond v₁ hc1 hc2 hcne_sub hs hv1 hv_nz1 hs_nz1 hs_nz2 hs_nz3 hs_nz4 hs_nz5 hs_nz6 hs_nz7 hs_nz8 hs_nz9 hs_nz10 hs_nz11 hs_nz12
  have hM0_2 := mkPad (mkB1CurveBlockD_jp hF₀ hF₁ hF₂ hF₃ 2 2 (by omega) (by omega) (1) (0) (div_ne_zero ((by norm_num : (2 : K) ≠ 0)) (hc2)) (mul_ne_zero ((by norm_num : (2 : K) ≠ 0)) (hs)) .TR .TL hcM0_2.1 hcM0_2.2.1 _ _ hcM0_2.2.2.1 hcM0_2.2.2.2 (by b1_om) (by b1_nz_goal (div_ne_zero (mul_ne_zero ((by norm_num : (-(1 : K)) ≠ 0)) (hc1)) (hc2))))
  have hcR0 := L1m_ne_R0_cond v₁ hc1 hc2 hcne_sub hs hv1 hv_nz1 hs_nz1 hs_nz2 hs_nz3 hs_nz4 hs_nz5 hs_nz6 hs_nz7 hs_nz8 hs_nz9 hs_nz10 hs_nz11 hs_nz12
  have hR0 := b1_step_jp_full hF₀ hF₁ hF₂ hF₃ hM2.2.2 hM4.2.2 hM5.2.2 2 ⟨.TL, .TL, .TL, .TL, .TR, .TL, .TL, .TL, .TR, .TL, .TL, .TL, (.TE 0), .TL, .TR, .TR, .TL, (.TE 0), .TL⟩ (L1m_ne_R0_D v₁ (c₁ := c₁) (c₂ := c₂) (s := s)) hcR0.1 hcR0.2.1 hcR0.2.2.1 hcR0.2.2.2
  have hcR1 := L1m_ne_R1_cond v₁ hc1 hc2 hcne_sub hs hv1 hv_nz1 hs_nz1 hs_nz2 hs_nz3 hs_nz4 hs_nz5 hs_nz6 hs_nz7 hs_nz8 hs_nz9 hs_nz10 hs_nz11 hs_nz12
  have hR1 := b1_step_jp_full hF₀ hF₁ hF₂ hF₃ hM1.2.2 hM3.2.2 hR0.2.2.2 2 ⟨.TL, .TL, .TL, .TL, .TR, .TL, .TL, .TL, .TR, .TL, .TL, .TL, (.TE 0), .TL, .TR, .TR, (.TE 0), (.TE 0), (.TE 0)⟩ (L1m_ne_R1_D v₁ (c₁ := c₁) (c₂ := c₂) (s := s)) hcR1.1 hcR1.2.1 hcR1.2.2.1 hcR1.2.2.2
  have hcR2_1 := L1m_ne_R2_1_cond v₁ hc1 hc2 hcne_sub hs hv1 hv_nz1 hs_nz1 hs_nz2 hs_nz3 hs_nz4 hs_nz5 hs_nz6 hs_nz7 hs_nz8 hs_nz9 hs_nz10 hs_nz11 hs_nz12
  have hR2_1 := b1_step_jp_noX3n hF₀ hF₁ hF₂ hF₃ hM0_1.2.2 hR1.2.2.1 hR0.2.2.1 2 ⟨.TL, .TL, .TL, .TL, .TR, .TL, .TL, .TL, .TR, .TL, .TL, .TL, .TL, (.TE 0), .TR, (.TE 0), .TR, .TL, .TL⟩ (L1m_ne_R2_1_D v₁ (c₁ := c₁) (c₂ := c₂) (s := s)) hcR2_1.1 hcR2_1.2
  have hcR3_1 := L1m_ne_R3_1_cond v₁ hc1 hc2 hcne_sub hs hv1 hv_nz1 hs_nz1 hs_nz2 hs_nz3 hs_nz4 hs_nz5 hs_nz6 hs_nz7 hs_nz8 hs_nz9 hs_nz10 hs_nz11 hs_nz12
  have hR3_1 := b1_step_jp_full hF₀ hF₁ hF₂ hF₃ hR2_1.2.1 hR1.2.1 hR0.2.1 2 ⟨.TL, .TL, .TL, .TL, .TR, .TL, .TL, .TL, .TR, .TL, .TL, .TL, (.TE 0), (.TE 0), .TR, .TR, .TL, .TR, .TL⟩ (L1m_ne_R3_1_D v₁ (c₁ := c₁) (c₂ := c₂) (s := s)) hcR3_1.1 hcR3_1.2.1 hcR3_1.2.2.1 hcR3_1.2.2.2
  have hcR2_2 := L1m_ne_R2_2_cond v₁ hc1 hc2 hcne_sub hs hv1 hv_nz1 hs_nz1 hs_nz2 hs_nz3 hs_nz4 hs_nz5 hs_nz6 hs_nz7 hs_nz8 hs_nz9 hs_nz10 hs_nz11 hs_nz12
  have hR2_2 := b1_step_jp_noX3n hF₀ hF₁ hF₂ hF₃ hM0_2.2.2 hR1.2.2.1 hR0.2.2.1 2 ⟨.TL, .TL, .TL, .TL, .TR, .TL, .TL, .TL, .TR, .TL, .TL, .TL, .TL, (.TE 0), .TR, (.TE 0), .TR, .TL, .TL⟩ (L1m_ne_R2_2_D v₁ (c₁ := c₁) (c₂ := c₂) (s := s)) hcR2_2.1 hcR2_2.2
  have hcR3_2 := L1m_ne_R3_2_cond v₁ hc1 hc2 hcne_sub hs hv1 hv_nz1 hs_nz1 hs_nz2 hs_nz3 hs_nz4 hs_nz5 hs_nz6 hs_nz7 hs_nz8 hs_nz9 hs_nz10 hs_nz11 hs_nz12
  have hR3_2 := b1_step_jp_full hF₀ hF₁ hF₂ hF₃ hR2_2.2.1 hR1.2.1 hR0.2.1 2 ⟨.TL, .TL, .TL, .TL, .TR, .TL, .TL, .TL, .TR, .TL, .TL, .TL, (.TE 0), (.TE 0), .TR, .TR, .TL, .TR, .TL⟩ (L1m_ne_R3_2_D v₁ (c₁ := c₁) (c₂ := c₂) (s := s)) hcR3_2.1 hcR3_2.2.1 hcR3_2.2.2.1 hcR3_2.2.2.2
  have hcL0_1 := L1m_ne_L0_1_cond v₁ hc1 hc2 hcne_sub hs hv1 hv_nz1 hs_nz1 hs_nz2 hs_nz3 hs_nz4 hs_nz5 hs_nz6 hs_nz7 hs_nz8 hs_nz9 hs_nz10 hs_nz11 hs_nz12
  have hL0_1 := b1_step_jp_full hF₀ hF₁ hF₂ hF₃ hM0_1.2.2 hM1.2.2 hM2.2.2 2 ⟨.TL, .TL, .TL, .TL, .TR, .TL, .TL, .TL, .TR, .TL, .TL, (.TE 0), (.TE 0), (.TE 0), .TR, .TR, (.TE 0), .TR, .TL⟩ (L1m_ne_L0_1_D v₁ (c₁ := c₁) (c₂ := c₂) (s := s)) hcL0_1.1 hcL0_1.2.1 hcL0_1.2.2.1 hcL0_1.2.2.2
  have hcL1_1 := L1m_ne_L1_1_cond v₁ hc1 hc2 hcne_sub hs hv1 hv_nz1 hs_nz1 hs_nz2 hs_nz3 hs_nz4 hs_nz5 hs_nz6 hs_nz7 hs_nz8 hs_nz9 hs_nz10 hs_nz11 hs_nz12
  have hL1_1 := b1_step_jp_full hF₀ hF₁ hF₂ hF₃ hL0_1.2.1 hM3.2.2 hM4.2.2 2 ⟨.TL, .TL, .TL, .TL, .TR, .TL, .TL, .TL, .TR, .TL, .TL, .TL, (.TE 0), .TL, .TR, .TR, .TL, (.TE 0), .TL⟩ (L1m_ne_L1_1_D v₁ (c₁ := c₁) (c₂ := c₂) (s := s)) hcL1_1.1 hcL1_1.2.1 hcL1_1.2.2.1 hcL1_1.2.2.2
  have hcL2_1 := L1m_ne_L2_1_cond v₁ hc1 hc2 hcne_sub hs hv1 hv_nz1 hs_nz1 hs_nz2 hs_nz3 hs_nz4 hs_nz5 hs_nz6 hs_nz7 hs_nz8 hs_nz9 hs_nz10 hs_nz11 hs_nz12
  have hL2_1 := b1_step_jp_full hF₀ hF₁ hF₂ hF₃ hL0_1.2.2.1 hL1_1.2.2.1 hM5.2.2 2 ⟨.TL, .TL, .TL, .TL, .TR, .TL, .TL, .TL, .TR, .TL, .TR, .TL, (.TE 0), .TL, .TR, .TR, (.TE 0), (.TE 0), (.TE 0)⟩ (L1m_ne_L2_1_D v₁ (c₁ := c₁) (c₂ := c₂) (s := s)) hcL2_1.1 hcL2_1.2.1 hcL2_1.2.2.1 hcL2_1.2.2.2
  have hcL3_1 := L1m_ne_L3_1_cond v₁ hc1 hc2 hcne_sub hs hv1 hv_nz1 hs_nz1 hs_nz2 hs_nz3 hs_nz4 hs_nz5 hs_nz6 hs_nz7 hs_nz8 hs_nz9 hs_nz10 hs_nz11 hs_nz12
  have hL3_1 := b1_step_jp_full hF₀ hF₁ hF₂ hF₃ hL0_1.2.2.2 hL1_1.2.2.2 hL2_1.2.2.2 2 ⟨.TL, .TL, .TL, .TL, .TR, .TL, .TL, .TL, .TR, .TL, .TL, .TL, (.TE 0), .TL, .TR, .TR, (.TE 0), (.TE 0), (.TE 0)⟩ (L1m_ne_L3_1_D v₁ (c₁ := c₁) (c₂ := c₂) (s := s)) hcL3_1.1 hcL3_1.2.1 hcL3_1.2.2.1 hcL3_1.2.2.2
  have hcL0_2 := L1m_ne_L0_2_cond v₁ hc1 hc2 hcne_sub hs hv1 hv_nz1 hs_nz1 hs_nz2 hs_nz3 hs_nz4 hs_nz5 hs_nz6 hs_nz7 hs_nz8 hs_nz9 hs_nz10 hs_nz11 hs_nz12
  have hL0_2 := b1_step_jp_full hF₀ hF₁ hF₂ hF₃ hM0_2.2.2 hM1.2.2 hM2.2.2 2 ⟨.TL, .TL, .TL, .TL, .TR, .TL, .TL, .TL, .TR, .TL, .TL, (.TE 0), (.TE 0), (.TE 0), .TR, .TR, (.TE 0), .TR, .TL⟩ (L1m_ne_L0_2_D v₁ (c₁ := c₁) (c₂ := c₂) (s := s)) hcL0_2.1 hcL0_2.2.1 hcL0_2.2.2.1 hcL0_2.2.2.2
  have hcL1_2 := L1m_ne_L1_2_cond v₁ hc1 hc2 hcne_sub hs hv1 hv_nz1 hs_nz1 hs_nz2 hs_nz3 hs_nz4 hs_nz5 hs_nz6 hs_nz7 hs_nz8 hs_nz9 hs_nz10 hs_nz11 hs_nz12
  have hL1_2 := b1_step_jp_full hF₀ hF₁ hF₂ hF₃ hL0_2.2.1 hM3.2.2 hM4.2.2 2 ⟨.TL, .TL, .TL, .TL, .TR, .TL, .TL, .TL, .TR, .TL, .TL, .TL, (.TE 0), .TL, .TR, .TR, .TL, (.TE 0), .TL⟩ (L1m_ne_L1_2_D v₁ (c₁ := c₁) (c₂ := c₂) (s := s)) hcL1_2.1 hcL1_2.2.1 hcL1_2.2.2.1 hcL1_2.2.2.2
  have hcL2_2 := L1m_ne_L2_2_cond v₁ hc1 hc2 hcne_sub hs hv1 hv_nz1 hs_nz1 hs_nz2 hs_nz3 hs_nz4 hs_nz5 hs_nz6 hs_nz7 hs_nz8 hs_nz9 hs_nz10 hs_nz11 hs_nz12
  have hL2_2 := b1_step_jp_full hF₀ hF₁ hF₂ hF₃ hL0_2.2.2.1 hL1_2.2.2.1 hM5.2.2 2 ⟨.TL, .TL, .TL, .TL, .TR, .TL, .TL, .TL, .TR, .TL, .TR, .TL, (.TE 0), .TL, .TR, .TR, (.TE 0), (.TE 0), (.TE 0)⟩ (L1m_ne_L2_2_D v₁ (c₁ := c₁) (c₂ := c₂) (s := s)) hcL2_2.1 hcL2_2.2.1 hcL2_2.2.2.1 hcL2_2.2.2.2
  have hcL3_2 := L1m_ne_L3_2_cond v₁ hc1 hc2 hcne_sub hs hv1 hv_nz1 hs_nz1 hs_nz2 hs_nz3 hs_nz4 hs_nz5 hs_nz6 hs_nz7 hs_nz8 hs_nz9 hs_nz10 hs_nz11 hs_nz12
  have hL3_2 := b1_step_jp_full hF₀ hF₁ hF₂ hF₃ hL0_2.2.2.2 hL1_2.2.2.2 hL2_2.2.2.2 2 ⟨.TL, .TL, .TL, .TL, .TR, .TL, .TL, .TL, .TR, .TL, .TL, .TL, (.TE 0), .TL, .TR, .TR, (.TE 0), (.TE 0), (.TE 0)⟩ (L1m_ne_L3_2_D v₁ (c₁ := c₁) (c₂ := c₂) (s := s)) hcL3_2.1 hcL3_2.2.1 hcL3_2.2.2.1 hcL3_2.2.2.2
  have hsc := L1m_ne_scale_cond v₁ hc1 hc2 hcne_sub hs hv1 hv_nz1 hs_nz1 hs_nz2 hs_nz3 hs_nz4 hs_nz5 hs_nz6 hs_nz7 hs_nz8 hs_nz9 hs_nz10 hs_nz11 hs_nz12
  obtain ⟨_, hf0m⟩ := hasJP_eval_X_pow hF₀ (p := 2) (m := 2) (by omega) (by omega)
  simp only [zero_mul] at hf0m
  obtain ⟨_, hf2m⟩ := hasJP_eval_X_pow hF₂ (p := 2) (m := 2) (by omega) (by omega)
  obtain ⟨_, hf3m⟩ := hasJP_eval_X_pow hF₃ (p := 2) (m := 2) (by omega) (by omega)
  have hM0_eq : mkB1CurveBlockD (RingHom.id K) F₀ F₁ F₂ F₃ 1 0 (2 : ℤ) (((2 : K)) / (c₂)) ((2 : K) * s) =
      mkB1CurveBlockD (RingHom.id K) F₀ F₁ F₂ F₃ 1 0 (2 : ℤ) (2 * (((1 : K)) / (c₂))) (2 * (s)) := by
    congr 1; field_simp
  obtain ⟨hden1a, _⟩ := hasJP_add_q hf0m (hasJP_mul hf2m hM0_1_raw.2.2.2.2.1) hcM0_1.1
  obtain ⟨_, hden1_nz⟩ := hasJP_add_q hden1a (hasJP_mul hf3m hM0_1_raw.2.2.1) hcM0_1.2.1
  obtain ⟨hden2a, _⟩ := hasJP_add_q hf0m (hasJP_mul hf2m hM0_2.2.2.2.2.1) hsc.2.1
  obtain ⟨hden2_jp, hden2_nz⟩ := hasJP_add_q hden2a (hasJP_mul hf3m hM0_2.2.2.1) hsc.2.2.1
  have hscM0 := mkB1CurveBlockD_scale2 (F₀ := F₀) (F₁ := F₁) (F₂ := F₂) (F₃ := F₃) 1 0 (2 : ℤ) (((1 : K)) / (c₂)) (s)
    (hasJP_ne_zero hM0_1.2.2.2.2.1 (by b1_om) (by b1_nz_goal (div_ne_zero ((by norm_num : (1 : K) ≠ 0)) (hc2))))
    (hasJP_ne_zero hM0_1.2.2.2.2.2 (by b1_om) (by b1_nz_goal (div_ne_zero (mul_ne_zero ((by norm_num : (-(1 : K)) ≠ 0)) (hc1)) (hc2))))
    hden1_nz (hM0_eq ▸ hden2_nz)
  rw [← hM0_eq] at hscM0
  obtain ⟨hν_jp, _⟩ := hasJP_div_ok hM0_2.2.2.2.2.2 hM0_1.2.2.2.2.2 hsc.1
  have hν_ord := hasJP_to_hasOrdVal hν_jp (by b1_om) (by b1_nz_goal ((by norm_num : (1 : K) ≠ 0)))
  have hν_nz : _ ≠ (0 : RatFunc K) := hasOrdVal_ne_zero hν_ord
  obtain ⟨h1mν_jp, _⟩ := hasJP_div_ok (hasJP_neg hf0m) hden2_jp hsc.2.2.2.1
  simp only [Nat.cast_ofNat] at h1mν_jp
  rw [← hscM0.2.2.2.2] at h1mν_jp
  have hscale := r2_x3n_scale_id (F₀ := F₀) (F₁ := F₁) (F₂ := F₂) (F₃ := F₃) hν_nz hR2_1.2.2.1.2.2.1 hR2_1.2.2.1.2.2.2.1 hR2_1.2.2.1.1 hR2_1.2.2.1.2.1 hR2_1.2.2.1.2.2.2.2.1 hscM0.1 hscM0.2.1 hscM0.2.2.1 hscM0.2.2.2.1
  have h2_jp : HasJP (2 : RatFunc K) ⟨2, 0, [(2 : K)]⟩ := by simpa [map_ofNat] using hasJP_C 2 (2 : K)
  have hS1_jp := hasJP_mul (hasJP_mul (hasJP_mul (hasJP_neg hν_jp) hR2_1.2.2.2.2.2.2.2.1) hR2_1.2.2.2.2.2.1) hR2_1.2.2.2.2.2.2.2.2.2.2.1
  have hS2_jp := hasJP_mul (hasJP_mul (hasJP_mul (hasJP_mul (hasJP_mul h2_jp h1mν_jp) hR2_1.2.2.2.2.2.2.2.2.1) hR2_1.2.2.2.2.2.2.2.2.2.1) hR2_1.2.2.2.2.2.2.1) hR2_1.2.2.2.2.1
  obtain ⟨hrhs_raw, _⟩ := hasJP_add_q hS1_jp hS2_jp hsc.2.2.2.2.1
  have hrhs_jp := hasJP_cast_q hrhs_raw hsc.2.2.2.2.2.1
  have hrhs_ord := hasJP_to_hasOrdVal hrhs_jp (by b1_om) (by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-(1 : K)) ≠ 0)) (pow_ne_zero 2 hc1)) (hs_nz12)) (mul_ne_zero (mul_ne_zero ((by norm_num : (42 : K) ≠ 0)) (hs)) (pow_ne_zero 3 hc2))))
  obtain ⟨hqL1_jp, hL101_nz⟩ := hasJP_div_ok hL2_1.2.2.1.1 hL2_1.2.2.1.2.1 hsc.2.2.2.2.2.2.1
  have hE1_jp := hasJP_cast_q (hasJP_mul (hasJP_mul hR2_1.2.2.2.1 hR2_1.2.2.2.2.2.2.2.2.2.2.2) hqL1_jp) hsc.2.2.2.2.2.2.2.1
  have hE1_ord := hasJP_to_hasOrdVal hE1_jp (by b1_om) (by b1_nz_goal (div_ne_zero (mul_ne_zero ((by norm_num : (-(16 : K)) ≠ 0)) (pow_ne_zero 4 hc1)) (mul_ne_zero ((by norm_num : (21 : K) ≠ 0)) (pow_ne_zero 4 hc2))))
  obtain ⟨hqL2_jp, hL201_nz⟩ := hasJP_div_ok hL2_2.2.2.1.1 hL2_2.2.2.1.2.1 hsc.2.2.2.2.2.2.2.2.1
  have hE2_jp := hasJP_cast_q (hasJP_mul (hasJP_mul hR2_2.2.2.2.1 hR2_2.2.2.2.2.2.2.2.2.2.2.2) hqL2_jp) hsc.2.2.2.2.2.2.2.2.2.1
  have hE2_ord := hasJP_to_hasOrdVal hE2_jp (by b1_om) (by b1_nz_goal (div_ne_zero (mul_ne_zero ((by norm_num : (-(32 : K)) ≠ 0)) (pow_ne_zero 4 hc1)) (mul_ne_zero ((by norm_num : (21 : K) ≠ 0)) (pow_ne_zero 4 hc2))))
  obtain ⟨hdE_raw, _⟩ := hasJP_sub_q hE2_jp (hasJP_mul (hasJP_mul h2_jp hν_jp) hE1_jp) hsc.2.2.2.2.2.2.2.2.2.2.1
  have hdE_jp := hasJP_cast_q hdE_raw hsc.2.2.2.2.2.2.2.2.2.2.2.1
  obtain ⟨hdiff_raw, _⟩ := hasJP_sub_q hrhs_jp hdE_jp hsc.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hdiff_jp := hasJP_cast_q hdiff_raw hsc.2.2.2.2.2.2.2.2.2.2.2.2.2
  have hdiff_ord := hasJP_to_hasOrdVal hdiff_jp (by b1_om) (by b1_nz_goal (div_ne_zero (mul_ne_zero (mul_ne_zero (hcne_sub) (pow_ne_zero 2 hc1)) (hs_nz12)) (mul_ne_zero (mul_ne_zero ((by norm_num : (42 : K) ≠ 0)) (hs)) (pow_ne_zero 4 hc2))))
  set M0_1 := mkB1CurveBlockD (RingHom.id K) F₀ F₁ F₂ F₃ 1 0 (2 : ℤ) (((1 : K)) / (c₂)) (s)
  set M0_2 := mkB1CurveBlockD (RingHom.id K) F₀ F₁ F₂ F₃ 1 0 (2 : ℤ) (((2 : K)) / (c₂)) ((2 : K) * s)
  set M1 := mkB1CurveBlockD (RingHom.id K) F₀ F₁ F₂ F₃ (-2 * v₁) (-2 * v₁ - 1) (2 : ℤ) (((2 : K)) / (c₂)) ((1 : K))
  set M2 := mkB1CurveBlockD (RingHom.id K) F₀ F₁ F₂ F₃ (-2 * v₁) (-2 * v₁ - 1) (2 : ℤ) (((1 : K)) / (c₂)) ((2 : K))
  set M3 := mkB1CurveBlockD (RingHom.id K) F₀ F₁ F₂ F₃ (-2 * v₁) (-2 * v₁ - 1) (2 : ℤ) (((3 : K)) / (c₂)) ((1 : K))
  set M4 := mkB1CurveBlockD (RingHom.id K) F₀ F₁ F₂ F₃ (-2 * v₁) (-2 * v₁ - 1) (2 : ℤ) (((1 : K)) / (c₂)) ((3 : K))
  set M5 := mkB1CurveBlockD (RingHom.id K) F₀ F₁ F₂ F₃ (-2 * v₁) (-2 * v₁ - 1) (2 : ℤ) (((2 : K)) / (c₂)) ((3 : K))
  set st1 : State (Matrix (Fin 2) (Fin 2) (RatFunc K)) := ![M0_1, M1, M2, M3, M4, M5]
  set st2 : State (Matrix (Fin 2) (Fin 2) (RatFunc K)) := ![M0_2, M1, M2, M3, M4, M5]
  refine finish_line1m_of_scale st1 st2 ?_ ?_ ?_ ?_ hscale ?_ ?_ hν_ord hE1_ord hE2_ord hrhs_ord hdiff_ord (by dsimp; omega)
  · intro i
    fin_cases i
    · exact ⟨hM0_1.1, hM0_1.2.1⟩
    · exact ⟨hM1.1, hM1.2.1⟩
    · exact ⟨hM2.1, hM2.2.1⟩
    · exact ⟨hM3.1, hM3.2.1⟩
    · exact ⟨hM4.1, hM4.2.1⟩
    · exact ⟨hM5.1, hM5.2.1⟩
  · intro i
    fin_cases i
    · exact ⟨hM0_2.1, hM0_2.2.1⟩
    · exact ⟨hM1.1, hM1.2.1⟩
    · exact ⟨hM2.1, hM2.2.1⟩
    · exact ⟨hM3.1, hM3.2.1⟩
    · exact ⟨hM4.1, hM4.2.1⟩
    · exact ⟨hM5.1, hM5.2.1⟩
  · intro hx; exact pathsDomain_b1_of_steps hL0_1.1 hL1_1.1 hL2_1.1 hL3_1.1 hR0.1 hR1.1 (hR2_1.1 hx) hR3_1.1
  · intro hx; exact pathsDomain_b1_of_steps hL0_2.1 hL1_2.1 hL2_2.1 hL3_2.1 hR0.1 hR1.1 (hR2_2.1 hx) hR3_2.1
  · intro hx hne
    exact r2_slot3_pgl2_of_ne_E (F₀ := F₀) (F₁ := F₁) (F₂ := F₂) (F₃ := F₃)
      hR2_1.2.2.1.2.2.2.2.2.1 hR2_1.2.2.1.2.2.2.2.2.2.1 hx hL101_nz hne
  · intro hx hne
    exact r2_slot3_pgl2_of_ne_E (F₀ := F₀) (F₁ := F₁) (F₂ := F₂) (F₃ := F₃)
      hR2_2.2.2.1.2.2.2.2.2.1 hR2_2.2.2.1.2.2.2.2.2.2.1 hx hL201_nz hne

end IntegrableSystems.Simplex.ThreeFold.ClassB1Line1Ma
