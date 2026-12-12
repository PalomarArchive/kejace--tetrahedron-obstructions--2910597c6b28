module

public import IntegrableSystems.Simplex.OP6HigherN.PeelOmega
public import IntegrableSystems.Simplex.YBSubquotient.FourSimplexInstance

/-!
# Coupled two-sided birational non-shared `N = 4` `S-GAUGE` counterexample

`IntegrableSystems/Simplex/OP6HigherN/ShapeAArbitraryDeg.lean` and
`IntegrableSystems/Simplex/SGaugeN4/ShapeAStructure.lean` show that **shared-block** polynomial
`ShapeA` families in `LocalEquation4` face strong algebraic obstructions against being
genuinely 4-label-coupled and two-sided birational.

This file settles **Open Problem 6 (Part 2b)** in the affirmative once the shared-block restriction
is removed: on the 10 edges of `K₅`, assigning edge-dependent linear polynomial `3 × 3` lower-
triangular blocks

    A_e(c, d) = [[1, 0, 0], [c, d, 0], [0, 0, f_e(c, d)]]

with `f_e(c, d) ∈ {1, c, d, c + d}` (specifically `(1, c, c, d, d, 1, c + d, d, 1, c + d)` along
`allEdges 4`) produces a 10-edge `N = 4` `S-GAUGE` system with all of the following properties
over **every field `K` with `(2 : K) ≠ 0` and `(3 : K) ≠ 0`**:

1. **Exact local refactorization and two-sided birationality at every vertex (`v : Fin 5`):**
   - `nonShared_local_iff`: on the explicit rational domain `starDom v`, the `NSimplex` star
     relation at `v` has a **unique** output `q' = starMap v q`.
   - `nonShared_inv_local_iff`: on the explicit rational domain `starInvDom v`, the `NSimplex` star
     relation at `v` has a **unique** input `q = starInvMap v q'`.
2. **Genuine 4-label coupling:**
   - `nonShared_coupled_v1`, `nonShared_coupled_v3`, `nonShared_coupled_v4`: at vertices `1, 3, 4`
     the 4th input label `t` genuinely affects output `v` (and `w`), while inputs `x, y` genuinely
     affect output `r`.
3. **Failure of the functional 4-simplex equation and nontrivial `TGauge 4 K` discrepancy:**
   - `canonicalProduct_pathsV`: for any vertex-dependent family of local maps `R : Fin 5 → ...`,
     the left path (`0, 1, 2, 3, 4`) and right path (`4, 3, 2, 1, 0`) have identical canonical
     10-factor products.
   - `nonShared_fourSimplex_fails`: starting from the all-`(1, 1)` state `s₀`, all 10 local star
     calls along both paths lie in `starDom`, both endpoints lie in `OmegaN` (hence `OmegaNPeel`)
     and have equal canonical 10-factor products, yet `leftPathV starMap s₀ ≠ rightPathV starMap s₀`
     and their embedded matrix tuples differ by a **nontrivial element `g ≠ 1` of the
     20-dimensional triangle torus `TGauge 4 K`**.
-/

@[expose] public section

namespace IntegrableSystems.Simplex.OP6HigherN.NonSharedCounterexample

open Matrix
open IntegrableSystems.Simplex.NSimplex
open IntegrableSystems.Simplex.GaugeClass3.NGauge
open IntegrableSystems.Simplex.GaugeClass4.NGlobal
open IntegrableSystems.Simplex.TrackT.LocalTetrahedron3x3 (emb123 emb145 emb246 emb356)
open IntegrableSystems.Simplex.YBSubquotient.FourSimplexInstance
  (blockEmbed4 supported_blockEmbed4 blockEmbed4_mul blockEmbed4_one
    triPos triPos_isSome_iff triOfEdge triPos_triOfEdge triOfEdge_triPos
    starTri triHasVert starTri_inj triHasVert_iff_mem_starTri)

variable {K : Type*} [Field K]

/-! ### Edge-dependent `3 × 3` blocks and `6 × 6` local equation -/

/-- The `(2, 2)` entry `f_e(c, d)` for each of the 10 edges of `K₅`:
`((0,1):1, (0,2):c, (0,3):c, (0,4):d, (1,2):d, (1,3):1, (1,4):c+d, (2,3):d, (2,4):1, (3,4):c+d)`. -/
def edgeE (e : Edge 4) (l : K × K) : K :=
  match e.1.1.val, e.1.2.val with
  | 0, 1 => 1
  | 0, 2 => l.1
  | 0, 3 => l.1
  | 0, 4 => l.2
  | 1, 2 => l.2
  | 1, 3 => 1
  | 1, 4 => l.1 + l.2
  | 2, 3 => l.2
  | 2, 4 => 1
  | 3, 4 => l.1 + l.2
  | _, _ => 1

/-- Lower-triangular `3 × 3` matrix with entries `(1, c, d, e)`. -/
def triBlock (c d e : K) : Matrix (Fin 3) (Fin 3) K :=
  !![1, 0, 0; c, d, 0; 0, 0, e]

/-- The edge-dependent `3 × 3` block on edge `e : Edge 4` at label `l = (c, d)`. -/
def nonSharedBlock (e : Edge 4) (l : K × K) : Matrix (Fin 3) (Fin 3) K :=
  triBlock l.1 l.2 (edgeE e l)

/-- Embedded `10 × 10` matrix factor on edge `e : Edge 4` at label `l = (c, d)`. -/
def nonSharedFactor (e : Edge 4) (l : K × K) : Matrix (Tri 4) (Tri 4) K :=
  blockEmbed4 e (nonSharedBlock e l)

/-- `triBlock` determinant is `d * e`. -/
theorem det_triBlock (c d e : K) : (triBlock c d e).det = d * e := by
  simp [triBlock, Matrix.det_fin_three]

/-- Explicit inverse of `triBlock c d e` when `d ≠ 0` and `e ≠ 0`. -/
theorem triBlock_inv {c d e : K} (hd : d ≠ 0) (he : e ≠ 0) :
    (triBlock c d e)⁻¹ = triBlock (-c / d) d⁻¹ e⁻¹ := by
  refine Matrix.inv_eq_right_inv ?_
  ext i j
  fin_cases i <;> fin_cases j <;>
    (simp [triBlock, Matrix.mul_apply, Fin.sum_univ_three]; try field_simp [hd, he]; try ring)

/-- `blockEmbed4` preserves inverses of invertible `3 × 3` matrices. -/
theorem blockEmbed4_inv (e : Edge 4) {M : Matrix (Fin 3) (Fin 3) K} (hM : M.det ≠ 0) :
    (blockEmbed4 e M)⁻¹ = blockEmbed4 e M⁻¹ := by
  refine Matrix.inv_eq_right_inv ?_
  rw [← blockEmbed4_mul, Matrix.mul_nonsing_inv M (isUnit_iff_ne_zero.mpr hM), blockEmbed4_one]

/-- `blockEmbed4 e M` is invertible when `M` is invertible. -/
theorem det_blockEmbed4_ne_zero (e : Edge 4) {M : Matrix (Fin 3) (Fin 3) K} (hM : M.det ≠ 0) :
    (blockEmbed4 e M).det ≠ 0 := by
  have h1 : blockEmbed4 e M * blockEmbed4 e M⁻¹ = 1 := by
    rw [← blockEmbed4_mul, Matrix.mul_nonsing_inv M (isUnit_iff_ne_zero.mpr hM), blockEmbed4_one]
  intro h0
  have hd := congrArg Matrix.det h1
  rw [det_mul, h0, zero_mul, det_one] at hd
  exact zero_ne_one hd

/-- Diagonal entries of `blockEmbed4 e (triBlock c d e')` are nonzero whenever `d ≠ 0` and `e' ≠ 0`. -/
theorem blockEmbed4_triBlock_diag_ne_zero (e : Edge 4) {c d e' : K} (hd : d ≠ 0) (he' : e' ≠ 0)
    (t : Tri 4) : blockEmbed4 e (triBlock c d e') t t ≠ 0 := by
  simp only [blockEmbed4, Matrix.of_apply]
  cases triPos e t with
  | none => simp
  | some r => fin_cases r <;> simp [triBlock, hd, he']

/-- A state `x : State 4 (K × K)` whose blocks all have `d ≠ 0` and `edgeE e ≠ 0` embeds into
`OmegaN`. -/
theorem omegaN_nonShared (x : State 4 (K × K))
    (hd : ∀ e, (x e).2 ≠ 0) (he : ∀ e, edgeE e (x e) ≠ 0) :
    OmegaN (fun e ↦ nonSharedFactor e (x e)) := by
  refine ⟨fun e ↦ supported_blockEmbed4 e _, fun e ↦ ?_,
    fun t ↦ blockEmbed4_triBlock_diag_ne_zero t.ac (hd t.ac) (he t.ac) t,
    fun t ↦ ?_,
    fun t ↦ blockEmbed4_triBlock_diag_ne_zero t.bc (hd t.bc) (he t.bc) t,
    fun t ↦ ?_⟩
  · exact det_blockEmbed4_ne_zero e (by rw [nonSharedBlock, det_triBlock]; exact mul_ne_zero (hd e) (he e))
  · have hdet : (nonSharedBlock t.ac (x t.ac)).det ≠ 0 := by
      rw [nonSharedBlock, det_triBlock]; exact mul_ne_zero (hd t.ac) (he t.ac)
    rw [nonSharedFactor, blockEmbed4_inv t.ac hdet, nonSharedBlock, triBlock_inv (hd t.ac) (he t.ac)]
    exact blockEmbed4_triBlock_diag_ne_zero t.ac (inv_ne_zero (hd t.ac)) (inv_ne_zero (he t.ac)) t
  · have hdet : (nonSharedBlock t.bc (x t.bc)).det ≠ 0 := by
      rw [nonSharedBlock, det_triBlock]; exact mul_ne_zero (hd t.bc) (he t.bc)
    rw [nonSharedFactor, blockEmbed4_inv t.bc hdet, nonSharedBlock, triBlock_inv (hd t.bc) (he t.bc)]
    exact blockEmbed4_triBlock_diag_ne_zero t.bc (inv_ne_zero (hd t.bc)) (inv_ne_zero (he t.bc)) t

/-- Factors on disjoint edges commute. -/
theorem disjointCommute_nonShared : DisjointCommute (nonSharedFactor (K := K)) :=
  fun e f hef _ _ ↦ commute_of_disjoint hef (supported_blockEmbed4 e _) (supported_blockEmbed4 f _)

/-! ### Non-shared bridge from `NSimplex` star relation to `6 × 6` local equation -/

private theorem blockDiag_starEdge (v : Fin 5) (k : Fin 4) (M : Matrix (Fin 3) (Fin 3) K)
    (i j : Tri 4) (h : triHasVert v i ≠ triHasVert v j) :
    blockEmbed4 (starEdge v k) M i j = 0 := by
  have hnot : ¬ (Contains (starEdge v k) i ∧ Contains (starEdge v k) j) := by
    revert v k i j h; decide
  rw [supported_blockEmbed4 (starEdge v k) M i j hnot]
  exact Matrix.one_apply_ne (fun heq ↦ h (congrArg (triHasVert v) heq))

private theorem blockEmbed4_starEdge_outside (v : Fin 5) (k : Fin 4) (M : Matrix (Fin 3) (Fin 3) K)
    (i j : Tri 4) (hi : triHasVert v i = false ∨ triHasVert v j = false) :
    blockEmbed4 (starEdge v k) M i j = (1 : Matrix (Tri 4) (Tri 4) K) i j := by
  have hnot : ¬ (Contains (starEdge v k) i ∧ Contains (starEdge v k) j) := by
    revert v k i j hi; decide
  exact supported_blockEmbed4 (starEdge v k) M i j hnot

private theorem submatrix_mul_of_triHasVert (v : Fin 5) {P Q : Matrix (Tri 4) (Tri 4) K}
    (hP : ∀ i j, triHasVert v i ≠ triHasVert v j → P i j = 0) :
    (P * Q).submatrix (starTri v) (starTri v) =
      P.submatrix (starTri v) (starTri v) * Q.submatrix (starTri v) (starTri v) := by
  ext i j
  simp only [Matrix.submatrix_apply, Matrix.mul_apply]
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image (starTri v))),
    Finset.sum_image (fun a _ b _ h ↦ starTri_inj v h)]
  intro k _ hk
  have hti : triHasVert v (starTri v i) = true :=
    (triHasVert_iff_mem_starTri v _).mpr (Finset.mem_image_of_mem _ (Finset.mem_univ i))
  have htk : triHasVert v k ≠ true := fun ht ↦ hk ((triHasVert_iff_mem_starTri v k).mp ht)
  rw [hP (starTri v i) k (by rw [hti]; exact htk.symm), zero_mul]

private theorem mul_outside_eq_one (v : Fin 5) {P Q : Matrix (Tri 4) (Tri 4) K}
    (hP : ∀ i j, triHasVert v i = false ∨ triHasVert v j = false →
      P i j = (1 : Matrix (Tri 4) (Tri 4) K) i j)
    (hQ : ∀ i j, triHasVert v i = false ∨ triHasVert v j = false →
      Q i j = (1 : Matrix (Tri 4) (Tri 4) K) i j)
    (i j : Tri 4) (hij : triHasVert v i = false ∨ triHasVert v j = false) :
    (P * Q) i j = (1 : Matrix (Tri 4) (Tri 4) K) i j := by
  rw [Matrix.mul_apply]
  rcases hij with hi | hj
  · have hP' : ∀ k, P i k = (1 : Matrix (Tri 4) (Tri 4) K) i k := fun k ↦ hP i k (Or.inl hi)
    simp only [hP', Matrix.one_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
      Finset.mem_univ, ↓reduceIte]
    exact hQ i j (Or.inl hi)
  · have hQ' : ∀ k, Q k j = (1 : Matrix (Tri 4) (Tri 4) K) k j := fun k ↦ hQ k j (Or.inr hj)
    simp only [hQ', Matrix.one_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte]
    exact hP i j (Or.inr hj)

private theorem triPos_starEdge_zero : ∀ (v : Fin 5) (p : Fin 6),
    triPos (starEdge v 0) (starTri v p) = ![some 0, some 1, some 2, none, none, none] p := by
  decide

private theorem triPos_starEdge_one : ∀ (v : Fin 5) (p : Fin 6),
    triPos (starEdge v 1) (starTri v p) = ![some 0, none, none, some 1, some 2, none] p := by
  decide

private theorem triPos_starEdge_two : ∀ (v : Fin 5) (p : Fin 6),
    triPos (starEdge v 2) (starTri v p) = ![none, some 0, none, some 1, none, some 2] p := by
  decide

private theorem triPos_starEdge_three : ∀ (v : Fin 5) (p : Fin 6),
    triPos (starEdge v 3) (starTri v p) = ![none, none, some 0, none, some 1, some 2] p := by
  decide

private theorem submatrix_starEdge_zero (v : Fin 5) (M : Matrix (Fin 3) (Fin 3) K) :
    (blockEmbed4 (starEdge v 0) M).submatrix (starTri v) (starTri v) = emb123 M := by
  ext i j
  simp only [Matrix.submatrix_apply, blockEmbed4, Matrix.of_apply, triPos_starEdge_zero]
  fin_cases i <;> fin_cases j <;> simp [emb123, (starTri_inj v).eq_iff]

private theorem submatrix_starEdge_one (v : Fin 5) (M : Matrix (Fin 3) (Fin 3) K) :
    (blockEmbed4 (starEdge v 1) M).submatrix (starTri v) (starTri v) = emb145 M := by
  ext i j
  simp only [Matrix.submatrix_apply, blockEmbed4, Matrix.of_apply, triPos_starEdge_one]
  fin_cases i <;> fin_cases j <;> simp [emb145, (starTri_inj v).eq_iff]

private theorem submatrix_starEdge_two (v : Fin 5) (M : Matrix (Fin 3) (Fin 3) K) :
    (blockEmbed4 (starEdge v 2) M).submatrix (starTri v) (starTri v) = emb246 M := by
  ext i j
  simp only [Matrix.submatrix_apply, blockEmbed4, Matrix.of_apply, triPos_starEdge_two]
  fin_cases i <;> fin_cases j <;> simp [emb246, (starTri_inj v).eq_iff]

private theorem submatrix_starEdge_three (v : Fin 5) (M : Matrix (Fin 3) (Fin 3) K) :
    (blockEmbed4 (starEdge v 3) M).submatrix (starTri v) (starTri v) = emb356 M := by
  ext i j
  simp only [Matrix.submatrix_apply, blockEmbed4, Matrix.of_apply, triPos_starEdge_three]
  fin_cases i <;> fin_cases j <;> simp [emb356, (starTri_inj v).eq_iff]

/-- Exact `6 × 6` local relation for a general edge-dependent `3 × 3` family `B`. -/
theorem starRel4_iff_emb6 {X : Type*} (B : Edge 4 → X → Matrix (Fin 3) (Fin 3) K)
    (v : Fin 5) (q q' : Fin 4 → X) :
    (List.ofFn fun k ↦ blockEmbed4 (starEdge v k) (B (starEdge v k) (q k))).reverse.prod =
      (List.ofFn fun k ↦ blockEmbed4 (starEdge v k) (B (starEdge v k) (q' k))).prod ↔
      emb356 (B (starEdge v 3) (q 3)) * emb246 (B (starEdge v 2) (q 2)) *
        emb145 (B (starEdge v 1) (q 1)) * emb123 (B (starEdge v 0) (q 0)) =
      emb123 (B (starEdge v 0) (q' 0)) * emb145 (B (starEdge v 1) (q' 1)) *
        emb246 (B (starEdge v 2) (q' 2)) * emb356 (B (starEdge v 3) (q' 3)) := by
  have hs2 : (Fin.succ 2 : Fin 4) = 3 := rfl
  simp only [List.ofFn_succ, List.ofFn_zero, List.reverse_cons, List.reverse_nil,
    List.nil_append, List.cons_append, List.prod_cons, List.prod_nil, mul_one,
    Fin.succ_zero_eq_one, Fin.succ_one_eq_two, hs2]
  set E0' := blockEmbed4 (starEdge v 0) (B (starEdge v 0) (q' 0))
  set E1' := blockEmbed4 (starEdge v 1) (B (starEdge v 1) (q' 1))
  set E2' := blockEmbed4 (starEdge v 2) (B (starEdge v 2) (q' 2))
  set E3' := blockEmbed4 (starEdge v 3) (B (starEdge v 3) (q' 3))
  set E0 := blockEmbed4 (starEdge v 0) (B (starEdge v 0) (q 0))
  set E1 := blockEmbed4 (starEdge v 1) (B (starEdge v 1) (q 1))
  set E2 := blockEmbed4 (starEdge v 2) (B (starEdge v 2) (q 2))
  set E3 := blockEmbed4 (starEdge v 3) (B (starEdge v 3) (q 3))
  have bd : ∀ (k : Fin 4) (M : Matrix (Fin 3) (Fin 3) K) (i j : Tri 4),
      triHasVert v i ≠ triHasVert v j → blockEmbed4 (starEdge v k) M i j = 0 :=
    fun k M ↦ blockDiag_starEdge v k M
  have out : ∀ (k : Fin 4) (M : Matrix (Fin 3) (Fin 3) K) (i j : Tri 4),
      triHasVert v i = false ∨ triHasVert v j = false →
        blockEmbed4 (starEdge v k) M i j = (1 : Matrix (Tri 4) (Tri 4) K) i j :=
    fun k M ↦ blockEmbed4_starEdge_outside v k M
  have hsubR : (E0' * (E1' * (E2' * E3'))).submatrix (starTri v) (starTri v) =
      emb123 (B (starEdge v 0) (q' 0)) * emb145 (B (starEdge v 1) (q' 1)) *
        emb246 (B (starEdge v 2) (q' 2)) * emb356 (B (starEdge v 3) (q' 3)) := by
    rw [submatrix_mul_of_triHasVert v (bd 0 _), submatrix_mul_of_triHasVert v (bd 1 _),
      submatrix_mul_of_triHasVert v (bd 2 _),
      submatrix_starEdge_zero, submatrix_starEdge_one, submatrix_starEdge_two,
      submatrix_starEdge_three]
    simp only [mul_assoc]
  have hsubL : (E3 * (E2 * (E1 * E0))).submatrix (starTri v) (starTri v) =
      emb356 (B (starEdge v 3) (q 3)) * emb246 (B (starEdge v 2) (q 2)) *
        emb145 (B (starEdge v 1) (q 1)) * emb123 (B (starEdge v 0) (q 0)) := by
    rw [submatrix_mul_of_triHasVert v (bd 3 _), submatrix_mul_of_triHasVert v (bd 2 _),
      submatrix_mul_of_triHasVert v (bd 1 _),
      submatrix_starEdge_zero, submatrix_starEdge_one, submatrix_starEdge_two,
      submatrix_starEdge_three]
    simp only [mul_assoc]
  have houtL : ∀ i j, triHasVert v i = false ∨ triHasVert v j = false →
      (E3 * (E2 * (E1 * E0))) i j = (1 : Matrix (Tri 4) (Tri 4) K) i j :=
    mul_outside_eq_one v (out 3 _) (mul_outside_eq_one v (out 2 _) (mul_outside_eq_one v (out 1 _) (out 0 _)))
  have houtR : ∀ i j, triHasVert v i = false ∨ triHasVert v j = false →
      (E0' * (E1' * (E2' * E3'))) i j = (1 : Matrix (Tri 4) (Tri 4) K) i j :=
    mul_outside_eq_one v (out 0 _) (mul_outside_eq_one v (out 1 _) (mul_outside_eq_one v (out 2 _) (out 3 _)))
  constructor
  · intro h
    rw [← hsubL, ← hsubR, h]
  · intro h
    ext i j
    by_cases hi : triHasVert v i = true
    · by_cases hj : triHasVert v j = true
      · obtain ⟨a, -, rfl⟩ := Finset.mem_image.mp ((triHasVert_iff_mem_starTri v i).mp hi)
        obtain ⟨b, -, rfl⟩ := Finset.mem_image.mp ((triHasVert_iff_mem_starTri v j).mp hj)
        have h' := congrFun (congrFun h a) b
        rw [← hsubL, ← hsubR] at h'
        exact h'
      · have hjf : triHasVert v j = false := Bool.eq_false_iff.mpr hj
        rw [houtL i j (Or.inr hjf), houtR i j (Or.inr hjf)]
    · have hif : triHasVert v i = false := Bool.eq_false_iff.mpr hi
      rw [houtL i j (Or.inl hif), houtR i j (Or.inl hif)]

private theorem emb6_triBlock_lhs (xc xd ex yc yd ey zc zd ez tc td et : K) :
    emb356 (triBlock tc td et) * emb246 (triBlock zc zd ez) *
      emb145 (triBlock yc yd ey) * emb123 (triBlock xc xd ex) =
    !![1, 0, 0, 0, 0, 0;
       xc, xd, 0, 0, 0, 0;
       0, 0, ex, 0, 0, 0;
       xc * zc + yc * zd, xd * zc, 0, yd * zd, 0, 0;
       0, 0, ex * tc, 0, ey * td, 0;
       0, 0, 0, 0, 0, ez * et] := by
  have hL1 : emb356 (triBlock tc td et) * emb246 (triBlock zc zd ez) =
      !![1, 0, 0, 0, 0, 0;
         0, 1, 0, 0, 0, 0;
         0, 0, 1, 0, 0, 0;
         0, zc, 0, zd, 0, 0;
         0, 0, tc, 0, td, 0;
         0, 0, 0, 0, 0, ez * et] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      (simp [emb246, emb356, triBlock, Matrix.mul_apply, Fin.sum_univ_six]; try ring)
  have hL2 : emb145 (triBlock yc yd ey) * emb123 (triBlock xc xd ex) =
      !![1, 0, 0, 0, 0, 0;
         xc, xd, 0, 0, 0, 0;
         0, 0, ex, 0, 0, 0;
         yc, 0, 0, yd, 0, 0;
         0, 0, 0, 0, ey, 0;
         0, 0, 0, 0, 0, 1] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [emb123, emb145, triBlock, Matrix.mul_apply, Fin.sum_univ_six]
  rw [mul_assoc (emb356 _ * emb246 _), hL1, hL2]
  ext i j
  fin_cases i <;> fin_cases j <;>
    (simp [Matrix.mul_apply, Fin.sum_univ_six]; try ring)

private theorem emb6_triBlock_rhs (uc ud eu vc vd ev wc wd ew rc rd er : K) :
    emb123 (triBlock uc ud eu) * emb145 (triBlock vc vd ev) *
      emb246 (triBlock wc wd ew) * emb356 (triBlock rc rd er) =
    !![1, 0, 0, 0, 0, 0;
       uc, ud, 0, 0, 0, 0;
       0, 0, eu, 0, 0, 0;
       vc, vd * wc, 0, vd * wd, 0, 0;
       0, 0, ev * rc, 0, ev * rd, 0;
       0, 0, 0, 0, 0, ew * er] := by
  have hR1 : emb123 (triBlock uc ud eu) * emb145 (triBlock vc vd ev) =
      !![1, 0, 0, 0, 0, 0;
         uc, ud, 0, 0, 0, 0;
         0, 0, eu, 0, 0, 0;
         vc, 0, 0, vd, 0, 0;
         0, 0, 0, 0, ev, 0;
         0, 0, 0, 0, 0, 1] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [emb123, emb145, triBlock, Matrix.mul_apply, Fin.sum_univ_six]
  have hR2 : emb246 (triBlock wc wd ew) * emb356 (triBlock rc rd er) =
      !![1, 0, 0, 0, 0, 0;
         0, 1, 0, 0, 0, 0;
         0, 0, 1, 0, 0, 0;
         0, wc, 0, wd, 0, 0;
         0, 0, rc, 0, rd, 0;
         0, 0, 0, 0, 0, ew * er] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [emb246, emb356, triBlock, Matrix.mul_apply, Fin.sum_univ_six]
  rw [mul_assoc (emb123 _ * emb145 _), hR1, hR2]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_six]

/-- Scalar equivalence of the `6 × 6` equation for arbitrary lower-triangular `triBlock` tuples. -/
theorem emb6_triBlock_iff (xc xd ex yc yd ey zc zd ez tc td et
    uc ud eu vc vd ev wc wd ew rc rd er : K) :
    emb356 (triBlock tc td et) * emb246 (triBlock zc zd ez) *
      emb145 (triBlock yc yd ey) * emb123 (triBlock xc xd ex) =
    emb123 (triBlock uc ud eu) * emb145 (triBlock vc vd ev) *
      emb246 (triBlock wc wd ew) * emb356 (triBlock rc rd er) ↔
    uc = xc ∧ ud = xd ∧ eu = ex ∧
      vc = xc * zc + yc * zd ∧
      vd * wc = xd * zc ∧ vd * wd = yd * zd ∧
      ev * rc = ex * tc ∧ ev * rd = ey * td ∧
      ew * er = ez * et := by
  rw [emb6_triBlock_lhs, emb6_triBlock_rhs]
  constructor
  · intro h
    have h10 := congrFun (congrFun h 1) 0
    have h11 := congrFun (congrFun h 1) 1
    have h22 := congrFun (congrFun h 2) 2
    have h30 := congrFun (congrFun h 3) 0
    have h31 := congrFun (congrFun h 3) 1
    have h33 := congrFun (congrFun h 3) 3
    have h42 := congrFun (congrFun h 4) 2
    have h44 := congrFun (congrFun h 4) 4
    have h55 := congrFun (congrFun h 5) 5
    simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h10 h11 h22 h30 h31 h33 h42 h44 h55
    exact ⟨h10.symm, h11.symm, h22.symm, h30.symm, h31.symm, h33.symm, h42.symm, h44.symm, h55.symm⟩
  · rintro ⟨rfl, rfl, rfl, rfl, h31, h33, h42, h44, h55⟩
    ext i j
    fin_cases i <;> fin_cases j <;> simp [h31, h33, h42, h44, h55]

/-! ### Explicit rational forward and inverse star maps at all 5 vertices -/

/-- Forward rational star map at each vertex `v : Fin 5`. -/
def starMap (v : Fin 5) (q : Fin 4 → K × K) : Fin 4 → K × K :=
  let (xc, xd) := q 0
  let (yc, yd) := q 1
  let (zc, zd) := q 2
  let (tc, td) := q 3
  let vc := xc * zc + yc * zd
  match v with
  | ⟨0, _⟩ =>
    ![(xc, xd), (vc, xd * yc / vc), (zc * vc / yc, yd * zd * vc / (xd * yc)),
      (tc / vc, td * yc / vc)]
  | ⟨1, _⟩ =>
    let s := tc + td
    let den := tc + td * yd
    ![(xc, xd), (vc, den / s), (xd * zc * s / den, yd * zd * s / den),
      (tc * s / den, td * yd * s / den)]
  | ⟨2, _⟩ =>
    ![(xc, xd), (vc, yd), (xd * zc / yd, zd), (tc * xc / yd, td)]
  | ⟨3, _⟩ =>
    let s := tc + td
    let num := tc * xc + td
    ![(xc, xd), (vc, yd * num / s), (xd * zc * s / (yd * num), zd * s / num), (tc * xc, td)]
  | ⟨4, _⟩ =>
    let s := tc + td
    let a := tc * xd + td * (yc + yd)
    let vd := a / s - vc
    ![(xc, xd), (vc, vd), (xd * zc / vd, yd * zd / vd),
      (tc * xd * s / a, td * (yc + yd) * s / a)]

/-- Nondegeneracy domain for forward uniqueness at vertex `v : Fin 5`. -/
def starDom (v : Fin 5) (q : Fin 4 → K × K) : Prop :=
  let (xc, xd) := q 0
  let (yc, yd) := q 1
  let (zc, zd) := q 2
  let (tc, td) := q 3
  let vc := xc * zc + yc * zd
  match v with
  | ⟨0, _⟩ => xd ≠ 0 ∧ yc ≠ 0 ∧ zc ≠ 0 ∧ td ≠ 0 ∧ vc ≠ 0
  | ⟨1, _⟩ => tc + td ≠ 0 ∧ tc + td * yd ≠ 0
  | ⟨2, _⟩ => yd ≠ 0 ∧ zd ≠ 0
  | ⟨3, _⟩ => yd ≠ 0 ∧ zd ≠ 0 ∧ tc + td ≠ 0 ∧ tc * xc + td ≠ 0
  | ⟨4, _⟩ => tc + td ≠ 0 ∧ tc * xd + td * (yc + yd) ≠ 0 ∧
      (tc * xd + td * (yc + yd)) / (tc + td) - vc ≠ 0

/-- Inverse rational star map at each vertex `v : Fin 5`. -/
def starInvMap (v : Fin 5) (q' : Fin 4 → K × K) : Fin 4 → K × K :=
  let (uc, ud) := q' 0
  let (vc, vd) := q' 1
  let (wc, wd) := q' 2
  let (rc, rd) := q' 3
  let det := ud * vc - uc * vd * wc
  match v with
  | ⟨0, _⟩ =>
    ![(uc, ud), (vc * vd / ud, vc * vd ^ 2 * wd / det), (vd * wc / ud, det / (vc * vd)),
      (rc * vc, rd * ud / vd)]
  | ⟨1, _⟩ =>
    let b := rc + rd - rc * vd
    ![(uc, ud), (rd * det / (ud * wd * b), rd * vd / b), (vd * wc / ud, wd * b / rd),
      (rc * vd, b)]
  | ⟨2, _⟩ =>
    ![(uc, ud), (det / (ud * wd), vd), (vd * wc / ud, wd), (rc * vd / uc, rd)]
  | ⟨3, _⟩ =>
    let b := rc + rd * uc
    let s := rc + rd
    ![(uc, ud), (b * det / (uc * ud * wd * s), vd * b / (uc * s)),
      (vd * wc / ud, uc * wd * s / b), (rc / uc, rd)]
  | ⟨4, _⟩ =>
    let sv := vc + vd
    let b := (rc + rd) * ud - rc * sv
    let d4 := det + ud * vd * wd
    ![(uc, ud), (rd * ud * sv * det / (d4 * b), rd * ud ^ 2 * vd * wd * sv / (d4 * b)),
      (vd * wc / ud, d4 * b / (rd * ud ^ 2 * sv)), (rc * sv / ud, b / ud)]

/-- Nondegeneracy domain for inverse uniqueness at vertex `v : Fin 5`. -/
def starInvDom (v : Fin 5) (q' : Fin 4 → K × K) : Prop :=
  let (uc, ud) := q' 0
  let (vc, vd) := q' 1
  let (wc, wd) := q' 2
  let (rc, rd) := q' 3
  let det := ud * vc - uc * vd * wc
  match v with
  | ⟨0, _⟩ => ud ≠ 0 ∧ vc ≠ 0 ∧ vd ≠ 0 ∧ wc ≠ 0 ∧ rd ≠ 0 ∧ det ≠ 0
  | ⟨1, _⟩ => ud ≠ 0 ∧ vd ≠ 0 ∧ wd ≠ 0 ∧ rd ≠ 0 ∧ rc + rd - rc * vd ≠ 0
  | ⟨2, _⟩ => uc ≠ 0 ∧ ud ≠ 0 ∧ vd ≠ 0 ∧ wd ≠ 0
  | ⟨3, _⟩ => uc ≠ 0 ∧ ud ≠ 0 ∧ wd ≠ 0 ∧ rc + rd ≠ 0 ∧ rc + rd * uc ≠ 0
  | ⟨4, _⟩ => ud ≠ 0 ∧ rd ≠ 0 ∧ vc + vd ≠ 0 ∧
      (rc + rd) * ud - rc * (vc + vd) ≠ 0 ∧ det + ud * vd * wd ≠ 0

private theorem edgeE_star0 :
    (∀ a b : K, edgeE (starEdge ⟨0, by decide⟩ 0) (a, b) = 1) ∧
    (∀ a b : K, edgeE (starEdge ⟨0, by decide⟩ 1) (a, b) = a) ∧
    (∀ a b : K, edgeE (starEdge ⟨0, by decide⟩ 2) (a, b) = a) ∧
    (∀ a b : K, edgeE (starEdge ⟨0, by decide⟩ 3) (a, b) = b) :=
  ⟨fun _ _ ↦ rfl, fun _ _ ↦ rfl, fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩

private theorem edgeE_star1 :
    (∀ a b : K, edgeE (starEdge ⟨1, by decide⟩ 0) (a, b) = 1) ∧
    (∀ a b : K, edgeE (starEdge ⟨1, by decide⟩ 1) (a, b) = b) ∧
    (∀ a b : K, edgeE (starEdge ⟨1, by decide⟩ 2) (a, b) = 1) ∧
    (∀ a b : K, edgeE (starEdge ⟨1, by decide⟩ 3) (a, b) = a + b) :=
  ⟨fun _ _ ↦ rfl, fun _ _ ↦ rfl, fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩

private theorem edgeE_star2 :
    (∀ a b : K, edgeE (starEdge ⟨2, by decide⟩ 0) (a, b) = a) ∧
    (∀ a b : K, edgeE (starEdge ⟨2, by decide⟩ 1) (a, b) = b) ∧
    (∀ a b : K, edgeE (starEdge ⟨2, by decide⟩ 2) (a, b) = b) ∧
    (∀ a b : K, edgeE (starEdge ⟨2, by decide⟩ 3) (a, b) = 1) :=
  ⟨fun _ _ ↦ rfl, fun _ _ ↦ rfl, fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩

private theorem edgeE_star3 :
    (∀ a b : K, edgeE (starEdge ⟨3, by decide⟩ 0) (a, b) = a) ∧
    (∀ a b : K, edgeE (starEdge ⟨3, by decide⟩ 1) (a, b) = 1) ∧
    (∀ a b : K, edgeE (starEdge ⟨3, by decide⟩ 2) (a, b) = b) ∧
    (∀ a b : K, edgeE (starEdge ⟨3, by decide⟩ 3) (a, b) = a + b) :=
  ⟨fun _ _ ↦ rfl, fun _ _ ↦ rfl, fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩

private theorem edgeE_star4 :
    (∀ a b : K, edgeE (starEdge ⟨4, by decide⟩ 0) (a, b) = b) ∧
    (∀ a b : K, edgeE (starEdge ⟨4, by decide⟩ 1) (a, b) = a + b) ∧
    (∀ a b : K, edgeE (starEdge ⟨4, by decide⟩ 2) (a, b) = 1) ∧
    (∀ a b : K, edgeE (starEdge ⟨4, by decide⟩ 3) (a, b) = a + b) :=
  ⟨fun _ _ ↦ rfl, fun _ _ ↦ rfl, fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩

private theorem funext_fin4 {α : Type*} {f g : Fin 4 → α}
    (h0 : f 0 = g 0) (h1 : f 1 = g 1) (h2 : f 2 = g 2) (h3 : f 3 = g 3) : f = g := by
  funext k; fin_cases k <;> assumption

/-- **Forward uniqueness (`LocalIff`) at every vertex `v : Fin 5`**: on `starDom v`, the `NSimplex`
star relation holds iff `q' = starMap v q`. -/
theorem nonShared_local_iff (v : Fin 5) (q q' : Fin 4 → K × K) (hdom : starDom v q) :
    (List.ofFn fun k ↦ nonSharedFactor (starEdge v k) (q k)).reverse.prod =
      (List.ofFn fun k ↦ nonSharedFactor (starEdge v k) (q' k)).prod ↔
      q' = starMap v q := by
  rw [show (fun k ↦ nonSharedFactor (starEdge v k) (q k)) =
      (fun k ↦ blockEmbed4 (starEdge v k) (nonSharedBlock (starEdge v k) (q k))) from rfl,
    show (fun k ↦ nonSharedFactor (starEdge v k) (q' k)) =
      (fun k ↦ blockEmbed4 (starEdge v k) (nonSharedBlock (starEdge v k) (q' k))) from rfl,
    starRel4_iff_emb6 nonSharedBlock v q q']
  simp only [nonSharedBlock]
  rw [emb6_triBlock_iff]
  rcases hq0 : q 0 with ⟨xc, xd⟩
  rcases hq1 : q 1 with ⟨yc, yd⟩
  rcases hq2 : q 2 with ⟨zc, zd⟩
  rcases hq3 : q 3 with ⟨tc, td⟩
  rcases hq0' : q' 0 with ⟨uc, ud⟩
  rcases hq1' : q' 1 with ⟨vc, vd⟩
  rcases hq2' : q' 2 with ⟨wc, wd⟩
  rcases hq3' : q' 3 with ⟨rc, rd⟩
  fin_cases v
  · -- v = 0: ('1', 'c', 'c', 'd')
    have ⟨e0, e1, e2, e3⟩ := edgeE_star0 (K := K)
    simp only [hq0, hq1, hq2, hq3, e0, e1, e2, e3, starDom, starMap] at hdom ⊢
    obtain ⟨hxd, hyc, hzc, htd, hvc⟩ := hdom
    constructor
    · rintro ⟨huc, hud, -, hvc_eq, hvwc, hvwd, hrc, hrd, hwr⟩
      rw [hvc_eq] at hrc hrd
      have hrc' : rc = tc / (xc * zc + yc * zd) := eq_div_of_mul_eq hvc (by linear_combination hrc)
      have hrd' : rd = td * yc / (xc * zc + yc * zd) := eq_div_of_mul_eq hvc (by linear_combination hrd)
      have hwc' : wc = zc * (xc * zc + yc * zd) / yc := by
        rw [hrd'] at hwr
        have := congrArg (· * (xc * zc + yc * zd)) hwr
        field_simp [hvc, htd] at this
        exact eq_div_of_mul_eq hyc (by linear_combination this)
      have hvd' : vd = xd * yc / (xc * zc + yc * zd) := by
        rw [hwc'] at hvwc
        have := congrArg (· * yc) hvwc
        field_simp [hyc, hzc] at this
        exact eq_div_of_mul_eq hvc (by linear_combination this)
      have hwd' : wd = yd * zd * (xc * zc + yc * zd) / (xd * yc) := by
        rw [hvd'] at hvwd
        have h1 : xd * yc * wd = yd * zd * (xc * zc + yc * zd) := by
          have := congrArg (· * (xc * zc + yc * zd)) hvwd
          field_simp [hvc] at this; linear_combination this
        exact eq_div_of_mul_eq (mul_ne_zero hxd hyc) (by linear_combination h1)
      refine funext_fin4 ?_ ?_ ?_ ?_ <;>
        simp [hq0', hq1', hq2', hq3', huc, hud, hvc_eq, hrc', hrd', hwc', hvd', hwd']
    · intro h
      have h0 := congrFun h 0; have h1 := congrFun h 1; have h2 := congrFun h 2; have h3 := congrFun h 3
      simp only [hq0', hq1', hq2', hq3', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        Prod.mk.injEq] at h0 h1 h2 h3
      rcases h0 with ⟨rfl, rfl⟩; rcases h1 with ⟨rfl, rfl⟩
      rcases h2 with ⟨rfl, rfl⟩; rcases h3 with ⟨rfl, rfl⟩
      have hvc' : zc * uc + yc * zd ≠ 0 := by rwa [mul_comm]
      refine ⟨rfl, rfl, trivial, rfl, ?_, ?_, ?_, ?_, ?_⟩ <;> (field_simp [hxd, hyc, hvc, hvc']; try ring)
  · -- v = 1: ('1', 'd', '1', 'c+d')
    have ⟨e0, e1, e2, e3⟩ := edgeE_star1 (K := K)
    simp only [hq0, hq1, hq2, hq3, e0, e1, e2, e3, starDom, starMap] at hdom ⊢
    obtain ⟨hs, hden⟩ := hdom
    constructor
    · rintro ⟨huc, hud, -, hvc_eq, hvwc, hvwd, hrc, hrd, hwr⟩
      have hsum : vd * (rc + rd) = tc + td * yd := by linear_combination hrc + hrd
      have hvd' : vd = (tc + td * yd) / (tc + td) := by
        simp only [one_mul] at hwr; rw [hwr] at hsum
        exact eq_div_of_mul_eq hs (by linear_combination hsum)
      have hwc' : wc = xd * zc * (tc + td) / (tc + td * yd) := by
        rw [hvd'] at hvwc; field_simp [hs, hden] at hvwc ⊢; linear_combination hvwc
      have hwd' : wd = yd * zd * (tc + td) / (tc + td * yd) := by
        rw [hvd'] at hvwd; field_simp [hs, hden] at hvwd ⊢; linear_combination hvwd
      have hrc' : rc = tc * (tc + td) / (tc + td * yd) := by
        rw [hvd'] at hrc; field_simp [hs, hden] at hrc ⊢; linear_combination hrc
      have hrd' : rd = td * yd * (tc + td) / (tc + td * yd) := by
        rw [hvd'] at hrd; field_simp [hs, hden] at hrd ⊢; linear_combination hrd
      refine funext_fin4 ?_ ?_ ?_ ?_ <;>
        simp [hq0', hq1', hq2', hq3', huc, hud, hvc_eq, hvd', hwc', hwd', hrc', hrd']
    · intro h
      have h0 := congrFun h 0; have h1 := congrFun h 1; have h2 := congrFun h 2; have h3 := congrFun h 3
      simp only [hq0', hq1', hq2', hq3', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        Prod.mk.injEq] at h0 h1 h2 h3
      rcases h0 with ⟨rfl, rfl⟩; rcases h1 with ⟨rfl, rfl⟩
      rcases h2 with ⟨rfl, rfl⟩; rcases h3 with ⟨rfl, rfl⟩
      refine ⟨rfl, rfl, trivial, rfl, ?_, ?_, ?_, ?_, ?_⟩ <;> field_simp [hs, hden]
  · -- v = 2: ('c', 'd', 'd', '1')
    have ⟨e0, e1, e2, e3⟩ := edgeE_star2 (K := K)
    simp only [hq0, hq1, hq2, hq3, e0, e1, e2, e3, starDom, starMap] at hdom ⊢
    obtain ⟨hyd, hzd⟩ := hdom
    constructor
    · rintro ⟨huc, hud, -, hvc_eq, hvwc, hvwd, hrc, hrd, hwr⟩
      have hwd' : wd = zd := by linear_combination hwr
      have hvd' : vd = yd := mul_right_cancel₀ hzd (by rw [hwd'] at hvwd; exact hvwd)
      have hwc' : wc = xd * zc / yd := eq_div_of_mul_eq hyd (by rw [hvd'] at hvwc; linear_combination hvwc)
      have hrc' : rc = tc * xc / yd := eq_div_of_mul_eq hyd (by rw [hvd'] at hrc; linear_combination hrc)
      have hrd' : rd = td := mul_left_cancel₀ hyd (by rw [hvd'] at hrd; exact hrd)
      refine funext_fin4 ?_ ?_ ?_ ?_ <;>
        simp [hq0', hq1', hq2', hq3', huc, hud, hvc_eq, hvd', hwc', hwd', hrc', hrd']
    · intro h
      have h0 := congrFun h 0; have h1 := congrFun h 1; have h2 := congrFun h 2; have h3 := congrFun h 3
      simp only [hq0', hq1', hq2', hq3', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        Prod.mk.injEq] at h0 h1 h2 h3
      rcases h0 with ⟨rfl, rfl⟩; rcases h1 with ⟨rfl, rfl⟩
      rcases h2 with ⟨rfl, rfl⟩; rcases h3 with ⟨rfl, rfl⟩
      refine ⟨rfl, rfl, rfl, rfl, ?_, ?_, ?_, ?_, ?_⟩ <;> field_simp [hyd]
  · -- v = 3: ('c', '1', 'd', 'c+d')
    have ⟨e0, e1, e2, e3⟩ := edgeE_star3 (K := K)
    simp only [hq0, hq1, hq2, hq3, e0, e1, e2, e3, starDom, starMap] at hdom ⊢
    obtain ⟨hyd, hzd, hs, hnum⟩ := hdom
    constructor
    · rintro ⟨huc, hud, -, hvc_eq, hvwc, hvwd, hrc, hrd, hwr⟩
      have hrc' : rc = tc * xc := by linear_combination hrc
      have hrd' : rd = td := by linear_combination hrd
      have hwd' : wd = zd * (tc + td) / (tc * xc + td) := by
        rw [hrc', hrd'] at hwr
        exact eq_div_of_mul_eq hnum (by linear_combination hwr)
      have hvd' : vd = yd * (tc * xc + td) / (tc + td) := by
        rw [hwd'] at hvwd
        have := congrArg (· * (tc * xc + td)) hvwd
        field_simp [hnum, hzd] at this
        exact eq_div_of_mul_eq hs (by linear_combination this)
      have hwc' : wc = xd * zc * (tc + td) / (yd * (tc * xc + td)) := by
        rw [hvd'] at hvwc
        field_simp [hs, hyd, hnum] at hvwc ⊢; linear_combination hvwc
      refine funext_fin4 ?_ ?_ ?_ ?_ <;>
        simp [hq0', hq1', hq2', hq3', huc, hud, hvc_eq, hvd', hwc', hwd', hrc', hrd']
    · intro h
      have h0 := congrFun h 0; have h1 := congrFun h 1; have h2 := congrFun h 2; have h3 := congrFun h 3
      simp only [hq0', hq1', hq2', hq3', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        Prod.mk.injEq] at h0 h1 h2 h3
      rcases h0 with ⟨rfl, rfl⟩; rcases h1 with ⟨rfl, rfl⟩
      rcases h2 with ⟨rfl, rfl⟩; rcases h3 with ⟨rfl, rfl⟩
      refine ⟨rfl, rfl, rfl, rfl, ?_, ?_, ?_, ?_, ?_⟩ <;> field_simp [hyd, hs, hnum]
  · -- v = 4: ('d', 'c+d', '1', 'c+d')
    have ⟨e0, e1, e2, e3⟩ := edgeE_star4 (K := K)
    simp only [hq0, hq1, hq2, hq3, e0, e1, e2, e3, starDom, starMap] at hdom ⊢
    obtain ⟨hs, ha, hvd_ne⟩ := hdom
    set s := tc + td
    set a := tc * xd + td * (yc + yd)
    set vc₀ := xc * zc + yc * zd
    constructor
    · rintro ⟨huc, hud, -, hvc_eq, hvwc, hvwd, hrc, hrd, hwr⟩
      rw [hvc_eq] at hrc hrd
      have hsum : (vc₀ + vd) * (rc + rd) = a := by linear_combination hrc + hrd
      have hsv : vc₀ + vd = a / s := by
        simp only [one_mul] at hwr; rw [hwr] at hsum
        exact eq_div_of_mul_eq hs (by linear_combination hsum)
      have hvd' : vd = a / s - vc₀ := eq_sub_of_add_eq' hsv
      have hwc' : wc = xd * zc / (a / s - vc₀) :=
        eq_div_of_mul_eq hvd_ne (by rw [hvd'] at hvwc; linear_combination hvwc)
      have hwd' : wd = yd * zd / (a / s - vc₀) :=
        eq_div_of_mul_eq hvd_ne (by rw [hvd'] at hvwd; linear_combination hvwd)
      have hrc' : rc = tc * xd * s / a := by
        rw [hsv] at hrc; field_simp [hs, ha] at hrc ⊢; linear_combination hrc
      have hrd' : rd = td * (yc + yd) * s / a := by
        rw [hsv] at hrd; field_simp [hs, ha] at hrd ⊢; linear_combination hrd
      refine funext_fin4 ?_ ?_ ?_ ?_ <;>
        simp [hq0', hq1', hq2', hq3', huc, hud, hvc_eq, hvd', hwc', hwd', hrc', hrd']
    · intro h
      have h0 := congrFun h 0; have h1 := congrFun h 1; have h2 := congrFun h 2; have h3 := congrFun h 3
      simp only [hq0', hq1', hq2', hq3', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        Prod.mk.injEq] at h0 h1 h2 h3
      rcases h0 with ⟨rfl, rfl⟩; rcases h1 with ⟨rfl, rfl⟩
      rcases h2 with ⟨rfl, rfl⟩; rcases h3 with ⟨rfl, rfl⟩
      refine ⟨rfl, rfl, rfl, rfl, ?_, ?_, ?_, ?_, ?_⟩
      · exact mul_div_cancel₀ _ hvd_ne
      · exact mul_div_cancel₀ _ hvd_ne
      · have : vc₀ + (a / s - vc₀) = a / s := by ring
        rw [this]; field_simp [hs, ha]
      · have : vc₀ + (a / s - vc₀) = a / s := by ring
        rw [this]; field_simp [hs, ha]
      · simp only [one_mul]; field_simp [hs, ha]; ring

/-- **Inverse uniqueness at every vertex `v : Fin 5`**: on `starInvDom v`, the `NSimplex` star
relation holds iff `q = starInvMap v q'`. Together with `nonShared_local_iff`, every vertex map
is **two-sided birational**. -/
theorem nonShared_inv_local_iff (v : Fin 5) (q q' : Fin 4 → K × K) (hdom : starInvDom v q') :
    (List.ofFn fun k ↦ nonSharedFactor (starEdge v k) (q k)).reverse.prod =
      (List.ofFn fun k ↦ nonSharedFactor (starEdge v k) (q' k)).prod ↔
      q = starInvMap v q' := by
  rw [show (fun k ↦ nonSharedFactor (starEdge v k) (q k)) =
      (fun k ↦ blockEmbed4 (starEdge v k) (nonSharedBlock (starEdge v k) (q k))) from rfl,
    show (fun k ↦ nonSharedFactor (starEdge v k) (q' k)) =
      (fun k ↦ blockEmbed4 (starEdge v k) (nonSharedBlock (starEdge v k) (q' k))) from rfl,
    starRel4_iff_emb6 nonSharedBlock v q q']
  simp only [nonSharedBlock]
  rw [emb6_triBlock_iff]
  rcases hq0 : q 0 with ⟨xc, xd⟩
  rcases hq1 : q 1 with ⟨yc, yd⟩
  rcases hq2 : q 2 with ⟨zc, zd⟩
  rcases hq3 : q 3 with ⟨tc, td⟩
  rcases hq0' : q' 0 with ⟨uc, ud⟩
  rcases hq1' : q' 1 with ⟨vc, vd⟩
  rcases hq2' : q' 2 with ⟨wc, wd⟩
  rcases hq3' : q' 3 with ⟨rc, rd⟩
  fin_cases v
  · -- v = 0: ('1', 'c', 'c', 'd')
    have ⟨e0, e1, e2, e3⟩ := edgeE_star0 (K := K)
    simp only [hq0', hq1', hq2', hq3', e0, e1, e2, e3, starInvDom, starInvMap] at hdom ⊢
    obtain ⟨hud, hvc, hvd, hwc, hrd, hdet⟩ := hdom
    set det := ud * vc - uc * vd * wc
    constructor
    · rintro ⟨rfl, rfl, -, hvc_eq, hvwc, hvwd, hrc, hrd_eq, hwr⟩
      have hzc' : zc = vd * wc / ud := eq_div_of_mul_eq hud (by linear_combination -hvwc)
      have htc' : tc = rc * vc := by linear_combination -hrc
      have htd' : td = rd * ud / vd := by
        rw [hzc'] at hwr
        have := congrArg (· * ud) hwr; field_simp [hud, hwc] at this
        exact eq_div_of_mul_eq hvd (by linear_combination -this)
      have hyc' : yc = vc * vd / ud := by
        rw [htd'] at hrd_eq
        have := congrArg (· * vd) hrd_eq; field_simp [hvd, hrd] at this
        exact eq_div_of_mul_eq hud (by linear_combination -this)
      have hzd' : zd = det / (vc * vd) := by
        rw [hzc', hyc'] at hvc_eq
        field_simp [hud, hvc, hvd] at hvc_eq ⊢; linear_combination -hvc_eq
      have hyd' : yd = vc * vd ^ 2 * wd / det := by
        rw [hzd'] at hvwd
        field_simp [hvc, hvd, hdet] at hvwd ⊢; linear_combination -hvwd
      refine funext_fin4 ?_ ?_ ?_ ?_ <;> simp [hq0, hq1, hq2, hq3, hyc', hyd', hzc', hzd', htc', htd']
    · intro h
      have h0 := congrFun h 0; have h1 := congrFun h 1; have h2 := congrFun h 2; have h3 := congrFun h 3
      simp only [hq0, hq1, hq2, hq3, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        Prod.mk.injEq] at h0 h1 h2 h3
      rcases h0 with ⟨rfl, rfl⟩; rcases h1 with ⟨rfl, rfl⟩
      rcases h2 with ⟨rfl, rfl⟩; rcases h3 with ⟨rfl, rfl⟩
      refine ⟨rfl, rfl, trivial, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (field_simp [hud, hvc, hvd, hdet]; try ring)
  · -- v = 1: ('1', 'd', '1', 'c+d')
    have ⟨e0, e1, e2, e3⟩ := edgeE_star1 (K := K)
    simp only [hq0', hq1', hq2', hq3', e0, e1, e2, e3, starInvDom, starInvMap] at hdom ⊢
    obtain ⟨hud, hvd, hwd, hrd, hb⟩ := hdom
    set det := ud * vc - uc * vd * wc
    set b := rc + rd - rc * vd
    constructor
    · rintro ⟨rfl, rfl, -, hvc_eq, hvwc, hvwd, hrc, hrd_eq, hwr⟩
      have hzc' : zc = vd * wc / ud := eq_div_of_mul_eq hud (by linear_combination -hvwc)
      have htc' : tc = rc * vd := by linear_combination -hrc
      have htd' : td = b := by linear_combination -hwr - htc'
      have hyd' : yd = rd * vd / b := by
        rw [htd'] at hrd_eq; exact eq_div_of_mul_eq hb (by linear_combination -hrd_eq)
      have hzd' : zd = wd * b / rd := by
        rw [hyd'] at hvwd
        have := congrArg (· * b) hvwd; field_simp [hb, hvd] at this
        exact eq_div_of_mul_eq hrd (by linear_combination -this)
      have hyc' : yc = rd * det / (ud * wd * b) := by
        rw [hzc', hzd'] at hvc_eq
        field_simp [hud, hwd, hb, hrd] at hvc_eq ⊢; linear_combination -hvc_eq
      refine funext_fin4 ?_ ?_ ?_ ?_ <;> simp [hq0, hq1, hq2, hq3, hyc', hyd', hzc', hzd', htc', htd']
    · intro h
      have h0 := congrFun h 0; have h1 := congrFun h 1; have h2 := congrFun h 2; have h3 := congrFun h 3
      simp only [hq0, hq1, hq2, hq3, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        Prod.mk.injEq] at h0 h1 h2 h3
      rcases h0 with ⟨rfl, rfl⟩; rcases h1 with ⟨rfl, rfl⟩
      rcases h2 with ⟨rfl, rfl⟩; rcases h3 with ⟨rfl, rfl⟩
      refine ⟨rfl, rfl, trivial, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> field_simp [hud, hwd, hrd, hb] <;> ring
  · -- v = 2: ('c', 'd', 'd', '1')
    have ⟨e0, e1, e2, e3⟩ := edgeE_star2 (K := K)
    simp only [hq0', hq1', hq2', hq3', e0, e1, e2, e3, starInvDom, starInvMap] at hdom ⊢
    obtain ⟨huc, hud, hvd, hwd⟩ := hdom
    set det := ud * vc - uc * vd * wc
    constructor
    · rintro ⟨rfl, rfl, -, hvc_eq, hvwc, hvwd, hrc, hrd_eq, hwr⟩
      have hzc' : zc = vd * wc / ud := eq_div_of_mul_eq hud (by linear_combination -hvwc)
      have hzd' : zd = wd := by linear_combination -hwr
      have hyd' : yd = vd := mul_right_cancel₀ hwd (by rw [hzd'] at hvwd; exact hvwd.symm)
      have htc' : tc = rc * vd / uc := eq_div_of_mul_eq huc (by linear_combination -hrc)
      have htd' : td = rd := mul_left_cancel₀ hvd (by rw [hyd'] at hrd_eq; exact hrd_eq.symm)
      have hyc' : yc = det / (ud * wd) := by
        rw [hzc', hzd'] at hvc_eq; field_simp [hud, hwd] at hvc_eq ⊢; linear_combination -hvc_eq
      refine funext_fin4 ?_ ?_ ?_ ?_ <;> simp [hq0, hq1, hq2, hq3, hyc', hyd', hzc', hzd', htc', htd']
    · intro h
      have h0 := congrFun h 0; have h1 := congrFun h 1; have h2 := congrFun h 2; have h3 := congrFun h 3
      simp only [hq0, hq1, hq2, hq3, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        Prod.mk.injEq] at h0 h1 h2 h3
      rcases h0 with ⟨rfl, rfl⟩; rcases h1 with ⟨rfl, rfl⟩
      rcases h2 with ⟨rfl, rfl⟩; rcases h3 with ⟨rfl, rfl⟩
      refine ⟨rfl, rfl, rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (field_simp [huc, hud, hwd]; try ring)
  · -- v = 3: ('c', '1', 'd', 'c+d')
    have ⟨e0, e1, e2, e3⟩ := edgeE_star3 (K := K)
    simp only [hq0', hq1', hq2', hq3', e0, e1, e2, e3, starInvDom, starInvMap] at hdom ⊢
    obtain ⟨huc, hud, hwd, hs, hb⟩ := hdom
    set det := ud * vc - uc * vd * wc
    set b := rc + rd * uc
    set s := rc + rd
    constructor
    · rintro ⟨rfl, rfl, -, hvc_eq, hvwc, hvwd, hrc, hrd_eq, hwr⟩
      have hzc' : zc = vd * wc / ud := eq_div_of_mul_eq hud (by linear_combination -hvwc)
      have htc' : tc = rc / uc := eq_div_of_mul_eq huc (by linear_combination -hrc)
      have htd' : td = rd := by linear_combination -hrd_eq
      have hzd' : zd = uc * wd * s / b := by
        rw [htc', htd'] at hwr; field_simp [huc, hb] at hwr ⊢; linear_combination -hwr
      have hyd' : yd = vd * b / (uc * s) := by
        rw [hzd'] at hvwd
        have := congrArg (· * b) hvwd; field_simp [hb, hwd] at this
        exact eq_div_of_mul_eq (mul_ne_zero huc hs) (by linear_combination -this)
      have hyc' : yc = b * det / (uc * ud * wd * s) := by
        rw [hzc', hzd'] at hvc_eq
        field_simp [huc, hud, hwd, hs, hb] at hvc_eq ⊢; linear_combination -hvc_eq
      refine funext_fin4 ?_ ?_ ?_ ?_ <;> simp [hq0, hq1, hq2, hq3, hyc', hyd', hzc', hzd', htc', htd']
    · intro h
      have h0 := congrFun h 0; have h1 := congrFun h 1; have h2 := congrFun h 2; have h3 := congrFun h 3
      simp only [hq0, hq1, hq2, hq3, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        Prod.mk.injEq] at h0 h1 h2 h3
      rcases h0 with ⟨rfl, rfl⟩; rcases h1 with ⟨rfl, rfl⟩
      rcases h2 with ⟨rfl, rfl⟩; rcases h3 with ⟨rfl, rfl⟩
      refine ⟨rfl, rfl, rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
        field_simp [huc, hud, hwd, hs, hb] <;> ring
  · -- v = 4: ('d', 'c+d', '1', 'c+d')
    have ⟨e0, e1, e2, e3⟩ := edgeE_star4 (K := K)
    simp only [hq0', hq1', hq2', hq3', e0, e1, e2, e3, starInvDom, starInvMap] at hdom ⊢
    obtain ⟨hud, hrd, hsv, hb, hd4⟩ := hdom
    set det := ud * vc - uc * vd * wc
    set sv := vc + vd
    set b := (rc + rd) * ud - rc * sv
    set d4 := det + ud * vd * wd
    constructor
    · rintro ⟨rfl, rfl, -, hvc_eq, hvwc, hvwd, hrc, hrd_eq, hwr⟩
      have hzc' : zc = vd * wc / ud := eq_div_of_mul_eq hud (by linear_combination -hvwc)
      have htc' : tc = rc * sv / ud := eq_div_of_mul_eq hud (by linear_combination -hrc)
      have htd' : td = b / ud := by
        rw [htc'] at hwr; field_simp [hud] at hwr ⊢; linear_combination -hwr
      have hy_sum : yc + yd = rd * ud * sv / b := by
        rw [htd'] at hrd_eq; field_simp [hud, hb] at hrd_eq ⊢; linear_combination -hrd_eq
      have hzd' : zd = d4 * b / (rd * ud ^ 2 * sv) := by
        have h1 : ud * (yc + yd) * zd = d4 := by
          rw [hzc'] at hvc_eq
          have h2 : ud * (yc * zd) = det := by
            field_simp [hud] at hvc_eq; linear_combination -hvc_eq
          linear_combination h2 - ud * hvwd
        rw [hy_sum] at h1
        field_simp [hud, hrd, hsv, hb] at h1 ⊢; linear_combination h1
      have hyc' : yc = rd * ud * sv * det / (d4 * b) := by
        rw [hzc', hzd'] at hvc_eq
        field_simp [hud, hrd, hsv, hb, hd4] at hvc_eq ⊢; linear_combination -hvc_eq
      have hyd' : yd = rd * ud ^ 2 * vd * wd * sv / (d4 * b) := by
        rw [hzd'] at hvwd
        field_simp [hud, hrd, hsv, hb, hd4] at hvwd ⊢; linear_combination -hvwd
      refine funext_fin4 ?_ ?_ ?_ ?_ <;> simp [hq0, hq1, hq2, hq3, hyc', hyd', hzc', hzd', htc', htd']
    · intro h
      have h0 := congrFun h 0; have h1 := congrFun h 1; have h2 := congrFun h 2; have h3 := congrFun h 3
      simp only [hq0, hq1, hq2, hq3, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        Prod.mk.injEq] at h0 h1 h2 h3
      rcases h0 with ⟨rfl, rfl⟩; rcases h1 with ⟨rfl, rfl⟩
      rcases h2 with ⟨rfl, rfl⟩; rcases h3 with ⟨rfl, rfl⟩
      refine ⟨rfl, rfl, rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
        field_simp [hud, hrd, hsv, hb, hd4] <;> ring

/-! ### Genuine 4-label coupling witnesses at vertices `1, 3, 4` -/

/-- At vertex `1`, varying only the 4th input `t` genuinely changes output `v` (its `d`-entry),
and varying only input `y` genuinely changes output `r`. -/
theorem nonShared_coupled_v1 (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0) :
    (starMap (K := K) 1 ![(1, 1), (1, 2), (1, 1), (1, 1)] 1).2 ≠
      (starMap (K := K) 1 ![(1, 1), (1, 2), (1, 1), (2, 1)] 1).2 ∧
    (starMap (K := K) 1 ![(1, 1), (1, 1), (1, 1), (1, 1)] 3).1 ≠
      (starMap (K := K) 1 ![(1, 1), (1, 2), (1, 1), (1, 1)] 3).1 := by
  simp only [starMap, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  constructor
  · intro h
    have h2' : (1 : K) + 1 ≠ 0 := fun h0 ↦ h2 (by linear_combination h0)
    have h3' : (2 : K) + 1 ≠ 0 := fun h0 ↦ h3 (by linear_combination h0)
    field_simp [h2', h3'] at h
    exact one_ne_zero (by linear_combination h : (1 : K) = 0)
  · intro h
    rw [show (1 : K) * (1 + 1) = 2 by ring, show (1 : K) + 1 * 1 = 2 by ring,
      show (1 : K) + 1 * 2 = 3 by ring] at h
    field_simp [h2, h3] at h
    exact one_ne_zero (by linear_combination h : (1 : K) = 0)

/-- At vertex `3`, varying only the 4th input `t` genuinely changes output `v`, and varying only
input `x` genuinely changes output `r`. -/
theorem nonShared_coupled_v3 (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0) :
    (starMap (K := K) 3 ![(2, 1), (1, 1), (1, 1), (1, 1)] 1).2 ≠
      (starMap (K := K) 3 ![(2, 1), (1, 1), (1, 1), (2, 1)] 1).2 ∧
    (starMap (K := K) 3 ![(1, 1), (1, 1), (1, 1), (1, 1)] 3).1 ≠
      (starMap (K := K) 3 ![(2, 1), (1, 1), (1, 1), (1, 1)] 3).1 := by
  simp only [starMap, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  constructor
  · intro h
    have h2' : (1 : K) + 1 ≠ 0 := fun h0 ↦ h2 (by linear_combination h0)
    have h3' : (2 : K) + 1 ≠ 0 := fun h0 ↦ h3 (by linear_combination h0)
    field_simp [h2', h3'] at h
    exact one_ne_zero (by linear_combination -h : (1 : K) = 0)
  · intro h; exact one_ne_zero (by linear_combination -h : (1 : K) = 0)

/-- At vertex `4`, varying only the 4th input `t` genuinely changes output `v`, and varying only
input `x` genuinely changes output `r`. -/
theorem nonShared_coupled_v4 (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0) :
    (starMap (K := K) 4 ![(1, 1), (1, 1), (1, 1), (1, 1)] 1).2 ≠
      (starMap (K := K) 4 ![(1, 1), (1, 1), (1, 1), (2, 1)] 1).2 ∧
    (starMap (K := K) 4 ![(1, 1), (1, 1), (1, 1), (1, 1)] 3).1 ≠
      (starMap (K := K) 4 ![(1, 2), (1, 1), (1, 1), (1, 1)] 3).1 := by
  simp only [starMap, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  constructor
  · intro h
    have h2' : (1 : K) + 1 ≠ 0 := fun h0 ↦ h2 (by linear_combination h0)
    have h3' : (2 : K) + 1 ≠ 0 := fun h0 ↦ h3 (by linear_combination h0)
    field_simp [h2', h3'] at h
    exact one_ne_zero (by linear_combination h : (1 : K) = 0)
  · intro h
    have h4 : (4 : K) ≠ 0 := fun h0 ↦ mul_ne_zero h2 h2 (by linear_combination h0)
    rw [show (1 : K) * 1 * (1 + 1) = 2 by ring, show (1 : K) * 1 + 1 * (1 + 1) = 3 by ring,
      show (1 : K) * 2 * (1 + 1) = 4 by ring, show (1 : K) * 2 + 1 * (1 + 1) = 4 by ring] at h
    field_simp [h3, h4] at h
    exact one_ne_zero (by linear_combination -h : (1 : K) = 0)

/-! ### Vertex-dependent path execution and canonical-product invariance -/

/-- Apply vertex-dependent local map `R v` on the star of `v`. -/
def stepV {N : ℕ} {X : Type*} (R : Fin (N + 1) → (Fin N → X) → Fin N → X)
    (v : Fin (N + 1)) (x : State N X) : State N X :=
  step (R v) v x

/-- Run vertex-dependent local maps along vertex list `vs`. -/
def runV {N : ℕ} {X : Type*} (R : Fin (N + 1) → (Fin N → X) → Fin N → X)
    (vs : List (Fin (N + 1))) (x : State N X) : State N X :=
  vs.foldl (fun y v ↦ stepV R v y) x

/-- Left path (`0, 1, …, N`) for a vertex-dependent family `R`. -/
def leftPathV {N : ℕ} {X : Type*} (R : Fin (N + 1) → (Fin N → X) → Fin N → X)
    (x : State N X) : State N X :=
  runV R (List.finRange (N + 1)) x

/-- Right path (`N, …, 1, 0`) for a vertex-dependent family `R`. -/
def rightPathV {N : ℕ} {X : Type*} (R : Fin (N + 1) → (Fin N → X) → Fin N → X)
    (x : State N X) : State N X :=
  runV R (List.finRange (N + 1)).reverse x

/-- Every intermediate star input along `vs` lies in the vertex-dependent domain `dom v`. -/
def RunDomainV {N : ℕ} {X : Type*} (R : Fin (N + 1) → (Fin N → X) → Fin N → X)
    (dom : Fin (N + 1) → (Fin N → X) → Prop) : List (Fin (N + 1)) → State N X → Prop
  | [], _ => True
  | v :: vs, x => dom v (readStar v x) ∧ RunDomainV R dom vs (stepV R v x)

/-- Product preservation along any vertex sequence `vs` for vertex-dependent local maps `R v`. -/
theorem word_runV {N : ℕ} {X M : Type*} [Monoid M]
    {L : Edge N → X → M} {R : Fin (N + 1) → (Fin N → X) → Fin N → X}
    {dom : Fin (N + 1) → (Fin N → X) → Prop}
    (hc : DisjointCommute L)
    (hf : ∀ v q, dom v q → LocalRefactorization L (R v) v q) :
    ∀ (vs : List (Fin (N + 1))) (P : Fin (N + 1) → Prop) (w : List (Edge N)) (x : State N X),
      Realizes P w → Contig P vs → RunDomainV R dom vs x →
      ∀ w' : List (Edge N), Realizes (fun u ↦ P u ∨ u ∈ vs) w' →
        word L x w = word L (runV R vs x) w'
  | [], P, w, x, hw, _, _, w', hw' =>
    word_eq_of_realizes hc x hw (realizes_congr (fun u ↦ by simp) hw')
  | v :: vs, P, w, x, hw, ⟨⟨p, s, hV⟩, hrest⟩, ⟨hd, hrd⟩, w', hw' => by
    obtain ⟨hp, hs⟩ := not_incident_of_realizes hV
    calc word L x w = word L x (p ++ (starList v).reverse ++ s) := word_eq_of_realizes hc x hw hV
      _ = word L (stepV R v x) (p ++ starList v ++ s) := word_step (hf v _ hd) hp hs
      _ = word L (runV R vs (stepV R v x)) w' :=
        word_runV hc hf vs _ _ _ hV.step hrest hrd w'
          (realizes_congr (fun u ↦ by simp [or_assoc]) hw')

/-- Both vertex-dependent paths yield identical canonical products. -/
theorem canonicalProduct_pathsV {N : ℕ} {X M : Type*} [Monoid M]
    {L : Edge N → X → M} {R : Fin (N + 1) → (Fin N → X) → Fin N → X}
    {dom : Fin (N + 1) → (Fin N → X) → Prop}
    (hc : DisjointCommute L)
    (hf : ∀ v q, dom v q → LocalRefactorization L (R v) v q)
    (x : State N X)
    (hl : RunDomainV R dom (List.finRange (N + 1)) x)
    (hr : RunDomainV R dom (List.finRange (N + 1)).reverse x) :
    canonicalProduct L (leftPathV R x) = canonicalProduct L (rightPathV R x) := by
  have hL : canonicalProduct L (leftPathV R x) = reverseProduct L x :=
    (word_runV hc hf _ (fun _ ↦ False) _ x realizes_reverse contig_left hl _
      (realizes_congr (fun u ↦ by simp [List.mem_finRange]) realizes_allEdges)).symm
  have hR : canonicalProduct L (rightPathV R x) = reverseProduct L x :=
    (word_runV hc hf _ (fun _ ↦ False) _ x realizes_reverse contig_right hr _
      (realizes_congr (fun u ↦ by simp [List.mem_finRange]) realizes_allEdges)).symm
  exact hL.trans hR.symm

/-! ### Explicit evaluation at the all-`(1, 1)` state `s₀` and nontrivial `TGauge 4 K` failure -/

/-- The 10 edges of `K₅` in lexicographic order. -/
private abbrev e01 : Edge 4 := ⟨(0, 1), by decide⟩
private abbrev e02 : Edge 4 := ⟨(0, 2), by decide⟩
private abbrev e03 : Edge 4 := ⟨(0, 3), by decide⟩
private abbrev e04 : Edge 4 := ⟨(0, 4), by decide⟩
private abbrev e12 : Edge 4 := ⟨(1, 2), by decide⟩
private abbrev e13 : Edge 4 := ⟨(1, 3), by decide⟩
private abbrev e14 : Edge 4 := ⟨(1, 4), by decide⟩
private abbrev e23 : Edge 4 := ⟨(2, 3), by decide⟩
private abbrev e24 : Edge 4 := ⟨(2, 4), by decide⟩
private abbrev e34 : Edge 4 := ⟨(3, 4), by decide⟩

/-- Build a state on `Edge 4` by explicit listing of its 10 edge values. -/
private def mkState (a01 a02 a03 a04 a12 a13 a14 a23 a24 a34 : K × K) : State 4 (K × K) :=
  fun e ↦
    match e.1.1.val, e.1.2.val with
    | 0, 1 => a01
    | 0, 2 => a02
    | 0, 3 => a03
    | 0, 4 => a04
    | 1, 2 => a12
    | 1, 3 => a13
    | 1, 4 => a14
    | 2, 3 => a23
    | 2, 4 => a24
    | 3, 4 => a34
    | _, _ => (1, 1)

private theorem edge4_cases (e : Edge 4) :
    e = e01 ∨ e = e02 ∨ e = e03 ∨ e = e04 ∨ e = e12 ∨
    e = e13 ∨ e = e14 ∨ e = e23 ∨ e = e24 ∨ e = e34 := by
  revert e; decide

private theorem mkState_e01 (a01 a02 a03 a04 a12 a13 a14 a23 a24 a34 : K × K) :
    mkState a01 a02 a03 a04 a12 a13 a14 a23 a24 a34 e01 = a01 := rfl
private theorem mkState_e02 (a01 a02 a03 a04 a12 a13 a14 a23 a24 a34 : K × K) :
    mkState a01 a02 a03 a04 a12 a13 a14 a23 a24 a34 e02 = a02 := rfl
private theorem mkState_e03 (a01 a02 a03 a04 a12 a13 a14 a23 a24 a34 : K × K) :
    mkState a01 a02 a03 a04 a12 a13 a14 a23 a24 a34 e03 = a03 := rfl
private theorem mkState_e04 (a01 a02 a03 a04 a12 a13 a14 a23 a24 a34 : K × K) :
    mkState a01 a02 a03 a04 a12 a13 a14 a23 a24 a34 e04 = a04 := rfl
private theorem mkState_e12 (a01 a02 a03 a04 a12 a13 a14 a23 a24 a34 : K × K) :
    mkState a01 a02 a03 a04 a12 a13 a14 a23 a24 a34 e12 = a12 := rfl
private theorem mkState_e13 (a01 a02 a03 a04 a12 a13 a14 a23 a24 a34 : K × K) :
    mkState a01 a02 a03 a04 a12 a13 a14 a23 a24 a34 e13 = a13 := rfl
private theorem mkState_e14 (a01 a02 a03 a04 a12 a13 a14 a23 a24 a34 : K × K) :
    mkState a01 a02 a03 a04 a12 a13 a14 a23 a24 a34 e14 = a14 := rfl
private theorem mkState_e23 (a01 a02 a03 a04 a12 a13 a14 a23 a24 a34 : K × K) :
    mkState a01 a02 a03 a04 a12 a13 a14 a23 a24 a34 e23 = a23 := rfl
private theorem mkState_e24 (a01 a02 a03 a04 a12 a13 a14 a23 a24 a34 : K × K) :
    mkState a01 a02 a03 a04 a12 a13 a14 a23 a24 a34 e24 = a24 := rfl
private theorem mkState_e34 (a01 a02 a03 a04 a12 a13 a14 a23 a24 a34 : K × K) :
    mkState a01 a02 a03 a04 a12 a13 a14 a23 a24 a34 e34 = a34 := rfl

private theorem edgeE_e01 (l : K × K) : edgeE e01 l = 1 := rfl
private theorem edgeE_e02 (l : K × K) : edgeE e02 l = l.1 := rfl
private theorem edgeE_e03 (l : K × K) : edgeE e03 l = l.1 := rfl
private theorem edgeE_e04 (l : K × K) : edgeE e04 l = l.2 := rfl
private theorem edgeE_e12 (l : K × K) : edgeE e12 l = l.2 := rfl
private theorem edgeE_e13 (l : K × K) : edgeE e13 l = 1 := rfl
private theorem edgeE_e14 (l : K × K) : edgeE e14 l = l.1 + l.2 := rfl
private theorem edgeE_e23 (l : K × K) : edgeE e23 l = l.2 := rfl
private theorem edgeE_e24 (l : K × K) : edgeE e24 l = 1 := rfl
private theorem edgeE_e34 (l : K × K) : edgeE e34 l = l.1 + l.2 := rfl

private theorem starEdge_0_0 : starEdge (N := 4) 0 0 = e01 := rfl
private theorem starEdge_0_1 : starEdge (N := 4) 0 1 = e02 := rfl
private theorem starEdge_0_2 : starEdge (N := 4) 0 2 = e03 := rfl
private theorem starEdge_0_3 : starEdge (N := 4) 0 3 = e04 := rfl
private theorem starEdge_1_0 : starEdge (N := 4) 1 0 = e01 := rfl
private theorem starEdge_1_1 : starEdge (N := 4) 1 1 = e12 := rfl
private theorem starEdge_1_2 : starEdge (N := 4) 1 2 = e13 := rfl
private theorem starEdge_1_3 : starEdge (N := 4) 1 3 = e14 := rfl
private theorem starEdge_2_0 : starEdge (N := 4) 2 0 = e02 := rfl
private theorem starEdge_2_1 : starEdge (N := 4) 2 1 = e12 := rfl
private theorem starEdge_2_2 : starEdge (N := 4) 2 2 = e23 := rfl
private theorem starEdge_2_3 : starEdge (N := 4) 2 3 = e24 := rfl
private theorem starEdge_3_0 : starEdge (N := 4) 3 0 = e03 := rfl
private theorem starEdge_3_1 : starEdge (N := 4) 3 1 = e13 := rfl
private theorem starEdge_3_2 : starEdge (N := 4) 3 2 = e23 := rfl
private theorem starEdge_3_3 : starEdge (N := 4) 3 3 = e34 := rfl
private theorem starEdge_4_0 : starEdge (N := 4) 4 0 = e04 := rfl
private theorem starEdge_4_1 : starEdge (N := 4) 4 1 = e14 := rfl
private theorem starEdge_4_2 : starEdge (N := 4) 4 2 = e24 := rfl
private theorem starEdge_4_3 : starEdge (N := 4) 4 3 = e34 := rfl

private theorem stepV_eq_of_star (v : Fin 5) (x y : State 4 (K × K))
    (h0 : starMap v (readStar v x) 0 = y (starEdge v 0))
    (h1 : starMap v (readStar v x) 1 = y (starEdge v 1))
    (h2 : starMap v (readStar v x) 2 = y (starEdge v 2))
    (h3 : starMap v (readStar v x) 3 = y (starEdge v 3))
    (hother : ∀ e : Edge 4, ¬ Incident v e → x e = y e) :
    stepV (starMap (K := K)) v x = y := by
  funext e
  by_cases hinc : Incident v e
  · have he : e = starEdge v (starIndex v e hinc) := (starEdge_starIndex v e hinc).symm
    rw [he, stepV, step_starEdge]
    generalize starIndex v e hinc = k
    fin_cases k
    · exact h0
    · exact h1
    · exact h2
    · exact h3
  · rw [stepV, step_of_not_incident _ x hinc]
    exact hother e hinc

omit [Field K] in
private theorem state_eq_of_ten {s t : State 4 (K × K)}
    (h01 : s e01 = t e01) (h02 : s e02 = t e02) (h03 : s e03 = t e03) (h04 : s e04 = t e04)
    (h12 : s e12 = t e12) (h13 : s e13 = t e13) (h14 : s e14 = t e14)
    (h23 : s e23 = t e23) (h24 : s e24 = t e24) (h34 : s e34 = t e34) : s = t := by
  funext e
  rcases edge4_cases e with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption

/-- The initial all-`(1, 1)` state `s₀`. -/
def s0 : State 4 (K × K) := fun _ ↦ (1, 1)

/-- Closed-form left-path endpoint `sL = leftPathV starMap s0`. -/
def sL : State 4 (K × K) :=
  mkState (1, 1) (2, 2⁻¹) (2, 2) (2⁻¹, 2⁻¹) (4, 1) (2, 3 / 2) (2, -1) (2 / 3, 2 / 3) (-1, -1) (1, 2)

/-- Closed-form right-path endpoint `sR = rightPathV starMap s0`. -/
def sR : State 4 (K × K) :=
  mkState (1, 1) (2, 2⁻¹) (2, 2) (2⁻¹, 2⁻¹) (4, 1) (2, 1) (2, -(2⁻¹ : K)) (1, 1) (-2, -2) (2 / 3, 4 / 3)

local macro "rat_eq" a:ident b:ident c:ident d:ident : tactic =>
  `(tactic| first
    | exact trivial
    | ring1
    | (field_simp [$a:ident, $b:ident, $c:ident, $d:ident] <;> ring1)
    | (ring_nf; field_simp [$a:ident, $b:ident, $c:ident, $d:ident] <;> ring1)
    | (ring_nf; field_simp [$a:ident, $b:ident, $c:ident, $d:ident]; ring_nf; field_simp [$a:ident, $b:ident, $c:ident, $d:ident] <;> ring1))

private theorem left_trace (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0) :
    RunDomainV (starMap (K := K)) starDom (List.finRange 5) s0 ∧
      leftPathV (starMap (K := K)) s0 = sL := by
  let s1 : State 4 (K × K) := mkState (1, 1) (2, 2⁻¹) (2, 2) (2⁻¹, 2⁻¹) (1, 1) (1, 1) (1, 1) (1, 1) (1, 1) (1, 1)
  let s2 : State 4 (K × K) := mkState (1, 1) (2, 2⁻¹) (2, 2) (2⁻¹, 2⁻¹) (2, 1) (1, 1) (1, 1) (1, 1) (1, 1) (1, 1)
  let s3 : State 4 (K × K) := mkState (1, 1) (2, 2⁻¹) (2, 2) (2⁻¹, 2⁻¹) (4, 1) (1, 1) (1, 1) (2⁻¹, 1) (2, 1) (1, 1)
  let s4 : State 4 (K × K) := mkState (1, 1) (2, 2⁻¹) (2, 2) (2⁻¹, 2⁻¹) (4, 1) (2, 3 / 2) (1, 1) (2 / 3, 2 / 3) (2, 1) (2, 1)
  have h6 : (6 : K) ≠ 0 := fun h ↦ mul_ne_zero h2 h3 (by linear_combination h)
  have h2m : (2 : K) - 2⁻¹ ≠ 0 := by intro h; apply h3; field_simp [h2] at h; linear_combination h
  have h01 : stepV (starMap (K := K)) 0 s0 = s1 := by
    refine stepV_eq_of_star 0 s0 s1 ?_ ?_ ?_ ?_ (fun e hinc ↦ ?_)
    · simp only [starMap, readStar, s0, s1, starEdge_0_0, mkState_e01, Matrix.cons_val_zero]
    · simp only [starMap, readStar, s0, s1, starEdge_0_1, mkState_e02, Matrix.cons_val_one,
        Matrix.cons_val_zero, Prod.mk.injEq]; constructor <;> rat_eq h2 h3 h6 h2m
    · simp only [starMap, readStar, s0, s1, starEdge_0_2, mkState_e03, Matrix.cons_val,
        Prod.mk.injEq]; constructor <;> rat_eq h2 h3 h6 h2m
    · simp only [starMap, readStar, s0, s1, starEdge_0_3, mkState_e04, Matrix.cons_val,
        Prod.mk.injEq]; constructor <;> rat_eq h2 h3 h6 h2m
    · rcases edge4_cases e with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals first | exact absurd (by decide : Incident (0 : Fin 5) _) hinc | rfl
  have h12' : stepV (starMap (K := K)) 1 s1 = s2 := by
    refine stepV_eq_of_star 1 s1 s2 ?_ ?_ ?_ ?_ (fun e hinc ↦ ?_)
    · simp only [starMap, readStar, s1, s2, starEdge_1_0, mkState_e01, Matrix.cons_val_zero]
    · simp only [starMap, readStar, s1, s2, starEdge_1_0, starEdge_1_1, starEdge_1_2, starEdge_1_3,
        mkState_e01, mkState_e12, mkState_e13, mkState_e14, Matrix.cons_val_one,
        Matrix.cons_val_zero, Prod.mk.injEq]; constructor <;> rat_eq h2 h3 h6 h2m
    · simp only [starMap, readStar, s1, s2, starEdge_1_0, starEdge_1_1, starEdge_1_2, starEdge_1_3,
        mkState_e01, mkState_e12, mkState_e13, mkState_e14, Matrix.cons_val,
        Prod.mk.injEq]; constructor <;> rat_eq h2 h3 h6 h2m
    · simp only [starMap, readStar, s1, s2, starEdge_1_1, starEdge_1_3,
        mkState_e12, mkState_e14, Matrix.cons_val,
        Prod.mk.injEq]; constructor <;> rat_eq h2 h3 h6 h2m
    · rcases edge4_cases e with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals first | exact absurd (by decide : Incident (1 : Fin 5) _) hinc | rfl
  have h23' : stepV (starMap (K := K)) 2 s2 = s3 := by
    refine stepV_eq_of_star 2 s2 s3 ?_ ?_ ?_ ?_ (fun e hinc ↦ ?_)
    · simp only [starMap, readStar, s2, s3, starEdge_2_0, mkState_e02, Matrix.cons_val_zero]
    · simp only [starMap, readStar, s2, s3, starEdge_2_0, starEdge_2_1, starEdge_2_2,
        mkState_e02, mkState_e12, mkState_e23, Matrix.cons_val_one,
        Matrix.cons_val_zero, Prod.mk.injEq]; constructor <;> rat_eq h2 h3 h6 h2m
    · simp only [starMap, readStar, s2, s3, starEdge_2_0, starEdge_2_1, starEdge_2_2,
        mkState_e02, mkState_e12, mkState_e23, Matrix.cons_val,
        Prod.mk.injEq]; constructor <;> rat_eq h2 h3 h6 h2m
    · simp only [starMap, readStar, s2, s3, starEdge_2_0, starEdge_2_1, starEdge_2_3,
        mkState_e02, mkState_e12, mkState_e24, Matrix.cons_val,
        Prod.mk.injEq]; constructor <;> rat_eq h2 h3 h6 h2m
    · rcases edge4_cases e with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals first | exact absurd (by decide : Incident (2 : Fin 5) _) hinc | rfl
  have h34' : stepV (starMap (K := K)) 3 s3 = s4 := by
    refine stepV_eq_of_star 3 s3 s4 ?_ ?_ ?_ ?_ (fun e hinc ↦ ?_)
    · simp only [starMap, readStar, s3, s4, starEdge_3_0, mkState_e03, Matrix.cons_val_zero]
    · simp only [starMap, readStar, s3, s4, starEdge_3_0, starEdge_3_1, starEdge_3_2, starEdge_3_3,
        mkState_e03, mkState_e13, mkState_e23, mkState_e34, Matrix.cons_val_one,
        Matrix.cons_val_zero, Prod.mk.injEq]; constructor <;> rat_eq h2 h3 h6 h2m
    · simp only [starMap, readStar, s3, s4, starEdge_3_0, starEdge_3_1, starEdge_3_2, starEdge_3_3,
        mkState_e03, mkState_e13, mkState_e23, mkState_e34, Matrix.cons_val,
        Prod.mk.injEq]; constructor <;> rat_eq h2 h3 h6 h2m
    · simp only [starMap, readStar, s3, s4, starEdge_3_0, starEdge_3_3,
        mkState_e03, mkState_e34, Matrix.cons_val,
        Prod.mk.injEq]; constructor <;> rat_eq h2 h3 h6 h2m
    · rcases edge4_cases e with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals first | exact absurd (by decide : Incident (3 : Fin 5) _) hinc | rfl
  have h45' : stepV (starMap (K := K)) 4 s4 = sL := by
    refine stepV_eq_of_star 4 s4 sL ?_ ?_ ?_ ?_ (fun e hinc ↦ ?_)
    · simp only [starMap, readStar, s4, sL, starEdge_4_0, mkState_e04, Matrix.cons_val_zero]
    · simp only [starMap, readStar, s4, sL, starEdge_4_0, starEdge_4_1, starEdge_4_2, starEdge_4_3,
        mkState_e04, mkState_e14, mkState_e24, mkState_e34, Matrix.cons_val_one,
        Matrix.cons_val_zero, Prod.mk.injEq]; constructor <;> rat_eq h2 h3 h6 h2m
    · simp only [starMap, readStar, s4, sL, starEdge_4_0, starEdge_4_1, starEdge_4_2, starEdge_4_3,
        mkState_e04, mkState_e14, mkState_e24, mkState_e34, Matrix.cons_val,
        Prod.mk.injEq]; constructor <;> rat_eq h2 h3 h6 h2m
    · simp only [starMap, readStar, s4, sL, starEdge_4_0, starEdge_4_1, starEdge_4_3,
        mkState_e04, mkState_e14, mkState_e34, Matrix.cons_val,
        Prod.mk.injEq]; constructor <;> rat_eq h2 h3 h6 h2m
    · rcases edge4_cases e with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals first | exact absurd (by decide : Incident (4 : Fin 5) _) hinc | rfl
  have hd0 : starDom 0 (readStar 0 (s0 (K := K))) := by
    simp only [starDom, readStar, s0]
    exact ⟨one_ne_zero, one_ne_zero, one_ne_zero, one_ne_zero, by intro h; exact h2 (by linear_combination h)⟩
  have hd1 : starDom 1 (readStar 1 s1) := by
    simp only [starDom, readStar, s1, starEdge_1_1, starEdge_1_3, mkState_e12, mkState_e14]
    exact ⟨by intro h; exact h2 (by linear_combination h), by intro h; exact h2 (by linear_combination h)⟩
  have hd2 : starDom 2 (readStar 2 s2) := by
    simp only [starDom, readStar, s2, starEdge_2_1, starEdge_2_2, mkState_e12, mkState_e23]
    exact ⟨one_ne_zero, one_ne_zero⟩
  have hd3 : starDom 3 (readStar 3 s3) := by
    simp only [starDom, readStar, s3, starEdge_3_0, starEdge_3_1, starEdge_3_2, starEdge_3_3,
      mkState_e03, mkState_e13, mkState_e23, mkState_e34]
    exact ⟨one_ne_zero, one_ne_zero, by intro h; exact h2 (by linear_combination h),
      by intro h; exact h3 (by linear_combination h)⟩
  have hd4 : starDom 4 (readStar 4 s4) := by
    simp only [starDom, readStar, s4, starEdge_4_0, starEdge_4_1, starEdge_4_2, starEdge_4_3,
      mkState_e04, mkState_e14, mkState_e24, mkState_e34]
    refine ⟨?_, ?_, ?_⟩
    · intro h; exact h3 (by linear_combination h)
    · intro h; apply h3; field_simp [h2] at h; linear_combination h
    · intro h; apply h3; ring_nf at h; field_simp [h2, h3] at h; linear_combination -h
  have hfin : List.finRange 5 = [0, 1, 2, 3, 4] := by decide
  refine ⟨?_, ?_⟩
  · rw [hfin]; exact ⟨hd0, by rw [h01]; exact ⟨hd1, by rw [h12']; exact ⟨hd2, by rw [h23']; exact ⟨hd3, by rw [h34']; exact ⟨hd4, trivial⟩⟩⟩⟩⟩
  · simp only [leftPathV, runV, hfin, List.foldl_cons, List.foldl_nil, h01, h12', h23', h34', h45']

private theorem right_trace (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0) :
    RunDomainV (starMap (K := K)) starDom (List.finRange 5).reverse s0 ∧
      rightPathV (starMap (K := K)) s0 = sR := by
  let t1 : State 4 (K × K) := mkState (1, 1) (1, 1) (1, 1) (1, 1) (1, 1) (1, 1) (2, -(2⁻¹ : K)) (1, 1) (-2, -2) (2 / 3, 4 / 3)
  let t2 : State 4 (K × K) := mkState (1, 1) (1, 1) (1, 1) (1, 1) (1, 1) (2, 1) (2, -(2⁻¹ : K)) (1, 1) (-2, -2) (2 / 3, 4 / 3)
  let t3 : State 4 (K × K) := mkState (1, 1) (1, 1) (1, 1) (1, 1) (2, 1) (2, 1) (2, -(2⁻¹ : K)) (1, 1) (-2, -2) (2 / 3, 4 / 3)
  let t4 : State 4 (K × K) := mkState (1, 1) (1, 1) (1, 1) (1, 1) (4, 1) (2, 1) (2, -(2⁻¹ : K)) (1, 1) (-2, -2) (2 / 3, 4 / 3)
  have h6 : (6 : K) ≠ 0 := fun h ↦ mul_ne_zero h2 h3 (by linear_combination h)
  have h2m : (2 : K) - 2⁻¹ ≠ 0 := by intro h; apply h3; field_simp [h2] at h; linear_combination h
  have h4 : stepV (starMap (K := K)) 4 s0 = t1 := by
    refine stepV_eq_of_star 4 s0 t1 ?_ ?_ ?_ ?_ (fun e hinc ↦ ?_)
    · simp only [starMap, readStar, s0, t1, starEdge_4_0, mkState_e04, Matrix.cons_val_zero]
    · simp only [starMap, readStar, s0, t1, starEdge_4_1, mkState_e14, Matrix.cons_val_one,
        Matrix.cons_val_zero, Prod.mk.injEq]; constructor <;> rat_eq h2 h3 h6 h2m
    · simp only [starMap, readStar, s0, t1, starEdge_4_2, mkState_e24, Matrix.cons_val,
        Prod.mk.injEq]; constructor <;> rat_eq h2 h3 h6 h2m
    · simp only [starMap, readStar, s0, t1, starEdge_4_3, mkState_e34, Matrix.cons_val,
        Prod.mk.injEq]; constructor <;> rat_eq h2 h3 h6 h2m
    · rcases edge4_cases e with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals first | exact absurd (by decide : Incident (4 : Fin 5) _) hinc | rfl
  have h3' : stepV (starMap (K := K)) 3 t1 = t2 := by
    refine stepV_eq_of_star 3 t1 t2 ?_ ?_ ?_ ?_ (fun e hinc ↦ ?_)
    · simp only [starMap, readStar, t1, t2, starEdge_3_0, mkState_e03, Matrix.cons_val_zero]
    · simp only [starMap, readStar, t1, t2, starEdge_3_0, starEdge_3_1, starEdge_3_2, starEdge_3_3,
        mkState_e03, mkState_e13, mkState_e23, mkState_e34, Matrix.cons_val_one,
        Matrix.cons_val_zero, Prod.mk.injEq]; constructor <;> rat_eq h2 h3 h6 h2m
    · simp only [starMap, readStar, t1, t2, starEdge_3_0, starEdge_3_1, starEdge_3_2, starEdge_3_3,
        mkState_e03, mkState_e13, mkState_e23, mkState_e34, Matrix.cons_val,
        Prod.mk.injEq]; constructor <;> rat_eq h2 h3 h6 h2m
    · simp only [starMap, readStar, t1, t2, starEdge_3_0, starEdge_3_3,
        mkState_e03, mkState_e34, Matrix.cons_val,
        Prod.mk.injEq]; constructor <;> rat_eq h2 h3 h6 h2m
    · rcases edge4_cases e with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals first | exact absurd (by decide : Incident (3 : Fin 5) _) hinc | rfl
  have h2' : stepV (starMap (K := K)) 2 t2 = t3 := by
    refine stepV_eq_of_star 2 t2 t3 ?_ ?_ ?_ ?_ (fun e hinc ↦ ?_)
    · simp only [starMap, readStar, t2, t3, starEdge_2_0, mkState_e02, Matrix.cons_val_zero]
    · simp only [starMap, readStar, t2, t3, starEdge_2_0, starEdge_2_1, starEdge_2_2,
        mkState_e02, mkState_e12, mkState_e23, Matrix.cons_val_one,
        Matrix.cons_val_zero, Prod.mk.injEq]; constructor <;> rat_eq h2 h3 h6 h2m
    · simp only [starMap, readStar, t2, t3, starEdge_2_0, starEdge_2_1, starEdge_2_2,
        mkState_e02, mkState_e12, mkState_e23, Matrix.cons_val,
        Prod.mk.injEq]; constructor <;> rat_eq h2 h3 h6 h2m
    · simp only [starMap, readStar, t2, t3, starEdge_2_0, starEdge_2_1, starEdge_2_3,
        mkState_e02, mkState_e12, mkState_e24, Matrix.cons_val,
        Prod.mk.injEq]; constructor <;> rat_eq h2 h3 h6 h2m
    · rcases edge4_cases e with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals first | exact absurd (by decide : Incident (2 : Fin 5) _) hinc | rfl
  have h1' : stepV (starMap (K := K)) 1 t3 = t4 := by
    refine stepV_eq_of_star 1 t3 t4 ?_ ?_ ?_ ?_ (fun e hinc ↦ ?_)
    · simp only [starMap, readStar, t3, t4, starEdge_1_0, mkState_e01, Matrix.cons_val_zero]
    · simp only [starMap, readStar, t3, t4, starEdge_1_0, starEdge_1_1, starEdge_1_2, starEdge_1_3,
        mkState_e01, mkState_e12, mkState_e13, mkState_e14, Matrix.cons_val_one,
        Matrix.cons_val_zero, Prod.mk.injEq]; constructor <;> rat_eq h2 h3 h6 h2m
    · simp only [starMap, readStar, t3, t4, starEdge_1_0, starEdge_1_1, starEdge_1_2, starEdge_1_3,
        mkState_e01, mkState_e12, mkState_e13, mkState_e14, Matrix.cons_val,
        Prod.mk.injEq]; constructor <;> rat_eq h2 h3 h6 h2m
    · simp only [starMap, readStar, t3, t4, starEdge_1_1, starEdge_1_3,
        mkState_e12, mkState_e14, Matrix.cons_val,
        Prod.mk.injEq]; constructor <;> rat_eq h2 h3 h6 h2m
    · rcases edge4_cases e with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals first | exact absurd (by decide : Incident (1 : Fin 5) _) hinc | rfl
  have h0' : stepV (starMap (K := K)) 0 t4 = sR := by
    refine stepV_eq_of_star 0 t4 sR ?_ ?_ ?_ ?_ (fun e hinc ↦ ?_)
    · simp only [starMap, readStar, t4, sR, starEdge_0_0, mkState_e01, Matrix.cons_val_zero]
    · simp only [starMap, readStar, t4, sR, starEdge_0_0, starEdge_0_1, starEdge_0_2,
        mkState_e01, mkState_e02, mkState_e03, Matrix.cons_val_one,
        Matrix.cons_val_zero, Prod.mk.injEq]; constructor <;> rat_eq h2 h3 h6 h2m
    · simp only [starMap, readStar, t4, sR, starEdge_0_0, starEdge_0_1, starEdge_0_2,
        mkState_e01, mkState_e02, mkState_e03, Matrix.cons_val,
        Prod.mk.injEq]; constructor <;> rat_eq h2 h3 h6 h2m
    · simp only [starMap, readStar, t4, sR, starEdge_0_0, starEdge_0_1, starEdge_0_2, starEdge_0_3,
        mkState_e01, mkState_e02, mkState_e03, mkState_e04, Matrix.cons_val,
        Prod.mk.injEq]; constructor <;> rat_eq h2 h3 h6 h2m
    · rcases edge4_cases e with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals first | exact absurd (by decide : Incident (0 : Fin 5) _) hinc | rfl
  have hd4 : starDom 4 (readStar 4 (s0 (K := K))) := by
    simp only [starDom, readStar, s0]
    refine ⟨?_, ?_, ?_⟩
    · intro h; exact h2 (by linear_combination h)
    · intro h; exact h3 (by linear_combination h)
    · intro h; apply (one_ne_zero : (1 : K) ≠ 0); ring_nf at h; field_simp [h2] at h; linear_combination -h
  have hd3 : starDom 3 (readStar 3 t1) := by
    simp only [starDom, readStar, t1, starEdge_3_0, starEdge_3_1, starEdge_3_2, starEdge_3_3,
      mkState_e03, mkState_e13, mkState_e23, mkState_e34]
    refine ⟨one_ne_zero, one_ne_zero, ?_, ?_⟩
    · intro h; apply mul_ne_zero h2 h3; field_simp [h3] at h; linear_combination h
    · intro h; apply mul_ne_zero h2 h3; field_simp [h3] at h; linear_combination h
  have hd2 : starDom 2 (readStar 2 t2) := by
    simp only [starDom, readStar, t2, starEdge_2_1, starEdge_2_2, mkState_e12, mkState_e23]
    exact ⟨one_ne_zero, one_ne_zero⟩
  have hd1 : starDom 1 (readStar 1 t3) := by
    simp only [starDom, readStar, t3, starEdge_1_1, starEdge_1_3, mkState_e12, mkState_e14]
    refine ⟨?_, ?_⟩
    · intro h; apply h3; field_simp [h2] at h; linear_combination h
    · intro h; apply h3; field_simp [h2] at h; linear_combination h
  have hd0 : starDom 0 (readStar 0 t4) := by
    simp only [starDom, readStar, t4, starEdge_0_0, starEdge_0_1, starEdge_0_2, starEdge_0_3,
      mkState_e01, mkState_e02, mkState_e03, mkState_e04]
    exact ⟨one_ne_zero, one_ne_zero, one_ne_zero, one_ne_zero, by intro h; exact h2 (by linear_combination h)⟩
  have hfin : (List.finRange 5).reverse = [4, 3, 2, 1, 0] := by decide
  refine ⟨?_, ?_⟩
  · rw [hfin]; exact ⟨hd4, by rw [h4]; exact ⟨hd3, by rw [h3']; exact ⟨hd2, by rw [h2']; exact ⟨hd1, by rw [h1']; exact ⟨hd0, trivial⟩⟩⟩⟩⟩
  · simp only [rightPathV, runV, hfin, List.foldl_cons, List.foldl_nil, h4, h3', h2', h1', h0']

private theorem omegaN_sL (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0) :
    OmegaN (fun e ↦ nonSharedFactor e (sL (K := K) e)) := by
  refine omegaN_nonShared (sL (K := K)) ?_ ?_ <;> intro e <;>
    rcases edge4_cases e with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact one_ne_zero
  · exact inv_ne_zero h2
  · exact h2
  · exact inv_ne_zero h2
  · exact one_ne_zero
  · exact div_ne_zero h3 h2
  · exact neg_ne_zero.mpr one_ne_zero
  · exact div_ne_zero h2 h3
  · exact neg_ne_zero.mpr one_ne_zero
  · exact h2
  · exact one_ne_zero
  · exact h2
  · exact h2
  · exact inv_ne_zero h2
  · exact one_ne_zero
  · exact one_ne_zero
  · intro h; change (2 : K) + (-1) = 0 at h; exact one_ne_zero (by linear_combination h : (1 : K) = 0)
  · exact div_ne_zero h2 h3
  · exact one_ne_zero
  · intro h; change (1 : K) + 2 = 0 at h; exact h3 (by linear_combination h)

private theorem omegaN_sR (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0) :
    OmegaN (fun e ↦ nonSharedFactor e (sR (K := K) e)) := by
  have h4 : (4 : K) ≠ 0 := fun h ↦ mul_ne_zero h2 h2 (by linear_combination h)
  refine omegaN_nonShared (sR (K := K)) ?_ ?_ <;> intro e <;>
    rcases edge4_cases e with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact one_ne_zero
  · exact inv_ne_zero h2
  · exact h2
  · exact inv_ne_zero h2
  · exact one_ne_zero
  · exact one_ne_zero
  · exact neg_ne_zero.mpr (inv_ne_zero h2)
  · exact one_ne_zero
  · exact neg_ne_zero.mpr h2
  · exact div_ne_zero h4 h3
  · exact one_ne_zero
  · exact h2
  · exact h2
  · exact inv_ne_zero h2
  · exact one_ne_zero
  · exact one_ne_zero
  · intro h; apply h3; change (2 : K) + -(2⁻¹ : K) = 0 at h; field_simp [h2] at h; linear_combination h
  · exact one_ne_zero
  · exact one_ne_zero
  · intro h; apply mul_ne_zero h2 h3; change (2 : K) / 3 + 4 / 3 = 0 at h; field_simp [h3] at h; linear_combination h

private theorem tupleProduct_eq_canonicalProduct {X : Type*}
    (F : Edge 4 → X → Matrix (Tri 4) (Tri 4) K)
    (hsup : ∀ e x, Supported e (F e x)) (x : State 4 X) :
    tupleProduct blockProj (fun e ↦ F e (x e)) = canonicalProduct F x :=
  tupleProduct_eq_lprod (s := fun e ↦ F e (x e)) (fun e ↦ hsup e (x e))

private theorem nonSharedFactor_11 (e : Edge 4) (l : K × K) :
    nonSharedFactor e l (triOfEdge e 1) (triOfEdge e 1) = l.2 := by
  simp only [nonSharedFactor, blockEmbed4, Matrix.of_apply, triPos_triOfEdge, nonSharedBlock,
    triBlock, Matrix.cons_val_one, Matrix.cons_val_zero]

private theorem sL_ne_sR_and_gauge (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0)
    (hprod0 : canonicalProduct nonSharedFactor (sL (K := K)) =
      canonicalProduct nonSharedFactor (sR (K := K))) :
    OmegaN (fun e ↦ nonSharedFactor e (sL (K := K) e)) ∧
    OmegaN (fun e ↦ nonSharedFactor e (sR (K := K) e)) ∧
    (sL (K := K)) ≠ sR ∧
    ∃ g : TGauge 4 K, g ≠ 1 ∧
      (fun e ↦ nonSharedFactor e (sR (K := K) e)) =
        tact g (fun e ↦ nonSharedFactor e (sL (K := K) e)) := by
  have hOmL : OmegaN (fun e ↦ nonSharedFactor e (sL (K := K) e)) := omegaN_sL h2 h3
  have hOmR : OmegaN (fun e ↦ nonSharedFactor e (sR (K := K) e)) := omegaN_sR h2 h3
  have hne : (sL (K := K)) ≠ sR := by
    intro h
    have h13 := congrArg (fun f : State 4 (K × K) ↦ (f e13).2) h
    simp only [sL, sR, mkState_e13] at h13
    field_simp [h2] at h13
    exact one_ne_zero (by linear_combination h13 : (1 : K) = 0)
  have htup : tupleProduct blockProj (fun e ↦ nonSharedFactor e (sL (K := K) e)) =
      tupleProduct blockProj (fun e ↦ nonSharedFactor e (sR (K := K) e)) := by
    rw [tupleProduct_eq_canonicalProduct nonSharedFactor (fun e _ ↦ supported_blockEmbed4 e _) sL,
      tupleProduct_eq_canonicalProduct nonSharedFactor (fun e _ ↦ supported_blockEmbed4 e _) sR]
    exact hprod0
  obtain ⟨g, hg⟩ := gaugeLemmaOn_torus_four (K := K) _ _ hOmL hOmR.goodN htup.symm
  have hg_ne : g ≠ 1 := by
    rintro rfl
    have h1 : (fun e ↦ nonSharedFactor e (sR (K := K) e)) =
        (fun e ↦ nonSharedFactor e (sL (K := K) e)) := by
      have := (torusAction 4 K).act_one (fun e ↦ nonSharedFactor e (sL (K := K) e))
      exact hg.trans this
    have h13 := congrFun h1 e13
    have hent := congrFun (congrFun h13 (triOfEdge e13 1)) (triOfEdge e13 1)
    rw [nonSharedFactor_11, nonSharedFactor_11] at hent
    simp only [sL, sR, mkState_e13] at hent
    field_simp [h2] at hent
    exact one_ne_zero (by linear_combination -hent : (1 : K) = 0)
  exact ⟨hOmL, hOmR, hne, g, hg_ne, hg⟩

/-- **Main theorem (OP6 Part 2b — non-shared coupled two-sided birational `N = 4` `S-GAUGE`
counterexample):** over every field `K` with `(2 : K) ≠ 0` and `(3 : K) ≠ 0`, starting from the
all-`(1, 1)` state `s0`:
1. All 10 local star calls along both paths lie in `starDom` (where the local equation has unique
   solutions via `nonShared_local_iff`, and is two-sided birational via `nonShared_inv_local_iff`).
2. Both endpoints `leftPathV starMap s0` and `rightPathV starMap s0` embed into `OmegaN` (hence
   into `OmegaNPeel`) and have identical canonical 10-factor products.
3. The functional 4-simplex equation **fails**: `leftPathV starMap s0 ≠ rightPathV starMap s0`.
4. By the global gauge lemma at `N = 4`, the two endpoint matrix tuples differ by a **nontrivial**
   element `g ≠ 1` of the 20-dimensional triangle torus `TGauge 4 K`. -/
theorem nonShared_fourSimplex_fails (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0) :
    let xL := leftPathV (starMap (K := K)) s0
    let xR := rightPathV (starMap (K := K)) s0
    RunDomainV (starMap (K := K)) starDom (List.finRange 5) s0 ∧
    RunDomainV (starMap (K := K)) starDom (List.finRange 5).reverse s0 ∧
    OmegaN (fun e ↦ nonSharedFactor e (xL e)) ∧
    OmegaN (fun e ↦ nonSharedFactor e (xR e)) ∧
    canonicalProduct nonSharedFactor xL = canonicalProduct nonSharedFactor xR ∧
    xL ≠ xR ∧
    ∃ g : TGauge 4 K, g ≠ 1 ∧
      (fun e ↦ nonSharedFactor e (xR e)) = tact g (fun e ↦ nonSharedFactor e (xL e)) := by
  dsimp only
  obtain ⟨hdomL, hxL⟩ := left_trace (K := K) h2 h3
  obtain ⟨hdomR, hxR⟩ := right_trace (K := K) h2 h3
  have hprod0 : canonicalProduct nonSharedFactor (leftPathV (starMap (K := K)) s0) =
      canonicalProduct nonSharedFactor (rightPathV (starMap (K := K)) s0) :=
    canonicalProduct_pathsV disjointCommute_nonShared
      (fun v q hq ↦ (nonShared_local_iff v q (starMap v q) hq).mpr rfl) s0 hdomL hdomR
  rw [hxL, hxR] at hprod0 ⊢
  obtain ⟨hOmL, hOmR, hne, g, hg_ne, hg⟩ := sL_ne_sR_and_gauge h2 h3 hprod0
  exact ⟨hdomL, hdomR, hOmL, hOmR, hprod0, hne, g, hg_ne, hg⟩

end IntegrableSystems.Simplex.OP6HigherN.NonSharedCounterexample
