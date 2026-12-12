module

public import IntegrableSystems.Simplex.YBSubquotient.NSimplexCriterion
public import IntegrableSystems.Simplex.NSimplex.FourSimplex
public import IntegrableSystems.Simplex.SGaugeN4.Obstruction

/-!
# Instantiating the arbitrary-`N` subquotient criterion at `N = 4` on `nonInertBlock`

This file bridges the `3 × 3` local tetrahedron equation (`GaugeFourSimplex.LocalEquation4` /
`FourSimplex`) with the `N = 4` triangle-torus model of `NSimplexCriterion.lean`, and instantiates
the arbitrary-`N` subquotient criterion at `N + 1 = 4` on the non-inert birational `ShapeA` family

    nonInertBlock (a, c) = [[a, 0, 0], [c, a + 1, 0], [0, 0, a + 2]]

from `SGaugeN4/Obstruction.lean`:

1. **Triangle-block embedding (`blockEmbed4`, `localRel4_iff_localEquation4`):**
   Every `3 × 3` matrix `M` embeds on the three triangles of `K₅` containing an edge `e : Edge 4`
   (ordered by the third vertex). At every vertex `v : Fin 5`, the four incident star factors act on
   the six triangles containing `v` via `emb123, emb145, emb246, emb356` and as `1` on the four
   remaining triangles; hence the `NSimplex` local relation at every vertex `v` is equivalent to
   `LocalEquation4`.
2. **Failure of one-sided rigidity (`not_rightRigid_nonInert`, `not_leftRigid_nonInert`):**
   Over every field with `(2 : K) ≠ 0`, `(3 : K) ≠ 0`, `(4 : K) ≠ 0` (e.g. `CharZero K`),
   `nonInertBlock` is **neither right-rigid nor left-rigid**, so neither
   `isNSimplexMap_of_rightRigid'` nor `isNSimplexMap_of_leftRigid'` applies.
3. **Subquotient descent and fibre rigidity (`nonInert_descendsRight`, `nonInert_fibreLeftRigidAt`):**
   Projecting to `π(a, c) = a`, `nonInertMap` descends to the identity 3-simplex map `id`, and
   `blockEmbed4 e ∘ nonInertBlock` is fibre-left-rigid along `π` on every label with
   `a, a + 1, a + 2 ≠ 0`.
4. **Conceptual 4-simplex proof (`nonInert_fourSimplex_via_subquotient`):**
   Instantiating `YBSubquotient.paths_eq_of_subquotient_right` at `N + 1 = 4` (translated via
   `NSimplex.leftPath_lift4`, `rightPath_lift4`) yields the functional 4-simplex equation for
   `nonInertMap` on `PathsDomain` states over every field `K`.
-/

@[expose] public section

namespace IntegrableSystems.Simplex.YBSubquotient.FourSimplexInstance

open Matrix
open IntegrableSystems.Simplex.NSimplex
open IntegrableSystems.Simplex.GaugeClass3.NGauge
open IntegrableSystems.Simplex.GaugeClass4.NGlobal
open IntegrableSystems.Simplex.TrackT.LocalTetrahedron3x3 (emb123 emb145 emb246 emb356)
open IntegrableSystems.Simplex.GaugeFourSimplex (LocalEquation4)
open IntegrableSystems.Simplex.SGaugeN4.Obstruction (nonInertBlock nonInertMap nonInertDisc
  nonInert_local_iff)

/-! ### Embedding `3 × 3` blocks into `Matrix (Tri 4) (Tri 4) K` -/

/-- The third vertex of a triangle `t : Tri 4` containing edge `e : Edge 4`, or `none`. -/
def thirdVert (e : Edge 4) (t : Tri 4) : Option (Fin 5) :=
  if e = t.ab then some t.1.2.2
  else if e = t.ac then some t.1.2.1
  else if e = t.bc then some t.1.1
  else none

/-- The `Fin 3` position of a triangle `t : Tri 4` among the three triangles containing `e`,
ordered by the third vertex. -/
def triPos (e : Edge 4) (t : Tri 4) : Option (Fin 3) :=
  match thirdVert e t with
  | none => none
  | some w =>
    if h1 : w.val < e.lo then
      some ⟨w.val, by have := e.lo_lt_hi; have := e.hi_le; omega⟩
    else if h2 : w.val < e.hi then
      some ⟨w.val - 1, by have := e.lo_lt_hi; have := e.hi_le; omega⟩
    else
      some ⟨w.val - 2, by have := w.isLt; omega⟩

theorem triPos_isSome_iff : ∀ (e : Edge 4) (t : Tri 4), (triPos e t).isSome ↔ Contains e t := by
  decide

/-- The `r`-th vertex of `Fin 5` not equal to `e.1.1` or `e.1.2`. -/
def otherVert (e : Edge 4) (r : Fin 3) : Fin 5 :=
  if r.val < e.lo then ⟨r.val, by omega⟩
  else if r.val + 1 < e.hi then ⟨r.val + 1, by omega⟩
  else ⟨r.val + 2, by omega⟩

private theorem otherVert_ne_fst (e : Edge 4) (r : Fin 3) : otherVert e r ≠ e.1.1 := by
  revert e r; decide

private theorem otherVert_ne_snd (e : Edge 4) (r : Fin 3) : otherVert e r ≠ e.1.2 := by
  revert e r; decide

/-- The `r`-th triangle containing `e : Edge 4`, ordered by its third vertex. -/
def triOfEdge (e : Edge 4) (r : Fin 3) : Tri 4 :=
  let w := otherVert e r
  if h1 : w < e.1.1 then ⟨(w, e.1.1, e.1.2), h1, e.2⟩
  else if h2 : w < e.1.2 then
    ⟨(e.1.1, w, e.1.2), lt_of_le_of_ne (not_lt.mp h1) (otherVert_ne_fst e r).symm, h2⟩
  else
    ⟨(e.1.1, e.1.2, w), e.2, lt_of_le_of_ne (not_lt.mp h2) (otherVert_ne_snd e r).symm⟩

theorem triPos_triOfEdge : ∀ (e : Edge 4) (r : Fin 3), triPos e (triOfEdge e r) = some r := by
  decide

theorem triOfEdge_triPos : ∀ (e : Edge 4) (t : Tri 4) (r : Fin 3),
    triPos e t = some r → triOfEdge e r = t := by
  decide

/-- Embed a `3 × 3` matrix `M` onto the three triangles of `K₅` containing `e : Edge 4`. -/
def blockEmbed4 {K : Type*} [Semiring K] (e : Edge 4) (M : Matrix (Fin 3) (Fin 3) K) :
    Matrix (Tri 4) (Tri 4) K :=
  Matrix.of fun i j ↦
    match triPos e i, triPos e j with
    | some r, some c => M r c
    | _, _ => (1 : Matrix (Tri 4) (Tri 4) K) i j

theorem supported_blockEmbed4 {K : Type*} [Field K] (e : Edge 4)
    (M : Matrix (Fin 3) (Fin 3) K) : Supported e (blockEmbed4 e M) := by
  intro i j hij
  simp only [blockEmbed4, Matrix.of_apply]
  cases hi : triPos e i with
  | none => rfl
  | some r =>
    cases hj : triPos e j with
    | none => rfl
    | some c =>
      exfalso
      apply hij
      exact ⟨(triPos_isSome_iff e i).mp (by simp [hi]), (triPos_isSome_iff e j).mp (by simp [hj])⟩

theorem blockEmbed4_mul {K : Type*} [Semiring K] (e : Edge 4)
    (M N : Matrix (Fin 3) (Fin 3) K) :
    blockEmbed4 e (M * N) = blockEmbed4 e M * blockEmbed4 e N := by
  ext i j
  simp only [blockEmbed4, Matrix.of_apply, Matrix.mul_apply]
  cases hi : triPos e i with
  | none =>
    simp only [hi, Matrix.one_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
      Finset.mem_univ, ↓reduceIte]
  | some r =>
    cases hj : triPos e j with
    | none =>
      have hne : i ≠ j := fun heq ↦ by subst heq; rw [hi] at hj; cases hj
      rw [Matrix.one_apply_ne hne]
      refine (Finset.sum_eq_zero fun k _ ↦ ?_).symm
      by_cases hkj : k = j
      · subst hkj
        rw [hj, Matrix.one_apply_ne hne, zero_mul]
      · cases htk : triPos e k <;> simp [Matrix.one_apply_ne hkj]
    | some c =>
      have hsum : ∑ k : Tri 4,
          (match some r, triPos e k with
            | some r', some c' => M r' c' | _, _ => (1 : Matrix (Tri 4) (Tri 4) K) i k) *
          (match triPos e k, some c with
            | some r', some c' => N r' c' | _, _ => (1 : Matrix (Tri 4) (Tri 4) K) k j) =
          ∑ m : Fin 3, M r m * N m c := by
        rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image (triOfEdge e)))]
        · rw [Finset.sum_image (fun a _ b _ hab ↦ by
            have := congrArg (triPos e) hab
            rw [triPos_triOfEdge, triPos_triOfEdge] at this
            exact Option.some.inj this)]
          refine Finset.sum_congr rfl fun m _ ↦ ?_
          simp [triPos_triOfEdge]
        · intro k _ hk
          cases htk : triPos e k with
          | none =>
            have hki : i ≠ k := fun heq ↦ by subst heq; rw [hi] at htk; cases htk
            simp [Matrix.one_apply_ne hki]
          | some m =>
            exfalso
            apply hk
            exact Finset.mem_image.mpr ⟨m, Finset.mem_univ m, triOfEdge_triPos e k m htk⟩
      exact hsum.symm

theorem blockEmbed4_one {K : Type*} [Semiring K] (e : Edge 4) :
    blockEmbed4 e (1 : Matrix (Fin 3) (Fin 3) K) = 1 := by
  ext i j
  simp only [blockEmbed4, Matrix.of_apply]
  cases hi : triPos e i with
  | none => rfl
  | some r =>
    cases hj : triPos e j with
    | none => rfl
    | some c =>
      by_cases hrc : r = c
      · subst hrc
        have hij : i = j := by
          rw [← triOfEdge_triPos e i r hi, ← triOfEdge_triPos e j r hj]
        subst hij; simp
      · have hij : i ≠ j := fun heq ↦ by
          subst heq; rw [hi] at hj; exact hrc (Option.some.inj hj)
        simp only [Matrix.one_apply_ne hrc, Matrix.one_apply_ne hij]

/-! ### Exact equivalence between `NSimplex` star relations at `N = 4` and `LocalEquation4` -/

/-- The six ordered pairs `a < b` in `Fin 4`. -/
def pair6 : Fin 6 → {p : Fin 4 × Fin 4 // p.1 < p.2} :=
  ![⟨(0, 1), by decide⟩, ⟨(0, 2), by decide⟩, ⟨(0, 3), by decide⟩,
    ⟨(1, 2), by decide⟩, ⟨(1, 3), by decide⟩, ⟨(2, 3), by decide⟩]

/-- The six triangles of `K₅` containing vertex `v`, ordered by `pair6` on `v.succAbove`. -/
def starTri (v : Fin 5) (p : Fin 6) : Tri 4 :=
  let a := v.succAbove (pair6 p).1.1
  let b := v.succAbove (pair6 p).1.2
  have hab : a < b := v.succAbove_lt_succAbove_iff.mpr (pair6 p).2
  if h1 : v < a then ⟨(v, a, b), h1, hab⟩
  else if h2 : v < b then
    ⟨(a, v, b), lt_of_le_of_ne (not_lt.mp h1) (Fin.succAbove_ne v _), h2⟩
  else
    ⟨(a, b, v), hab, lt_of_le_of_ne (not_lt.mp h2) (Fin.succAbove_ne v _)⟩

/-- Whether triangle `t` contains vertex `v`. -/
def triHasVert (v : Fin 5) (t : Tri 4) : Bool :=
  decide (v = t.1.1 ∨ v = t.1.2.1 ∨ v = t.1.2.2)

theorem starTri_inj : ∀ v : Fin 5, Function.Injective (starTri v) := by
  intro v a b h; revert v a b h; decide

theorem triHasVert_iff_mem_starTri : ∀ (v : Fin 5) (t : Tri 4),
    triHasVert v t = true ↔ t ∈ Finset.univ.image (starTri v) := by
  decide

private theorem blockDiag_starEdge {K : Type*} [Field K] (v : Fin 5) (k : Fin 4)
    (M : Matrix (Fin 3) (Fin 3) K) (i j : Tri 4) (h : triHasVert v i ≠ triHasVert v j) :
    blockEmbed4 (starEdge v k) M i j = 0 := by
  have hnot : ¬ (Contains (starEdge v k) i ∧ Contains (starEdge v k) j) := by
    revert v k i j h; decide
  rw [supported_blockEmbed4 (starEdge v k) M i j hnot]
  have hne : i ≠ j := fun heq ↦ h (congrArg (triHasVert v) heq)
  exact Matrix.one_apply_ne hne

private theorem blockEmbed4_starEdge_outside {K : Type*} [Field K] (v : Fin 5) (k : Fin 4)
    (M : Matrix (Fin 3) (Fin 3) K) (i j : Tri 4)
    (hi : triHasVert v i = false ∨ triHasVert v j = false) :
    blockEmbed4 (starEdge v k) M i j = (1 : Matrix (Tri 4) (Tri 4) K) i j := by
  have hnot : ¬ (Contains (starEdge v k) i ∧ Contains (starEdge v k) j) := by
    revert v k i j hi; decide
  exact supported_blockEmbed4 (starEdge v k) M i j hnot

private theorem submatrix_mul_of_triHasVert {K : Type*} [Semiring K] (v : Fin 5)
    {P Q : Matrix (Tri 4) (Tri 4) K}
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

private theorem mul_outside_eq_one {K : Type*} [Semiring K] (v : Fin 5)
    {P Q : Matrix (Tri 4) (Tri 4) K}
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

/-! Fast combinatorial identification of `triPos (starEdge v k) (starTri v p)` (30 cases each). -/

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

private theorem submatrix_starEdge_zero {K : Type*} [CommRing K] (v : Fin 5)
    (M : Matrix (Fin 3) (Fin 3) K) :
    (blockEmbed4 (starEdge v 0) M).submatrix (starTri v) (starTri v) = emb123 M := by
  ext i j
  simp only [Matrix.submatrix_apply, blockEmbed4, Matrix.of_apply, triPos_starEdge_zero]
  fin_cases i <;> fin_cases j <;> simp [emb123, (starTri_inj v).eq_iff]

private theorem submatrix_starEdge_one {K : Type*} [CommRing K] (v : Fin 5)
    (M : Matrix (Fin 3) (Fin 3) K) :
    (blockEmbed4 (starEdge v 1) M).submatrix (starTri v) (starTri v) = emb145 M := by
  ext i j
  simp only [Matrix.submatrix_apply, blockEmbed4, Matrix.of_apply, triPos_starEdge_one]
  fin_cases i <;> fin_cases j <;> simp [emb145, (starTri_inj v).eq_iff]

private theorem submatrix_starEdge_two {K : Type*} [CommRing K] (v : Fin 5)
    (M : Matrix (Fin 3) (Fin 3) K) :
    (blockEmbed4 (starEdge v 2) M).submatrix (starTri v) (starTri v) = emb246 M := by
  ext i j
  simp only [Matrix.submatrix_apply, blockEmbed4, Matrix.of_apply, triPos_starEdge_two]
  fin_cases i <;> fin_cases j <;> simp [emb246, (starTri_inj v).eq_iff]

private theorem submatrix_starEdge_three {K : Type*} [CommRing K] (v : Fin 5)
    (M : Matrix (Fin 3) (Fin 3) K) :
    (blockEmbed4 (starEdge v 3) M).submatrix (starTri v) (starTri v) = emb356 M := by
  ext i j
  simp only [Matrix.submatrix_apply, blockEmbed4, Matrix.of_apply, triPos_starEdge_three]
  fin_cases i <;> fin_cases j <;> simp [emb356, (starTri_inj v).eq_iff]

/-- **Vertex-star bridge at `N = 4`:** for any `3 × 3` matrix family `A : X → M₃(K)` and every
vertex `v : Fin 5`, the `NSimplex` star relation of `blockEmbed4 ∘ A` is equivalent to
`LocalEquation4 A`. -/
theorem localRel4_iff_localEquation4 {K X : Type*} [Field K]
    (A : X → Matrix (Fin 3) (Fin 3) K) (v : Fin 5) (q q' : Fin 4 → X) :
    (List.ofFn fun k ↦ factorOf blockProj (fun e a ↦ blockEmbed4 e (A a)) (starEdge v k) (q k)).reverse.prod =
      (List.ofFn fun k ↦ factorOf blockProj (fun e a ↦ blockEmbed4 e (A a)) (starEdge v k) (q' k)).prod ↔
      LocalEquation4 A (q 0, q 1, q 2, q 3) (q' 0, q' 1, q' 2, q' 3) := by
  have hproj : ∀ (k : Fin 4) (a : X),
      factorOf blockProj (fun e a ↦ blockEmbed4 e (A a)) (starEdge v k) a =
        blockEmbed4 (starEdge v k) (A a) :=
    fun k a ↦ blockProj_of_supported (supported_blockEmbed4 _ _)
  have hs2 : (Fin.succ 2 : Fin 4) = 3 := rfl
  simp only [hproj, List.ofFn_succ, List.ofFn_zero, List.reverse_cons, List.reverse_nil,
    List.nil_append, List.cons_append, List.prod_cons, List.prod_nil, mul_one,
    Fin.succ_zero_eq_one, Fin.succ_one_eq_two, hs2]
  set E0' := blockEmbed4 (starEdge v 0) (A (q' 0))
  set E1' := blockEmbed4 (starEdge v 1) (A (q' 1))
  set E2' := blockEmbed4 (starEdge v 2) (A (q' 2))
  set E3' := blockEmbed4 (starEdge v 3) (A (q' 3))
  set E0 := blockEmbed4 (starEdge v 0) (A (q 0))
  set E1 := blockEmbed4 (starEdge v 1) (A (q 1))
  set E2 := blockEmbed4 (starEdge v 2) (A (q 2))
  set E3 := blockEmbed4 (starEdge v 3) (A (q 3))
  have bd : ∀ (k : Fin 4) (a : X), ∀ i j, triHasVert v i ≠ triHasVert v j →
      blockEmbed4 (starEdge v k) (A a) i j = 0 := fun k a ↦ blockDiag_starEdge v k (A a)
  have out : ∀ (k : Fin 4) (a : X), ∀ i j, triHasVert v i = false ∨ triHasVert v j = false →
      blockEmbed4 (starEdge v k) (A a) i j = (1 : Matrix (Tri 4) (Tri 4) K) i j :=
    fun k a ↦ blockEmbed4_starEdge_outside v k (A a)
  have hsubR : (E0' * (E1' * (E2' * E3'))).submatrix (starTri v) (starTri v) =
      emb123 (A (q' 0)) * emb145 (A (q' 1)) * emb246 (A (q' 2)) * emb356 (A (q' 3)) := by
    rw [submatrix_mul_of_triHasVert v (bd 0 _), submatrix_mul_of_triHasVert v (bd 1 _),
      submatrix_mul_of_triHasVert v (bd 2 _),
      submatrix_starEdge_zero, submatrix_starEdge_one, submatrix_starEdge_two,
      submatrix_starEdge_three]
    simp only [mul_assoc]
  have hsubL : (E3 * (E2 * (E1 * E0))).submatrix (starTri v) (starTri v) =
      emb356 (A (q 3)) * emb246 (A (q 2)) * emb145 (A (q 1)) * emb123 (A (q 0)) := by
    rw [submatrix_mul_of_triHasVert v (bd 3 _), submatrix_mul_of_triHasVert v (bd 2 _),
      submatrix_mul_of_triHasVert v (bd 1 _),
      submatrix_starEdge_zero, submatrix_starEdge_one, submatrix_starEdge_two,
      submatrix_starEdge_three]
    simp only [mul_assoc]
  have houtR : ∀ i j, triHasVert v i = false ∨ triHasVert v j = false →
      (E0' * (E1' * (E2' * E3'))) i j = (1 : Matrix (Tri 4) (Tri 4) K) i j :=
    mul_outside_eq_one v (out 0 _) (mul_outside_eq_one v (out 1 _) (mul_outside_eq_one v (out 2 _) (out 3 _)))
  have houtL : ∀ i j, triHasVert v i = false ∨ triHasVert v j = false →
      (E3 * (E2 * (E1 * E0))) i j = (1 : Matrix (Tri 4) (Tri 4) K) i j :=
    mul_outside_eq_one v (out 3 _) (mul_outside_eq_one v (out 2 _) (mul_outside_eq_one v (out 1 _) (out 0 _)))
  constructor
  · intro h
    have hs := congrArg (fun M : Matrix (Tri 4) (Tri 4) K ↦ M.submatrix (starTri v) (starTri v)) h
    rw [hsubL, hsubR] at hs
    exact hs.symm
  · intro h
    ext i j
    by_cases hi : triHasVert v i = true
    · by_cases hj : triHasVert v j = true
      · obtain ⟨pi, -, rfl⟩ := Finset.mem_image.mp ((triHasVert_iff_mem_starTri v i).mp hi)
        obtain ⟨pj, -, rfl⟩ := Finset.mem_image.mp ((triHasVert_iff_mem_starTri v j).mp hj)
        have h1 : (E3 * (E2 * (E1 * E0))) (starTri v pi) (starTri v pj) =
            (E3 * (E2 * (E1 * E0))).submatrix (starTri v) (starTri v) pi pj := rfl
        have h2 : (E0' * (E1' * (E2' * E3'))) (starTri v pi) (starTri v pj) =
            (E0' * (E1' * (E2' * E3'))).submatrix (starTri v) (starTri v) pi pj := rfl
        rw [h1, h2, hsubL, hsubR]
        exact congrFun (congrFun h.symm pi) pj
      · have hjf : triHasVert v j = false := Bool.eq_false_iff.mpr hj
        rw [houtL i j (Or.inr hjf), houtR i j (Or.inr hjf)]
    · have hif : triHasVert v i = false := Bool.eq_false_iff.mpr hi
      rw [houtL i j (Or.inl hif), houtR i j (Or.inl hif)]

/-! ### Instantiation on `SGaugeN4.Obstruction.nonInertBlock` -/

section NonInert

variable {K : Type*} [Field K]

/-- Labels for `nonInertBlock` with nonzero diagonal entries (`a ≠ 0, -1, -2`). -/
abbrev NonInertLabel (K : Type*) [Field K] :=
  {p : K × K // p.1 ≠ 0 ∧ p.1 + 1 ≠ 0 ∧ p.1 + 2 ≠ 0}

/-- The `3 × 3` matrix inverse of `nonInertBlock (a, c)` when `a, a + 1, a + 2 ≠ 0`. -/
def nonInertBlockInv (l : NonInertLabel K) : Matrix (Fin 3) (Fin 3) K :=
  !![l.1.1⁻¹, 0, 0;
    -l.1.2 / (l.1.1 * (l.1.1 + 1)), (l.1.1 + 1)⁻¹, 0;
    0, 0, (l.1.1 + 2)⁻¹]

theorem nonInertBlock_mul_inv (l : NonInertLabel K) :
    nonInertBlock l.1 * nonInertBlockInv l = 1 := by
  obtain ⟨⟨a, c⟩, ha0, ha1, ha2⟩ := l
  dsimp only at ha0 ha1 ha2
  ext i j
  fin_cases i <;> fin_cases j <;>
    (simp [nonInertBlock, nonInertBlockInv, Matrix.mul_apply, Fin.sum_univ_three];
     try (field_simp; try ring))

theorem nonInertBlock_inv_mul (l : NonInertLabel K) :
    nonInertBlockInv l * nonInertBlock l.1 = 1 := by
  obtain ⟨⟨a, c⟩, ha0, ha1, ha2⟩ := l
  dsimp only at ha0 ha1 ha2
  ext i j
  fin_cases i <;> fin_cases j <;>
    (simp [nonInertBlock, nonInertBlockInv, Matrix.mul_apply, Fin.sum_univ_three];
     try (field_simp; try ring))

/-- The `10 × 10` triangle-embedded block family for `nonInertBlock`. -/
def nonInertFamily (e : Edge 4) (l : NonInertLabel K) : Matrix (Tri 4) (Tri 4) K :=
  blockEmbed4 e (nonInertBlock l.1)

theorem nonInertFamily_mul_inv (e : Edge 4) (l : NonInertLabel K) :
    nonInertFamily e l * blockEmbed4 e (nonInertBlockInv l) = 1 := by
  rw [nonInertFamily, ← blockEmbed4_mul, nonInertBlock_mul_inv, blockEmbed4_one]

theorem nonInertFamily_inv_mul (e : Edge 4) (l : NonInertLabel K) :
    blockEmbed4 e (nonInertBlockInv l) * nonInertFamily e l = 1 := by
  rw [nonInertFamily, ← blockEmbed4_mul, nonInertBlock_inv_mul, blockEmbed4_one]

theorem nonInertFamily_det_ne_zero (e : Edge 4) (l : NonInertLabel K) :
    (nonInertFamily e l).det ≠ 0 := by
  intro h
  have h1 := congrArg Matrix.det (nonInertFamily_mul_inv e l)
  rw [Matrix.det_mul, h, zero_mul, Matrix.det_one] at h1
  exact zero_ne_one h1

theorem nonInertFamily_inv_eq (e : Edge 4) (l : NonInertLabel K) :
    (nonInertFamily e l)⁻¹ = blockEmbed4 e (nonInertBlockInv l) :=
  Matrix.inv_eq_left_inv (nonInertFamily_inv_mul e l)

theorem nonInertFamily_diag_ne_zero (e : Edge 4) (l : NonInertLabel K) (t : Tri 4) :
    nonInertFamily e l t t ≠ 0 := by
  obtain ⟨⟨a, c⟩, ha0, ha1, ha2⟩ := l
  simp only [nonInertFamily, blockEmbed4, Matrix.of_apply]
  cases triPos e t with
  | none => simp
  | some r =>
    fin_cases r <;> simp [nonInertBlock, ha0, ha1, ha2]

theorem nonInertFamily_inv_diag_ne_zero (e : Edge 4) (l : NonInertLabel K) (t : Tri 4) :
    (nonInertFamily e l)⁻¹ t t ≠ 0 := by
  rw [nonInertFamily_inv_eq]
  obtain ⟨⟨a, c⟩, ha0, ha1, ha2⟩ := l
  simp only [blockEmbed4, Matrix.of_apply]
  cases triPos e t with
  | none => simp
  | some r =>
    fin_cases r <;> simp [nonInertBlockInv, ha0, ha1, ha2]

/-- Every state of `nonInertFamily` lies in `OmegaN` unconditionally! -/
theorem omegaN_nonInertFamily (x : State 4 (NonInertLabel K)) :
    OmegaN (blockLabels (nonInertFamily (K := K)) x) :=
  ⟨fun e ↦ supported_blockEmbed4 e _,
   fun e ↦ nonInertFamily_det_ne_zero e _,
   fun t ↦ nonInertFamily_diag_ne_zero t.ac _ t,
   fun t ↦ nonInertFamily_inv_diag_ne_zero t.ac _ t,
   fun t ↦ nonInertFamily_diag_ne_zero t.bc _ t,
   fun t ↦ nonInertFamily_inv_diag_ne_zero t.bc _ t⟩

private theorem one_add_one_ne_zero_of {K : Type*} [Field K] (h2 : (2 : K) ≠ 0) :
    (1 : K) + 1 ≠ 0 := by
  rwa [show (1 : K) + 1 = 2 by ring]

private theorem one_add_two_ne_zero_of {K : Type*} [Field K] (h3 : (3 : K) ≠ 0) :
    (1 : K) + 2 ≠ 0 := by
  rwa [show (1 : K) + 2 = 3 by ring]

private theorem two_add_one_ne_zero_of {K : Type*} [Field K] (h3 : (3 : K) ≠ 0) :
    (2 : K) + 1 ≠ 0 := by
  rwa [show (2 : K) + 1 = 3 by ring]

private theorem two_add_two_ne_zero_of {K : Type*} [Field K] (h4 : (4 : K) ≠ 0) :
    (2 : K) + 2 ≠ 0 := by
  rwa [show (2 : K) + 2 = 4 by ring]

/-- **Failure of one-sided right-rigidity:** `nonInertFamily` is NOT right-rigid when `(2 : K) ≠ 0`,
`(3 : K) ≠ 0`, `(4 : K) ≠ 0`, so `isNSimplexMap_of_rightRigid'` does NOT apply. -/
theorem not_rightRigid_nonInert (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0) (h4 : (4 : K) ≠ 0) :
    ¬ RightRigid (nonInertFamily (K := K)) := by
  intro hR
  let e0 : Edge 4 := ⟨(0, 1), by decide⟩
  let u : NonInertLabel K :=
    ⟨(1, 0), one_ne_zero, one_add_one_ne_zero_of h2, one_add_two_ne_zero_of h3⟩
  let v : NonInertLabel K :=
    ⟨(2, 0), h2, two_add_one_ne_zero_of h3, two_add_two_ne_zero_of h4⟩
  let d : Tri 4 → Kˣ := fun t ↦
    match triPos e0 t with
    | none => 1
    | some r =>
      ![Units.mk0 (2 : K) h2, Units.mk0 ((3 : K) / 2) (div_ne_zero h3 h2),
        Units.mk0 ((4 : K) / 3) (div_ne_zero h4 h3)] r
  have hsupp : ∀ t, ¬ Contains e0 t → d t = 1 := by
    intro t ht
    have hnone : triPos e0 t = none := by
      cases h : triPos e0 t with
      | none => rfl
      | some _ => exact (ht ((triPos_isSome_iff e0 t).mp (by simp [h]))).elim
    simp [d, hnone]
  have hmul : nonInertFamily e0 v = nonInertFamily e0 u * dgU d := by
    ext i j
    simp only [nonInertFamily, blockEmbed4, dgU, Matrix.mul_diagonal, Matrix.of_apply]
    cases hi : triPos e0 i with
    | none =>
      cases hj : triPos e0 j with
      | none => simp [d, hj]
      | some c =>
        have hne : i ≠ j := fun heq ↦ by subst heq; rw [hi] at hj; cases hj
        simp [Matrix.one_apply_ne hne]
    | some r =>
      cases hj : triPos e0 j with
      | none =>
        have hne : i ≠ j := fun heq ↦ by subst heq; rw [hi] at hj; cases hj
        simp [Matrix.one_apply_ne hne]
      | some c =>
        simp only [d, hj]
        fin_cases r <;> fin_cases c <;>
          (simp [nonInertBlock, u, v]; try (field_simp; ring))
  have h1 := hR e0 u v d hsupp hmul (triOfEdge e0 0)
  have hv : (d (triOfEdge e0 0) : K) = 2 := by simp [d, triPos_triOfEdge]
  rw [h1, Units.val_one] at hv
  have : (1 : K) = 0 := by linear_combination -hv
  exact one_ne_zero this

/-- **Failure of one-sided left-rigidity:** `nonInertFamily` is NOT left-rigid either, so
`isNSimplexMap_of_leftRigid'` does NOT apply. -/
theorem not_leftRigid_nonInert (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0) (h4 : (4 : K) ≠ 0) :
    ¬ LeftRigid (nonInertFamily (K := K)) := by
  intro hL
  let e0 : Edge 4 := ⟨(0, 1), by decide⟩
  let u : NonInertLabel K :=
    ⟨(1, 0), one_ne_zero, one_add_one_ne_zero_of h2, one_add_two_ne_zero_of h3⟩
  let v : NonInertLabel K :=
    ⟨(2, 0), h2, two_add_one_ne_zero_of h3, two_add_two_ne_zero_of h4⟩
  let d : Tri 4 → Kˣ := fun t ↦
    match triPos e0 t with
    | none => 1
    | some r =>
      ![Units.mk0 (2 : K) h2, Units.mk0 ((3 : K) / 2) (div_ne_zero h3 h2),
        Units.mk0 ((4 : K) / 3) (div_ne_zero h4 h3)] r
  have hsupp : ∀ t, ¬ Contains e0 t → d t = 1 := by
    intro t ht
    have hnone : triPos e0 t = none := by
      cases h : triPos e0 t with
      | none => rfl
      | some _ => exact (ht ((triPos_isSome_iff e0 t).mp (by simp [h]))).elim
    simp [d, hnone]
  have hmul : nonInertFamily e0 v = dgU d * nonInertFamily e0 u := by
    ext i j
    simp only [nonInertFamily, blockEmbed4, dgU, Matrix.diagonal_mul, Matrix.of_apply]
    cases hi : triPos e0 i with
    | none =>
      cases hj : triPos e0 j with
      | none => simp [d, hi]
      | some c =>
        have hne : i ≠ j := fun heq ↦ by subst heq; rw [hi] at hj; cases hj
        simp [Matrix.one_apply_ne hne]
    | some r =>
      cases hj : triPos e0 j with
      | none =>
        have hne : i ≠ j := fun heq ↦ by subst heq; rw [hi] at hj; cases hj
        simp [Matrix.one_apply_ne hne]
      | some c =>
        simp only [d, hi]
        fin_cases r <;> fin_cases c <;>
          (simp [nonInertBlock, u, v]; try (field_simp; ring))
  have h1 := hL e0 u v d hsupp hmul (triOfEdge e0 0)
  have hv : (d (triOfEdge e0 0) : K) = 2 := by simp [d, triPos_triOfEdge]
  rw [h1, Units.val_one] at hv
  have : (1 : K) = 0 := by linear_combination -hv
  exact one_ne_zero this

/-- `nonInertMap` lifted to `NonInertLabel K` (preserving `a ≠ 0, -1, -2`). -/
def nonInertMapSub (q : Quadruple (NonInertLabel K)) : Quadruple (NonInertLabel K) :=
  let r := nonInertMap (q.1.1, q.2.1.1, q.2.2.1.1, q.2.2.2.1)
  (⟨r.1, q.1.2⟩, ⟨r.2.1, q.2.1.2⟩, ⟨r.2.2.1, q.2.2.1.2⟩, ⟨r.2.2.2, q.2.2.2.2⟩)

/-- Local uniqueness domain on `Fin 4 → NonInertLabel K`: `nonInertDisc ≠ 0`. -/
def NonInertDomain (q : Fin 4 → NonInertLabel K) : Prop :=
  nonInertDisc (q 0).1.1 (q 1).1.1 (q 2).1.1 (q 3).1.1 ≠ 0

/-- `nonInertFamily` satisfies `LocalIffOn` on `NonInertDomain` at every vertex star of `K₅`. -/
theorem nonInert_localIffOn :
    LocalIffOn (factorOf blockProj (nonInertFamily (K := K)))
      (lift4 (nonInertMapSub (K := K))) (NonInertDomain (K := K)) := by
  intro v q hq q'
  have hrel := localRel4_iff_localEquation4 (fun l : NonInertLabel K ↦ nonInertBlock l.1) v q q'
  change (List.ofFn fun k ↦ factorOf blockProj (fun e a ↦ blockEmbed4 e (nonInertBlock a.1))
      (starEdge v k) (q k)).reverse.prod =
    (List.ofFn fun k ↦ factorOf blockProj (fun e a ↦ blockEmbed4 e (nonInertBlock a.1))
      (starEdge v k) (q' k)).prod ↔ _
  rw [hrel]
  have hiff := nonInert_local_iff ((q 0).1, (q 1).1, (q 2).1, (q 3).1)
    (q 0).2.1 (q 0).2.2.1 (q 0).2.2.2 (q 1).2.1 (q 1).2.2.1 (q 1).2.2.2 hq
    ((q' 0).1, (q' 1).1, (q' 2).1, (q' 3).1)
  change LocalEquation4 nonInertBlock ((q 0).1, (q 1).1, (q 2).1, (q 3).1)
      ((q' 0).1, (q' 1).1, (q' 2).1, (q' 3).1) ↔ _
  rw [hiff]
  constructor
  · intro heq
    funext k
    fin_cases k
    · exact Subtype.ext (congrArg Prod.fst heq)
    · exact Subtype.ext (congrArg (fun t ↦ t.2.1) heq)
    · exact Subtype.ext (congrArg (fun t ↦ t.2.2.1) heq)
    · exact Subtype.ext (congrArg (fun t ↦ t.2.2.2) heq)
  · rintro rfl
    rfl

/-- Along `π(a, c) = a`, slots `1, 2, 3` of `lift4 nonInertMapSub` descend to the identity
3-simplex map `id`. -/
theorem nonInert_descendsRight :
    DescendsRightN (lift4 (nonInertMapSub (K := K))) (NonInertDomain (K := K))
      (fun l : NonInertLabel K ↦ l.1.1) (id : (Fin 3 → K) → Fin 3 → K) := by
  intro q _ k
  fin_cases k <;> rfl

/-- `nonInertFamily` is fibre-left-rigid along `π(a, c) = a` at every edge and every label! -/
theorem nonInert_fibreLeftRigidAt (e : Edge 4) (l : NonInertLabel K) :
    FibreLeftRigidAtN (nonInertFamily (K := K)) (fun p : NonInertLabel K ↦ p.1.1) e l := by
  intro y d hsupp ha hmat t
  dsimp only at ha
  by_cases hc : Contains e t
  · have htt := congrFun (congrFun hmat t) t
    simp only [nonInertFamily, blockEmbed4, dgU, Matrix.diagonal_mul, Matrix.of_apply] at htt
    cases htr : triPos e t with
    | none =>
      have hsome := (triPos_isSome_iff e t).mpr hc
      rw [htr] at hsome
      exact Bool.noConfusion hsome
    | some r =>
      simp only [htr] at htt
      have hdiag_eq : nonInertBlock y.1 r r = nonInertBlock l.1 r r := by
        fin_cases r <;> simp [nonInertBlock, ha]
      have hne : nonInertBlock l.1 r r ≠ 0 := by
        obtain ⟨⟨a, c⟩, ha0, ha1, ha2⟩ := l
        fin_cases r <;> simp [nonInertBlock, ha0, ha1, ha2]
      rw [hdiag_eq] at htt
      exact Units.ext (mul_right_cancel₀ hne (by simpa using htt.symm))
  · exact hsupp t hc

/-- The identity map on `Fin N → Z` is an `N`-simplex map. -/
theorem isNSimplexMap_id {N : ℕ} {Z : Type*} :
    IsNSimplexMap (id : (Fin N → Z) → Fin N → Z) := by
  have hstep : ∀ (v : Fin (N + 1)) (x : State N Z), step (id : (Fin N → Z) → Fin N → Z) v x = x := by
    intro v x; funext e
    simp only [step, id_eq]
    split_ifs with h
    · simp [readStar, starEdge_starIndex]
    · rfl
  have hrun : ∀ (vs : List (Fin (N + 1))) (x : State N Z),
      run (id : (Fin N → Z) → Fin N → Z) vs x = x := by
    intro vs
    induction vs with
    | nil => intro _; rfl
    | cons v vs ih =>
      intro x
      change run (id : (Fin N → Z) → Fin N → Z) vs (step id v x) = x
      rw [hstep, ih]
  intro x
  simp [leftPath, rightPath, hrun]

/-- **Conceptual 4-simplex proof for `nonInertMap` via the arbitrary-`N` subquotient criterion:**
at every state `s : FourSimplex.State (NonInertLabel K)` whose 10 path inputs have nonzero
`nonInertDisc`, the functional 4-simplex equation holds directly from
`YBSubquotient.paths_eq_of_subquotient_right` at `N + 1 = 4`. -/
theorem nonInert_fourSimplex_via_subquotient (s : FourSimplex.State (NonInertLabel K))
    (hs : PathsDomain (lift4 (nonInertMapSub (K := K))) (NonInertDomain (K := K)) (s ∘ rk4)) :
    FourSimplex.leftPath (nonInertMapSub (K := K)) s =
      FourSimplex.rightPath (nonInertMapSub (K := K)) s := by
  have hN := paths_eq_of_subquotient_right (nonInertFamily (K := K))
    (lift4 (nonInertMapSub (K := K))) (NonInertDomain (K := K))
    (fun l : NonInertLabel K ↦ l.1.1) (id : (Fin 3 → K) → Fin 3 → K)
    (fun e l ↦ ⟨supported_blockEmbed4 e _, nonInertFamily_det_ne_zero e l⟩)
    nonInert_localIffOn nonInert_descendsRight (s ∘ rk4) hs (omegaN_nonInertFamily _)
    (isNSimplexMap_id (N := 3) (Z := K) _) (fun e _ ↦ nonInert_fibreLeftRigidAt e _)
  rw [leftPath_lift4, rightPath_lift4] at hN
  exact eq_of_comp_eq rk4_unrk4 hN

end NonInert

end IntegrableSystems.Simplex.YBSubquotient.FourSimplexInstance
