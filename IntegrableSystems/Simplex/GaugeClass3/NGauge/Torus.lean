module

public import IntegrableSystems.Simplex.GaugeClass3.NGauge.Abstract
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Tactic.NoncommRing

/-!
# The gauge torus of the N-simplex matrix product, for every `N`

The matrix model of the N-simplex equation (Bazhanov–Stroganov, Maillet–Nijhoff; at `N = 3`
the six-factor product of `GaugeClass`, at `N = 4` the ten-factor product of
`scripts/cas/gauge_four_simplex/gauge_dims.py`) has one matrix coordinate for each *triangle*
`t = {a < b < c}` of the complete graph on `0, …, N`. The factor of the edge `e` acts on the
`N - 1` triangles containing `e` (`Contains`) and is the identity on the others
(`Supported`, `blockProj`). Each triangle contains exactly three edges `ab < ac < bc`
(lexicographically), so each coordinate meets exactly three factors. Inserting a scalar and its
inverse between consecutive factors through a coordinate gives two free scalars `(α_t, β_t)` per
triangle: the torus `TGauge N K = Tri N → Kˣ × Kˣ` of dimension `2·C(N+1, 3)` (`8` for `N = 3`,
`20` for `N = 4`) acting by

    s_e ↦ diag(lmul g e) · s_e · diag(rmul g e),

with right multiplier `α_t` on `ab`, `β_t` on `ac`, and left multiplier `α_t⁻¹` on `ac`,
`β_t⁻¹` on `bc`.

Results (every `N`, every field):

* `torusAction`: a `GaugeAction` (`Abstract.lean`) for the embedding `blockProj`; in particular
  the torus preserves the canonical product (`prod_sandwich`, by a running diagonal `cum`).
* `disjointCommute_blockProj`: factors on disjoint edges commute (no triangle contains two
  disjoint edges), as required by `NSimplex.nSimplex_of_refactorization`.
* **One-sided rigidity** (`eq_one_of_rightRigid`, `eq_one_of_leftRigid`): if right
  multiplication of a block of the family by an invertible diagonal matrix (trivial off the block)
  stays in the family only for the identity, every torus element relating two label tuples is
  trivial. The proof peels the torus in lexicographic edge order (the left multipliers of an edge
  come from lexicographically earlier edges); for left rigidity in reverse order.
* `freeAt_of_isUnit`: the torus acts freely on tuples of invertible blocks.
* `isNSimplexMap_of_rightRigid`, `isNSimplexMap_of_leftRigid`: with the local iff and a
  *global gauge lemma* for this torus on a region containing the left endpoints (a hypothesis,
  `GaugeLemmaOn`), a one-sidedly rigid family is an N-simplex map.

The global gauge lemma itself is not proved here for `N ≥ 4` (it is `GaugeClass.exists_act6_of_prod6_eq`
at `N = 3`); numerically the ten-factor fibre at `N = 4` has dimension `20` for full and shape-A
blocks.
-/

@[expose] public section

namespace IntegrableSystems.Simplex.GaugeClass3.NGauge

open Matrix IntegrableSystems.Simplex.NSimplex

variable {N : ℕ} {K : Type*} [Field K]

/-- A triangle `{a < b < c}` of the complete graph on `0, …, N`. -/
abbrev Tri (N : ℕ) :=
  {p : Fin (N + 1) × Fin (N + 1) × Fin (N + 1) // p.1 < p.2.1 ∧ p.2.1 < p.2.2}

namespace Tri

/-- The edge `ab`. -/
def ab (t : Tri N) : Edge N := ⟨(t.1.1, t.1.2.1), t.2.1⟩

/-- The edge `ac`. -/
def ac (t : Tri N) : Edge N := ⟨(t.1.1, t.1.2.2), t.2.1.trans t.2.2⟩

/-- The edge `bc`. -/
def bc (t : Tri N) : Edge N := ⟨(t.1.2.1, t.1.2.2), t.2.2⟩

theorem lt₁ (t : Tri N) : t.1.1.val < t.1.2.1.val := t.2.1

theorem lt₂ (t : Tri N) : t.1.2.1.val < t.1.2.2.val := t.2.2

theorem ab_ne_ac (t : Tri N) : t.ab ≠ t.ac := fun h ↦ by
  have := (Edge.ext_iff'.1 h).2
  simp only [ab, ac, Edge.hi] at this
  have := t.lt₂
  omega

theorem ab_ne_bc (t : Tri N) : t.ab ≠ t.bc := fun h ↦ by
  have := (Edge.ext_iff'.1 h).1
  simp only [ab, bc, Edge.lo] at this
  have := t.lt₁
  omega

theorem ac_ne_bc (t : Tri N) : t.ac ≠ t.bc := fun h ↦ by
  have := (Edge.ext_iff'.1 h).1
  simp only [ac, bc, Edge.lo] at this
  have := t.lt₁
  omega

theorem lexLt_ab_ac (t : Tri N) : LexLt t.ab t.ac :=
  Or.inr ⟨rfl, t.lt₂⟩

theorem lexLt_ab_bc (t : Tri N) : LexLt t.ab t.bc := Or.inl t.lt₁

theorem lexLt_ac_bc (t : Tri N) : LexLt t.ac t.bc := Or.inl t.lt₁

end Tri

theorem lexLt_irrefl (e : Edge N) : ¬ LexLt e e := by
  unfold LexLt; omega

theorem lexLt_asymm {e f : Edge N} (h : LexLt e f) : ¬ LexLt f e := by
  unfold LexLt at *; omega

/-- The edge `e` is an edge of the triangle `t`. -/
def Contains (e : Edge N) (t : Tri N) : Prop := e = t.ab ∨ e = t.ac ∨ e = t.bc

instance (e : Edge N) (t : Tri N) : Decidable (Contains e t) :=
  inferInstanceAs (Decidable (_ ∨ _ ∨ _))

/-- Two edges of one triangle share a vertex. -/
theorem not_disjoint_of_contains {e f : Edge N} {t : Tri N} (he : Contains e t)
    (hf : Contains f t) : ¬ EdgeDisjoint e f := by
  have h₁ := t.lt₁
  have h₂ := t.lt₂
  rcases he with rfl | rfl | rfl <;> rcases hf with rfl | rfl | rfl <;>
    simp [EdgeDisjoint, Tri.ab, Tri.ac, Tri.bc, Edge.lo, Edge.hi]

/-! ### Supported matrices -/

/-- A matrix supported on the block of `e`: it is the identity off the triangles containing
`e`. -/
def Supported (e : Edge N) (m : Matrix (Tri N) (Tri N) K) : Prop :=
  ∀ i j, ¬ (Contains e i ∧ Contains e j) → m i j = (1 : Matrix (Tri N) (Tri N) K) i j

/-- The block of `m` on the triangles containing `e`, completed by the identity. -/
def blockProj (e : Edge N) (m : Matrix (Tri N) (Tri N) K) : Matrix (Tri N) (Tri N) K :=
  Matrix.of fun i j ↦ if Contains e i ∧ Contains e j then m i j else
    (1 : Matrix (Tri N) (Tri N) K) i j

theorem supported_blockProj (e : Edge N) (m : Matrix (Tri N) (Tri N) K) :
    Supported e (blockProj e m) := fun i j h ↦ by
  simp only [blockProj, Matrix.of_apply]
  split_ifs
  rfl

theorem blockProj_of_supported {e : Edge N} {m : Matrix (Tri N) (Tri N) K}
    (h : Supported e m) : blockProj e m = m := by
  ext i j
  simp only [blockProj, Matrix.of_apply]
  split_ifs with hij
  · rfl
  · exact (h i j hij).symm

/-- The diagonal matrix of a unit-valued function. -/
def dgU (u : Tri N → Kˣ) : Matrix (Tri N) (Tri N) K := diagonal fun t ↦ (u t : K)

theorem dgU_mul_dgU (u v : Tri N → Kˣ) : dgU u * dgU v = dgU (u * v) := by
  simp [dgU, diagonal_mul_diagonal]

theorem dgU_one : dgU (1 : Tri N → Kˣ) = 1 := by
  simp [dgU]

/-- A diagonal matrix trivial on the block of `e` commutes with every matrix supported on that
block. -/
theorem dgU_comm {e : Edge N} {P : Matrix (Tri N) (Tri N) K} (hP : Supported e P)
    {u : Tri N → Kˣ} (hu : ∀ t, Contains e t → u t = 1) : dgU u * P = P * dgU u := by
  ext i j
  simp only [dgU, diagonal_mul, mul_diagonal]
  by_cases hij : Contains e i ∧ Contains e j
  · rw [hu i hij.1, hu j hij.2]
    simp
  · rw [hP i j hij]
    by_cases h : i = j
    · subst h; rw [mul_comm]
    · simp [Matrix.one_apply_ne h]

/-- Sandwiching by diagonal matrices trivial off the block commutes with `blockProj`. -/
theorem blockProj_sandwich (e : Edge N) (m : Matrix (Tri N) (Tri N) K) {u v : Tri N → Kˣ}
    (hu : ∀ t, ¬ Contains e t → u t = 1) (hv : ∀ t, ¬ Contains e t → v t = 1) :
    blockProj e (dgU u * m * dgU v) = dgU u * blockProj e m * dgU v := by
  ext i j
  simp only [blockProj, dgU, diagonal_mul, mul_diagonal, Matrix.of_apply]
  split_ifs with hij
  · rfl
  · by_cases h : i = j
    · subst h
      have hi : ¬ Contains e i := fun hi ↦ hij ⟨hi, hi⟩
      simp [hu i hi, hv i hi]
    · simp [Matrix.one_apply_ne h]

/-- Supported matrices on disjoint edges commute. -/
theorem commute_of_disjoint {e f : Edge N} (hef : EdgeDisjoint e f)
    {P Q : Matrix (Tri N) (Tri N) K} (hP : Supported e P) (hQ : Supported f Q) :
    Commute P Q := by
  have key : ∀ {e f : Edge N}, EdgeDisjoint e f → ∀ {P Q : Matrix (Tri N) (Tri N) K},
      Supported e P → Supported f Q → (P - 1) * (Q - 1) = 0 := by
    intro e f hef P Q hP hQ
    ext i j
    simp only [Matrix.mul_apply, Matrix.zero_apply]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    by_cases hk : Contains e k
    · have hk' : ¬ Contains f k := fun h ↦ not_disjoint_of_contains hk h hef
      have : (Q - 1) k j = 0 := by
        rw [Matrix.sub_apply, hQ k j fun h ↦ hk' h.1, sub_self]
      rw [this, mul_zero]
    · have : (P - 1) i k = 0 := by
        rw [Matrix.sub_apply, hP i k fun h ↦ hk h.2, sub_self]
      rw [this, zero_mul]
  have h₁ := key hef hP hQ
  have h₂ := key (show EdgeDisjoint f e by unfold EdgeDisjoint at *; omega) hQ hP
  have e₁ : P * Q = (P - 1) * (Q - 1) + P + Q - 1 := by noncomm_ring
  have e₂ : Q * P = (Q - 1) * (P - 1) + P + Q - 1 := by noncomm_ring
  show P * Q = Q * P
  rw [e₁, e₂, h₁, h₂]

theorem disjointCommute_blockProj {X : Type*} (A : Edge N → X → Matrix (Tri N) (Tri N) K) :
    DisjointCommute (factorOf blockProj A) := fun _ _ hef _ _ ↦
  commute_of_disjoint hef (supported_blockProj _ _) (supported_blockProj _ _)

/-! ### The torus -/

/-- The gauge torus: two scalars per triangle. -/
abbrev TGauge (N : ℕ) (K : Type*) [Field K] := Tri N → Kˣ × Kˣ

/-- Right multipliers of the edge `e`: `α_t` if `e = ab`, `β_t` if `e = ac`. -/
def rmul (g : TGauge N K) (e : Edge N) (t : Tri N) : Kˣ :=
  if e = t.ab then (g t).1 else if e = t.ac then (g t).2 else 1

/-- Left multipliers of the edge `e`: `α_t⁻¹` if `e = ac`, `β_t⁻¹` if `e = bc`. -/
def lmul (g : TGauge N K) (e : Edge N) (t : Tri N) : Kˣ :=
  if e = t.ac then (g t).1⁻¹ else if e = t.bc then (g t).2⁻¹ else 1

theorem rmul_of_not {g : TGauge N K} {e : Edge N} {t : Tri N} (h : ¬ Contains e t) :
    rmul g e t = 1 := by
  simp only [Contains, not_or] at h
  simp [rmul, h.1, h.2.1]

theorem lmul_of_not {g : TGauge N K} {e : Edge N} {t : Tri N} (h : ¬ Contains e t) :
    lmul g e t = 1 := by
  simp only [Contains, not_or] at h
  simp [lmul, h.2.1, h.2.2]

/-- The torus action on tuples of matrices. -/
def tact (g : TGauge N K) (s : Edge N → Matrix (Tri N) (Tri N) K) :
    Edge N → Matrix (Tri N) (Tri N) K :=
  fun e ↦ dgU (lmul g e) * s e * dgU (rmul g e)

/-- The running diagonal after the edges of `p`: `α_t` after `ab`, `β_t` after `ac`, `1` after
`bc`. -/
def cum (g : TGauge N K) (p : List (Edge N)) (t : Tri N) : Kˣ :=
  if t.bc ∈ p then 1 else if t.ac ∈ p then (g t).2 else if t.ab ∈ p then (g t).1 else 1

/-- In the lexicographic list of all edges, the edges before `e` are exactly the edges
lexicographically smaller than `e`. -/
theorem mem_iff_lexLt {p q : List (Edge N)} {e : Edge N} (h : allEdges N = p ++ e :: q)
    (f : Edge N) : f ∈ p ↔ LexLt f e := by
  have hp := allEdges_pairwise (N := N)
  rw [h, List.pairwise_append] at hp
  obtain ⟨-, hq, hpq⟩ := hp
  constructor
  · exact fun hf ↦ hpq f hf e List.mem_cons_self
  · intro hfe
    have hf := mem_allEdges f
    rw [h] at hf
    rcases List.mem_append.1 hf with hf | hf
    · exact hf
    · rcases List.mem_cons.1 hf with rfl | hf
      · exact absurd hfe (lexLt_irrefl _)
      · exact absurd hfe (lexLt_asymm ((List.pairwise_cons.1 hq).1 f hf))

/-- One step of the running diagonal. -/
theorem cum_step (g : TGauge N K) {p q : List (Edge N)} {e : Edge N}
    (h : allEdges N = p ++ e :: q) (t : Tri N) :
    (Contains e t → cum g p t * lmul g e t = 1) ∧
      cum g p t * lmul g e t * rmul g e t = cum g (p ++ [e]) t := by
  have hm := mem_iff_lexLt h
  have n1 := t.ab_ne_ac
  have n2 := t.ab_ne_bc
  have n3 := t.ac_ne_bc
  have l1 := t.lexLt_ab_ac
  have l2 := t.lexLt_ab_bc
  have l3 := t.lexLt_ac_bc
  by_cases he : Contains e t
  · rcases he with rfl | rfl | rfl
    · simp [cum, lmul, rmul, hm, n1, n2, n1.symm, n2.symm, lexLt_irrefl, lexLt_asymm l1,
        lexLt_asymm l2]
    · simp [cum, lmul, rmul, hm, n1.symm, n3.symm, lexLt_irrefl, l1, lexLt_asymm l3]
    · simp [cum, lmul, rmul, hm, n2.symm, n3.symm, lexLt_irrefl, l3]
  · refine ⟨fun h' ↦ absurd h' he, ?_⟩
    simp only [Contains, not_or] at he
    rw [lmul_of_not (by simp [Contains, he]), rmul_of_not (by simp [Contains, he])]
    simp [cum, Ne.symm he.1, Ne.symm he.2.1, Ne.symm he.2.2]

/-- The sandwiched product along a prefix of the lexicographic edge list is the plain product
times the running diagonal. -/
theorem prod_sandwich_prefix (g : TGauge N K) (P : Edge N → Matrix (Tri N) (Tri N) K)
    (hP : ∀ e, Supported e (P e)) (p : List (Edge N)) :
    ∀ q, allEdges N = p ++ q →
      (p.map fun e ↦ dgU (lmul g e) * P e * dgU (rmul g e)).prod =
        (p.map P).prod * dgU (cum g p) := by
  induction p using List.reverseRecOn with
  | nil =>
    intro _ _
    have : cum g ([] : List (Edge N)) = 1 := funext fun t ↦ by simp [cum]
    simp [this, dgU_one]
  | append_singleton p e ih =>
    intro q hq
    have hq' : allEdges N = p ++ e :: q := by simpa using hq
    rw [List.map_append, List.prod_append, ih (e :: q) (by simpa using hq), List.map_append,
      List.prod_append]
    have hstep := cum_step g hq'
    have hc : dgU (cum g p) * dgU (lmul g e) * P e = P e * (dgU (cum g p) * dgU (lmul g e)) := by
      rw [dgU_mul_dgU]
      exact dgU_comm (hP e) fun t ht ↦ (hstep t).1 ht
    have hf : cum g p * lmul g e * rmul g e = cum g (p ++ [e]) := funext fun t ↦ (hstep t).2
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
    calc (p.map P).prod * dgU (cum g p) * (dgU (lmul g e) * P e * dgU (rmul g e))
        = (p.map P).prod * (dgU (cum g p) * dgU (lmul g e) * P e) * dgU (rmul g e) := by
          simp only [mul_assoc]
      _ = (p.map P).prod * P e * dgU (cum g (p ++ [e])) := by
          rw [hc, ← hf, ← dgU_mul_dgU, ← dgU_mul_dgU]
          simp only [mul_assoc]

/-- **The torus preserves the canonical product.** -/
theorem prod_sandwich (g : TGauge N K) (P : Edge N → Matrix (Tri N) (Tri N) K)
    (hP : ∀ e, Supported e (P e)) :
    ((allEdges N).map fun e ↦ dgU (lmul g e) * P e * dgU (rmul g e)).prod =
      ((allEdges N).map P).prod := by
  rw [prod_sandwich_prefix g P hP (allEdges N) [] (by simp)]
  have : cum g (allEdges N) = 1 := funext fun t ↦ by simp [cum, mem_allEdges]
  rw [this, dgU_one, mul_one]

theorem lmul_mul (g h : TGauge N K) (e : Edge N) : lmul g e * lmul h e = lmul (g * h) e := by
  funext t
  simp only [lmul, Pi.mul_apply, Prod.fst_mul, Prod.snd_mul]
  split_ifs <;> simp [mul_comm]

theorem rmul_mul (g h : TGauge N K) (e : Edge N) : rmul h e * rmul g e = rmul (g * h) e := by
  funext t
  simp only [rmul, Pi.mul_apply, Prod.fst_mul, Prod.snd_mul]
  split_ifs <;> simp [mul_comm]

theorem lmul_one (e : Edge N) : lmul (1 : TGauge N K) e = 1 := by
  funext t
  simp only [lmul, Pi.one_apply, Prod.fst_one, Prod.snd_one, inv_one]
  split_ifs <;> rfl

theorem rmul_one (e : Edge N) : rmul (1 : TGauge N K) e = 1 := by
  funext t
  simp only [rmul, Pi.one_apply, Prod.fst_one, Prod.snd_one]
  split_ifs <;> rfl

variable (N K) in
/-- **The torus as a gauge action**, for every `N`, with the block embedding `blockProj`. -/
def torusAction : GaugeAction N (Matrix (Tri N) (Tri N) K) (Matrix (Tri N) (Tri N) K)
    (TGauge N K) blockProj where
  act := tact
  act_one s := funext fun e ↦ by simp [tact, lmul_one, rmul_one, dgU_one]
  act_mul g h s := funext fun e ↦ by
    simp only [tact]
    rw [← lmul_mul, ← rmul_mul, ← dgU_mul_dgU, ← dgU_mul_dgU]
    simp only [mul_assoc]
  prod_act g s := by
    simp only [tupleProduct, tact]
    have h : ∀ e, blockProj e (dgU (lmul g e) * s e * dgU (rmul g e)) =
        dgU (lmul g e) * blockProj e (s e) * dgU (rmul g e) := fun e ↦
      blockProj_sandwich e (s e) (fun _ ht ↦ lmul_of_not ht) (fun _ ht ↦ rmul_of_not ht)
    simp only [h]
    exact prod_sandwich g _ fun e ↦ supported_blockProj e (s e)

/-! ### One-sided rigidity -/

/-- Right rigidity: right multiplication of a block of the family by an invertible diagonal
matrix that is trivial off the block of `e` stays in the family only for the identity. -/
def RightRigid {X : Type*} (A : Edge N → X → Matrix (Tri N) (Tri N) K) : Prop :=
  ∀ (e : Edge N) (u v : X) (d : Tri N → Kˣ), (∀ t, ¬ Contains e t → d t = 1) →
    A e v = A e u * dgU d → ∀ t, d t = 1

/-- Left rigidity, the mirror condition. -/
def LeftRigid {X : Type*} (A : Edge N → X → Matrix (Tri N) (Tri N) K) : Prop :=
  ∀ (e : Edge N) (u v : X) (d : Tri N → Kˣ), (∀ t, ¬ Contains e t → d t = 1) →
    A e v = dgU d * A e u → ∀ t, d t = 1

/-- The lexicographic rank of an edge. -/
def key (e : Edge N) : ℕ := e.lo * (N + 1) + e.hi

theorem key_lt {e f : Edge N} (h : LexLt f e) : key f < key e := by
  unfold key
  have hf := f.hi_le
  have he := e.hi_le
  rcases h with h | ⟨h₁, h₂⟩
  · have := Nat.mul_le_mul_right (N + 1) (show f.lo + 1 ≤ e.lo from h)
    rw [Nat.succ_mul] at this
    omega
  · rw [h₁]
    omega

theorem key_lt_bound (e : Edge N) : key e < (N + 1) * (N + 1) := by
  unfold key
  have hl := e.lo_lt_hi
  have he := e.hi_le
  have := Nat.mul_le_mul_right (N + 1) (show e.lo + 1 ≤ N + 1 by omega)
  rw [Nat.succ_mul] at this
  omega

variable {X : Type*} {A : Edge N → X → Matrix (Tri N) (Tri N) K}

/-- **Right rigidity kills the torus**, for every `N`: peeling in lexicographic edge order. -/
theorem eq_one_of_rightRigid (hR : RightRigid A) {x y : State N X} {g : TGauge N K}
    (hg : blockLabels A y = tact g (blockLabels A x)) : g = 1 := by
  have P : ∀ n, ∀ e : Edge N, key e = n → ∀ t : Tri N,
      (e = t.ab → (g t).1 = 1) ∧ (e = t.ac → (g t).2 = 1) := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro e hn
      have hl : lmul g e = 1 := by
        funext t
        simp only [lmul, Pi.one_apply]
        split_ifs with h1 h2
        · rw [(ih _ (hn ▸ key_lt (h1 ▸ t.lexLt_ab_ac)) t.ab rfl t).1 rfl, inv_one]
        · rw [(ih _ (hn ▸ key_lt (h2 ▸ t.lexLt_ac_bc)) t.ac rfl t).2 rfl, inv_one]
        · rfl
      have he := congrFun hg e
      simp only [blockLabels, tact, hl, dgU_one, one_mul] at he
      have hr := hR e (x e) (y e) (rmul g e) (fun t ht ↦ rmul_of_not ht) he
      intro t
      refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
      · have := hr t
        simpa [rmul, h] using this
      · have := hr t
        simpa [rmul, h, t.ab_ne_ac.symm] using this
  funext t
  exact Prod.ext ((P _ t.ab rfl t).1 rfl) ((P _ t.ac rfl t).2 rfl)

/-- **Left rigidity kills the torus**, for every `N`: peeling in reverse lexicographic order. -/
theorem eq_one_of_leftRigid (hL : LeftRigid A) {x y : State N X} {g : TGauge N K}
    (hg : blockLabels A y = tact g (blockLabels A x)) : g = 1 := by
  have Q : ∀ n, ∀ e : Edge N, (N + 1) * (N + 1) - key e = n → ∀ t : Tri N,
      (e = t.ac → (g t).1 = 1) ∧ (e = t.bc → (g t).2 = 1) := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro e hn
      have hb := key_lt_bound e
      have hr : rmul g e = 1 := by
        funext t
        simp only [rmul, Pi.one_apply]
        split_ifs with h1 h2
        · have hk := key_lt (h1 ▸ t.lexLt_ab_ac)
          have hb' := key_lt_bound t.ac
          exact (ih _ (by omega) t.ac rfl t).1 rfl
        · have hk := key_lt (h2 ▸ t.lexLt_ac_bc)
          have hb' := key_lt_bound t.bc
          exact (ih _ (by omega) t.bc rfl t).2 rfl
        · rfl
      have he := congrFun hg e
      simp only [blockLabels, tact, hr, dgU_one, mul_one] at he
      have hl := hL e (x e) (y e) (lmul g e) (fun t ht ↦ lmul_of_not ht) he
      intro t
      refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
      · have := hl t
        simpa [lmul, h] using this
      · have := hl t
        simpa [lmul, h, t.ac_ne_bc.symm] using this
  funext t
  exact Prod.ext ((Q _ t.ac rfl t).1 rfl) ((Q _ t.bc rfl t).2 rfl)

theorem gaugeRigid_of_rightRigid (hR : RightRigid A) : GaugeRigid (torusAction N K) A :=
  fun _ _ _ hg ↦ eq_one_of_rightRigid hR hg

theorem gaugeRigid_of_leftRigid (hL : LeftRigid A) : GaugeRigid (torusAction N K) A :=
  fun _ _ _ hg ↦ eq_one_of_leftRigid hL hg

/-- The torus acts freely on tuples of invertible matrices. -/
theorem freeAt_of_isUnit {s : Edge N → Matrix (Tri N) (Tri N) K} (hs : ∀ e, IsUnit (s e)) :
    FreeAt (torusAction N K) s := by
  intro g hg
  have hR : RightRigid (fun e (_ : Unit) ↦ s e) := by
    intro e _ _ d _ h t
    have h1 : dgU d = 1 := by
      have := congrArg (fun m ↦ (hs e).unit⁻¹.val * m) h
      simp only [← mul_assoc, IsUnit.val_inv_mul, one_mul] at this
      exact this.symm
    have := congrFun (congrFun h1 t) t
    simpa [dgU] using this
  exact eq_one_of_rightRigid (x := fun _ ↦ ()) (y := fun _ ↦ ()) hR hg.symm

/-! ### The rigidity criterion for every `N` -/

variable {R : (Fin N → X) → Fin N → X}

/-- **Right-rigidity criterion, every `N`.** For a family of matrices on the triangle coordinates
with the local iff, if the global gauge lemma for the torus holds on a region `Ω` containing the
block labels of every left endpoint (with `Good` containing those of every right endpoint), then a
right-rigid family is an N-simplex map. -/
theorem isNSimplexMap_of_rightRigid {Ω Good : (Edge N → Matrix (Tri N) (Tri N) K) → Prop}
    (hGL : GaugeLemmaOn (torusAction N K) Ω Good) (h : LocalIff (factorOf blockProj A) R)
    (hΩ : ∀ x, Ω (blockLabels A (leftPath R x))) (hgood : ∀ x, Good (blockLabels A (rightPath R x)))
    (hR : RightRigid A) : IsNSimplexMap R :=
  isNSimplexMap_of_gaugeRigid (torusAction N K) hGL (disjointCommute_blockProj A) h hΩ hgood
    (gaugeRigid_of_rightRigid hR)

/-- **Left-rigidity criterion, every `N`.** -/
theorem isNSimplexMap_of_leftRigid {Ω Good : (Edge N → Matrix (Tri N) (Tri N) K) → Prop}
    (hGL : GaugeLemmaOn (torusAction N K) Ω Good) (h : LocalIff (factorOf blockProj A) R)
    (hΩ : ∀ x, Ω (blockLabels A (leftPath R x))) (hgood : ∀ x, Good (blockLabels A (rightPath R x)))
    (hL : LeftRigid A) : IsNSimplexMap R :=
  isNSimplexMap_of_gaugeRigid (torusAction N K) hGL (disjointCommute_blockProj A) h hΩ hgood
    (gaugeRigid_of_leftRigid hL)

/-- The gauge criterion for the torus, every `N`: with the local iff, the global gauge lemma on
the endpoints, and invertible endpoint blocks, `R` is an N-simplex map iff every torus element
relating endpoint labels is trivial. -/
theorem isNSimplexMap_iff_torus_trivial {Ω Good : (Edge N → Matrix (Tri N) (Tri N) K) → Prop}
    (hGL : GaugeLemmaOn (torusAction N K) Ω Good) (h : LocalIff (factorOf blockProj A) R)
    (hΩ : ∀ x, Ω (blockLabels A (leftPath R x))) (hgood : ∀ x, Good (blockLabels A (rightPath R x)))
    (hunit : ∀ e a, IsUnit (A e a)) :
    IsNSimplexMap R ↔ ∀ x (g : TGauge N K),
      blockLabels A (rightPath R x) = tact g (blockLabels A (leftPath R x)) → g = 1 :=
  isNSimplexMap_iff_gauge_trivial (torusAction N K) hGL (disjointCommute_blockProj A) h hΩ hgood
    fun _ ↦ freeAt_of_isUnit fun _ ↦ hunit _ _

end IntegrableSystems.Simplex.GaugeClass3.NGauge
