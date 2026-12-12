module

public import IntegrableSystems.Simplex.GaugeClass3.NGauge.Torus
public import IntegrableSystems.Simplex.GaugeClass4.NGlobal.Chain

/-!
# The chain lemma for the N-simplex product, every `N`

The canonical N-simplex product (edges of the complete graph on `0, …, N` in lexicographic order,
coordinates the triangles, the factor of `e` supported on the triangles containing `e`) is peeled
vertex by vertex (Kashaev–Korepanov–Sergeev's "merge strings and apply uniqueness repeatedly"):

* the edges with smaller endpoint `≥ m` (`edgesFrom N m`) are the star of `m` towards larger
  vertices (`starFrom N m (m + 1)`) followed by the edges with smaller endpoint `≥ m + 1`
  (`edgesFrom_split`); a triangle met by the star of `m` is met at most once by the later edges,
  namely `{m, i, j}` by its edge `ij = t.bc`;
* the star of `m` from `j` on is the edge `(m, j)` followed by the star from `j + 1`
  (`starFrom_split`); a triangle met by `(m, j)` is met at most once by the later star edges, namely
  `{m, j, k}` by `mk = t.ac`.

Both steps are instances of `chainLemma_append`, so the chain lemma holds for the whole product on
the region `OmegaN` (`chainLemma_allEdges`): every factor supported and invertible, and for every
triangle `t` the diagonal entries at `t` of the factors of `t.ac` and `t.bc` and of their inverses
are nonzero.
-/

@[expose] public section

namespace IntegrableSystems.Simplex.GaugeClass4.NGlobal

open Matrix IntegrableSystems.Simplex.NSimplex IntegrableSystems.Simplex.GaugeClass3.NGauge

variable {N : ℕ} {K : Type*} [Field K]

/-! ### Triangles and edges by vertex values -/

theorem contains_iff {e : Edge N} {t : Tri N} : Contains e t ↔
    (e.lo = t.1.1.val ∧ e.hi = t.1.2.1.val) ∨ (e.lo = t.1.1.val ∧ e.hi = t.1.2.2.val) ∨
      (e.lo = t.1.2.1.val ∧ e.hi = t.1.2.2.val) := by
  simp only [Contains, Edge.ext_iff', Tri.ab, Tri.ac, Tri.bc, Edge.lo, Edge.hi]

theorem tri_ext {t t' : Tri N} (h₁ : t.1.1.val = t'.1.1.val) (h₂ : t.1.2.1.val = t'.1.2.1.val)
    (h₃ : t.1.2.2.val = t'.1.2.2.val) : t = t' :=
  Subtype.ext (Prod.ext (Fin.ext h₁) (Prod.ext (Fin.ext h₂) (Fin.ext h₃)))

theorem supported_iff {e : Edge N} {m : Matrix (Tri N) (Tri N) K} :
    Supported e m ↔ SuppOn (Contains e) m := by
  constructor
  · intro h c hc
    exact ⟨fun j ↦ h c j fun h' ↦ hc h'.1, fun i ↦ h i c fun h' ↦ hc h'.2⟩
  · intro h i j hij
    by_cases hi : Contains e i
    · have hj : ¬ Contains e j := fun hj ↦ hij ⟨hi, hj⟩
      exact (h j hj).2 i
    · exact (h i hi).1 j

/-! ### The region -/

/-- **The region of the global gauge lemma.** Every factor is supported on its block and
invertible, and for every triangle `t` the diagonal entries at `t` of the factors on the edges
`t.ac` and `t.bc`, and of their inverses, are nonzero. -/
structure OmegaN (s : Edge N → Matrix (Tri N) (Tri N) K) : Prop where
  supported : ∀ e, Supported e (s e)
  det_ne : ∀ e, (s e).det ≠ 0
  ac_ne : ∀ t : Tri N, s t.ac t t ≠ 0
  ac_inv_ne : ∀ t : Tri N, (s t.ac)⁻¹ t t ≠ 0
  bc_ne : ∀ t : Tri N, s t.bc t t ≠ 0
  bc_inv_ne : ∀ t : Tri N, (s t.bc)⁻¹ t t ≠ 0

/-- Tuples of supported invertible factors. -/
def GoodN (s : Edge N → Matrix (Tri N) (Tri N) K) : Prop :=
  ∀ e, Supported e (s e) ∧ (s e).det ≠ 0

theorem GoodN.goodOn {s : Edge N → Matrix (Tri N) (Tri N) K} (h : GoodN s) (L : List (Edge N)) :
    GoodOn Contains L s := fun e _ ↦ ⟨supported_iff.1 (h e).1, (h e).2⟩

theorem OmegaN.goodN {s : Edge N → Matrix (Tri N) (Tri N) K} (h : OmegaN s) : GoodN s :=
  fun e ↦ ⟨h.supported e, h.det_ne e⟩

/-! ### Edge lists -/

variable (N) in
/-- The edges with smaller endpoint `≥ m`, in lexicographic order. -/
def edgesFrom (m : ℕ) : List (Edge N) := (allEdges N).filter fun e ↦ decide (m ≤ e.lo)

variable (N) in
/-- The edges `(m, k)` with `k ≥ j`, in lexicographic order. -/
def starFrom (m j : ℕ) : List (Edge N) :=
  (allEdges N).filter fun e ↦ decide (e.lo = m ∧ j ≤ e.hi)

variable (N) in
/-- The edge `(m, j)` if it exists. -/
def single (m j : ℕ) : List (Edge N) := (allEdges N).filter fun e ↦ decide (e.lo = m ∧ e.hi = j)

theorem mem_edgesFrom {m : ℕ} {e : Edge N} : e ∈ edgesFrom N m ↔ m ≤ e.lo := by
  simp [edgesFrom, mem_allEdges]

theorem mem_starFrom {m j : ℕ} {e : Edge N} : e ∈ starFrom N m j ↔ e.lo = m ∧ j ≤ e.hi := by
  simp [starFrom, mem_allEdges]

theorem mem_single {m j : ℕ} {e : Edge N} : e ∈ single N m j ↔ e.lo = m ∧ e.hi = j := by
  simp [single, mem_allEdges]

/-- Splitting a filter of a list in which the `r`-elements never precede `q`-elements. -/
theorem filter_split {α : Type*} (p q r : α → Bool) : ∀ (L : List α),
    (∀ x ∈ L, p x = (q x || r x)) → (∀ x ∈ L, ¬ (q x = true ∧ r x = true)) →
    L.Pairwise (fun x y ↦ r x = true → q y = false) →
    L.filter p = L.filter q ++ L.filter r
  | [], _, _, _ => rfl
  | x :: L, hp, hd, hpw => by
    rw [List.pairwise_cons] at hpw
    have ih := filter_split p q r L (fun y hy ↦ hp y (List.mem_cons_of_mem x hy))
      (fun y hy ↦ hd y (List.mem_cons_of_mem x hy)) hpw.2
    have hpx := hp x List.mem_cons_self
    have hdx := hd x List.mem_cons_self
    simp only [List.filter_cons]
    cases hq : q x <;> cases hr : r x
    · simp [hpx, hq, hr, ih]
    · have hnil : L.filter q = [] := List.filter_eq_nil_iff.2 fun y hy ↦ by
        simp [hpw.1 y hy hr]
      simp [hpx, hq, hr, ih, hnil]
    · simp [hpx, hq, hr, ih]
    · exact absurd ⟨hq, hr⟩ hdx

theorem edgesFrom_split (m : ℕ) :
    edgesFrom N m = starFrom N m (m + 1) ++ edgesFrom N (m + 1) := by
  refine filter_split _ _ _ _ (fun e _ ↦ ?_) (fun e _ ↦ ?_)
    (allEdges_pairwise.imp fun {x y} h ↦ ?_)
  · have := e.lo_lt_hi
    rw [Bool.eq_iff_iff]
    simp only [decide_eq_true_eq, Bool.or_eq_true]
    omega
  · have := e.lo_lt_hi
    simp only [decide_eq_true_eq]
    omega
  · unfold LexLt at h
    simp only [decide_eq_true_eq, decide_eq_false_iff_not]
    omega

theorem starFrom_split (m j : ℕ) :
    starFrom N m j = single N m j ++ starFrom N m (j + 1) := by
  refine filter_split _ _ _ _ (fun e _ ↦ ?_) (fun e _ ↦ ?_)
    (allEdges_pairwise.imp fun {x y} h ↦ ?_)
  · rw [Bool.eq_iff_iff]
    simp only [decide_eq_true_eq, Bool.or_eq_true]
    omega
  · simp only [decide_eq_true_eq]
    omega
  · unfold LexLt at h
    simp only [decide_eq_true_eq, decide_eq_false_iff_not]
    omega

theorem edgesFrom_zero : edgesFrom N 0 = allEdges N :=
  List.filter_eq_self.2 fun _ _ ↦ by simp

theorem edgesFrom_eq_nil {m : ℕ} (hm : N + 1 ≤ m) : edgesFrom N m = [] :=
  List.filter_eq_nil_iff.2 fun e _ ↦ by
    have := e.lo_lt_hi
    have := e.hi_le
    simp only [decide_eq_true_eq]
    omega

theorem starFrom_eq_nil {m j : ℕ} (hj : N + 1 ≤ j) : starFrom N m j = [] :=
  List.filter_eq_nil_iff.2 fun e _ ↦ by
    have := e.hi_le
    simp only [decide_eq_true_eq]
    omega

/-! ### Incidences -/

/-- A triangle meeting an edge `(m, ·)` and an edge with both endpoints `> m` is
`{m, f.lo, f.hi}`. -/
theorem tri_of_star {e f : Edge N} {c : Tri N} {m : ℕ} (he : Contains e c) (hem : e.lo = m)
    (hf : Contains f c) (hfm : m + 1 ≤ f.lo) :
    c.1.1.val = m ∧ c.1.2.1.val = f.lo ∧ c.1.2.2.val = f.hi := by
  rw [contains_iff] at he hf
  have := c.lt₁
  have := c.lt₂
  have := f.lo_lt_hi
  omega

/-- A triangle meeting the edges `(m, j)` and `(m, k)` with `k > j` is `{m, j, k}`. -/
theorem tri_of_single {e f : Edge N} {c : Tri N} {m j : ℕ} (he : Contains e c) (hem : e.lo = m)
    (hej : e.hi = j) (hf : Contains f c) (hfm : f.lo = m) (hfj : j + 1 ≤ f.hi) :
    c.1.1.val = m ∧ c.1.2.1.val = j ∧ c.1.2.2.val = f.hi := by
  rw [contains_iff] at he hf
  have := c.lt₁
  have := c.lt₂
  have := e.lo_lt_hi
  omega

/-! ### The two peeling steps -/

/-- The chain lemma for the star of `m` from `j` on. -/
theorem chainLemma_starFrom (m : ℕ) : ∀ d j, N + 1 ≤ j + d →
    ChainLemma Contains (starFrom N m j) (OmegaN (K := K))
  | 0, j, hj => by
    rw [starFrom_eq_nil (by omega)]
    exact chainLemma_nil _
  | d + 1, j, hj => by
    by_cases hjN : N + 1 ≤ j
    · rw [starFrom_eq_nil hjN]
      exact chainLemma_nil _
    rw [starFrom_split]
    have hsub := allEdges_pairwise (N := N)
    refine chainLemma_append ?_ (chainLemma_starFrom m d (j + 1) (by omega))
      (fun s hs ↦ hs.goodN.goodOn _) ?_ ?_ ?_ ?_
    · refine chainLemma_of_subsingleton _ ((allEdges_nodup).filter _) fun e he f hf ↦ ?_
      rw [mem_single] at he hf
      exact Edge.ext_iff'.2 ⟨by omega, by omega⟩
    · rw [← starFrom_split]
      exact allEdges_nodup.filter _
    · refine (hsub.filter _).imp_of_mem fun {f g} hf hg hfg c ⟨e, he, hec⟩ ⟨hfc, hgc⟩ ↦ ?_
      rw [mem_starFrom] at hf hg
      rw [mem_single] at he
      have h₁ := tri_of_single hec he.1 he.2 hfc hf.1 hf.2
      have h₂ := tri_of_single hec he.1 he.2 hgc hg.1 hg.2
      unfold LexLt at hfg
      omega
    · intro f hf c c' ⟨e, he, hec⟩ ⟨e', he', hec'⟩ hfc hfc'
      rw [mem_starFrom] at hf
      rw [mem_single] at he he'
      have h₁ := tri_of_single hec he.1 he.2 hfc hf.1 hf.2
      have h₂ := tri_of_single hec' he'.1 he'.2 hfc' hf.1 hf.2
      exact tri_ext (by omega) (by omega) (by omega)
    · intro s hs f hf c ⟨e, he, hec⟩ hfc
      rw [mem_starFrom] at hf
      rw [mem_single] at he
      have h₁ := tri_of_single hec he.1 he.2 hfc hf.1 hf.2
      obtain rfl : f = c.ac := Edge.ext_iff'.2 ⟨show f.lo = c.1.1.val by omega,
        show f.hi = c.1.2.2.val by omega⟩
      exact ⟨hs.ac_ne c, hs.ac_inv_ne c⟩

/-- The chain lemma for the edges with smaller endpoint `≥ m`. -/
theorem chainLemma_edgesFrom : ∀ d m, N + 1 ≤ m + d →
    ChainLemma Contains (edgesFrom N m) (OmegaN (K := K))
  | 0, m, hm => by
    rw [edgesFrom_eq_nil (by omega)]
    exact chainLemma_nil _
  | d + 1, m, hm => by
    by_cases hmN : N + 1 ≤ m
    · rw [edgesFrom_eq_nil hmN]
      exact chainLemma_nil _
    rw [edgesFrom_split]
    have hsub := allEdges_pairwise (N := N)
    refine chainLemma_append (chainLemma_starFrom m (N + 1) (m + 1) (by omega))
      (chainLemma_edgesFrom d (m + 1) (by omega)) (fun s hs ↦ hs.goodN.goodOn _) ?_ ?_ ?_ ?_
    · rw [← edgesFrom_split]
      exact allEdges_nodup.filter _
    · refine (hsub.filter _).imp_of_mem fun {f g} hf hg hfg c ⟨e, he, hec⟩ ⟨hfc, hgc⟩ ↦ ?_
      rw [mem_edgesFrom] at hf hg
      rw [mem_starFrom] at he
      have h₁ := tri_of_star hec he.1 hfc hf
      have h₂ := tri_of_star hec he.1 hgc hg
      unfold LexLt at hfg
      omega
    · intro f hf c c' ⟨e, he, hec⟩ ⟨e', he', hec'⟩ hfc hfc'
      rw [mem_edgesFrom] at hf
      rw [mem_starFrom] at he he'
      have h₁ := tri_of_star hec he.1 hfc hf
      have h₂ := tri_of_star hec' he'.1 hfc' hf
      exact tri_ext (by omega) (by omega) (by omega)
    · intro s hs f hf c ⟨e, he, hec⟩ hfc
      rw [mem_edgesFrom] at hf
      rw [mem_starFrom] at he
      have h₁ := tri_of_star hec he.1 hfc hf
      obtain rfl : f = c.bc := Edge.ext_iff'.2 ⟨show f.lo = c.1.2.1.val by omega,
        show f.hi = c.1.2.2.val by omega⟩
      exact ⟨hs.bc_ne c, hs.bc_inv_ne c⟩

/-- **The chain lemma for the N-simplex product, every `N`.** On `OmegaN`, a tuple of supported
invertible factors with the same canonical product is obtained by a chain of diagonal insertions
with trivial endpoints. -/
theorem chainLemma_allEdges : ChainLemma Contains (allEdges N) (OmegaN (K := K)) := by
  rw [← edgesFrom_zero]
  exact chainLemma_edgesFrom (N + 1) 0 (by omega)

end IntegrableSystems.Simplex.GaugeClass4.NGlobal
