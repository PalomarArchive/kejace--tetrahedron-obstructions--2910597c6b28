module

public import Mathlib.Algebra.BigOperators.Group.List.Basic
public import Mathlib.Data.Fin.SuccPred
public import Mathlib.Data.List.OfFn
public import Mathlib.Data.Set.Function
public import Mathlib.Order.Fin.Basic

/-!
# The functional N-simplex equation

The coordinates are the `N(N+1)/2` edges `{a, c}` (`a < c`) of the complete graph on the
vertices `0, …, N`, listed in lexicographic order by `allEdges`. A local map
`R : (Fin N → X) → (Fin N → X)` acts at a vertex `v` on the `N` edges incident to `v`, ordered by
their other endpoint (`starEdge v k` joins `v` and `v.succAbove k`). The left path applies the
vertex maps in the order `0, 1, …, N`, the right path in the order `N, …, 1, 0`; the functional
N-simplex equation says that both paths agree.

This is the convention of Dimakis–Müller-Hoissen (arXiv:1409.7855), with each `(N-1)`-subset of
`{0, …, N}` replaced by its complementary edge and each `N`-subset by its complementary vertex.
For `N = 2, 3, 4` it is literally the Yang–Baxter equation `R₁₂ R₁₃ R₂₃ = R₂₃ R₁₃ R₁₂`, the
tetrahedron equation of `RefactorizationPrinciple.lean`, and the 4-simplex equation of
`FourSimplex.lean`, up to the lexicographic relabelling of edges by `Fin (N(N+1)/2)`; see
`YangBaxter.lean`, `Tetrahedron.lean` and `FourSimplex.lean` in this directory.

Product data: a factor `L e : X → M` for each edge, in a monoid `M`. The local relation at `v`
reverses the `N` star factors: the product of the inputs in decreasing order equals the product of
the outputs in increasing order.
-/

@[expose] public section

namespace IntegrableSystems.Simplex.NSimplex

/-- An edge `{a, c}` of the complete graph on the vertices `0, …, N`, stored with `a < c`. -/
abbrev Edge (N : ℕ) := {p : Fin (N + 1) × Fin (N + 1) // p.1 < p.2}

variable {N : ℕ}

namespace Edge

/-- The smaller endpoint, as a natural number. -/
def lo (e : Edge N) : ℕ := e.1.1.val

/-- The larger endpoint, as a natural number. -/
def hi (e : Edge N) : ℕ := e.1.2.val

theorem lo_lt_hi (e : Edge N) : e.lo < e.hi := e.2

theorem hi_le (e : Edge N) : e.hi ≤ N := Nat.lt_succ_iff.mp e.1.2.isLt

theorem ext_iff' {e f : Edge N} : e = f ↔ e.lo = f.lo ∧ e.hi = f.hi := by
  constructor
  · rintro rfl
    exact ⟨rfl, rfl⟩
  · rintro ⟨h₁, h₂⟩
    exact Subtype.ext (Prod.ext (Fin.ext h₁) (Fin.ext h₂))

end Edge

/-- The vertex `v` is an endpoint of `e`. -/
def Incident (v : Fin (N + 1)) (e : Edge N) : Prop := v.val = e.lo ∨ v.val = e.hi

instance (v : Fin (N + 1)) (e : Edge N) : Decidable (Incident v e) :=
  inferInstanceAs (Decidable (_ ∨ _))

/-- Two edges without a common endpoint. -/
def EdgeDisjoint (e f : Edge N) : Prop :=
  e.lo ≠ f.lo ∧ e.lo ≠ f.hi ∧ e.hi ≠ f.lo ∧ e.hi ≠ f.hi

instance (e f : Edge N) : Decidable (EdgeDisjoint e f) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _ ∧ _))

/-- Lexicographic order of edges. -/
def LexLt (e f : Edge N) : Prop := e.lo < f.lo ∨ (e.lo = f.lo ∧ e.hi < f.hi)

/-- Edges that are not disjoint have a common endpoint. -/
theorem exists_incident_of_not_disjoint {e f : Edge N} (h : ¬ EdgeDisjoint e f) :
    ∃ v : Fin (N + 1), Incident v e ∧ Incident v f := by
  by_cases h₁ : e.lo = f.lo
  · exact ⟨e.1.1, Or.inl rfl, Or.inl h₁⟩
  by_cases h₂ : e.lo = f.hi
  · exact ⟨e.1.1, Or.inl rfl, Or.inr h₂⟩
  by_cases h₃ : e.hi = f.lo
  · exact ⟨e.1.2, Or.inr rfl, Or.inl h₃⟩
  by_cases h₄ : e.hi = f.hi
  · exact ⟨e.1.2, Or.inr rfl, Or.inr h₄⟩
  exact absurd ⟨h₁, h₂, h₃, h₄⟩ h

/-- Two edges with two distinct common endpoints are equal. -/
theorem eq_of_incident_two {u v : Fin (N + 1)} {e f : Edge N} (huv : u ≠ v)
    (hue : Incident u e) (hve : Incident v e) (huf : Incident u f) (hvf : Incident v f) :
    e = f := by
  have huv' : u.val ≠ v.val := fun h ↦ huv (Fin.ext h)
  have := e.lo_lt_hi
  have := f.lo_lt_hi
  unfold Incident at *
  exact Edge.ext_iff'.2 ⟨by omega, by omega⟩

/-! ### The lexicographic list of all edges -/

/-- The edge `{a, c}` when `a < c`. -/
def edgeOf (a c : Fin (N + 1)) : Option (Edge N) := if h : a < c then some ⟨(a, c), h⟩ else none

theorem edgeOf_eq_some {a c : Fin (N + 1)} {e : Edge N} (h : edgeOf a c = some e) :
    e.lo = a.val ∧ e.hi = c.val := by
  unfold edgeOf at h
  split_ifs at h with hac
  cases h
  exact ⟨rfl, rfl⟩

/-- All edges in lexicographic order. -/
def allEdges (N : ℕ) : List (Edge N) :=
  (List.finRange (N + 1)).flatMap fun a ↦ (List.finRange (N + 1)).filterMap (edgeOf a)

theorem mem_allEdges (e : Edge N) : e ∈ allEdges N := by
  unfold allEdges
  refine List.mem_flatMap.2 ⟨e.1.1, List.mem_finRange _, List.mem_filterMap.2
    ⟨e.1.2, List.mem_finRange _, ?_⟩⟩
  simp [edgeOf, e.2]

theorem allEdges_pairwise : (allEdges N).Pairwise LexLt := by
  unfold allEdges
  rw [List.pairwise_flatMap]
  refine ⟨fun a _ ↦ ?_, ?_⟩
  · rw [List.pairwise_filterMap]
    refine (List.pairwise_lt_finRange _).imp fun {c c'} hcc' e he e' he' ↦ ?_
    obtain ⟨h₁, h₂⟩ := edgeOf_eq_some he
    obtain ⟨h₁', h₂'⟩ := edgeOf_eq_some he'
    have : c.val < c'.val := hcc'
    exact Or.inr ⟨by omega, by omega⟩
  · refine (List.pairwise_lt_finRange _).imp fun {a a'} haa' e he e' he' ↦ ?_
    obtain ⟨c, -, hc⟩ := List.mem_filterMap.1 he
    obtain ⟨c', -, hc'⟩ := List.mem_filterMap.1 he'
    have h₁ := (edgeOf_eq_some hc).1
    have h₁' := (edgeOf_eq_some hc').1
    have : a.val < a'.val := haa'
    exact Or.inl (by omega)

theorem allEdges_nodup : (allEdges N).Nodup :=
  allEdges_pairwise.imp fun {e f} h hef ↦ by
    subst hef
    unfold LexLt at h
    omega

/-! ### Vertex stars -/

theorem succAbove_val (v : Fin (N + 1)) (k : Fin N) :
    (v.succAbove k).val = if k.val < v.val then k.val else k.val + 1 := by
  unfold Fin.succAbove
  by_cases h : k.val < v.val <;> simp [Fin.lt_def, h]

/-- The `k`-th edge at `v`: it joins `v` to `v.succAbove k`. -/
def starEdge (v : Fin (N + 1)) (k : Fin N) : Edge N :=
  if h : v < v.succAbove k then ⟨(v, v.succAbove k), h⟩
  else ⟨(v.succAbove k, v), lt_of_le_of_ne (not_lt.mp h) (Fin.succAbove_ne v k)⟩

theorem starEdge_spec (v : Fin (N + 1)) (k : Fin N) :
    (k.val < v.val ∧ (starEdge v k).lo = k.val ∧ (starEdge v k).hi = v.val) ∨
      (v.val ≤ k.val ∧ (starEdge v k).lo = v.val ∧ (starEdge v k).hi = k.val + 1) := by
  have hs := succAbove_val v k
  unfold starEdge
  split_ifs with h
  · rw [Fin.lt_def] at h
    simp only [Edge.lo, Edge.hi, true_and]
    split_ifs at hs with h' <;> omega
  · rw [Fin.lt_def] at h
    simp only [Edge.lo, Edge.hi, and_true]
    split_ifs at hs with h' <;> omega

theorem incident_starEdge (v : Fin (N + 1)) (k : Fin N) : Incident v (starEdge v k) := by
  unfold Incident
  rcases starEdge_spec v k with h | h <;> omega

/-- The position of an incident edge in the star of `v`. -/
def starIndex (v : Fin (N + 1)) (e : Edge N) (_h : Incident v e) : Fin N :=
  ⟨if e.lo = v.val then e.hi - 1 else e.lo, by
    have := e.lo_lt_hi
    have := e.hi_le
    have := v.isLt
    unfold Incident at _h
    split_ifs <;> omega⟩

theorem starEdge_starIndex (v : Fin (N + 1)) (e : Edge N) (h : Incident v e) :
    starEdge v (starIndex v e h) = e := by
  have hk : (starIndex v e h).val = if e.lo = v.val then e.hi - 1 else e.lo := rfl
  have hs := starEdge_spec v (starIndex v e h)
  have := e.lo_lt_hi
  unfold Incident at h
  rw [Edge.ext_iff']
  split_ifs at hk <;> omega

theorem starIndex_starEdge (v : Fin (N + 1)) (k : Fin N) (h : Incident v (starEdge v k)) :
    starIndex v (starEdge v k) h = k := by
  have hs := starEdge_spec v k
  apply Fin.ext
  simp only [starIndex]
  split_ifs <;> omega

/-- The star of `v`, ordered by the other endpoint. -/
def starList (v : Fin (N + 1)) : List (Edge N) := List.ofFn (starEdge v)

theorem mem_starList {v : Fin (N + 1)} {e : Edge N} : e ∈ starList v ↔ Incident v e := by
  unfold starList
  rw [List.mem_ofFn]
  constructor
  · rintro ⟨k, rfl⟩
    exact incident_starEdge v k
  · intro h
    exact ⟨starIndex v e h, starEdge_starIndex v e h⟩

theorem starList_pairwise (v : Fin (N + 1)) : (starList v).Pairwise LexLt := by
  unfold starList
  rw [List.pairwise_ofFn]
  intro i j hij
  have hij' : i.val < j.val := hij
  unfold LexLt
  rcases starEdge_spec v i with h | h <;> rcases starEdge_spec v j with h' | h' <;> omega

/-! ### Supported maps and the two paths -/

variable {X : Type*}

/-- A configuration: one value per edge. -/
abbrev State (N : ℕ) (X : Type*) := Edge N → X

/-- The `N` star values at `v`, ordered by the other endpoint. -/
def readStar (v : Fin (N + 1)) (x : State N X) : Fin N → X := fun k ↦ x (starEdge v k)

/-- Apply the local map on the star of `v`, leaving every other edge unchanged. -/
def step (R : (Fin N → X) → Fin N → X) (v : Fin (N + 1)) (x : State N X) : State N X :=
  fun e ↦ if h : Incident v e then R (readStar v x) (starIndex v e h) else x e

theorem step_starEdge (R : (Fin N → X) → Fin N → X) (v : Fin (N + 1)) (x : State N X)
    (k : Fin N) : step R v x (starEdge v k) = R (readStar v x) k := by
  simp only [step, dite_eq_left (incident_starEdge v k), starIndex_starEdge]

theorem step_of_not_incident (R : (Fin N → X) → Fin N → X) {v : Fin (N + 1)} (x : State N X)
    {e : Edge N} (h : ¬ Incident v e) : step R v x e = x e := by
  simp only [step, dite_eq_right h]

/-- Apply the vertex maps in the listed order (the head first). -/
def run (R : (Fin N → X) → Fin N → X) (vs : List (Fin (N + 1))) (x : State N X) : State N X :=
  vs.foldl (fun y v ↦ step R v y) x

/-- Vertex order `0, 1, …, N`. -/
def leftPath (R : (Fin N → X) → Fin N → X) (x : State N X) : State N X :=
  run R (List.finRange (N + 1)) x

/-- Vertex order `N, …, 1, 0`. -/
def rightPath (R : (Fin N → X) → Fin N → X) (x : State N X) : State N X :=
  run R (List.finRange (N + 1)).reverse x

/-- The functional N-simplex equation on every state. -/
def IsNSimplexMap (R : (Fin N → X) → Fin N → X) : Prop :=
  ∀ x : State N X, leftPath R x = rightPath R x

/-- Every local input along the listed vertex sequence lies in `domain`. -/
def RunDomain (R : (Fin N → X) → Fin N → X) (domain : (Fin N → X) → Prop) :
    List (Fin (N + 1)) → State N X → Prop
  | [], _ => True
  | v :: vs, x => domain (readStar v x) ∧ RunDomain R domain vs (step R v x)

/-- All `2(N+1)` actual local inputs on the two paths lie in `domain`. -/
def PathsDomain (R : (Fin N → X) → Fin N → X) (domain : (Fin N → X) → Prop)
    (x : State N X) : Prop :=
  RunDomain R domain (List.finRange (N + 1)) x ∧
    RunDomain R domain (List.finRange (N + 1)).reverse x

/-! ### Factor products -/

variable {M : Type*} [Monoid M]

/-- The product of the edge factors in the listed order. -/
def word (L : Edge N → X → M) (x : State N X) (w : List (Edge N)) : M :=
  (w.map fun e ↦ L e (x e)).prod

/-- The product in lexicographic edge order, whose factorization is assumed unique. -/
def canonicalProduct (L : Edge N → X → M) (x : State N X) : M := word L x (allEdges N)

/-- The product in reverse lexicographic order, the common start of both paths. -/
def reverseProduct (L : Edge N → X → M) (x : State N X) : M := word L x (allEdges N).reverse

/-- The local relation at `v`: the input star factors in decreasing order multiply to the output
star factors in increasing order. -/
def LocalRefactorization (L : Edge N → X → M) (R : (Fin N → X) → Fin N → X)
    (v : Fin (N + 1)) (q : Fin N → X) : Prop :=
  (List.ofFn fun k ↦ L (starEdge v k) (q k)).reverse.prod =
    (List.ofFn fun k ↦ L (starEdge v k) (R q k)).prod

/-- The all-input/all-output local iff: at every vertex, an output solves the local relation
exactly when it is the value of `R`. -/
def LocalIff (L : Edge N → X → M) (R : (Fin N → X) → Fin N → X) : Prop :=
  ∀ (v : Fin (N + 1)) (q q' : Fin N → X),
    (List.ofFn fun k ↦ L (starEdge v k) (q k)).reverse.prod =
        (List.ofFn fun k ↦ L (starEdge v k) (q' k)).prod ↔ q' = R q

/-- Factors on disjoint edges commute. -/
def DisjointCommute (L : Edge N → X → M) : Prop :=
  ∀ e f : Edge N, EdgeDisjoint e f → ∀ a b, Commute (L e a) (L f b)

/-- The same local map refactorizes every vertex star on its domain. -/
def Refactorizes (L : Edge N → X → M) (R : (Fin N → X) → Fin N → X)
    (domain : (Fin N → X) → Prop) : Prop :=
  ∀ (v : Fin (N + 1)) (q : Fin N → X), domain q → LocalRefactorization L R v q

theorem LocalIff.refactorizes {L : Edge N → X → M} {R : (Fin N → X) → Fin N → X}
    (h : LocalIff L R) : Refactorizes L R fun _ ↦ True :=
  fun v q _ ↦ (h v q (R q)).2 rfl

end IntegrableSystems.Simplex.NSimplex
