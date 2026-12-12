module

public import IntegrableSystems.Simplex.NSimplex.Basic
public import IntegrableSystems.Simplex.NSimplex.Trace

/-!
# Refactorization recovery for the functional N-simplex equation

For every `N`, factors `L e : X → M` on the edges of the complete graph on `0, …, N`, commuting
on disjoint edges, and a local map `R` refactorizing every vertex star, both paths turn the
reverse lexicographic product into the canonical (lexicographic) product of their outputs
(`canonicalProduct_leftPath`, `canonicalProduct_rightPath`). Injectivity of the canonical product
on a set containing the two endpoints then gives the N-simplex equation
(`nSimplex_of_refactorization`).

The proof is the product comparison of `RefactorizationPrinciple` and
`FourSimplexRefactorization`, for all `N` at once. A word is a permutation of all edges. Two
edges sharing a vertex `v` must keep the reverse lexicographic order until `v` has been
processed and the lexicographic order afterwards (`Compatible`). Any two words with this
orientation have the same product (`word_eq_of_realizes`, from `prod_map_eq_of_perm`). Before
each step of either path there is a word with this orientation in which the star of the next
vertex is a contiguous block in decreasing order (`left_contig`, `right_contig`); the local
relation turns this block into increasing order and produces a word with the next orientation
(`Realizes.step`, `word_step`).

No uniqueness of local factorization is used, and no global factorization is assumed. All
`2(N+1)` local domain conditions refer to actual intermediate states (`PathsDomain`).
-/

@[expose] public section

namespace IntegrableSystems.Simplex.NSimplex

variable {N : ℕ} {X M : Type*} [Monoid M]

/-! ### Orientations of words -/

/-- The ordered pair `(e, f)` is oriented as required after processing the vertices in `P`:
at a common vertex in `P` the pair is lexicographically increasing, at a common vertex outside
`P` it is decreasing. -/
def Compatible (P : Fin (N + 1) → Prop) (e f : Edge N) : Prop :=
  e ≠ f → ∀ v : Fin (N + 1), Incident v e → Incident v f →
    (P v → LexLt e f) ∧ (¬ P v → LexLt f e)

/-- A permutation of all edges in which every earlier/later pair is `Compatible P`. -/
def Realizes (P : Fin (N + 1) → Prop) (w : List (Edge N)) : Prop :=
  w.Perm (allEdges N) ∧ w.Pairwise (Compatible P)

theorem realizes_congr {P Q : Fin (N + 1) → Prop} (h : ∀ u, P u ↔ Q u) {w : List (Edge N)}
    (hw : Realizes P w) : Realizes Q w := by
  have : P = Q := funext fun u ↦ propext (h u)
  exact this ▸ hw

theorem Realizes.nodup {P : Fin (N + 1) → Prop} {w : List (Edge N)} (hw : Realizes P w) :
    w.Nodup :=
  hw.1.nodup_iff.2 allEdges_nodup

/-- Two words with the same orientation have the same product. -/
theorem word_eq_of_realizes {L : Edge N → X → M} (hc : DisjointCommute L) (x : State N X)
    {P : Fin (N + 1) → Prop} {w₁ w₂ : List (Edge N)} (h₁ : Realizes P w₁) (h₂ : Realizes P w₂) :
    word L x w₁ = word L x w₂ := by
  refine prod_map_eq_of_perm (fun e ↦ L e (x e)) EdgeDisjoint (Compatible P)
    (fun a b hab ↦ hc a b hab (x a) (x b)) (fun a b hab hnd hC hC' ↦ ?_)
    (h₁.1.trans h₂.1.symm) h₁.nodup h₁.2 h₂.2
  obtain ⟨v, hva, hvb⟩ := exists_incident_of_not_disjoint hnd
  have h₁ := hC hab v hva hvb
  have h₂ := hC' (Ne.symm hab) v hvb hva
  unfold LexLt at h₁ h₂
  by_cases hp : P v
  · have := h₁.1 hp
    have := h₂.1 hp
    omega
  · have := h₁.2 hp
    have := h₂.2 hp
    omega

/-! ### One local step -/

theorem not_incident_of_realizes {P : Fin (N + 1) → Prop} {v : Fin (N + 1)}
    {p s : List (Edge N)} (h : Realizes P (p ++ (starList v).reverse ++ s)) :
    (∀ e ∈ p, ¬ Incident v e) ∧ (∀ e ∈ s, ¬ Incident v e) := by
  have hnd := h.nodup
  rw [List.nodup_append, List.nodup_append] at hnd
  constructor
  · intro e he hi
    exact hnd.1.2.2 e he e (List.mem_reverse.2 (mem_starList.2 hi)) rfl
  · intro e he hi
    exact hnd.2.2 e (List.mem_append_right p (List.mem_reverse.2 (mem_starList.2 hi))) e he rfl

/-- The local relation at `v` turns the decreasing star block into the increasing one. -/
theorem word_step {L : Edge N → X → M} {R : (Fin N → X) → Fin N → X} {v : Fin (N + 1)}
    {x : State N X} (hloc : LocalRefactorization L R v (readStar v x)) {p s : List (Edge N)}
    (hp : ∀ e ∈ p, ¬ Incident v e) (hs : ∀ e ∈ s, ¬ Incident v e) :
    word L x (p ++ (starList v).reverse ++ s) = word L (step R v x) (p ++ starList v ++ s) := by
  have hp' : (p.map fun e ↦ L e (x e)) = p.map fun e ↦ L e (step R v x e) :=
    List.map_congr_left fun e he ↦ by rw [step_of_not_incident R x (hp e he)]
  have hs' : (s.map fun e ↦ L e (x e)) = s.map fun e ↦ L e (step R v x e) :=
    List.map_congr_left fun e he ↦ by rw [step_of_not_incident R x (hs e he)]
  have hm : ((starList v).reverse.map fun e ↦ L e (x e)).prod =
      ((starList v).map fun e ↦ L e (step R v x e)).prod := by
    simp only [List.map_reverse, starList, List.map_ofFn, Function.comp_def, step_starEdge]
    exact hloc
  simp only [word, List.map_append, List.prod_append]
  rw [hp', hs', hm]

theorem compatible_insert {P : Fin (N + 1) → Prop} {v : Fin (N + 1)} {e f : Edge N}
    (h : ¬ Incident v e ∨ ¬ Incident v f) (hc : Compatible P e f) :
    Compatible (fun u ↦ P u ∨ u = v) e f := by
  intro hne u hue huf
  have huv : u ≠ v := by
    rintro rfl
    rcases h with h | h <;> contradiction
  simpa only [huv, or_false] using hc hne u hue huf

theorem compatible_star {P : Fin (N + 1) → Prop} {v : Fin (N + 1)} {e f : Edge N}
    (he : Incident v e) (hf : Incident v f) (hlt : LexLt e f) :
    Compatible (fun u ↦ P u ∨ u = v) e f := by
  intro hne u hue huf
  refine ⟨fun _ ↦ hlt, fun hu ↦ ?_⟩
  have huv : u ≠ v := fun h ↦ hu (Or.inr h)
  exact (hne (eq_of_incident_two huv hue he huf hf)).elim

/-- Reversing the contiguous star block of `v` adds `v` to the processed vertices. -/
theorem Realizes.step {P : Fin (N + 1) → Prop} {v : Fin (N + 1)} {p s : List (Edge N)}
    (h : Realizes P (p ++ (starList v).reverse ++ s)) :
    Realizes (fun u ↦ P u ∨ u = v) (p ++ starList v ++ s) := by
  obtain ⟨hp, hs⟩ := not_incident_of_realizes h
  refine ⟨(((List.reverse_perm _).symm.append_left p).append_right s).trans h.1, ?_⟩
  have h₂ := h.2
  rw [List.pairwise_append, List.pairwise_append] at h₂
  obtain ⟨⟨hpp, -, hpS⟩, hss, hcross⟩ := h₂
  refine List.pairwise_append.2 ⟨List.pairwise_append.2 ⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · exact hpp.imp_of_mem fun ha _ hab ↦ compatible_insert (Or.inl (hp _ ha)) hab
  · exact (starList_pairwise v).imp_of_mem fun ha hb hab ↦
      compatible_star (mem_starList.1 ha) (mem_starList.1 hb) hab
  · exact fun a ha b hb ↦ compatible_insert (Or.inl (hp a ha)) (hpS a ha b (List.mem_reverse.2 hb))
  · exact hss.imp_of_mem fun ha _ hab ↦ compatible_insert (Or.inl (hs _ ha)) hab
  · intro a ha b hb
    refine compatible_insert (Or.inr (hs b hb)) (hcross a ?_ b hb)
    rcases List.mem_append.1 ha with ha | ha
    · exact List.mem_append_left _ ha
    · exact List.mem_append_right _ (List.mem_reverse.2 ha)

/-! ### Chains of steps -/

/-- Along the vertex list, each next star can be made contiguous in decreasing order. -/
def Contig : (Fin (N + 1) → Prop) → List (Fin (N + 1)) → Prop
  | _, [] => True
  | P, v :: vs => (∃ p s : List (Edge N), Realizes P (p ++ (starList v).reverse ++ s)) ∧
      Contig (fun u ↦ P u ∨ u = v) vs

theorem contig_congr {P Q : Fin (N + 1) → Prop} (h : ∀ u, P u ↔ Q u) {vs : List (Fin (N + 1))}
    (hv : Contig P vs) : Contig Q vs := by
  have : P = Q := funext fun u ↦ propext (h u)
  exact this ▸ hv

/-- Running the vertex maps along `vs` carries a word with orientation `P` to a word with the
orientation after processing `vs`, with the same product. -/
theorem word_run {L : Edge N → X → M} {R : (Fin N → X) → Fin N → X}
    {domain : (Fin N → X) → Prop} (hc : DisjointCommute L) (hf : Refactorizes L R domain) :
    ∀ (vs : List (Fin (N + 1))) (P : Fin (N + 1) → Prop) (w : List (Edge N)) (x : State N X),
      Realizes P w → Contig P vs → RunDomain R domain vs x →
      ∀ w' : List (Edge N), Realizes (fun u ↦ P u ∨ u ∈ vs) w' →
        word L x w = word L (run R vs x) w'
  | [], P, w, x, hw, _, _, w', hw' =>
    word_eq_of_realizes hc x hw (realizes_congr (fun u ↦ by simp) hw')
  | v :: vs, P, w, x, hw, ⟨⟨p, s, hV⟩, hrest⟩, ⟨hd, hrd⟩, w', hw' => by
    obtain ⟨hp, hs⟩ := not_incident_of_realizes hV
    calc word L x w = word L x (p ++ (starList v).reverse ++ s) := word_eq_of_realizes hc x hw hV
      _ = word L (step R v x) (p ++ starList v ++ s) := word_step (hf v _ hd) hp hs
      _ = word L (run R vs (step R v x)) w' :=
        word_run hc hf vs _ _ _ hV.step hrest hrd w'
          (realizes_congr (fun u ↦ by simp [or_assoc]) hw')

theorem realizes_allEdges : Realizes (fun _ ↦ True) (allEdges N) :=
  ⟨List.Perm.refl _, allEdges_pairwise.imp fun h _ _ _ _ ↦ ⟨fun _ ↦ h, fun h' ↦ (h' trivial).elim⟩⟩

theorem realizes_reverse : Realizes (fun _ ↦ False) (allEdges N).reverse :=
  ⟨List.reverse_perm _, List.pairwise_reverse.2
    (allEdges_pairwise.imp fun h _ _ _ _ ↦ ⟨fun h' ↦ h'.elim, fun _ ↦ h⟩)⟩

/-! ### Contiguous representatives -/

/-- A block of edges, sorted by a lexicographic pair of natural-number keys. -/
theorem exists_block (pred : Edge N → Prop) [DecidablePred pred] (f g : Edge N → ℕ)
    (hinj : ∀ a b, f a = f b → g a = g b → a = b) :
    ∃ l : List (Edge N), (∀ e, e ∈ l ↔ pred e) ∧
      l.Pairwise (fun a b ↦ f a < f b ∨ (f a = f b ∧ g a < g b)) := by
  let s := (allEdges N).filter fun e ↦ decide (pred e)
  let le : Edge N → Edge N → Bool := fun a b ↦ decide (f a < f b ∨ (f a = f b ∧ g a ≤ g b))
  refine ⟨s.mergeSort le, fun e ↦ ?_, ?_⟩
  · rw [(List.mergeSort_perm s le).mem_iff]
    simp [s, mem_allEdges]
  · have hs : (s.mergeSort le).Pairwise fun a b ↦ le a b :=
      List.pairwise_mergeSort
        (fun a b c hab hbc ↦ by simp only [le, decide_eq_true_eq] at *; omega)
        (fun a b ↦ by simp only [le, Bool.or_eq_true, decide_eq_true_eq]; omega) s
    have hnd : (s.mergeSort le).Nodup :=
      (List.mergeSort_perm s le).nodup_iff.2 (allEdges_nodup.filter _)
    refine (hs.and hnd).imp fun {a b} h ↦ ?_
    obtain ⟨h₁, h₂⟩ := h
    simp only [le, decide_eq_true_eq] at h₁
    rcases h₁ with h | ⟨h, h'⟩
    · exact Or.inl h
    · exact Or.inr ⟨h, lt_of_le_of_ne h' fun h'' ↦ h₂ (hinj a b h h'')⟩

theorem realizes_of_good {P : Fin (N + 1) → Prop} {w : List (Edge N)} (hall : ∀ e, e ∈ w)
    (hg : w.Pairwise fun a b ↦ a ≠ b ∧ Compatible P a b) : Realizes P w := by
  have hnd : w.Nodup := hg.imp (·.1)
  exact ⟨(List.perm_ext_iff_of_nodup hnd allEdges_nodup).2
    fun e ↦ ⟨fun _ ↦ mem_allEdges e, fun _ ↦ hall e⟩, hg.imp (·.2)⟩

theorem pairwise_four {α : Type*} {R : α → α → Prop} {l₁ l₂ l₃ l₄ : List α}
    (h₁ : l₁.Pairwise R) (h₂ : l₂.Pairwise R) (h₃ : l₃.Pairwise R) (h₄ : l₄.Pairwise R)
    (h₁₂ : ∀ a ∈ l₁, ∀ b ∈ l₂, R a b) (h₁₃ : ∀ a ∈ l₁, ∀ b ∈ l₃, R a b)
    (h₁₄ : ∀ a ∈ l₁, ∀ b ∈ l₄, R a b) (h₂₃ : ∀ a ∈ l₂, ∀ b ∈ l₃, R a b)
    (h₂₄ : ∀ a ∈ l₂, ∀ b ∈ l₄, R a b) (h₃₄ : ∀ a ∈ l₃, ∀ b ∈ l₄, R a b) :
    (l₁ ++ l₂ ++ l₃ ++ l₄).Pairwise R := by
  refine List.pairwise_append.2 ⟨List.pairwise_append.2
    ⟨List.pairwise_append.2 ⟨h₁, h₂, h₁₂⟩, h₃, ?_⟩, h₄, ?_⟩
  · intro a ha b hb
    rcases List.mem_append.1 ha with ha | ha
    exacts [h₁₃ a ha b hb, h₂₃ a ha b hb]
  · intro a ha b hb
    rcases List.mem_append.1 ha with ha | ha
    · rcases List.mem_append.1 ha with ha | ha
      exacts [h₁₄ a ha b hb, h₂₄ a ha b hb]
    · exact h₃₄ a ha b hb

/-- Reduce one pair obligation to linear arithmetic on the endpoints. -/
theorem good_of {Q : ℕ → Prop} {e f : Edge N}
    (h : e.lo < e.hi → e.hi ≤ N → f.lo < f.hi → f.hi ≤ N →
      (e.lo ≠ f.lo ∨ e.hi ≠ f.hi) ∧ ∀ u : ℕ, (u = e.lo ∨ u = e.hi) → (u = f.lo ∨ u = f.hi) →
        (Q u → e.lo < f.lo ∨ (e.lo = f.lo ∧ e.hi < f.hi)) ∧
        (¬ Q u → f.lo < e.lo ∨ (f.lo = e.lo ∧ f.hi < e.hi))) :
    e ≠ f ∧ Compatible (fun v ↦ Q v.val) e f := by
  obtain ⟨hne, hu⟩ := h e.lo_lt_hi e.hi_le f.lo_lt_hi f.hi_le
  refine ⟨fun hef ↦ ?_, fun _ v hve hvf ↦ hu v.val hve hvf⟩
  subst hef
  omega

/-- Discharge a pair obligation by `omega`, for the processed-vertex predicate `q`. -/
local macro "edge_good " q:term : tactic => `(tactic| (
  apply good_of (Q := $q)
  intro _ _ _ _
  try dsimp only [LexLt] at *
  refine ⟨by omega, fun u hu₁ hu₂ ↦ ⟨fun hq ↦ ?_, fun hq ↦ ?_⟩⟩ <;>
    (try dsimp only at hq) <;> omega))

theorem block_inj_aux {a b : Edge N} (h₁ : a.lo = b.lo) (h₂ : a.hi = b.hi) : a = b :=
  Edge.ext_iff'.2 ⟨h₁, h₂⟩

/-- Before the left-path step at vertex `k` (vertices `< k` processed): the word
`U ++ D ++ (star k reversed) ++ M`, with `U` the edges above `k` in reverse lexicographic order,
`D` the edges below `k` in lexicographic order, and `M` the edges straddling `k` ordered by
decreasing lower and increasing upper endpoint. -/
theorem left_contig (k : ℕ) (hk : k < N + 1) :
    ∃ p s : List (Edge N), Realizes (fun u : Fin (N + 1) ↦ u.val < k)
      (p ++ (starList (⟨k, hk⟩ : Fin (N + 1))).reverse ++ s) := by
  obtain ⟨U, hUm, hUs⟩ := exists_block (fun e : Edge N ↦ k < e.lo) (fun e ↦ N - e.lo)
    (fun e ↦ N - e.hi) fun a b h₁ h₂ ↦ by
      have := a.lo_lt_hi; have := a.hi_le; have := b.lo_lt_hi; have := b.hi_le
      exact block_inj_aux (by omega) (by omega)
  obtain ⟨D, hDm, hDs⟩ := exists_block (fun e : Edge N ↦ e.hi < k) (fun e ↦ e.lo)
    (fun e ↦ e.hi) fun a b h₁ h₂ ↦ block_inj_aux h₁ h₂
  obtain ⟨B, hBm, hBs⟩ := exists_block (fun e : Edge N ↦ e.lo < k ∧ k < e.hi)
    (fun e ↦ N - e.lo) (fun e ↦ e.hi) fun a b h₁ h₂ ↦ by
      have := a.lo_lt_hi; have := a.hi_le; have := b.lo_lt_hi; have := b.hi_le
      exact block_inj_aux (by omega) h₂
  have hSm : ∀ e, e ∈ (starList (⟨k, hk⟩ : Fin (N + 1))).reverse ↔ (k = e.lo ∨ k = e.hi) :=
    fun e ↦ List.mem_reverse.trans mem_starList
  have hSs : (starList (⟨k, hk⟩ : Fin (N + 1))).reverse.Pairwise fun a b ↦ LexLt b a :=
    List.pairwise_reverse.2 (starList_pairwise _)
  refine ⟨U ++ D, B, realizes_of_good (fun e ↦ ?_) ?_⟩
  · have := e.lo_lt_hi
    simp only [List.mem_append, hUm, hDm, hSm, hBm]
    omega
  refine pairwise_four ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · exact hUs.imp_of_mem fun ha hb hr ↦ by
      have := (hUm _).1 ha; have := (hUm _).1 hb; edge_good (fun u ↦ u < k)
  · exact hDs.imp_of_mem fun ha hb hr ↦ by
      have := (hDm _).1 ha; have := (hDm _).1 hb; edge_good (fun u ↦ u < k)
  · exact hSs.imp_of_mem fun ha hb hr ↦ by
      have := (hSm _).1 ha; have := (hSm _).1 hb; edge_good (fun u ↦ u < k)
  · exact hBs.imp_of_mem fun ha hb hr ↦ by
      have := (hBm _).1 ha; have := (hBm _).1 hb; edge_good (fun u ↦ u < k)
  · intro a ha b hb
    have := (hUm _).1 ha; have := (hDm _).1 hb; edge_good (fun u ↦ u < k)
  · intro a ha b hb
    have := (hUm _).1 ha; have := (hSm _).1 hb; edge_good (fun u ↦ u < k)
  · intro a ha b hb
    have := (hUm _).1 ha; have := (hBm _).1 hb; edge_good (fun u ↦ u < k)
  · intro a ha b hb
    have := (hDm _).1 ha; have := (hSm _).1 hb; edge_good (fun u ↦ u < k)
  · intro a ha b hb
    have := (hDm _).1 ha; have := (hBm _).1 hb; edge_good (fun u ↦ u < k)
  · intro a ha b hb
    have := (hSm _).1 ha; have := (hBm _).1 hb; edge_good (fun u ↦ u < k)

/-- Before the right-path step at vertex `j` (vertices `> j` processed): the word
`M ++ (star j reversed) ++ L ++ H`, with `M` the edges straddling `j` ordered by increasing lower
and decreasing upper endpoint, `L` the edges below `j` in reverse lexicographic order, and `H`
the edges above `j` in lexicographic order. -/
theorem right_contig (j : ℕ) (hj : j < N + 1) :
    ∃ p s : List (Edge N), Realizes (fun u : Fin (N + 1) ↦ j < u.val)
      (p ++ (starList (⟨j, hj⟩ : Fin (N + 1))).reverse ++ s) := by
  obtain ⟨B, hBm, hBs⟩ := exists_block (fun e : Edge N ↦ e.lo < j ∧ j < e.hi)
    (fun e ↦ e.lo) (fun e ↦ N - e.hi) fun a b h₁ h₂ ↦ by
      have := a.lo_lt_hi; have := a.hi_le; have := b.lo_lt_hi; have := b.hi_le
      exact block_inj_aux h₁ (by omega)
  obtain ⟨Lw, hLm, hLs⟩ := exists_block (fun e : Edge N ↦ e.hi < j) (fun e ↦ N - e.lo)
    (fun e ↦ N - e.hi) fun a b h₁ h₂ ↦ by
      have := a.lo_lt_hi; have := a.hi_le; have := b.lo_lt_hi; have := b.hi_le
      exact block_inj_aux (by omega) (by omega)
  obtain ⟨H, hHm, hHs⟩ := exists_block (fun e : Edge N ↦ j < e.lo) (fun e ↦ e.lo)
    (fun e ↦ e.hi) fun a b h₁ h₂ ↦ block_inj_aux h₁ h₂
  have hSm : ∀ e, e ∈ (starList (⟨j, hj⟩ : Fin (N + 1))).reverse ↔ (j = e.lo ∨ j = e.hi) :=
    fun e ↦ List.mem_reverse.trans mem_starList
  have hSs : (starList (⟨j, hj⟩ : Fin (N + 1))).reverse.Pairwise fun a b ↦ LexLt b a :=
    List.pairwise_reverse.2 (starList_pairwise _)
  refine ⟨B, Lw ++ H, ?_⟩
  rw [← List.append_assoc]
  refine realizes_of_good (fun e ↦ ?_) ?_
  · have := e.lo_lt_hi
    simp only [List.mem_append, hBm, hLm, hSm, hHm]
    omega
  refine pairwise_four ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · exact hBs.imp_of_mem fun ha hb hr ↦ by
      have := (hBm _).1 ha; have := (hBm _).1 hb; edge_good (fun u ↦ j < u)
  · exact hSs.imp_of_mem fun ha hb hr ↦ by
      have := (hSm _).1 ha; have := (hSm _).1 hb; edge_good (fun u ↦ j < u)
  · exact hLs.imp_of_mem fun ha hb hr ↦ by
      have := (hLm _).1 ha; have := (hLm _).1 hb; edge_good (fun u ↦ j < u)
  · exact hHs.imp_of_mem fun ha hb hr ↦ by
      have := (hHm _).1 ha; have := (hHm _).1 hb; edge_good (fun u ↦ j < u)
  · intro a ha b hb
    have := (hBm _).1 ha; have := (hSm _).1 hb; edge_good (fun u ↦ j < u)
  · intro a ha b hb
    have := (hBm _).1 ha; have := (hLm _).1 hb; edge_good (fun u ↦ j < u)
  · intro a ha b hb
    have := (hBm _).1 ha; have := (hHm _).1 hb; edge_good (fun u ↦ j < u)
  · intro a ha b hb
    have := (hSm _).1 ha; have := (hLm _).1 hb; edge_good (fun u ↦ j < u)
  · intro a ha b hb
    have := (hSm _).1 ha; have := (hHm _).1 hb; edge_good (fun u ↦ j < u)
  · intro a ha b hb
    have := (hLm _).1 ha; have := (hHm _).1 hb; edge_good (fun u ↦ j < u)

/-! ### Both paths -/

theorem contig_left_drop : ∀ m k : ℕ, k + m = N + 1 →
    Contig (fun u : Fin (N + 1) ↦ u.val < k) ((List.finRange (N + 1)).drop k)
  | 0, k, h => by
    rw [List.drop_eq_nil_of_le (by simp; omega)]
    trivial
  | m + 1, k, h => by
    have hk : k < N + 1 := by omega
    have hlen : k < (List.finRange (N + 1)).length := by simpa using hk
    have hv : (List.finRange (N + 1))[k]'hlen = ⟨k, hk⟩ := by simp
    rw [List.drop_eq_getElem_cons hlen, hv]
    refine ⟨left_contig k hk, contig_congr (fun u ↦ ?_) (contig_left_drop m (k + 1) (by omega))⟩
    simp only [Fin.ext_iff]
    omega

theorem contig_right_drop : ∀ m k : ℕ, k + m = N + 1 →
    Contig (fun u : Fin (N + 1) ↦ N + 1 ≤ u.val + k) ((List.finRange (N + 1)).reverse.drop k)
  | 0, k, h => by
    rw [List.drop_eq_nil_of_le (by simp; omega)]
    trivial
  | m + 1, k, h => by
    have hk : k < N + 1 := by omega
    have hlen : k < (List.finRange (N + 1)).reverse.length := by simpa using hk
    have hv : (List.finRange (N + 1)).reverse[k]'hlen = ⟨N - k, by omega⟩ := by
      simp only [Fin.ext_iff, List.getElem_reverse, List.getElem_finRange, Fin.val_cast,
        List.length_finRange]
      omega
    rw [List.drop_eq_getElem_cons hlen, hv]
    refine ⟨?_, contig_congr (fun u ↦ ?_) (contig_right_drop m (k + 1) (by omega))⟩
    · have hjk : N - k < N + 1 := Nat.lt_succ_of_le (Nat.sub_le N k)
      obtain ⟨p, s, hps⟩ := right_contig (N - k) hjk
      refine ⟨p, s, realizes_congr (fun u ↦ ?_) hps⟩
      have := u.isLt
      omega
    · have := u.isLt
      simp only [Fin.ext_iff]
      omega

theorem contig_left : Contig (fun _ ↦ False) (List.finRange (N + 1)) := by
  have h := contig_left_drop (N := N) (N + 1) 0 (by omega)
  rw [List.drop_zero] at h
  exact contig_congr (fun u ↦ by simp) h

theorem contig_right : Contig (fun _ ↦ False) (List.finRange (N + 1)).reverse := by
  have h := contig_right_drop (N := N) (N + 1) 0 (by omega)
  rw [List.drop_zero] at h
  exact contig_congr (fun u ↦ ⟨fun h ↦ by have := u.isLt; omega, fun h ↦ h.elim⟩) h

variable {L : Edge N → X → M} {R : (Fin N → X) → Fin N → X} {domain : (Fin N → X) → Prop}

/-- The left path (vertices `0, 1, …, N`) refactorizes the reverse product into canonical
order. Every local domain test is evaluated on the actual intermediate state. -/
theorem canonicalProduct_leftPath (hc : DisjointCommute L) (hf : Refactorizes L R domain)
    (x : State N X) (hx : RunDomain R domain (List.finRange (N + 1)) x) :
    canonicalProduct L (leftPath R x) = reverseProduct L x :=
  (word_run hc hf _ (fun _ ↦ False) _ x realizes_reverse contig_left hx _
    (realizes_congr (fun u ↦ by simp [List.mem_finRange]) realizes_allEdges)).symm

/-- The right path (vertices `N, …, 1, 0`) refactorizes the same reverse product. -/
theorem canonicalProduct_rightPath (hc : DisjointCommute L) (hf : Refactorizes L R domain)
    (x : State N X) (hx : RunDomain R domain (List.finRange (N + 1)).reverse x) :
    canonicalProduct L (rightPath R x) = reverseProduct L x :=
  (word_run hc hf _ (fun _ ↦ False) _ x realizes_reverse contig_right hx _
    (realizes_congr (fun u ↦ by simp [List.mem_finRange]) realizes_allEdges)).symm

/-- The two actual endpoints have the same canonical product, without any uniqueness
hypothesis and without assuming equality of the endpoint states. -/
theorem canonicalProduct_paths (hc : DisjointCommute L) (hf : Refactorizes L R domain)
    (x : State N X) (hx : PathsDomain R domain x) :
    canonicalProduct L (leftPath R x) = canonicalProduct L (rightPath R x) :=
  (canonicalProduct_leftPath hc hf x hx.1).trans (canonicalProduct_rightPath hc hf x hx.2).symm

/-- **Refactorization recovery for the functional N-simplex equation**, for every `N`.

Factors on disjoint edges commute, the same local map refactorizes every vertex star on its
domain, all `2(N+1)` actual local inputs lie in that domain, and the canonical product is
injective on a set containing both endpoints. Then the two paths agree. -/
theorem nSimplex_of_refactorization (hc : DisjointCommute L) (hf : Refactorizes L R domain)
    (U : Set (State N X)) (hU : Set.InjOn (canonicalProduct L) U)
    (x : State N X) (hx : PathsDomain R domain x)
    (hleft : leftPath R x ∈ U) (hright : rightPath R x ∈ U) :
    leftPath R x = rightPath R x :=
  hU hleft hright (canonicalProduct_paths hc hf x hx)

/-- Global injectivity of the canonical product removes the endpoint conditions; the local
domain conditions remain. -/
theorem nSimplex_of_injective (hc : DisjointCommute L) (hf : Refactorizes L R domain)
    (hinj : Function.Injective (canonicalProduct L)) (x : State N X)
    (hx : PathsDomain R domain x) : leftPath R x = rightPath R x :=
  hinj (canonicalProduct_paths hc hf x hx)

theorem runDomain_true (vs : List (Fin (N + 1))) (x : State N X) :
    RunDomain R (fun _ ↦ True) vs x := by
  induction vs generalizing x with
  | nil => trivial
  | cons v vs ih => exact ⟨trivial, ih _⟩

/-- The all-input/all-output local iff at every vertex star, disjoint commutation, and injectivity
of the canonical product on a set containing all reachable endpoints give an N-simplex map. -/
theorem isNSimplexMap_of_localIff (hc : DisjointCommute L) (h : LocalIff L R)
    (U : Set (State N X)) (hU : Set.InjOn (canonicalProduct L) U)
    (hleft : ∀ x, leftPath R x ∈ U) (hright : ∀ x, rightPath R x ∈ U) : IsNSimplexMap R :=
  fun x ↦ nSimplex_of_refactorization hc h.refactorizes U hU x
    ⟨runDomain_true _ x, runDomain_true _ x⟩ (hleft x) (hright x)

/-- The same with a globally injective canonical product. -/
theorem isNSimplexMap_of_localIff_injective (hc : DisjointCommute L) (h : LocalIff L R)
    (hinj : Function.Injective (canonicalProduct L)) : IsNSimplexMap R :=
  fun x ↦ nSimplex_of_injective hc h.refactorizes hinj x
    ⟨runDomain_true _ x, runDomain_true _ x⟩

end IntegrableSystems.Simplex.NSimplex
