module

public import IntegrableSystems.Simplex.NSimplex.Recovery

/-!
# The gauge criterion for the functional N-simplex equation, for every `N`

Setting (`NSimplex`): edges `e` of the complete graph on `0, …, N`, a local map `R` acting on
vertex stars, block-valued labels `A e : X → B` and an embedding `ι e : B → M` into a monoid, so
that the factor of edge `e` is `L e = ι e ∘ A e`. A *gauge action* (`GaugeAction`) is an action
of a group `G` on tuples of blocks `Edge N → B` that preserves the canonical product
(`tupleProduct`, the product of the embedded blocks in lexicographic edge order).

Hypotheses are named and kept separate:

* a *gauge lemma* on a region (`GaugeLemmaOn`): two tuples with equal products, the first in a
  region `Ω` and the second in a set `Good`, lie in one orbit;
* *freeness* at a tuple (`FreeAt`);
* the *local iff* (`NSimplex.LocalIff`): unique local output.

Results:

* `endpoints_gauge`: the two endpoints of the N-simplex paths have equal canonical products
  (`NSimplex.canonicalProduct_paths`), so their block labels differ by a gauge element; it is
  unique when the action is free at the left endpoint (`endpoints_gauge_unique`). No uniqueness
  of local solutions is used.
* `leftPath_eq_of_factor_eq`: under the local iff, every coordinate of the left endpoint is an
  actual local output (`outputAt_leftPath`), and equal factors separate actual outputs
  (`eq_of_outputAt`), so the left endpoint is determined by its factors.
* `leftPath_eq_rightPath_iff`: with the local iff and freeness, the paths agree at a state iff
  the relating gauge element is trivial; `isNSimplexMap_iff_gauge_trivial` is the global form.
* `injOn_iff_meets_orbits_once`, `nSimplex_of_meets_orbits_once`: injectivity of the canonical
  product on a region of the gauge lemma is the statement that the family meets each orbit at
  most once there.
* Rigidity (`GaugeRigid`): no nontrivial gauge element relates two label tuples of the family.
  `eq_one_of_peeling` is the abstract one-sided mechanism: a chain of conditions
  `stage 0 ⊇ stage 1 ⊇ …` with `stage 0` everything and `stage n = {1}` such that a gauge element
  relating two label tuples of the family and lying in `stage i` lies in `stage (i + 1)`.
  `isNSimplexMap_of_gaugeRigid` gives the N-simplex equation from rigidity, the gauge lemma and
  the local iff.

The `N = 3` case (`GaugeClass`) is an instance (`GaugeClass3/NGauge/Agree3.lean`); the uniform
torus model on triangles is in `GaugeClass3/NGauge/Torus.lean`.
-/

@[expose] public section

namespace IntegrableSystems.Simplex.GaugeClass3.NGauge

open IntegrableSystems.Simplex.NSimplex

variable {N : ℕ} {X B M G : Type*} [Monoid M]

/-! ### Products of block tuples -/

/-- The canonical product of a tuple of blocks: the embedded blocks in lexicographic edge
order. -/
def tupleProduct (ι : Edge N → B → M) (s : Edge N → B) : M :=
  ((allEdges N).map fun e ↦ ι e (s e)).prod

/-- The block labels of a state. -/
def blockLabels (A : Edge N → X → B) (x : State N X) : Edge N → B := fun e ↦ A e (x e)

/-- The factor of an edge: the embedded block. -/
def factorOf (ι : Edge N → B → M) (A : Edge N → X → B) : Edge N → X → M :=
  fun e a ↦ ι e (A e a)

theorem canonicalProduct_factorOf (ι : Edge N → B → M) (A : Edge N → X → B) (x : State N X) :
    canonicalProduct (factorOf ι A) x = tupleProduct ι (blockLabels A x) := rfl

/-! ### Gauge actions -/

/-- A group action on tuples of blocks preserving the canonical product. -/
structure GaugeAction (N : ℕ) (B M G : Type*) [Monoid M] [Group G] (ι : Edge N → B → M) where
  /-- The action on tuples. -/
  act : G → (Edge N → B) → (Edge N → B)
  act_one : ∀ s, act 1 s = s
  act_mul : ∀ g h s, act g (act h s) = act (g * h) s
  prod_act : ∀ g s, tupleProduct ι (act g s) = tupleProduct ι s

variable [Group G] {ι : Edge N → B → M}

/-- The gauge lemma on a region: a tuple in `Good` with the same product as a tuple in `Ω` lies
in its orbit. -/
def GaugeLemmaOn (Γ : GaugeAction N B M G ι) (Ω Good : (Edge N → B) → Prop) : Prop :=
  ∀ s t, Ω s → Good t → tupleProduct ι t = tupleProduct ι s → ∃ g, t = Γ.act g s

/-- The action is free at `s`. -/
def FreeAt (Γ : GaugeAction N B M G ι) (s : Edge N → B) : Prop :=
  ∀ g, Γ.act g s = s → g = 1

namespace GaugeAction

variable (Γ : GaugeAction N B M G ι)

theorem act_inv_act (g : G) (s : Edge N → B) : Γ.act g⁻¹ (Γ.act g s) = s := by
  rw [Γ.act_mul, inv_mul_cancel, Γ.act_one]

theorem eq_act_inv {g : G} {s t : Edge N → B} (h : t = Γ.act g s) : s = Γ.act g⁻¹ t := by
  rw [h, act_inv_act]

/-- Same orbit. -/
def Equiv (s t : Edge N → B) : Prop := ∃ g, t = Γ.act g s

theorem equiv_equivalence : Equivalence Γ.Equiv where
  refl s := ⟨1, (Γ.act_one s).symm⟩
  symm := fun ⟨g, hg⟩ ↦ ⟨g⁻¹, Γ.eq_act_inv hg⟩
  trans := fun ⟨g, hg⟩ ⟨h, hh⟩ ↦ ⟨h * g, by rw [hh, hg, Γ.act_mul]⟩

/-- The setoid of gauge orbits. -/
def setoid : Setoid (Edge N → B) := ⟨Γ.Equiv, Γ.equiv_equivalence⟩

/-- Freeness at a tuple gives uniqueness of the relating element. -/
theorem act_injective_of_freeAt {s : Edge N → B} (hs : FreeAt Γ s) {g h : G}
    (he : Γ.act g s = Γ.act h s) : g = h := by
  have : Γ.act (h⁻¹ * g) s = s := by
    rw [← Γ.act_mul, he, Γ.act_inv_act]
  have h1 := hs _ this
  rw [inv_mul_eq_one] at h1
  exact h1.symm

end GaugeAction

/-! ### The endpoint relation -/

variable {A : Edge N → X → B} {R : (Fin N → X) → Fin N → X} {domain : (Fin N → X) → Prop}

/-- **Endpoint relation.** Factors on disjoint edges commute and `R` refactorizes every vertex
star on its domain (no uniqueness of local solutions). At a state whose `2(N+1)` actual local
inputs lie in the domain, the block labels of the two endpoints have the same canonical product;
so if the left labels lie in the region `Ω` of a gauge lemma and the right labels in `Good`,
they differ by a gauge element. -/
theorem endpoints_gauge (Γ : GaugeAction N B M G ι) {Ω Good : (Edge N → B) → Prop}
    (hGL : GaugeLemmaOn Γ Ω Good) (hc : DisjointCommute (factorOf ι A))
    (hf : Refactorizes (factorOf ι A) R domain) (x : State N X) (hx : PathsDomain R domain x)
    (hΩ : Ω (blockLabels A (leftPath R x))) (hgood : Good (blockLabels A (rightPath R x))) :
    ∃ g, blockLabels A (rightPath R x) = Γ.act g (blockLabels A (leftPath R x)) :=
  hGL _ _ hΩ hgood (canonicalProduct_paths hc hf x hx).symm

/-- The endpoint gauge element is unique when the action is free at the left labels. -/
theorem endpoints_gauge_unique (Γ : GaugeAction N B M G ι) {Ω Good : (Edge N → B) → Prop}
    (hGL : GaugeLemmaOn Γ Ω Good) (hc : DisjointCommute (factorOf ι A))
    (hf : Refactorizes (factorOf ι A) R domain) (x : State N X) (hx : PathsDomain R domain x)
    (hΩ : Ω (blockLabels A (leftPath R x))) (hgood : Good (blockLabels A (rightPath R x)))
    (hfree : FreeAt Γ (blockLabels A (leftPath R x))) :
    ∃! g, blockLabels A (rightPath R x) = Γ.act g (blockLabels A (leftPath R x)) := by
  obtain ⟨g, hg⟩ := endpoints_gauge Γ hGL hc hf x hx hΩ hgood
  exact ⟨g, hg, fun h hh ↦ Γ.act_injective_of_freeAt hfree (hh.symm.trans hg)⟩

/-- The endpoints have the same gauge class. -/
theorem endpoints_classes (Γ : GaugeAction N B M G ι) {Ω Good : (Edge N → B) → Prop}
    (hGL : GaugeLemmaOn Γ Ω Good) (hc : DisjointCommute (factorOf ι A))
    (hf : Refactorizes (factorOf ι A) R domain) (x : State N X) (hx : PathsDomain R domain x)
    (hΩ : Ω (blockLabels A (leftPath R x))) (hgood : Good (blockLabels A (rightPath R x))) :
    (Quotient.mk Γ.setoid (blockLabels A (leftPath R x)) : Quotient Γ.setoid) =
      Quotient.mk Γ.setoid (blockLabels A (rightPath R x)) :=
  Quotient.sound (endpoints_gauge Γ hGL hc hf x hx hΩ hgood)

/-! ### Actual outputs are separated by their factors -/

/-- `y` is the value written on edge `e` by some local call. -/
def OutputAt (R : (Fin N → X) → Fin N → X) (e : Edge N) (y : X) : Prop :=
  ∃ (v : Fin (N + 1)) (k : Fin N) (q : Fin N → X), starEdge v k = e ∧ y = R q k

theorem run_of_not_incident (R : (Fin N → X) → Fin N → X) {e : Edge N} :
    ∀ (vs : List (Fin (N + 1))) (x : State N X), (∀ v ∈ vs, ¬ Incident v e) →
      run R vs x e = x e
  | [], _, _ => rfl
  | v :: vs, x, h => by
    change run R vs (step R v x) e = x e
    rw [run_of_not_incident R vs _ fun u hu ↦ h u (List.mem_cons_of_mem v hu),
      step_of_not_incident R x (h v List.mem_cons_self)]

theorem outputAt_run (R : (Fin N → X) → Fin N → X) {e : Edge N} :
    ∀ (vs : List (Fin (N + 1))) (x : State N X), (∃ v ∈ vs, Incident v e) →
      OutputAt R e (run R vs x e)
  | [], _, ⟨_, hv, _⟩ => absurd hv List.not_mem_nil
  | v :: vs, x, h => by
    change OutputAt R e (run R vs (step R v x) e)
    by_cases hvs : ∃ u ∈ vs, Incident u e
    · exact outputAt_run R vs _ hvs
    · push Not at hvs
      rw [run_of_not_incident R vs _ hvs]
      have hv : Incident v e := by
        obtain ⟨u, hu, hue⟩ := h
        rcases List.mem_cons.1 hu with rfl | hu
        · exact hue
        · exact absurd hue (hvs u hu)
      refine ⟨v, starIndex v e hv, readStar v x, starEdge_starIndex v e hv, ?_⟩
      conv_lhs => rw [← starEdge_starIndex v e hv]
      exact step_starEdge R v x _

/-- Every coordinate of the left endpoint is an actual local output. -/
theorem outputAt_leftPath (R : (Fin N → X) → Fin N → X) (x : State N X) (e : Edge N) :
    OutputAt R e (leftPath R x e) :=
  outputAt_run R _ x ⟨e.1.1, List.mem_finRange _, Or.inl rfl⟩

/-- Every coordinate of the right endpoint is an actual local output. -/
theorem outputAt_rightPath (R : (Fin N → X) → Fin N → X) (x : State N X) (e : Edge N) :
    OutputAt R e (rightPath R x e) :=
  outputAt_run R _ x ⟨e.1.1, List.mem_reverse.2 (List.mem_finRange _), Or.inl rfl⟩

/-- Under the local iff, an actual output is determined by its factor. -/
theorem eq_of_outputAt {L : Edge N → X → M} (h : LocalIff L R) {e : Edge N} {y z : X}
    (hy : OutputAt R e y) (hyz : L e y = L e z) : y = z := by
  obtain ⟨v, k, q, rfl, rfl⟩ := hy
  have hl : (List.ofFn fun j ↦ L (starEdge v j) (q j)).reverse.prod =
      (List.ofFn fun j ↦ L (starEdge v j) (Function.update (R q) k z j)).prod := by
    rw [(h v q (R q)).2 rfl]
    congr 1
    refine List.ofFn_inj.2 (funext fun j ↦ ?_)
    by_cases hj : j = k
    · subst hj
      rw [Function.update_self, hyz]
    · rw [Function.update_of_ne hj]
  have := congrFun ((h v q _).1 hl) k
  rw [Function.update_self] at this
  exact this.symm

/-- Under the local iff, the left endpoint is determined by its factors. -/
theorem leftPath_eq_of_factor_eq {L : Edge N → X → M} (h : LocalIff L R) (x z : State N X)
    (hz : ∀ e, L e (leftPath R x e) = L e (z e)) : leftPath R x = z :=
  funext fun e ↦ eq_of_outputAt h (outputAt_leftPath R x e) (hz e)

/-! ### The criterion -/

/-- **The gauge criterion at a state.** With the local iff and an action free at the left
labels, the two paths agree iff the gauge element relating the endpoint labels is trivial. -/
theorem leftPath_eq_rightPath_iff (Γ : GaugeAction N B M G ι) (h : LocalIff (factorOf ι A) R)
    (x : State N X) (hfree : FreeAt Γ (blockLabels A (leftPath R x))) (g : G)
    (hg : blockLabels A (rightPath R x) = Γ.act g (blockLabels A (leftPath R x))) :
    leftPath R x = rightPath R x ↔ g = 1 := by
  constructor
  · intro he
    rw [← he] at hg
    exact hfree g hg.symm
  · rintro rfl
    rw [Γ.act_one] at hg
    refine leftPath_eq_of_factor_eq h x _ fun e ↦ ?_
    exact congrArg (ι e) (congrFun hg e).symm

/-- **The gauge criterion, global form.** Factors on disjoint edges commute; the local iff
holds; the gauge lemma holds on a region containing every left endpoint labelling and a set
containing every right endpoint labelling; the action is free at every left endpoint labelling.
Then `R` is an N-simplex map iff every gauge element relating endpoint labels is trivial. -/
theorem isNSimplexMap_iff_gauge_trivial (Γ : GaugeAction N B M G ι)
    {Ω Good : (Edge N → B) → Prop} (hGL : GaugeLemmaOn Γ Ω Good)
    (hc : DisjointCommute (factorOf ι A)) (h : LocalIff (factorOf ι A) R)
    (hΩ : ∀ x, Ω (blockLabels A (leftPath R x))) (hgood : ∀ x, Good (blockLabels A (rightPath R x)))
    (hfree : ∀ x, FreeAt Γ (blockLabels A (leftPath R x))) :
    IsNSimplexMap R ↔ ∀ x g,
      blockLabels A (rightPath R x) = Γ.act g (blockLabels A (leftPath R x)) → g = 1 := by
  constructor
  · intro hT x g hg
    exact (leftPath_eq_rightPath_iff Γ h x (hfree x) g hg).1 (hT x)
  · intro hg x
    obtain ⟨g, hgx⟩ := endpoints_gauge Γ hGL hc h.refactorizes x
      ⟨runDomain_true _ x, runDomain_true _ x⟩ (hΩ x) (hgood x)
    exact (leftPath_eq_rightPath_iff Γ h x (hfree x) g hgx).2 (hg x g hgx)

/-! ### Injectivity and orbits -/

/-- On a set of states whose labels lie in the region of a gauge lemma (with `Good` containing
them too), injectivity of the canonical product says that the family meets each gauge orbit at
most once there. -/
theorem injOn_iff_meets_orbits_once (Γ : GaugeAction N B M G ι)
    {Ω Good : (Edge N → B) → Prop} (hGL : GaugeLemmaOn Γ Ω Good) (U : Set (State N X))
    (hU : ∀ t ∈ U, Ω (blockLabels A t)) (hUg : ∀ t ∈ U, Good (blockLabels A t)) :
    Set.InjOn (canonicalProduct (factorOf ι A)) U ↔
      ∀ t ∈ U, ∀ t' ∈ U, ∀ g, blockLabels A t' = Γ.act g (blockLabels A t) → t' = t := by
  constructor
  · intro hinj t ht t' ht' g hg
    apply hinj ht' ht
    rw [canonicalProduct_factorOf, canonicalProduct_factorOf, hg, Γ.prod_act]
  · intro honce t ht t' ht' hp
    obtain ⟨g, hg⟩ := hGL _ _ (hU t' ht') (hUg t ht) hp
    exact honce t' ht' t ht g hg

/-- The refactorization principle in gauge form, for every `N`: only local existence is used. -/
theorem nSimplex_of_meets_orbits_once (Γ : GaugeAction N B M G ι)
    {Ω Good : (Edge N → B) → Prop} (hGL : GaugeLemmaOn Γ Ω Good)
    (hc : DisjointCommute (factorOf ι A)) (hf : Refactorizes (factorOf ι A) R domain)
    (U : Set (State N X)) (hU : ∀ t ∈ U, Ω (blockLabels A t))
    (hUg : ∀ t ∈ U, Good (blockLabels A t))
    (honce : ∀ t ∈ U, ∀ t' ∈ U, ∀ g, blockLabels A t' = Γ.act g (blockLabels A t) → t' = t)
    (x : State N X) (hx : PathsDomain R domain x) (hl : leftPath R x ∈ U)
    (hr : rightPath R x ∈ U) : leftPath R x = rightPath R x :=
  nSimplex_of_refactorization hc hf U
    ((injOn_iff_meets_orbits_once Γ hGL U hU hUg).2 honce) x hx hl hr

/-! ### Rigidity -/

/-- Gauge rigidity of a family: a gauge element relating two label tuples of the family is
trivial. -/
def GaugeRigid (Γ : GaugeAction N B M G ι) (A : Edge N → X → B) : Prop :=
  ∀ (x y : State N X) (g : G), blockLabels A y = Γ.act g (blockLabels A x) → g = 1

/-- **The peeling mechanism.** A chain of conditions on gauge elements, starting with all of `G`
and ending with `{1}`, such that a gauge element relating two label tuples of the family and
satisfying `stage i` satisfies `stage (i + 1)`. Then the family is gauge rigid. -/
theorem gaugeRigid_of_peeling (Γ : GaugeAction N B M G ι) (stage : ℕ → G → Prop) (n : ℕ)
    (h0 : ∀ g, stage 0 g) (hn : ∀ g, stage n g → g = 1)
    (hstep : ∀ i < n, ∀ (x y : State N X) (g : G),
      blockLabels A y = Γ.act g (blockLabels A x) → stage i g → stage (i + 1) g) :
    GaugeRigid Γ A := by
  intro x y g hg
  have : ∀ i ≤ n, stage i g := by
    intro i
    induction i with
    | zero => exact fun _ ↦ h0 g
    | succ i ih => exact fun hi ↦ hstep i (by omega) x y g hg (ih (by omega))
  exact hn g (this n le_rfl)

/-- A gauge-rigid family meets each orbit at most once: with injective labels, the canonical
product is injective on every region of the gauge lemma. -/
theorem injOn_of_gaugeRigid (Γ : GaugeAction N B M G ι) {Ω Good : (Edge N → B) → Prop}
    (hGL : GaugeLemmaOn Γ Ω Good) (hA : ∀ e, Function.Injective (A e)) (hrig : GaugeRigid Γ A)
    (U : Set (State N X)) (hU : ∀ t ∈ U, Ω (blockLabels A t))
    (hUg : ∀ t ∈ U, Good (blockLabels A t)) :
    Set.InjOn (canonicalProduct (factorOf ι A)) U :=
  (injOn_iff_meets_orbits_once Γ hGL U hU hUg).2 fun t _ t' _ g hg ↦ by
    have h1 := hrig t t' g hg
    subst h1
    rw [Γ.act_one] at hg
    exact funext fun e ↦ hA e (congrFun hg e)

/-- **Rigidity criterion, every `N`.** Disjoint factors commute; the local iff holds; the gauge
lemma holds on a region containing every left endpoint labelling (and `Good` contains every
right endpoint labelling); the family is gauge rigid. Then `R` is an N-simplex map. No
injectivity of the labels and no freeness is needed. -/
theorem isNSimplexMap_of_gaugeRigid (Γ : GaugeAction N B M G ι)
    {Ω Good : (Edge N → B) → Prop} (hGL : GaugeLemmaOn Γ Ω Good)
    (hc : DisjointCommute (factorOf ι A)) (h : LocalIff (factorOf ι A) R)
    (hΩ : ∀ x, Ω (blockLabels A (leftPath R x))) (hgood : ∀ x, Good (blockLabels A (rightPath R x)))
    (hrig : GaugeRigid Γ A) : IsNSimplexMap R := by
  intro x
  obtain ⟨g, hg⟩ := endpoints_gauge Γ hGL hc h.refactorizes x
    ⟨runDomain_true _ x, runDomain_true _ x⟩ (hΩ x) (hgood x)
  have h1 := hrig _ _ g hg
  subst h1
  rw [Γ.act_one] at hg
  refine leftPath_eq_of_factor_eq h x _ fun e ↦ ?_
  exact congrArg (ι e) (congrFun hg e).symm

/-- The same at one state, with the local domain conditions on the actual inputs only. Without
the local iff, rigidity gives equal labels at the two endpoints. -/
theorem labels_eq_of_gaugeRigid (Γ : GaugeAction N B M G ι) {Ω Good : (Edge N → B) → Prop}
    (hGL : GaugeLemmaOn Γ Ω Good) (hc : DisjointCommute (factorOf ι A))
    (hf : Refactorizes (factorOf ι A) R domain) (hrig : GaugeRigid Γ A) (x : State N X)
    (hx : PathsDomain R domain x) (hΩ : Ω (blockLabels A (leftPath R x)))
    (hgood : Good (blockLabels A (rightPath R x))) :
    blockLabels A (rightPath R x) = blockLabels A (leftPath R x) := by
  obtain ⟨g, hg⟩ := endpoints_gauge Γ hGL hc hf x hx hΩ hgood
  have h1 := hrig _ _ g hg
  subst h1
  rwa [Γ.act_one] at hg

end IntegrableSystems.Simplex.GaugeClass3.NGauge
